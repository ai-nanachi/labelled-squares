"""Check one local release. No downloads or execution of files from the archives.

Run python -I -B check_collection.py . in the extracted verification bundle.
Or give the path to the unopened hard-squares-proofs-2026.zip.
Verify the outer ZIP digest against a separately obtained release digest first.
"""
from pathlib import Path, PurePosixPath
import hashlib, io, json, re, sys, zipfile
from collections import Counter

PREFIX = "hard-squares-proofs-2026/"
MANIFEST = "SHA256SUMS"
def need(value, message):
    if not value:
        raise ValueError(message)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def safe(name):
    p = PurePosixPath(name)
    need(name and p.as_posix() == name and not p.is_absolute() and ".." not in p.parts and
         not any(ord(x) < 32 or x in "\\:" for x in name) and name != ".", "Unsafe path")
    return p

def inventory(z):
    names = z.namelist()
    need(len(names) <= 10000 and sum(t.file_size for t in z.infolist()) <= 2 * 1024**3, "Unexpected size")
    need(all(not t.is_dir() and t.file_size < 512 * 1024**2 and
             (t.external_attr >> 16) & 0o170000 != 0o120000 for t in z.infolist()), "Unexpected entry")
    need(len(set(safe(n).as_posix().casefold() for n in names)) == len(names), "Duplicate entry")
    return set(names)

def parse(buf):
    result = {}
    for line in buf.decode("utf-8-sig").splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        m = re.fullmatch(r"([a-f0-9]{64})  (.+)", line)
        need(m, "Malformed digest")
        name = safe(m[2]).as_posix()
        need(name not in result, "Duplicate digest")
        result[name] = m[1]
    need(result, "Empty list")
    return result

def validate_bundle(name, blob, rows, counts):
    wanted = {r["proof_archive_sha256"] for r in rows}
    need(wanted == {digest(blob)}, "Archive digest mismatch " + name)
    with zipfile.ZipFile(io.BytesIO(blob)) as z:
        names = inventory(z)
        manifests = {f for f in names if f.endswith("SHA256SUMS") or f.endswith("/CONTENTS.sha256")}
        checked = set()
        hashes = {}
        for m in sorted(manifests):
            for item, expected in parse(z.read(m)).items():
                path = (PurePosixPath(m).parent / item).as_posix()
                need(path in names and path != m, "Missing or circular entry " + path)
                if path not in hashes:
                    hashes[path] = digest(z.read(path))
                need(hashes[path] == expected, "Content mismatch " + path)
                checked.add(path)
        need(checked | manifests == names and manifests, "Entries outside manifests in " + name)
        tex = sorted(path for path in names if path.endswith(".tex"))
        need(tex and all(path in hashes for path in tex), "Missing TeX inventory " + name)
        listing = "".join(hashes[path] + "  " + path + "\n" for path in tex)
        fingerprint = digest(listing.encode("utf-8"))
        for r in rows:
            need(r["tex_main"] in tex, "No main TeX for " + r["code"])
            need(r["tex_tree_sha256"] == fingerprint, "Typesetting source mismatch " + name)
            path = r["paper_in_archive"]
            need(hashes[path] == r["document_sha256"], "Paper mismatch " + r["code"])
            if r["interactive"]:
                need(r["demo_in_archive"] in checked, "Missing figure " + r["code"])
        counts.update(bundles=1, files=len(names), manifests=len(manifests), papers=len(rows))


def read_records(get, files, catalog):
    import csv
    runs = list(csv.DictReader(get("kernel-checks.csv").decode("utf-8").splitlines()))
    names = {q["code"]: q["archive"] for q in catalog}
    expected = {(k, "default") for k in names if k not in ("A1", "A1b")}
    expected.update({("A1+A1b", "compact"), ("A1+A1b", "split")})
    need(len(runs) == 48 and {(q["paper"], q["layout"]) for q in runs} == expected, "Run coverage")
    all_targets = set()
    occurrences = 0
    by_package = {}
    def record(r, key, sha_key):
        rel = safe(r[key]).as_posix()
        need(rel in files and files[rel] == r[sha_key], "Missing evidence " + rel)
        blob = get(rel)
        need(digest(blob) == r[sha_key], "Evidence digest " + rel)
        return blob
    for d in runs:
        pkg = names[d["paper"].split("+")[0]]
        need(pkg == d["archive"] and d["archive_sha256"] == files["packages/"+pkg], "Wrong package")
        need(d["result"] == "PASS", "Unsuccessful run")
        targets = record(d, "target_list", "target_sha256").decode("utf-8").splitlines()
        need(len(targets) == len(set(targets)) == int(d["targets"]), "Target count")
        need(all(t and not any(c.isspace() for c in t) for t in targets), "Invalid name")
        occurrences += len(targets)
        all_targets.update(targets)
        inputs = parse(record(d, "input_list", "input_sha256"))
        earlier = parse(record(d, "reference_input_list", "reference_input_sha256"))
        need(set(inputs) == set(earlier), "Reference source list")
        by_package.setdefault(pkg, []).append((d, inputs, earlier))
        lines = record(d, "log", "log_sha256").decode("utf-8").splitlines()
        def once(prefix):
            match = [line for line in lines if line.startswith(prefix)]
            need(len(match) == 1, "Ambiguous evidence " + prefix)
            return match[0]
        need(once("SHA256 ") == "SHA256 "+d["export_sha256"]+" bytes "+d["export_bytes"], "Export receipt")
        start = once("targets ")
        need(start == "targets "+str(len(targets)), "Target receipt")
        loc = lines.index(start)+1
        need(lines[loc:loc+len(targets)] == targets, "Different list of names")
        end = once("checked ")
        need(end == "checked "+d["checked_declarations"]+" declarations", "Kernel count")
        need(lines.count("SECOND KERNEL PASS") == 1 and
             loc+len(targets) <= lines.index(end) < lines.index("SECOND KERNEL PASS"), "Invalid check order")
        need(not any(re.search(r"\bunchecked\s+\d+|^exception:|^error:", t, re.I) for t in lines), "Diagnostic")
        # Recount the record classes in the receipt without interpreting any code.
        counts = once("declaration records ")[len("declaration records "):]
        need(re.fullmatch(r"\{'[a-z]+': \d+(?:, '[a-z]+': \d+)*\}", counts), "Malformed counts")
        items = re.findall(r"'([a-z]+)': (\d+)", counts)
        tally = {k: int(v) for k, v in items}
        kinds = {"inductive", "def", "thm", "quot", "opaque"}
        need(len(tally) == len(items) and set(tally) <= kinds | {"axiom", "meta"}, "Record classes")
        need(tally.get("axiom") == 3 and tally.get("meta") == 1 and
             sum(tally.get(k, 0) for k in kinds) == int(d["checked_declarations"]), "Receipt total")
        # Read the full diagnostic block and termination, including the verifier's
        # own exit line.  The literal timings depend on the machine.
        need("0b77e12952ad39077d80d8bd6b66d601f225c321" in "\n".join(lines), "Lean build")
        need(re.fullmatch(r"[0-9a-f]{64}",d["export_sha256"]) and
             re.fullmatch(r"[1-9][0-9]*",d["export_bytes"]), "Export fields")
        need(not any(re.search(r"\b(?:error|exception|warning):|\b(?:sorryAx|ofReduceBool)\b",s,re.I)
                     for s in lines), "Unexpected diagnostic")
        opaque = {1: "['String.Internal.append']", 2: "['Lean.opaqueId', 'String.Internal.append']"}.get(tally.get('opaque'))
        need(opaque is not None, "Opaque count")
        ax = once("axioms ")
        need(ax == "axioms ['Classical.choice', 'Quot.sound', 'propext'] opaque " + opaque, "Kernel constants")
        need(lines.index(once("SHA256 "))+1 == lines.index(once("declaration records ")) ==
             lines.index(ax)-1 == loc-3, "Preamble order")
        detail = lines[loc+len(targets):lines.index(end)]
        if detail and detail[0] == "opaque "+opaque:
            detail = detail[1:]
        need(all(re.fullmatch(r"\[anonymous\]:\w+Decl \S+: lean4lean took [0-9]+",s) for s in detail),
             "Unrecognized verifier message")
        timing = r"[0-9]+(?:\.[0-9]+)?"
        expected_tail = [""]
        if d["paper"] != "A1+A1b":
            expected_tail.append("kernel seconds " + timing)
        expected_tail.append("SECOND KERNEL PASS")
        expected_tail.append("TOTAL seconds "+timing if d["paper"] in {"A1+A1b","A2","A3"}
                             else "ALL REQUESTED CHECKS PASS "+timing+" seconds")
        tail = lines[lines.index(end)+1:]
        need(len(tail)==len(expected_tail) and all(re.fullmatch(pattern,line)
             for pattern,line in zip(expected_tail,tail)), "Incomplete or trailing verifier output")
    need(occurrences == 4695 and len(all_targets) == 3256, "Names and appearances")
    rights = {}
    for row in csv.DictReader(get("LEAN-FILES.tsv").decode("utf-8").splitlines(), delimiter="\t"):
        pkg = safe(row["nested_zip"]).as_posix()
        path = safe(row["lean_source"]).as_posix()
        need(pkg.startswith("packages/") and path.endswith(".lean") and
             path not in rights.get(pkg, {}), "Licence inventory")
        rights.setdefault(pkg, {})[path] = row["sha256"]
    need(set(rights) == {"packages/"+n for n in by_package}, "Licence packages")
    return by_package, rights

def check_inputs(blob, runs, lean):
    with zipfile.ZipFile(io.BytesIO(blob)) as z:
        full = {k for k in z.namelist() if k.endswith(".lean")}
        need(set(lean) == full, "Listed Lean files")
        actual = {k: digest(z.read(k)) for k in lean}
        need(lean == actual, "Lean source digest")
        for d, inputs, earlier in runs:
            for path, want in inputs.items():
                if path not in actual:
                    actual[path] = digest(z.read(path))
                need(actual[path] == want, "Source digest " + path)
                # Recover the exact source used for the recorded replay. Only
                # a single literal substitution in an ordinary comment is allowed.
                if earlier[path] != want:
                    need(path.endswith(("/src/SquareGrid.lean", "/compact/SquaredThirteen.lean")),
                         "Unexpected input revision " + path)
                    new = (b"Disclosure. OpenAI GPT-6.3 Astra was the main AI contributor. "
                           b"Google Gemini Neon and Grok 4.7 (SpaceXSI, formerly xAI) "
                           b"assisted with review and auditing.")
                    old = b"An OpenAI model contributed to the arguments, code and proof checks."
                    data = z.read(path)
                    need(data.count(new) == 1 and b"   "+new+b" -/" in data, "Credit line")
                    need(digest(data.replace(new,old)) == earlier[path], "Replay source " + path)
            need(d["driver"] in inputs, "No verification driver")
            count = sum(k.endswith(".lean") for k in inputs)
            if d["layout"] in ("compact", "split"):
                prefix = d["source_root"] + ("compact/" if d["layout"] == "split" else "src/")
                count -= sum(k.endswith(".lean") and k.startswith(prefix) for k in inputs)
            need(count == int(d["lean_sources_in_root"]), "Source count")

def check(get, known_names=None):
    files = parse(get(MANIFEST))
    need(known_names is None or set(files) | {MANIFEST} == known_names, "Unexpected outer entry")
    need({"catalogue.json", "README.md", "check_collection.py", "LICENSE-ARTICLES.md"} <= set(files), "Missing bundle guide")
    raw = get("catalogue.json")
    need(digest(raw) == files["catalogue.json"], "Catalogue digest mismatch")
    rows = json.loads(raw.decode("utf-8"))
    need(len(rows) == len({r["code"] for r in rows}) == 48, "Bad contents")
    need(len({r["interactive"] for r in rows if r["interactive"]}) == 28, "Bad figure count")
    n = 9
    for r in rows:
        need(r["page"] == n and r["end"] == n + r["pages"] - 1 and r["pages"] > 0, "Page interval")
        n = r["end"] + 1
    need(n == 973, "Unexpected page total")
    groups = {r["archive"] for r in rows}
    need(len(groups) == 46, "Archive count")
    need({"packages/" + n for n in groups} == {n for n in files if n.startswith("packages/")}, "Wrong packages")
    by_package, rights = read_records(get, files, rows)
    counts = Counter()
    for name, want in sorted(files.items()):
        blob = get(name)
        need(digest(blob) == want, "Outer hash mismatch " + name)
        if name.startswith("packages/"):
            validate_bundle(name, blob, [r for r in rows if "packages/" + r["archive"] == name], counts)
            check_inputs(blob, by_package[name[len("packages/"):]], rights[name])
        del blob
    need(counts["papers"] == 48 and counts["files"] == READER_TOTAL, "Unexpected inventory")
    print("OK", dict(counts), "964 article pages + 8 introductory pages")
    print("The 48 receipts match 4,695 target appearances, 3,256 names and the listed sources.")
    print("This checks file and record consistency. No proof code was run.")

READER_TOTAL = 3306

def main():
    target = Path(sys.argv[1] if len(sys.argv) > 1 else __file__).resolve()
    if target.suffix.lower() == ".py":
        target = target.parent
    if target.is_file():
        with zipfile.ZipFile(target) as f:
            names = inventory(f)
            need(all(n.startswith(PREFIX) for n in names), "Bad release root")
            check(lambda key: f.read(PREFIX + safe(key).as_posix()), {n[len(PREFIX):] for n in names})
    else:
        def retrieve(name):
            file = target / safe(name)
            need(file.resolve().is_relative_to(target) and not file.is_symlink(), "Unsafe file")
            return file.read_bytes()
        check(retrieve)

if __name__ == "__main__":
    main()
