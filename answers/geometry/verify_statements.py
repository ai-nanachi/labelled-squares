"""Read the five corollaries in StatedThresholds.lean against a local A3 build.

Use the 'verify.py --keep-build' option of the twelve-patterns archive to
make a clean build first. No library or binary is downloaded by this file.
"""
import argparse, hashlib, os, re, subprocess, sys, tempfile
from pathlib import Path
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
PINS = {
    "audit_export.py": "78b4978cee88d9ab29cd54e1d9aa7b447a6baae1801e1f8d1dc78e660c81019d",
    "pack.py": "d438d5cb52af6bbf9d7619b55a3228d1d2cad6fdd8c05e31cdcc7ed5f0aa857c",
    "targets.py": "43ba66ed950f61a73cc7419e354ff07c6acb428eb5d88f483cf84623ccce980e",
    "verify.py": "99e20e232c13f33963dd9342f8b97b9cba98b4ee0df164806750b23e3612ceda",
    "verify_all.py": "3c575b7dbf9761673a4710645d80583753ea49dcd0b4eac6db8ad6748561bf52",
}
MODULE = "StatedThresholds"
TARGETS = ["ReaderGeometry." + key for key in
           ("direct_minimum", "each_shortest", "choose_first", "unique_pattern", "word_counts")]

def require(ok, message):
    if not ok:
        raise ValueError(message)

def run():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--a3', type=Path, required=True, help='extracted twelve-patterns directory')
    p.add_argument('--built', type=Path, required=True, help='A3 --keep-build output')
    p.add_argument('--packages', type=Path, required=True, help='built .lake/packages')
    p.add_argument('--bin', type=Path, required=True, help='pinned Lean tools')
    p.add_argument('--lean-only', action='store_true')
    args = p.parse_args()
    root, build, packages, tools = [d.resolve(strict=True) for d in
                                    (args.a3, args.built, args.packages, args.bin)]
    for name, expected in PINS.items():
        require(hashlib.sha256((root / name).read_bytes()).hexdigest() == expected, name)
    sys.path.insert(0, str(root))
    import verify
    sources = verify.joined()
    modules = {Path(name).stem for name in sources}
    require(MODULE not in modules and len(modules) == 413, "A3 source list")
    for name, data in sources.items():
        require((build / name).read_bytes() == data, name)
    require({f.stem for f in build.glob('*.olean')} == modules, "A3 compiled modules")
    data = (HERE / (MODULE + '.lean')).read_bytes()
    print("Reading file SHA256", hashlib.sha256(data).hexdigest(), flush=True)
    require(not verify.DEFENDER.search(data.decode('utf-8')), "proof source")
    lean = tools / ('lean.exe' if os.name == 'nt' else 'lean')
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    require(verify.LEAN_HASH in version and '4.37.0-rc1' in version, 'Lean version')
    print(version, flush=True)
    with tempfile.TemporaryDirectory(prefix='squares-quantifiers-') as tmp:
        wd = Path(tmp)
        libs = verify.packages(packages)
        os.environ['LEAN_NUM_THREADS'] = '1'
        os.environ['LEAN_PATH'] = os.pathsep.join([str(wd), str(build), *libs])
        (wd / (MODULE + '.lean')).write_bytes(data)
        q = subprocess.run([lean, '-j1', '-M1900', '-DwarningAsError=true', '-o',
                            MODULE + '.olean', MODULE + '.lean'], cwd=wd,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           encoding='utf8', errors='replace')
        print(q.stdout, flush=True)
        require(q.returncode == 0 and not re.search(r'sorryAx|ofReduceBool|warning:', q.stdout), MODULE)
        for key in TARGETS:
            require("'" + key + "' depends on axioms: [propext, Classical.choice, Quot.sound]"
                    in q.stdout, key)
        print('LEAN PASS', flush=True)
        if not args.lean_only:
            verify.replay(tools, wd, wd / 'statements.jsonl', TARGETS, MODULE)

if __name__ == '__main__':
    run()
