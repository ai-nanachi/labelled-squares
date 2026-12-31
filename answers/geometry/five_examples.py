"""Exact straight-return margins for five small examples in the A3 atlas.

Use Python 3.10 or later. No files, network or libraries are required.
Site names are hexadecimal. A move 2c would mean 2 to 12 and would be
rejected as nonadjacent. The site list goes from left to right in rows.
"""
from fractions import Fraction as Q
from itertools import combinations

# Keys are the three empty sites followed by the one-based word index.
# Each value gives the predicted margin and the moves as displayed in A3.
WORDS = {
    "014-1":  (Q(0),   "21 10 51 65 54 15 01 12 51 45 56 15"),
    "02c-17": (Q(0),   "10 51 12 01 15 40 21 54 15 62 56 45 51 65 26 04"),
    "02c-33": (Q(1,3), "10 51 12 01 15 40 54 21 15 62 56 45 51 65 26 04"),
    "025-1":  (Q(1,3), "10 45 51 62 95 56 15 54 65 59 26 01"),
    "456-1":  (Q(1,2), "15 54 95 56 45 51 65 59"),
}

def require(ok, tag):
    if not ok:
        raise ValueError(tag)

def difference(i, j):
    return (i % 4 - j % 4, i // 4 - j // 4)

def positions(key, moves):
    holes = {int(s, 16) for s in key.split("-")[0]}
    p = {k: k for k in range(16) if k not in holes}
    require(len(p) == 13, "three different vacancies")
    yield p.copy()
    for move in moves.split():
        a, b = (int(x, 16) for x in move)
        require(sum(map(abs, difference(a, b))) == 1, "unit move")
        tile = next((k for k in p if p[k] == a), None)
        require(tile is not None and b not in p.values(), "legal move")
        p[tile] = b
        yield p.copy()
    require(all(k == v for k, v in p.items()), "labelled return")

def det(a, b):
    return a[0]*b[1] - a[1]*b[0]

def edge(a, b):
    # Along an edge the norm is the maximum of four affine functions.
    # A minimum is attained at an endpoint or a crossing of two pieces.
    x, y = a
    X, Y = b
    items = [(x, X), (-x, -X), (y, Y), (-y, -Y)]
    candidates = {Q(0), Q(1)}
    for (u, U), (v, V) in combinations(items, 2):
        d = (U-u) - (V-v)
        if d:
            t = Q(v-u, d)
            if 0 <= t <= 1:
                candidates.add(t)
    return min(max(u+(U-u)*t for u, U in items) for t in candidates)

def triangle(a, b, c):
    # If zero lies strictly inside the triangle it is the minimum.
    # Otherwise an edge attains the minimum, also in the degenerate case.
    sides = [(a,b), (b,c), (c,a)]
    signs = [det(u, v) for u, v in sides]
    if min(signs) > 0 or max(signs) < 0:
        return Q(0)
    return min(edge(u, v) for u, v in sides)

def check():
    for key, (expected, moves) in WORDS.items():
        states = list(positions(key, moves))
        if key == "014-1":
            require((states[6][5], states[6][6]) == (5, 4), "collision example")
        # During each slide followed by interpolation back to the start,
        # pair differences fill exactly one (possibly degenerate) triangle.
        pairs = list(combinations(states[0], 2))
        margin = min(triangle(difference(i, j), difference(p[i], p[j]),
                              difference(q[i], q[j]))
                     for p, q in zip(states, states[1:]) for i, j in pairs)
        require(margin == expected, (key, margin))
        print(key, "slides", len(states)-1, "exact margin", margin)
    a, b = (WORDS[k][1].split() for k in ("02c-17", "02c-33"))
    require(a[:6] == b[:6] and a[8:] == b[8:] and a[6:8] == b[6:8][::-1]
            and set(a[6]).isdisjoint(a[7]), "interchange on disjoint sites")

if __name__ == "__main__":
    check()
