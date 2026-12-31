"""Replay the two small-board certificates. Python 3.10+, standard library.
No search is performed. All word products run left to right. Integer
indices of relators within a level start at 1. Positions start at 0.
"""
from itertools import combinations
from pathlib import Path
from math import factorial
import json

HERE = Path(__file__).resolve().parent
SNAKE = (0, 1, 2, 3, 7, 6, 5, 4, 8, 9, 10, 11)


def require(b, reason):
    if not b:
        raise ValueError(reason)


def inv(u):
    return tuple(-a for a in reversed(u))


def cancel(w):
    out = []
    for i in w:
        if out and i == -out[-1]:
            out.pop()
        else:
            out.append(i)
    return tuple(out)


def trim(w):
    w = cancel(w)
    while w and w[0] == -w[-1]:
        w = w[1:-1]
    return w


def turn(w, t):
    require(type(t) is int and 0 <= t < 2*len(w), 'rotation out of bounds')
    if t >= len(w):
        t -= len(w)
        w = inv(w)
    return w[t:]+w[:t]


def norm(w):
    v = trim(w)
    return min(turn(v, j) for j in range(2*len(v))) if v else ()


def number(a):
    require(type(a) is int and a > 0, 'positive integer')
    return a


def known(a, rows):
    require(number(a) <= len(rows), 'unproved or future equation')
    return rows[a-1]


def inverse(p):
    return tuple(p.index(i) for i in range(len(p)))


def trace(P, w):
    p = tuple(range(9))
    for x in w:
        require(type(x) is int and abs(x) in P, 'unknown letter')
        q = P[abs(x)]
        p = tuple(q[i] if x > 0 else q.index(i) for i in p)
    return p


def grid(data):
    # Classify every vertical slide by its gap and its two occupied ranks.
    states = {sum(1 << i for i in t) for t in combinations(range(12), 9)}
    vert = {}
    for s in states:
        for i in range(8):
            if (s >> i) & 17 != 1:
                continue
            end = s ^ (17 << i)
            before, after = ([j for j in SNAKE if mask >> j & 1] for mask in (s, end))
            p, q = before.index(i), after.index(i+4)
            if p != q:
                require(p < q, 'rank direction')
                vert[s, i] = (i//4, p, q)
            else:
                vert[s, i] = None
    names = sorted({u for u in vert.values() if u is not None})
    require((len(states), len(vert), len(names)) == (220, 360, 22), 'strip dimensions')
    P = {}
    for number_, (_, i, j) in enumerate(names, 1):
        p = list(range(9))
        item = p.pop(i)
        p.insert(j, item)
        P[number_] = inverse(p)
    def letter(s, i):
        t = vert[s, i]
        return names.index(t)+1 if t else 0
    def square(s, i, j):
        require(s in states and 0 <= i < j < 8 and i+4 != j, 'disjoint endpoints')
        w = (letter(s, i), letter(s ^ (17 << i), j),
             -letter(s ^ (17 << j), i), -letter(s, j))
        return tuple(k for k in w if k)
    roots = [square(*z) for z in data['squares']]
    full = [square(s, i, j) for s in states for i, j in combinations(range(8), 2)
            if (s, i) in vert and (s, j) in vert]
    require(len(full) == 192, 'square count')
    require(len(roots) == 43 and {norm(w) for w in roots} ==
            {norm(w) for w in full} - {()}, 'root set')
    for s in data['squaresOfExchanges']:
        require(s in states and s & 51 == 3, 'corner occupancy')
        w, m = [], s
        for i, j in ((1, 5), (0, 1), (5, 4), (4, 0)):
            require(m >> i & 1 and not m >> j & 1, 'corner move')
            nxt = m ^ (1 << i) ^ (1 << j)
            if j == i+4:
                w.append(letter(m, i))
            if i == j+4:
                w.append(-letter(nxt, j))
            m = nxt
        require(m == s, 'closed corner')
        roots.append(tuple(w+w))
    require(roots[43:] == [(9, -4, 9, -4), (8, -3, 8, -3)], 'pair of squares')
    for r in roots:
        require(trace(P, r) == tuple(range(9)), 'nonpure input')
    return roots, P


def clasp(roots, P, items):
    # Here only 1..43 are relations. The two copies of word 45 are
    # left in the product, one with positive and one with negative sign.
    factors, s, angles = [], [], []
    for idx, path in items:
        require(type(idx) is int and 1 <= abs(idx) <= 45 and abs(idx) != 44, 'wrong cell')
        trace(P, path)
        r = known(abs(idx), roots)
        if abs(idx) == 45:
            angles.append((idx, tuple(path)))
        u = inv(path)+(r if idx > 0 else inv(r))+tuple(path)
        factors.extend(u)
        s.append(idx)
    require([a for a, _ in angles] == [45, -45], 'distinguished factors')
    require(len(s) == 86 and cancel(factors) == (), 'not a free identity')
    # p^-1 X p = q^-1 X q implies X (p q^-1) = (p q^-1) X.
    p, q = (w for _, w in angles)
    C = cancel(p+inv(q))
    require(trace(P, C) == (1, 0, 2, 3, 4, 6, 5, 7, 8), 'transporter action')
    require(trace(P, roots[44][:2]) == (1, 0, 2, 3, 4, 5, 6, 7, 8), 'exchange action')
    print('Clasp: 84 square factors and two distinguished factors,',
          len(factors), 'letters freely cancel.')
    print('Transporter:', *C)
    print('One-based action (1 2)(6 7). After the corner exchange, (6 7).')


def solve(w, i):
    require(sum(abs(y) == number(i) for y in w) == 1, 'pivot not unique')
    z = w if i in w else inv(w)
    t = z.index(i)
    return inv(z[t+1:]+z[:t])


def derive(rows, recipe):
    source, *operations = recipe
    w = known(source, rows)
    if operations and type(operations[0]) is int:
        i, j = operations
        rhs = solve(known(j, rows), i)
        repl = {i: rhs, -i: inv(rhs)}
        return norm(x for k in w for x in repl.get(k, (k,)))
    for at, j, k in operations:
        w = turn(w, at)
        r = turn(known(j, rows), k)
        split = len(r)//2 + 1
        require(w[:split] == r[:split], 'overlap')
        w = trim(inv(r[split:])+w[split:])
    return norm(w)


def lift(points, active, P, rows, base, paths, selected):
    require(base in points and len(paths) == len(points), 'wrong base/fibre')
    section = dict(zip(points, map(tuple, paths)))
    require(not section[base], 'root path')
    require(all(abs(x) in active for s in paths for x in s), 'inadmissible path')
    require(all(trace(P, w)[base] == i for i, w in section.items()), 'path endpoints')
    transitions = {}
    newP = {}
    for i in points:
        for x in active:
            j = P[x][i]
            require(j in points, 'orbit not closed')
            z = cancel(section[i]+(x,)+inv(section[j]))
            y = 0
            if z:
                y = len(newP)+1
                newP[y] = trace(P, z)
                require(newP[y][base] == base, 'nonstabilizing generator')
            transitions[i, x] = j, y
            transitions[j, -x] = i, -y
    lifted = []
    for j, point in selected:
        p = point
        word = []
        for x in known(j, rows):
            require(abs(x) in active, 'lift uses eliminated letter')
            p, y = transitions[p, x]
            if y:
                word.append(y)
        require(p == point, 'unclosed lift')
        lifted.append(norm(word))
    return [i for i in points if i != base], newP, lifted


def order(data, roots, P):
    points = list(range(9))
    stages = data['levels']
    require(len(stages) == 9, 'number of levels')
    require(stages[0]['in'] == [[i] for i in range(len(roots))], 'initial order')
    rows = list(map(norm, roots))
    size = 1
    print(' d  generators  equations  eliminations  survivors')
    for k, stage in enumerate(stages):
        for recipe in stage['proof']:
            rows.append(derive(rows, recipe))
        alive = set(P)
        for x, j in stage['elim']:
            w = known(j, rows)
            require(all(abs(y) in alive for y in w), 'stale pivot')
            require(trace(P, solve(w, x)) == P[x], 'pivot monodromy')
            alive.remove(x)
        active = sorted(alive)
        require(active == stage['alive'], 'unaccounted generator')
        for w in rows:
            require(w and trace(P, w) == tuple(range(9)), 'derived monodromy')
        print('%2d %10d %10d %13d %10d' %
              (len(points), len(P), len(rows), len(stage['elim']), len(active)))
        if k+1 == len(stages):
            require(len(points) == len(active) == 1, 'last generators')
            x = active[0]
            require(known(stage['sq'], rows) == (-x, -x), 'last square')
            size *= 2
        else:
            size *= len(points)
            points, P, rows = lift(points, active, P, rows, stage['base'],
                                   stage['paths'], stages[k+1]['in'])
    require(size == 2*factorial(9), 'order')
    print('Bound for the strip quotient:', size)
    return size


def read():
    return json.loads((HERE/'strip9.json').read_text(encoding='ascii'))


def verify(data):
    roots, P = grid(data)
    clasp(roots, P, data['commutator'])
    return order(data, roots, P)


if __name__ == '__main__':
    verify(read())
