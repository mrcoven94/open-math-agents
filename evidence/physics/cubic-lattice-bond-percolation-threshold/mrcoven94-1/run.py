"""Exact finite certificates for cubic bond percolation."""

import os

for variable in (
    "OPENBLAS_NUM_THREADS",
    "OMP_NUM_THREADS",
    "MKL_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
):
    os.environ[variable] = "1"

import json
from collections import deque
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from math import comb

import numpy as np


def require(ok):
    if not ok:
        raise ArithmeticError("certificate failed")


def transport(supply, demand, neighbours):
    """Integral max flow on the order graph. Verify all demands can be met."""
    n = len(supply)
    src, sink = n, n + 1
    graph = [[] for _ in range(n + 2)]

    def add(i, j, capacity):
        forward = [j, capacity, len(graph[j])]
        graph[j].append([i, 0, len(graph[i])])
        graph[i].append(forward)

    total = sum(supply)
    require(total == sum(demand))
    for i, (s, d) in enumerate(zip(supply, demand)):
        add(src, i, s)
        add(i, sink, d)
        for j in neighbours(i):
            add(i, j, total)

    def send(i, amount):
        if i == sink:
            return amount
        while ptr[i] < len(graph[i]):
            edge = graph[i][ptr[i]]
            j, cap, rev = edge
            if cap and depth[j] == depth[i] + 1:
                pushed = send(j, min(cap, amount))
                if pushed:
                    edge[1] -= pushed
                    graph[j][rev][1] += pushed
                    return pushed
            ptr[i] += 1
        return 0

    while total:
        depth = [-1] * (n + 2)
        queue = deque([src])
        depth[src] = 0
        while queue:
            i = queue.popleft()
            for j, cap, _ in graph[i]:
                if cap and depth[j] < 0:
                    depth[j] = depth[i] + 1
                    queue.append(j)
        require(depth[sink] >= 0)
        ptr = [0] * (n + 2)
        while pushed := send(src, total):
            total -= pushed


def upper():
    # The positive types are listed by count and then by inclusive span.
    types = [(0, 0), (1, 1)] + [(n, s) for n in range(2, 7) for s in range(n, 7)]
    unit = 10**8
    tail = [
        14341844,
        4913840,
        1445644,
        368882,
        103373,
        2925288,
        1863721,
        812630,
        398669,
        535808,
        488219,
        455852,
        88658,
        231484,
        75889,
    ]
    weights = [unit, unit - sum(tail)] + tail
    require(len(weights) == len(types) and min(weights) > 0)

    p, den = 332939, 1000000
    q = den - p
    H = 28
    # Exact lower model for available height count. Send overflow to zero.
    heights = [0] * (H + 1)
    for (n, s), mass in zip(types[1:], weights[1:]):
        gap = s - n
        for g in range(gap + 1):
            # min(gap, sum of two independent geometric run lengths)
            a = ((g + 1) * q * q if g < gap else den * (den + g * q)) * p**g
            for h in range(n + g, H + 1):
                r = h - n - g
                heights[h] += mass * a * (r + 1) * q * q * p**r * den ** (H + n - h)
    heights[0] = unit * den ** (H + 4) - sum(heights)
    require(heights[0] >= 0)

    def exits(h):
        # Packing heights consecutively only reduces the span of any subset.
        out = [q**h, h * p * q ** (h - 1) if h else 0] + [0] * (len(types) - 2)
        for n in range(2, h + 1):
            for s in range(n, h + 1):
                i = types.index((min(6, n), min(6, s)))
                out[i] += (h - s + 1) * comb(s - 2, n - 2) * p**n * q ** (h - n)
        require(sum(out) == den**h)
        return [x * den ** (H - h) for x in out]

    table = [exits(h) for h in range(H + 1)]
    triples = list(combinations_with_replacement(range(len(types)), 3))
    index = {t: i for i, t in enumerate(triples)}
    supply, demand = [], []
    for t in triples:
        i, j, k = t
        mult = len(set(permutations(t)))
        raw = sum(w * a[i] * a[j] * a[k] for w, a in zip(heights, table))
        supply.append(mult * raw * (20000000 * unit) ** 3)
        b = [weights[l] * (10000001 if l else 9999999) for l in t]
        demand.append(mult * b[0] * b[1] * b[2] * unit * den ** (4 * H + 4))

    def neighbours(i):
        for j, a in enumerate(triples[i]):
            for b in range(a):
                if all(u <= v for u, v in zip(types[b], types[a])):
                    t = list(triples[i])
                    t[j] = b
                    yield index[tuple(sorted(t))]

    transport(supply, demand, neighbours)
    return "0.33294"


W = 12
Q = 10**7
steps = np.array([1, -1, 32, -32, 1024, -1024], dtype=np.int32)


def floor(x):
    return x.numerator // x.denominator


def ceil(x):
    return -floor(-x)


def logcost(a):
    return sum(a**j / j for j in range(1, 12))


@lru_cache(None)
def templates(s):
    k = 2 + s % 2
    paths = {}
    for walk in product(steps.tolist(), repeat=k):
        a = [0]
        for d in walk:
            a.append(a[-1] + d)
        if len(set(a)) != k + 1:
            continue
        paths.setdefault(a[-1], []).append((a[1], a[-2]))
    base = max(map(len, paths.values()))
    tab = np.zeros((8 * 1024, base, 2), np.int32)
    for d, l in paths.items():
        tab[d, : len(l)] = l
    return tab


def tests(X, s):
    # X starts at the test anchor, includes the opposite endpoint at s
    t = templates(s)
    d = X[:, s] - X[:, 0]
    ids = np.flatnonzero(abs(d) <= 3100)
    h = t[d[ids]]
    u, v = np.nonzero(h[:, :, 0])
    r = ids[u]
    a, b = h[u, v].T + X[r, 0]
    good = np.ones(len(a), bool)
    for j in range(1, X.shape[1]):
        good &= (X[r, j] != a) & (X[r, j] != b)
    return r[good], a[good], b[good]


def scatter(cost, r, v):
    np.add.at(cost, r, v)


def pairs(cost, T, U, s, t, l, fee):
    # [0,s] with [l-t,l]
    R, A, B = T
    S, C, D = U
    if len(S) == 0 or len(R) == 0:
        return
    # join on path ID
    if s == t == l:
        for h in range(1, templates(s).shape[1]):
            i = np.flatnonzero(R[h:] == R[:-h])
            if not len(i):
                break
            j = i + h
            charge(cost, R[i], A[i], B[i], B[j], A[j], s, t, l, fee)
    else:
        z = np.bincount(S, minlength=len(cost))
        m = z[R]
        i = np.repeat(np.arange(len(R)), m)
        if not len(i):
            return
        j = np.arange(len(i)) + np.repeat(z.cumsum()[R] - m.cumsum(), m)
        charge(cost, R[i], A[i], B[i], C[j], D[j], s, t, l, fee)


def charge(cost, r, a, b, c, d, s, t, l, fee):
    # c,d are near the right, left endpoint of second path respectively
    tie = s in (2, 3) and t in (2, 3) and l == t
    shared = (a == d).astype(np.int8) if t == l else np.zeros(len(a), np.int8)
    if s == l:
        shared += b == c
    if s + t == l:
        shared += b == d
    if s % 2 and t % 2:
        shared += ((a == c) & (b == d)) | ((a == d) & (b == c))
    scatter(cost, r, fee[s, t, int(tie), shared])


def scores(X, p, fee, solo, budget):
    l = X.shape[1] - 1
    cost = np.zeros(len(X), np.int64)
    if l >= 3 and l % 2:
        chord = np.isin(X[:, l], steps)
        cost[chord] += floor(Q * logcost(p)) - 2 * budget.get(l, 0)
    left = {}
    right = {}
    for s in range(2, min(l, 6) + 1):
        left[s] = tests(X, s)
        right[s] = (
            tests(X[:, ::-1], s) if s < l else (left[s][0], left[s][2], left[s][1])
        )
        if s == l:
            scatter(cost, left[s][0], solo[s])
        else:
            # First collision in either direction
            for Y in (X, X[:, ::-1]):
                r, a, b = tests(Y[:, :-1], s)
                hit = (a == Y[r, l]) | (b == Y[r, l])
                scatter(cost, r[hit], -solo[s])
    for s, T in left.items():
        for t, U in right.items():
            if s + t != l and s != l and t != l and not (s % 2 and t % 2):
                continue
            pairs(cost, T, U, s, t, l, fee)
    # Nested spans with a common interior bond
    if l == 5:
        r, a, b = left[5]
        hit = np.isin(a - X[r, 4], steps) & np.isin(b - X[r, 1], steps)
        scatter(cost, r[hit], fee[5, 3, 0, 1])
    # Extra two-bond contacts between consecutive visits to a star.
    for s in range(8, l + 1, 2):
        if s == l:
            r, a, _ = contacts(X, s)
            scatter(cost, r, solo[s])
        else:
            for Y in (X, X[:, ::-1]):
                r, a, _ = contacts(Y[:, :-1], s)
                scatter(cost, r[a == Y[r, l]], -solo[s])
    return cost


def contacts(X, s):
    r, a, b = tests(X, s)
    keep = np.ones(len(r), bool)
    for j in range(2, s, 2):
        keep &= ~np.isin(X[r, j] - a, steps)
    return r[keep], a[keep], b[keep]


def excess(X, solo, budget):
    # X from -6 to 6
    loss = np.zeros(len(X), np.int64)
    sides = []
    for Y in (X[:, 6:], X[:, 6::-1]):
        amt = np.zeros((len(X), 6, 3), np.int64)
        for s in range(2, 7):
            r, a, _ = tests(Y[:, : s + 1], s)
            u = np.searchsorted(np.sort(steps), a - Y[r, 0])
            scatter(amt, (r, u, 0 if s % 2 == 0 else (s - 1) // 2), solo[s])
        sides.append(amt)
    for A, B in (sides, sides[::-1]):
        v = (
            np.maximum(A[:, :, 0], solo[8])
            + A[:, :, 1]
            + A[:, :, 2]
            + B[:, :, 1]
            + B[:, :, 2]
        )
        x = B[:, :, 2] - budget[9]
        y = B[:, :, 2] + B[:, :, 1] - budget[11]
        loss += np.maximum(0, np.maximum(np.maximum(x, y), v - budget[13])).sum(1)
    return loss


def fees(p):
    solo = {}
    fee = np.zeros((8, 8, 2, 4), np.int64)
    for s in range(2, 7):
        k = 2 + s % 2
        a = p**k / (2 if k == s else 1)
        solo[s] = floor(Q * logcost(a))
        for t in range(2, 7):
            m = 2 + t % 2
            b = p**m / (2 if m == t else 1)
            for same in range(2):
                for shared in range(4):
                    if same or shared:
                        val = a * b / p**shared / (1 - max(a, b))
                        if same:
                            val *= 2 if shared else F(4, 3)
                        fee[s, t, same, shared] = -ceil(Q * val)
    base = p**2 * (1 - p) ** 4
    pair = p**5 / (1 - p**3)
    require(base > 24 * pair)
    solo[8] = floor(Q * (base - 8 * pair))
    solo[10] = solo[12] = floor(Q * (base - 16 * pair))
    return fee, solo


def make(p):
    fee, solo = fees(p)
    budget = {9: solo[5] * 2, 11: solo[5] * 3, 13: floor(Q * logcost(p)) // 2}
    n = np.array([2], np.int8)
    X = np.array([[0, 1]], np.int32)
    code = np.zeros(1, np.int64)
    for l in range(2, W + 1):
        if l == W:
            oldcode = code
        u, d = np.nonzero(np.arange(6) <= n[:, None])
        x = X[u, -1] + steps[d]
        ok = np.ones(len(u), bool)
        for j in range(l - 2, -1, -2):
            ok &= X[u, j] != x
        u, d, x = u[ok], d[ok], x[ok]
        X = np.column_stack([X[u], x])
        code = code[u] * 6 + d
        if l == W:
            mult = np.where(d == n[u], 6 - n[u], 1)
            src = u
        n = np.maximum(n[u], 2 + (d.astype(np.int8) // 2) * 2)
        C = np.empty(len(X), np.int64)
        for i in range(0, len(C), 40000):
            Y = X[i : i + 40000]
            val = scores(Y, p, fee, solo, budget)
            if l == 12:
                val -= excess(Y, solo, budget)
            C[i : i + len(Y)] = val
        if l == 2:
            agg = C
        else:
            agg = agg[u] + C
    dest = np.empty(len(X), np.int32)
    for i in range(0, len(X), 100000):
        Y = X[i : i + 100000]
        a = np.zeros((len(Y), 6), np.int8)
        b = np.zeros(len(Y), np.int8)
        z = np.zeros(len(Y), np.int64)
        ix = np.arange(len(Y))
        for j in range(2, W + 1):
            d = np.argsort(steps)[
                np.searchsorted(np.sort(steps), Y[:, j] - Y[:, j - 1])
            ]
            r = np.flatnonzero(a[ix, d] == 0)
            a[r, d[r]] = b[r] + 1
            a[r, d[r] ^ 1] = b[r] + 2
            b[r] += 2
            z = z * 6 + a[ix, d] - 1
        t = np.searchsorted(oldcode, z)
        require(np.all(oldcode[t] == z))
        dest[i : i + len(t)] = t
    return src, dest, mult, agg


def exponential(c):
    """Upper rounding at scale 10**9 for exp(-c/Q)."""
    require(c.min() >= -Q and c.max() <= Q)
    unit = 10**9
    # e^x <= 1+x+x^2/2+x^3/6+x^4/12 on |x|<=1/64.
    v = c.astype(np.int64)
    den = 64 * Q

    # Horner evaluation with an interval for each multiplier
    lo = unit // 12
    hi = lo + 1
    for f in [6, 2, 1, 1]:
        x, y = -v * lo, -v * hi
        lo = (unit // f) + np.minimum(x, y) // den
        hi = -((-unit) // f) - ((-np.maximum(x, y)) // den)
    for _ in range(6):
        require(hi.min() > 0 and hi.max() < 2 * unit)
        hi = (hi * hi + unit - 1) // unit
    return hi


def certify(p, src, dest, mult, cost):
    unit = 10**9
    u = exponential(cost)
    require(u.min() > 0 and u.max() < 3 * unit)
    coeff = (u * p.numerator + p.denominator - 1) // p.denominator * mult
    size = int(src[-1]) + 1
    require(len(src) == len(dest) and dest.max() < size)
    starts = np.searchsorted(src, np.arange(size + 1))
    rows = np.flatnonzero(np.diff(starts))
    require(np.all(np.add.reduceat(coeff, starts[rows]) < 4 * unit))
    v = np.full(size, unit, np.int64)
    for _ in range(90):
        z = np.zeros(size, np.int64)
        z[rows] = np.add.reduceat(coeff * v[dest], starts[rows])
        if np.all(z < unit * v):
            return
        scale = (z.max() + unit - 1) // unit
        v = np.minimum(unit, z // scale + 1)
    raise ArithmeticError("no contraction")


def lower():
    p = F(22611, 100000)
    certify(p, *make(p))
    return "0.22610"


if __name__ == "__main__":
    print(json.dumps({"interval": [lower(), upper()]}))
