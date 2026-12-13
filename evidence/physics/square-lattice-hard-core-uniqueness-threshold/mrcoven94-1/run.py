"""Integer certificates for the two sides of the square-lattice threshold."""

import json
from array import array
from fractions import Fraction as Q
from math import isqrt

import numpy as np


def require(ok):
    if not ok:
        raise ArithmeticError("certificate failed")


def automaton(radius, budget, shorter):
    """Deleted sites as bit sets. In child coordinates the parent is (-1,0)."""
    width = 2 * radius + 3

    def bit(x, y=0):
        return 1 << ((radius + y) * width + radius + x)

    root = bit(0)

    def neighbors(a):
        return (a << 1) | (a >> 1) | (a << width) | (a >> width)

    def bits(s):
        while s:
            t = s & -s
            yield t
            s -= t

    points = [
        (x, y)
        for x in range(-radius, radius + 1)
        for y in range(-radius, radius + 1)
        if abs(x) + abs(y) <= radius
    ]
    reflect = {bit(x, y): bit(x, -y) for x, y in points}
    maps = []
    for dx, dy in ((1, 0), (0, 1), (0, -1)):
        trans = {}
        for x, y in points:
            a, b = x * dx + y * dy - 1, y * dx - x * dy
            if abs(a) + abs(b) <= radius:
                trans[bit(x, y)] = bit(a, b)
        maps.append((bit(dx, dy), trans))

    def trim(s, limit):
        free, wall = root, 0
        for _ in range(limit):
            free |= neighbors(free)
            wall |= free & s
            free &= ~s
            if radius < 7 and wall.bit_count() >= budget:
                break
        if radius == 7 and wall.bit_count() > budget:
            near = root
            for _ in range(limit):
                near |= neighbors(near)
                if (wall & near).bit_count() >= budget:
                    wall &= near
                    break
        return min(wall, sum(reflect[t] for t in bits(wall)))

    # The inner loop resolves the forward part of shell two. A state
    # before resolution is a group, after resolution it is a mask.
    shell = [bit(x, y) for x, y in points if abs(x) + abs(y) == 2 and x >= 0]
    masks, ids, groups, rows = [], {}, {}, []
    alternatives = []

    def group(key):
        if key not in groups:
            options = [key]
            for z in shell:
                if not key & z:
                    options += [s | z for s in options]
            indices = set()
            for s in options:
                w = trim(s, radius if s == key else shorter)
                if w not in ids:
                    ids[w] = len(masks)
                    masks.append(w)
                indices.add(ids[w])
            groups[key] = len(alternatives)
            alternatives.append(sorted(indices))
        return groups[key]

    # Children of a full-degree query, in cyclic order.
    for y in (0, 1):
        for z in (0, 1):
            group(trim(bit(-1) | y * bit(-1, 1) | z * bit(-1, -1), radius))
    for mask in masks:
        deleted = mask | root
        row = []
        for v, rotation in maps:
            if v & deleted:
                row.append(-1)
            else:
                child = sum(rotation.get(t, 0) for t in bits(deleted))
                row.append(group(trim(child, radius)))
                deleted |= v
        rows.append(row)
    offsets = np.cumsum([0] + list(map(len, alternatives)))[:-1]
    cases = np.array(rows, dtype=np.int32)[[i for a in alternatives for i in a]]
    degree = (cases >= 0).sum(1)
    require(
        np.array_equal(
            np.maximum.reduceat(degree, offsets), np.minimum.reduceat(degree, offsets)
        )
    )
    return cases, offsets, degree[offsets]


Z = 10**6


def logq(x):
    """Absolute error < 2/Z. Range reduction and the atanh series."""

    def small(y):
        t = (y - 1) / (y + 1)
        return 2 * sum(t**j / j for j in range(1, 26, 2))

    k = 0
    while x >= 2:
        x /= 2
        k += 1
    while x < 1:
        x *= 2
        k -= 1
    require(abs(k) <= 32)
    return int((small(x) + k * small(Q(2))) * Z)


def grid(lo, hi, n, u):
    cuts = [lo / (1 + hi) ** i for i in range(4)]
    xs = sorted({hi * i * i / (n * n) for i in range(n + 1)} | set(cuts))
    xs = [x for x in xs if x >= cuts[3]]
    h = np.array([logq(1 + x) for x in xs], dtype=np.int64)
    p = np.array([int(Z * x / (1 + x)) for x in xs])
    require(np.all(np.diff(h) > 0))
    require(np.all(p[1:] > 0) and (not lo or p[0] > 0))
    s = np.array([logq(hi / x) if x else 0 for x in xs])
    shift = logq(lo / hi) if lo else 0
    pos = np.maximum(u, 0)[:, None]
    neg = np.minimum(u, 0)[:, None]
    # A is an upper bound on u log(lambda / R), in fixed point.
    A = (s * pos + (s + shift) * neg + 4 * np.abs(u[:, None])) // Z + 1
    if not lo:
        A[:, 0] = np.where(u == 0, 0, 100 * Z)
    require(np.abs(A).max() <= 100 * Z)
    width2 = (np.diff(h) + 4) ** 2
    # Curvature contribution in addition to the child intercept sum.
    rem = pos * Z // np.maximum(1, p[:-1]) + np.maximum(A[:, 1:], A[:, :-1]) + 1
    if not lo:
        rem[:, 0] = 0
    require(width2.max() < 10**9)
    return h, p, A, width2, rem, np.array([logq(1 + x) for x in cuts])


def certify(graph, lo, hi, n, m, extra=False, initial=None):
    cases, offsets, degree = graph
    u = np.array(
        sorted(
            {
                i * Z // m
                for i in (
                    range(-2 * m, 4 * m + 1, 2)
                    if extra
                    else range(-m if lo else 0, 3 * m + 1, 2)
                )
            }
            | {0, 3 * Z, 4 * Z}
        ),
        dtype=np.int64,
    )
    h, p, A, width2, rem, cuts = grid(lo, hi, n, u)
    midcost = (A[:, :-1] + A[:, 1:]) // 2
    diff = np.diff(midcost, axis=0).astype(np.int32)
    cut = cuts[degree]
    exclude = h[None, :] < cut[:, None]
    j = np.arange(len(h) - 1)
    F = np.maximum(-u * cut[:, None], -u * h[-1]) // Z + Z

    def update(values, cases, offsets, exclude):
        B = np.maximum.reduceat(
            sum(values[col] for col in cases.T), offsets, axis=0, dtype=np.int32
        )
        # Choose a common child slope in each cell. Optimality is irrelevant.
        left = np.zeros((len(offsets), len(j)), dtype=np.int32)
        right = left + len(u) - 1
        db = np.diff(B, axis=1)
        for _ in range((len(u) - 1).bit_length()):
            mid = np.minimum((left + right) // 2, len(u) - 2)
            test = np.take_along_axis(db, mid, axis=1) + diff[mid, j] < 0
            left = np.where(test, mid + 1, left)
            right = np.where(test, right, mid)
        if not lo:
            left[:, 0] = 0
        b = np.take_along_axis(B, left, axis=1).astype(np.int64)
        curvature = np.maximum(0, b + rem[left, j])
        require(np.all(curvature < 8 * 10**18 // width2))
        error = curvature * width2 // (8 * Z * Z) + 40

        require(np.all(A[left, j] >= -10 * Z) and np.all(A[left, j + 1] >= -10 * Z))

        def endpoint(i, b=b, left=left, error=error):
            val = b + A[left, j + i]
            p_eff = np.where(val > 0, p[j + i] + 1, p[j + i])
            return val * p_eff // Z + error

        a, z = endpoint(0), endpoint(1)
        z[exclude[:, :-1]] = -100 * Z
        G = np.maximum(
            np.hstack((a, np.zeros_like(a[:, :1]))),
            np.hstack((np.zeros_like(z[:, :1]), z)),
        )
        G = np.where(exclude, -100 * Z, np.maximum(0, G))
        require(G.max() < 100 * Z)
        G = G.astype(np.int32)
        target = np.stack(
            [(G - (h * t // Z).astype(np.int32)).max(1) + 12 for t in u], axis=1
        )
        return target

    if initial is not None:
        old, slopes = initial
        F = np.stack([old[:, np.abs(slopes - t).argmin()] for t in u], axis=1)

    for step in range(55):
        require(np.abs(F).max() < 8 * Z)
        values = np.vstack((F, np.zeros(len(u), dtype=np.int64))).astype(np.int32)
        target = np.empty_like(F)
        for i in range(0, len(offsets), 2048):
            stop = i + 2048
            end = offsets[stop] if stop < len(offsets) else len(cases)
            target[i:stop] = update(
                values,
                cases[offsets[i] : end],
                offsets[i:stop] - offsets[i],
                exclude[i:stop],
            )
        if np.all(target <= F):
            return
        if extra and initial is None and step == 19:
            return F, u
        if extra:
            F = target if initial is None or step < 16 else np.maximum(F, target + 3)
        else:
            F = target if step < 26 else np.maximum(F, target + 5)
    raise ArithmeticError("no strict contraction")


def lower():
    start = Q(0)
    for parameters, bands in [
        ((4, 8, 4), [(250, 70, 40), (265, 85, 50), (270, 120, 58), (272, 130, 64)]),
        ((5, 10, 5), [(276, 96, 48)]),
        ((6, 7, 5), [(279, 115, 60)]),
    ]:
        graph = automaton(*parameters)
        for end, n, m in bands:
            certify(graph, start, Q(end, 100), n, m)
            start = Q(end, 100)
    graph = automaton(7, 7, 7)
    end = Q(113, 40)
    initial = certify(graph, start, end, 65, 19, True)
    if initial is not None:
        certify(graph, start, end, 162, 40, True, initial)
    return end


def contours(limit):
    """Mixed even-grid edges. State words have a leading ternary 1."""
    width = 2 * limit + 9
    directions = (1, width, -1, -width)
    origin = width * (limit + 4) + limit + 4
    states = {}
    edges = array("i")

    def visit(word, x, d, inside, outside, used, k):
        a, b = directions[d], directions[(d + 1) % 4]
        dy, dx = divmod(x - origin + width // 2, width)
        if k + abs(dx - width // 2) + abs(dy) > limit:
            return
        states[word] = len(states)
        used |= 1 << (4 * x + d)
        allowed = 0
        for i in range(3):
            t = (d + 1 - i) % 4
            y = (x, x + b, x + a + b)[i]
            z = y + directions[t]
            if used >> (4 * y + t) & 1:
                continue
            U = inside | (1 << y)
            if i == 2:
                U |= 1 << (x + b)
            V = outside | (1 << z)
            if U & V:
                continue
            # R marks the lower left corners of squares touching V.
            R = V | (V >> 1)
            R |= R >> width
            bad = R & (R << 1)
            bad &= bad << width
            if U & bad:
                continue
            allowed |= 1 << i
            visit(word * 3 + i, y, t, U, V, used, k + 1)
        edges.append(8 * states[word] + allowed)

    visit(1, origin, 0, 1 << origin, 2 << origin, 0, 0)
    dest = np.full((len(states), 3), len(states), dtype=np.int32)
    words = np.array(list(states), dtype=np.int64)
    for entry in edges:
        row = entry // 8
        for i in range(3):
            if entry >> i & 1:
                v = 3 * int(words[row]) + i
                if v not in states:
                    a = 1
                    while 3 * a <= v:
                        a *= 3
                    while v not in states:
                        a //= 3
                        v = a + v % a
                dest[row, i] = states[v]
    states.clear()
    return words % 9, dest


def upper():
    activity = Q(97, 20)
    w, T = contours(20)
    scale = 100000
    p = 1 + int(scale * activity / (1 + activity))
    q = 1 + isqrt(p * scale)
    denom = isqrt(int(scale**2 * (1 + activity)))
    # Charge the preceding digit on seeing its right neighbor.
    normal = np.where((w % 3 == 2) & (w != 8), p, scale)
    corner = np.where(w == 2, q, normal)
    v = np.full(len(w) + 1, 10**8, dtype=np.int64)
    v[-1] = 0
    for _ in range(100):
        require(v.max() < 10**12)
        s = v[T[:, 0]] * corner + (v[T[:, 1]] + v[T[:, 2]]) * normal
        if np.all(s < denom * v[:-1]):
            return activity
        v[:-1] = 1 + s // denom
    raise ArithmeticError("contour sum did not contract")


if __name__ == "__main__":
    print(json.dumps({"interval": [str(lower()), str(upper())]}))
