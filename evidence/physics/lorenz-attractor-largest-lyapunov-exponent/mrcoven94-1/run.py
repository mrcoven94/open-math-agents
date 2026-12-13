"""Exponential moments on arcs of the Lorenz flow."""

import os

for name in (
    "OPENBLAS_NUM_THREADS",
    "OMP_NUM_THREADS",
    "MKL_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
):
    os.environ[name] = "1"
import numpy as np
import json
from fractions import Fraction as Q

np.seterr(over="raise", invalid="raise", divide="raise")


def check(c, *why):
    if not np.all(c):
        k = np.flatnonzero(~np.asarray(c))[0]
        raise ArithmeticError(
            k,
            *[
                a.flat[k] if isinstance(a, np.ndarray) and a.size > k else a
                for a in why
            ],
        )


def square(x):
    return x * x


def root(x):
    a = np.sqrt(x) * (1 + 1e-12) + 1e-60
    check(a * a >= x * (1 + 1e-13))
    return a


def expo(x):
    # upper for 0..2
    check((x >= 0) & (x < 2), x)
    z = 1.0 + x / 18
    for i in range(17, 0, -1):
        z = 1 + x * z / i
    return z + 1e-11


# Spatial monomial basis. The last bucket of terms collects omitted products.
ix = [
    (0, 0),
    (1, 0),
    (2, 0),
    (3, 0),
    (4, 0),
    (0, 1),
    (1, 1),
    (2, 1),
    (0, 2),
    (1, 2),
    (0, 3),
]
m = len(ix)


def products(i, j):
    a, b = ix[i]
    c, d = ix[j]
    return ix.index((a + c, b + d)) if (a + c, b + d) in ix else m


terms = [
    [(i, j) for i in range(m) for j in range(m) if products(i, j) == k]
    for k in range(m + 1)
]


def norm(x, y, z):
    return root(square(1.5 * x) + y * y + z * z)


def step(p, e, h, n=20):
    """Enclose the analytic flow on complex parameter bidiscs in parallel.
    Axes of a are coordinate, spatial monomial, time power, box.
    e bounds the error in the norm with weight 1.5 on the first coordinate.
    """
    a = np.empty((3, m, n + 1, len(h)))
    a[:, :, 0] = p
    x, y, z = a
    for l in range(n):
        b = h / (l + 1)
        x[:, l + 1] = 10 * b * (y[:, l] - x[:, l])
        y[:, l + 1] = b * (28 * x[:, l] - y[:, l])
        z[:, l + 1] = -b * (8 / 3) * z[:, l]
        for k in range(m):
            for i, j in terms[k]:
                y[k, l + 1] -= b * np.einsum("ij,ij->j", x[i, : l + 1], z[j, l::-1])
                z[k, l + 1] += b * np.einsum("ij,ij->j", x[i, : l + 1], y[j, l::-1])
    # residual
    aa = abs(a)
    X, Y, Z = aa.sum(axis=2)
    B = aa[:, :, n].sum(axis=1)
    # high time
    high = aa.sum(axis=1)
    C = np.einsum("ij,kij->kj", high[0], np.cumsum(high[1:, ::-1], axis=1))
    defect = h * (
        norm(10 * (B[0] + B[1]), 28 * B[0] + B[1] + C[1], C[0] + 8 / 3 * B[2]) / (n + 1)
    )
    # Integrated residual from discarded spatial monomials
    d0 = 0
    d1 = 0
    for i, j in terms[m]:
        d0 += X[i] * Y[j]
        d1 += X[i] * Z[j]
    space = h * root(d0 * d0 + d1 * d1)
    # Floating point residual and cost of evaluating the polynomial at time 1.
    U, V, W = aa.sum(axis=(1, 2))
    check((U < 100) & (V < 100) & (W < 100))
    ro = 6e-15 * norm(U, V, W) + 1.6e-14 * h * norm(
        10 * (U + V), 28 * U + V + U * W, 3 * W + U * V
    )
    # norm Jacobian
    dx, dy, dz = aa[:, 0, 1:].sum(axis=1)
    sx, sy, sz = aa[:, 1:].sum(axis=(1, 2))
    L = (
        (
            -11
            + root(
                81
                + square(abs(15 + (28 - p[2, 0]) / 1.5) + (dz + sz) / 1.5)
                + square((abs(p[1, 0]) + dy + sy) / 1.5)
            )
        )
        / 2
        + sx
        + 0.02
    )
    E = expo(h * np.maximum(0, L)) * (e + defect + space + ro + 1e-50) * (1 + 1e-11)
    check(E < 0.005, E)
    return a.sum(axis=2), E


def mul(a, b):
    c = np.zeros_like(a)
    for k in range(m):
        for i, j in terms[k]:
            c[k] += a[i] * b[j]
    return c


def miss(a, b):
    c = 0
    for i, j in terms[m]:
        c = c + abs(a[i]) * abs(b[j])
    return c


def shift(p, d, n=9, validate=False):
    """One step with a polynomial time increment d, using a full Lipschitz bound."""
    a = np.zeros((3, m, n + 1, len(d[0])))
    a[:, :, 0] = p
    x, y, z = a
    for l in range(n):
        b = 1 / (l + 1)
        r = 10 * (y[:, l] - x[:, l])
        s = 28 * x[:, l] - y[:, l]
        t = -(8 / 3) * z[:, l]
        for k in range(m):
            for i, j in terms[k]:
                s[k] -= np.einsum("ij,ij->j", x[i, : l + 1], z[j, l::-1])
                t[k] += np.einsum("ij,ij->j", x[i, : l + 1], y[j, l::-1])
        x[:, l + 1] = b * mul(d, r)
        y[:, l + 1] = b * mul(d, s)
        z[:, l + 1] = b * mul(d, t)
    if not validate:
        return a.sum(axis=2)
    A = abs(a)
    X, Y, Z = A.sum(axis=2)
    D = abs(d).sum(axis=0)
    B = A[:, :, n].sum(axis=1)
    high = A.sum(axis=1)
    C = np.einsum("ij,kij->kj", high[0], np.cumsum(high[1:, ::-1], axis=1))
    err = (
        D
        * norm(10 * (B[0] + B[1]), 28 * B[0] + B[1] + C[1], C[0] + 8 / 3 * B[2])
        / (n + 1)
    )
    err += D * norm(0, miss(X, Z), miss(X, Y))
    err += norm(
        miss(d, 10 * (X + Y)),
        miss(d, 28 * X + Y + mul(X, Z)),
        miss(d, mul(X, Y) + 8 / 3 * Z),
    )
    return a.sum(axis=2), err, A.sum(axis=(1, 2))


F = [
    35.31535447069163,
    7.64226232120736,
    0.634775941413833,
    0.05231892070716484,
    -0.002071027769859379,
    -0.015747410585268528,
    -0.0033908083039051575,
    0.008879931171140014,
    0.004830187509134865,
    -0.003601347169265014,
    -0.00449950966953287,
    0.0006678756314632866,
    0.002485572595626625,
    0.0002213361008150463,
    -0.0007427121629904239,
    -0.00011353763447067968,
    8.13804437126017e-05,
]
G = [
    35.31818080927168,
    7.625079864858467,
    0.6742711373127755,
    0.01544245988893011,
    -0.0022094652021448355,
    0.003805985729777054,
    -0.003449861075793698,
    -0.0011251673571698929,
    -0.0030008217183226486,
    0.022800940690900842,
    0.014645324881967875,
    -0.11669025980361149,
    -0.08484877040139491,
    0.4074124313349347,
    0.29925692820596206,
    -0.9215977134801315,
    -0.6990078817119154,
    1.357616007758468,
    1.061740746386021,
    -1.252137583292442,
    -1.0117315190054217,
    0.6572567262110949,
    0.5484008817456094,
    -0.14955444760145195,
    -0.12919074547725096,
]


def tmval(a, coef, origin=14.65, scale=5.15):
    x = a.copy()
    x[0] -= origin
    x /= scale
    r = abs(x).sum(0)
    check(r < 1.05, r)
    y = x * 0
    e = 0.0
    for c in reversed(coef):
        e = r * e + miss(x, y)
        y = mul(x, y)
        y[0] += c
    check(e < 0.01)
    return y, 1.000001 * e + np.where(r < 0.2, 1e-13, 3e-12)


def guess(p):
    # Only generates time mesh. All events subsequently enclosed.
    x, y, z = p[:, 0].copy()
    h = 0.003

    def f(a, b, c):
        return np.array([10 * (b - a), a * (28 - c) - b, a * b - 8 / 3 * c])

    t = 0 * x
    for i in range(600):
        a = np.array([x, y, z])
        k = h * f(x, y, z)
        l = h * f(*(a + k / 2))
        r = h * f(*(a + l / 2))
        s = h * f(*(a + r))
        u, v, w = a + (k + 2 * l + 2 * r + s) / 6
        g = x * (x - y)
        j = u * (u - v)
        hit = (g < 0) & (j >= 0) & (t == 0) & (z > 27) & (abs(x) > 8)
        t[hit] = h * (i + g[hit] / (g[hit] - j[hit]))
        x, y, z = u, v, w
        if np.all(t > 0):
            break
    check(t > 0)
    return t


def flight(p, e, n, entry=False):
    """Fixed steps, a polynomial event predictor, then a complex root test."""
    t = np.full_like(e, 0.66075) if entry else guess(p)
    h = t / n
    check((h > 0) & (h < 0.025), h)
    for j in range(n):
        p, e = step(p, e, h)
    d = np.zeros_like(p[0])
    r = p[0, 0] * p[1, 0] - 8 / 3 * p[2, 0] if entry else p[0, 0] * (27 - p[2, 0])
    for j in range(5):
        a = shift(p, d, 5)
        d -= (a[2] - 8 * np.eye(m, 1) if entry else a[1] - a[0]) / r
    a, err, s = shift(p, d, 9, True)
    D = abs(d).sum(axis=0)
    check((s[0] < 22) & (s[1] < 26) & (s[2] < 48) & (D < 0.006), *s, D)
    E = (e + 1.00001 * err + 1e-11) * expo(120 * D) * (1 + 1e-10)
    check(E < 0.001, E)
    d[0] += h * n
    if entry:
        check((abs(a[:2]).sum(axis=(0, 1)) < 0.065) & (abs(a[2, 0] - 8) < 0.001))
        gap = abs(a[2] - np.eye(m, 1) * 8).sum(0) + E
        tt = gap / 20
        check(tt < 0.00001)
        return a, d, E + 4 * tt, tt + 1e-14
    # |(y-x)' - X0(27-Z0)| on a short complex time disc
    X, Y, Z = a[:, 0]
    A, B, C = abs(a[:, 1:]).sum(axis=1) + E
    R = abs(X * (27 - Z))
    gap = abs(a[1] - a[0]).sum(axis=0) + 1.21 * E + 1e-13
    tt = gap * 1.2 / R
    check(
        (tt < 0.00002)
        & (R > 10)
        & (abs(X) < 20)
        & (abs(Z) < 45)
        & (A < 0.1)
        & (C < 0.25),
        tt,
        R,
        A,
        C,
    )
    delta = (
        (A + 0.001) * abs(27 - Z)
        + (abs(X) + A + 0.001) * (C + 0.012)
        + 11 * (gap + 0.016)
    )
    check(delta < 0.16 * R, delta, R, tt, X)
    ex = 0.67 * E + 1e4 * tt * tt + 1e-13
    ez = E + (abs(X * X - 8 / 3 * Z) + 7) * tt + 1e-13
    return a, d, ex, ez, tt + 1e-14


C0 = [14.792824573, 14.792108521]
LO, HI = 9.35, 19.855
cut = 0.00011
# (abscissa, ribbon half thickness in millionths, slope bound)
bands = np.array(
    [
        [9.30, 23, 0.0065],
        [9.8, 15, 0.004],
        [10.1, 10, 0.0018],
        [10.6, 7, 0.00016],
        [11, 6, 0.000036],
        [12, 3, 0.000018],
        [13, 1.8, 0.000018],
        [14, 0.85, 0.000018],
        [14.45, 0.42, 0.000018],
        [15.15, 0.42, 0.000019],
        [15.5, 0.9, 0.00003],
        [16, 1.5, 0.00007],
        [16.5, 2, 0.00015],
        [17.5, 3, 0.00016],
        [18.2, 5, 0.0004],
        [18.6, 9, 0.0014],
        [18.9, 13, 0.0049],
        [19.1, 23, 0.023],
        [19.23, 38, 0.06],
        [19.3, 65, 0.105],
        [19.36, 110, 0.19],
        [19.4, 138, 0.22],
        [19.48, 210, 0.05],
        [19.6, 324, 0.034],
        [19.75, 470, 0.085],
        [19.87, 589, 0.215],
    ]
)


def band(x):
    a, b, c = bands.T
    k = np.clip(np.searchsorted(a, x), 1, len(a) - 1)
    u = (x - a[k - 1]) / (a[k] - a[k - 1])
    return (b[k - 1] + u * (b[k] - b[k - 1])) * 1e-6, c[k - 1] + u * (c[k] - c[k - 1])


def limits(x, r, upper=True):
    w, s = band(x - r)
    v, t = band(x + r)
    op = np.maximum if upper else np.minimum
    w, s = op(w, v), op(s, t)
    for a, b, c in bands:
        w = np.where(abs(x - a) < r + 1e-10, op(w, b * 1e-6), w)
        s = np.where(abs(x - a) < r + 1e-10, op(s, c), s)
    return w, s


def partial(p):
    return (
        sum(i * abs(p[k]) for k, (i, j) in enumerate(ix)),
        sum(j * abs(p[k]) for k, (i, j) in enumerate(ix)),
    )


def boxes():
    for j, c in enumerate(C0):
        for sign in [-1, 1]:
            a = cut
            while a < (c - LO if sign < 0 else HI - c):
                y = c + sign * a
                scale = 0.005 if 0.36 < a < 2.0 else (0.007 if a > 0.001 else 0.009)
                d = min(0.020, a * scale)
                yield j, sign, y + sign * d * 0.535, d
                a += d * 1.069


def integrate(j, x, d, N):
    """Return a packed table. Rows 0..4 give the input chart and cone.
    5..12 are the image center, radius, two trapping ratios, A, B/A
    and error diagnostics. 13..17 hold time center and radius, branch
    sign, position and time errors. X and time polynomials follow.
    """
    W, S = limits(x, 0.54 * d + 1e-11)
    W = W + 1e-13
    S = S + 1e-12
    v = np.maximum(1.96 * W, 0.001 * d)
    p = np.zeros((3, m, len(x)))
    p[:2, 0] = x
    p[:2, 1] = d
    p[2], e = tmval(p[0], [F, G][j])
    p[2, 5] += v
    a, b, ex, ez, et = flight(p, e, N)
    sign = np.sign(a[0, 0])
    X = a[0] * sign
    check(sign * (C0[j] - x) > 0, x)
    derivative(X, ex)
    check((d > 9e-7) & (v > 7e-7))
    ff, fe = tmval(X, F)
    gg, ge = tmval(X, G)
    Z = a[2] - np.where(sign > 0, ff, gg)
    E = ez + 2 * ex + np.where(sign > 0, fe, ge) + 1e-13
    # radius and derivative of the horizontal coordinate, derivative of returned offset
    r = abs(X[1:]).sum(0) + ex
    w, s = limits(X[0], r + 1e-11, False)
    U, V = partial(X)
    A = (2 * abs(X[1]) - U - 2.25 * ex) / d
    B = (V + 2.25 * ex) / v
    zrad = abs(Z[1:]).sum(0) + E
    zr = abs(Z[0]) + zrad
    sr = 2.25 * zrad * np.maximum(1 / d, S / v) / (A - B * S)
    # time radius
    tr = abs(b[1:]).sum(0) + et
    check(
        (A > 1.0501) & (B < 0.35999 * A) & (A - B * S > 1.0401) & (sign * X[1] > 0),
        x,
        A,
        B,
    )

    check((zr < 0.999 * w) & (sr < 0.999 * s), x, zr / w, sr / s)
    check((X[0] - r > LO + 0.00001) & (X[0] + r < HI - 0.00001), x, X[0], r)
    check((b[0] - tr > 0.5701) & (b[0] + tr < 1.5999) & (tr < 0.001999))
    check(
        (a[2, 0] - abs(a[2, 1:]).sum(0) - ez > 28.001)
        & (a[2, 0] + abs(a[2, 1:]).sum(0) + ez < 43.999)
    )
    return np.vstack(
        [
            x,
            d,
            v,
            W,
            S,
            X[0],
            r,
            zr / w,
            sr / s,
            A,
            B / A,
            ex / d,
            E,
            b[0],
            tr,
            sign,
            ex,
            et,
            X,
            b,
        ]
    )


def build():
    rows = np.array(list(boxes()))
    print("regular boxes", len(rows), flush=True)
    data = []
    for j in [0, 1]:
        q = rows[rows[:, 0] == j]
        for N, select in [
            (56, abs(q[:, 2] - C0[j]) >= 0.05),
            (91, abs(q[:, 2] - C0[j]) < 0.05),
        ]:
            g = q[select]

            a = integrate(j, g[:, 2], g[:, 3], N)
            data.append(np.vstack([a, g[:, 0]]))
    return np.hstack(data)


def derivative(X, ex):
    # Bound h' throughout the complex error tube.
    for coef in (F, G):
        a = (abs(X[1:]).sum(0) + ex + 1e-9) / 5.15
        z = (X[0] - 14.65) / 5.15
        u = 0.0
        r = 0.0
        for i in range(len(coef) - 1, 0, -1):
            r = (abs(z) + a) * r + a * abs(u)
            u = u * z + i * coef[i]
        check(abs(u) + r < 10.29, X[0], r)


def cover(a):
    for j in range(2):
        for side in [1, -1]:
            g = a[:, (a[-1] == j) & (a[15] == side)]
            g = g[:, np.argsort(abs(g[0] - C0[j]))]
            x = abs(g[0] - C0[j])
            r = 0.539 * g[1]
            check(x[0] - r[0] < cut - 1e-12)
            check(x[-1] + r[-1] > (C0[j] - LO if side == 1 else HI - C0[j]) + 1e-12)
            check(np.all(np.diff(x) < r[:-1] + r[1:] - 1e-12))
            check(np.all(abs(np.diff(g[13])) + g[14, :-1] + g[14, 1:] < 0.003499))
            check(
                (g[5, 0] - g[6, 0] > 19.36901)
                & (abs(g[13, 0] - 1.581) + g[14, 0] < 0.001999)
            )


def surface():
    # Exact residual in the saddle box.
    def residual(p):
        r = {(1, 0): 28, (1, 1): -1}
        for (i, j), c in p.items():
            r[i, j] = r.get((i, j), 0) + c * (10 * i + Q(8 * j, 3) - 1)
            for (a, b), d in p.items():
                for I, J, e in [(a + i - 1, b + j, 10 * i), (a + i + 1, b + j - 1, j)]:
                    if e:
                        r[I, J] = r.get((I, J), 0) - e * c * d
        return r

    p = {(1, 0): Q("2.182772345116346")}
    for l in range(2, 11):
        for i in range(1, l + 1, 2):
            j = l - i
            if j > 7 or i > 5:
                continue
            c = residual(p).get((i, j), 0) / (
                1 - 10 * i - Q(8 * j, 3) + 10 * (1 + i) * p[1, 0]
            )
            p[i, j] = Q(round(c * 10**22), 10**22)
    Z = Q("8.1")
    check(sum(abs(c) * Z**j for (i, j), c in residual(p).items()) < Q(".0005"))
    check(sum(abs(c) * i * Z**j for (i, j), c in p.items() if i + j > 1) < Q(".29"))
    check(sum(abs(c) * j * Z ** (j - 1) for (i, j), c in p.items() if j) < Q(".06"))
    check(sum(max(0, c) * Z**j for (i, j), c in p.items()) < Q("2.19"))
    check(abs(sum(c * 8**j for (i, j), c in p.items() if i == 1) - Q("1.9")) < Q(".02"))
    check(
        sum(j * abs(c) * Q("2.65") ** (j - 1) for (i, j), c in p.items() if j)
        < Q(".04")
    )
    return [float(sum(c for (i, k), c in p.items() if k == j)) for j in range(8)]


def incoming():
    for j, f in enumerate([F, G]):
        x = np.array([C0[j]])
        d = 2 * cut
        v = 2.0e-6
        p = np.zeros((3, m, 1))
        p[:2, 0] = x
        p[:2, 1] = d
        p[2], e = tmval(p[0], f)
        p[2, 5] += v
        a, t, E, et = flight(p, e, 51, True)
        X, Y = a[:2]
        check(abs(t[0] - 0.661) + abs(t[1:]).sum() + et < 0.00099)
        check(abs(X[0]) + 0.501 * abs(X[1:]).sum() + E < 0.003199)
        check(abs(Y - 1.9 * X).sum() + 3 * E < 0.002599)
        for u in [-1, 1]:
            check(abs(X[0] + u * 0.5 * X[1]) > abs(X[2:]).sum() + E + 0.00084)
        U, V = partial(X)
        check(
            (X[1] < 0)
            & ((2 * abs(X[1]) - U - 2.25 * E) / d > 15.521)
            & ((V + 2.25 * E) / v < 4.719)
        )
        U, V = partial(Y - 1.9 * X)
        check((U + 7 * E) / d + (V + 7 * E) / v < 0.299, U, V, E)


def outgoing():
    # P(1,z), scaled to argument z/4
    P = surface()
    check(
        sum(j * abs(Q(c)) * Q("2.65") ** (j - 1) for j, c in enumerate(P) if j)
        < Q(".0399")
    )
    z = np.linspace(0, 2.65, 300)
    d = 0.012
    v = 0.00009
    p = np.zeros((3, m, len(z)))
    p[0, 0] = 1
    p[2, 0] = z
    p[2, 1] = d
    p[1], e = tmval(p[2], [c * 4**j for j, c in enumerate(P)], 0, 4)
    p[1, 5] += v
    a, b, ex, ez, et = flight(p, e + 1e-14, 28)
    X = a[0]
    derivative(X, ex)
    U, V = partial(X)
    check(abs(b[0] - 0.3135) + abs(b[1:]).sum(0) + et < 0.007499)
    check(abs(X[0] - 19.45) + abs(X[1:]).sum(0) + ex < 0.40399)
    check(X[0] + 0.28 * z + abs(X[1] + 0.28 * d) + abs(X[2:]).sum(0) + ex < 19.85099)
    for f in [F, G]:
        ff, fe = tmval(X, f)
        Z = a[2] - ff
        E = ez + 2 * ex + fe + 1e-13
        r = abs(X[1:]).sum(0) + ex
        w, s = limits(X[0], r + 1e-11, False)
        A = (2 * abs(X[1]) - U - 2.25 * ex) / d
        B = (V + 2.25 * ex) / v
        zrad = abs(Z[1:]).sum(0) + E
        zr = abs(Z[0]) + zrad
        sr = 2.25 * zrad * np.maximum(1 / d, 0.105 / v) / (A - B * 0.105)
        check(
            (X[1] < 0) & (A - B * 0.105 > 0.27501) & (zr < 0.99 * w) & (sr < 0.99 * s),
            z,
            A,
            B,
            zr / w,
            sr / s,
        )
        check((a[2, 0] - abs(a[2, 1:]).sum(0) - ez) > 41.001)
    trunc = abs(b[1:]).sum(0) + et
    check(np.all(abs(np.diff(b[0])) + trunc[:-1] + trunc[1:] < 0.003))


def bridge():
    # Bracket the first |x|=1 after the entrance for both edges.
    for j, f in enumerate([F, G]):
        p = np.zeros((3, m, 2))
        p[:2, 0] = C0[j] + np.array([-cut, cut])
        p[:2, 1] = 1e-8
        p[2], e = tmval(p[0], f)
        p[2, 5] += 1.4e-6
        for k in range(128):
            dt = 0.01 if k < 126 else 0.004
            p, e = step(p, e, dt * np.ones(2))
            r = abs(p[0, 1:]).sum(0) + e
            if k >= 64 and k < 126:
                check(abs(p[0, 0]) + r < 0.952)
            if k == 126:
                check(abs(p[0, 0]) + r < 0.98)
            if k == 127:
                check(p[0, 0] * np.array([1, -1]) - r > 1.001)


def geometry():
    x = LO + np.arange(10506) * 0.001
    X = np.zeros((m, len(x)))
    X[0] = x
    X[1] = 0.0006
    derivative(X, 0.0)
    for f in (F, G):
        a, e = tmval(X, f)
        r = abs(a[1:]).sum(0) + e
        check(np.all(a[0, x > 18.99] - r[x > 18.99] > 40.01))
        check((a[0] - r > 28.01) & (a[0] + r < 43.99))
    check(np.all(np.abs(np.diff(bands[:, 1])) < 999 * np.diff(bands[:, 0])))


def cusp():
    geometry()
    incoming()
    outgoing()
    bridge()


def sample(a, H):
    """Cover the chart by intervals with small horizontal image. The subcell
    center is used only with a radius and bounds for the omitted variation.
    """
    x, d, v, W, S = a[:5]
    X = a[18 : 18 + m]
    b = a[18 + m : 18 + 2 * m]
    P = a[16]
    T = a[17]
    U, V = partial(X)
    check((U + V < 0.15) & (P < 0.001) & (T < 0.001))
    # subcells
    n = np.ceil((U + 1e-11) * 1.08 / H).astype(int) + 1
    check((n > 0) & (n < 100000))
    j = np.repeat(np.arange(len(n)), n)
    h = 0.54 / n
    u = (2 * (np.arange(len(j)) - np.repeat(n.cumsum() - n, n)) + 1) * h[j] - 0.54
    r = W / v
    mon = [np.ones_like(u), u, u * u, u * u * u, u * u * u * u]
    # variation of X due to v and width
    y = np.zeros_like(u)
    dx = np.zeros_like(u)
    err = np.zeros_like(r)
    for k, (l, g) in enumerate(ix):
        if not g:
            y += X[k, j] * mon[l]
            if l:
                dx += l * X[k, j] * mon[l - 1]
        elif l:
            err += l * abs(X[k]) * r
    err += (
        2.25 * P
        + sum(l * (l - 1) * abs(X[k]) * h for k, (l, g) in enumerate(ix) if l > 1)
        + 1e-14
    )
    R = (V * r + P + U * h + 1e-11)[j]
    da = (abs(dx) - err[j]) / d[j] - ((V + 2.25 * P) * S / v)[j]
    U, V = partial(b)
    check(U + V < 0.1)
    tr = (T + h * U + r * V + 1e-11)[j]
    tc = sum(b[k, j] * mon[l] for k, (l, g) in enumerate(ix) if not g)
    return (
        x[j] + u * d[j],
        (h * d)[j] + 1e-11,
        y,
        R,
        da - 1e-8,
        (tc - tr) - 1e-10,
        (tc + tr) + 1e-10,
    )


def rm(arr, L, R, op=np.maximum):
    """Maxima over inclusive index intervals, by doubling the block length."""
    # inclusive range
    out = arr[L]
    k = 1
    while True:
        i = np.where(R - L >= k)[0]
        if not len(i):
            break
        out[i] = op(out[i], arr[np.minimum(L[i] + k, R[i] - k + 1)])
        if not np.any(R[i] - L[i] >= 2 * k):
            break
        arr = op(arr[:-k], arr[k:])
        k *= 2
    return out


def lookup(q, L, R):
    # for each target interval find the span of contributing samples
    x, r, y, w = q[:4]
    j = y.argsort()
    a = np.maximum.accumulate((y + w)[j])
    b = np.minimum.accumulate((y - w)[j][::-1])[::-1]
    l = np.searchsorted(a, L)
    u = np.searchsorted(b, R, "right") - 1
    return j, l, u


def lowexp(x):
    # Downward bound on exp for arguments of either sign.
    check(abs(x) < 30, x)
    y = x / 32
    z = 1 + y / 18
    for i in range(17, 0, -1):
        z = 1 + y * z / i
    for i in range(5):
        z = z * z
    return z * (1 - 1e-11)


def weight(D, side, lam, tl, tu):
    # positive upper bound using eighth roots
    check((D > 1) & (D < 1e14))
    U = root(root(root(D)))
    check(square(U * U * U * U) < D * (1 + 2e-11))
    x = -side * lam * (tl if side > 0 else tu)
    return (U if side > 0 else 1.0000000001 / U) / D / lowexp(-x) * (1 + 1e-10)


def tail_weights(side, lam):
    Y = 19.368 + np.arange(1061) * 0.0005
    dwell = np.full_like(Y, 0.45999)
    # z_exit >= .0804 + 7.99 exp(-beta t)
    rhs = (19.82851 - Y + 0.00052) / 0.28
    for k in range(1, 19):
        t = dwell + 1 / (1 << (k - 1))
        dwell = np.where(7.99 * lowexp(-8 * t / 3) > rhs + 1e-9, t, dwell)
    dw = 7.5 * lowexp(9.04 * dwell - 1.18 + 1.13 * lowexp(-8 * dwell / 3)) * (1 - 1e-10)
    return Y, weight(dw, side, lam, dwell + 0.95, dwell + 1.01)


def makeop(a, n, side, lam):
    H = (HI - LO) / n
    xx = LO + H * (np.arange(n) + 0.5)
    # descendants in same suffix differ by <= 2.01 W
    w = 2.02 * band(xx)[0] + H * 0.51
    L = xx - w
    R = xx + w
    rows = []
    for i in [0, 1]:
        for j in [0, 1]:
            q = sample(a[:, (a[-1] == j) & (a[15] == (1 - 2 * i))], H)
            x, r, y, w0, D, tl, tu = q
            check(D > 1, D, x)
            weights = weight(D, side, lam, tl, tu)
            # analytic tail
            Y, tail = tail_weights(side, lam)
            weights = np.r_[weights, tail]
            x = np.r_[x, C0[j] + Y * 0]
            r = np.r_[r, Y * 0 + cut + 1e-10]
            order, l, u = lookup((x, r, np.r_[y, Y], np.r_[w0, Y * 0 + 0.00051]), L, R)
            ok = u >= l
            l = np.where(ok, l, 0)
            u = np.where(ok, u, 0)
            co = rm(weights[order], l, u) * ok
            lo = -rm((r - x)[order], l, u)
            hi = rm((r + x)[order], l, u)
            l = np.clip(((lo - LO - 1e-10) / H).astype(int), 0, n - 1)
            u = np.clip(((hi - LO + 1e-10) / H).astype(int), 0, n - 1)
            rows.append((i, j, co, l, u))
    return rows


def power(rows, n):
    """Look for a strictly positive supersolution, testing the actual inequality."""
    f = np.ones((2, n))
    for z in range(80):
        g = np.full_like(f, 1e-10)
        for i, j, w, l, u in rows:
            g[i] += w * rm(f[j], l, u)
        rate = g.mean()
        if z > 42 and z % 4 == 3 and np.all(g < f * (1 - 1e-7)):
            check(np.all(np.isfinite(f)) and np.min(f) > 0)
            print("strict moment bound", z + 1, np.max(g / f), flush=True)
            return
        prev = f
        f = g / rate
    raise ArithmeticError(("no supersolution", np.max(g / prev)))


if __name__ == "__main__":
    cusp()
    print("passage verified", flush=True)
    a = build()
    cover(a)
    n = 450000
    lo, hi = "0.9029", "0.9079"
    for s, endpoint in [(-0.125, lo), (0.125, hi)]:
        power(makeop(a, n, s, float(endpoint)), n)
    print(json.dumps(dict(interval=[lo, hi])))
