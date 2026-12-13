"""Exact finite checks for the square-lattice XY enclosure. See README.md."""
import json
from fractions import Fraction as F
from math import comb, factorial


COLD = F(149, 50)
HOT = F(887, 1000)
# Each row specifies (1000 q, 1000 r, relative mass).
ROWS = [
    (212, 5, 202118553039469412352),
    (464, 257, 354680291519116541952),
    (466, 259, 721833615432975646720),
    (646, 439, 31908394472948244480),
    (648, 441, 2187925052472040357888),
    (742, 535, 2506181896951488839680),
    (744, 537, 432386557588179582976),
    (800, 593, 186907708818234015744),
    (802, 595, 2141548422050172108800),
    (842, 635, 646645617851946631168),
    (844, 637, 360276615067817541632),
    (872, 665, 176036149731951411200),
    (874, 667, 33505847334604984320),
    (894, 687, 12866010442484760576),
    (896, 689, 4780599153106666496),
    (912, 705, 398668073564969216),
]
MASS = sum(w for q, r, w in ROWS)


def require(ok):
    if not ok:
        raise ArithmeticError("certificate condition failed")


def series(n, z):
    """Bounds for sum_{j>=0} z^j / (j! (j+n)!)."""
    t = F(1, factorial(n))
    s = t
    for j in range(1, 41):
        t *= z / (j * (j + n))
        s += t
    ratio = z / (41 * (41 + n))
    require(0 <= ratio < 1)
    return s, s + t * ratio / (1 - ratio)


def check_coins():
    require(all(0 < q <= 912 and 0 < r <= 705 and w > 0 for q, r, w in ROWS))
    require(all(x[0] < y[0] and x[1] < y[1] for x, y in zip(ROWS, ROWS[1:])))
    # Index the three bits by 4 (trunk), 2 and 1 (sides).
    prob = [F(0)] * 8
    side, closed = [], []
    for i in range(2):
        side.append(sum(w * (1000-r if i else r) for q, r, w in ROWS)
                    / F(1000 * MASS))
        closed.append(sum(w * q * (1000-r if i else r) for q, r, w in ROWS)
                      / F(10**6 * MASS))
    for i in range(2):
        for j in range(2):
            k = 2*i+j
            prob[k] = closed[i] * closed[j]
            prob[k+4] = side[i] * side[j] - prob[k]
    coin = [F(v, 1000) for v in (137, 125, 125, 113, 113, 125, 125, 137)]
    require(sum(prob) == sum(coin) == 1)
    for mask in range(256):
        subset = {j for j in range(8) if (mask >> j) & 1}
        if all((j | bit) in subset for j in subset for bit in (1, 2, 4)):
            require(sum(coin[j] - prob[j] for j in subset) >= 0)


def positive_bernstein(b, depth=0):
    """b is scaled by a common positive integer. Subdivide at 1/2."""
    if min(b) > 0:
        return
    require(depth < 32)
    left, right = [], []
    while b:
        left.append(b[0] << (len(b)-1))
        right.append(b[-1] << (len(b)-1))
        b = [x+y for x, y in zip(b, b[1:])]
    positive_bernstein(left, depth+1)
    positive_bernstein(right[::-1], depth+1)


def check_chebyshev(coeff):
    # T_n(2u-1), in ascending powers of u.
    degree = len(coeff)-1
    poly = [0] * (degree+1)
    prev, cur = [], [1]
    for a in coeff:
        nxt = [0] * (len(cur)+1)
        for i, v in enumerate(cur):
            poly[i] += a*v
            nxt[i] -= 2*v
            nxt[i+1] += 4*v
        for i, v in enumerate(prev):
            nxt[i] -= v
        prev, cur = cur, (nxt if prev else [-1, 2])
    # Convert monomials to Bernstein coefficients, scaled by degree!.
    scaled = [v * factorial(i) * factorial(degree-i) for i, v in enumerate(poly)]
    positive_bernstein([sum(comb(j, i)*scaled[i] for i in range(j+1))
                        for j in range(degree+1)])


def check_fourier():
    # R_n = convolution(n) I_0 / I_n. Keep n < N, |k| <= K.
    N, K, unit, scale = 52, 72, 10**115, 10**12
    x, h = COLD/2, F(912, 1000)
    require(F(705, 1000) <= h**3)
    # The nth tail majorant decreases by a factor at least two.
    require((N+1)*h**N / x < F(1, 2) and h*(N+2) < N+1)
    low0, high0 = series(0, x*x)
    tail = 4 * 50 * h**(3*N*N//4) * high0 * factorial(N) / x**N
    require(tail < F(1, 10**7))
    # Fixed point lower bounds for each individual power.
    def powers(q, size):
        p = F(q, 1000)
        return [int(unit * p**(j*j)) for j in range(size+1)]

    total = [0]*N
    for q, r, w in ROWS:
        a, b = powers(q, K), powers(r, K+N)
        for n in range(N):
            total[n] += w * sum(a[abs(k)] * b[abs(n-k)] for k in range(-K, K+1))
    err = F(2*(2*K+1), unit) + 2*h**((K+1)**2)/(1-h)
    coeff = []
    for n in range(N):
        lo, hi = series(n, x*x)
        val = F(total[n], MASS*unit**2)
        lower = val * low0 / (hi*x**n)
        upper = (val+err) * high0 / (lo*x**n)
        rounded = int(scale*lower)
        require(upper - F(rounded, scale) < F(2, scale))
        coeff.append(rounded if n == 0 else 2*rounded)
    require(tail + F(4*N, scale) < F(1, 10**6))
    coeff[0] -= scale//10**6
    check_chebyshev(coeff)


def check_small_boxes():
    """Obstruction to the inner-vertex test, separate from the enclosure."""
    x = F(13, 24)
    t, diagonal = F(47, 100), F(37, 100)
    require(x * series(1, x*x)[0] > t * series(0, x*x)[1])
    require(2*t*t > diagonal * (1 + 2*x**4/(1-x**4)))
    for radius in (2, 3, 4):
        require(sum((4 if j in (0, radius) else 8)
                    * t**(radius-j) * diagonal**j
                    for j in range(radius+1)) > 1)


def check_stars():
    # Rows give coefficients of 8 cosh^(4-2i)(X) sinh^(2i)(X)
    # in the basis 1, cosh(2X), cosh(4X). Last row gives 8 cosh(4X).
    rows = [(3, 4, 1), (-1, 0, 1), (3, -4, 1), (0, 0, 8)]

    def moment(i, j):
        low = high = F(0)
        for m, u in enumerate(rows[i]):
            for n, v in enumerate(rows[j]):
                a, b = series(0, HOT**2 * (m*m+n*n) / 2)
                low += min(u*v*a, u*v*b)
                high += max(u*v*a, u*v*b)
        require(low > 0)
        return low, high

    D = F(254, 1000)
    require(2 * moment(3, 1)[0] > D * moment(3, 0)[1])
    den = moment(0, 0)[0] + D * moment(0, 1)[0]
    a = (moment(1, 0)[1] + D * moment(1, 1)[1])/den
    c = (moment(2, 0)[1] + D * moment(2, 1)[1])/den
    b = F(171565, 10**6)
    require(0 < b < 1 and (3-b)**2 > 8)
    require(a < b and b - a + a*b*b - b*c > c - b*b > 0)
    require(b - a - a*b*b > 0)


if __name__ == "__main__":
    check_coins()
    check_fourier()
    check_stars()
    check_small_boxes()
    print(json.dumps({"interval": [str(1/COLD), str(1/HOT)]}))
