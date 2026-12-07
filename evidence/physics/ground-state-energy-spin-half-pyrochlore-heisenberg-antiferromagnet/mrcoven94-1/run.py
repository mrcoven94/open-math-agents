#!/usr/bin/env python3
"""Exact singlet variational bound and exact Anderson lower bound."""
from collections import defaultdict
from fractions import Fraction
from functools import cache, lru_cache
from itertools import combinations, product
import json
import os

for variable in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
                 "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[variable] = "1"
import numpy as np


DIRECTIONS = ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1))
OFFSETS = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))
PERIOD = (6, 3, 2, 0, 0, 1)
# Each row is one 24-site block, in two 12-site halves of two hexagons each.
BLOCKS = (
    (
        (6, -1, -2, 0), (6, -1, -2, 2), (7, -2, -2, 0), (7, -2, -2, 1),
        (7, -1, -2, 1), (7, -1, -2, 2), (7, -2, -2, 2), (7, -2, -2, 3),
        (8, -3, -2, 1), (8, -3, -2, 3), (8, -2, -3, 1), (8, -2, -3, 2),
        (7, -1, -2, 0), (7, -1, -2, 3), (8, -1, -3, 0), (8, -1, -3, 1),
        (8, -1, -2, 1), (8, -1, -2, 3), (8, -2, -3, 0), (8, -2, -3, 3),
        (8, -1, -4, 0), (8, -1, -4, 2), (8, -1, -3, 2), (8, -1, -3, 3),
    ),
    (
        (1, -2, -1, 0), (1, -2, -1, 3), (2, -2, -2, 0), (2, -2, -2, 1),
        (2, -2, -1, 1), (2, -2, -1, 3), (2, -2, -2, 2), (2, -2, -2, 3),
        (3, -3, -2, 1), (3, -3, -2, 3), (3, -2, -3, 1), (3, -2, -3, 2),
        (2, -2, -1, 0), (2, -2, -1, 2), (3, -3, -1, 0), (3, -3, -1, 1),
        (3, -2, -1, 1), (3, -2, -1, 2), (3, -4, -1, 0), (3, -4, -1, 3),
        (3, -3, -2, 0), (3, -3, -2, 2), (3, -3, -1, 2), (3, -3, -1, 3),
    ),
    (
        (2, -1, -2, 0), (2, -1, -2, 2), (3, -2, -2, 0), (3, -2, -2, 1),
        (3, -1, -2, 1), (3, -1, -2, 2), (3, -2, -2, 2), (3, -2, -2, 3),
        (4, -3, -2, 1), (4, -3, -2, 3), (4, -2, -3, 1), (4, -2, -3, 2),
        (3, -1, -2, 0), (3, -1, -2, 3), (4, -1, -3, 0), (4, -1, -3, 1),
        (4, -1, -2, 1), (4, -1, -2, 3), (4, -2, -3, 0), (4, -2, -3, 3),
        (4, -1, -4, 0), (4, -1, -4, 2), (4, -1, -3, 2), (4, -1, -3, 3),
    ),
    (
        (3, -2, -1, 0), (3, -2, -1, 3), (4, -2, -2, 0), (4, -2, -2, 1),
        (4, -2, -1, 1), (4, -2, -1, 3), (4, -2, -2, 2), (4, -2, -2, 3),
        (5, -3, -2, 1), (5, -3, -2, 3), (5, -2, -3, 1), (5, -2, -3, 2),
        (4, -2, -1, 0), (4, -2, -1, 2), (5, -3, -1, 0), (5, -3, -1, 1),
        (5, -2, -1, 1), (5, -2, -1, 2), (5, -4, -1, 0), (5, -4, -1, 3),
        (5, -3, -2, 0), (5, -3, -2, 2), (5, -3, -1, 2), (5, -3, -1, 3),
    ),
    (
        (4, -1, -2, 0), (4, -1, -2, 2), (5, -2, -2, 0), (5, -2, -2, 1),
        (5, -1, -2, 1), (5, -1, -2, 2), (5, -2, -2, 2), (5, -2, -2, 3),
        (6, -3, -2, 1), (6, -3, -2, 3), (6, -2, -3, 1), (6, -2, -3, 2),
        (5, -1, -2, 0), (5, -1, -2, 3), (6, -1, -3, 0), (6, -1, -3, 1),
        (6, -1, -2, 1), (6, -1, -2, 3), (6, -2, -3, 0), (6, -2, -3, 3),
        (6, -1, -4, 0), (6, -1, -4, 2), (6, -1, -3, 2), (6, -1, -3, 3),
    ),
    (
        (5, -2, -1, 0), (5, -2, -1, 3), (6, -2, -2, 0), (6, -2, -2, 1),
        (6, -2, -1, 1), (6, -2, -1, 3), (6, -2, -2, 2), (6, -2, -2, 3),
        (7, -3, -2, 1), (7, -3, -2, 3), (7, -2, -3, 1), (7, -2, -3, 2),
        (6, -2, -1, 0), (6, -2, -1, 2), (7, -3, -1, 0), (7, -3, -1, 1),
        (7, -2, -1, 1), (7, -2, -1, 2), (7, -4, -1, 0), (7, -4, -1, 3),
        (7, -3, -2, 0), (7, -3, -2, 2), (7, -3, -1, 2), (7, -3, -1, 3),
    ),
)
LEAF_STEPS = 36
LEAF_SCALE = 4000
# Coefficients of I, V, (H0+45)V, V^2, over their common denominator.
INNER_FILTER = (100000, -25114, 1180, 1034)
OUTER_FILTER = (4000, 288)
Z, PLUS, MINUS, HAMILTONIAN = range(4)
CHARGE = (0, 1, -1, 0)
ADJOINT = (Z, MINUS, PLUS, HAMILTONIAN)
H = (0, 0, HAMILTONIAN)
INT64_MAX = (1 << 63) - 1


def require(condition, message):
    if not condition:
        raise ValueError(message)


def endpoints(site):
    x, y, z, kind = site
    d, e, f = DIRECTIONS[kind]
    return (x, y, z), (x-d, y-e, z-f)


def midpoint(site):
    x, y, z, kind = site
    a, b, c = OFFSETS[kind]
    return (4*(y+z)+a, 4*(x+z)+b, 4*(x+y)+c)


def residue(site):
    x, y, z, kind = site
    a, b, c, u, v, w = PERIOD
    q, z = divmod(z, c)
    x -= q*v
    q, y = divmod(y-q*w, b)
    return (x-q*u) % a, y, z, kind


def incidences(sites):
    nodes = defaultdict(list)
    for i, site in enumerate(sites):
        for side, endpoint in enumerate(endpoints(site)):
            nodes[side, endpoint].append(i)
    return nodes


def bonds(nodes):
    edges = [edge for at_node in nodes.values() for edge in combinations(at_node, 2)]
    require(len(edges) == len(set(edges)), "a bond belongs to two tetrahedra")
    return tuple(sorted(edges))


def neighbors(site):
    a, b = endpoints(site)
    result = {(*a, k) for k in range(4)}
    for k, d in enumerate(DIRECTIONS):
        result.add((b[0]+d[0], b[1]+d[1], b[2]+d[2], k))
    result.remove(site)
    return result


def validate_geometry():
    sites = sum(BLOCKS, ())
    a, b, c, _, _, _ = PERIOD
    expected = set(product(range(a), range(b), range(c), range(4)))
    require(len(sites) == len(expected) and {residue(s) for s in sites} == expected,
            "incorrect translation residues")
    nodes = incidences(sites)
    edges = set(bonds(nodes))
    coords = list(map(midpoint, sites))
    squared = {(i, j): sum((x-y)**2 for x, y in zip(coords[i], coords[j]))
               for i, j in combinations(range(len(sites)), 2)}
    require(len(set(coords)) == len(coords) and min(squared.values()) == 8,
            "incorrect site coordinates")
    require(edges == {ij for ij, d2 in squared.items() if d2 == 8},
            "inconsistent induced nearest-neighbor graph")
    for kind in range(4):
        site = (0, 0, 0, kind)
        actual = neighbors(site)
        near = {(*t, k) for t in product(range(-1, 2), repeat=3) for k in range(4)
                if sum((x-y)**2 for x, y in zip(midpoint((*t, k)), midpoint(site))) == 8}
        require(actual == near and len(actual) == 6, "incorrect local degree")
        for other in actual:
            common = neighbors(site) & neighbors(other)
            # Counting endpoint incidences distinguishes the shared tetrahedron.
            shared = {i for i, (p, q) in enumerate(zip(endpoints(site), endpoints(other))) if p == q}
            require(len(shared) == 1 and len(common) == 2, "incorrect tetrahedron incidence")
    for block in BLOCKS:
        require(len(block) == 24 and len(bonds(incidences(block))) == 40,
                "incorrect 24-site block")
        for start in range(0, 24, 6):
            ring = bonds(incidences(block[start:start+6]))
            require(len(ring) == 6 and all(sum(i in e for e in ring) == 2 for i in range(6)),
                    "incorrect hexagon")
            reached = {0}
            for _ in range(5):
                reached.update(i for i, j in ring if j in reached)
                reached.update(j for i, j in ring if i in reached)
            require(len(reached) == 6, "disconnected hexagon")


def certify_lower():
    # At every site take the union of its two tetrahedra. In units of 1/8,
    # edges touching the center get weight 3 and the other edges get weight 1.
    center = (0, 0, 0, 0)
    a, b = endpoints(center)
    upper = [(*a, k) for k in range(1, 4)]
    lower = [(*d, k) for k, d in enumerate(DIRECTIONS) if k]
    hourglass = [center, *upper, *lower]
    edges = bonds(incidences(hourglass))
    expect = set(combinations(range(4), 2)) | set(combinations((0, 4, 5, 6), 2))
    require(set(edges) == expect and b == (0, 0, 0), "incorrect hourglass")
    for k in range(4):
        site = (0, 0, 0, k)
        for other in neighbors(site):
            centers = {site, other} | (neighbors(site) & neighbors(other))
            require(sum(3 if c in (site, other) else 1 for c in centers) == 8,
                    "incorrect Anderson weights")

    # 32 times the weighted hourglass Hamiltonian plus 18 times the identity.
    # Check each invariant magnetization block by exact symmetric elimination.
    for count in range(8):
        masks = [s for s in range(128) if s.bit_count() == count]
        index = {s: i for i, s in enumerate(masks)}
        mat = [[Fraction(0) for _ in masks] for _ in masks]
        for i, s in enumerate(masks):
            mat[i][i] = Fraction(18)
            for u, v in edges:
                w = 3 if u == 0 else 1
                if (s >> u ^ s >> v) & 1:
                    mat[i][i] -= w
                    mat[i][index[s ^ (1 << u) ^ (1 << v)]] += 2*w
                else:
                    mat[i][i] += w
        for i, row in enumerate(mat):
            pivot = row[i]
            require(pivot >= 0, "negative Anderson pivot")
            if pivot == 0:
                require(not any(row[i+1:]), "nonzero row at zero Anderson pivot")
                continue
            for j in range(i+1, len(mat)):
                multiplier = row[j]/pivot
                if multiplier:
                    for k in range(j, len(mat)):
                        value = mat[j][k] - multiplier*row[k]
                        mat[j][k] = mat[k][j] = value
    return Fraction(-9, 16)


def dot(a, b):
    bound_a = max(abs(int(a.min())), abs(int(a.max())))
    bound_b = max(abs(int(b.min())), abs(int(b.max())))
    if len(a)*bound_a*bound_b <= INT64_MAX:
        return int(np.dot(a, b))
    return sum(int(x)*int(y) for x, y in zip(a, b) if x and y)


def apply_four_h(state, edges):
    # For parallel spins 4 S_i.S_j is the identity. On the antiparallel
    # subspace it has diagonal -1 and exchange matrix element 2.
    out = [len(edges)*x for x in state]
    for i, j in edges:
        bi, bj = 1 << i, 1 << j
        for k in range(len(state)):
            if k & bi and not k & bj:
                l = k ^ bi ^ bj
                delta = 2*(state[k]-state[l])
                out[k] -= delta
                out[l] += delta
    return out


@cache
def pairings(start, stop):
    if start == stop:
        return ((),)
    return tuple(((start, k), *left, *right)
                 for k in range(start+1, stop, 2)
                 for left in pairings(start+1, k)
                 for right in pairings(k+1, stop))


def dimer_terms(pairs):
    for picks in product(range(2), repeat=len(pairs)):
        yield sum(1 << p[1-k] for p, k in zip(pairs, picks)), (-1)**sum(picks)


def leaf_seed(edges):
    require(len(edges) == 16, "incorrect 12-site graph")
    matching = next(p for p in combinations(edges, 6) if len(set(sum(p, ()))) == 12)
    vector = [0]*4096
    for i, sign in dimer_terms(matching):
        vector[i] = sign
    for _ in range(LEAF_STEPS):
        vector = [2*a-b for a, b in zip(vector, apply_four_h(vector, edges))]
    # Round coordinates in a singlet dimer basis, using exact round-to-even
    # on Fractions. Rebuilding from these integers preserves the singlet.
    highest = lambda p: sum(1 << b for _, b in p)
    expansion = []
    for pairs in sorted(pairings(0, 12), key=highest, reverse=True):
        coefficient = vector[highest(pairs)]
        if coefficient:
            terms = tuple(dimer_terms(pairs))
            expansion.append((coefficient, terms))
            for mask, sign in terms:
                vector[mask] -= coefficient*sign
    require(not any(vector) and bool(expansion), "dimer expansion failed")
    scale = max(abs(c) for c, _ in expansion)
    for c, terms in expansion:
        weight = round(Fraction(c*LEAF_SCALE, scale))
        for mask, sign in terms:
            vector[mask] += weight*sign
    require(any(vector) and all(x == 0 or k.bit_count() == 6 for k, x in enumerate(vector)),
            "leaf has incorrect magnetization")
    raised = defaultdict(int)
    for mask, coefficient in enumerate(vector):
        if coefficient:
            for i in range(12):
                if not mask & (1 << i):
                    raised[mask | (1 << i)] += coefficient
    require(not any(raised.values()), "leaf is not annihilated by S+")
    return np.array(vector, dtype=np.int64)


MASKS = np.arange(4096, dtype=np.int64)
BIT = tuple((MASKS >> i) & 1 for i in range(12))
RAISE = tuple((MASKS[bit != 0], MASKS[bit == 0]) for bit in BIT)


def adjoint(operators):
    return tuple((i, j, ADJOINT[k]) for i, j, k in reversed(operators))


@cache
def charge(operators):
    return sum(CHARGE[k] for _, _, k in operators)


class Leaf:
    def __init__(self, edges):
        self.edges = edges
        self.state = leaf_seed(edges)
        self.flips = [(MASKS[(BIT[i] != 0) & (BIT[j] == 0)],
                       MASKS[(BIT[i] == 0) & (BIT[j] != 0)]) for i, j in edges]
        # The natural order of the opposite mask set within any fixed bit
        # positions is the same as that of the original set.
        for (i, j), (a, b) in zip(edges, self.flips):
            require(np.array_equal(a ^ (1 << i) ^ (1 << j), b), "incorrect swap indexing")

    @lru_cache(maxsize=2048)
    def action(self, sequence):
        if not sequence:
            return self.state
        i, j, component = sequence[0]
        v = self.action(sequence[1:])
        bound = max(abs(int(v.min())), abs(int(v.max())))
        if component == HAMILTONIAN:
            require(3*len(self.edges)*bound <= INT64_MAX, "Hamiltonian overflow")
            out = len(self.edges)*v
            for a, b in self.flips:
                delta = 2*(v[a]-v[b])
                out[a] -= delta
                out[b] += delta
            return out
        require(2*bound <= INT64_MAX, "spin operator overflow")
        if component == Z:
            return 2*(BIT[i]+BIT[j]-1)*v
        out = np.zeros_like(v)
        for site in (i, j):
            one, zero = RAISE[site]
            if component == PLUS:
                out[one] += v[zero]
            else:
                out[zero] += v[one]
        return out

    @cache
    def bilinear(self, left, right):
        if charge(left)+charge(right):
            return 0
        return dot(self.action(adjoint(left)), self.action(right))


def commutator(operators):
    """Coefficients of [S_total^+, product of local operators]."""
    for position, (i, j, component) in enumerate(operators):
        if component == Z:
            yield -2, operators[:position] + ((i, j, PLUS),) + operators[position+1:]
        elif component == MINUS:
            yield 1, operators[:position] + ((i, j, Z),) + operators[position+1:]


def verify_scalar_terms(terms):
    raised = defaultdict(int)
    for coefficient, left, right in terms:
        require(charge(left)+charge(right) == 0, "nonzero operator magnetization")
        for c, other in commutator(left):
            raised[other, right] += coefficient*c
        for c, other in commutator(right):
            raised[left, other] += coefficient*c
    require(not any(raised.values()), "filter fails the total spin commutator")


def contact_terms(blocks):
    """Local tensor factors of all cross-block terms of the induced 4H."""
    n = len(blocks[0])
    term_sets = defaultdict(list)
    counted = set()
    nodes = incidences(sum(blocks, ()))
    for at_node in nodes.values():
        parts = defaultdict(list)
        for index in at_node:
            parts[index//n].append(index % n)
        if len(parts) == 1:
            continue
        require(len(parts) == 2 and all(len(inds) == 2 for inds in parts.values()),
                "cross-block bonds do not form a quartet")
        (a, (i, j)), (b, (k, l)) = sorted(parts.items())
        quartet = {(a*n+u, b*n+v) for u, v in product((i, j), (k, l))}
        require(not (quartet & counted), "duplicate cross-block bond")
        counted.update(quartet)
        for weight, s, t in ((1, Z, Z), (2, PLUS, MINUS), (2, MINUS, PLUS)):
            term_sets[a, b].append((weight, (i, j, s), (k, l, t)))
    require(counted == {(i, j) for i, j in bonds(nodes) if i//n != j//n},
            "incorrect cross-block coverage")
    for values in term_sets.values():
        verify_scalar_terms([(c, (a,), (b,)) for c, a, b in values])
    return {p: tuple(ops) for p, ops in term_sets.items()}


class Block:
    def __init__(self, first, second, contacts):
        self.first = first
        self.second = second
        self.contacts = contacts
        c0, c1, c2, c3 = INNER_FILTER
        terms = defaultdict(int, {((), ()): c0})
        for c, a, b in contacts:
            terms[(a,), (b,)] += (c1+45*c2)*c
            terms[(H, a), (b,)] += c2*c
            terms[(a,), (H, b)] += c2*c
            for d, x, y in contacts:
                terms[(a, x), (b, y)] += c3*c*d
        self.terms = tuple((c, a, b) for (a, b), c in terms.items() if c)
        verify_scalar_terms(self.terms)
        self.bras = tuple((c, adjoint(a), adjoint(b)) for c, a, b in self.terms)
        self.kets_by_charge = defaultdict(list)
        for c, a, b in self.terms:
            self.kets_by_charge[charge(a)].append((c, a, b))
        self.norm = self.moment(())
        require(self.norm > 0, "zero block state")
        self.energy = Fraction(self.h_moment((), ()), self.norm)

    @staticmethod
    def route(ops):
        first, second = [], []
        for i, j, component in ops:
            if j < 12:
                first.append((i, j, component))
            else:
                require(i >= 12, "contact operator straddles two leaves")
                second.append((i-12, j-12, component))
        return tuple(first), tuple(second)

    def contract(self, left, inserted_left, inserted_right, right):
        a, b = self.route(left)
        x, y = self.route(right)
        x, y = inserted_left+x, inserted_right+y
        l, r = self.first.bilinear, self.second.bilinear
        total = 0
        for c, la, lb in self.bras:
            p, q = la+a, lb+b
            # Each leaf has definite magnetization. Skip impossible contractions.
            for d, ra, rb in self.kets_by_charge.get(-charge(p)-charge(x), ()):
                left_value = l(p, x+ra)
                if left_value:
                    total += c*d*left_value*r(q, y+rb)
        return total

    @cache
    def moment(self, ops):
        if charge(ops):
            return 0
        return self.contract(ops, (), (), ())

    @cache
    def h_moment(self, left, right):
        if charge(left)+charge(right):
            return 0
        total = self.contract(left, (H,), (), right)
        total += self.contract(left, (), (H,), right)
        for c, a, b in self.contacts:
            total += c*self.contract(left, (a,), (b,), right)
        return total


def certify_upper():
    @cache
    def get_leaf(edges):
        return Leaf(edges)

    @cache
    def get_block(first, second, inner):
        return Block(get_leaf(first), get_leaf(second), inner)

    blocks = []
    for sites in BLOCKS:
        halves = sites[:12], sites[12:]
        inner = contact_terms(halves)
        require(set(inner) == {(0, 1)} and len(inner[0, 1]) == 6, "incorrect inner coupling")
        blocks.append(get_block(*(bonds(incidences(s)) for s in halves), inner[0, 1]))

    # Tensor product of the four block singlets, dressed by I - t V, with
    # V equal to the cross-block part of 4H and H0 the within-block part.
    # Normalized product-state moments, with disconnected terms removed exactly.
    pairs = contact_terms(BLOCKS)
    e0 = sum(b.energy for b in blocks)
    m2 = m3 = connected_h = Fraction(0)
    for (i, j), ops in pairs.items():
        a, b = blocks[i], blocks[j]
        n = a.norm*b.norm
        nn = hh = vv = 0
        for (c, p, q), (d, r, s) in product(ops, repeat=2):
            x, y = a.moment((p, r)), b.moment((q, s))
            nn += c*d*x*y
            hh += c*d*(a.h_moment((p,), (r,))*y + x*b.h_moment((q,), (s,)))
        for (c, p, q), (d, r, s), (e, u, v) in product(ops, repeat=3):
            vv += c*d*e*a.moment((p, r, u))*b.moment((q, s, v))
        m2 += Fraction(nn, n)
        m3 += Fraction(vv, n)
        connected_h += (hh-(a.energy+b.energy)*nn)/n

    for i, j, k in combinations(range(len(blocks)), 3):
        ops = [pairs.get(p, ()) for p in ((i, j), (j, k), (i, k))]
        a, b, c = blocks[i], blocks[j], blocks[k]
        vv = 0
        # Two-point singlet moments are symmetric in their two arguments.
        # Consequently all six orderings of the triangle have the same moment.
        for (d, p, q), (e, r, s), (f, u, v) in product(*ops):
            vv += d*e*f*a.moment((p, u))*b.moment((q, r))*c.moment((s, v))
        m3 += Fraction(6*vv, a.norm*b.norm*c.norm)

    t = Fraction(OUTER_FILTER[1], OUTER_FILTER[0])
    norm = 1+t*t*m2
    require(m2 >= 0 and norm > 0, "invalid dressed norm")
    quotient = (e0 + (-2*t*m2+t*t*(connected_h+m3))/norm)/(4*sum(map(len, BLOCKS)))
    return quotient


def main():
    validate_geometry()
    lower = certify_lower()
    upper = certify_upper()
    require(lower <= upper, "inconsistent energy bounds")
    print(json.dumps({"interval": [str(lower), str(upper)]}))


if __name__ == "__main__":
    main()
