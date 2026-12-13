# Two certificates for the square-lattice hard-core gas

The claimed closed interval for the initial uniqueness threshold is
$[113/40,97/20]$. The two calculations are independent. The first covers
the entire interval $0<\lambda\le 113/40$. The second proves coexistence
at $97/20$. No monotonicity of the phase diagram is used.

Run `python -I run.py` with Python 3.12 and NumPy 2.2.6. Allow several
minutes on one core. All graphs and numerical witnesses are constructed
and checked in memory. The last line is the JSON claim.

The background ideas are vertex deletion and self-avoiding walks as in
[Sinclair et al.](https://arxiv.org/abs/1306.0431), and the homogeneous
box comparison and contour shift of
[Blanca et al.](https://arxiv.org/abs/1611.01115). We give the arguments
needed here, including the local rules, the bounds between grid points,
and the charge for shared witnesses at turns. No tables or numerical
estimates from those references are inputs.

## 1. Uniqueness

### The recursion

In a finite region remove the sites forbidden by occupied boundary
neighbors. At a remaining vertex write $R$ for the occupied to empty
partition function ratio, $h=\log(1+R)$ and $p=1-e^{-h}$. List the
remaining neighbors in any order. Child $i$ queries neighbor $i$ in the
graph with the vertex and all earlier neighbors deleted. Then

$$R=\lambda\exp(-\sum_i h_i),\qquad
 |\partial h/\partial h_i|=p.$$

Indeed the ratio divided by the activity is the probability that all
neighbors are vacant after deleting the queried vertex. Exposing their
vacancies in order gives the product of the conditional probabilities
$1/(1+R_i)$. Every path of queries is self-avoiding. We use the recursion
only at distances from the boundary where the original lattice is intact.

### Which deletions are remembered

After the initial query, take the incoming step as the positive horizontal
axis. Its source $(-1,0)$ is deleted. Reflection in this axis is allowed.
A marked site is certainly deleted. A group in `automaton` also knows
exactly which of the three possible children exist. On the second
Manhattan shell the two rear diagonals $(-1,\pm1)$ are known exactly if
reachable in two steps through a remaining first neighbor. The site
$(-2,0)$ cannot be reached in two such steps. Other unmarked sites beyond
the first shell may be deleted.

Resolve the five forward second-shell sites by trying all additions to
the marks there. In particular we can choose the actual deletions.
The resulting mask knows all first neighbors and all second neighbors
reachable through a remaining first neighbor. To trim a set of marks,
flood from the origin, retaining marked sites encountered as obstacles
and never crossing one. Stop after the given radius or the first layer
at which the budget is reached. A shorter radius may be used after
adding speculative marks. For the last band we instead flood to radius
seven. If more than seven obstacles are visible, retain just those through
the first Manhattan shell containing the seventh closest obstacle
(including all ties). Every budget exceeds three and every radius
is at least two. Thus exact information just specified survives trimming.
A dropped mark is simply forgotten. Reflection chooses coordinates for
the next ordering and respects both shells.

Query forward, then up, then down, skipping deleted sites. At each child
translate and rotate the known deletions, including the current site and
earlier neighbors. Every potential first neighbor of the child was the
parent or was reachable in two steps via this child. Its rear diagonals
were first neighbors of the parent. Thus the child satisfies its group
invariant. The full-degree root can use cyclic order. Its children start
with their source deleted and a subset of the rear diagonals deleted.
The four initial calls to `group` cover this, as the opposite neighbor
behind the source is screened by it. These arguments apply inductively
in a full lattice ball, with two layers to spare. Each list of cases in
the program overcovers the possible triples of child groups. All cases
in a group have the same degree $d$, checked in the code.

### A family of concave functions

Fix one activity band $[l,a]$ from `lower`, omitting zero. A degree $d$
message lies in the domain

$$l/(1+a)^d\le R\le a.$$

Use a finite set of slopes $u$ including zero. In the first band they are
all nonnegative. For each group $i$ define
$g_i(h)=\min_u(F_{iu}+uh)$. Here and below fixed-point quantities refer
to their real values after division by $Z=10^6$. For each possible common
slope $v$ let

$$B_{iv}=\max_{\text{cases of }i}\sum_{j\text{ child}} F_{jv}.$$

An absent child contributes zero. For actual messages,
$\sum_j g_j(h_j)\le B_{iv}+v\log(\lambda/R)$.
Use $c_v=a$ for $v\ge0$ and $c_v=l$ otherwise. The verifier proves, for
each group, each cell in its domain and every parent slope $u$, with a
single chosen child slope $v$ per cell,

$$ F_{iu}+uh\ \ge\ 1/Z+
 \max\{0,\ p(h)[B_{iv}+v\log(c_v/(e^h-1))]\}. \tag{1}$$

At zero the slope used is zero and the product has value zero. This
choice of $c_v$ bounds the child sum throughout the band even when $v$
is negative. In particular (1) gives uniform positive lower and finite
upper bounds on $g_i$, and
$p\sum_j g_j(h_j)\le g_i(h)-1/Z$.

The coordinate with differential $dh/g_i(h)$ therefore has an absolute
Jacobian row sum at most $1-1/(Z\max g_i)<1$, with the maximum over
all groups and their compact domains in this band. To see the implication
for arbitrary exterior conditions, truncate the common query tree deep
inside a full ball, keeping two extra lattice layers. Interpolate the two
sets of frontier messages linearly in $h$ and recompute upwards.
All domains remain valid because every child value stays between zero
and $\log(1+a)$. The same derivative estimate applies along the interpolation,
including at changes of the active affine piece by continuity of $g_i$.
The maximum transformed speed at the frontier is uniformly bounded.
It decays geometrically towards the top. The final full-degree query
costs only a fixed factor. Thus the single-site marginal has vanishing
boundary variation as the ball grows.

For clarity, order configurations by occupation on even sites and vacancy
on odd sites. The two checkerboards are the extreme boundaries. Single-site
heat-bath updates using common uniforms preserve this order, since a
site is occupied with probability $\lambda/(1+\lambda)$ when all neighbors
are vacant, and zero otherwise. On a finite box random-site updates
converge to the Gibbs law by detailed balance, irreducibility through the
empty state and a self-loop. This couples every boundary law between
the two extremes. On any fixed finite set the probability the extremes
differ is bounded by the sum of the single-site differences, tending to
zero. Conditioning any infinite Gibbs laws on the exterior proves equality
on every cylinder. Existence follows by a diagonal subsequence of finite
box laws, since each finite conditional Gibbs identity is local and
passes to the limit. This proves uniqueness on every band.

### Certifying the continuum and the arithmetic

The iteration proposes intercepts. For the final band, from $2.79$ to
$2.825$, a coarser grid supplies initial intercepts for the finer search.
This initialization can be arbitrary. The only acceptance test is
`target <= F` entrywise. The binary search merely selects an index.
Neither convergence of the proposals nor optimality of that index is
assumed.

The mesh in $R$ contains every domain endpoint. The code checks strict
ordering after converting to approximate $h$ values. The log routine
range-reduces to $1\le y<2$ and adds an integer multiple of $\log 2$.
With $t=(y-1)/(y+1)$ it sums the odd powers through 25 in
$2\operatorname{atanh}t$. At $|t|\le1/3$ the discarded part is bounded
by $2(1/3)^{27}/(27(1-1/9))$. Even multiplied by 33 and allowing truncation
to an integer, the absolute error is below $2/Z$. All series operations
use rational numbers. Thus `A` rounds up the slope times the logarithm
in (1) at the nodes, including the error of two logs for negative slopes.
On the first cell starting at zero the code enforces $v=0$.

Put $f=p(B+v\log(c_v/R))$ with $R=e^h-1$. Differentiating twice gives

$$-f''=(1-p)(B+v\log(c_v/R)+v/p).$$

Bound this above by adding $B$, the larger endpoint log term and
$\max(v,0)/p_{\rm left}$, then taking the positive part. The last quotient uses a
downward rounded denominator, with one unit added after integer division. For $v=0$ only
the positive part of $B$ is needed. This is `curvature`. A function with
$-f''\le K$ lies above its chord by at most $K(\Delta h)^2/8$, by
subtracting the parabola of second derivative $-K$ with zero endpoint
values. The program adds this amount to both endpoints, using an upper
width enlarged by four units. It takes the larger bound at shared nodes
and clamps upwards to zero. The resulting chords dominate the right
side before the strict margin in (1). Cells ending at the lower domain
cut from below are unnecessary.

For the endpoint product, `endpoint` uses `p + 1` (an upper bound on
$Z p_{\rm true}$) whenever the multiplier $B + A$ is positive and `p`
(a lower bound) whenever it is nonpositive, so the product before division
is always an upper bound regardless of sign. The 40 extra units easily cover
both downward integer divisions (for product and curvature remainder) plus
the strict margin $1/Z$ in (1). The parent affine evaluation loses
at most eight units from log error since $|u|\le4$. The downward division
of $uh$ is conservative. The extra 12 units in `target` therefore give
(1) by linear interpolation.

The code checks $|F|<8$ before forming any child sum. In scaled units
the signed 32-bit sums have magnitude below $24Z$, their differences
below $48Z$, and the slope-search cost differences at most $200Z$.
Node values after masking and clamping are bounded by $100Z$ in
magnitude before narrowing. The resulting parent updates have magnitude
below $107Z$. Products use signed 64-bit integers. Log arguments after
range reduction have exponent at most 32 in absolute value, the mesh
has $h<2$, and log offsets are bounded by $100Z$. The largest curvature
product is checked before multiplication against $8\cdot10^{18}$.
Bit sets and rational arithmetic use unbounded Python integers.

## 2. Coexistence

### The event and the interface

Write the even sites as a square grid with basis $(1,1),(1,-1)$,
choosing either handedness for the plane. Odd sites are its unit face
centers, adjacent to the four corners. Use a finite volume consisting
of the even grid box $[-n,n]^2$ and every incident face center. Outside
it fix the even checkerboard. For a fixed square block $S$ of $k$ by
$k$ face centers around a fixed origin face, let $D(S)$ mean that all
its neighbors are vacant. Take $n$ sufficiently large compared with $k$.

Call an odd site free if all four neighbors are vacant. On $D(S)$ take
the component containing $S$ in the union of all free odd sites and their
neighbors, with original lattice adjacency. It exists since consecutive
faces share corners. Denote it by $R_0$. It is finite since all its even
sites are vacant. Fill every finite component of its complement to get
$W$. Both $W$ and its exterior are connected. Fixed exterior evens all
have paths to infinity off $R_0$ using other fixed evens and incident
nonfree odds. Hence $W$ is within the volume.

Every cut edge has its inner endpoint in $R_0$ since filled holes do not
touch the exterior. This endpoint is a vacant even $e$, because free
odds include all their neighbors in the component. The exterior endpoint
$o$ is a nonfree, hence vacant, odd. In particular

1. Each boundary even belongs to a unit even-grid square with all four
   corners inside, provided by its free odd neighbor.
2. Each exterior odd on the cut has an occupied exterior even neighbor.
   All its inner neighbors are vacant.

Connect midpoints of cut edges within each original lattice plaquette.
If exactly two edges are cut they are adjacent and are paired. With
four cut edges, pair around the two exterior odds. Indeed opposite cut
edges alone would require a cut edge with the reverse parity. These
segments give disjoint simple polygonal cycles. Each cut edge crosses
its polygon and no other original edges cross it. To see this also at
a midpoint, the two incident segments lie on opposite sides of the
edge. All inside vertices lie on one side of each polygon by connectivity,
and all exterior vertices lie on the other, unbounded side. Thus there
is only one cycle, since every cut edge must cross it. The polygon
determines $W$.

Orient the traversal with the inside on the left. Each step pivots around
either the inner even (E) or the exterior odd (O). An E step occurs
precisely at a pair of diagonally opposite evens in an original plaquette
with one inside and one outside. Indeed, when both evens are inside the
pairing at a cut is around the exterior odd. Thus E steps are in bijection
with mixed nearest-neighbor edges of the even grid. Record each as the
ordered pair from inside to outside. Two successive pivots of the same
kind give a quarter turn, left for EE and right for OO. A change of kind
gives a straight continuation. These facts follow by rotating the vector
from the inner to the outer endpoint by a positive quarter turn at E
and a negative one at O. The total turn of a simple polygon is four
positive quarter turns, so the number of E steps minus the number of O
steps is four (the numbers of EO and OE switches agree).
If there are $m$ mixed edges then the cut size is $2m-4$.

Let a digit be the number of O pivots between consecutive E steps.
It is 0, 1 or 2, since three would give four inner neighbors to an exterior
odd. Write $x$ for the inner grid point, $a$ for the unit vector to the
exterior even, and $b$ for its positive quarter turn, choosing the
coordinate orientation for this listing so the next face is on the
$b$ side. The next mixed pair is given by

| Digit | Inside | Outside | Extra inside |
| --- | --- | --- | --- |
| 0 | $x$ | $x+b$ | |
| 1 | $x+b$ | $x+a+b$ | |
| 2 | $x+a+b$ | $x+a$ | $x+b$ |

Indeed, around the face one passes zero, one or two further inner corners
starting from $x$ away from $x+a$, stopping just before the next outer
corner. With two, the already known $x+a$ is that outer corner. This
also proves reconstruction from the starting mixed pair and the digits,
including the intermediate cut edges.

### Forced witnesses and repeated visits

A digit 2 forces the exterior even $z=x+a$ to be occupied by property 2.
This site is variable even at the boundary of the finite volume. Two
perpendicular grid neighbors of $z$ are in the even box, so both its
coordinates are within the box. A run of consecutive twos uses just
one such witness.

For fixed $z$, place its four axial grid neighbors in cyclic order.
Every incident mixed edge occurs just once. Each 2 using $z$ links
two consecutive members of the cyclic list that are inside, through a
face whose fourth corner is also inside. Links sharing an endpoint must
occur consecutively in the traversal, since the corresponding mixed
edge occurs once. Thus if two distinct runs use $z$, they use disjoint
pairs. There can only be two, each a singleton, and all four axial
neighbors are inside. At both ends of either link the other incident face
cannot also give a link. Its fourth corner opposite $z$ must be outside,
since otherwise there would be three inside corners and a link. The two
inside corners of this face are therefore opposite, and the digit there
is 0 (in either traversal direction). So both singleton runs have the
pattern 020.

Put $p_*=\lambda/(1+\lambda)$. Charge the first 2 of each cyclic run
a factor $p_*$ except that a 2 flanked by zeros gets $\sqrt{p_*}$.
All other positions have factor one. There is no all-2 cycle by the
turn count. If $r$ distinct sites are forced, the product $P$ of the
charges is at least $p_*^r$, including all possible coincidences.

### Shift comparison

For each contour pick a fixed original unit vector $s$ maximizing
$|H|$ for $H=\{x\in W:x-s\notin W\}$. Summing over the four directions
counts all cut edges. Hence $|H|\ge(2m-4)/4$. These sites are even.
Translate the occupied sites of $W$ by $s$ and leave the exterior unchanged.
None leave $W$ because inner boundary sites are vacant. No conflict
across the cut is possible since exterior boundary sites are vacant.

Each subset of $H$ can now be occupied. Indeed $H$ has no translated
sites. An inner neighbor $y$ of $x\in H$ cannot be occupied after
translation, since its putative preimage $y-s$ in $W$ would be adjacent
to $x-s$ outside. Exterior neighbors are vacant as well. Given the contour,
the image identifies the added set by intersection with $H$, and then
determines the original configuration by inverse translation.

All images satisfy $D(S+s)$, defined again by vacancy of all neighbors.
For each neighbor $e$ of $S$, $e$ is vacant in $W$, so $e+s$ is either
vacant by translation or is a vacant exterior boundary odd. The additions
are even. The forced exterior evens remain occupied. Conditional on the
odd sites, variable even occupations are independent with probabilities
either zero or $p_*$. The image event $D(S+s)$ depends only on the odd
sites. Writing $\mu_n$ for the finite box law, the total probability of
inputs for this contour is thus at most

$$ (1+\lambda)^{1-m/2} P\,\mu_n(D(S+s)). $$

Here the added subsets contribute a total relative weight
$(1+\lambda)^{|H|}$. This is an inequality for sums of weights, so no
independence between different contours is needed.

### Finite memory count and infinite tail

The program builds a directed graph of ternary words, with a leading
1 as a length marker. Follow the table from the normalized initial mixed
edge $(0,1)$ on the even grid (the second entry is the first coordinate
unit vector). Keep all words of length $j$ with $j$ plus the Manhattan
distance of the current inner endpoint from the starting one at most
20, subject to the following necessary tests along the word.

* No repeated oriented mixed edge.
* No site labeled both inside and outside.
* Every recorded inner site has an incident square with no recorded
  exterior corner, by property 1.

For the third test, all recorded inner sites are on the cut, including
the extra site of a 2. With row stride 49 the visited sites and the
one-step tests fit inside the bit board even for the extra trial step.
Shifting the exterior mask by one column and one row marks the lower
left corners of spoiled squares. Intersecting its four translates marks
sites with all four squares spoiled.

The depth-first enumeration stops on a budget failure. For digit 2 the
inner endpoint can move two Manhattan units, so the graph need only keep
words for which every prefix passes. An extension passing the three
geometric tests may fall outside the stored tree. In that case the
transition uses the longest stored suffix of the extended word, always
available since the empty word is stored. All suffixes normalize by
translation and rotation. We use only $k\ge23$, so $m\ge k-1>21$
by the perimeter bound below. A stored word contains at most 20 digits.
Even on the closing step, the repeated initial edge is outside the
remembered segment, since all $m$ mixed edges before closure are distinct.
Every such traversal can therefore be read from the empty state. At least the last two digits are retained after
two steps, since any valid two-step word fits. Loss of longer history
can only admit extra walks. At the ends of a linear reading at most
three charges differ from cyclic charging, a factor bounded by $p_*^{-3}$.

The matrix entry for a digit equals its charge for the preceding digit
divided by $\sqrt{1+\lambda}$, with contributions to the same destination
added. The history 22 has already paid for its run. History 02 followed by
0 uses the square-root charge. All weights are bounded upwards by integer
numerators over `denom`, taking scale $10^5$, rounding charge factors
up and rounding the denominator down by integer square root.
The last vector entry is a zero sentinel for missing arcs. The successful
test gives a strictly positive integer vector $v$ on the real states with
$Mv\le qv$ where one explicit choice is

$$q=1-1/(\mathrm{denom}\,\max v)<1.$$

Iteration merely searches for this witness. All matrix products fit in
signed 64 bits since the checked vector maximum is below $10^{12}$ and
each of three numerators is at most $10^5$. Thus the total normalized
weight of length $m$ words is at most $q^m\max v/\min v$ with the minimum
over real states.

For an explicit placement bound, in even-grid coordinates the polygon
has $2m-4$ segments of length $1/2$. Its coordinate ranges contain the
fixed origin face and have width at most $m$. The initial mixed edge is
within two grid units of a polygon point. There are at most
$4(2m+7)^2$ choices including direction. The polygon encloses $S$, so
$m\ge k-1$. For $K=k-1\ge22$ the ratio of $\mu_n(D(S))$ to the maximum of
the four translated event probabilities is bounded by

$$4(1+\lambda)p_*^{-3}\frac{\max v}{\min v}\ q^K
\left[\frac{(2K+7)^2}{1-q}
+\frac{4(2K+7)q}{(1-q)^2}
+\frac{4q(1+q)}{(1-q)^3}\right].$$

This sums all lengths and tends to zero. Fix $k$ large enough to make
it less than one. Under uniqueness every subsequential infinite-volume
limit would be the unique Gibbs law and hence translation invariant.
The cylinder $D(S)$ has positive probability, since making any fixed
finite set vacant has conditional probability at least
$(1+\lambda)^{-\text{size of set}}$. Passing to a subsequential limit
would therefore make the ratio one, a contradiction. This proves
nonuniqueness at the upper endpoint. Every larger proposed initial
interval contains that activity, proving the claimed upper bound on
the supremum.
