# A two-sided interval for the square-lattice plane rotator

[Problem statement](https://lefttosolve.com/physics/p/planar-xy-model-bkt-temperature)

For the free-box definition in the question the enclosure is

$$
                   \boxed{50/149\ \le T_c\le\ 1000/887}.
$$

The two tests are at inverse temperatures $149/50$ and $887/1000$.
The first uses a correlated pair of discrete Gaussian weights on each split
edge. The second pins one sublattice to four angles, then uses the interaction
of the two sign systems to improve the Ising comparison. All numerical
inequalities below are checked by run.py using integers and fractions.
It needs only the standard library, one process and about ten seconds in the
repository Docker sandbox. The listed mixture is a witness. How it was found plays
no role in the proof.

For context, the main antecedents are
[van Engelenburg and Lis](https://doi.org/10.1007/s00220-022-04550-3) for currents,
[Aizenman, Harel, Peled and Shapiro](https://arxiv.org/abs/2110.09498)
for degree reduction,
[Lammers](https://doi.org/10.1007/s00440-021-01087-9) for breaking ties at zero,
and [Aizenman and Simon](https://doi.org/10.1016/0375-9601(80)90493-4)
for rotor comparison. The arguments needed here are given below.
In particular no input about critical stiffness or asymptotic scaling is used.

## Common conventions and positivity

Use normalized circular measure, one coupling per undirected edge, and
write $G(x,y)=E\cos(\theta_x-\theta_y)$. On a finite graph, expansion
of each exponential gives the Fourier coefficients

$$
 I_n(\beta)=x^{|n|}\sum_{j\ge0}\frac{x^{2j}}{j!(j+|n|)!},
 \qquad x=\beta/2 .
$$

In particular all integer cosine moments are nonnegative, by integration
of characters. They increase when a nonnegative multiple of any integer
cosine is added to the exponent. Indeed the derivative is a covariance.
Take independent copies and use half the product of differences.
Under the map $(u,v)\mapsto(u+v,u-v)$ uniform product measure stays
uniform (test characters). Each cosine difference gives
$-2\sin(m\cdot u)\sin(m\cdot v)$ and each duplicated interaction gives
$\exp(2J\cos(k\cdot u)\cos(k\cdot v))$. Expansion gives a sum of squares
with nonnegative coefficients. All these expansions converge absolutely.
Thus free correlations increase under graph extension and in $\beta$.
Their limit is independent of exhaustion by containment, and translation
invariant on the square lattice. Exponential decay at the smaller test
value and its failure at the larger suffice for the claimed interval.

Here are two elementary facts used several times.

1. For zero-field ferromagnetic Ising spins all product moments are
nonnegative. Expand the exponent in nonnegative powers and sum independent
symmetric signs. Covariances of spin products are also nonnegative. In two
copies condition on the set where the spins agree. The first spins have
independent Ising laws on that set and its complement with doubled internal
couplings. A difference of products is zero or twice the first product,
according to parity on the complement. This proves the assertion and
monotonicity by differentiation.
2. For a positive density relative to independent ordered coordinates,
if all two-coordinate likelihood ratios are increasing (for $x<x'$,
$f(x',y)/f(x,y)$ increases in $y$, fixing the rest), increasing
functions have nonnegative covariance. For one variable this follows by
multiplying differences on two copies. Induct by conditioning on the last
coordinate. Its increase tilts the conditional law by an increasing
function, so by induction the conditional means increase. Use the covariance
decomposition into mean conditional covariance and covariance of conditional
means. This also proves the conditional monotonicity just used. A decreasing
tilt consequently lowers increasing expectations. Nonnegative mixed
derivatives of the log density suffice by integration. Finite coordinates
and continuous coordinates with arbitrary product base measures are both
allowed. Only bounded functions or integrable limits thereof are needed.

## 1. A consequence of exponential decay

On a square box the integral for the partition function sums integer
currents of divergence zero, with weight $\prod_e I_{j_e}(\beta)$.
They are exactly the rotated gradients of integer face heights $h$
with exterior height zero. Integrate signed currents along dual paths
from the exterior. The sum around each primal vertex vanishes, hence so
does that around any closed dual walk by adding elementary circuits.
This proves existence and uniqueness, including the boundary edges.
Thus on the square of interior faces the measure has weight
$\prod w(h_i-h_j)$, $w(n)=I_n/I_0$, including every edge to a fixed
zero neighbor.

We show that exponential decay implies, uniformly in boxes and subsets
$S$ of their faces,

$$
                  E\left[\left(\sum_{f\in S}h_f\right)^2\right]\le C |S|.       \tag{1}
$$

Here and throughout this proof constants may depend on the fixed temperature.
For details, expand each edge in directed arrows, with weight
$x^{l+r}/(l!r!)$ for the two counts. The difference has the required
Bessel weight. Divergence $\delta_a-\delta_b$ instead of zero gives
partition sum $ZG(a,b)$ by character integration.

Superpose two independent sourceless systems colored red and blue.
Label the $m_e$ arrows of each edge distinctly, assigning colors and
directions, with weight $x^{m_e}/m_e!$ per assignment. The multinomial
count recovers the two systems. At each vertex pair incoming arrows
bijectively with outgoing arrows uniformly, ignoring colors. A pairing
resolves directed loops, and contributes the reciprocal factorial of the
incoming count. One may leave any specified vertices unpaired by summing
over their pairings. Reversing a whole loop and interchanging its colors
preserves weight and both divergences. Indeed at each step the change of
each color's current is minus the original directed step, regardless of
color. Index the loops by their least arrow labels in a fixed ordering.
Reversing just one of two distinct loops therefore cancels their cross
term in the product of total windings. The sum of the two heights at a face is the total
winding there, with a consistent sign convention.

For distinct $a,b$, the probability of a loop visiting both is at most
$2G(a,b)^2$. Cut all pairings there. Such a loop requires an $a$-to-$b$
segment. Reverse and change colors on one such segment, including reversal
of its internal pairings. Both systems now have divergence
$\delta_b-\delta_a$. With the segment marked this is a bijection onto
configurations with a marked $b$-to-$a$ segment. If there were $k$
forward segments there were also $k$ backward ones, by balance. There
are now $k+1$ backward ones, so counting marks with factor $1/k$
costs at most two. Divide by the original partition sum squared.

For clarity, let $M_a$ count incident arrows of both colors. Its fourth
moment is bounded uniformly since multiplying the weights by $e^{M_a}$
changes the couplings on at most four edges by a bounded amount, and
cosines are bounded. For a loop winding nontrivially around both $f,g$,
let $d\ge1$ be its vertex diameter in supremum norm. Its bounding
rectangle contains both face centers, and all its vertices are within
$d+1$ of $f$. Its absolute winding at either face is at most its
length, by counting crossings of a ray. The sum of squared lengths of
all such loops of diameter $d$ is bounded by
$(\sum_{a:\,|a-f|_\infty\le d+1} M_a)^2$ times the indicator of some
loop visiting a pair at distance $d$ there. The indicator has expectation
bounded by a polynomial in $d$ times an exponentially decreasing function,
by the preceding switching bound, a union bound and the infinite-volume
hypothesis. Cauchy-Schwarz and the fourth moment bound thus give exponential
decay after summing over $d\ge |f-g|_\infty$. The winding cancellation
gives this bound for $2|E h_f h_g|$ since the copies are independent
and centered. Summation proves (1).

## 2. Transferring (1) to a trivalent graph

For either the Bessel measure or a pinned discrete Gaussian with positive
edge precisions, and any real linear forms $L,P$ on the free heights,

$$
               \operatorname{Cov}(L^2,\cos P)\le0.               \tag{2}
$$

In two copies put $u=h+h'$, $v=h-h'$. After fixing their common
coordinatewise parity, they range independently over the same coset.
The difference of squares is $L(u)L(v)$, the cosine difference is
$-2\sin(P(u)/2)\sin(P(v)/2)$. For a Gaussian the duplicated density
factors identically in the two variables. For Bessel weights it is a
nonnegative sum of such identical products. Indeed the edge factor for
differences $s,t$ of $u,v$, up to a constant, is

$$
 I_{(s+t)/2} I_{(s-t)/2}
 =\sum_{k\ge0}\frac{(2\beta)^k}{k!}
 [z^s]\left((z+z^{-1})/2\right)^k
 [z^t]\left((z+z^{-1})/2\right)^k .
$$

This follows by the same sum and difference change of angles as above.
Thus the covariance is minus a sum of squares. Absolute convergence
follows from finite second moments and the nonnegative expansion.
Replacing the cosine difference by another difference of squares also
gives $\operatorname{Cov}(L^2,P^2)\ge0$.

Use the probability law of $(q,r)$ given by ROWS in run.py, dividing
the first two entries by 1000 and normalizing the final column. Put

$$
 W(n)=E_{q,r}\sum_{k\in\mathbb Z}q^{k^2}r^{(n-k)^2},
 \qquad R_n=W(n)/w(n).
$$

The first numerical property proved below is

$$
                 R_0+2\sum_{n\ge1}R_n\cos(n\theta)>0             \tag{3}
$$

at $\beta=149/50$. Hence $R_n$ is the Fourier coefficient of a
positive finite measure. The product of these factors over all edges
is a positive mixture of cosines of real linear forms, by independent
integration and taking real parts. By (2), reweighting the whole Bessel
law by this product decreases the second moment of every linear form.
Consequently (1) holds for edge weights $W$.

Orient the height edges east and north. Include both outgoing edges of
each tail having an edge incident to the box, adding edges between pinned
zeros as necessary, which only inserts constants. Split each edge through
a new integer vertex. Its two differences $k,l$ have joint factor
$E q^{k^2}r^{l^2}$, independently parameterized from edge to edge
before normalization. Integrating the intermediate height gives $W$.
At every tail now condition the two outgoing intermediate heights to
be equal. Call the resulting common vertex the child of the tail.
The tail-child edge is the trunk and the two edges from the child to
the east and north neighbors are the sides. This graph is planar and
trivalent in the bulk. One can draw each child just northeast of its
tail, keeping the cyclic order of the four old directions.

Here is why this simultaneous conditioning can only decrease the
second moments on the original sites. Fix all parameters. The Gaussian
law then satisfies (2), and the indicator of all the equalities is a
positive mixture of cosines by integrating their integer differences
against independent uniform angles. The conditional second moment
therefore decreases at fixed parameters. Moreover the probability of
the equalities is decreasing in each ordered row index. To see this,
the derivative of its log with respect to a log edge weight parameter
($\log q$ or $\log r$) is the conditioned minus the original mean
squared difference, nonpositive by the same reasoning. Both parameters
increase together in the table. The preconditioning second moment
is increasing in each index by the squares covariance inequality.
Finally the law of the indices, tilted from the independent rows by
the Gaussian partition sum, satisfies fact 2 above since mixed derivatives
of the log sum are covariances of squared differences. Averaging first
the pointwise comparison and then using the decreasing tilt proves
the claim. All sums and derivatives here have Gaussian tails on a finite
pinned graph. We have proved (1) on original sites of the merged model.

### Exact Fourier check

Write $x=\beta/2,\ H=912/1000$. Since $q\le H,\ r\le H^3$ and
$k^2+3(n-k)^2=3n^2/4+4(k-3n/4)^2$,

$$
 W(n)\le50 H^{\lfloor3n^2/4\rfloor}.
$$

Indeed each unit shell about the real center contains at most two
integers with distances in $[j,j+1)$, and $2/(1-H)<50$.
Use $I_n\ge x^n/n!$ for $n\ge0$. From $N=52$ on, the successive
majorant ratio is at most $(n+1)H^n/x<1/2$, checked at $N$ together
with monotonicity. Thus the full cosine tail is at most

$$
  4\cdot 50 H^{\lfloor 3N^2/4\rfloor} I_0 N!/x^N .
$$

The routine series bounds the displayed Bessel sum without
the leading power by terms through 40 and a geometric remainder using
the first unused ratio, which only decreases thereafter.

For $0\le n<N$ keep $|k|\le K=72$, rounding each power down to a
multiple of $10^{-115}$. A product loses at most twice that unit.
The omitted contribution is at most $2H^{(K+1)^2}/(1-H)$.
Interval division now gives $R_n$ to within $2\cdot10^{-12}$ of
the lower rounded coefficient before doubling. The total error, including
the tail, is less than $10^{-6}$.

Subtract this allowance from the constant term. To check positivity
of the resulting polynomial put $\cos\theta=2u-1$ and use
$T_0=1,T_1=z,T_{j+1}=2zT_j-T_{j-1}$ for $\cos(j\theta)=T_j(z)$.
For degree $d$, the coefficients of $u^i$ in the Bernstein basis
$\binom dj u^j(1-u)^{d-j}$ are $\binom ji/\binom di$ by binomial
expansion. The code scales these by $d!$ and uses exact midpoint
subdivision. For coefficients $b_j$, the left coefficients are
$2^{-k}\sum_{j=0}^k\binom kj b_j$ at index $k$, by substituting
$u/2$. Reversal gives the right half. Repeated adjacent sums with
a common power-of-two scaling implement this formula. Every leaf has
strictly positive coefficients, sufficient since the basis is nonnegative
and sums to one. This proves (3).
## 3. Why (1) is impossible after merging

On each triple of edges give the trunk and sides tie signs. In binary
order 000 through 111, trunk most significant, their probabilities in
thousandths are

$$
                   (137,125,125,113,113,125,125,137).
$$

Here 1 denotes minus. Triples are independent of heights and of one
another. Equivalently the sides are independent fair bits, and the trunk
is a fair independent bit with probability $1-8d$, copying either
particular side with probability $4d$ each, where $d=12/1000$.
These probabilities follow by conditioning on the sides. Using a
uniform threshold for the conditional trunk bit makes all three increasing
functions of independent variables. Their law is associated by fact 2
and is invariant under sign reversal.

Color an edge minus if both endpoints have height at most zero and
at least one is negative, or both are zero and its tie sign is minus.
Define plus by reversing signs. Opposite strict heights give a blank edge.
The two colors are disjoint. Plus events increase with heights and plus
tie signs, and minus events decrease.

### A path from the pinned boundary

Condition on the Gaussian parameters and on $|h_i-1/2|=s_i$, including
the new vertices. The signs of $h_i-1/2$ are Ising spins with pinned
minus boundary. For an edge of weight $p^{(h_i-h_j)^2}$, keep a bond
between equal signs with probability $1-p^{4s_i s_j}$, independently,
and never between opposite signs. Use the product of the two $q$'s
for a trunk. Indeed after factoring out $p^{(s_i-s_j)^2}$, the weight
is $p^{4s_i s_j}+(1-p^{4s_i s_j})1_{\rm equal}$. Thus given bonds,
magnitudes and parameters each component missing the pins has an
independent fair sign. All components touching pins are minus.

For a set $S$ of original free sites the probability that none touches
a pinned component is at most $4C/|S|$. On this event the conditional
mean of $\sum_{i\in S}h_i$ is $|S|/2$, so this follows by squaring
and using (1). We next show that the pinned paths can be covered by the
minus coloring in distribution.

Given actual heights, the posterior on each row is tilted independently
by $q^{k^2}r^{l^2}$ for that row's two differences. It thus dominates
the prior in the row order by fact 2. Couple using common quantiles.
For a zero-zero edge the bond probability is precisely one minus the
edge parameter. Those bonds are therefore dominated, given heights,
by the following unconditioned experiment on each triple. Draw two
independent prior rows, open each side with probability $1-r_i$
and open the trunk with probability $1-q_1q_2$, independently given
the rows. This also follows directly by using common uniforms.

The routine check_coins checks every increasing subset of the eight
patterns, proving that this experiment is dominated by the minus tie
bits. For side bit $i$, write $f_0(r)=r,f_1(r)=1-r$.
The probability of trunk closed and sides $i,j$ equals
$E[q f_i(r)]E[q f_j(r)]$. Subtract this from
$E[f_i(r)]E[f_j(r)]$ for trunk open. These are exactly the numbers
compared. Increasing-set domination suffices also for any increasing
function by summing its level sets, and for independent triples by
replacing one at a time. No assertion of independence of the three
posterior bonds is needed. Along a pinned bond path all heights are
nonpositive and every edge other than zero-zero already has minus color.
Applying domination to the increasing path event proves

$$
  \Pr(S\text{ has no minus path to a pin})\le 4C/|S|.             \tag{4}
$$

### From four arms to a contradiction

Here are details to handle infinite-volume and planarity issues without
assuming an infinite-volume percolation theorem. Translate the origin
uniformly over the original sites in each growing square, using the
same translation for the children. Take a subsequential limit of local
laws. The original heights are tight by (1). At a child, conditional on
neighbors and parameters, the law is a discrete Gaussian centered at a
weighted average of the three neighbors, with precision bounded above
and away from zero by the finite table. This gives tightness there too
(sum Gaussian tails and retain the nearest integer in the denominator).
A diagonal subsequence on finite windows gives consistent laws with no
mass lost. They define a random configuration by sampling successive
sites from the conditional finite laws. Windows hitting the boundary
have vanishing probability. The limit is translation invariant because
a fixed shift changes a vanishing fraction of the averaging square.
Ties stay independent of heights with the specified triple law.

The limiting height law allows any prescribed finite reassignment
with positive conditional probability. Indeed on each finite set the
conditional weights are products of the incident triple factors

$$
       \prod_{i=1,2} E[q^{(h_{\rm tail}-h_{\rm child})^2}
                          r^{(h_{\rm child}-h_{{\rm neighbor},i})^2}],
$$

using all triples affected, and are positive with finite normalizer.
The conditional identity tested against any exterior cylinder event
passes to the limit since the kernel depends on only finitely many
neighbors. It extends to all exterior events by approximation with
cylinder events (the class approximable in probability is a sigma field).
The same holds with ties included. In particular a fixed finite
reassignment gives a law absolutely continuous with respect to the
original one.

For either color there is almost surely at most one infinite component.
We supply the counting proof. Each event specifying the number of
infinite components is invariant and hence unchanged almost surely by
any given finite reassignment. Indeed approximate the event with arbitrarily
small error by cylinders and translate those cylinders off the finite
set. Their errors under the reassigned law tend to zero as well by
absolute continuity. Suppose a finite count greater than one has positive probability.
Then some connected square of cells (a cell is a tail and its child) meets
two infinite components with positive probability. Setting every height
there strictly to the chosen sign connects all such components, losing
no incident edge of that color and creating no new infinite component
disjoint from them.

If there are infinitely many with positive probability, some fixed
square meets at least three with positive probability. The same filling
makes it a connected square whose deletion splits its component into
at least three infinite pieces. Tile by translates of that fixed square.
In a large square of tiles the expected number of such splitting tiles
strictly inside grows at least as its area. Deterministically it is at
most the number of boundary vertices. To see this, in the induced
finite colored graph contract the connected splitting tiles strictly
inside. Each contracted vertex separates at least three groups of
boundary vertices in its component, by following the infinite pieces
to their first boundary hits. Contractions of other connected tiles
cannot join different pieces. Take a spanning tree per component and
prune leaves other than boundary vertices. Each specified vertex still
has degree at least three, and the number of such vertices is bounded
by the number of leaves by summing degrees. This gives the contradiction.
Moreover outside any fixed square of cells there is at most one infinite
component of each color in the induced exterior graph. Otherwise filling
the square strictly with the opposite sign would violate uniqueness.

It remains to force alternating arms. Fix a large square $B$ of cells
around the translated origin, with original sites $S$. In the finite
system consider the cyclically ordered edges leaving $B$. An arm uses
one such edge and then stays outside $B$ to a pin. The drawing can
equivalently use a small disk for each old site containing its child
and trunk, with four ports in compass order. A square contour cuts
exactly the indicated edges. By the last exit of a path, (4) bounds
the probability of no minus arm when $B$ is interior.

Condition now on the parameters and on $|h|$, this time reflecting
about zero. The signs at nonzero sites have a zero-field ferromagnetic
Ising law by expansion of the squared differences. The pins are zero.
Thus conditionally the coloring is symmetric and positively associated
for increasing events by fact 2 (the Ising density satisfies its
likelihood-ratio condition) and the tie construction. Each individual
edge has conditional minus-arm probability at most $1/2$.
Take $\epsilon=1/8$ and choose $B$ so large that $4C/|S|$
is less than $(\epsilon/2)^4/4$. By Markov's inequality, with
probability at least $3/4$ over the conditioning the no-minus-arm
probability is below $(\epsilon/2)^4$.

In that case scan the exit edges in order, cutting off a consecutive
arc as soon as its probability of no minus arm is at most $\epsilon$.
The new probability is at least $\epsilon/2$ by association with the
single-edge failure. If fewer than four arcs could be completed, association
of all the failures including the remaining arc would give a full failure
probability at least $(\epsilon/2)^4$. By symmetry and a union bound
there is probability at least $1-4\epsilon$ of arms of alternating
colors on the four arcs. Thus with a fixed positive probability there
are four cyclically alternating exits with arms reaching any fixed
larger square, as the pins recede. This latter event uses only a finite
window. Pass to the limit, then increase the outer square. The events
decrease, and there are finitely many choices of exits. Unbounded paths
give infinite simple rays by successively choosing continuations with
unbounded remaining lengths in a locally finite graph.

This contradicts exterior uniqueness. The two plus exits can be joined
outside, as can the two minus exits. These connections would have to
cross because a simple joining arc together with either intervening contour
arc separates the other two exits on the exterior side (equivalently
compactify the exterior to a disk). They cannot share an edge, and a
common internal vertex would need four incident edges. The drawing has
degree three. This finishes the proof of failure of exponential decay
at $149/50$.
## 4. High temperature via two sign systems

Fix $\beta=887/1000$. Use large finite unions of complete stars
centered at white sites of the checkerboard, with all their black
neighbors, taking the white centers in growing squares. These exhaust
the lattice. Force all black angles onto the four diagonals by adding
$J\cos(4\theta)$ at each black site in coordinates rotated by
$\pi/4$, and sending $J$ to infinity. In those coordinates the
four maxima are the coordinate directions, which are the desired
diagonals after rotating back. This raises correlations by the common
positivity argument. The limit is the uniform four-point base measure
by quarter-turn symmetry and exponential suppression outside any
neighborhoods of the maxima, followed by weighting by the continuous
interaction.

Black spins now have independent base signs in their two components,
each of magnitude $1/\sqrt2$. At each white center take an independent
uniform first-quadrant angle $\alpha$ and two fair base signs. Set

$$
 X=\beta\cos\alpha/\sqrt2,\quad Y=\beta\sin\alpha/\sqrt2,\quad
 p=\tanh^2 X,\qquad q=\tanh^2 Y .
$$

In this section $q$ is a new variable. Order the amplitudes by
increasing $X$, so $Y$ decreases. Conditional on amplitudes, the
two sign layers are independent zero-field Ising models with common
coupling $X$, respectively $Y$, on the four edges of each star.
The amplitude law has density proportional to $Z_X Z_Y$ against
independent quadrant angles. Use normalized sign sums throughout.
Black-black dot correlations equal the mean first-layer sign correlation
by interchange symmetry.

This law and versions with any stars deleted from either layer satisfy
fact 2. Indeed mixed derivatives of log partition functions in different
couplings are sums of nonnegative Ising covariances. The two reversals
of order in the second layer preserve the ratio inequality. Multiplying
by positive one-site factors also preserves it.

For a star with coupling $U$ and neighbor signs $s_1,\ldots,s_4$,
summing the center gives

$$
 \cosh(U\textstyle\sum s_j)
 =\cosh^4 U\,(1+z P+z^2 Q),\quad
 z=\tanh^2 U,\quad P=\sum_{j<k}s_js_k,\quad Q=s_1s_2s_3s_4 .
                                                               \tag{5}
$$

In a partition sum the multiplier for reinserting a deleted star
therefore has $P,Q$ replaced by their deleted-system expectations.

### Removing the second layer

Process the white sites in order of increasing first coordinate,
breaking ties arbitrarily. At site $i$ remove its $Y$-star and
insert the one-site density factor
$\cosh^4 Y_i(1+D_i q_i)$, where $D_i=D=254/1000$ if the two
white centers at offsets $(1,1),(1,-1)$ are present, and zero otherwise.
Each operation raises the expectation of every increasing amplitude
function. Here is a proof, with expectations in the next paragraph
taken under the new law.

The old-to-new density ratio up to normalization is

$$
              R=\frac{1+B q_i+C q_i^2}{1+D_i q_i},
$$

where $B,C$ are the expectations of $P,Q$ in the remaining
$Y$-system. They are nonnegative and decreasing in all other
$X$'s. Given $X_i$, the ratio thus has nonpositive covariance with
any increasing function by fact 2. Also $E[B\mid X_i]$ and
$E[C\mid X_i]$ decrease with $X_i$ by conditional monotonicity.
We claim $E[B\mid X_i]\ge D_i$. It follows that $E[R\mid X_i]$
decreases with $X_i$, since for fixed $B'\ge D_i,\ C'\ge0$
the same fraction with $B',C'$ increases with $q_i$.
The conditional mean of an increasing function increases with $X_i$.
Covariance decomposition proves the asserted comparison.

For the claim it suffices to treat $D_i=D$. The two later stars
each join a distinct pair of the four neighbors of $i$ by a two-edge
path. Their contributions to $B$ are at least their respective $q_j$
by Ising monotonicity, deleting all other edges. Given all amplitudes
except that of such a $j$, its conditional mean of $q_j$ is at least

$$
 u=\frac{E_\alpha[\cosh(4X)\cosh^4 Y\,q]}
          {E_\alpha[\cosh(4X)\cosh^4 Y]} .
$$

Indeed the second-layer partition factor beyond $\cosh^4 Y$ is
increasing in $q$ by (5). The first-layer partition factor divided
by $\cosh(4X)$ also increases in $q$ since it is an average, with
weights independent of $X$, of
$\cosh(kX)/\cosh(4X)$ for $k=0,2,4$. These decrease in $X$
by logarithmic differentiation. Apply the one-coordinate inequality.
The numerical check gives $2u>D$.

We are left with an $X$-Ising model with independent base amplitudes
weighted by $\cosh^4 Y(1+D_i q)$, tilted jointly by $Z_X$.
The first-layer sign correlation is increasing at fixed amplitudes,
so its average has only increased.

### Replacing the remaining stars

We replace every star with $D_i=D$ by a constant Ising coupling
$K$ satisfying $\tanh^2 K=b=171565/10^6$. Boundary stars with
$D_i=0$ can remain random. When all other amplitudes are fixed, the
integrated star, ignoring a positive scalar, is $1+aP+cQ$, where

$$
  a=\frac{E_\alpha[wp]}{E_\alpha[w]},\qquad
  c=\frac{E_\alpha[wp^2]}{E_\alpha[w]},\qquad
  w=\cosh^4 X\cosh^4 Y(1+Dq).
$$

The replacement is $1+bP+b^2Q$. We prove that all two-point
correlations off the removed center increase. This includes pairs
involving other white centers.

First, for an ordinary zero-field ferromagnetic Ising model,

$$
 E[s_x s_i s_j s_k]\le
 E[s_xs_i]E[s_js_k]+E[s_xs_j]E[s_is_k]+E[s_xs_k]E[s_is_j].       \tag{6}
$$

If indices coincide this follows by cancellation and positivity.
Otherwise expand two copies with nonnegative integer edge counts and
weights $J^m/m!$. A spin product requires odd degree at exactly its
indices. Superpose the copies with distinct labels as in Section 1,
now undirected. With all four odd sites in the first copy and none
in the second, the component of $x$ in the total contains another
odd site. For each possible choice of partner, on totals connecting
them, exchange the colors along a deterministic simple path chosen
from the total. This bijects the colorings with the corresponding
split of the sources and preserves weights. Summing the three bounds
and dividing by the squared partition sum proves (6).

Use two copies of the exterior Ising model, the first with the
replacement factor and the second with the original factor. For a
two-point product the numerator of the difference, after multiplication
by the two partition sums, contains the difference of the products.
Condition in the exterior base measure on the agreement set as in fact 1.
The difference vanishes unless the observed sites are in opposite
groups. Otherwise it is twice the first-copy product. The star
multiplier in first-copy signs $s$ is

$$
 (1+bP(s)+b^2Q(s))(1+aP(\eta s)+cQ(\eta s)),
$$

where $\eta=1$ on agreement and $-1$ elsewhere. Only monomials
odd in both groups survive, by independent spin flips. Multiplying
the two polynomials using $s_i^2=1$ gives the following coefficients.
For a subset $A$ the rule is to sum over even $U$ of the second
factor, multiplying its coefficient and $\prod_{j\in U}\eta_j$
by the first coefficient at $A\triangle U$.

* For a two-two split each cross pair has coefficient
  $b-a-ab^2+bc$.
* For a one-three split each cross pair has coefficient
  $L=b-a+ab^2-bc$, and the four-site coefficient is $b^2-c$.
* A zero-four split gives no contributing terms.

The two-two coefficient is positive. In the one-three case factor out
the nonnegative correlation between the singleton and the observed spin
in its group. The four-point expectation in the other group is bounded
by the sum of the three pair expectations with the observed spin there,
by (6) and pair correlations at most one. Thus $L\ge\max(0,c-b^2)$
suffices. These inequalities are verified below.

For completeness the same replacement works after averaging the
other amplitudes. In the new law of those amplitudes the fixed star
is an ordinary Ising star, so fact 2 applies and the conditional
correlation is increasing. The ratio of the old integrated partition
sum to the new one is decreasing in each remaining coupling since its log
derivative is the sum of the old minus new correlations on that
coupling's four edges, just shown nonpositive. First use the pointwise
correlation comparison under the old law, then the decreasing-tilt
inequality under the new law. Iteration proves the comparison with
all interior stars fixed.

### Exact star check

For $i=0,1,2$ put $F_i(X)=8\cosh^4 X\,p^i$, and
$F_3(X)=8\cosh(4X)$. In the basis $1,\cosh(2X),\cosh(4X)$
their coefficients are the rows in check_stars by double-angle
identities. By reflection to the full circle and rotation,

$$
 E_\alpha\cosh(2mX)\cosh(2nY)=
 I_0\big(\beta\sqrt{2(m^2+n^2)}\big).
$$

The squared half-argument is rational. The code bounds
$E[F_i(X)F_j(Y)]$ by the same positive series as before, reversing
bounds for negative coefficients. All common factors cancel.
With upper bounds $a_+,c_+$, it verifies $a_+<b$,
$b-a_+-a_+b^2>0$ and
$b-a_++a_+b^2-bc_+>c_+-b^2>0$. These imply the claimed inequalities
since $b<1$. It also checks $(3-b)^2>8$, giving
$t=\tanh K=\sqrt b<\sqrt2-1$.
## 5. The Ising estimate and the infinite-volume limit

We give the needed planar Ising argument to specify the precise
threshold and boundary convention. On any finite square-lattice
subgraph with constant coupling $K$, write

$$
 Z_A=\sum_{\partial F=A}t^{|F|},\qquad t=\tanh K ,
$$

where $F$ is an edge subset and $\partial$ denotes odd vertices.
Expanding $1+t s_i s_j$ shows $G_I(x,y)=Z_{\{x,y\}}/Z_\varnothing$.
We prove a uniform exponential bound when $\rho=(1+\sqrt2)t<1$.

Use a terminal for each incident half-edge in a small disk at each
vertex, in cyclic order. Join opposite terminals along each original
edge by an external link of weight one. Inside each disk draw every
chord between its terminals with weight $t$. In a perfect matching,
the original edges whose external links are absent form an even subset,
with one internal pair per two used half-edges.

We recall the sign construction explicitly. A skew matrix's Pfaffian
is the sum over pairings of the product of the paired entries times
the permutation sign of the paired list. This sign for pairs ordered
within each pair is $(-1)$ to the number of interlacings of pairs
in the list order, by counting inversions. For any drawing in general
position one may sign the entries so that matching terms have sign
$(-1)$ to the number of crossings of distinct matched links, up to
one global sign. Indeed connect each terminal by a fixed auxiliary curve
to its own point on a large enclosing circle. Order by these points.
Interlacings count modulo two the crossings between the resulting
extended matched curves. A simple arc separates the disk into two,
and self-loops removed from an arc contribute even intersection parity
with a boundary-to-boundary curve. The crossings between auxiliary
curves at different terminals contribute a fixed total except for
those within the same pair, a correction per matched link. Crossings
of each link with auxiliary curves other than its two own are likewise
a correction per link. Absorb both corrections into entry signs. Curves
can be perturbed so that all intersections counted are transverse.

For each even subset the signed count of chord pairings in each disk
is one. On $2k$ cyclic points pair the first with point $j$, and
the crossing parity contributed is $j-2$ modulo two. Induct since
$\sum_{j=2}^{2k}(-1)^{j-2}=1$. Hence the absolute Pfaffian equals
$Z_\varnothing$, also with signed external weights if the corresponding
products of external signs are included inside the sum before taking
absolute values.

For distinct $x,y$ add one terminal in each of their disks and
an extra external link between these two, routing it outside disk
interiors except at its ports. It may cross other external links.
Use the sign construction for this enlarged drawing.
Let $M$ be its submatrix on ordinary terminals, retaining the
signs from the enlarged drawing. With the link forbidden there
are no external crossings. The absolute Pfaffian is $tZ_{\{x,y\}}$
because the two new terminals pair internally. The ordinary edges
whose external links are absent now have odd degree at $x,y$ and
even degree elsewhere, with one extra chord in total. With the link
used there can be signs from its crossings. Expanding on that prescribed
pair, with the extra external weight one, therefore gives

$$
                 |\operatorname{Pf} M|\le Z_\varnothing .
$$

In the ordinary-terminal matrix $M=J+T$ the external part is a
signed skew permutation, so $\|J^{-1}\|=1$ in Euclidean norm.
The internal part has norm at most $(1+\sqrt2)t$. To verify this,
for a disk of degree four, order the four terminals cyclically. The
three products of paired entry signs
$s_{12}s_{34},s_{13}s_{24},s_{14}s_{23}$ are identical because the
Pfaffian already supplies the minus for the crossing pairing.
To justify this comparison even if the local pairings do not extend
to matchings in the original graph, temporarily add dummy links pairing
all remaining terminals outside the four-point polygon. This is possible
since the remaining terminals are even in number and lie outside
that polygon. Dummy links may cross each other. The same sign construction works
unchanged on old entries, since each correction uses only the matched
link and the fixed auxiliary curves. Hold the dummy pairing fixed.
Only the crossing between the two local chords changes parity. Reordering
the four points cyclically changes the global sign by a common factor.
Therefore the determinant
of the block divided by $t^4$ is one, and the two squared singular
values of the unit-weight skew block, each repeated twice, sum to six
and multiply to one. The larger is $3+2\sqrt2$. For degree at most
three the maximum absolute row and column sums are at most $2t$.
The same argument applies in the two disks with an added port since
the additional terminal is on the circle, outside the polygon of the
ordinary terminals.

Consequently $M$ is invertible by the geometric series

$$
             M^{-1}=\sum_{k\ge0}(-J^{-1}T)^k J^{-1}.
$$

An entry joining disks at lattice distance $d=|x-y|_1$ vanishes
in terms with $k+1<d$, since only external steps change disks.
Its absolute value is at most $\rho^{d-1}/(1-\rho)$.
Let $v,w$ be the columns from the two extra terminals to the ordinary
ones, supported in the respective disks with at most four entries of
magnitude $t$. The absolute Pfaffian with the extra link forbidden is
$|\operatorname{Pf} M|\,|v^\top M^{-1}w|$, by eliminating the two
columns and corresponding rows. For the algebra used here,
$\operatorname{Pf}(A^\top M A)=\det(A)\operatorname{Pf}(M)$
because the pairing sum is alternating multilinear in the columns of
$A$. Block triangular elimination with identity diagonal thus preserves
the Pfaffian and leaves a two-by-two skew block with the stated entry.
Elimination of nonzero pairs in the same way, permuting as needed,
gives $\det M=(\operatorname{Pf} M)^2$ by induction, including a
zero block if singular. The duplicated singular values also follow
by pairing the eigenvalues of a real skew matrix as $\pm i\lambda$.
We conclude

$$
             G_I(x,y)\le 16t\,\rho^{d-1}/(1-\rho).               \tag{7}
$$

Finally we record a boundary inequality for Ising systems with arbitrary
nonnegative finite couplings. Let $H$ be an induced subgraph containing
$x$ and excluding $y$, with $B$ its inner vertex boundary. Then

$$
             G_I(x,y)\le\sum_{z\in B}G_{I,H}(x,z)G_I(z,y).
$$

Use the same even-subset expansion with edge-dependent weights.
Superpose a full subset with odd sites $x,y$ and an even subset
in $H$. Their symmetric difference contains a path from $x$ to
$y$. Choose one deterministically from the difference alone and
exchange memberships up to its first hit $z$ of $B$.
This preserves the product weight and the difference and is injective
for fixed $z$, with the required new sources. Divide by the partition
sums. This also covers a singleton path prefix.

Take $x$ black and $y$ black at distance $d\ge4$. In a sufficiently
large exhaustion all stars meeting the ball of radius $\lfloor d/2\rfloor$
about $x$ have been replaced by $K$. Conditional on all residual
amplitudes, apply the boundary inequality to this ball, using (7)
inside and the bound one outside. The resulting linear factor in $d$
times exponential decay is uniformly exponentially small, hence so is
the original black-black correlation. For a white endpoint $y$, in
the pinned-angle model before any star replacements the dot correlation
is at most $\sqrt2$ times the mean first-layer sign correlation, by
coordinate interchange, positivity and the component magnitudes.
Condition on amplitudes and apply the boundary inequality around $y$
on its star with its four neighbors. This bounds the sign correlation
by the sum of the four black-black correlations after averaging, which
we already bounded. Bounded distances can be absorbed in the constant.
Choose the checkerboard with the origin black and pass to the free limit.
This proves exponential decay at $887/1000$ and completes the enclosure.
## 6. Diagnostic for the proposed small boxes

This independent check explains the choice of the sign comparison.
For the XY model the inner-vertex form for an induced region $H$
is

$$
 G(x,y)\le\sum_{z\in\partial_{\rm in}H}G_H(x,z)G(z,y)
 \qquad (x\in H,\ y\notin H).
$$

In particular the coefficient is one per boundary vertex, with no
extra coupling or outgoing degree. To see this, repeat the labeling
in Section 1 with a sourceless red system restricted to $H$ and
a full blue system with divergence $\delta_x-\delta_y$.
Pair the combined arrows uniformly leaving one outgoing at $x$
and one incoming at $y$ unmatched. The path from $x$ ends at $y$.
Group by its first hit $z$ of the inner boundary, assuming $x$
is interior as the other case is immediate. For each group forget
all pairings at $z$, summing their normalized weights. The group is
recognizable after forgetting, since the initial path now ends at
$z$ without earlier boundary hits. Reverse this segment and change
colors. This is injective since the unmatched end at $x$ now traces
back to the cut at $z$. It gives red divergence $\delta_z-\delta_x$
and blue divergence $\delta_z-\delta_y$. The red restriction is
respected, and all pairing factors off $z$ are preserved. At a
balanced vertex of indegree $k$ there are $k!$ pairings, and
at a unit imbalance there are $(k+1)!$ when the smaller degree
is $k$, including the choice of unmatched arrow. There is no
factor at $z$ on either side. Dropping the image restriction and
dividing by the two partition sums gives the inequality.

At $\beta=13/12$ already, this boundary sum cannot contract on the
three proposed centered squares. Put $x=13/24$ in the series.
The single-edge correlation exceeds $t_0=47/100$. A unit square's
diagonal correlation exceeds $d_0=37/100$. Indeed on its two
length-two paths, current conservation gives the ratio

$$
 \frac{\sum_{n\in\mathbb Z} w(n)^2 w(n-1)^2}
      {\sum_{n\in\mathbb Z} w(n)^4}
 \ \ge\ \frac{2t_0^2}{1+2x^4/(1-x^4)}
$$

by retaining two numerator terms and using $w(n)\le x^{|n|}$
from the series. To reach $(r,j)$, $0\le j\le r$, retain just
a staircase of $j$ unit squares touching at consecutive diagonal
corners followed by $r-j$ horizontal edges. Correlations multiply
at articulation vertices by conditioning on the common angle and
using rotation and reflection symmetry. Adding back edges increases
correlations. Thus check_small_boxes verifies for each $r=2,3,4$
that the boundary sum is at least

$$
  4\left(t_0^r+2\sum_{j=1}^{r-1}t_0^{r-j}d_0^j+d_0^r\right)>1.
$$

By monotonicity this obstruction persists at larger inverse
temperatures. It concerns this particular sufficient criterion only.
