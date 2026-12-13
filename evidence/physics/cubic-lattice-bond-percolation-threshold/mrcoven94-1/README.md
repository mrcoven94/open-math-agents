# Bond percolation on the simple cubic lattice

Let $\theta(p)$ be the probability of an infinite open cluster at the origin
for independent nearest-neighbour bonds of density $p$.
The two finite certificates in `run.py` give

$$0.22610 < \sup\{p\mid \theta(p)=0\} < 0.33294.$$

Both checks use rational parameters slightly inside the claimed interval.
No numerical eigenvalue estimates or sampled probabilities
are used as bounds. The weights in the upper check can be treated as guesses.
Their validity is proved by an integer flow computation.

## Upper end. Carrying several heights into a new column

Write $p=332939/10^6$, $q=1-p$. Project onto the first two coordinates.
A discovered column of the square grid has a finite nonempty set of heights
already connected to the origin. We describe its input by a type $(n,s)$,
meaning we have at least $n$ heights with inclusive span at least $s$
(maximum minus minimum plus one). The types in `upper` are $(0,0)$ for
failure, $(1,1)$, and $2\le n\le s\le6$. Order them coordinatewise.
For any positive input we can keep just $n$ heights, retaining the two
extremes when $n\ge2$.

### A uniform expansion rule

The column's vertical bonds are untouched. Grow outwards from its two ends.
The numbers added have independent laws $\Pr(G=j)=q p^j$, $j\ge0$.
In a gap containing $d$ unoccupied heights between seeds, fill from both
ends. The number filled has law $\min(d,G_1+G_2)$ for fresh independent
copies. Indeed, if the first run stops at $a<d$, the other run can fill
at most $d-a$ remaining sites, using edges up to but excluding the failed
edge. This also explains why two runs can be used for a singleton's exterior.
All gaps and the exterior use disjoint edges.

The total gap length is at least $s-n$. The sum filled dominates
$\min(s-n,G_3+G_4)$ with fresh copies. To see this, concatenate gaps,
using independent Bernoulli sequences to fill each from the left and then
the right. Equivalently give each gap a stream of Bernoulli trials,
counting successes up to its capacity or its second failure. A single stream
read successively for all gaps gives these independent stopped samples.
Before the second failure of the whole stream we either fill all gaps
or count all its successes to that point. Thus we can always use at least

$$H_*=n+G_1+G_2+\min(s-n,G_3+G_4).$$

For $g<s-n$ the last term has mass $(g+1)q^2p^g$ and at $g=s-n$
it has mass $(1+gq)p^g$. The code discards everything if $H_*>28$.
It uses the resulting count $h$ and any $h$ available heights.

### Three outgoing directions

At most three neighbouring columns remain undiscovered, since there is a
parent. Add independent dummy trials to reach three directions if needed.
In each real direction take the horizontal bonds at the $h$ retained
heights. A success supplies its actual height at the neighbour. Conditional
on $h$, the three subsets of successful indices are independent Bernoulli
subsets of $1,\ldots,h$. The span of the indices is a lower bound on the
actual span. For size $n\ge2$ and index span $s$ there are

$$(h-s+1){s-2\choose n-2}$$

subsets, each of probability $p^n q^{h-n}$. Cap both coordinates at six.
This proves the distribution in `exits`.

Let $\nu$ be the distribution on positive input types with masses given by
`weights[1:]` divided by $10^8$. The following comparison is the crucial
finite step. With one input sampled from $\nu$, the three output types
jointly dominate three independent samples from

$$(1-r)\delta_{(0,0)}+r\nu,\qquad r=10000001/20000000.$$

Here is how to audit the check. The `heights` table has denominator
$10^8 D^{28+4}$, where $D=10^6$. Each `exits` table has denominator
$D^{28}$. The supply is the mixture of triple products over this common
height count. Demand is the stated independent law. Both are scaled to the
same integer mass by multiplying the denominators. Each law is exchangeable,
so we store unordered triples in sorted index order and multiply by the
number of distinct permutations.

The network allows one coordinate to decrease to any dominated type,
then sorts again. A source supplies each triple and each triple owes its
demand to the sink. The residual network routine pushes integral flow until
all demands are met, failing explicitly if there is no augmenting path.
The forward order graph is acyclic. Decomposing a flow into paths by
repeatedly following positive flow and removing its minimum yields a
coupling, with a matching of the three entries along each path.
Randomly permuting both matched triples together recovers the two ordered
laws. In particular this establishes a joint comparison even for dependent
physical exits.

### Exploration invariant

Use a first-in, first-out queue, processing a discovered column only once.
Condition only on the square exploration so far (locations, queue order
and success bits). The unprocessed columns have independent hidden types
with law $\nu$. Their actual seed sets can have arbitrary dependence and
spacing subject to their types. All bonds still needed for unexplored
vertical lines and for edges between unprocessed or undiscovered columns
are fresh, even conditional on the detailed information already used.

At the next column, use the expansion and subset rules above. Conditional
on its type the reduced output law does not depend on the actual seed
positions. Apply the coupling kernel given the reduced triple, forgetting
surplus heights. The three comparison bits are now independent with
parameter $r$ conditional on square history. Given those bits, the new
positive types have product law $\nu$ and are independent of the other
pending types. This proves the invariant by induction. In particular we
never condition on the actual sizes at pending columns when invoking the
mixture inequality. Rejected outputs can be ignored because no vertical
edge in a destination column was touched. Every horizontal interface used
has one endpoint currently being processed and the other still undiscovered,
so it cannot be used again.

To initialize, require five consecutive vertical edges upwards at the origin
to be open. Keep those six sites and use three directions, omitting one fixed
origin edge of the square grid. To dominate the input mixture, grow
outwards from
both ends of the six. In detail, for each input type its starting count
plus its capped gap term is at most six, and the same two fresh exterior
runs can be used. Sample the hidden root type and the auxiliary gap count
independently. The initialization costs only the positive factor $p^5$.

The square exploration therefore has the cluster law of independent
$r$-bonds with one origin edge removed. Removing one edge preserves positive
probability of percolation from the origin here. Of the four possible first
directions of an infinite simple open ray, each has the same positive
probability by symmetry, and a ray starting in a retained direction avoids
the deleted edge. Infinite clusters contain rays by repeatedly selecting a
child with arbitrarily long continuations in the finitely branching tree of
simple paths. Distinct discovered columns give distinct sites in the cubic
origin cluster.

### The square comparison, included for completeness

Here is a short finite-set sharpness argument for $r>1/2$. For finite
$S\ni0$ put
$$f_t(S)=t\sum_{x\in S,y\notin S,\ x\sim y}\Pr_t(0\leftrightarrow x
\text{ in }S).$$
If $f_t(S)<1$, the probability $u_m$ of reaching sup distance $m$ decays
exponentially. Expose the origin cluster inside $S$. A path to distance
$m$ must make a last departure from this cluster, necessarily to outside
$S$. The departure edge and the rest of the graph with the cluster deleted
are untested. A union bound gives $u_m\le f_t(S)u_{m-R}$ for $m>R$,
where $S$ and its neighbours lie in radius $R$.

At $t=1/2$ such decay is impossible. In the square $[0,m]^2$ either a
left-right open crossing exists or there is a top-bottom dual crossing of
closed bonds. For the latter assertion, mark the vertices reachable from
the left. If none reaches the right, draw dual edges across every bond
separating the two labels. Each inner face has even degree by parity around
it. No edge exits left or right and odd numbers exit the top and bottom,
so some component joins them. Both crossing probabilities are bounded
above by $(m+1)u_m$ by a union bound and translation on the primal or
dual grid. Hence $f_t(S)\ge1$ for every $S$ and $t\ge1/2$ by monotonicity.

In a radius-$m$ box let $B$ be its boundary and $S$ the vertices not
connected to $B$. Conditional on $S$, edges inside $S$ are untouched
(explore from $B$). If $0\in S$, a boundary bond of $S$ is closed and
pivotal whenever its inside endpoint connects to zero in $S$.
Differentiating the finite product probability one coordinate at a time
gives $u'_m(t)$ equal to the sum of pivotal probabilities. Pivotality is
independent of that bond's state, so counting closed pivotal bonds gives
$$u'_m(t)\ge (1-u_m(t))/(t(1-t))$$
for $1/2\le t<1$. Integration to $r$ bounds $u_m(r)$ below by a positive
constant independent of $m$. Taking the decreasing limit proves the
square claim. This argument uses the finite-set method of Duminil-Copin
and Tassion.

## Lower end. A local cost for the first shortest path

Set $p=22611/10^5$, $q=1-p$, $W=12$, $Q=10^7$. A cost of $c$
in integer units means a probability factor $\exp(-c/Q)$. We derive a
lower bound on the negative log probability of avoiding competing routes.
This direction of rounding is important since we need an upper bound on
the number of paths.

At each vertex independently order the six possible steps by independent
continuous uniform labels, smallest first. If the origin cluster is infinite
it contains a vertex at every intrinsic distance $N$ (finite graph balls).
Take the lexicographically first shortest open walk to such a vertex.
It is self-avoiding. For a fixed candidate $v_0,\ldots,v_N$, condition
on its $N$ bonds being open, with probability $p^N$. Call other
lattice vertices exterior. All remaining bonds and labels retain product
law.

Every chord (bond between two nonconsecutive path vertices) is closed.
In addition, any shorter open detour between path vertices is forbidden,
as is an equal-length one that starts with an earlier step. Substitution
would otherwise give a better walk to the same destination. Initially use
only simple detours with exclusively exterior internal vertices. Their bonds
are disjoint from path bonds and chords. Detours can share bonds with each
other. The next steps explain the accounting for those overlaps.

### Short detours and the pair correction

For span $s=j-i$ from 2 to 6 use all such detours of length $k=2$ for
even $s$, $k=3$ for odd $s$. Let the event $A$ be that this detour is
open and, for a tie, earlier. Its probability is $a=p^k$ halved for
$s=k$. The cost credited by `solo[s]` is

$$L(a)=\left\lfloor Q\sum_{j=1}^{11} a^j/j\right\rfloor
\le -Q\log(1-a).$$

We subtract a fee for each unordered pair using common random variables.
For two events of probabilities $a,b$ sharing $h$ bonds, their joint
probability is bounded above by $J=ab/p^h$, with one adjustment. When
both are ties at the same start multiply by $4/3$ for no shared bond,
and by 2 otherwise. Indeed two different alternative labels both beat
the prescribed label with probability $1/3$. For the same alternative
that probability is $1/2$. All other tie comparisons are independent.
The fee is $\lceil QJ/(1-\max(a,b))\rceil$.

To prove sufficiency, order the events arbitrarily. For the current
event $A$, condition first on avoiding preceding events using none of
its variables, an event $D$. Then $\Pr(A\mid D)=a$. All tests are
increasing in common independent coordinates. Use open bits, the label
of the prescribed step, and one minus each alternative label. Thus
$\Pr(A\cap B\mid D)\le\Pr(A\cap B)$ for any preceding neighbour $B$.
The product-measure inequality used here follows by induction. In one
coordinate the covariance of two increasing functions is half the
expectation of the product of their differences on two independent
copies, hence nonnegative. Condition on all but one coordinate and
apply induction to the conditional means. Reverse one sign for a
decreasing function.

Subtracting a union bound for these neighbours and dividing by a
conditional avoidance probability at most one gives a conditional hazard
at least $\max(0,a-\sum_B J)$. The derivative of $-\log(1-x)$ up to
$a$ is bounded by $1/(1-a)$. The chain rule now gives the stated sum of
credits minus fees as a lower bound on the cost of avoiding all short
detours.

### Interactions beyond the window

Define a star at an exterior site $x$ by its six incident bonds. After
the short tests, add all two-bond detours through $x$ between path
neighbours of $x$ separated by at least eight indices. In any order, each
new test has conditional hazard at least

$$B=p^2q^4.$$

Indeed condition first on avoiding earlier events that do not use either
of the two spokes. The spokes remain independent and fresh. By the same
product inequality the other four incident bonds are all closed with
conditional probability at least $q^4$. With both spokes open and these
four closed, every previous event using either spoke is impossible.
A detour would have to traverse $x$, and the identical two-spoke test
has not occurred before. This proves the claim by the same conditioning
argument. Its log cost is at least $B$ before scaling.

Here is why these additional tests pay for all nonlocal fees. A pair of
short tests with index hull longer than 12 has disjoint index intervals.
Only two three-bond paths sharing the middle bond $xy$ can then interact.
Their unrounded fee divided by $Q$ is at most
$F=p^5/(1-p^3)$. Write the endpoint indices $i<j<k<l$, so
$j-i,l-k\in\{3,5\}$ and $l-i\ge13$.

* If the paths traverse the middle bond in opposite orders, charge the
  whole fee to the star pair at indices $i,l$.
* In the same order the star pairs are $i,k$ and $j,l$, both of gap at
  least eight. If either gap exceeds 12, charge one such pair the whole
  fee. Otherwise charge each half.

Fix a billed star pair of gap $d$ at $x$. At most four neighbours $y$
remain possible middle-bond partners. For $d>12$, the two complementary
path sites at $y$ must lie within 5 indices of the respective fixed sites.
These index ranges are disjoint and $y$ has at most five path neighbours
since $x$ is exterior. There are at most $2\cdot3=6$ choices per $y$,
each determining the two paths. The total charge is at most $24F$.
For $d=8,10,12$ only half fees arise. The complementary indices are
obtained by adding either 3 or 5 to each fixed index, or subtracting
either 3 or 5 from each. Thus at most eight possibilities per $y$.
For $d=8$ the outermost offset must be 5 to give hull at least 13,
leaving at most four. These bounds give charges $8F,16F,16F$
respectively. The program checks $B>24F$. The fees here can be used
unrounded in the proof because they are combined with $B$ before rounding.

Discard the surplus for gaps over 12. For gaps 8, 10 and 12 retain
$\lfloor Q(B-8F)\rfloor$ for 8 and $\lfloor Q(B-16F)\rfloor$ otherwise,
only when there is no intervening path neighbour of the star. This is
`contacts`. Consecutiveness will bound the cost of a missing exterior
condition below.

### Computing everything from twelve steps

For a window of length $l\le12$, `scores` attributes terms to their
smallest containing index interval. Sum over all starting positions and
all such lengths. The following details justify replacing tests known to
be exterior by this local calculation.

1. For each span, list the candidates that avoid the path on their own
   interval. Score them positively. Subtract the credit at the first
   collision of an internal site with a path vertex to the right, if the
   enlarged interval has length at most 12. Do the same separately to
   the left. Double subtraction is harmless. The path is bipartite so
   only even offsets need checking for intervening neighbours in
   `contacts`.
2. Subtract the short pair fees for hull length at most 12 using tests
   avoiding the path on the hull. This includes every required local
   pair. Extra subtractions are harmless. In `pairs` the two intervals
   are $[0,s]$ and $[l-t,l]$. Equal intervals use unordered distinct
   pairs. Otherwise the join forms all pairs on the same walk. Shared
   spokes require a common endpoint and the same adjacent interior
   site. A shared middle bond requires equal unordered interior pairs.
   The only possible interaction missed by this interval layout is
   strict nesting with no common endpoint. Sharing a middle bond then
   requires spans 5 and 3, the inner interval $[1,4]$. Parity forces
   reversed traversal. The separate length-five check charges this
   pair whenever the two complementary spokes exist.
3. It remains to pay for spurious positive credits whose collision with
   the path is too far away for step 1. For a two-bond candidate through
   a path vertex $v_r$ outside its interval, assign the credit to the
   chord from the farther endpoint to $v_r$, necessarily of span over
   12. For a three-bond candidate pick one offending internal site $v_r$
   and assign to its bond to the adjacent endpoint of the candidate.
   This is also a chord. If the offending index is beyond the adjacent
   endpoint, the chord span plus the test span exceeds 12, and if beyond
   the other endpoint, the chord span itself exceeds 12.

Here is the precise budget for step 3. Each chord has available credit
$C=L(p)$. Reserve at each end zero for spans through 7, twice
`solo[5]` for span 9, three times `solo[5]` for span 11, and
$\lfloor C/2\rfloor$ thereafter. The code credits $C$ less both reserves
on local chords and ignores longer chords apart from this budget.

At a fixed path index and fixed neighbouring site, consider one side of
the index as the putative direction of the offending path index. Call
the candidate totals towards that side $A$, those away $D$. These totals
are computed without outside guards, for candidates using the specified
site next to the fixed endpoint. Subscript 0 aggregates two-bond spans
2, 4, 6. Subscripts 1 and 2 refer to spans 3 and 5 respectively.

* For chord span 9 only $D_2$ can be assigned, and for 11 at most
  $D_1+D_2$. This follows from the strict hull inequality above.
* For span over 12 the total assigned is at most
  $\max(A_0,\texttt{solo[8]})+A_1+A_2+D_1+D_2$.
  Indeed any assigned two-bond test points towards the offending index.
  At most one extra consecutive star contact on that side is possible.
  If present it excludes every nearer two-bond contact on that side.

Subtract the positive part of the largest of these three bounds minus
their respective reserves, for each site, index and side. This is
`excess`, read on six steps each way. A given site can be a path
vertex at only one index. Thus just one budget case can actually apply
to this incidence. The reserve plus the subtraction covers all assigned
credits. The first and last six indices may lack such a centered window.
Their omitted penalties are bounded by an absolute constant since the
number of directions and local candidates is bounded independently of
$N$.

### Transfer and exact comparison

The code represents a site by $x+32y+1024z$. All local coordinate
differences used for equality have components bounded by $12+3<16$,
so there is no aliasing. Templates are all simple two- or three-step
walks grouped by displacement, using zero as padding since a first
step is nonzero. Signed displacements of templates have magnitude at
most 3072 and their signed indices in a table of length 8192 are distinct.

A state is a self-avoiding 11-step word modulo signed axis permutations.
`make` grows words in lexicographic order. The first unseen axis is
assigned the next even direction code and its reverse the next odd one.
If $n$ signed directions have already appeared as axis pairs, the new
choice has multiplicity $6-n$. Reject every repeated vertex, comparing
only equal parities. A 12-step word is an arc from its prefix to the
canonicalized suffix obtained by recoding from scratch. The lookup checks
the exact base-six word. The outer sum over all walks allows concatenations
that are self-avoiding only locally, which increases a nonnegative sum.

Each arc receives the sum $c$ of the scores for all prefixes at that start,
less the centered excess for the 12-step window. This counts all terms
above except bounded end effects. Thus for some constant $K$ independent
of $N$, the probability of a fixed first shortest path is at most
$$K p^N \prod_{\rm arcs}\exp(-c/Q).$$
End effects only involve boundedly many windows with finitely many possible
scores. The count of possible starting words is fixed too.

Let $T$ have entries obtained by summing multiplicity times
$p\exp(-c/Q)$ over arcs. The code rounds each single-direction coefficient
up in units of $10^{-9}$ before multiplying by its multiplicity. It checks
$|c|\le Q$. With $x=-c/(64Q)$, Taylor's theorem gives
$$e^x\le 1+x+x^2/2+x^3/6+x^4/12$$
since $e^{1/64}<2$ by the geometric series. `exponential` evaluates this
polynomial by outward integer Horner operations and six upward squarings.
`certify` searches for a positive integer vector by rescaled iteration.
It accepts only the strict componentwise inequality $\widehat T v<v$
with the rounded-up matrix. Empty rows have value zero. With
$\lambda=\max_i(\widehat T v)_i/v_i<1$, positivity gives
$T^m\mathbf1\le\lambda^m v/\min_i v_i$. Summing the path bound
therefore tends to zero. This proves $\theta(p)=0$.

All probabilities and fees are calculated by Python integers or fractions.
NumPy is used only for fixed-width integer and Boolean operations.
There are at most $6^{12}$ direction words before symmetry reduction,
indices use 64-bit arithmetic, and the actual state count fits signed
32 bits even by the bound $6^{11}$. Position codes fit signed 32 bits.
For score sums even 12 starts with $6\cdot6^3$ candidates each, all
pairs and a fee of $10Q$ per pair fit signed 64 bits. In Horner evaluation
the scaled coefficients remain below $2\cdot10^9$ in magnitude. The code
checks the same bound before each squaring. The coefficient numerator
before division is below $3\cdot10^9\cdot10^5$. The row sums are checked
below $4\cdot10^9$ before multiplication by entries at most $10^9$.
Thus the integer comparison has no floating point or overflow assumption.

## Reproduction

Use Python 3.12 and NumPy 2.2.6. Run `python -I run.py` in the
evidence directory. The script sets the numerical thread limits to one
before importing NumPy. It reads no data files and uses no network.
The official one-core, 2 GB Docker check took 109 seconds in a local
trial. The sole line of standard output gives the two endpoints as
exact decimal strings. Any failed inequality stops the run before output.
