# Ground-state energy of the spin-1/2 pyrochlore antiferromagnet

[Problem statement](https://lefttosolve.com/physics/p/ground-state-energy-spin-half-pyrochlore-heisenberg-antiferromagnet)

With exchange one and energy per spin, the enclosed interval is

$$
\boxed{-0.531402\ \le e_0\le\ -0.488197}.
$$

Its width is 0.043205. The two proofs are independent. The lower certificate couples a hexagonal crown to a tetrahedral star through ten-spin operators. The upper certificate uses a real tensor on each ring in a periodic covering. A deletion argument controls the contraction on the actual three-dimensional graph, including loops of every size.

Run `python3 -I run.py` with Python 3.12 and NumPy 2.2.6, assertions enabled. Allow several minutes on one CPU. No network, input files, optimizer or random choices are needed. The two compressed arrays in the program are witnesses. All bounds on them are recomputed. The search is outside the proof.

## Geometry and normalization

Use the integer points in four coordinates with sum zero (A) or one (B). Join each A point to its four translates by the coordinate vectors $e_i$, $0\le i<4$. Projection orthogonal to the all-ones vector gives the diamond lattice, since the four projected vectors have equal length and pairwise cosine $-1/3$. A spin sits on each edge. Edges incident at one vertex form a tetrahedron of spins. Each pair in that tetrahedron gives the bond operator
$h_{ij}=P_{ij}/2-I/4$, where $P$ interchanges bits. This follows by checking the singlet and triplet. Its norm is $3/4$.

A primitive cell has two diamond vertices, four spins and twelve bonds. Thus there are three bonds and half a tetrahedron per spin. We use large periodic quotients of the sum-zero translation lattice, taking periods divisible by the covering periods below and growing in every direction. For example take multiples of six tending to infinity along each $e_i-e_0$, $1\le i\le3$. Every fixed neighborhood used here embeds faithfully eventually. Cutting the torus open changes only $O(L^2)$ bonds for $4L^3$ spins, so the ground energies per spin differ by $O(1/L)$. These boxes are van Hove. Equivalently one can tile a van Hove region by fixed large boxes, bound cut bonds by their norms and bound the uncovered fixed-thickness boundary by three bond norms per site up to a constant factor. Taking the region limit, then the box size to infinity, gives the same limit. The variational and spectral inequalities below already hold on sufficiently large tori.

## Lower certificate

Average the finite-volume ground-space density matrix over translations, direction permutations and the exchange of A and B (inversion followed by a unit-coordinate shift). These preserve the Hamiltonian. Write expectation in this state as $\langle\cdot\rangle$. All bonds have equal expectation, as do all tetrahedra. For every operator $O$, $\langle[O,H]\rangle=0$ by cyclicity. This uses no symmetry assumption about a thermodynamic pure state.

### Three consecutive tetrahedra

Let a diamond hexagon follow directions $0,1,2,0,1,2$ with alternating signs. At consecutive vertices $i$ label the incoming edge $3i$, the unused in-plane edge $3i+1$, and the edge of the fourth direction $3i+2$. The outgoing edge is the next incoming one, with indices modulo 18. Locally rename directions so the first incoming direction is 0 and the next two are 1 and 2. The first three tetrahedra have the following labels.

| tetrahedron | spins | corresponding directions |
|---|---|---|
| 0 | 0,1,2,3 | 0,2,3,1 |
| 1 | 3,4,5,6 | 1,0,3,2 |
| 2 | 6,7,8,9 | 2,1,3,0 |

Write $H_i$ for the six bonds of tetrahedron $i$. Let $U=(0\ 2)(4\ 5)(8\ 9)$ and $T=(0\ 9)(1\ 7)(2\ 8)(3\ 6)$. They act on operators by conjugation and commute. They exchange the unused directions 0 and 3, and reverse the path by exchanging directions 1 and 2, respectively. Both extend to lattice symmetries. Put $A_T=(1+T)/2$.

The code constructs arbitrary real symmetric weight-preserving matrices $L,S$ on the ten spins and a real skew matrix on the first seven. Average the latter over simultaneous permutations of the triples $(0,1,2)$ and $(4,6,5)$, and over their interchange, fixing spin 3. Call the result $O$. These twelve operations are realized by direction permutations fixing direction 1 and by inversion about the shared edge midpoint. They act transitively on the six external tetrahedra touching those seven spins. All other tetrahedra outside the bow tie commute with $O$. Consequently
$$
\langle [O,H_0+H_1+6H_2]\rangle=0 .
$$
The commutator is symmetric. Define
$$
 B=A_T(1+U)S/2,\qquad
 A=H_1+(h_{36}-h_{45})/2+B+
 A_T(1-U)L/2+A_T[O,H_0+H_1+6H_2].
$$
Here $h_{36}$ denotes the pair of spins 3 and 6. The last two terms have zero mean. The factor of six in the commutator counts full external tetrahedra.

The crown operator $C$ averages $A$ over the six consecutive paths around the hexagon. The star operator $D$ averages $-B$ over the six unordered pairs of arms of a full four-arm star. The star has four central edges $a$ and twelve outer edges $(a,b)$, $b\ne a$, indexed by `starperm`. For an arm pair $a,b$ with remaining directions $c,d$, the local ten-spin order is
$$
 ((a,c),(a,b),(a,d),a,c,d,b,(b,a),(b,d),(b,c)).
$$
This is exactly the table with directions $(0,1,2,3)$ sent to $(c,a,b,d)$. The $T,U$ symmetries of $B$ make the ordering immaterial. Each such path has the same mean as the original. Thus
$$
 \langle C\rangle+\langle D\rangle=\langle H_1\rangle=2E_0/|\Lambda|.
$$
The transfer tests compatibility with a simultaneous extension to all four arms. Agreement of separate path marginals alone need not supply such an extension.

### Constructing and checking the matrices

`DATA` holds three lists of upper triangles in order $L,S,O_{\rm seed}$, grouped by increasing total spin. Their signed little-endian int32 entries are divided by $10^8$. The coupled-spin recursion `coup` and floating products only propose entries in the bit basis. The actual matrices are the integer triangles obtained by rounding at scale $2^{32}$, completing by symmetry or skew symmetry and reflecting weight sectors by bit complementation. At the middle weight the code averages with the reflected array using integer floor. Nothing relies on the accuracy of the proposed basis. The exact matrices are used in the formulas above. In `witness` the common denominator is $M=96\cdot2^{32}$. For example the sum over the twelve images of the skew seed represents $12\cdot2^{32}O$. Commuting with swaps instead of half-swaps introduces another factor two. Adding its reflected copy and multiplying by two gives the required scale $M$ for the averaged commutator.

First work in the middle weight (number of set bits $n/2$). The shifts used for $D,C$ are respectively $\lfloor0.33715 M\rfloor/M$ and $\lfloor0.72561 M\rfloor/M$. `prove` builds compressions of the shifted matrices multiplied by $6M$, using all six embeddings, in sorted bit order. In a row only the ten embedded bits can change and their weight is conserved. The local weights 0 and 10 are impossible here.

The following describes the integer projectors in `sectors`. Bit complementation is an involution on middle weight. The star also commutes with the two commuting direction translations by XOR 1 and 2, by the arm-pair construction. For these three involutions take all eight products of sign projectors. The crown commutes with rotation $R$ by one cell, reflection $F$ about vertex zero, and complementation. Reflection maps incoming edge $i$ to incoming edge $1-i$ and preserves the two outer labels at the reflected vertex. Invariance follows from the path reversal $T$. Take sign projectors for $R^3,F$ and complementation. Also project onto the fixed space of $R^2$ by $(1+R^2+R^4)/3$ or onto its orthogonal complement. These projectors commute. On that complement $R^2-R^4$ interchanges reflection signs, commutes with the Hamiltonian being checked, and has square $-3I$. Only positive reflection sign is needed there. Expanding the projectors gives precisely the weights in the code, including the factors $(2,-1,-1)$ by rotation class modulo three.

In each case $Q$ is the projector multiplied by the group size $g$ (8 or 24). For each bit orbit select a column with positive diagonal if present, then in the complementary rotation sector a second column if the two-column Gram determinant is positive. Since $Q^2=gQ$, the determinant test uses entries of $Q$ itself. Different orbits are disjoint. The trace check verifies that the independent columns span the image. The sparse arrays store these columns, with separate slots for the two choices per orbit. For a commuting symmetric matrix $K$, the Gram matrix of its form in these columns is $g(KQ)_{I,I}$ for the selected indices $I$. This explains the single projection in `prove`.

`positive` rescales rows and columns together by powers of two. It asks Cholesky for a candidate after reducing the diagonal slightly, restores the exact diagonal and rounds the proposed factor to integers $L_0$. For the restored matrix $K_0$ it verifies that $K_0-L_0L_0^t$ has strictly positive diagonal larger than the sum of absolute off-diagonal entries in each row. This proves positivity by the quadratic form inequality $2|xy|\le x^2+y^2$.

To lift the two middle-weight bounds, let $J_+$ set a bit summed over all sites, annihilating already set bits. The verifier bounds every entry of the local commutator with this operator by $10^{-8}$, using integer raising matrices. The largest local weight dimension is 252. The resulting norm bound $\epsilon=252\cdot10^{-8}$ also holds for each full averaged operator, since off-support raising terms commute and the rectangular weight blocks have mutually orthogonal domains and ranges. In weight $k<n/2$,
$J_+^*J_+-J_+J_+^*=(n-2k)I$,
so $\|J_+v\|\ge1$ on unit vectors there. Raising a lowest eigenvector gives a Rayleigh quotient in the next weight at most its eigenvalue plus $\epsilon$, by commuting once. Complementation covers the other half. Therefore
$$
 e_0\ge -\big(0.33715+0.72561+17\epsilon\big)/2=-0.53140142.
$$
This lift allows rounding even when it slightly breaks spin symmetry.

## Upper certificate

### Covering and state

Tag a diamond vertex $x$ by
$(x_3\bmod2,(x_1+3x_2+x_3)\bmod6)$,
encoded as six times the first entry plus the second. The map on translations is onto, using $e_1-e_0$ and $e_3-e_1$. In each period use the eight pairs in `graph.labels`. A pair $(k,l)$ starts a ring at each A point tagged $l$ and follows the $k$-th lexicographic triple of directions (zero based) twice, again with alternating signs. The 48 distinct A-tag/direction pairs checked in the code prove exact coverage. Every diamond vertex has two ring incidences. In each ring number the incoming spin at step $j$ by $j$, so the two spins there are $j,j+1$ modulo six.

Make a graph with rings as vertices and tetrahedra as edges. For an incidence at offset $p$ paired with another at offset $q$, the second start differs from the first by $p-q$. The code keeps that displacement when testing neighbors. Each of the eight root types represents the same frequency. The graph is simple, six-regular, triangle-free and any two distinct vertices have at most two common neighbors, checked by the radius-two enumeration. These properties pass to induced subgraphs. All geometric tests and the bounded extra steps near a marked edge apply unchanged on sufficiently large tori.

At each graph vertex put the same tensor $Y/\sqrt N$, with $N=\sum Y^2$. Its physical index is a six-bit spin word. Each of the six virtual legs has labels 0 through 4. Only tuples with at most two nonzero entries are used. `RING` specifies $Y$ as 265 rows of 64 signed integers in the order generated by `atom`, with the same compression as `DATA`. Simultaneous rotation of physical spins and legs multiplies the tensor by $-1$, as does reflection of physical indices $i\mapsto1-i$ and leg indices $i\mapsto-i$. These signs, checked explicitly, cancel in double tensors.

Let $v=(m^2-3a^2-b^2,2ma,2ma,2ma,2mb)/(m^2+3a^2+b^2)$ using `PARAMS`. This positive unit vector gives weights $d_i=1/v_i=t_i/q$ in the code. Let $J$ interchange 1 and 3, negate coordinate 2 and fix 0 and 4. Contract each virtual edge by $J\operatorname{diag}(d)$, summing all virtual labels. This defines a real vector on all spins. Its nonzero norm will follow from the deletion proof.

For two neighboring rings, take the physical observable
$$
 B_{xy}= \mathbf T_x\cdot\mathbf T_y+(h_x+h_y)/6-2rI,
 \qquad r=-0.488522,
$$
where $h_x$ is the six-bond ring Hamiltonian and $\mathbf T_x$ is the sum of the two spins at the incidence. The dot product contains exactly the four cross bonds of the tetrahedron. Each ring has six incidences. Summing $B$ over graph edges gives $H-2r|E|I$ and $|E|$ is half the number of spins. Thus the energy per spin of this state is $r$ plus half the mean normalized expectation of $B$.

### Local contractions

In a double tensor, one copy is the bra and one the ket. Contract their physical indices with the required observable or the identity. For a doubled leg use $u_{ij}=\delta_{ij}$, $D=\operatorname{diag}(d\otimes d)$ and $P=J\otimes J$. The doubled edge has the exact split
$$
 PD=uu^t+P R,\quad R=D-uu^t\succeq0 .
$$
Indeed $u^t D^{-1}u=1$, $Pu=u$, and $P$ is orthogonal and commutes with $D$. An inactive edge inserts $u$ at both ends. An active one applies $R^{1/2}$ at both ends and joins them by $P$. No matrix square root is needed computationally. A vertex with all legs inactive evaluates to one for the identity.

Write $T_I$ for the identity double tensor with active legs $I$ left open after those square-root factors. We need bounds $f(I)$ on its Euclidean (Frobenius) norm and $w(S)$ on the operator norm from the leg at 0 to a disjoint set $S$ of other active legs. Rotations give all input positions. For a marked graph edge leave the edge itself fully contracted, using $B_{xy}$ on the physical indices. Let $c(S,T)$ bound the Frobenius norm of the resulting tensor with other active legs $S,T$, measured cyclically from that edge at each end.

Here are the details of `gram` and `tensors` for reproducing these bounds. Leave leg zero unweighted. The five physical matrices, in order, are $T^z,T^+,T^-,I,4h_x$. For each, trace out virtual legs outside $\{0\}\cup S$ by $u$. Stack the physical-matrix choice and both indices of leg zero into a 125-valued row index. The columns are the doubled indices in $S$. The resulting matrix $X$ uses $Y$ twice. Form
$$
 X D^{\otimes |S|} X^t/N^2.
$$
The program groups columns by numbers of nonzero labels on the two sides. This only skips zeros. It stores the Gram matrix scaled by $N^2 q^{10}$. Since $D=R+uu^t$, subtracting the already computed Gram matrices of all proper subsets gives the one using $R$ throughout $S$. Denote this unscaled result by $G_S$. Reflection fixing leg zero permits reuse of $G_S$ for the reflected subset.

For the identity rows and columns $G_S^I$, the squared norm of $T_{\{0\}\cup S}$ is $\operatorname{tr}(R G_S^I)$. Its squared one-leg operator norm is the spectral radius of $R G_S^I$, by the nonzero spectrum of products in reversed order. For large subsets the Frobenius bound suffices. Otherwise `opnorm` uses a certified 64th power. If the integer numerator is $M$, start with its normalization by $a=\|M\|_\infty$ (maximum absolute row sum), with a separate zero case. Approximate powers at scale $p=10^{146}$, flooring entrywise. Initial row-sum error at this scale is at most the dimension $n$. If the current integer matrix is $B$ with scaled error $e$, the new error after squaring and dividing by $p$ is bounded by
$$
 n+\left\lceil e(2\|B\|_\infty+e)/p\right\rceil .
$$
This follows by expanding the product and using submultiplicativity. Taking six upward square roots of the final norm bound and restoring the scale bounds the spectral radius. All square roots used for bounds round up by integer square root plus one.

For the marked edge let $K$ couple the five physical choices in the expansion of $B_{xy}$. Its nonzero coefficients are 1 for $zz$, $1/2$ for each of $+-$ and $-+$, $1/24$ for each pairing of $4h$ with $I$, and $-2r$ for $II$. With $C=K\otimes PD$, the squared marked norm is
$\operatorname{tr}(C^t G_S C G_T)$.
This explains the sparse products and the factor $24\cdot10^6 q^2$ used for the integer representative of $C$. Symmetry of $C$ permits exchanging $S,T$.

### Closing the open legs, with no truncation

For any induced subgraph $G$ use inactive terminations on its missing edges. Write $Z(G)$ for the resulting identity contraction, $Z(\varnothing)=1$. A boundary configuration $b$ designates some missing half-edges on vertices of $G$ as active and open, with the square-root factors included. Call the resulting tensor $X(G,b)$. Thus $X(G,\varnothing)=Z(G)$. We will prove positivity and
$$
 Z(G-x)/Z(G)\le \rho=1.005
$$
simultaneously with bounds on $F(G,b)=\|X(G,b)\|_F/Z(G)$. This does not assume nonnegative expansion coefficients.

Choose a vertex $x$ carrying $k>0$ open legs $I$. Expand its remaining edges. For the subset $S$ made active, remove $x$, discard its open legs and give each selected neighbor one new open leg. Denote that configuration by $b_S$. Set $a(I,S)$ to the norm bound for the matrix of $T_{I\cup S}$ from $S$ to $I$. We use the one-leg bound if either side has size one, otherwise the Frobenius bound. Orthogonal edge factors cost one. Applying the matrix on a subset of tensor factors costs at most its operator norm even with untouched indices. The triangle inequality then gives
$$
 F(G,b)\le \rho\sum_S a(I,S) F(G-x,b_S).
$$
Unavailable edges can simply be omitted or assigned extra nonnegative terms in an upper bound.

For clarity about the induction, suppose the results hold for all smaller graphs. First expand the undecorated contraction at $x$. The empty choice contributes $Z(G-x)$. All other terms divided by $Z(G-x)$ have total absolute value at most
$$
 \delta=\sum_{S\ne\varnothing} f(S)\,B_S,
$$
where $B_S$ is the already valid smaller-graph bound for one open leg on each selected neighbor. These vertices are distinct and pairwise nonadjacent. The code checks $\rho\delta\le\rho-1$, so $Z(G)>0$ and the required deletion ratio follows. Now the displayed recurrence proves the open bounds at this size. The following finite procedure specifies the same bounds at every size.

1. A starting bound for $m$ open legs is $0.56^m$. The program checks $\rho\sum_S a(I,S)0.56^{|S|}\le0.56^{|I|}$ for each nonempty $I$ up to dihedral symmetry, allowing every complementary leg. The empty configuration has bound one.
2. `boundary` tracks $s$ vertices with exactly one open leg (singles), $d$ total legs on vertices with at least two, and an upper bound $e$ on adjacencies among singles. The function $c(s)=\min(\lfloor5s/2\rfloor,\lfloor s^2/4\rfloor)$ bounds these adjacencies. The first bound uses one missing leg per single. For the second, endpoints of an edge in a triangle-free graph have disjoint neighborhoods, so summing their degrees over edges and applying Cauchy-Schwarz gives $4|E|^2/s\le s|E|$. The zero cases are immediate.
3. For single removal choose a single of minimum degree among singles. Then $u$, the number of adjacent singles, is at most $\lfloor2e/s\rfloor$. Alternatively remove a vertex with $k\ge2$ open legs, maximizing the estimate over all possible such $k$. Write $t=s-1$ for single removal and $t=s$ otherwise. Let $D$ be the number of multiple legs left before adding new ones, either $d$ or $d-k$. There are at most $\lfloor D/2\rfloor$ neighboring multiple vertices. The code enumerates all possible assignments of the remaining positions to single, multiple or other neighbors, counting unavailable positions as other. For fixed counts and input positions the whole sum over output subsets uses the same assignment. Componentwise dominated coefficient rows can be discarded because all continuation bounds are nonnegative.
4. If the output hits $j$ singles, $h$ multiple vertices and $l$ fresh vertices, the next counts are $s'=t-j+l$ and $d'=D+2j+h$. There are at most $\min(c(t-j),e-u)$ surviving old adjacencies for single removal, with $e$ replacing $e-u$ otherwise. The $l$ new singles are mutually nonadjacent. They cannot touch any of the $u$ neighbors of the removed vertex by triangle-freeness. Each of the other $t-u$ old singles has at most two common neighbors with the removed vertex. Add at most $\min(2,l)(t-u)$ and cap by $c(s')$.
5. Maximize the full recurrence over the possibilities for each removal strategy, then take the minimum of available strategies and the previous bound. The code makes 22 passes with $s+d\le14$, using the starting bound outside the table. Each pass is valid by itself, since on a smaller graph all previous bounds are available. Missing strategies have placeholder bound one, which is already valid. There is no fixed-point convergence assumption.
6. `estimate` tightens the case of two nonadjacent singles with at most $m=0,1,2$ common available neighbors. On removing one, enclose the common directions by an arbitrary size-$m$ set among the five remaining directions, maximizing over its placement. New adjacencies are bounded by the number of selected directions in this set. A sole output outside it again gives two nonadjacent singles. For one single, two outputs share the deleted vertex, hence have at most one remaining common neighbor. The ten passes for each refinement use only previously justified bounds. The single result and the table at zero adjacencies supply the $B_S$ in the deletion test.

Finally remove both ends of the marked edge. Their other neighbors are distinct by simplicity and triangle-freeness. For each $S,T$ the remaining open tensor is bounded as above, with actual adjacencies and available common neighbors. For at most three open legs the code also tries one further removal at each target, omitting the two deleted vertices and accounting for hits on other targets. The two deletions cost at most $\rho^2$. Cauchy-Schwarz with the marked tensor gives the bound
$$
 e_0\le r+\frac{\rho^2}{2\cdot48}
 \sum_{(x,y)}\sum_{S,T} c(S,T)\,F_{xy}(S,T),
$$
where $F_{xy}$ denotes the computed upper bound after deletion and the outer sum uses each of the eight roots with its six directed choices. The variational principle applies because the full contraction $Z$ is the squared norm and was proved positive. In particular, larger connected configurations and cycles are covered by inequalities, even when they are never individually enumerated.

### Arithmetic and replay

All integer arrays of indices are small. The local lower-bound seeds after rounding have magnitude at most $2\cdot2^{32}$. The twelve-term average numerator, swap differences with total weight 48 and remaining factors in `witness` fit signed 64-bit integers. Each resulting entry is checked below $4M$ in magnitude. Each raising product sums at most ten of them. In the compressed matrix each embedding contributes a weighted sum of at most the group weight one-norm (at most 32) times the entry bound, including when several columns of the permutation sum coincide. Six embeddings plus the shift therefore stay below $6\cdot32\cdot5M<2^{53}$ in absolute sum.

The proof uses binary64 as exact integer storage for some matrix products, under ordinary IEEE binary64 arithmetic as in the specified NumPy environment. All such operations have exactly representable integer partial sums. In the lower check this includes the weighted bin counts. Congruence uses powers of two and checks the scaled magnitudes. The proposed factor has integral entries below $2^{26}$ in magnitude with checked squared row norms below $2^{52}$. The nonnegative squared sums cannot cross that threshold unnoticed. By Cauchy-Schwarz every dot product has absolute sum below $2^{52}$, so the products and subtractions for the residual are exact. Its entries are checked below $2^{39}$, with at most 4096 per row. Neither the Cholesky algorithm nor the floating proposal for the spin blocks needs an accuracy guarantee.

For the upper check, the 265 by 64 array entries are bounded by $2^{22}$, and $N\le2^{45}$ is checked. The largest physical matrix absolute row and column sums are at most 18 by the swap formula. Thus the raw products in `gram` have integer absolute sums at most $18N<2^{53}$ by Cauchy-Schwarz, including the inactive indices. The subsequent weighted Gram matrices and powers use arbitrary precision integers. The local bounds $f,w$ round up at scale $10^7$, marked costs at $10^8$, and boundary estimates at $10^{10}$. The table checks coefficient row sums at most $2\cdot10^7$, so its signed 64-bit dot products are at most $2\cdot10^{17}$. Division rounds upward before multiplying by 1005. Other ratio and endpoint operations use Python integers and exact fractions. The final assertions compare both computed results to the outward decimal endpoints before emitting the claim.
