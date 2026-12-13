# Square lattice Heisenberg antiferromagnet

[Problem](https://lefttosolve.com/physics/p/square-lattice-heisenberg-ground-state-energy)

The certified interval is [−0.6757537, −0.6668186] per site in units of J. The lower bound uses positive Gram forms of Pauli polynomials with local stationarity constraints. The upper bound uses eight-row matrix product strips joined by a three-layer circuit. Integer residual tests and explicit norm estimates control the arithmetic throughout.

Run `python3 -I run.py` with Python 3.12 and NumPy 2.2.6. A local Docker check took 41 seconds. Allow about a minute on one CPU in the offline sandbox. Diagnostics go to stderr. The sole stdout line contains rational endpoints rounded outwards to multiples of 1/10000000. The three data objects at the end of the program specify trial coefficients. All proof checks run from scratch.

For the square torus with spin 1/2, write
$h=(X X+Y Y+Z Z)/4$ on each of the two positive-direction edges per site. Its spectrum is $\{-3/4,1/4\}$. We bound the limit of the minimum energy divided by the site count. No extrapolation is used. The usual boundary comparison also establishes existence of the limit. For fixed open squares of side n, remove all bonds between tiles and all bonds meeting the leftover rows or columns. This changes the energy per site by at most $(3/4)(2/n+O(n/L))$ by the operator norm bound. The decoupled energy density tends to that of one open tile as L grows. Sending n to infinity makes the limsup and liminf coincide.

## Lower bound

Use the normalized projector on the ground space for each L at least 64. It is invariant under translations, square symmetries, simultaneous spin rotations and time reversal. Put $c=\langle Z_0 Z_{(1,0)}\rangle$. The energy per site is $3c/2$.

### Real Pauli moments

A matching consists of up to three disjoint unordered pairs of sites. Its moment is the expectation of a Pauli string with a different Cartesian axis assigned to each pair and the same axis at both ends. The moment has modulus at most one. The empty matching gives one. Rotation invariance makes the assignment immaterial since a permutation of axes can be made proper by changing a sign, which occurs twice.

For distinct sites, a string of even degree with any odd axis count vanishes by a half turn about a coordinate axis. Odd degrees vanish by time reversal. For even counts the expectation equals the sum of the matching moments over all pairings within each color. To see this, suppose a color occurs 2k times with k at least two. An unused color exists since the total degree is at most six. Rotate toward this unused color and compare the quadratic terms in the angle. The sum over choices of two positions changed to the new color equals k times the original expectation. Induct on repeated colors. Each matching occurs k times on the changed side, once for each pair of the repeated color. This proves the formula including the multiplicities.

`product_table` and `expand` first multiply on coincident sites. Axis codes 1, 2, 3 correspond to X, Y, Z. Exclusive-or gives the output code, with zero for identity. Cyclic and anticyclic products of unequal axes contribute i and −i respectively. The real part discards imaginary phases because the remaining string is Hermitian.

`matching_key` identifies translated and square-symmetry-related matchings. For each of eight images sort the ends, then the pairs, subtract the least site from all sites and take the smallest packed image. On the 22 by 22 patch the code 44x+y uniquely encodes displacement differences since the y differences lie in [−21,21]. After subtraction each digit fits ten bits. The first digit is zero and the second is positive for a nonempty matching, so lengths cannot collide. Six digits fit in 60 bits. All identifications are symmetries on every torus under consideration.

### Positive forms

The operator lists in `basis` use distinct sites within each monomial. Letters in a word refer to successive listed sites. Let $D_{ij}=X_iX_j+Y_iY_j+Z_iZ_j$.

| Code | Polynomial |
| --- | --- |
| 0 | iZ |
| 1 | identity |
| 2 | XY − YX |
| 3 | D on the two sites |
| 4 | XY + YX |
| 5 | i times the alternating sum of the six permutations of XYZ |
| 6 | $i Z_a D_{bc}$ |

Codes (0,2,6) form one list and (1,3,5) another. Code 4 has zero ranks here. The one-site cutoff is $(2x-21)^2+(2y-21)^2\le490$. Pairs have squared length at most 20 and triples have maximum squared length 9. The smaller cutoffs near the edge are given explicitly in `basis`. This selection only affects the strength of the bound.

Use the real positive semidefinite inner product
$(U,V)=\operatorname{Re}\langle U^\dagger V\rangle$.
For a group G of square symmetries and real sign character χ, the average
$P=|G|^{-1}\sum_h\chi(h)h$ is a self-adjoint projection for this form. The low two bits of h flip the coordinates independently and bit 2 exchanges them afterwards. Labels 0, 4, 3, 7 select signs given by parity of the masked bits. They are characters because the two flip bits have equal weights. Label 1 uses only the four independent flips. Reordering operator sites gives an additional sign for codes 2 and 5. Code 6 keeps its distinguished first site.

For the representatives $O_r$ selected by `sectors`, each block contributes

$$
 \sum_{rt} M_{rt}\sum_{h\in G}\chi(h)(O_r,hO_t)
 = |G|\sum_{rt} M_{rt}(PO_r,PO_t)\ge0,
 \qquad M=Z^\mathsf{T} Z/2^{66}.
$$

Here Z denotes an integer factor matrix. Positivity follows by taking one squared norm per row. Neither a complete basis nor a numerical eigenvalue test is needed. The ten nonzero ranks are 38, 35, 38, 35, 73, 19, 19, 20, 18 and 38. The SOS payload contains a JSON header and signed 24-bit entries in three byte planes. The row scales and shift in `lower` define Z exactly.

We also add 320 weighted identities. For distinct a,b,c let $A=iX_aY_bZ_c$. Then

$$
 0=\tfrac12\langle[4H_L,A]\rangle
   =\operatorname{Re}\langle 4H_L A\rangle .
$$

The first equality uses stationarity of the ground projector, the second uses skew adjointness. Disjoint bonds contribute zero. `stationarity` places each triple with a one-site margin and includes each touching edge once. The multipliers are signed integers in the same coefficient units as the rounded forms.

### Integer ledger

Multiply the forms by $R=2^{44}$. Rounding each Gram entry after division by $2^{22}$ costs at most one unit. Each operator has norm at most six, so an n by n block costs at most $36n^2|G|$ in expectation. This allowance applies before expansion into moments.

The scaled 24-bit products fit signed 64 bits. Each column squared norm is checked below $2^{62}$ in Python integers. Cauchy-Schwarz bounds even the sum of absolute products in any Gram entry by that limit. Rounded entries are checked within $2^{43}$. Each group action permutes indices, so at most 40 such entries accumulate at a position. The checked coefficient and table multiplier bounds are $2^{48}$ and 1023. For the indexed sums, the sum of absolute weights shifted right by 20 plus the number of terms is checked below $2^{42}$. The shift sum itself is safe with at most $10^7$ terms bounded by $2^{38}$. All final totals and stationarity weights use Python integers.

The coefficients of 1 and c are A = 11887232996110 and B = 26388279897915. The sum S of absolute values of all other orbit coefficients is 538547037. The Gram rounding allowance T is 213563376. Since the original sum is nonnegative and all remaining moments have modulus at most one,

$$
 A+Bc+S+T\ge0,\qquad
 \epsilon_0\ge-\frac{3(A+S+T)}{2B}.
$$

This accounts for incomplete cancellation without assuming the remaining coefficients vanish.

## Upper bound

### A state on arbitrarily large tori

Take L divisible by W = 8 and K = 4280000. The limit permits this subsequence. Equivalently, fill complete rectangles on any large torus, omit gates at the outer boundaries and charge all leftover and boundary bonds their full spectral range. This costs only $O((K+W)/L)$ for fixed K and W. On the even subsequence rotate one sublattice by π about y. The transformed bond is

$$
 h'=-Z Z/4-(|00\rangle\langle11|+|11\rangle\langle00|)/2 .
$$

This follows by reversing X and Z on one site. The matrix in `heis` is $8Qh'$ where $Q=2^{60}$.

Prepare independent K by W rectangles. Order sites by xW+y. Starting at the right end, process columns in decreasing x and rows in decreasing y. A real isometry maps a D = 198 dimensional register to one emitted spin and a new register. Discard the final register. The initial mixed state and the exact isometries are defined below. The same column repeats. The spin-s slice of a tensor at y can be nonzero when the output register label plus $(-1)^y s$ equals the input label, negating the latter at y = W−1. The nine charge sectors allow the contractions to skip zeros.

At a seam let B denote row W−1, T row W of the neighboring strip, b row W−2 and t row W+1. Apply three layers in order.

1. Apply g on (B,T) in two consecutive columns starting at every even column, left column first.
2. Apply f in the same order starting at odd columns.
3. Apply a gate on (b,B,T,t) at each column. The first matrix in VERT is for odd columns, the second for even columns.

Omit gates spanning a K-column cut. The seam supports in different row bands are disjoint. Horizontal gates use alternating charges with signs (+,−,−,+) in bit order. Vertical gates use (+,−,+,−). Only orthogonality is needed for the variational argument.

### What is contracted

Use a two-column cell with even anchor 0 and count outgoing bonds of columns 1 and 2. The relevant cone lies in columns 0 through 5. `geometry` checks the edge partition modulo (2,W). For each column the bulk has four horizontal bonds on rows 2 through 5 and three vertical bonds joining those rows. The seam has four horizontal bonds on b,B,T,t and five vertical bonds including the two to their outer neighbors. Thus two columns contain 14 bulk and 18 seam bonds, exactly 32 in total.

`marginals` uses one axis of size four per retained spin, indexed by 2s+t for the two physical matrix indices. Starting on the right with the register density, a retained entry propagates as $X\mapsto A_s X A_t^\mathsf{T}$. A discarded spin sums the two diagonal choices. The left environment starts with identity and uses the transposed maps under the Frobenius pairing. `half` stops at a common cut. `inner` takes the pairing within each sector pair, then `rho` reorders the axes. `cuts` supplies the right environment after the preceding rows of the rightmost column. In the reference calculation this column starts in the initial density regardless of its location in the rectangle.

`halves` conjugates matrix units and traces out one output column of a horizontal gate. `channel` retains both. `group` interleaves the two strips. For the bond between columns 1 and 2, `project` keeps the facing columns of g on (0,1) and (2,3), then applies f. For the bond between 2 and 3, `link` keeps the facing columns of the outer g gates on (0,1) and (4,5), applies the full g on (2,3), then keeps the facing outputs of f on (1,2) and (3,4). Its transpose puts column 3 before 2 so both results have odd column first. The inner rows b,t are spectator indices in these operations. For external vertical bonds `extra` retains an additional outer spin and traces out unused spectators.

The last layer is evaluated by conjugating the observables. `site` embeds a matrix unit on the specified output spin. The vertical terms have one conjugation and denominator $8Q^4$. The horizontal terms have two and denominator $8Q^6$. The reference estimate per site is (one column of bulk energy + half the two-column seam energy) divided by W.

### Certification of the reference calculation

Fixed-point arrays store integers in units of 1/Q. The arithmetic in the proof uses integer values. The only role of floating QR, iteration and eigendecomposition is to propose matrices, which can vary by platform. No accuracy of those algorithms is assumed.

* `mul` splits each input into three base-$2^{20}$ limbs with a signed high limb. Binary64 matrix products here perform exact integer arithmetic. For an inner dimension at most 640 the absolute sum in a convolution coefficient is at most $3\cdot640(17/16)^2 2^{40}<2^{52}$, including all partial sums. The leading coefficient is checked within $2^{41}$ before shifting left 20. All five recombined terms fit in signed 64 bits, even in absolute sum. Flooring three low terms loses at most 3/Q per output entry.
* `inner` uses four 15-bit limbs. Even $102400(17/16)^2 2^{30}$ is below $2^{53}$. Recombination uses Python integers, with one floor per sector pair. The physical contractions outside `mul` use object integers for large products. Partial or full gate maps before casting back to fixed point have entries at most $(1+\varepsilon)^2$ in magnitude by Cauchy-Schwarz on columns. The input products and traced marginal entries are bounded by the density and error estimates below. The two-term accumulations in the transfer maps fit in signed 64 bits by the preceding recombination bound. Sparse sums explicitly check multiplicity.
* For every candidate matrix V from `isometry`, the maximum row sum of the absolute Gram residual, including 3/Q per entry, is at most 12000/Q. This bounds the spectral norm by symmetry. Write $\varepsilon=6100/Q$. Since $2\varepsilon-\varepsilon^2\ge12000/Q$, every singular value lies between $1-\varepsilon$ and $1+\varepsilon$. Use the exact polar isometry in the trial state. Its operator distance from V is at most ε. Orthogonal direct sums preserve this bound and the charge zeros.

Use trace norm on right environments and operator norm on left ones. Each exact transfer has norm at most one. For a traced spin this follows from isometric compression of identity tensored with an observable, and duality. For a retained entry the two slices have operator norms at most one. These arguments apply to nonsymmetric matrices too.

Let $r=3D(\lfloor\sqrt D\rfloor+1)/Q$. This bounds a D by D product truncation in trace norm by Frobenius norm times $\sqrt D$. The exact initial density is the normalized charge-block pinching of $bb^\mathsf{T}$, with b the quantized square root proposed in `boundary`. It is positive. The computed start differs from its unnormalized counterpart by at most r. Its trace is within 15000/Q of one, so normalization and rounding together cost at most $I=2r+15000/Q$.

For an input norm at most $M=1.00001$, one transfer costs at most

$$
 s=M\varepsilon(2+\varepsilon)+4(1+\varepsilon)r.
$$

The first term replaces the two isometry factors. For a traced spin this uses the full isometry before taking the partial trace. The second covers two products for each of two spin choices. At fixed spin the charge routing is one-to-one between allowed input and output blocks, so the entrywise truncations assemble into a single matrix error per product. Exact transfer contractivity lets these costs add. At most 7W steps cover the two halves and the initial partial column. The check $1+I+7Ws<M$ closes the induction. Pairing the halves costs at most $M(I+7Ws)$ by trace duality. Thus every reference marginal entry has error at most

$$
 \eta=M(I+7Ws)+9^2/Q .
$$


After one computed column the difference from the start has trace norm at most 55000/Q by the checked Frobenius estimate. Its entries in integer units are checked within $10^6$ before squaring and summing. Hence the exact normalized initial state changes by trace norm at most
$\delta=55000/Q+2I+Ws$
per column in the telescoping bound. This does not require mixing, uniqueness or a spectral gap.

### Circuit error and the rectangle ends

For the seam use Frobenius norm on the joint density. The input error is bounded by
$e=(1+300\eta)^2-1$.
Each strip marginal has dimension at most 256, hence Frobenius error at most $256\eta$. The early one-spin trace in `extra` gives dimension 32 with entry error at most $2\eta$. Exact densities have Frobenius norm at most one.

A full two-column channel has induced Frobenius norm one. Keeping one output column costs at most two because tracing dimension four has norm two. The error of either implemented map is at most
$d=2\varepsilon(2+\varepsilon)+256/Q$,
allowing for gate replacement and flooring a matrix of at most 256 by 256 entries. For each successive norm $m=2,2,1,2,2$ update

$$
 e\leftarrow(m+d)e+d+3\cdot50000/Q .
$$

The exact intermediate after each channel is still a density. Shorter cones can pad with identities.

For clarity, the last allowance counts all spectators. In `link` the first partial gate is contracted in two products. The first output has shape 16 by 256 by 16 for each of 256 spectator assignments. Its square root of entry count is 4096. The remaining strip slice has operator norm below two by the input estimate. The next output has shape 16 by 256 by 256 for each assignment, giving 16384. Thus $2\cdot4096+16384<50000$. Each later product has square root of entry count at most 16384. In `project` the initial outer product has square root of entry count at most 4096 and one floor per entry, followed by a partial gate of norm below three including its error. These also fit the first allowance.

The final vertical gates are contracted without further flooring. At most two gates enter, each on both sides of the density. The observable, including identities and any final traces, acts on at most eight spins and has Frobenius norm at most $(3/4)\sqrt{256}=12$. The common per-bond error bound

$$
 E=12\big((1+\varepsilon)^4(1+e)-1\big)
$$

also dominates the direct bulk pairing error $4\eta\|h'\|_F$.

For an even anchor j with its full cone inside the rectangle, the register at the rightmost used column differs from the reference by at most $(K-1-j)\delta$ in trace norm. For two strips the product difference is at most twice this by telescoping. Subsequent channels contract trace norm. We may center the observable to $h'+I_4/4$ of norm 1/2 because the exact states both have trace one. The resulting per-bond drift cost is at most $(K-1-j)\delta$. The average of this coefficient over j = 0, 2, ..., K−2 is K/2.

At most two anchors have cones crossing a cut. For these replace each exact reference bond energy by the actual one at cost at most one, its spectral range. The fraction is at most 4/K. The reference rounding error applies everywhere. With two bonds per site the variational principle therefore gives

$$
 \epsilon_0\le e_{\rm ref}+2(E+K\delta/2)+8/K.
$$

The reference energy is about −0.666822933775. The rational allowance in `error_budget` is less than 0.000004280. Only the rational computation determines the reported endpoint.

## Construction and cross-checks

I searched for positive forms by alternating affine and positive-semidefinite projections and refining low-rank factors. For the upper witness I optimized real charge-conserving strips at increasing widths, changed gauge, quantized the tensors and refined the seam gates jointly on the fixed strip. These offline searches have no role in verification. The strip and seam approach follows the general variational idea of [Chadha et al.](https://arxiv.org/abs/2611.03241). The numerical witnesses were generated independently. The upper endpoint remains above −0.668047.

I tested the lower multiplication table by applying explicit six-spin matrices to products of singlets. All 162 operator and overlap cases across the three lists agreed for all 15 pairings, giving 2430 comparisons. For the upper calculation I formed the original bond from the three Pauli matrices and conjugated one spin by iY. The result matched `heis` exactly after scaling. I compared the marginal routine with direct partial traces of six-column test strips of register dimension two, varying the active row pair. Maximum absolute entry discrepancy was below 3e−15. On two independent random real 11-spin vectors I applied the gates directly to the 22-spin product and summed 18 bond expectations. The result was −0.10167997457023345 versus −0.10167997457020418 from `seam`. These floating-point checks test ordering and bond counting separately from the proof.
