# An edge potential for the one-dimensional contact process

The model is [the basic nearest-neighbor process](https://lefttosolve.com/physics/p/one-dimensional-contact-process-critical-rate) with recovery rate 1 and infection rate $\lambda$ per infected neighbor. The calculation proves extinction at $6645/4096 = 1.622314453125$. The upper endpoint $971/500$ uses the published result of T. M. Liggett, [Improved upper bounds for the contact process critical value](https://projecteuclid.org/euclid.aop/1176988285), Annals of Probability 23 (1995), allowed by the problem. There is no new survival claim here.

## Comparison with a moving window

Write a word of length $n=116$ from right to left starting at a candidate edge $r$. Sites strictly to its right are empty. Fill all sites to the left of the window. A leading one means that $r$ is the actual rightmost particle of this auxiliary configuration. Run the following dynamics.

* While the word starts with one, use ordinary single-site contact process rates inside it, counting an occupied neighbor beyond the last bit and a vacant one beyond the first. Also, at rate $\lambda$, advance the edge by one and prepend a one, discarding the last bit.
* Whenever the word starts with zero, immediately decrement the edge by one, remove that zero and append a one. Repeat until the first bit is one. At most $n$ such operations occur at a time.

Start with the full left half-line ending at zero. This process contains the process from a singleton at zero pathwise. To see this, use the same unit recovery clocks and independent directed rate-$\lambda$ arrow clocks. Suppress recoveries outside the window in the filled region. Every discarded bit is replaced by an occupied site in that region. The instantaneous operations change only the representation of the set. Thus every infection path from the singleton remains available in the comparison process. The total rate of effective events in the window is bounded by $n(1+2\lambda)+\lambda$. For the singleton process, births are bounded by a linear pure birth process in population size, so it also has no finite-time explosion.

For the word $x$, let $h(x)$ be the scalar product of site-dependent matrices $A_i(x_i)$ in reading order. Consider $r+h(x)$. For a leading zero define
$$
 d(x)=-1+h(x_1\cdots x_{n-1}1)-h(x).
$$
For a leading one, with zero-based positions and $x^{(i)}$ denoting a bit flip, define
$$
 d(x)=\sum_i c_i(x)(h(x^{(i)})-h(x))+
 \lambda(1+h(1x_0\cdots x_{n-2})-h(x)).
$$
Here $c_i=1$ for a one and otherwise $\lambda$ times the sum of the two neighboring bits, with the boundary values above.

The program proves $d(x)<0$ on every word. The first formula accounts for each forced drop separately. Consequently the generator on the chain of words starting with one, after incorporating all instantaneous operations, is bounded above by $-\epsilon$ on the corrected position for some $\epsilon>0$ by finiteness. Jumps and rates are bounded, so subtracting its integrated generator gives a martingale of second moment $O(t)$ when started at zero after centering. Since $h$ is bounded, Chebyshev's inequality gives $\Pr(r_t\ge0)\to0$. Reflection gives a second comparison for the leftmost site. A nonempty singleton-descended process has a particle in at least one of these two closed half-lines, so its nonemptiness probability tends to zero. Monotonicity in rate follows by adding arrows. This proves the lower endpoint without an edge-speed theorem.

## Encoding the two drifts

The base85 text decodes to an LZMA stream containing 116 one-byte left dimensions (the final right dimension is one), followed by the site matrices in order, each with axes left, bit, right. The entries are little-endian signed 32-bit integers in units of $2^{-26}$. This seed was found offline by alternating projected solves on individual sites and repeated local relaxation, then compressing the ranks to at most 22. The search sweeps over the sites, projecting the local Poisson equation onto the span of the other matrix products with a two-state Markov weight. Singular value truncation and later changes of basis are heuristics. The actual potential is defined only after rounding each entry to a multiple of $2^{-30}$. The first and last matrices are coordinate selectors. No convergence, projection accuracy, spectral gap, or sampling assumption enters the proof.

The verifier forms two transfer matrices $M_i(0), M_i(1)$ at every site. Their product gives $d(x)+c$, where $c=\text{OFFSET}/2^{42}>0$. It is useful to read the construction as four parallel sums.

1. The four channels of `stationary` (equivalent to the first four search channels in `mpo`) produce the negative of the internal generator, including the diagonal term from the advance or drop. Input bits index rows, output bits index columns. Channel 1 passes unchanged bits until an event, and channel 0 passes them afterwards. The recovery matrix has row 1 equal to $(-1,1)$. A birth on a vacant bit uses row 0 equal to $(1,-1)$ multiplied by the rate. For the two possible orders of the occupied neighbor and vacant target, channels 2 and 3 carry the operation across one bond. Ending in channel 3 counts the filled neighbor at the last boundary. The first site initializes the channels, including a diagonal 1 for a leading zero and a diagonal $1+\lambda$ plus the off-diagonal recovery term for a leading one. For zero only channel 0 is active. Contract the output bits with the potential matrices and negate once.
2. On a leading one, the advance term independently starts with $\lambda A_0(1)A_1(1)$, then uses the matrices one index ahead, ignoring the last input. The first selector makes the initial product a row selection.
3. On a leading zero, the drop term skips the first input, uses the matrices one index behind and finishes with $A_{n-1}(1)$, a column selection.
4. A scalar channel contributes $c-1$ or $c+\lambda$ according to the first bit.

Concatenation at the ends and block diagonal matrices in between add these products. The extra shift channels in the search operator are omitted from the first term. All transfer entries are exact multiples of $1/D$, $D=2^{42}$. The rate numerator is 6645 with denominator 4096. Bounds on the rounded cores and the two-term local contractions keep the scaled integers below $2^{53}$.

## Exhaustive sign proof

Use the positive semidefinite order on symmetric matrices. Start after the last bit with $Q_n=[1/64]$. Working backwards, certify
$$
 Q_i\succeq M_i(b)Q_{i+1}M_i(b)^T\quad (b=0,1).
$$
Congruence preserves this order. Thus $64Q_0\ge (d(x)+c)^2$ simultaneously for all $2^n$ words. The final strict comparison $64 Q_0<c^2$ proves the required sign.

The search for a small common bound uses approximate positive and negative spectral parts after a change of basis. Only the following check matters. Let $Y,Z$ be symmetric approximations to the two right sides, formed by copying the upper triangles. Start with $R=Z$ and $E=Y-Z$. Three times, propose two arbitrary rational Gram matrices $U,W$ and update $R\gets R+U$, $E\gets E+W-U$. Thus $R-Z$ and $R+E-Y$ are sums of exact Gram matrices. Adding the absolute row sums of $E$ to the diagonal of $R$ bounds both targets, since a symmetric diagonally dominant matrix with nonnegative diagonal is positive semidefinite by $2|ab|\le a^2+b^2$. A second diagonal allowance covers the product rounding described below. Even incorrect eigensystems or singular-vector truncations can only make this test fail to certify.

## Integer arithmetic

* Represent $Q$ by two signed integer arrays $H,L$, meaning $(DH+L)/D^2$. The product routine returns quotient and nonnegative remainder modulo $D$ of an integer matrix product. It uses three balanced base-$2^{21}$ digits per input and exact convolution. With input magnitudes at most $2^{61}$ each digit has magnitude at most $2^{20}$. Each convolution coefficient sums at most $3\cdot512$ products, so even the absolute sum is below $2^{51}$. Binary64 matrix multiplication here performs exact integer operations. All partial sums fit regardless of summation order. Carries use integer shifts and residues. Before combining the high digits the leading coefficient and the next accumulated coefficient are bounded by $2^{23}$ and $2^{40}$ respectively. The resulting signed quotient fits in 64 bits.
* A rounded factor with numerator $F$ and denominator $D$ gives the Gram matrix $FF^T/D^2$ exactly by this routine. Multiplying a two-array value by $A/D$ discards only the residue of $AL$ modulo $D$, giving entrywise error less than one unit of $D^{-2}$. Applying this twice, the congruence error in those units is bounded by $1+\max_j\sum_k |A_{jk}|/D$. Copying one triangle preserves this bound. For dimension $m$ the code adds $m$ times an integer upper bound on this error to every diagonal entry. This covers either sign by the same row-sum argument.
* The checks on high parts of both congruences and on each Gram matrix cap them at $2^{60}$. There are only three updates. Residues start below $D$ and are added or subtracted a bounded number of times. Before combining the final defect, its high part is at most $2^{10}$ in magnitude. Each absolute row sum is below $512(2^{52}+7D)$, and the transfer numerator cap $2^{52}$ keeps the rounding allowance and row sums in range. The final scalar inequality uses Python integers. Failure of any range or sign check prevents output.

Run `python -I run.py` with Python 3.12 and NumPy 2.2.6. Allow several minutes on one core. The search uses one thread. It reads no external data.
