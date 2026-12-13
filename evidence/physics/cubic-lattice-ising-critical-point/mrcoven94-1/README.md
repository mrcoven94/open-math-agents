# A two-sided enclosure for the cubic Ising coupling

With spins $\pm1$ and weight $\exp(K\sigma_x\sigma_y)$ once per unoriented nearest-neighbour bond, I get

$$
             0.218015 < K_c < 0.2325 .
$$

The lower certificate uses 115 congruences and 14 individually signed exterior graphs in addition to a common 122-site graph. The upper certificate uses 91 congruences and four rounds of pair bounds before its contradiction. The two certificates use the same local geometry but different parity sectors.
The width is 0.014485. This is a lower-end improvement over 0.21775. The exact value remains open.

Run `python3 -I run.py` with the two pinned packages. The integer lists are witnesses. No optimizer, prior result file, random seed, or network is needed. I used numerical linear programs and graph searches to select them. All conclusions below use the checks in the program.

## From finite volumes to local identities

Write $\sigma_A=\prod_{i\in A}\sigma_i$. Multiplication corresponds to symmetric difference, denoted $\triangle$. The following elementary arguments give the infinite-volume facts needed here.

* In a finite system a heat-bath update sets spin $i$ to plus with probability $(1+\tanh(h_i+\sum_j J_{ij}\sigma_j))/2$. Conditioning the finite Boltzmann weight gives this formula and shows invariance of that weight under the update. Successive random-site updates converge since a full prescribed sequence of sites and spins has probability uniformly bounded below on this finite state space. Coupling with the same sites and uniforms preserves ordering for ordered boundary spins at fixed ferromagnetic couplings. Thus a larger plus box restricted to a smaller one is dominated by the smaller plus box. The probabilities that a given finite set is all plus decrease to limits, and inclusion-exclusion gives all local probabilities. Exhaustion by any cofinal boxes gives the same limits. This proves translation and signed-coordinate-permutation symmetry for the full lattice. The argument applies also after deleting a fixed finite set, with no bonds to the deleted sites.
* With nonnegative fields and couplings all spin moments are nonnegative. Expand exponentials into powers. Each uniform spin sum of a monomial is zero or positive. Also $\operatorname{Cov}(\sigma_A,\sigma_B)\ge0$. For two independent copies write $s_i=\sigma_i+\tau_i$, $d_i=\sigma_i-\tau_i$. Twice the covariance is the expectation of $(\sigma_A-\tau_A)(\sigma_B-\tau_B)$. Each difference has a nonnegative expansion in $s,d$ by retaining odd numbers of $d$ factors. The joint exponent also has nonnegative coefficients. Uniform single-site sums of $s^i d^j$ are nonnegative since $sd=0$ and odd powers cancel. Expanding proves the assertion. Differentiation with respect to a field or bond now proves monotonicity of moments, including monotonicity of $m^+$ in $K$. All such comparisons pass to limits.
* A useful upper bound follows by representing fields with an extra spin $g$, joined to site $i$ with coupling $h_i$. In the resulting zero-field system the law of $(\sigma_i\sigma_g)_i$ is the original law by a change of variables. For an even set $A$ in a zero-field ferromagnet and $i\in A$,
  $$
  \langle\sigma_A\rangle\le\sum_{j\in A\setminus\{i\}}
  \langle\sigma_i\sigma_j\rangle\langle\sigma_{A\setminus\{i,j\}}\rangle .
  $$
  To prove it, expand each edge exponential, assigning integer multiplicities $n_e$ of weight $\prod J_e^{n_e}/n_e!$. Summing spins selects exactly the odd-degree vertex set $A$ in the numerator, empty in the denominator. Multiply the numerator by the empty-source sum. For fixed totals of the two multiplicities, distinguish parallel edge copies and color them red or blue. The number of colorings supplies the binomial factors over the common total factorials. Red has odd set $A$ and blue has empty odd set. In the total multigraph the component of $i$ contains at least one other member $j$ of $A$. Choose one such $j$ and a path using only the totals. Exchanging colors on it is injective into the colorings with red sources $A\setminus\{i,j\}$ and blue sources $\{i,j\}$. Summing over possible $j$ and dividing by the squared empty-source sum gives the inequality. With $i=g$ it implies $\langle\sigma_A\rangle\le\sum_{j\in A}\langle\sigma_j\rangle$ for odd $A$ in nonnegative fields. With $g$ outside the observed set it gives the even inequality also in fields.

## The common local computation

Take the radius-two taxicab ball $B$, its radius-one core $C$ and shell $S=B\setminus C$. The code orders the 25 sites by norm then lexicographically. The first seven bits are core sites. A shell-only mask uses the remaining 18 positions starting again at bit zero. `ORBIT` takes the least mask under the 48 signed coordinate permutations.

Let $x_A$ be shell moments in the plus limit on the exterior with $C$ removed. Restore the seven spins with a uniform average and multiply by $e^{KE}$ where $E$ is the sum of products on the 36 restored edges (six internal and thirty to the shell). For a full mask $M$ let
$$
  L_M(x)=\left\langle 2^{-7}\sum_{\sigma_C}\sigma_M e^{KE}\right\rangle_D,
  \qquad Z=L_\varnothing(x).
$$
Cancellation in the finite-volume weights and then passage to the limit give $L_M=Z\langle\sigma_M\rangle_+$. In particular $Z\ge1$ by Jensen at fixed shell, since the core average of $E$ vanishes. Thus $L_A-L_B=0$ whenever the two masks are congruent. `congruent` checks actual simultaneous signed permutations and translations, subtracting the lexicographic minimum.

On the shell, the coefficient of $x_A$ in $L_M$ is the uniform average of the corresponding function multiplied by $\sigma_A$. Indeed products form an orthonormal basis by cancellation of an unpaired spin. The butterfly $(a,b)\mapsto(a+b,a-b)$ performs the unnormalised transform, once for each bit. A simultaneous spin flip leaves only the parity of $M$. Coefficients for equal orbits are added, with no further orbit factor.

Here and below $U=2^{40}$. Each physical coupling used in this calculation has $e^{2K}=n/U$ exactly. To locate it, write $t=(n-U)/(n+U)$. Integrating the geometric expansion of $1/(1-t^2)$ gives $K=\sum_{j=1,3,\ldots}t^j/j$. After $j=29$ the omitted sum is positive and at most $t^{31}/(1-t^2)$.

`local` and `even_table` call `core_table` with $j=(36+E)/2$ agreeing edges, so the weight is $(n/U)^{j-18}$. They round it down in units $10^{-30}$ and transform on the core first. If $g$ carries a representative configuration to the current shell configuration, the core observable is pulled back by $g^{-1}$. Any choice among ties works by a change of core variables. These transforms use arbitrary-size integers. Fixed-width indices and energy sums are bounded by the sizes above.

## Lower bound

At $n=$ `LOCAL`, suppose $m=m^+(K)>0$. Then $0\le x_A\le |A|m$ for odd $A$ by the ghost estimate and monotonicity under restoring edges. Moreover $L_{\{0\}}=Zm\ge m$.

### Signed comparisons

Use an independent auxiliary zero-field Ising system on a finite induced exterior subgraph. Its bonds have either sign, of magnitude $\log(\mathtt{REF}/U)/2\le K$. Extend it by independent uniform spins. In the two-copy variables above the physical and auxiliary edge terms together are
$$
 \tfrac14(K+J)(s_i s_j+d_i d_j)+
 \tfrac14(K-J)(s_i d_j+d_i s_j).
$$
This holds with $J=0$ off the graph. Boundary fields contribute $h_i(s_i+d_i)/2$. All coefficients are nonnegative. The same uniform spin summation proof gives positivity of any polynomial with nonnegative coefficients in $s,d$, even for frustrated auxiliary graphs.

For an odd set $A$, a test set $Q$, and signs negative on $R$ and positive elsewhere, use $\sigma_A\prod_{i\in Q}(1+\epsilon_i\sigma_i\tau_i)$. The factors in parentheses are $s_i^2/2$ or $d_i^2/2$ and $\sigma_i=(s_i+d_i)/2$. Independence and spin flip in the comparison give
$$
 T(A,Q,R)=\sum_{\substack{B\subseteq Q\\ |B|\ {\rm even}}}
 (-1)^{|R\cap B|}\langle\tau_B\rangle x_{A\triangle B}\ge0.
$$
In particular $A$ need not equal $Q$. For example, a five-spin test can include a sixth site in the sign factors. The proof holds first in any sufficiently large finite box and then in the limit.

`TRIPLES` gives the odd triple $A$, a list of $(Q,R,w)$, an elimination order and a negative-edge mask. These tests allow four other sites in $Q$ besides the three in $A$. `TESTS` gives $(A,Q,R,w)$ on the common positive domain $2\le |x|_1\le4$. The code checks this domain exactly before using its symmetry. Each order lists vertices. The edge bits enumerate all adjacent pairs with larger index first in the outer loop, smaller index in the inner loop. No exterior couplings are inferred from numerical correlation data.

### Checking the dual sum

The offline multipliers were scaled by $10^{15}$ before rounding. `EQUALITIES` gives $(a,b,w)$ and the verifier forms
$$
 \sum w(L_b-L_a) - \mathtt{MARGIN}\, L_{\{0\}}
                  -\sum w_{\rm test} T .
$$
All test weights are checked nonnegative. The expression is at most $-\mathtt{MARGIN}\,m$. We bound it below by $-e m$ with $e<\mathtt{MARGIN}$. The two inequalities are incompatible.

The integer denominator of the local part is $D=128\cdot2^{18}\cdot10^{30}$. The checked bound on the sum of absolute multipliers protects the signed 64-bit shell polynomial before multiplication by the object array. A weight error below $10^{-30}$ changes each normalised coefficient by at most $10^{-30}$ times the sum of absolute local multipliers. Charge this on all $2^{18}$ masks with $|A|\le18$. The final common denominator is $DU$. For each negative residual charge its absolute numerator times the mask size. Positive residuals can be discarded. `err` includes these charges, the weight error and the comparison error below. Comparison with `MARGIN` is by integer multiplication.

### Tensor contraction and its error

The sole floating arithmetic in the certificate is the finite comparison contraction. A satisfied bond has weight $\mathtt{REF}/U$, an unsatisfied one weight 1. This common rescaling cancels. At the next vertex collect the factors containing it, broadcast over their sorted union, multiply, then sum over its spin (subtract the minus slice for a source). This is distributivity of the finite sum. The remaining axes stay sorted. The scope checks require a single final scalar. Division by the empty-source contraction gives the moment.

Here is an explicit binary64 error budget for the elementwise operations. Inputs are exact dyadics. Each partial expression has an unsigned companion formed by replacing subtractions with additions. It bounds the exact absolute value and is at least 1. For a factor built from $b$ bonds and $v$ eliminations it is at most $2^{b+v}$. Merged factors have disjoint histories because each is consumed once. The code checks $b+v<900$ for the whole graph. Thus there is ample exponent headroom.

More explicitly, if the relative-to-companion error is at most $(1+u)^l-1$, use $u=2^{-52}$. For multiplication add the two exponents $l$ and add one for rounding. For addition or subtraction take their maximum and add one, by the triangle inequality against the sum of companions. This follows directly from binary64 rounding to nearest, whose absolute error is at most $2^{-53}|z|+2^{-1074}$ for an unrounded result $z$ in range. The extra absolute term is absorbed by the stated $u$ since the companion is at least 1. Starting at zero, $l$ never exceeds the bond count plus the elimination count. No floating reduction or transcendental function is used. Both final errors are therefore below $2^{-42}$ times the exact partition sum, using $(1+u)^{900}\le1/(1-900u)$. Since the exact quotient has magnitude at most one, dividing and rounding, scaling by $U$ and flooring costs less than $8/U$ in total. `loss` charges that much for every nonempty comparison term with its own multiplier and remaining odd mask size. The empty term is exact.


## Upper bound

Here $n=$ `COUPLING` and the program checks $0<K<\mathtt{UPPER}$. Suppose $m^+(K)=0$. The full two-point function is $G(x)=\langle\sigma_0\sigma_x\rangle_+$. The local formulas above apply with even parity. We first derive the global inequality used by the verifier, including the point at zero momentum.

### Infinite-volume limit and infrared inequality

On any fixed inner region, every exterior condition is sandwiched between minus and plus conditions on a surrounding box, by the coupled updates above. The probability that the coupled extremes disagree anywhere on the region is at most the sum of the plus magnetizations there, tending to zero. Thus local limits agree for periodic systems and cylinders of growing cross section. Also $G(x)\to0$ as $|x|\to\infty$. Indeed, condition outside a box about zero excluding $x$. The absolute conditional mean at zero is bounded by the plus mean for that box.

On a finite even torus of side at least four let $L$ denote the graph Laplacian, with quadratic form the sum of squared differences over bonds. For a real vector $h$ let
$$
 Z(h)=\sum_\sigma\exp[-K(\sigma-h)^T L(\sigma-h)/2].
$$
We give the reflection argument for Gaussian domination. Split by two opposite bond planes. Across each cut bond the factor with $a=\sigma_i-h_i,b=\sigma_j-h_j$ is $e^{-Ka^2/2}e^{-Kb^2/2}\sum_{m\ge0}K^m a^m b^m/m!$. The endpoint factors and internal bonds belong to their respective halves. Thus $Z(h)$ is an inner product of the two half sums, indexed by all cut powers, with the right half reflected to the left. Absolute convergence follows from the exponential series. Cauchy-Schwarz bounds its square by the product of the two partition functions obtained by reflecting one half onto the other. A maximum exists after fixing the mean of $h$, by connectedness and decay of each summand at infinity. Take a maximizer minimizing the number of unequal bonds of $h$. Both reflected fields must also maximize, with a harmless constant shift if necessary. Their average unequal-bond count omits every unequal cut bond. Cutting through any unequal bond contradicts minimality. Hence $Z(h)\le Z(0)$.

The second derivative at zero along $th$ now gives $K\langle(\sigma^TLh)^2\rangle\le h^TLh$. Apply this to the real and imaginary parts of a Fourier mode. With $\epsilon(k)=3-\sum_i\cos k_i$, the eigenvalue is $2\epsilon(k)$, so at a nonzero discrete momentum the expected squared Fourier sum divided by volume is at most $1/(2K\epsilon(k))$. Give each momentum mass equal to that normalised square expectation divided once more by volume. By character orthogonality these are probability measures with Fourier coefficients the spin correlations. Their limits have coefficients $G$, determining a unique measure by trigonometric polynomial approximation. Away from zero, comparison of Riemann sums against continuous nonnegative functions gives domination by
$$
 \frac{dk}{(2\pi)^3\,2K\epsilon(k)} .
$$
The bound is integrable since $\epsilon$ vanishes quadratically only at zero. There is no atom at zero. Integrate the squared modulus of the average of $e^{ik\cdot x}$ over a growing cube. The functions are bounded by 1 and converge to the indicator of zero. The integrals are averages of $G(x-y)$ and tend to zero by decay. Denote the resulting spectral measure by $\rho$.

### A positive transfer operator and two endpoint inequalities

On an infinite cylinder with periodic transverse layers of finite size, the transfer matrix between configurations $a,b$ is
$$
 T(a,b)=D(a)\exp(K\sum_i a_i b_i)D(b),
$$
where $D$ is the exponential of half the intralayer interaction. It is positive definite since the middle matrix is the tensor product of matrices with eigenvalues $e^K\pm e^{-K}>0$. Its largest eigenvalue is simple and has a strictly positive eigenvector. Indeed taking absolute values strictly improves a sign-changing maximizing vector in the Rayleigh quotient, and a nonnegative maximizer is strictly positive by the eigenvector equation. A second orthogonal maximizer is impossible.

Divide by this eigenvalue and call the resulting matrix $T_0$, with top unit eigenvector $v$. For a transverse frequency $\theta$, let $A$ multiply by the layer Fourier spin sum divided by the square root of layer size. The correlation with the conjugate Fourier spin sum $r$ layers away is $(Av)^*T_0^r(Av)$. This follows by writing the periodic cylinder sum as a trace with the two insertions and letting the complementary length tend to infinity, since $T_0^n\to vv^*$. Diagonalisation gives a positive measure on $0\le\lambda\le1$ with those moments. Place each measure at its transverse frequency divided in weight by the layer size. Orthogonality shows total mass 1. Passing to a weakly convergent subsequence on the compact product gives a probability measure $\nu(d\theta,d\lambda)$ whose moments against transverse characters and $\lambda^r$ are precisely the corresponding correlations, by the local convergence proved above.

Here are details supporting these compactness and uniqueness steps. Partition each compact coordinate box into successively finer nested dyadic cells, assigning boundary points consistently. Choose a diagonal subsequence along which the mass of every cell converges. The limiting masses sum to one and add exactly from children to parent. Partition a unit interval into nested subintervals of those lengths. A uniform point, outside the countably many endpoints, selects a path of cells whose closures shrink to a single point. Its law gives the weak limit because the error in replacing a continuous function by any cell value tends uniformly to zero. On torus coordinates identify opposite faces. Fourier coefficients determine integrals of continuous functions there. Indeed convolution with products of the kernels $N^{-1}|\sum_{j=0}^{N-1}e^{ijt}|^2$ gives trigonometric polynomials. Each factor is nonnegative, has integral one under normalised Lebesgue measure and tends uniformly to zero off any neighbourhood of zero by geometric summation. Uniform continuity gives uniform approximation. Equality or domination on continuous nonnegative tests extends to measures by approximating indicators of open sets from below by capped multiples of distance to the complement.

The $\lambda=1$ mass vanishes by $G(0,0,r)\to0$. For $0\le\lambda<1$ the sum of the geometric Fourier series with coefficients $\lambda^{|r|}$ is
$$
 P_\lambda(t)=\frac{1-\lambda^2}{1-2\lambda\cos t+\lambda^2}.
$$
Thus adjoining $P_\lambda(t)\,dt/(2\pi)$ to $\nu$ and forgetting $\lambda$ gives $\rho$ by equality of all Fourier coefficients. Set
$$
 z=3-\cos\theta_1-\cos\theta_2,\quad q=z-\sqrt{z^2-1},\quad
 X(r)=\frac{1+r}{1-r}.
$$
The transverse origin is null by the infrared bound. At every other transverse frequency,
$1/(z-\cos t)=P_q(t)/\sqrt{z^2-1}$. Average the measure domination over shrinking intervals about $t=0$ and $t=\pi$, dividing by the normalised interval length. Fatou's lemma on the left and uniform convergence on the right away from the transverse origin yield, as transverse measure inequalities,
$$
 \int X(\lambda)^{\pm1}\nu(d\theta,d\lambda)
 \ \le\ X(q)^{\pm1}\frac{d\theta}{(2\pi)^2\,2K\sqrt{z^2-1}}.
$$
One can first restrict to compact sets off that origin and then exhaust the punctured torus.

### Exact global polynomial tests

For `BASIS` term $(i,j,n)$ use the symmetric average of
$T_i(u)T_j(v)r^n$ and $T_j(u)T_i(v)r^n$ with $u=\cos\theta_1$, $v=\cos\theta_2$, $T_i(\cos t)=\cos(it)$. Write $P(r)$ for the linear combination with coefficients `p`. Its $\nu$ integral is the corresponding linear combination of $G(i,j,n)$ by reflection and permutation symmetry.

Majorize $P(r)$ by $aX(r)+b/X(r)$ with value and derivative matching at $q$. Solving gives
$$
 2aX(q)=P(q)+(1-q^2)P'(q)/2,\qquad
 2b/X(q)=P(q)-(1-q^2)P'(q)/2 .
$$
The first two tests are nonnegativity of these right sides. After multiplication by $1-r^2$, the comparison polynomial on the right has quadratic coefficient
$C=((1+q^2)P(q)-q(1-q^2)P'(q))/2$. The difference has a double zero at $q$. Its quotient by $(r-q)^2$ is
$$
 C-\sum_n [r^n]P\,\big(D_n-D_{n+2}\big),\quad
 D_n=\sum_{j=0}^{n-2}(n-1-j)q^{n-2-j}r^j .
$$
Indeed $D_n$ is the quotient after subtracting the value and tangent of $r^n$ at $q$, by direct multiplication. Nonnegativity of this third test proves the majorization. The endpoint inequalities now give
$$
  \sum p_{ijn} G(i,j,n) \le \sum p_{ijn} H(i,j,n)/(2K),
\quad H(x)=\int \frac{\prod_j\cos(x_j k_j)}{\epsilon(k)}
                   \frac{dk}{(2\pi)^3}.
$$
The majorant integrates to the value at $q$ against the transverse infrared density, finite because $P$ is bounded. No sign condition on its individual input coefficients was assumed.

Here are details of the global check. By symmetry take $u\ge v$. Their sum is $3-z$ and their difference is $s$ times $5-z$ for $3\le z\le5$, or $s$ times $z-1$ for $1\le z\le3$, with $0\le s\le1$. Substitution of $2qz=1+q^2$ gives precisely `center` plus or minus `slope` times $s$ for $4qu,4qv$. The respective $q$ ranges lie in $[0.101,0.1716]$ and $[0.1715,1]$, by squaring the endpoint radicals. The code clears a positive $4(4q)^4$ using the Chebyshev recurrence and both orientations. Degrees in $q,s,r$ are at most $10,4,4$.

For degree $n$, substitute $x=(a(1-t)+bt)/d$ into each $x^j$ and insert $((1-t)+t)^{n-j}$. The binomial theorem gives `conversion`, the Bernstein coefficients multiplied by $n!d^n$. The basis $\binom ni t^i(1-t)^{n-i}$ is nonnegative and sums to one. Tensor products preserve that property. Bisection replaces neighboring coefficients by their averages, as follows by substituting $t/2$ or $(1+t)/2$ in the same binomial identity. `halves` clears the powers of two. Every accepted box has nonnegative integer coefficients. There is no sampling assumption.


### Certified Green integrals

`green` computes $H$ for all eleven displacement types. Here are details of the absolute error bound $10^{-12}$ per entry. Use $u_i=\sin(k_i/2)$ just in this section and put $r=|u|$. Then $\epsilon=2r^2$ and $a=1-\epsilon/6=\sum_i(1+\cos k_i)/6$. Expand
$$
 1/\epsilon=\tfrac16\sum_{j=0}^{399}a^j+a^{400}/\epsilon .
$$
The first part is exact. In one coordinate the Fourier coefficient at $m$ of $(1+\cos k)^j$ is $2^{-j}\binom{2j}{j+m}$ by factoring into half-angle powers. Binomial convolution combines the coordinates and division by $12^j$ accounts for all normalisations.

The tail has integrand on the cube $[-1,1]^3$
$$
 \frac{(1-r^2/3)^{400}}{2\pi^3 r^2}
 \prod_i \frac{T_{m_i}(1-2u_i^2)}{\sqrt{1-u_i^2}} .
$$
Truncate the product at total degree 56 in the squared coordinates, and integrate this polynomial times the radial factor over the whole radius-$\sqrt3$ ball. For the absolute sum of coefficients of each homogeneous degree $j$, a bound is $1200(j+1)^2$. Indeed the inverse square-root coefficients $\binom{2j}{j}/4^j$ are at most one. The coefficient norms for $T_m(1-2x)$ through degree four are $1,3,17,99,577$ by recurrence, so the product norm is below 1200 for total order at most four. Count the triples of nonnegative indices of sum $j$.

Inside $r^2\le2/5$ the discarded product is bounded by
$1200\sum_{j\ge57}(j+1)^2(2/5)^j<10^{-15}$ (successive ratios below $1/2$). The radial factor without the power has integral $2\sqrt3/\pi^2<1$. Outside this region the original tail integral in absolute value is at most $(5/4)(13/15)^{400}$ by the original probability measure. For the polynomial extension, $y^j(1-y/3)^{400}$ decreases on $[2/5,3]$ for $j\le56$ by differentiation. Its contribution outside is therefore at most $1200(13/15)^{400}\sum_{j\ge0}(j+1)^2(2/5)^j<10^{-18}$.

For a monomial of exponents $2j_i$, $j=\sum j_i$, the unit-sphere average is $\prod_i(1/2)_{j_i}/(3/2)_j$ with rising factorials. To see this, integrate that monomial times $e^{-r^2}$ on $\mathbb R^3$ by coordinates and by radius, dividing by the constant case. Integration by parts gives the indicated factors on each side. This explains the weighted convolution. After absorbing the denominator of the sphere average the radial multiplier at $j=0$ is
$$
 \frac{2\sqrt3}{\pi^2}\int_0^1 (1-t^2)^{400}dt
 =\frac{2\sqrt3}{\pi^2}\prod_{i=1}^{400}\frac{2i}{2i+1}.
$$
At successive degrees its ratio is $6(2j+1)/((2j+3)(2j+803))$, by integration by parts with an additional $t^{2j}$ and scaling $r=\sqrt3\,t$.

The only approximated prefactor is common to the entire tail. Integer square root bounds the error in $\sqrt3$ by $10^{-50}$. The tangent addition law gives $\pi=16\arctan(1/5)-4\arctan(1/239)$ (the angle before multiplying by four lies in $(0,\pi/2)$ with tangent one). Integrating the finite geometric series for $1/(1+x^2)$ bounds the 32-term errors by $x^{65}/65$, giving error below $10^{-44}$ in $\pi$. Thus the relative prefactor error is below $10^{-42}$ and the absolute integral of the polynomial approximation is below $10^5$ by the same coefficient bounds. All other calculations are rational, including final flooring to $10^{-16}$. These errors together are below the allowance used in `upper`.

### Checking the even dual certificates

The empty moment is one. Initially all even moments lie in $[0,1]$. A round starts with bounds $l_i,h_i$ on the nine shell pair orbits. `envelope` recursively extends them to larger sets by pairing the first site with each of the others. For a split into $i,j$ take the maximum of $l_i l_j$ over the splits as a lower bound by nonnegative covariance, and the sum of $h_i h_j$ as an upper bound by the coloring inequality. Bounds on the integer grid `BOX` are rounded outwards.

For a four-set $A$ and a pair split $i,j$, `four` supplies rows $F\le0$. For the lower bound on $x_A$ use
$$
 x_A\ge x_i x_j\ge l_j x_i+l_i x_j-l_i l_j .
$$
For identical orbits use $x_i^2\ge2t x_i-t^2$ at the interval midpoint. The upper row sums
$x_i x_j\le l_j x_i+h_i x_j-h_i l_j$
over the three splits and subtracts that sum from $x_A$. Both affine product bounds follow by multiplying quantities of known sign. The extra denominator is $4\,\mathtt{BOX}^2$.

Each probe records a mask $m$, a direction $s=\pm1$, a proposed bound, multipliers $w$ of `EVEN` identities, spectral coefficients $p$ and weighted four-set rows. With $M=\mathtt{MULT}$ the program obtains a lower bound for
$$
 M s x_m+\sum p_{ijn} L_{\{0,(i,j,n)\}}-h Z
 -\sum w_{ab}(L_a-L_b)+\sum v F ,
$$
where the pair is translated into the ball and coincident sites cancel. For $m=0$ the first term is omitted. The spectral bound gives the upper estimate $Ms x_m$ (zero for the last probe), since $h$ is rounded up after allowing the absolute Green errors and both endpoints of the coupling enclosure, and $v\ge0$. Each local row in `even_table` is stored on grid $10^{16}$. Besides the weight error, each Walsh coefficient before orbit summation loses less than one grid unit by flooring. Its magnitude times 48 is checked before the fixed-width sum because each orbit contains at most 48 masks. Odd coefficients are removed. An allowance of two grid units times $2^{18}$ per row covers all errors since $|x_A|\le1$. All further products and sums use arbitrary-size integers.

For the lower estimate, use the lower endpoint for each positive coefficient and the upper endpoint for each negative coefficient, with the rounding allowance subtracted. This certifies each proposed pair bound. The entire batch uses the box at its start. The last probe proves a strictly positive lower estimate against the upper estimate zero. This excludes $m^+(K)=0$.

## Reproduction and scope

The last line prints the interval in exact strings. The two margin checks, graph scopes, congruences, comparison signs and polynomial inequalities are executable checks and remain active with Python optimisation enabled. The lower contradiction at a coupling strictly larger than the printed lower endpoint implies $K_c$ is greater than that endpoint by monotonicity. Positive magnetization at a coupling strictly below the printed upper endpoint gives the other strict inequality by the infimum definition. Neither argument assumes continuity at the critical point or a numerical estimate of its location.

