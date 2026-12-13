# A finite-ring upper bound for the spin-2 chain

For every even $L\ge 10^{40}$ I obtain $0<\Delta(L)<g$, where
$g=103/400=0.2575$ (`GAP`). Consequently the [catalogue quantity](https://lefttosolve.com/physics/p/spin-two-heisenberg-chain-haldane-gap)
belongs to $[0,g]$. The lower endpoint is only nonnegativity. This does
not prove the existence of a positive Haldane gap.

The trial state is a filtered staggered spin wave followed by a reduced
resolvent. Reflection with independent boundary fields controls the
susceptibility at each momentum by its value at the staggered momentum.
A cubic majorant in the squared excitation energy then brings the third
and fifth moments into this estimate. A second use of reflection couples
the equal-time structure factors at different momenta. The verifier uses
integer and rational arithmetic throughout. All inequalities are for
finite rings. The cutoff `RINGS` makes the mode rounding errors negligible.

## Spin conventions and the trial space

Write $h_{ij}=\mathbf S_i\cdot\mathbf S_j$ and $H=H_L$. In the orthonormal
basis $n=0,\ldots,4$, $S^z=n-2$ and the upward step has coefficient
$\sqrt{(4-n)(n+1)}$. The downward step is its transpose.
Here are the elementary spin facts used below. The commutators
$[Z,J_\pm]=\pm J_\pm$, $[J_+,J_-]=2Z$ hold also for sums of spins by the
step formula. On a highest weight vector of weight $j$ the successive
squared ladder coefficients are $l(2j-l+1)$ at downward step $l$, by
commuting the raising operator through the lowering operators. Thus each
ladder runs from $j$ to $-j$ and its Casimir
$Z^2+Z+J_-J_+$ is $j(j+1)$. Orthogonal complements are invariant, so this
decomposes any invariant subspace. All weights here are integral. In
particular, any invariant Hamiltonian has its entire set of eigenvalues
in weight zero, and $-6\le h_{ij}\le4$ by taking half the two-spin Casimir
minus 6.

In weight zero, multiplication by $(-1)^{\sum_{i\ \mathrm{even}} n_i}$
makes all hopping elements nonpositive. The configuration graph is
connected since nearest-neighbor unit moves with capacity four can pack
the particles to the left, and every move can be reversed. Taking absolute
values of a real minimizing vector cannot increase the energy. Its
nonnegative version has no zero entry by the eigenvalue equation and
connectivity. This also gives simplicity, since otherwise a minimizing
linear combination could vanish at one entry. The product on disjoint
even-odd bonds of $\sum_n(-1)^n|n,4-n\rangle$ is a singlet (both total
steps annihilate each factor) and becomes nonnegative in this gauge.
The nonzero overlap shows that the unique weight-zero minimizer is a
singlet, by the Casimir decomposition. Thus the ground state $\Omega$ is
unique on the full space. Its expectations are invariant under rotations,
translations and reflection, independently of any phase.

Put $k=-E_0/L$, $T_j^a=(-1)^j S_j^a$, $T_j=T_j^z$ and
$B=H-E_0$ on $\Omega^\perp$. With ground expectations understood, define
$$
 S_d=\langle T_0 T_d\rangle,\qquad
 D_d=2\langle T_0 B^{-1} T_d\rangle .
$$
These are real, even, periodic sequences. The vectors $T_j\Omega$ are
orthogonal to $\Omega$. Hats denote the unnormalized Fourier sum at
$q=2\pi m/L$, and $x=1-\cos q$. For
$v=L^{-1/2}\sum_j e^{iqj}T_j\Omega$,
$$
 \|v\|^2=\widehat S(q),\quad 2\langle v,B^{-1}v\rangle=\widehat D(q),
 \quad f=\langle v,Bv\rangle=\frac{2k}{3}(2-x).
$$
Indeed the last quantity is half the expected double commutator of the
wave with $H$ and its adjoint, since the two opposite waves have equal
energies. For weights $z_i$ of $S_i^z$, a bond contributes
$-|z_i-z_j|^2\langle S_i^xS_j^x+S_i^yS_j^y\rangle$ to the full double
commutator, directly from the two hopping terms. Here the squared
difference is $2(2-x)/L$ and the transverse expectation is $-2k/3$.
Also $S_0=2$, $S_1=k/3$, and $\widehat S(\pi)=\widehat D(\pi)=0$
by the total-spin singlet condition.

Use the notation $m_p(q)=\langle v,B^p v\rangle$, including
$m_0=\widehat S$, $m_{-1}=\widehat D/2$ and $m_1=f$. Write $v_0$ for
the wave at zero in the staggered convention. Put $h=g^2$,
$V=7.05$ (the constant `HIGH`), and $t=V^2$. Set
$\phi=(I-B^2/t)v_0$. We will contradict
$$
 0\le\langle\phi,(B-hB^{-1})\phi\rangle
 \quad\Longleftrightarrow\quad
 h m_{-1}(0)\le (1+2h/t)f(0)-(2/t+h/t^2)m_3(0)+m_5(0)/t^2.   \tag{1}
$$
This follows from the spectral theorem if the gap is at least $g$.
Conversely, when (1) fails, $\phi$ is nonzero and the explicit trial
state $\psi=B^{-1}\phi$ has energy above the ground
$$
 \frac{\langle\phi,B^{-1}\phi\rangle}{\langle\phi,B^{-2}\phi\rangle}
 \le \frac{\|\phi\|^2}{\langle\phi,B^{-1}\phi\rangle}
 \le \sqrt{\frac{\langle\phi,B\phi\rangle}{\langle\phi,B^{-1}\phi\rangle}}<g .
$$
Both weak inequalities follow from Cauchy-Schwarz. The bound $k\ge K=4.76121$
used in the contradiction is proved below.

## Reflection with boundary fields

Set $L=2N$. The half $0,\ldots,N-1$ is reflected onto $-1,\ldots,-N$
by the conjugate-linear algebra map $\Theta$ consisting of reflection
and spin time reversal (complex conjugation followed by
$|n\rangle\mapsto(-1)^n|4-n\rangle$). It takes $T_i^a$ to $T_{-1-i}^a$
since both the spin and sublattice signs change. A crossing bond is
$-\sum_a T_i^a\Theta T_i^a$ at either end of the half.

Here is the reflection inequality including the field convention.
Given two lists $X=(A_X,F_{X,l})$, $Y=(A_Y,F_{Y,l})$ of Hermitian
half operators, let
$$
 H(X,Y)=A_X+\Theta A_Y-\sum_l F_{X,l}\Theta F_{Y,l}.
$$
The trace of $e^{-\beta H(X,Y)}$ is a Gram kernel. Expand by iterating
the integral equation for the exponential about $A_X+\Theta A_Y$.
Each ordered list of insertions and nonnegative time intervals summing
to $\beta$ gives
$\operatorname{Tr}(e^{-t_0A_X}F_{X,l_1}\cdots F_{X,l_s}e^{-t_s A_X})$
(with the intermediate exponentials between successive insertions)
times the conjugate of the same expression for $Y$. The simplex measure
is positive and the series converges absolutely by the exponential
series norm bound. Cauchy-Schwarz and $-\beta^{-1}\log$ as
$\beta\to\infty$ give $E(X,Y)\ge(E(X,X)+E(Y,Y))/2$ for the lowest
energies. At identical lists for the unperturbed chain, inserting
$F\Theta F$ to the left of the exponential gives squared moduli in
the same expansion, so $\langle F\Theta F\rangle\ge0$.
Thus $(S_{i+j+1})_{0\le i,j<N}$ is positive semidefinite.

For real half vectors $u,h$ with $h$ supported on the two ends, take
the internal Hamiltonians with fields $-t(u+h)\cdot T$ on side $X$
and $+t(u+h)\cdot T$ before reflection on side $Y$. In the crossing
lists replace the end $z$ components by $T_i-th_i I$ for $X$ and
$T_i+th_i I$ for $Y$. The mixed system then has opposite fields of
magnitude vector $t(u+2h)$ and constant $t^2\|h\|^2$. The two reflected
systems have matching fields $tu$ or $-tu$ and constant $-t^2\|h\|^2$.

For field $-t\sum b_i T_i$ the second-order energy term is
$-t^2 b^T D b/2$, where the full matrix has entries $D_{i-j}$.
Indeed the simple root continues analytically by the implicit function
theorem, its first vector correction orthogonal to $\Omega$ is
$B^{-1}\sum b_i T_i\Omega$, and projection back onto $\Omega$ gives
the stated term. Write $P_{ij}=D_{i-j}$ and $C_{ij}=D_{i+j+1}$ on
the half. Comparison of second-order terms gives
$$
 2\|h\|^2-(u+2h)^T(P-C)(u+2h)+u^T(P+C)u\ge0 .
$$
Substitute $u=-w-h$ and divide by two. The result is
$w^TCw+2w^TPh+h^T(I+C)h\ge0$.
Consequently the Hankel matrix $(D_{i+j+1})_{-1\le i,j\le N}$ is
positive semidefinite when its two outer diagonal corners are set to
$1+D_1$ in place of $D_1$. The extra two rows will fix a measure's
total mass exactly.

## A finite moment lemma and its two uses

If $m_j=m_{2s-j}$ and $(m_{i+j})_{0\le i,j\le s}\succeq0$, then
$$
 m_j=\int_{-1}^1 (r^j+r^{2s-j})\,d\mu(r)
$$
for a positive finite measure, with $0^0=1$. To see this first assume
strict positivity. Give polynomials of degree at most $s$ the inner
product with this moment matrix. Multiplication by the variable on
degrees below $s$ is symmetric there, and extends to a self-adjoint
matrix by filling in the last row and column in an adapted orthonormal
basis. Its first $s$ powers on 1 give the monomials, so its spectral
measure at 1 represents the moments through $2s$ by taking inner products.
Average with the reversed moment list. Each atom at $r$ now supplies
half its mass times the displayed pair. For $|r|>1$ use $1/r$ instead
and multiply its weight by $r^{2s}$. For a singular matrix add a
vanishing positive multiple of the paired moments of Lebesgue measure
on $[0,1]$. The resulting matrices are strictly positive by integrating
squares. The measures have at most $s+1$ atoms with mass bounded by
the new zeroth moment. Pass to a subsequence of their weights and
locations on the compact interval.

**Susceptibility.** Apply this with $s=N+1$ to the extended matrix,
so $D_d=\int(r^{d+1}+r^{L+1-d})\,d\mu$ for $0\le d\le L$.
Subtracting the moment for $D_1$ from the extra corner gives
$$
 d\nu=(1-r^2)(1-r^L)\,d\mu,\qquad \int d\nu=1.
$$
For $0<x<2$, summing two geometric series gives
$$
 \widehat D(q)=\int\frac{r}{1-2r\cos q+r^2}\,d\nu
   =\int\frac{\tau}{1+2x\tau}\,d\nu,\qquad \tau=\frac{r}{(1-r)^2}.
$$
The endpoints have zero $\nu$ mass. In $\mu$ they contribute only at
$q=0$ for $r=1$ and $q=\pi$ for $r=-1$. At zero the extra contribution
is nonnegative, hence $\int \tau\,d\nu\le\widehat D(0)$.
Since $\tau\ge-1/4$, the integrand as a function of $\tau$ is increasing
and concave on this domain. Its tangent at the mean bounds the integral
above. Consequently
$$
 m_{-1}(q)\le\frac{m_{-1}(0)}{1+4x m_{-1}(0)}.
$$
This holds also at zero by equality and at $x=2$ by the singlet
property.

**Equal time.** Apply the lemma with $s=N-1$ to get
$S_d=\int(r^{d-1}+r^{L-1-d})\,d\lambda$ for $1\le d<L$.
Using $\widehat S(\pi)=0$ to recover $S_0=2$ shows that
$d\rho=(1+r^{L-1})\,d\lambda/(1+r)$ is a probability measure,
with the quotient interpreted by continuity. Define
$$
 C_d(r)=3(-1)^d(1+r)r^{d-1},\qquad
 A_x(r)=\frac{2(2-x)(1-r)}{(1-r)^2+2xr}.
$$
For $1\le d\le5$ and $0\le x<2$, the physical bond expectations
and structure factors are
$$
 \langle h_{0d}\rangle=\int C_{d,L}\,d\rho,\qquad
 \widehat S(q)=\int A_{x,L}\,d\rho,
$$
$$
 C_{d,L}=3(-1)^d\frac{(1+r)(r^{d-1}+r^{L-1-d})}{1+r^{L-1}},
 \qquad A_{x,L}=A_x\frac{1-r^L}{1+r^{L-1}}.
$$
Indeed the off-site Fourier sum per unit $\lambda$ is twice the real
part of $(e^{iq}-r^{L-1})/(1-re^{iq})$. Subtract its value at $\pi$
and divide by the density of $\rho$ to obtain the formula. These
finite kernels have removable endpoint limits. At $r=-1$ the two
kernels are $-6/(L-1)$ and $2L/(L-1)$ respectively. At $r=1$ they
are $6(-1)^d$ and $2L\,\mathbf1_{x=0}$.

## The spectral estimate at three momenta

Each row of `SAMPLES`, divided by $D_*=10^{10}$ (`UNIT`), gives a
sample $x_i$, a nonnegative weight $a_i$ and a positive interpolation
node $u_i$. The exact rows are

| $x_i$ | $a_i$ | $u_i$ |
| ---: | ---: | ---: |
| 0.0000000000 | 0.0015427232 | 0.2575000000 |
| 0.0009250000 | 0.0060358713 | 0.2972283457 |
| 0.0136500000 | 0.0169290934 | 0.6240585846 |

For each sample use the last ring mode $q_i$ in $[0,\pi]$ with
$X_i=1-\cos q_i\le x_i$. With $L_*=10^{40}$ we have
$y_i=\max(0,x_i-7/L_*)\le X_i$ by the mode spacing. Let
$R_*= (94/100)4K/(3h)$. From the susceptibility inequality above
and the tangent at $R_*$ to $s/(1+4y_i s)$ on $s\ge0$,
$$
 m_{-1}(q_i)\le\frac{m_{-1}(0)+4y_i R_*^2}{(1+4y_i R_*)^2}.
$$

For $u=u_i$ use the polynomial
$$
 P(z)=u+\frac{z-u^2}{2u}-\frac{(z-u^2)^2}{2u(u+V)^2}
       +\frac{(z-u^2)^2(z-V^2)}{2uV(u+V)^3}
       =A+B_*z+Cz^2+Dz^3 .
$$
It majorizes $\sqrt z$ for $z\ge0$. Indeed its values and derivatives
agree at $u^2,V^2$. At any other positive $z$ subtract a multiple of
$(s-u^2)^2(s-V^2)^2$ from $\sqrt s-P(s)$ so the result vanishes also at
$z$. Four applications of Rolle's theorem show the multiple is a fourth
derivative of the square root divided by $4!$, hence negative. Use
continuity at zero. Divide $P(\lambda^2)\ge\lambda$ by $\lambda>0$ and
integrate in the spectral measure of $v$ at $q_i$ to obtain
$$
 \widehat S(q_i)\le A m_{-1}(q_i)+B_* f(q_i)+C m_3(q_i)+D m_5(q_i).
$$
Here $A,B_*>0$. Set $w_i=A/(1+4y_iR_*)^2$ and
$z_3=-(2/t+h/t^2), z_5=1/t^2$. Substituting the tangent and (1),
the terms proportional to $k$ and the nonnegative constant are at most
$(k/K)U_i$, where
$$
 U_i=B_*\frac{2K(2-y_i)}3+
 w_i\left(4y_i R_*^2+(1+2h/t)\frac{4K}{3h}\right).
$$
The remaining terms are
$C m_3(q_i)+D m_5(q_i)+(w_i/h)\sum_{p=3,5} z_p m_p(0)$.
In particular the fifth moment enters with a positive coefficient.
The local operator below incorporates these terms with the opposite sign.

## Local forms for the odd moments

On an open interval of $n$ sites write $H_n=\sum_{i=0}^{n-2} h_{i,i+1}$
and $\mathcal L O=[H_n,O]$. For $p=3,5$, $b=(p-1)/2$, use
$Y_i^a=\mathcal L^b S_i^a$, $F_i^a=\mathcal L^{b+1} S_i^a$.
Define
$$
 Q_{n,p,d}=\frac{(-1)^d}{6}
 \sum_{|i-j|=d}\sum_{a=x,y,z}
 ((Y_i^a)^\dagger F_j^a+(F_j^a)^\dagger Y_i^a),
 \qquad
 M_{p,d}=R_6(Q_{p+1,p,d}-Q_{p,p,d}).
$$
The sum is over ordered pairs, including each diagonal once. Empty
sums are zero. Embed each open interval starting at site zero and let
$R_6$ average with reversal of all six labels. Then
$$
 m_p(q)=\sum_{d=0}^p \cos(dq)\langle M_{p,d}\rangle .
$$
To prove this, first use the full ring in $Y,F$. Commuting $H$
through to the ground vector gives $Y_i^a\Omega=(H-E_0)^bS_i^a\Omega$
and likewise for $F$. Average the three spin components by rotational
invariance and the two opposite waves by reflection. This gives the
displayed symmetrized products with cosine weights, summed over the
ring and divided by $L$. For each Cartesian component the product
sum is $(-1)^b[Y_i^a,F_j^a]$, since the two commutator orders have
opposite adjoint parity. Expand in individual bonds. A nonzero
nested commutator must grow a connected interval from its initial
site, and the two intervals must meet for the final commutator.
Thus each contributing pattern, including its original sites and
all bonds, spans $s\le p+1$ sites. Lift it to a line, which is
unambiguous at these lengths, with $d\le p$. Its expectation is
translation invariant and its multiplicity in an open chain is
$\max(0,n-s+1)$. The difference for $n=p+1,p$ counts it once,
as does the ring per site. Reversal preserves the expectation.

Each $\|M_{p,d}\|<10^{12}$. Indeed $\|H_n\|\le30$ and the commutator
norm costs at most 60 at each step. Each open form has at most 36
ordered pairs with norm bound $4\cdot60^p$ per pair after the
component sum. Twice this total suffices.

Put $T_d(\cos q)=\cos(dq)$, generated by $T_0=1,T_1(s)=s$ and
$T_{d+1}=2sT_d-T_{d-1}$. With $c_{i,3}=C,c_{i,5}=D$ for each row,
`filter_bounds()` computes
$$
 l_{p,d}= -\sum_i a_i\left(c_{i,p} T_d(1-x_i)+w_i z_p/h\right),
 \quad
 \bar l_{p,d}=\operatorname{trunc}(10^{24}l_{p,d})/10^{24},
 \quad
 M=\sum_{p=3,5}\sum_{d=0}^p \bar l_{p,d}M_{p,d}.
$$
The ten integers stored during this computation are reproducible from
the three sample rows by these formulas. The truncation is toward zero (`MOM` is $10^{24}$).
On $[-1,1]$, $|T'_d|\le d^2$ by the sine addition formula and
continuity. Since $|c_{i,p}|,a_i\le1$ and there are at most ten
rows, the total error from using $x_i$ and truncating is at most
$10\cdot10^{12}(10\cdot25\cdot7/L_*+10^{-24})<10^{-8}$.
Thus with $U_*=\sum_i a_i U_i$ we have proved
$$
 \sum_i a_i\widehat S(q_i)+\langle M\rangle
 \le (k/K)U_*+10^{-8}.                                  \tag{2}
$$

## The energy witness

Rotate one sublattice by $\pi$ about $y$. The new
bond is $h'=-S^zS^z-(S^+S^++S^-S^-)/2$, with the two factors acting
on different sites. Work on an open block of $m=10^8$ (`BLOCK`) spins.
The six lower triangles in `MPS` give five real symmetric integer
matrices $A_i$ and a positive definite boundary $R$, of order 98.
Put $w_i=\binom4i$, $B_i=\sqrt{w_i} A_i$, and $T(X)=\sum_i B_i X B_i$.
The trial density matrix is the Gram matrix of the arrays
$R^{1/2} B_{i_1}\cdots B_{i_m} R^{1/2}$ in the Hilbert-Schmidt inner
product, normalized by its trace. A density matrix suffices by averaging
pure-state Rayleigh quotients.

Let $Y=T(R)$, $l=\operatorname{Tr}(RY)/\operatorname{Tr}(R^2)>0$
and $\epsilon=10^{-18}$. The code checks
$(1-\epsilon)lR\preceq Y\preceq(1+\epsilon)lR$.
Since $T$ preserves positive order, the same comparison with powered
scalars holds after any number of steps. At an internal bond the two
environments are $T^a(R),T^b(R)$ with $a+b=m-2$, by symmetry of the
matrices. Both the local norm and the numerator for $6+h'\succeq0$
are bilinear and nonnegative for any two positive environments by the
same Gram construction. Thus the shifted expectation is at most its
two-site value for $R,R$ times
$((1+\epsilon)/(1-\epsilon))^{m-2}\le 1/(1-4m\epsilon)$,
by Bernoulli's inequality on the reciprocal.

For $P_{ij}=A_i A_j$, write
$[P,Q]=\operatorname{Tr}(P^T R Q R)$ in this paragraph only.
The two-site norm is $\sum w_i w_j[P_{ij},P_{ij}]$. For the numerator
multiply these terms by $6-(i-2)(j-2)$ and subtract
$$
 \sum_{i,j<4}w_iw_j(4-i)(4-j)[P_{ij},P_{i+1,j+1}].
$$
As a consistency check the norm also equals $\operatorname{Tr}(Y^2)$,
by cyclicity and symmetry of the matrices.
The two directions of each hop cancel the factor $1/2$, and
$w_{i+1}/w_i=(4-i)/(i+1)$ cancels the square roots.
Tile the ring with independent full blocks and arbitrary leftover spins.
At most $L/m+m$ bonds are outside block interiors. Each costs at most
10 after shifting. The strict rational comparison in `energy()` therefore
proves $E_0/L<-K$ for every indicated length.

## The six-site inequality

Let $e_* = \mathtt{EDGE}/D_*$, $b_* = \mathtt{FLOOR}/D_*$.
Here $e_*=-4.0821125120$ and $b_*=-0.3447766834$. The local operator is
$J=J_0+M$. The following list specifies $J_0$ in the order of the
integers `U`, each divided by $D_*$. A bond label $(i,j)$ denotes
$h_{ij}$. For a word $W$ use the product in written order,
$W^*$ for its reverse, $W_z$ for a shift of all site indices by $z$,
and $\mathop{\rm sym}W=(W+W^*)/2$. Apply $R_6$ to every term.

1. For $d=1,\ldots,5$ take $h_{i,i+d}$ for
   $0\le i<\lceil(6-d)/2\rceil$. These nine terms give distance sums
   $v_d$ of coefficients, in groups of sizes $3,2,2,1,1$.
2. The eleven patterns $(i,j,l,m)$ listed in `terms()` specify
   $W=h_{ij}h_{lm}$. Use $\mathop{\rm sym}(W_z-W)$ for
   $1\le z<\lceil(6-\max(i,j,l,m))/2\rceil$, in increasing order.
   This gives twelve terms.
3. Use $[H_6,[h_{12},h_{24}]]$.
4. Take the ten pairs $0\le i<j\le4$ in lexicographic order. For
   length two and then length three, enumerate words over these pairs
   lexicographically with repetition. Keep words with minimum site label zero,
   first pair at most last pair, and,
   for length three, sum of bond lengths at most four. For each take
   $\mathop{\rm sym}(W_z-W)$ for $z=1,\ldots,5-\max(\text{labels})$.
5. Enumerate length-three words the same way, now keeping minimum
   label zero, maximum at most three, first pair strictly below last
   pair, and sum of bond lengths at most five. Use
   $[H_6,W_1-W_1^*]$.

The last two groups together contain 224 terms, for 246 entries in
`U`. Some are redundant.
The translation differences have zero expectation. In each commutator
the inner operator is supported in sites 1 through 4. The omitted
bonds commute with it, so using the ring Hamiltonian in place of
$H_6$ leaves the operator unchanged. Its expectation vanishes in an
eigenvector, also after reversal. Therefore if $J-e_*I\succ0$,
then with $c_d=v_d-\mathbf1_{d=1}$,
$$
 \int\sum_{d=1}^5 c_d C_{d,L}\,d\rho+\langle M\rangle
 =\langle J\rangle+k\ge e_*+k.                        \tag{3}
$$

## Verifying the matrices

Every bond word is rotation invariant. The commutators with $H_n$
preserve vector transformation of the three spin components, so
contracting the component indices in the moment operators also gives
rotation invariance. Weight zero suffices by the ladder argument.
Scale the one-site basis vector $|p\rangle$ by $\sqrt{w_p}$. In this
basis $2h_{ij}$ on labels $p,q$ has diagonal $2(p-2)(q-2)$ and hopping
coefficients $(p+1)(5-q)$ and $(5-p)(q+1)$ for moves $(+1,-1)$ and
$(-1,+1)$ within range. The Gram matrix $W_6$ is diagonal with the
products of the six weights. All basis indices use six base-five digits.

The initial matrix in `cluster()` represents $32D_*(J_0-e_*I)$ in this
basis. For example a symmetrized word of length three, averaged with
its reflection, has multiplier $32/(4\cdot2^3)=1$ per word in doubled
bonds. The column absolute sum of each doubled bond is at most 40 since
the diagonal costs at most eight and each allowed hop at most sixteen.
The check summing absolute coefficients times $40$ to the word lengths
bounds all path products and partial accumulations below $2^{62}$.
The 2777 nonzero words including the identity give the bound
$12718218880390400$.

For the moment terms, `moment()` builds $Y,F$ using commutation with
$2H_n$, so their product has scale $2^p$. It works on all six sites
with the unused sites as spectators. For the $z$ component use weight
zero throughout. For the transverse contraction use $S^+$ from
weight zero to weight one with raising coefficient $p+1$ at label
$p<4$. The average of the raising and lowering contractions equals
the sum for $x,y$, by expanding $S^\pm=S^x\pm iS^y$. Spin inversion
on all six sites exchanges the two and fixes the $z$ contraction.
It reverses the lexicographic order of weight-zero states. Thus the
sum with the spin-inverted matrix counts twice the full component
sum after adding the results for $z$ and $+$. Taking the adjoint in
the scaled basis means transposing and multiplying by the target
weight divided by the source weight. The divisions are checked.
`multiply()` joins triples on the common index. Right operands are
sorted by row (the initial raising targets are increasing on their
domain and `nonzero` returns row order).

The code forms all ordered pairs at distance $d$, multiplies on the
left by $W_6$ and adds the transpose to symmetrize. Adding the spin
inverse and then the site reversal supplies another factor four
relative to the component sum and the reversal average. Including
the $1/6$ in $Q$, the scale for the returned Gram matrix is
$24\cdot 2^p$, with the signed cosine coefficients already supplied
as integers in units of `MOM`. To check fixed-width safety before
the Gram multiplication, $2H_n$ has column sum in absolute value at
most 200. Each commutation therefore costs at most 400, including
the two partial products. Both the initial operator and its adjoint
have column bound four, so the same reasoning applies to the adjoints.
The temporary numerator in the adjoint conversion costs at most
$4\cdot400^2\cdot6^6$. The ordered products for one distance sum to
at most $12\cdot16\cdot400^5<2^{63}$ in absolute column norm,
including partial sums. Before multiplying by weights and performing
the three additions the code checks the actual maximum times
$6^6\cdot8$. Larger coefficient and Gram operations use Python integers.

The combined matrix is exactly $24\cdot32\cdot10^{24} W_6(J-e_*I)$.
Its symmetry and both permutation symmetries are checked.

The two commuting permutations of basis states are site reversal and
$p\mapsto4-p$ at all sites. For each of their four sign characters
take one representative per orbit whose stabilizer has only positive
character. Sum its four images with those signs, retaining repetitions.
The resulting vectors are orthogonal across characters by symmetry
and within each character by disjoint orbits. Their total count is checked.
For each character, invariance under both generators makes the Gram
matrix of the quadratic form four times the representative rows of
the combined matrix applied to the signed sums. This is
the block tested in the code, up to the positive factor four.

All tests in `positive()` use Python integers. For a symmetric $n$ by $n$
input $A$, start with $(n^2+1)A-n^2I$. Eliminate the first pivot $p>0$
by subtracting $\lfloor vv^T/p\rfloor$ entrywise from the trailing
block, where $v$ is the rest of the pivot column. The difference from
the exact Schur complement has each entry of absolute value below one,
hence norm at most $n$. Viewed in the matrix before this elimination
the perturbation acts only on the trailing block, with the pivot and
its column fixed. Reversing the eliminations thus lifts every error
by zero padding alone. Positive pivots prove positivity of the starting
matrix plus a symmetric error of norm at most $n^2$, proving $A\succ0$.

## Combining the bounds

Let $(x_i,a_i)$ be the first two columns of `SAMPLES` divided by $D_*$.
The polynomial test in `scalar()` proves for $-1\le r<1$
$$
 \sum_i a_i A_{x_i}(r)\ \ge\ b_*+\sum_d c_d C_d(r).       \tag{4}
$$
For $x_i=0$ use $4/(1-r)$. For positive samples the denominators
$1-2(1-x_i)r+r^2$ are strictly positive. The code clears them iteratively,
including the factor $1-r$. To check the resulting polynomial $p$ of
degree at most $n$, the coefficients of
$(1+t)^n p((t-1)/(t+1))$ divided by $\binom nj$ are its Bernstein
coefficients on $[-1,1]$. Multiplication by $n!$ clears the divisions.
When signs are inconclusive the program bisects, allowing at most
40 levels before rejecting an unresolved interval. Repeated adjacent
averages give the Bernstein coefficients on the two halves by the
binomial theorem (the left and right edges of the averaging triangle).
Bit shifts supply the common factor $2^n$ at each subdivision. The
check succeeds only if each leaf has nonnegative coefficients, sufficient
because the Bernstein basis functions are nonnegative.

For each $x_i$ choose the last ring mode in $[0,\pi]$ with
$X_i=1-\cos q_i\le x_i$. Then $X_i\ge\max(0,x_i-7/L)$ by the mesh size.
$A_x$ is nonincreasing in $x$ (the derivative has numerator
$-2(1-r)(1+r)^2$), so the left side of (4) cannot decrease on moving to
$X_i$. We now bound the finite-ring corrections uniformly.

* $|C_{d,L}-C_d|\le 12d/(L-d)$.
  After removing the sign and the factor 3, the difference is
  $(1+r)r^{L-1-d}(1-r^{2d-1})/(1+r^{L-1})$.
  For $r\ge0$ use $1-r^{2d-1}\le2d(1-r)$ and
  $(L-d)r^{L-1-d}(1-r)\le1$.
  For $r=-s<0$ cancel $1-s$ against $1-s^{L-1}$ and use
  $\sum_{j=0}^{L-2}s^j\ge(L-d)s^{L-1-d}$ and
  $1+s^{2d-1}\le2$. Both estimates extend to the endpoints.
* For $r\le0$ the multiplier in $A_{x,L}$ is at least one. For
  $0\le r\le1-10^{-5}$ it is at least $1-200000/L$, since
  $Lr^{L-1}(1-r)\le1$. The absolute value of the right side of (4)
  is at most $|b_*|+6\sum|c_d|\le100$. Thus multiplying (4) by the
  lower factor, using nonnegativity of the left side, loses at most
  $200000\cdot100/L$.
* For $r\ge1-10^{-5}$,
  $A_{0,L}=4\sum_{j=0}^{L-1}r^j/(1+r^{L-1})\ge100000$.
  Indeed the first 100000 terms sum to at least 50000 by
  $r^j\ge1-j/100000$. The zero sample alone covers 100, which
  also bounds $b_*+\sum c_d C_{d,L}$ since $|C_{d,L}|\le6$
  (for negative $r$ use $1+r^{L-1}\ge1+r$).

The total loss in this step is below $10^{-8}$ as checked using $6\sum|c_d|\le100$.
Integrating (4) with these corrections and adding $\langle M\rangle$
to both sides gives by (3)
$$
 \sum_i a_i\widehat S(q_i)+\langle M\rangle
 \ge b_*+e_*+k-10^{-8}.
$$
But `filter_bounds()` verifies exactly that
$$
 U_*<K+b_*+e_*-2\cdot10^{-8},\qquad U_*<K.
$$
For example, $U_*<0.334314357$ while $K+b_*+e_*=0.3343208046$.
The upper bound in (2) is strictly smaller already at $K$ and grows
more slowly in $k$. This contradicts (1). Thus the stated trial
vector has energy strictly below $g$ above the ground on every
indicated ring. Taking the even liminf proves the closed enclosure.

## Reproduction

Run `python -I run.py` with Python 3.12 and NumPy 2.2.6. All witness
data are embedded. A numerical search optimized the symmetric matrix
product state and the local operator in total-spin sectors. The verifier
needs no optimizer, floating-point eigensolver, network or input files.
