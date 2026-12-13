# A two-sided estimate by exponential moments on transverse arcs

The enclosure is [0.9029, 0.9079] in natural logarithms per unit time.
The proof uses the classical singular-hyperbolic attractor and physical basin
in the problem statement. All quantitative return estimates are recomputed.
No data from a different enclosure or from a measured invariant distribution
are inputs. The two tests use opposite exponential tilts of the same change
of variables on curves.

Run `python -I run.py` with the catalogue environment. The last line is the
claim. Earlier output identifies the saddle test, chart count and largest
ratios in two componentwise inequalities. A failure aborts the calculation.
Allow four minutes on one core. The program runs in one process and
sets the numerical library thread counts before importing NumPy.

## 1. What has to be bounded

Write V for the given Lorenz vector field, beta = 8/3. Use the peak section
x = y with x positive and z > 27. Reflect both horizontal coordinates when
the new peak is negative. This symmetry commutes with the flow and acts by
an isometry. We select a smooth return on each side of the stable cut.
It need not be a first return. This freedom matters because we use elapsed
flow time throughout.

There are two labelled copies of a strip. On copy j use coordinates

    (a,w) -> (a,a,h_j(a)+w),     9.35 <= a <= 19.855,    |w| <= W(a).

The polynomials h are F and G in the code, in increasing powers of
(a-14.65)/5.15. Polynomial coefficients and the two normalization constants
denote the binary64 numbers in the file. W and S are the linear interpolants
of the last two columns of bands, with W multiplied by 1e-6. Use the label
even where the physical strips overlap. The output label i is 0 on a
positive return, 1 on a reflected return. Write (X,Z) for the new coordinates
including subtraction of h_i in Z. Let T be the elapsed time. All section
transversality factors a(z-27) are between 9 and 340 by geometry().

Here are the properties used below, with their verification in Sections 4-7.

1. The map takes both strips into their interiors except at the cut, and
   T > 0.57. Each Lipschitz graph with |dw/da| <= 1 meets the cut at most once.
   Its surviving parts are graphs, strictly increasing in X on branch 0
   and decreasing on branch 1. Output slopes have modulus below 1.
2. For the narrower cone |dw/da| <= S(a), the image slope has modulus
   at most S(X). The horizontal expansion D = |dX/da| along the graph
   exceeds 1.04. These estimates apply to subarcs, including arcs with
   no prescribed past. Piecewise smooth graphs and Lipschitz graphs are
   allowed by the chain rule almost everywhere on compact regular subarcs.
3. The computation encloses D from below and T on each regular subcell.
   On the central passage it uses an analytic inequality coupling the two.
   It does not impose an upper bound on the time spent near the equilibrium.

The area multiplier of a section map in these coordinates has modulus

    exp(-41 T/3) a(z-27) / [X(z_return-27)] < 0.017.

Indeed, append the velocity to two tangent vectors and use the divergence.
The multiples of the velocity introduced by the variable hitting time drop
out. The same argument applies across a reflection. Thus along an infinite
regular itinerary there is also a contracting direction. In a basis with
first vector an iterated narrow cone vector normalized horizontally and
second vector vertical, each matrix is triangular with entries A,B,0,C
in row order. Here |A| > 1.04, |C| < 0.017/1.04. The ratio |B/A| is
uniformly bounded by the wide cone test (apply the horizontal functional to
both extreme slopes and use S <= 0.24). Solving for the first coordinate
of a vector (u,1) backwards gives u = (C/A)u_next - B/A. This is a uniform
contraction on bounded sequences. Its bounded solution gives a stable line
with exponential contraction. The next argument works directly with arcs
and needs no regularity estimate for a quotient foliation.

## 2. The moment inequality

For a fixed tilt s and endpoint L put

    K = D^(s-1) exp(-s L T).

Use s = -1/8 at the lower endpoint and +1/8 at the upper. For either
choice, take a positive step function f_j on each strip, constant in w,
on 450000 equal horizontal intervals. At each target interval I on copy i
the calculation proves

    sum over j of (upper bound on K) times
                   (maximum f_j on possible source intervals)
        <= theta f_i(I),                         theta < 1.             (1)

For each j the bounds include every indicated move from j to i whose
output lies in an enlargement of I. Only one maximum per input label is
needed. This is a statement about inverse histories on curves, explained
next. In particular one cannot use an unqualified bound on a projected
one-dimensional density.

Fix a starting narrow graph and an iteration count n. Apart from finitely
many cuts, each itinerary gives at most one subarc and its final horizontal
projection is injective. Fix a final horizontal value and label, and consider
all the prehistories on that graph. Group them backwards by successive
labels. At a node the entire future label sequence is fixed. Any two
current points there satisfy

    |a-a'| <= |w-w'|.

Otherwise join them by the line in (a,w), clamped to [-W,W]. This is a
wide graph since W is 0.001-Lipschitz. The ends have the same next label,
so the joining arc stays on one branch. Its image is a wide graph with
distinct horizontal endpoints. Repeat to contradict equality of final
abscissae. At the final level the assertion is immediate. Consequently
all abscissae at this node lie within 2 W(a)/(1-0.001) of any one of
them. If that representative belongs to I of length H and center c, the
radius 2.02 W(c) + 0.51 H about c suffices.

Inductively the sum of products of K over all pasts of length k below a
node is at most theta^k f_i(I)/min f. For k=0 there is just one history
on the initial graph. For the induction step choose one representative
at each child. Bound the last K on the whole child and apply (1). This
explains why widths need only be charged locally, with no assumption of
independent successive branches.

Now integrate over the final horizontal variable and sum over both labels.
The ordinary change of variables on each subarc cancels one power of D.
With D_n the product and T_n the sum, we obtain

    integral exp(s (log D_n - L T_n)) da
       <= 2 (19.855-9.35) theta^n max f / min f.

One can exhaust open branches by compact subintervals in this identity.
The exceptional set of all finite cuts is countable on a graph. Summability
implies that almost surely only finitely many violations of the chosen
inequality occur. Applying both tests gives the asserted bounds on the
liminf and limsup of log D_n / T_n.

## 3. Which flow exponent this bounds

We use the problem's qualitative premise of the singular-hyperbolic
Lorenz attractor containing the origin, with its physical measure and
full-volume ergodic basin in the attracting neighborhood. For background
on the basin theorem see Araújo, Pacifico, Pujals and Viana,
[Singular-hyperbolic attractors are chaotic](https://arxiv.org/abs/math/0511352).
No numerical return estimates from that theory enter the verifier.

The positive unstable separatrix of the origin is in the attractor by
backward convergence and trapping. It reaches the outgoing section of
Section 6 and hence the interior of a peak strip. Thus some open patch
of that strip lies in the topological basin. Almost every point there is
generic for the physical measure by the flow box theorem, since genericity
is unchanged by time translation. Apply Section 2 to two families
of parallel lines in strip coordinates, of slopes 0 and 0.00001, both
strictly inside every narrow cone. Restrict to a rectangle in this patch. Fubini gives both conclusions at the same
generic points. These two independent vectors bound the norm of the
section differential from above by a fixed constant times the larger
product, and each product bounds it from below up to a fixed factor.
The section charts and their inverses have bounded derivatives.

For completeness, the connection to the physical exponent can be made
without a formula for derivatives of the roof near the cut. On the attractor
the splitting into the stable line and the two-dimensional center-unstable
plane gives a dominated top line in the second exterior power, the area
line of that plane. The velocity lies in the plane since it is bounded
in backward time and the stable projection would grow backwards. Its
exponent is zero almost surely by recurrence and boundedness, the measure
giving zero mass to equilibria. The area exponent is therefore lambda_1. Equivalently
the integral of the instantaneous logarithmic area growth on this line
is lambda_1, by additivity. The growth rate is the trace of the derivative
of V restricted by orthogonal projection onto the plane.

Here are details of using this on basin points. Extend the two complementary
exterior subbundles continuously to a neighborhood, for example by extending
their projection matrices and taking the nearby spectral projections.
For a sufficiently large fixed time step the ratio of the complementary
norm to the line expansion on the attractor is below 1/4 by domination.
Near the attractor a cone of aperture 1 in these coordinates maps inside
itself, and its slope after a step is at most half its old slope plus a
quantity tending to zero with distance to the attractor. This follows
by writing the four blocks, whose off-diagonal blocks vanish on the set.
Thus along an approaching orbit any such initial direction converges
to the area line, also between steps by continuity on bounded times.
Its time-averaged logarithmic growth tends to lambda_1 by genericity
applied to a continuous extension of the instantaneous rate. A basis inside
the cone gives the same upper estimate on the whole exterior norm.

At late section visits velocity has norm bounded away from zero. A wedge
of velocity with a unit section vector can be chosen in that cone,
by transversality and the inclusion of velocity in the limiting plane
on the attractor. Its image is exactly the wedge of the new velocity
with the section differential of that vector, since the time derivative
term disappears. Uniform transversality makes wedge norm and section
norm comparable at both ends. Starting at any sufficiently late visit
only removes a fixed invertible prefix. Consequently the section norm
has logarithmic growth lambda_1 per elapsed time along these returns.
This proves the reduction even for selected returns and unbounded roofs.

## 4. Local analytic enclosures

The following details describe how to audit the program. All bounds on
analytic functions here are uniform on the closed complex unit bidisc
in parameters u,v. Spatial polynomials retain the downward closed set
ix (total degree at most three, plus u^4). The norm of a polynomial
used for majorization is the sum of absolute coefficients. Products
discarding the other monomials are mul. The sum of absolute products
discarded is miss. For the three coordinates together use Euclidean
norm after multiplying the first coordinate by 1.5.

In a regular box the input is a = x + d u, w = vscale v. Here vscale
is called v in integrate. The vertical center is evaluated by tmval,
using Horner multiplication. Each dropped part contributes miss, and
the preceding scalar error is multiplied by the argument norm. Adding
the independent vertical variable is exact since the initial graph only
contains u. The actual patch uses |u| <= 0.54, |v| <= 1/1.96. For a
uniform error E, Cauchy's estimate along a complex line bounds directional
derivative error by 2.25 E times the maximum absolute component of the
parameter direction. The constant exceeds 1/0.46. The same rule holds
for the entrance and exit patches.

### Time stepping

Treat the computed time polynomial p as a proposed solution on
0 <= b <= 1 of p' = h V(p). The coefficient recurrence in step divides
each coefficient of h V by the new time degree. This is an a posteriori
defect proof. There is no assumption of convergence of an infinite
time series at the step length. In exact arithmetic the residual consists
of the following terms.

* In time degrees at least n, the linear terms use only the top coefficient.
  For quadratics the reversed cumulative sum counts exactly all pairs of
  degrees adding to at least n. The resulting vector majorant is multiplied
  by b^n, giving the integral factor 1/(n+1).
* In the omitted spatial degrees sum the omitted products of the time
  coefficient norms. Counting a term again only increases the bound.

For real positive time steps the upper logarithmic norm of the complex
Jacobian, in the stated scaling, is bounded by

    (-11 + sqrt(81 + |15+(28-z)/1.5|^2 + |y/1.5|^2))/2 + |Im x|.

Indeed use the Hermitian part, replace the third diagonal by -1, and
separate the imaginary yz coupling. The center's pure time coefficients
are real. The triangle bounds in L cover the other coefficients. The
addition 0.02 covers perturbations of weighted norm up to 0.005, since
the change is at most (|dy|+|dz|)/3 + |dx|. Consequently the error at
any point of the step is bounded by the initial error plus the integrated
defect, all multiplied by exp(max(0,L) h). Acceptance below 0.005 closes
the estimate by the first-exit argument. Boundedness gives continuation
and holomorphic dependence on the bidisc.

### Finding the section

guess only selects the step size. The final correction d(u,v) is another
arbitrary predictor. shift repeats the defect argument for the equation
p' = d V(p). In addition to multiplying the previous two residual bounds
by the norm of d, include the missed products with d itself. The code
checks coordinate majorants 22,26,48 and closes an error tube of radius
0.001. A Lipschitz constant 120 suffices by the scaled Jacobian Frobenius
norm, even for complex time. No accuracy assumption about the predictor
iterations is needed.

For a peak let g = y-x, so g' = x(27-z)-11g. At the corrected point
|g| <= gap, using sqrt(1+1/1.5^2) < 1.21. Write X0,Z0 for the constant
terms there and R = |X0(27-Z0)|. On the additional complex time disc
of radius tt = 1.2 gap/R the changes in x,z,g are respectively below
0.001, 0.012, 0.016. These follow by integrating the equations inside
those bounds (tt < 0.00002, |x| < 20.11, |z| < 45.27, |g| < 0.03).
Thus delta bounds |g' - X0(27-Z0)| and is below 0.16 R. Since
1.2(1-0.16)>1, Rouché's theorem gives one simple zero in the disc.
This root depends holomorphically on parameters and is real for real
parameters. Integrate x'=10g back from the zero using |g'| < 1500.
This justifies the quadratic term in ex. In ez the allowance of 7
bounds the variation of xy-beta z from X0^2-beta Z0, by the same
box and |x-X0| <= 0.101, |z-Z0| <= 0.262.

For entrance at z=8 the test instead uses radius gap/20. In the
resulting time disc of radius below 0.00001 the variation of z' from
-64/3 is less than 1, and |x'|, |y'| are below 4. Use the same
simple-zero argument. The reported time error includes multiplying
the binary step by the number of steps and adding the correction.

## 5. The ordinary branches

Each h is evaluated again at the polynomial X for the absolute peak.
The separate Horner bound derivative encloses the derivative of h
on the complex disc around the constant coefficient, including the
error in X. It propagates center and radius for the derivative
polynomial and proves |h'| < 2. Hence the additional vertical error
2 ex. For the offset Z let zrad be the sum of all nonconstant absolute
coefficients plus its error. Its horizontal directional derivative on
the narrow cone is at most

    2.25 zrad max(1/d, S/vscale).

This follows by subtracting the constant polynomial before applying
Cauchy. partial sums the absolute differentiated coefficients. Removing
the non-leading terms from the magnitude of the leading horizontal
coefficient gives the lower bound A on |X_a|. B bounds |X_w| from
above. The test checks the sign, A > 1.05, B < 0.36 A, A-B S > 1.04
and the returned slope and thickness against the smallest allowed
values on the entire image. The linear interpolants attain extrema
at endpoints or knots. The checks use slack 0.001 in the two ratios.
For the wide cone the horizontal sign is unchanged. The difference
between the resulting slope and that at input slope zero is at most
0.017/(0.64 A^2), by the two-by-two determinant identity.

The centers C0 are merely choices for a split. On each side cover
checks overlapping coverage from distance 0.00011 to the strip boundary
even with the shrunken radius 0.539 d. The inner half-width of
the band is cut, and the exact split centers are the binary64 numbers
in C0. Neighboring return times differ
by less than 0.0035 on overlaps. These hits coincide. In fact from
a peak in the verified range 9.35 < |x| < 19.855, 28 < z < 44,
there is no second peak for 0.0035 time units. Reflect to x positive.
Until g can vanish again, x decreases and remains positive, y stays
positive, and z >= 28 exp(-beta 0.0035) > 27. For instance z <= 46
and y >= 7 follow at once by integration while 0 < y <= x <= 20.
Then g' + 11g = x(27-z) keeps g negative. This also applies to
overlapping outgoing charts. No global search for a first return
is used.

## 6. The unbounded passage

For |a-C0[j]| <= 0.00011, incoming takes the whole band to z=8 in
time between 0.660 and 0.662. Use x,y for the resulting coordinates.
The tests give |x| < 0.0032, |y-1.9x| < 0.0026. Along a wide graph,
x decreases with derivative of modulus at least 15.52-4.72, and the
derivative of y-1.9x has modulus below 0.3. In this band S <= 0.000019
so the narrow graph has |dx/da| > 15.51.

### Staying in the box until |x|=1

Let P(x,z) be the odd-in-x rational polynomial constructed in surface.
Its construction is immaterial once the coefficient tests pass. On
|x| <= 1 and 0 <= z <= 8.1 they bound

    R = 28x - xz - P - 10(P-x)P_x - (xP-beta z)P_z

in modulus by 0.0005, by summing absolute coefficients weighted by
8.1 to the z degree. The other tests give P_x > 1.89,
1.89 <= P/x <= 2.19, |P_z| < 0.06. At entry |y-P| < 0.0027
by the linear coefficient test at z=8 and the cubic and higher terms
(bounded by 0.29 |x|^3). With e=y-P we have exactly

    e' = R - (1 + 10 P_x + x P_z)e,
    |e(t)| <= 0.0027 exp(-19t) + 0.000027.

The following identity is useful both for continuation and for retaining
the dependence of expansion on the exit point. Put b = 8/3. Then

    z(t) = x(t)^2/20 + (8-x(0)^2/20) exp(-bt)
           + (13/15) integral_0^t exp(-b(t-u)) x(u)^2 du.             (2)

Once |x| reaches 0.005 it grows at logarithmic rate at least 8.3,
by the bound on e. Thus up to exit the integrals of |x| and x^2 are
at most 0.005t+1/8.3 and 0.000025t+1/16.6 respectively. In (2) use
0.000025/b for the early part of the convolution. Also

    |x(t)| <= (0.0032 + 0.027/30.9 + 0.00027/11.9) exp(11.9t)
           < 0.00411 exp(11.9t).

For t <= 0.01 this keeps |x| below 0.005. For t >= 0.01 use
0.05 + 8 exp(-0.01b) + (13/15)(0.000025/b + 1/16.6) < 8.1.
These estimates close the box by continuity. At an exit time t we have
t > 0.46, z < 2.65, |e| < 0.000028. Also, in the last 0.2 units of
time the reverse estimate from |x|' <= 11.9 |x| + 0.028 gives

    |x(t-u)| >= exp(-11.9u) - 0.028/11.9 >= 0.97 exp(-11.9u).

Its contribution to the convolution including the factor 13/15 exceeds
0.0306 by integration. Hence

    z_exit >= 0.0805 + 7.99 exp(-bt).                                 (3)

The same polynomial estimate applies to the positive unstable separatrix.
Start arbitrarily far back where x,y,z tend to zero, x is increasing,
and y/x tends to the unstable eigenvector ratio (9+sqrt(1201))/20.
In the limit the homogeneous error term vanishes. Equation (2) with
lower limit minus infinity and no homogeneous term keeps z between
0 and 0.05+(13/15)/b. To see that the orbit actually exits, y/x
satisfies r'=28-z+9r-10r^2, pointing inward at 1.8 and 2.3 in this
range. Thus x grows at least as exp(8t) until exit. This puts the
separatrix in the same outgoing charts.

### The cut and the expansion through the saddle

Exit is transverse and each sign of exit is open. Along a wide graph
there is at most one non-exiter. Indeed at entrance the ratios of
differences dy/dx and dz/dx for two points lie in [1.7,2.4] and
[-1,1] respectively. The difference solves the variational equation
at the midpoint, exactly, since V is quadratic. Calling the ratios
r,q and using midpoint coordinates gives

    r' = 28-z+9r-10r^2-xq,
    q' = y+xr-(b+10(r-1))q.

The indicated rectangle is strictly inward pointing for |x|<=1,
|y|<=2.20, 0<=z<=8.1. The first difference then grows at rate
at least 7, impossible for two non-exiters. A wide arc can be
extended with horizontal continuation clamped to the strip boundaries.
The two edges of the central band have opposite exit signs as checked
below. This proves the one-cut assertion, including the order of the
two branches, by continuity and connectedness.

For derivatives of the exit, form the normal n = tangent cross V,
where tangent initially differentiates the entrance point with respect
to a. Adding a multiple of V leaves n unchanged. Write n=B(-r,1,q).
Here B initially equals -V_z dx/da. The incoming slope bounds give
1.87 < r < 1.93 and |q| < 0.06 (use
q=(V_y-r V_x)/(-V_z) at entry). The exterior variational equation
n'=(tr(DV) I - DV transposed)n gives

    B'/B = 10r-38/3-xq,
    r' = 28-z+9r-10r^2 + (y+rx)q,
    q' = x-(11+B'/B)q.

The region 2.172-0.038z <= r <= 2.21, |q| <= 0.06 is invariant.
At the lower boundary subtract 0.06(2.20+r) and
0.038(bz+2.20) from 28-z+9r-10r^2. The result is concave in z
and positive at 0 and 8.1. The upper boundary is immediate. For q,
use (11+10(2.172-0.038 times 8.1)-38/3-0.06) times 0.06 > 1.

Integrating (2) yields

    integral z <= 3(1-exp(-bt)) + (0.05 + 13/(15b))(0.000025t + 1/16.6).
    log |B(t)/B(0)| >= 9.04t - 1.18 + 1.13 exp(-bt).

The second line follows from the first and the integral of |x|,
using B'/B >= 21.72-38/3-0.38z-0.06|x|. At |x|=1 the magnitude
of dz_exit/da is |B/V_x|, with |V_x| < 11.93. The outgoing slope
|dy/dz| is |q|, also after reflection. The code covers 0 <= z <= 2.65
on x=1 by charts at spacing 2.65/299 with horizontal radius
0.54 times 0.012, centered vertically at P(1,z), with vertical
radius 0.54 times 0.00009. Its derivative in z has modulus below
0.04 for P(1,z), so the needed offset slope is below 0.105.
The outgoing checks show the peak abscissa decreases with derivative
of modulus greater than 0.275, with both output strips and cones
valid. Therefore on the positive branch X increases with a, and
on the negative branch it decreases. With |V_z| > 21.31 at entry
and 21.31 times 15.51 times 0.275 divided by 11.93 greater than
7.5, the narrow cone satisfies

    D >= 7.5 exp(9.04t - 1.18 + 1.13 exp(-bt)),
    t + 0.95 <= T <= t + 1.01.                                        (4)

### Joining the two validations

bridge independently encloses both edge trajectories including the
full input thickness. The sample times from 0.65 to 1.26 have
|x|<0.952, at 1.264 it is below 0.98 and at 1.268 it exceeds 1
with the predicted sign. A first exit after entrance could not be
missed between samples. For 0.011 time after exit, reflecting if
necessary, x is increasing. Indeed y starts between 1.88 and 2.20,
z between 0 and 2.65. In the box 1<=x<=1.3, 1.8<=y<=2.7,
0<=z<=3 we have 0<x'<=17, 0<y'<37 and z'<=3.51, with the
lower faces inward. Thus the first exit occurs between 1.264 and
1.268 (time rounding below 1e-12 is immaterial). The outgoing
duration lies between 0.306 and 0.321. The ordinary hit at the
join lies between 1.579 and 1.583, with X > 19.369.
These peaks coincide by the same separation argument as in Section 5
over 0.014 time units for peaks with z > 40, |x| > 19. The
ordinary peak is in this range by geometry(), which also tests
the strip heights for a >= 19. For forward
separation one may use y >= 19 - 0.014(20 times 22 + 20) > 12,
z <= 44 + 400 times 0.014 < 50, and z >= 40 exp(-0.014b).
The selected return therefore glues smoothly by transversality.
On the central band, monotonicity on constant-w lines up to the
edges gives X > 19.369 everywhere on both returning branches.

## 7. From boxes to the componentwise test

In sample use subintervals in u covering [-0.54,0.54], with center
u0 and half-width h. Write r = W/vscale. For X and the time polynomial
the center is the value at (u0,0), and the radius is h U + r V plus
the analytic error, where U,V are the two absolute derivative sums.
For the lower bound on D take the absolute value of the horizontal
polynomial derivative at the center, subtract the sum of the following
errors in parameter units, then divide by d.

* The horizontal second derivative sum times h.
* Each mixed coefficient in the first derivative times r.
* The Cauchy bound on the derivative of the analytic remainder.

Finally subtract S times the upper bound on |X_w|. Thus K is bounded
by weight using the respective upper or lower time endpoint. The pitch
of the subdivisions is only a speed and accuracy choice.

In the central band group possible output values by intervals of radius
0.00051 at spacing 0.0005 starting at 19.368. From outgoing we know
X + 0.28 z_exit < 19.851, so (3) gives

    7.99 exp(-bt) <= (19.82846 - X)/0.28.

tail_weights starts with a lower bound 0.45999 and increases it only
if the lower exponential estimate at the trial time exceeds the relaxed
right hand side for that whole group. Substitute the final lower time
in (4) and in the corresponding linear bound on T. This gives an upper
bound on K even for the negative tilt. Indeed the log of the expansion
bound has derivative at least 9.04 - 1.13b > 6, so the combined bound
decreases in t for both signs. No singular values are assigned to a
finite last time bin. All source intervals meeting the central band
are allowed for every such output group.

For each target cell and each predecessor label, lookup sorts the
subcells by proposed output center, using a prefix maximum of right ends
and suffix minimum of left ends. Every possible contributor lies between
the two binary searches, including ties. Taking maxima over the entire
span can only increase the result. rm computes inclusive range maxima
by doubling. At length k it already covers the first k entries and adds
a block of length k starting at min(left+k,right-k+1) if needed. The
hull of the input intervals is rounded outwards before assigning source
indices. An empty span has coefficient zero.

Each iteration in power proposes a positive vector by rescaling the
last image. The mean and all earlier iterates can be arbitrary. Only
a successful direct comparison using that vector matters. We require
the sum in (1), even with a positive floor added, below (1-1e-7) f
in floating point. We may use theta = 1-5e-8 after rounding.

## 8. Arithmetic and implementation bounds

The reference arithmetic is IEEE binary64 round to nearest, including
NumPy elementary array operations and sums of products. No assumption
on a transcendental library's accuracy enters the inequalities. The
program uses numerical predictors only to choose meshes, polynomials
or test vectors. The integer and rational parts use Python integers and
Fraction. Decimal endpoints are exact. For the estimates below take
unit roundoff u0 = 2^-53. Along a path of k elementary operations the
usual absolute majorant factor is gamma(k) = k u0/(1-k u0). This
follows by expanding a sum of products and bounding the accumulated
multiplicative factors on each summand. It permits reassociation of
the short dot products and single-rounding fused multiply-add. In
particular we bound cancellation by absolute inputs, never by relative
accuracy of a small difference.

### Polynomial arithmetic

* For step, regard every stored coefficient as exact when computing the
  residual. In a recurrence row each convolution dot has at most 20
  pairs, followed by multiplication by a step factor and at most 6
  accumulations (the largest retained spatial product list has length
  6). Allow 64 operations along any summand, including the divisions
  and the representation of beta. Multiplying the computed coefficient
  back by its exact degree cancels the integration divisor. On summing
  absolute residuals over degrees the componentwise majorant before
  rounding is h times (10(U+V),28U+V+UW,3W+UV), where U,V,W here are
  sums of all absolute time and space coefficients. gamma(64) < 8e-15.
  The allowance 1.6e-14 in ro covers this. Summing the 21 terms at the
  endpoint costs at most gamma(21) times the vector of absolute sums,
  covered by 6e-15. Applying the exponential factor to the latter as
  well is conservative.
* For shift allow 80 operations along a summand, including the additional
  spatial product. Use the checked absolute coordinate sums 22,26,48
  and time norm 0.006. The preceding residual majorant times gamma(80)
  plus gamma(10) times the endpoint majorant is below 1e-12. The
  program adds 1e-11.
* For tmval the normalized argument error in coefficient sum is below
  5e-16 (the difference and division operate on the constant term,
  the remaining terms only undergo division). At each Horner step
  the norm of the retained product has rounding error at most
  gamma(8) times the product of norms, plus the constant addition.
  To check the resulting total, for either strip polynomial or the
  scaled exit polynomial, the absolute coefficient polynomial and
  its derivative at 1.0501 are bounded by 66 and 376. At 0.2001
  they are bounded by 38 and 8.1. These bounds follow by direct
  positive summation of the listed coefficients. Charging 3e-15
  per multiplication times the derivative bound and 4e-16 times
  the value bound gives less than the 3e-12 and 1e-13 used.
  The omitted-product recurrence has the separate factor 1.000001
  for accumulation and argument rounding (equivalently propagate
  the error with the rounded argument first, then compare the full
  polynomials at the two arguments). The scaled rational exit
  coefficients incur less than 1e-14 in value from conversion.
  For derivative the same Horner estimate, with degree at most 24,
  bounds center and radius errors by 1e-8, against a gap of 0.01
  before division by 5.15.
* In the defect majorants all sums of absolute terms have fewer
  than 1000 operations along a path including the reductions, reversed
  partial sums, products and final additions. Their relative losses
  are below 3e-13, covered by 1+1e-11 in step and the larger factors
  in shift. The logarithmic norm uses coordinate sums below 100.
  Even 1e-9 absolute error fits inside the unused part of 0.02.
  The factors for positive bounds cover subnormal rounding as well
  with the additive terms shown in the code. More explicitly, allowing
  even 1e-300 absolute error per underflow, in one local residual
  calculation fewer than a million operations on coefficients of
  modulus at most 100, with at most three factors per product,
  lose less than 1e-280 before norms. Squared norms can use 1e-140
  absolute slack after taking a root. No long-time stability of a
  floating-point orbit is presumed.

### Remaining comparisons

* root accepts a nonnegative square-root estimate only after the
  squared comparison, with 1e-13 relative margin and a floor 1e-60.
  For weights, three such roots are followed by an upper check on
  the eighth power with 2e-11 relative allowance. The reciprocal
  case uses 1+1e-10 in the numerator. The degree-18 exponential
  polynomial in expo has tail below 5e-12 on [0,2], by the first
  omitted term and a geometric ratio of 0.1. Its evaluation costs
  at most gamma(60) times exp(2). lowexp divides by 32, uses the
  same polynomial on [-1,1], then squares five times. Before squaring
  the absolute error is below 3e-14 including the tail, hence below
  9e-14 relatively. After squaring it is below 4e-12 relatively.
  This justifies the respective additions and downward multipliers.
  In (4) exponents evaluated for the trial lower times are below
  30 in modulus. The 1e-9 trial gap, 1e-10 relative reduction of
  dw and separate 1e-10 final increase of weight cover arithmetic
  on the arguments, including endpoint conversion (absolute error
  below 1e-13 in the arguments). No evaluation of log is needed.
* In the event tests one can increase each bound on a positive
  scalar expression by a relative 1e-12 and each position by
  1e-13 for the elementary operations following shift. In particular
  the sum forming gap has no cancellation after taking absolute
  values. Subtracting the two nearly equal coordinates has error
  proportional to their difference. The factor 1.21 exceeds
  sqrt(13)/3 by more than 0.008. For the entry gap use that
  |z' + 64/3| < 0.1. For the peak root even 1.1999/(1+1e-12)
  times (1-0.1601) exceeds 1. The factors 0.67, 10000 and 7 in
  the return errors have slack (2/3, 7500 and 6 suffice), in
  addition to the absolute 1e-13 position pads. In Z the final
  subtraction costs below 2e-14 in coefficient sum. The error of
  adding the time constant is below 1e-15. In the cone comparisons
  the 2.25 factor can absorb relative errors of 1e-10 over Cauchy's
  factor. The sums for the polynomial partials use at most 11
  terms. In A and B their absolute rounding loss before rescaling
  is below 1e-14 for derivative sums below 0.15. The input scales
  exceed 9e-7 and 7e-7 respectively on regular boxes. Thus even
  1e-7 absolute slack after rescaling suffices. The fixed inequalities
  in the code are strengthened relative to Sections 4-6, and the
  trapping ratios reserve at least 0.001. For limits the linear
  interpolation error in W,S is below 1e-15 and 1e-13 respectively
  (slopes below 0.001 and 3, abscissae below 21, knot spacings
  at least 0.04). The input bounds are increased by 1e-13 and
  1e-12. At output even the smallest tolerances exceed 4e-7 and
  1e-5. Chart endpoints have over 1e-12 slack in the coverage
  test, against absolute errors below 1e-13. The saddle and bridge
  tests have additional chart overlap. In particular using a
  horizontal perturbation of radius 1e-8 in bridge includes the
  exact sum of the center and the signed cutoff.
* In sample, take the intended parameter centers to be exact equal
  subdivisions of [-0.54,0.54] using the computed positive integer
  counts. Integer indexing is exact. The computed centers differ
  by less than 2e-15. The polynomial values, with constants below 21
  and absolute derivative sums below 0.15, have absolute errors
  below 1e-13. The nonconstant derivative evaluation and variation
  sums cost below 1e-14 in parameter units (fewer than 60 operations
  times 0.15 and the argument error times 3 times 0.15). The
  derivative uses an extra subtraction of 1e-14 before rescaling
  and 1e-8 afterwards. For the vertical contribution the same
  gamma(60) bound times 0.15 times 0.24 divided by 7e-7 is below
  4e-10. The 1e-11 pads on the input and image radii and 1e-10
  on the time and source hulls dominate position errors, including
  lookup comparisons. The enlargement in Section 2 has over
  0.008 H extra radius. The search and block operations are
  comparisons and index selections. The final positive sum has
  only two weighted terms, so gamma(8) suffices relative to the
  terms. All proposed vector entries are checked positive and
  finite, and the floor and the strict comparison absorb any
  subnormal contributions.

The calculation relies on the qualitative attractor premise and ordinary
real and complex analysis. Its numerical hypotheses are the short
arithmetic operations described above. In particular no computed orbit
is assumed typical, and no convergence rate for an invariant-density
discretization is assumed.
