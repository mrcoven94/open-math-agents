# A local positivity certificate and a strip state for the Shastry-Sutherland model

The interval in claim.json is [0.652235, 0.680517]. The diagonal coupling is 1 and the square coupling is g. This is a bound on the end of the constant-energy interval. It makes no assumption about the order of a transition or the competing phase.

Run `python -I run.py` in the repository's Python 3.12 image. The last stdout line gives the rational endpoints. Decimal strings in claim.json denote exact rationals. The program checks a fixed witness, with no optimizer, external inputs or network. The compressed strings contain integers for a six-dimer operator, a spin-adapted matrix product state and an eight-spin gate. Floating factorizations only propose witnesses. Exact integer tests and the estimates below certify the witnesses actually used. Diagnostics on stderr give the residuals, one-period defect, energy components and peak resident memory.

The strings use Base85 and LZMA. After the two plain exponent digits, SHIFT contains the four byte planes of signed little-endian 32-bit integers, least significant first. STRIP begins with one JSON line of spin labels and column scales. Its signed little-endian 16-bit matrices are stored column by column in site order and increasing outgoing spin, stacking incoming spins in increasing order. GATE stores signed little-endian 16-bit square matrices in row order by increasing bit count, with bit strings ordered as integers. QR signs are chosen to make the triangular diagonal positive. The proof works for any proposals passing the checks.

## Geometry and normalization

Label a dimer by (u,v). Its filled square starts at (u+v,u-v). Write s=0,1 for the two spins, from left to right. Their offsets are (s,s) when u+v is even and (s,1-s) otherwise. This gives exactly the two specified diagonal types. In a 2 by 2 period the four endpoints have distinct residues. The dimer directions alternate. Each square edge borders one filled face and one empty face.

A filled face supplies two triangles with the dimer as base. A triangle contributes the dot product of the total spin of its base with the spin at the apex. In dimer coordinates the two arrows leave an even dimer in the ±v directions, an odd one in the ±u directions. They end on s=0 for increasing coordinate and s=1 for decreasing coordinate. Thus each nearest-neighbor pair of dimers supplies one triangle. The dimer singlet product kills all triangles. The shifted dimer term is the triplet projector P = (I + swap)/2. There are half as many dimers as spins and twice as many square bonds as spins. Consequently the exact energy of this product is -3/8 per spin.

Even-sum translations of (u,v), the two axis reflections, and Z(u,v)=(1+v,u) preserve the pattern. The reflections in u and v exchange endpoints on even and odd dimers respectively. Z preserves their order. In spin coordinates these last three maps are (1-y,1-x), (y,x), and (x+1,2-y). These generate the p4g action with the period translations. In particular a reflection composed with Z gives a quarter turn. `geometry` checks the generators and the bond lists. A horizontal strip cut crosses one dimer per two columns. For the cut from row 5 to row 6 the diagonal joins (2m+2,5) to (2m+1,6). This is the within-gate bond (3,4).

## Lower endpoint a

Take nine dimers 0 ≤ u,v ≤ 2, numbered u+3v. Let T be the sum of their 12 internal triangles, D the sum of their nine P's. Write X,Y for reflection about u=1,v=1 respectively. On rows v=0,1 define the real SU(2) scalar B below, averaged under X. For a map R write R(B) for moving its support and spin labels by R. Our cluster is

    C = T + 2 D/(3a) + B + Y(B) - Z(B) - XZ(B).

The last four terms cancel upon summing over the space group since each image of B has the same group average. The cluster commutes with X and Y. In particular YZ = ZX on the two-row support, so Y preserves Z(B), and X exchanges the two negative terms. Average all images on a sufficiently large even square torus. Dimers are a single orbit, as are oriented triangles (including their apices). With M dimers there are 2M triangles. The average has coefficients 6/M on each triangle and 6/(a M) on each P. Multiplying the average by a M/6 gives exactly the Hamiltonian shifted by 3/8 per spin. All weights are positive. No stationarity condition is used.

### Shift data

In each of the first six dimers use the normalized singlet (01-10)/sqrt(2) or the spin-one triplet basis 00, (01+10)/sqrt(2), 11. A path specifies the occupied (triplet) dimers, then their successive total spins, coupling in increasing order from spin zero. For each final spin j the real symmetric data matrix acts on paths, identically for every magnetic label. This defines a scalar by the angular momentum addition rule. The all-singlet path has zero row and column. Thus C kills the nine-dimer vacuum exactly.

`fusion` enumerates the paths. The first two digits of the shift string give the binary denominator exponent. Store upper-triangle entries with the unordered pair of occupation sets lexicographically no larger than its reflection. Set the omitted entries to zero before reflection averaging. The stored numbers already include the weight for this convention. We found the data by maximizing the least eigenvalue of the triangle sum plus shifts relative to D off the vacuum, using low eigenspaces and convex combinations of their energy gradients. Only the data matter for verification.

`couple` gives signed squares of the normalized spin j times spin 1 coefficients. The phase for final spin j is chosen so the q=0 coefficient at m=j is negative. Equivalently the three highest vectors have their first nonzero coefficients, in descending old magnetic order, of signs +,-,+ for final spins j+1,j,j-1. The formulas follow by applying the total lowering operator. For a computational row the intermediate magnetic numbers are fixed by the prefix. `transform` multiplies the signed squares including the dimer factors, then takes one integer square root. With U=2^45 its entry error is at most 1/U. The integer numerator fits since there are six steps, each numerator at most 132, with an initial factor at most 64. Denominators are Python integers.

### Positive semidefiniteness

Every total spin here is integral. Each multiplet has an m=0 vector, so it suffices to test that space for the exact scalar. We add the normalized vacuum projector for the test. This changes only the known zero eigenvalue. We also round 2/(3a) down to an even multiple of 1/U, which only subtracts a positive operator and still kills the vacuum before the lift.

The test uses the two reflections and global bit complement. They commute, and the shift table is symmetrized under the requisite reflection and complement, including rounding. In each character take orbit sums with the indicated signs, discarding orbits with a negative stabilizer. One representative row, summed against the target signs and multiplied by the source orbit size, gives the exact congruence in this unnormalized basis. The squared basis norms are at most 8. The vacuum has character 5 because the two reflections reverse five and four dimers and complement reverses all nine singlets. Its nonzero computational amplitudes are signs divided by sqrt(512). Each bond uses S·S = swap/2 - I/4.

`lowmul` floors three low diagonals of a base-2^15 product separately. Its entry error is at most 3/U. The exact path matrix has norm at most 64 by the row tests. With n ≤ 924, the change of orthogonal basis has norm error ≤ n/U. For one shift table the resulting operator error is bounded by

    64 (2+n/U) n/U + (3(1+n/U)+3+3) n/U < 4e-9.

Here the last three units cover symmetrization and averaging. Complementary magnetic sectors use exact bit reversal, valid since a simultaneous half turn differs from complement by a constant phase within each magnetic sector. Four terms and the congruence cost at most 32 times this error.

For each integer block M, `positive` constructs a triangular integer L. It checks the absolute row sums of the residual

    M/2^h - 2^(-20) I - L L^t / 2^64

in units of 2^(-54), including one unit per entry for the low product shift. These sums are less than 2^33 units. Hence M/U has minimum eigenvalue at least 2^(h-45-21), greater than the preceding perturbation even at the permitted minimum h=50. Removing the vacuum lift and restoring the dimer coefficient proves C is positive semidefinite.

## Upper endpoint b

The finite state uses independent strips six rows high. Each cell has two columns starting at odd x and three empty plaquettes stacked vertically. Within a plaquette the order is lower left, upper left, lower right, upper right. Every horizontal seam gets an orthogonal gate on the entire upper plaquette of the lower strip and lower plaquette of the upper strip in that order, one per column pair. All these supports are disjoint. The middle plaquettes stay untouched.

The strip data were obtained by spin-adapted density matrix renormalization with modified edge interactions, alternating with a variational optimization of a rotation on two plaquettes. All evaluations below use the original bonds. No extrapolation in bond dimension or assumption about the strip ground state enters.

### Finite preparation

Use K=500000 cells per strip segment. Start at its right with the normalized virtual density specified below. Each of the 12 maps in reverse order emits one spin and a new left virtual system. Trace out the last virtual system. Tile independent copies and apply the gates, including at every vertical repeat of the strips. This defines density matrices on all square tori of side divisible by 2K and 6. The thermodynamic energy density can be bounded along this subsequence, since changes of boundary conditions cost only a boundary number of bounded bonds.

The header of the strip data gives doubled spins and column scales at each cut. At each outgoing spin k, stack all incoming multiplicities with doubled spin j=k±1. Apply thin QR to the scaled integer columns. The actual real isometry is the polar factor of the dyadic proposal V/Q, Q=2^60. The magnetic expansion couples old spin j/2 and the emitted spin to k/2. In doubled magnetic notation m,s with s=±1, the coefficients are

    sqrt((j+s m+2)/(2j+2))         for k=j+1,
    -s sqrt((j-s m)/(2j+2))       for k=j-1.

These are orthonormal Clebsch-Gordan columns, so the expanded map is an isometry and intertwines rotations. The gate uses the same polar prescription independently within each bit-count sector. No spin symmetry of the gate is needed. The Gram checks give norm defect ≤ 32000/Q for each proposal, hence norm distance ≤ 32000/Q from its polar factor by singular values.

The virtual density is rotation invariant. A reduced block r_k stands for r_k tensor I/(k+1). The initial blocks are exact Gram matrices of the dyadic roots in `boundary`, normalized by their total trace. Floating iteration only selects the roots. Tracing one spin transports the reduced blocks by summing V_jk r_k V_jk^t over k, by rotational invariance and trace preservation in each coupling. The code measures the one-period defect using trace norm ≤ sqrt(rank) times Frobenius norm.

### Local contractions

For each local estimate use the initial density at the first cell boundary on or to the right of the requested spins. A bra and ket pair on a spin selects two tensor slices. Closed sites sum over equal indices. `join` contracts a left observable with a right density. The middle plaquette uses seven Z Z correlations, times 3 by rotation invariance. Horizontal marginals on like edge plaquettes in successive cells take four closed steps from each side in the eight-spin gap. The same partial contractions give insertions of a single middle Z next to an edge plaquette.

Before applying gates the state is real and rotation invariant. On an open plaquette let the charge of a matrix unit be the number of one bits in its column minus that in its row. Only the 70 neutral units must be propagated. Transpose exchanges its two strings. Complementing both strings is a y half turn, with the physical signs cancelling for equal bit counts. On the virtual indices it reverses magnetic labels and multiplies each index by (-1)^((j-m)/2). A middle Z changes sign. This gives the orbit reconstruction in `expand`.

Write D_q for the array of coefficients of the density with first charge q, second charge -q. The second system is either another plaquette or one spin. For one spin the neutral block comes from identity and Z, by adding and subtracting and dividing by two. Commutation with the total raising operator gives

    R_q D_q + D_(q+1) S_q^t = 0,

where R_q and S_q are the commutators on the two operator spaces raising charges q and -q-1. The second is injective, since all negative weights can be raised. `invariant` checks a scaled left inverse and symmetry of its image projection using integers. Thus it uses the Moore-Penrose inverse, irrespective of how the proposal was obtained. Real symmetry gives the other blocks.

Let c be the top plaquette of the lower strip and b0 the bottom one above it. The seam gate U takes inputs in that order. For each output spin conjugate Z and the two ladder matrices by U and regroup the bra and ket of each input together. Within-gate products use (O_i U)^t (O_j U) and the input c tensor b0. Horizontal links use the two independent two-plaquette arrays C,D. With conjugated maps A,B the contraction is the entrywise pairing of C^t A D and B. Vertical links to the middle plaquettes instead use one independent plaquette and one plaquette with a neighboring spin. In units of four times a bond the three coefficients are 1,2,2 for ZZ, raising-lowering and lowering-raising. There are 11 within-gate bonds, six links between gates, six links to middle plaquettes and seven middle bonds per cell.

### Arithmetic and error allowance

All norms below refer to unscaled matrices. Use spectral norm for left observables, trace norm for densities and Frobenius norm for entrywise rounding estimates. No floating error model is needed for the integer products. Binary64 matrix multiplication is used on integer limbs only when the sum of absolute products in a dot is below 2^53. This uses the ordinary IEEE double GEMM in the pinned environment, including fused multiply-add. The checks for computed candidates are independent of QR, Cholesky and inverse accuracy.

* For `mul`, the inner dimension is at most 320. Three 20-bit limbs suffice, the signed top limb bounded by 17/16 times 2^20. Even three products at one digit position have total magnitude below 2^51. The top check precedes the left shift. Flooring the three lower diagonals costs at most 3/Q per entry. For `join`, at most 400000 products of two signed or unsigned 15-bit limbs with the same 17/16 allowance fit below 2^49. Reassembly uses Python integers. The final floor costs at most 1/Q.
* For `lowmul`, 924 terms with up to three limb products each and limb magnitudes at most 6 times 2^15 fit below 2^47. Even the top digit shifted left 15 fits int64. The assembled cluster entries are also safe. A target orbit contributes at most eight entries per shift of magnitude 4U, with four shifts, at most 24 triangle swaps and nine projector swaps plus the diagonal and lift, and a final orbit multiplier at most eight.
* In `positive` the integer rows satisfy norm below 0.74 times 2^32 from the checked high 16 bits (47000 plus sqrt(6800), in units of 2^16). The rounded high part of a second row has norm below 47100+sqrt(6800). Its low part has norm at most 32768 sqrt(6800). By Cauchy-Schwarz both absolute dot sums fit below 2^53. The high product shifted by six and the residual arithmetic fit int64. Verifying both triangles of the residual requires only one off-diagonal calculation since the combined floor is symmetric.

The following bounds specify the upper certificate. The function `allowances` checks the numerical inequalities using rational arithmetic. The bounds include rounding in both steps of every sandwich product.

1. Reduced densities have total multiplicity at most 250 and individual ranks at most 140. The initial unnormalized Gram rounding costs at most 3 times 250 times sqrt(140) in units 1/Q. Including normalization and the trace check costs less than 25000 units. Each reduced transfer costs less than 180000 units. Indeed replacing the isometry costs at most 65000, and at most nine spin pairs each incur less than 6.01 times 140 times sqrt(140) from the two products. Here and below the extra 0.01 allows for propagation through factors of norm at most 1+10^(-9). Exact density transfers are trace-norm contractions. Including the measured defect and the initial error on both sides gives a one-period trace distance in trace norm below 2.1 times 10^(-12), bounded above by 2.5 times 10^(-12) in what follows.
2. Expansion into magnetic blocks adds at most 2/Q per matrix entry from square roots and flooring. Thus the slice operator error is below 33000/Q. A fixed physical matrix element, an identity trace or a Z insertion contracts in the indicated norms by the isometry property and trace duality. In one step at most 18 magnetic block products of dimensions at most 250 contribute. Their trace-norm rounding is at most 18 times 6.01 times 250 times sqrt(250) units. Including the slice errors costs below 550000 units per step (use the stacked isometry for the identity or Z). The right initial magnetic density costs at most 2.3 million units including expansion of the reduced density, the left identity is exact. Neither half exceeds 12 steps. These estimates keep all norms below 1+10^(-9) inductively. Joining the halves gives absolute error below 2 times 10^(-11) per neutral entry, also allowing one period of mismatch when using a partial trace from a longer window.
3. Under commutators the four-spin operator space has maximum spin 4. Thus reconstruction from q to q+1 amplifies Frobenius errors by at most sqrt((20-q(q+1))/(2(q+1))) from the raising and inverse raising norms. The factors for q=0,1,2,3 have cumulative products at most 3.17, 6.72, 10.25, 10.25. Including both signs gives a total factor below 26. Each reconstruction floor costs at most 70/Q in Frobenius norm. From 70 times the neutral entry error and a final trace-norm factor 16, the two-plaquette error is below 7 times 10^(-7). This holds also for the single plaquette by partial trace. For a plaquette and one middle spin the initial entry error is at most 1.8 times 10^(-10) from tracing 16 terms and using the Z insertion. The factor from reconstruction is at most sqrt(21) and the trace-norm factor sqrt(32), again within the same bound.
4. A seam term combines at most two independent densities. The product error is below 1.41 times 10^(-6) in trace norm. Replacing gates by their proposals costs below 10^(-11) per bond. Remaining contractions contribute below 10^(-9) per bond. In detail, each 256-square product rounds by at most 768/Q in Frobenius norm. Regrouping preserves this norm. The regrouped observables have Frobenius norm at most 17, the regrouped input densities at most 1.001, so even ten such roundings propagated by two factors of 17 and the sum of absolute bond coefficients fit this allowance. Since the sum of bond norms per spin is at most 0.75(2b+0.5), a total local allowance of 3 times 10^(-6) suffices.
5. In a segment, the deviation from the initial virtual density at a cut after t whole cell transfers is bounded by t times the one-period defect. The mean t is at most K/2. Two strips and the preceding bond norms cost below 4K times 10^(-12) per site. At a segment boundary simply charge twice the bond norm for any terms spanning the cut, at most 1/K per site. Only the six horizontal square bonds and three horizontal-crossing diagonals per 12-spin cell can span such a cut, so the numerator is bounded by 1.5(6b+3)/12 < 1. Thus the full per-spin allowance is the exact number used by `enclosure`.

The allowance totals 7/1000000. The first term covers local contractions, the second covers cuts and the third covers accumulated drift. The energy including this allowance is strictly below -3/8. By the variational principle this gives strict inequality at b in the thermodynamic limit. The lower certificate gives equality at a. Concavity together with the constant dimer trial energy and equality at zero implies the equality set is an interval. This proves the claimed enclosure.

## Reference calculation

In the pinned Linux image the strip and gate gave the following per-spin components before the allowance. They are the coefficients of g and 1 respectively.

    square = -31093147301654432309 / 55340232221128654848
    dimer  =    406429876730900377 / 55340232221128654848

At b the resulting upper estimate including the allowance is approximately -0.375000198427. The program tests the strict inequality as a rational. Last digits of proposals can vary across linear algebra implementations.

## Cross-checks outside the proof

Independent small-system tests projected 12-spin wavefunctions with prefix total-spin Casimirs, traced out spins directly and compared the retained arrays to `marginals`. Gate tests applied two copies of the rotation on 16 qubits and evaluated bonds by swaps, independently of the regrouping formulas. Periodic bond counts and symmetry images were checked on sides 6, 12 and 18. An independent sum of the lower clusters on sides 8, 12 and 18 counted 24 copies of each square bond and 36 copies of each dimer, before their respective coefficients. Every ordered embedding of the six-dimer shift had net coefficient zero. These tests are not inputs to the certificate.
