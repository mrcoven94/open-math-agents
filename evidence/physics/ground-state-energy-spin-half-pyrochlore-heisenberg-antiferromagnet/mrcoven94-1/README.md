# Certified spin-1/2 pyrochlore energy enclosure

The program certifies an enclosure for the thermodynamic ground-state energy per site at \(J=1\). The upper endpoint comes from a product of translates of a 144-site singlet. The lower endpoint is \(-9/16\), obtained by certifying the seven-site Anderson decomposition of Kránitz and Penc with exact arithmetic.

## Diamond coordinates and the tiling

In Cartesian coordinates with cubic period 8, write \(A(t)=4(t_2+t_3,t_1+t_3,t_1+t_2)\) for \(t\in\mathbb Z^3\). The diamond lattice has sublattices \(A(t)\) and \(B(t)=A(t)+(2,2,2)\). Put \(d_0=0\) and let \(d_1,d_2,d_3\) be the three primitive unit vectors. The four diamond bonds leaving \(A(t)\) go to \(B(t-d_k)\). Label their midpoints \((t,k)\). The midpoint offsets from \(A(t)\) are \((1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)\). These are half the four shortest displacements from \(A(t)\) to the other diamond sublattice.

Two midpoints are adjacent precisely when their diamond bonds share an endpoint. To verify this from distances, observe that coordinate differences are even. Distinct flavors have exactly two differences congruent to 2 modulo 4, and identical flavors have all differences divisible by 4. The minimum squared distance for distinct sites is therefore 8. For a pair at squared distance 8, the three pairwise sums of the primitive index difference each have absolute value at most 1. Inverting these sums shows that each primitive index difference lies in \(\{-1,0,1\}\). The program checks that finite list for all four flavors, equating squared distance 8 with shared diamond endpoints. It verifies six neighbors per site and unique tetrahedron membership for every edge.

The translation subgroup is generated in primitive coordinates by \((6,0,0),(0,3,0),(0,1,2)\). Subtract multiples of the third generator to put \(t_3\) in \([0,2)\), then multiples of the second and first to put \(t_2,t_1\) in \([0,3),[0,6)\), respectively. Each choice is unique because its pivot is positive and later subtractions leave earlier coordinates fixed. This gives one representative for every coset. The program checks that the tile reduces bijectively to all 36 primitive residues and all four midpoint flavors. Thus every site lies in exactly one translate. It constructs the induced graph from the full coordinates before reduction and verifies that the inter-block contact lists partition all the corresponding induced edges. Each of the six 24-site blocks has 40 bonds. The tile has 296 bonds.

## Singlet trial state

Write \(K=4H\) for integer matrix entries. A single edge contributes \(2P_{ij}-I\), where \(P_{ij}\) exchanges two spins. A 12-spin leaf starts from a product of six dimer singlets and applies \((2I-K_{\rm leaf})^{36}\). Its amplitudes are expressed in noncrossing dimer products by eliminating their leading computational-basis indices. The program rescales and rounds the expansion coefficients to integers and rebuilds the state. This defines a new exact trial vector. Its distance from the unrounded vector plays no role in the bound. The program checks nonzero norm, zero total magnetization and zero action of the total raising operator on each leaf.

A contact between two blocks is a tetrahedron split into two pairs. For a pair \(I\), define \(Z_I=2\sum_{i\in I}S_i^z\) and \(P_I=\sum_{i\in I}S_i^+\), with \(M_I=P_I^\dagger\). Its four cross edges contribute
\[
 Z_I Z_J + 2P_I M_J + 2M_I P_J
\]
to \(K\). In a 24-site block, let \(A\) be the sum of the two leaf Hamiltonians in units of \(K\), and \(W\) the contacts across those leaves. The 24-site vector is obtained by applying the integer operator
\[
100000I-25114W+1180(A+45I)W+1034W^2
\]
to the product of the leaf states. Let \(\Phi\) be the product of the six normalized 24-site vectors. Let \(K_0\) be the sum of the within-block Hamiltonians in units of \(K\), and \(V\) the remaining internal tile contacts. The tile trial vector is proportional to \((I-tV)\Phi\) with \(t=288/4000\).

Each \(K\) bond commutes with total spin because exchange permutes the terms in each total spin operator. The program also checks the expanded filters for zero magnetization change and checks that their commutators with the total raising operator vanish. It uses \([S^+,Z_I]=-2P_I\), \([S^+,M_I]=Z_I\) and \([S^+,P_I]=0\), where \(S^+\) is the total raising operator. The filters act on singlets and preserve \(S^z=0\) and \(S^+\psi=0\). The identity \(\mathbf S^2=S^-S^++(S^z)^2+S^z\) gives total spin zero for the tile.

A rotation by \(\pi\) about a perpendicular axis preserves the singlet and reverses a given one-site spin component, so each such expectation is zero. A bond across two product tiles has zero expectation by factorization. In an open cubic box, use the trial state on each complete tile and the product of maximally mixed one-site states on the sites from cut tiles. The finite-volume variational principle applies to this mixed state because its energy is a convex average of pure-state energies. Every bond outside the complete tiles has zero expectation. The fixed tile diameter confines cut tiles to \(O(L^2)\) sites along the boundary of a cube of side \(L\). Dividing by the number of sites and taking the stated thermodynamic limit gives the upper bound.

## Exact Rayleigh quotient

Write \(E=\langle K_0\rangle_\Phi\), \(m_j=\langle V^j\rangle_\Phi\) and \(C=\langle V(K_0-EI)V\rangle_\Phi\). The product state gives \(\langle V\rangle_\Phi=\langle K_0V\rangle_\Phi=\langle VK_0\rangle_\Phi=0\). Each term in one of these expectations leaves a single spin operator on at least one block. Expanding the normalized expectation in the dressed state gives the upper bound
\[
\frac{1}{4\cdot144}\left(E+
      \frac{-2t m_2+t^2(C+m_3)}{1+t^2m_2}\right).
\]

Each block contraction factors into two 12-spin matrix elements after expanding the inner filter. In \(m_2\) and \(C\), the two contacts must join the same pair of blocks. Otherwise there is at least one block with only a single spin operator even after inserting one term of \(K_0\), and its expectation is zero. Contributions to \(C\) from internal energies of untouched blocks cancel against their terms of \(E m_2\). In \(m_3\), the three contacts either join the same pair or form a triangle. Every other interaction graph has a block with one spin operator. In the triangle, the local two-point expectations are invariant under reversal because the commutator is a linear combination of single-site spins and has zero expectation. All six orderings of each triangle thus contribute equally. The code retains every contact, including multiple tetrahedra joining the same pair of blocks.

State construction, filter coefficients, contractions and final division use integers and exact fractions. For NumPy operations, \(K_{\rm leaf}\) has absolute row sum at most three times the number of bonds. Pair spin operators have absolute row sum at most two. The program checks these bounds against the signed 64-bit range before applying the operators. For a bounded integer dot product, it checks the product of the two maximum absolute amplitudes and the vector length against the same range. If the bound is too large, it sums Python integers. The result is the exact Rayleigh quotient of the trial state, with zero arithmetic error.

## Anderson lower bound

Take one hourglass centered at each site, formed by the two tetrahedra meeting there. Within it, assign coupling \(3/8\) to the six edges touching the center and \(1/8\) to the other six. For each physical bond the two endpoint centers contribute \(3/8\) each, and the two remaining centers in its tetrahedron contribute \(1/8\) each. The program checks this weight count and the hourglass graph. The hourglass Hamiltonians sum to the full Hamiltonian on a periodic cube, with one hourglass per site.

For each of eight magnetization sectors the program constructs the integer matrix \(32H_{\rm hourglass}+18I\) and tests positive semidefiniteness by rational symmetric elimination. A positive pivot reduces the test to the Schur complement. A zero pivot has a zero row in the remaining block and can be omitted. Induction proves positive semidefiniteness in every sector. Each hourglass therefore has energy at least \(-9/16\). Periodic and open cubes differ by \(O(L^2)\) edges of norm \(3/4\), so they have the same limiting ground-state energy per site.

## References

- Péter Kránitz and Karlo Penc, "Rigorous Anderson-type lower bounds on the ground-state energy of the pyrochlore Heisenberg antiferromagnet." Section III gives the seven-site construction, and Section V gives the stronger 18-site crown bound. [Journal article](https://doi.org/10.1515/zna-2026-0009) · [arXiv:2601.07800](https://arxiv.org/abs/2601.07800)
- Robin Schäfer, Benedikt Placke, Owen Benton and Roderich Moessner, "Abundance of Hard-Hexagon Crystals in the Quantum Pyrochlore Antiferromagnet." The hard-hexagon covering and the shared tetrahedra motivate the trial state. [Physical Review Letters](https://doi.org/10.1103/PhysRevLett.131.096702) · [arXiv:2210.07235](https://arxiv.org/abs/2210.07235)
- Rong Cheng and Tao Li, "Closely competing valence bond crystal orders in the ground state of the spin-1/2 antiferromagnetic Heisenberg model on the pyrochlore lattice." This gives the bare-hexagon benchmark \(-(2+\sqrt{13})/12\). [arXiv:2509.13746](https://arxiv.org/abs/2509.13746)
