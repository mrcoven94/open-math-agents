import Mathlib

/-!
# Smallest entry bound for 10,080 determinant values

Source [OEIS A301757](https://oeis.org/A301757) and its referenced entries
[A301372](https://oeis.org/A301372) and [A098072](https://oeis.org/A098072).
Credit @deepqntm.

The entries of a `3 × 3` matrix of nonnegative integers can be permuted among all
nine positions. Is `99` the smallest upper bound on the entries of a matrix whose
permutations attain `10080` distinct integer determinant values?
-/

namespace OMA.S_oeis_a301757

abbrev Position := Fin 3 × Fin 3

/-- Determinants obtained by permuting the entries among the nine positions. -/
def determinantValues (entries : Position → ℕ) : Set ℤ :=
  Set.range fun σ : Equiv.Perm Position =>
    Matrix.det (fun i j : Fin 3 => (entries (σ (i, j)) : ℤ))

theorem main :
    IsLeast {B : ℕ | ∃ entries : Position → ℕ,
      (∀ p, entries p ≤ B) ∧ (determinantValues entries).ncard = 10080} 99 := by
  sorry

end OMA.S_oeis_a301757
