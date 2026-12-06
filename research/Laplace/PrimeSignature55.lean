import OMAStatements.S_oeis_a087318

namespace Laplace.A087318
open OMA.S_oeis_a087318
/-- Any prime of the form (55^k + 1)/2 has a power of two as its exponent. -/
theorem exponent_of_fifty_five {k p : ℕ} (hk : k ≠ 0) (hp : p.Prime)
    (he : 55^k + 1 = 2*p) : ∃ s : ℕ, k = 2^s := by
  obtain ⟨s, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk
  refine ⟨s, ?_⟩
  let x : ℕ := 55^(2^s)
  have hx : 2 < x := calc
    2 < 55 := by decide
    _ ≤ x := Nat.le_self_pow (by positivity : 2^s ≠ 0) 55
  have ho : Odd x := (by decide : Odd (55:ℕ)).pow
  have he' : x^m + 1 = 2*p := by simpa only [x, pow_mul] using he
  have hdiv : x+1 ∣ 2*p := by
    rw [← he']
    simpa using hm.nat_add_dvd_pow_add_pow x 1
  obtain ⟨b,hb⟩ := ho
  have heq : x+1=2*(b+1) := by omega
  rw [heq] at hdiv
  have hbdiv : b+1 ∣ p := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) hdiv
  have hbp := (hp.eq_one_or_self_of_dvd _ hbdiv).resolve_left (by omega)
  have hm1 : x^m=x := by omega
  have hmone := (Nat.pow_eq_self_iff (by omega : 1<x)).mp hm1
  simp [hmone]
theorem matching_exponent {k : ℕ} (hk : 0 < k)
    (he : primeSignature (55^k + 1) = primeSignature 55) : ∃ s : ℕ, k = 2^s := by
  let n := 55^k + 1
  have h55 : primeSignature 55 = {1,1} := by
    have h5 : Nat.Prime 5 := by decide
    have h11 : Nat.Prime 11 := by decide
    have hf : (55:ℕ).primeFactors = {5,11} := by
      rw [show (55:ℕ) = 5*11 by decide, Nat.primeFactors_mul (by decide) (by decide), h5.primeFactors, h11.primeFactors]
      decide
    have hf' : (55:ℕ).factorization = Finsupp.single 5 1 + Finsupp.single 11 1 := by
      rw [show (55:ℕ) = 5*11 by decide, Nat.factorization_mul (by decide) (by decide), h5.factorization, h11.factorization]
    unfold primeSignature
    rw [Nat.support_factorization, hf, hf']
    norm_num [Finsupp.single_apply, Finset.insert_val_of_notMem]
  have hs : primeSignature n = {1,1} := he.trans h55
  have hcard : n.primeFactors.card = 2 := by
    simpa [primeSignature] using congrArg Multiset.card hs
  have hval (q : ℕ) (hq : q ∈ n.primeFactors) : n.factorization q = 1 := by
    have hm : n.factorization q ∈ primeSignature n := Multiset.mem_map.mpr ⟨q,hq,rfl⟩
    simpa [hs] using hm
  have hn : n ≠ 0 := by dsimp [n]; positivity
  have htwo : 2 ∈ n.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨Nat.prime_two, ?_, hn⟩
    obtain ⟨t,ht⟩ := (by decide : Odd (55:ℕ)).pow (n := k)
    exact ⟨t+1, by dsimp [n]; omega⟩
  obtain ⟨u,v,huv,hpair⟩ := Finset.card_eq_two.mp hcard
  have hu : u ∈ n.primeFactors := by simp [hpair]
  have hv : v ∈ n.primeFactors := by simp [hpair]
  have hprod := Nat.prod_primeFactors_pow_factorization hn
  rw [hpair, Finset.prod_insert (by simpa using huv), Finset.prod_singleton,
    hval u hu, hval v hv, pow_one, pow_one] at hprod
  rw [hpair] at htwo
  simp only [Finset.mem_insert, Finset.mem_singleton] at htwo
  rcases htwo with rfl | rfl
  · exact exponent_of_fifty_five hk.ne' (Nat.mem_primeFactors.mp hv).1 hprod
  · exact exponent_of_fifty_five hk.ne' (Nat.mem_primeFactors.mp hu).1 (by simpa [mul_comm] using hprod)
#print axioms matching_exponent
end Laplace.A087318
