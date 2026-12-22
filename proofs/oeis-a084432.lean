import OMAStatements.S_oeis_a084432
import Mathlib

open OMA.S_oeis_a084432 PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a084432.main := by
  intro n hn
  let E k : ℚ⟦X⟧ := expand (2^k) (by simp) (mk 1)
  have h k : E k*(1-X^2^k) = 1 := by simpa using congrArg (expand (2^k) (by simp)) (mk_one_mul_one_sub_eq_one ℚ)
  have u k : term k = E k^2 - 1 + 2•E (k+1) - 2•E k := by
    symm
    repeat apply (eq_mul_inv_iff_mul_eq (by simp)).2
    grind [(by ring : X^2^(k+1) = (X^2^k:ℚ⟦X⟧)^2)]
  have : (1-X)⁻¹ = E 0 := by rw [inv_eq_iff_mul_eq_one (by simp)]; simpa using h 0
  have t N : coeff n (2*(1-X)⁻¹) + ∑ k ∈ Icc 0 N, coeff n (term k) = ∑ k ∈ Icc 0 N, coeff n (E k^2) + 2*coeff n (E (N+1)) := by
    induction N <;> simp_all [two_mul, sum_Icc_succ_top] <;> grind
  have : ¬2^(n+1) ∣ n := (by grind [Nat.le_of_dvd hn ·, (n+1).lt_two_pow_self])
  rw [a, finsum_eq_sum_of_support_subset _ (s := Icc 0 n), t, card_filter, sum_product]
  · simp [*, sq, coeff_mul, E, coeff_expand, ← ite_and]
    congr! 2 with k
    apply card_nbij' (·/2^k) (2^k*·) <;> rintro ⟨i,j⟩ <;> simp [Prod.ext_iff] <;> grind [Nat.mul_div_cancel', i.div_le_self (2^k), j.div_le_self (2^k)]
  intro k
  simp [term, ← pow_mul, mul_assoc, coeff_X_pow_mul']
  grind [k.lt_two_pow_self]
