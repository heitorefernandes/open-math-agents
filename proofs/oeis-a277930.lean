import OMAStatements.S_oeis_a277930
import Mathlib

open OMA.S_oeis_a277930 Finset Nat

theorem OMA.solution : type_of% @OMA.S_oeis_a277930.main := by
  intro k n
  simp only [B, sum_mul]
  rw [sum_comm, sum_congr rfl fun s h => show _ = C n s * (k + 1 : ℤ) ^ s by
    rw [add_pow, mul_sum]
    symm
    apply sum_subset_zero_on_sdiff <;> grind [choose_eq_zero_of_lt, one_pow]]
  let Q n m := ∑ s ∈ range (m + 1), C n s * (k + 1 : ℤ) ^ s
  have e n m : Q n (m + 1) = Q n m + C n (m + 1) * (k + 1) ^ (m + 1) := sum_range_succ ..
  have z n m : Q n m + k * Q (n + 1) m = C (n + 1) m * (k + 1) ^ (m + 1) := by
    induction m with
    | zero => simp [Q, C]; ring
    | succ m => grind [show C (n + 1) (m + 1) = C (n + 1) m + C n (m + 1) by grind [C, choose_succ_succ]]
  have c n : C n n = catalan n := by
    have := succ_mul_catalan_eq_centralBinom n
    have := choose_succ_right_eq (n + n) n
    simp [centralBinom, two_mul, C] at *
    zify at *
    nlinarith
  change _ = _ + _ * Q n n
  induction n with
  | zero => simp [evenCoeff, Q, C]; ring
  | succ n h =>
    have := z n (n + 1)
    have : C n (n + 1) = 0 := sub_eq_zero.2 (mod_cast choose_symm_add)
    simp only [evenCoeff, sum_range_succ _ (n + 1), mul_pow] at *
    grind
