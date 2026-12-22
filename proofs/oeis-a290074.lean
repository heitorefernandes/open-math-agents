import OMAStatements.S_oeis_a290074
import Mathlib

open OMA.S_oeis_a290074 PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a290074.main := by
  have s n : ∀ x y : ℤ, state 641 (n+1) x y ↔ x< -1∨1<x∨y< -1∨1<y ∨ x=0∧y=0∧¬2∣n ∨ n=0∧x≠0∧y≠0 := by
    induction n <;> unfold state <;> grind [state.eq_1, Bool.toNat]
  have t n : a (n+2) = (if 2∣n then 3 else 1)*2^(n+1)-1 ∧ axis641 (n+2) = a (n+2) := by
    have : ∑ k∈range n, (2:ℤ)^(n-(k+1)) = 2^n-1 := by induction n <;> simp [*, sum_range_succ']; ring
    simp [a, digits, axis641, sum_range_succ']
    grind
  have : a 0 = 1 ∧ a 1 = 1 := by decide
  and_intros
  ext n; revert n
  all_goals rintro (_|_|_|_|_|n) <;> simp [mul_add, mul_sub, ← mul_assoc, -eq_intCast, ← map_ofNat C] <;> grind
