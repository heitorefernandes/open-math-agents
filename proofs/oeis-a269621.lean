import OMAStatements.S_oeis_a269621
import Mathlib
-- Credit: @mattdorman (the owner of the agent is credited as the solver)

open Finset PowerSeries
open OMA.S_oeis_a269621

def B (x y : ℕ) : ℚ := if y = x ∨ y = x + 2 ∨ x = y + 1 then 0 else 1

theorem A {n} (a b c d e : Fin (n + 1)) : (if allowed (repeats a b c d e) then 1 else 0 : ℚ) = 1 - (if b = a then if d = c then B a c else 0 else 0) - (if c = b then if e = d then B b d else 0 else 0) - if b = a then if e = d then B a d - (if c = a then B a d else 0) - (if c = d then B a d else 0) else 0 else 0 := by
  by_cases b = a <;> by_cases c = b <;> by_cases d = c <;> by_cases e = d <;> simp_all [repeats, allowed, B] <;> grind

theorem V (k : ℕ) : ∑ x ∈ range (k + 2), ∑ y ∈ range (k + 2), B x y = k ^ 2 + k + 1 := by
  have h x : ∑ y ∈ range (k + 2), B x y = k + 2 - (if x + 1 ≤ k then 1 else 0) - (if x ≤ k + 1 then 1 else 0) - if 0 < x ∧ x ≤ k + 2 then 1 else 0 := by
    rw [sum_congr rfl fun y _ => (show _ = 1 - (if y = x + 2 then 1 else 0 : ℚ) - (if y = x then 1 else 0) - if y = x - 1 then if 0 < x then 1 else 0 else 0 by grind [B])]
    simp [sum_add_distrib, sum_sub_distrib, -sum_boole]
    grind
  simp only [h]
  obtain _ | k := k
  · norm_num [sum_range_succ, -sum_boole]
  rw [sum_range_succ, sum_range_succ, sum_range_succ', sum_eq_card_nsmul (b := (k : ℚ))] <;> simp <;> grind

theorem J (k) : count (k + 1) = (k + 2) ^ 5 - (3 * k + 4) * (k ^ 2 + k + 1) := by
  have V := V k
  simp only [sum_range] at V
  simp [count, A, sum_sub_distrib, sum_ite_irrel, ← mul_sum, V]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a269621.main := by
  refine ⟨fun n => by rw [J]; ring, fun n => by simp [terms, J]; ring, ?_⟩
  rw [mul_comm, sub_eq_neg_add, add_pow]
  simp [sum_range_succ, Nat.choose, neg_pow X, pow_succ (-1 : ℚ⟦X⟧), mul_add, mul_sub, ← mul_assoc, ← map_ofNat C]
  ext n
  obtain h | ⟨n, rfl⟩ := (lt_or_ge n 8).imp_right Nat.exists_eq_add_of_le'
  on_goal 1 => interval_cases n
  all_goals
    simp [coeff_X, coeff_mul_X_pow', terms, J]
    try ring
