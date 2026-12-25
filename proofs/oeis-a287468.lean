import OMAStatements.S_oeis_a287468
import Mathlib

open PowerSeries Finset
open OMA.S_oeis_a287468

theorem S (t) : ∀ x y, state t x y = decide (|x| + |y| ≤ t ∧ (x + y + t) % 2 = 0) := by
  induction t with
  | zero => grind [state]
  | succ t h =>
    intro x y
    simp only [state, h, Bool.toNat, Bool.cond_decide]
    split_ifs <;> simp [Nat.testBit] <;> grind

theorem OMA.solution : type_of% @OMA.S_oeis_a287468.main := by
  have G m : 9 * ∑ k ∈ range m, 10 ^ k + 1 = 10 ^ m := by
    induction m <;> grind [sum_range_succ, sum_range_zero]
  have K s : 9 * (a (2 * s) : ℤ) = 10 ^ (s + 1) - 1 := by
    have : a (2 * s) = ∑ k ∈ range (s + 1), 10 ^ k := by
      simp [a, S, ← sum_filter]
      congr! 1
      grind
    grind
  have O s : a (2 * s + 1) = 0 := by
    simp [a, S]
    grind
  have R n : (a (n + 4) : ℤ) = 11 * a (n + 2) - 10 * a n := by
    obtain ⟨s, rfl | rfl⟩ := n.even_or_odd'
    · grind [K (s + 1), K (s + 2)]
    grind [O (s + 1), O (s + 2)]
  refine ⟨?_, by grind, fun n h => by rw [← n.div_add_mod 2, h, O], fun n h => ?_⟩
  · ext (_ | _ | _ | _ | n) <;> simp [pow_succ, mul_add, mul_sub, ← mul_assoc, coeff_X, ← map_ofNat C, -eq_intCast] <;> grind [K 0, K 1, O 0, O 1]
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' h
  exact R s
