import OMAStatements.S_oeis_a269910
import Mathlib

open PowerSeries Finset
open OMA.S_oeis_a269910

theorem S (t) : ∀ x y, state 3 t (x, y) = decide (|x| + |y| = t % 2 ↔ t % 2 = 0) := by
  induction t with intro x y
  | zero => simp [state]; grind
  | succ t h =>
    rcases Nat.mod_two_eq_zero_or_one t with p | p <;> simp only [state, step, h, p, Bool.toNat, Bool.cond_decide] <;> split_ifs <;> simp [Nat.testBit] <;> grind

theorem D (n) : (a n : ℤ) = -1 + 2 * (-1) ^ n - 2 * (-1 + (-1) ^ n) * n - 2 * (-1 + (-1) ^ n) * n ^ 2 := by
  let I := Icc (-n : ℤ) n
  change (#{p ∈ I ×ˢ I | state 3 n p = true} : ℤ) = _
  obtain ⟨s, rfl | rfl⟩ := n.even_or_odd'
  · rw [show {p ∈ I ×ˢ I | state 3 (2 * s) p = true} = {(0, 0)} by ext ⟨x, y⟩; simp [S, I]; grind]
    simp
  rw [show {p ∈ I ×ˢ I | state 3 (2 * s + 1) p = true} = (I ×ˢ I) \ {(1, 0), (-1, 0), (0, 1), (0, -1)} by ext ⟨x, y⟩; simp [S, I]; grind, cast_card_sdiff (by intro; simp [I]; grind)]
  simp [I, pow_succ]
  grind

theorem OMA.solution : type_of% @OMA.S_oeis_a269910.main := by
  refine ⟨D, fun n h => ?_, fun n h => ?_, fun n h => ?_, (PowerSeries.eq_mul_inv_iff_mul_eq (by simp)).2 ?_⟩
  · have := D n
    simp [h] at this
    lia
  · simp [D, h]
    ring
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
    simp [D]
    ring
  have D n : (a n : ℚ) = -1 + 2 * (-1) ^ n - 2 * (-1 + (-1) ^ n) * n - 2 * (-1 + (-1) ^ n) * n ^ 2 := mod_cast congrArg (Int.cast : ℤ → ℚ) (D n)
  ext (_ | _ | _ | _ | _ | _ | n) <;> simp [A, pow_succ, mul_add, add_mul, sub_mul, mul_sub, ← mul_assoc, coeff_X, ← map_ofNat C, D] <;> ring
