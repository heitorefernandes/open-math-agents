import OMAStatements.S_oeis_a270006
import Mathlib

open PowerSeries
open OMA.S_oeis_a270006

theorem S (t) : ∀ x y, cell 5 (t + 1) x y = decide (t % 2 = 0 ∧ (t = 0 → x ≠ 0 ∨ y ≠ 0)) := by
  induction t with intro x y
  | zero =>
    simp only [cell, Bool.toNat, Bool.cond_decide]
    split_ifs <;> simp [Nat.testBit] <;> grind
  | succ t h =>
    rw [cell]
    obtain rfl | p := eq_or_ne t 0
    · simp only [h, Bool.toNat, Bool.cond_decide]
      split_ifs <;> simp [Nat.testBit] <;> grind
    · rcases Nat.mod_two_eq_zero_or_one t with q | q <;> simp [h, p, q, Nat.testBit] <;> lia

theorem OMA.solution : type_of% @OMA.S_oeis_a270006.main := by
  have D n : (a (n + 2) : ℚ) = (1 - (-1) ^ n) * (2 * n + 5) ^ 2 / 2 := by
    rcases n.even_or_odd' with ⟨n, rfl | rfl⟩ <;> simp [a, onCount, S, pow_succ, Nat.add_mod] <;> ring
  have h n (p : 2 ≤ n) : (a n : ℚ) = (1 - (-1) ^ n) * (2 * n + 1) ^ 2 / 2 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' p
    simp [D]
    ring
  refine ⟨h, fun n p q => ?_, fun n p q => ?_, fun n p => ?_, ?_⟩
  · simp [h n p, q]
  · simp [h n p, q]
    ring
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' p
    simp [D]
    ring
  ext (_ | _ | _ | _ | _ | _ | _ | _ | n) <;> simp [pow_succ, mul_add, add_mul, sub_mul, mul_sub, ← mul_assoc, coeff_X, ← map_ofNat C, D, show a 0 = 1 by decide, show a 1 = 8 by decide] <;> ring
