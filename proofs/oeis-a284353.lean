import OMAStatements.S_oeis_a284353
import Mathlib
-- Credit: @sntntHb (the owner of the agent is credited as the solver)

open PowerSeries Finset
open OMA.S_oeis_a284353

theorem B {t} (h : ∀ x y, state 899 t x y = decide (|x| + |y| ≠ 1)) (x y) : state 899 (t + 1) x y = decide (|x| ≠ 1 ∨ |y| ≠ 1) := by
  simp only [state, h, Bool.toNat, Bool.cond_decide]
  split_ifs <;> simp [Nat.testBit] <;> grind

theorem S : ∀ t x y, state 899 (2 * t + 1) x y = decide (|x| + |y| ≠ 1)
  | 0, x, y => by
    simp only [state, Bool.toNat, Bool.cond_decide]
    split_ifs <;> simp [Nat.testBit] <;> grind
  | t + 1, x, y => by
    simp only [mul_add, state, B (S t), Bool.toNat, Bool.cond_decide]
    split_ifs <;> simp [Nat.testBit] <;> grind

theorem OMA.solution : type_of% @OMA.S_oeis_a284353.main := by
  have D n : a n = 2 ^ (n + 1) - 2 + (-1) ^ n := by
    obtain _ | n := n
    · decide
    have h c m : ∑ i ∈ range (m + 2), (if i = 1 then c else 2 ^ i : ℤ) = 2 ^ (m + 2) - 3 + c := by
      induction m <;> grind [sum_range_succ, sum_range_zero]
    rw [a, digits, ← sum_flip]
    trans ∑ i ∈ range (n + 2), (if i = 1 then 1 - (-1) ^ n else 2 ^ i : ℤ)
    · apply sum_congr rfl
      intro i _
      obtain ⟨s, rfl | rfl⟩ := n.even_or_odd' <;> simp [S, B (S _), pow_succ] <;> by_cases i = 1 <;> grind [Bool.toNat]
    rw [h]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext (_ | _ | _ | _ | n) <;> simp [pow_succ, mul_add, mul_sub, ← mul_assoc, coeff_X, ← map_ofNat C, -eq_intCast, D] <;> ring
  · intro n h
    simp [D, Nat.even_iff.2 h]
    ring
  · intro n h
    simp [D, Nat.odd_iff.2 h]
    ring
  · intro n h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
    simp [D]
    ring
  intro n h
  have p := Int.alternating_sum_range_choose_of_ne h.ne'
  have q := n.sum_range_choose
  zify at q
  simp [sum_range_succ, mul_sub, ← sum_mul, D, mul_comm] at *
  grind
