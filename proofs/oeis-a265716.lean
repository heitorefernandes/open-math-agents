import OMAStatements.S_oeis_a265716
import Mathlib

open OMA.S_oeis_a265716 Nat

theorem OMA.solution : type_of% @OMA.S_oeis_a265716.main := by
  intro n
  by_cases h : n = 0
  · simp [h, a, impl, A003817]
  have t : size (2 * n) = size n + 1 := by
    simpa [shiftLeft_eq, mul_comm] using size_shiftLeft h 1
  have l := lt_size_self n
  have := testBit_of_two_pow_le_and_two_pow_add_one_gt (lt_size.1 (Nat.sub_one_lt (size_pos.2 (pos_of_ne_zero h)).ne')) (by grind)
  rw [a, impl, A003817, if_neg h, t, Nat.sub_sub, Nat.sub_sub, add_comm 1]
  apply eq_of_testBit_eq
  rintro (_ | i) <;> grind [testBit_lor, testBit_two_pow_sub_succ, testBit_succ]
