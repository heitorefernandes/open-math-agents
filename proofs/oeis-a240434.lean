import OMAStatements.S_oeis_a240434
import Mathlib

open Finset PowerSeries
open OMA.S_oeis_a240434

theorem OMA.solution : type_of% @OMA.S_oeis_a240434.main := by
  have h n : ∀ c : ℕ, ∑ k ∈ range (n + 1), n.choose k * evenSquareSum (k + c) = 2 ^ n * (2 * c + n + 1) * ((2 * c + n + 1) ^ 2 + 3 * n - 1) / 6 := by
    induction n with intro c
    | zero =>
      induction c <;> simp_all [evenSquareSum, sum_range_succ] <;> grind
    | succ n h =>
      rw [sum_choose_succ_mul fun i _ => evenSquareSum (i + c), h]
      simp [add_assoc, add_comm 1, h]
      ring
  have k n : a n = _ := h n 0
  constructor
  · rintro (_ | n) <;> grind
  ext (_ | _ | _ | _ | n) <;> simp [pow_succ, mul_add, mul_sub, ← mul_assoc, coeff_X, ← map_ofNat C, k] <;> grind
