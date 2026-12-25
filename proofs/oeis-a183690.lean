import OMAStatements.S_oeis_a183690
import Mathlib

open PowerSeries List
open OMA.S_oeis_a183690

def c (n r) := (extensions n r).length

theorem e (n r) : c (n + 1) r = ((neighbors r).map (c n)).sum := by
  simp [c, extensions, length_flatMap]
  rfl

theorem R (n) : c (n + 3) = fun r => 5 * c (n + 2) r + 8 * c (n + 1) r := by
  induction n with
  | zero => decide +kernel
  | succ n h =>
    funext r
    rw [e (n + 3), e (n + 2), e (n + 1)]
    simp [h, sum_map_add, sum_map_mul_left]

theorem OMA.solution : type_of% @OMA.S_oeis_a183690.main := by
  have A n : a (n + 3) = 5 * a (n + 2) + 8 * a (n + 1) := by
    have h n : a n = (rows.map (c n)).sum := by
      simp [a, length_flatMap]
      rfl
    simp [h, R, sum_map_add, sum_map_mul_left]
  have p : a 1 = 50 := by decide +kernel
  have q : a 2 = 314 := by decide +kernel
  constructor
  · ext (_ | _ | _ | n) <;> simp [series, pow_succ, mul_add, mul_sub, ← mul_assoc, coeff_X, ← map_ofNat C, p, q, A] <;> grind
  intro n h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
  have s : √57 ^ 2 = 57 := by simp
  have : √57 ≠ 0 := by simp
  generalize √57 = t at *
  induction n using Nat.twoStepInduction with
  | more n h k => simp_all [A, pow_succ]; field_simp; grind
  | _ => simp [p, q]; grind
