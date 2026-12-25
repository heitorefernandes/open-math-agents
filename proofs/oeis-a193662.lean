import OMAStatements.S_oeis_a193662
import Mathlib

open Polynomial Finset
open OMA.S_oeis_a193662

theorem D : ∀ n j, (L (n + 1)).coeff (j + n + 1) = if j = 0 then 1 else 0
  | 0, j | 1, j => by simp [L, coeff_X]
  | n + 2, j => by
    rw [L, coeff_add, coeff_X_mul]
    grind [D (n + 1) j, D n (j + 2)]

noncomputable def f (m) (P : ℤ[X]) := ∑ p ∈ antidiagonal m, P.coeff p.1 * r p.2

theorem OMA.solution : type_of% @OMA.S_oeis_a193662.main := by
  have R k : r (k + 2) = 2 * r (k + 1) := by rw [r]; simp [Fin.sum_univ_succ, r, two_mul]
  have Z : r 0 = 1 ∧ r 1 = 1 := by simp [r]
  have S m P : f (m + 2) P = 2 * f (m + 1) P + P.coeff (m + 2) - P.coeff (m + 1) := by
    simp [f, Nat.sum_antidiagonal_succ', R, mul_add, mul_sum, mul_left_comm, Z]
    ring
  have h n : a n = f n (L n) := by rw [f, Nat.sum_antidiagonal_eq_sum_range_succ_mk, a]
  have T n : a (n + 3) = a (n + 2) + 4 * a (n + 1) - 2 := by
    have : f (n + 3) (L (n + 3)) = f (n + 2) (L (n + 2)) + f (n + 3) (L (n + 1)) := by
      simp [f, L, add_mul, sum_add_distrib, Nat.sum_antidiagonal_succ]
    grind [D n 0, D n 1, D n 2]
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  grind
