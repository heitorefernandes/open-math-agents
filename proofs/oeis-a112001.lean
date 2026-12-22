import OMAStatements.S_oeis_a112001
import Mathlib

open OMA.S_oeis_a112001

theorem OMA.solution : type_of% @OMA.S_oeis_a112001.main := by
  have z m : T (m + 2) 0 = -(2 * ((m : ℤ) + 2) - 1) * T (m + 1) 0 := rfl
  have e m k (h : k ≤ m) : (T (m + 2) (k + 1) : ℚ) = (k - 2 * m - 2) * (T (m + 1) (k + 1) + T (m + 1) k) := by
    rw [T, if_neg (by omega)]
    push_cast
    ring
  have A m : (T (m + 1) 1 : ℚ) = 2 * m / 3 * T (m + 1) 0 := by
    induction m
    · simp [T]
    · rw [e _ _ (by omega)]
      simp [z, *]
      ring
  have B m : (T (m + 2) 2 : ℚ) = -(m + 1) * m * (4 * m + 5) / 9 * T (m + 1) 0 := by
    induction m
    · simp [T]
    · rw [e _ _ (by omega)]
      simp [z, A, *]
      ring
  have C m : (T (m + 3) 3 : ℚ) = -2 * (m + 1) * m * (20 * m ^ 2 + 75 * m + 67) / 405 * T (m + 2) 0 := by
    induction m
    · simp [T]
    · rw [e _ _ (by omega)]
      simp [z, B, *]
      ring
  rintro (_ | n) h
  · simp at h
  erw [a, a, C (n + 2), C (n + 1)]
  simp [z]
  ring
