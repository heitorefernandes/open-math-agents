import OMAStatements.S_oeis_a213203
import Mathlib

open OMA.S_oeis_a213203 Nat

theorem OMA.solution : type_of% @OMA.S_oeis_a213203.main := by
  have T (n N : ℕ) : (∑ k ∈ Finset.Icc 1 N, if n ∣ k then -(k : ℤ) else k) * 2 = N * (N + 1) - 2 * n * (N / n : ℕ) * ((N / n : ℕ) + 1) := by
    induction N with
    | zero => simp
    | succ N h =>
      rw [Finset.sum_Icc_succ_top (by simp), add_mul, h, Nat.succ_div]
      split_ifs with q
      · have := Nat.div_mul_cancel q
        rw [Nat.succ_div_of_dvd q] at this
        grind
      · grind
  have A k : (a (k + 1) : ℚ) = (k + 1) * k ! * (k ! * (k - 1) - 1) / 2 := by
    have h := T (k + 1) ((k + 1)!)
    rw [← a, factorial_succ, Nat.mul_div_cancel_left _ k.succ_pos] at h
    qify at h
    grind
  intro n h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  qify
  simp [A, factorial_succ]
  ring
