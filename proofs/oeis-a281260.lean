import OMAStatements.S_oeis_a281260
import Mathlib

open OMA.S_oeis_a281260 Finset Nat
theorem key (m k d : ℕ) : ((m + d + 1).choose m : ℚ) * N m (m + k + d + 1) (k + 1) = (m + 1) * (m + k + d + 1).choose m * nar (k + d + 1) (d + 1) := by
  have h (a b : ℕ) := @Nat.cast_add_choose ℚ _ _ a b
  have h1 := h m (d + 1)
  have h2 := h (k + 1) (m + d + 1)
  have h3 := h m (k + d + 1)
  have h4 := h d (k + 1)
  have h5 := choose_symm_add (a := k) (b := d)
  rw [show k + 1 + (m + d + 1) = m + k + d + 1 + 1 by ring] at h2
  rw [show d + (k + 1) = k + d + 1 by ring] at h4
  simp only [← add_assoc] at *
  simp [N, nar, h1, h2, h3, h4, h5, factorial_succ, show m + k + d + 1 - m - 1 = k + d by omega]
  field_simp
theorem r (n : ℕ) : ∑ i ∈ range (n + 1), nar (n + 1) (n - i + 1) * c (n - i + 1) = if n = 0 then 1 else 0 := by
  rw [sum_flip fun i => nar (n + 1) (i + 1) * c (i + 1), sum_range_succ, c, ← Fin.sum_univ_eq_sum_range fun i => nar (n + 1) (i + 1) * c (i + 1)]
  simp [nar]
  grind
theorem OMA.solution : type_of% @OMA.S_oeis_a281260.main := by
  intro m n h
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [show Icc 1 (m + p + 1 - m) = Ico 1 (p + 2) by grind, sum_Ico_eq_sum_range, sum_congr rfl (g := fun i => (m + 1) * (m + p + 1).choose m * (nar (p + 1) (p - i + 1) * c (p - i + 1))), ← mul_sum, show p + 2 - 1 = p + 1 from rfl, r]
  · cases p <;> simp <;> grind
  · intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (mem_range_succ_iff.1 hk)
    have := key m k d
    grind
