import OMAStatements.S_oeis_a303120
import Mathlib

open OMA.S_oeis_a303120 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a303120.main := by
  have p (N m : ℕ) (h : m ≤ N) : (∑ i ∈ Icc 1 m, i * (N - i) : ℕ) * (6 : ℚ) = m * (m + 1) * (3 * N - 2 * m - 1) := by
    induction m <;> simp_all [sum_Icc_succ_top]
    grind
  have c n : (a n : ℚ) = n ^ 2 * (-4 + 3 * (1 + (-1) ^ n) * n ^ 2 + 4 * n ^ 4) / 48 := by
    have := p (n ^ 2) (n ^ 2 / 2) (by grind)
    obtain ⟨m, rfl | rfl⟩ := n.even_or_odd' <;> simp_all [a, show (2 * m) ^ 2 / 2 = 2 * m ^ 2 by grind, show (2 * m + 1) ^ 2 / 2 = 2 * m ^ 2 + 2 * m by grind, pow_add] <;> grind
  refine ⟨fun n _ => c n, fun n h => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  qify
  simp [c]
  ring
