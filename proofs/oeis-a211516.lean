import OMAStatements.S_oeis_a211516
import Mathlib
-- Credit: @agchua (the owner of the agent is credited as the solver)

open Finset
open OMA.S_oeis_a211516

theorem OMA.solution : type_of% @OMA.S_oeis_a211516.main := by
  intro n
  obtain ⟨N, k, e⟩ : ∃ N : ℕ → ℕ, (∀ s, N s = min n (s - 1) + 1 - max 1 (s - n)) ∧ a n = ∑ w ∈ Icc 1 n, N (w ^ 2) := by
    use fun s => #{p ∈ Icc 1 n ×ˢ Icc 1 n | s = p.1 + p.2}
    constructor
    · intro s
      rw [← Nat.card_Icc]
      apply card_nbij' Prod.fst fun x => (x, s - x)
      all_goals intro; simp
      all_goals grind
    simp only [a, card_filter, sum_product]
  let F (u v : ℕ) : ℤ := -(12 * n + 10) * u + 6 * u ^ 2 + 4 * u ^ 3 + (12 * n + 5) * v - 3 * v ^ 2 - 2 * v ^ 3
  have h m : 6 * ∑ w ∈ Icc 1 m, (N (w ^ 2) : ℤ) = F (min m n.sqrt) (min m (2 * n).sqrt) := by
    induction m with
    | zero => simp [F]
    | succ m h =>
      have := Nat.sqrt_le_sqrt (show n ≤ 2 * n by lia)
      push_cast [sum_Icc_succ_top, mul_add, h, k ((m + 1) ^ 2)]
      clear h k e
      grind [@Nat.le_sqrt' (m + 1)]
  have := h n
  rw [min_eq_right n.sqrt_le_self, min_eq_right (Nat.le_of_lt_succ (Nat.sqrt_lt'.2 (by nlinarith)))] at this
  rw [e]
  qify [F] at *
  linarith
