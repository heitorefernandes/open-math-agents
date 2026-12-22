import OMAStatements.S_oeis_a097154
import Mathlib

-- Proof of oeis-a097154
-- Credit: @lettucrisp

open OMA.S_oeis_a097154 Nat
theorem OMA.solution : type_of% @OMA.S_oeis_a097154.main := by
  ext x
  refine ⟨fun h => ?_, by rintro (rfl|rfl) <;> decide⟩
  by_cases h0 : x = 0 <;> simp [h0]
  have z := getLast_digit_ne_zero 10 h0
  have := ofDigits_digits 10 x
  have c := @digits_lt_base 10 x
  have l i (h : i ∈ digits 10 x) := List.le_max_of_le' 0 h le_rfl
  have k := List.max_le_of_forall_le (digits 10 x) 9 (by grind)
  have p M := @ofDigits_lt_base_pow_length 10 M (by simp)
  induction hL : digits 10 x using List.bidirectionalRec <;> simp [f, reverse, maxDigit, hL, ofDigits_append, ofDigits_cons] at *
  · grind
  · grind
  rename_i d M a _
  have := p M (by grind)
  have := p M.reverse (by grind)
  have : ofDigits 10 M.reverse = 0 ∧ ofDigits 10 M + 1 = 10^M.length := by
    simp at this
    have := c.2 a (by simp)
    have := c.1
    interval_cases a <;> interval_cases d <;> omega
  cases M <;> simp_all [ofDigits_append, ofDigits_cons] <;> grind
