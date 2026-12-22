import OMAStatements.S_oeis_a281216
import Mathlib

-- Robert Price introduced the sequence, and Colin Barker conjectured its formulas.
-- Source: https://oeis.org/A281216

open OMA.S_oeis_a281216 PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a281216.main := by
  have : ∀ c d e f g : Bool, (342).testBit (c.toNat+2*(d.toNat+e.toNat+f.toNat+g.toNat)) = (c ^^ (d∨e∨f∨g:)) := by decide
  have s n : ∀ x y : ℤ, state n x y ↔ let r := x.natAbs+y.natAbs; r≤n∧(4∣n-r∨¬2∣n∧¬4∣n+1-r) := by
    induction n <;> intro x y <;> simp [state, *] <;> grind (splits := 30)
  have t n : a (n+2) = 4*a n + n*2%4 + n/2%2 := by
    simp [a, sum_range_succ', mul_sum, mul_add]
    grind
  have : a 0 = 1 ∧ a 1 = 3 := by decide
  constructor; swap
  ext n; revert n
  all_goals rintro (_|_|_|_|_|_|n) <;> simp [sq, mul_add, mul_sub, ← mul_assoc, -eq_intCast, ← map_ofNat C] <;> grind
