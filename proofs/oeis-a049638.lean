import OMAStatements.S_oeis_a049638
import Mathlib

open PowerSeries Finset
open OMA.S_oeis_a049638

theorem OMA.solution : type_of% @OMA.S_oeis_a049638.main := by
  have g (i : ℕ) : (∑ j ∈ range 5, if 1 < i.gcd j then 1 else 0 : ℤ) = (if 1 < i then 1 else 0) + (if i % 2 = 0 then 2 else 0) + if i % 3 = 0 then 1 else 0 := by
    simp only [sum_range_succ, Nat.gcd_comm i, Nat.gcd_rec _ i, show i % 2 = i % 4 % 2 by lia]
    have := Nat.mod_lt i three_pos
    have := Nat.mod_lt i four_pos
    interval_cases i % 3 <;> interval_cases i % 4 <;> simp <;> ring
  ext (_ | _ | _ | _ | _ | _ | n) <;> simp [pow_succ, mul_add, mul_sub, ← mul_assoc, coeff_X, ← map_ofNat C, a, T, g, sum_range_succ] <;> grind
