import OMAStatements.S_oeis_a106249
import Mathlib

open OMA.S_oeis_a106249 PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a106249.main := by
  have j k : jacobiSym (2 ^ k) (2 * k + 1) = if k % 4 = 1 then -1 else 1 := by
    rw [jacobiSym.pow_left, jacobiSym.at_two (odd_two_mul_add_one k), ZMod.χ₈_nat_eq_if_mod_eight]
    obtain ⟨m, rfl | rfl⟩ := k.even_or_odd' <;> simp [pow_mul, pow_succ] <;> grind
  have : mk (fun n => ∑ k ∈ range (n + 1), jacobiSym (2 ^ k) (2 * k + 1)) * den = num := by
    ext (_ | _ | _ | _ | _ | n) <;> simp [den, num, j, sum_range_succ, pow_succ, mul_add, mul_sub, ← mul_assoc, coeff_X] <;> grind
  intro n
  rw [a, gf, ← this, mul_assoc, mul_invOfUnit _ _ (by simp [den])]
  simp
