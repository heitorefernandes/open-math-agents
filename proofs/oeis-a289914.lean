import OMAStatements.S_oeis_a289914
import Mathlib

open OMA.S_oeis_a289914 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a289914.main := by
  have w (x y : ℝ) (h : y = x + 7) : (round y : ℚ) = round x + 7 := by simp [h]
  have h : 1 + X ^ 1 + X ^ 5 + X ^ 6 = (1 - X ^ 1 - X ^ 1 + X ^ 2 - X ^ 3 - X ^ 3 + X ^ 4) * (denominator (7 / 5))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq (by norm_num [denominator, weight])]
    ext (_ | _ | _ | _ | _ | _ | _ | n) <;> norm_num [denominator, weight, pow_succ', add_mul, mul_assoc, coeff_X]
    grind
  simp only [PowerSeries.ext_iff, add_mul, sub_mul, coeff_X_pow_mul', coeff_X_pow, coeff_one, map_add, map_sub, one_mul, ← a.eq_1] at h
  exact strictMono_nat_of_lt_succ fun n => (n.strongRec (by grind) : 0 < a (7 / 5) n ∧ a _ n < a _ (n + 1)).2
