import OMAStatements.S_oeis_a289261
import Mathlib

open OMA.S_oeis_a289261 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a289261.main := by
  have w (x y : ℝ) (h : y = x + 13) : (⌊y⌋ : ℚ) = ⌊x⌋ + 13 := by simp [h]
  have h : 1 + X ^ 1 + X ^ 1 + X ^ 2 - X ^ 8 - X ^ 9 - X ^ 9 - X ^ 10 = (1 - X ^ 1 - X ^ 2 - X ^ 3 + X ^ 5 + X ^ 6 - X ^ 8 - X ^ 8) * (denominator (13 / 8))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq (by norm_num [denominator, weight])]
    ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;> norm_num [denominator, weight, pow_succ', add_mul, sub_mul, mul_assoc, coeff_X]
    grind
  simp only [PowerSeries.ext_iff, add_mul, sub_mul, coeff_X_pow_mul', coeff_X_pow, coeff_one, map_add, map_sub, one_mul, ← a.eq_1] at h
  exact strictMono_nat_of_lt_succ fun n => (n.strongRec fun n _ => by grind [h 0, h (n + 1)] : 0 < a (13 / 8) n ∧ a _ n < a _ (n + 1)).2
