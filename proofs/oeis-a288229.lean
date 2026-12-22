import OMAStatements.S_oeis_a288229
import Mathlib

open OMA.S_oeis_a288229 PowerSeries Finset Real


theorem OMA.solution : type_of% @OMA.S_oeis_a288229.main := by
  let r := π / 2
  let T := (1 + X + X + X * X) * denominator r
  have f : ∀ k < 5, weight r k = (3 * (k + 1) / 2 : ℤ) := fun k _ => congrArg _ (Int.floor_eq_iff.2 (by
    interval_cases k <;> grind [pi_gt_d2, pi_lt_d2]))
  have b : ∀ n > 1, coeff n T ≤ 1
    | n + 2, _ => by
      let y := (n + 2) * r
      have k z := And.intro (Int.le_floor_add (y - z) (y + z)) (Int.le_floor_add_floor (y - z) (y + z))
      qify at k
      cases neg_one_pow_eq_or ℚ n <;> simp [*, pow_succ, T, denominator, add_mul, mul_assoc, weight] <;> grind [k r, k 0]
  refine fun m n => (n.strongRec fun n H => ?_ : 0 < a r n ∧ (∀ m < n, a r m < a r n) ∧ ∑ i ∈ range n, a r i ≤ 2 * a r n).2.1 m
  have := congr(coeff n $(mul_comm T _ ▸ (eq_mul_inv_iff_mul_eq (by simp [denominator, f])).2 rfl))
  have := H (n - 1)
  have := sum_le_sum (s := range (n - 4)) fun i _ => mul_le_of_le_one_right (H i (by grind)).1.le (b (n - i) (by grind))
  rcases n with _ | _ | _ | _ | n <;> simp [↓coeff_mul _ _ T, ↓← a.eq_1, Nat.sum_antidiagonal_eq_sum_range_succ_mk, add_assoc, sum_range_succ, coeff_X, T, denominator, add_mul, mul_assoc, f] at * <;> grind [sum_range_succ]
