import OMAStatements.S_oeis_a262735
import Mathlib

open OMA.S_oeis_a262735 Polynomial Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a262735.main := fun n => by
  let S N : ℤ[X] := ∑ m ∈ range N, (X ^ 2 * (1 + X + X ^ 2)) ^ m
  have h N : S (N + 1) = X ^ 2 * S N + X ^ 3 * S N + X ^ 4 * S N + 1 := by
    simp [S, geom_sum_succ]
    ring
  have c N : ∀ n < N, (S N).coeff (2 * n) = a (n + 1) ∧
      (S N).coeff (2 * n + 1) = a (n + 3) - a (n + 2) - a (n + 1) := by
    induction N <;> rintro (_ | _ | n) _ <;> simp_all [coeff_X_pow_mul', coeff_one] <;> grind [a]
  rw [← (c _ n n.lt_succ_self).1, finsetSum_coeff, ← sum_flip]
  refine (sum_subset_zero_on_sdiff (by grind) (fun x _ => coeff_eq_zero_of_natDegree_lt ((by compute_degree : _ ≤ (n - x) * 4).trans_lt (by grind))) ?_).symm
  simp [T, mul_pow, ← pow_mul, coeff_X_pow_mul']
  grind
