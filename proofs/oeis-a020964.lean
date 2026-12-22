import OMAStatements.S_oeis_a020964
import Mathlib

open OMA.S_oeis_a020964 PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a020964.main := by
  obtain ⟨x, e⟩ : ∃ x, x = 1 + √2 := ⟨_, rfl⟩
  have h : x ^ 2 = 2 * x + 1 := by grind [Real.sq_sqrt]
  have l : 7 / 3 < x := by nlinarith [Real.sqrt_nonneg 2]
  have m : x < 5 / 2 := by nlinarith
  have i : x⁻¹ = x - 2 := by grind
  have t n : a n = ∑ k ∈ range (n + 1), ⌊3 * x ^ ((n : ℤ) - (k + 1))⌋ := by
    rw [a, ← e]
    refine tsum_eq_sum fun k hk => Int.floor_eq_zero_iff.2 ⟨by positivity, ?_⟩
    have := zpow_le_zpow_right₀ (by grind : 1 ≤ x) (by grind : (n : ℤ) - (k + 1) ≤ -2)
    simp [← inv_pow, i] at this
    grind
  have s n : (a (n + 1) : ℝ) = a n + ⌊3 * x ^ n⌋ := by simp [t, sum_range_succ' _ (n + 1)]
  have z : a 0 = 1 ∧ ⌊3 * x⌋ = 7 := by
    norm_num [t, Int.floor_eq_iff]
    grind
  let F k := 3 * x ^ k + 3 * (2 - x) ^ k - (1 + (-1) ^ k) / 2
  have q : ∀ k, ∃ z : ℤ, z = F k := Nat.twoStepInduction ⟨5, by grind⟩ ⟨6, by grind⟩ fun k ⟨u, p⟩ ⟨v, q⟩ => ⟨2 * v + u + 1 - (-1) ^ k, by grind⟩
  have c k (j : 2 ≤ k) : ⌊3 * x ^ k⌋ = F k := by
    obtain ⟨z, q⟩ := q k
    have p := pow_le_pow_right₀ (by grind : 1 ≤ x) j
    have r : (-1) ^ k = x ^ k * (2 - x) ^ k := by rw [← mul_pow]; congr; grind
    rw [← q, Int.floor_eq_iff.2 (by obtain h | h := neg_one_pow_eq_or ℝ k <;> simp only [F, h] at q r <;> constructor <;> nlinarith)]
  refine ⟨fun n _ => ?_, .trans (by rw [← mul_assoc, invOfUnit_mul _ _ (by simp), one_mul]) (congrArg _ (PowerSeries.ext fun n => ?_ : _ * mk a = _))⟩ <;> rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> simp [pow_succ', sub_mul, add_mul, mul_assoc, coeff_X, -eq_intCast] <;> rify <;> simp [s, z, c, F] <;> ring_nf <;> grind
