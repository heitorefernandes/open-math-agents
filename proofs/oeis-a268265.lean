import OMAStatements.S_oeis_a268265
import Mathlib

open OMA.S_oeis_a268265 Fin Finset PowerSeries Matrix

variable {n : ℕ}

def K (n : ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 1
  | r + 1, m, p => m * K n r m 0 + K n r m m + (n - m) * K n r m (m + 1) + if p = m then K n r (m + 1) 0 - K n r m m else if m < p then -K n r m (m + 1) else 0

theorem N {m} (f : (Fin (m + 1) → Fin (n + 1)) → ℤ) : ∑ x, f x = ∑ v, ∑ y, f (vecCons v y) := by
  rw [← (consEquiv fun _ => Fin (n + 1)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem W (r m) : ∀ N : ℕ, ∑ v : Fin N, K n r m v = if N ≤ m then N * K n r m 0 else m * K n r m 0 + K n r m m + (N - 1 - m) * K n r m (m + 1)
  | 0 => by simp
  | N + 1 => by
    have := W r m N
    cases r <;> grind [K, sum_univ_castSucc]

theorem P : ∀ (r m : ℕ) (p : Fin (n + 1)), 2 * m + r + (if p = m then 1 else 0) ≤ 2 * n + 3 → (∑ y : Fin r → Fin (n + 1), if rgsB m (repsL (p :: List.ofFn fun i => (y i : ℕ))) then 1 else 0) = K n r m p
  | 0, m, p, _ => by simp [K, repsL, rgsB]
  | r + 1, m, p, h => by
    trans ∑ v : Fin (n + 1), (K n r m v + if v = p then K n (r + 1) m p - ∑ v : Fin (n + 1), K n r m v else 0)
    · rw [N]
      congr with v
      have q := P r m v
      have q' := P r (max m (v + 1)) v
      by_cases e : p = v
      · subst e
        by_cases h : p ≤ m <;> simp [-sum_boole, repsL, rgsB, h, W, K] <;> cases r <;> grind (splits := 20) [K]
      · simp [-sum_boole, repsL, Ne.symm e, Fin.ext_iff.not.1 e]
        grind
    simp [sum_add_distrib]

theorem B (h : 2 ≤ n) : (a n : ℤ) = n ^ 7 + n ^ 6 + 6 * n ^ 5 + 5 * n ^ 4 + 20 * n ^ 3 + 12 * n ^ 2 + 20 * n + 5 := by
  trans ∑ v : Fin (n + 1), K n 6 0 v
  · simp [← P 6 0 _ (by grind : 2 * 0 + 6 + _ ≤ 2 * n + 3), good, a, card_filter, N (m := 6), -sum_boole]
    rfl
  rw [W]
  simp [K]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a268265.main := by
  have h := @B
  have k : a 1 = 65 := by decide +kernel
  generalize a = f at *
  constructor
  · intros
    simp (disch := lia) [h, Nat.cast_sub]
    ring
  ring_nf
  ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;> simp [coeff_X, coeff_X_pow, coeff_mul_X_pow', -eq_intCast, ← map_ofNat C, h, k] <;> ring
