import OMAStatements.S_oeis_a211853
import Mathlib

open OMA.S_oeis_a211853 Fin Matrix Finset PowerSeries Function

def T (f : ℕ → ℕ → ℚ) (m e : ℕ) : ℚ := f m 1 + f m 0 + e * (f (m + 1) 0 + (m - 2) * f m 0)

theorem K : ∀ n (f : ℕ → ℕ → ℚ), (∀ k ≤ n, ∀ e, f k e = 0) → T^[2 * n + 5] f 1 1 = f (n + 4) 0 + (2 * n + 5) * f (n + 3) 1 + (n + 2) * (5 * n + 13) / 2 * f (n + 3) 0 + (n + 2) * (2 * n + 5) * (7 * n + 9) / 6 * f (n + 2) 1 + (n + 1) * (n + 2) * (43 * n ^ 2 + 185 * n + 192) / 24 * f (n + 2) 0 + (n + 1) * (n + 2) * (2 * n + 5) * (71 * n ^ 2 + 97 * n + 12) / 120 * f (n + 1) 1 + n * (n + 1) * (n + 2) * (499 * n ^ 3 + 2418 * n ^ 2 + 3443 * n + 1320) / 720 * f (n + 1) 0
  | 0, f, h => by
    simp [T]
    ring
  | n + 1, f, h => (K n (T (T f)) (by grind [T])).trans (by simp [T, h]; ring)

def W {N r} (n m : ℕ) (u v) (y : Fin r → Fin N) := (∀ i, y i ≤ m ∨ ∃ j < i, (y i : ℕ) ≤ y j + 1) ∧ noAllDiff (vecCons u (vecCons v y)) ∧ (n + 1 < m ∨ ∃ i, y i = n + 1)

theorem Z {N r n m} {u v w : Fin N} {y : Fin r → Fin N} : W n m u v (consEquiv (fun _ => Fin N) (w, y)) ↔ (w ≤ m ∧ ¬(u ≠ v ∧ v ≠ w ∧ u ≠ w)) ∧ W n (max m (w + 1)) v w y := by
  change W n m u v (vecCons w y) ↔ _
  simp [W, forall_fin_succ, exists_fin_succ, noAllDiff, or_assoc]
  grind

open Classical in
theorem D {N} (n) : ∀ r (m : ℕ) (u v : Fin N), u < m → v < m → m + r ≤ N → (∑ y : Fin r → Fin N, if W n m u v y then 1 else 0 : ℚ) = T^[r] (fun k _ => if n + 1 < k then 1 else 0) m (if u = v then 1 else 0)
  | 0, m, u, v, h₀, h, k => by simp [W, noAllDiff]
  | r + 1, m, u, v, h₀, h, k => by
    have d := D (N := N) n r
    rw [iterate_succ_apply', ← (consEquiv fun _ => Fin N).sum_comp, Fintype.sum_prod_type]
    generalize T^[r] _ = f at *
    trans ∑ w : Fin N, ((if w = v then f m 1 else 0) + if u = v then (if w = ⟨m, by lia⟩ then f (m + 1) 0 else 0) + (if w < m then f m 0 else 0) - (if w = v then f m 0 else 0) else if w = u then f m 0 else 0)
    · congr with w
      have := d (max m (w + 1)) v w
      by_cases g : w ≤ m ∧ ¬(u ≠ v ∧ v ≠ w ∧ u ≠ w) <;> simp only [Z, g, true_and, false_and, if_false, sum_const_zero] <;> grind
    · by_cases u = v <;> simp [*, sum_add_distrib, T, sum_ite, card_filter_val_lt, show m ≤ N by lia] <;> ring

theorem A (n) : (a n : ℚ) = T^[2 * n + 7] (fun k _ => if n + 1 < k then 1 else 0) 1 1 := by
  classical
  trans ∑ y : Fin (2 * n + 7) → Fin (2 * n + 8), if W n 1 0 0 y then 1 else 0
  · rw [a, ← sum_boole, ← (consEquiv fun _ => Fin (2 * n + 8)).sum_comp, Fintype.sum_prod_type, Fintype.sum_eq_single 0]
    · congr with y
      refine if_congr ?_ rfl rfl
      change good (vecCons 0 y) ↔ _
      simp [W, good, newInOrder, noAllDiff, forall_fin_succ (n := 2 * n + 7), forall_fin_succ (n := 2 * n + 8), exists_fin_succ (n := 2 * n + 7)]
      grind
    · simp +contextual [good, newInOrder, forall_fin_succ, consEquiv]
  · rw [D n _ _ _ _ (by simp) (by simp) (by lia)]
    simp

theorem OMA.solution : type_of% @OMA.S_oeis_a211853.main := by
  have h (n) := (A n).trans (K (n + 1) _ fun k _ _ => by simp; lia)
  refine ⟨?_, fun n k => ?_⟩
  · ring_nf
    ext (_ | _ | _ | _ | _ | _ | _ | _ | n) <;> simp [h, coeff_X, coeff_X_pow, coeff_mul_X_pow', -eq_ratCast, ← map_ofNat C] <;> ring
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' k
  qify
  simp [h]
  ring
