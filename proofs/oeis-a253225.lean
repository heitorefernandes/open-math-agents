import OMAStatements.S_oeis_a253225
import Mathlib

open OMA.S_oeis_a253225 Fin Matrix Finset PowerSeries

abbrev S := Fin 3 → Fin 2

abbrev G (s t : S) := ∀ j j' j'' : Fin 3, j'.val = j.val + 1 → j''.val = j'.val + 1 → min (s j : ℤ) (t j') - min (s j' : ℤ) (t j) ≤ min (s j' : ℤ) (t j'') - min (s j'' : ℤ) (t j')

abbrev H (s t w : S) := ∀ j j' : Fin 3, j'.val = j.val + 1 → max (s j : ℤ) (t j') - max (s j' : ℤ) (t j) ≤ max (t j : ℤ) (w j') - max (t j' : ℤ) (w j)

def F : ℕ → S → S → ℕ
  | 0, _, _ => 1
  | r + 1, s, t => ∑ w, if G t w ∧ H s t w then F r t w else 0

theorem Q : ∀ r s t, F (r + 7) s t + 8 * F (r + 5) s t = 5 * F (r + 6) s t + 4 * F (r + 4) s t
  | 0 => by decide +kernel
  | r + 1 => fun s t => by
    rw [F, F, F, F]
    simp only [mul_sum, ← sum_add_distrib]
    congr with w
    split_ifs
    · exact Q r t w
    · rfl

def V {r} (s t : S) (y : Fin r → S) := ∀ i : Fin r, G (vecCons t y i.castSucc) (y i) ∧ H (vecCons s (vecCons t y) i.castSucc.castSucc) (vecCons t y i.castSucc) (y i)

open Classical in
theorem K : ∀ r s t, (∑ y : Fin r → S, if V s t y then 1 else 0) = F r s t
  | 0, s, t => by simp [V, F]
  | r + 1, s, t => by
    rw [← (consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type, F]
    congr with w
    have z (y : Fin r → S) : V s t (vecCons w y) ↔ (G t w ∧ H s t w) ∧ V t w y := by
      simp only [V, forall_fin_succ (n := r)]
      rfl
    change (∑ y, if V s t (vecCons w y) then 1 else 0) = _
    simp only [z, ite_and, ← K r]
    split_ifs <;> simp

theorem A (n) : a (n + 1) = ∑ s, ∑ t, if G s t then F n s t else 0 := by
  classical
  rw [a, card_filter, ← (consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type]
  congr with s
  rw [← (consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type]
  congr with t
  trans ∑ y : Fin n → S, if G s t ∧ V s t y then 1 else 0
  · congr with y
    exact if_congr ⟨fun h => ⟨h.1 0 1 rfl, fun i => ⟨h.1 i.succ.castSucc i.succ.succ rfl, h.2 i.castSucc.castSucc i.succ.castSucc i.succ.succ rfl rfl⟩⟩, fun h => ⟨fun | ⟨0, _⟩, ⟨_, q⟩, rfl => h.1 | ⟨i + 1, _⟩, ⟨_, q⟩, rfl => (h.2 ⟨i, by lia⟩).1, fun | ⟨i, _⟩, ⟨_, _⟩, ⟨_, q⟩, rfl, rfl => (h.2 ⟨i, by lia⟩).2⟩⟩ rfl rfl
  simp only [ite_and, ← K]
  split_ifs <;> simp

theorem OMA.solution : type_of% @OMA.S_oeis_a253225.main := by
  have h m : a (m + 8) + 8 * a (m + 6) = 5 * a (m + 7) + 4 * a (m + 5) := by
    simp only [A, mul_sum, ← sum_add_distrib]
    congr with s
    congr with t
    split_ifs
    · exact Q m s t
    · rfl
  have : a 1 = 47 ∧ a 2 = 132 ∧ a 3 = 306 ∧ a 4 = 742 ∧ a 5 = 1775 ∧ a 6 = 4158 ∧ a 7 = 9551 := by simp only [A]; decide +kernel
  have e (n : ℕ) (k : 4 < n) : (a n : ℚ) = 19 + 377 * 2 ^ ((n : ℤ) - 6) + 627 * 2 ^ ((n : ℤ) - 6) * n := by
    induction n using Nat.strong_induction_on with | h n ih =>
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n
    iterate 5 simp at k
    iterate 3 norm_num [this]
    have := h n
    qify at this
    simp [ih, zpow_sub₀, zpow_add₀, pow_succ, add_assoc] at this ⊢
    grind
  refine ⟨?_, e⟩
  ring_nf
  ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;> simp [this, e, zpow_sub₀, zpow_add₀, pow_succ, coeff_X, coeff_X_pow, coeff_mul_X_pow', -eq_ratCast, ← map_ofNat C] <;> ring
