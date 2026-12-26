import OMAStatements.S_oeis_a184679
import Mathlib
-- Source: OEIS A184679, https://oeis.org/A184679.

open OMA.S_oeis_a184679 Fin Matrix Finset PowerSeries

abbrev S := Fin 3 → Fin 2

def M : Matrix S S ℕ := .of fun s t => if ∀ j : Fin 2, (s j.castSucc : ℤ) * t j.succ - (s j.succ : ℤ) * t j.castSucc = 0 then 1 else 0

abbrev L := M.mulVecLin

theorem P : ∀ n (u : S → ℕ), ∑ t : Fin (n + 1) → S, u (t 0) * ∏ i : Fin n, M (t i.castSucc) (t i.succ) = u ⬝ᵥ (L ^ n) 1
  | 0, u => by simp [← (Equiv.funUnique (Fin 1) S).symm.sum_comp, dotProduct]
  | n + 1, u => by
    rw [← (consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type, sum_comm, pow_succ', Module.End.mul_apply, mulVecLin_apply, dotProduct_mulVec, ← P]
    simp [consEquiv, prod_univ_succ, ← mul_assoc, ← sum_mul]
    rfl

theorem A (n) : a n = 1 ⬝ᵥ (L ^ n) 1 := by
  rw [← P]
  trans Set.ncard (List.ofFn '' {t : Fin (n + 1) → S | IsSolution (List.ofFn t)})
  · change Set.ncard {l | _} = _
    congr
    ext l
    refine ⟨fun ⟨h, k⟩ => ?_, by rintro ⟨t, h, rfl⟩; exact ⟨by simp, h⟩⟩
    obtain ⟨t, rfl⟩ : ∃ t : Fin (n + 1) → S, List.ofFn t = l := ⟨fun i => l[i], List.ext_getElem (by simp [h]) (by simp [-List.ofFn_succ])⟩
    exact ⟨t, k, rfl⟩
  · classical
    rw [Set.ncard_image_of_injective _ List.ofFn_injective, Set.ncard_eq_toFinset_card', Set.toFinset_setOf, card_filter]
    congr with t
    simp only [M, of_apply, prod_boole, Pi.one_apply, one_mul]
    congr! 1
    exact List.isChain_ofFn.trans ⟨fun h i _ => h i (by lia), fun h i k => h ⟨i, by lia⟩ (mem_univ _)⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a184679.main := by
  have h (m : ℕ) := congrArg (1 ⬝ᵥ (L ^ m) ·) (show (L ^ 3) 1 + 12 • (L ^ 0) 1 = 5 • (L ^ 2) 1 by decide +kernel)
  simp only [map_add, map_smul, ← Module.End.mul_apply, ← pow_add, dotProduct_add, dotProduct_smul, ← A] at h
  have : a 0 = 8 ∧ a 1 = 28 ∧ a 2 = 128 ∧ a 3 = 544 := by simp only [A]; decide +kernel
  refine ⟨fun n k => by grind [h (n - 3)], ?_, fun n _ => ?_⟩
  · ring_nf
    ext (_ | _ | _ | n) <;> simp [this, coeff_X, coeff_X_pow, coeff_X_pow_mul', coeff_mul_X_pow', -eq_ratCast, ← map_ofNat C] <;> norm_num
    have := h (n + 1)
    qify at this
    grind
  have r := Real.sq_sqrt (show (0 : ℝ) ≤ 33 by simp)
  have q : √33 ≠ 0 := by simp
  induction n using Nat.strong_induction_on with | h n ih =>
  rcases n with _ | _ | _ | _ | n
  iterate 4 simp [this, zpow_sub₀]; grind
  have := h (n + 1)
  rify at this
  simp [ih, zpow_sub₀, pow_succ, pow_add, zpow_add₀, add_assoc] at this ⊢
  clear ih
  field_simp at this ⊢
  grind
