import OMAStatements.S_oeis_a235282
import Mathlib

open OMA.S_oeis_a235282 Fin Matrix Finset PowerSeries

abbrev S := Fin 2 → Fin 4

def M : Matrix S S ℕ := .of fun s t => if (s 0 : ℕ) + t 1 = s 1 + t 0 + 4 ∨ (s 1 : ℕ) + t 0 = s 0 + t 1 + 4 then 1 else 0

abbrev L := M.mulVecLin

theorem P : ∀ n (u : S → ℕ), ∑ t : Fin (n + 1) → S, u (t 0) * ∏ i : Fin n, M (t i.castSucc) (t i.succ) = u ⬝ᵥ (L ^ n) 1
  | 0, u => by simp [← (Equiv.funUnique (Fin 1) S).symm.sum_comp, dotProduct]
  | n + 1, u => by
    rw [← (consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type, sum_comm, pow_succ', Module.End.mul_apply, mulVecLin_apply, dotProduct_mulVec, ← P]
    simp [consEquiv, prod_univ_succ, ← mul_assoc, ← sum_mul]
    rfl

theorem A (n) : a n = 1 ⬝ᵥ (L ^ n) 1 := by
  classical
  rw [← P, a, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
  congr with t
  simp [M, prod_boole, BlockOK]
  congr

theorem OMA.solution : type_of% @OMA.S_oeis_a235282.main := by
  have h (m : ℕ) := congrArg (1 ⬝ᵥ (L ^ m) ·) (show (L ^ 4) 1 + 6 • (L ^ 1) 1 = 2 • (L ^ 3) 1 + 3 • (L ^ 2) 1 by decide +kernel)
  simp only [map_add, map_smul, ← Module.End.mul_apply, ← pow_add, dotProduct_add, dotProduct_smul, ← A] at h
  have : a 1 = 20 ∧ a 2 = 40 ∧ a 3 = 68 := by simp only [A]; decide +kernel
  refine ⟨fun n k => by grind [h (n - 4)], (PowerSeries.eq_mul_inv_iff_mul_eq (by simp)).2 ?_, fun n k => ?_⟩
  · ring_nf
    ext (_ | _ | _ | _ | n) <;> simp [this, coeff_X, coeff_X_pow, coeff_X_pow_mul', coeff_mul_X_pow', -eq_ratCast, ← map_ofNat C] <;> norm_num
    have := h n
    qify at this
    grind
  have r := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by simp)
  have q : √3 ≠ 0 := by simp
  have z : (3 : ℝ) ^ (((-1 : ℝ) + n) / 2) = √3 ^ n / √3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by simp), ← Real.rpow_sub (by simp)]
    ring_nf
  rw [z]
  clear z
  induction n using Nat.strong_induction_on with | h n ih =>
  rcases n with _ | _ | _ | _ | n
  · simp at *
  iterate 3 simp [this]; grind
  have := h n
  rify at this
  simp [ih, pow_succ, pow_add, add_assoc] at this ⊢
  clear ih
  field_simp at this ⊢
  grind
