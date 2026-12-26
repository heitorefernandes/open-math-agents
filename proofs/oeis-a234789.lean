import OMAStatements.S_oeis_a234789
import Mathlib

open OMA.S_oeis_a234789 Fin Matrix Finset PowerSeries

abbrev S := Fin 2 → Fin 4

def M : Matrix S S ℕ := .of fun s t => if validBlock (s 0) (s 1) (t 0) (t 1) then 1 else 0

abbrev L := M.mulVecLin

theorem P : ∀ n (u : S → ℕ), ∑ t : Fin (n + 1) → S, u (t 0) * ∏ i : Fin n, M (t i.castSucc) (t i.succ) = u ⬝ᵥ (L ^ n) 1
  | 0, u => by simp [← (Equiv.funUnique (Fin 1) S).symm.sum_comp, dotProduct]
  | n + 1, u => by
    rw [← (consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type, sum_comm, pow_succ', Module.End.mul_apply, mulVecLin_apply, dotProduct_mulVec, ← P]
    simp [consEquiv, prod_univ_succ, ← mul_assoc, ← sum_mul]
    rfl

theorem A (n) : A234789 n = 1 ⬝ᵥ (L ^ n) 1 := by
  rw [← P, A234789, card_filter, ← (Equiv.curry _ _ _).symm.sum_comp]
  congr with t
  simp [M, prod_boole]
  rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a234789.main := by
  have h (m : ℕ) := congrArg (1 ⬝ᵥ (L ^ m) ·) (show (L ^ 3) 1 + 36 • (L ^ 1) 1 = 15 • (L ^ 2) 1 + 20 • (L ^ 0) 1 by decide +kernel)
  simp only [map_add, map_smul, ← Module.End.mul_apply, ← pow_add, dotProduct_add, dotProduct_smul, ← A] at h
  have : A234789 0 = 16 ∧ A234789 1 = 204 ∧ A234789 2 = 2504 ∧ A234789 3 = 30536 := by simp only [A]; decide +kernel
  constructor
  · ring_nf
    ext (_ | _ | _ | _ | n) <;> simp [this, coeff_X, coeff_X_pow, coeff_X_pow_mul', coeff_mul_X_pow', -eq_intCast, ← map_ofNat C]
    grind
  have r := Real.sq_sqrt (show (0 : ℝ) ≤ 129 by simp)
  have q : √129 ≠ 0 := by simp
  intro n _
  induction n using Nat.strong_induction_on with | h n ih =>
  rcases n with _ | _ | _ | _ | n
  iterate 4 simp [this, zpow_sub₀]; grind
  have := h (n + 1)
  rify at this
  simp [ih, zpow_sub₀, pow_succ, pow_add, zpow_add₀, add_assoc] at this ⊢
  clear ih h
  field_simp at this ⊢
  grind
