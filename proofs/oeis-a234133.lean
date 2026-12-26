import OMAStatements.S_oeis_a234133
import Mathlib

open OMA.S_oeis_a234133 Fin Matrix Finset PowerSeries

abbrev S := Fin 2 → Fin 4

def M : Matrix S S ℕ := .of fun s t => if validBlock (s 0) (s 1) (t 0) (t 1) then 1 else 0

abbrev L := M.mulVecLin

theorem P : ∀ n (u : S → ℕ), ∑ t : Fin (n + 1) → S, u (t 0) * ∏ i : Fin n, M (t i.castSucc) (t i.succ) = u ⬝ᵥ (L ^ n) 1
  | 0, u => by simp [← (Equiv.funUnique (Fin 1) S).symm.sum_comp, dotProduct]
  | n + 1, u => by
    rw [← (consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type, sum_comm, pow_succ', Module.End.mul_apply, mulVecLin_apply, dotProduct_mulVec, ← P]
    simp [consEquiv, prod_univ_succ, ← mul_assoc, ← sum_mul]
    rfl

theorem A (n) : A234133 n = 1 ⬝ᵥ (L ^ n) 1 := by
  rw [← P, A234133, card_filter, ← (Equiv.curry _ _ _).symm.sum_comp]
  congr with t
  simp [M, prod_boole]
  rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a234133.main := by
  have h (m : ℕ) := congrArg (1 ⬝ᵥ (L ^ m) ·) (show (L ^ 4) 1 + 16 • (L ^ 1) 1 = 2 • (L ^ 3) 1 + 8 • (L ^ 2) 1 by decide +kernel)
  simp only [map_add, map_smul, ← Module.End.mul_apply, ← pow_add, dotProduct_add, dotProduct_smul, ← A] at h
  have : A234133 1 = 32 ∧ A234133 2 = 80 ∧ A234133 3 = 192 := by simp only [A]; decide +kernel
  constructor
  · ring_nf
    ext (_ | _ | _ | _ | n) <;> simp [this, coeff_X, coeff_X_pow, coeff_X_pow_mul', coeff_mul_X_pow', -eq_intCast, ← map_ofNat C]
    grind
  have r := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by simp)
  have q : √2 ≠ 0 := by simp
  have z (n : ℕ) : (2 : ℝ) ^ (-(1 : ℝ) / 2 + 3 * n / 2) = √2 ^ (3 * n) / √2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by simp), ← Real.rpow_sub (by simp)]
    push_cast
    ring_nf
  intro n _
  rw [z]
  induction n using Nat.strong_induction_on with | h n ih =>
  rcases n with _ | _ | _ | _ | n
  · simp at *
  iterate 3 simp [this]; grind
  have := h n
  rify at this
  simp [ih, pow_succ, pow_add, mul_add, add_assoc] at this ⊢
  clear ih
  field_simp at this ⊢
  grind
