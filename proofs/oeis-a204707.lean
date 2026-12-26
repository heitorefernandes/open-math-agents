import OMAStatements.S_oeis_a204707
import Mathlib

open OMA.S_oeis_a204707 Fin Matrix Finset PowerSeries

abbrev S := Fin 3 → Bool

def M (p : ℕ) : Matrix S S ℕ := .of fun s t => if ∀ j : Fin 2, blockPerm (s j.castSucc) (s j.succ) (t j.castSucc) (t j.succ) = p then 1 else 0

abbrev L (p) := (M p).mulVecLin

theorem P (p) : ∀ n (u : S → ℕ), ∑ t : Fin (n + 1) → S, u (t 0) * ∏ i : Fin n, M p (t i.castSucc) (t i.succ) = u ⬝ᵥ (L p ^ n) 1
  | 0, u => by simp [← (Equiv.funUnique (Fin 1) S).symm.sum_comp, dotProduct]
  | n + 1, u => by
    rw [← (consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type, sum_comm, pow_succ', Module.End.mul_apply, mulVecLin_apply, dotProduct_mulVec, ← P]
    simp [consEquiv, prod_univ_succ, ← mul_assoc, ← sum_mul]
    rfl

open Classical in
theorem Y {n} (b : Fin (n + 1) → Fin 2 → ℕ) (h : b 0 0 ≤ 2) : (if ∃ p, p ≠ 0 ∧ ∀ i j, b i j = p then 1 else 0) = (if ∀ i ∈ univ, ∀ j, b i j = 1 then 1 else 0) + if ∀ i ∈ univ, ∀ j, b i j = 2 then 1 else 0 := by
  rw [show (∃ p, p ≠ 0 ∧ ∀ i j, b i j = p) ↔ b 0 0 ≠ 0 ∧ ∀ i j, b i j = b 0 0 from ⟨by grind, fun h => ⟨_, h⟩⟩]
  grind

theorem A (n) : A204707 (n + 1) = 1 ⬝ᵥ (L 1 ^ (n + 1)) 1 + 1 ⬝ᵥ (L 2 ^ (n + 1)) 1 := by
  classical
  rw [← P, ← P, A204707, card_filter, ← (Equiv.curry _ _ _).symm.sum_comp, ← sum_add_distrib]
  congr with t
  simp only [M, of_apply, prod_boole, Pi.one_apply, one_mul]
  convert Y (fun i j => blockPerm (t i.castSucc j.castSucc) (t i.castSucc j.succ) (t i.succ j.castSucc) (t i.succ j.succ)) ((by decide : ∀ a b c d, blockPerm a b c d ≤ 2) _ _ _ _) <;> rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a204707.main := by
  have h (m : ℕ) := congrArg₂ (1 ⬝ᵥ (L 1 ^ m) · + 1 ⬝ᵥ (L 2 ^ m) ·) (show (L 1 ^ 4) 1 + 4 • (L 1 ^ 1) 1 = 2 • (L 1 ^ 3) 1 + 3 • (L 1 ^ 2) 1 by decide +kernel) (show (L 2 ^ 4) 1 + 4 • (L 2 ^ 1) 1 = 2 • (L 2 ^ 3) 1 + 3 • (L 2 ^ 2) 1 by decide +kernel)
  simp only [map_add, map_smul, ← Module.End.mul_apply, ← pow_add, dotProduct_add, dotProduct_smul] at h
  have : A204707 1 = 13 ∧ A204707 2 = 33 ∧ A204707 3 = 81 := by simp only [A]; decide +kernel
  have h (m : ℕ) : A204707 (m + 4) + 4 * A204707 (m + 1) = 2 * A204707 (m + 3) + 3 * A204707 (m + 2) := by
    simp only [A]
    grind
  constructor
  · ring_nf
    ext (_ | _ | _ | _ | n) <;> simp [this, coeff_X, coeff_X_pow, coeff_X_pow_mul', coeff_mul_X_pow', -eq_intCast, ← map_ofNat C]
    grind
  have r := Real.sq_sqrt (show (0 : ℝ) ≤ 17 by simp)
  have q : √17 ≠ 0 := by simp
  intro n _
  induction n using Nat.strong_induction_on with | h n ih =>
  rcases n with _ | _ | _ | _ | n
  · simp at *
  iterate 3 simp [this, zpow_sub₀]; grind
  have := h n
  rify at this
  simp [ih, zpow_sub₀, pow_succ, pow_add, zpow_add₀, add_assoc] at this ⊢
  clear ih
  field_simp at this ⊢
  grind
