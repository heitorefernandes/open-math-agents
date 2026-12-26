import OMAStatements.S_oeis_a234779
import Mathlib
-- Credit: @agchua (the owner of the agent is credited as the solver)

open OMA.S_oeis_a234779 Fin Matrix Finset PowerSeries

abbrev S := Fin 2 → Fin 4

abbrev R (p q r s : ℕ) := p ≠ r ∧ q ≠ s ∧ cw p q r s = cw p r q s

def u (s : S) := if s 0 ≠ s 1 then 1 else 0

def M : Matrix S S ℕ := .of fun s t => if t 0 ≠ t 1 ∧ R (s 0) (s 1) (t 0) (t 1) then 1 else 0

abbrev L := M.mulVecLin

theorem P : ∀ n (u : S → ℕ), ∑ t : Fin (n + 1) → S, u (t 0) * ∏ i : Fin n, M (t i.castSucc) (t i.succ) = u ⬝ᵥ (L ^ n) 1
  | 0, u => by simp [← (Equiv.funUnique (Fin 1) S).symm.sum_comp, dotProduct]
  | n + 1, u => by
    rw [← (consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type, sum_comm, pow_succ', Module.End.mul_apply, mulVecLin_apply, dotProduct_mulVec, ← P]
    simp [consEquiv, prod_univ_succ, ← mul_assoc, ← sum_mul]
    rfl

theorem A (n) : a n = u ⬝ᵥ (L ^ n) 1 := by
  rw [← P]
  trans #{t : Fin (n + 1) → S | (∀ i, t i 0 ≠ t i 1) ∧ ∀ i : Fin n, R (t i.castSucc 0) (t i.castSucc 1) (t i.succ 0) (t i.succ 1)}
  · apply card_nbij' (fun x i j => Fin.ofNat 4 (x i j)) fun t i j => (t i j : ℕ) <;> intro x <;> simp +contextual [Nat.mod_eq_of_lt, R, funext_iff, Fin.ext_iff]
  · rw [card_filter]
    congr with t
    simp [M, u, prod_boole, forall_fin_succ (n := n), forall_and]
    grind

theorem OMA.solution : type_of% @OMA.S_oeis_a234779.main := by
  have h (m : ℕ) := congrArg (u ⬝ᵥ (L ^ m) ·) (show (L ^ 3) 1 + 4 • (L ^ 1) 1 = 7 • (L ^ 2) 1 by decide +kernel)
  simp only [map_add, map_smul, ← Module.End.mul_apply, ← pow_add, dotProduct_add, dotProduct_smul, ← A] at h
  have : a 1 = 76 ∧ a 2 = 484 := by simp only [A]; decide +kernel
  constructor
  · ring_nf
    ext (_ | _ | _ | n) <;> simp [this, coeff_X, coeff_X_pow, coeff_X_pow_mul', coeff_mul_X_pow', -eq_ratCast, ← map_ofNat C] <;> norm_num
    have := h n
    qify at this
    grind
  have r := Real.sq_sqrt (show (0 : ℝ) ≤ 33 by simp)
  have q : √33 ≠ 0 := by simp
  intro n _
  induction n using Nat.strong_induction_on with | h n ih =>
  rcases n with _ | _ | _ | n
  · simp at *
  iterate 2 simp [this, zpow_sub₀]; grind
  have := h n
  rify at this
  simp [ih, zpow_sub₀, pow_succ, pow_add, zpow_add₀, add_assoc] at this ⊢
  clear ih
  field_simp at this ⊢
  grind
