import OMAStatements.S_oeis_a251130
import Mathlib

open OMA.S_oeis_a251130 Fin Matrix Finset PowerSeries

abbrev S := Fin 2 → Fin 3

def M : Matrix S S ℕ := .of fun s t => if okBlock (s 0) (s 1) (t 0) (t 1) then 1 else 0

abbrev L := M.mulVecLin

theorem P : ∀ n (u : S → ℕ), ∑ t : Fin (n + 1) → S, u (t 0) * ∏ i : Fin n, M (t i.castSucc) (t i.succ) = u ⬝ᵥ (L ^ n) 1
  | 0, u => by simp [← (Equiv.funUnique (Fin 1) S).symm.sum_comp, dotProduct]
  | n + 1, u => by
    rw [← (consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type, sum_comm, pow_succ', Module.End.mul_apply, mulVecLin_apply, dotProduct_mulVec, ← P]
    simp [consEquiv, prod_univ_succ, ← mul_assoc, ← sum_mul]
    rfl

theorem A (n) : a (n + 1) = 1 ⬝ᵥ (L ^ (n + 1)) 1 := by
  rw [← P, a, card_filter]
  congr with t
  simp [M, prod_boole, isValid]

theorem OMA.solution : type_of% @OMA.S_oeis_a251130.main := by
  have h (m : ℕ) := congrArg (1 ⬝ᵥ (L ^ m) ·) (show (L ^ 8) 1 + 8 • (L ^ 6) 1 + 7 • (L ^ 3) 1 = 5 • (L ^ 7) 1 + 2 • (L ^ 5) 1 + 7 • (L ^ 4) 1 + 2 • (L ^ 2) 1 by decide +kernel)
  simp only [map_add, map_smul, ← Module.End.mul_apply, ← pow_add, dotProduct_add, dotProduct_smul, ← A] at h
  have : a 1 = 40 ∧ a 2 = 133 ∧ a 3 = 369 ∧ a 4 = 919 ∧ a 5 = 2129 ∧ a 6 = 4699 ∧ a 7 = 10033 := by simp only [A]; decide +kernel
  have e n (k : 1 ≤ n) : (a n : ℚ) = (-957 + (-1 : ℚ) ^ n + 529 * (2 : ℚ) ^ (1 + n) - 540 * n - 126 * (n : ℚ) ^ 2 - 12 * (n : ℚ) ^ 3) / 12 := by
    induction n using Nat.strong_induction_on with | h n ih =>
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n
    · simp at k
    iterate 7 norm_num [this]
    have := h n
    qify at this
    simp [ih, pow_succ, pow_add, add_assoc] at this ⊢
    grind
  refine ⟨fun n k => ?_, ?_, e⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' k
    qify
    simp [e]
    ring
  ring_nf
  ext (_ | _ | _ | _ | _ | _ | _ | n) <;> simp [show a 0 = 0 from rfl, e, coeff_X, coeff_X_pow, coeff_X_pow_mul', coeff_mul_X_pow', -eq_ratCast, ← map_ofNat C] <;> ring
