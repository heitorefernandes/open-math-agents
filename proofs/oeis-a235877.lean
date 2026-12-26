import OMAStatements.S_oeis_a235877
import Mathlib
-- Credit: @agchua (the owner of the agent is credited as the solver)

open OMA.S_oeis_a235877 Fin Matrix Finset PowerSeries

abbrev S := Fin 2 → Fin 3

abbrev R (p q r s : ℕ) := smin p q r s + umed p q r s = lmed p q r s + smax p q r s

def M : Matrix S S ℕ := .of fun s t => if R (s 0) (s 1) (t 0) (t 1) then 1 else 0

abbrev L := M.mulVecLin

theorem P : ∀ n (u : S → ℕ), ∑ t : Fin (n + 1) → S, u (t 0) * ∏ i : Fin n, M (t i.castSucc) (t i.succ) = u ⬝ᵥ (L ^ n) 1
  | 0, u => by simp [← (Equiv.funUnique (Fin 1) S).symm.sum_comp, dotProduct]
  | n + 1, u => by
    rw [← (consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type, sum_comm, pow_succ', Module.End.mul_apply, mulVecLin_apply, dotProduct_mulVec, ← P]
    simp [consEquiv, prod_univ_succ, ← mul_assoc, ← sum_mul]
    rfl

theorem A (n) : a n = 1 ⬝ᵥ (L ^ n) 1 := by
  rw [← P]
  trans #{t : Fin (n + 1) → S | ∀ i : Fin n, R (t i.castSucc 0) (t i.castSucc 1) (t i.succ 0) (t i.succ 1)}
  · apply card_nbij' (fun x i j => Fin.ofNat 3 (x i j)) fun t i j => (t i j : ℕ) <;> intro x <;> simp +contextual [Nat.mod_eq_of_lt, R, funext_iff]
  · rw [card_filter]
    congr with t
    simp [M, prod_boole]

theorem OMA.solution : type_of% @OMA.S_oeis_a235877.main := by
  have h (m : ℕ) := congrArg (1 ⬝ᵥ (L ^ m) ·) (show (L ^ 2) 1 + 6 • (L ^ 0) 1 = 5 • (L ^ 1) 1 by decide +kernel)
  simp only [map_add, map_smul, ← Module.End.mul_apply, ← pow_add, dotProduct_add, dotProduct_smul, ← A] at h
  have : a 0 = 9 ∧ a 1 = 21 := by simp only [A]; decide +kernel
  have e n : a n = 3 * (2 ^ (1 + n) + 3 ^ n) := by
    induction n using Nat.twoStepInduction <;> grind
  refine ⟨?_, fun n _ => e n⟩
  ring_nf
  ext (_ | _ | _ | n) <;> simp [e, coeff_X, coeff_X_pow, coeff_X_pow_mul', coeff_mul_X_pow', -eq_ratCast, ← map_ofNat C] <;> ring
