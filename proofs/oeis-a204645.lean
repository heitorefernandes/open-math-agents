import OMAStatements.S_oeis_a204645
import Mathlib

open OMA.S_oeis_a204645 Fin Matrix Finset PowerSeries

abbrev S := Fin 3 → Fin 2

def M : Matrix S S ℕ := .of fun s t => if ∀ j j' : Fin 3, j'.val = j.val + 1 → (s j').val + (s j).val ≤ (t j').val + (t j).val ∧ (t j).val + (s j).val ≤ (t j').val + (s j').val then 1 else 0

abbrev L := M.mulVecLin

theorem P : ∀ n (u : S → ℕ), ∑ t : Fin (n + 1) → S, u (t 0) * ∏ i : Fin n, M (t i.castSucc) (t i.succ) = u ⬝ᵥ (L ^ n) 1
  | 0, u => by simp [← (Equiv.funUnique (Fin 1) S).symm.sum_comp, dotProduct]
  | n + 1, u => by
    rw [← (consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type, sum_comm, pow_succ', Module.End.mul_apply, mulVecLin_apply, dotProduct_mulVec, ← P]
    simp [consEquiv, prod_univ_succ, ← mul_assoc, ← sum_mul]
    rfl

theorem A (n) : a n = 1 ⬝ᵥ (L ^ n) 1 := by
  rw [← P, a, card_filter]
  congr with t
  simp only [M, of_apply, prod_boole, Pi.one_apply, one_mul]
  congr! 1
  exact ⟨fun h i _ => h _ _ rfl, fun h => fun | i, ⟨_, q⟩, rfl => h ⟨i, by lia⟩ (mem_univ _)⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a204645.main := by
  have h (m : ℕ) := congrArg (1 ⬝ᵥ (L ^ m) ·) (show (L ^ 7) 1 + 5 • (L ^ 5) 1 + 4 • (L ^ 2) 1 = 4 • (L ^ 6) 1 + 5 • (L ^ 3) 1 + (L ^ 1) 1 by decide +kernel)
  simp only [map_add, map_smul, ← Module.End.mul_apply, ← pow_add, dotProduct_add, dotProduct_smul, ← A] at h
  have : a 1 = 16 ∧ a 2 = 32 ∧ a 3 = 56 ∧ a 4 = 90 ∧ a 5 = 137 ∧ a 6 = 200 := by simp only [A]; decide +kernel
  have e n (k : 1 ≤ n) : (a n : ℚ) = (579 - 3 * (-1) ^ n + 704 * n + 232 * n ^ 2 + 16 * n ^ 3 + 2 * n ^ 4) / 96 := by
    induction n using Nat.strong_induction_on with | h n ih =>
    rcases n with _ | _ | _ | _ | _ | _ | _ | n
    iterate 1 simp at k
    iterate 6 norm_num [this]
    have := h n
    qify at this
    simp [ih, pow_succ, pow_add, add_assoc] at this ⊢
    grind
  refine ⟨?_, fun n k q => ?_, fun n q => ?_⟩
  · ring_nf
    ext (_ | _ | _ | _ | _ | _ | _ | n) <;> simp [this, e, coeff_X, coeff_X_pow, coeff_mul_X_pow', -eq_ratCast, ← map_ofNat C] <;> ring
  · rw [e n k, (Nat.even_iff.2 q).neg_one_pow]
    ring
  · rw [e n (by lia), (Nat.odd_iff.2 q).neg_one_pow]
    ring
