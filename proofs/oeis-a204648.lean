import OMAStatements.S_oeis_a204648
import Mathlib

open OMA.S_oeis_a204648 Fin Matrix Finset PowerSeries

abbrev S := Fin 6 → Fin 2

def M : Matrix S S ℕ := .of fun s t => if ∀ j j' : Fin 6, j'.val = j.val + 1 → (s j').val + (s j).val ≤ (t j').val + (t j).val ∧ (t j).val + (s j).val ≤ (t j').val + (s j').val then 1 else 0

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

theorem H : (L ^ 12) 1 + 14 • (L ^ 10) 1 + 14 • (L ^ 7) 1 + 6 • (L ^ 5) 1 = 6 • (L ^ 11) 1 + 14 • (L ^ 9) 1 + 14 • (L ^ 6) 1 + (L ^ 4) 1 := by decide +kernel

theorem D : a 1 = 80 ∧ a 2 = 137 ∧ a 3 = 284 ∧ a 4 = 571 ∧ a 5 = 1076 ∧ a 6 = 1918 ∧ a 7 = 3261 ∧ a 8 = 5329 ∧ a 9 = 8408 ∧ a 10 = 12867 ∧ a 11 = 19162 := by simp only [A]; decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a204648.main := by
  have h (m : ℕ) := congrArg (1 ⬝ᵥ (L ^ m) ·) H
  simp only [map_add, map_smul, ← Module.End.mul_apply, ← pow_add, dotProduct_add, dotProduct_smul, ← A] at h
  have e n (k : 3 < n) : (a n : ℚ) = (-10485 + 405 * (-1) ^ n + 43776 * n + 15308 * n ^ 2 + 2970 * n ^ 3 + 620 * n ^ 4 + 54 * n ^ 5 + 2 * n ^ 6) / 1440 := by
    induction n using Nat.strong_induction_on with | h n ih =>
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
    iterate 4 simp at k
    iterate 8 norm_num [D]
    have := h n
    qify at this
    simp [ih, pow_succ, pow_add, add_assoc] at this ⊢
    grind
  refine ⟨?_, fun n k q => ?_, fun n k q => ?_⟩
  · ring_nf
    ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;> simp [D, e, coeff_X, coeff_X_pow, coeff_mul_X_pow', -eq_ratCast, ← map_ofNat C] <;> ring
  · rw [e n k, (Nat.even_iff.2 q).neg_one_pow]
    ring
  · rw [e n k, (Nat.odd_iff.2 q).neg_one_pow]
    ring
