import OMAStatements.S_oeis_a204565
import Mathlib
-- Credit: @ceejcake

open OMA.S_oeis_a204565 Fin Matrix Finset

abbrev S := Fin 2 → Fin 4

abbrev R (m : ℕ) (s w : S) := (s 0 = w 1 ∨ s 1 = w 0) ∧ ∀ v : Fin 4, m ≤ v.val → w 0 ≤ v ∧ (v < w 1 → w 0 = v)

def F : ℕ → ℕ → S → ℕ
  | 0, _, _ => 1
  | r + 1, m, s => ∑ w : S, if R m s w then F r (max m (max (w 0 + 1) (w 1 + 1))) w else 0

theorem Q : ∀ r, ∀ m < 5, ∀ s, F (r + 4) m s + 31 * F (r + 2) m s = 11 * F (r + 3) m s + 21 * F (r + 1) m s
  | 0 => by decide +kernel
  | r + 1 => fun m h s => by
    rw [F, F, F, F]
    simp only [mul_sum, ← sum_add_distrib]
    congr with w
    split_ifs
    · exact Q r _ (by lia) w
    · rfl

def V {r} (m : ℕ) (s : S) (y : Fin r → S) := (∀ i : Fin r, vecCons s y i.castSucc 0 = vecCons s y i.succ 1 ∨ vecCons s y i.castSucc 1 = vecCons s y i.succ 0) ∧ ∀ i j (v : Fin 4), m ≤ v.val → v < y i j → ∃ i' j', 2 * i'.val + j'.val < 2 * i.val + j.val ∧ y i' j' = v

open Classical in
theorem C : ∀ r m s, (∑ y : Fin r → S, if V m s y then 1 else 0) = F r m s
  | 0, m, s => by simp [V, F]
  | r + 1, m, s => by
    rw [← (consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type, F]
    congr with w
    have z (y : Fin r → S) : V m s (vecCons w y) ↔ R m s w ∧ V (max m (max (w 0 + 1) (w 1 + 1))) w y := by
      simp [V, forall_fin_succ (n := r), exists_fin_succ (n := r)]
      grind
    change (∑ y, if V m s (vecCons w y) then 1 else 0) = _
    simp only [z, ite_and, ← C r]
    split_ifs <;> simp

theorem A (n) : a n = F (n + 1) 0 0 := by
  classical
  rw [← C, a, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
  congr with x
  refine if_congr ?_ rfl rfl
  simp [isValid, V, forall_fin_succ]
  grind

theorem OMA.solution : type_of% @OMA.S_oeis_a204565.main := by
  intro n _
  rw [A]
  induction n using Nat.strong_induction_on with | h n ih =>
  rcases n with _ | _ | _ | _ | n
  iterate 4 decide +kernel
  grind [Q (n + 1) 0 (by simp) 0]
