import OMAStatements.S_oeis_a253007
import Mathlib

open OMA.S_oeis_a253007 Fin Matrix Finset PowerSeries

abbrev S := Fin 56

def v (s : ℕ) : ℕ → ℕ
  | 0 => 6 - s % 7
  | j + 1 => v s j + s / 7 / 2 ^ j % 2

abbrev R (s t : S) := ∀ j : Fin 4, v t j ≤ v s (j - 1) ∧ v s j ≤ v t j + 1

abbrev T (n) : Set (Fin (n + 1) → S) := {t | v (t (last n)) 3 + min n 3 = 6 ∧ (∀ i : Fin n, R (t i.castSucc) (t i.succ)) ∧ v (t 0) 0 = 6}

def u (s : S) := if v s 0 = 6 then 1 else 0

def w (n : ℕ) : S → ℕ := fun s => if v s 3 + min n 3 = 6 then 1 else 0

def M : Matrix S S ℕ := .of fun s t => if R s t then 1 else 0

abbrev L := M.mulVecLin

theorem P : ∀ n (u w : S → ℕ), ∑ t : Fin (n + 1) → S, u (t 0) * (∏ i : Fin n, M (t i.castSucc) (t i.succ)) * w (t (last n)) = u ⬝ᵥ (L ^ n) w
  | 0, u, w => by simp [← (Equiv.funUnique (Fin 1) S).symm.sum_comp, dotProduct]
  | n + 1, u, w => by
    rw [← (consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type, sum_comm, pow_succ', Module.End.mul_apply, mulVecLin_apply, dotProduct_mulVec, ← P]
    simp [consEquiv, prod_univ_succ, ← mul_assoc, ← sum_mul, ← succ_last]
    rfl

theorem V (s j) : v s j ≤ 6 + j ∧ v s (j - 1) ≤ v s j ∧ v s j ≤ v s (j - 1) + 1 ∧ v s 0 ≤ v s j := by
  induction j <;> grind [v]

theorem I : ∀ s t : S, (∀ j : Fin 4, v s j = v t j) → s = t := by decide +kernel

theorem B {n t} (h : t ∈ T n) : ∀ i, ∀ j : Fin 4, 6 ≤ i + v (t i) j :=
  Fin.induction (fun j => by grind [V (t 0) j]) fun i k j => by grind [h.2.1 i j, k j, val_succ, val_castSucc]

theorem A (n) : a (n + 1) = u ⬝ᵥ (L ^ n) (w n) := by
  trans (T n).ncard
  · symm
    refine Set.ncard_congr (fun t _ i j => i + v (t i) j - 6) (fun t h => ?_) (fun s t h k e => funext fun i => I _ _ fun j => by grind [B h i j, B k i j, congrFun₂ e i j]) fun x ⟨h, k, l, m, o⟩ => ?_
    · have g : ∀ i i' : Fin (n + 1), i'.val = i.val + 1 → R (t i) (t i') := fun | i, ⟨_, q⟩, rfl => h.2.1 ⟨i, by lia⟩
      have := B h
      and_intros
      · grind [V]
      · intro i j p q
        rw [show i = last n by ext; simp; lia, show j = 3 by ext; simp; lia]
        have := h.1
        simp
        lia
      all_goals clear h; grind [step01, V]
    have c : ∀ i, x i 0 ≤ i := Fin.induction (by grind) fun i p => by grind [step01, m i.castSucc i.succ 0 rfl]
    have d : ∀ i : Fin (n + 1), i ≤ x i 0 + 6 := Fin.reverseInduction (by grind [step01, k (last n) 3 rfl rfl, l (last n) 0 1 rfl, l (last n) 1 2 rfl, l (last n) 2 3 rfl, val_last]) fun i p => by grind [step01, m i.castSucc i.succ 0 rfl, val_succ, val_castSucc]
    choose t g using fun i : Fin (n + 1) => show ∃ s : S, ∀ j : Fin 4, i + v s j = x i j + 6 by
      have := l i 0 1 rfl
      have := l i 1 2 rfl
      have := l i 2 3 rfl
      have := c i
      have := d i
      unfold step01 at *
      refine ⟨⟨i - x i 0 + 7 * (4 * x i 3 - 2 * x i 2 - x i 1 - x i 0), by lia⟩, fun j => ?_⟩
      fin_cases j <;> simp [v] <;> lia
    refine ⟨t, ⟨?_, fun i j => ?_, by grind [g 0 0]⟩, by ext i j; grind⟩
    · have := g (last n) 3
      have := k (last n) 3 rfl rfl
      simp at *
      lia
    have := g i.succ j
    have := g i.castSucc j
    have := g i.castSucc ⟨j - 1, by lia⟩
    have := m i.castSucc i.succ j rfl
    have := o i.castSucc i.succ ⟨j - 1, by lia⟩ j (by simp)
    rcases j with ⟨_ | j, q⟩ <;> simp [step01] at * <;> lia
  rw [← P, Set.ncard_eq_toFinset_card', Set.toFinset_setOf, card_filter]
  simp [u, w, M, prod_boole, ← ite_and]

theorem K (n) : a (n + 4) = u ⬝ᵥ (L ^ (n + 3)) (w 3) := by rw [A, show w (n + 3) = w 3 by ext; simp [w]]

theorem D : a 1 = 1 ∧ a 2 = 1 ∧ a 3 = 1 ∧ a 4 = 1 ∧ a 5 = 124 ∧ a 6 = 3423 ∧ a 7 = 33533 ∧ a 8 = 158877 ∧ a 9 = 490403 ∧ a 10 = 1156178 ∧ a 11 = 2286874 ∧ a 12 = 4013538 ∧ a 13 = 6467242 := by simp only [A]; decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a253007.main := by
  have h (m : ℕ) := congrArg (u ⬝ᵥ (L ^ m) ·) (show (L ^ 13) (w 3) + 6 • (L ^ 11) (w 3) + (L ^ 9) (w 3) = 4 • (L ^ 12) (w 3) + 4 • (L ^ 10) (w 3) by decide +kernel)
  simp [-nsmul_eq_mul, ← Module.End.mul_apply, ← pow_add, ← K] at h
  refine ⟨?_, fun n k => by grind [h (n - 14)]⟩
  ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;> simp [pow_succ, mul_add, mul_sub, ← mul_assoc, coeff_X, -eq_intCast, ← map_ofNat C, D] <;> norm_num
  grind [h n]
