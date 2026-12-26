import OMAStatements.S_oeis_a252935
import Mathlib

open OMA.S_oeis_a252935 Fin Matrix Finset PowerSeries

abbrev S := Fin 64

def v (s : ℕ) : ℕ → ℕ
  | 0 => 3 - s % 4
  | j + 1 => v s j + s / 4 / 2 ^ j % 2

abbrev U (s : S) := ∀ j : Fin 5, max 3 j.val ≤ v s j

abbrev R (s t : S) := ∀ j : Fin 5, v t j ≤ v s (j - 1) ∧ v s j ≤ v t j + 1

abbrev T (n) : Set (Fin (n + 1) → S) := {t | (∀ i : Fin n, R (t i.castSucc) (t i.succ)) ∧ U (t 0)}

def u (s) := if U s then 1 else 0

def M : Matrix S S ℕ := .of fun s t => if R s t then 1 else 0

abbrev L := M.mulVecLin

theorem P : ∀ n (u : S → ℕ), ∑ t : Fin (n + 1) → S, u (t 0) * ∏ i : Fin n, M (t i.castSucc) (t i.succ) = u ⬝ᵥ (L ^ n) 1
  | 0, u => by simp [← (Equiv.funUnique (Fin 1) S).symm.sum_comp, dotProduct]
  | n + 1, u => by
    rw [← (consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type, sum_comm, pow_succ', Module.End.mul_apply, mulVecLin_apply, dotProduct_mulVec, ← P]
    simp [consEquiv, prod_univ_succ, ← mul_assoc, ← sum_mul]
    rfl

theorem V (s j) : v s j ≤ 3 + j ∧ v s (j - 1) ≤ v s j ∧ v s j ≤ v s (j - 1) + 1 := by
  induction j <;> grind [v]

theorem I : ∀ s t : S, (∀ j : Fin 5, v s j = v t j) → s = t := by decide +kernel

theorem B {n t} (h : t ∈ T n) : ∀ i, ∀ j : Fin 5, max 3 j.val ≤ i + v (t i) j ∧ i + v (t i) j ≤ max i.val j + 3 :=
  Fin.induction (fun j => by grind [h.2 j, V (t 0) j]) fun i k j => by grind [h.1 i j, k j, k ⟨j - 1, by lia⟩, val_succ, val_castSucc]

theorem A (n) : a (n + 1) = u ⬝ᵥ (L ^ n) 1 := by
  trans (T n).ncard
  · symm
    refine Set.ncard_congr (fun t _ i j => i + v (t i) j - 3) (fun t h => ?_) (fun s t h k e => funext fun i => I _ _ fun j => by grind [B h i j, B k i j, congrFun₂ e i j]) fun x ⟨h, k, l, m, o⟩ => ?_
    · have g : ∀ i i' : Fin (n + 1), i'.val = i.val + 1 → R (t i) (t i') := fun | i, ⟨_, q⟩, rfl => h.1 ⟨i, by lia⟩
      have := B h
      and_intros <;> grind [step01, V]
    have c : ∀ i, x i 0 ≤ i := Fin.induction (by grind) fun i p => by grind [step01, m i.castSucc i.succ 0 rfl]
    choose t g using fun i : Fin (n + 1) => show ∃ s : S, ∀ j : Fin 5, i + v s j = x i j + 3 by
      have := l i 0 1 rfl
      have := l i 1 2 rfl
      have := l i 2 3 rfl
      have := l i 3 4 rfl
      have := c i
      have := k i 0
      unfold step01 at *
      refine ⟨⟨i - x i 0 + 4 * (8 * x i 4 - 4 * x i 3 - 2 * x i 2 - x i 1 - x i 0), by lia⟩, fun j => ?_⟩
      fin_cases j <;> simp [v] <;> lia
    refine ⟨t, ⟨fun i j => ?_, by grind⟩, by ext i j; grind⟩
    have := g i.succ j
    have := g i.castSucc j
    have := g i.castSucc ⟨j - 1, by lia⟩
    have := m i.castSucc i.succ j rfl
    have := o i.castSucc i.succ ⟨j - 1, by lia⟩ j (by simp)
    rcases j with ⟨_ | j, q⟩ <;> simp [step01] at * <;> lia
  rw [← P, Set.ncard_eq_toFinset_card', Set.toFinset_setOf, card_filter]
  simp [u, M, prod_boole, ← ite_and]

theorem OMA.solution : type_of% @OMA.S_oeis_a252935.main := by
  have h (m : ℕ) := congrArg (u ⬝ᵥ (L ^ m) ·) (show (L ^ 12) 1 + 6 • (L ^ 10) 1 + (L ^ 8) 1 = 4 • (L ^ 11) 1 + 4 • (L ^ 9) 1 by decide +kernel)
  simp [-nsmul_eq_mul, ← Module.End.mul_apply, ← pow_add, ← A] at h
  have : a 1 = 15 ∧ a 2 = 83 ∧ a 3 = 494 ∧ a 4 = 3067 ∧ a 5 = 17962 ∧ a 6 = 86488 ∧ a 7 = 320270 ∧ a 8 = 917811 ∧ a 9 = 2127013 ∧ a 10 = 4211511 ∧ a 11 = 7437417 ∧ a 12 = 12070971 := by simp only [A]; decide +kernel
  refine ⟨?_, fun n k => by grind [h (n - 13)]⟩
  ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;> simp [pow_succ, mul_add, mul_sub, ← mul_assoc, coeff_X, -eq_intCast, ← map_ofNat C, this] <;> norm_num
  grind [h n]
