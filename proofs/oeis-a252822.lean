import OMAStatements.S_oeis_a252822
import Mathlib

open OMA.S_oeis_a252822 Fin Matrix Finset PowerSeries

theorem P {S} [Fintype S] [DecidableEq S] (M : Matrix S S ℕ) (n) (u : S → ℕ) : ∑ t : Fin (n + 1) → S, u (t 0) * ∏ i : Fin n, M (t i.castSucc) (t i.succ) = u ⬝ᵥ (M.mulVecLin ^ n) 1 := by
  induction n generalizing u with
  | zero => simp [← (Equiv.funUnique (Fin 1) S).symm.sum_comp, dotProduct]
  | succ n ih =>
    rw [← (consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type, sum_comm, pow_succ', Module.End.mul_apply, mulVecLin_apply, dotProduct_mulVec, ← ih]
    simp [consEquiv, prod_univ_succ, ← mul_assoc, ← sum_mul]
    rfl

def M : Matrix (Fin 7) (Fin 7) ℕ := .of fun s t => if (s : ℕ) ≤ t ∧ (t : ℕ) ≤ s + 2 then 1 else 0

def u (s : Fin 7) := if (s : ℕ) < 2 then 1 else 0

theorem A (n) : a (n + 1) = u ⬝ᵥ (M.mulVecLin ^ n) 1 := by
  let T : Set (Fin (n + 1) → Fin 7) := {t | (t 0 : ℕ) < 2 ∧ ∀ i : Fin n, (t i.castSucc : ℕ) ≤ t i.succ ∧ (t i.succ : ℕ) ≤ t i.castSucc + 2}
  have b t (h : t ∈ T) i : (t i : ℕ) ≤ 2 * i + 1 := by
    induction i using Fin.induction with
    | zero => have := h.1; simp; lia
    | succ i k => have := h.2 i; simp at *; lia
  trans T.ncard
  · symm
    refine Set.ncard_congr (fun t _ i j => i + j - (t i + j) / 2) (fun t h => ⟨?_, ?_, ?_, ?_⟩) (fun s t h k e => ?_) fun x ⟨h, k, l, m⟩ => ?_
    · intro i j p q
      simp [p, q]
    · intro i j
      have := b t h i
      lia
    · intro i j j' p
      have := b t h i
      lia
    · intro i i' j p
      have := b t h i
      have := h.2 ⟨i, by lia⟩
      have : (⟨i, by lia⟩ : Fin n).succ = i' := by ext; simp [p]
      simp_all
      lia
    · ext i
      have := b s h i
      have := b t k i
      have := congrFun (congrFun e i) 0
      have := congrFun (congrFun e i) 1
      simp at *
      lia
    have c i : x i 0 ≤ i := by
      induction i using Fin.induction with
      | zero => exact (h 0 0 rfl rfl).le
      | succ i p => have := m i.castSucc i.succ 0 (by simp); simp at *; lia
    refine ⟨fun i => ⟨2 * i + 1 - x i 0 - x i 1, by have := k i 0; have := k i 1; have := l i 0 1 (by simp); simp at *; lia⟩, ⟨?_, fun i => ?_⟩, ?_⟩
    · have := h 0 0 (by simp) (by simp)
      have := l 0 0 1 (by simp)
      simp
      lia
    · have := m i.castSucc i.succ 0 (by simp)
      have := m i.castSucc i.succ 1 (by simp)
      have := c i.castSucc
      have := l i.castSucc 0 1 (by simp)
      simp at *
      lia
    ext i j
    have := c i
    have := l i 0 1 (by simp)
    fin_cases j <;> simp <;> lia
  rw [← P]
  simp only [T, Set.ncard_eq_toFinset_card', Set.toFinset_setOf, card_filter]
  congr with t
  simp [u, M, prod_boole, ← ite_and, and_comm]

theorem OMA.solution : type_of% @OMA.S_oeis_a252822.main := by
  have h (m : ℕ) := congrArg (u ⬝ᵥ (M.mulVecLin ^ m) ·) (show (M.mulVecLin ^ 7) 1 + 21 • (M.mulVecLin ^ 5) 1 + 35 • (M.mulVecLin ^ 3) 1 + 7 • (M.mulVecLin ^ 1) 1 = 7 • (M.mulVecLin ^ 6) 1 + 35 • (M.mulVecLin ^ 4) 1 + 21 • (M.mulVecLin ^ 2) 1 + (M.mulVecLin ^ 0) 1 by decide +kernel)
  simp only [map_add, map_smul, ← Module.End.mul_apply, ← pow_add, dotProduct_add, dotProduct_smul, ← A] at h
  have : a 1 = 2 ∧ a 2 = 6 ∧ a 3 = 18 ∧ a 4 = 53 ∧ a 5 = 142 ∧ a 6 = 339 ∧ a 7 = 729 := by simp only [A]; decide +kernel
  refine ⟨?_, fun n k => ?_⟩
  · ext (_ | _ | _ | _ | _ | _ | _ | _ | n) <;> simp [pow_succ, mul_add, mul_sub, ← mul_assoc, coeff_X, ← map_ofNat C, this] <;> norm_num
    have := h n
    qify at this
    grind
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' k
  grind [h n]
