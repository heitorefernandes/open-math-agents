import OMAStatements.S_oeis_a231317
import Mathlib

open OMA.S_oeis_a231317 Fin Matrix Finset PowerSeries

abbrev S := Fin 2 → Fin 3

abbrev T := S × Fin 4 × Bool × Bool

abbrev N (t : T) (w : S) : T := (w, max t.2.1 (max (w 0).succ (w 1).succ), decide (t.1 1 = w 0), decide (t.1 0 = w 1))

abbrev R (t : T) (w : S) := (t.2.2.1 → w 1 ≠ t.1 0) ∧ (t.2.2.2 → w 0 ≠ t.1 1) ∧ (w 0 : ℕ) ≤ t.2.1 ∧ (w 1 : ℕ) ≤ max t.2.1.val (w 0 + 1)

def L := (.of fun t u => if u.2 = (N t u.1).2 ∧ R t u.1 then 1 else 0 : Matrix T T ℕ).mulVecLin

def f (t : T) := if t.2.2 = (false, false) then 1 else 0

theorem Q : (L ^ 5) f + 8 • (L ^ 2) f = 6 • (L ^ 4) f + 12 • (L ^ 3) f := by decide +kernel

def D {r} (x : Fin (r + 1) → S) (i : Fin (r + 1)) (j : Fin 2) : ℤ := ∑ i', if i.val + 1 = i'.val ∨ i'.val + 1 = i.val then if x i' (1 - j) = x i j then 1 else -1 else 0

def V {r} (t : T) (y : Fin r → S) := (∀ i j, (if i = 0 then if ![t.2.2.1, t.2.2.2] j then 1 else -1 else 0) + D (vecCons t.1 y) i j ≤ 0) ∧ ∀ i j, y i j ≤ t.2.1.val ∨ ∃ i' j', 2 * i'.val + j'.val < 2 * i.val + j.val ∧ (y i' j' : ℕ) + 1 = y i j

theorem Z {r t w} {y : Fin r → S} : V t (vecCons w y) ↔ R t w ∧ V (N t w) y := by
  obtain ⟨s, m, a, b⟩ := t
  simp [V, D, forall_fin_succ (n := r), forall_fin_succ (n := r + 1), exists_fin_succ (n := r), Fin.sum_univ_succ]
  constructor <;> rintro ⟨⟨_, _, _⟩, _, _⟩ <;> and_intros <;> grind -ring

open Classical in
theorem K : ∀ r t, (∑ y : Fin r → S, if V t y then 1 else 0) = (L ^ r) f t
  | 0, t => by
    simp [V, f, D, Prod.ext_iff]
    grind
  | r + 1, t => by
    trans ∑ w, if R t w then (L ^ r) f (N t w) else 0
    · rw [← (consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type]
      congr with w
      change (∑ y, if V t (vecCons w y) then 1 else 0) = _
      simp only [Z, ite_and, ← K r]
      split_ifs <;> simp
    · rw [pow_succ', Module.End.mul_apply]
      generalize (L ^ r) f = g
      change _ = ∑ u : T, (if u.2 = (N t u.1).2 ∧ R t u.1 then 1 else 0) * g u
      rw [Fintype.sum_prod_type]
      congr with w
      rw [Fintype.sum_eq_single (N t w).2 (by grind)]
      simp

theorem B {r} (x : Fin (r + 1) → S) : noDiagMajority r (fun p => x p.1 p.2) ↔ ∀ i j, D x i j ≤ 0 := by
  simp only [noDiagMajority, Prod.forall]
  refine forall₂_congr fun i j => ?_
  rw [show D x i j = 2 * #{q : Fin (r + 1) × Fin 2 | isDiagNeighbor (i, j) q ∧ x q.1 q.2 = x i j} - #{q : Fin (r + 1) × Fin 2 | isDiagNeighbor (i, j) q} by
    simp only [D, card_filter, Nat.cast_sum, mul_sum, ← sum_sub_distrib, Fintype.sum_prod_type]
    congr with k
    fin_cases j <;> simp [isDiagNeighbor, -sum_boole] <;> grind -ring]
  lia

theorem A (n) : A231317 (n + 1) = ∑ s : S, if s 0 = 0 ∧ s 1 ≤ 1 then (L ^ (n + 1)) f (s, max (s 0).succ (s 1).succ, true, true) else 0 := by
  classical
  rw [A231317, card_filter, ← (Equiv.curry _ _ _).symm.sum_comp, ← (consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type]
  congr with s
  have z (y : Fin (n + 1) → S) : (noDiagMajority (n + 1) (fun p => vecCons s y p.1 p.2) ∧ isRowMajor (n + 1) (fun p => vecCons s y p.1 p.2)) ↔ (s 0 = 0 ∧ s 1 ≤ 1) ∧ V (s, max (s 0).succ (s 1).succ, true, true) y := by
    rw [B]
    have u j : D (vecCons s y) 0 j = if y 0 (1 - j) = s j then 1 else -1 := by simp [D, Fin.sum_univ_succ]
    simp [V, isRowMajor, forall_fin_succ (n := n + 1), exists_fin_succ (n := n + 1), u]
    constructor <;> rintro ⟨_, _, _⟩ <;> and_intros <;> grind -ring
  trans ∑ y : Fin (n + 1) → S, if (s 0 = 0 ∧ s 1 ≤ 1) ∧ V (s, max (s 0).succ (s 1).succ, true, true) y then 1 else 0
  · congr with y
    exact if_congr (z y) rfl rfl
  simp only [ite_and, ← K]
  split_ifs <;> simp

theorem OMA.solution : type_of% @OMA.S_oeis_a231317.main := by
  have q (m : ℕ) := congrArg (L ^ m) Q
  simp only [map_add, map_smul, ← Module.End.mul_apply, ← pow_add] at q
  have h m : A231317 (m + 5) + 8 * A231317 (m + 2) = 6 * A231317 (m + 4) + 12 * A231317 (m + 3) := by
    simp only [A, mul_sum, ← sum_add_distrib]
    congr with s
    split_ifs
    · exact congrFun (q m) _
    · rfl
  have : A231317 1 = 6 ∧ A231317 2 = 24 ∧ A231317 3 = 216 ∧ A231317 4 = 1536 := by simp only [A]; decide +kernel
  constructor
  · ring_nf
    ext (_ | _ | _ | _ | _ | n) <;> simp [this, coeff_X, coeff_X_pow, coeff_X_pow_mul', coeff_mul_X_pow', -eq_intCast, ← map_ofNat C]
    grind
  have r := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by simp)
  intro n _
  induction n using Nat.strong_induction_on with | h n ih =>
  rcases n with _ | _ | _ | _ | _ | n
  · simp at *
  iterate 4 simp [this]; grind
  have := h n
  rify at this
  simp [ih, pow_succ, pow_add, mul_pow, add_assoc] at this ⊢
  grind
