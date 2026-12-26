import OMAStatements.S_oeis_a221543
import Mathlib

open OMA.S_oeis_a221543 Fin Matrix Finset PowerSeries

variable {n : ℕ}

def M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := .of fun v w => if (v : ℕ) ≠ w + 1 ∧ (w : ℕ) ≠ v + 1 then 1 else 0

def D (n : ℕ) : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 1
  | m + 1, a, b => ∑ v ∈ range (n + 1), D n m v (n - v) - (if a = 0 then 0 else D n m (a - 1) (b + 1)) - if b = 0 then 0 else D n m (a + 1) (b - 1)

def d m (v : Fin (n + 1)) := D n m v (n - v)

def P (n m) := 1 ⬝ᵥ d (n := n) m

theorem E m : d (n := n) (m + 1) = M *ᵥ d m := by
  ext v
  trans ∑ w ∈ range (n + 1), (1 - (if w = v - 1 then if v = 0 then 0 else 1 else 0) - if w = v + 1 then 1 else 0) * D n m w (n - w)
  · simp [sub_mul, sum_sub_distrib, d, D]
    grind
  · rw [sum_range]
    apply sum_congr rfl
    simp [M, d]
    grind

theorem F (n m) : P n (m + 1) = (n - 1) * P n m + D n m 0 n + D n m n 0 := by
  rw [P, E, dotProduct_mulVec, show 1 ᵥ* M = d 1 by rw [E]; ext; simp [vecMul, mulVec, dotProduct, M, d, D, and_comm]]
  trans ∑ v : Fin (n + 1), ((n - 1) * D n m v (n - v) + (if v = 0 then D n m 0 n else 0) + if v = last n then D n m n 0 else 0)
  · apply sum_congr rfl
    simp [d, D]
    grind
  · simp [sum_add_distrib, mul_sum, P, d, dotProduct]

theorem O (n m) : ∑ v ∈ range (n + 1), D n m v (n - v) = P n m := by simp [P, d, dotProduct, sum_range]

theorem N {m} (f : (Fin (m + 1) → Fin (n + 1)) → ℤ) : ∑ x, f x = ∑ v, ∑ y, f (vecCons v y) := by
  rw [← (consEquiv fun _ => Fin (n + 1)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem A (n) : (a n : ℤ) = P n 1 * d (n := n) 2 0 + P n 2 * d (n := n) 1 0 - d (n := n) 4 0 := by
  classical
  trans ({t : Fin 5 → Fin (n + 1) | t 0 = 0 ∧ good fun i => t i}.ncard : ℤ)
  · congr 1
    exact Set.ncard_congr (fun x h i => ⟨x i, by grind⟩) (fun x h => ⟨by ext; exact h.1, h.2.2⟩) (fun x y _ _ h => by simpa [funext_iff] using h) fun t h => ⟨fun i => t i, ⟨by simp [h.1], by grind, h.2⟩, rfl⟩
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_setOf, ← sum_boole]
  rw [N, Fintype.sum_eq_single 0 (by simp +contextual)]
  simp only [P, E, N, mulVec, dotProduct, sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  congr! 8
  simp [good, forall_fin_succ, exists_fin_succ, M, d, D]
  grind

theorem OMA.solution : type_of% @OMA.S_oeis_a221543.main := by
  have h (n) : (a (n + 4) : ℤ) = n ^ 4 + 17 * n ^ 3 + 105 * n ^ 2 + 290 * n + 303 := by
    simp only [A, F, d, D, ↓O]
    simp [D, P, d, dotProduct]
    ring
  have : a 1 = 3 ∧ a 2 = 22 ∧ a 3 = 103 := by zify; simp only [A]; decide +kernel
  refine ⟨?_, fun n k => ?_⟩
  · ring_nf
    ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;> simp [h, this, coeff_X, coeff_X_pow, coeff_mul_X_pow', -eq_intCast, ← map_ofNat C]
    ring
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' k
  simp [h]
  ring
