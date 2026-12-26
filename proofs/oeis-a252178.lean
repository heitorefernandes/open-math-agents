import OMAStatements.S_oeis_a252178
import Mathlib

open OMA.S_oeis_a252178 Fin Finset PowerSeries Matrix

theorem I (p q t : ℕ) (h : p ≤ q) : ∀ m : ℕ, ∑ y ∈ range m, (if t = p - y + (y - q) then 1 else 0 : ℤ) = if t = 0 then min (m : ℤ) (q + 1) - min (m : ℤ) p else (if p < m + t ∧ t ≤ p then 1 else 0) + if q + t < m then 1 else 0
  | 0 => by simp; grind
  | m + 1 => by
    rw [sum_range_succ, I p q t h m]
    grind

theorem Y (p q : ℕ) (h : p ≤ q) : ∀ m : ℕ, ∑ x ∈ range m, ∑ y ∈ range m, (if p - x + (x - q) = p - y + (y - q) then 1 else 0 : ℤ) = if m ≤ p then (m : ℤ) else if m ≤ q then p + (m - p : ℤ) ^ 2 else p + (q + 1 - p) ^ 2 + (m - q - 1) + 2 * min (m - q - 1 : ℤ) p
  | 0 => by simp
  | m + 1 => by
    simp only [sum_range_succ, sum_add_distrib, Y p q h m]
    simp only [eq_comm (b := p - m + (m - q)), I p q _ h]
    grind

def S (n b c : ℕ) : ℤ := ∑ x ∈ range (n + 1), ∑ y ∈ range (n + 1), if min b c - x + (x - max b c) = min b c - y + (y - max b c) then 1 else 0

theorem N {n m} (f : (Fin (m + 1) → Fin (n + 1)) → ℤ) : ∑ x, f x = ∑ v, ∑ y, f (vecCons v y) := by
  rw [← (consEquiv fun _ => Fin (n + 1)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem T (n) : (a n : ℤ) = ∑ b ∈ range (n + 1), ∑ c ∈ range (n + 1), S n b c := by
  rw [a, card_filter]
  push_cast
  simp only [N, S, sum_range]
  rw [sum_comm]
  congr with b
  rw [sum_comm]
  congr! with c _ x _ y
  have u (x : ℕ) : spread x b c = max b.1 c - min b.1 c + (min b.1 c - x + (x - max b.1 c)) ∧ spread b c x = spread x b c := by grind [spread]
  have := u x
  have := u y
  simp [good]
  split_ifs <;> lia

theorem K (n b : ℕ) (h : b ≤ n) : ∀ m ≤ n + 1, 3 * ∑ c ∈ range m, S n b c = 3 * m * (n + 1) + b * (b + 1) * (b + 2) + (m - b) * (m - b - 1) * (m - b + if m ≤ b then -2 else 1) + 3 * if m ≤ min b (n - b) then (m * (m - 1) : ℤ) else if m ≤ max b (n - b) then min (b : ℤ) (n - b) * (2 * m - min (b : ℤ) (n - b) - 1) else (2 * b * (n - b) - (n + 1 - m) * (n - m) : ℤ)
  | 0, _ => by
    simp
    ring
  | m + 1, _ => by
    rw [sum_range_succ, mul_add, K n b h m (by lia), S, Y _ _ (by simp)]
    grind

theorem V (n : ℕ) : ∀ m ≤ n + 1, 6 * ∑ b ∈ range m, ∑ c ∈ range (n + 1), S n b c = m * (2 * m ^ 2 * n - 3 * m * n ^ 2 - 3 * m * n + 2 * n ^ 3 + 15 * n ^ 2 + 17 * n + 6)
  | 0, _ => by simp
  | m + 1, _ => by
    have := K n m (by lia) _ le_rfl
    rw [sum_range_succ, mul_add, V n m (by lia)]
    grind

theorem OMA.solution : type_of% @OMA.S_oeis_a252178.main := by
  have h (n) : 6 * (a n : ℤ) = n ^ 4 + 14 * n ^ 3 + 29 * n ^ 2 + 22 * n + 6 := by grind [T, V n _ le_rfl]
  generalize a = f at *
  constructor
  · ring_nf
    ext (_ | _ | _ | _ | _ | _ | n) <;> simp [coeff_X, coeff_X_pow, coeff_mul_X_pow', -eq_intCast, ← map_ofNat C] <;> grind
  · intro n k
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' k
    grind
