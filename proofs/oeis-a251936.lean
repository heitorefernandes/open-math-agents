import OMAStatements.S_oeis_a251936
import Mathlib

open OMA.S_oeis_a251936 Fin Finset PowerSeries Matrix

theorem I (p q t : ℕ) (h : p ≤ q) : ∀ m : ℕ, ∑ y ∈ range m, (if t = q - max y p + (y - q) then 1 else 0 : ℤ) = (if t = q - p then min (m : ℤ) (p + 1) else if t < q - p ∧ q < m + t then 1 else 0) + if 0 < t ∧ q + t < m then 1 else 0
  | 0 => by simp; grind
  | m + 1 => by
    rw [sum_range_succ, I p q t h m]
    grind (splits := 20)

theorem Y (p q : ℕ) (h : p ≤ q) : ∀ m : ℕ, ∑ x ∈ range m, ∑ y ∈ range m, (if q - max x p + (x - q) = q - max y p + (y - q) then 1 else 0 : ℤ) = if m ≤ p then (m : ℤ) ^ 2 else (p + 1) ^ 2 + (m - p - 1) + if p = q ∨ m ≤ q then 0 else if 2 * q < m + p then (2 * q : ℤ) else 2 * (m - q - 1 : ℤ)
  | 0 => by simp
  | m + 1 => by
    simp only [sum_range_succ, sum_add_distrib, Y p q h m]
    simp only [eq_comm (b := q - max m p + (m - q)), I p q _ h]
    grind

def S (n b c : ℕ) : ℤ := ∑ x ∈ range (n + 1), ∑ y ∈ range (n + 1), if max b c - max x (min b c) + (x - max b c) = max b c - max y (min b c) + (y - max b c) then 1 else 0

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
  have u (x : ℕ) : topgap x b c = max b.1 c - max x (min b.1 c) + (x - max b.1 c) ∧ topgap b c x = topgap x b c := by grind [topgap, med]
  have := u x
  have := u y
  simp [good]
  split_ifs <;> lia

theorem K (n q : ℕ) (h : q ≤ n) : ∀ m ≤ q, 3 * ∑ c ∈ range m, S n q c = m * (m ^ 2 + 3 * n + 6 * q + 2) - 6 * (2 * q - n) * if 2 * q ≤ n then 0 else min (m : ℤ) (2 * q - n)
  | 0, _ => by simp; lia
  | m + 1, _ => by
    rw [sum_range_succ, mul_add, K n q h m (by lia), S, Y _ _ (by simp)]
    grind (splits := 20)

theorem V (n : ℕ) : ∀ m ≤ n + 1, 6 * ∑ b ∈ range m, ∑ c ∈ range m, S n b c = m * (m ^ 3 + 8 * m ^ 2 + 6 * m * n - 7 * m + 4) - 4 * if 2 * m ≤ n then 0 else ((2 * m - n) * (2 * m - n - 1) * (2 * m - n - 2) : ℤ)
  | 0, _ => by simp
  | m + 1, _ => by
    have := K n m (by lia) _ le_rfl
    have s (b) : S n b m = S n m b := by simp [S, min_comm, max_comm]
    have := V n m (by lia)
    simp only [sum_range_succ, sum_add_distrib, s]
    rw [S, Y _ _ (by simp)]
    have := min_eq_right (by lia : (2 * m - n : ℤ) ≤ m)
    obtain rfl | rfl | h : n = 2 * m ∨ n = 2 * m + 1 ∨ n / 2 ≠ m := by lia
    all_goals split_ifs at * <;> grind

theorem OMA.solution : type_of% @OMA.S_oeis_a251936.main := by
  have h (n) : 6 * (a n : ℤ) = n ^ 4 + 14 * n ^ 3 + 23 * n ^ 2 + 16 * n + 6 := by grind [T, V n _ le_rfl]
  generalize a = f at *
  constructor
  · ring_nf
    ext (_ | _ | _ | _ | _ | _ | n) <;> simp [coeff_X, coeff_X_pow, coeff_mul_X_pow', -eq_intCast, ← map_ofNat C] <;> grind
  · intro n k
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' k
    grind
