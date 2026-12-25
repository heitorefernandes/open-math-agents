import OMAStatements.S_oeis_a286057
import Mathlib

open OMA.S_oeis_a286057 Filter Real

theorem T m : tm (2 * m) = tm m ∧ tm (2 * m + 1) = 1 - tm m ∧ tm m < 2 := by
  cases m <;> simp [tm, mul_add] <;> grind

def d : ℕ → ℤ
  | 0 => 0
  | n + 1 => d n + if tm n = tm (n + 1) then 2 else -1

theorem E : ∀ m, d (2 * m) = -d m ∧ d (2 * m + 1) = -1 - d m
  | 0 => by simp [d, tm]
  | m + 1 => by grind [d, T m, T (m + 1), E m]

theorem B n : d n ^ 2 ≤ 2 * n := by
  induction n using Nat.evenOddRec <;> simp [d.eq_1, E] <;> nlinarith

theorem Q m : tm (4 * m) = tm m ∧ tm (4 * m + 1) = 1 - tm m ∧ tm (4 * m + 2) = 1 - tm m ∧ tm (4 * m + 3) = tm m ∧ tm m < 2 := by
  grind [T m, T (2 * m), T (2 * m + 1)]

theorem X (p : ℕ) : ∃ m, p = 4 * m ∨ p = 4 * m + 1 ∨ p = 4 * m + 2 ∨ p = 4 * m + 3 := ⟨p / 4, by lia⟩

abbrev C := Nat.count (w · = 1)

def g (p : ℕ) : ℤ := if p % 2 = 0 then 0 else -4 * tm p - 1

theorem K : ∀ k, 4 * C k - 3 * k = -2 * d (pos k) + g (pos k) ∧ pos k ≤ 4 * k ∧ (pos k % 4 = 3 → tm (pos k) = 1 → tm (pos k + 1) = 1)
  | 0 => by simp [pos, d, tm, g]
  | k + 1 => by
    rw [C, Nat.count_succ, pos, w]
    have := K k
    generalize pos k = p at *
    obtain ⟨m, rfl | rfl | rfl | rfl⟩ := X p <;> split_ifs <;> grind [d, g, Q m, Q (m + 1)]

theorem OMA.solution : type_of% @OMA.S_oeis_a286057.main := by
  have h k : (4 * C k - 3 * k : ℤ) ^ 2 ≤ 64 * k + 50 := by
    have : -5 ≤ g (pos k) ∧ g (pos k) ≤ 5 := by grind [g, T (pos k)]
    nlinarith [K k, B (pos k), sq_nonneg (-2 * d (pos k) - g (pos k))]
  have I : (setOf (w · = 1)).Infinite := fun f => by
    obtain ⟨b, l⟩ : ∃ b, ∀ m, C m ≤ b := ⟨_, Nat.count_le_card f⟩
    have := h (9 * b + 99)
    have := l (9 * b + 99)
    zify at *
    nlinarith
  have c n : C (a (n + 1)) = n + 1 := Nat.count_nth_succ_of_infinite I n
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' (Filter.eventually_atTop.2 ⟨1, fun | n + 1, _ => abs_le_sqrt ?_⟩) (sqrt_zero ▸ (tendsto_const_div_atTop_nhds_zero_nat 999).sqrt))
  have := h (a (n + 1))
  rify [c] at this
  have : (a (n + 1) : ℝ) ≤ 99 * (n + 1) := by nlinarith
  field_simp
  push_cast
  nlinarith
