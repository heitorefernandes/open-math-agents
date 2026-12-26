import OMAStatements.S_oeis_a286488
import Mathlib

open OMA.S_oeis_a286488 Filter Real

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

abbrev C := Nat.count (w · = 0)

def g (p : ℕ) : ℤ := match p % 4 with | 0 => 3 * tm p | 1 => 3 | 2 => -3 * tm p + 3 | _ => 6 * tm p

theorem K : ∀ k, 3 * C k - k = d (pos k) + g (pos k) ∧ pos k ≤ 4 * k ∧ (pos k % 4 = 2 → tm (pos k) = 0 → tm (pos k + 2) = 1) ∧ (pos k % 4 = 3 → tm (pos k) = 1 → tm (pos k + 1) = 1)
  | 0 => by simp [pos, d, tm, g]
  | k + 1 => by
    rw [C, Nat.count_succ, pos, w]
    have := K k
    generalize pos k = p at *
    obtain ⟨m, rfl | rfl | rfl | rfl⟩ := X p <;> split_ifs <;> grind [d, g, Q m, Q (m + 1)]

theorem R (p) : tm p < 2 ∧ (tm p = tm (p + 1) → p % 2 = 1) ∧ ¬(tm p = tm (p + 2) ∧ tm p = tm (p + 4) ∧ tm (p + 1) = tm (p + 3)) := by
  obtain ⟨m, rfl | rfl | rfl | rfl⟩ := X p <;> grind [Q m, Q (m + 1)]

theorem S (p) : ¬(tm p = tm (p + 2) ∧ tm p = tm (p + 6) ∧ tm p = tm (p + 8)) := by
  obtain ⟨m, rfl | rfl | rfl | rfl⟩ := X p <;> grind [Q m, Q (m + 1), Q (m + 2)]

theorem M (k) : pos (k + 1) = pos k + 4 → w (k + 1) ≠ 0 ∧ w (k + 2) ≠ 0 ∧ w (k + 3) = 0 := by
  have r j := R (pos k + j)
  have : pos (k + 1) = pos k + 4 → tm (pos k + 4) = 1 ∧ tm (pos k + 5) = 1 ∧ tm (pos k + 6) = 0 := by grind (splits := 40) [pos, r 0, r 1, r 2, r 3, r 4, r 5, r 6]
  grind [w, pos, r 7, r 9, S (pos k + 1)]

theorem N (k) : w k = 0 → w (k + 1) = 0 ∨ w (k + 2) = 0 ∨ w (k + 3) = 0 ∨ pos (k + 4) = pos (k + 3) + 4 ∨ pos (k + 3) = pos (k + 2) + 4 := by
  have r j := R (pos k + j)
  grind (splits := 40) [w, pos, r 0, r 1, r 2, r 3, r 4, r 5, r 6, r 7]

theorem H (k) : w k = 0 → w (k + 1) = 0 ∨ w (k + 2) = 0 ∨ w (k + 3) = 0 ∨ w (k + 4) ≠ 0 ∧ (w (k + 5) = 0 ∨ w (k + 6) = 0) := by
  grind [M (k + 2), M (k + 3), N k]

theorem OMA.solution : type_of% @OMA.S_oeis_a286488.main := by
  have h k : (3 * C k - k : ℤ) ^ 2 ≤ 16 * k + 72 := by
    have : -6 ≤ g (pos k) ∧ g (pos k) ≤ 6 := by grind [g, R]
    nlinarith [K k, B (pos k), sq_nonneg (d (pos k) - g (pos k))]
  have I : (setOf (w · = 0)).Infinite := fun f => by
    obtain ⟨b, l⟩ : ∃ b, ∀ m, C m ≤ b := ⟨_, Nat.count_le_card f⟩
    have := h (9 * b + 99)
    have := l (9 * b + 99)
    zify at *
    nlinarith
  have c n : C (a (n + 1)) = n + 1 := Nat.count_nth_succ_of_infinite I n
  constructor
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have := Nat.nth_strictMono I n.lt_succ_self
    have := @Nat.le_nth_of_lt_nth_succ (w · = 0) n
    have := H _ (Nat.nth_mem_of_infinite I n)
    have := Nat.nth_mem_of_infinite I (n + 1)
    simp only [a, Nat.add_sub_cancel]
    clear h c
    by_cases Nat.nth (w · = 0) (n + 1) = Nat.nth (w · = 0) n + 4 <;> grind
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' (Filter.eventually_atTop.2 ⟨1, fun | n + 1, _ => abs_le_sqrt ?_⟩) (sqrt_zero ▸ (tendsto_const_div_atTop_nhds_zero_nat 999).sqrt))
  have := h (a (n + 1))
  rify [c] at this
  have : (a (n + 1) : ℝ) ≤ 99 * (n + 1) := by nlinarith
  field_simp
  push_cast
  nlinarith
