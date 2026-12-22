import OMAStatements.S_oeis_a285600
import Mathlib

open OMA.S_oeis_a285600 Filter Real

def g : ℝ → List ℕ → Prop
  | x, b :: w => let y := x + 1 - if b = 0 then (5 + √17) / 2 else 0; -9 < y ∧ y < 9 ∧ g y w
  | _, _ => True

lemma s : √17 ^ 2 = 17 ∧ 4 < √17 ∧ √17 < 4.3 := by norm_num [lt_sqrt, sqrt_lt']

lemma l : ∀ w x y, -9 < x → x < 9 → y = (3 - √17) / 2 * x → g x w → g y (w.flatMap sigma) ∧ 2 * w.length ≤ (w.flatMap sigma).length
  | [], _, _ => by simp [g]
  | b :: w, x, y => by
    intros
    have := l w
    have : -5.1 < y ∧ y < 5.1 := by constructor <;> nlinarith [s]
    cases b <;> simp [sigma, g] at * <;> grind [s]

lemma t w : ∀ x N, N ≤ w.length → g x w → |x| < 9 → |x + N - (5 + √17) / 2 * (w.take N).count 0| < 9 := by
  induction w <;> rintro x (_ | N) <;> simp [g, List.count_cons] <;> grind

lemma J k : k < (iter k).length ∧ g 0 (iter k) ∧ ∃ r, iter (k + 1) = iter k ++ r := by
  induction k with
  | zero => simp [iter, g, sigma]; grind
  | succ k h =>
    have : ∀ k, iter (k + 1) = ((iter k).flatMap sigma).flatMap sigma := fun k => Function.iterate_succ_apply' ..
    grind [l _ 0 0]

abbrev C := Nat.count fun i => 1 ≤ i ∧ A285599 i = 0

lemma K : ∀ N, C (N + 1) = ((iter N).take N).count 0
  | 0 => rfl
  | N + 1 => by
    grind [A285599, List.take_succ, K N, J N]

theorem OMA.solution : type_of% @OMA.S_oeis_a285600.main := by
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' (eventually_atTop.2 ⟨1, fun | n + 1, _ => ?_⟩) (tendsto_const_div_atTop_nhds_zero_nat 9))
  have h N : |N - (5 + √17) / 2 * C (N + 1)| < 9 := by
    grind [K, J N, t (iter N) 0 N]
  obtain ⟨q, c, e⟩ : ∃ q, C (q + 1) = n + 1 ∧ a (n + 1) = q := ⟨_, Nat.count_nth_succ fun f => by
    have := h (5 * n + 9)
    have := Nat.count_le_card f (5 * n + 10)
    by_contra!
    rify [C, abs_lt] at *
    nlinarith [s], rfl⟩
  simp [abs_le]
  field_simp
  grind [c ▸ h q]
