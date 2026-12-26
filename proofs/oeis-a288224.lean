import OMAStatements.S_oeis_a288224
import Mathlib

open OMA.S_oeis_a288224 Real

def Y : ℕ → List ℕ
  | 0 => [1, 0]
  | n + 1 => step (Y n)

theorem I : ∀ n, (∀ y, step (iter n ++ y) = iter (n + 1) ++ step y) ∧ (∀ y, step (Y n ++ y) = Y (n + 1) ++ step y) ∧ iter (n + 1) = Y n ++ iter n ∧ Y (n + 2) = iter n ++ Y n
  | 0 | 1 => ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
  | n + 2 => by
    have a := I n
    have b := I (n + 1)
    have d : iter (n + 3) = Y (n + 2) ++ iter (n + 2) := (congrArg step b.2.2.1).trans (b.2.1 _)
    exact ⟨by simp [b, d], by simp [a, b], d, (congrArg step b.2.2.2).trans (b.1 _)⟩

theorem N : ∀ n, 1 < (Y n).length ∧ (Y n).length ≤ (iter n).length ∧ (iter n).length ≤ 2 * (Y n).length
  | 0 | 1 => by decide
  | n + 2 => by grind [I n, I (n + 1), N n, N (n + 1)]

theorem D (u v : List ℕ) (j) : (u ++ v).take j = u.take j ∨ ∃ i, (u ++ v).take j = u ++ v.take i := by
  rw [List.take_append]
  rcases le_total j u.length with h | h
  · simp [Nat.sub_eq_zero_of_le h]
  exact .inr ⟨_, by rw [List.take_of_length_le h]⟩

theorem O : ∀ n, (iter n).length ≤ 2 * (iter n).count 0 ∧ (Y n).length ≤ 2 * (Y n).count 0 ∧ (∀ j, ((iter n).take j).length ≤ 2 * ((iter n).take j).count 0 + 1) ∧ ∀ j, ((Y n).take j).length ≤ 2 * ((Y n).take j).count 0 + 1
  | 0 | 1 => ⟨by decide, by decide, by rintro (_ | _ | _ | _ | j) <;> simp [iter, step], by rintro (_ | _ | _ | j) <;> simp [Y, step]⟩
  | n + 2 => by
    have a := O n
    have b := O (n + 1)
    rw [(I (n + 1)).2.2.1, (I n).2.2.2]
    refine ⟨by grind, by grind, fun j => ?_, fun j => ?_⟩
    · obtain h | ⟨i, h⟩ := D (Y (n + 1)) (iter (n + 1)) j <;> grind
    obtain h | ⟨i, h⟩ := D (iter n) (Y n) j <;> grind

abbrev C := Nat.count (W · = 0)

theorem K : ∀ n, n ≤ (iter (3 * n + 2)).length ∧ C n = ((iter (3 * n + 2)).take n).count 0
  | 0 => by simp
  | n + 1 => by
    have t := K n
    have := N (3 * n + 2)
    rw [C, Nat.count_succ, W, mul_add, add_right_comm, show iter (3 * n + 2 + 3 * 1) = iter (3 * n + 2) ++ (Y (3 * n + 2) ++ iter (3 * n + 2 + 2)) by rw [(I (3 * n + 2 + 2)).2.2.1, (I (3 * n + 2)).2.2.2, List.append_assoc], List.take_succ, List.take_append_of_le_length t.1]
    grind

theorem M : ∃ m : ℝ, (1.38 ≤ m ∧ m < 1.39) ∧ ∀ k, (k - m * C k) ^ 2 ≤ 7 * k := by
  obtain ⟨m, m1, h⟩ : ∃ m : ℝ, (1.38 ≤ m ∧ m < 1.39) ∧ m ^ 2 = 5 * m - 5 := by
    have := sq_sqrt (show (0 : ℝ) ≤ 5 by simp)
    have : 0 ≤ √5 := by simp
    exact ⟨(5 - √5) / 2, by constructor <;> nlinarith, by grind⟩
  let e (u : List ℕ) := u.length - m * u.count 0
  have p u v : e (u ++ v) = e u + e v := by simp [e]; ring
  have c n : e (iter (n + 2)) = (m - 2) * e (iter (n + 1)) := by
    induction n with
    | zero => simp [e, iter, step]; linarith
    | succ n i =>
      have := p (Y (n + 2)) (iter (n + 2))
      rw [← (I (n + 2)).2.2.1, (I n).2.2.2, p, add_comm (e (iter n)), ← p, ← (I n).2.2.1] at this
      rw [this, i]
      linear_combination -e (iter (n + 1)) * h
  have x n : e (iter n) ^ 2 ≤ 0.6 := by
    induction n with
    | zero => simp [e, iter]; nlinarith
    | succ n i =>
      cases n
      · simp [e, iter, step]; nlinarith
      rw [c]
      nlinarith
  have z n : e (Y n) ^ 2 ≤ 0.6 := by
    match n with
    | 0 | 1 => simp [e, Y, step]; nlinarith
    | n + 2 => rw [(I n).2.2.2, p, add_comm, ← p, ← (I n).2.2.1]; exact x _
  have f u v (g : 2 ≤ u.length) (l : v.length ≤ 2 * u.length) (r : e u ^ 2 ≤ 0.6) (s : ∀ j, e (u.take j) ^ 2 ≤ 3 * (u.take j).length) (t : ∀ j, e (v.take j) ^ 2 ≤ 3 * (v.take j).length) j : e ((u ++ v).take j) ^ 2 ≤ 3 * ((u ++ v).take j).length := by
    obtain h | ⟨i, h⟩ := D u v j <;> rw [h]
    · exact s j
    have := t i
    have : ((v.take i).length : ℝ) ≤ 2 * u.length := mod_cast (List.length_take_le' _ _).trans l
    rw [p]
    push_cast [List.length_append]
    rify at g
    nlinarith [sq_nonneg (4 * e u - e (v.take i))]
  have P n : (∀ j, e ((iter n).take j) ^ 2 ≤ 3 * ((iter n).take j).length) ∧ ∀ j, e ((Y n).take j) ^ 2 ≤ 3 * ((Y n).take j).length := by
    induction n using Nat.twoStepInduction with
    | zero | one => constructor <;> rintro (_ | _ | _ | _ | j) <;> simp [iter, Y, step, e] <;> nlinarith
    | more n i k =>
      rw [(I (n + 1)).2.2.1, (I n).2.2.2]
      have := N n
      have := N (n + 1)
      exact ⟨f _ _ (by lia) (by lia) (z _) k.2 k.1, f _ _ (by lia) (by lia) (x _) i.1 i.2⟩
  exact ⟨m, m1, fun k => by have := (P (3 * k + 2)).1 k; simp [e, K k] at this ⊢; linarith [k.cast_nonneg (α := ℝ)]⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a288224.main := by
  obtain ⟨m, m1, h⟩ := M
  have I : (setOf (W · = 0)).Infinite := fun f => by
    obtain ⟨b, l⟩ : ∃ b, ∀ m, C m ≤ b := ⟨_, Nat.count_le_card f⟩
    have := h (9 * b + 99)
    have o : (C (9 * b + 99) : ℝ) ≤ b := mod_cast l _
    have := mul_le_mul (m1.2.le.trans (by norm_num : (1.39 : ℝ) ≤ 1.42)) o (by positivity) (by norm_num)
    push_cast at *
    nlinarith
  have c n : C (a (n + 1)) = n + 1 := Nat.count_nth_succ_of_infinite I n
  refine ⟨m, m1, tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' (Filter.eventually_atTop.2 ⟨1, fun | n + 1, _ => abs_le_sqrt ?_⟩) (sqrt_zero ▸ (tendsto_const_div_atTop_nhds_zero_nat 999).sqrt)), fun | n + 1, _ => ?_⟩
  · have := h (a (n + 1))
    rify [c] at this
    have : m * (n + 1) ≤ 1.42 * (n + 1) := by nlinarith
    have : (a (n + 1) : ℝ) ≤ 99 * (n + 1) := by nlinarith
    field_simp
    push_cast
    nlinarith
  have s := (O (3 * (a (n + 1) - 1) + 2)).2.2.1 (a (n + 1) - 1)
  have : C (a (n + 1) - 1) = n := Nat.count_nth_of_infinite I n
  have r : C (a (n + 1)) ≤ a (n + 1) := Nat.count_le _
  rw [← (K _).2, List.length_take, min_eq_left (K _).1, this] at s
  have : a (n + 1) ≤ 2 * (n + 1) := by lia
  rw [c] at r
  rify at *
  constructor <;> field_simp <;> nlinarith
