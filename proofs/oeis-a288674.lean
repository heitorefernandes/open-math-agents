import OMAStatements.S_oeis_a288674
import Mathlib

open OMA.S_oeis_a288674 Real

theorem I : ∀ n, (∀ y, step (iter n ++ y) = iter (n + 1) ++ step y) ∧ iter (n + 3) = iter n ++ (iter n ++ iter (n + 1))
  | 0 | 1 | 2 => ⟨fun _ => rfl, rfl⟩
  | n + 3 => by
    have a := I n
    have b := I (n + 1)
    have c := I (n + 2)
    refine ⟨by simp [a, b], ?_⟩
    change step (iter (n + 2 + 3)) = _
    rw [c.2, c.1, c.1]
    rfl

abbrev L n := (iter n).length

theorem N : ∀ n, 1 < L n ∧ L n ≤ L (n + 1) ∧ L (n + 1) ≤ 2 * L n ∧ 33 * L n + 8 * L (n + 1) ≤ 25 * L (n + 2)
  | 0 | 1 | 2 => by decide
  | n + 3 => by grind [I n, I (n + 1), I (n + 2), N n, N (n + 1), N (n + 2)]

theorem D (n j) : (iter (n + 3)).take j = (iter n).take j ∨ ∃ i, (iter (n + 3)).take j = iter n ++ (iter n).take i ∨ (iter (n + 3)).take j = iter n ++ (iter n ++ (iter (n + 1)).take i) := by
  rw [(I n).2, List.take_append, List.take_append]
  rcases le_total j (iter n).length with h | h
  · simp [Nat.sub_eq_zero_of_le h]
  rcases le_total (j - (iter n).length) (iter n).length with k | k
  · exact .inr ⟨j - (iter n).length, .inl (by simp [List.take_of_length_le h, Nat.sub_eq_zero_of_le k])⟩
  exact .inr ⟨j - (iter n).length - (iter n).length, .inr (by rw [List.take_of_length_le h, List.take_of_length_le k])⟩

theorem O : ∀ n, (iter n).length ≤ 2 * (iter n).count 0 ∧ ∀ j, ((iter n).take j).length ≤ 2 * ((iter n).take j).count 0 + 1
  | 0 | 1 | 2 => ⟨by decide, by rintro (_ | _ | _ | _ | _ | j) <;> simp [iter, step]⟩
  | n + 3 => by
    rw [(I n).2]
    constructor
    · simp
      grind [O n, O (n + 1)]
    intro j
    rw [← (I n).2]
    obtain h | ⟨i, h | h⟩ := D n j <;> rw [h] <;> grind [O n, O (n + 1)]

abbrev C := Nat.count (W · = 0)

theorem K : ∀ n, n ≤ (iter (3 * n + 2)).length ∧ C n = ((iter (3 * n + 2)).take n).count 0
  | 0 => by simp
  | n + 1 => by
    have t := K n
    have := N (3 * n + 2)
    rw [C, Nat.count_succ, W, mul_add, add_right_comm, (I (3 * n + 2)).2, List.take_succ, List.take_append_of_le_length t.1]
    grind

theorem M : ∃ m : ℝ, (1.41 ≤ m ∧ m < 1.42) ∧ ∀ k, (k - m * C k) ^ 2 ≤ 7 * k := by
  obtain ⟨l, ⟨u, v⟩, h⟩ : ∃ l ∈ Set.Icc (1.521 : ℝ) 1.522, l ^ 3 - l = 2 := intermediate_value_Icc (by norm_num) (by fun_prop) (by norm_num)
  let m := (3 + 4 * l + 2 * l ^ 2) / (2 + 2 * l + 2 * l ^ 2)
  let e (u : List ℕ) := u.length - m * u.count 0
  have p u v : e (u ++ v) = e u + e v := by simp [e]; ring
  have hm : m * (2 + 2 * l + 2 * l ^ 2) = 3 + 4 * l + 2 * l ^ 2 := by simp [m]; field_simp
  have m1 : 1.41 ≤ m ∧ m < 1.42 := by constructor <;> nlinarith
  have c n : e (iter (n + 2)) + l * e (iter (n + 1)) + (l ^ 2 - 1) * e (iter n) = 0 := by
    induction n with
    | zero => simp [e, iter, step]; linarith
    | succ n i => rw [(I n).2, p, p]; linear_combination l * i - e (iter n) * h
  have q n : e (iter (n + 1)) ^ 2 + l * e (iter (n + 1)) * e (iter n) + (l ^ 2 - 1) * e (iter n) ^ 2 ≤ 0.14 * (L n + L (n + 1)) := by
    induction n with
    | zero => simp [e, iter, step, L]; nlinarith
    | succ n i =>
      have := N n
      rify at this
      have : e (iter (n + 2)) ^ 2 + l * e (iter (n + 2)) * e (iter (n + 1)) + (l ^ 2 - 1) * e (iter (n + 1)) ^ 2 = (l ^ 2 - 1) * (e (iter (n + 1)) ^ 2 + l * e (iter (n + 1)) * e (iter n) + (l ^ 2 - 1) * e (iter n) ^ 2) := by
        linear_combination (e (iter (n + 2)) - (l ^ 2 - 1) * e (iter n)) * c n
      rw [this]
      nlinarith
  have x n : e (iter n) ^ 2 ≤ 0.58 * L n := by
    have := N n
    rify at this
    nlinarith [q n, sq_nonneg (e (iter (n + 1)) + l / 2 * e (iter n))]
  have P n : ∀ j, e ((iter n).take j) ^ 2 ≤ 7 * ((iter n).take j).length := by
    induction n using Nat.strong_induction_on with
    | _ n i =>
      match n with
      | 0 | 1 | 2 => rintro (_ | _ | _ | _ | _ | j) <;> simp [iter, step, e] <;> nlinarith
      | n + 3 =>
        intro j
        obtain h | ⟨t, h | h⟩ := D n j <;> rw [h]
        · exact i n (by lia) j
        · have := i n (by lia) t
          have := x n
          have : (((iter n).take t).length : ℝ) ≤ L n := mod_cast List.length_take_le' _ _
          rw [p]
          push_cast [List.length_append]
          nlinarith [sq_nonneg (2 * e (iter n) - e ((iter n).take t))]
        have := i (n + 1) (by lia) t
        have := x n
        have : (((iter (n + 1)).take t).length : ℝ) ≤ 2 * L n := mod_cast (List.length_take_le' _ _).trans (N n).2.2.1
        rw [p, p]
        push_cast [List.length_append]
        nlinarith [sq_nonneg (4 * e (iter n) - e ((iter (n + 1)).take t))]
  exact ⟨m, m1, fun k => by simpa [e, K k] using P (3 * k + 2) k⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a288674.main := by
  obtain ⟨m, m1, h⟩ := M
  have I : (setOf (W · = 0)).Infinite := fun f => by
    obtain ⟨b, l⟩ : ∃ b, ∀ m, C m ≤ b := ⟨_, Nat.count_le_card f⟩
    have := h (9 * b + 99)
    have o : (C (9 * b + 99) : ℝ) ≤ b := mod_cast l _
    have := mul_le_mul m1.2.le o (by positivity) (by norm_num)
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
  have s := (O (3 * (a (n + 1) - 1) + 2)).2 (a (n + 1) - 1)
  have : C (a (n + 1) - 1) = n := Nat.count_nth_of_infinite I n
  have r : C (a (n + 1)) ≤ a (n + 1) := Nat.count_le _
  rw [← (K _).2, List.length_take, min_eq_left (K _).1, this] at s
  have : a (n + 1) ≤ 2 * (n + 1) := by lia
  rw [c] at r
  rify at *
  constructor <;> field_simp <;> nlinarith
