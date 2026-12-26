import OMAStatements.S_oeis_a248836
import Mathlib

open OMA.S_oeis_a248836 Finset PowerSeries Nat Matrix

abbrev s := OMA.S_oeis_a248836.sinSeries

noncomputable abbrev d := derivative ℚ

theorem d2 : d (d s) = -s := by
  ext n
  simp [coeff_derivative, s, sinSeries, factorial_succ, add_assoc, (by lia : (n + 2) / 2 = n / 2 + 1), pow_succ]
  split_ifs
  · field_simp
    ring
  · rfl

theorem c0 : constantCoeff s = 0 ∧ constantCoeff (d s) = 1 := by
  simp only [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]
  simp [s, sinSeries]

theorem d3 : d s ^ 2 = (1 - s) * (1 + s) := by
  apply derivative.ext
  · simp [derivative_pow, d2]
    ring
  · simp [c0]

noncomputable def A := (1 - s)⁻¹

theorem A1 : (1 - s) * A = 1 := PowerSeries.mul_inv_cancel _ (by simp [c0])

noncomputable def B := d s * A

theorem dA : d A = A * B := by
  simp [A, B]
  ring

theorem dB : d B = A := by
  simp [B, dA, d2]
  grind [d3, A1, B]

noncomputable def P : ℕ → ℚ⟦X⟧ × ℚ⟦X⟧
  | 0 => (A ^ 2 * B, A ^ 2)
  | a + 1 => (d (P a).1 - (P a).2, d (P a).2 + (P a).1)

theorem T0 : ∀ a, d^[a] (A ^ 2) = d s * (P a).1 - s * (P a).2
  | 0 => by
    simp [P, B]
    grind [d3, A1]
  | a + 1 => by
    rw [Function.iterate_succ_apply', T0 a]
    simp [P, d2]
    ring

noncomputable def E (n : ℕ) (F : ℚ⟦X⟧) := constantCoeff (d^[n] F)

theorem U : ∀ a b, E b (P a).2 = E a (P b).1
  | 0, b => by simp [E, P, T0, c0]
  | a + 1, b => by
    have := U a (b + 1)
    have := U b a
    simp_all [E, P, iterate_map_add, iterate_map_sub]
termination_by a b => (a + b, a)
decreasing_by all_goals grind [Prod.lex_def]

theorem H (o z r : ℕ) : E (r + 1) (A ^ z * B ^ o) = z * E r (A ^ z * B ^ (o + 1)) + o * E r (A ^ (z + 1) * B ^ (o - 1)) := by
  have : d (A ^ z * B ^ o) = z • (A ^ z * B ^ (o + 1)) + o • (A ^ (z + 1) * B ^ (o - 1)) := by
    cases z <;> cases o <;> simp [dA, dB, Derivation.leibniz_pow, -mul_eq_mul_left_iff] <;> ring
  simp [E, this, iterate_map_add, iterate_map_nsmul, -nsmul_eq_mul]
  simp


theorem A0 : constantCoeff A = 1 := by simp [A, c0]

theorem K : ∀ a b, ∑ j ∈ range (b + 1), (kurkovR (a + b + 1) j : ℚ) = E b (P a).1
  | 0, 0 => by simp [kurkovR, E, P, B, A0, c0]
  | a + 1, 0 => by
    have k := K 0 a
    have u := U 0 (a + 1)
    have h := H 0 2 a
    simp [P] at k u h
    rw [zero_add, sum_range_one, kurkovR, if_pos (by simp), Nat.sub_zero, sum_range_succ, kurkovR.eq_def (a + 1) (a + 1)]
    simp [P, ← u, h, k, ← sum_range fun j => (kurkovR (a + 1) j : ℚ), two_mul]
  | a, b + 1 => by
    have k := K (a + 1) b
    have := K b a
    have := U a b
    rw [sum_range_succ, show a + (b + 1) + 1 = a + 1 + b + 1 by lia, k, kurkovR, if_pos (by lia), show a + 1 + b + 1 - (b + 1) = a + 1 by lia, show a + 1 + b = b + a + 1 by lia]
    simp_all [E, P, iterate_map_sub]
termination_by a b => (a + b, b)
decreasing_by all_goals grind [Prod.lex_def]


theorem N {n m} (f : (Fin (m + 1) → Fin n) → ℚ) : ∑ x, f x = ∑ v, ∑ y, f (vecCons v y) := by
  rw [← (Fin.consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type]
  rfl

theorem L {M : ℕ} : ∀ (r m : ℕ) (c : Fin M → ℕ) (Z O : Finset (Fin M)), m + r ≤ M → (∀ v, (v ∈ Z ↔ c v = 2 ∧ v < m) ∧ (v ∈ O ↔ c v = 1 ∧ v < m) ∧ c v ≤ 2 ∧ (c v ≠ 2 → v < m)) → (∑ y : Fin r → Fin M, if (∀ i, y i < m + i.1) ∧ ∀ v, #{i | y i = v} ≤ c v then 1 else 0) = E r (A ^ #Z * B ^ #O)
  | 0, m, c, _, _, _, _ => by simp [E, A0, B, c0]
  | r + 1, m, c, Z, O, h, i => by
    rw [N, H]
    trans ∑ w, ((if w ∈ Z then E r (A ^ #Z * B ^ (#O + 1)) else 0) + if w ∈ O then E r (A ^ (#Z + 1) * B ^ (#O - 1)) else 0)
    · congr with w
      by_cases g : w ∈ Z ∨ w ∈ O
      · have q := L r (m + 1) (fun v => c v - if v = w then 1 else 0) (insert ⟨m, by lia⟩ (Z.erase w)) (if w ∈ Z then insert w O else O.erase w) (by lia) (by grind)
        refine .trans (sum_congr rfl fun y _ => ?_) (q.trans ?_)
        · congr! 1
          simp [Fin.forall_fin_succ, Fin.card_filter_univ_succ]
          grind
        rw [card_insert_of_notMem (by simp [i])]
        have := @card_erase_add_one _ Z w
        by_cases w ∈ Z <;> by_cases w ∈ O <;> simp_all [-i] <;> grind
      · rw [sum_eq_zero, if_neg, if_neg] <;> try grind
        intro y _
        simp [Fin.card_filter_univ_succ, Fin.forall_fin_succ]
        grind
    simp [sum_add_distrib]

theorem Z (n) : (a248836 n : ℚ) = E n (A ^ 2) := by
  have := L n 2 (fun _ : Fin (n + 2) => 2) {v | v.1 < 2} ∅ (by lia) (by simp)
  have k : #{v : Fin (n + 2) | v.1 ≤ 1} = 2 := by simp [Fin.card_filter_univ_succ]
  have e : a248836 n = #{y : Fin n → Fin (n + 2) | (∀ i, y i < 2 + i.1) ∧ ∀ v, #{i | y i = v} ≤ 2} := by
    rw [← Set.ncard_coe_finset]
    refine (Set.ncard_congr (fun y _ i => (y i).val) ?_ ?_ ?_).symm
    · intro y
      simp
      intro h k
      refine ⟨by grind, fun v => ?_⟩
      by_cases g : ∃ i, (y i).1 = v
      · obtain ⟨i, rfl⟩ := g
        simp [← Fin.ext_iff, k]
      · simp_all
    · intro x y _ _ h
      ext i
      exact congrFun h i
    · rintro x ⟨h, k⟩
      exact ⟨fun i => ⟨x i, by grind⟩, by simp [Fin.ext_iff, k]; grind, rfl⟩
  rw [e]
  simp_all

theorem OMA.solution : type_of% @OMA.S_oeis_a248836.main := by
  constructor
  · have : a248836Egf = A ^ 2 := by
      ext n
      simp [a248836Egf, Z, E, constantCoeff_iterate_derivative, n.factorial_ne_zero]
    rw [this, ← mul_pow, A1, one_pow]
  · intro n
    qify
    have := K n 0
    have := U 0 n
    simp_all [Z, P]
