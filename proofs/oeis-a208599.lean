import OMAStatements.S_oeis_a208599
import Mathlib

open OMA.S_oeis_a208599 Finset PowerSeries

abbrev M : ℚ⟦X⟧ := .mk 1

theorem U (n) : ∑ i : Fin n, X ^ i.val = (1 - X ^ n) * M := by
  rw [← geom_sum_mul_neg, mul_assoc, mul_comm (1 - X), mk_one_mul_one_sub_eq_one, mul_one, sum_range]

theorem R {d e j : ℕ} (h : e < d + j) (g : 1 < j) : coeff d (X ^ e * M ^ j) = (descPochhammer ℚ (j - 1)).eval (d + (j - 1 : ℕ) - e : ℚ) / (j - 1).factorial := by
  obtain _ | j := j
  · lia
  have := Nat.cast_choose_eq_descPochhammer_div ℚ (d + j - e) j
  rw [Nat.cast_sub (by lia), Nat.cast_add] at this
  rw [mk_one_pow_eq_mk_choose_add, coeff_X_pow_mul', j.add_sub_cancel, ← this]
  split_ifs with k
  · simp
    congr 1
    lia
  · simp [Nat.choose_eq_zero_of_lt (show d + j - e < j by lia)]

theorem S {d e : ℕ} (f : ℚ⟦X⟧) (h : d < e) : coeff d (X ^ e * f) = 0 := by
  simp [coeff_X_pow_mul', h]

theorem W (n) : (Fintype.card (BalancedWord n) : ℚ) = (115 * n ^ 4 + 230 * n ^ 3 + 185 * n ^ 2 + 70 * n + 12) / 12 := by
  trans coeff (n * 5) ((∑ i : Fin (2 * n + 1), X ^ i.val : ℚ⟦X⟧) ^ 5)
  · simp [Fintype.sum_pow, prod_pow_eq_pow_sum, coeff_X_pow, Fintype.card_subtype, eq_comm, mul_comm]
  · rw [U]
    ring_nf
    have r := @R (n * 5) 0 5 (by lia) (by lia)
    simp at r
    simp (disch := lia) [← pow_add, ← pow_succ', ← map_ofNat C, S, R, descPochhammer_succ_right, Nat.factorial, r]
    ring

theorem B (n) : 5 * (necklaceCount n : ℚ) = Fintype.card (BalancedWord n) + 4 := by
  classical
  have c (g : Fin 5) (h : g ≠ 0) : Fintype.card (AddAction.fixedBy (BalancedWord n) g) = 1 := by
    refine Fintype.card_eq_one_iff.2 ⟨⟨⟨fun _ => ⟨n, by lia⟩, by simp⟩, rfl⟩, ?_⟩
    rintro ⟨⟨f, k⟩, l⟩
    have l i : f (i + g) = f i := congrFun (congrArg Subtype.val l) i
    have e i : f i = f 0 := by fin_cases g <;> fin_cases i <;> grind
    simp [e] at k
    ext i
    simp [e i, k]
  have := AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup (Fin 5) (BalancedWord n)
  rw [Fin.sum_univ_succ, sum_congr rfl fun i _ => c i.succ i.succ_ne_zero] at this
  simp at this
  rw [necklaceCount, Nat.card_eq_fintype_card]
  qify at this
  grind

theorem OMA.solution : type_of% @OMA.S_oeis_a208599.main := by
  have h (n) := (B n).trans (congrArg (· + 4) (W n))
  generalize necklaceCount = f at h ⊢
  refine ⟨?_, fun n k => ?_⟩
  · ring_nf
    ext (_ | _ | _ | _ | _ | _ | n) <;> simp [coeff_X, coeff_X_pow, coeff_mul_X_pow', -eq_ratCast, ← map_ofNat C] <;> grind
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' k
  grind
