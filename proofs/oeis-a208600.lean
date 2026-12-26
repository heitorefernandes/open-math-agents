import OMAStatements.S_oeis_a208600
import Mathlib

open OMA.S_oeis_a208600 Finset PowerSeries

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

abbrev P (n k : ℕ) := {p : Fin k → Fin (2 * n + 1) // ∑ i, (p i).val = n * k}

theorem W (n k) : (Fintype.card (P n k) : ℚ) = coeff (n * k) (((1 - X ^ (2 * n + 1)) * M) ^ k) := by
  simp [← U, Fintype.sum_pow, prod_pow_eq_pow_sum, coeff_X_pow, Fintype.card_subtype, eq_comm]

instance (n) : AddAction (Fin 6) (P n 6) where
  vadd g f := ⟨fun i => f.1 (i + g), (Equiv.sum_comp (.addRight g) fun i => (f.1 i).val).trans f.2⟩
  zero_vadd f := Subtype.ext (funext fun i => congrArg f.1 (add_zero i))
  add_vadd g h f := Subtype.ext (funext fun i => congrArg f.1 (add_assoc i g h).symm)

theorem N (n) : a n = Nat.card (Quotient (AddAction.orbitRel (Fin 6) (P n 6))) := by
  refine (Nat.card_congr (Quot.congr (.ofBijective (fun p => ⟨fun i => (p.1 i).val - n, fun i => by have := (p.1 i).2; lia, by simp [← Nat.cast_sum, p.2, mul_comm]⟩) ⟨fun p q h => ?_, fun f => ?_⟩) fun p q => ?_)).symm
  · have := congrArg Subtype.val h
    simp [funext_iff] at this
    ext i
    simp [this]
  · have k i : ((f.1 i + n).toNat : ℤ) = f.1 i + n := by grind [f.2.1 i]
    refine ⟨⟨fun i => ⟨(f.1 i + n).toNat, by grind [f.2.1 i]⟩, ?_⟩, ?_⟩
    · zify
      simp [k, sum_add_distrib, f.2.2, mul_comm]
    · apply Subtype.ext
      ext i
      simp [k]
  · refine (AddAction.orbitRel _ _).comm'.trans (exists_congr fun r => Subtype.ext_iff.trans (funext_iff.trans (forall_congr' fun i => ?_)))
    change p.1 (i + r) = q.1 i ↔ ((q.1 i).val : ℤ) - n = (p.1 (i + r)).val - n
    simp [Fin.ext_iff, eq_comm]

theorem l {n} (g) (p : AddAction.fixedBy (P n 6) g) i : p.1.1 (i + g) = p.1.1 i := congrFun (congrArg Subtype.val p.2) i

theorem d {n} (p : P n 6) : (p.1 0).val + p.1 1 + p.1 2 + p.1 3 + p.1 4 + p.1 5 = n * 6 := (Fin.sum_univ_six _).symm.trans p.2

theorem x {n} : Fintype.card (AddAction.fixedBy (P n 6) (3 : Fin 6)) = Fintype.card (P n 3) := by
  refine Fintype.card_of_bijective (f := fun p => ⟨![p.1.1 0, p.1.1 1, p.1.1 2], ?_⟩) ⟨fun p q h => ?_, fun ⟨q, k⟩ => ?_⟩
  · have := l 3 p 0
    have := l 3 p 1
    have := l 3 p 2
    have := d p.1
    simp [Fin.sum_univ_three] at *
    grind
  · have := l 3 p
    have := l 3 q
    simp at h
    ext i
    fin_cases i <;> grind
  · refine ⟨⟨⟨![q 0, q 1, q 2, q 0, q 1, q 2], ?_⟩, ?_⟩, ?_⟩
    · simp [Fin.sum_univ_six, Fin.sum_univ_three] at k ⊢
      grind
    · apply Subtype.ext
      ext i
      fin_cases i <;> rfl
    · ext i
      fin_cases i <;> rfl

theorem y {n} (g : Fin 6) (h : g = 2 ∨ g = 4) : Fintype.card (AddAction.fixedBy (P n 6) g) = 2 * n + 1 := by
  refine (Fintype.card_of_bijective (f := fun p => p.1.1 0) ⟨fun p q h => ?_, fun q => ?_⟩).trans (Fintype.card_fin _)
  · have := l g p
    have := l g q
    have := d p.1
    have := d q.1
    ext i
    fin_cases i <;> grind
  · refine ⟨⟨⟨![q, q.rev, q, q.rev, q, q.rev], ?_⟩, ?_⟩, rfl⟩
    · simp [Fin.sum_univ_six]
      grind
    · apply Subtype.ext
      ext i
      obtain rfl | rfl := h <;> fin_cases i <;> rfl

theorem z {n} (g : Fin 6) (h : g = 1 ∨ g = 5) : Fintype.card (AddAction.fixedBy (P n 6) g) = 1 := by
  refine Fintype.card_eq_one_iff.2 ⟨⟨⟨fun _ => ⟨n, by lia⟩, by simp [mul_comm]⟩, rfl⟩, fun p => ?_⟩
  have := l g p
  have := d p.1
  ext i
  fin_cases i <;> grind

theorem w (n) : (Fintype.card (P n 6) : ℚ) = (88 * n ^ 5 + 220 * n ^ 4 + 230 * n ^ 3 + 125 * n ^ 2 + 37 * n + 5) / 5 := by
  rw [W]
  ring_nf
  have r := @R (n * 6) 0 6 (by lia) (by lia)
  simp at r
  simp (disch := lia) [← pow_add, ← pow_succ', ← map_ofNat C, S, R, descPochhammer_succ_right, Nat.factorial, r]
  ring

theorem v (n) : (Fintype.card (P n 3) : ℚ) = 3 * n ^ 2 + 3 * n + 1 := by
  rw [W]
  ring_nf
  have r := @R (n * 3) 0 3 (by lia) (by lia)
  simp at r
  simp (disch := lia) [← pow_add, ← pow_succ', ← map_ofNat C, S, R, descPochhammer_succ_right, Nat.factorial, r]
  ring

theorem B (n) : 30 * (a n : ℚ) = 88 * n ^ 5 + 220 * n ^ 4 + 230 * n ^ 3 + 140 * n ^ 2 + 72 * n + 30 := by
  classical
  have := AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup (Fin 6) (P n 6)
  rw [Fin.sum_univ_six, x, y 2 (.inl rfl), y 4 (.inr rfl), z 1 (.inl rfl), z 5 (.inr rfl)] at this
  simp at this
  rw [N, Nat.card_eq_fintype_card]
  qify at this
  grind [w n, v n]

theorem OMA.solution : type_of% @OMA.S_oeis_a208600.main := by
  have h := B
  generalize a = f at h ⊢
  refine ⟨?_, fun n k => ?_⟩
  · ring_nf
    ext (_ | _ | _ | _ | _ | _ | _ | n) <;> simp [coeff_X, coeff_X_pow, coeff_mul_X_pow', -eq_ratCast, ← map_ofNat C] <;> grind
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' k
  qify
  grind
