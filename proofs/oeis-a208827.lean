import OMAStatements.S_oeis_a208827
import Mathlib

open OMA.S_oeis_a208827 Finset PowerSeries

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

def e : DihedralGroup 6 → Fin 6 → Fin 6
  | .r k, i => i + show Fin 6 from k
  | .sr k, i => (show Fin 6 from k) - i

instance (n) : MulAction (DihedralGroup 6) (P n 6) where
  smul g f := ⟨fun i => f.1 (e g i), ((show Function.Bijective (e g) by decide +revert).sum_comp fun i => (f.1 i).val).trans f.2⟩
  one_smul f := Subtype.ext (funext fun i => congrArg f.1 ((by decide : ∀ i, e 1 i = i) i))
  mul_smul g h f := Subtype.ext (funext fun i => congrArg f.1 ((by decide : ∀ g h i, e (g * h) i = e h (e g i)) g h i))

theorem N (n) : a n = Nat.card (Quotient (MulAction.orbitRel (DihedralGroup 6) (P n 6))) := by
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
  · refine (MulAction.orbitRel _ _).comm'.trans ?_
    change (∃ g : DihedralGroup 6, _ • _ = _) ↔ ∃ r : Fin 6, (∀ i, ((q.1 i).val : ℤ) - n = (p.1 (i + r)).val - n) ∨ ∀ i, ((q.1 i).val : ℤ) - n = (p.1 (r - i)).val - n
    simp only [sub_left_inj, Nat.cast_inj, Fin.val_inj]
    constructor
    · rintro ⟨r | r, rfl⟩
      exacts [⟨r, .inl fun i => rfl⟩, ⟨r, .inr fun i => rfl⟩]
    · rintro ⟨r, h | h⟩
      exacts [⟨.r r, Subtype.ext (funext fun i => (h i).symm)⟩, ⟨.sr r, Subtype.ext (funext fun i => (h i).symm)⟩]

theorem T {n m} (g : DihedralGroup 6) (p : Fin 6 → Fin m) (s : Fin m → Fin 6) (h : ∀ j, p (s j) = j := by decide) (k : ∀ i, p (e g i) = p i := by decide) (l : ∀ i, ∃ t < 6, (e g)^[t] i = s (p i) := by decide) : Fintype.card (MulAction.fixedBy (P n 6) g) = #{q : Fin m → Fin (2 * n + 1) | ∑ i, (q (p i)).val = n * 6} := by
  rw [← Fintype.card_subtype]
  have r (f : MulAction.fixedBy (P n 6) g) i : f.1.1 (s (p i)) = f.1.1 i := by
    obtain ⟨t, -, h⟩ := l i
    rw [← h]
    clear h
    have z i : f.1.1 (e g i) = f.1.1 i := congrFun (congrArg Subtype.val f.2) i
    induction t generalizing i with
    | zero => rfl
    | succ t h => exact (h _).trans (z i)
  exact Fintype.card_congr ⟨fun f => ⟨fun j => f.1.1 (s j), by simp [r, f.1.2]⟩, fun q => ⟨⟨fun i => q.1 (p i), q.2⟩, Subtype.ext (funext fun i => congrArg q.1 (k i))⟩, fun f => by ext; simp [r], fun q => by ext; simp [h]⟩

theorem v (n) : (Fintype.card (P n 3) : ℚ) = 3 * n ^ 2 + 3 * n + 1 := by
  rw [W]
  ring_nf
  have r := @R (n * 3) 0 3 (by lia) (by lia)
  simp at r
  simp (disch := lia) [← pow_add, ← pow_succ', ← map_ofNat C, S, R, descPochhammer_succ_right, Nat.factorial, r]
  ring

theorem w (n) : (Fintype.card (P n 6) : ℚ) = (88 * n ^ 5 + 220 * n ^ 4 + 230 * n ^ 3 + 125 * n ^ 2 + 37 * n + 5) / 5 := by
  rw [W]
  ring_nf
  have r := @R (n * 6) 0 6 (by lia) (by lia)
  simp at r
  simp (disch := lia) [← pow_add, ← pow_succ', ← map_ofNat C, S, R, descPochhammer_succ_right, Nat.factorial, r]
  ring

theorem X {n} (g) (p : Fin 6 → Fin 3) (s : Fin 3 → Fin 6) (h : ∀ j, p (s j) = j := by decide) (k : ∀ i, p (e g i) = p i := by decide) (l : ∀ i, ∃ t < 6, (e g)^[t] i = s (p i) := by decide) (z : ∀ q : Fin 3 → ℕ, ∑ i, q (p i) = 2 * (q 0 + q 1 + q 2) := by simp [Fin.sum_univ_six]; lia) : Fintype.card (MulAction.fixedBy (P n 6) g) = Fintype.card (P n 3) := by
  rw [T g p s h k l, Fintype.card_subtype]
  congr with q
  rw [z fun j => (q j).val, Fin.sum_univ_three]
  lia

def f (n s : ℤ) := (2 * n + 1 - |s|) * (2 * n + 1 - 2 * |s|)

theorem V (n) : (#{q : Fin 4 → Fin (2 * n + 1) | (q 0).val + q 1 + 2 * (q 2 + q 3) = n * 6} : ℤ) = ∑ s ∈ Icc (-n : ℤ) n, f n s := by
  trans ∑ s ∈ Icc (-n : ℤ) n, (#(Icc (max 0 s) (min (2 * n) (2 * n + s)) ×ˢ Icc (max 0 (-2 * s)) (min (2 * n) (2 * n - 2 * s))) : ℤ)
  · rw [← Nat.cast_sum, ← card_sigma]
    congr 1
    apply card_bij fun q _ => ⟨(q 2 + q 3 : ℤ) - 2 * n, (q 2 : ℤ), (q 0 : ℤ)⟩
    · intro q h
      simp at h ⊢
      lia
    · intro q h r k l
      simp at h k l
      ext i
      fin_cases i <;> simp <;> lia
    · intro ⟨s, a, b⟩ h
      simp at h
      refine ⟨![⟨b.toNat, by lia⟩, ⟨(2 * n - 2 * s - b).toNat, by lia⟩, ⟨a.toNat, by lia⟩, ⟨(2 * n + s - a).toNat, by lia⟩], ?_, ?_⟩ <;> simp <;> lia
  apply sum_congr rfl
  intro s h
  simp [f] at h ⊢
  grind

theorem K (n m : ℕ) : 6 * ∑ s ∈ range (m + 1), f n s = (m + 1) * (6 * (2 * n + 1) ^ 2 - 9 * (2 * n + 1) * m + 2 * m * (2 * m + 1)) := by
  induction m with
  | zero => simp [f]; ring
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih, f]
    grind

theorem Y {n} (g) (p : Fin 6 → Fin 4) (s : Fin 4 → Fin 6) (h : ∀ j, p (s j) = j := by decide) (k : ∀ i, p (e g i) = p i := by decide) (l : ∀ i, ∃ t < 6, (e g)^[t] i = s (p i) := by decide) (z : ∀ q : Fin 4 → ℕ, ∑ i, q (p i) = q 0 + q 1 + 2 * (q 2 + q 3) := by simp [Fin.sum_univ_six]; lia) : 3 * (Fintype.card (MulAction.fixedBy (P n 6) g) : ℤ) = 10 * n ^ 3 + 15 * n ^ 2 + 11 * n + 3 := by
  have := K n n
  rw [T g p s h k l]
  simp only [z fun j => (_ : Fin (2 * n + 1)).val]
  rw [V, sum_Icc_of_even_eq_range (fun _ => by simp [f])]
  simp [f] at this ⊢
  grind

theorem D (c : DihedralGroup 6 → ℕ) : ∑ g, c g = c (.r 0) + c (.r 1) + c (.r 2) + c (.r 3) + c (.r 4) + c (.r 5) + (c (.sr 0) + c (.sr 1) + c (.sr 2) + c (.sr 3) + c (.sr 4) + c (.sr 5)) := by
  rw [← DihedralGroup.equivSum.symm.sum_comp, Fintype.sum_sum_type]
  erw [Fin.sum_univ_six, Fin.sum_univ_six]
  rfl

theorem I (n) : #{q : Fin 1 → Fin (2 * n + 1) | ∑ i, (q ((0 : Fin 6 → Fin 1) i)).val = n * 6} = 1 := by
  refine card_eq_one.2 ⟨fun _ => ⟨n, by lia⟩, ?_⟩
  ext q
  simp [funext_iff, Fin.ext_iff]
  lia

theorem J (n) : #{q : Fin 2 → Fin (2 * n + 1) | ∑ i, (q (![0, 1, 0, 1, 0, 1] i)).val = n * 6} = 2 * n + 1 := by
  refine (card_nbij' (t := univ) (· 0) (fun x => ![x, x.rev]) ?_ ?_ ?_ ?_).trans (card_fin _) <;> intro <;> simp [Fin.sum_univ_six, funext_iff, Fin.ext_iff] <;> lia

theorem O {n} : Fintype.card (MulAction.fixedBy (P n 6) (.r 0 : DihedralGroup 6)) = Fintype.card (P n 6) := by
  simp [T (.r 0) id id, Fintype.card_subtype]

theorem B (n) : 60 * (a n : ℚ) = 88 * n ^ 5 + 220 * n ^ 4 + 280 * n ^ 3 + 260 * n ^ 2 + 172 * n + 60 := by
  classical
  have c := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (DihedralGroup 6) (P n 6)
  rw [D, X (.r 3) ![0, 1, 2, 0, 1, 2] ![0, 1, 2], X (.sr 1) ![0, 0, 1, 2, 2, 1] ![0, 2, 3], X (.sr 3) ![0, 1, 1, 0, 2, 2] ![0, 1, 4], X (.sr 5) ![0, 1, 2, 2, 1, 0] ![0, 1, 2], T (.r 1) (m := 1) 0 0, T (.r 5) (m := 1) 0 0, T (.r 2) ![0, 1, 0, 1, 0, 1] ![0, 1], T (.r 4) ![0, 1, 0, 1, 0, 1] ![0, 1], I, J, DihedralGroup.card, O] at c
  have := Y (n := n) (.sr 0) ![0, 2, 3, 1, 3, 2] ![0, 3, 1, 2]
  have := Y (n := n) (.sr 2) ![2, 0, 2, 3, 1, 3] ![1, 4, 0, 3]
  have := Y (n := n) (.sr 4) ![2, 3, 0, 3, 2, 1] ![2, 5, 0, 1]
  have := w n
  have := v n
  rw [N, Nat.card_eq_fintype_card]
  qify at *
  grind

theorem OMA.solution : type_of% @OMA.S_oeis_a208827.main := by
  have h := B
  generalize a = f at h ⊢
  refine ⟨?_, fun n k => ?_⟩
  · ring_nf
    ext (_ | _ | _ | _ | _ | _ | _ | n) <;> simp [coeff_X, coeff_X_pow, coeff_mul_X_pow', -eq_ratCast, ← map_ofNat C] <;> grind
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' k
  qify
  grind
