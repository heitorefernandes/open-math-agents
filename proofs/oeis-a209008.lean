import OMAStatements.S_oeis_a209008
import Mathlib
-- Credit: @ceejcake

open OMA.S_oeis_a209008 Finset

abbrev H (n : ℕ) := {f : Fin 4 → ℤ // isValid n f}

instance (n) : MulAction (Multiplicative (Fin 4)) (H n) := rotAction n

noncomputable instance (n) : Fintype (H n) := by
  have : Finite (H n) := (Set.finite_Icc (fun _ => (-n : ℤ)) fun _ => n).subset fun f h => ⟨fun i => (h.1 i).1, fun i => (h.1 i).2⟩
  exact .ofFinite _

open Classical in
noncomputable def N (n) (g : Fin 4) := Fintype.card (MulAction.fixedBy (H n) (Multiplicative.ofAdd g))

theorem T {n β} (g : Fin 4) (t : Finset β) (p : β → Fin 4 → ℤ) (h : ∀ b ∈ t, isValid n (p b) ∧ ∀ i, p b (i + g) = p b i) (k : ∀ b ∈ t, ∀ c ∈ t, p b = p c → b = c) (l : ∀ f, isValid n f → (∀ i, f (i + g) = f i) → ∃ b ∈ t, p b = f) : N n g = #t := by
  classical
  rw [N, ← Fintype.card_coe]
  symm
  refine Fintype.card_of_bijective (f := fun b => ⟨⟨p b, (h b b.2).1⟩, Subtype.ext (funext (h b b.2).2)⟩) ⟨fun b c e => ?_, fun f => ?_⟩
  · exact Subtype.ext (k b b.2 c c.2 (congrArg (·.1.1) e))
  · obtain ⟨b, m, e⟩ := l f.1.1 f.1.2 (congrFun (congrArg Subtype.val f.2))
    exact ⟨⟨b, m⟩, Subtype.ext (Subtype.ext e)⟩

noncomputable def Z (n : ℕ) := (Icc (-(n / 2 : ℕ) : ℤ) (n / 2 : ℕ)).sigma fun s => Icc ((max (-s) (3 * s) - n + 1) / 2) ((n + min (-s) (3 * s)) / 2) ×ˢ Icc ((max (-s) (3 * s) - n + 1) / 2) ((n + min (-s) (3 * s)) / 2)

theorem a0 (n) : N n 0 = #(Z n) := by
  apply T 0 (Z n) fun q => ![q.2.1, -q.2.2, q.1 - q.2.1, q.2.2 - q.1]
  · intro q h
    simp [Z] at h
    simp [isValid, Fin.forall_fin_succ]
    omega
  · rintro ⟨s, x, y⟩ _ ⟨u, v, w⟩ _ h
    simp at h ⊢
    lia
  · intro f h _
    refine ⟨⟨f 0 + f 2, f 0, -f 1⟩, ?_, ?_⟩
    · simp [isValid, Fin.forall_fin_succ] at h
      simp [Z]
      lia
    · ext i
      have := h.2.1
      fin_cases i <;> simp
      lia

theorem a1 (n) (g : Fin 4) (e : g = 1 ∨ g = 3) : N n g = 1 := by
  apply T g {0} 0
  · simp [isValid]
  · simp
  · intro f h k
    have := h.2.1
    refine ⟨0, by simp, funext fun i => ?_⟩
    obtain rfl | rfl := e <;> fin_cases i <;> simp <;> grind

theorem a2 (n) : N n 2 = 2 * (n / 4) + 1 := by
  rw [T 2 (Icc (-(n / 4 : ℕ) : ℤ) (n / 4 : ℕ)) fun x => ![x, -x, x, -x]]
  · simp
    lia
  · intro x h
    simp at h
    simp [isValid, Fin.forall_fin_succ]
    omega
  · simp
  · intro f h k
    have u := k 0
    have v := k 1
    refine ⟨f 0, ?_, ?_⟩
    · simp [isValid, Fin.forall_fin_succ] at h u v ⊢
      omega
    · have := h.2.1
      ext i
      fin_cases i <;> simp <;> grind

def q (n s : ℤ) := n - 2 * |s| + 1 - (n + s) % 2

theorem K (n M : ℕ) : 6 * ∑ s ∈ range (M + 1), q n s ^ 2 = 8 * M ^ 3 - 12 * M ^ 2 * n + 6 * M ^ 2 + 6 * M * n ^ 2 - 6 * M * n + 6 * n ^ 2 - 5 * M + 12 * n + 6 + 12 * M * ((n + M) % 2) - n % 2 * (6 * n + 9) - (n + M) % 2 * (6 * n - 3) := by
  induction M with
  | zero => obtain h | h := Int.emod_two_eq_zero_or_one n <;> simp [q, h] <;> ring
  | succ M h =>
    have k : ((n : ℤ) + (M + 1 : ℕ)) % 2 = 1 - (n + M) % 2 := by lia
    rw [sum_range_succ, mul_add, h, q, Nat.abs_cast, k]
    push_cast
    obtain e | e := Int.emod_two_eq_zero_or_one (n + M) <;> rw [e] <;> ring

theorem W (n) : (#(Z n) : ℤ) = ∑ s ∈ Icc (-(n / 2 : ℕ) : ℤ) (n / 2 : ℕ), q n s ^ 2 := by
  rw [Z, card_sigma, Nat.cast_sum]
  apply sum_congr rfl
  intro s h
  rw [card_product, Nat.cast_mul, pow_two]
  congr <;> simp [q] at h ⊢ <;> grind

theorem B (n) : 4 * a n = #(Z n) + 2 * (n / 4) + 3 := by
  classical
  have h : ∑ g, N n g = _ := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Multiplicative (Fin 4)) (H n)
  rw [Fin.sum_univ_four, a0, a1 _ 1 (.inl rfl), a2, a1 _ 3 (.inr rfl)] at h
  rw [a, Nat.card_eq_fintype_card]
  simp at h
  change 4 * Fintype.card (Quotient (MulAction.orbitRel (Multiplicative (Fin 4)) (H n))) = _
  lia

theorem C (n) : 48 * (a n : ℤ) = 4 * n ^ 3 + 6 * n ^ 2 + 20 * n + if (n : ℤ) % 2 = 0 then 48 else 18 := by
  have h := K n (n / 2)
  have k := W n
  have b := B n
  have z (x : ℤ) : ((n : ℤ) - x) % 2 = (n + x) % 2 := by lia
  rw [sum_Icc_of_even_eq_range (fun x => by simp [q, ← sub_eq_add_neg, z]), show q n 0 = n + 1 - n % 2 by simp [q]] at k
  have e : (n : ℤ) = 2 * (n / 2) + n % 2 := by lia
  have f : (n : ℤ) / 2 = 2 * (n / 4) + if (n + n / 2 : ℤ) % 2 = n % 2 then 0 else 1 := by omega
  zify at b h k
  generalize ∑ s ∈ range (n / 2 + 1), q n s ^ 2 = S at h k
  obtain p | p := Int.emod_two_eq_zero_or_one n <;> obtain r | r := Int.emod_two_eq_zero_or_one (n + n / 2) <;> simp only [p, r, if_true, if_false, one_ne_zero, zero_ne_one] at e f h k ⊢ <;> clear p r z <;> generalize (n : ℤ) / 4 = y at * <;> generalize (n : ℤ) / 2 = x at * <;> generalize (n : ℤ) = N at * <;> subst f <;> subst e <;> simp at k ⊢ <;> linear_combination 12 * b + 12 * k + 4 * h

theorem OMA.solution : type_of% @OMA.S_oeis_a209008.main := by
  constructor <;> intro n _ k <;> have := C n
  · rw [if_pos (by grind)] at this
    exact_mod_cast this
  · rw [if_neg (by grind)] at this
    exact_mod_cast this
