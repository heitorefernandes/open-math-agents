import OMAStatements.S_oeis_a208971
import Mathlib
-- Credit: @ceejcake

open OMA.S_oeis_a208971 Finset

abbrev H (n : ℕ) := {f : ZMod 4 → ℤ // isValid n f}

instance (n) : MulAction (DihedralGroup 4) (H n) := dihedralAction n

noncomputable instance (n) : Fintype (H n) := by
  have : Finite (H n) := (Set.finite_Icc (fun _ => (-n : ℤ)) fun _ => n).subset fun f h => ⟨fun i => (h.1 i).1, fun i => (h.1 i).2⟩
  exact .ofFinite _

def e : DihedralGroup 4 → ZMod 4 → ZMod 4
  | .r k, i => i + k
  | .sr k, i => k - i

theorem I {p : ZMod 4 → Prop} : (∀ i, p i) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 := ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun ⟨a, b, c, d⟩ i => by fin_cases i <;> assumption⟩

theorem J {n f} : isValid n f ↔ f 0 + f 1 + f 2 + f 3 = 0 ∧ |f 0 + f 2 + 2 * f 0| ≤ n ∧ |2 * f 0 - 3 * (f 0 + f 2)| ≤ n ∧ |f 0 + f 2 - 2 * f 1| ≤ n ∧ |-2 * f 1 - 3 * (f 0 + f 2)| ≤ n := by
  norm_num [isValid, I, show f 4 = f 0 from rfl, show f 5 = f 1 from rfl, abs_le]
  omega

theorem L {n a b c d} : isValid n (![a, b, c, d] : Fin 4 → ℤ) ↔ a + b + c + d = 0 ∧ |a + c + 2 * a| ≤ n ∧ |2 * a - 3 * (a + c)| ≤ n ∧ |a + c - 2 * b| ≤ n ∧ |-2 * b - 3 * (a + c)| ≤ n := J

theorem F {a b c d : ℤ} {f : ZMod 4 → ℤ} (h : a = f 0 ∧ b = f 1 ∧ c = f 2 ∧ d = f 3) : (![a, b, c, d] : Fin 4 → ℤ) = f := funext (I.2 h)

open Classical in
noncomputable def N (n) (g : DihedralGroup 4) := Fintype.card (MulAction.fixedBy (H n) g)

theorem T {n β} (g : DihedralGroup 4) (t : Finset β) (p : β → Fin 4 → ℤ) (h : ∀ b ∈ t, isValid n (p b) ∧ ∀ i, p b (e g i) = p b i) (k : ∀ b ∈ t, ∀ c ∈ t, p b = p c → b = c) (l : ∀ f, isValid n f → (∀ i, f (e g i) = f i) → ∃ b ∈ t, p b = f) : N n g = #t := by
  classical
  rw [N, ← Fintype.card_coe]
  symm
  refine Fintype.card_of_bijective (f := fun b => ⟨⟨p b, (h b b.2).1⟩, Subtype.ext (funext fun i => ?_)⟩) ⟨fun b c e => ?_, fun f => ?_⟩
  · cases g <;> exact (h b b.2).2 i
  · exact Subtype.ext (k b b.2 c c.2 (congrArg (·.1.1) e))
  · obtain ⟨b, m, e⟩ := l f.1.1 f.1.2 fun i => by cases g <;> exact congrFun (congrArg Subtype.val f.2) i
    exact ⟨⟨b, m⟩, Subtype.ext (Subtype.ext e)⟩

noncomputable def A (n s : ℤ) := Icc ((max (-s) (3 * s) - n + 1) / 2) ((n + min (-s) (3 * s)) / 2)

noncomputable def Z (n : ℕ) := (Icc (-(n / 2 : ℕ) : ℤ) (n / 2 : ℕ)).sigma fun s => A n s ×ˢ A n s

noncomputable def V (n : ℕ) := (Icc (-(n / 4 : ℕ) : ℤ) (n / 4 : ℕ)).sigma fun y => A n (2 * y)

theorem a0 (n) : N n (.r 0) = #(Z n) := by
  apply T _ (Z n) fun q => ![q.2.1, -q.2.2, q.1 - q.2.1, q.2.2 - q.1]
  · intro q h
    simp [Z, A] at h
    refine ⟨L.2 ?_, I.2 ⟨rfl, rfl, rfl, rfl⟩⟩
    simp only [abs_le]
    omega
  · rintro ⟨s, x, y⟩ _ ⟨u, v, w⟩ _ h
    simp at h ⊢
    lia
  · intro f h _
    simp only [J, abs_le] at h
    refine ⟨⟨f 0 + f 2, f 0, -f 1⟩, ?_, F ?_⟩
    · simp [Z, A]
      omega
    · simp
      lia

theorem a1 (n) (g : ZMod 4) (h : g = 1 ∨ g = 3) : N n (.r g) = 1 := by
  apply T _ {0} fun _ => ![0, 0, 0, 0]
  · obtain rfl | rfl := h <;> exact fun _ _ => ⟨L.2 (by simp), I.2 ⟨rfl, rfl, rfl, rfl⟩⟩
  · simp
  · intro f k l
    have := (J.1 k).1
    refine ⟨0, by simp, F ?_⟩
    obtain rfl | rfl := h
    · have : f 1 = f 0 := l 0
      have : f 2 = f 1 := l 1
      have : f 3 = f 2 := l 2
      lia
    · have : f 3 = f 0 := l 0
      have : f 2 = f 3 := l 3
      have : f 1 = f 2 := l 2
      lia

theorem a2 (n) : N n (.r 2) = 2 * (n / 4) + 1 := by
  rw [T _ (Icc (-(n / 4 : ℕ) : ℤ) (n / 4 : ℕ)) fun x => ![x, -x, x, -x]]
  · simp
    lia
  · intro x h
    simp at h
    refine ⟨L.2 ?_, I.2 ⟨rfl, rfl, rfl, rfl⟩⟩
    simp only [abs_le]
    omega
  · simp
  · intro f h k
    have : f 2 = f 0 := k 0
    have : f 3 = f 1 := k 1
    simp only [J, abs_le] at h
    refine ⟨f 0, ?_, F ?_⟩ <;> simp <;> omega

theorem c' : ∀ k, (.r 1 * .sr k * (.r 1)⁻¹ : DihedralGroup 4) = .sr (k + 2) := by decide

theorem c (n) (k : ZMod 4) : N n (.sr (k + 2)) = N n (.sr k) := by
  classical
  rw [← c']
  exact Fintype.card_congr ((Equiv.setCongr (MulAction.smul_fixedBy (H n) (.sr k) (.r 1 : DihedralGroup 4)).symm).trans ((MulAction.toPerm (.r 1 : DihedralGroup 4)).image _).symm)

theorem a3 (n) : N n (.sr 1) = 2 * (n / 2) + 1 := by
  rw [T _ (Icc (-(n / 2 : ℕ) : ℤ) (n / 2 : ℕ)) fun x => ![x, x, -x, -x]]
  · simp
    lia
  · intro x h
    simp at h
    refine ⟨L.2 ?_, I.2 ⟨rfl, rfl, rfl, rfl⟩⟩
    simp only [abs_le]
    omega
  · simp
  · intro f h k
    have : f 1 = f 0 := k 0
    have : f 3 = f 2 := k 2
    simp only [J, abs_le] at h
    refine ⟨f 0, ?_, F ?_⟩ <;> simp <;> omega

theorem a4 (n) : N n (.sr 0) = #(V n) := by
  apply T _ (V n) fun q => ![q.2, -q.1, 2 * q.1 - q.2, -q.1]
  · intro q h
    simp [V, A] at h
    refine ⟨L.2 ?_, I.2 ⟨rfl, rfl, rfl, rfl⟩⟩
    simp only [abs_le]
    omega
  · rintro ⟨s, x⟩ _ ⟨u, v⟩ _ h
    simp at h ⊢
    lia
  · intro f h k
    have : f 3 = f 1 := k 1
    simp only [J, abs_le] at h
    refine ⟨⟨-f 1, f 0⟩, ?_, F ?_⟩ <;> simp [V, A] <;> omega

theorem U (n) : (#(V n) : ℤ) = (n / 2) ^ 2 + n / 2 + 1 := by
  trans ∑ y ∈ Icc (-(n / 4 : ℕ) : ℤ) (n / 4 : ℕ), (2 * (n / 2) + 1 - 4 * |y|)
  · rw [V, card_sigma, Nat.cast_sum]
    apply sum_congr rfl
    intro s h
    simp [A] at h ⊢
    grind
  · have h (M : ℕ) : ∑ y ∈ range (M + 1), (2 * (n / 2) + 1 - 4 * |(y : ℤ)|) = (M + 1) * (2 * (n / 2) + 1 - 2 * M) := by
      induction M with
      | zero => simp
      | succ M h =>
        rw [sum_range_succ, h, Nat.abs_cast]
        push_cast
        ring
    rw [sum_Icc_of_even_eq_range (fun _ => by simp), h]
    obtain e | e : (n : ℤ) / 2 = 2 * (n / 4) ∨ (n : ℤ) / 2 = 2 * (n / 4) + 1 := by omega
    all_goals
      simp [e]
      ring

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
  congr <;> simp [q, A] at h ⊢ <;> grind

theorem D (c : DihedralGroup 4 → ℕ) : ∑ g, c g = c (.r 0) + c (.r 1) + c (.r 2) + c (.r 3) + (c (.sr 0) + c (.sr 1) + c (.sr 2) + c (.sr 3)) := by
  rw [← DihedralGroup.equivSum.symm.sum_comp, Fintype.sum_sum_type]
  erw [Fin.sum_univ_four, Fin.sum_univ_four]
  rfl

theorem B (n) : 8 * a n = #(Z n) + 2 * (n / 4) + 4 * (n / 2) + 2 * #(V n) + 5 := by
  classical
  have h : ∑ g, N n g = _ := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (DihedralGroup 4) (H n)
  rw [D, a0, a1 _ 1 (.inl rfl), a2, a1 _ 3 (.inr rfl), a4, a3, show (2 : ZMod 4) = 0 + 2 by simp, c, a4, show (3 : ZMod 4) = 1 + 2 by rfl, c, a3, DihedralGroup.card] at h
  rw [a, Nat.card_eq_fintype_card]
  change 8 * Fintype.card (Quotient (MulAction.orbitRel (DihedralGroup 4) (H n))) = _
  lia

theorem C (n) : 48 * (a n : ℤ) = 2 * n ^ 3 + 6 * n ^ 2 + if (n : ℤ) % 2 = 0 then (28 * n + 48 : ℤ) else 22 * n + 18 := by
  have h := K n (n / 2)
  have k := W n
  have b := B n
  have u := U n
  have z (x : ℤ) : ((n : ℤ) - x) % 2 = (n + x) % 2 := by lia
  rw [sum_Icc_of_even_eq_range (fun x => by simp [q, ← sub_eq_add_neg, z]), show q n 0 = n + 1 - n % 2 by simp [q]] at k
  have e : (n : ℤ) = 2 * (n / 2) + n % 2 := by lia
  have f : (n : ℤ) / 2 = 2 * (n / 4) + if (n + n / 2 : ℤ) % 2 = n % 2 then 0 else 1 := by omega
  zify at b h k u
  generalize ∑ s ∈ range (n / 2 + 1), q n s ^ 2 = S at h k
  obtain p | p := Int.emod_two_eq_zero_or_one n <;> obtain r | r := Int.emod_two_eq_zero_or_one (n + n / 2) <;> simp only [p, r, if_true, if_false, one_ne_zero, zero_ne_one] at e f h k ⊢ <;> clear p r z <;> generalize (n : ℤ) / 4 = y at * <;> generalize (n : ℤ) / 2 = x at * <;> generalize (n : ℤ) = N at * <;> subst f <;> subst e <;> simp at k ⊢ <;> linear_combination 6 * b + 6 * k + 2 * h + 12 * u

theorem OMA.solution : type_of% @OMA.S_oeis_a208971.main := by
  constructor <;> intro n _ k <;> have := C n
  · rw [if_pos (by grind)] at this
    exact_mod_cast this
  · rw [if_neg (by grind)] at this
    exact_mod_cast this
