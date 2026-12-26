import OMAStatements.S_oeis_a187612
import Mathlib

open OMA.S_oeis_a187612 Fin Finset Matrix

def L (f : ℤ × ℤ → ℕ) (r : ℕ) : List (ℤ × ℤ) → ℤ × ℤ → ℤ × ℤ → ℤ × ℤ → ℕ :=
  r.rec (fun _ _ x y => f (y - x)) fun _ L V h x y => (moves.map fun m => (fun u => if u ∈ V then 0 else L (u :: V) u (x ⊓ u) (y ⊔ u)) (h + m)).sum

def f (n : ℕ) (p : ℤ × ℤ) := (n - p.1.toNat) * (n - p.2.toNat)

noncomputable def B (n : ℕ) := Ico (0 : ℤ) n ×ˢ Ico (0 : ℤ) n

abbrev t {n : ℕ} := OMA.S_oeis_a187612.toZ (n := n)

noncomputable def C (n : ℕ) : ℕ → List (ℤ × ℤ) → ℤ × ℤ → ℕ
  | 0, _, _ => 1
  | r + 1, V, c => (moves.map fun m => if c + m ∉ V ∧ c + m ∈ B n then C n r ((c + m) :: V) (c + m) else 0).sum

theorem J {n} : Function.Injective (t (n := n)) := fun x y h => by simpa [OMA.S_oeis_a187612.toZ, Prod.ext_iff, Fin.ext_iff] using h

theorem I {n} (g : ℤ × ℤ → ℕ) : ∑ q : Fin n × Fin n, g (t q) = ∑ q ∈ B n, g q := by
  classical
  rw [← sum_image J.injOn]
  congr
  ext ⟨x, y⟩
  simp [B, OMA.S_oeis_a187612.toZ, Fin.exists_iff]
  exact ⟨by lia, fun h => ⟨⟨x.toNat, by lia⟩, y.toNat, by lia⟩⟩

theorem N {α} [Fintype α] {m} (f : (Fin (m + 1) → α) → ℕ) : ∑ x, f x = ∑ v, ∑ y, f (vecCons v y) := by
  rw [← (consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  rfl

theorem K {n r V b} {c : Fin n × Fin n} (h : t c ∈ V) (w : Fin r → Fin n × Fin n) : IsTour n (r + 2) (vecCons c (vecCons b w)) ∧ (∀ j, t (vecCons b w j) ∉ V) ↔ (t b ∉ V ∧ t b - t c ∈ moves) ∧ IsTour n (r + 1) (vecCons b w) ∧ ∀ j, t (w j) ∉ t b :: V := by
  simp only [IsTour, vecCons, Fin.cons_injective_iff]
  simp [forall_fin_succ (n := r + 1), forall_fin_succ (n := r), J.eq_iff]
  have (x) (g : t x ∉ V) : x ≠ c := fun e => g (e ▸ h)
  exact ⟨fun ⟨⟨⟨_, p, i⟩, m, s⟩, a, q⟩ => ⟨⟨a, m⟩, ⟨⟨p, i⟩, s⟩, fun x => ⟨p x, q x⟩⟩, fun ⟨⟨a, m⟩, ⟨⟨p, i⟩, s⟩, q⟩ => ⟨⟨⟨⟨(this b a).symm, fun x => this _ (q x).2⟩, p, i⟩, m, s⟩, a, fun x => (q x).2⟩⟩

theorem D (n c) (g : ℤ × ℤ → ℕ) : ∑ b ∈ B n, (if b - c ∈ moves then g b else 0) = ∑ m ∈ moves.toFinset, if c + m ∈ B n then g (c + m) else 0 := by
  rw [← sum_filter, ← sum_filter]
  apply sum_nbij' (· - c) (c + ·) <;> simp +contextual

theorem P (n) : ∀ r V (c : Fin n × Fin n), t c ∈ V → ∑ w : Fin r → Fin n × Fin n, (if IsTour n (r + 1) (vecCons c w) ∧ ∀ j, t (w j) ∉ V then 1 else 0) = C n r V (t c)
  | 0, V, c, h => by
    have (w : Fin 0 → Fin n × Fin n) : IsTour n (0 + 1) (vecCons c w) := ⟨fun i j _ => by lia, by lia⟩
    simp [this, C]
  | r + 1, V, c, h => by
    rw [N, C, ← List.sum_toFinset _ (by decide)]
    simp only [K h]
    trans ∑ b : Fin n × Fin n, if t b ∉ V ∧ t b - t c ∈ moves then C n r (t b :: V) (t b) else 0
    · refine sum_congr rfl fun b _ => ?_
      rw [← P n r _ b (by simp)]
      split_ifs with g <;> simp [g]
    · have := D n (t c) fun b => if b ∉ V then C n r (b :: V) b else 0
      rw [← I] at this
      simpa only [← ite_and, and_comm] using this

theorem S (n) : ∀ r V (h x y : ℤ × ℤ), x ≤ 0 ∧ 0 ≤ y → ∑ q ∈ B n, (if q + x ∈ B n ∧ q + y ∈ B n then C n r (V.map (q + ·)) (q + h) else 0) = L (f n) r V h x y
  | 0, V, h, x, y, k => by
    simp [Prod.le_def] at k
    simp only [C, L, f]
    rw [← card_filter, show {q ∈ B n | q + x ∈ B n ∧ q + y ∈ B n} = Ico (-x.1) (n - y.1) ×ˢ Ico (-x.2) (n - y.2) by ext; simp [B]; omega, card_product, Int.card_Ico, Int.card_Ico]
    congr 2 <;> simp <;> lia
  | r + 1, V, h, x, y, k => by
    change _ = (moves.map fun m => if h + m ∈ V then 0 else L (f n) r ((h + m) :: V) (h + m) (x ⊓ (h + m)) (y ⊔ (h + m))).sum
    simp only [C, ← List.sum_toFinset _ (show moves.Nodup by decide), ← S n r _ _ _ _ ⟨inf_le_of_left_le k.1, le_sup_of_le_left k.2⟩]
    trans ∑ q ∈ B n, ∑ m ∈ moves.toFinset, if h + m ∉ V ∧ q + x ⊓ (h + m) ∈ B n ∧ q + y ⊔ (h + m) ∈ B n then C n r (((h + m) :: V).map (q + ·)) (q + (h + m)) else 0
    · refine sum_congr rfl fun q l => ?_
      have z (m) : q + x ⊓ (h + m) ∈ B n ∧ q + y ⊔ (h + m) ∈ B n ↔ (q + x ∈ B n ∧ q + y ∈ B n) ∧ q + (h + m) ∈ B n := by
        simp [B, Prod.le_def] at k l ⊢
        omega
      simp only [z]
      split_ifs with g <;> simp [g, add_assoc]
    · rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_
      split_ifs with g <;> simp [g]

theorem A (n) : a n = L (f n) 7 [0] 0 0 0 := by
  rw [← S n 7 _ _ _ _ (by simp), a, card_filter, N]
  trans ∑ q : Fin n × Fin n, C n 7 [t q] (t q)
  · refine sum_congr rfl fun q _ => ?_
    rw [← P n 7 _ q (by simp)]
    refine sum_congr rfl fun w _ => if_congr (iff_self_and.2 fun h j => ?_) rfl rfl
    have := h.1.ne (Fin.succ_ne_zero j)
    simpa [J.eq_iff] using this
  · rw [I fun q => C n 7 [q] q]
    exact sum_congr rfl fun q h => by simp [h]

theorem E : ∀ r V (h x y : ℤ × ℤ), x ≤ h ∧ h ≤ y → ∃ l : List (ℤ × ℤ), (∀ f, L f r V h x y = (l.map f).sum) ∧ ∀ p ∈ l, p ≤ y - x + (2 * r : ℕ)
  | 0, V, h, x, y, k => ⟨[y - x], by simp [L], by simp⟩
  | r + 1, V, h, x, y, k => by
    have (m) (g : m ∈ moves) : ∃ l : List (ℤ × ℤ), (∀ f, (if h + m ∈ V then 0 else L f r ((h + m) :: V) (h + m) (x ⊓ (h + m)) (y ⊔ (h + m))) = (l.map f).sum) ∧ ∀ p ∈ l, p ≤ y - x + (2 * (r + 1) : ℕ) := by
      have g : |m.1| ≤ 2 ∧ |m.2| ≤ 2 := by revert m; decide
      split_ifs
      · exact ⟨[], by simp⟩
      · obtain ⟨l, a, b⟩ := E r ((h + m) :: V) (h + m) (x ⊓ (h + m)) (y ⊔ (h + m)) (by simp)
        refine ⟨l, a, fun p q => ?_⟩
        have := b p q
        simp [abs_le, Prod.le_def] at *
        lia
    choose! l a b using this
    refine ⟨moves.flatMap l, fun f => ?_, by grind⟩
    simp only [List.flatMap, List.map_flatten, List.sum_flatten, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun m g => a m g f)

def V := [0, 0, 0, 0, 0, 0, 474, 3780, 12946, 32869, 68308, 117760, 187311, 275272, 379035, 500919, 639115]

def W (a b : ℕ) := ∑ i ∈ range 17, (i - a) * (i - b) * 2 ^ (80 * i)

def F (g : ℕ → ℕ) (n : ℕ) : ℕ := n.casesOn (g 0) fun k => g (k + 1)

theorem F' (g n) : F g n = g n := by cases n <;> rfl

theorem T (l : List (ℤ × ℤ)) : (l.map fun p => F (fun a => F (W a) p.2.toNat) p.1.toNat).sum = ∑ i ∈ range 17, (l.map (f i)).sum * 2 ^ (80 * i) := by
  induction l with
  | nil => simp
  | cons p l h =>
    rw [List.map_cons, List.sum_cons, h, F', F', W, ← sum_add_distrib]
    simp only [List.map_cons, List.sum_cons, add_mul, f]

theorem v : L (fun p => F (fun a => F (W a) p.2.toNat) p.1.toNat) 7 [0] 0 0 0 = ∑ i ∈ range 17, V.getD i 0 * 2 ^ (80 * i) := by decide +kernel

theorem e (f : ℕ → ℕ) (b : ∀ n < 17, f n < 2 ^ 80) (w : ∑ i ∈ range 17, f i * 2 ^ (80 * i) = ∑ i ∈ range 17, V.getD i 0 * 2 ^ (80 * i)) : ∀ n < 17, f n = V.getD n 0 := by
  simp only [Nat.forall_lt_succ_right] at b ⊢
  norm_num [sum_range_succ, V] at w ⊢
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a187612.main := by
  obtain ⟨l, h, k⟩ := E 7 [0] 0 0 0 (by simp)
  have u (n) : a n = (l.map (f n)).sum := (A n).trans (h _)
  have w := v
  rw [h, T] at w
  simp only [← u] at w
  have e := e a (fun n g => (card_le_univ _).trans_lt (by simp; interval_cases n <;> norm_num)) w
  have c : ∃ x y z : ℤ, ∀ n ≥ 14, (a n : ℤ) = x * n ^ 2 + y * n + z := by
    simp only [u]
    clear w u h e
    induction l with
    | nil => exact ⟨0, 0, 0, by simp⟩
    | cons p l h =>
      obtain ⟨x, y, z, h⟩ := h fun q g => k q (by simp [g])
      have := k p (by simp)
      simp [Prod.le_def] at this
      refine ⟨x + 1, y - p.1.toNat - p.2.toNat, z + p.1.toNat * p.2.toNat, fun n g => ?_⟩
      rw [List.map_cons, List.sum_cons, Nat.cast_add, h n g, f, Nat.cast_mul, Nat.cast_sub (show p.1.toNat ≤ n by lia), Nat.cast_sub (show p.2.toNat ≤ n by lia)]
      ring
  clear w u h k
  generalize a = f at *
  simp [Nat.forall_lt_succ_right, V] at e
  obtain ⟨x, y, z, c⟩ := c
  obtain ⟨rfl, rfl, rfl⟩ : x = 8156 ∧ y = -114640 ∧ z = 385419 := by
    have := c 14
    have := c 15
    have := c 16
    simp [e] at *
    omega
  refine ⟨by grind, ?_, fun n g => ?_⟩
  · ring_nf
    ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;> simp [PowerSeries.coeff_X, PowerSeries.coeff_X_pow, PowerSeries.coeff_mul_X_pow', -eq_intCast, ← map_ofNat PowerSeries.C, e, c]
    ring
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' g
    simp [c]
    ring
