import OMAStatements.S_oeis_a254700
import Mathlib

open OMA.S_oeis_a254700 Finset PowerSeries

instance : Fintype (BitVec 6) := .ofEquiv _ BitVec.equivFin.symm.toEquiv

def g (b : BitVec 6) := ∀ i : Fin 2, #{t : Fin 5 | b[i.val + t]} ≠ 2

instance : DecidablePred g := fun _ => by unfold g; infer_instance

def F : ℕ → BitVec 6 → ℤ
  | 0, _ => 1
  | k + 1, b => ∑ c with g c ∧ b ||| c = c, F k c

theorem Q : ∀ k b, g b → ∑ i ∈ range 7, (-1) ^ i * (Nat.choose 6 i) * F (k + i) b = 0
  | 0 => by decide +kernel
  | k + 1 => fun b h => by
    simp_rw [add_right_comm k 1, F, mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun c h => Q k c (by grind)

def S (n) (b : BitVec 6) : Finset (Fin 6 → Fin (n + 1)) := {x | (∀ i : Fin 6, b[i] → x i = 0) ∧ ∀ v < n, ∀ i : Fin 2, #{t : Fin 5 | (x ⟨i + t, by lia⟩).val ≤ v} ≠ 2}

theorem P : ∀ n b, F n b = #(S n b)
  | 0, b => by
    have : S 0 b = univ := by ext; simp [S]; grind
    simp [F, this]
  | n + 1, b => by
    rw [F, sum_congr rfl fun c h => P n c, ← Nat.cast_sum, ← card_sigma]
    symm
    congr 1
    apply card_nbij' (fun x => ⟨BitVec.ofFnLE fun i => decide (x i = 0), fun i => (⟨x i - 1, by lia⟩ : Fin (n + 1))⟩) (fun p (i : Fin 6) => if p.1[i] then 0 else (p.2 i).succ)
    · intro x h
      simp [S, -Fin.forall_fin_two] at h ⊢
      refine ⟨⟨fun i => ?_, by ext; simp; grind⟩, by simp +contextual, fun v k => by simpa [-Fin.forall_fin_two] using h.2 (v + 1) k⟩
      convert h.2 0 (by lia) i using 4
      grind
    · intro ⟨c, y⟩ h
      simp [S, -Fin.forall_fin_two] at h ⊢
      refine ⟨by grind, ?_⟩
      rintro (_ | v) k i
      · convert h.1.1 i using 4
        grind
      · convert h.2.2 v k i using 4
        grind
    · intro x h
      ext i
      simp
      grind
    · intro ⟨c, y⟩ h
      simp [S, -Fin.forall_fin_two] at h ⊢
      constructor <;> ext i
      · simp
      · grind

theorem R {n w} (y : Fin w → ℕ) (h : ∀ t, y t ≤ n) (k : 2 < w) (l : ∀ v < n, #{t | y t ≤ v} ≠ 2) : ∃ S ∈ (univ : Finset (Fin w)).powersetCard 2, ∃ v, (∀ t ∈ S, y t ≤ v) ∧ (∃ t ∈ S, y t = v) ∧ (∀ t ∉ S, v ≤ y t) ∧ ∃ t ∉ S, y t = v := by
  obtain ⟨v, f, m, o⟩ : ∃ v ≤ n, 2 < #{t | y t ≤ v} ∧ #{t | y t < v} < 2 := by
    by_contra! z
    have q (v) : v ≤ n → #{t | y t < v} < 2 := by
      induction v with
      | zero => simp
      | succ => grind
    have := z n le_rfl (by simp [h, k])
    have := q n le_rfl
    lia
  obtain ⟨S, p, q, r⟩ := exists_subsuperset_card_eq (s := {t | y t < v}) (t := {t | y t ≤ v}) (by intro; grind) o.le m.le
  obtain ⟨c, _, _⟩ := exists_mem_notMem_of_card_lt_card (o.trans_eq r.symm)
  obtain ⟨d, _, _⟩ := exists_mem_notMem_of_card_lt_card (r.trans_lt m)
  exact ⟨S, by simp [r], v, by grind⟩

theorem B {v} (y : Fin 5 → ℕ) (l : split5 (y 0) (y 1) (y 2) (y 3) (y 4)) : #{t | y t ≤ v} ≠ 2 := by
  rw [card_filter, Fin.sum_univ_five]
  unfold split5 at l
  split_ifs <;> omega

theorem L (y : Fin 5 → ℕ) (S) (m : S ∈ (univ : Finset (Fin 5)).powersetCard 2) (v) (o : ∀ t ∈ S, y t ≤ v) (p : ∃ t ∈ S, y t = v) (q : ∀ t ∉ S, v ≤ y t) (r : ∃ t ∉ S, y t = v) : split5 (y 0) (y 1) (y 2) (y 3) (y 4) := by
  unfold split5
  fin_cases m <;> simp [Fin.forall_fin_succ, Fin.exists_fin_succ] at o p q r <;> repeat first | exact .inl (by omega) | refine .inr ?_ | omega

theorem I {n} (y : Fin 5 → ℕ) (h : ∀ t, y t ≤ n) : split5 (y 0) (y 1) (y 2) (y 3) (y 4) ↔ ∀ v < n, #{t | y t ≤ v} ≠ 2 := by
  refine ⟨fun l v _ => B y l, fun l => ?_⟩
  obtain ⟨S, m, v, o, p, q, r⟩ := R y h (by simp) l
  exact L y S m v o p q r

theorem A (n) : a n = F n 0 := by
  rw [P, a, S]
  congr 2
  ext x
  have r (i : Fin 2) := I (n := n) (fun t : Fin 5 => (x ⟨i + t, by lia⟩).val) (by grind)
  simp only [mem_filter, mem_univ, true_and]
  exact (and_congr (r 0) (r 1)).trans ⟨fun h => ⟨by simp, fun v l i => by fin_cases i; exacts [h.1 v l, h.2 v l]⟩, fun h => ⟨fun v l => h.2 v l 0, fun v l => h.2 v l 1⟩⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a254700.main := by
  have h (k) := Q k 0 (by decide)
  have v : F 1 0 = 34 ∧ F 2 0 = 267 ∧ F 3 0 = 1116 ∧ F 4 0 = 3341 ∧ F 5 0 = 8142 ∧ F 6 0 = 17255 := by decide +kernel
  simp only [← A] at h v
  generalize a = f at *
  simp [sum_range_succ, Nat.choose] at h
  refine ⟨fun n k => ?_, ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt k
    grind
  · ring_nf
    ext (_ | _ | _ | _ | _ | _ | _ | n) <;> simp [coeff_X, coeff_X_pow, coeff_mul_X_pow', -eq_intCast, ← map_ofNat C, v] <;> grind
