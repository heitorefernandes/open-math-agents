import OMAStatements.S_oeis_a250364
import Mathlib

open OMA.S_oeis_a250364 Fin Finset PowerSeries Matrix

variable {n : ℕ}

def D (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, s, _ => if 4 ≤ s then 1 else 0
  | r + 1, s, v => if 1 ≤ v ∧ v ≤ n + 1 then n * D n r s (v - 1) + D n r (s + 1) (v - 1) else (n + 1) * D n r s (v - 1)

theorem N {m} (f : (Fin (m + 1) → Fin (n + 1)) → ℕ) : ∑ x, f x = ∑ v, ∑ y, f (vecCons v y) := by
  rw [← (consEquiv fun _ => Fin (n + 1)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem P : ∀ r s v : ℕ, (∑ y : Fin r → Fin (n + 1), if 4 ≤ s + #{j | j + 1 + (y j : ℕ) = v} then 1 else 0) = D n r s v
  | 0, s, v => by simp [D]
  | r + 1, s, 0 => by
    simp [D, ← P r s 0, N, pow_succ']
  | r + 1, s, v + 1 => by
    have (w : Fin (n + 1)) : (∑ y : Fin r → Fin (n + 1), if 4 ≤ s + #{j : Fin (r + 1) | j + 1 + (vecCons w y j).val = v + 1} then 1 else 0) = if w = v then D n r (s + 1) v else D n r s v := by
      rw [← P, ← P]
      simp [card_filter_univ_succ, add_right_comm _ 1]
      split_ifs <;> simp [← add_assoc]
    simp only [N, this, D]
    rw [← sum_range fun w => if w = v then D n r (s + 1) v else D n r s v]
    simp [sum_ite, filter_eq', filter_ne']
    split_ifs <;> simp_all
    ring

theorem U (g : Fin 6 → ℕ) (m) (h : ∀ i, g i < m) : (if ∀ i, #{j | g j = g i} ≤ 3 then 1 else 0) + (∑ v ∈ range m, if 4 ≤ #{j | g j = v} then 1 else 0) = 1 := by
  split_ifs with k
  · simp
    intro v _
    by_contra q
    obtain ⟨j, e⟩ := card_pos.1 (by lia : 0 < #{j | g j = v})
    grind [k j, card_filter]
  · push_neg at k
    obtain ⟨i, k⟩ := k
    rw [sum_eq_single (g i)] <;> try grind
    intro v _ _
    by_contra q
    obtain ⟨j, _⟩ := inter_nonempty_of_card_lt_card_add_card (subset_univ {j | g j = v}) (subset_univ {j | g j = g i}) (by simp; grind)
    grind

theorem Q (n) : a n + ∑ v ∈ range (n + 7), D n 6 0 v = (n + 1) ^ 6 := by
  simp_rw [← P]
  rw [sum_comm, a, card_filter, ← sum_add_distrib]
  convert sum_congr rfl fun (y : Fin 6 → Fin (n + 1)) _ => U (fun j => j + 1 + (y j : ℕ)) (n + 7) (by lia) <;> try simp
  rfl

theorem B (h : 4 ≤ n) : (a n : ℚ) = n ^ 6 + 6 * n ^ 5 + 15 * n ^ 4 + 5 * n ^ 3 + 57 * n ^ 2 + 13 * n + 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
  have k (x) (h : x ∈ range n) : D (n + 4) 6 0 (x + 6) = 15 * (n + 4) ^ 2 + 6 * (n + 4) + 1 := by
    have := mem_range.1 h
    have t (i) : x ≤ n + i := by lia
    simp [D, this, this.le, t]
    ring
  have q := Q (n + 4)
  iterate 5 rw [sum_range_succ] at q
  iterate 6 rw [sum_range_succ'] at q
  rw [sum_congr rfl k] at q
  simp [D] at q
  qify at q
  grind

theorem OMA.solution : type_of% @OMA.S_oeis_a250364.main := by
  have h := @B
  have k : a 1 = 64 ∧ a 2 = 729 ∧ a 3 = 4048 := by refine ⟨?_, ?_, ?_⟩ <;> exact Nat.add_right_cancel ((Q _).trans (by decide +kernel))
  generalize a = f at *
  constructor
  · ring_nf
    ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;> simp [coeff_X, coeff_X_pow, coeff_mul_X_pow', -eq_ratCast, ← map_ofNat C, h, k] <;> ring
  · intros
    qify
    simp (disch := lia) [h, Nat.cast_sub]
    ring
