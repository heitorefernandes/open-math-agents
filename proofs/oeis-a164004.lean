import OMAStatements.S_oeis_a164004
import Mathlib

-- Shortening of ivillar's original proof (#29639); first-solve credit retained.

open OMA.S_oeis_a164004 PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a164004.main := by
  have f {n j} (h : d j = n) (c : Nat.count (d · = n) j = 3) (p : n ≠ 0) : a n = j := by
    rw [a, if_neg p, ← c]
    exact Nat.nth_count h
  have o : a 1 = 5 := f (by decide) (by decide) (by decide)
  have b n (h : 1 < n) : a n = n * (3 + n) := by
    have k j (u : j ≤ n * (3 + n)) : d j = n ↔ ∃ t, n ≤ t ∧ n * t = j := by
      constructor
      · intro h
        obtain ⟨e, q, r⟩ := (Finset.le_sup_iff (by simp; omega)).1 h.ge
        obtain rfl := r.antisymm (h ▸ le_sup (f := id) q)
        simp at q
        obtain ⟨⟨⟨t, rfl⟩, _⟩, _⟩ := q
        exact ⟨t, by nlinarith, rfl⟩
      · rintro ⟨t, l, rfl⟩
        apply le_antisymm
        · simp only [d, Finset.sup_le_iff, mem_filter, Nat.mem_divisors, id]
          rintro e ⟨⟨⟨c, _⟩, _⟩, s⟩
          by_contra g
          obtain rfl : e = n + 1 := by nlinarith
          obtain rfl : t = 3 + n := by nlinarith
          have : c < n + 2 := by nlinarith
          nlinarith
        · apply le_sup (f := id)
          simp
          and_intros <;> nlinarith
    apply f ((k _ le_rfl).2 ⟨3 + n, by simp⟩) _ (by omega)
    rw [Nat.count_eq_card_filter_range]
    refine (card_nbij (s := Ico n (3 + n)) (n * ·) ?_ ?_ ?_).symm.trans (by simp)
    · intro t
      simp
      intros
      have : n * t < n * (3 + n) := by gcongr
      grind
    · exact (mul_right_injective₀ (by omega)).injOn
    · intro j
      simp
      intro g h
      obtain ⟨t, _, rfl⟩ := (k _ g.le).1 h
      exact ⟨t, by constructor <;> nlinarith, rfl⟩
  refine ⟨b, fun n h => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    simp [b]
    grind
  · rw [G, PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
    ext (_ | _ | _ | _ | _ | n) <;> simp [pow_succ, mul_add, mul_sub, ← mul_assoc, coeff_X, o, b, show a 0 = 0 from rfl, -eq_ratCast, ← map_ofNat C] <;> grind
