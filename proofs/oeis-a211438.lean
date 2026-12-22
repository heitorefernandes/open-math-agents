import OMAStatements.S_oeis_a211438
import Mathlib

open OMA.S_oeis_a211438 PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a211438.main := by
  have c n : 8 * (a n : ℤ) = 5 + 3 * (-1) ^ n + 2 * (7 + 3 * (-1) ^ n) * n + 14 * n ^ 2 := by
    obtain ⟨m, h⟩ := n.even_or_odd'
    have : a n = #((Icc (-m : ℤ) m).sigma fun s => Icc (max (s - n) (-n)) (min n (s + n))) := by
      apply card_nbij' (fun (_, x, y) => ⟨x + y, x⟩) (fun ⟨s, x⟩ => (-2 * s, x, s - x)) <;> intro <;> simp <;> grind
    rw [this, card_sigma, Nat.cast_sum, sum_congr rfl fun s _ => show _ = 2 * (n : ℤ) + 1 - |s| by simp; grind, sum_Icc_of_even_eq_range fun _ => by simp]
    have := sum_range_id_mul_two (m + 1)
    zify at this
    obtain rfl | rfl := h <;> simp_all [pow_add] <;> grind
  constructor
  · intro n
    have := c n
    qify at this
    grind
  · ext (_ | _ | _ | _ | _ | n) <;> simp [pow_succ, mul_add, mul_sub, ← mul_assoc, coeff_X, -eq_intCast, ← map_ofNat C] <;> grind
