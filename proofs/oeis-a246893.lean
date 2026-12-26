import OMAStatements.S_oeis_a246893
import Mathlib
-- Credit: @ptc-prover-bot

open OMA.S_oeis_a246893 Fin Finset PowerSeries Matrix

variable {n : ℕ}

def p (n : ℕ) : ℚ := #{v : Fin (n + 1) | v.rev = v}

def f (n : ℕ) : ℕ → ℕ → ℕ → ℚ
  | 0, _, _ => 1
  | r + 1, k, e => k * f n r k e + (n + 1 - p n - 2 * k) * f n r (k + 1) e + (p n - e) * f n r k (e + 1)

theorem N {m} (f : (Fin (m + 1) → Fin (n + 1)) → ℚ) : ∑ x, f x = ∑ v, ∑ y, f (vecCons v y) := by
  rw [← (consEquiv fun _ => Fin (n + 1)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem P : ∀ r (S : Finset (Fin (n + 1))), (∀ v ∈ S, v.rev ∈ S → v.rev = v) → (∑ y : Fin r → Fin (n + 1), if (∀ i, (y i).rev ∉ S) ∧ ∀ i j, i < j → y i ≠ (y j).rev then 1 else 0) = f n r #{v ∈ S | v.rev ≠ v} #{v ∈ S | v.rev = v}
  | 0, S, _ => by simp [f]
  | r + 1, S, h => by
    have q := Equiv.sum_comp revPerm fun v => if v ∈ S ∧ v.rev ≠ v then (1 : ℚ) else 0
    simp [← filter_filter] at q
    rw [N, f]
    generalize u : f n r = F, i : #{v ∈ S | v.rev ≠ v} = k, j : #{v ∈ S | v.rev = v} = e
    trans ∑ w : Fin (n + 1), ((if w ∈ S ∧ w.rev ≠ w then F k e - F (k + 1) e else 0) - (if w.rev ∈ S ∧ w ≠ w.rev then F (k + 1) e else 0) + (if w.rev = w then F k (e + 1) - F (k + 1) e else 0) - (if w ∈ S ∧ w.rev = w then F k (e + 1) else 0) + F (k + 1) e)
    · congr with w
      by_cases g : w.rev ∈ S
      · simp [forall_fin_succ, g]
        grind [rev_rev]
      trans F #{v ∈ insert w S | v.rev ≠ v} #{v ∈ insert w S | v.rev = v}
      · rw [← u, ← P r _ (by grind [rev_rev])]
        congr! 2 with y
        simp [forall_fin_succ, g]
        grind [rev_rev]
      by_cases i : w ∈ S <;> by_cases j : w.rev = w <;> simp_all [filter_insert]
    simp [p, sum_add_distrib, ← sum_filter, ← filter_filter]
    grind

theorem D (n) : (a n : ℚ) = 10 * n ^ 4 - 5 * n ^ 3 + 25 * n ^ 2 + 15 * n / 2 - 7 + (-1) ^ n * (5 * n ^ 2 - 25 * n / 2 + 8) := by
  have := P (n := n) 5 ∅ (by simp)
  have k (x : Fin 5 → Fin (n + 1)) : good x ↔ ¬∀ i j, i < j → x i ≠ (x j).rev := by
    simp [good, OMA.S_oeis_a246893.get, Fin.exists_iff, Fin.ext_iff]
    grind
  simp at this
  simp only [a, k, filter_not, Int.cast_natCast, cast_card_sdiff (filter_subset _ _)]
  simp [this, f, p]
  obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
  · rw [card_eq_one.2 ⟨⟨m, by lia⟩, by ext; simp [Fin.ext_iff]; lia⟩]
    simp
    ring
  · rw [card_eq_zero.2 (by ext; simp [Fin.ext_iff]; lia)]
    simp [pow_succ]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a246893.main := by
  have h := D
  generalize a = f at *
  refine ⟨?_, fun n _ k => ?_, fun n _ k => ?_⟩
  · ring_nf
    ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;> simp [coeff_X, coeff_X_pow, coeff_mul_X_pow', -eq_ratCast, ← map_ofNat C, h, pow_succ] <;> ring
  all_goals simp [h, k]; ring
