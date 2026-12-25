import OMAStatements.S_oeis_a269693
import Mathlib
-- Credit: @yongukpark

open PowerSeries Finset
open OMA.S_oeis_a269693

abbrev R {n} (x y : Fin (n + 1)) := ¬(y = x + 1 ∨ x = y + 1)

theorem V (k : ℕ) : (∑ x : Fin (k + 2), ∑ y, if R x y then 1 else 0 : ℚ) = k * (k + 2) + (k + 2) * (if k = 0 then 1 else 0) ∧ (∑ x : Fin (k + 2), ∑ y, (if R x y then 1 else 0) * ∑ z, if R y z then 1 else 0 : ℚ) = k ^ 2 * (k + 2) + (k + 2) * (if k = 0 then 1 else 0) := by
  have h (x : Fin (k + 2)) : (∑ y, if R x y then 1 else 0 : ℚ) = k + if k = 0 then 1 else 0 := by
    have c (y : Fin (k + 2)) : x = y + 1 ↔ y = x - 1 := by simp [eq_sub_iff_add_eq, eq_comm]
    have d : x + 1 = x - 1 ↔ k = 0 := by
      rw [eq_sub_iff_add_eq, add_assoc, add_eq_left]
      rcases k with _ | k <;> simp [Fin.ext_iff, Fin.val_add, Nat.mod_eq_of_lt]
    rw [sum_congr rfl fun y _ => (show _ = 1 - (if y = x + 1 then 1 else 0 : ℚ) - (if y = x - 1 then 1 else 0) + if y = x + 1 then if k = 0 then 1 else 0 else 0 by grind)]
    simp [sum_add_distrib, sum_sub_distrib, -sum_boole]
    ring
  constructor <;> simp only [h, ← sum_mul] <;> rcases k with _ | k <;> simp <;> ring

theorem D (k) : (a (k + 1) : ℚ) = (k + 2) * (k ^ 6 + 12 * k ^ 5 + 60 * k ^ 4 + 140 * k ^ 3 + 152 * k ^ 2 + 72 * k + 12) + ((k + 2) * (10 * k ^ 3 + 36 * k ^ 2 + 46 * k + 21)) * (if k = 0 then 1 else 0) := by
  let F m (v : Fin (k + 2)) l : ℚ := ∑ x : Fin m → Fin (k + 2), if (l ++ reps (Fin.cons v x : Fin (m + 1) → _)).IsChain R then 1 else 0
  have P m v l : F (m + 1) v l = ∑ y, F m y l - F m v l + F m v (l ++ [v]) := by
    have J (x : Fin (m + 1) → _) : reps (Fin.cons v x : Fin (m + 2) → _) = if v = x 0 then v :: reps x else reps x := by
      simp [reps, List.finRange_succ, List.filterMap_map, List.filterMap_cons, Function.comp_def, ← Fin.succ_castSucc]
      split_ifs <;> simp_all
    change ∑ _, _ = _
    rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type, ← add_sum_erase _ _ (mem_univ v), ← add_sum_erase _ (F m · l) (mem_univ v), add_comm, add_sub_cancel_left]
    congr 1
    · apply sum_congr rfl
      intro y h
      simp [F, Fin.consEquiv, J, (ne_of_mem_erase h).symm]
    simp [F, Fin.consEquiv, J]
  have T m l : ∑ v, F (m + 1) v l = (k + 1) * ∑ v, F m v l + ∑ v, F m v (l ++ [v]) := by
    simp [P, sum_add_distrib]
    ring
  have L m r v : F m v [r, v] = (if R r v then 1 else 0) * F m v [v] := by
    simp [F, ite_and, mul_sum, -sum_boole]
    split_ifs <;> simp
  have Z v : F 0 v [] = 1 ∧ ∀ r, F 0 v [r] = 1 := by simp [F, reps]
  have V := V k
  simp [-sum_boole, -mul_ite, -ite_mul] at V
  have : a (k + 1) = ∑ v, F 6 v [] := by
    rw [a, card_filter]
    push_cast
    rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]
    rfl
  clear_value F
  simp [this, show ∀ x : Fin (k + 2), R x x by simp [R], ↓T, fun m r v => P m v [r], L, Z, V, mul_assoc, mul_comm _ (k : ℚ), mul_left_comm _ (k : ℚ), add_mul, mul_add, mul_sub, mul_two, sum_add_distrib, ← mul_sum, ← sum_mul, -sum_boole, -mul_ite, -ite_mul]
  ring

theorem G : type_of% main.1 := by
  have D := D
  generalize a = f at *
  rw [sub_eq_neg_add, add_pow]
  simp [sum_range_succ, Nat.choose, neg_pow X, pow_succ (-1 : ℚ⟦X⟧), mul_add, mul_sub, ← mul_assoc, ← map_ofNat C]
  ext n
  obtain h | ⟨n, rfl⟩ := (lt_or_ge n 10).imp_right Nat.exists_eq_add_of_le'
  on_goal 1 => interval_cases n
  all_goals
    simp [coeff_X, coeff_mul_X_pow', D]
    try ring

theorem OMA.solution : type_of% @OMA.S_oeis_a269693.main := by
  refine ⟨G, fun n h => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
  qify
  simp [D]
  ring
