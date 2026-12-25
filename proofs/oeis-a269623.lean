import OMAStatements.S_oeis_a269623
import Mathlib

open PowerSeries Finset
open OMA.S_oeis_a269623

abbrev R (x y : ℕ) := y = x + 2 ∨ y = x ∨ x = y + 1

theorem V (k : ℕ) (I) (e : I = range (k + 2)) : (∑ x ∈ I, ∑ y ∈ I, if R x y then 1 else 0 : ℚ) = 3 * k + 3 ∧ (∑ x ∈ I, ∑ y ∈ I, (if R x y then 1 else 0) * ∑ z ∈ I, if R y z then 1 else 0 : ℚ) = 9 * k + 2 + ((if k = 0 then 2 else 0) + (if k = 1 then 1 else 0)) := by
  have h x : (∑ y ∈ I, if R x y then 1 else 0 : ℚ) = (if x + 1 ≤ k then 1 else 0) + (if x ≤ k + 1 then 1 else 0) + if 0 < x ∧ x ≤ k + 2 then 1 else 0 := by
    rw [sum_congr rfl fun y _ => (show _ = (if y = x + 2 then 1 else 0 : ℚ) + (if y = x then 1 else 0) + if y = x - 1 then if 0 < x then 1 else 0 else 0 by grind)]
    simp [e, sum_add_distrib, sum_sub_distrib, -sum_boole]
    grind
  have g x : (∑ y ∈ I, if R y x then 1 else 0 : ℚ) = (if 2 ≤ x ∧ x ≤ k + 3 then 1 else 0) + (if x ≤ k + 1 then 1 else 0) + if x ≤ k then 1 else 0 := by
    rw [sum_congr rfl fun y _ => (show _ = (if y = x - 2 then if 2 ≤ x then 1 else 0 else 0 : ℚ) + (if y = x then 1 else 0) + if y = x + 1 then 1 else 0 by grind)]
    simp [e, sum_add_distrib, sum_sub_distrib, -sum_boole]
    grind
  constructor
  on_goal 2 =>
    rw [sum_comm]
    simp only [← sum_mul, g]
  all_goals
    simp only [h]
    subst e
    obtain _ | _ | k := k
    iterate 2 norm_num [sum_range_succ, -sum_boole]
    rw [sum_range_succ, sum_range_succ, sum_range_succ', sum_range_succ']
  · rw [sum_eq_card_nsmul (b := 3)] <;> simp <;> grind
  rw [sum_eq_card_nsmul (b := 3 ^ 2)] <;> simp <;> grind

theorem D (k) : (a (k + 1) : ℚ) = k ^ 7 + 14 * k ^ 6 + 74 * k ^ 5 + 230 * k ^ 4 + 443 * k ^ 3 + 536 * k ^ 2 + 351 * k + 82 + (4 * k + 5) * ((if k = 0 then 2 else 0) + (if k = 1 then 1 else 0)) := by
  let F m (v : Fin (k + 2)) l : ℚ := ∑ x : Fin m → Fin (k + 2), if (l ++ reps (Fin.cons v x : Fin (m + 1) → _)).IsChain fun p c : Fin (k + 2) => R p c then 1 else 0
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
  have V := V k _ rfl
  simp only [sum_range] at V
  have : a (k + 1) = ∑ v, F 6 v [] := by
    rw [a, card_filter]
    push_cast
    rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]
    simp [F, good, Fin.ext_iff, Fin.consEquiv]
  clear_value F
  simp [this, show ∀ x, R x x by simp [R], ↓T, fun m r v => P m v [r], L, Z, V, mul_assoc, mul_comm _ (k : ℚ), mul_left_comm _ (k : ℚ), add_mul, mul_add, mul_sub, mul_two, sum_add_distrib, ← mul_sum, ← sum_mul, -sum_boole, -mul_ite, -ite_mul]
  ring

theorem G : type_of% main.1 := by
  have D := D
  generalize a = f at *
  rw [sub_eq_neg_add, add_pow]
  simp [sum_range_succ, Nat.choose, neg_pow X, pow_succ (-1 : ℚ⟦X⟧), mul_add, mul_sub, ← mul_assoc, ← map_ofNat C]
  ext n
  obtain h | ⟨n, rfl⟩ := (lt_or_ge n 11).imp_right Nat.exists_eq_add_of_le'
  on_goal 1 => interval_cases n
  all_goals
    simp [coeff_X, coeff_mul_X_pow', D]
    try ring

theorem OMA.solution : type_of% @OMA.S_oeis_a269623.main := by
  refine ⟨G, fun n h => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
  qify
  simp [D]
  ring
