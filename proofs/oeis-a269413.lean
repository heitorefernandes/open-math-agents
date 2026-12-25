import OMAStatements.S_oeis_a269413
import Mathlib

open PowerSeries Finset
open OMA.S_oeis_a269413

theorem V (N : ℕ) : (∑ x ∈ range N, ∑ y ∈ range N, if x > y then 1 else 0 : ℚ) = N * (N - 1) / 2 ∧ (∑ x ∈ range N, ∑ y ∈ range N, (if x > y then 1 else 0) * ∑ z ∈ range N, if y > z then 1 else 0 : ℚ) = N * (N - 1) * (N - 2) / 6 := by
  have h (f : ℕ → ℚ) x (p : x ∈ range N) : ∑ y ∈ range N, (if x > y then 1 else 0) * f y = ∑ y ∈ range x, f y := by
    simp [← sum_filter]
    congr! 1
    grind
  have g x (p : x ∈ range N) : (∑ y ∈ range N, if x > y then 1 else 0 : ℚ) = x := by simpa using h 1 x p
  have s (m : ℕ) : ∑ x ∈ range m, (x : ℚ) = m * (m - 1) / 2 := by
    induction m <;> simp_all [sum_range_succ]
    ring
  have u (m : ℕ) : ∑ x ∈ range m, (x : ℚ) * (x - 1) / 2 = m * (m - 1) * (m - 2) / 6 := by
    induction m <;> simp_all [sum_range_succ]
    ring
  rw [sum_congr rfl g, s, ← u]
  refine ⟨rfl, sum_congr rfl fun x p => ?_⟩
  rw [h _ x p, sum_congr rfl fun y q => g y (by grind), s]

theorem D (n) : (a n : ℚ) = n * (n + 1) * (6 * n ^ 5 + 36 * n ^ 4 + 30 * n ^ 3 - 14 * n ^ 2 + 3 * n - 1)/6 := by
  let F m (v : Fin (n + 1)) (l : List ℕ) : ℚ := ∑ x : Fin m → Fin (n + 1), if (l ++ repsL (List.ofFn fun i => ((Fin.cons v x : Fin (m + 1) → Fin (n + 1)) i : ℕ))).IsChain (· > ·) then 1 else 0
  have P m v l : F (m + 1) v l = ∑ y, F m y l - F m v l + F m v (l ++ [(v : ℕ)]) := by
    have J (x : Fin (m + 1) → Fin (n + 1)) : repsL (List.ofFn fun i => ((Fin.cons v x : Fin (m + 2) → Fin (n + 1)) i : ℕ)) = if v = x 0 then (v : ℕ) :: repsL (List.ofFn fun i => (x i : ℕ)) else repsL (List.ofFn fun i => (x i : ℕ)) := by
      simp [List.ofFn_succ, repsL, Fin.ext_iff]
      split_ifs <;> simp_all
    change ∑ _, _ = _
    rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type, ← add_sum_erase _ _ (mem_univ v), ← add_sum_erase _ (F m · l) (mem_univ v), add_comm, add_sub_cancel_left]
    congr 1
    · apply sum_congr rfl
      intro y h
      simp only [F, Fin.consEquiv, Equiv.coe_fn_mk, J, Fin.cons_zero, (ne_of_mem_erase h).symm, if_false]
    simp only [F, Fin.consEquiv, Equiv.coe_fn_mk, J, Fin.cons_zero, if_true, List.append_assoc, List.singleton_append]
  have T m l : ∑ v, F (m + 1) v l = n * ∑ v, F m v l + ∑ v, F m v (l ++ [(v : ℕ)]) := by
    simp [P, sum_add_distrib]
    ring
  have L m r v : F m v [r, ↑v] = (if r > v then 1 else 0) * F m v [↑v] := by
    simp [F, ite_and, mul_sum, -sum_boole]
    split_ifs <;> simp
  have Z v : F 0 v [] = 1 ∧ ∀ r, F 0 v [r] = 1 := by simp [F, repsL]
  have V := V (n + 1)
  simp [sum_range, -sum_boole, -mul_ite, -ite_mul] at V
  have : a n = ∑ v, F 6 v [] := by
    rw [a, card_filter]
    push_cast
    rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]
    rfl
  clear_value F
  simp [this, ↓T, fun m r v => P m v [r], L, Z, V, mul_assoc, mul_comm _ (n : ℚ), mul_left_comm _ (n : ℚ), add_mul, mul_add, mul_sub, mul_two, sum_add_distrib, ← mul_sum, ← sum_mul, -sum_boole, -mul_ite, -ite_mul]
  ring

theorem G : type_of% main.2 := by
  have D := D
  generalize a = f at *
  rw [sub_eq_neg_add, add_pow]
  simp [sum_range_succ, Nat.choose, neg_pow X, pow_succ (-1 : ℤ⟦X⟧), mul_add, mul_sub, ← mul_assoc, ← map_ofNat C, -eq_intCast]
  ext n
  obtain h | ⟨n, rfl⟩ := (lt_or_ge n 9).imp_right Nat.exists_eq_add_of_le'
  on_goal 1 => interval_cases n
  all_goals
    simp [coeff_X, coeff_mul_X_pow', -eq_intCast]
    try qify; simp [D]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a269413.main := by
  refine ⟨fun n h => ?_, G⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
  qify
  simp [D]
  ring
