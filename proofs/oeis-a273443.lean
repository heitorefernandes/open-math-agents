import OMAStatements.S_oeis_a273443
import Mathlib

open OMA.S_oeis_a273443 PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a273443.main := by
  have s n : ∀ x y : ℤ, state (n+1) x y ↔ x< -1∨1<x∨y< -1∨1<y∨if n=0 then x≠0∧y≠0 else if n=1 then x=0∨y=0 else n=2↔x=0∧y=0 := by
    induction n <;> unfold state <;> grind (splits := 20) [state.eq_1]
  have c n : on (n+4) = 4*(n+4)*(n+5) := by
    rw [on, filter_congr (q := (·≠(n+4,n+4))) (by grind), filter_ne']
    simp
    grind
  have : on 0 = 1 ∧ on 1 = 4 ∧ on 2 = 21 ∧ on 3 = 41 := by decide
  and_intros
  on_goal 3 => ext n; revert n
  all_goals rintro (_|_|_|_|_|_|_|n) <;> simp [coeff_X, pow_succ, mul_sub, ← mul_assoc, -eq_intCast, ← map_ofNat C] <;> grind
