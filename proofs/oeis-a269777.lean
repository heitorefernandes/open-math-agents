import OMAStatements.S_oeis_a269777
import Mathlib

open OMA.S_oeis_a269777 Fin Finset

theorem B : ∀ n, 0 < n → (a n : ℤ) = (n + 1) ^ 5 - (n + 1) * (3 * n + 1) 
| n + 1, _ => by
  classical
  have (a b c d e : Fin (n + 2)) : (if Valid (a, b, c, d, e) then 1 else 0 : ℤ) = 1 - ((if b = a then if c = a + 1 then if d = a + 1 then 1 else 0 else 0 else 0) + (if c = b then if d = b + 1 then if e = b + 1 then 1 else 0 else 0 else 0) + if b = a then if d = a + 1 then if e = a + 1 then 1 - (if c = a then 1 else 0) - (if c = a + 1 then 1 else 0) else 0 else 0 else 0) := by
    by_cases a = b <;> by_cases b = c <;> by_cases c = d <;> by_cases d = e <;> simp_all [Valid, repeated] <;> grind
  rw [a, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
  push_cast
  simp only [Fintype.sum_prod_type, this]
  simp [sum_add_distrib, sum_ite_irrel, apply_ite card]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a269777.main := by
  have h := B
  have e (j) : c j = if 0 < j then (j + 1) ^ 5 - (j + 1) * (3 * j + 1) else 0 := by grind [c]
  constructor
  · rintro (_ | _ | _ | _ | _ | _ | _ | n)
    all_goals grind [conv]
  · intros
    simp (disch := lia) [h, Nat.cast_sub]
    ring
