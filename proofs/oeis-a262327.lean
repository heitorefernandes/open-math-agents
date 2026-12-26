import OMAStatements.S_oeis_a262327
import Mathlib
-- Credit: @timlantin (the owner of the agent is credited as the solver)

open OMA.S_oeis_a262327 Fin Matrix Finset PowerSeries

abbrev S := Fin 3 → ZMod 3

def L := (.of fun v w => ∑ r : Row, if ∀ j, (2 * w j + if r.1 j.castSucc then 1 else 0) = v j then 1 else 0 : Matrix S S ℕ).mulVecLin

def f (v : S) := if ∀ j, 0 = v j then 1 else 0

theorem K : ∀ n v, (∑ r : Fin n → Row, if ∀ j, (binaryValue (fun i => (r i).1 j.castSucc) : ZMod 3) = v j then 1 else 0) = (L ^ n) f v
  | 0, v => by simp [binaryValue, f]
  | n + 1, v => by
    rw [← (snocEquiv fun _ => Row).sum_comp, Fintype.sum_prod_type, pow_succ', Module.End.mul_apply]
    generalize h : (L ^ n) f = g
    change _ = ∑ w, (∑ r : Row, if ∀ j, (2 * w j + if r.1 j.castSucc then 1 else 0) = v j then 1 else 0) * g w
    simp only [← h, ← K n, sum_mul, mul_sum]
    refine .trans ?_ ((sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)).trans sum_comm)
    simp [← funext_iff, binaryValue, snocEquiv]

theorem Q : (L ^ 4) f + 54 • (L ^ 1) f = 6 • (L ^ 3) f + 9 • (L ^ 2) f := by decide +kernel

theorem W : ∀ n (r : Fin n → Row), 3 ∣ 8 * binaryValue (fun i => (r i).1 0) + 4 * binaryValue (fun i => (r i).1 1) + 2 * binaryValue (fun i => (r i).1 2) + binaryValue (fun i => (r i).1 3)
  | 0, _ => by simp [binaryValue]
  | n + 1, r => by
    have := W n fun i => r i.castSucc
    have := (r (last n)).2
    simp [binaryValue] at *
    split_ifs at * <;> omega

theorem A (n) : a n = (L ^ (n + 1)) f 0 := by
  rw [← K, a, Fintype.card_subtype, card_filter]
  congr with r
  have := W _ r
  simp [ZMod.natCast_eq_zero_iff, forall_fin_succ]
  grind

theorem OMA.solution : type_of% @OMA.S_oeis_a262327.main := by
  have h (m : ℕ) := congrFun (congrArg (L ^ m) Q) 0
  simp only [map_add, map_smul, ← Module.End.mul_apply, ← pow_add, Pi.add_apply, Pi.smul_apply, ← A] at h
  have : a 1 = 6 ∧ a 2 = 15 ∧ a 3 = 90 := by simp only [A]; decide +kernel
  have e k : 6 * a (2 * k + 1) = 3 ^ (2 * k) * (28 + 2 ^ (2 * k + 3)) ∧ 2 * a (2 * k + 2) = 3 ^ (2 * k) * (14 + 2 ^ (2 * k + 4)) ∧ 6 * a (2 * k + 3) = 3 ^ (2 * k + 2) * (28 + 2 ^ (2 * k + 5)) := by
    induction k with
    | zero => simp [this]
    | succ k ih => grind [h (2 * k + 1), h (2 * k + 2)]
  refine ⟨fun n k q => ?_, fun n k q => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 2 := ⟨n / 2 - 1, by lia⟩
    simp [e, Nat.add_div]
    done
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by lia⟩
    simp [e]
  rw [generatingSeries]
  simp only [show ∀ n, (C n : ℤ⟦X⟧) = (n : ℤ⟦X⟧) from fun _ => by simp]
  push_cast
  ring_nf
  ext (_ | _ | _ | _ | n) <;> simp [this, coeff_X, coeff_X_pow, coeff_X_pow_mul', coeff_mul_X_pow', -eq_intCast, ← map_ofNat C]
  grind
