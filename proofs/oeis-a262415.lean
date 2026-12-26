import OMAStatements.S_oeis_a262415
import Mathlib

open OMA.S_oeis_a262415 Fin Matrix Finset PowerSeries

abbrev Row := {r : Fin 4 → Bool // 3 ∣ rowVal r}

abbrev S := Fin 3 → ZMod 3

theorem X {n} (f : Fin (n + 1) → Bool) : colVal f = 2 * colVal (fun i => f i.castSucc) + if f (last n) then 1 else 0 := by
  simp [colVal, sum_univ_castSucc, mul_sum, -sum_boole]
  refine sum_congr rfl fun i _ => ?_
  rw [show n - i = n - 1 - i + 1 by lia, pow_succ']

def L := (.of fun v w => ∑ r : Row, if ∀ j, (2 * w j + if r.1 j.castSucc then 1 else 0) = v j then 1 else 0 : Matrix S S ℕ).mulVecLin

def f (v : S) := if ∀ j, 0 = v j then 1 else 0

theorem K : ∀ n v, (∑ r : Fin n → Row, if ∀ j, (colVal (fun i => (r i).1 j.castSucc) : ZMod 3) = v j then 1 else 0) = (L ^ n) f v
  | 0, v => by simp [colVal, f]
  | n + 1, v => by
    rw [← (snocEquiv fun _ => Row).sum_comp, Fintype.sum_prod_type, pow_succ', Module.End.mul_apply]
    generalize h : (L ^ n) f = g
    change _ = ∑ w, (∑ r : Row, if ∀ j, (2 * w j + if r.1 j.castSucc then 1 else 0) = v j then 1 else 0) * g w
    simp only [← h, ← K n, sum_mul, mul_sum]
    refine .trans ?_ ((sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)).trans sum_comm)
    simp [← funext_iff, X, snocEquiv]

theorem Q : (L ^ 4) f + 54 • (L ^ 1) f = 6 • (L ^ 3) f + 9 • (L ^ 2) f := by decide +kernel

theorem W : ∀ n (r : Fin n → Row), 3 ∣ 8 * colVal (fun i => (r i).1 0) + 4 * colVal (fun i => (r i).1 1) + 2 * colVal (fun i => (r i).1 2) + colVal (fun i => (r i).1 3)
  | 0, _ => by simp [colVal]
  | n + 1, r => by
    have := W n fun i => r i.castSucc
    have := (r (last n)).2
    simp [X, rowVal] at *
    split_ifs at * <;> omega

theorem Y (n) : #{r : Fin n → Row | ∀ j, ¬3 ∣ colVal fun i => (r i).1 j} = ∑ v : S, if (∀ j, v j ≠ 0) ∧ v 0 + 2 * v 1 + v 2 ≠ 0 then (L ^ n) f v else 0 := by
  trans ∑ v : S, ∑ r : Fin n → Row, if (∀ j, (colVal (fun i => (r i).1 j.castSucc) : ZMod 3) = v j) ∧ (∀ j, v j ≠ 0) ∧ v 0 + 2 * v 1 + v 2 ≠ 0 then 1 else 0
  · rw [sum_comm, card_filter]
    refine sum_congr rfl fun r _ => ?_
    have := (ZMod.natCast_eq_zero_iff _ 3).2 (W _ r)
    push_cast at this
    simp only [← funext_iff, ite_and, sum_ite_eq, mem_univ, if_true]
    simp [forall_fin_succ, ← ZMod.natCast_eq_zero_iff, (by decide : ∀ x y z w : ZMod 3, 8 * x + 4 * y + 2 * z + w = 0 → (w = 0 ↔ x + 2 * y + z = 0)) _ _ _ _ this, ite_and]
  · refine sum_congr rfl fun v _ => ?_
    simp only [and_comm, ite_and, ← K]
    split_ifs <;> simp

theorem A (n) : A262415 n = ∑ v : S, if (∀ j, v j ≠ 0) ∧ v 0 + 2 * v 1 + v 2 ≠ 0 then (L ^ (n + 1)) f v else 0 := by
  rw [← Y]
  refine (card_nbij (fun r p => (r p.1).1 p.2) (fun r h => ?_) (fun r _ s _ h => ?_) fun A h => ?_).symm
  · simp at *
    exact ⟨fun i => (r i).2, h⟩
  · ext i j
    exact congrFun h (i, j)
  · simp at h
    exact ⟨fun i => ⟨fun j => A (i, j), h.1 i⟩, by simpa using h.2, rfl⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a262415.main := by
  have q (m : ℕ) := congrArg (L ^ m) Q
  simp only [map_add, map_smul, ← Module.End.mul_apply, ← pow_add] at q
  have h m : A262415 (m + 3) + 54 * A262415 m = 6 * A262415 (m + 2) + 9 * A262415 (m + 1) := by
    simp only [A, mul_sum, ← sum_add_distrib]
    congr with v
    split_ifs
    · exact congrFun (q m) v
    · rfl
  have : A262415 1 = 6 ∧ A262415 2 = 45 ∧ A262415 3 = 270 := by simp only [A]; decide +kernel
  have e k : 2 * A262415 (2 * k + 1) + 4 * 3 ^ (2 * k) = 3 ^ (2 * k) * 2 ^ (2 * k + 4) ∧ 2 * A262415 (2 * k + 2) + 2 * 3 ^ (2 * k + 1) = 3 ^ (2 * k + 1) * 2 ^ (2 * k + 5) ∧ 2 * A262415 (2 * k + 3) + 4 * 3 ^ (2 * k + 2) = 3 ^ (2 * k + 2) * 2 ^ (2 * k + 6) := by
    induction k with
    | zero => simp [this]
    | succ k ih => grind [h (2 * k + 1), h (2 * k + 2)]
  refine ⟨?_, fun n k => ?_⟩
  · ring_nf
    ext (_ | _ | _ | _ | n) <;> simp [this, coeff_X, coeff_X_pow, coeff_X_pow_mul', coeff_mul_X_pow', -eq_intCast, ← map_ofNat C]
    grind
  · obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m + 2 ∨ n = 2 * m + 1 := ⟨(n - 1) / 2, by lia⟩
    · simp [Nat.mul_sub, parity_simps]
      grind
    · simp [Nat.mul_sub, parity_simps]
      grind
