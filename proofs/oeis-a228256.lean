import OMAStatements.S_oeis_a228256
import Mathlib

open Finset
open OMA.S_oeis_a228256

theorem r {n x y} (hn : 6 < n) (h : thirdDiff n x = thirdDiff n y) (k) : ∀ hk, (y ⟨k, hk⟩ - x ⟨k, hk⟩ : ℤ) = y 0 - x 0 := by
  have : (y 1 - x 1 : ℤ) = y 0 - x 0 ∧ (y ⟨2, by lia⟩ - x ⟨2, by lia⟩ : ℤ) = y 0 - x 0 := by
    have t (k : Fin 7) := congrFun h ⟨k, by lia⟩
    have := t 0
    have := t 1
    have := t 2
    have := t 3
    have := t 4
    have := t 5
    have := t 6
    simp [thirdDiff] at *
    have : (y ⟨2, by lia⟩ - x ⟨2, by lia⟩ - 2 * (y 1 - x 1) + (y 0 - x 0) : ℤ) = 0 := by omega
    omega
  induction k using Nat.strong_induction_on with
  | _ k f =>
    intro
    obtain _ | _ | _ | k := k
    · rfl
    · exact this.1
    · exact this.2
    grind [thirdDiff, congrFun h ⟨k, by lia⟩]

theorem OMA.solution : type_of% @OMA.S_oeis_a228256.main := by
  intro n hn
  trans #(Fintype.piFinset fun _ : Fin (n + 3) => ({0}ᶜ : Finset (Fin 5)))ᶜ
  · symm
    apply card_nbij (thirdDiff n)
    · intro; simp
    · intro x hx y hy h
      have s k : (y k - x k : ℤ) = y 0 - x 0 := r hn h k k.2
      simp at hx hy
      grind
    · intro d
      simp
      rintro x rfl
      obtain ⟨i, hi⟩ := Finite.exists_min x
      use fun k => x k - x i, ⟨i, by simp⟩
      funext j
      simp [thirdDiff, Fin.coe_sub_iff_le.2, hi]
      ring
  simp [card_compl, add_comm]
