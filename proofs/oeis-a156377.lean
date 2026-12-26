import OMAStatements.S_oeis_a156377
import Mathlib

open OMA.S_oeis_a156377 Finset PowerSeries Matrix

def q : ℕ → ℕ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => q n k + 8 * k * (q n (k - 1) - q n (k + 1))

theorem q0 : ∀ n k, n < k → q n k = 0
  | 0 => by grind [q]
  | n + 1 => by grind [q, q0 n]

theorem q1 : ∀ n, q n 0 = 1 ∧ 8 ∣ q n 1
  | 0 => by simp [q]
  | n + 1 => by grind [q, q1 n]

theorem S : ∀ n k, ∑ j ∈ range (n + 1), (n.choose j : ℤ) * (16 ^ (n - j) * (q j k - q j (k + 1))) = q n k + q n (k + 1)
  | 0, k => by simp [q]
  | n + 1, k => by
    rw [sum_choose_succ_mul fun i j => (16 ^ j * (q i k - q i (k + 1)) : ℤ), show q (n + 1) k + q (n + 1) (k + 1) = 9 * (q n k + q n (k + 1)) + 8 * k * (q n (k - 1) + q n (k - 1 + 1)) - 8 * (k + 1) * (q n (k + 1) + q n (k + 1 + 1)) by cases k <;> grind [q], ← S, ← S, ← S, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i h
    rw [Nat.succ_sub (by grind), pow_succ]
    cases k <;> simp [q] <;> ring

theorem V : ∀ n, eulerVal (1 / 16) n = (1 - q n 1 : ℤ) / 16 ^ n
  | 0 => by simp [eulerVal, q]
  | n + 1 => by
    have s := S (n + 1) 0
    rw [sum_range_succ] at s
    simp [q1] at s
    qify at s
    have (i : Fin (n + 1)) : ((n + 1).choose i : ℚ) * eulerVal (1 / 16) i * 16 ^ (n + 1) = (n + 1).choose i * (16 ^ (n + 1 - i) * (1 - q i 1)) := by
      rw [V i, ← pow_sub_mul_pow _ i.2.le]
      field_simp
      simp
    rw [eulerVal, eq_div_iff (by simp), sub_mul, mul_assoc, sum_mul]
    simp only [this]
    rw [← sum_range fun i => ((n + 1).choose i * (16 ^ (n + 1 - i) * (1 - q i 1)) : ℚ)]
    simp
    grind

theorem inv {f : ℚ⟦X⟧} (h : constantCoeff f = 1) : f * invUnit1 f = 1 := by
  have (g : ℚ⟦X⟧) : (1 - X * g) * invOneSub g = 1 := by
    ext (_ | n)
    · simp [invOneSub, invOneSubAux]
    · rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_succ_X_mul, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [invOneSub, invOneSubAux, coeff_one]
  convert this (mk fun n => -(coeff (n + 1) f)) using 2
  · ext (_ | n) <;> simp [h, coeff_succ_X_mul, coeff_one]
  · rfl

noncomputable def L (k : ℕ) : ℚ⟦X⟧ := mk fun n => q n k - q n (k + 1)

theorem L0 : (1 + C 7 * X) * L 0 + C 8 * X * L 1 = 1 := by
  ext (_ | n)
  · simp [L, q]
  · simp [L, add_mul, mul_assoc, coeff_succ_X_mul, coeff_one, q, q1]
    ring

theorem L1 (k : ℕ) : (1 + C 7 * X) * L (k + 1) + C (8 * (k + 2) : ℚ) * X * L (k + 1 + 1) = C (8 * (k + 1) : ℚ) * X * L k := by
  ext (_ | n)
  · simp [L, q]
  · simp only [L, add_mul, mul_assoc, one_mul, map_add, coeff_C_mul, coeff_succ_X_mul, coeff_mk, q]
    simp
    ring

theorem R : ∀ d k, constantCoeff (gladFold k d 1) = 1 ∧ X ^ (k + 2 * d + 1) ∣ (1 + C 7 * X) * L k - gladFold k d 1 * ((1 + C 7 * X) * L k + C (8 * (k + 1) : ℚ) * X * L (k + 1))
  | 0, k => by
    obtain ⟨e, h⟩ : X ^ k ∣ L (k + 1) := X_pow_dvd_iff.2 fun m h => by simp [L, q0 m _ (by lia : m < k + 1), q0 m _ (by lia : m < k + 1 + 1)]
    simp [gladFold, h]
    exact ⟨C 8 * (k + 1 : ℚ⟦X⟧) * e, by ring⟩
  | d + 1, k => by
    have w := R d (k + 1)
    simp only [gladFold, gladStep]
    generalize gladFold (k + 1) d 1 = T at *
    generalize f : C ((64 * (k + 1) ^ 2 : ℕ) : ℚ) * X ^ 2 + (1 + C 7 * X) ^ 2 * invUnit1 T = F
    obtain ⟨h, e, i⟩ := w
    have l := L1 k
    have u := inv h
    have v := inv (f := F) (by simp [← f, invUnit1, invOneSub, invOneSubAux])
    refine ⟨by simp, -8 * (k + 1 : ℚ⟦X⟧) * invUnit1 F * (1 + C 7 * X) * invUnit1 T * e, ?_⟩
    generalize invUnit1 F = s, invUnit1 T = t at *
    subst F
    simp [map_ofNat, -Nat.cast_add] at *
    linear_combination 8 * (k + 1 : ℚ⟦X⟧) * X * L (k + 1) * v - s * (8 * (k + 1 : ℚ⟦X⟧) * X) ^ 2 * (1 + 7 * X) * L k * u - s * 8 * (k + 1 : ℚ⟦X⟧) * X * (1 + 7 * X) * t * (i + T * l)

theorem OMA.solution : type_of% @OMA.S_oeis_a156377.main := by
  intro n N h
  obtain ⟨u, e, i⟩ := R N 0
  have : gladGF N = L 0 - X ^ (2 * N + 1) * (e * invUnit1 (1 + C 7 * X)) := by
    have := inv (f := 1 + C 7 * X) (by simp)
    simp [gladGF] at *
    grind [L0]
  rw [this, oeis_a156377Val, V]
  obtain ⟨j, k⟩ := (q1 n).2
  have := Rat.num_div_eq_of_coprime (a := 1 - q n 1) (b := 16 ^ n) (by simp) (Int.isCoprime_iff_gcd_eq_one.1 (.pow_right ⟨1 + 8 * j, 4 * j ^ 2, by rw [k]; ring⟩))
  simp_all [coeff_X_pow_mul', L, q1, h.not_gt]
