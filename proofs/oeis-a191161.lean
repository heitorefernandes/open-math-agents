import OMAStatements.S_oeis_a191161
import Mathlib

open OMA.S_oeis_a191161 ArithmeticFunction Nat Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a191161.main := by
  intro a B H e _ ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩
  let A (f : ℕ → ℤ) : ArithmeticFunction ℤ := ⟨fun n => if n = 0 then 0 else f n, rfl⟩
  have m f g h p : A f * A g + A p = A h + A h ↔ ∀ n ≠ 0, ∑ d ∈ n.divisors, f d * g (n / d) + p n = 2 * h n := by
    simp only [ArithmeticFunction.ext_iff, ArithmeticFunction.add_apply, ArithmeticFunction.mul_apply]
    congr! with n
    rw [sum_divisorsAntidiagonal fun x y => A f x * A g y, sum_congr rfl fun d k => show _ = f d * g (n / d) by
      simp [A]
      grind [divisor_le k, pos_of_mem_divisors k]]
    cases n <;> simp [A, two_mul]
  have q {n} (h : n ≠ 0) (f : ℕ → ℤ) : ∑ d ∈ n.divisors, f d = f n + ∑ d ∈ n.properDivisors, f d := by
    simp [← cons_self_properDivisors h]
  let o n : ℤ := if n = 1 then 1 else 0
  let w n : ℤ := 2 * φ n - n
  let s n : ℤ := sigma 1 n
  let t (n : ℕ) : ℤ := n * #n.divisors
  have u : A o = 1 := by ext n; simp [A, o, one_apply]; grind
  have h1 := (m a 1 a s).2 fun n h => by
    simp [q h, s]
    grind
  have h2 := (m B 1 B 1).2 fun n h => by
    simp [q h]
    grind [properDivisors_one]
  have h3 := (m H 1 H o).2 fun n h => by
    simp [q h, o]
    grind [properDivisors_one]
  have h4 := (m e w o o).2 fun n h => by
    rw [q h]
    grind [properDivisors_one, Nat.div_self, totient_one]
  have h5 := (m w 1 (↑) s).2 (by
    simp [w, s, sigma_one_apply, ← mul_sum]
    norm_cast
    simp [sum_totient])
  have h6 := (m (↑) 1 s s).2 (by simp [s, sigma_one_apply, two_mul])
  have h7 := (m (↑) (↑) t t).2 fun n h => by
    rw [sum_eq_card_nsmul (b := (n : ℤ)) fun d k => mod_cast Nat.mul_div_cancel' (by simp_all)]
    simp [t]
    ring
  have := (m (↑) B a a).1
  have := (m s H a a).1
  have := (m t e a a).1
  grind
