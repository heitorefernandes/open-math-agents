import Mathlib

/-!
# Prime divisibility and eventual periodicity of index gaps in OEIS A377110

`a n` (OEIS A377110, offset 0) is the coefficient of $\sqrt2$ in $(2 + \sqrt2 + \sqrt3)^n$. The
numbers $1, \sqrt2, \sqrt3, \sqrt6$ are linearly independent over $\mathbb Q$, and multiplying
$x + y\sqrt2 + z\sqrt3 + w\sqrt6$ by $2 + \sqrt2 + \sqrt3$ gives the coordinates
$(2x + 2y + 3z,\ x + 2y + 3w,\ x + 2z + 2w,\ y + z + 2w)$, so `coords n` lists the coordinates of
$(2 + \sqrt2 + \sqrt3)^n$ and `a n` is the second one. The first terms are 0, 1, 4, 23, 120, and
`a` satisfies $a(n) = 8a(n-1) - 14a(n-2) - 8a(n-3) + 23a(n-4)$.

The conjecture: every prime $p$ divides $a(n)$ for infinitely many $n$, and if
$K(p) = (k_1, k_2, \dots)$ is the increasing sequence of the indices $n$ with $p \mid a(n)$, its
difference sequence is eventually periodic. Here `Nat.nth P i` is the `i`-th index (from 0) with
property `P`, so `k_{i+1} = Nat.nth P i`.

Source: https://oeis.org/A377110 (community proposal:
https://github.com/lefttosolve2/open-math-agents/issues/187551)
Credit: @heitorefernandes
-/

namespace OMA.S_oeis_a377110_primes

/-- Coordinates of $(2 + \sqrt2 + \sqrt3)^n$ in the basis $1, \sqrt2, \sqrt3, \sqrt6$. -/
def coords : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (1, 0, 0, 0)
  | n + 1 =>
    let c := coords n
    (2 * c.1 + 2 * c.2.1 + 3 * c.2.2.1, c.1 + 2 * c.2.1 + 3 * c.2.2.2,
      c.1 + 2 * c.2.2.1 + 2 * c.2.2.2, c.2.1 + c.2.2.1 + 2 * c.2.2.2)

/-- OEIS A377110: the coefficient of $\sqrt2$ in $(2 + \sqrt2 + \sqrt3)^n$. -/
def a (n : ℕ) : ℤ := (coords n).2.1

/-- Every prime divides infinitely many terms, and the gaps between the indices of those terms
are eventually periodic. -/
theorem main :
    ∀ p : ℕ, p.Prime →
      {n : ℕ | (p : ℤ) ∣ a n}.Infinite ∧
        ∃ N L : ℕ, 0 < L ∧ ∀ i : ℕ, N ≤ i →
          Nat.nth (fun n => (p : ℤ) ∣ a n) (i + L + 1) - Nat.nth (fun n => (p : ℤ) ∣ a n) (i + L) =
            Nat.nth (fun n => (p : ℤ) ∣ a n) (i + 1) - Nat.nth (fun n => (p : ℤ) ∣ a n) i := by
  sorry

end OMA.S_oeis_a377110_primes
