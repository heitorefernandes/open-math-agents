import Mathlib

/-!
# Asymptotic formula for monotone lattice paths from $7^n$ to $0^n$ (OEIS A227604)

`a n` (OEIS A227604, offset 0) counts the lattice paths from $(7, \dots, 7) \in \mathbb N^n$ to
$(0, \dots, 0)$ in which each step decrements a single coordinate by any positive integer and
every point $(p_1, \dots, p_n)$ on the path, endpoints included, satisfies
$p_1 \le p_2 \le \dots \le p_n$, as in Alois P. Heinz's Maple program. A path is the list of its
points. Each step lowers the coordinate sum, so a path has at most $7n + 1$ points and the set of
paths is finite. The first terms are 1, 64, 65445, 312077474, 3848596333400 (for $n = 0$ the start
and the end coincide and the one-point path counts).

Vaclav Kotesovec conjectured (OEIS, Nov 23 2016)
$a(n) \sim \dfrac{2^4 \cdot 5^2 \cdot 7^{7n + 85/2}}{6^{37} \pi^3 n^{24}}$ as $n \to \infty$.

Source: https://oeis.org/A227604 (community proposal:
https://github.com/lefttosolve2/open-math-agents/issues/298064)
Credit: @heitorefernandes
-/

namespace OMA.S_oeis_a227604_asymptotic

open Filter Asymptotics

/-- One step of a path: exactly one coordinate decreases, by any positive amount. -/
def Step {n : ℕ} (u v : Fin n → ℕ) : Prop :=
  ∃ i, v i < u i ∧ ∀ j, j ≠ i → v j = u j

/-- OEIS A227604: paths from `(7, …, 7)` to `(0, …, 0)` through nondecreasing points. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {l : List (Fin n → ℕ) //
    l.head? = some (fun _ => 7) ∧ l.getLast? = some (fun _ => 0) ∧
      (∀ v ∈ l, Monotone v) ∧ l.IsChain Step}

/-- Kotesovec's asymptotic formula for A227604. -/
theorem main :
    (fun n : ℕ => (a n : ℝ)) ~[atTop] fun n : ℕ =>
      2 ^ 4 * 5 ^ 2 * (7 : ℝ) ^ (7 * (n : ℝ) + 85 / 2) / (6 ^ 37 * Real.pi ^ 3 * (n : ℝ) ^ 24) := by
  sorry

end OMA.S_oeis_a227604_asymptotic
