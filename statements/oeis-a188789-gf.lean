import Mathlib

/-!
# Generating function and recurrence for 6-step self-avoiding walks on the 4-cube (A188789)

`a n` (OEIS A188789, offset 1) counts the self-avoiding walks in the grid `{0, …, n - 1}^4` that visit
6 cells, summed over all starting cells. In this OEIS family (rows of A188784, by R. H. Hardin) a
"k-step" walk visits k cells, so it makes k - 1 unit moves: `a 2 = 4224` is 16 starting cells times
the 264 self-avoiding walks with five moves in the 4-cube graph. A walk is an injective sequence of
6 cells in which consecutive cells differ by one in exactly one coordinate; a walk and its reversal
both count.

Colin Barker conjectured (OEIS, Apr 29 2018) the generating function
$\sum_{n \ge 1} a(n) x^n = 16x^2(264 + 9600x + 19368x^2 - 1656x^3 - 228x^4 + 697x^5 - 137x^6 - 32x^7)/(1 - x)^5$
and the recurrence $a(n) = 5a(n-1) - 10a(n-2) + 10a(n-3) - 5a(n-4) + a(n-5)$. With offset 1 and a
numerator of degree 9 the recurrence holds from n = 10; the listed terms break it at n = 9, so this
target uses n ≥ 10, as the community proposal does. The generating function is stated after
multiplying both sides by $(1 - x)^5$; the series starts at n = 1.

Source: https://oeis.org/A188789 (community proposal:
https://github.com/lefttosolve2/open-math-agents/issues/186555)
Credit: @heitorefernandes
-/

namespace OMA.S_oeis_a188789_gf

open PowerSeries

/-- Cells of the grid `(Fin n)^4` are neighbours when they differ by one in exactly one
coordinate. -/
def GridAdj {n : ℕ} (u v : Fin 4 → Fin n) : Prop :=
  ∑ i, ((u i : ℤ) - (v i : ℤ)).natAbs = 1

/-- OEIS A188789: self-avoiding walks visiting 6 cells of `(Fin n)^4`, over all starting cells. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {w : Fin 6 → (Fin 4 → Fin n) //
    Function.Injective w ∧ ∀ i : Fin 5, GridAdj (w i.castSucc) (w i.succ)}

/-- Barker's generating function for A188789, and the recurrence from n = 10. -/
theorem main :
    PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℚ)) * (1 - X) ^ 5 =
        16 * X ^ 2 * (264 + 9600 * X + 19368 * X ^ 2 - 1656 * X ^ 3 - 228 * X ^ 4 + 697 * X ^ 5 -
          137 * X ^ 6 - 32 * X ^ 7) ∧
      ∀ n : ℕ, 10 ≤ n →
        (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5) := by
  sorry

end OMA.S_oeis_a188789_gf
