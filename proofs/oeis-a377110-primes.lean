import OMAStatements.S_oeis_a377110_primes

-- Problem: Prime divisibility and eventual periodicity of index gaps in OEIS A377110
-- Upstream: statements/oeis-a377110-primes.lean (declaration OMA.S_oeis_a377110_primes.main)
-- Credit: @heitorefernandes

/-! The coordinates of $(2 + \sqrt2 + \sqrt3)^n$ evolve by an integer matrix of determinant $-23$.
Modulo a prime $p$ the states form a finite set, so they are eventually periodic. For $p \ne 23$ the
matrix is invertible modulo $p$ (its adjugate times it is $-23$), so the states are periodic from the
start and $a(kL) \equiv a(0) = 0$; for $p = 23$ the state at time 25 equals the one at time 3, where
$a(3) = 23$. The zero set is then infinite and eventually periodic, and counting it in windows of
one period shows that its gaps repeat after as many terms as one window holds. -/

namespace A377110

/-- Coordinates of $(2 + \sqrt2 + \sqrt3)^n$ in the basis $1, \sqrt2, \sqrt3, \sqrt6$. -/
def coords : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (1, 0, 0, 0)
  | n + 1 =>
    let c := coords n
    (2 * c.1 + 2 * c.2.1 + 3 * c.2.2.1, c.1 + 2 * c.2.1 + 3 * c.2.2.2,
      c.1 + 2 * c.2.2.1 + 2 * c.2.2.2, c.2.1 + c.2.2.1 + 2 * c.2.2.2)

/-- The coefficient of $\sqrt2$. -/
def b (n : ℕ) : ℤ := (coords n).2.1

/-- The recurrence of the statement gives the same sequence. -/
lemma a_eq (n : ℕ) : OMA.S_oeis_a377110_primes.a n = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | _ | _ | n
    iterate 4 rfl
    rw [OMA.S_oeis_a377110_primes.a, ih _ (by omega), ih _ (by omega), ih _ (by omega), ih n (by omega)]
    simp only [b, coords]
    ring

/-- Multiplication by $2 + \sqrt2 + \sqrt3$ in coordinates, over any commutative ring. -/
def F {R : Type*} [CommRing R] (c : R × R × R × R) : R × R × R × R :=
  (2 * c.1 + 2 * c.2.1 + 3 * c.2.2.1, c.1 + 2 * c.2.1 + 3 * c.2.2.2,
    c.1 + 2 * c.2.2.1 + 2 * c.2.2.2, c.2.1 + c.2.2.1 + 2 * c.2.2.2)

/-- The adjugate of `F`: `G (F c) = -23 • c`. -/
def G {R : Type*} [CommRing R] (c : R × R × R × R) : R × R × R × R :=
  (-2 * c.1 - 10 * c.2.1 - 9 * c.2.2.1 + 24 * c.2.2.2, -5 * c.1 - 2 * c.2.1 + 12 * c.2.2.1 - 9 * c.2.2.2,
    -3 * c.1 + 8 * c.2.1 - 2 * c.2.2.1 - 10 * c.2.2.2, 4 * c.1 - 3 * c.2.1 - 5 * c.2.2.1 - 2 * c.2.2.2)

lemma GF {R : Type*} [CommRing R] (c : R × R × R × R) : G (F c) = (-23 : R) • c := by
  obtain ⟨x, y, z, w⟩ := c
  simp only [F, G, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

lemma red_coords (p n : ℕ) :
    (((coords n).1 : ZMod p), ((coords n).2.1 : ZMod p), ((coords n).2.2.1 : ZMod p),
      ((coords n).2.2.2 : ZMod p)) =
      F^[n] ((1, 0, 0, 0) : ZMod p × ZMod p × ZMod p × ZMod p) := by
  induction n with
  | zero => simp [coords]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    simp only [coords, F]
    push_cast
    rfl

lemma dvd_iff (p : ℕ) (n : ℕ) :
    (p : ℤ) ∣ b n ↔ (F^[n] ((1, 0, 0, 0) : ZMod p × ZMod p × ZMod p × ZMod p)).2.1 = 0 := by
  rw [← red_coords, b]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).symm

lemma ev_per (p : ℕ) [NeZero p] : ∃ m L : ℕ, 0 < L ∧ ∀ n, m ≤ n →
    F^[n + L] ((1, 0, 0, 0) : ZMod p × ZMod p × ZMod p × ZMod p) = F^[n] (1, 0, 0, 0) := by
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n => F^[n] ((1, 0, 0, 0) : ZMod p × ZMod p × ZMod p × ZMod p))
  have key : ∀ m L : ℕ, F^[m + L] ((1, 0, 0, 0) : ZMod p × ZMod p × ZMod p × ZMod p) =
      F^[m] (1, 0, 0, 0) → ∀ n, m ≤ n → F^[n + L] ((1, 0, 0, 0) : ZMod p × ZMod p × ZMod p × ZMod p) =
        F^[n] (1, 0, 0, 0) := by
    intro m L hmL n hn
    have e1 : n + L = (n - m) + (m + L) := by omega
    have e2 : n = (n - m) + m := by omega
    rw [e1, Function.iterate_add_apply, hmL, ← Function.iterate_add_apply, ← e2]
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact ⟨i, j - i, by omega, key i (j - i) (by rw [show i + (j - i) = j by omega]; exact h.symm)⟩
  · exact ⟨j, i - j, by omega, key j (i - j) (by rw [show j + (i - j) = i by omega]; exact h)⟩

set_option maxRecDepth 100000 in
lemma inf_zero (p : ℕ) (hp : p.Prime) : {n : ℕ | (p : ℤ) ∣ b n}.Infinite := by
  by_cases h23 : p = 23
  · subst h23
    have hper : ∀ k, F^[3 + 22 * k] ((1, 0, 0, 0) : ZMod 23 × ZMod 23 × ZMod 23 × ZMod 23) =
        F^[3] (1, 0, 0, 0) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [show 3 + 22 * (k + 1) = 22 + (3 + 22 * k) by ring, Function.iterate_add_apply, ih]
        decide
    refine Set.infinite_of_injective_forall_mem (f := fun k => 3 + 22 * k)
      (fun x y hxy => by simp only at hxy; omega) (fun k => ?_)
    show ((23 : ℕ) : ℤ) ∣ b (3 + 22 * k)
    rw [dvd_iff, hper]
    decide
  · haveI : Fact p.Prime := ⟨hp⟩
    obtain ⟨m, L, hL, hper⟩ := ev_per p
    have h23' : ((-23 : ℤ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      intro hd
      have : p ∣ 23 := by exact_mod_cast (Int.natAbs_dvd_natAbs.2 hd)
      exact h23 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 this)
    have hinj : Function.Injective (F : ZMod p × ZMod p × ZMod p × ZMod p → _) := by
      intro x y hxy
      have := congrArg G hxy
      rw [GF, GF] at this
      exact smul_right_injective _ (by exact_mod_cast h23') this
    have hL0 : F^[L] ((1, 0, 0, 0) : ZMod p × ZMod p × ZMod p × ZMod p) = (1, 0, 0, 0) := by
      apply hinj.iterate m
      rw [← Function.iterate_add_apply, hper m le_rfl]
    have hpt : Function.IsPeriodicPt F L ((1, 0, 0, 0) : ZMod p × ZMod p × ZMod p × ZMod p) := hL0
    refine Set.infinite_of_injective_forall_mem (f := fun k => L * k)
      (fun x y hxy => by simpa [hL.ne'] using hxy) (fun k => ?_)
    show (p : ℤ) ∣ b (L * k)
    rw [dvd_iff, (hpt.mul_const k).eq]

lemma gaps (P : ℕ → Prop) [DecidablePred P] (hinf : (setOf P).Infinite) (n0 L : ℕ) (hL : 0 < L)
    (hper : ∀ n, n0 ≤ n → (P (n + L) ↔ P n)) :
    ∃ N c : ℕ, 0 < c ∧ ∀ i, N ≤ i →
      Nat.nth P (i + c + 1) - Nat.nth P (i + c) = Nat.nth P (i + 1) - Nat.nth P i := by
  set c := Nat.count P (n0 + L) - Nat.count P n0 with hcdef
  have hmono : Nat.count P n0 ≤ Nat.count P (n0 + L) := Nat.count_monotone P (by omega)
  have hA : ∀ m, n0 ≤ m → Nat.count P (m + L) = Nat.count P m + c := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => omega
    | succ m hm ih =>
      rw [show m + 1 + L = (m + L) + 1 by ring, Nat.count_succ, Nat.count_succ, ih]
      by_cases h : P m
      · simp [h, (hper m hm).2 h]; omega
      · simp [h, mt (hper m hm).1 h]
  have hc : 0 < c := by
    by_contra h0
    have h0 : c = 0 := by omega
    apply hinf
    apply (Set.finite_Iio n0).subset
    intro m hm
    by_contra hlt
    simp only [Set.mem_Iio, not_lt] at hlt
    have h1 := hA m hlt
    have h2 : Nat.count P (m + 1) ≤ Nat.count P (m + L) := Nat.count_monotone P (by omega)
    rw [Nat.count_succ] at h2
    rw [if_pos (show P m from hm)] at h2
    omega
  have key : ∀ j, Nat.count P n0 ≤ j → Nat.nth P (j + c) = Nat.nth P j + L := by
    intro j hj
    have h1 : n0 ≤ Nat.nth P j := (Nat.count_le_iff_le_nth hinf).1 hj
    have h2 := Nat.nth_mem_of_infinite hinf j
    have h3 := Nat.count_nth_of_infinite hinf j
    have h4 := hA _ h1
    rw [h3] at h4
    rw [← h4]
    exact Nat.nth_count ((hper _ h1).2 h2)
  refine ⟨Nat.count P n0, c, hc, fun i hi => ?_⟩
  rw [show i + c + 1 = (i + 1) + c by ring, key (i + 1) (by omega), key i hi]
  omega


end A377110

theorem OMA.solution : type_of% @OMA.S_oeis_a377110_primes.main := by
  intro p hp
  haveI : NeZero p := ⟨hp.ne_zero⟩
  simp only [A377110.a_eq]
  have hinf := A377110.inf_zero p hp
  obtain ⟨m, L, hL, hper⟩ := A377110.ev_per p
  obtain ⟨N, d, hd, h⟩ := A377110.gaps (fun n => (p : ℤ) ∣ A377110.b n) hinf m L hL
    fun n hn => by rw [A377110.dvd_iff, A377110.dvd_iff, hper n hn]
  refine ⟨hinf, Nat.nth fun n => (p : ℤ) ∣ A377110.b n, Nat.nth_strictMono hinf, fun n => ?_, N, d, hd, h⟩
  exact (Set.ext_iff.1 (Nat.range_nth_of_infinite hinf) n).symm
