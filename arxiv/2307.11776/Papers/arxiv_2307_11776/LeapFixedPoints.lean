module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghavendra N Bhat, Cristian Cobeli,
   Alexandru Zaharescu, "On Quasi-Periodicity in Proth-Gilbreath Triangles", arXiv:2307.11776,
   https://arxiv.org/abs/2307.11776. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_11776.FixedPointSeries
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Leap Fixed Points and Multi-Representation Rational Power Series

This module formalizes Sections 5 and 6 (together with Theorems 3 and 4 from Section 1) of
Raghavendra N. Bhat, Cristian Cobeli, and Alexandru Zaharescu, *On Quasi-Periodicity in
Proth-Gilbreath Triangles* (`arXiv:2307.11776v1`,
`ACR_periodicity_arxiv.tex`):

1. **Iterated row series**: existence and uniqueness
   of the remainder polynomial $R(X) \in \mathbb{F}_2[X]$ of degree $< k$ satisfying
   $\phi(\Psi^{[k]}(\balpha)) = ((1 + X)^k \phi(\balpha) - R(X)) / X^k$.
2. **Leap fixed points and rational series**: cleared-denominator
   characterization for all $l \ge 0$, rational-function characterization in `(ZMod 2)⸨X⸩` for all
   $l \ge 1$, and a concrete non-periodic binary counterexample (`dyadicIndicatorSeq`) showing that
   the literal rational-function formulation at $l = 0$ fails (see `## Formalization Notes` in
   `Papers/arxiv_2307_11776/README.md`).
3. **Quotient periodicity and multi-representation theorems**: equivalence between
   $l$-leap fixed points and $l$-periodic orbits of $\widehat{\Psi}$, propagation of rational
   representations from $l = 1$ to every $l \ge 1$ with $r_l \ge 1$, and GCD reduction of
   simultaneous $(l_j, r_j)$-rational representations to $l = \gcd(l_1, \dots, l_m)$ with $r \ge 1$.

Every declaration in this module is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `apartPoly`, `apartPoly_zero`, `apartPoly_succ`, `coeff_apartPoly_eq_zero_of_le`,
  `apartPoly_degree_lt`, `apartPoly_natDegree_le`, `X_pow_mul_phiF2_iterate`, `lemmaApart_all`,
  `lemmaApart`.
- `leapDenom1`, `leapDenom2`, `leapDenom1_ne_zero`, `leapDenom2_ne_zero`, `theoremSeriesFP2_poly`,
  `theoremSeriesFP2`.
- `dyadicIndicatorSeq`, `isBinary_dyadicIndicatorSeq`, `isLeapFixedPoint_zero_dyadicIndicatorSeq`,
  `not_isPolySeries_mul_phiF2_dyadicIndicatorSeq_of_pos`, `not_theoremSeriesFP2_rational_zero`.
- `remarkLink`, `remarkLink_leapFixedPoint`.
- `theoremRationalFunctions1_poly`, `theoremRationalFunctions1`,
  `theoremRationalFunctions2_poly`, `theoremRationalFunctions2`.

## Source correspondence

- `ACR_periodicity_arxiv.tex`:
  - `\label{LemmaApart}` (`\label{eqNextRows}`, lines 1256--1291): `apartPoly`,
    `X_pow_mul_phiF2_iterate`, `lemmaApart_all`, `lemmaApart`.
  - `\label{TheoremSeriesFP2}` (lines 1340--1350): `theoremSeriesFP2_poly`, `theoremSeriesFP2`,
    `not_theoremSeriesFP2_rational_zero`.
  - `\label{RemarkLink}` (lines 1357--1363): `remarkLink`, `remarkLink_leapFixedPoint`.
  - `\label{TheoremRationalFunctions1}` (lines 620--640, 1364--1375):
    `theoremRationalFunctions1_poly`, `theoremRationalFunctions1`.
  - `\label{TheoremRationalFunctions2}` (lines 642--662, 1377--1385):
    `theoremRationalFunctions2_poly`, `theoremRationalFunctions2`.

## Formalization notes

In `\label{TheoremSeriesFP2}` (lines 1340--1350), the cleared-denominator equation on lines
1329--1332 holds for all $l \ge 0$ (`theoremSeriesFP2_poly`), whereas dividing by
$(1 + X)^l + X^r$ or $X^r(1 + X)^l + 1$ at $l = 0$ fails: for $(l, r) = (0, 0)$ the denominator
vanishes in $\mathbb{F}_2[X]$, and for $l = 0$, $r \ge 1$ the denominator $1 + X^r$ represents only
ultimately periodic binary sequences, whereas every binary sequence (including non-periodic ones
such as `dyadicIndicatorSeq`) is a $0$-leap fixed point (`not_theoremSeriesFP2_rational_zero`).
Restricting the rational-function formulation to $l \ge 1$ (`theoremSeriesFP2`) yields the sharp
valid characterization; see `## Formalization Notes` in `Papers/arxiv_2307_11776/README.md`.
-/

public section

namespace Papers.arxiv_2307_11776

open Finset PaperLib
open scoped PowerSeries

local notation "AlgebraicGeometry.IsPolySeries" =>
  PaperLib.AlgebraicGeometry.TangentPositivity.IsPolySeries

/-! ### 1. Iterated Proth--Gilbreath Power-Series Formula (`LemmaApart`) -/

section ZMod2Helpers

private theorem poly_zmod2_neg_eq (P : Polynomial (ZMod 2)) : -P = P := by
  ext n
  simp

private theorem poly_zmod2_sub_eq_add (P Q : Polynomial (ZMod 2)) : P - Q = P + Q := by
  rw [sub_eq_add_neg, poly_zmod2_neg_eq]

private theorem poly_zmod2_add_self (P : Polynomial (ZMod 2)) : P + P = 0 := by
  have := poly_zmod2_sub_eq_add P P
  rw [sub_self] at this
  exact this.symm

private theorem ps_zmod2_neg_eq' (f : (ZMod 2)⟦X⟧) : -f = f := by
  ext n
  simp

private theorem ps_zmod2_sub_eq_add' (f g : (ZMod 2)⟦X⟧) : f - g = f + g := by
  rw [sub_eq_add_neg, ps_zmod2_neg_eq']

private theorem ps_zmod2_add_self' (f : (ZMod 2)⟦X⟧) : f + f = 0 := by
  have := ps_zmod2_sub_eq_add' f f
  rw [sub_self] at this
  exact this.symm

private theorem zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

end ZMod2Helpers

/-- The remainder polynomial $R_k(X) \in \mathbb{F}_2[X]$ of Lemma 3,
defined recursively by $R_0 = 0$ and $R_{k+1}(X) = d_0^{(k)} X^k + (1 + X) R_k(X)$. -/
noncomputable def apartPoly (u : ℕ → ℕ) : ℕ → Polynomial (ZMod 2)
  | 0 => 0
  | k + 1 =>
      Polynomial.C ((Nat.absDiffNextRow^[k] u) 0 : ZMod 2) * Polynomial.X ^ k +
        (1 + Polynomial.X) * apartPoly u k

@[simp, grind =]
theorem apartPoly_zero (u : ℕ → ℕ) : apartPoly u 0 = 0 := by rfl

@[simp, grind =]
theorem apartPoly_succ (u : ℕ → ℕ) (k : ℕ) :
    apartPoly u (k + 1) =
      Polynomial.C ((Nat.absDiffNextRow^[k] u) 0 : ZMod 2) * Polynomial.X ^ k +
        (1 + Polynomial.X) * apartPoly u k := by rfl

/-- Every coefficient of `apartPoly u k` at index `n ≥ k` vanishes. -/
theorem coeff_apartPoly_eq_zero_of_le (u : ℕ → ℕ) :
    ∀ {k n : ℕ}, k ≤ n → (apartPoly u k).coeff n = 0
  | 0, _, _ => by simp
  | k + 1, n, hkn => by
    rw [apartPoly_succ, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      ite_eq_right (by omega : ¬ n = k), mul_zero, zero_add]
    have hexpand : (1 + Polynomial.X) * apartPoly u k =
        apartPoly u k + Polynomial.X * apartPoly u k := by ring
    rw [hexpand, Polynomial.coeff_add]
    have h1 : (apartPoly u k).coeff n = 0 := coeff_apartPoly_eq_zero_of_le u (by omega)
    cases n with
    | zero => omega
    | succ m =>
      rw [h1, zero_add, Polynomial.coeff_X_mul]
      exact coeff_apartPoly_eq_zero_of_le u (by omega)

/-- The `WithBot ℕ` degree of `apartPoly u k` is strictly less than `k`. -/
theorem apartPoly_degree_lt (u : ℕ → ℕ) (k : ℕ) :
    (apartPoly u k).degree < (k : WithBot ℕ) := by
  by_cases h0 : apartPoly u k = 0
  · rw [h0, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe k
  · rw [Polynomial.degree_eq_natDegree h0, Nat.cast_lt]
    by_contra hge
    have hle : k ≤ (apartPoly u k).natDegree := by omega
    exact Polynomial.leadingCoeff_ne_zero.mpr h0 (coeff_apartPoly_eq_zero_of_le u hle)

/-- For `1 ≤ k`, the `natDegree` of `apartPoly u k` is at most `k - 1`. -/
theorem apartPoly_natDegree_le (u : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (apartPoly u k).natDegree ≤ k - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  exact coeff_apartPoly_eq_zero_of_le u (by omega)

/-- Cleared-denominator identity for `\label{eqNextRows}` in `(ZMod 2)⟦X⟧`:
$X^k \phi(\Psi^{[k]}(\balpha)) = (1 + X)^k \phi(\balpha) - R_k(X)$. -/
theorem X_pow_mul_phiF2_iterate (u : ℕ → ℕ) (k : ℕ) :
    PowerSeries.X ^ k * phiF2 (Nat.absDiffNextRow^[k] u) =
      (1 + PowerSeries.X) ^ k * phiF2 u - (apartPoly u k : (ZMod 2)⟦X⟧) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep : PowerSeries.X ^ (k + 1) * phiF2 (Nat.absDiffNextRow (Nat.absDiffNextRow^[k] u)) =
        PowerSeries.X ^ k *
          (PowerSeries.X * phiF2 (Nat.absDiffNextRow (Nat.absDiffNextRow^[k] u))) := by
      ring
    rw [hstep, X_mul_phiF2_absDiffNextRow]
    have hcomm : PowerSeries.X ^ k *
        ((1 + PowerSeries.X) * phiF2 (Nat.absDiffNextRow^[k] u) -
          PowerSeries.C ((Nat.absDiffNextRow^[k] u) 0 : ZMod 2)) =
        (1 + PowerSeries.X) * (PowerSeries.X ^ k * phiF2 (Nat.absDiffNextRow^[k] u)) -
          PowerSeries.C ((Nat.absDiffNextRow^[k] u) 0 : ZMod 2) * PowerSeries.X ^ k := by
      ring
    rw [hcomm, ih, apartPoly_succ]
    simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
      Polynomial.coe_X, Polynomial.coe_one]
    ring

/-- `\label{LemmaApart}` for all `k : ℕ`: there exists a unique polynomial `R : Polynomial (ZMod 2)`
of degree `< k` satisfying the iterated row power-series identity `\label{eqNextRows}`. -/
theorem lemmaApart_all (u : ℕ → ℕ) (k : ℕ) :
    ∃! R : Polynomial (ZMod 2),
      R.degree < (k : WithBot ℕ) ∧
        (phiF2 (Nat.absDiffNextRow^[k] u) : LaurentSeries (ZMod 2)) =
          (((1 + PowerSeries.X) ^ k * phiF2 u - (R : (ZMod 2)⟦X⟧) : (ZMod 2)⟦X⟧) :
            LaurentSeries (ZMod 2)) /
            (((PowerSeries.X ^ k : (ZMod 2)⟦X⟧)) : LaurentSeries (ZMod 2)) := by
  have hXk : (((PowerSeries.X ^ k : (ZMod 2)⟦X⟧)) : LaurentSeries (ZMod 2)) ≠ 0 := by
    rw [map_pow, HahnSeries.ofPowerSeries_X]
    exact pow_ne_zero k (HahnSeries.single_ne_zero one_ne_zero)
  refine ⟨apartPoly u k, ⟨apartPoly_degree_lt u k, ?_⟩, ?_⟩
  · rw [eq_div_iff hXk, mul_comm, ← map_mul, X_pow_mul_phiF2_iterate]
  · rintro R ⟨_, hR⟩
    rw [eq_div_iff hXk, mul_comm, ← map_mul] at hR
    have hps : PowerSeries.X ^ k * phiF2 (Nat.absDiffNextRow^[k] u) =
        (1 + PowerSeries.X) ^ k * phiF2 u - (R : (ZMod 2)⟦X⟧) :=
      HahnSeries.ofPowerSeries_injective hR
    rw [X_pow_mul_phiF2_iterate] at hps
    have hcoe : (R : (ZMod 2)⟦X⟧) = (apartPoly u k : (ZMod 2)⟦X⟧) := by
      linear_combination hps
    exact Polynomial.coe_inj.mp hcoe

/-- `\label{LemmaApart}` for `1 ≤ k`, stated with `R.natDegree ≤ k - 1`
matching $0 \le \deg(R(X)) \le k - 1$ in the compiled source. -/
theorem lemmaApart (u : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∃! R : Polynomial (ZMod 2),
      R.natDegree ≤ k - 1 ∧
        (phiF2 (Nat.absDiffNextRow^[k] u) : LaurentSeries (ZMod 2)) =
          (((1 + PowerSeries.X) ^ k * phiF2 u - (R : (ZMod 2)⟦X⟧) : (ZMod 2)⟦X⟧) :
            LaurentSeries (ZMod 2)) /
            (((PowerSeries.X ^ k : (ZMod 2)⟦X⟧)) : LaurentSeries (ZMod 2)) := by
  have hXk : (((PowerSeries.X ^ k : (ZMod 2)⟦X⟧)) : LaurentSeries (ZMod 2)) ≠ 0 := by
    rw [map_pow, HahnSeries.ofPowerSeries_X]
    exact pow_ne_zero k (HahnSeries.single_ne_zero one_ne_zero)
  refine ⟨apartPoly u k, ⟨apartPoly_natDegree_le u hk, ?_⟩, ?_⟩
  · rw [eq_div_iff hXk, mul_comm, ← map_mul, X_pow_mul_phiF2_iterate]
  · rintro R ⟨_, hR⟩
    rw [eq_div_iff hXk, mul_comm, ← map_mul] at hR
    have hps : PowerSeries.X ^ k * phiF2 (Nat.absDiffNextRow^[k] u) =
        (1 + PowerSeries.X) ^ k * phiF2 u - (R : (ZMod 2)⟦X⟧) :=
      HahnSeries.ofPowerSeries_injective hR
    rw [X_pow_mul_phiF2_iterate] at hps
    have hcoe : (R : (ZMod 2)⟦X⟧) = (apartPoly u k : (ZMod 2)⟦X⟧) := by
      linear_combination hps
    exact Polynomial.coe_inj.mp hcoe

/-! ### 2. Characterization of Leap Fixed Points (`TheoremSeriesFP2`) -/

/-- First denominator polynomial $(1 + X)^l + X^r \in \mathbb{F}_2[X]$ in Theorem 6. -/
noncomputable def leapDenom1 (l r : ℕ) : Polynomial (ZMod 2) :=
  (1 + Polynomial.X) ^ l + Polynomial.X ^ r

/-- Second denominator polynomial $X^r (1 + X)^l + 1 \in \mathbb{F}_2[X]$ in Theorem 6. -/
noncomputable def leapDenom2 (l r : ℕ) : Polynomial (ZMod 2) :=
  Polynomial.X ^ r * (1 + Polynomial.X) ^ l + 1

/-- Definitional unfolding of `leapDenom1`. -/
theorem leapDenom1_def (l r : ℕ) :
    leapDenom1 l r = (1 + Polynomial.X) ^ l + Polynomial.X ^ r := by rfl

/-- Definitional unfolding of `leapDenom2`. -/
theorem leapDenom2_def (l r : ℕ) :
    leapDenom2 l r = Polynomial.X ^ r * (1 + Polynomial.X) ^ l + 1 := by rfl

@[simp, grind =]
theorem coe_leapDenom1 (l r : ℕ) :
    (leapDenom1 l r : (ZMod 2)⟦X⟧) = (1 + PowerSeries.X) ^ l + PowerSeries.X ^ r := by
  simp [leapDenom1]

@[simp, grind =]
theorem coe_leapDenom2 (l r : ℕ) :
    (leapDenom2 l r : (ZMod 2)⟦X⟧) = PowerSeries.X ^ r * (1 + PowerSeries.X) ^ l + 1 := by
  simp [leapDenom2]

/-- Nonzeroness of `(1 + X)^l + X^r` in `(ZMod 2)[X]` whenever `1 ≤ l`. -/
theorem leapDenom1_ne_zero {l : ℕ} (hl : 1 ≤ l) (r : ℕ) : leapDenom1 l r ≠ 0 := by
  intro h0
  cases r with
  | zero =>
    have hmon1 : (Polynomial.X + (1 : Polynomial (ZMod 2))).Monic := by
      simpa using Polynomial.monic_X_add_C (1 : ZMod 2)
    have hmonic : ((Polynomial.X + (1 : Polynomial (ZMod 2))) ^ l).Monic := hmon1.pow l
    have hdeg1 : (Polynomial.X + (1 : Polynomial (ZMod 2))).natDegree = 1 := by
      simp
    have hdeg : ((Polynomial.X + (1 : Polynomial (ZMod 2))) ^ l).natDegree = l := by
      rw [hmon1.natDegree_pow l, hdeg1, mul_one]
    have hlead : ((Polynomial.X + (1 : Polynomial (ZMod 2))) ^ l).coeff l = 1 := by
      have hc := hmonic.leadingCoeff
      rwa [Polynomial.leadingCoeff, hdeg] at hc
    have hcoeff : (leapDenom1 l 0).coeff l = 1 := by
      dsimp only [leapDenom1]
      rw [add_comm (1 : Polynomial (ZMod 2)) Polynomial.X, pow_zero, Polynomial.coeff_add,
        hlead, Polynomial.coeff_one, ite_eq_right (by omega : ¬ l = 0), add_zero]
    rw [h0, Polynomial.coeff_zero] at hcoeff
    exact zero_ne_one hcoeff
  | succ s =>
    have hev := congrArg (Polynomial.eval 0) h0
    simp [leapDenom1] at hev

/-- Nonzeroness of `X^r * (1 + X)^l + 1` in `(ZMod 2)[X]` whenever `1 ≤ l`. -/
theorem leapDenom2_ne_zero {l : ℕ} (hl : 1 ≤ l) (r : ℕ) : leapDenom2 l r ≠ 0 := by
  cases r with
  | zero =>
    have heq : leapDenom2 l 0 = leapDenom1 l 0 := by
      simp [leapDenom1, leapDenom2]
    rw [heq]
    exact leapDenom1_ne_zero hl 0
  | succ s =>
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    simp [leapDenom2] at hev

/-- `\label{TheoremSeriesFP2}`, cleared-denominator form in `(ZMod 2)⟦X⟧` (holding for all
`l : ℕ`, including `l = 0`): a binary sequence `u` is an `l`-leap fixed point iff there exist
`r : ℕ` and `P : Polynomial (ZMod 2)` such that `((1 + X)^l + X^r) * phiF2 u = P` or
`(X^r * (1 + X)^l + 1) * phiF2 u = P`. -/
theorem theoremSeriesFP2_poly {l : ℕ} {u : ℕ → ℕ} (hu : IsBinary u) :
    IsLeapFixedPoint l u ↔
      ∃ (r : ℕ) (P : Polynomial (ZMod 2)),
        ((1 + PowerSeries.X) ^ l + PowerSeries.X ^ r) * phiF2 u = (P : (ZMod 2)⟦X⟧) ∨
          (PowerSeries.X ^ r * (1 + PowerSeries.X) ^ l + 1) * phiF2 u = (P : (ZMod 2)⟦X⟧) := by
  rcases Nat.eq_zero_or_pos l with rfl | _
  · refine ⟨fun _ ↦ ⟨0, 0, Or.inl ?_⟩, fun _ ↦ isLeapFixedPoint_zero u⟩
    simp [ps_zmod2_add_self']
  · rw [isLeapFixedPoint_iff, lemmaEquivalence_f2 (hu.absDiffNextRow_iterate l) hu]
    constructor
    · rintro ⟨s, Q, h | h⟩
      · refine ⟨l + s, apartPoly u l + Polynomial.X ^ l * Q, Or.inl ?_⟩
        have hx := congrArg (PowerSeries.X ^ l * ·) h
        rw [mul_sub, X_pow_mul_phiF2_iterate] at hx
        have hpow : PowerSeries.X ^ l * (PowerSeries.X ^ s * phiF2 u) =
            PowerSeries.X ^ (l + s) * phiF2 u := by ring
        rw [hpow] at hx
        have hx2 : ((1 + PowerSeries.X) ^ l - PowerSeries.X ^ (l + s)) * phiF2 u =
            (apartPoly u l : (ZMod 2)⟦X⟧) + PowerSeries.X ^ l * (Q : (ZMod 2)⟦X⟧) := by
          linear_combination hx
        rw [ps_zmod2_sub_eq_add'] at hx2
        rw [hx2, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
      · rcases le_or_gt s l with hsl | hls
        · refine ⟨l - s, apartPoly u l + Polynomial.X ^ (l - s) * Q, Or.inl ?_⟩
          have hx := congrArg (PowerSeries.X ^ (l - s) * ·) h
          rw [mul_sub] at hx
          have hpow : PowerSeries.X ^ (l - s) *
              (PowerSeries.X ^ s * phiF2 (Nat.absDiffNextRow^[l] u)) =
              PowerSeries.X ^ l * phiF2 (Nat.absDiffNextRow^[l] u) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hsl]
          rw [hpow, X_pow_mul_phiF2_iterate] at hx
          have hx2 : (PowerSeries.X ^ (l - s) - (1 + PowerSeries.X) ^ l) * phiF2 u =
              PowerSeries.X ^ (l - s) * (Q : (ZMod 2)⟦X⟧) - (apartPoly u l : (ZMod 2)⟦X⟧) := by
            linear_combination hx
          rw [ps_zmod2_sub_eq_add', add_comm (PowerSeries.X ^ (l - s)),
            ps_zmod2_sub_eq_add', add_comm _ (apartPoly u l : (ZMod 2)⟦X⟧)] at hx2
          rw [hx2, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
        · refine ⟨s - l, Q + Polynomial.X ^ (s - l) * apartPoly u l, Or.inr ?_⟩
          have hpow : PowerSeries.X ^ s * phiF2 (Nat.absDiffNextRow^[l] u) =
              PowerSeries.X ^ (s - l) * (PowerSeries.X ^ l * phiF2 (Nat.absDiffNextRow^[l] u)) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hls.le]
          rw [hpow, X_pow_mul_phiF2_iterate] at h
          have hx2 : (1 - PowerSeries.X ^ (s - l) * (1 + PowerSeries.X) ^ l) * phiF2 u =
              (Q : (ZMod 2)⟦X⟧) - PowerSeries.X ^ (s - l) * (apartPoly u l : (ZMod 2)⟦X⟧) := by
            linear_combination h
          rw [ps_zmod2_sub_eq_add', add_comm 1 _, ps_zmod2_sub_eq_add'] at hx2
          rw [hx2, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
    · rintro ⟨r, P, h | h⟩
      · rcases le_or_gt l r with hlr | hrl
        · have hXdiff : PowerSeries.X ^ l *
              (phiF2 (Nat.absDiffNextRow^[l] u) - PowerSeries.X ^ (r - l) * phiF2 u) =
              (P : (ZMod 2)⟦X⟧) - (apartPoly u l : (ZMod 2)⟦X⟧) := by
            rw [mul_sub, X_pow_mul_phiF2_iterate]
            have hpow : PowerSeries.X ^ l * (PowerSeries.X ^ (r - l) * phiF2 u) =
                PowerSeries.X ^ r * phiF2 u := by
              rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlr]
            rw [hpow]
            have hcalc : (1 + PowerSeries.X) ^ l * phiF2 u - (apartPoly u l : (ZMod 2)⟦X⟧) -
                PowerSeries.X ^ r * phiF2 u =
                ((1 + PowerSeries.X) ^ l - PowerSeries.X ^ r) * phiF2 u -
                  (apartPoly u l : (ZMod 2)⟦X⟧) := by ring
            rw [hcalc, ps_zmod2_sub_eq_add' ((1 + PowerSeries.X) ^ l), h]
          have hpoly : AlgebraicGeometry.IsPolySeries (PowerSeries.X ^ l *
              (phiF2 (Nat.absDiffNextRow^[l] u) - PowerSeries.X ^ (r - l) * phiF2 u)) := by
            rw [hXdiff]
            exact PaperLib.AlgebraicGeometry.TangentPositivity.isPolySeries_sub
              (isPolySeries_coe P) (isPolySeries_coe _)
          obtain ⟨Q, hQ⟩ :=
            isPolySeries_iff_exists_polynomial.mp (isPolySeries_of_X_pow_mul hpoly)
          exact ⟨r - l, Q, Or.inl hQ.symm⟩
        · have hXdiff : PowerSeries.X ^ r *
              (phiF2 u - PowerSeries.X ^ (l - r) * phiF2 (Nat.absDiffNextRow^[l] u)) =
              (P : (ZMod 2)⟦X⟧) + (apartPoly u l : (ZMod 2)⟦X⟧) := by
            rw [mul_sub]
            have hpow : PowerSeries.X ^ r *
                (PowerSeries.X ^ (l - r) * phiF2 (Nat.absDiffNextRow^[l] u)) =
                PowerSeries.X ^ l * phiF2 (Nat.absDiffNextRow^[l] u) := by
              rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hrl.le]
            rw [hpow, X_pow_mul_phiF2_iterate]
            have hcalc : PowerSeries.X ^ r * phiF2 u -
                ((1 + PowerSeries.X) ^ l * phiF2 u - (apartPoly u l : (ZMod 2)⟦X⟧)) =
                (PowerSeries.X ^ r - (1 + PowerSeries.X) ^ l) * phiF2 u +
                  (apartPoly u l : (ZMod 2)⟦X⟧) := by ring
            rw [hcalc, ps_zmod2_sub_eq_add' (PowerSeries.X ^ r), add_comm (PowerSeries.X ^ r), h]
          have hpoly : AlgebraicGeometry.IsPolySeries (PowerSeries.X ^ r *
              (phiF2 u - PowerSeries.X ^ (l - r) * phiF2 (Nat.absDiffNextRow^[l] u))) := by
            rw [hXdiff]
            exact PaperLib.AlgebraicGeometry.TangentPositivity.isPolySeries_add
              (isPolySeries_coe P) (isPolySeries_coe _)
          obtain ⟨Q, hQ⟩ :=
            isPolySeries_iff_exists_polynomial.mp (isPolySeries_of_X_pow_mul hpoly)
          exact ⟨l - r, Q, Or.inr hQ.symm⟩
      · refine ⟨l + r, P + Polynomial.X ^ r * apartPoly u l, Or.inr ?_⟩
        have hpow : PowerSeries.X ^ (l + r) * phiF2 (Nat.absDiffNextRow^[l] u) =
            PowerSeries.X ^ r * (PowerSeries.X ^ l * phiF2 (Nat.absDiffNextRow^[l] u)) := by ring
        rw [hpow, X_pow_mul_phiF2_iterate]
        have hcalc : phiF2 u -
            PowerSeries.X ^ r *
              ((1 + PowerSeries.X) ^ l * phiF2 u - (apartPoly u l : (ZMod 2)⟦X⟧)) =
            (1 - PowerSeries.X ^ r * (1 + PowerSeries.X) ^ l) * phiF2 u +
              PowerSeries.X ^ r * (apartPoly u l : (ZMod 2)⟦X⟧) := by ring
        rw [hcalc, ps_zmod2_sub_eq_add' 1, add_comm 1, h, Polynomial.coe_add, Polynomial.coe_mul,
          Polynomial.coe_pow, Polynomial.coe_X]

/-- `\label{TheoremSeriesFP2}`, rational-function form in `(ZMod 2)⸨X⸩` for `1 ≤ l`: a binary
sequence `u` is an `l`-leap fixed point iff there exist `r : ℕ` and `P : Polynomial (ZMod 2)` such
that $\phi(\balpha) = P(X) / ((1 + X)^l + X^r)$ or $\phi(\balpha) = P(X) / (X^r(1 + X)^l + 1)$. -/
theorem theoremSeriesFP2 {l : ℕ} (hl : 1 ≤ l) {u : ℕ → ℕ} (hu : IsBinary u) :
    IsLeapFixedPoint l u ↔
      ∃ (r : ℕ) (P : Polynomial (ZMod 2)),
        (phiF2 u : LaurentSeries (ZMod 2)) =
          ((P : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
            ((leapDenom1 l r : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ∨
        (phiF2 u : LaurentSeries (ZMod 2)) =
          ((P : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
            ((leapDenom2 l r : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) := by
  rw [theoremSeriesFP2_poly hu]
  refine exists₂_congr fun r P ↦ or_congr ?_ ?_
  · have hden_ne : ((leapDenom1 l r : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ≠ 0 := by
      intro h0
      have h1 : (leapDenom1 l r : (ZMod 2)⟦X⟧) = 0 :=
        HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm)
      exact leapDenom1_ne_zero hl r (Polynomial.coe_eq_zero_iff.mp h1)
    rw [eq_div_iff hden_ne, mul_comm, ← map_mul, coe_leapDenom1]
    exact HahnSeries.ofPowerSeries_injective.eq_iff.symm
  · have hden_ne : ((leapDenom2 l r : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ≠ 0 := by
      intro h0
      have h1 : (leapDenom2 l r : (ZMod 2)⟦X⟧) = 0 :=
        HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm)
      exact leapDenom2_ne_zero hl r (Polynomial.coe_eq_zero_iff.mp h1)
    rw [eq_div_iff hden_ne, mul_comm, ← map_mul, coe_leapDenom2]
    exact HahnSeries.ofPowerSeries_injective.eq_iff.symm

/-! ### 3. Boundary Counterexample at $l = 0$ for Rational-Function `TheoremSeriesFP2` -/

/-- The dyadic indicator binary sequence $u_n = \mathbf{1}_{\exists m,\, n = 2^m}$, which is
non-ultimately-periodic and serves as a boundary witness at $l = 0$ for `\label{TheoremSeriesFP2}`.
-/
def dyadicIndicatorSeq (n : ℕ) : ℕ :=
  if (List.range (n + 1)).any (fun m ↦ decide (n = 2 ^ m)) then 1 else 0

/-- Characterization of `dyadicIndicatorSeq n = 1` via unbounded dyadic powers. -/
theorem dyadicIndicatorSeq_eq_one_iff {n : ℕ} :
    dyadicIndicatorSeq n = 1 ↔ ∃ m : ℕ, n = 2 ^ m := by
  dsimp only [dyadicIndicatorSeq]
  by_cases h : (List.range (n + 1)).any (fun m ↦ decide (n = 2 ^ m)) = true
  · rw [h]
    obtain ⟨m, _, hm⟩ := List.any_eq_true.mp h
    exact ⟨fun _ ↦ ⟨m, decide_eq_true_eq.mp hm⟩, fun _ ↦ rfl⟩
  · have hfalse : (List.range (n + 1)).any (fun m ↦ decide (n = 2 ^ m)) = false :=
      Bool.eq_false_iff.mpr h
    rw [hfalse]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_ne_one, false_iff]
    rintro ⟨m, hm⟩
    apply h
    rw [List.any_eq_true]
    refine ⟨m, List.mem_range.mpr ?_, decide_eq_true_eq.mpr hm⟩
    have hlt : m < 2 ^ m := Nat.lt_two_pow_self
    omega

/-- `dyadicIndicatorSeq` is a binary sequence in $\mathcal{L}_2$. -/
theorem isBinary_dyadicIndicatorSeq : IsBinary dyadicIndicatorSeq :=
  isBinary_iff.mpr fun n ↦ by
    dsimp only [dyadicIndicatorSeq]
    split_ifs <;> omega

/-- `dyadicIndicatorSeq` is a `0`-leap fixed point (`IsLeapFixedPoint 0 dyadicIndicatorSeq`). -/
theorem isLeapFixedPoint_zero_dyadicIndicatorSeq : IsLeapFixedPoint 0 dyadicIndicatorSeq :=
  isLeapFixedPoint_zero dyadicIndicatorSeq

/-- For every `r ≥ 1`, `(1 + X^r) * phiF2 dyadicIndicatorSeq` is not a polynomial series because
the gaps between powers of `2` exceed `r`. -/
theorem not_isPolySeries_mul_phiF2_dyadicIndicatorSeq_of_pos {r : ℕ} (hr : 1 ≤ r) :
    ¬ AlgebraicGeometry.IsPolySeries ((1 + PowerSeries.X ^ r) * phiF2 dyadicIndicatorSeq) := by
  rintro ⟨N, hN⟩
  let m : ℕ := max N r + 1
  have hmN : N ≤ 2 ^ m := by
    have hlt : m < 2 ^ m := Nat.lt_two_pow_self
    omega
  have hmr : r < 2 ^ m := by
    have hlt : m < 2 ^ m := Nat.lt_two_pow_self
    omega
  have hc := hN (2 ^ m + r) (by omega)
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega),
    Nat.add_sub_cancel, coeff_phiF2, coeff_phiF2] at hc
  have hpow_yes : dyadicIndicatorSeq (2 ^ m) = 1 :=
    dyadicIndicatorSeq_eq_one_iff.mpr ⟨m, rfl⟩
  have hpow_no : dyadicIndicatorSeq (2 ^ m + r) = 0 := by
    rcases isBinary_dyadicIndicatorSeq.eq_zero_or_eq_one (2 ^ m + r) with h0 | h1
    · exact h0
    · exfalso
      obtain ⟨t, ht⟩ := dyadicIndicatorSeq_eq_one_iff.mp h1
      rcases le_or_gt t m with htm | hmt
      · have hle : 2 ^ t ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) htm
        omega
      · have hge : 2 ^ (m + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) hmt
        have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
        rw [h2] at hge
        omega
  rw [hpow_no, hpow_yes] at hc
  simp at hc

/-- Disproof of the literal $l = 0$ case of the rational-function statement in
`\label{TheoremSeriesFP2}`: `dyadicIndicatorSeq` is binary and a `0`-leap fixed point, yet no
`r : ℕ` and `P : Polynomial (ZMod 2)` represent `phiF2 dyadicIndicatorSeq` as
`P / ((1 + X)^0 + X^r)` or `P / (X^r(1 + X)^0 + 1)` in `LaurentSeries (ZMod 2)`. -/
theorem not_theoremSeriesFP2_rational_zero :
    IsBinary dyadicIndicatorSeq ∧
      IsLeapFixedPoint 0 dyadicIndicatorSeq ∧
      ¬ ∃ (r : ℕ) (P : Polynomial (ZMod 2)),
        (phiF2 dyadicIndicatorSeq : LaurentSeries (ZMod 2)) =
          ((P : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
            ((leapDenom1 0 r : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ∨
        (phiF2 dyadicIndicatorSeq : LaurentSeries (ZMod 2)) =
          ((P : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
            ((leapDenom2 0 r : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) := by
  refine ⟨isBinary_dyadicIndicatorSeq, isLeapFixedPoint_zero_dyadicIndicatorSeq, ?_⟩
  have hphi_ne : (phiF2 dyadicIndicatorSeq : LaurentSeries (ZMod 2)) ≠ 0 := by
    intro h0
    have hps : phiF2 dyadicIndicatorSeq = 0 :=
      HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm)
    have hc1 := congrArg (PowerSeries.coeff 1) hps
    have hd1 : dyadicIndicatorSeq 1 = 1 := dyadicIndicatorSeq_eq_one_iff.mpr ⟨0, rfl⟩
    rw [coeff_phiF2, hd1, map_zero] at hc1
    exact one_ne_zero hc1
  have hden_eq : ∀ r : ℕ, leapDenom2 0 r = leapDenom1 0 r := fun r ↦ by
    dsimp only [leapDenom1, leapDenom2]
    rw [pow_zero, mul_one, add_comm]
  rintro ⟨r, P, h | h⟩
  · cases r with
    | zero =>
      have hd0 : leapDenom1 0 0 = 0 := by
        dsimp only [leapDenom1]
        rw [pow_zero, pow_zero, poly_zmod2_add_self]
      rw [hd0, Polynomial.coe_zero, map_zero, div_zero] at h
      exact hphi_ne h
    | succ s =>
      have hden_ne : ((leapDenom1 0 (s + 1) : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ≠ 0 := by
        intro hz
        have h1 : (leapDenom1 0 (s + 1) : (ZMod 2)⟦X⟧) = 0 :=
          HahnSeries.ofPowerSeries_injective (hz.trans (map_zero _).symm)
        have hp := Polynomial.coe_eq_zero_iff.mp h1
        have hev := congrArg (Polynomial.eval 0) hp
        simp [leapDenom1] at hev
      rw [eq_div_iff hden_ne, mul_comm, ← map_mul] at h
      have hps := HahnSeries.ofPowerSeries_injective h
      rw [coe_leapDenom1, pow_zero] at hps
      exact not_isPolySeries_mul_phiF2_dyadicIndicatorSeq_of_pos (Nat.succ_pos s)
        (isPolySeries_iff_exists_polynomial.mpr ⟨P, hps.symm⟩)
  · rw [hden_eq] at h
    cases r with
    | zero =>
      have hd0 : leapDenom1 0 0 = 0 := by
        dsimp only [leapDenom1]
        rw [pow_zero, pow_zero, poly_zmod2_add_self]
      rw [hd0, Polynomial.coe_zero, map_zero, div_zero] at h
      exact hphi_ne h
    | succ s =>
      have hden_ne : ((leapDenom1 0 (s + 1) : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ≠ 0 := by
        intro hz
        have h1 : (leapDenom1 0 (s + 1) : (ZMod 2)⟦X⟧) = 0 :=
          HahnSeries.ofPowerSeries_injective (hz.trans (map_zero _).symm)
        have hp := Polynomial.coe_eq_zero_iff.mp h1
        have hev := congrArg (Polynomial.eval 0) hp
        simp [leapDenom1] at hev
      rw [eq_div_iff hden_ne, mul_comm, ← map_mul] at h
      have hps := HahnSeries.ofPowerSeries_injective h
      rw [coe_leapDenom1, pow_zero] at hps
      exact not_isPolySeries_mul_phiF2_dyadicIndicatorSeq_of_pos (Nat.succ_pos s)
        (isPolySeries_iff_exists_polynomial.mpr ⟨P, hps.symm⟩)

/-! ### 4. Quotient Orbit Periodicity (`RemarkLink`) and Rational Function Theorems -/

/-- `\label{RemarkLink}`: for any sequence `u : ℕ → ℕ` and `l : ℕ`, `(pgQuotOp^[l]) (pgQuotMk u) =
pgQuotMk u` iff the quotient orbit `n ↦ (pgQuotOp^[n]) (pgQuotMk u)` is periodic with period `l`.
-/
theorem remarkLink (l : ℕ) (u : ℕ → ℕ) :
    (pgQuotOp^[l]) (pgQuotMk u) = pgQuotMk u ↔
      Function.Periodic (fun n : ℕ ↦ (pgQuotOp^[n]) (pgQuotMk u)) l := by
  constructor
  · intro hl n
    dsimp only
    rw [Function.iterate_add_apply, hl]
  · intro hper
    simpa using hper 0

/-- `\label{RemarkLink}` phrased via `IsLeapFixedPoint`: `u` is an `l`-leap fixed point iff its
quotient orbit under `pgQuotOp` is periodic with period `l`. -/
theorem remarkLink_leapFixedPoint (l : ℕ) (u : ℕ → ℕ) :
    IsLeapFixedPoint l u ↔
      Function.Periodic (fun n : ℕ ↦ (pgQuotOp^[n]) (pgQuotMk u)) l := by
  rw [isLeapFixedPoint_iff_pgQuotOp_iterate, remarkLink]

private theorem factor_X_pow_of_ne_zero :
    ∀ p : Polynomial (ZMod 2), p ≠ 0 →
      ∃ (a : ℕ) (E : Polynomial (ZMod 2)), p = Polynomial.X ^ a * E ∧ E.coeff 0 = 1 := by
  intro p
  induction hdeg : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind d ih =>
    intro hp0
    by_cases hc0 : p.coeff 0 = 0
    · obtain ⟨q, rfl⟩ := Polynomial.X_dvd_iff.mpr hc0
      have hq0 : q ≠ 0 := fun hq ↦ hp0 (by simp [hq])
      have hqd : q.natDegree < d := by
        rw [← hdeg, Polynomial.natDegree_X_mul hq0]
        omega
      obtain ⟨a, E, rfl, hE⟩ := ih q.natDegree hqd q rfl hq0
      exact ⟨a + 1, E, by ring, hE⟩
    · exact ⟨0, p, by simp, zmod2_eq_one_of_ne_zero hc0⟩

private theorem isCoprime_of_coeff_zero_eq_one {E : Polynomial (ZMod 2)} (hE : E.coeff 0 = 1) :
    IsCoprime E Polynomial.X := by
  have hdiv : Polynomial.X ∣ (E - 1) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, hE]
    simp
  obtain ⟨B, hB⟩ := hdiv
  refine ⟨1, -B, ?_⟩
  calc 1 * E + -B * Polynomial.X
      = E - Polynomial.X * B := by ring
    _ = E - (E - 1) := by rw [← hB]
    _ = 1 := by ring

private theorem exists_pos_dvd_X_pow_add_one {E : Polynomial (ZMod 2)} (hE : E.coeff 0 = 1) :
    ∃ M : ℕ, 1 ≤ M ∧ E ∣ (Polynomial.X ^ M + 1) := by
  have hE0 : E ≠ 0 := fun h ↦ by simp [h] at hE
  have hMonic : E.Monic := by
    rw [Polynomial.Monic]
    exact zmod2_eq_one_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hE0)
  rcases Nat.eq_zero_or_pos E.natDegree with hd0 | hd_pos
  · have hE1 : E = 1 := Polynomial.eq_one_of_monic_natDegree_zero hMonic hd0
    subst hE1
    exact ⟨1, le_rfl, one_dvd _⟩
  · let g : ℕ → (Fin E.natDegree → ZMod 2) :=
      fun k i ↦ ((Polynomial.X ^ k) %ₘ E).coeff i.val
    obtain ⟨i, j, hij, hgi⟩ := Finite.exists_ne_map_eq_of_infinite g
    have hwlog : ∃ a b : ℕ, a < b ∧ g a = g b := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact ⟨i, j, hlt, hgi⟩
      · exact ⟨j, i, hgt, hgi.symm⟩
    obtain ⟨a, b, hab, hgab⟩ := hwlog
    have hE_ne_one : E ≠ 1 := by
      intro h1
      rw [h1, Polynomial.natDegree_one] at hd_pos
      omega
    have hmod_eq : (Polynomial.X ^ a) %ₘ E = (Polynomial.X ^ b) %ₘ E := by
      ext n
      by_cases hn : n < E.natDegree
      · exact congrFun hgab ⟨n, hn⟩
      · have hdeg_lt : ∀ k : ℕ, ((Polynomial.X ^ k) %ₘ E).natDegree < E.natDegree := fun k ↦
          Polynomial.natDegree_modByMonic_lt _ hMonic hE_ne_one
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg_lt a).trans_le (by omega)),
          Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg_lt b).trans_le (by omega))]
    have hdvd_diff : E ∣ (Polynomial.X ^ b - Polynomial.X ^ a) := by
      have ha := Polynomial.modByMonic_add_div (Polynomial.X ^ a) E
      have hb := Polynomial.modByMonic_add_div (Polynomial.X ^ b) E
      refine ⟨(Polynomial.X ^ b) /ₘ E - (Polynomial.X ^ a) /ₘ E, ?_⟩
      linear_combination -hb + ha - hmod_eq
    have hfac : (Polynomial.X ^ b - Polynomial.X ^ a : Polynomial (ZMod 2)) =
        Polynomial.X ^ a * (Polynomial.X ^ (b - a) + 1) := by
      rw [poly_zmod2_sub_eq_add, mul_add, mul_one, ← pow_add, Nat.add_sub_cancel' hab.le]
    rw [hfac] at hdvd_diff
    have hcop : IsCoprime E (Polynomial.X ^ a) := (isCoprime_of_coeff_zero_eq_one hE).pow_right
    exact ⟨b - a, by omega, hcop.dvd_of_dvd_mul_left hdvd_diff⟩

/-- Upgrade from `r = 0` to `r ≥ 1` at `1 ≤ l`: if `((1 + X)^l + 1) * f` is a polynomial series in
`(ZMod 2)⟦X⟧`, then `((1 + X)^l + X^r) * f` is also a polynomial series for some `1 ≤ r`. -/
private theorem exists_pos_exp_of_zero_exp {l : ℕ} (hl : 1 ≤ l) {f : (ZMod 2)⟦X⟧}
    {P₀ : Polynomial (ZMod 2)} (h0 : (leapDenom1 l 0 : (ZMod 2)⟦X⟧) * f = (P₀ : (ZMod 2)⟦X⟧)) :
    ∃ (r : ℕ) (P : Polynomial (ZMod 2)),
      1 ≤ r ∧ (leapDenom1 l r : (ZMod 2)⟦X⟧) * f = (P : (ZMod 2)⟦X⟧) := by
  obtain ⟨a, E, hfac, hE0⟩ := factor_X_pow_of_ne_zero (leapDenom1 l 0) (leapDenom1_ne_zero hl 0)
  have hEf_poly : AlgebraicGeometry.IsPolySeries ((E : (ZMod 2)⟦X⟧) * f) := by
    apply isPolySeries_of_X_pow_mul (k := a)
    refine isPolySeries_iff_exists_polynomial.mpr ⟨P₀, ?_⟩
    calc (P₀ : (ZMod 2)⟦X⟧)
        = (leapDenom1 l 0 : (ZMod 2)⟦X⟧) * f := h0.symm
      _ = ((Polynomial.X ^ a * E : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) * f := by rw [hfac]
      _ = PowerSeries.X ^ a * ((E : (ZMod 2)⟦X⟧) * f) := by
          simp [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, mul_assoc]
  obtain ⟨Q₀, hQ₀⟩ := isPolySeries_iff_exists_polynomial.mp hEf_poly
  obtain ⟨M, hM, hdvdM⟩ := exists_pos_dvd_X_pow_add_one hE0
  have hdvdD : E ∣ leapDenom1 l 0 := ⟨Polynomial.X ^ a, by rw [hfac, mul_comm]⟩
  have hsum_eq : leapDenom1 l 0 + (Polynomial.X ^ M + 1) = leapDenom1 l M := by
    dsimp only [leapDenom1]
    rw [pow_zero]
    calc ((1 + Polynomial.X) ^ l + 1) + (Polynomial.X ^ M + 1)
        = (1 + Polynomial.X) ^ l + Polynomial.X ^ M + (1 + 1) := by ring
      _ = (1 + Polynomial.X) ^ l + Polynomial.X ^ M := by rw [poly_zmod2_add_self, add_zero]
  obtain ⟨H, hH⟩ := hsum_eq ▸ dvd_add hdvdD hdvdM
  refine ⟨M, H * Q₀, hM, ?_⟩
  rw [hH, Polynomial.coe_mul, mul_comm (E : (ZMod 2)⟦X⟧), mul_assoc, ← hQ₀, Polynomial.coe_mul]

private noncomputable def seqOfPowerSeriesF2 (f : (ZMod 2)⟦X⟧) (n : ℕ) : ℕ :=
  (PowerSeries.coeff n f).val

private theorem isBinary_seqOfPowerSeriesF2 (f : (ZMod 2)⟦X⟧) :
    IsBinary (seqOfPowerSeriesF2 f) :=
  isBinary_iff.mpr fun n ↦ by
    have hlt : (PowerSeries.coeff n f).val < 2 := ZMod.val_lt (PowerSeries.coeff n f)
    dsimp only [seqOfPowerSeriesF2]
    omega

private theorem phiF2_seqOfPowerSeriesF2 (f : (ZMod 2)⟦X⟧) :
    phiF2 (seqOfPowerSeriesF2 f) = f := by
  ext n
  rw [coeff_phiF2]
  dsimp only [seqOfPowerSeriesF2]
  exact ZMod.natCast_zmod_val (PowerSeries.coeff n f)

/-- `\label{TheoremRationalFunctions1}`, cleared-denominator form in `(ZMod 2)⟦X⟧` (holding for all
`r : ℕ`, generalizing `1 ≤ r`): if `(1 + X + X^r) * f = P` or `(X^r * (1 + X) + 1) * f = P`, then
for every `1 ≤ l` there exist `1 ≤ r_l` and `P_l` with `((1 + X)^l + X^{r_l}) * f = P_l` or
`(X^{r_l} * (1 + X)^l + 1) * f = P_l`. -/
theorem theoremRationalFunctions1_poly (f : (ZMod 2)⟦X⟧) (r : ℕ)
    (P : Polynomial (ZMod 2))
    (hf : (1 + PowerSeries.X + PowerSeries.X ^ r) * f = (P : (ZMod 2)⟦X⟧) ∨
      (PowerSeries.X ^ r * (1 + PowerSeries.X) + 1) * f = (P : (ZMod 2)⟦X⟧))
    {l : ℕ} (hl : 1 ≤ l) :
    ∃ (r_l : ℕ) (P_l : Polynomial (ZMod 2)),
      1 ≤ r_l ∧
        (((1 + PowerSeries.X) ^ l + PowerSeries.X ^ r_l) * f = (P_l : (ZMod 2)⟦X⟧) ∨
          (PowerSeries.X ^ r_l * (1 + PowerSeries.X) ^ l + 1) * f = (P_l : (ZMod 2)⟦X⟧)) := by
  let u := seqOfPowerSeriesF2 f
  have hu : IsBinary u := isBinary_seqOfPowerSeriesF2 f
  have hphi : phiF2 u = f := phiF2_seqOfPowerSeriesF2 f
  have hfp : IsPGFixedPoint u := by
    rw [theoremSeriesFP_poly hu, hphi]
    exact ⟨r, P, hf⟩
  have hleap : IsLeapFixedPoint l u := hfp.isLeapFixedPoint l
  obtain ⟨r₀, P₀, h₀⟩ := (theoremSeriesFP2_poly hu).mp hleap
  rw [hphi] at h₀
  cases r₀ with
  | zero =>
    have hzero : (leapDenom1 l 0 : (ZMod 2)⟦X⟧) * f = (P₀ : (ZMod 2)⟦X⟧) := by
      rcases h₀ with h1 | h2
      · rwa [coe_leapDenom1]
      · rw [pow_zero, one_mul] at h2
        rwa [coe_leapDenom1, pow_zero]
    obtain ⟨r_l, P_l, hrl, hPl⟩ := exists_pos_exp_of_zero_exp hl hzero
    rw [coe_leapDenom1] at hPl
    exact ⟨r_l, P_l, hrl, Or.inl hPl⟩
  | succ s =>
    exact ⟨s + 1, P₀, Nat.succ_pos s, h₀⟩

/-- `\label{TheoremRationalFunctions1}` (Theorem 3, rational-function form in `(ZMod 2)⸨X⸩`,
holding for all `r : ℕ`, generalizing `r ≥ 1`): if $f(X) = P(X) / (1 + X + X^r)$ or
$f(X) = P(X) / (X^r(1 + X) + 1)$, then for any $l \ge 1$ there exist $P_l(X) \in \mathbb{F}_2[X]$
and $r_l \ge 1$ such that $f(X) = P_l(X) / ((1 + X)^l + X^{r_l})$ or
$f(X) = P_l(X) / (X^{r_l}(1 + X)^l + 1)$. -/
theorem theoremRationalFunctions1 (f : (ZMod 2)⟦X⟧) (r : ℕ)
    (P : Polynomial (ZMod 2))
    (hf : (f : LaurentSeries (ZMod 2)) =
        ((P : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
          (((1 + Polynomial.X + Polynomial.X ^ r : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
            LaurentSeries (ZMod 2)) ∨
      (f : LaurentSeries (ZMod 2)) =
        ((P : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
          (((Polynomial.X ^ r * (1 + Polynomial.X) + 1 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
            LaurentSeries (ZMod 2)))
    {l : ℕ} (hl : 1 ≤ l) :
    ∃ (r_l : ℕ) (P_l : Polynomial (ZMod 2)),
      1 ≤ r_l ∧
        ((f : LaurentSeries (ZMod 2)) =
            ((P_l : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
              ((leapDenom1 l r_l : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ∨
          (f : LaurentSeries (ZMod 2)) =
            ((P_l : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
              ((leapDenom2 l r_l : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2))) := by
  let u := seqOfPowerSeriesF2 f
  have hu : IsBinary u := isBinary_seqOfPowerSeriesF2 f
  have hphi : phiF2 u = f := phiF2_seqOfPowerSeriesF2 f
  have hfp : IsPGFixedPoint u := by
    rw [theoremSeriesFP hu, hphi]
    exact ⟨r, P, hf⟩
  have hleap : IsLeapFixedPoint l u := hfp.isLeapFixedPoint l
  obtain ⟨r₁, P₁, h₁⟩ := (theoremSeriesFP2_poly hu).mp hleap
  rw [hphi] at h₁
  have hpos : ∃ (r_l : ℕ) (P_l : Polynomial (ZMod 2)),
      1 ≤ r_l ∧
        ((leapDenom1 l r_l : (ZMod 2)⟦X⟧) * f = (P_l : (ZMod 2)⟦X⟧) ∨
          (leapDenom2 l r_l : (ZMod 2)⟦X⟧) * f = (P_l : (ZMod 2)⟦X⟧)) := by
    cases r₁ with
    | zero =>
      have hzero : (leapDenom1 l 0 : (ZMod 2)⟦X⟧) * f = (P₁ : (ZMod 2)⟦X⟧) := by
        rcases h₁ with ha | hb
        · rwa [coe_leapDenom1]
        · rw [pow_zero, one_mul] at hb
          rwa [coe_leapDenom1, pow_zero]
      obtain ⟨r_l, P_l, hrl, hPl⟩ := exists_pos_exp_of_zero_exp hl hzero
      exact ⟨r_l, P_l, hrl, Or.inl hPl⟩
    | succ s =>
      rw [← coe_leapDenom1, ← coe_leapDenom2] at h₁
      exact ⟨s + 1, P₁, Nat.succ_pos s, h₁⟩
  obtain ⟨r_l, P_l, hrl, hPl | hPl⟩ := hpos
  · refine ⟨r_l, P_l, hrl, Or.inl ?_⟩
    have hden_ne : ((leapDenom1 l r_l : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ≠ 0 := by
      intro hz
      have h2 := HahnSeries.ofPowerSeries_injective (hz.trans (map_zero _).symm)
      exact leapDenom1_ne_zero hl r_l (Polynomial.coe_eq_zero_iff.mp h2)
    rw [eq_div_iff hden_ne, mul_comm, ← map_mul, hPl]
  · refine ⟨r_l, P_l, hrl, Or.inr ?_⟩
    have hden_ne : ((leapDenom2 l r_l : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ≠ 0 := by
      intro hz
      have h2 := HahnSeries.ofPowerSeries_injective (hz.trans (map_zero _).symm)
      exact leapDenom2_ne_zero hl r_l (Polynomial.coe_eq_zero_iff.mp h2)
    rw [eq_div_iff hden_ne, mul_comm, ← map_mul, hPl]

private theorem isLeapFixedPoint_finset_gcd {ι : Type*} (s : Finset ι) (l_seq : ι → ℕ)
    {u : ℕ → ℕ} (h : ∀ j ∈ s, IsLeapFixedPoint (l_seq j) u) :
    IsLeapFixedPoint (s.gcd l_seq) u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.gcd_empty]
    exact isLeapFixedPoint_zero u
  | insert a s _ ih =>
    rw [Finset.gcd_insert]
    have ha_fp : IsLeapFixedPoint (l_seq a) u := h a (Finset.mem_insert_self a s)
    have hs_fp : IsLeapFixedPoint (s.gcd l_seq) u :=
      ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    have hgcd_eq : GCDMonoid.gcd (l_seq a) (s.gcd l_seq) = Nat.gcd (l_seq a) (s.gcd l_seq) := rfl
    rw [hgcd_eq]
    exact isLeapFixedPoint_gcd ha_fp hs_fp

/-- `\label{TheoremRationalFunctions2}`, cleared-denominator form in `(ZMod 2)⟦X⟧` (holding for any
`r_seq : Fin m → ℕ`, generalizing `1 ≤ r_seq j`): if `m ≥ 1` and `f` admits `(l_j, r_j)`
representations with `1 ≤ l_j` for all `j : Fin m`, then for `l = Finset.univ.gcd l_seq` there
exist `1 ≤ r` and `P` representing `f` at leap `l`. -/
theorem theoremRationalFunctions2_poly (f : (ZMod 2)⟦X⟧) {m : ℕ} (hm : 1 ≤ m)
    (P_seq : Fin m → Polynomial (ZMod 2)) (r_seq l_seq : Fin m → ℕ)
    (hl : ∀ j : Fin m, 1 ≤ l_seq j)
    (hf : ∀ j : Fin m,
      ((1 + PowerSeries.X) ^ l_seq j + PowerSeries.X ^ r_seq j) * f = (P_seq j : (ZMod 2)⟦X⟧) ∨
        (PowerSeries.X ^ r_seq j * (1 + PowerSeries.X) ^ l_seq j + 1) * f =
          (P_seq j : (ZMod 2)⟦X⟧)) :
    let l : ℕ := Finset.univ.gcd l_seq
    ∃ (r : ℕ) (P : Polynomial (ZMod 2)),
      1 ≤ r ∧
        (((1 + PowerSeries.X) ^ l + PowerSeries.X ^ r) * f = (P : (ZMod 2)⟦X⟧) ∨
          (PowerSeries.X ^ r * (1 + PowerSeries.X) ^ l + 1) * f = (P : (ZMod 2)⟦X⟧)) := by
  intro l
  let u := seqOfPowerSeriesF2 f
  have hu : IsBinary u := isBinary_seqOfPowerSeriesF2 f
  have hphi : phiF2 u = f := phiF2_seqOfPowerSeriesF2 f
  have hj_fp : ∀ j ∈ (Finset.univ : Finset (Fin m)), IsLeapFixedPoint (l_seq j) u := by
    intro j _
    rw [theoremSeriesFP2_poly hu, hphi]
    exact ⟨r_seq j, P_seq j, hf j⟩
  have hleap : IsLeapFixedPoint l u := isLeapFixedPoint_finset_gcd Finset.univ l_seq hj_fp
  have hl_pos : 1 ≤ l := by
    have hne : l ≠ 0 := by
      dsimp only [l]
      rw [ne_eq, Finset.gcd_eq_zero_iff]
      intro hall
      have h0 := hall ⟨0, hm⟩ (Finset.mem_univ _)
      have hpos := hl ⟨0, hm⟩
      omega
    omega
  obtain ⟨r₀, P₀, h₀⟩ := (theoremSeriesFP2_poly hu).mp hleap
  rw [hphi] at h₀
  cases r₀ with
  | zero =>
    have hzero : (leapDenom1 l 0 : (ZMod 2)⟦X⟧) * f = (P₀ : (ZMod 2)⟦X⟧) := by
      rcases h₀ with ha | hb
      · rwa [coe_leapDenom1]
      · rw [pow_zero, one_mul] at hb
        rwa [coe_leapDenom1, pow_zero]
    obtain ⟨r, P, hr_pos, hP⟩ := exists_pos_exp_of_zero_exp hl_pos hzero
    rw [coe_leapDenom1] at hP
    exact ⟨r, P, hr_pos, Or.inl hP⟩
  | succ s =>
    exact ⟨s + 1, P₀, Nat.succ_pos s, h₀⟩

/-- `\label{TheoremRationalFunctions2}` (Theorem 4, rational-function form in `(ZMod 2)⸨X⸩`,
holding for any `r_seq : Fin m → ℕ`, generalizing `r_j ≥ 1`): if $m \ge 1$ and for each
$j \in \{0, \dots, m - 1\}$ ($l_j \ge 1$) we have
$f(X) = P_j(X) / ((1 + X)^{l_j} + X^{r_j})$ or $f(X) = P_j(X) / (X^{r_j}(1 + X)^{l_j} + 1)$, then
with $l = \gcd(l_1, \dots, l_m)$ there exist $P(X) \in \mathbb{F}_2[X]$ and $r \ge 1$ such that
$f(X) = P(X) / ((1 + X)^l + X^r)$ or $f(X) = P(X) / (X^r(1 + X)^l + 1)$. -/
theorem theoremRationalFunctions2 (f : (ZMod 2)⟦X⟧) {m : ℕ} (hm : 1 ≤ m)
    (P_seq : Fin m → Polynomial (ZMod 2)) (r_seq l_seq : Fin m → ℕ)
    (hl : ∀ j : Fin m, 1 ≤ l_seq j)
    (hf : ∀ j : Fin m,
      (f : LaurentSeries (ZMod 2)) =
          ((P_seq j : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
            ((leapDenom1 (l_seq j) (r_seq j) : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ∨
        (f : LaurentSeries (ZMod 2)) =
          ((P_seq j : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
            ((leapDenom2 (l_seq j) (r_seq j) : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2))) :
    let l : ℕ := Finset.univ.gcd l_seq
    ∃ (r : ℕ) (P : Polynomial (ZMod 2)),
      1 ≤ r ∧
        ((f : LaurentSeries (ZMod 2)) =
            ((P : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
              ((leapDenom1 l r : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ∨
          (f : LaurentSeries (ZMod 2)) =
            ((P : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
              ((leapDenom2 l r : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2))) := by
  intro l
  have hl_pos : 1 ≤ l := by
    have hne : l ≠ 0 := by
      dsimp only [l]
      rw [ne_eq, Finset.gcd_eq_zero_iff]
      intro hall
      have h0 := hall ⟨0, hm⟩ (Finset.mem_univ _)
      have hpos := hl ⟨0, hm⟩
      omega
    omega
  have hf_poly : ∀ j : Fin m,
      ((1 + PowerSeries.X) ^ l_seq j + PowerSeries.X ^ r_seq j) * f = (P_seq j : (ZMod 2)⟦X⟧) ∨
        (PowerSeries.X ^ r_seq j * (1 + PowerSeries.X) ^ l_seq j + 1) * f =
          (P_seq j : (ZMod 2)⟦X⟧) := by
    intro j
    rcases hf j with h1 | h2
    · left
      have hden_ne :
          ((leapDenom1 (l_seq j) (r_seq j) : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ≠ 0 := by
        intro hz
        have h3 := HahnSeries.ofPowerSeries_injective (hz.trans (map_zero _).symm)
        exact leapDenom1_ne_zero (hl j) (r_seq j) (Polynomial.coe_eq_zero_iff.mp h3)
      rw [eq_div_iff hden_ne, mul_comm, ← map_mul, coe_leapDenom1] at h1
      exact HahnSeries.ofPowerSeries_injective h1
    · right
      have hden_ne :
          ((leapDenom2 (l_seq j) (r_seq j) : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ≠ 0 := by
        intro hz
        have h3 := HahnSeries.ofPowerSeries_injective (hz.trans (map_zero _).symm)
        exact leapDenom2_ne_zero (hl j) (r_seq j) (Polynomial.coe_eq_zero_iff.mp h3)
      rw [eq_div_iff hden_ne, mul_comm, ← map_mul, coe_leapDenom2] at h2
      exact HahnSeries.ofPowerSeries_injective h2
  obtain ⟨r, P, hr_pos, hP | hP⟩ := theoremRationalFunctions2_poly f hm P_seq r_seq l_seq hl
      hf_poly
  · refine ⟨r, P, hr_pos, Or.inl ?_⟩
    have hden_ne : ((leapDenom1 l r : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ≠ 0 := by
      intro hz
      have h3 := HahnSeries.ofPowerSeries_injective (hz.trans (map_zero _).symm)
      exact leapDenom1_ne_zero hl_pos r (Polynomial.coe_eq_zero_iff.mp h3)
    rw [eq_div_iff hden_ne, mul_comm, ← map_mul, coe_leapDenom1, hP]
  · refine ⟨r, P, hr_pos, Or.inr ?_⟩
    have hden_ne : ((leapDenom2 l r : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ≠ 0 := by
      intro hz
      have h3 := HahnSeries.ofPowerSeries_injective (hz.trans (map_zero _).symm)
      exact leapDenom2_ne_zero hl_pos r (Polynomial.coe_eq_zero_iff.mp h3)
    rw [eq_div_iff hden_ne, mul_comm, ← map_mul, coe_leapDenom2, hP]

end Papers.arxiv_2307_11776
