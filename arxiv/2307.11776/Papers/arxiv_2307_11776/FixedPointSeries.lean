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

public import Papers.arxiv_2307_11776.Defs
public import PaperLib.AlgebraicGeometry.TangentPositivity.GradedTrace
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Formal Power Series and Fixed-Point Rational Characterization

This module formalizes the formal-power-series framework and fixed-point characterization from
Sections 3.1--3.2 of Raghavendra N. Bhat, Cristian Cobeli, and Alexandru Zaharescu, *On
Quasi-Periodicity in Proth-Gilbreath Triangles* (`arXiv:2307.11776v1`,
`ACR_periodicity_arxiv.tex`):

1. **Power series representation and Proth--Gilbreath operator formula**: `phiInt`, `phiF2`,
   `phiZMod2`, polynomial-series bridge over `AlgebraicGeometry.IsPolySeries` (from
   `PaperLib.AlgebraicGeometry.TangentPositivity.GradedTrace`), and `\label{eqPGoperator}` both
   in `(ZMod 2)⟦X⟧` and in `LaurentSeries (ZMod 2)`.
2. **Power-series equivalence and fixed-point theorem**: equivalence of `PiNat.ShiftTailEquiv` with
   polynomial difference up to $X^r$, characterization of fixed points of $\widehat{\Psi}$ on
   $\mathcal{L}_2$ via rational functions $P(X) / (1 + X + X^r)$ and $P(X) / (X^r(1 + X) + 1)$,
   and the negative-exponent hinge identity of Remark 1.

Every declaration in this module is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `phiInt`, `coeff_phiInt`, `phiInt_injective`.
- `phiZMod2`, `coeff_phiZMod2`, `phiZMod2_injective`.
- `phiF2`, `coeff_phiF2`, `IsBinary.eq_of_phiF2_eq`.
- `isPolySeries_iff_exists_polynomial`, `isPolySeries_coe`, `isPolySeries_one`, `isPolySeries_C`,
  `isPolySeries_X`, `isPolySeries_neg`, `isPolySeries_mul`, `isPolySeries_of_X_pow_mul`,
  `isPolySeries_of_X_mul`.
- `X_mul_phiF2_absDiffNextRow`, `coe_phiF2_absDiffNextRow`.
- `lemmaEquivalence_int`, `lemmaEquivalence_f2`.
- `one_add_X_add_X_pow_poly_ne_zero`, `X_pow_mul_one_add_X_add_one_poly_ne_zero`,
  `theoremSeriesFP_poly`, `theoremSeriesFP`, `remarkTh2_hinge`, `theoremSeriesFP_of_zpow`.

## Source correspondence

- `ACR_periodicity_arxiv.tex`:
  - Section 3.1 (`\label{SubsectionEquivalenceClasses}`, lines 934--971): `phiInt`, `phiF2`,
    `X_mul_phiF2_absDiffNextRow`, `coe_phiF2_absDiffNextRow`.
  - `\label{LemmaEquivalence}` (`\label{eqTwoWays}`, lines 984--1017): `lemmaEquivalence_int`,
    `lemmaEquivalence_f2`.
  - `\label{TheoremSeriesFP}` (`\label{eqTheorem2}`, lines 597--614, 1025--1061):
    `theoremSeriesFP_poly`, `theoremSeriesFP`.
  - `\label{RemarkTh2}` (lines 1063--1078): `remarkTh2_hinge`, `theoremSeriesFP_of_zpow`.

## Formalization notes

None for the results in this module (`TheoremSeriesFP` and `RemarkTh2` hold unconditionally for
all `r : ℕ`, with `1 + X + X^0 = X` handled inside the Laurent series field `(ZMod 2)⸨X⸩` and
equivalently via cleared denominators in `(ZMod 2)⟦X⟧`).
-/

public section

namespace Papers.arxiv_2307_11776

open Finset PaperLib
open scoped PowerSeries

local notation "AlgebraicGeometry.IsPolySeries" =>
  PaperLib.AlgebraicGeometry.TangentPositivity.IsPolySeries

/-! ### 1. Formal Power Series and the Proth--Gilbreath Operator Formula -/

section ZMod2Helpers

private theorem ps_zmod2_neg_eq (f : (ZMod 2)⟦X⟧) : -f = f := by
  ext n
  simp

private theorem ps_zmod2_sub_eq_add (f g : (ZMod 2)⟦X⟧) : f - g = f + g := by
  rw [sub_eq_add_neg, ps_zmod2_neg_eq]

private theorem ps_zmod2_add_self (f : (ZMod 2)⟦X⟧) : f + f = 0 := by
  have := ps_zmod2_sub_eq_add f f
  rw [sub_self] at this
  exact this.symm

end ZMod2Helpers

/-- Formal power series $\phi(\ba) = \sum_{k \ge 0} a_k X^k \in \mathbb{Z}[[X]]$ associated with an
integer sequence `u : ℕ → ℕ`. -/
noncomputable def phiInt (u : ℕ → ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun k ↦ (u k : ℤ)

/-- Coefficient `k` of `phiInt u` equals `(u k : ℤ)`. -/
@[simp, grind =]
theorem coeff_phiInt (u : ℕ → ℕ) (k : ℕ) : PowerSeries.coeff k (phiInt u) = (u k : ℤ) := by
  rw [phiInt, PowerSeries.coeff_mk]

/-- `phiInt` is injective on `ℕ → ℕ`. -/
theorem phiInt_injective : Function.Injective phiInt := by
  intro u v huv
  ext k
  have hk := congrArg (PowerSeries.coeff k) huv
  simp only [coeff_phiInt] at hk
  exact_mod_cast hk

/-- Formal power series in `(ZMod 2)⟦X⟧` associated with a `ZMod 2`-valued sequence. -/
noncomputable def phiZMod2 (f : ℕ → ZMod 2) : (ZMod 2)⟦X⟧ :=
  PowerSeries.mk f

/-- Coefficient `k` of `phiZMod2 f` equals `f k`. -/
@[simp, grind =]
theorem coeff_phiZMod2 (f : ℕ → ZMod 2) (k : ℕ) : PowerSeries.coeff k (phiZMod2 f) = f k := by
  rw [phiZMod2, PowerSeries.coeff_mk]

/-- `phiZMod2` is injective on `ℕ → ZMod 2`. -/
theorem phiZMod2_injective : Function.Injective phiZMod2 := by
  intro f g hfg
  ext k
  have hk := congrArg (PowerSeries.coeff k) hfg
  simpa only [coeff_phiZMod2] using hk

/-- Formal power series $\phi(\ba) \in \mathbb{F}_2[[X]]$ associated with `u : ℕ → ℕ` via
coefficient reduction modulo `2`. -/
noncomputable def phiF2 (u : ℕ → ℕ) : (ZMod 2)⟦X⟧ :=
  phiZMod2 fun k ↦ (u k : ZMod 2)

/-- Coefficient `k` of `phiF2 u` equals `(u k : ZMod 2)`. -/
@[simp, grind =]
theorem coeff_phiF2 (u : ℕ → ℕ) (k : ℕ) : PowerSeries.coeff k (phiF2 u) = (u k : ZMod 2) := by
  rw [phiF2, coeff_phiZMod2]

/-- Two binary sequences with equal `phiF2` power series coincide pointwise. -/
theorem IsBinary.eq_of_phiF2_eq {u v : ℕ → ℕ} (hu : IsBinary u) (hv : IsBinary v)
    (h : phiF2 u = phiF2 v) : u = v := by
  ext k
  have hk := congrArg (PowerSeries.coeff k) h
  simp only [coeff_phiF2] at hk
  exact hu.eq_of_cast_zmod2_eq hv hk

/-- An eventually-zero power series `f : R⟦X⟧` (`AlgebraicGeometry.IsPolySeries f`) lies in the
image of `Polynomial R` (and conversely). -/
theorem isPolySeries_iff_exists_polynomial {R : Type*} [Semiring R] {f : R⟦X⟧} :
    AlgebraicGeometry.IsPolySeries f ↔ ∃ P : Polynomial R, (P : R⟦X⟧) = f := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨∑ i ∈ Finset.range N, Polynomial.monomial i (PowerSeries.coeff i f), ?_⟩
    ext n
    rw [Polynomial.coeff_coe, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases hn : n < N
    · rw [Finset.sum_eq_single n]
      · simp
      · intro i _ hin
        simp [hin]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hn) hnot
    · have hge : N ≤ n := by omega
      rw [hN n hge]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hiN : i < N := Finset.mem_range.mp hi
      have hne : i ≠ n := by omega
      simp [hne]
  · rintro ⟨P, rfl⟩
    refine ⟨P.natDegree + 1, fun n hn ↦ ?_⟩
    rw [Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Every coerced polynomial `P : R[X]` satisfies `AlgebraicGeometry.IsPolySeries`. -/
theorem isPolySeries_coe {R : Type*} [Semiring R] (P : Polynomial R) :
    AlgebraicGeometry.IsPolySeries (P : R⟦X⟧) :=
  isPolySeries_iff_exists_polynomial.mpr ⟨P, rfl⟩

/-- `1` is a polynomial series. -/
theorem isPolySeries_one {R : Type*} [Semiring R] :
    AlgebraicGeometry.IsPolySeries (1 : R⟦X⟧) := by
  simpa only [Polynomial.coe_one] using isPolySeries_coe (1 : Polynomial R)

/-- `PowerSeries.C r` is a polynomial series. -/
theorem isPolySeries_C {R : Type*} [Semiring R] (r : R) :
    AlgebraicGeometry.IsPolySeries (PowerSeries.C r) := by
  simpa only [Polynomial.coe_C] using isPolySeries_coe (Polynomial.C r)

/-- `PowerSeries.X` is a polynomial series. -/
theorem isPolySeries_X {R : Type*} [Semiring R] :
    AlgebraicGeometry.IsPolySeries (PowerSeries.X : R⟦X⟧) := by
  simpa only [Polynomial.coe_X] using isPolySeries_coe (Polynomial.X : Polynomial R)

/-- `AlgebraicGeometry.IsPolySeries` is closed under negation. -/
theorem isPolySeries_neg {R : Type*} [Ring R] {f : R⟦X⟧}
    (hf : AlgebraicGeometry.IsPolySeries f) : AlgebraicGeometry.IsPolySeries (-f) := by
  simpa only [zero_sub] using
    PaperLib.AlgebraicGeometry.TangentPositivity.isPolySeries_sub
      PaperLib.AlgebraicGeometry.TangentPositivity.isPolySeries_zero hf

/-- `AlgebraicGeometry.IsPolySeries` is closed under multiplication. -/
theorem isPolySeries_mul {R : Type*} [Semiring R] {f g : R⟦X⟧}
    (hf : AlgebraicGeometry.IsPolySeries f) (hg : AlgebraicGeometry.IsPolySeries g) :
    AlgebraicGeometry.IsPolySeries (f * g) := by
  obtain ⟨P, rfl⟩ := isPolySeries_iff_exists_polynomial.mp hf
  obtain ⟨Q, rfl⟩ := isPolySeries_iff_exists_polynomial.mp hg
  rw [← Polynomial.coe_mul]
  exact isPolySeries_coe (P * Q)

/-- If `PowerSeries.X ^ k * f` is a polynomial series, then `f` itself is a polynomial series. -/
theorem isPolySeries_of_X_pow_mul {R : Type*} [Semiring R] {k : ℕ} {f : R⟦X⟧}
    (h : AlgebraicGeometry.IsPolySeries (PowerSeries.X ^ k * f)) :
    AlgebraicGeometry.IsPolySeries f := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := hN (n + k) (by omega)
  simp only [PowerSeries.coeff_X_pow_mul', le_add_iff_nonneg_left, zero_le, ↓reduceIte,
    Nat.add_sub_cancel] at h1
  exact h1

/-- If `PowerSeries.X * f` is a polynomial series, then `f` itself is a polynomial series. -/
theorem isPolySeries_of_X_mul {R : Type*} [Semiring R] {f : R⟦X⟧}
    (h : AlgebraicGeometry.IsPolySeries (PowerSeries.X * f)) :
    AlgebraicGeometry.IsPolySeries f := by
  apply isPolySeries_of_X_pow_mul (k := 1)
  simpa only [pow_one] using h

/-- Equation `\label{eqPGoperator}` in `(ZMod 2)⟦X⟧`:
$X \cdot \phi(\Psi(\balpha)) = (1 + X)\phi(\balpha) - \alpha_0$. -/
theorem X_mul_phiF2_absDiffNextRow (u : ℕ → ℕ) :
    PowerSeries.X * phiF2 (Nat.absDiffNextRow u) =
      (1 + PowerSeries.X) * phiF2 u - PowerSeries.C (u 0 : ZMod 2) := by
  ext n
  have hX0 : ∀ g : (ZMod 2)⟦X⟧, PowerSeries.coeff 0 (PowerSeries.X * g) = 0 := fun g ↦ by
    simp
  have hXs : ∀ (g : (ZMod 2)⟦X⟧) (m : ℕ),
      PowerSeries.coeff (m + 1) (PowerSeries.X * g) = PowerSeries.coeff m g := fun g m ↦ by
    simp
  cases n with
  | zero =>
    rw [hX0, map_sub, add_mul, one_mul, map_add, hX0, add_zero, coeff_phiF2,
      PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C, sub_self]
  | succ n =>
    have hmod := Nat.absDiffEntry_cast_zmod2 u 1 n
    simp only [Nat.absDiffZMod2_succ, Nat.absDiffZMod2_zero] at hmod
    rw [hXs, map_sub, add_mul, one_mul, map_add, hXs, PowerSeries.coeff_C, coeff_phiF2,
      coeff_phiF2, coeff_phiF2]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero]
    rw [show (Nat.absDiffNextRow u n : ZMod 2) = (Nat.absDiffEntry u 1 n : ZMod 2) by
        simp only [Nat.absDiffNextRow_apply, Nat.absDiffEntry_succ, Nat.absDiffEntry_zero],
      hmod, add_comm]

/-- Equation `\label{eqPGoperator}` in the Laurent series field `(ZMod 2)⸨X⸩`:
$\phi(\Psi(\balpha)) = ((1 + X)\phi(\balpha) - \alpha_0) / X$. -/
theorem coe_phiF2_absDiffNextRow (u : ℕ → ℕ) :
    (phiF2 (Nat.absDiffNextRow u) : LaurentSeries (ZMod 2)) =
      (((1 + PowerSeries.X) * phiF2 u - PowerSeries.C (u 0 : ZMod 2) : (ZMod 2)⟦X⟧) :
        LaurentSeries (ZMod 2)) /
        ((PowerSeries.X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) := by
  have hX : ((PowerSeries.X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ≠ 0 := by
    rw [HahnSeries.ofPowerSeries_X]
    exact HahnSeries.single_ne_zero one_ne_zero
  rw [eq_div_iff hX, mul_comm, ← map_mul, X_mul_phiF2_absDiffNextRow]

/-! ### 2. Power-Series Equivalence and Fixed-Point Characterization -/

/-- `\label{LemmaEquivalence}` over `ℤ`: `PiNat.ShiftTailEquiv u v` holds
iff there exist `r : ℕ` and `P : Polynomial ℤ` such that `phiInt u - X^r * phiInt v = P` or
`phiInt v - X^r * phiInt u = P`. -/
theorem lemmaEquivalence_int {u v : ℕ → ℕ} :
    PiNat.ShiftTailEquiv u v ↔
      ∃ (r : ℕ) (P : Polynomial ℤ),
        phiInt u - PowerSeries.X ^ r * phiInt v = (P : ℤ⟦X⟧) ∨
          phiInt v - PowerSeries.X ^ r * phiInt u = (P : ℤ⟦X⟧) := by
  rw [piNat_shiftTailEquiv_iff_exists_add]
  constructor
  · rintro ⟨m, n, hmn⟩
    have haux : ∀ (a b : ℕ → ℕ) (p q : ℕ), p ≤ q →
        (∀ k, a (p + k) = b (q + k)) →
        AlgebraicGeometry.IsPolySeries (phiInt b - PowerSeries.X ^ (q - p) * phiInt a) := by
      intro a b p q hpq hab
      refine ⟨q, fun k hk ↦ ?_⟩
      simp only [map_sub, coeff_phiInt]
      have hge : q - p ≤ k := by omega
      rw [PowerSeries.coeff_X_pow_mul', ite_eq_left hge, coeff_phiInt]
      have hkab := hab (k - q)
      have hp_eq : p + (k - q) = k - (q - p) := by omega
      have hq_eq : q + (k - q) = k := by omega
      rw [hp_eq, hq_eq] at hkab
      rw [hkab, sub_self]
    rcases le_total m n with hle | hle
    · obtain ⟨P, hP⟩ := isPolySeries_iff_exists_polynomial.mp (haux u v m n hle hmn)
      exact ⟨n - m, P, Or.inr hP.symm⟩
    · obtain ⟨P, hP⟩ := isPolySeries_iff_exists_polynomial.mp
        (haux v u n m hle fun k ↦ (hmn k).symm)
      exact ⟨m - n, P, Or.inl hP.symm⟩
  · rintro ⟨r, P, h | h⟩
    · have hsub : ∀ k, r + (P.natDegree + 1) ≤ k → u k = v (k - r) := by
        intro k hk
        have hc := congrArg (PowerSeries.coeff k) h
        simp only [map_sub, coeff_phiInt, Polynomial.coeff_coe] at hc
        rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega), coeff_phiInt,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_eq_zero] at hc
        exact_mod_cast hc
      refine ⟨r + (P.natDegree + 1), P.natDegree + 1, fun k ↦ ?_⟩
      have hk := hsub (r + (P.natDegree + 1) + k) (by omega)
      rwa [show r + (P.natDegree + 1) + k - r = P.natDegree + 1 + k by omega] at hk
    · have hsub : ∀ k, r + (P.natDegree + 1) ≤ k → v k = u (k - r) := by
        intro k hk
        have hc := congrArg (PowerSeries.coeff k) h
        simp only [map_sub, coeff_phiInt, Polynomial.coeff_coe] at hc
        rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega), coeff_phiInt,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_eq_zero] at hc
        exact_mod_cast hc
      refine ⟨P.natDegree + 1, r + (P.natDegree + 1), fun k ↦ ?_⟩
      have hk := hsub (r + (P.natDegree + 1) + k) (by omega)
      rw [show r + (P.natDegree + 1) + k - r = P.natDegree + 1 + k by omega] at hk
      exact hk.symm

/-- `\label{LemmaEquivalence}` over $\mathbb{F}_2$ for binary sequences `u, v`. -/
theorem lemmaEquivalence_f2 {u v : ℕ → ℕ} (hu : IsBinary u) (hv : IsBinary v) :
    PiNat.ShiftTailEquiv u v ↔
      ∃ (r : ℕ) (P : Polynomial (ZMod 2)),
        phiF2 u - PowerSeries.X ^ r * phiF2 v = (P : (ZMod 2)⟦X⟧) ∨
          phiF2 v - PowerSeries.X ^ r * phiF2 u = (P : (ZMod 2)⟦X⟧) := by
  constructor
  · intro h
    obtain ⟨r, P, hZ | hZ⟩ := lemmaEquivalence_int.mp h
    · refine ⟨r, P.map (Int.castRingHom (ZMod 2)), Or.inl ?_⟩
      ext k
      have hk := congrArg (PowerSeries.coeff k) hZ
      have hk' := congrArg (Int.castRingHom (ZMod 2)) hk
      simp only [map_sub, coeff_phiInt, Polynomial.coeff_coe,
        Polynomial.coeff_map, coeff_phiF2, eq_intCast] at hk' ⊢
      rcases lt_or_ge k r with hkr | hkr
      · simp only [PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le_of_gt hkr),
          sub_zero] at hk' ⊢
        simpa using hk'
      · simp only [PowerSeries.coeff_X_pow_mul', ite_eq_left hkr, coeff_phiInt,
          coeff_phiF2] at hk' ⊢
        simpa using hk'
    · refine ⟨r, P.map (Int.castRingHom (ZMod 2)), Or.inr ?_⟩
      ext k
      have hk := congrArg (PowerSeries.coeff k) hZ
      have hk' := congrArg (Int.castRingHom (ZMod 2)) hk
      simp only [map_sub, coeff_phiInt, Polynomial.coeff_coe,
        Polynomial.coeff_map, coeff_phiF2, eq_intCast] at hk' ⊢
      rcases lt_or_ge k r with hkr | hkr
      · simp only [PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le_of_gt hkr),
          sub_zero] at hk' ⊢
        simpa using hk'
      · simp only [PowerSeries.coeff_X_pow_mul', ite_eq_left hkr, coeff_phiInt,
          coeff_phiF2] at hk' ⊢
        simpa using hk'
  · rw [piNat_shiftTailEquiv_iff_exists_add]
    rintro ⟨r, P, h | h⟩
    · have hsub : ∀ k, r + (P.natDegree + 1) ≤ k → u k = v (k - r) := by
        intro k hk
        have hc := congrArg (PowerSeries.coeff k) h
        simp only [map_sub, coeff_phiF2, Polynomial.coeff_coe] at hc
        rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega), coeff_phiF2,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_eq_zero] at hc
        exact hu.eq_of_cast_zmod2_eq hv hc
      refine ⟨r + (P.natDegree + 1), P.natDegree + 1, fun k ↦ ?_⟩
      have hk := hsub (r + (P.natDegree + 1) + k) (by omega)
      rwa [show r + (P.natDegree + 1) + k - r = P.natDegree + 1 + k by omega] at hk
    · have hsub : ∀ k, r + (P.natDegree + 1) ≤ k → v k = u (k - r) := by
        intro k hk
        have hc := congrArg (PowerSeries.coeff k) h
        simp only [map_sub, coeff_phiF2, Polynomial.coeff_coe] at hc
        rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega), coeff_phiF2,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_eq_zero] at hc
        exact hv.eq_of_cast_zmod2_eq hu hc
      refine ⟨P.natDegree + 1, r + (P.natDegree + 1), fun k ↦ ?_⟩
      have hk := hsub (r + (P.natDegree + 1) + k) (by omega)
      rw [show r + (P.natDegree + 1) + k - r = P.natDegree + 1 + k by omega] at hk
      exact hk.symm

/-- Nonzeroness of `1 + X + X^r` in `(ZMod 2)[X]` for all `r : ℕ`. -/
theorem one_add_X_add_X_pow_poly_ne_zero (r : ℕ) :
    (1 + Polynomial.X + Polynomial.X ^ r : Polynomial (ZMod 2)) ≠ 0 := by
  intro h
  rcases Nat.lt_trichotomy r 1 with hr0 | rfl | hr2
  · have hr_zero : r = 0 := by omega
    subst hr_zero
    have h1 := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff 1) h
    rw [pow_zero, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_one,
      Polynomial.coeff_X_one] at h1
    simp at h1
  · have h0 := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff 0) h
    simp at h0
  · have h0 := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff 0) h
    simp [show 0 ≠ r by omega] at h0

/-- Nonzeroness of `X^r * (1 + X) + 1` in `(ZMod 2)[X]` for all `r : ℕ`. -/
theorem X_pow_mul_one_add_X_add_one_poly_ne_zero (r : ℕ) :
    (Polynomial.X ^ r * (1 + Polynomial.X) + 1 : Polynomial (ZMod 2)) ≠ 0 := by
  intro h
  cases r with
  | zero =>
    have h1 := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff 1) h
    rw [pow_zero, one_mul, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_one,
      Polynomial.coeff_X_one] at h1
    simp at h1
  | succ r =>
    have h0 := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff 0) h
    simp [Polynomial.mul_coeff_zero] at h0

/-- `\label{TheoremSeriesFP}`, cleared-denominator form in `(ZMod 2)⟦X⟧`:
a binary sequence `u` is a fixed point of $\widehat{\Psi}$ iff there exist `r : ℕ` and
`P : Polynomial (ZMod 2)` such that `(1 + X + X^r) * phiF2 u = P` or
`(X^r * (1 + X) + 1) * phiF2 u = P`. -/
theorem theoremSeriesFP_poly {u : ℕ → ℕ} (hu : IsBinary u) :
    IsPGFixedPoint u ↔
      ∃ (r : ℕ) (P : Polynomial (ZMod 2)),
        (1 + PowerSeries.X + PowerSeries.X ^ r) * phiF2 u = (P : (ZMod 2)⟦X⟧) ∨
          (PowerSeries.X ^ r * (1 + PowerSeries.X) + 1) * phiF2 u = (P : (ZMod 2)⟦X⟧) := by
  rw [isPGFixedPoint_iff, lemmaEquivalence_f2 hu.absDiffNextRow hu]
  constructor
  · rintro ⟨s, Q, h | h⟩
    · refine ⟨s + 1, Polynomial.C (u 0 : ZMod 2) + Polynomial.X * Q, Or.inl ?_⟩
      have hx := congrArg (PowerSeries.X * ·) h
      rw [mul_sub, X_mul_phiF2_absDiffNextRow] at hx
      have heq : PowerSeries.X * (PowerSeries.X ^ s * phiF2 u) =
          PowerSeries.X ^ (s + 1) * phiF2 u := by ring
      rw [heq] at hx
      have hx2 : (1 + PowerSeries.X - PowerSeries.X ^ (s + 1)) * phiF2 u =
          PowerSeries.C (u 0 : ZMod 2) + PowerSeries.X * (Q : (ZMod 2)⟦X⟧) := by
        linear_combination hx
      rw [ps_zmod2_sub_eq_add] at hx2
      rw [hx2, Polynomial.coe_add, Polynomial.coe_C, Polynomial.coe_mul, Polynomial.coe_X]
    · cases s with
      | zero =>
        rw [pow_zero, one_mul] at h
        have hpoly_diff :
            AlgebraicGeometry.IsPolySeries (phiF2 u - phiF2 (Nat.absDiffNextRow u)) :=
          isPolySeries_iff_exists_polynomial.mpr ⟨Q, h.symm⟩
        have hmulX : PowerSeries.X * (phiF2 u - phiF2 (Nat.absDiffNextRow u)) =
            PowerSeries.C (u 0 : ZMod 2) - phiF2 u := by
          rw [mul_sub, X_mul_phiF2_absDiffNextRow]
          ring
        have hpoly_phi : AlgebraicGeometry.IsPolySeries (phiF2 u) := by
          have h1 : phiF2 u = PowerSeries.C (u 0 : ZMod 2) -
              PowerSeries.X * (phiF2 u - phiF2 (Nat.absDiffNextRow u)) := by
            rw [hmulX]
            ring
          rw [h1]
          exact PaperLib.AlgebraicGeometry.TangentPositivity.isPolySeries_sub (isPolySeries_C _)
            (isPolySeries_mul isPolySeries_X hpoly_diff)
        obtain ⟨R, hR⟩ := isPolySeries_iff_exists_polynomial.mp hpoly_phi
        refine ⟨0, Polynomial.X * R, Or.inl ?_⟩
        have hlhs : (1 + PowerSeries.X + PowerSeries.X ^ 0) * phiF2 u =
            PowerSeries.X * phiF2 u := by
          have h2 : (1 + PowerSeries.X + PowerSeries.X ^ 0 : (ZMod 2)⟦X⟧) =
              (1 + 1) + PowerSeries.X := by
            rw [pow_zero]
            ring
          rw [h2, ps_zmod2_add_self, zero_add]
        rw [hlhs, ← hR, Polynomial.coe_mul, Polynomial.coe_X]
      | succ r =>
        refine ⟨r, Q + Polynomial.X ^ r * Polynomial.C (u 0 : ZMod 2), Or.inr ?_⟩
        have hpow : PowerSeries.X ^ (r + 1) * phiF2 (Nat.absDiffNextRow u) =
            PowerSeries.X ^ r * ((1 + PowerSeries.X) * phiF2 u - PowerSeries.C (u 0 : ZMod 2)) := by
          calc PowerSeries.X ^ (r + 1) * phiF2 (Nat.absDiffNextRow u)
              = PowerSeries.X ^ r * (PowerSeries.X * phiF2 (Nat.absDiffNextRow u)) := by ring
            _ = PowerSeries.X ^ r *
                  ((1 + PowerSeries.X) * phiF2 u - PowerSeries.C (u 0 : ZMod 2)) := by
                rw [X_mul_phiF2_absDiffNextRow]
        rw [hpow] at h
        have hx : (1 - PowerSeries.X ^ r * (1 + PowerSeries.X)) * phiF2 u =
            (Q : (ZMod 2)⟦X⟧) - PowerSeries.X ^ r * PowerSeries.C (u 0 : ZMod 2) := by
          linear_combination h
        rw [ps_zmod2_sub_eq_add, add_comm 1 _, ps_zmod2_sub_eq_add] at hx
        rw [hx, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
          Polynomial.coe_C]
  · rintro ⟨r, P, h | h⟩
    · cases r with
      | zero =>
        have hX : PowerSeries.X * phiF2 u = (P : (ZMod 2)⟦X⟧) := by
          have h2 : (1 + PowerSeries.X + PowerSeries.X ^ 0 : (ZMod 2)⟦X⟧) =
              (1 + 1) + PowerSeries.X := by
            rw [pow_zero]
            ring
          rwa [h2, ps_zmod2_add_self, zero_add] at h
        obtain ⟨R, hR⟩ := isPolySeries_iff_exists_polynomial.mp
          (isPolySeries_of_X_mul (isPolySeries_iff_exists_polynomial.mpr ⟨P, hX.symm⟩))
        have hdiff_poly :
            AlgebraicGeometry.IsPolySeries (PowerSeries.X * phiF2 (Nat.absDiffNextRow u)) := by
          rw [X_mul_phiF2_absDiffNextRow, ← hR]
          exact PaperLib.AlgebraicGeometry.TangentPositivity.isPolySeries_sub
            (isPolySeries_mul
              (PaperLib.AlgebraicGeometry.TangentPositivity.isPolySeries_add
                isPolySeries_one isPolySeries_X)
              (isPolySeries_coe R))
            (isPolySeries_C _)
        obtain ⟨S, hS⟩ := isPolySeries_iff_exists_polynomial.mp (isPolySeries_of_X_mul hdiff_poly)
        refine ⟨0, S - R, Or.inl ?_⟩
        rw [pow_zero, one_mul, ← hS, ← hR, Polynomial.coe_sub]
      | succ s =>
        have hXdiff : PowerSeries.X * (phiF2 (Nat.absDiffNextRow u) -
            PowerSeries.X ^ s * phiF2 u) =
            (P : (ZMod 2)⟦X⟧) - PowerSeries.C (u 0 : ZMod 2) := by
          rw [mul_sub, X_mul_phiF2_absDiffNextRow]
          have hmul_eq : PowerSeries.X * (PowerSeries.X ^ s * phiF2 u) =
              PowerSeries.X ^ (s + 1) * phiF2 u := by ring
          rw [hmul_eq]
          have hcalc : (1 + PowerSeries.X) * phiF2 u - PowerSeries.C (u 0 : ZMod 2) -
              PowerSeries.X ^ (s + 1) * phiF2 u =
              (1 + PowerSeries.X - PowerSeries.X ^ (s + 1)) * phiF2 u -
                PowerSeries.C (u 0 : ZMod 2) := by ring
          rw [hcalc, ps_zmod2_sub_eq_add (1 + PowerSeries.X) _, h]
        have hpoly : AlgebraicGeometry.IsPolySeries (PowerSeries.X *
            (phiF2 (Nat.absDiffNextRow u) - PowerSeries.X ^ s * phiF2 u)) := by
          rw [hXdiff]
          exact PaperLib.AlgebraicGeometry.TangentPositivity.isPolySeries_sub
            (isPolySeries_coe P) (isPolySeries_C _)
        obtain ⟨Q, hQ⟩ := isPolySeries_iff_exists_polynomial.mp (isPolySeries_of_X_mul hpoly)
        exact ⟨s, Q, Or.inl hQ.symm⟩
    · refine ⟨r + 1, P + Polynomial.X ^ r * Polynomial.C (u 0 : ZMod 2), Or.inr ?_⟩
      have hpow : PowerSeries.X ^ (r + 1) * phiF2 (Nat.absDiffNextRow u) =
          PowerSeries.X ^ r * ((1 + PowerSeries.X) * phiF2 u - PowerSeries.C (u 0 : ZMod 2)) := by
        calc PowerSeries.X ^ (r + 1) * phiF2 (Nat.absDiffNextRow u)
            = PowerSeries.X ^ r * (PowerSeries.X * phiF2 (Nat.absDiffNextRow u)) := by ring
          _ = PowerSeries.X ^ r *
                ((1 + PowerSeries.X) * phiF2 u - PowerSeries.C (u 0 : ZMod 2)) := by
              rw [X_mul_phiF2_absDiffNextRow]
      rw [hpow]
      have hcalc : phiF2 u -
          PowerSeries.X ^ r * ((1 + PowerSeries.X) * phiF2 u - PowerSeries.C (u 0 : ZMod 2)) =
          (1 - PowerSeries.X ^ r * (1 + PowerSeries.X)) * phiF2 u +
            PowerSeries.X ^ r * PowerSeries.C (u 0 : ZMod 2) := by ring
      rw [hcalc, ps_zmod2_sub_eq_add 1 _, add_comm 1 _, h, Polynomial.coe_add, Polynomial.coe_mul,
        Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_C]

/-- `\label{TheoremSeriesFP}`, rational-function form in `(ZMod 2)⸨X⸩`:
a binary sequence `u` is a fixed point of $\widehat{\Psi}$ iff there exist `r : ℕ` and
`P : Polynomial (ZMod 2)` such that $\phi(\ba) = P(X) / (1 + X + X^r)$ or
$\phi(\ba) = P(X) / (X^r(1 + X) + 1)$ in `LaurentSeries (ZMod 2)`. -/
theorem theoremSeriesFP {u : ℕ → ℕ} (hu : IsBinary u) :
    IsPGFixedPoint u ↔
      ∃ (r : ℕ) (P : Polynomial (ZMod 2)),
        (phiF2 u : LaurentSeries (ZMod 2)) =
          ((P : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
            (((1 + Polynomial.X + Polynomial.X ^ r : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
              LaurentSeries (ZMod 2)) ∨
        (phiF2 u : LaurentSeries (ZMod 2)) =
          ((P : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
            (((Polynomial.X ^ r * (1 + Polynomial.X) + 1 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
              LaurentSeries (ZMod 2)) := by
  rw [theoremSeriesFP_poly hu]
  refine exists₂_congr fun r P ↦ or_congr ?_ ?_
  · have hden_ne : (((1 + Polynomial.X + Polynomial.X ^ r : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
        LaurentSeries (ZMod 2)) ≠ 0 := by
      intro h0
      have h1 : ((1 + Polynomial.X + Polynomial.X ^ r : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) = 0 :=
        HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm)
      exact one_add_X_add_X_pow_poly_ne_zero r (Polynomial.coe_eq_zero_iff.mp h1)
    rw [eq_div_iff hden_ne, mul_comm, ← map_mul]
    simp only [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_pow]
    exact HahnSeries.ofPowerSeries_injective.eq_iff.symm
  · have hden_ne : (((Polynomial.X ^ r * (1 + Polynomial.X) + 1 : Polynomial (ZMod 2)) :
        (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ≠ 0 := by
      intro h0
      have h1 : ((Polynomial.X ^ r * (1 + Polynomial.X) + 1 : Polynomial (ZMod 2)) :
          (ZMod 2)⟦X⟧) = 0 :=
        HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm)
      exact X_pow_mul_one_add_X_add_one_poly_ne_zero r (Polynomial.coe_eq_zero_iff.mp h1)
    rw [eq_div_iff hden_ne, mul_comm, ← map_mul]
    simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
      Polynomial.coe_one]
    exact HahnSeries.ofPowerSeries_injective.eq_iff.symm

/-- `\label{RemarkTh2}` (hinge identity): in `LaurentSeries (ZMod 2)`, letting `r` range over
negative integers `-(r : ℤ)` identifies `P(X) / (1 + X + X^{-r})` with
`(X^r * P(X)) / (X^r * (1 + X) + 1)`. -/
theorem remarkTh2_hinge (r : ℕ) (P : Polynomial (ZMod 2)) :
    let X_L : LaurentSeries (ZMod 2) := ((PowerSeries.X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2))
    ((P : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) / (1 + X_L + X_L ^ (-(r : ℤ))) =
      (((Polynomial.X ^ r * P : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
        (((Polynomial.X ^ r * (1 + Polynomial.X) + 1 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
          LaurentSeries (ZMod 2)) := by
  intro X_L
  have hX : X_L ≠ 0 := by
    dsimp only [X_L]
    rw [HahnSeries.ofPowerSeries_X]
    exact HahnSeries.single_ne_zero one_ne_zero
  have hden1 : (1 + X_L + X_L ^ (-(r : ℤ))) ≠ 0 := by
    intro h0
    have h1 := congrArg (X_L ^ (r : ℤ) * ·) h0
    rw [mul_zero, mul_add, mul_add, mul_one, ← zpow_add₀ hX, add_neg_cancel, zpow_zero,
      zpow_natCast] at h1
    have hpoly : (((Polynomial.X ^ r * (1 + Polynomial.X) + 1 : Polynomial (ZMod 2)) :
        (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) = 0 := by
      simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
        Polynomial.coe_one, map_add, map_mul, map_pow, map_one]
      dsimp only [X_L] at h1
      linear_combination h1
    have hpoly' : ((Polynomial.X ^ r * (1 + Polynomial.X) + 1 : Polynomial (ZMod 2)) :
        (ZMod 2)⟦X⟧) = 0 := HahnSeries.ofPowerSeries_injective (hpoly.trans (map_zero _).symm)
    exact X_pow_mul_one_add_X_add_one_poly_ne_zero r (Polynomial.coe_eq_zero_iff.mp hpoly')
  have hden2 : (((Polynomial.X ^ r * (1 + Polynomial.X) + 1 : Polynomial (ZMod 2)) :
      (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ≠ 0 := by
    intro h0
    have h1 : ((Polynomial.X ^ r * (1 + Polynomial.X) + 1 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) =
        0 := HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm)
    exact X_pow_mul_one_add_X_add_one_poly_ne_zero r (Polynomial.coe_eq_zero_iff.mp h1)
  rw [div_eq_div_iff hden1 hden2]
  have hnum : (((Polynomial.X ^ r * P : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
      LaurentSeries (ZMod 2)) =
      X_L ^ (r : ℤ) * ((P : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) := by
    simp [X_L, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
  have hden_eq : (((Polynomial.X ^ r * (1 + Polynomial.X) + 1 : Polynomial (ZMod 2)) :
      (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) =
      X_L ^ (r : ℤ) * (1 + X_L + X_L ^ (-(r : ℤ))) := by
    rw [mul_add, mul_add, mul_one, ← zpow_add₀ hX, add_neg_cancel, zpow_zero, zpow_natCast]
    simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
      Polynomial.coe_one, map_add, map_mul, map_pow, map_one]
    dsimp only [X_L]
    ring
  rw [hnum, hden_eq]
  ring

/-- `\label{RemarkTh2}`, integer-exponent corollary: any binary sequence `u` whose `phiF2 u` equals
`P(X) / (1 + X + X^r)` in `LaurentSeries (ZMod 2)` for some `r : ℤ` and `P : Polynomial (ZMod 2)`
is a fixed point of $\widehat{\Psi}$. -/
theorem theoremSeriesFP_of_zpow {u : ℕ → ℕ} (hu : IsBinary u) (r : ℤ) (P : Polynomial (ZMod 2))
    (h : let X_L : LaurentSeries (ZMod 2) :=
        ((PowerSeries.X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2))
      (phiF2 u : LaurentSeries (ZMod 2)) =
        ((P : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) / (1 + X_L + X_L ^ r)) :
    IsPGFixedPoint u := by
  dsimp only at h
  rw [theoremSeriesFP hu]
  cases r with
  | ofNat n =>
    refine ⟨n, P, Or.inl ?_⟩
    rw [h]
    congr 1
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Polynomial.coe_add, Polynomial.coe_one,
      Polynomial.coe_X, Polynomial.coe_pow, map_add, map_one, map_pow]
  | negSucc n =>
    refine ⟨n + 1, Polynomial.X ^ (n + 1) * P, Or.inr ?_⟩
    rw [h]
    exact remarkTh2_hinge (n + 1) P

end Papers.arxiv_2307_11776
