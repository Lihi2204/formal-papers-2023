/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murray Child, Martin Widmer, "On Mahler's
   inequality and small integral generators of totally complex number fields", arXiv:2308.05188,
   https://arxiv.org/abs/2308.05188, DOI: https://doi.org/10.4064/aa230601-18-9. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.NumberTheory.Height.MahlerMeasure
public import TauCeti.NumberTheory.NumberField.Index.Discriminant

import Mathlib.FieldTheory.PrimitiveElement
import Papers.arxiv_2308_05188.ComplexPolynomials
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Minimal Mahler Measures of Number Field Generators and Totally Complex Fields

This module formalizes the number-field generator invariants $M(K)$ and $M(\mathcal{O}_K)$, their
Northcott attainment, Mahler's classical lower bound for $M(\mathcal{O}_K)$, Ruppert's imaginary
quadratic bound, and the improved lower bound for integral generators of totally complex number
fields from Section 1 of Murray Child and Martin Widmer, *On Mahler's inequality and small integral
generators of totally complex number fields* (`arXiv:2308.05188`,
`main.tex`).

## Main declarations

* `Papers.arxiv_2308_05188.NumberFieldGen.isIntegral_iff_monic_primitiveMinpoly`,
  `Papers.arxiv_2308_05188.NumberFieldGen.mem_integralClosure_iff_monic_primitiveMinpoly`:
  an element $\alpha \in K$ lies in $\mathcal{O}_K$ if and only if $f_{\alpha,\mathbb{Z}}$
  (`TauCeti.primitiveMinpoly α`) is monic (`main.tex`, line 370).
* `Papers.arxiv_2308_05188.NumberFieldGen.minGeneratorMahlerMeasure`,
  `Papers.arxiv_2308_05188.NumberFieldGen.minIntegralGeneratorMahlerMeasure`:
  minimal Mahler measures $M(K)$ and $M(\mathcal{O}_K)$ (`main.tex`, lines 398–404).
* `Papers.arxiv_2308_05188.NumberFieldGen.isLeast_minGeneratorMahlerMeasure`,
  `Papers.arxiv_2308_05188.NumberFieldGen.exists_eq_minGeneratorMahlerMeasure`,
  `Papers.arxiv_2308_05188.NumberFieldGen.isLeast_minIntegralGeneratorMahlerMeasure`,
  `Papers.arxiv_2308_05188.NumberFieldGen.exists_eq_minIntegralGeneratorMahlerMeasure`:
  existence and attainment of the minima defining $M(K)$ and $M(\mathcal{O}_K)$ via Northcott
  finiteness (`main.tex`, lines 405–411).
* `Papers.arxiv_2308_05188.NumberFieldGen.discr_primitiveMinpoly_eq_discr_mul_index_sq`,
  `Papers.arxiv_2308_05188.NumberFieldGen.abs_discr_le_abs_discr_primitiveMinpoly`:
  index-discriminant identity $\Delta_{f_{\alpha,\mathbb{Z}}} = \Delta_K [\mathcal{O}_K :
  \mathbb{Z}[\alpha]]^2$ (`main.tex`, lines 413–414).
* `NumberFieldGen.rpow_mul_abs_discr_rpow_le_minIntegralGeneratorMahlerMeasure_mahler`:
  Mahler's classical bound $M(\mathcal{O}_K) \ge d^{-d/(2d-2)} |\Delta_K|^{1/(2d-2)}$.
* `NumberFieldGen.two_rpow_mul_abs_discr_rpow_le_minIntegralGeneratorMahlerMeasure`,
  `NumberFieldGen.two_rpow_mul_abs_discr_le_minIntegralGeneratorMahlerMeasure_pow`:
  improved lower bound $M(\mathcal{O}_K) \ge 2^{d(1-d)/(2d-3)} |\Delta_K|^{1/(2d-3)}$ for totally
  complex number fields.
* `NumberFieldGen.quarter_mul_abs_discr_le_minIntegralGeneratorMahlerMeasure`:
  Ruppert's bound $M(\mathcal{O}_K) \ge \frac{1}{4} |\Delta_K|$ for imaginary quadratic fields.
* `NumberFieldGen.cyclotomicField_four_mahler_witness`:
  concrete imaginary quadratic witness on $K = \mathbb{Q}(\zeta_4)$ where $d = 2$,
  $\Delta_K = -4$, and $M(\mathcal{O}_K) = 1 = \frac{1}{4}|\Delta_K|$.

## Source correspondence

* `main.tex`, Section 1:
  * Minimal polynomial integrality criterion (line 370):
    `NumberFieldGen.isIntegral_iff_monic_primitiveMinpoly`,
    `NumberFieldGen.mem_integralClosure_iff_monic_primitiveMinpoly`.
  * Definitions and attainment of $M(K)$ and $M(\mathcal{O}_K)$ (lines 398–411):
    `NumberFieldGen.minGeneratorMahlerMeasure`,
    `NumberFieldGen.minIntegralGeneratorMahlerMeasure`,
    `NumberFieldGen.isLeast_minGeneratorMahlerMeasure`,
    `NumberFieldGen.isLeast_minIntegralGeneratorMahlerMeasure`.
  * Index-discriminant formula and Equation `\label{eqn:mahlerok}` (lines 413–418):
    `NumberFieldGen.discr_primitiveMinpoly_eq_discr_mul_index_sq`,
    `NumberFieldGen.rpow_mul_abs_discr_rpow_le_minIntegralGeneratorMahlerMeasure_mahler`.
  * Ruppert's imaginary quadratic bound (Equation `\label{eqn:imaginarybound}`):
    `NumberFieldGen.quarter_mul_abs_discr_le_minIntegralGeneratorMahlerMeasure`.
  * Corollary:
    `NumberFieldGen.two_rpow_mul_abs_discr_rpow_le_minIntegralGeneratorMahlerMeasure`,
    `NumberFieldGen.two_rpow_mul_abs_discr_le_minIntegralGeneratorMahlerMeasure_pow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_05188

namespace NumberFieldGen

open Polynomial NumberField NumberField.InfinitePlace Module
open scoped NumberField IntermediateField

section PrimitiveMinpolyAndGenerators

/-- An element `α` of a number field `K` is integral over `ℤ` if and only if its primitive minimal
polynomial $f_{\alpha,\mathbb{Z}}$ (`TauCeti.primitiveMinpoly α`) is monic (`main.tex`, line 370).
-/
theorem isIntegral_iff_monic_primitiveMinpoly {K : Type*} [Field K] [NumberField K] {α : K} :
    IsIntegral ℤ α ↔ (TauCeti.primitiveMinpoly α).Monic := by
  constructor
  · intro hx
    rw [TauCeti.primitiveMinpoly_eq_minpoly_int hx]
    exact minpoly.monic hx
  · intro hmon
    exact ⟨TauCeti.primitiveMinpoly α, hmon,
      TauCeti.aeval_primitiveMinpoly (IsAlgebraic.of_finite ℚ α)⟩

/-- An element `α` of a number field `K` lies in the integral closure $\mathcal{O}_K$ of `ℤ` in `K`
if and only if its primitive minimal polynomial $f_{\alpha,\mathbb{Z}}$ is monic (`main.tex`,
line 370). -/
theorem mem_integralClosure_iff_monic_primitiveMinpoly {K : Type*} [Field K] [NumberField K]
    {α : K} :
    α ∈ integralClosure ℤ K ↔ (TauCeti.primitiveMinpoly α).Monic :=
  isIntegral_iff_monic_primitiveMinpoly

private lemma exists_generator (K : Type*) [Field K] [NumberField K] :
    ∃ α : K, ℚ⟮α⟯ = ⊤ :=
  Field.exists_primitive_element ℚ K

/-- Every number field `K` admits an integral generator $\alpha \in \mathcal{O}_K$ with
$\mathbb{Q}(\alpha) = K$. -/
theorem exists_integral_generator (K : Type*) [Field K] [NumberField K] :
    ∃ α : 𝓞 K, ℚ⟮(α : K)⟯ = ⊤ := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have hx : IsAlgebraic ℚ α := IsAlgebraic.of_finite ℚ α
  set D : ℕ := Algebra.natDenominator α
  have hD0 : D ≠ 0 := Algebra.natDenominator_ne_zero_of_isAlgebraic_rat hx
  have hint : IsIntegral ℤ (D • α) := Algebra.isIntegral_natDenominator_smul α
  let β : 𝓞 K := IsIntegralClosure.mk' (𝓞 K) (D • α) hint
  have hβ_coe : (β : K) = D • α := IsIntegralClosure.algebraMap_mk' (𝓞 K) (D • α) hint
  refine ⟨β, ?_⟩
  have hsmul : (β : K) = α * algebraMap ℚ K (D : ℚ) := by
    rw [hβ_coe, nsmul_eq_mul, mul_comm, map_natCast]
  rw [hsmul, IntermediateField.adjoin_simple_mul_algebraMap α (D : ℚ) (by exact_mod_cast hD0)]
  exact hα

end PrimitiveMinpolyAndGenerators

section MinimalMahlerMeasures

/-- The minimal Mahler measure $M(K) := \min\{M(f_{\alpha,\mathbb{Z}}) : \alpha \in K,\,
\mathbb{Q}(\alpha) = K\}$ over all field generators of `K` (`main.tex`, line 399). -/
noncomputable def minGeneratorMahlerMeasure (K : Type*) [Field K] [NumberField K] : ℝ :=
  sInf {TauCeti.mahlerMeasure α | (α : K) (_ : ℚ⟮α⟯ = ⊤)}

/-- Defining formula for `minGeneratorMahlerMeasure`. -/
theorem minGeneratorMahlerMeasure_def (K : Type*) [Field K] [NumberField K] :
    minGeneratorMahlerMeasure K = sInf {TauCeti.mahlerMeasure α | (α : K) (_ : ℚ⟮α⟯ = ⊤)} := by
  rw [minGeneratorMahlerMeasure]

/-- The minimal integral-generator Mahler measure
$M(\mathcal{O}_K) := \min\{M(f_{\alpha,\mathbb{Z}}) : \alpha \in \mathcal{O}_K,\,
\mathbb{Q}(\alpha) = K\}$ (`main.tex`, line 403). -/
noncomputable def minIntegralGeneratorMahlerMeasure (K : Type*) [Field K] [NumberField K] : ℝ :=
  sInf {TauCeti.mahlerMeasure (α : K) | (α : 𝓞 K) (_ : ℚ⟮(α : K)⟯ = ⊤)}

/-- Defining formula for `minIntegralGeneratorMahlerMeasure`. -/
theorem minIntegralGeneratorMahlerMeasure_def (K : Type*) [Field K] [NumberField K] :
    minIntegralGeneratorMahlerMeasure K =
      sInf {TauCeti.mahlerMeasure (α : K) | (α : 𝓞 K) (_ : ℚ⟮(α : K)⟯ = ⊤)} := by
  rw [minIntegralGeneratorMahlerMeasure]

/-- Northcott attainment for $M(K)$ (`main.tex`, line 411): the infimum defining
`minGeneratorMahlerMeasure K` is a genuine minimum attained by a generator of `K`. -/
theorem isLeast_minGeneratorMahlerMeasure (K : Type*) [Field K] [NumberField K] :
    IsLeast {TauCeti.mahlerMeasure α | (α : K) (_ : ℚ⟮α⟯ = ⊤)}
      (minGeneratorMahlerMeasure K) := by
  classical
  obtain ⟨α₀, hα₀⟩ := exists_generator K
  let B : ℝ := TauCeti.mahlerMeasure α₀
  let A : Set K := {α : K | ℚ⟮α⟯ = ⊤ ∧ TauCeti.mahlerMeasure α ≤ B}
  have hA_fin : A.Finite := by
    refine (TauCeti.finite_setOf_mahlerMeasure_le (F := K) (finrank ℚ K) B).subset fun α hα ↦ ?_
    exact ⟨IsAlgebraic.of_finite ℚ α, minpoly.natDegree_le α, hα.2⟩
  have hα₀_mem : α₀ ∈ hA_fin.toFinset := hA_fin.mem_toFinset.mpr ⟨hα₀, le_rfl⟩
  obtain ⟨α_min, hmin_mem, hmin_le⟩ :=
    hA_fin.toFinset.exists_min_image TauCeti.mahlerMeasure ⟨α₀, hα₀_mem⟩
  have hα_min_A : α_min ∈ A := hA_fin.mem_toFinset.mp hmin_mem
  have hLeast : IsLeast {TauCeti.mahlerMeasure α | (α : K) (_ : ℚ⟮α⟯ = ⊤)}
      (TauCeti.mahlerMeasure α_min) := by
    refine ⟨⟨α_min, hα_min_A.1, rfl⟩, ?_⟩
    rintro _ ⟨α, hα, rfl⟩
    rcases le_or_gt (TauCeti.mahlerMeasure α) B with hle | hgt
    · exact hmin_le α (hA_fin.mem_toFinset.mpr ⟨hα, hle⟩)
    · exact (hmin_le α₀ hα₀_mem).trans hgt.le
  rwa [minGeneratorMahlerMeasure_def, hLeast.csInf_eq]

/-- Existence of a field generator $\alpha \in K$ attaining $M(K)$ (`main.tex`, line 411). -/
theorem exists_eq_minGeneratorMahlerMeasure (K : Type*) [Field K] [NumberField K] :
    ∃ α : K, ℚ⟮α⟯ = ⊤ ∧ TauCeti.mahlerMeasure α = minGeneratorMahlerMeasure K := by
  obtain ⟨α, hα, hM⟩ := (isLeast_minGeneratorMahlerMeasure K).1
  exact ⟨α, hα, hM⟩

/-- Every generator $\alpha \in K$ satisfies $M(K) \le M(f_{\alpha,\mathbb{Z}})$. -/
theorem minGeneratorMahlerMeasure_le {K : Type*} [Field K] [NumberField K] {α : K}
    (hα : ℚ⟮α⟯ = ⊤) :
    minGeneratorMahlerMeasure K ≤ TauCeti.mahlerMeasure α :=
  (isLeast_minGeneratorMahlerMeasure K).2 ⟨α, hα, rfl⟩

/-- Northcott attainment for $M(\mathcal{O}_K)$ (`main.tex`, line 411): the infimum defining
`minIntegralGeneratorMahlerMeasure K` is a genuine minimum attained by an integral generator of
`K`. -/
theorem isLeast_minIntegralGeneratorMahlerMeasure (K : Type*) [Field K] [NumberField K] :
    IsLeast {TauCeti.mahlerMeasure (α : K) | (α : 𝓞 K) (_ : ℚ⟮(α : K)⟯ = ⊤)}
      (minIntegralGeneratorMahlerMeasure K) := by
  classical
  obtain ⟨α₀, hα₀⟩ := exists_integral_generator K
  let B : ℝ := TauCeti.mahlerMeasure (α₀ : K)
  let A : Set (𝓞 K) := {α : 𝓞 K | ℚ⟮(α : K)⟯ = ⊤ ∧ TauCeti.mahlerMeasure (α : K) ≤ B}
  have hAK_fin :
      {z : K | IsAlgebraic ℚ z ∧ (minpoly ℚ z).natDegree ≤ finrank ℚ K ∧
        TauCeti.mahlerMeasure z ≤ B}.Finite :=
    TauCeti.finite_setOf_mahlerMeasure_le (F := K) (finrank ℚ K) B
  have hA_fin : A.Finite := by
    refine (hAK_fin.preimage RingOfIntegers.coe_injective.injOn).subset fun α hα ↦ ?_
    exact ⟨IsAlgebraic.of_finite ℚ (α : K), minpoly.natDegree_le (α : K), hα.2⟩
  have hα₀_mem : α₀ ∈ hA_fin.toFinset := hA_fin.mem_toFinset.mpr ⟨hα₀, le_rfl⟩
  obtain ⟨α_min, hmin_mem, hmin_le⟩ :=
    hA_fin.toFinset.exists_min_image (fun α : 𝓞 K ↦ TauCeti.mahlerMeasure (α : K))
      ⟨α₀, hα₀_mem⟩
  have hα_min_A : α_min ∈ A := hA_fin.mem_toFinset.mp hmin_mem
  have hLeast : IsLeast {TauCeti.mahlerMeasure (α : K) | (α : 𝓞 K) (_ : ℚ⟮(α : K)⟯ = ⊤)}
      (TauCeti.mahlerMeasure (α_min : K)) := by
    refine ⟨⟨α_min, hα_min_A.1, rfl⟩, ?_⟩
    rintro _ ⟨α, hα, rfl⟩
    rcases le_or_gt (TauCeti.mahlerMeasure (α : K)) B with hle | hgt
    · exact hmin_le α (hA_fin.mem_toFinset.mpr ⟨hα, hle⟩)
    · exact (hmin_le α₀ hα₀_mem).trans hgt.le
  rwa [minIntegralGeneratorMahlerMeasure_def, hLeast.csInf_eq]

/-- Existence of an integral generator $\alpha \in \mathcal{O}_K$ attaining $M(\mathcal{O}_K)$
(`main.tex`, line 411). -/
theorem exists_eq_minIntegralGeneratorMahlerMeasure (K : Type*) [Field K] [NumberField K] :
    ∃ α : 𝓞 K, ℚ⟮(α : K)⟯ = ⊤ ∧
      TauCeti.mahlerMeasure (α : K) = minIntegralGeneratorMahlerMeasure K := by
  obtain ⟨α, hα, hM⟩ := (isLeast_minIntegralGeneratorMahlerMeasure K).1
  exact ⟨α, hα, hM⟩

/-- Every integral generator $\alpha \in \mathcal{O}_K$ satisfies
$M(\mathcal{O}_K) \le M(f_{\alpha,\mathbb{Z}})$. -/
theorem minIntegralGeneratorMahlerMeasure_le {K : Type*} [Field K] [NumberField K] {α : 𝓞 K}
    (hα : ℚ⟮(α : K)⟯ = ⊤) :
    minIntegralGeneratorMahlerMeasure K ≤ TauCeti.mahlerMeasure (α : K) :=
  (isLeast_minIntegralGeneratorMahlerMeasure K).2 ⟨α, hα, rfl⟩

/-- The minimal Mahler measure over all generators is at most that over integral generators:
$M(K) \le M(\mathcal{O}_K)$. -/
theorem minGeneratorMahlerMeasure_le_minIntegralGeneratorMahlerMeasure
    (K : Type*) [Field K] [NumberField K] :
    minGeneratorMahlerMeasure K ≤ minIntegralGeneratorMahlerMeasure K := by
  obtain ⟨α, hα, hM⟩ := exists_eq_minIntegralGeneratorMahlerMeasure K
  rw [← hM]
  exact minGeneratorMahlerMeasure_le hα

/-- Both $M(K)$ and $M(\mathcal{O}_K)$ are at least `1`. -/
theorem one_le_minGeneratorMahlerMeasure (K : Type*) [Field K] [NumberField K] :
    1 ≤ minGeneratorMahlerMeasure K := by
  obtain ⟨α, _, hM⟩ := exists_eq_minGeneratorMahlerMeasure K
  rw [← hM]
  exact TauCeti.one_le_mahlerMeasure α

/-- The minimal integral-generator Mahler measure $M(\mathcal{O}_K)$ is at least `1`. -/
theorem one_le_minIntegralGeneratorMahlerMeasure (K : Type*) [Field K] [NumberField K] :
    1 ≤ minIntegralGeneratorMahlerMeasure K :=
  (one_le_minGeneratorMahlerMeasure K).trans
    (minGeneratorMahlerMeasure_le_minIntegralGeneratorMahlerMeasure K)

end MinimalMahlerMeasures

section IndexDiscriminantAndLowerBounds

private lemma primitiveMinpoly_coe_ringOfIntegers {K : Type*} [Field K] [NumberField K] (α : 𝓞 K) :
    TauCeti.primitiveMinpoly (α : K) = minpoly ℤ α := by
  rw [TauCeti.primitiveMinpoly_eq_minpoly_int α.isIntegral_coe, RingOfIntegers.minpoly_coe]

/-- Convert `ℚ⟮(α : K)⟯ = ⊤` for `α : 𝓞 K` into a `TauCeti.NumberField.IntegralPrimitiveElement K`.
-/
def integralPrimitiveElementOfAdjoinEqTop {K : Type*} [Field K] [NumberField K] {α : 𝓞 K}
    (hα : ℚ⟮(α : K)⟯ = ⊤) : TauCeti.NumberField.IntegralPrimitiveElement K :=
  ⟨α, (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
    (fun x _ ↦ IsAlgebraic.of_finite ℚ x)).mp hα⟩

/-- **Index-discriminant identity (`main.tex`, line 413)**: for any integral generator
$\alpha \in \mathcal{O}_K$ with $K = \mathbb{Q}(\alpha)$,
$\Delta_{f_{\alpha,\mathbb{Z}}} = \Delta_K [\mathcal{O}_K : \mathbb{Z}[\alpha]]^2$. -/
theorem discr_primitiveMinpoly_eq_discr_mul_index_sq {K : Type*} [Field K] [NumberField K]
    {α : 𝓞 K} (hα : ℚ⟮(α : K)⟯ = ⊤) :
    (TauCeti.primitiveMinpoly (α : K)).discr =
      NumberField.discr K * ((integralPrimitiveElementOfAdjoinEqTop hα).index : ℤ) ^ 2 := by
  rw [primitiveMinpoly_coe_ringOfIntegers]
  have h := (integralPrimitiveElementOfAdjoinEqTop hα).discr_minpoly_eq_index_sq_mul_discr
  change (minpoly ℤ α).discr = _ at h
  rw [h, mul_comm]

/-- For any integral generator $\alpha \in \mathcal{O}_K$ (`ℚ⟮(α : K)⟯ = ⊤`), the field
discriminant satisfies $|\Delta_K| \le |\Delta_{f_{\alpha,\mathbb{Z}}}|$. -/
theorem abs_discr_le_abs_discr_primitiveMinpoly {K : Type*} [Field K] [NumberField K]
    {α : 𝓞 K} (hα : ℚ⟮(α : K)⟯ = ⊤) :
    |(NumberField.discr K : ℝ)| ≤ |((TauCeti.primitiveMinpoly (α : K)).discr : ℝ)| := by
  let θ := integralPrimitiveElementOfAdjoinEqTop hα
  have hidx_pos : 1 ≤ θ.index := θ.index_pos
  have hidx_sq : (1 : ℝ) ≤ (θ.index : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (θ.index : ℝ) := by exact_mod_cast hidx_pos
    nlinarith
  have hdisc := congrArg (Int.cast (R := ℝ)) (discr_primitiveMinpoly_eq_discr_mul_index_sq hα)
  push_cast at hdisc
  rw [hdisc, abs_mul, abs_pow, abs_of_nonneg (a := (θ.index : ℝ)) (Nat.cast_nonneg θ.index)]
  exact le_mul_of_one_le_right (abs_nonneg _) hidx_sq

/-- **Mahler's lower bound for $M(\mathcal{O}_K)$ (`eqn:mahlerok`, polynomial-power form)**: for
any number field `K` of degree `d ≥ 2`,
$d^{-d} |\Delta_K| \le M(\mathcal{O}_K)^{2d - 2}$. -/
theorem rpow_mul_abs_discr_le_minIntegralGeneratorMahlerMeasure_pow_mahler
    (K : Type*) [Field K] [NumberField K] (hd : 2 ≤ finrank ℚ K) :
    (finrank ℚ K : ℝ) ^ (-(finrank ℚ K : ℝ)) * |(NumberField.discr K : ℝ)| ≤
      minIntegralGeneratorMahlerMeasure K ^ (2 * finrank ℚ K - 2) := by
  obtain ⟨α, hα, hM⟩ := exists_eq_minIntegralGeneratorMahlerMeasure K
  let pZ : ℤ[X] := TauCeti.primitiveMinpoly (α : K)
  let pC : ℂ[X] := pZ.map (Int.castRingHom ℂ)
  have hpZ_mon : pZ.Monic := by
    rw [show pZ = minpoly ℤ α from primitiveMinpoly_coe_ringOfIntegers α]
    exact minpoly.monic α.isIntegral
  have hdeg_pZ : pZ.natDegree = finrank ℚ K := by
    rw [TauCeti.natDegree_primitiveMinpoly,
      (Field.primitive_element_iff_minpoly_natDegree_eq ℚ (α : K)).mp hα]
  have hdeg_pC : pC.natDegree = finrank ℚ K :=
    (hpZ_mon.natDegree_map (Int.castRingHom ℂ)).trans hdeg_pZ
  have hdiscr_pC : ‖pC.discr‖ = |(pZ.discr : ℝ)| := by
    have hd_map : pC.discr = (pZ.discr : ℂ) := by
      simpa [pC] using hpZ_mon.discr_map (Int.castRingHom ℂ)
    rw [hd_map, Complex.norm_intCast]
  have hmahl_bound := ComplexPoly.rpow_mul_norm_discr_le_mahlerMeasure_pow_mahler
    (f := pC) (hdeg_pC ▸ hd)
  rw [hdeg_pC, hdiscr_pC, ← TauCeti.mahlerMeasure_def (α : K), hM] at hmahl_bound
  exact (mul_le_mul_of_nonneg_left (abs_discr_le_abs_discr_primitiveMinpoly hα)
    (by positivity)).trans hmahl_bound

/-- **Mahler's lower bound for $M(\mathcal{O}_K)$ (`eqn:mahlerok`)**: for any number field `K` of
degree `d ≥ 2`,
$M(\mathcal{O}_K) \ge d^{-\frac{d}{2d - 2}} |\Delta_K|^{\frac{1}{2d - 2}}$. -/
theorem rpow_mul_abs_discr_rpow_le_minIntegralGeneratorMahlerMeasure_mahler
    (K : Type*) [Field K] [NumberField K] (hd : 2 ≤ finrank ℚ K) :
    (finrank ℚ K : ℝ) ^ (-(finrank ℚ K : ℝ) / (2 * (finrank ℚ K : ℝ) - 2)) *
        |(NumberField.discr K : ℝ)| ^ ((1 : ℝ) / (2 * (finrank ℚ K : ℝ) - 2)) ≤
      minIntegralGeneratorMahlerMeasure K := by
  let d : ℕ := finrank ℚ K
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hexp_nat : ((2 * d - 2 : ℕ) : ℝ) = 2 * (d : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * d)]
    push_cast; ring
  have hexp_pos : 0 < 2 * (d : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hbase := rpow_mul_abs_discr_le_minIntegralGeneratorMahlerMeasure_pow_mahler K hd
  have hM_nn : 0 ≤ minIntegralGeneratorMahlerMeasure K :=
    zero_le_one.trans (one_le_minIntegralGeneratorMahlerMeasure K)
  have hpow := Real.rpow_le_rpow (by positivity) hbase (one_div_nonneg.mpr hexp_pos.le)
  rw [Real.mul_rpow (by positivity) (abs_nonneg _), ← Real.rpow_mul hd_pos.le,
    show -(d : ℝ) * (1 / (2 * (d : ℝ) - 2)) = -(d : ℝ) / (2 * (d : ℝ) - 2) by ring,
    ← Real.rpow_natCast (minIntegralGeneratorMahlerMeasure K), hexp_nat,
    ← Real.rpow_mul hM_nn, mul_one_div_cancel hexp_pos.ne', Real.rpow_one] at hpow
  exact hpow

/-- Every totally complex number field `K` has degree $[K : \mathbb{Q}] \ge 2$. -/
theorem two_le_finrank_of_isTotallyComplex (K : Type*) [Field K] [NumberField K]
    [IsTotallyComplex K] :
    2 ≤ finrank ℚ K := by
  have hrank := IsTotallyComplex.finrank K
  have hpos : 0 < finrank ℚ K := Module.finrank_pos
  omega

private lemma eval_real_primitiveMinpoly_ne_zero_of_isTotallyComplex
    {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K]
    {α : 𝓞 K} (hα : ℚ⟮(α : K)⟯ = ⊤) (x : ℝ) :
    ((TauCeti.primitiveMinpoly (α : K)).map (Int.castRingHom ℝ)).eval x ≠ 0 := by
  intro hev
  let θ := integralPrimitiveElementOfAdjoinEqTop hα
  have hC : ((TauCeti.primitiveMinpoly (α : K)).map (Int.castRingHom ℂ)).eval (x : ℂ) = 0 := by
    have hcomp : Int.castRingHom ℂ = (algebraMap ℝ ℂ).comp (Int.castRingHom ℝ) :=
      RingHom.ext_int _ _
    rw [hcomp, ← Polynomial.map_map]
    change eval (algebraMap ℝ ℂ x)
      (((TauCeti.primitiveMinpoly (α : K)).map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ)) = 0
    rw [eval_map_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval, hev, map_zero]
  have hminQ : aeval (x : ℂ) (minpoly ℚ (α : K)) = 0 := by
    rw [primitiveMinpoly_coe_ringOfIntegers] at hC
    rw [RingOfIntegers.minpoly_rat_coe, aeval_map_algebraMap, aeval_def, eval₂_eq_eval_map,
      algebraMap_int_eq]
    exact hC
  have hmem_roots : (x : ℂ) ∈ ((minpoly ℚ (α : K)).map (algebraMap ℚ ℂ)).roots := by
    have hx_int : IsIntegral ℚ (α : K) := IsIntegral.of_finite ℚ (α : K)
    rw [mem_roots ((minpoly.monic hx_int).map _).ne_zero, IsRoot.def, eval_map, ← aeval_def]
    exact hminQ
  obtain ⟨φ, hφ⟩ := (NumberField.mem_roots_map_minpoly_iff (α : K) (x : ℂ)).mp hmem_roots
  have hconj_eq : ComplexEmbedding.conjugate φ = φ := by
    have halg : (ComplexEmbedding.conjugate φ).toRatAlgHom = φ.toRatAlgHom := by
      refine θ.powerBasis.algHom_ext ?_
      rw [θ.powerBasis_gen]
      change ComplexEmbedding.conjugate φ (α : K) = φ (α : K)
      rw [ComplexEmbedding.conjugate_coe_eq, hφ, Complex.conj_ofReal]
    ext y
    exact AlgHom.congr_fun halg y
  exact IsTotallyComplex.complexEmbedding_not_isReal φ (ComplexEmbedding.isReal_iff.mpr hconj_eq)

/-- **Corollary `cor:numberfieldmahler` (integer-power form)**: for any totally complex number
field `K` of degree `d = [K : ℚ] ≥ 2`,
$2^{d(1 - d)} |\Delta_K| \le M(\mathcal{O}_K)^{2d - 3}$. -/
theorem two_rpow_mul_abs_discr_le_minIntegralGeneratorMahlerMeasure_pow
    (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K] :
    (2 : ℝ) ^ ((finrank ℚ K : ℝ) * (1 - (finrank ℚ K : ℝ))) * |(NumberField.discr K : ℝ)| ≤
      minIntegralGeneratorMahlerMeasure K ^ (2 * finrank ℚ K - 3) := by
  have hd : 2 ≤ finrank ℚ K := two_le_finrank_of_isTotallyComplex K
  obtain ⟨α, hα, hM⟩ := exists_eq_minIntegralGeneratorMahlerMeasure K
  let pZ : ℤ[X] := TauCeti.primitiveMinpoly (α : K)
  let pR : ℝ[X] := pZ.map (Int.castRingHom ℝ)
  have hpZ_mon : pZ.Monic := by
    rw [show pZ = minpoly ℤ α from primitiveMinpoly_coe_ringOfIntegers α]
    exact minpoly.monic α.isIntegral
  have hpR_mon : pR.Monic := hpZ_mon.map (Int.castRingHom ℝ)
  have hdeg_pZ : pZ.natDegree = finrank ℚ K := by
    rw [TauCeti.natDegree_primitiveMinpoly,
      (Field.primitive_element_iff_minpoly_natDegree_eq ℚ (α : K)).mp hα]
  have hdeg_pR : pR.natDegree = finrank ℚ K :=
    (hpZ_mon.natDegree_map (Int.castRingHom ℝ)).trans hdeg_pZ
  have hno_real : ∀ x : ℝ, pR.eval x ≠ 0 :=
    eval_real_primitiveMinpoly_ne_zero_of_isTotallyComplex hα
  have hbound := ComplexPoly.rpow_mul_abs_discr_le_mahlerMeasure_pow_of_no_real_root
    hpR_mon (hdeg_pR ▸ hd) hno_real
  have hdiscr_pR : pR.discr = (pZ.discr : ℝ) := by
    simpa [pR] using hpZ_mon.discr_map (Int.castRingHom ℝ)
  have hmap_C : pR.map (algebraMap ℝ ℂ) = pZ.map (Int.castRingHom ℂ) := by
    rw [Polynomial.map_map]
    congr 1
  rw [hdeg_pR, hdiscr_pR, hmap_C, ← TauCeti.mahlerMeasure_def (α : K), hM] at hbound
  exact (mul_le_mul_of_nonneg_left (abs_discr_le_abs_discr_primitiveMinpoly hα)
    (by positivity)).trans hbound

/-- **Corollary `cor:numberfieldmahler`**: for any totally complex number field `K` of degree
`d = [K : ℚ] ≥ 2`,
$M(\mathcal{O}_K) \ge 2^{\frac{d(1 - d)}{2d - 3}} |\Delta_K|^{\frac{1}{2d - 3}}$. -/
theorem two_rpow_mul_abs_discr_rpow_le_minIntegralGeneratorMahlerMeasure
    (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K] :
    (2 : ℝ) ^ (((finrank ℚ K : ℝ) * (1 - (finrank ℚ K : ℝ))) /
          (2 * (finrank ℚ K : ℝ) - 3)) *
        |(NumberField.discr K : ℝ)| ^ ((1 : ℝ) / (2 * (finrank ℚ K : ℝ) - 3)) ≤
      minIntegralGeneratorMahlerMeasure K := by
  have hd : 2 ≤ finrank ℚ K := two_le_finrank_of_isTotallyComplex K
  let d : ℕ := finrank ℚ K
  have hexp_nat : ((2 * d - 3 : ℕ) : ℝ) = 2 * (d : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ 2 * d)]
    push_cast; ring
  have hexp_pos : 0 < 2 * (d : ℝ) - 3 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hbase := two_rpow_mul_abs_discr_le_minIntegralGeneratorMahlerMeasure_pow K
  have hM_nn : 0 ≤ minIntegralGeneratorMahlerMeasure K :=
    zero_le_one.trans (one_le_minIntegralGeneratorMahlerMeasure K)
  have hpow := Real.rpow_le_rpow (by positivity) hbase (one_div_nonneg.mpr hexp_pos.le)
  rw [Real.mul_rpow (by positivity) (abs_nonneg _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    show (d : ℝ) * (1 - (d : ℝ)) * (1 / (2 * (d : ℝ) - 3)) =
      (d : ℝ) * (1 - (d : ℝ)) / (2 * (d : ℝ) - 3) by ring,
    ← Real.rpow_natCast (minIntegralGeneratorMahlerMeasure K), hexp_nat,
    ← Real.rpow_mul hM_nn, mul_one_div_cancel hexp_pos.ne', Real.rpow_one] at hpow
  exact hpow

/-- **Ruppert's bound for imaginary quadratic fields (`eqn:imaginarybound`)**: for any totally
complex quadratic number field `K` (`[K : ℚ] = 2`),
$M(\mathcal{O}_K) \ge \frac{1}{4} |\Delta_K|$. -/
theorem quarter_mul_abs_discr_le_minIntegralGeneratorMahlerMeasure
    (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K] (hd : finrank ℚ K = 2) :
    (1 / 4 : ℝ) * |(NumberField.discr K : ℝ)| ≤ minIntegralGeneratorMahlerMeasure K := by
  have h := two_rpow_mul_abs_discr_le_minIntegralGeneratorMahlerMeasure_pow K
  rw [hd] at h
  norm_num at h
  linarith

end IndexDiscriminantAndLowerBounds

section Witnesses

/-- Concrete witness on the Gaussian rationals $K = \mathbb{Q}(\zeta_4)$ (`CyclotomicField 4 ℚ`):
`K` is a totally complex number field of degree `2` with discriminant $\Delta_K = -4$ and
$M(K) = M(\mathcal{O}_K) = 1 = \frac{1}{4}|\Delta_K|$, attaining equality in both Ruppert's bound
(`eqn:imaginarybound`) and Corollary `cor:numberfieldmahler`. -/
theorem cyclotomicField_four_mahler_witness :
    let K := CyclotomicField 4 ℚ
    IsTotallyComplex K ∧
      finrank ℚ K = 2 ∧
      NumberField.discr K = -4 ∧
      minGeneratorMahlerMeasure K = 1 ∧
      minIntegralGeneratorMahlerMeasure K = 1 ∧
      (2 : ℝ) ^ (((finrank ℚ K : ℝ) * (1 - (finrank ℚ K : ℝ))) /
          (2 * (finrank ℚ K : ℝ) - 3)) *
        |(NumberField.discr K : ℝ)| ^ ((1 : ℝ) / (2 * (finrank ℚ K : ℝ) - 3)) =
        minIntegralGeneratorMahlerMeasure K := by
  dsimp only
  let K := CyclotomicField 4 ℚ
  have : IsCyclotomicExtension ({4} : Set ℕ) ℚ K := CyclotomicField.isCyclotomicExtension 4 ℚ
  have : NumberField K := IsCyclotomicExtension.numberField {4} ℚ K
  have htc : IsTotallyComplex K := IsCyclotomicExtension.Rat.isTotallyComplex K (n := 4) (by decide)
  have hdeg : finrank ℚ K = 2 := by
    rw [IsCyclotomicExtension.Rat.finrank 4 K]
    decide
  have hdiscr : NumberField.discr K = -4 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclotomicExtension ({2 ^ 2} : Set ℕ) ℚ K := by
      simpa using (inferInstance : IsCyclotomicExtension ({4} : Set ℕ) ℚ K)
    have hd := IsCyclotomicExtension.Rat.discr_prime_pow 2 2 K
    norm_num [Nat.totient_prime_pow Nat.prime_two (by decide : 0 < 2)] at hd
    exact hd
  let ζ : K := IsCyclotomicExtension.zeta 4 ℚ K
  have hζ : IsPrimitiveRoot ζ 4 := IsCyclotomicExtension.zeta_spec 4 ℚ K
  let ζInt : 𝓞 K := hζ.toInteger
  have hgen : ℚ⟮(ζInt : K)⟯ = ⊤ := by
    apply (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
      (fun x _ ↦ IsAlgebraic.of_finite ℚ x)).mpr
    exact IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  have hM_ζ : TauCeti.mahlerMeasure (ζInt : K) = 1 :=
    (TauCeti.mahlerMeasure_eq_one_iff (IsAlgebraic.of_finite ℚ (ζInt : K))).mpr
      (Or.inr ⟨4, by decide, hζ.pow_eq_one⟩)
  have hM_int : minIntegralGeneratorMahlerMeasure K = 1 :=
    le_antisymm ((minIntegralGeneratorMahlerMeasure_le hgen).trans_eq hM_ζ)
      (one_le_minIntegralGeneratorMahlerMeasure K)
  have hM_gen : minGeneratorMahlerMeasure K = 1 :=
    le_antisymm ((minGeneratorMahlerMeasure_le_minIntegralGeneratorMahlerMeasure K).trans_eq hM_int)
      (one_le_minGeneratorMahlerMeasure K)
  refine ⟨htc, hdeg, hdiscr, hM_gen, hM_int, ?_⟩
  change (2 : ℝ) ^ (((finrank ℚ K : ℝ) * (1 - (finrank ℚ K : ℝ))) /
        (2 * (finrank ℚ K : ℝ) - 3)) *
      |(NumberField.discr K : ℝ)| ^ ((1 : ℝ) / (2 * (finrank ℚ K : ℝ) - 3)) =
      minIntegralGeneratorMahlerMeasure K
  rw [hdeg, hdiscr, hM_int]
  norm_num

end Witnesses

end NumberFieldGen

end Papers.arxiv_2308_05188
