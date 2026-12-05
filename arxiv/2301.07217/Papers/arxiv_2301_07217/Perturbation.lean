/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hatim Labrigui, Mohamed Rossafi, Abdeslam Touri, and Nadia Assila, "Integral Operator Frames on
Hilbert C*-modules", arXiv:2301.07217 (v1), https://arxiv.org/abs/2301.07217v1. Original paper
copyright (c) 2023 Hatim Labrigui, Mohamed Rossafi, Abdeslam Touri, and Nadia Assila, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by or affiliation with
the original authors or copyright holders is implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2301_07217.Examples
public import Papers.arxiv_2301_07217.IntegralOperatorFrame

import Mathlib.MeasureTheory.Function.L2Space

/-!
# Section 3: Perturbation Theorems for Integral Operator Frames

This module formalizes Section 3 (`\section{Perturbation of Integral Operator Frames}`) of
Labrigui, Rossafi, Touri, and Assila, *Integral Operator Frames on Hilbert C*-modules*
(`arXiv:2301.07217v1`, `main.tex`), lines 495–587.

## Main declarations

* `Papers.arxiv_2301_07217.IsPositivelyConfined`: positive confinement (`0 < inf a`, `sup a < ∞`)
  for real weight families on `Ω`.
* `Papers.arxiv_2301_07217.erratum_thm_3_1_linear_norm_bound`: counterexample on `ℂ` over `[0, 1]`
  refuting the `A / ‖K‖` hypothesis in Theorem 3.1 (`main.tex` L498).
* `Papers.arxiv_2301_07217.isIntegralOperatorFrame_add_scalar_mul`:
  repaired perturbation Theorem 3.1
  under `∫ ω, ‖c ω‖ ^ 2 ∂μ < A₀ / ‖K‖ ^ 2`, proved directly in the `C*`-spectral order of `A`
  with exact bounds `(√A₀ - √R) ^ 2` and `(√B + √R) ^ 2`.
* `Papers.arxiv_2301_07217.isIntegralOperatorFrame_of_positivelyConfined_perturbation`,
  `Papers.arxiv_2301_07217.isIntegralOperatorFrameWithBounds_of_positivelyConfined_perturbation`:
  perturbation Theorem 3.2 (`main.tex` L539–587) for positively confined sequences `a, b` and
  constants `0 ≤ α, β < 1 / 2`, proved directly in the `C*`-spectral order of `A`.
* `Papers.arxiv_2301_07217.perturbation31_diagMat2_witness`,
  `Papers.arxiv_2301_07217.perturbation32_diagMat2_witness`: non-vacuity witnesses connecting
  Theorems 3.1 and 3.2 to Example 2.2 on `DiagMat2`.

## Source correspondence

* Theorem 3.1 (`main.tex` L497–538): disproved in `erratum_thm_3_1_linear_norm_bound`; repaired
  in `isIntegralOperatorFrame_add_scalar_mul`.
* Theorem 3.2 (`main.tex` L539–587): `IsPositivelyConfined`,
  `isIntegralOperatorFrame_of_positivelyConfined_perturbation`,
  `isIntegralOperatorFrameWithBounds_of_positivelyConfined_perturbation`.

## Formalization Notes

* Theorem 3.1 (`main.tex` L498, L535) states `∫ |c_ω|² dμ < A / ‖K‖`, omitting the square on
  `‖K‖` present in the intermediate quantity `R = ∫ |c_ω|² ‖K‖² dμ` (L505). This fails even for
  `A = H = ℂ`, `Ω = [0, 1]`, `T_ω = 1`, `K = 2`, `c_ω = -1/2`; see
  `erratum_thm_3_1_linear_norm_bound` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2301_07217

open scoped InnerProductSpace ComplexOrder CStarAlgebra
open CStarModule Filter MeasureTheory Topology

/-! ### Positively Confined Sequences -/

section PositivelyConfined

/-- A real weight family `a : Ω → ℝ` is positively confined if it is uniformly bounded below by a
strictly positive constant and uniformly bounded above. -/
def IsPositivelyConfined {Ω : Type*} (a : Ω → ℝ) : Prop :=
  (∃ m : ℝ, 0 < m ∧ ∀ ω : Ω, m ≤ a ω) ∧ (∃ M : ℝ, ∀ ω : Ω, a ω ≤ M)

lemma isPositivelyConfined_def {Ω : Type*} (a : Ω → ℝ) :
    IsPositivelyConfined a =
      ((∃ m : ℝ, 0 < m ∧ ∀ ω : Ω, m ≤ a ω) ∧ (∃ M : ℝ, ∀ ω : Ω, a ω ≤ M)) := rfl

@[simp, grind =] lemma isPositivelyConfined_iff {Ω : Type*} {a : Ω → ℝ} :
    IsPositivelyConfined a ↔
      (∃ m : ℝ, 0 < m ∧ ∀ ω : Ω, m ≤ a ω) ∧ (∃ M : ℝ, ∀ ω : Ω, a ω ≤ M) := Iff.rfl

/-- A positively confined weight family has bounded-below range. -/
lemma IsPositivelyConfined.bddBelow {Ω : Type*} {a : Ω → ℝ} (ha : IsPositivelyConfined a) :
    BddBelow (Set.range a) :=
  let ⟨⟨m, _, hm⟩, _⟩ := ha
  ⟨m, by rintro _ ⟨ω, rfl⟩; exact hm ω⟩

/-- A positively confined weight family has bounded-above range. -/
lemma IsPositivelyConfined.bddAbove {Ω : Type*} {a : Ω → ℝ} (ha : IsPositivelyConfined a) :
    BddAbove (Set.range a) :=
  let ⟨_, ⟨M, hM⟩⟩ := ha
  ⟨M, by rintro _ ⟨ω, rfl⟩; exact hM ω⟩

/-- On a nonempty domain, the infimum of a positively confined family is strictly positive. -/
lemma IsPositivelyConfined.sInf_pos {Ω : Type*} [Nonempty Ω] {a : Ω → ℝ}
    (ha : IsPositivelyConfined a) : 0 < sInf (Set.range a) := by
  obtain ⟨⟨m, hm, hm_le⟩, _⟩ := ha
  refine lt_of_lt_of_le hm (le_csInf (Set.range_nonempty a) ?_)
  rintro _ ⟨ω, rfl⟩
  exact hm_le ω

/-- Pointwise lower bound by the infimum of a positively confined family. -/
lemma IsPositivelyConfined.sInf_le {Ω : Type*} {a : Ω → ℝ} (ha : IsPositivelyConfined a)
    (ω : Ω) : sInf (Set.range a) ≤ a ω :=
  csInf_le ha.bddBelow ⟨ω, rfl⟩

/-- Pointwise upper bound by the supremum of a positively confined family. -/
lemma IsPositivelyConfined.le_sSup {Ω : Type*} {a : Ω → ℝ} (ha : IsPositivelyConfined a)
    (ω : Ω) : a ω ≤ sSup (Set.range a) :=
  le_csSup ha.bddAbove ⟨ω, rfl⟩

/-- On a nonempty domain, the supremum of a positively confined family is strictly positive. -/
lemma IsPositivelyConfined.sSup_pos {Ω : Type*} [Nonempty Ω] {a : Ω → ℝ}
    (ha : IsPositivelyConfined a) : 0 < sSup (Set.range a) :=
  let ω₀ : Ω := Classical.arbitrary Ω
  lt_of_lt_of_le ha.sInf_pos ((ha.sInf_le ω₀).trans (ha.le_sSup ω₀))

end PositivelyConfined

/-! ### Helper Spectral-Order Integral Inequalities in `CStarModule` -/

section SpectralOrderHelpers

variable {A H Ω : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H] [CStarModule A H]

omit [StarOrderedRing A] in
private lemma inner_add_sub_scale_eq (u v : H) {t : ℝ} (ht : t ≠ 0) :
    ⟪u + v, u + v⟫_A + ⟪t • u - t⁻¹ • v, t • u - t⁻¹ • v⟫_A =
      (1 + t ^ 2) • ⟪u, u⟫_A + (1 + t⁻¹ ^ 2) • ⟪v, v⟫_A := by
  simp only [CStarModule.inner_add_left, CStarModule.inner_add_right,
    CStarModule.inner_sub_left, CStarModule.inner_sub_right, inner_smul_left_real,
    inner_smul_right_real, smul_sub, smul_smul, add_smul, one_smul]
  simp only [mul_inv_cancel₀ ht, inv_mul_cancel₀ ht, one_smul, ← sq]
  module

omit [StarOrderedRing A] in
private lemma inner_add_sub_lower_eq (u v : H) {t : ℝ} (ht : t ≠ 0) :
    ⟪t • u + t⁻¹ • v, t • u + t⁻¹ • v⟫_A + ((1 - t ^ 2) • ⟪u, u⟫_A -
        (t⁻¹ ^ 2 - 1) • ⟪v, v⟫_A) = ⟪u + v, u + v⟫_A := by
  simp only [CStarModule.inner_add_left, CStarModule.inner_add_right, inner_smul_left_real,
    inner_smul_right_real, smul_add, smul_smul, sub_smul, one_smul]
  simp only [mul_inv_cancel₀ ht, inv_mul_cancel₀ ht, one_smul, ← sq]
  module

omit [StarOrderedRing A] in
private lemma inner_add_sub_two_eq (u v : H) :
    ⟪u + v, u + v⟫_A + ⟪u - v, u - v⟫_A = (2 : ℝ) • ⟪u, u⟫_A + (2 : ℝ) • ⟪v, v⟫_A := by
  simp only [CStarModule.inner_add_left, CStarModule.inner_add_right,
    CStarModule.inner_sub_left, CStarModule.inner_sub_right]
  rw [two_smul, two_smul]
  module

private lemma integral_inner_add_le_scale {u v : Ω → H} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    {t : ℝ} (ht : t ≠ 0) :
    ∫ ω, ⟪u ω + v ω, u ω + v ω⟫_A ∂μ ≤
      (1 + t ^ 2) • ∫ ω, ⟪u ω, u ω⟫_A ∂μ + (1 + t⁻¹ ^ 2) • ∫ ω, ⟪v ω, v ω⟫_A ∂μ := by
  have h1 : Integrable (fun ω ↦ ⟪u ω + v ω, u ω + v ω⟫_A) μ :=
    integrable_inner_of_memLp (hu.add hv) (hu.add hv)
  have huu : Integrable (fun ω ↦ ⟪u ω, u ω⟫_A) μ := integrable_inner_of_memLp hu hu
  have hvv : Integrable (fun ω ↦ ⟪v ω, v ω⟫_A) μ := integrable_inner_of_memLp hv hv
  have hle : ∀ ω, ⟪u ω + v ω, u ω + v ω⟫_A ≤
      (1 + t ^ 2) • ⟪u ω, u ω⟫_A + (1 + t⁻¹ ^ 2) • ⟪v ω, v ω⟫_A := fun ω ↦ by
    rw [← inner_add_sub_scale_eq (u ω) (v ω) ht]
    have hnn : 0 ≤ ⟪t • u ω - t⁻¹ • v ω, t • u ω - t⁻¹ • v ω⟫_A := CStarModule.inner_self_nonneg
    exact le_add_of_nonneg_right hnn
  have huu' : Integrable (fun ω ↦ (1 + t ^ 2) • ⟪u ω, u ω⟫_A) μ := huu.smul (1 + t ^ 2)
  have hvv' : Integrable (fun ω ↦ (1 + t⁻¹ ^ 2) • ⟪v ω, v ω⟫_A) μ := hvv.smul (1 + t⁻¹ ^ 2)
  have hsum : Integrable
      (fun ω ↦ (1 + t ^ 2) • ⟪u ω, u ω⟫_A + (1 + t⁻¹ ^ 2) • ⟪v ω, v ω⟫_A) μ := huu'.add hvv'
  have hint := CStarAlgebra.integral_mono h1 hsum hle
  rwa [integral_add huu' hvv', integral_smul, integral_smul] at hint

private lemma scale_sub_le_integral_inner_add {u v : Ω → H} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    {t : ℝ} (ht : t ≠ 0) :
    (1 - t ^ 2) • ∫ ω, ⟪u ω, u ω⟫_A ∂μ - (t⁻¹ ^ 2 - 1) • ∫ ω, ⟪v ω, v ω⟫_A ∂μ ≤
      ∫ ω, ⟪u ω + v ω, u ω + v ω⟫_A ∂μ := by
  have h1 : Integrable (fun ω ↦ ⟪u ω + v ω, u ω + v ω⟫_A) μ :=
    integrable_inner_of_memLp (hu.add hv) (hu.add hv)
  have huu : Integrable (fun ω ↦ ⟪u ω, u ω⟫_A) μ := integrable_inner_of_memLp hu hu
  have hvv : Integrable (fun ω ↦ ⟪v ω, v ω⟫_A) μ := integrable_inner_of_memLp hv hv
  have hle : ∀ ω, (1 - t ^ 2) • ⟪u ω, u ω⟫_A - (t⁻¹ ^ 2 - 1) • ⟪v ω, v ω⟫_A ≤
      ⟪u ω + v ω, u ω + v ω⟫_A := fun ω ↦ by
    rw [← inner_add_sub_lower_eq (u ω) (v ω) ht]
    have hnn : 0 ≤ ⟪t • u ω + t⁻¹ • v ω, t • u ω + t⁻¹ • v ω⟫_A := CStarModule.inner_self_nonneg
    exact le_add_of_nonneg_left hnn
  have huu' : Integrable (fun ω ↦ (1 - t ^ 2) • ⟪u ω, u ω⟫_A) μ := huu.smul (1 - t ^ 2)
  have hvv' : Integrable (fun ω ↦ (t⁻¹ ^ 2 - 1) • ⟪v ω, v ω⟫_A) μ := hvv.smul (t⁻¹ ^ 2 - 1)
  have hsub : Integrable
      (fun ω ↦ (1 - t ^ 2) • ⟪u ω, u ω⟫_A - (t⁻¹ ^ 2 - 1) • ⟪v ω, v ω⟫_A) μ := huu'.sub hvv'
  have hint := CStarAlgebra.integral_mono hsub h1 hle
  rwa [integral_sub huu' hvv', integral_smul, integral_smul] at hint

end SpectralOrderHelpers

/-! ### Theorem 3.1: Erratum Counterexample and Repaired Perturbation Theorem -/

section Perturbation31

/-- Counterexample refuting the linear `A / ‖K‖` perturbation bound: over `A = H = ℂ` and
`Ω = Set.Icc (0 : ℝ) 1` with Lebesgue measure, `T_ω = 1` is an integral operator frame with bounds
`1, 1`, `K = 2 • 1 ≠ 0` has `‖K‖ = 2`, and the constant scalar family `c_ω = -1 / 2` satisfies
`∫ |c_ω|² dμ = 1 / 4 < 1 / 2 = A / ‖K‖`, yet `T_ω + c_ω K = 0` is not an integral operator
frame. -/
theorem erratum_thm_3_1_linear_norm_bound :
    let T : Set.Icc (0 : ℝ) 1 → AdjointableEnd ℂ ℂ := fun _ ↦ 1
    let K : AdjointableEnd ℂ ℂ := (2 : ℂ) • (1 : AdjointableEnd ℂ ℂ)
    let c : Set.Icc (0 : ℝ) 1 → ℂ := fun _ ↦ (-1 / 2 : ℂ)
    IsIntegralOperatorFrameWithBounds measureIcc01 T 1 1 ∧
      K ≠ 0 ∧ MemLp c 2 measureIcc01 ∧
      ∫ ω, ‖c ω‖ ^ 2 ∂measureIcc01 < 1 / ‖K‖ ∧
      ¬ IsIntegralOperatorFrame measureIcc01 (fun ω ↦ T ω + c ω • K) := by
  let T : Set.Icc (0 : ℝ) 1 → AdjointableEnd ℂ ℂ := fun _ ↦ 1
  let K : AdjointableEnd ℂ ℂ := (2 : ℂ) • (1 : AdjointableEnd ℂ ℂ)
  let c : Set.Icc (0 : ℝ) 1 → ℂ := fun _ ↦ (-1 / 2 : ℂ)
  have hμ_real : measureIcc01.real Set.univ = 1 := measureIcc01_real_univ
  have hT : IsIntegralOperatorFrameWithBounds measureIcc01 T 1 1 := by
    refine ⟨one_pos, one_pos, fun _ ↦ aestronglyMeasurable_const,
      fun _ ↦ aestronglyMeasurable_const, fun x ↦ integrable_const (⟪x, x⟫_ℂ), fun x ↦ ?_⟩
    have hint : ∫ ω : Set.Icc (0 : ℝ) 1, ⟪T ω x, T ω x⟫_ℂ ∂measureIcc01 = (1 : ℝ) • ⟪x, x⟫_ℂ := by
      simp [T, integral_const, hμ_real]
    exact ⟨hint.symm.le, hint.le⟩
  have hK_ne : K ≠ 0 := by
    intro h0
    have hv := congrArg (fun f : AdjointableEnd ℂ ℂ ↦ f 1) h0
    simp [K] at hv
  have hK_norm : ‖K‖ = 2 := by
    change ‖((2 : ℂ) • (1 : AdjointableEnd ℂ ℂ)).toContinuousLinearMap‖ = 2
    rw [AdjointableMap.toContinuousLinearMap_smul, AdjointableMap.toContinuousLinearMap_one,
      norm_smul, norm_one]
    norm_num
  have hc_mem : MemLp c 2 measureIcc01 := memLp_const (-1 / 2 : ℂ)
  have hc_int : ∫ ω : Set.Icc (0 : ℝ) 1, ‖c ω‖ ^ 2 ∂measureIcc01 < 1 / ‖K‖ := by
    have hval : (fun ω : Set.Icc (0 : ℝ) 1 ↦ ‖c ω‖ ^ 2) = fun _ ↦ (1 / 4 : ℝ) := by
      funext ω
      simp [c]
      norm_num
    rw [hval, integral_const, hμ_real, hK_norm]
    norm_num
  have hzero : ∀ ω : Set.Icc (0 : ℝ) 1, T ω + c ω • K = 0 := fun ω ↦ by
    ext x
    simp only [T, c, K, AdjointableMap.add_apply, AdjointableMap.smul_apply',
      AdjointableMap.one_apply, AdjointableMap.zero_apply]
    ring
  refine ⟨hT, hK_ne, hc_mem, hc_int, ?_⟩
  rintro ⟨A', B', hA', _, _, _, _, hbounds⟩
  have h1 := (hbounds (1 : ℂ)).1
  have h0 : ∀ ω : Set.Icc (0 : ℝ) 1, (T ω + c ω • K) 1 = 0 := fun ω ↦ by
    rw [hzero ω, AdjointableMap.zero_apply]
  change A' • ⟪(1 : ℂ), 1⟫_ℂ ≤
    ∫ ω : Set.Icc (0 : ℝ) 1, ⟪(T ω + c ω • K) 1, (T ω + c ω • K) 1⟫_ℂ ∂measureIcc01 at h1
  simp_rw [h0, _root_.inner_zero_left, integral_zero, _root_.inner_self_eq_norm_sq_to_K,
    norm_one] at h1
  simp [Complex.real_smul, Complex.le_def] at h1
  linarith

/-- Repaired scalar perturbation theorem: if `T` is an integral operator frame with bounds `A₀, B`,
`K : AdjointableEnd A H` (`K ≠ 0`), and `c : Ω → ℂ` satisfies `MemLp c 2 μ` and
`∫ ω, ‖c ω‖ ^ 2 ∂μ < A₀ / ‖K‖ ^ 2`, then `fun ω ↦ T ω + c ω • K` is an integral operator frame
with bounds `(√A₀ - √R) ^ 2` and `(√B + √R) ^ 2`, where `R = ‖K‖ ^ 2 * ∫ ω, ‖c ω‖ ^ 2 ∂μ`. -/
theorem isIntegralOperatorFrame_add_scalar_mul {A H Ω : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H] [CStarModule A H] [CompleteSpace H]
    {T : Ω → AdjointableEnd A H} {A₀ B : ℝ}
    (hT : IsIntegralOperatorFrameWithBounds μ T A₀ B)
    {K : AdjointableEnd A H} (hK : K ≠ 0) {c : Ω → ℂ} (hc : MemLp c 2 μ)
    (hsmall : ∫ ω, ‖c ω‖ ^ 2 ∂μ < A₀ / ‖K‖ ^ 2) :
    let R := ‖K‖ ^ 2 * ∫ ω, ‖c ω‖ ^ 2 ∂μ
    IsIntegralOperatorFrameWithBounds μ (fun ω ↦ T ω + c ω • K)
      ((√A₀ - √R) ^ 2) ((√B + √R) ^ 2) := by
  let R : ℝ := ‖K‖ ^ 2 * ∫ ω, ‖c ω‖ ^ 2 ∂μ
  have hK_pos : 0 < ‖K‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hK)
  have hc_sq_int : Integrable (fun ω ↦ ‖c ω‖ ^ 2) μ := hc.norm.integrable_sq
  have hc_nn : 0 ≤ ∫ ω, ‖c ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hR_nn : 0 ≤ R := mul_nonneg hK_pos.le hc_nn
  have hR_lt : R < A₀ := by
    dsimp only [R]
    rw [mul_comm]
    exact (lt_div_iff₀ hK_pos).mp hsmall
  have hlo_pos : 0 < (√A₀ - √R) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr (Real.sqrt_lt_sqrt hR_nn hR_lt))
  have hhi_pos : 0 < (√B + √R) ^ 2 :=
    sq_pos_of_pos (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hT.2.1) (Real.sqrt_nonneg R))
  have hΓm : ∀ x : H, AEStronglyMeasurable (fun ω ↦ (T ω + c ω • K) x) μ := fun x ↦
    (hT.2.2.1 x).add (hc.aestronglyMeasurable.smul aestronglyMeasurable_const)
  have hΓadj : ∀ y : H, AEStronglyMeasurable (fun ω ↦ (T ω + c ω • K).adjoint y) μ := fun y ↦ by
    have heq : (fun ω ↦ (T ω + c ω • K).adjoint y) =
        fun ω ↦ (T ω).adjoint y + star (c ω) • K.adjoint y := by
      funext ω
      simp [AdjointableMap.adjoint_add, AdjointableMap.adjoint_smul]
    rw [heq]
    exact (hT.2.2.2.1 y).add
      ((continuous_star.comp_aestronglyMeasurable hc.aestronglyMeasurable).smul
        aestronglyMeasurable_const)
  have hV_mem : ∀ x : H, MemLp (fun ω ↦ c ω • K x) 2 μ := fun x ↦ by
    have hV_sm : AEStronglyMeasurable (fun ω ↦ c ω • K x) μ :=
      hc.aestronglyMeasurable.smul aestronglyMeasurable_const
    rw [memLp_two_iff_integrable_sq_norm hV_sm]
    simpa [norm_smul, mul_pow] using hc_sq_int.mul_const (‖K x‖ ^ 2)
  have hU_mem : ∀ x : H, MemLp (fun ω ↦ T ω x) 2 μ :=
    memLp_apply_of_bessel μ T hT.2.2.1 hT.2.2.2.2.1
  have hΓ_mem : ∀ x : H, MemLp (fun ω ↦ (T ω + c ω • K) x) 2 μ := fun x ↦
    (hU_mem x).add (hV_mem x)
  have hΓ_int : ∀ x : H, Integrable (fun ω ↦ ⟪(T ω + c ω • K) x, (T ω + c ω • K) x⟫_A) μ :=
    fun x ↦ integrable_inner_of_memLp (hΓ_mem x) (hΓ_mem x)
  have hV_bound : ∀ x : H, ∫ ω, ⟪c ω • K x, c ω • K x⟫_A ∂μ ≤ R • ⟪x, x⟫_A := fun x ↦ by
    have hV_int : Integrable (fun ω ↦ ⟪c ω • K x, c ω • K x⟫_A) μ :=
      integrable_inner_of_memLp (hV_mem x) (hV_mem x)
    have hpt : ∀ ω : Ω, ⟪c ω • K x, c ω • K x⟫_A ≤ (‖c ω‖ ^ 2 * ‖K‖ ^ 2) • ⟪x, x⟫_A := fun ω ↦ by
      rw [inner_smul_left_complex, inner_smul_right_complex, smul_smul, Complex.star_def]
      have hmul : starRingEnd ℂ (c ω) * c ω = ((‖c ω‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hmul, Complex.coe_smul]
      exact (smul_le_smul_of_nonneg_left (K.inner_map_self_le x) (sq_nonneg _)).trans_eq
        (smul_smul _ _ _)
    have hrhs : Integrable (fun ω ↦ (‖c ω‖ ^ 2 * ‖K‖ ^ 2) • ⟪x, x⟫_A) μ :=
      (hc_sq_int.mul_const (‖K‖ ^ 2)).smul_const ⟪x, x⟫_A
    refine (CStarAlgebra.integral_mono hV_int hrhs hpt).trans_eq ?_
    rw [integral_smul_const, integral_mul_const, mul_comm (∫ ω, ‖c ω‖ ^ 2 ∂μ) (‖K‖ ^ 2)]
  refine ⟨hlo_pos, hhi_pos, hΓm, hΓadj, hΓ_int, fun x ↦ ?_⟩
  change ((√A₀ - √R) ^ 2) • ⟪x, x⟫_A ≤
      ∫ ω, ⟪T ω x + c ω • K x, T ω x + c ω • K x⟫_A ∂μ ∧
    ∫ ω, ⟪T ω x + c ω • K x, T ω x + c ω • K x⟫_A ∂μ ≤
      ((√B + √R) ^ 2) • ⟪x, x⟫_A
  rcases hR_nn.eq_or_lt with hR0 | hR_pos
  · have hV0 : ∫ ω, ⟪c ω • K x, c ω • K x⟫_A ∂μ = 0 :=
      le_antisymm ((hV_bound x).trans_eq (by rw [← hR0, zero_smul]))
        (CStarAlgebra.integral_nonneg fun _ ↦ inner_self_nonneg)
    have hV_int : Integrable (fun ω ↦ ⟪c ω • K x, c ω • K x⟫_A) μ :=
      integrable_inner_of_memLp (hV_mem x) (hV_mem x)
    have hae : (fun ω ↦ ⟪c ω • K x, c ω • K x⟫_A) =ᵐ[μ] 0 :=
      (CStarAlgebra.integral_eq_zero_iff_of_nonneg
        (fun _ ↦ CStarModule.inner_self_nonneg) hV_int).mp hV0
    have hcon : (fun ω ↦ ⟪T ω x + c ω • K x, T ω x + c ω • K x⟫_A) =ᵐ[μ]
        fun ω ↦ ⟪T ω x, T ω x⟫_A := by
      filter_upwards [hae] with ω hω
      have hcKx : c ω • K x = 0 := inner_self.mp hω
      rw [hcKx, add_zero]
    rw [integral_congr_ae hcon, ← hR0, Real.sqrt_zero, sub_zero, add_zero,
      Real.sq_sqrt hT.1.le, Real.sq_sqrt hT.2.1.le]
    exact hT.2.2.2.2.2 x
  · refine ⟨?_, ?_⟩
    · let t : ℝ := √(√(R / A₀))
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos hR_pos hT.1))
      have ht_sq : t ^ 2 = √(R / A₀) := Real.sq_sqrt (Real.sqrt_nonneg _)
      have ht_sq_lt : t ^ 2 < 1 := by
        rw [ht_sq, Real.sqrt_lt' one_pos, one_pow, div_lt_one hT.1]
        exact hR_lt
      have ht_inv_sq : t⁻¹ ^ 2 = √(A₀ / R) := by
        rw [inv_pow, ht_sq, ← Real.sqrt_inv, inv_div]
      have h1mt : 0 ≤ 1 - t ^ 2 := sub_nonneg.mpr ht_sq_lt.le
      have hitm1 : 0 ≤ t⁻¹ ^ 2 - 1 := by
        rw [sub_nonneg, ht_inv_sq, ← Real.sqrt_one]
        exact Real.sqrt_le_sqrt ((one_le_div hR_pos).mpr hR_lt.le)
      have hcoef : (1 - t ^ 2) * A₀ - (t⁻¹ ^ 2 - 1) * R = (√A₀ - √R) ^ 2 := by
        have h1 : √(R / A₀) * A₀ = √(A₀ * R) := by
          rw [Real.sqrt_div hR_nn, div_mul_eq_mul_div]
          have hne : √A₀ ≠ 0 := (Real.sqrt_pos.mpr hT.1).ne'
          have hA_eq : A₀ = √A₀ * √A₀ := (Real.mul_self_sqrt hT.1.le).symm
          calc √R * A₀ / √A₀ = √R * (√A₀ * √A₀) / √A₀ := by rw [← hA_eq]
            _ = √R * √A₀ := by field_simp [hne]
            _ = √(A₀ * R) := by rw [mul_comm, ← Real.sqrt_mul hT.1.le]
        have h2 : √(A₀ / R) * R = √(A₀ * R) := by
          rw [Real.sqrt_div hT.1.le, div_mul_eq_mul_div]
          have hne : √R ≠ 0 := (Real.sqrt_pos.mpr hR_pos).ne'
          have hR_eq : R = √R * √R := (Real.mul_self_sqrt hR_nn).symm
          calc √A₀ * R / √R = √A₀ * (√R * √R) / √R := by rw [← hR_eq]
            _ = √A₀ * √R := by field_simp [hne]
            _ = √(A₀ * R) := (Real.sqrt_mul hT.1.le R).symm
        calc (1 - t ^ 2) * A₀ - (t⁻¹ ^ 2 - 1) * R
            = A₀ - t ^ 2 * A₀ - t⁻¹ ^ 2 * R + R := by ring
          _ = A₀ - √(A₀ * R) - √(A₀ * R) + R := by rw [ht_sq, ht_inv_sq, h1, h2]
          _ = (√A₀) ^ 2 - 2 * (√A₀ * √R) + (√R) ^ 2 := by
              rw [Real.sq_sqrt hT.1.le, Real.sq_sqrt hR_nn, Real.sqrt_mul hT.1.le R]; ring
          _ = (√A₀ - √R) ^ 2 := by ring
      have hlower := scale_sub_le_integral_inner_add (A := A) (hU_mem x) (hV_mem x) ht_pos.ne'
      have hterm1 : (1 - t ^ 2) • (A₀ • ⟪x, x⟫_A) ≤ (1 - t ^ 2) • ∫ ω, ⟪T ω x, T ω x⟫_A ∂μ :=
        smul_le_smul_of_nonneg_left (hT.2.2.2.2.2 x).1 h1mt
      have hterm2 : (t⁻¹ ^ 2 - 1) • ∫ ω, ⟪c ω • K x, c ω • K x⟫_A ∂μ ≤
          (t⁻¹ ^ 2 - 1) • (R • ⟪x, x⟫_A) :=
        smul_le_smul_of_nonneg_left (hV_bound x) hitm1
      have hcomb : ((√A₀ - √R) ^ 2) • ⟪x, x⟫_A =
          (1 - t ^ 2) • (A₀ • ⟪x, x⟫_A) - (t⁻¹ ^ 2 - 1) • (R • ⟪x, x⟫_A) := by
        rw [← hcoef, sub_smul, smul_smul, smul_smul]
      exact hcomb.symm ▸ (sub_le_sub hterm1 hterm2).trans hlower
    · let t : ℝ := √(√(R / B))
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos hR_pos hT.2.1))
      have ht_sq : t ^ 2 = √(R / B) := Real.sq_sqrt (Real.sqrt_nonneg _)
      have ht_inv_sq : t⁻¹ ^ 2 = √(B / R) := by
        rw [inv_pow, ht_sq, ← Real.sqrt_inv, inv_div]
      have hcoef : (1 + t ^ 2) * B + (1 + t⁻¹ ^ 2) * R = (√B + √R) ^ 2 := by
        have h1 : √(R / B) * B = √(B * R) := by
          rw [Real.sqrt_div hR_nn, div_mul_eq_mul_div]
          have hne : √B ≠ 0 := (Real.sqrt_pos.mpr hT.2.1).ne'
          have hB_eq : B = √B * √B := (Real.mul_self_sqrt hT.2.1.le).symm
          calc √R * B / √B = √R * (√B * √B) / √B := by rw [← hB_eq]
            _ = √R * √B := by field_simp [hne]
            _ = √(B * R) := by rw [mul_comm, ← Real.sqrt_mul hT.2.1.le]
        have h2 : √(B / R) * R = √(B * R) := by
          rw [Real.sqrt_div hT.2.1.le, div_mul_eq_mul_div]
          have hne : √R ≠ 0 := (Real.sqrt_pos.mpr hR_pos).ne'
          have hR_eq : R = √R * √R := (Real.mul_self_sqrt hR_nn).symm
          calc √B * R / √R = √B * (√R * √R) / √R := by rw [← hR_eq]
            _ = √B * √R := by field_simp [hne]
            _ = √(B * R) := (Real.sqrt_mul hT.2.1.le R).symm
        calc (1 + t ^ 2) * B + (1 + t⁻¹ ^ 2) * R
            = B + t ^ 2 * B + R + t⁻¹ ^ 2 * R := by ring
          _ = B + √(B * R) + R + √(B * R) := by rw [ht_sq, ht_inv_sq, h1, h2]
          _ = (√B) ^ 2 + 2 * (√B * √R) + (√R) ^ 2 := by
              rw [Real.sq_sqrt hT.2.1.le, Real.sq_sqrt hR_nn, Real.sqrt_mul hT.2.1.le R]; ring
          _ = (√B + √R) ^ 2 := by ring
      have hupper := integral_inner_add_le_scale (A := A) (hU_mem x) (hV_mem x) ht_pos.ne'
      have hterm1 : (1 + t ^ 2) • ∫ ω, ⟪T ω x, T ω x⟫_A ∂μ ≤ (1 + t ^ 2) • (B • ⟪x, x⟫_A) :=
        smul_le_smul_of_nonneg_left (hT.2.2.2.2.2 x).2 (by positivity)
      have hterm2 : (1 + t⁻¹ ^ 2) • ∫ ω, ⟪c ω • K x, c ω • K x⟫_A ∂μ ≤
          (1 + t⁻¹ ^ 2) • (R • ⟪x, x⟫_A) :=
        smul_le_smul_of_nonneg_left (hV_bound x) (by positivity)
      have hcomb : (1 + t ^ 2) • (B • ⟪x, x⟫_A) + (1 + t⁻¹ ^ 2) • (R • ⟪x, x⟫_A) =
          ((√B + √R) ^ 2) • ⟪x, x⟫_A := by
        rw [smul_smul, smul_smul, ← add_smul, hcoef]
      exact hupper.trans ((add_le_add hterm1 hterm2).trans_eq hcomb)

end Perturbation31

/-! ### Theorem 3.2: Positively Confined Perturbation Theorem -/

section Perturbation32

/-- Let `T` be an integral operator frame with bounds `A₀, B`, `Lam` a measurable/integrable
operator family, `a, b : Ω → ℝ` measurable positively confined families on nonempty `Ω`, and
`0 ≤ α, β < 1 / 2` satisfying the weighted integral perturbation bound `hineq`. Then `Lam` is an
integral operator frame with explicit bounds
`((1 - 2 * α) * (sInf (Set.range a)) ^ 2 / (2 * (1 + β) * (sSup (Set.range b)) ^ 2)) * A₀` and
`(2 * (1 + α) * (sSup (Set.range a)) ^ 2 / ((1 - 2 * β) * (sInf (Set.range b)) ^ 2)) * B`. -/
theorem isIntegralOperatorFrameWithBounds_of_positivelyConfined_perturbation
    {A H Ω : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [MeasurableSpace Ω] {μ : Measure Ω} [Nonempty Ω]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H] [CStarModule A H]
    {T Lam : Ω → AdjointableEnd A H} {A₀ B : ℝ}
    (hT : IsIntegralOperatorFrameWithBounds μ T A₀ B)
    (hLm : ∀ x : H, AEStronglyMeasurable (fun ω ↦ Lam ω x) μ)
    (hLadj : ∀ y : H, AEStronglyMeasurable (fun ω ↦ (Lam ω).adjoint y) μ)
    (hLint : ∀ x : H, Integrable (fun ω ↦ ⟪Lam ω x, Lam ω x⟫_A) μ)
    {a b : Ω → ℝ} (ha : IsPositivelyConfined a) (hb : IsPositivelyConfined b)
    (ham : AEStronglyMeasurable a μ) (hbm : AEStronglyMeasurable b μ)
    {α β : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1 / 2) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1 / 2)
    (hineq : ∀ x : H,
      ∫ ω, ⟪a ω • T ω x - b ω • Lam ω x, a ω • T ω x - b ω • Lam ω x⟫_A ∂μ ≤
        α • ∫ ω, ⟪a ω • T ω x, a ω • T ω x⟫_A ∂μ +
          β • ∫ ω, ⟪b ω • Lam ω x, b ω • Lam ω x⟫_A ∂μ) :
    let ma := sInf (Set.range a)
    let Ma := sSup (Set.range a)
    let mb := sInf (Set.range b)
    let Mb := sSup (Set.range b)
    IsIntegralOperatorFrameWithBounds μ Lam
      (((1 - 2 * α) * ma ^ 2 / (2 * (1 + β) * Mb ^ 2)) * A₀)
      ((2 * (1 + α) * Ma ^ 2 / ((1 - 2 * β) * mb ^ 2)) * B) := by
  let ma := sInf (Set.range a)
  let Ma := sSup (Set.range a)
  let mb := sInf (Set.range b)
  let Mb := sSup (Set.range b)
  have hma_pos : 0 < ma := ha.sInf_pos
  have hMa_pos : 0 < Ma := ha.sSup_pos
  have hmb_pos : 0 < mb := hb.sInf_pos
  have hMb_pos : 0 < Mb := hb.sSup_pos
  have h12α : 0 < 1 - 2 * α := by linarith
  have h12β : 0 < 1 - 2 * β := by linarith
  have h1α : 0 < 1 + α := by linarith
  have h1β : 0 < 1 + β := by linarith
  have hlo_pos : 0 < ((1 - 2 * α) * ma ^ 2 / (2 * (1 + β) * Mb ^ 2)) * A₀ :=
    mul_pos (div_pos (mul_pos h12α (sq_pos_of_pos hma_pos))
      (mul_pos (mul_pos two_pos h1β) (sq_pos_of_pos hMb_pos))) hT.1
  have hhi_pos : 0 < (2 * (1 + α) * Ma ^ 2 / ((1 - 2 * β) * mb ^ 2)) * B :=
    mul_pos (div_pos (mul_pos (mul_pos two_pos h1α) (sq_pos_of_pos hMa_pos))
      (mul_pos h12β (sq_pos_of_pos hmb_pos))) hT.2.1
  refine ⟨hlo_pos, hhi_pos, hLm, hLadj, hLint, fun x ↦ ?_⟩
  let u : Ω → H := fun ω ↦ a ω • T ω x
  let v : Ω → H := fun ω ↦ b ω • Lam ω x
  have hu_sm : AEStronglyMeasurable u μ := ham.smul (hT.2.2.1 x)
  have hv_sm : AEStronglyMeasurable v μ := hbm.smul (hLm x)
  have hu_mem : MemLp u 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm hu_sm]
    have hTsq : Integrable (fun ω ↦ ‖T ω x‖ ^ 2) μ := by
      simpa [CStarModule.norm_sq_eq A] using (hT.2.2.2.2.1 x).norm
    refine Integrable.mono' (hTsq.const_mul (Ma ^ 2))
      (hu_sm.norm.pow 2) (Eventually.of_forall fun ω ↦ ?_)
    have hle : |a ω| ≤ Ma := abs_le.mpr
      ⟨le_trans (neg_nonpos.mpr hMa_pos.le) (hma_pos.le.trans (ha.sInf_le ω)), ha.le_sSup ω⟩
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.mp hle).1 (abs_le.mp hle).2) (sq_nonneg _)
  have hv_mem : MemLp v 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm hv_sm]
    have hLsq : Integrable (fun ω ↦ ‖Lam ω x‖ ^ 2) μ := by
      simpa [CStarModule.norm_sq_eq A] using (hLint x).norm
    refine Integrable.mono' (hLsq.const_mul (Mb ^ 2))
      (hv_sm.norm.pow 2) (Eventually.of_forall fun ω ↦ ?_)
    have hle : |b ω| ≤ Mb := abs_le.mpr
      ⟨le_trans (neg_nonpos.mpr hMb_pos.le) (hmb_pos.le.trans (hb.sInf_le ω)), hb.le_sSup ω⟩
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.mp hle).1 (abs_le.mp hle).2) (sq_nonneg _)
  have huu_int : Integrable (fun ω ↦ ⟪u ω, u ω⟫_A) μ := integrable_inner_of_memLp hu_mem hu_mem
  have hvv_int : Integrable (fun ω ↦ ⟪v ω, v ω⟫_A) μ := integrable_inner_of_memLp hv_mem hv_mem
  have huv_int : Integrable (fun ω ↦ ⟪u ω - v ω, u ω - v ω⟫_A) μ :=
    integrable_inner_of_memLp (hu_mem.sub hv_mem) (hu_mem.sub hv_mem)
  let Iu : A := ∫ ω, ⟪u ω, u ω⟫_A ∂μ
  let Iv : A := ∫ ω, ⟪v ω, v ω⟫_A ∂μ
  let Iuv : A := ∫ ω, ⟪u ω - v ω, u ω - v ω⟫_A ∂μ
  have hIv_le : Iv ≤ (2 : ℝ) • Iu + (2 : ℝ) • Iuv := by
    have hpt : ∀ ω, ⟪v ω, v ω⟫_A ≤ (2 : ℝ) • ⟪u ω, u ω⟫_A + (2 : ℝ) • ⟪u ω - v ω, u ω - v ω⟫_A :=
      fun ω ↦ by
        have hid := inner_add_sub_two_eq (A := A) (u ω) (u ω - v ω)
        have hdiff : u ω - (u ω - v ω) = v ω := by abel
        rw [hdiff] at hid
        have h1 : ⟪v ω, v ω⟫_A ≤ ⟪u ω + (u ω - v ω), u ω + (u ω - v ω)⟫_A + ⟪v ω, v ω⟫_A :=
          le_add_of_nonneg_left (inner_self_nonneg (A := A))
        exact h1.trans_eq hid
    have huu2 : Integrable (fun ω ↦ (2 : ℝ) • ⟪u ω, u ω⟫_A) μ := huu_int.smul (2 : ℝ)
    have huv2 : Integrable (fun ω ↦ (2 : ℝ) • ⟪u ω - v ω, u ω - v ω⟫_A) μ :=
      huv_int.smul (2 : ℝ)
    have hsum : Integrable
        (fun ω ↦ (2 : ℝ) • ⟪u ω, u ω⟫_A + (2 : ℝ) • ⟪u ω - v ω, u ω - v ω⟫_A) μ :=
      huu2.add huv2
    have hint := CStarAlgebra.integral_mono hvv_int hsum hpt
    rwa [integral_add huu2 huv2, integral_smul, integral_smul] at hint
  have hIu_le : Iu ≤ (2 : ℝ) • Iuv + (2 : ℝ) • Iv := by
    have hpt : ∀ ω, ⟪u ω, u ω⟫_A ≤ (2 : ℝ) • ⟪u ω - v ω, u ω - v ω⟫_A + (2 : ℝ) • ⟪v ω, v ω⟫_A :=
      fun ω ↦ by
        have hid := inner_add_sub_two_eq (A := A) (u ω - v ω) (v ω)
        have hsum : (u ω - v ω) + v ω = u ω := sub_add_cancel _ _
        rw [hsum] at hid
        have h1 : ⟪u ω, u ω⟫_A ≤ ⟪u ω, u ω⟫_A + ⟪(u ω - v ω) - v ω, (u ω - v ω) - v ω⟫_A :=
          le_add_of_nonneg_right (inner_self_nonneg (A := A))
        exact h1.trans_eq hid
    have huv2 : Integrable (fun ω ↦ (2 : ℝ) • ⟪u ω - v ω, u ω - v ω⟫_A) μ :=
      huv_int.smul (2 : ℝ)
    have hvv2 : Integrable (fun ω ↦ (2 : ℝ) • ⟪v ω, v ω⟫_A) μ := hvv_int.smul (2 : ℝ)
    have hsum : Integrable
        (fun ω ↦ (2 : ℝ) • ⟪u ω - v ω, u ω - v ω⟫_A + (2 : ℝ) • ⟪v ω, v ω⟫_A) μ :=
      huv2.add hvv2
    have hint := CStarAlgebra.integral_mono huu_int hsum hpt
    rwa [integral_add huv2 hvv2, integral_smul, integral_smul] at hint
  have hineq' : Iuv ≤ α • Iu + β • Iv := hineq x
  have hIv_scale : (1 - 2 * β) • Iv ≤ (2 * (1 + α)) • Iu := by
    have h1 : Iv ≤ (2 : ℝ) • Iu + (2 : ℝ) • (α • Iu + β • Iv) :=
      hIv_le.trans (add_le_add le_rfl (smul_le_smul_of_nonneg_left hineq' (two_pos (α := ℝ)).le))
    rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul] at h1
    have hsub := sub_le_sub_right h1 ((2 * β) • Iv)
    rw [add_sub_cancel_right] at hsub
    have hsub_lhs : Iv - (2 * β) • Iv = (1 - 2 * β) • Iv := by
      rw [sub_smul, one_smul]
    have hadd_rhs : (2 + 2 * α : ℝ) = 2 * (1 + α) := by ring
    rwa [hsub_lhs, hadd_rhs] at hsub
  have hIu_scale : (1 - 2 * α) • Iu ≤ (2 * (1 + β)) • Iv := by
    have h1 : Iu ≤ (2 : ℝ) • (α • Iu + β • Iv) + (2 : ℝ) • Iv :=
      hIu_le.trans (add_le_add (smul_le_smul_of_nonneg_left hineq' (two_pos (α := ℝ)).le) le_rfl)
    rw [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul] at h1
    have hsub := sub_le_sub_right h1 ((2 * α) • Iu)
    have hsub_lhs : Iu - (2 * α) • Iu = (1 - 2 * α) • Iu := by
      rw [sub_smul, one_smul]
    have hsub_rhs : (2 * α) • Iu + (2 * β + 2) • Iv - (2 * α) • Iu = (2 * (1 + β)) • Iv := by
      have : (2 * β + 2 : ℝ) = 2 * (1 + β) := by ring
      rw [this]; abel
    rwa [← hsub_lhs, ← hsub_rhs]
  have hma_le_Iu : (ma ^ 2) • ∫ ω, ⟪T ω x, T ω x⟫_A ∂μ ≤ Iu := by
    have hpt : ∀ ω, (ma ^ 2) • ⟪T ω x, T ω x⟫_A ≤ ⟪u ω, u ω⟫_A := fun ω ↦ by
      dsimp only [u]
      rw [inner_smul_left_real, inner_smul_right_real, smul_smul, ← sq]
      exact smul_le_smul_of_nonneg_right
        (sq_le_sq' (by linarith [hma_pos, ha.sInf_le ω]) (ha.sInf_le ω)) inner_self_nonneg
    have hs : Integrable (fun ω ↦ (ma ^ 2) • ⟪T ω x, T ω x⟫_A) μ :=
      (hT.2.2.2.2.1 x).smul (ma ^ 2)
    have hint := CStarAlgebra.integral_mono hs huu_int hpt
    rwa [integral_smul] at hint
  have hIu_le_Ma : Iu ≤ (Ma ^ 2) • ∫ ω, ⟪T ω x, T ω x⟫_A ∂μ := by
    have hpt : ∀ ω, ⟪u ω, u ω⟫_A ≤ (Ma ^ 2) • ⟪T ω x, T ω x⟫_A := fun ω ↦ by
      dsimp only [u]
      rw [inner_smul_left_real, inner_smul_right_real, smul_smul, ← sq]
      exact smul_le_smul_of_nonneg_right
        (sq_le_sq' (by linarith [hma_pos, hMa_pos, ha.sInf_le ω]) (ha.le_sSup ω)) inner_self_nonneg
    have hs : Integrable (fun ω ↦ (Ma ^ 2) • ⟪T ω x, T ω x⟫_A) μ :=
      (hT.2.2.2.2.1 x).smul (Ma ^ 2)
    have hint := CStarAlgebra.integral_mono huu_int hs hpt
    rwa [integral_smul] at hint
  have hmb_le_Iv : (mb ^ 2) • ∫ ω, ⟪Lam ω x, Lam ω x⟫_A ∂μ ≤ Iv := by
    have hpt : ∀ ω, (mb ^ 2) • ⟪Lam ω x, Lam ω x⟫_A ≤ ⟪v ω, v ω⟫_A := fun ω ↦ by
      dsimp only [v]
      rw [inner_smul_left_real, inner_smul_right_real, smul_smul, ← sq]
      exact smul_le_smul_of_nonneg_right
        (sq_le_sq' (by linarith [hmb_pos, hb.sInf_le ω]) (hb.sInf_le ω)) inner_self_nonneg
    have hs : Integrable (fun ω ↦ (mb ^ 2) • ⟪Lam ω x, Lam ω x⟫_A) μ := (hLint x).smul (mb ^ 2)
    have hint := CStarAlgebra.integral_mono hs hvv_int hpt
    rwa [integral_smul] at hint
  have hIv_le_Mb : Iv ≤ (Mb ^ 2) • ∫ ω, ⟪Lam ω x, Lam ω x⟫_A ∂μ := by
    have hpt : ∀ ω, ⟪v ω, v ω⟫_A ≤ (Mb ^ 2) • ⟪Lam ω x, Lam ω x⟫_A := fun ω ↦ by
      dsimp only [v]
      rw [inner_smul_left_real, inner_smul_right_real, smul_smul, ← sq]
      exact smul_le_smul_of_nonneg_right
        (sq_le_sq' (by linarith [hmb_pos, hMb_pos, hb.sInf_le ω]) (hb.le_sSup ω)) inner_self_nonneg
    have hs : Integrable (fun ω ↦ (Mb ^ 2) • ⟪Lam ω x, Lam ω x⟫_A) μ := (hLint x).smul (Mb ^ 2)
    have hint := CStarAlgebra.integral_mono hvv_int hs hpt
    rwa [integral_smul] at hint
  refine ⟨?_, ?_⟩
  · have hc1 : ((1 - 2 * α) * ma ^ 2) • ∫ ω, ⟪T ω x, T ω x⟫_A ∂μ ≤
        (2 * (1 + β) * Mb ^ 2) • ∫ ω, ⟪Lam ω x, Lam ω x⟫_A ∂μ := by
      calc ((1 - 2 * α) * ma ^ 2) • ∫ ω, ⟪T ω x, T ω x⟫_A ∂μ
          = (1 - 2 * α) • ((ma ^ 2) • ∫ ω, ⟪T ω x, T ω x⟫_A ∂μ) := mul_smul _ _ _
        _ ≤ (1 - 2 * α) • Iu := smul_le_smul_of_nonneg_left hma_le_Iu h12α.le
        _ ≤ (2 * (1 + β)) • Iv := hIu_scale
        _ ≤ (2 * (1 + β)) • ((Mb ^ 2) • ∫ ω, ⟪Lam ω x, Lam ω x⟫_A ∂μ) :=
            smul_le_smul_of_nonneg_left hIv_le_Mb (by positivity)
        _ = (2 * (1 + β) * Mb ^ 2) • ∫ ω, ⟪Lam ω x, Lam ω x⟫_A ∂μ := (mul_smul _ _ _).symm
    have hden_pos : 0 < 2 * (1 + β) * Mb ^ 2 := by positivity
    have hinv := smul_le_smul_of_nonneg_left hc1 (inv_pos.mpr hden_pos).le
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hden_pos.ne', one_smul] at hinv
    let c₁ : ℝ := (1 - 2 * α) * ma ^ 2 / (2 * (1 + β) * Mb ^ 2)
    have hframe_lo := smul_le_smul_of_nonneg_left (hT.2.2.2.2.2 x).1 (show 0 ≤ c₁ by positivity)
    rw [smul_smul] at hframe_lo
    have hcoef_eq : (2 * (1 + β) * Mb ^ 2)⁻¹ * ((1 - 2 * α) * ma ^ 2) = c₁ := by
      dsimp only [c₁]; ring
    exact hframe_lo.trans (hinv.trans_eq' (by rw [hcoef_eq]))
  · have hc2 : ((1 - 2 * β) * mb ^ 2) • ∫ ω, ⟪Lam ω x, Lam ω x⟫_A ∂μ ≤
        (2 * (1 + α) * Ma ^ 2) • ∫ ω, ⟪T ω x, T ω x⟫_A ∂μ := by
      calc ((1 - 2 * β) * mb ^ 2) • ∫ ω, ⟪Lam ω x, Lam ω x⟫_A ∂μ
          = (1 - 2 * β) • ((mb ^ 2) • ∫ ω, ⟪Lam ω x, Lam ω x⟫_A ∂μ) := mul_smul _ _ _
        _ ≤ (1 - 2 * β) • Iv := smul_le_smul_of_nonneg_left hmb_le_Iv h12β.le
        _ ≤ (2 * (1 + α)) • Iu := hIv_scale
        _ ≤ (2 * (1 + α)) • ((Ma ^ 2) • ∫ ω, ⟪T ω x, T ω x⟫_A ∂μ) :=
            smul_le_smul_of_nonneg_left hIu_le_Ma (by positivity)
        _ = (2 * (1 + α) * Ma ^ 2) • ∫ ω, ⟪T ω x, T ω x⟫_A ∂μ := (mul_smul _ _ _).symm
    have hden_pos : 0 < (1 - 2 * β) * mb ^ 2 := by positivity
    have hinv := smul_le_smul_of_nonneg_left hc2 (inv_pos.mpr hden_pos).le
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hden_pos.ne', one_smul] at hinv
    let c₂ : ℝ := 2 * (1 + α) * Ma ^ 2 / ((1 - 2 * β) * mb ^ 2)
    have hframe_hi := smul_le_smul_of_nonneg_left (hT.2.2.2.2.2 x).2 (show 0 ≤ c₂ by positivity)
    rw [smul_smul] at hframe_hi
    have hcoef_eq : ((1 - 2 * β) * mb ^ 2)⁻¹ * (2 * (1 + α) * Ma ^ 2) = c₂ := by
      dsimp only [c₂]; ring
    exact (hinv.trans_eq (by rw [hcoef_eq])).trans hframe_hi

/-- Under the positively confined perturbation inequality
`∫ ω, ⟪a ω • T ω x - b ω • Lam ω x, a ω • T ω x - b ω • Lam ω x⟫_A ∂μ ≤`
`α • ∫ ω, ⟪a ω • T ω x, a ω • T ω x⟫_A ∂μ + β • ∫ ω, ⟪b ω • Lam ω x, b ω • Lam ω x⟫_A ∂μ`
with `0 ≤ α, β < 1 / 2`, `Lam` is an integral operator frame for `AdjointableEnd A H`. -/
theorem isIntegralOperatorFrame_of_positivelyConfined_perturbation
    {A H Ω : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H] [CStarModule A H]
    {T Lam : Ω → AdjointableEnd A H}
    (hT : IsIntegralOperatorFrame μ T)
    (hLm : ∀ x : H, AEStronglyMeasurable (fun ω ↦ Lam ω x) μ)
    (hLadj : ∀ y : H, AEStronglyMeasurable (fun ω ↦ (Lam ω).adjoint y) μ)
    (hLint : ∀ x : H, Integrable (fun ω ↦ ⟪Lam ω x, Lam ω x⟫_A) μ)
    {a b : Ω → ℝ} (ha : IsPositivelyConfined a) (hb : IsPositivelyConfined b)
    (ham : AEStronglyMeasurable a μ) (hbm : AEStronglyMeasurable b μ)
    {α β : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1 / 2) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1 / 2)
    (hineq : ∀ x : H,
      ∫ ω, ⟪a ω • T ω x - b ω • Lam ω x, a ω • T ω x - b ω • Lam ω x⟫_A ∂μ ≤
        α • ∫ ω, ⟪a ω • T ω x, a ω • T ω x⟫_A ∂μ +
          β • ∫ ω, ⟪b ω • Lam ω x, b ω • Lam ω x⟫_A ∂μ) :
    IsIntegralOperatorFrame μ Lam := by
  by_cases hne : Nonempty Ω
  · obtain ⟨A₀, B, hframe⟩ := hT
    exact ⟨_, _, isIntegralOperatorFrameWithBounds_of_positivelyConfined_perturbation
      hframe hLm hLadj hLint ha hb ham hbm hα₀ hα₁ hβ₀ hβ₁ hineq⟩
  · have hemp : IsEmpty Ω := not_nonempty_iff.mp hne
    obtain ⟨A₀, B, hframe⟩ := hT
    refine ⟨1, 1, one_pos, one_pos, hLm, hLadj, hLint, fun x ↦ ?_⟩
    have h0 : ⟪x, x⟫_A = 0 := by
      have hlo := (hframe.2.2.2.2.2 x).1
      rw [integral_of_isEmpty] at hlo
      have hle0 : A₀ • ⟪x, x⟫_A ≤ 0 := hlo
      have hnn : 0 ≤ A₀ • ⟪x, x⟫_A := smul_nonneg hframe.1.le inner_self_nonneg
      have hsm0 : A₀ • ⟪x, x⟫_A = 0 := le_antisymm hle0 hnn
      simpa [hframe.1.ne'] using congrArg (A₀⁻¹ • ·) hsm0
    simp [integral_of_isEmpty, h0]

end Perturbation32

/-! ### Non-Vacuity Witnesses on `DiagMat2` -/

section Witnesses

/-- Non-vacuity witness on `DiagMat2` over `[0, 1]`: perturbing `example22Family`
(`A₀ = 1 / 4`) by `c_ω = 1 / 4` and `K = 1` (`‖K‖ = 1`, `∫ |c|² = 1/16 < 1/4`) produces an
integral operator frame on `DiagMat2`. -/
theorem perturbation31_diagMat2_witness :
    let K : AdjointableEnd DiagMat2 DiagMat2 := 1
    let c : Set.Icc (0 : ℝ) 1 → ℂ := fun _ ↦ (1 / 4 : ℂ)
    IsIntegralOperatorFrame measureIcc01 (fun ω ↦ example22Family ω + c ω • K) := by
  let K : AdjointableEnd DiagMat2 DiagMat2 := 1
  let c : Set.Icc (0 : ℝ) 1 → ℂ := fun _ ↦ (1 / 4 : ℂ)
  have hμ_real : measureIcc01.real Set.univ = 1 := measureIcc01_real_univ
  have hK_ne : K ≠ 0 := by
    intro h0
    have hv := congrArg (fun f : AdjointableEnd DiagMat2 DiagMat2 ↦ (f (diagMat2 1 0)).1 0 0) h0
    simp [K] at hv
  have hK_norm : ‖K‖ = 1 := by
    change ‖(1 : AdjointableEnd DiagMat2 DiagMat2).toContinuousLinearMap‖ = 1
    rw [AdjointableMap.toContinuousLinearMap_one]
    refine le_antisymm ContinuousLinearMap.norm_id_le ?_
    have h1 : diagMat2 1 0 ≠ 0 := fun h ↦ by
      have hv := congrArg (fun X : DiagMat2 ↦ X.1 0 0) h
      simp at hv
    have hle := ContinuousLinearMap.le_opNorm (ContinuousLinearMap.id ℂ DiagMat2) (diagMat2 1 0)
    simp only [ContinuousLinearMap.id_apply] at hle
    exact le_of_mul_le_mul_right ((one_mul ‖diagMat2 1 0‖).symm ▸ hle) (norm_pos_iff.mpr h1)
  have hsmall : ∫ ω : Set.Icc (0 : ℝ) 1, ‖c ω‖ ^ 2 ∂measureIcc01 < (1 / 4 : ℝ) / ‖K‖ ^ 2 := by
    have hval : (fun ω : Set.Icc (0 : ℝ) 1 ↦ ‖c ω‖ ^ 2) = fun _ ↦ (1 / 16 : ℝ) := by
      funext ω
      simp [c]
      norm_num
    rw [hval, integral_const, hμ_real, hK_norm]
    norm_num
  exact ⟨_, _, isIntegralOperatorFrame_add_scalar_mul example22_isIntegralOperatorFrame
    hK_ne (memLp_const _) hsmall⟩

/-- Non-vacuity witness on `DiagMat2` over `[0, 1]`: applying positively confined perturbation
(`isIntegralOperatorFrame_of_positivelyConfined_perturbation`) to `example22Family` with
non-constant positively confined weights `a ω = 3 / 2 + ω / 2` and `b ω = 1 + ω / 2`,
strictly positive parameters `α = 1 / 4` and `β = 1 / 4` in `(0, 1 / 2)`, and perturbed family
`Lam ω = (3 / 2 : ℂ) • example22Family ω` recovers the integral operator frame property of `Lam`. -/
theorem perturbation32_diagMat2_witness :
    IsIntegralOperatorFrame measureIcc01 (fun ω ↦ (3 / 2 : ℂ) • example22Family ω) := by
  let Lam : Set.Icc (0 : ℝ) 1 → AdjointableEnd DiagMat2 DiagMat2 :=
    fun ω ↦ (3 / 2 : ℂ) • example22Family ω
  let a : Set.Icc (0 : ℝ) 1 → ℝ := fun ω ↦ 3 / 2 + (ω : ℝ) / 2
  let b : Set.Icc (0 : ℝ) 1 → ℝ := fun ω ↦ 1 + (ω : ℝ) / 2
  have hex := example22_isIntegralOperatorFrame
  have hLm : ∀ X : DiagMat2, AEStronglyMeasurable (fun ω ↦ Lam ω X) measureIcc01 := fun X ↦
    (hex.2.2.1 X).const_smul (3 / 2 : ℂ)
  have hLadj : ∀ Y : DiagMat2, AEStronglyMeasurable (fun ω ↦ (Lam ω).adjoint Y) measureIcc01 :=
    fun Y ↦ by
      have heq : (fun ω ↦ (Lam ω).adjoint Y) =
          fun ω ↦ star (3 / 2 : ℂ) • (example22Family ω).adjoint Y := by
        funext ω
        simp [Lam, AdjointableMap.adjoint_smul]
      rw [heq]
      exact (hex.2.2.2.1 Y).const_smul (star (3 / 2 : ℂ))
  have hLint : ∀ X : DiagMat2, Integrable (fun ω ↦ ⟪Lam ω X, Lam ω X⟫_DiagMat2) measureIcc01 :=
    fun X ↦ by
      have hconj : (starRingEnd ℂ) (3 / 2 : ℂ) = 3 / 2 := by
        simpa using Complex.conj_ofReal (3 / 2)
      have heq : (fun ω ↦ ⟪Lam ω X, Lam ω X⟫_DiagMat2) =
          fun ω ↦ (9 / 4 : ℝ) • ⟪example22Family ω X, example22Family ω X⟫_DiagMat2 := by
        funext ω
        simp only [Lam, AdjointableMap.smul_apply', inner_smul_left_complex,
          inner_smul_right_complex, Complex.star_def, smul_smul, hconj]
        rw [← Complex.coe_smul]
        norm_num
      rw [heq]
      exact (hex.2.2.2.2.1 X).smul (9 / 4 : ℝ)
  have ha : IsPositivelyConfined a :=
    ⟨⟨3 / 2, by norm_num, fun ω ↦ by dsimp only [a]; linarith [ω.2.1]⟩,
     ⟨2, fun ω ↦ by dsimp only [a]; linarith [ω.2.2]⟩⟩
  have hb : IsPositivelyConfined b :=
    ⟨⟨1, by norm_num, fun ω ↦ by dsimp only [b]; linarith [ω.2.1]⟩,
     ⟨3 / 2, fun ω ↦ by dsimp only [b]; linarith [ω.2.2]⟩⟩
  have ha_cont : Continuous a := continuous_const.add (continuous_subtype_val.div_const 2)
  have hb_cont : Continuous b := continuous_const.add (continuous_subtype_val.div_const 2)
  have ham : AEStronglyMeasurable a measureIcc01 := ha_cont.aestronglyMeasurable
  have hbm : AEStronglyMeasurable b measureIcc01 := hb_cont.aestronglyMeasurable
  refine isIntegralOperatorFrame_of_positivelyConfined_perturbation
    ⟨1 / 4, 1 / 3, hex⟩ hLm hLadj hLint ha hb ham hbm
    (α := 1 / 4) (β := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fun X ↦ ?_
  have hLamX : ∀ ω : Set.Icc (0 : ℝ) 1,
      Lam ω X = (3 / 2 : ℝ) • example22Family ω X := fun ω ↦ by
    dsimp only [Lam]
    rw [AdjointableMap.smul_apply', ← Complex.coe_smul]
    norm_num
  have h_lhs_eq : (fun ω : Set.Icc (0 : ℝ) 1 ↦
      ⟪a ω • example22Family ω X - b ω • Lam ω X,
        a ω • example22Family ω X - b ω • Lam ω X⟫_DiagMat2) =
      fun ω : Set.Icc (0 : ℝ) 1 ↦
        ((ω : ℝ) ^ 2 / 16) • ⟪example22Family ω X, example22Family ω X⟫_DiagMat2 := by
    funext ω
    have hdiff : a ω • example22Family ω X - b ω • Lam ω X =
        (-(ω : ℝ) / 4) • example22Family ω X := by
      rw [hLamX ω, smul_smul, ← sub_smul]
      congr 1
      dsimp only [a, b]
      ring
    rw [hdiff, inner_smul_left_real, inner_smul_right_real, smul_smul]
    congr 1
    ring
  have h_a_eq : (fun ω : Set.Icc (0 : ℝ) 1 ↦
      ⟪a ω • example22Family ω X, a ω • example22Family ω X⟫_DiagMat2) =
      fun ω : Set.Icc (0 : ℝ) 1 ↦
        (a ω ^ 2) • ⟪example22Family ω X, example22Family ω X⟫_DiagMat2 := by
    funext ω
    rw [inner_smul_left_real, inner_smul_right_real, smul_smul, ← sq]
  have h_b_eq : (fun ω : Set.Icc (0 : ℝ) 1 ↦
      ⟪b ω • Lam ω X, b ω • Lam ω X⟫_DiagMat2) =
      fun ω : Set.Icc (0 : ℝ) 1 ↦
        (((3 / 2 : ℝ) * b ω) ^ 2) •
          ⟪example22Family ω X, example22Family ω X⟫_DiagMat2 := by
    funext ω
    rw [hLamX ω, smul_smul, inner_smul_left_real, inner_smul_right_real, smul_smul]
    congr 1
    ring
  have hint_smul : ∀ (f : Set.Icc (0 : ℝ) 1 → ℝ) (C : ℝ),
      Continuous f → (∀ ω, |f ω| ≤ C) →
      Integrable (fun ω ↦ f ω • ⟪example22Family ω X, example22Family ω X⟫_DiagMat2)
        measureIcc01 := by
    intro f C hf hfC
    refine Integrable.mono' ((hex.2.2.2.2.1 X).norm.const_mul C)
      (hf.aestronglyMeasurable.smul (hex.2.2.2.2.1 X).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hfC ω) (norm_nonneg _)
  have hint_lhs : Integrable (fun ω : Set.Icc (0 : ℝ) 1 ↦
      ⟪a ω • example22Family ω X - b ω • Lam ω X,
        a ω • example22Family ω X - b ω • Lam ω X⟫_DiagMat2) measureIcc01 := by
    rw [h_lhs_eq]
    refine hint_smul _ (1 / 16) ((continuous_subtype_val.pow 2).div_const 16) fun ω ↦ ?_
    have h1 : (0 : ℝ) ≤ (ω : ℝ) ^ 2 / 16 := by positivity
    have h2 : (ω : ℝ) ^ 2 / 16 ≤ 1 / 16 := by nlinarith [ω.2.1, ω.2.2]
    rw [abs_of_nonneg h1]
    exact h2
  have hint_a : Integrable (fun ω : Set.Icc (0 : ℝ) 1 ↦
      ⟪a ω • example22Family ω X, a ω • example22Family ω X⟫_DiagMat2) measureIcc01 := by
    rw [h_a_eq]
    refine hint_smul _ 4 (ha_cont.pow 2) fun ω ↦ ?_
    have h1 : (0 : ℝ) ≤ a ω ^ 2 := sq_nonneg _
    have h2 : a ω ^ 2 ≤ 4 := by dsimp only [a]; nlinarith [ω.2.1, ω.2.2]
    rw [abs_of_nonneg h1]
    exact h2
  have hint_b : Integrable (fun ω : Set.Icc (0 : ℝ) 1 ↦
      ⟪b ω • Lam ω X, b ω • Lam ω X⟫_DiagMat2) measureIcc01 := by
    rw [h_b_eq]
    refine hint_smul _ 9 ((continuous_const.mul hb_cont).pow 2) fun ω ↦ ?_
    have h1 : (0 : ℝ) ≤ ((3 / 2 : ℝ) * b ω) ^ 2 := sq_nonneg _
    have h2 : ((3 / 2 : ℝ) * b ω) ^ 2 ≤ 9 := by dsimp only [b]; nlinarith [ω.2.1, ω.2.2]
    rw [abs_of_nonneg h1]
    exact h2
  have hint_a' : Integrable (fun ω : Set.Icc (0 : ℝ) 1 ↦
      (1 / 4 : ℝ) • ⟪a ω • example22Family ω X, a ω • example22Family ω X⟫_DiagMat2)
      measureIcc01 :=
    hint_a.smul (1 / 4 : ℝ)
  have hint_b' : Integrable (fun ω : Set.Icc (0 : ℝ) 1 ↦
      (1 / 4 : ℝ) • ⟪b ω • Lam ω X, b ω • Lam ω X⟫_DiagMat2) measureIcc01 :=
    hint_b.smul (1 / 4 : ℝ)
  have hint_rhs : Integrable (fun ω : Set.Icc (0 : ℝ) 1 ↦
      (1 / 4 : ℝ) • ⟪a ω • example22Family ω X, a ω • example22Family ω X⟫_DiagMat2 +
        (1 / 4 : ℝ) • ⟪b ω • Lam ω X, b ω • Lam ω X⟫_DiagMat2) measureIcc01 :=
    hint_a'.add hint_b'
  have hpt : ∀ ω : Set.Icc (0 : ℝ) 1,
      ⟪a ω • example22Family ω X - b ω • Lam ω X,
        a ω • example22Family ω X - b ω • Lam ω X⟫_DiagMat2 ≤
      (1 / 4 : ℝ) • ⟪a ω • example22Family ω X, a ω • example22Family ω X⟫_DiagMat2 +
        (1 / 4 : ℝ) • ⟪b ω • Lam ω X, b ω • Lam ω X⟫_DiagMat2 := fun ω ↦ by
    have hL : ⟪a ω • example22Family ω X - b ω • Lam ω X,
        a ω • example22Family ω X - b ω • Lam ω X⟫_DiagMat2 =
        ((ω : ℝ) ^ 2 / 16) • ⟪example22Family ω X, example22Family ω X⟫_DiagMat2 :=
      congrFun h_lhs_eq ω
    have hRa : ⟪a ω • example22Family ω X, a ω • example22Family ω X⟫_DiagMat2 =
        (a ω ^ 2) • ⟪example22Family ω X, example22Family ω X⟫_DiagMat2 :=
      congrFun h_a_eq ω
    have hRb : ⟪b ω • Lam ω X, b ω • Lam ω X⟫_DiagMat2 =
        (((3 / 2 : ℝ) * b ω) ^ 2) •
          ⟪example22Family ω X, example22Family ω X⟫_DiagMat2 :=
      congrFun h_b_eq ω
    rw [hL, hRa, hRb, smul_smul, smul_smul, ← add_smul]
    refine smul_le_smul_of_nonneg_right ?_ CStarModule.inner_self_nonneg
    dsimp only [a, b]
    nlinarith [ω.2.1, ω.2.2]
  have hint := CStarAlgebra.integral_mono hint_lhs hint_rhs hpt
  rw [integral_add hint_a' hint_b', integral_smul, integral_smul] at hint
  exact hint

end Witnesses

end Papers.arxiv_2301_07217
