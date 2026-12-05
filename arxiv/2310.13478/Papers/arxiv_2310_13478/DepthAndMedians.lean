module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis González-De La Fuente, Alicia
   Nieto-Reyes, Pedro Terán, "Statistical depth and support medians for fuzzy data",
   arXiv:2310.13478 (2023-10-20), https://arxiv.org/abs/2310.13478. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv-2310.13478/README.md.
-/

public import Papers.arxiv_2310_13478.FuzzyRandomVariable

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Fuzzy Statistical Depth Functions, Support Medians, and Depth Medians

This module formalizes Sections 2.4 and 3 together with Lemma 5.5 of Luis González-De La Fuente,
Alicia Nieto-Reyes, and Pedro Terán (*Statistical depth and support medians for fuzzy data*,
`arXiv:2310.13478v1`, 2023-10-20):

- **Fuzzy statistical depth functions (Section 2.4)**:
  - $r$-natural depth `rNaturalDepth` ($D_r$, Eq. (2)).
  - Univariate halfspace depth `univariateHalfspaceDepth` ($HD$) and fuzzy Tukey depth
    `fuzzyTukeyDepth` ($D_{FT}$, Eq. (3)).
  - Projection outlier `projectionOutlier` ($O$, Eq. (4)) and fuzzy projection depth
    `fuzzyProjectionDepth` ($D_{FP}$).
  - Modified simplicial depth `modifiedSimplicialDepth` ($D_{mS}$, Eq. (5)), fuzzy simplicial
    depth `fuzzySimplicialDepth` ($D_{FS}$, Eq. (6)), their Fubini integral formulas, and
    Lemma 5.5 (`prob_mem_Icc_iid_min_max` and `prob_mem_Icc_iid_min_max_of_hasContinuousCDF`).
- **Support medians, Grzegorzewski median, Sinova 1-median, and depth medians (Section 3)**:
  - Grzegorzewski fuzzy median `grzegorzewskiMedian` ($\med_{Gr}(\mathcal{X})$, Eq. (8)).
  - Sinova et al. 1-median representative `sinovaMedian` ($\med_{Si}(\mathcal{X})$) and 1-median
    set `oneMedianSet` ($\Med_1(\mathcal{X})$, Eq. (9)).
  - Support median set `supportMedianSet` ($\Med_s(\mathcal{X})$), membership of $\med_{Si}$ and
    $\med_{Gr}$ (Eqs. (11)–(12)), and Proposition 3.2
    (`alphaCutBody_subset_grzegorzewskiMedian_of_mem_supportMedianSet`).
  - Depth median sets `depthMedianSetOn` and `depthMedianSet` (Definition 3.4, Eq. (14)).

## Main declarations

- `rNaturalDepth`, `univariateHalfspaceDepth`, `fuzzyTukeyDepth`, `projectionOutlier`,
  `fuzzyProjectionDepth`, `modifiedSimplicialDepth`, `fuzzySimplicialDepth`: fuzzy depth
  functions of Section 2.4.
- `prob_mem_Icc_iid_min_max`, `prob_mem_Icc_iid_min_max_of_hasContinuousCDF`,
  `modifiedSimplicialDepth_eq_integral`, `fuzzySimplicialDepth_eq_iInf_integral`: Lemma 5.5 and
  Fubini integral representations for simplicial depths.
- `grzegorzewskiMedian`, `sinovaMedian`, `oneMedianSet`, `supportMedianSet`,
  `alphaCutBody_subset_grzegorzewskiMedian_of_mem_supportMedianSet`, `depthMedianSetOn`,
  `depthMedianSet`: Section 3 median constructions and Proposition 3.2.

## Source correspondence

- `Median-20231020bis.tex`:
  - Section 2.4 (lines 225–267): `rNaturalDepth`, `fuzzyTukeyDepth`,
    `projectionOutlier`, `fuzzyProjectionDepth`, `modifiedSimplicialDepth`,
    `fuzzySimplicialDepth`.
  - Section 3 (lines 283–416): `grzegorzewskiMedian`, `oneMedianSet`,
    `sinovaMedian`, `supportMedianSet`, `grzegorzewskiMedian_mem_supportMedianSet`,
    `sinovaMedian_mem_supportMedianSet`,
    `alphaCutBody_subset_grzegorzewskiMedian_of_mem_supportMedianSet` (Proposition 3.2),
    `depthMedianSetOn`, `depthMedianSet` (Definition 3.4, Eq. (14)).
  - Lemma 5.5 (lines 961–972):
    `prob_mem_Icc_iid_min_max`, `prob_mem_Icc_iid_min_max_of_hasContinuousCDF`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2310_13478

open _root_.ProbabilityTheory ProbabilityTheory

section DepthFunctions

variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The $r$-natural depth $D_r(A; \mathcal{X}) = (1 + \mathbb{E}[\rho_r(A, \mathcal{X})])^{-1}$
(`0` when the expectation is infinite), Section 2.4 (Eq. (2)). -/
@[expose] def rNaturalDepth (r : ℝ) (A : FuzzyConvexBody E) (X : Ω → FuzzyConvexBody E)
    (P : Measure Ω) : ℝ :=
  let I : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (A.rhoMetric r (X ω)) ∂P
  if I = ⊤ then 0 else (1 + I.toReal)⁻¹

/-- Definitional unfolding of `rNaturalDepth`. -/
lemma rNaturalDepth_def (r : ℝ) (A : FuzzyConvexBody E) (X : Ω → FuzzyConvexBody E)
    (P : Measure Ω) :
    rNaturalDepth r A X P =
      let I : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (A.rhoMetric r (X ω)) ∂P
      if I = ⊤ then 0 else (1 + I.toReal)⁻¹ :=
  rfl

/-- Nonnegativity of `rNaturalDepth`. -/
lemma rNaturalDepth_nonneg (r : ℝ) (A : FuzzyConvexBody E) (X : Ω → FuzzyConvexBody E)
    (P : Measure Ω) : 0 ≤ rNaturalDepth r A X P := by
  dsimp only [rNaturalDepth]
  split_ifs
  · exact le_rfl
  · positivity

/-- Upper bound `rNaturalDepth r A X P ≤ 1`. -/
lemma rNaturalDepth_le_one (r : ℝ) (A : FuzzyConvexBody E) (X : Ω → FuzzyConvexBody E)
    (P : Measure Ω) : rNaturalDepth r A X P ≤ 1 := by
  dsimp only [rNaturalDepth]
  split_ifs
  · exact zero_le_one
  · exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right ENNReal.toReal_nonneg)

/-- When `ω ↦ A.rhoMetric r (X ω)` is `P`-integrable, `rNaturalDepth` equals
`(1 + ∫ ω, A.rhoMetric r (X ω) ∂P)⁻¹`. -/
lemma rNaturalDepth_eq_inv_of_integrable {r : ℝ} {A : FuzzyConvexBody E}
    {X : Ω → FuzzyConvexBody E} {P : Measure Ω}
    (hint : Integrable (fun ω ↦ A.rhoMetric r (X ω)) P) :
    rNaturalDepth r A X P = (1 + ∫ ω, A.rhoMetric r (X ω) ∂P)⁻¹ := by
  have hnonneg : 0 ≤ᵐ[P] (fun ω ↦ A.rhoMetric r (X ω)) :=
    Filter.Eventually.of_forall fun ω ↦ FuzzyConvexBody.rhoMetric_nonneg r A (X ω)
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint hnonneg
  dsimp only [rNaturalDepth]
  rw [← hofReal, ite_eq_right_iff.mpr (fun h ↦ absurd h ENNReal.ofReal_ne_top),
    ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ FuzzyConvexBody.rhoMetric_nonneg r A (X ω))]

/-- Antitonicity of `rNaturalDepth` with respect to expected $\rho_r$ distance for integrable
candidates. -/
lemma rNaturalDepth_le_iff_integral_ge {r : ℝ} {A B : FuzzyConvexBody E}
    {X : Ω → FuzzyConvexBody E} {P : Measure Ω}
    (hA : Integrable (fun ω ↦ A.rhoMetric r (X ω)) P)
    (hB : Integrable (fun ω ↦ B.rhoMetric r (X ω)) P) :
    rNaturalDepth r A X P ≤ rNaturalDepth r B X P ↔
      ∫ ω, B.rhoMetric r (X ω) ∂P ≤ ∫ ω, A.rhoMetric r (X ω) ∂P := by
  rw [rNaturalDepth_eq_inv_of_integrable hA, rNaturalDepth_eq_inv_of_integrable hB]
  have hnnA : 0 ≤ ∫ ω, A.rhoMetric r (X ω) ∂P :=
    integral_nonneg fun ω ↦ FuzzyConvexBody.rhoMetric_nonneg r A (X ω)
  have hnnB : 0 ≤ ∫ ω, B.rhoMetric r (X ω) ∂P :=
    integral_nonneg fun ω ↦ FuzzyConvexBody.rhoMetric_nonneg r B (X ω)
  rw [inv_le_inv₀ (by linarith) (by linarith)]
  exact add_le_add_iff_left 1

/-- Univariate Tukey (halfspace) depth `HD(y; Z) = min(P(Z ≤ y), P(y ≤ Z))`. -/
@[expose] def univariateHalfspaceDepth (P : Measure Ω) (Z : Ω → ℝ) (y : ℝ) : ℝ :=
  min (P.real {ω | Z ω ≤ y}) (P.real {ω | y ≤ Z ω})

/-- Definitional unfolding of `univariateHalfspaceDepth`. -/
lemma univariateHalfspaceDepth_def (P : Measure Ω) (Z : Ω → ℝ) (y : ℝ) :
    univariateHalfspaceDepth P Z y = min (P.real {ω | Z ω ≤ y}) (P.real {ω | y ≤ Z ω}) :=
  rfl

/-- Nonnegativity of `univariateHalfspaceDepth`. -/
lemma univariateHalfspaceDepth_nonneg (P : Measure Ω) (Z : Ω → ℝ) (y : ℝ) :
    0 ≤ univariateHalfspaceDepth P Z y :=
  le_min measureReal_nonneg measureReal_nonneg

/-- Upper bound `univariateHalfspaceDepth P Z y ≤ 1` on a probability space. -/
lemma univariateHalfspaceDepth_le_one (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ) (y : ℝ) :
    univariateHalfspaceDepth P Z y ≤ 1 :=
  (min_le_left _ _).trans measureReal_le_one

/-- Every univariate median `y ∈ medianSet P Z` has `1 / 2 ≤ univariateHalfspaceDepth P Z y`. -/
lemma half_le_univariateHalfspaceDepth_of_mem_medianSet {P : Measure Ω} {Z : Ω → ℝ} {y : ℝ}
    (hy : y ∈ medianSet P Z) : 1 / 2 ≤ univariateHalfspaceDepth P Z y := by
  rw [mem_medianSet_iff, isMedian_iff] at hy
  exact le_min hy.1 hy.2

/-- Fuzzy Tukey depth $D_{FT}(A; \mathcal{X})$ (Eq. (3), line 238):
`⨅ u α, min (P.real {ω | s_{X ω}(u, α) ≤ s_A(u, α)}) (P.real {ω | s_A(u, α) ≤ s_{X ω}(u, α)})`. -/
@[expose] def fuzzyTukeyDepth (A : FuzzyConvexBody E) (X : Ω → FuzzyConvexBody E)
    (P : Measure Ω) : ℝ :=
  ⨅ (u : Metric.sphere (0 : E) 1) (α : Set.Icc (0 : ℝ) 1),
    univariateHalfspaceDepth P (fun ω ↦ (X ω).supportFun u α) (A.supportFun u α)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Definitional unfolding of `fuzzyTukeyDepth`. -/
lemma fuzzyTukeyDepth_def (A : FuzzyConvexBody E) (X : Ω → FuzzyConvexBody E) (P : Measure Ω) :
    fuzzyTukeyDepth A X P =
      ⨅ (u : Metric.sphere (0 : E) 1) (α : Set.Icc (0 : ℝ) 1),
        univariateHalfspaceDepth P (fun ω ↦ (X ω).supportFun u α) (A.supportFun u α) :=
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Nonnegativity of `fuzzyTukeyDepth`. -/
lemma fuzzyTukeyDepth_nonneg (A : FuzzyConvexBody E) (X : Ω → FuzzyConvexBody E)
    (P : Measure Ω) : 0 ≤ fuzzyTukeyDepth A X P := by
  rw [fuzzyTukeyDepth_def]
  exact Real.iInf_nonneg fun u ↦ Real.iInf_nonneg fun α ↦ univariateHalfspaceDepth_nonneg _ _ _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma nonempty_sphere_of_nontrivial [Nontrivial E] :
    Nonempty (Metric.sphere (0 : E) 1) := by
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have hpos : 0 < ‖e‖ := norm_pos_iff.mpr he
  exact ⟨⟨‖e‖⁻¹ • e, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne'])⟩⟩

private lemma nonempty_Icc_zero_one : Nonempty (Set.Icc (0 : ℝ) 1) :=
  ⟨⟨0, le_rfl, zero_le_one⟩⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise bound `fuzzyTukeyDepth A X P ≤ univariateHalfspaceDepth ...` for `[Nontrivial E]`.
-/
lemma fuzzyTukeyDepth_le_halfspaceDepth [Nontrivial E] (A : FuzzyConvexBody E)
    (X : Ω → FuzzyConvexBody E) (P : Measure Ω)
    (u : Metric.sphere (0 : E) 1) (α : Set.Icc (0 : ℝ) 1) :
    fuzzyTukeyDepth A X P ≤
      univariateHalfspaceDepth P (fun ω ↦ (X ω).supportFun u α) (A.supportFun u α) := by
  have : Nonempty (Metric.sphere (0 : E) 1) := nonempty_sphere_of_nontrivial
  have : Nonempty (Set.Icc (0 : ℝ) 1) := nonempty_Icc_zero_one
  have hbdd_u : BddBelow (Set.range fun v : Metric.sphere (0 : E) 1 ↦
      ⨅ β : Set.Icc (0 : ℝ) 1,
        univariateHalfspaceDepth P (fun ω ↦ (X ω).supportFun v β) (A.supportFun v β)) :=
    ⟨0, by
      rintro _ ⟨v, rfl⟩
      exact Real.iInf_nonneg fun β ↦ univariateHalfspaceDepth_nonneg _ _ _⟩
  have hbdd_α : BddBelow (Set.range fun β : Set.Icc (0 : ℝ) 1 ↦
      univariateHalfspaceDepth P (fun ω ↦ (X ω).supportFun u β) (A.supportFun u β)) :=
    ⟨0, by rintro _ ⟨β, rfl⟩; exact univariateHalfspaceDepth_nonneg _ _ _⟩
  rw [fuzzyTukeyDepth_def]
  exact (ciInf_le hbdd_u u).trans (ciInf_le hbdd_α α)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Lower bound equivalence for `fuzzyTukeyDepth` when `[Nontrivial E]`. -/
lemma le_fuzzyTukeyDepth_iff [Nontrivial E] {A : FuzzyConvexBody E}
    {X : Ω → FuzzyConvexBody E} {P : Measure Ω} {c : ℝ} :
    c ≤ fuzzyTukeyDepth A X P ↔
      ∀ (u : Metric.sphere (0 : E) 1) (α : Set.Icc (0 : ℝ) 1),
        c ≤ univariateHalfspaceDepth P (fun ω ↦ (X ω).supportFun u α) (A.supportFun u α) := by
  have : Nonempty (Metric.sphere (0 : E) 1) := nonempty_sphere_of_nontrivial
  have : Nonempty (Set.Icc (0 : ℝ) 1) := nonempty_Icc_zero_one
  refine ⟨fun h u α ↦ h.trans (fuzzyTukeyDepth_le_halfspaceDepth A X P u α), fun h ↦ ?_⟩
  rw [fuzzyTukeyDepth_def]
  exact le_ciInf fun u ↦ le_ciInf fun α ↦ h u α

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Upper bound `fuzzyTukeyDepth A X P ≤ 1` on a probability space when `[Nontrivial E]`. -/
lemma fuzzyTukeyDepth_le_one [Nontrivial E] (A : FuzzyConvexBody E) (X : Ω → FuzzyConvexBody E)
    (P : Measure Ω) [IsProbabilityMeasure P] : fuzzyTukeyDepth A X P ≤ 1 := by
  obtain ⟨u₀⟩ := nonempty_sphere_of_nontrivial (E := E)
  let α₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  exact (fuzzyTukeyDepth_le_halfspaceDepth A X P u₀ α₀).trans
    (univariateHalfspaceDepth_le_one P _ _)

/-- Fuzzy projection outlierness $O(A; \mathcal{X}) \in [0, \infty]$ (Eq. (4), line 248):
`⨆ u α, ENNReal.ofReal |s_A(u, α) - med(s_X(u, α))| / ENNReal.ofReal (MAD(s_X(u, α)))`. -/
@[expose] def projectionOutlier (A : FuzzyConvexBody E) (X : Ω → FuzzyConvexBody E)
    (P : Measure Ω) : ℝ≥0∞ :=
  ⨆ (u : Metric.sphere (0 : E) 1) (α : Set.Icc (0 : ℝ) 1),
    ENNReal.ofReal |A.supportFun u α - midpointMedian P (fun ω ↦ (X ω).supportFun u α)| /
      ENNReal.ofReal (mad P (fun ω ↦ (X ω).supportFun u α))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Definitional unfolding of `projectionOutlier`. -/
lemma projectionOutlier_def (A : FuzzyConvexBody E) (X : Ω → FuzzyConvexBody E)
    (P : Measure Ω) :
    projectionOutlier A X P =
      ⨆ (u : Metric.sphere (0 : E) 1) (α : Set.Icc (0 : ℝ) 1),
        ENNReal.ofReal |A.supportFun u α - midpointMedian P (fun ω ↦ (X ω).supportFun u α)| /
          ENNReal.ofReal (mad P (fun ω ↦ (X ω).supportFun u α)) :=
  rfl

/-- Fuzzy projection depth $D_{FP}(A; \mathcal{X}) = (1 + O(A; \mathcal{X}))^{-1}$ (line 246). -/
@[expose] def fuzzyProjectionDepth (A : FuzzyConvexBody E) (X : Ω → FuzzyConvexBody E)
    (P : Measure Ω) : ℝ :=
  ((1 + projectionOutlier A X P)⁻¹).toReal

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Definitional unfolding of `fuzzyProjectionDepth`. -/
lemma fuzzyProjectionDepth_def (A : FuzzyConvexBody E) (X : Ω → FuzzyConvexBody E)
    (P : Measure Ω) :
    fuzzyProjectionDepth A X P = ((1 + projectionOutlier A X P)⁻¹).toReal :=
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Nonnegativity of `fuzzyProjectionDepth`. -/
lemma fuzzyProjectionDepth_nonneg (A : FuzzyConvexBody E) (X : Ω → FuzzyConvexBody E)
    (P : Measure Ω) : 0 ≤ fuzzyProjectionDepth A X P :=
  ENNReal.toReal_nonneg

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Upper bound `fuzzyProjectionDepth A X P ≤ 1`. -/
lemma fuzzyProjectionDepth_le_one (A : FuzzyConvexBody E) (X : Ω → FuzzyConvexBody E)
    (P : Measure Ω) : fuzzyProjectionDepth A X P ≤ 1 := by
  rw [fuzzyProjectionDepth_def, ← ENNReal.toReal_one]
  refine ENNReal.toReal_mono ENNReal.one_ne_top ?_
  rw [ENNReal.inv_le_one]
  exact self_le_add_right 1 _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `fuzzyProjectionDepth A X P = 1` if and only if `projectionOutlier A X P = 0`. -/
lemma fuzzyProjectionDepth_eq_one_iff (A : FuzzyConvexBody E) (X : Ω → FuzzyConvexBody E)
    (P : Measure Ω) : fuzzyProjectionDepth A X P = 1 ↔ projectionOutlier A X P = 0 := by
  rw [fuzzyProjectionDepth_def]
  have hne_top : (1 + projectionOutlier A X P)⁻¹ ≠ ⊤ := by
    rw [ne_eq, ENNReal.inv_eq_top]
    exact (zero_lt_one.trans_le (self_le_add_right 1 _)).ne'
  rw [← ENNReal.toReal_one, ENNReal.toReal_eq_toReal_iff' hne_top ENNReal.one_ne_top,
    ENNReal.inv_eq_one]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, add_zero]⟩
  rcases eq_or_ne (projectionOutlier A X P) ⊤ with htop | hfin
  · simp [htop] at h
  · have h' := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add ENNReal.one_ne_top hfin, ENNReal.toReal_one] at h'
    rw [← ENNReal.toReal_eq_toReal_iff' hfin ENNReal.zero_ne_top, ENNReal.toReal_zero]
    linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `projectionOutlier A X P = 0` iff `A.supportFun u α = midpointMedian P (s_X(u, α))` for all
`(u, α)`. -/
lemma projectionOutlier_eq_zero_iff (A : FuzzyConvexBody E) (X : Ω → FuzzyConvexBody E)
    (P : Measure Ω) :
    projectionOutlier A X P = 0 ↔
      ∀ (u : Metric.sphere (0 : E) 1) (α : Set.Icc (0 : ℝ) 1),
        A.supportFun u α = midpointMedian P (fun ω ↦ (X ω).supportFun u α) := by
  rw [projectionOutlier_def, show (0 : ℝ≥0∞) = ⊥ from rfl, iSup_eq_bot]
  refine ⟨fun h u α ↦ ?_, fun h u ↦ ?_⟩
  · have hu := iSup_eq_bot.mp (h u) α
    rw [show (⊥ : ℝ≥0∞) = 0 from rfl, ENNReal.div_eq_zero_iff] at hu
    rcases hu with hnum | hden
    · rw [ENNReal.ofReal_eq_zero, abs_nonpos_iff, sub_eq_zero] at hnum
      exact hnum
    · exact absurd hden ENNReal.ofReal_ne_top
  · rw [iSup_eq_bot]
    intro α
    simp [h u α]

/-- Canonical product probability measure `Measure.pi (fun _ : Fin n ↦ P)` modeling `n` i.i.d.
copies of a random element on `(Ω, P)`. -/
@[expose] def iidSampleMeasure (n : ℕ) (P : Measure Ω) : Measure (Fin n → Ω) :=
  Measure.pi (fun _ : Fin n ↦ P)

/-- Definitional unfolding of `iidSampleMeasure`. -/
lemma iidSampleMeasure_def (n : ℕ) (P : Measure Ω) :
    iidSampleMeasure n P = Measure.pi (fun _ : Fin n ↦ P) :=
  rfl

/-- `iidSampleMeasure n P` is a probability measure whenever `P` is. -/
instance instIsProbabilityMeasureIidSampleMeasure (n : ℕ) (P : Measure Ω)
    [IsProbabilityMeasure P] : IsProbabilityMeasure (iidSampleMeasure n P) := by
  rw [iidSampleMeasure_def]
  infer_instance

/-- Minimum of `p + 1` i.i.d. support values `m(u, α) = min_{i} s_{X(ω_i)}(u, α)` (line 261). -/
@[expose] def simplicialMin (X : Ω → FuzzyConvexBody E) (u : E) (α : Set.Icc (0 : ℝ) 1)
    (ωs : Fin (Module.finrank ℝ E + 1) → Ω) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (X (ωs i)).supportFun u α)

/-- Maximum of `p + 1` i.i.d. support values `M(u, α) = max_{i} s_{X(ω_i)}(u, α)` (line 261). -/
@[expose] def simplicialMax (X : Ω → FuzzyConvexBody E) (u : E) (α : Set.Icc (0 : ℝ) 1)
    (ωs : Fin (Module.finrank ℝ E + 1) → Ω) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (X (ωs i)).supportFun u α)

/-- Modified simplicial depth $D_{mS}(A; \mathcal{X})$ (Eq. (5), line 259):
`E_{P_iid}[(V_p ⊗ ν){(u, α) | s_A(u, α) ∈ [m(u, α), M(u, α)]}]`. -/
@[expose] def modifiedSimplicialDepth (A : FuzzyConvexBody E) (X : Ω → FuzzyConvexBody E)
    (P : Measure Ω) : ℝ :=
  ∫ ωs, (rhoMeasure E).real {p : Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1 |
      A.supportFun p.1 p.2 ∈ Set.Icc (simplicialMin X p.1 p.2 ωs) (simplicialMax X p.1 p.2 ωs)}
    ∂iidSampleMeasure (Module.finrank ℝ E + 1) P

/-- Definitional unfolding of `modifiedSimplicialDepth`. -/
lemma modifiedSimplicialDepth_def (A : FuzzyConvexBody E) (X : Ω → FuzzyConvexBody E)
    (P : Measure Ω) :
    modifiedSimplicialDepth A X P =
      ∫ ωs, (rhoMeasure E).real {p : Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1 |
          A.supportFun p.1 p.2 ∈
            Set.Icc (simplicialMin X p.1 p.2 ωs) (simplicialMax X p.1 p.2 ωs)}
        ∂iidSampleMeasure (Module.finrank ℝ E + 1) P :=
  rfl

/-- Fuzzy simplicial depth $D_{FS}(A; \mathcal{X})$ (Eq. (6), line 265):
`inf_{u ∈ S^{p-1}} E_{P_iid}[ν{α ∈ [0, 1] | s_A(u, α) ∈ [m(u, α), M(u, α)]}]`. -/
@[expose] def fuzzySimplicialDepth (A : FuzzyConvexBody E) (X : Ω → FuzzyConvexBody E)
    (P : Measure Ω) : ℝ :=
  ⨅ u : Metric.sphere (0 : E) 1,
    ∫ ωs, ((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)).real
        {α : Set.Icc (0 : ℝ) 1 |
          A.supportFun u α ∈ Set.Icc (simplicialMin X u α ωs) (simplicialMax X u α ωs)}
      ∂iidSampleMeasure (Module.finrank ℝ E + 1) P

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Definitional unfolding of `fuzzySimplicialDepth`. -/
lemma fuzzySimplicialDepth_def (A : FuzzyConvexBody E) (X : Ω → FuzzyConvexBody E)
    (P : Measure Ω) :
    fuzzySimplicialDepth A X P =
      ⨅ u : Metric.sphere (0 : E) 1,
        ∫ ωs, ((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)).real
            {α : Set.Icc (0 : ℝ) 1 |
              A.supportFun u α ∈ Set.Icc (simplicialMin X u α ωs) (simplicialMax X u α ωs)}
          ∂iidSampleMeasure (Module.finrank ℝ E + 1) P :=
  rfl

/-- **Lemma 5.5** (González-De La Fuente et al. 2023, Proposition 5.1,
lines 961–967): For `n > 0` i.i.d. copies of a measurable real random variable `Z`, the
probability that `y` lies in `[min_i Z_i, max_i Z_i]` equals
`1 - (1 - cdf (P.map Z) y) ^ n - (cdf (P.map Z) y - P.real {ω | Z ω = y}) ^ n`. -/
theorem prob_mem_Icc_iid_min_max {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : Measurable Z) {n : ℕ} (hn : 0 < n) (y : ℝ) :
    (iidSampleMeasure n P).real
      {ωs : Fin n → Ω |
        y ∈ Set.Icc
          (Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ Z (ωs i)))
          (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ Z (ωs i)))} =
      1 - (1 - _root_.ProbabilityTheory.cdf (P.map Z) y) ^ n -
        (_root_.ProbabilityTheory.cdf (P.map Z) y - P.real {ω | Z ω = y}) ^ n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let S_target : Set (Fin n → Ω) :=
    {ωs | y ∈ Set.Icc (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ Z (ωs i)))
      (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Z (ωs i)))}
  let E_gt : Set (Fin n → Ω) := Set.univ.pi (fun _ : Fin n ↦ {ω | y < Z ω})
  let E_lt : Set (Fin n → Ω) := Set.univ.pi (fun _ : Fin n ↦ {ω | Z ω < y})
  have h_compl : S_targetᶜ = E_gt ∪ E_lt := by
    ext ωs
    simp only [S_target, E_gt, E_lt, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_Icc,
      not_and_or, not_le, Set.mem_union, Set.mem_pi, Set.mem_univ, forall_true_left,
      Finset.lt_inf'_iff, Finset.sup'_lt_iff, Finset.mem_univ]
  have h_disj : Disjoint E_gt E_lt := by
    rw [Set.disjoint_iff_forall_ne]
    rintro ωs₁ h₁ ωs₂ h₂ rfl
    have h0 : Fin n := ⟨0, hn⟩
    have hgt : y < Z (ωs₁ h0) := h₁ h0 (Set.mem_univ h0)
    have hlt : Z (ωs₁ h0) < y := h₂ h0 (Set.mem_univ h0)
    exact lt_irrefl y (hgt.trans hlt)
  have hm_gt : MeasurableSet E_gt :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_lt measurable_const hZ
  have hm_lt : MeasurableSet E_lt :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_lt hZ measurable_const
  have hm_target : MeasurableSet S_target := by
    rw [← MeasurableSet.compl_iff, h_compl]
    exact hm_gt.union hm_lt
  have hP_gt : (iidSampleMeasure n P).real E_gt = (P.real {ω | y < Z ω}) ^ n := by
    rw [iidSampleMeasure_def, Measure.real, Measure.pi_pi]
    simp [Measure.real, ENNReal.toReal_pow]
  have hP_lt : (iidSampleMeasure n P).real E_lt = (P.real {ω | Z ω < y}) ^ n := by
    rw [iidSampleMeasure_def, Measure.real, Measure.pi_pi]
    simp [Measure.real, ENNReal.toReal_pow]
  have h_sum : (iidSampleMeasure n P).real S_target +
      (iidSampleMeasure n P).real (E_gt ∪ E_lt) = 1 := by
    rw [← h_compl, ← measureReal_union disjoint_compl_right hm_target.compl
      (measure_ne_top _ _) (measure_ne_top _ _), Set.union_compl_self, probReal_univ]
  rw [measureReal_union h_disj hm_lt (measure_ne_top _ _) (measure_ne_top _ _),
    hP_gt, hP_lt] at h_sum
  have h_tail : P.real {ω | y < Z ω} = 1 - _root_.ProbabilityTheory.cdf (P.map Z) y := by
    have hle : P.real (Z ⁻¹' Set.Iic y) = _root_.ProbabilityTheory.cdf (P.map Z) y := by
      rw [_root_.ProbabilityTheory.cdf_eq_real, map_measureReal_apply hZ measurableSet_Iic]
    have hcomp : {ω | y < Z ω} = (Z ⁻¹' Set.Iic y)ᶜ := by ext ω; simp
    rw [hcomp, measureReal_compl (hZ measurableSet_Iic), probReal_univ, hle]
  have h_strict : P.real {ω | Z ω < y} =
      _root_.ProbabilityTheory.cdf (P.map Z) y - P.real {ω | Z ω = y} := by
    have hle : P.real {ω | Z ω ≤ y} = _root_.ProbabilityTheory.cdf (P.map Z) y := by
      change P.real (Z ⁻¹' Set.Iic y) = _
      rw [_root_.ProbabilityTheory.cdf_eq_real, map_measureReal_apply hZ measurableSet_Iic]
    have hsplit : {ω | Z ω < y} ∪ {ω | Z ω = y} = {ω | Z ω ≤ y} := by
      ext ω; simp [le_iff_lt_or_eq]
    have hd : Disjoint {ω | Z ω < y} {ω | Z ω = y} :=
      Set.disjoint_iff_forall_ne.mpr fun ω₁ h₁ ω₂ h₂ heq ↦ by
        subst heq; exact ne_of_lt h₁ h₂
    rw [← hle, ← hsplit, measureReal_union hd (hZ (measurableSet_singleton y))
      (measure_ne_top _ _) (measure_ne_top _ _)]
    ring
  rw [h_tail, h_strict] at h_sum
  linarith

/-- **Lemma 5.5** (continuous CDF case, lines 968–971):
When `Z` has continuous CDF under `P`, the simplicial coverage probability simplifies to
`1 - (1 - cdf (P.map Z) y) ^ n - cdf (P.map Z) y ^ n`. -/
theorem prob_mem_Icc_iid_min_max_of_hasContinuousCDF {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_cont : HasContinuousCDF Z P)
    {n : ℕ} (hn : 0 < n) (y : ℝ) :
    (iidSampleMeasure n P).real
      {ωs : Fin n → Ω |
        y ∈ Set.Icc
          (Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ Z (ωs i)))
          (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ Z (ωs i)))} =
      1 - (1 - _root_.ProbabilityTheory.cdf (P.map Z) y) ^ n -
        _root_.ProbabilityTheory.cdf (P.map Z) y ^ n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hns : NullSingletonClass (P.map Z) := hZ_cont.nullSingletonClass_map
  have hatom : P.real {ω | Z ω = y} = 0 := by
    change P.real (Z ⁻¹' {y}) = 0
    rw [← map_measureReal_apply hZ_meas (measurableSet_singleton y)]
    simp [Measure.real, hns.measure_singleton y]
  rw [prob_mem_Icc_iid_min_max hZ_meas hn y, hatom, sub_zero]

private lemma measurable_simplicialEvent_prod {X : Ω → FuzzyConvexBody E}
    (hX : IsFuzzyRandomVar X) (A : FuzzyConvexBody E) :
    MeasurableSet
      {q : (Fin (Module.finrank ℝ E + 1) → Ω) ×
            (Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1) |
        A.supportFun q.2.1 q.2.2 ∈
          Set.Icc (simplicialMin X q.2.1 q.2.2 q.1) (simplicialMax X q.2.1 q.2.2 q.1)} := by
  have hmA : Measurable (fun q : (Fin (Module.finrank ℝ E + 1) → Ω) ×
      (Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1) ↦ A.supportFun q.2.1 q.2.2) :=
    (measurable_supportFun_pair A).comp measurable_snd
  have hm_i : ∀ i : Fin (Module.finrank ℝ E + 1),
      Measurable (fun q : (Fin (Module.finrank ℝ E + 1) → Ω) ×
        (Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1) ↦
          (X (q.1 i)).supportFun q.2.1 q.2.2) := fun i ↦
    (measurable_supportFun_prod hX).comp
      (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))
  have h_eq :
      {q : (Fin (Module.finrank ℝ E + 1) → Ω) ×
            (Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1) |
        A.supportFun q.2.1 q.2.2 ∈
          Set.Icc (simplicialMin X q.2.1 q.2.2 q.1) (simplicialMax X q.2.1 q.2.2 q.1)} =
      (⋃ i : Fin (Module.finrank ℝ E + 1),
        {q | (X (q.1 i)).supportFun q.2.1 q.2.2 ≤ A.supportFun q.2.1 q.2.2}) ∩
      (⋃ i : Fin (Module.finrank ℝ E + 1),
        {q | A.supportFun q.2.1 q.2.2 ≤ (X (q.1 i)).supportFun q.2.1 q.2.2}) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, simplicialMin, simplicialMax,
      Finset.inf'_le_iff, Finset.le_sup'_iff, Finset.mem_univ, true_and,
      Set.mem_inter_iff, Set.mem_iUnion]
  rw [h_eq]
  exact (MeasurableSet.iUnion fun i ↦ measurableSet_le (hm_i i) hmA).inter
    (MeasurableSet.iUnion fun i ↦ measurableSet_le hmA (hm_i i))

/-- Fubini representation of `modifiedSimplicialDepth` (equation line 978). -/
theorem modifiedSimplicialDepth_eq_integral {X : Ω → FuzzyConvexBody E}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : IsFuzzyRandomVar X)
    (A : FuzzyConvexBody E) :
    modifiedSimplicialDepth A X P =
      ∫ p : Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1,
        (iidSampleMeasure (Module.finrank ℝ E + 1) P).real
          {ωs | A.supportFun p.1 p.2 ∈
            Set.Icc (simplicialMin X p.1 p.2 ωs) (simplicialMax X p.1 p.2 ωs)}
        ∂rhoMeasure E := by
  let S : Set ((Fin (Module.finrank ℝ E + 1) → Ω) ×
      (Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1)) :=
    {q | A.supportFun q.2.1 q.2.2 ∈
      Set.Icc (simplicialMin X q.2.1 q.2.2 q.1) (simplicialMax X q.2.1 q.2.2 q.1)}
  have hS : MeasurableSet S := measurable_simplicialEvent_prod hX A
  let P_iid := iidSampleMeasure (Module.finrank ℝ E + 1) P
  let μ := rhoMeasure E
  have h1 : ∀ ωs, μ.real {p | (ωs, p) ∈ S} =
      ∫ p, S.indicator (fun _ ↦ (1 : ℝ)) (ωs, p) ∂μ := by
    intro ωs
    have hm : MeasurableSet {p | (ωs, p) ∈ S} :=
      hS.preimage (measurable_const.prodMk measurable_id)
    change μ.real {p | (ωs, p) ∈ S} =
      ∫ p, {p | (ωs, p) ∈ S}.indicator (fun _ ↦ (1 : ℝ)) p ∂μ
    rw [integral_indicator_const (1 : ℝ) hm, smul_eq_mul, mul_one]
  have h2 : ∀ p, P_iid.real {ωs | (ωs, p) ∈ S} =
      ∫ ωs, S.indicator (fun _ ↦ (1 : ℝ)) (ωs, p) ∂P_iid := by
    intro p
    have hm : MeasurableSet {ωs | (ωs, p) ∈ S} :=
      hS.preimage (measurable_id.prodMk measurable_const)
    change P_iid.real {ωs | (ωs, p) ∈ S} =
      ∫ ωs, {ωs | (ωs, p) ∈ S}.indicator (fun _ ↦ (1 : ℝ)) ωs ∂P_iid
    rw [integral_indicator_const (1 : ℝ) hm, smul_eq_mul, mul_one]
  have hint : Integrable
      (Function.uncurry fun ωs (p : Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1) ↦
        S.indicator (fun _ ↦ (1 : ℝ)) (ωs, p)) (P_iid.prod μ) :=
    (integrable_const (1 : ℝ)).indicator hS
  rw [modifiedSimplicialDepth_def]
  have h_lhs : (∫ ωs, (rhoMeasure E).real {p : Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1 |
      A.supportFun p.1 p.2 ∈ Set.Icc (simplicialMin X p.1 p.2 ωs) (simplicialMax X p.1 p.2 ωs)}
      ∂iidSampleMeasure (Module.finrank ℝ E + 1) P) =
      ∫ ωs, (∫ p, S.indicator (fun _ ↦ (1 : ℝ)) (ωs, p) ∂μ) ∂P_iid := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ωs ↦ ?_)
    exact h1 ωs
  rw [h_lhs, integral_integral_swap hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  exact (h2 p).symm

/-- Fubini representation of `fuzzySimplicialDepth` (equation line 982). -/
theorem fuzzySimplicialDepth_eq_iInf_integral {X : Ω → FuzzyConvexBody E}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : IsFuzzyRandomVar X)
    (A : FuzzyConvexBody E) :
    fuzzySimplicialDepth A X P =
      ⨅ u : Metric.sphere (0 : E) 1,
        ∫ α : Set.Icc (0 : ℝ) 1,
          (iidSampleMeasure (Module.finrank ℝ E + 1) P).real
            {ωs | A.supportFun u α ∈
              Set.Icc (simplicialMin X u α ωs) (simplicialMax X u α ωs)}
          ∂((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)) := by
  let νIcc : Measure (Set.Icc (0 : ℝ) 1) := (volume : Measure ℝ).comap Subtype.val
  let P_iid := iidSampleMeasure (Module.finrank ℝ E + 1) P
  rw [fuzzySimplicialDepth_def]
  congr 1; ext u
  let S : Set ((Fin (Module.finrank ℝ E + 1) → Ω) × Set.Icc (0 : ℝ) 1) :=
    {q | A.supportFun u q.2 ∈
      Set.Icc (simplicialMin X u q.2 q.1) (simplicialMax X u q.2 q.1)}
  have hS : MeasurableSet S :=
    (measurable_simplicialEvent_prod hX A).preimage
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have h1 : ∀ ωs, νIcc.real {α | (ωs, α) ∈ S} =
      ∫ α, S.indicator (fun _ ↦ (1 : ℝ)) (ωs, α) ∂νIcc := by
    intro ωs
    have hm : MeasurableSet {α | (ωs, α) ∈ S} :=
      hS.preimage (measurable_const.prodMk measurable_id)
    change νIcc.real {α | (ωs, α) ∈ S} =
      ∫ α, {α | (ωs, α) ∈ S}.indicator (fun _ ↦ (1 : ℝ)) α ∂νIcc
    rw [integral_indicator_const (1 : ℝ) hm, smul_eq_mul, mul_one]
  have h2 : ∀ α, P_iid.real {ωs | (ωs, α) ∈ S} =
      ∫ ωs, S.indicator (fun _ ↦ (1 : ℝ)) (ωs, α) ∂P_iid := by
    intro α
    have hm : MeasurableSet {ωs | (ωs, α) ∈ S} :=
      hS.preimage (measurable_id.prodMk measurable_const)
    change P_iid.real {ωs | (ωs, α) ∈ S} =
      ∫ ωs, {ωs | (ωs, α) ∈ S}.indicator (fun _ ↦ (1 : ℝ)) ωs ∂P_iid
    rw [integral_indicator_const (1 : ℝ) hm, smul_eq_mul, mul_one]
  have hint : Integrable
      (Function.uncurry fun ωs (α : Set.Icc (0 : ℝ) 1) ↦
        S.indicator (fun _ ↦ (1 : ℝ)) (ωs, α)) (P_iid.prod νIcc) :=
    (integrable_const (1 : ℝ)).indicator hS
  have h_lhs : (∫ ωs, νIcc.real {α : Set.Icc (0 : ℝ) 1 |
      A.supportFun u α ∈ Set.Icc (simplicialMin X u α ωs) (simplicialMax X u α ωs)} ∂P_iid) =
      ∫ ωs, (∫ α, S.indicator (fun _ ↦ (1 : ℝ)) (ωs, α) ∂νIcc) ∂P_iid := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ωs ↦ ?_)
    exact h1 ωs
  rw [h_lhs, integral_integral_swap hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun α ↦ ?_)
  exact (h2 α).symm

end DepthFunctions

section SupportAndDepthSets

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The set of 1-medians $\Med_1(\mathcal{X})$ of $\mathcal{X} \in L^1[\mathcal{F}_c(\mathbb{R})]$
(Eq. (9), line 302). -/
@[expose] def oneMedianSet (X : Ω → FuzzyConvexBody ℝ) (P : Measure Ω) :
    Set (FuzzyConvexBody ℝ) :=
  {A : FuzzyConvexBody ℝ |
    ∀ U : FuzzyConvexBody ℝ, ∫ ω, A.rhoMetric 1 (X ω) ∂P ≤ ∫ ω, U.rhoMetric 1 (X ω) ∂P}

/-- Definitional unfolding of `oneMedianSet`. -/
lemma oneMedianSet_def (X : Ω → FuzzyConvexBody ℝ) (P : Measure Ω) :
    oneMedianSet X P = {A : FuzzyConvexBody ℝ |
      ∀ U : FuzzyConvexBody ℝ, ∫ ω, A.rhoMetric 1 (X ω) ∂P ≤ ∫ ω, U.rhoMetric 1 (X ω) ∂P} :=
  rfl

/-- Membership characterization of `oneMedianSet`. -/
@[simp, grind =]
lemma mem_oneMedianSet_iff {X : Ω → FuzzyConvexBody ℝ} {P : Measure Ω} {A : FuzzyConvexBody ℝ} :
    A ∈ oneMedianSet X P ↔
      ∀ U : FuzzyConvexBody ℝ, ∫ ω, A.rhoMetric 1 (X ω) ∂P ≤ ∫ ω, U.rhoMetric 1 (X ω) ∂P :=
  Iff.rfl

/-- Infimum characterization of `oneMedianSet` (Eq. (9)). -/
lemma mem_oneMedianSet_iff_eq_iInf {X : Ω → FuzzyConvexBody ℝ} {P : Measure Ω}
    (A : FuzzyConvexBody ℝ) :
    A ∈ oneMedianSet X P ↔
      ∫ ω, A.rhoMetric 1 (X ω) ∂P = ⨅ U : FuzzyConvexBody ℝ, ∫ ω, U.rhoMetric 1 (X ω) ∂P := by
  have : Nonempty (FuzzyConvexBody ℝ) := ⟨FuzzyConvexBody.singleton 0⟩
  have hbdd : BddBelow (Set.range fun U : FuzzyConvexBody ℝ ↦ ∫ ω, U.rhoMetric 1 (X ω) ∂P) :=
    ⟨0, by
      rintro _ ⟨U, rfl⟩
      exact integral_nonneg fun ω ↦ FuzzyConvexBody.rhoMetric_nonneg 1 U (X ω)⟩
  exact ⟨fun h ↦ le_antisymm (le_ciInf h) (ciInf_le hbdd A),
    fun h U ↦ h.le.trans (ciInf_le hbdd U)⟩

/-- The set of support medians $\Med_s(\mathcal{X})$ of $\mathcal{X} \in L^0[\mathcal{F}_c(E)]$
(Definition, lines 320–323): fuzzy sets `A` with `s_A(u, α) ∈ Med(s_X(u, α))` for all
`(u, α) ∈ S^{p-1} × [0, 1]`. -/
@[expose] def supportMedianSet (X : Ω → FuzzyConvexBody E) (P : Measure Ω) :
    Set (FuzzyConvexBody E) :=
  {A : FuzzyConvexBody E |
    ∀ (u : Metric.sphere (0 : E) 1) (α : Set.Icc (0 : ℝ) 1),
      A.supportFun u α ∈ medianSet P (fun ω ↦ (X ω).supportFun u α)}

/-- Definitional unfolding of `supportMedianSet`. -/
lemma supportMedianSet_def (X : Ω → FuzzyConvexBody E) (P : Measure Ω) :
    supportMedianSet X P = {A : FuzzyConvexBody E |
      ∀ (u : Metric.sphere (0 : E) 1) (α : Set.Icc (0 : ℝ) 1),
        A.supportFun u α ∈ medianSet P (fun ω ↦ (X ω).supportFun u α)} :=
  rfl

/-- Membership characterization of `supportMedianSet`. -/
@[simp, grind =]
lemma mem_supportMedianSet_iff {X : Ω → FuzzyConvexBody E} {P : Measure Ω}
    {A : FuzzyConvexBody E} :
    A ∈ supportMedianSet X P ↔
      ∀ (u : Metric.sphere (0 : E) 1) (α : Set.Icc (0 : ℝ) 1),
        A.supportFun u α ∈ medianSet P (fun ω ↦ (X ω).supportFun u α) :=
  Iff.rfl

/-- Depth medians $\Med_{\mathcal{J}}(\mathcal{X}; D)$ on a subset $\mathcal{J} \subseteq
\mathcal{F}_c(E)$ (Definition 3.4, Eq. (14), lines 406–414). -/
@[expose] def depthMedianSetOn (J : Set (FuzzyConvexBody E))
    (D : FuzzyConvexBody E → (Ω → FuzzyConvexBody E) → Measure Ω → ℝ)
    (X : Ω → FuzzyConvexBody E) (P : Measure Ω) : Set (FuzzyConvexBody E) :=
  {A : FuzzyConvexBody E | A ∈ J ∧ ∀ U ∈ J, D U X P ≤ D A X P}

/-- Depth medians $\Med(\mathcal{X}; D) = \Med_{\mathcal{F}_c(E)}(\mathcal{X}; D)$
(Definition 3.4, Eq. (14), line 415). -/
@[expose] def depthMedianSet (D : FuzzyConvexBody E → (Ω → FuzzyConvexBody E) → Measure Ω → ℝ)
    (X : Ω → FuzzyConvexBody E) (P : Measure Ω) : Set (FuzzyConvexBody E) :=
  depthMedianSetOn Set.univ D X P

/-- Definitional unfolding of `depthMedianSet`. -/
lemma depthMedianSet_def (D : FuzzyConvexBody E → (Ω → FuzzyConvexBody E) → Measure Ω → ℝ)
    (X : Ω → FuzzyConvexBody E) (P : Measure Ω) :
    depthMedianSet D X P =
      {A : FuzzyConvexBody E | ∀ U : FuzzyConvexBody E, D U X P ≤ D A X P} := by
  ext A
  simp [depthMedianSet, depthMedianSetOn]

/-- Membership characterization of `depthMedianSet`. -/
@[simp, grind =]
lemma mem_depthMedianSet_iff
    {D : FuzzyConvexBody E → (Ω → FuzzyConvexBody E) → Measure Ω → ℝ}
    {X : Ω → FuzzyConvexBody E} {P : Measure Ω} {A : FuzzyConvexBody E} :
    A ∈ depthMedianSet D X P ↔ ∀ U : FuzzyConvexBody E, D U X P ≤ D A X P := by
  rw [depthMedianSet_def, Set.mem_ofPred_eq]

end SupportAndDepthSets

section GrzegorzewskiAndSinova

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma neBot_nhdsWithin_Iio_Icc {α : Set.Icc (0 : ℝ) 1} (hα : 0 < α.1) :
    (𝓝[<] α).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  let δ := min (ε / 2) (α.1 / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hα)
  let β : Set.Icc (0 : ℝ) 1 :=
    ⟨α.1 - δ, by linarith [min_le_right (ε / 2) (α.1 / 2)], by linarith [α.2.2]⟩
  refine ⟨β, ?_, ?_⟩
  · change β < α; exact Subtype.mk_lt_mk.mpr (by linarith)
  · rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (by change 0 < α.1 - β.1; linarith)]
    change α.1 - (α.1 - δ) < ε
    linarith [min_le_left (ε / 2) (α.1 / 2)]

private lemma neBot_nhdsWithin_Ioi_zero_Icc :
    (𝓝[>] (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  let δ := min (ε / 2) (1 / 2 : ℝ)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  let β : Set.Icc (0 : ℝ) 1 := ⟨δ, hδ.le, by linarith [min_le_right (ε / 2) (1 / 2 : ℝ)]⟩
  refine ⟨β, ?_, ?_⟩
  · change (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) < β
    exact Subtype.mk_lt_mk.mpr hδ
  · rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (by change (0 : ℝ) - δ < 0; linarith)]
    change -(0 - δ) < ε
    linarith [min_le_left (ε / 2) (1 / 2 : ℝ)]

private lemma measurable_supportFun_real {X : Ω → FuzzyConvexBody ℝ} (hX : IsFuzzyRandomVar X)
    (u : ℝ) (α : Set.Icc (0 : ℝ) 1) :
    Measurable (fun ω ↦ (X ω).supportFun u α) :=
  measurable_supportFun_at hX u α

/-- Regularization of an antitone family `g : [0, 1] → ℝ` that enforces left-continuity on
`(0, 1]` and right-continuity at `0` while keeping every value inside `[g(1), g(0)]`. -/
private def regAntitone (g : Set.Icc (0 : ℝ) 1 → ℝ) (α : Set.Icc (0 : ℝ) 1) : ℝ :=
  if α.1 = 0 then sSup {x : ℝ | ∃ β : Set.Icc (0 : ℝ) 1, 0 < β.1 ∧ g β = x}
  else sInf {x : ℝ | ∃ β : Set.Icc (0 : ℝ) 1, β < α ∧ g β = x}

private lemma regAntitone_anti {g : Set.Icc (0 : ℝ) 1 → ℝ} (hg : Antitone g) :
    Antitone (regAntitone g) := by
  intro α₁ α₂ hα
  have hb0 : BddBelow (Set.range g) :=
    ⟨g ⟨1, zero_le_one, le_rfl⟩, by rintro _ ⟨β, rfl⟩; exact hg β.2.2⟩
  have ha0 : BddAbove (Set.range g) :=
    ⟨g ⟨0, le_rfl, zero_le_one⟩, by rintro _ ⟨β, rfl⟩; exact hg β.2.1⟩
  dsimp only [regAntitone]
  split_ifs with h2 h1 h1
  · exact le_rfl
  · have hα₁_zero : α₁.1 = 0 :=
      le_antisymm ((show α₁.1 ≤ α₂.1 from hα).trans h2.le) α₁.2.1
    exact absurd hα₁_zero h1
  · have hpos2 : 0 < α₂.1 := lt_of_le_of_ne α₂.2.1 (Ne.symm h2)
    let γ : Set.Icc (0 : ℝ) 1 := ⟨α₂.1 / 2, by positivity, by linarith [α₂.2.2]⟩
    have hγ0 : 0 < γ.1 := half_pos hpos2
    have hγα₂ : γ < α₂ := Subtype.mk_lt_mk.mpr (half_lt_self hpos2)
    have hb_lt : BddBelow {x : ℝ | ∃ β : Set.Icc (0 : ℝ) 1, β < α₂ ∧ g β = x} :=
      hb0.mono (by rintro _ ⟨β, _, rfl⟩; exact ⟨β, rfl⟩)
    have ha_pos : BddAbove {x : ℝ | ∃ β : Set.Icc (0 : ℝ) 1, 0 < β.1 ∧ g β = x} :=
      ha0.mono (by rintro _ ⟨β, _, rfl⟩; exact ⟨β, rfl⟩)
    exact (csInf_le hb_lt ⟨γ, hγα₂, rfl⟩).trans (le_csSup ha_pos ⟨γ, hγ0, rfl⟩)
  · have hpos1 : 0 < α₁.1 := lt_of_le_of_ne α₁.2.1 (Ne.symm h1)
    have hne1 : {x : ℝ | ∃ β : Set.Icc (0 : ℝ) 1, β < α₁ ∧ g β = x}.Nonempty :=
      ⟨g ⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩,
        Subtype.mk_lt_mk.mpr hpos1, rfl⟩
    have hb2 : BddBelow {x : ℝ | ∃ β : Set.Icc (0 : ℝ) 1, β < α₂ ∧ g β = x} :=
      hb0.mono (by rintro _ ⟨β, _, rfl⟩; exact ⟨β, rfl⟩)
    refine le_csInf hne1 ?_
    rintro _ ⟨β, hβα₁, rfl⟩
    exact csInf_le hb2 ⟨β, lt_of_lt_of_le hβα₁ hα, rfl⟩

private lemma regAntitone_left {g : Set.Icc (0 : ℝ) 1 → ℝ} (hg : Antitone g)
    (α : Set.Icc (0 : ℝ) 1) (hα : 0 < α.1) :
    Tendsto (regAntitone g) (𝓝[<] α) (nhds (regAntitone g α)) := by
  have hb0 : BddBelow (Set.range g) :=
    ⟨g ⟨1, zero_le_one, le_rfl⟩, by rintro _ ⟨β, rfl⟩; exact hg β.2.2⟩
  have hval : regAntitone g α = sInf {x : ℝ | ∃ β : Set.Icc (0 : ℝ) 1, β < α ∧ g β = x} := by
    dsimp [regAntitone]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hα.ne'
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with β hβ
    exact ha.trans_le (regAntitone_anti hg hβ.le)
  · rw [hval] at hb
    have hne : {x : ℝ | ∃ β : Set.Icc (0 : ℝ) 1, β < α ∧ g β = x}.Nonempty :=
      ⟨g ⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩, Subtype.mk_lt_mk.mpr hα, rfl⟩
    obtain ⟨_, ⟨β₀, hβ₀, rfl⟩, hgb⟩ :=
      (csInf_lt_iff (hb0.mono (by rintro _ ⟨δ, _, rfl⟩; exact ⟨δ, rfl⟩)) hne).mp hb
    filter_upwards [Ioo_mem_nhdsLT hβ₀] with β hβ
    have hβ_pos : 0 < β.1 := lt_of_le_of_lt β₀.2.1 hβ.1
    have hreg : regAntitone g β ≤ g β₀ := by
      dsimp [regAntitone]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hβ_pos.ne']
      exact csInf_le (hb0.mono (by rintro _ ⟨δ, _, rfl⟩; exact ⟨δ, rfl⟩)) ⟨β₀, hβ.1, rfl⟩
    exact hreg.trans_lt hgb

private lemma regAntitone_zero {g : Set.Icc (0 : ℝ) 1 → ℝ} (hg : Antitone g) :
    Tendsto (regAntitone g) (𝓝[>] ⟨0, le_rfl, zero_le_one⟩)
      (nhds (regAntitone g ⟨0, le_rfl, zero_le_one⟩)) := by
  let α₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have ha0 : BddAbove (Set.range g) := ⟨g α₀, by rintro _ ⟨β, rfl⟩; exact hg β.2.1⟩
  have hval : regAntitone g α₀ = sSup {x : ℝ | ∃ β : Set.Icc (0 : ℝ) 1, 0 < β.1 ∧ g β = x} := by
    dsimp [regAntitone, α₀]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rw [hval] at ha
    have hne : {x : ℝ | ∃ β : Set.Icc (0 : ℝ) 1, 0 < β.1 ∧ g β = x}.Nonempty :=
      ⟨g ⟨1, zero_le_one, le_rfl⟩, ⟨1, zero_le_one, le_rfl⟩, zero_lt_one, rfl⟩
    obtain ⟨_, ⟨β₀, hβ₀, rfl⟩, hga⟩ :=
      (lt_csSup_iff (ha0.mono (by rintro _ ⟨δ, _, rfl⟩; exact ⟨δ, rfl⟩)) hne).mp ha
    filter_upwards [Ioo_mem_nhdsGT (show α₀ < β₀ from Subtype.mk_lt_mk.mpr hβ₀)] with β hβ
    have hβ_pos : 0 < β.1 := hβ.1
    have hreg : g β₀ ≤ regAntitone g β := by
      dsimp [regAntitone]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hβ_pos.ne']
      have hne' : {x : ℝ | ∃ δ : Set.Icc (0 : ℝ) 1, δ < β ∧ g δ = x}.Nonempty :=
        ⟨g α₀, α₀, hβ.1, rfl⟩
      refine le_csInf hne' ?_
      rintro _ ⟨δ, hδβ, rfl⟩
      exact hg (hδβ.le.trans hβ.2.le)
    exact hga.trans_le hreg
  · filter_upwards [self_mem_nhdsWithin] with β hβ
    exact (regAntitone_anti hg hβ.le).trans_lt hb

private lemma regAntitone_eq_of_left_and_zero {g : Set.Icc (0 : ℝ) 1 → ℝ} (hg : Antitone g)
    (hleft : ∀ α : Set.Icc (0 : ℝ) 1, 0 < α.1 → Tendsto g (𝓝[<] α) (nhds (g α)))
    (hzero : Tendsto g (𝓝[>] ⟨0, le_rfl, zero_le_one⟩)
      (nhds (g ⟨0, le_rfl, zero_le_one⟩))) (α : Set.Icc (0 : ℝ) 1) :
    regAntitone g α = g α := by
  have hb0 : BddBelow (Set.range g) :=
    ⟨g ⟨1, zero_le_one, le_rfl⟩, by rintro _ ⟨β, rfl⟩; exact hg β.2.2⟩
  have ha0 : BddAbove (Set.range g) :=
    ⟨g ⟨0, le_rfl, zero_le_one⟩, by rintro _ ⟨β, rfl⟩; exact hg β.2.1⟩
  dsimp only [regAntitone]
  split_ifs with h0
  · have hα_eq : α = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext h0
    subst hα_eq
    have hne : {x : ℝ | ∃ β : Set.Icc (0 : ℝ) 1, 0 < β.1 ∧ g β = x}.Nonempty :=
      ⟨g ⟨1, zero_le_one, le_rfl⟩, ⟨1, zero_le_one, le_rfl⟩, zero_lt_one, rfl⟩
    refine le_antisymm (csSup_le hne (by rintro _ ⟨β, _, rfl⟩; exact hg β.2.1)) ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have : (𝓝[>] (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1)).NeBot :=
      neBot_nhdsWithin_Ioi_zero_Icc
    obtain ⟨β, hβ_gt, hβ_pos⟩ :=
      ((hzero.eventually (lt_mem_nhds (sub_lt_self _ hε))).and self_mem_nhdsWithin).exists
    have ha_pos : BddAbove {x : ℝ | ∃ δ : Set.Icc (0 : ℝ) 1, 0 < δ.1 ∧ g δ = x} :=
      ha0.mono (by rintro _ ⟨δ, _, rfl⟩; exact ⟨δ, rfl⟩)
    have hle := le_csSup ha_pos ⟨β, hβ_pos, rfl⟩
    linarith
  · have hpos : 0 < α.1 := lt_of_le_of_ne α.2.1 (Ne.symm h0)
    have hne : {x : ℝ | ∃ β : Set.Icc (0 : ℝ) 1, β < α ∧ g β = x}.Nonempty :=
      ⟨g ⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩, Subtype.mk_lt_mk.mpr hpos, rfl⟩
    refine le_antisymm ?_ (le_csInf hne (by rintro _ ⟨β, hβα, rfl⟩; exact hg hβα.le))
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have : (𝓝[<] α).NeBot := neBot_nhdsWithin_Iio_Icc hpos
    obtain ⟨β, hβ_gt, hβ_lt⟩ :=
      (((hleft α hpos).eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).and
        self_mem_nhdsWithin).exists
    have hb_lt : BddBelow {x : ℝ | ∃ δ : Set.Icc (0 : ℝ) 1, δ < α ∧ g δ = x} :=
      hb0.mono (by rintro _ ⟨δ, _, rfl⟩; exact ⟨δ, rfl⟩)
    have hle := csInf_le hb_lt ⟨β, hβ_lt, rfl⟩
    linarith

private lemma regAntitone_mem_medianSet {X : Ω → FuzzyConvexBody ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsFuzzyRandomVar X) (u : ℝ)
    {g : Set.Icc (0 : ℝ) 1 → ℝ} (hg_anti : Antitone g)
    (hg_med : ∀ α : Set.Icc (0 : ℝ) 1, g α ∈ medianSet P (fun ω ↦ (X ω).supportFun u α))
    (α : Set.Icc (0 : ℝ) 1) :
    regAntitone g α ∈ medianSet P (fun ω ↦ (X ω).supportFun u α) := by
  have hm := measurable_supportFun_real hX u α
  have : IsProbabilityMeasure (P.map (fun ω ↦ (X ω).supportFun u α)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  rw [medianSet_eq_Icc hm, Set.mem_Icc]
  have hlo : ∀ β : Set.Icc (0 : ℝ) 1,
      lowerMedian P (fun ω ↦ (X ω).supportFun u β) ≤ g β ∧
        g β ≤ upperMedian P (fun ω ↦ (X ω).supportFun u β) := fun β ↦ by
    have hb := hg_med β
    rw [medianSet_eq_Icc (measurable_supportFun_real hX u β), Set.mem_Icc] at hb
    exact hb
  have hb0 : BddBelow (Set.range g) :=
    ⟨g ⟨1, zero_le_one, le_rfl⟩, by rintro _ ⟨β, rfl⟩; exact hg_anti β.2.2⟩
  have ha0 : BddAbove (Set.range g) :=
    ⟨g ⟨0, le_rfl, zero_le_one⟩, by rintro _ ⟨β, rfl⟩; exact hg_anti β.2.1⟩
  dsimp only [regAntitone]
  split_ifs with h0
  · have hα_eq : α = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext h0
    subst hα_eq
    have hne : {x : ℝ | ∃ β : Set.Icc (0 : ℝ) 1, 0 < β.1 ∧ g β = x}.Nonempty :=
      ⟨g ⟨1, zero_le_one, le_rfl⟩, ⟨1, zero_le_one, le_rfl⟩, zero_lt_one, rfl⟩
    refine ⟨?_, csSup_le hne ?_⟩
    · let m := sSup {x : ℝ | ∃ β : Set.Icc (0 : ℝ) 1, 0 < β.1 ∧ g β = x}
      have hP_le :
          1 / 2 ≤ P.real {ω | (X ω).supportFun u ⟨0, le_rfl, zero_le_one⟩ ≤ m} := by
        let seq : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦
          ⟨1 / ((n + 1 : ℕ) : ℝ), by positivity,
            (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.succ_pos n)⟩
        have hseq_anti : ∀ n, seq (n + 1) ≤ seq n := fun n ↦ by
          change (seq (n + 1)).1 ≤ (seq n).1; dsimp [seq]
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_succ _)
        have hseq_lim : Tendsto seq atTop (nhds ⟨0, le_rfl, zero_le_one⟩) := by
          rw [Metric.tendsto_atTop]; intro η hη; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
          refine ⟨N, fun n hn ↦ ?_⟩
          rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (seq n).2.1)]
          change 1 / ((n + 1 : ℕ) : ℝ) - 0 < η
          have h1 : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
          push_cast at h1 hN ⊢
          linarith
        let S : ℕ → Set Ω := fun n ↦ {ω | (X ω).supportFun u (seq n) ≤ m}
        have hS_anti : Antitone S := fun k l hkl ω hω ↦
          ((X ω).supportFun_antitone u (antitone_nat_of_succ_le hseq_anti hkl)).trans hω
        have hS_inter :
            (⋂ n, S n) = {ω | (X ω).supportFun u ⟨0, le_rfl, zero_le_one⟩ ≤ m} := by
          ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq, S]
          exact ⟨fun h ↦ le_of_tendsto ((X ω).tendsto_supportFun_seq_zero u hseq_lim)
            (Filter.Eventually.of_forall h),
            fun h n ↦ ((X ω).supportFun_antitone u (seq n).2.1).trans h⟩
        have ht := (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp
          (tendsto_measure_iInter_atTop
            (fun n ↦ (measurableSet_le
              (measurable_supportFun_real hX u (seq n)) measurable_const).nullMeasurableSet)
            hS_anti ⟨0, measure_ne_top P _⟩)
        rw [hS_inter] at ht
        refine ge_of_tendsto ht (Filter.Eventually.of_forall fun n ↦ ?_)
        have ha_pos : BddAbove {x : ℝ | ∃ δ : Set.Icc (0 : ℝ) 1, 0 < δ.1 ∧ g δ = x} :=
          ha0.mono (by rintro _ ⟨δ, _, rfl⟩; exact ⟨δ, rfl⟩)
        have hg_le : g (seq n) ≤ m :=
          le_csSup ha_pos ⟨seq n, by dsimp [seq]; positivity, rfl⟩
        have hmed_n := hg_med (seq n)
        rw [mem_medianSet_iff, isMedian_iff] at hmed_n
        exact hmed_n.1.trans (measureReal_mono fun ω hω ↦ hω.trans hg_le)
      rw [lowerMedian_def, Measure.quantile_le_iff _ (by norm_num) (by norm_num),
        _root_.ProbabilityTheory.cdf_eq_real, map_measureReal_apply hm measurableSet_Iic]
      exact hP_le
    · rintro _ ⟨β, _, rfl⟩
      exact (hlo β).2.trans (upperMedian_mono (measurable_supportFun_real hX u β) hm
        fun ω ↦ (X ω).supportFun_antitone u β.2.1)
  · have hpos : 0 < α.1 := lt_of_le_of_ne α.2.1 (Ne.symm h0)
    have hne : {x : ℝ | ∃ β : Set.Icc (0 : ℝ) 1, β < α ∧ g β = x}.Nonempty :=
      ⟨g ⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩, Subtype.mk_lt_mk.mpr hpos, rfl⟩
    refine ⟨le_csInf hne ?_, ?_⟩
    · rintro _ ⟨β, hβα, rfl⟩
      exact (lowerMedian_mono hm (measurable_supportFun_real hX u β)
        fun ω ↦ (X ω).supportFun_antitone u hβα.le).trans (hlo β).1
    · let m := sInf {x : ℝ | ∃ β : Set.Icc (0 : ℝ) 1, β < α ∧ g β = x}
      have hP_ge : 1 / 2 ≤ P.real {ω | m ≤ (X ω).supportFun u α} := by
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hpos)
        let seq : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦
          ⟨max 0 (α.1 - 1 / ((n + k + 1 : ℕ) : ℝ)), le_max_left _ _, max_le zero_le_one (by
            have hpos_div : (0 : ℝ) ≤ 1 / ((n + k + 1 : ℕ) : ℝ) := by positivity
            linarith [α.2.2])⟩
        have hseq_mono : ∀ n, seq n ≤ seq (n + 1) := fun n ↦ by
          change (seq n).1 ≤ (seq (n + 1)).1; dsimp [seq]
          refine max_le_max le_rfl (sub_le_sub_left ?_ _)
          exact one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast (by omega : n + k + 1 ≤ n + 1 + k + 1))
        have hseq_lt : ∀ n, seq n < α := fun n ↦ by
          change (seq n).1 < α.1; dsimp [seq]
          have hpos_div : (0 : ℝ) < 1 / ((n + k + 1 : ℕ) : ℝ) := by positivity
          exact max_lt hpos (by linarith)
        have hseq_lim : Tendsto seq atTop (nhds α) := by
          rw [Metric.tendsto_atTop]; intro η hη; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
          refine ⟨N, fun n hn ↦ ?_⟩
          rw [Subtype.dist_eq, Real.dist_eq,
            abs_of_nonpos (sub_nonpos.mpr (show (seq n).1 ≤ α.1 from (hseq_lt n).le)), neg_sub]
          have hpos_sub : 0 ≤ α.1 - 1 / ((n + k + 1 : ℕ) : ℝ) := by
            have h1 : 1 / ((n + k + 1 : ℕ) : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) :=
              one_div_le_one_div_of_le (by positivity)
                (by exact_mod_cast (by omega : k + 1 ≤ n + k + 1))
            push_cast at hk h1 ⊢
            linarith
          change α.1 - (seq n).1 < η
          rw [show (seq n).1 = α.1 - 1 / ((n + k + 1 : ℕ) : ℝ) from max_eq_right hpos_sub]
          have h1 : 1 / ((n + k + 1 : ℕ) : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) :=
            one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast (by omega : N + 1 ≤ n + k + 1))
          push_cast at h1 hN ⊢
          linarith
        let S : ℕ → Set Ω := fun n ↦ {ω | m ≤ (X ω).supportFun u (seq n)}
        have hS_anti : Antitone S := fun l r hlr ω hω ↦
          hω.trans ((X ω).supportFun_antitone u (monotone_nat_of_le_succ hseq_mono hlr))
        have hS_inter : (⋂ n, S n) = {ω | m ≤ (X ω).supportFun u α} := by
          ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq, S]
          exact ⟨fun h ↦ ge_of_tendsto
            ((X ω).tendsto_supportFun_seq_of_le u hpos (fun n ↦ (hseq_lt n).le) hseq_lim)
            (Filter.Eventually.of_forall h),
            fun h n ↦ h.trans ((X ω).supportFun_antitone u (hseq_lt n).le)⟩
        have ht := (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp
          (tendsto_measure_iInter_atTop
            (fun n ↦ (measurableSet_le measurable_const
              (measurable_supportFun_real hX u (seq n))).nullMeasurableSet)
            hS_anti ⟨0, measure_ne_top P _⟩)
        rw [hS_inter] at ht
        refine ge_of_tendsto ht (Filter.Eventually.of_forall fun n ↦ ?_)
        have hb_lt : BddBelow {x : ℝ | ∃ δ : Set.Icc (0 : ℝ) 1, δ < α ∧ g δ = x} :=
          hb0.mono (by rintro _ ⟨δ, _, rfl⟩; exact ⟨δ, rfl⟩)
        have hm_le : m ≤ g (seq n) := csInf_le hb_lt ⟨seq n, hseq_lt n, rfl⟩
        have hmed_n := hg_med (seq n)
        rw [mem_medianSet_iff, isMedian_iff] at hmed_n
        exact hmed_n.2.trans (measureReal_mono fun ω hω ↦ hm_le.trans hω)
      rw [upperMedian_def, Measure.le_upperQuantile_iff _ (by norm_num) (by norm_num),
        map_measureReal_apply hm measurableSet_Iio]
      change P.real ((fun ω ↦ (X ω).supportFun u α) ⁻¹' Set.Iio m) ≤ 1 / 2
      have hcomp : ((fun ω ↦ (X ω).supportFun u α) ⁻¹' Set.Iio m)ᶜ =
          {ω | m ≤ (X ω).supportFun u α} := by ext ω; simp
      have h_eq : P.real ((fun ω ↦ (X ω).supportFun u α) ⁻¹' Set.Iio m) =
          1 - P.real {ω | m ≤ (X ω).supportFun u α} := by
        rw [← hcomp, measureReal_compl (hm measurableSet_Iio), probReal_univ]
        ring
      linarith

private lemma neg_regAntitone_le_regAntitone {gL gU : Set.Icc (0 : ℝ) 1 → ℝ}
    (hgL : Antitone gL) (hgU : Antitone gU) (hpt : ∀ β, -gL β ≤ gU β)
    (α : Set.Icc (0 : ℝ) 1) :
    -regAntitone gL α ≤ regAntitone gU α := by
  have hbL : BddBelow (Set.range gL) :=
    ⟨gL ⟨1, zero_le_one, le_rfl⟩, by rintro _ ⟨β, rfl⟩; exact hgL β.2.2⟩
  have haL : BddAbove (Set.range gL) :=
    ⟨gL ⟨0, le_rfl, zero_le_one⟩, by rintro _ ⟨β, rfl⟩; exact hgL β.2.1⟩
  have hbU : BddBelow (Set.range gU) :=
    ⟨gU ⟨1, zero_le_one, le_rfl⟩, by rintro _ ⟨β, rfl⟩; exact hgU β.2.2⟩
  have haU : BddAbove (Set.range gU) :=
    ⟨gU ⟨0, le_rfl, zero_le_one⟩, by rintro _ ⟨β, rfl⟩; exact hgU β.2.1⟩
  dsimp only [regAntitone]
  split_ifs with h0
  · let β₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
    have haL_pos : BddAbove {x : ℝ | ∃ β : Set.Icc (0 : ℝ) 1, 0 < β.1 ∧ gL β = x} :=
      haL.mono (by rintro _ ⟨β, _, rfl⟩; exact ⟨β, rfl⟩)
    have haU_pos : BddAbove {x : ℝ | ∃ β : Set.Icc (0 : ℝ) 1, 0 < β.1 ∧ gU β = x} :=
      haU.mono (by rintro _ ⟨β, _, rfl⟩; exact ⟨β, rfl⟩)
    have hL : gL β₁ ≤ sSup {x : ℝ | ∃ β : Set.Icc (0 : ℝ) 1, 0 < β.1 ∧ gL β = x} :=
      le_csSup haL_pos ⟨β₁, zero_lt_one, rfl⟩
    have hU : gU β₁ ≤ sSup {x : ℝ | ∃ β : Set.Icc (0 : ℝ) 1, 0 < β.1 ∧ gU β = x} :=
      le_csSup haU_pos ⟨β₁, zero_lt_one, rfl⟩
    linarith [hpt β₁]
  · have hpos : 0 < α.1 := lt_of_le_of_ne α.2.1 (Ne.symm h0)
    have hneL : {x : ℝ | ∃ β : Set.Icc (0 : ℝ) 1, β < α ∧ gL β = x}.Nonempty :=
      ⟨gL ⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩, Subtype.mk_lt_mk.mpr hpos, rfl⟩
    have hneU : {x : ℝ | ∃ β : Set.Icc (0 : ℝ) 1, β < α ∧ gU β = x}.Nonempty :=
      ⟨gU ⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩, Subtype.mk_lt_mk.mpr hpos, rfl⟩
    refine le_csInf hneU ?_
    rintro _ ⟨β₂, _, rfl⟩
    rw [neg_le]
    refine le_csInf hneL ?_
    rintro _ ⟨β₁, _, rfl⟩
    have h1 : gL (max β₁ β₂) ≤ gL β₁ := hgL (le_max_left β₁ β₂)
    have h2 : gU (max β₁ β₂) ≤ gU β₂ := hgU (le_max_right β₁ β₂)
    linarith [hpt (max β₁ β₂)]

/-- Grzegorzewski's fuzzy median $\med_{Gr}(\mathcal{X}) \in \mathcal{F}_c(\mathbb{R})$
(Eq. (8), lines 290–294), constructed from the upper/lower median level endpoints. -/
def grzegorzewskiMedian (X : Ω → FuzzyConvexBody ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : IsFuzzyRandomVar X) : FuzzyConvexBody ℝ :=
  let gL : Set.Icc (0 : ℝ) 1 → ℝ := fun α ↦ upperMedian P (fun ω ↦ (X ω).supportFun (-1) α)
  let gU : Set.Icc (0 : ℝ) 1 → ℝ := fun α ↦ upperMedian P (fun ω ↦ (X ω).supportFun 1 α)
  have hgL_anti : Antitone gL := fun α β hαβ ↦
    upperMedian_mono (measurable_supportFun_real hX (-1) β)
      (measurable_supportFun_real hX (-1) α) fun ω ↦ (X ω).supportFun_antitone (-1) hαβ
  have hgU_anti : Antitone gU := fun α β hαβ ↦
    upperMedian_mono (measurable_supportFun_real hX 1 β)
      (measurable_supportFun_real hX 1 α) fun ω ↦ (X ω).supportFun_antitone 1 hαβ
  have hle : ∀ α, -regAntitone gL α ≤ regAntitone gU α :=
    neg_regAntitone_le_regAntitone hgL_anti hgU_anti fun β ↦ by
      dsimp only [gL, gU]
      rw [← lowerMedian_neg (measurable_supportFun_real hX (-1) β)]
      exact (lowerMedian_mono (measurable_supportFun_real hX (-1) β).neg
        (measurable_supportFun_real hX 1 β) fun ω ↦
          (X ω).neg_supportFun_neg_one_le_supportFun_one β).trans lowerMedian_le_upperMedian
  FuzzyConvexBody.ofEndpointFamily
    (fun α ↦ -regAntitone gL α) (fun α ↦ regAntitone gU α)
    hle (regAntitone_anti hgL_anti).neg (regAntitone_anti hgU_anti)
    (fun α hα ↦ (regAntitone_left hgL_anti α hα).neg) (regAntitone_left hgU_anti)
    (regAntitone_zero hgL_anti).neg (regAntitone_zero hgU_anti)

/-- Grzegorzewski's fuzzy median belongs to `supportMedianSet X P` (Eq. (12), line 330). -/
theorem grzegorzewskiMedian_mem_supportMedianSet (X : Ω → FuzzyConvexBody ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : IsFuzzyRandomVar X) :
    grzegorzewskiMedian X P hX ∈ supportMedianSet X P := by
  rw [mem_supportMedianSet_iff]
  intro u α
  have hu : (u : ℝ) = 1 ∨ (u : ℝ) = -1 := by
    have hnorm := mem_sphere_zero_iff_norm.mp u.2
    rw [Real.norm_eq_abs, abs_eq zero_le_one] at hnorm
    exact hnorm
  rcases hu with hu1 | hu_neg1
  · have hu_eq : u = ⟨1, by simp⟩ := Subtype.ext hu1
    rw [hu_eq, grzegorzewskiMedian, FuzzyConvexBody.supportFun_one_ofEndpointFamily]
    exact regAntitone_mem_medianSet hX 1
      (fun a b hab ↦ upperMedian_mono (measurable_supportFun_real hX 1 b)
        (measurable_supportFun_real hX 1 a) fun ω ↦ (X ω).supportFun_antitone 1 hab)
      (fun β ↦ upperMedian_mem_medianSet (measurable_supportFun_real hX 1 β)) α
  · have hu_eq : u = ⟨-1, by simp⟩ := Subtype.ext hu_neg1
    rw [hu_eq, grzegorzewskiMedian, FuzzyConvexBody.supportFun_neg_one_ofEndpointFamily, neg_neg]
    exact regAntitone_mem_medianSet hX (-1)
      (fun a b hab ↦ upperMedian_mono (measurable_supportFun_real hX (-1) b)
        (measurable_supportFun_real hX (-1) a) fun ω ↦ (X ω).supportFun_antitone (-1) hab)
      (fun β ↦ upperMedian_mem_medianSet (measurable_supportFun_real hX (-1) β)) α

private lemma tendsto_upperMedian_supportFun_Iio {X : Ω → FuzzyConvexBody ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsFuzzyRandomVar X) (u : ℝ)
    {α : Set.Icc (0 : ℝ) 1} (hα : 0 < α.1) :
    Tendsto (fun β : Set.Icc (0 : ℝ) 1 ↦ upperMedian P (fun ω ↦ (X ω).supportFun u β))
      (𝓝[<] α) (nhds (upperMedian P (fun ω ↦ (X ω).supportFun u α))) := by
  let g : Set.Icc (0 : ℝ) 1 → ℝ := fun β ↦ upperMedian P (fun ω ↦ (X ω).supportFun u β)
  have hg_anti : Antitone g := fun a b hab ↦
    upperMedian_mono (measurable_supportFun_real hX u b)
      (measurable_supportFun_real hX u a) fun ω ↦ (X ω).supportFun_antitone u hab
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hα)
  let seq : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨max 0 (α.1 - 1 / ((n + k + 1 : ℕ) : ℝ)), le_max_left _ _, max_le zero_le_one (by
      have hpos_div : (0 : ℝ) ≤ 1 / ((n + k + 1 : ℕ) : ℝ) := by positivity
      linarith [α.2.2])⟩
  have hseq_mono : ∀ n, seq n ≤ seq (n + 1) := fun n ↦ by
    change (seq n).1 ≤ (seq (n + 1)).1; dsimp [seq]
    refine max_le_max le_rfl (sub_le_sub_left ?_ _)
    exact one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (by omega : n + k + 1 ≤ n + 1 + k + 1))
  have hseq_le : ∀ n, seq n ≤ α := fun n ↦ by
    change (seq n).1 ≤ α.1; dsimp [seq]
    have hpos_div : (0 : ℝ) ≤ 1 / ((n + k + 1 : ℕ) : ℝ) := by positivity
    exact max_le α.2.1 (by linarith)
  have hseq_lim : Tendsto seq atTop (nhds α) := by
    rw [Metric.tendsto_atTop]; intro η hη; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr (show (seq n).1 ≤ α.1 from hseq_le n)), neg_sub]
    have hpos_sub : 0 ≤ α.1 - 1 / ((n + k + 1 : ℕ) : ℝ) := by
      have h1 : 1 / ((n + k + 1 : ℕ) : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast (by omega : k + 1 ≤ n + k + 1))
      push_cast at hk h1 ⊢
      linarith
    change α.1 - (seq n).1 < η
    rw [show (seq n).1 = α.1 - 1 / ((n + k + 1 : ℕ) : ℝ) from max_eq_right hpos_sub]
    have h1 : 1 / ((n + k + 1 : ℕ) : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (by omega : N + 1 ≤ n + k + 1))
    push_cast at h1 hN ⊢
    linarith
  have hlim_g := tendsto_upperMedian_of_antitone (P := P)
    (fun n ↦ measurable_supportFun_real hX u (seq n))
    (measurable_supportFun_real hX u α)
    (fun n ω ↦ (X ω).supportFun_antitone u (hseq_mono n))
    (fun n ω ↦ (X ω).supportFun_antitone u (hseq_le n))
    (fun ω ↦ (X ω).tendsto_supportFun_seq_of_le u hα hseq_le hseq_lim)
  rw [Metric.tendsto_atTop] at hlim_g
  obtain ⟨N, hN⟩ := hlim_g ε hε
  let δ := α.1 - (seq N).1
  have hδ : 0 < δ := by
    dsimp [δ, seq]
    have h1 : 1 / ((N + k + 1 : ℕ) : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (by omega : k + 1 ≤ N + k + 1))
    have hpos_sub : 0 ≤ α.1 - 1 / ((N + k + 1 : ℕ) : ℝ) := by push_cast at hk h1 ⊢; linarith
    rw [max_eq_right hpos_sub]
    have hpos_div : 0 < 1 / ((N + k + 1 : ℕ) : ℝ) := by positivity
    linarith
  refine ⟨δ, hδ, fun β hβ hdist ↦ ?_⟩
  have hseq_le_β : seq N ≤ β := by
    change (seq N).1 ≤ β.1
    rw [Subtype.dist_eq, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr (show β.1 ≤ α.1 from hβ.le)), neg_sub] at hdist
    dsimp [δ] at hdist; linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hg_anti hβ.le))]
  have hN' := hN N le_rfl
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hg_anti (hseq_le N)))] at hN'
  linarith [hg_anti hseq_le_β]

/-- Exact $\alpha$-level formula (Eq. (8)) on `(0, 1]`:
`((grzegorzewskiMedian X P hX).alphaCutBody α : Set ℝ) =`
`Set.Icc (lowerMedian P (inf X_α)) (upperMedian P (sup X_α))`. -/
theorem coe_alphaCutBody_grzegorzewskiMedian_of_pos (X : Ω → FuzzyConvexBody ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : IsFuzzyRandomVar X) {α : Set.Icc (0 : ℝ) 1}
    (hα : 0 < α.1) :
    ((grzegorzewskiMedian X P hX).alphaCutBody α : Set ℝ) =
      Set.Icc (lowerMedian P (fun ω ↦ -(X ω).supportFun (-1) α))
        (upperMedian P (fun ω ↦ (X ω).supportFun 1 α)) := by
  let gL : Set.Icc (0 : ℝ) 1 → ℝ := fun β ↦ upperMedian P (fun ω ↦ (X ω).supportFun (-1) β)
  let gU : Set.Icc (0 : ℝ) 1 → ℝ := fun β ↦ upperMedian P (fun ω ↦ (X ω).supportFun 1 β)
  have hgL_anti : Antitone gL := fun a b hab ↦
    upperMedian_mono (P := P) (measurable_supportFun_real hX (-1) b)
      (measurable_supportFun_real hX (-1) a) fun ω ↦ (X ω).supportFun_antitone (-1) hab
  have hgU_anti : Antitone gU := fun a b hab ↦
    upperMedian_mono (P := P) (measurable_supportFun_real hX 1 b)
      (measurable_supportFun_real hX 1 a) fun ω ↦ (X ω).supportFun_antitone 1 hab
  have hbL : BddBelow (Set.range gL) :=
    ⟨gL ⟨1, zero_le_one, le_rfl⟩, by rintro _ ⟨β, rfl⟩; exact hgL_anti β.2.2⟩
  have hbU : BddBelow (Set.range gU) :=
    ⟨gU ⟨1, zero_le_one, le_rfl⟩, by rintro _ ⟨β, rfl⟩; exact hgU_anti β.2.2⟩
  have hregL : regAntitone gL α = gL α := by
    dsimp only [regAntitone]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hα.ne']
    have hne : {x : ℝ | ∃ β : Set.Icc (0 : ℝ) 1, β < α ∧ gL β = x}.Nonempty :=
      ⟨gL ⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩, Subtype.mk_lt_mk.mpr hα, rfl⟩
    refine le_antisymm ?_ (le_csInf hne (by rintro _ ⟨β, hβα, rfl⟩; exact hgL_anti hβα.le))
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have : (𝓝[<] α).NeBot := neBot_nhdsWithin_Iio_Icc hα
    obtain ⟨β, hβ_gt, hβ_lt⟩ :=
      (((tendsto_upperMedian_supportFun_Iio (P := P) hX (-1) hα).eventually
        (gt_mem_nhds (lt_add_of_pos_right (gL α) hε))).and self_mem_nhdsWithin).exists
    have hbL_lt : BddBelow {x : ℝ | ∃ δ : Set.Icc (0 : ℝ) 1, δ < α ∧ gL δ = x} :=
      hbL.mono (by rintro _ ⟨δ, _, rfl⟩; exact ⟨δ, rfl⟩)
    have hle := csInf_le hbL_lt ⟨β, hβ_lt, rfl⟩
    linarith
  have hregU : regAntitone gU α = gU α := by
    dsimp only [regAntitone]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hα.ne']
    have hne : {x : ℝ | ∃ β : Set.Icc (0 : ℝ) 1, β < α ∧ gU β = x}.Nonempty :=
      ⟨gU ⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩, Subtype.mk_lt_mk.mpr hα, rfl⟩
    refine le_antisymm ?_ (le_csInf hne (by rintro _ ⟨β, hβα, rfl⟩; exact hgU_anti hβα.le))
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have : (𝓝[<] α).NeBot := neBot_nhdsWithin_Iio_Icc hα
    obtain ⟨β, hβ_gt, hβ_lt⟩ :=
      (((tendsto_upperMedian_supportFun_Iio (P := P) hX 1 hα).eventually
        (gt_mem_nhds (lt_add_of_pos_right (gU α) hε))).and self_mem_nhdsWithin).exists
    have hbU_lt : BddBelow {x : ℝ | ∃ δ : Set.Icc (0 : ℝ) 1, δ < α ∧ gU δ = x} :=
      hbU.mono (by rintro _ ⟨δ, _, rfl⟩; exact ⟨δ, rfl⟩)
    have hle := csInf_le hbU_lt ⟨β, hβ_lt, rfl⟩
    linarith
  rw [grzegorzewskiMedian, FuzzyConvexBody.coe_alphaCutBody_ofEndpointFamily, hregL, hregU,
    lowerMedian_neg (measurable_supportFun_real hX (-1) α)]

/-- **Proposition 3.2** (lines 334–338, proof lines 725–741):
For every $\mathcal{X} \in L^0[\mathcal{F}_c(\mathbb{R})]$, every support median $A \in
\Med_s(\mathcal{X})$ satisfies $A_\alpha \subseteq (\med_{Gr}(\mathcal{X}))_\alpha$ for all
$\alpha \in [0, 1]$. -/
theorem alphaCutBody_subset_grzegorzewskiMedian_of_mem_supportMedianSet
    {X : Ω → FuzzyConvexBody ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsFuzzyRandomVar X) {A : FuzzyConvexBody ℝ} (hA : A ∈ supportMedianSet X P)
    (α : Set.Icc (0 : ℝ) 1) :
    (A.alphaCutBody α : Set ℝ) ⊆ ((grzegorzewskiMedian X P hX).alphaCutBody α : Set ℝ) := by
  rw [mem_supportMedianSet_iff] at hA
  have h1 := hA ⟨1, by simp⟩ α
  have h2 := hA ⟨-1, by simp⟩ α
  rw [medianSet_eq_Icc (measurable_supportFun_real hX 1 α), Set.mem_Icc] at h1
  rw [medianSet_eq_Icc (measurable_supportFun_real hX (-1) α), Set.mem_Icc] at h2
  rw [A.coe_alphaCutBody_real α, grzegorzewskiMedian,
    FuzzyConvexBody.coe_alphaCutBody_ofEndpointFamily]
  refine Set.Icc_subset_Icc ?_ ?_
  · rw [neg_le_neg_iff]
    let gL : Set.Icc (0 : ℝ) 1 → ℝ := fun β ↦ upperMedian P (fun ω ↦ (X ω).supportFun (-1) β)
    have hgL_anti : Antitone gL := fun a b hab ↦
      upperMedian_mono (P := P) (measurable_supportFun_real hX (-1) b)
        (measurable_supportFun_real hX (-1) a) fun ω ↦ (X ω).supportFun_antitone (-1) hab
    dsimp only [regAntitone]
    split_ifs with h0
    · have hα_eq : α = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext h0
      subst hα_eq
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have : (𝓝[>] (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1)).NeBot :=
        neBot_nhdsWithin_Ioi_zero_Icc
      obtain ⟨β, hβ_gt, hβ_pos⟩ :=
        (((A.tendsto_supportFun_nhdsWithin_Ioi_zero (-1)).eventually
          (lt_mem_nhds (sub_lt_self _ hε))).and self_mem_nhdsWithin).exists
      have hβ2 := hA ⟨-1, by simp⟩ β
      rw [medianSet_eq_Icc (measurable_supportFun_real hX (-1) β), Set.mem_Icc] at hβ2
      have ha0 : BddAbove (Set.range gL) :=
        ⟨gL ⟨0, le_rfl, zero_le_one⟩, by rintro _ ⟨δ, rfl⟩; exact hgL_anti δ.2.1⟩
      have haL_pos : BddAbove {x : ℝ | ∃ δ : Set.Icc (0 : ℝ) 1, 0 < δ.1 ∧ gL δ = x} :=
        ha0.mono (by rintro _ ⟨δ, _, rfl⟩; exact ⟨δ, rfl⟩)
      have hle := le_csSup haL_pos ⟨β, hβ_pos, rfl⟩
      linarith [hβ2.2]
    · have hpos : 0 < α.1 := lt_of_le_of_ne α.2.1 (Ne.symm h0)
      have hne : {x : ℝ | ∃ β : Set.Icc (0 : ℝ) 1, β < α ∧ gL β = x}.Nonempty :=
        ⟨gL ⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩, Subtype.mk_lt_mk.mpr hpos, rfl⟩
      refine le_csInf hne ?_
      rintro _ ⟨β, hβα, rfl⟩
      exact h2.2.trans (hgL_anti hβα.le)
  · let gU : Set.Icc (0 : ℝ) 1 → ℝ := fun β ↦ upperMedian P (fun ω ↦ (X ω).supportFun 1 β)
    have hgU_anti : Antitone gU := fun a b hab ↦
      upperMedian_mono (P := P) (measurable_supportFun_real hX 1 b)
        (measurable_supportFun_real hX 1 a) fun ω ↦ (X ω).supportFun_antitone 1 hab
    dsimp only [regAntitone]
    split_ifs with h0
    · have hα_eq : α = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext h0
      subst hα_eq
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have : (𝓝[>] (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1)).NeBot :=
        neBot_nhdsWithin_Ioi_zero_Icc
      obtain ⟨β, hβ_gt, hβ_pos⟩ :=
        (((A.tendsto_supportFun_nhdsWithin_Ioi_zero 1).eventually
          (lt_mem_nhds (sub_lt_self _ hε))).and self_mem_nhdsWithin).exists
      have hβ1 := hA ⟨1, by simp⟩ β
      rw [medianSet_eq_Icc (measurable_supportFun_real hX 1 β), Set.mem_Icc] at hβ1
      have ha0 : BddAbove (Set.range gU) :=
        ⟨gU ⟨0, le_rfl, zero_le_one⟩, by rintro _ ⟨δ, rfl⟩; exact hgU_anti δ.2.1⟩
      have haU_pos : BddAbove {x : ℝ | ∃ δ : Set.Icc (0 : ℝ) 1, 0 < δ.1 ∧ gU δ = x} :=
        ha0.mono (by rintro _ ⟨δ, _, rfl⟩; exact ⟨δ, rfl⟩)
      have hle := le_csSup haU_pos ⟨β, hβ_pos, rfl⟩
      linarith [hβ1.2]
    · have hpos : 0 < α.1 := lt_of_le_of_ne α.2.1 (Ne.symm h0)
      have hne : {x : ℝ | ∃ β : Set.Icc (0 : ℝ) 1, β < α ∧ gU β = x}.Nonempty :=
        ⟨gU ⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩, Subtype.mk_lt_mk.mpr hpos, rfl⟩
      refine le_csInf hne ?_
      rintro _ ⟨β, hβα, rfl⟩
      exact h1.2.trans (hgU_anti hβα.le)

/-- Sinova et al. (2012) fuzzy 1-median representative $\med_{Si}(\mathcal{X}) \in
\mathcal{F}_c(\mathbb{R})$ (lines 305–309). -/
def sinovaMedian (X : Ω → FuzzyConvexBody ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : IsFuzzyRandomVar X) : FuzzyConvexBody ℝ :=
  let gL : Set.Icc (0 : ℝ) 1 → ℝ := fun α ↦ midpointMedian P (fun ω ↦ (X ω).supportFun (-1) α)
  let gU : Set.Icc (0 : ℝ) 1 → ℝ := fun α ↦ midpointMedian P (fun ω ↦ (X ω).supportFun 1 α)
  have hgL_anti : Antitone gL := fun α β hαβ ↦
    midpointMedian_mono (measurable_supportFun_real hX (-1) β)
      (measurable_supportFun_real hX (-1) α) fun ω ↦ (X ω).supportFun_antitone (-1) hαβ
  have hgU_anti : Antitone gU := fun α β hαβ ↦
    midpointMedian_mono (measurable_supportFun_real hX 1 β)
      (measurable_supportFun_real hX 1 α) fun ω ↦ (X ω).supportFun_antitone 1 hαβ
  have hle : ∀ α, -regAntitone gL α ≤ regAntitone gU α :=
    neg_regAntitone_le_regAntitone hgL_anti hgU_anti fun β ↦ by
      dsimp only [gL, gU]
      rw [← midpointMedian_neg (measurable_supportFun_real hX (-1) β)]
      exact midpointMedian_mono (measurable_supportFun_real hX (-1) β).neg
        (measurable_supportFun_real hX 1 β) fun ω ↦
          (X ω).neg_supportFun_neg_one_le_supportFun_one β
  FuzzyConvexBody.ofEndpointFamily
    (fun α ↦ -regAntitone gL α) (fun α ↦ regAntitone gU α)
    hle (regAntitone_anti hgL_anti).neg (regAntitone_anti hgU_anti)
    (fun α hα ↦ (regAntitone_left hgL_anti α hα).neg) (regAntitone_left hgU_anti)
    (regAntitone_zero hgL_anti).neg (regAntitone_zero hgU_anti)

/-- Sinova et al.'s fuzzy median belongs to `supportMedianSet X P` (Eq. (11), line 326). -/
theorem sinovaMedian_mem_supportMedianSet (X : Ω → FuzzyConvexBody ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : IsFuzzyRandomVar X) :
    sinovaMedian X P hX ∈ supportMedianSet X P := by
  rw [mem_supportMedianSet_iff]
  intro u α
  have hu : (u : ℝ) = 1 ∨ (u : ℝ) = -1 := by
    have hnorm := mem_sphere_zero_iff_norm.mp u.2
    rw [Real.norm_eq_abs, abs_eq zero_le_one] at hnorm
    exact hnorm
  rcases hu with hu1 | hu_neg1
  · have hu_eq : u = ⟨1, by simp⟩ := Subtype.ext hu1
    rw [hu_eq, sinovaMedian, FuzzyConvexBody.supportFun_one_ofEndpointFamily]
    exact regAntitone_mem_medianSet hX 1
      (fun a b hab ↦ midpointMedian_mono (measurable_supportFun_real hX 1 b)
        (measurable_supportFun_real hX 1 a) fun ω ↦ (X ω).supportFun_antitone 1 hab)
      (fun β ↦ midpointMedian_mem_medianSet (measurable_supportFun_real hX 1 β)) α
  · have hu_eq : u = ⟨-1, by simp⟩ := Subtype.ext hu_neg1
    rw [hu_eq, sinovaMedian, FuzzyConvexBody.supportFun_neg_one_ofEndpointFamily, neg_neg]
    exact regAntitone_mem_medianSet hX (-1)
      (fun a b hab ↦ midpointMedian_mono (measurable_supportFun_real hX (-1) b)
        (measurable_supportFun_real hX (-1) a) fun ω ↦ (X ω).supportFun_antitone (-1) hab)
      (fun β ↦ midpointMedian_mem_medianSet (measurable_supportFun_real hX (-1) β)) α

/-- Whenever `α ↦ midpointMedian P (s_X(u, α))` is left-continuous on `(0, 1]` and
right-continuous at `0` (in particular on finite probability spaces or when univariate medians are
unique), `(sinovaMedian X P hX).supportFun u α = midpointMedian P (s_X(u, α))` for all
`(u, α)`. -/
theorem supportFun_sinovaMedian_of_continuous_midpoint (X : Ω → FuzzyConvexBody ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : IsFuzzyRandomVar X)
    (hleft : ∀ (u : Metric.sphere (0 : ℝ) 1) (α : Set.Icc (0 : ℝ) 1), 0 < α.1 →
      Tendsto (fun β : Set.Icc (0 : ℝ) 1 ↦ midpointMedian P (fun ω ↦ (X ω).supportFun u β))
        (𝓝[<] α) (nhds (midpointMedian P (fun ω ↦ (X ω).supportFun u α))))
    (hzero : ∀ u : Metric.sphere (0 : ℝ) 1,
      Tendsto (fun β : Set.Icc (0 : ℝ) 1 ↦ midpointMedian P (fun ω ↦ (X ω).supportFun u β))
        (𝓝[>] ⟨0, le_rfl, zero_le_one⟩)
        (nhds (midpointMedian P (fun ω ↦ (X ω).supportFun u ⟨0, le_rfl, zero_le_one⟩))))
    (u : Metric.sphere (0 : ℝ) 1) (α : Set.Icc (0 : ℝ) 1) :
    (sinovaMedian X P hX).supportFun u α =
      midpointMedian P (fun ω ↦ (X ω).supportFun u α) := by
  have hu : (u : ℝ) = 1 ∨ (u : ℝ) = -1 := by
    have hnorm := mem_sphere_zero_iff_norm.mp u.2
    rw [Real.norm_eq_abs, abs_eq zero_le_one] at hnorm
    exact hnorm
  rcases hu with hu1 | hu_neg1
  · have hu_eq : u = ⟨1, by simp⟩ := Subtype.ext hu1
    rw [hu_eq, sinovaMedian, FuzzyConvexBody.supportFun_one_ofEndpointFamily]
    exact regAntitone_eq_of_left_and_zero
      (fun a b hab ↦ midpointMedian_mono (measurable_supportFun_real hX 1 b)
        (measurable_supportFun_real hX 1 a) fun ω ↦ (X ω).supportFun_antitone 1 hab)
      (fun β hβ ↦ hleft ⟨1, by simp⟩ β hβ) (hzero ⟨1, by simp⟩) α
  · have hu_eq : u = ⟨-1, by simp⟩ := Subtype.ext hu_neg1
    rw [hu_eq, sinovaMedian, FuzzyConvexBody.supportFun_neg_one_ofEndpointFamily, neg_neg]
    exact regAntitone_eq_of_left_and_zero
      (fun a b hab ↦ midpointMedian_mono (measurable_supportFun_real hX (-1) b)
        (measurable_supportFun_real hX (-1) a) fun ω ↦ (X ω).supportFun_antitone (-1) hab)
      (fun β hβ ↦ hleft ⟨-1, by simp⟩ β hβ) (hzero ⟨-1, by simp⟩) α

/-- When the univariate median of `s_X(u, α)` is unique for every `(u, α)` (i.e.
`lowerMedian = upperMedian`), `(sinovaMedian X P hX).supportFun u α =`
`midpointMedian P (s_X(u, α))` automatically holds for every `(u, α)`. -/
theorem supportFun_sinovaMedian_of_unique_median (X : Ω → FuzzyConvexBody ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : IsFuzzyRandomVar X)
    (huniq : ∀ (u : Metric.sphere (0 : ℝ) 1) (α : Set.Icc (0 : ℝ) 1),
      lowerMedian P (fun ω ↦ (X ω).supportFun u α) =
        upperMedian P (fun ω ↦ (X ω).supportFun u α))
    (u : Metric.sphere (0 : ℝ) 1) (α : Set.Icc (0 : ℝ) 1) :
    (sinovaMedian X P hX).supportFun u α =
      midpointMedian P (fun ω ↦ (X ω).supportFun u α) := by
  have hmem := sinovaMedian_mem_supportMedianSet X P hX
  rw [mem_supportMedianSet_iff] at hmem
  have h1 := hmem u α
  rw [medianSet_eq_Icc (measurable_supportFun_real hX u α), Set.mem_Icc, huniq u α] at h1
  have heq_u : (sinovaMedian X P hX).supportFun u α =
      upperMedian P (fun ω ↦ (X ω).supportFun u α) := le_antisymm h1.2 h1.1
  rw [heq_u, midpointMedian_def, huniq u α]
  ring

/-- When the univariate median of `s_X(u, α)` is unique for every `(u, α)`,
`sinovaMedian X P hX = grzegorzewskiMedian X P hX`. -/
theorem sinovaMedian_eq_grzegorzewskiMedian_of_unique_median (X : Ω → FuzzyConvexBody ℝ)
    (P : Measure Ω) [IsProbabilityMeasure P] (hX : IsFuzzyRandomVar X)
    (huniq : ∀ (u : Metric.sphere (0 : ℝ) 1) (α : Set.Icc (0 : ℝ) 1),
      lowerMedian P (fun ω ↦ (X ω).supportFun u α) =
        upperMedian P (fun ω ↦ (X ω).supportFun u α)) :
    sinovaMedian X P hX = grzegorzewskiMedian X P hX := by
  rw [FuzzyConvexBody.eq_iff_supportFun_eq_sphere]
  intro u α
  have h1 := sinovaMedian_mem_supportMedianSet X P hX
  have h2 := grzegorzewskiMedian_mem_supportMedianSet X P hX
  rw [mem_supportMedianSet_iff] at h1 h2
  have hm1 := h1 u α
  have hm2 := h2 u α
  rw [medianSet_eq_Icc (measurable_supportFun_real hX u α), Set.mem_Icc, huniq u α] at hm1 hm2
  exact (le_antisymm hm1.2 hm1.1).trans (le_antisymm hm2.2 hm2.1).symm

end GrzegorzewskiAndSinova

end Papers.arxiv_2310_13478
