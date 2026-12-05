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

public import Papers.arxiv_2310_13478.DepthAndMedians

/-!
# Fuzzy Tukey Depth Medians and Fuzzy Projection Depth Medians

This module formalizes Lemma 5.3, Theorem 4.4, Theorem 4.8, and the sharp repair of Proposition 4.6
(Eq. (15)) of Luis González-De La Fuente, Alicia Nieto-Reyes, and Pedro Terán (*Statistical depth
and support medians for fuzzy data*, `arXiv:2310.13478v1`, 2023-10-20), using standard Lean axioms:

- **Univariate Tukey depth maximizers (`mem_medianSet_iff_forall_univariateHalfspaceDepth_le`)**:
  Lemma 5.3, characterizing `medianSet P Z` as the set of maximizers of
  `univariateHalfspaceDepth P Z`.
- **Fuzzy Tukey depth medians (`supportMedianSet_eq_depthMedianSet_fuzzyTukeyDepth`)**: Theorem 4.4,
  proving $\Med_s(\mathcal{X}) = \Med(\mathcal{X}; D_{FT})$ for every
  $\mathcal{X} \in L^0[\mathcal{F}_c(\mathbb{R})]$.
- **Fuzzy projection depth medians**:
  - Sharp repairs of Proposition 4.6 (Eq. (15))
    (`depthMedianSet_fuzzyProjectionDepth_eq_singleton_sinovaMedian_of_supportFun_eq` and
    `depthMedianSet_fuzzyProjectionDepth_eq_singleton_sinovaMedian_of_continuous_midpoint`) under
    realizability or level continuity of `α ↦ midpointMedian P (s_X(u, α))`.
  - Theorem 4.8
    (`supportMedianSet_eq_depthMedianSet_fuzzyProjectionDepth_of_unique_median`), establishing
    $\Med_s(\mathcal{X}) = \Med(\mathcal{X}; D_{FP}) = \{\med_{Si}(\mathcal{X})\} =
    \{\med_{Gr}(\mathcal{X})\}$ when the univariate medians of $s_{\mathcal{X}}(u, \alpha)$ are
    unique.

## Main declarations

- `univariateHalfspaceDepth_lt_half_of_notMem_medianSet`,
  `univariateHalfspaceDepth_eq_of_mem_medianSet`,
  `mem_medianSet_iff_forall_univariateHalfspaceDepth_le`: Lemma 5.3 and
  supporting univariate depth properties.
- `half_le_fuzzyTukeyDepth_of_mem_supportMedianSet`,
  `supportMedianSet_subset_depthMedianSet_fuzzyTukeyDepth`,
  `supportMedianSet_eq_depthMedianSet_fuzzyTukeyDepth`: Theorem 4.4.
- `depthMedianSet_fuzzyProjectionDepth_eq_singleton_sinovaMedian_of_supportFun_eq`,
  `depthMedianSet_fuzzyProjectionDepth_eq_singleton_sinovaMedian_of_continuous_midpoint`: sharp
  repairs of Proposition 4.6 (Eq. (15)).
- `supportMedianSet_eq_singleton_sinovaMedian_of_unique_median`,
  `supportMedianSet_eq_depthMedianSet_fuzzyProjectionDepth_of_unique_median`: Theorem 4.8.

## Source correspondence

- `Median-20231020bis.tex`:
  - Lemma 5.3 (lines 883–895):
    `mem_medianSet_iff_forall_univariateHalfspaceDepth_le`.
  - Theorem 4.4 (lines 466–468, proof lines 897–921):
    `supportMedianSet_eq_depthMedianSet_fuzzyTukeyDepth`.
  - Proposition 4.6 (Eq. (15), lines 498–503, sharp repair):
    `depthMedianSet_fuzzyProjectionDepth_eq_singleton_sinovaMedian_of_supportFun_eq`,
    `depthMedianSet_fuzzyProjectionDepth_eq_singleton_sinovaMedian_of_continuous_midpoint`.
  - Theorem 4.8 (lines 526–529, proof lines 923–933):
    `supportMedianSet_eq_depthMedianSet_fuzzyProjectionDepth_of_unique_median`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2310_13478

open _root_.ProbabilityTheory ProbabilityTheory

section TukeyDepthMedians

/-- Any real number outside `medianSet P Z` has `univariateHalfspaceDepth P Z x < 1 / 2`. -/
lemma univariateHalfspaceDepth_lt_half_of_notMem_medianSet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} {x : ℝ} (hx : x ∉ medianSet P Z) :
    univariateHalfspaceDepth P Z x < 1 / 2 := by
  rw [mem_medianSet_iff, isMedian_iff, not_and_or, not_le, not_le] at hx
  rw [univariateHalfspaceDepth_def, min_lt_iff]
  exact hx

private lemma univariateHalfspaceDepth_eq_half_of_lowerMedian_lt_upperMedian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : Measurable Z) (hlt : lowerMedian P Z < upperMedian P Z)
    {w : ℝ} (hw : w ∈ medianSet P Z) :
    univariateHalfspaceDepth P Z w = 1 / 2 := by
  have hw_med : 1 / 2 ≤ P.real {ω | Z ω ≤ w} ∧ 1 / 2 ≤ P.real {ω | w ≤ Z ω} := by
    simpa [mem_medianSet_iff, isMedian_iff] using hw
  rw [univariateHalfspaceDepth_def]
  rcases lt_or_ge w (upperMedian P Z) with hw1 | hw1
  · have hx1 : 1 / 2 ≤ P.real {ω | upperMedian P Z ≤ Z ω} := by
      have hmem := upperMedian_mem_medianSet (P := P) hZ
      rw [mem_medianSet_iff, isMedian_iff] at hmem
      exact hmem.2
    have hsub : {ω | upperMedian P Z ≤ Z ω} ⊆ {ω | w < Z ω} :=
      fun ω hω ↦ lt_of_lt_of_le hw1 hω
    have hcomp : {ω | w < Z ω} = (Z ⁻¹' Set.Iic w)ᶜ := by
      ext ω
      simp [not_le]
    have hgt : P.real {ω | w < Z ω} = 1 - P.real {ω | Z ω ≤ w} := by
      rw [hcomp, measureReal_compl (hZ measurableSet_Iic), probReal_univ]
      rfl
    have hle_half : P.real {ω | Z ω ≤ w} ≤ 1 / 2 := by
      have hmono := measureReal_mono (μ := P) hsub
      linarith
    have heq_half : P.real {ω | Z ω ≤ w} = 1 / 2 := le_antisymm hle_half hw_med.1
    rw [heq_half]
    exact min_eq_left hw_med.2
  · have hx0w : lowerMedian P Z < w := lt_of_lt_of_le hlt hw1
    have hx0 : 1 / 2 ≤ P.real {ω | Z ω ≤ lowerMedian P Z} := by
      have hmem := lowerMedian_mem_medianSet (P := P) hZ
      rw [mem_medianSet_iff, isMedian_iff] at hmem
      exact hmem.1
    have hsub : {ω | Z ω ≤ lowerMedian P Z} ⊆ {ω | Z ω < w} :=
      fun ω hω ↦ lt_of_le_of_lt hω hx0w
    have hcomp : {ω | Z ω < w} = (Z ⁻¹' Set.Ici w)ᶜ := by
      ext ω
      simp [not_le]
    have hlt_w : P.real {ω | Z ω < w} = 1 - P.real {ω | w ≤ Z ω} := by
      rw [hcomp, measureReal_compl (hZ measurableSet_Ici), probReal_univ]
      rfl
    have hle_half : P.real {ω | w ≤ Z ω} ≤ 1 / 2 := by
      have hmono := measureReal_mono (μ := P) hsub
      linarith
    have heq_half : P.real {ω | w ≤ Z ω} = 1 / 2 := le_antisymm hle_half hw_med.2
    rw [heq_half]
    exact min_eq_right hw_med.1

/-- All univariate medians in `medianSet P Z` share the same `univariateHalfspaceDepth`. -/
lemma univariateHalfspaceDepth_eq_of_mem_medianSet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z)
    {x y : ℝ} (hx : x ∈ medianSet P Z) (hy : y ∈ medianSet P Z) :
    univariateHalfspaceDepth P Z x = univariateHalfspaceDepth P Z y := by
  rcases eq_or_lt_of_le (lowerMedian_le_upperMedian (P := P) (Z := Z)) with heq | hlt
  · rw [medianSet_eq_Icc hZ, heq, Set.Icc_self, Set.mem_singleton_iff] at hx hy
    rw [hx, hy]
  · rw [univariateHalfspaceDepth_eq_half_of_lowerMedian_lt_upperMedian hZ hlt hx,
      univariateHalfspaceDepth_eq_half_of_lowerMedian_lt_upperMedian hZ hlt hy]

/-- **Lemma 5.3** (lines 883–895):
`x ∈ medianSet P Z` if and only if `x` maximizes `y ↦ univariateHalfspaceDepth P Z y`. -/
theorem mem_medianSet_iff_forall_univariateHalfspaceDepth_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z) (x : ℝ) :
    x ∈ medianSet P Z ↔
      ∀ y : ℝ, univariateHalfspaceDepth P Z y ≤ univariateHalfspaceDepth P Z x := by
  constructor
  · intro hx y
    by_cases hy : y ∈ medianSet P Z
    · exact (univariateHalfspaceDepth_eq_of_mem_medianSet hZ hy hx).le
    · have hy_lt : univariateHalfspaceDepth P Z y < 1 / 2 :=
        univariateHalfspaceDepth_lt_half_of_notMem_medianSet hy
      have hx_ge : 1 / 2 ≤ univariateHalfspaceDepth P Z x :=
        half_le_univariateHalfspaceDepth_of_mem_medianSet hx
      exact (hy_lt.trans_le hx_ge).le
  · intro hmax
    by_contra hx
    have hx_lt : univariateHalfspaceDepth P Z x < 1 / 2 :=
      univariateHalfspaceDepth_lt_half_of_notMem_medianSet hx
    have hz_ge : 1 / 2 ≤ univariateHalfspaceDepth P Z (lowerMedian P Z) :=
      half_le_univariateHalfspaceDepth_of_mem_medianSet (lowerMedian_mem_medianSet hZ)
    have hzx := hmax (lowerMedian P Z)
    linarith

/-- Every support median `A ∈ supportMedianSet X P` has `1 / 2 ≤ fuzzyTukeyDepth A X P`. -/
lemma half_le_fuzzyTukeyDepth_of_mem_supportMedianSet {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    {X : Ω → FuzzyConvexBody E} {P : Measure Ω} {A : FuzzyConvexBody E}
    (hA : A ∈ supportMedianSet X P) :
    1 / 2 ≤ fuzzyTukeyDepth A X P := by
  rw [mem_supportMedianSet_iff] at hA
  rw [le_fuzzyTukeyDepth_iff]
  intro u α
  exact half_le_univariateHalfspaceDepth_of_mem_medianSet (hA u α)

/-- Every support median maximizes `fuzzyTukeyDepth`:
`supportMedianSet X P ⊆ depthMedianSet fuzzyTukeyDepth X P`. -/
theorem supportMedianSet_subset_depthMedianSet_fuzzyTukeyDepth {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {X : Ω → FuzzyConvexBody E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsFuzzyRandomVar X) :
    supportMedianSet X P ⊆ depthMedianSet fuzzyTukeyDepth X P := by
  intro A hA
  rw [mem_supportMedianSet_iff] at hA
  rw [mem_depthMedianSet_iff]
  intro U
  rw [le_fuzzyTukeyDepth_iff]
  intro u α
  have hmax :=
    (mem_medianSet_iff_forall_univariateHalfspaceDepth_le
      (measurable_supportFun_at hX u α) (A.supportFun u α)).mp (hA u α) (U.supportFun u α)
  exact (fuzzyTukeyDepth_le_halfspaceDepth U X P u α).trans hmax

/-- **Theorem 4.4** (lines 466–468, proof lines 897–921):
For every $\mathcal{X} \in L^0[\mathcal{F}_c(\mathbb{R})]$,
$\Med_s(\mathcal{X}) = \Med(\mathcal{X}; D_{FT})$. -/
theorem supportMedianSet_eq_depthMedianSet_fuzzyTukeyDepth {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → FuzzyConvexBody ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsFuzzyRandomVar X) :
    supportMedianSet X P = depthMedianSet fuzzyTukeyDepth X P := by
  refine Set.Subset.antisymm (supportMedianSet_subset_depthMedianSet_fuzzyTukeyDepth hX) ?_
  intro A hA
  rw [mem_depthMedianSet_iff] at hA
  by_contra hnot
  rw [mem_supportMedianSet_iff] at hnot
  push Not at hnot
  obtain ⟨u, α, huα⟩ := hnot
  have hA_lt : fuzzyTukeyDepth A X P < 1 / 2 :=
    (fuzzyTukeyDepth_le_halfspaceDepth A X P u α).trans_lt
      (univariateHalfspaceDepth_lt_half_of_notMem_medianSet huα)
  have hS_ge : 1 / 2 ≤ fuzzyTukeyDepth (sinovaMedian X P hX) X P :=
    half_le_fuzzyTukeyDepth_of_mem_supportMedianSet (sinovaMedian_mem_supportMedianSet X P hX)
  have hSA := hA (sinovaMedian X P hX)
  linarith

end TukeyDepthMedians

section ProjectionDepthMedians

/-- **Sharp repair of Proposition 4.6 (Eq. (15))** (lines 498–503):
Whenever `sinovaMedian X P hX` realizes `(u, α) ↦ midpointMedian P (s_X(u, α))` as its support
function, it is the unique `fuzzyProjectionDepth` median and lies in `supportMedianSet X P`. -/
theorem depthMedianSet_fuzzyProjectionDepth_eq_singleton_sinovaMedian_of_supportFun_eq
    {Ω : Type*} [MeasurableSpace Ω] {X : Ω → FuzzyConvexBody ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : IsFuzzyRandomVar X)
    (hreal : ∀ (u : Metric.sphere (0 : ℝ) 1) (α : Set.Icc (0 : ℝ) 1),
      (sinovaMedian X P hX).supportFun u α =
        midpointMedian P (fun ω ↦ (X ω).supportFun u α)) :
    depthMedianSet fuzzyProjectionDepth X P = {sinovaMedian X P hX} ∧
      ({sinovaMedian X P hX} : Set (FuzzyConvexBody ℝ)) ⊆ supportMedianSet X P := by
  have hS_depth : fuzzyProjectionDepth (sinovaMedian X P hX) X P = 1 := by
    rw [fuzzyProjectionDepth_eq_one_iff, projectionOutlier_eq_zero_iff]
    exact hreal
  refine ⟨?_, Set.singleton_subset_iff.mpr (sinovaMedian_mem_supportMedianSet X P hX)⟩
  ext B
  rw [mem_depthMedianSet_iff, Set.mem_singleton_iff]
  constructor
  · intro hB
    have hBS : fuzzyProjectionDepth (sinovaMedian X P hX) X P ≤ fuzzyProjectionDepth B X P :=
      hB (sinovaMedian X P hX)
    rw [hS_depth] at hBS
    have hB_one : fuzzyProjectionDepth B X P = 1 :=
      le_antisymm (fuzzyProjectionDepth_le_one B X P) hBS
    rw [fuzzyProjectionDepth_eq_one_iff, projectionOutlier_eq_zero_iff] at hB_one
    rw [FuzzyConvexBody.eq_iff_supportFun_eq_sphere]
    intro u α
    exact (hB_one u α).trans (hreal u α).symm
  · rintro rfl U
    rw [hS_depth]
    exact fuzzyProjectionDepth_le_one U X P

/-- **Sharp repair of Proposition 4.6 (Eq. (15))** via level-wise continuity of
`α ↦ midpointMedian P (s_X(u, α))` (left-continuous on `(0, 1]` and right-continuous at `0`). -/
theorem depthMedianSet_fuzzyProjectionDepth_eq_singleton_sinovaMedian_of_continuous_midpoint
    {Ω : Type*} [MeasurableSpace Ω] {X : Ω → FuzzyConvexBody ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : IsFuzzyRandomVar X)
    (hleft : ∀ (u : Metric.sphere (0 : ℝ) 1) (α : Set.Icc (0 : ℝ) 1), 0 < α.1 →
      Tendsto (fun β : Set.Icc (0 : ℝ) 1 ↦ midpointMedian P (fun ω ↦ (X ω).supportFun u β))
        (𝓝[<] α) (nhds (midpointMedian P (fun ω ↦ (X ω).supportFun u α))))
    (hzero : ∀ u : Metric.sphere (0 : ℝ) 1,
      Tendsto (fun β : Set.Icc (0 : ℝ) 1 ↦ midpointMedian P (fun ω ↦ (X ω).supportFun u β))
        (𝓝[>] ⟨0, le_rfl, zero_le_one⟩)
        (nhds (midpointMedian P (fun ω ↦ (X ω).supportFun u ⟨0, le_rfl, zero_le_one⟩)))) :
    depthMedianSet fuzzyProjectionDepth X P = {sinovaMedian X P hX} ∧
      ({sinovaMedian X P hX} : Set (FuzzyConvexBody ℝ)) ⊆ supportMedianSet X P :=
  depthMedianSet_fuzzyProjectionDepth_eq_singleton_sinovaMedian_of_supportFun_eq hX
    (supportFun_sinovaMedian_of_continuous_midpoint X P hX hleft hzero)

/-- When the univariate median of `s_X(u, α)` is unique for every `(u, α)`,
`supportMedianSet X P = {sinovaMedian X P hX}`. -/
lemma supportMedianSet_eq_singleton_sinovaMedian_of_unique_median {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → FuzzyConvexBody ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsFuzzyRandomVar X)
    (huniq : ∀ (u : Metric.sphere (0 : ℝ) 1) (α : Set.Icc (0 : ℝ) 1),
      lowerMedian P (fun ω ↦ (X ω).supportFun u α) =
        upperMedian P (fun ω ↦ (X ω).supportFun u α)) :
    supportMedianSet X P = {sinovaMedian X P hX} := by
  have hS := sinovaMedian_mem_supportMedianSet X P hX
  rw [mem_supportMedianSet_iff] at hS
  ext A
  rw [mem_supportMedianSet_iff, Set.mem_singleton_iff, FuzzyConvexBody.eq_iff_supportFun_eq_sphere]
  refine ⟨fun hA u α ↦ ?_, fun hA u α ↦ (hA u α).symm ▸ hS u α⟩
  have h1 := hA u α
  have h2 := hS u α
  rw [medianSet_eq_Icc (measurable_supportFun_at hX u α), Set.mem_Icc, huniq u α] at h1 h2
  exact (le_antisymm h1.2 h1.1).trans (le_antisymm h2.2 h2.1).symm

/-- **Theorem 4.8** (lines 526–529, proof lines 923–933):
When $\mathcal{X} \in L^0[\mathcal{F}_c(\mathbb{R})]$ is non-degenerate and the univariate median
of $s_{\mathcal{X}}(u, \alpha)$ is unique for every $(u, \alpha)$,
$\Med_s(\mathcal{X}) = \Med(\mathcal{X}; D_{FP}) = \{\med_{Si}(\mathcal{X})\} =
\{\med_{Gr}(\mathcal{X})\}$. -/
theorem supportMedianSet_eq_depthMedianSet_fuzzyProjectionDepth_of_unique_median
    {Ω : Type*} [MeasurableSpace Ω] {X : Ω → FuzzyConvexBody ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hnondeg : IsNonDegenerateFuzzyRV X P)
    (huniq : ∀ (u : Metric.sphere (0 : ℝ) 1) (α : Set.Icc (0 : ℝ) 1),
      lowerMedian P (fun ω ↦ (X ω).supportFun u α) =
        upperMedian P (fun ω ↦ (X ω).supportFun u α)) :
    supportMedianSet X P = depthMedianSet fuzzyProjectionDepth X P ∧
      depthMedianSet fuzzyProjectionDepth X P = {sinovaMedian X P hnondeg.1} ∧
      ({sinovaMedian X P hnondeg.1} : Set (FuzzyConvexBody ℝ)) =
        {grzegorzewskiMedian X P hnondeg.1} := by
  have hsupp := supportMedianSet_eq_singleton_sinovaMedian_of_unique_median hnondeg.1 huniq
  have hreal := supportFun_sinovaMedian_of_unique_median X P hnondeg.1 huniq
  have hproj :=
    (depthMedianSet_fuzzyProjectionDepth_eq_singleton_sinovaMedian_of_supportFun_eq
      hnondeg.1 hreal).1
  have hsg := sinovaMedian_eq_grzegorzewskiMedian_of_unique_median X P hnondeg.1 huniq
  refine ⟨hsupp.trans hproj.symm, hproj, ?_⟩
  rw [hsg]

end ProjectionDepthMedians

end Papers.arxiv_2310_13478
