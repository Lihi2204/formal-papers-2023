module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgii Veprev, "Scaling entropy growth
   gap", arXiv:2311.17580, https://arxiv.org/abs/2311.17580v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Georgii Veprev,
"Scaling entropy growth gap", arXiv:2311.17580 (v1), https://arxiv.org/abs/2311.17580v1.
Original paper copyright (c) 2023 Georgii Veprev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2311_17580/README.md.
-/


public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2311_17580.Semimetric

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Group-Averaged Generating Semimetrics, Asymptotic Dominance, and $L^1$ Cutoff

This module formalizes finite-set group averages $G_{\mathrm{av}}^{F_n}\rho$, generating
semimetrics separating points modulo null sets under group translations, the two-variable scaling
entropy function
$\Phi_\rho(n, \varepsilon) = \mathbb{H}_\varepsilon(X, \mu, G_{\mathrm{av}}^{F_n}\rho)$,
the asymptotic dominance preorder $\precsim$ and equivalence relation $\asymp$ with quotient
`ScalingClass`, and the $L^1$-truncation cutoff reduction for summable admissible semimetrics.

## Main declarations

- `MeasureTheory.translateSemimetric`, `MeasureTheory.groupAvgSemimetric`,
  `MeasureTheory.IsGeneratingSemimetric`, `MeasureTheory.scalingEntropyFun`: group translations,
  finite-set averages, generating semimetrics, and the two-variable scaling entropy function.
- `MeasureTheory.seqDominates`, `MeasureTheory.scalingDominates`, `MeasureTheory.scalingEquiv`,
  `MeasureTheory.ScalingClass`, `MeasureTheory.scalingClassOf`: sequence and two-variable
  asymptotic dominance and equivalence, and the partially ordered quotient of asymptotic classes.
- `MeasureTheory.measure_groupAvg_fun_ge_le`,
  `MeasureTheory.exists_bounded_cutoff_scalingEntropyFun_le`: $G$-invariant Markov inequality and
  uniform $L^1$ truncation cutoff for `scalingEntropyFun`.

## Source correspondence

Coverage of `main.tex` (`arXiv:2311.17580v1`):
- Section 1.1 (`\label{section_scaling_entropy}`, lines 212–227):
  - Group averages, translations, generating semimetrics, and $\Phi_\rho(n, \varepsilon)$
    (lines 212–221): `MeasureTheory.translateSemimetric`, `MeasureTheory.groupAvgSemimetric`,
    `MeasureTheory.IsGeneratingSemimetric`, `MeasureTheory.scalingEntropyFun`.
  - Asymptotic dominance $\precsim$, equivalence $\asymp$, and asymptotic classes $[\Phi]$
    (lines 222–227): `MeasureTheory.seqDominates`, `MeasureTheory.scalingDominates`,
    `MeasureTheory.scalingEquiv`, `MeasureTheory.ScalingClass`, `MeasureTheory.scalingClassOf`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter Function MeasureTheory
open scoped ENNReal Pointwise Topology symmDiff

namespace Papers.arxiv_2311_17580

/-! ### Group averages, generating semimetrics, and scaling entropy function -/

section GroupAvgAndGenerating

/-- Pointwise domination between measurable semimetrics transfers admissibility. -/
theorem IsAdmissibleSemimetric.of_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ρ₁ ρ₂ : X → X → ℝ} (h₁ : IsMeasurableSemimetric ρ₁) (h₂ : IsAdmissibleSemimetric μ ρ₂)
    (hle : ∀ x y, ρ₁ x y ≤ ρ₂ x y) : IsAdmissibleSemimetric μ ρ₁ := by
  rw [isAdmissibleSemimetric_iff]
  refine ⟨h₁, fun ε hε ↦ ?_⟩
  obtain ⟨k, hcov⟩ := h₂.exists_isEpsEntropyCover hε
  obtain ⟨hk, X₀, P, hX₀, hP, huniv, hμX₀, hdiam⟩ := isEpsEntropyCover_iff.mp hcov
  refine ⟨k, isEpsEntropyCover_iff.mpr ⟨hk, X₀, P, hX₀, hP, huniv, hμX₀, fun i ↦ ?_⟩⟩
  exact (semimetricDiam_le_iff.mpr fun x hx y hy ↦
    (ENNReal.ofReal_le_ofReal (hle x y)).trans (ofReal_le_semimetricDiam hx hy)).trans_lt (hdiam i)

/-- Truncating an admissible semimetric at a nonnegative constant `C` preserves admissibility. -/
theorem IsAdmissibleSemimetric.min_const {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ρ : X → X → ℝ} (hρ : IsAdmissibleSemimetric μ ρ) {C : ℝ} (hC : 0 ≤ C) :
    IsAdmissibleSemimetric μ (fun x y ↦ min (ρ x y) C) :=
  IsAdmissibleSemimetric.of_le (hρ.isMeasurableSemimetric.min_const hC) hρ fun _ _ ↦ min_le_left _ _

/-- Scaling an admissible semimetric by a nonnegative constant `c` preserves admissibility. -/
theorem IsAdmissibleSemimetric.const_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ρ : X → X → ℝ} (hρ : IsAdmissibleSemimetric μ ρ) {c : ℝ} (hc : 0 ≤ c) :
    IsAdmissibleSemimetric μ (fun x y ↦ c * ρ x y) := by
  rw [isAdmissibleSemimetric_iff]
  refine ⟨hρ.isMeasurableSemimetric.const_mul hc, fun ε hε ↦ ?_⟩
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · refine ⟨1, isEpsEntropyCover_iff.mpr ⟨Nat.one_pos, ∅, fun _ ↦ Set.univ,
      MeasurableSet.empty, fun _ ↦ MeasurableSet.univ,
      by simp [Set.iUnion_const],
      by simpa using ENNReal.ofReal_pos.mpr hε, fun _ ↦ ?_⟩⟩
    exact semimetricDiam_lt_ofReal_of_forall_le hε hε fun _ _ _ _ ↦ by simp
  · obtain ⟨k, hcov⟩ := hρ.exists_isEpsEntropyCover (lt_min hε (div_pos hε hc_pos))
    obtain ⟨hk, X₀, P, hX₀, hP, huniv, hμX₀, hdiam⟩ := isEpsEntropyCover_iff.mp hcov
    refine ⟨k, isEpsEntropyCover_iff.mpr ⟨hk, X₀, P, hX₀, hP, huniv,
      hμX₀.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)), fun i ↦ ?_⟩⟩
    have hlt_i := (hdiam i).trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _))
    have hne : semimetricDiam ρ (P i) ≠ ⊤ := (hlt_i.trans_le le_top).ne
    let d := (semimetricDiam ρ (P i)).toReal
    have hd_lt : d < ε / c :=
      (ENNReal.ofReal_lt_ofReal_iff (div_pos hε hc_pos)).mp (ENNReal.ofReal_toReal hne ▸ hlt_i)
    refine semimetricDiam_lt_ofReal_of_forall_le (δ := c * d) hε
      ((mul_lt_mul_of_pos_left hd_lt hc_pos).trans_eq (mul_div_cancel₀ ε hc_pos.ne'))
      fun x hx y hy ↦ mul_le_mul_of_nonneg_left ?_ hc
    refine (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp ?_
    rw [show ENNReal.ofReal d = semimetricDiam ρ (P i) from ENNReal.ofReal_toReal hne]
    exact ofReal_le_semimetricDiam hx hy

/-- A finite sum of summable semimetrics is summable. -/
theorem IsSummableSemimetric.finset_sum {ι X : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {ρ : ι → X → X → ℝ} (hρ : ∀ i ∈ s, IsSummableSemimetric μ (ρ i)) :
    IsSummableSemimetric μ (fun x y ↦ ∑ i ∈ s, ρ i x y) := by
  rw [isSummableSemimetric_iff]
  refine ⟨IsMeasurableSemimetric.finset_sum s fun i hi ↦ (hρ i hi).isMeasurableSemimetric, ?_⟩
  have heq : Function.uncurry (fun x y ↦ ∑ i ∈ s, ρ i x y) =
      fun p : X × X ↦ ∑ i ∈ s, Function.uncurry (ρ i) p := by ext ⟨x, y⟩; rfl
  exact heq ▸ integrable_finsetSum s fun i hi ↦ (hρ i hi).integrable_uncurry

/-- Translating a summable semimetric by an element of a measure-preserving group action preserves
summability. -/
theorem IsSummableSemimetric.comp_smul {G X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] [MeasurableConstSMul G X] {μ : Measure X} [SFinite μ]
    [SMulInvariantMeasure G X μ] {ρ : X → X → ℝ} (hρ : IsSummableSemimetric μ ρ) (g : G) :
    IsSummableSemimetric μ (fun x y ↦ ρ (g • x) (g • y)) := by
  rw [isSummableSemimetric_iff]
  refine ⟨hρ.isMeasurableSemimetric.comp_smul g, ?_⟩
  let e : X × X ≃ᵐ X × X := (MeasurableEquiv.smul g).prodCongr (MeasurableEquiv.smul g)
  have hmp : MeasurePreserving e (μ.prod μ) (μ.prod μ) :=
    (measurePreserving_smul g μ).prod (measurePreserving_smul g μ)
  have heq : Function.uncurry (fun x y ↦ ρ (g • x) (g • y)) = Function.uncurry ρ ∘ e := by
    ext ⟨x, y⟩; rfl
  exact heq ▸ (hmp.integrable_comp_emb e.measurableEmbedding).mpr hρ.integrable_uncurry

/-- Translating an admissible semimetric by an element of a measure-preserving group action
preserves admissibility. -/
theorem IsAdmissibleSemimetric.comp_smul {G X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] [MeasurableConstSMul G X] {μ : Measure X} [SMulInvariantMeasure G X μ]
    {ρ : X → X → ℝ} (hρ : IsAdmissibleSemimetric μ ρ) (g : G) :
    IsAdmissibleSemimetric μ (fun x y ↦ ρ (g • x) (g • y)) := by
  rw [isAdmissibleSemimetric_iff]
  refine ⟨hρ.isMeasurableSemimetric.comp_smul g, fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := hρ.exists_isEpsEntropyCover hε
  exact ⟨k, (isEpsEntropyCover_pullback_iff (MeasurableEquiv.smul g)
    (measurePreserving_smul g μ) ρ ε k).mpr hk⟩

/-- The `g`-translated semimetric `(g⁻¹ ρ)(x, y) = ρ (g • x) (g • y)`. -/
def translateSemimetric {G X : Type*} [SMul G X] (g : G) (ρ : X → X → ℝ) (x y : X) : ℝ :=
  ρ (g • x) (g • y)

theorem translateSemimetric_def {G X : Type*} [SMul G X] (g : G) (ρ : X → X → ℝ) (x y : X) :
    translateSemimetric g ρ x y = ρ (g • x) (g • y) := by rfl

@[simp, grind =]
theorem translateSemimetric_apply {G X : Type*} [SMul G X] (g : G) (ρ : X → X → ℝ) (x y : X) :
    translateSemimetric g ρ x y = ρ (g • x) (g • y) := by rfl

/-- Measurability of `translateSemimetric`. -/
theorem IsMeasurableSemimetric.translateSemimetric {G X : Type*} [MeasurableSpace X]
    [SMul G X] [MeasurableConstSMul G X] {ρ : X → X → ℝ} (hρ : IsMeasurableSemimetric ρ) (g : G) :
    IsMeasurableSemimetric (translateSemimetric g ρ) :=
  hρ.comp_smul g

/-- Summability of `translateSemimetric`. -/
theorem IsSummableSemimetric.translateSemimetric {G X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] [MeasurableConstSMul G X] {μ : Measure X} [SFinite μ]
    [SMulInvariantMeasure G X μ] {ρ : X → X → ℝ} (hρ : IsSummableSemimetric μ ρ) (g : G) :
    IsSummableSemimetric μ (translateSemimetric g ρ) :=
  hρ.comp_smul g

/-- Admissibility of `translateSemimetric`. -/
theorem IsAdmissibleSemimetric.translateSemimetric {G X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] [MeasurableConstSMul G X] {μ : Measure X} [SMulInvariantMeasure G X μ]
    {ρ : X → X → ℝ} (hρ : IsAdmissibleSemimetric μ ρ) (g : G) :
    IsAdmissibleSemimetric μ (translateSemimetric g ρ) :=
  hρ.comp_smul g

/-- The finite-set group average $G_{\mathrm{av}}^F \rho(x, y) = |F|^{-1} \sum_{g \in F}
\rho(g \cdot x, g \cdot y)$ of a semimetric `ρ` over `F : Finset G`. -/
noncomputable def groupAvgSemimetric {G X : Type*} [SMul G X]
    (F : Finset G) (ρ : X → X → ℝ) (x y : X) : ℝ :=
  (F.card : ℝ)⁻¹ * ∑ g ∈ F, ρ (g • x) (g • y)

theorem groupAvgSemimetric_def {G X : Type*} [SMul G X]
    (F : Finset G) (ρ : X → X → ℝ) (x y : X) :
    groupAvgSemimetric F ρ x y = (F.card : ℝ)⁻¹ * ∑ g ∈ F, ρ (g • x) (g • y) := by rfl

@[simp, grind =]
theorem groupAvgSemimetric_apply {G X : Type*} [SMul G X]
    (F : Finset G) (ρ : X → X → ℝ) (x y : X) :
    groupAvgSemimetric F ρ x y = (F.card : ℝ)⁻¹ * ∑ g ∈ F, ρ (g • x) (g • y) := by rfl

theorem groupAvgSemimetric_empty {G X : Type*} [SMul G X] (ρ : X → X → ℝ) (x y : X) :
    groupAvgSemimetric (∅ : Finset G) ρ x y = 0 := by simp

theorem groupAvgSemimetric_singleton {G X : Type*} [SMul G X] (g : G) (ρ : X → X → ℝ) (x y : X) :
    groupAvgSemimetric ({g} : Finset G) ρ x y = ρ (g • x) (g • y) := by
  simp

/-- Nonnegativity of `groupAvgSemimetric` when `ρ` is nonnegative. -/
theorem groupAvgSemimetric_nonneg {G X : Type*} [SMul G X] (F : Finset G) {ρ : X → X → ℝ}
    (hρ : ∀ x y, 0 ≤ ρ x y) (x y : X) : 0 ≤ groupAvgSemimetric F ρ x y :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun g _ ↦ hρ (g • x) (g • y))

/-- Pointwise upper bound `groupAvgSemimetric F ρ x y ≤ C` when `0 ≤ C` and `ρ ≤ C` everywhere. -/
theorem groupAvgSemimetric_le_of_forall_le {G X : Type*} [SMul G X] (F : Finset G)
    {ρ : X → X → ℝ} {C : ℝ} (hC : 0 ≤ C) (hρ : ∀ x y, ρ x y ≤ C) (x y : X) :
    groupAvgSemimetric F ρ x y ≤ C := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simpa using hC
  · have hpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    calc (F.card : ℝ)⁻¹ * ∑ g ∈ F, ρ (g • x) (g • y)
      _ ≤ (F.card : ℝ)⁻¹ * ∑ _g ∈ F, C :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ ↦ hρ (g • x) (g • y))
          (inv_nonneg.mpr hpos.le)
      _ = C := by simp [inv_mul_cancel_left₀ hpos.ne']

/-- Pointwise upper bound `groupAvgSemimetric F ρ x y ≤ 1` when `ρ ≤ 1` everywhere. -/
theorem groupAvgSemimetric_le_one {G X : Type*} [SMul G X] (F : Finset G) {ρ : X → X → ℝ}
    (hρ : ∀ x y, ρ x y ≤ 1) (x y : X) : groupAvgSemimetric F ρ x y ≤ 1 :=
  groupAvgSemimetric_le_of_forall_le F zero_le_one hρ x y

/-- `groupAvgSemimetric` preserves `IsMeasurableSemimetric`. -/
theorem IsMeasurableSemimetric.groupAvgSemimetric {G X : Type*} [MeasurableSpace X]
    [SMul G X] [MeasurableConstSMul G X] (F : Finset G) {ρ : X → X → ℝ}
    (hρ : IsMeasurableSemimetric ρ) :
    IsMeasurableSemimetric (groupAvgSemimetric F ρ) :=
  IsMeasurableSemimetric.finset_avg F fun g _ ↦ hρ.comp_smul g

/-- `groupAvgSemimetric` preserves `IsSummableSemimetric` under a measure-preserving group
action. -/
theorem IsSummableSemimetric.groupAvgSemimetric {G X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] [MeasurableConstSMul G X] {μ : Measure X} [SFinite μ]
    [SMulInvariantMeasure G X μ] (F : Finset G) {ρ : X → X → ℝ}
    (hρ : IsSummableSemimetric μ ρ) :
    IsSummableSemimetric μ (groupAvgSemimetric F ρ) :=
  (IsSummableSemimetric.finset_sum F fun g _ ↦ hρ.comp_smul g).const_mul
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- `groupAvgSemimetric` preserves `IsAdmissibleSemimetric` under a measure-preserving group
action. -/
theorem IsAdmissibleSemimetric.groupAvgSemimetric {G X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] [MeasurableConstSMul G X] {μ : Measure X} [SMulInvariantMeasure G X μ]
    (F : Finset G) {ρ : X → X → ℝ} (hρ : IsAdmissibleSemimetric μ ρ) :
    IsAdmissibleSemimetric μ (groupAvgSemimetric F ρ) := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · have hzero : Papers.arxiv_2311_17580.groupAvgSemimetric (∅ : Finset G) ρ = fun _ _ ↦ 0 := by
      ext x y; simp
    rw [hzero]
    exact (hρ.const_mul le_rfl).of_le IsMeasurableSemimetric.zero fun _ _ ↦ by simp
  · let e : Fin F.card ≃ {g // g ∈ F} := F.equivFin.symm
    have hadm : ∀ i : Fin F.card,
        IsAdmissibleSemimetric μ (fun x y ↦ ρ ((e i).1 • x) ((e i).1 • y)) :=
      fun i ↦ hρ.comp_smul (e i).1
    have havg := IsAdmissibleSemimetric.fin_avg hne.card_pos hadm
    have heq : (fun x y ↦ (F.card : ℝ)⁻¹ * ∑ i : Fin F.card, ρ ((e i).1 • x) ((e i).1 • y)) =
        Papers.arxiv_2311_17580.groupAvgSemimetric F ρ := by
      ext x y
      simp only [Papers.arxiv_2311_17580.groupAvgSemimetric_def]
      congr 1
      rw [← Finset.sum_coe_sort F (fun g ↦ ρ (g • x) (g • y))]
      exact e.sum_comp (fun g : {g // g ∈ F} ↦ ρ (g.1 • x) (g.1 • y))
    exact heq ▸ havg

/-- A measurable semimetric `ρ` on `(X, μ)` is generating for a `G`-action if there exists a
measurable full-measure set `S ⊆ X` on which distinct points are separated by some group translate
`g⁻¹ ρ`. -/
def IsGeneratingSemimetric (G : Type*) {X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] (μ : Measure X) (ρ : X → X → ℝ) : Prop :=
  IsMeasurableSemimetric ρ ∧
    ∃ S : Set X, MeasurableSet S ∧ μ Sᶜ = 0 ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ g : G, 0 < ρ (g • x) (g • y)

theorem isGeneratingSemimetric_def (G : Type*) {X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] (μ : Measure X) (ρ : X → X → ℝ) :
    IsGeneratingSemimetric G μ ρ =
      (IsMeasurableSemimetric ρ ∧
        ∃ S : Set X, MeasurableSet S ∧ μ Sᶜ = 0 ∧
          ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ g : G, 0 < ρ (g • x) (g • y)) := by rfl

@[simp, grind =]
theorem isGeneratingSemimetric_iff {G X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] {μ : Measure X} {ρ : X → X → ℝ} :
    IsGeneratingSemimetric G μ ρ ↔
      IsMeasurableSemimetric ρ ∧
        ∃ S : Set X, MeasurableSet S ∧ μ Sᶜ = 0 ∧
          ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ g : G, 0 < ρ (g • x) (g • y) := by rfl

/-- Every generating semimetric is a measurable semimetric. -/
theorem IsGeneratingSemimetric.isMeasurableSemimetric {G X : Type*} [Group G]
    [MeasurableSpace X] [MulAction G X] {μ : Measure X} {ρ : X → X → ℝ}
    (hρ : IsGeneratingSemimetric G μ ρ) : IsMeasurableSemimetric ρ := hρ.1

/-- On any standard Borel space `X`, the canonical bounded metric `stdBorelMetric X` separates all
distinct points already at the identity `1 : G`, hence is generating for every group action and
measure `μ`. -/
theorem isGeneratingSemimetric_stdBorelMetric (G : Type*) {X : Type*} [Group G]
    [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X] (μ : Measure X) :
    IsGeneratingSemimetric G μ (stdBorelMetric X) := by
  refine ⟨isMeasurableSemimetric_stdBorelMetric X, Set.univ, MeasurableSet.univ, by simp, ?_⟩
  intro x _ y _ hxy
  exact ⟨1, by simpa [one_smul] using stdBorelMetric_pos_iff.mpr hxy⟩

/-- The two-variable scaling entropy function
$\Phi_\rho(n, \varepsilon) = \mathbb{H}_\varepsilon(X, \mu, G_{\mathrm{av}}^{F_n} \rho)$. -/
noncomputable def scalingEntropyFun {G X : Type*} [MeasurableSpace X] [SMul G X]
    (μ : Measure X) (F : ℕ → Finset G) (ρ : X → X → ℝ) (n : ℕ) (ε : ℝ) : ℝ :=
  epsEntropy μ (groupAvgSemimetric (F n) ρ) ε

theorem scalingEntropyFun_def {G X : Type*} [MeasurableSpace X] [SMul G X]
    (μ : Measure X) (F : ℕ → Finset G) (ρ : X → X → ℝ) (n : ℕ) (ε : ℝ) :
    scalingEntropyFun μ F ρ n ε = epsEntropy μ (groupAvgSemimetric (F n) ρ) ε := by rfl

@[simp, grind =]
theorem scalingEntropyFun_apply {G X : Type*} [MeasurableSpace X] [SMul G X]
    (μ : Measure X) (F : ℕ → Finset G) (ρ : X → X → ℝ) (n : ℕ) (ε : ℝ) :
    scalingEntropyFun μ F ρ n ε = epsEntropy μ (groupAvgSemimetric (F n) ρ) ε := by rfl

/-- Nonnegativity of `scalingEntropyFun`. -/
theorem scalingEntropyFun_nonneg {G X : Type*} [MeasurableSpace X] [SMul G X]
    (μ : Measure X) (F : ℕ → Finset G) (ρ : X → X → ℝ) (n : ℕ) (ε : ℝ) :
    0 ≤ scalingEntropyFun μ F ρ n ε :=
  epsEntropy_nonneg μ (groupAvgSemimetric (F n) ρ) ε

/-- Antitonicity of `scalingEntropyFun` in its second argument `ε > 0` for an admissible
semimetric `ρ` under a measure-preserving group action. -/
theorem scalingEntropyFun_anti_eps {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
    [MeasurableConstSMul G X] {μ : Measure X} [SMulInvariantMeasure G X μ]
    (F : ℕ → Finset G) {ρ : X → X → ℝ} (hρ : IsAdmissibleSemimetric μ ρ) (n : ℕ)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    scalingEntropyFun μ F ρ n ε₂ ≤ scalingEntropyFun μ F ρ n ε₁ :=
  epsEntropy_anti (hρ.groupAvgSemimetric (F n)) hε₁ hε

/-- On a probability space, `scalingEntropyFun μ F ρ n ε = 0` for all `1 < ε`. -/
theorem scalingEntropyFun_eq_zero_of_one_lt {G X : Type*} [MeasurableSpace X] [SMul G X]
    (μ : Measure X) [IsProbabilityMeasure μ] (F : ℕ → Finset G) (ρ : X → X → ℝ) (n : ℕ)
    {ε : ℝ} (hε : 1 < ε) : scalingEntropyFun μ F ρ n ε = 0 :=
  epsEntropy_eq_zero_of_one_lt μ (groupAvgSemimetric (F n) ρ) hε

/-- Equivariant measure-preserving measurable equivalences preserve `scalingEntropyFun` under
semimetric pullback. -/
theorem scalingEntropyFun_pullback_eq {G X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [SMul G X] [SMul G Y]
    (e : X ≃ᵐ Y) {μ : Measure X} {ν : Measure Y} (he : MeasurePreserving e μ ν)
    (heq : ∀ (g : G) (x : X), e (g • x) = g • e x)
    (F : ℕ → Finset G) (ρ : Y → Y → ℝ) (n : ℕ) (ε : ℝ) :
    scalingEntropyFun μ F (fun x y ↦ ρ (e x) (e y)) n ε = scalingEntropyFun ν F ρ n ε := by
  have havg : groupAvgSemimetric (F n) (fun x y ↦ ρ (e x) (e y)) =
      fun x y ↦ groupAvgSemimetric (F n) ρ (e x) (e y) := by
    ext x y; simp [heq]
  rw [scalingEntropyFun_def, scalingEntropyFun_def, havg]
  exact epsEntropy_pullback_eq e he (groupAvgSemimetric (F n) ρ) ε

end GroupAvgAndGenerating

/-! ### Asymptotic dominance, equivalence, and asymptotic classes -/

section Asymptotics

/-- Asymptotic dominance `f ≾ g` of sequences `f, g : ℕ → ℝ`: there exists `C > 0` such that
`f n ≤ C * g n` eventually as `n → ∞`. -/
def seqDominates (f g : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, f n ≤ C * g n

theorem seqDominates_def (f g : ℕ → ℝ) :
    seqDominates f g = (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, f n ≤ C * g n) := by rfl

@[simp, grind =]
theorem seqDominates_iff {f g : ℕ → ℝ} :
    seqDominates f g ↔ ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, f n ≤ C * g n := by rfl

/-- Reflexivity of `seqDominates`. -/
theorem seqDominates_refl (f : ℕ → ℝ) : seqDominates f f :=
  ⟨1, zero_lt_one, Eventually.of_forall fun n ↦ by simp⟩

/-- Transitivity of `seqDominates`. -/
theorem seqDominates.trans {f g h : ℕ → ℝ} (hfg : seqDominates f g) (hgh : seqDominates g h) :
    seqDominates f h := by
  obtain ⟨C₁, hC₁, h₁⟩ := hfg
  obtain ⟨C₂, hC₂, h₂⟩ := hgh
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
  filter_upwards [h₁, h₂] with n hn₁ hn₂
  calc f n ≤ C₁ * g n := hn₁
    _ ≤ C₁ * (C₂ * h n) := mul_le_mul_of_nonneg_left hn₂ hC₁.le
    _ = (C₁ * C₂) * h n := (mul_assoc C₁ C₂ (h n)).symm

/-- Eventual pointwise inequality `f n ≤ g n` implies `seqDominates f g`. -/
theorem seqDominates_of_eventually_le {f g : ℕ → ℝ} (h : ∀ᶠ n in atTop, f n ≤ g n) :
    seqDominates f g :=
  ⟨1, zero_lt_one, h.mono fun n hn ↦ by simpa using hn⟩

/-- `seqDominates` is closed under addition on the left. -/
theorem seqDominates.add {f₁ f₂ g : ℕ → ℝ}
    (h₁ : seqDominates f₁ g) (h₂ : seqDominates f₂ g) :
    seqDominates (fun n ↦ f₁ n + f₂ n) g := by
  obtain ⟨C₁, hC₁, hev₁⟩ := h₁
  obtain ⟨C₂, hC₂, hev₂⟩ := h₂
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, ?_⟩
  filter_upwards [hev₁, hev₂] with n hn₁ hn₂
  linarith [add_mul C₁ C₂ (g n)]

/-- Precomposition along `Tendsto m atTop atTop` preserves `seqDominates`. -/
theorem seqDominates.comp_tendsto {f g : ℕ → ℝ} (h : seqDominates f g)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    seqDominates (f ∘ m) (g ∘ m) := by
  obtain ⟨C, hC, hev⟩ := h
  exact ⟨C, hC, hm.eventually hev⟩

/-- If `f` is unbounded above on `ℕ` and `seqDominates f g`, then `g` is unbounded above on `ℕ`. -/
theorem not_bddAbove_of_seqDominates {f g : ℕ → ℝ}
    (hf : ¬ BddAbove (Set.range f)) (hfg : seqDominates f g) :
    ¬ BddAbove (Set.range g) := by
  rintro ⟨B, hB⟩
  obtain ⟨C, hC, hev⟩ := hfg
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hfin : (f '' {n : ℕ | n < N}).Finite := (Set.finite_lt_nat N).image f
  obtain ⟨B₀, hB₀⟩ := hfin.bddAbove
  refine hf ⟨max B₀ (C * B), ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases lt_or_ge n N with hlt | hge
  · exact (hB₀ ⟨n, hlt, rfl⟩).trans (le_max_left _ _)
  · exact ((hN n hge).trans (mul_le_mul_of_nonneg_left (hB ⟨n, rfl⟩) hC.le)).trans
      (le_max_right _ _)

/-- For eventually nonnegative sequences `f, g : ℕ → ℝ`, `seqDominates f g` is equivalent to
`Asymptotics.IsBigO atTop f g`. -/
theorem seqDominates_iff_isBigO {f g : ℕ → ℝ}
    (hf : ∀ᶠ n in atTop, 0 ≤ f n) (hg : ∀ᶠ n in atTop, 0 ≤ g n) :
    seqDominates f g ↔ f =O[atTop] g := by
  rw [Asymptotics.isBigO_iff]
  constructor
  · rintro ⟨C, hC, hev⟩
    refine ⟨C, ?_⟩
    filter_upwards [hf, hg, hev] with n hfn hgn hn
    rwa [Real.norm_of_nonneg hfn, Real.norm_of_nonneg hgn]
  · rintro ⟨C, hev⟩
    refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), ?_⟩
    filter_upwards [hf, hg, hev] with n hfn hgn hn
    rw [Real.norm_of_nonneg hfn, Real.norm_of_nonneg hgn] at hn
    exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) hgn)

/-- For eventually nonnegative `f` and eventually strictly positive `g`, `seqDominates f g` holds
if and only if `limsup (fun n ↦ ENNReal.ofReal (f n / g n)) atTop < ⊤`. -/
theorem seqDominates_iff_limsup_lt_top {f g : ℕ → ℝ}
    (hf : ∀ᶠ n in atTop, 0 ≤ f n) (hg : ∀ᶠ n in atTop, 0 < g n) :
    seqDominates f g ↔ limsup (fun n ↦ ENNReal.ofReal (f n / g n)) atTop < ⊤ := by
  constructor
  · rintro ⟨C, hC, hev⟩
    have hle : ∀ᶠ n in atTop, ENNReal.ofReal (f n / g n) ≤ ENNReal.ofReal C := by
      filter_upwards [hg, hev] with n hgn hn
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hgn).mpr (mul_comm C (g n) ▸ hn))
    exact (limsup_le_of_le ⟨0, fun _ _ ↦ zero_le⟩ hle).trans_lt ENNReal.ofReal_lt_top
  · intro hlt
    let L : ℝ≥0∞ := limsup (fun n ↦ ENNReal.ofReal (f n / g n)) atTop
    have hL_lt : L < L + 1 := ENNReal.lt_add_right hlt.ne one_ne_zero
    have hev_lt : ∀ᶠ n in atTop, ENNReal.ofReal (f n / g n) < L + 1 :=
      eventually_lt_of_limsup_lt hL_lt
    have hne_top : L + 1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hlt.ne, ENNReal.one_ne_top⟩
    let C : ℝ := (L + 1).toReal
    have hC : 0 < C := ENNReal.toReal_pos (by simp) hne_top
    refine ⟨C, hC, ?_⟩
    filter_upwards [hf, hg, hev_lt] with n hfn hgn hn
    have hdiv : f n / g n ≤ C :=
      (ENNReal.ofReal_le_ofReal_iff hC.le).mp ((ENNReal.ofReal_toReal hne_top).symm ▸ hn.le)
    exact mul_comm (g n) C ▸ (div_le_iff₀ hgn).mp hdiv

/-- Asymptotic dominance `Φ ≾ Ψ` of two-variable functions `Φ, Ψ : ℕ → ℝ → ℝ`: for every `ε > 0`
there exists `δ > 0` such that `Φ(·, ε) ≾ Ψ(·, δ)` as `n → ∞`. -/
def scalingDominates (Φ Ψ : ℕ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ seqDominates (fun n ↦ Φ n ε) (fun n ↦ Ψ n δ)

theorem scalingDominates_def (Φ Ψ : ℕ → ℝ → ℝ) :
    scalingDominates Φ Ψ =
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ seqDominates (fun n ↦ Φ n ε) (fun n ↦ Ψ n δ)) := by rfl

@[simp, grind =]
theorem scalingDominates_iff {Φ Ψ : ℕ → ℝ → ℝ} :
    scalingDominates Φ Ψ ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ seqDominates (fun n ↦ Φ n ε) (fun n ↦ Ψ n δ) := by rfl

/-- Reflexivity of `scalingDominates`. -/
theorem scalingDominates_refl (Φ : ℕ → ℝ → ℝ) : scalingDominates Φ Φ :=
  fun ε hε ↦ ⟨ε, hε, seqDominates_refl _⟩

/-- Transitivity of `scalingDominates`. -/
theorem scalingDominates.trans {Φ Ψ Θ : ℕ → ℝ → ℝ}
    (h₁ : scalingDominates Φ Ψ) (h₂ : scalingDominates Ψ Θ) :
    scalingDominates Φ Θ := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, hs₁⟩ := h₁ ε hε
  obtain ⟨δ₂, hδ₂, hs₂⟩ := h₂ δ₁ hδ₁
  exact ⟨δ₂, hδ₂, hs₁.trans hs₂⟩

/-- Reindexing in `n` along `Tendsto m atTop atTop` preserves `scalingDominates`. -/
theorem scalingDominates.comp_tendsto {Φ Ψ : ℕ → ℝ → ℝ}
    (h : scalingDominates Φ Ψ) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    scalingDominates (fun n ε ↦ Φ (m n) ε) (fun n ε ↦ Ψ (m n) ε) := by
  intro ε hε
  obtain ⟨δ, hδ, hs⟩ := h ε hε
  exact ⟨δ, hδ, hs.comp_tendsto hm⟩

/-- Asymptotic equivalence `Φ asymp Ψ` of two-variable functions `Φ, Ψ : ℕ → ℝ → ℝ`. -/
def scalingEquiv (Φ Ψ : ℕ → ℝ → ℝ) : Prop :=
  scalingDominates Φ Ψ ∧ scalingDominates Ψ Φ

theorem scalingEquiv_def (Φ Ψ : ℕ → ℝ → ℝ) :
    scalingEquiv Φ Ψ = (scalingDominates Φ Ψ ∧ scalingDominates Ψ Φ) := by rfl

@[simp, grind =]
theorem scalingEquiv_iff {Φ Ψ : ℕ → ℝ → ℝ} :
    scalingEquiv Φ Ψ ↔ scalingDominates Φ Ψ ∧ scalingDominates Ψ Φ := by rfl

/-- Reflexivity of `scalingEquiv`. -/
theorem scalingEquiv_refl (Φ : ℕ → ℝ → ℝ) : scalingEquiv Φ Φ :=
  ⟨scalingDominates_refl Φ, scalingDominates_refl Φ⟩

/-- Symmetry of `scalingEquiv`. -/
theorem scalingEquiv.symm {Φ Ψ : ℕ → ℝ → ℝ} (h : scalingEquiv Φ Ψ) : scalingEquiv Ψ Φ :=
  ⟨h.2, h.1⟩

/-- Transitivity of `scalingEquiv`. -/
theorem scalingEquiv.trans {Φ Ψ Θ : ℕ → ℝ → ℝ}
    (h₁ : scalingEquiv Φ Ψ) (h₂ : scalingEquiv Ψ Θ) : scalingEquiv Φ Θ :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- The setoid on `ℕ → ℝ → ℝ` induced by `scalingEquiv`. -/
def scalingSetoid : Setoid (ℕ → ℝ → ℝ) where
  r := scalingEquiv
  iseqv := ⟨scalingEquiv_refl, scalingEquiv.symm, scalingEquiv.trans⟩

/-- The quotient type of asymptotic classes `[Φ]` modulo `scalingEquiv`. -/
abbrev ScalingClass : Type := Quotient scalingSetoid

/-- The asymptotic class `[Φ] : ScalingClass` of a two-variable scaling function `Φ : ℕ → ℝ → ℝ`. -/
def scalingClassOf (Φ : ℕ → ℝ → ℝ) : ScalingClass := Quotient.mk scalingSetoid Φ

theorem scalingClassOf_def (Φ : ℕ → ℝ → ℝ) :
    scalingClassOf Φ = Quotient.mk scalingSetoid Φ := by rfl

@[simp, grind =]
theorem scalingClassOf_eq_scalingClassOf_iff {Φ Ψ : ℕ → ℝ → ℝ} :
    scalingClassOf Φ = scalingClassOf Ψ ↔ scalingEquiv Φ Ψ :=
  Quotient.eq (r := scalingSetoid)

/-- `ScalingClass` inherits a canonical partial order from `scalingDominates`. -/
instance instPartialOrderScalingClass : PartialOrder ScalingClass where
  le := Quotient.lift₂ scalingDominates fun _ _ _ _ h₁ h₂ ↦
    propext ⟨fun h ↦ (scalingEquiv_iff.mp h₁).2.trans (h.trans (scalingEquiv_iff.mp h₂).1),
      fun h ↦ (scalingEquiv_iff.mp h₁).1.trans (h.trans (scalingEquiv_iff.mp h₂).2)⟩
  le_refl c := Quotient.inductionOn c scalingDominates_refl
  le_trans a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦ scalingDominates.trans
  le_antisymm a b := Quotient.inductionOn₂ a b fun _ _ h₁ h₂ ↦
    Quotient.sound (scalingEquiv_iff.mpr ⟨h₁, h₂⟩)

@[simp, grind =]
theorem scalingClassOf_le_scalingClassOf_iff {Φ Ψ : ℕ → ℝ → ℝ} :
    scalingClassOf Φ ≤ scalingClassOf Ψ ↔ scalingDominates Φ Ψ := by
  rw [scalingClassOf_def, scalingClassOf_def]
  rfl

end Asymptotics

/-! ### Zatitskiy's invariance theorem -/

section TruncationCutoff

/-- Pointwise truncation reduction for a summable admissible semimetric: for every `η > 0`,
there exist a finite cutoff `M > 0`, a measurable `u : X → ℝ` with `0 ≤ u` and small integral, and
the truncated bounded admissible semimetric `ρ_M = min ρ (2 * M)` such that
`ρ x y ≤ ρ_M x y + u x + u y` everywhere. -/
private lemma exists_bounded_truncation_of_summable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {ρ : X → X → ℝ}
    (hsum : IsSummableSemimetric μ ρ) (hadm : IsAdmissibleSemimetric μ ρ)
    {η : ℝ} (hη : 0 < η) :
    ∃ (M : ℝ) (u : X → ℝ), 0 < M ∧ Measurable u ∧ (∀ x, 0 ≤ u x) ∧ Integrable u μ ∧
      (∫ x, u x ∂μ) < η ∧
      (∀ x y, ρ x y ≤ min (ρ x y) (2 * M) + u x + u y) ∧
      IsAdmissibleSemimetric μ (fun x y ↦ min (ρ x y) (2 * M)) := by
  have hmeas := hadm.isMeasurableSemimetric
  have h_ae : ∀ᵐ x₀ ∂μ, Integrable (fun y ↦ ρ x₀ y) μ :=
    hsum.integrable_uncurry.prod_right_ae
  obtain ⟨x₀, hx₀⟩ := h_ae.exists
  let h : X → ℝ := fun x ↦ ρ x₀ x
  have hh_meas : Measurable h := hmeas.measurable_right x₀
  have hh_nonneg : ∀ x, 0 ≤ h x := fun x ↦ hmeas.nonneg x₀ x
  have htrunc_tendsto :
      Tendsto (fun n : ℕ ↦ ∫ x, (if h x > (n + 1 : ℝ) then h x else 0) ∂μ) atTop (𝓝 0) := by
    have heq_zero : (0 : ℝ) = ∫ _x : X, (0 : ℝ) ∂μ := by simp
    have ht := tendsto_integral_of_dominated_convergence (F := fun n : ℕ ↦ fun x : X ↦
      if h x > (n + 1 : ℝ) then h x else 0) (f := fun _ ↦ (0 : ℝ)) (fun x ↦ h x) ?_ hx₀ ?_ ?_
    · rwa [← heq_zero] at ht
    · intro n
      refine (Measurable.ite (measurableSet_lt measurable_const hh_meas) hh_meas
        measurable_const).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun x ↦ ?_
      have hite_nonneg : 0 ≤ (if h x > (n + 1 : ℝ) then h x else 0) := by
        split_ifs
        · exact hh_nonneg x
        · exact le_rfl
      rw [Real.norm_eq_abs, abs_of_nonneg hite_nonneg]
      split_ifs
      · exact le_rfl
      · exact hh_nonneg x
    · refine Eventually.of_forall fun x ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (h x)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hnot : ¬ (h x > (n + 1 : ℝ)) := by
        have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
        linarith
      simp [hnot]
  obtain ⟨N, hN⟩ := (htrunc_tendsto.eventually (gt_mem_nhds hη)).exists
  let M : ℝ := (N : ℝ) + 1
  have hM : 0 < M := by positivity
  let u : X → ℝ := fun x ↦ if h x > M then h x else 0
  have hu_meas : Measurable u :=
    Measurable.ite (measurableSet_lt measurable_const hh_meas) hh_meas measurable_const
  have hu_nonneg : ∀ x, 0 ≤ u x := fun x ↦ by
    dsimp only [u]; split_ifs <;> [exact hh_nonneg x; exact le_rfl]
  have hu_int : Integrable u μ := by
    refine hx₀.mono hu_meas.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hu_nonneg x), Real.norm_eq_abs,
      abs_of_nonneg (hh_nonneg x)]
    dsimp only [u]; split_ifs <;> [exact le_rfl; exact hh_nonneg x]
  refine ⟨M, u, hM, hu_meas, hu_nonneg, hu_int, hN, fun x y ↦ ?_,
    hadm.min_const (by positivity)⟩
  have htri : ρ x y ≤ h x + h y := by
    simpa [h, hmeas.symm x x₀] using hmeas.triangle x x₀ y
  rcases le_or_gt (ρ x y) (2 * M) with hle | hgt
  · rw [min_eq_left hle]
    linarith [hu_nonneg x, hu_nonneg y]
  · rw [min_eq_right hgt.le]
    by_cases hx : h x > M
    · by_cases hy : h y > M
      · have hux : u x = h x := by simp [u, hx]
        have huy : u y = h y := by simp [u, hy]
        linarith
      · have hux : u x = h x := by simp [u, hx]
        have hy_le : h y ≤ M := not_lt.mp hy
        linarith [hu_nonneg y]
    · have hx_le : h x ≤ M := not_lt.mp hx
      have hy : h y > M := by linarith
      have huy : u y = h y := by simp [u, hy]
      linarith [hu_nonneg x]

/-- Averaging `u` over `F : Finset G` preserves its integral under a `G`-invariant measure and
yields a Markov bound for `{x | δ ≤ avg u x}`. -/
theorem measure_groupAvg_fun_ge_le {G X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] [MeasurableConstSMul G X] (μ : Measure X) [IsFiniteMeasure μ]
    [SMulInvariantMeasure G X μ] (F : Finset G) (hF : F.Nonempty)
    {u : X → ℝ} (hu_meas : Measurable u) (hu_nonneg : ∀ x, 0 ≤ u x) (hu_int : Integrable u μ)
    {δ : ℝ} (hδ : 0 < δ) :
    μ {x : X | δ ≤ (F.card : ℝ)⁻¹ * ∑ g ∈ F, u (g • x)} ≤
      ENNReal.ofReal ((∫ x, u x ∂μ) / δ) := by
  let avg : X → ℝ := fun x ↦ (F.card : ℝ)⁻¹ * ∑ g ∈ F, u (g • x)
  have havg_meas : Measurable avg :=
    measurable_const.mul (Finset.measurable_sum F fun g _ ↦ hu_meas.comp (measurable_const_smul g))
  have havg_nonneg : ∀ x, 0 ≤ avg x := fun x ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun g _ ↦ hu_nonneg (g • x))
  have havg_int : Integrable avg μ := by
    refine Integrable.const_mul (integrable_finsetSum F fun g _ ↦ ?_) _
    exact (measurePreserving_smul g μ).integrable_comp_emb
      (MeasurableEquiv.smul g).measurableEmbedding |>.mpr hu_int
  have havg_integral : ∫ x, avg x ∂μ = ∫ x, u x ∂μ := by
    have hcard : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
    have hint_g : ∀ g ∈ F, Integrable (fun x ↦ u (g • x)) μ := fun g _ ↦
      (measurePreserving_smul g μ).integrable_comp_emb
        (MeasurableEquiv.smul g).measurableEmbedding |>.mpr hu_int
    have hsum_int : ∫ x, (∑ g ∈ F, u (g • x)) ∂μ = ∑ g ∈ F, ∫ x, u (g • x) ∂μ :=
      integral_finsetSum F hint_g
    have heq_g : ∀ g : G, ∫ x, u (g • x) ∂μ = ∫ x, u x ∂μ := fun g ↦
      (measurePreserving_smul g μ).integral_comp' (f := MeasurableEquiv.smul g) u
    calc ∫ x, avg x ∂μ
      _ = (F.card : ℝ)⁻¹ * ∫ x, (∑ g ∈ F, u (g • x)) ∂μ := integral_const_mul _ _
      _ = (F.card : ℝ)⁻¹ * ∑ g ∈ F, ∫ x, u (g • x) ∂μ := by rw [hsum_int]
      _ = (F.card : ℝ)⁻¹ * ∑ _g ∈ F, ∫ x, u x ∂μ := by
        congr 1; exact Finset.sum_congr rfl fun g _ ↦ heq_g g
      _ = ∫ x, u x ∂μ := by simp [inv_mul_cancel_left₀ hcard.ne']
  have hmarkov : δ * μ.real {x : X | δ ≤ avg x} ≤ ∫ x, avg x ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall havg_nonneg) havg_int δ
  have hfin : μ {x : X | δ ≤ avg x} ≠ ⊤ := measure_ne_top μ _
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [measureReal_def, havg_integral] at hmarkov
  exact (le_div_iff₀ hδ).mpr (mul_comm _ δ ▸ hmarkov)

/-- Passing from an arbitrary summable admissible semimetric `ρ` to its bounded cutoff
`min ρ (2 * M)` shifts `scalingEntropyFun` at most by shrinking `ε` to `ε / 4`. -/
theorem exists_bounded_cutoff_scalingEntropyFun_le {G X : Type*} [Group G]
    [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X] (μ : Measure X)
    [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ] (F : ℕ → Finset G)
    (hF : ∀ n, (F n).Nonempty) {ρ : X → X → ℝ}
    (hsum : IsSummableSemimetric μ ρ) (hadm : IsAdmissibleSemimetric μ ρ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ IsAdmissibleSemimetric μ (fun x y ↦ min (ρ x y) (2 * M)) ∧
      ∀ n, scalingEntropyFun μ F ρ n ε ≤
        scalingEntropyFun μ F (fun x y ↦ min (ρ x y) (2 * M)) n (ε / 4) := by
  have hη : 0 < ε ^ 2 / 16 := by positivity
  obtain ⟨M, u, hM, hu_meas, hu_nonneg, hu_int, hu_lt, hpt, hadmM⟩ :=
    exists_bounded_truncation_of_summable hsum hadm hη
  refine ⟨M, hM, hadmM, fun n ↦ ?_⟩
  let S : Set X := {x : X | ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, u (g • x) < ε / 4}
  have hS_meas : MeasurableSet S := by
    refine measurableSet_lt ?_ measurable_const
    exact measurable_const.mul
      (Finset.measurable_sum (F n) fun g _ ↦ hu_meas.comp (measurable_const_smul g))
  have hS_compl : Sᶜ = {x : X | ε / 4 ≤ ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, u (g • x)} := by
    ext x; simp [S]
  have hμS : μ Sᶜ ≤ ENNReal.ofReal (ε / 4) := by
    rw [hS_compl]
    refine (measure_groupAvg_fun_ge_le μ (F n) (hF n) hu_meas hu_nonneg hu_int
      (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [sq (ε)]
  have hbound : ∀ x ∈ S, ∀ y ∈ S,
      groupAvgSemimetric (F n) ρ x y ≤
        1 * groupAvgSemimetric (F n) (fun a b ↦ min (ρ a b) (2 * M)) x y + ε / 2 := by
    intro x hx y hy
    have hcard : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF n).card_pos
    have hsum_pt : ∑ g ∈ F n, ρ (g • x) (g • y) ≤
        ∑ g ∈ F n, (min (ρ (g • x) (g • y)) (2 * M) + u (g • x) + u (g • y)) :=
      Finset.sum_le_sum fun g _ ↦ hpt (g • x) (g • y)
    have havg_le : groupAvgSemimetric (F n) ρ x y ≤
        groupAvgSemimetric (F n) (fun a b ↦ min (ρ a b) (2 * M)) x y +
          ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, u (g • x) +
          ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, u (g • y) := by
      simp only [groupAvgSemimetric_def]
      calc ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, ρ (g • x) (g • y)
        _ ≤ ((F n).card : ℝ)⁻¹ *
            ∑ g ∈ F n, (min (ρ (g • x) (g • y)) (2 * M) + u (g • x) + u (g • y)) :=
          mul_le_mul_of_nonneg_left hsum_pt (inv_nonneg.mpr hcard.le)
        _ = ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, min (ρ (g • x) (g • y)) (2 * M) +
            ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, u (g • x) +
            ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, u (g • y) := by
          simp only [Finset.sum_add_distrib, mul_add]
    have hx' : ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, u (g • x) < ε / 4 := by simpa [S] using hx
    have hy' : ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, u (g • y) < ε / 4 := by simpa [S] using hy
    linarith
  exact epsEntropy_le_of_perturbation ((hadm.groupAvgSemimetric (F n)))
    (hadmM.groupAvgSemimetric (F n)) hS_meas (by positivity) zero_lt_one (by positivity)
    (by positivity) hμS hbound (by linarith) (by linarith)


end TruncationCutoff

end Papers.arxiv_2311_17580
