module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimo Marino, Doriano Brogioli,
   "Covariant Lyapunov vectors as global solutions of a partial differential equation on the
   phase space", arXiv:2301.12543v3, https://arxiv.org/abs/2301.12543, DOI:
   https://doi.org/10.1088/1751-8121/ae1f6d. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12543.Defs
public import Papers.arxiv_2301_12543.CatSuspension
public import TauCeti.Geometry.Manifold.Riemannian.Sum.Basic

import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Papers.arxiv_2301_12543.Counterexamples
import Papers.arxiv_2301_12543.NormalizedField
import TauCeti.Geometry.Manifold.Flow.Basic
import TauCeti.Geometry.Manifold.Flow.Related
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Related

/-!
# Counterexamples for Foliation-to-CLF Converse Hypotheses

Compact smooth Riemannian manifold counterexamples documenting the strict-positivity and linear
independence hypotheses needed for Propositions 7.2 and 7.3 of Massimo Marino and Doriano
Brogioli, `arXiv:2301.12543v3` (`lyapunov.tex`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_12543.TwoCat`, `Papers.arxiv_2301_12543.twoCatMeasure`,
  `Papers.arxiv_2301_12543.twoCatSplitFoliation`,
  `Papers.arxiv_2301_12543.twoCatSplitFoliation_ne_span`: compact disconnected Riemannian
  manifold with an invariant ergodic probability measure not strictly positive on nonempty open
  sets and a flow-invariant foliation matching different CLFs on the two components.
* `Papers.arxiv_2301_12543.not_linearIndependent_dupCLFs`,
  `Papers.arxiv_2301_12543.catWeakStableFoliation_ne_span_dupCLFs`: compact connected
  `CatSuspension` with `catMeasure.IsOpenPosMeasure` and non-independent CLFs
  `![catUnstableField, catUnstableField]`, showing linear independence is needed in
  Propositions 7.2 and 7.3.

## Source correspondence

* Section 7, Propositions 7.2–7.3 (lines 1442–1458 and 1569–1582
  of `arXiv:2301.12543v3`).

## Formalization notes

See `Papers/arxiv_2301_12543/README.md` (`## Formalization Notes`) for the omitted
`μ.IsOpenPosMeasure` and linear independence hypotheses in Propositions 7.2 and 7.3 of
`arXiv:2301.12543v3`.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_12543

open Bundle Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace Topology
open scoped Papers.arxiv_2301_12543

private lemma mem_leaf_flowOf_of_mem_distribution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I 1 X] [IsManifold I (∞ + 1) X] [T2Space X] [BoundarylessManifold I X]
    {F : (x : X) → TangentSpace I x} (hF : ContMDiff I I.tangent ∞ (T% F))
    (hcomp : TauCeti.IsCompleteVectorField F)
    (Φ : TauCeti.Foliation I ∞ X 2) (hF_mem : ∀ z, F z ∈ Φ.distribution z)
    (z : X) (t : ℝ) : TauCeti.flowOf F t z ∈ Φ.leaf z := by
  by_cases ht0 : t = 0
  · subst ht0; rw [TauCeti.flowOf_zero]; exact Φ.mem_leaf_self z
  have hF₁ : ContMDiff I I.tangent 1 (T% F) := hF.of_le (by simp)
  let γ : ℝ → X := fun s ↦ TauCeti.flowOf F s z
  have hγ_mdiff : ContMDiff 𝓘(ℝ, ℝ) I 1 γ := fun s ↦
    TauCeti.contMDiffAt_flowOf_comp le_rfl hF₁ contMDiffAt_id contMDiffAt_const
      (hcomp.mem_flowDomain s z)
  have hlt : min 0 t < max 0 t := min_lt_max.mpr (Ne.symm ht0)
  have htan : ∀ u ∈ Icc (min 0 t) (max 0 t),
      TauCeti.Manifold.curveVelocityWithin I γ (Icc (min 0 t) (max 0 t)) u ∈
        Φ.distribution (γ u) := by
    intro u hu
    have hdom : {s | (s, z) ∈ TauCeti.flowDomain F} ∈ 𝓝 u := by
      rw [show {s | (s, z) ∈ TauCeti.flowDomain F} = univ from
        eq_univ_iff_forall.mpr fun s ↦ hcomp.mem_flowDomain s z]
      exact Filter.univ_mem
    have hm := (TauCeti.isMIntegralCurveOn_flowOf hF₁ z).isMIntegralCurveAt hdom
    have hvel := TauCeti.Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt
      hm.hasMFDerivAt.hasMFDerivWithinAt (uniqueDiffOn_Icc hlt u hu)
    rw [hvel]
    exact hF_mem (γ u)
  rw [TauCeti.Foliation.mem_leaf]
  simpa [γ, TauCeti.flowOf_zero] using
    Φ.sameLeaf_of_contMDiffOn_of_tangent hγ_mdiff.contMDiffOn htan
      (mem_Icc.mpr ⟨min_le_left 0 t, le_max_left 0 t⟩)
      (mem_Icc.mpr ⟨min_le_right 0 t, le_max_right 0 t⟩)

local instance instIsManifoldCatSuspensionOneMeasure : IsManifold CatModel 1 CatSuspension :=
  IsManifold.of_le (n := ∞) (by simp)

local instance instIsManifoldCatSumOne :
    IsManifold CatModel 1 (CatSuspension ⊕ CatSuspension) :=
  IsManifold.of_le (n := ∞) (by simp)

local instance instIsManifoldCatSumSucc :
    IsManifold CatModel (∞ + 1) (CatSuspension ⊕ CatSuspension) :=
  IsManifold.of_le (n := ∞) (by simp)

/-! ### 1. Counterexample C — Props 7.2/7.3 missing `μ.IsOpenPosMeasure` -/

section CounterexampleC

/-- Smooth Sol-adapted Riemannian metric packaged as a `ContMDiffRiemannianMetric` on
`CatSuspension`. -/
def catMetric :
    Bundle.ContMDiffRiemannianMetric CatModel ∞ (ℝ × (ℝ × ℝ))
      (TangentSpace CatModel : CatSuspension → Type _) :=
  Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := CatModel) (n := ∞)
    (F := ℝ × (ℝ × ℝ)) (V := (TangentSpace CatModel : CatSuspension → Type _))

/-- Disjoint-union smooth Riemannian metric `catMetric ⊕ catMetric` on
`CatSuspension ⊕ CatSuspension`. -/
def twoCatMetric :
    Bundle.ContMDiffRiemannianMetric CatModel ∞ (ℝ × (ℝ × ℝ))
      (TangentSpace CatModel : (CatSuspension ⊕ CatSuspension) → Type _) :=
  catMetric.sumTangentSpace catMetric

/-- Compact disconnected three-dimensional smooth Riemannian manifold of two copies of
`CatSuspension`. -/
abbrev TwoCat : Type := TauCeti.WithMetric twoCatMetric

/-- Hausdorff separation on `TwoCat`. -/
theorem twoCat_t2Space : T2Space TwoCat :=
  (TauCeti.WithMetric.homeomorph twoCatMetric).symm.t2Space

/-- Scoped Hausdorff instance on `TwoCat`. -/
scoped instance instT2SpaceTwoCat : T2Space TwoCat := twoCat_t2Space

/-- Boundaryless manifold structure on `TwoCat`. -/
theorem twoCat_boundaryless : BoundarylessManifold CatModel TwoCat := by
  have _ : BoundarylessManifold CatModel (CatSuspension ⊕ CatSuspension) :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty (by
      simp [ModelWithCorners.Boundaryless.boundary_eq_empty])
  exact (TauCeti.WithMetric.diffeomorph twoCatMetric ∞).symm.boundarylessManifold (by simp)

/-- Scoped boundaryless instance on `TwoCat`. -/
scoped instance instBoundarylessManifoldTwoCat : BoundarylessManifold CatModel TwoCat :=
  twoCat_boundaryless

/-- Scoped `C^1` manifold instance on `TwoCat`. -/
scoped instance instIsManifoldTwoCatOne : IsManifold CatModel 1 TwoCat :=
  IsManifold.of_le (n := ∞) (by simp)

/-- Scoped `C^2` manifold instance on `TwoCat`. -/
scoped instance instIsManifoldTwoCatTwo : IsManifold CatModel 2 TwoCat :=
  IsManifold.of_le (n := ∞) (by simp)

/-- Scoped `C^(∞ + 1)` manifold instance on `TwoCat` for smooth foliations. -/
scoped instance instIsManifoldTwoCatSucc : IsManifold CatModel (∞ + 1) TwoCat :=
  IsManifold.of_le (n := ∞) (by simp)

/-- Open smooth embedding of `CatSuspension` onto the left component of `TwoCat`. -/
def twoCatInl : CatSuspension → TwoCat :=
  TauCeti.WithMetric.toWithMetric twoCatMetric ∘ Sum.inl

/-- Open smooth embedding of `CatSuspension` onto the right component of `TwoCat`. -/
def twoCatInr : CatSuspension → TwoCat :=
  TauCeti.WithMetric.toWithMetric twoCatMetric ∘ Sum.inr

/-- `twoCatInl` is an open embedding into `TwoCat`. -/
theorem isOpenEmbedding_twoCatInl : Topology.IsOpenEmbedding twoCatInl := by
  rw [show twoCatInl = ⇑(TauCeti.WithMetric.homeomorph twoCatMetric).symm ∘ Sum.inl by
    funext x; simp [twoCatInl]]
  exact (TauCeti.WithMetric.homeomorph twoCatMetric).symm.isOpenEmbedding.comp
    Topology.IsOpenEmbedding.inl

/-- `twoCatInr` is an open embedding into `TwoCat`. -/
theorem isOpenEmbedding_twoCatInr : Topology.IsOpenEmbedding twoCatInr := by
  rw [show twoCatInr = ⇑(TauCeti.WithMetric.homeomorph twoCatMetric).symm ∘ Sum.inr by
    funext x; simp [twoCatInr]]
  exact (TauCeti.WithMetric.homeomorph twoCatMetric).symm.isOpenEmbedding.comp
    Topology.IsOpenEmbedding.inr

/-- Smoothness of `twoCatInl`. -/
theorem contMDiff_twoCatInl : ContMDiff CatModel CatModel ∞ twoCatInl :=
  (TauCeti.WithMetric.contMDiff_toWithMetric (g := twoCatMetric)).comp ContMDiff.inl

/-- Smoothness of `twoCatInr`. -/
theorem contMDiff_twoCatInr : ContMDiff CatModel CatModel ∞ twoCatInr :=
  (TauCeti.WithMetric.contMDiff_toWithMetric (g := twoCatMetric)).comp ContMDiff.inr

private lemma mfderiv_twoCatInl (x : CatSuspension) :
    mfderiv CatModel CatModel twoCatInl x =
      ContinuousLinearMap.id ℝ (TangentSpace CatModel x) := by
  have h1 : MDifferentiableAt CatModel CatModel
      (TauCeti.WithMetric.toWithMetric twoCatMetric) (Sum.inl x) :=
    (TauCeti.WithMetric.hasMFDerivAt_toWithMetric (g := twoCatMetric) _).mdifferentiableAt
  have h2 : MDifferentiableAt CatModel CatModel (Sum.inl : CatSuspension →
      CatSuspension ⊕ CatSuspension) x := (ContMDiff.inl (n := ∞)).mdifferentiableAt (by simp)
  ext v
  change mfderiv CatModel CatModel (TauCeti.WithMetric.toWithMetric twoCatMetric ∘ Sum.inl) x v = _
  rw [mfderiv_comp_apply x h1 h2 v, TauCeti.WithMetric.mfderiv_toWithMetric_apply,
    mfderiv_sumInl (p := Sum.inl x)]
  rfl

private lemma mfderiv_twoCatInr (x : CatSuspension) :
    mfderiv CatModel CatModel twoCatInr x =
      ContinuousLinearMap.id ℝ (TangentSpace CatModel x) := by
  have h1 : MDifferentiableAt CatModel CatModel
      (TauCeti.WithMetric.toWithMetric twoCatMetric) (Sum.inr x) :=
    (TauCeti.WithMetric.hasMFDerivAt_toWithMetric (g := twoCatMetric) _).mdifferentiableAt
  have h2 : MDifferentiableAt CatModel CatModel (Sum.inr : CatSuspension →
      CatSuspension ⊕ CatSuspension) x := (ContMDiff.inr (n := ∞)).mdifferentiableAt (by simp)
  ext v
  change mfderiv CatModel CatModel (TauCeti.WithMetric.toWithMetric twoCatMetric ∘ Sum.inr) x v = _
  rw [mfderiv_comp_apply x h1 h2 v, TauCeti.WithMetric.mfderiv_toWithMetric_apply,
    mfderiv_sumInr (M := CatSuspension) (q' := x)]
  rfl

private lemma inner_twoCatInl (x : CatSuspension) (v w : TangentSpace CatModel x) :
    inner ℝ (mfderiv CatModel CatModel twoCatInl x v)
        (mfderiv CatModel CatModel twoCatInl x w) = inner ℝ v w := by
  rw [TauCeti.WithMetric.inner_def]
  have hm (u : TangentSpace CatModel x) :
      mfderiv CatModel CatModel TauCeti.WithMetric.ofWithMetric (twoCatInl x)
          (mfderiv CatModel CatModel twoCatInl x u) =
        mfderiv CatModel CatModel
          (Sum.inl : CatSuspension → CatSuspension ⊕ CatSuspension) x u := by
    have hof : MDifferentiableAt CatModel CatModel TauCeti.WithMetric.ofWithMetric (twoCatInl x) :=
      (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric (g := twoCatMetric) _).mdifferentiableAt
    have hin : MDifferentiableAt CatModel CatModel twoCatInl x :=
      (contMDiff_twoCatInl x).mdifferentiableAt (by simp)
    rw [← mfderiv_comp_apply x hof hin u]
    rfl
  have hsum_id (u : TangentSpace CatModel x) :
      mfderiv CatModel CatModel (Sum.inl : CatSuspension → CatSuspension ⊕ CatSuspension) x u =
        u := by
    rw [mfderiv_sumInl (p := Sum.inl x)]
    rfl
  have hLHS : twoCatMetric.inner (Sum.inl x)
      (mfderiv CatModel CatModel TauCeti.WithMetric.ofWithMetric (twoCatInl x)
        (mfderiv CatModel CatModel twoCatInl x v))
      (mfderiv CatModel CatModel TauCeti.WithMetric.ofWithMetric (twoCatInl x)
        (mfderiv CatModel CatModel twoCatInl x w)) =
      twoCatMetric.inner (Sum.inl x) v w := by
    rw [hm v, hm w]
    exact (congrArg (fun a ↦ twoCatMetric.inner (Sum.inl x) a _) (hsum_id v)).trans
      (congrArg (twoCatMetric.inner (Sum.inl x) v) (hsum_id w))
  change twoCatMetric.inner (Sum.inl x) _ _ = _
  rw [hLHS]
  dsimp only [twoCatMetric]
  rw [Bundle.ContMDiffRiemannianMetric.sumTangentSpace_inner_inl]
  dsimp only [catMetric]
  rw [Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
  rfl

private lemma inner_twoCatInr (x : CatSuspension) (v w : TangentSpace CatModel x) :
    inner ℝ (mfderiv CatModel CatModel twoCatInr x v)
        (mfderiv CatModel CatModel twoCatInr x w) = inner ℝ v w := by
  rw [TauCeti.WithMetric.inner_def]
  have hm (u : TangentSpace CatModel x) :
      mfderiv CatModel CatModel TauCeti.WithMetric.ofWithMetric (twoCatInr x)
          (mfderiv CatModel CatModel twoCatInr x u) =
        mfderiv CatModel CatModel
          (Sum.inr : CatSuspension → CatSuspension ⊕ CatSuspension) x u := by
    have hof : MDifferentiableAt CatModel CatModel TauCeti.WithMetric.ofWithMetric (twoCatInr x) :=
      (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric (g := twoCatMetric) _).mdifferentiableAt
    have hin : MDifferentiableAt CatModel CatModel twoCatInr x :=
      (contMDiff_twoCatInr x).mdifferentiableAt (by simp)
    rw [← mfderiv_comp_apply x hof hin u]
    rfl
  have hsum_id (u : TangentSpace CatModel x) :
      mfderiv CatModel CatModel (Sum.inr : CatSuspension → CatSuspension ⊕ CatSuspension) x u =
        u := by
    rw [mfderiv_sumInr (M := CatSuspension) (q' := x)]
    rfl
  have hLHS : twoCatMetric.inner (Sum.inr x)
      (mfderiv CatModel CatModel TauCeti.WithMetric.ofWithMetric (twoCatInr x)
        (mfderiv CatModel CatModel twoCatInr x v))
      (mfderiv CatModel CatModel TauCeti.WithMetric.ofWithMetric (twoCatInr x)
        (mfderiv CatModel CatModel twoCatInr x w)) =
      twoCatMetric.inner (Sum.inr x) v w := by
    rw [hm v, hm w]
    exact (congrArg (fun a ↦ twoCatMetric.inner (Sum.inr x) a _) (hsum_id v)).trans
      (congrArg (twoCatMetric.inner (Sum.inr x) v) (hsum_id w))
  change twoCatMetric.inner (Sum.inr x) _ _ = _
  rw [hLHS]
  dsimp only [twoCatMetric]
  rw [Bundle.ContMDiffRiemannianMetric.sumTangentSpace_inner_inr]
  dsimp only [catMetric]
  rw [Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
  rfl

private def twoCatLiftField (V₁ V₂ : (x : CatSuspension) → TangentSpace CatModel x)
    (z : TwoCat) : TangentSpace CatModel z :=
  mfderiv CatModel CatModel (TauCeti.WithMetric.toWithMetric twoCatMetric) z.ofWithMetric
    (match z.ofWithMetric with
    | Sum.inl x => mfderiv CatModel CatModel Sum.inl x (V₁ x)
    | Sum.inr x => mfderiv CatModel CatModel Sum.inr x (V₂ x))

private lemma twoCatLiftField_inl (V₁ V₂ : (x : CatSuspension) → TangentSpace CatModel x)
    (x : CatSuspension) :
    twoCatLiftField V₁ V₂ (twoCatInl x) = mfderiv CatModel CatModel twoCatInl x (V₁ x) := by
  dsimp only [twoCatLiftField]
  change mfderiv CatModel CatModel (TauCeti.WithMetric.toWithMetric twoCatMetric) (Sum.inl x)
      (mfderiv CatModel CatModel Sum.inl x (V₁ x)) =
    mfderiv CatModel CatModel twoCatInl x (V₁ x)
  rw [TauCeti.WithMetric.mfderiv_toWithMetric_apply, mfderiv_sumInl (p := Sum.inl x),
    mfderiv_twoCatInl]
  rfl

private lemma twoCatLiftField_inr (V₁ V₂ : (x : CatSuspension) → TangentSpace CatModel x)
    (x : CatSuspension) :
    twoCatLiftField V₁ V₂ (twoCatInr x) = mfderiv CatModel CatModel twoCatInr x (V₂ x) := by
  dsimp only [twoCatLiftField]
  change mfderiv CatModel CatModel (TauCeti.WithMetric.toWithMetric twoCatMetric) (Sum.inr x)
      (mfderiv CatModel CatModel Sum.inr x (V₂ x)) =
    mfderiv CatModel CatModel twoCatInr x (V₂ x)
  rw [TauCeti.WithMetric.mfderiv_toWithMetric_apply,
    mfderiv_sumInr (M := CatSuspension) (q' := x), mfderiv_twoCatInr]
  rfl

private lemma contMDiff_twoCatLiftField
    {V₁ V₂ : (x : CatSuspension) → TangentSpace CatModel x}
    (hV₁ : ContMDiff CatModel CatModel.tangent ∞ (T% V₁))
    (hV₂ : ContMDiff CatModel CatModel.tangent ∞ (T% V₂)) :
    ContMDiff CatModel CatModel.tangent ∞ (T% (twoCatLiftField V₁ V₂)) := by
  intro z₀
  rcases hq : z₀.ofWithMetric with x₀ | x₀
  · let g : TwoCat → CatSuspension :=
      Sum.elim id (fun _ ↦ x₀) ∘ TauCeti.WithMetric.ofWithMetric
    have hg : ContMDiff CatModel CatModel ∞ g :=
      (contMDiff_id.sumElim contMDiff_const).comp
        (TauCeti.WithMetric.contMDiff_ofWithMetric (g := twoCatMetric))
    have hcomp : ContMDiffAt CatModel CatModel.tangent ∞
        (tangentMap CatModel CatModel twoCatInl ∘ (T% V₁) ∘ g) z₀ :=
      (contMDiff_twoCatInl.contMDiff_tangentMap le_rfl).contMDiffAt.comp z₀
        (((hV₁ (g z₀)).comp z₀ (hg z₀)))
    refine hcomp.congr_of_eventuallyEq ?_
    have hz_open : range twoCatInl ∈ 𝓝 z₀ := by
      refine isOpenEmbedding_twoCatInl.isOpen_range.mem_nhds ?_
      refine ⟨x₀, ?_⟩
      apply TauCeti.WithMetric.ofWithMetric_injective
      exact hq.symm
    filter_upwards [hz_open] with z hz
    obtain ⟨x, rfl⟩ := hz
    have hgx : g (twoCatInl x) = x := by
      dsimp [g, twoCatInl]
    dsimp only [Function.comp_apply, tangentMap]
    rw [hgx, twoCatLiftField_inl]
  · let g : TwoCat → CatSuspension :=
      Sum.elim (fun _ ↦ x₀) id ∘ TauCeti.WithMetric.ofWithMetric
    have hg : ContMDiff CatModel CatModel ∞ g :=
      (contMDiff_const.sumElim contMDiff_id).comp
        (TauCeti.WithMetric.contMDiff_ofWithMetric (g := twoCatMetric))
    have hcomp : ContMDiffAt CatModel CatModel.tangent ∞
        (tangentMap CatModel CatModel twoCatInr ∘ (T% V₂) ∘ g) z₀ :=
      (contMDiff_twoCatInr.contMDiff_tangentMap le_rfl).contMDiffAt.comp z₀
        (((hV₂ (g z₀)).comp z₀ (hg z₀)))
    refine hcomp.congr_of_eventuallyEq ?_
    have hz_open : range twoCatInr ∈ 𝓝 z₀ := by
      refine isOpenEmbedding_twoCatInr.isOpen_range.mem_nhds ?_
      refine ⟨x₀, ?_⟩
      apply TauCeti.WithMetric.ofWithMetric_injective
      exact hq.symm
    filter_upwards [hz_open] with z hz
    obtain ⟨x, rfl⟩ := hz
    have hgx : g (twoCatInr x) = x := by
      dsimp [g, twoCatInr]
    dsimp only [Function.comp_apply, tangentMap]
    rw [hgx, twoCatLiftField_inr]

/-- Smooth suspension vector field transported to both copies of `TwoCat`. -/
def twoCatField : (z : TwoCat) → TangentSpace CatModel z :=
  twoCatLiftField catVectorField catVectorField

/-- Smooth unstable covariant Lyapunov field transported to both copies of `TwoCat`. -/
def twoCatUnstable : (z : TwoCat) → TangentSpace CatModel z :=
  twoCatLiftField catUnstableField catUnstableField

/-- Smooth stable covariant Lyapunov field transported to both copies of `TwoCat`. -/
def twoCatStable : (z : TwoCat) → TangentSpace CatModel z :=
  twoCatLiftField catStableField catStableField

private def twoCatSplitSecond : (z : TwoCat) → TangentSpace CatModel z :=
  twoCatLiftField catUnstableField catStableField

/-- Smoothness of `twoCatField`. -/
theorem contMDiff_twoCatField : ContMDiff CatModel CatModel.tangent ∞ (T% twoCatField) :=
  contMDiff_twoCatLiftField contMDiff_catVectorField contMDiff_catVectorField

/-- Smoothness of `twoCatUnstable`. -/
theorem contMDiff_twoCatUnstable : ContMDiff CatModel CatModel.tangent ∞ (T% twoCatUnstable) :=
  contMDiff_twoCatLiftField contMDiff_catUnstableField contMDiff_catUnstableField

/-- Smoothness of `twoCatStable`. -/
theorem contMDiff_twoCatStable : ContMDiff CatModel CatModel.tangent ∞ (T% twoCatStable) :=
  contMDiff_twoCatLiftField contMDiff_catStableField contMDiff_catStableField

private lemma contMDiff_twoCatSplitSecond :
    ContMDiff CatModel CatModel.tangent ∞ (T% twoCatSplitSecond) :=
  contMDiff_twoCatLiftField contMDiff_catUnstableField contMDiff_catStableField

/-- Completeness of `twoCatField` on compact `TwoCat`. -/
theorem isCompleteVectorField_twoCatField : TauCeti.IsCompleteVectorField twoCatField :=
  TauCeti.isCompleteVectorField_of_compactSpace (contMDiff_twoCatField.of_le (by simp))

private lemma twoCatInl_flowOf (t : ℝ) (x : CatSuspension) :
    twoCatInl (TauCeti.flowOf catVectorField t x) =
      TauCeti.flowOf twoCatField t (twoCatInl x) :=
  _root_.MDifferentiable.apply_flowOf (contMDiff_twoCatInl.mdifferentiable (by simp))
    (contMDiff_twoCatField.of_le (by simp))
    (fun y ↦ (twoCatLiftField_inl catVectorField catVectorField y).symm)
    (isCompleteVectorField_catVectorField.mem_flowDomain t x)

private lemma twoCatInr_flowOf (t : ℝ) (x : CatSuspension) :
    twoCatInr (TauCeti.flowOf catVectorField t x) =
      TauCeti.flowOf twoCatField t (twoCatInr x) :=
  _root_.MDifferentiable.apply_flowOf (contMDiff_twoCatInr.mdifferentiable (by simp))
    (contMDiff_twoCatField.of_le (by simp))
    (fun y ↦ (twoCatLiftField_inr catVectorField catVectorField y).symm)
    (isCompleteVectorField_catVectorField.mem_flowDomain t x)

/-- Probability measure `Measure.map twoCatInl catMeasure` supported on the left component of
`TwoCat`. -/
def twoCatMeasure : Measure TwoCat :=
  Measure.map twoCatInl catMeasure

/-- `twoCatMeasure` is a probability measure on `TwoCat`. -/
theorem isProbabilityMeasure_twoCatMeasure : IsProbabilityMeasure twoCatMeasure := by
  dsimp only [twoCatMeasure]
  infer_instance

/-- Scoped probability-measure instance for `twoCatMeasure`. -/
scoped instance instIsProbabilityMeasureTwoCatMeasure : IsProbabilityMeasure twoCatMeasure :=
  isProbabilityMeasure_twoCatMeasure

/-- `twoCatMeasure` fails `IsOpenPosMeasure`: it vanishes on the nonempty open right component. -/
theorem not_isOpenPosMeasure_twoCatMeasure : ¬ twoCatMeasure.IsOpenPosMeasure := by
  intro hpos
  have hopen : IsOpen (range twoCatInr) := isOpenEmbedding_twoCatInr.isOpen_range
  have hne : (range twoCatInr).Nonempty := ⟨twoCatInr (catMk 0 (0, 0)), mem_range_self _⟩
  have hzero : twoCatMeasure (range twoCatInr) = 0 := by
    rw [twoCatMeasure, Measure.map_apply isOpenEmbedding_twoCatInl.continuous.measurable
      hopen.measurableSet]
    have hemp : twoCatInl ⁻¹' range twoCatInr = ∅ := by
      ext x
      simp only [mem_preimage, mem_range, mem_empty_iff_false, iff_false]
      rintro ⟨y, hy⟩
      have hof := congrArg TauCeti.WithMetric.ofWithMetric hy
      simp only [twoCatInl, twoCatInr, Function.comp_apply,
        TauCeti.WithMetric.ofWithMetric_toWithMetric] at hof
      exact Sum.inr_ne_inl hof
    rw [hemp, measure_empty]
  exact (hopen.measure_pos twoCatMeasure hne).ne' hzero

/-- Measure preservation of `TauCeti.flowOf twoCatField t` for `twoCatMeasure`. -/
theorem measurePreserving_flowOf_twoCatField (t : ℝ) :
    MeasurePreserving (TauCeti.flowOf twoCatField t) twoCatMeasure twoCatMeasure := by
  have hmeas_flow : Measurable (TauCeti.flowOf twoCatField t) :=
    (contMDiff_flowOf (contMDiff_twoCatField.of_le (by simp))
      isCompleteVectorField_twoCatField t).continuous.measurable
  refine ⟨hmeas_flow, ?_⟩
  rw [twoCatMeasure, Measure.map_map hmeas_flow isOpenEmbedding_twoCatInl.continuous.measurable,
    show TauCeti.flowOf twoCatField t ∘ twoCatInl =
        twoCatInl ∘ TauCeti.flowOf catVectorField t from funext fun x ↦ (twoCatInl_flowOf t x).symm,
    ← Measure.map_map isOpenEmbedding_twoCatInl.continuous.measurable
      (contMDiff_flowOf_catVectorField t).continuous.measurable,
    (measurePreserving_flowOf_catVectorField t).map_eq]

/-- Ergodicity of `TauCeti.flowOf twoCatField` with respect to `twoCatMeasure`. -/
theorem isErgodicSemiflow_flowOf_twoCatField :
    MeasureTheory.IsErgodicSemiflow (TauCeti.flowOf twoCatField) twoCatMeasure := by
  rw [MeasureTheory.isErgodicSemiflow_iff]
  intro A hA hinv
  let B : Set CatSuspension := twoCatInl ⁻¹' A
  have hB_meas : MeasurableSet B := hA.preimage isOpenEmbedding_twoCatInl.continuous.measurable
  have hB_inv : ∀ t : ℝ, 0 ≤ t → TauCeti.flowOf catVectorField t ⁻¹' B = B := by
    intro t ht
    ext x
    change twoCatInl (TauCeti.flowOf catVectorField t x) ∈ A ↔ twoCatInl x ∈ A
    rw [twoCatInl_flowOf t x]
    exact Set.ext_iff.mp (hinv t ht) (twoCatInl x)
  rcases (MeasureTheory.isErgodicSemiflow_iff.mp isErgodicSemiflow_flowOf_catVectorField)
      hB_meas hB_inv with h0 | h0c
  · left
    rw [twoCatMeasure, Measure.map_apply isOpenEmbedding_twoCatInl.continuous.measurable hA]
    exact h0
  · right
    rw [twoCatMeasure, Measure.map_apply isOpenEmbedding_twoCatInl.continuous.measurable hA.compl]
    exact h0c

private lemma twoCat_orthonormal_frame (z : TwoCat) :
    Orthonormal ℝ ![twoCatField z, twoCatUnstable z, twoCatStable z] := by
  have hcase {x : CatSuspension} {V : Fin 3 → TangentSpace CatModel x}
      (hV : Orthonormal ℝ V) (f : CatSuspension → TwoCat)
      (hf : ∀ u w : TangentSpace CatModel x,
        inner ℝ (mfderiv CatModel CatModel f x u) (mfderiv CatModel CatModel f x w) =
          inner ℝ u w) :
      Orthonormal ℝ (fun i : Fin 3 ↦ mfderiv CatModel CatModel f x (V i)) := by
    refine ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
    · dsimp only
      rw [norm_eq_sqrt_real_inner, hf, ← norm_eq_sqrt_real_inner, hV.1 i]
    · dsimp only
      rw [hf]
      exact hV.2 hij
  have hframe_cat (x : CatSuspension) :
      Orthonormal ℝ ![catVectorField x, catUnstableField x, catStableField x] :=
    orthonormal_catGlobalFrame x
  rcases hq : z.ofWithMetric with x | x
  · have hz : z = twoCatInl x := TauCeti.WithMetric.ofWithMetric_injective hq
    subst hz
    have hvec : ![twoCatField (twoCatInl x), twoCatUnstable (twoCatInl x),
        twoCatStable (twoCatInl x)] =
        fun i : Fin 3 ↦ mfderiv CatModel CatModel twoCatInl x
          (![catVectorField x, catUnstableField x, catStableField x] i) := by
      funext i; fin_cases i
      · exact twoCatLiftField_inl catVectorField catVectorField x
      · exact twoCatLiftField_inl catUnstableField catUnstableField x
      · exact twoCatLiftField_inl catStableField catStableField x
    rw [hvec]
    exact hcase (hframe_cat x) twoCatInl (inner_twoCatInl x)
  · have hz : z = twoCatInr x := TauCeti.WithMetric.ofWithMetric_injective hq
    subst hz
    have hvec : ![twoCatField (twoCatInr x), twoCatUnstable (twoCatInr x),
        twoCatStable (twoCatInr x)] =
        fun i : Fin 3 ↦ mfderiv CatModel CatModel twoCatInr x
          (![catVectorField x, catUnstableField x, catStableField x] i) := by
      funext i; fin_cases i
      · exact twoCatLiftField_inr catVectorField catVectorField x
      · exact twoCatLiftField_inr catUnstableField catUnstableField x
      · exact twoCatLiftField_inr catStableField catStableField x
    rw [hvec]
    exact hcase (hframe_cat x) twoCatInr (inner_twoCatInr x)

/-- Global linear independence of `(twoCatField z, twoCatUnstable z, twoCatStable z)` on `TwoCat`.
-/
theorem linearIndependent_twoCatFrame (z : TwoCat) :
    LinearIndependent ℝ (Fin.cons (twoCatField z)
      (fun i : Fin 2 ↦ ![twoCatUnstable, twoCatStable] i z)) := by
  have heq : (Fin.cons (twoCatField z) (fun i : Fin 2 ↦ ![twoCatUnstable, twoCatStable] i z)) =
      ![twoCatField z, twoCatUnstable z, twoCatStable z] := by
    funext i; fin_cases i <;> rfl
  rw [heq]
  exact (twoCat_orthonormal_frame z).linearIndependent

private lemma norm_sq_catFrame_comb (y : CatSuspension) (a x1 x2 : ℝ) :
    ‖a • catVectorField y + x1 • catUnstableField y + x2 • catStableField y‖ ^ 2 =
      a ^ 2 + x1 ^ 2 + x2 ^ 2 := by
  let e0 := catVectorField y
  let e1 := catUnstableField y
  let e2 := catStableField y
  have h00 : ⟪e0, e0⟫ = 1 := inner_catVectorField_self y
  have h11 : ⟪e1, e1⟫ = 1 := inner_catUnstableField_self y
  have h22 : ⟪e2, e2⟫ = 1 := inner_catStableField_self y
  have h01 : ⟪e0, e1⟫ = 0 := inner_catVectorField_catUnstableField y
  have h10 : ⟪e1, e0⟫ = 0 := inner_catUnstableField_catVectorField y
  have h02 : ⟪e0, e2⟫ = 0 := inner_catVectorField_catStableField y
  have h20 : ⟪e2, e0⟫ = 0 := inner_catStableField_catVectorField y
  have h12 : ⟪e1, e2⟫ = 0 := inner_catUnstableField_catStableField y
  have h21 : ⟪e2, e1⟫ = 0 := inner_catStableField_catUnstableField y
  rw [← real_inner_self_eq_norm_sq]
  change ⟪a • e0 + x1 • e1 + x2 • e2, a • e0 + x1 • e1 + x2 • e2⟫ = a ^ 2 + x1 ^ 2 + x2 ^ 2
  rw [inner_add_left, inner_add_left, inner_add_right, inner_add_right,
    inner_add_right, inner_add_right, inner_add_right, inner_add_right]
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    h00, h11, h22, h01, h10, h02, h20, h12, h21]
  ring

private lemma catTangent_eq_frame_sum_local (z : CatSuspension) (v : TangentSpace CatModel z) :
    v = inner ℝ (catVectorField z) v • catVectorField z +
      inner ℝ (catUnstableField z) v • catUnstableField z +
      inner ℝ (catStableField z) v • catStableField z := by
  let b : OrthonormalBasis (Fin 3) ℝ (TangentSpace CatModel z) :=
    OrthonormalBasis.mkOfOrthogonalEqBot (orthonormal_catGlobalFrame z) (by
      have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (TangentSpace CatModel z) := by
        rw [Fintype.card_fin, finrank_tangentSpace_catSuspension]
      rw [(orthonormal_catGlobalFrame z).linearIndependent.span_eq_top_of_card_eq_finrank hcard,
        Submodule.top_orthogonal_eq_bot])
  have hr := (b.sum_repr' v).symm
  rw [Fin.sum_univ_three] at hr
  have hb0 : b 0 = catVectorField z := by simp [b]
  have hb1 : b 1 = catUnstableField z := by simp [b]
  have hb2 : b 2 = catStableField z := by simp [b]
  rwa [hb0, hb1, hb2] at hr

private lemma catCLV_eq_smul_stable (z : CatSuspension) (v : TangentSpace CatModel z)
    (hv : IsCovariantLyapunovVector CatModel catVectorField z v (-catLyapunovExp)) :
    ∃ c : ℝ, v = c • catStableField z := by
  have hv_eq := catTangent_eq_frame_sum_local z v
  generalize ha_eq : inner ℝ (catVectorField z) v = a at hv_eq
  generalize hb_eq : inner ℝ (catUnstableField z) v = bcoef at hv_eq
  generalize hc_eq : inner ℝ (catStableField z) v = c at hv_eq
  have hab : a ^ 2 + bcoef ^ 2 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    let m := Real.sqrt (a ^ 2 + bcoef ^ 2)
    have hm_pos : 0 < m := Real.sqrt_pos.mpr hpos
    have hle_ev : ∀ᶠ s : ℝ in atTop,
        Real.log m / s ≤
          Real.log ‖mfderiv CatModel CatModel (TauCeti.flowOf catVectorField s) z v‖ / s := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      let y := TauCeti.flowOf catVectorField s z
      have hws : mfderiv CatModel CatModel (TauCeti.flowOf catVectorField s) z v =
          a • catVectorField y +
          (bcoef * Real.exp (catLyapunovExp * s)) • catUnstableField y +
          (c * Real.exp (-catLyapunovExp * s)) • catStableField y := by
        dsimp only [y]
        conv_lhs => rw [hv_eq]
        rw [map_add, map_add, map_smul, map_smul, map_smul,
          mfderiv_flowOf_catVectorField_self, mfderiv_flowOf_catVectorField_catUnstableField,
          mfderiv_flowOf_catVectorField_catStableField, smul_smul, smul_smul, mul_comm bcoef _,
          mul_comm c _]
      have hsq : ‖mfderiv CatModel CatModel (TauCeti.flowOf catVectorField s) z v‖ ^ 2 =
          a ^ 2 + (bcoef * Real.exp (catLyapunovExp * s)) ^ 2 +
            (c * Real.exp (-catLyapunovExp * s)) ^ 2 := by
        rw [hws]
        exact norm_sq_catFrame_comb y a _ _
      have hexp_ge : 1 ≤ Real.exp (catLyapunovExp * s) ^ 2 := by
        have h1 : 1 ≤ Real.exp (catLyapunovExp * s) :=
          Real.one_le_exp (mul_nonneg catLyapunovExp_pos.le hs.le)
        nlinarith
      have hmsq : m ^ 2 ≤
          ‖mfderiv CatModel CatModel (TauCeti.flowOf catVectorField s) z v‖ ^ 2 := by
        rw [Real.sq_sqrt hpos.le, hsq, mul_pow]
        have hbsq : bcoef ^ 2 ≤ bcoef ^ 2 * Real.exp (catLyapunovExp * s) ^ 2 :=
          le_mul_of_one_le_right (sq_nonneg bcoef) hexp_ge
        have hcsq : 0 ≤ (c * Real.exp (-catLyapunovExp * s)) ^ 2 := sq_nonneg _
        linarith
      have hm_le : m ≤ ‖mfderiv CatModel CatModel (TauCeti.flowOf catVectorField s) z v‖ := by
        have habs := sq_le_sq.mp hmsq
        rwa [abs_of_pos hm_pos, abs_of_nonneg (norm_nonneg _)] at habs
      exact div_le_div_of_nonneg_right (Real.log_le_log hm_pos hm_le) hs.le
    have hlim0 : Tendsto (fun s : ℝ ↦ Real.log m / s) atTop (𝓝 0) :=
      squeeze_zero_norm (fun s ↦ by rw [Real.norm_eq_abs, abs_div])
        ((tendsto_const_nhds (x := |Real.log m|)).div_atTop tendsto_abs_atTop_atTop)
    have hge := le_of_tendsto_of_tendsto hlim0 hv.tendsto_atTop hle_ev
    exact absurd (hge.trans_lt (neg_lt_zero.mpr catLyapunovExp_pos)) (lt_irrefl 0)
  have ha0 : a = 0 := sq_eq_zero_iff.mp
    (le_antisymm (le_trans (le_add_of_nonneg_right (sq_nonneg bcoef)) hab) (sq_nonneg a))
  have hb0 : bcoef = 0 := sq_eq_zero_iff.mp
    (le_antisymm (le_trans (le_add_of_nonneg_left (sq_nonneg a)) hab) (sq_nonneg bcoef))
  exact ⟨c, by rw [hv_eq, ha0, hb0, zero_smul, zero_smul, zero_add, zero_add]⟩

private lemma isCovariantLyapunovVector_catStableField (z : CatSuspension) :
    IsCovariantLyapunovVector CatModel catVectorField z (catStableField z) (-catLyapunovExp) := by
  have hne : catStableField z ≠ 0 := fun h0 ↦ by
    have hn := norm_catStableField z; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  have hnorm (s : ℝ) :
      ‖mfderiv CatModel CatModel (TauCeti.flowOf catVectorField s) z (catStableField z)‖ =
        Real.exp (-catLyapunovExp * s) := by
    rw [mfderiv_flowOf_catVectorField_catStableField, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, norm_catStableField, mul_one]
  refine isCovariantLyapunovVector_iff.mpr ⟨hne, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ ?_)
    dsimp only
    rw [hnorm s, Real.log_exp, mul_div_cancel_right₀ _ hs.ne']
  · refine tendsto_const_nhds.congr' ((eventually_lt_atBot (0 : ℝ)).mono fun s hs ↦ ?_)
    dsimp only
    rw [hnorm s, Real.log_exp, mul_div_cancel_right₀ _ hs.ne]

private lemma isCovariantLyapunovVector_twoCatInl_iff {x : CatSuspension}
    {v : TangentSpace CatModel x} {lam : ℝ} :
    IsCovariantLyapunovVector CatModel twoCatField (twoCatInl x)
        (mfderiv CatModel CatModel twoCatInl x v) lam ↔
      IsCovariantLyapunovVector CatModel catVectorField x v lam := by
  have hne_iff : mfderiv CatModel CatModel twoCatInl x v ≠ 0 ↔ v ≠ 0 := by
    rw [mfderiv_twoCatInl]; rfl
  have hnorm (t : ℝ) :
      ‖mfderiv CatModel CatModel (TauCeti.flowOf twoCatField t) (twoCatInl x)
          (mfderiv CatModel CatModel twoCatInl x v)‖ =
        ‖mfderiv CatModel CatModel (TauCeti.flowOf catVectorField t) x v‖ := by
    have hcomp_eq : TauCeti.flowOf twoCatField t ∘ twoCatInl =
        twoCatInl ∘ TauCeti.flowOf catVectorField t := funext fun y ↦ (twoCatInl_flowOf t y).symm
    have ht1 : MDifferentiableAt CatModel CatModel (TauCeti.flowOf twoCatField t) (twoCatInl x) :=
      mdifferentiable_flowOf (contMDiff_twoCatField.of_le (by simp))
        isCompleteVectorField_twoCatField t _
    have ht2 : MDifferentiableAt CatModel CatModel twoCatInl x :=
      (contMDiff_twoCatInl x).mdifferentiableAt (by simp)
    have hc1 : MDifferentiableAt CatModel CatModel twoCatInl (TauCeti.flowOf catVectorField t x) :=
      (contMDiff_twoCatInl _).mdifferentiableAt (by simp)
    have hc2 : MDifferentiableAt CatModel CatModel (TauCeti.flowOf catVectorField t) x :=
      mdifferentiable_flowOf (contMDiff_catVectorField.of_le (by simp))
        isCompleteVectorField_catVectorField t x
    have hchain : mfderiv CatModel CatModel (TauCeti.flowOf twoCatField t) (twoCatInl x)
          (mfderiv CatModel CatModel twoCatInl x v) =
        mfderiv CatModel CatModel twoCatInl (TauCeti.flowOf catVectorField t x)
          (mfderiv CatModel CatModel (TauCeti.flowOf catVectorField t) x v) := by
      rw [← mfderiv_comp_apply x ht1 ht2 v, hcomp_eq, mfderiv_comp_apply x hc1 hc2 v]
    have hnorm_eq :
        ‖mfderiv CatModel CatModel (TauCeti.flowOf twoCatField t) (twoCatInl x)
            (mfderiv CatModel CatModel twoCatInl x v)‖ =
          ‖mfderiv CatModel CatModel twoCatInl (TauCeti.flowOf catVectorField t x)
            (mfderiv CatModel CatModel (TauCeti.flowOf catVectorField t) x v)‖ := by
      revert hchain
      generalize hp : TauCeti.flowOf twoCatField t (twoCatInl x) = p
      rw [← twoCatInl_flowOf t x] at hp
      subst hp
      intro hc
      exact congrArg norm hc
    rw [hnorm_eq, norm_eq_sqrt_real_inner, inner_twoCatInl, ← norm_eq_sqrt_real_inner]
  simp_rw [isCovariantLyapunovVector_iff, hne_iff, hnorm]

private lemma isCovariantLyapunovVector_twoCatInr_iff {x : CatSuspension}
    {v : TangentSpace CatModel x} {lam : ℝ} :
    IsCovariantLyapunovVector CatModel twoCatField (twoCatInr x)
        (mfderiv CatModel CatModel twoCatInr x v) lam ↔
      IsCovariantLyapunovVector CatModel catVectorField x v lam := by
  have hne_iff : mfderiv CatModel CatModel twoCatInr x v ≠ 0 ↔ v ≠ 0 := by
    rw [mfderiv_twoCatInr]; rfl
  have hnorm (t : ℝ) :
      ‖mfderiv CatModel CatModel (TauCeti.flowOf twoCatField t) (twoCatInr x)
          (mfderiv CatModel CatModel twoCatInr x v)‖ =
        ‖mfderiv CatModel CatModel (TauCeti.flowOf catVectorField t) x v‖ := by
    have hcomp_eq : TauCeti.flowOf twoCatField t ∘ twoCatInr =
        twoCatInr ∘ TauCeti.flowOf catVectorField t := funext fun y ↦ (twoCatInr_flowOf t y).symm
    have ht1 : MDifferentiableAt CatModel CatModel (TauCeti.flowOf twoCatField t) (twoCatInr x) :=
      mdifferentiable_flowOf (contMDiff_twoCatField.of_le (by simp))
        isCompleteVectorField_twoCatField t _
    have ht2 : MDifferentiableAt CatModel CatModel twoCatInr x :=
      (contMDiff_twoCatInr x).mdifferentiableAt (by simp)
    have hc1 : MDifferentiableAt CatModel CatModel twoCatInr (TauCeti.flowOf catVectorField t x) :=
      (contMDiff_twoCatInr _).mdifferentiableAt (by simp)
    have hc2 : MDifferentiableAt CatModel CatModel (TauCeti.flowOf catVectorField t) x :=
      mdifferentiable_flowOf (contMDiff_catVectorField.of_le (by simp))
        isCompleteVectorField_catVectorField t x
    have hchain : mfderiv CatModel CatModel (TauCeti.flowOf twoCatField t) (twoCatInr x)
          (mfderiv CatModel CatModel twoCatInr x v) =
        mfderiv CatModel CatModel twoCatInr (TauCeti.flowOf catVectorField t x)
          (mfderiv CatModel CatModel (TauCeti.flowOf catVectorField t) x v) := by
      rw [← mfderiv_comp_apply x ht1 ht2 v, hcomp_eq, mfderiv_comp_apply x hc1 hc2 v]
    have hnorm_eq :
        ‖mfderiv CatModel CatModel (TauCeti.flowOf twoCatField t) (twoCatInr x)
            (mfderiv CatModel CatModel twoCatInr x v)‖ =
          ‖mfderiv CatModel CatModel twoCatInr (TauCeti.flowOf catVectorField t x)
            (mfderiv CatModel CatModel (TauCeti.flowOf catVectorField t) x v)‖ := by
      revert hchain
      generalize hp : TauCeti.flowOf twoCatField t (twoCatInr x) = p
      rw [← twoCatInr_flowOf t x] at hp
      subst hp
      intro hc
      exact congrArg norm hc
    rw [hnorm_eq, norm_eq_sqrt_real_inner, inner_twoCatInr, ← norm_eq_sqrt_real_inner]
  simp_rw [isCovariantLyapunovVector_iff, hne_iff, hnorm]

/-- `twoCatField` is a covariant Lyapunov field on `TwoCat` with exponent `0`. -/
theorem isCovariantLyapunovField_twoCatField_zero :
    IsCovariantLyapunovField CatModel twoCatField univ twoCatField 0 := by
  have hnorm (z : TwoCat) : ‖twoCatField z‖ = 1 :=
    (twoCat_orthonormal_frame z).1 0
  have hne (z : TwoCat) : twoCatField z ≠ 0 := fun h0 ↦ by
    have hn := hnorm z; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  refine isCovariantLyapunovField_iff.mpr
    ⟨isFlowInvariant_univ _, contMDiff_twoCatField.continuous.continuousOn, fun z _ ↦ ?_,
      fun z _ ↦ ?_⟩
  · rw [show (fun t : ℝ ↦ ‖twoCatField (TauCeti.flowOf twoCatField t z)‖) = fun _ ↦ (1 : ℝ) from
      funext fun t ↦ hnorm _]
    exact contDiff_const
  · refine isCovariantLyapunovVector_iff.mpr ⟨hne z, ?_, ?_⟩
    · refine tendsto_const_nhds.congr (fun t ↦ ?_)
      rw [TauCeti.mfderiv_flowOf_apply_self (contMDiff_twoCatField.of_le (by simp))
        (isCompleteVectorField_twoCatField.mem_flowDomain t z), hnorm, Real.log_one, zero_div]
    · refine tendsto_const_nhds.congr (fun t ↦ ?_)
      rw [TauCeti.mfderiv_flowOf_apply_self (contMDiff_twoCatField.of_le (by simp))
        (isCompleteVectorField_twoCatField.mem_flowDomain t z), hnorm, Real.log_one, zero_div]

/-- `twoCatUnstable` is a smooth covariant Lyapunov field on `TwoCat` with exponent
`catLyapunovExp`. -/
theorem isCovariantLyapunovField_twoCatUnstable :
    IsCovariantLyapunovField CatModel twoCatField univ twoCatUnstable catLyapunovExp := by
  have hnorm (z : TwoCat) : ‖twoCatUnstable z‖ = 1 := (twoCat_orthonormal_frame z).1 1
  refine isCovariantLyapunovField_iff.mpr
    ⟨isFlowInvariant_univ _, contMDiff_twoCatUnstable.continuous.continuousOn, fun z _ ↦ ?_,
      fun z _ ↦ ?_⟩
  · rw [show (fun t : ℝ ↦ ‖twoCatUnstable (TauCeti.flowOf twoCatField t z)‖) =
      fun _ ↦ (1 : ℝ) from funext fun t ↦ hnorm _]
    exact contDiff_const
  · rcases hq : z.ofWithMetric with x | x
    · have hz : z = twoCatInl x := TauCeti.WithMetric.ofWithMetric_injective hq
      subst hz
      rw [twoCatUnstable, twoCatLiftField_inl, isCovariantLyapunovVector_twoCatInl_iff]
      exact isCovariantLyapunovVector_catUnstableField x
    · have hz : z = twoCatInr x := TauCeti.WithMetric.ofWithMetric_injective hq
      subst hz
      rw [twoCatUnstable, twoCatLiftField_inr, isCovariantLyapunovVector_twoCatInr_iff]
      exact isCovariantLyapunovVector_catUnstableField x

/-- `twoCatStable` is a smooth covariant Lyapunov field on `TwoCat` with exponent
`-catLyapunovExp`. -/
theorem isCovariantLyapunovField_twoCatStable :
    IsCovariantLyapunovField CatModel twoCatField univ twoCatStable (-catLyapunovExp) := by
  have hnorm (z : TwoCat) : ‖twoCatStable z‖ = 1 := (twoCat_orthonormal_frame z).1 2
  refine isCovariantLyapunovField_iff.mpr
    ⟨isFlowInvariant_univ _, contMDiff_twoCatStable.continuous.continuousOn, fun z _ ↦ ?_,
      fun z _ ↦ ?_⟩
  · rw [show (fun t : ℝ ↦ ‖twoCatStable (TauCeti.flowOf twoCatField t z)‖) =
      fun _ ↦ (1 : ℝ) from funext fun t ↦ hnorm _]
    exact contDiff_const
  · rcases hq : z.ofWithMetric with x | x
    · have hz : z = twoCatInl x := TauCeti.WithMetric.ofWithMetric_injective hq
      subst hz
      rw [twoCatStable, twoCatLiftField_inl, isCovariantLyapunovVector_twoCatInl_iff]
      exact isCovariantLyapunovVector_catStableField x
    · have hz : z = twoCatInr x := TauCeti.WithMetric.ofWithMetric_injective hq
      subst hz
      rw [twoCatStable, twoCatLiftField_inr, isCovariantLyapunovVector_twoCatInr_iff]
      exact isCovariantLyapunovVector_catStableField x

/-- `catLyapunovExp` is a nondegenerate Lyapunov exponent of `twoCatField` on `TwoCat`. -/
theorem isNondegenerateLyapunovExponentOn_twoCat_unstable :
    IsNondegenerateLyapunovExponentOn CatModel twoCatField univ catLyapunovExp := by
  refine isNondegenerateLyapunovExponentOn_iff.mpr
    ⟨fun z _ ↦ ⟨twoCatUnstable z,
      isCovariantLyapunovField_twoCatUnstable.isCovariantLyapunovVector (mem_univ z)⟩,
      fun z _ u w hu hw ↦ ?_⟩
  rcases hq : z.ofWithMetric with x | x
  · have hz : z = twoCatInl x := TauCeti.WithMetric.ofWithMetric_injective hq
    subst hz
    let u₀ : TangentSpace CatModel x := (mfderiv CatModel CatModel twoCatInl x) u
    let w₀ : TangentSpace CatModel x := (mfderiv CatModel CatModel twoCatInl x) w
    have hu' : mfderiv CatModel CatModel twoCatInl x u₀ = u := by
      dsimp [u₀]; rw [mfderiv_twoCatInl]; rfl
    have hw' : mfderiv CatModel CatModel twoCatInl x w₀ = w := by
      dsimp [w₀]; rw [mfderiv_twoCatInl]; rfl
    rw [← hu', isCovariantLyapunovVector_twoCatInl_iff] at hu
    rw [← hw', isCovariantLyapunovVector_twoCatInl_iff] at hw
    obtain ⟨c, hc⟩ := (isNondegenerateLyapunovExponentOn_iff.mp
      isNondegenerateLyapunovExponentOn_catVectorField_univ).2 x (mem_univ _) u₀ w₀ hu hw
    exact ⟨c, by rw [← hw', ← hu', hc, map_smul]⟩
  · have hz : z = twoCatInr x := TauCeti.WithMetric.ofWithMetric_injective hq
    subst hz
    let u₀ : TangentSpace CatModel x := (mfderiv CatModel CatModel twoCatInr x) u
    let w₀ : TangentSpace CatModel x := (mfderiv CatModel CatModel twoCatInr x) w
    have hu' : mfderiv CatModel CatModel twoCatInr x u₀ = u := by
      dsimp [u₀]; rw [mfderiv_twoCatInr]; rfl
    have hw' : mfderiv CatModel CatModel twoCatInr x w₀ = w := by
      dsimp [w₀]; rw [mfderiv_twoCatInr]; rfl
    rw [← hu', isCovariantLyapunovVector_twoCatInr_iff] at hu
    rw [← hw', isCovariantLyapunovVector_twoCatInr_iff] at hw
    obtain ⟨c, hc⟩ := (isNondegenerateLyapunovExponentOn_iff.mp
      isNondegenerateLyapunovExponentOn_catVectorField_univ).2 x (mem_univ _) u₀ w₀ hu hw
    exact ⟨c, by rw [← hw', ← hu', hc, map_smul]⟩

/-- `-catLyapunovExp` is a nondegenerate Lyapunov exponent of `twoCatField` on `TwoCat`. -/
theorem isNondegenerateLyapunovExponentOn_twoCat_stable :
    IsNondegenerateLyapunovExponentOn CatModel twoCatField univ (-catLyapunovExp) := by
  refine isNondegenerateLyapunovExponentOn_iff.mpr
    ⟨fun z _ ↦ ⟨twoCatStable z,
      isCovariantLyapunovField_twoCatStable.isCovariantLyapunovVector (mem_univ z)⟩,
      fun z _ u w hu hw ↦ ?_⟩
  rcases hq : z.ofWithMetric with x | x
  · have hz : z = twoCatInl x := TauCeti.WithMetric.ofWithMetric_injective hq
    subst hz
    let u₀ : TangentSpace CatModel x := (mfderiv CatModel CatModel twoCatInl x) u
    let w₀ : TangentSpace CatModel x := (mfderiv CatModel CatModel twoCatInl x) w
    have hu' : mfderiv CatModel CatModel twoCatInl x u₀ = u := by
      dsimp [u₀]; rw [mfderiv_twoCatInl]; rfl
    have hw' : mfderiv CatModel CatModel twoCatInl x w₀ = w := by
      dsimp [w₀]; rw [mfderiv_twoCatInl]; rfl
    rw [← hu', isCovariantLyapunovVector_twoCatInl_iff] at hu
    rw [← hw', isCovariantLyapunovVector_twoCatInl_iff] at hw
    obtain ⟨c₁, hc₁⟩ := catCLV_eq_smul_stable x u₀ hu
    obtain ⟨c₂, hc₂⟩ := catCLV_eq_smul_stable x w₀ hw
    have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ hu.ne_zero (by rw [hc₁, h0, zero_smul])
    refine ⟨c₂ * c₁⁻¹, ?_⟩
    rw [← hw', ← hu', hc₁, hc₂, map_smul, map_smul, smul_smul, mul_assoc,
      inv_mul_cancel₀ hc₁_ne, mul_one]
  · have hz : z = twoCatInr x := TauCeti.WithMetric.ofWithMetric_injective hq
    subst hz
    let u₀ : TangentSpace CatModel x := (mfderiv CatModel CatModel twoCatInr x) u
    let w₀ : TangentSpace CatModel x := (mfderiv CatModel CatModel twoCatInr x) w
    have hu' : mfderiv CatModel CatModel twoCatInr x u₀ = u := by
      dsimp [u₀]; rw [mfderiv_twoCatInr]; rfl
    have hw' : mfderiv CatModel CatModel twoCatInr x w₀ = w := by
      dsimp [w₀]; rw [mfderiv_twoCatInr]; rfl
    rw [← hu', isCovariantLyapunovVector_twoCatInr_iff] at hu
    rw [← hw', isCovariantLyapunovVector_twoCatInr_iff] at hw
    obtain ⟨c₁, hc₁⟩ := catCLV_eq_smul_stable x u₀ hu
    obtain ⟨c₂, hc₂⟩ := catCLV_eq_smul_stable x w₀ hw
    have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ hu.ne_zero (by rw [hc₁, h0, zero_smul])
    refine ⟨c₂ * c₁⁻¹, ?_⟩
    rw [← hw', ← hu', hc₁, hc₂, map_smul, map_smul, smul_smul, mul_assoc,
      inv_mul_cancel₀ hc₁_ne, mul_one]

private lemma isContMDiffDistribution_twoCatSplit :
    TauCeti.IsContMDiffDistribution CatModel ∞ 2
      (fun z : TwoCat ↦ Submodule.span ℝ (range ![twoCatField z, twoCatSplitSecond z])) := by
  refine TauCeti.IsDistributionFrameOn.isContMDiffDistribution
    (X := ![twoCatField, twoCatSplitSecond]) ⟨fun i ↦ ?_, fun {z} _ ↦ ?_, fun {z} _ ↦ ?_⟩
  · fin_cases i
    · exact contMDiff_twoCatField.contMDiffOn
    · exact contMDiff_twoCatSplitSecond.contMDiffOn
  · rcases hq : z.ofWithMetric with x | x
    · have hz : z = twoCatInl x := TauCeti.WithMetric.ofWithMetric_injective hq
      subst hz
      let idx : Fin 2 → Fin 3 := ![0, 1]
      have hvec : (fun i : Fin 2 ↦ ![twoCatField, twoCatSplitSecond] i (twoCatInl x)) =
          (fun i : Fin 2 ↦ ![twoCatField (twoCatInl x), twoCatUnstable (twoCatInl x),
            twoCatStable (twoCatInl x)] (idx i)) := by
        funext i
        fin_cases i
        · rfl
        · exact twoCatLiftField_inl catUnstableField catStableField x |>.trans
            (twoCatLiftField_inl catUnstableField catUnstableField x).symm
      rw [hvec]
      have hinj : Injective idx := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [idx]
      exact ((twoCat_orthonormal_frame (twoCatInl x)).comp idx hinj).linearIndependent
    · have hz : z = twoCatInr x := TauCeti.WithMetric.ofWithMetric_injective hq
      subst hz
      let idx : Fin 2 → Fin 3 := ![0, 2]
      have hvec : (fun i : Fin 2 ↦ ![twoCatField, twoCatSplitSecond] i (twoCatInr x)) =
          (fun i : Fin 2 ↦ ![twoCatField (twoCatInr x), twoCatUnstable (twoCatInr x),
            twoCatStable (twoCatInr x)] (idx i)) := by
        funext i
        fin_cases i
        · rfl
        · exact twoCatLiftField_inr catUnstableField catStableField x |>.trans
            (twoCatLiftField_inr catStableField catStableField x).symm
      rw [hvec]
      have hinj : Injective idx := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [idx]
      exact ((twoCat_orthonormal_frame (twoCatInr x)).comp idx hinj).linearIndependent
  · congr 1
    ext v
    simp only [mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, by fin_cases i <;> exact hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, by fin_cases i <;> exact hi⟩⟩

private lemma eq_inner_smul_of_mem_span_two_local {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {e₀ e₁ : V} (h0 : ⟪e₀, e₀⟫ = 1) (h1 : ⟪e₁, e₁⟫ = 1)
    (h01 : ⟪e₀, e₁⟫ = 0) {v : V} (hv : v ∈ Submodule.span ℝ (range ![e₀, e₁])) :
    v = ⟪v, e₀⟫ • e₀ + ⟪v, e₁⟫ • e₁ := by
  have hspan : range ![e₀, e₁] = {e₀, e₁} := by
    ext x
    refine ⟨by rintro ⟨i, rfl⟩; fin_cases i <;> simp, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  rw [hspan, Submodule.mem_span_pair] at hv
  obtain ⟨a, b, rfl⟩ := hv
  have ha : ⟪a • e₀ + b • e₁, e₀⟫ = a := by
    rw [inner_add_left, inner_smul_left, inner_smul_left, h0, real_inner_comm e₀ e₁, h01]
    simp
  have hb : ⟪a • e₀ + b • e₁, e₁⟫ = b := by
    rw [inner_add_left, inner_smul_left, inner_smul_left, h01, h1]
    simp
  rw [ha, hb]

private lemma isInvolutiveDistribution_twoCatSplit :
    TauCeti.IsInvolutiveDistribution CatModel
      (fun z : TwoCat ↦ Submodule.span ℝ (range ![twoCatField z, twoCatSplitSecond z])) := by
  have _ : IsManifold CatModel (minSmoothness ℝ 2) TwoCat := IsManifold.of_le (n := ∞) (by simp)
  let X : Fin 2 → (z : TwoCat) → TangentSpace CatModel z := fun i ↦ match i with
    | 0 => twoCatField
    | 1 => twoCatSplitSecond
  have hXi (i : Fin 2) : ContMDiff CatModel CatModel.tangent ∞ (T% (X i)) := by
    fin_cases i
    · exact contMDiff_twoCatField
    · exact contMDiff_twoCatSplitSecond
  have h00 (z : TwoCat) : inner ℝ (twoCatField z) (twoCatField z) = 1 := by
    rw [real_inner_self_eq_norm_sq, show ‖twoCatField z‖ = 1 from (twoCat_orthonormal_frame z).1 0,
      one_pow]
  have h11 (z : TwoCat) : inner ℝ (twoCatSplitSecond z) (twoCatSplitSecond z) = 1 := by
    rcases hq : z.ofWithMetric with x | x
    · have hz : z = twoCatInl x := TauCeti.WithMetric.ofWithMetric_injective hq
      subst hz
      rw [twoCatSplitSecond, twoCatLiftField_inl, inner_twoCatInl, inner_catUnstableField_self]
    · have hz : z = twoCatInr x := TauCeti.WithMetric.ofWithMetric_injective hq
      subst hz
      rw [twoCatSplitSecond, twoCatLiftField_inr, inner_twoCatInr, inner_catStableField_self]
  have h01 (z : TwoCat) : inner ℝ (twoCatField z) (twoCatSplitSecond z) = 0 := by
    rcases hq : z.ofWithMetric with x | x
    · have hz : z = twoCatInl x := TauCeti.WithMetric.ofWithMetric_injective hq
      subst hz
      rw [twoCatField, twoCatSplitSecond, twoCatLiftField_inl, twoCatLiftField_inl,
        inner_twoCatInl, inner_catVectorField_catUnstableField]
    · have hz : z = twoCatInr x := TauCeti.WithMetric.ofWithMetric_injective hq
      subst hz
      rw [twoCatField, twoCatSplitSecond, twoCatLiftField_inr, twoCatLiftField_inr,
        inner_twoCatInr, inner_catVectorField_catStableField]
  have hbr (z : TwoCat) :
      VectorField.mlieBracket CatModel twoCatField twoCatSplitSecond z ∈
        Submodule.span ℝ (range ![twoCatField z, twoCatSplitSecond z]) := by
    rcases hq : z.ofWithMetric with x | x
    · have hz : z = twoCatInl x := TauCeti.WithMetric.ofWithMetric_injective hq
      subst hz
      have hm := TauCeti.mfderiv_mlieBracket_of_eventually_related (n := ∞)
        (contMDiff_twoCatInl x) (by simp)
        ((contMDiff_catVectorField x).mdifferentiableAt (by simp))
        ((contMDiff_catUnstableField x).mdifferentiableAt (by simp))
        ((contMDiff_twoCatField (twoCatInl x)).mdifferentiableAt (by simp))
        ((contMDiff_twoCatSplitSecond (twoCatInl x)).mdifferentiableAt (by simp))
        (Eventually.of_forall fun y ↦ twoCatLiftField_inl catVectorField catVectorField y |>.symm)
        (Eventually.of_forall fun y ↦ twoCatLiftField_inl catUnstableField catStableField y |>.symm)
      rw [← hm, mlieBracket_catVectorField_catUnstableField, map_smul,
        ← twoCatLiftField_inl catUnstableField catStableField x]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
    · have hz : z = twoCatInr x := TauCeti.WithMetric.ofWithMetric_injective hq
      subst hz
      have hm := TauCeti.mfderiv_mlieBracket_of_eventually_related (n := ∞)
        (contMDiff_twoCatInr x) (by simp)
        ((contMDiff_catVectorField x).mdifferentiableAt (by simp))
        ((contMDiff_catStableField x).mdifferentiableAt (by simp))
        ((contMDiff_twoCatField (twoCatInr x)).mdifferentiableAt (by simp))
        ((contMDiff_twoCatSplitSecond (twoCatInr x)).mdifferentiableAt (by simp))
        (Eventually.of_forall fun y ↦ twoCatLiftField_inr catVectorField catVectorField y |>.symm)
        (Eventually.of_forall fun y ↦ twoCatLiftField_inr catUnstableField catStableField y |>.symm)
      rw [← hm, mlieBracket_catVectorField_catStableField, map_smul,
        ← twoCatLiftField_inr catUnstableField catStableField x]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  rw [TauCeti.isInvolutiveDistribution_iff]
  intro U hU V W hV hW hVD hWD z hz
  have hexp {G : (y : TwoCat) → TangentSpace CatModel y}
      (hGD : ∀ y ∈ U, G y ∈ Submodule.span ℝ (range ![twoCatField y, twoCatSplitSecond y])) :
      G =ᶠ[𝓝 z] ∑ i : Fin 2, (fun y ↦ inner ℝ (G y) (X i y)) • X i := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact (eq_inner_smul_of_mem_span_two_local (h00 y) (h11 y) (h01 y) (hGD y hy)).trans
      ((Fin.sum_univ_two fun i ↦ inner ℝ (G y) (X i y) • X i y).symm.trans
        (Finset.sum_apply y Finset.univ fun i ↦ (fun y ↦ inner ℝ (G y) (X i y)) • X i).symm)
  rw [(hexp hVD).mlieBracket_vectorField_eq (hexp hWD)]
  refine TauCeti.mlieBracket_sum_smul_mem (I := CatModel)
    (D := Submodule.span ℝ (range ![twoCatField z, twoCatSplitSecond z]))
    (fun i _ ↦ ((hXi i) z).mdifferentiableAt (by simp))
    (fun i _ ↦ Submodule.subset_span ⟨i, by fin_cases i <;> rfl⟩) (fun i _ j _ ↦ ?_)
    (fun i _ ↦ ((hV z hz).mdifferentiableAt (hU.mem_nhds hz)).inner_bundle
      (((hXi i) z).mdifferentiableAt (by simp)))
    (fun i _ ↦ ((hW z hz).mdifferentiableAt (hU.mem_nhds hz)).inner_bundle
      (((hXi i) z).mdifferentiableAt (by simp)))
  fin_cases i <;> fin_cases j
  · simp
  · exact hbr z
  · dsimp [X]; rw [VectorField.mlieBracket_swap_apply]
    exact Submodule.neg_mem _ (hbr z)
  · simp

/-- Smooth rank-two foliation on `TwoCat` equal to the weak-unstable foliation on the left copy
and the weak-stable foliation on the right copy. -/
def twoCatSplitFoliation : TauCeti.Foliation CatModel ∞ TwoCat 2 where
  one_le := by simp
  distribution z := Submodule.span ℝ (range ![twoCatField z, twoCatSplitSecond z])
  isContMDiffDistribution := isContMDiffDistribution_twoCatSplit
  isInvolutiveDistribution := isInvolutiveDistribution_twoCatSplit

@[simp]
private lemma twoCatSplitFoliation_distribution (z : TwoCat) :
    twoCatSplitFoliation.distribution z =
      Submodule.span ℝ (range ![twoCatField z, twoCatSplitSecond z]) := by rfl

/-- On the left component `twoCatInl`, `twoCatSplitFoliation` matches `catWeakUnstableFoliation`. -/
theorem twoCatSplitFoliation_distribution_inl (x : CatSuspension) :
    twoCatSplitFoliation.distribution (twoCatInl x) =
      Submodule.map (mfderiv CatModel CatModel twoCatInl x).toLinearMap
        (catWeakUnstableFoliation.distribution x) := by
  rw [twoCatSplitFoliation_distribution, catWeakUnstableFoliation_distribution,
    Submodule.map_span, ← Set.range_comp]
  congr 1
  ext v
  simp only [mem_range, Function.comp_apply]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    fin_cases i
    · exact (twoCatLiftField_inl catVectorField catVectorField x).symm
    · exact (twoCatLiftField_inl catUnstableField catStableField x).symm
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    fin_cases i
    · exact twoCatLiftField_inl catVectorField catVectorField x
    · exact twoCatLiftField_inl catUnstableField catStableField x

/-- On the right component `twoCatInr`, `twoCatSplitFoliation` matches `catWeakStableFoliation`. -/
theorem twoCatSplitFoliation_distribution_inr (x : CatSuspension) :
    twoCatSplitFoliation.distribution (twoCatInr x) =
      Submodule.map (mfderiv CatModel CatModel twoCatInr x).toLinearMap
        (catWeakStableFoliation.distribution x) := by
  rw [twoCatSplitFoliation_distribution, catWeakStableFoliation_distribution,
    Submodule.map_span, ← Set.range_comp]
  congr 1
  ext v
  simp only [mem_range, Function.comp_apply]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    fin_cases i
    · exact (twoCatLiftField_inr catVectorField catVectorField x).symm
    · exact (twoCatLiftField_inr catUnstableField catStableField x).symm
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    fin_cases i
    · exact twoCatLiftField_inr catVectorField catVectorField x
    · exact twoCatLiftField_inr catUnstableField catStableField x

/-- `twoCatField` is everywhere tangent to `twoCatSplitFoliation`. -/
theorem twoCatField_mem_twoCatSplitFoliation (z : TwoCat) :
    twoCatField z ∈ twoCatSplitFoliation.distribution z := by
  rw [twoCatSplitFoliation_distribution]
  exact Submodule.subset_span ⟨0, rfl⟩

/-- Every leaf of `twoCatSplitFoliation` contains whole trajectories of `twoCatField`. -/
theorem flowOf_twoCatField_mem_leaf (z : TwoCat) (t : ℝ) :
    TauCeti.flowOf twoCatField t z ∈ twoCatSplitFoliation.leaf z :=
  mem_leaf_flowOf_of_mem_distribution contMDiff_twoCatField isCompleteVectorField_twoCatField
    twoCatSplitFoliation twoCatField_mem_twoCatSplitFoliation z t

/-- Compact disconnected counterexample: without open-set positivity (`μ.IsOpenPosMeasure`),
`twoCatSplitFoliation` contains whole orbits of `twoCatField` while differing globally from
`span (F, v_i)` for every `i : Fin 2`. -/
theorem twoCatSplitFoliation_ne_span :
    ∀ i : Fin 2, ∃ z : TwoCat, twoCatSplitFoliation.distribution z ≠
      Submodule.span ℝ (range ![twoCatField z, ![twoCatUnstable, twoCatStable] i z]) := by
  intro i
  fin_cases i
  · refine ⟨twoCatInr (catMk 0 (0, 0)), fun heq ↦ ?_⟩
    let z := twoCatInr (catMk 0 (0, 0))
    change twoCatSplitFoliation.distribution z =
      Submodule.span ℝ (range ![twoCatField z, twoCatUnstable z]) at heq
    have hmem : twoCatStable z ∈
        Submodule.span ℝ (range ![twoCatField z, twoCatUnstable z]) := by
      rw [← heq, twoCatSplitFoliation_distribution]
      rw [show twoCatStable z = twoCatSplitSecond z from by
        dsimp [z, twoCatStable, twoCatSplitSecond]
        rw [twoCatLiftField_inr, twoCatLiftField_inr]]
      exact Submodule.subset_span ⟨1, rfl⟩
    have hspan : range ![twoCatField z, twoCatUnstable z] =
        {twoCatField z, twoCatUnstable z} := by
      ext v; refine ⟨by rintro ⟨j, rfl⟩; fin_cases j <;> simp, ?_⟩
      rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
    rw [hspan, Submodule.mem_span_pair] at hmem
    obtain ⟨a, b, hab⟩ := hmem
    have hin := congrArg (fun v ↦ inner ℝ v (twoCatStable z)) hab
    have hor := twoCat_orthonormal_frame z
    have h02 : inner ℝ (twoCatField z) (twoCatStable z) = 0 := by
      simpa using hor.2 (by decide : (0 : Fin 3) ≠ 2)
    have h12 : inner ℝ (twoCatUnstable z) (twoCatStable z) = 0 := by
      simpa using hor.2 (by decide : (1 : Fin 3) ≠ 2)
    have h22 : inner ℝ (twoCatStable z) (twoCatStable z) = 1 := by
      rw [real_inner_self_eq_norm_sq, show ‖twoCatStable z‖ = 1 from hor.1 2, one_pow]
    rw [inner_add_left, inner_smul_left, inner_smul_left, h02, h12, h22] at hin
    norm_num at hin
  · refine ⟨twoCatInl (catMk 0 (0, 0)), fun heq ↦ ?_⟩
    let z := twoCatInl (catMk 0 (0, 0))
    change twoCatSplitFoliation.distribution z =
      Submodule.span ℝ (range ![twoCatField z, twoCatStable z]) at heq
    have hmem : twoCatUnstable z ∈
        Submodule.span ℝ (range ![twoCatField z, twoCatStable z]) := by
      rw [← heq, twoCatSplitFoliation_distribution]
      rw [show twoCatUnstable z = twoCatSplitSecond z from by
        dsimp [z, twoCatUnstable, twoCatSplitSecond]
        rw [twoCatLiftField_inl, twoCatLiftField_inl]]
      exact Submodule.subset_span ⟨1, rfl⟩
    have hspan : range ![twoCatField z, twoCatStable z] = {twoCatField z, twoCatStable z} := by
      ext v; refine ⟨by rintro ⟨j, rfl⟩; fin_cases j <;> simp, ?_⟩
      rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
    rw [hspan, Submodule.mem_span_pair] at hmem
    obtain ⟨a, b, hab⟩ := hmem
    have hin := congrArg (fun v ↦ inner ℝ v (twoCatUnstable z)) hab
    have hor := twoCat_orthonormal_frame z
    have h01 : inner ℝ (twoCatField z) (twoCatUnstable z) = 0 := by
      simpa using hor.2 (by decide : (0 : Fin 3) ≠ 1)
    have h21 : inner ℝ (twoCatStable z) (twoCatUnstable z) = 0 := by
      simpa using hor.2 (by decide : (2 : Fin 3) ≠ 1)
    have h11 : inner ℝ (twoCatUnstable z) (twoCatUnstable z) = 1 := by
      rw [real_inner_self_eq_norm_sq, show ‖twoCatUnstable z‖ = 1 from hor.1 1, one_pow]
    rw [inner_add_left, inner_smul_left, inner_smul_left, h01, h21, h11] at hin
    norm_num at hin

end CounterexampleC

/-! ### 2. Counterexample D — Props 7.2/7.3 missing linear independence -/

section CounterexampleD

/-- `catVectorField` is a covariant Lyapunov field on `CatSuspension` with exponent `0`. -/
theorem isCovariantLyapunovField_catVectorField_zero :
    IsCovariantLyapunovField CatModel catVectorField univ catVectorField 0 := by
  have _ : IsManifold CatModel (1 + 1) CatSuspension := IsManifold.of_le (n := ∞) (by simp)
  have hne (z : CatSuspension) : catVectorField z ≠ 0 := fun h0 ↦ by
    have hn := norm_catVectorField z; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  refine isCovariantLyapunovField_iff.mpr
    ⟨isFlowInvariant_univ _, contMDiff_catVectorField.continuous.continuousOn, fun z _ ↦ ?_,
      fun z _ ↦ ?_⟩
  · rw [show (fun t : ℝ ↦ ‖catVectorField (TauCeti.flowOf catVectorField t z)‖) =
      fun _ ↦ (1 : ℝ) from funext fun t ↦ norm_catVectorField _]
    exact contDiff_const
  · refine isCovariantLyapunovVector_iff.mpr ⟨hne z, ?_, ?_⟩
    · simp_rw [mfderiv_flowOf_catVectorField_self, norm_catVectorField, Real.log_one, zero_div]
      exact tendsto_const_nhds
    · simp_rw [mfderiv_flowOf_catVectorField_self, norm_catVectorField, Real.log_one, zero_div]
      exact tendsto_const_nhds

/-- `catVectorField` is everywhere tangent to `catWeakStableFoliation`. -/
theorem catVectorField_mem_catWeakStableFoliation (z : CatSuspension) :
    catVectorField z ∈ catWeakStableFoliation.distribution z := by
  rw [catWeakStableFoliation_distribution]
  exact Submodule.subset_span ⟨0, rfl⟩

/-- Every leaf of `catWeakStableFoliation` contains whole trajectories of `catVectorField`. -/
theorem flowOf_catVectorField_mem_catWeakStableLeaf (z : CatSuspension) (t : ℝ) :
    TauCeti.flowOf catVectorField t z ∈ catWeakStableFoliation.leaf z :=
  mem_leaf_flowOf_of_mem_distribution contMDiff_catVectorField isCompleteVectorField_catVectorField
    catWeakStableFoliation catVectorField_mem_catWeakStableFoliation z t

/-- Duplicate CLFs `![catUnstableField, catUnstableField]` fail linear independence together with
`catVectorField`. -/
theorem not_linearIndependent_dupCLFs (z : CatSuspension) :
    ¬ LinearIndependent ℝ (Fin.cons (catVectorField z)
      (fun i : Fin 2 ↦ ![catUnstableField, catUnstableField] i z)) := by
  intro hlin
  rw [Fintype.linearIndependent_iff] at hlin
  have hc := hlin ![0, 1, -1] (by
    have hcons : Fin.cons (catVectorField z)
        (fun i : Fin 2 ↦ ![catUnstableField, catUnstableField] i z) =
        ![catVectorField z, catUnstableField z, catUnstableField z] := by
      funext i; fin_cases i <;> rfl
    rw [hcons, Fin.sum_univ_three]
    simp) 1
  norm_num at hc

/-- Compact connected counterexample: on `CatSuspension` with `catMeasure.IsOpenPosMeasure`,
replacing linear independence of `(F, v₀, v₁)` by the duplicate nondegenerate covariant Lyapunov
fields `![catUnstableField, catUnstableField]` leaves `catWeakStableFoliation` incompatible with
every `span (catVectorField, dupV i)`. -/
theorem catWeakStableFoliation_ne_span_dupCLFs :
    ∀ i : Fin 2, ∃ z : CatSuspension, catWeakStableFoliation.distribution z ≠
      Submodule.span ℝ (range ![catVectorField z, ![catUnstableField, catUnstableField] i z]) := by
  intro i
  refine ⟨catMk 0 (0, 0), fun heq ↦ ?_⟩
  let z := catMk 0 (0, 0)
  have hmem : catStableField z ∈
      Submodule.span ℝ (range ![catVectorField z, catUnstableField z]) := by
    have hhi : ![catUnstableField, catUnstableField] i z = catUnstableField z := by
      fin_cases i <;> rfl
    rw [hhi] at heq
    rw [← heq, catWeakStableFoliation_distribution]
    exact Submodule.subset_span ⟨1, rfl⟩
  have hspan : range ![catVectorField z, catUnstableField z] =
      {catVectorField z, catUnstableField z} := by
    ext v; refine ⟨by rintro ⟨j, rfl⟩; fin_cases j <;> simp, ?_⟩
    rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
  rw [hspan, Submodule.mem_span_pair] at hmem
  obtain ⟨a, b, hab⟩ := hmem
  have hin := congrArg (fun v ↦ inner ℝ v (catStableField z)) hab
  rw [inner_add_left, inner_smul_left, inner_smul_left, inner_catVectorField_catStableField,
    inner_catUnstableField_catStableField, inner_catStableField_self] at hin
  norm_num at hin

end CounterexampleD

end Papers.arxiv_2301_12543
