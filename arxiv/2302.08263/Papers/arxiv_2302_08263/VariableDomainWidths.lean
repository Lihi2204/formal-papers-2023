module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhanhong Ye, Xiang Huang, Hongsheng Liu,
   Bin Dong, "Meta-Auto-Decoder: A Meta-Learning Based Reduced Order Model for Solving
   Parametric Partial Differential Equations", arXiv:2302.08263,
   https://arxiv.org/abs/2302.08263v2, DOI: https://doi.org/10.1007/s42967-023-00293-7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.NonlinearWidth
public import PaperLib.Analysis.Calculus.GlobalInverse.Basic
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Parametric Solution Sets and Variable-Domain Approximation Widths

This module formalizes the parametric PDE solution-operator framework, fixed-domain linear and
nonlinear approximation widths, the decoder-versus-stable-manifold width theorem, and both the
reference-domain and master-domain variable-domain width formulations from Sections 1 and 2 of
Zhanhong Ye, Xiang Huang, Hongsheng Liu, and Bin Dong, *Meta-Auto-Decoder: A Meta-Learning Based
Reduced Order Model for Solving Parametric Partial Differential Equations* (`arXiv:2302.08263v2`).

## Main declarations

* `Papers.arxiv_2302_08263.solutionSet`, `Papers.arxiv_2302_08263.solutionRadius`,
  `Papers.arxiv_2302_08263.worstApproxError_solutionSet`,
  `Papers.arxiv_2302_08263.worstReconError_solutionSet`,
  `Papers.arxiv_2302_08263.worstDecoderError_solutionSet`: parametric solution set
  $\mathcal{K} = G(\mathcal{A})$, norm radius $R = \sup_{u \in \mathcal{K}} \|u\|_{\mathcal{U}}$,
  and parameter-supremum formulas for subspace, encoder–decoder, and unit-ball decoder errors.
* `Papers.arxiv_2302_08263.decoderWidth_le_stableManifoldWidth_solutionRadius`,
  `Papers.arxiv_2302_08263.decoderWidth_solutionSet_le_stableManifoldWidth_solutionSet`,
  `Papers.arxiv_2302_08263.decoderWidth_le_kolmogorovWidth_of_innerProductSpace`: comparison
  $d_{n, l^2 R}^{\mathrm{Deco}}(\mathcal{K}) \le d_{n, l}^{\mathrm{SMani}}(\mathcal{K})$ and its
  inner-product comparison against `Metric.kolmogorovWidth`.
* `Papers.arxiv_2302_08263.domainHomeomorphOfContDiffDiffeomorph`,
  `Papers.arxiv_2302_08263.refPullback`,
  `Papers.arxiv_2302_08263.refPullbackLinearIsometryEquiv`,
  `Papers.arxiv_2302_08263.refSolutionSet`,
  `Papers.arxiv_2302_08263.decoderWidth_refSolutionSet_le_stableManifoldWidth`: reference-domain
  pullback $\bar u^\eta(\tilde x) = u^\eta(T_\Omega(\tilde x))$, induced linear isometry
  $C(\Omega, F) \simeq_{\mathrm{li}} C(\Omega^{\mathrm{ref}}, F)$, and reference-domain width bound.
* `Papers.arxiv_2302_08263.kolmogorovWidth_image_linearIsometryEquiv`,
  `Papers.arxiv_2302_08263.manifoldWidth_image_linearIsometryEquiv`,
  `Papers.arxiv_2302_08263.stableManifoldWidth_image_linearIsometryEquiv`,
  `Papers.arxiv_2302_08263.decoderWidth_image_linearIsometryEquiv`: isometric invariance of all
  four widths.
* `Papers.arxiv_2302_08263.connectedSpace_iff_of_domainHomeomorph`,
  `Papers.arxiv_2302_08263.isEmpty_homeomorph_unitInterval_twoIntervals`: topological invariance
  of reference-domain parametrizations and concrete Euclidean disconnection obstruction on
  $[0, 1]$ versus $[0, 1] \cup [2, 3]$.
* `Papers.arxiv_2302_08263.restrictSubdomainCLM`,
  `Papers.arxiv_2302_08263.masterPointDist`,
  `Papers.arxiv_2302_08263.masterDecoderError`,
  `Papers.arxiv_2302_08263.masterDecoderWidth`,
  `Papers.arxiv_2302_08263.masterDecoderWidth_const_eq_decoderWidth`,
  `Papers.arxiv_2302_08263.masterDecoderWidth_le_decoderWidth_of_restrict`,
  `Papers.arxiv_2302_08263.masterDecoderWidth_le_stableManifoldWidth_of_restrict`,
  `Papers.arxiv_2302_08263.masterDecoderWidth_variableInterval_one_one`: master-domain restriction
  $D(z)|_\Omega$, variable-domain decoder width, exact reduction to `Metric.decoderWidth` on a
  constant domain, master-extension comparison bounds, and a concrete variable-interval witness on
  $[0, \eta] \subseteq [0, 1]$.

## Source correspondence

* `sn-article.tex`:
  - `\label{sec:intro}` (`lines 188–208`): parametric solution operator
    $G : \mathcal{A} \to \mathcal{U}$ and `Papers.arxiv_2302_08263.solutionSet`.
  - `\label{sec:widths}`, Subsection 2.1 (`lines 344–388`, Eqs. (2)–(6)):
    `Papers.arxiv_2302_08263.worstApproxError_solutionSet`,
    `Papers.arxiv_2302_08263.worstReconError_solutionSet`, built over `Metric.kolmogorovWidth`,
    `Metric.manifoldWidth`, and `Metric.stableManifoldWidth`.
  - `\label{sec:widths}`, Subsection 2.2 (`lines 389–437`, Theorem 1):
    `Papers.arxiv_2302_08263.solutionRadius`,
    `Papers.arxiv_2302_08263.worstDecoderError_solutionSet`,
    `Papers.arxiv_2302_08263.decoderWidth_le_stableManifoldWidth_solutionRadius`,
    `Papers.arxiv_2302_08263.decoderWidth_solutionSet_le_stableManifoldWidth_solutionSet`,
    `Papers.arxiv_2302_08263.decoderWidth_le_kolmogorovWidth_of_innerProductSpace`.
  - `\label{sec:widthsVarDom}`, Subsection 2.3 (`lines 441–455`, Eqs. (9)–(10)):
    `Papers.arxiv_2302_08263.domainHomeomorphOfContDiffDiffeomorph`,
    `Papers.arxiv_2302_08263.refPullback`,
    `Papers.arxiv_2302_08263.refPullbackLinearIsometryEquiv`,
    `Papers.arxiv_2302_08263.refSolutionSet`,
    `Papers.arxiv_2302_08263.decoderWidth_refSolutionSet_le_stableManifoldWidth`,
    `Papers.arxiv_2302_08263.kolmogorovWidth_image_linearIsometryEquiv`,
    `Papers.arxiv_2302_08263.manifoldWidth_image_linearIsometryEquiv`,
    `Papers.arxiv_2302_08263.stableManifoldWidth_image_linearIsometryEquiv`,
    `Papers.arxiv_2302_08263.decoderWidth_image_linearIsometryEquiv`,
    `Papers.arxiv_2302_08263.connectedSpace_iff_of_domainHomeomorph`,
    `Papers.arxiv_2302_08263.isEmpty_homeomorph_unitInterval_twoIntervals`.
  - `\label{sec:widthsVarDom}`, Subsection 2.3 (`lines 457–468`, Eq. (11)):
    `Papers.arxiv_2302_08263.restrictSubdomainCLM`,
    `Papers.arxiv_2302_08263.masterPointDist`,
    `Papers.arxiv_2302_08263.masterDecoderError`,
    `Papers.arxiv_2302_08263.masterDecoderWidth`,
    `Papers.arxiv_2302_08263.masterDecoderWidth_const_eq_decoderWidth`,
    `Papers.arxiv_2302_08263.masterDecoderWidth_le_decoderWidth_of_restrict`,
    `Papers.arxiv_2302_08263.masterDecoderWidth_le_stableManifoldWidth_of_restrict`,
    `Papers.arxiv_2302_08263.masterDecoderWidth_variableInterval_one_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_08263

open Set
open scoped ContDiff NNReal

/-! ### 1. Parametric Solution Sets, Solution Radius, and Fixed-Domain Widths -/

section SolutionSet

/-- Parametric solution set `{G η | η ∈ A}` associated with a solution mapping `G : A → U`. -/
def solutionSet {A U : Type*} (G : A → U) : Set U :=
  Set.range G

/-- Definitional formula for `solutionSet`. -/
theorem solutionSet_def {A U : Type*} (G : A → U) :
    solutionSet G = Set.range G := by
  rfl

/-- Membership characterization for `solutionSet`. -/
@[simp, grind =]
theorem mem_solutionSet_iff {A U : Type*} {G : A → U} {u : U} :
    u ∈ solutionSet G ↔ ∃ η : A, G η = u :=
  Iff.rfl

end SolutionSet

section SolutionRadius

variable {U : Type*} [SeminormedAddCommGroup U]

/-- Nonnegative norm radius `Real.toNNReal (sSup (norm '' K))` of a subset `K : Set U`. -/
noncomputable def solutionRadius (K : Set U) : ℝ≥0 :=
  Real.toNNReal (sSup (norm '' K))

/-- Definitional formula for `solutionRadius`. -/
theorem solutionRadius_def (K : Set U) :
    solutionRadius K = Real.toNNReal (sSup (norm '' K)) := by
  rfl

/-- Coercing `solutionRadius K` to `ℝ` recovers `sSup (norm '' K)`. -/
@[simp, grind =]
theorem coe_solutionRadius (K : Set U) :
    (solutionRadius K : ℝ) = sSup (norm '' K) :=
  Real.coe_toNNReal _ <| Real.sSup_nonneg (by rintro _ ⟨u, -, rfl⟩; exact norm_nonneg u)

/-- Empty-set vanishing of `solutionRadius`. -/
@[simp, grind =]
theorem solutionRadius_empty :
    solutionRadius (∅ : Set U) = 0 := by
  apply NNReal.eq
  simp

/-- Singleton evaluation of `solutionRadius`. -/
@[simp, grind =]
theorem solutionRadius_singleton (u : U) :
    solutionRadius ({u} : Set U) = ‖u‖₊ := by
  apply NNReal.eq
  simp

/-- Every element of a bounded set `K` has norm bounded above by `solutionRadius K`. -/
theorem norm_le_solutionRadius {K : Set U} (hK : Bornology.IsBounded K) {u : U} (hu : u ∈ K) :
    ‖u‖ ≤ solutionRadius K := by
  obtain ⟨C, hC⟩ := hK.subset_closedBall (0 : U)
  have hbdd : BddAbove (norm '' K) :=
    ⟨C, by rintro _ ⟨v, hv, rfl⟩; simpa [Metric.mem_closedBall, dist_zero_right] using hC hv⟩
  rw [coe_solutionRadius]
  exact le_csSup hbdd ⟨u, hu, rfl⟩

/-- Any uniform nonnegative upper bound `R : ℝ≥0` on norms over `K` bounds `solutionRadius K`. -/
theorem solutionRadius_le {K : Set U} {R : ℝ≥0} (hR : ∀ u ∈ K, ‖u‖ ≤ R) :
    solutionRadius K ≤ R := by
  rw [← NNReal.coe_le_coe, coe_solutionRadius]
  exact Real.sSup_le (by rintro _ ⟨u, hu, rfl⟩; exact hR u hu) R.coe_nonneg

end SolutionRadius

section ParametricWorstErrors

/-- Parameter-supremum formula for the worst-case subspace approximation error on
`solutionSet G`. -/
theorem worstApproxError_solutionSet {𝕜 A U : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup U] [Module 𝕜 U] (G : A → U) (V : Submodule 𝕜 U) :
    Metric.worstApproxError (solutionSet G) V =
      sSup (Set.range fun η ↦ Metric.infDist (G η) (V : Set U)) := by
  rw [Metric.worstApproxError_def, solutionSet_def, ← Set.range_comp]
  rfl

/-- Parameter-supremum formula for the worst-case encoder–decoder reconstruction error on
`solutionSet G`. -/
theorem worstReconError_solutionSet {A U Z : Type*} [PseudoMetricSpace U]
    (G : A → U) (enc : U → Z) (dec : Z → U) :
    Metric.worstReconError (solutionSet G) enc dec =
      sSup (Set.range fun η ↦ dist (G η) (dec (enc (G η)))) := by
  rw [Metric.worstReconError_def, solutionSet_def, ← Set.range_comp]
  rfl

/-- Parameter-supremum formula for the worst-case unit-ball decoder error on `solutionSet G`
in a seminormed space. -/
theorem worstDecoderError_solutionSet {A U : Type*} [SeminormedAddCommGroup U] {n : ℕ}
    (G : A → U) (dec : EuclideanSpace ℝ (Fin n) → U) :
    Metric.worstDecoderError (solutionSet G) dec =
      sSup (Set.range fun η ↦ sInf ((fun z ↦ ‖G η - dec z‖) '' Metric.closedBall 0 1)) := by
  rw [Metric.worstDecoderError_eq_sSup_sInf_norm_sub, solutionSet_def, ← Set.range_comp]
  rfl

end ParametricWorstErrors

section DecoderVsStableManifold

/-- On any bounded subset `K` of a seminormed additive commutative group, the
`(n, l ^ 2 * solutionRadius K)`-decoder width is at most the `(n, l)`-stable manifold width. -/
theorem decoderWidth_le_stableManifoldWidth_solutionRadius {U : Type*}
    [SeminormedAddCommGroup U] {K : Set U} (hK : Bornology.IsBounded K) (n : ℕ) (l : ℝ≥0) :
    Metric.decoderWidth K n (l ^ 2 * solutionRadius K) ≤
      Metric.stableManifoldWidth K n l := by
  rw [solutionRadius_def]
  exact Metric.decoderWidth_le_stableManifoldWidth hK n l

/-- Parametric solution-set form of the decoder-versus-stable-manifold width bound for any
bounded solution mapping `G : A → U`. -/
theorem decoderWidth_solutionSet_le_stableManifoldWidth_solutionSet {A U : Type*}
    [SeminormedAddCommGroup U] {G : A → U} (hG : Bornology.IsBounded (solutionSet G))
    (n : ℕ) (l : ℝ≥0) :
    Metric.decoderWidth (solutionSet G) n (l ^ 2 * solutionRadius (solutionSet G)) ≤
      Metric.stableManifoldWidth (solutionSet G) n l :=
  decoderWidth_le_stableManifoldWidth_solutionRadius hG n l

/-- In a real inner product space, for any bounded subset `K` and Lipschitz constant `1 ≤ l`,
the `(n, l ^ 2 * solutionRadius K)`-decoder width is bounded above by the linear Kolmogorov
`n`-width `Metric.kolmogorovWidth ℝ K n`. -/
theorem decoderWidth_le_kolmogorovWidth_of_innerProductSpace {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
    (hK : Bornology.IsBounded K) (n : ℕ) {l : ℝ≥0} (hl : 1 ≤ l) :
    Metric.decoderWidth K n (l ^ 2 * solutionRadius K) ≤
      Metric.kolmogorovWidth ℝ K n :=
  (decoderWidth_le_stableManifoldWidth_solutionRadius hK n l).trans
    (Metric.stableManifoldWidth_le_kolmogorovWidth hK n hl)

end DecoderVsStableManifold

/-! ### 2. Reference-Domain Formulation and Width Invariance for Variable Domains -/

section DomainHomeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞ω}

/-- Domain homeomorphism `Ω_ref ≃ₜ Ω` induced by restricting an ambient global `C^k`
diffeomorphism `T : ContDiffDiffeomorph ℝ k E E` satisfying `T '' Ω_ref = Ω`. -/
def domainHomeomorphOfContDiffDiffeomorph (T : ContDiffDiffeomorph ℝ k E E)
    {Ω_ref Ω : Set E} (hT : T '' Ω_ref = Ω) : Ω_ref ≃ₜ Ω :=
  (T.toHomeomorph.image Ω_ref).trans (Homeomorph.setCongr hT)

/-- Definitional formula for `domainHomeomorphOfContDiffDiffeomorph`. -/
theorem domainHomeomorphOfContDiffDiffeomorph_def (T : ContDiffDiffeomorph ℝ k E E)
    {Ω_ref Ω : Set E} (hT : T '' Ω_ref = Ω) :
    domainHomeomorphOfContDiffDiffeomorph T hT =
      (T.toHomeomorph.image Ω_ref).trans (Homeomorph.setCongr hT) := by
  rfl

/-- Pointwise evaluation of `domainHomeomorphOfContDiffDiffeomorph`. -/
@[simp, grind =]
theorem domainHomeomorphOfContDiffDiffeomorph_apply (T : ContDiffDiffeomorph ℝ k E E)
    {Ω_ref Ω : Set E} (hT : T '' Ω_ref = Ω) (x : Ω_ref) :
    (domainHomeomorphOfContDiffDiffeomorph T hT x : E) = T x := by
  rfl

/-- Pointwise evaluation of `(domainHomeomorphOfContDiffDiffeomorph T hT).symm`. -/
@[simp, grind =]
theorem domainHomeomorphOfContDiffDiffeomorph_symm_apply (T : ContDiffDiffeomorph ℝ k E E)
    {Ω_ref Ω : Set E} (hT : T '' Ω_ref = Ω) (y : Ω) :
    ((domainHomeomorphOfContDiffDiffeomorph T hT).symm y : E) = T.symm y := by
  rfl

end DomainHomeomorph

section RefPullbackTopological

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

/-- Pullback `u ∘ T : C(Ω_ref, F)` of a continuous function `u : C(Ω, F)` along a domain
homeomorphism `T : Ω_ref ≃ₜ Ω`. -/
def refPullback {Ω_ref Ω : Set E} (T : Ω_ref ≃ₜ Ω) (u : C(Ω, F)) : C(Ω_ref, F) :=
  u.comp ⟨T, T.continuous⟩

/-- Definitional formula for `refPullback`. -/
theorem refPullback_def {Ω_ref Ω : Set E} (T : Ω_ref ≃ₜ Ω) (u : C(Ω, F)) :
    refPullback T u = u.comp ⟨T, T.continuous⟩ := by
  rfl

/-- Pointwise evaluation of `refPullback T u`. -/
@[simp, grind =]
theorem refPullback_apply {Ω_ref Ω : Set E} (T : Ω_ref ≃ₜ Ω) (u : C(Ω, F)) (x : Ω_ref) :
    refPullback T u x = u (T x) := by
  rfl

end RefPullbackTopological

section RefSolutionSetTopological

/-- Reference-domain solution set `{refPullback (T η) (u η) | η ∈ A} ⊆ C(Ω_ref, F)` obtained by
pulling a family of variable-domain solutions `u η : C(Ω η, F)` back to `Ω_ref`. -/
def refSolutionSet {A E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {Ω_ref : Set E} {Ω : A → Set E}
    (T : ∀ η, Ω_ref ≃ₜ Ω η) (u : ∀ η, C(Ω η, F)) : Set C(Ω_ref, F) :=
  Set.range fun η ↦ refPullback (T η) (u η)

/-- Definitional formula for `refSolutionSet`. -/
theorem refSolutionSet_def {A E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {Ω_ref : Set E} {Ω : A → Set E}
    (T : ∀ η, Ω_ref ≃ₜ Ω η) (u : ∀ η, C(Ω η, F)) :
    refSolutionSet T u = Set.range fun η ↦ refPullback (T η) (u η) := by
  rfl

/-- Membership characterization for `refSolutionSet`. -/
@[simp, grind =]
theorem mem_refSolutionSet_iff {A E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {Ω_ref : Set E} {Ω : A → Set E}
    {T : ∀ η, Ω_ref ≃ₜ Ω η} {u : ∀ η, C(Ω η, F)} {v : C(Ω_ref, F)} :
    v ∈ refSolutionSet T u ↔ ∃ η : A, refPullback (T η) (u η) = v :=
  Iff.rfl

end RefSolutionSetTopological

section RefPullbackNormed

variable {E F : Type*} [TopologicalSpace E] [SeminormedAddCommGroup F]

/-- Precomposition with a domain homeomorphism preserves the supremum norm on compact domains. -/
@[simp, grind =]
theorem norm_refPullback {Ω_ref Ω : Set E} [CompactSpace Ω_ref] [CompactSpace Ω]
    (T : Ω_ref ≃ₜ Ω) (u : C(Ω, F)) :
    ‖refPullback T u‖ = ‖u‖ := by
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le _ (norm_nonneg u)).mpr fun x ↦ ?_
    rw [refPullback_apply]
    exact u.norm_coe_le_norm (T x)
  · refine (ContinuousMap.norm_le _ (norm_nonneg (refPullback T u))).mpr fun y ↦ ?_
    simpa [refPullback_apply, T.apply_symm_apply] using
      (refPullback T u).norm_coe_le_norm (T.symm y)

/-- Surjective real linear isometry `C(Ω, F) ≃ₗᵢ[ℝ] C(Ω_ref, F)` induced by precomposition with
a domain homeomorphism `T : Ω_ref ≃ₜ Ω` between compact domains. -/
def refPullbackLinearIsometryEquiv [NormedSpace ℝ F] {Ω_ref Ω : Set E}
    [CompactSpace Ω_ref] [CompactSpace Ω] (T : Ω_ref ≃ₜ Ω) :
    C(Ω, F) ≃ₗᵢ[ℝ] C(Ω_ref, F) where
  toFun := refPullback T
  invFun := refPullback T.symm
  left_inv u := by ext y; simp [refPullback_apply]
  right_inv v := by ext x; simp [refPullback_apply]
  map_add' u₁ u₂ := by ext x; simp [refPullback_apply]
  map_smul' c u := by ext x; simp [refPullback_apply]
  norm_map' u := norm_refPullback T u

/-- Applying `refPullbackLinearIsometryEquiv T` yields `refPullback T`. -/
@[simp, grind =]
theorem refPullbackLinearIsometryEquiv_apply [NormedSpace ℝ F] {Ω_ref Ω : Set E}
    [CompactSpace Ω_ref] [CompactSpace Ω] (T : Ω_ref ≃ₜ Ω) (u : C(Ω, F)) :
    refPullbackLinearIsometryEquiv T u = refPullback T u := by
  rfl

/-- Applying `(refPullbackLinearIsometryEquiv T).symm` yields `refPullback T.symm`. -/
@[simp, grind =]
theorem refPullbackLinearIsometryEquiv_symm_apply [NormedSpace ℝ F] {Ω_ref Ω : Set E}
    [CompactSpace Ω_ref] [CompactSpace Ω] (T : Ω_ref ≃ₜ Ω) (v : C(Ω_ref, F)) :
    (refPullbackLinearIsometryEquiv T).symm v = refPullback T.symm v := by
  rfl

end RefPullbackNormed

section RefSolutionSetNormed

/-- The norm radius of `refSolutionSet T u` equals the supremum of the variable-domain solution
norms `‖u η‖`. -/
theorem solutionRadius_refSolutionSet {A E F : Type*} [TopologicalSpace E]
    [SeminormedAddCommGroup F] {Ω_ref : Set E} [CompactSpace Ω_ref]
    {Ω : A → Set E} [∀ η, CompactSpace (Ω η)] (T : ∀ η, Ω_ref ≃ₜ Ω η) (u : ∀ η, C(Ω η, F)) :
    solutionRadius (refSolutionSet T u) = Real.toNNReal (sSup (Set.range fun η ↦ ‖u η‖)) := by
  rw [solutionRadius_def, refSolutionSet_def, ← Set.range_comp]
  simp only [Function.comp_def, norm_refPullback]

/-- Uniform boundedness of the variable-domain norms `‖u η‖` implies metric boundedness of the
pulled-back solution set `refSolutionSet T u` in `C(Ω_ref, F)`. -/
theorem isBounded_refSolutionSet_of_bddAbove_norm {A E F : Type*} [TopologicalSpace E]
    [SeminormedAddCommGroup F] {Ω_ref : Set E} [CompactSpace Ω_ref]
    {Ω : A → Set E} [∀ η, CompactSpace (Ω η)] (T : ∀ η, Ω_ref ≃ₜ Ω η) {u : ∀ η, C(Ω η, F)}
    (hu : BddAbove (Set.range fun η ↦ ‖u η‖)) :
    Bornology.IsBounded (refSolutionSet T u) := by
  obtain ⟨C, hC⟩ := hu
  refine (Metric.isBounded_closedBall (x := (0 : C(Ω_ref, F))) (r := C)).subset ?_
  rintro _ ⟨η, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_refPullback]
  exact hC ⟨η, rfl⟩

/-- Reference-domain specialization of the decoder-versus-stable-manifold width bound when the
variable-domain solution norms `‖u η‖` are bounded above. -/
theorem decoderWidth_refSolutionSet_le_stableManifoldWidth {A E F : Type*}
    [TopologicalSpace E] [SeminormedAddCommGroup F] {Ω_ref : Set E}
    [CompactSpace Ω_ref] {Ω : A → Set E} [∀ η, CompactSpace (Ω η)] (T : ∀ η, Ω_ref ≃ₜ Ω η)
    {u : ∀ η, C(Ω η, F)} (hu : BddAbove (Set.range fun η ↦ ‖u η‖)) (n : ℕ) (l : ℝ≥0) :
    Metric.decoderWidth (refSolutionSet T u) n (l ^ 2 * solutionRadius (refSolutionSet T u)) ≤
      Metric.stableManifoldWidth (refSolutionSet T u) n l :=
  decoderWidth_le_stableManifoldWidth_solutionRadius
    (isBounded_refSolutionSet_of_bddAbove_norm T hu) n l

end RefSolutionSetNormed

section WidthInvariance

private lemma image_symm_image_linearIsometryEquiv {𝕜 U₁ U₂ : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup U₁] [SeminormedAddCommGroup U₂] [Module 𝕜 U₁] [Module 𝕜 U₂]
    (e : U₁ ≃ₗᵢ[𝕜] U₂) (S : Set U₁) :
    e.symm '' (e '' S) = S := by
  ext x
  simp

private lemma kolmogorovWidth_image_linearIsometryEquiv_le {𝕜 U₁ U₂ : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup U₁] [NormedSpace 𝕜 U₁]
    [SeminormedAddCommGroup U₂] [NormedSpace 𝕜 U₂] (e : U₁ ≃ₗᵢ[𝕜] U₂) {S : Set U₁}
    (hS : Bornology.IsBounded S) (n : ℕ) :
    Metric.kolmogorovWidth 𝕜 (e '' S) n ≤ Metric.kolmogorovWidth 𝕜 S n := by
  let T : U₁ →L[𝕜] U₂ := e.toLinearIsometry.toContinuousLinearMap
  have hT : ‖T‖ ≤ 1 := e.toLinearIsometry.norm_toContinuousLinearMap_le
  have himg : T '' S = e '' S := rfl
  calc
    Metric.kolmogorovWidth 𝕜 (e '' S) n
        = Metric.kolmogorovWidth 𝕜 (T '' S) n := by rw [himg]
    _ ≤ ‖T‖ * Metric.kolmogorovWidth 𝕜 S n := Metric.kolmogorovWidth_image_clm_le T hS n
    _ ≤ 1 * Metric.kolmogorovWidth 𝕜 S n :=
          mul_le_mul_of_nonneg_right hT (Metric.kolmogorovWidth_nonneg 𝕜 S n)
    _ = Metric.kolmogorovWidth 𝕜 S n := one_mul _

/-- Surjective linear isometries preserve the Kolmogorov `n`-width of bounded subsets. -/
theorem kolmogorovWidth_image_linearIsometryEquiv {𝕜 U₁ U₂ : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup U₁] [NormedSpace 𝕜 U₁]
    [SeminormedAddCommGroup U₂] [NormedSpace 𝕜 U₂] (e : U₁ ≃ₗᵢ[𝕜] U₂) {S : Set U₁}
    (hS : Bornology.IsBounded S) (n : ℕ) :
    Metric.kolmogorovWidth 𝕜 (e '' S) n = Metric.kolmogorovWidth 𝕜 S n := by
  refine le_antisymm (kolmogorovWidth_image_linearIsometryEquiv_le e hS n) ?_
  have hS' : Bornology.IsBounded (e '' S) := e.isometry.lipschitzWith.isBounded_image hS
  simpa [image_symm_image_linearIsometryEquiv] using
    kolmogorovWidth_image_linearIsometryEquiv_le e.symm hS' n

private lemma worstReconError_image_linearIsometryEquiv {𝕜 U₁ U₂ Z : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup U₁] [SeminormedAddCommGroup U₂] [Module 𝕜 U₁] [Module 𝕜 U₂]
    (e : U₁ ≃ₗᵢ[𝕜] U₂) (S : Set U₁) (enc : U₁ → Z) (dec : Z → U₁) :
    ((fun y ↦ dist y ((e ∘ dec) ((enc ∘ e.symm) y))) '' (e '' S)) =
      ((fun x ↦ dist x (dec (enc x))) '' S) := by
  rw [Set.image_image]
  refine Set.image_congr fun x _ ↦ ?_
  simp [Function.comp_apply, e.isometry.dist_eq]

private lemma manifoldWidth_image_linearIsometryEquiv_le {𝕜 U₁ U₂ : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup U₁] [SeminormedAddCommGroup U₂] [Module 𝕜 U₁] [Module 𝕜 U₂]
    (e : U₁ ≃ₗᵢ[𝕜] U₂) {S : Set U₁} (hS : Bornology.IsBounded S) (n : ℕ) :
    Metric.manifoldWidth (e '' S) n ≤ Metric.manifoldWidth S n := by
  refine (Metric.le_manifoldWidth_iff_of_isBounded hS).mpr fun enc dec henc hdec hbdd ↦ ?_
  have henc' : Continuous (enc ∘ e.symm) := henc.comp e.symm.continuous
  have hdec' : Continuous (e ∘ dec) := e.continuous.comp hdec
  have himg := worstReconError_image_linearIsometryEquiv e S enc dec
  have hbdd' : BddAbove ((fun y ↦ dist y ((e ∘ dec) ((enc ∘ e.symm) y))) '' (e '' S)) :=
    himg ▸ hbdd
  have herr : Metric.worstReconError (e '' S) (enc ∘ e.symm) (e ∘ dec) =
      Metric.worstReconError S enc dec := by
    rw [Metric.worstReconError_def, Metric.worstReconError_def, himg]
  exact (Metric.manifoldWidth_le_worstReconError henc' hdec' hbdd').trans_eq herr

/-- Surjective linear isometries preserve the continuous manifold `n`-width of bounded subsets. -/
theorem manifoldWidth_image_linearIsometryEquiv {𝕜 U₁ U₂ : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup U₁] [SeminormedAddCommGroup U₂] [Module 𝕜 U₁] [Module 𝕜 U₂]
    (e : U₁ ≃ₗᵢ[𝕜] U₂) {S : Set U₁} (hS : Bornology.IsBounded S) (n : ℕ) :
    Metric.manifoldWidth (e '' S) n = Metric.manifoldWidth S n := by
  refine le_antisymm (manifoldWidth_image_linearIsometryEquiv_le e hS n) ?_
  have hS' : Bornology.IsBounded (e '' S) := e.isometry.lipschitzWith.isBounded_image hS
  simpa [image_symm_image_linearIsometryEquiv] using
    manifoldWidth_image_linearIsometryEquiv_le e.symm hS' n

private lemma stableManifoldWidth_image_linearIsometryEquiv_le {𝕜 U₁ U₂ : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup U₁] [SeminormedAddCommGroup U₂] [Module 𝕜 U₁] [Module 𝕜 U₂]
    (e : U₁ ≃ₗᵢ[𝕜] U₂) {S : Set U₁} (hS : Bornology.IsBounded S) (n : ℕ) (l : ℝ≥0) :
    Metric.stableManifoldWidth (e '' S) n l ≤ Metric.stableManifoldWidth S n l := by
  refine (Metric.le_stableManifoldWidth_iff hS).mpr fun enc dec henc hdec ↦ ?_
  have henc' : LipschitzWith l (enc ∘ e.symm) := by
    simpa [mul_one] using henc.comp e.symm.isometry.lipschitzWith
  have hdec' : LipschitzWith l (e ∘ dec) := by
    simpa [one_mul] using e.isometry.lipschitzWith.comp hdec
  have himg := worstReconError_image_linearIsometryEquiv e S enc dec
  have hS' : Bornology.IsBounded (e '' S) := e.isometry.lipschitzWith.isBounded_image hS
  have herr : Metric.worstReconError (e '' S) (enc ∘ e.symm) (e ∘ dec) =
      Metric.worstReconError S enc dec := by
    rw [Metric.worstReconError_def, Metric.worstReconError_def, himg]
  exact (Metric.stableManifoldWidth_le_worstReconError henc' hdec'
      (Metric.bddAbove_image_dist_comp_of_lipschitz hS' henc' hdec')).trans_eq herr

/-- Surjective linear isometries preserve the `(n, l)`-stable manifold width of bounded subsets. -/
theorem stableManifoldWidth_image_linearIsometryEquiv {𝕜 U₁ U₂ : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup U₁] [SeminormedAddCommGroup U₂] [Module 𝕜 U₁] [Module 𝕜 U₂]
    (e : U₁ ≃ₗᵢ[𝕜] U₂) {S : Set U₁} (hS : Bornology.IsBounded S) (n : ℕ) (l : ℝ≥0) :
    Metric.stableManifoldWidth (e '' S) n l = Metric.stableManifoldWidth S n l := by
  refine le_antisymm (stableManifoldWidth_image_linearIsometryEquiv_le e hS n l) ?_
  have hS' : Bornology.IsBounded (e '' S) := e.isometry.lipschitzWith.isBounded_image hS
  simpa [image_symm_image_linearIsometryEquiv] using
    stableManifoldWidth_image_linearIsometryEquiv_le e.symm hS' n l

private lemma decoderWidth_image_linearIsometryEquiv_le {𝕜 U₁ U₂ : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup U₁] [SeminormedAddCommGroup U₂] [Module 𝕜 U₁] [Module 𝕜 U₂]
    (e : U₁ ≃ₗᵢ[𝕜] U₂) {S : Set U₁} (hS : Bornology.IsBounded S) (n : ℕ) (l : ℝ≥0) :
    Metric.decoderWidth (e '' S) n l ≤ Metric.decoderWidth S n l := by
  simpa using Metric.decoderWidth_image_lipschitz_le (l := l) e.isometry.lipschitzWith hS n

/-- Surjective linear isometries preserve the `(n, l)`-decoder width of bounded subsets. -/
theorem decoderWidth_image_linearIsometryEquiv {𝕜 U₁ U₂ : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup U₁] [SeminormedAddCommGroup U₂] [Module 𝕜 U₁] [Module 𝕜 U₂]
    (e : U₁ ≃ₗᵢ[𝕜] U₂) {S : Set U₁} (hS : Bornology.IsBounded S) (n : ℕ) (l : ℝ≥0) :
    Metric.decoderWidth (e '' S) n l = Metric.decoderWidth S n l := by
  refine le_antisymm (decoderWidth_image_linearIsometryEquiv_le e hS n l) ?_
  have hS' : Bornology.IsBounded (e '' S) := e.isometry.lipschitzWith.isBounded_image hS
  simpa [image_symm_image_linearIsometryEquiv] using
    decoderWidth_image_linearIsometryEquiv_le e.symm hS' n l

end WidthInvariance

section DomainTopologyObstruction

/-- Any homeomorphism `T : Ω_ref ≃ₜ Ω` between reference and computational domains preserves
connectedness (`ConnectedSpace Ω_ref ↔ ConnectedSpace Ω`). -/
theorem connectedSpace_iff_of_domainHomeomorph {X : Type*} [TopologicalSpace X]
    {Ω_ref Ω : Set X} (T : Ω_ref ≃ₜ Ω) :
    ConnectedSpace Ω_ref ↔ ConnectedSpace Ω :=
  T.connectedSpace_iff

/-- Concrete Euclidean topological obstruction to the reference-domain method: the connected unit
interval `[0, 1] ⊆ ℝ` admits no homeomorphism onto the disconnected two-component domain
`[0, 1] ∪ [2, 3] ⊆ ℝ`. -/
theorem isEmpty_homeomorph_unitInterval_twoIntervals :
    IsEmpty (↥(Set.Icc (0 : ℝ) 1) ≃ₜ ↥(Set.Icc (0 : ℝ) 1 ∪ Set.Icc 2 3)) := by
  refine ⟨fun T ↦ ?_⟩
  have hconn_ref : ConnectedSpace ↥(Set.Icc (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc zero_le_one)
  have hconn_two : ConnectedSpace ↥(Set.Icc (0 : ℝ) 1 ∪ Set.Icc 2 3) :=
    (connectedSpace_iff_of_domainHomeomorph T).mp hconn_ref
  have hpre : IsPreconnected (Set.Icc (0 : ℝ) 1 ∪ Set.Icc 2 3) :=
    (isConnected_iff_connectedSpace.mpr hconn_two).isPreconnected
  let U : Set ℝ := Set.Iio (3 / 2 : ℝ)
  let V : Set ℝ := Set.Ioi (3 / 2 : ℝ)
  have hcov : Set.Icc (0 : ℝ) 1 ∪ Set.Icc 2 3 ⊆ U ∪ V := by
    rintro x (hx | hx)
    · exact Or.inl (show x < 3 / 2 by linarith [hx.2])
    · exact Or.inr (show 3 / 2 < x by linarith [hx.1])
  have hU : ((Set.Icc (0 : ℝ) 1 ∪ Set.Icc 2 3) ∩ U).Nonempty :=
    ⟨0, Or.inl ⟨le_rfl, zero_le_one⟩, by norm_num [U]⟩
  have hV : ((Set.Icc (0 : ℝ) 1 ∪ Set.Icc 2 3) ∩ V).Nonempty :=
    ⟨2, Or.inr ⟨le_rfl, by norm_num⟩, by norm_num [V]⟩
  obtain ⟨x, -, hxU, hxV⟩ := hpre U V isOpen_Iio isOpen_Ioi hcov hU hV
  have hlt : x < 3 / 2 := hxU
  have hgt : 3 / 2 < x := hxV
  linarith

end DomainTopologyObstruction

/-! ### 3. Master-Domain Formulation for Variable Domains -/

section MasterRestriction

variable {X F : Type*} [TopologicalSpace X] [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Continuous linear restriction operator `C(Ω_mast, F) →L[ℝ] C(Ω, F)` restricting functions on a
master domain `Ω_mast` to a subdomain `Ω ⊆ Ω_mast`. -/
def restrictSubdomainCLM {Ω Ω_mast : Set X} (hΩ : Ω ⊆ Ω_mast) :
    C(Ω_mast, F) →L[ℝ] C(Ω, F) :=
  ContinuousMap.compCLM ℝ F ⟨Set.inclusion hΩ, continuous_inclusion hΩ⟩

/-- Definitional formula for `restrictSubdomainCLM`. -/
theorem restrictSubdomainCLM_def {Ω Ω_mast : Set X} (hΩ : Ω ⊆ Ω_mast) :
    restrictSubdomainCLM (F := F) hΩ =
      ContinuousMap.compCLM ℝ F ⟨Set.inclusion hΩ, continuous_inclusion hΩ⟩ := by
  rfl

/-- Pointwise evaluation of `restrictSubdomainCLM hΩ f`. -/
@[simp, grind =]
theorem restrictSubdomainCLM_apply {Ω Ω_mast : Set X} (hΩ : Ω ⊆ Ω_mast)
    (f : C(Ω_mast, F)) (x : Ω) :
    restrictSubdomainCLM hΩ f x = f ⟨x.1, hΩ x.2⟩ := by
  rfl

/-- Restricting a continuous function on a compact master domain `Ω_mast` to a compact subdomain
`Ω ⊆ Ω_mast` does not increase its supremum norm. -/
theorem norm_restrictSubdomainCLM_apply_le {Ω Ω_mast : Set X}
    [CompactSpace Ω] [CompactSpace Ω_mast] (hΩ : Ω ⊆ Ω_mast) (f : C(Ω_mast, F)) :
    ‖restrictSubdomainCLM hΩ f‖ ≤ ‖f‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦ ?_
  rw [restrictSubdomainCLM_apply]
  exact f.norm_coe_le_norm ⟨x.1, hΩ x.2⟩

/-- The restriction operator `restrictSubdomainCLM hΩ` between compact domains has operator norm
at most `1`. -/
theorem opNorm_restrictSubdomainCLM_le_one {Ω Ω_mast : Set X}
    [CompactSpace Ω] [CompactSpace Ω_mast] (hΩ : Ω ⊆ Ω_mast) :
    ‖restrictSubdomainCLM (F := F) hΩ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]
  exact norm_restrictSubdomainCLM_apply_le hΩ f

end MasterRestriction

section MasterPointDistAndError

variable {X F : Type*} [TopologicalSpace X] [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Distance `inf_{‖z‖ ≤ 1} ‖u - (dec z)|_Ω‖_{C(Ω, F)}` from a subdomain function `u : C(Ω, F)` to
the restricted unit-ball image of a master-domain decoder `dec : ℝ^n → C(Ω_mast, F)`. -/
noncomputable def masterPointDist {Ω Ω_mast : Set X} [CompactSpace Ω] (hΩ : Ω ⊆ Ω_mast)
    (u : C(Ω, F)) {n : ℕ} (dec : EuclideanSpace ℝ (Fin n) → C(Ω_mast, F)) : ℝ :=
  sInf ((fun z ↦ ‖u - restrictSubdomainCLM hΩ (dec z)‖) '' Metric.closedBall 0 1)

/-- Definitional formula for `masterPointDist`. -/
theorem masterPointDist_def {Ω Ω_mast : Set X} [CompactSpace Ω] (hΩ : Ω ⊆ Ω_mast)
    (u : C(Ω, F)) {n : ℕ} (dec : EuclideanSpace ℝ (Fin n) → C(Ω_mast, F)) :
    masterPointDist hΩ u dec =
      sInf ((fun z ↦ ‖u - restrictSubdomainCLM hΩ (dec z)‖) '' Metric.closedBall 0 1) := by
  rfl

/-- Characterization of `masterPointDist` as `Metric.infDist` in `C(Ω, F)` to the restricted
unit-ball decoder image. -/
theorem masterPointDist_eq_infDist {Ω Ω_mast : Set X} [CompactSpace Ω] (hΩ : Ω ⊆ Ω_mast)
    (u : C(Ω, F)) {n : ℕ} (dec : EuclideanSpace ℝ (Fin n) → C(Ω_mast, F)) :
    masterPointDist hΩ u dec =
      Metric.infDist u
        ((fun z ↦ restrictSubdomainCLM hΩ (dec z)) '' Metric.closedBall 0 1) := by
  rw [masterPointDist_def,
    Metric.infDist_image_closedBall_eq_sInf_norm_sub u
      (fun z ↦ restrictSubdomainCLM hΩ (dec z))]

/-- Pointwise master-domain decoder distance is always nonnegative. -/
theorem masterPointDist_nonneg {Ω Ω_mast : Set X} [CompactSpace Ω] (hΩ : Ω ⊆ Ω_mast)
    (u : C(Ω, F)) {n : ℕ} (dec : EuclideanSpace ℝ (Fin n) → C(Ω_mast, F)) :
    0 ≤ masterPointDist hΩ u dec := by
  rw [masterPointDist_eq_infDist]
  exact Metric.infDist_nonneg

/-- Evaluating at `z = 0` bounds `masterPointDist hΩ u dec` by `‖u‖ + ‖dec 0‖`. -/
theorem masterPointDist_le_norm_add_norm_zero {Ω Ω_mast : Set X}
    [CompactSpace Ω] [CompactSpace Ω_mast] (hΩ : Ω ⊆ Ω_mast) (u : C(Ω, F)) {n : ℕ}
    (dec : EuclideanSpace ℝ (Fin n) → C(Ω_mast, F)) :
    masterPointDist hΩ u dec ≤ ‖u‖ + ‖dec 0‖ := by
  rw [masterPointDist_eq_infDist]
  have hmem :
      restrictSubdomainCLM hΩ (dec 0) ∈
        (fun z ↦ restrictSubdomainCLM hΩ (dec z)) '' Metric.closedBall 0 1 :=
    ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  calc
    Metric.infDist u
        ((fun z ↦ restrictSubdomainCLM hΩ (dec z)) '' Metric.closedBall 0 1)
        ≤ dist u (restrictSubdomainCLM hΩ (dec 0)) := Metric.infDist_le_dist_of_mem hmem
    _ = ‖u - restrictSubdomainCLM hΩ (dec 0)‖ := dist_eq_norm _ _
    _ ≤ ‖u‖ + ‖restrictSubdomainCLM hΩ (dec 0)‖ := norm_sub_le _ _
    _ ≤ ‖u‖ + ‖dec 0‖ :=
          add_le_add_right (norm_restrictSubdomainCLM_apply_le hΩ (dec 0)) ‖u‖

/-- Worst-case master-domain decoder error across a variable-domain family `u : ∀ η, C(Ω η, F)`
with `Ω η ⊆ Ω_mast`. -/
noncomputable def masterDecoderError {A : Type*} {Ω_mast : Set X} {Ω : A → Set X}
    [∀ η, CompactSpace (Ω η)] (hΩ : ∀ η, Ω η ⊆ Ω_mast) (u : ∀ η, C(Ω η, F)) {n : ℕ}
    (dec : EuclideanSpace ℝ (Fin n) → C(Ω_mast, F)) : ℝ :=
  sSup (Set.range fun η ↦ masterPointDist (hΩ η) (u η) dec)

/-- Definitional formula for `masterDecoderError`. -/
theorem masterDecoderError_def {A : Type*} {Ω_mast : Set X} {Ω : A → Set X}
    [∀ η, CompactSpace (Ω η)] (hΩ : ∀ η, Ω η ⊆ Ω_mast) (u : ∀ η, C(Ω η, F)) {n : ℕ}
    (dec : EuclideanSpace ℝ (Fin n) → C(Ω_mast, F)) :
    masterDecoderError hΩ u dec =
      sSup (Set.range fun η ↦ masterPointDist (hΩ η) (u η) dec) := by
  rfl

/-- Worst-case master-domain decoder error is always nonnegative. -/
theorem masterDecoderError_nonneg {A : Type*} {Ω_mast : Set X} {Ω : A → Set X}
    [∀ η, CompactSpace (Ω η)] (hΩ : ∀ η, Ω η ⊆ Ω_mast) (u : ∀ η, C(Ω η, F)) {n : ℕ}
    (dec : EuclideanSpace ℝ (Fin n) → C(Ω_mast, F)) :
    0 ≤ masterDecoderError hΩ u dec :=
  Real.sSup_nonneg (by rintro _ ⟨η, rfl⟩; exact masterPointDist_nonneg (hΩ η) (u η) dec)

/-- If the variable-domain solution norms `‖u η‖` are bounded above, then the pointwise distances
`masterPointDist (hΩ η) (u η) dec` are bounded above for every master-domain decoder `dec`. -/
theorem bddAbove_masterPointDist_of_bddAbove_norm {A : Type*} {Ω_mast : Set X}
    [CompactSpace Ω_mast] {Ω : A → Set X} [∀ η, CompactSpace (Ω η)] (hΩ : ∀ η, Ω η ⊆ Ω_mast)
    {u : ∀ η, C(Ω η, F)} (hu : BddAbove (Set.range fun η ↦ ‖u η‖)) {n : ℕ}
    (dec : EuclideanSpace ℝ (Fin n) → C(Ω_mast, F)) :
    BddAbove (Set.range fun η ↦ masterPointDist (hΩ η) (u η) dec) := by
  obtain ⟨C, hC⟩ := hu
  refine ⟨C + ‖dec 0‖, ?_⟩
  rintro _ ⟨η, rfl⟩
  exact (masterPointDist_le_norm_add_norm_zero (hΩ η) (u η) dec).trans
    (add_le_add_left (hC ⟨η, rfl⟩) ‖dec 0‖)

end MasterPointDistAndError

section MasterLatentTruncation

private noncomputable def latentTruncate {m n : ℕ} (hmn : m ≤ n)
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m ↦ z (Fin.castLE hmn i))

private noncomputable def latentPad (n : ℕ) {m : ℕ}
    (w : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j : Fin n ↦ if hj : (j : ℕ) < m then w ⟨j, hj⟩ else 0)

private lemma norm_latentTruncate_le {m n : ℕ} (hmn : m ≤ n) (z : EuclideanSpace ℝ (Fin n)) :
    ‖latentTruncate hmn z‖ ≤ ‖z‖ := by
  have hsq : ‖latentTruncate hmn z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have hmap : (∑ i : Fin m, ‖(latentTruncate hmn z) i‖ ^ 2) =
        ∑ j ∈ Finset.univ.map (Fin.castLEEmb hmn), ‖z j‖ ^ 2 := by
      rw [Finset.sum_map]; rfl
    rw [hmap]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg z) (by simpa [sq] using hsq)

private lemma lipschitzWith_one_latentTruncate {m n : ℕ} (hmn : m ≤ n) :
    LipschitzWith 1 (latentTruncate hmn) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hsub : latentTruncate hmn x - latentTruncate hmn y = latentTruncate hmn (x - y) := by
    ext; rfl
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, hsub]
  exact norm_latentTruncate_le hmn _

private lemma norm_latentPad {m n : ℕ} (hmn : m ≤ n) (w : EuclideanSpace ℝ (Fin m)) :
    ‖latentPad n w‖ = ‖w‖ := by
  have hsq : ‖latentPad n w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have hsub : (∑ j : Fin n, ‖(latentPad n w) j‖ ^ 2) =
        ∑ j ∈ Finset.univ.map (Fin.castLEEmb hmn), ‖(latentPad n w) j‖ ^ 2 := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
      have hnot : ¬ (j : ℕ) < m := fun hlt ↦
        hj (Finset.mem_map.mpr ⟨⟨j, hlt⟩, Finset.mem_univ _, rfl⟩)
      simp [latentPad, hnot]
    rw [hsub, Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [latentPad, i.isLt]
  exact le_antisymm
    (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg w) (by simpa [sq] using hsq.le))
    (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq.ge))

private lemma image_latentTruncate_closedBall {m n : ℕ} (hmn : m ≤ n) :
    latentTruncate hmn '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 := by
  ext w
  simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right]
  refine ⟨fun ⟨z, hz, h⟩ ↦ h ▸ (norm_latentTruncate_le hmn z).trans hz, fun hw ↦ ?_⟩
  exact ⟨latentPad n w, (norm_latentPad hmn w).trans_le hw,
    by ext i; simp [latentTruncate, latentPad]⟩

end MasterLatentTruncation

section MasterDecoderWidth

variable {X F : Type*} [TopologicalSpace X] [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Master-domain `(n, l)`-decoder width of a variable-domain family `u : ∀ η, C(Ω η, F)` with
`Ω η ⊆ Ω_mast`, taking the infimum of `masterDecoderError hΩ u dec` over `l`-Lipschitz master
decoders `dec : ℝ^n → C(Ω_mast, F)`. -/
noncomputable def masterDecoderWidth {A : Type*} {Ω_mast : Set X} [CompactSpace Ω_mast]
    {Ω : A → Set X} [∀ η, CompactSpace (Ω η)] (hΩ : ∀ η, Ω η ⊆ Ω_mast)
    (u : ∀ η, C(Ω η, F)) (n : ℕ) (l : ℝ≥0) : ℝ :=
  sInf { r : ℝ | ∃ dec : EuclideanSpace ℝ (Fin n) → C(Ω_mast, F), LipschitzWith l dec ∧
    BddAbove (Set.range fun η ↦ masterPointDist (hΩ η) (u η) dec) ∧
      masterDecoderError hΩ u dec = r }

/-- Definitional formula for `masterDecoderWidth`. -/
theorem masterDecoderWidth_def {A : Type*} {Ω_mast : Set X} [CompactSpace Ω_mast]
    {Ω : A → Set X} [∀ η, CompactSpace (Ω η)] (hΩ : ∀ η, Ω η ⊆ Ω_mast)
    (u : ∀ η, C(Ω η, F)) (n : ℕ) (l : ℝ≥0) :
    masterDecoderWidth hΩ u n l =
      sInf { r : ℝ | ∃ dec : EuclideanSpace ℝ (Fin n) → C(Ω_mast, F), LipschitzWith l dec ∧
        BddAbove (Set.range fun η ↦ masterPointDist (hΩ η) (u η) dec) ∧
          masterDecoderError hΩ u dec = r } := by
  rfl

private lemma bddBelow_masterDecoderWidthSet {A : Type*} {Ω_mast : Set X} [CompactSpace Ω_mast]
    {Ω : A → Set X} [∀ η, CompactSpace (Ω η)] (hΩ : ∀ η, Ω η ⊆ Ω_mast)
    (u : ∀ η, C(Ω η, F)) (n : ℕ) (l : ℝ≥0) :
    BddBelow { r : ℝ | ∃ dec : EuclideanSpace ℝ (Fin n) → C(Ω_mast, F), LipschitzWith l dec ∧
      BddAbove (Set.range fun η ↦ masterPointDist (hΩ η) (u η) dec) ∧
        masterDecoderError hΩ u dec = r } :=
  ⟨0, by rintro _ ⟨dec, -, -, rfl⟩; exact masterDecoderError_nonneg hΩ u dec⟩

/-- Master-domain `(n, l)`-decoder width is always nonnegative. -/
theorem masterDecoderWidth_nonneg {A : Type*} {Ω_mast : Set X} [CompactSpace Ω_mast]
    {Ω : A → Set X} [∀ η, CompactSpace (Ω η)] (hΩ : ∀ η, Ω η ⊆ Ω_mast)
    (u : ∀ η, C(Ω η, F)) (n : ℕ) (l : ℝ≥0) :
    0 ≤ masterDecoderWidth hΩ u n l :=
  Real.sInf_nonneg (by rintro _ ⟨dec, -, -, rfl⟩; exact masterDecoderError_nonneg hΩ u dec)

/-- Every admissible `l`-Lipschitz master decoder with bounded error family bounds
`masterDecoderWidth hΩ u n l`. -/
theorem masterDecoderWidth_le_masterDecoderError {A : Type*} {Ω_mast : Set X}
    [CompactSpace Ω_mast] {Ω : A → Set X} [∀ η, CompactSpace (Ω η)] (hΩ : ∀ η, Ω η ⊆ Ω_mast)
    (u : ∀ η, C(Ω η, F)) {n : ℕ} {l : ℝ≥0} {dec : EuclideanSpace ℝ (Fin n) → C(Ω_mast, F)}
    (hdec : LipschitzWith l dec)
    (hbdd : BddAbove (Set.range fun η ↦ masterPointDist (hΩ η) (u η) dec)) :
    masterDecoderWidth hΩ u n l ≤ masterDecoderError hΩ u dec :=
  csInf_le (bddBelow_masterDecoderWidthSet hΩ u n l) ⟨dec, hdec, hbdd, rfl⟩

/-- Lower-bound characterization of `masterDecoderWidth` when the variable-domain solution norms
`‖u η‖` are bounded above. -/
theorem le_masterDecoderWidth_iff {A : Type*} {Ω_mast : Set X} [CompactSpace Ω_mast]
    {Ω : A → Set X} [∀ η, CompactSpace (Ω η)] (hΩ : ∀ η, Ω η ⊆ Ω_mast)
    {u : ∀ η, C(Ω η, F)} (hu : BddAbove (Set.range fun η ↦ ‖u η‖)) {n : ℕ} {l : ℝ≥0} {r : ℝ} :
    r ≤ masterDecoderWidth hΩ u n l ↔
      ∀ dec : EuclideanSpace ℝ (Fin n) → C(Ω_mast, F),
        LipschitzWith l dec → r ≤ masterDecoderError hΩ u dec := by
  have hdec0 : LipschitzWith l (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : C(Ω_mast, F))) :=
    (LipschitzWith.const 0).weaken (zero_le : 0 ≤ l)
  have hne : { s : ℝ | ∃ dec : EuclideanSpace ℝ (Fin n) → C(Ω_mast, F), LipschitzWith l dec ∧
      BddAbove (Set.range fun η ↦ masterPointDist (hΩ η) (u η) dec) ∧
        masterDecoderError hΩ u dec = s }.Nonempty :=
    ⟨_, _, hdec0, bddAbove_masterPointDist_of_bddAbove_norm hΩ hu _, rfl⟩
  rw [masterDecoderWidth_def, le_csInf_iff (bddBelow_masterDecoderWidthSet hΩ u n l) hne]
  exact ⟨fun h dec hdec ↦
      h _ ⟨dec, hdec, bddAbove_masterPointDist_of_bddAbove_norm hΩ hu dec, rfl⟩,
    by rintro h _ ⟨dec, hdec, -, rfl⟩; exact h dec hdec⟩

/-- Lipschitz-constant antitonicity of `masterDecoderWidth hΩ u n` when `‖u η‖` is bounded above. -/
theorem masterDecoderWidth_antitone_lip {A : Type*} {Ω_mast : Set X} [CompactSpace Ω_mast]
    {Ω : A → Set X} [∀ η, CompactSpace (Ω η)] (hΩ : ∀ η, Ω η ⊆ Ω_mast)
    {u : ∀ η, C(Ω η, F)} (hu : BddAbove (Set.range fun η ↦ ‖u η‖)) (n : ℕ) :
    Antitone (masterDecoderWidth hΩ u n) :=
  fun _ _ hl ↦ (le_masterDecoderWidth_iff hΩ hu).mpr fun dec hdec ↦
    masterDecoderWidth_le_masterDecoderError hΩ u (hdec.weaken hl)
      (bddAbove_masterPointDist_of_bddAbove_norm hΩ hu dec)

/-- Latent-dimension antitonicity of `masterDecoderWidth hΩ u · l` when `‖u η‖` is bounded above. -/
theorem masterDecoderWidth_antitone_nat {A : Type*} {Ω_mast : Set X} [CompactSpace Ω_mast]
    {Ω : A → Set X} [∀ η, CompactSpace (Ω η)] (hΩ : ∀ η, Ω η ⊆ Ω_mast)
    {u : ∀ η, C(Ω η, F)} (hu : BddAbove (Set.range fun η ↦ ‖u η‖)) (l : ℝ≥0) :
    Antitone (fun n ↦ masterDecoderWidth hΩ u n l) := by
  intro m n hmn
  refine (le_masterDecoderWidth_iff hΩ hu).mpr fun dec hdec ↦ ?_
  let dec' : EuclideanSpace ℝ (Fin n) → C(Ω_mast, F) := dec ∘ latentTruncate hmn
  have hdec' : LipschitzWith l dec' := by
    simpa [dec', mul_one] using hdec.comp (lipschitzWith_one_latentTruncate hmn)
  have hpt : ∀ η : A, masterPointDist (hΩ η) (u η) dec' = masterPointDist (hΩ η) (u η) dec := by
    intro η
    rw [masterPointDist_def, masterPointDist_def]
    congr 1
    have hcomp :
        (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖u η - restrictSubdomainCLM (hΩ η) (dec' z)‖) =
          (fun w : EuclideanSpace ℝ (Fin m) ↦ ‖u η - restrictSubdomainCLM (hΩ η) (dec w)‖) ∘
            latentTruncate hmn := rfl
    rw [hcomp, Set.image_comp, image_latentTruncate_closedBall hmn]
  have herr : masterDecoderError hΩ u dec' = masterDecoderError hΩ u dec := by
    simp only [masterDecoderError_def, hpt]
  exact (masterDecoderWidth_le_masterDecoderError hΩ u hdec'
      (bddAbove_masterPointDist_of_bddAbove_norm hΩ hu dec')).trans_eq herr

/-- If an `l`-Lipschitz master decoder `dec` exactly recovers every `u η` upon restriction to
`Ω η` at some unit-ball latent vector `z ∈ Metric.closedBall 0 1`, then
`masterDecoderWidth hΩ u n l = 0`. -/
theorem masterDecoderWidth_eq_zero_of_forall_exists_mem_closedBall {A : Type*} {Ω_mast : Set X}
    [CompactSpace Ω_mast] {Ω : A → Set X} [∀ η, CompactSpace (Ω η)] (hΩ : ∀ η, Ω η ⊆ Ω_mast)
    {u : ∀ η, C(Ω η, F)} {n : ℕ} {l : ℝ≥0} {dec : EuclideanSpace ℝ (Fin n) → C(Ω_mast, F)}
    (hdec : LipschitzWith l dec)
    (hcov : ∀ η : A, ∃ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      restrictSubdomainCLM (hΩ η) (dec z) = u η) :
    masterDecoderWidth hΩ u n l = 0 := by
  have hpt0 : ∀ η : A, masterPointDist (hΩ η) (u η) dec = 0 := fun η ↦ by
    obtain ⟨z, hz, hzeq⟩ := hcov η
    refine le_antisymm ?_ (masterPointDist_nonneg (hΩ η) (u η) dec)
    rw [masterPointDist_eq_infDist]
    have hmem :
        u η ∈ (fun w ↦ restrictSubdomainCLM (hΩ η) (dec w)) '' Metric.closedBall 0 1 :=
      ⟨z, hz, hzeq⟩
    exact (Metric.infDist_zero_of_mem hmem).le
  have hbdd : BddAbove (Set.range fun η ↦ masterPointDist (hΩ η) (u η) dec) :=
    ⟨0, by rintro _ ⟨η, rfl⟩; simp [hpt0 η]⟩
  have herr : masterDecoderError hΩ u dec ≤ 0 :=
    Real.sSup_le (by rintro _ ⟨η, rfl⟩; simp [hpt0 η]) le_rfl
  exact le_antisymm
    ((masterDecoderWidth_le_masterDecoderError hΩ u hdec hbdd).trans herr)
    (masterDecoderWidth_nonneg hΩ u n l)

/-! #### Fixed-Domain Reduction and Master-Extension Width Bounds -/

private lemma restrictSubdomainCLM_rfl_apply {Ω_mast : Set X} (f : C(Ω_mast, F)) :
    restrictSubdomainCLM (Subset.rfl : Ω_mast ⊆ Ω_mast) f = f := by
  ext x
  rfl

/-- When all computational domains equal `Ω_mast` (`hΩ = fun _ ↦ Subset.rfl`), the master-domain
decoder error coincides with `Metric.worstDecoderError (Set.range u) dec`. -/
theorem masterDecoderError_const_eq_worstDecoderError {A : Type*} {Ω_mast : Set X}
    [CompactSpace Ω_mast] (u : A → C(Ω_mast, F)) {n : ℕ}
    (dec : EuclideanSpace ℝ (Fin n) → C(Ω_mast, F)) :
    masterDecoderError (fun _ : A ↦ Subset.rfl) u dec =
      Metric.worstDecoderError (Set.range u) dec := by
  rw [masterDecoderError_def, Metric.worstDecoderError_def, ← Set.range_comp]
  congr 1
  ext r
  simp only [Set.mem_range, Function.comp_apply, masterPointDist_eq_infDist,
    restrictSubdomainCLM_rfl_apply]

/-- Exact fixed-domain reduction: when every parameter uses the fixed domain `Ω_mast`,
`masterDecoderWidth` equals `Metric.decoderWidth (Set.range u) n l`. -/
theorem masterDecoderWidth_const_eq_decoderWidth {A : Type*} {Ω_mast : Set X}
    [CompactSpace Ω_mast] (u : A → C(Ω_mast, F)) (n : ℕ) (l : ℝ≥0) :
    masterDecoderWidth (fun _ : A ↦ Subset.rfl) u n l =
      Metric.decoderWidth (Set.range u) n l := by
  rw [masterDecoderWidth_def, Metric.decoderWidth_def]
  congr 1
  ext r
  refine exists_congr fun dec ↦ and_congr_right fun _ ↦ ?_
  have himg :
      (Set.range fun η : A ↦ masterPointDist Subset.rfl (u η) dec) =
        ((fun x ↦ Metric.infDist x (dec '' Metric.closedBall 0 1)) '' Set.range u) := by
    rw [← Set.range_comp]
    ext s
    simp only [Set.mem_range, Function.comp_apply, masterPointDist_eq_infDist,
      restrictSubdomainCLM_rfl_apply]
  rw [himg, masterDecoderError_const_eq_worstDecoderError]

/-- Master-extension upper bound: if a variable-domain family `u` is the subdomain restriction of
a bounded master-domain family `U : A → C(Ω_mast, F)`, then `masterDecoderWidth hΩ u n l` is at
most `Metric.decoderWidth (Set.range U) n l`. -/
theorem masterDecoderWidth_le_decoderWidth_of_restrict {A : Type*} {Ω_mast : Set X}
    [CompactSpace Ω_mast] {Ω : A → Set X} [∀ η, CompactSpace (Ω η)] (hΩ : ∀ η, Ω η ⊆ Ω_mast)
    {u : ∀ η, C(Ω η, F)} {U : A → C(Ω_mast, F)} (hU : Bornology.IsBounded (Set.range U))
    (hu : ∀ η, u η = restrictSubdomainCLM (hΩ η) (U η)) (n : ℕ) (l : ℝ≥0) :
    masterDecoderWidth hΩ u n l ≤ Metric.decoderWidth (Set.range U) n l := by
  refine (Metric.le_decoderWidth_iff hU).mpr fun dec hdec ↦ ?_
  have hbddU := Metric.bddAbove_image_infDist_closedBall_of_isBounded hU dec
  have hpt : ∀ η : A, masterPointDist (hΩ η) (u η) dec ≤
      Metric.worstDecoderError (Set.range U) dec := fun η ↦ by
    have hle_inf :
        masterPointDist (hΩ η) (u η) dec ≤
          Metric.infDist (U η) (dec '' Metric.closedBall 0 1) := by
      rw [masterPointDist_def, Metric.infDist_image_closedBall_eq_sInf_norm_sub]
      have hne : ((fun z ↦ ‖U η - dec z‖) ''
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty :=
        ⟨‖U η - dec 0‖, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩
      have hbdd_low : BddBelow ((fun z ↦ ‖u η - restrictSubdomainCLM (hΩ η) (dec z)‖) ''
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
        ⟨0, by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg _⟩
      refine le_csInf hne ?_
      rintro _ ⟨z, hz, rfl⟩
      refine (csInf_le hbdd_low ⟨z, hz, rfl⟩).trans ?_
      dsimp only
      rw [hu η, ← map_sub]
      exact norm_restrictSubdomainCLM_apply_le (hΩ η) (U η - dec z)
    exact hle_inf.trans (Metric.infDist_le_worstDecoderError hbddU ⟨η, rfl⟩)
  have hbdd_mast : BddAbove (Set.range fun η ↦ masterPointDist (hΩ η) (u η) dec) :=
    ⟨Metric.worstDecoderError (Set.range U) dec, by rintro _ ⟨η, rfl⟩; exact hpt η⟩
  have herr : masterDecoderError hΩ u dec ≤ Metric.worstDecoderError (Set.range U) dec :=
    Real.sSup_le (by rintro _ ⟨η, rfl⟩; exact hpt η)
      (Metric.worstDecoderError_nonneg (Set.range U) dec)
  exact (masterDecoderWidth_le_masterDecoderError hΩ u hdec hbdd_mast).trans herr

/-- Master-domain decoder-versus-stable-manifold width bound: if `u` restricts a bounded
master-domain family `U : A → C(Ω_mast, F)`, then
`masterDecoderWidth hΩ u n (l ^ 2 * solutionRadius (Set.range U))` is bounded above by
`Metric.stableManifoldWidth (Set.range U) n l`. -/
theorem masterDecoderWidth_le_stableManifoldWidth_of_restrict {A : Type*} {Ω_mast : Set X}
    [CompactSpace Ω_mast] {Ω : A → Set X} [∀ η, CompactSpace (Ω η)] (hΩ : ∀ η, Ω η ⊆ Ω_mast)
    {u : ∀ η, C(Ω η, F)} {U : A → C(Ω_mast, F)} (hU : Bornology.IsBounded (Set.range U))
    (hu : ∀ η, u η = restrictSubdomainCLM (hΩ η) (U η)) (n : ℕ) (l : ℝ≥0) :
    masterDecoderWidth hΩ u n (l ^ 2 * solutionRadius (Set.range U)) ≤
      Metric.stableManifoldWidth (Set.range U) n l :=
  (masterDecoderWidth_le_decoderWidth_of_restrict hΩ hU hu n
      (l ^ 2 * solutionRadius (Set.range U))).trans
    (decoderWidth_le_stableManifoldWidth_solutionRadius hU n l)

end MasterDecoderWidth

section VariableIntervalWitness

/-- Concrete Euclidean variable-domain benchmark: on the family of intervals
`[0, η] ⊆ [0, 1]` (`η ∈ [0, 1]`) — which degenerates to the singleton `{0}` at `η = 0` where no
reference-domain homeomorphism from `[0, 1]` exists — the linear solution family
`u η (x) = η * x` has vanishing `(1, 1)`-master-domain decoder width. -/
theorem masterDecoderWidth_variableInterval_one_one :
    masterDecoderWidth
      (X := ℝ) (F := ℝ) (A := Set.Icc (0 : ℝ) 1) (Ω_mast := Set.Icc (0 : ℝ) 1)
      (Ω := fun η ↦ Set.Icc (0 : ℝ) η.1)
      (fun η ↦ Set.Icc_subset_Icc_right (Set.mem_Icc.mp η.2).2)
      (fun η ↦ ⟨fun x ↦ η.1 * x.1, continuous_const.mul continuous_subtype_val⟩)
      1 1 = 0 := by
  let dec : EuclideanSpace ℝ (Fin 1) → C(Set.Icc (0 : ℝ) 1, ℝ) :=
    fun z ↦ ⟨fun x ↦ z 0 * x.1, continuous_const.mul continuous_subtype_val⟩
  have hdec : LipschitzWith 1 dec := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ ?_
    obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp x.2
    have hx_abs : |x.1| ≤ 1 := abs_le.mpr ⟨by linarith, hx1⟩
    have hz_le : |z₁ 0 - z₂ 0| ≤ ‖z₁ - z₂‖ := by
      have hsq : ‖z₁ 0 - z₂ 0‖ ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp
      simpa [Real.norm_eq_abs] using
        nonneg_le_nonneg_of_sq_le_sq (norm_nonneg (z₁ - z₂)) (by simpa [sq] using hsq)
    calc
      ‖(dec z₁ - dec z₂) x‖ = |(z₁ 0 - z₂ 0) * x.1| := by
        simp [dec, Real.norm_eq_abs, sub_mul]
      _ = |z₁ 0 - z₂ 0| * |x.1| := abs_mul _ _
      _ ≤ ‖z₁ - z₂‖ * 1 := mul_le_mul hz_le hx_abs (abs_nonneg _) (norm_nonneg _)
      _ = ‖z₁ - z₂‖ := mul_one _
  refine masterDecoderWidth_eq_zero_of_forall_exists_mem_closedBall _ hdec fun η ↦ ?_
  obtain ⟨hη0, hη1⟩ := Set.mem_Icc.mp η.2
  let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![η.1]
  have hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z‖ ^ 2 ≤ 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [z, Fin.sum_univ_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
      nlinarith
    exact nonneg_le_nonneg_of_sq_le_sq zero_le_one (by simpa [sq] using hsq)
  exact ⟨z, hz, by ext x; rw [restrictSubdomainCLM_apply]; simp [dec, z]⟩

end VariableIntervalWitness

end Papers.arxiv_2302_08263
