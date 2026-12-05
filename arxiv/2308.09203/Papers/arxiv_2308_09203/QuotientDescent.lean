module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhirayr Avetisyan, Abigail Brauer,
   Oderico-Benjamin Buran, Jimmy Morentin, Tianyi Wang, "Invariant Geometric Structures on
   Almost Abelian Lie Groups", arXiv:2308.09203, https://arxiv.org/abs/2308.09203. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Subgroup.Center
public import Papers.arxiv_2308_09203.HermitianStructures
public import TauCeti.Geometry.Lie.RestrictScalars
public import TauCeti.Geometry.Manifold.Algebra.Quotient

import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Quotient Pullback and Descent of Hermitian and Kähler Metrics

Formalization under standard Lean axioms of discrete normal (equivalently central) subgroups of
connected topological groups, pullback and descent of smooth Hermitian metrics along the quotient
local biholomorphism `QuotientGroup.mk : G → G ⧸ Γ` of a complex Lie group by a discrete
subgroup, equivariant descent of left-invariant Hermitian metrics to quotient complex Lie groups,
and pullback/descent preservation of Kähler structures.

## Main declarations

* **Discrete normal subgroups of connected groups**:
  `Papers.«arxiv-2308.09203».discrete_normal_iff_le_center`,
  `Papers.«arxiv-2308.09203».discrete_normal_le_center`,
  `Papers.«arxiv-2308.09203».isRightSubgroupInvariant_of_isLeftInvariant_of_le_center`,
  `Papers.«arxiv-2308.09203».isRightSubgroupInvariant_of_isLeftInvariant`.
* **Quotient pullback and descent of Hermitian metrics**:
  `Papers.«arxiv-2308.09203».mfderivQuotientEquiv`,
  `Papers.«arxiv-2308.09203».pullbackQuotientHermitianMetric`,
  `Papers.«arxiv-2308.09203».isRightSubgroupInvariant_pullbackQuotientHermitianMetric`,
  `Papers.«arxiv-2308.09203».descendHermitianMetric`,
  `Papers.«arxiv-2308.09203».descendHermitianMetric_eval_mk`,
  `Papers.«arxiv-2308.09203».eval_mfderivQuotientEquiv_symm_mul_right`,
  `Papers.«arxiv-2308.09203».descendHermitianMetric_eval_localSection`,
  `Papers.«arxiv-2308.09203».descendHermitianMetric_eq_mpullback_localInverse`,
  `Papers.«arxiv-2308.09203».hermitianMetricQuotientEquiv`.
* **Left-invariant Hermitian metric descent**:
  `Papers.«arxiv-2308.09203».isLeftInvariant_pullbackQuotientHermitianMetric_iff`,
  `Papers.«arxiv-2308.09203».isLeftInvariant_descendHermitianMetric_iff`,
  `Papers.«arxiv-2308.09203».leftInvariantHermitianMetricQuotientEquiv`,
  `Papers.«arxiv-2308.09203».leftInvariantHermitianMetricQuotientEquivOfConnected`.
* **Kähler metric pullback and descent**:
  `Papers.«arxiv-2308.09203».fundamentalForm_pullbackQuotientHermitianMetric`,
  `Papers.«arxiv-2308.09203».mextDeriv_fundamentalForm_pullbackQuotientHermitianMetric`,
  `Papers.«arxiv-2308.09203».isKahler_pullbackQuotientHermitianMetric_iff`,
  `Papers.«arxiv-2308.09203».isKahler_descendHermitianMetric_iff`,
  `Papers.«arxiv-2308.09203».isLeftInvariant_and_isKahler_pullbackQuotientHermitianMetric_iff`,
  `Papers.«arxiv-2308.09203».kahlerMetricQuotientEquiv`,
  `Papers.«arxiv-2308.09203».leftInvariantKahlerMetricQuotientEquiv`,
  `Papers.«arxiv-2308.09203».leftInvariantKahlerMetricQuotientEquivOfConnected`.

## Source correspondence

Corresponds to `arXiv:2308.09203v1`, Section 5 (`\label{B4}`, `project_B-AMS.tex`,
lines 806–890):
* Equivalence between discrete normal and discrete central subgroups on connected groups
  (`project_B-AMS.tex`, lines 811, 861, 873).
* Proposition 5.1 (`\label{DiscQuotientHerm}`, lines 810–856): pullback and local-inverse /
  `[dq_Γ(p)]⁻¹` descent between Hermitian metrics on `G ⧸ Γ` and right-`Γ`-invariant Hermitian
  metrics on `G`.
* Corollary 5.2 (`project_B-AMS.tex`, lines 860–866): pullback and descent correspondence for
  left-invariant Hermitian metrics on `G ⧸ Γ`.
* Proposition 5.3 Part 1 (`project_B-AMS.tex`, lines 872–889): pullback preservation and
  reflection of Kähler structures along `q_Γ : G → G ⧸ Γ` via `q_Γ^* ω = ω̃` and exterior
  derivative naturality `d(q_Γ^* ω) = q_Γ^*(dω)`.

## Formalization notes

None.
-/

public section

open Bundle ContinuousLinearMap Function Manifold Set Topology
open scoped ComplexConjugate ContDiff Manifold Topology TauCeti.ComplexManifold

noncomputable section

namespace Papers.arxiv_2308_09203

/-! ### 1. Discrete normal subgroups of connected topological groups -/

/-- Under standard Lean axioms, a discrete subgroup `Γ` of a connected topological group `G` is
normal if and only if it is central (`Γ ≤ Subgroup.center G`). -/
theorem discrete_normal_iff_le_center {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [ConnectedSpace G] (Γ : Subgroup G) [DiscreteTopology Γ] :
    Γ.Normal ↔ Γ ≤ Subgroup.center G := by
  refine ⟨fun hN γ hγ ↦ Subgroup.mem_center_iff.mpr fun g ↦ ?_, Subgroup.normal_of_le_center⟩
  let φ : G → Γ := fun x ↦ ⟨x * γ * x⁻¹, hN.conj_mem γ hγ x⟩
  have hcont : Continuous φ :=
    ((continuous_id.mul continuous_const).mul continuous_inv).subtype_mk
      (fun x ↦ hN.conj_mem γ hγ x)
  have hclopen : IsClopen (φ ⁻¹' ({⟨γ, hγ⟩} : Set Γ)) :=
    ⟨(isClosed_discrete _).preimage hcont, (isOpen_discrete _).preimage hcont⟩
  have h1 : (1 : G) ∈ φ ⁻¹' ({⟨γ, hγ⟩} : Set Γ) := by
    simp [φ]
  have huniv : φ ⁻¹' ({⟨γ, hγ⟩} : Set Γ) = Set.univ :=
    hclopen.eq_univ ⟨1, h1⟩
  have hg : φ g = ⟨γ, hγ⟩ := mem_preimage.mp (huniv ▸ mem_univ g)
  have hconj : g * γ * g⁻¹ = γ := congrArg Subtype.val hg
  exact mul_inv_eq_iff_eq_mul.mp hconj

/-- Every discrete normal subgroup of a connected topological group lies in the center. -/
theorem discrete_normal_le_center {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [ConnectedSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
    [Γ.Normal] : Γ ≤ Subgroup.center G :=
  (discrete_normal_iff_le_center Γ).mp inferInstance

/-! ### 2. Functoriality and congruence of `HermitianMetric.mpullback` -/

section PullbackGeneral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Composition of smooth complex local diffeomorphisms is a smooth complex local
diffeomorphism. -/
theorem isLocalDiffeomorph_comp {E' E'' M₁ M₂ M₃ : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [NormedAddCommGroup E''] [NormedSpace ℂ E'']
    [TopologicalSpace M₁] [ChartedSpace E M₁]
    [TopologicalSpace M₂] [ChartedSpace E' M₂]
    [TopologicalSpace M₃] [ChartedSpace E'' M₃]
    {g : M₁ → M₂} {f : M₂ → M₃}
    (hg : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ g)
    (hf : IsLocalDiffeomorph 𝓘(ℂ, E') 𝓘(ℂ, E'') ∞ f) :
    IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E'') ∞ (f ∘ g) :=
  isLocalDiffeomorph_iff.mpr fun x ↦
    (isLocalDiffeomorph_iff.mp hg x).comp (hg := isLocalDiffeomorph_iff.mp hf (g x))

namespace HermitianMetric

/-- Pullback of a `HermitianMetric` along the identity map recovers the metric. -/
@[simp]
theorem mpullback_id {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (id : M → M))
    (h : HermitianMetric E M) :
    h.mpullback id hf = h := by
  refine ext_eval fun x u w ↦ ?_
  rw [mpullback_eval, mfderiv_id]
  rfl

/-- Functoriality of `HermitianMetric.mpullback` under composition of smooth local
biholomorphisms. -/
theorem mpullback_mpullback {E' E'' M₁ M₂ M₃ : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [NormedAddCommGroup E''] [NormedSpace ℂ E'']
    [TopologicalSpace M₁] [ChartedSpace E M₁] [IsManifold 𝓘(ℂ, E) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E' M₂] [IsManifold 𝓘(ℂ, E') ∞ M₂]
    [TopologicalSpace M₃] [ChartedSpace E'' M₃] [IsManifold 𝓘(ℂ, E'') ∞ M₃]
    {g : M₁ → M₂} {f : M₂ → M₃}
    (hg : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ g)
    (hf : IsLocalDiffeomorph 𝓘(ℂ, E') 𝓘(ℂ, E'') ∞ f)
    (h : HermitianMetric E'' M₃) :
    (h.mpullback f hf).mpullback g hg =
      h.mpullback (f ∘ g) (isLocalDiffeomorph_comp hg hf) := by
  have hgR : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ g := hg.restrictScalars ℝ
  have hfR : IsLocalDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E'') ∞ f := hf.restrictScalars ℝ
  refine ext_eval fun x u w ↦ ?_
  rw [mpullback_eval, mpullback_eval, mpullback_eval,
    mfderiv_comp x (hfR.mdifferentiable (by simp) (g x)) (hgR.mdifferentiable (by simp) x)]
  rfl

/-- Congruence of `HermitianMetric.mpullback` along equal smooth local biholomorphisms. -/
theorem mpullback_congr {E' M N : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
    {f₁ f₂ : M → N} (heq : f₁ = f₂)
    (hf₁ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f₁)
    (hf₂ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f₂)
    (h : HermitianMetric E' N) :
    h.mpullback f₁ hf₁ = h.mpullback f₂ hf₂ := by
  subst heq
  exact ext_eval fun _ _ _ ↦ rfl

/-- Along a surjective smooth local biholomorphism `f : M → N`, pullback of Hermitian metrics is
injective. -/
theorem mpullback_injective_of_surjective {E' M N : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
    {f : M → N} (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f) (hsurj : Surjective f) :
    Injective (mpullback f hf) := by
  have hfR : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f := hf.restrictScalars ℝ
  intro h₁ h₂ heq
  refine ext_eval fun y u w ↦ ?_
  obtain ⟨x, rfl⟩ := hsurj y
  obtain ⟨u₀, rfl⟩ := (hfR.isInvertible_mfderiv (by simp) x).surjective u
  obtain ⟨w₀, rfl⟩ := (hfR.isInvertible_mfderiv (by simp) x).surjective w
  have hpt := congrArg (fun k : HermitianMetric E M ↦ k.eval x u₀ w₀) heq
  simpa only [mpullback_eval] using hpt

end HermitianMetric

/-- On any complex Lie group `G`, if `Γ ≤ Subgroup.center G`, then every left-`G`-invariant
Hermitian metric on `G` is automatically right-`Γ`-invariant because right multiplication by a
central element agrees globally with left multiplication. -/
theorem isRightSubgroupInvariant_of_isLeftInvariant_of_le_center
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]
    {Γ : Subgroup G} (hcenter : Γ ≤ Subgroup.center G)
    {h' : HermitianMetric E G} (hh' : h'.IsLeftInvariant) :
    h'.IsRightSubgroupInvariant Γ := by
  rw [HermitianMetric.isRightSubgroupInvariant_iff]
  intro γ hγ
  have hmul : (· * γ : G → G) = (γ * · : G → G) :=
    funext fun p ↦ Subgroup.mem_center_iff.mp (hcenter hγ) p
  rw [HermitianMetric.mpullback_congr hmul (isLocalDiffeomorph_mulRight γ)
    (isLocalDiffeomorph_mulLeft γ)]
  exact HermitianMetric.isLeftInvariant_iff.mp hh' γ

/-- On any connected complex Lie group `G`, every discrete normal subgroup `Γ` is central, so
every left-`G`-invariant Hermitian metric on `G` is automatically right-`Γ`-invariant. -/
theorem isRightSubgroupInvariant_of_isLeftInvariant
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace E G]
    [LieGroup 𝓘(ℂ, E) ∞ G] [ConnectedSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] [Γ.Normal]
    {h' : HermitianMetric E G} (hh' : h'.IsLeftInvariant) :
    h'.IsRightSubgroupInvariant Γ :=
  isRightSubgroupInvariant_of_isLeftInvariant_of_le_center (discrete_normal_le_center Γ) hh'

end PullbackGeneral

/-! ### 3. Quotient pullback and descent of Hermitian metrics -/

private theorem quotientMk_comp_mulRight {G : Type*} [Group G] (Γ : Subgroup G) {γ : G}
    (hγ : γ ∈ Γ) : (QuotientGroup.mk (s := Γ)) ∘ (· * γ) = QuotientGroup.mk (s := Γ) := by
  funext p
  exact QuotientGroup.eq.mpr (by simpa [mul_assoc] using Γ.inv_mem hγ)

section QuotientHermitian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace E G]
  [LieGroup 𝓘(ℂ, E) ∞ G] (Γ : Subgroup G) [DiscreteTopology Γ]

private theorem isLocalDiffeomorph_quotientMk_real :
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (QuotientGroup.mk (s := Γ)) :=
  (Subgroup.isLocalDiffeomorph_quotientMk (I := 𝓘(ℂ, E)) (n := ∞) Γ).restrictScalars ℝ

/-- Under standard Lean axioms, the real differential `dq_Γ(p)` of the complex Lie group coset
projection `QuotientGroup.mk : G → G ⧸ Γ` at `p : G` is a continuous `ℝ`-linear equivalence
between real tangent spaces. -/
def mfderivQuotientEquiv (p : G) :
    TangentSpace 𝓘(ℝ, E) p ≃L[ℝ] TangentSpace 𝓘(ℝ, E) (QuotientGroup.mk (s := Γ) p) :=
  (isLocalDiffeomorph_quotientMk_real Γ).mfderivToContinuousLinearEquiv (by simp) p

/-- Definitional unfolding of `mfderivQuotientEquiv`. -/
theorem mfderivQuotientEquiv_def (p : G) :
    mfderivQuotientEquiv (E := E) Γ p =
      ((Subgroup.isLocalDiffeomorph_quotientMk (I := 𝓘(ℂ, E)) (n := ∞) Γ).restrictScalars
        ℝ).mfderivToContinuousLinearEquiv (by simp) p := by rfl

@[simp, grind =]
theorem mfderivQuotientEquiv_apply (p : G) (v : TangentSpace 𝓘(ℝ, E) p) :
    mfderivQuotientEquiv (E := E) Γ p v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (QuotientGroup.mk (s := Γ)) p v :=
  DFunLike.congr_fun
    ((isLocalDiffeomorph_quotientMk_real (E := E) Γ).mfderivToContinuousLinearEquiv_coe
      (by simp) p) v

@[simp]
theorem mfderiv_quotientMk_symm_apply (p : G)
    (Y : TangentSpace 𝓘(ℝ, E) (QuotientGroup.mk (s := Γ) p)) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (QuotientGroup.mk (s := Γ)) p
      ((mfderivQuotientEquiv (E := E) Γ p).symm Y) = Y := by
  rw [← mfderivQuotientEquiv_apply]
  exact (mfderivQuotientEquiv (E := E) Γ p).apply_symm_apply Y

/-- The quotient differential `mfderivQuotientEquiv Γ p` commutes with the canonical complex
structures on `G` and `G ⧸ Γ`. -/
theorem mfderivQuotientEquiv_J (p : G) (v : TangentSpace 𝓘(ℝ, E) p) :
    mfderivQuotientEquiv (E := E) Γ p
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G p v) =
      TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E (G ⧸ Γ)
        (QuotientGroup.mk (s := Γ) p) (mfderivQuotientEquiv (E := E) Γ p v) := by
  have hJ := TauCeti.isPseudoholomorphic_ofComplexManifold_iff.mpr
    ((Subgroup.isLocalDiffeomorph_quotientMk (I := 𝓘(ℂ, E)) (n := ∞) Γ).mdifferentiable
      (by simp))
  simpa only [mfderivQuotientEquiv_apply] using
    (TauCeti.isPseudoholomorphic_iff.mp hJ p).mfderiv_apply_commute v

/-- The inverse tangent map `(mfderivQuotientEquiv Γ p).symm` (`[dq_Γ(p)]⁻¹`) commutes with the
canonical complex structures on `G ⧸ Γ` and `G`. -/
theorem mfderivQuotientEquiv_symm_J (p : G)
    (Y : TangentSpace 𝓘(ℝ, E) (QuotientGroup.mk (s := Γ) p)) :
    (mfderivQuotientEquiv (E := E) Γ p).symm
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E (G ⧸ Γ)
          (QuotientGroup.mk (s := Γ) p) Y) =
      TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G p
        ((mfderivQuotientEquiv (E := E) Γ p).symm Y) := by
  apply (mfderivQuotientEquiv (E := E) Γ p).injective
  rw [mfderivQuotientEquiv_J, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Pullback `q_Γ^* h` of a Hermitian metric `h` on `G ⧸ Γ` along the complex local
biholomorphism `QuotientGroup.mk : G → G ⧸ Γ`. -/
def pullbackQuotientHermitianMetric (h : HermitianMetric E (G ⧸ Γ)) : HermitianMetric E G :=
  h.mpullback (QuotientGroup.mk (s := Γ))
    (Subgroup.isLocalDiffeomorph_quotientMk (I := 𝓘(ℂ, E)) (n := ∞) Γ)

/-- Definitional unfolding of `pullbackQuotientHermitianMetric`. -/
theorem pullbackQuotientHermitianMetric_def (h : HermitianMetric E (G ⧸ Γ)) :
    pullbackQuotientHermitianMetric Γ h =
      h.mpullback (QuotientGroup.mk (s := Γ))
        (Subgroup.isLocalDiffeomorph_quotientMk (I := 𝓘(ℂ, E)) (n := ∞) Γ) := by rfl

@[simp, grind =]
theorem pullbackQuotientHermitianMetric_eval (h : HermitianMetric E (G ⧸ Γ)) (p : G)
    (u w : TangentSpace 𝓘(ℝ, E) p) :
    (pullbackQuotientHermitianMetric Γ h).eval p u w =
      h.eval (QuotientGroup.mk (s := Γ) p)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (QuotientGroup.mk (s := Γ)) p u)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (QuotientGroup.mk (s := Γ)) p w) := by
  rw [pullbackQuotientHermitianMetric_def, HermitianMetric.mpullback_eval]

/-- `pullbackQuotientHermitianMetric Γ` is injective because `QuotientGroup.mk` is a surjective
smooth local biholomorphism. -/
theorem pullbackQuotientHermitianMetric_injective :
    Injective (pullbackQuotientHermitianMetric (E := E) (G := G) Γ) :=
  HermitianMetric.mpullback_injective_of_surjective
    (Subgroup.isLocalDiffeomorph_quotientMk (I := 𝓘(ℂ, E)) (n := ∞) Γ)
    QuotientGroup.mk_surjective

/-- Under standard Lean axioms, the pullback `q_Γ^* h` of any Hermitian metric `h` on `G ⧸ Γ` is
a right-`Γ`-invariant Hermitian metric on `G`. -/
theorem isRightSubgroupInvariant_pullbackQuotientHermitianMetric
    (h : HermitianMetric E (G ⧸ Γ)) :
    (pullbackQuotientHermitianMetric Γ h).IsRightSubgroupInvariant Γ := by
  rw [HermitianMetric.isRightSubgroupInvariant_iff]
  intro γ hγ
  rw [pullbackQuotientHermitianMetric_def, HermitianMetric.mpullback_mpullback]
  exact HermitianMetric.mpullback_congr (quotientMk_comp_mulRight Γ hγ) _
    (Subgroup.isLocalDiffeomorph_quotientMk (I := 𝓘(ℂ, E)) (n := ∞) Γ) h

private theorem isBasic_fundamentalForm_of_isRightSubgroupInvariant
    (h' : HermitianMetric E G) (hh' : h'.IsRightSubgroupInvariant Γ) :
    TauCeti.RoughForm.IsBasic 𝓘(ℝ, E) (QuotientGroup.mk (s := Γ)) h'.fundamentalForm.1 := by
  refine (isLocalDiffeomorph_quotientMk_real (E := E) Γ).isBasic_of_mpullback_eq
    (ι := Γ) (σ := fun γ p ↦ p * (γ : G)) (by simp)
    (fun γ ↦ quotientMk_comp_mulRight Γ γ.2)
    (fun x y hxy ↦ Or.inr ⟨⟨x⁻¹ * y, QuotientGroup.eq.mp hxy⟩, mul_inv_cancel_left x y⟩)
    (fun γ ↦ ?_)
  have hinv := HermitianMetric.isRightSubgroupInvariant_iff.mp hh' γ.1 γ.2
  have hf := congrArg (fun m : HermitianMetric E G ↦ m.fundamentalForm.1) hinv
  simpa only [HermitianMetric.fundamentalForm_mpullback, TauCeti.SmoothForm.coe_mpullback] using hf

private theorem mpullback_descendedForm_fundamentalForm
    (h' : HermitianMetric E G) (hh' : h'.IsRightSubgroupInvariant Γ) :
    TauCeti.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (QuotientGroup.mk (s := Γ))
      (TauCeti.RoughForm.descendedForm 𝓘(ℝ, E) 𝓘(ℝ, E) (QuotientGroup.mk (s := Γ))
        h'.fundamentalForm.1) = h'.fundamentalForm.1 :=
  (isBasic_fundamentalForm_of_isRightSubgroupInvariant Γ h' hh').mpullback_descendedForm
    fun p ↦ .of_isInvertible
      ((isLocalDiffeomorph_quotientMk_real (E := E) Γ).isInvertible_mfderiv (by simp) p)

private def descendedFundamentalForm
    (h' : HermitianMetric E G) (hh' : h'.IsRightSubgroupInvariant Γ) :
    TauCeti.SmoothTwoForm 𝓘(ℝ, E) (G ⧸ Γ) :=
  ⟨TauCeti.RoughForm.descendedForm 𝓘(ℝ, E) 𝓘(ℝ, E) (QuotientGroup.mk (s := Γ))
      h'.fundamentalForm.1,
    TauCeti.IsSmoothForm.mem_smoothBundleForms <|
      ((isLocalDiffeomorph_quotientMk_real (E := E) Γ).isSmoothForm_mpullback_iff
        QuotientGroup.mk_surjective (by simp)).mp <| by
        rw [mpullback_descendedForm_fundamentalForm Γ h' hh']
        exact h'.fundamentalForm.isSmoothForm⟩

private theorem mpullback_descendedFundamentalForm
    (h' : HermitianMetric E G) (hh' : h'.IsRightSubgroupInvariant Γ) :
    TauCeti.SmoothForm.mpullback (QuotientGroup.mk (s := Γ))
      (isLocalDiffeomorph_quotientMk_real (E := E) Γ).contMDiff
      (descendedFundamentalForm Γ h' hh') = h'.fundamentalForm :=
  Subtype.ext <| (TauCeti.SmoothForm.coe_mpullback _ _ _).trans
    (mpullback_descendedForm_fundamentalForm Γ h' hh')

private theorem isHermitian_descendedFundamentalForm
    (h' : HermitianMetric E G) (hh' : h'.IsRightSubgroupInvariant Γ) :
    (descendedFundamentalForm Γ h' hh').IsHermitian E := by
  have hpull := mpullback_descendedFundamentalForm Γ h' hh'
  have hherm : TauCeti.SmoothTwoForm.IsHermitian E
      (TauCeti.SmoothForm.mpullback (QuotientGroup.mk (s := Γ))
        (isLocalDiffeomorph_quotientMk_real (E := E) Γ).contMDiff
        (descendedFundamentalForm Γ h' hh')) := by
    rw [hpull]
    exact h'.isHermitian_fundamentalForm
  rw [TauCeti.SmoothTwoForm.isHermitian_iff] at hherm ⊢
  refine ⟨TauCeti.SmoothTwoForm.invariant_iff.mpr fun q Y Z ↦ ?_,
    TauCeti.SmoothTwoForm.tames_iff.mpr fun q Y hY ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective q
    let u := (mfderivQuotientEquiv (E := E) Γ p).symm Y
    let w := (mfderivQuotientEquiv (E := E) Γ p).symm Z
    have hcomm := mfderivQuotientEquiv_J (E := E) Γ p
    have hu : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (QuotientGroup.mk (s := Γ)) p u = Y :=
      mfderiv_quotientMk_symm_apply Γ p Y
    have hw : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (QuotientGroup.mk (s := Γ)) p w = Z :=
      mfderiv_quotientMk_symm_apply Γ p Z
    have hJu :
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (QuotientGroup.mk (s := Γ)) p
          (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G p u) =
        TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E (G ⧸ Γ)
          (QuotientGroup.mk (s := Γ) p) Y := by
      simpa only [mfderivQuotientEquiv_apply, hu] using hcomm u
    have hJw :
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (QuotientGroup.mk (s := Γ)) p
          (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G p w) =
        TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E (G ⧸ Γ)
          (QuotientGroup.mk (s := Γ) p) Z := by
      simpa only [mfderivQuotientEquiv_apply, hw] using hcomm w
    rw [← hJu, ← hJw, ← TauCeti.SmoothForm.eval₂_mpullback,
      ← hu, ← hw, ← TauCeti.SmoothForm.eval₂_mpullback]
    exact TauCeti.SmoothTwoForm.invariant_iff.mp hherm.1 p u w
  · obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective q
    let u := (mfderivQuotientEquiv (E := E) Γ p).symm Y
    have hu : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (QuotientGroup.mk (s := Γ)) p u = Y :=
      mfderiv_quotientMk_symm_apply Γ p Y
    have hu0 : u ≠ 0 := fun h0 ↦ hY (by rw [← hu, h0, map_zero])
    have hJu :
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (QuotientGroup.mk (s := Γ)) p
          (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G p u) =
        TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E (G ⧸ Γ)
          (QuotientGroup.mk (s := Γ) p) Y := by
      simpa only [mfderivQuotientEquiv_apply, hu] using mfderivQuotientEquiv_J (E := E) Γ p u
    rw [← hJu, ← hu, ← TauCeti.SmoothForm.eval₂_mpullback]
    exact TauCeti.SmoothTwoForm.tames_iff.mp hherm.2 p u hu0

/-- Under standard Lean axioms, any right-`Γ`-invariant Hermitian metric `h'` on a complex Lie
group `G` descends along `QuotientGroup.mk : G → G ⧸ Γ` to a smooth Hermitian metric on the
quotient complex manifold `G ⧸ Γ`. -/
def descendHermitianMetric (h' : HermitianMetric E G)
    (hh' : h'.IsRightSubgroupInvariant Γ) : HermitianMetric E (G ⧸ Γ) :=
  hermitianMetricOfSmoothTwoForm (descendedFundamentalForm Γ h' hh')
    (isHermitian_descendedFundamentalForm Γ h' hh')

/-- Pulling back `descendHermitianMetric Γ h' hh'` along `QuotientGroup.mk : G → G ⧸ Γ` recovers
`h'`. -/
@[simp]
theorem pullbackQuotient_descendHermitianMetric (h' : HermitianMetric E G)
    (hh' : h'.IsRightSubgroupInvariant Γ) :
    pullbackQuotientHermitianMetric Γ (descendHermitianMetric Γ h' hh') = h' := by
  apply HermitianMetric.fundamentalForm_injective
  rw [pullbackQuotientHermitianMetric_def, HermitianMetric.fundamentalForm_mpullback,
    descendHermitianMetric, fundamentalForm_hermitianMetricOfSmoothTwoForm]
  exact mpullback_descendedFundamentalForm Γ h' hh'

/-- Descending `pullbackQuotientHermitianMetric Γ h` recovers `h`. -/
@[simp]
theorem descendHermitianMetric_pullbackQuotient (h : HermitianMetric E (G ⧸ Γ)) :
    descendHermitianMetric Γ (pullbackQuotientHermitianMetric Γ h)
      (isRightSubgroupInvariant_pullbackQuotientHermitianMetric Γ h) = h :=
  pullbackQuotientHermitianMetric_injective Γ (pullbackQuotient_descendHermitianMetric Γ _ _)

/-- Pulling back the fundamental form of `descendHermitianMetric Γ h' hh'` along
`QuotientGroup.mk` recovers `h'.fundamentalForm`. -/
@[simp]
theorem mpullback_fundamentalForm_descendHermitianMetric (h' : HermitianMetric E G)
    (hh' : h'.IsRightSubgroupInvariant Γ) :
    TauCeti.SmoothForm.mpullback (QuotientGroup.mk (s := Γ))
      ((Subgroup.isLocalDiffeomorph_quotientMk (I := 𝓘(ℂ, E)) (n := ∞) Γ).restrictScalars
        ℝ).contMDiff
      (descendHermitianMetric Γ h' hh').fundamentalForm = h'.fundamentalForm := by
  rw [← HermitianMetric.fundamentalForm_mpullback (QuotientGroup.mk (s := Γ))
      (Subgroup.isLocalDiffeomorph_quotientMk (I := 𝓘(ℂ, E)) (n := ∞) Γ),
    ← pullbackQuotientHermitianMetric_def, pullbackQuotient_descendHermitianMetric]

/-- Under standard Lean axioms, at every coset `[p] = QuotientGroup.mk p`, the descended
Hermitian metric evaluates via the inverse differential `[dq_Γ(p)]⁻¹`:
`(descendHermitianMetric Γ h' hh').eval [p] Y Z = h'.eval p ([dq_Γ(p)]⁻¹ Y) ([dq_Γ(p)]⁻¹ Z)`. -/
@[simp, grind =]
theorem descendHermitianMetric_eval_mk (h' : HermitianMetric E G)
    (hh' : h'.IsRightSubgroupInvariant Γ) (p : G)
    (Y Z : TangentSpace 𝓘(ℝ, E) (QuotientGroup.mk (s := Γ) p)) :
    (descendHermitianMetric Γ h' hh').eval (QuotientGroup.mk (s := Γ) p) Y Z =
      h'.eval p ((mfderivQuotientEquiv (E := E) Γ p).symm Y)
        ((mfderivQuotientEquiv (E := E) Γ p).symm Z) := by
  conv_rhs => rw [← pullbackQuotient_descendHermitianMetric Γ h' hh']
  rw [pullbackQuotientHermitianMetric_eval, mfderiv_quotientMk_symm_apply,
    mfderiv_quotientMk_symm_apply]

private theorem eval_tangentSpaceCast {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] (h : HermitianMetric E M) {x y : M} (hxy : x = y)
    (u w : TangentSpace 𝓘(ℝ, E) x) :
    h.eval y (tangentSpaceCast 𝓘(ℝ, E) x y u) (tangentSpaceCast 𝓘(ℝ, E) x y w) =
      h.eval x u w := by
  subst hxy
  rw [eq_of_heq (TauCeti.heq_tangentSpaceCast rfl u),
    eq_of_heq (TauCeti.heq_tangentSpaceCast rfl w)]

private theorem eval_comp_eventuallyEq_id {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] (h : HermitianMetric E M) {f : M → M} {x : M}
    (hf : f =ᶠ[nhds x] id) (u w : TangentSpace 𝓘(ℝ, E) x) :
    h.eval (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x u) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x w) =
      h.eval x u w := by
  have hfx : x = f x := hf.eq_of_nhds.symm
  rw [hf.mfderiv_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    mfderiv_id, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]
  exact eval_tangentSpaceCast h hfx u w

/-- Right-`Γ` coset-representative invariance of `[dq_Γ(p)]⁻¹` evaluation: for every `p : G` and
`γ ∈ Γ`, evaluating a right-`Γ`-invariant metric `h'` through `[dq_Γ(p * γ)]⁻¹` gives the same
value as evaluating `h'` through `[dq_Γ(p)]⁻¹`. -/
theorem eval_mfderivQuotientEquiv_symm_mul_right (h' : HermitianMetric E G)
    (hh' : h'.IsRightSubgroupInvariant Γ) (p : G) {γ : G} (hγ : γ ∈ Γ)
    (Y Z : TangentSpace 𝓘(ℝ, E) (QuotientGroup.mk (s := Γ) p)) :
    h'.eval (p * γ)
      ((mfderivQuotientEquiv (E := E) Γ (p * γ)).symm
        (tangentSpaceCast 𝓘(ℝ, E) (QuotientGroup.mk (s := Γ) p)
          (QuotientGroup.mk (s := Γ) (p * γ)) Y))
      ((mfderivQuotientEquiv (E := E) Γ (p * γ)).symm
        (tangentSpaceCast 𝓘(ℝ, E) (QuotientGroup.mk (s := Γ) p)
          (QuotientGroup.mk (s := Γ) (p * γ)) Z)) =
      h'.eval p ((mfderivQuotientEquiv (E := E) Γ p).symm Y)
        ((mfderivQuotientEquiv (E := E) Γ p).symm Z) := by
  have hpt : QuotientGroup.mk (s := Γ) p = QuotientGroup.mk (s := Γ) (p * γ) :=
    (congrFun (quotientMk_comp_mulRight Γ hγ) p).symm
  rw [← descendHermitianMetric_eval_mk Γ h' hh' (p * γ),
    ← descendHermitianMetric_eval_mk Γ h' hh' p]
  exact eval_tangentSpaceCast (descendHermitianMetric Γ h' hh') hpt Y Z

/-- Pointwise local-section characterization of `descendHermitianMetric`: on any open subset
`U ⊆ G ⧸ Γ`, if `s : G ⧸ Γ → G` is complex differentiable at `q ∈ U` and satisfies
`QuotientGroup.mk (s y) = y` for all `y ∈ U`, then `descendHermitianMetric Γ h' hh'` at `q`
agrees with the pullback of `h'` along `s`. -/
theorem descendHermitianMetric_eval_localSection (h' : HermitianMetric E G)
    (hh' : h'.IsRightSubgroupInvariant Γ) {U : Set (G ⧸ Γ)} (hU : IsOpen U) {s : G ⧸ Γ → G}
    (hsec : ∀ y ∈ U, QuotientGroup.mk (s := Γ) (s y) = y) {q : G ⧸ Γ} (hq : q ∈ U)
    (hs : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) s q)
    (Y Z : TangentSpace 𝓘(ℝ, E) q) :
    (descendHermitianMetric Γ h' hh').eval q Y Z =
      h'.eval (s q) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) s q Y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) s q Z) := by
  have hsR : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) s q := hs.restrictScalars ℝ
  have hqR := (isLocalDiffeomorph_quotientMk_real (E := E) Γ).mdifferentiable (by simp) (s q)
  have hev : (QuotientGroup.mk (s := Γ)) ∘ s =ᶠ[nhds q] id :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hq) hsec
  conv_rhs => rw [← pullbackQuotient_descendHermitianMetric Γ h' hh']
  rw [pullbackQuotientHermitianMetric_eval]
  have hcomp := mfderiv_comp q hqR hsR
  have hY : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (QuotientGroup.mk (s := Γ)) (s q)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) s q Y) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((QuotientGroup.mk (s := Γ)) ∘ s) q Y := by
    rw [hcomp, ContinuousLinearMap.comp_apply]
  have hZ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (QuotientGroup.mk (s := Γ)) (s q)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) s q Z) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((QuotientGroup.mk (s := Γ)) ∘ s) q Z := by
    rw [hcomp, ContinuousLinearMap.comp_apply]
  rw [hY, hZ]
  exact (eval_comp_eventuallyEq_id (descendHermitianMetric Γ h' hh') hev Y Z).symm

/-- Open-submanifold local-inverse characterization of `descendHermitianMetric`: for any open
subset `U : TopologicalSpace.Opens (G ⧸ Γ)` and smooth local section `s : G ⧸ Γ → G` of
`QuotientGroup.mk` on `U` whose restriction `s ∘ Subtype.val : U → G` is a complex local
diffeomorphism, the restriction of `descendHermitianMetric Γ h' hh'` to `U` equals the pullback
`h'.mpullback (s ∘ Subtype.val) hs`. -/
theorem descendHermitianMetric_eq_mpullback_localInverse (h' : HermitianMetric E G)
    (hh' : h'.IsRightSubgroupInvariant Γ) (U : TopologicalSpace.Opens (G ⧸ Γ)) {s : G ⧸ Γ → G}
    (hs : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (s ∘ (Subtype.val : U → G ⧸ Γ)))
    (hsec : ∀ q ∈ U, QuotientGroup.mk (s := Γ) (s q) = q) :
    (descendHermitianMetric Γ h' hh').mpullback (Subtype.val : U → G ⧸ Γ)
      TauCeti.isLocalDiffeomorph_subtype_val = h'.mpullback (s ∘ Subtype.val) hs := by
  conv_rhs => rw [← pullbackQuotient_descendHermitianMetric Γ h' hh']
  rw [pullbackQuotientHermitianMetric_def, HermitianMetric.mpullback_mpullback]
  have heq : (QuotientGroup.mk (s := Γ)) ∘ (s ∘ (Subtype.val : U → G ⧸ Γ)) = Subtype.val :=
    funext fun u ↦ hsec u.1 u.2
  exact (HermitianMetric.mpullback_congr heq _ TauCeti.isLocalDiffeomorph_subtype_val
    (descendHermitianMetric Γ h' hh')).symm

/-- Canonical bijection between smooth Hermitian metrics on `G ⧸ Γ` and right-`Γ`-invariant
smooth Hermitian metrics on `G`. -/
def hermitianMetricQuotientEquiv :
    HermitianMetric E (G ⧸ Γ) ≃
      {h' : HermitianMetric E G // h'.IsRightSubgroupInvariant Γ} where
  toFun h := ⟨pullbackQuotientHermitianMetric Γ h,
    isRightSubgroupInvariant_pullbackQuotientHermitianMetric Γ h⟩
  invFun h' := descendHermitianMetric Γ h'.1 h'.2
  left_inv := descendHermitianMetric_pullbackQuotient Γ
  right_inv h' := Subtype.ext (pullbackQuotient_descendHermitianMetric Γ h'.1 h'.2)

@[simp]
theorem hermitianMetricQuotientEquiv_apply_coe (h : HermitianMetric E (G ⧸ Γ)) :
    (hermitianMetricQuotientEquiv Γ h : HermitianMetric E G) =
      pullbackQuotientHermitianMetric Γ h := by rfl

@[simp]
theorem hermitianMetricQuotientEquiv_symm_apply
    (h' : {h' : HermitianMetric E G // h'.IsRightSubgroupInvariant Γ}) :
    (hermitianMetricQuotientEquiv Γ).symm h' = descendHermitianMetric Γ h'.1 h'.2 := by rfl

end QuotientHermitian

/-! ### 4. Left-invariant Hermitian metric pullback and descent -/

section LeftInvariantQuotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace E G]
  [LieGroup 𝓘(ℂ, E) ∞ G] (Γ : Subgroup G) [DiscreteTopology Γ] [Γ.Normal]

/-- Equivariance of `pullbackQuotientHermitianMetric Γ` under left translations on `G` and
`G ⧸ Γ`. -/
theorem mpullback_mulLeft_pullbackQuotientHermitianMetric (h : HermitianMetric E (G ⧸ Γ))
    (g : G) :
    (pullbackQuotientHermitianMetric Γ h).mpullback (g * ·) (isLocalDiffeomorph_mulLeft g) =
      pullbackQuotientHermitianMetric Γ
        (h.mpullback ((QuotientGroup.mk (s := Γ) g) * ·)
          (isLocalDiffeomorph_mulLeft (QuotientGroup.mk (s := Γ) g))) := by
  have heq : (QuotientGroup.mk (s := Γ)) ∘ (g * ·) =
      ((QuotientGroup.mk (s := Γ) g) * ·) ∘ (QuotientGroup.mk (s := Γ)) :=
    funext fun p ↦ QuotientGroup.mk_mul Γ g p
  rw [pullbackQuotientHermitianMetric_def, pullbackQuotientHermitianMetric_def,
    HermitianMetric.mpullback_mpullback, HermitianMetric.mpullback_mpullback]
  exact HermitianMetric.mpullback_congr heq _ _ h

/-- Under standard Lean axioms, for any discrete normal subgroup `Γ` of a complex Lie group `G`,
the pullback `q_Γ^* h` is left-`G`-invariant if and only if `h` is left-`(G ⧸ Γ)`-invariant. -/
theorem isLeftInvariant_pullbackQuotientHermitianMetric_iff (h : HermitianMetric E (G ⧸ Γ)) :
    (pullbackQuotientHermitianMetric Γ h).IsLeftInvariant ↔ h.IsLeftInvariant := by
  rw [HermitianMetric.isLeftInvariant_iff, HermitianMetric.isLeftInvariant_iff]
  refine ⟨fun hL q ↦ ?_, fun hL g ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    apply pullbackQuotientHermitianMetric_injective Γ
    rw [← mpullback_mulLeft_pullbackQuotientHermitianMetric, hL g]
  · rw [mpullback_mulLeft_pullbackQuotientHermitianMetric, hL (QuotientGroup.mk (s := Γ) g)]

/-- Under standard Lean axioms, a right-`Γ`-invariant Hermitian metric `h'` on `G` descends to a
left-`(G ⧸ Γ)`-invariant Hermitian metric on `G ⧸ Γ` if and only if `h'` is left-`G`-invariant.
-/
theorem isLeftInvariant_descendHermitianMetric_iff (h' : HermitianMetric E G)
    (hh' : h'.IsRightSubgroupInvariant Γ) :
    (descendHermitianMetric Γ h' hh').IsLeftInvariant ↔ h'.IsLeftInvariant := by
  rw [← isLeftInvariant_pullbackQuotientHermitianMetric_iff Γ,
    pullbackQuotient_descendHermitianMetric]

/-- Canonical bijection between left-`(G ⧸ Γ)`-invariant Hermitian metrics on `G ⧸ Γ` and
right-`Γ`-invariant, left-`G`-invariant Hermitian metrics on `G`. -/
def leftInvariantHermitianMetricQuotientEquiv :
    {h : HermitianMetric E (G ⧸ Γ) // h.IsLeftInvariant} ≃
      {h' : HermitianMetric E G // h'.IsRightSubgroupInvariant Γ ∧ h'.IsLeftInvariant} where
  toFun h := ⟨pullbackQuotientHermitianMetric Γ h.1,
    isRightSubgroupInvariant_pullbackQuotientHermitianMetric Γ h.1,
    (isLeftInvariant_pullbackQuotientHermitianMetric_iff Γ h.1).mpr h.2⟩
  invFun h' := ⟨descendHermitianMetric Γ h'.1 h'.2.1,
    (isLeftInvariant_descendHermitianMetric_iff Γ h'.1 h'.2.1).mpr h'.2.2⟩
  left_inv h := Subtype.ext (descendHermitianMetric_pullbackQuotient Γ h.1)
  right_inv h' := Subtype.ext (pullbackQuotient_descendHermitianMetric Γ h'.1 h'.2.1)

/-- On a connected complex Lie group `G`, every discrete normal subgroup `Γ` is central, giving a
canonical bijection between left-`(G ⧸ Γ)`-invariant Hermitian metrics on `G ⧸ Γ` and
left-`G`-invariant Hermitian metrics on `G`. -/
def leftInvariantHermitianMetricQuotientEquivOfConnected [ConnectedSpace G] :
    {h : HermitianMetric E (G ⧸ Γ) // h.IsLeftInvariant} ≃
      {h' : HermitianMetric E G // h'.IsLeftInvariant} where
  toFun h := ⟨pullbackQuotientHermitianMetric Γ h.1,
    (isLeftInvariant_pullbackQuotientHermitianMetric_iff Γ h.1).mpr h.2⟩
  invFun h' := ⟨descendHermitianMetric Γ h'.1 (isRightSubgroupInvariant_of_isLeftInvariant Γ h'.2),
    (isLeftInvariant_descendHermitianMetric_iff Γ h'.1 _).mpr h'.2⟩
  left_inv h := Subtype.ext (descendHermitianMetric_pullbackQuotient Γ h.1)
  right_inv h' := Subtype.ext (pullbackQuotient_descendHermitianMetric Γ h'.1 _)

end LeftInvariantQuotient

/-! ### 5. Kähler metric pullback and descent on quotients -/

section KahlerQuotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace E G]
  [LieGroup 𝓘(ℂ, E) ∞ G] (Γ : Subgroup G) [DiscreteTopology Γ]

/-- The fundamental form of `pullbackQuotientHermitianMetric Γ h` equals the smooth differential
form pullback `q_Γ^* (h.fundamentalForm)`. -/
@[simp]
theorem fundamentalForm_pullbackQuotientHermitianMetric (h : HermitianMetric E (G ⧸ Γ)) :
    (pullbackQuotientHermitianMetric Γ h).fundamentalForm =
      TauCeti.SmoothForm.mpullback (QuotientGroup.mk (s := Γ))
        ((Subgroup.isLocalDiffeomorph_quotientMk (I := 𝓘(ℂ, E)) (n := ∞) Γ).restrictScalars
          ℝ).contMDiff h.fundamentalForm := by
  rw [pullbackQuotientHermitianMetric_def, HermitianMetric.fundamentalForm_mpullback]

/-- Bundled exterior derivative naturality `d(q_Γ^* ω) = q_Γ^*(dω)` for the fundamental form of a
Hermitian metric on `G ⧸ Γ`. -/
theorem mextDerivₗ_fundamentalForm_pullbackQuotientHermitianMetric
    (h : HermitianMetric E (G ⧸ Γ)) :
    TauCeti.mextDerivₗ 𝓘(ℝ, E) 2 (pullbackQuotientHermitianMetric Γ h).fundamentalForm =
      TauCeti.SmoothForm.mpullback (QuotientGroup.mk (s := Γ))
        ((Subgroup.isLocalDiffeomorph_quotientMk (I := 𝓘(ℂ, E)) (n := ∞) Γ).restrictScalars
          ℝ).contMDiff (TauCeti.mextDerivₗ 𝓘(ℝ, E) 2 h.fundamentalForm) := by
  rw [fundamentalForm_pullbackQuotientHermitianMetric, TauCeti.SmoothForm.mextDerivₗ_mpullback]

/-- Unbundled manifold exterior derivative naturality `dω̃ = q_Γ^*(dω)` for the fundamental form
of `pullbackQuotientHermitianMetric Γ h`. -/
theorem mextDeriv_fundamentalForm_pullbackQuotientHermitianMetric
    (h : HermitianMetric E (G ⧸ Γ)) :
    TauCeti.mextDeriv (pullbackQuotientHermitianMetric Γ h).fundamentalForm.1 =
      TauCeti.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (QuotientGroup.mk (s := Γ))
        (TauCeti.mextDeriv h.fundamentalForm.1) := by
  have hnat := congrArg Subtype.val
    (mextDerivₗ_fundamentalForm_pullbackQuotientHermitianMetric Γ h)
  simpa only [TauCeti.mextDerivₗ_apply, TauCeti.SmoothForm.coe_mpullback] using hnat

/-- Direct exterior-derivative proof that the pullback `q_Γ^* h` of any Kähler metric `h` on
`G ⧸ Γ` is Kähler on `G`: from `dω = 0` and `ω̃ = q_Γ^* ω` one obtains
`dω̃ = d(q_Γ^* ω) = q_Γ^*(dω) = q_Γ^* 0 = 0`. -/
theorem isKahler_pullbackQuotientHermitianMetric_of_isKahler {h : HermitianMetric E (G ⧸ Γ)}
    (hh : h.IsKahler) : (pullbackQuotientHermitianMetric Γ h).IsKahler := by
  rw [HermitianMetric.isKahler_iff, TauCeti.SmoothForm.isClosed_def,
    mextDeriv_fundamentalForm_pullbackQuotientHermitianMetric]
  have hd0 : TauCeti.mextDeriv h.fundamentalForm.1 = 0 :=
    (TauCeti.SmoothForm.isClosed_def h.fundamentalForm).mp
      ((HermitianMetric.isKahler_iff h).mp hh)
  rw [hd0, TauCeti.mpullback_zero]

/-- Under standard Lean axioms, the pullback `q_Γ^* h` of a Hermitian metric `h` on `G ⧸ Γ` is
Kähler on `G` if and only if `h` is Kähler on `G ⧸ Γ`. -/
theorem isKahler_pullbackQuotientHermitianMetric_iff (h : HermitianMetric E (G ⧸ Γ)) :
    (pullbackQuotientHermitianMetric Γ h).IsKahler ↔ h.IsKahler := by
  rw [HermitianMetric.isKahler_iff_isKahler_fundamentalForm,
    HermitianMetric.isKahler_iff_isKahler_fundamentalForm,
    fundamentalForm_pullbackQuotientHermitianMetric]
  exact IsLocalDiffeomorph.isKahler_mpullback_iff
    (Subgroup.isLocalDiffeomorph_quotientMk (I := 𝓘(ℂ, E)) (n := ∞) Γ)
    QuotientGroup.mk_surjective

/-- Under standard Lean axioms, a right-`Γ`-invariant Hermitian metric `h'` on `G` descends to a
Kähler metric on `G ⧸ Γ` if and only if `h'` is Kähler on `G`. -/
theorem isKahler_descendHermitianMetric_iff (h' : HermitianMetric E G)
    (hh' : h'.IsRightSubgroupInvariant Γ) :
    (descendHermitianMetric Γ h' hh').IsKahler ↔ h'.IsKahler := by
  rw [← isKahler_pullbackQuotientHermitianMetric_iff Γ,
    pullbackQuotient_descendHermitianMetric]

/-- Canonical bijection between Kähler metrics on `G ⧸ Γ` and right-`Γ`-invariant Kähler metrics
on `G`. -/
def kahlerMetricQuotientEquiv :
    {h : HermitianMetric E (G ⧸ Γ) // h.IsKahler} ≃
      {h' : HermitianMetric E G // h'.IsRightSubgroupInvariant Γ ∧ h'.IsKahler} where
  toFun h := ⟨pullbackQuotientHermitianMetric Γ h.1,
    isRightSubgroupInvariant_pullbackQuotientHermitianMetric Γ h.1,
    (isKahler_pullbackQuotientHermitianMetric_iff Γ h.1).mpr h.2⟩
  invFun h' := ⟨descendHermitianMetric Γ h'.1 h'.2.1,
    (isKahler_descendHermitianMetric_iff Γ h'.1 h'.2.1).mpr h'.2.2⟩
  left_inv h := Subtype.ext (descendHermitianMetric_pullbackQuotient Γ h.1)
  right_inv h' := Subtype.ext (pullbackQuotient_descendHermitianMetric Γ h'.1 h'.2.1)

/-- Under standard Lean axioms, for any discrete normal subgroup `Γ` of a complex Lie group `G`,
a Hermitian metric `h` on `G ⧸ Γ` is left-`(G ⧸ Γ)`-invariant and Kähler if and only if its
pullback `q_Γ^* h` on `G` is left-`G`-invariant and Kähler. -/
theorem isLeftInvariant_and_isKahler_pullbackQuotientHermitianMetric_iff [Γ.Normal]
    (h : HermitianMetric E (G ⧸ Γ)) :
    ((pullbackQuotientHermitianMetric Γ h).IsLeftInvariant ∧
        (pullbackQuotientHermitianMetric Γ h).IsKahler) ↔
      (h.IsLeftInvariant ∧ h.IsKahler) := by
  rw [isLeftInvariant_pullbackQuotientHermitianMetric_iff,
    isKahler_pullbackQuotientHermitianMetric_iff]

/-- Canonical bijection between left-`(G ⧸ Γ)`-invariant Kähler metrics on `G ⧸ Γ` and
right-`Γ`-invariant, left-`G`-invariant Kähler metrics on `G`. -/
def leftInvariantKahlerMetricQuotientEquiv [Γ.Normal] :
    {h : HermitianMetric E (G ⧸ Γ) // h.IsLeftInvariant ∧ h.IsKahler} ≃
      {h' : HermitianMetric E G //
        h'.IsRightSubgroupInvariant Γ ∧ h'.IsLeftInvariant ∧ h'.IsKahler} where
  toFun h := ⟨pullbackQuotientHermitianMetric Γ h.1,
    isRightSubgroupInvariant_pullbackQuotientHermitianMetric Γ h.1,
    (isLeftInvariant_pullbackQuotientHermitianMetric_iff Γ h.1).mpr h.2.1,
    (isKahler_pullbackQuotientHermitianMetric_iff Γ h.1).mpr h.2.2⟩
  invFun h' := ⟨descendHermitianMetric Γ h'.1 h'.2.1,
    (isLeftInvariant_descendHermitianMetric_iff Γ h'.1 h'.2.1).mpr h'.2.2.1,
    (isKahler_descendHermitianMetric_iff Γ h'.1 h'.2.1).mpr h'.2.2.2⟩
  left_inv h := Subtype.ext (descendHermitianMetric_pullbackQuotient Γ h.1)
  right_inv h' := Subtype.ext (pullbackQuotient_descendHermitianMetric Γ h'.1 h'.2.1)

/-- On a connected complex Lie group `G`, every discrete normal subgroup `Γ` is central, giving a
canonical bijection between left-`(G ⧸ Γ)`-invariant Kähler metrics on `G ⧸ Γ` and
left-`G`-invariant Kähler metrics on `G`. -/
def leftInvariantKahlerMetricQuotientEquivOfConnected [ConnectedSpace G] [Γ.Normal] :
    {h : HermitianMetric E (G ⧸ Γ) // h.IsLeftInvariant ∧ h.IsKahler} ≃
      {h' : HermitianMetric E G // h'.IsLeftInvariant ∧ h'.IsKahler} where
  toFun h := ⟨pullbackQuotientHermitianMetric Γ h.1,
    (isLeftInvariant_pullbackQuotientHermitianMetric_iff Γ h.1).mpr h.2.1,
    (isKahler_pullbackQuotientHermitianMetric_iff Γ h.1).mpr h.2.2⟩
  invFun h' := ⟨descendHermitianMetric Γ h'.1
      (isRightSubgroupInvariant_of_isLeftInvariant Γ h'.2.1),
    (isLeftInvariant_descendHermitianMetric_iff Γ h'.1 _).mpr h'.2.1,
    (isKahler_descendHermitianMetric_iff Γ h'.1 _).mpr h'.2.2⟩
  left_inv h := Subtype.ext (descendHermitianMetric_pullbackQuotient Γ h.1)
  right_inv h' := Subtype.ext (pullbackQuotient_descendHermitianMetric Γ h'.1 _)

end KahlerQuotient

end Papers.arxiv_2308_09203

end
