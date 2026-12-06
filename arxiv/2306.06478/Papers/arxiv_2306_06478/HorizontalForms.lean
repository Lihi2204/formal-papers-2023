module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrique Macías-Virgós, Reihaneh Mehrabi,
   "Relative De Rham cohomology in diffeological spaces", arXiv:2306.06478,
   https://arxiv.org/abs/2306.06478. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Diffeology.ExteriorProduct
public import Papers.arxiv_2306_06478.Join

/-!
# Horizontal Differential Forms, Generating Families, and Mayer-Vietoris

This module formalizes horizontal differential forms, generating-family descent and cohomology,
and the horizontal Mayer-Vietoris exact sequence from Enrique Macías-Virgós and Reihaneh Mehrabi,
*Relative De Rham cohomology in diffeological spaces* (`arXiv:2306.06478v1`, Sections 8.1, 9, and
10):

1. **Horizontal forms and cohomology (Section 8.1)**: `α`-horizontal differential forms
   (`IsHorizontalForm`, `horizForms`), closure under pullback (`horizPullback`), exterior
   differentiation (`horizExtDeriv`), degree transport (`horizCastDeg`), and exterior product
   (`horizWedge`), horizontal cohomology (`HorizCohomology`, `horizPullbackCohom`,
   `horizToFullCohom`, `horizCohomEquivOfInjective`), pullback along compositions (Lemma `EASY`,
   `horizPullbackComp`), and subduction isomorphisms (Theorem `INJECT`, Corollary `ISOM`,
   `subductionHorizLinearEquiv`, `subductionHorizCohomEquiv`).
2. **Cohomology and generating families (Section 9)**: coproduct form equivalences
   (`sigmaFormLinearEquiv`, Corollary `DISJ` `sumFormLinearEquiv`), vanishing on generating
   families (Lemma `ZERO`), repaired pairwise gluing (Lemma `BUILD`,
   `existsUnique_of_isGeneratingFamily_pairwise`), and repaired generating-family cohomology
   isomorphisms (`generatingFamilyHorizCohomEquiv`, `generatingFamilyCohomEquivOfInjective`, and
   iterated binary join counterparts for Theorem `GENER-COHOM`).
3. **Horizontal Mayer-Vietoris sequence (Section 10)**: complex morphisms `mvJ` and `mvPi`,
   injectivity of `mvJ`, exactness `range mvJ = ker mvPi` (Proposition `SURJECT`), and the
   right-exactness predicate `HasMayerVietorisSurj`.

## Main declarations

* `Papers.arxiv_2306_06478.IsHorizontalForm`, `Papers.arxiv_2306_06478.horizForms`,
  `Papers.arxiv_2306_06478.horizPullback`, `Papers.arxiv_2306_06478.horizExtDeriv`,
  `Papers.arxiv_2306_06478.horizWedge`, `Papers.arxiv_2306_06478.HorizCohomology`,
  `Papers.arxiv_2306_06478.horizPullbackCohom`, `Papers.arxiv_2306_06478.horizToFullCohom`,
  `Papers.arxiv_2306_06478.horizCohomEquivOfInjective`.
* `Papers.arxiv_2306_06478.horizPullbackComp`,
  `Papers.arxiv_2306_06478.horizPullback_injective_of_isSubduction`,
  `Papers.arxiv_2306_06478.subductionHorizLinearEquiv`,
  `Papers.arxiv_2306_06478.subductionHorizCohomEquiv`.
* `Papers.arxiv_2306_06478.sigmaFormLinearEquiv`, `Papers.arxiv_2306_06478.sumFormLinearEquiv`,
  `Papers.arxiv_2306_06478.eq_zero_of_pullback_eq_zero_of_isGeneratingFamily`,
  `Papers.arxiv_2306_06478.existsUnique_of_isGeneratingFamily_pairwise`,
  `Papers.arxiv_2306_06478.existsUnique_of_isGeneratingFamily_pullback`,
  `Papers.arxiv_2306_06478.generatingFamilyHorizCohomEquiv`,
  `Papers.arxiv_2306_06478.generatingFamilyCohomEquivOfInjective`,
  `Papers.arxiv_2306_06478.generatingFamilyIterHorizCohomEquiv`,
  `Papers.arxiv_2306_06478.generatingFamilyIterCohomEquivOfInjective`.
* `Papers.arxiv_2306_06478.mvJ`, `Papers.arxiv_2306_06478.mvPi`,
  `Papers.arxiv_2306_06478.mvJ_injective`, `Papers.arxiv_2306_06478.mv_exact`,
  `Papers.arxiv_2306_06478.HasMayerVietorisSurj`.

## Source correspondence

* `arXiv:2306.06478v1` (`main.tex`):
  Section 8.1, Section 9, Section 10.

## Formalization Notes

Lemma `BUILD` (`main.tex:476-478`) requires $\alpha_j$-horizontality ($i = j$ self-pullbacks) and
pairwise pullback compatibility rather than only agreement on the $n$-ary total fiber product; and
the unlabelled join lemma (`main.tex:496-501`) and `GENER-COHOM` (`main.tex:508-511`) require plot
injectivity for full De Rham cohomology (while holding unconditionally for horizontal cohomology).
See `Papers/arxiv_2306_06478/README.md` (`## Formalization Notes`, §1–§2) and
`ErrataCounterexamples.lean`.
-/

public section

noncomputable section

open Function Set Diffeology TauCeti.Diffeology
open scoped Topology Diffeology

namespace Papers.arxiv_2306_06478

/-! ### Private plot-smoothness and local reparametrization helpers -/

private lemma isPlot_to_dSmooth {U : Type*} [DiffeologicalSpace U] {m : ℕ}
    {h : EuclideanSpace ℝ (Fin m) → U} (hh : IsPlot h) : DSmooth h :=
  fun _ _ hq ↦ isPlot_reparam hh hq.contDiff

private lemma pullback_congr {k : ℕ} {A B : Type*} [DiffeologicalSpace A] [DiffeologicalSpace B]
    {f g : A → B} (hf : DSmooth f) (hg : DSmooth g) (hfg : f = g)
    (ω : RealDifferentialForm k B) :
    DifferentialForm.pullback hf ω = DifferentialForm.pullback hg ω := by
  subst hfg; rfl

private lemma evalPlot_eq_at_of_comp_univBall_eq {k m : ℕ} {B : Type*} [DiffeologicalSpace B]
    (ω : RealDifferentialForm k B) {p₁ p₂ : EuclideanSpace ℝ (Fin m) → B}
    (hp₁ : IsPlot p₁) (hp₂ : IsPlot p₂) {z : EuclideanSpace ℝ (Fin m)} {r : ℝ} (hr : 0 < r)
    (h : ω.evalPlot (p₁ ∘ OpenPartialHomeomorph.univBall z r)
          (isPlot_reparam hp₁ OpenPartialHomeomorph.contDiff_univBall) =
        ω.evalPlot (p₂ ∘ OpenPartialHomeomorph.univBall z r)
          (isPlot_reparam hp₂ OpenPartialHomeomorph.contDiff_univBall)) :
    ω.evalPlot p₁ hp₁ z = ω.evalPlot p₂ hp₂ z := by
  let φ := OpenPartialHomeomorph.univBall z r
  have hz : z ∈ Metric.ball z r := Metric.mem_ball_self hr
  have hzt : z ∈ φ.target := (OpenPartialHomeomorph.univBall_target z hr).symm ▸ hz
  have hright : φ (φ.symm z) = z := φ.right_inv hzt
  have hφ_diff : DifferentiableAt ℝ φ (φ.symm z) :=
    (OpenPartialHomeomorph.contDiff_univBall (n := 1)).differentiable (by simp) (φ.symm z)
  have hsymm_diff : DifferentiableAt ℝ φ.symm z :=
    ((OpenPartialHomeomorph.contDiffOn_univBall_symm (c := z) (r := r) (n := 1)).contDiffAt
      (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  have hcomp : (φ ∘ φ.symm) =ᶠ[𝓝 z] id := by
    filter_upwards [φ.open_target.mem_nhds hzt] with y hy; exact φ.right_inv hy
  have hfderiv : (fderiv ℝ φ (φ.symm z)).comp (fderiv ℝ φ.symm z) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by
    rw [← fderiv_comp z hφ_diff hsymm_diff, hcomp.fderiv_eq, fderiv_id]
  have hrec : ∀ (p : EuclideanSpace ℝ (Fin m) → B) (hp : IsPlot p),
      (ω.evalPlot (p ∘ φ) (isPlot_reparam hp OpenPartialHomeomorph.contDiff_univBall)
        (φ.symm z)).compContinuousLinearMap (fderiv ℝ φ.symm z) = ω.evalPlot p hp z := by
    intro p hp
    rw [ω.evalPlot_reparam p hp φ OpenPartialHomeomorph.contDiff_univBall (φ.symm z),
      ContinuousAlternatingMap.compContinuousLinearMap_compContinuousLinearMap, hright, hfderiv]
    rfl
  rw [← hrec p₁ hp₁, ← hrec p₂ hp₂, congrFun h (φ.symm z)]

/-! ### 1. Horizontal differential forms and horizontal cohomology (Section 8.1) -/

section HorizontalForms

variable {U X : Type*} [DiffeologicalSpace U]

/-- A real differential `k`-form `θ` on `U` is `α`-horizontal (Definition `VERTEQ`) if it agrees
on all pairs of plots `h, h' : 𝔼ᵐ → U` satisfying `α ∘ h = α ∘ h'`. -/
@[expose] def IsHorizontalForm {k : ℕ} (α : U → X) (θ : RealDifferentialForm k U) : Prop :=
  ∀ {m : ℕ} (h h' : EuclideanSpace ℝ (Fin m) → U) (hh : IsPlot h) (hh' : IsPlot h'),
    α ∘ h = α ∘ h' → θ.evalPlot h hh = θ.evalPlot h' hh'

/-- If `θ` is `α`-horizontal, then `h* θ = (h')* θ` for all smooth maps `h, h' : V → U` from any
diffeological space `V` satisfying `α ∘ h = α ∘ h'`. -/
theorem IsHorizontalForm.pullback_eq {k : ℕ} {α : U → X} {θ : RealDifferentialForm k U}
    (hθ : IsHorizontalForm α θ) {V : Type*} [DiffeologicalSpace V]
    {h h' : V → U} (hh : DSmooth h) (hh' : DSmooth h') (heq : α ∘ h = α ∘ h') :
    DifferentialForm.pullback hh θ = DifferentialForm.pullback hh' θ := by
  ext m p hp z v
  simp only [DifferentialForm.pullback_evalPlot]
  have hcomp : α ∘ (h ∘ p) = α ∘ (h' ∘ p) := by
    rw [← Function.comp_assoc, heq, Function.comp_assoc]
  exact congrArg (fun f ↦ f v)
    (congrFun (hθ (h ∘ p) (h' ∘ p) (hp.dSmooth_comp hh) (hp.dSmooth_comp hh') hcomp) z)

/-- Equivalence between plotwise `α`-horizontality and pullback invariance along Euclidean plots
`h, h' : 𝔼ᵐ → U`. -/
theorem isHorizontalForm_iff_pullback_euclidean {k : ℕ} {α : U → X}
    {θ : RealDifferentialForm k U} :
    IsHorizontalForm α θ ↔
      ∀ {m : ℕ} (h h' : EuclideanSpace ℝ (Fin m) → U) (hh : DSmooth h) (hh' : DSmooth h'),
        α ∘ h = α ∘ h' →
          DifferentialForm.pullback hh θ = DifferentialForm.pullback hh' θ := by
  refine ⟨fun hθ _ _ _ hh hh' heq ↦ hθ.pullback_eq hh hh' heq, fun h m p p' hp hp' heq ↦ ?_⟩
  have hpb := h p p' (isPlot_to_dSmooth hp) (isPlot_to_dSmooth hp') heq
  simpa only [DifferentialForm.pullback_evalPlot, Function.comp_id] using
    congrArg (fun η : RealDifferentialForm k _ ↦ η.evalPlot id isPlot_id) hpb

/-- The `ℝ`-submodule `Ω^k(α) ⊆ Ω^k(U)` of `α`-horizontal differential `k`-forms on `U`. -/
@[expose] def horizForms (k : ℕ) (α : U → X) : Submodule ℝ (RealDifferentialForm k U) where
  carrier := {θ | IsHorizontalForm α θ}
  zero_mem' _ _ _ _ _ := rfl
  add_mem' h₁ h₂ _ h h' hh hh' heq := by
    simp only [DifferentialForm.add_evalPlot, h₁ h h' hh hh' heq, h₂ h h' hh hh' heq]
  smul_mem' c _ h _ h₁ h₂ hh₁ hh₂ heq := by
    simp only [DifferentialForm.smul_evalPlot, h h₁ h₂ hh₁ hh₂ heq]

/-- Membership in `horizForms k α` is equivalent to `IsHorizontalForm α`. -/
@[simp, grind =]
theorem mem_horizForms_iff {k : ℕ} {α : U → X} {θ : RealDifferentialForm k U} :
    θ ∈ horizForms k α ↔ IsHorizontalForm α θ :=
  Iff.rfl

/-- A form `θ ∈ Ω^k(U)` is `α`-horizontal iff its two pullbacks to `Pullback α α` coincide. -/
theorem mem_horizForms_iff_pullback_self {k : ℕ} {α : U → X} {θ : RealDifferentialForm k U} :
    θ ∈ horizForms k α ↔
      DifferentialForm.pullback (dSmooth_pbFst (α := α) (β := α)) θ =
        DifferentialForm.pullback (dSmooth_pbSnd (α := α) (β := α)) θ := by
  refine ⟨fun hθ ↦ hθ.pullback_eq dSmooth_pbFst dSmooth_pbSnd
    (pbMap_eq_left.symm.trans pbMap_eq_right), fun hpb m h h' hh hh' heq ↦ ?_⟩
  let q : EuclideanSpace ℝ (Fin m) → Pullback α α := pullbackMk h h' (fun z ↦ congrFun heq z)
  have hq : IsPlot q :=
    dSmooth_pullbackMk (isPlot_to_dSmooth hh) (isPlot_to_dSmooth hh') (fun z ↦ congrFun heq z)
      m id isPlot_id
  have h1 := congrArg (fun η : RealDifferentialForm k (Pullback α α) ↦ η.evalPlot q hq) hpb
  simp only [DifferentialForm.pullback_evalPlot] at h1
  rwa [θ.evalPlot_congr (hp₂ := hh) (show pbFst α α ∘ q = h from rfl),
    θ.evalPlot_congr (hp₂ := hh') (show pbSnd α α ∘ q = h' from rfl)] at h1

/-- The exterior derivative preserves `α`-horizontal forms (`main.tex:394-396`). -/
theorem extDeriv_mem_horizForms {k : ℕ} {α : U → X} {θ : RealDifferentialForm k U}
    (hθ : θ ∈ horizForms k α) :
    DifferentialForm.extDeriv θ ∈ horizForms (k + 1) α := fun h h' hh hh' heq ↦ by
  simp only [DifferentialForm.extDeriv_evalPlot, hθ h h' hh hh' heq]

/-- The exterior derivative `d : Ω^k(α) →ₗ[ℝ] Ω^{k+1}(α)` on `α`-horizontal forms. -/
@[expose] def horizExtDeriv (k : ℕ) (α : U → X) : horizForms k α →ₗ[ℝ] horizForms (k + 1) α :=
  LinearMap.codRestrict (horizForms (k + 1) α)
    (DifferentialForm.extDeriv.comp (horizForms k α).subtype)
    fun θ ↦ extDeriv_mem_horizForms θ.2

/-- Underlying form of `horizExtDeriv k α θ` is `DifferentialForm.extDeriv θ.1`. -/
@[simp]
theorem horizExtDeriv_coe (k : ℕ) (α : U → X) (θ : horizForms k α) :
    (horizExtDeriv k α θ : RealDifferentialForm (k + 1) U) = DifferentialForm.extDeriv θ.1 :=
  rfl

/-- Nilpotency of the horizontal exterior derivative: `d (d θ) = 0`. -/
@[simp]
theorem horizExtDeriv_horizExtDeriv (k : ℕ) (α : U → X) (θ : horizForms k α) :
    horizExtDeriv (k + 1) α (horizExtDeriv k α θ) = 0 :=
  Subtype.ext (DifferentialForm.extDeriv_extDeriv θ.1)

/-- Operator form of nilpotency for `horizExtDeriv`: `d ∘ d = 0`. -/
@[simp]
theorem horizExtDeriv_comp_horizExtDeriv (k : ℕ) (α : U → X) :
    (horizExtDeriv (k + 1) α).comp (horizExtDeriv k α) = 0 := by
  ext θ : 1; exact horizExtDeriv_horizExtDeriv k α θ

/-- Degree transport preserves membership in `horizForms`. -/
theorem castDeg_mem_horizForms {k l : ℕ} (h : k = l) {α : U → X}
    {θ : RealDifferentialForm k U} :
    DifferentialForm.castDeg h θ ∈ horizForms l α ↔ θ ∈ horizForms k α := by
  subst h; exact Iff.rfl

/-- Canonical degree transport `Ω^k(α) ≃ₗ[ℝ] Ω^l(α)` along `h : k = l`. -/
@[expose] def horizCastDeg {k l : ℕ} (h : k = l) (α : U → X) :
    horizForms k α ≃ₗ[ℝ] horizForms l α :=
  h ▸ LinearEquiv.refl ℝ (horizForms k α)

/-- Underlying form of `horizCastDeg h α θ` is `DifferentialForm.castDeg h θ.1`. -/
@[simp]
theorem horizCastDeg_coe {k l : ℕ} (h : k = l) (α : U → X) (θ : horizForms k α) :
    (horizCastDeg h α θ : RealDifferentialForm l U) = DifferentialForm.castDeg h θ.1 := by
  subst h; rfl

/-- Degree transport on horizontal forms along `rfl` is the identity. -/
@[simp]
theorem horizCastDeg_refl (k : ℕ) (α : U → X) :
    horizCastDeg (rfl : k = k) α = LinearEquiv.refl ℝ (horizForms k α) :=
  rfl

/-- The inverse of `horizCastDeg h α` is `horizCastDeg h.symm α`. -/
@[simp]
theorem horizCastDeg_symm {k l : ℕ} (h : k = l) (α : U → X) :
    (horizCastDeg h α).symm = horizCastDeg h.symm α := by
  subst h; rfl

/-- Composition of degree transports on horizontal forms. -/
@[simp]
theorem horizCastDeg_trans {k l m : ℕ} (h₁ : k = l) (h₂ : l = m) (α : U → X) :
    (horizCastDeg h₁ α).trans (horizCastDeg h₂ α) = horizCastDeg (h₁.trans h₂) α := by
  subst h₁ h₂; rfl

/-- Applying `horizCastDeg h₂` after `horizCastDeg h₁`. -/
@[simp]
theorem horizCastDeg_horizCastDeg {k l m : ℕ} (h₁ : k = l) (h₂ : l = m) (α : U → X)
    (θ : horizForms k α) :
    horizCastDeg h₂ α (horizCastDeg h₁ α θ) = horizCastDeg (h₁.trans h₂) α θ := by
  subst h₁ h₂; rfl

/-- The horizontal exterior derivative commutes with degree transport. -/
theorem horizExtDeriv_horizCastDeg {k l : ℕ} (h : k = l) (α : U → X) (θ : horizForms k α) :
    horizExtDeriv l α (horizCastDeg h α θ) =
      horizCastDeg (congrArg (· + 1) h) α (horizExtDeriv k α θ) := by
  subst h; rfl

/-- The unit `0`-form `DifferentialForm.one U` is `α`-horizontal. -/
theorem one_mem_horizForms (α : U → X) : DifferentialForm.one U ∈ horizForms 0 α :=
  fun _ _ _ _ _ ↦ rfl

/-- The unit `α`-horizontal `0`-form `1 ∈ Ω^0(α)`. -/
@[expose] def horizOne (α : U → X) : horizForms 0 α :=
  ⟨DifferentialForm.one U, one_mem_horizForms α⟩

/-- Underlying form of `horizOne α` is `DifferentialForm.one U`. -/
@[simp]
theorem horizOne_coe (α : U → X) :
    (horizOne α : RealDifferentialForm 0 U) = DifferentialForm.one U :=
  rfl

/-- The exterior product of two `α`-horizontal forms is `α`-horizontal. -/
theorem wedge_mem_horizForms {r s : ℕ} {α : U → X}
    {θ : RealDifferentialForm r U} {τ : RealDifferentialForm s U}
    (hθ : θ ∈ horizForms r α) (hτ : τ ∈ horizForms s α) :
    DifferentialForm.wedge θ τ ∈ horizForms (r + s) α := fun h h' hh hh' heq ↦ by
  ext z v; simp only [DifferentialForm.wedge_evalPlot]
  rw [hθ h h' hh hh' heq, hτ h h' hh hh' heq]

/-- The exterior product `Ω^r(α) →ₗ[ℝ] Ω^s(α) →ₗ[ℝ] Ω^{r+s}(α)` on `α`-horizontal forms. -/
@[expose] def horizWedge (r s : ℕ) (α : U → X) :
    horizForms r α →ₗ[ℝ] horizForms s α →ₗ[ℝ] horizForms (r + s) α where
  toFun θ :=
    LinearMap.codRestrict (horizForms (r + s) α)
      ((DifferentialForm.wedge θ.1).comp (horizForms s α).subtype)
      fun τ ↦ wedge_mem_horizForms θ.2 τ.2
  map_add' θ₁ θ₂ := by
    ext τ : 1; apply Subtype.ext
    change DifferentialForm.wedge (θ₁.1 + θ₂.1) τ.1 =
      DifferentialForm.wedge θ₁.1 τ.1 + DifferentialForm.wedge θ₂.1 τ.1
    rw [map_add, LinearMap.add_apply]
  map_smul' c θ := by
    ext τ : 1; apply Subtype.ext
    change DifferentialForm.wedge (c • θ.1) τ.1 = c • DifferentialForm.wedge θ.1 τ.1
    rw [map_smul, LinearMap.smul_apply]

/-- Underlying form of `horizWedge r s α θ τ` is `DifferentialForm.wedge θ.1 τ.1`. -/
@[simp]
theorem horizWedge_coe (r s : ℕ) (α : U → X) (θ : horizForms r α) (τ : horizForms s α) :
    (horizWedge r s α θ τ : RealDifferentialForm (r + s) U) =
      DifferentialForm.wedge θ.1 τ.1 :=
  rfl

/-- Graded Leibniz rule for the horizontal exterior product. -/
theorem horizExtDeriv_horizWedge {r s : ℕ} (α : U → X)
    (θ : horizForms r α) (τ : horizForms s α) :
    horizExtDeriv (r + s) α (horizWedge r s α θ τ) =
      horizCastDeg (show r + 1 + s = r + s + 1 by omega) α
        (horizWedge (r + 1) s α (horizExtDeriv r α θ) τ) +
      (-1 : ℝ) ^ r •
        horizCastDeg (show r + (s + 1) = r + s + 1 by omega) α
          (horizWedge r (s + 1) α θ (horizExtDeriv s α τ)) :=
  Subtype.ext <| by
    simpa only [horizExtDeriv_coe, horizWedge_coe, Submodule.coe_add, SetLike.val_smul,
      horizCastDeg_coe] using DifferentialForm.extDeriv_wedge θ.1 τ.1

/-- Graded commutativity of the horizontal exterior product. -/
theorem horizWedge_comm {r s : ℕ} (α : U → X) (θ : horizForms r α) (τ : horizForms s α) :
    horizWedge r s α θ τ =
      (-1 : ℝ) ^ (r * s) • horizCastDeg (Nat.add_comm s r) α (horizWedge s r α τ θ) :=
  Subtype.ext <| by
    simpa only [horizWedge_coe, SetLike.val_smul, horizCastDeg_coe] using
      DifferentialForm.wedge_comm θ.1 τ.1

/-- Associativity of the horizontal exterior product. -/
theorem horizWedge_assoc {r s t : ℕ} (α : U → X) (θ : horizForms r α) (τ : horizForms s α)
    (η : horizForms t α) :
    horizWedge (r + s) t α (horizWedge r s α θ τ) η =
      horizCastDeg (Nat.add_assoc r s t).symm α
        (horizWedge r (s + t) α θ (horizWedge s t α τ η)) :=
  Subtype.ext <| by
    simpa only [horizWedge_coe, horizCastDeg_coe] using DifferentialForm.wedge_assoc θ.1 τ.1 η.1

/-- Right unit law for `horizWedge`. -/
@[simp]
theorem horizWedge_one_right {r : ℕ} (α : U → X) (θ : horizForms r α) :
    horizWedge r 0 α θ (horizOne α) = θ :=
  Subtype.ext (DifferentialForm.wedge_one_right θ.1)

/-- Left unit law for `horizWedge`. -/
@[simp]
theorem horizWedge_one_left {r : ℕ} (α : U → X) (θ : horizForms r α) :
    horizWedge 0 r α (horizOne α) θ = horizCastDeg (Nat.zero_add r).symm α θ :=
  Subtype.ext <| by
    simpa only [horizWedge_coe, horizOne_coe, horizCastDeg_coe] using
      DifferentialForm.wedge_one_left θ.1

/-- Pullback along a smooth map `α : U → X` lands in `horizForms k α`. -/
theorem pullback_mem_horizForms {k : ℕ} [DiffeologicalSpace X] {α : U → X} (hα : DSmooth α)
    (ω : RealDifferentialForm k X) :
    DifferentialForm.pullback hα ω ∈ horizForms k α := fun h h' hh hh' heq ↦ by
  simp only [DifferentialForm.pullback_evalPlot]; exact ω.evalPlot_congr heq

/-- Corestricted pullback `α* : Ω^k(X) →ₗ[ℝ] Ω^k(α)` landing in `α`-horizontal forms. -/
@[expose] def horizPullback (k : ℕ) [DiffeologicalSpace X] (α : U → X) (hα : DSmooth α) :
    RealDifferentialForm k X →ₗ[ℝ] horizForms k α :=
  LinearMap.codRestrict (horizForms k α) (DifferentialForm.pullback hα)
    (pullback_mem_horizForms hα)

/-- Underlying form of `horizPullback k α hα ω` is `DifferentialForm.pullback hα ω`. -/
@[simp]
theorem horizPullback_coe (k : ℕ) [DiffeologicalSpace X] (α : U → X) (hα : DSmooth α)
    (ω : RealDifferentialForm k X) :
    (horizPullback k α hα ω : RealDifferentialForm k U) = DifferentialForm.pullback hα ω :=
  rfl

/-- `horizPullback` commutes with exterior differentiation. -/
theorem horizPullback_extDeriv (k : ℕ) [DiffeologicalSpace X] (α : U → X) (hα : DSmooth α)
    (ω : RealDifferentialForm k X) :
    horizPullback (k + 1) α hα (DifferentialForm.extDeriv ω) =
      horizExtDeriv k α (horizPullback k α hα ω) :=
  Subtype.ext (DifferentialForm.pullback_extDeriv hα ω)

/-- `horizPullback` commutes with degree transport. -/
theorem horizPullback_castDeg {k l : ℕ} (h : k = l) [DiffeologicalSpace X] (α : U → X)
    (hα : DSmooth α) (ω : RealDifferentialForm k X) :
    horizPullback l α hα (DifferentialForm.castDeg h ω) =
      horizCastDeg h α (horizPullback k α hα ω) := by
  subst h; rfl

/-- `horizPullback` preserves the exterior product. -/
theorem horizPullback_wedge {r s : ℕ} [DiffeologicalSpace X] (α : U → X) (hα : DSmooth α)
    (ω₁ : RealDifferentialForm r X) (ω₂ : RealDifferentialForm s X) :
    horizPullback (r + s) α hα (DifferentialForm.wedge ω₁ ω₂) =
      horizWedge r s α (horizPullback r α hα ω₁) (horizPullback s α hα ω₂) :=
  Subtype.ext (DifferentialForm.pullback_wedge hα ω₁ ω₂)

/-- `horizPullback` sends `DifferentialForm.one X` to `horizOne α`. -/
@[simp]
theorem horizPullback_one [DiffeologicalSpace X] (α : U → X) (hα : DSmooth α) :
    horizPullback 0 α hα (DifferentialForm.one X) = horizOne α :=
  rfl

/-! #### Horizontal closed forms, exact forms, and horizontal De Rham cohomology -/

/-- The submodule of closed `α`-horizontal `k`-forms `ker (horizExtDeriv k α)`. -/
@[expose] def horizClosedForms (k : ℕ) (α : U → X) : Submodule ℝ (horizForms k α) :=
  LinearMap.ker (horizExtDeriv k α)

/-- A horizontal `k`-form is closed iff its horizontal exterior derivative vanishes. -/
@[simp, grind =]
theorem mem_horizClosedForms_iff {k : ℕ} {α : U → X} {θ : horizForms k α} :
    θ ∈ horizClosedForms k α ↔ horizExtDeriv k α θ = 0 :=
  Iff.rfl

/-- A horizontal `k`-form is closed iff its underlying form is closed in `Ω^k(U)`. -/
theorem mem_horizClosedForms_iff_coe {k : ℕ} {α : U → X} {θ : horizForms k α} :
    θ ∈ horizClosedForms k α ↔ θ.1 ∈ DifferentialForm.closedForms k U ℝ :=
  Subtype.ext_iff

/-- The submodule of exact `α`-horizontal `k`-forms: `⊥` in degree `0` and
`LinearMap.range (horizExtDeriv k α)` in degree `k + 1`. -/
@[expose] def horizExactForms : (k : ℕ) → (α : U → X) → Submodule ℝ (horizForms k α)
  | 0, _ => ⊥
  | k + 1, α => LinearMap.range (horizExtDeriv k α)

/-- In degree `0`, the exact horizontal forms are `⊥`. -/
theorem horizExactForms_zero (α : U → X) : horizExactForms 0 α = ⊥ := rfl

/-- In degree `k + 1`, the exact horizontal forms are the range of `horizExtDeriv k α`. -/
theorem horizExactForms_succ (k : ℕ) (α : U → X) :
    horizExactForms (k + 1) α = LinearMap.range (horizExtDeriv k α) := rfl

/-- A horizontal `0`-form is exact iff it is `0`. -/
@[simp, grind =]
theorem mem_horizExactForms_zero_iff {α : U → X} {θ : horizForms 0 α} :
    θ ∈ horizExactForms 0 α ↔ θ = 0 :=
  Submodule.mem_bot ℝ

/-- A horizontal `(k + 1)`-form is exact iff it equals `horizExtDeriv k α η` for some `η`. -/
@[simp, grind =]
theorem mem_horizExactForms_succ_iff {k : ℕ} {α : U → X} {θ : horizForms (k + 1) α} :
    θ ∈ horizExactForms (k + 1) α ↔ ∃ η : horizForms k α, horizExtDeriv k α η = θ :=
  LinearMap.mem_range

/-- Every exact horizontal form is closed. -/
theorem horizExactForms_le_closedForms (k : ℕ) (α : U → X) :
    horizExactForms k α ≤ horizClosedForms k α := by
  cases k with
  | zero => exact bot_le
  | succ k => rintro _ ⟨η, rfl⟩; exact horizExtDeriv_horizExtDeriv k α η

/-- Degree transport preserves `horizClosedForms`. -/
theorem horizCastDeg_mem_closedForms {k l : ℕ} (h : k = l) {α : U → X} {θ : horizForms k α} :
    horizCastDeg h α θ ∈ horizClosedForms l α ↔ θ ∈ horizClosedForms k α := by
  subst h; exact Iff.rfl

/-- Degree transport preserves `horizExactForms`. -/
@[simp]
theorem horizCastDeg_mem_exactForms {k l : ℕ} (h : k = l) {α : U → X} {θ : horizForms k α} :
    horizCastDeg h α θ ∈ horizExactForms l α ↔ θ ∈ horizExactForms k α := by
  subst h; exact Iff.rfl

/-- The `k`-th horizontal De Rham cohomology `H^k(α) = Z^k(α) / B^k(α)` of `α : U → X`. -/
@[expose] def HorizCohomology (k : ℕ) (α : U → X) : Type _ :=
  horizClosedForms k α ⧸ (horizExactForms k α).comap (horizClosedForms k α).subtype

/-- Additive commutative group structure on `HorizCohomology k α`. -/
instance instAddCommGroupHorizCohomology (k : ℕ) (α : U → X) :
    AddCommGroup (HorizCohomology k α) :=
  inferInstanceAs
    (AddCommGroup (horizClosedForms k α ⧸
      (horizExactForms k α).comap (horizClosedForms k α).subtype))

/-- Real vector space structure on `HorizCohomology k α`. -/
instance instModuleHorizCohomology (k : ℕ) (α : U → X) :
    Module ℝ (HorizCohomology k α) :=
  inferInstanceAs
    (Module ℝ (horizClosedForms k α ⧸
      (horizExactForms k α).comap (horizClosedForms k α).subtype))

/-- Quotient projection sending a closed `α`-horizontal `k`-form to its class in `H^k(α)`. -/
@[expose] def horizCohomMk (k : ℕ) (α : U → X) : horizClosedForms k α →ₗ[ℝ] HorizCohomology k α :=
  Submodule.mkQ ((horizExactForms k α).comap (horizClosedForms k α).subtype)

/-- Every horizontal cohomology class is represented by a closed horizontal form. -/
theorem horizCohomMk_surjective (k : ℕ) (α : U → X) :
    Function.Surjective (horizCohomMk k α) :=
  Submodule.mkQ_surjective _

/-- A closed horizontal `k`-form represents `0 ∈ H^k(α)` iff it is horizontally exact. -/
@[simp, grind =]
theorem horizCohomMk_eq_zero_iff {k : ℕ} {α : U → X} {θ : horizClosedForms k α} :
    horizCohomMk k α θ = 0 ↔ θ.1 ∈ horizExactForms k α :=
  Submodule.Quotient.mk_eq_zero _

/-- Two closed horizontal `k`-forms represent the same class in `H^k(α)` iff their difference is
horizontally exact. -/
theorem horizCohomMk_eq_mk_iff {k : ℕ} {α : U → X} {θ₁ θ₂ : horizClosedForms k α} :
    horizCohomMk k α θ₁ = horizCohomMk k α θ₂ ↔ θ₁.1 - θ₂.1 ∈ horizExactForms k α := by
  rw [← sub_eq_zero, ← map_sub, horizCohomMk_eq_zero_iff, Submodule.coe_sub]

/-- Canonical degree transport `H^k(α) ≃ₗ[ℝ] H^l(α)` along `h : k = l`. -/
@[expose] def horizCohomCastDeg {k l : ℕ} (h : k = l) (α : U → X) :
    HorizCohomology k α ≃ₗ[ℝ] HorizCohomology l α :=
  h ▸ LinearEquiv.refl ℝ (HorizCohomology k α)

/-- Action of `horizCohomCastDeg` on cohomology classes of closed horizontal forms. -/
@[simp, grind =]
theorem horizCohomCastDeg_mk {k l : ℕ} (h : k = l) (α : U → X) (θ : horizClosedForms k α) :
    horizCohomCastDeg h α (horizCohomMk k α θ) =
      horizCohomMk l α ⟨horizCastDeg h α θ.1, (horizCastDeg_mem_closedForms h).mpr θ.2⟩ := by
  subst h; rfl

/-- Degree transport in `HorizCohomology` along `rfl` is the identity. -/
@[simp]
theorem horizCohomCastDeg_refl (k : ℕ) (α : U → X) :
    horizCohomCastDeg (rfl : k = k) α = LinearEquiv.refl ℝ (HorizCohomology k α) := rfl

/-- Inverse of `horizCohomCastDeg h α`. -/
@[simp]
theorem horizCohomCastDeg_symm {k l : ℕ} (h : k = l) (α : U → X) :
    (horizCohomCastDeg h α).symm = horizCohomCastDeg h.symm α := by
  subst h; rfl

/-- Composition of `horizCohomCastDeg`. -/
@[simp]
theorem horizCohomCastDeg_trans {k l m : ℕ} (h₁ : k = l) (h₂ : l = m) (α : U → X) :
    (horizCohomCastDeg h₁ α).trans (horizCohomCastDeg h₂ α) =
      horizCohomCastDeg (h₁.trans h₂) α := by
  subst h₁ h₂; rfl

/-- Induced map `α* : H^k(X) →ₗ[ℝ] H^k(α)` in horizontal cohomology for a smooth map `α : U → X`. -/
@[expose] def horizPullbackCohom (k : ℕ) [DiffeologicalSpace X] (α : U → X) (hα : DSmooth α) :
    RealDeRhamCohomology k X →ₗ[ℝ] HorizCohomology k α :=
  Submodule.mapQ
    ((DifferentialForm.exactForms k X ℝ).comap (DifferentialForm.closedForms k X ℝ).subtype)
    ((horizExactForms k α).comap (horizClosedForms k α).subtype)
    (LinearMap.codRestrict (horizClosedForms k α)
      ((horizPullback k α hα).comp (DifferentialForm.closedForms k X ℝ).subtype)
      fun ω ↦ mem_horizClosedForms_iff_coe.mpr (DifferentialForm.pullback_mem_closedForms hα ω.2))
    fun ω hω ↦ by
      cases k with
      | zero =>
        simp only [Submodule.mem_comap, Submodule.coe_subtype,
          DifferentialForm.mem_exactForms_zero_iff, mem_horizExactForms_zero_iff] at hω ⊢
        change horizPullback 0 α hα ω.1 = 0; rw [hω, map_zero]
      | succ k =>
        simp only [Submodule.mem_comap, Submodule.coe_subtype,
          DifferentialForm.mem_exactForms_succ_iff, mem_horizExactForms_succ_iff] at hω ⊢
        obtain ⟨η, hη⟩ := hω
        exact ⟨horizPullback k α hα η,
          (horizPullback_extDeriv k α hα η).symm.trans (congrArg (horizPullback (k + 1) α hα) hη)⟩

/-- Action of `horizPullbackCohom` on the class of a closed `k`-form on `X`. -/
@[simp, grind =]
theorem horizPullbackCohom_mk (k : ℕ) [DiffeologicalSpace X] (α : U → X) (hα : DSmooth α)
    (ω : DifferentialForm.closedForms k X ℝ) :
    horizPullbackCohom k α hα (DeRhamCohomology.mk ω) =
      horizCohomMk k α ⟨horizPullback k α hα ω.1,
        mem_horizClosedForms_iff_coe.mpr (DifferentialForm.pullback_mem_closedForms hα ω.2)⟩ :=
  rfl

/-- Canonical map `H^k(α) →ₗ[ℝ] H^k(U)` induced by the inclusion `Ω^k(α) ↪ Ω^k(U)`. -/
@[expose] def horizToFullCohom (k : ℕ) (α : U → X) :
    HorizCohomology k α →ₗ[ℝ] RealDeRhamCohomology k U :=
  Submodule.mapQ
    ((horizExactForms k α).comap (horizClosedForms k α).subtype)
    ((DifferentialForm.exactForms k U ℝ).comap (DifferentialForm.closedForms k U ℝ).subtype)
    (LinearMap.codRestrict (DifferentialForm.closedForms k U ℝ)
      ((horizForms k α).subtype.comp (horizClosedForms k α).subtype)
      fun θ ↦ mem_horizClosedForms_iff_coe.mp θ.2)
    fun θ hθ ↦ by
      cases k with
      | zero =>
        simp only [Submodule.mem_comap, Submodule.coe_subtype, mem_horizExactForms_zero_iff,
          DifferentialForm.mem_exactForms_zero_iff] at hθ ⊢
        exact congrArg Subtype.val hθ
      | succ k =>
        simp only [Submodule.mem_comap, Submodule.coe_subtype, mem_horizExactForms_succ_iff,
          DifferentialForm.mem_exactForms_succ_iff] at hθ ⊢
        obtain ⟨η, hη⟩ := hθ
        exact ⟨η.1, congrArg Subtype.val hη⟩

/-- Action of `horizToFullCohom` on the class of a closed horizontal `k`-form. -/
@[simp, grind =]
theorem horizToFullCohom_mk (k : ℕ) (α : U → X) (θ : horizClosedForms k α) :
    horizToFullCohom k α (horizCohomMk k α θ) =
      DeRhamCohomology.mk ⟨θ.1.1, mem_horizClosedForms_iff_coe.mp θ.2⟩ :=
  rfl

/-- Factoring `DeRhamCohomology.map hα` through horizontal cohomology. -/
theorem horizToFullCohom_comp_horizPullbackCohom (k : ℕ) [DiffeologicalSpace X]
    (α : U → X) (hα : DSmooth α) :
    (horizToFullCohom k α).comp (horizPullbackCohom k α hα) = DeRhamCohomology.map hα := by
  apply LinearMap.ext; exact DeRhamCohomology.mk_surjective.forall.mpr fun _ ↦ rfl

/-! #### Injective maps: every form is horizontal -/

/-- If `α : U → X` is injective, then every differential `k`-form on `U` is `α`-horizontal. -/
theorem horizForms_eq_top_of_injective {k : ℕ} {α : U → X} (hα : Function.Injective α) :
    horizForms k α = ⊤ :=
  eq_top_iff.mpr fun θ _ _ _ _ _ _ heq ↦ θ.evalPlot_congr (funext fun z ↦ hα (congrFun heq z))

/-- When `α : U → X` is injective, the inclusion `Ω^k(α) ↪ Ω^k(U)` is an `ℝ`-linear equivalence. -/
@[expose] def horizFormsEquivOfInjective (k : ℕ) {α : U → X} (hα : Function.Injective α) :
    horizForms k α ≃ₗ[ℝ] RealDifferentialForm k U where
  toFun θ := θ.1
  invFun θ := ⟨θ, fun _ _ _ _ heq ↦ θ.evalPlot_congr (funext fun z ↦ hα (congrFun heq z))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Forward map of `horizFormsEquivOfInjective` is subtype coercion. -/
@[simp]
theorem horizFormsEquivOfInjective_apply (k : ℕ) {α : U → X} (hα : Function.Injective α)
    (θ : horizForms k α) :
    horizFormsEquivOfInjective k hα θ = θ.1 := rfl

/-- Inverse of `horizFormsEquivOfInjective` preserves the underlying differential form. -/
@[simp]
theorem horizFormsEquivOfInjective_symm_coe (k : ℕ) {α : U → X} (hα : Function.Injective α)
    (θ : RealDifferentialForm k U) :
    ((horizFormsEquivOfInjective k hα).symm θ : RealDifferentialForm k U) = θ := rfl

/-- When `α : U → X` is injective, `horizToFullCohom k α : H^k(α) ≃ₗ[ℝ] H^k(U)` is an
isomorphism. -/
@[expose] def horizCohomEquivOfInjective (k : ℕ) {α : U → X} (hα : Function.Injective α) :
    HorizCohomology k α ≃ₗ[ℝ] RealDeRhamCohomology k U :=
  LinearEquiv.ofLinearMap
    (horizToFullCohom k α)
    (Submodule.mapQ
      ((DifferentialForm.exactForms k U ℝ).comap (DifferentialForm.closedForms k U ℝ).subtype)
      ((horizExactForms k α).comap (horizClosedForms k α).subtype)
      (LinearMap.codRestrict (horizClosedForms k α)
        ((horizFormsEquivOfInjective k hα).symm.toLinearMap.comp
          (DifferentialForm.closedForms k U ℝ).subtype)
        fun θ ↦ mem_horizClosedForms_iff_coe.mpr θ.2)
      fun θ hθ ↦ by
        cases k with
        | zero =>
          simp only [Submodule.mem_comap, Submodule.coe_subtype,
            DifferentialForm.mem_exactForms_zero_iff, mem_horizExactForms_zero_iff] at hθ ⊢
          exact Subtype.ext hθ
        | succ k =>
          simp only [Submodule.mem_comap, Submodule.coe_subtype,
            DifferentialForm.mem_exactForms_succ_iff, mem_horizExactForms_succ_iff] at hθ ⊢
          obtain ⟨η, hη⟩ := hθ
          exact ⟨(horizFormsEquivOfInjective k hα).symm η, Subtype.ext hη⟩)
    (by apply LinearMap.ext; exact DeRhamCohomology.mk_surjective.forall.mpr fun _ ↦ rfl)
    (by apply LinearMap.ext; exact (horizCohomMk_surjective k α).forall.mpr fun _ ↦ rfl)

/-- Forward map of `horizCohomEquivOfInjective` equals `horizToFullCohom`. -/
@[simp]
theorem horizCohomEquivOfInjective_apply (k : ℕ) {α : U → X} (hα : Function.Injective α)
    (c : HorizCohomology k α) :
    horizCohomEquivOfInjective k hα c = horizToFullCohom k α c := rfl

/-! #### Lemma `EASY`: pullback of horizontal forms along compositions -/

/-- **Lemma `EASY` (`main.tex:398`)**: if `f : U → Y` is smooth and `ω ∈ Ω^k(g)` is `g`-horizontal,
then `f* ω ∈ Ω^k(g ∘ f)` is `(g ∘ f)`-horizontal. -/
theorem pullback_mem_horizForms_comp {k : ℕ} {Y Z : Type*} [DiffeologicalSpace Y]
    {f : U → Y} {g : Y → Z} (hf : DSmooth f) {ω : RealDifferentialForm k Y}
    (hω : ω ∈ horizForms k g) :
    DifferentialForm.pullback hf ω ∈ horizForms k (g ∘ f) := fun h h' hh hh' heq ↦ by
  simp only [DifferentialForm.pullback_evalPlot]
  exact hω (f ∘ h) (f ∘ h') (hh.dSmooth_comp hf) (hh'.dSmooth_comp hf) heq

/-- Bundled pullback linear map `f* : Ω^k(g) →ₗ[ℝ] Ω^k(h)` whenever `g ∘ f = h` and `f` is
smooth (Lemma `EASY`). -/
@[expose] def horizPullbackComp (k : ℕ) {Y Z : Type*} [DiffeologicalSpace Y]
    {f : U → Y} {g : Y → Z} {h : U → Z} (hf : DSmooth f) (hcomp : g ∘ f = h) :
    horizForms k g →ₗ[ℝ] horizForms k h :=
  LinearMap.codRestrict (horizForms k h)
    ((DifferentialForm.pullback hf).comp (horizForms k g).subtype)
    fun ω ↦ hcomp ▸ pullback_mem_horizForms_comp hf ω.2

/-- Underlying form of `horizPullbackComp k hf hcomp ω` is `DifferentialForm.pullback hf ω.1`. -/
@[simp]
theorem horizPullbackComp_coe (k : ℕ) {Y Z : Type*} [DiffeologicalSpace Y]
    {f : U → Y} {g : Y → Z} {h : U → Z} (hf : DSmooth f) (hcomp : g ∘ f = h)
    (ω : horizForms k g) :
    (horizPullbackComp k hf hcomp ω : RealDifferentialForm k U) =
      DifferentialForm.pullback hf ω.1 := rfl

/-- `horizPullbackComp` commutes with the horizontal exterior derivative. -/
theorem horizPullbackComp_extDeriv (k : ℕ) {Y Z : Type*} [DiffeologicalSpace Y]
    {f : U → Y} {g : Y → Z} {h : U → Z} (hf : DSmooth f) (hcomp : g ∘ f = h)
    (ω : horizForms k g) :
    horizPullbackComp (k + 1) hf hcomp (horizExtDeriv k g ω) =
      horizExtDeriv k h (horizPullbackComp k hf hcomp ω) :=
  Subtype.ext (DifferentialForm.pullback_extDeriv hf ω.1)

/-- `horizPullbackComp` preserves the horizontal exterior product. -/
theorem horizPullbackComp_wedge {r s : ℕ} {Y Z : Type*} [DiffeologicalSpace Y]
    {f : U → Y} {g : Y → Z} {h : U → Z} (hf : DSmooth f) (hcomp : g ∘ f = h)
    (θ : horizForms r g) (τ : horizForms s g) :
    horizPullbackComp (r + s) hf hcomp (horizWedge r s g θ τ) =
      horizWedge r s h (horizPullbackComp r hf hcomp θ) (horizPullbackComp s hf hcomp τ) :=
  Subtype.ext (DifferentialForm.pullback_wedge hf θ.1 τ.1)

/-- Induced pullback `H^k(g) →ₗ[ℝ] H^k(h)` in horizontal cohomology for `g ∘ f = h`. -/
@[expose] def horizPullbackCompCohom (k : ℕ) {Y Z : Type*} [DiffeologicalSpace Y]
    {f : U → Y} {g : Y → Z} {h : U → Z} (hf : DSmooth f) (hcomp : g ∘ f = h) :
    HorizCohomology k g →ₗ[ℝ] HorizCohomology k h :=
  Submodule.mapQ
    ((horizExactForms k g).comap (horizClosedForms k g).subtype)
    ((horizExactForms k h).comap (horizClosedForms k h).subtype)
    (LinearMap.codRestrict (horizClosedForms k h)
      ((horizPullbackComp k hf hcomp).comp (horizClosedForms k g).subtype)
      fun ω ↦ mem_horizClosedForms_iff_coe.mpr
        (DifferentialForm.pullback_mem_closedForms hf (mem_horizClosedForms_iff_coe.mp ω.2)))
    fun ω hω ↦ by
      cases k with
      | zero =>
        simp only [Submodule.mem_comap, Submodule.coe_subtype, mem_horizExactForms_zero_iff] at hω ⊢
        change horizPullbackComp 0 hf hcomp ω.1 = 0; rw [hω, map_zero]
      | succ k =>
        simp only [Submodule.mem_comap, Submodule.coe_subtype, mem_horizExactForms_succ_iff] at hω ⊢
        obtain ⟨η, hη⟩ := hω
        exact ⟨horizPullbackComp k hf hcomp η,
          (horizPullbackComp_extDeriv k hf hcomp η).symm.trans
            (congrArg (horizPullbackComp (k + 1) hf hcomp) hη)⟩

/-- Action of `horizPullbackCompCohom` on the class of a closed horizontal form. -/
@[simp, grind =]
theorem horizPullbackCompCohom_mk (k : ℕ) {Y Z : Type*} [DiffeologicalSpace Y]
    {f : U → Y} {g : Y → Z} {h : U → Z} (hf : DSmooth f) (hcomp : g ∘ f = h)
    (ω : horizClosedForms k g) :
    horizPullbackCompCohom k hf hcomp (horizCohomMk k g ω) =
      horizCohomMk k h ⟨horizPullbackComp k hf hcomp ω.1,
        mem_horizClosedForms_iff_coe.mpr
          (DifferentialForm.pullback_mem_closedForms hf (mem_horizClosedForms_iff_coe.mp ω.2))⟩ :=
  rfl

/-- Converse to Lemma `EASY` along a subduction: if `q : A → B` is a subduction and
`q* ω ∈ Ω^k(f ∘ q)`, then `ω ∈ Ω^k(f)`. -/
theorem isHorizontalForm_of_pullback_isSubduction {k : ℕ} {A B C : Type*}
    [DiffeologicalSpace A] [DiffeologicalSpace B]
    {q : A → B} (hq : IsSubduction q) {f : B → C}
    {ω : RealDifferentialForm k B}
    (hω : DifferentialForm.pullback hq.dSmooth ω ∈ horizForms k (f ∘ q)) :
    ω ∈ horizForms k f := by
  intro m p₁ p₂ hp₁ hp₂ hfp
  ext z v
  obtain ⟨v₁, hv₁, hzv₁, -, lift₁, hlift₁, hq₁⟩ :=
    locallyLifts_iff.mp (hq.locallyLifts hp₁) z (mem_univ z)
  obtain ⟨v₂, hv₂, hzv₂, -, lift₂, hlift₂, hq₂⟩ :=
    locallyLifts_iff.mp (hq.locallyLifts hp₂) z (mem_univ z)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hv₁.inter hv₂) z ⟨hzv₁, hzv₂⟩
  let φ := OpenPartialHomeomorph.univBall z r
  have htarget : φ.target = Metric.ball z r := OpenPartialHomeomorph.univBall_target z hr
  have hφ₁ : MapsTo φ univ v₁ := fun y _ ↦
    (hball (htarget ▸ φ.map_source (by simp [φ, OpenPartialHomeomorph.univBall_source]))).1
  have hφ₂ : MapsTo φ univ v₂ := fun y _ ↦
    (hball (htarget ▸ φ.map_source (by simp [φ, OpenPartialHomeomorph.univBall_source]))).2
  have hpHat₁ : IsPlot (lift₁ ∘ φ) :=
    hlift₁.isPlot_comp hφ₁ OpenPartialHomeomorph.contDiff_univBall
  have hpHat₂ : IsPlot (lift₂ ∘ φ) :=
    hlift₂.isPlot_comp hφ₂ OpenPartialHomeomorph.contDiff_univBall
  have hqp₁ : q ∘ (lift₁ ∘ φ) = p₁ ∘ φ := funext fun y ↦ hq₁ (hφ₁ (mem_univ y))
  have hqp₂ : q ∘ (lift₂ ∘ φ) = p₂ ∘ φ := funext fun y ↦ hq₂ (hφ₂ (mem_univ y))
  have hfqp : (f ∘ q) ∘ (lift₁ ∘ φ) = (f ∘ q) ∘ (lift₂ ∘ φ) := by
    calc (f ∘ q) ∘ (lift₁ ∘ φ) = (f ∘ p₁) ∘ φ := by rw [Function.comp_assoc, hqp₁]; rfl
      _ = (f ∘ p₂) ∘ φ := by rw [hfp]
      _ = (f ∘ q) ∘ (lift₂ ∘ φ) := by rw [Function.comp_assoc, ← hqp₂]; rfl
  have heval := hω (lift₁ ∘ φ) (lift₂ ∘ φ) hpHat₁ hpHat₂ hfqp
  simp only [DifferentialForm.pullback_evalPlot] at heval
  rw [ω.evalPlot_congr (hp₂ := isPlot_reparam hp₁ OpenPartialHomeomorph.contDiff_univBall) hqp₁,
    ω.evalPlot_congr (hp₂ := isPlot_reparam hp₂ OpenPartialHomeomorph.contDiff_univBall) hqp₂]
    at heval
  exact congrArg (fun g ↦ g v) (evalPlot_eq_at_of_comp_univBall_eq ω hp₁ hp₂ hr heval)

/-! #### Theorem `INJECT` and Corollary `ISOM`: subduction isomorphism -/

section Subduction

variable [DiffeologicalSpace X]

/-- **Theorem `INJECT` (`main.tex:403`)**: for a subduction `π : U → X`, the horizontal pullback
`π* : Ω^k(X) →ₗ[ℝ] Ω^k(π)` is injective. -/
theorem horizPullback_injective_of_isSubduction {k : ℕ} {π : U → X} (hπ : IsSubduction π) :
    Function.Injective (horizPullback k π hπ.dSmooth) :=
  fun _ _ h ↦ DifferentialForm.pullback_injective_of_isSubduction hπ (congrArg Subtype.val h)

/-- Surjectivity part of Corollary `ISOM`: every `π`-horizontal form on `U` descends along a
subduction `π : U → X`. -/
theorem horizPullback_surjective_of_isSubduction {k : ℕ} {π : U → X} (hπ : IsSubduction π) :
    Function.Surjective (horizPullback k π hπ.dSmooth) := fun ⟨θ, hθ⟩ ↦ by
  obtain ⟨ω, hω⟩ := (DifferentialForm.mem_range_pullback_iff_of_isSubduction hπ θ).mpr hθ
  exact ⟨ω, Subtype.ext hω⟩

/-- **Corollary `ISOM` (`main.tex:408`, bijectivity)**: for a subduction `π : U → X`,
`π* : Ω^k(X) →ₗ[ℝ] Ω^k(π)` is bijective. -/
theorem horizPullback_bijective_of_isSubduction {k : ℕ} {π : U → X} (hπ : IsSubduction π) :
    Function.Bijective (horizPullback k π hπ.dSmooth) :=
  ⟨horizPullback_injective_of_isSubduction hπ, horizPullback_surjective_of_isSubduction hπ⟩

/-- **Corollary `ISOM` (`main.tex:408`, differential forms)**: for a subduction `π : U → X`,
`π*` yields an `ℝ`-linear isomorphism `Ω^k(X) ≃ₗ[ℝ] Ω^k(π)`. -/
@[expose] def subductionHorizLinearEquiv (k : ℕ) {π : U → X} (hπ : IsSubduction π) :
    RealDifferentialForm k X ≃ₗ[ℝ] horizForms k π :=
  LinearEquiv.ofBijective (horizPullback k π hπ.dSmooth)
    (horizPullback_bijective_of_isSubduction hπ)

/-- Forward map of `subductionHorizLinearEquiv` is `horizPullback`. -/
@[simp]
theorem subductionHorizLinearEquiv_apply (k : ℕ) {π : U → X} (hπ : IsSubduction π)
    (ω : RealDifferentialForm k X) :
    subductionHorizLinearEquiv k hπ ω = horizPullback k π hπ.dSmooth ω := rfl

/-- `subductionHorizLinearEquiv` commutes with exterior differentiation. -/
theorem subductionHorizLinearEquiv_extDeriv (k : ℕ) {π : U → X} (hπ : IsSubduction π)
    (ω : RealDifferentialForm k X) :
    subductionHorizLinearEquiv (k + 1) hπ (DifferentialForm.extDeriv ω) =
      horizExtDeriv k π (subductionHorizLinearEquiv k hπ ω) :=
  horizPullback_extDeriv k π hπ.dSmooth ω

/-- The inverse of `subductionHorizLinearEquiv` commutes with exterior differentiation. -/
theorem subductionHorizLinearEquiv_symm_extDeriv (k : ℕ) {π : U → X} (hπ : IsSubduction π)
    (θ : horizForms k π) :
    (subductionHorizLinearEquiv (k + 1) hπ).symm (horizExtDeriv k π θ) =
      DifferentialForm.extDeriv ((subductionHorizLinearEquiv k hπ).symm θ) := by
  apply (subductionHorizLinearEquiv (k + 1) hπ).injective
  rw [LinearEquiv.apply_symm_apply, subductionHorizLinearEquiv_extDeriv,
    LinearEquiv.apply_symm_apply]

/-- `subductionHorizLinearEquiv` preserves the exterior product. -/
theorem subductionHorizLinearEquiv_wedge {r s : ℕ} {π : U → X} (hπ : IsSubduction π)
    (ω₁ : RealDifferentialForm r X) (ω₂ : RealDifferentialForm s X) :
    subductionHorizLinearEquiv (r + s) hπ (DifferentialForm.wedge ω₁ ω₂) =
      horizWedge r s π (subductionHorizLinearEquiv r hπ ω₁)
        (subductionHorizLinearEquiv s hπ ω₂) :=
  horizPullback_wedge π hπ.dSmooth ω₁ ω₂

/-- The inverse of `subductionHorizLinearEquiv` preserves the exterior product. -/
theorem subductionHorizLinearEquiv_symm_wedge {r s : ℕ} {π : U → X} (hπ : IsSubduction π)
    (θ : horizForms r π) (τ : horizForms s π) :
    (subductionHorizLinearEquiv (r + s) hπ).symm (horizWedge r s π θ τ) =
      DifferentialForm.wedge ((subductionHorizLinearEquiv r hπ).symm θ)
        ((subductionHorizLinearEquiv s hπ).symm τ) := by
  apply (subductionHorizLinearEquiv (r + s) hπ).injective
  rw [LinearEquiv.apply_symm_apply, subductionHorizLinearEquiv_wedge,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- **Corollary `ISOM` (`main.tex:408`, cohomology)**: for any subduction `π : U → X`,
`horizPullbackCohom k π hπ.dSmooth` is an `ℝ`-linear isomorphism `H^k(X) ≃ₗ[ℝ] H^k(π)`. -/
@[expose] def subductionHorizCohomEquiv (k : ℕ) {π : U → X} (hπ : IsSubduction π) :
    RealDeRhamCohomology k X ≃ₗ[ℝ] HorizCohomology k π :=
  LinearEquiv.ofLinearMap
    (horizPullbackCohom k π hπ.dSmooth)
    (Submodule.mapQ
      ((horizExactForms k π).comap (horizClosedForms k π).subtype)
      ((DifferentialForm.exactForms k X ℝ).comap (DifferentialForm.closedForms k X ℝ).subtype)
      (LinearMap.codRestrict (DifferentialForm.closedForms k X ℝ)
        ((subductionHorizLinearEquiv k hπ).symm.toLinearMap.comp (horizClosedForms k π).subtype)
        fun θ ↦ by
          rw [DifferentialForm.mem_closedForms_iff, LinearMap.comp_apply, Submodule.coe_subtype,
            LinearEquiv.coe_coe, ← subductionHorizLinearEquiv_symm_extDeriv k hπ θ.1, θ.2,
            LinearEquiv.map_zero])
      fun θ hθ ↦ by
        cases k with
        | zero =>
          simp only [Submodule.mem_comap, Submodule.coe_subtype, mem_horizExactForms_zero_iff,
            DifferentialForm.mem_exactForms_zero_iff] at hθ ⊢
          change (subductionHorizLinearEquiv 0 hπ).symm θ.1 = 0
          rw [hθ, LinearEquiv.map_zero]
        | succ k =>
          simp only [Submodule.mem_comap, Submodule.coe_subtype, mem_horizExactForms_succ_iff,
            DifferentialForm.mem_exactForms_succ_iff] at hθ ⊢
          obtain ⟨η, hη⟩ := hθ
          exact ⟨(subductionHorizLinearEquiv k hπ).symm η,
            (subductionHorizLinearEquiv_symm_extDeriv k hπ η).symm.trans
              (congrArg (subductionHorizLinearEquiv (k + 1) hπ).symm hη)⟩)
    (by
      apply LinearMap.ext
      refine (horizCohomMk_surjective k π).forall.mpr fun θ ↦ ?_
      change horizPullbackCohom k π hπ.dSmooth (DeRhamCohomology.mk _) = horizCohomMk k π θ
      rw [horizPullbackCohom_mk]; congr 1
      exact Subtype.ext ((subductionHorizLinearEquiv k hπ).apply_symm_apply θ.1))
    (by
      apply LinearMap.ext
      refine DeRhamCohomology.mk_surjective.forall.mpr fun ω ↦ ?_
      change DeRhamCohomology.mk _ = DeRhamCohomology.mk ω
      congr 1; exact Subtype.ext ((subductionHorizLinearEquiv k hπ).symm_apply_apply ω.1))

/-- Forward map of `subductionHorizCohomEquiv` equals `horizPullbackCohom`. -/
@[simp]
theorem subductionHorizCohomEquiv_apply (k : ℕ) {π : U → X} (hπ : IsSubduction π)
    (c : RealDeRhamCohomology k X) :
    subductionHorizCohomEquiv k hπ c = horizPullbackCohom k π hπ.dSmooth c := rfl

end Subduction

end HorizontalForms

end Papers.arxiv_2306_06478

end

end

/-! ### 2. Coproduct forms, generating families, and cohomology (Section 9) -/

public section

noncomputable section

open Function Set Diffeology TauCeti.Diffeology
open scoped Topology Diffeology

namespace Papers.arxiv_2306_06478

section CoproductForms

private lemma sigmaPlot_unique {ι : Type*} {U : ι → Type*} {m : ℕ} {i j : ι}
    {q : EuclideanSpace ℝ (Fin m) → U i} {r : EuclideanSpace ℝ (Fin m) → U j}
    (h : Sigma.mk i ∘ q = Sigma.mk j ∘ r) :
    ∃ hij : i = j, hij ▸ q = r := by
  have hij : i = j := congrArg Sigma.fst (congrFun h 0)
  subst hij
  exact ⟨rfl, funext fun z ↦ eq_of_heq (Sigma.mk.inj_iff.mp (congrFun h z)).2⟩

private lemma sigmaFormInv_eval_eq {k m : ℕ} {ι : Type*} {U : ι → Type*}
    [∀ i, DiffeologicalSpace (U i)] (θ : ∀ i, RealDifferentialForm k (U i))
    {i j : ι} {q : EuclideanSpace ℝ (Fin m) → U i} {r : EuclideanSpace ℝ (Fin m) → U j}
    (hq : IsPlot q) (hr : IsPlot r) (h : Sigma.mk i ∘ q = Sigma.mk j ∘ r) :
    (θ i).evalPlot q hq = (θ j).evalPlot r hr := by
  obtain ⟨rfl, rfl⟩ := sigmaPlot_unique h; rfl

private lemma sigmaFormInv_eval_reparam {k m n : ℕ} {ι : Type*} {U : ι → Type*}
    [∀ i, DiffeologicalSpace (U i)] (θ : ∀ i, RealDifferentialForm k (U i))
    {i₁ i₂ : ι} {q₁ : EuclideanSpace ℝ (Fin m) → U i₁}
    {q₂ : EuclideanSpace ℝ (Fin n) → U i₂} (hq₁ : IsPlot q₁) (hq₂ : IsPlot q₂)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (h : Sigma.mk i₁ ∘ q₁ = Sigma.mk i₂ ∘ (q₂ ∘ f)) (z : EuclideanSpace ℝ (Fin m)) :
    (θ i₁).evalPlot q₁ hq₁ z =
      ((θ i₂).evalPlot q₂ hq₂ (f z)).compContinuousLinearMap (fderiv ℝ f z) := by
  obtain ⟨rfl, rfl⟩ := sigmaPlot_unique h
  exact (θ i₁).evalPlot_reparam q₂ hq₂ f hf z

private def sigmaFormInv {k : ℕ} {ι : Type*} {U : ι → Type*} [∀ i, DiffeologicalSpace (U i)]
    (θ : ∀ i, RealDifferentialForm k (U i)) : RealDifferentialForm k (Σ i, U i) where
  evalPlot {m} p hp :=
    let h := isPlot_sigma_iff.mp hp
    (θ h.choose).evalPlot h.choose_spec.choose h.choose_spec.choose_spec.1
  contDiff_evalPlot {m} p hp :=
    let h := isPlot_sigma_iff.mp hp
    (θ h.choose).contDiff_evalPlot h.choose_spec.choose h.choose_spec.choose_spec.1
  evalPlot_reparam {m n} p hp f hf z := by
    let h₁ := isPlot_sigma_iff.mp (isPlot_reparam hp hf)
    let h₂ := isPlot_sigma_iff.mp hp
    have hcomp : Sigma.mk h₁.choose ∘ h₁.choose_spec.choose =
        Sigma.mk h₂.choose ∘ (h₂.choose_spec.choose ∘ f) :=
      h₁.choose_spec.choose_spec.2.symm.trans (congrArg (· ∘ f) h₂.choose_spec.choose_spec.2)
    exact sigmaFormInv_eval_reparam θ h₁.choose_spec.choose_spec.1
      h₂.choose_spec.choose_spec.1 hf hcomp z

private lemma sigmaFormInv_evalPlot_eq {k m : ℕ} {ι : Type*} {U : ι → Type*}
    [∀ i, DiffeologicalSpace (U i)] (θ : ∀ i, RealDifferentialForm k (U i))
    {p : EuclideanSpace ℝ (Fin m) → Σ i, U i} (hp : IsPlot p)
    {j : ι} {r : EuclideanSpace ℝ (Fin m) → U j} (hr : IsPlot r) (hpr : p = Sigma.mk j ∘ r) :
    (sigmaFormInv θ).evalPlot p hp = (θ j).evalPlot r hr :=
  let h := isPlot_sigma_iff.mp hp
  sigmaFormInv_eval_eq θ h.choose_spec.choose_spec.1 hr
    (h.choose_spec.choose_spec.2.symm.trans hpr)

/-- Canonical `ℝ`-linear equivalence `Ω^k(Σ i, U i) ≃ₗ[ℝ] ∀ i, Ω^k(U i)` determined by pulling
back along each summand inclusion `Sigma.mk i`. -/
def sigmaFormLinearEquiv (k : ℕ) {ι : Type*} (U : ι → Type*) [∀ i, DiffeologicalSpace (U i)] :
    RealDifferentialForm k (Σ i, U i) ≃ₗ[ℝ] ∀ i, RealDifferentialForm k (U i) where
  toFun θ i := DifferentialForm.pullback (dSmooth_sigmaMk i) θ
  invFun := sigmaFormInv
  left_inv θ := by
    ext m p hp z v
    obtain ⟨i, q, hq, rfl⟩ := isPlot_sigma_iff.mp hp
    rw [sigmaFormInv_evalPlot_eq _ hp hq rfl]; rfl
  right_inv θ := by
    funext i; ext m q hq z v
    rw [DifferentialForm.pullback_evalPlot, sigmaFormInv_evalPlot_eq θ _ hq rfl]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Forward map of `sigmaFormLinearEquiv` pulls back along `Sigma.mk i`. -/
@[simp]
theorem sigmaFormLinearEquiv_apply (k : ℕ) {ι : Type*} (U : ι → Type*)
    [∀ i, DiffeologicalSpace (U i)] (θ : RealDifferentialForm k (Σ i, U i)) (i : ι) :
    sigmaFormLinearEquiv k U θ i = DifferentialForm.pullback (dSmooth_sigmaMk i) θ := by rfl

/-- Pulling back `(sigmaFormLinearEquiv k U).symm θ` along `Sigma.mk i` recovers `θ i`. -/
@[simp]
theorem sigmaFormLinearEquiv_symm_sigmaMk (k : ℕ) {ι : Type*} (U : ι → Type*)
    [∀ i, DiffeologicalSpace (U i)] (θ : ∀ i, RealDifferentialForm k (U i)) (i : ι) :
    DifferentialForm.pullback (dSmooth_sigmaMk i) ((sigmaFormLinearEquiv k U).symm θ) = θ i :=
  congrFun ((sigmaFormLinearEquiv k U).apply_symm_apply θ) i

private def sumFormInv {k : ℕ} {U V : Type*} [DiffeologicalSpace U] [DiffeologicalSpace V]
    (p : RealDifferentialForm k U × RealDifferentialForm k V) :
    RealDifferentialForm k (U ⊕ V) := by
  classical
  refine
    { evalPlot := fun {m} γ hγ ↦
        if h : ∃ q : EuclideanSpace ℝ (Fin m) → U, IsPlot q ∧ γ = (Sum.inl : U → U ⊕ V) ∘ q then
          p.1.evalPlot h.choose h.choose_spec.1
        else
          let h' := (isPlot_sum_iff.mp hγ).resolve_left h
          p.2.evalPlot h'.choose h'.choose_spec.1
      contDiff_evalPlot := fun {m} γ hγ ↦ by
        split_ifs with h
        · exact p.1.contDiff_evalPlot h.choose h.choose_spec.1
        · exact p.2.contDiff_evalPlot _ ((isPlot_sum_iff.mp hγ).resolve_left h).choose_spec.1
      evalPlot_reparam := fun {m n} γ hγ f hf z ↦ by
        rcases isPlot_sum_iff.mp hγ with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
        · have hl₁ : ∃ r : EuclideanSpace ℝ (Fin m) → U, IsPlot r ∧
              ((Sum.inl : U → U ⊕ V) ∘ q) ∘ f = (Sum.inl : U → U ⊕ V) ∘ r :=
            ⟨q ∘ f, isPlot_reparam hq hf, rfl⟩
          have hl₂ : ∃ r : EuclideanSpace ℝ (Fin n) → U, IsPlot r ∧
              (Sum.inl : U → U ⊕ V) ∘ q = (Sum.inl : U → U ⊕ V) ∘ r := ⟨q, hq, rfl⟩
          simp only [hl₁, hl₂, ↓reduceDIte]
          have hq₁ : hl₁.choose = q ∘ f :=
            funext fun y ↦ Sum.inl_injective (congrFun hl₁.choose_spec.2.symm y)
          have hq₂ : hl₂.choose = q :=
            funext fun y ↦ Sum.inl_injective (congrFun hl₂.choose_spec.2.symm y)
          rw [p.1.evalPlot_congr hq₁, p.1.evalPlot_congr hq₂]
          exact p.1.evalPlot_reparam q hq f hf z
        · have hr₁ : ¬ ∃ r : EuclideanSpace ℝ (Fin m) → U, IsPlot r ∧
              ((Sum.inr : V → U ⊕ V) ∘ q) ∘ f = (Sum.inl : U → U ⊕ V) ∘ r := by
            rintro ⟨r, -, h⟩; exact Sum.inr_ne_inl (congrFun h 0)
          have hr₂ : ¬ ∃ r : EuclideanSpace ℝ (Fin n) → U, IsPlot r ∧
              (Sum.inr : V → U ⊕ V) ∘ q = (Sum.inl : U → U ⊕ V) ∘ r := by
            rintro ⟨r, -, h⟩; exact Sum.inr_ne_inl (congrFun h 0)
          simp only [hr₁, hr₂, ↓reduceDIte]
          let h₁ := (isPlot_sum_iff.mp (isPlot_reparam hγ hf)).resolve_left hr₁
          let h₂ := (isPlot_sum_iff.mp hγ).resolve_left hr₂
          have hq₁ : h₁.choose = q ∘ f :=
            funext fun y ↦ Sum.inr_injective (congrFun h₁.choose_spec.2.symm y)
          have hq₂ : h₂.choose = q :=
            funext fun y ↦ Sum.inr_injective (congrFun h₂.choose_spec.2.symm y)
          rw [p.2.evalPlot_congr hq₁, p.2.evalPlot_congr hq₂]
          exact p.2.evalPlot_reparam q hq f hf z }

private lemma sumFormInv_evalPlot_inl {k m : ℕ} {U V : Type*}
    [DiffeologicalSpace U] [DiffeologicalSpace V]
    (p : RealDifferentialForm k U × RealDifferentialForm k V)
    {q : EuclideanSpace ℝ (Fin m) → U} (hq : IsPlot q) :
    (sumFormInv p).evalPlot ((Sum.inl : U → U ⊕ V) ∘ q) (hq.dSmooth_comp dSmooth_inl) =
      p.1.evalPlot q hq := by
  classical
  have hl : ∃ r : EuclideanSpace ℝ (Fin m) → U, IsPlot r ∧
      (Sum.inl : U → U ⊕ V) ∘ q = (Sum.inl : U → U ⊕ V) ∘ r := ⟨q, hq, rfl⟩
  change (if h : ∃ r : EuclideanSpace ℝ (Fin m) → U, IsPlot r ∧
      (Sum.inl : U → U ⊕ V) ∘ q = (Sum.inl : U → U ⊕ V) ∘ r then
    p.1.evalPlot h.choose h.choose_spec.1 else _) = _
  simp only [hl, ↓reduceDIte]
  exact p.1.evalPlot_congr (funext fun y ↦ Sum.inl_injective (congrFun hl.choose_spec.2.symm y))

private lemma sumFormInv_evalPlot_inr {k m : ℕ} {U V : Type*}
    [DiffeologicalSpace U] [DiffeologicalSpace V]
    (p : RealDifferentialForm k U × RealDifferentialForm k V)
    {q : EuclideanSpace ℝ (Fin m) → V} (hq : IsPlot q) :
    (sumFormInv p).evalPlot ((Sum.inr : V → U ⊕ V) ∘ q) (hq.dSmooth_comp dSmooth_inr) =
      p.2.evalPlot q hq := by
  classical
  have hr : ¬ ∃ r : EuclideanSpace ℝ (Fin m) → U, IsPlot r ∧
      (Sum.inr : V → U ⊕ V) ∘ q = (Sum.inl : U → U ⊕ V) ∘ r := by
    rintro ⟨r, -, h⟩; exact Sum.inr_ne_inl (congrFun h 0)
  change (if h : ∃ r : EuclideanSpace ℝ (Fin m) → U, IsPlot r ∧
      (Sum.inr : V → U ⊕ V) ∘ q = (Sum.inl : U → U ⊕ V) ∘ r then _ else
    let h' := (isPlot_sum_iff.mp (hq.dSmooth_comp dSmooth_inr)).resolve_left h
    p.2.evalPlot h'.choose h'.choose_spec.1) = _
  simp only [hr, ↓reduceDIte]
  let h' := (isPlot_sum_iff.mp (hq.dSmooth_comp dSmooth_inr)).resolve_left hr
  exact p.2.evalPlot_congr (funext fun y ↦ Sum.inr_injective (congrFun h'.choose_spec.2.symm y))

/-- **Corollary `DISJ` (`main.tex:489`)**: canonical `ℝ`-linear equivalence
`Ω^k(U ⊕ V) ≃ₗ[ℝ] Ω^k(U) × Ω^k(V)` sending `θ` to `(Sum.inl* θ, Sum.inr* θ)`. -/
def sumFormLinearEquiv (k : ℕ) (U V : Type*) [DiffeologicalSpace U] [DiffeologicalSpace V] :
    RealDifferentialForm k (U ⊕ V) ≃ₗ[ℝ]
      RealDifferentialForm k U × RealDifferentialForm k V where
  toFun θ := (DifferentialForm.pullback dSmooth_inl θ, DifferentialForm.pullback dSmooth_inr θ)
  invFun := sumFormInv
  left_inv θ := by
    ext m γ hγ z v
    rcases isPlot_sum_iff.mp hγ with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · rw [sumFormInv_evalPlot_inl _ hq]; rfl
    · rw [sumFormInv_evalPlot_inr _ hq]; rfl
  right_inv p := by
    rcases p with ⟨θ, τ⟩
    apply Prod.ext
    · ext m q hq z v; rw [DifferentialForm.pullback_evalPlot, sumFormInv_evalPlot_inl _ hq]
    · ext m q hq z v; rw [DifferentialForm.pullback_evalPlot, sumFormInv_evalPlot_inr _ hq]
  map_add' _ _ := by apply Prod.ext <;> simp
  map_smul' _ _ := by apply Prod.ext <;> simp

/-- Forward map of `sumFormLinearEquiv`. -/
@[simp]
theorem sumFormLinearEquiv_apply (k : ℕ) (U V : Type*) [DiffeologicalSpace U]
    [DiffeologicalSpace V] (θ : RealDifferentialForm k (U ⊕ V)) :
    sumFormLinearEquiv k U V θ =
      (DifferentialForm.pullback dSmooth_inl θ, DifferentialForm.pullback dSmooth_inr θ) := by rfl

/-- Pulling back `(sumFormLinearEquiv k U V).symm (θ, τ)` along `Sum.inl` recovers `θ`. -/
@[simp]
theorem sumFormLinearEquiv_symm_inl (k : ℕ) (U V : Type*) [DiffeologicalSpace U]
    [DiffeologicalSpace V] (θ : RealDifferentialForm k U) (τ : RealDifferentialForm k V) :
    DifferentialForm.pullback dSmooth_inl ((sumFormLinearEquiv k U V).symm (θ, τ)) = θ :=
  congrArg Prod.fst ((sumFormLinearEquiv k U V).apply_symm_apply (θ, τ))

/-- Pulling back `(sumFormLinearEquiv k U V).symm (θ, τ)` along `Sum.inr` recovers `τ`. -/
@[simp]
theorem sumFormLinearEquiv_symm_inr (k : ℕ) (U V : Type*) [DiffeologicalSpace U]
    [DiffeologicalSpace V] (θ : RealDifferentialForm k U) (τ : RealDifferentialForm k V) :
    DifferentialForm.pullback dSmooth_inr ((sumFormLinearEquiv k U V).symm (θ, τ)) = τ :=
  congrArg Prod.snd ((sumFormLinearEquiv k U V).apply_symm_apply (θ, τ))

end CoproductForms

end Papers.arxiv_2306_06478

end

end

public section

noncomputable section

open Function Set Diffeology TauCeti.Diffeology
open scoped Topology Diffeology

namespace Papers.arxiv_2306_06478

section GeneratingFamilyCohomology

variable {X : Type*} [DiffeologicalSpace X]

/-- **Lemma `ZERO` (`main.tex:470`)**: if `α` is a generating family of plots for `X` and a form
`ω ∈ Ω^k(X)` satisfies `(α i)* ω = 0` for all `i`, then `ω = 0`. -/
theorem eq_zero_of_pullback_eq_zero_of_isGeneratingFamily {k : ℕ} {ι : Type*}
    (α : ι → OpenPlot X) (hgen : IsGeneratingFamily α) {ω : RealDifferentialForm k X}
    (hω : ∀ i, DifferentialForm.pullback (α i).dSmooth_toFun ω = 0) :
    ω = 0 := by
  have hsub := isSubduction_sigma_of_isGeneratingFamily α hgen
  apply DifferentialForm.pullback_injective_of_isSubduction hsub
  rw [map_zero]
  ext m p hp z v
  obtain ⟨i, q, hq, rfl⟩ := isPlot_sigma_iff.mp hp
  have hi := congrArg (fun η : RealDifferentialForm k (α i).domain ↦ η.evalPlot q hq z v) (hω i)
  change (ω.evalPlot ((α i).toFun ∘ q) (hq.dSmooth_comp (α i).dSmooth_toFun) z) v = 0
  simpa only [DifferentialForm.pullback_evalPlot, DifferentialForm.zero_evalPlot, Pi.zero_apply,
    ContinuousAlternatingMap.coe_zero] using hi

/-- **Repaired Lemma `BUILD` (`main.tex:476`)**: given a generating family `α : ι → OpenPlot X`,
a family of `(α i)`-horizontal forms `θ i ∈ Ω^k(α i)` agreeing on all pairwise pullbacks
`Pullback (α i).toFun (α j).toFun` (`i ≠ j`) glues to a unique form `ω ∈ Ω^k(X)` with
`(α i)* ω = θ i` for all `i`. -/
theorem existsUnique_of_isGeneratingFamily_pairwise {k : ℕ} {ι : Type*}
    (α : ι → OpenPlot X) (hgen : IsGeneratingFamily α)
    (θ : ∀ i, horizForms k (α i).toFun)
    (hcompat : ∀ i j, i ≠ j →
      DifferentialForm.pullback (dSmooth_pbFst (α := (α i).toFun) (β := (α j).toFun)) (θ i).1 =
        DifferentialForm.pullback (dSmooth_pbSnd (α := (α i).toFun) (β := (α j).toFun)) (θ j).1) :
    ∃! ω : RealDifferentialForm k X,
      ∀ i, DifferentialForm.pullback (α i).dSmooth_toFun ω = (θ i).1 := by
  let π : (Σ i, (α i).domain) → X := fun s ↦ (α s.1).toFun s.2
  have hsub : IsSubduction π := isSubduction_sigma_of_isGeneratingFamily α hgen
  let θbar : RealDifferentialForm k (Σ i, (α i).domain) :=
    (sigmaFormLinearEquiv k fun i ↦ (α i).domain).symm fun i ↦ (θ i).1
  have hhoriz : θbar ∈ horizForms k π := by
    intro m p₁ p₂ hp₁ hp₂ hcomp
    obtain ⟨i, q₁, hq₁, rfl⟩ := isPlot_sigma_iff.mp hp₁
    obtain ⟨j, q₂, hq₂, rfl⟩ := isPlot_sigma_iff.mp hp₂
    have h₁ : θbar.evalPlot (Sigma.mk i ∘ q₁) hp₁ = (θ i).1.evalPlot q₁ hq₁ :=
      congrArg (fun η : RealDifferentialForm k (α i).domain ↦ η.evalPlot q₁ hq₁)
        (sigmaFormLinearEquiv_symm_sigmaMk k (fun l ↦ (α l).domain) (fun l ↦ (θ l).1) i)
    have h₂ : θbar.evalPlot (Sigma.mk j ∘ q₂) hp₂ = (θ j).1.evalPlot q₂ hq₂ :=
      congrArg (fun η : RealDifferentialForm k (α j).domain ↦ η.evalPlot q₂ hq₂)
        (sigmaFormLinearEquiv_symm_sigmaMk k (fun l ↦ (α l).domain) (fun l ↦ (θ l).1) j)
    rw [h₁, h₂]
    by_cases hij : i = j
    · subst hij; exact (θ i).2 q₁ q₂ hq₁ hq₂ hcomp
    · let q : EuclideanSpace ℝ (Fin m) → Pullback (α i).toFun (α j).toFun :=
        pullbackMk q₁ q₂ fun z ↦ congrFun hcomp z
      have hq : IsPlot q :=
        dSmooth_pullbackMk (isPlot_to_dSmooth hq₁) (isPlot_to_dSmooth hq₂)
          (fun z ↦ congrFun hcomp z) m id isPlot_id
      have hpb := congrArg (fun η : RealDifferentialForm k _ ↦ η.evalPlot q hq) (hcompat i j hij)
      simp only [DifferentialForm.pullback_evalPlot] at hpb
      rwa [(θ i).1.evalPlot_congr (hp₂ := hq₁) (show pbFst _ _ ∘ q = q₁ from rfl),
        (θ j).1.evalPlot_congr (hp₂ := hq₂) (show pbSnd _ _ ∘ q = q₂ from rfl)] at hpb
  obtain ⟨ω, hω, -⟩ := (DifferentialForm.existsUnique_pullback_eq_of_isSubduction hsub θbar).mpr
    hhoriz
  have hω_pull : ∀ i, DifferentialForm.pullback (α i).dSmooth_toFun ω = (θ i).1 := fun i ↦ by
    calc DifferentialForm.pullback (α i).dSmooth_toFun ω
        = DifferentialForm.pullback (hsub.dSmooth.comp (dSmooth_sigmaMk i)) ω := rfl
      _ = DifferentialForm.pullback (dSmooth_sigmaMk i) θbar := by
          rw [DifferentialForm.pullback_comp_apply (dSmooth_sigmaMk i) hsub.dSmooth, hω]
      _ = (θ i).1 := sigmaFormLinearEquiv_symm_sigmaMk k _ _ i
  refine ⟨ω, hω_pull, fun ω' hω' ↦ sub_eq_zero.mp ?_⟩
  exact eq_zero_of_pullback_eq_zero_of_isGeneratingFamily α hgen fun i ↦ by
    rw [map_sub, hω' i, hω_pull i, sub_self]

/-- Equivalent all-pairs form of repaired Lemma `BUILD`: pairwise pullback compatibility across all
`(i, j)` (including self-pullbacks `i = j`, which encode `(α i)`-horizontality) yields a unique
glued form `ω ∈ Ω^k(X)`. -/
theorem existsUnique_of_isGeneratingFamily_pullback {k : ℕ} {ι : Type*}
    (α : ι → OpenPlot X) (hgen : IsGeneratingFamily α)
    (θ : ∀ i, RealDifferentialForm k (α i).domain)
    (hcompat : ∀ i j,
      DifferentialForm.pullback (dSmooth_pbFst (α := (α i).toFun) (β := (α j).toFun)) (θ i) =
        DifferentialForm.pullback (dSmooth_pbSnd (α := (α i).toFun) (β := (α j).toFun)) (θ j)) :
    ∃! ω : RealDifferentialForm k X,
      ∀ i, DifferentialForm.pullback (α i).dSmooth_toFun ω = θ i :=
  existsUnique_of_isGeneratingFamily_pairwise α hgen
    (fun i ↦ ⟨θ i, mem_horizForms_iff_pullback_self.mpr (hcompat i i)⟩)
    (fun i j _ ↦ hcompat i j)

/-- Unconditional generating-family form isomorphism `Ω^k(X) ≃ₗ[ℝ] Ω^k(multiJoinMap α)`. -/
@[expose] def generatingFamilyHorizFormEquiv (k : ℕ) {ι : Type*} (α : ι → OpenPlot X)
    (hgen : IsGeneratingFamily α) :
    RealDifferentialForm k X ≃ₗ[ℝ] horizForms k (multiJoinMap fun i ↦ (α i).toFun) :=
  subductionHorizLinearEquiv k (isSubduction_multiJoinMap_of_isGeneratingFamily α hgen)

/-- Unconditional generating-family cohomology isomorphism
`H^k(X) ≃ₗ[ℝ] H^k(multiJoinMap α)` (repaired Theorem `GENER-COHOM`, `main.tex:508`). -/
@[expose] def generatingFamilyHorizCohomEquiv (k : ℕ) {ι : Type*} (α : ι → OpenPlot X)
    (hgen : IsGeneratingFamily α) :
    RealDeRhamCohomology k X ≃ₗ[ℝ] HorizCohomology k (multiJoinMap fun i ↦ (α i).toFun) :=
  subductionHorizCohomEquiv k (isSubduction_multiJoinMap_of_isGeneratingFamily α hgen)

/-- If both maps `α : U → X` and `β : V → X` are injective, then `joinMap α β` is injective. -/
theorem joinMap_injective {U V X : Type*} {α : U → X} {β : V → X}
    (hα : Function.Injective α) (hβ : Function.Injective β) :
    Function.Injective (joinMap α β) := by
  intro q₁ q₂ h
  refine Quotient.inductionOn₂ q₁ q₂ (fun s₁ s₂ (h :
      joinMap α β (joinProj α β s₁) = joinMap α β (joinProj α β s₂)) ↦ ?_) h
  cases s₁ with
  | inl u₁ =>
    cases s₂ with
    | inl u₂ => exact congrArg (joinInl α β) (hα h)
    | inr v₂ => exact joinInl_eq_joinInr h
  | inr v₁ =>
    cases s₂ with
    | inl u₂ => exact (joinInl_eq_joinInr (α := α) (β := β) h.symm).symm
    | inr v₂ => exact congrArg (joinInr α β) (hβ h)

/-- If each map `α i` is injective, then `multiJoinMap α` is injective (repaired Lemma 9.4). -/
theorem multiJoinMap_injective {ι : Type*} {U : ι → Type*} {X : Type*} {α : ∀ i, U i → X}
    (hinj : ∀ i, Function.Injective (α i)) :
    Function.Injective (multiJoinMap α) := by
  intro q₁ q₂ h
  refine Quotient.inductionOn₂ q₁ q₂ (fun s₁ s₂ (h :
      multiJoinMap α (multiJoinProj α s₁) = multiJoinMap α (multiJoinProj α s₂)) ↦ ?_) h
  rcases s₁ with ⟨i, u⟩
  rcases s₂ with ⟨j, v⟩
  by_cases hij : i = j
  · subst hij
    exact congrArg (multiJoinIn α i) (hinj i h)
  · exact multiJoinIn_eq hij h

/-- If each map `α i` in a finite family is injective, then `iterJoinMap α` is injective. -/
theorem iterJoinMap_injective {X : Type*} :
    ∀ {n : ℕ} {U : Fin (n + 1) → Type*} {α : ∀ i, U i → X},
      (∀ i, Function.Injective (α i)) → Function.Injective (iterJoinMap α)
  | 0, _, _, hinj => hinj 0
  | _ + 1, _, _, hinj =>
      joinMap_injective (iterJoinMap_injective fun i ↦ hinj i.castSucc) (hinj (Fin.last _))

/-- **Repaired Theorem `GENER-COHOM` (`main.tex:508`)**: when `multiJoinMap α` is injective,
`H^k(X) ≃ₗ[ℝ] H^k(MultiJoin α)`. -/
@[expose] def generatingFamilyCohomEquivOfInjective (k : ℕ) {ι : Type*} (α : ι → OpenPlot X)
    (hgen : IsGeneratingFamily α)
    (hinj : Function.Injective (multiJoinMap fun i ↦ (α i).toFun)) :
    RealDeRhamCohomology k X ≃ₗ[ℝ] RealDeRhamCohomology k (MultiJoin fun i ↦ (α i).toFun) :=
  (generatingFamilyHorizCohomEquiv k α hgen).trans (horizCohomEquivOfInjective k hinj)

/-- Forward map of `generatingFamilyCohomEquivOfInjective` equals `DeRhamCohomology.map` along
`multiJoinMap`. -/
@[simp]
theorem generatingFamilyCohomEquivOfInjective_apply (k : ℕ) {ι : Type*} (α : ι → OpenPlot X)
    (hgen : IsGeneratingFamily α)
    (hinj : Function.Injective (multiJoinMap fun i ↦ (α i).toFun))
    (c : RealDeRhamCohomology k X) :
    generatingFamilyCohomEquivOfInjective k α hgen hinj c =
      DeRhamCohomology.map (isSubduction_multiJoinMap_of_isGeneratingFamily α hgen).dSmooth c :=
  congrFun (congrArg DFunLike.coe
    (horizToFullCohom_comp_horizPullbackCohom k (multiJoinMap fun i ↦ (α i).toFun)
      (isSubduction_multiJoinMap_of_isGeneratingFamily α hgen).dSmooth)) c

/-- Finite iterated-join horizontal cohomology isomorphism `H^k(X) ≃ₗ[ℝ] H^k(iterJoinMap α)`. -/
@[expose] def generatingFamilyIterHorizCohomEquiv (k : ℕ) {n : ℕ} (α : Fin (n + 1) → OpenPlot X)
    (hgen : IsGeneratingFamily α) :
    RealDeRhamCohomology k X ≃ₗ[ℝ] HorizCohomology k (iterJoinMap fun i ↦ (α i).toFun) :=
  subductionHorizCohomEquiv k (isSubduction_iterJoinMap_of_isGeneratingFamily α hgen)

/-- Finite iterated-join cohomology isomorphism `H^k(X) ≃ₗ[ℝ] H^k(IterJoin α)` when
`iterJoinMap α` is injective. -/
@[expose]
def generatingFamilyIterCohomEquivOfInjective (k : ℕ) {n : ℕ} (α : Fin (n + 1) → OpenPlot X)
    (hgen : IsGeneratingFamily α)
    (hinj : Function.Injective (iterJoinMap fun i ↦ (α i).toFun)) :
    RealDeRhamCohomology k X ≃ₗ[ℝ] RealDeRhamCohomology k (IterJoin fun i ↦ (α i).toFun) :=
  (generatingFamilyIterHorizCohomEquiv k α hgen).trans (horizCohomEquivOfInjective k hinj)

/-- Forward map of `generatingFamilyIterCohomEquivOfInjective` equals `DeRhamCohomology.map` along
`iterJoinMap`. -/
@[simp]
theorem generatingFamilyIterCohomEquivOfInjective_apply (k : ℕ) {n : ℕ}
    (α : Fin (n + 1) → OpenPlot X) (hgen : IsGeneratingFamily α)
    (hinj : Function.Injective (iterJoinMap fun i ↦ (α i).toFun))
    (c : RealDeRhamCohomology k X) :
    generatingFamilyIterCohomEquivOfInjective k α hgen hinj c =
      DeRhamCohomology.map (isSubduction_iterJoinMap_of_isGeneratingFamily α hgen).dSmooth c :=
  congrFun (congrArg DFunLike.coe
    (horizToFullCohom_comp_horizPullbackCohom k (iterJoinMap fun i ↦ (α i).toFun)
      (isSubduction_iterJoinMap_of_isGeneratingFamily α hgen).dSmooth)) c

end GeneratingFamilyCohomology

/-! ### 3. Mayer-Vietoris sequence for horizontal forms (Section 10) -/

section MayerVietoris

variable {U V X : Type*} [DiffeologicalSpace U] [DiffeologicalSpace V]

/-- First morphism `J : Ω^k(α * β) →ₗ[ℝ] Ω^k(α) × Ω^k(β)` in the horizontal Mayer-Vietoris
sequence (`main.tex:562`), defined by `ρ ↦ (joinInl* ρ, joinInr* ρ)`. -/
@[expose] def mvJ (k : ℕ) (α : U → X) (β : V → X) :
    horizForms k (joinMap α β) →ₗ[ℝ] horizForms k α × horizForms k β :=
  LinearMap.prod
    (horizPullbackComp k dSmooth_joinInl joinMap_comp_joinInl)
    (horizPullbackComp k dSmooth_joinInr joinMap_comp_joinInr)

/-- Underlying form of the first component of `mvJ k α β ρ`. -/
@[simp]
theorem mvJ_apply_fst_coe (k : ℕ) (α : U → X) (β : V → X) (ρ : horizForms k (joinMap α β)) :
    ((mvJ k α β ρ).1 : RealDifferentialForm k U) =
      DifferentialForm.pullback dSmooth_joinInl ρ.1 := rfl

/-- Underlying form of the second component of `mvJ k α β ρ`. -/
@[simp]
theorem mvJ_apply_snd_coe (k : ℕ) (α : U → X) (β : V → X) (ρ : horizForms k (joinMap α β)) :
    ((mvJ k α β ρ).2 : RealDifferentialForm k V) =
      DifferentialForm.pullback dSmooth_joinInr ρ.1 := rfl

/-- Second morphism `Π : Ω^k(α) × Ω^k(β) →ₗ[ℝ] Ω^k(p_X)` in the horizontal Mayer-Vietoris
sequence (`main.tex:562`), defined by `(θ, τ) ↦ pbFst* θ - pbSnd* τ`. -/
@[expose] def mvPi (k : ℕ) (α : U → X) (β : V → X) :
    horizForms k α × horizForms k β →ₗ[ℝ] horizForms k (pbMap α β) :=
  (horizPullbackComp k (dSmooth_pbFst (α := α) (β := β)) pbMap_eq_left.symm).comp
      (LinearMap.fst ℝ (horizForms k α) (horizForms k β)) -
    (horizPullbackComp k (dSmooth_pbSnd (α := α) (β := β)) pbMap_eq_right.symm).comp
      (LinearMap.snd ℝ (horizForms k α) (horizForms k β))

/-- Underlying form of `mvPi k α β p`. -/
@[simp]
theorem mvPi_apply_coe (k : ℕ) (α : U → X) (β : V → X) (p : horizForms k α × horizForms k β) :
    (mvPi k α β p : RealDifferentialForm k (Pullback α β)) =
      DifferentialForm.pullback dSmooth_pbFst p.1.1 -
        DifferentialForm.pullback dSmooth_pbSnd p.2.1 := rfl

/-- `mvJ` is a morphism of cochain complexes (`main.tex:571`, Step 3). -/
theorem mvJ_extDeriv (k : ℕ) (α : U → X) (β : V → X) (ρ : horizForms k (joinMap α β)) :
    mvJ (k + 1) α β (horizExtDeriv k (joinMap α β) ρ) =
      (horizExtDeriv k α (mvJ k α β ρ).1, horizExtDeriv k β (mvJ k α β ρ).2) :=
  Prod.ext
    (Subtype.ext (DifferentialForm.pullback_extDeriv dSmooth_joinInl ρ.1))
    (Subtype.ext (DifferentialForm.pullback_extDeriv dSmooth_joinInr ρ.1))

/-- `mvPi` is a morphism of cochain complexes (`main.tex:571`, Step 3). -/
theorem mvPi_extDeriv (k : ℕ) (α : U → X) (β : V → X) (p : horizForms k α × horizForms k β) :
    mvPi (k + 1) α β (horizExtDeriv k α p.1, horizExtDeriv k β p.2) =
      horizExtDeriv k (pbMap α β) (mvPi k α β p) :=
  Subtype.ext <| by
    simp only [mvPi_apply_coe, horizExtDeriv_coe, map_sub, DifferentialForm.pullback_extDeriv]

/-- **Proposition `SURJECT` (`main.tex:563`, Step 4)**: `mvJ k α β` is injective. -/
theorem mvJ_injective (k : ℕ) (α : U → X) (β : V → X) :
    Function.Injective (mvJ k α β) := by
  intro ρ₁ ρ₂ h
  have hsum : sumFormLinearEquiv k U V (DifferentialForm.pullback dSmooth_joinProj ρ₁.1) =
      sumFormLinearEquiv k U V (DifferentialForm.pullback dSmooth_joinProj ρ₂.1) :=
    Prod.ext (congrArg (fun p ↦ p.1.1) h) (congrArg (fun p ↦ p.2.1) h)
  exact Subtype.ext <| DifferentialForm.pullback_injective_of_isSubduction
    (isSubduction_joinProj (α := α) (β := β)) ((sumFormLinearEquiv k U V).injective hsum)

/-- Pointwise vanishing of the composition `mvPi ∘ mvJ`. -/
@[simp]
theorem mvPi_mvJ (k : ℕ) (α : U → X) (β : V → X) (ρ : horizForms k (joinMap α β)) :
    mvPi k α β (mvJ k α β ρ) = 0 := by
  apply Subtype.ext
  change DifferentialForm.pullback (dSmooth_joinInl.comp dSmooth_pbFst) ρ.1 -
      DifferentialForm.pullback (dSmooth_joinInr.comp dSmooth_pbSnd) ρ.1 = 0
  rw [pullback_congr (dSmooth_joinInl.comp dSmooth_pbFst) (dSmooth_joinInr.comp dSmooth_pbSnd)
    joinInl_pbFst_eq_joinInr_pbSnd ρ.1, sub_self]

/-- **Proposition `SURJECT` (`main.tex:563`, Step 5a)**: `mvPi k α β ∘ mvJ k α β = 0`. -/
@[simp]
theorem mvPi_comp_mvJ (k : ℕ) (α : U → X) (β : V → X) :
    (mvPi k α β).comp (mvJ k α β) = 0 := by
  ext ρ : 1; exact mvPi_mvJ k α β ρ

/-- **Proposition `SURJECT` (`main.tex:563`, Step 5b)**: exactness of the horizontal
Mayer-Vietoris sequence `0 → Ω^k(α * β) → Ω^k(α) × Ω^k(β) → Ω^k(p_X)`. -/
theorem mv_exact (k : ℕ) (α : U → X) (β : V → X) :
    LinearMap.range (mvJ k α β) = LinearMap.ker (mvPi k α β) := by
  refine le_antisymm (by rintro _ ⟨ρ, rfl⟩; exact mvPi_mvJ k α β ρ) ?_
  rintro ⟨θ, τ⟩ hp
  rw [LinearMap.mem_ker] at hp
  have hpb : DifferentialForm.pullback (dSmooth_pbFst (α := α) (β := β)) θ.1 =
      DifferentialForm.pullback (dSmooth_pbSnd (α := α) (β := β)) τ.1 :=
    sub_eq_zero.mp (congrArg Subtype.val hp)
  let ρbar : RealDifferentialForm k (U ⊕ V) := (sumFormLinearEquiv k U V).symm (θ.1, τ.1)
  have hEvalInl : ∀ {m} (H : EuclideanSpace ℝ (Fin m) → U) (hH : IsPlot H),
      ρbar.evalPlot (Sum.inl ∘ H) (hH.dSmooth_comp dSmooth_inl) = θ.1.evalPlot H hH :=
    fun H hH ↦ congrArg (fun η : RealDifferentialForm k U ↦ η.evalPlot H hH)
      (sumFormLinearEquiv_symm_inl k U V θ.1 τ.1)
  have hEvalInr : ∀ {m} (H : EuclideanSpace ℝ (Fin m) → V) (hH : IsPlot H),
      ρbar.evalPlot (Sum.inr ∘ H) (hH.dSmooth_comp dSmooth_inr) = τ.1.evalPlot H hH :=
    fun H hH ↦ congrArg (fun η : RealDifferentialForm k V ↦ η.evalPlot H hH)
      (sumFormLinearEquiv_symm_inr k U V θ.1 τ.1)
  have hCross : ∀ {m} (H : EuclideanSpace ℝ (Fin m) → U) (H' : EuclideanSpace ℝ (Fin m) → V)
      (hH : IsPlot H) (hH' : IsPlot H'), α ∘ H = β ∘ H' →
      θ.1.evalPlot H hH = τ.1.evalPlot H' hH' := by
    intro m H H' hH hH' heq
    let q : EuclideanSpace ℝ (Fin m) → Pullback α β := pullbackMk H H' fun z ↦ congrFun heq z
    have hq : IsPlot q :=
      dSmooth_pullbackMk (isPlot_to_dSmooth hH) (isPlot_to_dSmooth hH')
        (fun z ↦ congrFun heq z) m id isPlot_id
    have h1 := congrArg (fun η : RealDifferentialForm k (Pullback α β) ↦ η.evalPlot q hq) hpb
    simp only [DifferentialForm.pullback_evalPlot] at h1
    rwa [θ.1.evalPlot_congr (hp₂ := hH) (show pbFst α β ∘ q = H from rfl),
      τ.1.evalPlot_congr (hp₂ := hH') (show pbSnd α β ∘ q = H' from rfl)] at h1
  have hρbar_horiz : ρbar ∈ horizForms k (joinMap α β ∘ joinProj α β) := by
    intro m h h' hh hh' heq
    rcases isPlot_sum_iff.mp hh with ⟨H, hH, rfl⟩ | ⟨H, hH, rfl⟩ <;>
      rcases isPlot_sum_iff.mp hh' with ⟨H', hH', rfl⟩ | ⟨H', hH', rfl⟩
    · rw [hEvalInl H hH, hEvalInl H' hH']; exact θ.2 H H' hH hH' heq
    · rw [hEvalInl H hH, hEvalInr H' hH']; exact hCross H H' hH hH' heq
    · rw [hEvalInr H hH, hEvalInl H' hH']; exact (hCross H' H hH' hH heq.symm).symm
    · rw [hEvalInr H hH, hEvalInr H' hH']; exact τ.2 H H' hH hH' heq
  have hρbar_proj : ρbar ∈ horizForms k (joinProj α β) :=
    fun h h' hh hh' heq ↦ hρbar_horiz h h' hh hh' (by rw [Function.comp_assoc, heq]; rfl)
  obtain ⟨ρ, hρ⟩ :=
    (DifferentialForm.mem_range_pullback_iff_of_isSubduction
      (isSubduction_joinProj (α := α) (β := β)) ρbar).mpr hρbar_proj
  have hρ_horiz : ρ ∈ horizForms k (joinMap α β) :=
    isHorizontalForm_of_pullback_isSubduction (isSubduction_joinProj (α := α) (β := β))
      (hρ.symm ▸ hρbar_horiz)
  refine ⟨⟨ρ, hρ_horiz⟩, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · change DifferentialForm.pullback dSmooth_inl
      (DifferentialForm.pullback (dSmooth_joinProj (α := α) (β := β)) ρ) = θ.1
    rw [hρ]; exact sumFormLinearEquiv_symm_inl k U V θ.1 τ.1
  · change DifferentialForm.pullback dSmooth_inr
      (DifferentialForm.pullback (dSmooth_joinProj (α := α) (β := β)) ρ) = τ.1
    rw [hρ]; exact sumFormLinearEquiv_symm_inr k U V θ.1 τ.1

/-- The Mayer-Vietoris surjectivity property for a pair of maps `α : U → X` and `β : V → X`: the
difference map `mvPi k α β : Ω^k(α) × Ω^k(β) →ₗ[ℝ] Ω^k(p_X)` is surjective in every degree `k`. -/
@[expose] def HasMayerVietorisSurj (α : U → X) (β : V → X) : Prop :=
  ∀ k : ℕ, Function.Surjective (mvPi k α β)

end MayerVietoris

end Papers.arxiv_2306_06478
