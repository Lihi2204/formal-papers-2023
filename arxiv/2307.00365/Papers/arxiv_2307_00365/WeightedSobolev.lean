module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Zhang, Christof Schütte, "Understanding
   recent deep-learning techniques for identifying collective variables of molecular dynamics",
   arXiv:2307.00365 (v1), https://arxiv.org/abs/2307.00365v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00365.Generator
public import Papers.arxiv_2307_00365.TransferOperator
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Weighted Sobolev Space $H^1(\mu)$ for Overdamped Langevin Dynamics

Formalization under standard Lean axioms of the weighted Sobolev Hilbert space $H^1(\mu)$
associated with the invariant Gibbs measure $\mu(\mathrm{d}x) = Z^{-1} e^{-\beta V(x)}\,\mathrm{d}x$
of overdamped Langevin dynamics (`arXiv:2307.00365v1`, Sections 2.1 and 2.3).

## Main declarations

* `HasWeakGrad`: weak gradient predicate in $\mathcal{D}'(\mathbb{R}^d)$.
* `weightedH1Submodule`, `WeightedH1`, `WeightedH1.val`, `WeightedH1.grad`, `WeightedH1.incl`,
  `WeightedH1.injective_incl`, `WeightedH1.ofSmooth`, `WeightedH1.denseRange_incl`,
  `WeightedH1.constOne`.
* `WeightedH1.dirichletForm`, `WeightedH1.dirichletEnergy`, `WeightedH1.shiftedForm`,
  `WeightedH1.isCoercive_shiftedForm`, `WeightedH1.dirichletForm_ofSmooth_eq`,
  `WeightedH1.eq_zero_of_dirichletEnergy_eq_zero`.

## Source correspondence

`draft.tex` (`arXiv:2307.00365v1`):
* Section 2.1 (`\label{subsec-operators}`, eqs. (3)–(4)) and Section 2.3 (`\label{subsec-var}`,
  Theorem 1): weighted Sobolev space $H^1(\mu)$ and Dirichlet form
  $\mathcal{E}(f, g) = \beta^{-1} \mathbf{E}_\mu(\nabla f \cdot \nabla g)$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set Topology
open scoped Convolution ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff

namespace Papers.arxiv_2307_00365

section WeightedSobolev

variable {d : ℕ}

/-- Weak gradient relation $\nabla f = g$ in $\mathcal{D}'(\mathbb{R}^d)$: for every smooth
compactly supported test function $\varphi \in C_c^\infty(\mathbb{R}^d)$ and coordinate $i$,
$\int_{\mathbb{R}^d} g_i\,\varphi\,\mathrm{d}x =
-\int_{\mathbb{R}^d} f\,\partial_i \varphi\,\mathrm{d}x$. -/
def HasWeakGrad (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ i : Fin d,
    ∫ x, g x i * φ x ∂volume = - ∫ x, f x * ProbabilityTheory.eucPartial i φ x ∂volume

/-- Definitional unfolding of `HasWeakGrad`. -/
theorem hasWeakGrad_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    HasWeakGrad f g =
      (∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ i : Fin d,
        ∫ x, g x i * φ x ∂volume = - ∫ x, f x * ProbabilityTheory.eucPartial i φ x ∂volume) :=
  rfl

/-- Characterization of `HasWeakGrad`. -/
@[simp, grind =]
theorem hasWeakGrad_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    HasWeakGrad f g ↔
      ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ i : Fin d,
        ∫ x, g x i * φ x ∂volume = - ∫ x, f x * ProbabilityTheory.eucPartial i φ x ∂volume :=
  Iff.rfl

lemma hasCompactSupport_eucPartial {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : HasCompactSupport φ) (i : Fin d) :
    HasCompactSupport (ProbabilityTheory.eucPartial i φ) := by
  refine HasCompactSupport.of_support_subset_isCompact hφ.isCompact fun x hx ↦ ?_
  by_contra hx_mem
  have hzero : φ =ᶠ[𝓝 x] 0 := eventuallyEq_of_mem
    (hφ.isClosed.isOpen_compl.mem_nhds hx_mem) fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
  exact hx (by rw [ProbabilityTheory.eucPartial_apply, hzero.fderiv_eq]; simp)

/-- Every $C^1$ function has its classical gradient `ProbabilityTheory.eucGrad f` as a weak
gradient. -/
theorem hasWeakGrad_of_contDiff {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f) :
    HasWeakGrad f (ProbabilityTheory.eucGrad f) := by
  intro φ hφ hφ_supp i
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have h1 : Integrable (fun x ↦ ProbabilityTheory.eucPartial i f x * φ x) volume :=
    ((ProbabilityTheory.continuous_eucPartial hf i).mul
      hφ1.continuous).integrable_of_hasCompactSupport hφ_supp.mul_left
  have h2 : Integrable (fun x ↦ f x * ProbabilityTheory.eucPartial i φ x) volume :=
    (hf.continuous.mul
      (ProbabilityTheory.continuous_eucPartial hφ1 i)).integrable_of_hasCompactSupport
      (hasCompactSupport_eucPartial hφ_supp i).mul_left
  have h3 : Integrable (fun x ↦ f x * φ x) volume :=
    (hf.continuous.mul hφ1.continuous).integrable_of_hasCompactSupport hφ_supp.mul_left
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (v := EuclideanSpace.single i (1 : ℝ))
    h1 h2 h3 (fun x _ ↦ (hf.contDiffAt (x := x)).differentiableAt one_ne_zero)
    (fun x _ ↦ (hφ1.contDiffAt (x := x)).differentiableAt one_ne_zero)
  simp only [ProbabilityTheory.eucGrad_coord, ProbabilityTheory.eucPartial_apply] at hibp ⊢
  linarith

private lemma ac_volume_gibbsMeasure {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume) :
    volume ≪ gibbsMeasure V β := by
  have hZ : 0 < gibbsPartition V β := gibbsPartition_pos hV h_int
  rw [gibbsMeasure_def, ProbabilityTheory.lebesgueDensityMeasure_def]
  refine MeasureTheory.absolutelyContinuous_withDensity_ofReal
    ((continuous_gibbsDensity hV).const_mul _).aemeasurable
    (ae_of_all volume fun x ↦ mul_pos (inv_pos.mpr hZ) (gibbsDensity_pos V β x))

private lemma ae_volume_of_ae_gibbsMeasure {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    {α : Type*} {f g : EuclideanSpace ℝ (Fin d) → α}
    (hfg : f =ᵐ[gibbsMeasure V β] g) : f =ᵐ[volume] g :=
  (ac_volume_gibbsMeasure hV h_int).ae_eq hfg

lemma memLp_compactSupport_div_density {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_cont : Continuous ψ)
    (hψ_supp : HasCompactSupport ψ) :
    MemLp (fun x ↦ ψ x / normalizedGibbsDensity V β x) 2 (gibbsMeasure V β) := by
  have : IsProbabilityMeasure (gibbsMeasure V β) := isProbabilityMeasure_gibbsMeasure hV h_int
  have hcont : Continuous (fun x ↦ ψ x / normalizedGibbsDensity V β x) :=
    hψ_cont.div (continuous_normalizedGibbsDensity hV)
      fun x ↦ (normalizedGibbsDensity_pos hV h_int x).ne'
  have hsupp : HasCompactSupport (fun x ↦ ψ x / normalizedGibbsDensity V β x) :=
    hψ_supp.mono fun x hx h0 ↦ hx (by simp [h0])
  exact hcont.memLp_of_hasCompactSupport hsupp

/-- Pairing continuous linear functional against a compactly supported test function. -/
noncomputable def testPairingCLM {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (hψ_cont : Continuous ψ)
    (hψ_supp : HasCompactSupport ψ) :
    Lp ℝ 2 (gibbsMeasure V β) →L[ℝ] ℝ :=
  let hw := memLp_compactSupport_div_density hV h_int hψ_cont hψ_supp
  (innerSL ℝ (hw.toLp (fun x ↦ ψ x / normalizedGibbsDensity V β x))).comp
    (ContinuousLinearMap.id ℝ _)

private lemma testPairingCLM_apply {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (hψ_cont : Continuous ψ)
    (hψ_supp : HasCompactSupport ψ) (f : Lp ℝ 2 (gibbsMeasure V β)) :
    testPairingCLM hV h_int ψ hψ_cont hψ_supp f =
      ∫ x, (f : EuclideanSpace ℝ (Fin d) → ℝ) x * ψ x ∂volume := by
  let hw := memLp_compactSupport_div_density hV h_int hψ_cont hψ_supp
  rw [testPairingCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, real_inner_comm, MeasureTheory.L2.inner_toLp f hw,
    integral_gibbsMeasure_eq hV]
  refine integral_congr_ae (ae_of_all volume fun x ↦ ?_)
  dsimp only
  have hpos : normalizedGibbsDensity V β x ≠ 0 := (normalizedGibbsDensity_pos hV h_int x).ne'
  rw [real_inner_eq_re_inner, RCLike.inner_apply, RCLike.conj_to_real, RCLike.re_to_real]
  field_simp [hpos]

/-- Coordinate pairing continuous linear functional on $L^2(\mu; \mathbb{R}^d)$. -/
noncomputable def testVecPairingCLM {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (hψ_cont : Continuous ψ)
    (hψ_supp : HasCompactSupport ψ) (i : Fin d) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 (gibbsMeasure V β) →L[ℝ] ℝ :=
  (testPairingCLM hV h_int ψ hψ_cont hψ_supp).comp
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLpL 2 (gibbsMeasure V β))

private lemma testVecPairingCLM_apply {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (hψ_cont : Continuous ψ)
    (hψ_supp : HasCompactSupport ψ) (i : Fin d)
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2 (gibbsMeasure V β)) :
    testVecPairingCLM hV h_int ψ hψ_cont hψ_supp i g =
      ∫ x, (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x i * ψ x ∂volume := by
  rw [testVecPairingCLM, ContinuousLinearMap.comp_apply,
    testPairingCLM_apply hV h_int ψ hψ_cont hψ_supp]
  refine integral_congr_ae ?_
  filter_upwards [ae_volume_of_ae_gibbsMeasure hV h_int
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).coeFn_compLpL g)] with x hx
  rw [hx]; rfl

/-- Distributional weak-gradient residual functional on product $L^2(\mu)$ space. -/
noncomputable def weakGradFunctional {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ_cd : ContDiff ℝ ∞ φ)
    (hφ_supp : HasCompactSupport φ) (i : Fin d) :
    WithLp 2 (Lp ℝ 2 (gibbsMeasure V β) ×
      Lp (EuclideanSpace ℝ (Fin d)) 2 (gibbsMeasure V β)) →L[ℝ] ℝ :=
  (testVecPairingCLM hV h_int φ hφ_cd.continuous hφ_supp i).comp (WithLp.sndL 2 ℝ _ _) +
    (testPairingCLM hV h_int (ProbabilityTheory.eucPartial i φ)
      (ProbabilityTheory.continuous_eucPartial (hφ_cd.of_le (by simp)) i)
      (hasCompactSupport_eucPartial hφ_supp i)).comp (WithLp.fstL 2 ℝ _ _)

private lemma weakGradFunctional_apply {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ_cd : ContDiff ℝ ∞ φ)
    (hφ_supp : HasCompactSupport φ) (i : Fin d)
    (u : WithLp 2 (Lp ℝ 2 (gibbsMeasure V β) ×
      Lp (EuclideanSpace ℝ (Fin d)) 2 (gibbsMeasure V β))) :
    weakGradFunctional hV h_int φ hφ_cd hφ_supp i u =
      ∫ x, ((WithLp.ofLp u).2 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x i *
        φ x ∂volume +
      ∫ x, ((WithLp.ofLp u).1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
        ProbabilityTheory.eucPartial i φ x ∂volume := by
  rw [weakGradFunctional, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, WithLp.sndL_apply, WithLp.fstL_apply,
    testVecPairingCLM_apply, testPairingCLM_apply]
  rfl

/-- Closed submodule of `WithLp 2 (Lp ℝ 2 (gibbsMeasure V β) × Lp (EuclideanSpace ℝ (Fin d)) 2
(gibbsMeasure V β))` consisting of pairs $(f, g)$ satisfying the weak gradient integration-by-parts
identity $\int g_i \varphi\,\mathrm{d}x + \int f \partial_i \varphi\,\mathrm{d}x = 0$. -/
def weightedH1Submodule (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume) :
    Submodule ℝ
      (WithLp 2 (Lp ℝ 2 (gibbsMeasure V β) ×
        Lp (EuclideanSpace ℝ (Fin d)) 2 (gibbsMeasure V β))) :=
  ⨅ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : ContDiff ℝ ∞ φ ∧ HasCompactSupport φ)
    (i : Fin d), (weakGradFunctional hV h_int φ hφ.1 hφ.2 i).ker

/-- Closedness of `weightedH1Submodule` in the product $L^2(\mu)$ Hilbert space. -/
theorem isClosed_weightedH1Submodule (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume) :
    IsClosed (weightedH1Submodule V β hV h_int : Set
      (WithLp 2 (Lp ℝ 2 (gibbsMeasure V β) ×
        Lp (EuclideanSpace ℝ (Fin d)) 2 (gibbsMeasure V β)))) := by
  rw [weightedH1Submodule]
  simp only [Submodule.coe_iInf]
  exact isClosed_iInter fun φ ↦ isClosed_iInter fun hφ ↦ isClosed_iInter fun i ↦
    (weakGradFunctional hV h_int φ hφ.1 hφ.2 i).isClosed_ker

/-- Membership characterization for `weightedH1Submodule`. -/
theorem mem_weightedH1Submodule_iff {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    {hV : Continuous V} {h_int : Integrable (gibbsDensity V β) volume}
    {u : WithLp 2 (Lp ℝ 2 (gibbsMeasure V β) ×
      Lp (EuclideanSpace ℝ (Fin d)) 2 (gibbsMeasure V β))} :
    u ∈ weightedH1Submodule V β hV h_int ↔
      HasWeakGrad ((WithLp.ofLp u).1 : EuclideanSpace ℝ (Fin d) → ℝ)
        ((WithLp.ofLp u).2 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
  simp only [weightedH1Submodule, Submodule.mem_iInf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, weakGradFunctional_apply, HasWeakGrad, and_imp]
  refine ⟨fun h φ hφ1 hφ2 i ↦ eq_neg_of_add_eq_zero_left (h φ hφ1 hφ2 i),
    fun h φ hφ1 hφ2 i ↦ ?_⟩
  rw [h φ hφ1 hφ2 i, neg_add_cancel]

/-- Weighted Sobolev Hilbert space $H^1(\mu)$ for the invariant Gibbs probability measure
$\mu = \mathrm{gibbsMeasure}\,V\,\beta$. -/
abbrev WeightedH1 (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume) : Type :=
  Subtype (· ∈ weightedH1Submodule V β hV h_int)

instance instCompleteSpaceWeightedH1 (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume) :
    CompleteSpace (WeightedH1 V β hV h_int) :=
  (isClosed_weightedH1Submodule V β hV h_int).completeSpace_coe

/-- Underlying $L^2(\mu)$ function component of an element of `WeightedH1`. -/
def WeightedH1.val {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    {hV : Continuous V} {h_int : Integrable (gibbsDensity V β) volume}
    (u : WeightedH1 V β hV h_int) : Lp ℝ 2 (gibbsMeasure V β) :=
  (WithLp.ofLp u.1).1

/-- Underlying weak-gradient $L^2(\mu; \mathbb{R}^d)$ component of an element of `WeightedH1`. -/
def WeightedH1.grad {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    {hV : Continuous V} {h_int : Integrable (gibbsDensity V β) volume}
    (u : WeightedH1 V β hV h_int) : Lp (EuclideanSpace ℝ (Fin d)) 2 (gibbsMeasure V β) :=
  (WithLp.ofLp u.1).2

/-- Extensionality for `WeightedH1`: two elements are equal iff their `.val` and `.grad`
components coincide in $L^2(\mu)$. -/
@[ext]
theorem WeightedH1.ext {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    {hV : Continuous V} {h_int : Integrable (gibbsDensity V β) volume}
    {u v : WeightedH1 V β hV h_int} (h1 : u.val = v.val) (h2 : u.grad = v.grad) : u = v := by
  ext1; exact (WithLp.equiv 2 _).injective (Prod.ext h1 h2)

/-- Inner product on `WeightedH1` expressed via `.val` and `.grad`. -/
theorem WeightedH1.inner_eq {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    {hV : Continuous V} {h_int : Integrable (gibbsDensity V β) volume}
    (u v : WeightedH1 V β hV h_int) :
    ⟪u, v⟫_ℝ = ⟪u.val, v.val⟫_ℝ + ⟪u.grad, v.grad⟫_ℝ :=
  rfl

/-- Squared norm on `WeightedH1` expressed via `.val` and `.grad`. -/
theorem WeightedH1.norm_sq_eq {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    {hV : Continuous V} {h_int : Integrable (gibbsDensity V β) volume}
    (u : WeightedH1 V β hV h_int) :
    ‖u‖ ^ 2 = ‖u.val‖ ^ 2 + ‖u.grad‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, WeightedH1.inner_eq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- Continuous linear inclusion `WeightedH1 V β hV h_int →L[ℝ] Lp ℝ 2 (gibbsMeasure V β)`. -/
def WeightedH1.incl (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume) :
    WeightedH1 V β hV h_int →L[ℝ] Lp ℝ 2 (gibbsMeasure V β) :=
  (WithLp.fstL 2 ℝ (Lp ℝ 2 (gibbsMeasure V β))
    (Lp (EuclideanSpace ℝ (Fin d)) 2 (gibbsMeasure V β))).comp
    (weightedH1Submodule V β hV h_int).subtypeL

/-- Pointwise evaluation of `WeightedH1.incl`. -/
@[simp, grind =]
theorem WeightedH1.incl_apply {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    {hV : Continuous V} {h_int : Integrable (gibbsDensity V β) volume}
    (u : WeightedH1 V β hV h_int) :
    WeightedH1.incl V β hV h_int u = u.val :=
  rfl

/-- Continuous linear weak-gradient map
`WeightedH1 V β hV h_int →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (gibbsMeasure V β)`. -/
def WeightedH1.gradCLM (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume) :
    WeightedH1 V β hV h_int →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2 (gibbsMeasure V β) :=
  (WithLp.sndL 2 ℝ (Lp ℝ 2 (gibbsMeasure V β))
    (Lp (EuclideanSpace ℝ (Fin d)) 2 (gibbsMeasure V β))).comp
    (weightedH1Submodule V β hV h_int).subtypeL

/-- Pointwise evaluation of `WeightedH1.gradCLM`. -/
@[simp, grind =]
theorem WeightedH1.gradCLM_apply {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    {hV : Continuous V} {h_int : Integrable (gibbsDensity V β) volume}
    (u : WeightedH1 V β hV h_int) :
    WeightedH1.gradCLM V β hV h_int u = u.grad :=
  rfl

private lemma locallyIntegrable_of_memLp_gibbs {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : MemLp f 2 (gibbsMeasure V β)) :
    LocallyIntegrable f volume := by
  have : IsProbabilityMeasure (gibbsMeasure V β) := isProbabilityMeasure_gibbsMeasure hV h_int
  have hf1 : Integrable f (gibbsMeasure V β) := hf.integrable one_le_two
  rw [gibbsMeasure_def, ProbabilityTheory.lebesgueDensityMeasure_def] at hf1
  have hρ_cont : Continuous (fun x ↦ (gibbsPartition V β)⁻¹ * gibbsDensity V β x) :=
    continuous_const.mul (continuous_gibbsDensity hV)
  have hρ_pos : ∀ x, 0 < (gibbsPartition V β)⁻¹ * gibbsDensity V β x :=
    normalizedGibbsDensity_pos hV h_int
  have hf_vol : Integrable (fun x ↦ ((gibbsPartition V β)⁻¹ * gibbsDensity V β x) • f x)
      volume :=
    (TauCeti.Probability.integrable_withDensity_ofReal_iff hρ_cont.measurable.aemeasurable
      (ae_of_all volume fun x ↦ (hρ_pos x).le)).mp hf1
  refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact integrableOn_empty
  · obtain ⟨x₀, _hx₀, hmin⟩ := hK.exists_isMinOn hKne hρ_cont.continuousOn
    set c : ℝ := (gibbsPartition V β)⁻¹ * gibbsDensity V β x₀
    have hc_pos : 0 < c := hρ_pos x₀
    have hf_rest : Integrable (fun x ↦ ((gibbsPartition V β)⁻¹ * gibbsDensity V β x) • f x)
        (volume.restrict K) := hf_vol.integrableOn
    refine (hf_rest.norm.const_mul c⁻¹).mono'
      (hf.aestronglyMeasurable.mono_ac (ac_volume_gibbsMeasure hV h_int)).restrict ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    have hcx : c ≤ (gibbsPartition V β)⁻¹ * gibbsDensity V β x := hmin hx
    rw [norm_smul, Real.norm_of_nonneg (hρ_pos x).le]
    calc ‖f x‖ = c⁻¹ * (c * ‖f x‖) := by field_simp [hc_pos.ne']
      _ ≤ c⁻¹ * (((gibbsPartition V β)⁻¹ * gibbsDensity V β x) * ‖f x‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcx (norm_nonneg _))
            (inv_nonneg.mpr hc_pos.le)

private noncomputable def mollifierBump (d n : ℕ) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨((n : ℝ) + 2)⁻¹, ((n : ℝ) + 1)⁻¹, by positivity,
    inv_strictAnti₀ (by positivity) (by linarith)⟩

private lemma tendsto_mollifierBump_rOut (d : ℕ) :
    Tendsto (fun n : ℕ ↦ (mollifierBump d n).rOut) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma mollifierBump_ratio (d n : ℕ) :
    (mollifierBump d n).rOut ≤ 2 * (mollifierBump d n).rIn := by
  change ((n : ℝ) + 1)⁻¹ ≤ 2 * ((n : ℝ) + 2)⁻¹
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ h1 h2]
  linarith

private lemma ae_zero_of_integral_mul_test_eq_zero {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_loc : LocallyIntegrable h volume)
    (hzero : ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, h x * φ x ∂volume = 0) :
    h =ᵐ[volume] 0 := by
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := mollifierBump d) (μ := volume) (tendsto_mollifierBump_rOut d)
    (Eventually.of_forall (mollifierBump_ratio d)) hh_loc
  filter_upwards [hae] with x₀ hx₀
  have hconv_zero : ∀ n : ℕ,
      ((mollifierBump d n).normed volume ⋆[lsmul ℝ ℝ, volume] h) x₀ = 0 := fun n ↦ by
    rw [MeasureTheory.convolution_eq_swap]
    let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (mollifierBump d n).normed volume (x₀ - y)
    have hφ_cd : ContDiff ℝ ∞ φ :=
      ((mollifierBump d n).contDiff_normed (n := (⊤ : ℕ∞))).comp (contDiff_const.sub contDiff_id)
    have hφ_supp : HasCompactSupport φ :=
      (mollifierBump d n).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x₀)
    have heq : (fun y ↦ (lsmul ℝ ℝ ((mollifierBump d n).normed volume (x₀ - y))) (h y)) =
        fun y ↦ h y * φ y := by
      ext y; simp [φ, mul_comm]
    rw [heq]
    exact hzero φ hφ_cd hφ_supp
  simp_rw [hconv_zero] at hx₀
  exact tendsto_nhds_unique hx₀ tendsto_const_nhds

/-- Injectivity of the inclusion `WeightedH1.incl V β hV h_int`: weak gradients in
$\mathcal{D}'(\mathbb{R}^d)$ are uniquely determined by the underlying $L^2(\mu)$ function. -/
theorem WeightedH1.injective_incl (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume) :
    Function.Injective (WeightedH1.incl V β hV h_int) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  rw [WeightedH1.incl_apply] at hu
  have hu_weak := (mem_weightedH1Submodule_iff).mp u.2
  change HasWeakGrad (u.val : EuclideanSpace ℝ (Fin d) → ℝ)
    (u.grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) at hu_weak
  have hval_vol : (u.val : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] 0 := by
    refine ae_volume_of_ae_gibbsMeasure hV h_int ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (gibbsMeasure V β)] with x hx
    rw [hu, hx]
  have hgrad_zero : u.grad = 0 := by
    have hcoord : ∀ i : Fin d,
        (fun x ↦ (u.grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x i) =ᵐ[
          gibbsMeasure V β] 0 := by
      intro i
      have hi_loc : LocallyIntegrable
          (fun x ↦ (u.grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x i) volume :=
        locallyIntegrable_of_memLp_gibbs hV h_int
          ((Lp.memLp u.grad).continuousLinearMap_comp
            (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
      have hi_vol : (fun x ↦ (u.grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x i)
          =ᵐ[volume] 0 := by
        refine ae_zero_of_integral_mul_test_eq_zero hi_loc fun φ hφ_cd hφ_supp ↦ ?_
        rw [hu_weak φ hφ_cd hφ_supp i]
        have hcongr : (fun x ↦ (u.val : EuclideanSpace ℝ (Fin d) → ℝ) x *
            ProbabilityTheory.eucPartial i φ x) =ᵐ[volume] 0 := by
          filter_upwards [hval_vol] with x hx
          simp [hx]
        rw [integral_congr_ae hcongr]
        simp
      exact (withDensity_absolutelyContinuous volume _).ae_le hi_vol
    refine Lp.ext ?_
    filter_upwards [ae_all_iff.mpr hcoord,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2 (gibbsMeasure V β)] with x hx h0
    rw [h0]
    ext i
    exact hx i
  exact WeightedH1.ext hu hgrad_zero

/-- Embed a $C^1$ function $f$ with $f \in L^2(\mu)$ and $\nabla f \in L^2(\mu; \mathbb{R}^d)$ into
`WeightedH1 V β hV h_int`. -/
def WeightedH1.ofSmooth {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 1 f)
    (hf_mem : MemLp f 2 (gibbsMeasure V β))
    (hf_grad : MemLp (ProbabilityTheory.eucGrad f) 2 (gibbsMeasure V β)) :
    WeightedH1 V β hV h_int :=
  ⟨WithLp.toLp 2 (hf_mem.toLp f, hf_grad.toLp (ProbabilityTheory.eucGrad f)), by
    rw [mem_weightedH1Submodule_iff]
    intro φ hφ_cd hφ_supp i
    have h1 : (fun x ↦ (hf_grad.toLp (ProbabilityTheory.eucGrad f) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x i * φ x) =ᵐ[volume]
        fun x ↦ ProbabilityTheory.eucGrad f x i * φ x := by
      filter_upwards [ae_volume_of_ae_gibbsMeasure hV h_int hf_grad.coeFn_toLp] with x hx
      rw [hx]
    have h2 : (fun x ↦ (hf_mem.toLp f : EuclideanSpace ℝ (Fin d) → ℝ) x *
        ProbabilityTheory.eucPartial i φ x) =ᵐ[volume]
        fun x ↦ f x * ProbabilityTheory.eucPartial i φ x := by
      filter_upwards [ae_volume_of_ae_gibbsMeasure hV h_int hf_mem.coeFn_toLp] with x hx
      rw [hx]
    rw [integral_congr_ae h1, integral_congr_ae h2]
    exact hasWeakGrad_of_contDiff hf φ hφ_cd hφ_supp i⟩

/-- `.val` component of `WeightedH1.ofSmooth`. -/
@[simp, grind =]
theorem WeightedH1.ofSmooth_val {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 1 f)
    (hf_mem : MemLp f 2 (gibbsMeasure V β))
    (hf_grad : MemLp (ProbabilityTheory.eucGrad f) 2 (gibbsMeasure V β)) :
    (WeightedH1.ofSmooth hV h_int f hf hf_mem hf_grad).val = hf_mem.toLp f :=
  rfl

/-- `.grad` component of `WeightedH1.ofSmooth`. -/
@[simp, grind =]
theorem WeightedH1.ofSmooth_grad {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 1 f)
    (hf_mem : MemLp f 2 (gibbsMeasure V β))
    (hf_grad : MemLp (ProbabilityTheory.eucGrad f) 2 (gibbsMeasure V β)) :
    (WeightedH1.ofSmooth hV h_int f hf hf_mem hf_grad).grad =
      hf_grad.toLp (ProbabilityTheory.eucGrad f) :=
  rfl

/-- Dense range of `WeightedH1.incl` in $L^2(\mu)$, proved via smooth compactly supported
approximation in $L^2(\mu)$. -/
theorem WeightedH1.denseRange_incl (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume) :
    DenseRange (WeightedH1.incl V β hV h_int) := by
  let μ := gibbsMeasure V β
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure hV h_int
  have hdense := MeasureTheory.Lp.dense_hasCompactSupport_contDiff (E := EuclideanSpace ℝ (Fin d))
    (F := ℝ) (μ := μ) (p := 2) ENNReal.ofNat_ne_top
  intro f
  have hf_mem := hdense f
  rw [Metric.mem_closure_iff] at hf_mem ⊢
  intro ε hε
  obtain ⟨y, ⟨g, hyg, hg_supp, hg_cd⟩, hy_dist⟩ := hf_mem ε hε
  have hg1 : ContDiff ℝ 1 g := hg_cd.of_le (by simp)
  have hg_mem : MemLp g 2 μ := hg1.continuous.memLp_of_hasCompactSupport hg_supp
  have hg_grad_supp : HasCompactSupport (ProbabilityTheory.eucGrad g) := by
    refine HasCompactSupport.of_support_subset_isCompact hg_supp.isCompact fun x hx ↦ ?_
    by_contra hx_mem
    have hzero : g =ᶠ[𝓝 x] 0 := eventuallyEq_of_mem
      (hg_supp.isClosed.isOpen_compl.mem_nhds hx_mem) fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
    exact hx (by rw [ProbabilityTheory.eucGrad_def]; simp [hzero.fderiv_eq])
  have hg_grad : MemLp (ProbabilityTheory.eucGrad g) 2 μ :=
    (ProbabilityTheory.continuous_eucGrad hg1).memLp_of_hasCompactSupport hg_grad_supp
  refine ⟨_, ⟨WeightedH1.ofSmooth hV h_int g hg1 hg_mem hg_grad, rfl⟩, ?_⟩
  have hy_eq : WeightedH1.incl V β hV h_int (WeightedH1.ofSmooth hV h_int g hg1 hg_mem hg_grad) =
      y := by
    rw [WeightedH1.incl_apply, WeightedH1.ofSmooth_val]
    exact Lp.ext (hg_mem.coeFn_toLp.trans hyg.symm)
  rwa [hy_eq]

/-- Constant unit function $1 \in L^2(\mathrm{gibbsMeasure}\,V\,\beta)$. -/
def constOneGibbsLp (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume) :
    Lp ℝ 2 (gibbsMeasure V β) :=
  have : IsProbabilityMeasure (gibbsMeasure V β) := isProbabilityMeasure_gibbsMeasure hV h_int
  (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))

/-- Almost-everywhere pointwise value of `constOneGibbsLp`. -/
theorem coeFn_constOneGibbsLp (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume) :
    (constOneGibbsLp V β hV h_int : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[gibbsMeasure V β]
      fun _ ↦ (1 : ℝ) := by
  have : IsProbabilityMeasure (gibbsMeasure V β) := isProbabilityMeasure_gibbsMeasure hV h_int
  exact (memLp_const (1 : ℝ)).coeFn_toLp

/-- Norm of `constOneGibbsLp` equals `1`. -/
@[simp]
theorem norm_constOneGibbsLp (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume) :
    ‖constOneGibbsLp V β hV h_int‖ = 1 := by
  have : IsProbabilityMeasure (gibbsMeasure V β) := isProbabilityMeasure_gibbsMeasure hV h_int
  have hsq : ‖constOneGibbsLp V β hV h_int‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    have hcongr : (fun x ↦ ⟪(constOneGibbsLp V β hV h_int : EuclideanSpace ℝ (Fin d) → ℝ) x,
        (constOneGibbsLp V β hV h_int : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ) =ᵐ[gibbsMeasure V β]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [coeFn_constOneGibbsLp V β hV h_int] with x hx
      rw [hx, RCLike.inner_apply, RCLike.conj_to_real, mul_one]
    rw [integral_congr_ae hcongr]; simp
  nlinarith [norm_nonneg (constOneGibbsLp V β hV h_int)]

/-- Inner product with `constOneGibbsLp` equals the expectation under `gibbsMeasure V β`. -/
theorem inner_constOneGibbsLp_left (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    (f : Lp ℝ 2 (gibbsMeasure V β)) :
    ⟪constOneGibbsLp V β hV h_int, f⟫_ℝ = ∫ x, f x ∂(gibbsMeasure V β) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_constOneGibbsLp V β hV h_int] with x hx
  rw [hx, RCLike.inner_apply, RCLike.conj_to_real, mul_one]

/-- Constant unit function $\mathbf{1} \in H^1(\mu)$ with `.val = constOneGibbsLp` and
`.grad = 0`. -/
def WeightedH1.constOne (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume) :
    WeightedH1 V β hV h_int :=
  WeightedH1.ofSmooth hV h_int (fun _ ↦ (1 : ℝ)) contDiff_const
    (by have : IsProbabilityMeasure (gibbsMeasure V β) :=
          isProbabilityMeasure_gibbsMeasure hV h_int
        exact memLp_const (1 : ℝ))
    (by have : IsProbabilityMeasure (gibbsMeasure V β) :=
          isProbabilityMeasure_gibbsMeasure hV h_int
        have h0 : ProbabilityTheory.eucGrad (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) =
            (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
          funext (ProbabilityTheory.eucGrad_const (1 : ℝ))
        rw [h0]
        exact memLp_const (0 : EuclideanSpace ℝ (Fin d)))

/-- `.val` component of `WeightedH1.constOne`. -/
@[simp, grind =]
theorem WeightedH1.constOne_val (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume) :
    (WeightedH1.constOne V β hV h_int).val = constOneGibbsLp V β hV h_int :=
  rfl

/-- `.grad` component of `WeightedH1.constOne`. -/
@[simp, grind =]
theorem WeightedH1.constOne_grad (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume) :
    (WeightedH1.constOne V β hV h_int).grad = 0 := by
  have : IsProbabilityMeasure (gibbsMeasure V β) := isProbabilityMeasure_gibbsMeasure hV h_int
  rw [WeightedH1.constOne, WeightedH1.ofSmooth_grad]
  refine Lp.ext ?_
  have h0 : ProbabilityTheory.eucGrad (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) =
      (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
    funext (ProbabilityTheory.eucGrad_const (1 : ℝ))
  have hmem : MemLp (ProbabilityTheory.eucGrad
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))) 2 (gibbsMeasure V β) := by
    rw [h0]; exact memLp_const (0 : EuclideanSpace ℝ (Fin d))
  filter_upwards [hmem.coeFn_toLp,
    Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2 (gibbsMeasure V β)] with x hx1 hx2
  rw [hx1, hx2, h0]

/-- Dirichlet bilinear form $\mathcal{E}(u, v) = \beta^{-1} \langle \nabla u, \nabla v
\rangle_{L^2(\mu)}$ on $H^1(\mu)$. -/
def WeightedH1.dirichletForm {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    {hV : Continuous V} {h_int : Integrable (gibbsDensity V β) volume}
    (u v : WeightedH1 V β hV h_int) : ℝ := β⁻¹ * ⟪u.grad, v.grad⟫_ℝ

/-- Definitional unfolding of `WeightedH1.dirichletForm`. -/
theorem WeightedH1.dirichletForm_def {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    {hV : Continuous V} {h_int : Integrable (gibbsDensity V β) volume}
    (u v : WeightedH1 V β hV h_int) :
    WeightedH1.dirichletForm u v = β⁻¹ * ⟪u.grad, v.grad⟫_ℝ := rfl

/-- Dirichlet energy $\mathcal{E}(u) = \beta^{-1} \|\nabla u\|_{L^2(\mu)}^2$ on $H^1(\mu)$. -/
def WeightedH1.dirichletEnergy {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    {hV : Continuous V} {h_int : Integrable (gibbsDensity V β) volume}
    (u : WeightedH1 V β hV h_int) : ℝ := β⁻¹ * ‖u.grad‖ ^ 2

/-- Definitional unfolding of `WeightedH1.dirichletEnergy`. -/
theorem WeightedH1.dirichletEnergy_def {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    {hV : Continuous V} {h_int : Integrable (gibbsDensity V β) volume}
    (u : WeightedH1 V β hV h_int) :
    WeightedH1.dirichletEnergy u = β⁻¹ * ‖u.grad‖ ^ 2 := rfl

/-- `dirichletForm u u = dirichletEnergy u`. -/
@[simp, grind =]
theorem WeightedH1.dirichletForm_self {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    {hV : Continuous V} {h_int : Integrable (gibbsDensity V β) volume}
    (u : WeightedH1 V β hV h_int) :
    WeightedH1.dirichletForm u u = WeightedH1.dirichletEnergy u := by
  rw [WeightedH1.dirichletForm_def, WeightedH1.dirichletEnergy_def, real_inner_self_eq_norm_sq]

/-- Symmetry of `WeightedH1.dirichletForm`. -/
theorem WeightedH1.dirichletForm_comm {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    {hV : Continuous V} {h_int : Integrable (gibbsDensity V β) volume}
    (u v : WeightedH1 V β hV h_int) :
    WeightedH1.dirichletForm u v = WeightedH1.dirichletForm v u := by
  rw [WeightedH1.dirichletForm_def, WeightedH1.dirichletForm_def, real_inner_comm]

/-- Nonnegativity of `WeightedH1.dirichletEnergy` for `0 ≤ β`. -/
theorem WeightedH1.dirichletEnergy_nonneg {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    (hβ : 0 ≤ β) {hV : Continuous V} {h_int : Integrable (gibbsDensity V β) volume}
    (u : WeightedH1 V β hV h_int) :
    0 ≤ WeightedH1.dirichletEnergy u := mul_nonneg (inv_nonneg.mpr hβ) (sq_nonneg _)

/-- `dirichletEnergy` of `WeightedH1.ofSmooth` agrees with `generatorEnergy`. -/
theorem WeightedH1.dirichletEnergy_ofSmooth_eq {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 1 f)
    (hf_mem : MemLp f 2 (gibbsMeasure V β))
    (hf_grad : MemLp (ProbabilityTheory.eucGrad f) 2 (gibbsMeasure V β)) :
    WeightedH1.dirichletEnergy (WeightedH1.ofSmooth hV h_int f hf hf_mem hf_grad) =
      generatorEnergy V β f := by
  rw [WeightedH1.dirichletEnergy_def, WeightedH1.ofSmooth_grad, generatorEnergy_def]
  congr 1; rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_toLp _ hf_grad]
  refine integral_congr_ae ?_
  filter_upwards [hf_grad.coeFn_toLp] with x hx; rw [hx, real_inner_self_eq_norm_sq]

/-- Shifted coercive continuous bilinear form
$B(u, v) = \mathcal{E}(u, v) + \langle u, v \rangle_{L^2(\mu)}$ on `WeightedH1 V β hV h_int`. -/
def WeightedH1.shiftedForm (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume) :
    WeightedH1 V β hV h_int →L[ℝ] WeightedH1 V β hV h_int →L[ℝ] ℝ :=
  β⁻¹ • ContinuousLinearMap.bilinearComp (innerSL ℝ) (WeightedH1.gradCLM V β hV h_int)
      (WeightedH1.gradCLM V β hV h_int) +
    ContinuousLinearMap.bilinearComp (innerSL ℝ) (WeightedH1.incl V β hV h_int)
      (WeightedH1.incl V β hV h_int)

/-- Pointwise evaluation of `WeightedH1.shiftedForm`. -/
@[simp, grind =]
theorem WeightedH1.shiftedForm_apply {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    (u v : WeightedH1 V β hV h_int) :
    WeightedH1.shiftedForm V β hV h_int u v =
      WeightedH1.dirichletForm u v + ⟪u.val, v.val⟫_ℝ := by
  simp [WeightedH1.shiftedForm, WeightedH1.dirichletForm]

/-- Symmetry of `WeightedH1.shiftedForm`. -/
theorem WeightedH1.shiftedForm_comm {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    (u v : WeightedH1 V β hV h_int) :
    WeightedH1.shiftedForm V β hV h_int u v = WeightedH1.shiftedForm V β hV h_int v u := by
  rw [WeightedH1.shiftedForm_apply, WeightedH1.shiftedForm_apply,
    WeightedH1.dirichletForm_comm, real_inner_comm]

/-- Coercivity of `WeightedH1.shiftedForm` with constant `min β⁻¹ 1 > 0` for `0 < β`. -/
theorem WeightedH1.isCoercive_shiftedForm (V : EuclideanSpace ℝ (Fin d) → ℝ) {β : ℝ}
    (hβ : 0 < β) (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume) :
    IsCoercive (WeightedH1.shiftedForm V β hV h_int) := by
  refine ⟨min β⁻¹ 1, lt_min (inv_pos.mpr hβ) zero_lt_one, fun u ↦ ?_⟩
  rw [WeightedH1.shiftedForm_apply, WeightedH1.dirichletForm_self,
    WeightedH1.dirichletEnergy_def, real_inner_self_eq_norm_sq, mul_assoc, ← sq,
    WeightedH1.norm_sq_eq]
  have h1 : min β⁻¹ 1 * ‖u.val‖ ^ 2 ≤ ‖u.val‖ ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) (min_le_right _ _)
  linarith [mul_le_mul_of_nonneg_right (min_le_left β⁻¹ 1) (sq_nonneg ‖u.grad‖)]

private noncomputable def cutoffBump (d : ℕ) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1, 2, zero_lt_one, one_lt_two⟩

private lemma cutoffBump_rOut (d : ℕ) : (cutoffBump d).rOut = 2 := rfl

private noncomputable def cutoffScale (d R : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (((R : ℝ) + 1)⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))

private noncomputable def smoothCutoff (d R : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  cutoffBump d (cutoffScale d R x)

private lemma smoothCutoff_contDiff (d R : ℕ) : ContDiff ℝ ∞ (smoothCutoff d R) :=
  ((cutoffBump d).contDiff (n := (⊤ : ℕ∞))).comp (cutoffScale d R).contDiff

private lemma smoothCutoff_nonneg (d R : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ smoothCutoff d R x := ContDiffBump.nonneg _

private lemma smoothCutoff_le_one (d R : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    smoothCutoff d R x ≤ 1 := ContDiffBump.le_one _

private lemma smoothCutoff_eq_one (d R : ℕ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ ≤ (R : ℝ) + 1) : smoothCutoff d R x = 1 := by
  refine (cutoffBump d).one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, cutoffScale, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < (R : ℝ) + 1)]
  exact inv_mul_le_one_of_le₀ hx (by positivity)

private lemma smoothCutoff_eq_zero (d R : ℕ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : 2 * ((R : ℝ) + 1) ≤ ‖x‖) : smoothCutoff d R x = 0 := by
  refine (cutoffBump d).zero_of_le_dist ?_
  rw [dist_zero_right, cutoffScale, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < (R : ℝ) + 1),
    cutoffBump_rOut]
  exact (le_inv_mul_iff₀ (by positivity : (0 : ℝ) < (R : ℝ) + 1)).mpr (by linarith)

private lemma smoothCutoff_hasCompactSupport (d R : ℕ) :
    HasCompactSupport (smoothCutoff d R) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * ((R : ℝ) + 1))) fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff]; by_contra! hlt; exact hx (smoothCutoff_eq_zero d R hlt.le)

private lemma tendsto_smoothCutoff (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun R : ℕ ↦ smoothCutoff d R x) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with R hR
  exact (smoothCutoff_eq_one d R
    ((Nat.le_ceil ‖x‖).trans ((Nat.cast_le.mpr hR).trans (by linarith)))).symm

private lemma exists_bound_eucGrad_smoothCutoff (d : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (R : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      ‖ProbabilityTheory.eucGrad (smoothCutoff d R) x‖ ≤ ((R : ℝ) + 1)⁻¹ * M := by
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 2).exists_bound_of_continuousOn
      (((cutoffBump d).contDiff (n := (⊤ : ℕ∞))).continuous_fderiv (by simp)).norm.continuousOn
  refine ⟨max M₀ 0, le_max_right M₀ 0, fun R x ↦ ?_⟩
  have hfderiv : fderiv ℝ (smoothCutoff d R) x =
      (fderiv ℝ (cutoffBump d) (cutoffScale d R x)).comp (cutoffScale d R) := by
    rw [show smoothCutoff d R = cutoffBump d ∘ cutoffScale d R from rfl,
      fderiv_comp x (((cutoffBump d).contDiffAt (n := (⊤ : ℕ∞))).differentiableAt (by simp))
        (cutoffScale d R).differentiableAt, (cutoffScale d R).fderiv]
  have hnorm_eq : ‖ProbabilityTheory.eucGrad (smoothCutoff d R) x‖ =
      ((R : ℝ) + 1)⁻¹ * ‖fderiv ℝ (cutoffBump d) (cutoffScale d R x)‖ := by
    rw [ProbabilityTheory.norm_eucGrad, hfderiv]
    have hT : (fderiv ℝ (cutoffBump d) (cutoffScale d R x)).comp (cutoffScale d R) =
        (((R : ℝ) + 1)⁻¹ : ℝ) • fderiv ℝ (cutoffBump d) (cutoffScale d R x) := by
      ext v; simp [cutoffScale]
    rw [hT, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hnorm_eq]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases hy : ‖cutoffScale d R x‖ ≤ 2
  · exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸
      hM₀ (cutoffScale d R x) (mem_closedBall_zero_iff.mpr hy)).trans (le_max_left M₀ 0))
  · push Not at hy
    have hχ0 : (cutoffBump d : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 (cutoffScale d R x)] 0 :=
      eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hy) fun z hz ↦
        (cutoffBump d).zero_of_le_dist (by simpa [dist_zero_right, cutoffBump_rOut] using hz.le)
    rw [hχ0.fderiv_eq, fderiv_zero, Pi.zero_apply, norm_zero]; exact le_max_right M₀ 0

private lemma tendsto_integral_mul_convolution
    {h₁ w : EuclideanSpace ℝ (Fin d) → ℝ} (hh₁_cont : Continuous h₁)
    {R : ℝ} (hh₁_supp : ∀ x, R < ‖x‖ → h₁ x = 0)
    (hw_loc : LocallyIntegrable w volume) :
    Tendsto (fun n : ℕ ↦
      ∫ x, h₁ x * ((mollifierBump d n).normed volume ⋆[lsmul ℝ ℝ, volume] w) x)
      atTop (𝓝 (∫ y, h₁ y * w y)) := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
    R).exists_bound_of_continuousOn hh₁_cont.continuousOn
  set M : ℝ := max M₀ 0; have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hh₁_bd : ∀ x, |h₁ x| ≤ M := fun x ↦ by
    by_cases hx : ‖x‖ ≤ R
    · exact (Real.norm_eq_abs _ ▸ hM₀ x (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left M₀ 0)
    · push Not at hx; rw [hh₁_supp x hx, abs_zero]; exact hM_nn
  let K' : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 (R + 1)
  have hK'_cpt : IsCompact K' := isCompact_closedBall 0 (R + 1)
  let g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n y ↦
    ((mollifierBump d n).normed volume ⋆[lsmul ℝ ℝ, volume] h₁) y
  have hfubini : ∀ n : ℕ,
      (∫ x, h₁ x * ((mollifierBump d n).normed volume ⋆[lsmul ℝ ℝ, volume] w) x) =
      ∫ y, g n y * w y := fun n ↦ by
    let k : EuclideanSpace ℝ (Fin d) → ℝ := (mollifierBump d n).normed volume
    have hk_cont : Continuous k := ((mollifierBump d n).contDiff_normed (n := (⊤ : ℕ∞))).continuous
    have hk_supp : HasCompactSupport k := (mollifierBump d n).hasCompactSupport_normed
    obtain ⟨Mk₀, hMk₀⟩ := hk_supp.isCompact.exists_bound_of_continuousOn hk_cont.continuousOn
    set Mk : ℝ := max Mk₀ 0
    have hMk_nn : 0 ≤ Mk := le_max_right Mk₀ 0
    have hk_bd : ∀ z, |k z| ≤ Mk := fun z ↦ by
      by_cases hz : z ∈ tsupport k
      · exact (Real.norm_eq_abs _ ▸ hMk₀ z hz).trans (le_max_left Mk₀ 0)
      · rw [image_eq_zero_of_notMem_tsupport hz, abs_zero]; exact hMk_nn
    let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun q ↦ h₁ q.1 * k (q.1 - q.2) * w q.2
    have hF_meas : AEStronglyMeasurable F (volume.prod volume) :=
      ((hh₁_cont.comp continuous_fst).mul
        (hk_cont.comp (continuous_fst.sub continuous_snd))).aestronglyMeasurable.mul
        (hw_loc.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)
    have hF_int : Integrable F (volume.prod volume) := by
      let u₁ : EuclideanSpace ℝ (Fin d) → ℝ := (closedBall 0 R).indicator fun _ ↦ M * Mk
      let u₂ : EuclideanSpace ℝ (Fin d) → ℝ := K'.indicator fun y ↦ ‖w y‖
      have hu₁ : Integrable u₁ volume := by
        rw [integrable_indicator_iff measurableSet_closedBall]
        exact integrableOn_const (hs := measure_closedBall_lt_top.ne)
      have hu₂ : Integrable u₂ volume :=
        (integrable_indicator_iff measurableSet_closedBall).mpr
          (hw_loc.integrableOn_isCompact hK'_cpt).norm
      refine (hu₁.mul_prod hu₂).mono' hF_meas (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
      dsimp only [F, u₁, u₂]
      have hnn : 0 ≤ (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun _ ↦ M * Mk) x *
          K'.indicator (fun y ↦ ‖w y‖) y :=
        mul_nonneg (indicator_nonneg (fun _ _ ↦ mul_nonneg hM_nn hMk_nn) _)
          (indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)
      by_cases hx : ‖x‖ ≤ R
      · have hxK : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R := mem_closedBall_zero_iff.mpr hx
        by_cases hxy : ‖x - y‖ ≤ 1
        · have hyK : y ∈ K' := by
            rw [mem_closedBall_zero_iff]
            have heq : y = x - (x - y) := (sub_sub_cancel x y).symm
            rw [heq]; exact (norm_sub_le _ _).trans (add_le_add hx hxy)
          rw [indicator_of_mem hxK, indicator_of_mem hyK, Real.norm_eq_abs, abs_mul, abs_mul,
            ← Real.norm_eq_abs (w y)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hh₁_bd x) (hk_bd (x - y)) (abs_nonneg _) hM_nn) (norm_nonneg _)
        · push Not at hxy
          have hk0 : k (x - y) = 0 := by
            have hdist : (mollifierBump d n).rOut ≤ dist (x - y) 0 := by
              rw [dist_zero_right]
              have hr1 : (mollifierBump d n).rOut ≤ 1 :=
                inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
              exact hr1.trans hxy.le
            dsimp only [k]
            rw [ContDiffBump.normed_def, (mollifierBump d n).zero_of_le_dist hdist, zero_div]
          simpa [hk0] using hnn
      · push Not at hx; simpa [hh₁_supp x hx] using hnn
    have h1 : (∫ x, h₁ x * ((mollifierBump d n).normed volume ⋆[lsmul ℝ ℝ, volume] w) x) =
        ∫ x, ∫ y, F (x, y) := by
      refine integral_congr_ae (ae_of_all volume fun x ↦ ?_); dsimp only
      rw [MeasureTheory.convolution_eq_swap, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all volume fun y ↦ ?_); simp [F, k, mul_assoc]
    have h2 : (∫ y, ∫ x, F (x, y)) = ∫ y, g n y * w y := by
      refine integral_congr_ae (ae_of_all volume fun y ↦ ?_); dsimp only [g]
      rw [MeasureTheory.convolution_eq_swap, ← integral_mul_const]
      refine integral_congr_ae (ae_of_all volume fun x ↦ ?_); dsimp only [F, k]
      rw [← (mollifierBump d n).normed_neg (x - y), neg_sub]; simp [mul_comm]
    rw [h1, ← integral_prod _ hF_int, integral_prod_symm _ hF_int, h2]
  simp_rw [hfubini]
  refine tendsto_integral_of_dominated_convergence
    (fun y ↦ M * K'.indicator (fun z ↦ ‖w z‖) y)
    (fun n ↦ ((mollifierBump d n).hasCompactSupport_normed.continuous_convolution_left
      (lsmul ℝ ℝ) ((mollifierBump d n).contDiff_normed (n := (⊤ : ℕ∞))).continuous
      hh₁_cont.locallyIntegrable).aestronglyMeasurable.mul hw_loc.aestronglyMeasurable)
    (((integrable_indicator_iff measurableSet_closedBall).mpr
      (hw_loc.integrableOn_isCompact hK'_cpt).norm).const_mul M)
    (fun n ↦ Eventually.of_forall fun y ↦ ?_) (Eventually.of_forall fun y ↦ ?_)
  · by_cases hy : y ∈ K'
    · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (w y)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hle : |g n y| ≤ ∫ x, (mollifierBump d n).normed volume (y - x) * M := by
        dsimp only [g]; rw [MeasureTheory.convolution_eq_swap]
        refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
          (ae_of_all volume fun _ ↦ abs_nonneg _)
          (((mollifierBump d n).integrable_normed.comp_sub_left y).mul_const M)
          (ae_of_all volume fun x ↦ ?_))
        simp only [lsmul_apply, smul_eq_mul, abs_mul,
          abs_of_nonneg ((mollifierBump d n).nonneg_normed _)]
        exact mul_le_mul_of_nonneg_left (hh₁_bd x) ((mollifierBump d n).nonneg_normed _)
      refine hle.trans_eq ?_
      rw [integral_mul_const,
        integral_sub_left_eq_self ((mollifierBump d n).normed volume) volume y,
        (mollifierBump d n).integral_normed, one_mul]
    · have hy_norm : R + 1 < ‖y‖ := by simpa [K', mem_closedBall_zero_iff, not_le] using hy
      have hg0 : g n y = 0 := by
        dsimp only [g]; rw [MeasureTheory.convolution_eq_swap]
        refine integral_eq_zero_of_ae (ae_of_all volume fun x ↦ ?_)
        by_cases hx : ‖x‖ ≤ R
        · have hdist : (mollifierBump d n).rOut ≤ dist (y - x) 0 := by
            rw [dist_zero_right]
            have hr1 : (mollifierBump d n).rOut ≤ 1 :=
              inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
            have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
              simpa only [sub_add_cancel] using norm_add_le (y - x) x
            linarith
          have hbz : (mollifierBump d n).normed volume (y - x) = 0 := by
            rw [ContDiffBump.normed_def, (mollifierBump d n).zero_of_le_dist hdist, zero_div]
          simp [hbz]
        · push Not at hx; simp [hh₁_supp x hx]
      simp only [hg0, zero_mul, norm_zero, indicator_of_notMem hy, mul_zero, le_refl]
  · exact (ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
      (tendsto_mollifierBump_rOut d) hh₁_cont y).mul_const (w y)

private lemma eucPartial_convolution_mollifier
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hweak : HasWeakGrad f g) (hf_loc : LocallyIntegrable f volume) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ProbabilityTheory.eucPartial i
      ((mollifierBump d n).normed volume ⋆[lsmul ℝ ℝ, volume] f) x =
      ((mollifierBump d n).normed volume ⋆[lsmul ℝ ℝ, volume] (fun y ↦ g y i)) x := by
  let k : EuclideanSpace ℝ (Fin d) → ℝ := (mollifierBump d n).normed volume
  have hk_cd : ContDiff ℝ 1 k :=
    ((mollifierBump d n).contDiff_normed (n := (⊤ : ℕ∞))).of_le (by simp)
  have hk_supp : HasCompactSupport k := (mollifierBump d n).hasCompactSupport_normed
  have hfderiv := hk_supp.hasFDerivAt_convolution_left (lsmul ℝ ℝ) hk_cd hf_loc x
  rw [ProbabilityTheory.eucPartial_apply, hfderiv.fderiv, MeasureTheory.convolution_eq_swap]
  let T : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ]
      ℝ →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    (lsmul ℝ ℝ).precompL (EuclideanSpace ℝ (Fin d))
  have hcont : Continuous (fun y ↦ T (fderiv ℝ k (x - y))) :=
    T.continuous.comp
      ((hk_cd.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id))
  let K : Set (EuclideanSpace ℝ (Fin d)) :=
    (Homeomorph.subLeft x) '' tsupport k
  have hK_cpt : IsCompact K :=
    hk_supp.isCompact.image (Homeomorph.subLeft x).continuous
  have hsupp_zero : ∀ y ∉ K, T (fderiv ℝ k (x - y)) = 0 := fun y hy_mem ↦ by
    have hy_sub : x - y ∉ tsupport k := fun h ↦
      hy_mem ⟨x - y, h, by simp⟩
    have hk0 : k =ᶠ[𝓝 (x - y)] 0 := eventuallyEq_of_mem
      (hk_supp.isClosed.isOpen_compl.mem_nhds hy_sub)
      fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
    rw [hk0.fderiv_eq]; simp
  have hint_clm : Integrable (fun y ↦ T (fderiv ℝ k (x - y)) (f y)) volume := by
    obtain ⟨M₀, hM₀⟩ := hK_cpt.exists_bound_of_continuousOn hcont.continuousOn
    obtain ⟨f₀, hf₀_meas, hf₀_ae⟩ := hf_loc.aestronglyMeasurable
    have hmeas : AEStronglyMeasurable (fun y ↦ T (fderiv ℝ k (x - y)) (f y)) volume :=
      (T.continuous₂.measurable.comp
        (((hk_cd.continuous_fderiv one_ne_zero).comp
          ((continuous_const (y := x)).sub continuous_id)).measurable.prodMk
          hf₀_meas.measurable)).aestronglyMeasurable.congr
        (by filter_upwards [hf₀_ae] with y hy; simp [hy])
    refine ((integrable_indicator_iff hK_cpt.measurableSet).mpr
      ((hf_loc.integrableOn_isCompact hK_cpt).norm.const_mul (max M₀ 0))).mono'
      hmeas (ae_of_all volume fun y ↦ ?_)
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((hM₀ y hy).trans (le_max_left M₀ 0)) (norm_nonneg _))
    · rw [indicator_of_notMem hy, hsupp_zero y hy, zero_apply, norm_zero]
  rw [ContinuousLinearMap.integral_apply hint_clm]
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ k (x - y)
  have hφ_cd : ContDiff ℝ ∞ φ :=
    ((mollifierBump d n).contDiff_normed (n := (⊤ : ℕ∞))).comp (contDiff_const.sub contDiff_id)
  have hφ_supp : HasCompactSupport φ := hk_supp.comp_homeomorph (Homeomorph.subLeft x)
  have hpart : ∀ y, T (fderiv ℝ k (x - y)) (f y) (EuclideanSpace.single i 1) =
      - (f y * ProbabilityTheory.eucPartial i φ y) := fun y ↦ by
    have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ x - z)
        (0 - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) y :=
      (hasFDerivAt_const x y).sub (hasFDerivAt_id y)
    have hk_at : HasFDerivAt k (fderiv ℝ k (x - y)) (x - y) :=
      (hk_cd.contDiffAt (x := x - y)).differentiableAt one_ne_zero |>.hasFDerivAt
    have hφ_fd : fderiv ℝ φ y = -(fderiv ℝ k (x - y)) := by
      change fderiv ℝ (k ∘ fun z : EuclideanSpace ℝ (Fin d) ↦ x - z) y = _
      rw [(hk_at.comp y hsub).fderiv]; ext v; simp
    rw [ProbabilityTheory.eucPartial_apply, hφ_fd, neg_apply]
    dsimp only [T]
    rw [ContinuousLinearMap.precompL_apply, lsmul_apply, smul_eq_mul]
    ring
  simp_rw [hpart, integral_neg, ← hweak φ hφ_cd hφ_supp i, MeasureTheory.convolution_eq_swap]
  refine integral_congr_ae (ae_of_all volume fun y ↦ ?_)
  dsimp only [k, φ]; simp [mul_comm]

private lemma integrable_mul_of_memLp {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {u : α → E} {v : α → F} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x ↦ ‖u x‖ * ‖v x‖) μ :=
  memLp_one_iff_integrable.mp (hu.norm.mul hv.norm)

private lemma integrable_vol_mul_of_compact_density {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    {h w : EuclideanSpace ℝ (Fin d) → ℝ} (hh_cont : Continuous h)
    {R : ℝ} (hh_supp : ∀ x, R < ‖x‖ → h x = 0)
    (hw_mem : MemLp w 2 (gibbsMeasure V β)) :
    Integrable (fun x ↦ h x * w x) volume := by
  have hh_mem : MemLp (fun x ↦ h x / normalizedGibbsDensity V β x) 2 (gibbsMeasure V β) :=
    memLp_compactSupport_div_density hV h_int hh_cont
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R) fun x hx ↦ by
          rw [mem_closedBall_zero_iff]; by_contra! hlt; exact hx (hh_supp x hlt))
  have hmul_μ := integrable_mul_of_memLp hh_mem hw_mem
  have hmeas_eq : gibbsMeasure V β =
      volume.withDensity (fun x ↦ ENNReal.ofReal (normalizedGibbsDensity V β x)) := by
    rw [gibbsMeasure_def, ProbabilityTheory.lebesgueDensityMeasure_def]; rfl
  rw [hmeas_eq, TauCeti.Probability.integrable_withDensity_ofReal_iff
    ((continuous_normalizedGibbsDensity hV).measurable.aemeasurable)
    (ae_of_all volume fun x ↦ (normalizedGibbsDensity_pos hV h_int x).le)] at hmul_μ
  refine hmul_μ.mono'
    (hh_cont.aestronglyMeasurable.mul
      (hw_mem.aestronglyMeasurable.mono_ac (ac_volume_gibbsMeasure hV h_int)))
    (ae_of_all volume fun y ↦ ?_)
  have hpos := normalizedGibbsDensity_pos hV h_int y
  rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs,
    ← Real.norm_eq_abs, norm_div, Real.norm_of_nonneg hpos.le]
  have hcancel : normalizedGibbsDensity V β y * (‖h y‖ / normalizedGibbsDensity V β y * ‖w y‖) =
      ‖h y‖ * ‖w y‖ := by
    field_simp [hpos.ne']
  rw [hcancel]

/-- Integration by parts pairing between `WeightedH1.ofSmooth` (for $C^2$ $f$ with
$f, \nabla f, \mathcal{L} f \in L^2(\mu)$) and any $v \in H^1(\mu)$:
$\mathcal{E}(\mathrm{ofSmooth}\,f, v) = \langle -\mathcal{L} f, v \rangle_{L^2(\mu)}$. -/
theorem WeightedH1.dirichletForm_ofSmooth_eq
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    {β : ℝ} (hβ : 0 < β) (h_int : Integrable (gibbsDensity V β) volume)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f)
    (hf_mem : MemLp f 2 (gibbsMeasure V β))
    (hf_grad : MemLp (ProbabilityTheory.eucGrad f) 2 (gibbsMeasure V β))
    (hf_gen : MemLp (langevinGenerator V β f) 2 (gibbsMeasure V β))
    (v : WeightedH1 V β hV.continuous h_int) :
    WeightedH1.dirichletForm
        (WeightedH1.ofSmooth hV.continuous h_int f (hf.of_le one_le_two) hf_mem hf_grad) v =
      ⟪hf_gen.neg.toLp (-langevinGenerator V β f), v.val⟫_ℝ := by
  set μ := gibbsMeasure V β
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure hV.continuous h_int
  have hweak := (mem_weightedH1Submodule_iff).mp v.2
  change HasWeakGrad (v.val : EuclideanSpace ℝ (Fin d) → ℝ)
    (v.grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) at hweak
  have hv_loc : LocallyIntegrable (v.val : EuclideanSpace ℝ (Fin d) → ℝ) volume :=
    locallyIntegrable_of_memLp_gibbs hV.continuous h_int (Lp.memLp v.val)
  have hvg_loc : ∀ i : Fin d, LocallyIntegrable
      (fun x ↦ (v.grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x i) volume :=
    fun i ↦ locallyIntegrable_of_memLp_gibbs hV.continuous h_int
      ((Lp.memLp v.grad).continuousLinearMap_comp
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
  have h_ibp_R : ∀ R : ℕ,
      ∫ x, (-langevinGenerator V β f x) * (smoothCutoff d R x * v.val x) ∂μ =
        β⁻¹ * ∫ x, (v.val x * ⟪ProbabilityTheory.eucGrad f x,
            ProbabilityTheory.eucGrad (smoothCutoff d R) x⟫_ℝ +
          smoothCutoff d R x * ⟪ProbabilityTheory.eucGrad f x,
            (v.grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x⟫_ℝ) ∂μ := by
    intro R
    have h_n : ∀ n : ℕ,
        ∫ x, (-langevinGenerator V β f x) *
            (smoothCutoff d R x *
              ((mollifierBump d n).normed volume ⋆[lsmul ℝ ℝ, volume] (v.val : _ → ℝ)) x) ∂μ =
          β⁻¹ * ∫ x, ⟪ProbabilityTheory.eucGrad f x,
            ProbabilityTheory.eucGrad (fun y ↦ smoothCutoff d R y *
              ((mollifierBump d n).normed volume ⋆[lsmul ℝ ℝ, volume] (v.val : _ → ℝ)) y)
              x⟫_ℝ ∂μ := by
      intro n
      let wn : EuclideanSpace ℝ (Fin d) → ℝ :=
        (mollifierBump d n).normed volume ⋆[lsmul ℝ ℝ, volume] (v.val : _ → ℝ)
      have hwn_cd : ContDiff ℝ ∞ wn :=
        (mollifierBump d n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
          ((mollifierBump d n).contDiff_normed (n := (⊤ : ℕ∞))) hv_loc
      let gn : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ smoothCutoff d R y * wn y
      have hgn_cd : ContDiff ℝ 1 gn :=
        ((smoothCutoff_contDiff d R).of_le (by simp)).mul (hwn_cd.of_le (by simp))
      have hgn_supp : HasCompactSupport gn := (smoothCutoff_hasCompactSupport d R).mul_right
      have hgn_grad_supp : HasCompactSupport (ProbabilityTheory.eucGrad gn) := by
        refine HasCompactSupport.of_support_subset_isCompact hgn_supp.isCompact fun x hx ↦ ?_
        by_contra hx_mem
        have hzero : gn =ᶠ[𝓝 x] 0 := eventuallyEq_of_mem
          (hgn_supp.isClosed.isOpen_compl.mem_nhds hx_mem)
          fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
        exact hx (by rw [ProbabilityTheory.eucGrad_def]; simp [hzero.fderiv_eq])
      exact integral_neg_langevinGenerator_mul_eq hV hβ h_int hf hgn_cd hf_grad hf_gen
        (hgn_cd.continuous.memLp_of_hasCompactSupport hgn_supp)
        ((ProbabilityTheory.continuous_eucGrad hgn_cd).memLp_of_hasCompactSupport hgn_grad_supp)
    have hlhs : Tendsto (fun n : ℕ ↦
        ∫ x, (-langevinGenerator V β f x) *
          (smoothCutoff d R x *
            ((mollifierBump d n).normed volume ⋆[lsmul ℝ ℝ, volume] (v.val : _ → ℝ)) x) ∂μ)
        atTop (𝓝 (∫ x, (-langevinGenerator V β f x) * (smoothCutoff d R x * v.val x) ∂μ)) := by
      let h₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
        normalizedGibbsDensity V β x * (-langevinGenerator V β f x) * smoothCutoff d R x
      have hh₁_cont : Continuous h₁ :=
        ((continuous_normalizedGibbsDensity hV.continuous).mul
          (continuous_langevinGenerator (hV.of_le one_le_two) hf).neg).mul
          (smoothCutoff_contDiff d R).continuous
      have hh₁_supp : ∀ x, 2 * ((R : ℝ) + 1) < ‖x‖ → h₁ x = 0 := fun x hx ↦ by
        simp [h₁, smoothCutoff_eq_zero d R hx.le]
      have ht := tendsto_integral_mul_convolution hh₁_cont hh₁_supp hv_loc
      have hrew_n : ∀ n : ℕ,
          (∫ x, (-langevinGenerator V β f x) *
            (smoothCutoff d R x *
              ((mollifierBump d n).normed volume ⋆[lsmul ℝ ℝ, volume] (v.val : _ → ℝ)) x) ∂μ) =
          ∫ x, h₁ x *
            ((mollifierBump d n).normed volume ⋆[lsmul ℝ ℝ, volume] (v.val : _ → ℝ)) x := by
        intro n; rw [integral_gibbsMeasure_eq hV.continuous]
        refine integral_congr_ae (ae_of_all volume fun x ↦ ?_); dsimp only [h₁]; ring
      have hrew_lim :
          (∫ x, (-langevinGenerator V β f x) * (smoothCutoff d R x * v.val x) ∂μ) =
          ∫ x, h₁ x * v.val x := by
        rw [integral_gibbsMeasure_eq hV.continuous]
        refine integral_congr_ae (ae_of_all volume fun x ↦ ?_); dsimp only [h₁]; ring
      simpa only [hrew_n, hrew_lim] using ht
    have hrhs : Tendsto (fun n : ℕ ↦
        β⁻¹ * ∫ x, ⟪ProbabilityTheory.eucGrad f x,
          ProbabilityTheory.eucGrad (fun y ↦ smoothCutoff d R y *
            ((mollifierBump d n).normed volume ⋆[lsmul ℝ ℝ, volume] (v.val : _ → ℝ)) y)
            x⟫_ℝ ∂μ)
        atTop (𝓝 (β⁻¹ * ∫ x, (v.val x * ⟪ProbabilityTheory.eucGrad f x,
            ProbabilityTheory.eucGrad (smoothCutoff d R) x⟫_ℝ +
          smoothCutoff d R x * ⟪ProbabilityTheory.eucGrad f x,
            (v.grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x⟫_ℝ) ∂μ)) := by
      refine tendsto_const_nhds.mul ?_
      let h₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
        normalizedGibbsDensity V β x * ⟪ProbabilityTheory.eucGrad f x,
          ProbabilityTheory.eucGrad (smoothCutoff d R) x⟫_ℝ
      have hh₂_cont : Continuous h₂ :=
        (continuous_normalizedGibbsDensity hV.continuous).mul
          ((ProbabilityTheory.continuous_eucGrad (hf.of_le one_le_two)).inner
            (ProbabilityTheory.continuous_eucGrad ((smoothCutoff_contDiff d R).of_le (by simp))))
      have hh₂_supp : ∀ x, 2 * ((R : ℝ) + 1) < ‖x‖ → h₂ x = 0 := fun x hx ↦ by
        have hχ0 : smoothCutoff d R =ᶠ[𝓝 x] 0 := eventuallyEq_of_mem
          ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)
          fun y hy ↦ smoothCutoff_eq_zero d R hy.le
        simp [h₂, ProbabilityTheory.eucGrad_def, hχ0.fderiv_eq]
      have ht₂ := tendsto_integral_mul_convolution hh₂_cont hh₂_supp hv_loc
      let h₃ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦
        normalizedGibbsDensity V β x * ProbabilityTheory.eucPartial i f x * smoothCutoff d R x
      have hh₃_cont : ∀ i, Continuous (h₃ i) := fun i ↦
        ((continuous_normalizedGibbsDensity hV.continuous).mul
          (ProbabilityTheory.continuous_eucPartial (hf.of_le one_le_two) i)).mul
          (smoothCutoff_contDiff d R).continuous
      have hh₃_supp : ∀ i x, 2 * ((R : ℝ) + 1) < ‖x‖ → h₃ i x = 0 := fun i x hx ↦ by
        simp [h₃, smoothCutoff_eq_zero d R hx.le]
      have ht₃ : Tendsto (fun n : ℕ ↦ ∑ i : Fin d,
          ∫ x, h₃ i x * ((mollifierBump d n).normed volume ⋆[lsmul ℝ ℝ, volume]
            (fun y ↦ (v.grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) y i)) x)
          atTop (𝓝 (∑ i : Fin d, ∫ y, h₃ i y *
            (v.grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) y i)) :=
        Finset.univ.induction_on tendsto_const_nhds fun i s his ih ↦ by
          simpa only [Finset.sum_insert his] using
            (tendsto_integral_mul_convolution (hh₃_cont i)
              (hh₃_supp i) (hvg_loc i)).add ih
      have hsum_tend := ht₂.add ht₃
      have hsplit_n : ∀ n : ℕ,
          (∫ x, ⟪ProbabilityTheory.eucGrad f x,
            ProbabilityTheory.eucGrad (fun y ↦ smoothCutoff d R y *
              ((mollifierBump d n).normed volume ⋆[lsmul ℝ ℝ, volume] (v.val : _ → ℝ)) y)
              x⟫_ℝ ∂μ) =
          (∫ x, h₂ x * ((mollifierBump d n).normed volume ⋆[lsmul ℝ ℝ, volume]
            (v.val : _ → ℝ)) x) +
          ∑ i : Fin d, ∫ x, h₃ i x * ((mollifierBump d n).normed volume ⋆[lsmul ℝ ℝ, volume]
            (fun y ↦ (v.grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) y i)) x := by
        intro n
        let wn : EuclideanSpace ℝ (Fin d) → ℝ :=
          (mollifierBump d n).normed volume ⋆[lsmul ℝ ℝ, volume] (v.val : _ → ℝ)
        have hwn_cd : ContDiff ℝ ∞ wn :=
          (mollifierBump d n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
            ((mollifierBump d n).contDiff_normed (n := (⊤ : ℕ∞))) hv_loc
        have hχ_diff : ∀ x, DifferentiableAt ℝ (smoothCutoff d R) x := fun x ↦
          ((smoothCutoff_contDiff d R).of_le (by simp)).differentiable one_ne_zero x
        have hwn_diff : ∀ x, DifferentiableAt ℝ wn x := fun x ↦
          (hwn_cd.of_le (by simp)).differentiable one_ne_zero x
        have hterm1 : (∫ x, h₂ x * wn x) =
            ∫ x, wn x * ⟪ProbabilityTheory.eucGrad f x,
              ProbabilityTheory.eucGrad (smoothCutoff d R) x⟫_ℝ ∂μ := by
          rw [integral_gibbsMeasure_eq hV.continuous]
          refine integral_congr_ae (ae_of_all volume fun x ↦ ?_); dsimp only [h₂]; ring
        have hterm2 : (∑ i : Fin d, ∫ x, h₃ i x *
            ((mollifierBump d n).normed volume ⋆[lsmul ℝ ℝ, volume]
              (fun y ↦ (v.grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) y i)) x) =
            ∫ x, smoothCutoff d R x * ⟪ProbabilityTheory.eucGrad f x,
              ProbabilityTheory.eucGrad wn x⟫_ℝ ∂μ := by
          have hint_i : ∀ i : Fin d, Integrable (fun x ↦
              normalizedGibbsDensity V β x * (smoothCutoff d R x *
                (ProbabilityTheory.eucPartial i f x * ProbabilityTheory.eucPartial i wn x)))
              volume := fun i ↦
            ((continuous_normalizedGibbsDensity hV.continuous).mul
              ((smoothCutoff_contDiff d R).continuous.mul
                ((ProbabilityTheory.continuous_eucPartial (hf.of_le one_le_two) i).mul
                  (ProbabilityTheory.continuous_eucPartial (hwn_cd.of_le (by simp))
                    i)))).integrable_of_hasCompactSupport
              ((smoothCutoff_hasCompactSupport d R).mul_right).mul_left
          rw [integral_gibbsMeasure_eq hV.continuous]
          have hcongr_sum : (fun x ↦ normalizedGibbsDensity V β x *
              (smoothCutoff d R x * ⟪ProbabilityTheory.eucGrad f x,
                ProbabilityTheory.eucGrad wn x⟫_ℝ)) =
              fun x ↦ ∑ i : Fin d, normalizedGibbsDensity V β x * (smoothCutoff d R x *
                (ProbabilityTheory.eucPartial i f x * ProbabilityTheory.eucPartial i wn x)) := by
            ext x
            rw [ProbabilityTheory.inner_eucGrad_eq_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [ProbabilityTheory.eucGrad_coord]
          rw [hcongr_sum, integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          refine integral_congr_ae (ae_of_all volume fun x ↦ ?_)
          dsimp only [h₃, wn]
          rw [eucPartial_convolution_mollifier _ _ hweak hv_loc n x i]
          ring
        rw [hterm1, hterm2]
        have hint_a : Integrable (fun x ↦ wn x * ⟪ProbabilityTheory.eucGrad f x,
            ProbabilityTheory.eucGrad (smoothCutoff d R) x⟫_ℝ) μ :=
          (hwn_cd.continuous.mul
            ((ProbabilityTheory.continuous_eucGrad (hf.of_le one_le_two)).inner
              (ProbabilityTheory.continuous_eucGrad
                ((smoothCutoff_contDiff d R).of_le (by simp))))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact
              (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * ((R : ℝ) + 1)))
              fun x hx ↦ by
                rw [mem_closedBall_zero_iff]; by_contra! hlt
                have hχ0 : smoothCutoff d R =ᶠ[𝓝 x] 0 := eventuallyEq_of_mem
                  ((isOpen_lt continuous_const continuous_norm).mem_nhds hlt)
                  fun y hy ↦ smoothCutoff_eq_zero d R hy.le
                exact hx (by simp [ProbabilityTheory.eucGrad_def, hχ0.fderiv_eq]))
        have hint_b : Integrable (fun x ↦ smoothCutoff d R x * ⟪ProbabilityTheory.eucGrad f x,
            ProbabilityTheory.eucGrad wn x⟫_ℝ) μ :=
          ((smoothCutoff_contDiff d R).continuous.mul
            ((ProbabilityTheory.continuous_eucGrad (hf.of_le one_le_two)).inner
              (ProbabilityTheory.continuous_eucGrad
                (hwn_cd.of_le (by simp))))).integrable_of_hasCompactSupport
            (smoothCutoff_hasCompactSupport d R).mul_right
        rw [← integral_add hint_a hint_b]
        refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
        have heuc : ProbabilityTheory.eucGrad (fun y ↦ smoothCutoff d R y * wn y) x =
            wn x • ProbabilityTheory.eucGrad (smoothCutoff d R) x +
              smoothCutoff d R x • ProbabilityTheory.eucGrad wn x := by
          apply ext_inner_right ℝ; intro w
          have hfd : fderiv ℝ (fun y ↦ smoothCutoff d R y * wn y) x =
              smoothCutoff d R x • fderiv ℝ wn x + wn x • fderiv ℝ (smoothCutoff d R) x :=
            ((hχ_diff x).hasFDerivAt.mul (hwn_diff x).hasFDerivAt).fderiv
          rw [ProbabilityTheory.inner_eucGrad, hfd, add_apply, smul_apply, smul_apply,
            smul_eq_mul, smul_eq_mul, inner_add_left, inner_smul_left, inner_smul_left,
            ProbabilityTheory.inner_eucGrad, ProbabilityTheory.inner_eucGrad]
          simp only [starRingEnd_apply, star_trivial]; ring
        dsimp only [wn]
        rw [heuc, inner_add_right, inner_smul_right, inner_smul_right]
      have hlim_eq :
          (∫ y, h₂ y * v.val y) +
          (∑ i : Fin d, ∫ y, h₃ i y *
            (v.grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) y i) =
          ∫ x, (v.val x * ⟪ProbabilityTheory.eucGrad f x,
              ProbabilityTheory.eucGrad (smoothCutoff d R) x⟫_ℝ +
            smoothCutoff d R x * ⟪ProbabilityTheory.eucGrad f x,
              (v.grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x⟫_ℝ) ∂μ := by
        rw [integral_gibbsMeasure_eq hV.continuous]
        have hint_a' : Integrable (fun y ↦ h₂ y * v.val y) volume :=
          integrable_vol_mul_of_compact_density hV.continuous h_int hh₂_cont hh₂_supp
            (Lp.memLp v.val)
        have hint_i' : ∀ i : Fin d, Integrable (fun y ↦ h₃ i y *
            (v.grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) y i) volume :=
          fun i ↦ integrable_vol_mul_of_compact_density hV.continuous h_int (hh₃_cont i)
            (hh₃_supp i)
            ((Lp.memLp v.grad).continuousLinearMap_comp
              (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
        have hint_sum' : Integrable (fun y ↦ ∑ i : Fin d, h₃ i y *
            (v.grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) y i) volume := by
          have hfin : ∀ s : Finset (Fin d), Integrable (fun y ↦ ∑ i ∈ s, h₃ i y *
              (v.grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) y i) volume := by
            intro s; induction s using Finset.induction_on with
            | empty => simp
            | insert i s his ih => simp_rw [Finset.sum_insert his]; exact (hint_i' i).add ih
          exact hfin Finset.univ
        rw [(integral_finsetSum Finset.univ fun i _ ↦ hint_i' i).symm,
          ← integral_add hint_a' hint_sum']
        refine integral_congr_ae (ae_of_all volume fun y ↦ ?_)
        dsimp only [h₂, h₃]
        rw [ProbabilityTheory.inner_eucGrad_eq_sum f y
              (ProbabilityTheory.eucGrad (smoothCutoff d R) y),
          ProbabilityTheory.inner_eucGrad_eq_sum f y
            ((v.grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) y)]
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      simpa only [hsplit_n, hlim_eq] using hsum_tend
    exact tendsto_nhds_unique hlhs (hrhs.congr fun n ↦ (h_n n).symm)
  have hlhs_R : Tendsto (fun R : ℕ ↦
      ∫ x, (-langevinGenerator V β f x) * (smoothCutoff d R x * v.val x) ∂μ)
      atTop (𝓝 ⟪hf_gen.neg.toLp (-langevinGenerator V β f), v.val⟫_ℝ) := by
    have hlim_eq : ⟪hf_gen.neg.toLp (-langevinGenerator V β f), v.val⟫_ℝ =
        ∫ x, (-langevinGenerator V β f x) * v.val x ∂μ := by
      rw [real_inner_comm, MeasureTheory.L2.inner_toLp v.val hf_gen.neg]
      refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
      simp only [RCLike.inner_apply, RCLike.conj_to_real, Pi.neg_apply]
    rw [hlim_eq]
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖langevinGenerator V β f x‖ * ‖(v.val : EuclideanSpace ℝ (Fin d) → ℝ) x‖)
      (fun R ↦ ((continuous_langevinGenerator (hV.of_le one_le_two) hf).neg.aestronglyMeasurable.mul
        ((smoothCutoff_contDiff d R).continuous.aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable v.val))))
      (integrable_mul_of_memLp hf_gen (Lp.memLp v.val))
      (fun R ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_of_nonneg (smoothCutoff_nonneg d R x),
        ← Real.norm_eq_abs, ← Real.norm_eq_abs]
      calc ‖langevinGenerator V β f x‖ * (smoothCutoff d R x * ‖(v.val : _ → ℝ) x‖)
          ≤ ‖langevinGenerator V β f x‖ * (1 * ‖(v.val : _ → ℝ) x‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (smoothCutoff_le_one d R x) (norm_nonneg _))
              (norm_nonneg _)
        _ = ‖langevinGenerator V β f x‖ * ‖(v.val : _ → ℝ) x‖ := by rw [one_mul]
    · simpa using (tendsto_const_nhds.mul ((tendsto_smoothCutoff d x).mul tendsto_const_nhds))
  obtain ⟨M, hM_nn, hM_bd⟩ := exists_bound_eucGrad_smoothCutoff d
  have hrhs_R : Tendsto (fun R : ℕ ↦
      β⁻¹ * ∫ x, (v.val x * ⟪ProbabilityTheory.eucGrad f x,
          ProbabilityTheory.eucGrad (smoothCutoff d R) x⟫_ℝ +
        smoothCutoff d R x * ⟪ProbabilityTheory.eucGrad f x,
          (v.grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x⟫_ℝ) ∂μ)
      atTop (𝓝 (WeightedH1.dirichletForm
        (WeightedH1.ofSmooth hV.continuous h_int f (hf.of_le one_le_two) hf_mem hf_grad) v)) := by
    have hlim_eq : WeightedH1.dirichletForm
        (WeightedH1.ofSmooth hV.continuous h_int f (hf.of_le one_le_two) hf_mem hf_grad) v =
        β⁻¹ * ∫ x, ⟪ProbabilityTheory.eucGrad f x,
          (v.grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x⟫_ℝ ∂μ := by
      rw [WeightedH1.dirichletForm_def, WeightedH1.ofSmooth_grad, real_inner_comm,
        MeasureTheory.L2.inner_toLp v.grad hf_grad]
      congr 1; refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
      exact real_inner_comm (F := EuclideanSpace ℝ (Fin d)) _ _
    rw [hlim_eq]; refine tendsto_const_nhds.mul ?_
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ (M + 1) * (‖(v.val : _ → ℝ) x‖ * ‖ProbabilityTheory.eucGrad f x‖ +
        ‖ProbabilityTheory.eucGrad f x‖ *
          ‖(v.grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x‖))
      (fun R ↦ ((Lp.aestronglyMeasurable v.val).mul
        ((ProbabilityTheory.continuous_eucGrad (hf.of_le one_le_two)).inner
          (ProbabilityTheory.continuous_eucGrad
            ((smoothCutoff_contDiff d R).of_le (by simp)))).aestronglyMeasurable).add
        ((smoothCutoff_contDiff d R).continuous.aestronglyMeasurable.mul
          ((ProbabilityTheory.continuous_eucGrad (hf.of_le one_le_two)).aestronglyMeasurable.inner
            (Lp.aestronglyMeasurable v.grad))))
      (((integrable_mul_of_memLp (Lp.memLp v.val) hf_grad).add
        (integrable_mul_of_memLp hf_grad (Lp.memLp v.grad))).const_mul (M + 1))
      (fun R ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · have hgrad_le : ‖ProbabilityTheory.eucGrad (smoothCutoff d R) x‖ ≤ M :=
        (hM_bd R x).trans (mul_le_of_le_one_left hM_nn (inv_le_one_of_one_le₀ (by linarith)))
      have ht1 : |v.val x * ⟪ProbabilityTheory.eucGrad f x,
          ProbabilityTheory.eucGrad (smoothCutoff d R) x⟫_ℝ| ≤
          (M + 1) * (‖(v.val : _ → ℝ) x‖ * ‖ProbabilityTheory.eucGrad f x‖) := by
        rw [abs_mul, ← Real.norm_eq_abs (v.val x)]
        calc ‖(v.val : _ → ℝ) x‖ * |⟪ProbabilityTheory.eucGrad f x,
                ProbabilityTheory.eucGrad (smoothCutoff d R) x⟫_ℝ|
            ≤ ‖(v.val : _ → ℝ) x‖ * (‖ProbabilityTheory.eucGrad f x‖ * M) :=
              mul_le_mul_of_nonneg_left
                ((abs_real_inner_le_norm _ _).trans
                  (mul_le_mul_of_nonneg_left hgrad_le (norm_nonneg _))) (norm_nonneg _)
          _ ≤ (M + 1) * (‖(v.val : _ → ℝ) x‖ * ‖ProbabilityTheory.eucGrad f x‖) := by
              rw [show ‖(v.val : _ → ℝ) x‖ * (‖ProbabilityTheory.eucGrad f x‖ * M) =
                M * (‖(v.val : _ → ℝ) x‖ * ‖ProbabilityTheory.eucGrad f x‖) by ring]
              exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have ht2 : |smoothCutoff d R x * ⟪ProbabilityTheory.eucGrad f x,
          (v.grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x⟫_ℝ| ≤
          (M + 1) * (‖ProbabilityTheory.eucGrad f x‖ *
            ‖(v.grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x‖) := by
        rw [abs_mul, abs_of_nonneg (smoothCutoff_nonneg d R x)]
        calc smoothCutoff d R x * |⟪ProbabilityTheory.eucGrad f x,
                (v.grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x⟫_ℝ|
            ≤ 1 * (‖ProbabilityTheory.eucGrad f x‖ *
                ‖(v.grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x‖) :=
              mul_le_mul (smoothCutoff_le_one d R x) (abs_real_inner_le_norm _ _)
                (abs_nonneg _) zero_le_one
          _ ≤ (M + 1) * (‖ProbabilityTheory.eucGrad f x‖ *
                ‖(v.grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x‖) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      rw [Real.norm_eq_abs, mul_add]; exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
    · have hgrad_zero :
          Tendsto (fun R : ℕ ↦ ProbabilityTheory.eucGrad (smoothCutoff d R) x) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        exact squeeze_zero (fun R ↦ norm_nonneg _) (fun R ↦ hM_bd R x) (by
          simpa using (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const M)
      have hin1 : Tendsto (fun R : ℕ ↦ ⟪ProbabilityTheory.eucGrad f x,
          ProbabilityTheory.eucGrad (smoothCutoff d R) x⟫_ℝ) atTop (𝓝 0) := by
        simp_rw [ProbabilityTheory.inner_eucGrad]
        simpa only [Function.comp_def, map_zero] using
          ((fderiv ℝ f x).continuous.tendsto 0).comp hgrad_zero
      simpa using (tendsto_const_nhds.mul hin1).add
        ((tendsto_smoothCutoff d x).mul tendsto_const_nhds)
  exact tendsto_nhds_unique hrhs_R (hlhs_R.congr fun R ↦ h_ibp_R R)

/-- Triviality of zero-energy mean-zero functions in $H^1(\mu)$: if $\mathcal{E}(u) = 0$ and
$\langle \mathbf{1}, u \rangle_{L^2(\mu)} = 0$, then $u = 0$. -/
theorem WeightedH1.eq_zero_of_dirichletEnergy_eq_zero
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ} (hβ : 0 < β)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    {u : WeightedH1 V β hV h_int} (hen : WeightedH1.dirichletEnergy u = 0)
    (horth : ⟪constOneGibbsLp V β hV h_int, u.val⟫_ℝ = 0) :
    u = 0 := by
  have hgrad_zero : u.grad = 0 := by
    rw [WeightedH1.dirichletEnergy_def, mul_eq_zero] at hen
    rcases hen with hβ0 | hnorm
    · exact absurd hβ0 (inv_pos.mpr hβ).ne'
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  have hweak := (mem_weightedH1Submodule_iff).mp u.2
  change HasWeakGrad (u.val : EuclideanSpace ℝ (Fin d) → ℝ)
    (u.grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) at hweak
  have hf_loc : LocallyIntegrable (u.val : EuclideanSpace ℝ (Fin d) → ℝ) volume :=
    locallyIntegrable_of_memLp_gibbs hV h_int (Lp.memLp u.val)
  have hgrad_vol : (u.grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume] 0 := by
    refine ae_volume_of_ae_gibbsMeasure hV h_int ?_
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2 (gibbsMeasure V β)] with x hx
    rw [hgrad_zero, hx]
  have hweak0 : HasWeakGrad (u.val : EuclideanSpace ℝ (Fin d) → ℝ) 0 := by
    intro φ hφ_cd hφ_supp i
    have h1 : (fun x ↦ (u.grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x i *
        φ x) =ᵐ[volume] 0 := by
      filter_upwards [hgrad_vol] with x hx; simp [hx]
    have hi := hweak φ hφ_cd hφ_supp i
    rw [integral_congr_ae h1] at hi; simpa using hi
  let fn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n ↦
    (mollifierBump d n).normed volume ⋆[lsmul ℝ ℝ, volume]
      (u.val : EuclideanSpace ℝ (Fin d) → ℝ)
  have hfn_const : ∀ n : ℕ, ∀ x y : EuclideanSpace ℝ (Fin d), fn n x = fn n y := by
    intro n
    have hcd : ContDiff ℝ 1 (fn n) :=
      ((mollifierBump d n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
        ((mollifierBump d n).contDiff_normed (n := (⊤ : ℕ∞))) hf_loc).of_le (by simp)
    refine is_const_of_fderiv_eq_zero (hcd.differentiable one_ne_zero) fun x ↦ ?_
    ext w; rw [zero_apply]
    have hw : w = ∑ i : Fin d, w i • EuclideanSpace.single i (1 : ℝ) := by
      simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr w).symm
    rw [hw, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, ← ProbabilityTheory.eucPartial_apply,
      eucPartial_convolution_mollifier _ 0 hweak0 hf_loc n x i]
    have hconv0 : ((mollifierBump d n).normed volume ⋆[lsmul ℝ ℝ, volume]
        (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ))) x = 0 := by
      rw [MeasureTheory.convolution_def]; simp
    change w i * ((mollifierBump d n).normed volume ⋆[lsmul ℝ ℝ, volume]
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ))) x = 0
    rw [hconv0, mul_zero]
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := mollifierBump d) (μ := volume) (tendsto_mollifierBump_rOut d)
    (Eventually.of_forall (mollifierBump_ratio d)) hf_loc
  have hne : ∃ x₀ : EuclideanSpace ℝ (Fin d),
      Tendsto (fun n ↦ fn n x₀) atTop (𝓝 ((u.val : EuclideanSpace ℝ (Fin d) → ℝ) x₀)) := by
    by_contra! hnone
    have huniv : volume (univ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
      rw [show (univ : Set (EuclideanSpace ℝ (Fin d))) =
          {x | ¬ Tendsto (fun n ↦ fn n x) atTop
            (𝓝 ((u.val : EuclideanSpace ℝ (Fin d) → ℝ) x))} from by ext x; simp [hnone x]]
      exact ae_iff.mp hae
    exact (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).ne'
      (measure_mono_null (subset_univ _) huniv)
  obtain ⟨x₀, hx₀⟩ := hne
  set c : ℝ := (u.val : EuclideanSpace ℝ (Fin d) → ℝ) x₀
  have hval_vol : (u.val : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] fun _ ↦ c := by
    filter_upwards [hae] with x hx
    have hconst_x : (fun n ↦ fn n x) = fun n ↦ fn n x₀ := funext fun n ↦ hfn_const n x x₀
    rw [hconst_x] at hx; exact tendsto_nhds_unique hx hx₀
  have hval_eq : u.val = c • constOneGibbsLp V β hV h_int := by
    refine Lp.ext ?_
    have hμ_ae : (u.val : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[gibbsMeasure V β] fun _ ↦ c :=
      (withDensity_absolutelyContinuous volume _).ae_le hval_vol
    filter_upwards [hμ_ae, Lp.coeFn_smul c (constOneGibbsLp V β hV h_int),
      coeFn_constOneGibbsLp V β hV h_int] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, mul_one]
  rw [hval_eq, inner_smul_right, real_inner_self_eq_norm_sq, norm_constOneGibbsLp V β hV h_int,
    one_pow, mul_one] at horth
  rw [horth, zero_smul] at hval_eq
  exact WeightedH1.ext hval_eq hgrad_zero

end WeightedSobolev

end Papers.arxiv_2307_00365

end
