module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guosheng Fu, Stanley Osher, Will Pazner,
   Wuchen Li, "Generalized optimal transport and mean field control problems for
   reaction-diffusion systems with high-order finite element computation", arXiv:2306.06287,
   https://arxiv.org/abs/2306.06287v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06287.Distances

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scalar Reaction-Diffusion Mean Field Control and Convex Reformulation (§2.2)

Formalization of §2.2 and the scalar reformulation Appendix proof of `arXiv:2306.06287`, under
standard Lean axioms:
- Scalar reaction-diffusion mean field control problem (`scalarMFCRunCost`,
  `IsScalarMFCVelocityAdmissible`, `scalarMFCVelocityObj`, `scalarMFCVelocityInf`).
- Momentum-source change of variables, Fisher-regularization mobility `v3OfHessian`, convex
  reformulation (`IsScalarMFCMomentumAdmissible`, `scalarMFCMomentumObj`, `scalarMFCMomentumInf`),
  admissibility bijection (`isScalarMFCVelocityAdmissible_iff_momentum`), Gauss–Green + FTC action
  identity (`smfc2_action_identity`), infimum equivalence (`smfc2_equiv`), and potential/terminal
  absorption (`smfc2_FG_shift`).
- Joint convexity of `scalarMFCMomentumIntegrand`, concavity/convexity of potential and terminal
  densities, planning problem comparison, explicit comparison with unbalanced regularized optimal
  mass transport (`urOMT_objective_diff`, `urOMT_diffusion_flux_identity`), and a genuine
  Gauss–Green unit-ball witness (`exists_ball_scalarMFC_witness`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_06287

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace RealInnerProductSpace Topology

/-! ### Private Analytical, Divergence, and Continuity Helpers -/

private lemma isFiniteMeasure_restrict_of_bdd {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded Ω) : IsFiniteMeasure (volume.restrict Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt hΩ.isCompact_closure.measure_lt_top⟩

private lemma continuousOn_slice_snd {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {a b : ℝ} {S : Set E} {H : ℝ → E → F}
    (hH : ContinuousOn (Function.uncurry H) (Icc a b ×ˢ S)) {t : ℝ} (ht : t ∈ Icc a b) :
    ContinuousOn (H t) S :=
  hH.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦ ⟨ht, hx⟩

private lemma integrableOn_of_continuousOn_closure {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (closure Ω)) : IntegrableOn f Ω volume := by
  have hfin : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict_of_bdd hΩb
  obtain ⟨C, hC⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hf
  refine Integrable.mono' (integrable_const C) ((hf.aestronglyMeasurable
    isClosed_closure.measurableSet).mono_measure (Measure.restrict_mono subset_closure le_rfl)) ?_
  filter_upwards [ae_restrict_mem hΩm] with x hx using hC x (subset_closure hx)

private lemma continuousOn_setIntegral_of_continuousOn {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {a b : ℝ} {H : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : ContinuousOn (Function.uncurry H) (Icc a b ×ˢ closure Ω)) :
    ContinuousOn (fun t ↦ ∫ x in Ω, H t x) (Icc a b) := by
  have hfin : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict_of_bdd hΩb
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hΩb.isCompact_closure).exists_bound_of_continuousOn hH
  refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ C)
    (fun t ht ↦ ((continuousOn_slice_snd hH ht).aestronglyMeasurable
      isClosed_closure.measurableSet).mono_measure (Measure.restrict_mono subset_closure le_rfl))
    (fun t ht ↦ ?_) (integrable_const C) ?_
  · filter_upwards [ae_restrict_mem hΩm] with x hx using hC (t, x) ⟨ht, subset_closure hx⟩
  · filter_upwards [ae_restrict_mem hΩm] with x hx
    exact hH.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, subset_closure hx⟩

private lemma intervalIntegrable_setIntegral_of_continuousOn {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {T : ℝ} (hT : 0 ≤ T) {H : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : ContinuousOn (Function.uncurry H) (Icc 0 T ×ˢ closure Ω)) :
    IntervalIntegrable (fun t ↦ ∫ x in Ω, H t x) volume 0 T :=
  (continuousOn_setIntegral_of_continuousOn hΩm hΩb hH).intervalIntegrable_of_Icc hT

private lemma hasDerivAt_uncurry_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : ℝ → E → ℝ} (hρ : ContDiff ℝ 1 (Function.uncurry ρ)) (t : ℝ) (x : E) :
    HasDerivAt (fun u ↦ ρ u x) (fderiv ℝ (Function.uncurry ρ) (t, x) (1, 0)) t := by
  have hdiff := (hρ.differentiable one_ne_zero (t, x)).hasFDerivAt
  have hmk : HasFDerivAt (fun u : ℝ ↦ (u, x)) ((ContinuousLinearMap.id ℝ ℝ).prod 0) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
  refine (hdiff.comp t hmk).hasDerivAt.congr_deriv ?_; simp

private lemma continuous_deriv_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : ℝ → E → ℝ} (hρ : ContDiff ℝ 1 (Function.uncurry ρ)) :
    Continuous (fun p : ℝ × E ↦ deriv (fun u ↦ ρ u p.2) p.1) := by
  rw [show (fun p : ℝ × E ↦ deriv (fun u ↦ ρ u p.2) p.1) =
      fun p ↦ fderiv ℝ (Function.uncurry ρ) p (1, 0) from
    funext fun p ↦ (hasDerivAt_uncurry_time hρ p.1 p.2).deriv]
  exact (hρ.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma contDiff_slice_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞} {g : ℝ → E → F}
    (hg : ContDiff ℝ n (Function.uncurry g)) (t : ℝ) : ContDiff ℝ n (g t) :=
  hg.comp (contDiff_const.prodMk contDiff_id)

private lemma contDiff_space_gradient {d : ℕ} {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ContDiff ℝ 2 (Function.uncurry ρ)) :
    ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gradient (ρ p.1) p.2) := by
  let J : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
    (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)
  let R : (ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
        (ℝ × EuclideanSpace ℝ (Fin d)) ℝ).flip J)
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gradient (ρ p.1) p.2) =
      fun p ↦ R (fderiv ℝ (Function.uncurry ρ) p) := by
    ext ⟨t, x⟩ j; dsimp only
    have hdiff := ((hρ.of_le one_le_two).differentiable one_ne_zero (t, x)).hasFDerivAt
    have hmk : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (t, y)) J x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have hcomp : HasFDerivAt (ρ t) ((fderiv ℝ (Function.uncurry ρ) (t, x)).comp J) x :=
      hdiff.comp x hmk
    rw [(hasFDerivAt_iff_hasGradientAt.mp hcomp).gradient]; rfl
  rw [heq]; exact R.contDiff.comp (hρ.fderiv_right le_rfl)

private lemma continuous_space_fderivDivergence {d : ℕ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiff ℝ 1 (Function.uncurry m)) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderivDivergence (m p.1) p.2) := by
  let J : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
    (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderivDivergence (m p.1) p.2) =
      fun p ↦ ∑ j : Fin d, fderiv ℝ ((EuclideanSpace.proj j) ∘ Function.uncurry m) p
        (0, EuclideanSpace.single j 1) := by
    funext ⟨t, x⟩; dsimp only; rw [fderivDivergence_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hdiff := ((pj.contDiff.comp hm).differentiable one_ne_zero (t, x)).hasFDerivAt
    have hmk : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (t, y)) J x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have hcomp : HasFDerivAt (fun y ↦ (m t y).ofLp j)
        ((fderiv ℝ (pj ∘ Function.uncurry m) (t, x)).comp J) x := hdiff.comp x hmk
    rw [hcomp.fderiv]; rfl
  rw [heq]
  exact continuous_finsetSum _ fun j _ ↦
    (((EuclideanSpace.proj j).contDiff.comp hm).continuous_fderiv one_ne_zero).clm_apply
      continuous_const

private lemma fderivDivergence_add_smul {d : ℕ}
    {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) (c : ℝ) :
    fderivDivergence (fun y ↦ F y + c • G y) x =
      fderivDivergence F x + c * fderivDivergence G x := by
  rw [fderivDivergence_apply, fderivDivergence_apply, fderivDivergence_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hFj : HasFDerivAt (fun y ↦ (F y).ofLp j) (fderiv ℝ (pj ∘ F) x) x :=
    (pj.differentiableAt.comp x hF).hasFDerivAt
  have hGj : HasFDerivAt (fun y ↦ (G y).ofLp j) (fderiv ℝ (pj ∘ G) x) x :=
    (pj.differentiableAt.comp x hG).hasFDerivAt
  have hadd : HasFDerivAt (fun y ↦ (F y).ofLp j + c * (G y).ofLp j)
      (fderiv ℝ (pj ∘ F) x + c • fderiv ℝ (pj ∘ G) x) x := hFj.add (hGj.const_smul c)
  change fderiv ℝ (fun y ↦ (F y).ofLp j + c * (G y).ofLp j) x (EuclideanSpace.single j 1) = _
  rw [hadd.fderiv, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, hFj.fderiv, hGj.fderiv]

private lemma gradient_comp_scalar {d : ℕ} {g : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hg : DifferentiableAt ℝ g (u x))
    (hu : DifferentiableAt ℝ u x) :
    gradient (fun y ↦ g (u y)) x = deriv g (u x) • gradient u x :=
  (hg.hasDerivAt.comp_hasGradientAt hu.hasGradientAt).gradient

private lemma continuousOn_kinetic_grad {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T β : ℝ} {V₁ V₂ V₃ : ℝ → ℝ} (hV₁ : ContinuousOn V₁ (Ici 0)) (hV₂ : ContinuousOn V₂ (Ici 0))
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ 2 (Function.uncurry ρ))
    (hV₃ : β = 0 ∨ ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ V₃ (ρ p.1 p.2))
      (Icc 0 T ×ˢ closure Ω))
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiff ℝ 1 (Function.uncurry m))
    {s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hs : ContDiff ℝ 1 (Function.uncurry s))
    (hpos : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
      0 ≤ ρ t x ∧ 0 < V₁ (ρ t x) ∧ 0 < V₂ (ρ t x) ∧ (β = 0 ∨ 0 < V₃ (ρ t x))) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ‖m p.1 p.2‖ ^ 2 / (2 * V₁ (ρ p.1 p.2)) + |s p.1 p.2| ^ 2 / (2 * V₂ (ρ p.1 p.2)) +
        β ^ 2 * ‖gradient (ρ p.1) p.2‖ ^ 2 / (2 * V₃ (ρ p.1 p.2)))
      (Icc 0 T ×ˢ closure Ω) := by
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc 0 T ×ˢ closure Ω
  have hρ_cont : ContinuousOn (Function.uncurry ρ) K := hρ.continuous.continuousOn
  have hρ_maps : MapsTo (Function.uncurry ρ) K (Ici 0) := fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (hpos t ht x hx).1
  have h1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ‖m p.1 p.2‖ ^ 2 / (2 * V₁ (ρ p.1 p.2))) K :=
    (hm.continuous.norm.pow 2).continuousOn.div
      (continuousOn_const.mul (hV₁.comp hρ_cont hρ_maps))
      fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (mul_pos two_pos (hpos t ht x hx).2.1).ne'
  have h2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      |s p.1 p.2| ^ 2 / (2 * V₂ (ρ p.1 p.2))) K :=
    ((continuous_abs.comp hs.continuous).pow 2).continuousOn.div
      (continuousOn_const.mul (hV₂.comp hρ_cont hρ_maps))
      fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (mul_pos two_pos (hpos t ht x hx).2.2.1).ne'
  have h3 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      β ^ 2 * ‖gradient (ρ p.1) p.2‖ ^ 2 / (2 * V₃ (ρ p.1 p.2))) K := by
    rcases eq_or_ne β 0 with rfl | hβne
    · simpa using continuousOn_const (c := (0 : ℝ))
    · exact (continuous_const.mul ((contDiff_space_gradient hρ).continuous.norm.pow
        2)).continuousOn.div (continuousOn_const.mul (hV₃.resolve_left hβne))
        fun ⟨t, x⟩ ⟨ht, hx⟩ ↦
          (mul_pos two_pos ((hpos t ht x hx).2.2.2.resolve_left hβne)).ne'
  exact (h1.add h2).add h3

/-! ### 1. Scalar Reaction-Diffusion Mean Field Control Problem -/

section VelocityFormulation

variable {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (D : GaussGreenBundle d) (V₁ V₂ : ℝ → ℝ)
  (F_pot G_term : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
  (varE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) (T β : ℝ)
  (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (mTilde : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (sTilde : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)

/-- Pointwise kinetic running cost density
$\frac{\|\tilde m\|^2}{2 V_1(\rho)} + \frac{|\tilde s|^2}{2 V_2(\rho)}$. -/
def scalarMFCRunCost (r : ℝ) (v : EuclideanSpace ℝ (Fin d)) (q : ℝ) : ℝ :=
  ‖v‖ ^ 2 / (2 * V₁ r) + |q| ^ 2 / (2 * V₂ r)

/-- Definitional unfolding of `scalarMFCRunCost`. -/
theorem scalarMFCRunCost_def (r : ℝ) (v : EuclideanSpace ℝ (Fin d)) (q : ℝ) :
    scalarMFCRunCost V₁ V₂ r v q = ‖v‖ ^ 2 / (2 * V₁ r) + |q| ^ 2 / (2 * V₂ r) := by rfl

/-- Pointwise evaluation of `scalarMFCRunCost`. -/
@[simp, grind =] theorem scalarMFCRunCost_apply (r : ℝ) (v : EuclideanSpace ℝ (Fin d)) (q : ℝ) :
    scalarMFCRunCost V₁ V₂ r v q = ‖v‖ ^ 2 / (2 * V₁ r) + |q| ^ 2 / (2 * V₂ r) := by rfl

/-- Nonnegativity of `scalarMFCRunCost` when `0 ≤ V₁ r` and `0 ≤ V₂ r`. -/
theorem scalarMFCRunCost_nonneg {V₁ V₂ : ℝ → ℝ} {r : ℝ} (h₁ : 0 ≤ V₁ r) (h₂ : 0 ≤ V₂ r)
    (v : EuclideanSpace ℝ (Fin d)) (q : ℝ) : 0 ≤ scalarMFCRunCost V₁ V₂ r v q := by
  rw [scalarMFCRunCost_apply]; positivity

/-- Admissibility predicate for the scalar reaction-diffusion mean field control problem:
$T > 0$, $\beta \ge 0$, positive mobilities along the trajectory, continuity-reaction-diffusion
dynamics, homogeneous Neumann drift-flux boundary condition, and prescribed initial density. -/
def IsScalarMFCVelocityAdmissible : Prop :=
  0 < T ∧ 0 ≤ β ∧ IsGaussGreenBoundaryDomain Ω D ∧ ContDiff ℝ 2 (Function.uncurry ρ) ∧
    ContDiff ℝ 1 (Function.uncurry mTilde) ∧ ContDiff ℝ 1 (Function.uncurry sTilde) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, 0 ≤ ρ t x ∧ 0 < V₁ (ρ t x) ∧ 0 < V₂ (ρ t x)) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, deriv (fun u ↦ ρ u x) t + fderivDivergence (mTilde t) x -
      sTilde t x = β * (fderivDivergence (fun y ↦ V₁ (ρ t y) • gradient (varE (ρ t)) y) x -
        V₂ (ρ t x) * varE (ρ t) x)) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω,
      ⟪mTilde t x - (β * V₁ (ρ t x)) • gradient (varE (ρ t)) x, D.outwardNormal x⟫_ℝ = 0) ∧
    (∀ x ∈ Ω, ρ 0 x = ρ₀ x)

/-- Definitional unfolding of `IsScalarMFCVelocityAdmissible`. -/
theorem isScalarMFCVelocityAdmissible_def :
    IsScalarMFCVelocityAdmissible Ω D V₁ V₂ varE T β ρ₀ ρ mTilde sTilde =
      (0 < T ∧ 0 ≤ β ∧ IsGaussGreenBoundaryDomain Ω D ∧ ContDiff ℝ 2 (Function.uncurry ρ) ∧
        ContDiff ℝ 1 (Function.uncurry mTilde) ∧ ContDiff ℝ 1 (Function.uncurry sTilde) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, 0 ≤ ρ t x ∧ 0 < V₁ (ρ t x) ∧ 0 < V₂ (ρ t x)) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, deriv (fun u ↦ ρ u x) t + fderivDivergence (mTilde t) x -
          sTilde t x = β * (fderivDivergence (fun y ↦ V₁ (ρ t y) • gradient (varE (ρ t)) y) x -
            V₂ (ρ t x) * varE (ρ t) x)) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω,
          ⟪mTilde t x - (β * V₁ (ρ t x)) • gradient (varE (ρ t)) x, D.outwardNormal x⟫_ℝ = 0) ∧
        (∀ x ∈ Ω, ρ 0 x = ρ₀ x)) := by rfl

/-- Characterization of `IsScalarMFCVelocityAdmissible`. -/
@[simp, grind =] theorem isScalarMFCVelocityAdmissible_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {D : GaussGreenBundle d} {V₁ V₂ : ℝ → ℝ}
    {varE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ} {T β : ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {mTilde : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {sTilde : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsScalarMFCVelocityAdmissible Ω D V₁ V₂ varE T β ρ₀ ρ mTilde sTilde ↔
      0 < T ∧ 0 ≤ β ∧ IsGaussGreenBoundaryDomain Ω D ∧ ContDiff ℝ 2 (Function.uncurry ρ) ∧
        ContDiff ℝ 1 (Function.uncurry mTilde) ∧ ContDiff ℝ 1 (Function.uncurry sTilde) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, 0 ≤ ρ t x ∧ 0 < V₁ (ρ t x) ∧ 0 < V₂ (ρ t x)) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, deriv (fun u ↦ ρ u x) t + fderivDivergence (mTilde t) x -
          sTilde t x = β * (fderivDivergence (fun y ↦ V₁ (ρ t y) • gradient (varE (ρ t)) y) x -
            V₂ (ρ t x) * varE (ρ t) x)) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω,
          ⟪mTilde t x - (β * V₁ (ρ t x)) • gradient (varE (ρ t)) x, D.outwardNormal x⟫_ℝ = 0) ∧
        (∀ x ∈ Ω, ρ 0 x = ρ₀ x) := by rfl

/-- Objective functional of the unshifted scalar reaction-diffusion MFC problem. -/
def scalarMFCVelocityObj : ℝ :=
  (∫ t in (0 : ℝ)..T, ∫ x in Ω, scalarMFCRunCost V₁ V₂ (ρ t x) (mTilde t x) (sTilde t x)) -
    (∫ t in (0 : ℝ)..T, F_pot (ρ t)) + G_term (ρ T)

/-- Definitional unfolding of `scalarMFCVelocityObj`. -/
theorem scalarMFCVelocityObj_def : scalarMFCVelocityObj Ω V₁ V₂ F_pot G_term T ρ mTilde sTilde =
    (∫ t in (0 : ℝ)..T, ∫ x in Ω, scalarMFCRunCost V₁ V₂ (ρ t x) (mTilde t x) (sTilde t x)) -
      (∫ t in (0 : ℝ)..T, F_pot (ρ t)) + G_term (ρ T) := by rfl

/-- Evaluation formula for `scalarMFCVelocityObj`. -/
@[simp, grind =] theorem scalarMFCVelocityObj_apply :
    scalarMFCVelocityObj Ω V₁ V₂ F_pot G_term T ρ mTilde sTilde =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω, scalarMFCRunCost V₁ V₂ (ρ t x) (mTilde t x) (sTilde t x)) -
        (∫ t in (0 : ℝ)..T, F_pot (ρ t)) + G_term (ρ T) := by rfl

/-- Infimum value of the unshifted scalar reaction-diffusion MFC problem. -/
def scalarMFCVelocityInf : EReal := by
  classical exact ⨅ ρ', ⨅ m', ⨅ s',
    if IsScalarMFCVelocityAdmissible Ω D V₁ V₂ varE T β ρ₀ ρ' m' s' then
      ((scalarMFCVelocityObj Ω V₁ V₂ F_pot G_term T ρ' m' s' : ℝ) : EReal) else ⊤

/-- Definitional unfolding of `scalarMFCVelocityInf`. -/
theorem scalarMFCVelocityInf_def : scalarMFCVelocityInf Ω D V₁ V₂ F_pot G_term varE T β ρ₀ = by
    classical exact ⨅ ρ', ⨅ m', ⨅ s',
      if IsScalarMFCVelocityAdmissible Ω D V₁ V₂ varE T β ρ₀ ρ' m' s' then
        ((scalarMFCVelocityObj Ω V₁ V₂ F_pot G_term T ρ' m' s' : ℝ) : EReal) else ⊤ := by rfl

/-- Evaluation formula for `scalarMFCVelocityInf`. -/
@[simp, grind =] theorem scalarMFCVelocityInf_apply :
    scalarMFCVelocityInf Ω D V₁ V₂ F_pot G_term varE T β ρ₀ = by
      classical exact ⨅ ρ', ⨅ m', ⨅ s',
        if IsScalarMFCVelocityAdmissible Ω D V₁ V₂ varE T β ρ₀ ρ' m' s' then
          ((scalarMFCVelocityObj Ω V₁ V₂ F_pot G_term T ρ' m' s' : ℝ) : EReal) else ⊤ := by rfl

end VelocityFormulation

/-! ### 2. Momentum Change of Variables and Convex Scalar MFC Reformulation -/

section MomentumReformulation

/-- Shifted momentum flux
$m(t, x) = \tilde m(t, x) - \beta V_1(\rho(t, x)) \nabla \delta\mathcal{E}(\rho(t))(x)$. -/
def smfcMomentumFlux {d : ℕ} (β : ℝ) (V₁ : ℝ → ℝ)
    (varE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (mTilde : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  mTilde t x - (β * V₁ (ρ t x)) • gradient (varE (ρ t)) x

/-- Definitional unfolding of `smfcMomentumFlux`. -/
theorem smfcMomentumFlux_def {d : ℕ} (β : ℝ) (V₁ : ℝ → ℝ)
    (varE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (mTilde : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    smfcMomentumFlux β V₁ varE ρ mTilde =
      fun t x ↦ mTilde t x - (β * V₁ (ρ t x)) • gradient (varE (ρ t)) x := by rfl

/-- Pointwise evaluation of `smfcMomentumFlux`. -/
@[simp, grind =] theorem smfcMomentumFlux_apply {d : ℕ} (β : ℝ) (V₁ : ℝ → ℝ)
    (varE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (mTilde : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    smfcMomentumFlux β V₁ varE ρ mTilde t x =
      mTilde t x - (β * V₁ (ρ t x)) • gradient (varE (ρ t)) x := by rfl

/-- Shifted reaction source
$s(t, x) = \tilde s(t, x) - \beta V_2(\rho(t, x)) \delta\mathcal{E}(\rho(t))(x)$. -/
def smfcMomentumSource {d : ℕ} (β : ℝ) (V₂ : ℝ → ℝ)
    (varE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (sTilde : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sTilde t x - β * V₂ (ρ t x) * varE (ρ t) x

/-- Definitional unfolding of `smfcMomentumSource`. -/
theorem smfcMomentumSource_def {d : ℕ} (β : ℝ) (V₂ : ℝ → ℝ)
    (varE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (sTilde : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    smfcMomentumSource β V₂ varE ρ sTilde =
      fun t x ↦ sTilde t x - β * V₂ (ρ t x) * varE (ρ t) x := by rfl

/-- Pointwise evaluation of `smfcMomentumSource`. -/
@[simp, grind =] theorem smfcMomentumSource_apply {d : ℕ} (β : ℝ) (V₂ : ℝ → ℝ)
    (varE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (sTilde : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    smfcMomentumSource β V₂ varE ρ sTilde t x =
      sTilde t x - β * V₂ (ρ t x) * varE (ρ t) x := by rfl

section Defs
variable {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (D : GaussGreenBundle d) (V₁ V₂ V₃ : ℝ → ℝ)
  (E_ener F_pot G_term : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
  (varE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) (T β : ℝ)
  (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)

/-- Effective Fisher-regularization mobility $V_3(r) = \frac{1}{V_1(r) |e''(r)|^2}$. -/
def v3OfHessian (d2e : ℝ → ℝ) (r : ℝ) : ℝ := 1 / (V₁ r * (d2e r) ^ 2)

/-- Definitional unfolding of `v3OfHessian`. -/
theorem v3OfHessian_def (d2e : ℝ → ℝ) :
    v3OfHessian V₁ d2e = fun r ↦ 1 / (V₁ r * (d2e r) ^ 2) := by rfl

/-- Pointwise evaluation of `v3OfHessian`. -/
@[simp, grind =] theorem v3OfHessian_apply (d2e : ℝ → ℝ) (r : ℝ) :
    v3OfHessian V₁ d2e r = 1 / (V₁ r * (d2e r) ^ 2) := by rfl

/-- Strict positivity of `v3OfHessian V₁ d2e r` when `0 < V₁ r` and `d2e r ≠ 0`. -/
theorem v3OfHessian_pos {V₁ d2e : ℝ → ℝ} {r : ℝ} (hV₁ : 0 < V₁ r) (hd2 : d2e r ≠ 0) :
    0 < v3OfHessian V₁ d2e r := by
  rw [v3OfHessian_apply]; exact one_div_pos.mpr (mul_pos hV₁ (sq_pos_of_ne_zero hd2))

/-- Admissibility predicate for the drift-free momentum scalar MFC problem:
$T > 0$, $\beta \ge 0$, positive mobilities along the trajectory, linear continuity-reaction
conservation law $\partial_t \rho + \nabla \cdot m - s = 0$, homogeneous no-flux boundary
condition $m \cdot \nu = 0$, and prescribed initial density $\rho(0, \cdot) = \rho_0$. -/
def IsScalarMFCMomentumAdmissible : Prop :=
  0 < T ∧ 0 ≤ β ∧ IsGaussGreenBoundaryDomain Ω D ∧ ContDiff ℝ 2 (Function.uncurry ρ) ∧
    ContDiff ℝ 1 (Function.uncurry m) ∧ ContDiff ℝ 1 (Function.uncurry s) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
      0 ≤ ρ t x ∧ 0 < V₁ (ρ t x) ∧ 0 < V₂ (ρ t x) ∧ (β = 0 ∨ 0 < V₃ (ρ t x))) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, deriv (fun u ↦ ρ u x) t + fderivDivergence (m t) x - s t x = 0) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪m t x, D.outwardNormal x⟫_ℝ = 0) ∧ (∀ x ∈ Ω, ρ 0 x = ρ₀ x)

/-- Definitional unfolding of `IsScalarMFCMomentumAdmissible`. -/
theorem isScalarMFCMomentumAdmissible_def :
    IsScalarMFCMomentumAdmissible Ω D V₁ V₂ V₃ T β ρ₀ ρ m s =
      (0 < T ∧ 0 ≤ β ∧ IsGaussGreenBoundaryDomain Ω D ∧ ContDiff ℝ 2 (Function.uncurry ρ) ∧
        ContDiff ℝ 1 (Function.uncurry m) ∧ ContDiff ℝ 1 (Function.uncurry s) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
          0 ≤ ρ t x ∧ 0 < V₁ (ρ t x) ∧ 0 < V₂ (ρ t x) ∧ (β = 0 ∨ 0 < V₃ (ρ t x))) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, deriv (fun u ↦ ρ u x) t + fderivDivergence (m t) x - s t x = 0) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪m t x, D.outwardNormal x⟫_ℝ = 0) ∧
        (∀ x ∈ Ω, ρ 0 x = ρ₀ x)) := by rfl

/-- Characterization of `IsScalarMFCMomentumAdmissible`. -/
@[simp, grind =] theorem isScalarMFCMomentumAdmissible_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {D : GaussGreenBundle d} {V₁ V₂ V₃ : ℝ → ℝ} {T β : ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsScalarMFCMomentumAdmissible Ω D V₁ V₂ V₃ T β ρ₀ ρ m s ↔
      0 < T ∧ 0 ≤ β ∧ IsGaussGreenBoundaryDomain Ω D ∧ ContDiff ℝ 2 (Function.uncurry ρ) ∧
        ContDiff ℝ 1 (Function.uncurry m) ∧ ContDiff ℝ 1 (Function.uncurry s) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
          0 ≤ ρ t x ∧ 0 < V₁ (ρ t x) ∧ 0 < V₂ (ρ t x) ∧ (β = 0 ∨ 0 < V₃ (ρ t x))) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, deriv (fun u ↦ ρ u x) t + fderivDivergence (m t) x - s t x = 0) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪m t x, D.outwardNormal x⟫_ℝ = 0) ∧
        (∀ x ∈ Ω, ρ 0 x = ρ₀ x) := by rfl

/-- Objective functional of the convex momentum-form scalar reaction-diffusion MFC problem. -/
def scalarMFCMomentumObj : ℝ :=
  (∫ t in (0 : ℝ)..T, ∫ x in Ω,
    (‖m t x‖ ^ 2 / (2 * V₁ (ρ t x)) + |s t x| ^ 2 / (2 * V₂ (ρ t x)) +
      β ^ 2 * ‖gradient (ρ t) x‖ ^ 2 / (2 * V₃ (ρ t x)) +
      (β ^ 2 / 2) * (varE (ρ t) x) ^ 2 * V₂ (ρ t x))) -
    (∫ t in (0 : ℝ)..T, F_pot (ρ t)) + G_term (ρ T) + β * (E_ener (ρ T) - E_ener ρ₀)

/-- Definitional unfolding of `scalarMFCMomentumObj`. -/
theorem scalarMFCMomentumObj_def :
    scalarMFCMomentumObj Ω V₁ V₂ V₃ E_ener F_pot G_term varE T β ρ₀ ρ m s =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (‖m t x‖ ^ 2 / (2 * V₁ (ρ t x)) + |s t x| ^ 2 / (2 * V₂ (ρ t x)) +
          β ^ 2 * ‖gradient (ρ t) x‖ ^ 2 / (2 * V₃ (ρ t x)) +
          (β ^ 2 / 2) * (varE (ρ t) x) ^ 2 * V₂ (ρ t x))) -
        (∫ t in (0 : ℝ)..T, F_pot (ρ t)) + G_term (ρ T) + β * (E_ener (ρ T) - E_ener ρ₀) := by rfl

/-- Evaluation formula for `scalarMFCMomentumObj`. -/
@[simp, grind =] theorem scalarMFCMomentumObj_apply :
    scalarMFCMomentumObj Ω V₁ V₂ V₃ E_ener F_pot G_term varE T β ρ₀ ρ m s =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (‖m t x‖ ^ 2 / (2 * V₁ (ρ t x)) + |s t x| ^ 2 / (2 * V₂ (ρ t x)) +
          β ^ 2 * ‖gradient (ρ t) x‖ ^ 2 / (2 * V₃ (ρ t x)) +
          (β ^ 2 / 2) * (varE (ρ t) x) ^ 2 * V₂ (ρ t x))) -
        (∫ t in (0 : ℝ)..T, F_pot (ρ t)) + G_term (ρ T) + β * (E_ener (ρ T) - E_ener ρ₀) := by rfl

/-- Infimum value of the convex momentum-form scalar reaction-diffusion MFC problem. -/
def scalarMFCMomentumInf : EReal := by
  classical exact ⨅ ρ', ⨅ m', ⨅ s',
    if IsScalarMFCMomentumAdmissible Ω D V₁ V₂ V₃ T β ρ₀ ρ' m' s' then
      ((scalarMFCMomentumObj Ω V₁ V₂ V₃ E_ener F_pot G_term varE T β ρ₀ ρ' m' s' : ℝ) : EReal)
    else ⊤

/-- Definitional unfolding of `scalarMFCMomentumInf`. -/
theorem scalarMFCMomentumInf_def :
    scalarMFCMomentumInf Ω D V₁ V₂ V₃ E_ener F_pot G_term varE T β ρ₀ = by
      classical exact ⨅ ρ', ⨅ m', ⨅ s',
        if IsScalarMFCMomentumAdmissible Ω D V₁ V₂ V₃ T β ρ₀ ρ' m' s' then
          ((scalarMFCMomentumObj Ω V₁ V₂ V₃ E_ener F_pot G_term varE T β ρ₀ ρ' m' s' : ℝ) : EReal)
        else ⊤ := by rfl

/-- Evaluation formula for `scalarMFCMomentumInf`. -/
@[simp, grind =] theorem scalarMFCMomentumInf_apply :
    scalarMFCMomentumInf Ω D V₁ V₂ V₃ E_ener F_pot G_term varE T β ρ₀ = by
      classical exact ⨅ ρ', ⨅ m', ⨅ s',
        if IsScalarMFCMomentumAdmissible Ω D V₁ V₂ V₃ T β ρ₀ ρ' m' s' then
          ((scalarMFCMomentumObj Ω V₁ V₂ V₃ E_ener F_pot G_term varE T β ρ₀ ρ' m' s' : ℝ) : EReal)
        else ⊤ := by rfl
end Defs

private lemma contDiff_driftFlux {d : ℕ} {V₁ e : ℝ → ℝ} (hV₁ : ContDiff ℝ 1 V₁)
    (he : ContDiff ℝ 3 e) {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ContDiff ℝ 2 (Function.uncurry ρ)) :
    ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      V₁ (ρ p.1 p.2) • gradient (fun y ↦ deriv e (ρ p.1 y)) p.2) := by
  have hde2 : ContDiff ℝ 2 (deriv e) := (he : ContDiff ℝ ((2 : WithTop ℕ∞) + 1) e).deriv'
  have hd2e1 : ContDiff ℝ 1 (deriv (deriv e)) :=
    (hde2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (deriv e)).deriv'
  have hρ1 : ContDiff ℝ 1 (Function.uncurry ρ) := hρ.of_le one_le_two
  rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        V₁ (ρ p.1 p.2) • gradient (fun y ↦ deriv e (ρ p.1 y)) p.2) =
      fun p ↦ (V₁ (Function.uncurry ρ p) * deriv (deriv e) (Function.uncurry ρ p)) •
        gradient (ρ p.1) p.2 from funext fun ⟨t, x⟩ ↦ by
    rw [gradient_comp_scalar ((hde2.of_le one_le_two).differentiable one_ne_zero (ρ t x))
      (((contDiff_slice_snd hρ t).of_le one_le_two).differentiable one_ne_zero x), smul_smul]; rfl]
  exact ((hV₁.comp hρ1).mul (hd2e1.comp hρ1)).smul (contDiff_space_gradient hρ)

/-- Exact 1-to-1 admissibility bijection between the unshifted reaction-diffusion MFC problem and
its momentum-source reformulation under `smfcMomentumFlux` and `smfcMomentumSource`. -/
theorem isScalarMFCVelocityAdmissible_iff_momentum {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    {V₁ V₂ e : ℝ → ℝ} (hV₁ : ContDiff ℝ 1 V₁) (hV₂ : ContDiff ℝ 1 V₂) (he : ContDiff ℝ 3 e)
    {T β : ℝ} (he2 : β = 0 ∨ ∀ r ∈ Ici (0 : ℝ), deriv (deriv e) r ≠ 0)
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {mTilde : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {sTilde : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsScalarMFCVelocityAdmissible Ω D V₁ V₂ (fun u x ↦ deriv e (u x)) T β ρ₀ ρ mTilde sTilde ↔
      IsScalarMFCMomentumAdmissible Ω D V₁ V₂ (v3OfHessian V₁ (deriv (deriv e))) T β ρ₀ ρ
        (smfcMomentumFlux β V₁ (fun u x ↦ deriv e (u x)) ρ mTilde)
        (smfcMomentumSource β V₂ (fun u x ↦ deriv e (u x)) ρ sTilde) := by
  let varE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u x ↦ deriv e (u x)
  let drF : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun s y ↦ V₁ (ρ s y) • gradient (varE (ρ s)) y
  have hde1 : ContDiff ℝ 1 (deriv e) :=
    (he : ContDiff ℝ ((2 : WithTop ℕ∞) + 1) e).deriv'.of_le one_le_two
  constructor
  · rintro ⟨hT, hβ, hD, hρ, hmT, hsT, hpos, hpde, hbc, hinit⟩
    have hdrF : ContDiff ℝ 1 (Function.uncurry drF) := contDiff_driftFlux hV₁ he hρ
    have hdrS : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        β * V₂ (ρ p.1 p.2) * varE (ρ p.1) p.2) :=
      (contDiff_const.mul (hV₂.comp (hρ.of_le one_le_two))).mul (hde1.comp (hρ.of_le one_le_two))
    have hm_cd : ContDiff ℝ 1 (Function.uncurry (smfcMomentumFlux β V₁ varE ρ mTilde)) := by
      rw [show Function.uncurry (smfcMomentumFlux β V₁ varE ρ mTilde) =
          fun p ↦ Function.uncurry mTilde p - β • Function.uncurry drF p from
        funext fun ⟨t, x⟩ ↦ by simp [drF, smfcMomentumFlux_apply, mul_smul]]
      exact hmT.sub (hdrF.const_smul β)
    refine ⟨hT, hβ, hD, hρ, hm_cd, hsT.sub hdrS,
      fun t ht x hx ↦ ⟨(hpos t ht x hx).1, (hpos t ht x hx).2.1, (hpos t ht x hx).2.2,
        he2.imp id fun hne ↦ v3OfHessian_pos (hpos t ht x hx).2.1 (hne (ρ t x) (hpos t ht x hx).1)⟩,
      fun t ht x hx ↦ ?_, hbc, hinit⟩
    have hdiv : fderivDivergence (smfcMomentumFlux β V₁ varE ρ mTilde t) x =
        fderivDivergence (mTilde t) x - β * fderivDivergence (drF t) x := by
      rw [show smfcMomentumFlux β V₁ varE ρ mTilde t = fun y ↦ mTilde t y + (-β) • drF t y from
        funext fun y ↦ by simp [drF, smfcMomentumFlux_apply, sub_eq_add_neg, mul_smul, neg_smul],
        fderivDivergence_add_smul ((contDiff_slice_snd hmT t).differentiable one_ne_zero x)
          ((contDiff_slice_snd hdrF t).differentiable one_ne_zero x) (-β)]; ring
    rw [hdiv, smfcMomentumSource_apply]; linarith [hpde t ht x hx]
  · rintro ⟨hT, hβ, hD, hρ, hm, hs, hpos, hpde, hbc, hinit⟩
    have hdrF : ContDiff ℝ 1 (Function.uncurry drF) := contDiff_driftFlux hV₁ he hρ
    have hdrS : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        β * V₂ (ρ p.1 p.2) * varE (ρ p.1) p.2) :=
      (contDiff_const.mul (hV₂.comp (hρ.of_le one_le_two))).mul (hde1.comp (hρ.of_le one_le_two))
    have hmT_cd : ContDiff ℝ 1 (Function.uncurry mTilde) := by
      rw [show Function.uncurry mTilde =
          fun p ↦ Function.uncurry (smfcMomentumFlux β V₁ varE ρ mTilde) p +
            β • Function.uncurry drF p from
        funext fun ⟨t, x⟩ ↦ by simp [drF, smfcMomentumFlux_apply, mul_smul]]
      exact hm.add (hdrF.const_smul β)
    have hsT_cd : ContDiff ℝ 1 (Function.uncurry sTilde) := by
      rw [show Function.uncurry sTilde =
          fun p ↦ Function.uncurry (smfcMomentumSource β V₂ varE ρ sTilde) p +
            β * V₂ (ρ p.1 p.2) * varE (ρ p.1) p.2 from
        funext fun ⟨t, x⟩ ↦ by simp [smfcMomentumSource_apply]]
      exact hs.add hdrS
    refine ⟨hT, hβ, hD, hρ, hmT_cd, hsT_cd,
      fun t ht x hx ↦ ⟨(hpos t ht x hx).1, (hpos t ht x hx).2.1, (hpos t ht x hx).2.2.1⟩,
      fun t ht x hx ↦ ?_, hbc, hinit⟩
    have hdiv : fderivDivergence (mTilde t) x =
        fderivDivergence (smfcMomentumFlux β V₁ varE ρ mTilde t) x +
          β * fderivDivergence (drF t) x := by
      rw [show mTilde t = fun y ↦ smfcMomentumFlux β V₁ varE ρ mTilde t y + β • drF t y from
        funext fun y ↦ by simp [drF, smfcMomentumFlux_apply, mul_smul],
        fderivDivergence_add_smul ((contDiff_slice_snd hm t).differentiable one_ne_zero x)
          ((contDiff_slice_snd hdrF t).differentiable one_ne_zero x) β]
    have hsrc : sTilde t x = smfcMomentumSource β V₂ varE ρ sTilde t x +
        β * V₂ (ρ t x) * varE (ρ t) x := by simp [smfcMomentumSource_apply]
    rw [hdiv, hsrc]; linarith [hpde t ht x hx]

/-- Gauss–Green and fundamental-theorem-of-calculus action identity transforming the kinetic
integral of an admissible scalar MFC trajectory under the momentum-source change of variables. -/
theorem smfc2_action_identity {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {D : GaussGreenBundle d}
    {V₁ V₂ e : ℝ → ℝ} (hV₁ : ContDiff ℝ 1 V₁) (hV₂ : ContDiff ℝ 1 V₂) (he : ContDiff ℝ 3 e)
    {T β : ℝ} (he2 : β = 0 ∨ ∀ r ∈ Ici (0 : ℝ), deriv (deriv e) r ≠ 0)
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {mTilde : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {sTilde : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsScalarMFCVelocityAdmissible Ω D V₁ V₂ (fun u x ↦ deriv e (u x)) T β ρ₀ ρ
      mTilde sTilde) :
    let varE := fun (u : EuclideanSpace ℝ (Fin d) → ℝ) x ↦ deriv e (u x)
    let m := smfcMomentumFlux β V₁ varE ρ mTilde
    let s := smfcMomentumSource β V₂ varE ρ sTilde
    let V₃ := v3OfHessian V₁ (deriv (deriv e))
    (∫ t in (0 : ℝ)..T, ∫ x in Ω, scalarMFCRunCost V₁ V₂ (ρ t x) (mTilde t x) (sTilde t x)) =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (‖m t x‖ ^ 2 / (2 * V₁ (ρ t x)) + |s t x| ^ 2 / (2 * V₂ (ρ t x)) +
          β ^ 2 * ‖gradient (ρ t) x‖ ^ 2 / (2 * V₃ (ρ t x)) +
          (β ^ 2 / 2) * (varE (ρ t) x) ^ 2 * V₂ (ρ t x))) +
        β * (integralFunctional Ω e (ρ T) - integralFunctional Ω e ρ₀) := by
  intro varE m s V₃
  rcases (isScalarMFCVelocityAdmissible_iff_momentum hV₁ hV₂ he he2).mp hadm with
    ⟨hT, _, hD, hρ, hm, hs, hpos, hpde, hbc, hinit⟩
  have hde2 : ContDiff ℝ 2 (deriv e) := (he : ContDiff ℝ ((2 : WithTop ℕ∞) + 1) e).deriv'
  have hd2e1 : ContDiff ℝ 1 (deriv (deriv e)) :=
    (hde2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (deriv e)).deriv'
  have hρ1 : ContDiff ℝ 1 (Function.uncurry ρ) := hρ.of_le one_le_two
  let Q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    ‖m t x‖ ^ 2 / (2 * V₁ (ρ t x)) + |s t x| ^ 2 / (2 * V₂ (ρ t x)) +
      β ^ 2 * ‖gradient (ρ t) x‖ ^ 2 / (2 * V₃ (ρ t x)) +
      (β ^ 2 / 2) * (varE (ρ t) x) ^ 2 * V₂ (ρ t x)
  let Crs : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    ⟪m t x, gradient (varE (ρ t)) x⟫_ℝ + s t x * varE (ρ t) x
  have hV₃_cont : β = 0 ∨ ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ V₃ (ρ p.1 p.2))
      (Icc 0 T ×ˢ closure Ω) := by
    rcases eq_or_ne β 0 with rfl | hβne
    · exact Or.inl rfl
    · exact Or.inr (((continuousOn_const (c := (1 : ℝ))).div
        ((hV₁.continuous.comp hρ1.continuous).mul
          ((hd2e1.continuous.comp hρ1.continuous).pow 2)).continuousOn fun ⟨t, x⟩ ⟨ht, hx⟩ ↦
        mul_ne_zero (hpos t ht x hx).2.1.ne'
          (pow_ne_zero 2 ((he2.resolve_left hβne) (ρ t x) (hpos t ht x hx).1))).congr
        fun ⟨t, x⟩ _ ↦ by dsimp only [V₃, Function.uncurry]; rw [v3OfHessian_apply]; rfl)
  have hQ_cont : ContinuousOn (Function.uncurry Q) (Icc 0 T ×ˢ closure Ω) :=
    (continuousOn_kinetic_grad hV₁.continuous.continuousOn hV₂.continuous.continuousOn hρ
      hV₃_cont hm hs hpos).add
      ((continuous_const.mul (((hde2.of_le one_le_two).continuous.comp hρ1.continuous).pow 2)).mul
        (hV₂.continuous.comp hρ1.continuous)).continuousOn
  have hgrad_varE_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      gradient (varE (ρ p.1)) p.2) := by
    rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gradient (varE (ρ p.1)) p.2) =
        fun p ↦ deriv (deriv e) (Function.uncurry ρ p) • gradient (ρ p.1) p.2 from
      funext fun ⟨t, x⟩ ↦ gradient_comp_scalar
        ((hde2.of_le one_le_two).differentiable one_ne_zero (ρ t x))
        (((contDiff_slice_snd hρ t).of_le one_le_two).differentiable one_ne_zero x)]
    exact (hd2e1.continuous.comp hρ1.continuous).smul (contDiff_space_gradient hρ).continuous
  have hCrs_cont : ContinuousOn (Function.uncurry Crs) (Icc 0 T ×ˢ closure Ω) :=
    ((hm.continuous.inner hgrad_varE_cont).add
      (hs.continuous.mul ((hde2.of_le one_le_two).continuous.comp hρ1.continuous))).continuousOn
  have hpoint : ∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
      scalarMFCRunCost V₁ V₂ (ρ t x) (mTilde t x) (sTilde t x) = Q t x + β * Crs t x := by
    intro t ht x hx
    obtain ⟨h0, h1, h2, _⟩ := hpos t ht x (subset_closure hx)
    have hmT_eq : mTilde t x = m t x + (β * V₁ (ρ t x)) • gradient (varE (ρ t)) x := by
      simp [m, smfcMomentumFlux_apply]
    have hsT_eq : sTilde t x = s t x + β * V₂ (ρ t x) * varE (ρ t) x := by
      simp [s, smfcMomentumSource_apply]
    have hv3_term : (β * V₁ (ρ t x)) ^ 2 * ‖gradient (varE (ρ t)) x‖ ^ 2 / (2 * V₁ (ρ t x)) =
        β ^ 2 * ‖gradient (ρ t) x‖ ^ 2 / (2 * V₃ (ρ t x)) := by
      rcases eq_or_ne β 0 with rfl | hβne
      · simp
      · have hd2_ne : deriv (deriv e) (ρ t x) ≠ 0 := (he2.resolve_left hβne) (ρ t x) h0
        rw [gradient_comp_scalar ((hde2.of_le one_le_two).differentiable one_ne_zero (ρ t x))
          (((contDiff_slice_snd hρ t).of_le one_le_two).differentiable one_ne_zero x),
          norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
        simp only [V₃, v3OfHessian_apply]; field_simp [h1.ne', hd2_ne]
    rw [scalarMFCRunCost_apply, hmT_eq, hsT_eq, norm_add_sq_real, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs, add_div, hv3_term]
    dsimp only [Q, Crs]; rw [sq_abs]; field_simp [h1.ne', h2.ne']; ring
  have hspatial : ∀ t ∈ Icc 0 T,
      (∫ x in Ω, scalarMFCRunCost V₁ V₂ (ρ t x) (mTilde t x) (sTilde t x)) =
        (∫ x in Ω, Q t x) + β * ∫ x in Ω, varE (ρ t) x * deriv (fun u ↦ ρ u x) t := by
    intro t ht
    rw [setIntegral_congr_fun hΩm fun x hx ↦ hpoint t ht x hx,
      integral_add
        (integrableOn_of_continuousOn_closure hΩm hΩb (continuousOn_slice_snd hQ_cont ht))
        ((integrableOn_of_continuousOn_closure hΩm hΩb
          (continuousOn_slice_snd hCrs_cont ht)).const_mul β), integral_const_mul]
    congr 1; congr 1
    have hφ_cd : ContDiff ℝ 1 (varE (ρ t)) :=
      (hde2.of_le one_le_two).comp ((contDiff_slice_snd hρ t).of_le one_le_two)
    have hm_cd : ContDiff ℝ 1 (m t) := contDiff_slice_snd hm t
    have hibp := integral_mul_fderivDivergence_eq_neg_integral_inner_gradient hD hφ_cd hm_cd
      (hbc t ht)
    have hinner_int : IntegrableOn (fun x ↦ ⟪m t x, gradient (varE (ρ t)) x⟫_ℝ) Ω volume :=
      integrableOn_of_continuousOn_closure hΩm hΩb
        ((hm_cd.continuous.inner (hgrad_varE_cont.comp
          ((continuous_const (y := t)).prodMk continuous_id))).continuousOn)
    have hsrc_int : IntegrableOn (fun x ↦ s t x * varE (ρ t) x) Ω volume :=
      integrableOn_of_continuousOn_closure hΩm hΩb
        (((contDiff_slice_snd hs t).continuous.mul hφ_cd.continuous).continuousOn)
    have hdiv_int : IntegrableOn (fun x ↦ varE (ρ t) x * fderivDivergence (m t) x) Ω volume :=
      integrableOn_of_continuousOn_closure hΩm hΩb
        ((hφ_cd.continuous.mul ((continuous_space_fderivDivergence hm).comp
          ((continuous_const (y := t)).prodMk continuous_id))).continuousOn)
    dsimp only [Crs]
    rw [integral_add hinner_int hsrc_int,
      show (∫ x in Ω, ⟪m t x, gradient (varE (ρ t)) x⟫_ℝ) =
        - ∫ x in Ω, varE (ρ t) x * fderivDivergence (m t) x by
        rw [integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm _ _)]; linarith,
      neg_add_eq_sub, ← integral_sub hsrc_int hdiv_int]
    exact setIntegral_congr_fun hΩm fun x hx ↦ by
      have hpde_x : deriv (fun u ↦ ρ u x) t + fderivDivergence (m t) x - s t x = 0 :=
        hpde t ht x hx
      linear_combination -varE (ρ t) x * hpde_x
  let dtH : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ varE (ρ t) x * deriv (fun u ↦ ρ u x) t
  have hdtH_cont : ContinuousOn (Function.uncurry dtH) (Icc 0 T ×ˢ closure Ω) :=
    ((((hde2.of_le one_le_two).continuous.comp hρ1.continuous).mul
      (continuous_deriv_time hρ1)).continuousOn)
  have hint_Q := intervalIntegrable_setIntegral_of_continuousOn hΩm hΩb hT.le hQ_cont
  have hint_dt := intervalIntegrable_setIntegral_of_continuousOn hΩm hΩb hT.le hdtH_cont
  have hftc : (∫ t in (0 : ℝ)..T, ∫ x in Ω, dtH t x) =
      integralFunctional Ω e (ρ T) - integralFunctional Ω e ρ₀ :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasL2Variation_iff Ω (integralFunctional Ω e) varE ρ t |>.mp
        (integralFunctional_hasL2Variation hΩm hΩb (he.of_le (by norm_num)) hρ1 t)) hint_dt).trans
      (by simp only [integralFunctional_apply]
          exact sub_right_inj.mpr (setIntegral_congr_fun hΩm fun x hx ↦ by rw [hinit x hx]))
  rw [intervalIntegral.integral_congr fun t ht ↦ hspatial t (by rwa [Set.uIcc_of_le hT.le] at ht),
    intervalIntegral.integral_add hint_Q (hint_dt.const_mul β),
    intervalIntegral.integral_const_mul, hftc]

/-- Equivalence between the unshifted reaction-diffusion scalar MFC problem and its drift-free
momentum-source reformulation. -/
theorem smfc2_equiv {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {D : GaussGreenBundle d}
    {V₁ V₂ e : ℝ → ℝ} (hV₁ : ContDiff ℝ 1 V₁) (hV₂ : ContDiff ℝ 1 V₂) (he : ContDiff ℝ 3 e)
    (F_pot G_term : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    {T β : ℝ} (he2 : β = 0 ∨ ∀ r ∈ Ici (0 : ℝ), deriv (deriv e) r ≠ 0)
    (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    scalarMFCVelocityInf Ω D V₁ V₂ F_pot G_term (fun u x ↦ deriv e (u x)) T β ρ₀ =
      scalarMFCMomentumInf Ω D V₁ V₂ (v3OfHessian V₁ (deriv (deriv e)))
        (integralFunctional Ω e) F_pot G_term (fun u x ↦ deriv e (u x)) T β ρ₀ := by
  classical
  let varE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u x ↦ deriv e (u x)
  let V₃ : ℝ → ℝ := v3OfHessian V₁ (deriv (deriv e))
  refine le_antisymm ?_ ?_
  · rw [scalarMFCMomentumInf_apply]
    refine le_iInf fun ρ ↦ le_iInf fun m ↦ le_iInf fun s ↦ ?_
    by_cases hmadm : IsScalarMFCMomentumAdmissible Ω D V₁ V₂ V₃ T β ρ₀ ρ m s
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hmadm)]
      let mTilde : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
        fun t x ↦ m t x + (β * V₁ (ρ t x)) • gradient (varE (ρ t)) x
      let sTilde : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
        fun t x ↦ s t x + β * V₂ (ρ t x) * varE (ρ t) x
      have hm_back : smfcMomentumFlux β V₁ varE ρ mTilde = m := by
        ext t x j; simp [mTilde, smfcMomentumFlux_apply]
      have hs_back : smfcMomentumSource β V₂ varE ρ sTilde = s := by
        ext t x; simp [sTilde, smfcMomentumSource_apply]
      have hadm : IsScalarMFCVelocityAdmissible Ω D V₁ V₂ varE T β ρ₀ ρ mTilde sTilde :=
        (isScalarMFCVelocityAdmissible_iff_momentum hV₁ hV₂ he he2).mpr
          (by rwa [hm_back, hs_back])
      have hact := smfc2_action_identity hΩm hΩb hV₁ hV₂ he he2 hadm
      dsimp only at hact; rw [hm_back, hs_back] at hact; rw [scalarMFCVelocityInf_apply]
      refine le_trans (iInf_le_of_le ρ (iInf_le_of_le mTilde (iInf_le _ sTilde))) ?_
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hadm), EReal.coe_le_coe_iff,
        scalarMFCVelocityObj_apply, scalarMFCMomentumObj_apply, hact]; linarith
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hmadm h)]; exact le_top
  · rw [scalarMFCVelocityInf_apply]
    refine le_iInf fun ρ ↦ le_iInf fun mTilde ↦ le_iInf fun sTilde ↦ ?_
    by_cases hadm : IsScalarMFCVelocityAdmissible Ω D V₁ V₂ varE T β ρ₀ ρ mTilde sTilde
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hadm)]
      let m := smfcMomentumFlux β V₁ varE ρ mTilde
      let s := smfcMomentumSource β V₂ varE ρ sTilde
      have hmadm := (isScalarMFCVelocityAdmissible_iff_momentum hV₁ hV₂ he he2).mp hadm
      have hact := smfc2_action_identity hΩm hΩb hV₁ hV₂ he he2 hadm
      dsimp only at hact; rw [scalarMFCMomentumInf_apply]
      refine le_trans (iInf_le_of_le ρ (iInf_le_of_le m (iInf_le _ s))) ?_
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hmadm), EReal.coe_le_coe_iff,
        scalarMFCVelocityObj_apply, scalarMFCMomentumObj_apply, hact]; linarith
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hadm h)]; exact le_top

/-- Simplification of `scalarMFCMomentumObj` when the running Fisher-reaction term and terminal
entropy functional are absorbed into local potential and terminal densities $F$ and $G$. -/
theorem smfc2_FG_shift {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {D : GaussGreenBundle d}
    {T β : ℝ} {V₁ V₂ V₃ : ℝ → ℝ} (hV₁ : ContinuousOn V₁ (Ici 0)) (hV₂ : ContinuousOn V₂ (Ici 0))
    (hV₃ : β = 0 ∨ ContinuousOn V₃ (Ici 0))
    {E_ener F_pot G_term : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {varE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsScalarMFCMomentumAdmissible Ω D V₁ V₂ V₃ T β ρ₀ ρ m s)
    (hvarE : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ varE (ρ p.1) p.2)
      (Icc 0 T ×ˢ closure Ω))
    {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hF_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ F p.1 p.2 (ρ p.1 p.2))
      (Icc 0 T ×ˢ closure Ω))
    {G : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hF : ∀ t ∈ Icc 0 T, (∫ x in Ω, F t x (ρ t x)) =
      F_pot (ρ t) - ∫ x in Ω, (β ^ 2 / 2) * (varE (ρ t) x) ^ 2 * V₂ (ρ t x))
    (hG : (∫ x in Ω, G x (ρ T x)) = G_term (ρ T) + β * E_ener (ρ T)) :
    scalarMFCMomentumObj Ω V₁ V₂ V₃ E_ener F_pot G_term varE T β ρ₀ ρ m s =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (‖m t x‖ ^ 2 / (2 * V₁ (ρ t x)) + |s t x| ^ 2 / (2 * V₂ (ρ t x)) +
          β ^ 2 * ‖gradient (ρ t) x‖ ^ 2 / (2 * V₃ (ρ t x)) - F t x (ρ t x))) +
        (∫ x in Ω, G x (ρ T x)) - β * E_ener ρ₀ := by
  rcases hadm with ⟨hT, _, _, hρ, hm, hs, hpos, _, _, _⟩
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc 0 T ×ˢ closure Ω
  have hρ_maps : MapsTo (Function.uncurry ρ) K (Ici 0) := fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (hpos t ht x hx).1
  let Q₀ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    ‖m t x‖ ^ 2 / (2 * V₁ (ρ t x)) + |s t x| ^ 2 / (2 * V₂ (ρ t x)) +
      β ^ 2 * ‖gradient (ρ t) x‖ ^ 2 / (2 * V₃ (ρ t x))
  let R₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    (β ^ 2 / 2) * (varE (ρ t) x) ^ 2 * V₂ (ρ t x)
  let F_eval : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ F t x (ρ t x)
  have hF_eval_cont : ContinuousOn (Function.uncurry F_eval) K := hF_cont
  have hQ₀_cont : ContinuousOn (Function.uncurry Q₀) K :=
    continuousOn_kinetic_grad hV₁ hV₂ hρ
      (hV₃.imp id fun h3 ↦ h3.comp hρ.continuous.continuousOn hρ_maps) hm hs hpos
  have hR₂_cont : ContinuousOn (Function.uncurry R₂) K :=
    (continuousOn_const.mul (hvarE.pow 2)).mul (hV₂.comp hρ.continuous.continuousOn hρ_maps)
  have hint_Q₀ := intervalIntegrable_setIntegral_of_continuousOn hΩm hΩb hT.le hQ₀_cont
  have hint_R₂ := intervalIntegrable_setIntegral_of_continuousOn hΩm hΩb hT.le hR₂_cont
  have hint_F := intervalIntegrable_setIntegral_of_continuousOn hΩm hΩb hT.le hF_eval_cont
  have hF_pot_eq : (∫ t in (0 : ℝ)..T, F_pot (ρ t)) =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω, F_eval t x) + ∫ t in (0 : ℝ)..T, ∫ x in Ω, R₂ t x := by
    rw [intervalIntegral.integral_congr fun t ht ↦
      show F_pot (ρ t) = (∫ x in Ω, F_eval t x) + ∫ x in Ω, R₂ t x by
        linarith [hF t (by rwa [Set.uIcc_of_le hT.le] at ht)],
      intervalIntegral.integral_add hint_F hint_R₂]
  have hrun_split : (∫ t in (0 : ℝ)..T, ∫ x in Ω, (Q₀ t x + R₂ t x)) =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω, Q₀ t x) + ∫ t in (0 : ℝ)..T, ∫ x in Ω, R₂ t x := by
    rw [intervalIntegral.integral_congr fun t ht ↦ by
      have ht' : t ∈ Icc 0 T := by rwa [Set.uIcc_of_le hT.le] at ht
      exact integral_add
        (integrableOn_of_continuousOn_closure hΩm hΩb (continuousOn_slice_snd hQ₀_cont ht'))
        (integrableOn_of_continuousOn_closure hΩm hΩb (continuousOn_slice_snd hR₂_cont ht')),
      intervalIntegral.integral_add hint_Q₀ hint_R₂]
  have hsub_merge : (∫ t in (0 : ℝ)..T, ∫ x in Ω, (Q₀ t x - F_eval t x)) =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω, Q₀ t x) - ∫ t in (0 : ℝ)..T, ∫ x in Ω, F_eval t x := by
    rw [intervalIntegral.integral_congr fun t ht ↦ by
      have ht' : t ∈ Icc 0 T := by rwa [Set.uIcc_of_le hT.le] at ht
      exact integral_sub
        (integrableOn_of_continuousOn_closure hΩm hΩb (continuousOn_slice_snd hQ₀_cont ht'))
        (integrableOn_of_continuousOn_closure hΩm hΩb (continuousOn_slice_snd hF_eval_cont ht')),
      intervalIntegral.integral_sub hint_Q₀ hint_F]
  dsimp only [Q₀, R₂, F_eval] at hrun_split hF_pot_eq hsub_merge
  rw [scalarMFCMomentumObj_apply, hrun_split, hF_pot_eq, hsub_merge]; linarith [hG]

end MomentumReformulation

end Papers.arxiv_2306_06287

end

end
