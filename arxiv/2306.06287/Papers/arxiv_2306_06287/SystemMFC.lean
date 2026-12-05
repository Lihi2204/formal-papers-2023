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

public import PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2306_06287.Distances

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multi-Species Reaction-Diffusion Mean Field Control and Pairwise Reaction Graphs (§2.3)

Formalization of §2.3 and the multi-species Appendix reformulation proof of `arXiv:2306.06287v1`,
verified under standard Lean axioms: velocity-form and momentum-form system MFC problems, action
identity (`vmfc2_action_identity`), infimum equivalence (`vmfc2_equiv`), repaired potential/terminal
absorption (`vmfc2_FG_shift`) with a unit-ball counterexample for the omitted `\gamma_{j,p}` factor
(`exists_counterexample_vmfc2_FG_literal_omitted_gamma`), pairwise reaction incidence matrices and
graphs, Table 2 concavity/convexity, and a unit-ball witness (`exists_ball_systemMFC_witness`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_06287

open Filter MeasureTheory Metric PaperLib.MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace RealInnerProductSpace Topology

private lemma continuousOn_slice_sys {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {a b : ℝ} {S : Set E} {H : ℝ → E → F}
    (hH : ContinuousOn (Function.uncurry H) (Icc a b ×ˢ S)) {t : ℝ} (ht : t ∈ Icc a b) :
    ContinuousOn (H t) S :=
  hH.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦ ⟨ht, hx⟩

private lemma isFiniteMeasure_bdd_sys {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded Ω) : IsFiniteMeasure (volume.restrict Ω) :=
  ⟨(Measure.restrict_apply_univ _).symm ▸
    (measure_mono subset_closure).trans_lt hΩ.isCompact_closure.measure_lt_top⟩

private lemma integrableOn_contOn_sys {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (closure Ω)) : IntegrableOn f Ω volume := by
  have := isFiniteMeasure_bdd_sys hΩb
  obtain ⟨C, hC⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hf
  refine Integrable.mono' (integrable_const C) ((hf.aestronglyMeasurable
    isClosed_closure.measurableSet).mono_measure (Measure.restrict_mono subset_closure le_rfl)) ?_
  filter_upwards [ae_restrict_mem hΩm] with x hx using hC x (subset_closure hx)

private lemma intervalIntegrable_setIntegral_sys {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {T : ℝ} (hT : 0 ≤ T)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : ContinuousOn (Function.uncurry H) (Icc 0 T ×ˢ closure Ω)) :
    IntervalIntegrable (fun t ↦ ∫ x in Ω, H t x) volume 0 T := by
  have := isFiniteMeasure_bdd_sys hΩb
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hΩb.isCompact_closure).exists_bound_of_continuousOn hH
  refine (MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ C)
    (fun t ht ↦ ((hH.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hx ↦ ⟨ht, hx⟩).aestronglyMeasurable isClosed_closure.measurableSet).mono_measure
        (Measure.restrict_mono subset_closure le_rfl)) (fun t ht ↦ ?_) (integrable_const C)
    ?_).intervalIntegrable_of_Icc hT
  · filter_upwards [ae_restrict_mem hΩm] with x hx using hC (t, x) ⟨ht, subset_closure hx⟩
  · filter_upwards [ae_restrict_mem hΩm] with x hx
    exact hH.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, subset_closure hx⟩

private lemma integrable_sum_sys {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧ (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    obtain ⟨hti, hteq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfa := hf a (Finset.mem_insert_self a t)
    refine ⟨(hfa.add hti).congr (ae_of_all _ fun x ↦ by simp [Finset.sum_insert hat]), ?_⟩
    simp only [Finset.sum_insert hat]; rw [integral_add hfa hti, hteq]

private lemma intervalIntegral_sum_sys {ι : Type*} (s : Finset ι) {a b : ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  suffices IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b ∧
      (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t from this.2
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k t hkt ih =>
    obtain ⟨hti, hteq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfk := hf k (Finset.mem_insert_self k t)
    refine ⟨(hfk.add hti).congr (fun _ _ ↦ by simp [Finset.sum_insert hkt]), ?_⟩
    simp only [Finset.sum_insert hkt]; rw [intervalIntegral.integral_add hfk hti, hteq]

private lemma continuous_deriv_time_sys {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : ℝ → E → ℝ} (hρ : ContDiff ℝ 1 (Function.uncurry ρ)) :
    Continuous (fun p : ℝ × E ↦ deriv (fun u ↦ ρ u p.2) p.1) := by
  have heq : (fun p : ℝ × E ↦ deriv (fun u ↦ ρ u p.2) p.1) =
      fun p ↦ fderiv ℝ (Function.uncurry ρ) p (1, 0) := funext fun ⟨t, x⟩ ↦ by
    have hdiff := (hρ.differentiable one_ne_zero (t, x)).hasFDerivAt
    have hmk : HasFDerivAt (fun u : ℝ ↦ (u, x)) ((ContinuousLinearMap.id ℝ ℝ).prod 0) t :=
      (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
    refine ((hdiff.comp t hmk).hasDerivAt.congr_deriv ?_).deriv; simp
  rw [heq]; exact (hρ.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma contDiff_slice_sys {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞} {g : ℝ → E → F}
    (hg : ContDiff ℝ n (Function.uncurry g)) (t : ℝ) : ContDiff ℝ n (g t) :=
  hg.comp (contDiff_const.prodMk contDiff_id)

private lemma contDiff_space_grad_sys {d : ℕ} {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ContDiff ℝ 2 (Function.uncurry ρ)) :
    ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gradient (ρ p.1) p.2) := by
  let J : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
    (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)
  let R : (ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ _ _ ℝ).flip J)
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gradient (ρ p.1) p.2) =
      fun p ↦ R (fderiv ℝ (Function.uncurry ρ) p) := by
    ext ⟨t, x⟩ j
    have hmk : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (t, y)) J x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have hd : HasFDerivAt (ρ t) ((fderiv ℝ (Function.uncurry ρ) (t, x)).comp J) x :=
      ((hρ.of_le one_le_two).differentiable one_ne_zero (t, x)).hasFDerivAt.comp x hmk
    dsimp only; rw [(hasFDerivAt_iff_hasGradientAt.mp hd).gradient]; rfl
  rw [heq]; exact R.contDiff.comp (hρ.fderiv_right le_rfl)

private lemma continuous_fderivDiv_sys {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F) :
    Continuous (fderivDivergence F) := by
  rw [fderivDivergence_def]
  exact continuous_finsetSum _ fun j _ ↦
    (((EuclideanSpace.proj j).contDiff.comp hF).continuous_fderiv one_ne_zero).clm_apply
      continuous_const

private lemma fderivDiv_add_smul_sys {d : ℕ}
    {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) (c : ℝ) :
    fderivDivergence (fun y ↦ F y + c • G y) x =
      fderivDivergence F x + c * fderivDivergence G x := by
  rw [fderivDivergence_apply, fderivDivergence_apply, fderivDivergence_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hFj : HasFDerivAt (fun y ↦ F y j) (fderiv ℝ (fun y ↦ F y j) x) x :=
    (pj.differentiableAt.comp x hF).hasFDerivAt
  have hGj : HasFDerivAt (fun y ↦ G y j) (fderiv ℝ (fun y ↦ G y j) x) x :=
    (pj.differentiableAt.comp x hG).hasFDerivAt
  have hsum : fderiv ℝ (fun y ↦ F y j + c * G y j) x =
      fderiv ℝ (fun y ↦ F y j) x + c • fderiv ℝ (fun y ↦ G y j) x :=
    (hFj.add (hGj.const_smul c)).fderiv
  change fderiv ℝ (fun y ↦ F y j + c * G y j) x (EuclideanSpace.single j 1) = _
  rw [hsum]; simp

private lemma contDiff_driftFlux_sys {d : ℕ} {V₁ e : ℝ → ℝ} (hV₁ : ContDiff ℝ 1 V₁)
    (he : ContDiff ℝ 3 e) {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ContDiff ℝ 2 (Function.uncurry ρ)) :
    ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      V₁ (ρ p.1 p.2) • gradient (fun y ↦ deriv e (ρ p.1 y)) p.2) := by
  have hde2 : ContDiff ℝ 2 (deriv e) := (he : ContDiff ℝ ((2 : WithTop ℕ∞) + 1) e).deriv'
  have hd2e1 : ContDiff ℝ 1 (deriv (deriv e)) :=
    (hde2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (deriv e)).deriv'
  have hρ1 : ContDiff ℝ 1 (Function.uncurry ρ) := hρ.of_le one_le_two
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        V₁ (ρ p.1 p.2) • gradient (fun y ↦ deriv e (ρ p.1 y)) p.2) =
      fun p ↦ (V₁ (Function.uncurry ρ p) * deriv (deriv e) (Function.uncurry ρ p)) •
        gradient (ρ p.1) p.2 := funext fun ⟨t, x⟩ ↦ by
    have hg : gradient (fun y ↦ deriv e (ρ t y)) x = deriv (deriv e) (ρ t x) • gradient (ρ t) x :=
      (((hde2.of_le one_le_two).differentiable one_ne_zero (ρ t x)).hasDerivAt.comp_hasGradientAt
        (((contDiff_slice_sys hρ t).of_le one_le_two).differentiable
          one_ne_zero x).hasGradientAt).gradient
    dsimp only; rw [hg, smul_smul]; rfl
  rw [heq]; exact ((hV₁.comp hρ1).mul (hd2e1.comp hρ1)).smul (contDiff_space_grad_sys hρ)

private lemma convexOn_sum_sys {E ι : Type*} [AddCommMonoid E] [Module ℝ E] {S : Set E}
    (hS : Convex ℝ S) (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ S (f i)) :
    ConvexOn ℝ S (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hS
  | @insert a t hat ih =>
    simp only [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Multi-Species Reaction-Diffusion Mean Field Control Problem -/

section VelocityFormulation

section
variable {d M R : ℕ} (V₁ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
  (ρ : Fin M → ℝ) (mTilde : Fin M → EuclideanSpace ℝ (Fin d)) (sTilde : Fin R → ℝ)

/-- Pointwise kinetic running cost density for the multi-species MFC problem. -/
def systemMFCRunCost : ℝ :=
  (∑ i : Fin M, ‖mTilde i‖ ^ 2 / (2 * V₁ i (ρ i))) + ∑ p : Fin R, |sTilde p| ^ 2 / (2 * V₂ p ρ)

/-- Definitional unfolding of `systemMFCRunCost`. -/
theorem systemMFCRunCost_def : systemMFCRunCost V₁ V₂ ρ mTilde sTilde =
    (∑ i, ‖mTilde i‖ ^ 2 / (2 * V₁ i (ρ i))) + ∑ p, |sTilde p| ^ 2 / (2 * V₂ p ρ) := by rfl

/-- Pointwise evaluation of `systemMFCRunCost`. -/
@[simp, grind =] theorem systemMFCRunCost_apply : systemMFCRunCost V₁ V₂ ρ mTilde sTilde =
    (∑ i, ‖mTilde i‖ ^ 2 / (2 * V₁ i (ρ i))) + ∑ p, |sTilde p| ^ 2 / (2 * V₂ p ρ) := by rfl
end

/-- Nonnegativity of `systemMFCRunCost` when all species and reaction mobilities are nonnegative. -/
theorem systemMFCRunCost_nonneg {d M R : ℕ} {V₁ : Fin M → ℝ → ℝ} {V₂ : Fin R → (Fin M → ℝ) → ℝ}
    {ρ : Fin M → ℝ} (h₁ : ∀ i, 0 ≤ V₁ i (ρ i)) (h₂ : ∀ p, 0 ≤ V₂ p ρ)
    (mTilde : Fin M → EuclideanSpace ℝ (Fin d)) (sTilde : Fin R → ℝ) :
    0 ≤ systemMFCRunCost V₁ V₂ ρ mTilde sTilde :=
  add_nonneg (Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (mul_nonneg two_pos.le (h₁ i)))
    (Finset.sum_nonneg fun p _ ↦ div_nonneg (sq_nonneg _) (mul_nonneg two_pos.le (h₂ p)))

section
variable {d M R : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (D : GaussGreenBundle d)
  (Γ : Matrix (Fin M) (Fin R) ℝ) (V₁ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
  (F_pot G_term : (Fin M → EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
  (varE : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
  (T β : ℝ) (ρ₀ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
  (ρ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (mTilde : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (sTilde : Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)

/-- Admissibility predicate for the unshifted multi-species reaction-diffusion MFC problem. -/
def IsSystemMFCVelocityAdmissible : Prop :=
  0 < T ∧ 0 ≤ β ∧ IsGaussGreenBoundaryDomain Ω D ∧
    (∀ i, ContDiff ℝ 2 (Function.uncurry (ρ i))) ∧
    (∀ i, ContDiff ℝ 1 (Function.uncurry (mTilde i))) ∧
    (∀ p, ContDiff ℝ 1 (Function.uncurry (sTilde p))) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
      (∀ i, 0 ≤ ρ i t x ∧ 0 < V₁ i (ρ i t x)) ∧ (∀ p, 0 < V₂ p (fun k ↦ ρ k t x))) ∧
    (∀ i, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
      deriv (fun u ↦ ρ i u x) t + fderivDivergence (mTilde i t) x - ∑ p, Γ i p * sTilde p t x =
        β * (fderivDivergence (fun y ↦ V₁ i (ρ i t y) • gradient (varE i (ρ i t)) y) x -
          ∑ p, Γ i p * V₂ p (fun k ↦ ρ k t x) * ∑ j, Γ j p * varE j (ρ j t) x)) ∧
    (∀ i, ∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω,
      ⟪mTilde i t x - (β * V₁ i (ρ i t x)) • gradient (varE i (ρ i t)) x,
        D.outwardNormal x⟫_ℝ = 0) ∧
    (∀ i, ∀ x ∈ Ω, ρ i 0 x = ρ₀ i x)

/-- Definitional unfolding of `IsSystemMFCVelocityAdmissible`. -/
theorem isSystemMFCVelocityAdmissible_def :
    IsSystemMFCVelocityAdmissible Ω D Γ V₁ V₂ varE T β ρ₀ ρ mTilde sTilde =
      (0 < T ∧ 0 ≤ β ∧ IsGaussGreenBoundaryDomain Ω D ∧
        (∀ i, ContDiff ℝ 2 (Function.uncurry (ρ i))) ∧
        (∀ i, ContDiff ℝ 1 (Function.uncurry (mTilde i))) ∧
        (∀ p, ContDiff ℝ 1 (Function.uncurry (sTilde p))) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
          (∀ i, 0 ≤ ρ i t x ∧ 0 < V₁ i (ρ i t x)) ∧ (∀ p, 0 < V₂ p (fun k ↦ ρ k t x))) ∧
        (∀ i, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
          deriv (fun u ↦ ρ i u x) t + fderivDivergence (mTilde i t) x - ∑ p, Γ i p * sTilde p t x =
            β * (fderivDivergence (fun y ↦ V₁ i (ρ i t y) • gradient (varE i (ρ i t)) y) x -
              ∑ p, Γ i p * V₂ p (fun k ↦ ρ k t x) * ∑ j, Γ j p * varE j (ρ j t) x)) ∧
        (∀ i, ∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω,
          ⟪mTilde i t x - (β * V₁ i (ρ i t x)) • gradient (varE i (ρ i t)) x,
            D.outwardNormal x⟫_ℝ = 0) ∧ (∀ i, ∀ x ∈ Ω, ρ i 0 x = ρ₀ i x)) := by rfl

/-- Characterization of `IsSystemMFCVelocityAdmissible`. -/
@[simp, grind =] theorem isSystemMFCVelocityAdmissible_iff :
    IsSystemMFCVelocityAdmissible Ω D Γ V₁ V₂ varE T β ρ₀ ρ mTilde sTilde ↔
      0 < T ∧ 0 ≤ β ∧ IsGaussGreenBoundaryDomain Ω D ∧
        (∀ i, ContDiff ℝ 2 (Function.uncurry (ρ i))) ∧
        (∀ i, ContDiff ℝ 1 (Function.uncurry (mTilde i))) ∧
        (∀ p, ContDiff ℝ 1 (Function.uncurry (sTilde p))) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
          (∀ i, 0 ≤ ρ i t x ∧ 0 < V₁ i (ρ i t x)) ∧ (∀ p, 0 < V₂ p (fun k ↦ ρ k t x))) ∧
        (∀ i, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
          deriv (fun u ↦ ρ i u x) t + fderivDivergence (mTilde i t) x - ∑ p, Γ i p * sTilde p t x =
            β * (fderivDivergence (fun y ↦ V₁ i (ρ i t y) • gradient (varE i (ρ i t)) y) x -
              ∑ p, Γ i p * V₂ p (fun k ↦ ρ k t x) * ∑ j, Γ j p * varE j (ρ j t) x)) ∧
        (∀ i, ∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω,
          ⟪mTilde i t x - (β * V₁ i (ρ i t x)) • gradient (varE i (ρ i t)) x,
            D.outwardNormal x⟫_ℝ = 0) ∧ (∀ i, ∀ x ∈ Ω, ρ i 0 x = ρ₀ i x) := by rfl

/-- Objective functional of the unshifted multi-species reaction-diffusion MFC problem. -/
def systemMFCVelocityObj : ℝ :=
  (∫ t in (0 : ℝ)..T, ∫ x in Ω,
    systemMFCRunCost V₁ V₂ (fun i ↦ ρ i t x) (fun i ↦ mTilde i t x) (fun p ↦ sTilde p t x)) -
    (∫ t in (0 : ℝ)..T, F_pot (fun i ↦ ρ i t)) + G_term (fun i ↦ ρ i T)

/-- Definitional unfolding of `systemMFCVelocityObj`. -/
theorem systemMFCVelocityObj_def :
    systemMFCVelocityObj Ω V₁ V₂ F_pot G_term T ρ mTilde sTilde =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        systemMFCRunCost V₁ V₂ (fun i ↦ ρ i t x) (fun i ↦ mTilde i t x) (fun p ↦ sTilde p t x)) -
        (∫ t in (0 : ℝ)..T, F_pot (fun i ↦ ρ i t)) + G_term (fun i ↦ ρ i T) := by rfl

/-- Evaluation formula for `systemMFCVelocityObj`. -/
@[simp, grind =] theorem systemMFCVelocityObj_apply :
    systemMFCVelocityObj Ω V₁ V₂ F_pot G_term T ρ mTilde sTilde =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        systemMFCRunCost V₁ V₂ (fun i ↦ ρ i t x) (fun i ↦ mTilde i t x) (fun p ↦ sTilde p t x)) -
        (∫ t in (0 : ℝ)..T, F_pot (fun i ↦ ρ i t)) + G_term (fun i ↦ ρ i T) := by rfl

/-- Infimum value of the unshifted multi-species reaction-diffusion MFC problem. -/
def systemMFCVelocityInf : EReal := by
  classical exact ⨅ ρ', ⨅ m', ⨅ s',
    if IsSystemMFCVelocityAdmissible Ω D Γ V₁ V₂ varE T β ρ₀ ρ' m' s' then
      ((systemMFCVelocityObj Ω V₁ V₂ F_pot G_term T ρ' m' s' : ℝ) : EReal) else ⊤

/-- Definitional unfolding of `systemMFCVelocityInf`. -/
theorem systemMFCVelocityInf_def :
    systemMFCVelocityInf Ω D Γ V₁ V₂ F_pot G_term varE T β ρ₀ = by
      classical exact ⨅ ρ', ⨅ m', ⨅ s',
        if IsSystemMFCVelocityAdmissible Ω D Γ V₁ V₂ varE T β ρ₀ ρ' m' s' then
          ((systemMFCVelocityObj Ω V₁ V₂ F_pot G_term T ρ' m' s' : ℝ) : EReal) else ⊤ := by rfl

/-- Evaluation formula for `systemMFCVelocityInf`. -/
@[simp, grind =] theorem systemMFCVelocityInf_apply :
    systemMFCVelocityInf Ω D Γ V₁ V₂ F_pot G_term varE T β ρ₀ = by
      classical exact ⨅ ρ', ⨅ m', ⨅ s',
        if IsSystemMFCVelocityAdmissible Ω D Γ V₁ V₂ varE T β ρ₀ ρ' m' s' then
          ((systemMFCVelocityObj Ω V₁ V₂ F_pot G_term T ρ' m' s' : ℝ) : EReal) else ⊤ := by rfl
end

end VelocityFormulation

/-! ### 2. Momentum-Source Change of Variables and Convex System MFC Reformulation -/

section MomentumReformulation

section
variable {d M R : ℕ} (β : ℝ) (Γ : Matrix (Fin M) (Fin R) ℝ)
  (V₁ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
  (varE : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
  (ρ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (mTilde : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (sTilde : Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)

/-- Shifted species momentum flux $m_i = \tilde m_i - \beta V_{1,i}(\rho_i)\nabla\delta E_i$. -/
def vmfcMomentumFlux (i : Fin M) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  mTilde i t x - (β * V₁ i (ρ i t x)) • gradient (varE i (ρ i t)) x

/-- Definitional unfolding of `vmfcMomentumFlux`. -/
theorem vmfcMomentumFlux_def (i : Fin M) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    vmfcMomentumFlux β V₁ varE ρ mTilde i t x =
      mTilde i t x - (β * V₁ i (ρ i t x)) • gradient (varE i (ρ i t)) x := by rfl

/-- Pointwise evaluation of `vmfcMomentumFlux`. -/
@[simp, grind =] theorem vmfcMomentumFlux_apply (i : Fin M) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : vmfcMomentumFlux β V₁ varE ρ mTilde i t x =
      mTilde i t x - (β * V₁ i (ρ i t x)) • gradient (varE i (ρ i t)) x := by rfl

/-- Shifted reaction source
$s_p = \tilde s_p - \beta V_{2,p}(\bm\rho)\sum_j \gamma_{j,p}\delta E_j$. -/
def vmfcMomentumSource (p : Fin R) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sTilde p t x - β * V₂ p (fun k ↦ ρ k t x) * ∑ j : Fin M, Γ j p * varE j (ρ j t) x

/-- Definitional unfolding of `vmfcMomentumSource`. -/
theorem vmfcMomentumSource_def (p : Fin R) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    vmfcMomentumSource β Γ V₂ varE ρ sTilde p t x =
      sTilde p t x - β * V₂ p (fun k ↦ ρ k t x) * ∑ j, Γ j p * varE j (ρ j t) x := by rfl

/-- Pointwise evaluation of `vmfcMomentumSource`. -/
@[simp, grind =] theorem vmfcMomentumSource_apply (p : Fin R) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : vmfcMomentumSource β Γ V₂ varE ρ sTilde p t x =
      sTilde p t x - β * V₂ p (fun k ↦ ρ k t x) * ∑ j, Γ j p * varE j (ρ j t) x := by rfl
end

/-- Effective Fisher-regularization mobility $V_{3,i}(r) = 1 / (V_{1,i}(r) |e_i''(r)|^2)$. -/
def systemV3OfHessian {M : ℕ} (V₁ d2e : Fin M → ℝ → ℝ) (i : Fin M) (r : ℝ) : ℝ :=
  1 / (V₁ i r * (d2e i r) ^ 2)

/-- Definitional unfolding of `systemV3OfHessian`. -/
theorem systemV3OfHessian_def {M : ℕ} (V₁ d2e : Fin M → ℝ → ℝ) (i : Fin M) (r : ℝ) :
    systemV3OfHessian V₁ d2e i r = 1 / (V₁ i r * (d2e i r) ^ 2) := by rfl

/-- Pointwise evaluation of `systemV3OfHessian`. -/
@[simp, grind =] theorem systemV3OfHessian_apply {M : ℕ} (V₁ d2e : Fin M → ℝ → ℝ) (i : Fin M)
    (r : ℝ) : systemV3OfHessian V₁ d2e i r = 1 / (V₁ i r * (d2e i r) ^ 2) := by rfl

/-- Strict positivity of `systemV3OfHessian V₁ d2e i r` when `0 < V₁ i r` and `d2e i r ≠ 0`. -/
theorem systemV3OfHessian_pos {M : ℕ} {V₁ d2e : Fin M → ℝ → ℝ} {i : Fin M} {r : ℝ}
    (hV₁ : 0 < V₁ i r) (hd2 : d2e i r ≠ 0) : 0 < systemV3OfHessian V₁ d2e i r :=
  one_div_pos.mpr (mul_pos hV₁ (sq_pos_of_ne_zero hd2))

section
variable {d M R : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (D : GaussGreenBundle d)
  (Γ : Matrix (Fin M) (Fin R) ℝ) (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
  (E_ener : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
  (F_pot G_term : (Fin M → EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
  (varE : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
  (T β : ℝ) (ρ₀ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
  (ρ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (m : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (s : Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)

/-- Admissibility predicate for the drift-free momentum-form multi-species MFC problem. -/
def IsSystemMFCMomentumAdmissible : Prop :=
  0 < T ∧ 0 ≤ β ∧ IsGaussGreenBoundaryDomain Ω D ∧
    (∀ i : Fin M, ContDiff ℝ 2 (Function.uncurry (ρ i))) ∧
    (∀ i : Fin M, ContDiff ℝ 1 (Function.uncurry (m i))) ∧
    (∀ p : Fin R, ContDiff ℝ 1 (Function.uncurry (s p))) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
      (∀ i : Fin M, 0 ≤ ρ i t x ∧ 0 < V₁ i (ρ i t x) ∧ (β = 0 ∨ 0 < V₃ i (ρ i t x))) ∧
        (∀ p : Fin R, 0 < V₂ p (fun k ↦ ρ k t x))) ∧
    (∀ i : Fin M, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
      deriv (fun u ↦ ρ i u x) t + fderivDivergence (m i t) x - ∑ p : Fin R, Γ i p * s p t x = 0) ∧
    (∀ i : Fin M, ∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪m i t x, D.outwardNormal x⟫_ℝ = 0) ∧
    (∀ i : Fin M, ∀ x ∈ Ω, ρ i 0 x = ρ₀ i x)

/-- Definitional unfolding of `IsSystemMFCMomentumAdmissible`. -/
theorem isSystemMFCMomentumAdmissible_def :
    IsSystemMFCMomentumAdmissible Ω D Γ V₁ V₃ V₂ T β ρ₀ ρ m s =
      (0 < T ∧ 0 ≤ β ∧ IsGaussGreenBoundaryDomain Ω D ∧
        (∀ i : Fin M, ContDiff ℝ 2 (Function.uncurry (ρ i))) ∧
        (∀ i : Fin M, ContDiff ℝ 1 (Function.uncurry (m i))) ∧
        (∀ p : Fin R, ContDiff ℝ 1 (Function.uncurry (s p))) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
          (∀ i : Fin M, 0 ≤ ρ i t x ∧ 0 < V₁ i (ρ i t x) ∧ (β = 0 ∨ 0 < V₃ i (ρ i t x))) ∧
            (∀ p : Fin R, 0 < V₂ p (fun k ↦ ρ k t x))) ∧
        (∀ i : Fin M, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
          deriv (fun u ↦ ρ i u x) t + fderivDivergence (m i t) x -
            ∑ p : Fin R, Γ i p * s p t x = 0) ∧
        (∀ i : Fin M, ∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪m i t x, D.outwardNormal x⟫_ℝ = 0) ∧
        (∀ i : Fin M, ∀ x ∈ Ω, ρ i 0 x = ρ₀ i x)) := by rfl

/-- Characterization of `IsSystemMFCMomentumAdmissible`. -/
@[simp, grind =] theorem isSystemMFCMomentumAdmissible_iff :
    IsSystemMFCMomentumAdmissible Ω D Γ V₁ V₃ V₂ T β ρ₀ ρ m s ↔
      0 < T ∧ 0 ≤ β ∧ IsGaussGreenBoundaryDomain Ω D ∧
        (∀ i : Fin M, ContDiff ℝ 2 (Function.uncurry (ρ i))) ∧
        (∀ i : Fin M, ContDiff ℝ 1 (Function.uncurry (m i))) ∧
        (∀ p : Fin R, ContDiff ℝ 1 (Function.uncurry (s p))) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
          (∀ i : Fin M, 0 ≤ ρ i t x ∧ 0 < V₁ i (ρ i t x) ∧ (β = 0 ∨ 0 < V₃ i (ρ i t x))) ∧
            (∀ p : Fin R, 0 < V₂ p (fun k ↦ ρ k t x))) ∧
        (∀ i : Fin M, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
          deriv (fun u ↦ ρ i u x) t + fderivDivergence (m i t) x -
            ∑ p : Fin R, Γ i p * s p t x = 0) ∧
        (∀ i : Fin M, ∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪m i t x, D.outwardNormal x⟫_ℝ = 0) ∧
        (∀ i : Fin M, ∀ x ∈ Ω, ρ i 0 x = ρ₀ i x) := by rfl

/-- Objective functional of the convex momentum-form multi-species reaction-diffusion MFC. -/
def systemMFCMomentumObj : ℝ :=
  (∫ t in (0 : ℝ)..T, ∫ x in Ω,
    ((∑ i : Fin M, (‖m i t x‖ ^ 2 / (2 * V₁ i (ρ i t x)) +
        β ^ 2 * ‖gradient (ρ i t) x‖ ^ 2 / (2 * V₃ i (ρ i t x)))) +
      ∑ p : Fin R, (|s p t x| ^ 2 / (2 * V₂ p (fun k ↦ ρ k t x)) +
        (β ^ 2 / 2) * (∑ j : Fin M, Γ j p * varE j (ρ j t) x) ^ 2 *
          V₂ p (fun k ↦ ρ k t x)))) -
    (∫ t in (0 : ℝ)..T, F_pot (fun i ↦ ρ i t)) + G_term (fun i ↦ ρ i T) +
    β * ∑ i : Fin M, (E_ener i (ρ i T) - E_ener i (ρ₀ i))

/-- Definitional unfolding of `systemMFCMomentumObj`. -/
theorem systemMFCMomentumObj_def :
    systemMFCMomentumObj Ω Γ V₁ V₃ V₂ E_ener F_pot G_term varE T β ρ₀ ρ m s =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        ((∑ i : Fin M, (‖m i t x‖ ^ 2 / (2 * V₁ i (ρ i t x)) +
            β ^ 2 * ‖gradient (ρ i t) x‖ ^ 2 / (2 * V₃ i (ρ i t x)))) +
          ∑ p : Fin R, (|s p t x| ^ 2 / (2 * V₂ p (fun k ↦ ρ k t x)) +
            (β ^ 2 / 2) * (∑ j : Fin M, Γ j p * varE j (ρ j t) x) ^ 2 *
              V₂ p (fun k ↦ ρ k t x)))) -
        (∫ t in (0 : ℝ)..T, F_pot (fun i ↦ ρ i t)) + G_term (fun i ↦ ρ i T) +
        β * ∑ i : Fin M, (E_ener i (ρ i T) - E_ener i (ρ₀ i)) := by rfl

/-- Evaluation formula for `systemMFCMomentumObj`. -/
@[simp, grind =] theorem systemMFCMomentumObj_apply :
    systemMFCMomentumObj Ω Γ V₁ V₃ V₂ E_ener F_pot G_term varE T β ρ₀ ρ m s =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        ((∑ i : Fin M, (‖m i t x‖ ^ 2 / (2 * V₁ i (ρ i t x)) +
            β ^ 2 * ‖gradient (ρ i t) x‖ ^ 2 / (2 * V₃ i (ρ i t x)))) +
          ∑ p : Fin R, (|s p t x| ^ 2 / (2 * V₂ p (fun k ↦ ρ k t x)) +
            (β ^ 2 / 2) * (∑ j : Fin M, Γ j p * varE j (ρ j t) x) ^ 2 *
              V₂ p (fun k ↦ ρ k t x)))) -
        (∫ t in (0 : ℝ)..T, F_pot (fun i ↦ ρ i t)) + G_term (fun i ↦ ρ i T) +
        β * ∑ i : Fin M, (E_ener i (ρ i T) - E_ener i (ρ₀ i)) := by rfl

/-- Infimum value of the convex momentum-form multi-species reaction-diffusion MFC problem. -/
def systemMFCMomentumInf : EReal := by
  classical exact ⨅ ρ', ⨅ m', ⨅ s',
    if IsSystemMFCMomentumAdmissible Ω D Γ V₁ V₃ V₂ T β ρ₀ ρ' m' s' then
      ((systemMFCMomentumObj Ω Γ V₁ V₃ V₂ E_ener F_pot G_term varE T β ρ₀ ρ' m' s' : ℝ) : EReal)
    else ⊤

/-- Definitional unfolding of `systemMFCMomentumInf`. -/
theorem systemMFCMomentumInf_def :
    systemMFCMomentumInf Ω D Γ V₁ V₃ V₂ E_ener F_pot G_term varE T β ρ₀ = by
      classical exact ⨅ ρ', ⨅ m', ⨅ s',
        if IsSystemMFCMomentumAdmissible Ω D Γ V₁ V₃ V₂ T β ρ₀ ρ' m' s' then
          ((systemMFCMomentumObj Ω Γ V₁ V₃ V₂ E_ener F_pot G_term varE T β ρ₀ ρ' m' s' : ℝ) :
            EReal) else ⊤ := by rfl

/-- Evaluation formula for `systemMFCMomentumInf`. -/
@[simp, grind =] theorem systemMFCMomentumInf_apply :
    systemMFCMomentumInf Ω D Γ V₁ V₃ V₂ E_ener F_pot G_term varE T β ρ₀ = by
      classical exact ⨅ ρ', ⨅ m', ⨅ s',
        if IsSystemMFCMomentumAdmissible Ω D Γ V₁ V₃ V₂ T β ρ₀ ρ' m' s' then
          ((systemMFCMomentumObj Ω Γ V₁ V₃ V₂ E_ener F_pot G_term varE T β ρ₀ ρ' m' s' : ℝ) :
            EReal) else ⊤ := by rfl
end

/-- Exact admissibility bijection between the multi-species velocity-form MFC problem and its
momentum-source reformulation under `vmfcMomentumFlux` and `vmfcMomentumSource`. -/
theorem isSystemMFCVelocityAdmissible_iff_momentum {d M R : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d} {Γ : Matrix (Fin M) (Fin R) ℝ}
    {V₁ : Fin M → ℝ → ℝ} {V₂ : Fin R → (Fin M → ℝ) → ℝ} {e : Fin M → ℝ → ℝ}
    (hV₁ : ∀ i : Fin M, ContDiff ℝ 1 (V₁ i)) (hV₂ : ∀ p : Fin R, ContDiff ℝ 1 (V₂ p))
    (he : ∀ i : Fin M, ContDiff ℝ 3 (e i))
    {T β : ℝ} (he2 : β = 0 ∨ ∀ i : Fin M, ∀ r ∈ Ici (0 : ℝ), deriv (deriv (e i)) r ≠ 0)
    {ρ₀ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ} {ρ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {mTilde : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {sTilde : Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsSystemMFCVelocityAdmissible Ω D Γ V₁ V₂ (fun i u x ↦ deriv (e i) (u x)) T β ρ₀ ρ
        mTilde sTilde ↔
      IsSystemMFCMomentumAdmissible Ω D Γ V₁
        (systemV3OfHessian V₁ (fun i ↦ deriv (deriv (e i)))) V₂ T β ρ₀ ρ
        (vmfcMomentumFlux β V₁ (fun i u x ↦ deriv (e i) (u x)) ρ mTilde)
        (vmfcMomentumSource β Γ V₂ (fun i u x ↦ deriv (e i) (u x)) ρ sTilde) := by
  let varE : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun i u x ↦ deriv (e i) (u x)
  have hde1 : ∀ i : Fin M, ContDiff ℝ 1 (deriv (e i)) := fun i ↦
    ((he i : ContDiff ℝ ((2 : WithTop ℕ∞) + 1) (e i)).deriv').of_le one_le_two
  have hdr_both : (∀ i : Fin M, ContDiff ℝ 2 (Function.uncurry (ρ i))) →
      (∀ i : Fin M, ContDiff ℝ 1
        (Function.uncurry fun t y ↦ V₁ i (ρ i t y) • gradient (varE i (ρ i t)) y)) ∧
      (∀ p : Fin R, ContDiff ℝ 1 (Function.uncurry fun t y ↦
        β * V₂ p (fun k ↦ ρ k t y) * ∑ j : Fin M, Γ j p * varE j (ρ j t) y)) := fun hρ ↦
    ⟨fun i ↦ contDiff_driftFlux_sys (hV₁ i) (he i) (hρ i), fun p ↦
      (contDiff_const.mul ((hV₂ p).comp (contDiff_pi.mpr fun k ↦ (hρ k).of_le one_le_two))).mul
        (ContDiff.sum fun j _ ↦ contDiff_const.mul ((hde1 j).comp ((hρ j).of_le one_le_two)))⟩
  constructor
  · rintro ⟨hT, hβ, hD, hρ, hmT, hsT, hpos, hpde, hbc, hinit⟩
    obtain ⟨hdrF, hdrS⟩ := hdr_both hρ
    refine ⟨hT, hβ, hD, hρ, fun i ↦ ?_, fun p ↦ (hsT p).sub (hdrS p),
      fun t ht x hx ↦ ⟨fun i ↦ ⟨((hpos t ht x hx).1 i).1, ((hpos t ht x hx).1 i).2,
        he2.imp id fun hne ↦ systemV3OfHessian_pos ((hpos t ht x hx).1 i).2
          (hne i _ ((hpos t ht x hx).1 i).1)⟩, (hpos t ht x hx).2⟩,
      fun i t ht x hx ↦ ?_, hbc, hinit⟩
    · have heq : Function.uncurry (vmfcMomentumFlux β V₁ varE ρ mTilde i) = fun q ↦
          Function.uncurry (mTilde i) q -
            β • (V₁ i (ρ i q.1 q.2) • gradient (varE i (ρ i q.1)) q.2) :=
        funext fun ⟨t, x⟩ ↦ by simp [vmfcMomentumFlux_apply, mul_smul]
      rw [heq]; exact (hmT i).sub ((hdrF i).const_smul β)
    · have hdr_d : DifferentiableAt ℝ (fun y ↦ V₁ i (ρ i t y) • gradient (varE i (ρ i t)) y) x :=
        (contDiff_slice_sys (hdrF i) t).differentiable one_ne_zero x
      have heq : vmfcMomentumFlux β V₁ varE ρ mTilde i t =
          fun y ↦ mTilde i t y + (-β) • (V₁ i (ρ i t y) • gradient (varE i (ρ i t)) y) :=
        funext fun y ↦ by simp [vmfcMomentumFlux_apply, sub_eq_add_neg, mul_smul, neg_smul]
      have hdiv := fderivDiv_add_smul_sys
        ((contDiff_slice_sys (hmT i) t).differentiable one_ne_zero x) hdr_d (-β)
      have hsrc : (∑ p : Fin R, Γ i p * vmfcMomentumSource β Γ V₂ varE ρ sTilde p t x) =
          (∑ p : Fin R, Γ i p * sTilde p t x) - β * ∑ p : Fin R, Γ i p * V₂ p (fun k ↦ ρ k t x) *
            ∑ j : Fin M, Γ j p * varE j (ρ j t) x := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p _ ↦ by simp [vmfcMomentumSource_apply]; ring
      rw [heq, hdiv, hsrc]; linarith [hpde i t ht x hx]
  · rintro ⟨hT, hβ, hD, hρ, hm, hs, hpos, hpde, hbc, hinit⟩
    obtain ⟨hdrF, hdrS⟩ := hdr_both hρ
    refine ⟨hT, hβ, hD, hρ, fun i ↦ ?_, fun p ↦ ?_,
      fun t ht x hx ↦ ⟨fun i ↦ ⟨((hpos t ht x hx).1 i).1, ((hpos t ht x hx).1 i).2.1⟩,
        (hpos t ht x hx).2⟩, fun i t ht x hx ↦ ?_, hbc, hinit⟩
    · have heq : Function.uncurry (mTilde i) = fun q ↦
          Function.uncurry (vmfcMomentumFlux β V₁ varE ρ mTilde i) q +
            β • (V₁ i (ρ i q.1 q.2) • gradient (varE i (ρ i q.1)) q.2) :=
        funext fun ⟨t, x⟩ ↦ by simp [vmfcMomentumFlux_apply, mul_smul]
      rw [heq]; exact (hm i).add ((hdrF i).const_smul β)
    · have heq : Function.uncurry (sTilde p) = fun q ↦
          Function.uncurry (vmfcMomentumSource β Γ V₂ varE ρ sTilde p) q +
            β * V₂ p (fun k ↦ ρ k q.1 q.2) * ∑ j : Fin M, Γ j p * varE j (ρ j q.1) q.2 :=
        funext fun ⟨t, x⟩ ↦ by simp [vmfcMomentumSource_apply]
      rw [heq]; exact (hs p).add (hdrS p)
    · have hdr_d : DifferentiableAt ℝ (fun y ↦ V₁ i (ρ i t y) • gradient (varE i (ρ i t)) y) x :=
        (contDiff_slice_sys (hdrF i) t).differentiable one_ne_zero x
      have heq : mTilde i t = fun y ↦ vmfcMomentumFlux β V₁ varE ρ mTilde i t y +
          β • (V₁ i (ρ i t y) • gradient (varE i (ρ i t)) y) :=
        funext fun y ↦ by simp [vmfcMomentumFlux_apply, mul_smul]
      have hdiv := fderivDiv_add_smul_sys
        ((contDiff_slice_sys (hm i) t).differentiable one_ne_zero x) hdr_d β
      have hsrc : (∑ p : Fin R, Γ i p * sTilde p t x) =
          (∑ p : Fin R, Γ i p * vmfcMomentumSource β Γ V₂ varE ρ sTilde p t x) +
            β * ∑ p : Fin R, Γ i p * V₂ p (fun k ↦ ρ k t x) *
              ∑ j : Fin M, Γ j p * varE j (ρ j t) x := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ ↦ by simp [vmfcMomentumSource_apply]; ring
      rw [heq, hdiv, hsrc]; linarith [hpde i t ht x hx]

/-- Gauss–Green and FTC action identity transforming the kinetic running cost of an admissible
multi-species MFC trajectory under the momentum-source change of variables. -/
theorem vmfc2_action_identity {d M R : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {D : GaussGreenBundle d}
    {Γ : Matrix (Fin M) (Fin R) ℝ} {V₁ : Fin M → ℝ → ℝ} {V₂ : Fin R → (Fin M → ℝ) → ℝ}
    {e : Fin M → ℝ → ℝ} (hV₁ : ∀ i : Fin M, ContDiff ℝ 1 (V₁ i))
    (hV₂ : ∀ p : Fin R, ContDiff ℝ 1 (V₂ p)) (he : ∀ i : Fin M, ContDiff ℝ 3 (e i))
    {T β : ℝ} (he2 : β = 0 ∨ ∀ i : Fin M, ∀ r ∈ Ici (0 : ℝ), deriv (deriv (e i)) r ≠ 0)
    {ρ₀ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ} {ρ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {mTilde : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {sTilde : Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsSystemMFCVelocityAdmissible Ω D Γ V₁ V₂ (fun i u x ↦ deriv (e i) (u x)) T β ρ₀ ρ
      mTilde sTilde) :
    let varE := fun i (u : EuclideanSpace ℝ (Fin d) → ℝ) x ↦ deriv (e i) (u x)
    let m := vmfcMomentumFlux β V₁ varE ρ mTilde
    let s := vmfcMomentumSource β Γ V₂ varE ρ sTilde
    let V₃ := systemV3OfHessian V₁ (fun i ↦ deriv (deriv (e i)))
    (∫ t in (0 : ℝ)..T, ∫ x in Ω,
      systemMFCRunCost V₁ V₂ (fun i ↦ ρ i t x) (fun i ↦ mTilde i t x) (fun p ↦ sTilde p t x)) =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        ((∑ i : Fin M, (‖m i t x‖ ^ 2 / (2 * V₁ i (ρ i t x)) +
            β ^ 2 * ‖gradient (ρ i t) x‖ ^ 2 / (2 * V₃ i (ρ i t x)))) +
          ∑ p : Fin R, (|s p t x| ^ 2 / (2 * V₂ p (fun k ↦ ρ k t x)) +
            (β ^ 2 / 2) * (∑ j : Fin M, Γ j p * varE j (ρ j t) x) ^ 2 *
              V₂ p (fun k ↦ ρ k t x)))) +
        β * ∑ i : Fin M,
          (integralFunctional Ω (e i) (ρ i T) - integralFunctional Ω (e i) (ρ₀ i)) := by
  intro varE m s V₃
  obtain ⟨hT, _, hD, hρ, hm, hs, hpos, hpde, hbc, hinit⟩ :=
    (isSystemMFCVelocityAdmissible_iff_momentum hV₁ hV₂ he he2).mp hadm
  have hde2 : ∀ i, ContDiff ℝ 2 (deriv (e i)) := fun i ↦
    (he i : ContDiff ℝ ((2 : WithTop ℕ∞) + 1) (e i)).deriv'
  have hd2e1 : ∀ i, ContDiff ℝ 1 (deriv (deriv (e i))) := fun i ↦
    (hde2 i : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (deriv (e i))).deriv'
  have hρ1 : ∀ i, ContDiff ℝ 1 (Function.uncurry (ρ i)) := fun i ↦ (hρ i).of_le one_le_two
  have hρ_vec : ContDiff ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ fun k ↦ ρ k q.1 q.2) :=
    contDiff_pi.mpr hρ1
  have hgrad_varE : ∀ i t x, gradient (varE i (ρ i t)) x =
      deriv (deriv (e i)) (ρ i t x) • gradient (ρ i t) x := fun i t x ↦
    (((hde2 i).of_le one_le_two).differentiable one_ne_zero (ρ i t x)).hasDerivAt
      |>.comp_hasGradientAt (((contDiff_slice_sys (hρ i) t).of_le one_le_two).differentiable
        one_ne_zero x).hasGradientAt |>.gradient
  have hgrad_cd : ∀ i, ContDiff ℝ 1
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ gradient (varE i (ρ i q.1)) q.2) := fun i ↦ by
    have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ gradient (varE i (ρ i q.1)) q.2) =
        fun q ↦ deriv (deriv (e i)) (Function.uncurry (ρ i) q) • gradient (ρ i q.1) q.2 :=
      funext fun ⟨t, x⟩ ↦ hgrad_varE i t x
    rw [heq]; exact ((hd2e1 i).comp (hρ1 i)).smul (contDiff_space_grad_sys (hρ i))
  have hv3_eq : ∀ i, ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
      β ^ 2 * ‖gradient (ρ i t) x‖ ^ 2 / (2 * V₃ i (ρ i t x)) =
        (β ^ 2 / 2) * V₁ i (ρ i t x) * ‖gradient (varE i (ρ i t)) x‖ ^ 2 := by
    intro i t ht x hx
    rw [hgrad_varE i t x, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    obtain ⟨_, hV1p, hv3⟩ := (hpos t ht x hx).1 i
    rcases hv3 with rfl | hV3p
    · simp
    · dsimp only [V₃, systemV3OfHessian] at hV3p ⊢
      have hd2ne : deriv (deriv (e i)) (ρ i t x) ^ 2 ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero, div_zero] at hV3p; exact lt_irrefl 0 hV3p
      field_simp [hV1p.ne', hd2ne]
  let Q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    (∑ i : Fin M, (‖m i t x‖ ^ 2 / (2 * V₁ i (ρ i t x)) +
        β ^ 2 * ‖gradient (ρ i t) x‖ ^ 2 / (2 * V₃ i (ρ i t x)))) +
      ∑ p : Fin R, (|s p t x| ^ 2 / (2 * V₂ p (fun k ↦ ρ k t x)) +
        (β ^ 2 / 2) * (∑ j : Fin M, Γ j p * varE j (ρ j t) x) ^ 2 * V₂ p (fun k ↦ ρ k t x))
  let Crs : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    (∑ i : Fin M, ⟪m i t x, gradient (varE i (ρ i t)) x⟫_ℝ) +
      ∑ p : Fin R, s p t x * ∑ j : Fin M, Γ j p * varE j (ρ j t) x
  have hQ_cont : ContinuousOn (Function.uncurry Q) (Icc 0 T ×ˢ closure Ω) := by
    refine (continuousOn_finsetSum Finset.univ fun i _ ↦ ?_).add
      (continuousOn_finsetSum Finset.univ fun p _ ↦ ?_)
    · exact (((hm i).continuous.norm.pow 2).continuousOn.div
        (continuous_const.mul ((hV₁ i).continuous.comp (hρ1 i).continuous)).continuousOn
        fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (mul_pos two_pos ((hpos t ht x hx).1 i).2.1).ne').add
        ((((continuous_const.mul ((hV₁ i).continuous.comp (hρ1 i).continuous)).mul
          ((hgrad_cd i).continuous.norm.pow 2)).continuousOn).congr
          fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ hv3_eq i t ht x hx)
    · exact (((continuous_abs.comp (hs p).continuous).pow 2).continuousOn.div
        (continuous_const.mul ((hV₂ p).continuous.comp hρ_vec.continuous)).continuousOn
        fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (mul_pos two_pos ((hpos t ht x hx).2 p)).ne').add
        ((continuous_const.mul ((continuous_finsetSum Finset.univ fun j _ ↦
          continuous_const.mul (((hde2 j).of_le one_le_two).continuous.comp
            (hρ1 j).continuous)).pow 2)).mul
              ((hV₂ p).continuous.comp hρ_vec.continuous)).continuousOn
  have hCrs_cont : Continuous (Function.uncurry Crs) :=
    (continuous_finsetSum Finset.univ fun i _ ↦ (hm i).continuous.inner (hgrad_cd i).continuous).add
      (continuous_finsetSum Finset.univ fun p _ ↦ (hs p).continuous.mul
        (continuous_finsetSum Finset.univ fun j _ ↦
          continuous_const.mul (((hde2 j).of_le one_le_two).continuous.comp (hρ1 j).continuous)))
  have hpoint : ∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
      systemMFCRunCost V₁ V₂ (fun i ↦ ρ i t x) (fun i ↦ mTilde i t x) (fun p ↦ sTilde p t x) =
        Q t x + β * Crs t x := by
    intro t ht x hx; have hxcl := subset_closure hx
    rw [systemMFCRunCost_apply]; dsimp only [Q, Crs]
    have hm_exp : ∀ i, ‖mTilde i t x‖ ^ 2 / (2 * V₁ i (ρ i t x)) =
        (‖m i t x‖ ^ 2 / (2 * V₁ i (ρ i t x)) +
          β ^ 2 * ‖gradient (ρ i t) x‖ ^ 2 / (2 * V₃ i (ρ i t x))) +
          β * ⟪m i t x, gradient (varE i (ρ i t)) x⟫_ℝ := fun i ↦ by
      have hV1p := ((hpos t ht x hxcl).1 i).2.1
      have hmT : mTilde i t x = m i t x + (β * V₁ i (ρ i t x)) • gradient (varE i (ρ i t)) x := by
        simp [m, vmfcMomentumFlux_apply]
      rw [hmT, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, hv3_eq i t ht x hxcl]; field_simp [hV1p.ne']; ring
    have hs_exp : ∀ p, |sTilde p t x| ^ 2 / (2 * V₂ p (fun k ↦ ρ k t x)) =
        (|s p t x| ^ 2 / (2 * V₂ p (fun k ↦ ρ k t x)) +
          (β ^ 2 / 2) * (∑ j, Γ j p * varE j (ρ j t) x) ^ 2 * V₂ p (fun k ↦ ρ k t x)) +
          β * (s p t x * ∑ j, Γ j p * varE j (ρ j t) x) := fun p ↦ by
      have hV2p := (hpos t ht x hxcl).2 p
      have hsT : sTilde p t x = s p t x +
          β * V₂ p (fun k ↦ ρ k t x) * ∑ j, Γ j p * varE j (ρ j t) x := by
        simp [s, vmfcMomentumSource_apply]
      rw [hsT, sq_abs, sq_abs]; field_simp [hV2p.ne']; ring
    have hsum1 : (∑ i, ‖mTilde i t x‖ ^ 2 / (2 * V₁ i (ρ i t x))) =
        (∑ i, (‖m i t x‖ ^ 2 / (2 * V₁ i (ρ i t x)) +
          β ^ 2 * ‖gradient (ρ i t) x‖ ^ 2 / (2 * V₃ i (ρ i t x)))) +
          β * ∑ i, ⟪m i t x, gradient (varE i (ρ i t)) x⟫_ℝ := by
      rw [Finset.sum_congr rfl fun i _ ↦ hm_exp i, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum2 : (∑ p, |sTilde p t x| ^ 2 / (2 * V₂ p (fun k ↦ ρ k t x))) =
        (∑ p, (|s p t x| ^ 2 / (2 * V₂ p (fun k ↦ ρ k t x)) +
          (β ^ 2 / 2) * (∑ j, Γ j p * varE j (ρ j t) x) ^ 2 * V₂ p (fun k ↦ ρ k t x))) +
          β * ∑ p, s p t x * ∑ j, Γ j p * varE j (ρ j t) x := by
      rw [Finset.sum_congr rfl fun p _ ↦ hs_exp p, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum1, hsum2]; ring
  have hCrs_eq_dt : ∀ t ∈ Icc 0 T, (∫ x in Ω, Crs t x) =
      ∑ i, ∫ x in Ω, varE i (ρ i t) x * deriv (fun u ↦ ρ i u x) t := by
    intro t ht
    let slice_t : EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d) := fun x ↦ (t, x)
    have hslice : Continuous slice_t := continuous_const.prodMk continuous_id
    have hint_m : ∀ i ∈ (Finset.univ : Finset (Fin M)),
        IntegrableOn (fun x ↦ ⟪m i t x, gradient (varE i (ρ i t)) x⟫_ℝ) Ω volume := fun i _ ↦
      integrableOn_contOn_sys hΩm hΩb
        (((hm i).continuous.inner (hgrad_cd i).continuous).comp hslice).continuousOn
    have hint_s : ∀ p ∈ (Finset.univ : Finset (Fin R)),
        IntegrableOn (fun x ↦ s p t x * ∑ j, Γ j p * varE j (ρ j t) x) Ω volume := fun p _ ↦
      integrableOn_contOn_sys hΩm hΩb (((hs p).continuous.mul (continuous_finsetSum Finset.univ
        fun j _ ↦ continuous_const.mul (((hde2 j).of_le one_le_two).continuous.comp
          (hρ1 j).continuous))).comp hslice).continuousOn
    have hint_r : ∀ i ∈ (Finset.univ : Finset (Fin M)),
        IntegrableOn (fun x ↦ varE i (ρ i t) x * ∑ p, Γ i p * s p t x) Ω volume := fun i _ ↦
      integrableOn_contOn_sys hΩm hΩb (((((hde2 i).of_le one_le_two).continuous.comp
        (hρ1 i).continuous).mul (continuous_finsetSum Finset.univ fun p _ ↦
          continuous_const.mul (hs p).continuous)).comp hslice).continuousOn
    dsimp only [Crs]
    rw [integral_add (integrable_sum_sys Finset.univ hint_m).1
      (integrable_sum_sys Finset.univ hint_s).1, (integrable_sum_sys Finset.univ hint_m).2]
    have hibp : ∀ i, (∫ x in Ω, ⟪m i t x, gradient (varE i (ρ i t)) x⟫_ℝ) =
        - ∫ x in Ω, varE i (ρ i t) x * fderivDivergence (m i t) x := fun i ↦ by
      have hvar_cd : ContDiff ℝ 1 (varE i (ρ i t)) :=
        ((hde2 i).of_le one_le_two).comp ((contDiff_slice_sys (hρ i) t).of_le one_le_two)
      have hsym : (∫ x in Ω, ⟪m i t x, gradient (varE i (ρ i t)) x⟫_ℝ) =
          ∫ x in Ω, ⟪gradient (varE i (ρ i t)) x, m i t x⟫_ℝ :=
        integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm _ _)
      rw [hsym, integral_mul_fderivDivergence_eq_neg_integral_inner_gradient hD hvar_cd
        (contDiff_slice_sys (hm i) t) (hbc i t ht), neg_neg]
    have hreac_swap : (∫ x in Ω, ∑ p, s p t x * ∑ j, Γ j p * varE j (ρ j t) x) =
        ∑ i, ∫ x in Ω, varE i (ρ i t) x * ∑ p, Γ i p * s p t x := by
      have hpt : (fun x ↦ ∑ p, s p t x * ∑ j, Γ j p * varE j (ρ j t) x) =
          fun x ↦ ∑ i, varE i (ρ i t) x * ∑ p, Γ i p * s p t x := funext fun x ↦ by
        rw [Finset.sum_congr rfl fun p _ ↦ Finset.mul_sum _ _ _, Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
      rw [hpt, (integrable_sum_sys Finset.univ hint_r).2]
    rw [Finset.sum_congr rfl fun i _ ↦ hibp i, hreac_swap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hint_div : IntegrableOn (fun x ↦ varE i (ρ i t) x * fderivDivergence (m i t) x) Ω volume :=
      integrableOn_contOn_sys hΩm hΩb ((((hde2 i).of_le one_le_two).continuous.comp
        (contDiff_slice_sys (hρ i) t).continuous).mul
          (continuous_fderivDiv_sys (contDiff_slice_sys (hm i) t))).continuousOn
    rw [neg_add_eq_sub, ← integral_sub (hint_r i (Finset.mem_univ i)) hint_div]
    exact setIntegral_congr_fun hΩm fun x hx ↦ by
      change varE i (ρ i t) x * (∑ p, Γ i p * s p t x) -
        varE i (ρ i t) x * fderivDivergence (m i t) x = _
      have hp := hpde i t ht x hx
      rw [show varE i (ρ i t) x * (∑ p, Γ i p * s p t x) -
          varE i (ρ i t) x * fderivDivergence (m i t) x =
          varE i (ρ i t) x * (-fderivDivergence (m i t) x + ∑ p, Γ i p * s p t x) by ring,
        show -fderivDivergence (m i t) x + ∑ p, Γ i p * s p t x = deriv (fun u ↦ ρ i u x) t by
          linarith]
  have hftc : (∫ t in (0 : ℝ)..T, ∫ x in Ω, Crs t x) =
      ∑ i, (integralFunctional Ω (e i) (ρ i T) - integralFunctional Ω (e i) (ρ₀ i)) := by
    have hint_each : ∀ i ∈ (Finset.univ : Finset (Fin M)),
        IntervalIntegrable (fun t ↦ ∫ x in Ω, varE i (ρ i t) x * deriv (fun u ↦ ρ i u x) t)
          volume 0 T := fun i _ ↦ intervalIntegrable_setIntegral_sys hΩm hΩb hT.le
        ((((hde2 i).of_le one_le_two).continuous.comp (hρ1 i).continuous).mul
          (continuous_deriv_time_sys (hρ1 i))).continuousOn
    rw [intervalIntegral.integral_congr fun t ht ↦ hCrs_eq_dt t (Set.uIcc_of_le hT.le ▸ ht),
      intervalIntegral_sum_sys Finset.univ hint_each]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasL2Variation_iff _ _ _ _ _ |>.mp
      (integralFunctional_hasL2Variation hΩm hΩb ((he i).of_le (by norm_num)) (hρ1 i) t))
      (hint_each i (Finset.mem_univ i))]
    exact congrArg _ (setIntegral_congr_fun hΩm fun x hx ↦ by rw [hinit i x hx])
  have hsplit : ∀ t ∈ Icc 0 T,
      (∫ x in Ω, systemMFCRunCost V₁ V₂ (fun i ↦ ρ i t x) (fun i ↦ mTilde i t x)
        (fun p ↦ sTilde p t x)) = (∫ x in Ω, Q t x) + β * (∫ x in Ω, Crs t x) := fun t ht ↦ by
    have hQi : IntegrableOn (Q t) Ω volume :=
      integrableOn_contOn_sys hΩm hΩb (continuousOn_slice_sys hQ_cont ht)
    have hCi : IntegrableOn (Crs t) Ω volume :=
      integrableOn_contOn_sys hΩm hΩb (continuousOn_slice_sys hCrs_cont.continuousOn ht)
    rw [setIntegral_congr_fun hΩm (hpoint t ht), integral_add hQi (hCi.const_mul β),
      integral_const_mul]
  rw [intervalIntegral.integral_congr fun t ht ↦ hsplit t (Set.uIcc_of_le hT.le ▸ ht),
    intervalIntegral.integral_add (intervalIntegrable_setIntegral_sys hΩm hΩb hT.le hQ_cont)
      ((intervalIntegrable_setIntegral_sys hΩm hΩb hT.le hCrs_cont.continuousOn).const_mul β),
    intervalIntegral.integral_const_mul, hftc]

/-- Equivalence of optimal values between the multi-species velocity-form MFC problem and its
momentum-source convex reformulation. -/
theorem vmfc2_equiv {d M R : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {D : GaussGreenBundle d}
    {Γ : Matrix (Fin M) (Fin R) ℝ} {V₁ : Fin M → ℝ → ℝ} {V₂ : Fin R → (Fin M → ℝ) → ℝ}
    {e : Fin M → ℝ → ℝ} (hV₁ : ∀ i, ContDiff ℝ 1 (V₁ i)) (hV₂ : ∀ p, ContDiff ℝ 1 (V₂ p))
    (he : ∀ i, ContDiff ℝ 3 (e i))
    {T β : ℝ} (he2 : β = 0 ∨ ∀ i, ∀ r ∈ Ici (0 : ℝ), deriv (deriv (e i)) r ≠ 0)
    (F_pot G_term : (Fin M → EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (ρ₀ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ) :
    systemMFCVelocityInf Ω D Γ V₁ V₂ F_pot G_term (fun i u x ↦ deriv (e i) (u x)) T β ρ₀ =
      systemMFCMomentumInf Ω D Γ V₁ (systemV3OfHessian V₁ (fun i ↦ deriv (deriv (e i)))) V₂
        (fun i ↦ integralFunctional Ω (e i)) F_pot G_term
        (fun i u x ↦ deriv (e i) (u x)) T β ρ₀ := by
  classical
  let varE : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun i u x ↦ deriv (e i) (u x)
  let V₃ := systemV3OfHessian V₁ (fun i ↦ deriv (deriv (e i)))
  let E_ener : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ := fun i ↦ integralFunctional Ω (e i)
  refine le_antisymm ?_ ?_
  · rw [systemMFCMomentumInf_apply]
    refine le_iInf fun ρ ↦ le_iInf fun m ↦ le_iInf fun s ↦ ?_
    by_cases hadm : IsSystemMFCMomentumAdmissible Ω D Γ V₁ V₃ V₂ T β ρ₀ ρ m s
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hadm)]
      let mTilde : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
        fun i t x ↦ m i t x + (β * V₁ i (ρ i t x)) • gradient (varE i (ρ i t)) x
      let sTilde : Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
        fun p t x ↦ s p t x + β * V₂ p (fun k ↦ ρ k t x) * ∑ j, Γ j p * varE j (ρ j t) x
      have hm_inv : vmfcMomentumFlux β V₁ varE ρ mTilde = m :=
        funext fun i ↦ funext fun t ↦ funext fun x ↦ by simp [vmfcMomentumFlux_apply, mTilde]
      have hs_inv : vmfcMomentumSource β Γ V₂ varE ρ sTilde = s :=
        funext fun p ↦ funext fun t ↦ funext fun x ↦ by simp [vmfcMomentumSource_apply, sTilde]
      have hvadm : IsSystemMFCVelocityAdmissible Ω D Γ V₁ V₂ varE T β ρ₀ ρ mTilde sTilde := by
        refine (isSystemMFCVelocityAdmissible_iff_momentum hV₁ hV₂ he he2).mpr ?_
        rwa [hm_inv, hs_inv]
      have hact := vmfc2_action_identity hΩm hΩb hV₁ hV₂ he he2 hvadm
      dsimp only at hact; rw [hm_inv, hs_inv] at hact; rw [systemMFCVelocityInf_apply]
      refine le_trans (iInf_le_of_le ρ (iInf_le_of_le mTilde (iInf_le _ sTilde))) ?_
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hvadm), systemMFCVelocityObj_apply,
        systemMFCMomentumObj_apply, hact, EReal.coe_le_coe_iff]; linarith
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hadm h)]; exact le_top
  · rw [systemMFCVelocityInf_apply]
    refine le_iInf fun ρ ↦ le_iInf fun mTilde ↦ le_iInf fun sTilde ↦ ?_
    by_cases hadm : IsSystemMFCVelocityAdmissible Ω D Γ V₁ V₂ varE T β ρ₀ ρ mTilde sTilde
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hadm)]
      have hmadm := (isSystemMFCVelocityAdmissible_iff_momentum hV₁ hV₂ he he2).mp hadm
      have hact := vmfc2_action_identity hΩm hΩb hV₁ hV₂ he he2 hadm
      dsimp only at hact; rw [systemMFCMomentumInf_apply]
      refine le_trans (iInf_le_of_le ρ (iInf_le_of_le (vmfcMomentumFlux β V₁ varE ρ mTilde)
        (iInf_le _ (vmfcMomentumSource β Γ V₂ varE ρ sTilde)))) ?_
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hmadm), systemMFCVelocityObj_apply,
        systemMFCMomentumObj_apply, hact, EReal.coe_le_coe_iff]; linarith
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hadm h)]; exact le_top

/-- Single-species single-reaction ($M = 1$, $R = 1$, $\Gamma = (1)$) reduction of
`systemMFCMomentumObj` to the scalar momentum-form MFC objective. -/
theorem systemMFCMomentumObj_fin_one {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (V₁ V₂ V₃ : ℝ → ℝ) (E_ener F_pot G_term : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (varE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) (T β : ℝ)
    (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    systemMFCMomentumObj Ω (Matrix.of ![![(1 : ℝ)]] : Matrix (Fin 1) (Fin 1) ℝ)
        (fun _ ↦ V₁) (fun _ ↦ V₃) (fun _ r ↦ V₂ (r 0))
        (fun _ ↦ E_ener) (fun u ↦ F_pot (u 0)) (fun u ↦ G_term (u 0))
        (fun _ ↦ varE) T β (fun _ ↦ ρ₀) (fun _ ↦ ρ) (fun _ ↦ m) (fun _ ↦ s) =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (‖m t x‖ ^ 2 / (2 * V₁ (ρ t x)) + β ^ 2 * ‖gradient (ρ t) x‖ ^ 2 / (2 * V₃ (ρ t x)) +
          (|s t x| ^ 2 / (2 * V₂ (ρ t x)) + (β ^ 2 / 2) * (varE (ρ t) x) ^ 2 * V₂ (ρ t x)))) -
        (∫ t in (0 : ℝ)..T, F_pot (ρ t)) + G_term (ρ T) + β * (E_ener (ρ T) - E_ener ρ₀) := by
  simp [systemMFCMomentumObj_apply, add_assoc]

/-- Single-species single-reaction ($M = 1$, $R = 1$, $\Gamma = (1)$) characterization of
`IsSystemMFCMomentumAdmissible`. -/
theorem isSystemMFCMomentumAdmissible_fin_one_iff {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d} {V₁ V₂ V₃ : ℝ → ℝ}
    {T β : ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsSystemMFCMomentumAdmissible Ω D (Matrix.of ![![(1 : ℝ)]] : Matrix (Fin 1) (Fin 1) ℝ)
        (fun _ ↦ V₁) (fun _ ↦ V₃) (fun _ r ↦ V₂ (r 0)) T β
        (fun _ ↦ ρ₀) (fun _ ↦ ρ) (fun _ ↦ m) (fun _ ↦ s) ↔
      0 < T ∧ 0 ≤ β ∧ IsGaussGreenBoundaryDomain Ω D ∧
        ContDiff ℝ 2 (Function.uncurry ρ) ∧ ContDiff ℝ 1 (Function.uncurry m) ∧
        ContDiff ℝ 1 (Function.uncurry s) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
          0 ≤ ρ t x ∧ 0 < V₁ (ρ t x) ∧ 0 < V₂ (ρ t x) ∧ (β = 0 ∨ 0 < V₃ (ρ t x))) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, deriv (fun u ↦ ρ u x) t + fderivDivergence (m t) x - s t x = 0) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪m t x, D.outwardNormal x⟫_ℝ = 0) ∧
        (∀ x ∈ Ω, ρ 0 x = ρ₀ x) := by
  rw [isSystemMFCMomentumAdmissible_iff]
  simp only [Fin.forall_fin_one, Fintype.sum_unique, Fin.default_eq_zero, Matrix.of_apply,
    Matrix.cons_val_zero, one_mul]
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ <;>
    refine ⟨h1, h2, h3, h4, h5, h6, fun t ht x hx ↦ ?_, h8, h9, h10⟩
  · obtain ⟨⟨ha, hb, hc⟩, hd⟩ := h7 t ht x hx; exact ⟨ha, hb, hd, hc⟩
  · obtain ⟨ha, hb, hd, hc⟩ := h7 t ht x hx; exact ⟨⟨ha, hb, hc⟩, hd⟩

end MomentumReformulation

/-! ### 3. Potential and Terminal Absorption and Source Discrepancy Counterexample -/

section PotentialAbsorption

section
variable {d M R : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
  (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
  (F_dens : ℝ → EuclideanSpace ℝ (Fin d) → (Fin M → ℝ) → ℝ)
  (G_dens : EuclideanSpace ℝ (Fin d) → (Fin M → ℝ) → ℝ) (T β : ℝ)
  (ρ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (m : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (s : Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)

/-- Simplified multi-species momentum MFC functional after potential and terminal absorption. -/
def systemMFCSimplifiedObj : ℝ :=
  (∫ t in (0 : ℝ)..T, ∫ x in Ω,
    ((∑ i : Fin M, (‖m i t x‖ ^ 2 / (2 * V₁ i (ρ i t x)) +
        β ^ 2 * ‖gradient (ρ i t) x‖ ^ 2 / (2 * V₃ i (ρ i t x)))) +
      (∑ p : Fin R, |s p t x| ^ 2 / (2 * V₂ p (fun k ↦ ρ k t x))) -
      F_dens t x (fun k ↦ ρ k t x))) + (∫ x in Ω, G_dens x (fun k ↦ ρ k T x))

/-- Definitional unfolding of `systemMFCSimplifiedObj`. -/
theorem systemMFCSimplifiedObj_def :
    systemMFCSimplifiedObj Ω V₁ V₃ V₂ F_dens G_dens T β ρ m s =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        ((∑ i : Fin M, (‖m i t x‖ ^ 2 / (2 * V₁ i (ρ i t x)) +
            β ^ 2 * ‖gradient (ρ i t) x‖ ^ 2 / (2 * V₃ i (ρ i t x)))) +
          (∑ p : Fin R, |s p t x| ^ 2 / (2 * V₂ p (fun k ↦ ρ k t x))) -
          F_dens t x (fun k ↦ ρ k t x))) + (∫ x in Ω, G_dens x (fun k ↦ ρ k T x)) := by rfl

/-- Evaluation formula for `systemMFCSimplifiedObj`. -/
@[simp, grind =] theorem systemMFCSimplifiedObj_apply :
    systemMFCSimplifiedObj Ω V₁ V₃ V₂ F_dens G_dens T β ρ m s =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        ((∑ i : Fin M, (‖m i t x‖ ^ 2 / (2 * V₁ i (ρ i t x)) +
            β ^ 2 * ‖gradient (ρ i t) x‖ ^ 2 / (2 * V₃ i (ρ i t x)))) +
          (∑ p : Fin R, |s p t x| ^ 2 / (2 * V₂ p (fun k ↦ ρ k t x))) -
          F_dens t x (fun k ↦ ρ k t x))) + (∫ x in Ω, G_dens x (fun k ↦ ρ k T x)) := by rfl
end

/-- Repaired potential and terminal absorption identity with reaction stoichiometry `Γ j p`. -/
theorem vmfc2_FG_shift {d M R : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {D : GaussGreenBundle d}
    {Γ : Matrix (Fin M) (Fin R) ℝ} {V₁ V₃ : Fin M → ℝ → ℝ} {V₂ : Fin R → (Fin M → ℝ) → ℝ}
    {T β : ℝ} (hV₁ : ∀ i : Fin M, ContDiff ℝ 1 (V₁ i)) (hV₂ : ∀ p : Fin R, ContDiff ℝ 1 (V₂ p))
    (hV₃ : ∀ i : Fin M, β = 0 ∨ ContinuousOn (V₃ i) (Ici 0))
    {E_ener : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {F_pot G_term : (Fin M → EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {varE : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {F_dens : ℝ → EuclideanSpace ℝ (Fin d) → (Fin M → ℝ) → ℝ}
    {G_dens : EuclideanSpace ℝ (Fin d) → (Fin M → ℝ) → ℝ}
    {ρ₀ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ} {ρ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsSystemMFCMomentumAdmissible Ω D Γ V₁ V₃ V₂ T β ρ₀ ρ m s)
    (hvarE_cont : ∀ i : Fin M, ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ varE i (ρ i q.1) q.2) (Icc 0 T ×ˢ closure Ω))
    (hF_cont : ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ F_dens q.1 q.2 (fun k ↦ ρ k q.1 q.2))
      (Icc 0 T ×ˢ closure Ω))
    (hF_eq : ∀ t ∈ Icc 0 T, (∫ x in Ω, F_dens t x (fun k ↦ ρ k t x)) =
      F_pot (fun i ↦ ρ i t) - ∫ x in Ω, ∑ p : Fin R,
        (β ^ 2 / 2) * (∑ j : Fin M, Γ j p * varE j (ρ j t) x) ^ 2 * V₂ p (fun k ↦ ρ k t x))
    (hG_eq : (∫ x in Ω, G_dens x (fun k ↦ ρ k T x)) =
      G_term (fun i ↦ ρ i T) + β * ∑ i : Fin M, E_ener i (ρ i T)) :
    systemMFCMomentumObj Ω Γ V₁ V₃ V₂ E_ener F_pot G_term varE T β ρ₀ ρ m s =
      systemMFCSimplifiedObj Ω V₁ V₃ V₂ F_dens G_dens T β ρ m s -
        β * ∑ i : Fin M, E_ener i (ρ₀ i) := by
  rcases hadm with ⟨hT, _, _, hρ, hm, hs, hpos, _, _, _⟩
  have hρ1 : ∀ i : Fin M, ContDiff ℝ 1 (Function.uncurry (ρ i)) := fun i ↦ (hρ i).of_le one_le_two
  have hρ_vec : ContDiff ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ fun k ↦ ρ k q.1 q.2) :=
    contDiff_pi.mpr hρ1
  let Kin : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    (∑ i : Fin M, (‖m i t x‖ ^ 2 / (2 * V₁ i (ρ i t x)) +
        β ^ 2 * ‖gradient (ρ i t) x‖ ^ 2 / (2 * V₃ i (ρ i t x)))) +
      ∑ p : Fin R, |s p t x| ^ 2 / (2 * V₂ p (fun k ↦ ρ k t x))
  let Reac : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    ∑ p : Fin R, (β ^ 2 / 2) * (∑ j : Fin M, Γ j p * varE j (ρ j t) x) ^ 2 * V₂ p (fun k ↦ ρ k t x)
  let F_tr : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ F_dens t x (fun k ↦ ρ k t x)
  have hKin_cont : ContinuousOn (Function.uncurry Kin) (Icc 0 T ×ˢ closure Ω) := by
    refine (continuousOn_finsetSum Finset.univ fun i _ ↦ ?_).add
      (continuousOn_finsetSum Finset.univ fun p _ ↦ ?_)
    · refine (((hm i).continuous.norm.pow 2).continuousOn.div
        (continuous_const.mul ((hV₁ i).continuous.comp (hρ1 i).continuous)).continuousOn
        fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (mul_pos two_pos ((hpos t ht x hx).1 i).2.1).ne').add ?_
      by_cases hβ0 : β = 0
      · subst hβ0; simpa using continuousOn_const (c := (0 : ℝ))
      · rcases hV₃ i with h0 | hV3c
        · exact (hβ0 h0).elim
        · exact (continuous_const.mul
            ((contDiff_space_grad_sys (hρ i)).continuous.norm.pow 2)).continuousOn.div
            (continuousOn_const.mul (hV3c.comp (hρ1 i).continuous.continuousOn
              fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ ((hpos t ht x hx).1 i).1))
            fun ⟨t, x⟩ ⟨ht, hx⟩ ↦
              (mul_pos two_pos (((hpos t ht x hx).1 i).2.2.resolve_left hβ0)).ne'
    · exact ((continuous_abs.comp (hs p).continuous).pow 2).continuousOn.div
        (continuous_const.mul ((hV₂ p).continuous.comp hρ_vec.continuous)).continuousOn
        fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (mul_pos two_pos ((hpos t ht x hx).2 p)).ne'
  have hReac_cont : ContinuousOn (Function.uncurry Reac) (Icc 0 T ×ˢ closure Ω) :=
    continuousOn_finsetSum Finset.univ fun p _ ↦
      (continuousOn_const.mul ((continuousOn_finsetSum Finset.univ fun j _ ↦
        continuousOn_const.mul (hvarE_cont j)).pow 2)).mul
          ((hV₂ p).continuous.comp hρ_vec.continuous).continuousOn
  have hKin_ii := intervalIntegrable_setIntegral_sys hΩm hΩb hT.le hKin_cont
  have hReac_ii := intervalIntegrable_setIntegral_sys hΩm hΩb hT.le hReac_cont
  have hF_ii := intervalIntegrable_setIntegral_sys hΩm hΩb hT.le (H := F_tr) hF_cont
  have hKR : (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        ((∑ i : Fin M, (‖m i t x‖ ^ 2 / (2 * V₁ i (ρ i t x)) +
            β ^ 2 * ‖gradient (ρ i t) x‖ ^ 2 / (2 * V₃ i (ρ i t x)))) +
          ∑ p : Fin R, (|s p t x| ^ 2 / (2 * V₂ p (fun k ↦ ρ k t x)) +
            (β ^ 2 / 2) * (∑ j : Fin M, Γ j p * varE j (ρ j t) x) ^ 2 *
              V₂ p (fun k ↦ ρ k t x)))) =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω, Kin t x) + (∫ t in (0 : ℝ)..T, ∫ x in Ω, Reac t x) := by
    rw [← intervalIntegral.integral_add hKin_ii hReac_ii]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT.le] at ht
    have hKi : IntegrableOn (Kin t) Ω volume :=
      integrableOn_contOn_sys hΩm hΩb (continuousOn_slice_sys hKin_cont ht)
    have hRi : IntegrableOn (Reac t) Ω volume :=
      integrableOn_contOn_sys hΩm hΩb (continuousOn_slice_sys hReac_cont ht)
    rw [← integral_add hKi hRi]
    exact setIntegral_congr_fun hΩm fun x _ ↦ by
      change (∑ i : Fin M, _) + ∑ p : Fin R, _ = Kin t x + Reac t x
      dsimp only [Kin, Reac]; simp only [Finset.sum_add_distrib]; ring
  have hKF : (∫ t in (0 : ℝ)..T, ∫ x in Ω, (Kin t x - F_tr t x)) =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω, Kin t x) - (∫ t in (0 : ℝ)..T, ∫ x in Ω, F_tr t x) := by
    rw [← intervalIntegral.integral_sub hKin_ii hF_ii]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT.le] at ht
    have hKi : IntegrableOn (Kin t) Ω volume :=
      integrableOn_contOn_sys hΩm hΩb (continuousOn_slice_sys hKin_cont ht)
    have hFi : IntegrableOn (F_tr t) Ω volume :=
      integrableOn_contOn_sys hΩm hΩb (continuousOn_slice_sys hF_cont ht)
    exact integral_sub hKi hFi
  have hFpot : (∫ t in (0 : ℝ)..T, F_pot (fun i ↦ ρ i t)) =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω, F_tr t x) + (∫ t in (0 : ℝ)..T, ∫ x in Ω, Reac t x) := by
    rw [← intervalIntegral.integral_add hF_ii hReac_ii]
    exact intervalIntegral.integral_congr fun t ht ↦ by
      linarith [hF_eq t (Set.uIcc_of_le hT.le ▸ ht)]
  rw [systemMFCMomentumObj_apply, systemMFCSimplifiedObj_apply, hKR, hFpot, hKF, hG_eq,
    Finset.sum_sub_distrib, mul_sub]; ring

/-- Genuine two-species unit-ball counterexample showing that omitting `\gamma_{j,p}` in the
literal potential absorption display (`ams.tex:771`) alters the objective value. -/
theorem exists_counterexample_vmfc2_FG_literal_omitted_gamma {d : ℕ} (hd : 1 ≤ d) :
    let Ω : Set (EuclideanSpace ℝ (Fin d)) := ball 0 1
    let D : GaussGreenBundle d := ballGaussGreenBundle d 0 1
    let Γ : Matrix (Fin 2) (Fin 1) ℝ := ElectricalNetwork.directedIncidenceMatrix ![1] ![0]
    let V₁ : Fin 2 → ℝ → ℝ := fun _ r ↦ r + 1
    let V₂ : Fin 1 → (Fin 2 → ℝ) → ℝ := fun _ r ↦ (r 0 + r 1) / 2 + 1
    let e : Fin 2 → ℝ → ℝ := fun _ r ↦ r * Real.log r
    let V₃ : Fin 2 → ℝ → ℝ := systemV3OfHessian V₁ (fun i ↦ deriv (deriv (e i)))
    let E_ener : Fin 2 → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ := fun i ↦ integralFunctional Ω (e i)
    let varE : Fin 2 → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun i u x ↦ deriv (e i) (u x)
    let F_pot : (Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ) → ℝ := fun _ ↦ 0
    let G_term : (Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ) → ℝ := fun _ ↦ 0
    let F_lit : ℝ → EuclideanSpace ℝ (Fin d) → (Fin 2 → ℝ) → ℝ :=
      fun _ _ r ↦ - ∑ p : Fin 1, ((1 : ℝ) ^ 2 / 2) * (∑ j : Fin 2, deriv (e j) (r j)) ^ 2 * V₂ p r
    let G_dens : EuclideanSpace ℝ (Fin d) → (Fin 2 → ℝ) → ℝ :=
      fun _ r ↦ ∑ i : Fin 2, (1 : ℝ) * e i (r i)
    ∃ (ρ₀ : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ)
      (ρ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
      (m : Fin 2 → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (s : Fin 1 → ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      IsMassConservingMatrix Γ ∧ IsSystemMFCMomentumAdmissible Ω D Γ V₁ V₃ V₂ 1 1 ρ₀ ρ m s ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (∫ x in Ω, F_lit t x (fun k ↦ ρ k t x)) =
        F_pot (fun i ↦ ρ i t) - ∫ x in Ω, ∑ p,
          ((1 : ℝ) ^ 2 / 2) * (∑ j, varE j (ρ j t) x) ^ 2 * V₂ p (fun k ↦ ρ k t x)) ∧
      ((∫ x in Ω, G_dens x (fun k ↦ ρ k 1 x)) =
        G_term (fun i ↦ ρ i 1) + (1 : ℝ) * ∑ i, E_ener i (ρ i 1)) ∧
      systemMFCMomentumObj Ω Γ V₁ V₃ V₂ E_ener F_pot G_term varE 1 1 ρ₀ ρ m s ≠
        systemMFCSimplifiedObj Ω V₁ V₃ V₂ F_lit G_dens 1 1 ρ m s -
          (1 : ℝ) * ∑ i, E_ener i (ρ₀ i) := by
  intro Ω D Γ V₁ V₂ e V₃ E_ener varE F_pot G_term F_lit G_dens
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have hde : deriv (fun r : ℝ ↦ r * Real.log r) (Real.exp 1) = 2 := by
    rw [(Real.hasDerivAt_mul_log hexp.ne').deriv, Real.log_exp]; norm_num
  have hd2e : deriv (deriv (fun r : ℝ ↦ r * Real.log r)) (Real.exp 1) = (Real.exp 1)⁻¹ := by
    have hev : deriv (fun r : ℝ ↦ r * Real.log r) =ᶠ[𝓝 (Real.exp 1)] fun u ↦ Real.log u + 1 :=
      eventually_of_mem (Ioi_mem_nhds hexp) fun u hu ↦
        (Real.hasDerivAt_mul_log (mem_Ioi.mp hu).ne').deriv
    rw [hev.deriv_eq, ((Real.hasDerivAt_log hexp.ne').add_const 1).deriv]
  let ρ₀ : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ ↦ Real.exp 1
  let ρ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ _ ↦ Real.exp 1
  let m : Fin 2 → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ _ _ ↦ 0
  let s : Fin 1 → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ _ ↦ 0
  have hvol : 0 < Measure.real volume Ω := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
    ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall _ 1).measure_lt_top).ne
  have hΓ0 : Γ 0 0 = 1 := by simp [Γ, ElectricalNetwork.directedIncidenceMatrix_apply]
  have hΓ1 : Γ 1 0 = -1 := by simp [Γ, ElectricalNetwork.directedIncidenceMatrix_apply]
  have hfin : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_bdd_sys isBounded_ball
  refine ⟨ρ₀, ρ, m, s, fun p ↦ ElectricalNetwork.sum_directedIncidenceMatrix_col ![1] ![0] p,
    ⟨zero_lt_one, zero_le_one, isGaussGreenBoundaryDomain_ball hd 0 zero_lt_one,
      fun _ ↦ contDiff_const, fun _ ↦ contDiff_const, fun _ ↦ contDiff_const,
      fun _ _ _ _ ↦ ⟨fun _ ↦ ⟨hexp.le, by dsimp [V₁, ρ]; positivity,
        Or.inr (systemV3OfHessian_pos (by dsimp [V₁, ρ]; positivity)
          (by dsimp [e, ρ]; rw [hd2e]; positivity))⟩, fun _ ↦ by dsimp [V₂, ρ]; positivity⟩,
      fun _ _ _ _ _ ↦ by simp [ρ, m, s, fderivDivergence_apply],
      fun _ _ _ _ _ ↦ by simp [m], fun _ _ _ ↦ rfl⟩,
    fun _ _ ↦ by simp [F_lit, F_pot, varE, integral_neg],
    by simp only [G_dens, G_term, E_ener, integralFunctional_apply, zero_add, one_mul, ρ]
       exact (integrable_sum_sys Finset.univ fun _ _ ↦ integrable_const _).2, ?_⟩
  have hgrad_c : ∀ x : EuclideanSpace ℝ (Fin d),
      gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ Real.exp 1) x = 0 := fun x ↦ by simp
  have hmom0 : systemMFCMomentumObj Ω Γ V₁ V₃ V₂ E_ener F_pot G_term varE 1 1 ρ₀ ρ m s = 0 := by
    rw [systemMFCMomentumObj_apply]
    simp [m, s, F_pot, G_term, E_ener, ρ, ρ₀, varE, e, hde, Fin.sum_univ_two, Fin.default_eq_zero,
      hΓ0, hΓ1]
  have hG_cancel : (∫ x in Ω, G_dens x (fun k ↦ ρ k 1 x)) - (1 : ℝ) * ∑ i, E_ener i (ρ₀ i) = 0 := by
    simp only [G_dens, E_ener, integralFunctional_apply, one_mul, ρ, ρ₀]
    rw [(integrable_sum_sys Finset.univ fun _ _ ↦ integrable_const _).2, sub_self]
  have hconst : ∀ t x, ((∑ i, (‖m i t x‖ ^ 2 / (2 * V₁ i (ρ i t x)) +
        (1 : ℝ) ^ 2 * ‖gradient (ρ i t) x‖ ^ 2 / (2 * V₃ i (ρ i t x)))) +
      (∑ p, |s p t x| ^ 2 / (2 * V₂ p (fun k ↦ ρ k t x))) - F_lit t x (fun k ↦ ρ k t x)) =
      8 * (Real.exp 1 + 1) := fun t x ↦ by
    simp only [m, s, ρ, hgrad_c, norm_zero, abs_zero, F_lit, e, V₂, hde, Fin.sum_univ_two,
      Fintype.sum_unique]; ring
  rw [hmom0, systemMFCSimplifiedObj_apply]
  simp_rw [hconst, setIntegral_const, intervalIntegral.integral_const, sub_zero, one_smul,
    smul_eq_mul]
  exact (by linarith [hG_cancel, mul_pos hvol (by positivity : 0 < 8 * (Real.exp 1 + 1))] :
    (0 : ℝ) < _).ne

end PotentialAbsorption

/-! ### 4. Pairwise Reaction Graph, Table 2 Convexity/Concavity, and Unit-Ball Witness -/

section PairwiseReactionsAndTable2

/-- Pairwise reaction stoichiometry matrix via `ElectricalNetwork.directedIncidenceMatrix`. -/
def pairwiseReactionMatrix {M R : ℕ} (p₀ p₁ : Fin R → Fin M) : Matrix (Fin M) (Fin R) ℝ :=
  ElectricalNetwork.directedIncidenceMatrix p₁ p₀

/-- Definitional unfolding of `pairwiseReactionMatrix`. -/
theorem pairwiseReactionMatrix_def {M R : ℕ} (p₀ p₁ : Fin R → Fin M) :
    pairwiseReactionMatrix p₀ p₁ = ElectricalNetwork.directedIncidenceMatrix p₁ p₀ := by rfl

/-- Entrywise evaluation of `pairwiseReactionMatrix`. -/
@[simp, grind =] theorem pairwiseReactionMatrix_apply {M R : ℕ} (p₀ p₁ : Fin R → Fin M)
    (i : Fin M) (p : Fin R) : pairwiseReactionMatrix p₀ p₁ i p =
      (if i = p₀ p then (1 : ℝ) else 0) - (if i = p₁ p then 1 else 0) :=
  ElectricalNetwork.directedIncidenceMatrix_apply p₁ p₀ i p

/-- Three-case formula (`1` at `p₀ p`, `-1` at `p₁ p`, `0` otherwise) when `p₀ p ≠ p₁ p`. -/
theorem pairwiseReactionMatrix_eq_ite {M R : ℕ} {p₀ p₁ : Fin R → Fin M} {p : Fin R}
    (hne : p₀ p ≠ p₁ p) (i : Fin M) :
    pairwiseReactionMatrix p₀ p₁ i p = if i = p₀ p then 1 else if i = p₁ p then -1 else 0 := by
  rw [pairwiseReactionMatrix_apply]
  split_ifs with h0 h1 <;> [exact (hne (h0.symm.trans h1)).elim; norm_num; norm_num; norm_num]

/-- Every `pairwiseReactionMatrix` satisfies `IsMassConservingMatrix`. -/
theorem isMassConservingMatrix_pairwiseReactionMatrix {M R : ℕ} (p₀ p₁ : Fin R → Fin M) :
    IsMassConservingMatrix (pairwiseReactionMatrix p₀ p₁) :=
  fun p ↦ ElectricalNetwork.sum_directedIncidenceMatrix_col p₁ p₀ p

/-- Undirected simple graph on the $M$ species induced by pairwise reactions `(p₀ p, p₁ p)`. -/
def pairwiseReactionGraph {M R : ℕ} (p₀ p₁ : Fin R → Fin M) : SimpleGraph (Fin M) :=
  SimpleGraph.fromEdgeSet {s(p₀ p, p₁ p) | p : Fin R}

/-- Definitional unfolding of `pairwiseReactionGraph`. -/
theorem pairwiseReactionGraph_def {M R : ℕ} (p₀ p₁ : Fin R → Fin M) :
    pairwiseReactionGraph p₀ p₁ = SimpleGraph.fromEdgeSet {s(p₀ p, p₁ p) | p : Fin R} := by rfl

/-- Adjacency characterization for `pairwiseReactionGraph`. -/
@[simp, grind =] theorem pairwiseReactionGraph_adj_iff {M R : ℕ} (p₀ p₁ : Fin R → Fin M)
    (i j : Fin M) : (pairwiseReactionGraph p₀ p₁).Adj i j ↔
      (∃ p : Fin R, s(p₀ p, p₁ p) = s(i, j)) ∧ i ≠ j := by
  rw [pairwiseReactionGraph_def, SimpleGraph.fromEdgeSet_adj, mem_ofPred_eq]

private def pairCoord {M : ℕ} (i₀ i₁ : Fin M) : (Fin M → ℝ) →ₗ[ℝ] ℝ × ℝ :=
  ⟨⟨fun ρ ↦ (ρ i₀, ρ i₁), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private lemma concaveOn_lift_pair {M : ℕ} (i₀ i₁ : Fin M) {g : ℝ × ℝ → ℝ}
    (hg : ConcaveOn ℝ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) g) :
    ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) (fun ρ ↦ g (ρ i₀, ρ i₁)) :=
  (hg.comp_linearMap (pairCoord i₀ i₁)).subset
    (fun _ hρ ↦ ⟨Set.mem_pi.mp hρ i₀ (mem_univ _), Set.mem_pi.mp hρ i₁ (mem_univ _)⟩)
    (convex_pi fun _ _ ↦ convex_Ici 0)

/-- Concavity of the Table 2 pairwise arithmetic-mean reaction mobility on $\mathbb{R}_+^M$. -/
theorem concaveOn_pairwiseArithMobility {M : ℕ} (i₀ i₁ : Fin M) (α₂ : ℝ) :
    ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) (fun ρ ↦ α₂ * ((ρ i₀ + ρ i₁) / 2)) :=
  concaveOn_lift_pair i₀ i₁ concaveOn_arithMean

/-- Concavity of the Table 2 pairwise geometric-mean reaction mobility on $\mathbb{R}_+^M$. -/
theorem concaveOn_pairwiseGeomMobility {M : ℕ} (i₀ i₁ : Fin M) {α₂ : ℝ} (hα₂ : 0 ≤ α₂) :
    ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) (fun ρ ↦ α₂ * √(ρ i₀ * ρ i₁)) :=
  concaveOn_lift_pair i₀ i₁ (concaveOn_geomMean hα₂)

/-- Concavity of the Table 2 pairwise half-harmonic reaction mobility on $\mathbb{R}_+^M$. -/
theorem concaveOn_pairwiseHarmonicMobility {M : ℕ} (i₀ i₁ : Fin M) {α₂ : ℝ} (hα₂ : 0 ≤ α₂) :
    ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ))
      (fun ρ ↦ α₂ * Convex.harmonicHalfMean (ρ i₀) (ρ i₁)) :=
  concaveOn_lift_pair i₀ i₁ (concaveOn_harmonicHalfMean hα₂)

/-- Concavity of the Table 2 pairwise logarithmic-mean reaction mobility on $\mathbb{R}_+^M$. -/
theorem concaveOn_pairwiseLogMobility {M : ℕ} (i₀ i₁ : Fin M) {α₂ : ℝ} (hα₂ : 0 ≤ α₂) :
    ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ))
      (fun ρ ↦ α₂ * Real.logarithmicMean (ρ i₀) (ρ i₁)) :=
  concaveOn_lift_pair i₀ i₁ (concaveOn_logarithmicMean_pairwise hα₂)

/-- Concavity of the Table 2 entropy-drift potential density on $\mathbb{R}_+^M$. -/
theorem concaveOn_table2EntropyPotential {M : ℕ} {τ V : Fin M → ℝ} (hτ : ∀ i, 0 ≤ τ i) :
    ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ))
      (fun ρ : Fin M → ℝ ↦ - ∑ i, τ i * (ρ i * Real.log (ρ i) + ρ i * V i)) := by
  have hS : Convex ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) := convex_pi fun _ _ ↦ convex_Ici 0
  refine (convexOn_sum_sys hS Finset.univ fun i _ ↦ ?_).neg
  have hlin : ConvexOn ℝ (Ici (0 : ℝ)) (fun r : ℝ ↦ r * V i) :=
    ⟨convex_Ici 0, fun _ _ _ _ _ _ _ _ _ ↦ le_of_eq (by simp [smul_eq_mul]; ring)⟩
  exact ((((Real.convexOn_mul_log.add hlin).comp_linearMap (LinearMap.proj i)).subset
    (fun _ hρ ↦ Set.mem_pi.mp hρ i (mem_univ _)) hS).smul (hτ i)).congr
      fun _ _ ↦ by simp [smul_eq_mul]

/-- Concavity of the Table 2 porous-medium potential density on $\mathbb{R}_+^M$ for $m \ge 1$. -/
theorem concaveOn_table2PowerPotential {M : ℕ} {τ V : Fin M → ℝ} {m : ℝ}
    (hτ : ∀ i, 0 ≤ τ i) (hm : 1 ≤ m) :
    ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ))
      (fun ρ : Fin M → ℝ ↦ - ∑ i, τ i * ((ρ i) ^ m + ρ i * V i)) := by
  have hS : Convex ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) := convex_pi fun _ _ ↦ convex_Ici 0
  refine (convexOn_sum_sys hS Finset.univ fun i _ ↦ ?_).neg
  have hlin : ConvexOn ℝ (Ici (0 : ℝ)) (fun r : ℝ ↦ r * V i) :=
    ⟨convex_Ici 0, fun _ _ _ _ _ _ _ _ _ ↦ le_of_eq (by simp [smul_eq_mul]; ring)⟩
  exact ((((convexOn_rpow hm).add hlin).comp_linearMap (LinearMap.proj i) |>.subset
    (fun _ hρ ↦ Set.mem_pi.mp hρ i (mem_univ _)) hS).smul (hτ i)).congr
      fun _ _ ↦ by simp [smul_eq_mul]

/-- Convexity of the Table 2 quadratic terminal density on $\mathbb{R}_+^M$. -/
theorem convexOn_table2SqTerminal {M : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (ρ₁ : Fin M → ℝ) :
    ConvexOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ))
      (fun ρ : Fin M → ℝ ↦ γ * ∑ i, (ρ i - ρ₁ i) ^ 2) := by
  have hS : Convex ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) := convex_pi fun _ _ ↦ convex_Ici 0
  have hsq : ∀ c : ℝ, ConvexOn ℝ (univ : Set ℝ) (fun r : ℝ ↦ (r - c) ^ 2) := fun c ↦
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simp only [smul_eq_mul]
      have hdiff : a * (x - c) ^ 2 + b * (y - c) ^ 2 - (a * x + b * y - c) ^ 2 =
          a * b * (x - y) ^ 2 := by
        have hb' : b = 1 - a := by linarith
        subst hb'; ring
      nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]⟩
  exact ((convexOn_sum_sys hS Finset.univ fun i _ ↦
    ((hsq (ρ₁ i)).comp_linearMap (LinearMap.proj i)).subset (fun _ _ ↦ mem_univ _) hS).smul
      hγ).congr fun _ _ ↦ by simp [smul_eq_mul]

/-- Convexity of the Table 2 Kullback–Leibler terminal density on $\mathbb{R}_+^M$. -/
theorem convexOn_table2KLTerminal {M : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) {ρ₁ : Fin M → ℝ}
    (hρ₁ : ∀ i, 0 < ρ₁ i) :
    ConvexOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ))
      (fun ρ : Fin M → ℝ ↦ γ * ∑ i, ρ i * Real.log (ρ i / ρ₁ i)) := by
  have hS : Convex ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) := convex_pi fun _ _ ↦ convex_Ici 0
  have hterm : ∀ i, ConvexOn ℝ (Ici (0 : ℝ)) (fun r : ℝ ↦ r * Real.log (r / ρ₁ i)) := fun i ↦ by
    have hlin : ConvexOn ℝ (Ici (0 : ℝ)) (fun r : ℝ ↦ - (Real.log (ρ₁ i) * r)) :=
      ⟨convex_Ici 0, fun _ _ _ _ _ _ _ _ _ ↦ le_of_eq (by simp [smul_eq_mul]; ring)⟩
    refine (Real.convexOn_mul_log.add hlin).congr fun r hr ↦ ?_
    rcases eq_or_lt_of_le (mem_Ici.mp hr) with rfl | hrp
    · simp
    · simp only [Pi.add_apply, Real.log_div hrp.ne' (hρ₁ i).ne']; ring
  exact ((convexOn_sum_sys hS Finset.univ fun i _ ↦
    ((hterm i).comp_linearMap (LinearMap.proj i)).subset
      (fun _ hρ ↦ Set.mem_pi.mp hρ i (mem_univ _)) hS).smul hγ).congr
        fun _ _ ↦ by simp [smul_eq_mul]

/-- Pointwise joint convexity of the real-valued multi-species MFC momentum integrand on the
nonnegative density orthant when `V₁, V₃, V₂` are positive and concave and `F` is concave. -/
theorem convexOn_systemMFCMomentumIntegrand_pos {d M R : ℕ}
    {V₁ V₃ : Fin M → ℝ → ℝ} {V₂ : Fin R → (Fin M → ℝ) → ℝ} {F : (Fin M → ℝ) → ℝ}
    (hV₁ : ∀ i, ConcaveOn ℝ (Ici 0) (V₁ i)) (hV₁_pos : ∀ i, ∀ r ∈ Ici 0, 0 < V₁ i r)
    (hV₃ : ∀ i, ConcaveOn ℝ (Ici 0) (V₃ i)) (hV₃_pos : ∀ i, ∀ r ∈ Ici 0, 0 < V₃ i r)
    (hV₂ : ∀ p, ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici 0) (V₂ p))
    (hV₂_pos : ∀ p, ∀ ρ ∈ Set.pi univ fun _ : Fin M ↦ Ici 0, 0 < V₂ p ρ)
    (hF : ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici 0) F) :
    ConvexOn ℝ (univ ×ˢ (univ ×ˢ (univ ×ˢ Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ))))
      (fun q : (Fin M → EuclideanSpace ℝ (Fin d)) × (Fin M → EuclideanSpace ℝ (Fin d)) ×
          (Fin R → ℝ) × (Fin M → ℝ) ↦
        (∑ i, (‖q.1 i‖ ^ 2 / (2 * V₁ i (q.2.2.2 i)) +
            ‖q.2.1 i‖ ^ 2 / (2 * V₃ i (q.2.2.2 i)))) +
          (∑ p, |q.2.2.1 p| ^ 2 / (2 * V₂ p q.2.2.2)) - F q.2.2.2) := by
  let S : Set ((Fin M → EuclideanSpace ℝ (Fin d)) × (Fin M → EuclideanSpace ℝ (Fin d)) ×
      (Fin R → ℝ) × (Fin M → ℝ)) :=
    univ ×ˢ (univ ×ˢ (univ ×ˢ Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)))
  have hS : Convex ℝ S :=
    (convex_univ (𝕜 := ℝ) (E := Fin M → EuclideanSpace ℝ (Fin d))).prod
      ((convex_univ (𝕜 := ℝ) (E := Fin M → EuclideanSpace ℝ (Fin d))).prod
        ((convex_univ (𝕜 := ℝ) (E := Fin R → ℝ)).prod (convex_pi fun _ _ ↦ convex_Ici 0)))
  have hc1 : ∀ i ∈ (Finset.univ : Finset (Fin M)), ConvexOn ℝ S
      (fun q ↦ ‖q.1 i‖ ^ 2 / (2 * V₁ i (q.2.2.2 i)) + ‖q.2.1 i‖ ^ 2 / (2 * V₃ i (q.2.2.2 i))) := by
    intro i _
    let L1 : (Fin M → EuclideanSpace ℝ (Fin d)) × (Fin M → EuclideanSpace ℝ (Fin d)) ×
        (Fin R → ℝ) × (Fin M → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) × ℝ :=
      ⟨⟨fun q ↦ (q.1 i, q.2.2.2 i), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    let L3 : (Fin M → EuclideanSpace ℝ (Fin d)) × (Fin M → EuclideanSpace ℝ (Fin d)) ×
        (Fin R → ℝ) × (Fin M → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) × ℝ :=
      ⟨⟨fun q ↦ (q.2.1 i, q.2.2.2 i), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    have hm1 := (((Convex.convexOn_norm_sq_div (hV₁ i) (hV₁_pos i)).comp_linearMap L1).subset
      (s := S) (t := L1 ⁻¹' (univ ×ˢ Ici 0))
      (fun q hq ↦ ⟨mem_univ _, Set.mem_pi.mp hq.2.2.2 i (mem_univ _)⟩) hS).smul
      (by positivity : (0 : ℝ) ≤ 1 / 2)
    have hm3 := (((Convex.convexOn_norm_sq_div (hV₃ i) (hV₃_pos i)).comp_linearMap L3).subset
      (s := S) (t := L3 ⁻¹' (univ ×ˢ Ici 0))
      (fun q hq ↦ ⟨mem_univ _, Set.mem_pi.mp hq.2.2.2 i (mem_univ _)⟩) hS).smul
      (by positivity : (0 : ℝ) ≤ 1 / 2)
    exact (hm1.add hm3).congr fun q _ ↦ by
      change (1 / 2 : ℝ) * (‖q.1 i‖ ^ 2 / V₁ i (q.2.2.2 i)) +
        (1 / 2 : ℝ) * (‖q.2.1 i‖ ^ 2 / V₃ i (q.2.2.2 i)) = _
      ring
  have hc2 : ∀ p ∈ (Finset.univ : Finset (Fin R)), ConvexOn ℝ S
      (fun q ↦ |q.2.2.1 p| ^ 2 / (2 * V₂ p q.2.2.2)) := fun p _ ↦ by
    let Lp : (Fin M → EuclideanSpace ℝ (Fin d)) × (Fin M → EuclideanSpace ℝ (Fin d)) ×
        (Fin R → ℝ) × (Fin M → ℝ) →ₗ[ℝ] ℝ × (Fin M → ℝ) :=
      ⟨⟨fun q ↦ (q.2.2.1 p, q.2.2.2), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    exact ((((Convex.convexOn_norm_sq_div (hV₂ p) (hV₂_pos p)).comp_linearMap Lp).subset
      (s := S) (t := Lp ⁻¹' (univ ×ˢ Set.pi univ fun _ : Fin M ↦ Ici 0))
      (fun _ hq ↦ ⟨mem_univ _, hq.2.2.2⟩) hS).smul (by positivity : (0 : ℝ) ≤ 1 / 2)).congr
      fun q _ ↦ by
        change (1 / 2 : ℝ) * (‖q.2.2.1 p‖ ^ 2 / V₂ p q.2.2.2) = _
        rw [Real.norm_eq_abs]; ring
  let Lρ : (Fin M → EuclideanSpace ℝ (Fin d)) × (Fin M → EuclideanSpace ℝ (Fin d)) ×
      (Fin R → ℝ) × (Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ) :=
    ⟨⟨fun q ↦ q.2.2.2, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hcF : ConvexOn ℝ S (fun q ↦ - F q.2.2.2) :=
    (hF.neg.comp_linearMap Lρ).subset (fun _ hq ↦ hq.2.2.2) hS
  exact (((convexOn_sum_sys hS Finset.univ hc1).add
    (convexOn_sum_sys hS Finset.univ hc2)).add hcF).congr fun _ _ ↦ by simp [sub_eq_add_neg]

/-- Genuine two-species single-reaction unit-ball witness ($d \ge 1$) inhabiting
`IsSystemMFCVelocityAdmissible`, `IsSystemMFCMomentumAdmissible`, `pairwiseReactionMatrix`,
`pairwiseReactionGraph`, and finite optimal value `systemMFCVelocityInf = systemMFCMomentumInf`. -/
theorem exists_ball_systemMFC_witness {d : ℕ} (hd : 1 ≤ d) :
    let Ω : Set (EuclideanSpace ℝ (Fin d)) := ball 0 1
    let D : GaussGreenBundle d := ballGaussGreenBundle d 0 1
    let p₀ : Fin 1 → Fin 2 := ![0]
    let p₁ : Fin 1 → Fin 2 := ![1]
    let Γ : Matrix (Fin 2) (Fin 1) ℝ := pairwiseReactionMatrix p₀ p₁
    let V₁ : Fin 2 → ℝ → ℝ := fun _ r ↦ r + 1
    let V₂ : Fin 1 → (Fin 2 → ℝ) → ℝ := fun _ r ↦ (r 0 + r 1) / 2 + 1
    let e : Fin 2 → ℝ → ℝ := fun _ r ↦ (1 / 2) * r ^ 2
    let V₃ : Fin 2 → ℝ → ℝ := systemV3OfHessian V₁ (fun i ↦ deriv (deriv (e i)))
    let E_ener : Fin 2 → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ := fun i ↦ integralFunctional Ω (e i)
    let varE : Fin 2 → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun i u x ↦ deriv (e i) (u x)
    let F_pot : (Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ) → ℝ := fun _ ↦ 0
    let G_term : (Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ) → ℝ := fun _ ↦ 0
    ∃ (ρ₀ : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ)
      (ρ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
      (mTilde : Fin 2 → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (sTilde : Fin 1 → ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      IsMassConservingMatrix Γ ∧ (pairwiseReactionGraph p₀ p₁).Adj 0 1 ∧
      IsSystemMFCVelocityAdmissible Ω D Γ V₁ V₂ varE 1 1 ρ₀ ρ mTilde sTilde ∧
      IsSystemMFCMomentumAdmissible Ω D Γ V₁ V₃ V₂ 1 1 ρ₀ ρ
        (vmfcMomentumFlux 1 V₁ varE ρ mTilde) (vmfcMomentumSource 1 Γ V₂ varE ρ sTilde) ∧
      systemMFCVelocityInf Ω D Γ V₁ V₂ F_pot G_term varE 1 1 ρ₀ =
        systemMFCMomentumInf Ω D Γ V₁ V₃ V₂ E_ener F_pot G_term varE 1 1 ρ₀ ∧
      systemMFCVelocityInf Ω D Γ V₁ V₂ F_pot G_term varE 1 1 ρ₀ < ⊤ := by
  classical
  intro Ω D p₀ p₁ Γ V₁ V₂ e V₃ E_ener varE F_pot G_term
  have hde : ∀ i, deriv (e i) = id := fun _ ↦ funext fun r ↦ by
    rw [(((hasDerivAt_pow 2 r).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)).deriv]; rfl
  have hd2e : ∀ i, deriv (deriv (e i)) = fun _ ↦ 1 := fun i ↦ by rw [hde i]; ext r; simp
  have he_cd : ∀ i, ContDiff ℝ 3 (e i) := fun _ ↦ contDiff_const.mul (contDiff_id.pow 2)
  have hV₁_cd : ∀ i, ContDiff ℝ 1 (V₁ i) := fun _ ↦ contDiff_id.add contDiff_const
  have hV₂_cd : ∀ p, ContDiff ℝ 1 (V₂ p) := fun _ ↦
    (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).add
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)).div_const 2).add contDiff_const
  have he2 : (1 : ℝ) = 0 ∨ ∀ i, ∀ r ∈ Ici (0 : ℝ), deriv (deriv (e i)) r ≠ 0 :=
    Or.inr fun i _ _ ↦ by rw [hd2e i]; exact one_ne_zero
  let ρ₀ : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ ↦ 1
  let ρ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ _ ↦ 1
  let mTilde : Fin 2 → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ _ _ ↦ 0
  let sTilde : Fin 1 → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ _ ↦ 0
  have hΓ0 : Γ 0 0 = 1 := by simp [Γ, p₀, p₁]
  have hΓ1 : Γ 1 0 = -1 := by simp [Γ, p₀, p₁]
  have hgrad0 : ∀ i t, gradient (varE i (ρ i t)) = 0 := fun i _ ↦ by ext x; simp [varE, hde i, ρ]
  have hvadm : IsSystemMFCVelocityAdmissible Ω D Γ V₁ V₂ varE 1 1 ρ₀ ρ mTilde sTilde :=
    ⟨zero_lt_one, zero_le_one, isGaussGreenBoundaryDomain_ball hd 0 zero_lt_one,
      fun _ ↦ contDiff_const, fun _ ↦ contDiff_const, fun _ ↦ contDiff_const,
      fun _ _ _ _ ↦ ⟨fun _ ↦ ⟨zero_le_one, by dsimp [V₁, ρ]; norm_num⟩,
        fun _ ↦ by dsimp [V₂, ρ]; norm_num⟩,
      fun i _ _ _ _ ↦ by
        simp [ρ, mTilde, sTilde, fderivDivergence_apply, varE, hde, Fin.sum_univ_two,
          Fin.default_eq_zero, hΓ0, hΓ1],
      fun i _ _ _ _ ↦ by simp [mTilde, hgrad0 i], fun _ _ _ ↦ rfl⟩
  refine ⟨ρ₀, ρ, mTilde, sTilde, isMassConservingMatrix_pairwiseReactionMatrix p₀ p₁,
    by rw [pairwiseReactionGraph_adj_iff]; exact ⟨⟨0, rfl⟩, by decide⟩, hvadm,
    (isSystemMFCVelocityAdmissible_iff_momentum hV₁_cd hV₂_cd he_cd he2).mp hvadm,
    vmfc2_equiv measurableSet_ball isBounded_ball hV₁_cd hV₂_cd he_cd he2 F_pot G_term ρ₀, ?_⟩
  rw [systemMFCVelocityInf_apply]
  refine lt_of_le_of_lt (iInf_le_of_le ρ (iInf_le_of_le mTilde (iInf_le _ sTilde))) ?_
  rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hvadm)]; exact EReal.coe_lt_top _

end PairwiseReactionsAndTable2

end Papers.arxiv_2306_06287

end

end
