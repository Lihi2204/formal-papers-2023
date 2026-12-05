module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Zhang, Yanli Wang, Zhennan Zhou,
   "A spectral method for a Fokker-Planck equation in neuroscience with applications in neural
   networks with learning rules", arXiv:2305.00275 (v1, 2023-04-29),
   https://arxiv.org/abs/2305.00275v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00275.WeakFormulation

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Converse of Theorem 1 and Joint Non-Vacuity Witness

Formalization of the converse direction of Theorem 1 in Section 2 of Pei Zhang, Yanli Wang, and
Zhennan Zhou, *A spectral method for a Fokker-Planck equation in neuroscience with applications in
neural networks with learning rules* (`arXiv:2305.00275v1`), together with an explicit closed-form
solution witness, under standard Lean axioms:

- Smooth test-function lifting into `H¹(V_min, V_F)` and the three-subspace isolation argument
  (`V₁`, `V₂`, `V₃`) recovering the interior Fokker-Planck PDE on `(V_min, V_R) ∪ (V_R, V_F)`,
  the left-boundary Neumann condition `∂_v p(V_min, t) = 0`, and the reset derivative jump at
  `V_R` (Theorem 1 converse).
- Explicit closed-form separable solution on `[-3, √3] × [0, 1]` jointly inhabiting
  `IsClassicalSolution`, `SatisfiesLeftNeumann`, and `IsWeakSolution` with strictly positive
  firing rate and nonzero reset jump.

## Main declarations

- `Papers.arxiv_2305_00275.classicalSolution_of_weakSolutionOnIoc`,
  `Papers.arxiv_2305_00275.classicalSolution_of_weakSolution`.
- `Papers.arxiv_2305_00275.closedFormProfile`,
  `Papers.arxiv_2305_00275.closedFormTrajectory`,
  `Papers.arxiv_2305_00275.isClassicalSolution_closedFormProfile`,
  `Papers.arxiv_2305_00275.satisfiesLeftNeumann_closedFormProfile`,
  `Papers.arxiv_2305_00275.isWeakSolution_closedFormTrajectory`,
  `Papers.arxiv_2305_00275.exists_classical_and_weak_solution_example`.

## Source correspondence

- `weak_formulation.tex`:
  - Theorem 1 converse (lines 77–135): `classicalSolution_of_weakSolutionOnIoc`,
    `classicalSolution_of_weakSolution`.
  - Section 2 Definitions 1–2 joint non-vacuity: `closedFormProfile`, `closedFormTrajectory`,
    `isClassicalSolution_closedFormProfile`, `satisfiesLeftNeumann_closedFormProfile`,
    `isWeakSolution_closedFormTrajectory`, `exists_classical_and_weak_solution_example`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_00275

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

/-! ### Smooth Test-Function Lifting and Du Bois-Reymond Localization -/

private noncomputable def h1LiftOfSmoothProfile {V_min V_R V_F : ℝ}
    (hVR : V_min < V_R) (hRF : V_R < V_F) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    H1Space V_min V_F :=
  (existsUnique_h1_of_piecewise_contDiffOn hVR hRF
    (hf.of_le (by simp)).contDiffOn (hf.of_le (by simp)).contDiffOn).1.choose

private lemma h1Eval_h1LiftOfSmoothProfile {V_min V_R V_F : ℝ}
    (hVR : V_min < V_R) (hRF : V_R < V_F) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {v : ℝ} (hv : v ∈ Icc V_min V_F) :
    h1Eval (hVR.trans hRF) (h1LiftOfSmoothProfile hVR hRF hf) v = f v :=
  (existsUnique_h1_of_piecewise_contDiffOn hVR hRF
    (hf.of_le (by simp)).contDiffOn (hf.of_le (by simp)).contDiffOn).1.choose_spec.1 v hv

private lemma intervalIntegral_congr_ae_Ioo' {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo a b)] g) :
    (∫ v in a..b, f v) = ∫ v in a..b, g v := by
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le hab]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp h, volume.ae_ne b] with v hv hne hvIoc
  exact hv ⟨hvIoc.1, lt_of_le_of_ne hvIoc.2 hne⟩

private lemma eq_zero_on_Icc_of_test_integral_zero {a b : ℝ} (hab : a < b) {R : ℝ → ℝ}
    (hR : ContinuousOn R (Icc a b))
    (hint : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo a b →
      (∫ v in a..b, R v * ψ v) = 0) :
    ∀ v ∈ Icc a b, R v = 0 := by
  have hIoo : Set.EqOn R 0 (Ioo a b) := by
    intro v₀ hv₀; by_contra hne
    have hpos : 0 < R v₀ * R v₀ := mul_self_pos.2 hne
    have hc_at : ContinuousAt (fun v ↦ R v₀ * R v) v₀ := continuousAt_const.mul
      ((hR v₀ (Ioo_subset_Icc_self hv₀)).continuousAt (Icc_mem_nhds hv₀.1 hv₀.2))
    obtain ⟨δ, hδ, hball⟩ := (Metric.mem_nhds_iff (α := ℝ)).mp
      (Filter.inter_mem (Ioo_mem_nhds hv₀.1 hv₀.2)
        (hc_at (Ioi_mem_nhds (half_lt_self hpos))))
    obtain ⟨ψ, hψ, hrange, hv₀_in, _, hsupp⟩ := isCompact_singleton.exists_contDiff_cutoff
      (Metric.isOpen_ball (x := v₀) (ε := δ))
      (singleton_subset_iff.2 (Metric.mem_ball_self hδ))
    obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp
      (mem_interior_iff_mem_nhds.mp (hv₀_in (mem_singleton v₀)))
    let η : ℝ := min (r / 2) (δ / 2)
    have hη : 0 < η := lt_min (half_pos hr) (half_pos hδ)
    let q : ℝ → ℝ := fun v ↦ R v₀ * (R v * ψ v)
    have hq_cont : ContinuousOn q (Icc a b) :=
      continuousOn_const.mul (hR.mul hψ.continuous.continuousOn)
    have hq_int0 : (∫ v in a..b, q v) = 0 := by
      rw [intervalIntegral.integral_const_mul,
        hint ψ hψ (hsupp.trans fun x hx ↦ (hball hx).1), mul_zero]
    have hq_nonneg : ∀ v ∈ Icc a b, 0 ≤ q v := fun v _ ↦ by
      by_cases hvδ : v ∈ Metric.ball v₀ δ
      · have hlt_v := (hball hvδ).2
        rw [mem_preimage, mem_Ioi] at hlt_v
        have hprod : 0 ≤ R v₀ * R v := by linarith
        have hψ_nn : 0 ≤ ψ v := (hrange (mem_range_self v)).1
        simpa only [q, ← mul_assoc] using mul_nonneg hprod hψ_nn
      · have hψ0 : ψ v = 0 :=
          Function.notMem_support.mp fun hs ↦ hvδ (hsupp (subset_tsupport ψ hs))
        simp [q, hψ0]
    have hsub_ball : ∀ v ∈ Icc (v₀ - η) (v₀ + η),
        v ∈ Metric.ball v₀ r ∧ v ∈ Metric.ball v₀ δ := by
      intro v hv
      have hdist : dist v v₀ ≤ η := by
        rw [Real.dist_eq, abs_le]; constructor <;> linarith [hv.1, hv.2]
      exact ⟨lt_of_le_of_lt hdist (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)),
        lt_of_le_of_lt hdist (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ))⟩
    have ha_le : a ≤ v₀ - η := (hball (hsub_ball (v₀ - η) ⟨le_rfl, by linarith⟩).2).1.1.le
    have hb_ge : v₀ + η ≤ b := (hball (hsub_ball (v₀ + η) ⟨by linarith, le_rfl⟩).2).1.2.le
    have hi1 : IntervalIntegrable q volume a (v₀ - η) :=
      (hq_cont.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc ha_le
    have hi2 : IntervalIntegrable q volume (v₀ - η) (v₀ + η) :=
      (hq_cont.mono (Icc_subset_Icc ha_le hb_ge)).intervalIntegrable_of_Icc (by linarith)
    have hi3 : IntervalIntegrable q volume (v₀ + η) b :=
      (hq_cont.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc hb_ge
    have hsplit : (∫ v in a..(v₀ - η), q v) + (∫ v in (v₀ - η)..(v₀ + η), q v) +
        (∫ v in (v₀ + η)..b, q v) = 0 := by
      rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
        intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3, hq_int0]
    have h1_nn : 0 ≤ ∫ v in a..(v₀ - η), q v :=
      intervalIntegral.integral_nonneg ha_le fun v hv ↦ hq_nonneg v ⟨hv.1, by linarith [hv.2]⟩
    have h3_nn : 0 ≤ ∫ v in (v₀ + η)..b, q v :=
      intervalIntegral.integral_nonneg hb_ge fun v hv ↦ hq_nonneg v ⟨by linarith [hv.1], hv.2⟩
    have h2_ge : η * (R v₀ * R v₀) ≤ ∫ v in (v₀ - η)..(v₀ + η), q v := by
      have hconst_int : (∫ _ in (v₀ - η)..(v₀ + η), (R v₀ * R v₀) / 2) =
          η * (R v₀ * R v₀) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst_int]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hi2
        fun v hv ↦ ?_
      obtain ⟨hvr, hvδ⟩ := hsub_ball v hv
      have hψ1 : ψ v = 1 := hr_sub hvr
      have hgt : (R v₀ * R v₀) / 2 < R v₀ * R v := (hball hvδ).2
      dsimp [q]; rw [hψ1, mul_one]; exact hgt.le
    linarith [mul_pos hη hpos]
  exact hIoo.of_subset_closure hR continuousOn_const Ioo_subset_Icc_self
    (closure_Ioo hab.ne).symm.subset

private lemma contDiffOn_slice_timeDeriv' {K J : Set ℝ} (hK_ud : UniqueDiffOn ℝ K)
    (hJ_ud : UniqueDiffOn ℝ J) {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) (K ×ˢ J)) :
    ContinuousOn (fun vt : ℝ × ℝ ↦ derivWithin (g vt.1) J vt.2) (K ×ˢ J) := by
  have hpoint : ∀ v ∈ K, ∀ t ∈ J, HasDerivWithinAt (g v)
      (fderivWithin ℝ (Function.uncurry g) (K ×ˢ J) (v, t) (0, 1)) J t := fun v hv t ht ↦
    ((hg.differentiableOn one_ne_zero (v, t) ⟨hv, ht⟩).hasFDerivWithinAt).comp_hasDerivWithinAt t
      ((hasDerivWithinAt_const t J v).prodMk (hasDerivWithinAt_id t J)) fun s hs ↦ ⟨hv, hs⟩
  have heq : ∀ v ∈ K, ∀ t ∈ J,
      derivWithin (g v) J t = fderivWithin ℝ (Function.uncurry g) (K ×ˢ J) (v, t) (0, 1) :=
    fun v hv t ht ↦ (hpoint v hv t ht).derivWithin (hJ_ud t ht)
  exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
    (hg.continuousOn_fderivWithin (hK_ud.prod hJ_ud) le_rfl)).congr
    fun ⟨v, t⟩ hvt ↦ heq v hvt.1 t hvt.2

private lemma subinterval_pde_zero_of_test {a c T N_t a_t b : ℝ} (hac : a < c) {S : Set ℝ}
    (hS_sub : S ⊆ Icc a c) (hIoo : Ioo a c ⊆ S) (hS_eq : ∀ v ∈ S, S =ᶠ[𝓝 v] Icc a c)
    {p : ℝ → ℝ → ℝ} {t : ℝ} (ht : t ∈ Ioc 0 T)
    (hp : ContDiffOn ℝ 1 (Function.uncurry p) (Icc a c ×ˢ Ioc 0 T))
    (hdp : ContDiffOn ℝ 1
      (fun vt : ℝ × ℝ ↦ derivWithin (fun w ↦ p w vt.2) (Icc a c) vt.1) (Icc a c ×ˢ Ioc 0 T))
    (htest : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo a c →
      (∫ v in a..c, (derivWithin (fun s ↦ p v s) (Ioc 0 T) t +
        derivWithin (fun w ↦ driftCoeff b N_t w * p w t) S v -
        a_t * derivWithin (derivWithin (fun w ↦ p w t) S) S v) * ψ v) = 0) :
    ∀ v ∈ S, derivWithin (fun s ↦ p v s) (Ioc 0 T) t +
      derivWithin (fun w ↦ driftCoeff b N_t w * p w t) S v -
      a_t * derivWithin (derivWithin (fun w ↦ p w t) S) S v = 0 := by
  let R : ℝ → ℝ := fun v ↦ derivWithin (fun s ↦ p v s) (Ioc 0 T) t +
    derivWithin (fun w ↦ driftCoeff b N_t w * p w t) (Icc a c) v -
    a_t * derivWithin (derivWithin (fun w ↦ p w t) (Icc a c)) (Icc a c) v
  have hs : ContDiffOn ℝ 1 (fun w ↦ p w t) (Icc a c) :=
    hp.comp (contDiff_id.prodMk (contDiff_const (c := t))).contDiffOn fun w hw ↦ ⟨hw, ht⟩
  have hdps : ContDiffOn ℝ 1 (derivWithin (fun w ↦ p w t) (Icc a c)) (Icc a c) :=
    hdp.comp (contDiff_id.prodMk (contDiff_const (c := t))).contDiffOn fun w hw ↦ ⟨hw, ht⟩
  have hdr : ContDiffOn ℝ 1 (fun w ↦ driftCoeff b N_t w * p w t) (Icc a c) :=
    ((funext (driftCoeff_def b N_t)) ▸ (contDiff_id.neg.add contDiff_const)).contDiffOn.mul hs
  have hpt := contDiffOn_slice_timeDeriv' (uniqueDiffOn_Icc hac) (uniqueDiffOn_Ioc 0 T) hp
  have hR_cont : ContinuousOn R (Icc a c) :=
    ((hpt.comp (continuous_id.prodMk continuous_const).continuousOn fun w hw ↦ ⟨hw, ht⟩).add
      (hdr.continuousOn_derivWithin (uniqueDiffOn_Icc hac) le_rfl)).sub
      (continuousOn_const.mul (hdps.continuousOn_derivWithin (uniqueDiffOn_Icc hac) le_rfl))
  have hR_eq : ∀ v ∈ S, derivWithin (fun s ↦ p v s) (Ioc 0 T) t +
      derivWithin (fun w ↦ driftCoeff b N_t w * p w t) S v -
      a_t * derivWithin (derivWithin (fun w ↦ p w t) S) S v = R v := by
    intro v hv
    have h1 : ∀ f : ℝ → ℝ, derivWithin f S v = derivWithin f (Icc a c) v :=
      fun f ↦ derivWithin_congr_set (hS_eq v hv)
    have h2 : derivWithin (derivWithin (fun w ↦ p w t) S) S v =
        derivWithin (derivWithin (fun w ↦ p w t) (Icc a c)) (Icc a c) v := by
      rw [h1]
      refine Filter.EventuallyEq.derivWithin_eq ?_ (h1 _)
      rw [EventuallyEq, eventually_nhdsWithin_iff]
      obtain ⟨U, hU_eq, hU_open, hvU⟩ :=
        eventually_nhds_iff.mp (Filter.eventuallyEqSet_iff.mp (hS_eq v hv))
      filter_upwards [hU_open.mem_nhds hvU] with w hwU hwIcc
      exact derivWithin_congr_set (hS_eq w ((hU_eq w hwU).2 hwIcc))
    dsimp [R]; rw [h1, h2]
  have hR0 := eq_zero_on_Icc_of_test_integral_zero hac hR_cont fun ψ hψ hsupp ↦ by
    rw [← htest ψ hψ hsupp]
    refine intervalIntegral_congr_ae_Ioo' hac.le ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    rw [hR_eq v (hIoo hv)]
  exact fun v hv ↦ (hR_eq v hv).trans (hR0 v (hS_sub hv))

/-! ### Converse of Theorem 1 -/

/-- Converse direction of Theorem 1 on `(0, T]` (`weak_formulation.tex`, lines 77–135):
any weak solution `u` on `(0, T]` whose space-time representative `p v t := h1Eval hV (u t) v`
has piecewise `C^{1,2}` regularity across `V_R`, left-sided differentiability at `V_F`, positive
`[0, T]` is a classical solution of Eq. (2.1) satisfying the left-boundary Neumann condition
`∂_v p(V_min, t) = 0`. -/
theorem classicalSolution_of_weakSolutionOnIoc {V_min V_R V_F T a₀ a₁ b : ℝ}
    (hVR : V_min < V_R) (hRF : V_R < V_F) (ha₀ : 0 < a₀) {p₀ : ℝ → ℝ}
    {u : ℝ → H1ZeroSpace V_min V_F}
    (hu : IsWeakSolutionOnIoc (hVR.trans hRF) V_R T a₀ a₁ b p₀ u)
    (hreg : PiecewiseSpaceTimeReg V_min V_R V_F T
      (fun v t ↦ h1Eval (hVR.trans hRF) (u t : H1Space V_min V_F) v))
    (hdiff_VF : ∀ t ∈ Icc 0 T,
      DifferentiableWithinAt ℝ
        (fun v ↦ h1Eval (hVR.trans hRF) (u t : H1Space V_min V_F) v) (Iic V_F) V_F)
    (hdenom : ∀ t ∈ Icc 0 T,
      0 < 1 + a₁ * boundarySlopeVF V_F
        (fun v s ↦ h1Eval (hVR.trans hRF) (u s : H1Space V_min V_F) v) t)
    (hN_cont : ContinuousOn
      (firingRate V_F a₀ a₁ (fun v s ↦ h1Eval (hVR.trans hRF) (u s : H1Space V_min V_F) v))
      (Icc 0 T)) :
    let p : ℝ → ℝ → ℝ := fun v t ↦ h1Eval (hVR.trans hRF) (u t : H1Space V_min V_F) v
    IsClassicalSolution V_min V_R V_F T a₀ a₁ b p₀ p ∧ SatisfiesLeftNeumann V_min V_R T p := by
  intro p
  have hV : V_min < V_F := hVR.trans hRF
  have hnontriv : ∀ s ∈ Ioc 0 T, ∃ r ∈ Ioc 0 T, r ≠ s := fun s hs ↦
    ⟨s / 2, ⟨half_pos hs.1, (half_le_self hs.1.le).trans hs.2⟩, by linarith [hs.1]⟩
  obtain ⟨_, hut_ae⟩ := contDiffOn_time_of_piecewiseReg_on hVR hRF (convex_Ioc 0 T)
    (uniqueDiffOn_Ioc 0 T) hnontriv hreg.contDiffOn_left hreg.contDiffOn_right
    hreg.contDiffOn_deriv_left hreg.contDiffOn_deriv_right (fun _ _ _ _ ↦ rfl)
  have hibp_zero : ∀ t ∈ Ioc 0 T, ∀ φ : H1Space V_min V_F,
      (∫ v in V_min..V_R, pdeResidualLeft V_min V_R V_F T a₀ a₁ b p t v * h1Eval hV φ v) +
      (∫ v in V_R..V_F, pdeResidualRight V_R V_F T a₀ a₁ b p t v * h1Eval hV φ v) +
      diffusionCoeff a₀ a₁ (firingRate V_F a₀ a₁ p t) * h1Eval hV φ V_R *
        (derivWithin (fun v ↦ p v t) (Iio V_R) V_R -
          derivWithin (fun v ↦ p v t) (Ioi V_R) V_R +
          derivWithin (fun v ↦ p v t) (Iic V_F) V_F) -
      diffusionCoeff a₀ a₁ (firingRate V_F a₀ a₁ p t) *
        derivWithin (fun v ↦ p v t) (Ico V_min V_R) V_min * h1Eval hV φ V_min = 0 := by
    intro t ht φ
    rw [← variationalForm_eq_piecewise_ibp hVR hRF hreg ht (fun _ _ ↦ rfl) (hut_ae t ht) φ]
    exact hu.variational_eq t ht φ
  -- Step 1: Test functions in V₁ = {φ ∈ H¹ : φ(V_R) = φ(V_min) = 0} isolate interior PDEs
  have hpdeL : ∀ t ∈ Ioc 0 T, ∀ v ∈ Ico V_min V_R,
      pdeResidualLeft V_min V_R V_F T a₀ a₁ b p t v = 0 := by
    intro t ht
    simp only [pdeResidualLeft_def]
    have hS_eq : ∀ v ∈ Ico V_min V_R, Ico V_min V_R =ᶠ[𝓝 v] Icc V_min V_R := fun v hv ↦ by
      rw [Filter.eventuallyEqSet_iff]
      filter_upwards [Iio_mem_nhds hv.2] with w hw
      exact ⟨fun h ↦ ⟨h.1, h.2.le⟩, fun h ↦ ⟨h.1, mem_Iio.mp hw⟩⟩
    refine subinterval_pde_zero_of_test hVR Ico_subset_Icc_self Ioo_subset_Ico_self hS_eq ht
      hreg.contDiffOn_left hreg.contDiffOn_deriv_left fun ψ hψ hsupp ↦ ?_
    let φ : H1Space V_min V_F := h1LiftOfSmoothProfile hVR hRF hψ
    have hψ_not_Ioo : ∀ v : ℝ, v ∉ Ioo V_min V_R → ψ v = 0 := fun v hv ↦
      Function.notMem_support.mp fun hs ↦ hv (hsupp (subset_tsupport ψ hs))
    have hφ_in_V1 : φ ∈ testSubspaceV1 hV V_R := by
      rw [mem_testSubspaceV1_iff,
        h1Eval_h1LiftOfSmoothProfile hVR hRF hψ ⟨hVR.le, hRF.le⟩,
        h1Eval_h1LiftOfSmoothProfile hVR hRF hψ (left_mem_Icc.2 hV.le)]
      exact ⟨hψ_not_Ioo V_R (fun h ↦ lt_irrefl V_R h.2),
        hψ_not_Ioo V_min (fun h ↦ lt_irrefl V_min h.1)⟩
    have hR_zero : (∫ v in V_R..V_F,
        pdeResidualRight V_R V_F T a₀ a₁ b p t v * h1Eval hV φ v) = 0 := by
      refine (intervalIntegral_congr_ae_Ioo' hRF.le (g := 0) ?_).trans
        intervalIntegral.integral_zero
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      rw [h1Eval_h1LiftOfSmoothProfile hVR hRF hψ ⟨hVR.le.trans hv.1.le, hv.2.le⟩,
        hψ_not_Ioo v (fun h ↦ not_lt.mpr hv.1.le h.2), mul_zero, Pi.zero_apply]
    have hL_eq : (∫ v in V_min..V_R,
        pdeResidualLeft V_min V_R V_F T a₀ a₁ b p t v * h1Eval hV φ v) =
        ∫ v in V_min..V_R, pdeResidualLeft V_min V_R V_F T a₀ a₁ b p t v * ψ v :=
      intervalIntegral.integral_congr fun v hv ↦ by
        rw [uIcc_of_le hVR.le] at hv
        rw [h1Eval_h1LiftOfSmoothProfile hVR hRF hψ ⟨hv.1, hv.2.trans hRF.le⟩]
    have h1 := hibp_zero t ht φ
    rw [hL_eq, hR_zero, (mem_testSubspaceV1_iff hV V_R φ).1 hφ_in_V1 |>.1,
      (mem_testSubspaceV1_iff hV V_R φ).1 hφ_in_V1 |>.2] at h1
    simp only [pdeResidualLeft_def] at h1
    linarith
  have hpdeR : ∀ t ∈ Ioc 0 T, ∀ v ∈ Ioc V_R V_F,
      pdeResidualRight V_R V_F T a₀ a₁ b p t v = 0 := by
    intro t ht
    simp only [pdeResidualRight_def]
    have hS_eq : ∀ v ∈ Ioc V_R V_F, Ioc V_R V_F =ᶠ[𝓝 v] Icc V_R V_F := fun v hv ↦ by
      rw [Filter.eventuallyEqSet_iff]
      filter_upwards [Ioi_mem_nhds hv.1] with w hw
      exact ⟨fun h ↦ ⟨h.1.le, h.2⟩, fun h ↦ ⟨mem_Ioi.mp hw, h.2⟩⟩
    refine subinterval_pde_zero_of_test hRF Ioc_subset_Icc_self Ioo_subset_Ioc_self hS_eq ht
      hreg.contDiffOn_right hreg.contDiffOn_deriv_right fun ψ hψ hsupp ↦ ?_
    let φ : H1Space V_min V_F := h1LiftOfSmoothProfile hVR hRF hψ
    have hψ_not_Ioo : ∀ v : ℝ, v ∉ Ioo V_R V_F → ψ v = 0 := fun v hv ↦
      Function.notMem_support.mp fun hs ↦ hv (hsupp (subset_tsupport ψ hs))
    have hφ_in_V1 : φ ∈ testSubspaceV1 hV V_R := by
      rw [mem_testSubspaceV1_iff,
        h1Eval_h1LiftOfSmoothProfile hVR hRF hψ ⟨hVR.le, hRF.le⟩,
        h1Eval_h1LiftOfSmoothProfile hVR hRF hψ (left_mem_Icc.2 hV.le)]
      exact ⟨hψ_not_Ioo V_R (fun h ↦ lt_irrefl V_R h.1),
        hψ_not_Ioo V_min (fun h ↦ not_lt.mpr hVR.le h.1)⟩
    have hL_zero : (∫ v in V_min..V_R,
        pdeResidualLeft V_min V_R V_F T a₀ a₁ b p t v * h1Eval hV φ v) = 0 := by
      refine (intervalIntegral_congr_ae_Ioo' hVR.le (g := 0) ?_).trans
        intervalIntegral.integral_zero
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      rw [h1Eval_h1LiftOfSmoothProfile hVR hRF hψ ⟨hv.1.le, hv.2.le.trans hRF.le⟩,
        hψ_not_Ioo v (fun h ↦ not_lt.mpr hv.2.le h.1), mul_zero, Pi.zero_apply]
    have hR_eq : (∫ v in V_R..V_F,
        pdeResidualRight V_R V_F T a₀ a₁ b p t v * h1Eval hV φ v) =
        ∫ v in V_R..V_F, pdeResidualRight V_R V_F T a₀ a₁ b p t v * ψ v :=
      intervalIntegral.integral_congr fun v hv ↦ by
        rw [uIcc_of_le hRF.le] at hv
        rw [h1Eval_h1LiftOfSmoothProfile hVR hRF hψ ⟨hVR.le.trans hv.1, hv.2⟩]
    have h1 := hibp_zero t ht φ
    rw [hL_zero, hR_eq, (mem_testSubspaceV1_iff hV V_R φ).1 hφ_in_V1 |>.1,
      (mem_testSubspaceV1_iff hV V_R φ).1 hφ_in_V1 |>.2] at h1
    simp only [pdeResidualRight_def] at h1
    linarith
  -- Reduced boundary identity for arbitrary φ ∈ H¹(V_min, V_F)
  have hbdry_zero : ∀ t ∈ Ioc 0 T, ∀ φ : H1Space V_min V_F,
      diffusionCoeff a₀ a₁ (firingRate V_F a₀ a₁ p t) * h1Eval hV φ V_R *
        (derivWithin (fun v ↦ p v t) (Iio V_R) V_R -
          derivWithin (fun v ↦ p v t) (Ioi V_R) V_R +
          derivWithin (fun v ↦ p v t) (Iic V_F) V_F) -
      diffusionCoeff a₀ a₁ (firingRate V_F a₀ a₁ p t) *
        derivWithin (fun v ↦ p v t) (Ico V_min V_R) V_min * h1Eval hV φ V_min = 0 := by
    intro t ht φ
    have hL0 : (∫ v in V_min..V_R,
        pdeResidualLeft V_min V_R V_F T a₀ a₁ b p t v * h1Eval hV φ v) = 0 := by
      refine (intervalIntegral_congr_ae_Ioo' hVR.le (g := 0) ?_).trans
        intervalIntegral.integral_zero
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      rw [hpdeL t ht v (Ioo_subset_Ico_self hv), zero_mul, Pi.zero_apply]
    have hR0 : (∫ v in V_R..V_F,
        pdeResidualRight V_R V_F T a₀ a₁ b p t v * h1Eval hV φ v) = 0 := by
      refine (intervalIntegral_congr_ae_Ioo' hRF.le (g := 0) ?_).trans
        intervalIntegral.integral_zero
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      rw [hpdeR t ht v (Ioo_subset_Ioc_self hv), zero_mul, Pi.zero_apply]
    have h1 := hibp_zero t ht φ
    rw [hL0, hR0] at h1
    linarith
  -- Step 2: Test function φ₂(v) = V_R - v in V₂ = {φ ∈ H¹ : φ(V_R) = 0} gives ∂_v p(V_min, t) = 0
  have hneu : SatisfiesLeftNeumann V_min V_R T p := by
    rw [satisfiesLeftNeumann_def]
    intro t ht
    let ψ₂ : ℝ → ℝ := fun v ↦ V_R - v
    have hψ₂ : ContDiff ℝ ∞ ψ₂ := contDiff_const.sub contDiff_id
    let φ₂ : H1Space V_min V_F := h1LiftOfSmoothProfile hVR hRF hψ₂
    have hφ₂_in_V2 : φ₂ ∈ testSubspaceV2 hV V_R := by
      rw [mem_testSubspaceV2_iff, h1Eval_h1LiftOfSmoothProfile hVR hRF hψ₂ ⟨hVR.le, hRF.le⟩]
      simp [ψ₂]
    have hφ₂_min : h1Eval hV φ₂ V_min = V_R - V_min :=
      h1Eval_h1LiftOfSmoothProfile hVR hRF hψ₂ (left_mem_Icc.2 hV.le)
    have h2 := hbdry_zero t ht φ₂
    rw [(mem_testSubspaceV2_iff hV V_R φ₂).1 hφ₂_in_V2, hφ₂_min] at h2
    have ha_pos : 0 < diffusionCoeff a₀ a₁ (firingRate V_F a₀ a₁ p t) :=
      (firingRate_def V_F a₀ a₁ p t) ▸
        diffusionCoeff_firingRateFromSlope_pos ha₀ (hdenom t (Ioc_subset_Icc_self ht))
    have hVR_ne : V_R - V_min ≠ 0 := (sub_pos.mpr hVR).ne'
    have hprod : diffusionCoeff a₀ a₁ (firingRate V_F a₀ a₁ p t) *
        derivWithin (fun v ↦ p v t) (Ico V_min V_R) V_min * (V_R - V_min) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h1 | hne
    · exact (mul_eq_zero.mp h1).resolve_left ha_pos.ne'
    · exact absurd hne hVR_ne
  -- Step 3: Test function φ₃(v) = v - V_min in V₃ = {φ ∈ H¹ : φ(V_min) = 0} gives flux jump at V_R
  have hjump : ∀ t ∈ Ioc 0 T,
      derivWithin (fun v ↦ p v t) (Iio V_R) V_R =
        derivWithin (fun v ↦ p v t) (Ioi V_R) V_R +
          firingRate V_F a₀ a₁ p t / diffusionCoeff a₀ a₁ (firingRate V_F a₀ a₁ p t) := by
    intro t ht
    let ψ₃ : ℝ → ℝ := fun v ↦ v - V_min
    have hψ₃ : ContDiff ℝ ∞ ψ₃ := contDiff_id.sub contDiff_const
    let φ₃ : H1Space V_min V_F := h1LiftOfSmoothProfile hVR hRF hψ₃
    have hφ₃_in_V3 : φ₃ ∈ testSubspaceV3 hV := by
      rw [mem_testSubspaceV3_iff, h1Eval_h1LiftOfSmoothProfile hVR hRF hψ₃ (left_mem_Icc.2 hV.le)]
      simp [ψ₃]
    have hφ₃_R : h1Eval hV φ₃ V_R = V_R - V_min :=
      h1Eval_h1LiftOfSmoothProfile hVR hRF hψ₃ ⟨hVR.le, hRF.le⟩
    have h3 := hbdry_zero t ht φ₃
    rw [(mem_testSubspaceV3_iff hV φ₃).1 hφ₃_in_V3, hφ₃_R] at h3
    have hden := hdenom t (Ioc_subset_Icc_self ht)
    have ha_pos : 0 < diffusionCoeff a₀ a₁ (firingRate V_F a₀ a₁ p t) :=
      (firingRate_def V_F a₀ a₁ p t) ▸ diffusionCoeff_firingRateFromSlope_pos ha₀ hden
    have hVR_ne : V_R - V_min ≠ 0 := (sub_pos.mpr hVR).ne'
    have hprod : diffusionCoeff a₀ a₁ (firingRate V_F a₀ a₁ p t) * (V_R - V_min) *
        (derivWithin (fun v ↦ p v t) (Iio V_R) V_R -
          derivWithin (fun v ↦ p v t) (Ioi V_R) V_R +
          derivWithin (fun v ↦ p v t) (Iic V_F) V_F) = 0 := by linarith
    have hsum : derivWithin (fun v ↦ p v t) (Iio V_R) V_R -
        derivWithin (fun v ↦ p v t) (Ioi V_R) V_R +
        derivWithin (fun v ↦ p v t) (Iic V_F) V_F = 0 :=
      (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero ha_pos.ne' hVR_ne)
    have hN_rel := (firingRate_eq_iff hden.ne').2 (firingRate_def V_F a₀ a₁ p t)
    have hdiv : firingRate V_F a₀ a₁ p t / diffusionCoeff a₀ a₁ (firingRate V_F a₀ a₁ p t) =
        -boundarySlopeVF V_F p t := (div_eq_iff ha_pos.ne').2 (by linarith [hN_rel])
    rw [hdiv, boundarySlopeVF_def]
    linarith
  refine ⟨⟨hdiff_VF, hdenom, hN_cont, hu.continuousOn_eval, hreg,
    fun t ht v hv ↦ (pdeResidualLeft_def V_min V_R V_F T a₀ a₁ b p t v) ▸ hpdeL t ht v hv,
    fun t ht v hv ↦ (pdeResidualRight_def V_R V_F T a₀ a₁ b p t v) ▸ hpdeR t ht v hv,
    fun t _ ↦ h1Eval_coe_left_eq_zero hV (u t),
    fun t _ ↦ h1Eval_coe_right_eq_zero hV (u t),
    hjump, hu.init⟩, hneu⟩

/-- Converse direction of Theorem 1 for `IsWeakSolution` on `[0, T]`: any weak solution
`u ∈ C^1([0, T]; H¹₀(V_min, V_F))` whose space-time representative `p` has piecewise `C^{1,2}`
regularity across `V_R`, left-sided differentiability at `V_F`, and continuous firing rate on
`[0, T]` yields a classical solution satisfying `SatisfiesLeftNeumann`. -/
theorem classicalSolution_of_weakSolution {V_min V_R V_F T a₀ a₁ b : ℝ}
    (hVR : V_min < V_R) (hRF : V_R < V_F) (ha₀ : 0 < a₀)
    {u₀ : H1ZeroSpace V_min V_F} {u : ℝ → H1ZeroSpace V_min V_F}
    (hu : IsWeakSolution (hVR.trans hRF) V_R T a₀ a₁ b u₀ u)
    (hreg : PiecewiseSpaceTimeReg V_min V_R V_F T
      (fun v t ↦ h1Eval (hVR.trans hRF) (u t : H1Space V_min V_F) v))
    (hdiff_VF : ∀ t ∈ Icc 0 T,
      DifferentiableWithinAt ℝ
        (fun v ↦ h1Eval (hVR.trans hRF) (u t : H1Space V_min V_F) v) (Iic V_F) V_F)
    (hN_cont : ContinuousOn
      (firingRate V_F a₀ a₁ (fun v s ↦ h1Eval (hVR.trans hRF) (u s : H1Space V_min V_F) v))
      (Icc 0 T)) :
    let p₀ : ℝ → ℝ := fun v ↦ h1Eval (hVR.trans hRF) (u₀ : H1Space V_min V_F) v
    let p : ℝ → ℝ → ℝ := fun v t ↦ h1Eval (hVR.trans hRF) (u t : H1Space V_min V_F) v
    IsClassicalSolution V_min V_R V_F T a₀ a₁ b p₀ p ∧ SatisfiesLeftNeumann V_min V_R T p := by
  intro p₀ p
  have hV : V_min < V_F := hVR.trans hRF
  have heval_cont : ContinuousOn
      (fun vt : ℝ × ℝ ↦ h1Eval hV (u vt.2 : H1Space V_min V_F) vt.1)
      (Icc V_min V_F ×ˢ Icc 0 T) := by
    have hrep_u : ContinuousOn
        (fun vt : ℝ × ℝ ↦ TauCeti.W1p.intervalRepresentativeL hV (u vt.2 : H1Space V_min V_F))
        (Icc V_min V_F ×ˢ Icc 0 T) :=
      ((TauCeti.W1p.intervalRepresentativeL hV).continuous.comp
        continuous_subtype_val).comp_continuousOn
        (hu.contDiffOn_time.continuousOn.comp continuous_snd.continuousOn fun _ hvt ↦ hvt.2)
    have hproj : Continuous (fun vt : ℝ × ℝ ↦ (⟨projIcc V_min V_F hV.le vt.1,
        (projIcc V_min V_F hV.le vt.1).2⟩ : Icc V_min V_F)) :=
      (continuous_projIcc (a := V_min) (b := V_F) (h := hV.le)).comp continuous_fst
    exact (continuous_eval.comp_continuousOn (hrep_u.prodMk hproj.continuousOn)).congr
      fun _ _ ↦ by simp [h1Eval_def]
  have hu_ioc : IsWeakSolutionOnIoc hV V_R T a₀ a₁ b p₀ u :=
    ⟨hu.contDiffOn_time.mono Ioc_subset_Icc_self, heval_cont, hu.differentiableWithinAt_V_F,
      fun t ht ↦ hu.pos_firing_denom t (Ioc_subset_Icc_self ht),
      fun t ht φ ↦ by
        have hder_eq : derivWithin u (Ioc 0 T) t = derivWithin u (Icc 0 T) t := by
          apply derivWithin_congr_set; rw [Filter.eventuallyEqSet_iff]
          filter_upwards [Ioi_mem_nhds ht.1] with s hs
          exact ⟨fun h ↦ Ioc_subset_Icc_self h, fun h ↦ ⟨mem_Ioi.mp hs, h.2⟩⟩
        have hvar := hu.variational_eq t ht φ
        rw [variationalForm_def] at hvar ⊢
        rw [hder_eq]
        exact hvar,
      fun v _ ↦ by simp [p₀, hu.init]⟩
  exact classicalSolution_of_weakSolutionOnIoc hVR hRF ha₀ hu_ioc hreg hdiff_VF
    (fun t ht ↦ (boundarySlopeVF_def V_F p t).symm ▸ hu.pos_firing_denom t ht) hN_cont

/-! ### Explicit Closed-Form Solution Witness (Joint Non-Vacuity) -/

private noncomputable def hermiteMode3 (v : ℝ) : ℝ :=
  (3 * v - v ^ 3) * Real.exp (-(v ^ 2) / 2)

private noncomputable def hermiteMode3Deriv (v : ℝ) : ℝ :=
  (v ^ 4 - 6 * v ^ 2 + 3) * Real.exp (-(v ^ 2) / 2)

private noncomputable def hermiteMode3Deriv2 (v : ℝ) : ℝ :=
  (-v ^ 5 + 10 * v ^ 3 - 15 * v) * Real.exp (-(v ^ 2) / 2)

private lemma hasDerivAt_hermiteMode3 (v : ℝ) :
    HasDerivAt hermiteMode3 (hermiteMode3Deriv v) v := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 3 * x - x ^ 3) (3 * 1 - 3 * v ^ (3 - 1) * 1) v :=
    ((hasDerivAt_id' v).const_mul 3).sub ((hasDerivAt_id' v).pow 3)
  have h2 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2) / 2) (-(2 * v ^ (2 - 1) * 1) / 2) v :=
    ((hasDerivAt_id' v).pow 2).neg.div_const 2
  have hexp := (Real.hasDerivAt_exp (-(v ^ 2) / 2)).comp v h2
  have hder : (3 * 1 - 3 * v ^ (3 - 1) * 1) * Real.exp (-(v ^ 2) / 2) +
      (3 * v - v ^ 3) * (Real.exp (-(v ^ 2) / 2) * (-(2 * v ^ (2 - 1) * 1) / 2)) =
      hermiteMode3Deriv v := by
    unfold hermiteMode3Deriv
    ring
  exact hder ▸ h1.mul hexp

private lemma hasDerivAt_hermiteMode3Deriv (v : ℝ) :
    HasDerivAt hermiteMode3Deriv (hermiteMode3Deriv2 v) v := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 4 - 6 * x ^ 2 + 3)
      (4 * v ^ (4 - 1) * 1 - 6 * (2 * v ^ (2 - 1) * 1)) v :=
    (((hasDerivAt_id' v).pow 4).sub (((hasDerivAt_id' v).pow 2).const_mul 6)).add_const 3
  have h2 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2) / 2) (-(2 * v ^ (2 - 1) * 1) / 2) v :=
    ((hasDerivAt_id' v).pow 2).neg.div_const 2
  have hexp := (Real.hasDerivAt_exp (-(v ^ 2) / 2)).comp v h2
  have hder : (4 * v ^ (4 - 1) * 1 - 6 * (2 * v ^ (2 - 1) * 1)) * Real.exp (-(v ^ 2) / 2) +
      (v ^ 4 - 6 * v ^ 2 + 3) * (Real.exp (-(v ^ 2) / 2) * (-(2 * v ^ (2 - 1) * 1) / 2)) =
      hermiteMode3Deriv2 v := by
    unfold hermiteMode3Deriv2
    ring
  exact hder ▸ h1.mul hexp

private lemma hermiteMode3_ode (v : ℝ) :
    hermiteMode3Deriv2 v + v * hermiteMode3Deriv v + 4 * hermiteMode3 v = 0 := by
  unfold hermiteMode3 hermiteMode3Deriv hermiteMode3Deriv2
  ring

private lemma hermiteMode3_neg_sqrt3 : hermiteMode3 (-Real.sqrt 3) = 0 := by
  unfold hermiteMode3
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcube : (-Real.sqrt 3) ^ 3 = -3 * Real.sqrt 3 := by
    calc (-Real.sqrt 3) ^ 3 = -(Real.sqrt 3 ^ 2 * Real.sqrt 3) := by ring
      _ = -3 * Real.sqrt 3 := by rw [hsq]; ring
  rw [hcube]
  ring

private lemma hermiteMode3_sqrt3 : hermiteMode3 (Real.sqrt 3) = 0 := by
  unfold hermiteMode3
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [hsq]
  rw [hcube]
  ring

private lemma hermiteMode3Deriv_neg_sqrt3 :
    hermiteMode3Deriv (-Real.sqrt 3) = -6 * Real.exp (-3 / 2) := by
  unfold hermiteMode3Deriv
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hneg2 : (-Real.sqrt 3) ^ 2 = 3 := by linear_combination hsq
  have hneg4 : (-Real.sqrt 3) ^ 4 = 9 := by
    calc (-Real.sqrt 3) ^ 4 = ((-Real.sqrt 3) ^ 2) ^ 2 := by ring
      _ = 9 := by rw [hneg2]; norm_num
  rw [hneg4, hneg2]
  ring

private lemma hermiteMode3Deriv_sqrt3 :
    hermiteMode3Deriv (Real.sqrt 3) = -6 * Real.exp (-3 / 2) := by
  unfold hermiteMode3Deriv
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 : Real.sqrt 3 ^ 4 = 9 := by
    calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 9 := by rw [hsq]; norm_num
  rw [h4, hsq]
  ring

private lemma contDiff_hermiteMode3 : ContDiff ℝ ∞ hermiteMode3 := by
  have hp : ContDiff ℝ ∞ (fun v : ℝ ↦ 3 * v - v ^ 3) :=
    (contDiff_const.mul contDiff_id).sub (contDiff_id.pow 3)
  have he : ContDiff ℝ ∞ (fun v : ℝ ↦ Real.exp (-(v ^ 2) / 2)) :=
    Real.contDiff_exp.comp ((contDiff_id.pow 2).neg.div_const 2)
  exact hp.mul he

private lemma contDiff_hermiteMode3Deriv : ContDiff ℝ ∞ hermiteMode3Deriv := by
  have hp : ContDiff ℝ ∞ (fun v : ℝ ↦ v ^ 4 - 6 * v ^ 2 + 3) :=
    ((contDiff_id.pow 4).sub (contDiff_const.mul (contDiff_id.pow 2))).add contDiff_const
  have he : ContDiff ℝ ∞ (fun v : ℝ ↦ Real.exp (-(v ^ 2) / 2)) :=
    Real.contDiff_exp.comp ((contDiff_id.pow 2).neg.div_const 2)
  exact hp.mul he

/-- Explicit closed-form space-time profile on `[-3, √3] × [0, 1]` for parameters
`V_min = -3`, `V_R = -√3`, `V_F = √3`, `T = 1`, `a₀ = 1`, `a₁ = 0`, `b = 0`:
`p(v, t) = 0` for `v < -√3` and `p(v, t) = exp(-3t) (3v - v³) exp(-v² / 2)` for `v ≥ -√3`. -/
def closedFormProfile (v t : ℝ) : ℝ :=
  if v < -Real.sqrt 3 then 0 else Real.exp (-3 * t) * hermiteMode3 v

/-- Canonical `H¹₀(-3, √3)` trajectory associated with `closedFormProfile`. -/
def closedFormTrajectory (t : ℝ) : H1ZeroSpace (-3) (Real.sqrt 3) :=
  have hV : (-3 : ℝ) < Real.sqrt 3 := by
    have : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    linarith
  h1ZeroLiftOfProfile hV (fun v ↦ closedFormProfile v t)

private lemma neg_three_lt_neg_sqrt3 : (-3 : ℝ) < -Real.sqrt 3 := by
  have h9 : (9 : ℝ) = 3 ^ 2 := by norm_num
  have hlt : Real.sqrt 3 < 3 := by
    calc Real.sqrt 3 < Real.sqrt 9 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 3 := by rw [h9, Real.sqrt_sq (by norm_num)]
  linarith

private lemma neg_sqrt3_lt_sqrt3 : -Real.sqrt 3 < Real.sqrt 3 := by
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  linarith

private lemma closedFormProfile_eq_zero_on_left {v t : ℝ} (hv : v ≤ -Real.sqrt 3) :
    closedFormProfile v t = 0 := by
  dsimp [closedFormProfile]
  split_ifs with hlt
  · rfl
  · obtain rfl : v = -Real.sqrt 3 := le_antisymm hv (not_lt.mp hlt)
    rw [hermiteMode3_neg_sqrt3, mul_zero]

private lemma closedFormProfile_eq_right {v t : ℝ} (hv : -Real.sqrt 3 ≤ v) :
    closedFormProfile v t = Real.exp (-3 * t) * hermiteMode3 v :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hv)

private lemma contDiff_closedFormRight :
    ContDiff ℝ ∞ (fun vt : ℝ × ℝ ↦ Real.exp (-3 * vt.2) * hermiteMode3 vt.1) :=
  (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)).mul
    (contDiff_hermiteMode3.comp contDiff_fst)

private lemma contDiff_closedFormRightDeriv :
    ContDiff ℝ ∞ (fun vt : ℝ × ℝ ↦ Real.exp (-3 * vt.2) * hermiteMode3Deriv vt.1) :=
  (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)).mul
    (contDiff_hermiteMode3Deriv.comp contDiff_fst)

private lemma closedForm_derivWithin_Icc_left {v t : ℝ} (hv : v ∈ Icc (-3) (-Real.sqrt 3)) :
    derivWithin (fun w ↦ closedFormProfile w t) (Icc (-3) (-Real.sqrt 3)) v = 0 := by
  have heq : EqOn (fun w ↦ closedFormProfile w t) (Function.const ℝ 0) (Icc (-3) (-Real.sqrt 3)) :=
    fun w hw ↦ closedFormProfile_eq_zero_on_left hw.2
  rw [derivWithin_congr heq (heq hv), derivWithin_const]
  rfl

private lemma closedForm_derivWithin_Icc_right {v t : ℝ}
    (hv : v ∈ Icc (-Real.sqrt 3) (Real.sqrt 3)) :
    derivWithin (fun w ↦ closedFormProfile w t) (Icc (-Real.sqrt 3) (Real.sqrt 3)) v =
      Real.exp (-3 * t) * hermiteMode3Deriv v := by
  have heq : EqOn (fun w ↦ closedFormProfile w t)
      (fun w ↦ Real.exp (-3 * t) * hermiteMode3 w) (Icc (-Real.sqrt 3) (Real.sqrt 3)) :=
    fun w hw ↦ closedFormProfile_eq_right hw.1
  rw [derivWithin_congr heq (heq hv)]
  exact ((hasDerivAt_hermiteMode3 v).const_mul _).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc neg_sqrt3_lt_sqrt3 v hv)

private lemma closedForm_boundarySlopeVF (t : ℝ) :
    boundarySlopeVF (Real.sqrt 3) closedFormProfile t =
      Real.exp (-3 * t) * (-6 * Real.exp (-3 / 2)) := by
  rw [boundarySlopeVF_def]
  have heq : EqOn (fun w ↦ closedFormProfile w t)
      (fun w ↦ Real.exp (-3 * t) * hermiteMode3 w) (Icc (-Real.sqrt 3) (Real.sqrt 3)) :=
    fun w hw ↦ closedFormProfile_eq_right hw.1
  have hcongr : (fun w ↦ closedFormProfile w t) =ᶠ[𝓝[Iic (Real.sqrt 3)] (Real.sqrt 3)]
      fun w ↦ Real.exp (-3 * t) * hermiteMode3 w := by
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Ioi_mem_nhds neg_sqrt3_lt_sqrt3] with w hw hwF
    exact heq ⟨(mem_Ioi.mp hw).le, hwF⟩
  rw [hcongr.derivWithin_eq (heq ⟨neg_sqrt3_lt_sqrt3.le, le_rfl⟩),
    ((hasDerivAt_hermiteMode3 (Real.sqrt 3)).const_mul _).hasDerivWithinAt.derivWithin
      (uniqueDiffWithinAt_Iic _),
    hermiteMode3Deriv_sqrt3]

/-- Verification that `closedFormProfile` is a genuine classical solution of Eq. (2.1) on
`[-3, √3] × [0, 1]` with `V_R = -√3`, `a₀ = 1`, `a₁ = 0`, `b = 0`. -/
theorem isClassicalSolution_closedFormProfile :
    IsClassicalSolution (-3) (-Real.sqrt 3) (Real.sqrt 3) 1 1 0 0
      (fun v ↦ closedFormProfile v 0) closedFormProfile := by
  have hspatial_cont : Continuous (fun v : ℝ ↦ if v < -Real.sqrt 3 then 0 else hermiteMode3 v) :=
    Continuous.if (fun v hv ↦ by
      change v ∈ frontier (Iio (-Real.sqrt 3)) at hv
      rw [frontier_Iio, mem_singleton_iff] at hv
      simp [hv, hermiteMode3_neg_sqrt3]) continuous_const contDiff_hermiteMode3.continuous
  have hcont_all : Continuous (Function.uncurry closedFormProfile) := by
    have heq : Function.uncurry closedFormProfile =
        fun vt : ℝ × ℝ ↦ (if vt.1 < -Real.sqrt 3 then 0 else hermiteMode3 vt.1) *
          Real.exp (-3 * vt.2) := by
      ext ⟨v, t⟩
      dsimp [Function.uncurry, closedFormProfile]
      split_ifs <;> ring
    rw [heq]
    exact (hspatial_cont.comp continuous_fst).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_snd))
  refine ⟨fun t _ ↦ ?_, fun t _ ↦ by simp, ?_, hcont_all.continuousOn,
    ⟨?_, ?_, ?_, ?_, fun t _ ↦ ?_, fun t _ ↦ ?_⟩,
    fun t ht v hv ↦ ?_, fun t ht v hv ↦ ?_,
    fun t _ ↦ closedFormProfile_eq_zero_on_left neg_three_lt_neg_sqrt3.le,
    fun t _ ↦ by
      rw [closedFormProfile_eq_right neg_sqrt3_lt_sqrt3.le, hermiteMode3_sqrt3, mul_zero],
    fun t _ ↦ ?_, fun _ _ ↦ rfl⟩
  · have heq : EqOn (fun w ↦ closedFormProfile w t)
        (fun w ↦ Real.exp (-3 * t) * hermiteMode3 w) (Icc (-Real.sqrt 3) (Real.sqrt 3)) :=
      fun w hw ↦ closedFormProfile_eq_right hw.1
    have hcongr : (fun w ↦ closedFormProfile w t) =ᶠ[𝓝[Iic (Real.sqrt 3)] (Real.sqrt 3)]
        fun w ↦ Real.exp (-3 * t) * hermiteMode3 w := by
      rw [EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [Ioi_mem_nhds neg_sqrt3_lt_sqrt3] with w hw hwF
      exact heq ⟨(mem_Ioi.mp hw).le, hwF⟩
    exact (hcongr.differentiableWithinAt_iff (heq ⟨neg_sqrt3_lt_sqrt3.le, le_rfl⟩)).2
      (((hasDerivAt_hermiteMode3 (Real.sqrt 3)).const_mul _).differentiableAt
        |>.differentiableWithinAt)
  · have hN_eq : firingRate (Real.sqrt 3) 1 0 closedFormProfile =
        fun t ↦ -(Real.exp (-3 * t) * (-6 * Real.exp (-3 / 2))) := funext fun t ↦ by
      simp only [firingRate_def, closedForm_boundarySlopeVF t, firingRateFromSlope_zero_a₁, one_mul]
    rw [hN_eq]
    exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).neg).continuousOn
  · exact (contDiff_const (c := (0 : ℝ))).contDiffOn.congr fun vt hvt ↦
      closedFormProfile_eq_zero_on_left hvt.1.2
  · exact (contDiff_closedFormRight.of_le (by simp)).contDiffOn.congr fun vt hvt ↦
      closedFormProfile_eq_right hvt.1.1
  · exact (contDiff_const (c := (0 : ℝ))).contDiffOn.congr fun vt hvt ↦
      closedForm_derivWithin_Icc_left hvt.1
  · exact (contDiff_closedFormRightDeriv.of_le (by simp)).contDiffOn.congr fun vt hvt ↦
      closedForm_derivWithin_Icc_right hvt.1
  · exact (contDiff_const (c := (0 : ℝ))).contDiffOn.congr fun v hv ↦
      closedFormProfile_eq_zero_on_left hv.2.le
  · exact ((contDiff_const.mul contDiff_hermiteMode3).of_le (by simp)).contDiffOn.congr
      fun v hv ↦ closedFormProfile_eq_right hv.1.le
  · have ht0 : derivWithin (fun s ↦ closedFormProfile v s) (Ioc 0 1) t = 0 := by
      have heq : EqOn (fun s ↦ closedFormProfile v s) (Function.const ℝ 0) (Ioc 0 1) :=
        fun s _ ↦ closedFormProfile_eq_zero_on_left hv.2.le
      rw [derivWithin_congr heq (heq ht), derivWithin_const]
      rfl
    have h1 : derivWithin (fun w ↦ driftCoeff 0
          (firingRate (Real.sqrt 3) 1 0 closedFormProfile t) w * closedFormProfile w t)
          (Ico (-3) (-Real.sqrt 3)) v = 0 := by
      have heq : EqOn (fun w ↦ driftCoeff 0
            (firingRate (Real.sqrt 3) 1 0 closedFormProfile t) w * closedFormProfile w t)
          (Function.const ℝ 0) (Ico (-3) (-Real.sqrt 3)) := fun w hw ↦ by
        dsimp only [Function.const_apply]
        rw [closedFormProfile_eq_zero_on_left hw.2.le, mul_zero]
      rw [derivWithin_congr heq (heq hv), derivWithin_const]
      rfl
    have h2 : derivWithin (derivWithin (fun w ↦ closedFormProfile w t)
          (Ico (-3) (-Real.sqrt 3))) (Ico (-3) (-Real.sqrt 3)) v = 0 := by
      have heq : EqOn (derivWithin (fun w ↦ closedFormProfile w t) (Ico (-3) (-Real.sqrt 3)))
          (Function.const ℝ 0) (Ico (-3) (-Real.sqrt 3)) := fun w hw ↦ by
        dsimp only [Function.const_apply]
        have hsub : EqOn (fun y ↦ closedFormProfile y t)
            (Function.const ℝ 0) (Ico (-3) (-Real.sqrt 3)) :=
          fun y hy ↦ closedFormProfile_eq_zero_on_left hy.2.le
        rw [derivWithin_congr hsub (hsub hw), derivWithin_const]
        rfl
      rw [derivWithin_congr heq (heq hv), derivWithin_const]
      rfl
    rw [ht0, h1, h2]
    ring
  · have ht_d : derivWithin (fun s ↦ closedFormProfile v s) (Ioc 0 1) t =
        -3 * Real.exp (-3 * t) * hermiteMode3 v := by
      have heq : EqOn (fun s ↦ closedFormProfile v s)
          (fun s ↦ Real.exp (-3 * s) * hermiteMode3 v) (Ioc 0 1) :=
        fun s _ ↦ closedFormProfile_eq_right hv.1.le
      have hd : HasDerivAt (fun s ↦ Real.exp (-3 * s) * hermiteMode3 v)
          (-3 * Real.exp (-3 * t) * hermiteMode3 v) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ -3 * s) (-3 * 1) t :=
          (hasDerivAt_id' t).const_mul (-3)
        have hcalc : Real.exp (-3 * t) * (-3 * 1) * hermiteMode3 v =
            -3 * Real.exp (-3 * t) * hermiteMode3 v := by ring
        exact hcalc ▸ ((Real.hasDerivAt_exp (-3 * t)).comp t hlin).mul_const (hermiteMode3 v)
      rw [derivWithin_congr heq (heq ht)]
      exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc 0 1 t ht)
    have h1 : derivWithin (fun w ↦ driftCoeff 0
          (firingRate (Real.sqrt 3) 1 0 closedFormProfile t) w * closedFormProfile w t)
          (Ioc (-Real.sqrt 3) (Real.sqrt 3)) v =
        Real.exp (-3 * t) * (-hermiteMode3 v - v * hermiteMode3Deriv v) := by
      have heq : EqOn (fun w ↦ driftCoeff 0
            (firingRate (Real.sqrt 3) 1 0 closedFormProfile t) w * closedFormProfile w t)
          (fun w ↦ (-w) * (Real.exp (-3 * t) * hermiteMode3 w))
          (Ioc (-Real.sqrt 3) (Real.sqrt 3)) := fun w hw ↦ by
        dsimp only
        rw [driftCoeff_zero_conn, closedFormProfile_eq_right hw.1.le]
      have hd : HasDerivAt (fun w ↦ (-w) * (Real.exp (-3 * t) * hermiteMode3 w))
          (Real.exp (-3 * t) * (-hermiteMode3 v - v * hermiteMode3Deriv v)) v := by
        have hcalc : (-1) * (Real.exp (-3 * t) * hermiteMode3 v) +
            (-v) * (Real.exp (-3 * t) * hermiteMode3Deriv v) =
            Real.exp (-3 * t) * (-hermiteMode3 v - v * hermiteMode3Deriv v) := by ring
        exact hcalc ▸ (hasDerivAt_id' v).neg.mul ((hasDerivAt_hermiteMode3 v).const_mul _)
      rw [derivWithin_congr heq (heq hv)]
      exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc _ _ v hv)
    have h2 : derivWithin (derivWithin (fun w ↦ closedFormProfile w t)
          (Ioc (-Real.sqrt 3) (Real.sqrt 3))) (Ioc (-Real.sqrt 3) (Real.sqrt 3)) v =
        Real.exp (-3 * t) * hermiteMode3Deriv2 v := by
      have heq : EqOn (derivWithin (fun w ↦ closedFormProfile w t)
            (Ioc (-Real.sqrt 3) (Real.sqrt 3)))
          (fun w ↦ Real.exp (-3 * t) * hermiteMode3Deriv w)
          (Ioc (-Real.sqrt 3) (Real.sqrt 3)) := fun w hw ↦ by
        dsimp only
        have hsub : EqOn (fun y ↦ closedFormProfile y t)
            (fun y ↦ Real.exp (-3 * t) * hermiteMode3 y)
            (Ioc (-Real.sqrt 3) (Real.sqrt 3)) :=
          fun y hy ↦ closedFormProfile_eq_right hy.1.le
        rw [derivWithin_congr hsub (hsub hw)]
        exact ((hasDerivAt_hermiteMode3 w).const_mul _).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Ioc _ _ w hw)
      have hd : HasDerivAt (fun w ↦ Real.exp (-3 * t) * hermiteMode3Deriv w)
          (Real.exp (-3 * t) * hermiteMode3Deriv2 v) v :=
        (hasDerivAt_hermiteMode3Deriv v).const_mul _
      rw [derivWithin_congr heq (heq hv)]
      exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc _ _ v hv)
    rw [ht_d, h1, h2, diffusionCoeff_zero_slope]
    linear_combination -Real.exp (-3 * t) * hermiteMode3_ode v
  · have hL :
        derivWithin (fun w ↦ closedFormProfile w t) (Iio (-Real.sqrt 3)) (-Real.sqrt 3) = 0 := by
      have heq : EqOn (fun w ↦ closedFormProfile w t) (Function.const ℝ 0) (Iio (-Real.sqrt 3)) :=
        fun w hw ↦ closedFormProfile_eq_zero_on_left hw.le
      rw [derivWithin_congr heq (closedFormProfile_eq_zero_on_left le_rfl), derivWithin_const]
      rfl
    have hR : derivWithin (fun w ↦ closedFormProfile w t) (Ioi (-Real.sqrt 3)) (-Real.sqrt 3) =
        Real.exp (-3 * t) * (-6 * Real.exp (-3 / 2)) := by
      have heq : EqOn (fun w ↦ closedFormProfile w t)
          (fun w ↦ Real.exp (-3 * t) * hermiteMode3 w) (Ioi (-Real.sqrt 3)) :=
        fun w hw ↦ closedFormProfile_eq_right hw.le
      have h0 : closedFormProfile (-Real.sqrt 3) t =
          Real.exp (-3 * t) * hermiteMode3 (-Real.sqrt 3) :=
        closedFormProfile_eq_right le_rfl
      rw [derivWithin_congr heq h0,
        ((hasDerivAt_hermiteMode3 (-Real.sqrt 3)).const_mul _).hasDerivWithinAt.derivWithin
          (uniqueDiffWithinAt_Ioi _),
        hermiteMode3Deriv_neg_sqrt3]
    rw [hL, hR, firingRate_def, closedForm_boundarySlopeVF t, firingRateFromSlope_zero_a₁,
      diffusionCoeff_zero_slope]
    ring

/-- Verification that `closedFormProfile` satisfies `∂_v p(-3, t) = 0` (`SatisfiesLeftNeumann`). -/
theorem satisfiesLeftNeumann_closedFormProfile :
    SatisfiesLeftNeumann (-3) (-Real.sqrt 3) 1 closedFormProfile := by
  rw [satisfiesLeftNeumann_def]
  intro t _
  have heq : EqOn (fun w ↦ closedFormProfile w t) (Function.const ℝ 0) (Ico (-3) (-Real.sqrt 3)) :=
    fun w hw ↦ closedFormProfile_eq_zero_on_left hw.2.le
  rw [derivWithin_congr heq (heq ⟨le_rfl, neg_three_lt_neg_sqrt3⟩), derivWithin_const]
  rfl

/-- Verification that `closedFormTrajectory` is a weak solution in `C^1([0, 1]; H¹₀(-3, √3))`. -/
theorem isWeakSolution_closedFormTrajectory :
    IsWeakSolution (by
      have : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
      linarith : (-3 : ℝ) < Real.sqrt 3)
      (-Real.sqrt 3) 1 1 0 0 (closedFormTrajectory 0) closedFormTrajectory := by
  obtain ⟨hu_c1, hu_eval, _⟩ := contDiffOn_h1ZeroLift_Icc
    neg_three_lt_neg_sqrt3 neg_sqrt3_lt_sqrt3 zero_lt_one
    (p := closedFormProfile)
    ((contDiff_const (c := (0 : ℝ))).contDiffOn.congr fun vt hvt ↦
      closedFormProfile_eq_zero_on_left hvt.1.2)
    ((contDiff_closedFormRight.of_le (by simp)).contDiffOn.congr fun vt hvt ↦
      closedFormProfile_eq_right hvt.1.1)
    ((contDiff_const (c := (0 : ℝ))).contDiffOn.congr fun vt hvt ↦
      closedForm_derivWithin_Icc_left hvt.1)
    ((contDiff_closedFormRightDeriv.of_le (by simp)).contDiffOn.congr fun vt hvt ↦
      closedForm_derivWithin_Icc_right hvt.1)
    (fun t _ ↦ closedFormProfile_eq_zero_on_left neg_three_lt_neg_sqrt3.le)
    (fun t _ ↦ by
      rw [closedFormProfile_eq_right neg_sqrt3_lt_sqrt3.le, hermiteMode3_sqrt3, mul_zero])
  exact weakSolution_of_classicalSolution neg_three_lt_neg_sqrt3 neg_sqrt3_lt_sqrt3 zero_lt_one
    hu_c1 hu_eval isClassicalSolution_closedFormProfile satisfiesLeftNeumann_closedFormProfile

/-- Joint non-vacuity of `IsClassicalSolution`, `SatisfiesLeftNeumann`, and `IsWeakSolution`
(Section 2 Definitions 1–2 and Theorem 1) with strictly positive firing rate `N(t) > 0` and
nonzero reset flux jump `∂_v p(V_R^-, t) ≠ ∂_v p(V_R^+, t)` across `t ∈ [0, 1]`. -/
theorem exists_classical_and_weak_solution_example :
    ∃ (V_min V_R V_F T a₀ a₁ b : ℝ) (hVR : V_min < V_R) (hRF : V_R < V_F)
      (p₀ : ℝ → ℝ) (p : ℝ → ℝ → ℝ) (u : ℝ → H1ZeroSpace V_min V_F),
      0 < T ∧ 0 < a₀ ∧ 0 ≤ a₁ ∧
      IsClassicalSolution V_min V_R V_F T a₀ a₁ b p₀ p ∧
      SatisfiesLeftNeumann V_min V_R T p ∧
      IsWeakSolution (hVR.trans hRF) V_R T a₀ a₁ b (u 0) u ∧
      (∀ t ∈ Icc 0 T, 0 < firingRate V_F a₀ a₁ p t) ∧
      (∀ t ∈ Ioc 0 T,
        derivWithin (fun v ↦ p v t) (Iio V_R) V_R ≠
          derivWithin (fun v ↦ p v t) (Ioi V_R) V_R) := by
  refine ⟨-3, -Real.sqrt 3, Real.sqrt 3, 1, 1, 0, 0,
    neg_three_lt_neg_sqrt3, neg_sqrt3_lt_sqrt3,
    fun v ↦ closedFormProfile v 0, closedFormProfile, closedFormTrajectory,
    zero_lt_one, zero_lt_one, le_rfl,
    isClassicalSolution_closedFormProfile,
    satisfiesLeftNeumann_closedFormProfile,
    isWeakSolution_closedFormTrajectory, ?_, ?_⟩
  · intro t _
    rw [firingRate_def, closedForm_boundarySlopeVF t, firingRateFromSlope_zero_a₁]
    have hexp1 : 0 < Real.exp (-3 * t) := Real.exp_pos _
    have hexp2 : 0 < Real.exp (-3 / 2) := Real.exp_pos _
    nlinarith
  · intro t ht
    have hjump := isClassicalSolution_closedFormProfile.deriv_jump_V_R t ht
    have hN_pos : 0 < firingRate (Real.sqrt 3) 1 0 closedFormProfile t := by
      rw [firingRate_def, closedForm_boundarySlopeVF t, firingRateFromSlope_zero_a₁]
      have hexp1 : 0 < Real.exp (-3 * t) := Real.exp_pos _
      have hexp2 : 0 < Real.exp (-3 / 2) := Real.exp_pos _
      nlinarith
    rw [hjump, diffusionCoeff_zero_slope, div_one]
    linarith

end Papers.arxiv_2305_00275

end
