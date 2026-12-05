module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Cai, Andrew He, Daniel Margolis,
   "DeepMartNet: A Martingale-Based Deep Neural Network Learning Method for Dirichlet BVPs and
   Eigenvalue Problems of Elliptic PDEs in \(\mathbb{R}\)\(^{d}\)", arXiv:2311.09456v2,
   https://arxiv.org/abs/2311.09456v2, DOI: https://doi.org/10.1137/24m1630773. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.EuclideanHarmonicExit
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2311_09456.Benchmarks
public import Papers.arxiv_2311_09456.BrownianMartingale
public import Papers.arxiv_2311_09456.DeepMartNet
public import Papers.arxiv_2311_09456.EllipticOperators

import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Probability.Process.StoppingApproximation

/-!
# Repaired Brownian Feynman--Kac Formula, Eq. (5.4) Erratum, and End-to-End Synthesis

This module formalizes the stopped Brownian Feynman--Kac representation, Section 5.1 eq. (5.4)
source-sign erratum counterexamples, Euclidean Fokker--Planck and `potentialShorthand` loss
bridges, and end-to-end DeepMartNet synthesis for `arXiv:2311.09456v2`
(`DeepMartDirichlet.tex`, Sections 3--5):

1. **Stopped bounded-horizon identity and repaired Feynman--Kac formula**:
   derives `integral_stopped_min_pbe_eq` on $\tau_D \wedge K$ via optional stopping
   (`integral_stoppedValue_eq_integral_zero_of_le_const`) and smooth compactly supported local
   extension (`ContDiffOn.exists_contDiff_eventuallyEq_on_isCompact`), then passes $K \to \infty$
   for $c < 0$ to obtain `repaired_pbe_feynman_kac` and instantiate it on `pbeCosineSolution d 2`
   (including $d = 100$).
2. **Section 5.1 eq. (5.4) source-sign erratum counterexamples**:
   defines `paperEq54ContinuumExpectation` and `paperEq54Estimator` with the source's `$+1/2$`
   source-integral sign and constructs unconditional counterexamples on canonical Wiener space
   `(piGluedWienerProcess (Fin d), piGluedWienerMeasure (Fin d))` and arbitrary discrete sample
   paths on the unit ball $B(0, 1)$ with $u(x) = 1 - \|x\|^2$, $c = -1$, and $g = 0$.
3. **Fokker--Planck Martingale loss, generator bridges, and end-to-end synthesis**:
   defines `fokkerPlanckMartLoss` on `EuclideanSpace ℝ (Fin d)` using the canonical Laplacian
   $\Delta W$, bridges `fokkerPlanckExpandedOp`, `deepMartBVPMartLoss`, and `deepMartEigMartLoss`
   to `ellipticGenerator`, and establishes `intended_domain_deepmartnet_synthesis` linking the
   elliptic operator, Green/Robin weak identity, Feynman--Kac representation, and Brownian
   `Martingale` property on the intended domain.

## Main declarations

* `Papers.arxiv_2311_09456.integral_stopped_min_pbe_eq`,
  `Papers.arxiv_2311_09456.repaired_pbe_feynman_kac`,
  `Papers.arxiv_2311_09456.repaired_pbe_feynman_kac_pbeCosineSolution`,
  `Papers.arxiv_2311_09456.repaired_pbe_feynman_kac_pbeCosineSolution_d100`.
* `Papers.arxiv_2311_09456.paperEq54ContinuumExpectation`,
  `Papers.arxiv_2311_09456.paperEq54Estimator`,
  `Papers.arxiv_2311_09456.erratum_eq54_continuum_sign_counterexample`,
  `Papers.arxiv_2311_09456.erratum_eq54_discrete_mc_sign_counterexample`.
* `Papers.arxiv_2311_09456.ellipticGenerator_fokkerPlanck_eq`,
  `Papers.arxiv_2311_09456.ellipticGenerator_fokkerPlanckGroundState_eq`,
  `Papers.arxiv_2311_09456.fokkerPlanckMartLoss`,
  `Papers.arxiv_2311_09456.fokkerPlanckMartLoss_eq_ellipticGenerator_of_eig`,
  `Papers.arxiv_2311_09456.deepMartBVPMartLoss_potentialShorthand_eq_ellipticGenerator`,
  `Papers.arxiv_2311_09456.deepMartEigMartLoss_potentialShorthand_eq_ellipticGenerator`,
  `Papers.arxiv_2311_09456.martingale_discountedBrownianDynkinProcess_pbeCosineSolution`,
  `Papers.arxiv_2311_09456.intended_domain_deepmartnet_synthesis`.

## Source correspondence

Corresponds to `DeepMartDirichlet.tex` (`arXiv:2311.09456v2`):
* Section 4, eqs. (4.16) & (4.19):
  `deepMartBVPMartLoss_potentialShorthand_eq_ellipticGenerator`,
  `deepMartEigMartLoss_potentialShorthand_eq_ellipticGenerator`.
* Section 5.1, eq. (5.4) (source sign erratum) and repaired Feynman--Kac representation:
  `repaired_pbe_feynman_kac`, `paperEq54ContinuumExpectation`, `paperEq54Estimator`,
  `erratum_eq54_continuum_sign_counterexample`, `erratum_eq54_discrete_mc_sign_counterexample`.
* Section 5.1, eqs. (5.5)--(5.7): `repaired_pbe_feynman_kac_pbeCosineSolution`,
  `repaired_pbe_feynman_kac_pbeCosineSolution_d100`.
* Section 5.2.2, `\label{FokkerPlanck}` and Sections 3--5 integration:
  `ellipticGenerator_fokkerPlanck_eq`, `fokkerPlanckMartLoss`,
  `fokkerPlanckMartLoss_eq_ellipticGenerator_of_eig`,
  `intended_domain_deepmartnet_synthesis`.

## Formalization Notes

* Section 5.1, eq. (5.4) (`DeepMartDirichlet.tex`, line 878, `arXiv:2311.09456v2`): states the
  Monte Carlo Feynman--Kac approximation for $\Delta u + c u = f$ with a `$+1/2$` sign on the
  source sum $\sum f(B_{t_i}^{(j)}) e^{c t_i / 2} \Delta t$. Since $\mathcal{L} = \frac{1}{2}\Delta$
  gives $\mathcal{L} u + \frac{c}{2} u = \frac{1}{2} f$, Itô's formula on $e^{c t / 2} u(B_t)$
  yields the opposite sign `$-1/2$`. The discrepancy is proved unconditionally at both the
  continuum and discrete Monte Carlo levels in `erratum_eq54_continuum_sign_counterexample` and
  `erratum_eq54_discrete_mc_sign_counterexample`, with the repaired formula proved in
  `repaired_pbe_feynman_kac`.
-/

@[expose] public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian _root_.MeasureTheory Metric
  PaperLib.MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2311_09456

/-! ### 2. Stopped Bounded-Horizon Identity and Repaired PBE Feynman--Kac Formula -/

section StoppedBoundedHorizon

private lemma tendsto_gaussianReal_Icc_atTop (a b : ℝ) :
    Tendsto (fun n : ℕ ↦ gaussianReal 0 ((n : ℝ≥0) + 1) (Icc a b)) atTop (𝓝 0) := by
  rcases lt_or_ge b a with hba | hab
  · simp [Icc_eq_empty_of_lt hba]
  let R : ℝ := max |a| |b|
  have hR_nonneg : 0 ≤ R := (abs_nonneg a).trans (le_max_left _ _)
  have hsub (n : ℕ) :
      gaussianReal 0 ((n : ℝ≥0) + 1) (Icc a b) ≤
        gaussianReal 0 1 (Icc (-R / Real.sqrt ((n : ℝ) + 1)) (R / Real.sqrt ((n : ℝ) + 1))) := by
    have hsqrt : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hmap : (gaussianReal 0 ((n : ℝ≥0) + 1)).map
        (fun x : ℝ ↦ (Real.sqrt ((n : ℝ) + 1))⁻¹ * x) = gaussianReal 0 1 := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · ring
      · apply Subtype.ext
        change ((Real.sqrt ((n : ℝ) + 1))⁻¹) ^ 2 * (((n : ℝ≥0) + 1 : ℝ≥0) : ℝ) = 1
        push_cast
        rw [inv_pow, Real.sq_sqrt (by positivity)]
        exact inv_mul_cancel₀ (by positivity)
    rw [← hmap, Measure.map_apply (measurable_const_mul _) measurableSet_Icc]
    refine measure_mono fun x hx ↦ ?_
    simp only [mem_Icc, mem_preimage] at hx ⊢
    have hxa : -R ≤ x := (neg_le_neg (le_max_left |a| |b|)).trans ((neg_abs_le a).trans hx.1)
    have hxb : x ≤ R := hx.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))
    constructor
    · rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hxa (inv_nonneg.mpr hsqrt.le)
    · rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hxb (inv_nonneg.mpr hsqrt.le)
  have hanti : Antitone (fun n : ℕ ↦
      Icc (-R / Real.sqrt ((n : ℝ) + 1)) (R / Real.sqrt ((n : ℝ) + 1))) := by
    intro m n hmn x hx
    have hle : R / Real.sqrt ((n : ℝ) + 1) ≤ R / Real.sqrt ((m : ℝ) + 1) :=
      div_le_div_of_nonneg_left hR_nonneg (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hmn 1))
    simp only [mem_Icc, neg_div] at hx ⊢
    exact ⟨by linarith, by linarith⟩
  have hlim_zero : Tendsto (fun n : ℕ ↦ R / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.div_atTop hsq
  have hinter : (⋂ n : ℕ,
      Icc (-R / Real.sqrt ((n : ℝ) + 1)) (R / Real.sqrt ((n : ℝ) + 1))) = {0} := by
    ext x
    simp only [mem_iInter, mem_Icc, neg_div, mem_singleton_iff]
    constructor
    · intro hx
      have h1 : x ≤ 0 := ge_of_tendsto hlim_zero (Eventually.of_forall fun n ↦ (hx n).2)
      have h2 : 0 ≤ x := le_of_tendsto (by simpa using hlim_zero.neg)
        (Eventually.of_forall fun n ↦ (hx n).1)
      linarith
    · rintro rfl
      intro n
      have hnn : 0 ≤ R / Real.sqrt ((n : ℝ) + 1) := div_nonneg hR_nonneg (Real.sqrt_nonneg _)
      exact ⟨neg_nonpos.mpr hnn, hnn⟩
  have ht := tendsto_measure_iInter_atTop (μ := gaussianReal 0 1)
    (fun _ ↦ measurableSet_Icc.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have h0 : gaussianReal 0 1 ({0} : Set ℝ) = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact measure_singleton 0
  rw [hinter, h0] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ bot_le) hsub

private lemma ae_firstExitTime_lt_top_of_coord {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hd : 1 ≤ d) (z : EuclideanSpace ℝ (Fin d))
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : Bornology.IsBounded U) :
    ∀ᵐ ω ∂P, firstExitTime (euclideanDisplacedProcess z W) U ω < ⊤ := by
  have := hW.isProbabilityMeasure
  let i₀ : Fin d := ⟨0, hd⟩
  obtain ⟨R, hRU⟩ := hU.subset_closedBall 0
  rw [ae_iff]
  have hle_n (n : ℕ) :
      P {ω | ¬ firstExitTime (euclideanDisplacedProcess z W) U ω < ⊤} ≤
        gaussianReal 0 ((n : ℝ≥0) + 1) (Icc (-R - z i₀) (R - z i₀)) := by
    let tn : ℝ≥0 := (n : ℝ≥0) + 1
    have hsub : {ω | ¬ firstExitTime (euclideanDisplacedProcess z W) U ω < ⊤} ⊆
        W i₀ tn ⁻¹' Icc (-R - z i₀) (R - z i₀) := by
      intro ω hω
      have hmem : euclideanDisplacedProcess z W tn ω ∈ U := by
        by_contra hnot
        exact hω ((firstExitTime_le_of_notMem hnot).trans_lt (WithTop.coe_lt_top tn))
      have hnorm : ‖euclideanDisplacedProcess z W tn ω‖ ≤ R := by simpa using hRU hmem
      have hcoord : |z i₀ + W i₀ tn ω| ≤ R := by
        simpa [Real.norm_eq_abs, euclideanDisplacedProcess_apply] using
          (PiLp.norm_apply_le (euclideanDisplacedProcess z W tn ω) i₀).trans hnorm
      rw [abs_le] at hcoord
      exact ⟨by linarith, by linarith⟩
    have hlaw := (hW.2.1 i₀).hasLaw_eval tn
    calc P {ω | ¬ firstExitTime (euclideanDisplacedProcess z W) U ω < ⊤}
        ≤ P (W i₀ tn ⁻¹' Icc (-R - z i₀) (R - z i₀)) := measure_mono hsub
      _ = gaussianReal 0 tn (Icc (-R - z i₀) (R - z i₀)) := by
          rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Icc, hlaw.map_eq]
  exact le_antisymm
    (ge_of_tendsto (tendsto_gaussianReal_Icc_atTop (-R - z i₀) (R - z i₀))
      (Eventually.of_forall hle_n)) zero_le

private lemma ae_euclideanDisplacedProcess_zero_eq {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P, euclideanDisplacedProcess x₀ W 0 ω = x₀ :=
  (ae_all_iff.mpr fun i ↦ (hW.2.1 i).eval_zero_ae_eq_zero).mono fun _ h ↦
    euclideanDisplacedProcess_zero_of_eq_zero x₀ h

private lemma stopped_min_pbe_aux {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hW_cont : ∀ i ω, Continuous (W i · ω))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ D) (c : ℝ)
    {u f g : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    (hpde : ∀ x ∈ D, Δ u x + c * u x = f x) (hbc : ∀ x ∈ frontier D, u x = g x) (K : ℝ≥0) :
    let X := euclideanDisplacedProcess x₀ W
    let τ := firstExitTime X D
    let τK : Ω → ℝ≥0 := fun ω ↦ (min (τ ω) (K : WithTop ℝ≥0)).untopD 0
    let F : Ω → ℝ := fun ω ↦
      (if τ ω ≤ (K : WithTop ℝ≥0) then g (X (τK ω) ω) else u (X K ω)) *
          Real.exp (c * (τK ω : ℝ) / 2) -
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(τK ω : ℝ), f (X s.toNNReal ω) * Real.exp (c * s / 2)
    AEStronglyMeasurable F P ∧ Integrable F P ∧ u x₀ = ∫ ω, F ω ∂P := by
  have := hW.isProbabilityMeasure
  let X := euclideanDisplacedProcess x₀ W; let τ := firstExitTime X D
  let S : Ω → WithTop ℝ≥0 := fun ω ↦ min (τ ω) (K : WithTop ℝ≥0)
  let τK : Ω → ℝ≥0 := fun ω ↦ (S ω).untopD 0
  let F : Ω → ℝ := fun ω ↦
    (if τ ω ≤ (K : WithTop ℝ≥0) then g (X (τK ω) ω) else u (X K ω)) *
        Real.exp (c * (τK ω : ℝ) / 2) -
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(τK ω : ℝ), f (X s.toNNReal ω) * Real.exp (c * s / 2)
  obtain ⟨uC, huC_cd, huC_cs, _, _, huC_eq⟩ := (hu.contDiffOn : ContDiffOn ℝ 2 u univ
    ).exists_contDiff_eventuallyEq_on_isCompact hD_bdd.isCompact_closure isOpen_univ (subset_univ _)
  have huC_val : ∀ x ∈ closure D, uC x = u x := fun x hx ↦ (huC_eq x hx).eq_of_nhds
  have huC_lap : ∀ x ∈ closure D, Δ uC x = Δ u x := fun x hx ↦
    (InnerProductSpace.laplacian_congr_nhds (huC_eq x hx)).eq_of_nhds
  have hX_cont : ∀ ω, Continuous (X · ω) :=
    fun ω ↦ continuous_euclideanDisplacedProcess x₀ fun i ↦ hW_cont i ω
  have hX_adp : Adapted ℱ X := adapted_euclideanDisplacedProcess x₀ fun i ↦ hW.2.2.1 i
  let MC := discountedBrownianDynkinProcess c uC X
  have hMC := martingale_discountedBrownianDynkinProcess hW hW_cont x₀ c huC_cd huC_cs
  have hMC_cont : ∀ ω, Continuous (MC · ω) :=
    fun ω ↦ continuous_discountedBrownianDynkinProcess c huC_cd (hX_cont ω)
  have hS_st : IsStoppingTime ℱ S :=
    (hX_adp.isStoppingTime_firstExitTime hX_cont hD_open).min (isStoppingTime_const ℱ K)
  have hS_le : ∀ ω, S ω ≤ (K : WithTop ℝ≥0) := fun _ ↦ min_le_right _ _
  have hstop := integral_stoppedValue_eq_integral_zero_of_le_const hMC
    (fun ω t ↦ (hMC_cont ω).continuousWithinAt) hS_st hS_le
  simp only [discountedBrownianDynkinProcess_zero, integral_zero] at hstop
  have hSV_meas : Measurable (stoppedValue MC S) :=
    (measurable_stoppedValue
      ((stronglyAdapted_discountedBrownianDynkinProcess c huC_cd hX_adp hX_cont
        ).isStronglyProgressive_of_continuous hMC_cont) hS_st).mono hS_st.measurableSpace_le le_rfl
  obtain ⟨CC, _, hCC⟩ := huC_cs.exists_bound_iteratedFDeriv_of_contDiff huC_cd
  have hb0' : ∀ x, |uC x| ≤ CC := fun x ↦ by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hCC 0 (Nat.zero_le 2) x
  have hΔ' : ∀ x, |Δ uC x| ≤ (d : ℝ) * CC :=
    laplacian_abs_le_of_iteratedFDeriv_le uC fun x ↦ hCC 2 le_rfl x
  let EmaxK : ℝ := max 1 (Real.exp (c * (K : ℝ) / 2))
  have hEmaxK_bd : ∀ s ∈ Icc (0 : ℝ) (K : ℝ), Real.exp (c * s / 2) ≤ EmaxK := fun s hs ↦ by
    rcases le_total c 0 with hc | hc
    · exact (Real.exp_le_one_iff.mpr (by nlinarith [hs.1])).trans (le_max_left _ _)
    · exact (Real.exp_le_exp.mpr (by nlinarith [hs.2])).trans (le_max_right _ _)
  have hSV_int : Integrable (stoppedValue MC S) P := by
    refine Integrable.of_bound hSV_meas.aestronglyMeasurable
      (EmaxK * CC + CC + (K : ℝ) * (EmaxK * ((|c| / 2) * CC + (1 / 2 : ℝ) * ((d : ℝ) * CC))))
      (Eventually.of_forall fun ω ↦ ?_)
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp
      ((hS_le ω).trans_lt (WithTop.coe_lt_top K)).ne
    have hrS : S ω = r := hr.symm
    have hrK : (r : ℝ) ≤ (K : ℝ) := NNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp (hr ▸ hS_le ω))
    have hst_r : stoppedValue MC S ω = MC r ω := by
      dsimp only [stoppedValue, WithTop.untopA]; rw [hrS, WithTop.untopD_coe]
    rw [hst_r, Real.norm_eq_abs]; dsimp only [MC]; rw [discountedBrownianDynkinProcess_apply]
    have ht1 : |Real.exp (c * (r : ℝ) / 2) * uC (X r ω)| ≤ EmaxK * CC := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hEmaxK_bd r ⟨NNReal.coe_nonneg r, hrK⟩) (hb0' _) (abs_nonneg _)
        (by positivity)
    have ht3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (r : ℝ))
      (C := EmaxK * ((|c| / 2) * CC + (1 / 2 : ℝ) * ((d : ℝ) * CC)))
      (f := fun s ↦ Real.exp (c * s / 2) *
        ((c / 2) * uC (X s.toNNReal ω) + (1 / 2 : ℝ) * Δ uC (X s.toNNReal ω))) fun s hs ↦ by
        rw [Set.uIoc_of_le (NNReal.coe_nonneg r)] at hs
        rw [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
        have hgb : |(c / 2) * uC (X s.toNNReal ω) + (1 / 2 : ℝ) * Δ uC (X s.toNNReal ω)| ≤
            (|c| / 2) * CC + (1 / 2 : ℝ) * ((d : ℝ) * CC) := (abs_add_le _ _).trans (add_le_add
          (by rw [abs_mul, abs_div, abs_two]
              exact mul_le_mul_of_nonneg_left (hb0' _) (by positivity))
          (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
              exact mul_le_mul_of_nonneg_left (hΔ' _) (by positivity)))
        exact mul_le_mul (hEmaxK_bd s ⟨hs.1.le, hs.2.trans hrK⟩) hgb (abs_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (NNReal.coe_nonneg r)] at ht3
    have hmul_le : EmaxK * ((|c| / 2) * CC + (1 / 2 : ℝ) * ((d : ℝ) * CC)) * (r : ℝ) ≤
        (K : ℝ) * (EmaxK * ((|c| / 2) * CC + (1 / 2 : ℝ) * ((d : ℝ) * CC))) := by
      rw [mul_comm _ (r : ℝ)]; exact mul_le_mul_of_nonneg_right hrK (by positivity)
    linarith [(abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add ht1 (hb0' (X 0 ω)))) ht3)]
  have hae_eq : stoppedValue MC S =ᵐ[P] fun ω ↦ F ω - u x₀ := by
    filter_upwards [ae_euclideanDisplacedProcess_zero_eq hW x₀] with ω hω0
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp
      ((hS_le ω).trans_lt (WithTop.coe_lt_top K)).ne
    have hrS : S ω = r := hr.symm
    have hr_τK : τK ω = r := by dsimp only [τK]; rw [hrS, WithTop.untopD_coe]
    have hr_le_τ : (r : WithTop ℝ≥0) ≤ τ ω := hr ▸ min_le_left _ _
    have hX0 : X 0 ω = x₀ := hω0
    have hx₀_cl : X 0 ω ∈ closure D := by rw [hX0]; exact subset_closure hx₀
    have hXr_cl : X r ω ∈ closure D :=
      mem_closure_of_le_firstExitTime (hX_cont ω) hx₀_cl hr_le_τ
    have hbdry : uC (X r ω) = if τ ω ≤ (K : WithTop ℝ≥0) then g (X (τK ω) ω) else u (X K ω) := by
      rw [huC_val _ hXr_cl]
      split_ifs with hτK
      · have hx₀' : X 0 ω ∈ D := by rw [hX0]; exact hx₀
        have hfr : X ((τ ω).untopD 0) ω ∈ frontier D :=
          mem_frontier_of_firstExitTime_lt_top hD_open (hX_cont ω) hx₀'
            (hτK.trans_lt (WithTop.coe_lt_top K))
        have huntop : (τ ω).untopD 0 = τK ω := by dsimp only [τK, S]; rw [min_eq_left hτK]
        rw [huntop] at hfr
        rw [← hr_τK, hbc _ hfr]
      · have hrK : r = K := WithTop.coe_injective (hr.trans (min_eq_right (le_of_not_ge hτK)))
        rw [hrK]
    have hint_eq : ∫ s in (0 : ℝ)..(r : ℝ), Real.exp (c * s / 2) *
          ((c / 2) * uC (X s.toNNReal ω) + (1 / 2 : ℝ) * Δ uC (X s.toNNReal ω)) =
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(r : ℝ), f (X s.toNNReal ω) * Real.exp (c * s / 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      have hae_r : ∀ᵐ s : ℝ ∂(volume : Measure ℝ), s ≠ (r : ℝ) := ae_iff.mpr (by simp)
      filter_upwards [hae_r] with s hs hmem
      rw [Set.uIoc_of_le (NNReal.coe_nonneg r)] at hmem
      have hs_nn : s.toNNReal < r := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s hmem.1.le]
        exact lt_of_le_of_ne hmem.2 hs
      have hx_in : X s.toNNReal ω ∈ D :=
        mem_of_lt_firstExitTime ((WithTop.coe_lt_coe.mpr hs_nn).trans_le hr_le_τ)
      rw [huC_val _ (subset_closure hx_in), huC_lap _ (subset_closure hx_in),
        show (c / 2) * u (X s.toNNReal ω) + (1 / 2 : ℝ) * Δ u (X s.toNNReal ω) =
          (1 / 2 : ℝ) * (Δ u (X s.toNNReal ω) + c * u (X s.toNNReal ω)) by ring,
        hpde _ hx_in]; ring
    have hst_r : stoppedValue MC S ω = MC r ω := by
      dsimp only [stoppedValue, WithTop.untopA]; rw [hrS, WithTop.untopD_coe]
    dsimp only [F]
    rw [hst_r]; dsimp only [MC]; rw [discountedBrownianDynkinProcess_apply, hX0,
      huC_val x₀ (subset_closure hx₀), hbdry, hint_eq, hr_τK, mul_comm (Real.exp _)]
    ring
  have hF_ae : F =ᵐ[P] fun ω ↦ stoppedValue MC S ω + u x₀ := hae_eq.mono fun ω h ↦ by linarith
  have hF_int : Integrable F P := (hSV_int.add (integrable_const (u x₀))).congr hF_ae.symm
  refine ⟨hF_int.aestronglyMeasurable, hF_int, ?_⟩
  rw [integral_congr_ae hF_ae, integral_add hSV_int (integrable_const (u x₀)), hstop, zero_add,
    integral_const, smul_eq_mul, probReal_univ, one_mul]

/-- **Stopped bounded-horizon Feynman--Kac identity** on $\tau_D \wedge K$ ($K \ge 0$): for a
bounded open domain $D$, $x_0 \in D$, $u \in C^2(\mathbb{R}^d)$ solving $\Delta u + c u = f$ in $D$
and $u = g$ on $\partial D$, and `IsFilteredIndepPreBrownian ℱ W P` with continuous paths,
$u(x_0)$ equals the expected stopped payoff on $\tau_D \wedge K$. -/
theorem integral_stopped_min_pbe_eq {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hW_cont : ∀ i ω, Continuous (W i · ω))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ D) (c : ℝ)
    {u f g : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    (hpde : ∀ x ∈ D, Δ u x + c * u x = f x) (hbc : ∀ x ∈ frontier D, u x = g x) (K : ℝ≥0) :
    let X := euclideanDisplacedProcess x₀ W
    let τ := firstExitTime X D
    let τK : Ω → ℝ≥0 := fun ω ↦ (min (τ ω) (K : WithTop ℝ≥0)).untopD 0
    u x₀ = ∫ ω, ((if τ ω ≤ (K : WithTop ℝ≥0) then g (X (τK ω) ω) else u (X K ω)) *
        Real.exp (c * (τK ω : ℝ) / 2) -
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(τK ω : ℝ), f (X s.toNNReal ω) * Real.exp (c * s / 2)) ∂P :=
  (stopped_min_pbe_aux hW hW_cont hD_open hD_bdd hx₀ c hu hpde hbc K).2.2

/-- **Repaired linear Poisson--Boltzmann Feynman--Kac formula**: for $d \ge 1$, bounded open
$D \subset \mathbb{R}^d$, $x_0 \in D$, $c < 0$, and $u \in C^2(\mathbb{R}^d)$ solving
$\Delta u + c u = f$ on $D$ with $u = g$ on $\partial D$,
$$u(x_0) = \mathbb{E}\Bigl[g(X_{\tau_D}) e^{c \tau_D / 2} - \frac{1}{2} \int_0^{\tau_D}
f(X_s) e^{c s / 2}\,\mathrm{d}s\Bigr].$$ -/
theorem repaired_pbe_feynman_kac {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hW_cont : ∀ i ω, Continuous (W i · ω))
    (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ D) {c : ℝ} (hc : c < 0)
    {u f g : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    (hpde : ∀ x ∈ D, Δ u x + c * u x = f x) (hbc : ∀ x ∈ frontier D, u x = g x) :
    let X := euclideanDisplacedProcess x₀ W
    let τ := firstExitTime X D
    let τ_val : Ω → ℝ≥0 := fun ω ↦ (τ ω).untopD 0
    u x₀ = ∫ ω, (g (X (τ_val ω) ω) * Real.exp (c * (τ_val ω : ℝ) / 2) -
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(τ_val ω : ℝ),
        f (X s.toNNReal ω) * Real.exp (c * s / 2)) ∂P := by
  have := hW.isProbabilityMeasure
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let X := euclideanDisplacedProcess x₀ W; let τ := firstExitTime X D
  let τ_val : Ω → ℝ≥0 := fun ω ↦ (τ ω).untopD 0
  let F (N : ℕ) (ω : Ω) : ℝ :=
    let τN : ℝ≥0 := (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopD 0
    (if τ ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0) then g (X τN ω) else u (X (N : ℝ≥0) ω)) *
        Real.exp (c * (τN : ℝ) / 2) -
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(τN : ℝ), f (X s.toNNReal ω) * Real.exp (c * s / 2)
  let F_lim (ω : Ω) : ℝ :=
    g (X (τ_val ω) ω) * Real.exp (c * (τ_val ω : ℝ) / 2) -
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(τ_val ω : ℝ), f (X s.toNNReal ω) * Real.exp (c * s / 2)
  have hX_cont : ∀ ω, Continuous (X · ω) :=
    fun ω ↦ continuous_euclideanDisplacedProcess x₀ fun i ↦ hW_cont i ω
  obtain ⟨Mu, hMu⟩ := hD_bdd.isCompact_closure.exists_bound_of_continuousOn
    hu.continuous.continuousOn
  obtain ⟨MΔ, hMΔ⟩ :=
    hD_bdd.isCompact_closure.exists_bound_of_continuousOn hu.continuous_laplacian.continuousOn
  have hMu_nn : 0 ≤ Mu := (norm_nonneg _).trans (hMu x₀ (subset_closure hx₀))
  have hMΔ_nn : 0 ≤ MΔ := (norm_nonneg _).trans (hMΔ x₀ (subset_closure hx₀))
  let Mf : ℝ := MΔ + |c| * Mu; let B : ℝ := Mu + (1 / 2 : ℝ) * (Mf * (2 / (-c)))
  have haux (N : ℕ) :=
    stopped_min_pbe_aux hW hW_cont hD_open hD_bdd hx₀ c hu hpde hbc (N : ℝ≥0)
  have hdom (N : ℕ) : ∀ᵐ ω ∂P, ‖F N ω‖ ≤ B := by
    filter_upwards [ae_euclideanDisplacedProcess_zero_eq hW x₀] with ω hω0
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp
      ((min_le_right (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).trans_lt (WithTop.coe_lt_top _)).ne
    have hrS : min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0) = r := hr.symm
    have hr_τN : (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopD 0 = r := by
      rw [hrS, WithTop.untopD_coe]
    have hr_le_τ : (r : WithTop ℝ≥0) ≤ τ ω := hr ▸ min_le_left _ _
    have hX0 : X 0 ω = x₀ := hω0
    have hx₀_cl : X 0 ω ∈ closure D := by rw [hX0]; exact subset_closure hx₀
    have hXr_cl : X r ω ∈ closure D :=
      mem_closure_of_le_firstExitTime (hX_cont ω) hx₀_cl hr_le_τ
    have hbdry_bd : |if τ ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0) then g (X r ω) else u (X (N : ℝ≥0) ω)| ≤
        Mu := by
      split_ifs with hτN
      · have hx₀' : X 0 ω ∈ D := by rw [hX0]; exact hx₀
        have hfr := mem_frontier_of_firstExitTime_lt_top hD_open (hX_cont ω) hx₀'
          (hτN.trans_lt (WithTop.coe_lt_top _))
        have hr_eq : (τ ω).untopD 0 = r := by
          rw [← hr_τN, min_eq_left hτN]
        rw [← hbc _ (hr_eq ▸ hfr)]; simpa [Real.norm_eq_abs] using hMu _ hXr_cl
      · have hrN : r = (N : ℝ≥0) :=
          WithTop.coe_injective (hr.trans (min_eq_right (le_of_not_ge hτN)))
        simpa [Real.norm_eq_abs, hrN] using hMu _ (hrN ▸ hXr_cl)
    have ht1 : |(if τ ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0) then g (X r ω) else u (X (N : ℝ≥0) ω)) *
        Real.exp (c * (r : ℝ) / 2)| ≤ Mu := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul hbdry_bd (Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg r]))
        (Real.exp_pos _).le hMu_nn).trans_eq (mul_one _)
    have hint_rw : ∫ s in (0 : ℝ)..(r : ℝ), f (X s.toNNReal ω) * Real.exp (c * s / 2) =
        ∫ s in (0 : ℝ)..(r : ℝ),
          (Δ u (X s.toNNReal ω) + c * u (X s.toNNReal ω)) * Real.exp (c * s / 2) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae_r : ∀ᵐ s : ℝ ∂(volume : Measure ℝ), s ≠ (r : ℝ) := ae_iff.mpr (by simp)
      filter_upwards [hae_r] with s hs hmem
      rw [Set.uIoc_of_le (NNReal.coe_nonneg r)] at hmem
      have hs_nn : s.toNNReal < r := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s hmem.1.le]
        exact lt_of_le_of_ne hmem.2 hs
      rw [hpde _ (mem_of_lt_firstExitTime ((WithTop.coe_lt_coe.mpr hs_nn).trans_le hr_le_τ))]
    have hcont_f : Continuous (fun s : ℝ ↦
        (Δ u (X s.toNNReal ω) + c * u (X s.toNNReal ω)) * Real.exp (c * s / 2)) :=
      ((hu.continuous_laplacian.comp ((hX_cont ω).comp continuous_real_toNNReal)).add
        (continuous_const.mul (hu.continuous.comp ((hX_cont ω).comp continuous_real_toNNReal)))
        ).mul (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 2))
    have hcont_e : Continuous (fun s : ℝ ↦ Mf * Real.exp (c * s / 2)) :=
      continuous_const.mul
        (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 2))
    have hexp_int : ∫ s in (0 : ℝ)..(r : ℝ), Real.exp (c * s / 2) =
        (2 / (-c)) * (1 - Real.exp (c * (r : ℝ) / 2)) := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) (r : ℝ),
          HasDerivAt (fun t ↦ (2 / c) * Real.exp (c * t / 2)) (Real.exp (c * s / 2)) s :=
        fun s _ ↦ by
          have ha : HasDerivAt (fun t : ℝ ↦ c * t / 2) (c / 2) s :=
            (((hasDerivAt_id s).const_mul c).div_const 2).congr_deriv (by simp)
          exact (((Real.hasDerivAt_exp (c * s / 2)).comp s ha).const_mul (2 / c)).congr_deriv
            (by field_simp [hc.ne])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 2)
          ).intervalIntegrable _ _)]
      simp only [mul_zero, zero_div, Real.exp_zero]
      field_simp [hc.ne]; ring
    have ht2 : |(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(r : ℝ), f (X s.toNNReal ω) * Real.exp (c * s / 2)| ≤
        (1 / 2 : ℝ) * (Mf * (2 / (-c))) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hint_rw]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hn : |∫ s in (0 : ℝ)..(r : ℝ),
            (Δ u (X s.toNNReal ω) + c * u (X s.toNNReal ω)) * Real.exp (c * s / 2)| ≤
          ∫ s in (0 : ℝ)..(r : ℝ),
            ‖(Δ u (X s.toNNReal ω) + c * u (X s.toNNReal ω)) * Real.exp (c * s / 2)‖ := by
        simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
          (a := (0 : ℝ)) (b := (r : ℝ)) (f := fun s ↦
            (Δ u (X s.toNNReal ω) + c * u (X s.toNNReal ω)) * Real.exp (c * s / 2))
          (NNReal.coe_nonneg r)
      have hm := intervalIntegral.integral_mono_on (NNReal.coe_nonneg r)
        (hcont_f.intervalIntegrable (μ := volume) 0 r).norm
        (hcont_e.intervalIntegrable (μ := volume) 0 r) fun s hs ↦ by
          have hs_le : (s.toNNReal : WithTop ℝ≥0) ≤ r := by
            exact_mod_cast (by simpa [Real.coe_toNNReal s hs.1] using hs.2 : (s.toNNReal : ℝ) ≤ r)
          have hxs := mem_closure_of_le_firstExitTime (hX_cont ω) hx₀_cl (hs_le.trans hr_le_τ)
          rw [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _),
            Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have hΔ_bd : |Δ u (X s.toNNReal ω)| ≤ MΔ := by
            simpa only [Real.norm_eq_abs] using hMΔ _ hxs
          have hu_bd : |u (X s.toNNReal ω)| ≤ Mu := by
            simpa only [Real.norm_eq_abs] using hMu _ hxs
          exact (abs_add_le _ _).trans (add_le_add hΔ_bd
            (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hu_bd (abs_nonneg c)))
      rw [intervalIntegral.integral_const_mul, hexp_int] at hm
      have hbd_r : Mf * (2 / (-c) * (1 - Real.exp (c * (r : ℝ) / 2))) ≤ Mf * (2 / (-c)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hpos_e : 0 < Real.exp (c * (r : ℝ) / 2) := Real.exp_pos _
        have hcneg : 0 < 2 / (-c) := div_pos two_pos (neg_pos.mpr hc)
        nlinarith
      exact hn.trans (hm.trans hbd_r)
    dsimp only [F]; rw [hr_τN, Real.norm_eq_abs]; exact (abs_sub _ _).trans (add_le_add ht1 ht2)
  have htend_ae : ∀ᵐ ω ∂P, Tendsto (fun N ↦ F N ω) atTop (𝓝 (F_lim ω)) := by
    filter_upwards [ae_firstExitTime_lt_top_of_coord hW hd x₀ hD_bdd] with ω hτ_lt
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hτ_lt.ne
    have hr' : τ ω = (r : WithTop ℝ≥0) := hr.symm
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (r : ℝ)
    refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ ?_
    have hN' : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    have hrN : r ≤ (N : ℝ≥0) := by exact_mod_cast hN₀.trans hN'
    have hτN : τ ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0) := hr' ▸ WithTop.coe_le_coe.mpr hrN
    have hτN_eq : (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopD 0 = r := by
      rw [min_eq_left hτN, hr', WithTop.untopD_coe]
    have hτ_val_eq : τ_val ω = r := by dsimp only [τ_val]; rw [hr', WithTop.untopD_coe]
    dsimp only [F, F_lim]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hτN h), hτN_eq, hτ_val_eq]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun N ↦ (haux N).2.2)
    (tendsto_integral_of_dominated_convergence (fun _ ↦ B) (fun N ↦ (haux N).1)
      (integrable_const B) hdom htend_ae)

/-- **Repaired Feynman--Kac instantiation on the benchmark cosine solution**
`u(x) = ∑ i, cos(2 x_i)` on any bounded open set $D \subset \mathbb{R}^d$ ($d \ge 1$) with
$c < 0$. -/
theorem repaired_pbe_feynman_kac_pbeCosineSolution {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hW_cont : ∀ i ω, Continuous (W i · ω))
    (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ D)
    {c : ℝ} (hc : c < 0) :
    let X := euclideanDisplacedProcess x₀ W
    let τ := firstExitTime X D
    let τ_val : Ω → ℝ≥0 := fun ω ↦ (τ ω).untopD 0
    pbeCosineSolution d 2 x₀ =
      ∫ ω, (pbeCosineSolution d 2 (X (τ_val ω) ω) * Real.exp (c * (τ_val ω : ℝ) / 2) -
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(τ_val ω : ℝ),
          ((c - 4) * pbeCosineSolution d 2 (X s.toNNReal ω)) * Real.exp (c * s / 2)) ∂P :=
  repaired_pbe_feynman_kac hW hW_cont hd hD_open hD_bdd hx₀ hc
    (f := fun x ↦ (c - 4) * pbeCosineSolution d 2 x)
    ((contDiff_pbeCosineSolution d 2).of_le (by simp))
    (fun x _ ↦ by rw [pbeCosineSolution_linearPBE d 2 c x]; ring)
    (fun _ _ ↦ rfl)

/-- **100-dimensional ball specialization** of `repaired_pbe_feynman_kac_pbeCosineSolution` on
$D = B(0, 1) \subset \mathbb{R}^{100}$, $x_0 = 0$, $c = -1$, yielding $u(0) = 100$. -/
theorem repaired_pbe_feynman_kac_pbeCosineSolution_d100 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 100 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hW_cont : ∀ i ω, Continuous (W i · ω)) :
    let X := euclideanDisplacedProcess 0 W
    let τ := firstExitTime X (Metric.ball (0 : EuclideanSpace ℝ (Fin 100)) 1)
    let τ_val : Ω → ℝ≥0 := fun ω ↦ (τ ω).untopD 0
    (100 : ℝ) =
      ∫ ω, (pbeCosineSolution 100 2 (X (τ_val ω) ω) * Real.exp (-(τ_val ω : ℝ) / 2) -
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(τ_val ω : ℝ),
          (-5 * pbeCosineSolution 100 2 (X s.toNNReal ω)) * Real.exp (-s / 2)) ∂P := by
  have h := repaired_pbe_feynman_kac_pbeCosineSolution (D := Metric.ball 0 1) (x₀ := 0)
    hW hW_cont (by decide : 1 ≤ 100) isOpen_ball isBounded_ball (Metric.mem_ball_self one_pos)
    (by norm_num : (-1 : ℝ) < 0)
  rw [pbeCosineSolution_zero] at h
  refine h.trans (integral_congr_ae (.of_forall fun ω ↦ ?_))
  have heq_int : ∫ s in (0 : ℝ)..
        (((firstExitTime (euclideanDisplacedProcess 0 W)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 100)) 1) ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ),
        ((-1 - 4 : ℝ) * pbeCosineSolution 100 2 (euclideanDisplacedProcess 0 W s.toNNReal ω)) *
          Real.exp (-1 * s / 2) =
      ∫ s in (0 : ℝ)..
        (((firstExitTime (euclideanDisplacedProcess 0 W)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 100)) 1) ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ),
        (-5 * pbeCosineSolution 100 2 (euclideanDisplacedProcess 0 W s.toNNReal ω)) *
          Real.exp (-s / 2) :=
    intervalIntegral.integral_congr fun s _ ↦ by ring_nf
  have hexp : Real.exp ((-1 : ℝ) *
        (((firstExitTime (euclideanDisplacedProcess 0 W)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 100)) 1) ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ) / 2) =
      Real.exp (-(((firstExitTime (euclideanDisplacedProcess 0 W)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 100)) 1) ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ) / 2) := by
    ring_nf
  dsimp only; rw [heq_int, hexp]

end StoppedBoundedHorizon

/-! ### 3. Section 5.1 eq. (5.4) Source-Sign Erratum Counterexamples -/

section Eq54Erratum

/-- Continuum Feynman--Kac expectation written with a `$+1/2$` source-integral sign:
$\mathbb{E}[g(X_\tau) e^{c\tau/2} + \frac{1}{2} \int_0^\tau f(X_s) e^{cs/2}\,\mathrm{d}s]$. -/
noncomputable def paperEq54ContinuumExpectation {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (τ : Ω → WithTop ℝ≥0)
    (c : ℝ) (f g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  let τ_val : Ω → ℝ≥0 := fun ω ↦ (τ ω).untopD 0
  ∫ ω, (g (X (τ_val ω) ω) * Real.exp (c * (τ_val ω : ℝ) / 2) +
    (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(τ_val ω : ℝ), f (X s.toNNReal ω) * Real.exp (c * s / 2)) ∂P

/-- Definitional unfolding of `paperEq54ContinuumExpectation`. -/
theorem paperEq54ContinuumExpectation_def {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (τ : Ω → WithTop ℝ≥0)
    (c : ℝ) (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    paperEq54ContinuumExpectation P X τ c f g =
      ∫ ω, (g (X ((τ ω).untopD 0) ω) * Real.exp (c * (((τ ω).untopD 0 : ℝ≥0) : ℝ) / 2) +
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(((τ ω).untopD 0 : ℝ≥0) : ℝ),
          f (X s.toNNReal ω) * Real.exp (c * s / 2)) ∂P := rfl

/-- Pointwise evaluation of `paperEq54ContinuumExpectation`. -/
@[simp, grind =]
theorem paperEq54ContinuumExpectation_apply {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (τ : Ω → WithTop ℝ≥0)
    (c : ℝ) (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    paperEq54ContinuumExpectation P X τ c f g =
      ∫ ω, (g (X ((τ ω).untopD 0) ω) * Real.exp (c * (((τ ω).untopD 0 : ℝ≥0) : ℝ) / 2) +
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(((τ ω).untopD 0 : ℝ≥0) : ℝ),
          f (X s.toNNReal ω) * Real.exp (c * s / 2)) ∂P := rfl

/-- Discrete Monte Carlo Feynman--Kac estimator written with a `$+1/2$` sign on the source
Riemann sum. -/
noncomputable def paperEq54Estimator {d M : ℕ} (X : Fin M → ℝ≥0 → EuclideanSpace ℝ (Fin d))
    (τ : Fin M → WithTop ℝ≥0) (c : ℝ) (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (Δt : ℝ≥0) (N : ℕ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ j : Fin M,
    (g (X j ((τ j).untopD 0)) * Real.exp (c * (((τ j).untopD 0 : ℝ≥0) : ℝ) / 2) +
      (1 / 2 : ℝ) * ∑ i ∈ Finset.range N,
        f (X j ((i : ℝ≥0) * Δt)) * Real.exp (c * ((i : ℝ) * (Δt : ℝ)) / 2) *
          (if (((i : ℝ≥0) * Δt : ℝ≥0) : WithTop ℝ≥0) ≤ τ j then (1 : ℝ) else 0) * (Δt : ℝ))

/-- Definitional unfolding of `paperEq54Estimator`. -/
theorem paperEq54Estimator_def {d M : ℕ} (X : Fin M → ℝ≥0 → EuclideanSpace ℝ (Fin d))
    (τ : Fin M → WithTop ℝ≥0) (c : ℝ) (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (Δt : ℝ≥0) (N : ℕ) :
    paperEq54Estimator X τ c f g Δt N = (M : ℝ)⁻¹ * ∑ j : Fin M,
      (g (X j ((τ j).untopD 0)) * Real.exp (c * (((τ j).untopD 0 : ℝ≥0) : ℝ) / 2) +
        (1 / 2 : ℝ) * ∑ i ∈ Finset.range N,
          f (X j ((i : ℝ≥0) * Δt)) * Real.exp (c * ((i : ℝ) * (Δt : ℝ)) / 2) *
            (if (((i : ℝ≥0) * Δt : ℝ≥0) : WithTop ℝ≥0) ≤ τ j then (1 : ℝ) else 0) * (Δt : ℝ)) :=
  rfl

/-- Pointwise evaluation of `paperEq54Estimator`. -/
@[simp, grind =]
theorem paperEq54Estimator_apply {d M : ℕ} (X : Fin M → ℝ≥0 → EuclideanSpace ℝ (Fin d))
    (τ : Fin M → WithTop ℝ≥0) (c : ℝ) (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (Δt : ℝ≥0) (N : ℕ) :
    paperEq54Estimator X τ c f g Δt N = (M : ℝ)⁻¹ * ∑ j : Fin M,
      (g (X j ((τ j).untopD 0)) * Real.exp (c * (((τ j).untopD 0 : ℝ≥0) : ℝ) / 2) +
        (1 / 2 : ℝ) * ∑ i ∈ Finset.range N,
          f (X j ((i : ℝ≥0) * Δt)) * Real.exp (c * ((i : ℝ) * (Δt : ℝ)) / 2) *
            (if (((i : ℝ≥0) * Δt : ℝ≥0) : WithTop ℝ≥0) ≤ τ j then (1 : ℝ) else 0) * (Δt : ℝ)) :=
  rfl

private lemma erratum_eq54_continuum_of_brownian {d : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hu : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ) - ‖x‖ ^ 2))
    (hpde : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      Δ (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ) - ‖y‖ ^ 2) x + (-1 : ℝ) * (1 - ‖x‖ ^ 2) =
        -2 * (d : ℝ) - (1 - ‖x‖ ^ 2))
    (hbc : ∀ x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1),
      (1 - ‖x‖ ^ 2 : ℝ) = (0 : ℝ))
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hW_cont : ∀ i ω, Continuous (W i · ω)) :
    let D : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -2 * (d : ℝ) - (1 - ‖x‖ ^ 2)
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 0
    paperEq54ContinuumExpectation P (euclideanDisplacedProcess 0 W)
      (firstExitTime (euclideanDisplacedProcess 0 W) D) (-1) f g = -1 ∧
    paperEq54ContinuumExpectation P (euclideanDisplacedProcess 0 W)
      (firstExitTime (euclideanDisplacedProcess 0 W) D) (-1) f g < u 0 := by
  intro D u f g
  have hfk := repaired_pbe_feynman_kac hW hW_cont hd isOpen_ball isBounded_ball
    (Metric.mem_ball_self one_pos) (by norm_num : (-1 : ℝ) < 0) hu hpde hbc
  have hu0 : u 0 = 1 := by simp [u]
  have hneg : paperEq54ContinuumExpectation P (euclideanDisplacedProcess 0 W)
      (firstExitTime (euclideanDisplacedProcess 0 W) D) (-1) f g = -1 := by
    have hsub : (fun ω ↦ -(g (euclideanDisplacedProcess 0 W ((firstExitTime
          (euclideanDisplacedProcess 0 W) D ω).untopD (0 : ℝ≥0)) ω) *
          Real.exp ((-1 : ℝ) * (((firstExitTime (euclideanDisplacedProcess 0 W)
          D ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ) / 2) - (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..
          (((firstExitTime (euclideanDisplacedProcess 0 W) D ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ),
          f (euclideanDisplacedProcess 0 W s.toNNReal ω) * Real.exp ((-1 : ℝ) * s / 2))) =
        fun ω ↦ g (euclideanDisplacedProcess 0 W ((firstExitTime (euclideanDisplacedProcess 0 W)
          D ω).untopD (0 : ℝ≥0)) ω) * Real.exp ((-1 : ℝ) *
          (((firstExitTime (euclideanDisplacedProcess 0 W) D ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ) / 2) +
          (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..
          (((firstExitTime (euclideanDisplacedProcess 0 W) D ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ),
          f (euclideanDisplacedProcess 0 W s.toNNReal ω) * Real.exp ((-1 : ℝ) * s / 2) := by
      ext ω; simp [g]
    rw [paperEq54ContinuumExpectation_apply, ← hsub, integral_neg]
    dsimp only [D, f, g] at hfk ⊢
    rw [← hfk]; simp
  exact ⟨hneg, by linarith⟩

/-- **Continuum source-sign counterexample**: on $D = B(0, 1) \subset \mathbb{R}^d$ ($d \ge 1$)
with $u(x) = 1 - \|x\|^2$, $c = -1$, $g = 0$, and $f(x) = -2d - (1 - \|x\|^2)$, every continuous
filtered Brownian motion (and concretely canonical Wiener space
`(piGluedWienerProcess (Fin d), piGluedWienerMeasure (Fin d))`) yields $u(0) = 1$ via
`repaired_pbe_feynman_kac`, whereas `paperEq54ContinuumExpectation` equals $-1 < 0 < 1$. -/
theorem erratum_eq54_continuum_sign_counterexample {d : ℕ} (hd : 1 ≤ d) :
    let D : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -2 * (d : ℝ) - (1 - ‖x‖ ^ 2)
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 0
    ContDiff ℝ 2 u ∧ (∀ x ∈ D, Δ u x + (-1 : ℝ) * u x = f x) ∧
      (∀ x ∈ frontier D, u x = g x) ∧ u 0 = 1 ∧
      (∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
          {W : Fin d → ℝ≥0 → Ω → ℝ}, IsFilteredIndepPreBrownian ℱ W P →
          (∀ i ω, Continuous (W i · ω)) →
          paperEq54ContinuumExpectation P (euclideanDisplacedProcess 0 W)
            (firstExitTime (euclideanDisplacedProcess 0 W) D) (-1) f g = -1 ∧
          paperEq54ContinuumExpectation P (euclideanDisplacedProcess 0 W)
            (firstExitTime (euclideanDisplacedProcess 0 W) D) (-1) f g < u 0) ∧
      paperEq54ContinuumExpectation (piGluedWienerMeasure (Fin d))
        (euclideanDisplacedProcess 0 (piGluedWienerProcess (Fin d)))
        (firstExitTime (euclideanDisplacedProcess 0 (piGluedWienerProcess (Fin d))) D)
        (-1) f g = -1 := by
  intro D u f g
  have hu : ContDiff ℝ 2 u := contDiff_const.sub (contDiff_norm_sq ℝ)
  have hpde : ∀ x ∈ D, Δ u x + (-1 : ℝ) * u x = f x := fun x _ ↦ by
    have hΔ : Δ u x = -2 * (d : ℝ) := by
      rw [show u = (fun _ ↦ (1 : ℝ)) - fun y ↦ ‖y‖ ^ 2 from rfl,
        (contDiff_const.contDiffAt).laplacian_sub (contDiff_norm_sq ℝ).contDiffAt]
      simp only [laplacian_const, Pi.zero_apply, laplacian_norm_sq, finrank_euclideanSpace_fin]
      ring
    rw [hΔ]; dsimp only [u, f]; ring
  have hbc : ∀ x ∈ frontier D, u x = g x := fun x hx ↦ by
    have hnorm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp <| by
      simpa [D, frontier_ball (0 : EuclideanSpace ℝ (Fin d)) one_ne_zero] using hx
    simp [u, g, hnorm]
  have hW_can := isFilteredIndepPreBrownian_piGluedWienerProcess (Fin d)
  have hW_can_cont : ∀ i (ω : Fin d → ℕ → C(unitInterval, ℝ)),
      Continuous (piGluedWienerProcess (Fin d) i · ω) :=
    fun i ω ↦ continuous_gluedWienerProcess (ω i)
  exact ⟨hu, hpde, hbc, by simp [u],
    fun hW hWc ↦ erratum_eq54_continuum_of_brownian hd hu hpde hbc hW hWc,
    (erratum_eq54_continuum_of_brownian hd hu hpde hbc hW_can hW_can_cont).1⟩

/-- **Discrete Monte Carlo source-sign counterexample**: for any $d \ge 1$, $M \ge 1$, $N \ge 1$,
step size $\Delta t > 0$, and sample trajectories on $D = B(0, 1)$ staying in $\overline{D}$ up to
their positive exit times, `paperEq54Estimator` is strictly negative ($\le -d\,\Delta t < 0 < 1 =
u(0)$). -/
theorem erratum_eq54_discrete_mc_sign_counterexample {d M N : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M)
    (hN : 1 ≤ N) {Δt : ℝ≥0} (hΔt : 0 < Δt)
    (X : Fin M → ℝ≥0 → EuclideanSpace ℝ (Fin d)) (τ : Fin M → WithTop ℝ≥0)
    (hτ_pos : ∀ j : Fin M, (0 : WithTop ℝ≥0) ≤ τ j)
    (hX_cl : ∀ j : Fin M, ∀ i < N, (((i : ℝ≥0) * Δt : ℝ≥0) : WithTop ℝ≥0) ≤ τ j →
      X j ((i : ℝ≥0) * Δt) ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -2 * (d : ℝ) - (1 - ‖x‖ ^ 2)
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 0
    paperEq54Estimator X τ (-1) f g Δt N ≤ -(d : ℝ) * (Δt : ℝ) ∧
      paperEq54Estimator X τ (-1) f g Δt N < u 0 := by
  intro u f g
  have hf_le : ∀ x ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1),
      f x ≤ -2 * (d : ℝ) := fun x hx ↦ by
    rw [closure_ball (0 : EuclideanSpace ℝ (Fin d)) one_ne_zero, mem_closedBall_zero_iff] at hx
    have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    dsimp only [f]; linarith
  have hpath_le (j : Fin M) : (1 / 2 : ℝ) * ∑ i ∈ Finset.range N,
      f (X j ((i : ℝ≥0) * Δt)) * Real.exp ((-1 : ℝ) * ((i : ℝ) * (Δt : ℝ)) / 2) *
        (if (((i : ℝ≥0) * Δt : ℝ≥0) : WithTop ℝ≥0) ≤ τ j then (1 : ℝ) else 0) * (Δt : ℝ) ≤
      -(d : ℝ) * (Δt : ℝ) := by
    have hterm_nonpos (i : ℕ) (hi : i ∈ Finset.range N) :
        f (X j ((i : ℝ≥0) * Δt)) * Real.exp ((-1 : ℝ) * ((i : ℝ) * (Δt : ℝ)) / 2) *
          (if (((i : ℝ≥0) * Δt : ℝ≥0) : WithTop ℝ≥0) ≤ τ j then (1 : ℝ) else 0) * (Δt : ℝ) ≤ 0 := by
      split_ifs with hle
      · have hfx := hf_le _ (hX_cl j i (Finset.mem_range.mp hi) hle)
        have hfn : f (X j ((i : ℝ≥0) * Δt)) ≤ 0 := by
          linarith [show (1 : ℝ) ≤ d from by exact_mod_cast hd]
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hfn (Real.exp_pos _).le) zero_le_one)
          (NNReal.coe_nonneg Δt)
      · simp
    have h0τ : ((((0 : ℕ) : ℝ≥0) * Δt : ℝ≥0) : WithTop ℝ≥0) ≤ τ j := by simp [hτ_pos j]
    have h0_le : f (X j (((0 : ℕ) : ℝ≥0) * Δt)) *
        Real.exp ((-1 : ℝ) * (((0 : ℕ) : ℝ) * (Δt : ℝ)) / 2) *
        (if ((((0 : ℕ) : ℝ≥0) * Δt : ℝ≥0) : WithTop ℝ≥0) ≤ τ j then (1 : ℝ) else 0) * (Δt : ℝ) ≤
        -2 * (d : ℝ) * (Δt : ℝ) := by
      have hfx : f (X j 0) ≤ -2 * (d : ℝ) := by
        simpa using hf_le _ (hX_cl j 0 hN h0τ)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h0τ h]
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, Real.exp_zero, mul_one]
      exact mul_le_mul_of_nonneg_right hfx (NNReal.coe_nonneg Δt)
    have hsum_le : ∑ i ∈ Finset.range N,
        f (X j ((i : ℝ≥0) * Δt)) * Real.exp ((-1 : ℝ) * ((i : ℝ) * (Δt : ℝ)) / 2) *
          (if (((i : ℝ≥0) * Δt : ℝ≥0) : WithTop ℝ≥0) ≤ τ j then (1 : ℝ) else 0) * (Δt : ℝ) ≤
        -2 * (d : ℝ) * (Δt : ℝ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hN)]
      exact add_le_of_le_of_nonpos h0_le (Finset.sum_nonpos fun i hi ↦
        hterm_nonpos i (Finset.mem_of_mem_erase hi))
    linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hest_le : paperEq54Estimator X τ (-1) f g Δt N ≤ -(d : ℝ) * (Δt : ℝ) := by
    rw [paperEq54Estimator_apply]
    have hsum_avg : ∑ j : Fin M, (g (X j ((τ j).untopD 0)) *
        Real.exp ((-1 : ℝ) * (((τ j).untopD 0 : ℝ≥0) : ℝ) / 2) +
        (1 / 2 : ℝ) * ∑ i ∈ Finset.range N,
          f (X j ((i : ℝ≥0) * Δt)) * Real.exp ((-1 : ℝ) * ((i : ℝ) * (Δt : ℝ)) / 2) *
            (if (((i : ℝ≥0) * Δt : ℝ≥0) : WithTop ℝ≥0) ≤ τ j then (1 : ℝ) else 0) * (Δt : ℝ)) ≤
        ∑ _j : Fin M, (-(d : ℝ) * (Δt : ℝ)) := Finset.sum_le_sum fun j _ ↦ by
          simpa [g] using hpath_le j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_avg
    calc (M : ℝ)⁻¹ * _ ≤ (M : ℝ)⁻¹ * ((M : ℝ) * (-(d : ℝ) * (Δt : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_avg (by positivity)
      _ = -(d : ℝ) * (Δt : ℝ) := by field_simp [hM_pos.ne']
  have hdΔ : (0 : ℝ) < (d : ℝ) * (Δt : ℝ) :=
    mul_pos (by exact_mod_cast hd) (NNReal.coe_pos.mpr hΔt)
  have hu0 : u 0 = 1 := by simp [u]
  exact ⟨hest_le, hu0.symm ▸ hest_le.trans_lt (by linarith)⟩

end Eq54Erratum

/-! ### 4. Fokker--Planck Martingale Loss, Generator Bridges, and End-to-End Synthesis -/

section Synthesis

/-- Exact pointwise bridge between `fokkerPlanckExpandedOp` and `ellipticGenerator` with drift
$\frac{1}{2}\nabla W$ and unit diffusion $\sigma = I_d$. -/
theorem ellipticGenerator_fokkerPlanck_eq {d : ℕ} (W ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (c lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fokkerPlanckExpandedOp W c ψ x = lam * ψ x ↔
      ellipticGenerator (fun y ↦ (1 / 2 : ℝ) • gradient W y) (fun _ ↦ 1) ψ x =
        -((1 / 2 : ℝ) * Δ W x - (1 / 2 : ℝ) * c + (1 / 2 : ℝ) * lam) * ψ x := by
  rw [fokkerPlanckExpandedOp_eq_mul_iff, ellipticGenerator_half_gradient_one]

/-- Ground-state specialization of `ellipticGenerator_fokkerPlanck_eq` at
$\psi = e^{-W}$ and $\lambda = c$. -/
theorem ellipticGenerator_fokkerPlanckGroundState_eq {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ}
    (hW : ContDiff ℝ 2 W) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticGenerator (fun y ↦ (1 / 2 : ℝ) • gradient W y) (fun _ ↦ 1)
        (fokkerPlanckGroundState W) x =
      -((1 / 2 : ℝ) * Δ W x) * fokkerPlanckGroundState W x := by
  have h := (ellipticGenerator_fokkerPlanck_eq W (fokkerPlanckGroundState W) c c x).mp
    (fokkerPlanckExpandedOp_groundState hW c x)
  simpa [sub_self, add_zero] using h

/-- Scaled $k = 0$ Fokker--Planck empirical Martingale loss on $\mathbb{R}^d$ using the canonical
Laplacian $\Delta W$:
$\frac{1}{\Delta t} \frac{1}{N} \sum_{i=0}^{N-1} \frac{1}{|A_i|^2}
\bigl(\sum_{m \in A_i} [u(X^{(m)}_{i+1}) - u(X^{(m)}_i) +
(\frac{1}{2}\Delta W(X^{(m)}_i) - \frac{1}{2}c + \frac{1}{2}\lambda)
u(X^{(m)}_i)\Delta t]\bigr)^2$. -/
noncomputable def fokkerPlanckMartLoss {d M : ℕ} (u W : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin M → ℕ → EuclideanSpace ℝ (Fin d)) (A : ℕ → Finset (Fin M))
    (Δt : ℝ) (N : ℕ) (c lam : ℝ) : ℝ :=
  (Δt)⁻¹ * (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, (((A i).card : ℝ) ^ 2)⁻¹ *
    (∑ m ∈ A i, (u (X m (i + 1)) - u (X m i) +
      ((1 / 2 : ℝ) * Δ W (X m i) - (1 / 2 : ℝ) * c + (1 / 2 : ℝ) * lam) *
        u (X m i) * Δt)) ^ 2

/-- Definitional unfolding of `fokkerPlanckMartLoss`. -/
theorem fokkerPlanckMartLoss_def {d M : ℕ} (u W : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin M → ℕ → EuclideanSpace ℝ (Fin d)) (A : ℕ → Finset (Fin M))
    (Δt : ℝ) (N : ℕ) (c lam : ℝ) :
    fokkerPlanckMartLoss u W X A Δt N c lam =
      (Δt)⁻¹ * (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, (((A i).card : ℝ) ^ 2)⁻¹ *
        (∑ m ∈ A i, (u (X m (i + 1)) - u (X m i) +
          ((1 / 2 : ℝ) * Δ W (X m i) - (1 / 2 : ℝ) * c + (1 / 2 : ℝ) * lam) *
            u (X m i) * Δt)) ^ 2 := rfl

/-- Nonnegativity of `fokkerPlanckMartLoss` for $\Delta t \ge 0$. -/
theorem fokkerPlanckMartLoss_nonneg {d M : ℕ} (u W : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin M → ℕ → EuclideanSpace ℝ (Fin d)) (A : ℕ → Finset (Fin M))
    {Δt : ℝ} (hΔt : 0 ≤ Δt) (N : ℕ) (c lam : ℝ) :
    0 ≤ fokkerPlanckMartLoss u W X A Δt N c lam :=
  mul_nonneg (mul_nonneg (inv_nonneg.mpr hΔt) (inv_nonneg.mpr (Nat.cast_nonneg N)))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _))

/-- Zero-loss characterization of `fokkerPlanckMartLoss` under $\Delta t > 0$, $N > 0$, and
nonempty mini-batches. -/
theorem fokkerPlanckMartLoss_eq_zero_iff {d M : ℕ} (u W : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin M → ℕ → EuclideanSpace ℝ (Fin d)) (A : ℕ → Finset (Fin M))
    {Δt : ℝ} (hΔt : 0 < Δt) {N : ℕ} (hN : 0 < N) (hA : ∀ i < N, (A i).Nonempty) (c lam : ℝ) :
    fokkerPlanckMartLoss u W X A Δt N c lam = 0 ↔
      ∀ i < N, ∑ m ∈ A i, (u (X m (i + 1)) - u (X m i) +
        ((1 / 2 : ℝ) * Δ W (X m i) - (1 / 2 : ℝ) * c + (1 / 2 : ℝ) * lam) *
          u (X m i) * Δt) = 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [fokkerPlanckMartLoss_def, mul_assoc, mul_eq_zero, inv_eq_zero, or_iff_right hΔt.ne',
    mul_eq_zero, inv_eq_zero, or_iff_right hNpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg
      fun _ _ ↦ mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _)]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · have hi' := h i (Finset.mem_range.mpr hi)
    have hcard : (0 : ℝ) < ((A i).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (hA i hi))
    rw [mul_eq_zero, inv_eq_zero, pow_eq_zero_iff (by norm_num),
      pow_eq_zero_iff (by norm_num)] at hi'
    exact hi'.resolve_left hcard.ne'
  · rw [h i (Finset.mem_range.mp hi), zero_pow (by norm_num), mul_zero]

/-- When `u` satisfies the expanded Fokker--Planck eigenvalue equation
`fokkerPlanckExpandedOp W c u x = lam * u x` across $\mathbb{R}^d$, `fokkerPlanckMartLoss`
replaces $+ (\frac{1}{2}\Delta W - \frac{1}{2}c + \frac{1}{2}\lambda) u \Delta t$ by
$- \mathcal{L}_{\frac{1}{2}\nabla W, I} u \cdot \Delta t$. -/
theorem fokkerPlanckMartLoss_eq_ellipticGenerator_of_eig {d M : ℕ}
    {u W : EuclideanSpace ℝ (Fin d) → ℝ}
    (X : Fin M → ℕ → EuclideanSpace ℝ (Fin d)) (A : ℕ → Finset (Fin M))
    (Δt : ℝ) (N : ℕ) {c lam : ℝ}
    (heig : ∀ x, fokkerPlanckExpandedOp W c u x = lam * u x) :
    fokkerPlanckMartLoss u W X A Δt N c lam =
      (Δt)⁻¹ * (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, (((A i).card : ℝ) ^ 2)⁻¹ *
        (∑ m ∈ A i, (u (X m (i + 1)) - u (X m i) -
          ellipticGenerator (fun y ↦ (1 / 2 : ℝ) • gradient W y) (fun _ ↦ 1) u (X m i) *
            Δt)) ^ 2 := by
  rw [fokkerPlanckMartLoss_def]
  refine congrArg ((Δt)⁻¹ * (N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  refine congrArg ((((A i).card : ℝ) ^ 2)⁻¹ * · ^ 2) (Finset.sum_congr rfl fun m _ ↦ ?_)
  have hpt : ellipticGenerator (fun y ↦ (1 / 2 : ℝ) • gradient W y) (fun _ ↦ 1) u (X m i) =
      -((1 / 2 : ℝ) * Δ W (X m i) - (1 / 2 : ℝ) * c + (1 / 2 : ℝ) * lam) * u (X m i) :=
    (ellipticGenerator_fokkerPlanck_eq W u c lam (X m i)).mp (heig (X m i))
  rw [hpt]
  ring

/-- Euclidean generator bridge for `deepMartBVPMartLoss` with `potentialShorthand V u`: when
$\mathcal{L}_{\mu,\sigma} u(x) + V(x, u(x), \nabla u(x)) = f(x, u(x))$ holds on $D$ and active
quadrature nodes lie in $D$, the drift integrand $f - v$ equals `ellipticGenerator μ σ u`. -/
theorem deepMartBVPMartLoss_potentialShorthand_eq_ellipticGenerator {d M : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (X : Fin M → ℕ → EuclideanSpace ℝ (Fin d)) (A : ℕ → Finset (Fin M))
    (tGrid : ℕ → ℝ≥0) (τ : WithTop ℝ≥0) (Δt : ℝ) (N k : ℕ)
    (hpde : ∀ x ∈ D, ellipticGenerator μ σ u x + V x (u x) (gradient u x) = f x (u x))
    (hact : ∀ i < N, (tGrid i : WithTop ℝ≥0) ≤ τ → ∀ m ∈ A i, ∀ l ≤ k, X m (i + l) ∈ D) :
    deepMartBVPMartLoss u f (potentialShorthand V u) X A tGrid τ Δt N k =
      (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N,
        (if (tGrid i : WithTop ℝ≥0) ≤ τ then (1 : ℝ) else 0) * (((A i).card : ℝ) ^ 2)⁻¹ *
          (∑ m ∈ A i, (u (X m (i + k)) - u (X m i) -
            Δt * ∑ l ∈ Finset.range (k + 1),
              trapezoidalWeight k l * ellipticGenerator μ σ u (X m (i + l)))) ^ 2 := by
  rw [deepMartBVPMartLoss_def]
  refine congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
  by_cases hle : (tGrid i : WithTop ℝ≥0) ≤ τ
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hle hn)]
    refine congrArg ((1 * (((A i).card : ℝ) ^ 2)⁻¹) * · ^ 2) (Finset.sum_congr rfl fun m hm ↦ ?_)
    rw [trapezoidalMartingaleIncrement_def]
    refine congrArg (fun S ↦ u (X m (i + k)) - u (X m i) - Δt * S)
      (Finset.sum_congr rfl fun l hl ↦ ?_)
    have hl_le : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hpt := (ellipticPDE_add_potential_iff_sub μ σ V f u (X m (i + l))).mp
      (hpde _ (hact i (Finset.mem_range.mp hi) hle m hm l hl_le))
    rw [hpt]
  · rw [ite_eq_right_iff.mpr (fun h_le ↦ absurd h_le hle)]
    simp

/-- Euclidean generator bridge for `deepMartEigMartLoss` with `potentialShorthand V u`: when
$\mathcal{L}_{\mu,\sigma} u(x) + V(x, u(x), \nabla u(x)) = \lambda u(x)$ holds on $D$ and sample
nodes lie in $D$, the drift integrand $\lambda u - v$ equals `ellipticGenerator μ σ u`. -/
theorem deepMartEigMartLoss_potentialShorthand_eq_ellipticGenerator {d M : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {lam : ℝ}
    (X : Fin M → ℕ → EuclideanSpace ℝ (Fin d)) (A : ℕ → Finset (Fin M))
    (Δt : ℝ) (N k : ℕ)
    (heig : ∀ x ∈ D, ellipticGenerator μ σ u x + V x (u x) (gradient u x) = lam * u x)
    (hmem : ∀ i < N, ∀ m ∈ A i, ∀ l ≤ k, X m (i + l) ∈ D) :
    deepMartEigMartLoss u (potentialShorthand V u) X A Δt N k lam =
      (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, (((A i).card : ℝ) ^ 2)⁻¹ *
        (∑ m ∈ A i, (u (X m (i + k)) - u (X m i) -
          Δt * ∑ l ∈ Finset.range (k + 1),
            trapezoidalWeight k l * ellipticGenerator μ σ u (X m (i + l)))) ^ 2 := by
  rw [deepMartEigMartLoss_def]
  refine congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
  refine congrArg ((((A i).card : ℝ) ^ 2)⁻¹ * · ^ 2) (Finset.sum_congr rfl fun m hm ↦ ?_)
  rw [trapezoidalMartingaleIncrement_def]
  refine congrArg (fun S ↦ u (X m (i + k)) - u (X m i) - Δt * S)
    (Finset.sum_congr rfl fun l hl ↦ ?_)
  have hl_le : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hpt := (ellipticPDE_add_potential_iff_sub μ σ V (fun _ y ↦ lam * y) u (X m (i + l))).mp
    (heig _ (hmem i (Finset.mem_range.mp hi) m hm l hl_le))
  rw [hpt]

/-- Martingale property of `discountedBrownianDynkinProcess` on the non-compactly-supported
benchmark cosine solution `pbeCosineSolution d ω`, derived from
`martingale_discountedBrownianDynkinProcess_of_bounded` using global derivative bounds and
Lipschitz continuity of $D^2(\mathrm{pbeCosineSolution}\ d\ \omega)$. -/
theorem martingale_discountedBrownianDynkinProcess_pbeCosineSolution {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ i ω, Continuous (W i · ω)) (x₀ : EuclideanSpace ℝ (Fin d)) (c ω : ℝ) :
    Martingale (discountedBrownianDynkinProcess c (pbeCosineSolution d ω)
      (euclideanDisplacedProcess x₀ W)) ℱ P := by
  let u := pbeCosineSolution d ω
  have hu : ContDiff ℝ 2 u := (contDiff_pbeCosineSolution d ω).of_le (by simp)
  have hb0 : ∀ x, |u x| ≤ (d : ℝ) := fun x ↦ by
    dsimp only [u]
    rw [pbeCosineSolution_apply]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ Real.abs_cos_le_one _).trans_eq (by simp))
  have hb1 : ∀ x, ‖fderiv ℝ u x‖ ≤ (d : ℝ) * |ω| := fun x ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hgrad : fderiv ℝ u x v = ⟪gradient u x, v⟫_ℝ := by rw [inner_gradient_left]
    rw [hgrad, PiLp.inner_apply]
    calc |∑ i : Fin d, v i * gradient u x i|
        ≤ ∑ i : Fin d, |v i * gradient u x i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, (‖v‖ * |ω|) := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul, gradient_pbeCosineSolution]
          have hvi : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
          have hgi : |-ω * Real.sin (ω * x i)| ≤ |ω| := by
            rw [abs_mul, abs_neg]
            exact mul_le_of_le_one_right (abs_nonneg ω) (Real.abs_sin_le_one _)
          exact mul_le_mul hvi hgi (abs_nonneg _) (norm_nonneg v)
      _ = (d : ℝ) * |ω| * ‖v‖ := by simp; ring
  let g1 : ℝ → ℝ := fun t ↦ Real.cos (ω * t)
  have hg1_cd : ContDiff ℝ ⊤ g1 := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hg1_d2 (t : ℝ) : iteratedDeriv 2 g1 t = -ω ^ 2 * Real.cos (ω * t) := by
    have hd1 : deriv g1 = fun s ↦ -ω * Real.sin (ω * s) := funext fun s ↦
      (((Real.hasDerivAt_cos (ω * s)).comp s (by simpa using (hasDerivAt_id' s).const_mul ω)
        ).congr_deriv (by ring)).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact (((Real.hasDerivAt_sin (ω * t)).comp t (by simpa using (hasDerivAt_id' t).const_mul ω)
      ).const_mul (-ω)).congr_deriv (by ring) |>.deriv
  let L : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
  have hL_norm (i : Fin d) : ‖L i‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦
    by simpa [L, one_mul, Real.norm_eq_abs] using PiLp.norm_apply_le v i
  have hu_sum : u = ∑ i : Fin d, (g1 ∘ L i) := by ext x; simp [u, g1, L]
  have hi2_eq (x : EuclideanSpace ℝ (Fin d)) :
      iteratedFDeriv ℝ 2 u x = ∑ i : Fin d,
        (iteratedFDeriv ℝ 2 g1 (L i x)).compContinuousLinearMap (fun _ ↦ L i) := by
    rw [hu_sum, iteratedFDeriv_sum_apply
      (fun i _ ↦ ((hg1_cd.comp (L i).contDiff).of_le (by simp)).contDiffAt)]
    exact Finset.sum_congr rfl fun i _ ↦ (L i).iteratedFDeriv_comp_right (hg1_cd.of_le le_top) x
      le_rfl
  have hb2 : ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ (d : ℝ) * ω ^ 2 := fun x ↦ by
    have hterm (i : Fin d) :
        ‖(iteratedFDeriv ℝ 2 g1 (L i x)).compContinuousLinearMap (fun _ ↦ L i)‖ ≤ ω ^ 2 := by
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have hnorm_g : ‖iteratedFDeriv ℝ 2 g1 (L i x)‖ ≤ ω ^ 2 := by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hg1_d2, Real.norm_eq_abs, abs_mul, abs_neg,
          abs_of_nonneg (sq_nonneg ω)]
        exact mul_le_of_le_one_right (sq_nonneg ω) (Real.abs_cos_le_one _)
      have hprod_L : ∏ _r : Fin 2, ‖L i‖ ≤ 1 := by
        rw [Fin.prod_univ_two]
        exact (mul_le_mul (hL_norm i) (hL_norm i) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      exact (mul_le_mul hnorm_g hprod_L (by positivity) (sq_nonneg ω)).trans_eq (mul_one _)
    calc ‖iteratedFDeriv ℝ 2 u x‖
        = ‖∑ i : Fin d,
            (iteratedFDeriv ℝ 2 g1 (L i x)).compContinuousLinearMap (fun _ ↦ L i)‖ := by
          rw [hi2_eq x]
      _ ≤ ∑ i : Fin d,
            ‖(iteratedFDeriv ℝ 2 g1 (L i x)).compContinuousLinearMap (fun _ ↦ L i)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i : Fin d, ω ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (d : ℝ) * ω ^ 2 := by simp
  have huc : UniformContinuous (iteratedFDeriv ℝ 2 u) := by
    rw [Metric.uniformContinuous_iff]; intro ε hε
    let K : ℝ := (d : ℝ) * ω ^ 2 * |ω| + 1
    have hK_pos : 0 < K := by positivity
    refine ⟨ε / K, div_pos hε hK_pos, fun {x y} hxy ↦ ?_⟩
    rw [dist_eq_norm, hi2_eq x, hi2_eq y, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans_lt ?_
    have hterm_le (i : Fin d) :
        ‖(iteratedFDeriv ℝ 2 g1 (L i x)).compContinuousLinearMap (fun _ ↦ L i) -
            (iteratedFDeriv ℝ 2 g1 (L i y)).compContinuousLinearMap (fun _ ↦ L i)‖ ≤
          ω ^ 2 * |ω| * ‖x - y‖ := by
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
      change |(iteratedFDeriv ℝ 2 g1 (L i x) (fun r ↦ L i (m r)) -
          iteratedFDeriv ℝ 2 g1 (L i y) (fun r ↦ L i (m r)))| ≤ _
      rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
        iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, smul_eq_mul, smul_eq_mul, ← mul_sub,
        abs_mul, hg1_d2, hg1_d2, show -ω ^ 2 * Real.cos (ω * L i x) -
          -ω ^ 2 * Real.cos (ω * L i y) = -(ω ^ 2) * (Real.cos (ω * L i x) -
          Real.cos (ω * L i y)) by ring, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ω)]
      have hprod_m : |∏ r : Fin 2, L i (m r)| ≤ ∏ r : Fin 2, ‖m r‖ := by
        rw [Fin.prod_univ_two, Fin.prod_univ_two, abs_mul]
        exact mul_le_mul (by simpa [L, Real.norm_eq_abs] using PiLp.norm_apply_le (m 0) i)
          (by simpa [L, Real.norm_eq_abs] using PiLp.norm_apply_le (m 1) i) (abs_nonneg _)
          (norm_nonneg _)
      have hcos_lip : |Real.cos (ω * L i x) - Real.cos (ω * L i y)| ≤ |ω| * ‖x - y‖ := by
        have h1 := Real.lipschitzWith_cos.dist_le_mul (ω * L i x) (ω * L i y)
        rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub, abs_mul] at h1
        have hLxy : |L i x - L i y| ≤ ‖x - y‖ := by
          simpa [L, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
        exact h1.trans (mul_le_mul_of_nonneg_left hLxy (abs_nonneg ω))
      calc |∏ r : Fin 2, L i (m r)| * (ω ^ 2 * |Real.cos (ω * L i x) - Real.cos (ω * L i y)|)
          ≤ (∏ r : Fin 2, ‖m r‖) * (ω ^ 2 * (|ω| * ‖x - y‖)) :=
            mul_le_mul hprod_m (mul_le_mul_of_nonneg_left hcos_lip (sq_nonneg ω))
              (by positivity) (by positivity)
        _ = ω ^ 2 * |ω| * ‖x - y‖ * ∏ r : Fin 2, ‖m r‖ := by ring
    calc ∑ i ∈ Finset.univ, ‖(iteratedFDeriv ℝ 2 g1 (L i x)).compContinuousLinearMap (fun _ ↦ L i) -
            (iteratedFDeriv ℝ 2 g1 (L i y)).compContinuousLinearMap (fun _ ↦ L i)‖
        ≤ ∑ _i : Fin d, (ω ^ 2 * |ω| * ‖x - y‖) := Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = (d : ℝ) * ω ^ 2 * |ω| * ‖x - y‖ := by simp; ring
      _ < K * (ε / K) := by
          rw [dist_eq_norm] at hxy
          nlinarith [norm_nonneg (x - y), show (d : ℝ) * ω ^ 2 * |ω| < K by linarith]
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  exact martingale_discountedBrownianDynkinProcess_of_bounded hW hW_cont x₀ c hu huc hb0 hb1 hb2

/-- **Intended-domain end-to-end DeepMartNet synthesis**: on canonical
$d$-dimensional Wiener space `(piGluedWienerProcess (Fin d), piGluedWienerMeasure (Fin d))`
($d \ge 1$), simultaneously witnesses (1) the elliptic generator bridge to $\frac{1}{2}\Delta$ and
Fokker--Planck eigen-operator, (2) the repaired Robin weak identity on $B(0, 1)$, (3) the
Brownian `Martingale` property on `pbeCosineSolution d 2`, (4) the repaired Feynman--Kac
representation of $u(0) = d$, and (5) the continuum source-sign counterexample on
$1 - \|x\|^2$. -/
theorem intended_domain_deepmartnet_synthesis {d : ℕ} (hd : 1 ≤ d) :
    let P₀ := piGluedWienerMeasure (Fin d)
    let W₀ := piGluedWienerProcess (Fin d)
    let ℱ₀ := Filtration.natural (fun u ω (i : Fin d) ↦ W₀ i u ω) fun u ↦
      (Measurable.of_eval fun i ↦
        (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
    let X₀ := euclideanDisplacedProcess 0 W₀
    let D := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1
    let τ₀ := firstExitTime X₀ D
    let u := pbeCosineSolution d 2
    IsProbabilityMeasure P₀ ∧
      IsFilteredIndepPreBrownian ℱ₀ W₀ P₀ ∧
      (∀ x, ellipticGenerator (fun _ ↦ 0) (fun _ ↦ 1) u x = (1 / 2 : ℝ) * Δ u x) ∧
      (∀ (W : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 2 W →
          ∀ (x : EuclideanSpace ℝ (Fin d)),
        ellipticGenerator (fun y ↦ (1 / 2 : ℝ) • gradient W y) (fun _ ↦ 1)
          (fokkerPlanckGroundState W) x = -((1 / 2 : ℝ) * Δ W x) * fokkerPlanckGroundState W x) ∧
      (∀ (f g c φ : EuclideanSpace ℝ (Fin d) → ℝ),
        (∀ x ∈ (ballGaussGreenBundle d 0 1).interiorSet,
          ellipticGenerator (fun _ ↦ 0) (fun _ ↦ 1) u x = f x) →
        (∀ x ∈ (ballGaussGreenBundle d 0 1).boundarySet,
          robinBoundaryOp (fun _ ↦ 1) (ballGaussGreenBundle d 0 1).outwardNormal c u x = g x) →
        ContDiff ℝ 2 φ →
        (∀ x ∈ (ballGaussGreenBundle d 0 1).boundarySet,
          adjointBoundaryOp (fun _ ↦ 0) (fun _ ↦ 1)
            (ballGaussGreenBundle d 0 1).outwardNormal φ x = 0) →
        ∫ x in (ballGaussGreenBundle d 0 1).interiorSet,
            u x * fokkerPlanckAdjoint (fun _ ↦ 0) (fun _ ↦ 1) φ x
              ∂(ballGaussGreenBundle d 0 1).interiorMeasure =
          (∫ x in (ballGaussGreenBundle d 0 1).interiorSet,
              f x * φ x ∂(ballGaussGreenBundle d 0 1).interiorMeasure) -
            ∫ x in (ballGaussGreenBundle d 0 1).boundarySet,
              φ x * (g x - c x * u x) ∂(ballGaussGreenBundle d 0 1).boundaryMeasure) ∧
      Martingale (discountedBrownianDynkinProcess (-1) u X₀) ℱ₀ P₀ ∧
      (u 0 = (d : ℝ) ∧
        (d : ℝ) = ∫ ω, (u (X₀ ((τ₀ ω).untopD (0 : ℝ≥0)) ω) *
            Real.exp (-(((τ₀ ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ) / 2) -
          (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(((τ₀ ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ),
            ((-5 : ℝ) * u (X₀ s.toNNReal ω)) * Real.exp (-s / 2)) ∂P₀) ∧
      paperEq54ContinuumExpectation P₀ X₀ τ₀ (-1)
        (fun x ↦ -2 * (d : ℝ) - (1 - ‖x‖ ^ 2)) (fun _ ↦ 0) = -1 := by
  intro P₀ W₀ ℱ₀ X₀ D τ₀ u
  have hP₀ : IsProbabilityMeasure P₀ := inferInstance
  have hW₀ : IsFilteredIndepPreBrownian ℱ₀ W₀ P₀ :=
    isFilteredIndepPreBrownian_piGluedWienerProcess (Fin d)
  have hW₀_cont : ∀ i (ω : Fin d → ℕ → C(unitInterval, ℝ)),
      Continuous (W₀ i · ω) := fun i ω ↦ continuous_gluedWienerProcess (ω i)
  have hfk := repaired_pbe_feynman_kac_pbeCosineSolution (D := D) (x₀ := 0)
    hW₀ hW₀_cont hd isOpen_ball isBounded_ball
    (Metric.mem_ball_self one_pos) (by norm_num : (-1 : ℝ) < 0)
  rw [pbeCosineSolution_zero] at hfk
  have hfk_pt : ∀ ω, (u (X₀ ((τ₀ ω).untopD (0 : ℝ≥0)) ω) *
        Real.exp ((-1 : ℝ) * (((τ₀ ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ) / 2) -
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(((τ₀ ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ),
        ((-1 - 4 : ℝ) * u (X₀ s.toNNReal ω)) * Real.exp ((-1 : ℝ) * s / 2)) =
      (u (X₀ ((τ₀ ω).untopD (0 : ℝ≥0)) ω) *
        Real.exp (-(((τ₀ ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ) / 2) -
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(((τ₀ ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ),
        ((-5 : ℝ) * u (X₀ s.toNNReal ω)) * Real.exp (-s / 2)) := fun ω ↦ by
    have heq_int : ∫ s in (0 : ℝ)..(((τ₀ ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ),
          ((-1 - 4 : ℝ) * u (X₀ s.toNNReal ω)) * Real.exp ((-1 : ℝ) * s / 2) =
        ∫ s in (0 : ℝ)..(((τ₀ ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ),
          ((-5 : ℝ) * u (X₀ s.toNNReal ω)) * Real.exp (-s / 2) :=
      intervalIntegral.integral_congr fun s _ ↦ by ring_nf
    have hexp : Real.exp ((-1 : ℝ) * (((τ₀ ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ) / 2) =
        Real.exp (-(((τ₀ ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ) / 2) := by ring_nf
    rw [heq_int, hexp]
  refine ⟨hP₀, hW₀, fun x ↦ ellipticGenerator_zero_one_eq_half_laplacian u x,
    fun W hW x ↦ ellipticGenerator_fokkerPlanckGroundState_eq hW 0 x,
    fun f g c φ hf hg hφ hadj ↦ ?_,
    martingale_discountedBrownianDynkinProcess_pbeCosineSolution hW₀ hW₀_cont 0 (-1) 2,
    ⟨pbeCosineSolution_zero d 2, hfk.trans (integral_congr_ae (.of_forall hfk_pt))⟩,
    (erratum_eq54_continuum_sign_counterexample.{0} hd).2.2.2.2.2⟩
  have hweak := repaired_robin_weak_formulation_ball hd 0 one_pos (fun _ ↦ 0) (fun _ ↦ 1)
    (fun _ _ _ ↦ 0) (fun x _ ↦ f x) c g u φ ((contDiff_pbeCosineSolution d 2).of_le (by simp))
    hφ (fun _ _ ↦ contDiff_const) (fun _ ↦ Matrix.isSymm_one) contDiff_const
    (fun x hx ↦ by simpa [ellipticGenerator_apply] using hf x hx) hg hadj
  simpa only [potentialShorthand_apply, sub_zero] using hweak

end Synthesis

end Papers.arxiv_2311_09456

end
