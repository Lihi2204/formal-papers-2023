module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs,
   "Splitting-type variational problems with asymmetrical growth conditions", arXiv:2301.01072,
   https://arxiv.org/abs/2301.01072. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01072.Assumptions
public import Papers.arxiv_2301_01072.DifferenceQuotientW22
public import Papers.arxiv_2301_01072.EulerLagrange
public import Papers.arxiv_2301_01072.FirstVariation

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Separation.Regular
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.PDE.Regularity.ConstantCoefficientDecay
import TauCeti.Analysis.PDE.Regularity.FrozenCoefficient
import TauCeti.Analysis.PDE.Regularity.HolderContinuity
import TauCeti.Analysis.Sobolev.W1p.DirichletGrowth
import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.Analysis.SpecificLimits.DecayIteration
import TauCeti.MeasureTheory.Function.PreciseRepresentative

/-!
# $C^{1,\alpha}_{\mathrm{loc}}$ Regularity of Bounded Lipschitz Local Minimizers

Elliptic regularity showing that every bounded Lipschitz local minimizer of a strictly convex
$C^2$ splitting-type variational functional on a bounded open set $D \subset \mathbb{R}^n$ has a
$C^1$ representative on $D$ whose gradient is locally $\alpha$-Hölder continuous for every
$\alpha \in (0, 1)$.

## Main declarations

* `Papers.arxiv_2301_01072.exists_c1alpha_of_lipschitz_localMinimizer`: every bounded Lipschitz
  local minimizer of $J[w, D]$ has a $C^1(D)$ representative whose gradient is `HolderOnWith C α`
  on every compact $K_0 \subseteq D$ for every $\alpha \in (0, 1)$.

## Source correspondence

* `asymmetrical_splitting.tex` (`arXiv:2301.01072v1`):
  - Section 3 (`\label{regular}`, Lemma 3.1 (iii) `\label{regular lem 1}`):
    `exists_c1alpha_of_lipschitz_localMinimizer` (and
    `isRegularSobolevFun_of_lipschitz_localMinimizer` via `DifferenceQuotientW22`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TauCeti.MeasureTheory TauCeti.PDE TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2301_01072

section RegularityHelpers

private lemma diagonal_uniformlyEllipticOn {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {d : EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {lam Lam : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hd : ∀ x ∈ Ω, ∀ j : Fin n, lam ≤ d x j ∧ d x j ≤ Lam) :
    UniformlyEllipticOn Ω (fun x ↦ Matrix.diagonal (d x)) lam Lam := by
  rw [uniformlyEllipticOn_iff]
  refine ⟨hlam, hlamLam, fun x hx ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩
  · have hq : (Matrix.diagonal (d x)).toQuadraticForm' ξ = ∑ j : Fin n, d x j * (ξ j) ^ 2 := by
      simp [Matrix.toQuadraticForm'_apply, Matrix.mulVec_diagonal, dotProduct, sq, mul_left_comm]
    rw [hq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (hd x hx j).1 (sq_nonneg _)
  · have hdot : η ⬝ᵥ Matrix.mulVec (Matrix.diagonal (d x)) ξ =
        ∑ j : Fin n, d x j * (η j * ξ j) := by
      simp [Matrix.mulVec_diagonal, dotProduct, mul_left_comm]
    rw [hdot]
    let η' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ |η j|)
    let ξ' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ |ξ j|)
    have hη'_norm : ‖η'‖ = ‖η‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [η', Real.norm_eq_abs]
    have hξ'_norm : ‖ξ'‖ = ‖ξ‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [ξ', Real.norm_eq_abs]
    calc
      |∑ j : Fin n, d x j * (η j * ξ j)|
        ≤ ∑ j : Fin n, |d x j * (η j * ξ j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n, Lam * (|η j| * |ξ j|) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_mul, abs_of_pos (hlam.trans_le (hd x hx j).1)]
            exact mul_le_mul_of_nonneg_right (hd x hx j).2
              (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = Lam * ⟪η', ξ'⟫_ℝ := by
            rw [← Finset.mul_sum, PiLp.inner_apply]
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [η', ξ', mul_comm]
      _ ≤ Lam * (‖η'‖ * ‖ξ'‖) :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_real_inner_le_norm η' ξ'))
              (hlam.le.trans hlamLam)
      _ = Lam * ‖η‖ * ‖ξ‖ := by rw [hη'_norm, hξ'_norm]; ring

private lemma energyFormH1_zero_of_second_variation {n : ℕ}
    {f : Fin n → ℝ → ℝ} (hf_c2 : ∀ i, ContDiff ℝ 2 (f i))
    {D : Opens (EuclideanSpace ℝ (Fin n))} {u : W1p volume D 1}
    (hreg : IsRegularSobolevFun D u) (hmin : IsLocalMinimizer f D u)
    {V : Opens (EuclideanSpace ℝ (Fin n))}
    (hVD : closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ D)
    {u22 : Wkp volume V 2 2}
    (hu22 : Wkp.value 2 u22 =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))] W1p.value u)
    (i : Fin n) {di : W1p volume V 2}
    (hdi : HasWeakLineDerivOn volume V (Wkp.value 2 u22) (W1p.value di)
      (EuclideanSpace.single i 1))
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (ha_eq : ∀ᵐ x ∂volume.restrict (V : Set (EuclideanSpace ℝ (Fin n))),
      a x = Matrix.diagonal (fun j ↦ deriv (deriv (f j)) (W1p.gradient u x j)))
    (v : W1p0 volume V 2) :
    energyFormH1 a 0 0 di (v : W1p volume V 2) = 0 := by
  rw [energyFormH1_zero_zero_eq_setIntegral]
  have hcongr : (fun x ↦ matrixBilinearForm (a x) (W1p.gradient (v : W1p volume V 2) x)
        (W1p.gradient di x)) =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ fderiv ℝ (fderiv ℝ (splittingIntegrand f)) (W1p.gradient u x)
        (W1p.gradient di x) (W1p.gradient (v : W1p volume V 2) x) := by
    filter_upwards [ha_eq] with x hx
    rw [hx, matrixBilinearForm_apply, fderiv_fderiv_splittingIntegrand hf_c2]
    simp [Matrix.mulVec_diagonal, dotProduct, mul_comm]
  rw [integral_congr_ae hcongr]
  exact second_variation_eulerLagrange (contDiff_splittingIntegrand hf_c2) hreg
    hmin.toIsGeneralLocalMinimizer hVD hu22 i hdi v.2

private lemma value_partial_ae_eq_gradient_coord {n : ℕ}
    {D V : Opens (EuclideanSpace ℝ (Fin n))} (hVD : V ≤ D)
    {u : W1p volume D 1} {u22 : Wkp volume V 2 2}
    (hu22 : Wkp.value 2 u22 =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))] W1p.value u)
    (i : Fin n) {di : W1p volume V 2}
    (hdi : HasWeakLineDerivOn volume V (Wkp.value 2 u22) (W1p.value di)
      (EuclideanSpace.single i 1)) :
    W1p.value di =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ W1p.gradient u x i := by
  have huV_fderiv : HasWeakFDerivOn volume V (W1p.value u)
      (fun x ↦ innerSL ℝ (W1p.gradient u x)) := by
    have hres := W1p.hasWeakFDerivOn (W1p.restrictL hVD u)
    exact (hres.congr_ae (W1p.value_restrictL_ae hVD u)).congr_ae_deriv (by
      filter_upwards [W1p.gradient_restrictL_ae hVD u] with x hx
      rw [hx])
  have huV_line : HasWeakLineDerivOn volume V (W1p.value u)
      (fun x ↦ W1p.gradient u x i) (EuclideanSpace.single i 1) := by
    have h1 := huV_fderiv.hasWeakLineDerivOn (EuclideanSpace.single i 1)
    refine h1.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
    simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]
  exact (hdi.congr_ae hu22).ae_eq huV_line

private lemma continuousOn_preciseRepresentative_gradient {m : ℕ}
    {f : Fin (m + 1) → ℝ → ℝ} (hf_c2 : ∀ i, ContDiff ℝ 2 (f i))
    (hf_pos : ∀ i t, 0 < deriv (deriv (f i)) t)
    {D : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    {u : W1p volume D 1} (hreg : IsRegularSobolevFun D u)
    {K : ℝ} (hK : 0 ≤ K)
    (hu_grad : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      ‖W1p.gradient u x‖ ≤ K)
    (hmin : IsLocalMinimizer f D u) :
    let g : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
      fun x ↦ WithLp.toLp 2 (fun i ↦
        preciseRepresentative volume (fun y ↦ W1p.gradient u y i) x)
    ContinuousOn g (D : Set (EuclideanSpace ℝ (Fin (m + 1)))) ∧
      W1p.gradient u =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin (m + 1))))] g ∧
      ∀ x ∈ (D : Set (EuclideanSpace ℝ (Fin (m + 1)))), ∀ j : Fin (m + 1),
        g x j ∈ Set.Icc (-K) K := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let Ds : Set E := D
  let g : E → E := fun x ↦ WithLp.toLp 2 (fun i ↦
    preciseRepresentative volume (fun y ↦ W1p.gradient u y i) x)
  obtain ⟨lam, Lam, hlam, hlamLam, hf2_bnd, _⟩ :=
    exists_splitting_ellipticity_bounds hf_c2 hf_pos hK
  have hg_coord_cont : ∀ i : Fin (m + 1), ContinuousOn (fun x ↦ g x i) Ds := by
    intro i x hxD
    obtain ⟨V_set, hVo, hxV, hVD, _⟩ :=
      exists_open_between_and_isCompact_closure isCompact_singleton D.isOpen
        (singleton_subset_iff.mpr hxD)
    let V : Opens E := ⟨V_set, hVo⟩
    have hV_sub_D : V ≤ D := subset_closure.trans hVD
    obtain ⟨_, u22, hu22⟩ := ((isRegularSobolevFun_def D u).mp hreg).2 V hVD
    obtain ⟨di, hdi, _⟩ :=
      Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq u22 (EuclideanSpace.single i 1)
    let clamp : ℝ → ℝ := fun t ↦ max (-K) (min K t)
    have hclamp_mem : ∀ t : ℝ, clamp t ∈ Set.Icc (-K) K := fun t ↦
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hclamp_eq : ∀ t : ℝ, |t| ≤ K → clamp t = t := fun t ht ↦ by
      have h1 := abs_le.mp ht
      simp [clamp, min_eq_right h1.2, max_eq_right h1.1]
    let a_clamp : E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      fun y ↦ Matrix.diagonal (fun j ↦ deriv (deriv (f j)) (clamp (W1p.gradient u y j)))
    have ha_ell : UniformlyEllipticOn (V : Set E) a_clamp lam Lam :=
      diagonal_uniformlyEllipticOn hlam hlamLam fun y _ j ↦ hf2_bnd j _ (hclamp_mem _)
    have ha_meas : AEStronglyMeasurable a_clamp (volume.restrict (V : Set E)) := by
      let Fmat : E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
        fun Z ↦ Matrix.diagonal (fun j ↦ deriv (deriv (f j)) (clamp (Z j)))
      have hFmat_cont : Continuous Fmat := by
        refine continuous_pi fun r ↦ continuous_pi fun c ↦ ?_
        by_cases hrc : r = c
        · subst hrc
          have hc1 : ContDiff ℝ 1 (deriv (f r)) :=
            ((contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))).mp (hf_c2 r)).2.2
          have hc2 : Continuous (deriv (deriv (f r))) := hc1.continuous_deriv le_rfl
          have hcl : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
          simp only [Fmat, Matrix.diagonal_apply_eq]
          exact hc2.comp (hcl.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (m + 1)) r).continuous)
        · simpa [Fmat, Matrix.diagonal_apply_ne _ hrc] using continuous_const
      exact hFmat_cont.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
          (Measure.restrict_mono hV_sub_D le_rfl))
    have ha_ae : ∀ᵐ y ∂volume.restrict (V : Set E),
        a_clamp y = Matrix.diagonal (fun j ↦ deriv (deriv (f j)) (W1p.gradient u y j)) := by
      filter_upwards [hu_grad.filter_mono (ae_mono (Measure.restrict_mono hV_sub_D le_rfl))]
        with y hy
      have hy' : ‖W1p.gradient u y‖ ≤ K := hy
      ext r c
      by_cases hrc : r = c
      · subst hrc
        have hcoord : |W1p.gradient u y r| ≤ K :=
          (show |W1p.gradient u y r| ≤ ‖W1p.gradient u y‖ by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (W1p.gradient u y) r).trans hy'
        simp [a_clamp, hclamp_eq _ hcoord]
      · simp [a_clamp, Matrix.diagonal_apply_ne _ hrc]
    have hsol : ∀ v : W1p0 volume V 2, energyFormH1 a_clamp 0 0 di (v : W1p volume V 2) = 0 :=
      fun v ↦ energyFormH1_zero_of_second_variation hf_c2 hreg hmin hVD hu22 i hdi ha_ae v
    have hcont_V : ContinuousOn (preciseRepresentative volume (W1p.value di)) (V : Set E) :=
      TauCeti.PDE.continuousOn_preciseRepresentative ha_ell ha_meas hsol
    have hdi_eq : W1p.value di =ᵐ[volume.restrict (V : Set E)] fun y ↦ W1p.gradient u y i :=
      value_partial_ae_eq_gradient_coord hV_sub_D hu22 i hdi
    have hrep_eq : EqOn (fun y ↦ g y i) (preciseRepresentative volume (W1p.value di)) (V : Set E) :=
      fun y hyV ↦ (preciseRepresentative_congr_ae_nhds (V.isOpen.mem_nhds hyV) hdi_eq).symm
    have hcont_at : ContinuousAt (fun y ↦ g y i) x := by
      have h1 : ContinuousAt (preciseRepresentative volume (W1p.value di)) x :=
        hcont_V.continuousAt (V.isOpen.mem_nhds (hxV rfl))
      exact h1.congr (Filter.eventually_of_mem (V.isOpen.mem_nhds (hxV rfl))
        fun y hyV ↦ (hrep_eq hyV).symm)
    exact hcont_at.continuousWithinAt
  have hg_cont : ContinuousOn g Ds := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) ↦ ℝ)).comp_continuousOn ?_
    exact continuousOn_pi.mpr hg_coord_cont
  have hg_ae : W1p.gradient u =ᵐ[volume.restrict Ds] g := by
    have hcoord_ae : ∀ i : Fin (m + 1),
        (fun y ↦ W1p.gradient u y i) =ᵐ[volume.restrict Ds] fun y ↦ g y i := fun i ↦ by
      let Fi : E → ℝ := Ds.indicator (fun y ↦ W1p.gradient u y i)
      have hFi_loc : LocallyIntegrable Fi volume := by
        have hmeas : AEStronglyMeasurable Fi volume :=
          (aestronglyMeasurable_indicator_iff D.isOpen.measurableSet).mpr
            ((EuclideanSpace.proj (𝕜 := ℝ) (ι :=
              Fin (m + 1)) i).continuous.comp_aestronglyMeasurable
              (Lp.aestronglyMeasurable (W1p.gradient u)))
        have hbound : ∀ᵐ y ∂volume, ‖Fi y‖ ≤ K := by
          have h1 : ∀ᵐ y ∂volume, y ∈ Ds → ‖W1p.gradient u y‖ ≤ K := by
            rwa [← ae_restrict_iff' D.isOpen.measurableSet]
          filter_upwards [h1] with y hy
          dsimp only [Fi]
          by_cases hyD : y ∈ Ds
          · rw [indicator_of_mem hyD, Real.norm_eq_abs]
            exact (show |W1p.gradient u y i| ≤ ‖W1p.gradient u y‖ by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (W1p.gradient u y) i).trans
              (hy hyD)
          · rw [indicator_of_notMem hyD, norm_zero]; exact hK
        exact (memLp_top_of_bound hmeas K hbound).locallyIntegrable le_top
      have hpr := (ae_eq_preciseRepresentative hFi_loc).filter_mono
        (ae_mono (Measure.restrict_le_self (s := Ds)))
      filter_upwards [hpr, ae_restrict_mem D.isOpen.measurableSet] with y hy hyD
      have h1 : Fi y = W1p.gradient u y i := indicator_of_mem hyD _
      have h2 : preciseRepresentative volume Fi y = g y i := by
        refine preciseRepresentative_congr_ae_nhds (D.isOpen.mem_nhds hyD) ?_
        filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with z hzD
        exact indicator_of_mem hzD _
      rw [← h1, hy, h2]
    have hall := ae_all_iff.mpr hcoord_ae
    filter_upwards [hall] with y hy
    ext i
    exact hy i
  have hg_bnd : ∀ x ∈ Ds, ∀ j : Fin (m + 1), g x j ∈ Set.Icc (-K) K := by
    intro x hxD j
    have hcont_j : ContinuousAt (fun y ↦ g y j) x :=
      (hg_coord_cont j).continuousAt (D.isOpen.mem_nhds hxD)
    have hle : g x j ≤ K := by
      by_contra hgt
      push Not at hgt
      have hnhds : {y : E | K < g y j} ∩ Ds ∈ 𝓝 x :=
        Filter.inter_mem (hcont_j.tendsto.eventually (lt_mem_nhds hgt)) (D.isOpen.mem_nhds hxD)
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      have hball_D : ball x r ⊆ Ds := hball.trans inter_subset_right
      have hpos : 0 < volume (ball x r) := measure_ball_pos volume x hr
      have hae_ball : ∀ᵐ y ∂volume.restrict (ball x r), g y j ≤ K := by
        filter_upwards [hg_ae.filter_mono (ae_mono (Measure.restrict_mono hball_D le_rfl)),
          hu_grad.filter_mono (ae_mono (Measure.restrict_mono hball_D le_rfl))] with y hy1 hy2
        have hy2' : ‖W1p.gradient u y‖ ≤ K := hy2
        rw [← hy1]
        have h1 : |W1p.gradient u y j| ≤ K :=
          (show |W1p.gradient u y j| ≤ ‖W1p.gradient u y‖ by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (W1p.gradient u y) j).trans hy2'
        exact (abs_le.mp h1).2
      have hne_zero : (volume.restrict (ball x r)) ≠ 0 := by
        intro h0
        have hvol0 : volume (ball x r) = 0 := by
          have := congrArg (fun μ ↦ μ (ball x r)) h0
          simpa [Measure.restrict_apply_self] using this
        exact hpos.ne' hvol0
      have : NeBot (ae (volume.restrict (ball x r))) := ae_neBot.mpr hne_zero
      obtain ⟨y, hy1, hy2⟩ := (hae_ball.and (ae_restrict_mem measurableSet_ball)).exists
      have hgt_y : K < g y j := (hball hy2).1
      linarith
    have hge : -K ≤ g x j := by
      by_contra hlt
      push Not at hlt
      have hnhds : {y : E | g y j < -K} ∩ Ds ∈ 𝓝 x :=
        Filter.inter_mem (hcont_j.tendsto.eventually (gt_mem_nhds hlt)) (D.isOpen.mem_nhds hxD)
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      have hball_D : ball x r ⊆ Ds := hball.trans inter_subset_right
      have hpos : 0 < volume (ball x r) := measure_ball_pos volume x hr
      have hae_ball : ∀ᵐ y ∂volume.restrict (ball x r), -K ≤ g y j := by
        filter_upwards [hg_ae.filter_mono (ae_mono (Measure.restrict_mono hball_D le_rfl)),
          hu_grad.filter_mono (ae_mono (Measure.restrict_mono hball_D le_rfl))] with y hy1 hy2
        have hy2' : ‖W1p.gradient u y‖ ≤ K := hy2
        rw [← hy1]
        have h1 : |W1p.gradient u y j| ≤ K :=
          (show |W1p.gradient u y j| ≤ ‖W1p.gradient u y‖ by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (W1p.gradient u y) j).trans hy2'
        exact (abs_le.mp h1).1
      have hne_zero : (volume.restrict (ball x r)) ≠ 0 := by
        intro h0
        have hvol0 : volume (ball x r) = 0 := by
          have := congrArg (fun μ ↦ μ (ball x r)) h0
          simpa [Measure.restrict_apply_self] using this
        exact hpos.ne' hvol0
      have : NeBot (ae (volume.restrict (ball x r))) := ae_neBot.mpr hne_zero
      obtain ⟨y, hy1, hy2⟩ := (hae_ball.and (ae_restrict_mem measurableSet_ball)).exists
      have hlt_y : g y j < -K := (hball hy2).1
      linarith
    exact ⟨hge, hle⟩
  exact ⟨hg_cont, hg_ae, hg_bnd⟩

private lemma setIntegral_norm_le_sqrt_measure_mul {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {s : Set E} (hs : volume s ≠ ⊤) {F : E → E} (hF : MemLp F 2 (volume.restrict s)) :
    (∫ x in s, ‖F x‖) ≤ Real.sqrt (volume.real s) * Real.sqrt (∫ x in s, ‖F x‖ ^ 2) := by
  have : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.2 hs
  let f1 : Lp ℝ 2 (volume.restrict s) := (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))
  let f2 : Lp ℝ 2 (volume.restrict s) := hF.norm.toLp (fun x ↦ ‖F x‖)
  have hf1_norm : ‖f1‖ = Real.sqrt (volume.real s) := by
    have hsq : ‖f1‖ ^ 2 = volume.real s := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hae : (fun x ↦ ⟪f1 x, f1 x⟫_ℝ) =ᵐ[volume.restrict s] fun _ ↦ (1 : ℝ) := by
        filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with x hx
        rw [hx]; simp
      rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hf2_norm : ‖f2‖ = Real.sqrt (∫ x in s, ‖F x‖ ^ 2) := by
    have hsq : ‖f2‖ ^ 2 = ∫ x in s, ‖F x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hF.norm.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, sq]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hinner : (∫ x in s, ‖F x‖) = ⟪f1, f2⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp, hF.norm.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_one]
  rw [hinner, ← hf1_norm, ← hf2_norm]
  exact (le_abs_self _).trans (abs_real_inner_le_norm f1 f2)

private lemma holderOnWith_of_continuous_elliptic {m : ℕ}
    {V : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {lam Lam : ℝ} (ha_ell : UniformlyEllipticOn (V : Set (EuclideanSpace ℝ (Fin (m +
      1)))) a lam Lam)
    (ha_cont : ContinuousOn a (V : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    {w : W1p volume V 2}
    (hw_sol : ∀ v : W1p0 volume V 2, energyFormH1 a 0 0 w (v : W1p volume V 2) = 0)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {K₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hK₀ : IsCompact K₀)
    (hK₀V : K₀ ⊆ (V : Set (EuclideanSpace ℝ (Fin (m + 1))))) :
    ∃ C : ℝ≥0, HolderOnWith C α (preciseRepresentative volume (W1p.value w)) K₀ := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let Vs : Set E := V
  have hlam : 0 < lam := ha_ell.pos
  have hlamLam : lam ≤ Lam := ha_ell.le
  have hdim_eq : (Module.finrank ℝ E : ℝ) = (m + 1 : ℕ) := by
    simp [E]
  let d : ℝ := (m + 1 : ℕ)
  have hd_pos : 0 < d := by positivity
  let γ : ℝ := d - 2 + 2 * (α : ℝ)
  have hγ_lt_d : γ < d := by
    have hα_real : (α : ℝ) < 1 := by exact_mod_cast hα1
    dsimp only [γ]; linarith
  let C_cc : ℝ := 4 * (2 ^ (m + 1) * Real.sqrt (Lam / lam) ^ (m + 1))
  let C_rem : ℝ := C_cc + 2
  have hC_cc_nonneg : 0 ≤ C_cc := by positivity
  have hC_rem_pos : 0 < C_rem := by linarith
  let A_iter : ℝ := max C_cc 1
  have hA_iter_pos : 0 < A_iter := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨ε₀, C_iter, hε₀, hC_iter, hdecay_iter⟩ :=
    TauCeti.exists_le_mul_div_rpow_mul_add_mul_rpow_of_le_mul_add (A := A_iter) (α := d)
      (β := 0) (γ := γ) hA_iter_pos.le hd_pos hγ_lt_d
  let η_osc : ℝ := Real.sqrt (A_iter * ε₀ * lam ^ 2 / (2 * C_rem))
  have hη_osc_pos : 0 < η_osc := Real.sqrt_pos.mpr (by positivity)
  have hη_osc_sq : C_rem * (2 / lam ^ 2) * η_osc ^ 2 = A_iter * ε₀ := by
    have h1 : η_osc ^ 2 = A_iter * ε₀ * lam ^ 2 / (2 * C_rem) := Real.sq_sqrt (by positivity)
    rw [h1]
    field_simp [hlam.ne', hC_rem_pos.ne']
  obtain ⟨δ_th, hδ_th_pos, hδ_th_sub⟩ := hK₀.exists_cthickening_subset_open V.isOpen hK₀V
  let R₁ : ℝ := δ_th / 2
  have hR₁_pos : 0 < R₁ := half_pos hδ_th_pos
  let K₁ : Set E := Metric.cthickening (2 * R₁) K₀
  have hK₁_cpt : IsCompact K₁ := hK₀.cthickening
  have hK₁_sub : K₁ ⊆ Vs := by
    simpa [K₁, R₁, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hδ_th_sub
  have hB_cont : ContinuousOn (fun x ↦ matrixBilinearForm (a x)) K₁ :=
    (ha_cont.mono hK₁_sub).matrixBilinearForm
  have hB_uc_ex : ∃ δ > 0, ∀ x ∈ K₁, ∀ y ∈ K₁, dist x y < δ →
      dist (matrixBilinearForm (a x)) (matrixBilinearForm (a y)) < η_osc := by
    let ε_ij : ℝ := η_osc / (((m + 1) * (m + 1) : ℕ) + 1 : ℝ)
    have hε_ij : 0 < ε_ij := by positivity
    have huc_ij : ∀ p : Fin (m + 1) × Fin (m + 1), ∃ δ > 0, ∀ x ∈ K₁, ∀ y ∈ K₁,
        dist x y < δ → |a x p.1 p.2 - a y p.1 p.2| < ε_ij := fun p ↦ by
      have hc : ContinuousOn (fun x ↦ a x p.1 p.2) K₁ :=
        continuousOn_pi.mp (continuousOn_pi.mp (ha_cont.mono hK₁_sub) p.1) p.2
      have huc := Metric.uniformContinuousOn_iff.mp (hK₁_cpt.uniformContinuousOn_of_continuous hc)
      obtain ⟨δ, hδ, hδ_spec⟩ := huc ε_ij hε_ij
      exact ⟨δ, hδ, fun x hx y hy hxy ↦ by simpa [Real.dist_eq] using hδ_spec x hx y hy hxy⟩
    choose δf hδf_pos hδf using huc_ij
    have hne : (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).Nonempty :=
      ⟨(0, 0), Finset.mem_univ _⟩
    obtain ⟨p₀, _, hp₀_min⟩ := Finset.exists_min_image Finset.univ δf hne
    refine ⟨δf p₀, hδf_pos p₀, fun x hx y hy hxy ↦ ?_⟩
    rw [dist_eq_norm, ← matrixBilinearForm_sub]
    have hsum := norm_matrixBilinearForm_le_sum_abs (a x - a y)
    have hsum_le : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), |(a x - a y) i j|) ≤
        (((m + 1) * (m + 1) : ℕ) : ℝ) * ε_ij := by
      calc
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), |(a x - a y) i j|)
          ≤ ∑ _i : Fin (m + 1), ∑ _j : Fin (m + 1), ε_ij := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              have hlt := hδf (i, j) x hx y hy
                (hxy.trans_le (hp₀_min (i, j) (Finset.mem_univ _)))
              exact hlt.le
        _ = (((m + 1) * (m + 1) : ℕ) : ℝ) * ε_ij := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hlt_osc : (((m + 1) * (m + 1) : ℕ) : ℝ) * ε_ij < η_osc := by
      dsimp only [ε_ij]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    exact (hsum.trans hsum_le).trans_lt hlt_osc
  obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ := hB_uc_ex
  let R_step : ℝ := min R₁ (δ_uc / 2)
  have hR_step_pos : 0 < R_step := lt_min hR₁_pos (half_pos hδ_uc_pos)
  have hR_step_le_R₁ : R_step ≤ R₁ := min_le_left _ _
  have hR_step_lt_uc : R_step < δ_uc := (min_le_right _ _).trans_lt (half_lt_self hδ_uc_pos)
  have ha_meas_V : AEStronglyMeasurable a (volume.restrict Vs) := by
    let a_pi : E → Fin (m + 1) → Fin (m + 1) → ℝ := fun x r c ↦ a x r c
    have ha_pi_cont : ContinuousOn a_pi Vs := ha_cont
    have ha_pi_meas : AEStronglyMeasurable a_pi (volume.restrict Vs) :=
      ha_pi_cont.aestronglyMeasurable V.isOpen.measurableSet
    have hof_cont : Continuous (Matrix.of : (Fin (m + 1) → Fin (m + 1) → ℝ) →
        Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := continuous_id
    exact hof_cont.comp_aestronglyMeasurable ha_pi_meas
  have htotal_grad : IntegrableOn (fun x ↦ ‖W1p.gradient w x‖ ^ 2) Vs volume :=
    (Lp.memLp (W1p.gradient w)).norm.integrable_sq
  let E_tot : ℝ := ∫ x in Vs, ‖W1p.gradient w x‖ ^ 2
  have hE_tot_nonneg : 0 ≤ E_tot := integral_nonneg fun _ ↦ sq_nonneg _
  have hgrowth_sq : ∀ x₀ ∈ K₀, ∀ ρ : ℝ, 0 < ρ → ρ ≤ R_step →
      (∫ x in ball x₀ ρ, ‖W1p.gradient w x‖ ^ 2) ≤
        (C_iter * R_step ^ (-γ) * E_tot) * ρ ^ γ := by
    intro x₀ hx₀
    let φ : ℝ → ℝ := fun r ↦ ∫ x in ball x₀ r, ‖W1p.gradient w x‖ ^ 2
    have hball_K₁ : ∀ r : ℝ, r ≤ R_step → ball x₀ r ⊆ K₁ := fun r hr y hy ↦ by
      refine Metric.mem_cthickening_of_dist_le y x₀ (2 * R₁) K₀ hx₀ ?_
      have h1 : dist y x₀ < r := Metric.mem_ball.mp hy
      linarith
    have hφ_mono : MonotoneOn φ (Ioc 0 R_step) := fun r₁ hr₁ r₂ hr₂ hr12 ↦ by
      refine setIntegral_mono_set (htotal_grad.mono_set ((hball_K₁ r₂ hr₂.2).trans hK₁_sub))
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (Metric.ball_subset_ball hr12))
    have hφ_nonneg : ∀ r ∈ Ioc 0 R_step, 0 ≤ φ r := fun r _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hφ_step : ∀ ρ r, 0 < ρ → ρ ≤ r → r ≤ R_step →
        φ ρ ≤ A_iter * ((ρ / r) ^ d + ε₀) * φ r + 0 * r ^ (0 : ℝ) := by
      intro ρ r hρ hρr hrR
      rw [zero_mul, add_zero]
      have hr_pos : 0 < r := hρ.trans_le hρr
      have hbr_K₁ : ball x₀ r ⊆ K₁ := hball_K₁ r hrR
      have hbr_V : ball x₀ r ⊆ Vs := hbr_K₁.trans hK₁_sub
      let B : Opens E := ⟨ball x₀ r, isOpen_ball⟩
      have hBV : B ≤ V := hbr_V
      have hx₀_K₁ : x₀ ∈ K₁ := Metric.mem_cthickening_of_dist_le x₀ x₀ (2 * R₁) K₀ hx₀
        (by simp [hR₁_pos.le])
      have hx₀_V : x₀ ∈ Vs := hK₁_sub hx₀_K₁
      have hA_ell : UniformlyEllipticOn (B : Set E) (fun _ ↦ a x₀) lam Lam :=
        uniformlyEllipticOn_iff.mpr
          ⟨hlam, hlamLam, fun _ _ ↦ ⟨ha_ell.lower_bound hx₀_V, ha_ell.upper_bound hx₀_V⟩⟩
      obtain ⟨wH, ⟨hwH_sub, hwH_eq⟩, _⟩ :=
        UniformlyEllipticOn.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball
          (b := 0) (c := 0) hA_ell aestronglyMeasurable_const aestronglyMeasurable_const
          aestronglyMeasurable_const (beta := 0) (fun _ _ ↦ by simp) (gamma := 0)
          (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) Subset.rfl (by simpa using hlam) 0
          (W1p.restrictL hBV w)
      have hwH_zero : ∀ v : W1p0 volume B 2,
          energyFormH1 (fun _ ↦ a x₀) 0 0 wH (v : W1p volume B 2) = 0 := fun v ↦ by
        rw [hwH_eq v, zero_apply]
      have hsub_mem : W1p.restrictL hBV w - wH ∈ w1p0Submodule volume B 2 := by
        have h1 := (ClosedSubmodule.mem_toSubmodule_iff (wH - W1p.restrictL hBV w)
          (w1p0Submodule volume B 2)).mpr hwH_sub
        exact (ClosedSubmodule.mem_toSubmodule_iff _ _).mp (sub_mem_comm_iff.mp h1)
      have hosc : ∀ x ∈ (B : Set E), ‖matrixBilinearForm (a x) - matrixBilinearForm (a x₀)‖ ≤
          η_osc := fun x hxB ↦ by
        have hdist : dist x x₀ < δ_uc :=
          lt_of_lt_of_le (Metric.mem_ball.mp hxB) (hrR.trans hR_step_lt_uc.le)
        have hlt := hδ_uc x (hbr_K₁ hxB) x₀ hx₀_K₁ hdist
        rw [dist_eq_norm] at hlt
        exact hlt.le
      have hG0 : ∀ φt : 𝓓(V, ℝ),
          energyFormH1 a 0 0 w (W1p.ofTestFunctionₗ volume V 2 φt) =
            ∫ x in Vs, ⟪(0 : E), gradient (φt : E → ℝ) x⟫_ℝ := fun φt ↦ by
        simp only [inner_zero_left, integral_zero]
        exact hw_sol ⟨W1p.ofTestFunctionₗ volume V 2 φt, W1p.ofTestFunctionₗ_mem_w1p0Submodule φt⟩
      have hfrozen := hA_ell.setIntegral_norm_gradient_sub_sq_le hBV
        (ha_meas_V.mono_measure (Measure.restrict_mono hbr_V le_rfl)) hosc hG0
        (c := (0 : E)) (by simp)
        hsub_mem hwH_zero
      simp only [sub_zero, norm_zero, zero_pow two_ne_zero, integral_zero, add_zero] at hfrozen
      have hdiff_le : (∫ x in ball x₀ r, ‖W1p.gradient w x - W1p.gradient wH x‖ ^ 2) ≤
          (2 / lam ^ 2) * η_osc ^ 2 * φ r := by
        have hosc_int : (∫ x in ball x₀ r,
              ‖matrixBilinearForm (a x) - matrixBilinearForm (a x₀)‖ ^ 2 *
                ‖W1p.gradient w x‖ ^ 2) ≤ η_osc ^ 2 * φ r := by
          rw [← integral_const_mul]
          have hdom : IntegrableOn (fun x ↦ η_osc ^ 2 * ‖W1p.gradient w x‖ ^ 2)
              (ball x₀ r) volume := (htotal_grad.mono_set hbr_V).const_mul (η_osc ^ 2)
          have hmeas_osc : AEStronglyMeasurable
              (fun x ↦ ‖matrixBilinearForm (a x) - matrixBilinearForm (a x₀)‖ ^ 2 *
                ‖W1p.gradient w x‖ ^ 2) (volume.restrict (ball x₀ r)) := by
            have h1 : ContinuousOn (fun x ↦ ‖matrixBilinearForm (a x) -
              matrixBilinearForm (a x₀)‖ ^ 2)
                (ball x₀ r) :=
              (((hB_cont.mono hbr_K₁).sub continuousOn_const).norm).pow 2
            exact (h1.aestronglyMeasurable measurableSet_ball).mul
              (((Lp.aestronglyMeasurable (W1p.gradient w)).mono_measure
                (Measure.restrict_mono hbr_V le_rfl)).norm.pow 2)
          refine integral_mono_ae (hdom.mono' hmeas_osc ?_) hdom ?_
          · filter_upwards [ae_restrict_mem measurableSet_ball] with x hxB
            rw [Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) (hosc x hxB) 2) (sq_nonneg _)
          · filter_upwards [ae_restrict_mem measurableSet_ball] with x hxB
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) (hosc x hxB) 2) (sq_nonneg _)
        calc
          (∫ x in ball x₀ r, ‖W1p.gradient w x - W1p.gradient wH x‖ ^ 2)
            ≤ 2 / lam ^ 2 * (∫ x in ball x₀ r,
                ‖matrixBilinearForm (a x) - matrixBilinearForm (a x₀)‖ ^ 2 *
                  ‖W1p.gradient w x‖ ^ 2) := hfrozen
          _ ≤ 2 / lam ^ 2 * (η_osc ^ 2 * φ r) :=
                mul_le_mul_of_nonneg_left hosc_int (by positivity)
          _ = (2 / lam ^ 2) * η_osc ^ 2 * φ r := by ring
      have hcc := TauCeti.PDE.setIntegral_norm_gradient_sq_le_add_of_frozen (u := w)
        hlam (ha_ell.lower_bound hx₀_V) (ha_ell.toQuadraticForm'_le hx₀_V) hwH_zero hbr_V hρ hρr
      have hpow_eq : (ρ / r) ^ (m + 1) = (ρ / r) ^ d := by
        dsimp only [d]; rw [Real.rpow_natCast]
      have hφr_nonneg : 0 ≤ φ r := integral_nonneg fun _ ↦ sq_nonneg _
      have hterm1 : C_cc * (ρ / r) ^ (m + 1) * φ r ≤ A_iter * (ρ / r) ^ d * φ r := by
        rw [hpow_eq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hφr_nonneg
      have hterm2 : C_rem * (∫ x in ball x₀ r, ‖W1p.gradient w x - W1p.gradient wH x‖ ^ 2) ≤
          A_iter * ε₀ * φ r := by
        calc
          C_rem * (∫ x in ball x₀ r, ‖W1p.gradient w x - W1p.gradient wH x‖ ^ 2)
            ≤ C_rem * ((2 / lam ^ 2) * η_osc ^ 2 * φ r) :=
                mul_le_mul_of_nonneg_left hdiff_le hC_rem_pos.le
          _ = (C_rem * (2 / lam ^ 2) * η_osc ^ 2) * φ r := by ring
          _ = A_iter * ε₀ * φ r := by rw [hη_osc_sq]
      calc
        φ ρ ≤ C_cc * (ρ / r) ^ (m + 1) * φ r +
              C_rem * (∫ x in ball x₀ r, ‖W1p.gradient w x - W1p.gradient wH x‖ ^ 2) := hcc
        _ ≤ A_iter * (ρ / r) ^ d * φ r + A_iter * ε₀ * φ r := add_le_add hterm1 hterm2
        _ = A_iter * ((ρ / r) ^ d + ε₀) * φ r := by ring
    intro ρ hρ hρR
    have hdec := hdecay_iter (φ := φ) (R := R_step) (B := 0) (ε := ε₀)
      le_rfl le_rfl hφ_mono hφ_nonneg hφ_step ρ R_step hρ hρR le_rfl
    rw [zero_mul, add_zero] at hdec
    have hφR_le : φ R_step ≤ E_tot :=
      setIntegral_mono_set htotal_grad (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall ((hball_K₁ R_step le_rfl).trans hK₁_sub))
    calc
      φ ρ ≤ C_iter * ((ρ / R_step) ^ γ * φ R_step) := hdec
      _ ≤ C_iter * ((ρ / R_step) ^ γ * E_tot) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hφR_le (Real.rpow_nonneg (by positivity) _)) hC_iter.le
      _ = (C_iter * R_step ^ (-γ) * E_tot) * ρ ^ γ := by
            rw [Real.div_rpow hρ.le hR_step_pos.le, div_eq_mul_inv, ← Real.rpow_neg hR_step_pos.le]
            ring
  -- Convert L^2 gradient decay to L^1 gradient growth via Cauchy-Schwarz.
  let ω_d : ℝ := volume.real (ball (0 : E) 1)
  have hω_d_nonneg : 0 ≤ ω_d := measureReal_nonneg
  let M_sq : ℝ := C_iter * R_step ^ (-γ) * E_tot
  have hM_sq_nonneg : 0 ≤ M_sq :=
    mul_nonneg (mul_nonneg hC_iter.le (Real.rpow_nonneg hR_step_pos.le _))
    hE_tot_nonneg
  let M₁ : ℝ := Real.sqrt ω_d * Real.sqrt M_sq
  have hgrowth_l1 : ∀ x₀ ∈ K₀, ∀ r : ℝ, 0 < r → r ≤ R_step →
      (∫ z in ball x₀ r, ‖W1p.gradient w z‖) ≤ M₁ * r ^ ((Module.finrank ℝ E : ℝ) - 1 + α) := by
    intro x₀ hx₀ r hr hrR
    have hball_V : ball x₀ r ⊆ Vs := by
      refine (fun y hy ↦ hK₁_sub (Metric.mem_cthickening_of_dist_le y x₀ (2 * R₁) K₀ hx₀ ?_))
      have h1 : dist y x₀ < r := Metric.mem_ball.mp hy
      linarith
    have hcs := setIntegral_norm_le_sqrt_measure_mul (s := ball x₀ r) measure_ball_lt_top.ne
      ((Lp.memLp (W1p.gradient w)).mono_measure (Measure.restrict_mono hball_V le_rfl))
    have hvol : volume.real (ball x₀ r) = ω_d * r ^ d := by
      have h1 := Measure.addHaar_ball (μ := (volume : Measure E)) x₀ hr.le
      have hdim_nat : Module.finrank ℝ E = m + 1 := by simp [E]
      rw [Measure.real, h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _),
        hdim_nat, mul_comm]
      dsimp only [ω_d, d]
      rw [Measure.real, Real.rpow_natCast]
    have hsq_le := hgrowth_sq x₀ hx₀ r hr hrR
    have hsqrt_vol : Real.sqrt (volume.real (ball x₀ r)) = Real.sqrt ω_d * r ^ (d / 2) := by
      rw [hvol, Real.sqrt_mul hω_d_nonneg, Real.sqrt_eq_rpow (r ^ d), ← Real.rpow_mul hr.le]
      ring_nf
    have hsqrt_int : Real.sqrt (∫ z in ball x₀ r, ‖W1p.gradient w z‖ ^ 2) ≤
        Real.sqrt M_sq * r ^ (γ / 2) := by
      calc
        Real.sqrt (∫ z in ball x₀ r, ‖W1p.gradient w z‖ ^ 2)
          ≤ Real.sqrt (M_sq * r ^ γ) := Real.sqrt_le_sqrt hsq_le
        _ = Real.sqrt M_sq * Real.sqrt (r ^ γ) := Real.sqrt_mul hM_sq_nonneg _
        _ = Real.sqrt M_sq * r ^ (γ / 2) := by
              rw [Real.sqrt_eq_rpow (r ^ γ), ← Real.rpow_mul hr.le]; ring_nf
    have hexp : d / 2 + γ / 2 = (Module.finrank ℝ E : ℝ) - 1 + (α : ℝ) := by
      rw [hdim_eq]; dsimp only [γ]; ring
    calc
      (∫ z in ball x₀ r, ‖W1p.gradient w z‖)
        ≤ Real.sqrt (volume.real (ball x₀ r)) *
            Real.sqrt (∫ z in ball x₀ r, ‖W1p.gradient w z‖ ^ 2) := hcs
      _ ≤ (Real.sqrt ω_d * r ^ (d / 2)) * (Real.sqrt M_sq * r ^ (γ / 2)) := by
            rw [hsqrt_vol]
            exact mul_le_mul_of_nonneg_left hsqrt_int (by positivity)
      _ = M₁ * (r ^ (d / 2) * r ^ (γ / 2)) := by dsimp only [M₁]; ring
      _ = M₁ * r ^ ((Module.finrank ℝ E : ℝ) - 1 + α) := by
            rw [← Real.rpow_add hr, hexp]
  -- Apply pointwise Morrey estimate for `dist x y ≤ R_step / 2` and boundedness otherwise.
  have hcont_w : ContinuousOn (preciseRepresentative volume (W1p.value w)) Vs :=
    TauCeti.PDE.continuousOn_preciseRepresentative ha_ell ha_meas_V hw_sol
  obtain ⟨Mw, hMw⟩ := hK₀.exists_bound_of_continuousOn (hcont_w.mono hK₀V)
  let Mw0 : ℝ := max Mw 0
  have hMw0 : 0 ≤ Mw0 := le_max_right _ _
  let C_loc : ℝ := 2 * 2 ^ (α : ℝ) * (2 ^ Module.finrank ℝ E / (1 - 2 ^ (-(α : ℝ)))) *
    (2 ^ (Module.finrank ℝ E + 1) / volume.real (ball (0 : E) 1) * M₁)
  let C_far : ℝ := 2 * Mw0 / (R_step / 2) ^ (α : ℝ)
  let C_tot : ℝ≥0 := (max C_loc C_far).toNNReal
  refine ⟨C_tot, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  by_cases hclose : dist x y ≤ R_step / 2
  · have hcb : closedBall x (2 * dist x y) ⊆ Vs := fun z hz ↦ by
      refine hK₁_sub (Metric.mem_cthickening_of_dist_le z x (2 * R₁) K₀ hx ?_)
      have h1 : dist z x ≤ 2 * dist x y := Metric.mem_closedBall.mp hz
      linarith
    have hmor := W1p.dist_preciseRepresentative_le_of_setIntegral_norm_gradient_le
      (NNReal.coe_pos.mpr hα0) w hcb
      (fun r hr hr' ↦ hgrowth_l1 x hx r hr (by linarith))
      (fun r hr hr' ↦ hgrowth_l1 y hy r hr (by linarith))
    have h1 : 2 * 2 ^ (α : ℝ) * (2 ^ Module.finrank ℝ E / (1 - 2 ^ (-(α : ℝ)))) *
        (2 ^ (Module.finrank ℝ E + 1) / volume.real (ball (0 : E) 1) * M₁ *
          dist x y ^ (α : ℝ)) = C_loc * dist x y ^ (α : ℝ) := by
      dsimp only [C_loc]; ring
    rw [h1] at hmor
    refine hmor.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
    exact (le_max_left C_loc C_far).trans (Real.le_coe_toNNReal _)
  · push Not at hclose
    have hdist_le : dist (preciseRepresentative volume (W1p.value w) x)
        (preciseRepresentative volume (W1p.value w) y) ≤ 2 * Mw0 := by
      rw [Real.dist_eq]
      have hx_le : |preciseRepresentative volume (W1p.value w) x| ≤ Mw0 :=
        le_trans (by simpa [Real.norm_eq_abs] using hMw x hx) (le_max_left _ _)
      have hy_le : |preciseRepresentative volume (W1p.value w) y| ≤ Mw0 :=
        le_trans (by simpa [Real.norm_eq_abs] using hMw y hy) (le_max_left _ _)
      linarith [(abs_sub _ _).trans (add_le_add hx_le hy_le)]
    have hpow_le : (R_step / 2) ^ (α : ℝ) ≤ dist x y ^ (α : ℝ) :=
      Real.rpow_le_rpow (half_pos hR_step_pos).le hclose.le (NNReal.coe_nonneg α)
    have hfar : 2 * Mw0 ≤ C_far * dist x y ^ (α : ℝ) := by
      dsimp only [C_far]
      have hpos_p : 0 < (R_step / 2) ^ (α : ℝ) := Real.rpow_pos_of_pos (half_pos hR_step_pos) _
      calc
        2 * Mw0 = (2 * Mw0 / (R_step / 2) ^ (α : ℝ)) * (R_step / 2) ^ (α : ℝ) := by
              field_simp [hpos_p.ne']
        _ ≤ (2 * Mw0 / (R_step / 2) ^ (α : ℝ)) * dist x y ^ (α : ℝ) :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
    exact (hdist_le.trans hfar).trans
      (mul_le_mul_of_nonneg_right ((le_max_right C_loc C_far).trans (Real.le_coe_toNNReal _))
        (Real.rpow_nonneg dist_nonneg _))

end RegularityHelpers

/-- **$C^{1,\alpha}_{\mathrm{loc}}$ regularity of bounded Lipschitz local minimizers.**
Every bounded local minimizer $u \in W^{1,1}(D)$ with $\|\nabla u\|_{L^\infty(D)} \le K$ of a
strictly convex $C^2$ splitting-type variational integral on a bounded open set
$D \subset \mathbb{R}^n$ admits a representative $u_{\mathrm{rep}} \in C^1(D)$ agreeing with $u$
almost everywhere on $D$, whose gradient agrees almost everywhere with $\nabla u$ on $D$ and is
$\alpha$-Hölder continuous on every compact subset $K_0 \subseteq D$ for every $\alpha \in (0,
  1)$. -/
theorem exists_c1alpha_of_lipschitz_localMinimizer {n : ℕ}
    {f : Fin n → ℝ → ℝ}
    (hf0 : ∀ i t, 0 ≤ f i t) (hf_c2 : ∀ i, ContDiff ℝ 2 (f i))
    (hf_pos : ∀ i t, 0 < deriv (deriv (f i)) t)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD_bdd : Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin n))))
    {u : W1p volume D 1}
    (hu_linf : MemLp (W1p.value u) ⊤ (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hu_grad : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient u x‖ ≤ K)
    (hmin : IsLocalMinimizer f D u) :
    ∃ u_rep : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 1 u_rep (D : Set (EuclideanSpace ℝ (Fin n))) ∧
      W1p.value u =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))] u_rep ∧
      W1p.gradient u =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))]
        gradient u_rep ∧
      ∀ (α : ℝ≥0), 0 < α → α < 1 →
        ∀ K₀ : Set (EuclideanSpace ℝ (Fin n)), IsCompact K₀ →
          K₀ ⊆ (D : Set (EuclideanSpace ℝ (Fin n))) →
          ∃ C : ℝ≥0, HolderOnWith C α (gradient u_rep) K₀ := by
  rcases n with _ | m
  · refine ⟨fun _ ↦ W1p.value u 0, contDiffOn_const, ?_, ?_, fun α _ _ K₀ _ _ ↦ ?_⟩
    · filter_upwards with x
      have hx0 : x = 0 := Subsingleton.elim x 0
      rw [hx0]
    · filter_upwards with x
      exact Subsingleton.elim _ _
    · refine ⟨0, HolderOnWith.of_dist_le fun x _ y _ ↦ ?_⟩
      simp
  · let E := EuclideanSpace ℝ (Fin (m + 1))
    let Ds : Set E := D
    have hreg : IsRegularSobolevFun D u :=
      isRegularSobolevFun_of_lipschitz_localMinimizer hf0 hf_c2 hf_pos hD_bdd hu_linf hK
        hu_grad hmin
    obtain ⟨hg_cont, hg_ae, hg_bnd⟩ :=
      continuousOn_preciseRepresentative_gradient hf_c2 hf_pos hreg hK hu_grad hmin
    let g : E → E := fun x ↦ WithLp.toLp 2 (fun i ↦
      preciseRepresentative volume (fun y ↦ W1p.gradient u y i) x)
    have hweak_g : HasWeakFDerivOn volume D (W1p.value u) (fun x ↦ innerSL ℝ (g x)) :=
      (W1p.hasWeakFDerivOn u).congr_ae_deriv (by
        filter_upwards [hg_ae] with x hx
        rw [hx])
    have hU_cont : ContinuousOn (fun x ↦ innerSL ℝ (g x)) Ds :=
      (InnerProductSpace.toDual ℝ E).continuous.comp_continuousOn hg_cont
    obtain ⟨u_rep, hu_c1, hu_val_ae, hu_fderiv⟩ :=
      hweak_g.exists_contDiffOn_one_ae_eq hU_cont
    have hgrad_rep_eq : ∀ x ∈ Ds, gradient u_rep x = g x := fun x hxD ↦
      (InnerProductSpace.toDual ℝ E).injective (by
        rw [toDual_gradient, (hu_fderiv x hxD).fderiv]; rfl)
    refine ⟨u_rep, hu_c1, hu_val_ae, ?_, fun α hα0 hα1 K₀ hK₀ hK₀D ↦ ?_⟩
    · filter_upwards [hg_ae, ae_restrict_mem D.isOpen.measurableSet] with x hx hxD
      rw [hx, hgrad_rep_eq x hxD]
    · obtain ⟨V_set, hVo, hK₀V, hVD, _⟩ :=
        exists_open_between_and_isCompact_closure hK₀ D.isOpen hK₀D
      let V : Opens E := ⟨V_set, hVo⟩
      have hV_sub_D : V ≤ D := subset_closure.trans hVD
      obtain ⟨_, u22, hu22⟩ := ((isRegularSobolevFun_def D u).mp hreg).2 V hVD
      obtain ⟨lam, Lam, hlam, hlamLam, hf2_bnd, _⟩ :=
        exists_splitting_ellipticity_bounds hf_c2 hf_pos hK
      let a_cont : E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
        fun x ↦ Matrix.diagonal (fun j ↦ deriv (deriv (f j)) (g x j))
      have ha_ell : UniformlyEllipticOn (V : Set E) a_cont lam Lam :=
        diagonal_uniformlyEllipticOn hlam hlamLam fun x hxV j ↦
          hf2_bnd j _ (hg_bnd x (hV_sub_D hxV) j)
      have ha_cont_V : ContinuousOn a_cont (V : Set E) := by
        refine continuousOn_pi.mpr fun r ↦ continuousOn_pi.mpr fun c ↦ ?_
        by_cases hrc : r = c
        · subst hrc
          have hc1 : ContDiff ℝ 1 (deriv (f r)) :=
            ((contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))).mp (hf_c2 r)).2.2
          have hc2 : Continuous (deriv (deriv (f r))) := hc1.continuous_deriv le_rfl
          have hgr : ContinuousOn (fun x ↦ g x r) (V : Set E) :=
            (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (m + 1)) r).continuous.comp_continuousOn
              (hg_cont.mono hV_sub_D)
          simp only [a_cont, Matrix.diagonal_apply_eq]
          exact hc2.comp_continuousOn hgr
        · simpa [a_cont, Matrix.diagonal_apply_ne _ hrc] using continuousOn_const
      have ha_ae : ∀ᵐ x ∂volume.restrict (V : Set E),
          a_cont x = Matrix.diagonal (fun j ↦ deriv (deriv (f j)) (W1p.gradient u x j)) := by
        filter_upwards [hg_ae.filter_mono (ae_mono (Measure.restrict_mono hV_sub_D le_rfl))]
          with x hx
        rw [hx]
      have hcoord_hol : ∀ i : Fin (m + 1), ∃ Ci : ℝ≥0,
          HolderOnWith Ci α (fun x ↦ g x i) K₀ := fun i ↦ by
        obtain ⟨di, hdi, _⟩ :=
          Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq u22
            (EuclideanSpace.single i 1)
        have hsol : ∀ v : W1p0 volume V 2,
            energyFormH1 a_cont 0 0 di (v : W1p volume V 2) = 0 := fun v ↦
          energyFormH1_zero_of_second_variation hf_c2 hreg hmin hVD hu22 i hdi ha_ae v
        obtain ⟨Ci, hCi⟩ :=
          holderOnWith_of_continuous_elliptic ha_ell ha_cont_V hsol hα0 hα1 hK₀ hK₀V
        have hdi_eq : W1p.value di =ᵐ[volume.restrict (V : Set E)] fun y ↦ W1p.gradient u y i :=
          value_partial_ae_eq_gradient_coord hV_sub_D hu22 i hdi
        refine ⟨Ci, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
        have hrx : g x i = preciseRepresentative volume (W1p.value di) x :=
          (preciseRepresentative_congr_ae_nhds (V.isOpen.mem_nhds (hK₀V hx)) hdi_eq).symm
        have hry : g y i = preciseRepresentative volume (W1p.value di) y :=
          (preciseRepresentative_congr_ae_nhds (V.isOpen.mem_nhds (hK₀V hy)) hdi_eq).symm
        rw [hrx, hry]
        exact hCi.dist_le_of_le hx hy le_rfl
      choose Ci hCi using hcoord_hol
      refine ⟨∑ i : Fin (m + 1), Ci i, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
      rw [hgrad_rep_eq x (hK₀D hx), hgrad_rep_eq y (hK₀D hy), dist_eq_norm]
      have hnorm_sum : ‖g x - g y‖ ≤ ∑ i : Fin (m + 1), |g x i - g y i| := by
        have hsq : ‖g x - g y‖ ^ 2 ≤ (∑ i : Fin (m + 1), |g x i - g y i|) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have h1 : ∀ i : Fin (m + 1), ‖(g x - g y) i‖ ^ 2 = |g x i - g y i| ^ 2 := fun i ↦ by
            rw [PiLp.sub_apply, Real.norm_eq_abs]
          simp_rw [h1]
          exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg _
        have hnn : 0 ≤ ∑ i : Fin (m + 1), |g x i - g y i| :=
          Finset.sum_nonneg fun i _ ↦ abs_nonneg _
        nlinarith [norm_nonneg (g x - g y), hnn, hsq]
      calc
        ‖g x - g y‖ ≤ ∑ i : Fin (m + 1), |g x i - g y i| := hnorm_sum
        _ ≤ ∑ i : Fin (m + 1), (Ci i : ℝ) * dist x y ^ (α : ℝ) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              simpa [Real.dist_eq] using (hCi i).dist_le_of_le hx hy le_rfl
        _ = ((∑ i : Fin (m + 1), Ci i : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
              rw [← Finset.sum_mul, NNReal.coe_sum]

end Papers.arxiv_2301_01072
