module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "On the spectra of
   multidimensional normal discrete Hausdorff operators", arXiv:2307.03271,
   https://arxiv.org/abs/2307.03271. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03271.Basic
public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.NormaloidOperator.DirectIntegral

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Hyperoctant Log-Mellin–Fourier Unitary Equivalence

This module constructs the unitary hyperoctant log-Mellin–Fourier equivalence
`hyperoctantMellinFourier d` from $L^2(\mathbb{R}^d)$ to
`DirectIntegral volume (EuclideanSpace ℂ (Octant d))` used in A. R. Mirotin,
*On the spectra of multidimensional normal discrete Hausdorff operators* (`arXiv:2307.03271`):

1. Partition of $\mathbb{R}^d$ (up to a Lebesgue null set of coordinate hyperplanes) into the $2^d$
   open hyperoctants indexed by `Octant d := Fin d → Bool`, with the exponential diffeomorphism
   `expOctant σ u = (octSign (σ r) * exp (-u r))_r` and its Jacobian identity.
2. The unitary hyperoctant Mellin transform `hyperoctantMellinEquiv d` and its composition
   `hyperoctantMellinFourier d` with `Lp.bochnerPlancherelEquiv`.
3. Intertwining of `Lp` translations `translateLp v` and constant fiber operators `constFiberOp L`
   with `Lp.bochnerPlancherelEquiv`.
-/

public section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2307_03271

section Hyperoctants

/-- Binary index type `Fin d → Bool` parametrizing the $2^d$ open hyperoctants of $\mathbb{R}^d$. -/
abbrev Octant (d : ℕ) : Type := Fin d → Bool

/-- Real sign `1` for `true` and `-1` for `false` associated to a Boolean hyperoctant bit. -/
@[expose]
def octSign (b : Bool) : ℝ := if b then 1 else -1

@[simp]
theorem octSign_true : octSign true = 1 := rfl

@[simp]
theorem octSign_false : octSign false = -1 := rfl

theorem octSign_ne_zero (b : Bool) : octSign b ≠ 0 := by
  cases b <;> norm_num

@[simp]
theorem abs_octSign (b : Bool) : |octSign b| = 1 := by
  cases b <;> norm_num

@[simp]
theorem octSign_sq (b : Bool) : octSign b ^ 2 = 1 := by
  cases b <;> norm_num

@[simp]
theorem octSign_mul_self (b : Bool) : octSign b * octSign b = 1 := by
  cases b <;> norm_num

@[simp]
theorem octSign_not (b : Bool) : octSign (!b) = -octSign b := by
  cases b <;> norm_num

theorem octSign_beq (a b : Bool) : octSign (a == b) = octSign a * octSign b := by
  cases a <;> cases b <;> norm_num

/-- Open hyperoctant $U_\sigma = \{x \in \mathbb{R}^d : \sigma_r x_r > 0 \ \forall r\}$ indexed by
`σ : Octant d`. -/
@[expose]
def hyperoctant {d : ℕ} (σ : Octant d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ r : Fin d, 0 < octSign (σ r) * x r}

theorem mem_hyperoctant_iff {d : ℕ} {σ : Octant d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ hyperoctant σ ↔ ∀ r : Fin d, 0 < octSign (σ r) * x r :=
  Iff.rfl

theorem isOpen_hyperoctant {d : ℕ} (σ : Octant d) : IsOpen (hyperoctant σ) := by
  have hset :
      hyperoctant σ =
        ⋂ r : Fin d, {x : EuclideanSpace ℝ (Fin d) | 0 < octSign (σ r) * x r} := by
    ext x
    simp [hyperoctant]
  rw [hset]
  refine isOpen_iInter_of_finite fun r ↦ ?_
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ octSign (σ r) * x r :=
    continuous_const.mul (EuclideanSpace.proj r).continuous
  exact isOpen_lt continuous_const hcont

theorem measurableSet_hyperoctant {d : ℕ} (σ : Octant d) : MeasurableSet (hyperoctant σ) :=
  (isOpen_hyperoctant σ).measurableSet

theorem disjoint_hyperoctant {d : ℕ} :
    Pairwise (fun σ τ : Octant d ↦ Disjoint (hyperoctant σ) (hyperoctant τ)) := by
  intro σ τ hne
  refine Set.disjoint_left.mpr fun x hσ hτ ↦ ?_
  have hr : ∃ r : Fin d, σ r ≠ τ r := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨r, hr⟩ := hr
  have h1 := hσ r
  have h2 := hτ r
  cases hσr : σ r <;> cases hτr : τ r
  · exact absurd (hσr.trans hτr.symm) hr
  · simp [hσr, hτr] at h1 h2; linarith
  · simp [hσr, hτr] at h1 h2; linarith
  · exact absurd (hσr.trans hτr.symm) hr

theorem neg_mem_hyperoctant_iff {d : ℕ} (σ : Octant d) (x : EuclideanSpace ℝ (Fin d)) :
    -x ∈ hyperoctant σ ↔ x ∈ hyperoctant (fun r ↦ !(σ r)) := by
  simp [hyperoctant, octSign_not]

/-- Almost every point of $\mathbb{R}^d$ lies in the disjoint union $\bigcup_{\sigma} U_\sigma$
(for $d = 0$, all of $\mathbb{R}^0$ lies in the unique hyperoctant). -/
theorem ae_mem_iUnion_hyperoctant (d : ℕ) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, x ∈ ⋃ σ : Octant d, hyperoctant σ := by
  have hsub : (⋃ σ : Octant d, hyperoctant σ)ᶜ ⊆
      ⋃ r : Fin d,
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) r).toLinearMap.ker :
          Set (EuclideanSpace ℝ (Fin d))) := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_iUnion, mem_hyperoctant_iff, not_exists,
      not_forall, not_lt, SetLike.mem_coe, LinearMap.mem_ker] at hx ⊢
    by_contra hnz
    push Not at hnz
    obtain ⟨r, hr⟩ := hx fun r ↦ decide (0 < x r)
    by_cases hpos : 0 < x r
    · rw [decide_eq_true hpos, octSign_true, one_mul] at hr
      exact hpos.not_ge hr
    · have hneg : x r < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hnz r)
      rw [decide_eq_false hpos, octSign_false, neg_mul, one_mul] at hr
      linarith
  have hnull : (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (⋃ σ : Octant d, hyperoctant σ)ᶜ = 0 := by
    refine measure_mono_null hsub (measure_iUnion_null fun r ↦ ?_)
    have hne_top :
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) r).toLinearMap.ker ≠ ⊤ := by
      intro htop
      let e : EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm (Pi.single r 1)
      have he : e ∈ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) r).toLinearMap.ker :=
        htop ▸ Submodule.mem_top
      rw [LinearMap.mem_ker] at he
      change e r = 0 at he
      simp [e] at he
    exact Measure.addHaar_submodule volume _ hne_top
  exact ae_iff.mpr hnull

/-- Exponential diffeomorphism $\exp_\sigma : \mathbb{R}^d \to U_\sigma$ given by
$(\exp_\sigma u)_r = \mathrm{octSign}(\sigma_r) e^{-u_r}$. -/
@[expose]
noncomputable def expOctant {d : ℕ} (σ : Octant d) (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun r ↦ octSign (σ r) * Real.exp (-u r)

@[simp]
theorem expOctant_apply {d : ℕ} (σ : Octant d) (u : EuclideanSpace ℝ (Fin d)) (r : Fin d) :
    expOctant σ u r = octSign (σ r) * Real.exp (-u r) :=
  rfl

/-- Inverse logarithmic map $x \mapsto (-\log |x_r|)_r$ sending each open hyperoctant onto
$\mathbb{R}^d$. -/
@[expose]
noncomputable def logOctant {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun r ↦ -Real.log |x r|

@[simp]
theorem logOctant_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (r : Fin d) :
    logOctant x r = -Real.log |x r| :=
  rfl

theorem expOctant_mem_hyperoctant {d : ℕ} (σ : Octant d) (u : EuclideanSpace ℝ (Fin d)) :
    expOctant σ u ∈ hyperoctant σ := by
  intro r
  rw [expOctant_apply, ← mul_assoc, octSign_mul_self, one_mul]
  exact Real.exp_pos _

theorem logOctant_expOctant {d : ℕ} (σ : Octant d) (u : EuclideanSpace ℝ (Fin d)) :
    logOctant (expOctant σ u) = u := by
  ext r
  rw [logOctant_apply, expOctant_apply, abs_mul, abs_octSign, one_mul,
    abs_of_pos (Real.exp_pos _), Real.log_exp, neg_neg]

theorem expOctant_logOctant {d : ℕ} {σ : Octant d} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ hyperoctant σ) : expOctant σ (logOctant x) = x := by
  ext r
  rw [expOctant_apply, logOctant_apply, neg_neg]
  have hpos : 0 < octSign (σ r) * x r := hx r
  have hx_ne : x r ≠ 0 := by
    intro h0
    simp [h0] at hpos
  rw [Real.exp_log (abs_pos.mpr hx_ne)]
  cases hσr : σ r
  · have hx_neg : x r < 0 := by
      simp [hσr] at hpos
      linarith
    simp [abs_of_neg hx_neg]
  · have hx_pos : 0 < x r := by
      simpa [hσr] using hpos
    simp [abs_of_pos hx_pos]

theorem injective_expOctant {d : ℕ} (σ : Octant d) : Function.Injective (expOctant σ) := by
  intro u v huv
  have h := congrArg logOctant huv
  rwa [logOctant_expOctant, logOctant_expOctant] at h

theorem image_expOctant_univ {d : ℕ} (σ : Octant d) :
    expOctant σ '' Set.univ = hyperoctant σ := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨logOctant x, Set.mem_univ _, expOctant_logOctant hx⟩⟩
  rintro ⟨u, -, rfl⟩
  exact expOctant_mem_hyperoctant σ u

theorem continuous_expOctant {d : ℕ} (σ : Octant d) : Continuous (expOctant σ) := by
  have hpi : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ fun r : Fin d ↦
      octSign (σ r) * Real.exp (-u r) :=
    continuous_pi fun r ↦ continuous_const.mul
      (Real.continuous_exp.comp (EuclideanSpace.proj r).continuous.neg)
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp hpi

theorem measurable_expOctant {d : ℕ} (σ : Octant d) : Measurable (expOctant σ) :=
  (continuous_expOctant σ).measurable

theorem measurable_logOctant {d : ℕ} : Measurable (logOctant (d := d)) := by
  have hpi : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ fun r : Fin d ↦ -Real.log |x r| :=
    measurable_pi_iff.mpr fun r ↦
      (Real.measurable_log.comp (continuous_abs.measurable.comp
        (EuclideanSpace.proj r).continuous.measurable)).neg
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp hpi

private noncomputable def expOctantFDeriv {d : ℕ} (σ : Octant d)
    (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (Matrix.toEuclideanLin
    (Matrix.diagonal fun r : Fin d ↦ -octSign (σ r) * Real.exp (-u r))).toContinuousLinearMap

private lemma hasFDerivAt_expOctant {d : ℕ} (σ : Octant d) (u : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (expOctant σ) (expOctantFDeriv σ u) u := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  let g : (Fin d → ℝ) → (Fin d → ℝ) := fun w r ↦ octSign (σ r) * Real.exp (-w r)
  let L₁ : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.pi fun r ↦
      (-octSign (σ r) * Real.exp (-u r)) • ContinuousLinearMap.proj (R := ℝ) r
  have hg : HasFDerivAt g L₁ (e u) := by
    rw [hasFDerivAt_pi]
    intro r
    have hd1 : HasDerivAt (fun t : ℝ ↦ octSign (σ r) * Real.exp (-t))
        (-octSign (σ r) * Real.exp (-u r)) (u r) := by
      have h1 := ((hasDerivAt_neg (u r)).exp).const_mul (octSign (σ r))
      refine h1.congr_deriv ?_
      change octSign (σ r) * (Real.exp (-u r) * -1) = -octSign (σ r) * Real.exp (-u r)
      ring
    have hd2 := hd1.comp_hasFDerivAt (e u) (ContinuousLinearMap.proj (R := ℝ) r).hasFDerivAt
    refine hd2.congr_fderiv ?_
    ext w
    simp [smul_eq_mul]
  have hcomp : HasFDerivAt (fun x ↦ e.symm (g (e x)))
      ((e.symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d)).comp
        (L₁.comp (e : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ)))) u :=
    (e.symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d)).hasFDerivAt.comp u
      (hg.comp u (e : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ)).hasFDerivAt)
  refine hcomp.congr_fderiv ?_
  ext v r
  simp [expOctantFDeriv, L₁, e, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

private lemma abs_det_expOctantFDeriv {d : ℕ} (σ : Octant d) (u : EuclideanSpace ℝ (Fin d)) :
    |(expOctantFDeriv σ u).det| = Real.exp (-∑ r : Fin d, u r) := by
  have hdet : (expOctantFDeriv σ u).det = ∏ r : Fin d, (-octSign (σ r) * Real.exp (-u r)) := by
    change LinearMap.det (expOctantFDeriv σ u).toLinearMap = _
    have hl : (expOctantFDeriv σ u).toLinearMap =
        Matrix.toLpLin 2 2 (Matrix.diagonal fun r : Fin d ↦ -octSign (σ r) * Real.exp (-u r)) :=
      rfl
    rw [hl, LinearMap.det_toLpLin, Matrix.det_diagonal]
  rw [hdet, Finset.abs_prod]
  have hprod : (∏ r : Fin d, |-octSign (σ r) * Real.exp (-u r)|) =
      ∏ r : Fin d, Real.exp (-u r) := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [abs_mul, abs_neg, abs_octSign, one_mul, abs_of_pos (Real.exp_pos _)]
  rw [hprod, ← Real.exp_sum, Finset.sum_neg_distrib]

theorem lintegral_hyperoctant_eq {d : ℕ} (σ : Octant d)
    (g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ∫⁻ x in hyperoctant σ, g x ∂volume =
      ∫⁻ u : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (Real.exp (-∑ r : Fin d, u r)) * g (expOctant σ u) ∂volume := by
  have himg := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume : Measure (EuclideanSpace ℝ (Fin d))) MeasurableSet.univ
    (fun u _ ↦ (hasFDerivAt_expOctant σ u).hasFDerivWithinAt)
    (injective_expOctant σ).injOn g
  rw [image_expOctant_univ σ, Measure.restrict_univ] at himg
  rw [himg]
  refine lintegral_congr fun u ↦ ?_
  rw [abs_det_expOctantFDeriv]

theorem quasiMeasurePreserving_expOctant {d : ℕ} (σ : Octant d) :
    QuasiMeasurePreserving (expOctant σ)
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨(measurable_expOctant σ).aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
  rw [Measure.map_apply (measurable_expOctant σ) hs]
  have hint0 : ∫⁻ u : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (Real.exp (-∑ r : Fin d, u r)) *
        ((expOctant σ) ⁻¹' s).indicator 1 u ∂volume = 0 := by
    have hcongr : (fun u : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (Real.exp (-∑ r : Fin d, u r)) *
          ((expOctant σ) ⁻¹' s).indicator 1 u) =
        fun u ↦ ENNReal.ofReal (Real.exp (-∑ r : Fin d, u r)) *
          s.indicator 1 (expOctant σ u) := by
      ext u
      by_cases hu : expOctant σ u ∈ s <;> simp [Set.indicator, hu]
    rw [hcongr, ← lintegral_hyperoctant_eq σ (s.indicator 1)]
    refine le_antisymm ?_ bot_le
    calc ∫⁻ x in hyperoctant σ, s.indicator 1 x ∂volume
        ≤ ∫⁻ x : EuclideanSpace ℝ (Fin d), s.indicator 1 x ∂volume :=
          lintegral_mono' Measure.restrict_le_self le_rfl
      _ = volume s := lintegral_indicator_one hs
      _ = 0 := h0
  have hmeas : AEMeasurable (fun u : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (Real.exp (-∑ r : Fin d, u r)) *
        ((expOctant σ) ⁻¹' s).indicator 1 u) volume := by
    refine AEMeasurable.mul ?_ ((aemeasurable_indicator_iff
      ((measurable_expOctant σ) hs)).mpr aemeasurable_const)
    exact (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
      ((continuous_finsetSum Finset.univ fun r _ ↦
        (EuclideanSpace.proj r).continuous).neg))).aemeasurable
  have hae := (lintegral_eq_zero_iff' hmeas).mp hint0
  have hnull : ∀ᵐ u : EuclideanSpace ℝ (Fin d) ∂volume, u ∉ (expOctant σ) ⁻¹' s := by
    filter_upwards [hae] with u hu
    intro hmem
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-∑ r : Fin d, u r)) :=
      ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    simp only [Set.indicator_of_mem hmem, Pi.one_apply, mul_one] at hu
    exact hpos.ne' hu
  have hpre : ((expOctant σ) ⁻¹' s) = {u | ¬ u ∉ (expOctant σ) ⁻¹' s} := by
    ext u
    simp
  rw [hpre]
  exact ae_iff.mp hnull

theorem quasiMeasurePreserving_logOctant (d : ℕ) :
    QuasiMeasurePreserving (logOctant (d := d))
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨measurable_logOctant.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
  rw [Measure.map_apply measurable_logOctant hs]
  have hs_ae : ∀ᵐ u : EuclideanSpace ℝ (Fin d) ∂volume, u ∉ s := ae_iff.mpr (by simpa using h0)
  have hterm : ∀ σ : Octant d, volume (hyperoctant σ ∩ logOctant ⁻¹' s) = 0 := by
    intro σ
    rw [Set.inter_comm, ← Measure.restrict_apply (measurable_logOctant hs),
      ← lintegral_indicator_one (measurable_logOctant hs),
      lintegral_hyperoctant_eq σ ((logOctant ⁻¹' s).indicator 1)]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hs_ae] with u hu
    have hnot : expOctant σ u ∉ logOctant ⁻¹' s := by
      simpa [Set.mem_preimage, logOctant_expOctant] using hu
    simp [Set.indicator_of_notMem hnot]
  have hcov : logOctant ⁻¹' s ⊆
      (⋃ σ : Octant d, hyperoctant σ)ᶜ ∪ ⋃ σ : Octant d, (hyperoctant σ ∩ logOctant ⁻¹' s) := by
    intro x hx
    by_cases hU : x ∈ ⋃ σ : Octant d, hyperoctant σ
    · obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp hU
      exact Or.inr (Set.mem_iUnion.mpr ⟨σ, hσ, hx⟩)
    · exact Or.inl hU
  refine measure_mono_null hcov
    (measure_union_null (ae_iff.mp (ae_mem_iUnion_hyperoctant d)) ?_)
  exact measure_iUnion_null hterm

end Hyperoctants

section HyperoctantMellin

private noncomputable def mellinWeight {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * ∑ r : Fin d, u r)

private lemma continuous_mellinWeight (d : ℕ) : Continuous (mellinWeight (d := d)) :=
  Real.continuous_exp.comp
    (continuous_const.mul (continuous_finsetSum Finset.univ fun r _ ↦
      (EuclideanSpace.proj r).continuous))

private noncomputable def mellinForwardFun {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℂ (Octant d) :=
  (EuclideanSpace.equiv (Octant d) ℂ).symm fun σ ↦
    ((mellinWeight u : ℝ) : ℂ) * f (expOctant σ u)

private noncomputable def mellinInvFun {d : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Octant d))
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  if ∀ r : Fin d, x r ≠ 0 then
    ((Real.exp (-(1 / 2 : ℝ) * ∑ r : Fin d, Real.log |x r|) : ℝ) : ℂ) *
      G (logOctant x) (fun r ↦ decide (0 < x r))
  else 0

private lemma enorm_rpow_two_ofReal {E : Type*} [NormedAddCommGroup E] (x : E) :
    ‖x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg x) (by norm_num),
    ← Real.rpow_natCast ‖x‖ 2, Nat.cast_ofNat]

private lemma ae_mellinForwardFun_aestronglyMeasurable {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    AEStronglyMeasurable (mellinForwardFun (⇑f)) volume := by
  have hsum_eq : mellinForwardFun (⇑f) = ∑ σ : Octant d, fun u : EuclideanSpace ℝ (Fin d) ↦
      (EuclideanSpace.equiv (Octant d) ℂ).symm
        (Pi.single σ (((mellinWeight u : ℝ) : ℂ) * f (expOctant σ u))) := by
    ext u τ
    rw [Finset.sum_apply]
    change ((mellinWeight u : ℝ) : ℂ) * f (expOctant τ u) =
      (∑ σ : Octant d, (EuclideanSpace.equiv (Octant d) ℂ).symm
        (Pi.single σ (((mellinWeight u : ℝ) : ℂ) * f (expOctant σ u)))).ofLp τ
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp
  rw [hsum_eq]
  refine Finset.aestronglyMeasurable_sum (Finset.univ : Finset (Octant d)) fun σ _ ↦ ?_
  have hsingle : Continuous fun z : ℂ ↦
      (EuclideanSpace.equiv (Octant d) ℂ).symm (Pi.single σ z) := by
    refine (EuclideanSpace.equiv (Octant d) ℂ).symm.continuous.comp (continuous_pi fun τ ↦ ?_)
    by_cases h : τ = σ
    · subst h
      have hfun : (fun z : ℂ ↦ (Pi.single τ z : Octant d → ℂ) τ) = id := by
        ext z
        simp
      rw [hfun]
      exact continuous_id
    · simp [h, continuous_const]
  have hw : AEStronglyMeasurable (fun u : EuclideanSpace ℝ (Fin d) ↦
      ((mellinWeight u : ℝ) : ℂ)) volume :=
    (Complex.continuous_ofReal.comp (continuous_mellinWeight d)).aestronglyMeasurable
  have hf : AEStronglyMeasurable (fun u : EuclideanSpace ℝ (Fin d) ↦ f (expOctant σ u)) volume :=
    (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving (quasiMeasurePreserving_expOctant σ)
  exact hsingle.comp_aestronglyMeasurable (hw.mul hf)

private lemma setLIntegral_iUnion_hyperoctant_eq {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ∫⁻ x in ⋃ σ : Octant d, hyperoctant σ, g x ∂volume =
      ∫⁻ x : EuclideanSpace ℝ (Fin d), g x ∂volume := by
  have h := MeasureTheory.setLIntegral_congr (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (f := g) (s := ⋃ σ : Octant d, hyperoctant σ) (t := Set.univ) (by
      filter_upwards [ae_mem_iUnion_hyperoctant d] with x hx
      simp [hx])
  simpa only [Measure.restrict_univ] using h

private lemma eLpNorm_mellinForwardFun {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    eLpNorm (mellinForwardFun (⇑f)) 2 volume = eLpNorm (⇑f) 2 volume := by
  have hm := ae_mellinForwardFun_aestronglyMeasurable f
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hm,
    eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) (Lp.aestronglyMeasurable f),
    eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofNat]
  congr 1
  have hpoint : (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖mellinForwardFun (⇑f) u‖ₑ ^ (2 : ℝ)) =
      fun u ↦ ∑ σ : Octant d, ENNReal.ofReal (Real.exp (-∑ r : Fin d, u r)) *
        ‖f (expOctant σ u)‖ₑ ^ (2 : ℝ) := by
    ext u
    rw [enorm_rpow_two_ofReal, PiLp.norm_sq_eq_of_L2]
    have hsum_nn : ∀ σ : Octant d, 0 ≤ ‖(mellinForwardFun (⇑f) u).ofLp σ‖ ^ 2 := fun _ ↦
      sq_nonneg _
    rw [ENNReal.ofReal_sum_of_nonneg fun σ _ ↦ hsum_nn σ]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    change ENNReal.ofReal (‖((mellinWeight u : ℝ) : ℂ) * f (expOctant σ u)‖ ^ 2) = _
    dsimp only [mellinWeight]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
      ENNReal.ofReal_mul (sq_nonneg _), ← enorm_rpow_two_ofReal]
    congr 1
    rw [sq, ← Real.exp_add]
    congr 2
    ring
  rw [hpoint, lintegral_finsetSum' (Finset.univ : Finset (Octant d))]
  · calc ∑ σ : Octant d, ∫⁻ u : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (Real.exp (-∑ r : Fin d, u r)) * ‖f (expOctant σ u)‖ₑ ^ (2 : ℝ) ∂volume
        = ∑ σ : Octant d, ∫⁻ x in hyperoctant σ, ‖f x‖ₑ ^ (2 : ℝ) ∂volume := by
          refine Finset.sum_congr rfl fun σ _ ↦
            (lintegral_hyperoctant_eq σ fun x ↦ ‖f x‖ₑ ^ (2 : ℝ)).symm
      _ = ∑' σ : Octant d, ∫⁻ x in hyperoctant σ, ‖f x‖ₑ ^ (2 : ℝ) ∂volume :=
          (tsum_fintype _).symm
      _ = ∫⁻ x in ⋃ σ : Octant d, hyperoctant σ, ‖f x‖ₑ ^ (2 : ℝ) ∂volume :=
          (lintegral_iUnion measurableSet_hyperoctant disjoint_hyperoctant _).symm
      _ = ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖f x‖ₑ ^ (2 : ℝ) ∂volume :=
          setLIntegral_iUnion_hyperoctant_eq _
  · intro σ _
    refine (ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp
        ((continuous_finsetSum Finset.univ fun r _ ↦
          (EuclideanSpace.proj r).continuous).measurable.neg))).aemeasurable.mul ?_
    exact (((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
      (quasiMeasurePreserving_expOctant σ)).eNorm).pow_const _

private lemma memLp_mellinForwardFun {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    MemLp (mellinForwardFun (⇑f)) 2 volume := by
  rw [MemLp, eLpNorm_mellinForwardFun f]
  exact Lp.eLpNorm_lt_top f

private lemma ae_mellinInvFun_eq_sum {d : ℕ}
    (G : DirectIntegral (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (EuclideanSpace ℂ (Octant d))) :
    mellinInvFun (⇑G) =ᵐ[volume] fun x ↦ ∑ σ : Octant d, (hyperoctant σ).indicator
      (fun y ↦ ((Real.exp (-(1 / 2 : ℝ) * ∑ r : Fin d, Real.log |y r|) : ℝ) : ℂ) *
        (G (logOctant y)).ofLp σ) x := by
  filter_upwards [ae_mem_iUnion_hyperoctant d] with x hx
  obtain ⟨σ₀, hσ₀⟩ := Set.mem_iUnion.mp hx
  have hnz : ∀ r : Fin d, x r ≠ 0 := fun r hr ↦ by
    have hpos := hσ₀ r
    rw [hr, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hdec : (fun r : Fin d ↦ decide (0 < x r)) = σ₀ := by
    ext r
    have hpos := hσ₀ r
    cases hσ : σ₀ r
    · simp only [hσ, octSign_false, neg_mul, one_mul, neg_pos] at hpos
      exact decide_eq_false (not_lt.mpr hpos.le)
    · simp only [hσ, octSign_true, one_mul] at hpos
      exact decide_eq_true hpos
  have hind : ∀ σ : Octant d, (hyperoctant σ).indicator
      (fun y ↦ ((Real.exp (-(1 / 2 : ℝ) * ∑ r : Fin d, Real.log |y r|) : ℝ) : ℂ) *
        (G (logOctant y)).ofLp σ) x =
      if σ = σ₀ then ((Real.exp (-(1 / 2 : ℝ) * ∑ r : Fin d, Real.log |x r|) : ℝ) : ℂ) *
        (G (logOctant x)).ofLp σ₀ else 0 := by
    intro σ
    by_cases hσ : σ = σ₀
    · subst hσ
      simp [Set.indicator_of_mem hσ₀]
    · have hdisj := disjoint_hyperoctant (Ne.symm hσ)
      have hnot : x ∉ hyperoctant σ := Set.disjoint_left.mp hdisj hσ₀
      simp [Set.indicator_of_notMem hnot, hσ]
  rw [mellinInvFun, ite_eq_left_iff.mpr fun h ↦ absurd hnz h, hdec]
  calc ((Real.exp (-(1 / 2 : ℝ) * ∑ r : Fin d, Real.log |x r|) : ℝ) : ℂ) *
        (G (logOctant x)).ofLp σ₀
      = ∑ σ : Octant d, if σ = σ₀ then
          ((Real.exp (-(1 / 2 : ℝ) * ∑ r : Fin d, Real.log |x r|) : ℝ) : ℂ) *
            (G (logOctant x)).ofLp σ₀
        else 0 := by simp
    _ = ∑ σ : Octant d, (hyperoctant σ).indicator
          (fun y ↦ ((Real.exp (-(1 / 2 : ℝ) * ∑ r : Fin d, Real.log |y r|) : ℝ) : ℂ) *
            (G (logOctant y)).ofLp σ) x :=
        Finset.sum_congr rfl fun σ _ ↦ (hind σ).symm

private lemma ae_mellinInvFun_aestronglyMeasurable {d : ℕ}
    (G : DirectIntegral (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (EuclideanSpace ℂ (Octant d))) :
    AEStronglyMeasurable (mellinInvFun (⇑G)) volume := by
  refine AEStronglyMeasurable.congr ?_ (ae_mellinInvFun_eq_sum G).symm
  have hsum_fn : (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ σ : Octant d, (hyperoctant σ).indicator
      (fun y ↦ ((Real.exp (-(1 / 2 : ℝ) * ∑ r : Fin d, Real.log |y r|) : ℝ) : ℂ) *
        (G (logOctant y)).ofLp σ) x) =
      ∑ σ : Octant d, fun x : EuclideanSpace ℝ (Fin d) ↦ (hyperoctant σ).indicator
        (fun y ↦ ((Real.exp (-(1 / 2 : ℝ) * ∑ r : Fin d, Real.log |y r|) : ℝ) : ℂ) *
          (G (logOctant y)).ofLp σ) x := by
    ext x
    rw [Finset.sum_apply]
  rw [hsum_fn]
  refine Finset.aestronglyMeasurable_sum (Finset.univ : Finset (Octant d)) fun σ _ ↦ ?_
  refine AEStronglyMeasurable.indicator ?_ (measurableSet_hyperoctant σ)
  have h1 : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦
      ((Real.exp (-(1 / 2 : ℝ) * ∑ r : Fin d, Real.log |y r|) : ℝ) : ℂ)) volume :=
    (Complex.continuous_ofReal.measurable.comp (Real.measurable_exp.comp
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ ↦
        Real.measurable_log.comp (continuous_abs.measurable.comp
          (EuclideanSpace.proj r).continuous.measurable))))).aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ (G (logOctant y)).ofLp σ)
      volume := by
    have hcomp := (Lp.aestronglyMeasurable G).comp_quasiMeasurePreserving
      (quasiMeasurePreserving_logOctant d)
    let projσ : EuclideanSpace ℂ (Octant d) →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (R := ℂ) σ).comp
        (EuclideanSpace.equiv (Octant d) ℂ :
          EuclideanSpace ℂ (Octant d) →L[ℂ] (Octant d → ℂ))
    exact projσ.continuous.comp_aestronglyMeasurable hcomp
  exact h1.mul h2

private lemma eLpNorm_mellinInvFun {d : ℕ}
    (G : DirectIntegral (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (EuclideanSpace ℂ (Octant d))) :
    eLpNorm (mellinInvFun (⇑G)) 2 volume = eLpNorm (⇑G) 2 volume := by
  have hm := ae_mellinInvFun_aestronglyMeasurable G
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hm,
    eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) (Lp.aestronglyMeasurable G),
    eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofNat]
  congr 1
  calc ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖mellinInvFun (⇑G) x‖ₑ ^ (2 : ℝ) ∂volume
      = ∫⁻ x in ⋃ σ : Octant d, hyperoctant σ, ‖mellinInvFun (⇑G) x‖ₑ ^ (2 : ℝ) ∂volume :=
        (setLIntegral_iUnion_hyperoctant_eq _).symm
    _ = ∑' σ : Octant d, ∫⁻ x in hyperoctant σ, ‖mellinInvFun (⇑G) x‖ₑ ^ (2 : ℝ) ∂volume :=
        lintegral_iUnion measurableSet_hyperoctant disjoint_hyperoctant _
    _ = ∑ σ : Octant d, ∫⁻ x in hyperoctant σ, ‖mellinInvFun (⇑G) x‖ₑ ^ (2 : ℝ) ∂volume :=
        tsum_fintype _
    _ = ∑ σ : Octant d, ∫⁻ u : EuclideanSpace ℝ (Fin d),
          ‖(G u).ofLp σ‖ₑ ^ (2 : ℝ) ∂volume := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [lintegral_hyperoctant_eq σ (fun x ↦ ‖mellinInvFun (⇑G) x‖ₑ ^ (2 : ℝ))]
        refine lintegral_congr fun u ↦ ?_
        have hx : expOctant σ u ∈ hyperoctant σ := expOctant_mem_hyperoctant σ u
        have hnz : ∀ r : Fin d, expOctant σ u r ≠ 0 := fun r hr ↦ by
          have hpos := hx r
          rw [hr, mul_zero] at hpos
          exact lt_irrefl 0 hpos
        have hdec : (fun r : Fin d ↦ decide (0 < expOctant σ u r)) = σ := by
          ext r
          have hpos := hx r
          cases hσr : σ r
          · simp only [hσr, octSign_false, neg_mul, one_mul, neg_pos] at hpos
            exact decide_eq_false (not_lt.mpr hpos.le)
          · simp only [hσr, octSign_true, one_mul] at hpos
            exact decide_eq_true hpos
        have hlog_sum : ∑ r : Fin d, Real.log |expOctant σ u r| = -∑ r : Fin d, u r := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [expOctant_apply, abs_mul, abs_octSign, one_mul, abs_of_pos (Real.exp_pos _),
            Real.log_exp]
        rw [mellinInvFun, ite_eq_left_iff.mpr fun h ↦ absurd hnz h, hdec, logOctant_expOctant,
          hlog_sum, enorm_rpow_two_ofReal, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ENNReal.ofReal_mul (sq_nonneg _),
          ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, sq, ← Real.exp_add,
          ← Real.exp_add]
        have hexp0 : -∑ r : Fin d, u r +
            (-(1 / 2 : ℝ) * -∑ r : Fin d, u r + -(1 / 2 : ℝ) * -∑ r : Fin d, u r) = 0 := by
          ring
        rw [hexp0, Real.exp_zero, ENNReal.ofReal_one, one_mul, enorm_rpow_two_ofReal]
    _ = ∫⁻ u : EuclideanSpace ℝ (Fin d), ∑ σ : Octant d, ‖(G u).ofLp σ‖ₑ ^ (2 : ℝ) ∂volume := by
        refine (lintegral_finsetSum' (Finset.univ : Finset (Octant d)) fun σ _ ↦ ?_).symm
        let projσ : EuclideanSpace ℂ (Octant d) →L[ℂ] ℂ :=
          (ContinuousLinearMap.proj (R := ℂ) σ).comp
            (EuclideanSpace.equiv (Octant d) ℂ :
              EuclideanSpace ℂ (Octant d) →L[ℂ] (Octant d → ℂ))
        exact ((projσ.continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable G)).eNorm).pow_const _
    _ = ∫⁻ u : EuclideanSpace ℝ (Fin d), ‖G u‖ₑ ^ (2 : ℝ) ∂volume := by
        refine lintegral_congr fun u ↦ ?_
        rw [enorm_rpow_two_ofReal, PiLp.norm_sq_eq_of_L2,
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
        refine Finset.sum_congr rfl fun σ _ ↦ enorm_rpow_two_ofReal _

private lemma memLp_mellinInvFun {d : ℕ}
    (G : DirectIntegral (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (EuclideanSpace ℂ (Octant d))) :
    MemLp (mellinInvFun (⇑G)) 2 volume := by
  rw [MemLp, eLpNorm_mellinInvFun G]
  exact Lp.eLpNorm_lt_top G

/-- Unitary hyperoctant log-Mellin equivalence
`L²(ℝ^d) ≃ₗᵢ[ℂ] DirectIntegral volume (EuclideanSpace ℂ (Octant d))`. -/
noncomputable def hyperoctantMellinEquiv (d : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      DirectIntegral (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (EuclideanSpace ℂ (Octant d)) where
  toFun f := (memLp_mellinForwardFun f).toLp (mellinForwardFun (⇑f))
  invFun G := (memLp_mellinInvFun G).toLp (mellinInvFun (⇑G))
  map_add' f g := Lp.ext <| by
    have hae_comp : ∀ᵐ u : EuclideanSpace ℝ (Fin d) ∂volume, ∀ σ : Octant d,
        (⇑(f + g) : _ → ℂ) (expOctant σ u) =
          (⇑f : _ → ℂ) (expOctant σ u) + (⇑g : _ → ℂ) (expOctant σ u) := by
      rw [ae_all_iff]
      intro σ
      exact (quasiMeasurePreserving_expOctant σ).ae_eq_comp (Lp.coeFn_add f g)
    filter_upwards [(memLp_mellinForwardFun (f + g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_mellinForwardFun f).toLp (mellinForwardFun (⇑f)))
        ((memLp_mellinForwardFun g).toLp (mellinForwardFun (⇑g))),
      (memLp_mellinForwardFun f).coeFn_toLp, (memLp_mellinForwardFun g).coeFn_toLp,
      hae_comp] with u hfg hadd hf hg hcomp
    change ((memLp_mellinForwardFun (f + g)).toLp (mellinForwardFun (⇑(f + g)))) u =
      ((memLp_mellinForwardFun f).toLp (mellinForwardFun (⇑f)) +
        (memLp_mellinForwardFun g).toLp (mellinForwardFun (⇑g))) u
    rw [hfg, hadd, Pi.add_apply, hf, hg]
    ext σ
    change ((mellinWeight u : ℝ) : ℂ) * (⇑(f + g) : _ → ℂ) (expOctant σ u) =
      ((mellinWeight u : ℝ) : ℂ) * (⇑f : _ → ℂ) (expOctant σ u) +
        ((mellinWeight u : ℝ) : ℂ) * (⇑g : _ → ℂ) (expOctant σ u)
    rw [hcomp σ, mul_add]
  map_smul' c f := Lp.ext <| by
    have hae_comp : ∀ᵐ u : EuclideanSpace ℝ (Fin d) ∂volume, ∀ σ : Octant d,
        (⇑(c • f) : _ → ℂ) (expOctant σ u) = c * (⇑f : _ → ℂ) (expOctant σ u) := by
      rw [ae_all_iff]
      intro σ
      exact (quasiMeasurePreserving_expOctant σ).ae_eq_comp (Lp.coeFn_smul c f)
    filter_upwards [(memLp_mellinForwardFun (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_mellinForwardFun f).toLp (mellinForwardFun (⇑f))),
      (memLp_mellinForwardFun f).coeFn_toLp, hae_comp] with u hcf hsm hf hcomp
    change ((memLp_mellinForwardFun (c • f)).toLp (mellinForwardFun (⇑(c • f)))) u =
      (c • (memLp_mellinForwardFun f).toLp (mellinForwardFun (⇑f))) u
    rw [hcf, hsm, Pi.smul_apply, hf]
    ext σ
    change ((mellinWeight u : ℝ) : ℂ) * (⇑(c • f) : _ → ℂ) (expOctant σ u) =
      c * (((mellinWeight u : ℝ) : ℂ) * (⇑f : _ → ℂ) (expOctant σ u))
    rw [hcomp σ]
    ring
  left_inv f := Lp.ext <| by
    let G₀ := (memLp_mellinForwardFun f).toLp (mellinForwardFun (⇑f))
    have hae_log := (quasiMeasurePreserving_logOctant d).ae_eq_comp
      (memLp_mellinForwardFun f).coeFn_toLp
    filter_upwards [(memLp_mellinInvFun G₀).coeFn_toLp, hae_log,
      ae_mem_iUnion_hyperoctant d] with x hx1 hx2 hU
    obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp hU
    have hnz : ∀ r : Fin d, x r ≠ 0 := fun r hr ↦ by
      have hpos := hσ r
      rw [hr, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    have hdec : (fun r : Fin d ↦ decide (0 < x r)) = σ := by
      ext r
      have hpos := hσ r
      cases hσr : σ r
      · simp only [hσr, octSign_false, neg_mul, one_mul, neg_pos] at hpos
        exact decide_eq_false (not_lt.mpr hpos.le)
      · simp only [hσr, octSign_true, one_mul] at hpos
        exact decide_eq_true hpos
    change ((memLp_mellinInvFun G₀).toLp (mellinInvFun (⇑G₀))) x = f x
    rw [hx1, mellinInvFun, ite_eq_left_iff.mpr fun h ↦ absurd hnz h]
    dsimp only [Function.comp_apply] at hx2
    rw [hx2, hdec]
    change ((Real.exp (-(1 / 2 : ℝ) * ∑ r : Fin d, Real.log |x r|) : ℝ) : ℂ) *
        (((mellinWeight (logOctant x) : ℝ) : ℂ) * f (expOctant σ (logOctant x))) = f x
    rw [expOctant_logOctant hσ, mellinWeight, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    have hsum_log : (∑ r : Fin d, logOctant x r) = -∑ r : Fin d, Real.log |x r| := by
      simp [logOctant_apply, Finset.sum_neg_distrib]
    have hexp0 : -(1 / 2 : ℝ) * ∑ r : Fin d, Real.log |x r| +
        -(1 / 2 : ℝ) * ∑ r : Fin d, logOctant x r = 0 := by
      rw [hsum_log]
      ring
    rw [hexp0, Real.exp_zero, Complex.ofReal_one, one_mul]
  right_inv G := Lp.ext <| by
    let f₀ := (memLp_mellinInvFun G).toLp (mellinInvFun (⇑G))
    have hae_comp : ∀ᵐ u : EuclideanSpace ℝ (Fin d) ∂volume, ∀ σ : Octant d,
        (⇑f₀ : _ → ℂ) (expOctant σ u) = mellinInvFun (⇑G) (expOctant σ u) := by
      rw [ae_all_iff]
      intro σ
      exact (quasiMeasurePreserving_expOctant σ).ae_eq_comp (memLp_mellinInvFun G).coeFn_toLp
    filter_upwards [(memLp_mellinForwardFun f₀).coeFn_toLp, hae_comp] with u hu1 hu2
    change ((memLp_mellinForwardFun f₀).toLp (mellinForwardFun (⇑f₀))) u = G u
    rw [hu1]
    ext σ
    have hx := expOctant_mem_hyperoctant σ u
    have hnz : ∀ r : Fin d, expOctant σ u r ≠ 0 := fun r hr ↦ by
      have hpos := hx r
      rw [hr, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    have hdec : (fun r : Fin d ↦ decide (0 < expOctant σ u r)) = σ := by
      ext r
      have hpos := hx r
      cases hσr : σ r
      · simp only [hσr, octSign_false, neg_mul, one_mul, neg_pos] at hpos
        exact decide_eq_false (not_lt.mpr hpos.le)
      · simp only [hσr, octSign_true, one_mul] at hpos
        exact decide_eq_true hpos
    have hlog_sum : ∑ r : Fin d, Real.log |expOctant σ u r| = -∑ r : Fin d, u r := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [expOctant_apply, abs_mul, abs_octSign, one_mul, abs_of_pos (Real.exp_pos _),
        Real.log_exp]
    change ((mellinWeight u : ℝ) : ℂ) * (⇑f₀ : _ → ℂ) (expOctant σ u) = (G u).ofLp σ
    rw [hu2 σ, mellinInvFun, ite_eq_left_iff.mpr fun h ↦ absurd hnz h, hdec, logOctant_expOctant,
      hlog_sum, mellinWeight, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    have hexp0 : -(1 / 2 : ℝ) * ∑ r : Fin d, u r +
        -(1 / 2 : ℝ) * -∑ r : Fin d, u r = 0 := by ring
    rw [hexp0, Real.exp_zero, Complex.ofReal_one, one_mul]
  norm_map' f := by
    change ‖(memLp_mellinForwardFun f).toLp (mellinForwardFun (⇑f))‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_mellinForwardFun f]

theorem coeFn_hyperoctantMellinEquiv_apply_ae {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (σ : Octant d) :
    ∀ᵐ u : EuclideanSpace ℝ (Fin d) ∂volume,
      ((hyperoctantMellinEquiv d f) u).ofLp σ =
        ((Real.exp (-(1 / 2 : ℝ) * ∑ r : Fin d, u r) : ℝ) : ℂ) * f (expOctant σ u) := by
  have hae : (⇑(hyperoctantMellinEquiv d f) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Octant d)) =ᵐ[volume]
      mellinForwardFun (⇑f) :=
    (memLp_mellinForwardFun f).coeFn_toLp
  filter_upwards [hae] with u hu
  rw [hu]
  rfl

/-- Unitary hyperoctant log-Mellin–Fourier equivalence
`L²(ℝ^d) ≃ₗᵢ[ℂ] DirectIntegral volume (EuclideanSpace ℂ (Octant d))`
composing `hyperoctantMellinEquiv d` with `Lp.bochnerPlancherelEquiv`. -/
noncomputable def hyperoctantMellinFourier (d : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      DirectIntegral (volume : Measure (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℂ (Octant d)) :=
  (hyperoctantMellinEquiv d).trans
    (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℂ (Octant d)))

/-- Action of `hyperoctantMellinFourier d` as `bochnerPlancherelEquiv` after
`hyperoctantMellinEquiv d`. -/
theorem hyperoctantMellinFourier_apply (d : ℕ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    hyperoctantMellinFourier d f =
      Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℂ (Octant d))
        (hyperoctantMellinEquiv d f) := by
  unfold hyperoctantMellinFourier
  rfl

end HyperoctantMellin

section PlancherelIntertwining

/-- Right-translation unitary operator `(translateLp v f)(u) = f(u - v)` on `L²(E; H)`. -/
noncomputable def translateLp {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] (v : E) :
    Lp (α := E) H 2 volume →L[ℂ] Lp (α := E) H 2 volume :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ Lp.compMeasurePreserving (fun u : E ↦ u - v)
        (measurePreserving_sub_right volume v) f
      map_add' := fun f g ↦ Lp.ext <| by
        have hmp := measurePreserving_sub_right (volume : Measure E) v
        filter_upwards [Lp.coeFn_compMeasurePreserving (f + g) hmp,
          Lp.coeFn_add (Lp.compMeasurePreserving _ hmp f) (Lp.compMeasurePreserving _ hmp g),
          Lp.coeFn_compMeasurePreserving f hmp, Lp.coeFn_compMeasurePreserving g hmp,
          hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add f g)] with u hfg hadd hf hg hc
        rw [hfg, hadd, Pi.add_apply, hf, hg]
        exact hc
      map_smul' := fun c f ↦ Lp.ext <| by
        have hmp := measurePreserving_sub_right (volume : Measure E) v
        filter_upwards [Lp.coeFn_compMeasurePreserving (c • f) hmp,
          Lp.coeFn_smul c (Lp.compMeasurePreserving _ hmp f),
          Lp.coeFn_compMeasurePreserving f hmp,
          hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c f)] with u hcf hsm hf hc
        dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, RingHom.id_apply]
        rw [hcf, hsm, Pi.smul_apply, hf]
        exact hc }
    1 fun f ↦ by
      have hmp := measurePreserving_sub_right (volume : Measure E) v
      change ‖Lp.compMeasurePreserving _ hmp f‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      have he : eLpNorm (⇑(Lp.compMeasurePreserving _ hmp f)) 2 volume = eLpNorm (⇑f) 2 volume := by
        rw [eLpNorm_congr_ae (Lp.coeFn_compMeasurePreserving f hmp),
          eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) hmp]
      rw [he]

theorem coeFn_translateLp {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] (v : E) (f : Lp (α := E) H 2 volume) :
    (⇑(translateLp v f) : E → H) =ᵐ[volume] fun u ↦ f (u - v) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume v)

/-- Constant-fiber decomposable operator `(constFiberOp L f)(s) = L (f s)` on `DirectIntegral`. -/
noncomputable def constFiberOp {E H : Type*} [MeasurableSpace E] {μ : Measure E}
    [NormedAddCommGroup H] [NormedSpace ℂ H] (L : H →L[ℂ] H) :
    DirectIntegral μ H →L[ℂ] DirectIntegral μ H :=
  decomposableOp μ (fun _ ↦ L) (memLp_top_const L)

theorem constFiberOp_apply_ae {E H : Type*} [MeasurableSpace E] {μ : Measure E}
    [NormedAddCommGroup H] [NormedSpace ℂ H] (L : H →L[ℂ] H) (f : DirectIntegral μ H) :
    ∀ᵐ ω ∂μ, (constFiberOp (μ := μ) L f) ω = L (f ω) :=
  decomposableOp_apply_ae (fun _ ↦ L) (memLp_top_const L) f

theorem bochnerPlancherelEquiv_comp_constFiberOp {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (L : H →L[ℂ] H) :
    (Lp.bochnerPlancherelEquiv E H : Lp (α := E) H 2 volume →L[ℂ] Lp (α := E) H 2 volume).comp
        (constFiberOp (μ := volume) L) =
      (constFiberOp (μ := volume) L).comp
        (Lp.bochnerPlancherelEquiv E H : Lp (α := E) H 2 volume →L[ℂ] Lp (α := E) H 2 volume) := by
  ext1 f
  refine Lp.induction (p := 2) (E := H) (μ := volume) (by norm_num)
    (fun g ↦ Lp.bochnerPlancherelEquiv E H (constFiberOp L g) =
      constFiberOp L (Lp.bochnerPlancherelEquiv E H g))
    (fun c s hs hμs ↦ ?_) (fun u v _ _ _ hu hv ↦ ?_) ?_ f
  · let g : Lp (α := E) H 2 volume :=
      (Lp.simpleFunc.indicatorConst 2 hs hμs.ne c : Lp (α := E) H 2 volume)
    have hg_int : Integrable (⇑g) volume := by
      simpa [g, Lp.simpleFunc.coe_indicatorConst] using
        integrable_indicatorConstLp (p := 2) hs hμs.ne c
    have hLg_mem : MemLp (fun x : E ↦ L (g x)) 2 volume :=
      (Lp.memLp g).of_le_mul (c := ‖L‖)
        (L.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g))
        (.of_forall fun x ↦ L.le_opNorm _)
    have hLg_int : Integrable (fun x : E ↦ L (g x)) volume := L.integrable_comp hg_int
    have hconst_eq : constFiberOp (μ := volume) L g = hLg_mem.toLp (fun x : E ↦ L (g x)) := by
      refine Lp.ext ?_
      filter_upwards [constFiberOp_apply_ae L g, hLg_mem.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2]
    have h_l_eq : (⇑(Lp.bochnerPlancherelEquiv E H (constFiberOp L g)) : E → H) =ᵐ[volume]
        bochnerFourier (fun x : E ↦ L (g x)) := by
      rw [hconst_eq]
      exact hLg_int.coeFn_bochnerPlancherelEquiv_toLp hLg_mem
    have h_r_eq : (⇑(constFiberOp L (Lp.bochnerPlancherelEquiv E H g)) : E → H) =ᵐ[volume]
        fun ξ : E ↦ L (bochnerFourier (⇑g) ξ) := by
      have hbp : (⇑(Lp.bochnerPlancherelEquiv E H g) : E → H) =ᵐ[volume] bochnerFourier (⇑g) := by
        have hg_to : g = (Lp.memLp g).toLp (⇑g) := (Lp.toLp_coeFn g (Lp.memLp g)).symm
        nth_rw 1 [hg_to]
        exact hg_int.coeFn_bochnerPlancherelEquiv_toLp (Lp.memLp g)
      filter_upwards [constFiberOp_apply_ae L (Lp.bochnerPlancherelEquiv E H g), hbp]
        with ξ hx1 hx2
      rw [hx1, hx2]
    refine Lp.ext ?_
    filter_upwards [h_l_eq, h_r_eq] with ξ hl hr
    rw [hl, hr, bochnerFourier_apply, bochnerFourier_apply, L.map_smul_of_tower]
    congr 1
    have hmeas_int : AEStronglyMeasurable
        (fun x : E ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • g x) volume := by
      have hc_cont : Continuous fun x : E ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) :=
        Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.comp (continuous_inner.comp
            (continuous_id.prodMk continuous_const))).neg).mul continuous_const)
      exact hc_cont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable g)
    have hintegrand : Integrable (fun x : E ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • g x)
        volume := by
      refine hg_int.norm.mono' hmeas_int (.of_forall fun x ↦ ?_)
      rw [norm_smul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
      simp
    have hl_comm : (fun x : E ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • L (g x)) =
        fun x : E ↦ L (Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • g x) :=
      funext fun x ↦ (L.map_smul (Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) (g x)).symm
    rw [hl_comm, L.integral_comp_comm hintegrand]
  · change Lp.bochnerPlancherelEquiv E H (constFiberOp L (_ + _)) =
      constFiberOp L (Lp.bochnerPlancherelEquiv E H (_ + _))
    rw [map_add, map_add, map_add, map_add, hu, hv]
  · exact isClosed_eq
      ((Lp.bochnerPlancherelEquiv E H).continuous.comp (constFiberOp L).continuous)
      ((constFiberOp L).continuous.comp (Lp.bochnerPlancherelEquiv E H).continuous)

theorem memLp_charMul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (v : E) :
    MemLp (fun s : E ↦ Complex.exp (-(⟪s, v⟫_ℝ : ℂ) * Complex.I)) ⊤ (volume : Measure E) := by
  have hmeas : AEStronglyMeasurable
      (fun s : E ↦ Complex.exp (-(⟪s, v⟫_ℝ : ℂ) * Complex.I)) (volume : Measure E) :=
    (Complex.continuous_exp.comp
      (((Complex.continuous_ofReal.comp (continuous_inner.comp
        (continuous_id.prodMk continuous_const))).neg).mul
          continuous_const)).aestronglyMeasurable
  rw [MemLp, eLpNorm_exponent_top hmeas]
  refine (eLpNormEssSup_le_of_ae_bound (C := 1) (.of_forall fun s ↦ ?_)).trans_lt
    (by simp)
  have h1 : ‖Complex.exp (-(⟪s, v⟫_ℝ : ℂ) * Complex.I)‖ = 1 := by
    simpa [Complex.ofReal_neg] using Complex.norm_exp_ofReal_mul_I (-⟪s, v⟫_ℝ)
  exact h1.le

theorem bochnerPlancherelEquiv_comp_translateLp {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (v : E) :
    (Lp.bochnerPlancherelEquiv E H : Lp (α := E) H 2 volume →L[ℂ] Lp (α := E) H 2 volume).comp
        (translateLp v) =
      (diagonalisableOp volume (fun s : E ↦ Complex.exp (-(⟪s, v⟫_ℝ : ℂ) * Complex.I))
        (memLp_charMul v)).comp
        (Lp.bochnerPlancherelEquiv E H : Lp (α := E) H 2 volume →L[ℂ] Lp (α := E) H 2 volume) := by
  ext1 f
  refine Lp.induction (p := 2) (E := H) (μ := volume) (by norm_num)
    (fun g ↦ Lp.bochnerPlancherelEquiv E H (translateLp v g) =
      diagonalisableOp volume (fun s : E ↦ Complex.exp (-(⟪s, v⟫_ℝ : ℂ) * Complex.I))
        (memLp_charMul v) (Lp.bochnerPlancherelEquiv E H g))
    (fun c s hs hμs ↦ ?_) (fun u v' _ _ _ hu hv ↦ ?_) ?_ f
  · let g : Lp (α := E) H 2 volume :=
      (Lp.simpleFunc.indicatorConst 2 hs hμs.ne c : Lp (α := E) H 2 volume)
    have hg_int : Integrable (⇑g) volume := by
      simpa [g, Lp.simpleFunc.coe_indicatorConst] using
        integrable_indicatorConstLp (p := 2) hs hμs.ne c
    have hmp := measurePreserving_sub_right (volume : Measure E) v
    have htr_mem : MemLp (fun u : E ↦ g (u - v)) 2 volume :=
      (Lp.memLp g).comp_measurePreserving hmp
    have htr_int : Integrable (fun u : E ↦ g (u - v)) volume :=
      (hmp.integrable_comp (Lp.aestronglyMeasurable g)).mpr hg_int
    have htr_eq : translateLp v g = htr_mem.toLp (fun u : E ↦ g (u - v)) := by
      refine Lp.ext ?_
      filter_upwards [coeFn_translateLp v g, htr_mem.coeFn_toLp] with u hu1 hu2
      rw [hu1, hu2]
    have h_l_eq : (⇑(Lp.bochnerPlancherelEquiv E H (translateLp v g)) : E → H) =ᵐ[volume]
        bochnerFourier (fun u : E ↦ g (u - v)) := by
      rw [htr_eq]
      exact htr_int.coeFn_bochnerPlancherelEquiv_toLp htr_mem
    have h_r_eq :
        (⇑(diagonalisableOp volume (fun s : E ↦ Complex.exp (-(⟪s, v⟫_ℝ : ℂ) * Complex.I))
          (memLp_charMul v) (Lp.bochnerPlancherelEquiv E H g)) : E → H) =ᵐ[volume]
        fun ξ : E ↦ Complex.exp (-(⟪ξ, v⟫_ℝ : ℂ) * Complex.I) • bochnerFourier (⇑g) ξ := by
      have hbp : (⇑(Lp.bochnerPlancherelEquiv E H g) : E → H) =ᵐ[volume] bochnerFourier (⇑g) := by
        have hg_to : g = (Lp.memLp g).toLp (⇑g) := (Lp.toLp_coeFn g (Lp.memLp g)).symm
        nth_rw 1 [hg_to]
        exact hg_int.coeFn_bochnerPlancherelEquiv_toLp (Lp.memLp g)
      filter_upwards [diagonalisableOp_apply_ae
          (fun s : E ↦ Complex.exp (-(⟪s, v⟫_ℝ : ℂ) * Complex.I))
          (memLp_charMul v) (Lp.bochnerPlancherelEquiv E H g), hbp] with ξ hx1 hx2
      rw [hx1, hx2]
    refine Lp.ext ?_
    filter_upwards [h_l_eq, h_r_eq] with ξ hl hr
    rw [hl, hr, bochnerFourier_apply, bochnerFourier_apply]
    have hshift :
        (∫ w : E, Complex.exp (-(⟪w, ξ⟫_ℝ : ℂ) * Complex.I) • g (w - v)) =
          ∫ w : E, Complex.exp (-(⟪w + v, ξ⟫_ℝ : ℂ) * Complex.I) • g w := by
      rw [← MeasureTheory.integral_sub_right_eq_self
        (fun w : E ↦ Complex.exp (-(⟪w + v, ξ⟫_ℝ : ℂ) * Complex.I) • g w) v]
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      simp [sub_add_cancel]
    rw [hshift]
    have hfact : (fun w : E ↦ Complex.exp (-(⟪w + v, ξ⟫_ℝ : ℂ) * Complex.I) • g w) =
        fun w : E ↦ Complex.exp (-(⟪ξ, v⟫_ℝ : ℂ) * Complex.I) •
          (Complex.exp (-(⟪w, ξ⟫_ℝ : ℂ) * Complex.I) • g w) := by
      ext w
      rw [smul_smul, ← Complex.exp_add, inner_add_left, real_inner_comm ξ v]
      push_cast
      congr 1
      ring_nf
    rw [hfact, integral_smul, smul_comm]
  · change Lp.bochnerPlancherelEquiv E H (translateLp v (_ + _)) =
      diagonalisableOp volume _ _ (Lp.bochnerPlancherelEquiv E H (_ + _))
    rw [map_add, map_add, map_add, map_add, hu, hv]
  · exact isClosed_eq
      ((Lp.bochnerPlancherelEquiv E H).continuous.comp (translateLp v).continuous)
      ((diagonalisableOp volume _ _).continuous.comp (Lp.bochnerPlancherelEquiv E H).continuous)

end PlancherelIntertwining

end Papers.arxiv_2307_03271
