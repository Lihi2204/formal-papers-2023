module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Norkin, Alois Pichler, Anton
   Kozyriev, "Constrained Global Optimization by Smoothing", arXiv:2308.08422,
   https://arxiv.org/abs/2308.08422. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.RandomizedSmoothing
public import PaperLib.Optimization.NonsmoothOptimization.DualNormMoments
public import PaperLib.Optimization.NonsmoothOptimization.VectorBallSmoothing
public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Smoothed Functions and Stochastic Finite-Difference Gradients

Formalization of Section 3 of Vladimir Norkin, Alois Pichler, and Anton Kozyriev,
"Constrained Global Optimization by Smoothing" (`arXiv:2308.08422`), under standard Lean axioms:
1. Steklov-Schwartz smoothing (`steklovSmooth`), `C^1` regularity, and Clarke subdifferential
   gradient representation via Rademacher's theorem.
2. Ball smoothing closed-ball bridge, spherical gradient expectations, and Shamir's inequality
   (`C = 9`).
3. Gaussian smoothing (`gaussSmoothedFun`), kernel and finite-difference gradient formulas,
   `L * h * √n` bias bound, and repaired Nesterov-Spokoiny bound `9 * (n + 2) * L^2`.
-/

public section

namespace Papers.arxiv_2308_08422

noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped NNReal Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma volume_integral_shift_scale {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {h : ℝ} (hh : 0 < h) (x : E) (k : E → E → G) :
    ∫ z, k (x + h • z) z = (h ^ finrank ℝ E)⁻¹ • ∫ y, k y (h⁻¹ • (y - x)) := by
  have hcov := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E))
    (fun w ↦ k (x + w) (h⁻¹ • w)) h (hR := hh.le)
  simp_rw [inv_smul_smul₀ hh.ne'] at hcov
  rw [hcov, ← integral_add_left_eq_self (fun y ↦ k y (h⁻¹ • (y - x))) x]
  congr 2; ext w; simp [add_sub_cancel_left]

private lemma integrable_shift_scale_inv {G : Type*} [NormedAddCommGroup G] {h : ℝ} (hh : 0 < h)
    (x : E) {k : E → E → G} (hk : Integrable (fun z ↦ k (x + h • z) z)) :
    Integrable (fun y ↦ k y (h⁻¹ • (y - x))) := by
  have hsc := (integrable_comp_smul_iff (volume : Measure E) (fun w ↦ k (x + w) (h⁻¹ • w))
    hh.ne').1 (by simpa [inv_smul_smul₀ hh.ne'] using hk)
  simpa [Function.comp_def, add_sub_cancel] using
    (measurePreserving_sub_right (volume : Measure E) x).integrable_comp_of_integrable hsc

private lemma toDual_integral_symm {f : E → E →L[ℝ] ℝ} (hf : Integrable f) :
    InnerProductSpace.toDual ℝ E (∫ z, (InnerProductSpace.toDual ℝ E).symm (f z)) = ∫ z, f z := by
  have h_int : Integrable (fun z ↦ (InnerProductSpace.toDual ℝ E).symm (f z)) :=
    hf.norm.mono' ((InnerProductSpace.toDual ℝ E).symm.continuous.comp_aestronglyMeasurable hf.1)
      (Eventually.of_forall fun _ ↦ by simp)
  change innerSL ℝ _ = _
  rw [← (innerSL ℝ : E →L[ℝ] StrongDual ℝ E).integral_comp_comm h_int]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by
    ext v; dsimp only; rw [innerSL_apply_apply, InnerProductSpace.toDual_symm_apply])

/-- Steklov-Schwartz smoothed function `F_h(x) = ∫ z, F (x + h • z) * μ z ∂volume`. -/
def steklovSmooth (F μ : E → ℝ) (h : ℝ) (x : E) : ℝ := ∫ z, F (x + h • z) * μ z

/-- Unfolding formula for `steklovSmooth`. -/
theorem steklovSmooth_def (F μ : E → ℝ) (h : ℝ) :
    steklovSmooth F μ h = fun x ↦ ∫ z, F (x + h • z) * μ z := by funext x; rw [steklovSmooth]

/-- Pointwise unfolding formula for `steklovSmooth`. -/
@[simp] theorem steklovSmooth_apply (F μ : E → ℝ) (h : ℝ) (x : E) :
    steklovSmooth F μ h x = ∫ z, F (x + h • z) * μ z := by rw [steklovSmooth]

/-- Change-of-variables equivalence `(h ^ n)⁻¹ * ∫ y, F (x + y) * μ (h⁻¹ • y) = steklovSmooth`. -/
theorem steklovSmooth_eq_changeOfVars (F μ : E → ℝ) {h : ℝ} (hh : 0 < h) (x : E) :
    (h ^ finrank ℝ E)⁻¹ * ∫ y, F (x + y) * μ (h⁻¹ • y) = steklovSmooth F μ h x := by
  have hcov := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E))
    (fun y ↦ F (x + y) * μ (h⁻¹ • y)) h (hR := hh.le)
  rw [smul_eq_mul] at hcov; rw [← hcov, steklovSmooth_apply]
  congr 1; ext z; rw [inv_smul_smul₀ hh.ne']

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- At any differentiability point `y`, `fderiv ℝ F y` belongs to `clarkeSubdiff F y`. -/
theorem fderiv_mem_clarkeSubdiff {F : E → ℝ} {y : E} (hdiff : DifferentiableAt ℝ F y) :
    fderiv ℝ F y ∈ VariationalAnalysis.clarkeSubdiff F y := by
  rw [VariationalAnalysis.mem_clarkeSubdiff_iff]; intro v
  have hline : HasDerivAt (fun t : ℝ ↦ F (y + t • v)) (fderiv ℝ F y v) 0 := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul, id_eq] using
      ((by simpa using hdiff.hasFDerivAt : HasFDerivAt F (fderiv ℝ F y) (y + (0 : ℝ) • v)).comp 0
        (((hasFDerivAt_id (0 : ℝ)).smul_const v).const_add y)).hasDerivAt
  have htend : Tendsto (fun t : ℝ ↦ (F (y + t • v) - F y) / t) (𝓝[>] 0) (𝓝 (fderiv ℝ F y v)) := by
    simp_rw [div_eq_inv_mul]; simpa using hline.tendsto_slope_zero_right
  have htendE : Tendsto (fun p : E × ℝ ↦ (((F (p.1 + p.2 • v) - F p.1) / p.2 : ℝ) : EReal))
      (pure y ×ˢ 𝓝[>] 0) (𝓝 ((fderiv ℝ F y v : ℝ) : EReal)) := by
    rw [Filter.pure_prod, Filter.tendsto_map'_iff]
    exact (continuous_coe_real_ereal.tendsto _).comp htend
  rw [VariationalAnalysis.clarkeDirDeriv_def, ← htendE.limsup_eq,
    Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ ha ↦ (Filter.prod_mono (pure_le_nhds y) le_rfl) ha

/-- Measurable (Lebesgue-a.e.) single-valued section of the Clarke subdifferential. -/
def clarkeSection (F : E → ℝ) (y : E) : E →L[ℝ] ℝ :=
  @ite _ (DifferentiableAt ℝ F y) (Classical.propDecidable _) (fderiv ℝ F y)
    (@dite _ (VariationalAnalysis.IsLocallyLipschitzAt F y) (Classical.propDecidable _)
      (fun h ↦ h.nonempty_clarkeSubdiff.some) (fun _ ↦ 0))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Unfolding formula for `clarkeSection`. -/
theorem clarkeSection_def (F : E → ℝ) :
    clarkeSection F = fun y ↦
      @ite _ (DifferentiableAt ℝ F y) (Classical.propDecidable _) (fderiv ℝ F y)
        (@dite _ (VariationalAnalysis.IsLocallyLipschitzAt F y) (Classical.propDecidable _)
          (fun h ↦ h.nonempty_clarkeSubdiff.some) (fun _ ↦ 0)) := by funext y; rw [clarkeSection]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Unfolding formula for `clarkeSection` at differentiability points. -/
@[simp] theorem clarkeSection_of_differentiableAt {F : E → ℝ} {y : E}
    (hdiff : DifferentiableAt ℝ F y) : clarkeSection F y = fderiv ℝ F y := by
  classical rw [clarkeSection]; exact ite_eq_left_iff.mpr fun h ↦ (h hdiff).elim

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Every value of `clarkeSection F` lies in `clarkeSubdiff F` where `F` is locally Lipschitz. -/
theorem clarkeSection_mem {F : E → ℝ} {y : E}
    (hloc : VariationalAnalysis.IsLocallyLipschitzAt F y) :
    clarkeSection F y ∈ VariationalAnalysis.clarkeSubdiff F y := by
  classical
  by_cases hdiff : DifferentiableAt ℝ F y
  · rw [clarkeSection_of_differentiableAt hdiff]; exact fderiv_mem_clarkeSubdiff hdiff
  · rw [clarkeSection]; split_ifs; exact hloc.nonempty_clarkeSubdiff.some_mem

private lemma ae_differentiableAt_of_locallyLipschitz {F : E → ℝ} (hf : LocallyLipschitz F) :
    ∀ᵐ y ∂(volume : Measure E), DifferentiableAt ℝ F y := by
  have hae (m : ℕ) : ∀ᵐ y ∂(volume : Measure E),
      y ∈ ball (0 : E) (m + 1) → DifferentiableAt ℝ F y := by
    obtain ⟨K, hlip⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0 : E) (m + 1))
    filter_upwards [(hlip.mono ball_subset_closedBall).ae_differentiableWithinAt_of_mem] with
      y hy hm
    exact (hy hm).differentiableAt (isOpen_ball.mem_nhds hm)
  filter_upwards [ae_all_iff.2 hae] with y hy
  exact hy (Nat.floor ‖y‖) (by rw [mem_ball_zero_iff]; exact Nat.lt_floor_add_one ‖y‖)

/-- Rademacher's theorem for locally Lipschitz functions: `clarkeSection F =ᵐ fderiv ℝ F`. -/
theorem clarkeSection_ae_eq_fderiv {F : E → ℝ} (hf : LocallyLipschitz F) :
    clarkeSection F =ᵐ[volume] fderiv ℝ F := by
  filter_upwards [ae_differentiableAt_of_locallyLipschitz hf] with y hy
  exact clarkeSection_of_differentiableAt hy

/-- `clarkeSection F` is `AEStronglyMeasurable` with respect to Lebesgue measure. -/
theorem aestronglyMeasurable_clarkeSection {F : E → ℝ} (hf : LocallyLipschitz F) :
    AEStronglyMeasurable (clarkeSection F) volume :=
  ((measurable_fderiv ℝ F).aestronglyMeasurable).congr (clarkeSection_ae_eq_fderiv hf).symm

private lemma quasiMeasurePreserving_add_smul (x₀ : E) {h : ℝ} (hh : h ≠ 0) :
    QuasiMeasurePreserving (fun z : E ↦ x₀ + h • z) volume volume :=
  (measurePreserving_add_left (volume : Measure E) x₀).quasiMeasurePreserving.comp
    (Measure.quasiMeasurePreserving_smul volume hh)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma exists_nonneg_tsupport_subset_closedBall {μ : E → ℝ} (hμ : HasCompactSupport μ) :
    ∃ R : ℝ, 0 ≤ R ∧ tsupport μ ⊆ closedBall (0 : E) R := by
  obtain ⟨R, hR⟩ := hμ.isBounded.subset_closedBall (0 : E)
  exact ⟨max R 0, le_max_right R 0, hR.trans (closedBall_subset_closedBall (le_max_left R 0))⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_clarkeSection_le {F : E → ℝ} (hf : LocallyLipschitz F) {x z : E} {r : ℝ}
    {K : ℝ≥0} (hlip : LipschitzOnWith K F (closedBall x r)) (hz : z ∈ ball x r) :
    ‖clarkeSection F z‖ ≤ K :=
  (VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
    ⟨ball x r, isOpen_ball.mem_nhds hz,
      hlip.mono ball_subset_closedBall⟩).norm_le_of_mem_clarkeSubdiff
    (clarkeSection_mem
      (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf z))

private lemma integrable_smul_clarkeSection {F μ : E → ℝ} (hf : LocallyLipschitz F)
    (hμ_int : Integrable μ) (hμ_supp : HasCompactSupport μ) {h : ℝ} (hh : 0 < h) (x : E) :
    Integrable (fun z ↦ μ z • clarkeSection F (x + h • z)) volume := by
  obtain ⟨R, -, hR⟩ := exists_nonneg_tsupport_subset_closedBall hμ_supp
  obtain ⟨K, hlip⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall x (1 + h * R))
  refine (hμ_int.norm.const_mul K).mono' (hμ_int.aestronglyMeasurable.smul
    ((aestronglyMeasurable_clarkeSection hf).comp_quasiMeasurePreserving
      (quasiMeasurePreserving_add_smul x hh.ne'))) (Eventually.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ tsupport μ
  · have hzB : x + h • z ∈ ball x (1 + h * R) := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh.le]
      linarith [mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 (hR hz)) hh.le]
    rw [norm_smul, Real.norm_eq_abs, mul_comm (K : ℝ)]
    exact mul_le_mul_of_nonneg_left (norm_clarkeSection_le hf hlip hzB) (abs_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport hz]

/-- Fréchet differentiability of Steklov-Schwartz smoothing for locally Lipschitz `F`. -/
theorem hasFDerivAt_steklovSmooth {F μ : E → ℝ} (hf : LocallyLipschitz F)
    (hμ_int : Integrable μ) (hμ_supp : HasCompactSupport μ) {h : ℝ} (hh : 0 < h) (x₀ : E) :
    HasFDerivAt (steklovSmooth F μ h) (∫ z, μ z • clarkeSection F (x₀ + h • z)) x₀ := by
  obtain ⟨R, -, hR⟩ := exists_nonneg_tsupport_subset_closedBall hμ_supp
  obtain ⟨K, hlip⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall x₀ (1 + h * R))
  let G : E → E → ℝ := fun x z ↦ F (x + h • z) * μ z
  have hF_meas : ∀ x ∈ ball x₀ 1, AEStronglyMeasurable (G x) volume := fun x _ ↦
    (hf.continuous.comp (continuous_const.add
      (continuous_const.smul continuous_id))).aestronglyMeasurable.mul hμ_int.aestronglyMeasurable
  have h_in {x z : E} (hx : x ∈ ball x₀ 1) (hz : z ∈ tsupport μ) :
      x + h • z ∈ closedBall x₀ (1 + h * R) := by
    rw [mem_closedBall, dist_eq_norm, show (x + h • z) - x₀ = (x - x₀) + h • z by abel]
    refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_of_nonneg hh.le]
    exact add_le_add (mem_ball_iff_norm.1 hx).le
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 (hR hz)) hh.le)
  have hF_int : Integrable (G x₀) volume := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ (1 + h * R)).bddAbove_image
      hf.continuous.abs.continuousOn
    refine (hμ_int.norm.const_mul (max M 0)).mono' (hF_meas x₀ (mem_ball_self one_pos))
      (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ tsupport μ
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hM ⟨x₀ + h • z,
        h_in (mem_ball_self one_pos) hz, rfl⟩).trans (le_max_left _ _)) (abs_nonneg _)
    · simp [G, image_eq_zero_of_notMem_tsupport hz]
  have h_lipsch : ∀ᵐ z ∂(volume : Measure E),
      ∀ x ∈ ball x₀ 1, ‖G x z - G x₀ z‖ ≤ ((K : ℝ) * ‖μ z‖) * ‖x - x₀‖ := by
    filter_upwards with z x hx
    by_cases hz : z ∈ tsupport μ
    · have hxz := hlip.dist_le_mul (x + h • z) (h_in hx hz)
        (x₀ + h • z) (h_in (mem_ball_self one_pos) hz)
      rw [Real.dist_eq, dist_eq_norm, show (x + h • z) - (x₀ + h • z) = x - x₀ by abel] at hxz
      dsimp only [G]; rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_right hxz (abs_nonneg _)).trans_eq
        (by rw [Real.norm_eq_abs]; ring)
    · simp [G, image_eq_zero_of_notMem_tsupport hz]
  have h_diff : ∀ᵐ z ∂(volume : Measure E),
      HasFDerivAt (G · z) (μ z • clarkeSection F (x₀ + h • z)) x₀ := by
    filter_upwards [(quasiMeasurePreserving_add_smul x₀ hh.ne').ae
      (ae_differentiableAt_of_locallyLipschitz hf)] with z hz
    simpa [G, mul_comm, smul_eq_mul, clarkeSection_of_differentiableAt hz] using
      (hz.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).add_const (h • z))).mul_const (μ z)
  exact (hasFDerivAt_integral_of_dominated_loc_of_lip' (ball_mem_nhds x₀ one_pos) hF_meas hF_int
    (integrable_smul_clarkeSection hf hμ_int hμ_supp hh x₀).1 h_lipsch
    (hμ_int.norm.const_mul K) h_diff).2

/-- Gradient representation of Steklov-Schwartz smoothing (`eqn6`, shifted form). -/
theorem hasGradientAt_steklovSmooth {F μ : E → ℝ} (hf : LocallyLipschitz F)
    (hμ_int : Integrable μ) (hμ_supp : HasCompactSupport μ) {h : ℝ} (hh : 0 < h) (x : E) :
    HasGradientAt (steklovSmooth F μ h)
      (∫ z, μ z • (InnerProductSpace.toDual ℝ E).symm (clarkeSection F (x + h • z))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]; simp_rw [← map_smul (InnerProductSpace.toDual ℝ E).symm]
  rw [toDual_integral_symm (integrable_smul_clarkeSection hf hμ_int hμ_supp hh x)]
  exact hasFDerivAt_steklovSmooth hf hμ_int hμ_supp hh x

/-- `gradient` of Steklov-Schwartz smoothing (`eqn6`, second integral). -/
theorem gradient_steklovSmooth {F μ : E → ℝ} (hf : LocallyLipschitz F)
    (hμ_int : Integrable μ) (hμ_supp : HasCompactSupport μ) {h : ℝ} (hh : 0 < h) (x : E) :
    gradient (steklovSmooth F μ h) x =
      ∫ z, μ z • (InnerProductSpace.toDual ℝ E).symm (clarkeSection F (x + h • z)) :=
  (hasGradientAt_steklovSmooth hf hμ_int hμ_supp hh x).gradient

/-- Change-of-variables gradient representation of Steklov-Schwartz smoothing (`eqn6`). -/
theorem gradient_steklovSmooth_eq_changeOfVars {F μ : E → ℝ} (hf : LocallyLipschitz F)
    (hμ_int : Integrable μ) (hμ_supp : HasCompactSupport μ) {h : ℝ} (hh : 0 < h) (x : E) :
    gradient (steklovSmooth F μ h) x = (h ^ finrank ℝ E)⁻¹ •
      ∫ y, μ (h⁻¹ • y) • (InnerProductSpace.toDual ℝ E).symm (clarkeSection F (x + y)) := by
  rw [gradient_steklovSmooth hf hμ_int hμ_supp hh x]
  have hcov := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E))
    (fun y ↦ μ (h⁻¹ • y) • (InnerProductSpace.toDual ℝ E).symm (clarkeSection F (x + y)))
    h (hR := hh.le)
  rw [← hcov]; congr 1; ext z; rw [inv_smul_smul₀ hh.ne']

/-- Steklov-Schwartz smoothing of a locally Lipschitz function is `C^1`. -/
theorem contDiff_steklovSmooth {F μ : E → ℝ} (hf : LocallyLipschitz F)
    (hμ_int : Integrable μ) (hμ_supp : HasCompactSupport μ) {h : ℝ} (hh : 0 < h) :
    ContDiff ℝ 1 (steklovSmooth F μ h) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hasFDerivAt_steklovSmooth hf hμ_int hμ_supp hh x).differentiableAt, ?_⟩
  have h_eq : fderiv ℝ (steklovSmooth F μ h) = fun x ↦ (h ^ finrank ℝ E)⁻¹ •
      ∫ w, μ (h⁻¹ • (w - x)) • clarkeSection F w := funext fun x ↦ by
    rw [(hasFDerivAt_steklovSmooth hf hμ_int hμ_supp hh x).fderiv]
    exact volume_integral_shift_scale hh x (fun w z ↦ μ z • clarkeSection F w)
  rw [h_eq]; refine (continuous_const_smul _).comp (continuous_iff_continuousAt.2 fun x₀ ↦ ?_)
  have h_int (x : E) := integrable_shift_scale_inv hh x (k := fun w z ↦ μ z • clarkeSection F w)
    (integrable_smul_clarkeSection hf hμ_int hμ_supp hh x)
  have hμ_sh (x : E) := integrable_shift_scale_inv hh x (k := fun _ z ↦ μ z) hμ_int
  obtain ⟨R, -, hR⟩ := exists_nonneg_tsupport_subset_closedBall hμ_supp
  obtain ⟨K, hlip⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall x₀ (2 + h * R))
  let bound : E → ℝ := fun x ↦ (K : ℝ) * h ^ finrank ℝ E *
    ∫ u, ‖μ (u - h⁻¹ • x) - μ (u - h⁻¹ • x₀)‖
  have htend_bound : Tendsto bound (𝓝 x₀) (𝓝 0) := by
    simpa [bound] using (hμ_int.tendsto_integral_norm_translate_sub
      ((continuous_const_smul h⁻¹).continuousAt.tendsto (x := x₀))).const_mul
      ((K : ℝ) * h ^ finrank ℝ E)
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_bound
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [ball_mem_nhds x₀ one_pos] with x hx
  rw [← integral_sub (h_int x) (h_int x₀)]
  calc ‖∫ w, μ (h⁻¹ • (w - x)) • clarkeSection F w -
          μ (h⁻¹ • (w - x₀)) • clarkeSection F w‖
      ≤ ∫ w, (K : ℝ) * ‖μ (h⁻¹ • (w - x)) - μ (h⁻¹ • (w - x₀))‖ :=
        (norm_integral_le_integral_norm _).trans <| integral_mono_of_nonneg
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (((hμ_sh x).sub (hμ_sh x₀)).norm.const_mul K) (Eventually.of_forall fun w ↦ by
            dsimp only; rw [← sub_smul]
            by_cases hw : w ∈ ball x₀ (2 + h * R)
            · rw [norm_smul, mul_comm (K : ℝ)]
              exact mul_le_mul_of_nonneg_left (norm_clarkeSection_le hf hlip hw) (norm_nonneg _)
            · have h0 : ∀ z ∈ ball x₀ 1, μ (h⁻¹ • (w - z)) = 0 := fun z hz ↦
                image_eq_zero_of_notMem_tsupport fun hmem ↦ hw <| by
                  have hzn := mem_closedBall_zero_iff.1 (hR hmem)
                  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh.le),
                    inv_mul_le_iff₀ hh] at hzn
                  rw [mem_ball, dist_eq_norm]
                  have hlt := (norm_add_le (w - z) (z - x₀)).trans_lt
                    (add_lt_add_of_le_of_lt hzn (mem_ball_iff_norm.1 hz))
                  rw [sub_add_sub_cancel] at hlt; linarith
              rw [h0 x hx, h0 x₀ (mem_ball_self one_pos)]; simp)
    _ = bound x := by
        rw [integral_const_mul]
        have hcov := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure E))
          (fun u ↦ ‖μ (u - h⁻¹ • x) - μ (u - h⁻¹ • x₀)‖) hh.le
        have hrew (w : E) : ‖μ (h⁻¹ • (w - x)) - μ (h⁻¹ • (w - x₀))‖ =
            ‖μ (h⁻¹ • w - h⁻¹ • x) - μ (h⁻¹ • w - h⁻¹ • x₀)‖ := by simp [smul_sub]
        simp_rw [hrew, hcov, smul_eq_mul, bound, mul_assoc]

/-- Closed-ball average bridge (`ballsmoothing`). -/
theorem ballSmoothedFun_eq_closedBall (h : ℝ) (F : E → ℝ) (x : E) :
    NonsmoothOptimization.ballSmoothedFun h F x =
      (volume (closedBall (0 : E) 1)).toReal⁻¹ *
        ∫ y in closedBall (0 : E) 1, F (x + h • y) := by
  have hae : (ball (0 : E) 1 : Set E) =ᵐ[volume] closedBall (0 : E) 1 := by
    refine ae_iff.2 (measure_mono_null (fun y hy ↦ ?_)
      (Measure.addHaar_sphere_of_ne_zero volume (0 : E) one_ne_zero))
    simp only [Set.mem_ofPred_eq] at hy
    by_cases hb : y ∈ ball (0 : E) 1
    · exact (hy (iff_of_true hb (ball_subset_closedBall hb))).elim
    · rw [← closedBall_sdiff_ball]; exact ⟨by tauto, hb⟩
  have hres := Measure.restrict_congr_set hae
  have hvol : (volume : Measure E) (ball (0 : E) 1) =
      (volume : Measure E) (closedBall (0 : E) 1) := by
    simpa using congrArg (fun m : Measure E ↦ m univ) hres
  rw [NonsmoothOptimization.ballSmoothedFun_def, uniformBallMeasure_of_ne_zero one_ne_zero,
    ProbabilityTheory.cond, hvol, hres, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]

/-- Surface-integral representation of the ball-smoothed gradient. -/
theorem gradient_ballSmoothedFun_eq_surface {F : E → ℝ} (hF : Continuous F)
    {h : ℝ} (hh : 0 < h) (x : E) :
    gradient (NonsmoothOptimization.ballSmoothedFun h F) x =
      ((finrank ℝ E : ℝ) / ((volume : Measure E).toSphere univ).toReal) •
        ∫ u : sphere (0 : E) 1,
          ((1 / (2 * h)) * (F (x + h • (u : E)) - F (x - h • (u : E)))) • (u : E)
            ∂(volume : Measure E).toSphere := by
  rw [NonsmoothOptimization.gradient_ballSmoothedFun_of_continuous hF hh x,
    uniformSphereMeasure_def, integral_smul_measure, ENNReal.toReal_inv, ← integral_smul]
  conv_rhs => rw [← integral_smul]
  congr 1; funext u
  rw [NonsmoothOptimization.twoPointEstimator_def, smul_smul, smul_smul, smul_smul]; congr 1; ring

/-- One-point centered spherical expectation formula for the ball-smoothed gradient (`eqn9`). -/
theorem gradient_ballSmoothedFun_eq_onePoint_sub {F : E → ℝ} (hF : Continuous F)
    {h : ℝ} (hh : 0 < h) (x : E) :
    gradient (NonsmoothOptimization.ballSmoothedFun h F) x = ((finrank ℝ E : ℝ) / h) •
      ∫ u : sphere (0 : E) 1, (F (x + h • (u : E)) - F x) • (u : E) ∂uniformSphereMeasure E := by
  rw [NonsmoothOptimization.gradient_ballSmoothedFun_onePoint_of_continuous hF hh x]; congr 1
  have h1 : Integrable (fun u : sphere (0 : E) 1 ↦ F (x + h • (u : E)) • (u : E))
      (uniformSphereMeasure E) :=
    ((hF.comp (continuous_const.add (continuous_const.smul continuous_subtype_val))).smul
      continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun u : sphere (0 : E) 1 ↦ F x • (u : E)) (uniformSphereMeasure E) :=
    (continuous_const.smul continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [sub_smul]
  rw [integral_sub h1 h2, integral_smul, integral_coe_uniformSphereMeasure, smul_zero, sub_zero]

/-- Symmetric two-point spherical expectation formula for the ball-smoothed gradient (`eqn9`). -/
theorem gradient_ballSmoothedFun_eq_twoPoint {F : E → ℝ} (hF : Continuous F)
    {h : ℝ} (hh : 0 < h) (x : E) :
    gradient (NonsmoothOptimization.ballSmoothedFun h F) x = ((finrank ℝ E : ℝ) / (2 * h)) •
      ∫ u : sphere (0 : E) 1,
        (F (x + h • (u : E)) - F (x - h • (u : E))) • (u : E) ∂uniformSphereMeasure E := by
  rw [NonsmoothOptimization.gradient_ballSmoothedFun_of_continuous hF hh x, ← integral_smul]
  congr 1; funext u; rw [NonsmoothOptimization.twoPointEstimator_def]

/-- Shamir's inequality (`shamirinequality`) with explicit proved constant `C = 9`. -/
theorem shamir_inequality (h1 : 1 ≤ finrank ℝ E) {F : E → ℝ} {L : ℝ≥0}
    (hF : LipschitzWith L F) {h : ℝ} (hh : 0 < h) (x : E) :
    ∫ u : sphere (0 : E) 1,
      ‖((1 / (2 * h)) * (F (x + h • (u : E)) - F (x - h • (u : E)))) • (u : E)‖ ^ 2
        ∂uniformSphereMeasure E ≤ 9 * (L : ℝ) ^ 2 / (finrank ℝ E : ℝ) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 (by omega)
  have hrel (u : E) : ‖NonsmoothOptimization.twoPointEstimator F h x u‖ ^ 2 =
      n ^ 2 * ‖((1 / (2 * h)) * (F (x + h • u) - F (x - h • u))) • u‖ ^ 2 := by
    have : NonsmoothOptimization.twoPointEstimator F h x u =
        n • (((1 / (2 * h)) * (F (x + h • u) - F (x - h • u))) • u) := by
      rw [NonsmoothOptimization.twoPointEstimator_def, smul_smul, smul_smul]; congr 1; ring
    rw [this, norm_smul, Real.norm_of_nonneg hn.le, mul_pow]
  have hbd := NonsmoothOptimization.integral_norm_twoPointEstimator_sq_le h1 hF hh x
  simp_rw [hrel, integral_const_mul] at hbd; rw [le_div_iff₀ hn]; nlinarith [sq_nonneg n]

/-- Gaussian smoothed function `F_h(x) = ∫ y, F (x + h • y) ∂stdGaussian E`. -/
def gaussSmoothedFun (h : ℝ) (F : E → ℝ) (x : E) : ℝ := ∫ y, F (x + h • y) ∂stdGaussian E

omit [BorelSpace E] in
/-- Unfolding formula for `gaussSmoothedFun`. -/
theorem gaussSmoothedFun_def (h : ℝ) (F : E → ℝ) :
    gaussSmoothedFun h F = fun x ↦ ∫ y, F (x + h • y) ∂stdGaussian E := by
  funext x; rw [gaussSmoothedFun]

omit [BorelSpace E] in
/-- Pointwise unfolding formula for `gaussSmoothedFun`. -/
@[simp] theorem gaussSmoothedFun_apply (h : ℝ) (F : E → ℝ) (x : E) :
    gaussSmoothedFun h F x = ∫ y, F (x + h • y) ∂stdGaussian E := by rw [gaussSmoothedFun]

omit [BorelSpace E] in
/-- Gaussian smoothing at `h = 0` recovers `F`. -/
theorem gaussSmoothedFun_zero_radius (F : E → ℝ) (x : E) :
    gaussSmoothedFun 0 F x = F x := by simp [gaussSmoothedFun_apply]

omit [BorelSpace E] in
/-- Gaussian smoothing preserves constant functions. -/
theorem gaussSmoothedFun_const (h c : ℝ) (x : E) :
    gaussSmoothedFun h (fun _ ↦ c) x = c := by simp [gaussSmoothedFun_apply]

/-- Unnormalized two-point Gaussian gradient estimator. -/
def gaussTwoPointEstimator (F : E → ℝ) (h : ℝ) (x η : E) : E :=
  ((1 / (2 * h)) * (F (x + h • η) - F (x - h • η))) • η

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Unfolding formula for `gaussTwoPointEstimator`. -/
theorem gaussTwoPointEstimator_def (F : E → ℝ) (h : ℝ) (x : E) :
    gaussTwoPointEstimator F h x =
      fun η ↦ ((1 / (2 * h)) * (F (x + h • η) - F (x - h • η))) • η := by
  funext η; rw [gaussTwoPointEstimator]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise unfolding formula for `gaussTwoPointEstimator`. -/
@[simp] theorem gaussTwoPointEstimator_apply (F : E → ℝ) (h : ℝ) (x η : E) :
    gaussTwoPointEstimator F h x η =
      ((1 / (2 * h)) * (F (x + h • η) - F (x - h • η))) • η := by rw [gaussTwoPointEstimator]

private lemma stdGaussian_integral_eq_volume {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : E → G) : ∫ z, g z ∂stdGaussian E =
      (2 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2) • ∫ z, Real.exp (-‖z‖ ^ 2 / 2) • g z := by
  rw [stdGaussian_eq_withDensity_norm E,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_smul]
  congr 1; ext z; rw [ENNReal.toReal_ofReal (by positivity), smul_smul]

private lemma rpow_mul_self_add_one {r p : ℝ} (hr : 0 ≤ r) (hp : p + 1 ≠ 0) :
    r ^ p * r = r ^ (p + 1) := by
  rcases eq_or_ne r 0 with rfl | hne
  · simp [hp]
  · simpa [Real.rpow_one] using (Real.rpow_add (lt_of_le_of_ne hr hne.symm) p 1).symm

private lemma integrable_norm_rpow_stdGaussian (p : ℝ) (hp : 0 ≤ p) :
    Integrable (fun y : E ↦ ‖y‖ ^ p) (stdGaussian E) := by
  rcases eq_or_lt_of_le hp with rfl | hp
  · simp
  · simpa [ENNReal.toReal_ofReal hp.le] using
      (IsGaussian.memLp_id (stdGaussian E) (ENNReal.ofReal p)
        ENNReal.ofReal_ne_top).integrable_norm_rpow (ENNReal.ofReal_pos.2 hp).ne'
        ENNReal.ofReal_ne_top

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma abs_polyGrowth_shift_le {F : E → ℝ} {c₁ c₂ c₃ : ℝ} (hc₂ : 0 ≤ c₂)
    (hc₃ : 0 ≤ c₃) (hgrowth : ∀ y, |F y| ≤ c₁ + c₂ * ‖y‖ ^ c₃) (h : ℝ) (x z : E) :
    |F (x + h • z)| ≤ (c₁ + c₂ * 2 ^ c₃ * ‖x‖ ^ c₃) + (c₂ * 2 ^ c₃ * |h| ^ c₃) * ‖z‖ ^ c₃ := by
  have hm : max ‖x‖ (|h| * ‖z‖) ^ c₃ ≤ ‖x‖ ^ c₃ + (|h| * ‖z‖) ^ c₃ := by
    rcases max_choice ‖x‖ (|h| * ‖z‖) with hmx | hmx <;> rw [hmx] <;>
      linarith [Real.rpow_nonneg (norm_nonneg x) c₃,
        Real.rpow_nonneg (mul_nonneg (abs_nonneg h) (norm_nonneg z)) c₃]
  have hadd : (‖x‖ + |h| * ‖z‖) ^ c₃ ≤ 2 ^ c₃ * (‖x‖ ^ c₃ + (|h| * ‖z‖) ^ c₃) :=
    (Real.rpow_le_rpow (by positivity)
      (by linarith [le_max_left ‖x‖ (|h| * ‖z‖), le_max_right ‖x‖ (|h| * ‖z‖)]) hc₃).trans
      ((Real.mul_rpow zero_le_two (le_max_of_le_left (norm_nonneg x))).trans_le
        (mul_le_mul_of_nonneg_left hm (by positivity)))
  have hn : ‖x + h • z‖ ≤ ‖x‖ + |h| * ‖z‖ :=
    (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
  refine (hgrowth (x + h • z)).trans ((add_le_add_right (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow (norm_nonneg _) hn hc₃).trans hadd) hc₂) c₁).trans_eq ?_)
  rw [Real.mul_rpow (abs_nonneg h) (norm_nonneg z)]; ring

private lemma integrable_polyGrowth_shift_stdGaussian {F : E → ℝ}
    (hF : AEStronglyMeasurable F volume) {c₁ c₂ c₃ : ℝ} (_hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hc₃ : 0 ≤ c₃) (hgrowth : ∀ y, |F y| ≤ c₁ + c₂ * ‖y‖ ^ c₃) (h : ℝ) (x : E) :
    Integrable (fun z ↦ F (x + h • z)) (stdGaussian E) := by
  have hmeas : AEStronglyMeasurable (fun z ↦ F (x + h • z)) (stdGaussian E) := by
    rcases eq_or_ne h 0 with rfl | hh
    · simp only [zero_smul, add_zero]; exact aestronglyMeasurable_const
    · rw [stdGaussian_eq_withDensity_norm E]
      exact (hF.comp_quasiMeasurePreserving (quasiMeasurePreserving_add_smul x hh)).mono_ac
        (withDensity_absolutelyContinuous _ _)
  exact ((integrable_const (c₁ + c₂ * 2 ^ c₃ * ‖x‖ ^ c₃)).add
    ((integrable_norm_rpow_stdGaussian c₃ hc₃).const_mul (c₂ * 2 ^ c₃ * |h| ^ c₃))).mono'
    hmeas (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs]; exact abs_polyGrowth_shift_le hc₂ hc₃ hgrowth h x z)

private lemma integrable_polyGrowth_shift_smul_stdGaussian {F : E → ℝ}
    (hF : AEStronglyMeasurable F volume) {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hc₃ : 0 ≤ c₃) (hgrowth : ∀ y, |F y| ≤ c₁ + c₂ * ‖y‖ ^ c₃) (h : ℝ) (x : E) :
    Integrable (fun z ↦ F (x + h • z) • z) (stdGaussian E) := by
  let C₁ : ℝ := c₁ + c₂ * 2 ^ c₃ * ‖x‖ ^ c₃
  let C₂ : ℝ := c₂ * 2 ^ c₃ * |h| ^ c₃
  refine (((integrable_norm_rpow_stdGaussian 1 zero_le_one).const_mul C₁).add
    ((integrable_norm_rpow_stdGaussian (c₃ + 1) (by linarith)).const_mul C₂)).mono'
    ((integrable_polyGrowth_shift_stdGaussian hF hc₁ hc₂ hc₃ hgrowth h x).1.smul
      continuous_id.aestronglyMeasurable) (Eventually.of_forall fun z ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  have h1 := mul_le_mul_of_nonneg_right (abs_polyGrowth_shift_le hc₂ hc₃ hgrowth h x z)
    (norm_nonneg z)
  have hpow := rpow_mul_self_add_one (norm_nonneg z) (show c₃ + 1 ≠ 0 by linarith)
  simpa only [Real.rpow_one, Pi.add_apply] using
    h1.trans_eq (by dsimp only [C₁, C₂]; rw [← hpow]; ring)

private lemma integrable_mul_exp_sub_sq {g : E → ℝ} (hg : AEStronglyMeasurable g volume)
    {d₁ d₂ d₃ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hd₃ : 0 ≤ d₃)
    (hgrowth : ∀ y, |g y| ≤ d₁ + d₂ * ‖y‖ ^ d₃) {a : ℝ} (ha : 0 < a) (x₀ : E) :
    Integrable (fun y ↦ g y * Real.exp (-‖y - x₀‖ ^ 2 / (2 * a ^ 2))) volume := by
  have hg' := integrable_polyGrowth_shift_stdGaussian hg hd₁ hd₂ hd₃ hgrowth a x₀
  rw [stdGaussian_eq_withDensity_norm E, integrable_withDensity_iff (by fun_prop)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hg'
  have hmul : Integrable (fun z ↦ g (x₀ + a • z) * Real.exp (-‖z‖ ^ 2 / 2)) volume :=
    (hg'.const_mul ((2 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2))⁻¹).congr
      (Eventually.of_forall fun z ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal (by positivity)]; field_simp)
  refine (integrable_shift_scale_inv ha x₀
    (k := fun y z ↦ g y * Real.exp (-‖z‖ ^ 2 / 2)) hmul).congr (Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha.le)]; congr 2; field_simp

/-- Kernel integral representation (`gaussmoothing`). -/
theorem gaussSmoothedFun_eq_kernel {h : ℝ} (hh : 0 < h) (F : E → ℝ) (x : E) :
    gaussSmoothedFun h F x =
      (2 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2) * h ^ (-(finrank ℝ E : ℝ)) *
        ∫ y, F y * Real.exp (-‖y - x‖ ^ 2 / (2 * h ^ 2)) := by
  rw [gaussSmoothedFun_apply, stdGaussian_integral_eq_volume,
    volume_integral_shift_scale hh x (fun y z ↦ Real.exp (-‖z‖ ^ 2 / 2) • F y)]
  simp only [smul_eq_mul, Real.rpow_neg hh.le, Real.rpow_natCast]
  have heq : ∫ y, Real.exp (-‖h⁻¹ • (y - x)‖ ^ 2 / 2) * F y =
      ∫ y, F y * Real.exp (-‖y - x‖ ^ 2 / (2 * h ^ 2)) := by
    congr 1; ext y; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh.le), mul_comm]
    congr 2; field_simp
  rw [heq]; ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma polyGrowth_mul_add_le {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (r : ℝ) (hr : 0 ≤ r) (y : E) :
    (c₁ + c₂ * ‖y‖ ^ c₃) * (‖y‖ + r) ≤ (c₁ + c₂) * (r + 1) * (1 + ‖y‖ ^ (c₃ + 1)) := by
  have hy0 : 0 ≤ ‖y‖ := norm_nonneg y
  by_cases hy1 : ‖y‖ ≤ 1
  · have h1 : c₁ + c₂ * ‖y‖ ^ c₃ ≤ c₁ + c₂ := by
      gcongr; exact mul_le_of_le_one_right hc₂ (Real.rpow_le_one hy0 hy1 hc₃)
    exact (mul_le_mul h1 (by linarith [hy1]) (by positivity) (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (by linarith [Real.rpow_nonneg hy0 (c₃ + 1)]))
  · rw [not_le] at hy1
    have hpow := rpow_mul_self_add_one hy0 (show c₃ + 1 ≠ 0 by linarith)
    refine ((mul_le_mul (show c₁ + c₂ * ‖y‖ ^ c₃ ≤ (c₁ + c₂) * ‖y‖ ^ c₃ by
      nlinarith [Real.one_le_rpow hy1.le hc₃]) (show ‖y‖ + r ≤ (r + 1) * ‖y‖ by nlinarith)
      (by positivity) (by positivity)).trans_eq
      (show (c₁ + c₂) * ‖y‖ ^ c₃ * ((r + 1) * ‖y‖) = (c₁ + c₂) * (r + 1) * ‖y‖ ^ (c₃ + 1) by
        rw [← hpow]; ring)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

private lemma hasFDerivAt_and_continuousAt_gaussKernel {F : E → ℝ}
    (hF : AEStronglyMeasurable F volume) {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hc₃ : 0 ≤ c₃) (hgrowth : ∀ y, |F y| ≤ c₁ + c₂ * ‖y‖ ^ c₃) {h : ℝ} (hh : 0 < h) (x₀ : E) :
    HasFDerivAt (fun x ↦ ∫ y, F y * Real.exp (-‖y - x‖ ^ 2 / (2 * h ^ 2)))
      (∫ y, (F y * Real.exp (-‖y - x₀‖ ^ 2 / (2 * h ^ 2)) / h ^ 2) • innerSL ℝ (y - x₀)) x₀ ∧
    ContinuousAt (fun x ↦ ∫ y, (F y * Real.exp (-‖y - x‖ ^ 2 / (2 * h ^ 2)) / h ^ 2) •
      innerSL ℝ (y - x)) x₀ := by
  let K : E → E → ℝ := fun x y ↦ F y * Real.exp (-‖y - x‖ ^ 2 / (2 * h ^ 2))
  let K' : E → E → E →L[ℝ] ℝ := fun x y ↦ (K x y / h ^ 2) • innerSL ℝ (y - x)
  let C : ℝ := (c₁ + c₂) * (‖x₀‖ + 2) * Real.exp (1 / (2 * h ^ 2)) / h ^ 2
  let bound : E → ℝ := fun y ↦
    (C + C * ‖y‖ ^ (c₃ + 1)) * Real.exp (-‖y - x₀‖ ^ 2 / (2 * (Real.sqrt 2 * h) ^ 2))
  have hK_meas (x : E) : AEStronglyMeasurable (K x) volume := hF.mul
    (by fun_prop : Continuous fun y ↦
      Real.exp (-‖y - x‖ ^ 2 / (2 * h ^ 2))).aestronglyMeasurable
  have hK'_meas (x : E) : AEStronglyMeasurable (K' x) volume :=
    (((hK_meas x).mul_const (h ^ 2)⁻¹).congr
      (Eventually.of_forall fun _ ↦ by simp only [div_eq_mul_inv])).smul
      ((innerSL ℝ).continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  have h_bound : ∀ᵐ y ∂(volume : Measure E), ∀ x ∈ ball x₀ 1, ‖K' x y‖ ≤ bound y := by
    filter_upwards with y x hx
    have hx1 : ‖x - x₀‖ ≤ 1 := (mem_ball_iff_norm.1 hx).le
    have hyx : ‖y - x‖ ≤ ‖y - x₀‖ + 1 := by
      simpa [sub_sub_sub_cancel_right] using (norm_sub_le (y - x₀) (x - x₀)).trans (by linarith)
    have htri : ‖y - x₀‖ ≤ ‖y - x‖ + 1 := by
      simpa [sub_add_sub_cancel] using (norm_add_le (y - x) (x - x₀)).trans (by linarith)
    have hsq : ‖y - x₀‖ ^ 2 ≤ 2 * ‖y - x‖ ^ 2 + 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (by nlinarith [sq_nonneg (‖y - x‖ - 1)])
    have hexp : Real.exp (-‖y - x‖ ^ 2 / (2 * h ^ 2)) ≤
        Real.exp (1 / (2 * h ^ 2)) *
          Real.exp (-‖y - x₀‖ ^ 2 / (2 * (Real.sqrt 2 * h) ^ 2)) := by
      rw [← Real.exp_add, Real.exp_le_exp, show (Real.sqrt 2 * h) ^ 2 = 2 * h ^ 2 by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]]
      exact ((div_le_div_of_nonneg_right (show -‖y - x‖ ^ 2 ≤ 1 + -‖y - x₀‖ ^ 2 / 2 by linarith)
        (by positivity)).trans_eq (by ring))
    have hpoly : (c₁ + c₂ * ‖y‖ ^ c₃) * (‖y - x₀‖ + 1) ≤
        (c₁ + c₂) * (‖x₀‖ + 2) * (1 + ‖y‖ ^ (c₃ + 1)) :=
      (mul_le_mul_of_nonneg_left
        (show ‖y - x₀‖ + 1 ≤ ‖y‖ + (‖x₀‖ + 1) by linarith [norm_sub_le y x₀])
        (by positivity)).trans
        ((polyGrowth_mul_add_le hc₁ hc₂ hc₃ (‖x₀‖ + 1) (by positivity) y).trans_eq (by ring))
    have hnormK : ‖K' x y‖ ≤
        (c₁ + c₂ * ‖y‖ ^ c₃) * Real.exp (-‖y - x‖ ^ 2 / (2 * h ^ 2)) / h ^ 2 * ‖y - x‖ := by
      dsimp only [K', K]; rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_pos (Real.exp_pos _), abs_of_pos (sq_pos_of_pos hh)]
      gcongr
      · exact hgrowth y
      · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ by
          rw [innerSL_apply_apply]; exact norm_inner_le_norm (y - x) w
    refine hnormK.trans (((by gcongr : _ ≤ (c₁ + c₂ * ‖y‖ ^ c₃) * (Real.exp (1 / (2 * h ^ 2)) *
      Real.exp (-‖y - x₀‖ ^ 2 / (2 * (Real.sqrt 2 * h) ^ 2))) / h ^ 2 *
        (‖y - x₀‖ + 1)).trans_eq (show _ = ((c₁ + c₂ * ‖y‖ ^ c₃) * (‖y - x₀‖ + 1)) *
          (Real.exp (1 / (2 * h ^ 2)) / h ^ 2 *
            Real.exp (-‖y - x₀‖ ^ 2 / (2 * (Real.sqrt 2 * h) ^ 2))) by ring)).trans ?_)
    exact (mul_le_mul_of_nonneg_right hpoly (by positivity)).trans_eq (by dsimp [bound, C]; ring)
  have h_bound_int : Integrable bound volume :=
    integrable_mul_exp_sub_sq (g := fun y ↦ C + C * ‖y‖ ^ (c₃ + 1)) (by fun_prop)
      (d₁ := C) (d₂ := C) (d₃ := c₃ + 1) (by positivity) (by positivity) (by linarith)
      (fun y ↦ le_of_eq (abs_of_nonneg (by positivity))) (by positivity) x₀
  have h_diff : ∀ᵐ y ∂(volume : Measure E), ∀ x ∈ ball x₀ 1, HasFDerivAt (K · y) (K' x y) x := by
    filter_upwards with y x _
    have hsq : HasFDerivAt (fun z : E ↦ ‖z - y‖ ^ 2) (2 • innerSL ℝ (x - y)) x := by
      simpa using ((hasFDerivAt_id x).sub_const y).norm_sq
    have harg : HasFDerivAt (fun z : E ↦ -‖y - z‖ ^ 2 / (2 * h ^ 2))
        ((h ^ 2)⁻¹ • innerSL ℝ (y - x)) x := by
      rw [show (fun z : E ↦ -‖y - z‖ ^ 2 / (2 * h ^ 2)) =
          fun z : E ↦ (-(2 * h ^ 2)⁻¹) * ‖z - y‖ ^ 2 by ext z; rw [norm_sub_rev]; ring]
      convert hsq.const_mul (-(2 * h ^ 2)⁻¹) using 1; ext v
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
      rw [show inner ℝ (y - x) v = -inner ℝ (x - y) v by rw [← inner_neg_left, neg_sub]]; ring
    convert harg.exp.const_mul (F y) using 1; ext v; simp [K', K, smul_eq_mul, div_eq_mul_inv]; ring
  refine ⟨hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x₀ one_pos)
    (Eventually.of_forall hK_meas) (integrable_mul_exp_sub_sq hF hc₁ hc₂ hc₃ hgrowth hh x₀)
    (hK'_meas x₀) h_bound h_bound_int h_diff,
    continuousAt_of_dominated (Eventually.of_forall hK'_meas)
      (by filter_upwards [ball_mem_nhds x₀ one_pos] with x hx
          exact h_bound.mono fun y hy ↦ hy x hx) h_bound_int (Eventually.of_forall fun y ↦ ?_)⟩
  exact ((by fun_prop : Continuous fun x : E ↦
    F y * Real.exp (-‖y - x‖ ^ 2 / (2 * h ^ 2)) / h ^ 2).smul
    ((innerSL ℝ).continuous.comp (continuous_const.sub continuous_id))).continuousAt

private lemma hasFDerivAt_gaussSmoothedFun {F : E → ℝ} (hF : AEStronglyMeasurable F volume)
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hgrowth : ∀ y, |F y| ≤ c₁ + c₂ * ‖y‖ ^ c₃) {h : ℝ} (hh : 0 < h) (x : E) :
    HasFDerivAt (gaussSmoothedFun h F)
      (((2 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2) * h ^ (-(finrank ℝ E : ℝ))) •
        ∫ y, (F y * Real.exp (-‖y - x‖ ^ 2 / (2 * h ^ 2)) / h ^ 2) • innerSL ℝ (y - x)) x := by
  rw [show gaussSmoothedFun h F = fun z ↦
    ((2 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2) * h ^ (-(finrank ℝ E : ℝ))) *
      ∫ y, F y * Real.exp (-‖y - z‖ ^ 2 / (2 * h ^ 2)) from
    funext fun z ↦ gaussSmoothedFun_eq_kernel hh F z]
  exact (hasFDerivAt_and_continuousAt_gaussKernel hF hc₁ hc₂ hc₃ hgrowth hh x).1.const_mul _

/-- Kernel gradient representation (`gaussfindif`, first formula) under polynomial growth. -/
theorem hasGradientAt_gaussSmoothedFun {F : E → ℝ} (hF : AEStronglyMeasurable F volume)
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hgrowth : ∀ y, |F y| ≤ c₁ + c₂ * ‖y‖ ^ c₃) {h : ℝ} (hh : 0 < h) (x : E) :
    HasGradientAt (gaussSmoothedFun h F)
      (((2 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2) * h ^ (-(finrank ℝ E : ℝ) - 2)) •
        ∫ y, (F y * Real.exp (-‖y - x‖ ^ 2 / (2 * h ^ 2))) • (y - x)) x := by
  let M : ℝ := (c₁ + c₂) * (‖x‖ + 1)
  have hmaj := integrable_mul_exp_sub_sq (g := fun y ↦ M + M * ‖y‖ ^ (c₃ + 1)) (by fun_prop)
    (d₁ := M) (d₂ := M) (d₃ := c₃ + 1) (by positivity) (by positivity) (by linarith)
    (fun y ↦ le_of_eq (abs_of_nonneg (by positivity))) hh x
  have h_int : Integrable
      (fun y ↦ (F y * Real.exp (-‖y - x‖ ^ 2 / (2 * h ^ 2))) • (y - x)) volume := by
    refine hmaj.mono' ((hF.mul (by fun_prop : Continuous fun y ↦
      Real.exp (-‖y - x‖ ^ 2 / (2 * h ^ 2))).aestronglyMeasurable).smul
      (continuous_id.sub continuous_const).aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
    have hle : |F y| * ‖y - x‖ ≤ M + M * ‖y‖ ^ (c₃ + 1) := by
      simpa only [M, mul_add, mul_one] using
        (mul_le_mul (hgrowth y) (norm_sub_le y x) (norm_nonneg _) (by positivity)).trans
          (polyGrowth_mul_add_le hc₁ hc₂ hc₃ ‖x‖ (norm_nonneg x) y)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le).trans_eq' (by ring)
  have h_pow : (2 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2) * h ^ (-(finrank ℝ E : ℝ) - 2) =
      ((2 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2) * h ^ (-(finrank ℝ E : ℝ))) * (h ^ 2)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hh, Real.rpow_neg hh.le, Real.rpow_neg hh.le,
      Real.rpow_two]; ring
  rw [hasGradientAt_iff_hasFDerivAt]; change HasFDerivAt _ (innerSL ℝ _) _
  rw [map_smul, ← (innerSL ℝ : E →L[ℝ] StrongDual ℝ E).integral_comp_comm h_int,
    h_pow, ← smul_smul, ← integral_smul]
  convert hasFDerivAt_gaussSmoothedFun hF hc₁ hc₂ hc₃ hgrowth hh x using 3; ext y v
  rw [map_smul, smul_smul, mul_comm (h ^ 2)⁻¹, ← div_eq_mul_inv]

/-- Gaussian smoothing of a polynomially bounded measurable function is `C^1`. -/
theorem contDiff_gaussSmoothedFun {F : E → ℝ} (hF : AEStronglyMeasurable F volume)
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hgrowth : ∀ y, |F y| ≤ c₁ + c₂ * ‖y‖ ^ c₃) {h : ℝ} (hh : 0 < h) :
    ContDiff ℝ 1 (gaussSmoothedFun h F) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦
    (hasFDerivAt_gaussSmoothedFun hF hc₁ hc₂ hc₃ hgrowth hh x).differentiableAt, ?_⟩
  rw [show fderiv ℝ (gaussSmoothedFun h F) = fun x ↦
      ((2 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2) * h ^ (-(finrank ℝ E : ℝ))) •
        ∫ y, (F y * Real.exp (-‖y - x‖ ^ 2 / (2 * h ^ 2)) / h ^ 2) • innerSL ℝ (y - x) from
    funext fun x ↦ (hasFDerivAt_gaussSmoothedFun hF hc₁ hc₂ hc₃ hgrowth hh x).fderiv]
  refine (continuous_const_smul _).comp (continuous_iff_continuousAt.2 fun x₀ ↦ ?_)
  exact (hasFDerivAt_and_continuousAt_gaussKernel hF hc₁ hc₂ hc₃ hgrowth hh x₀).2

/-- Kernel gradient representation (`gaussfindif`, first equality). -/
theorem gradient_gaussSmoothedFun_eq_kernel {F : E → ℝ} (hF : AEStronglyMeasurable F volume)
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hgrowth : ∀ y, |F y| ≤ c₁ + c₂ * ‖y‖ ^ c₃) {h : ℝ} (hh : 0 < h) (x : E) :
    gradient (gaussSmoothedFun h F) x =
      ((2 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2) * h ^ (-(finrank ℝ E : ℝ) - 2)) •
        ∫ y, (F y * Real.exp (-‖y - x‖ ^ 2 / (2 * h ^ 2))) • (y - x) :=
  (hasGradientAt_gaussSmoothedFun hF hc₁ hc₂ hc₃ hgrowth hh x).gradient

/-- One-point Gaussian expectation gradient formula (`gaussfindif`, second equality). -/
theorem gradient_gaussSmoothedFun_eq_onePoint {F : E → ℝ} (hF : AEStronglyMeasurable F volume)
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hgrowth : ∀ y, |F y| ≤ c₁ + c₂ * ‖y‖ ^ c₃) {h : ℝ} (hh : 0 < h) (x : E) :
    gradient (gaussSmoothedFun h F) x = h⁻¹ • ∫ z, F (x + h • z) • z ∂stdGaussian E := by
  rw [gradient_gaussSmoothedFun_eq_kernel hF hc₁ hc₂ hc₃ hgrowth hh x,
    stdGaussian_integral_eq_volume,
    volume_integral_shift_scale hh x (fun y z ↦ Real.exp (-‖z‖ ^ 2 / 2) • (F y • z))]
  have heq : ∫ y, Real.exp (-‖h⁻¹ • (y - x)‖ ^ 2 / 2) • (F y • (h⁻¹ • (y - x))) =
      h⁻¹ • ∫ y, (F y * Real.exp (-‖y - x‖ ^ 2 / (2 * h ^ 2))) • (y - x) := by
    rw [← integral_smul]; congr 1; ext y
    rw [smul_smul, smul_smul, smul_smul]; congr 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh.le)]
    have hexp : Real.exp (-(h⁻¹ * ‖y - x‖) ^ 2 / 2) = Real.exp (-‖y - x‖ ^ 2 / (2 * h ^ 2)) := by
      congr 1; field_simp
    rw [hexp]; ring
  rw [heq, smul_smul, smul_smul, smul_smul]; congr 1
  rw [show -(finrank ℝ E : ℝ) - 2 = -(finrank ℝ E : ℝ) + (-2 : ℝ) by ring, Real.rpow_add hh,
    Real.rpow_neg hh.le, Real.rpow_neg hh.le, Real.rpow_natCast,
    show h ^ (2 : ℝ) = h ^ (2 : ℕ) by norm_cast]
  field_simp

/-- Reflected one-point Gaussian expectation gradient formula (`gaussfindif`, third equality). -/
theorem gradient_gaussSmoothedFun_eq_neg {F : E → ℝ} (hF : AEStronglyMeasurable F volume)
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hgrowth : ∀ y, |F y| ≤ c₁ + c₂ * ‖y‖ ^ c₃) {h : ℝ} (hh : 0 < h) (x : E) :
    gradient (gaussSmoothedFun h F) x = -(h⁻¹ • ∫ z, F (x - h • z) • z ∂stdGaussian E) := by
  rw [gradient_gaussSmoothedFun_eq_onePoint hF hc₁ hc₂ hc₃ hgrowth hh x]
  have hsym : (stdGaussian E).map (fun z : E ↦ -z) = stdGaussian E :=
    IsGaussian.map_neg_eq_self (stdGaussian E) integral_id_stdGaussian
  have hmap := integral_map continuous_neg.aemeasurable (by
    rw [hsym]
    exact (integrable_polyGrowth_shift_smul_stdGaussian hF hc₁ hc₂ hc₃ hgrowth h x).1)
  rw [hsym] at hmap; rw [hmap, ← smul_neg, ← integral_neg]
  congr 2; ext z; simp [smul_neg, sub_eq_add_neg]

/-- Symmetric two-point Gaussian expectation gradient formula (`gaussfindif`, fourth equality). -/
theorem gradient_gaussSmoothedFun_eq_twoPoint {F : E → ℝ} (hF : AEStronglyMeasurable F volume)
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hgrowth : ∀ y, |F y| ≤ c₁ + c₂ * ‖y‖ ^ c₃) {h : ℝ} (hh : 0 < h) (x : E) :
    gradient (gaussSmoothedFun h F) x = ∫ η, gaussTwoPointEstimator F h x η ∂stdGaussian E := by
  have h1 := integrable_polyGrowth_shift_smul_stdGaussian hF hc₁ hc₂ hc₃ hgrowth h x
  have h2 : Integrable (fun η ↦ F (x - h • η) • η) (stdGaussian E) := by
    simpa [neg_smul, sub_eq_add_neg] using
      integrable_polyGrowth_shift_smul_stdGaussian hF hc₁ hc₂ hc₃ hgrowth (-h) x
  have havg : gradient (gaussSmoothedFun h F) x =
      (1 / 2 : ℝ) • (gradient (gaussSmoothedFun h F) x + gradient (gaussSmoothedFun h F) x) := by
    rw [← two_smul ℝ, smul_smul]; norm_num
  rw [havg]
  nth_rewrite 1 [gradient_gaussSmoothedFun_eq_onePoint hF hc₁ hc₂ hc₃ hgrowth hh x]
  nth_rewrite 1 [gradient_gaussSmoothedFun_eq_neg hF hc₁ hc₂ hc₃ hgrowth hh x]
  rw [← sub_eq_add_neg, ← smul_sub, ← integral_sub h1 h2, smul_smul, ← integral_smul]
  congr 1; ext η; rw [gaussTwoPointEstimator_apply, ← sub_smul, smul_smul]; congr 1; ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma lipschitz_growth {F : E → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) (y : E) :
    |F y| ≤ |F 0| + (L : ℝ) * ‖y‖ ^ (1 : ℝ) := by
  have hlip := hF.dist_le_mul y 0; rw [Real.dist_eq, dist_zero_right] at hlip
  rw [Real.rpow_one]; linarith [abs_sub_abs_le_abs_sub (F y) (F 0)]

private lemma integrable_lipschitz_shift_stdGaussian {F : E → ℝ} {L : ℝ≥0}
    (hF : LipschitzWith L F) (h : ℝ) (x : E) :
    Integrable (fun z ↦ F (x + h • z)) (stdGaussian E) :=
  integrable_polyGrowth_shift_stdGaussian hF.continuous.aestronglyMeasurable
    (abs_nonneg (F 0)) L.2 zero_le_one (lipschitz_growth hF) h x

/-- Gaussian smoothing approximation bound `|F_h(x) - F(x)| ≤ L * h * √n`. -/
theorem abs_gaussSmoothedFun_sub_le {F : E → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    {h : ℝ} (hh : 0 ≤ h) (x : E) :
    |gaussSmoothedFun h F x - F x| ≤ (L : ℝ) * h * Real.sqrt (finrank ℝ E) := by
  have h_int := integrable_lipschitz_shift_stdGaussian hF h x
  have hsub : gaussSmoothedFun h F x - F x = ∫ y, (F (x + h • y) - F x) ∂stdGaussian E := by
    rw [gaussSmoothedFun_apply, integral_sub h_int (integrable_const _), integral_const]; simp
  have h_chi : ∫ y : E, ‖y‖ ∂stdGaussian E ≤ Real.sqrt (finrank ℝ E) := by
    rw [← show ∫ r : ℝ, r ∂(stdGaussian E).map (‖·‖) = ∫ y : E, ‖y‖ ∂stdGaussian E from
      integral_map measurable_norm.aemeasurable continuous_id.aestronglyMeasurable,
      stdGaussian_map_norm]
    simpa using TauCeti.Probability.integral_id_chiMeasure_le (k := (finrank ℝ E : ℝ)) zero_le_one
  rw [hsub, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left h_chi (by positivity)))
  rw [← integral_const_mul]
  refine integral_mono (h_int.sub (integrable_const _)).norm
    ((integrable_norm_rpow_stdGaussian 1 zero_le_one).congr
      (Eventually.of_forall fun _ ↦ Real.rpow_one _) |>.const_mul ((L : ℝ) * h)) fun y ↦ ?_
  have hlip := hF.dist_le_mul (x + h • y) x
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh] at hlip
  simpa [Real.norm_eq_abs, mul_assoc] using hlip

/-- Gaussian smoothing preserves Lipschitz constants. -/
theorem lipschitzWith_gaussSmoothedFun {F : E → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (h : ℝ) : LipschitzWith L (gaussSmoothedFun h F) := by
  refine LipschitzWith.of_dist_le_mul fun x z ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, gaussSmoothedFun_apply, gaussSmoothedFun_apply,
    ← integral_sub (integrable_lipschitz_shift_stdGaussian hF h x)
      (integrable_lipschitz_shift_stdGaussian hF h z), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    ((integrable_lipschitz_shift_stdGaussian hF h x).sub
      (integrable_lipschitz_shift_stdGaussian hF h z)).norm (integrable_const _) fun y ↦ by
    simpa [Real.dist_eq, dist_eq_norm, add_sub_add_right_eq_sub] using
      hF.dist_le_mul (x + h • y) (z + h • y)).trans (by simp))

omit [BorelSpace E] in
/-- Gaussian smoothing preserves convexity. -/
theorem convexOn_gaussSmoothedFun {F : E → ℝ} (hconv : ConvexOn ℝ Set.univ F) (h : ℝ)
    (hint : ∀ x, Integrable (fun y ↦ F (x + h • y)) (stdGaussian E)) :
    ConvexOn ℝ Set.univ (gaussSmoothedFun h F) := by
  refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
  simp only [gaussSmoothedFun_apply, smul_eq_mul]
  refine (integral_mono (hint _) (((hint x).const_mul a).add ((hint z).const_mul b)) fun y ↦ ?_
    ).trans_eq (by simp only [Pi.add_apply]; rw [integral_add ((hint x).const_mul a)
      ((hint z).const_mul b), integral_const_mul, integral_const_mul])
  simp only [Pi.add_apply]
  rw [show (a • x + b • z) + h • y = a • (x + h • y) + b • (z + h • y) by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]]
  simpa only [smul_eq_mul] using hconv.2 (mem_univ (x + h • y)) (mem_univ (z + h • y)) ha hb hab

/-- Gaussian smoothing of a globally Lipschitz convex function is convex. -/
theorem convexOn_gaussSmoothedFun_of_lipschitz {F : E → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (hconv : ConvexOn ℝ Set.univ F) (h : ℝ) :
    ConvexOn ℝ Set.univ (gaussSmoothedFun h F) :=
  convexOn_gaussSmoothedFun hconv h (integrable_lipschitz_shift_stdGaussian hF h)

/-- `C^1` and two-point gradient representation for Gaussian smoothing of Lipschitz functions. -/
theorem gradient_gaussSmoothedFun_eq_twoPoint_of_lipschitz {F : E → ℝ} {L : ℝ≥0}
    (hF : LipschitzWith L F) {h : ℝ} (hh : 0 < h) (x : E) :
    ContDiff ℝ 1 (gaussSmoothedFun h F) ∧
      gradient (gaussSmoothedFun h F) x = ∫ η, gaussTwoPointEstimator F h x η ∂stdGaussian E :=
  ⟨contDiff_gaussSmoothedFun hF.continuous.aestronglyMeasurable (abs_nonneg _) L.2
      zero_le_one (lipschitz_growth hF) hh,
    gradient_gaussSmoothedFun_eq_twoPoint hF.continuous.aestronglyMeasurable (abs_nonneg _) L.2
      zero_le_one (lipschitz_growth hF) hh x⟩

/-- **Repaired Nesterov–Spokoiny second-moment bound** (`paper.tex:206`): for any `L`-Lipschitz
`F : E → ℝ`, `0 < h`, and `x : E`,
`𝔼_{η ~ N(0, I)} ‖(1 / (2h)) (F(x + hη) - F(x - hη)) η‖^2 ≤ 9 (n + 2) L^2`. -/
theorem integral_norm_gaussTwoPointEstimator_sq_le {F : E → ℝ} {L : ℝ≥0}
    (hF : LipschitzWith L F) {h : ℝ} (hh : 0 < h) (x : E) :
    ∫ η, ‖gaussTwoPointEstimator F h x η‖ ^ 2 ∂stdGaussian E ≤
      9 * ((finrank ℝ E : ℝ) + 2) * (L : ℝ) ^ 2 := by
  by_cases hn0 : finrank ℝ E = 0
  · have : Subsingleton E := (Module.finrank_zero_iff (R := ℝ) (M := E)).1 hn0
    have h0 (η : E) : gaussTwoPointEstimator F h x η = 0 := by
      rw [Subsingleton.elim η 0, gaussTwoPointEstimator_apply, smul_zero]
    simp_rw [h0]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero]; positivity
  have h1 : 1 ≤ finrank ℝ E := Nat.one_le_iff_ne_zero.2 hn0
  have : Nontrivial E := (Module.finrank_pos_iff (R := ℝ) (M := E)).1 (Nat.pos_of_ne_zero hn0)
  have : IsProbabilityMeasure (chiMeasure (finrank ℝ E) 1) :=
    isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _) one_pos
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let e : sphere (0 : E) 1 := ⟨‖v₀‖⁻¹ • v₀, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv₀)])⟩
  let Φ : E → sphere (0 : E) 1 × ℝ := fun η ↦ (sphereDirection e η, ‖η‖)
  have hΦ : Measurable Φ := (measurable_sphereDirection e).prodMk measurable_norm
  let g : sphere (0 : E) 1 × ℝ → ℝ :=
    fun p ↦ ‖gaussTwoPointEstimator F h x (p.2 • (p.1 : E))‖ ^ 2
  have hg_cont : Continuous g := by
    have hest : Continuous fun η : E ↦ gaussTwoPointEstimator F h x η := by
      simp_rw [gaussTwoPointEstimator_def]
      exact (continuous_const.mul ((hF.continuous.comp (continuous_const.add
        (continuous_const.smul continuous_id))).sub (hF.continuous.comp (continuous_const.sub
        (continuous_const.smul continuous_id))))).smul continuous_id
    exact ((hest.comp (continuous_snd.smul
      (continuous_subtype_val.comp continuous_fst))).norm).pow 2
  have hg_eq (η : E) : g (Φ η) = ‖gaussTwoPointEstimator F h x η‖ ^ 2 := by
    dsimp only [g, Φ]; rw [norm_smul_sphereDirection]
  have h4_gauss : Integrable (fun η : E ↦ ‖η‖ ^ 4) (stdGaussian E) :=
    (integrable_norm_rpow_stdGaussian 4 (by norm_num)).congr (Eventually.of_forall fun _ ↦ by simp)
  have hg_prod_int : Integrable g
      ((uniformSphereMeasure E).prod (chiMeasure (finrank ℝ E) 1)) := by
    rw [← stdGaussian_map_sphereDirection_prod_norm e]
    refine (integrable_map_measure hg_cont.aestronglyMeasurable hΦ.aemeasurable).2
      ((h4_gauss.const_mul ((L : ℝ) ^ 2)).mono' (hg_cont.measurable.comp hΦ).aestronglyMeasurable
        (Eventually.of_forall fun η ↦ ?_))
    dsimp only [Function.comp_def]; rw [hg_eq, Real.norm_of_nonneg (sq_nonneg _)]
    have hlip := hF.dist_le_mul (x + h • η) (x - h • η)
    rw [Real.dist_eq, dist_eq_norm, show (x + h • η) - (x - h • η) = (2 * h) • η by module,
      norm_smul, Real.norm_of_nonneg (by positivity)] at hlip
    have h1n : ‖gaussTwoPointEstimator F h x η‖ ≤ (L : ℝ) * ‖η‖ ^ 2 := by
      rw [gaussTwoPointEstimator_apply, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (one_div_pos.2 (by positivity : 0 < 2 * h))]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlip (by positivity))
        (norm_nonneg _)).trans_eq (by field_simp)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1n 2).trans_eq (by ring)
  have h_pos_chi : ∀ᵐ r ∂(chiMeasure (finrank ℝ E) 1), 0 < r := by
    have h0_gauss : (stdGaussian E) {0} = 0 := by
      rw [stdGaussian_eq_withDensity_norm E, withDensity_apply _ (MeasurableSet.singleton 0)]
      exact setLIntegral_measure_zero _ _ (measure_singleton 0)
    rw [← stdGaussian_map_norm (E := E),
      ae_map_iff measurable_norm.aemeasurable measurableSet_Ioi, ae_iff]
    simpa [norm_pos_iff] using h0_gauss
  have hn_pos : (0 : ℝ) < (finrank ℝ E : ℝ) := Nat.cast_pos.2 (by omega)
  have hinner_le : ∀ᵐ r ∂(chiMeasure (finrank ℝ E) 1),
      (∫ u : sphere (0 : E) 1, g (u, r) ∂uniformSphereMeasure E) ≤
        (9 * (L : ℝ) ^ 2 / (finrank ℝ E : ℝ)) * r ^ 4 := by
    filter_upwards [h_pos_chi] with r hr
    have hrew : (fun u : sphere (0 : E) 1 ↦ g (u, r)) = fun u : sphere (0 : E) 1 ↦
        (r ^ 4 / (finrank ℝ E : ℝ) ^ 2) *
          ‖NonsmoothOptimization.twoPointEstimator F (h * r) x (u : E)‖ ^ 2 := by
      ext u; dsimp only [g]
      have htp : gaussTwoPointEstimator F h x (r • (u : E)) = (r ^ 2 / (finrank ℝ E : ℝ)) •
          NonsmoothOptimization.twoPointEstimator F (h * r) x (u : E) := by
        rw [gaussTwoPointEstimator_apply, NonsmoothOptimization.twoPointEstimator_def,
          smul_smul, smul_smul, smul_smul, smul_smul]; congr 1; field_simp
      rw [htp, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow,
        show (r ^ 2) ^ 2 = r ^ 4 by ring]
    rw [hrew, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left
      (NonsmoothOptimization.integral_norm_twoPointEstimator_sq_le h1 hF (mul_pos hh hr) x)
      (by positivity)).trans_eq (by field_simp)
  have hchi4 : ∫ r : ℝ, r ^ 4 ∂chiMeasure (finrank ℝ E) 1 =
      (finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) + 2) := by
    have hform := TauCeti.Probability.integral_pow_chiMeasure hn_pos one_pos 4
    have h1p : (0 : ℝ) < (finrank ℝ E : ℝ) / 2 := by positivity
    have h2p : (0 : ℝ) < (finrank ℝ E : ℝ) / 2 + 1 := by positivity
    have hgam0 : Real.Gamma ((finrank ℝ E : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos h1p).ne'
    push_cast at hform
    rw [hform, show ((finrank ℝ E : ℝ) + 4) / 2 = ((finrank ℝ E : ℝ) / 2 + 1) + 1 by ring,
      Real.Gamma_add_one h2p.ne', Real.Gamma_add_one h1p.ne']; norm_num; field_simp; ring
  have hchi4_int : Integrable (fun r : ℝ ↦ (9 * (L : ℝ) ^ 2 / (finrank ℝ E : ℝ)) * r ^ 4)
      (chiMeasure (finrank ℝ E) 1) := by
    rw [← stdGaussian_map_norm (E := E)]
    exact ((integrable_map_measure (by fun_prop)
      measurable_norm.aemeasurable).2 h4_gauss).const_mul _
  rw [show (∫ η, ‖gaussTwoPointEstimator F h x η‖ ^ 2 ∂stdGaussian E) =
      ∫ r, (∫ u : sphere (0 : E) 1, g (u, r) ∂uniformSphereMeasure E)
        ∂chiMeasure (finrank ℝ E) 1 by
    simp_rw [← hg_eq]; rw [← integral_prod_symm g hg_prod_int,
      ← stdGaussian_map_sphereDirection_prod_norm e]
    exact (integral_map hΦ.aemeasurable hg_cont.aestronglyMeasurable).symm]
  exact (integral_mono_ae hg_prod_int.integral_prod_right hchi4_int hinner_le).trans_eq
    (by rw [integral_const_mul, hchi4]; field_simp)

end

end Papers.arxiv_2308_08422
