module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoumeh Dashti, Duc-Lam Duong, "Stability
   of particle trajectories of scalar conservation laws and applications in Bayesian inverse
   problems", arXiv:2307.14536 (v1), https://arxiv.org/abs/2307.14536. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2307_14536.BayesianLagrangian
public import Papers.arxiv_2307_14536.TrafficStability
import PaperLib.Analysis.BoundedVariation.EssentialVariation.Distributional
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.BoundedVariation.OneDimensional.Basic
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Section 4.3: Traffic-Flow Bayesian Inverse Problems

Formalizes Section 4.3 of Masoumeh Dashti and Duc-Lam Duong, *Stability of particle trajectories
of scalar conservation laws and applications in Bayesian inverse problems* (`arXiv:2307.14536v1`,
lines 1310–1454), strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Reusable $L^2$-forward-map Hellinger stability (`hellinger_le_of_l2_forward_bound`,
   `hellinger_rate_gaussianMisfit_of_l2_bound`)**: bounds `paperHellingerDist` between isotropic
   Gaussian-misfit posteriors in terms of a prior-$L^2$ envelope `W` without requiring exponential
   moments or partition-function lower bounds on the approximating posteriors.
2. **Section 4.3.1 — Traffic initial-field BIP (`bayesian_posterior_rate_traffic_init`,
   `\label{thm:conv_traffic}`) and Remark 4.9 (`trafficSigmoid`, `lipschitzWith_trafficSigmoid`,
   `trafficSigmoid_comp_memBV_bounds`, `integrable_trafficSigmoid_moment_of_isGaussian`,
   `exists_gaussian_trafficSigmoid_prior_witness`)**: proves both $O(\psi(N))$ and
   $O(\sqrt{\psi(N)})$ posterior Hellinger rates for upstream traffic densities bounded below by
   `m_u > 0` with $\int (1 + V_u^2) / m_u^2\,d\mu_0 < \infty$, and verifies Remark 4.9's smooth
   pushforward $F(v)$ together with Fernique's theorem for Gaussian priors on separable Banach
   spaces continuously embedded in `BV1D`.
3. **Section 4.3.2 — Traffic velocity/flux BIP (`measurableSet_trafficLambdaSet`,
   `trafficFluxObs`, `bayesian_wellPosed_traffic_flux`, `\label{t:fLwpBay}`, and
   `bayesian_posterior_rate_traffic_flux`, `\label{thm:p_rate_flux}`)**: proves that
   `TrafficLambdaSet` is a Borel $G_\delta$ subset of `AnchoredLipUnit`, constructs the canonical
   forward trajectory observation map on `AnchoredLipUnit`, proves its global Lipschitz continuity
   on `TrafficLambdaSet` and Borel measurability on `AnchoredLipUnit`, and establishes Bayesian
   well-posedness and $O(\psi(N))$ / $O(\sqrt{\psi(N)})$ Hellinger approximation rates.
-/

public section

namespace Papers.arxiv_2307_14536

open Bornology ConservationLaw ENNReal Filter Function InnerProductSpace Matrix MeasureTheory
open Metric ProbabilityTheory Set TauCeti TauCeti.PDE Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

/-! ### Section 1: Reusable Euclidean and $L^2$-Forward-Map Hellinger Rate Engine -/

section HellingerRateEngine

/-- Coordinatewise bound `|f j| ≤ B` implies `‖toLp 2 f‖ ≤ √J * B` in `EuclideanSpace ℝ (Fin J)`. -/
theorem norm_toLp_le_sqrt_card_mul {J : ℕ} {f : Fin J → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ j : Fin J, |f j| ≤ B) :
    ‖(WithLp.toLp 2 f : EuclideanSpace ℝ (Fin J))‖ ≤ √(J : ℝ) * B := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  have hsum : ∑ j : Fin J, ‖(WithLp.toLp 2 f : EuclideanSpace ℝ (Fin J)) j‖ ^ 2 ≤
      (J : ℝ) * B ^ 2 := by
    calc ∑ j : Fin J, ‖(WithLp.toLp 2 f : EuclideanSpace ℝ (Fin J)) j‖ ^ 2
        ≤ ∑ _j : Fin J, B ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          change ‖f j‖ ^ 2 ≤ B ^ 2
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg (f j)) (hf j) 2
      _ = (J : ℝ) * B ^ 2 := by simp
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (by rw [Real.sqrt_mul (Nat.cast_nonneg J), Real.sqrt_sq hB])

private lemma aemeasurable_and_integrable_of_sq {X : Type*} [MeasurableSpace X]
    {μ₀ : Measure X} [IsProbabilityMeasure μ₀] {W : X → ℝ}
    (hW_nn : 0 ≤ᵐ[μ₀] W) (hW_l2 : Integrable (fun u ↦ (W u) ^ 2) μ₀) :
    AEStronglyMeasurable W μ₀ ∧ Integrable W μ₀ := by
  have heq : (fun u ↦ √((W u) ^ 2)) =ᵐ[μ₀] W :=
    hW_nn.mono fun u hu ↦ Real.sqrt_sq hu
  have hasm : AEStronglyMeasurable W μ₀ :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hW_l2.aestronglyMeasurable).congr heq
  refine ⟨hasm, ((integrable_const (1 : ℝ)).add hW_l2).mono' hasm ?_⟩
  filter_upwards [hW_nn] with u hu
  rw [Pi.add_apply, Real.norm_of_nonneg hu]
  nlinarith [sq_nonneg (W u - 1 / 2)]

/-- **$L^2$-envelope Hellinger stability for isotropic Gaussian-misfit posteriors**:
given `G : X → EuclideanSpace ℝ (Fin J)` and a prior-$L^2$ nonnegative weight `W`, there is a
constant `C > 0` depending only on `(μ₀, γ, y, G, W)` such that for *every* `μ₀`-measurable map
`G'` and scalar `α ≥ 0` satisfying `‖G u - G' u‖ ≤ W u * α` `μ₀`-a.e.,
`paperHellingerDist (gibbsPosterior μ₀ Φ') (gibbsPosterior μ₀ Φ) ≤ C * α`. -/
theorem hellinger_le_of_l2_forward_bound {X : Type*} {J : ℕ} [MeasurableSpace X]
    {μ₀ : Measure X} [IsProbabilityMeasure μ₀] {γ : ℝ} (hγ : γ ≠ 0)
    (y : EuclideanSpace ℝ (Fin J)) {G : X → EuclideanSpace ℝ (Fin J)} (hG : AEMeasurable G μ₀)
    {W : X → ℝ} (hW_nn : 0 ≤ᵐ[μ₀] W) (hW_l2 : Integrable (fun u ↦ (W u) ^ 2) μ₀) :
    ∃ C > 0, ∀ (G' : X → EuclideanSpace ℝ (Fin J)), AEMeasurable G' μ₀ →
      ∀ {α : ℝ}, 0 ≤ α → (∀ᵐ u ∂μ₀, ‖G u - G' u‖ ≤ W u * α) →
        paperHellingerDist
          (ProbabilityTheory.gibbsPosterior μ₀ (ProbabilityTheory.gaussianMisfitPotential γ G' y))
          (ProbabilityTheory.gibbsPosterior μ₀ (ProbabilityTheory.gaussianMisfitPotential γ G y)) ≤
            C * α := by
  obtain ⟨_, hW_l1⟩ := aemeasurable_and_integrable_of_sq hW_nn hW_l2
  set Γ : Matrix (Fin J) (Fin J) ℝ := (γ ^ 2) • (1 : Matrix (Fin J) (Fin J) ℝ)
  have hΓ : Γ.PosDef := Matrix.PosDef.one.smul (sq_pos_of_ne_zero hγ)
  obtain ⟨L₁, hL₁⟩ := lipschitzWith_exp_neg_quadForm hΓ.inv (c := 1 / 4) (by positivity)
  obtain ⟨L₂, hL₂⟩ := lipschitzWith_exp_neg_quadForm hΓ.inv (c := 1 / 2) (by positivity)
  set Φ : X → ℝ := ProbabilityTheory.gaussianMisfitPotential γ G y
  have hcov : ∀ H : X → EuclideanSpace ℝ (Fin J),
      covMisfitPotential Γ H y = ProbabilityTheory.gaussianMisfitPotential γ H y :=
    fun H ↦ funext (covMisfitPotential_smul_one_eq_gaussianMisfitPotential hγ H y)
  have hΦ_meas : AEMeasurable Φ μ₀ := by
    have hq : Continuous (fun z : EuclideanSpace ℝ (Fin J) ↦ ‖y - z‖ ^ 2 / (2 * γ ^ 2)) :=
      ((continuous_norm.comp (continuous_const.sub continuous_id)).pow 2).div_const _
    simpa only [Φ, ProbabilityTheory.gaussianMisfitPotential_def, Function.comp_def] using
      hq.measurable.comp_aemeasurable hG
  have hL : Integrable (fun u ↦ Real.exp (-Φ u)) μ₀ := by
    refine (integrable_const (1 : ℝ)).mono'
      ((Real.continuous_exp.comp continuous_neg).measurable.comp_aemeasurable
        hΦ_meas).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    exact ProbabilityTheory.gaussianMisfitPotential_nonneg γ G y u
  set Z : ℝ := ProbabilityTheory.gibbsPartition μ₀ Φ
  have hZ : 0 < Z := ProbabilityTheory.gibbsPartition_pos hL
  have hW_int_nn : 0 ≤ ∫ u, W u ∂μ₀ := integral_nonneg_of_ae hW_nn
  have hW2_int_nn : 0 ≤ ∫ u, (W u) ^ 2 ∂μ₀ := integral_nonneg fun _ ↦ sq_nonneg _
  set C : ℝ := (√Z)⁻¹ * (L₁ : ℝ) * √(∫ u, (W u) ^ 2 ∂μ₀) +
    ((L₂ : ℝ) * ∫ u, W u ∂μ₀) / Z + 1
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun G' hG' {α} hα hbd ↦ ?_⟩
  set Φ' : X → ℝ := ProbabilityTheory.gaussianMisfitPotential γ G' y
  have hΦ'_meas : AEMeasurable Φ' μ₀ := by
    have hq : Continuous (fun z : EuclideanSpace ℝ (Fin J) ↦ ‖y - z‖ ^ 2 / (2 * γ ^ 2)) :=
      ((continuous_norm.comp (continuous_const.sub continuous_id)).pow 2).div_const _
    simpa only [Φ', ProbabilityTheory.gaussianMisfitPotential_def, Function.comp_def] using
      hq.measurable.comp_aemeasurable hG'
  have hL' : Integrable (fun u ↦ Real.exp (-Φ' u)) μ₀ := by
    refine (integrable_const (1 : ℝ)).mono'
      ((Real.continuous_exp.comp continuous_neg).measurable.comp_aemeasurable
        hΦ'_meas).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    exact ProbabilityTheory.gaussianMisfitPotential_nonneg γ G' y u
  have hZ_diff : |Z - ProbabilityTheory.gibbsPartition μ₀ Φ'| ≤
      (L₂ : ℝ) * (∫ u, W u ∂μ₀) * α := by
    have hpt : ∀ᵐ u ∂μ₀, |Real.exp (-Φ u) - Real.exp (-Φ' u)| ≤ ((L₂ : ℝ) * α) * W u := by
      filter_upwards [hbd] with u hu
      have heq1 : -Φ u =
          -(1 / 2 : ℝ) * inner ℝ (y - G u) (Matrix.toEuclideanLin Γ⁻¹ (y - G u)) := by
        dsimp only [Φ]; rw [← hcov G, covMisfitPotential_apply]; ring
      have heq2 : -Φ' u =
          -(1 / 2 : ℝ) * inner ℝ (y - G' u) (Matrix.toEuclideanLin Γ⁻¹ (y - G' u)) := by
        dsimp only [Φ']; rw [← hcov G', covMisfitPotential_apply]; ring
      rw [heq1, heq2]
      have hd := hL₂.dist_le_mul (y - G u) (y - G' u)
      rw [Real.dist_eq, dist_eq_norm, show (y - G u) - (y - G' u) = -(G u - G' u) by abel,
        norm_neg] at hd
      exact hd.trans ((mul_le_mul_of_nonneg_left hu L₂.coe_nonneg).trans_eq (by ring))
    dsimp only [Z]
    rw [ProbabilityTheory.gibbsPartition_eq_integral,
      ProbabilityTheory.gibbsPartition_eq_integral, ← integral_sub hL hL']
    calc |∫ u, (Real.exp (-Φ u) - Real.exp (-Φ' u)) ∂μ₀|
        ≤ ∫ u, |Real.exp (-Φ u) - Real.exp (-Φ' u)| ∂μ₀ := abs_integral_le_integral_abs
      _ ≤ ∫ u, ((L₂ : ℝ) * α) * W u ∂μ₀ :=
          integral_mono_ae (hL.sub hL').abs (hW_l1.const_mul _) hpt
      _ = (L₂ : ℝ) * (∫ u, W u ∂μ₀) * α := by rw [integral_const_mul]; ring
  have hI_le : √(∫ u, (Real.exp (-Φ u / 2) - Real.exp (-Φ' u / 2)) ^ 2 ∂μ₀) ≤
      (L₁ : ℝ) * √(∫ u, (W u) ^ 2 ∂μ₀) * α := by
    have hpt : ∀ᵐ u ∂μ₀, (Real.exp (-Φ u / 2) - Real.exp (-Φ' u / 2)) ^ 2 ≤
        ((L₁ : ℝ) * α) ^ 2 * (W u) ^ 2 := by
      filter_upwards [hbd] with u hu
      have heq1 : -Φ u / 2 =
          -(1 / 4 : ℝ) * inner ℝ (y - G u) (Matrix.toEuclideanLin Γ⁻¹ (y - G u)) := by
        dsimp only [Φ]; rw [← hcov G, covMisfitPotential_apply]; ring
      have heq2 : -Φ' u / 2 =
          -(1 / 4 : ℝ) * inner ℝ (y - G' u) (Matrix.toEuclideanLin Γ⁻¹ (y - G' u)) := by
        dsimp only [Φ']; rw [← hcov G', covMisfitPotential_apply]; ring
      have hd := hL₁.dist_le_mul (y - G u) (y - G' u)
      rw [Real.dist_eq, dist_eq_norm, show (y - G u) - (y - G' u) = -(G u - G' u) by abel,
        norm_neg, ← heq1, ← heq2] at hd
      have h1 : |Real.exp (-Φ u / 2) - Real.exp (-Φ' u / 2)| ≤ ((L₁ : ℝ) * α) * W u :=
        hd.trans ((mul_le_mul_of_nonneg_left hu L₁.coe_nonneg).trans_eq (by ring))
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at hsq; exact hsq.trans_eq (by ring)
    have hf_int : Integrable (fun u ↦ (Real.exp (-Φ u / 2) - Real.exp (-Φ' u / 2)) ^ 2) μ₀ := by
      refine (hW_l2.const_mul (((L₁ : ℝ) * α) ^ 2)).mono' ?_ ?_
      · exact ((Continuous.comp_aestronglyMeasurable (g := fun x : ℝ ↦ Real.exp (-x / 2))
          (by fun_prop) hΦ_meas.aestronglyMeasurable).sub
          (Continuous.comp_aestronglyMeasurable (g := fun x : ℝ ↦ Real.exp (-x / 2))
            (by fun_prop) hΦ'_meas.aestronglyMeasurable)).pow 2
      · filter_upwards [hpt] with u hu
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hu
    have hm := integral_mono_ae hf_int (hW_l2.const_mul (((L₁ : ℝ) * α) ^ 2)) hpt
    rw [integral_const_mul] at hm
    have hs := Real.sqrt_le_sqrt hm
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg L₁.coe_nonneg hα)] at hs
    exact hs.trans_eq (by ring)
  have hmain := paperHellingerDist_gibbsPosterior_le_of_l2 hΦ_meas hΦ'_meas hL hL'
  rw [paperHellingerDist_comm]
  have hC_ge : (√Z)⁻¹ * (L₁ : ℝ) * √(∫ u, (W u) ^ 2 ∂μ₀) +
      ((L₂ : ℝ) * ∫ u, W u ∂μ₀) / Z ≤ C := by dsimp only [C]; linarith
  calc paperHellingerDist (ProbabilityTheory.gibbsPosterior μ₀ Φ)
        (ProbabilityTheory.gibbsPosterior μ₀ Φ')
      ≤ (√Z)⁻¹ * √(∫ u, (Real.exp (-Φ u / 2) - Real.exp (-Φ' u / 2)) ^ 2 ∂μ₀) +
          |Z - ProbabilityTheory.gibbsPartition μ₀ Φ'| / Z := hmain
    _ ≤ (√Z)⁻¹ * ((L₁ : ℝ) * √(∫ u, (W u) ^ 2 ∂μ₀) * α) +
          ((L₂ : ℝ) * (∫ u, W u ∂μ₀) * α) / Z :=
        add_le_add (mul_le_mul_of_nonneg_left hI_le (by positivity))
          (div_le_div_of_nonneg_right hZ_diff hZ.le)
    _ = ((√Z)⁻¹ * (L₁ : ℝ) * √(∫ u, (W u) ^ 2 ∂μ₀) +
          ((L₂ : ℝ) * ∫ u, W u ∂μ₀) / Z) * α := by ring
    _ ≤ C * α := mul_le_mul_of_nonneg_right hC_ge hα

/-- Sequential $O(\psi(n))$ and $O(\sqrt{\psi(n)})$ Hellinger rate consequence of
`hellinger_le_of_l2_forward_bound`. -/
theorem hellinger_rate_gaussianMisfit_of_l2_bound {X : Type*} {J : ℕ} [MeasurableSpace X]
    {μ₀ : Measure X} [IsProbabilityMeasure μ₀] {γ : ℝ} (hγ : γ ≠ 0)
    (y : EuclideanSpace ℝ (Fin J)) {G : X → EuclideanSpace ℝ (Fin J)}
    {G_n : ℕ → X → EuclideanSpace ℝ (Fin J)} (hG : AEMeasurable G μ₀)
    (hGn : ∀ n, AEMeasurable (G_n n) μ₀) {W : X → ℝ} (hW_nn : 0 ≤ᵐ[μ₀] W)
    (hW_l2 : Integrable (fun u ↦ (W u) ^ 2) μ₀) {ψ : ℕ → ℝ} (hψ_nn : ∀ n, 0 ≤ ψ n)
    (hψ : Tendsto ψ atTop (𝓝 0))
    (hbd : ∀ n, ∀ᵐ u ∂μ₀, ‖G u - G_n n u‖ ≤ W u * ψ n) :
    ∃ C > 0,
      (∀ n, paperHellingerDist
        (ProbabilityTheory.gibbsPosterior μ₀
          (ProbabilityTheory.gaussianMisfitPotential γ (G_n n) y))
        (ProbabilityTheory.gibbsPosterior μ₀
          (ProbabilityTheory.gaussianMisfitPotential γ G y)) ≤ C * ψ n) ∧
      (∀ᶠ n in atTop, paperHellingerDist
        (ProbabilityTheory.gibbsPosterior μ₀
          (ProbabilityTheory.gaussianMisfitPotential γ (G_n n) y))
        (ProbabilityTheory.gibbsPosterior μ₀
          (ProbabilityTheory.gaussianMisfitPotential γ G y)) ≤ C * √(ψ n)) := by
  obtain ⟨C, hC_pos, hle⟩ := hellinger_le_of_l2_forward_bound hγ y hG hW_nn hW_l2
  refine ⟨C, hC_pos, fun n ↦ hle (G_n n) (hGn n) (hψ_nn n) (hbd n), ?_⟩
  filter_upwards [hψ.eventually (Iio_mem_nhds zero_lt_one)] with n hn
  have hle_sqrt : ψ n ≤ √(ψ n) := Real.le_sqrt_of_sq_le (by nlinarith [hψ_nn n, mem_Iio.mp hn])
  exact (hle (G_n n) (hGn n) (hψ_nn n) (hbd n)).trans
    (mul_le_mul_of_nonneg_left hle_sqrt hC_pos.le)

end HellingerRateEngine

/-! ### Section 2: Traffic-Flow Initial-Field BIP (`thm:conv_traffic`) and Remark 4.9 -/

section TrafficInitialBIP

/-- **Posterior Hellinger convergence rate for traffic initial-field recovery
(`\label{thm:conv_traffic}`, repaired)**: on any probability prior `(X, μ₀)` over upstream traffic
densities `ρ₀ u` valued a.e. in `[m u, 1]` with `m u > 0`, finite total variation bounded by `V u`,
and $\int_X \frac{1 + V(u)^2}{m(u)^2}\,d\mu_0 < \infty$, if approximations `ρ₀_N n u` satisfy the
centered-cone $L^1$ bound
`∫ x in Icc (x₀ - 2 * ‖w‖ * T) (x₀ + 3 * ‖w‖ * T), |ρ₀ u x - ρ₀_N n u x| ≤ ψ n`
with `ψ n → 0`, then the approximate posteriors converge at rate $O(\psi(n))$ (and hence
$O(\sqrt{\psi(n)})$ as stated in `(1337)`). -/
theorem bayesian_posterior_rate_traffic_init {X : Type*} {J : ℕ} [MeasurableSpace X]
    {μ₀ : Measure X} [IsProbabilityMeasure μ₀] {γ : ℝ} (hγ : γ ≠ 0)
    (y : EuclideanSpace ℝ (Fin J)) {w : AnchoredLipUnit} (hw : w ∈ TrafficLambdaSet)
    {t₀ T : ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T) (x₀ : ℝ) {tObs : Fin J → ℝ}
    (htObs : ∀ j, tObs j ∈ Icc t₀ T) {m V : X → ℝ}
    (hm_pos : ∀ᵐ u ∂μ₀, 0 < m u)
    (hmom : Integrable (fun u ↦ (1 + (V u) ^ 2) / (m u) ^ 2) μ₀)
    {ρ₀ : X → ℝ → ℝ} {ρ₀_N : ℕ → X → ℝ → ℝ}
    {ρ : X → ℝ → ℝ → ℝ} {ρ_N : ℕ → X → ℝ → ℝ → ℝ}
    {z : X → ℝ → ℝ} {z_N : ℕ → X → ℝ → ℝ}
    (hG_meas : AEMeasurable (fun u ↦ WithLp.toLp 2 (fun j ↦ z u (tObs j))) μ₀)
    (hGN_meas : ∀ n, AEMeasurable (fun u ↦ WithLp.toLp 2 (fun j ↦ z_N n u (tObs j))) μ₀)
    {ψ : ℕ → ℝ} (hψ_nn : ∀ n, 0 ≤ ψ n) (hψ : Tendsto ψ atTop (𝓝 0))
    (hsol : ∀ n, ∀ᵐ u ∂μ₀,
      (∀ᵐ x ∂volume, ρ₀ u x ∈ Icc (m u) 1) ∧
      (∀ᵐ x ∂volume, ρ₀_N n u x ∈ Icc (m u) 1) ∧
      TauCeti.totalVariationOn volume ⊤ (ρ₀ u) < ⊤ ∧
      TauCeti.totalVariationOn volume ⊤ (ρ₀_N n u) < ⊤ ∧
      IsKruzkovEntropySolution1D (trafficFlux w.extFn) (ρ₀ u) (ρ u) ∧
      IsKruzkovEntropySolution1D (trafficFlux w.extFn) (ρ₀_N n u) (ρ_N n u) ∧
      IsFilippovTrajectoryOn w.extFn (ρ u) t₀ T x₀ (z u) ∧
      IsFilippovTrajectoryOn w.extFn (ρ_N n u) t₀ T x₀ (z_N n u) ∧
      ∫ x in Icc (x₀ - 2 * ‖w‖ * T) (x₀ + 3 * ‖w‖ * T), |ρ₀ u x - ρ₀_N n u x| ≤ ψ n) :
    let G : X → EuclideanSpace ℝ (Fin J) := fun u ↦ WithLp.toLp 2 (fun j ↦ z u (tObs j))
    let G_N : ℕ → X → EuclideanSpace ℝ (Fin J) :=
      fun n u ↦ WithLp.toLp 2 (fun j ↦ z_N n u (tObs j))
    ∃ C > 0,
      (∀ n, paperHellingerDist
        (ProbabilityTheory.gibbsPosterior μ₀
          (ProbabilityTheory.gaussianMisfitPotential γ (G_N n) y))
        (ProbabilityTheory.gibbsPosterior μ₀
          (ProbabilityTheory.gaussianMisfitPotential γ G y)) ≤ C * ψ n) ∧
      (∀ᶠ n in atTop, paperHellingerDist
        (ProbabilityTheory.gibbsPosterior μ₀
          (ProbabilityTheory.gaussianMisfitPotential γ (G_N n) y))
        (ProbabilityTheory.gibbsPosterior μ₀
          (ProbabilityTheory.gaussianMisfitPotential γ G y)) ≤ C * √(ψ n)) := by
  intro G G_N
  obtain ⟨hw_anti, hw1, -⟩ :=
    isTrafficSpeed_iff.mp (isTrafficSpeed_extFn_of_mem_trafficLambdaSet hw)
  have hw_clamp : w.extFn ∘ clampUnit = w.extFn := funext fun ρ_val ↦ by
    simp only [Function.comp_apply, AnchoredLipUnit.extFn_apply,
      clampUnit_eq_self (clampUnit_mem_Icc ρ_val)]
  let W : X → ℝ := fun u ↦ √(J : ℝ) * (2 * √((1 + (V u) ^ 2) / (m u) ^ 2))
  have hW_nn : 0 ≤ᵐ[μ₀] W := ae_of_all _ fun u ↦ by dsimp only [W]; positivity
  have hW_l2 : Integrable (fun u ↦ (W u) ^ 2) μ₀ := by
    have heq : (fun u ↦ (W u) ^ 2) = fun u ↦ (4 * (J : ℝ)) * ((1 + (V u) ^ 2) / (m u) ^ 2) :=
      funext fun u ↦ by
        have hnn : 0 ≤ (1 + (V u) ^ 2) / (m u) ^ 2 := by positivity
        dsimp only [W]; rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg J), Real.sq_sqrt hnn]
        ring
    rw [heq]; exact hmom.const_mul _
  refine hellinger_rate_gaussianMisfit_of_l2_bound hγ y hG_meas hGN_meas hW_nn hW_l2 hψ_nn hψ
    fun n ↦ ?_
  filter_upwards [hm_pos, hsol n] with u hmu
    ⟨hρ₀_m, hρN_m, htv₁, htv₂, hρ_s, hρN_s, hz_s, hzN_s, hl1⟩
  have hinv_le : (m u)⁻¹ ≤ √((1 + (V u) ^ 2) / (m u) ^ 2) := by
    rw [← Real.sqrt_sq (inv_nonneg.mpr hmu.le)]
    refine Real.sqrt_le_sqrt ?_
    rw [inv_pow, ← one_div]
    exact div_le_div_of_nonneg_right (by linarith [sq_nonneg (V u)]) (sq_nonneg (m u))
  have hpt : ∀ j : Fin J, |z u (tObs j) - z_N n u (tObs j)| ≤
      (2 * √((1 + (V u) ^ 2) / (m u) ^ 2)) * ψ n := fun j ↦ by
    have hst := traffic_trajectory_l1_lipschitz_stability hw_anti hw1
      w.lipschitzWith_extFn.lipschitzOnWith hmu hρ₀_m hρN_m htv₁ htv₂
      (by rwa [hw_clamp]) (by rwa [hw_clamp]) ht₀ ht₀T
      (by rwa [hw_clamp]) (by rwa [hw_clamp])
      (by simpa only [coe_nnNorm] using hl1) (tObs j) (htObs j)
    calc |z u (tObs j) - z_N n u (tObs j)|
        ≤ (2 / m u) * ψ n := hst
      _ = (2 * (m u)⁻¹) * ψ n := by rw [div_eq_mul_inv]
      _ ≤ (2 * √((1 + (V u) ^ 2) / (m u) ^ 2)) * ψ n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le zero_le_two) (hψ_nn n)
  have hdiff : G u - G_N n u = WithLp.toLp 2 (fun j ↦ z u (tObs j) - z_N n u (tObs j)) := by
    ext j; rfl
  rw [hdiff]
  exact (norm_toLp_le_sqrt_card_mul
    (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (hψ_nn n)) hpt).trans_eq
    (by dsimp only [W]; ring)

/-- Smooth `(0, 1)`-valued link map `F(s)` from Remark 4.9 (`main.tex:1368-1373`):
`F(s) = (1 / 2) exp s` for `s ≤ 0` and `1 - (1 / 2) exp (-s)` for `s > 0`. -/
noncomputable def trafficSigmoid (s : ℝ) : ℝ :=
  if s ≤ 0 then (1 / 2 : ℝ) * Real.exp s else 1 - (1 / 2 : ℝ) * Real.exp (-s)

lemma trafficSigmoid_def : trafficSigmoid =
    fun s ↦ if s ≤ 0 then (1 / 2 : ℝ) * Real.exp s else 1 - (1 / 2 : ℝ) * Real.exp (-s) := by
  rfl

@[grind =] lemma trafficSigmoid_apply (s : ℝ) : trafficSigmoid s =
    if s ≤ 0 then (1 / 2 : ℝ) * Real.exp s else 1 - (1 / 2 : ℝ) * Real.exp (-s) := by
  rfl

@[simp] lemma trafficSigmoid_zero : trafficSigmoid 0 = 1 / 2 := by
  simp [trafficSigmoid_apply]

/-- Reflection symmetry `trafficSigmoid (-s) = 1 - trafficSigmoid s` for all `s : ℝ`. -/
theorem trafficSigmoid_neg (s : ℝ) : trafficSigmoid (-s) = 1 - trafficSigmoid s := by
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · have h1 : ¬ (-s ≤ 0) := by linarith
    simp only [trafficSigmoid_apply, h1, hlt.le, ↓reduceIte, neg_neg]
  · norm_num [trafficSigmoid_apply]
  · have h1 : -s ≤ 0 := by linarith
    have h2 : ¬ (s ≤ 0) := by linarith
    simp only [trafficSigmoid_apply, h1, h2, ↓reduceIte]; ring

/-- Every value `trafficSigmoid s` lies strictly in `(0, 1)`. -/
theorem trafficSigmoid_mem_Ioo (s : ℝ) : trafficSigmoid s ∈ Ioo (0 : ℝ) 1 := by
  rw [trafficSigmoid_apply]
  by_cases hs : s ≤ 0
  · simp only [hs, ↓reduceIte]
    exact ⟨by positivity, by linarith [Real.exp_le_one_iff.mpr hs]⟩
  · simp only [hs, ↓reduceIte]
    have hneg : -s < 0 := by linarith
    exact ⟨by linarith [Real.exp_lt_one_iff.mpr hneg], by linarith [Real.exp_pos (-s)]⟩

/-- `trafficSigmoid` is monotone and globally `(1 / 2)`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_trafficSigmoid :
    Monotone trafficSigmoid ∧ LipschitzWith (1 / 2) trafficSigmoid := by
  have hneg_step : ∀ a b : ℝ, a ≤ b → b ≤ 0 →
      0 ≤ trafficSigmoid b - trafficSigmoid a ∧
        trafficSigmoid b - trafficSigmoid a ≤ (1 / 2 : ℝ) * (b - a) := fun a b hab hb0 ↦ by
    have ha0 : a ≤ 0 := hab.trans hb0
    simp only [trafficSigmoid_apply, ha0, hb0, ↓reduceIte]
    refine ⟨by linarith [Real.exp_le_exp.mpr hab], ?_⟩
    have hexp_le : Real.exp b ≤ 1 := Real.exp_le_one_iff.mpr hb0
    have h1 : 1 - Real.exp (a - b) ≤ b - a := by linarith [Real.add_one_le_exp (a - b)]
    have hprod : Real.exp b - Real.exp a = Real.exp b * (1 - Real.exp (a - b)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, show b + (a - b) = a by ring]
    have hle : Real.exp b * (1 - Real.exp (a - b)) ≤ 1 * (b - a) := by
      have hnn : 0 ≤ 1 - Real.exp (a - b) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
      exact mul_le_mul hexp_le h1 hnn (by linarith)
    linarith
  have hstep : ∀ a b : ℝ, a ≤ b →
      0 ≤ trafficSigmoid b - trafficSigmoid a ∧
        trafficSigmoid b - trafficSigmoid a ≤ (1 / 2 : ℝ) * (b - a) := fun a b hab ↦ by
    rcases le_total b 0 with hb0 | h0b
    · exact hneg_step a b hab hb0
    · rcases le_total a 0 with ha0 | h0a
      · obtain ⟨h1, h2⟩ := hneg_step a 0 ha0 le_rfl
        obtain ⟨h3, h4⟩ := hneg_step (-b) 0 (by linarith) le_rfl
        rw [trafficSigmoid_neg, trafficSigmoid_zero] at h3 h4
        rw [trafficSigmoid_zero] at h1 h2
        exact ⟨by linarith, by linarith⟩
      · obtain ⟨h1, h2⟩ := hneg_step (-b) (-a) (by linarith) (by linarith)
        rw [trafficSigmoid_neg, trafficSigmoid_neg] at h1 h2
        exact ⟨by linarith, by linarith⟩
  refine ⟨fun a b hab ↦ sub_nonneg.mp (hstep a b hab).1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have h12 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [h12, Real.dist_eq, Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · obtain ⟨h1, h2⟩ := hstep x y hxy
    rw [abs_sub_comm, abs_of_nonneg h1, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    exact h2
  · obtain ⟨h1, h2⟩ := hstep y x hyx
    rw [abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact h2

/-- **Remark 4.9 `BV1D` pushforward lower and total-variation bounds (`main.tex:1376-1380`)**:
for any `v : BV1D` with `V = (TauCeti.totalVariationOn volume ⊤ v).toReal`, the transformed density
`trafficSigmoid ∘ v` lies a.e. in `[(1 / 2) exp (-V), 1]` (hence `≥ (1 / 2) exp (-‖v‖)`) and has
spatial total variation at most `(1 / 2) * V` (hence `≤ (1 / 2) * ‖v‖`). -/
theorem trafficSigmoid_comp_memBV_bounds (v : BV1D) :
    let V : ℝ := (TauCeti.totalVariationOn volume ⊤ v).toReal
    (∀ᵐ x ∂volume, trafficSigmoid ((v : ℝ → ℝ) x) ∈
      Icc ((1 / 2 : ℝ) * Real.exp (-V)) 1) ∧
    (∀ᵐ x ∂volume, trafficSigmoid ((v : ℝ → ℝ) x) ∈
      Icc ((1 / 2 : ℝ) * Real.exp (-‖v‖)) 1) ∧
    TauCeti.totalVariationOn volume ⊤ (trafficSigmoid ∘ (v : ℝ → ℝ)) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * V) ∧
    TauCeti.totalVariationOn volume ⊤ (trafficSigmoid ∘ (v : ℝ → ℝ)) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * ‖v‖) := by
  intro V
  obtain ⟨hmono, hlip⟩ := lipschitzWith_trafficSigmoid
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  have hV_le_norm : V ≤ ‖v‖ := by
    rw [TauCeti.BV.norm_def]; exact le_add_of_nonneg_left (norm_nonneg _)
  obtain ⟨_, hv_bd⟩ := ae_abs_le_totalVariationOn_of_memBV v
  have hae_V : ∀ᵐ x ∂volume, trafficSigmoid ((v : ℝ → ℝ) x) ∈
      Icc ((1 / 2 : ℝ) * Real.exp (-V)) 1 := by
    filter_upwards [hv_bd] with x hx
    have hlo : -V ≤ (v : ℝ → ℝ) x := (abs_le.mp hx).1
    have hsig_lo : trafficSigmoid (-V) = (1 / 2 : ℝ) * Real.exp (-V) := by
      simp only [trafficSigmoid_apply, show -V ≤ 0 by linarith, ↓reduceIte]
    exact ⟨hsig_lo ▸ hmono hlo, (trafficSigmoid_mem_Ioo _).2.le⟩
  have hae_norm : ∀ᵐ x ∂volume, trafficSigmoid ((v : ℝ → ℝ) x) ∈
      Icc ((1 / 2 : ℝ) * Real.exp (-‖v‖)) 1 := by
    filter_upwards [hae_V] with x hx
    refine ⟨?_, hx.2⟩
    have hexp : Real.exp (-‖v‖) ≤ Real.exp (-V) := Real.exp_le_exp.mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans hx.1
  have hv_int : Integrable (v : ℝ → ℝ) volume :=
    integrableOn_univ.mp (by simpa only [TopologicalSpace.Opens.coe_top] using v.integrableOn)
  have hv_loc : LocallyIntegrable (v : ℝ → ℝ) volume := hv_int.locallyIntegrable
  have hFv_loc : LocallyIntegrable (trafficSigmoid ∘ (v : ℝ → ℝ)) volume := fun x ↦ by
    refine ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
    refine (integrableOn_const (C := (1 : ℝ)) isCompact_Icc.measure_lt_top.ne).mono'
      (hlip.continuous.comp_aestronglyMeasurable
        (hv_loc.aestronglyMeasurable.mono_measure Measure.restrict_le_self))
      (ae_of_all _ fun y ↦ ?_)
    have hm := trafficSigmoid_mem_Ioo ((v : ℝ → ℝ) y)
    rw [Function.comp_apply, Real.norm_of_nonneg hm.1.le]; exact hm.2.le
  have htv_le : TauCeti.totalVariationOn volume ⊤ (trafficSigmoid ∘ (v : ℝ → ℝ)) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * V) := by
    have hloc_e1 : ∀ {g : ℝ → ℝ}, LocallyIntegrable g volume →
        LocallyIntegrable (fun x ↦ euclid1Equiv (g x)) volume := fun {g} hg x ↦
      let ⟨U, hU, hi⟩ := hg x
      ⟨U, hU, euclid1Equiv.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hi⟩
    rw [← distributionalTV_euclid1_eq_totalVariationOn hFv_loc,
      distributionalTV_eq_iSup (hloc_e1 hFv_loc)]
    have hv_tv : distributionalTV (fun x ↦ euclid1Equiv ((v : ℝ → ℝ) x)) =
        ENNReal.ofReal V := by
      rw [distributionalTV_euclid1_eq_totalVariationOn hv_loc]
      exact (ENNReal.ofReal_toReal v.totalVariationOn_lt_top.ne).symm
    refine iSup_le fun h ↦ ?_
    have hshift_int : Integrable (fun x ↦ (v : ℝ → ℝ) (x - (h : ℝ)) - (v : ℝ → ℝ) x) volume :=
      (hv_int.comp_sub_right (h : ℝ)).sub hv_int
    have hF_int : Integrable (fun x ↦
        trafficSigmoid ((v : ℝ → ℝ) (x - (h : ℝ))) - trafficSigmoid ((v : ℝ → ℝ) x)) volume := by
      refine (hshift_int.norm.const_mul (1 / 2 : ℝ)).mono'
        (((hlip.continuous.comp_aestronglyMeasurable
          (hv_int.comp_sub_right (h : ℝ)).aestronglyMeasurable).sub
          (hlip.continuous.comp_aestronglyMeasurable hv_int.aestronglyMeasurable)))
        (ae_of_all _ fun x ↦ ?_)
      have hd := hlip.dist_le_mul ((v : ℝ → ℝ) (x - (h : ℝ))) ((v : ℝ → ℝ) x)
      have h12 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
      simpa only [h12, Real.dist_eq, Real.norm_eq_abs] using hd
    have he1 : eLpNorm (fun x ↦ spatialShift (h : ℝ)
        (fun y ↦ euclid1Equiv ((trafficSigmoid ∘ (v : ℝ → ℝ)) y)) x -
        euclid1Equiv ((trafficSigmoid ∘ (v : ℝ → ℝ)) x)) 1 volume =
        ENNReal.ofReal (∫ x, |trafficSigmoid ((v : ℝ → ℝ) (x - (h : ℝ))) -
          trafficSigmoid ((v : ℝ → ℝ) x)|) := by
      have hnorm : eLpNorm (fun x ↦ spatialShift (h : ℝ)
          (fun y ↦ euclid1Equiv ((trafficSigmoid ∘ (v : ℝ → ℝ)) y)) x -
          euclid1Equiv ((trafficSigmoid ∘ (v : ℝ → ℝ)) x)) 1 volume =
          eLpNorm (fun x ↦ trafficSigmoid ((v : ℝ → ℝ) (x - (h : ℝ))) -
            trafficSigmoid ((v : ℝ → ℝ) x)) 1 volume :=
        eLpNorm_congr_norm_ae
          ((((locallyIntegrable_spatialShift_iff (h : ℝ) _).mpr
            (hloc_e1 hFv_loc)).sub (hloc_e1 hFv_loc)).aestronglyMeasurable)
          hF_int.aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            simp only [Function.comp_apply, spatialShift_apply,
              ← map_sub euclid1Equiv, euclid1Equiv.norm_map])
      rw [hnorm, eLpNorm_one_eq_lintegral_eNorm hF_int.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hF_int]
      simp only [Real.norm_eq_abs]
    have he_v : eLpNorm (fun x ↦ spatialShift (h : ℝ)
        (fun y ↦ euclid1Equiv ((v : ℝ → ℝ) y)) x -
        euclid1Equiv ((v : ℝ → ℝ) x)) 1 volume =
        ENNReal.ofReal (∫ x, |(v : ℝ → ℝ) (x - (h : ℝ)) - (v : ℝ → ℝ) x|) := by
      have hn1 : eLpNorm (fun x ↦ spatialShift (h : ℝ)
          (fun y ↦ euclid1Equiv ((v : ℝ → ℝ) y)) x -
          euclid1Equiv ((v : ℝ → ℝ) x)) 1 volume =
          eLpNorm (fun x ↦ (v : ℝ → ℝ) (x - (h : ℝ)) - (v : ℝ → ℝ) x) 1 volume :=
        eLpNorm_congr_norm_ae
          ((((locallyIntegrable_spatialShift_iff (h : ℝ) _).mpr
            (hloc_e1 hv_loc)).sub (hloc_e1 hv_loc)).aestronglyMeasurable)
          hshift_int.aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            simp only [spatialShift_apply, ← map_sub euclid1Equiv, euclid1Equiv.norm_map])
      rw [hn1, eLpNorm_one_eq_lintegral_eNorm hshift_int.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hshift_int]
      simp only [Real.norm_eq_abs]
    have hint_le : ∫ x, |trafficSigmoid ((v : ℝ → ℝ) (x - (h : ℝ))) -
        trafficSigmoid ((v : ℝ → ℝ) x)| ≤
        (1 / 2 : ℝ) * ∫ x, |(v : ℝ → ℝ) (x - (h : ℝ)) - (v : ℝ → ℝ) x| := by
      have hm := integral_mono hF_int.abs (hshift_int.abs.const_mul (1 / 2 : ℝ)) fun x ↦ by
        have hd := hlip.dist_le_mul ((v : ℝ → ℝ) (x - (h : ℝ))) ((v : ℝ → ℝ) x)
        have h12 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
        simpa only [h12, Real.dist_eq] using hd
      rwa [integral_const_mul] at hm
    have hel_le : eLpNorm (fun x ↦ spatialShift (h : ℝ)
        (fun y ↦ euclid1Equiv ((trafficSigmoid ∘ (v : ℝ → ℝ)) y)) x -
        euclid1Equiv ((trafficSigmoid ∘ (v : ℝ → ℝ)) x)) 1 volume ≤
        ENNReal.ofReal (1 / 2 : ℝ) * eLpNorm (fun x ↦ spatialShift (h : ℝ)
          (fun y ↦ euclid1Equiv ((v : ℝ → ℝ) y)) x -
          euclid1Equiv ((v : ℝ → ℝ) x)) 1 volume := by
      rw [he1, he_v, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hint_le
    calc (ENNReal.ofReal (h : ℝ))⁻¹ * eLpNorm (fun x ↦ spatialShift (h : ℝ)
          (fun y ↦ euclid1Equiv ((trafficSigmoid ∘ (v : ℝ → ℝ)) y)) x -
          euclid1Equiv ((trafficSigmoid ∘ (v : ℝ → ℝ)) x)) 1 volume
        ≤ (ENNReal.ofReal (h : ℝ))⁻¹ * (ENNReal.ofReal (1 / 2 : ℝ) *
            eLpNorm (fun x ↦ spatialShift (h : ℝ)
              (fun y ↦ euclid1Equiv ((v : ℝ → ℝ) y)) x -
              euclid1Equiv ((v : ℝ → ℝ) x)) 1 volume) :=
          mul_le_mul_of_nonneg_left hel_le zero_le
      _ = ENNReal.ofReal (1 / 2 : ℝ) * ((ENNReal.ofReal (h : ℝ))⁻¹ *
            eLpNorm (fun x ↦ spatialShift (h : ℝ)
              (fun y ↦ euclid1Equiv ((v : ℝ → ℝ) y)) x -
              euclid1Equiv ((v : ℝ → ℝ) x)) 1 volume) := by
          rw [← mul_assoc, mul_comm (ENNReal.ofReal (h : ℝ))⁻¹, mul_assoc]
      _ ≤ ENNReal.ofReal (1 / 2 : ℝ) *
            distributionalTV (fun x ↦ euclid1Equiv ((v : ℝ → ℝ) x)) :=
          mul_le_mul_of_nonneg_left
            (by
              rw [distributionalTV_eq_iSup (hloc_e1 hv_loc)]
              exact le_iSup (fun i : Ioi (0 : ℝ) ↦ (ENNReal.ofReal (i : ℝ))⁻¹ *
                eLpNorm (fun x ↦ spatialShift (i : ℝ) (fun y ↦ euclid1Equiv ((v : ℝ → ℝ) y)) x -
                  euclid1Equiv ((v : ℝ → ℝ) x)) 1 volume) h) zero_le
      _ = ENNReal.ofReal ((1 / 2 : ℝ) * V) := by
          rw [hv_tv, ← ENNReal.ofReal_mul (by positivity)]
  exact ⟨hae_V, hae_norm, htv_le,
    htv_le.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hV_le_norm (by positivity)))⟩

/-- **Remark 4.9 Fernique prior moment verification (`main.tex:1360-1386`)**: for any Gaussian
probability measure `ν₀` on a Polish Banach space `E` continuously embedded into `BV1D` via
`ι : E →L[ℝ] BV1D` (such as $W^{1,1}(\mathbb{R}) \hookrightarrow BV(\mathbb{R})$), the transformed
densities `ρ₀ w = trafficSigmoid ∘ (ι w)` have positive lower bound `m w = (1 / 2) exp (-‖ι w‖)`,
total variation bounded by `V w = (1 / 2) ‖ι w‖`, and finite moment
`Integrable (fun w ↦ (1 + (V w) ^ 2) / (m w) ^ 2) ν₀`. -/
theorem integrable_trafficSigmoid_moment_of_isGaussian {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (ι : E →L[ℝ] BV1D) {ν₀ : Measure E}
    [ProbabilityTheory.IsGaussian ν₀] :
    let m : E → ℝ := fun w ↦ (1 / 2 : ℝ) * Real.exp (-‖ι w‖)
    let V : E → ℝ := fun w ↦ (1 / 2 : ℝ) * ‖ι w‖
    (∀ w : E, 0 < m w ∧
      (∀ᵐ x ∂volume, trafficSigmoid (((ι w : BV1D) : ℝ → ℝ) x) ∈ Icc (m w) 1) ∧
      TauCeti.totalVariationOn volume ⊤ (trafficSigmoid ∘ ((ι w : BV1D) : ℝ → ℝ)) ≤
        ENNReal.ofReal (V w)) ∧
    Integrable (fun w : E ↦ (1 + (V w) ^ 2) / (m w) ^ 2) ν₀ := by
  intro m V
  refine ⟨fun w ↦ ?_, ?_⟩
  · obtain ⟨_, hae, _, htv⟩ := trafficSigmoid_comp_memBV_bounds (ι w)
    exact ⟨by dsimp only [m]; positivity, hae, htv⟩
  obtain ⟨c, hc_pos, hc_int⟩ := ProbabilityTheory.IsGaussian.exists_integrable_exp_sq ν₀
  let K : ℝ := 4 * Real.exp (9 * ‖ι‖ ^ 2 / (4 * c))
  have hmeas : AEStronglyMeasurable (fun w : E ↦ (1 + (V w) ^ 2) / (m w) ^ 2) ν₀ := by
    have hV_c : Continuous V := continuous_const.mul (continuous_norm.comp ι.continuous)
    have hm_c : Continuous m :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_norm.comp ι.continuous).neg)
    exact ((continuous_const.add (hV_c.pow 2)).div (hm_c.pow 2)
      fun w ↦ pow_ne_zero 2 (by dsimp only [m]; positivity)).aestronglyMeasurable
  refine (hc_int.const_mul K).mono' hmeas (ae_of_all _ fun w ↦ ?_)
  have hr_nn : 0 ≤ ‖ι w‖ := norm_nonneg (ι w)
  have hpoly_exp : 1 + (1 / 4 : ℝ) * ‖ι w‖ ^ 2 ≤ Real.exp ‖ι w‖ := by
    have hsum := Real.sum_le_exp_of_nonneg hr_nn 3
    norm_num [Finset.sum_range_succ] at hsum
    nlinarith
  have hlin_sq : 3 * ‖ι w‖ ≤ c * ‖w‖ ^ 2 + 9 * ‖ι‖ ^ 2 / (4 * c) := by
    have h1 : 3 * ‖ι w‖ ≤ 3 * (‖ι‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_left (ι.le_opNorm w) (by norm_num)
    have hsq : 0 ≤ (√c * ‖w‖ - 3 * ‖ι‖ / (2 * √c)) ^ 2 := sq_nonneg _
    have hs_pos : 0 < √c := Real.sqrt_pos.mpr hc_pos
    have hexp : (√c * ‖w‖ - 3 * ‖ι‖ / (2 * √c)) ^ 2 =
        c * ‖w‖ ^ 2 - 3 * (‖ι‖ * ‖w‖) + 9 * ‖ι‖ ^ 2 / (4 * c) := by
      have hc_sq : √c ^ 2 = c := Real.sq_sqrt hc_pos.le
      calc (√c * ‖w‖ - 3 * ‖ι‖ / (2 * √c)) ^ 2
          = √c ^ 2 * ‖w‖ ^ 2 - 2 * (√c * ‖w‖) * (3 * ‖ι‖ / (2 * √c)) +
              (3 * ‖ι‖) ^ 2 / (4 * √c ^ 2) := by field_simp [hs_pos.ne']; ring
        _ = c * ‖w‖ ^ 2 - 3 * (‖ι‖ * ‖w‖) + 9 * ‖ι‖ ^ 2 / (4 * c) := by
            rw [hc_sq]; field_simp [hs_pos.ne']; ring
    linarith
  have hval_nn : 0 ≤ (1 + (V w) ^ 2) / (m w) ^ 2 := by dsimp only [V, m]; positivity
  rw [Real.norm_of_nonneg hval_nn]
  have hrew : (1 + (V w) ^ 2) / (m w) ^ 2 =
      4 * (1 + (1 / 4 : ℝ) * ‖ι w‖ ^ 2) * Real.exp (2 * ‖ι w‖) := by
    dsimp only [V, m]
    have hexp_inv : (Real.exp (-‖ι w‖)) ^ 2 * Real.exp (2 * ‖ι w‖) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      simp
    rw [div_eq_iff (pow_ne_zero 2 (by positivity))]
    calc 1 + (1 / 2 * ‖ι w‖) ^ 2
        = (1 + 1 / 4 * ‖ι w‖ ^ 2) * 1 := by ring
      _ = (1 + 1 / 4 * ‖ι w‖ ^ 2) * ((Real.exp (-‖ι w‖)) ^ 2 * Real.exp (2 * ‖ι w‖)) := by
          rw [hexp_inv]
      _ = 4 * (1 + 1 / 4 * ‖ι w‖ ^ 2) * Real.exp (2 * ‖ι w‖) *
            (1 / 2 * Real.exp (-‖ι w‖)) ^ 2 := by ring
  rw [hrew]
  calc 4 * (1 + (1 / 4 : ℝ) * ‖ι w‖ ^ 2) * Real.exp (2 * ‖ι w‖)
      ≤ 4 * Real.exp ‖ι w‖ * Real.exp (2 * ‖ι w‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly_exp (by norm_num))
          (Real.exp_pos _).le
    _ = 4 * Real.exp (3 * ‖ι w‖) := by
        rw [mul_assoc, ← Real.exp_add, show ‖ι w‖ + 2 * ‖ι w‖ = 3 * ‖ι w‖ by ring]
    _ ≤ 4 * Real.exp (c * ‖w‖ ^ 2 + 9 * ‖ι‖ ^ 2 / (4 * c)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlin_sq) (by norm_num)
    _ = K * Real.exp (c * ‖w‖ ^ 2) := by
        dsimp only [K]; rw [Real.exp_add]; ring

/-- Concrete non-Dirac Gaussian Remark 4.9 prior witness via `gaussianReal 0 1` pushed along a
nontrivial ray in `BV1D`. -/
theorem exists_gaussian_trafficSigmoid_prior_witness :
    ∃ (ι : ℝ →L[ℝ] BV1D) (ν₀ : Measure ℝ),
      ι 1 ≠ 0 ∧ IsProbabilityMeasure ν₀ ∧ ProbabilityTheory.IsGaussian ν₀ ∧
      (∀ x : ℝ, ν₀ ≠ Measure.dirac x) ∧
      Integrable (fun s : ℝ ↦
        (1 + ((1 / 2 : ℝ) * ‖ι s‖) ^ 2) / ((1 / 2 : ℝ) * Real.exp (-‖ι s‖)) ^ 2) ν₀ := by
  have hmem : TauCeti.MemBV volume (⊤ : TopologicalSpace.Opens ℝ)
      ((Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) := by
    let m₁ : ℝ → ℝ := fun x ↦ if x < 0 then 0 else 1
    let m₂ : ℝ → ℝ := fun x ↦ if x ≤ 1 then 0 else 1
    have hm₁ : Monotone m₁ := fun _ _ h ↦ by dsimp [m₁]; split_ifs <;> linarith
    have hm₂ : Monotone m₂ := fun _ _ h ↦ by dsimp [m₂]; split_ifs <;> linarith
    have hg : (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) = m₁ - m₂ := by
      ext x; dsimp [m₁, m₂]; rw [indicator_apply]; by_cases h1 : x < 0
      · simp [h1, show x ≤ 1 by linarith]
      · by_cases h2 : x ≤ 1 <;> simp [h1, not_lt.mp h1, h2]
    exact TauCeti.memBV_iff.mpr ⟨integrableOn_univ.mpr ((integrableOn_const (C := (1 : ℝ))
      isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc),
      (hg ▸ ((hm₁.monotoneOn univ).boundedVariationOn (C := 1) fun x _ ↦ by
        dsimp [m₁]; split_ifs <;> norm_num).sub ((hm₂.monotoneOn univ).boundedVariationOn (C := 1)
        fun x _ ↦ by dsimp [m₂]; split_ifs <;> norm_num)).totalVariationOn_lt_top ⊤⟩
  let u₁ : BV1D := TauCeti.BV.ofFunction ((Icc (0 : ℝ) 1).indicator (fun _ ↦ 1)) hmem
  have hu₁_ne : u₁ ≠ 0 := by
    intro heq
    have h0 := TauCeti.BV.coeFn_zero (μ := volume) (Ω := (⊤ : TopologicalSpace.Opens ℝ))
    have h1 := TauCeti.BV.coeFn_ofFunction ((Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) hmem
    simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at h0 h1
    have hI := setIntegral_congr_ae measurableSet_Icc
      ((h1.symm.trans (heq ▸ h0)).mono fun _ h (_ : _ ∈ Icc (0 : ℝ) 1) ↦ h)
    simp only [setIntegral_indicator measurableSet_Icc, inter_self, setIntegral_const,
      Real.volume_real_Icc_of_le zero_le_one, smul_eq_mul, Pi.zero_apply, integral_zero] at hI
    norm_num at hI
  let ι : ℝ →L[ℝ] BV1D := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) u₁
  let ν₀ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  have hnd : ∀ x : ℝ, ν₀ ≠ Measure.dirac x := fun x hx ↦ by
    have hs : ν₀ {x} = 0 := by
      have : NullSingletonClass ν₀ :=
        ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
      exact measure_singleton x
    rw [hx, Measure.dirac_apply' x (measurableSet_singleton x),
      Set.indicator_of_mem (mem_singleton x), Pi.one_apply] at hs
    exact one_ne_zero hs
  exact ⟨ι, ν₀, by simpa [ι] using hu₁_ne, inferInstance, inferInstance, hnd,
    (integrable_trafficSigmoid_moment_of_isGaussian ι (ν₀ := ν₀)).2⟩

end TrafficInitialBIP

/-! ### Section 3: Traffic Velocity/Flux BIP (`t:fLwpBay`, `thm:p_rate_flux`) -/

section TrafficFluxBIP

private lemma continuous_anchoredLipUnit_eval (x : Icc (0 : ℝ) 1) :
    Continuous (fun w : AnchoredLipUnit ↦ w x) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun w₁ w₂ ↦ by
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, ← AnchoredLipUnit.sub_apply,
      Real.norm_eq_abs] using (w₁ - w₂).abs_apply_le_norm x).continuous

/-- `TrafficLambdaSet` is a Borel $G_\delta$ measurable subset of `AnchoredLipUnit`. -/
theorem measurableSet_trafficLambdaSet : MeasurableSet TrafficLambdaSet := by
  let S : ℚ × ℚ → Set AnchoredLipUnit := fun q ↦
    if h : 0 ≤ (q.1 : ℝ) ∧ (q.1 : ℝ) < (q.2 : ℝ) ∧ (q.2 : ℝ) ≤ 1 then
      {w : AnchoredLipUnit |
        w ⟨(q.2 : ℝ), ⟨h.1.trans h.2.1.le, h.2.2⟩⟩ <
          w ⟨(q.1 : ℝ), ⟨h.1, h.2.1.le.trans h.2.2⟩⟩}
    else univ
  have hS_open : ∀ q : ℚ × ℚ, IsOpen (S q) := fun q ↦ by
    dsimp only [S]
    split_ifs with h
    · exact isOpen_lt (continuous_anchoredLipUnit_eval _) (continuous_anchoredLipUnit_eval _)
    · exact isOpen_univ
  have heq : TrafficLambdaSet = ⋂ q : ℚ × ℚ, S q := by
    ext w; simp only [mem_trafficLambdaSet_iff, mem_iInter]
    refine ⟨fun hw q ↦ ?_, fun hq ↦ ?_⟩
    · dsimp only [S]; split_ifs with h
      · exact hw (show (⟨(q.1 : ℝ), _⟩ : Icc (0 : ℝ) 1) < ⟨(q.2 : ℝ), _⟩ from h.2.1)
      · trivial
    · have hrat : ∀ q₁ q₂ : ℚ,
          ∀ (h : 0 ≤ (q₁ : ℝ) ∧ (q₁ : ℝ) < (q₂ : ℝ) ∧ (q₂ : ℝ) ≤ 1),
            w ⟨(q₂ : ℝ), ⟨h.1.trans h.2.1.le, h.2.2⟩⟩ <
              w ⟨(q₁ : ℝ), ⟨h.1, h.2.1.le.trans h.2.2⟩⟩ := fun q₁ q₂ h ↦ by
        have hm := hq (q₁, q₂)
        dsimp only [S] at hm
        simp only [h] at hm
        exact hm
      have hanti : Antitone (w : Icc (0 : ℝ) 1 → ℝ) := fun a b hab ↦ by
        rcases eq_or_lt_of_le (show (a : ℝ) ≤ (b : ℝ) from hab) with heq_ab | hlt_ab
        · rw [Subtype.ext heq_ab]
        · let d : ℝ := ((b : ℝ) - (a : ℝ)) / 3
          have hd : 0 < d := by dsimp [d]; linarith
          have hδ_le : ∀ n : ℕ, d / ((n : ℝ) + 1) ≤ d := fun n ↦
            div_le_self hd.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
          have hδ_pos : ∀ n : ℕ, 0 < d / ((n : ℝ) + 1) := fun n ↦
            div_pos hd (by positivity)
          choose r hr using fun n : ℕ ↦
            exists_rat_btwn (show (a : ℝ) < (a : ℝ) + d / ((n : ℝ) + 1) by linarith [hδ_pos n])
          choose s hs using fun n : ℕ ↦
            exists_rat_btwn (show (b : ℝ) - d / ((n : ℝ) + 1) < (b : ℝ) by linarith [hδ_pos n])
          have hrs : ∀ n : ℕ, 0 ≤ (r n : ℝ) ∧ (r n : ℝ) < (s n : ℝ) ∧ (s n : ℝ) ≤ 1 :=
            fun n ↦ ⟨a.2.1.trans (hr n).1.le,
              by dsimp [d] at *; linarith [(hr n).2, (hs n).1, hδ_le n],
              (hs n).2.le.trans b.2.2⟩
          let rn : ℕ → Icc (0 : ℝ) 1 := fun n ↦
            ⟨(r n : ℝ), ⟨(hrs n).1, (hrs n).2.1.le.trans (hrs n).2.2⟩⟩
          let sn : ℕ → Icc (0 : ℝ) 1 := fun n ↦
            ⟨(s n : ℝ), ⟨(hrs n).1.trans (hrs n).2.1.le, (hrs n).2.2⟩⟩
          have hδ_lim : Tendsto (fun n : ℕ ↦ d / ((n : ℝ) + 1)) atTop (𝓝 0) := by
            simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply] using
              (tendsto_const_nhds (x := d)).mul
                ((tendsto_natCast_atTop_atTop.atTop_add
                  (tendsto_const_nhds (x := (1 : ℝ)))).inv_tendsto_atTop)
          have hr_lim : Tendsto rn atTop (𝓝 a) := by
            rw [tendsto_subtype_rng]
            exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
              (by simpa only [add_zero] using (tendsto_const_nhds (x := (a : ℝ))).add hδ_lim)
              (fun n ↦ (hr n).1.le) (fun n ↦ (hr n).2.le)
          have hs_lim : Tendsto sn atTop (𝓝 b) := by
            rw [tendsto_subtype_rng]
            exact tendsto_of_tendsto_of_tendsto_of_le_of_le
              (by simpa only [sub_zero] using (tendsto_const_nhds (x := (b : ℝ))).sub hδ_lim)
              tendsto_const_nhds (fun n ↦ (hs n).1.le) (fun n ↦ (hs n).2.le)
          exact le_of_tendsto_of_tendsto
            (w.lipschitzWith.continuous.continuousAt.tendsto.comp hs_lim)
            (w.lipschitzWith.continuous.continuousAt.tendsto.comp hr_lim)
            (Eventually.of_forall fun n ↦ (hrat (r n) (s n) (hrs n)).le)
      intro x y hxy
      have hlt_xy : (x : ℝ) < (y : ℝ) := hxy
      obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ :=
        exists_rat_btwn (show (x : ℝ) < ((x : ℝ) + (y : ℝ)) / 2 by linarith)
      obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ :=
        exists_rat_btwn (show ((x : ℝ) + (y : ℝ)) / 2 < (y : ℝ) by linarith)
      have hq12 : 0 ≤ (q₁ : ℝ) ∧ (q₁ : ℝ) < (q₂ : ℝ) ∧ (q₂ : ℝ) ≤ 1 :=
        ⟨x.2.1.trans hq₁_lo.le, hq₁_hi.trans hq₂_lo, hq₂_hi.le.trans y.2.2⟩
      have hx_le : x ≤ (⟨(q₁ : ℝ), ⟨hq12.1, hq12.2.1.le.trans hq12.2.2⟩⟩ : Icc (0 : ℝ) 1) :=
        hq₁_lo.le
      have hy_ge : (⟨(q₂ : ℝ), ⟨hq12.1.trans hq12.2.1.le, hq12.2.2⟩⟩ : Icc (0 : ℝ) 1) ≤ y :=
        hq₂_hi.le
      exact (hanti hy_ge).trans_lt ((hrat q₁ q₂ hq12).trans_le (hanti hx_le))
  rw [heq]
  exact MeasurableSet.iInter fun q ↦ (hS_open q).measurableSet

private lemma measurable_of_continuousOn_zero_outside {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Zero Y]
    {s : Set X} (hs : MeasurableSet s) {f : X → Y}
    (hf_cont : ContinuousOn f s) (hf_zero : ∀ x ∉ s, f x = 0) :
    Measurable f := by
  rw [BorelSpace.measurable_eq (α := Y)]
  refine measurable_generateFrom fun U (hU : IsOpen U) ↦ ?_
  obtain ⟨V, hV_open, hV_eq⟩ := continuousOn_iff'.mp hf_cont U hU
  have hdecomp : f ⁻¹' U = (V ∩ s) ∪ (sᶜ ∩ f ⁻¹' U) := by
    ext x; simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff]
    by_cases hx : x ∈ s
    · have hiff : f x ∈ U ↔ x ∈ V := by
        have h1 := Set.ext_iff.mp hV_eq x
        simp only [mem_inter_iff, mem_preimage, hx, and_true] at h1
        exact h1
      simp [hx, hiff]
    · simp [hx]
  rw [hdecomp]
  refine (hV_open.measurableSet.inter hs).union ?_
  by_cases h0 : (0 : Y) ∈ U
  · have hc : sᶜ ∩ f ⁻¹' U = sᶜ := by
      ext x; simp only [mem_inter_iff, mem_compl_iff, mem_preimage, and_iff_left_iff_imp]
      intro hx; rw [hf_zero x hx]; exact h0
    rw [hc]; exact hs.compl
  · have hc : sᶜ ∩ f ⁻¹' U = ∅ := by
      ext x; simp only [mem_inter_iff, mem_compl_iff, mem_preimage, mem_empty_iff_false, iff_false,
        not_and]
      intro hx; rw [hf_zero x hx]; exact h0
    rw [hc]; exact MeasurableSet.empty

/-- Existence of a global Kružkov traffic entropy solution `ρ` and a Filippov trajectory `z` on
`[t₀, T]` for `w ∈ TrafficLambdaSet` and bounded-variation upstream density `ρ₀ ∈ [m_ρ, 1]`. -/
theorem exists_kruzkov_and_trafficTrajOn {w : AnchoredLipUnit} (hw : w ∈ TrafficLambdaSet)
    {m_ρ : ℝ} (hm_ρ : 0 < m_ρ) {ρ₀ : ℝ → ℝ} (hρ₀_loc : LocallyIntegrable ρ₀ volume)
    (hρ₀_mem : ∀ᵐ x ∂volume, ρ₀ x ∈ Icc m_ρ 1) (htv₀ : TauCeti.totalVariationOn volume ⊤ ρ₀ < ⊤)
    {t₀ T : ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T) (x₀ : ℝ) :
    ∃ (z : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ),
      IsKruzkovEntropySolution1D (trafficFlux w.extFn) ρ₀ ρ ∧
      IsFilippovTrajectoryOn w.extFn ρ t₀ T x₀ z := by
  obtain ⟨hw_anti, hw1, -⟩ :=
    isTrafficSpeed_iff.mp (isTrafficSpeed_extFn_of_mem_trafficLambdaSet hw)
  have hw_clamp : w.extFn ∘ clampUnit = w.extFn := funext fun r ↦ by
    simp only [Function.comp_apply, AnchoredLipUnit.extFn_apply,
      clampUnit_eq_self (clampUnit_mem_Icc r)]
  have hf_lip : LipschitzWith ‖w‖₊ (trafficFlux w.extFn) := by
    simpa only [hw_clamp] using lipschitzWith_trafficFlux_comp_clampUnit
      hw_anti.antitoneOn hw1 w.lipschitzWith_extFn.lipschitzOnWith
  have hmlp : MemLp ρ₀ ∞ volume := by
    refine memLp_top_of_bound hρ₀_loc.aestronglyMeasurable 1 ?_
    filter_upwards [hρ₀_mem] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hm_ρ.le.trans hx.1)]; exact hx.2
  obtain ⟨ρ, hρ⟩ := kruzkov1D_exists_locLip hf_lip.locallyLipschitz hmlp
  obtain ⟨z, hz, -⟩ := exists_unique_trafficFilippovTrajectoryOn hw hm_ρ hρ₀_mem htv₀ hρ ht₀ ht₀T x₀
  exact ⟨z, ρ, hρ, hz⟩

/-- Canonical discrete-time Filippov trajectory observation map
`G : AnchoredLipUnit → EuclideanSpace ℝ (Fin J)` for unknown traffic speed `w ∈ TrafficLambdaSet`
(extended by `0` outside `TrafficLambdaSet`). -/
noncomputable def trafficFluxObs {J : ℕ} {m_ρ : ℝ} (hm_ρ : 0 < m_ρ) {ρ₀ : ℝ → ℝ}
    (hρ₀_loc : LocallyIntegrable ρ₀ volume) (hρ₀_mem : ∀ᵐ x ∂volume, ρ₀ x ∈ Icc m_ρ 1)
    (htv₀ : TauCeti.totalVariationOn volume ⊤ ρ₀ < ⊤) {t₀ T : ℝ} (ht₀ : 0 < t₀)
    (ht₀T : t₀ ≤ T) (x₀ : ℝ) (tObs : Fin J → ℝ) (w : AnchoredLipUnit) :
    EuclideanSpace ℝ (Fin J) := by
  classical
  exact if hw : w ∈ TrafficLambdaSet then
    WithLp.toLp 2 (fun j ↦
      Classical.choose (exists_kruzkov_and_trafficTrajOn hw hm_ρ hρ₀_loc hρ₀_mem htv₀ ht₀ ht₀T x₀)
        (tObs j))
  else 0

lemma trafficFluxObs_def {J : ℕ} {m_ρ : ℝ} (hm_ρ : 0 < m_ρ) {ρ₀ : ℝ → ℝ}
    (hρ₀_loc : LocallyIntegrable ρ₀ volume) (hρ₀_mem : ∀ᵐ x ∂volume, ρ₀ x ∈ Icc m_ρ 1)
    (htv₀ : TauCeti.totalVariationOn volume ⊤ ρ₀ < ⊤) {t₀ T : ℝ} (ht₀ : 0 < t₀)
    (ht₀T : t₀ ≤ T) (x₀ : ℝ) (tObs : Fin J → ℝ) :
    trafficFluxObs hm_ρ hρ₀_loc hρ₀_mem htv₀ ht₀ ht₀T x₀ tObs = fun w ↦ by
      classical
      exact if hw : w ∈ TrafficLambdaSet then
        WithLp.toLp 2 (fun j ↦
          Classical.choose
            (exists_kruzkov_and_trafficTrajOn hw hm_ρ hρ₀_loc hρ₀_mem htv₀ ht₀ ht₀T x₀) (tObs j))
      else 0 := by rfl

/-- Specification of `trafficFluxObs`: for every `w ∈ TrafficLambdaSet`, any Kružkov solution `ρ`,
and any Filippov trajectory `z` on `[t₀, T]` starting at `(t₀, x₀)`,
`trafficFluxObs ... w j = z (tObs j)` whenever `tObs j ∈ Icc t₀ T`. -/
theorem trafficFluxObs_eq_of_sol {J : ℕ} {m_ρ : ℝ} (hm_ρ : 0 < m_ρ) {ρ₀ : ℝ → ℝ}
    (hρ₀_loc : LocallyIntegrable ρ₀ volume) (hρ₀_mem : ∀ᵐ x ∂volume, ρ₀ x ∈ Icc m_ρ 1)
    (htv₀ : TauCeti.totalVariationOn volume ⊤ ρ₀ < ⊤) {t₀ T : ℝ} (ht₀ : 0 < t₀)
    (ht₀T : t₀ ≤ T) (x₀ : ℝ) {tObs : Fin J → ℝ} (htObs : ∀ j, tObs j ∈ Icc t₀ T)
    {w : AnchoredLipUnit} (hw : w ∈ TrafficLambdaSet) {ρ : ℝ → ℝ → ℝ}
    (hρ : IsKruzkovEntropySolution1D (trafficFlux w.extFn) ρ₀ ρ) {z : ℝ → ℝ}
    (hz : IsFilippovTrajectoryOn w.extFn ρ t₀ T x₀ z) (j : Fin J) :
    trafficFluxObs hm_ρ hρ₀_loc hρ₀_mem htv₀ ht₀ ht₀T x₀ tObs w j = z (tObs j) := by
  classical
  rw [trafficFluxObs_def]
  simp only [hw, ↓reduceDIte]
  set z₀ := Classical.choose
    (exists_kruzkov_and_trafficTrajOn hw hm_ρ hρ₀_loc hρ₀_mem htv₀ ht₀ ht₀T x₀)
  obtain ⟨ρ₁, hρ₁, hz₀⟩ := Classical.choose_spec
    (exists_kruzkov_and_trafficTrajOn hw hm_ρ hρ₀_loc hρ₀_mem htv₀ ht₀ ht₀T x₀)
  have hbd := traffic_trajectory_flux_lipschitz_stability hw hw
    (by rw [sub_self, norm_zero] : ‖w - w‖ ≤ 0) hm_ρ hρ₀_mem ENNReal.toReal_nonneg
    (ENNReal.ofReal_toReal htv₀.ne).ge hρ₁ hρ ht₀ ht₀T hz₀ hz (tObs j) (htObs j)
  rw [mul_zero] at hbd
  change z₀ (tObs j) = z (tObs j)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hbd)

/-- Global Lipschitz bound and Borel measurability of `trafficFluxObs` on `AnchoredLipUnit`. -/
theorem lipschitz_and_measurable_trafficFluxObs {J : ℕ} {m_ρ : ℝ} (hm_ρ : 0 < m_ρ)
    {ρ₀ : ℝ → ℝ} (hρ₀_loc : LocallyIntegrable ρ₀ volume)
    (hρ₀_mem : ∀ᵐ x ∂volume, ρ₀ x ∈ Icc m_ρ 1)
    (htv₀ : TauCeti.totalVariationOn volume ⊤ ρ₀ < ⊤) {t₀ T : ℝ} (ht₀ : 0 < t₀)
    (ht₀T : t₀ ≤ T) (x₀ : ℝ) {tObs : Fin J → ℝ} (htObs : ∀ j, tObs j ∈ Icc t₀ T) :
    let V : ℝ := (TauCeti.totalVariationOn volume ⊤ ρ₀).toReal
    let G := trafficFluxObs hm_ρ hρ₀_loc hρ₀_mem htv₀ ht₀ ht₀T x₀ tObs
    (∀ w₁ ∈ TrafficLambdaSet, ∀ w₂ ∈ TrafficLambdaSet,
      ‖G w₁ - G w₂‖ ≤ √(J : ℝ) * ((4 * T * V + (T - t₀)) / m_ρ) * ‖w₁ - w₂‖) ∧
    ContinuousOn G TrafficLambdaSet ∧
    Measurable G := by
  intro V G
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have htv_V : TauCeti.totalVariationOn volume ⊤ ρ₀ ≤ ENNReal.ofReal V :=
    (ENNReal.ofReal_toReal htv₀.ne).ge
  have hlip : ∀ w₁ ∈ TrafficLambdaSet, ∀ w₂ ∈ TrafficLambdaSet,
      ‖G w₁ - G w₂‖ ≤ √(J : ℝ) * ((4 * T * V + (T - t₀)) / m_ρ) * ‖w₁ - w₂‖ := by
    intro w₁ hw₁ w₂ hw₂
    obtain ⟨z₁, ρ₁, hρ₁, hz₁⟩ :=
      exists_kruzkov_and_trafficTrajOn hw₁ hm_ρ hρ₀_loc hρ₀_mem htv₀ ht₀ ht₀T x₀
    obtain ⟨z₂, ρ₂, hρ₂, hz₂⟩ :=
      exists_kruzkov_and_trafficTrajOn hw₂ hm_ρ hρ₀_loc hρ₀_mem htv₀ ht₀ ht₀T x₀
    have hdiff : G w₁ - G w₂ = WithLp.toLp 2 (fun j ↦ z₁ (tObs j) - z₂ (tObs j)) := by
      ext j
      change G w₁ j - G w₂ j = z₁ (tObs j) - z₂ (tObs j)
      rw [trafficFluxObs_eq_of_sol hm_ρ hρ₀_loc hρ₀_mem htv₀ ht₀ ht₀T x₀ htObs hw₁ hρ₁ hz₁ j,
        trafficFluxObs_eq_of_sol hm_ρ hρ₀_loc hρ₀_mem htv₀ ht₀ ht₀T x₀ htObs hw₂ hρ₂ hz₂ j]
    have hcoef_nn : 0 ≤ ((4 * T * V + (T - t₀)) / m_ρ) * ‖w₁ - w₂‖ :=
      mul_nonneg (div_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (ht₀.le.trans ht₀T)) hV) (sub_nonneg.mpr ht₀T)) hm_ρ.le) (norm_nonneg _)
    rw [hdiff]
    refine (norm_toLp_le_sqrt_card_mul hcoef_nn fun j ↦ ?_).trans_eq (by ring)
    exact traffic_trajectory_flux_lipschitz_stability hw₁ hw₂ le_rfl hm_ρ hρ₀_mem hV htv_V
      hρ₁ hρ₂ ht₀ ht₀T hz₁ hz₂ (tObs j) (htObs j)
  let K_lip : ℝ≥0 := ⟨√(J : ℝ) * ((4 * T * V + (T - t₀)) / m_ρ),
    mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (ht₀.le.trans ht₀T)) hV) (sub_nonneg.mpr ht₀T)) hm_ρ.le)⟩
  have hlipOn : LipschitzOnWith K_lip G TrafficLambdaSet :=
    LipschitzOnWith.of_dist_le_mul fun w₁ hw₁ w₂ hw₂ ↦ by
      dsimp only [K_lip]
      rw [dist_eq_norm, dist_eq_norm]
      exact hlip w₁ hw₁ w₂ hw₂
  have hmeas : Measurable G :=
    measurable_of_continuousOn_zero_outside measurableSet_trafficLambdaSet hlipOn.continuousOn
      fun w hw ↦ by
        classical
        change trafficFluxObs hm_ρ hρ₀_loc hρ₀_mem htv₀ ht₀ ht₀T x₀ tObs w = 0
        rw [trafficFluxObs_def]
        simp only [hw, ↓reduceDIte]
  exact ⟨hlip, hlipOn.continuousOn, hmeas⟩

/-- **Bayesian well-posedness for traffic velocity/flux recovery (`\label{t:fLwpBay}`)**:
for any probability prior `μ₀` on `AnchoredLipUnit` (in particular when `μ₀(TrafficLambdaSet) = 1`),
`γ ≠ 0`, and data `y ∈ ℝ^J`, the posterior `μ^y = gibbsPosterior μ₀ (gaussianMisfitPotential γ G y)`
has `0 < Z ≤ 1`, is a probability measure with `μ^y ≪ μ₀` and explicit exponential Radon–Nikodym
density, and is continuous in `paperHellingerDist` as `y_k → y`. -/
theorem bayesian_wellPosed_traffic_flux {J : ℕ} {μ₀ : Measure AnchoredLipUnit}
    [IsProbabilityMeasure μ₀] {γ : ℝ} (hγ : γ ≠ 0) {m_ρ : ℝ} (hm_ρ : 0 < m_ρ)
    {ρ₀ : ℝ → ℝ} (hρ₀_loc : LocallyIntegrable ρ₀ volume)
    (hρ₀_mem : ∀ᵐ x ∂volume, ρ₀ x ∈ Icc m_ρ 1)
    (htv₀ : TauCeti.totalVariationOn volume ⊤ ρ₀ < ⊤) {t₀ T : ℝ} (ht₀ : 0 < t₀)
    (ht₀T : t₀ ≤ T) (x₀ : ℝ) {tObs : Fin J → ℝ} (htObs : ∀ j, tObs j ∈ Icc t₀ T)
    (y : EuclideanSpace ℝ (Fin J)) {y_k : ℕ → EuclideanSpace ℝ (Fin J)}
    (hy : Tendsto y_k atTop (𝓝 y)) :
    let G := trafficFluxObs hm_ρ hρ₀_loc hρ₀_mem htv₀ ht₀ ht₀T x₀ tObs
    let μy := ProbabilityTheory.gibbsPosterior μ₀ (ProbabilityTheory.gaussianMisfitPotential γ G y)
    (0 < ProbabilityTheory.gibbsPartition μ₀ (ProbabilityTheory.gaussianMisfitPotential γ G y) ∧
        ProbabilityTheory.gibbsPartition μ₀ (ProbabilityTheory.gaussianMisfitPotential γ G y) ≤ 1) ∧
      IsProbabilityMeasure μy ∧
      μy ≪ μ₀ ∧
      (μy.rnDeriv μ₀ =ᵐ[μ₀]
        fun u ↦ ENNReal.ofReal
          ((ProbabilityTheory.gibbsPartition μ₀
              (ProbabilityTheory.gaussianMisfitPotential γ G y))⁻¹ *
            Real.exp (-ProbabilityTheory.gaussianMisfitPotential γ G y u))) ∧
      Tendsto (fun k ↦ paperHellingerDist μy
        (ProbabilityTheory.gibbsPosterior μ₀
          (ProbabilityTheory.gaussianMisfitPotential γ G (y_k k)))) atTop (𝓝 0) := by
  intro G μy
  have hG_meas :=
    (lipschitz_and_measurable_trafficFluxObs hm_ρ hρ₀_loc hρ₀_mem htv₀ ht₀ ht₀T x₀ htObs).2.2
  have hΓ : ((γ ^ 2) • (1 : Matrix (Fin J) (Fin J) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_ne_zero hγ)
  have hcov : ∀ y', covMisfitPotential ((γ ^ 2) • (1 : Matrix (Fin J) (Fin J) ℝ)) G y' =
      ProbabilityTheory.gaussianMisfitPotential γ G y' := fun y' ↦ funext
    (covMisfitPotential_smul_one_eq_gaussianMisfitPotential hγ G y')
  obtain ⟨⟨hZ_pos, hZ_le⟩, hprob, hhell⟩ :=
    hellinger_tendsto_covMisfitPotential (μ₀ := μ₀) hΓ hG_meas.aemeasurable y hy
  rw [hcov y] at hZ_pos hZ_le hprob
  have hhell' : Tendsto (fun k ↦ paperHellingerDist μy
      (ProbabilityTheory.gibbsPosterior μ₀
        (ProbabilityTheory.gaussianMisfitPotential γ G (y_k k)))) atTop (𝓝 0) := by
    simpa only [μy, G, hcov] using hhell
  have hq : Continuous (fun z : EuclideanSpace ℝ (Fin J) ↦ ‖y - z‖ ^ 2 / (2 * γ ^ 2)) :=
    ((continuous_norm.comp (continuous_const.sub continuous_id)).pow 2).div_const _
  have hΦ_meas : AEMeasurable (ProbabilityTheory.gaussianMisfitPotential γ G y) μ₀ := by
    simpa only [ProbabilityTheory.gaussianMisfitPotential_def, Function.comp_def] using
      hq.measurable.comp_aemeasurable hG_meas.aemeasurable
  have hΦ_int : Integrable (fun u ↦ Real.exp (-ProbabilityTheory.gaussianMisfitPotential γ G y u))
      μ₀ := by
    refine (integrable_const (1 : ℝ)).mono'
      ((Real.continuous_exp.comp continuous_neg).measurable.comp_aemeasurable
        hΦ_meas).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    exact ProbabilityTheory.gaussianMisfitPotential_nonneg γ G y u
  obtain ⟨-, -, hac, hrn⟩ := bayes_gibbsPosterior_rnDeriv hΦ_meas hΦ_int
  exact ⟨⟨hZ_pos, hZ_le⟩, hprob, hac, hrn, hhell'⟩

/-- **Posterior Hellinger convergence rate for traffic velocity/flux recovery
(`\label{thm:p_rate_flux}`)**: when `u` and `u_N n u` belong to `TrafficLambdaSet` and satisfy
`‖u_N n u - u‖ ≤ ψ n` `μ₀`-a.e. with `ψ n → 0`, the approximate posteriors converge at rate
$O(\psi(n))$ (and hence $O(\sqrt{\psi(n)})$ as stated in `(1429)`). -/
theorem bayesian_posterior_rate_traffic_flux {J : ℕ} {μ₀ : Measure AnchoredLipUnit}
    [IsProbabilityMeasure μ₀] {γ : ℝ} (hγ : γ ≠ 0) {m_ρ : ℝ} (hm_ρ : 0 < m_ρ)
    {ρ₀ : ℝ → ℝ} (hρ₀_loc : LocallyIntegrable ρ₀ volume)
    (hρ₀_mem : ∀ᵐ x ∂volume, ρ₀ x ∈ Icc m_ρ 1)
    (htv₀ : TauCeti.totalVariationOn volume ⊤ ρ₀ < ⊤) {t₀ T : ℝ} (ht₀ : 0 < t₀)
    (ht₀T : t₀ ≤ T) (x₀ : ℝ) {tObs : Fin J → ℝ} (htObs : ∀ j, tObs j ∈ Icc t₀ T)
    (y : EuclideanSpace ℝ (Fin J)) {u_N : ℕ → AnchoredLipUnit → AnchoredLipUnit}
    (huN_meas : ∀ n, AEMeasurable (u_N n) μ₀) {ψ : ℕ → ℝ} (hψ_nn : ∀ n, 0 ≤ ψ n)
    (hψ : Tendsto ψ atTop (𝓝 0))
    (happrox : ∀ n, ∀ᵐ u ∂μ₀, u ∈ TrafficLambdaSet ∧ u_N n u ∈ TrafficLambdaSet ∧
      ‖u_N n u - u‖ ≤ ψ n) :
    let G := trafficFluxObs hm_ρ hρ₀_loc hρ₀_mem htv₀ ht₀ ht₀T x₀ tObs
    let G_N : ℕ → AnchoredLipUnit → EuclideanSpace ℝ (Fin J) := fun n u ↦ G (u_N n u)
    ∃ C > 0,
      (∀ n, paperHellingerDist
        (ProbabilityTheory.gibbsPosterior μ₀
          (ProbabilityTheory.gaussianMisfitPotential γ (G_N n) y))
        (ProbabilityTheory.gibbsPosterior μ₀
          (ProbabilityTheory.gaussianMisfitPotential γ G y)) ≤ C * ψ n) ∧
      (∀ᶠ n in atTop, paperHellingerDist
        (ProbabilityTheory.gibbsPosterior μ₀
          (ProbabilityTheory.gaussianMisfitPotential γ (G_N n) y))
        (ProbabilityTheory.gibbsPosterior μ₀
          (ProbabilityTheory.gaussianMisfitPotential γ G y)) ≤ C * √(ψ n)) := by
  intro G G_N
  obtain ⟨hlip, _, hG_meas⟩ :=
    lipschitz_and_measurable_trafficFluxObs hm_ρ hρ₀_loc hρ₀_mem htv₀ ht₀ ht₀T x₀ htObs
  let V : ℝ := (TauCeti.totalVariationOn volume ⊤ ρ₀).toReal
  let K_const : ℝ := √(J : ℝ) * ((4 * T * V + (T - t₀)) / m_ρ)
  have hK_nn : 0 ≤ K_const :=
    mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (ht₀.le.trans ht₀T)) ENNReal.toReal_nonneg) (sub_nonneg.mpr ht₀T)) hm_ρ.le)
  refine hellinger_rate_gaussianMisfit_of_l2_bound hγ y hG_meas.aemeasurable
    (fun n ↦ hG_meas.comp_aemeasurable (huN_meas n))
    (W := fun _ ↦ K_const) (ae_of_all _ fun _ ↦ hK_nn) (integrable_const _) hψ_nn hψ fun n ↦ ?_
  filter_upwards [happrox n] with u ⟨hu, huN, hnorm⟩
  rw [norm_sub_rev] at hnorm
  exact (hlip u hu (u_N n u) huN).trans (mul_le_mul_of_nonneg_left hnorm hK_nn)

end TrafficFluxBIP

end Papers.arxiv_2307_14536
