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

public import Papers.arxiv_2308_08422.Smoothing
public import Papers.arxiv_2308_08422.StochasticRates

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Batch Ball-Smoothed Stochastic Finite-Difference Gradient Descent

Formalization of Theorem 2 (`eqn13`, `eqn15`) of Vladimir Norkin, Alois Pichler, and Anton
Kozyriev, "Constrained Global Optimization by Smoothing" (`arXiv:2308.08422`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Batch spherical two-point estimator** (`batchBallGradEstimator`, `eqn15`): unbiasedness for
   `n⁻¹ • ∇F_h(x)` (`batchBallGradEstimator_integral`) and second-moment variance reduction
   `≤ 2 * (9 * L^2 / (K * n) + L^2 / n^2 * (1 - 1 / K)) ≤ 2 * L^2 / (K * n) * (9 + K / n)`
   (`batchBallGradEstimator_secondMoment_le`, `batchBallGradEstimator_secondMoment_le_simplified`).
2. **Projected batch ball-smoothed SGD trajectory** (`ballSGDSequence`, `eqn13`): feasibility in
   `X` (`ballSGDSequence_mem`) and telescoping descent bound (`ballSGDSequence_telescope_le`).
3. **Convergence rates (Theorem 2, Parts 1–3)**:
   - Constant step size & constant smoothing (`ballSGD_constant_step_rate`).
   - Diminishing step sizes & constant smoothing (`ballSGD_diminishing_step_rate`).
   - Diminishing step sizes & diminishing smoothing `h_t = L * ρ_t / K`
     (`ballSGD_diminishing_step_smoothing_rate`).
4. **Non-vacuity witness** (`ballSGD_nonvacuity_witness`): concrete instantiation on
   `EuclideanSpace ℝ (Fin 1)` with `X = Metric.closedBall 0 1` and `F x = |x 0|`.
-/

public section

namespace Papers.arxiv_2308_08422

open Filter MeasureTheory Metric Module ProbabilityTheory Set Finset TauCeti.Probability
open scoped NNReal Topology InnerProductSpace

/-! ### Batch spherical two-point gradient estimator (`eqn15`) -/

section BatchEstimator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Batch spherical two-point finite-difference gradient estimator (`eqn15`):
`η = K⁻¹ • ∑ k : Fin K, ((1 / (2 * h)) * (F (x + h • v_k) - F (x - h • v_k))) • v_k`. -/
noncomputable def batchBallGradEstimator (F : E → ℝ) (h : ℝ) (K : ℕ) (x : E)
    (v : Fin K → sphere (0 : E) 1) : E :=
  (K : ℝ)⁻¹ • ∑ k : Fin K,
    ((1 / (2 * h)) * (F (x + h • (v k : E)) - F (x - h • (v k : E)))) • (v k : E)

/-- Definitional unfolding of `batchBallGradEstimator`. -/
theorem batchBallGradEstimator_def (F : E → ℝ) (h : ℝ) (K : ℕ) :
    batchBallGradEstimator F h K = fun x v ↦
      (K : ℝ)⁻¹ • ∑ k : Fin K,
        ((1 / (2 * h)) * (F (x + h • (v k : E)) - F (x - h • (v k : E)))) • (v k : E) := by
  funext x v; rw [batchBallGradEstimator]

/-- Pointwise evaluation of `batchBallGradEstimator`. -/
@[simp] theorem batchBallGradEstimator_apply (F : E → ℝ) (h : ℝ) (K : ℕ) (x : E)
    (v : Fin K → sphere (0 : E) 1) :
    batchBallGradEstimator F h K x v =
      (K : ℝ)⁻¹ • ∑ k : Fin K,
        ((1 / (2 * h)) * (F (x + h • (v k : E)) - F (x - h • (v k : E)))) • (v k : E) := by
  rw [batchBallGradEstimator]

private noncomputable def singleBallDirEst (F : E → ℝ) (h : ℝ) (x u : E) : E :=
  ((1 / (2 * h)) * (F (x + h • u) - F (x - h • u))) • u

private lemma singleBallDirEst_eq_inv_dim_smul_twoPointEstimator (h1 : 1 ≤ finrank ℝ E)
    (F : E → ℝ) (h : ℝ) (x u : E) :
    singleBallDirEst F h x u =
      (finrank ℝ E : ℝ)⁻¹ • NonsmoothOptimization.twoPointEstimator F h x u := by
  have hn : (finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [singleBallDirEst, NonsmoothOptimization.twoPointEstimator_def, smul_smul, smul_smul]
  congr 1; field_simp [hn]

private lemma continuous_singleBallDirEst {F : E → ℝ} (hF : Continuous F) (h : ℝ) :
    Continuous (fun p : E × sphere (0 : E) 1 ↦ singleBallDirEst F h p.1 (p.2 : E)) := by
  have hplus : Continuous (fun p : E × sphere (0 : E) 1 ↦ p.1 + h • (p.2 : E)) :=
    continuous_fst.add (continuous_const.smul (continuous_subtype_val.comp continuous_snd))
  have hminus : Continuous (fun p : E × sphere (0 : E) 1 ↦ p.1 - h • (p.2 : E)) :=
    continuous_fst.sub (continuous_const.smul (continuous_subtype_val.comp continuous_snd))
  exact (continuous_const.mul ((hF.comp hplus).sub (hF.comp hminus))).smul
    (continuous_subtype_val.comp continuous_snd)

/-- Joint continuity of `(x, v) ↦ batchBallGradEstimator F h K x v` for continuous `F`. -/
theorem continuous_batchBallGradEstimator {F : E → ℝ} (hF : Continuous F) (h : ℝ) (K : ℕ) :
    Continuous (Function.uncurry (batchBallGradEstimator F h K)) := by
  rw [show Function.uncurry (batchBallGradEstimator F h K) =
      fun p : E × (Fin K → sphere (0 : E) 1) ↦
        (K : ℝ)⁻¹ • ∑ k : Fin K, singleBallDirEst F h p.1 (p.2 k : E) from
    funext fun p ↦ batchBallGradEstimator_apply F h K p.1 p.2]
  have hsum : Continuous (fun p : E × (Fin K → sphere (0 : E) 1) ↦
      ∑ k : Fin K, singleBallDirEst F h p.1 (p.2 k : E)) := by
    induction (Finset.univ : Finset (Fin K)) using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert k s hk ih =>
        simp only [Finset.sum_insert hk]
        exact ((continuous_singleBallDirEst hF h).comp
          (continuous_fst.prodMk ((continuous_apply k).comp continuous_snd))).add ih
  exact (continuous_const_smul (K : ℝ)⁻¹).comp hsum

/-- Joint measurability of `(x, v) ↦ batchBallGradEstimator F h K x v` for continuous `F`. -/
theorem measurable_batchBallGradEstimator [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {F : E → ℝ} (hF : Continuous F) (h : ℝ) (K : ℕ) :
    Measurable (Function.uncurry (batchBallGradEstimator F h K)) :=
  (continuous_batchBallGradEstimator hF h K).measurable

section Moments
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma integrable_singleBallDirEst {F : E → ℝ} (hF : Continuous F) (h : ℝ) (x : E) :
    Integrable (fun u : sphere (0 : E) 1 ↦ singleBallDirEst F h x (u : E))
      (uniformSphereMeasure E) :=
  ((continuous_singleBallDirEst hF h).comp
    (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma memLp_two_singleBallDirEst {F : E → ℝ} (hF : Continuous F) (h : ℝ) (x : E) :
    MemLp (fun u : sphere (0 : E) 1 ↦ singleBallDirEst F h x (u : E)) 2
      (uniformSphereMeasure E) := by
  have hcont : Continuous (fun u : sphere (0 : E) 1 ↦ singleBallDirEst F h x (u : E)) :=
    (continuous_singleBallDirEst hF h).comp (continuous_const.prodMk continuous_id)
  obtain ⟨C, hC⟩ := (isCompact_iff_isCompact_univ.1
    (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn hcont.continuousOn
  exact MemLp.of_bound hcont.aestronglyMeasurable C (Eventually.of_forall fun u ↦ hC u trivial)

/-- Integrability of `batchBallGradEstimator F h K x` under `uniformSphereBatchMeasure E K`. -/
theorem integrable_batchBallGradEstimator (h1 : 1 ≤ finrank ℝ E) {F : E → ℝ} (hF : Continuous F)
    (h : ℝ) (K : ℕ) (x : E) :
    Integrable (batchBallGradEstimator F h K x)
      (NonsmoothOptimization.uniformSphereBatchMeasure E K) := by
  have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  exact ((continuous_batchBallGradEstimator hF h K).comp
    (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Square-norm integrability of `batchBallGradEstimator F h K x`. -/
theorem integrable_norm_batchBallGradEstimator_sq (h1 : 1 ≤ finrank ℝ E) {F : E → ℝ}
    (hF : Continuous F) (h : ℝ) (K : ℕ) (x : E) :
    Integrable (fun v ↦ ‖batchBallGradEstimator F h K x v‖ ^ 2)
      (NonsmoothOptimization.uniformSphereBatchMeasure E K) := by
  have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  exact (((continuous_batchBallGradEstimator hF h K).comp
    (continuous_const.prodMk continuous_id)).norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- **Unbiasedness of the batch spherical estimator**: for `1 ≤ K` and `1 ≤ finrank ℝ E`,
`𝔼[batchBallGradEstimator F h K x] = n⁻¹ • ∇F_h(x)`. -/
theorem batchBallGradEstimator_integral (h1 : 1 ≤ finrank ℝ E) {K : ℕ} (hK : 1 ≤ K)
    {F : E → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) {h : ℝ} (hh : 0 < h) (x : E) :
    ∫ v, batchBallGradEstimator F h K x v
        ∂(NonsmoothOptimization.uniformSphereBatchMeasure E K) =
      (finrank ℝ E : ℝ)⁻¹ • gradient (NonsmoothOptimization.ballSmoothedFun h F) x := by
  have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  simp_rw [batchBallGradEstimator_apply]
  refine (NonsmoothOptimization.integral_empiricalAvg_uniformSphereBatchMeasure E (by omega : 0 < K)
    (integrable_singleBallDirEst hF.continuous h x)).trans ?_
  simp_rw [singleBallDirEst_eq_inv_dim_smul_twoPointEstimator h1 F h x]
  rw [integral_smul, NonsmoothOptimization.gradient_ballSmoothedFun h1 hF hh x]

private lemma norm_gradient_ballSmoothedFun_le (h1 : 1 ≤ finrank ℝ E) {F : E → ℝ} {L : ℝ≥0}
    (hF : LipschitzWith L F) {h : ℝ} (hh : 0 < h) (x : E) :
    ‖gradient (NonsmoothOptimization.ballSmoothedFun h F) x‖ ≤ (L : ℝ) := by
  have hgrad := NonsmoothOptimization.hasGradientAt_ballSmoothedFun h1 hF hh x
  rw [← NonsmoothOptimization.gradient_ballSmoothedFun h1 hF hh x] at hgrad
  have hfderiv : fderiv ℝ (NonsmoothOptimization.ballSmoothedFun h F) x =
      InnerProductSpace.toDual ℝ E (gradient (NonsmoothOptimization.ballSmoothedFun h F) x) :=
    hgrad.hasFDerivAt.fderiv
  rw [← (InnerProductSpace.toDual ℝ E).norm_map, ← hfderiv]
  exact norm_fderiv_le_of_lipschitz ℝ (NonsmoothOptimization.lipschitzWith_ballSmoothedFun hF h)

/-- **Second-moment bound for the batch spherical estimator** (`paper.tex:276`, `C = 9`):
`𝔼‖η‖^2 ≤ 2 * (9 * L^2 / (K * n) + L^2 / n^2 * (1 - 1 / K))`. -/
theorem batchBallGradEstimator_secondMoment_le (h1 : 1 ≤ finrank ℝ E) {K : ℕ} (hK : 1 ≤ K)
    {F : E → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) {h : ℝ} (hh : 0 < h) (x : E) :
    ∫ v, ‖batchBallGradEstimator F h K x v‖ ^ 2
        ∂(NonsmoothOptimization.uniformSphereBatchMeasure E K) ≤
      2 * (9 * (L : ℝ) ^ 2 / ((K : ℝ) * (finrank ℝ E : ℝ)) +
        (L : ℝ) ^ 2 / (finrank ℝ E : ℝ) ^ 2 * (1 - 1 / (K : ℝ))) := by
  have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  set n : ℝ := (finrank ℝ E : ℝ)
  set k : ℝ := (K : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 (by omega)
  have hk : 1 ≤ k := Nat.one_le_cast.2 hK
  have hk_pos : 0 < k := by linarith
  let ξ : sphere (0 : E) 1 → E := fun u ↦ singleBallDirEst F h x (u : E)
  have hξ_lp := memLp_two_singleBallDirEst hF.continuous h x
  have hdecomp := NonsmoothOptimization.integral_norm_empiricalAvg_sq_uniformSphereBatchMeasure
    E (by omega : 0 < K) hξ_lp
  have hvar := NonsmoothOptimization.integral_norm_sub_mean_sq_eq hξ_lp
  have hmean_eq : ∫ u, ξ u ∂(uniformSphereMeasure E) =
      n⁻¹ • gradient (NonsmoothOptimization.ballSmoothedFun h F) x := by
    simp_rw [ξ, singleBallDirEst_eq_inv_dim_smul_twoPointEstimator h1 F h x]
    rw [integral_smul, NonsmoothOptimization.gradient_ballSmoothedFun h1 hF hh x]
  have hmean_sq : ‖∫ u, ξ u ∂(uniformSphereMeasure E)‖ ^ 2 ≤ (L : ℝ) ^ 2 / n ^ 2 := by
    rw [hmean_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn.le), mul_pow, inv_pow,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_gradient_ballSmoothedFun_le h1 hF hh x) 2)
      (by positivity)
  have hshamir : ∫ u, ‖ξ u‖ ^ 2 ∂(uniformSphereMeasure E) ≤ 9 * (L : ℝ) ^ 2 / n :=
    shamir_inequality h1 hF hh x
  have h1k : 0 ≤ 1 - k⁻¹ := by
    rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hk
  have hcomb : ∫ v, ‖batchBallGradEstimator F h K x v‖ ^ 2
        ∂(NonsmoothOptimization.uniformSphereBatchMeasure E K) ≤
      9 * (L : ℝ) ^ 2 / (k * n) + (L : ℝ) ^ 2 / n ^ 2 * (1 - 1 / k) := by
    have h1 : ∫ v, ‖batchBallGradEstimator F h K x v‖ ^ 2
          ∂(NonsmoothOptimization.uniformSphereBatchMeasure E K) =
        k⁻¹ * ∫ u, ‖ξ u‖ ^ 2 ∂(uniformSphereMeasure E) +
          (1 - k⁻¹) * ‖∫ u, ξ u ∂(uniformSphereMeasure E)‖ ^ 2 := by
      have h_eq : (fun v : Fin K → sphere (0 : E) 1 ↦ ‖batchBallGradEstimator F h K x v‖ ^ 2) =
          fun v ↦ ‖(K : ℝ)⁻¹ • ∑ q : Fin K, singleBallDirEst F h x (v q : E)‖ ^ 2 := rfl
      rw [h_eq, hdecomp, hvar]; ring
    rw [h1]
    have ht1 : k⁻¹ * ∫ u, ‖ξ u‖ ^ 2 ∂(uniformSphereMeasure E) ≤ 9 * (L : ℝ) ^ 2 / (k * n) := by
      calc k⁻¹ * ∫ u, ‖ξ u‖ ^ 2 ∂(uniformSphereMeasure E)
          ≤ k⁻¹ * (9 * (L : ℝ) ^ 2 / n) :=
            mul_le_mul_of_nonneg_left hshamir (inv_nonneg.2 hk_pos.le)
        _ = 9 * (L : ℝ) ^ 2 / (k * n) := by ring
    have ht2 : (1 - k⁻¹) * ‖∫ u, ξ u ∂(uniformSphereMeasure E)‖ ^ 2 ≤
        (L : ℝ) ^ 2 / n ^ 2 * (1 - 1 / k) := by
      rw [one_div, mul_comm ((L : ℝ) ^ 2 / n ^ 2)]
      exact mul_le_mul_of_nonneg_left hmean_sq h1k
    linarith
  have hnonneg : 0 ≤ 9 * (L : ℝ) ^ 2 / (k * n) + (L : ℝ) ^ 2 / n ^ 2 * (1 - 1 / k) := by
    have : 0 ≤ 1 - 1 / k := by rwa [one_div]
    positivity
  linarith

/-- Simplified second-moment bound `𝔼‖η‖^2 ≤ 2 * L^2 / (K * n) * (9 + K / n)` (`paper.tex:285`). -/
theorem batchBallGradEstimator_secondMoment_le_simplified (h1 : 1 ≤ finrank ℝ E) {K : ℕ}
    (hK : 1 ≤ K) {F : E → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) {h : ℝ} (hh : 0 < h) (x : E) :
    ∫ v, ‖batchBallGradEstimator F h K x v‖ ^ 2
        ∂(NonsmoothOptimization.uniformSphereBatchMeasure E K) ≤
      2 * (L : ℝ) ^ 2 / ((K : ℝ) * (finrank ℝ E : ℝ)) * (9 + (K : ℝ) / (finrank ℝ E : ℝ)) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set k : ℝ := (K : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 (by omega)
  have hk : 0 < k := Nat.cast_pos.2 (by omega)
  refine (batchBallGradEstimator_secondMoment_le h1 hK hF hh x).trans ?_
  have hid : 2 * (9 * (L : ℝ) ^ 2 / (k * n) + (L : ℝ) ^ 2 / n ^ 2 * (1 - 1 / k)) =
      2 * (L : ℝ) ^ 2 / (k * n) * (9 + k / n) - 2 * (L : ℝ) ^ 2 / (k * n ^ 2) := by
    field_simp [hn.ne', hk.ne']; ring
  rw [hid]; linarith [show 0 ≤ 2 * (L : ℝ) ^ 2 / (k * n ^ 2) by positivity]

end Moments
end BatchEstimator

/-! ### Ball-smoothed convexity gradient bound and projected SGD trajectory (`eqn13`) -/

section Helpers

private lemma convexOn_subset_univ {E : Type*} [AddCommMonoid E] [Module ℝ E] {X : Set E}
    (hX : Convex ℝ X) {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) : ConvexOn ℝ X g :=
  ⟨hX, fun x _ y _ _ _ ha hb hab ↦ hg.2 (mem_univ x) (mem_univ y) ha hb hab⟩

private lemma norm_sub_sq_le_diam_sq {E : Type*} [SeminormedAddCommGroup E] {X : Set E}
    (hcompact : IsCompact X) {xStar x₁ : E} (hxStar : xStar ∈ X) (hx₁ : x₁ ∈ X) {D : ℝ}
    (hdiam : Metric.diam X ≤ D) : ‖xStar - x₁‖ ^ 2 ≤ D ^ 2 := by
  have hdist : ‖xStar - x₁‖ ≤ D := by
    rw [← dist_eq_norm]
    exact (Metric.dist_le_diam_of_mem hcompact.isBounded hxStar hx₁).trans hdiam
  exact pow_le_pow_left₀ (norm_nonneg _) hdist 2

private lemma convexOn_ballSmoothedFun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {F : E → ℝ}
    (hF_cont : Continuous F) (hF_conv : ConvexOn ℝ Set.univ F) (h : ℝ) :
    ConvexOn ℝ Set.univ (NonsmoothOptimization.ballSmoothedFun h F) := by
  have h0 : ConvexOn ℝ Set.univ (fun z ↦ F z + (0 / 2) * ‖z‖ ^ 2) := by
    simpa using hF_conv
  simpa using NonsmoothOptimization.convexOn_ballSmoothedFun_add_half_norm_sq hF_cont h0 h

end Helpers

section TrajectoryAndTelescoping
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Projected batch ball-smoothed stochastic gradient descent sequence (`eqn13`):
`x_{t+1} = π_X (x_t - ρ_t • batchBallGradEstimator F (h t) K x_t (ω t))`, starting at `x₁`. -/
noncomputable def ballSGDSequence (F : E → ℝ) (X : Set E) (x₁ : E) (ρ h : ℕ → ℝ) (K : ℕ) :
    ℕ → (ℕ → Fin K → sphere (0 : E) 1) → E :=
  projSGDIterate X x₁ ρ (fun t x v ↦ batchBallGradEstimator F (h t) K x v)

/-- Definitional unfolding of `ballSGDSequence`. -/
theorem ballSGDSequence_def (F : E → ℝ) (X : Set E) (x₁ : E) (ρ h : ℕ → ℝ) (K : ℕ) :
    ballSGDSequence F X x₁ ρ h K =
      projSGDIterate X x₁ ρ (fun t x v ↦ batchBallGradEstimator F (h t) K x v) := by
  rw [ballSGDSequence]

/-- Initial iterate `ballSGDSequence F X x₁ ρ h K 0 ω = x₁`. -/
@[simp] theorem ballSGDSequence_zero (F : E → ℝ) (X : Set E) (x₁ : E) (ρ h : ℕ → ℝ) (K : ℕ)
    (ω : ℕ → Fin K → sphere (0 : E) 1) :
    ballSGDSequence F X x₁ ρ h K 0 ω = x₁ := by
  rw [ballSGDSequence_def, projSGDIterate_zero]

/-- Recursive step evaluation of `ballSGDSequence`. -/
@[simp] theorem ballSGDSequence_succ (F : E → ℝ) (X : Set E) (x₁ : E) (ρ h : ℕ → ℝ) (K : ℕ)
    (t : ℕ) (ω : ℕ → Fin K → sphere (0 : E) 1) :
    ballSGDSequence F X x₁ ρ h K (t + 1) ω =
      Optimization.metricProj X (ballSGDSequence F X x₁ ρ h K t ω -
        ρ t • batchBallGradEstimator F (h t) K (ballSGDSequence F X x₁ ρ h K t ω) (ω t)) := by
  rw [ballSGDSequence_def, projSGDIterate_succ]

/-- Every iterate of `ballSGDSequence` stays in `X` when `x₁ ∈ X` and `X` is closed and convex. -/
theorem ballSGDSequence_mem (F : E → ℝ) {X : Set E} {x₁ : E} (hx₁ : x₁ ∈ X)
    (hclosed : IsClosed X) (hconv : Convex ℝ X) (ρ h : ℕ → ℝ) (K t : ℕ)
    (ω : ℕ → Fin K → sphere (0 : E) 1) :
    ballSGDSequence F X x₁ ρ h K t ω ∈ X := by
  rw [ballSGDSequence_def]
  exact projSGDIterate_mem hx₁ hclosed hconv ρ _ t ω

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma inner_gradient_ballSmoothedFun_sub_le {F : E → ℝ} {L : ℝ≥0}
    (hF : LipschitzWith L F) (hF_conv : ConvexOn ℝ Set.univ F) (h1 : 1 ≤ finrank ℝ E)
    {h : ℝ} (hh : 0 < h) (z xStar : E) :
    ⟪gradient (NonsmoothOptimization.ballSmoothedFun h F) z, xStar - z⟫_ℝ ≤
      NonsmoothOptimization.ballSmoothedFun h F xStar -
        NonsmoothOptimization.ballSmoothedFun h F z := by
  set g := NonsmoothOptimization.ballSmoothedFun h F
  have hconv := convexOn_ballSmoothedFun hF.continuous hF_conv h
  have hgrad := NonsmoothOptimization.hasGradientAt_ballSmoothedFun h1 hF hh z
  rw [← NonsmoothOptimization.gradient_ballSmoothedFun h1 hF hh z] at hgrad
  have hline : HasDerivAt (fun t : ℝ ↦ z + t • (xStar - z)) (xStar - z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (xStar - z)).const_add z
  have hderiv : HasDerivAt (fun t : ℝ ↦ g (z + t • (xStar - z)))
      ⟪gradient g z, xStar - z⟫_ℝ 0 := by
    have hf : HasFDerivAt g (InnerProductSpace.toDual ℝ E (gradient g z))
        (z + (0 : ℝ) • (xStar - z)) := by simpa using hgrad.hasFDerivAt
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hf.comp_hasDerivAt 0 hline
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (g (z + t • (xStar - z)) - g z))
      (𝓝[>] 0) (𝓝 ⟪gradient g z, xStar - z⟫_ℝ) := by
    simpa [slope_def_field, div_eq_inv_mul] using hderiv.tendsto_slope_zero_right
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (g (z + t • (xStar - z)) - g z) ≤ g xStar - g z := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hc := hconv.2 (mem_univ z) (mem_univ xStar) (sub_nonneg.2 ht.2.le) ht.1.le (by ring)
    rw [show (1 - t) • z + t • xStar = z + t • (xStar - z) by module] at hc
    simp only [smul_eq_mul] at hc; rw [inv_mul_le_iff₀ ht.1]; linarith
  linarith [le_of_tendsto htend hle]

private lemma integrable_comp_ballSGDSequence (h1 : 1 ≤ finrank ℝ E) {X : Set E}
    (hcompact : IsCompact X) (hconv : Convex ℝ X) {x₁ : E} (hx₁ : x₁ ∈ X)
    {F : E → ℝ} (hF : Continuous F) (ρ h : ℕ → ℝ) (K : ℕ) {g : E → ℝ} (hg : Continuous g)
    (t : ℕ) :
    Integrable (fun ω ↦ g (ballSGDSequence F X x₁ ρ h K t ω))
      (iidSeqMeasure (NonsmoothOptimization.uniformSphereBatchMeasure E K)) := by
  have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hg.continuousOn
  have hmeas : Measurable (ballSGDSequence F X x₁ ρ h K t) := by
    rw [ballSGDSequence_def]
    exact measurable_projSGDIterate X x₁ ρ _ t fun τ _ ↦
      measurable_batchBallGradEstimator hF (h τ) K
  refine Integrable.of_bound (hg.measurable.comp hmeas).aestronglyMeasurable M
    (Eventually.of_forall fun ω ↦ ?_)
  exact hM _ (ballSGDSequence_mem F hx₁ hcompact.isClosed hconv ρ h K t ω)

/-- **Telescoping convergence bound for `ballSGDSequence`** (`paper.tex:288`, `C = 9`):
for `x₁, xStar ∈ X` with `X` compact convex and `Metric.diam X ≤ D`,
`2 * ∑ t < T, ρ t * (𝔼[F_{h_t}(x_t)] - F_{h_t}(x^*)) ≤`
`n * D^2 + (2 * L^2 / K) * (9 + K / n) * ∑ t < T, ρ_t^2`. -/
theorem ballSGDSequence_telescope_le (h1 : 1 ≤ finrank ℝ E) {K : ℕ} (hK : 1 ≤ K)
    {X : Set E} (hcompact : IsCompact X) (hconv : Convex ℝ X) {x₁ xStar : E}
    (hx₁ : x₁ ∈ X) (hxStar : xStar ∈ X) {D : ℝ} (hdiam : Metric.diam X ≤ D)
    {F : E → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) (hF_conv : ConvexOn ℝ Set.univ F)
    (ρ h : ℕ → ℝ) {T : ℕ} (hρ : ∀ t < T, 0 ≤ ρ t) (hh : ∀ t < T, 0 < h t) :
    2 * ∑ t ∈ range T, ρ t *
        (∫ ω, NonsmoothOptimization.ballSmoothedFun (h t) F
          (ballSGDSequence F X x₁ ρ h K t ω)
          ∂(iidSeqMeasure (NonsmoothOptimization.uniformSphereBatchMeasure E K)) -
          NonsmoothOptimization.ballSmoothedFun (h t) F xStar) ≤
      (finrank ℝ E : ℝ) * D ^ 2 +
        (2 * (L : ℝ) ^ 2 / (K : ℝ)) * (9 + (K : ℝ) / (finrank ℝ E : ℝ)) *
          ∑ t ∈ range T, (ρ t) ^ 2 := by
  have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  set n : ℝ := (finrank ℝ E : ℝ)
  set k : ℝ := (K : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 (by omega)
  have hk : 0 < k := Nat.cast_pos.2 (by omega)
  set ν := NonsmoothOptimization.uniformSphereBatchMeasure E K
  let V : ℕ → ℝ := fun _ ↦ 2 * (L : ℝ) ^ 2 / (k * n) * (9 + k / n)
  have htel := projSGDIterate_telescope_le_of_unbiased ν hx₁ hcompact.isClosed hconv hxStar
    ρ (fun t x v ↦ batchBallGradEstimator F (h t) K x v)
    (fun t z ↦ NonsmoothOptimization.ballSmoothedFun (h t) F z)
    (fun t z ↦ gradient (NonsmoothOptimization.ballSmoothedFun (h t) F) z)
    V hn hρ
    (fun t _ ↦ measurable_batchBallGradEstimator hF.continuous (h t) K)
    (fun t _ ↦ by
      dsimp only [ν]
      simpa only [← ballSGDSequence_def] using integrable_comp_ballSGDSequence h1 hcompact hconv
        hx₁ hF.continuous ρ h K
        (NonsmoothOptimization.lipschitzWith_ballSmoothedFun hF (h t)).continuous t)
    (fun t _ ↦ by
      dsimp only [ν]
      simpa only [← ballSGDSequence_def] using integrable_comp_ballSGDSequence h1 hcompact hconv
        hx₁ hF.continuous ρ h K (g := fun z ↦ ‖xStar - z‖ ^ 2)
        ((continuous_const.sub continuous_id).norm.pow 2) t)
    (fun t _ z _ ↦ integrable_batchBallGradEstimator h1 hF.continuous (h t) K z)
    (fun t _ z _ ↦ integrable_norm_batchBallGradEstimator_sq h1 hF.continuous (h t) K z)
    (fun t ht z _ ↦ batchBallGradEstimator_integral h1 hK hF (hh t ht) z)
    (fun t ht z _ ↦ inner_gradient_ballSmoothedFun_sub_le hF hF_conv h1 (hh t ht) z xStar)
    (fun t ht z _ ↦ batchBallGradEstimator_secondMoment_le_simplified h1 hK hF (hh t ht) z)
  have hdiam_sq := mul_le_mul_of_nonneg_left
    (norm_sub_sq_le_diam_sq hcompact hxStar hx₁ hdiam) hn.le
  have hsum_v : n * ∑ t ∈ range T, (ρ t) ^ 2 * V t =
      (2 * (L : ℝ) ^ 2 / k) * (9 + k / n) * ∑ t ∈ range T, (ρ t) ^ 2 := by
    simp only [V, ← sum_mul]
    field_simp [hn.ne', hk.ne']
  change 2 * ∑ t ∈ range T, ρ t *
      (∫ ω, NonsmoothOptimization.ballSmoothedFun (h t) F
        (ballSGDSequence F X x₁ ρ h K t ω) ∂(iidSeqMeasure ν) -
        NonsmoothOptimization.ballSmoothedFun (h t) F xStar) ≤ _ at htel
  rw [hsum_v] at htel
  exact htel.trans (add_le_add_left hdiam_sq _)

end TrajectoryAndTelescoping

/-! ### Convergence rate theorems (Theorem 2, Parts 1–3) -/

section Rates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_ballSmoothedFun_unifAvg (h1 : 1 ≤ finrank ℝ E) {X : Set E}
    (hcompact : IsCompact X) (hconv : Convex ℝ X) {x₁ : E} (hx₁ : x₁ ∈ X)
    {F : E → ℝ} (hF : Continuous F) (ρ : ℕ → ℝ) {h : ℝ} (hh : 0 < h) (K : ℕ) {T : ℕ}
    (hT : 1 ≤ T) :
    Integrable (fun ω ↦ NonsmoothOptimization.ballSmoothedFun h F
        (unifAvgIterate (fun τ ↦ ballSGDSequence F X x₁ ρ (fun _ ↦ h) K τ ω) T))
      (iidSeqMeasure (NonsmoothOptimization.uniformSphereBatchMeasure E K)) := by
  have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  have hcont : Continuous (NonsmoothOptimization.ballSmoothedFun h F) :=
    (NonsmoothOptimization.contDiff_ballSmoothedFun_of_continuous hF hh).continuous
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hcont.continuousOn
  have hmeas_sum : Measurable (fun ω : ℕ → Fin K → sphere (0 : E) 1 ↦
      ∑ τ ∈ range T, ballSGDSequence F X x₁ ρ (fun _ ↦ h) K τ ω) :=
    Finset.measurable_sum (range T) fun τ _ ↦ by
      rw [ballSGDSequence_def]
      exact measurable_projSGDIterate X x₁ ρ _ τ fun s _ ↦ measurable_batchBallGradEstimator hF h K
  have hmeas_avg : Measurable (fun ω ↦
      unifAvgIterate (fun τ ↦ ballSGDSequence F X x₁ ρ (fun _ ↦ h) K τ ω) T) := by
    rw [show (fun ω ↦ unifAvgIterate (fun τ ↦ ballSGDSequence F X x₁ ρ (fun _ ↦ h) K τ ω) T) =
        fun ω ↦ (T : ℝ)⁻¹ • ∑ τ ∈ range T, ballSGDSequence F X x₁ ρ (fun _ ↦ h) K τ ω from
      funext fun ω ↦ unifAvgIterate_def _ T]
    exact hmeas_sum.const_smul (T : ℝ)⁻¹
  refine Integrable.of_bound (hcont.measurable.comp hmeas_avg).aestronglyMeasurable M
    (Eventually.of_forall fun ω ↦ hM _ (unifAvgIterate_mem hconv hT fun τ _ ↦
      ballSGDSequence_mem F hx₁ hcompact.isClosed hconv ρ (fun _ ↦ h) K τ ω))

private lemma integrable_fn_weightedAvg (h1 : 1 ≤ finrank ℝ E) {X : Set E} (hcompact : IsCompact X)
    (hconv : Convex ℝ X) {x₁ : E} (hx₁ : x₁ ∈ X) {F : E → ℝ} (hF : Continuous F)
    (ρ h : ℕ → ℝ) (K : ℕ) {t : ℕ} (hρ_pos : ∀ τ < t, 0 < ρ τ) (ht : 1 ≤ t) {g : E → ℝ}
    (hg : Continuous g) :
    Integrable (fun ω ↦ g
        (weightedAvgIterate ρ (fun τ ↦ ballSGDSequence F X x₁ ρ h K τ ω) t))
      (iidSeqMeasure (NonsmoothOptimization.uniformSphereBatchMeasure E K)) := by
  have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hg.continuousOn
  have hsum_pos : 0 < ∑ τ ∈ range t, ρ τ :=
    sum_pos (fun τ hτ ↦ hρ_pos τ (mem_range.mp hτ)) (nonempty_range_iff.2 (by omega))
  have hmeas_sum : Measurable (fun ω : ℕ → Fin K → sphere (0 : E) 1 ↦
      ∑ τ ∈ range t, ρ τ • ballSGDSequence F X x₁ ρ h K τ ω) :=
    Finset.measurable_sum (range t) fun τ _ ↦ by
      rw [ballSGDSequence_def]
      exact (measurable_projSGDIterate X x₁ ρ _ τ fun s _ ↦
        measurable_batchBallGradEstimator hF (h s) K).const_smul (ρ τ)
  have hmeas_avg : Measurable (fun ω ↦
      weightedAvgIterate ρ (fun τ ↦ ballSGDSequence F X x₁ ρ h K τ ω) t) := by
    rw [show (fun ω ↦ weightedAvgIterate ρ (fun τ ↦ ballSGDSequence F X x₁ ρ h K τ ω) t) =
        fun ω ↦ (∑ τ ∈ range t, ρ τ)⁻¹ •
          ∑ τ ∈ range t, ρ τ • ballSGDSequence F X x₁ ρ h K τ ω from
      funext fun ω ↦ weightedAvgIterate_def ρ _ t]
    exact hmeas_sum.const_smul (∑ τ ∈ range t, ρ τ)⁻¹
  refine Integrable.of_bound (hg.measurable.comp hmeas_avg).aestronglyMeasurable M
    (Eventually.of_forall fun ω ↦ hM _ (weightedAvgIterate_mem hconv
      (fun τ hτ ↦ (hρ_pos τ hτ).le) hsum_pos fun τ _ ↦
        ballSGDSequence_mem F hx₁ hcompact.isClosed hconv ρ h K τ ω))

private lemma constant_step_algebra {n k L D C T : ℝ} (hn : 0 < n) (hk : 0 < k)
    (hL : 0 < L) (hD : 0 < D) (hC : 0 < C) (hT : 0 < T) :
    let A := C + k / n
    let ρ := D * Real.sqrt (n * k) / (L * Real.sqrt (2 * T * A))
    n * D ^ 2 / (2 * T * ρ) + L ^ 2 * ρ / k * A =
      (L * D / Real.sqrt T) * Real.sqrt (2 * n / k) * Real.sqrt A := by
  intro A ρ
  have hA : 0 < A := by dsimp [A]; positivity
  dsimp only [ρ]
  rw [Real.sqrt_mul hn.le k, Real.sqrt_mul (by positivity : 0 ≤ 2 * T) A,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) T,
    Real.sqrt_div (by positivity : 0 ≤ 2 * n) k,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) n]
  set sn := Real.sqrt n
  set sk := Real.sqrt k
  set sT := Real.sqrt T
  set sA := Real.sqrt A
  set s2 := Real.sqrt 2
  have hsn : 0 < sn := Real.sqrt_pos.2 hn
  have hsk : 0 < sk := Real.sqrt_pos.2 hk
  have hsT : 0 < sT := Real.sqrt_pos.2 hT
  have hsA : 0 < sA := Real.sqrt_pos.2 hA
  have hs2 : 0 < s2 := Real.sqrt_pos.2 (by norm_num)
  have hsqn : sn ^ 2 = n := Real.sq_sqrt hn.le
  have hsqk : sk ^ 2 = k := Real.sq_sqrt hk.le
  have hsqT : sT ^ 2 = T := Real.sq_sqrt hT.le
  have hsqA : sA ^ 2 = A := Real.sq_sqrt hA.le
  have hsq2 : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : n * D ^ 2 / (2 * T * (D * (sn * sk) / (L * (s2 * sT * sA)))) =
      (1 / 2 : ℝ) * ((L * D / sT) * (s2 * sn / sk) * sA) := by
    field_simp [hn.ne', hk.ne', hL.ne', hD.ne', hT.ne', hsn.ne', hsk.ne', hsT.ne', hsA.ne', hs2.ne']
    rw [← hsqn, ← hsqT]; ring
  have h2 : L ^ 2 * (D * (sn * sk) / (L * (s2 * sT * sA))) / k * A =
      (1 / 2 : ℝ) * ((L * D / sT) * (s2 * sn / sk) * sA) := by
    field_simp [hn.ne', hk.ne', hL.ne', hD.ne', hT.ne', hsn.ne', hsk.ne', hsT.ne', hsA.ne', hs2.ne']
    rw [← hsq2, ← hsqA, ← hsqk]; ring
  linarith

private lemma diminishing_step_algebra {n k L D C S₁ S₂ r : ℝ} (hn : 0 < n) (hk : 0 < k)
    (hL : 0 < L) (hD : 0 < D) (hC : 0 < C) (hS₁ : 0 < S₁)
    (hS_bound : (1 + S₂) / S₁ ≤ r) :
    let A := C + k / n
    let α := D * Real.sqrt (n * k) / (L * Real.sqrt (2 * A))
    n * D ^ 2 / (2 * (α * S₁)) + L ^ 2 / k * A * (α ^ 2 * S₂ / (α * S₁)) ≤
      (D * L / Real.sqrt 2) * Real.sqrt (n / k) * Real.sqrt A * r := by
  intro A α
  have hA : 0 < A := by dsimp [A]; positivity
  dsimp only [α]
  rw [Real.sqrt_mul hn.le k, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) A,
    Real.sqrt_div (by positivity : 0 ≤ n) k]
  set sn := Real.sqrt n
  set sk := Real.sqrt k
  set sA := Real.sqrt A
  set s2 := Real.sqrt 2
  have hsn : 0 < sn := Real.sqrt_pos.2 hn
  have hsk : 0 < sk := Real.sqrt_pos.2 hk
  have hsA : 0 < sA := Real.sqrt_pos.2 hA
  have hs2 : 0 < s2 := Real.sqrt_pos.2 (by norm_num)
  have hM : 0 < (D * L / s2) * (sn / sk) * sA := by positivity
  have hsqn : sn ^ 2 = n := Real.sq_sqrt hn.le
  have hsqk : sk ^ 2 = k := Real.sq_sqrt hk.le
  have hsqA : sA ^ 2 = A := Real.sq_sqrt hA.le
  have hsq2 : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : n * D ^ 2 / (2 * (D * (sn * sk) / (L * (s2 * sA)) * S₁)) =
      ((D * L / s2) * (sn / sk) * sA) * (1 / S₁) := by
    field_simp [hn.ne', hk.ne', hL.ne', hD.ne', hS₁.ne', hsn.ne', hsk.ne', hsA.ne', hs2.ne']
    rw [← hsqn, ← hsq2]; ring
  have h2 : L ^ 2 / k * A * ((D * (sn * sk) / (L * (s2 * sA))) ^ 2 * S₂ /
      (D * (sn * sk) / (L * (s2 * sA)) * S₁)) =
      ((D * L / s2) * (sn / sk) * sA) * (S₂ / S₁) := by
    field_simp [hn.ne', hk.ne', hL.ne', hD.ne', hS₁.ne', hsn.ne', hsk.ne', hsA.ne', hs2.ne']
    rw [← hsqk, ← hsqA]; ring
  calc n * D ^ 2 / (2 * (D * (sn * sk) / (L * (s2 * sA)) * S₁)) +
        L ^ 2 / k * A * ((D * (sn * sk) / (L * (s2 * sA))) ^ 2 * S₂ /
          (D * (sn * sk) / (L * (s2 * sA)) * S₁))
      = ((D * L / s2) * (sn / sk) * sA) * ((1 + S₂) / S₁) := by rw [h1, h2]; ring
    _ ≤ ((D * L / s2) * (sn / sk) * sA) * r := mul_le_mul_of_nonneg_left hS_bound hM.le

private lemma diminishing_smoothing_algebra {n k L D C S₁ S₂ r : ℝ} (hn : 0 < n) (hk : 0 < k)
    (hL : 0 < L) (hD : 0 < D) (hC : 2 ≤ C) (hS₁ : 0 < S₁) (hS₂ : 0 ≤ S₂)
    (hS_bound : (1 + S₂) / S₁ ≤ r / 2) :
    let A := C + k / n
    let B := 2 + C + k / n
    let α := D * Real.sqrt (n * k) / (L * Real.sqrt (2 * A))
    n * D ^ 2 / (2 * (α * S₁)) + L ^ 2 / k * B * (α ^ 2 * S₂ / (α * S₁)) ≤
      (D * L / 2) * Real.sqrt (n / k) * Real.sqrt B * r := by
  intro A B α
  have hA : 2 ≤ A := by dsimp [A]; linarith [show 0 ≤ k / n by positivity]
  have hA_pos : 0 < A := by linarith
  have hB : 0 < B := by dsimp [B]; linarith
  have hB_le_2A : B ≤ 2 * A := by dsimp [A, B]; linarith
  have hAB : Real.sqrt A ≤ Real.sqrt B := Real.sqrt_le_sqrt (by dsimp [A, B]; linarith)
  dsimp only [α]
  rw [Real.sqrt_mul hn.le k, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) A,
    Real.sqrt_div (by positivity : 0 ≤ n) k]
  set sn := Real.sqrt n
  set sk := Real.sqrt k
  set sA := Real.sqrt A
  set sB := Real.sqrt B
  set s2 := Real.sqrt 2
  have hsn : 0 < sn := Real.sqrt_pos.2 hn
  have hsk : 0 < sk := Real.sqrt_pos.2 hk
  have hsA : 0 < sA := Real.sqrt_pos.2 hA_pos
  have hsB : 0 < sB := Real.sqrt_pos.2 hB
  have hs2 : 0 < s2 := Real.sqrt_pos.2 (by norm_num)
  have hsqn : sn ^ 2 = n := Real.sq_sqrt hn.le
  have hsqk : sk ^ 2 = k := Real.sq_sqrt hk.le
  have hsqA : sA ^ 2 = A := Real.sq_sqrt hA_pos.le
  have hsqB : sB ^ 2 = B := Real.sq_sqrt hB.le
  have hsq2 : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : n * D ^ 2 / (2 * (D * (sn * sk) / (L * (s2 * sA)) * S₁)) =
      ((D * L / s2) * (sn / sk) * sA) * (1 / S₁) := by
    field_simp [hn.ne', hk.ne', hL.ne', hD.ne', hS₁.ne', hsn.ne', hsk.ne', hsA.ne', hs2.ne']
    rw [← hsqn, ← hsq2]; ring
  have h2 : L ^ 2 / k * B * ((D * (sn * sk) / (L * (s2 * sA))) ^ 2 * S₂ /
      (D * (sn * sk) / (L * (s2 * sA)) * S₁)) =
      ((D * L / s2) * (sn / sk) * (B / sA)) * (S₂ / S₁) := by
    field_simp [hn.ne', hk.ne', hL.ne', hD.ne', hS₁.ne', hsn.ne', hsk.ne', hsA.ne', hs2.ne']
    rw [← hsqk]
  have hsqrt2_ge : (1 : ℝ) ≤ s2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt (by norm_num)
  have hc1 : (D * L / s2) * (sn / sk) * sA ≤ 2 * ((D * L / 2) * (sn / sk) * sB) := by
    have hinv2 : D * L / s2 ≤ D * L := div_le_self (by positivity) hsqrt2_ge
    calc (D * L / s2) * (sn / sk) * sA
        ≤ (D * L) * (sn / sk) * sB := by gcongr
      _ = 2 * ((D * L / 2) * (sn / sk) * sB) := by ring
  have hc2 : (D * L / s2) * (sn / sk) * (B / sA) ≤ 2 * ((D * L / 2) * (sn / sk) * sB) := by
    have hB_div : B / sA ≤ s2 * sB := by
      rw [div_le_iff₀ hsA]
      have hsq : B ^ 2 ≤ (s2 * sB * sA) ^ 2 := by
        rw [mul_pow, mul_pow, hsq2, hsqB, hsqA]; nlinarith
      exact (sq_le_sq₀ hB.le (by positivity)).1 hsq
    calc (D * L / s2) * (sn / sk) * (B / sA)
        ≤ (D * L / s2) * (sn / sk) * (s2 * sB) := by gcongr
      _ = (D * L) * (sn / sk) * sB := by field_simp [hs2.ne']
      _ = 2 * ((D * L / 2) * (sn / sk) * sB) := by ring
  calc n * D ^ 2 / (2 * (D * (sn * sk) / (L * (s2 * sA)) * S₁)) +
        L ^ 2 / k * B * ((D * (sn * sk) / (L * (s2 * sA))) ^ 2 * S₂ /
          (D * (sn * sk) / (L * (s2 * sA)) * S₁))
      ≤ (2 * ((D * L / 2) * (sn / sk) * sB)) * (1 / S₁) +
          (2 * ((D * L / 2) * (sn / sk) * sB)) * (S₂ / S₁) := by
          rw [h1, h2]
          exact add_le_add (mul_le_mul_of_nonneg_right hc1 (by positivity))
            (mul_le_mul_of_nonneg_right hc2 (div_nonneg hS₂ hS₁.le))
    _ = 2 * ((D * L / 2) * (sn / sk) * sB) * ((1 + S₂) / S₁) := by ring
    _ ≤ 2 * ((D * L / 2) * (sn / sk) * sB) * (r / 2) :=
          mul_le_mul_of_nonneg_left hS_bound (by positivity)
    _ = (D * L / 2) * (sn / sk) * sB * r := by ring

private lemma weighted_sum_div_le {t : ℕ} {ρ g : ℕ → ℝ} {gStar N V : ℝ}
    (hW : 0 < ∑ τ ∈ range t, ρ τ)
    (htel : 2 * ∑ τ ∈ range t, ρ τ * (g τ - gStar) ≤ N + 2 * V * ∑ τ ∈ range t, (ρ τ) ^ 2) :
    (∑ τ ∈ range t, ρ τ)⁻¹ * ∑ τ ∈ range t, ρ τ * g τ - gStar ≤
      N / (2 * ∑ τ ∈ range t, ρ τ) + V * ((∑ τ ∈ range t, (ρ τ) ^ 2) / ∑ τ ∈ range t, ρ τ) := by
  set W : ℝ := ∑ τ ∈ range t, ρ τ
  have hnum : 2 * W * (W⁻¹ * ∑ τ ∈ range t, ρ τ * g τ - gStar) =
      2 * ∑ τ ∈ range t, ρ τ * (g τ - gStar) := by
    calc 2 * W * (W⁻¹ * ∑ τ ∈ range t, ρ τ * g τ - gStar)
        = 2 * (W * W⁻¹) * ∑ τ ∈ range t, ρ τ * g τ - (2 * W) * gStar := by ring
      _ = 2 * ∑ τ ∈ range t, ρ τ * g τ - 2 * ∑ τ ∈ range t, ρ τ * gStar := by
          rw [mul_inv_cancel₀ hW.ne', mul_one]
          dsimp only [W]
          rw [mul_assoc, sum_mul, mul_sum]
      _ = 2 * ∑ τ ∈ range t, ρ τ * (g τ - gStar) := by
          rw [← mul_sub, ← sum_sub_distrib]
          congr 1
          exact sum_congr rfl fun τ _ ↦ by ring
  have h2W : 0 < 2 * W := by positivity
  rw [show V * ((∑ τ ∈ range t, (ρ τ) ^ 2) / W) = (V * ∑ τ ∈ range t, (ρ τ) ^ 2) / W by ring,
    div_add_div _ _ h2W.ne' hW.ne', le_div_iff₀ (mul_pos h2W hW)]
  calc (W⁻¹ * ∑ τ ∈ range t, ρ τ * g τ - gStar) * (2 * W * W)
      = (2 * W * (W⁻¹ * ∑ τ ∈ range t, ρ τ * g τ - gStar)) * W := by ring
    _ ≤ (N + 2 * V * ∑ τ ∈ range t, (ρ τ) ^ 2) * W :=
        mul_le_mul_of_nonneg_right (hnum ▸ htel) hW.le
    _ = N * W + 2 * W * (V * ∑ τ ∈ range t, (ρ τ) ^ 2) := by ring

private lemma diminishing_step_sums_eq {n k L D A : ℝ} (hn : 0 < n) (hk : 0 < k)
    (hL : 0 < L) (hD : 0 < D) (hA : 0 < A) (t : ℕ) :
    let ρ : ℕ → ℝ := fun τ ↦
      D * Real.sqrt (n * k) / (L * Real.sqrt (2 * ((τ : ℝ) + 1) * A))
    let α : ℝ := D * Real.sqrt (n * k) / (L * Real.sqrt (2 * A))
    (∑ τ ∈ range t, ρ τ = α * ∑ τ ∈ range t, (Real.sqrt ((τ : ℝ) + 1))⁻¹) ∧
    (∑ τ ∈ range t, (ρ τ) ^ 2 = α ^ 2 * ∑ τ ∈ range t, ((τ : ℝ) + 1)⁻¹) := by
  intro ρ α
  refine ⟨?_, ?_⟩
  · dsimp only [ρ, α]
    rw [mul_sum]
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [show 2 * ((τ : ℝ) + 1) * A = (2 * A) * ((τ : ℝ) + 1) by ring,
      Real.sqrt_mul (by positivity : 0 ≤ 2 * A)]
    field_simp
  · dsimp only [ρ, α]
    rw [mul_sum]
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [show 2 * ((τ : ℝ) + 1) * A = (2 * A) * ((τ : ℝ) + 1) by ring,
      Real.sqrt_mul (by positivity : 0 ≤ 2 * A)]
    field_simp
    rw [Real.sq_sqrt (by positivity : 0 ≤ (τ : ℝ) + 1)]

private lemma inv_sqrt_log_ratio_bounds {t : ℕ} (ht : 2 ≤ t) :
    let S₁ : ℝ := ∑ τ ∈ range t, (Real.sqrt ((τ : ℝ) + 1))⁻¹
    let S₂ : ℝ := ∑ τ ∈ range t, ((τ : ℝ) + 1)⁻¹
    0 < S₁ ∧ 0 ≤ S₂ ∧ 0 < (2 + Real.log (t : ℝ)) / (Real.sqrt (t : ℝ) - 1) ∧
      (1 + S₂) / S₁ ≤ ((2 + Real.log (t : ℝ)) / (Real.sqrt (t : ℝ) - 1)) / 2 := by
  intro S₁ S₂
  have hS₁_lb := two_mul_sqrt_sub_one_le_sum_inv_sqrt_succ t (by omega)
  have hS₂_ub := sum_inv_succ_le_one_add_log t (by omega)
  have hsqrt_gt : 1 < Real.sqrt (t : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (by omega : 1 < t))
  have hden_pos : 0 < Real.sqrt (t : ℝ) - 1 := sub_pos.2 hsqrt_gt
  have hS₁_pos : 0 < S₁ := by linarith
  have hS₂_nn : 0 ≤ S₂ := sum_nonneg fun τ _ ↦ inv_nonneg.2 (by positivity)
  have hlog_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t))
  have hratio_pos : 0 < (2 + Real.log (t : ℝ)) / (Real.sqrt (t : ℝ) - 1) := by positivity
  refine ⟨hS₁_pos, hS₂_nn, hratio_pos, ?_⟩
  rw [div_div, div_le_div_iff₀ hS₁_pos (by positivity)]
  nlinarith

/-- **Theorem 2, Part 1 (`paper.tex:222-225`, `C = 9`)**:
With constant step size `ρ = D * √(n * K) / (L * √(2 * T * (9 + K / n)))` and constant smoothing
`h > 0`, the uniform average `x̄_T = T⁻¹ • ∑ t < T, x_t` satisfies
`𝔼[F_h(x̄_T)] - F_h(x^*) ≤ (L * D / √T) * √(2 * n / K) * √(9 + K / n)`. -/
theorem ballSGD_constant_step_rate (h1 : 1 ≤ finrank ℝ E) {K T : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T)
    {X : Set E} (hcompact : IsCompact X) (hconv : Convex ℝ X) {x₁ xStar : E}
    (hx₁ : x₁ ∈ X) (hxStar : xStar ∈ X) {D : ℝ} (hD : 0 < D) (hdiam : Metric.diam X ≤ D)
    {F : E → ℝ} {L : ℝ≥0} (hL : 0 < L) (hF : LipschitzWith L F)
    (hF_conv : ConvexOn ℝ Set.univ F) {h : ℝ} (hh : 0 < h) :
    let n : ℝ := (finrank ℝ E : ℝ)
    let k : ℝ := (K : ℝ)
    let ρ : ℝ := D * Real.sqrt (n * k) / ((L : ℝ) * Real.sqrt (2 * (T : ℝ) * (9 + k / n)))
    let x := ballSGDSequence F X x₁ (fun _ ↦ ρ) (fun _ ↦ h) K
    ∫ ω, NonsmoothOptimization.ballSmoothedFun h F
          (unifAvgIterate (fun τ ↦ x τ ω) T)
          ∂(iidSeqMeasure (NonsmoothOptimization.uniformSphereBatchMeasure E K)) -
        NonsmoothOptimization.ballSmoothedFun h F xStar ≤
      ((L : ℝ) * D / Real.sqrt (T : ℝ)) * Real.sqrt (2 * n / k) * Real.sqrt (9 + k / n) := by
  intro n k ρ x
  have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  have hn : 0 < n := Nat.cast_pos.2 (by omega)
  have hk : 0 < k := Nat.cast_pos.2 (by omega)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hL_pos : (0 : ℝ) < (L : ℝ) := NNReal.coe_pos.2 hL
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  set P := iidSeqMeasure (NonsmoothOptimization.uniformSphereBatchMeasure E K)
  have hFh_conv : ConvexOn ℝ X (NonsmoothOptimization.ballSmoothedFun h F) :=
    convexOn_subset_univ hconv (convexOn_ballSmoothedFun hF.continuous hF_conv h)
  have hjensen : ∫ ω, NonsmoothOptimization.ballSmoothedFun h F
        (unifAvgIterate (fun τ ↦ x τ ω) T) ∂P ≤
      (T : ℝ)⁻¹ * ∑ τ ∈ range T, ∫ ω, NonsmoothOptimization.ballSmoothedFun h F (x τ ω) ∂P :=
    integral_unifAvgIterate_le_of_convexOn (P := P) hFh_conv hT
      (fun ω τ _ ↦ ballSGDSequence_mem F hx₁ hcompact.isClosed hconv _ _ K τ ω)
      (integrable_ballSmoothedFun_unifAvg h1 hcompact hconv hx₁ hF.continuous _ hh K hT)
      (fun τ _ ↦ integrable_comp_ballSGDSequence h1 hcompact hconv hx₁ hF.continuous _ _ K
        (NonsmoothOptimization.lipschitzWith_ballSmoothedFun hF h).continuous τ)
  have htel := ballSGDSequence_telescope_le h1 hK hcompact hconv hx₁ hxStar hdiam hF hF_conv
    (fun _ ↦ ρ) (fun _ ↦ h) (T := T) (fun _ _ ↦ hρ_pos.le) (fun _ _ ↦ hh)
  have hsum_const : 2 * ∑ τ ∈ range T, ρ *
        (∫ ω, NonsmoothOptimization.ballSmoothedFun h F (x τ ω) ∂P -
          NonsmoothOptimization.ballSmoothedFun h F xStar) =
      2 * ρ * (∑ τ ∈ range T, ∫ ω, NonsmoothOptimization.ballSmoothedFun h F (x τ ω) ∂P -
        (T : ℝ) * NonsmoothOptimization.ballSmoothedFun h F xStar) := by
    rw [← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]; ring
  rw [hsum_const, sum_const, card_range, nsmul_eq_mul] at htel
  have hdiv : (T : ℝ)⁻¹ * ∑ τ ∈ range T, ∫ ω, NonsmoothOptimization.ballSmoothedFun h F (x τ ω) ∂P -
      NonsmoothOptimization.ballSmoothedFun h F xStar ≤
      n * D ^ 2 / (2 * (T : ℝ) * ρ) + (L : ℝ) ^ 2 * ρ / k * (9 + k / n) := by
    have h2Tρ : 0 < 2 * (T : ℝ) * ρ := by positivity
    rw [div_mul_eq_mul_div, div_add_div _ _ h2Tρ.ne' hk.ne', le_div_iff₀ (mul_pos h2Tρ hk)]
    have hmul := mul_le_mul_of_nonneg_right htel hk.le
    have h1 : (T : ℝ)⁻¹ * ∑ τ ∈ range T, ∫ ω, NonsmoothOptimization.ballSmoothedFun h F (x τ ω) ∂P -
        NonsmoothOptimization.ballSmoothedFun h F xStar =
        (T : ℝ)⁻¹ * (∑ τ ∈ range T, ∫ ω, NonsmoothOptimization.ballSmoothedFun h F (x τ ω) ∂P -
          (T : ℝ) * NonsmoothOptimization.ballSmoothedFun h F xStar) := by
      field_simp [hT_pos.ne']
    rw [h1]
    calc (T : ℝ)⁻¹ * (∑ τ ∈ range T, ∫ ω, NonsmoothOptimization.ballSmoothedFun h F (x τ ω) ∂P -
            (T : ℝ) * NonsmoothOptimization.ballSmoothedFun h F xStar) * (2 * (T : ℝ) * ρ * k)
        = (2 * ρ * (∑ τ ∈ range T, ∫ ω, NonsmoothOptimization.ballSmoothedFun h F (x τ ω) ∂P -
            (T : ℝ) * NonsmoothOptimization.ballSmoothedFun h F xStar)) * k := by
          field_simp [hT_pos.ne']
      _ ≤ (n * D ^ 2 + 2 * (L : ℝ) ^ 2 / k * (9 + k / n) * ((T : ℝ) * ρ ^ 2)) * k := hmul
      _ = n * D ^ 2 * k + 2 * (T : ℝ) * ρ * ((L : ℝ) ^ 2 * ρ * (9 + k / n)) := by
          field_simp [hk.ne']
  exact (sub_le_sub_right hjensen _).trans
    (hdiv.trans_eq (constant_step_algebra hn hk hL_pos hD (by norm_num) hT_pos))

/-- **Theorem 2, Part 2 (`paper.tex:226-229`, `C = 9`)**:
For `2 ≤ t`, diminishing steps `ρ τ = D * √(n * K) / (L * √(2 * (τ + 1) * (9 + K / n)))`, and
constant smoothing `h > 0`, the weighted average `x̄_t = (∑ τ < t, ρ τ)⁻¹ • ∑ τ < t, ρ τ • x_τ`
satisfies
`𝔼[F_h(x̄_t)] - F_h(x^*) ≤ (D * L / √2) * √(n / K) * √(9 + K / n) * ((2 + ln t) / (√t - 1))`. -/
theorem ballSGD_diminishing_step_rate (h1 : 1 ≤ finrank ℝ E) {K t : ℕ} (hK : 1 ≤ K) (ht : 2 ≤ t)
    {X : Set E} (hcompact : IsCompact X) (hconv : Convex ℝ X) {x₁ xStar : E}
    (hx₁ : x₁ ∈ X) (hxStar : xStar ∈ X) {D : ℝ} (hD : 0 < D) (hdiam : Metric.diam X ≤ D)
    {F : E → ℝ} {L : ℝ≥0} (hL : 0 < L) (hF : LipschitzWith L F)
    (hF_conv : ConvexOn ℝ Set.univ F) {h : ℝ} (hh : 0 < h) :
    let n : ℝ := (finrank ℝ E : ℝ)
    let k : ℝ := (K : ℝ)
    let ρ : ℕ → ℝ := fun τ ↦
      D * Real.sqrt (n * k) / ((L : ℝ) * Real.sqrt (2 * ((τ : ℝ) + 1) * (9 + k / n)))
    let x := ballSGDSequence F X x₁ ρ (fun _ ↦ h) K
    ∫ ω, NonsmoothOptimization.ballSmoothedFun h F
          (weightedAvgIterate ρ (fun τ ↦ x τ ω) t)
          ∂(iidSeqMeasure (NonsmoothOptimization.uniformSphereBatchMeasure E K)) -
        NonsmoothOptimization.ballSmoothedFun h F xStar ≤
      (D * (L : ℝ) / Real.sqrt 2) * Real.sqrt (n / k) * Real.sqrt (9 + k / n) *
        ((2 + Real.log (t : ℝ)) / (Real.sqrt (t : ℝ) - 1)) := by
  intro n k ρ x
  have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  have hn : 0 < n := Nat.cast_pos.2 (by omega)
  have hk : 0 < k := Nat.cast_pos.2 (by omega)
  have hL_pos : (0 : ℝ) < (L : ℝ) := NNReal.coe_pos.2 hL
  have hρ_pos (τ : ℕ) : 0 < ρ τ := by dsimp [ρ]; positivity
  set P := iidSeqMeasure (NonsmoothOptimization.uniformSphereBatchMeasure E K)
  have hW_pos : 0 < ∑ τ ∈ range t, ρ τ :=
    sum_pos (fun τ _ ↦ hρ_pos τ) (nonempty_range_iff.2 (by omega))
  have hFh_conv : ConvexOn ℝ X (NonsmoothOptimization.ballSmoothedFun h F) :=
    convexOn_subset_univ hconv (convexOn_ballSmoothedFun hF.continuous hF_conv h)
  have hjensen : ∫ ω, NonsmoothOptimization.ballSmoothedFun h F
        (weightedAvgIterate ρ (fun τ ↦ x τ ω) t) ∂P ≤
      (∑ τ ∈ range t, ρ τ)⁻¹ *
        ∑ τ ∈ range t, ρ τ * ∫ ω, NonsmoothOptimization.ballSmoothedFun h F (x τ ω) ∂P :=
    integral_weightedAvgIterate_le_of_convexOn (P := P) hFh_conv
      (fun τ _ ↦ (hρ_pos τ).le) hW_pos
      (fun ω τ _ ↦ ballSGDSequence_mem F hx₁ hcompact.isClosed hconv _ _ K τ ω)
      (integrable_fn_weightedAvg h1 hcompact hconv hx₁ hF.continuous ρ (fun _ ↦ h) K
        (fun τ _ ↦ hρ_pos τ) (by omega)
        (NonsmoothOptimization.lipschitzWith_ballSmoothedFun hF h).continuous)
      (fun τ _ ↦ integrable_comp_ballSGDSequence h1 hcompact hconv hx₁ hF.continuous _ _ K
        (NonsmoothOptimization.lipschitzWith_ballSmoothedFun hF h).continuous τ)
  have htel := ballSGDSequence_telescope_le h1 hK hcompact hconv hx₁ hxStar hdiam hF hF_conv
    ρ (fun _ ↦ h) (T := t) (fun τ _ ↦ (hρ_pos τ).le) (fun _ _ ↦ hh)
  have htel_nk : 2 * ∑ τ ∈ range t, ρ τ *
        (∫ ω, NonsmoothOptimization.ballSmoothedFun h F (x τ ω) ∂P -
          NonsmoothOptimization.ballSmoothedFun h F xStar) ≤
      n * D ^ 2 + 2 * ((L : ℝ) ^ 2 / k * (9 + k / n)) * ∑ τ ∈ range t, (ρ τ) ^ 2 :=
    htel.trans_eq (by dsimp only [n, k]; ring)
  have hdiv := weighted_sum_div_le hW_pos htel_nk
  obtain ⟨hW_eq, hsq_eq⟩ := diminishing_step_sums_eq hn hk hL_pos hD
    (by positivity : 0 < (9 : ℝ) + k / n) t
  change ∑ τ ∈ range t, ρ τ = _ at hW_eq
  change ∑ τ ∈ range t, (ρ τ) ^ 2 = _ at hsq_eq
  obtain ⟨hS₁_pos, _, hratio_pos, hS_bound2⟩ := inv_sqrt_log_ratio_bounds ht
  have halg := diminishing_step_algebra hn hk hL_pos hD (by norm_num : (0 : ℝ) < 9) hS₁_pos
    (hS_bound2.trans (half_le_self hratio_pos.le))
  rw [hW_eq, hsq_eq] at hdiv
  rw [hW_eq] at hjensen
  exact (sub_le_sub_right hjensen _).trans (hdiv.trans halg)

/-- **Theorem 2, Part 3 (`paper.tex:230-233`, `C = 9`, `2 + 9 = 11`)**:
For `2 ≤ t`, diminishing steps `ρ τ = D * √(n * K) / (L * √(2 * (τ + 1) * (9 + K / n)))`, and
diminishing smoothing `h τ = L * ρ τ / K`, the weighted average
`x̄_t = (∑ τ < t, ρ τ)⁻¹ • ∑ τ < t, ρ τ • x_τ` satisfies
`𝔼[F(x̄_t)] - F(x^*) ≤ (D * L / 2) * √(n / K) * √(11 + K / n) * ((2 + ln t) / (√t - 1))`. -/
theorem ballSGD_diminishing_step_smoothing_rate (h1 : 1 ≤ finrank ℝ E) {K t : ℕ} (hK : 1 ≤ K)
    (ht : 2 ≤ t) {X : Set E} (hcompact : IsCompact X) (hconv : Convex ℝ X) {x₁ xStar : E}
    (hx₁ : x₁ ∈ X) (hxStar : xStar ∈ X) {D : ℝ} (hD : 0 < D) (hdiam : Metric.diam X ≤ D)
    {F : E → ℝ} {L : ℝ≥0} (hL : 0 < L) (hF : LipschitzWith L F)
    (hF_conv : ConvexOn ℝ Set.univ F) :
    let n : ℝ := (finrank ℝ E : ℝ)
    let k : ℝ := (K : ℝ)
    let ρ : ℕ → ℝ := fun τ ↦
      D * Real.sqrt (n * k) / ((L : ℝ) * Real.sqrt (2 * ((τ : ℝ) + 1) * (9 + k / n)))
    let h : ℕ → ℝ := fun τ ↦ (L : ℝ) * ρ τ / k
    let x := ballSGDSequence F X x₁ ρ h K
    ∫ ω, F (weightedAvgIterate ρ (fun τ ↦ x τ ω) t)
          ∂(iidSeqMeasure (NonsmoothOptimization.uniformSphereBatchMeasure E K)) -
        F xStar ≤
      (D * (L : ℝ) / 2) * Real.sqrt (n / k) * Real.sqrt (11 + k / n) *
        ((2 + Real.log (t : ℝ)) / (Real.sqrt (t : ℝ) - 1)) := by
  intro n k ρ h x
  have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  have hn : 0 < n := Nat.cast_pos.2 (by omega)
  have hk : 0 < k := Nat.cast_pos.2 (by omega)
  have hL_pos : (0 : ℝ) < (L : ℝ) := NNReal.coe_pos.2 hL
  have hρ_pos (τ : ℕ) : 0 < ρ τ := by dsimp [ρ]; positivity
  have hh_pos (τ : ℕ) : 0 < h τ := by dsimp [h]; positivity
  set P := iidSeqMeasure (NonsmoothOptimization.uniformSphereBatchMeasure E K)
  have hW_pos : 0 < ∑ τ ∈ range t, ρ τ :=
    sum_pos (fun τ _ ↦ hρ_pos τ) (nonempty_range_iff.2 (by omega))
  have hjensen : ∫ ω, F (weightedAvgIterate ρ (fun τ ↦ x τ ω) t) ∂P ≤
      (∑ τ ∈ range t, ρ τ)⁻¹ * ∑ τ ∈ range t, ρ τ * ∫ ω, F (x τ ω) ∂P :=
    integral_weightedAvgIterate_le_of_convexOn (P := P)
      (convexOn_subset_univ hconv hF_conv) (fun τ _ ↦ (hρ_pos τ).le) hW_pos
      (fun ω τ _ ↦ ballSGDSequence_mem F hx₁ hcompact.isClosed hconv _ _ K τ ω)
      (integrable_fn_weightedAvg h1 hcompact hconv hx₁ hF.continuous ρ h K
        (fun τ _ ↦ hρ_pos τ) (by omega) hF.continuous)
      (fun τ _ ↦ integrable_comp_ballSGDSequence h1 hcompact hconv hx₁ hF.continuous _ _ K
        hF.continuous τ)
  have htel := ballSGDSequence_telescope_le h1 hK hcompact hconv hx₁ hxStar hdiam hF hF_conv
    ρ h (T := t) (fun τ _ ↦ (hρ_pos τ).le) (fun τ _ ↦ hh_pos τ)
  have hbias_step (τ : ℕ) :
      ∫ ω, F (x τ ω) ∂P - F xStar ≤
        (∫ ω, NonsmoothOptimization.ballSmoothedFun (h τ) F (x τ ω) ∂P -
          NonsmoothOptimization.ballSmoothedFun (h τ) F xStar) + 2 * (L : ℝ) * h τ := by
    have hF_int := integrable_comp_ballSGDSequence h1 hcompact hconv hx₁ hF.continuous ρ h K
      hF.continuous τ
    have hFh_int := integrable_comp_ballSGDSequence h1 hcompact hconv hx₁ hF.continuous ρ h K
      (NonsmoothOptimization.lipschitzWith_ballSmoothedFun hF (h τ)).continuous τ
    have hx_le : ∫ ω, F (x τ ω) ∂P ≤
        ∫ ω, NonsmoothOptimization.ballSmoothedFun (h τ) F (x τ ω) ∂P + (L : ℝ) * h τ := by
      rw [← show (∫ _ : ℕ → Fin K → sphere (0 : E) 1, (L : ℝ) * h τ ∂P) = (L : ℝ) * h τ by simp,
        ← integral_add hFh_int (integrable_const _)]
      refine integral_mono hF_int (hFh_int.add (integrable_const _)) fun ω ↦ ?_
      have hb := (abs_le.1 (NonsmoothOptimization.abs_ballSmoothedFun_sub_le hF
        (hh_pos τ).le (x τ ω))).1
      linarith [mul_comm (L : ℝ) (h τ)]
    have hxStar_le : NonsmoothOptimization.ballSmoothedFun (h τ) F xStar - F xStar ≤
        (L : ℝ) * h τ :=
      ((abs_le.1 (NonsmoothOptimization.abs_ballSmoothedFun_sub_le hF
        (hh_pos τ).le xStar)).2).trans_eq (mul_comm _ _)
    linarith
  have hsum_F : 2 * ∑ τ ∈ range t, ρ τ * (∫ ω, F (x τ ω) ∂P - F xStar) ≤
      n * D ^ 2 + 2 * ((L : ℝ) ^ 2 / k * (11 + k / n)) * ∑ τ ∈ range t, (ρ τ) ^ 2 := by
    have hs1 : 2 * ∑ τ ∈ range t, ρ τ * (∫ ω, F (x τ ω) ∂P - F xStar) ≤
        2 * ∑ τ ∈ range t, ρ τ *
          (∫ ω, NonsmoothOptimization.ballSmoothedFun (h τ) F (x τ ω) ∂P -
            NonsmoothOptimization.ballSmoothedFun (h τ) F xStar) +
          4 * (L : ℝ) * ∑ τ ∈ range t, ρ τ * h τ := by
      calc 2 * ∑ τ ∈ range t, ρ τ * (∫ ω, F (x τ ω) ∂P - F xStar)
          ≤ 2 * ∑ τ ∈ range t, ρ τ *
              ((∫ ω, NonsmoothOptimization.ballSmoothedFun (h τ) F (x τ ω) ∂P -
                NonsmoothOptimization.ballSmoothedFun (h τ) F xStar) + 2 * (L : ℝ) * h τ) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun τ _ ↦
              mul_le_mul_of_nonneg_left (hbias_step τ) (hρ_pos τ).le) zero_le_two
        _ = 2 * ∑ τ ∈ range t, ρ τ *
              (∫ ω, NonsmoothOptimization.ballSmoothedFun (h τ) F (x τ ω) ∂P -
                NonsmoothOptimization.ballSmoothedFun (h τ) F xStar) +
            4 * (L : ℝ) * ∑ τ ∈ range t, ρ τ * h τ := by
            simp_rw [mul_add, sum_add_distrib]
            rw [mul_add, mul_sum, mul_sum, mul_sum]
            exact congrArg₂ (· + ·) rfl (sum_congr rfl fun τ _ ↦ by ring)
    have h4L : 4 * (L : ℝ) * ∑ τ ∈ range t, ρ τ * h τ =
        (2 * (L : ℝ) ^ 2 / k) * 2 * ∑ τ ∈ range t, (ρ τ) ^ 2 := by
      dsimp only [h]; rw [mul_sum, mul_sum]; refine sum_congr rfl fun τ _ ↦ ?_; ring
    rw [h4L] at hs1
    have htel_nk : 2 * ∑ τ ∈ range t, ρ τ *
          (∫ ω, NonsmoothOptimization.ballSmoothedFun (h τ) F (x τ ω) ∂P -
            NonsmoothOptimization.ballSmoothedFun (h τ) F xStar) ≤
        n * D ^ 2 + (2 * (L : ℝ) ^ 2 / k) * (9 + k / n) * ∑ τ ∈ range t, (ρ τ) ^ 2 := htel
    linarith [show (2 * (L : ℝ) ^ 2 / k) * (9 + k / n) * ∑ τ ∈ range t, (ρ τ) ^ 2 +
        (2 * (L : ℝ) ^ 2 / k) * 2 * ∑ τ ∈ range t, (ρ τ) ^ 2 =
        2 * ((L : ℝ) ^ 2 / k * (11 + k / n)) * ∑ τ ∈ range t, (ρ τ) ^ 2 by ring]
  have hdiv := weighted_sum_div_le hW_pos hsum_F
  obtain ⟨hW_eq, hsq_eq⟩ := diminishing_step_sums_eq hn hk hL_pos hD
    (by positivity : 0 < (9 : ℝ) + k / n) t
  change ∑ τ ∈ range t, ρ τ = _ at hW_eq
  change ∑ τ ∈ range t, (ρ τ) ^ 2 = _ at hsq_eq
  obtain ⟨hS₁_pos, hS₂_nn, _, hS_bound2⟩ := inv_sqrt_log_ratio_bounds ht
  have halg := diminishing_smoothing_algebra hn hk hL_pos hD (by norm_num : (2 : ℝ) ≤ 9) hS₁_pos
    hS₂_nn hS_bound2
  have h11 : (2 : ℝ) + 9 + k / n = 11 + k / n := by ring
  rw [h11] at halg
  rw [hW_eq, hsq_eq] at hdiv
  rw [hW_eq] at hjensen
  exact (sub_le_sub_right hjensen _).trans (hdiv.trans halg)

end Rates

/-! ### Non-vacuity witness -/

section Witness

/-- Concrete non-vacuity witness for Theorem 2 on `EuclideanSpace ℝ (Fin 1)` with
`X = Metric.closedBall 0 1` (`D = 2`), `F x = |x 0|` (`L = 1`), `K = 1`, `T = 2`, `t = 2`,
`h = 1`. -/
theorem ballSGD_nonvacuity_witness :
    let E1 := EuclideanSpace ℝ (Fin 1)
    let X : Set E1 := closedBall 0 1
    let F : E1 → ℝ := fun x ↦ |x.ofLp 0|
    1 ≤ finrank ℝ E1 ∧ IsCompact X ∧ Convex ℝ X ∧
      (0 : E1) ∈ X ∧ Metric.diam X ≤ 2 ∧
      LipschitzWith 1 F ∧ ConvexOn ℝ Set.univ F := by
  intro E1 X F
  refine ⟨by simp [E1], isCompact_closedBall (0 : E1) 1, convex_closedBall (0 : E1) 1,
    mem_closedBall_self zero_le_one,
    (Metric.diam_closedBall (x := (0 : E1)) zero_le_one).trans_eq (mul_one 2),
    LipschitzWith.of_dist_le_mul fun x y ↦ ?_,
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩⟩
  · rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
    have hcoord : |x.ofLp 0 - y.ofLp 0| ≤ ‖x - y‖ := by
      have hsub : (x - y).ofLp 0 = x.ofLp 0 - y.ofLp 0 := rfl
      rw [← hsub]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
    exact (abs_abs_sub_abs_le_abs_sub (x.ofLp 0) (y.ofLp 0)).trans hcoord
  · simp only [F]
    change |a * x.ofLp 0 + b * y.ofLp 0| ≤ a * |x.ofLp 0| + b * |y.ofLp 0|
    exact (abs_add_le _ _).trans_eq
      (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])

end Witness

end Papers.arxiv_2308_08422
