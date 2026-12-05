module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangchen Lan, Han Wang, James Anderson,
   Christopher Brinton, Vaneet Aggarwal, "Improved Communication Efficiency in Federated Natural
   Policy Gradient via ADMM-based Gradient Updates", arXiv:2310.19807 (v1),
   https://arxiv.org/abs/2310.19807. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19807.FisherBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Policy Gradient Theorem, Return Smoothness, and Lipschitz Natural Policy Gradient

Log-derivative score bridges, discounted visitation measures and total-variation Lipschitz bounds on
arbitrary measurable state spaces, the Policy Gradient Theorem for parameterized MDPs,
`L_J`-smoothness of the expected discounted return, and Lipschitz bounds for the Fisher information
matrix and exact natural policy gradient (NPG) direction.

## Main declarations

- `hasFDerivAt_log_policy_of_hasFDerivAt_policy`, `hasFDerivAt_policy_of_hasFDerivAt_log`,
  `stateVisitationMeasure`, `isProbabilityMeasure_stateVisitationMeasure`,
  `visitationMeasure_eq_bind_policyActionMeasure`, `integral_visitationMeasure_eq_state`.
- `abs_integral_stateDist_sub_le`, `abs_integral_stateVisitationMeasure_sub_le`,
  `abs_integral_visitationMeasure_sub_le`.
- `hasFDerivAt_expectedReturn`, `hasLipschitzGrad_expectedReturn`, `norm_policyGrad_sub_le`,
  `norm_policyGrad_expectedReturn_le`.
- `fisherLipschitzConst`, `fisherLipschitzConst_nonneg`, `norm_fisherMatrix_sub_matVec_le`,
  `npgDirLipschitzConst`, `npgDirLipschitzConst_nonneg`, `norm_exactNpgDir_sub_le`.

## Source correspondence and formalization notes

Anchored to `main.tex` (`arXiv:2310.19807v1`): `\label{gradient}`
(Eq. (5)), `\label{lemma:j_value}` (Lemma A.1,
Eq. (23)), and `\label{eq:sum_potential}`. In `\label{lemma:j_value}`
(Eq. (23)), the gradient Lipschitz bound is repaired from `L_J ‖J(θ_i) - J(θ_j)‖` to
`L_J ‖θ_i - θ_j‖`; see `Papers/arxiv_2310_19807/README.md` (`## Formalization Notes`).
-/

public section

open scoped BigOperators ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2310_19807

section ScoreBridgeAndCalculus

variable {S A : Type*} {d : ℕ}

/-- Forward log-derivative bridge: if `(π · s a).toReal` is positive at `θ` and has Fréchet
derivative `innerSL ℝ ((π θ s a).toReal • score θ s a)` at `θ`, then `Real.log ((π · s a).toReal)`
has Fréchet derivative `innerSL ℝ (score θ s a)` at `θ`. -/
theorem hasFDerivAt_log_policy_of_hasFDerivAt_policy {π : EuclideanSpace ℝ (Fin d) → S → PMF A}
    {score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)}
    {θ : EuclideanSpace ℝ (Fin d)} {s : S} {a : A} (hpos : 0 < (π θ s a).toReal)
    (hπ : HasFDerivAt (fun θ' ↦ (π θ' s a).toReal)
      (innerSL ℝ ((π θ s a).toReal • score θ s a)) θ) :
    HasFDerivAt (fun θ' ↦ Real.log ((π θ' s a).toReal)) (innerSL ℝ (score θ s a)) θ := by
  have hlog := hπ.log hpos.ne'
  rwa [map_smul, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at hlog

/-- Converse log-derivative bridge: if `(π · s a).toReal` is positive on a neighborhood of `θ` and
`Real.log ((π · s a).toReal)` has Fréchet derivative `innerSL ℝ (score θ s a)` at `θ`, then
`(π · s a).toReal` has Fréchet derivative `innerSL ℝ ((π θ s a).toReal • score θ s a)` at `θ`. -/
theorem hasFDerivAt_policy_of_hasFDerivAt_log {π : EuclideanSpace ℝ (Fin d) → S → PMF A}
    {score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)}
    {θ : EuclideanSpace ℝ (Fin d)} {s : S} {a : A} (hpos : ∀ᶠ θ' in 𝓝 θ, 0 < (π θ' s a).toReal)
    (hlog : HasFDerivAt (fun θ' ↦ Real.log ((π θ' s a).toReal)) (innerSL ℝ (score θ s a)) θ) :
    HasFDerivAt (fun θ' ↦ (π θ' s a).toReal)
      (innerSL ℝ ((π θ s a).toReal • score θ s a)) θ := by
  have hexp := hlog.exp
  rw [Real.exp_log hpos.self_of_nhds, ← map_smul] at hexp
  exact hexp.congr_of_eventuallyEq (hpos.mono fun _ hθ' ↦ (Real.exp_log hθ').symm)

private theorem hasFDerivAt_finset_sum {ι : Type*} (u : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} {g : ι → EuclideanSpace ℝ (Fin d)}
    {θ : EuclideanSpace ℝ (Fin d)} (hf : ∀ i ∈ u, HasFDerivAt (f i) (innerSL ℝ (g i)) θ) :
    HasFDerivAt (fun θ' ↦ ∑ i ∈ u, f i θ') (innerSL ℝ (∑ i ∈ u, g i)) θ := by
  have h := HasFDerivAt.sum hf
  rwa [show (∑ i ∈ u, f i) = fun θ' ↦ ∑ i ∈ u, f i θ' by ext; simp, ← map_sum (innerSL ℝ) g u] at h

private theorem sum_pmf_mul_le {α : Type*} [Fintype α] (μ : PMF α) {f : α → ℝ} (B : ℝ)
    (hf : ∀ x, f x ≤ B) : ∑ x : α, (μ x).toReal * f x ≤ B :=
  (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hf x) ENNReal.toReal_nonneg).trans_eq
    (by rw [← Finset.sum_mul, sum_pmf_toReal, one_mul])

private theorem norm_sum_pmf_smul_le {α : Type*} [Fintype α] (μ : PMF α)
    (v : α → EuclideanSpace ℝ (Fin d)) (B : ℝ) (hv : ∀ x, ‖v x‖ ≤ B) :
    ‖∑ x : α, (μ x).toReal • v x‖ ≤ B := by
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact sum_pmf_mul_le μ B hv

private theorem norm_smul_sub_smul_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (c₁ c₂ : ℝ) (u₁ u₂ : E) : ‖c₁ • u₁ - c₂ • u₂‖ ≤ |c₁| * ‖u₁ - u₂‖ + |c₁ - c₂| * ‖u₂‖ := by
  rw [show c₁ • u₁ - c₂ • u₂ = c₁ • (u₁ - u₂) + (c₁ - c₂) • u₂ by rw [smul_sub, sub_smul]; abel]
  exact (norm_add_le _ _).trans_eq (by simp [norm_smul])

private theorem sum_pmf_smul_sub_le {ι : Type*} [Fintype ι] (μ : PMF ι) (c₂ : ι → ℝ)
    (u₁ u₂ : ι → EuclideanSpace ℝ (Fin d)) {A B D : ℝ} (hD : 0 ≤ D)
    (hc : ∑ i : ι, |(μ i).toReal - c₂ i| ≤ A) (hu : ∀ i, ‖u₁ i - u₂ i‖ ≤ B)
    (hu₂ : ∀ i, ‖u₂ i‖ ≤ D) :
    ∑ i : ι, ‖(μ i).toReal • u₁ i - c₂ i • u₂ i‖ ≤ B + A * D := by
  refine ((Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ norm_smul_sub_smul_le _ _ _ _).trans_eq
    Finset.sum_add_distrib).trans (add_le_add ?_ ?_)
  · simp_rw [abs_of_nonneg ENNReal.toReal_nonneg]; exact sum_pmf_mul_le μ B hu
  · exact ((Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hu₂ i)
      (abs_nonneg _)).trans_eq (Finset.sum_mul _ _ _).symm).trans (mul_le_mul_of_nonneg_right hc hD)

private theorem abs_tsum_le_of_le {u b : ℕ → ℝ} (hb : Summable b) (hu : ∀ t, |u t| ≤ b t) :
    |∑' t : ℕ, u t| ≤ ∑' t : ℕ, b t := by
  have hn := Summable.of_nonneg_of_le (fun t ↦ norm_nonneg (u t)) (fun t ↦ by simpa using hu t) hb
  exact (Real.norm_eq_abs _).symm.trans_le ((norm_tsum_le_tsum_norm hn).trans
    (hn.tsum_le_tsum (fun t ↦ by simpa using hu t) hb))

private theorem hasSum_geom_mul_add_one {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    HasSum (fun t : ℕ ↦ γ ^ t * ((t : ℝ) + 1)) (1 / (1 - γ) ^ 2) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hr : ‖γ‖ < 1 := by rwa [Real.norm_of_nonneg hγ0]
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hr).add (hasSum_geometric_of_lt_one hγ0 hγ1)
  exact (show γ / (1 - γ) ^ 2 + (1 - γ)⁻¹ = 1 / (1 - γ) ^ 2 by field_simp [h1γ.ne']; ring) ▸
    h.congr_fun fun _ ↦ by ring

private theorem hasSum_geom_mul_add_one_sq {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    HasSum (fun t : ℕ ↦ γ ^ t * ((t : ℝ) + 1) ^ 2) ((1 + γ) / (1 - γ) ^ 3) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hr : ‖γ‖ < 1 := by rwa [Real.norm_of_nonneg hγ0]
  have h := ((hasSum_sq_mul_geometric_of_norm_lt_one hr).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left 2)).add
    (hasSum_geometric_of_lt_one hγ0 hγ1)
  have heq : γ * (1 + γ) / (1 - γ) ^ 3 + 2 * (γ / (1 - γ) ^ 2) + (1 - γ)⁻¹ =
      (1 + γ) / (1 - γ) ^ 3 := by field_simp [h1γ.ne']; ring
  exact heq ▸ h.congr_fun fun _ ↦ by ring

private theorem sum_abs_sub_le_of_sum_norm_grad_le {ι : Type*} [Fintype ι]
    {u : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {gu : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {C : ℝ}
    (hu : ∀ i θ, HasFDerivAt (u i) (innerSL ℝ (gu i θ)) θ) (hgu : ∀ θ, ∑ i : ι, ‖gu i θ‖ ≤ C)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) : ∑ i : ι, |u i θ₁ - u i θ₂| ≤ C * ‖θ₁ - θ₂‖ := by
  let σ (i : ι) : ℝ := if 0 ≤ u i θ₁ - u i θ₂ then 1 else -1
  have hσ_abs (i : ι) : |σ i| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσ_mul (i : ι) : σ i * (u i θ₁ - u i θ₂) = |u i θ₁ - u i θ₂| := by
    dsimp only [σ]; split_ifs with h; · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
  let f (θ : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ i : ι, σ i * u i θ
  have hf_deriv (θ : _) : HasFDerivAt f (innerSL ℝ (∑ i : ι, σ i • gu i θ)) θ :=
    hasFDerivAt_finset_sum Finset.univ fun i _ ↦ by
      have h := (hu i θ).const_mul (σ i); rwa [← map_smul (innerSL ℝ)] at h
  have hf_norm (θ : _) : ‖fderiv ℝ f θ‖ ≤ C := by
    rw [(hf_deriv θ).fderiv, innerSL_apply_norm]
    refine (norm_sum_le _ _).trans ((Finset.sum_congr rfl fun i _ ↦ ?_).trans_le (hgu θ))
    rw [norm_smul, Real.norm_eq_abs, hσ_abs i, one_mul]
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ)
    (fun θ _ ↦ (hf_deriv θ).differentiableAt) (fun θ _ ↦ hf_norm θ) convex_univ
    (Set.mem_univ θ₂) (Set.mem_univ θ₁)
  have hdiff : f θ₁ - f θ₂ = ∑ i : ι, |u i θ₁ - u i θ₂| := by
    dsimp only [f]; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_sub, hσ_mul i]
  rwa [hdiff, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hmvt

private theorem hasFDerivAt_of_abs_sub_le_sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x', |f x' - f x - f' (x' - x)| ≤ C * ‖x' - x‖ ^ 2) : HasFDerivAt f f' x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [Metric.ball_mem_nhds x (div_pos hc (by linarith : 0 < C + 1))] with x' hx'
  rw [Metric.mem_ball, dist_eq_norm, lt_div_iff₀ (by linarith)] at hx'; rw [Real.norm_eq_abs]
  have hle : C * ‖x' - x‖ ≤ c := by
    linarith [norm_nonneg (x' - x), show ‖x' - x‖ * (C + 1) = C * ‖x' - x‖ + ‖x' - x‖ by ring]
  exact (hbound x').trans ((show C * ‖x' - x‖ ^ 2 = (C * ‖x' - x‖) * ‖x' - x‖ by ring).trans_le
    (mul_le_mul_of_nonneg_right hle (norm_nonneg _)))

private theorem sum_abs_policy_sub_le [Fintype A]
    {π : EuclideanSpace ℝ (Fin d) → S → PMF A}
    {score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)} {G : ℝ}
    (hgrad : ∀ θ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal)
      (innerSL ℝ ((π θ s a).toReal • score θ s a)) θ)
    (hG : ∀ θ s a, ‖score θ s a‖ ≤ G) (s : S) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    ∑ a : A, |(π θ₁ s a).toReal - (π θ₂ s a).toReal| ≤ G * ‖θ₁ - θ₂‖ := by
  refine sum_abs_sub_le_of_sum_norm_grad_le (fun a θ ↦ hgrad θ s a) (fun θ ↦ ?_) θ₁ θ₂
  simp_rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact sum_pmf_mul_le (π θ s) G (hG θ s)

end ScoreBridgeAndCalculus

section ParameterizedMdp

open MeasureTheory

variable {S A : Type*} [MeasurableSpace S] [Finite A] [MeasurableSpace A]
  [MeasurableSingletonClass A] {d : ℕ}

private theorem integrable_of_abs_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hfB : ∀ x, |f x| ≤ B) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hfB x)

private theorem abs_integral_le_of_abs_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} {B : ℝ} (hfB : ∀ x, |f x| ≤ B) :
    |∫ x, f x ∂μ| ≤ B := by
  have h : ‖∫ x, f x ∂μ‖ ≤ B * μ.real Set.univ :=
    norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs] using hfB x)
  simpa using h

omit [Finite A] [MeasurableSingletonClass A] in
/-- Discounted state visitation measure
`d_π = ∑' t, ((1 - γ) * γ^t) • (ρ.bind (stateDist P π t))` on `S`. -/
noncomputable def stateVisitationMeasure (P : ProbabilityTheory.Kernel (S × A) S) (γ : ℝ)
    (ρ : Measure S) (π : S → PMF A) : Measure S :=
  Measure.sum (fun t : ℕ ↦ ENNReal.ofReal ((1 - γ) * γ ^ t) • (ρ.bind (stateDist P π t)))

omit [Finite A] [MeasurableSingletonClass A] in
theorem stateVisitationMeasure_def (P : ProbabilityTheory.Kernel (S × A) S) (γ : ℝ)
    (ρ : Measure S) (π : S → PMF A) :
    stateVisitationMeasure P γ ρ π =
      Measure.sum (fun t : ℕ ↦ ENNReal.ofReal ((1 - γ) * γ ^ t) • (ρ.bind (stateDist P π t))) := by
  rfl

omit [MeasurableSingletonClass A] in
private theorem isProbabilityMeasure_bind_stateDist (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) (t : ℕ) :
    IsProbabilityMeasure (ρ.bind (stateDist P π t)) := by
  constructor
  rw [Measure.bind_apply MeasurableSet.univ (measurable_stateDist P π hπ_meas t).aemeasurable]
  have heq : (fun s₀ : S ↦ stateDist P π t s₀ Set.univ) = fun _ ↦ 1 := by
    funext s₀
    have : IsProbabilityMeasure (stateDist P π t s₀) :=
      isProbabilityMeasure_stateDist P π hπ_meas t s₀
    exact measure_univ
  simp [heq]

omit [MeasurableSingletonClass A] in
/-- The discounted state visitation measure `stateVisitationMeasure P γ ρ π` is a probability
measure on `S` for `0 ≤ γ < 1`. -/
theorem isProbabilityMeasure_stateVisitationMeasure (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) :
    IsProbabilityMeasure (stateVisitationMeasure P γ ρ π) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  constructor
  rw [stateVisitationMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ t : ℕ, (ENNReal.ofReal ((1 - γ) * γ ^ t) •
      (ρ.bind (stateDist P π t))) Set.univ = ENNReal.ofReal ((1 - γ) * γ ^ t) := by
    intro t
    have := isProbabilityMeasure_bind_stateDist P ρ π hπ_meas t
    rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
  simp_rw [hterm]
  have hnonneg : ∀ t : ℕ, 0 ≤ (1 - γ) * γ ^ t :=
    fun t ↦ mul_nonneg h1γ.le (pow_nonneg hγ0 t)
  have hsum : Summable fun t : ℕ ↦ (1 - γ) * γ ^ t :=
    (summable_geometric_of_lt_one hγ0 hγ1).mul_left (1 - γ)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum, tsum_mul_left,
    tsum_geometric_of_lt_one hγ0 hγ1, mul_inv_cancel₀ h1γ.ne', ENNReal.ofReal_one]

omit [MeasurableSingletonClass A] in
/-- Factorization `ν_π = d_π.bind (policyActionMeasure π)` of the state-action visitation
measure. -/
theorem visitationMeasure_eq_bind_policyActionMeasure (P : ProbabilityTheory.Kernel (S × A) S)
    (γ : ℝ) (ρ : Measure S) (π : S → PMF A)
    (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) :
    visitationMeasure P γ ρ π =
      (stateVisitationMeasure P γ ρ π).bind (policyActionMeasure π) := by
  have hpol : Measurable (policyActionMeasure π) := measurable_policyActionMeasure π hπ_meas
  rw [stateVisitationMeasure_def, Measure.bind_sum _ _ hpol.aemeasurable, visitationMeasure_def]
  congr 1
  ext1 t
  rw [Measure.bind_smul _ _ hpol.aemeasurable,
    Measure.bind_bind (measurable_stateDist P π hπ_meas t).aemeasurable hpol.aemeasurable]
  simp_rw [← stateActionDist_def]

omit [Finite A] [MeasurableSingletonClass A] in
/-- Disintegration of a Bochner integral against `visitationMeasure P γ ρ π` into an integral
against `stateVisitationMeasure P γ ρ π` of policy-weighted action averages. -/
theorem integral_visitationMeasure_eq_state {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Fintype A] (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal))
    {f : S × A → E} (hf_meas : StronglyMeasurable f) {B : ℝ} (hf_bound : ∀ p, ‖f p‖ ≤ B) :
    ∫ p, f p ∂(visitationMeasure P γ ρ π) =
      ∫ s, ∑ a : A, (π s a).toReal • f (s, a) ∂(stateVisitationMeasure P γ ρ π) := by
  have : IsProbabilityMeasure (visitationMeasure P γ ρ π) :=
    isProbabilityMeasure_visitationMeasure P hγ0 hγ1 ρ π hπ_meas
  have hf_int : Integrable f (visitationMeasure P γ ρ π) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable B (Filter.Eventually.of_forall hf_bound)
  rw [visitationMeasure_eq_bind_policyActionMeasure P γ ρ π hπ_meas] at hf_int ⊢
  rw [Measure.integral_bind (measurable_policyActionMeasure π hπ_meas).aemeasurable hf_int]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦
    integral_policyActionMeasure π s hf_meas)

omit [MeasurableSingletonClass A] in
private theorem integral_stateVisitationMeasure_real (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal))
    {f : S → ℝ} (hf_meas : Measurable f) {B : ℝ} (hf_bound : ∀ s, |f s| ≤ B) :
    ∫ s, f s ∂(stateVisitationMeasure P γ ρ π) =
      (1 - γ) * ∑' t : ℕ, γ ^ t * ∫ s₀, (∫ s, f s ∂(stateDist P π t s₀)) ∂ρ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have : IsProbabilityMeasure (stateVisitationMeasure P γ ρ π) :=
    isProbabilityMeasure_stateVisitationMeasure P hγ0 hγ1 ρ π hπ_meas
  have hf_int : Integrable f (stateVisitationMeasure P γ ρ π) :=
    integrable_of_abs_le _ hf_meas hf_bound
  have hf_t : ∀ t : ℕ, ∫ s, f s ∂(ρ.bind (stateDist P π t)) =
      ∫ s₀, (∫ s, f s ∂(stateDist P π t s₀)) ∂ρ := fun t ↦ by
    have := isProbabilityMeasure_bind_stateDist P ρ π hπ_meas t
    exact Measure.integral_bind (measurable_stateDist P π hπ_meas t).aemeasurable
      (integrable_of_abs_le _ hf_meas hf_bound)
  have hsum : Summable fun t : ℕ ↦ γ ^ t * ∫ s₀, (∫ s, f s ∂(stateDist P π t s₀)) ∂ρ := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ0 hγ1).mul_right (max B 0))
      fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ0 t)
    refine abs_integral_le_of_abs_le ρ fun s₀ ↦ ?_
    have : IsProbabilityMeasure (stateDist P π t s₀) :=
      isProbabilityMeasure_stateDist P π hπ_meas t s₀
    exact abs_integral_le_of_abs_le (stateDist P π t s₀) fun s ↦
      (hf_bound s).trans (le_max_left _ _)
  rw [stateVisitationMeasure_def, integral_sum_measure hf_int]
  have hterm : ∀ t : ℕ, ∫ s, f s ∂(ENNReal.ofReal ((1 - γ) * γ ^ t) •
      (ρ.bind (stateDist P π t))) =
      (1 - γ) * (γ ^ t * ∫ s₀, (∫ s, f s ∂(stateDist P π t s₀)) ∂ρ) := fun t ↦ by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (mul_nonneg h1γ.le (pow_nonneg hγ0 t)),
      smul_eq_mul, hf_t t, mul_assoc]
  simp_rw [hterm]
  exact hsum.tsum_mul_left (1 - γ)

omit [MeasurableSingletonClass A] in
/-- Total-variation Lipschitz integral bound at step `t`:
`|∫ s, f s ∂(stateDist P (π θ₁) t s₀) - ∫ s, f s ∂(stateDist P (π θ₂) t s₀)| ≤
t * G * ‖θ₁ - θ₂‖ * B`. -/
theorem abs_integral_stateDist_sub_le (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {G : ℝ}
    {π : EuclideanSpace ℝ (Fin d) → S → PMF A}
    {score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)}
    (hπ_meas : ∀ θ a, Measurable (fun s ↦ (π θ s a).toReal))
    (hgrad : ∀ θ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal)
      (innerSL ℝ ((π θ s a).toReal • score θ s a)) θ)
    (hG : ∀ θ s a, ‖score θ s a‖ ≤ G) {f : S → ℝ} (hf : Measurable f) {B : ℝ}
    (hfB : ∀ s, |f s| ≤ B) (t : ℕ) (s₀ : S) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    |∫ s, f s ∂(stateDist P (π θ₁) t s₀) - ∫ s, f s ∂(stateDist P (π θ₂) t s₀)| ≤
      (t : ℝ) * G * ‖θ₁ - θ₂‖ * B := by
  let : Fintype A := Fintype.ofFinite A
  induction t generalizing s₀ with
  | zero => simp
  | succ k ih =>
    have hB0 : 0 ≤ B := (abs_nonneg (f s₀)).trans (hfB s₀)
    obtain ⟨a_w, _⟩ := (π θ₁ s₀).support_nonempty
    have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG θ₁ s₀ a_w)
    let g₁ (s₁ : S) : ℝ := ∫ s, f s ∂(stateDist P (π θ₁) k s₁)
    let g₂ (s₁ : S) : ℝ := ∫ s, f s ∂(stateDist P (π θ₂) k s₁)
    have hg_meas : ∀ θ, Measurable (fun s₁ ↦ ∫ s, f s ∂(stateDist P (π θ) k s₁)) := fun θ ↦
      (hf.stronglyMeasurable.integral_kernel
        (κ := ⟨stateDist P (π θ) k, measurable_stateDist P (π θ) (hπ_meas θ) k⟩)).measurable
    have hg_bound : ∀ θ s₁, |∫ s, f s ∂(stateDist P (π θ) k s₁)| ≤ B := fun θ s₁ ↦ by
      have : IsProbabilityMeasure (stateDist P (π θ) k s₁) :=
        isProbabilityMeasure_stateDist P (π θ) (hπ_meas θ) k s₁
      exact abs_integral_le_of_abs_le (stateDist P (π θ) k s₁) hfB
    have hexpand : ∀ θ, ∫ s, f s ∂(stateDist P (π θ) (k + 1) s₀) =
        ∑ a : A, (π θ s₀ a).toReal * ∫ s₁, (∫ s, f s ∂(stateDist P (π θ) k s₁)) ∂(P (s₀, a)) :=
      fun θ ↦ by
        have hprob_succ : IsProbabilityMeasure (stateDist P (π θ) (k + 1) s₀) :=
          isProbabilityMeasure_stateDist P (π θ) (hπ_meas θ) (k + 1) s₀
        have hf_int : Integrable f ((stepStateMeasure P (π θ) s₀).bind (stateDist P (π θ) k)) := by
          rw [← stateDist_succ_eq_first_step P (π θ) (hπ_meas θ) k s₀]
          exact integrable_of_abs_le _ hf hfB
        have hstep_int : Integrable (fun s₁ ↦ ∫ s, f s ∂(stateDist P (π θ) k s₁))
            (stepStateMeasure P (π θ) s₀) :=
          Measure.integrable_integral_bind (measurable_stateDist P (π θ) (hπ_meas θ) k) hf_int
        rw [stateDist_succ_eq_first_step P (π θ) (hπ_meas θ) k s₀,
          Measure.integral_bind (measurable_stateDist P (π θ) (hπ_meas θ) k).aemeasurable hf_int,
          integral_stepStateMeasure P (π θ) s₀ hstep_int]
        simp only [smul_eq_mul]
    rw [hexpand θ₁, hexpand θ₂]
    have hsplit : ∑ a : A, (π θ₁ s₀ a).toReal * ∫ s₁, g₁ s₁ ∂(P (s₀, a)) -
          ∑ a : A, (π θ₂ s₀ a).toReal * ∫ s₁, g₂ s₁ ∂(P (s₀, a)) =
        ∑ a : A, (π θ₁ s₀ a).toReal *
          (∫ s₁, g₁ s₁ ∂(P (s₀, a)) - ∫ s₁, g₂ s₁ ∂(P (s₀, a))) +
        ∑ a : A, ((π θ₁ s₀ a).toReal - (π θ₂ s₀ a).toReal) * ∫ s₁, g₂ s₁ ∂(P (s₀, a)) := by
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h1 : |∑ a : A, (π θ₁ s₀ a).toReal *
        (∫ s₁, g₁ s₁ ∂(P (s₀, a)) - ∫ s₁, g₂ s₁ ∂(P (s₀, a)))| ≤
        (k : ℝ) * G * ‖θ₁ - θ₂‖ * B := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun a _ ↦ ?_).trans
        (sum_pmf_mul_le (π θ₁ s₀) ((k : ℝ) * G * ‖θ₁ - θ₂‖ * B) fun _ ↦ le_rfl)
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [← integral_sub (integrable_of_abs_le _ (hg_meas θ₁) (hg_bound θ₁))
        (integrable_of_abs_le _ (hg_meas θ₂) (hg_bound θ₂))]
      exact abs_integral_le_of_abs_le (P (s₀, a)) ih
    have h2 : |∑ a : A, ((π θ₁ s₀ a).toReal - (π θ₂ s₀ a).toReal) * ∫ s₁, g₂ s₁ ∂(P (s₀, a))| ≤
        G * ‖θ₁ - θ₂‖ * B := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm2 : ∀ a : A,
          |((π θ₁ s₀ a).toReal - (π θ₂ s₀ a).toReal) * ∫ s₁, g₂ s₁ ∂(P (s₀, a))| ≤
            |(π θ₁ s₀ a).toReal - (π θ₂ s₀ a).toReal| * B := fun a ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_integral_le_of_abs_le (P (s₀, a)) (hg_bound θ₂)) (abs_nonneg _)
      exact ((Finset.sum_le_sum fun a _ ↦ hterm2 a).trans_eq (Finset.sum_mul _ _ _).symm).trans
        (mul_le_mul_of_nonneg_right (sum_abs_policy_sub_le hgrad hG s₀ θ₁ θ₂) hB0)
    rw [hsplit]
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by push_cast; ring))

omit [MeasurableSingletonClass A] in
/-- Total-variation Lipschitz integral bound for the discounted state visitation measure:
`|∫ s, f s ∂(stateVisitationMeasure P γ ρ (π θ₁)) -
  ∫ s, f s ∂(stateVisitationMeasure P γ ρ (π θ₂))| ≤ (G / (1 - γ)) * ‖θ₁ - θ₂‖ * B`. -/
theorem abs_integral_stateVisitationMeasure_sub_le (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {γ G : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    {π : EuclideanSpace ℝ (Fin d) → S → PMF A}
    {score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)}
    (hπ_meas : ∀ θ a, Measurable (fun s ↦ (π θ s a).toReal))
    (hgrad : ∀ θ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal)
      (innerSL ℝ ((π θ s a).toReal • score θ s a)) θ)
    (hG : ∀ θ s a, ‖score θ s a‖ ≤ G) {f : S → ℝ} (hf : Measurable f) {B : ℝ}
    (hfB : ∀ s, |f s| ≤ B) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    |∫ s, f s ∂(stateVisitationMeasure P γ ρ (π θ₁)) -
      ∫ s, f s ∂(stateVisitationMeasure P γ ρ (π θ₂))| ≤ (G / (1 - γ)) * ‖θ₁ - θ₂‖ * B := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  obtain ⟨s_w⟩ := Measure.nonempty_of_neZero ρ
  have hB0 : 0 ≤ B := (abs_nonneg (f s_w)).trans (hfB s_w)
  obtain ⟨a_w, _⟩ := (π θ₁ s_w).support_nonempty
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG θ₁ s_w a_w)
  have hS1 := hasSum_geom_mul_add_one hγ0 hγ1
  let I (θ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (s₀ : S) : ℝ :=
    ∫ s, f s ∂(stateDist P (π θ) t s₀)
  have hI_meas : ∀ θ t, Measurable (I θ t) := fun θ t ↦
    (hf.stronglyMeasurable.integral_kernel
      (κ := ⟨stateDist P (π θ) t, measurable_stateDist P (π θ) (hπ_meas θ) t⟩)).measurable
  have hI_bound : ∀ θ t s₀, |I θ t s₀| ≤ B := fun θ t s₀ ↦ by
    have : IsProbabilityMeasure (stateDist P (π θ) t s₀) :=
      isProbabilityMeasure_stateDist P (π θ) (hπ_meas θ) t s₀
    exact abs_integral_le_of_abs_le (stateDist P (π θ) t s₀) hfB
  have hI_int : ∀ θ t, Integrable (I θ t) ρ := fun θ t ↦
    integrable_of_abs_le ρ (hI_meas θ t) (hI_bound θ t)
  have hsum_I : ∀ θ, Summable fun t : ℕ ↦ γ ^ t * ∫ s₀, I θ t s₀ ∂ρ := fun θ ↦ by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ0 hγ1).mul_right B) fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
    exact mul_le_mul_of_nonneg_left (abs_integral_le_of_abs_le ρ (hI_bound θ t)) (pow_nonneg hγ0 t)
  rw [integral_stateVisitationMeasure_real P hγ0 hγ1 ρ (π θ₁) (hπ_meas θ₁) hf hfB,
    integral_stateVisitationMeasure_real P hγ0 hγ1 ρ (π θ₂) (hπ_meas θ₂) hf hfB,
    ← mul_sub, abs_mul, abs_of_pos h1γ, ← (hsum_I θ₁).tsum_sub (hsum_I θ₂)]
  have hbound : ∀ t : ℕ, |γ ^ t * ∫ s₀, I θ₁ t s₀ ∂ρ - γ ^ t * ∫ s₀, I θ₂ t s₀ ∂ρ| ≤
      (γ ^ t * ((t : ℝ) + 1)) * (G * ‖θ₁ - θ₂‖ * B) := fun t ↦ by
    rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t),
      ← integral_sub (hI_int θ₁ t) (hI_int θ₂ t)]
    have hρ_le : |∫ s₀, (I θ₁ t s₀ - I θ₂ t s₀) ∂ρ| ≤ (t : ℝ) * G * ‖θ₁ - θ₂‖ * B :=
      abs_integral_le_of_abs_le ρ fun s₀ ↦
        abs_integral_stateDist_sub_le P hπ_meas hgrad hG hf hfB t s₀ θ₁ θ₂
    calc γ ^ t * |∫ s₀, (I θ₁ t s₀ - I θ₂ t s₀) ∂ρ|
        ≤ γ ^ t * (((t : ℝ) + 1) * G * ‖θ₁ - θ₂‖ * B) :=
          mul_le_mul_of_nonneg_left (hρ_le.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hG0)
              (norm_nonneg _)) hB0)) (pow_nonneg hγ0 t)
      _ = (γ ^ t * ((t : ℝ) + 1)) * (G * ‖θ₁ - θ₂‖ * B) := by ring
  calc (1 - γ) * |∑' t : ℕ, (γ ^ t * ∫ s₀, I θ₁ t s₀ ∂ρ - γ ^ t * ∫ s₀, I θ₂ t s₀ ∂ρ)|
      ≤ (1 - γ) * ∑' t : ℕ, (γ ^ t * ((t : ℝ) + 1)) * (G * ‖θ₁ - θ₂‖ * B) :=
        mul_le_mul_of_nonneg_left
          (abs_tsum_le_of_le (hS1.summable.mul_right (G * ‖θ₁ - θ₂‖ * B)) hbound) h1γ.le
    _ = (G / (1 - γ)) * ‖θ₁ - θ₂‖ * B := by
        rw [tsum_mul_right, hS1.tsum_eq]; field_simp [h1γ.ne']

omit [MeasurableSingletonClass A] in
private theorem abs_integral_stateActionDist_sub_le (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {G : ℝ}
    {π : EuclideanSpace ℝ (Fin d) → S → PMF A}
    {score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)}
    (hπ_meas : ∀ θ a, Measurable (fun s ↦ (π θ s a).toReal))
    (hgrad : ∀ θ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal)
      (innerSL ℝ ((π θ s a).toReal • score θ s a)) θ)
    (hG : ∀ θ s a, ‖score θ s a‖ ≤ G) {f : S × A → ℝ} (hf : Measurable f) {B : ℝ}
    (hfB : ∀ p, |f p| ≤ B) (t : ℕ) (s₀ : S) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    |∫ p, f p ∂(stateActionDist P (π θ₁) t s₀) -
      ∫ p, f p ∂(stateActionDist P (π θ₂) t s₀)| ≤
      ((t : ℝ) + 1) * G * ‖θ₁ - θ₂‖ * B := by
  obtain ⟨a_w, _⟩ := (π θ₁ s₀).support_nonempty
  let : Fintype A := Fintype.ofFinite A
  have hB0 : 0 ≤ B := (abs_nonneg (f (s₀, a_w))).trans (hfB (s₀, a_w))
  let g₁ (s : S) : ℝ := ∑ a : A, (π θ₁ s a).toReal * f (s, a)
  let g₂ (s : S) : ℝ := ∑ a : A, (π θ₂ s a).toReal * f (s, a)
  have hg_meas : ∀ θ, Measurable (fun s ↦ ∑ a : A, (π θ s a).toReal * f (s, a)) := fun θ ↦
    Finset.measurable_fun_sum _ fun a _ ↦
      (hπ_meas θ a).mul (hf.comp (measurable_id.prodMk measurable_const))
  have hg_bound : ∀ θ s, |∑ a : A, (π θ s a).toReal * f (s, a)| ≤ B := fun θ s ↦
    calc |∑ a : A, (π θ s a).toReal * f (s, a)|
        ≤ ∑ a : A, |(π θ s a).toReal * f (s, a)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : A, (π θ s a).toReal * B := Finset.sum_le_sum fun a _ ↦ by
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left (hfB (s, a)) ENNReal.toReal_nonneg
      _ = B := by rw [← Finset.sum_mul, sum_pmf_toReal, one_mul]
  have hdis : ∀ θ, ∫ p, f p ∂(stateActionDist P (π θ) t s₀) =
      ∫ s, (∑ a : A, (π θ s a).toReal * f (s, a)) ∂(stateDist P (π θ) t s₀) := fun θ ↦ by
    have : IsProbabilityMeasure (stateActionDist P (π θ) t s₀) :=
      isProbabilityMeasure_stateActionDist P (π θ) (hπ_meas θ) t s₀
    simpa only [smul_eq_mul] using
      integral_stateActionDist P (π θ) (hπ_meas θ) t s₀ hf.stronglyMeasurable
        (integrable_of_abs_le _ hf hfB)
  rw [hdis θ₁, hdis θ₂]
  have hsplit : ∫ s, g₁ s ∂(stateDist P (π θ₁) t s₀) - ∫ s, g₂ s ∂(stateDist P (π θ₂) t s₀) =
      (∫ s, g₁ s ∂(stateDist P (π θ₁) t s₀) - ∫ s, g₁ s ∂(stateDist P (π θ₂) t s₀)) +
        (∫ s, g₁ s ∂(stateDist P (π θ₂) t s₀) - ∫ s, g₂ s ∂(stateDist P (π θ₂) t s₀)) := by
    ring
  have h1 := abs_integral_stateDist_sub_le P hπ_meas hgrad hG (hg_meas θ₁) (hg_bound θ₁) t s₀ θ₁ θ₂
  have h2 : |∫ s, g₁ s ∂(stateDist P (π θ₂) t s₀) - ∫ s, g₂ s ∂(stateDist P (π θ₂) t s₀)| ≤
      G * ‖θ₁ - θ₂‖ * B := by
    have : IsProbabilityMeasure (stateDist P (π θ₂) t s₀) :=
      isProbabilityMeasure_stateDist P (π θ₂) (hπ_meas θ₂) t s₀
    rw [← integral_sub (integrable_of_abs_le _ (hg_meas θ₁) (hg_bound θ₁))
      (integrable_of_abs_le _ (hg_meas θ₂) (hg_bound θ₂))]
    refine abs_integral_le_of_abs_le (stateDist P (π θ₂) t s₀) fun s ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ a : A, |(π θ₁ s a).toReal * f (s, a) - (π θ₂ s a).toReal * f (s, a)| ≤
        |(π θ₁ s a).toReal - (π θ₂ s a).toReal| * B := fun a ↦ by
      rw [← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hfB (s, a)) (abs_nonneg _)
    exact ((Finset.sum_le_sum fun a _ ↦ hterm a).trans_eq (Finset.sum_mul _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right (sum_abs_policy_sub_le hgrad hG s θ₁ θ₂) hB0)
  rw [hsplit]
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

omit [MeasurableSingletonClass A] in
/-- Total-variation Lipschitz integral bound for the discounted state-action visitation measure:
`|∫ p, f p ∂(visitationMeasure P γ ρ (π θ₁)) -
  ∫ p, f p ∂(visitationMeasure P γ ρ (π θ₂))| ≤ (G / (1 - γ)) * ‖θ₁ - θ₂‖ * B`. -/
theorem abs_integral_visitationMeasure_sub_le (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {γ G : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    {π : EuclideanSpace ℝ (Fin d) → S → PMF A}
    {score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)}
    (hπ_meas : ∀ θ a, Measurable (fun s ↦ (π θ s a).toReal))
    (hgrad : ∀ θ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal)
      (innerSL ℝ ((π θ s a).toReal • score θ s a)) θ)
    (hG : ∀ θ s a, ‖score θ s a‖ ≤ G) {f : S × A → ℝ} (hf : Measurable f) {B : ℝ}
    (hfB : ∀ p, |f p| ≤ B) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    |∫ p, f p ∂(visitationMeasure P γ ρ (π θ₁)) -
      ∫ p, f p ∂(visitationMeasure P γ ρ (π θ₂))| ≤ (G / (1 - γ)) * ‖θ₁ - θ₂‖ * B := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  obtain ⟨s_w⟩ := Measure.nonempty_of_neZero ρ
  obtain ⟨a_w, _⟩ := (π θ₁ s_w).support_nonempty
  have hB0 : 0 ≤ B := (abs_nonneg (f (s_w, a_w))).trans (hfB (s_w, a_w))
  have hS1 := hasSum_geom_mul_add_one hγ0 hγ1
  let I (θ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (s₀ : S) : ℝ :=
    ∫ p, f p ∂(stateActionDist P (π θ) t s₀)
  have hI_meas : ∀ θ t, Measurable (I θ t) := fun θ t ↦ by
    let κ : ProbabilityTheory.Kernel S (S × A) :=
      ⟨stateActionDist P (π θ) t, measurable_stateActionDist P (π θ) (hπ_meas θ) t⟩
    exact (hf.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hI_bound : ∀ θ t s₀, |I θ t s₀| ≤ B := fun θ t s₀ ↦ by
    have : IsProbabilityMeasure (stateActionDist P (π θ) t s₀) :=
      isProbabilityMeasure_stateActionDist P (π θ) (hπ_meas θ) t s₀
    exact abs_integral_le_of_abs_le (stateActionDist P (π θ) t s₀) hfB
  have hI_int : ∀ θ t, Integrable (I θ t) ρ := fun θ t ↦
    integrable_of_abs_le ρ (hI_meas θ t) (hI_bound θ t)
  have hsum_I : ∀ θ, Summable fun t : ℕ ↦ γ ^ t * ∫ s₀, I θ t s₀ ∂ρ := fun θ ↦ by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ0 hγ1).mul_right B) fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
    exact mul_le_mul_of_nonneg_left (abs_integral_le_of_abs_le ρ (hI_bound θ t)) (pow_nonneg hγ0 t)
  rw [integral_visitationMeasure_real P hγ0 hγ1 ρ (π θ₁) (hπ_meas θ₁) hf hfB,
    integral_visitationMeasure_real P hγ0 hγ1 ρ (π θ₂) (hπ_meas θ₂) hf hfB,
    ← mul_sub, abs_mul, abs_of_pos h1γ, ← (hsum_I θ₁).tsum_sub (hsum_I θ₂)]
  have hbound : ∀ t : ℕ, |γ ^ t * ∫ s₀, I θ₁ t s₀ ∂ρ - γ ^ t * ∫ s₀, I θ₂ t s₀ ∂ρ| ≤
      (γ ^ t * ((t : ℝ) + 1)) * (G * ‖θ₁ - θ₂‖ * B) := fun t ↦ by
    rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t),
      ← integral_sub (hI_int θ₁ t) (hI_int θ₂ t)]
    calc γ ^ t * |∫ s₀, (I θ₁ t s₀ - I θ₂ t s₀) ∂ρ|
        ≤ γ ^ t * (((t : ℝ) + 1) * G * ‖θ₁ - θ₂‖ * B) :=
          mul_le_mul_of_nonneg_left (abs_integral_le_of_abs_le ρ fun s₀ ↦
            abs_integral_stateActionDist_sub_le P hπ_meas hgrad hG hf hfB t s₀ θ₁ θ₂)
            (pow_nonneg hγ0 t)
      _ = (γ ^ t * ((t : ℝ) + 1)) * (G * ‖θ₁ - θ₂‖ * B) := by ring
  calc (1 - γ) * |∑' t : ℕ, (γ ^ t * ∫ s₀, I θ₁ t s₀ ∂ρ - γ ^ t * ∫ s₀, I θ₂ t s₀ ∂ρ)|
      ≤ (1 - γ) * ∑' t : ℕ, (γ ^ t * ((t : ℝ) + 1)) * (G * ‖θ₁ - θ₂‖ * B) :=
        mul_le_mul_of_nonneg_left
          (abs_tsum_le_of_le (hS1.summable.mul_right (G * ‖θ₁ - θ₂‖ * B)) hbound) h1γ.le
    _ = (G / (1 - γ)) * ‖θ₁ - θ₂‖ * B := by
        rw [tsum_mul_right, hS1.tsum_eq]; field_simp [h1γ.ne']


/-- Policy Gradient Theorem: the expected discounted return `θ ↦ expectedReturn P r γ ρ (π θ)`
has Fréchet derivative given by `innerSL ℝ` applied to
`policyGradFromVisitation γ (visitationMeasure P γ ρ (π θ)) (advantage P r γ (π θ)) (score θ)`. -/
theorem hasFDerivAt_expectedReturn (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {r : S → A → ℝ} {G R γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    {π : EuclideanSpace ℝ (Fin d) → S → PMF A}
    {score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)}
    (hπ_meas : ∀ θ a, Measurable (fun s ↦ (π θ s a).toReal))
    (hscore_meas : ∀ θ a, Measurable (fun s ↦ score θ s a))
    (hgrad : ∀ θ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal)
      (innerSL ℝ ((π θ s a).toReal • score θ s a)) θ)
    (hG : ∀ θ s a, ‖score θ s a‖ ≤ G) (θ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun θ' ↦ expectedReturn P r γ ρ (π θ'))
      (innerSL ℝ (policyGradFromVisitation γ (visitationMeasure P γ ρ (π θ))
        (advantage P r γ (π θ)) (score θ))) θ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  let : Fintype A := Fintype.ofFinite A
  obtain ⟨s_w⟩ := Measure.nonempty_of_neZero ρ
  obtain ⟨a_w, _⟩ := (π θ s_w).support_nonempty
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG θ s_w a_w)
  have hR0 : 0 ≤ R := (hr0 s_w a_w).trans (hrR s_w a_w)
  let adv := advantage P r γ (π θ)
  let ν (θ' : EuclideanSpace ℝ (Fin d)) := visitationMeasure P γ ρ (π θ')
  let dsv (θ' : EuclideanSpace ℝ (Fin d)) := stateVisitationMeasure P γ ρ (π θ')
  let ia (θ' : EuclideanSpace ℝ (Fin d)) (s : S) : ℝ :=
    ∑ a : A, ((π θ' s a).toReal - (π θ s a).toReal) * adv s a
  let linPart (θ' : EuclideanSpace ℝ (Fin d)) : ℝ := expectedReturn P r γ ρ (π θ) +
    (1 - γ)⁻¹ * ∫ s : S, (∑ a : A, (π θ' s a).toReal * adv s a) ∂(dsv θ)
  let remPart (θ' : EuclideanSpace ℝ (Fin d)) : ℝ :=
    (1 - γ)⁻¹ * (∫ s : S, ia θ' s ∂(dsv θ') - ∫ s : S, ia θ' s ∂(dsv θ))
  have hadv_joint : Measurable (fun p : S × A ↦ adv p.1 p.2) :=
    measurable_advantage P hγ0 hγ1 hr0 hrR hr_meas (π θ) (hπ_meas θ)
  have hadv_meas : ∀ a : A, Measurable (fun s ↦ adv s a) :=
    fun a ↦ hadv_joint.comp (measurable_id.prodMk measurable_const)
  have hadv_bound : ∀ s a, |adv s a| ≤ R / (1 - γ) :=
    abs_advantage_le P hγ0 hγ1 hr0 hrR hr_meas (π θ) (hπ_meas θ)
  have hadv_zero := sum_policy_advantage_eq_zero P hγ0 hγ1 hr0 hrR hr_meas (π θ) (hπ_meas θ)
  have hia_eq : ∀ θ' s, ia θ' s = ∑ a : A, (π θ' s a).toReal * adv s a := fun θ' s ↦ by
    dsimp only [ia]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, hadv_zero s, sub_zero]
  have hdecomp : (fun θ' ↦ expectedReturn P r γ ρ (π θ')) = linPart + remPart := by
    ext θ'
    simp only [Pi.add_apply, linPart, remPart]
    have hpdl := expectedReturn_sub_eq_visitation_advantage P hγ0 hγ1 hr0 hrR hr_meas ρ
      (π θ') (π θ) (hπ_meas θ') (hπ_meas θ)
    have hdis := integral_visitationMeasure_eq_state P hγ0 hγ1 ρ (π θ') (hπ_meas θ')
      hadv_joint.stronglyMeasurable (B := R / (1 - γ)) fun p ↦ hadv_bound p.1 p.2
    simp_rw [smul_eq_mul, ← hia_eq θ'] at hdis
    have hsum_eq : ∫ p : S × A, adv p.1 p.2 ∂(ν θ') =
        (∫ s : S, (∑ a : A, (π θ' s a).toReal * adv s a) ∂(dsv θ)) +
          (∫ s : S, ia θ' s ∂(dsv θ') - ∫ s : S, ia θ' s ∂(dsv θ)) := by
      simp_rw [← hia_eq θ']
      dsimp only [ν, dsv]
      linarith [hdis]
    dsimp only [ν, adv] at hsum_eq
    rw [hsum_eq, mul_add] at hpdl
    linarith
  have hlin_deriv : HasFDerivAt linPart
      (innerSL ℝ (policyGradFromVisitation γ (ν θ) adv (score θ))) θ := by
    have : IsProbabilityMeasure (dsv θ) :=
      isProbabilityMeasure_stateVisitationMeasure P hγ0 hγ1 ρ (π θ) (hπ_meas θ)
    let Φ (θ' : EuclideanSpace ℝ (Fin d)) (s : S) : ℝ :=
      ∑ a : A, (π θ' s a).toReal * adv s a
    let g (θ' : EuclideanSpace ℝ (Fin d)) (s : S) : EuclideanSpace ℝ (Fin d) :=
      ∑ a : A, ((π θ' s a).toReal * adv s a) • score θ' s a
    let Φ' (θ' : EuclideanSpace ℝ (Fin d)) (s : S) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
      innerSL ℝ (g θ' s)
    have hΦ_meas : ∀ θ', Measurable (Φ θ') := fun θ' ↦
      Finset.measurable_fun_sum _ fun a _ ↦ (hπ_meas θ' a).mul (hadv_meas a)
    have hΦ_int : Integrable (Φ θ) (dsv θ) := by
      refine integrable_of_abs_le (dsv θ) (hΦ_meas θ) (B := R / (1 - γ)) fun s ↦ ?_
      calc |Φ θ s| ≤ ∑ a : A, |(π θ s a).toReal * adv s a| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ a : A, (π θ s a).toReal * |adv s a| := Finset.sum_congr rfl fun a _ ↦ by
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        _ ≤ R / (1 - γ) := sum_pmf_mul_le (π θ s) (R / (1 - γ)) fun a ↦ hadv_bound s a
    have hg_meas : Measurable (g θ) :=
      Finset.measurable_fun_sum _ fun a _ ↦
        ((hπ_meas θ a).mul (hadv_meas a)).smul (hscore_meas θ a)
    have hg_bound : ∀ θ' s, ‖g θ' s‖ ≤ G * (R / (1 - γ)) := fun θ' s ↦ by
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun a _ ↦ ?_).trans
        (sum_pmf_mul_le (π θ' s) (G * (R / (1 - γ))) fun _ ↦ le_rfl)
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul (hadv_bound s a) (hG θ' s a) (norm_nonneg _) (by positivity)).trans_eq
          (mul_comm _ _)) ENNReal.toReal_nonneg
    have hg_int : Integrable (g θ) (dsv θ) :=
      Integrable.of_bound hg_meas.aestronglyMeasurable (G * (R / (1 - γ)))
        (Filter.Eventually.of_forall (hg_bound θ))
    have hΦ'_meas : AEStronglyMeasurable (Φ' θ) (dsv θ) :=
      ((innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ] _).continuous.comp_stronglyMeasurable
        hg_meas.stronglyMeasurable).aestronglyMeasurable
    have h_bound : ∀ᵐ s ∂(dsv θ), ∀ θ' ∈ Set.univ, ‖Φ' θ' s‖ ≤ G * (R / (1 - γ)) :=
      Filter.Eventually.of_forall fun s θ' _ ↦ by
        dsimp only [Φ']
        rw [innerSL_apply_norm]
        exact hg_bound θ' s
    have h_diff : ∀ᵐ s ∂(dsv θ), ∀ θ' ∈ Set.univ,
        HasFDerivAt (fun θ'' ↦ Φ θ'' s) (Φ' θ' s) θ' :=
      Filter.Eventually.of_forall fun s θ' _ ↦
        hasFDerivAt_finset_sum Finset.univ fun a _ ↦ by
          have hp := (hgrad θ' s a).mul_const (adv s a)
          rwa [← map_smul (innerSL ℝ), smul_smul, mul_comm (adv s a)] at hp
    have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem
      (Filter.Eventually.of_forall fun θ' ↦ (hΦ_meas θ').aestronglyMeasurable)
      hΦ_int hΦ'_meas h_bound (integrable_const _) h_diff
    rw [ContinuousLinearMap.integral_comp_comm (innerSL ℝ) hg_int] at hderiv
    have hvis_eq : ∫ p : S × A, adv p.1 p.2 • score θ p.1 p.2 ∂(ν θ) =
        ∫ s : S, g θ s ∂(dsv θ) := by
      have hf_meas : Measurable (fun p : S × A ↦ adv p.1 p.2 • score θ p.1 p.2) :=
        measurable_uncurry_of_forall fun a ↦ (hadv_meas a).smul (hscore_meas θ a)
      have hdis := integral_visitationMeasure_eq_state P hγ0 hγ1 ρ (π θ) (hπ_meas θ)
        hf_meas.stronglyMeasurable (B := (R / (1 - γ)) * G) fun p ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hadv_bound p.1 p.2) (hG θ p.1 p.2) (norm_nonneg _) (by positivity)
      simpa only [g, smul_smul, mul_comm ((π θ _ _).toReal)] using hdis
    have hmul := hderiv.const_mul (1 - γ)⁻¹
    rw [← map_smul (innerSL ℝ), ← hvis_eq, ← policyGradFromVisitation_def] at hmul
    exact hmul.const_add (expectedReturn P r γ ρ (π θ))
  have hrem_deriv : HasFDerivAt remPart (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) θ := by
    refine hasFDerivAt_of_abs_sub_le_sq (C := G ^ 2 * R / (1 - γ) ^ 3) (by positivity) fun θ' ↦ ?_
    have hrem0 : remPart θ = 0 := by dsimp only [remPart]; simp
    simp only [hrem0, sub_zero, zero_apply]
    dsimp only [remPart]
    rw [abs_mul, abs_of_pos (inv_pos.mpr h1γ)]
    have hia_meas : Measurable (ia θ') :=
      Finset.measurable_fun_sum _ fun a _ ↦ ((hπ_meas θ' a).sub (hπ_meas θ a)).mul (hadv_meas a)
    have hia_bound : ∀ s : S, |ia θ' s| ≤ (G * ‖θ' - θ‖) * (R / (1 - γ)) := fun s ↦ by
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)).trans
        ((Finset.sum_mul _ _ _).symm.trans_le
          (mul_le_mul_of_nonneg_right (sum_abs_policy_sub_le hgrad hG s θ' θ) (by positivity)))
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hadv_bound s a) (abs_nonneg _)
    have htv := abs_integral_stateVisitationMeasure_sub_le P hγ0 hγ1 ρ hπ_meas hgrad hG
      hia_meas hia_bound θ' θ
    exact (mul_le_mul_of_nonneg_left htv (inv_nonneg.mpr h1γ.le)).trans_eq
      (by field_simp [h1γ.ne'])
  rw [hdecomp]
  simpa only [add_zero, ν, adv] using hlin_deriv.add hrem_deriv

private noncomputable def stepGrad (P : ProbabilityTheory.Kernel (S × A) S) (r : S → A → ℝ)
    (π : EuclideanSpace ℝ (Fin d) → S → PMF A)
    (score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)) :
    ℕ → S → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  | 0, s₀, θ =>
      let _ : Fintype A := Fintype.ofFinite A
      ∑ a : A, ((π θ s₀ a).toReal * r s₀ a) • score θ s₀ a
  | t + 1, s₀, θ =>
      let _ : Fintype A := Fintype.ofFinite A
      ∑ a : A, ((π θ s₀ a).toReal *
          ∫ s₁, stepExpectedReward P r (π θ) t s₁ ∂(P (s₀, a))) • score θ s₀ a +
        ∑ a : A, (π θ s₀ a).toReal • ∫ s₁, stepGrad P r π score t s₁ θ ∂(P (s₀, a))

private theorem measurable_stepGrad (P : ProbabilityTheory.Kernel (S × A) S)
    {r : S → A → ℝ} (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    {π : EuclideanSpace ℝ (Fin d) → S → PMF A}
    {score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)}
    (hπ_meas : ∀ θ a, Measurable (fun s ↦ (π θ s a).toReal))
    (hscore_meas : ∀ θ a, Measurable (fun s ↦ score θ s a)) :
    ∀ (t : ℕ) (θ : EuclideanSpace ℝ (Fin d)), Measurable (fun s₀ ↦ stepGrad P r π score t s₀ θ)
  | 0, θ => by
    let : Fintype A := Fintype.ofFinite A
    exact Finset.measurable_fun_sum _ fun a _ ↦
      ((hπ_meas θ a).mul (hr_meas a)).smul (hscore_meas θ a)
  | t + 1, θ => by
    let : Fintype A := Fintype.ofFinite A
    have ih := measurable_stepGrad P hr_meas hπ_meas hscore_meas t θ
    let κ : A → ProbabilityTheory.Kernel S S := fun a ↦
      ⟨fun s₀ ↦ P (s₀, a), P.measurable.comp (measurable_id.prodMk measurable_const)⟩
    have h1 : Measurable fun s₀ ↦ ∑ a : A, ((π θ s₀ a).toReal *
        ∫ s₁, stepExpectedReward P r (π θ) t s₁ ∂(P (s₀, a))) • score θ s₀ a := by
      refine Finset.measurable_fun_sum _ fun a _ ↦ ?_
      have hV := (measurable_stepExpectedReward P hr_meas (π θ) (hπ_meas θ) t).stronglyMeasurable
      have hint : Measurable fun s₀ ↦ ∫ s₁, stepExpectedReward P r (π θ) t s₁ ∂(P (s₀, a)) :=
        (hV.integral_kernel (κ := κ a)).measurable
      exact ((hπ_meas θ a).mul hint).smul (hscore_meas θ a)
    have h2 : Measurable fun s₀ ↦
        ∑ a : A, (π θ s₀ a).toReal • ∫ s₁, stepGrad P r π score t s₁ θ ∂(P (s₀, a)) := by
      refine Finset.measurable_fun_sum _ fun a _ ↦ ?_
      have hint : Measurable fun s₀ ↦ ∫ s₁, stepGrad P r π score t s₁ θ ∂(P (s₀, a)) :=
        (ih.stronglyMeasurable.integral_kernel (κ := κ a)).measurable
      exact (hπ_meas θ a).smul hint
    exact h1.add h2

private theorem norm_stepGrad_le (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {r : S → A → ℝ} {G R : ℝ}
    (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    {π : EuclideanSpace ℝ (Fin d) → S → PMF A}
    {score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)}
    (hπ_meas : ∀ θ a, Measurable (fun s ↦ (π θ s a).toReal))
    (hG : ∀ θ s a, ‖score θ s a‖ ≤ G) :
    ∀ (t : ℕ) (s₀ : S) (θ : EuclideanSpace ℝ (Fin d)),
      ‖stepGrad P r π score t s₀ θ‖ ≤ ((t : ℝ) + 1) * G * R
  | 0, s₀, θ => by
    let : Fintype A := Fintype.ofFinite A
    obtain ⟨a_w, _⟩ := (π θ s₀).support_nonempty
    have hR0 : 0 ≤ R := (hr0 s₀ a_w).trans (hrR s₀ a_w)
    rw [stepGrad, Nat.cast_zero, zero_add, one_mul]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun a _ ↦ ?_).trans
      (sum_pmf_mul_le (π θ s₀) (G * R) fun _ ↦ le_rfl)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
      abs_of_nonneg (hr0 s₀ a), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul (hrR s₀ a) (hG θ s₀ a) (norm_nonneg _) hR0).trans_eq (mul_comm _ _))
      ENNReal.toReal_nonneg
  | t + 1, s₀, θ => by
    let : Fintype A := Fintype.ofFinite A
    obtain ⟨a_w, _⟩ := (π θ s₀).support_nonempty
    have hR0 : 0 ≤ R := (hr0 s₀ a_w).trans (hrR s₀ a_w)
    rw [stepGrad]
    have h1 : ‖∑ a : A, ((π θ s₀ a).toReal *
        ∫ s₁, stepExpectedReward P r (π θ) t s₁ ∂(P (s₀, a))) • score θ s₀ a‖ ≤ G * R := by
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun a _ ↦ ?_).trans
        (sum_pmf_mul_le (π θ s₀) (G * R) fun _ ↦ le_rfl)
      have hint_le : |∫ s₁, stepExpectedReward P r (π θ) t s₁ ∂(P (s₀, a))| ≤ R :=
        abs_integral_le_of_abs_le (P (s₀, a)) fun s₁ ↦ by
          have hmem := stepExpectedReward_mem_Icc P hr0 hrR hr_meas (π θ) (hπ_meas θ) t s₁
          rw [abs_of_nonneg hmem.1]
          exact hmem.2
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul hint_le (hG θ s₀ a) (norm_nonneg _) hR0).trans_eq (mul_comm _ _))
        ENNReal.toReal_nonneg
    have h2 : ‖∑ a : A, (π θ s₀ a).toReal • ∫ s₁, stepGrad P r π score t s₁ θ ∂(P (s₀, a))‖ ≤
        ((t : ℝ) + 1) * G * R := by
      refine norm_sum_pmf_smul_le (π θ s₀) _ (((t : ℝ) + 1) * G * R) fun a ↦ ?_
      simpa using norm_integral_le_of_norm_le_const (μ := P (s₀, a))
        (Filter.Eventually.of_forall fun s₁ ↦
          norm_stepGrad_le P hr0 hrR hr_meas hπ_meas hG t s₁ θ)
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by push_cast; ring))

private theorem hasFDerivAt_stepExpectedReward (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {r : S → A → ℝ} {G R : ℝ}
    (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    {π : EuclideanSpace ℝ (Fin d) → S → PMF A}
    {score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)}
    (hπ_meas : ∀ θ a, Measurable (fun s ↦ (π θ s a).toReal))
    (hscore_meas : ∀ θ a, Measurable (fun s ↦ score θ s a))
    (hgrad : ∀ θ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal)
      (innerSL ℝ ((π θ s a).toReal • score θ s a)) θ)
    (hG : ∀ θ s a, ‖score θ s a‖ ≤ G) :
    ∀ (t : ℕ) (s₀ : S) (θ : EuclideanSpace ℝ (Fin d)),
      HasFDerivAt (fun θ' ↦ stepExpectedReward P r (π θ') t s₀)
        (innerSL ℝ (stepGrad P r π score t s₀ θ)) θ
  | 0, s₀, θ => by
    let : Fintype A := Fintype.ofFinite A
    rw [show (fun θ' ↦ stepExpectedReward P r (π θ') 0 s₀) =
        fun θ' ↦ ∑ a : A, (π θ' s₀ a).toReal * r s₀ a from
        funext fun θ' ↦ stepExpectedReward_zero P hr_meas (π θ') (hπ_meas θ') s₀]
    rw [stepGrad]
    refine hasFDerivAt_finset_sum Finset.univ fun a _ ↦ ?_
    have ha := (hgrad θ s₀ a).mul_const (r s₀ a)
    rwa [← map_smul (innerSL ℝ), smul_smul, mul_comm (r s₀ a)] at ha
  | t + 1, s₀, θ => by
    let : Fintype A := Fintype.ofFinite A
    rw [show (fun θ' ↦ stepExpectedReward P r (π θ') (t + 1) s₀) = fun θ' ↦
        ∑ a : A, (π θ' s₀ a).toReal * ∫ s₁, stepExpectedReward P r (π θ') t s₁ ∂(P (s₀, a)) from
        funext fun θ' ↦ stepExpectedReward_succ P hr0 hrR hr_meas (π θ') (hπ_meas θ') t s₀]
    have hint_deriv : ∀ a : A, HasFDerivAt
        (fun θ' ↦ ∫ s₁, stepExpectedReward P r (π θ') t s₁ ∂(P (s₀, a)))
        (innerSL ℝ (∫ s₁, stepGrad P r π score t s₁ θ ∂(P (s₀, a)))) θ := fun a ↦ by
      have hF_meas : ∀ᶠ θ' in 𝓝 θ,
          AEStronglyMeasurable (fun s₁ ↦ stepExpectedReward P r (π θ') t s₁) (P (s₀, a)) :=
        Filter.Eventually.of_forall fun θ' ↦
          (measurable_stepExpectedReward P hr_meas (π θ') (hπ_meas θ') t).aestronglyMeasurable
      have hF_int : Integrable (fun s₁ ↦ stepExpectedReward P r (π θ) t s₁) (P (s₀, a)) :=
        integrable_of_abs_le (P (s₀, a))
          (measurable_stepExpectedReward P hr_meas (π θ) (hπ_meas θ) t) fun s₁ ↦ by
            have hmem := stepExpectedReward_mem_Icc P hr0 hrR hr_meas (π θ) (hπ_meas θ) t s₁
            rw [abs_of_nonneg hmem.1]
            exact hmem.2
      have hg_meas : Measurable (fun s₁ ↦ stepGrad P r π score t s₁ θ) :=
        measurable_stepGrad P hr_meas hπ_meas hscore_meas t θ
      have hg_int : Integrable (fun s₁ ↦ stepGrad P r π score t s₁ θ) (P (s₀, a)) :=
        Integrable.of_bound hg_meas.aestronglyMeasurable (((t : ℝ) + 1) * G * R)
          (Filter.Eventually.of_forall fun s₁ ↦
            norm_stepGrad_le P hr0 hrR hr_meas hπ_meas hG t s₁ θ)
      have hF'_meas : AEStronglyMeasurable
          (fun s₁ ↦ (innerSL ℝ (stepGrad P r π score t s₁ θ) :
            EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) (P (s₀, a)) :=
        ((innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ] _).continuous.comp_stronglyMeasurable
          hg_meas.stronglyMeasurable).aestronglyMeasurable
      have h_bound : ∀ᵐ s₁ ∂(P (s₀, a)), ∀ θ' ∈ Set.univ,
          ‖innerSL ℝ (stepGrad P r π score t s₁ θ')‖ ≤ ((t : ℝ) + 1) * G * R :=
        Filter.Eventually.of_forall fun s₁ θ' _ ↦ by
          rw [innerSL_apply_norm]
          exact norm_stepGrad_le P hr0 hrR hr_meas hπ_meas hG t s₁ θ'
      have h_diff : ∀ᵐ s₁ ∂(P (s₀, a)), ∀ θ' ∈ Set.univ,
          HasFDerivAt (fun θ'' ↦ stepExpectedReward P r (π θ'') t s₁)
            (innerSL ℝ (stepGrad P r π score t s₁ θ')) θ' :=
        Filter.Eventually.of_forall fun s₁ θ' _ ↦
          hasFDerivAt_stepExpectedReward P hr0 hrR hr_meas hπ_meas hscore_meas hgrad hG t s₁ θ'
      have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem hF_meas hF_int
        hF'_meas h_bound (integrable_const _) h_diff
      rwa [ContinuousLinearMap.integral_comp_comm (innerSL ℝ) hg_int] at hd
    rw [stepGrad, ← Finset.sum_add_distrib]
    refine hasFDerivAt_finset_sum Finset.univ fun a _ ↦ ?_
    have hmul := (hgrad θ s₀ a).mul (hint_deriv a)
    have hlin : (π θ s₀ a).toReal •
          innerSL ℝ (∫ s₁, stepGrad P r π score t s₁ θ ∂(P (s₀, a))) +
          (∫ s₁, stepExpectedReward P r (π θ) t s₁ ∂(P (s₀, a))) •
            innerSL ℝ ((π θ s₀ a).toReal • score θ s₀ a) =
        innerSL ℝ (((π θ s₀ a).toReal *
            ∫ s₁, stepExpectedReward P r (π θ) t s₁ ∂(P (s₀, a))) • score θ s₀ a +
          (π θ s₀ a).toReal • ∫ s₁, stepGrad P r π score t s₁ θ ∂(P (s₀, a))) := by
      rw [← map_smul (innerSL ℝ), ← map_smul (innerSL ℝ), ← map_add (innerSL ℝ), smul_smul,
        mul_comm ((π θ s₀ a).toReal), add_comm]
    rwa [hlin] at hmul

private theorem norm_stepGrad_sub_le (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {r : S → A → ℝ} {M G R : ℝ}
    (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    {π : EuclideanSpace ℝ (Fin d) → S → PMF A}
    {score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)}
    (hπ_meas : ∀ θ a, Measurable (fun s ↦ (π θ s a).toReal))
    (hscore_meas : ∀ θ a, Measurable (fun s ↦ score θ s a))
    (hgrad : ∀ θ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal)
      (innerSL ℝ ((π θ s a).toReal • score θ s a)) θ)
    (hG : ∀ θ s a, ‖score θ s a‖ ≤ G)
    (hM : ∀ θ₁ θ₂ s a, ‖score θ₁ s a - score θ₂ s a‖ ≤ M * ‖θ₁ - θ₂‖) :
    ∀ (t : ℕ) (s₀ : S) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)),
      ‖stepGrad P r π score t s₀ θ₁ - stepGrad P r π score t s₀ θ₂‖ ≤
        (((t : ℝ) + 1) * M * R + ((t : ℝ) + 1) ^ 2 * G ^ 2 * R) * ‖θ₁ - θ₂‖
  | 0, s₀, θ₁, θ₂ => by
    let : Fintype A := Fintype.ofFinite A
    obtain ⟨a_w, _⟩ := (π θ₁ s₀).support_nonempty
    have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG θ₁ s₀ a_w)
    have hR0 : 0 ≤ R := (hr0 s₀ a_w).trans (hrR s₀ a_w)
    rw [stepGrad, stepGrad, Nat.cast_zero, zero_add, one_mul, one_pow, one_mul,
      ← Finset.sum_sub_distrib]
    have hrew : ∀ a : A, ((π θ₁ s₀ a).toReal * r s₀ a) • score θ₁ s₀ a -
        ((π θ₂ s₀ a).toReal * r s₀ a) • score θ₂ s₀ a =
        r s₀ a • ((π θ₁ s₀ a).toReal • score θ₁ s₀ a -
          (π θ₂ s₀ a).toReal • score θ₂ s₀ a) := fun a ↦ by
      rw [mul_comm _ (r s₀ a), mul_comm _ (r s₀ a), ← smul_smul, ← smul_smul, smul_sub]
    simp_rw [hrew]
    have hsum := sum_pmf_smul_sub_le (π θ₁ s₀) (fun a ↦ (π θ₂ s₀ a).toReal)
      (fun a ↦ score θ₁ s₀ a) (fun a ↦ score θ₂ s₀ a) hG0
      (sum_abs_policy_sub_le hgrad hG s₀ θ₁ θ₂) (fun a ↦ hM θ₁ θ₂ s₀ a) (fun a ↦ hG θ₂ s₀ a)
    calc ‖∑ a : A, r s₀ a • ((π θ₁ s₀ a).toReal • score θ₁ s₀ a -
          (π θ₂ s₀ a).toReal • score θ₂ s₀ a)‖
        ≤ ∑ a : A, ‖r s₀ a • ((π θ₁ s₀ a).toReal • score θ₁ s₀ a -
            (π θ₂ s₀ a).toReal • score θ₂ s₀ a)‖ := norm_sum_le _ _
      _ ≤ ∑ a : A, R * ‖(π θ₁ s₀ a).toReal • score θ₁ s₀ a -
            (π θ₂ s₀ a).toReal • score θ₂ s₀ a‖ := Finset.sum_le_sum fun a _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hr0 s₀ a)]
          exact mul_le_mul_of_nonneg_right (hrR s₀ a) (norm_nonneg _)
      _ = R * ∑ a : A, ‖(π θ₁ s₀ a).toReal • score θ₁ s₀ a -
            (π θ₂ s₀ a).toReal • score θ₂ s₀ a‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ R * (M * ‖θ₁ - θ₂‖ + G * ‖θ₁ - θ₂‖ * G) := mul_le_mul_of_nonneg_left hsum hR0
      _ = (M * R + G ^ 2 * R) * ‖θ₁ - θ₂‖ := by ring
  | t + 1, s₀, θ₁, θ₂ => by
    let : Fintype A := Fintype.ofFinite A
    obtain ⟨a_w, _⟩ := (π θ₁ s₀).support_nonempty
    have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG θ₁ s₀ a_w)
    have hR0 : 0 ≤ R := (hr0 s₀ a_w).trans (hrR s₀ a_w)
    let v (θ : EuclideanSpace ℝ (Fin d)) (a : A) : ℝ :=
      ∫ s₁, stepExpectedReward P r (π θ) t s₁ ∂(P (s₀, a))
    let w (θ : EuclideanSpace ℝ (Fin d)) (a : A) : EuclideanSpace ℝ (Fin d) :=
      ∫ s₁, stepGrad P r π score t s₁ θ ∂(P (s₀, a))
    have hv_le : ∀ θ a, |v θ a| ≤ R := fun θ a ↦
      abs_integral_le_of_abs_le (P (s₀, a)) fun s₁ ↦ by
        have hmem := stepExpectedReward_mem_Icc P hr0 hrR hr_meas (π θ) (hπ_meas θ) t s₁
        rw [abs_of_nonneg hmem.1]
        exact hmem.2
    have hv_sub : ∀ a : A, |v θ₁ a - v θ₂ a| ≤ ((t : ℝ) + 1) * G * R * ‖θ₁ - θ₂‖ := fun a ↦ by
      have hmvt : ∀ s₁ : S, |stepExpectedReward P r (π θ₁) t s₁ -
          stepExpectedReward P r (π θ₂) t s₁| ≤ (((t : ℝ) + 1) * G * R) * ‖θ₁ - θ₂‖ := by
        intro s₁
        have hm := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ)
          (fun θ _ ↦ (hasFDerivAt_stepExpectedReward P hr0 hrR hr_meas hπ_meas hscore_meas
            hgrad hG t s₁ θ).differentiableAt)
          (fun θ _ ↦ by
            rw [(hasFDerivAt_stepExpectedReward P hr0 hrR hr_meas hπ_meas hscore_meas
              hgrad hG t s₁ θ).fderiv, innerSL_apply_norm]
            exact norm_stepGrad_le P hr0 hrR hr_meas hπ_meas hG t s₁ θ)
          convex_univ (Set.mem_univ θ₂) (Set.mem_univ θ₁)
        simpa only [Real.norm_eq_abs] using hm
      have hv_int : ∀ θ, Integrable (stepExpectedReward P r (π θ) t) (P (s₀, a)) := fun θ ↦
        integrable_of_abs_le (P (s₀, a))
          (measurable_stepExpectedReward P hr_meas (π θ) (hπ_meas θ) t) fun s₁ ↦ by
            have hmem := stepExpectedReward_mem_Icc P hr0 hrR hr_meas (π θ) (hπ_meas θ) t s₁
            rw [abs_of_nonneg hmem.1]
            exact hmem.2
      dsimp only [v]
      rw [← integral_sub (hv_int θ₁) (hv_int θ₂)]
      exact abs_integral_le_of_abs_le (P (s₀, a)) hmvt
    have hw_le : ∀ a : A, ‖w θ₂ a‖ ≤ ((t : ℝ) + 1) * G * R := fun a ↦ by
      simpa using norm_integral_le_of_norm_le_const (μ := P (s₀, a))
        (Filter.Eventually.of_forall fun s₁ ↦
          norm_stepGrad_le P hr0 hrR hr_meas hπ_meas hG t s₁ θ₂)
    have hw_sub : ∀ a : A, ‖w θ₁ a - w θ₂ a‖ ≤
        (((t : ℝ) + 1) * M * R + ((t : ℝ) + 1) ^ 2 * G ^ 2 * R) * ‖θ₁ - θ₂‖ := fun a ↦ by
      have hw_int : ∀ θ, Integrable (fun s₁ ↦ stepGrad P r π score t s₁ θ) (P (s₀, a)) :=
        fun θ ↦ Integrable.of_bound
          (measurable_stepGrad P hr_meas hπ_meas hscore_meas t θ).aestronglyMeasurable
          (((t : ℝ) + 1) * G * R) (Filter.Eventually.of_forall fun s₁ ↦
            norm_stepGrad_le P hr0 hrR hr_meas hπ_meas hG t s₁ θ)
      dsimp only [w]
      rw [← integral_sub (hw_int θ₁) (hw_int θ₂)]
      simpa using norm_integral_le_of_norm_le_const (μ := P (s₀, a))
        (Filter.Eventually.of_forall fun s₁ ↦
          norm_stepGrad_sub_le P hr0 hrR hr_meas hπ_meas hscore_meas hgrad hG hM t s₁ θ₁ θ₂)
    have hT1 : ‖∑ a : A, (((π θ₁ s₀ a).toReal * v θ₁ a) • score θ₁ s₀ a -
        ((π θ₂ s₀ a).toReal * v θ₂ a) • score θ₂ s₀ a)‖ ≤
        (M * R + ((t : ℝ) + 2) * G ^ 2 * R) * ‖θ₁ - θ₂‖ := by
      have hrew : ∀ θ a, ((π θ s₀ a).toReal * v θ a) • score θ s₀ a =
          (π θ s₀ a).toReal • (v θ a • score θ s₀ a) := fun θ a ↦ by rw [smul_smul]
      simp_rw [hrew]
      refine (norm_sum_le _ _).trans ?_
      have hsum := sum_pmf_smul_sub_le (π θ₁ s₀) (fun a ↦ (π θ₂ s₀ a).toReal)
        (fun a ↦ v θ₁ a • score θ₁ s₀ a) (fun a ↦ v θ₂ a • score θ₂ s₀ a)
        (B := (M * R + ((t : ℝ) + 1) * G ^ 2 * R) * ‖θ₁ - θ₂‖) (D := R * G) (by positivity)
        (sum_abs_policy_sub_le hgrad hG s₀ θ₁ θ₂) (fun a ↦ ?_) (fun a ↦ ?_)
      · exact hsum.trans_eq (by ring)
      · refine (norm_smul_sub_smul_le _ _ _ _).trans ?_
        exact (add_le_add
          (mul_le_mul (hv_le θ₁ a) (hM θ₁ θ₂ s₀ a) (norm_nonneg _) hR0)
          (mul_le_mul (hv_sub a) (hG θ₂ s₀ a) (norm_nonneg _) (by positivity))).trans_eq
          (by ring)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hv_le θ₂ a) (hG θ₂ s₀ a) (norm_nonneg _) hR0
    have hT2 : ‖∑ a : A, ((π θ₁ s₀ a).toReal • w θ₁ a - (π θ₂ s₀ a).toReal • w θ₂ a)‖ ≤
        (((t : ℝ) + 1) * M * R + (((t : ℝ) + 1) ^ 2 + ((t : ℝ) + 1)) * G ^ 2 * R) *
          ‖θ₁ - θ₂‖ := by
      refine (norm_sum_le _ _).trans ?_
      have hsum := sum_pmf_smul_sub_le (π θ₁ s₀) (fun a ↦ (π θ₂ s₀ a).toReal)
        (w θ₁) (w θ₂) (by positivity) (sum_abs_policy_sub_le hgrad hG s₀ θ₁ θ₂) hw_sub hw_le
      exact hsum.trans_eq (by ring)
    rw [stepGrad, stepGrad, add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact (norm_add_le _ _).trans ((add_le_add hT1 hT2).trans_eq (by push_cast; ring))

/-- `L_J`-smoothness of the expected discounted return: under bounded and `M`-Lipschitz policy
scores and bounded rewards `r(s, a) ∈ [0, R]`, `θ ↦ expectedReturn P r γ ρ (π θ)` satisfies
`TauCeti.HasLipschitzGrad (smoothnessConst M G R γ)` with gradient `policyGradFromVisitation`. -/
theorem hasLipschitzGrad_expectedReturn (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {r : S → A → ℝ} {M G R γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R) (hM0 : 0 ≤ M)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    {π : EuclideanSpace ℝ (Fin d) → S → PMF A}
    {score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)}
    (hπ_meas : ∀ θ a, Measurable (fun s ↦ (π θ s a).toReal))
    (hscore_meas : ∀ θ a, Measurable (fun s ↦ score θ s a))
    (hgrad : ∀ θ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal)
      (innerSL ℝ ((π θ s a).toReal • score θ s a)) θ)
    (hG : ∀ θ s a, ‖score θ s a‖ ≤ G)
    (hM : ∀ θ₁ θ₂ s a, ‖score θ₁ s a - score θ₂ s a‖ ≤ M * ‖θ₁ - θ₂‖) :
    TauCeti.HasLipschitzGrad (smoothnessConst M G R γ) (fun θ ↦ expectedReturn P r γ ρ (π θ))
      (fun θ ↦ policyGradFromVisitation γ (visitationMeasure P γ ρ (π θ))
        (advantage P r γ (π θ)) (score θ)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  obtain ⟨s_w⟩ := Measure.nonempty_of_neZero ρ
  obtain ⟨a_w, _⟩ := (π 0 s_w).support_nonempty
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0 s_w a_w)
  have hR0 : 0 ≤ R := (hr0 s_w a_w).trans (hrR s_w a_w)
  have hS1 := hasSum_geom_mul_add_one hγ0 hγ1
  have hS2 := hasSum_geom_mul_add_one_sq hγ0 hγ1
  let f (t : ℕ) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
    γ ^ t * ∫ s₀ : S, stepExpectedReward P r (π θ) t s₀ ∂ρ
  let g (t : ℕ) (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
    γ ^ t • ∫ s₀ : S, stepGrad P r π score t s₀ θ ∂ρ
  let L (t : ℕ) : ℝ := γ ^ t * (((t : ℝ) + 1) * M * R + ((t : ℝ) + 1) ^ 2 * G ^ 2 * R)
  have hf_int_s₀ : ∀ t θ, Integrable (fun s₀ ↦ γ ^ t * stepExpectedReward P r (π θ) t s₀) ρ :=
    fun t θ ↦ integrable_of_abs_le ρ
      ((measurable_stepExpectedReward P hr_meas (π θ) (hπ_meas θ) t).const_mul (γ ^ t))
      fun s₀ ↦ by
        have hmem := stepExpectedReward_mem_Icc P hr0 hrR hr_meas (π θ) (hπ_meas θ) t s₀
        rw [abs_of_nonneg (mul_nonneg (pow_nonneg hγ0 t) hmem.1)]
        exact mul_le_mul_of_nonneg_left hmem.2 (pow_nonneg hγ0 t)
  have hf_sum_s₀ : ∀ θ, Summable fun t : ℕ ↦
      ∫ s₀ : S, ‖γ ^ t * stepExpectedReward P r (π θ) t s₀‖ ∂ρ := fun θ ↦ by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ0 hγ1).mul_right R) fun t ↦ ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    calc ∫ s₀ : S, ‖γ ^ t * stepExpectedReward P r (π θ) t s₀‖ ∂ρ
        ≤ ∫ _ : S, (γ ^ t * R) ∂ρ :=
          integral_mono (hf_int_s₀ t θ).norm (integrable_const _) fun s₀ ↦ by
            have hmem := stepExpectedReward_mem_Icc P hr0 hrR hr_meas (π θ) (hπ_meas θ) t s₀
            rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hγ0 t) hmem.1)]
            exact mul_le_mul_of_nonneg_left hmem.2 (pow_nonneg hγ0 t)
      _ = γ ^ t * R := by simp
  have hJ_eq (θ : EuclideanSpace ℝ (Fin d)) :
      expectedReturn P r γ ρ (π θ) = ∑' t : ℕ, f t θ := by
    rw [expectedReturn_def]
    simp_rw [stateValue_def]
    rw [← integral_tsum_of_summable_integral_norm (fun t ↦ hf_int_s₀ t θ) (hf_sum_s₀ θ)]
    exact tsum_congr fun t ↦ by dsimp only [f]; rw [integral_const_mul]
  have hf_sum (θ : EuclideanSpace ℝ (Fin d)) : Summable fun t ↦ f t θ := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ0 hγ1).mul_right R) fun t ↦ ?_
    dsimp only [f]
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hγ0 t)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ0 t)
    exact abs_integral_le_of_abs_le ρ fun s₀ ↦ by
      have hmem := stepExpectedReward_mem_Icc P hr0 hrR hr_meas (π θ) (hπ_meas θ) t s₀
      rw [abs_of_nonneg hmem.1]
      exact hmem.2
  have hL_hasSum : HasSum L (1 / (1 - γ) ^ 2 * (M * R) + (1 + γ) / (1 - γ) ^ 3 * (G ^ 2 * R)) :=
    ((hS1.mul_right (M * R)).add (hS2.mul_right (G ^ 2 * R))).congr_fun fun _ ↦ by
      dsimp only [L]; ring
  have hL_sum : Summable L := hL_hasSum.summable
  have hL_tsum_le : (∑' t : ℕ, L t) ≤ smoothnessConst M G R γ := by
    rw [hL_hasSum.tsum_eq, smoothnessConst_def]
    have hle := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith : 1 + γ ≤ 2)
      (by positivity : 0 ≤ (1 - γ) ^ 3)) (show 0 ≤ G ^ 2 * R by positivity)
    linarith [show 1 / (1 - γ) ^ 2 * (M * R) = M * R / (1 - γ) ^ 2 by ring,
      show 2 / (1 - γ) ^ 3 * (G ^ 2 * R) = 2 * G ^ 2 * R / (1 - γ) ^ 3 by ring]
  have hsg_int : ∀ t θ, Integrable (fun s₀ ↦ stepGrad P r π score t s₀ θ) ρ := fun t θ ↦
    Integrable.of_bound
      (measurable_stepGrad P hr_meas hπ_meas hscore_meas t θ).aestronglyMeasurable
      (((t : ℝ) + 1) * G * R) (Filter.Eventually.of_forall fun s₀ ↦
        norm_stepGrad_le P hr0 hrR hr_meas hπ_meas hG t s₀ θ)
  have hf_lip (t : ℕ) : TauCeti.HasLipschitzGrad (L t) (f t) (g t) := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨by dsimp only [L]; positivity, fun θ ↦ ?_, fun θ₁ θ₂ ↦ ?_⟩
    · have hF_meas : ∀ᶠ θ' in 𝓝 θ,
          AEStronglyMeasurable (fun s₀ ↦ stepExpectedReward P r (π θ') t s₀) ρ :=
        Filter.Eventually.of_forall fun θ' ↦
          (measurable_stepExpectedReward P hr_meas (π θ') (hπ_meas θ') t).aestronglyMeasurable
      have hF_int : Integrable (fun s₀ ↦ stepExpectedReward P r (π θ) t s₀) ρ :=
        integrable_of_abs_le ρ
          (measurable_stepExpectedReward P hr_meas (π θ) (hπ_meas θ) t) fun s₀ ↦ by
            have hmem := stepExpectedReward_mem_Icc P hr0 hrR hr_meas (π θ) (hπ_meas θ) t s₀
            rw [abs_of_nonneg hmem.1]
            exact hmem.2
      have hF'_meas : AEStronglyMeasurable
          (fun s₀ ↦ (innerSL ℝ (stepGrad P r π score t s₀ θ) :
            EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) ρ := by
        have hg_sm :=
          (measurable_stepGrad P hr_meas hπ_meas hscore_meas t θ).stronglyMeasurable
        exact ((innerSL ℝ :
          EuclideanSpace ℝ (Fin d) →L[ℝ] _).continuous.comp_stronglyMeasurable
            hg_sm).aestronglyMeasurable
      have h_bound : ∀ᵐ s₀ ∂ρ, ∀ θ' ∈ Set.univ,
          ‖innerSL ℝ (stepGrad P r π score t s₀ θ')‖ ≤ ((t : ℝ) + 1) * G * R :=
        Filter.Eventually.of_forall fun s₀ θ' _ ↦ by
          rw [innerSL_apply_norm]
          exact norm_stepGrad_le P hr0 hrR hr_meas hπ_meas hG t s₀ θ'
      have h_diff : ∀ᵐ s₀ ∂ρ, ∀ θ' ∈ Set.univ,
          HasFDerivAt (fun θ'' ↦ stepExpectedReward P r (π θ'') t s₀)
            (innerSL ℝ (stepGrad P r π score t s₀ θ')) θ' :=
        Filter.Eventually.of_forall fun s₀ θ' _ ↦
          hasFDerivAt_stepExpectedReward P hr0 hrR hr_meas hπ_meas hscore_meas hgrad hG t s₀ θ'
      have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem hF_meas hF_int
        hF'_meas h_bound (integrable_const _) h_diff
      rw [ContinuousLinearMap.integral_comp_comm (innerSL ℝ) (hsg_int t θ)] at hd
      have hmul := hd.const_mul (γ ^ t)
      rwa [← map_smul (innerSL ℝ)] at hmul
    · dsimp only [g, L]
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hγ0 t),
        ← integral_sub (hsg_int t θ₁) (hsg_int t θ₂)]
      have hint_le : ‖∫ s₀ : S, (stepGrad P r π score t s₀ θ₁ -
          stepGrad P r π score t s₀ θ₂) ∂ρ‖ ≤
          (((t : ℝ) + 1) * M * R + ((t : ℝ) + 1) ^ 2 * G ^ 2 * R) * ‖θ₁ - θ₂‖ := by
        simpa using norm_integral_le_of_norm_le_const (μ := ρ) (Filter.Eventually.of_forall fun s₀ ↦
          norm_stepGrad_sub_le P hr0 hrR hr_meas hπ_meas hscore_meas hgrad hG hM t s₀ θ₁ θ₂)
      calc γ ^ t * ‖∫ s₀ : S, (stepGrad P r π score t s₀ θ₁ -
            stepGrad P r π score t s₀ θ₂) ∂ρ‖
          ≤ γ ^ t * ((((t : ℝ) + 1) * M * R + ((t : ℝ) + 1) ^ 2 * G ^ 2 * R) *
              ‖θ₁ - θ₂‖) := mul_le_mul_of_nonneg_left hint_le (pow_nonneg hγ0 t)
        _ = γ ^ t * (((t : ℝ) + 1) * M * R + ((t : ℝ) + 1) ^ 2 * G ^ 2 * R) * ‖θ₁ - θ₂‖ := by
            ring
  have hg_sum (θ : EuclideanSpace ℝ (Fin d)) : Summable fun t ↦ g t θ := Summable.of_norm <| by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
      (hS1.summable.mul_right (G * R))
    dsimp only [g]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hγ0 t)]
    have hint_le : ‖∫ s₀ : S, stepGrad P r π score t s₀ θ ∂ρ‖ ≤ ((t : ℝ) + 1) * G * R := by
      simpa using norm_integral_le_of_norm_le_const (μ := ρ) (Filter.Eventually.of_forall fun s₀ ↦
        norm_stepGrad_le P hr0 hrR hr_meas hπ_meas hG t s₀ θ)
    calc γ ^ t * ‖∫ s₀ : S, stepGrad P r π score t s₀ θ ∂ρ‖
        ≤ γ ^ t * (((t : ℝ) + 1) * G * R) :=
          mul_le_mul_of_nonneg_left hint_le (pow_nonneg hγ0 t)
      _ = γ ^ t * ((t : ℝ) + 1) * (G * R) := by ring
  have htsum_deriv (θ : EuclideanSpace ℝ (Fin d)) :
      HasFDerivAt (fun θ' ↦ expectedReturn P r γ ρ (π θ'))
        (innerSL ℝ (∑' t : ℕ, g t θ)) θ := by
    refine hasFDerivAt_of_abs_sub_le_sq (C := smoothnessConst M G R γ / 2)
      (div_nonneg (smoothnessConst_nonneg hM0 hR0 hγ1) zero_le_two) fun θ' ↦ ?_
    rw [hJ_eq θ', hJ_eq θ, innerSL_apply_apply]
    have hφ_sum := (innerSL ℝ (θ' - θ)).summable (hg_sum θ)
    have hφ_tsum : ⟪∑' t : ℕ, g t θ, θ' - θ⟫ = ∑' t : ℕ, (innerSL ℝ (θ' - θ)) (g t θ) := by
      rw [real_inner_comm, ← innerSL_apply_apply]
      exact (innerSL ℝ (θ' - θ)).map_tsum (hg_sum θ)
    rw [hφ_tsum, ← (hf_sum θ').tsum_sub (hf_sum θ),
      ← ((hf_sum θ').sub (hf_sum θ)).tsum_sub hφ_sum]
    refine (abs_tsum_le_of_le (hL_sum.mul_right (‖θ' - θ‖ ^ 2 / 2)) fun t ↦ ?_).trans
      (tsum_mul_right.trans_le ((mul_le_mul_of_nonneg_right hL_tsum_le (by positivity)).trans_eq
        (by ring)))
    rw [innerSL_apply_apply, real_inner_comm]
    linarith [(hf_lip t).abs_sub_sub_inner_le θ θ',
      show L t / 2 * ‖θ' - θ‖ ^ 2 = L t * (‖θ' - θ‖ ^ 2 / 2) by ring]
  have hgrad_eq (θ : EuclideanSpace ℝ (Fin d)) :
      policyGradFromVisitation γ (visitationMeasure P γ ρ (π θ))
        (advantage P r γ (π θ)) (score θ) = ∑' t : ℕ, g t θ :=
    innerSL_inj.mp
      ((hasFDerivAt_expectedReturn P hγ0 hγ1 hr0 hrR hr_meas ρ hπ_meas hscore_meas
        hgrad hG θ).unique (htsum_deriv θ))
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨smoothnessConst_nonneg hM0 hR0 hγ1,
    hasFDerivAt_expectedReturn P hγ0 hγ1 hr0 hrR hr_meas ρ hπ_meas hscore_meas hgrad hG,
    fun θ₁ θ₂ ↦ ?_⟩
  rw [hgrad_eq θ₁, hgrad_eq θ₂, ← (hg_sum θ₁).tsum_sub (hg_sum θ₂)]
  have hdiff_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun t ↦ (hf_lip t).lipschitz θ₁ θ₂) (hL_sum.mul_right ‖θ₁ - θ₂‖)
  exact ((norm_tsum_le_tsum_norm hdiff_sum).trans (hdiff_sum.tsum_le_tsum
    (fun t ↦ (hf_lip t).lipschitz θ₁ θ₂) (hL_sum.mul_right ‖θ₁ - θ₂‖))).trans
    (tsum_mul_right.trans_le (mul_le_mul_of_nonneg_right hL_tsum_le (norm_nonneg _)))

/-- Explicit gradient Lipschitz bound
`‖∇ J(θ₁) - ∇ J(θ₂)‖ ≤ smoothnessConst M G R γ * ‖θ₁ - θ₂‖`. -/
theorem norm_policyGrad_sub_le (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {r : S → A → ℝ} {M G R γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R) (hM0 : 0 ≤ M)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    {π : EuclideanSpace ℝ (Fin d) → S → PMF A}
    {score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)}
    (hπ_meas : ∀ θ a, Measurable (fun s ↦ (π θ s a).toReal))
    (hscore_meas : ∀ θ a, Measurable (fun s ↦ score θ s a))
    (hgrad : ∀ θ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal)
      (innerSL ℝ ((π θ s a).toReal • score θ s a)) θ)
    (hG : ∀ θ s a, ‖score θ s a‖ ≤ G)
    (hM : ∀ θ₁ θ₂ s a, ‖score θ₁ s a - score θ₂ s a‖ ≤ M * ‖θ₁ - θ₂‖)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    ‖policyGradFromVisitation γ (visitationMeasure P γ ρ (π θ₁))
        (advantage P r γ (π θ₁)) (score θ₁) -
      policyGradFromVisitation γ (visitationMeasure P γ ρ (π θ₂))
        (advantage P r γ (π θ₂)) (score θ₂)‖ ≤ smoothnessConst M G R γ * ‖θ₁ - θ₂‖ :=
  (hasLipschitzGrad_expectedReturn P hγ0 hγ1 hr0 hrR hM0 hr_meas ρ hπ_meas hscore_meas
    hgrad hG hM).lipschitz θ₁ θ₂

/-- Uniform policy gradient norm bound `‖∇ J(θ)‖ ≤ G * R / (1 - γ)^2` on the MDP expected return. -/
theorem norm_policyGrad_expectedReturn_le (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {r : S → A → ℝ} {G R γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal))
    {score : S → A → EuclideanSpace ℝ (Fin d)} (hG : ∀ s a, ‖score s a‖ ≤ G) :
    ‖policyGradFromVisitation γ (visitationMeasure P γ ρ π) (advantage P r γ π) score‖ ≤
      G * R / (1 - γ) ^ 2 := by
  have : IsProbabilityMeasure (visitationMeasure P γ ρ π) :=
    isProbabilityMeasure_visitationMeasure P hγ0 hγ1 ρ π hπ_meas
  exact norm_policyGradFromVisitation_le hγ1
    (abs_advantage_le P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas) hG

/-- Operator-norm Lipschitz constant `L_F = G^3 / (1 - γ) + 2 * G * M` of `θ ↦ F(θ)`. -/
noncomputable def fisherLipschitzConst (M G γ : ℝ) : ℝ := G ^ 3 / (1 - γ) + 2 * G * M

theorem fisherLipschitzConst_def (M G γ : ℝ) :
    fisherLipschitzConst M G γ = G ^ 3 / (1 - γ) + 2 * G * M := by rfl

/-- Nonnegativity of `fisherLipschitzConst M G γ` when `0 ≤ M`, `0 ≤ G`, and `γ < 1`. -/
theorem fisherLipschitzConst_nonneg {M G γ : ℝ} (hM : 0 ≤ M) (hG : 0 ≤ G) (hγ1 : γ < 1) :
    0 ≤ fisherLipschitzConst M G γ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  rw [fisherLipschitzConst_def]
  positivity

/-- Operator-norm Lipschitz bound on the Fisher information matrix:
`‖(F(θ₁) - F(θ₂)) v‖ ≤ fisherLipschitzConst M G γ * ‖θ₁ - θ₂‖ * ‖v‖`. -/
theorem norm_fisherMatrix_sub_matVec_le (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {M G γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    {π : EuclideanSpace ℝ (Fin d) → S → PMF A}
    {score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)}
    (hπ_meas : ∀ θ a, Measurable (fun s ↦ (π θ s a).toReal))
    (hscore_meas : ∀ θ a, Measurable (fun s ↦ score θ s a))
    (hgrad : ∀ θ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal)
      (innerSL ℝ ((π θ s a).toReal • score θ s a)) θ)
    (hG : ∀ θ s a, ‖score θ s a‖ ≤ G)
    (hM : ∀ θ₁ θ₂ s a, ‖score θ₁ s a - score θ₂ s a‖ ≤ M * ‖θ₁ - θ₂‖)
    (θ₁ θ₂ v : EuclideanSpace ℝ (Fin d)) :
    ‖matVec (fisherMatrix (visitationMeasure P γ ρ (π θ₁)) (score θ₁) -
        fisherMatrix (visitationMeasure P γ ρ (π θ₂)) (score θ₂)) v‖ ≤
      fisherLipschitzConst M G γ * ‖θ₁ - θ₂‖ * ‖v‖ := by
  by_cases hv0 : v = 0
  · simp [hv0]
  obtain ⟨s_w⟩ := Measure.nonempty_of_neZero ρ
  obtain ⟨a_w, _⟩ := (π θ₁ s_w).support_nonempty
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG θ₁ s_w a_w)
  have hM0 : 0 ≤ M := by
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hm := (norm_nonneg (score v s_w a_w - score 0 s_w a_w)).trans (hM v 0 s_w a_w)
    rw [sub_zero] at hm
    exact nonneg_of_mul_nonneg_left hm hv_pos
  let ν₁ := visitationMeasure P γ ρ (π θ₁)
  let ν₂ := visitationMeasure P γ ρ (π θ₂)
  let F₁ := fisherMatrix ν₁ (score θ₁)
  let F₂ := fisherMatrix ν₂ (score θ₂)
  let w : EuclideanSpace ℝ (Fin d) := matVec (F₁ - F₂) v
  change ‖w‖ ≤ fisherLipschitzConst M G γ * ‖θ₁ - θ₂‖ * ‖v‖
  by_cases hw0 : w = 0
  · simp [hw0, mul_nonneg (mul_nonneg (fisherLipschitzConst_nonneg hM0 hG0 hγ1) (norm_nonneg _))
      (norm_nonneg _)]
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let u : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
    have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hw_pos.ne']
    have huw : ⟪u, w⟫ = ‖w‖ := by
      dsimp only [u]
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hw_pos.ne', one_mul]
    have hprob₁ : IsProbabilityMeasure ν₁ :=
      isProbabilityMeasure_visitationMeasure P hγ0 hγ1 ρ (π θ₁) (hπ_meas θ₁)
    have hprob₂ : IsProbabilityMeasure ν₂ :=
      isProbabilityMeasure_visitationMeasure P hγ0 hγ1 ρ (π θ₂) (hπ_meas θ₂)
    have hint₁ := integrable_fisherMatrix_entry_of_forall ν₁ (hscore_meas θ₁) (hG θ₁)
    have hint₂ := integrable_fisherMatrix_entry_of_forall ν₂ (hscore_meas θ₂) (hG θ₂)
    let f₁ (p : S × A) : ℝ := ⟪score θ₁ p.1 p.2, u⟫ * ⟪score θ₁ p.1 p.2, v⟫
    let f₂ (p : S × A) : ℝ := ⟪score θ₂ p.1 p.2, u⟫ * ⟪score θ₂ p.1 p.2, v⟫
    have hf_meas : ∀ θ, Measurable (fun p : S × A ↦
        ⟪score θ p.1 p.2, u⟫ * ⟪score θ p.1 p.2, v⟫) := fun θ ↦ by
      have hs : Measurable (fun p : S × A ↦ score θ p.1 p.2) :=
        measurable_uncurry_of_forall (hscore_meas θ)
      exact ((continuous_id.inner continuous_const).measurable.comp hs).mul
        ((continuous_id.inner continuous_const).measurable.comp hs)
    have hf₁_bound : ∀ p : S × A, |f₁ p| ≤ G ^ 2 * ‖v‖ := fun p ↦ by
      have h1 : |⟪score θ₁ p.1 p.2, u⟫| ≤ G := by
        simpa [hu_norm] using (abs_real_inner_le_norm (score θ₁ p.1 p.2) u).trans
          (mul_le_mul_of_nonneg_right (hG θ₁ p.1 p.2) (norm_nonneg u))
      have h2 : |⟪score θ₁ p.1 p.2, v⟫| ≤ G * ‖v‖ :=
        (abs_real_inner_le_norm (score θ₁ p.1 p.2) v).trans
          (mul_le_mul_of_nonneg_right (hG θ₁ p.1 p.2) (norm_nonneg v))
      dsimp only [f₁]
      rw [abs_mul]
      exact (mul_le_mul h1 h2 (abs_nonneg _) hG0).trans_eq (by ring)
    have hf₂_bound : ∀ p : S × A, |f₂ p| ≤ G ^ 2 * ‖v‖ := fun p ↦ by
      have h1 : |⟪score θ₂ p.1 p.2, u⟫| ≤ G := by
        simpa [hu_norm] using (abs_real_inner_le_norm (score θ₂ p.1 p.2) u).trans
          (mul_le_mul_of_nonneg_right (hG θ₂ p.1 p.2) (norm_nonneg u))
      have h2 : |⟪score θ₂ p.1 p.2, v⟫| ≤ G * ‖v‖ :=
        (abs_real_inner_le_norm (score θ₂ p.1 p.2) v).trans
          (mul_le_mul_of_nonneg_right (hG θ₂ p.1 p.2) (norm_nonneg v))
      dsimp only [f₂]
      rw [abs_mul]
      exact (mul_le_mul h1 h2 (abs_nonneg _) hG0).trans_eq (by ring)
    have hf_diff : ∀ p : S × A, |f₁ p - f₂ p| ≤ 2 * G * (M * ‖θ₁ - θ₂‖) * ‖v‖ := fun p ↦ by
      let s₁ := score θ₁ p.1 p.2
      let s₂ := score θ₂ p.1 p.2
      have hsplit : f₁ p - f₂ p = ⟪s₁ - s₂, u⟫ * ⟪s₁, v⟫ + ⟪s₂, u⟫ * ⟪s₁ - s₂, v⟫ := by
        dsimp only [f₁, f₂, s₁, s₂]
        rw [inner_sub_left, inner_sub_left]
        ring
      have hdu : |⟪s₁ - s₂, u⟫| ≤ M * ‖θ₁ - θ₂‖ := by
        simpa [hu_norm] using (abs_real_inner_le_norm (s₁ - s₂) u).trans
          (mul_le_mul_of_nonneg_right (hM θ₁ θ₂ p.1 p.2) (norm_nonneg u))
      have hdv : |⟪s₁ - s₂, v⟫| ≤ M * ‖θ₁ - θ₂‖ * ‖v‖ :=
        (abs_real_inner_le_norm (s₁ - s₂) v).trans
          (mul_le_mul_of_nonneg_right (hM θ₁ θ₂ p.1 p.2) (norm_nonneg v))
      have h1v : |⟪s₁, v⟫| ≤ G * ‖v‖ :=
        (abs_real_inner_le_norm s₁ v).trans
          (mul_le_mul_of_nonneg_right (hG θ₁ p.1 p.2) (norm_nonneg v))
      have h2u : |⟪s₂, u⟫| ≤ G := by
        simpa [hu_norm] using (abs_real_inner_le_norm s₂ u).trans
          (mul_le_mul_of_nonneg_right (hG θ₂ p.1 p.2) (norm_nonneg u))
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact (add_le_add
        (mul_le_mul hdu h1v (abs_nonneg _) (by positivity))
        (mul_le_mul h2u hdv (abs_nonneg _) hG0)).trans_eq (by ring)
    have hbil : ⟪u, w⟫ = (∫ p, f₁ p ∂ν₁ - ∫ p, f₁ p ∂ν₂) + ∫ p, (f₁ p - f₂ p) ∂ν₂ := by
      dsimp only [w]
      rw [sub_matVec, inner_sub_right, inner_fisherMatrix_bilinear_eq hint₁ u v,
        inner_fisherMatrix_bilinear_eq hint₂ u v,
        integral_sub (integrable_of_abs_le ν₂ (hf_meas θ₁) hf₁_bound)
          (integrable_of_abs_le ν₂ (hf_meas θ₂) hf₂_bound)]
      change ∫ p, f₁ p ∂ν₁ - ∫ p, f₂ p ∂ν₂ = _
      ring
    have htv := abs_integral_visitationMeasure_sub_le P hγ0 hγ1 ρ hπ_meas hgrad hG
      (hf_meas θ₁) hf₁_bound θ₁ θ₂
    have hterm2 : |∫ p, (f₁ p - f₂ p) ∂ν₂| ≤ 2 * G * (M * ‖θ₁ - θ₂‖) * ‖v‖ :=
      abs_integral_le_of_abs_le ν₂ hf_diff
    calc ‖w‖ = ⟪u, w⟫ := huw.symm
      _ ≤ |∫ p, f₁ p ∂ν₁ - ∫ p, f₁ p ∂ν₂| + |∫ p, (f₁ p - f₂ p) ∂ν₂| := by
          rw [hbil]
          exact add_le_add (le_abs_self _) (le_abs_self _)
      _ ≤ (G / (1 - γ)) * ‖θ₁ - θ₂‖ * (G ^ 2 * ‖v‖) + 2 * G * (M * ‖θ₁ - θ₂‖) * ‖v‖ :=
          add_le_add htv hterm2
      _ = fisherLipschitzConst M G γ * ‖θ₁ - θ₂‖ * ‖v‖ := by
          rw [fisherLipschitzConst_def]
          ring

/-- Lipschitz constant `L_w = L_J / μ_F + L_F * G * R / (μ_F^2 * (1 - γ)^2)` of the exact NPG
direction `θ ↦ F(θ)⁻¹ ∇ J(θ)`. -/
noncomputable def npgDirLipschitzConst (M G R γ μF : ℝ) : ℝ :=
  smoothnessConst M G R γ / μF + fisherLipschitzConst M G γ * G * R / (μF ^ 2 * (1 - γ) ^ 2)

theorem npgDirLipschitzConst_def (M G R γ μF : ℝ) :
    npgDirLipschitzConst M G R γ μF = smoothnessConst M G R γ / μF +
      fisherLipschitzConst M G γ * G * R / (μF ^ 2 * (1 - γ) ^ 2) := by rfl

/-- Nonnegativity of `npgDirLipschitzConst M G R γ μF` when `0 ≤ M`, `0 ≤ G`, `0 ≤ R`, `γ < 1`,
and `0 < μF`. -/
theorem npgDirLipschitzConst_nonneg {M G R γ μF : ℝ} (hM : 0 ≤ M) (hG : 0 ≤ G) (hR : 0 ≤ R)
    (hγ1 : γ < 1) (hμF : 0 < μF) : 0 ≤ npgDirLipschitzConst M G R γ μF := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hLJ := smoothnessConst_nonneg (G := G) hM hR hγ1
  have hLF := fisherLipschitzConst_nonneg hM hG hγ1
  rw [npgDirLipschitzConst_def]
  positivity

/-- Lipschitz continuity of the exact NPG direction `w_⋆(θ) = F(θ)⁻¹ ∇ J(θ)`:
`‖w_⋆(θ₁) - w_⋆(θ₂)‖ ≤ npgDirLipschitzConst M G R γ μF * ‖θ₁ - θ₂‖`. -/
theorem norm_exactNpgDir_sub_le (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {r : S → A → ℝ} {M G R γ μF : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R) (hM0 : 0 ≤ M)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    (hμF : 0 < μF) (ρ : Measure S) [IsProbabilityMeasure ρ]
    {π : EuclideanSpace ℝ (Fin d) → S → PMF A}
    {score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)}
    (hπ_meas : ∀ θ a, Measurable (fun s ↦ (π θ s a).toReal))
    (hscore_meas : ∀ θ a, Measurable (fun s ↦ score θ s a))
    (hgrad : ∀ θ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal)
      (innerSL ℝ ((π θ s a).toReal • score θ s a)) θ)
    (hG : ∀ θ s a, ‖score θ s a‖ ≤ G)
    (hM : ∀ θ₁ θ₂ s a, ‖score θ₁ s a - score θ₂ s a‖ ≤ M * ‖θ₁ - θ₂‖)
    (hF_low : ∀ θ (v : EuclideanSpace ℝ (Fin d)),
      μF * ‖v‖ ^ 2 ≤ ⟪v, matVec (fisherMatrix (visitationMeasure P γ ρ (π θ)) (score θ)) v⟫)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    ‖exactNpgDir (fisherMatrix (visitationMeasure P γ ρ (π θ₁)) (score θ₁))
        (policyGradFromVisitation γ (visitationMeasure P γ ρ (π θ₁))
          (advantage P r γ (π θ₁)) (score θ₁)) -
      exactNpgDir (fisherMatrix (visitationMeasure P γ ρ (π θ₂)) (score θ₂))
        (policyGradFromVisitation γ (visitationMeasure P γ ρ (π θ₂))
          (advantage P r γ (π θ₂)) (score θ₂))‖ ≤ npgDirLipschitzConst M G R γ μF * ‖θ₁ - θ₂‖ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  obtain ⟨s_w⟩ := Measure.nonempty_of_neZero ρ
  obtain ⟨a_w, _⟩ := (π θ₁ s_w).support_nonempty
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG θ₁ s_w a_w)
  let ν (θ : EuclideanSpace ℝ (Fin d)) := visitationMeasure P γ ρ (π θ)
  let F₁ := fisherMatrix (ν θ₁) (score θ₁)
  let F₂ := fisherMatrix (ν θ₂) (score θ₂)
  let g₁ := policyGradFromVisitation γ (ν θ₁) (advantage P r γ (π θ₁)) (score θ₁)
  let g₂ := policyGradFromVisitation γ (ν θ₂) (advantage P r γ (π θ₂)) (score θ₂)
  have hF₁_pos := posDef_of_quadratic_lower_bound (fisherMatrix_isHermitian _ _) hμF (hF_low θ₁)
  have hF₂_pos := posDef_of_quadratic_lower_bound (fisherMatrix_isHermitian _ _) hμF (hF_low θ₂)
  let w₂ := exactNpgDir F₂ g₂
  have hresolv : exactNpgDir F₁ g₁ - exactNpgDir F₂ g₂ =
      matVec F₁⁻¹ (g₁ - g₂) + matVec F₁⁻¹ (matVec (F₂ - F₁) w₂) := by
    dsimp only [w₂]
    rw [exactNpgDir_def, exactNpgDir_def, ← matVec_add, sub_matVec,
      matVec_mulVec_inv hF₂_pos, sub_add_sub_cancel, matVec_sub, matVec_inv_mulVec hF₁_pos]
  have hterm1 : ‖matVec F₁⁻¹ (g₁ - g₂)‖ ≤ (smoothnessConst M G R γ / μF) * ‖θ₁ - θ₂‖ :=
    ((norm_matVec_inv_le_of_quadratic_lower_bound (fisherMatrix_isHermitian _ _) hμF (hF_low θ₁)
      (g₁ - g₂)).trans (mul_le_mul_of_nonneg_left
        (norm_policyGrad_sub_le P hγ0 hγ1 hr0 hrR hM0 hr_meas ρ hπ_meas hscore_meas
          hgrad hG hM θ₁ θ₂)
        (inv_nonneg.mpr hμF.le))).trans_eq (by field_simp [hμF.ne'])
  have hw₂_le : ‖w₂‖ ≤ G * R / (μF * (1 - γ) ^ 2) :=
    norm_exactNpgDir_le hμF (norm_matVec_inv_le_of_quadratic_lower_bound
      (fisherMatrix_isHermitian _ _) hμF (hF_low θ₂) g₂)
      (norm_policyGrad_expectedReturn_le P hγ0 hγ1 hr0 hrR hr_meas ρ (π θ₂) (hπ_meas θ₂)
        (hG θ₂))
  have hF_diff : ‖matVec (F₂ - F₁) w₂‖ ≤ fisherLipschitzConst M G γ * ‖θ₁ - θ₂‖ * ‖w₂‖ := by
    have hswap := norm_fisherMatrix_sub_matVec_le P hγ0 hγ1 ρ hπ_meas hscore_meas
      hgrad hG hM θ₂ θ₁ w₂
    rwa [norm_sub_rev θ₂ θ₁] at hswap
  have hterm2 : ‖matVec F₁⁻¹ (matVec (F₂ - F₁) w₂)‖ ≤
      (fisherLipschitzConst M G γ * G * R / (μF ^ 2 * (1 - γ) ^ 2)) * ‖θ₁ - θ₂‖ :=
    ((norm_matVec_inv_le_of_quadratic_lower_bound (fisherMatrix_isHermitian _ _) hμF (hF_low θ₁)
      _).trans (mul_le_mul_of_nonneg_left (hF_diff.trans (mul_le_mul_of_nonneg_left hw₂_le
        (mul_nonneg (fisherLipschitzConst_nonneg hM0 hG0 hγ1) (norm_nonneg _))))
        (inv_nonneg.mpr hμF.le))).trans_eq (by field_simp [hμF.ne', h1γ.ne'])
  rw [hresolv, npgDirLipschitzConst_def]
  exact ((norm_add_le _ _).trans (add_le_add hterm1 hterm2)).trans_eq (by ring)

end ParameterizedMdp

end Papers.arxiv_2310_19807
