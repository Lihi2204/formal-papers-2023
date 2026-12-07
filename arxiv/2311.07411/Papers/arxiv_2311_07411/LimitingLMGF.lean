module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Jongeneel, Daniel Kuhn, Mengmeng Li,
   "A Large Deviations Perspective on Policy Gradient Algorithms", arXiv:2311.07411v3,
   https://arxiv.org/abs/2311.07411v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_07411.FiniteHorizonLMGF

/-!
# Conditioned Limiting LMGF Upper Bound (Theorem 1)

This module proves Theorem 1 (`lem:cumulant:LMGF`, `mainVDec9.tex`, lines 460–587) for the
row-centered softmax policy gradient iterates $\Delta_t = P_0 \theta_t - \theta^\star_\tau$
conditioned on the global uniform Polyak–Łojasiewicz superlevel event
$E_\mu = \{\omega \mid \forall n,\; \mu \le \mu(\theta_n(\omega))\}$, under standard Lean axioms:

1. **Limiting LMGF functional (`limitingLMGF`)**: defines
   $\Psi(\lambda) = r(\lambda) + \int_0^1 \Lambda(\eta Q D(x) Q^\top P_0 \lambda;
   \theta^\star)\,dx$, proving nonnegativity (`limitingLMGF_nonneg`), vanishing at zero
   (`limitingLMGF_zero`), and the local quadratic bound near the origin
   (`limitingLMGF_le_sq_of_norm_le_one`).
2. **Conditioned exponential integrability and CGF bounds**: proves `(prob[|E_μ])`-integrability
   of $\exp\langle \lambda, \Delta_n \rangle$ (`integrable_exp_inner_rowCentered_cond`), both upper
   and lower asymptotic boundedness of the scaled CGF sequence
   (`isBoundedUnder_cgf_rowCentered_cond`, `isBoundedUnder_ge_cgf_rowCentered_cond`), and Theorem 1
   (`limitingLMGF_upper_bound`) combining `lintegral_exp_inner_rowCentered_pref_le` with Bajovic et
   al. (2023) Lemma C.3 (`tendsto_riemannSum_condLMGF_eq_integral_of_neg_one_lt`).

## Main declarations

- `Papers.arxiv_2311_07411.rowCenteredSpgResidual`,
  `Papers.arxiv_2311_07411.measurable_rowCenteredSpgResidual`,
  `Papers.arxiv_2311_07411.rowCenterLogits_rowCenteredSpgResidual`.
- `Papers.arxiv_2311_07411.limitingLMGF`, `Papers.arxiv_2311_07411.limitingLMGF_def`,
  `Papers.arxiv_2311_07411.limitingLMGF_zero`,
  `Papers.arxiv_2311_07411.limitingLMGF_nonneg`,
  `Papers.arxiv_2311_07411.limitingLMGF_le_sq_of_norm_le_one`.
- `Papers.arxiv_2311_07411.integrable_exp_inner_rowCentered_cond`,
  `Papers.arxiv_2311_07411.isBoundedUnder_cgf_rowCentered_cond`,
  `Papers.arxiv_2311_07411.isBoundedUnder_ge_cgf_rowCentered_cond`,
  `Papers.arxiv_2311_07411.limitingLMGF_upper_bound`.

## Source correspondence

- `mainVDec9.tex`: Section 4, Assumption 4
  (`\label{ass:CLMGF:reg}`, lines 450–456), Theorem 1 (`\label{lem:cumulant:LMGF}`, lines
  460–587).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2311_07411

/-! ### 1. Limiting LMGF Functional and Local Quadratic Growth Near `0` -/

section LimitingLMGFDef
variable {S A : Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
variable (P : S → A → PMF S) (c : S → A → ℝ) {γ τ : ℝ}
variable (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S)

/-- Limiting scaled LMGF upper bound functional
$\Psi(\lambda) = r(\lambda) + \int_0^1 \Lambda(\eta Q D(x) Q^\top P_0 \lambda; \theta^\star)\,dx$
from Theorem 1 (`lem:cumulant:LMGF`). -/
def limitingLMGF {μ : ℝ} (hρ : ∀ s : S, 0 < (ρ s).toReal) (hμ : 0 < μ)
    (κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A)))
    (σ η t₀ L₁ L_Λ Δ : ℝ) (θStar : EuclideanSpace ℝ (S × A))
    (lam : EuclideanSpace ℝ (S × A)) : ℝ :=
  limitingLMGFRemainder P c hγ₀ hγ₁ hτ ρ hρ hμ σ η t₀ L₁ L_Λ Δ lam +
    ∫ x in (0 : ℝ)..1,
      condLMGF κ (η • hessPowerScale P c hγ₀ hγ₁ hτ ρ η x lam) θStar

lemma limitingLMGF_def {μ : ℝ} (hρ : ∀ s : S, 0 < (ρ s).toReal) (hμ : 0 < μ)
    (κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A)))
    (σ η t₀ L₁ L_Λ Δ : ℝ) (θStar lam : EuclideanSpace ℝ (S × A)) :
    limitingLMGF P c hγ₀ hγ₁ hτ ρ hρ hμ κ σ η t₀ L₁ L_Λ Δ θStar lam =
      limitingLMGFRemainder P c hγ₀ hγ₁ hτ ρ hρ hμ σ η t₀ L₁ L_Λ Δ lam +
        ∫ x in (0 : ℝ)..1,
          condLMGF κ (η • hessPowerScale P c hγ₀ hγ₁ hτ ρ η x lam) θStar := by
  rw [limitingLMGF]

@[simp]
theorem limitingLMGF_zero {μ : ℝ} (hρ : ∀ s : S, 0 < (ρ s).toReal) (hμ : 0 < μ)
    (κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))) [IsMarkovKernel κ]
    (σ η t₀ L₁ L_Λ Δ : ℝ) (θStar : EuclideanSpace ℝ (S × A)) :
    limitingLMGF P c hγ₀ hγ₁ hτ ρ hρ hμ κ σ η t₀ L₁ L_Λ Δ θStar 0 = 0 := by
  have hzero : ∀ x : ℝ, hessPowerScale P c hγ₀ hγ₁ hτ ρ η x 0 = 0 := fun x ↦ by
    rw [hessPowerScale_def]
    simp only [inner_zero_left, mul_zero, zero_smul, Finset.sum_const_zero]
  simp [limitingLMGF_def, hzero]

theorem limitingLMGF_nonneg {μ : ℝ} (hρ : ∀ s : S, 0 < (ρ s).toReal) (hμ : 0 < μ)
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))} [IsMarkovKernel κ]
    {σ η t₀ L₁ L_Λ Δ : ℝ} (hη : 0 ≤ η) (ht₀ : -1 < t₀) (hL₁ : 0 ≤ L₁) (hL_Λ : 0 ≤ L_Λ)
    (hSG : IsSubGaussianNoise κ σ)
    (hzm : ∀ θ : EuclideanSpace ℝ (S × A), Integrable id (κ θ) ∧ ∫ z, z ∂(κ θ) = 0)
    (θStar lam : EuclideanSpace ℝ (S × A)) :
    0 ≤ limitingLMGF P c hγ₀ hγ₁ hτ ρ hρ hμ κ σ η t₀ L₁ L_Λ Δ θStar lam := by
  have hr := limitingLMGFRemainder_nonneg P c hγ₀ hγ₁ hτ ρ hρ hμ
    (σ := σ) (Δ := Δ) hη ht₀ hL₁ hL_Λ lam
  have hint_pos : 0 ≤ ∫ x in (0 : ℝ)..1,
      condLMGF κ (η • hessPowerScale P c hγ₀ hγ₁ hτ ρ η x lam) θStar := by
    refine intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ ?_
    exact condLMGF_hessPowerScale_nonneg P c hγ₀ hγ₁ hτ ρ hSG (hzm θStar).1 (hzm θStar).2 η x lam
  exact add_nonneg hr hint_pos

theorem limitingLMGF_le_sq_of_norm_le_one {μ : ℝ} (hρ : ∀ s : S, 0 < (ρ s).toReal) (hμ : 0 < μ)
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))}
    {σ η t₀ L₁ L_Λ Δ : ℝ} (hSG : IsSubGaussianNoise κ σ) (hη : 0 < η)
    (hη_eig : ∀ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
      1 ≤ η * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i)
    (θStar : EuclideanSpace ℝ (S × A)) :
    ∃ C > 0, ∀ lam : EuclideanSpace ℝ (S × A), ‖lam‖ ≤ 1 →
      limitingLMGF P c hγ₀ hγ₁ hτ ρ hρ hμ κ σ η t₀ L₁ L_Λ Δ θStar lam ≤ C * ‖lam‖ ^ 2 := by
  obtain ⟨C_r, hC_r, hr_bd⟩ := limitingLMGFRemainder_le_cubic P c hγ₀ hγ₁ hτ ρ hρ hμ σ η t₀ L₁ L_Λ
    Δ
  have hσ := hSG.pos_sigma
  let C : ℝ := C_r + (1 / 2 : ℝ) * σ ^ 2 * η ^ 2
  refine ⟨C, by positivity, fun lam hlam ↦ ?_⟩
  have hrc_norm : ‖rowCenterLogits lam‖ ≤ ‖lam‖ := norm_rowCenterLogits_le lam
  have hr_lam : limitingLMGFRemainder P c hγ₀ hγ₁ hτ ρ hρ hμ σ η t₀ L₁ L_Λ Δ lam ≤
      C_r * ‖lam‖ ^ 2 := by
    refine (hr_bd lam (hrc_norm.trans hlam)).trans ?_
    have hpow : ‖rowCenterLogits lam‖ ^ 3 ≤ ‖lam‖ ^ 2 :=
      calc ‖rowCenterLogits lam‖ ^ 3 ≤ ‖lam‖ ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hrc_norm 3
        _ = ‖lam‖ ^ 2 * ‖lam‖ := by ring
        _ ≤ ‖lam‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hlam (sq_nonneg _)
        _ = ‖lam‖ ^ 2 := mul_one _
    exact mul_le_mul_of_nonneg_left hpow hC_r
  have hint_le : ∫ x in (0 : ℝ)..1,
        condLMGF κ (η • hessPowerScale P c hγ₀ hγ₁ hτ ρ η x lam) θStar ≤
      ((1 / 2 : ℝ) * σ ^ 2 * η ^ 2) * ‖lam‖ ^ 2 := by
    have hmono := intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_condLMGF_hessPowerScale P c hγ₀ hγ₁ hτ ρ hSG η hη_eig lam θStar)
      intervalIntegrable_const
      (fun x hx ↦ condLMGF_hessPowerScale_le P c hγ₀ hγ₁ hτ ρ hSG hx.1 hx.2 hη_eig lam θStar)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hrc_norm 2) (by positivity))
  calc limitingLMGF P c hγ₀ hγ₁ hτ ρ hρ hμ κ σ η t₀ L₁ L_Λ Δ θStar lam
      = limitingLMGFRemainder P c hγ₀ hγ₁ hτ ρ hρ hμ σ η t₀ L₁ L_Λ Δ lam +
          ∫ x in (0 : ℝ)..1,
            condLMGF κ (η • hessPowerScale P c hγ₀ hγ₁ hτ ρ η x lam) θStar :=
        limitingLMGF_def P c hγ₀ hγ₁ hτ ρ hρ hμ κ σ η t₀ L₁ L_Λ Δ θStar lam
    _ ≤ C_r * ‖lam‖ ^ 2 + ((1 / 2 : ℝ) * σ ^ 2 * η ^ 2) * ‖lam‖ ^ 2 :=
        add_le_add hr_lam hint_le
    _ = C * ‖lam‖ ^ 2 := by dsimp only [C]; ring

end LimitingLMGFDef

/-! ### 2. Row-Centered Residual and Theorem 1: Conditioned Limiting LMGF Upper Bound -/

section LimitingLMGFTheorem

/-- Row-centered stochastic policy gradient residual
$\Delta_n(\omega) = P_0 \theta_n(\omega) - \theta^\star_\tau$ along `spgStepSize η t₀`. -/
def rowCenteredSpgResidual {S A Ω : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hτ : 0 < τ) (ρ : PMF S) (η t₀ : ℝ) (θ₁ : Ω → EuclideanSpace ℝ (S × A))
    (Z : ℕ → Ω → EuclideanSpace ℝ (S × A)) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (S × A) :=
  rowCenterLogits (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z n ω) -
    softmaxOptLogits P c hγ₀ hγ₁ hτ

lemma rowCenteredSpgResidual_def {S A Ω : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hτ : 0 < τ) (ρ : PMF S) (η t₀ : ℝ) (θ₁ : Ω → EuclideanSpace ℝ (S × A))
    (Z : ℕ → Ω → EuclideanSpace ℝ (S × A)) :
    rowCenteredSpgResidual P c hγ₀ hγ₁ hτ ρ η t₀ θ₁ Z = fun n ω ↦
      rowCenterLogits (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z n ω) -
        softmaxOptLogits P c hγ₀ hγ₁ hτ := by
  rfl

@[simp, grind =]
lemma rowCenteredSpgResidual_apply {S A Ω : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hτ : 0 < τ) (ρ : PMF S) (η t₀ : ℝ) (θ₁ : Ω → EuclideanSpace ℝ (S × A))
    (Z : ℕ → Ω → EuclideanSpace ℝ (S × A)) (n : ℕ) (ω : Ω) :
    rowCenteredSpgResidual P c hγ₀ hγ₁ hτ ρ η t₀ θ₁ Z n ω =
      rowCenterLogits (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z n ω) -
        softmaxOptLogits P c hγ₀ hγ₁ hτ := by
  rfl

theorem measurable_rowCenteredSpgResidual {S A Ω : Type*} [MeasurableSpace Ω]
    [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hτ : 0 < τ) (ρ : PMF S) (η t₀ : ℝ) {θ₁ : Ω → EuclideanSpace ℝ (S × A)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (S × A)}
    (hθ₁ : Measurable θ₁) (hZ : ∀ n : ℕ, Measurable (Z n)) (n : ℕ) :
    Measurable (rowCenteredSpgResidual P c hγ₀ hγ₁ hτ ρ η t₀ θ₁ Z n) := by
  rw [rowCenteredSpgResidual_def]
  exact (rowCenterLogits.continuous.measurable.comp
    (measurable_spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) hθ₁ hZ n)).sub measurable_const

theorem rowCenterLogits_rowCenteredSpgResidual {S A Ω : Type*}
    [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hτ : 0 < τ) (ρ : PMF S) (η t₀ : ℝ) (θ₁ : Ω → EuclideanSpace ℝ (S × A))
    (Z : ℕ → Ω → EuclideanSpace ℝ (S × A)) (n : ℕ) (ω : Ω) :
    rowCenterLogits (rowCenteredSpgResidual P c hγ₀ hγ₁ hτ ρ η t₀ θ₁ Z n ω) =
      rowCenteredSpgResidual P c hγ₀ hγ₁ hτ ρ η t₀ θ₁ Z n ω := by
  rw [rowCenteredSpgResidual_apply, map_sub, rowCenterLogits_idem,
    rowCenterLogits_softmaxOptLogits]

private lemma log_linear_div_tendsto_zero {a b : ℝ} (ha : 1 ≤ a) (hb : 0 < b) :
    Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * Real.log (a + (t : ℝ) * b)) atTop (𝓝 0) := by
  have hup : Tendsto (fun t : ℕ ↦
      (t : ℝ)⁻¹ * Real.log (a + b) + Real.log (t : ℝ) / (t : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * Real.log (a + b)) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_nhds_zero_nat.mul_const (Real.log (a + b))
    have h2 : Tendsto (fun t : ℕ ↦ Real.log (t : ℝ) / (t : ℝ)) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    simpa using h1.add h2
  refine squeeze_zero' ?_ ?_ hup
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
    have harg : 1 ≤ a + (t : ℝ) * b := by nlinarith
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg t)) (Real.log_nonneg harg)
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
    have ht0 : (0 : ℝ) < (t : ℝ) := by linarith
    have hab : 0 < a + b := by linarith
    have hle : a + (t : ℝ) * b ≤ (a + b) * (t : ℝ) := by nlinarith
    have hlog : Real.log (a + (t : ℝ) * b) ≤ Real.log (a + b) + Real.log (t : ℝ) := by
      rw [← Real.log_mul hab.ne' ht0.ne']
      exact Real.log_le_log (by positivity) hle
    calc (t : ℝ)⁻¹ * Real.log (a + (t : ℝ) * b)
        ≤ (t : ℝ)⁻¹ * (Real.log (a + b) + Real.log (t : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr ht0.le)
      _ = (t : ℝ)⁻¹ * Real.log (a + b) + Real.log (t : ℝ) / (t : ℝ) := by
          rw [mul_add, div_eq_inv_mul]

private lemma plGlobalEvent_ne_zero {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω}
    {E : Set Ω} (hE_pos : 0 < prob.real E) : prob E ≠ 0 := fun h0 ↦ by
  have h1 := hE_pos
  rw [Measure.real, h0, ENNReal.toReal_zero] at h1
  exact lt_irrefl 0 h1

private lemma plGlobalEvent_sub_plPrefixEvent {S A Ω : Type*}
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hτ : 0 < τ) (ρ : PMF S) (ηSeq : ℕ → ℝ)
    (θ₁ : Ω → EuclideanSpace ℝ (S × A)) (Z : ℕ → Ω → EuclideanSpace ℝ (S × A))
    (μ : ℝ) (n : ℕ) :
    plGlobalEvent P c hγ₀ hγ₁ hτ ρ ηSeq θ₁ Z μ ⊆
      plPrefixEvent P c hγ₀ hγ₁ hτ ρ ηSeq θ₁ Z μ n := fun _ hω ↦
  mem_plPrefixEvent_iff.mpr fun m _ ↦ mem_plGlobalEvent_iff.mp hω m

private lemma limitingK_setup_bounds {S A Ω : Type*} [Fintype S] [Nonempty S]
    [Fintype A] [Nonempty A] (P : S → A → PMF S) (c : S → A → ℝ)
    {γ τ Δ σ η t₀ L₁ μ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S)
    {θ₁ : Ω → EuclideanSpace ℝ (S × A)} (hWarm : IsWarmStart P c τ hγ₀ hγ₁ ρ Δ θ₁)
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))}
    (hSG : IsSubGaussianNoise κ σ) (hL₁ : 0 < L₁)
    (hLip : LipschitzWith ⟨L₁, hL₁.le⟩ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ)) (hη : 0 < η)
    (ht₀_pl : let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
      let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
      let C₀ := 2 * L₁ * σ ^ 2
      σ ^ 2 / C_M < μ * η - 1 ∧
      μ * η ^ 2 * L₁ / ((μ * η - 1) - B₀ * C₀ * η ^ 2) - 1 ≤ t₀ ∧ L₁ * η - 2 ≤ t₀) :
    ∃ (hμ_pos : 0 < μ),
      let K := limitingK (S := S) (A := A) σ η t₀ L₁ μ Δ
      let c_QG := plQuadGrowthConst P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos
      (-1 < t₀) ∧ 0 < K ∧ 0 < c_QG ∧
      (2 * η ^ 2 * L₁ * (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2 ≤ K) ∧
      (∀ ω : Ω, (t₀ + 1) * (mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy (θ₁ ω)) ρ -
        mdpRegCostValue P c τ hγ₀ hγ₁
          (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)) ρ) ≤ K) ∧
      (let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
       let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
       let C₀ := 2 * L₁ * σ ^ 2
       (2 * η ^ 2 * L₁ * C_M) /
         ((μ * η - 1) - B₀ * C₀ * η ^ 2 - μ * η ^ 2 * L₁ / (t₀ + 2)) ≤ K) := by
  have hrec0 := rec_coeff_lt_one_and_ratio_le Fintype.card_pos hSG.pos_sigma hL₁ hη ht₀_pl.1
    ht₀_pl.2.1 0
  have hμ_pos : 0 < μ := hrec0.1
  have ht₀_gt : -1 < t₀ := hrec0.2.1
  let K := limitingK (S := S) (A := A) σ η t₀ L₁ μ Δ
  have hK_eq := limitingK_def (S := S) (A := A) σ η t₀ L₁ μ Δ
  have hK_B₀ : 2 * η ^ 2 * L₁ * (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2 ≤ K := by
    dsimp only [K]; rw [hK_eq]; exact le_max_left _ _
  have hK_pos : 0 < K := by
    have hσ := hSG.pos_sigma
    have : 0 < (Fintype.card (S × A) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    exact lt_of_lt_of_le (by positivity) hK_B₀
  have hc_QG_pos := plQuadGrowthConst_pos P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos
  have hsmooth := abs_mdpRegCostValue_sub_inner_le_of_lipschitzWith P c τ hγ₀ hγ₁ ρ hLip
  have hK_init : ∀ ω : Ω, (t₀ + 1) * (mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy (θ₁ ω)) ρ -
      mdpRegCostValue P c τ hγ₀ hγ₁
        (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)) ρ) ≤ K := fun ω ↦ by
    have hsub := subopt_init_le_half_lipschitz_mul_sq P c hγ₀ hγ₁ hτ ρ hL₁.le hWarm hsmooth
      (softmaxOptLogits_mem_optimalParamSet P c hγ₀ hγ₁ hτ ρ) ω
    have h1 := mul_le_mul_of_nonneg_left hsub (by linarith : 0 ≤ t₀ + 1)
    dsimp only [K]; rw [hK_eq]
    exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hK_unif : let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
      let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
      let C₀ := 2 * L₁ * σ ^ 2
      (2 * η ^ 2 * L₁ * C_M) /
        ((μ * η - 1) - B₀ * C₀ * η ^ 2 - μ * η ^ 2 * L₁ / (t₀ + 2)) ≤ K := by
    dsimp only [K]; rw [hK_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨hμ_pos, ht₀_gt, hK_pos, hc_QG_pos, hK_B₀, hK_init, hK_unif⟩

/-- **Theorem 1 (`lem:cumulant:LMGF`), integrability**: Conditioned on `E_μ` (`0 < prob.real E_μ`),
for every `lam` and `n : ℕ`, `exp ⟪lam, Δ_n ω⟫_ℝ` is `(prob[|E_μ])`-integrable. -/
theorem integrable_exp_inner_rowCentered_cond
    {S A Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ Δ σ η t₀ L₁ μ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S)
    {θ₁ : Ω → EuclideanSpace ℝ (S × A)} (hWarm : IsWarmStart P c τ hγ₀ hγ₁ ρ Δ θ₁)
    {Z : ℕ → Ω → EuclideanSpace ℝ (S × A)}
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))}
    (hZM : IsMarkovZeroMeanNoise prob
      (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z) θ₁ Z κ)
    (hSG : IsSubGaussianNoise κ σ) (hL₁ : 0 < L₁)
    (hLip : LipschitzWith ⟨L₁, hL₁.le⟩ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ)) (hη : 0 < η)
    (ht₀_pl : let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
      let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
      let C₀ := 2 * L₁ * σ ^ 2
      σ ^ 2 / C_M < μ * η - 1 ∧
      μ * η ^ 2 * L₁ / ((μ * η - 1) - B₀ * C₀ * η ^ 2) - 1 ≤ t₀ ∧ L₁ * η - 2 ≤ t₀)
    (hE_pos : 0 < prob.real
      (plGlobalEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ))
    (n : ℕ) (lam : EuclideanSpace ℝ (S × A)) :
    let E_μ := plGlobalEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ
    let Δ_n := rowCenteredSpgResidual P c hγ₀ hγ₁ hτ ρ η t₀ θ₁ Z n
    Integrable (fun ω ↦ Real.exp ⟪lam, Δ_n ω⟫_ℝ) (prob[|E_μ]) := by
  classical
  intro E_μ Δ_n
  have hE_ne0 := plGlobalEvent_ne_zero hE_pos
  have hΔ_meas : Measurable Δ_n := measurable_rowCenteredSpgResidual P c hγ₀ hγ₁ hτ ρ η t₀
    hZM.measurable_init hZM.measurable_noise n
  have hexp_meas : Measurable (fun ω ↦ Real.exp ⟪lam, Δ_n ω⟫_ℝ) :=
    Real.continuous_exp.measurable.comp
      ((continuous_const.inner continuous_id).measurable.comp hΔ_meas)
  obtain ⟨hμ_pos, ht₀_gt, hK_pos, hc_QG_pos, hK_B₀, hK_init, hK_unif⟩ :=
    limitingK_setup_bounds P c hγ₀ hγ₁ hτ ρ hWarm hSG hL₁ hLip hη ht₀_pl
  let K := limitingK (S := S) (A := A) σ η t₀ L₁ μ Δ
  let c_QG := plQuadGrowthConst P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos
  let α : ℝ := ((n : ℝ) + 1 + t₀) * c_QG / K
  have hα_pos : 0 < α := by
    have : 0 < (n : ℝ) + 1 + t₀ := by linarith [Nat.cast_nonneg (α := ℝ) n]
    positivity
  let δ₀ : ℝ := 2 * ‖lam‖ / α
  have hδ₀_nn : 0 ≤ δ₀ := by positivity
  have hint_on_E : IntegrableOn (fun ω ↦ Real.exp ⟪lam, Δ_n ω⟫_ℝ) E_μ prob := by
    let S₁ : Set Ω := E_μ ∩ {ω | ‖Δ_n ω‖ ≤ δ₀}
    let S₂ : Set Ω := E_μ ∩ {ω | δ₀ ≤ ‖Δ_n ω‖}
    have hE_meas := measurableSet_plGlobalEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀)
      hZM.measurable_init hZM.measurable_noise μ
    have hR_meas : Measurable (fun ω ↦ ‖Δ_n ω‖) := continuous_norm.measurable.comp hΔ_meas
    have hS₁_meas : MeasurableSet S₁ := hE_meas.inter (measurableSet_le hR_meas measurable_const)
    have hS₂_meas : MeasurableSet S₂ := hE_meas.inter (measurableSet_le measurable_const hR_meas)
    have hint1 : IntegrableOn (fun ω ↦ Real.exp ⟪lam, Δ_n ω⟫_ℝ) S₁ prob := by
      refine Integrable.of_bound hexp_meas.aestronglyMeasurable (Real.exp (‖lam‖ * δ₀)) ?_
      filter_upwards [ae_restrict_mem hS₁_meas] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hω.2 (norm_nonneg _))
    have hint2_dom : IntegrableOn (fun ω ↦ Real.exp (‖lam‖ * ‖Δ_n ω‖)) S₂ prob := by
      refine integrableOn_exp_mul_of_gaussian_tail prob hS₂_meas hR_meas hα_pos (norm_nonneg lam)
        hδ₀_nn ?_ (fun _ hω ↦ hω.2) (fun _ ↦ le_rfl)
      intro u hu
      have hc_QG := fun θ hθ ↦ plQuadGrowthConst_le P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos θ hθ
      have hsub : S₂ ∩ {ω | u ≤ ‖Δ_n ω‖} ⊆
          plPrefixEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ n ∩ {ω | u ≤ ‖Δ_n ω‖} :=
        Set.inter_subset_inter_left _ (Set.inter_subset_left.trans
          (plGlobalEvent_sub_plPrefixEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ n))
      exact (measureReal_mono hsub (measure_ne_top prob _)).trans
        ((exp_rowCentered_ball_tail_bound P c hγ₀ hγ₁ hτ ρ hWarm hZM hSG hL₁ hLip hη ht₀_pl
          hK_B₀ hK_init hK_unif hc_QG_pos hc_QG n (hδ₀_nn.trans hu)).trans_eq (by congr 2; ring))
    have hint2 : IntegrableOn (fun ω ↦ Real.exp ⟪lam, Δ_n ω⟫_ℝ) S₂ prob := by
      refine hint2_dom.mono' hexp_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      exact real_inner_le_norm _ _
    have hE_sub : E_μ ⊆ S₁ ∪ S₂ := fun ω hω ↦ by
      rcases le_total ‖Δ_n ω‖ δ₀ with h | h
      · exact Or.inl ⟨hω, h⟩
      · exact Or.inr ⟨hω, h⟩
    exact (hint1.union hint2).mono_set hE_sub
  exact hint_on_E.smul_measure (ENNReal.inv_ne_top.mpr hE_ne0)

private lemma cgf_rowCentered_cond_eventually_ge
    {S A Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ Δ σ η t₀ L₁ μ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S)
    {θ₁ : Ω → EuclideanSpace ℝ (S × A)} (hWarm : IsWarmStart P c τ hγ₀ hγ₁ ρ Δ θ₁)
    {Z : ℕ → Ω → EuclideanSpace ℝ (S × A)}
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))}
    (hZM : IsMarkovZeroMeanNoise prob
      (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z) θ₁ Z κ)
    (hSG : IsSubGaussianNoise κ σ) (hL₁ : 0 < L₁)
    (hLip : LipschitzWith ⟨L₁, hL₁.le⟩ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ)) (hη : 0 < η)
    (ht₀_pl : let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
      let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
      let C₀ := 2 * L₁ * σ ^ 2
      σ ^ 2 / C_M < μ * η - 1 ∧
      μ * η ^ 2 * L₁ / ((μ * η - 1) - B₀ * C₀ * η ^ 2) - 1 ≤ t₀ ∧ L₁ * η - 2 ≤ t₀)
    (hE_pos : 0 < prob.real
      (plGlobalEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ))
    (lam : EuclideanSpace ℝ (S × A)) :
    let E_μ := plGlobalEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ
    let ΔSeq := rowCenteredSpgResidual P c hγ₀ hγ₁ hτ ρ η t₀ θ₁ Z
    ∃ N : ℕ, 1 ≤ N ∧ ∀ t : ℕ, N ≤ t →
      Real.log (1 / 2) - ‖lam‖ ≤
        (t : ℝ)⁻¹ * Real.log (∫ ω, Real.exp ⟪(t : ℝ) • lam, ΔSeq t ω⟫_ℝ ∂(prob[|E_μ])) := by
  intro E_μ ΔSeq
  have hE_ne0 := plGlobalEvent_ne_zero hE_pos
  have _ := ProbabilityTheory.cond_isProbabilityMeasure hE_ne0
  obtain ⟨hμ_pos, _, _, hc_QG_pos, hK_B₀, hK_init, hK_unif⟩ :=
    limitingK_setup_bounds P c hγ₀ hγ₁ hτ ρ hWarm hSG hL₁ hLip hη ht₀_pl
  let K := limitingK (S := S) (A := A) σ η t₀ L₁ μ Δ
  let c_QG := plQuadGrowthConst P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos
  have htend : Tendsto (fun t : ℕ ↦
      Real.exp (1 - ((t : ℝ) + 1 + t₀) * c_QG * (1 : ℝ) ^ 2 / K)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hrate : 0 < c_QG * (1 : ℝ) ^ 2 / K := by positivity
    have harg : (fun t : ℕ ↦ 1 - ((t : ℝ) + 1 + t₀) * c_QG * (1 : ℝ) ^ 2 / K) =
        fun t : ℕ ↦ 1 + -((c_QG * (1 : ℝ) ^ 2 / K) * ((t : ℝ) + (1 + t₀))) := by
      ext t; ring
    rw [harg]
    exact tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp
      (Tendsto.const_mul_atTop hrate (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds (half_pos hE_pos)))
  refine ⟨max 1 N₀, le_max_left 1 N₀, fun t ht ↦ ?_⟩
  have ht1_nat : 1 ≤ t := (le_max_left 1 N₀).trans ht
  have htN₀ : N₀ ≤ t := (le_max_right 1 N₀).trans ht
  have hc_QG := fun θ hθ ↦ plQuadGrowthConst_le P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos θ hθ
  have hE_sub_t := plGlobalEvent_sub_plPrefixEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ t
  have htail := (measureReal_mono (Set.inter_subset_inter_left _ hE_sub_t)
    (measure_ne_top prob _)).trans (exp_rowCentered_ball_tail_bound P c hγ₀ hγ₁ hτ ρ hWarm hZM
      hSG hL₁ hLip hη ht₀_pl hK_B₀ hK_init hK_unif hc_QG_pos hc_QG t zero_le_one)
  have hE_tail_le : prob.real (E_μ ∩ {ω | (1 : ℝ) ≤ ‖ΔSeq t ω‖}) ≤ prob.real E_μ / 2 :=
    htail.trans (hN₀ t htN₀).le
  have hΔt_meas : Measurable (ΔSeq t) := measurable_rowCenteredSpgResidual P c hγ₀ hγ₁ hτ ρ η t₀
    hZM.measurable_init hZM.measurable_noise t
  let S_ge : Set Ω := {ω | (1 : ℝ) ≤ ‖ΔSeq t ω‖}
  have hSge_meas : MeasurableSet S_ge :=
    measurableSet_le measurable_const (continuous_norm.measurable.comp hΔt_meas)
  have hcond_ge : (prob[|E_μ]).real S_ge ≤ 1 / 2 := by
    have heq : (prob[|E_μ]).real S_ge = (prob.real E_μ)⁻¹ * prob.real (E_μ ∩ S_ge) := by
      change ((prob[|E_μ]) S_ge).toReal = (prob E_μ).toReal⁻¹ * (prob (E_μ ∩ S_ge)).toReal
      rw [ProbabilityTheory.cond_apply (measurableSet_plGlobalEvent P c hγ₀ hγ₁ hτ ρ
        (spgStepSize η t₀) hZM.measurable_init hZM.measurable_noise μ) prob S_ge,
        ENNReal.toReal_mul, ENNReal.toReal_inv]
    have hEp_ne : prob.real E_μ ≠ 0 := hE_pos.ne'
    rw [heq]
    calc (prob.real E_μ)⁻¹ * prob.real (E_μ ∩ S_ge)
        ≤ (prob.real E_μ)⁻¹ * (prob.real E_μ / 2) :=
          mul_le_mul_of_nonneg_left hE_tail_le (inv_nonneg.mpr hE_pos.le)
      _ = 1 / 2 := by field_simp [hEp_ne]
  have hcompl_ge : (1 / 2 : ℝ) ≤ (prob[|E_μ]).real S_geᶜ := by
    rw [probReal_compl_eq_one_sub hSge_meas]; linarith
  let C : ℝ := Real.exp (-(t : ℝ) * ‖lam‖)
  have hsub_C : S_geᶜ ⊆ {ω | C ≤ Real.exp ⟪(t : ℝ) • lam, ΔSeq t ω⟫_ℝ} := by
    intro ω hω
    have hlt1 : ‖ΔSeq t ω‖ < 1 := lt_of_not_ge hω
    have hinner : -(t : ℝ) * ‖lam‖ ≤ ⟪(t : ℝ) • lam, ΔSeq t ω⟫_ℝ := by
      have h1 : -⟪(t : ℝ) • lam, ΔSeq t ω⟫_ℝ ≤ |⟪(t : ℝ) • lam, ΔSeq t ω⟫_ℝ| := neg_le_abs _
      have h2 : |⟪(t : ℝ) • lam, ΔSeq t ω⟫_ℝ| ≤ ‖(t : ℝ) • lam‖ * ‖ΔSeq t ω‖ :=
        abs_real_inner_le_norm _ _
      have h3 : ‖(t : ℝ) • lam‖ * ‖ΔSeq t ω‖ ≤ ((t : ℝ) * ‖lam‖) * 1 := by
        rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg t)]
        exact mul_le_mul_of_nonneg_left hlt1.le (by positivity)
      linarith
    exact Real.exp_le_exp.mpr hinner
  have hint_cond := integrable_exp_inner_rowCentered_cond P c hγ₀ hγ₁ hτ ρ hWarm hZM hSG hL₁ hLip
    hη ht₀_pl hE_pos t ((t : ℝ) • lam)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := prob[|E_μ])
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hint_cond C
  have hlow_int : C * (1 / 2 : ℝ) ≤
      ∫ ω, Real.exp ⟪(t : ℝ) • lam, ΔSeq t ω⟫_ℝ ∂(prob[|E_μ]) :=
    (mul_le_mul_of_nonneg_left (hcompl_ge.trans (measureReal_mono hsub_C
      (measure_ne_top _ _))) (Real.exp_pos _).le).trans hmarkov
  have hlog_le := Real.log_le_log (by positivity : 0 < C * (1 / 2 : ℝ)) hlow_int
  rw [Real.log_mul (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hlog_le
  have ht0 : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1_nat
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht1_nat
  have hmul := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr ht0.le)
  have hlog_half : Real.log (1 / 2 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
  have hinv_le1 : (t : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
  have hhalf_bd : Real.log (1 / 2 : ℝ) ≤ (t : ℝ)⁻¹ * Real.log (1 / 2 : ℝ) := by
    simpa only [one_mul] using mul_le_mul_of_nonpos_right hinv_le1 hlog_half
  have hleft_eq : (t : ℝ)⁻¹ * (-(t : ℝ) * ‖lam‖ + Real.log (1 / 2 : ℝ)) =
      -‖lam‖ + (t : ℝ)⁻¹ * Real.log (1 / 2 : ℝ) := by
    rw [mul_add, ← mul_assoc, mul_neg, inv_mul_cancel₀ ht0.ne']; ring
  rw [hleft_eq] at hmul
  linarith

/-- Lower boundedness of the scaled CGF sequence
`(n + 1)⁻¹ log E[exp ⟪(n + 1) • lam, Δ_{n+1}⟫ | E_μ]` needed for `limsup` inequalities. -/
theorem isBoundedUnder_ge_cgf_rowCentered_cond
    {S A Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ Δ σ η t₀ L₁ μ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S)
    {θ₁ : Ω → EuclideanSpace ℝ (S × A)} (hWarm : IsWarmStart P c τ hγ₀ hγ₁ ρ Δ θ₁)
    {Z : ℕ → Ω → EuclideanSpace ℝ (S × A)}
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))}
    (hZM : IsMarkovZeroMeanNoise prob
      (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z) θ₁ Z κ)
    (hSG : IsSubGaussianNoise κ σ) (hL₁ : 0 < L₁)
    (hLip : LipschitzWith ⟨L₁, hL₁.le⟩ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ)) (hη : 0 < η)
    (ht₀_pl : let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
      let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
      let C₀ := 2 * L₁ * σ ^ 2
      σ ^ 2 / C_M < μ * η - 1 ∧
      μ * η ^ 2 * L₁ / ((μ * η - 1) - B₀ * C₀ * η ^ 2) - 1 ≤ t₀ ∧ L₁ * η - 2 ≤ t₀)
    (hE_pos : 0 < prob.real
      (plGlobalEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ))
    (lam : EuclideanSpace ℝ (S × A)) :
    let E_μ := plGlobalEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ
    let ΔSeq := rowCenteredSpgResidual P c hγ₀ hγ₁ hτ ρ η t₀ θ₁ Z
    IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦
      ((n + 1 : ℝ))⁻¹ * Real.log
        (∫ ω, Real.exp ⟪((n + 1 : ℝ)) • lam, ΔSeq (n + 1) ω⟫_ℝ ∂(prob[|E_μ]))) := by
  obtain ⟨N, _, hge⟩ := cgf_rowCentered_cond_eventually_ge P c hγ₀ hγ₁ hτ ρ hWarm hZM hSG hL₁
    hLip hη ht₀_pl hE_pos lam
  refine isBoundedUnder_of_eventually_ge (a := Real.log (1 / 2) - ‖lam‖)
    (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  simpa [Nat.cast_add, Nat.cast_one] using hge (n + 1) (by omega)

/-- Conditional scaled CGF upper bound for `t ≥ 2`: establishes both the explicit finite-`t`
upper bound and asymptotic convergence of the RHS to `limitingLMGF`. -/
private theorem cgf_rowCentered_cond_eventually_le
    {S A Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ Δ σ η t₀ L₁ L_Λ μ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S)
    {θ₁ : Ω → EuclideanSpace ℝ (S × A)} (hWarm : IsWarmStart P c τ hγ₀ hγ₁ ρ Δ θ₁)
    {Z : ℕ → Ω → EuclideanSpace ℝ (S × A)}
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))}
    (hZM : IsMarkovZeroMeanNoise prob
      (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z) θ₁ Z κ)
    (hSG : IsSubGaussianNoise κ σ) (hL₁ : 0 < L₁)
    (hLip : LipschitzWith ⟨L₁, hL₁.le⟩ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ))
    (hCLMGF : IsLipschitzCondLMGF κ L_Λ)
    (hκ_shift : L_Λ = 0 ∨ ∀ v θ, condLMGF κ v (rowCenterLogits θ) = condLMGF κ v θ)
    (hη : 0 < η)
    (ht₀_pl : let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
      let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
      let C₀ := 2 * L₁ * σ ^ 2
      σ ^ 2 / C_M < μ * η - 1 ∧
      μ * η ^ 2 * L₁ / ((μ * η - 1) - B₀ * C₀ * η ^ 2) - 1 ≤ t₀ ∧ L₁ * η - 2 ≤ t₀)
    (hE_pos : 0 < prob.real
      (plGlobalEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ))
    (lam : EuclideanSpace ℝ (S × A)) :
    let θ₀ := softmaxOptLogits P c hγ₀ hγ₁ hτ
    let E_μ := plGlobalEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ
    let ΔSeq := rowCenteredSpgResidual P c hγ₀ hγ₁ hτ ρ η t₀ θ₁ Z
    ∃ (hμ_pos : 0 < μ) (U : ℕ → ℝ),
      Tendsto U atTop
        (𝓝 (limitingLMGF P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos κ σ η t₀ L₁ L_Λ Δ θ₀ lam)) ∧
      ∀ t : ℕ, 2 ≤ t →
        (t : ℝ)⁻¹ * Real.log (∫ ω, Real.exp ⟪(t : ℝ) • lam, ΔSeq t ω⟫_ℝ ∂(prob[|E_μ])) ≤ U t := by
  intro θ₀ E_μ ΔSeq
  obtain ⟨hμ_pos, ht₀_gt, _, hc_QG_pos, hK_B₀, hK_init, hK_unif⟩ :=
    limitingK_setup_bounds P c hγ₀ hγ₁ hτ ρ hWarm hSG hL₁ hLip hη ht₀_pl
  let ηSeq := spgStepSize η t₀
  have hη_eig_strict := one_lt_eta_mul_rowCenterHessianEigenvalues_of_prob_pos P c hγ₀ hγ₁ hτ ρ
    hWarm hZM hSG hL₁ hLip hη ht₀_pl hK_B₀ hK_init hK_unif hc_QG_pos
    (fun θ hθ ↦ plQuadGrowthConst_le P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos θ hθ) hE_pos
  have hη_eig : ∀ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
      1 ≤ η * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i := fun i ↦ (hη_eig_strict i).le
  have hη₀ : spgStepSize η t₀ 0 ≤ (L₁ : ℝ)⁻¹ := by
    rw [spgStepSize_apply, Nat.cast_zero, zero_add,
      div_le_iff₀ (by linarith : (0 : ℝ) < 1 + t₀ + 1),
      ← mul_le_mul_iff_right₀ hL₁, mul_inv_cancel_left₀ hL₁.ne']
    linarith [ht₀_pl.2.2]
  let c_cond : ℝ := (prob.real E_μ)⁻¹
  have hc_cond_ge : 1 ≤ c_cond := by
    have hle1 : prob.real E_μ ≤ 1 :=
      (measureReal_mono (Set.subset_univ _) (measure_ne_top prob _)).trans_eq probReal_univ
    exact one_le_inv₀ hE_pos |>.mpr hle1
  let M₀_max := Real.exp (4 * (t₀ + 2) * ‖rowCenterLogits lam‖ * Δ)
  let c_outer := 2 * Real.exp 1 *
    Real.exp ((1 / 2 : ℝ) * σ ^ 2 * (4 * η * ‖rowCenterLogits lam‖) ^ 2)
  let r_lam := limitingLMGFRemainder P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos σ η t₀ L₁ L_Λ Δ lam
  let U : ℕ → ℝ := fun t ↦
    (t : ℝ)⁻¹ * Real.log (c_cond * M₀_max + (t : ℝ) * (c_cond * c_outer)) +
      r_lam + (t : ℝ)⁻¹ * ∑ j ∈ Finset.range t,
        condLMGF κ (ηSeq j • hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t (j + 1) lam) θ₀
  have hE_ne0 := plGlobalEvent_ne_zero hE_pos
  have _ := ProbabilityTheory.cond_isProbabilityMeasure hE_ne0
  have hc_M0 : 1 ≤ c_cond * M₀_max := by
    have ht2 : 0 ≤ t₀ + 2 := by linarith
    have hΔ := hWarm.pos_delta
    exact one_le_mul_of_one_le_of_one_le hc_cond_ge (Real.one_le_exp (by positivity))
  have hc_out : 0 < c_cond * c_outer := by
    have : 0 < c_cond := inv_pos.mpr hE_pos
    have : 0 < c_outer := by dsimp only [c_outer]; positivity
    positivity
  have hU_tend : Tendsto U atTop
      (𝓝 (limitingLMGF P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos κ σ η t₀ L₁ L_Λ Δ θ₀ lam)) := by
    have h1 := log_linear_div_tendsto_zero hc_M0 hc_out
    have h2 := tendsto_riemannSum_condLMGF_eq_integral_of_neg_one_lt P c hγ₀ hγ₁ hτ ρ hSG
      hLip hL₁ hη ht₀_gt hη₀ hη_eig lam θ₀
    simpa [U, limitingLMGF, r_lam, ηSeq] using (h1.add_const r_lam).add h2
  refine ⟨hμ_pos, U, hU_tend, fun t ht ↦ ?_⟩
  have hint_cond := integrable_exp_inner_rowCentered_cond P c hγ₀ hγ₁ hτ ρ hWarm hZM hSG hL₁ hLip
    hη ht₀_pl hE_pos t ((t : ℝ) • lam)
  have hint_pos : 0 < ∫ ω, Real.exp ⟪(t : ℝ) • lam, ΔSeq t ω⟫_ℝ ∂(prob[|E_μ]) :=
    integral_exp_pos hint_cond
  have hint_E : IntegrableOn (fun ω ↦ Real.exp ⟪(t : ℝ) • lam, ΔSeq t ω⟫_ℝ) E_μ prob := by
    have hsm : Integrable (fun ω ↦ Real.exp ⟪(t : ℝ) • lam, ΔSeq t ω⟫_ℝ)
        ((prob E_μ)⁻¹ • prob.restrict E_μ) := hint_cond
    have hinv0 : (prob E_μ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top prob _)
    have hinv_top : (prob E_μ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hE_ne0
    exact (integrable_smul_measure hinv0 hinv_top).mp hsm
  have hcond_eq : ∫ ω, Real.exp ⟪(t : ℝ) • lam, ΔSeq t ω⟫_ℝ ∂(prob[|E_μ]) =
      c_cond * ∫ ω in E_μ, Real.exp ⟪(t : ℝ) • lam, ΔSeq t ω⟫_ℝ ∂prob := by
    change ∫ ω, Real.exp ⟪(t : ℝ) • lam, ΔSeq t ω⟫_ℝ ∂((prob E_μ)⁻¹ • prob.restrict E_μ) = _
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]; rfl
  have hE_sub := plGlobalEvent_sub_plPrefixEvent P c hγ₀ hγ₁ hτ ρ ηSeq θ₁ Z μ t
  have hlint_bd := lintegral_exp_inner_rowCentered_pref_le P c hγ₀ hγ₁ hτ ρ hWarm hZM hSG hL₁ hLip
    hCLMGF hκ_shift hη ht₀_pl hη_eig hμ_pos ht₀_gt hK_unif lam ht
  have hint_pref_le : ∫ ω in E_μ, Real.exp ⟪(t : ℝ) • lam, ΔSeq t ω⟫_ℝ ∂prob ≤
      (M₀_max + (t : ℝ) * c_outer) * Real.exp ((t : ℝ) * r_lam +
        ∑ j ∈ Finset.range t, condLMGF κ (ηSeq j •
          hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t (j + 1) lam) θ₀) := by
    have hmono := lintegral_mono_set (μ := prob) (f := fun ω ↦
      ENNReal.ofReal (Real.exp ⟪(t : ℝ) • lam, ΔSeq t ω⟫_ℝ)) hE_sub
    have hofReal : ENNReal.ofReal (∫ ω in E_μ, Real.exp ⟪(t : ℝ) • lam, ΔSeq t ω⟫_ℝ ∂prob) =
        ∫⁻ ω in E_μ, ENNReal.ofReal (Real.exp ⟪(t : ℝ) • lam, ΔSeq t ω⟫_ℝ) ∂prob :=
      ofReal_integral_eq_lintegral_ofReal hint_E (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    rw [← hofReal] at hmono
    exact (ENNReal.ofReal_le_ofReal_iff (by
      have : 0 ≤ M₀_max := (Real.exp_pos _).le
      have : 0 ≤ c_outer := by dsimp only [c_outer]; positivity
      positivity)).mp (hmono.trans hlint_bd)
  have hcond_le : ∫ ω, Real.exp ⟪(t : ℝ) • lam, ΔSeq t ω⟫_ℝ ∂(prob[|E_μ]) ≤
      (c_cond * M₀_max + (t : ℝ) * (c_cond * c_outer)) * Real.exp ((t : ℝ) * r_lam +
        ∑ j ∈ Finset.range t, condLMGF κ (ηSeq j •
          hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t (j + 1) lam) θ₀) := by
    rw [hcond_eq]
    calc c_cond * ∫ ω in E_μ, Real.exp ⟪(t : ℝ) • lam, ΔSeq t ω⟫_ℝ ∂prob
        ≤ c_cond * ((M₀_max + (t : ℝ) * c_outer) * Real.exp ((t : ℝ) * r_lam +
            ∑ j ∈ Finset.range t, condLMGF κ (ηSeq j •
              hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t (j + 1) lam) θ₀)) :=
          mul_le_mul_of_nonneg_left hint_pref_le (inv_nonneg.mpr measureReal_nonneg)
      _ = (c_cond * M₀_max + (t : ℝ) * (c_cond * c_outer)) * _ := by ring
  have ht0 : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hlog_le := Real.log_le_log hint_pos hcond_le
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog_le
  refine (mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr ht0.le)).trans_eq ?_
  dsimp only [U]
  rw [mul_add, mul_add, ← mul_assoc (t : ℝ)⁻¹ (t : ℝ) r_lam, inv_mul_cancel₀ ht0.ne', one_mul]
  ring

/-- Upper boundedness of the scaled CGF sequence
`(n + 1)⁻¹ log E[exp ⟪(n + 1) • lam, Δ_{n+1}⟫ | E_μ]` needed for `EuclideanGartnerEllis`. -/
theorem isBoundedUnder_cgf_rowCentered_cond
    {S A Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ Δ σ η t₀ L₁ L_Λ μ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S)
    {θ₁ : Ω → EuclideanSpace ℝ (S × A)} (hWarm : IsWarmStart P c τ hγ₀ hγ₁ ρ Δ θ₁)
    {Z : ℕ → Ω → EuclideanSpace ℝ (S × A)}
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))}
    (hZM : IsMarkovZeroMeanNoise prob
      (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z) θ₁ Z κ)
    (hSG : IsSubGaussianNoise κ σ) (hL₁ : 0 < L₁)
    (hLip : LipschitzWith ⟨L₁, hL₁.le⟩ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ))
    (hCLMGF : IsLipschitzCondLMGF κ L_Λ)
    (hκ_shift : L_Λ = 0 ∨ ∀ v θ, condLMGF κ v (rowCenterLogits θ) = condLMGF κ v θ)
    (hη : 0 < η)
    (ht₀_pl : let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
      let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
      let C₀ := 2 * L₁ * σ ^ 2
      σ ^ 2 / C_M < μ * η - 1 ∧
      μ * η ^ 2 * L₁ / ((μ * η - 1) - B₀ * C₀ * η ^ 2) - 1 ≤ t₀ ∧ L₁ * η - 2 ≤ t₀)
    (hE_pos : 0 < prob.real
      (plGlobalEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ))
    (lam : EuclideanSpace ℝ (S × A)) :
    let E_μ := plGlobalEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ
    let ΔSeq := rowCenteredSpgResidual P c hγ₀ hγ₁ hτ ρ η t₀ θ₁ Z
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
      ((n + 1 : ℝ))⁻¹ * Real.log
        (∫ ω, Real.exp ⟪((n + 1 : ℝ)) • lam, ΔSeq (n + 1) ω⟫_ℝ ∂(prob[|E_μ]))) := by
  obtain ⟨_, U, hU, hle⟩ := cgf_rowCentered_cond_eventually_le P c hγ₀ hγ₁ hτ ρ hWarm hZM hSG
    hL₁ hLip hCLMGF hκ_shift hη ht₀_pl hE_pos lam
  have hU_shift : Tendsto (fun n : ℕ ↦ U (n + 1)) atTop (𝓝 _) :=
    hU.comp (tendsto_add_atTop_nat 1)
  refine hU_shift.isBoundedUnder_le.mono_le ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simpa [Nat.cast_add, Nat.cast_one] using hle (n + 1) (by omega)

/-- **Theorem 1 (`lem:cumulant:LMGF`)**: Conditioned on the global uniform PL event `E_μ`
(`0 < prob.real E_μ`), under Assumptions 1–4 (`IsWarmStart`, `IsMarkovZeroMeanNoise`,
`IsSubGaussianNoise`, `IsLipschitzCondLMGF`, and shift-invariance `hκ_shift`), `ht₀_pl`, and
`L₁`-Lipschitzness of `softmaxRegGrad`:
1. `0 < μ`, `-1 < t₀`, and `1 < η * ρ_i` for every row-centered eigenvalue `ρ_i` of
   `softmaxOptHessian`.
2. The remainder `r := limitingLMGFRemainder ...` satisfies `0 ≤ r lam`, `r 0 = 0`, and
   `∃ C_r ≥ 0, ∀ lam, ‖rowCenterLogits lam‖ ≤ 1 → r lam ≤ C_r * ‖rowCenterLogits lam‖ ^ 3`.
3. `Ψ := limitingLMGF ... θ₀` satisfies `0 ≤ Ψ lam`, `Ψ 0 = 0`, and
   `∃ C > 0, ∀ lam, ‖lam‖ ≤ 1 → Ψ lam ≤ C * ‖lam‖ ^ 2`.
4. The scaled conditioned LMGF satisfies `limsup_{t → ∞} (t : ℝ)⁻¹ log Γ_t(t • lam) ≤ Ψ lam`
   (and equivalently along `n + 1` for `EuclideanGartnerEllis`). -/
theorem limitingLMGF_upper_bound
    {S A Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ Δ σ η t₀ L₁ L_Λ μ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S)
    {θ₁ : Ω → EuclideanSpace ℝ (S × A)} (hWarm : IsWarmStart P c τ hγ₀ hγ₁ ρ Δ θ₁)
    {Z : ℕ → Ω → EuclideanSpace ℝ (S × A)}
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))}
    (hZM : IsMarkovZeroMeanNoise prob
      (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z) θ₁ Z κ)
    (hSG : IsSubGaussianNoise κ σ) (hL₁ : 0 < L₁)
    (hLip : LipschitzWith ⟨L₁, hL₁.le⟩ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ))
    (hCLMGF : IsLipschitzCondLMGF κ L_Λ)
    (hκ_shift : L_Λ = 0 ∨ ∀ v θ, condLMGF κ v (rowCenterLogits θ) = condLMGF κ v θ)
    (hη : 0 < η)
    (ht₀_pl : let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
      let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
      let C₀ := 2 * L₁ * σ ^ 2
      σ ^ 2 / C_M < μ * η - 1 ∧
      μ * η ^ 2 * L₁ / ((μ * η - 1) - B₀ * C₀ * η ^ 2) - 1 ≤ t₀ ∧ L₁ * η - 2 ≤ t₀)
    (hE_pos : 0 < prob.real
      (plGlobalEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ)) :
    let θ₀ := softmaxOptLogits P c hγ₀ hγ₁ hτ
    let E_μ := plGlobalEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ
    let ΔSeq := rowCenteredSpgResidual P c hγ₀ hγ₁ hτ ρ η t₀ θ₁ Z
    ∃ hμ_pos : 0 < μ,
      let r := limitingLMGFRemainder P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos σ η t₀ L₁ L_Λ Δ
      let Ψ := limitingLMGF P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos κ σ η t₀ L₁ L_Λ Δ θ₀
      (-1 < t₀) ∧
      (∀ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
        1 < η * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i) ∧
      (∀ lam, 0 ≤ r lam) ∧ r 0 = 0 ∧
      (∃ C_r ≥ 0, ∀ lam, ‖rowCenterLogits lam‖ ≤ 1 → r lam ≤ C_r * ‖rowCenterLogits lam‖ ^ 3) ∧
      (∀ lam, 0 ≤ Ψ lam) ∧ Ψ 0 = 0 ∧
      (∃ C > 0, ∀ lam, ‖lam‖ ≤ 1 → Ψ lam ≤ C * ‖lam‖ ^ 2) ∧
      (∀ lam, limsup (fun t : ℕ ↦
        (t : ℝ)⁻¹ * Real.log (∫ ω, Real.exp ⟪(t : ℝ) • lam, ΔSeq t ω⟫_ℝ ∂(prob[|E_μ])))
        atTop ≤ Ψ lam) ∧
      (∀ lam, limsup (fun n : ℕ ↦
        ((n + 1 : ℝ))⁻¹ * Real.log
          (∫ ω, Real.exp ⟪((n + 1 : ℝ)) • lam, ΔSeq (n + 1) ω⟫_ℝ ∂(prob[|E_μ])))
        atTop ≤ Ψ lam) := by
  intro θ₀ E_μ ΔSeq
  have _ := hZM.isMarkovKernel
  obtain ⟨hμ_pos, ht₀_gt, _, hc_QG_pos, hK_B₀, hK_init, hK_unif⟩ :=
    limitingK_setup_bounds P c hγ₀ hγ₁ hτ ρ hWarm hSG hL₁ hLip hη ht₀_pl
  have hη_eig_strict := one_lt_eta_mul_rowCenterHessianEigenvalues_of_prob_pos P c hγ₀ hγ₁ hτ ρ
    hWarm hZM hSG hL₁ hLip hη ht₀_pl hK_B₀ hK_init hK_unif hc_QG_pos
    (fun θ hθ ↦ plQuadGrowthConst_le P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos θ hθ) hE_pos
  have hη_eig : ∀ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
      1 ≤ η * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i := fun i ↦ (hη_eig_strict i).le
  refine ⟨hμ_pos, ht₀_gt, hη_eig_strict, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact limitingLMGFRemainder_nonneg P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos (σ := σ) (Δ := Δ)
      hη.le ht₀_gt hL₁.le hCLMGF.nonneg
  · exact limitingLMGFRemainder_zero P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos σ η t₀ L₁ L_Λ Δ
  · exact limitingLMGFRemainder_le_cubic P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos σ η t₀ L₁ L_Λ Δ
  · exact limitingLMGF_nonneg P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos hη.le ht₀_gt hL₁.le
      hCLMGF.nonneg hSG (fun θ ↦ ⟨hZM.integrable_id θ, hZM.integral_eq_zero θ⟩) θ₀
  · exact limitingLMGF_zero P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos κ σ η t₀ L₁ L_Λ Δ θ₀
  · exact limitingLMGF_le_sq_of_norm_le_one P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos hSG hη hη_eig θ₀
  · intro lam
    obtain ⟨_, U, hU, hle⟩ := cgf_rowCentered_cond_eventually_le P c hγ₀ hγ₁ hτ ρ hWarm hZM
      hSG hL₁ hLip hCLMGF hκ_shift hη ht₀_pl hE_pos lam
    obtain ⟨N, _, hge⟩ := cgf_rowCentered_cond_eventually_ge P c hγ₀ hγ₁ hτ ρ hWarm hZM hSG hL₁
      hLip hη ht₀_pl hE_pos lam
    rw [← hU.limsup_eq]
    exact limsup_le_limsup (eventually_atTop.mpr ⟨2, hle⟩)
      (isBoundedUnder_of_eventually_ge (a := Real.log (1 / 2) - ‖lam‖)
        (eventually_atTop.mpr ⟨N, hge⟩)).isCoboundedUnder_le
      hU.isBoundedUnder_le
  · intro lam
    obtain ⟨_, U, hU, hle⟩ := cgf_rowCentered_cond_eventually_le P c hγ₀ hγ₁ hτ ρ hWarm hZM
      hSG hL₁ hLip hCLMGF hκ_shift hη ht₀_pl hE_pos lam
    obtain ⟨N, _, hge⟩ := cgf_rowCentered_cond_eventually_ge P c hγ₀ hγ₁ hτ ρ hWarm hZM hSG hL₁
      hLip hη ht₀_pl hE_pos lam
    have hU_shift : Tendsto (fun n : ℕ ↦ U (n + 1)) atTop
        (𝓝 (limitingLMGF P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos κ σ η t₀ L₁ L_Λ Δ θ₀ lam)) :=
      hU.comp (tendsto_add_atTop_nat 1)
    rw [← hU_shift.limsup_eq]
    refine limsup_le_limsup ?_ ?_ hU_shift.isBoundedUnder_le
    · filter_upwards [eventually_ge_atTop 1] with n hn
      simpa only [Nat.cast_add, Nat.cast_one] using hle (n + 1) (by omega)
    · refine (isBoundedUnder_of_eventually_ge (a := Real.log (1 / 2) - ‖lam‖)
        (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)).isCoboundedUnder_le
      simpa only [Nat.cast_add, Nat.cast_one] using hge (n + 1) (by omega)

end LimitingLMGFTheorem

end Papers.arxiv_2311_07411

end
end
