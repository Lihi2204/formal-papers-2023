module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Sun, Li Shen, Hao Sun, Liang Ding,
   Dacheng Tao, "Efficient Federated Learning via Local Adaptive Amended Optimizer with Linear
   Speedup", arXiv:2308.00522 (v1), https://arxiv.org/abs/2308.00522v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00522.TrajectoryLifting

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Positivity

/-!
# Deterministic & Step-Size Counterexamples for Literal Claims in `arXiv:2308.00522v1`

Constructs compiling counterexamples on canonical `EuclideanSpace ℝ (Fin 1)` carriers for three
statements in `arXiv:2308.00522v1` whose literal printed hypotheses or constants fail:

1. `theorem_3_5_literal_counterexample`: Refutes the literal denominator `C * G_ϑ * T` in
   Theorem 3.5 (`src/convergence_analysis.tex:42`, `src/appendix.tex:569, 591`) on a homogeneous 1D
   trigonometric objective `F(x) = 1 - cos(x₀)`.
2. `theorem_3_5_stepsize_Gvartheta_counterexample`: Refutes the printed step-size condition
   `η * η_l ≤ 1 / (4 * L)` (`src/convergence_analysis.tex:40`, `src/appendix.tex:589`, missing the
   preconditioner bound `G_ϑ`) on a smooth 1D Huber objective (`L = 1`, `ε_v = 1/8`, `G_ϑ = 8`,
   `η * η_l = 1/4`), showing both `¬ (4 * L * G_ϑ * (η * η_l) ≤ 1)` and failure of the
   convergence inequality along the closed-loop Algorithm 3 trajectory.
3. `no_a_gamma_of_paper_eta_l_bound`: Disproves the `O(1 / √K)` local step-size claim in
   `src/appendix.tex:413, 429, 604` at `K = 10`, showing that `O(1 / K)`
   (`exists_a_gamma_of_eta_l_le`) is required to solve the condition equation (Eq. (19)) with
   `den ≥ 1/2` and `p ≤ 1 + 1 / (K - 1)`.

## Main declarations

- `Papers.arxiv_2308_00522.trigObj1D`, `Papers.arxiv_2308_00522.trigGrad1D`
- `Papers.arxiv_2308_00522.norm_eq_abs_of_fin_one`,
  `Papers.arxiv_2308_00522.linfNorm_eq_abs_of_fin_one`
- `Papers.arxiv_2308_00522.counterexampleParams`,
  `Papers.arxiv_2308_00522.theorem_3_5_literal_counterexample`
- `Papers.arxiv_2308_00522.huberObj1D`, `Papers.arxiv_2308_00522.huberGrad1D`,
  `Papers.arxiv_2308_00522.theorem_3_5_stepsize_Gvartheta_counterexample`
- `Papers.arxiv_2308_00522.no_a_gamma_of_paper_eta_l_bound`
-/

public section

open MeasureTheory
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2308_00522

noncomputable section

/-! ## Section 1: 1D Trigonometric Objective & Literal Theorem 3.5 Counterexample -/

section TrigCounterexample

/-- 1D trigonometric objective `F(x) = 1 - cos(x₀)` on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose]
def trigObj1D (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  1 - Real.cos (x.ofLp 0)

/-- Gradient `∇F(x) = (sin(x₀))` of `trigObj1D` on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose]
def trigGrad1D (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  constVec 1 (Real.sin (x.ofLp 0))

@[simp]
theorem trigGrad1D_apply (x : EuclideanSpace ℝ (Fin 1)) (j : Fin 1) :
    (trigGrad1D x).ofLp j = Real.sin (x.ofLp 0) := rfl

theorem trigObj1D_nonneg (x : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ trigObj1D x := by
  unfold trigObj1D
  linarith [Real.cos_le_one (x.ofLp 0)]

/-- Euclidean norm on `EuclideanSpace ℝ (Fin 1)` equals `|x 0|`. -/
theorem norm_eq_abs_of_fin_one (x : EuclideanSpace ℝ (Fin 1)) :
    ‖x‖ = |x.ofLp 0| := by
  have hsq : ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have habs : √(‖x‖ ^ 2) = √((x.ofLp 0) ^ 2) := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq_eq_abs] at habs

/-- `ℓ_∞` norm on `EuclideanSpace ℝ (Fin 1)` equals `|x 0|`. -/
theorem linfNorm_eq_abs_of_fin_one (x : EuclideanSpace ℝ (Fin 1)) :
    linfNorm x = |x.ofLp 0| := by
  apply le_antisymm
  · rw [linfNorm_le_iff (abs_nonneg (x.ofLp 0))]
    intro j
    fin_cases j
    exact le_rfl
  · exact abs_apply_le_linfNorm x 0

theorem norm_trigGrad1D_le_one (x : EuclideanSpace ℝ (Fin 1)) :
    ‖trigGrad1D x‖ ≤ 1 := by
  rw [norm_eq_abs_of_fin_one, trigGrad1D_apply]
  exact Real.abs_sin_le_one (x.ofLp 0)

theorem linfNorm_trigGrad1D_le_one (x : EuclideanSpace ℝ (Fin 1)) :
    linfNorm (trigGrad1D x) ≤ 1 := by
  rw [linfNorm_eq_abs_of_fin_one, trigGrad1D_apply]
  exact Real.abs_sin_le_one (x.ofLp 0)

theorem hasGradientAt_trigObj1D (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt trigObj1D (trigGrad1D x) x := by
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  have hcos : HasDerivAt (fun s : ℝ ↦ 1 - Real.cos s) (Real.sin (x.ofLp 0)) (x.ofLp 0) := by
    convert (hasDerivAt_const (x.ofLp 0) (1 : ℝ)).sub (Real.hasDerivAt_cos (x.ofLp 0)) using 1
    ring
  have hcomp := hcos.comp_hasFDerivAt x hproj
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hcomp using 1
  · rfl
  · ext v
    simp [PiLp.inner_apply, trigGrad1D, mul_comm]

theorem lipschitz_trigGrad1D (x y : EuclideanSpace ℝ (Fin 1)) :
    ‖trigGrad1D x - trigGrad1D y‖ ≤ 1 * ‖x - y‖ := by
  rw [one_mul, norm_eq_abs_of_fin_one, norm_eq_abs_of_fin_one]
  simp only [PiLp.sub_apply, trigGrad1D_apply]
  exact Real.abs_sin_sub_sin_le (x.ofLp 0) (y.ofLp 0)

/-- 2-client homogeneous 1D trigonometric instance satisfies `AssumptionSmoothness` (`L = 1`). -/
theorem trig1D_assumptionSmoothness :
    AssumptionSmoothness (d := 1) (m := 2)
      (fun _ : Fin 2 ↦ trigObj1D) (fun _ : Fin 2 ↦ trigGrad1D) 1 where
  L_nonneg := zero_le_one
  hasGrad := fun _ x ↦ hasGradientAt_trigObj1D x
  lipschitz := fun _ x y ↦ lipschitz_trigGrad1D x y

/-- 2-client deterministic 1D trigonometric instance satisfies `AssumptionBoundedStochGrad1`
with `σ_l = 0`. -/
theorem trig1D_assumptionBoundedStochGrad1 :
    AssumptionBoundedStochGrad1 (d := 1) (m := 2) (Measure.dirac ())
      (fun _ : Fin 2 ↦ trigGrad1D) (fun _ x _ ↦ trigGrad1D x) 0 where
  σ_l_nonneg := le_rfl
  meas := fun _ ↦ (measurable_of_assumptionSmoothness trig1D_assumptionSmoothness).1 0 |>.comp
    measurable_fst
  integrable := fun _ _ ↦ integrable_const _
  integrable_sq := fun _ _ ↦ integrable_const _
  unbiased := fun _ _ ↦ by simp
  variance_le := fun _ _ ↦ by simp

/-- 2-client 1D trigonometric instance satisfies `AssumptionBoundedStochGrad2` (`G_g = 1`). -/
theorem trig1D_assumptionBoundedStochGrad2 :
    AssumptionBoundedStochGrad2 (d := 1) (m := 2) (Ω := Unit)
      (fun _ : Fin 2 ↦ trigGrad1D) (fun _ x _ ↦ trigGrad1D x) 1 where
  G_g_nonneg := zero_le_one
  stoch_linf_le := fun _ x _ ↦ linfNorm_trigGrad1D_le_one x
  local_linf_le := fun _ x ↦ linfNorm_trigGrad1D_le_one x

/-- 2-client homogeneous 1D trigonometric instance satisfies
`AssumptionBoundedHeterogeneity` (`σ_g = 0`). -/
theorem trig1D_assumptionBoundedHeterogeneity :
    AssumptionBoundedHeterogeneity (d := 1) (m := 2)
      (fun _ : Fin 2 ↦ trigGrad1D) 0 where
  σ_g_nonneg := le_rfl
  heterogeneity_le := fun _ x ↦ by
    rw [globalGrad_const (by decide : 0 < 2), sub_self, norm_zero]

/-- Concrete FedLADA hyperparameters for the literal Theorem 3.5 counterexample:
`K = 2`, `η_l = 1/(2 * 10^8)`, `η_g = 1/2`, `β₁ = 1/2`, `β₂ = 0`, `α = 1/2`, `ε_v = 1/64`. -/
@[expose]
def counterexampleParams : FedLADAParams where
  ηl := 1 / (2 * (10 : ℝ) ^ 8)
  ηg := 1 / 2
  K := 2
  εv := 1 / 64
  α := 1 / 2
  β₁ := 1 / 2
  β₂ := 0

/-- Round count `T = 10^8` for the literal Theorem 3.5 counterexample. -/
@[expose]
def counterexampleT : ℕ := 10 ^ 8

/-- Initial vector `x^0 = (π/2)` in `EuclideanSpace ℝ (Fin 1)`. -/
@[expose]
def counterexampleInitX : EuclideanSpace ℝ (Fin 1) :=
  constVec 1 (Real.pi / 2)

/-- Closed-loop feedback family for `counterexampleRollout` (`S_t = {0}`). -/
@[expose]
def counterexampleFeedback : ℕ → Fin 2 → ℕ → EuclideanSpace ℝ (Fin 1) :=
  closedLoopGlobalFeedback counterexampleParams
    (fun _ ↦ ({0} : Finset (Fin 2)))
    counterexampleInitX
    (fun _ _ _ x ↦ trigGrad1D x)

/-- Closed-loop trajectory of Algorithm 3 (`fedLADARollout`) on `trigObj1D` (`S_t = {0}`). -/
@[expose]
def counterexampleRollout : ℕ → FedLADAGlobalState 1 :=
  fedLADARollout counterexampleParams
    (fun _ ↦ ({0} : Finset (Fin 2)))
    counterexampleInitX
    counterexampleFeedback

/-- Along `counterexampleRollout`, each round moves `z^t` by at most `η * η_l = 1 / (2 * 10^8)`. -/
theorem norm_counterexampleRollout_z_step_le (t : ℕ) :
    ‖(counterexampleRollout (t + 1)).z counterexampleParams -
        (counterexampleRollout t).z counterexampleParams‖ ≤
      counterexampleParams.effLR * counterexampleParams.ηl := by
  let cfg := counterexampleParams
  let S_seq : ℕ → Finset (Fin 2) := fun _ ↦ {0}
  have hηg : cfg.ηg ≠ 0 := by norm_num [cfg, counterexampleParams]
  have hηl : cfg.ηl ≠ 0 := by norm_num [cfg, counterexampleParams]
  have hK : cfg.K ≠ 0 := by decide
  have hα : cfg.α ≠ 0 := by norm_num [cfg, counterexampleParams]
  have hS : ∀ t', (S_seq t').Nonempty := fun _ ↦ Finset.singleton_nonempty 0
  have hz_step := fedLADARollout_z_succ cfg hηg hηl hK hα S_seq t (hS t)
    counterexampleInitX counterexampleFeedback
  change ‖(fedLADARollout cfg S_seq counterexampleInitX counterexampleFeedback (t + 1)).z cfg -
      (fedLADARollout cfg S_seq counterexampleInitX counterexampleFeedback t).z cfg‖ ≤
    cfg.effLR * cfg.ηl
  rw [hz_step, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num [cfg, counterexampleParams, FedLADAParams.effLR_def])]
  suffices hdir :
      ‖roundAdaptiveDirection cfg (S_seq t) (counterexampleRollout t)
        (counterexampleFeedback t)‖ ≤ 1 by
    change ‖roundAdaptiveDirection cfg (S_seq t)
      (fedLADARollout cfg S_seq counterexampleInitX counterexampleFeedback t)
      (counterexampleFeedback t)‖ ≤ 1 at hdir
    nlinarith [(by norm_num [cfg, counterexampleParams, FedLADAParams.effLR_def] :
      0 ≤ cfg.effLR * cfg.ηl)]
  have hβ1_0 : 0 ≤ cfg.β₁ := by norm_num [cfg, counterexampleParams]
  have hβ1_1 : cfg.β₁ ≤ 1 := by norm_num [cfg, counterexampleParams]
  have hβ2_0 : 0 ≤ cfg.β₂ := by norm_num [cfg, counterexampleParams]
  have hβ2_1 : cfg.β₂ ≤ 1 := by norm_num [cfg, counterexampleParams]
  have hε0 : 0 ≤ cfg.εv := by norm_num [cfg, counterexampleParams]
  have hε1 : cfg.εv ≤ 1 := by norm_num [cfg, counterexampleParams]
  have hg_le : ∀ t' i τ, linfNorm (counterexampleFeedback t' i τ) ≤ 1 :=
    fun _ _ _ ↦ linfNorm_trigGrad1D_le_one _
  have hv_ge_one : ∀ t', 1 ≤ (counterexampleRollout (t' + 1)).v 0 := by
    intro t'
    induction t' with
    | zero =>
      have hg1 : (counterexampleFeedback 0 0 1).ofLp 0 = 1 := by
        change (closedLoopFeedback cfg (counterexampleRollout 0).x
          (counterexampleRollout 0).v (counterexampleRollout 0).ga
          (fun _ x ↦ trigGrad1D x) 1).ofLp 0 = 1
        rw [closedLoopFeedback_one]
        change Real.sin (Real.pi / 2) = 1
        exact Real.sin_pi_div_two
      have hv1 :
          (fedLADALocalRollout cfg (counterexampleRollout 0).x
            (counterexampleRollout 0).v (counterexampleRollout 0).ga
            (counterexampleFeedback 0 0) 1).vHat 0 = 1 := by
        simp only [fedLADALocalRollout_succ, fedLADALocalRollout_zero,
          fedLADALocalStep_vHat, fedLADALocalInit_v,
          fedLADALocalInit_vHat, vecMax_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, vecSq_apply, hg1]
        norm_num [cfg, counterexampleParams, counterexampleRollout,
          fedLADARollout_zero, fedLADAGlobalInit_v, constVec_apply]
      have hmono := fedLADALocalRollout_vHat_mono cfg
        (counterexampleRollout 0).x (counterexampleRollout 0).v
        (counterexampleRollout 0).ga (counterexampleFeedback 0 0)
        (by decide : 1 ≤ cfg.K) 0
      rw [hv1] at hmono
      simpa [counterexampleRollout, fedLADARollout_succ, fedLADARoundStep_v,
        serverAverage_def, S_seq] using hmono
    | succ n ih =>
      have hmono := fedLADALocalRollout_vHat_ge_of_init cfg
        (counterexampleRollout (n + 1)).x (counterexampleRollout (n + 1)).v
        (counterexampleRollout (n + 1)).ga (counterexampleFeedback (n + 1) 0)
        (1 : ℝ) ih cfg.K
      simpa [counterexampleRollout, fedLADARollout_succ, fedLADARoundStep_v,
        serverAverage_def, S_seq] using hmono
  let st := counterexampleRollout t
  let g_0 := counterexampleFeedback t 0
  have hϑ_le_one : ∀ τ ∈ Finset.Icc 1 cfg.K,
      |(fedLADALocalRollout cfg st.x st.v st.ga g_0 τ).vartheta.ofLp 0| ≤ 1 := by
    intro τ hτ
    have hτ1 : 1 ≤ τ := (Finset.mem_Icc.mp hτ).1
    have hvHat_ge_one : 1 ≤ (fedLADALocalRollout cfg st.x st.v st.ga g_0 τ).vHat 0 := by
      rcases t with _ | n
      · have hg1 : (g_0 1).ofLp 0 = 1 := by
          change (closedLoopFeedback cfg (counterexampleRollout 0).x
            (counterexampleRollout 0).v (counterexampleRollout 0).ga
            (fun _ x ↦ trigGrad1D x) 1).ofLp 0 = 1
          rw [closedLoopFeedback_one]
          change Real.sin (Real.pi / 2) = 1
          exact Real.sin_pi_div_two
        have hv1 : (fedLADALocalRollout cfg st.x st.v st.ga g_0 1).vHat 0 = 1 := by
          simp only [fedLADALocalRollout_succ, fedLADALocalRollout_zero,
            fedLADALocalStep_vHat, fedLADALocalInit_v,
            fedLADALocalInit_vHat, vecMax_apply, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, vecSq_apply, hg1]
          norm_num [cfg, counterexampleParams, st, counterexampleRollout,
            fedLADARollout_zero, fedLADAGlobalInit_v, constVec_apply]
        have hmono := fedLADALocalRollout_vHat_mono cfg st.x st.v st.ga g_0 hτ1 0
        linarith
      · exact fedLADALocalRollout_vHat_ge_of_init cfg st.x st.v st.ga g_0 (1 : ℝ) (hv_ge_one n) τ
    simp only [FedLADALocalState.vartheta_apply]
    have hsqrt_ge : 1 ≤ √((fedLADALocalRollout cfg st.x st.v st.ga g_0 τ).vHat 0) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hvHat_ge_one
    rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ hsqrt_ge (Real.sqrt_nonneg _)
  have hm_le_one : ∀ τ ∈ Finset.Icc 1 cfg.K,
      |(fedLADALocalRollout cfg st.x st.v st.ga g_0 τ).m.ofLp 0| ≤ 1 := by
    intro τ _
    rw [← linfNorm_eq_abs_of_fin_one]
    exact (linfNorm_fedLADALocalRollout_m_le cfg hβ1_0 hβ1_1 st.x st.v st.ga g_0
      zero_le_one τ (fun s _ ↦ hg_le t 0 s)).2
  rw [norm_eq_abs_of_fin_one, roundAdaptiveDirection_def]
  have hIcc : Finset.Icc 1 cfg.K = {1, 2} := by decide
  have hcard : ((S_seq t).card : ℝ) = 1 := by simp [S_seq]
  have hK_val : (cfg.K : ℝ) = 2 := by rfl
  rw [hcard, hK_val, hIcc]
  simp only [S_seq, Finset.sum_singleton, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  simp only [PiLp.add_apply, hadamard_apply]
  have hm1 : |(fedLADALocalRollout cfg st.x st.v st.ga g_0 1).m.ofLp 0| ≤ 1 :=
    hm_le_one 1 (by decide)
  have hm2 : |(fedLADALocalRollout cfg st.x st.v st.ga g_0 2).m.ofLp 0| ≤ 1 :=
    hm_le_one 2 (by decide)
  have hϑ1 : |(fedLADALocalRollout cfg st.x st.v st.ga g_0 1).vartheta.ofLp 0| ≤ 1 :=
    hϑ_le_one 1 (by decide)
  have hϑ2 : |(fedLADALocalRollout cfg st.x st.v st.ga g_0 2).vartheta.ofLp 0| ≤ 1 :=
    hϑ_le_one 2 (by decide)
  have hprod1 :
      |(fedLADALocalRollout cfg st.x st.v st.ga g_0 1).m.ofLp 0 *
        (fedLADALocalRollout cfg st.x st.v st.ga g_0 1).vartheta.ofLp 0| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg ((fedLADALocalRollout cfg st.x st.v st.ga g_0 1).vartheta.ofLp 0)]
  have hprod2 :
      |(fedLADALocalRollout cfg st.x st.v st.ga g_0 2).m.ofLp 0 *
        (fedLADALocalRollout cfg st.x st.v st.ga g_0 2).vartheta.ofLp 0| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg ((fedLADALocalRollout cfg st.x st.v st.ga g_0 2).vartheta.ofLp 0)]
  have hadd := abs_add_le
    ((fedLADALocalRollout cfg st.x st.v st.ga g_0 1).m.ofLp 0 *
      (fedLADALocalRollout cfg st.x st.v st.ga g_0 1).vartheta.ofLp 0)
    ((fedLADALocalRollout cfg st.x st.v st.ga g_0 2).m.ofLp 0 *
      (fedLADALocalRollout cfg st.x st.v st.ga g_0 2).vartheta.ofLp 0)
  rw [abs_mul, abs_of_nonneg (by norm_num)]
  linarith

theorem norm_counterexampleRollout_z_sub_init_le (t : ℕ) :
    ‖(counterexampleRollout t).z counterexampleParams -
        (counterexampleRollout 0).z counterexampleParams‖ ≤
      (t : ℝ) * (counterexampleParams.effLR * counterexampleParams.ηl) := by
  induction t with
  | zero => simp
  | succ n ih =>
    have htri :
        ‖(counterexampleRollout (n + 1)).z counterexampleParams -
            (counterexampleRollout 0).z counterexampleParams‖ ≤
          ‖(counterexampleRollout (n + 1)).z counterexampleParams -
              (counterexampleRollout n).z counterexampleParams‖ +
            ‖(counterexampleRollout n).z counterexampleParams -
                (counterexampleRollout 0).z counterexampleParams‖ := by
      simpa using norm_sub_le_norm_sub_add_norm_sub
        ((counterexampleRollout (n + 1)).z counterexampleParams)
        ((counterexampleRollout n).z counterexampleParams)
        ((counterexampleRollout 0).z counterexampleParams)
    have hstep := norm_counterexampleRollout_z_step_le n
    push_cast
    linarith

theorem norm_grad_z_counterexample_ge_quarter (t : ℕ) (ht : t < counterexampleT) :
    (1 : ℝ) / 4 ≤
      ‖globalGrad (fun _ : Fin 2 ↦ trigGrad1D)
        ((counterexampleRollout t).z counterexampleParams)‖ ^ 2 := by
  let cfg := counterexampleParams
  let z_t := (counterexampleRollout t).z cfg
  let z_0 := (counterexampleRollout 0).z cfg
  have hz0_eq : z_0 = counterexampleInitX :=
    fedLADAGlobalInit_z (by norm_num [cfg, counterexampleParams]) counterexampleInitX
  have hdist : ‖z_t - z_0‖ ≤ 1 / 2 := by
    have h1 := norm_counterexampleRollout_z_sub_init_le t
    have ht_le : (t : ℝ) ≤ (counterexampleT : ℝ) := Nat.cast_le.mpr (le_of_lt ht)
    have hη : cfg.effLR * cfg.ηl = 1 / (2 * (counterexampleT : ℝ)) := by
      norm_num [cfg, counterexampleParams, counterexampleT, FedLADAParams.effLR_def]
    calc
      ‖z_t - z_0‖ ≤ (t : ℝ) * (cfg.effLR * cfg.ηl) := h1
      _ ≤ (counterexampleT : ℝ) * (1 / (2 * (counterexampleT : ℝ))) := by
          rw [← hη]
          exact mul_le_mul_of_nonneg_right ht_le (by rw [hη]; positivity)
      _ = 1 / 2 := by norm_num [counterexampleT]
  rw [globalGrad_const (by decide : 0 < 2)]
  have hsin_diff : |Real.sin (z_t.ofLp 0) - Real.sin (z_0.ofLp 0)| ≤ 1 / 2 := by
    have hlip := lipschitz_trigGrad1D z_t z_0
    rw [one_mul, norm_eq_abs_of_fin_one] at hlip
    simp only [PiLp.sub_apply, trigGrad1D_apply] at hlip
    exact hlip.trans hdist
  have hsin_z0 : Real.sin (z_0.ofLp 0) = 1 := by
    rw [hz0_eq]
    change Real.sin (Real.pi / 2) = 1
    exact Real.sin_pi_div_two
  rw [hsin_z0] at hsin_diff
  have hsin_ge : (1 : ℝ) / 2 ≤ Real.sin (z_t.ofLp 0) := by
    linarith [(abs_le.mp hsin_diff).1]
  have hnorm_ge : (1 : ℝ) / 2 ≤ ‖trigGrad1D z_t‖ := by
    rw [norm_eq_abs_of_fin_one, trigGrad1D_apply]
    exact hsin_ge.trans (le_abs_self _)
  nlinarith

/-- **Counterexample to the Literal Denominator of Theorem 3.5**
(`src/convergence_analysis.tex:39-52`, `src/appendix.tex:569, 591`):
under all assumptions and step-size bounds of Theorem 3.5, replacing `ϑ_min` with `G_ϑ = 64`
makes the literal RHS strictly smaller than the trajectory average squared gradient norm. -/
theorem theorem_3_5_literal_counterexample :
    let cfg := counterexampleParams
    let T := counterexampleT
    let F_loc : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ trigObj1D
    let gradF_loc : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ trigGrad1D
    let L : ℝ := 1
    let G_g : ℝ := 1
    let f_star : ℝ := 0
    let σ_l : ℝ := 0
    let σ_g : ℝ := 0
    let σ_u : ℝ := 1
    let G_ϑ : ℝ := 64
    let a : ℝ := 1
    let μ : ℝ := 1
    let m : ℕ := 2
    let S : ℕ := 1
    let z : ℕ → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ (counterexampleRollout t).z cfg
    let C := constC cfg.β₁ cfg.K
    let rhs_stated : ℝ :=
      (globalObj F_loc (z 0) - f_star) /
          (cfg.effLR * cfg.ηl * C * G_ϑ * (T : ℝ)) +
        constPsiStated cfg 1 S T L G_g G_ϑ σ_l σ_g σ_u a
    AssumptionSmoothness F_loc gradF_loc L ∧
      AssumptionBoundedStochGrad1 (Measure.dirac ()) gradF_loc
        (fun _ x (_ : Unit) ↦ trigGrad1D x) σ_l ∧
      AssumptionBoundedStochGrad2 gradF_loc
        (fun _ x (_ : Unit) ↦ trigGrad1D x) G_g ∧
      AssumptionBoundedHeterogeneity gradF_loc σ_g ∧
      (∀ x, ‖globalGrad gradF_loc x‖ ^ 2 ≤ σ_u ^ 2) ∧
      (∀ x, f_star ≤ globalObj F_loc x) ∧
      cfg.effLR * cfg.ηl ≤
        min (1 / (4 * L))
          (cfg.β₁ * (S : ℝ) * ((m : ℝ) - 1) * (1 + μ) /
            (32 * ((m : ℝ) - (S : ℝ)) * L * G_ϑ)) ∧
      cfg.ηl ≤ 1 / (2 * √(2 * cfg.α * (1 - cfg.β₁) * (cfg.K : ℝ)) * G_ϑ * L) ∧
      rhs_stated <
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖globalGrad gradF_loc (z t)‖ ^ 2 := by
  dsimp only
  have hsum_ge :
      (1 : ℝ) / 4 ≤
        (1 / (counterexampleT : ℝ)) *
          ∑ t ∈ Finset.range counterexampleT,
            ‖globalGrad (fun _ : Fin 2 ↦ trigGrad1D)
              ((counterexampleRollout t).z counterexampleParams)‖ ^ 2 := by
    have hle :
        ∑ _t ∈ Finset.range counterexampleT, ((1 : ℝ) / 4) ≤
          ∑ t ∈ Finset.range counterexampleT,
            ‖globalGrad (fun _ : Fin 2 ↦ trigGrad1D)
              ((counterexampleRollout t).z counterexampleParams)‖ ^ 2 :=
      Finset.sum_le_sum fun t ht ↦
        norm_grad_z_counterexample_ge_quarter t (Finset.mem_range.mp ht)
    calc
      (1 : ℝ) / 4 =
          (1 / (counterexampleT : ℝ)) *
            ∑ _t ∈ Finset.range counterexampleT, ((1 : ℝ) / 4) := by
        simp [counterexampleT]
      _ ≤ (1 / (counterexampleT : ℝ)) *
            ∑ t ∈ Finset.range counterexampleT,
              ‖globalGrad (fun _ : Fin 2 ↦ trigGrad1D)
                ((counterexampleRollout t).z counterexampleParams)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hle (by positivity [counterexampleT])
  have hz0 :
      globalObj (fun _ : Fin 2 ↦ trigObj1D)
        ((counterexampleRollout 0).z counterexampleParams) = 1 := by
    rw [globalObj_const (by decide : 0 < 2)]
    have hz0_eq : (counterexampleRollout 0).z counterexampleParams = counterexampleInitX :=
      fedLADAGlobalInit_z (by norm_num [counterexampleParams]) counterexampleInitX
    rw [hz0_eq]
    change 1 - Real.cos (Real.pi / 2) = 1
    rw [Real.cos_pi_div_two, sub_zero]
  refine ⟨trig1D_assumptionSmoothness, trig1D_assumptionBoundedStochGrad1,
    trig1D_assumptionBoundedStochGrad2, trig1D_assumptionBoundedHeterogeneity,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [globalGrad_const (by decide : 0 < 2)]
    have h := norm_trigGrad1D_le_one x
    nlinarith [norm_nonneg (trigGrad1D x)]
  · intro x
    rw [globalObj_const (by decide : 0 < 2)]
    exact trigObj1D_nonneg x
  · rw [le_min_iff]
    constructor <;> norm_num [counterexampleParams, FedLADAParams.effLR_def]
  · have hsqrt : √(2 * counterexampleParams.α * (1 - counterexampleParams.β₁) *
        (counterexampleParams.K : ℝ)) = 1 := by
      have : 2 * counterexampleParams.α * (1 - counterexampleParams.β₁) *
          (counterexampleParams.K : ℝ) = 1 := by
        norm_num [counterexampleParams]
      rw [this, Real.sqrt_one]
    rw [hsqrt]
    norm_num [counterexampleParams]
  · have hrhs_lt :
        (globalObj (fun _ : Fin 2 ↦ trigObj1D)
              ((counterexampleRollout 0).z counterexampleParams) - 0) /
            (counterexampleParams.effLR * counterexampleParams.ηl *
              constC counterexampleParams.β₁ counterexampleParams.K *
              64 * (counterexampleT : ℝ)) +
          constPsiStated counterexampleParams 1 1 counterexampleT 1 1 64 0 0 1 1 <
        1 / 4 := by
      rw [hz0]
      norm_num [counterexampleParams, counterexampleT, FedLADAParams.effLR_def,
        constPsi_stated_def, constC_def, constC1_def, constC2_def, constC3_def,
        constGc_def, constSigmaSq_def]
    exact lt_of_lt_of_le hrhs_lt hsum_ge

end TrigCounterexample

/-! ## Section 2: 1D Huber Counterexample to the Missing `G_ϑ` Step-Size Factor -/

section HubersAndStepSize

/-- Scalar Huber loss with threshold `1/4`: quadratic `s^2 / 2` on `[-1/4, 1/4]` and linear of
slope `±1/4` outside, giving a `C^1` function with `1`-Lipschitz bounded derivative
`clamp s (-1/4) (1/4)`. -/
@[expose]
def huberScalar (s : ℝ) : ℝ :=
  if s ≤ -(1 / 4 : ℝ) then -(1 / 4 : ℝ) * s - 1 / 32
  else if s ≤ (1 / 4 : ℝ) then s ^ 2 / 2
  else (1 / 4 : ℝ) * s - 1 / 32

/-- Definitional unfolding of `huberScalar`. -/
theorem huberScalar_def (s : ℝ) :
    huberScalar s =
      if s ≤ -(1 / 4 : ℝ) then -(1 / 4 : ℝ) * s - 1 / 32
      else if s ≤ (1 / 4 : ℝ) then s ^ 2 / 2
      else (1 / 4 : ℝ) * s - 1 / 32 := rfl

/-- Derivative `clamp s (-1/4) (1/4)` of `huberScalar`. -/
@[expose]
def huberDerivScalar (s : ℝ) : ℝ :=
  max (-(1 / 4 : ℝ)) (min (1 / 4 : ℝ) s)

/-- Definitional unfolding of `huberDerivScalar`. -/
theorem huberDerivScalar_def (s : ℝ) :
    huberDerivScalar s = max (-(1 / 4 : ℝ)) (min (1 / 4 : ℝ) s) := rfl

theorem huberScalar_nonneg (s : ℝ) : 0 ≤ huberScalar s := by
  unfold huberScalar
  split_ifs with h1 h2
  · linarith
  · positivity
  · linarith

theorem abs_huberDerivScalar_le (s : ℝ) : |huberDerivScalar s| ≤ 1 / 4 := by
  unfold huberDerivScalar
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

private lemma abs_max_sub_max_le_local (c a b : ℝ) : |max c a - max c b| ≤ |a - b| := by
  rw [abs_sub_le_iff]
  constructor
  · have h1 : max c a ≤ max c b + |a - b| :=
      max_le (le_add_of_le_of_nonneg (le_max_left c b) (abs_nonneg _))
        (by linarith [le_max_right c b, le_abs_self (a - b)])
    linarith
  · have h2 : max c b ≤ max c a + |a - b| :=
      max_le (le_add_of_le_of_nonneg (le_max_left c a) (abs_nonneg _))
        (by linarith [le_max_right c a, abs_sub_comm a b ▸ le_abs_self (b - a)])
    linarith

private lemma abs_min_sub_min_le_local (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  rw [abs_sub_le_iff]
  constructor
  · have h1 : min c a - |a - b| ≤ min c b :=
      le_min (sub_le_self _ (abs_nonneg _) |>.trans (min_le_left c a))
        (by linarith [min_le_right c a, le_abs_self (a - b)])
    linarith
  · have h2 : min c b - |a - b| ≤ min c a :=
      le_min (sub_le_self _ (abs_nonneg _) |>.trans (min_le_left c b))
        (by linarith [min_le_right c b, abs_sub_comm a b ▸ le_abs_self (b - a)])
    linarith

theorem lipschitz_huberDerivScalar (s t : ℝ) :
    |huberDerivScalar s - huberDerivScalar t| ≤ |s - t| := by
  unfold huberDerivScalar
  exact (abs_max_sub_max_le_local _ _ _).trans (abs_min_sub_min_le_local _ _ _)

private lemma huberScalar_quad_bound (s t : ℝ) :
    |huberScalar t - huberScalar s - huberDerivScalar s * (t - s)| ≤ (t - s) ^ 2 := by
  unfold huberScalar huberDerivScalar
  rcases le_or_gt s (-(1 / 4 : ℝ)) with hs1 | hs1
  · have hs_d : max (-(1 / 4 : ℝ)) (min (1 / 4 : ℝ) s) = -(1 / 4) := by
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    simp only [hs1, ↓reduceIte, hs_d]
    rcases le_or_gt t (-(1 / 4 : ℝ)) with ht1 | ht1
    · simp only [ht1, ↓reduceIte]
      have hz : -(1 / 4 : ℝ) * t - 1 / 32 - (-(1 / 4) * s - 1 / 32) -
          -(1 / 4) * (t - s) = 0 := by ring
      rw [hz, abs_zero]
      exact sq_nonneg (t - s)
    · have ht1' : ¬ t ≤ -(1 / 4 : ℝ) := not_le_of_gt ht1
      rcases le_or_gt t (1 / 4 : ℝ) with ht2 | ht2
      · simp only [ht1', ht2, ↓reduceIte]
        have heq : t ^ 2 / 2 - (-(1 / 4 : ℝ) * s - 1 / 32) - -(1 / 4) * (t - s) =
            (t + 1 / 4) ^ 2 / 2 := by ring
        rw [heq, abs_of_nonneg (by positivity)]
        nlinarith
      · have ht2' : ¬ t ≤ (1 / 4 : ℝ) := not_le_of_gt ht2
        simp only [ht1', ht2', ↓reduceIte]
        have heq : (1 / 4 : ℝ) * t - 1 / 32 - (-(1 / 4) * s - 1 / 32) - -(1 / 4) * (t - s) =
            (1 / 2) * t := by ring
        rw [heq, abs_of_pos (by linarith)]
        nlinarith [sq_nonneg (t - 1 / 4)]
  · have hs1' : ¬ s ≤ -(1 / 4 : ℝ) := not_le_of_gt hs1
    rcases le_or_gt s (1 / 4 : ℝ) with hs2 | hs2
    · have hs_d : max (-(1 / 4 : ℝ)) (min (1 / 4 : ℝ) s) = s := by
        rw [min_eq_right hs2, max_eq_right (by linarith)]
      simp only [hs1', hs2, ↓reduceIte, hs_d]
      rcases le_or_gt t (-(1 / 4 : ℝ)) with ht1 | ht1
      · simp only [ht1, ↓reduceIte]
        have heq : -(1 / 4 : ℝ) * t - 1 / 32 - s ^ 2 / 2 - s * (t - s) =
            ((t - s) ^ 2 - (t + 1 / 4) ^ 2) / 2 := by ring
        rw [heq, abs_le]
        constructor <;> nlinarith
      · have ht1' : ¬ t ≤ -(1 / 4 : ℝ) := not_le_of_gt ht1
        rcases le_or_gt t (1 / 4 : ℝ) with ht2 | ht2
        · simp only [ht1', ht2, ↓reduceIte]
          have heq : t ^ 2 / 2 - s ^ 2 / 2 - s * (t - s) = (t - s) ^ 2 / 2 := by ring
          rw [heq, abs_of_nonneg (by positivity)]
          nlinarith [sq_nonneg (t - s)]
        · have ht2' : ¬ t ≤ (1 / 4 : ℝ) := not_le_of_gt ht2
          simp only [ht1', ht2', ↓reduceIte]
          have heq : (1 / 4 : ℝ) * t - 1 / 32 - s ^ 2 / 2 - s * (t - s) =
              ((t - s) ^ 2 - (t - 1 / 4) ^ 2) / 2 := by ring
          rw [heq, abs_le]
          constructor <;> nlinarith
    · have hs2' : ¬ s ≤ (1 / 4 : ℝ) := not_le_of_gt hs2
      have hs_d : max (-(1 / 4 : ℝ)) (min (1 / 4 : ℝ) s) = 1 / 4 := by
        rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
      simp only [hs1', hs2', ↓reduceIte, hs_d]
      rcases le_or_gt t (-(1 / 4 : ℝ)) with ht1 | ht1
      · simp only [ht1, ↓reduceIte]
        have heq : -(1 / 4 : ℝ) * t - 1 / 32 - ((1 / 4) * s - 1 / 32) - (1 / 4) * (t - s) =
            -((1 / 2 : ℝ) * t) := by ring
        rw [heq, abs_of_pos (by linarith)]
        nlinarith [sq_nonneg (t + 1 / 4)]
      · have ht1' : ¬ t ≤ -(1 / 4 : ℝ) := not_le_of_gt ht1
        rcases le_or_gt t (1 / 4 : ℝ) with ht2 | ht2
        · simp only [ht1', ht2, ↓reduceIte]
          have heq : t ^ 2 / 2 - ((1 / 4 : ℝ) * s - 1 / 32) - (1 / 4) * (t - s) =
              (t - 1 / 4) ^ 2 / 2 := by ring
          rw [heq, abs_of_nonneg (by positivity)]
          nlinarith
        · have ht2' : ¬ t ≤ (1 / 4 : ℝ) := not_le_of_gt ht2
          simp only [ht1', ht2', ↓reduceIte]
          have hz : (1 / 4 : ℝ) * t - 1 / 32 - ((1 / 4) * s - 1 / 32) -
              (1 / 4) * (t - s) = 0 := by ring
          rw [hz, abs_zero]
          exact sq_nonneg (t - s)

theorem hasDerivAt_huberScalar (s : ℝ) :
    HasDerivAt huberScalar (huberDerivScalar s) s := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at hh
  have h1 := huberScalar_quad_bound s (s + h)
  have hsub : s + h - s = h := by ring
  rw [hsub] at h1
  simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm h (huberDerivScalar s)] using
    h1.trans (by
      rw [← sq_abs h, sq]
      exact mul_le_mul_of_nonneg_right hh.le (abs_nonneg h))

/-- 1D Huber objective on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose]
def huberObj1D (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  huberScalar (x.ofLp 0)

/-- Gradient of `huberObj1D` on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose]
def huberGrad1D (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  constVec 1 (huberDerivScalar (x.ofLp 0))

@[simp]
theorem huberGrad1D_apply (x : EuclideanSpace ℝ (Fin 1)) (j : Fin 1) :
    (huberGrad1D x).ofLp j = huberDerivScalar (x.ofLp 0) := rfl

theorem hasGradientAt_huberObj1D (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt huberObj1D (huberGrad1D x) x := by
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  have hcomp := (hasDerivAt_huberScalar (x.ofLp 0)).comp_hasFDerivAt x hproj
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hcomp using 1
  · rfl
  · ext v
    simp [PiLp.inner_apply, huberGrad1D, mul_comm]

theorem huber1D_assumptionSmoothness :
    AssumptionSmoothness (d := 1) (m := 1)
      (fun _ : Fin 1 ↦ huberObj1D) (fun _ : Fin 1 ↦ huberGrad1D) 1 where
  L_nonneg := zero_le_one
  hasGrad := fun _ x ↦ hasGradientAt_huberObj1D x
  lipschitz := fun _ x y ↦ by
    rw [one_mul, norm_eq_abs_of_fin_one, norm_eq_abs_of_fin_one]
    simp only [PiLp.sub_apply, huberGrad1D_apply]
    exact lipschitz_huberDerivScalar (x.ofLp 0) (y.ofLp 0)

theorem huber1D_assumptionBoundedStochGrad1 :
    AssumptionBoundedStochGrad1 (d := 1) (m := 1) (Measure.dirac ())
      (fun _ : Fin 1 ↦ huberGrad1D) (fun _ x _ ↦ huberGrad1D x) 0 where
  σ_l_nonneg := le_rfl
  meas := fun _ ↦ (measurable_of_assumptionSmoothness huber1D_assumptionSmoothness).1 0 |>.comp
    measurable_fst
  integrable := fun _ _ ↦ integrable_const _
  integrable_sq := fun _ _ ↦ integrable_const _
  unbiased := fun _ _ ↦ by simp
  variance_le := fun _ _ ↦ by simp

theorem huber1D_assumptionBoundedStochGrad2 :
    AssumptionBoundedStochGrad2 (d := 1) (m := 1) (Ω := Unit)
      (fun _ : Fin 1 ↦ huberGrad1D) (fun _ x _ ↦ huberGrad1D x) (1 / 4) where
  G_g_nonneg := by norm_num
  stoch_linf_le := fun _ x _ ↦ by
    rw [linfNorm_eq_abs_of_fin_one, huberGrad1D_apply]
    exact abs_huberDerivScalar_le (x.ofLp 0)
  local_linf_le := fun _ x ↦ by
    rw [linfNorm_eq_abs_of_fin_one, huberGrad1D_apply]
    exact abs_huberDerivScalar_le (x.ofLp 0)

theorem huber1D_assumptionBoundedHeterogeneity :
    AssumptionBoundedHeterogeneity (d := 1) (m := 1)
      (fun _ : Fin 1 ↦ huberGrad1D) 0 where
  σ_g_nonneg := le_rfl
  heterogeneity_le := fun _ x ↦ by
    rw [globalGrad_const (by decide : 0 < 1), sub_self, norm_zero]

/-- Parameters for the missing-`G_ϑ` step-size counterexample (`src/convergence_analysis.tex:40`):
`K = 1`, `η_l = 1/2048`, `η_g = 512` (`η_eff = 1/4 = 1/(4*L)`), `ε_v = 1/8` (`G_ϑ = 8`),
`β₁ = 0`, `β₂ = 0`, `α = 1`. -/
@[expose]
def stepsizeGϑParams : FedLADAParams where
  ηl := 1 / 2048
  ηg := 512
  K := 1
  εv := 1 / 8
  α := 1
  β₁ := 0
  β₂ := 0

/-- Round count `T = 10^8` for the missing-`G_ϑ` step-size counterexample. -/
@[expose]
def stepsizeGϑT : ℕ := 10 ^ 8

/-- Initial parameter vector `x^0 = (1/16)` for the missing-`G_ϑ` step-size counterexample. -/
@[expose]
def stepsizeGϑInitX : EuclideanSpace ℝ (Fin 1) :=
  constVec 1 (1 / 16)

/-- Closed-loop feedback family for `stepsizeGϑRollout` on `huberGrad1D`. -/
@[expose]
def stepsizeGϑFeedback : ℕ → Fin 1 → ℕ → EuclideanSpace ℝ (Fin 1) :=
  closedLoopGlobalFeedback stepsizeGϑParams
    (fun _ ↦ ({0} : Finset (Fin 1)))
    stepsizeGϑInitX
    (fun _ _ _ x ↦ huberGrad1D x)

/-- Closed-loop trajectory of Algorithm 3 (`fedLADARollout`) on `huberObj1D` oscillating on
`±1/16`. -/
@[expose]
def stepsizeGϑRollout : ℕ → FedLADAGlobalState 1 :=
  fedLADARollout stepsizeGϑParams
    (fun _ ↦ ({0} : Finset (Fin 1)))
    stepsizeGϑInitX
    stepsizeGϑFeedback

private lemma stepsizeGϑ_rollout_inv (t : ℕ) :
    ((stepsizeGϑRollout t).x).ofLp 0 = (-1 : ℝ) ^ t * (1 / 16) ∧
      ((stepsizeGϑRollout t).v).ofLp 0 ≤ (1 / 8 : ℝ) ^ 2 := by
  let cfg := stepsizeGϑParams
  let S_seq : ℕ → Finset (Fin 1) := fun _ ↦ {0}
  have hx0_val : (stepsizeGϑRollout 0).x.ofLp 0 = 1 / 16 := rfl
  have hv0_val : (stepsizeGϑRollout 0).v.ofLp 0 = (1 / 8 : ℝ) ^ 2 := rfl
  induction t with
  | zero => exact ⟨by simpa using hx0_val, le_of_eq hv0_val⟩
  | succ n ih =>
    rcases ih with ⟨ihx, ihv⟩
    let st := stepsizeGϑRollout n
    have hx_le : |st.x.ofLp 0| ≤ 1 / 16 := by
      change |(stepsizeGϑRollout n).x.ofLp 0| ≤ 1 / 16
      rw [ihx, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      norm_num
    have hgrad_val : huberDerivScalar (st.x.ofLp 0) = st.x.ofLp 0 := by
      unfold huberDerivScalar
      have h1 : st.x.ofLp 0 ≤ 1 / 4 := (le_abs_self _).trans (hx_le.trans (by norm_num))
      have h2 : -(1 / 4 : ℝ) ≤ st.x.ofLp 0 := by linarith [(abs_le.mp hx_le).1]
      rw [min_eq_right h1, max_eq_right h2]
    have hg1 : (stepsizeGϑFeedback n 0 1).ofLp 0 = st.x.ofLp 0 := by
      change (closedLoopFeedback cfg
        (closedLoopGlobalRollout cfg S_seq stepsizeGϑInitX (fun _ _ _ x ↦ huberGrad1D x) n).x
        _ _ (fun _ x ↦ huberGrad1D x) 1).ofLp 0 = st.x.ofLp 0
      rw [closedLoopFeedback_one]
      have hcl : closedLoopGlobalRollout cfg S_seq stepsizeGϑInitX
          (fun _ _ _ x ↦ huberGrad1D x) n = st :=
        (fedLADARollout_closedLoopGlobalFeedback cfg S_seq stepsizeGϑInitX
          (fun _ _ _ x ↦ huberGrad1D x) n).symm
      rw [hcl]
      exact hgrad_val
    have hv_next_eq :
        (fedLADALocalRollout cfg st.x st.v st.ga (stepsizeGϑFeedback n 0) 1).v.ofLp 0 =
          (st.x.ofLp 0) ^ 2 := by
      simp only [fedLADALocalRollout_succ, fedLADALocalRollout_zero, fedLADALocalStep_v,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vecSq_apply, hg1]
      norm_num [cfg, stepsizeGϑParams]
      ring
    have hv_sq_le : (st.x.ofLp 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx_le.trans (by norm_num)) 2
    have hvHat_eq :
        (fedLADALocalRollout cfg st.x st.v st.ga (stepsizeGϑFeedback n 0) 1).vHat.ofLp 0 =
          (1 / 8 : ℝ) ^ 2 := by
      have hv_ge : (1 / 8 : ℝ) ^ 2 ≤ st.v.ofLp 0 :=
        fedLADARollout_v_ge_eps_sq cfg S_seq (fun _ ↦ Finset.singleton_nonempty 0)
          stepsizeGϑInitX stepsizeGϑFeedback n 0
      have hv_eq : st.v.ofLp 0 = (1 / 8 : ℝ) ^ 2 := le_antisymm ihv hv_ge
      simp only [fedLADALocalRollout_succ, fedLADALocalRollout_zero, fedLADALocalStep_vHat,
        fedLADALocalInit_vHat, vecMax_apply]
      change max
        ((fedLADALocalRollout cfg st.x st.v st.ga (stepsizeGϑFeedback n 0) 1).v.ofLp 0)
        (st.v.ofLp 0) = (1 / 8 : ℝ) ^ 2
      rw [hv_next_eq, hv_eq]
      exact max_eq_right hv_sq_le
    have hϑ1 :
        (fedLADALocalRollout cfg st.x st.v st.ga (stepsizeGϑFeedback n 0) 1).vartheta.ofLp 0 =
          8 := by
      simp only [FedLADALocalState.vartheta_apply]
      change 1 / √((fedLADALocalRollout cfg st.x st.v st.ga
        (stepsizeGϑFeedback n 0) 1).vHat.ofLp 0) = 8
      rw [hvHat_eq, Real.sqrt_sq (by norm_num)]
      norm_num
    have hm1 :
        (fedLADALocalRollout cfg st.x st.v st.ga (stepsizeGϑFeedback n 0) 1).m.ofLp 0 =
          st.x.ofLp 0 := by
      simp only [fedLADALocalRollout_succ, fedLADALocalRollout_zero, fedLADALocalStep_m,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hg1]
      norm_num [cfg, stepsizeGϑParams]
    have hx_loc1 :
        (fedLADALocalRollout cfg st.x st.v st.ga (stepsizeGϑFeedback n 0) 1).x.ofLp 0 =
          st.x.ofLp 0 - (1 / 2048) * (8 * st.x.ofLp 0) := by
      simp only [fedLADALocalRollout_succ, fedLADALocalRollout_zero, fedLADALocalStep_x,
        fedLADALocalInit_x, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        hadamard_apply]
      change st.x.ofLp 0 - cfg.ηl * (cfg.α *
        ((fedLADALocalRollout cfg st.x st.v st.ga (stepsizeGϑFeedback n 0) 1).m.ofLp 0 *
          (fedLADALocalRollout cfg st.x st.v st.ga (stepsizeGϑFeedback n 0) 1).vartheta.ofLp 0) +
        (1 - cfg.α) * st.ga.ofLp 0) = _
      rw [hm1, hϑ1]
      norm_num [cfg, stepsizeGϑParams]
      ring
    have hx_next :
        (stepsizeGϑRollout (n + 1)).x.ofLp 0 = (-1 : ℝ) ^ (n + 1) * (1 / 16) := by
      change (fedLADARoundStep cfg {0} st (stepsizeGϑFeedback n)).x.ofLp 0 = _
      rw [fedLADARoundStep_x]
      simp only [serverAverage_def, Finset.card_singleton, Nat.cast_one, div_one, one_smul,
        Finset.sum_singleton, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      change st.x.ofLp 0 - cfg.ηg * (st.x.ofLp 0 -
        (fedLADALocalRollout cfg st.x st.v st.ga (stepsizeGϑFeedback n 0) 1).x.ofLp 0) = _
      rw [hx_loc1]
      have hneg : (-1 : ℝ) ^ (n + 1) * (1 / 16) = -((-1 : ℝ) ^ n * (1 / 16)) := by
        rw [pow_succ]; ring
      rw [hneg, ← ihx]
      norm_num [cfg, stepsizeGϑParams]
      ring
    have hv_next : (stepsizeGϑRollout (n + 1)).v.ofLp 0 ≤ (1 / 8 : ℝ) ^ 2 := by
      change (fedLADARoundStep cfg {0} st (stepsizeGϑFeedback n)).v.ofLp 0 ≤ (1 / 8 : ℝ) ^ 2
      rw [fedLADARoundStep_v]
      simp only [serverAverage_def, Finset.card_singleton, Nat.cast_one, div_one, one_smul,
        Finset.sum_singleton]
      exact hvHat_eq.le
    exact ⟨hx_next, hv_next⟩

/-- **Step-Size Counterexample (`η_eff ≤ 1 / (4 * L)` Without `G_ϑ`)**
(`src/convergence_analysis.tex:40`, `src/appendix.tex:589`):
with `L = 1`, `ε_v = 1/8`, `G_ϑ = 8`, and `η_eff = 1/4` (`η_eff ≤ 1 / (4 * L)` holds, while
`4 * L * G_ϑ * η_eff = 8 > 1`), all standing assumptions hold on `huberObj1D` yet the trajectory
oscillates on `±1/16` (`‖∇F(z^t)‖^2 = 1/256` forever), refuting both `constPsiStated` and
`constPsiRepaired`. -/
theorem theorem_3_5_stepsize_Gvartheta_counterexample :
    let cfg := stepsizeGϑParams
    let T := stepsizeGϑT
    let F_loc : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ huberObj1D
    let gradF_loc : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ huberGrad1D
    let L : ℝ := 1
    let G_g : ℝ := 1 / 4
    let f_star : ℝ := 0
    let σ_l : ℝ := 0
    let σ_g : ℝ := 0
    let σ_u : ℝ := 1 / 4
    let G_ϑ : ℝ := 8
    let ϑ_min : ℝ := 4
    let a : ℝ := 1
    let μ : ℝ := 1
    let z : ℕ → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ (stepsizeGϑRollout t).z cfg
    let C := constC cfg.β₁ cfg.K
    let rhs_repaired : ℝ :=
      (globalObj F_loc (z 0) - f_star) /
          (cfg.effLR * cfg.ηl * C * ϑ_min * (T : ℝ)) +
        constPsiRepaired cfg 1 1 T L G_g G_ϑ ϑ_min σ_l σ_g σ_u a μ
    AssumptionSmoothness F_loc gradF_loc L ∧
      AssumptionBoundedStochGrad1 (Measure.dirac ()) gradF_loc
        (fun _ x (_ : Unit) ↦ huberGrad1D x) σ_l ∧
      AssumptionBoundedStochGrad2 gradF_loc
        (fun _ x (_ : Unit) ↦ huberGrad1D x) G_g ∧
      AssumptionBoundedHeterogeneity gradF_loc σ_g ∧
      (∀ x, ‖globalGrad gradF_loc x‖ ^ 2 ≤ σ_u ^ 2) ∧
      (∀ x, f_star ≤ globalObj F_loc x) ∧
      cfg.effLR * cfg.ηl ≤ 1 / (4 * L) ∧
      cfg.ηl ≤ 1 / (2 * √(2 * cfg.α * (1 - cfg.β₁) * (cfg.K : ℝ)) * G_ϑ * L) ∧
      16 * cfg.α * (cfg.K : ℝ) ^ 2 * G_ϑ ^ 2 * L ^ 2 * cfg.ηl ^ 2 ≤ 1 ∧
      ¬ (4 * L * G_ϑ * (cfg.effLR * cfg.ηl) ≤ 1) ∧
      rhs_repaired <
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖globalGrad gradF_loc (z t)‖ ^ 2 := by
  dsimp only
  have hnorm_eq : ∀ t : ℕ,
      ‖globalGrad (fun _ : Fin 1 ↦ huberGrad1D)
        ((stepsizeGϑRollout t).z stepsizeGϑParams)‖ ^ 2 = 1 / 256 := by
    intro t
    have hz_eq : (stepsizeGϑRollout t).z stepsizeGϑParams = (stepsizeGϑRollout t).x := by
      rw [FedLADAGlobalState.z_def]
      norm_num [stepsizeGϑParams]
    rw [hz_eq, globalGrad_const (by decide : 0 < 1), norm_eq_abs_of_fin_one, huberGrad1D_apply]
    have hx := (stepsizeGϑ_rollout_inv t).1
    have hx_le : |((stepsizeGϑRollout t).x).ofLp 0| ≤ 1 / 4 := by
      rw [hx, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      norm_num
    have hderiv : huberDerivScalar ((stepsizeGϑRollout t).x.ofLp 0) =
        (stepsizeGϑRollout t).x.ofLp 0 := by
      unfold huberDerivScalar
      rw [min_eq_right (le_trans (le_abs_self _) hx_le),
        max_eq_right (by linarith [(abs_le.mp hx_le).1])]
    rw [hderiv, hx, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by norm_num)]
    norm_num
  have hsum_eq :
      (1 / (stepsizeGϑT : ℝ)) *
          ∑ t ∈ Finset.range stepsizeGϑT,
            ‖globalGrad (fun _ : Fin 1 ↦ huberGrad1D)
              ((stepsizeGϑRollout t).z stepsizeGϑParams)‖ ^ 2 = 1 / 256 := by
    simp_rw [hnorm_eq]
    simp [stepsizeGϑT]
  have hz0_obj :
      globalObj (fun _ : Fin 1 ↦ huberObj1D)
        ((stepsizeGϑRollout 0).z stepsizeGϑParams) = 1 / 512 := by
    rw [globalObj_const (by decide : 0 < 1)]
    have hz0_eq : (stepsizeGϑRollout 0).z stepsizeGϑParams = stepsizeGϑInitX :=
      fedLADAGlobalInit_z (by norm_num [stepsizeGϑParams]) stepsizeGϑInitX
    rw [hz0_eq]
    change huberScalar (1 / 16) = 1 / 512
    unfold huberScalar
    norm_num
  refine ⟨huber1D_assumptionSmoothness, huber1D_assumptionBoundedStochGrad1,
    huber1D_assumptionBoundedStochGrad2, huber1D_assumptionBoundedHeterogeneity,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [globalGrad_const (by decide : 0 < 1), norm_eq_abs_of_fin_one, huberGrad1D_apply]
    have h := abs_huberDerivScalar_le (x.ofLp 0)
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  · intro x
    rw [globalObj_const (by decide : 0 < 1)]
    exact huberScalar_nonneg (x.ofLp 0)
  · norm_num [stepsizeGϑParams, FedLADAParams.effLR_def]
  · have hsqrt : √(2 * stepsizeGϑParams.α * (1 - stepsizeGϑParams.β₁) *
        (stepsizeGϑParams.K : ℝ)) = √2 := by
      have : 2 * stepsizeGϑParams.α * (1 - stepsizeGϑParams.β₁) *
          (stepsizeGϑParams.K : ℝ) = 2 := by
        norm_num [stepsizeGϑParams]
      rw [this]
    rw [hsqrt]
    have hsq2 : √2 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hpos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
    calc
      stepsizeGϑParams.ηl = 1 / 2048 := rfl
      _ ≤ 1 / (2 * 2 * 8 * 1) := by norm_num
      _ ≤ 1 / (2 * √2 * 8 * 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
  · norm_num [stepsizeGϑParams]
  · norm_num [stepsizeGϑParams, FedLADAParams.effLR_def]
  · rw [hsum_eq, hz0_obj]
    norm_num [stepsizeGϑParams, stepsizeGϑT, FedLADAParams.effLR_def,
      constPsi_repaired_def, constC_def, constC1_def, constC2_repaired_def, constC3_def,
      constGc_repaired_def, constSigmaSq_def]

end HubersAndStepSize

/-! ## Section 3: Counterexample to the `O(1 / √K)` Drift Step-Size Claim -/

section ConditionEquationCounterexample

/-- **Counterexample to the `O(1 / √K)` Local Step-Size Claim (`src/appendix.tex:413, 429, 604`)**:
at `K = 10`, `β₁ = 1/2`, `α = 1`, `G_ϑ = 1`, `L = 1`, the paper's `O(1 / √K)` threshold
`η_l = 1 / (2 * √(2 * α * (1 - β₁) * K) * G_ϑ * L) = 1 / (2 * √10)` fails to admit ANY
`a > 0` and `γ ≥ 0` solving `conditionEquation` with `1/2 ≤ den` and
`(1 + a) / den ≤ 1 + 1 / (K - 1)`. This motivates the `O(1 / K)` requirement in
`exists_a_gamma_of_eta_l_le`. -/
theorem no_a_gamma_of_paper_eta_l_bound :
    let cfg : FedLADAParams :=
      { ηl := 1 / (2 * √(2 * 1 * (1 - (1 / 2 : ℝ)) * ((10 : ℕ) : ℝ)) * 1 * 1)
        ηg := 1
        K := 10
        εv := 1
        α := 1
        β₁ := 1 / 2
        β₂ := 0 }
    let G_ϑ : ℝ := 1
    let L : ℝ := 1
    cfg.ηl = 1 / (2 * √(2 * cfg.α * (1 - cfg.β₁) * (cfg.K : ℝ)) * G_ϑ * L) ∧
      ¬ ∃ a > 0, ∃ γ ≥ 0,
        conditionEquation cfg.β₁ G_ϑ L a cfg.α cfg.ηl γ ∧
        1 / 2 ≤ 1 - 4 * γ * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2 ∧
        (1 + a) / (1 - 4 * γ * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2) ≤
          1 + 1 / ((cfg.K : ℝ) - 1) := by
  dsimp only
  refine ⟨rfl, ?_⟩
  rintro ⟨a, ha, γ, hγ, hcond, hden, hp⟩
  have hη_sq : (1 / (2 * √(2 * 1 * (1 - (1 / 2 : ℝ)) * ((10 : ℕ) : ℝ)) * 1 * 1)) ^ 2 =
      1 / 40 := by
    have hinner : 2 * 1 * (1 - (1 / 2 : ℝ)) * ((10 : ℕ) : ℝ) = 10 := by norm_num
    rw [hinner, div_pow, one_pow, mul_one, mul_one, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hden_pos : 0 < 1 - 2 * γ := by
    have : 4 * γ * (1 - (1 / 2 : ℝ)) * 1 ^ 2 * 1 ^ 2 = 2 * γ := by ring
    linarith
  have hp_simp : (1 + a) / (1 - 2 * γ) ≤ 10 / 9 := by
    have h1 : 4 * γ * (1 - (1 / 2 : ℝ)) * 1 ^ 2 * 1 ^ 2 = 2 * γ := by ring
    have h2 : (1 : ℝ) + 1 / (((10 : ℕ) : ℝ) - 1) = 10 / 9 := by norm_num
    rw [h1] at hp
    linarith
  have hp_mul : 9 * (1 + a) ≤ 10 * (1 - 2 * γ) := by
    rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 9)] at hp_simp
    linarith
  have ha_le : a ≤ 1 / 9 := by linarith
  have hγ_le : γ ≤ 1 / 20 := by linarith
  rw [conditionEquation_def] at hcond
  have hcond_eq : γ ^ 2 + (a + 1 / 2) * γ = (1 + a) * (1 + 1 / a) / 40 := by
    have hA : 4 * (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * 1 ^ 2 * 1 ^ 2 = 1 := by norm_num
    have hB : 1 + a - (1 / 2 : ℝ) = a + 1 / 2 := by ring
    rw [hη_sq] at hcond
    linarith
  have hcleared : 40 * a * γ ^ 2 + 40 * a * (a + 1 / 2) * γ = (1 + a) ^ 2 := by
    have ha_ne : a ≠ 0 := ha.ne'
    have h1 : (40 * a) * (γ ^ 2 + (a + 1 / 2) * γ) =
        (40 * a) * ((1 + a) * (1 + 1 / a) / 40) := congrArg (fun t ↦ (40 * a) * t) hcond_eq
    have h2 : (40 * a) * ((1 + a) * (1 + 1 / a) / 40) = (1 + a) ^ 2 := by
      field_simp [ha_ne]
      ring
    linarith
  have hγ_sq_le : γ ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := pow_le_pow_left₀ hγ hγ_le 2
  nlinarith [mul_le_mul_of_nonneg_left hγ_sq_le (by positivity : 0 ≤ 40 * a),
    mul_le_mul_of_nonneg_left hγ_le (by positivity : 0 ≤ 40 * a * (a + 1 / 2))]

end ConditionEquationCounterexample

end

end Papers.arxiv_2308_00522
