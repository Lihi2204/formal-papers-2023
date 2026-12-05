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

public import Papers.arxiv_2308_00522.Counterexamples

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.Positivity

/-!
# Small-`G_ϑ` `constC2` and Remark 3.9 Counterexamples for `arXiv:2308.00522v1`

Constructs compiling counterexamples on canonical `EuclideanSpace ℝ (Fin 1)` carriers for two
additional literal discrepancies in `arXiv:2308.00522v1`:

1. `drift_bound_Gvartheta_lt_one_counterexample`: Refutes `fedLADALocalRollout_drift_le` with the
   unrepaired `constC2 cfg.α a cfg.K G_ϑ` (`src/appendix.tex:364, 371, 453`, spurious `G_ϑ^2`
   factor) when `G_ϑ < 1` (`ε_v = G_g = 100`, `G_ϑ = 1/100`), violating no step-size bound.
2. `theorem_3_5_C2_Gvartheta_lt_one_counterexample`: Refutes Theorem 3.5 itself (both literal
   `constPsi_stated` and the `ϑ_min`-repaired bound when `constC2` retains `G_ϑ^2`) along a
   closed-loop Algorithm 3 trajectory on a scaled 1D Huber objective `c2HuberObj1D` when
   `G_ϑ = 1 / 10^6 < 1` (`ε_v = G_g = 10^6`), while the repaired statement using
   `constC2_repaired` holds unconditionally.
3. `remark_3_9_alpha_counterexample`: Refutes the unconditional interior-minimizer claim of
   Remark 3.9 (`\label{alpha}`, `src/convergence_analysis.tex:68-71`) on a genuine Theorem 3.5
   `trigObj1D` configuration (`ε_v = 1/10`, `G_g = 1`, `G_ϑ = 10`, `σ_u = 1`, `σ_l = σ_g = 0`),
   where `0 < v ≤ u` forces `J(1) < J(α)` for all `α ∈ (0, 1)` and no minimizer exists in `(0, 1)`.

## Main declarations

- `Papers.arxiv_2308_00522.drift_bound_Gvartheta_lt_one_counterexample`
- `Papers.arxiv_2308_00522.c2HuberObj1D`, `Papers.arxiv_2308_00522.c2HuberGrad1D`,
  `Papers.arxiv_2308_00522.c2Params`, `Papers.arxiv_2308_00522.c2Rollout`,
  `Papers.arxiv_2308_00522.theorem_3_5_C2_Gvartheta_lt_one_counterexample`
- `Papers.arxiv_2308_00522.remark_3_9_alpha_counterexample`
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2308_00522

noncomputable section

/-! ## Section 1: Small-`G_ϑ` Local Drift Counterexample to Spurious `G_ϑ^2` in `C₂` -/

section SmallGvarthetaDriftCounterexample

/-- **Local Drift Counterexample to `constC2` (`src/appendix.tex:364, 371, 453`) at `G_ϑ < 1`**:
at `d = 1, m = 1, K = 2, ε_v = G_g = 100, G_ϑ = 1/100 < 1, α = 1/2, β₁ = 1/2, β₂ = 0, η_l = 1/100`,
with `gradF_loc = 0`, `g_i = 0`, and `st = ⟨0, constVec 1 (100^2), constVec 1 1, 0⟩`, all
standing and step-size hypotheses hold (`hη_drift` holds with `(a, γ)` from
`exists_a_gamma_of_eta_l_le`), yet the left-hand side `5 / 40000` strictly exceeds the
`constC2`-weighted right-hand side `4.8e-7`. -/
theorem drift_bound_Gvartheta_lt_one_counterexample :
    let cfg : FedLADAParams :=
      { η_l := 1 / 100
        η_g := 1
        K := 2
        ε_v := 100
        α := 1 / 2
        β₁ := 1 / 2
        β₂ := 0 }
    let G_g : ℝ := 100
    let G_ϑ : ℝ := 1 / 100
    let L : ℝ := 1
    let σ_l : ℝ := 0
    let σ_g : ℝ := 0
    let σ_u : ℝ := 0
    let a : ℝ := 1 / (2 * (cfg.K : ℝ) - 1)
    let st : FedLADAGlobalState 1 := ⟨0, constVec 1 (100 ^ 2), constVec 1 1, 0⟩
    let gradF_loc : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ 0
    let g_i : Fin 1 → ℕ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let loc := fun i τ ↦ fedLADALocalRollout cfg st.x st.v st.g_a (g_i i) τ
    G_ϑ < 1 ∧
      cfg.ε_v ≤ G_g ∧
      1 / cfg.ε_v ≤ G_ϑ ∧
      (∀ i x, linfNorm (gradF_loc i x) ≤ G_g) ∧
      (∀ i x y, ‖gradF_loc i x - gradF_loc i y‖ ≤ L * ‖x - y‖) ∧
      (∀ i x, ‖gradF_loc i x - globalGrad gradF_loc x‖ ^ 2 ≤ σ_g ^ 2) ∧
      (∀ x, ‖globalGrad gradF_loc x‖ ^ 2 ≤ σ_u ^ 2) ∧
      16 * cfg.α * (cfg.K : ℝ) ^ 2 * G_ϑ ^ 2 * L ^ 2 * cfg.η_l ^ 2 ≤ 1 ∧
      (∃ γ ≥ 0,
        conditionEquation cfg.β₁ G_ϑ L a cfg.α cfg.η_l γ ∧
          1 / 2 ≤ 1 - 4 * γ * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2 ∧
          (1 + a) / (1 - 4 * γ * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2) ≤
            1 + 1 / ((cfg.K : ℝ) - 1)) ∧
      (1 : ℝ) * (cfg.K : ℝ) *
          (constC2 cfg.α a cfg.K G_ϑ * cfg.η_l ^ 2 * ‖st.g_a‖ ^ 2 +
            constC3 cfg.α cfg.β₁ a cfg.K G_ϑ * cfg.η_l ^ 2 * constSigmaSq σ_l σ_g σ_u) <
        ∑ i : Fin 1, ∑ n ∈ Finset.range 2, ‖(loc i (n + 1)).x - st.x‖ ^ 2 := by
  dsimp only
  let cfg : FedLADAParams :=
    { η_l := 1 / 100
      η_g := 1
      K := 2
      ε_v := 100
      α := 1 / 2
      β₁ := 1 / 2
      β₂ := 0 }
  have hdrift :
      16 * cfg.α * (cfg.K : ℝ) ^ 2 * (1 / 100 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * cfg.η_l ^ 2 ≤ 1 := by
    norm_num [cfg]
  obtain ⟨_, γ, hγ_nn, hcond, hden, hp⟩ :=
    exists_a_gamma_of_eta_l_le cfg (by decide) (by norm_num [cfg]) (by norm_num [cfg])
      (by norm_num [cfg]) hdrift
  let st : FedLADAGlobalState 1 := ⟨0, constVec 1 (100 ^ 2), constVec 1 1, 0⟩
  let g0 : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  have hx1 : (fedLADALocalRollout cfg st.x st.v st.g_a g0 1).x =
      constVec 1 (-(1 / 200 : ℝ)) := by
    ext j
    simp only [fedLADALocalRollout_succ, fedLADALocalRollout_zero, fedLADALocalStep_x,
      fedLADALocalInit_x, fedLADALocalStep_m, fedLADALocalInit_m, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, hadamard_apply, constVec_apply, PiLp.zero_apply, g0, st]
    norm_num [cfg]
  have hx2 : (fedLADALocalRollout cfg st.x st.v st.g_a g0 2).x =
      constVec 1 (-(1 / 100 : ℝ)) := by
    ext j
    simp only [fedLADALocalRollout_succ, fedLADALocalRollout_zero, fedLADALocalStep_x,
      fedLADALocalInit_x, fedLADALocalStep_m, fedLADALocalInit_m, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, hadamard_apply, constVec_apply, PiLp.zero_apply, g0, st]
    norm_num [cfg]
  have hsum_lhs :
      ∑ i : Fin 1, ∑ n ∈ Finset.range 2,
          ‖(fedLADALocalRollout cfg st.x st.v st.g_a
            ((fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) i) (n + 1)).x - st.x‖ ^ 2 =
        5 / 40000 := by
    rw [Fin.sum_univ_one, Finset.sum_range_succ, Finset.sum_range_one]
    change ‖(fedLADALocalRollout cfg st.x st.v st.g_a g0 1).x - st.x‖ ^ 2 +
        ‖(fedLADALocalRollout cfg st.x st.v st.g_a g0 2).x - st.x‖ ^ 2 = 5 / 40000
    rw [hx1, hx2, norm_eq_abs_of_fin_one, norm_eq_abs_of_fin_one]
    have hstx : st.x.ofLp 0 = 0 := rfl
    simp only [PiLp.sub_apply, constVec_apply, hstx, sub_zero]
    norm_num
  have hga_norm : ‖st.g_a‖ ^ 2 = 1 := by
    rw [norm_eq_abs_of_fin_one]
    change |((constVec 1 (1 : ℝ)).ofLp 0)| ^ 2 = 1
    simp
  refine ⟨by norm_num, by norm_num [cfg], by norm_num [cfg],
    fun _ _ ↦ by simp [linfNorm_zero],
    fun _ _ _ ↦ by simp,
    fun _ _ ↦ by simp [globalGrad_def],
    fun _ ↦ by simp [globalGrad_def],
    hdrift, ⟨γ, hγ_nn, hcond, hden, hp⟩, ?_⟩
  rw [hsum_lhs, hga_norm]
  norm_num [cfg, constC2_def, constC3_def, constC1_def, constSigmaSq_def]

end SmallGvarthetaDriftCounterexample

/-! ## Section 2: Scaled 1D Huber Counterexample to `constC2` (`G_ϑ < 1`) in Theorem 3.5 -/

section SmallGvarthetaTheoremCounterexample

/-- Rescaled symmetric 1D Huber objective `F(x) = 16 * 10^6 * huberScalar (x₀ / 4)`:
has global minimum `f_* = 0` at `x = 0`, `L = 10^6`-Lipschitz gradient, and flat gradient `10^6`
for `x₀ ≥ 1` (`-10^6` for `x₀ ≤ -1`). -/
def c2HuberObj1D (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (16 * (10 : ℝ) ^ 6) * huberScalar (x.ofLp 0 / 4)

/-- Gradient `∇F(x) = (4 * 10^6 * huberDerivScalar (x₀ / 4))` of `c2HuberObj1D`. -/
def c2HuberGrad1D (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  constVec 1 ((4 * (10 : ℝ) ^ 6) * huberDerivScalar (x.ofLp 0 / 4))

@[simp]
theorem c2HuberGrad1D_apply (x : EuclideanSpace ℝ (Fin 1)) (j : Fin 1) :
    (c2HuberGrad1D x).ofLp j = (4 * (10 : ℝ) ^ 6) * huberDerivScalar (x.ofLp 0 / 4) := rfl

theorem c2HuberObj1D_nonneg (x : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ c2HuberObj1D x :=
  mul_nonneg (by positivity) (huberScalar_nonneg _)

theorem hasGradientAt_c2HuberObj1D (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt c2HuberObj1D (c2HuberGrad1D x) x := by
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / 4) (1 / 4 : ℝ) (x.ofLp 0) :=
    (hasDerivAt_id (x.ofLp 0)).div_const (4 : ℝ)
  have hhub : HasDerivAt (fun s : ℝ ↦ (16 * (10 : ℝ) ^ 6) * huberScalar (s / 4))
      ((4 * (10 : ℝ) ^ 6) * huberDerivScalar (x.ofLp 0 / 4)) (x.ofLp 0) :=
    (((hasDerivAt_huberScalar (x.ofLp 0 / 4)).comp (x.ofLp 0) hdiv).const_mul
      (16 * (10 : ℝ) ^ 6)).congr_deriv (by ring)
  have hcomp := hhub.comp_hasFDerivAt x hproj
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hcomp using 1
  · rfl
  · ext v
    simp [PiLp.inner_apply, c2HuberGrad1D, mul_comm]

theorem c2Huber1D_assumptionSmoothness :
    AssumptionSmoothness (d := 1) (m := 1)
      (fun _ : Fin 1 ↦ c2HuberObj1D) (fun _ : Fin 1 ↦ c2HuberGrad1D) ((10 : ℝ) ^ 6) where
  L_nonneg := by positivity
  hasGrad := fun _ x ↦ hasGradientAt_c2HuberObj1D x
  lipschitz := fun _ x y ↦ by
    rw [norm_eq_abs_of_fin_one, norm_eq_abs_of_fin_one]
    simp only [PiLp.sub_apply, c2HuberGrad1D_apply]
    have h1 : |(4 * (10 : ℝ) ^ 6) * huberDerivScalar (x.ofLp 0 / 4) -
        (4 * (10 : ℝ) ^ 6) * huberDerivScalar (y.ofLp 0 / 4)| =
        (4 * (10 : ℝ) ^ 6) *
          |huberDerivScalar (x.ofLp 0 / 4) - huberDerivScalar (y.ofLp 0 / 4)| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    rw [h1]
    have h2 := lipschitz_huberDerivScalar (x.ofLp 0 / 4) (y.ofLp 0 / 4)
    have h3 : |x.ofLp 0 / 4 - y.ofLp 0 / 4| = |x.ofLp 0 - y.ofLp 0| / 4 := by
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h4 := mul_le_mul_of_nonneg_left (h2.trans_eq h3)
      (by positivity : 0 ≤ 4 * (10 : ℝ) ^ 6)
    nlinarith

theorem c2Huber1D_assumptionBoundedStochGrad1 :
    AssumptionBoundedStochGrad1 (d := 1) (m := 1) (Measure.dirac ())
      (fun _ : Fin 1 ↦ c2HuberGrad1D) (fun _ x _ ↦ c2HuberGrad1D x) 0 where
  σ_l_nonneg := le_rfl
  meas := fun _ ↦ (measurable_of_assumptionSmoothness c2Huber1D_assumptionSmoothness).1 0 |>.comp
    measurable_fst
  integrable := fun _ _ ↦ integrable_const _
  integrable_sq := fun _ _ ↦ integrable_const _
  unbiased := fun _ _ ↦ by simp
  variance_le := fun _ _ ↦ by simp

theorem c2Huber1D_assumptionBoundedStochGrad2 :
    AssumptionBoundedStochGrad2 (d := 1) (m := 1) (Ω := Unit)
      (fun _ : Fin 1 ↦ c2HuberGrad1D) (fun _ x _ ↦ c2HuberGrad1D x) ((10 : ℝ) ^ 6) where
  G_g_nonneg := by positivity
  stoch_linf_le := fun _ x _ ↦ by
    rw [linfNorm_eq_abs_of_fin_one, c2HuberGrad1D_apply, abs_mul,
      abs_of_nonneg (by positivity)]
    have h := abs_huberDerivScalar_le (x.ofLp 0 / 4)
    nlinarith
  local_linf_le := fun _ x ↦ by
    rw [linfNorm_eq_abs_of_fin_one, c2HuberGrad1D_apply, abs_mul,
      abs_of_nonneg (by positivity)]
    have h := abs_huberDerivScalar_le (x.ofLp 0 / 4)
    nlinarith

theorem c2Huber1D_assumptionBoundedHeterogeneity :
    AssumptionBoundedHeterogeneity (d := 1) (m := 1)
      (fun _ : Fin 1 ↦ c2HuberGrad1D) 0 where
  σ_g_nonneg := le_rfl
  heterogeneity_le := fun _ x ↦ by
    rw [globalGrad_const (by decide : 0 < 1), sub_self, norm_zero]

/-- Parameters for the small-`G_ϑ` `constC2` counterexample in Theorem 3.5:
`K = 2, ε_v = 10^6, G_ϑ = 1 / 10^6 < 1, α = 10^-8, β₁ = β₂ = 0, η_l = 100, η_g = 5 * 10^-13`. -/
def c2Params : FedLADAParams where
  η_l := 100
  η_g := 5 / (10 : ℝ) ^ 13
  K := 2
  ε_v := (10 : ℝ) ^ 6
  α := 1 / (10 : ℝ) ^ 8
  β₁ := 0
  β₂ := 0

/-- Round count `T = 10^11` for the small-`G_ϑ` `constC2` counterexample. -/
def c2T : ℕ := 10 ^ 11

/-- Initial parameter `x^0 = (2)` for the small-`G_ϑ` `constC2` counterexample. -/
def c2InitX : EuclideanSpace ℝ (Fin 1) :=
  constVec 1 2

/-- Closed-loop feedback family for `c2Rollout` on `c2HuberGrad1D`. -/
def c2Feedback : ℕ → Fin 1 → ℕ → EuclideanSpace ℝ (Fin 1) :=
  closedLoopGlobalFeedback c2Params (fun _ ↦ ({0} : Finset (Fin 1))) c2InitX
    (fun _ _ _ x ↦ c2HuberGrad1D x)

/-- Closed-loop trajectory of Algorithm 3 (`fedLADARollout`) on `c2HuberObj1D`. -/
def c2Rollout : ℕ → FedLADAGlobalState 1 :=
  fedLADARollout c2Params (fun _ ↦ ({0} : Finset (Fin 1))) c2InitX c2Feedback

private lemma huberDerivScalar_of_ge_quarter {s : ℝ} (hs : 1 / 4 ≤ s) :
    huberDerivScalar s = 1 / 4 := by
  rw [huberDerivScalar_def, min_eq_left hs, max_eq_right (by norm_num)]

private lemma huberDerivScalar_of_le_neg_quarter {s : ℝ} (hs : s ≤ -(1 / 4 : ℝ)) :
    huberDerivScalar s = -(1 / 4 : ℝ) := by
  rw [huberDerivScalar_def, min_eq_right (by linarith), max_eq_left (by linarith)]

private lemma c2Rollout_inv (t : ℕ) (ht : t ≤ c2T) :
    (c2Rollout t).v.ofLp 0 = ((10 : ℝ) ^ 6) ^ 2 ∧
      0 ≤ (c2Rollout t).g_a.ofLp 0 ∧
      (c2Rollout t).g_a.ofLp 0 ≤ 301 / 10000 ∧
      2 - (t : ℝ) * (c2Params.effLR * c2Params.η_l) * (301 / 10000) ≤ (c2Rollout t).x.ofLp 0 ∧
      (c2Rollout t).x.ofLp 0 ≤ 2 := by
  let cfg := c2Params
  let S_seq : ℕ → Finset (Fin 1) := fun _ ↦ {0}
  induction t with
  | zero =>
    have hv0 : (c2Rollout 0).v.ofLp 0 = ((10 : ℝ) ^ 6) ^ 2 := by
      simp [c2Rollout, c2Params]
    have hga0 : (c2Rollout 0).g_a.ofLp 0 = 0 := rfl
    have hx0 : (c2Rollout 0).x.ofLp 0 = 2 := rfl
    refine ⟨hv0, by linarith, by norm_num [hga0], by norm_num [hx0], by norm_num [hx0]⟩
  | succ k ih =>
    rcases ih (Nat.le_of_succ_le ht) with ⟨ihv, ihga0, ihga1, ihx_lo, ihx_hi⟩
    let st := c2Rollout k
    let loc := fun τ ↦ fedLADALocalRollout cfg st.x st.v st.g_a (c2Feedback k 0) τ
    have hk_le : (k : ℝ) ≤ (10 : ℝ) ^ 11 := by
      exact_mod_cast (Nat.le_of_succ_le ht : k ≤ c2T)
    have hη_eff_val : cfg.effLR * cfg.η_l = 1 / (10 : ℝ) ^ 10 := by
      norm_num [cfg, c2Params, FedLADAParams.effLR_def]
    have hx_ge_one : 1 ≤ st.x.ofLp 0 := by
      change 1 ≤ (c2Rollout k).x.ofLp 0
      rw [hη_eff_val] at ihx_lo
      nlinarith
    have hcl : closedLoopGlobalRollout cfg S_seq c2InitX (fun _ _ _ x ↦ c2HuberGrad1D x) k =
        st :=
      (fedLADARollout_closedLoopGlobalFeedback cfg S_seq c2InitX
        (fun _ _ _ x ↦ c2HuberGrad1D x) k).symm
    have hg1 : (c2Feedback k 0 1).ofLp 0 = (10 : ℝ) ^ 6 := by
      change (closedLoopFeedback cfg
        (closedLoopGlobalRollout cfg S_seq c2InitX (fun _ _ _ x ↦ c2HuberGrad1D x) k).x
        _ _ (fun _ x ↦ c2HuberGrad1D x) 1).ofLp 0 = (10 : ℝ) ^ 6
      rw [closedLoopFeedback_one, hcl, c2HuberGrad1D_apply,
        huberDerivScalar_of_ge_quarter (by linarith)]
      norm_num
    have hm1 : (loc 1).m.ofLp 0 = (10 : ℝ) ^ 6 := by
      simp only [loc, fedLADALocalRollout_succ, fedLADALocalRollout_zero, fedLADALocalStep_m,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hg1]
      norm_num [cfg, c2Params]
    have hv1 : (loc 1).v.ofLp 0 = ((10 : ℝ) ^ 6) ^ 2 := by
      simp only [loc, fedLADALocalRollout_succ, fedLADALocalRollout_zero, fedLADALocalStep_v,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vecSq_apply, hg1]
      norm_num [cfg, c2Params]
    have hvHat1 : (loc 1).vHat.ofLp 0 = ((10 : ℝ) ^ 6) ^ 2 := by
      simp only [loc, fedLADALocalRollout_succ, fedLADALocalRollout_zero, fedLADALocalStep_vHat,
        fedLADALocalInit_vHat, vecMax_apply]
      change max ((loc 1).v.ofLp 0) (st.v.ofLp 0) = _
      rw [hv1, ihv, max_self]
    have hϑ1 : (loc 1).vartheta.ofLp 0 = 1 / (10 : ℝ) ^ 6 := by
      rw [FedLADALocalState.vartheta_apply, hvHat1, Real.sqrt_sq (by positivity)]
    have hx1_eq : (loc 1).x.ofLp 0 =
        st.x.ofLp 0 - 100 * (1 / (10 : ℝ) ^ 8 + (1 - 1 / (10 : ℝ) ^ 8) * st.g_a.ofLp 0) := by
      simp only [loc, fedLADALocalRollout_succ, fedLADALocalRollout_zero, fedLADALocalStep_x,
        fedLADALocalInit_x, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        hadamard_apply]
      change st.x.ofLp 0 - cfg.η_l * (cfg.α * ((loc 1).m.ofLp 0 * (loc 1).vartheta.ofLp 0) +
        (1 - cfg.α) * st.g_a.ofLp 0) = _
      rw [hm1, hϑ1]
      norm_num [cfg, c2Params]
    have hfb_eq :
        closedLoopFeedback cfg st.x st.v st.g_a (fun _ x ↦ c2HuberGrad1D x) =
          c2Feedback k 0 := by
      change closedLoopFeedback cfg st.x st.v st.g_a (fun _ x ↦ c2HuberGrad1D x) =
        closedLoopFeedback cfg
          (closedLoopGlobalRollout cfg S_seq c2InitX (fun _ _ _ x ↦ c2HuberGrad1D x) k).x
          (closedLoopGlobalRollout cfg S_seq c2InitX (fun _ _ _ x ↦ c2HuberGrad1D x) k).v
          (closedLoopGlobalRollout cfg S_seq c2InitX (fun _ _ _ x ↦ c2HuberGrad1D x) k).g_a
          (fun _ x ↦ c2HuberGrad1D x)
      rw [hcl]
    have hg2_val :
        (c2Feedback k 0 2).ofLp 0 =
          (4 * (10 : ℝ) ^ 6) * huberDerivScalar ((loc 1).x.ofLp 0 / 4) := by
      rw [← hfb_eq, closedLoopFeedback_def]
      change (c2HuberGrad1D (closedLoopLocalRollout cfg st.x st.v st.g_a
        (fun _ x ↦ c2HuberGrad1D x) 1).x).ofLp 0 = _
      rw [← fedLADALocalRollout_closedLoopFeedback, hfb_eq, c2HuberGrad1D_apply]
    have hg2_bd : |huberDerivScalar ((loc 1).x.ofLp 0 / 4)| ≤ 1 / 4 := abs_huberDerivScalar_le _
    have hm2 : (loc 2).m.ofLp 0 = (c2Feedback k 0 2).ofLp 0 := by
      simp only [loc, fedLADALocalRollout_succ, fedLADALocalStep_m, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      norm_num [cfg, c2Params]
    have hv2 : (loc 2).v.ofLp 0 = ((c2Feedback k 0 2).ofLp 0) ^ 2 := by
      simp only [loc, fedLADALocalRollout_succ, fedLADALocalStep_v, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, vecSq_apply]
      norm_num [cfg, c2Params]
      ring
    have hv2_le : (loc 2).v.ofLp 0 ≤ ((10 : ℝ) ^ 6) ^ 2 := by
      rw [hv2, hg2_val, mul_pow]
      have hsq : huberDerivScalar ((loc 1).x.ofLp 0 / 4) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hg2_bd 2
      nlinarith
    have hvHat2 : (loc 2).vHat.ofLp 0 = ((10 : ℝ) ^ 6) ^ 2 := by
      simp only [loc, fedLADALocalRollout_succ, fedLADALocalStep_vHat, vecMax_apply]
      change max ((loc 2).v.ofLp 0) ((loc 1).vHat.ofLp 0) = _
      rw [hvHat1]
      exact max_eq_right hv2_le
    have hϑ2 : (loc 2).vartheta.ofLp 0 = 1 / (10 : ℝ) ^ 6 := by
      rw [FedLADALocalState.vartheta_apply, hvHat2, Real.sqrt_sq (by positivity)]
    have hv_next : (c2Rollout (k + 1)).v.ofLp 0 = ((10 : ℝ) ^ 6) ^ 2 := by
      change (fedLADARoundStep cfg {0} st (c2Feedback k)).v.ofLp 0 = _
      rw [fedLADARoundStep_v]
      simp only [serverAverage_def, Finset.card_singleton, Nat.cast_one, div_one, one_smul,
        Finset.sum_singleton]
      exact hvHat2
    have hx_sub_eq :
        st.x.ofLp 0 - (c2Rollout (k + 1)).x.ofLp 0 =
          (cfg.effLR * cfg.η_l) * (c2Rollout (k + 1)).g_a.ofLp 0 := by
      change st.x.ofLp 0 - (fedLADARoundStep cfg {0} st (c2Feedback k)).x.ofLp 0 =
        (cfg.effLR * cfg.η_l) * (fedLADARoundStep cfg {0} st (c2Feedback k)).g_a.ofLp 0
      rw [fedLADARoundStep_g_a, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        FedLADAParams.effLR_def]
      have hηg_ne : cfg.η_g ≠ 0 := by norm_num [cfg, c2Params]
      have hηl_ne : cfg.η_l ≠ 0 := by norm_num [cfg, c2Params]
      have hK_ne : (cfg.K : ℝ) ≠ 0 := by norm_num [cfg, c2Params]
      field_simp [hηg_ne, hηl_ne, hK_ne]
    have hga_eq :
        (c2Rollout (k + 1)).g_a.ofLp 0 =
          cfg.α * ((1 / 2 : ℝ) * (1 + 4 * huberDerivScalar ((loc 1).x.ofLp 0 / 4))) +
            (1 - cfg.α) * st.g_a.ofLp 0 := by
      change (fedLADARoundStep cfg {0} st (c2Feedback k)).g_a.ofLp 0 = _
      have heq := fedLADARoundStep_g_a_eq cfg (by norm_num [cfg, c2Params])
        (by norm_num [cfg, c2Params]) (by decide) (Finset.singleton_nonempty 0) st (c2Feedback k)
      rw [heq, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      rw [roundAdaptiveDirection_def]
      simp only [Finset.card_singleton, Nat.cast_one, one_mul, Finset.sum_singleton]
      have hIcc : Finset.Icc 1 cfg.K = {1, 2} := by decide
      rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), PiLp.smul_apply, PiLp.add_apply,
        hadamard_apply, hadamard_apply, smul_eq_mul]
      change cfg.α * ((1 / (cfg.K : ℝ)) *
        ((loc 1).m.ofLp 0 * (loc 1).vartheta.ofLp 0 + (loc 2).m.ofLp 0 * (loc 2).vartheta.ofLp 0)) +
        (1 - cfg.α) * st.g_a.ofLp 0 = _
      rw [hm1, hϑ1, hm2, hϑ2, hg2_val]
      norm_num [cfg, c2Params]
      ring
    have hd_nonneg : 0 ≤ (1 / 2 : ℝ) * (1 + 4 * huberDerivScalar ((loc 1).x.ofLp 0 / 4)) := by
      have := (abs_le.mp hg2_bd).1
      linarith
    have hd_le_one : (1 / 2 : ℝ) * (1 + 4 * huberDerivScalar ((loc 1).x.ofLp 0 / 4)) ≤ 1 := by
      have := (abs_le.mp hg2_bd).2
      linarith
    have hga_nonneg : 0 ≤ (c2Rollout (k + 1)).g_a.ofLp 0 := by
      rw [hga_eq]
      have hα0 : 0 ≤ cfg.α := by norm_num [cfg, c2Params]
      have hα1 : 0 ≤ 1 - cfg.α := by norm_num [cfg, c2Params]
      positivity
    have hga_le : (c2Rollout (k + 1)).g_a.ofLp 0 ≤ 301 / 10000 := by
      rw [hga_eq]
      rcases le_or_gt (st.g_a.ofLp 0) (3005 / 100000) with hsmall | hbig
      · have h1 : cfg.α * ((1 / 2 : ℝ) * (1 + 4 * huberDerivScalar ((loc 1).x.ofLp 0 / 4))) ≤
            cfg.α * 1 := mul_le_mul_of_nonneg_left hd_le_one (by norm_num [cfg, c2Params])
        have h2 : (1 - cfg.α) * st.g_a.ofLp 0 ≤ (1 - cfg.α) * (3005 / 100000) :=
          mul_le_mul_of_nonneg_left hsmall (by norm_num [cfg, c2Params])
        norm_num [cfg, c2Params] at h1 h2 ⊢
        linarith
      · have hx1_le : (loc 1).x.ofLp 0 / 4 ≤ -(1 / 4 : ℝ) := by
          have : (loc 1).x.ofLp 0 ≤ -1 := by
            rw [hx1_eq]
            nlinarith
          linarith
        rw [huberDerivScalar_of_le_neg_quarter hx1_le]
        norm_num [cfg, c2Params] at ihga1 ⊢
        linarith
    have hx_hi : (c2Rollout (k + 1)).x.ofLp 0 ≤ 2 := by
      have hpos : 0 ≤ (cfg.effLR * cfg.η_l) * (c2Rollout (k + 1)).g_a.ofLp 0 := by
        rw [hη_eff_val]
        positivity
      linarith
    have hx_lo : 2 - ((k + 1 : ℕ) : ℝ) * (cfg.effLR * cfg.η_l) * (301 / 10000) ≤
        (c2Rollout (k + 1)).x.ofLp 0 := by
      have hmul : (cfg.effLR * cfg.η_l) * (c2Rollout (k + 1)).g_a.ofLp 0 ≤
          (cfg.effLR * cfg.η_l) * (301 / 10000) := by
        rw [hη_eff_val]
        linarith
      push_cast
      linarith
    exact ⟨hv_next, hga_nonneg, hga_le, hx_lo, hx_hi⟩

/-- **Theorem 3.5 Counterexample to `constC2` (`G_ϑ^2` Factor) at `G_ϑ < 1`**:
along `c2Rollout` (`m = 1, S = 1, K = 2, ε_v = G_g = 10^6, G_ϑ = ϑ_min = 1 / 10^6 < 1,
α = 10^-8, β₁ = β₂ = 0, η_l = 100, η_g = 5 * 10^-13, T = 10^11`), every assumption and step-size
condition of Theorem 3.5 holds on `c2HuberObj1D`, yet BOTH the literal printed RHS
(`constPsi_stated`) and the `ϑ_min`-repaired RHS with `constC2` retaining `G_ϑ^2` are strictly
smaller than `(1 / T) * ∑_{t < T} ‖∇F(z^t)‖^2 = (10^6)^2`. -/
theorem theorem_3_5_C2_Gvartheta_lt_one_counterexample :
    let cfg := c2Params
    let T := c2T
    let F_loc : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ c2HuberObj1D
    let gradF_loc : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ c2HuberGrad1D
    let L : ℝ := (10 : ℝ) ^ 6
    let G_g : ℝ := (10 : ℝ) ^ 6
    let f_star : ℝ := 0
    let σ_l : ℝ := 0
    let σ_g : ℝ := 0
    let σ_u : ℝ := (10 : ℝ) ^ 6
    let G_ϑ : ℝ := 1 / (10 : ℝ) ^ 6
    let ϑ_min : ℝ := 1 / (10 : ℝ) ^ 6
    let a : ℝ := 1 / (2 * (cfg.K : ℝ) - 1)
    let μ : ℝ := 1
    let z : ℕ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (c2Rollout t).z cfg
    let C := constC cfg.β₁ cfg.K
    let C2_old := constC2 cfg.α a cfg.K G_ϑ
    let C3 := constC3 cfg.α cfg.β₁ a cfg.K G_ϑ
    let Gc := constGc_repaired 1 1 cfg.K G_g cfg.ε_v G_ϑ σ_l σ_g σ_u
    let σ2 := constSigmaSq σ_l σ_g σ_u
    let rhs_old_C2 : ℝ :=
      (globalObj F_loc (z 0) - f_star) / (cfg.effLR * cfg.η_l * C * ϑ_min * (T : ℝ)) +
        ((cfg.effLR * cfg.η_l) *
            (2 * G_ϑ ^ 2 * L * σ_l ^ 2 / (C * ϑ_min * 1 * (cfg.K : ℝ)) +
              (1 : ℝ) * G_g ^ 4 * L / (cfg.ε_v ^ 4 * C * ϑ_min * (T : ℝ))) +
          (1 : ℝ) * G_g ^ 4 / (2 * cfg.ε_v ^ 3 * C * ϑ_min * (T : ℝ)) +
          cfg.η_l ^ 2 *
            ((1 + μ) * G_ϑ * L ^ 2 * C2_old * Gc / (2 * C * ϑ_min) +
              (1 + μ) * G_ϑ * L ^ 2 * C3 * σ2 / (2 * C * ϑ_min)) +
          (cfg.effLR * cfg.η_l) ^ 2 *
            ((1 + 1 / μ) * (1 - cfg.α) ^ 2 * G_ϑ * L ^ 2 * Gc / (2 * cfg.α ^ 2 * C * ϑ_min)))
    let rhs_stated : ℝ :=
      (globalObj F_loc (z 0) - f_star) / (cfg.effLR * cfg.η_l * C * G_ϑ * (T : ℝ)) +
        constPsi_stated cfg 1 1 T L G_g G_ϑ σ_l σ_g σ_u a
    G_ϑ < 1 ∧
      AssumptionSmoothness F_loc gradF_loc L ∧
      AssumptionBoundedStochGrad1 (Measure.dirac ()) gradF_loc
        (fun _ x (_ : Unit) ↦ c2HuberGrad1D x) σ_l ∧
      AssumptionBoundedStochGrad2 gradF_loc
        (fun _ x (_ : Unit) ↦ c2HuberGrad1D x) G_g ∧
      AssumptionBoundedHeterogeneity gradF_loc σ_g ∧
      (∀ x, ‖globalGrad gradF_loc x‖ ^ 2 ≤ σ_u ^ 2) ∧
      (∀ x, f_star ≤ globalObj F_loc x) ∧
      cfg.effLR * cfg.η_l ≤ 1 / (4 * L) ∧
      4 * L * G_ϑ * (cfg.effLR * cfg.η_l) ≤ 1 ∧
      cfg.η_l ≤ 1 / (2 * √(2 * cfg.α * (1 - cfg.β₁) * (cfg.K : ℝ)) * G_ϑ * L) ∧
      16 * cfg.α * (cfg.K : ℝ) ^ 2 * G_ϑ ^ 2 * L ^ 2 * cfg.η_l ^ 2 ≤ 1 ∧
      rhs_stated < (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖globalGrad gradF_loc (z t)‖ ^ 2 ∧
      rhs_old_C2 < (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖globalGrad gradF_loc (z t)‖ ^ 2 := by
  dsimp only
  have hz0 : (c2Rollout 0).z c2Params = c2InitX :=
    fedLADAGlobalInit_z (by norm_num [c2Params]) c2InitX
  have hz_ge_one : ∀ t : ℕ, t ≤ c2T → 1 ≤ ((c2Rollout t).z c2Params).ofLp 0 := by
    intro t ht
    cases t with
    | zero =>
      rw [hz0]
      norm_num [c2InitX]
    | succ k =>
      have ⟨_, hga0, hga1, hx_lo, _⟩ := c2Rollout_inv (k + 1) ht
      have hprev : (c2Rollout (k + 1)).xPrev = (c2Rollout k).x := rfl
      have hx_sub : (c2Rollout k).x.ofLp 0 - (c2Rollout (k + 1)).x.ofLp 0 =
          (c2Params.effLR * c2Params.η_l) * (c2Rollout (k + 1)).g_a.ofLp 0 := by
        change (c2Rollout k).x.ofLp 0 -
            (fedLADARoundStep c2Params {0} (c2Rollout k) (c2Feedback k)).x.ofLp 0 =
          (c2Params.effLR * c2Params.η_l) *
            (fedLADARoundStep c2Params {0} (c2Rollout k) (c2Feedback k)).g_a.ofLp 0
        rw [fedLADARoundStep_g_a, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
          FedLADAParams.effLR_def]
        have hηg_ne : c2Params.η_g ≠ 0 := by norm_num [c2Params]
        have hηl_ne : c2Params.η_l ≠ 0 := by norm_num [c2Params]
        have hK_ne : (c2Params.K : ℝ) ≠ 0 := by norm_num [c2Params]
        field_simp [hηg_ne, hηl_ne, hK_ne]
      have hz_eq : ((c2Rollout (k + 1)).z c2Params).ofLp 0 =
          (c2Rollout (k + 1)).x.ofLp 0 -
            ((1 - c2Params.α) / c2Params.α) *
              ((c2Params.effLR * c2Params.η_l) * (c2Rollout (k + 1)).g_a.ofLp 0) := by
        rw [FedLADAGlobalState.z_def, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply,
          smul_eq_mul, smul_eq_mul, hprev, ← hx_sub]
        have hα : c2Params.α ≠ 0 := by norm_num [c2Params]
        field_simp [hα]
        ring
      have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (10 : ℝ) ^ 11 := by exact_mod_cast ht
      have hη_eff_val : c2Params.effLR * c2Params.η_l = 1 / (10 : ℝ) ^ 10 := by
        norm_num [c2Params, FedLADAParams.effLR_def]
      have hx_ge : (1699 / 1000 : ℝ) ≤ (c2Rollout (k + 1)).x.ofLp 0 := by
        have hstep_le :
            ((k + 1 : ℕ) : ℝ) * (c2Params.effLR * c2Params.η_l) * (301 / 10000) ≤
              301 / 1000 := by
          rw [hη_eff_val]
          nlinarith
        linarith
      rw [hz_eq, hη_eff_val]
      norm_num [c2Params] at hga0 hga1 ⊢
      linarith
  have hnorm_eq : ∀ t ∈ Finset.range c2T,
      ‖globalGrad (fun _ : Fin 1 ↦ c2HuberGrad1D) ((c2Rollout t).z c2Params)‖ ^ 2 =
        ((10 : ℝ) ^ 6) ^ 2 := by
    intro t ht
    have hle : t ≤ c2T := (Finset.mem_range.mp ht).le
    rw [globalGrad_const (by decide : 0 < 1), norm_eq_abs_of_fin_one, c2HuberGrad1D_apply,
      huberDerivScalar_of_ge_quarter (by linarith [hz_ge_one t hle])]
    norm_num
  have hsum_eq :
      (1 / (c2T : ℝ)) * ∑ t ∈ Finset.range c2T,
          ‖globalGrad (fun _ : Fin 1 ↦ c2HuberGrad1D) ((c2Rollout t).z c2Params)‖ ^ 2 =
        ((10 : ℝ) ^ 6) ^ 2 := by
    rw [Finset.sum_congr rfl hnorm_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num [c2T]
  have hz0_obj :
      globalObj (fun _ : Fin 1 ↦ c2HuberObj1D) ((c2Rollout 0).z c2Params) =
        3 / 2 * (10 : ℝ) ^ 6 := by
    rw [hz0, globalObj_const (by decide : 0 < 1)]
    change (16 * (10 : ℝ) ^ 6) * huberScalar (2 / 4) = 3 / 2 * (10 : ℝ) ^ 6
    rw [huberScalar_def]
    norm_num
  refine ⟨by norm_num, c2Huber1D_assumptionSmoothness, c2Huber1D_assumptionBoundedStochGrad1,
    c2Huber1D_assumptionBoundedStochGrad2, c2Huber1D_assumptionBoundedHeterogeneity,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [globalGrad_const (by decide : 0 < 1), norm_eq_abs_of_fin_one, c2HuberGrad1D_apply,
      abs_mul, abs_of_nonneg (by positivity)]
    have h := abs_huberDerivScalar_le (x.ofLp 0 / 4)
    have hle : (4 * (10 : ℝ) ^ 6) * |huberDerivScalar (x.ofLp 0 / 4)| ≤ (10 : ℝ) ^ 6 := by
      linarith
    nlinarith [abs_nonneg (huberDerivScalar (x.ofLp 0 / 4))]
  · intro x
    rw [globalObj_const (by decide : 0 < 1)]
    exact c2HuberObj1D_nonneg x
  · norm_num [c2Params, FedLADAParams.effLR_def]
  · norm_num [c2Params, FedLADAParams.effLR_def]
  · have hsqrt : √(2 * c2Params.α * (1 - c2Params.β₁) * (c2Params.K : ℝ)) = 1 / 5000 := by
      have : 2 * c2Params.α * (1 - c2Params.β₁) * (c2Params.K : ℝ) = (1 / 5000 : ℝ) ^ 2 := by
        norm_num [c2Params]
      rw [this, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    norm_num [c2Params]
  · norm_num [c2Params]
  · rw [hsum_eq, hz0_obj]
    norm_num [c2Params, c2T, FedLADAParams.effLR_def, constPsi_stated_def, constC_def,
      constC1_def, constC2_def, constC3_def, constGc_def, constSigmaSq_def]
  · rw [hsum_eq, hz0_obj]
    norm_num [c2Params, c2T, FedLADAParams.effLR_def, constC_def, constC1_def, constC2_def,
      constC3_def, constGc_repaired_def, constSigmaSq_def]

end SmallGvarthetaTheoremCounterexample

/-! ## Section 3: Counterexample to Unconditional Interior Minimizer in Remark 3.9 -/

section Remark39Counterexample

/-- **Counterexample to Unconditional Remark 3.9 (`\label{alpha}`,
`src/convergence_analysis.tex:68-71`)**:
on the genuine 2-client homogeneous `trigObj1D` configuration (`d = 1, m = S = K = 2, L = 1,
G_g = 1, ε_v = 1/10, G_ϑ = 10, ϑ_min = 1, σ_l = σ_g = 0, σ_u = 1, β₁ = β₂ = 0,
η_l = η_g = 1/100, a = 1/3, μ = 1`), all Theorem 3.5 hypotheses and step-size bounds hold
for every `α ∈ Set.Ioc 0 1`, `constPsi_repaired` has the exact form `c₀ + J(α)` where
`J(α) = u * (1 - α) + v * α + w * ((1 - α) / α) ^ 2` with `0 < v ≤ u` and `0 < w`, `J` is
strictly larger on `(0, 1)` than at `α = 1`, and no minimizer exists in `Set.Ioo 0 1`. -/
theorem remark_3_9_alpha_counterexample (T : ℕ) (hT : 0 < T) :
    let cfg : ℝ → FedLADAParams := fun α ↦
      { η_l := 1 / 100
        η_g := 1 / 100
        K := 2
        ε_v := 1 / 10
        α := α
        β₁ := 0
        β₂ := 0 }
    let F_loc : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ trigObj1D
    let gradF_loc : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ trigGrad1D
    let L : ℝ := 1
    let G_g : ℝ := 1
    let G_ϑ : ℝ := 10
    let ϑ_min : ℝ := 1
    let σ_l : ℝ := 0
    let σ_g : ℝ := 0
    let σ_u : ℝ := 1
    let a : ℝ := 1 / 3
    let μ : ℝ := 1
    let u : ℝ := 9984 / 5
    let v : ℝ := 192 / 5
    let w : ℝ := 52 / 3125
    let c₀ : ℝ :=
      (1 / 5000 : ℝ) / (1 / 10000 * (1 / 2) * (T : ℝ)) +
        (1 : ℝ) / (2 * (1 / 10) ^ 3 * (1 / 2) * (T : ℝ))
    let J : ℝ → ℝ := fun α ↦ u * (1 - α) + v * α + w * ((1 - α) / α) ^ 2
    AssumptionSmoothness F_loc gradF_loc L ∧
      AssumptionBoundedStochGrad1 (Measure.dirac ()) gradF_loc
        (fun _ x (_ : Unit) ↦ trigGrad1D x) σ_l ∧
      AssumptionBoundedStochGrad2 gradF_loc (fun _ x (_ : Unit) ↦ trigGrad1D x) G_g ∧
      AssumptionBoundedHeterogeneity gradF_loc σ_g ∧
      (∀ x, ‖globalGrad gradF_loc x‖ ^ 2 ≤ σ_u ^ 2) ∧
      (∀ x, (0 : ℝ) ≤ globalObj F_loc x) ∧
      (∀ α ∈ Set.Ioc (0 : ℝ) 1,
        16 * (cfg α).α * ((cfg α).K : ℝ) ^ 2 * G_ϑ ^ 2 * L ^ 2 * (cfg α).η_l ^ 2 ≤ 1 ∧
          4 * L * G_ϑ * ((cfg α).effLR * (cfg α).η_l) ≤ 1 ∧
          constPsi_repaired (cfg α) 1 2 T L G_g G_ϑ ϑ_min σ_l σ_g σ_u a μ = c₀ + J α) ∧
      (0 < v ∧ v ≤ u ∧ 0 < w) ∧
      (∀ α ∈ Set.Ioo (0 : ℝ) 1, J 1 < J α) ∧
      ¬ ∃ α_star ∈ Set.Ioo (0 : ℝ) 1, ∀ α ∈ Set.Ioo (0 : ℝ) 1, J α_star ≤ J α := by
  dsimp only
  have hJ_strict_anti :
      ∀ {α β : ℝ}, 0 < α → α < β → β ≤ 1 →
        (9984 / 5 : ℝ) * (1 - β) + (192 / 5 : ℝ) * β + (52 / 3125 : ℝ) * ((1 - β) / β) ^ 2 <
          (9984 / 5 : ℝ) * (1 - α) + (192 / 5 : ℝ) * α + (52 / 3125 : ℝ) * ((1 - α) / α) ^ 2 := by
    intro α β hα hαβ hβ1
    have hβ : 0 < β := lt_trans hα hαβ
    have hlin : (9984 / 5 - 192 / 5 : ℝ) * (β - α) > 0 := by nlinarith
    have hr1 : 0 ≤ (1 - β) / β := div_nonneg (by linarith) hβ.le
    have hr2 : (1 - β) / β < (1 - α) / α := by
      rw [div_lt_div_iff₀ hβ hα]
      linarith
    have hsq : ((1 - β) / β) ^ 2 < ((1 - α) / α) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_nonneg hr1, abs_of_pos (lt_of_le_of_lt hr1 hr2)]; exact hr2)
    have hw_term : (52 / 3125 : ℝ) * ((1 - β) / β) ^ 2 < (52 / 3125 : ℝ) * ((1 - α) / α) ^ 2 :=
      mul_lt_mul_of_pos_left hsq (by norm_num)
    linarith
  refine ⟨trig1D_assumptionSmoothness, trig1D_assumptionBoundedStochGrad1,
    trig1D_assumptionBoundedStochGrad2, trig1D_assumptionBoundedHeterogeneity,
    ?_, ?_, ?_, by norm_num, ?_, ?_⟩
  · intro x
    rw [globalGrad_const (by decide : 0 < 2)]
    have hle := norm_trigGrad1D_le_one x
    nlinarith [norm_nonneg (trigGrad1D x)]
  · intro x
    rw [globalObj_const (by decide : 0 < 2)]
    exact trigObj1D_nonneg x
  · intro α ⟨hα0, hα1⟩
    refine ⟨by nlinarith, by norm_num [FedLADAParams.effLR_def], ?_⟩
    rw [constPsi_repaired_def]
    have hT_ne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
    have hα_ne : α ≠ 0 := hα0.ne'
    norm_num [FedLADAParams.effLR_def, constC_def, constC1_def, constC2_repaired_def, constC3_def,
      constGc_repaired_def, constSigmaSq_def]
    field_simp [hT_ne, hα_ne]
    ring
  · intro α ⟨hα0, hα1⟩
    have h := hJ_strict_anti hα0 hα1 le_rfl
    simpa using h
  · rintro ⟨α_star, ⟨h0, h1⟩, hmin⟩
    have hmid0 : 0 < (α_star + 1) / 2 := by linarith
    have hmid1 : (α_star + 1) / 2 < 1 := by linarith
    have hlt_mid : α_star < (α_star + 1) / 2 := by linarith
    have hJ_lt := hJ_strict_anti h0 hlt_mid hmid1.le
    have hJ_le := hmin ((α_star + 1) / 2) ⟨hmid0, hmid1⟩
    linarith

end Remark39Counterexample

end

end Papers.arxiv_2308_00522
