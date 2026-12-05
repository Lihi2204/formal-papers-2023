module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto De Marchi, "Implicit augmented
   Lagrangian and generalized optimization", arXiv:2302.00363, https://arxiv.org/abs/2302.00363v1,
   DOI: https://doi.org/10.23952/jano.6.2024.2.08. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2302_00363.ImplicitLagrangian

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Bases

/-!
# Safeguarded Augmented Lagrangian Convergence and Termination Analysis

This module formalizes the outer convergence and finite-termination theory of the safeguarded
implicit augmented Lagrangian method for composite nonconvex generalized programs
$$\min_{x \in E}\; \varphi(x) := f(x) + g(c(x))$$
on real inner product spaces $E$ and $F$:

1. **Feasibility of accumulation points**: feasibility $c(x^\ast) \in \mathrm{dom}\,g$ of
   subsequential limits and cluster points under (i) $\varphi$-attentive subsequential convergence,
   (ii) uniform upper boundedness of $\mathcal{L}_{\mu_k}(x_k,\hat{y}_k)$, (iii) positive lower
   boundedness of $\{\mu_k\}$ with closed $\mathrm{dom}\,g$, and (iv) positive lower boundedness of
   $\{\mu_k\}$ with step-to-step implicit AL descent, plus combined 4-way disjunctions.
2. **Eventual vanishing of inactive multipliers**: when $g = \delta_D$ and
   $c(x^\ast) \in \mathrm{int}\,D$ along $x_{\varphi(j)} \to x^\ast$, eventually $y_{\varphi(j)}=0$.
3. **Asymptotic KKT-stationarity**: when $\varepsilon_k \to 0$, every $\varphi$-attentive
   accumulation point $x^\ast$ is AKKT-stationary (and KKT-stationary under AKKT-regularity).
4. **Termination criteria**: single-step $\epsilon$-KKT-stationarity when
   $\max\{\varepsilon_k, V_k\} \le \epsilon$, subsequential decay $V_{\varphi(j)} \to 0$ toward any
   feasible accumulation point, and finite-step satisfaction of split tolerances
   $\varepsilon_k \le \varepsilon_{\mathrm{dual}}$, $V_k \le \varepsilon_{\mathrm{prim}}$ and of
   combined $\epsilon$-KKT termination.
5. **Nonlinear nonconvex witness**: a 2D problem with nonconvex quartic smooth objective and
   nonlinear constraint map admitting a non-constant contracting safeguarded `ALMSequence`
   trajectory converging $\varphi$-attentively to an AKKT-stationary point.

## Main declarations

- `Papers.arxiv_2302_00363.GeneralizedProgram.ALMSequence.isFeasible_of_attentiveTendsto`,
  `isFeasible_of_implicitAL_bddAbove`, `isFeasible_of_μ_bddBelow_isClosed`,
  `implicitAL_bddAbove_of_descent`, `isFeasible_of_μ_bddBelow_descent`,
  `isFeasible_of_tendsto_subseq`, `isFeasible_of_mapClusterPt`.
- `Papers.arxiv_2302_00363.GeneralizedProgram.ALMSequence.eventually_y_eq_zero_of_mem_interior`.
- `Papers.arxiv_2302_00363.GeneralizedProgram.ALMSequence.tendsto_c_sub_z_zero_of_isFeasible`,
  `tendsto_z_subseq_of_isFeasible`, `attentiveTendsto_g_z_subseq`,
  `isAKKTStationary_of_attentiveTendsto`, `isKKTStationary_of_attentiveTendsto`.
- `Papers.arxiv_2302_00363.GeneralizedProgram.ALMSequence.isApproxKKTStationary_of_max_le`,
  `tendsto_V_subseq_zero_of_isFeasible`, `exists_le_tol_of_isFeasible`,
  `exists_le_tol_of_mapClusterPt`, `exists_approxKKT_of_isFeasible`,
  `exists_approxKKT_of_mapClusterPt`.
- `Papers.arxiv_2302_00363.exists_nonconvex_attentive_almSequence`.

## Source correspondence

Anchored to `arXiv:2302.00363v1` (`TeX/Alg/ALM.tex`, `TeX/Text/ALM/Convergence.tex`, and
`TeX/Text/ALM/Termination.tex`):

- , , ,
  , , :
  `ALMSequence.isFeasible_of_attentiveTendsto`, `ALMSequence.isFeasible_of_implicitAL_bddAbove`,
  `ALMSequence.isFeasible_of_μ_bddBelow_isClosed`, `ALMSequence.implicitAL_bddAbove_of_descent`,
  `ALMSequence.isFeasible_of_μ_bddBelow_descent`, `ALMSequence.isFeasible_of_tendsto_subseq`,
  `ALMSequence.isFeasible_of_mapClusterPt`.
- : `ALMSequence.eventually_y_eq_zero_of_mem_interior`.
- , , :
  `ALMSequence.tendsto_c_sub_z_zero_of_isFeasible`, `ALMSequence.tendsto_z_subseq_of_isFeasible`,
  `ALMSequence.attentiveTendsto_g_z_subseq`, `ALMSequence.isAKKTStationary_of_attentiveTendsto`,
  `ALMSequence.isKKTStationary_of_attentiveTendsto`.
- , :
  `ALMSequence.isApproxKKTStationary_of_max_le`, `ALMSequence.tendsto_V_subseq_zero_of_isFeasible`,
  `ALMSequence.exists_le_tol_of_isFeasible`, `ALMSequence.exists_le_tol_of_mapClusterPt`,
  `ALMSequence.exists_approxKKT_of_isFeasible`, `ALMSequence.exists_approxKKT_of_mapClusterPt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_00363

open Filter Set VariationalAnalysis
open scoped Topology InnerProductSpace

namespace GeneralizedProgram

namespace ALMSequence

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {P : GeneralizedProgram E F}

private lemma exists_norm_yHat_le (seq : P.ALMSequence) :
    ∃ Δ_Y ≥ (0 : ℝ), ∀ k, ‖seq.yHat k‖ ≤ Δ_Y := by
  obtain ⟨R₀, hR₀⟩ := seq.hY_bdd.subset_closedBall (0 : F)
  refine ⟨max R₀ 0, le_max_right _ _, fun k ↦
    (by simpa [Metric.mem_closedBall, dist_zero_right] using
      hR₀ (seq.hyHat_mem k) : ‖seq.yHat k‖ ≤ R₀).trans (le_max_left _ _)⟩

private lemma tendsto_μ_smul_yHat_zero (seq : P.ALMSequence) {φ : ℕ → ℕ}
    (hμ : Tendsto (seq.μ ∘ φ) atTop (𝓝 0)) :
    Tendsto (fun j ↦ (seq.μ (φ j)) • seq.yHat (φ j)) atTop (𝓝 0) := by
  obtain ⟨Δ_Y, _, hΔ⟩ := seq.exists_norm_yHat_le
  refine tendsto_zero_iff_norm_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) (by simpa using hμ.abs.mul_const Δ_Y)
  rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hΔ (φ j)) (abs_nonneg _)

private lemma isBounded_range_of_tendsto_local {G : Type*} [SeminormedAddCommGroup G]
    {u : ℕ → G} {u₀ : G} (hu : Tendsto u atTop (𝓝 u₀)) : Bornology.IsBounded (Set.range u) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (Metric.ball_mem_nhds u₀ zero_lt_one))
  refine ((Set.finite_lt_nat N).image u |>.isBounded.union
    (Metric.isBounded_ball (x := u₀) (r := 1))).subset fun _ ⟨k, hk_eq⟩ ↦ hk_eq ▸
      if hk : k < N then Or.inl ⟨k, hk, rfl⟩ else Or.inr (hN k (not_lt.1 hk))

private lemma z_mem_highOrderProxOp (seq : P.ALMSequence) (k : ℕ) :
    seq.z k ∈ highOrderProxOp P.g 2 (seq.μ k) (P.c (seq.x k) + (seq.μ k) • seq.yHat k) := by
  rw [← P.alOracle_eq_highOrderProxOp (seq.μ_pos k) (seq.x k) (seq.yHat k)]
  exact seq.z_mem_alOracle k

private lemma tendsto_c_sub_z_zero_of_bddBelow (seq : P.ALMSequence)
    (hμ_min : ∃ μ_min > (0 : ℝ), ∀ k, μ_min ≤ seq.μ k) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Tendsto (fun j ↦ P.c (seq.x (φ j)) - seq.z (φ j)) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.2 <|
    ((seq.tendsto_V_zero_of_bddBelow hμ_min).comp hφ.tendsto_atTop).congr fun j ↦ seq.V_apply (φ j)

private lemma coe_toReal_implicitAL (seq : P.ALMSequence) (k : ℕ) :
    (((P.implicitAL (seq.μ k) (seq.x k) (seq.yHat k)).toReal : ℝ) : EReal) =
      P.implicitAL (seq.μ k) (seq.x k) (seq.yHat k) :=
  EReal.coe_toReal (implicitAL_ne_top_of_mem_alOracle (seq.z_mem_alOracle k))
    (implicitAL_ne_bot_of_mem_alOracle (seq.z_mem_alOracle k))

private lemma toReal_implicitAL_eq_explicit (hP : P.StandingAssumptions) (seq : P.ALMSequence)
    (k : ℕ) : (P.implicitAL (seq.μ k) (seq.x k) (seq.yHat k)).toReal =
      P.f (seq.x k) + (P.g (seq.z k)).toReal + ⟪seq.yHat k, P.c (seq.x k) - seq.z k⟫_ℝ +
        ‖P.c (seq.x k) - seq.z k‖ ^ 2 / (2 * seq.μ k) := by
  have heq := P.implicitAL_eq_explicitAL_of_mem_alOracle (seq.z_mem_alOracle k)
  rw [explicitAL_apply, ← EReal.coe_toReal (seq.g_z_lt_top k).ne (hP.proper_g.ne_bot (seq.z k)),
    ← EReal.coe_add, ← EReal.coe_add] at heq
  have hreal := congrArg EReal.toReal heq; rw [EReal.toReal_coe] at hreal; linarith

private lemma toReal_implicitAL_eq_completed_square (hP : P.StandingAssumptions)
    (seq : P.ALMSequence) (k : ℕ) : (P.implicitAL (seq.μ k) (seq.x k) (seq.yHat k)).toReal =
      P.f (seq.x k) + (P.g (seq.z k)).toReal +
        ‖P.c (seq.x k) + (seq.μ k) • seq.yHat k - seq.z k‖ ^ 2 / (2 * seq.μ k) -
        (seq.μ k / 2) * ‖seq.yHat k‖ ^ 2 := by
  have heq := (P.implicitAL_eq_explicitAL_of_mem_alOracle (seq.z_mem_alOracle k)).trans
    (P.explicitAL_eq_completed_square (seq.μ_pos k).ne' (seq.x k) (seq.z k) (seq.yHat k))
  rw [← EReal.coe_toReal (seq.g_z_lt_top k).ne (hP.proper_g.ne_bot (seq.z k)),
    ← EReal.coe_add, ← EReal.coe_add] at heq
  have hreal := congrArg EReal.toReal heq; rw [EReal.toReal_coe] at hreal; linarith

/-! ### Feasibility of Accumulation Points -/

/-- If a subsequence $x \circ \varphi$ of safeguarded augmented Lagrangian iterates converges
$\varphi$-attentively to $x^\ast$, then $x^\ast$ is feasible for $P$. -/
theorem isFeasible_of_attentiveTendsto (seq : P.ALMSequence) {xStar : E} {φ : ℕ → ℕ}
    (hatt : AttentiveTendsto P.obj (seq.x ∘ φ) xStar) : P.IsFeasible xStar :=
  isFeasible_iff.2 (lt_top_iff_ne_top.2 (attentiveTendsto_iff.1 hatt).2.1)

/-- Under `StandingAssumptions`, if $\mathcal{L}_{\mu_k}(x_k, \hat{y}_k) \le B$ uniformly for some
$B \in \mathbb{R}$, then the limit $x^\ast$ of any convergent primal subsequence
$x \circ \varphi \to x^\ast$ is feasible for $P$. -/
theorem isFeasible_of_implicitAL_bddAbove (hP : P.StandingAssumptions) (seq : P.ALMSequence)
    {xStar : E} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hx : Tendsto (seq.x ∘ φ) atTop (𝓝 xStar))
    (hB : ∃ B : ℝ, ∀ k, P.implicitAL (seq.μ k) (seq.x k) (seq.yHat k) ≤ (B : EReal)) :
    P.IsFeasible xStar := by
  rcases hB with ⟨B, hB_le⟩
  obtain ⟨Δ_Y, _, hΔ⟩ := seq.exists_norm_yHat_le
  have hL_le : ∀ k, (P.implicitAL (seq.μ k) (seq.x k) (seq.yHat k)).toReal ≤ B := fun k ↦ by
    have h := hB_le k; rwa [← seq.coe_toReal_implicitAL k, EReal.coe_le_coe_iff] at h
  have hc_tend := (hP.contDiff_c.continuous.tendsto xStar).comp hx
  have hf_tend : Tendsto (fun j ↦ P.f (seq.x (φ j))) atTop (𝓝 (P.f xStar)) :=
    (hP.contDiff_f.continuous.tendsto xStar).comp hx
  have hy_sq : ∀ k, (seq.μ k / 2) * ‖seq.yHat k‖ ^ 2 ≤ (seq.μ₀ / 2) * Δ_Y ^ 2 := fun k ↦ by
    have h1 : ‖seq.yHat k‖ ^ 2 ≤ Δ_Y ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hΔ k) 2
    nlinarith [seq.μ_le_μ₀ k, (seq.μ_pos k).le, sq_nonneg ‖seq.yHat k‖, sq_nonneg Δ_Y]
  have hz_tend : Tendsto (seq.z ∘ φ) atTop (𝓝 (P.c xStar)) := by
    rcases seq.bddBelow_pos_or_tendsto_zero with hμ_min | hμ_zero
    · simpa [Function.comp_def, sub_sub_cancel] using
        hc_tend.sub (seq.tendsto_c_sub_z_zero_of_bddBelow hμ_min hφ)
    · have hμ_sub : Tendsto (seq.μ ∘ φ) atTop (𝓝 0) := hμ_zero.comp hφ.tendsto_atTop
      let v : ℕ → F := fun j ↦ P.c (seq.x (φ j)) + (seq.μ (φ j)) • seq.yHat (φ j)
      have hv_tend : Tendsto v atTop (𝓝 (P.c xStar)) := by
        simpa [v, add_zero] using hc_tend.add (seq.tendsto_μ_smul_yHat_zero hμ_sub)
      have hz_bdd := isBounded_of_mem_highOrderProxOp_two_tendsto_zero hP.proper_g hP.proxBounded_g
        (fun j ↦ seq.μ_pos (φ j)) hμ_sub (isBounded_range_of_tendsto_local hv_tend)
        (fun j ↦ seq.z_mem_highOrderProxOp (φ j))
      obtain ⟨R₀, hR₀⟩ := hz_bdd.subset_closedBall (0 : F)
      let R : ℝ := max R₀ 0
      have hz_norm : ∀ j, ‖seq.z (φ j)‖ ≤ R := fun j ↦
        (by simpa [Metric.mem_closedBall, dist_zero_right] using
          hR₀ (Set.mem_range_self j) : ‖seq.z (φ j)‖ ≤ R₀).trans (le_max_left _ _)
      obtain ⟨c, hc_nn, b, hmin⟩ :=
        (isHighOrderProxBounded_iff_exists_rpow_lower_bound one_lt_two).1 hP.proxBounded_g
      have hsq_le : ∀ j, ‖v j - seq.z (φ j)‖ ^ 2 ≤ 2 * seq.μ (φ j) *
          (B + (seq.μ₀ / 2) * Δ_Y ^ 2 - P.f (seq.x (φ j)) - (b - c * R ^ 2)) := fun j ↦ by
        have hcomp := toReal_implicitAL_eq_completed_square hP seq (φ j)
        have hgz_lb : b - c * R ^ 2 ≤ (P.g (seq.z (φ j))).toReal := by
          have h1 := hmin (seq.z (φ j))
          rw [← EReal.coe_toReal (seq.g_z_lt_top (φ j)).ne (hP.proper_g.ne_bot _),
            EReal.coe_le_coe_iff, Real.rpow_two] at h1
          nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hz_norm j) 2]
        have h2μ : 0 < 2 * seq.μ (φ j) := by linarith [seq.μ_pos (φ j)]
        have hdiv : ‖v j - seq.z (φ j)‖ ^ 2 / (2 * seq.μ (φ j)) ≤
            B + (seq.μ₀ / 2) * Δ_Y ^ 2 - P.f (seq.x (φ j)) - (b - c * R ^ 2) := by
          dsimp only [v]; linarith [hL_le (φ j), hy_sq (φ j)]
        simpa [mul_div_cancel₀ _ h2μ.ne'] using mul_le_mul_of_nonneg_left hdiv h2μ.le
      have hrhs_zero : Tendsto (fun j ↦ 2 * seq.μ (φ j) *
          (B + (seq.μ₀ / 2) * Δ_Y ^ 2 - P.f (seq.x (φ j)) - (b - c * R ^ 2))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun j ↦ 2 * seq.μ (φ j)) atTop (𝓝 0) := by simpa using hμ_sub.const_mul 2
        have h2 := ((tendsto_const_nhds (x := B + (seq.μ₀ / 2) * Δ_Y ^ 2)).sub hf_tend).sub
          (tendsto_const_nhds (x := b - c * R ^ 2))
        simpa using h1.mul h2
      have hnorm_zero : Tendsto (fun j ↦ ‖v j - seq.z (φ j)‖) atTop (𝓝 0) := by
        have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
          (squeeze_zero (fun _ ↦ sq_nonneg _) hsq_le hrhs_zero)
        rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun j ↦ Real.sqrt_sq (norm_nonneg _)
      simpa [Function.comp_def, sub_sub_cancel] using
        hv_tend.sub (tendsto_zero_iff_norm_tendsto_zero.2 hnorm_zero)
  rw [isFeasible_iff_g_ne_top]; intro htop
  let M : ℝ := B + (seq.μ₀ / 2) * Δ_Y ^ 2 - P.f xStar + 2
  have hM_lt : (M : EReal) < P.g (P.c xStar) := htop ▸ EReal.coe_lt_top M
  obtain ⟨j, hj_g, hj_f⟩ := ((hz_tend.eventually (hP.lsc_g (P.c xStar) (M : EReal) hM_lt)).and
    ((tendsto_order.1 hf_tend).1 (P.f xStar - 1) (by linarith))).exists
  change (M : EReal) < P.g (seq.z (φ j)) at hj_g
  rw [← EReal.coe_toReal (seq.g_z_lt_top (φ j)).ne (hP.proper_g.ne_bot _),
    EReal.coe_lt_coe_iff] at hj_g
  have hcomp := toReal_implicitAL_eq_completed_square hP seq (φ j)
  have hpen_nn : 0 ≤ ‖P.c (seq.x (φ j)) + (seq.μ (φ j)) • seq.yHat (φ j) - seq.z (φ j)‖ ^ 2 /
      (2 * seq.μ (φ j)) := div_nonneg (sq_nonneg _) (by linarith [seq.μ_pos (φ j)])
  dsimp only [M] at hj_g; linarith [hL_le (φ j), hy_sq (φ j)]

/-- Under `StandingAssumptions`, if $\{\mu_k\}$ is bounded away from zero and $\mathrm{dom}\,g$ is
closed, then the limit $x^\ast$ of any convergent primal subsequence $x \circ \varphi \to x^\ast$
is feasible for $P$. -/
theorem isFeasible_of_μ_bddBelow_isClosed (hP : P.StandingAssumptions) (seq : P.ALMSequence)
    {xStar : E} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hx : Tendsto (seq.x ∘ φ) atTop (𝓝 xStar))
    (hμ_min : ∃ μ_min > (0 : ℝ), ∀ k, μ_min ≤ seq.μ k)
    (hdom : IsClosed {z : F | P.g z < ⊤}) : P.IsFeasible xStar := by
  have hc_tend := (hP.contDiff_c.continuous.tendsto xStar).comp hx
  have hz_tend : Tendsto (seq.z ∘ φ) atTop (𝓝 (P.c xStar)) := by
    simpa [Function.comp_def, sub_sub_cancel] using
      hc_tend.sub (seq.tendsto_c_sub_z_zero_of_bddBelow hμ_min hφ)
  exact isFeasible_iff_g_lt_top.2 <|
    hdom.mem_of_tendsto hz_tend (Eventually.of_forall fun j ↦ seq.g_z_lt_top (φ j))

/-- Under `StandingAssumptions`, if $\{\mu_k\}$ is bounded away from zero and
$\mathcal{L}_{\mu_{k+1}}(x_{k+1}, \hat{y}_{k+1}) \le \mathcal{L}_{\mu_{k+1}}(x_k, \hat{y}_{k+1})$
for all $k \in \mathbb{N}$, then $\{\mathcal{L}_{\mu_k}(x_k, \hat{y}_k)\}$ is uniformly bounded
above by a real constant. -/
theorem implicitAL_bddAbove_of_descent (hP : P.StandingAssumptions) (seq : P.ALMSequence)
    (hμ_min : ∃ μ_min > (0 : ℝ), ∀ k, μ_min ≤ seq.μ k)
    (hdesc : ∀ k, P.implicitAL (seq.μ (k + 1)) (seq.x (k + 1)) (seq.yHat (k + 1)) ≤
      P.implicitAL (seq.μ (k + 1)) (seq.x k) (seq.yHat (k + 1))) :
    ∃ B : ℝ, ∀ k, P.implicitAL (seq.μ k) (seq.x k) (seq.yHat k) ≤ (B : EReal) := by
  obtain ⟨Δ_Y, hΔ_nn, hΔ⟩ := seq.exists_norm_yHat_le
  obtain ⟨kStar, μStar, _, hμ_const, hdecay⟩ := seq.eventually_const_and_decay_of_bddBelow hμ_min
  let L : ℕ → ℝ := fun k ↦ (P.implicitAL (seq.μ k) (seq.x k) (seq.yHat k)).toReal
  have hstep : ∀ j ≥ kStar, L (j + 1) ≤ L j + 2 * Δ_Y * seq.V j := fun j hj ↦ by
    have hμj : seq.μ j = μStar := hμ_const j hj
    have hμj1 : seq.μ (j + 1) = μStar := hμ_const (j + 1) (Nat.le_succ_of_le hj)
    have hchain : (L (j + 1) : EReal) ≤ P.explicitAL μStar (seq.x j) (seq.z j) (seq.yHat (j + 1)) :=
      (seq.coe_toReal_implicitAL (j + 1)).le.trans <| (hdesc j).trans <|
        hμj1 ▸ P.implicitAL_le_explicitAL μStar (seq.x j) (seq.z j) (seq.yHat (j + 1))
    rw [explicitAL_apply, ← EReal.coe_toReal (seq.g_z_lt_top j).ne (hP.proper_g.ne_bot _),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hchain
    have hLj := toReal_implicitAL_eq_explicit hP seq j; rw [hμj] at hLj
    have hinner_diff : ⟪seq.yHat (j + 1), P.c (seq.x j) - seq.z j⟫_ℝ -
        ⟪seq.yHat j, P.c (seq.x j) - seq.z j⟫_ℝ =
        ⟪seq.yHat (j + 1) - seq.yHat j, P.c (seq.x j) - seq.z j⟫_ℝ := (inner_sub_left _ _ _).symm
    have hcs : ⟪seq.yHat (j + 1) - seq.yHat j, P.c (seq.x j) - seq.z j⟫_ℝ ≤
        2 * Δ_Y * seq.V j := by
      have h1 := real_inner_le_norm (seq.yHat (j + 1) - seq.yHat j) (P.c (seq.x j) - seq.z j)
      have h2 : ‖seq.yHat (j + 1) - seq.yHat j‖ ≤ 2 * Δ_Y :=
        (norm_sub_le _ _).trans (by linarith [hΔ (j + 1), hΔ j])
      rw [← seq.V_apply j] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (seq.V_nonneg j))
    dsimp only [L] at hchain ⊢; rw [hμj]; linarith
  have hV_geom : ∀ m : ℕ, seq.V (kStar + m) ≤ seq.V kStar * seq.θ ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show kStar + (m + 1) = (kStar + m) + 1 by omega]
      exact (hdecay _ (Nat.le_add_right kStar m)).trans
        ((mul_le_mul_of_nonneg_left ih seq.hθ_pos.le).trans_eq (by rw [pow_succ]; ring))
  have htel : ∀ m : ℕ, L (kStar + m) ≤
      L kStar + 2 * Δ_Y * seq.V kStar * ∑ i ∈ Finset.range m, seq.θ ^ i := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show kStar + (m + 1) = (kStar + m) + 1 by omega, Finset.sum_range_succ]
      have hst := hstep (kStar + m) (Nat.le_add_right kStar m)
      have hvm := mul_le_mul_of_nonneg_left (hV_geom m) (by positivity : (0 : ℝ) ≤ 2 * Δ_Y)
      linarith
  have hgeom_sum : ∀ m : ℕ, ∑ i ∈ Finset.range m, seq.θ ^ i ≤ 1 / (1 - seq.θ) := fun m ↦ by
    rw [le_div_iff₀ (sub_pos.2 seq.hθ_lt_one)]
    have hid : ∀ n : ℕ,
        (∑ i ∈ Finset.range n, seq.θ ^ i) * (1 - seq.θ) = 1 - seq.θ ^ n := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ihn => rw [Finset.sum_range_succ, pow_succ]; linarith
    rw [hid m]; linarith [pow_nonneg seq.hθ_pos.le m]
  let S : Finset ℝ := (Finset.range (kStar + 1)).image L
  have hS_ne : S.Nonempty := ⟨L 0, Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩⟩
  let B : ℝ := max (S.max' hS_ne) (L kStar + 2 * Δ_Y * seq.V kStar * (1 / (1 - seq.θ)))
  refine ⟨B, fun k ↦ ?_⟩
  rw [← seq.coe_toReal_implicitAL k, EReal.coe_le_coe_iff]; change L k ≤ B
  by_cases hk : k ≤ kStar
  · exact (Finset.le_max' S (L k) (Finset.mem_image.2
      ⟨k, Finset.mem_range.2 (by omega), rfl⟩)).trans (le_max_left _ _)
  · rw [show k = kStar + (k - kStar) by omega]
    have h1 := htel (k - kStar)
    have h2 := mul_le_mul_of_nonneg_left (hgeom_sum (k - kStar))
      (mul_nonneg (by positivity) (seq.V_nonneg kStar))
    exact (h1.trans (by linarith)).trans (le_max_right _ _)

/-- Under `StandingAssumptions`, if $\{\mu_k\}$ is bounded away from zero and
$\mathcal{L}_{\mu_{k+1}}(x_{k+1}, \hat{y}_{k+1}) \le \mathcal{L}_{\mu_{k+1}}(x_k, \hat{y}_{k+1})$
for all $k \in \mathbb{N}$, then the limit $x^\ast$ of any convergent primal subsequence
$x \circ \varphi \to x^\ast$ is feasible for $P$. -/
theorem isFeasible_of_μ_bddBelow_descent (hP : P.StandingAssumptions) (seq : P.ALMSequence)
    {xStar : E} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hx : Tendsto (seq.x ∘ φ) atTop (𝓝 xStar))
    (hμ_min : ∃ μ_min > (0 : ℝ), ∀ k, μ_min ≤ seq.μ k)
    (hdesc : ∀ k, P.implicitAL (seq.μ (k + 1)) (seq.x (k + 1)) (seq.yHat (k + 1)) ≤
      P.implicitAL (seq.μ (k + 1)) (seq.x k) (seq.yHat (k + 1))) : P.IsFeasible xStar :=
  seq.isFeasible_of_implicitAL_bddAbove hP hφ hx
    (seq.implicitAL_bddAbove_of_descent hP hμ_min hdesc)

/-- Combined four-way subsequential feasibility criterion: under `StandingAssumptions`, the limit
$x^\ast$ of any convergent primal subsequence $x \circ \varphi \to x^\ast$ is feasible for $P$
whenever (i) $x \circ \varphi \to_\varphi x^\ast$, (ii) $\mathcal{L}_{\mu_k}(x_k, \hat{y}_k)$ is
uniformly bounded above in $\mathbb{R}$, (iii) $\{\mu_k\}$ is bounded away from zero and
$\mathrm{dom}\,g$ is closed, or (iv) $\{\mu_k\}$ is bounded away from zero and
$\mathcal{L}_{\mu_{k+1}}(x_{k+1}, \hat{y}_{k+1}) \le \mathcal{L}_{\mu_{k+1}}(x_k, \hat{y}_{k+1})$
for all $k \in \mathbb{N}$. -/
theorem isFeasible_of_tendsto_subseq (hP : P.StandingAssumptions) (seq : P.ALMSequence)
    {xStar : E} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hx : Tendsto (seq.x ∘ φ) atTop (𝓝 xStar))
    (hcond :
      AttentiveTendsto P.obj (seq.x ∘ φ) xStar ∨
      (∃ B : ℝ, ∀ k, P.implicitAL (seq.μ k) (seq.x k) (seq.yHat k) ≤ (B : EReal)) ∨
      ((∃ μ_min > (0 : ℝ), ∀ k, μ_min ≤ seq.μ k) ∧ IsClosed {z : F | P.g z < ⊤}) ∨
      ((∃ μ_min > (0 : ℝ), ∀ k, μ_min ≤ seq.μ k) ∧
        ∀ k, P.implicitAL (seq.μ (k + 1)) (seq.x (k + 1)) (seq.yHat (k + 1)) ≤
          P.implicitAL (seq.μ (k + 1)) (seq.x k) (seq.yHat (k + 1)))) : P.IsFeasible xStar := by
  rcases hcond with hatt | hB | ⟨hμ, hdom⟩ | ⟨hμ, hdesc⟩
  · exact seq.isFeasible_of_attentiveTendsto hatt
  · exact seq.isFeasible_of_implicitAL_bddAbove hP hφ hx hB
  · exact seq.isFeasible_of_μ_bddBelow_isClosed hP hφ hx hμ hdom
  · exact seq.isFeasible_of_μ_bddBelow_descent hP hφ hx hμ hdesc

/-- Cluster-point form of the combined four-way feasibility criterion: under `StandingAssumptions`,
any cluster point $x^\ast$ of `seq.x` is feasible for $P$ under any of the four sufficient
conditions (attentive subsequence, uniform implicit AL upper bound, positive penalty lower bound
with closed $\mathrm{dom}\,g$, or positive penalty lower bound with step-to-step implicit AL
descent). -/
theorem isFeasible_of_mapClusterPt (hP : P.StandingAssumptions) (seq : P.ALMSequence)
    {xStar : E} (hcluster : MapClusterPt xStar atTop seq.x)
    (hcond :
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ AttentiveTendsto P.obj (seq.x ∘ φ) xStar) ∨
      (∃ B : ℝ, ∀ k, P.implicitAL (seq.μ k) (seq.x k) (seq.yHat k) ≤ (B : EReal)) ∨
      ((∃ μ_min > (0 : ℝ), ∀ k, μ_min ≤ seq.μ k) ∧ IsClosed {z : F | P.g z < ⊤}) ∨
      ((∃ μ_min > (0 : ℝ), ∀ k, μ_min ≤ seq.μ k) ∧
        ∀ k, P.implicitAL (seq.μ (k + 1)) (seq.x (k + 1)) (seq.yHat (k + 1)) ≤
          P.implicitAL (seq.μ (k + 1)) (seq.x k) (seq.yHat (k + 1)))) : P.IsFeasible xStar := by
  obtain ⟨φ, hφ, hx⟩ := hcluster.tendsto_subseq
  rcases hcond with ⟨_, _, hatt⟩ | hrest
  · exact seq.isFeasible_of_attentiveTendsto hatt
  · exact seq.isFeasible_of_tendsto_subseq hP hφ hx (Or.inr hrest)

/-! ### Primal-Slack Convergence, Inactive Multiplier Vanishing, and AKKT-Stationarity -/

/-- Under `StandingAssumptions`, along any primal subsequence $x \circ \varphi \to x^\ast$
converging to a feasible point $x^\ast$, $c(x_{\varphi(j)}) - z_{\varphi(j)} \to 0$. -/
theorem tendsto_c_sub_z_zero_of_isFeasible (hP : P.StandingAssumptions) (seq : P.ALMSequence)
    {xStar : E} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hx : Tendsto (seq.x ∘ φ) atTop (𝓝 xStar))
    (hfeas : P.IsFeasible xStar) :
    Tendsto (fun j ↦ P.c (seq.x (φ j)) - seq.z (φ j)) atTop (𝓝 0) := by
  rcases seq.bddBelow_pos_or_tendsto_zero with hμ_min | hμ_zero
  · exact seq.tendsto_c_sub_z_zero_of_bddBelow hμ_min hφ
  · have hμ_sub : Tendsto (seq.μ ∘ φ) atTop (𝓝 0) := hμ_zero.comp hφ.tendsto_atTop
    have hc_tend := (hP.contDiff_c.continuous.tendsto xStar).comp hx
    have hv_tend : Tendsto (fun j ↦ P.c (seq.x (φ j)) + (seq.μ (φ j)) • seq.yHat (φ j)) atTop
        (𝓝 (P.c xStar)) := by
      simpa [add_zero] using hc_tend.add (seq.tendsto_μ_smul_yHat_zero hμ_sub)
    have hz_tend := tendsto_of_mem_highOrderProxOp_two_tendsto_zero hP.proper_g hP.proxBounded_g
      (fun j ↦ seq.μ_pos (φ j)) hμ_sub hv_tend (isFeasible_iff_g_ne_top.1 hfeas)
      (fun j ↦ seq.z_mem_highOrderProxOp (φ j))
    simpa [sub_self] using hc_tend.sub hz_tend

/-- Under `StandingAssumptions`, along any primal subsequence $x \circ \varphi \to x^\ast$
converging to a feasible point $x^\ast$, the slack certificates satisfy
$z_{\varphi(j)} \to c(x^\ast)$. -/
theorem tendsto_z_subseq_of_isFeasible (hP : P.StandingAssumptions) (seq : P.ALMSequence)
    {xStar : E} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hx : Tendsto (seq.x ∘ φ) atTop (𝓝 xStar))
    (hfeas : P.IsFeasible xStar) : Tendsto (seq.z ∘ φ) atTop (𝓝 (P.c xStar)) := by
  simpa [Function.comp_def, sub_sub_cancel] using
    ((hP.contDiff_c.continuous.tendsto xStar).comp hx).sub
      (seq.tendsto_c_sub_z_zero_of_isFeasible hP hφ hx hfeas)

/-- Eventual vanishing of multipliers for strictly inactive set constraints: under
`StandingAssumptions`, if $g = \delta_D$ for $D \subseteq F$ and $x \circ \varphi \to x^\ast$ with
$c(x^\ast) \in \mathrm{int}\,D$, then eventually $y_{\varphi(j)} = 0$. -/
theorem eventually_y_eq_zero_of_mem_interior (hP : P.StandingAssumptions) (seq : P.ALMSequence)
    {D : Set F} (hg : P.g = charIndicator D) {xStar : E} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hx : Tendsto (seq.x ∘ φ) atTop (𝓝 xStar)) (hint : P.c xStar ∈ interior D) :
    ∀ᶠ j in atTop, seq.y (φ j) = 0 := by
  have hfeas : P.IsFeasible xStar := by
    rw [isFeasible_iff_g_ne_top, hg, charIndicator_of_mem (interior_subset hint)]
    exact EReal.coe_ne_top 0
  filter_upwards [(seq.tendsto_z_subseq_of_isFeasible hP hφ hx hfeas).eventually
    (isOpen_interior.mem_nhds hint)] with j hj_int
  have hprox : seq.z (φ j) ∈ highOrderProxOp (charIndicator D) 2 (seq.μ (φ j))
      (P.c (seq.x (φ j)) + (seq.μ (φ j)) • seq.yHat (φ j)) := by
    simpa only [hg] using seq.z_mem_highOrderProxOp (φ j)
  rw [seq.y_apply (φ j),
    eq_of_mem_highOrderProxOp_charIndicator_of_mem_interior (seq.μ_pos (φ j)) hprox hj_int,
    show P.c (seq.x (φ j)) - (P.c (seq.x (φ j)) + (seq.μ (φ j)) • seq.yHat (φ j)) =
      -((seq.μ (φ j)) • seq.yHat (φ j)) by abel,
    smul_neg, smul_smul, inv_mul_cancel₀ (seq.μ_pos (φ j)).ne', one_smul, add_neg_cancel]

/-- Under `StandingAssumptions`, if $x \circ \varphi$ converges $\varphi$-attentively to $x^\ast$,
then the slack subsequence $z \circ \varphi$ converges $g$-attentively to $c(x^\ast)$. -/
theorem attentiveTendsto_g_z_subseq (hP : P.StandingAssumptions) (seq : P.ALMSequence)
    {xStar : E} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hatt : AttentiveTendsto P.obj (seq.x ∘ φ) xStar) :
    AttentiveTendsto P.g (seq.z ∘ φ) (P.c xStar) := by
  have hfeas : P.IsFeasible xStar := seq.isFeasible_of_attentiveTendsto hatt
  rcases attentiveTendsto_iff.1 hatt with ⟨-, -, hx, hev_fin, hobj_tend⟩
  have hg_xStar_bot : P.g (P.c xStar) ≠ ⊥ := hP.proper_g.ne_bot (P.c xStar)
  have hg_xStar_top : P.g (P.c xStar) ≠ ⊤ := isFeasible_iff_g_ne_top.1 hfeas
  have hz_tend := seq.tendsto_z_subseq_of_isFeasible hP hφ hx hfeas
  have hcz_tend := seq.tendsto_c_sub_z_zero_of_isFeasible hP hφ hx hfeas
  rw [attentiveTendsto_iff]
  refine ⟨hg_xStar_bot, hg_xStar_top, hz_tend,
    Eventually.of_forall fun j ↦ ⟨hP.proper_g.ne_bot _, (seq.g_z_lt_top (φ j)).ne⟩, ?_⟩
  have hf_tend : Tendsto (fun j ↦ P.f (seq.x (φ j))) atTop (𝓝 (P.f xStar)) :=
    (hP.contDiff_f.continuous.tendsto xStar).comp hx
  have hobj_xStar : (P.obj xStar).toReal = P.f xStar + (P.g (P.c xStar)).toReal := by
    conv_lhs => rw [obj_apply, ← EReal.coe_toReal hg_xStar_top hg_xStar_bot,
      ← EReal.coe_add, EReal.toReal_coe]
  have hgc_fin : ∀ᶠ j in atTop, P.g (P.c (seq.x (φ j))) ≠ ⊤ := by
    filter_upwards [hev_fin] with j hj htop
    exact hj.2 (by rw [Function.comp_apply, obj_apply, htop, EReal.coe_add_top])
  have hgc_tend : Tendsto (fun j ↦ (P.g (P.c (seq.x (φ j)))).toReal) atTop
      (𝓝 (P.g (P.c xStar)).toReal) := by
    have hdiff := hobj_tend.sub hf_tend; rw [hobj_xStar, add_sub_cancel_left] at hdiff
    refine hdiff.congr' (hgc_fin.mono fun j hj_top ↦ ?_)
    conv_lhs => rw [Function.comp_apply, obj_apply,
      ← EReal.coe_toReal hj_top (hP.proper_g.ne_bot _), ← EReal.coe_add, EReal.toReal_coe]
    ring
  obtain ⟨Δ_Y, _, hΔ⟩ := seq.exists_norm_yHat_le
  have hinner_zero : Tendsto (fun j ↦ ⟪seq.yHat (φ j), P.c (seq.x (φ j)) - seq.z (φ j)⟫_ℝ)
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
        (by simpa using (tendsto_zero_iff_norm_tendsto_zero.1 hcz_tend).const_mul Δ_Y)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hΔ (φ j)) (norm_nonneg _))
  have hub_tend : Tendsto
      (fun j ↦ (P.g (P.c (seq.x (φ j)))).toReal -
        ⟪seq.yHat (φ j), P.c (seq.x (φ j)) - seq.z (φ j)⟫_ℝ)
      atTop (𝓝 (P.g (P.c xStar)).toReal) := by simpa using hgc_tend.sub hinner_zero
  have hev_ub : ∀ᶠ j in atTop, (P.g (seq.z (φ j))).toReal ≤
      (P.g (P.c (seq.x (φ j)))).toReal -
        ⟪seq.yHat (φ j), P.c (seq.x (φ j)) - seq.z (φ j)⟫_ℝ := by
    filter_upwards [hgc_fin] with j hj_top
    have hmin := isMinOn_univ_iff.1
      (isMinOn_of_mem_paramArgmin (mem_alOracle_iff.1 (seq.z_mem_alOracle (φ j))))
      (P.c (seq.x (φ j)))
    dsimp only at hmin
    rw [explicitAL_apply, explicitAL_apply, sub_self, inner_zero_right, norm_zero,
      zero_pow two_ne_zero, zero_div, add_zero, EReal.coe_zero, add_zero,
      ← EReal.coe_toReal (seq.g_z_lt_top (φ j)).ne (hP.proper_g.ne_bot _),
      ← EReal.coe_toReal hj_top (hP.proper_g.ne_bot _),
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
    have hpen_nn : 0 ≤ ‖P.c (seq.x (φ j)) - seq.z (φ j)‖ ^ 2 / (2 * seq.μ (φ j)) :=
      div_nonneg (sq_nonneg _) (by linarith [seq.μ_pos (φ j)])
    linarith
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have ha_lt : (a : EReal) < P.g (P.c xStar) := by
      rw [← EReal.coe_toReal hg_xStar_top hg_xStar_bot, EReal.coe_lt_coe_iff]; exact ha
    filter_upwards [hz_tend.eventually (hP.lsc_g (P.c xStar) (a : EReal) ha_lt)] with j hj
    change (a : EReal) < P.g (seq.z (φ j)) at hj; dsimp only [Function.comp_apply]
    rwa [← EReal.coe_toReal (seq.g_z_lt_top (φ j)).ne (hP.proper_g.ne_bot _),
      EReal.coe_lt_coe_iff] at hj
  · filter_upwards [hev_ub, (tendsto_order.1 hub_tend).2 b hb] with j hj_le hj_lt
    exact hj_le.trans_lt hj_lt

/-- Under `StandingAssumptions` and vanishing inner tolerances $\varepsilon_k \to 0$, every
$\varphi$-attentive accumulation point $x^\ast$ of a safeguarded `ALMSequence` trajectory
(witnessed by $x \circ \varphi \to_\varphi x^\ast$ with strictly monotone $\varphi$) is
AKKT-stationary for $P$. -/
theorem isAKKTStationary_of_attentiveTendsto [CompleteSpace E] [CompleteSpace F]
    (hP : P.StandingAssumptions) (seq : P.ALMSequence) (hε : Tendsto seq.ε atTop (𝓝 0))
    {xStar : E} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hatt : AttentiveTendsto P.obj (seq.x ∘ φ) xStar) : P.IsAKKTStationary xStar := by
  have hfeas : P.IsFeasible xStar := seq.isFeasible_of_attentiveTendsto hatt
  have hx : Tendsto (seq.x ∘ φ) atTop (𝓝 xStar) := (attentiveTendsto_iff.1 hatt).2.2.1
  rw [isAKKTStationary_iff]
  refine ⟨hfeas, seq.x ∘ φ, seq.y ∘ φ, seq.z ∘ φ, hx,
    seq.attentiveTendsto_g_z_subseq hP hφ hatt, ?_, fun j ↦ seq.y_mem_subdiff (φ j),
    seq.tendsto_c_sub_z_zero_of_isFeasible hP hφ hx hfeas⟩
  exact tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun j ↦ seq.dual_residual_le hP.contDiff_f hP.contDiff_c (φ j)) (hε.comp hφ.tendsto_atTop)

/-- Under `StandingAssumptions`, vanishing inner tolerances $\varepsilon_k \to 0$, and
AKKT-regularity of $x^\ast$, every $\varphi$-attentive accumulation point $x^\ast$ of a safeguarded
`ALMSequence` trajectory is KKT-stationary for $P$. -/
theorem isKKTStationary_of_attentiveTendsto [CompleteSpace E] [CompleteSpace F]
    (hP : P.StandingAssumptions) (seq : P.ALMSequence) (hε : Tendsto seq.ε atTop (𝓝 0))
    {xStar : E} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hatt : AttentiveTendsto P.obj (seq.x ∘ φ) xStar)
    (hreg : P.IsAKKTRegular xStar) : P.IsKKTStationary xStar :=
  hreg.isKKTStationary hP.contDiff_f (seq.isAKKTStationary_of_attentiveTendsto hP hε hφ hatt)

/-! ### Practical Termination Criteria and Finite-Iteration Guarantees -/

/-- Under `StandingAssumptions`, if a primal subsequence $x \circ \varphi$ converges to any
feasible point $x^\ast$, then $V \circ \varphi \to 0$. -/
theorem tendsto_V_subseq_zero_of_isFeasible (hP : P.StandingAssumptions) (seq : P.ALMSequence)
    {xStar : E} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hx : Tendsto (seq.x ∘ φ) atTop (𝓝 xStar))
    (hfeas : P.IsFeasible xStar) : Tendsto (seq.V ∘ φ) atTop (𝓝 0) :=
  (tendsto_zero_iff_norm_tendsto_zero.1
    (seq.tendsto_c_sub_z_zero_of_isFeasible hP hφ hx hfeas)).congr fun j ↦ (seq.V_apply (φ j)).symm

/-- Finite-step satisfaction of split dual and primal tolerances: under `StandingAssumptions` and
$\varepsilon_k \to 0$, if $x \circ \varphi \to x^\ast$ for a feasible point $x^\ast$, then for any
$\varepsilon_{\mathrm{dual}} > 0$ and $\varepsilon_{\mathrm{prim}} > 0$ there exists
$k \in \mathbb{N}$ with $\varepsilon_k \le \varepsilon_{\mathrm{dual}}$ and
$V_k \le \varepsilon_{\mathrm{prim}}$. -/
theorem exists_le_tol_of_isFeasible (hP : P.StandingAssumptions) (seq : P.ALMSequence)
    (hε : Tendsto seq.ε atTop (𝓝 0)) {xStar : E} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hx : Tendsto (seq.x ∘ φ) atTop (𝓝 xStar)) (hfeas : P.IsFeasible xStar)
    {ε_dual ε_prim : ℝ} (hε_dual : 0 < ε_dual) (hε_prim : 0 < ε_prim) :
    ∃ k : ℕ, seq.ε k ≤ ε_dual ∧ seq.V k ≤ ε_prim := by
  have hev_dual := (tendsto_order.1 (hε.comp hφ.tendsto_atTop)).2 ε_dual hε_dual
  have hev_prim := (tendsto_order.1
    (seq.tendsto_V_subseq_zero_of_isFeasible hP hφ hx hfeas)).2 ε_prim hε_prim
  obtain ⟨j, hj_dual, hj_prim⟩ := (hev_dual.and hev_prim).exists
  exact ⟨φ j, hj_dual.le, hj_prim.le⟩

/-- Cluster-point form of `exists_le_tol_of_isFeasible`: under `StandingAssumptions` and
$\varepsilon_k \to 0$, if `seq.x` admits a feasible cluster point $x^\ast$, then for any
$\varepsilon_{\mathrm{dual}} > 0$ and $\varepsilon_{\mathrm{prim}} > 0$ there exists
$k \in \mathbb{N}$ with $\varepsilon_k \le \varepsilon_{\mathrm{dual}}$ and
$V_k \le \varepsilon_{\mathrm{prim}}$. -/
theorem exists_le_tol_of_mapClusterPt (hP : P.StandingAssumptions) (seq : P.ALMSequence)
    (hε : Tendsto seq.ε atTop (𝓝 0)) {xStar : E} (hcluster : MapClusterPt xStar atTop seq.x)
    (hfeas : P.IsFeasible xStar) {ε_dual ε_prim : ℝ} (hε_dual : 0 < ε_dual)
    (hε_prim : 0 < ε_prim) : ∃ k : ℕ, seq.ε k ≤ ε_dual ∧ seq.V k ≤ ε_prim := by
  obtain ⟨φ, hφ, hx⟩ := hcluster.tendsto_subseq
  exact seq.exists_le_tol_of_isFeasible hP hε hφ hx hfeas hε_dual hε_prim

/-- Single-step termination soundness: when $f$ and $c$ are $C^1$, any outer iterate $k$ satisfying
$\max\{\varepsilon_k, V_k\} \le \epsilon$ is $\epsilon$-KKT-stationary for $P$. -/
theorem isApproxKKTStationary_of_max_le [CompleteSpace E] [CompleteSpace F] (seq : P.ALMSequence)
    (hf : ContDiff ℝ 1 P.f) (hc : ContDiff ℝ 1 P.c) {k : ℕ} {ϵ : ℝ}
    (hstop : max (seq.ε k) (seq.V k) ≤ ϵ) : P.IsApproxKKTStationary ϵ (seq.x k) := by
  have hε_le : seq.ε k ≤ ϵ := (le_max_left _ _).trans hstop
  have hV_le : seq.V k ≤ ϵ := (le_max_right _ _).trans hstop
  rw [isApproxKKTStationary_iff]
  refine ⟨seq.z k, seq.y k, seq.g_z_lt_top k, ⟨seq.y k, seq.y_mem_subdiff k⟩,
    (seq.dual_residual_le hf hc k).trans hε_le, ?_, seq.V_apply k ▸ hV_le⟩
  rw [Metric.infDist_zero_of_mem (seq.y_mem_subdiff k)]; exact (seq.V_nonneg k).trans hV_le

/-- Finite-step $\epsilon$-KKT termination: under `StandingAssumptions` and $\varepsilon_k \to 0$,
if $x \circ \varphi \to x^\ast$ for a feasible point $x^\ast$, then for every $\epsilon > 0$ there
exists $k \in \mathbb{N}$ satisfying $\max\{\varepsilon_k, V_k\} \le \epsilon$ and
`P.IsApproxKKTStationary ϵ (seq.x k)`. -/
theorem exists_approxKKT_of_isFeasible [CompleteSpace E] [CompleteSpace F]
    (hP : P.StandingAssumptions) (seq : P.ALMSequence) (hε : Tendsto seq.ε atTop (𝓝 0))
    {xStar : E} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hx : Tendsto (seq.x ∘ φ) atTop (𝓝 xStar))
    (hfeas : P.IsFeasible xStar) {ϵ : ℝ} (hϵ : 0 < ϵ) :
    ∃ k : ℕ, max (seq.ε k) (seq.V k) ≤ ϵ ∧ P.IsApproxKKTStationary ϵ (seq.x k) := by
  obtain ⟨k, hk_dual, hk_prim⟩ := seq.exists_le_tol_of_isFeasible hP hε hφ hx hfeas hϵ hϵ
  have hmax : max (seq.ε k) (seq.V k) ≤ ϵ := max_le hk_dual hk_prim
  exact ⟨k, hmax, seq.isApproxKKTStationary_of_max_le hP.contDiff_f hP.contDiff_c hmax⟩

/-- Cluster-point form of `exists_approxKKT_of_isFeasible`: under `StandingAssumptions` and
$\varepsilon_k \to 0$, if `seq.x` admits a feasible cluster point $x^\ast$, then for every
$\epsilon > 0$ there exists $k \in \mathbb{N}$ with $\max\{\varepsilon_k, V_k\} \le \epsilon$ and
`P.IsApproxKKTStationary ϵ (seq.x k)`. -/
theorem exists_approxKKT_of_mapClusterPt [CompleteSpace E] [CompleteSpace F]
    (hP : P.StandingAssumptions) (seq : P.ALMSequence) (hε : Tendsto seq.ε atTop (𝓝 0))
    {xStar : E} (hcluster : MapClusterPt xStar atTop seq.x) (hfeas : P.IsFeasible xStar)
    {ϵ : ℝ} (hϵ : 0 < ϵ) :
    ∃ k : ℕ, max (seq.ε k) (seq.V k) ≤ ϵ ∧ P.IsApproxKKTStationary ϵ (seq.x k) := by
  obtain ⟨φ, hφ, hx⟩ := hcluster.tendsto_subseq
  exact seq.exists_approxKKT_of_isFeasible hP hε hφ hx hfeas hϵ

end ALMSequence

end GeneralizedProgram

/-! ### Non-Vacuity Witness: Nonlinear Nonconvex Attentive ALM Trajectory -/

/-- Concrete 2D generalized program with a nonconvex quartic smooth objective $f$ and nonlinear
quadratic mapping $c$, together with a non-constant contracting safeguarded `ALMSequence`
trajectory having strictly positive initial primal-slack infeasibility, vanishing inner tolerances
$\varepsilon_k \to 0$, and $\varphi$-attentive convergence $x_k \to_\varphi x^\ast$ to an
AKKT-stationary point $x^\ast$. -/
theorem exists_nonconvex_attentive_almSequence :
    ∃ (P : GeneralizedProgram (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
      (seq : P.ALMSequence) (xStar : EuclideanSpace ℝ (Fin 2)),
      ¬ ConvexOn ℝ Set.univ P.f ∧
      (∃ x₁ x₂ : EuclideanSpace ℝ (Fin 2),
        P.c ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) ≠ (1 / 2 : ℝ) • P.c x₁ + (1 / 2 : ℝ) • P.c x₂) ∧
      P.StandingAssumptions ∧ 0 < seq.V 0 ∧ Tendsto seq.ε atTop (𝓝 0) ∧
      AttentiveTendsto P.obj seq.x xStar ∧ P.IsAKKTStationary xStar := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let e₀ : E2 := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0
  have hhalf : ∀ u : E2, u - (1 / 2 : ℝ) • u = (1 / 2 : ℝ) • u := fun u ↦ by
    calc u - (1 / 2 : ℝ) • u = (1 : ℝ) • u - (1 / 2 : ℝ) • u := by rw [one_smul]
      _ = (1 - 1 / 2 : ℝ) • u := (sub_smul 1 (1 / 2) u).symm
      _ = (1 / 2 : ℝ) • u := by norm_num
  let P : GeneralizedProgram E2 E2 :=
    { f := fun x ↦ (1 / 4 : ℝ) * (‖x‖ ^ 2 - 1) ^ 2,
      c := fun x ↦ (‖x‖ ^ 2 - 1) • e₀,
      g := fun z ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal) }
  have hsq_c1 : ContDiff ℝ 1 (fun v : E2 ↦ ‖v‖ ^ 2) := by
    convert contDiff_norm_rpow (E := E2) (p := (2 : ℝ)) one_lt_two using 1
    ext v; exact (Real.rpow_two ‖v‖).symm
  have hf_c1 : ContDiff ℝ 1 P.f := contDiff_const.mul ((hsq_c1.sub contDiff_const).pow 2)
  have hc_c1 : ContDiff ℝ 1 P.c := (hsq_c1.sub contDiff_const).smul contDiff_const
  have hg_cont : Continuous P.g :=
    continuous_coe_real_ereal.comp (continuous_const.mul (continuous_norm.pow 2))
  have hthresh : highOrderProxThreshold P.g 2 = ⊤ :=
    highOrderProxThreshold_eq_top_of_bddBelow two_pos fun _ ↦ EReal.coe_nonneg.2 (by positivity)
  have hP : P.StandingAssumptions :=
    { contDiff_f := hf_c1, contDiff_c := hc_c1,
      proper_g := ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
      lsc_g := hg_cont.lowerSemicontinuous,
      proxBounded_g := isHighOrderProxBounded_iff_pos_threshold.2 (by simp [hthresh]),
      inf_obj_gt_bot := (EReal.bot_lt_coe 0).trans_le (le_iInf fun x ↦ by
        rw [GeneralizedProgram.obj_apply]; dsimp only [P]
        rw [← EReal.coe_add]; exact EReal.coe_nonneg.2 (by positivity)),
      inf_obj_lt_top := (iInf_le _ e₀).trans_lt (by
        rw [GeneralizedProgram.obj_apply]; dsimp only [P]
        rw [← EReal.coe_add]; exact EReal.coe_lt_top _) }
  have hmid_zero : (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • (-e₀) = (0 : E2) := by
    rw [smul_neg, add_neg_cancel]
  have hnot_conv : ¬ ConvexOn ℝ Set.univ P.f := fun hconv ↦ by
    have hmid := hconv.2 (mem_univ e₀) (mem_univ (-e₀))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [hmid_zero] at hmid; dsimp only [P] at hmid
    rw [he₀_norm, norm_neg, he₀_norm, norm_zero] at hmid; norm_num at hmid
  have hnonlin_c : ∃ x₁ x₂ : E2, P.c ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) ≠
      (1 / 2 : ℝ) • P.c x₁ + (1 / 2 : ℝ) • P.c x₂ := ⟨e₀, -e₀, fun heq ↦ by
    rw [hmid_zero] at heq; dsimp only [P] at heq
    rw [norm_zero, he₀_norm, norm_neg, he₀_norm] at heq
    have hnorm := congrArg (‖·‖) heq; simp [he₀_norm] at hnorm⟩
  have horacle : ∀ x : E2, ((1 / 2 : ℝ) • P.c x) ∈ P.alOracle 1 x 0 := fun x ↦ by
    rw [P.alOracle_eq_highOrderProxOp zero_lt_one x 0, one_smul, add_zero]
    refine mem_highOrderProxOp_of_isMinOn
      (by rw [highOrderProxObj_apply]; dsimp only [P]
          rw [← EReal.coe_add]; exact EReal.coe_ne_bot _)
      (by rw [highOrderProxObj_apply]; dsimp only [P]
          rw [← EReal.coe_add]; exact EReal.coe_ne_top _)
      (isMinOn_univ_iff.2 fun z ↦ ?_)
    rw [highOrderProxObj_apply, highOrderProxObj_apply, Real.rpow_two, Real.rpow_two]
    dsimp only [P]; rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    set v : E2 := P.c x
    have h1 : (1 / 2 : ℝ) * ‖(1 / 2 : ℝ) • v‖ ^ 2 + ‖v - (1 / 2 : ℝ) • v‖ ^ 2 / (2 * 1) =
        (1 / 4 : ℝ) * ‖v‖ ^ 2 := by
      rw [hhalf v, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring
    have h2 : (1 / 2 : ℝ) * ‖z‖ ^ 2 + ‖v - z‖ ^ 2 / (2 * 1) =
        ‖z - (1 / 2 : ℝ) • v‖ ^ 2 + (1 / 4 : ℝ) * ‖v‖ ^ 2 := by
      have hexp1 := norm_sub_sq_real v z; have hexp2 := norm_sub_sq_real z ((1 / 2 : ℝ) • v)
      rw [real_inner_smul_right, real_inner_comm v z, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hexp2
      linarith
    linarith [sq_nonneg ‖z - (1 / 2 : ℝ) • v‖]
  let xSeq : ℕ → E2 := fun k ↦ Real.sqrt (1 + (1 / 4 : ℝ) ^ k) • e₀
  let zSeq : ℕ → E2 := fun k ↦ (1 / 2 : ℝ) • P.c (xSeq k)
  let εSeq : ℕ → ℝ := fun k ↦
    ‖gradient P.f (xSeq k) + (fderiv ℝ P.c (xSeq k)).adjoint (P.c (xSeq k) - zSeq k)‖
  have hcx : ∀ k, P.c (xSeq k) = ((1 / 4 : ℝ) ^ k) • e₀ := fun k ↦ by
    dsimp only [P, xSeq]; rw [norm_smul, he₀_norm, mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity), add_sub_cancel_left]
  have hV_val : ∀ k, ‖P.c (xSeq k) - zSeq k‖ = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k := fun k ↦ by
    dsimp only [zSeq]
    rw [hhalf, hcx k, smul_smul, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by positivity)]
  let seq : P.ALMSequence := {
    μ₀ := 1, hμ₀ := zero_lt_one, θ := 1 / 2, hθ_pos := by norm_num, hθ_lt_one := by norm_num,
    κ := 1 / 2, hκ_pos := by norm_num, hκ_lt_one := by norm_num,
    Y := {0}, hY_nonempty := Set.singleton_nonempty 0, hY_bdd := Bornology.isBounded_singleton,
    yHat := fun _ ↦ 0, hyHat_mem := fun _ ↦ Set.mem_singleton 0,
    ε := εSeq, hε_nonneg := fun _ ↦ norm_nonneg _, x := xSeq, z := zSeq, μ := fun _ ↦ 1,
    subproblem := fun k ↦ (GeneralizedProgram.isApproxUpsilonPair_explicitAL_iff hf_c1 hc_c1
      zero_lt_one).2 ⟨horacle (xSeq k), by simp [εSeq]⟩,
    μ_zero := rfl, μ_one := rfl,
    μ_succ := fun k ↦ by
      have hle : ‖P.c (xSeq (k + 1)) - zSeq (k + 1)‖ ≤ (1 / 2 : ℝ) * ‖P.c (xSeq k) - zSeq k‖ := by
        rw [hV_val (k + 1), hV_val k, pow_succ]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) k]
      simp only [hle, ↓reduceIte] }
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1)
  have hx_tend : Tendsto xSeq atTop (𝓝 e₀) := by
    have hadd : Tendsto (fun k ↦ 1 + (1 / 4 : ℝ) ^ k) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hpow
    have h1 : Tendsto (fun k ↦ Real.sqrt (1 + (1 / 4 : ℝ) ^ k)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp hadd
    simpa [xSeq] using h1.smul_const e₀
  have hgrad_e₀ : gradient P.f e₀ = 0 := by
    have hmin : IsLocalMin P.f e₀ := Filter.Eventually.of_forall fun x ↦ by
      dsimp only [P]; rw [he₀_norm]; norm_num; positivity
    rw [gradient, hmin.fderiv_eq_zero, map_zero]
  have hε_tend : Tendsto seq.ε atTop (𝓝 0) := by
    have hcont_grad : Continuous (gradient P.f) :=
      (InnerProductSpace.toDual ℝ E2).symm.continuous.comp (hf_c1.continuous_fderiv one_ne_zero)
    have hg_tend : Tendsto (fun k ↦ gradient P.f (xSeq k)) atTop (𝓝 0) := by
      simpa [Function.comp_def, hgrad_e₀] using (hcont_grad.tendsto e₀).comp hx_tend
    have hcz_norm : Tendsto (fun k ↦ ‖P.c (xSeq k) - zSeq k‖) atTop (𝓝 0) := by
      simpa [hV_val] using hpow.const_mul (1 / 2 : ℝ)
    have hfd_tend : Tendsto (fun k ↦ ‖fderiv ℝ P.c (xSeq k)‖) atTop (𝓝 ‖fderiv ℝ P.c e₀‖) :=
      (continuous_norm.comp (hc_c1.continuous_fderiv one_ne_zero) |>.tendsto e₀).comp hx_tend
    have hadj_tend : Tendsto
        (fun k ↦ (fderiv ℝ P.c (xSeq k)).adjoint (P.c (xSeq k) - zSeq k)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2 <|
        squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using hfd_tend.mul hcz_norm)
      simpa [ContinuousLinearMap.adjoint.norm_map] using
        ContinuousLinearMap.le_opNorm (fderiv ℝ P.c (xSeq k)).adjoint (P.c (xSeq k) - zSeq k)
    simpa [seq, εSeq] using (hg_tend.add hadj_tend).norm
  have hatt : AttentiveTendsto P.obj seq.x e₀ := by
    let φ_real : E2 → ℝ := fun x ↦ P.f x + (1 / 2 : ℝ) * ‖P.c x‖ ^ 2
    have hφ_cont : Continuous φ_real :=
      hf_c1.continuous.add (continuous_const.mul ((continuous_norm.comp hc_c1.continuous).pow 2))
    have hobj_eq : P.obj = fun x ↦ (φ_real x : EReal) := by
      ext x; rw [GeneralizedProgram.obj_apply]; dsimp only [P, φ_real]; rw [← EReal.coe_add]
    rw [hobj_eq]; exact attentiveTendsto_coe_of_continuousAt hφ_cont.continuousAt hx_tend
  refine ⟨P, seq, e₀, hnot_conv, hnonlin_c, hP, ?_, hε_tend, hatt,
    seq.isAKKTStationary_of_attentiveTendsto hP hε_tend strictMono_id hatt⟩
  rw [GeneralizedProgram.ALMSequence.V_apply]; dsimp only [seq]; rw [hV_val 0]; norm_num

end Papers.arxiv_2302_00363
