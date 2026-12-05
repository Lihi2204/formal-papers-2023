module

public import Papers.arxiv_2305_06682.FlowExistence
public import Papers.arxiv_2305_06682.MainRates

/-!
# Unconditional Convergence Rates, Tikhonov Existence, and Trajectory Witnesses

This module combines the coupled primal–dual flow existence theorem (`FlowExistence.lean`) with
the quantitative convergence, early-stopping, strong-convexity, and Tikhonov regularization rates
(`MainRates.lean`, `DualityAndTikhonov.lean`) for Apidopoulos, Molinari, Rosasco, and Villa
(`arXiv:2305.06682`, Sections 2–4).

Every main theorem in this module is fully unconditional on trajectory existence — it takes zero
`IsDualSubgradientFlowSol` or `IsTikhonovPath` hypotheses, constructing the coupled trajectory or
Tikhonov minimizer directly from the standing problem assumptions:

- **Unconditional Theorem 3.1**: `Papers.arxiv_2305_06682.dualSubgradientFlow_rates`,
  `Papers.arxiv_2305_06682.dualSubgradientFlow_rates_of_sublevelBounded`.
- **Unconditional Corollary 3.1 (early stopping)**:
  `Papers.arxiv_2305_06682.dualSubgradientFlow_earlyStopping`,
  `Papers.arxiv_2305_06682.dualSubgradientFlow_rates_and_earlyStopping`.
- **Unconditional Section 3.4 (strong convexity)**:
  `Papers.arxiv_2305_06682.dualSubgradientFlow_strongConvex_rates`.
- **Unconditional Euclidean specialization**:
  `Papers.arxiv_2305_06682.dualSubgradientFlow_euclidean_rates`.
- **Unconditional Theorem 3.2 (Tikhonov regularization)**:
  `Papers.arxiv_2305_06682.exists_isTikhonovPath`,
  `Papers.arxiv_2305_06682.tikhonov_rates_unconditional`,
  `Papers.arxiv_2305_06682.tikhonov_optimal_parameter_unconditional`.
- **Concrete non-degenerate trajectory witnesses**:
  `Papers.arxiv_2305_06682.l1CompressedSensing_trajectory_witness`,
  `Papers.arxiv_2305_06682.l1CompressedSensing_tikhonov_witness`,
  `Papers.arxiv_2305_06682.quadratic_strongConvex_trajectory_witness`.

## Source correspondence

Read against `RegDF.tex` (`arXiv:2305.06682`, Sections 2–4):
- `\label{basiccor}` & `\label{propexistence}`: `dualSubgradientFlow_rates`,
  `dualSubgradientFlow_rates_of_sublevelBounded`, `dualSubgradientFlow_rates_and_earlyStopping`.
- `\label{earlystop}`: `dualSubgradientFlow_earlyStopping`.
- Section 3.4 (strong convexity): `dualSubgradientFlow_strongConvex_rates`,
  `quadratic_strongConvex_trajectory_witness`.
- Theorem 3.2 (`\eqref{ee}`, `\eqref{e}`): `exists_isTikhonovPath`,
  `tikhonov_rates_unconditional`, `tikhonov_optimal_parameter_unconditional`.
- Section 1 & Section 2 (`\ell_1` sparse recovery): `dualSubgradientFlow_euclidean_rates`,
  `l1CompressedSensing_trajectory_witness`, `l1CompressedSensing_tikhonov_witness`.

## Formalization notes

All results are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2305_06682

section PrivateHelpers

private lemma lowerSemicontinuous_add_coe_real {X : Type*} [TopologicalSpace X]
    {g : X → EReal} {c : X → ℝ} (hg : LowerSemicontinuous g)
    (hg_bot : ∀ x : X, g x ≠ ⊥) (hc : Continuous c) :
    LowerSemicontinuous (fun x ↦ g x + (c x : EReal)) := by
  intro x₀ a ha
  cases a using EReal.rec with
  | bot =>
    refine Eventually.of_forall fun x ↦ ?_
    change (⊥ : EReal) < g x + (c x : EReal)
    rw [bot_lt_iff_ne_bot]
    intro hadd
    rcases EReal.add_eq_bot_iff.1 hadd with h1 | h2
    · exact hg_bot x h1
    · exact EReal.coe_ne_bot _ h2
  | top => exact absurd ha not_top_lt
  | coe r =>
    have hlt : ((r - c x₀ : ℝ) : EReal) < g x₀ := by
      have hsub := EReal.sub_lt_sub_of_lt_of_le ha (le_refl (c x₀ : EReal))
        (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
      have hlhs : ((r : EReal) - (c x₀ : EReal)) = ((r - c x₀ : ℝ) : EReal) :=
        (EReal.coe_sub r (c x₀)).symm
      have hrhs : (g x₀ + (c x₀ : EReal)) - (c x₀ : EReal) = g x₀ := by
        cases hgx : g x₀ using EReal.rec with
        | bot => exact absurd hgx (hg_bot x₀)
        | top => simp
        | coe v => simp [← EReal.coe_add, ← EReal.coe_sub]
      rwa [hlhs, hrhs] at hsub
    obtain ⟨s, hs1, hs2⟩ := EReal.exists_between_coe_real hlt
    have hs1' : r - c x₀ < s := EReal.coe_lt_coe_iff.1 hs1
    have hg_ev : ∀ᶠ x in 𝓝 x₀, (s : EReal) < g x := hg x₀ (s : EReal) hs2
    have hc_ev : ∀ᶠ x in 𝓝 x₀, r - c x < s :=
      (continuous_const.sub hc).continuousAt.eventually (gt_mem_nhds hs1')
    filter_upwards [hg_ev, hc_ev] with x hgx hcx
    have h1 : (r : EReal) < ((s + c x : ℝ) : EReal) := by
      rw [EReal.coe_lt_coe_iff]
      linarith
    have h2 : ((s + c x : ℝ) : EReal) ≤ g x + (c x : EReal) := by
      rw [EReal.coe_add]
      exact add_le_add_left hgx.le (c x : EReal)
    exact h1.trans_le h2

private lemma norm_le_of_quad_le {s a c r : ℝ} (hs : 0 < s) (hr : 0 ≤ r)
    (hquad : (s / 2) * r ^ 2 - a * r ≤ c) :
    r ≤ max (2 * |a| / s + 1) (2 * |c| / s + 1) := by
  by_contra hgt
  push Not at hgt
  have hgt1 : 2 * |a| / s + 1 < r := (le_max_left _ _).trans_lt hgt
  have hgt2 : 2 * |c| / s + 1 < r := (le_max_right _ _).trans_lt hgt
  have hr_pos : 0 < r := by
    have : 0 ≤ 2 * |a| / s := by positivity
    linarith
  have hlin1 : s / 2 ≤ (s / 2) * r - |a| := by
    have hmul := (div_lt_iff₀ hs).1 (by linarith : 2 * |a| / s < r - 1)
    linarith
  have hlin2 : |c| < r * (s / 2) := by
    have hmul := (div_lt_iff₀ hs).1 (by linarith : 2 * |c| / s < r - 1)
    linarith
  have hprod : r * (s / 2) ≤ (s / 2) * r ^ 2 - |a| * r := by
    have hsq : (s / 2) * r ^ 2 - |a| * r = r * ((s / 2) * r - |a|) := by ring
    rw [hsq]
    exact mul_le_mul_of_nonneg_left hlin1 hr_pos.le
  have ha_le : a * r ≤ |a| * r := mul_le_mul_of_nonneg_right (le_abs_self a) hr
  have hc_le : c ≤ |c| := le_abs_self c
  linarith

end PrivateHelpers

section UnconditionalFlowRates

universe u v

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- **Unconditional Theorem 3.1 & Corollary 3.1**: on a finite-dimensional primal Hilbert space
`H₁` and arbitrary real Hilbert space `H₂`, under the standing convexity, KKT saddle-point,
noise-bound, joint sublevel-boundedness, dual chain-rule, and initial-subdifferential assumptions,
there exists a coupled dual subgradient flow trajectory `(x, y)` with `y(0) = y₀` (whose dual
component `y` is uniquely determined) satisfying both the Theorem 3.1 convergence/stability rates
for all `t > 0` and the Corollary 3.1 early-stopping bounds at `t* = ‖y₀ - ybar‖ / δ`. -/
theorem dualSubgradientFlow_rates_and_earlyStopping
    [FiniteDimensional ℝ H₁]
    {J : H₁ → EReal} (hJ : IsProperConvexLsc J)
    {A : H₁ →L[ℝ] H₂} {f fδ : H₂} {δ : ℝ} {xbar : H₁} {ybar y₀ : H₂}
    (hpd : IsPrimalDualSol J A f xbar ybar) (hnoise : NoiseBound f fδ δ)
    (hcoerc : IsJointlySublevelBounded J A) (hchain : HasDualChainRule J A)
    (hy₀ : (TauCeti.subdifferential (innerₗ H₂) (inexactDual J A fδ) y₀).Nonempty) :
    ∃ (x : ℝ → H₁) (y : ℝ → H₂),
      y 0 = y₀ ∧
      IsDualSubgradientFlowSol J A fδ x y ∧
      (∀ t : ℝ, 0 < t →
        let C₀ : ℝ := ‖y₀ - ybar‖
        (bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (tailAvg x t) xbar ≤
            C₀ ^ 2 / t + 2 * C₀ * δ + δ ^ 2 * t) ∧
        (‖A (tailAvg x t) - f‖ ^ 2 ≤
            2 * C₀ ^ 2 / t ^ 2 + 6 * C₀ * (δ / t) + 6 * δ ^ 2) ∧
        (bregmanDiv J (-(ContinuousLinearMap.adjoint A (y t))) xbar (x t) ≤
            C₀ ^ 2 / (2 * t) + (3 * C₀ / 2) * δ + (3 / 2) * δ ^ 2 * t)) ∧
      (0 < δ → y₀ ≠ ybar →
        let t_star : ℝ := ‖y₀ - ybar‖ / δ
        (bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (tailAvg x t_star) xbar ≤
            4 * ‖y₀ - ybar‖ * δ) ∧
        (‖A (tailAvg x t_star) - f‖ ≤ Real.sqrt 14 * δ)) ∧
      (∀ (x' : ℝ → H₁) (y' : ℝ → H₂),
        IsDualSubgradientFlowSol J A fδ x' y' → y' 0 = y₀ → ∀ t : ℝ, 0 ≤ t → y' t = y t) := by
  obtain ⟨x, y, hy0, hsol, _, _, _, _, _, huniq⟩ :=
    exists_isDualSubgradientFlowSol hJ hcoerc hchain hy₀
  refine ⟨x, y, hy0, hsol, fun t ht ↦ ?_, fun hδ hy₀_ne ↦ ?_, huniq⟩
  · simpa only [hy0] using hsol.rates hJ hpd hnoise ht
  · have hy0_ne : y 0 ≠ ybar := by rwa [hy0]
    simpa only [hy0] using hsol.earlyStopping hJ hpd hnoise hδ hy0_ne

/-- **Unconditional Theorem 3.1**: constructs a coupled dual subgradient flow trajectory `(x, y)`
starting at `y₀` (with uniquely determined dual curve `y`) and establishes the three convergence
and stability bounds for all `t > 0`. -/
theorem dualSubgradientFlow_rates
    [FiniteDimensional ℝ H₁]
    {J : H₁ → EReal} (hJ : IsProperConvexLsc J)
    {A : H₁ →L[ℝ] H₂} {f fδ : H₂} {δ : ℝ} {xbar : H₁} {ybar y₀ : H₂}
    (hpd : IsPrimalDualSol J A f xbar ybar) (hnoise : NoiseBound f fδ δ)
    (hcoerc : IsJointlySublevelBounded J A) (hchain : HasDualChainRule J A)
    (hy₀ : (TauCeti.subdifferential (innerₗ H₂) (inexactDual J A fδ) y₀).Nonempty) :
    ∃ (x : ℝ → H₁) (y : ℝ → H₂),
      y 0 = y₀ ∧
      IsDualSubgradientFlowSol J A fδ x y ∧
      (∀ t : ℝ, 0 < t →
        let C₀ : ℝ := ‖y₀ - ybar‖
        (bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (tailAvg x t) xbar ≤
            C₀ ^ 2 / t + 2 * C₀ * δ + δ ^ 2 * t) ∧
        (‖A (tailAvg x t) - f‖ ^ 2 ≤
            2 * C₀ ^ 2 / t ^ 2 + 6 * C₀ * (δ / t) + 6 * δ ^ 2) ∧
        (bregmanDiv J (-(ContinuousLinearMap.adjoint A (y t))) xbar (x t) ≤
            C₀ ^ 2 / (2 * t) + (3 * C₀ / 2) * δ + (3 / 2) * δ ^ 2 * t)) ∧
      (∀ (x' : ℝ → H₁) (y' : ℝ → H₂),
        IsDualSubgradientFlowSol J A fδ x' y' → y' 0 = y₀ → ∀ t : ℝ, 0 ≤ t → y' t = y t) := by
  obtain ⟨x, y, hy0, hsol, hrates, _, huniq⟩ :=
    dualSubgradientFlow_rates_and_earlyStopping hJ hpd hnoise hcoerc hchain hy₀
  exact ⟨x, y, hy0, hsol, hrates, huniq⟩

/-- **Unconditional Theorem 3.1 under coercivity of `J`**: specialization of
`dualSubgradientFlow_rates` when `J` is sublevel-bounded (`IsSublevelBounded J`). -/
theorem dualSubgradientFlow_rates_of_sublevelBounded
    [FiniteDimensional ℝ H₁]
    {J : H₁ → EReal} (hJ : IsProperConvexLsc J)
    {A : H₁ →L[ℝ] H₂} {f fδ : H₂} {δ : ℝ} {xbar : H₁} {ybar y₀ : H₂}
    (hpd : IsPrimalDualSol J A f xbar ybar) (hnoise : NoiseBound f fδ δ)
    (hsub : IsSublevelBounded J) (hchain : HasDualChainRule J A)
    (hy₀ : (TauCeti.subdifferential (innerₗ H₂) (inexactDual J A fδ) y₀).Nonempty) :
    ∃ (x : ℝ → H₁) (y : ℝ → H₂),
      y 0 = y₀ ∧
      IsDualSubgradientFlowSol J A fδ x y ∧
      (∀ t : ℝ, 0 < t →
        let C₀ : ℝ := ‖y₀ - ybar‖
        (bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (tailAvg x t) xbar ≤
            C₀ ^ 2 / t + 2 * C₀ * δ + δ ^ 2 * t) ∧
        (‖A (tailAvg x t) - f‖ ^ 2 ≤
            2 * C₀ ^ 2 / t ^ 2 + 6 * C₀ * (δ / t) + 6 * δ ^ 2) ∧
        (bregmanDiv J (-(ContinuousLinearMap.adjoint A (y t))) xbar (x t) ≤
            C₀ ^ 2 / (2 * t) + (3 * C₀ / 2) * δ + (3 / 2) * δ ^ 2 * t)) ∧
      (∀ (x' : ℝ → H₁) (y' : ℝ → H₂),
        IsDualSubgradientFlowSol J A fδ x' y' → y' 0 = y₀ → ∀ t : ℝ, 0 ≤ t → y' t = y t) :=
  dualSubgradientFlow_rates hJ hpd hnoise (hsub.isJointlySublevelBounded A) hchain hy₀

/-- **Unconditional Corollary 3.1 (Early stopping)**: constructs a coupled dual subgradient flow
trajectory `(x, y)` starting at `y₀` (with uniquely determined dual curve `y`) and proves the
optimal early-stopping bounds at `t* = ‖y₀ - ybar‖ / δ` for `δ > 0` and `y₀ ≠ ybar`. -/
theorem dualSubgradientFlow_earlyStopping
    [FiniteDimensional ℝ H₁]
    {J : H₁ → EReal} (hJ : IsProperConvexLsc J)
    {A : H₁ →L[ℝ] H₂} {f fδ : H₂} {δ : ℝ} {xbar : H₁} {ybar y₀ : H₂}
    (hpd : IsPrimalDualSol J A f xbar ybar) (hnoise : NoiseBound f fδ δ)
    (hcoerc : IsJointlySublevelBounded J A) (hchain : HasDualChainRule J A)
    (hy₀ : (TauCeti.subdifferential (innerₗ H₂) (inexactDual J A fδ) y₀).Nonempty)
    (hδ : 0 < δ) (hy₀_ne : y₀ ≠ ybar) :
    ∃ (x : ℝ → H₁) (y : ℝ → H₂),
      y 0 = y₀ ∧
      IsDualSubgradientFlowSol J A fδ x y ∧
      (let t_star : ℝ := ‖y₀ - ybar‖ / δ;
        (bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (tailAvg x t_star) xbar ≤
            4 * ‖y₀ - ybar‖ * δ) ∧
        (‖A (tailAvg x t_star) - f‖ ≤ Real.sqrt 14 * δ)) ∧
      (∀ (x' : ℝ → H₁) (y' : ℝ → H₂),
        IsDualSubgradientFlowSol J A fδ x' y' → y' 0 = y₀ → ∀ t : ℝ, 0 ≤ t → y' t = y t) := by
  obtain ⟨x, y, hy0, hsol, _, hearly, huniq⟩ :=
    dualSubgradientFlow_rates_and_earlyStopping hJ hpd hnoise hcoerc hchain hy₀
  exact ⟨x, y, hy0, hsol, hearly hδ hy₀_ne, huniq⟩

/-- **Unconditional Section 3.4 (Strong convexity transfer)**: when `J` is finite-valued and
`μ`-strongly convex (`μ > 0`), coercivity holds automatically without an extra
`IsJointlySublevelBounded` hypothesis, yielding a coupled trajectory `(x, y)` with explicit
squared primal-distance rates `(μ / 2) ‖x̂(t) - xbar‖^2`. -/
theorem dualSubgradientFlow_strongConvex_rates
    [FiniteDimensional ℝ H₁]
    {J : H₁ → EReal} (hJ : IsProperConvexLsc J)
    {μ : ℝ} (hμ : 0 < μ)
    (hsc : StrongConvexOn univ μ (fun z ↦ (J z).toReal))
    (hJ_top : ∀ z : H₁, J z ≠ ⊤)
    {A : H₁ →L[ℝ] H₂} {f fδ : H₂} {δ : ℝ} {xbar : H₁} {ybar y₀ : H₂}
    (hpd : IsPrimalDualSol J A f xbar ybar) (hnoise : NoiseBound f fδ δ)
    (hchain : HasDualChainRule J A)
    (hy₀ : (TauCeti.subdifferential (innerₗ H₂) (inexactDual J A fδ) y₀).Nonempty) :
    ∃ (x : ℝ → H₁) (y : ℝ → H₂),
      y 0 = y₀ ∧
      IsDualSubgradientFlowSol J A fδ x y ∧
      (∀ t : ℝ, 0 < t →
        (μ / 2) * ‖tailAvg x t - xbar‖ ^ 2 ≤
          ‖y₀ - ybar‖ ^ 2 / t + 2 * ‖y₀ - ybar‖ * δ + δ ^ 2 * t) ∧
      (0 < δ → y₀ ≠ ybar →
        (μ / 2) * ‖tailAvg x (‖y₀ - ybar‖ / δ) - xbar‖ ^ 2 ≤ 4 * ‖y₀ - ybar‖ * δ) ∧
      (∀ (x' : ℝ → H₁) (y' : ℝ → H₂),
        IsDualSubgradientFlowSol J A fδ x' y' → y' 0 = y₀ → ∀ t : ℝ, 0 ≤ t → y' t = y t) := by
  obtain ⟨x, y, hy0, hsol, _, _, _, _, _, huniq⟩ :=
    exists_isDualSubgradientFlowSol_of_strongConvexOn hJ hμ hsc hJ_top hpd hchain hy₀
  obtain ⟨h1, h2⟩ := hsol.strongConvex_rates hJ hsc hJ_top hpd hnoise
  refine ⟨x, y, hy0, hsol, ?_, ?_, huniq⟩
  · simpa only [hy0] using h1
  · simpa only [hy0] using h2

/-- **Unconditional Euclidean specialization (Theorem 3.1 & Corollary 3.1 on `ℝ^p → ℝ^d`)**:
instantiates `dualSubgradientFlow_rates_and_earlyStopping` on finite-dimensional Euclidean spaces
`EuclideanSpace ℝ (Fin p)` and `EuclideanSpace ℝ (Fin d)`. -/
theorem dualSubgradientFlow_euclidean_rates
    {p d : ℕ} {J : EuclideanSpace ℝ (Fin p) → EReal} (hJ : IsProperConvexLsc J)
    {A : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f fδ : EuclideanSpace ℝ (Fin d)} {δ : ℝ}
    {xbar : EuclideanSpace ℝ (Fin p)} {ybar y₀ : EuclideanSpace ℝ (Fin d)}
    (hpd : IsPrimalDualSol J A f xbar ybar) (hnoise : NoiseBound f fδ δ)
    (hcoerc : IsJointlySublevelBounded J A) (hchain : HasDualChainRule J A)
    (hy₀ : (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (inexactDual J A fδ) y₀).Nonempty) :
    ∃ (x : ℝ → EuclideanSpace ℝ (Fin p)) (y : ℝ → EuclideanSpace ℝ (Fin d)),
      y 0 = y₀ ∧
      IsDualSubgradientFlowSol J A fδ x y ∧
      (∀ t : ℝ, 0 < t →
        let C₀ : ℝ := ‖y₀ - ybar‖
        (bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (tailAvg x t) xbar ≤
            C₀ ^ 2 / t + 2 * C₀ * δ + δ ^ 2 * t) ∧
        (‖A (tailAvg x t) - f‖ ^ 2 ≤
            2 * C₀ ^ 2 / t ^ 2 + 6 * C₀ * (δ / t) + 6 * δ ^ 2) ∧
        (bregmanDiv J (-(ContinuousLinearMap.adjoint A (y t))) xbar (x t) ≤
            C₀ ^ 2 / (2 * t) + (3 * C₀ / 2) * δ + (3 / 2) * δ ^ 2 * t)) ∧
      (0 < δ → y₀ ≠ ybar →
        let t_star : ℝ := ‖y₀ - ybar‖ / δ
        (bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (tailAvg x t_star) xbar ≤
            4 * ‖y₀ - ybar‖ * δ) ∧
        (‖A (tailAvg x t_star) - f‖ ≤ Real.sqrt 14 * δ)) ∧
      (∀ (x' : ℝ → EuclideanSpace ℝ (Fin p)) (y' : ℝ → EuclideanSpace ℝ (Fin d)),
        IsDualSubgradientFlowSol J A fδ x' y' → y' 0 = y₀ → ∀ t : ℝ, 0 ≤ t → y' t = y t) :=
  dualSubgradientFlow_rates_and_earlyStopping hJ hpd hnoise hcoerc hchain hy₀

end UnconditionalFlowRates

section UnconditionalTikhonov

universe u v

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- **Existence of the Tikhonov regularization path**: on a finite-dimensional primal Hilbert space
`H₁` and arbitrary real Hilbert space `H₂`, if `J` is proper, convex, and lower semicontinuous,
`(xbar, ybar)` is a primal–dual KKT solution, and `(J, A)` is jointly sublevel-bounded, then for
every regularization parameter `s > 0` there exists a pair `(u, v)` satisfying
`IsTikhonovPath J A fδ s u v`. -/
theorem exists_isTikhonovPath
    [FiniteDimensional ℝ H₁]
    {J : H₁ → EReal} (hJ : IsProperConvexLsc J)
    {A : H₁ →L[ℝ] H₂} {f fδ : H₂} {xbar : H₁} {ybar : H₂}
    (hpd : IsPrimalDualSol J A f xbar ybar)
    (hcoerc : IsJointlySublevelBounded J A)
    {s : ℝ} (hs : 0 < s) :
    ∃ (u : H₁) (v : H₂), IsTikhonovPath J A fδ s u v := by
  let quad : H₁ → ℝ := fun x ↦ (s / 2) * ‖A x - fδ‖ ^ 2
  let F : H₁ → EReal := fun x ↦ J x + (quad x : EReal)
  have hquad_cont : Continuous quad := by fun_prop
  have hF_lsc : LowerSemicontinuous F :=
    lowerSemicontinuous_add_coe_real hJ.lowerSemicontinuous hJ.ne_bot hquad_cont
  have hxbar_top : J xbar ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H₁) hpd.subgrad
  have hxbar_bot : J xbar ≠ ⊥ := hJ.ne_bot xbar
  set M₀ : ℝ := (J xbar).toReal + quad xbar
  have hFxbar : F xbar = (M₀ : EReal) := by
    simp only [F, M₀, EReal.coe_add, EReal.coe_toReal hxbar_top hxbar_bot]
  let K : Set H₁ := F ⁻¹' Iic (M₀ : EReal)
  have hK_ne : K.Nonempty := ⟨xbar, by simp [K, hFxbar]⟩
  have hK_closed : IsClosed K := hF_lsc.isClosed_preimage (M₀ : EReal)
  have hK_bdd : Bornology.IsBounded K := by
    set c : ℝ := M₀ - (J xbar).toReal + ‖ybar‖ * ‖fδ - f‖
    set B : ℝ := max (2 * |‖ybar‖| / s + 1) (2 * |c| / s + 1)
    obtain ⟨R, hR⟩ := (isJointlySublevelBounded_def J A).1 hcoerc M₀ (B + ‖fδ‖)
    refine (Metric.isBounded_closedBall (x := (0 : H₁)) (r := R)).subset fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx_le : F x ≤ (M₀ : EReal) := hx
    have hq_nonneg : (0 : EReal) ≤ (quad x : EReal) :=
      EReal.coe_nonneg.2 (by dsimp [quad]; positivity)
    have hJx_le : J x ≤ (M₀ : EReal) := by
      calc
        J x = J x + (0 : EReal) := (add_zero _).symm
        _ ≤ J x + (quad x : EReal) := add_le_add_right hq_nonneg (J x)
        _ ≤ (M₀ : EReal) := hx_le
    have hJx_top : J x ≠ ⊤ := fun htop ↦ by
      rw [htop] at hJx_le
      exact EReal.coe_ne_top M₀ (top_le_iff.1 hJx_le)
    have hJx_real : (J x).toReal + quad x ≤ M₀ := by
      have hF_le : ((J x).toReal + quad x : EReal) ≤ (M₀ : EReal) := by
        simpa only [F, EReal.coe_add, EReal.coe_toReal hJx_top (hJ.ne_bot x)] using hx_le
      exact EReal.coe_le_coe_iff.1 hF_le
    have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₁) hpd.subgrad hJx_top
    have hinner : innerₗ H₁ (x - xbar) (-(ContinuousLinearMap.adjoint A ybar)) =
        -⟪ybar, A x - f⟫_ℝ := by
      rw [innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
        map_sub, hpd.feasible, real_inner_comm]
    rw [hinner] at hsub
    have hsplit : A x - f = (A x - fδ) + (fδ - f) := by abel
    have hinner_le : ⟪ybar, A x - f⟫_ℝ ≤ ‖ybar‖ * ‖A x - fδ‖ + ‖ybar‖ * ‖fδ - f‖ := by
      rw [hsplit, inner_add_right]
      exact add_le_add (real_inner_le_norm _ _) (real_inner_le_norm _ _)
    have hquad_le : (s / 2) * ‖A x - fδ‖ ^ 2 - ‖ybar‖ * ‖A x - fδ‖ ≤ c := by
      dsimp only [quad, c] at hJx_real ⊢
      linarith
    have hv_le : ‖A x - fδ‖ ≤ B := norm_le_of_quad_le hs (norm_nonneg _) hquad_le
    have hAx_le : ‖A x‖ ≤ B + ‖fδ‖ := by
      calc
        ‖A x‖ = ‖(A x - fδ) + fδ‖ := by abel_nf
        _ ≤ ‖A x - fδ‖ + ‖fδ‖ := norm_add_le _ _
        _ ≤ B + ‖fδ‖ := add_le_add_left hv_le _
    exact hR x hJx_le hAx_le
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  obtain ⟨u, huK, hu_min⟩ := (hF_lsc.lowerSemicontinuousOn K).exists_isMinOn hK_ne hK_compact
  have hu_global : ∀ z : H₁, F u ≤ F z := by
    intro z
    by_cases hz : z ∈ K
    · exact hu_min hz
    · have hgt : (M₀ : EReal) < F z := not_le.1 hz
      exact (huK : F u ≤ (M₀ : EReal)).trans hgt.le
  have hu_le_M₀ : F u ≤ (M₀ : EReal) := huK
  have hu_top : J u ≠ ⊤ := by
    intro htop
    have h1 : F u = ⊤ := by
      simp only [F, htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    rw [h1] at hu_le_M₀
    exact EReal.coe_ne_top M₀ (top_le_iff.1 hu_le_M₀)
  have hu_bot : J u ≠ ⊥ := hJ.ne_bot u
  refine ⟨u, A u - fδ, ⟨hs, ?_, rfl⟩⟩
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨hu_bot, hu_top, fun z ↦ ?_⟩
  rcases eq_or_ne (J z) ⊤ with hz_top | hz_top
  · rw [hz_top]
    exact le_top
  · have hz_bot : J z ≠ ⊥ := hJ.ne_bot z
    have hslope : ∀ t ∈ Ioo (0 : ℝ) 1,
        0 ≤ (J z).toReal - (J u).toReal + s * ⟪A u - fδ, A (z - u)⟫_ℝ +
          (s / 2) * t * ‖A (z - u)‖ ^ 2 := by
      intro t ht
      set xt : H₁ := (1 - t) • u + t • z
      have hconv := hJ.convex_epigraph
        (x := (u, (J u).toReal)) (y := (z, (J z).toReal))
        (by simp [EReal.coe_toReal hu_top hu_bot])
        (by simp [EReal.coe_toReal hz_top hz_bot])
        (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
      simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hconv
      have hmin_t := hu_global xt
      have hF_le : ((J u).toReal + quad u : EReal) ≤
          (((1 - t) * (J u).toReal + t * (J z).toReal + quad xt : ℝ) : EReal) := by
        have h1 : F u = (((J u).toReal + quad u : ℝ) : EReal) := by
          simp only [F, EReal.coe_add, EReal.coe_toReal hu_top hu_bot]
        have h2 : F xt ≤ (((1 - t) * (J u).toReal + t * (J z).toReal + quad xt : ℝ) : EReal) := by
          rw [EReal.coe_add]
          exact add_le_add_left hconv (quad xt : EReal)
        exact (h1 ▸ hmin_t).trans h2
      have hreal : (J u).toReal + quad u ≤
          (1 - t) * (J u).toReal + t * (J z).toReal + quad xt :=
        EReal.coe_le_coe_iff.1 hF_le
      have hAxt : A xt - fδ = (A u - fδ) + t • A (z - u) := by
        have hxt_eq : xt = u + t • (z - u) := by dsimp [xt]; module
        rw [hxt_eq, map_add, map_smul]
        abel
      have hnorm_xt : ‖A xt - fδ‖ ^ 2 =
          ‖A u - fδ‖ ^ 2 + 2 * t * ⟪A u - fδ, A (z - u)⟫_ℝ + t ^ 2 * ‖A (z - u)‖ ^ 2 := by
        rw [hAxt, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.1.le]
        ring
      have hq_diff : quad xt - quad u =
          s * t * ⟪A u - fδ, A (z - u)⟫_ℝ + (s / 2) * t ^ 2 * ‖A (z - u)‖ ^ 2 := by
        dsimp [quad]
        rw [hnorm_xt]
        ring
      have hmul : 0 ≤ t * ((J z).toReal - (J u).toReal + s * ⟪A u - fδ, A (z - u)⟫_ℝ +
          (s / 2) * t * ‖A (z - u)‖ ^ 2) := by
        linarith
      exact nonneg_of_mul_nonneg_right hmul ht.1
    have hlim : Tendsto
        (fun t : ℝ ↦ (J z).toReal - (J u).toReal + s * ⟪A u - fδ, A (z - u)⟫_ℝ +
          (s / 2) * t * ‖A (z - u)‖ ^ 2)
        (𝓝[>] 0)
        (𝓝 ((J z).toReal - (J u).toReal + s * ⟪A u - fδ, A (z - u)⟫_ℝ +
          (s / 2) * 0 * ‖A (z - u)‖ ^ 2)) :=
      (by fun_prop : Continuous _).continuousWithinAt
    have hle := ge_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hslope)
    have hinner :
        innerₗ H₁ (z - u) (-(s • ContinuousLinearMap.adjoint A (A u - fδ))) =
          -(s * ⟪A u - fδ, A (z - u)⟫_ℝ) := by
      rw [innerₗ_apply_apply, inner_neg_right, real_inner_smul_right,
        ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    rw [hinner, ← EReal.coe_toReal hu_top hu_bot, ← EReal.coe_toReal hz_top hz_bot,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith

/-- **Unconditional Tikhonov regularization rates (Theorem 3.2)**: combines
`exists_isTikhonovPath` and `tikhonov_rates` to produce a Tikhonov pair `(u, v)` at any `s > 0`
satisfying both the symmetrized Bregman and residual bounds. -/
theorem tikhonov_rates_unconditional
    [FiniteDimensional ℝ H₁]
    {J : H₁ → EReal} (hJ : IsProperConvexLsc J)
    {A : H₁ →L[ℝ] H₂} {f fδ : H₂} {δ s : ℝ} {xbar : H₁} {ybar : H₂}
    (hpd : IsPrimalDualSol J A f xbar ybar) (hnoise : NoiseBound f fδ δ)
    (hcoerc : IsJointlySublevelBounded J A) (hs : 0 < s) :
    ∃ (u : H₁) (v : H₂),
      IsTikhonovPath J A fδ s u v ∧
      (bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) u xbar +
          bregmanDiv J (-(s • ContinuousLinearMap.adjoint A v)) xbar u ≤
        (1 / (4 * s)) * (‖ybar‖ + s * δ) ^ 2) ∧
      (‖A u - f‖ ≤ ‖ybar‖ / s + δ) := by
  obtain ⟨u, v, htikh⟩ := exists_isTikhonovPath hJ hpd hcoerc hs
  obtain ⟨h1, h2⟩ := tikhonov_rates hpd hnoise htikh
  exact ⟨u, v, htikh, h1, h2⟩

/-- **Unconditional optimal Tikhonov parameter selection (Theorem 3.2)**: at `s* = ‖ybar‖ / δ`
(for `δ > 0`, `ybar ≠ 0`), produces a Tikhonov pair `(u, v)` satisfying the `O(‖ybar‖ δ)`
symmetrized Bregman bound and `‖A u - f‖ ≤ 2 δ`. -/
theorem tikhonov_optimal_parameter_unconditional
    [FiniteDimensional ℝ H₁]
    {J : H₁ → EReal} (hJ : IsProperConvexLsc J)
    {A : H₁ →L[ℝ] H₂} {f fδ : H₂} {δ : ℝ} {xbar : H₁} {ybar : H₂}
    (hpd : IsPrimalDualSol J A f xbar ybar) (hnoise : NoiseBound f fδ δ)
    (hcoerc : IsJointlySublevelBounded J A) (hδ : 0 < δ) (hybar : ybar ≠ 0) :
    let s_star : ℝ := ‖ybar‖ / δ
    ∃ (u : H₁) (v : H₂),
      IsTikhonovPath J A fδ s_star u v ∧
      (bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) u xbar +
          bregmanDiv J (-(s_star • ContinuousLinearMap.adjoint A v)) xbar u ≤
        ‖ybar‖ * δ) ∧
      (‖A u - f‖ ≤ 2 * δ) := by
  intro s_star
  have hs_pos : 0 < s_star := div_pos (norm_pos_iff.2 hybar) hδ
  obtain ⟨u, v, htikh⟩ := exists_isTikhonovPath hJ hpd hcoerc hs_pos
  obtain ⟨h1, h2⟩ := tikhonov_optimal_parameter hpd hnoise hδ hybar htikh
  exact ⟨u, v, htikh, h1, h2⟩

end UnconditionalTikhonov

section ConcreteWitnesses

/-- Coordinate-sum measurement operator `A(x) = x₀ + x₁` from `ℝ²` to `ℝ¹`. -/
def sumCoordOp : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  { toLinearMap := ⟨⟨fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x 0 + x 1),
      fun _ _ ↦ by ext; simp [add_add_add_comm]⟩, fun _ _ ↦ by ext; simp [mul_add]⟩
    cont := by fun_prop }

theorem sumCoordOp_def :
    sumCoordOp =
      { toLinearMap := ⟨⟨fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x 0 + x 1),
          fun _ _ ↦ by ext; simp [add_add_add_comm]⟩, fun _ _ ↦ by ext; simp [mul_add]⟩
        cont := by fun_prop } := by rfl

@[simp]
theorem sumCoordOp_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) :
    sumCoordOp x i = x 0 + x 1 := by rfl

/-- Helper: norm on `EuclideanSpace ℝ (Fin 1)` equals the absolute value of coordinate `0`. -/
private lemma euclidean_fin1_norm (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ = |z 0| := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]

/-- Helper proving sublevel-boundedness of `J(x) = |x₀| + |x₁|` on `EuclideanSpace ℝ (Fin 2)`. -/
private lemma l1_isSublevelBounded :
    IsSublevelBounded (fun x : EuclideanSpace ℝ (Fin 2) ↦ ((|x 0| + |x 1| : ℝ) : EReal)) := by
  rw [isSublevelBounded_def]
  intro M
  refine ⟨max M 0, fun x hx ↦ ?_⟩
  have hle : |x 0| + |x 1| ≤ max M 0 := (EReal.coe_le_coe_iff.1 hx).trans (le_max_left M 0)
  have hsq : ‖x‖ ^ 2 ≤ (max M 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs]
    have h0 : 0 ≤ |x 0| := abs_nonneg _
    have h1 : 0 ≤ |x 1| := abs_nonneg _
    nlinarith
  nlinarith [norm_nonneg x, le_max_right M 0]

/-- Helper showing `fδ ∈ ∂(inexactDual J A fδ)(0)` whenever `J ≥ 0` and `J 0 = 0`. -/
private lemma mem_subdifferential_inexactDual_zero_of_nonneg
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {J : H₁ → EReal} {A : H₁ →L[ℝ] H₂} {fδ : H₂}
    (hJ0 : J 0 = 0) (hJ_nonneg : ∀ x : H₁, (0 : EReal) ≤ J x) :
    fδ ∈ TauCeti.subdifferential (innerₗ H₂) (inexactDual J A fδ) 0 := by
  have hJstar0 : TauCeti.fenchelConjugate (innerₗ H₁) J 0 = 0 := by
    refine le_antisymm ?_ ?_
    · refine TauCeti.fenchelConjugate_le (innerₗ H₁) fun x ↦ ?_
      simp only [innerₗ_apply_apply, inner_zero_right, EReal.coe_zero, zero_sub]
      have := hJ_nonneg x
      cases hJx : J x using EReal.rec with
      | bot => rw [hJx] at this; exact absurd this (by simp)
      | top => simp
      | coe r =>
        rw [hJx, ← EReal.coe_zero, EReal.coe_le_coe_iff] at this
        rw [← EReal.coe_neg, ← EReal.coe_zero, EReal.coe_le_coe_iff]
        linarith
    · have h0 := TauCeti.sub_le_fenchelConjugate (innerₗ H₁) J 0 0
      simpa [hJ0] using h0
  have hD0 : inexactDual J A fδ 0 = 0 := by
    simp [inexactDual_def, hJstar0]
  rw [TauCeti.mem_subdifferential_iff, hD0]
  refine ⟨EReal.zero_ne_bot, EReal.zero_ne_top, fun z ↦ ?_⟩
  rw [zero_add, sub_zero, innerₗ_apply_apply, real_inner_comm fδ z, inexactDual_def]
  have hge : (0 : EReal) ≤
      TauCeti.fenchelConjugate (innerₗ H₁) J (-(ContinuousLinearMap.adjoint A z)) := by
    have h0 := TauCeti.sub_le_fenchelConjugate (innerₗ H₁) J 0 (-(ContinuousLinearMap.adjoint A z))
    simpa [hJ0] using h0
  simpa only [zero_add] using add_le_add_left hge (⟪fδ, z⟫_ℝ : EReal)

/-- **Concrete non-smooth `\ell_1` compressed-sensing trajectory witness**: on `ℝ² → ℝ¹` with
`J(x) = |x₀| + |x₁|`, `A(x) = x₀ + x₁`, `f = 1`, `f^δ = 3/2`, `δ = 1/2`, `xbar = (1, 0)`,
`ybar = -1`, and `y₀ = 0`, unconditionally constructs a coupled dual subgradient flow trajectory
`(x, y)` starting at `y(0) = 0` that satisfies both Theorem 3.1 (for all `t > 0`) and Corollary 3.1
at the early-stopping time `t* = 2`. -/
theorem l1CompressedSensing_trajectory_witness :
    let J : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ ((|x 0| + |x 1| : ℝ) : EReal)
    let f : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)
    let fδ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ 3 / 2)
    let xbar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let ybar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ -1)
    let y₀ : EuclideanSpace ℝ (Fin 1) := 0
    ∃ (x : ℝ → EuclideanSpace ℝ (Fin 2)) (y : ℝ → EuclideanSpace ℝ (Fin 1)),
      y 0 = y₀ ∧
      IsDualSubgradientFlowSol J sumCoordOp fδ x y ∧
      (∀ t : ℝ, 0 < t →
        (bregmanDiv J (-(ContinuousLinearMap.adjoint sumCoordOp ybar)) (tailAvg x t) xbar ≤
            1 / t + 1 + (1 / 4) * t) ∧
        (‖sumCoordOp (tailAvg x t) - f‖ ^ 2 ≤
            2 / t ^ 2 + 3 / t + 3 / 2) ∧
        (bregmanDiv J (-(ContinuousLinearMap.adjoint sumCoordOp (y t))) xbar (x t) ≤
            1 / (2 * t) + 3 / 4 + (3 / 8) * t)) ∧
      (bregmanDiv J (-(ContinuousLinearMap.adjoint sumCoordOp ybar)) (tailAvg x 2) xbar ≤ 2) ∧
      (‖sumCoordOp (tailAvg x 2) - f‖ ≤ Real.sqrt 14 / 2) ∧
      (∀ (x' : ℝ → EuclideanSpace ℝ (Fin 2)) (y' : ℝ → EuclideanSpace ℝ (Fin 1)),
        IsDualSubgradientFlowSol J sumCoordOp fδ x' y' →
          y' 0 = y₀ → ∀ t : ℝ, 0 ≤ t → y' t = y t) := by
  intro J f fδ xbar ybar y₀
  let δ : ℝ := 1 / 2
  obtain ⟨hJ, hpd, hchain⟩ := l1CompressedSensing_witness
  have hnoise : NoiseBound f fδ δ :=
    { nonneg := by norm_num [δ]
      bound := by rw [euclidean_fin1_norm]; norm_num [f, fδ, δ] }
  have hcoerc : IsJointlySublevelBounded J sumCoordOp :=
    l1_isSublevelBounded.isJointlySublevelBounded sumCoordOp
  have hy₀_ne : (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (inexactDual J sumCoordOp fδ) y₀).Nonempty :=
    ⟨fδ, mem_subdifferential_inexactDual_zero_of_nonneg (by simp [J]) fun z ↦ by
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      positivity⟩
  have hnorm_y0 : ‖y₀ - ybar‖ = 1 := by
    rw [euclidean_fin1_norm]; norm_num [y₀, ybar]
  have hy0_ne_ybar : y₀ ≠ ybar := by
    intro h
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h
    norm_num [y₀, ybar] at this
  obtain ⟨x, y, hy0, hsol, hrates, hearly, huniq⟩ :=
    dualSubgradientFlow_euclidean_rates hJ hpd hnoise hcoerc hchain hy₀_ne
  obtain ⟨he1, he2⟩ := hearly (by norm_num [δ] : (0 : ℝ) < δ) hy0_ne_ybar
  refine ⟨x, y, hy0, hsol, fun t ht ↦ ?_, ?_, ?_, huniq⟩
  · obtain ⟨r1, r2, r3⟩ := hrates t ht
    rw [hnorm_y0] at r1 r2 r3
    refine ⟨?_, ?_, ?_⟩
    · exact r1.trans_eq (by dsimp [δ]; ring)
    · exact r2.trans_eq (by dsimp [δ]; ring)
    · exact r3.trans_eq (by dsimp [δ]; ring)
  · rw [hnorm_y0] at he1
    have h2 : (1 : ℝ) / δ = 2 := by norm_num [δ]
    rw [h2] at he1
    exact he1.trans_eq (by norm_num [δ])
  · rw [hnorm_y0] at he2
    have h2 : (1 : ℝ) / δ = 2 := by norm_num [δ]
    rw [h2] at he2
    exact he2.trans_eq (by dsimp [δ]; ring)

/-- **Concrete non-smooth `\ell_1` Tikhonov path witness**: for the same compressed-sensing
problem (`J(x) = |x₀| + |x₁|`, `A(x) = x₀ + x₁`, `f = 1`, `f^δ = 3/2`, `δ = 1/2`), produces an
explicit Tikhonov pair `(u, v)` at the optimal parameter `s* = ‖ybar‖ / δ = 2` achieving
`D^{-A* ybar}(u, xbar) + D^{-2 A* v}(xbar, u) ≤ 1/2` and `‖A u - f‖ ≤ 1`. -/
theorem l1CompressedSensing_tikhonov_witness :
    let J : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ ((|x 0| + |x 1| : ℝ) : EReal)
    let f : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)
    let fδ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ 3 / 2)
    let xbar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let ybar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ -1)
    ∃ (u : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 1)),
      IsTikhonovPath J sumCoordOp fδ 2 u v ∧
      (bregmanDiv J (-(ContinuousLinearMap.adjoint sumCoordOp ybar)) u xbar +
          bregmanDiv J (-((2 : ℝ) • ContinuousLinearMap.adjoint sumCoordOp v)) xbar u ≤ 1 / 2) ∧
      (‖sumCoordOp u - f‖ ≤ 1) := by
  intro J f fδ xbar ybar
  obtain ⟨hJ, hpd, _⟩ := l1CompressedSensing_witness
  have hnoise : NoiseBound f fδ (1 / 2) :=
    { nonneg := by norm_num
      bound := by rw [euclidean_fin1_norm]; norm_num [f, fδ] }
  have hcoerc : IsJointlySublevelBounded J sumCoordOp :=
    l1_isSublevelBounded.isJointlySublevelBounded sumCoordOp
  have hybar_ne : ybar ≠ 0 := by
    intro h
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h
    norm_num [ybar] at this
  have hnorm_ybar : ‖ybar‖ = 1 := by
    rw [euclidean_fin1_norm]; norm_num [ybar]
  obtain ⟨u, v, htikh, hb, hres⟩ := tikhonov_optimal_parameter_unconditional
    hJ hpd hnoise hcoerc (by norm_num : (0 : ℝ) < 1 / 2) hybar_ne
  rw [hnorm_ybar] at htikh hb
  have h2 : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
  rw [h2] at htikh hb
  exact ⟨u, v, htikh, hb.trans_eq (by norm_num), hres.trans_eq (by norm_num)⟩

/-- Helper: `z ↦ ‖z‖^2 / 2` is `1`-strongly convex on any real inner product space. -/
private lemma strongConvexOn_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    StrongConvexOn (univ : Set E) 1 (fun z ↦ ‖z‖ ^ 2 / 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hnorm : ‖a • x + b • y‖ ^ 2 =
      a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
    have ha2 : a ^ 2 = a - a * b := by nlinarith
    have hb2 : b ^ 2 = b - a * b := by nlinarith
    nlinarith
  linarith

/-- Helper: the Fenchel conjugate of `J(x) = ‖x‖^2 / 2` is `J` itself. -/
private lemma fenchelConjugate_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : E) :
    TauCeti.fenchelConjugate (innerₗ E) (fun x : E ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) u =
      ((‖u‖ ^ 2 / 2 : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le (innerₗ E) fun x ↦ ?_
    rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hsq : 0 ≤ ‖x - u‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at hsq
    linarith
  · have h := TauCeti.sub_le_fenchelConjugate (innerₗ E)
      (fun x : E ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) u u
    rw [innerₗ_apply_apply, real_inner_self_eq_norm_sq, ← EReal.coe_sub] at h
    have hval : ‖u‖ ^ 2 - ‖u‖ ^ 2 / 2 = ‖u‖ ^ 2 / 2 := by ring
    rwa [hval] at h

/-- Helper: for `J(x) = ‖x‖^2 / 2`, `v ∈ ∂J(x)` iff `v = x`. -/
private lemma mem_subdifferential_half_norm_sq_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x v : E) :
    v ∈ TauCeti.subdifferential (innerₗ E) (fun z : E ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)) x ↔
      v = x := by
  rw [TauCeti.mem_subdifferential_iff]
  constructor
  · rintro ⟨_, _, hall⟩
    have h := hall (x + (v - x))
    simp only [add_sub_cancel_left, innerₗ_apply_apply, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at h
    have hexp : ‖x + (v - x)‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, v - x⟫_ℝ + ‖v - x‖ ^ 2 :=
      norm_add_sq_real x (v - x)
    have hsub : ⟪v - x, v⟫_ℝ - ⟪x, v - x⟫_ℝ = ‖v - x‖ ^ 2 := by
      rw [real_inner_comm (v - x) x, ← inner_sub_right, real_inner_self_eq_norm_sq]
    have hzero : ‖v - x‖ ^ 2 ≤ 0 := by linarith
    have hnorm0 : ‖v - x‖ = 0 := by nlinarith [norm_nonneg (v - x)]
    exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
  · rintro rfl
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ ?_⟩
    rw [innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hsq : 0 ≤ ‖z - v‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at hsq
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    linarith

/-- Helper: `HasDualChainRule` holds for `J(x) = ‖x‖^2 / 2` and any bounded linear operator `A`. -/
private lemma hasDualChainRule_half_norm_sq
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℝ] H₂) :
    HasDualChainRule (fun x : H₁ ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) A := by
  intro y
  have hcomp : (fun z : H₂ ↦ TauCeti.fenchelConjugate (innerₗ H₁)
      (fun x : H₁ ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) (-(ContinuousLinearMap.adjoint A z))) =
      fun z : H₂ ↦ ((‖ContinuousLinearMap.adjoint A z‖ ^ 2 / 2 : ℝ) : EReal) := by
    ext z
    rw [fenchelConjugate_half_norm_sq, norm_neg]
  rw [hcomp]
  ext v
  simp only [mem_image]
  have hiff_rhs : (∃ x, x ∈ TauCeti.subdifferential (innerₗ H₁)
      (TauCeti.fenchelConjugate (innerₗ H₁) (fun x : H₁ ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)))
      (-(ContinuousLinearMap.adjoint A y)) ∧ -(A x) = v) ↔
      v = A (ContinuousLinearMap.adjoint A y) := by
    have hJs : TauCeti.fenchelConjugate (innerₗ H₁) (fun x : H₁ ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) =
        fun u : H₁ ↦ ((‖u‖ ^ 2 / 2 : ℝ) : EReal) := by
      ext u; exact fenchelConjugate_half_norm_sq u
    rw [hJs]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_subdifferential_half_norm_sq_iff] at hx
      rw [hx, map_neg, neg_neg]
    · rintro rfl
      refine ⟨-(ContinuousLinearMap.adjoint A y), ?_, by rw [map_neg, neg_neg]⟩
      rw [mem_subdifferential_half_norm_sq_iff]
  rw [hiff_rhs, TauCeti.mem_subdifferential_iff]
  constructor
  · rintro ⟨_, _, hall⟩
    set d : H₂ := v - A (ContinuousLinearMap.adjoint A y)
    have hstep : ∀ t : ℝ, 0 < t → ‖d‖ ^ 2 ≤ (t / 2) * ‖ContinuousLinearMap.adjoint A d‖ ^ 2 := by
      intro t ht
      have hz := hall (y + t • d)
      simp only [add_sub_cancel_left, innerₗ_apply_apply, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hz
      have hnorm : ‖ContinuousLinearMap.adjoint A (y + t • d)‖ ^ 2 =
          ‖ContinuousLinearMap.adjoint A y‖ ^ 2 +
            2 * t * ⟪A (ContinuousLinearMap.adjoint A y), d⟫_ℝ +
            t ^ 2 * ‖ContinuousLinearMap.adjoint A d‖ ^ 2 := by
        rw [map_add, map_smul, norm_add_sq_real, real_inner_smul_right,
          ContinuousLinearMap.adjoint_inner_right, norm_smul, Real.norm_of_nonneg ht.le]
        ring
      have hinner : ⟪t • d, v⟫_ℝ - t * ⟪A (ContinuousLinearMap.adjoint A y), d⟫_ℝ =
          t * ‖d‖ ^ 2 := by
        rw [real_inner_smul_left, real_inner_comm d (A (ContinuousLinearMap.adjoint A y)),
          ← mul_sub, ← inner_sub_right, real_inner_self_eq_norm_sq]
      have hmul : t * ‖d‖ ^ 2 ≤ t * ((t / 2) * ‖ContinuousLinearMap.adjoint A d‖ ^ 2) := by
        linarith
      exact le_of_mul_le_mul_left hmul ht
    have hlim : Tendsto (fun t : ℝ ↦ (t / 2) * ‖ContinuousLinearMap.adjoint A d‖ ^ 2)
        (𝓝[>] 0) (𝓝 ((0 / 2) * ‖ContinuousLinearMap.adjoint A d‖ ^ 2)) :=
      (by fun_prop : Continuous _).continuousWithinAt
    have hle : ‖d‖ ^ 2 ≤ 0 := by
      have := ge_of_tendsto hlim (mem_of_superset self_mem_nhdsWithin hstep)
      linarith
    have hnorm0 : ‖d‖ = 0 := by nlinarith [norm_nonneg d]
    exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
  · rintro rfl
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ ?_⟩
    rw [innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hsq : 0 ≤ ‖ContinuousLinearMap.adjoint A (z - y)‖ ^ 2 := sq_nonneg _
    have hnorm : ‖ContinuousLinearMap.adjoint A z‖ ^ 2 =
        ‖ContinuousLinearMap.adjoint A y‖ ^ 2 +
          2 * ⟪z - y, A (ContinuousLinearMap.adjoint A y)⟫_ℝ +
          ‖ContinuousLinearMap.adjoint A (z - y)‖ ^ 2 := by
      have hsplit : ContinuousLinearMap.adjoint A z =
          ContinuousLinearMap.adjoint A y + ContinuousLinearMap.adjoint A (z - y) := by
        rw [map_sub]; abel
      rw [hsplit, norm_add_sq_real, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    linarith

/-- **Concrete strongly convex trajectory witness**: on `ℝ² → ℝ¹` with the `1`-strongly convex
quadratic regularizer `J(x) = ‖x‖^2 / 2`, measurement operator `A(x) = x₀ + x₁`, exact datum
`f = 1`, noisy datum `f^δ = 3/2`, noise level `δ = 1/2`, primal–dual solution
`xbar = (1/2, 1/2)`, `ybar = -1/2`, and initial datum `y₀ = 0`, unconditionally instantiates
`dualSubgradientFlow_strongConvex_rates` to produce a coupled trajectory `(x, y)` satisfying
both the `O(1/t + δ + δ^2 t)` primal-distance bound and the early-stopping bound at `t* = 1`. -/
theorem quadratic_strongConvex_trajectory_witness :
    let J : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)
    let f : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)
    let fδ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ 3 / 2)
    let xbar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let ybar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ -1 / 2)
    let y₀ : EuclideanSpace ℝ (Fin 1) := 0
    IsPrimalDualSol J sumCoordOp f xbar ybar ∧
    ∃ (x : ℝ → EuclideanSpace ℝ (Fin 2)) (y : ℝ → EuclideanSpace ℝ (Fin 1)),
      y 0 = y₀ ∧
      IsDualSubgradientFlowSol J sumCoordOp fδ x y ∧
      (∀ t : ℝ, 0 < t →
        (1 / 2) * ‖tailAvg x t - xbar‖ ^ 2 ≤
          (1 / 4) / t + 1 / 2 + (1 / 4) * t) ∧
      ((1 / 2) * ‖tailAvg x 1 - xbar‖ ^ 2 ≤ 1) ∧
      (∀ (x' : ℝ → EuclideanSpace ℝ (Fin 2)) (y' : ℝ → EuclideanSpace ℝ (Fin 1)),
        IsDualSubgradientFlowSol J sumCoordOp fδ x' y' →
          y' 0 = y₀ → ∀ t : ℝ, 0 ≤ t → y' t = y t) := by
  intro J f fδ xbar ybar y₀
  have hsc : StrongConvexOn (univ : Set (EuclideanSpace ℝ (Fin 2))) 1 (fun z ↦ (J z).toReal) := by
    simpa only [J, EReal.toReal_coe] using
      (strongConvexOn_half_norm_sq (E := EuclideanSpace ℝ (Fin 2)))
  have hJ : IsProperConvexLsc J :=
    { proper := (TauCeti.isProper_def J).2 ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩
      convex_epigraph := by
        have hconv : ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2 / 2) :=
          hsc.convexOn (fun _ ↦ by positivity)
        have hepi := hconv.convex_epigraph
        simp only [mem_univ, true_and] at hepi
        have hset : {p : EuclideanSpace ℝ (Fin 2) × ℝ | J p.1 ≤ (p.2 : EReal)} =
            {p : EuclideanSpace ℝ (Fin 2) × ℝ | ‖p.1‖ ^ 2 / 2 ≤ p.2} := by
          ext ⟨x, r⟩
          simp only [J, mem_ofPred_eq, EReal.coe_le_coe_iff]
        rwa [hset]
      lowerSemicontinuous :=
        (EReal.continuous_coe_iff.mpr (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
          ‖x‖ ^ 2 / 2)).lowerSemicontinuous }
  have hadj : ∀ (y : EuclideanSpace ℝ (Fin 1)) (i : Fin 2),
      ContinuousLinearMap.adjoint sumCoordOp y i = y 0 := by
    intro y i
    have hinner := ContinuousLinearMap.adjoint_inner_left sumCoordOp
      (WithLp.toLp 2 (Pi.single i (1 : ℝ))) y
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one,
      Fin.sum_univ_two, Pi.single_apply, sumCoordOp_apply] at hinner
    fin_cases i <;> simp at hinner ⊢ <;> linarith
  have hpd : IsPrimalDualSol J sumCoordOp f xbar ybar :=
    { subgrad := by
        rw [mem_subdifferential_half_norm_sq_iff]
        ext i
        change -(ContinuousLinearMap.adjoint sumCoordOp ybar i) = xbar i
        rw [hadj]
        fin_cases i <;> norm_num [xbar, ybar]
      feasible := by
        ext i
        fin_cases i
        simp [sumCoordOp_apply, f, xbar]
        norm_num }
  have hnoise : NoiseBound f fδ (1 / 2) :=
    { nonneg := by norm_num
      bound := by rw [euclidean_fin1_norm]; norm_num [f, fδ] }
  have hchain : HasDualChainRule J sumCoordOp := hasDualChainRule_half_norm_sq sumCoordOp
  have hy₀_ne : (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (inexactDual J sumCoordOp fδ) y₀).Nonempty :=
    ⟨fδ, mem_subdifferential_inexactDual_zero_of_nonneg (by simp [J]) fun z ↦ by
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      positivity⟩
  have hnorm_y0 : ‖y₀ - ybar‖ = 1 / 2 := by
    rw [euclidean_fin1_norm]; norm_num [y₀, ybar]
  have hy0_ne_ybar : y₀ ≠ ybar := by
    intro h
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h
    norm_num [y₀, ybar] at this
  obtain ⟨x, y, hy0, hsol, hrates, hearly, huniq⟩ :=
    dualSubgradientFlow_strongConvex_rates hJ one_pos hsc (fun _ ↦ EReal.coe_ne_top _)
      hpd hnoise hchain hy₀_ne
  refine ⟨hpd, x, y, hy0, hsol, fun t ht ↦ ?_, ?_, huniq⟩
  · have h := hrates t ht
    rw [hnorm_y0] at h
    exact h.trans_eq (by ring)
  · have h := hearly (by norm_num : (0 : ℝ) < 1 / 2) hy0_ne_ybar
    rw [hnorm_y0] at h
    have h1 : (1 / 2 : ℝ) / (1 / 2 : ℝ) = 1 := by norm_num
    rw [h1] at h
    exact h.trans_eq (by norm_num)

end ConcreteWitnesses

end Papers.arxiv_2305_06682
