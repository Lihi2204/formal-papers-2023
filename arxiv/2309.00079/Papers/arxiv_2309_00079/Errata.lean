module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias D. Cattaneo, Jason M. Klusowski,
   Boris Shigida, "On the Implicit Bias of Adam", arXiv:2309.00079 (v4),
   https://arxiv.org/abs/2309.00079. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00079.FullBatchBias
public import Papers.arxiv_2309_00079.GlobalError
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Formalization Notes and Source Repair Counterexamples

This module formalizes concrete counterexamples for three minor discrepancies in *On the Implicit
Bias of Adam* (`arXiv:2309.00079v4`, `main.tex`) by Matias D. Cattaneo, Jason M. Klusowski, and
Boris Shigida, all proved under standard Lean axioms (plus a retained v1 sign-convention check):

1. `erratum_constC16_bound_false`: The constant $C_{16}$ as literally printed in Lemma F.3
   (`lem:first-derivatives`, `main.tex`) omits the factor $R^2$ in the second denominator,
   causing the derivative bound to fail on a smooth full-batch 1D loss satisfying all hypotheses
   of Assumption B.2 and the piecewise modified ODE.
2. `erratum_sq_diff_ineq_false`: The algebraic inequality printed in Lemma G.4
   (`cor:grad-e-squared-to-the-nth-point`, `main.tex`) omits the quadratic term $K^2 h^2$ on the
   right-hand side.
3. `erratum_discrete_grid_r_lower_insufficient`: Requiring the denominator lower bound
   $R_j^{(n)}(\tilde{\theta}(t_n)) \ge R$ only at the discrete grid points $t_n = n h$ (as written
   in Assumptions B.2 and D.2, `main.tex`) still allows $R_j^{(0)}(\tilde{\theta}(t^*)) = 0$ at an
   interior time $t^* \in [h, 2 h]$ along a genuine piecewise modified ODE trajectory, producing a
   singularity in $(R_j^{(0)}(\tilde{\theta}(t)))^{-1}$ and motivating the continuous-interval
   lower bound used in `RMSPropOutsideAssumptions.r_lower`.
4. `erratum_heavyBall_missing_minus_sign` (historical v1 / sign-convention check): In
   `arXiv:2309.00079v4`, Eq. (1) (`eq:heavy-ball-regularization`, `main.tex`) already includes both
   leading minus signs; this lemma is retained as a sign-convention check comparing the
   positive-sign expression against the descending `heavyBallODEVec`.

## Main declarations

* `Papers.«arxiv-2309.00079».paperConstC16`: Literal printed formula for $C_{16}$ from Lemma F.3.
* `Papers.«arxiv-2309.00079».erratum_constC16_bound_false`: Counterexample to the literal
  $C_{16}$ derivative bound in Lemma F.3 (`main.tex`).
* `Papers.«arxiv-2309.00079».erratum_sq_diff_ineq_false`: Counterexample to the algebraic
  inequality in Lemma G.4 (`main.tex`).
* `Papers.«arxiv-2309.00079».erratum_discrete_grid_r_lower_insufficient`: Counterexample showing
  that discrete-grid denominator lower bounds (Assumptions B.2 and D.2, `main.tex`) do not
  prevent interior vanishing of $R_j^{(0)}(\tilde{\theta}(t))$.
* `Papers.«arxiv-2309.00079».erratum_heavyBall_missing_minus_sign`: Retained sign-convention check
  distinguishing the positive-sign heavy-ball expression from `heavyBallODEVec` (Eq. (1) in
  `arXiv:2309.00079v4` already uses the descending sign).

## Source correspondence

* `main.tex`, Section 1, Eq. (1) (`eq:heavy-ball-regularization`)
* `main.tex`, Appendices B & D, Assumptions B.2 & D.2 (`ass:bounds`, `ass:adam-bounds`)
* `main.tex`, Appendix F, Lemma F.3 (`lem:first-derivatives`, $C_{16}$)
* `main.tex`, Appendix G, Lemma G.4 (`cor:grad-e-squared-to-the-nth-point`)
-/

public section

namespace Papers.arxiv_2309_00079

open Set
open scoped BigOperators NNReal

/-! ### Private 1D Calculus and Lipschitz Helpers -/

private lemma fin1_eq_zero (i : Fin 1) : i = 0 := Subsingleton.elim i 0

private lemma coordDeriv_comp_proj1 {g : ℝ → ℝ} {g' : ℝ} {θ : ParamSpace 1}
    (hg : HasDerivAt g g' (θ.ofLp 0)) :
    coordDeriv (fun x : ParamSpace 1 ↦ g (x.ofLp 0)) 0 θ = g' := by
  have hfd := hg.comp_hasFDerivAt θ (EuclideanSpace.proj 0 : ParamSpace 1 →L[ℝ] ℝ).hasFDerivAt
  rw [coordDeriv_def,
    show (fun x : ParamSpace 1 ↦ g (x.ofLp 0)) = g ∘ EuclideanSpace.proj 0 from rfl, hfd.fderiv]
  simp only [smul_apply, smul_eq_mul]
  change g' * (basisVec (0 : Fin 1)).ofLp 0 = g'
  rw [basisVec_ofLp_self, mul_one]

private lemma norm_paramSpace1_eq (θ : ParamSpace 1) : ‖θ‖ = |θ.ofLp 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]

private lemma hasBoundedFourDerivatives_1d {E : ℕ → ParamSpace 1 → ℝ}
    {f f' f'' f''' f'''' : ℕ → ℝ → ℝ} {M₁ M₂ M₃ M₄ : ℝ}
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hM₃ : 0 < M₃) (hM₄ : 0 < M₄)
    (hE : ∀ k θ, E k θ = f k (θ.ofLp 0))
    (hcd : ∀ k, ContDiff ℝ (4 : ℕ) (f k))
    (hd : ∀ k x, HasDerivAt (f k) (f' k x) x ∧ HasDerivAt (f' k) (f'' k x) x ∧
      HasDerivAt (f'' k) (f''' k x) x ∧ HasDerivAt (f''' k) (f'''' k x) x)
    (hb : ∀ k x, |f' k x| ≤ M₁ ∧ |f'' k x| ≤ M₂ ∧ |f''' k x| ≤ M₃ ∧ |f'''' k x| ≤ M₄) :
    HasBoundedFourDerivatives E M₁ M₂ M₃ M₄ ∧
      (∀ k θ, partial1 (E k) 0 θ = f' k (θ.ofLp 0)) ∧
      (∀ k θ, partial2 (E k) 0 0 θ = f'' k (θ.ofLp 0)) := by
  have hcdE : ∀ k, ContDiff ℝ (4 : ℕ) (E k) := fun k ↦ by
    rw [show E k = fun θ ↦ f k (θ.ofLp 0) from funext (hE k)]
    exact (hcd k).comp ((EuclideanSpace.proj 0 : ParamSpace 1 →L[ℝ] ℝ).contDiff.of_le le_top)
  have hp1 : ∀ k θ, partial1 (E k) 0 θ = f' k (θ.ofLp 0) := fun k θ ↦ by
    rw [partial1_def, show E k = fun x ↦ f k (x.ofLp 0) from funext (hE k)]
    exact coordDeriv_comp_proj1 (hd k (θ.ofLp 0)).1
  have hp2 : ∀ k θ, partial2 (E k) 0 0 θ = f'' k (θ.ofLp 0) := fun k θ ↦ by
    rw [partial2_def, show partial1 (E k) 0 = fun x ↦ f' k (x.ofLp 0) from funext (hp1 k)]
    exact coordDeriv_comp_proj1 (hd k (θ.ofLp 0)).2.1
  have hp3 : ∀ k θ, partial3 (E k) 0 0 0 θ = f''' k (θ.ofLp 0) := fun k θ ↦ by
    rw [partial3_def, show partial2 (E k) 0 0 = fun x ↦ f'' k (x.ofLp 0) from funext (hp2 k)]
    exact coordDeriv_comp_proj1 (hd k (θ.ofLp 0)).2.2.1
  have hp4 : ∀ k θ, partial4 (E k) 0 0 0 0 θ = f'''' k (θ.ofLp 0) := fun k θ ↦ by
    rw [partial4_def, show partial3 (E k) 0 0 0 = fun x ↦ f''' k (x.ofLp 0) from funext (hp3 k)]
    exact coordDeriv_comp_proj1 (hd k (θ.ofLp 0)).2.2.2
  refine ⟨⟨hM₁, hM₂, hM₃, hM₄, hcdE, ?_, ?_, ?_, ?_⟩, hp1, hp2⟩
  · intro k i θ; rw [fin1_eq_zero i, hp1]; exact (hb k (θ.ofLp 0)).1
  · intro k i j θ; rw [fin1_eq_zero i, fin1_eq_zero j, hp2]; exact (hb k (θ.ofLp 0)).2.1
  · intro k i j s θ
    rw [fin1_eq_zero i, fin1_eq_zero j, fin1_eq_zero s, hp3]; exact (hb k (θ.ofLp 0)).2.2.1
  · intro k i j s r θ
    rw [fin1_eq_zero i, fin1_eq_zero j, fin1_eq_zero s, fin1_eq_zero r, hp4]
    exact (hb k (θ.ofLp 0)).2.2.2

private lemma rawExpAvg_half_ge {c : ℝ} (hc : 0 ≤ c) (n : ℕ) {a : ℕ → ℝ}
    (ha : ∀ k ≤ n, c ≤ a k) : (1 / 2 : ℝ) * c ≤ rawExpAvg (1 / 2) n a := by
  have h1 : (1 - (1 / 2 : ℝ) ^ (n + 1)) * c ≤ rawExpAvg (1 / 2) n a := by
    rw [← rawExpAvg_const (1 / 2) n c, ← genAvg_false, ← genAvg_false,
      genAvg_eq_sum, genAvg_eq_sum]
    exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
      (ha k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      (avgWeight_nonneg (norm := false) ⟨by norm_num, by norm_num⟩ n k)
  have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) := pow_succ (1 / 2 : ℝ) n
      _ ≤ 1 * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
      _ = 1 / 2 := one_mul _
  nlinarith

/-! ### 1. Sign-Convention Check for the Heavy-Ball Modified ODE (Eq. (1), `main.tex`) -/

/-- Sign-convention check (retained from v1) showing that the positive-sign heavy-ball expression
disagrees with the descending heavy-ball ODE vector field `heavyBallODEVec` (matching Eq. (1)
`eq:heavy-ball-regularization` and Example 2.1 in `arXiv:2309.00079v4`) on
$E(\theta) = \frac{1}{2} \theta_0^2$ at $\theta_0 = 1$, $\beta = 0$, $h = 1$: the positive-sign
expression evaluates to $3/2 > 0$ whereas `heavyBallODEVec` evaluates to $-3/2 < 0$. -/
theorem erratum_heavyBall_missing_minus_sign :
    let E : ParamSpace 1 → ℝ := fun θ ↦ (1 / 2 : ℝ) * (θ.ofLp 0) ^ 2
    let θ : ParamSpace 1 := WithLp.toLp 2 ![(1 : ℝ)]
    ContDiff ℝ (4 : ℕ) E ∧
      (1 / (1 - (0 : ℝ))) * partial1 E 0 θ +
          ((1 : ℝ) * (1 + 0) / (4 * (1 - 0) ^ 3)) *
            coordDeriv (fun x ↦ ‖gradVec E x‖ ^ 2) 0 θ = 3 / 2 ∧
      (heavyBallODEVec E 0 1 θ).ofLp 0 = -(3 / 2) ∧
      (1 / (1 - (0 : ℝ))) * partial1 E 0 θ +
          ((1 : ℝ) * (1 + 0) / (4 * (1 - 0) ^ 3)) *
            coordDeriv (fun x ↦ ‖gradVec E x‖ ^ 2) 0 θ ≠
        (heavyBallODEVec E 0 1 θ).ofLp 0 := by
  intro E θ
  have hE_cd : ContDiff ℝ (4 : ℕ) E := by
    have hproj : ContDiff ℝ (4 : ℕ) (fun x : ParamSpace 1 ↦ x.ofLp 0) :=
      (EuclideanSpace.proj 0 : ParamSpace 1 →L[ℝ] ℝ).contDiff.of_le le_top
    exact contDiff_const.mul (hproj.pow 2)
  have hp1 : ∀ x : ParamSpace 1, partial1 E 0 x = x.ofLp 0 := fun x ↦ by
    rw [partial1_def]
    have hg : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2) (x.ofLp 0) (x.ofLp 0) := by
      simpa [mul_assoc] using (((hasDerivAt_id (x.ofLp 0)).pow 2).const_mul (1 / 2 : ℝ))
    exact coordDeriv_comp_proj1 hg
  have hp2 : ∀ x : ParamSpace 1, partial2 E 0 0 x = 1 := fun x ↦ by
    rw [partial2_def, show partial1 E 0 = fun u : ParamSpace 1 ↦ u.ofLp 0 from funext hp1]
    exact coordDeriv_comp_proj1 (hasDerivAt_id (x.ofLp 0))
  have hθ0 : θ.ofLp 0 = 1 := rfl
  have hgrad : coordDeriv (fun x ↦ ‖gradVec E x‖ ^ 2) 0 θ = 2 := by
    rw [← normSqGradDeriv_eq_coordDeriv hE_cd 0 θ, normSqGradDeriv_def, Fin.sum_univ_one,
      hp2 θ, hp1 θ, hθ0]
    norm_num
  have hlit : (1 / (1 - (0 : ℝ))) * partial1 E 0 θ +
      ((1 : ℝ) * (1 + 0) / (4 * (1 - 0) ^ 3)) *
        coordDeriv (fun x ↦ ‖gradVec E x‖ ^ 2) 0 θ = 3 / 2 := by
    rw [hp1 θ, hθ0, hgrad]; norm_num
  have hhb : (heavyBallODEVec E 0 1 θ).ofLp 0 = -(3 / 2) := by
    rw [heavyBallODEVec_ofLp_apply, hp1 θ, hθ0, normSqGradDeriv_def, Fin.sum_univ_one,
      hp2 θ, hp1 θ, hθ0]
    norm_num
  refine ⟨hE_cd, hlit, hhb, ?_⟩
  rw [hlit, hhb]; norm_num

/-! ### 2. Missing $R^2$ Factor in $C_{16}$ (Appendix F, Lemma F.3, `main.tex`) -/

/-- Literal formula for the bounding constant $C_{16}$ as printed in Lemma F.3
(`lem:first-derivatives`, `main.tex`), omitting the factor $R^2$ from the second denominator. -/
noncomputable def paperConstC16 (p : ℕ) (M₁ M₂ R ε D₁ : ℝ) : ℝ :=
  2 * constC11 p M₁ M₂ R D₁ / (R * (R + ε) ^ 3) + constC11 p M₁ M₂ R D₁ / (R + ε) ^ 4

/-- Definitional unfolding of `paperConstC16`. -/
lemma paperConstC16_def (p : ℕ) (M₁ M₂ R ε D₁ : ℝ) :
    paperConstC16 p M₁ M₂ R ε D₁ =
      2 * constC11 p M₁ M₂ R D₁ / (R * (R + ε) ^ 3) +
        constC11 p M₁ M₂ R D₁ / (R + ε) ^ 4 := by rfl

/-- Counterexample showing that the derivative bound
$\left|\frac{\mathrm{d}}{\mathrm{d}t}\!\left((R_j^{(n)}(\tilde{\theta}(t)) + \varepsilon)^{-2}
(R_j^{(n)}(\tilde{\theta}(t)))^{-1}\right)\right| \le C_{16}^{\mathrm{paper}}$ asserted in
Lemma F.3 (`lem:first-derivatives`, `main.tex`) fails on a smooth 1D full-batch loss satisfying
all RMSProp-outside regularity hypotheses (`RMSPropOutsideAssumptions`) and the piecewise
modified ODE (`IsRMSPropOutsideODESolution`). -/
theorem erratum_constC16_bound_false :
    let E : ℕ → ParamSpace 1 → ℝ := fun _ θ ↦ 2 * θ.ofLp 0 + (1 / 2 : ℝ) * Real.sin (θ.ofLp 0)
    let θ₀ : ParamSpace 1 := WithLp.toLp 2 ![Real.pi / 2]
    HasBoundedFourDerivatives E (5 / 2) (1 / 2) (1 / 2) (1 / 2) ∧
      ∃ θ_tilde : ℝ → ParamSpace 1,
        IsRMSPropOutsideODESolution E (1 / 2) 100 (1 / 1000) θ₀ θ_tilde ∧
        RMSPropOutsideAssumptions E (1 / 2) 100 1 (1 / 1000)
          (5 / 2) (1 / 2) (1 / 2) (1 / 2) 1 θ_tilde ∧
        ∃ d : ℝ,
          HasDerivWithinAt
            (fun τ ↦ ((rmspropOutsideR E (1 / 2) 0 0 (θ_tilde τ) + 100) ^ 2 *
              rmspropOutsideR E (1 / 2) 0 0 (θ_tilde τ))⁻¹)
            d (Icc 0 (1 / 1000)) 0 ∧
          paperConstC16 1 (5 / 2) (1 / 2) 1 100
            (constD1 1 (5 / 2) (1 / 2) 1 100 (1 / 2) 1) < |d| := by
  intro E θ₀
  obtain ⟨hSmooth, hp1, hp2⟩ := hasBoundedFourDerivatives_1d (E := E)
    (M₁ := 5 / 2) (M₂ := 1 / 2) (M₃ := 1 / 2) (M₄ := 1 / 2)
    (f := fun _ x ↦ 2 * x + (1 / 2 : ℝ) * Real.sin x)
    (f' := fun _ x ↦ 2 + (1 / 2 : ℝ) * Real.cos x)
    (f'' := fun _ x ↦ -(1 / 2 : ℝ) * Real.sin x)
    (f''' := fun _ x ↦ -(1 / 2 : ℝ) * Real.cos x)
    (f'''' := fun _ x ↦ (1 / 2 : ℝ) * Real.sin x)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ ↦ rfl)
    (fun _ ↦ (contDiff_const.mul contDiff_id).add
      (contDiff_const.mul (Real.contDiff_sin.of_le le_top)))
    (fun _ x ↦ ⟨by
        simpa using ((hasDerivAt_id x).const_mul 2).fun_add
          ((Real.hasDerivAt_sin x).const_mul (1 / 2 : ℝ)), by
        have h := (hasDerivAt_const x (2 : ℝ)).fun_add
          ((Real.hasDerivAt_cos x).const_mul (1 / 2 : ℝ))
        convert h using 1; ring, by
        convert (Real.hasDerivAt_sin x).const_mul (-(1 / 2 : ℝ)) using 1, by
        convert (Real.hasDerivAt_cos x).const_mul (-(1 / 2 : ℝ)) using 1; ring⟩)
    (fun _ x ↦ by
      have hs := Real.abs_sin_le_one x
      have hc := Real.abs_cos_le_one x
      refine ⟨?_, ?_, ?_, ?_⟩
      · have htri := abs_add_le (2 : ℝ) ((1 / 2 : ℝ) * Real.cos x)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
        linarith
      · rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
      · rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith)
  have hp1_ge : ∀ k θ, (3 / 2 : ℝ) ≤ partial1 (E k) 0 θ := fun k θ ↦ by
    rw [hp1 k θ]
    linarith [(abs_le.mp (Real.abs_cos_le_one (θ.ofLp 0))).1]
  have hr_global : ∀ n (j : Fin 1) θ, (1 : ℝ) ≤ rmspropOutsideR E (1 / 2) n j θ := fun n j θ ↦ by
    rw [fin1_eq_zero j, rmspropOutsideR_def]
    have hsq : ∀ k ≤ n, (9 / 4 : ℝ) ≤ (partial1 (E k) 0 θ) ^ 2 := fun k _ ↦ by
      nlinarith [hp1_ge k θ]
    have havg := rawExpAvg_half_ge (by norm_num : (0 : ℝ) ≤ 9 / 4) n hsq
    exact Real.le_sqrt_of_sq_le (by linarith)
  obtain ⟨θ_tilde, hODE⟩ := exists_isRMSPropOutsideODESolution (ε := 100) (h := 1 / 1000) hSmooth
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) hr_global θ₀
  have hAss : RMSPropOutsideAssumptions E (1 / 2) 100 1 (1 / 1000)
      (5 / 2) (1 / 2) (1 / 2) (1 / 2) 1 θ_tilde :=
    ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩,
      by norm_num, hSmooth, fun l _ j t _ ↦ hr_global l j (θ_tilde t), fun n _ j ↦ by
      rw [fin1_eq_zero j]
      have hsq : ∀ k ≤ n, (9 / 4 : ℝ) ≤ (partial1 (E k) 0 (θ_tilde ((k : ℝ) * (1 / 1000)))) ^ 2 :=
        fun k _ ↦ by nlinarith [hp1_ge k (θ_tilde ((k : ℝ) * (1 / 1000)))]
      linarith [rawExpAvg_half_ge (by norm_num : (0 : ℝ) ≤ 9 / 4) n hsq]⟩
  -- Explicit formula for R_0^{(0)}(θ) = √(1/2) * (2 + (1/2) cos(θ_0))
  set c : ℝ := Real.sqrt (1 / 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  have hc_sq : c ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hc_lo : (7 / 10 : ℝ) < c := by nlinarith [hc_pos, hc_sq]
  have hc_hi : c < 3 / 4 := by nlinarith [hc_pos, hc_sq]
  have hR0_eq : ∀ θ : ParamSpace 1,
      rmspropOutsideR E (1 / 2) 0 0 θ = c * (2 + (1 / 2 : ℝ) * Real.cos (θ.ofLp 0)) := fun θ ↦ by
    rw [rmspropOutsideR_def, rawExpAvg_zero, hp1 0 θ,
      show (1 - (1 / 2 : ℝ)) * (2 + (1 / 2 : ℝ) * Real.cos (θ.ofLp 0)) ^ 2 =
        (1 / 2 : ℝ) * (2 + (1 / 2 : ℝ) * Real.cos (θ.ofLp 0)) ^ 2 by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith [hp1_ge 0 θ, hp1 0 θ])]
  -- Step-0 ODE velocity at t = 0
  have hode0 : HasDerivWithinAt θ_tilde (rmspropOutsideODEVec E (1 / 2) 100 (1 / 1000) 0 θ₀)
      (Icc 0 (1 / 1000)) 0 := by
    have h0 := hODE.step_ode 0 0 ⟨by norm_num, by norm_num⟩
    simpa [hODE.init] using h0
  set v : ℝ := (rmspropOutsideODEVec E (1 / 2) 100 (1 / 1000) 0 θ₀).ofLp 0
  have hcoord_d : HasDerivWithinAt (fun τ ↦ (θ_tilde τ).ofLp 0) v (Icc 0 (1 / 1000)) 0 :=
    (EuclideanSpace.proj 0 : ParamSpace 1 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 hode0
  have hθ0_val : (θ_tilde 0).ofLp 0 = Real.pi / 2 := by rw [hODE.init]; rfl
  -- Bound the velocity v < -1/52 at t = 0
  have hv_lt : v < -(1 / 52 : ℝ) := by
    have hP0 : rmspropOutsideP E (1 / 2) 100 0 0 θ₀ = 0 := by
      simp [rmspropOutsideP_def, rawExpAvg_zero]
    have hR0_val : rmspropOutsideR E (1 / 2) 0 0 θ₀ = 2 * c := by
      rw [hR0_eq θ₀]
      change c * (2 + (1 / 2 : ℝ) * Real.cos (Real.pi / 2)) = 2 * c
      rw [Real.cos_pi_div_two]; ring
    have hp1_val : partial1 (E 0) 0 θ₀ = 2 := by
      rw [hp1 0 θ₀]
      change 2 + (1 / 2 : ℝ) * Real.cos (Real.pi / 2) = 2
      rw [Real.cos_pi_div_two]; ring
    have hp2_val : partial2 (E 0) 0 0 θ₀ = -(1 / 2 : ℝ) := by
      rw [hp2 0 θ₀]
      change -(1 / 2 : ℝ) * Real.sin (Real.pi / 2) = -(1 / 2 : ℝ)
      rw [Real.sin_pi_div_two]; ring
    have hPBar0 : rmspropOutsidePBar E (1 / 2) 100 0 0 θ₀ = -1 / (2 * c + 100) := by
      rw [rmspropOutsidePBar_def, rawExpAvg_zero, Fin.sum_univ_one, hp1_val, hp2_val, hR0_val]
      ring
    have hv_eq : v = -2 / (2 * c + 100) + (1 / 1000 : ℝ) *
        ((2 * (-1 / (2 * c + 100))) / (2 * (2 * c + 100) ^ 2 * (2 * c)) -
          (-(1 / 2 : ℝ) * (2 / (2 * c + 100))) / (2 * (2 * c + 100))) := by
      dsimp only [v]
      rw [rmspropOutsideODEVec_ofLp_apply, Fin.sum_univ_one, hP0, hPBar0, hp1_val, hp2_val,
        hR0_val]
      ring
    rw [hv_eq]
    have hden_pos : 0 < 2 * c + 100 := by linarith
    have hden_hi : 2 * c + 100 < 102 := by linarith
    have h1 : -2 / (2 * c + 100) < -(1 / 51 : ℝ) := by
      rw [div_lt_iff₀ hden_pos]; linarith
    have h2 : (2 * (-1 / (2 * c + 100))) / (2 * (2 * c + 100) ^ 2 * (2 * c)) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg
      · exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
          (div_nonpos_of_nonpos_of_nonneg (by norm_num) hden_pos.le)
      · positivity
    have h3 : -(-(1 / 2 : ℝ) * (2 / (2 * c + 100))) / (2 * (2 * c + 100)) ≤ 1 / 20000 := by
      have hsimp : -(-(1 / 2 : ℝ) * (2 / (2 * c + 100))) / (2 * (2 * c + 100)) =
          1 / (2 * (2 * c + 100) ^ 2) := by
        field_simp [hden_pos.ne']
      rw [hsimp, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hsub : (2 * (-1 / (2 * c + 100))) / (2 * (2 * c + 100) ^ 2 * (2 * c)) -
        (-(1 / 2 : ℝ) * (2 / (2 * c + 100))) / (2 * (2 * c + 100)) ≤ 1 / 20000 := by
      have h3' : -((-(1 / 2 : ℝ) * (2 / (2 * c + 100))) / (2 * (2 * c + 100))) ≤ 1 / 20000 := by
        simpa [neg_div] using h3
      linarith
    linarith
  -- Derivative of R_0^{(0)}(θ_tilde(τ)) at τ = 0
  let r : ℝ → ℝ := fun τ ↦ rmspropOutsideR E (1 / 2) 0 0 (θ_tilde τ)
  have hr_eq : r = fun τ ↦ c * (2 + (1 / 2 : ℝ) * Real.cos ((θ_tilde τ).ofLp 0)) :=
    funext fun τ ↦ hR0_eq (θ_tilde τ)
  set r0 : ℝ := 2 * c
  have hr_zero : r 0 = r0 := by
    rw [hr_eq]; dsimp only; rw [hθ0_val, Real.cos_pi_div_two]; ring
  set r' : ℝ := -(c / 2) * v
  have hr_deriv : HasDerivWithinAt r r' (Icc 0 (1 / 1000)) 0 := by
    rw [hr_eq]
    have hcos : HasDerivAt (fun x : ℝ ↦ c * (2 + (1 / 2 : ℝ) * Real.cos x))
        (-(c / 2)) ((θ_tilde 0).ofLp 0) := by
      rw [hθ0_val]
      have h1 := ((Real.hasDerivAt_cos (Real.pi / 2)).const_mul (1 / 2 : ℝ)).const_add 2
      have h2 := h1.const_mul c
      convert h2 using 1
      rw [Real.sin_pi_div_two]; ring
    have hcomp := HasDerivAt.comp_hasDerivWithinAt (h := fun τ ↦ (θ_tilde τ).ofLp 0) 0 hcos
      hcoord_d
    simpa [r', Function.comp_def] using hcomp
  -- Derivative of ((r(τ) + 100)^2 * r(τ))⁻¹ at τ = 0
  have hr0_pos : 0 < r0 := by positivity
  have hr0_add_pos : 0 < r0 + 100 := by linarith
  have hprod_ne : (r0 + 100) ^ 2 * r0 ≠ 0 := by positivity
  have hg_deriv : HasDerivAt (fun u : ℝ ↦ ((u + 100) ^ 2 * u)⁻¹)
      (-((2 * (r0 + 100) * r0 + (r0 + 100) ^ 2) / ((r0 + 100) ^ 2 * r0) ^ 2)) r0 := by
    have hden : HasDerivAt (fun u : ℝ ↦ (u + 100) ^ 2 * u)
        (2 * (r0 + 100) * r0 + (r0 + 100) ^ 2) r0 := by
      have h1 : HasDerivAt (fun u : ℝ ↦ (u + 100) ^ 2) (2 * (r0 + 100)) r0 := by
        simpa using ((hasDerivAt_id r0).add_const (100 : ℝ)).fun_pow 2
      simpa [mul_one] using h1.fun_mul (hasDerivAt_id r0)
    convert hden.fun_inv hprod_ne using 1
    ring
  set d : ℝ := -((2 * (r0 + 100) * r0 + (r0 + 100) ^ 2) / ((r0 + 100) ^ 2 * r0) ^ 2) * r'
  have hF_deriv : HasDerivWithinAt
      (fun τ ↦ ((rmspropOutsideR E (1 / 2) 0 0 (θ_tilde τ) + 100) ^ 2 *
        rmspropOutsideR E (1 / 2) 0 0 (θ_tilde τ))⁻¹)
      d (Icc 0 (1 / 1000)) 0 := by
    have hg' : HasDerivAt (fun u : ℝ ↦ ((u + 100) ^ 2 * u)⁻¹)
        (-((2 * (r0 + 100) * r0 + (r0 + 100) ^ 2) / ((r0 + 100) ^ 2 * r0) ^ 2)) (r 0) := by
      rwa [hr_zero]
    exact hg'.comp_hasDerivWithinAt 0 hr_deriv
  -- Lower bound |d| > 1 / 10^7 and upper bound paperConstC16 < 1 / 10^7
  have hr'_gt : (7 / 1040 : ℝ) < r' := by
    dsimp only [r']; nlinarith
  have hd_gt : (1 / 10 ^ 7 : ℝ) < |d| := by
    have hfrac_pos : 0 < (2 * (r0 + 100) * r0 + (r0 + 100) ^ 2) / ((r0 + 100) ^ 2 * r0) ^ 2 := by
      positivity
    have hd_neg : d < 0 := by dsimp only [d]; nlinarith
    rw [abs_of_neg hd_neg]
    have hneg_d : -d = ((2 * (r0 + 100) * r0 + (r0 + 100) ^ 2) / ((r0 + 100) ^ 2 * r0) ^ 2) * r' :=
      by dsimp only [d]; ring
    rw [hneg_d]
    have hsq_r0 : r0 ^ 2 = 2 := by dsimp only [r0]; nlinarith [hc_sq]
    have hfrac_ge : (1 / 21000 : ℝ) ≤
        (2 * (r0 + 100) * r0 + (r0 + 100) ^ 2) / ((r0 + 100) ^ 2 * r0) ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hden_le : ((r0 + 100) ^ 2 * r0) ^ 2 = (r0 + 100) ^ 2 * ((r0 + 100) ^ 2 * r0 ^ 2) := by
        ring
      rw [hden_le, hsq_r0]
      have h102 : (r0 + 100) ^ 2 ≤ 102 ^ 2 := by nlinarith
      nlinarith [sq_nonneg (r0 + 100)]
    nlinarith
  have hpaper_lt : paperConstC16 1 (5 / 2) (1 / 2) 1 100
      (constD1 1 (5 / 2) (1 / 2) 1 100 (1 / 2) 1) < 1 / 10 ^ 7 := by
    rw [paperConstC16_def, constC11_def, constD1_def, constC5_def, constC6_def]
    norm_num
  exact ⟨hSmooth, θ_tilde, hODE, hAss, d, hF_deriv, hpaper_lt.trans hd_gt⟩

/-! ### 3. Omitted Quadratic Term $K^2 h^2$ (Appendix G, Lemma G.4, `main.tex`) -/

/-- Counterexample showing that the inequality printed in Lemma G.4
(`cor:grad-e-squared-to-the-nth-point`, `main.tex`) fails without the omitted $+ K^2 h^2$ term on
the right-hand side (witnessed by $a = 1, b = 0, K = 1, h = 1$). -/
theorem erratum_sq_diff_ineq_false :
    ¬ ∀ a b K h : ℝ,
      |a ^ 2 - b ^ 2 - 2 * b * K * h| ≤
        2 * |b| * |a - b - K * h| + 2 * |K| * h * |a - b - K * h| + (a - b - K * h) ^ 2 := by
  intro H
  have h1 := H 1 0 1 1
  norm_num at h1

/-! ### 4. Insufficiency of Discrete-Grid Lower Bounds on $R_j^{(n)}$ (Assumptions B.2 & D.2,
`main.tex`) -/

private lemma lipschitz_step1_piece :
    let E : ℕ → ParamSpace 1 → ℝ := fun k θ ↦
      if k = 0 then Real.sin (θ.ofLp 0) else -100 * θ.ofLp 0
    ∃ K : ℝ≥0, LipschitzWith K (rmspropOutsideODEVec E (1 / 2) 10 (1 / 2) 1) ∧
      ∀ θ : ParamSpace 1,
        (6 / 5 : ℝ) ≤ (rmspropOutsideODEVec E (1 / 2) 10 (1 / 2) 1 θ).ofLp 0 ∧
        (rmspropOutsideODEVec E (1 / 2) 10 (1 / 2) 1 θ).ofLp 0 ≤ 2 := by
  intro E
  -- Explicit partial derivatives for E 0 and E 1
  have hp1_0 : ∀ θ : ParamSpace 1, partial1 (E 0) 0 θ = Real.cos (θ.ofLp 0) := fun θ ↦ by
    rw [partial1_def]
    have hE0 : E 0 = fun x : ParamSpace 1 ↦ Real.sin (x.ofLp 0) := funext fun x ↦ by simp [E]
    rw [hE0]; exact coordDeriv_comp_proj1 (Real.hasDerivAt_sin (θ.ofLp 0))
  have hp2_0 : ∀ θ : ParamSpace 1, partial2 (E 0) 0 0 θ = -Real.sin (θ.ofLp 0) := fun θ ↦ by
    rw [partial2_def, show partial1 (E 0) 0 = fun x : ParamSpace 1 ↦ Real.cos (x.ofLp 0) from
      funext hp1_0]
    exact coordDeriv_comp_proj1 (Real.hasDerivAt_cos (θ.ofLp 0))
  have hp1_1 : ∀ θ : ParamSpace 1, partial1 (E 1) 0 θ = -100 := fun θ ↦ by
    rw [partial1_def]
    have hE1 : E 1 = fun x : ParamSpace 1 ↦ (-100 : ℝ) * x.ofLp 0 :=
      funext fun x ↦ by simp [E]
    rw [hE1]
    have hd : HasDerivAt (fun u : ℝ ↦ (-100 : ℝ) * u) (-100) (θ.ofLp 0) := by
      simpa using (hasDerivAt_id (θ.ofLp 0)).const_mul (-100 : ℝ)
    exact coordDeriv_comp_proj1 hd
  have hp2_1 : ∀ θ : ParamSpace 1, partial2 (E 1) 0 0 θ = 0 := fun θ ↦ by
    rw [partial2_def, show partial1 (E 1) 0 = fun _ : ParamSpace 1 ↦ (-100 : ℝ) from funext hp1_1]
    exact coordDeriv_comp_proj1 (hasDerivAt_const (θ.ofLp 0) (-100 : ℝ))
  -- Scalar components as functions of x = θ.ofLp 0
  set c : ℝ := Real.sqrt (1 / 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  have hc_le1 : c ≤ 1 := by
    have : c ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  let R1 : ℝ → ℝ := fun x ↦ Real.sqrt ((1 / 4 : ℝ) * (Real.cos x) ^ 2 + 5000)
  let q : ℝ → ℝ := fun x ↦ (Real.cos x) ^ 2 / (c * |Real.cos x| + 10)
  let P1 : ℝ → ℝ := fun x ↦ -(1 / 4 : ℝ) * Real.sin x * q x
  let PBar1 : ℝ → ℝ := fun x ↦ 25 * Real.cos x * Real.sin x / (R1 x + 10)
  let g : ℝ → ℝ := fun x ↦
    100 / (R1 x + 10) - 25 * (2 * P1 x + PBar1 x) / ((R1 x + 10) ^ 2 * R1 x)
  have hR1_bounds : ∀ x : ℝ, (70 : ℝ) ≤ R1 x ∧ R1 x ≤ 71 := fun x ↦ by
    have hcsq : (Real.cos x) ^ 2 ≤ 1 := by
      have := Real.abs_cos_le_one x; nlinarith [abs_le.mp this]
    refine ⟨Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (Real.cos x)]),
      Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩⟩
  have hvec_eq : ∀ θ : ParamSpace 1,
      (rmspropOutsideODEVec E (1 / 2) 10 (1 / 2) 1 θ).ofLp 0 = g (θ.ofLp 0) := fun θ ↦ by
    set x : ℝ := θ.ofLp 0
    have hR0 : rmspropOutsideR E (1 / 2) 0 0 θ = c * |Real.cos x| := by
      rw [rmspropOutsideR_def, rawExpAvg_zero, hp1_0 θ,
        show (1 - (1 / 2 : ℝ)) * (Real.cos x) ^ 2 = (1 / 2 : ℝ) * (Real.cos x) ^ 2 by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]
    have hR1_val : rmspropOutsideR E (1 / 2) 1 0 θ = R1 x := by
      rw [rmspropOutsideR_def, rawExpAvg_succ, rawExpAvg_zero, hp1_0 θ, hp1_1 θ]
      dsimp only [R1]; congr 1; ring
    have hP1_val : rmspropOutsideP E (1 / 2) 10 1 0 θ = P1 x := by
      rw [rmspropOutsideP_def, rawExpAvg_succ, rawExpAvg_zero]
      simp only [Fin.sum_univ_one, Finset.Ico_self, Finset.sum_empty, mul_zero,
        show Finset.Ico 0 1 = {0} from rfl, Finset.sum_singleton, hp1_0 θ, hp2_0 θ, hR0]
      dsimp only [P1, q]; ring
    have hPBar1_val : rmspropOutsidePBar E (1 / 2) 10 1 0 θ = PBar1 x := by
      rw [rmspropOutsidePBar_def, rawExpAvg_succ, rawExpAvg_zero]
      simp only [Fin.sum_univ_one, hp1_0 θ, hp2_0 θ, hp1_1 θ, hp2_1 θ, hR1_val]
      dsimp only [PBar1]; ring
    rw [rmspropOutsideODEVec_ofLp_apply, Fin.sum_univ_one, hp1_1 θ, hp2_1 θ,
      hR1_val, hP1_val, hPBar1_val]
    have hR1_ne : R1 x ≠ 0 := by linarith [(hR1_bounds x).1]
    have hR10_ne : R1 x + 10 ≠ 0 := by linarith [(hR1_bounds x).1]
    dsimp only [g]; field_simp [hR1_ne, hR10_ne]; ring
  -- Pointwise bounds on P1, PBar1, and g
  have hP1_bd : ∀ x : ℝ, |P1 x| ≤ 1 / 40 := fun x ↦ by
    dsimp only [P1, q]
    have hden : (10 : ℝ) ≤ c * |Real.cos x| + 10 := by
      linarith [mul_nonneg hc_pos.le (abs_nonneg (Real.cos x))]
    have hq_bd : |(Real.cos x) ^ 2 / (c * |Real.cos x| + 10)| ≤ 1 / 10 := by
      rw [abs_div, abs_of_nonneg (sq_nonneg _),
        abs_of_pos (by linarith : 0 < c * |Real.cos x| + 10)]
      have hcsq : (Real.cos x) ^ 2 ≤ 1 := by nlinarith [abs_le.mp (Real.abs_cos_le_one x)]
      exact div_le_div₀ (by norm_num) hcsq (by norm_num) hden
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have hs := Real.abs_sin_le_one x
    nlinarith [abs_nonneg (Real.sin x)]
  have hPBar1_bd : ∀ x : ℝ, |PBar1 x| ≤ 1 := fun x ↦ by
    dsimp only [PBar1]
    have hR := (hR1_bounds x).1
    rw [abs_div, abs_of_pos (by linarith : 0 < R1 x + 10), abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 25)]
    have hcs : |Real.cos x| * |Real.sin x| ≤ 1 := by
      nlinarith [Real.abs_cos_le_one x, Real.abs_sin_le_one x, abs_nonneg (Real.cos x),
        abs_nonneg (Real.sin x)]
    rw [div_le_iff₀ (by linarith)]; linarith
  have hg_bounds : ∀ x : ℝ, (6 / 5 : ℝ) ≤ g x ∧ g x ≤ 2 := fun x ↦ by
    have hR := hR1_bounds x
    have h1 : (100 / 81 : ℝ) ≤ 100 / (R1 x + 10) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    have h2 : 100 / (R1 x + 10) ≤ 5 / 4 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hnum : |25 * (2 * P1 x + PBar1 x)| ≤ 30 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 25)]
      have htri := abs_add_le (2 * P1 x) (PBar1 x)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      linarith [hP1_bd x, hPBar1_bd x]
    have hden : (400000 : ℝ) ≤ (R1 x + 10) ^ 2 * R1 x := by nlinarith [hR.1]
    have hcorr : |25 * (2 * P1 x + PBar1 x) / ((R1 x + 10) ^ 2 * R1 x)| ≤ 1 / 1000 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < (R1 x + 10) ^ 2 * R1 x)]
      rw [div_le_iff₀ (by linarith)]; linarith
    have hc_le := abs_le.mp hcorr
    dsimp only [g]; constructor <;> linarith
  -- Elementary Lipschitz bounds for each piece on ℝ
  have hcos_lip : ∀ x y : ℝ, |Real.cos x - Real.cos y| ≤ |x - y| := fun x y ↦ by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul x y
  have hsin_lip : ∀ x y : ℝ, |Real.sin x - Real.sin y| ≤ |x - y| := fun x y ↦ by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul x y
  have hR1_lip : ∀ x y : ℝ, |R1 x - R1 y| ≤ |x - y| := fun x y ↦ by
    have hRx := (hR1_bounds x).1
    have hRy := (hR1_bounds y).1
    have hid : R1 x - R1 y =
        ((1 / 4 : ℝ) * ((Real.cos x) ^ 2 - (Real.cos y) ^ 2)) / (R1 x + R1 y) := by
      have hsum_pos : 0 < R1 x + R1 y := by linarith
      rw [eq_div_iff hsum_pos.ne']
      have hsx : (R1 x) ^ 2 = (1 / 4 : ℝ) * (Real.cos x) ^ 2 + 5000 :=
        Real.sq_sqrt (by positivity)
      have hsy : (R1 y) ^ 2 = (1 / 4 : ℝ) * (Real.cos y) ^ 2 + 5000 :=
        Real.sq_sqrt (by positivity)
      nlinarith
    rw [hid, abs_div, abs_of_pos (by linarith : 0 < R1 x + R1 y), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
      show (Real.cos x) ^ 2 - (Real.cos y) ^ 2 =
        (Real.cos x + Real.cos y) * (Real.cos x - Real.cos y) by ring, abs_mul]
    have hsum_le : |Real.cos x + Real.cos y| ≤ 2 :=
      (abs_add_le _ _).trans (by linarith [Real.abs_cos_le_one x, Real.abs_cos_le_one y])
    rw [div_le_iff₀ (by linarith)]
    nlinarith [hcos_lip x y, abs_nonneg (Real.cos x - Real.cos y)]
  have hq_lip : ∀ x y : ℝ, |q x - q y| ≤ |x - y| := fun x y ↦ by
    set a : ℝ := |Real.cos x|
    set b : ℝ := |Real.cos y|
    have ha : 0 ≤ a ∧ a ≤ 1 := ⟨abs_nonneg _, Real.abs_cos_le_one x⟩
    have hb : 0 ≤ b ∧ b ≤ 1 := ⟨abs_nonneg _, Real.abs_cos_le_one y⟩
    have hda : 10 ≤ c * a + 10 := by nlinarith
    have hdb : 10 ≤ c * b + 10 := by nlinarith
    have hid : q x - q y =
        (a - b) * (c * a * b + 10 * (a + b)) / ((c * a + 10) * (c * b + 10)) := by
      have hqx : q x = a ^ 2 / (c * a + 10) := by
        dsimp only [q]; rw [show (Real.cos x) ^ 2 = a ^ 2 from (sq_abs _).symm]
      have hqy : q y = b ^ 2 / (c * b + 10) := by
        dsimp only [q]; rw [show (Real.cos y) ^ 2 = b ^ 2 from (sq_abs _).symm]
      rw [hqx, hqy, div_sub_div _ _ (by linarith) (by linarith)]
      ring
    rw [hid, abs_div, abs_mul, abs_of_pos (by nlinarith : 0 < (c * a + 10) * (c * b + 10))]
    have hfac : |c * a * b + 10 * (a + b)| ≤ 21 := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    have hab : |a - b| ≤ |x - y| := (abs_abs_sub_abs_le _ _).trans (hcos_lip x y)
    have hprod_ge : (100 : ℝ) ≤ (c * a + 10) * (c * b + 10) := by nlinarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith [abs_nonneg (a - b), abs_nonneg (x - y)]
  have hP1_lip : ∀ x y : ℝ, |P1 x - P1 y| ≤ |x - y| := fun x y ↦ by
    have hid : P1 x - P1 y =
        -(1 / 4 : ℝ) * ((Real.sin x - Real.sin y) * q x + Real.sin y * (q x - q y)) := by
      dsimp only [P1]; ring
    have hq_le : |q x| ≤ 1 / 10 := by
      dsimp only [q]
      have hden : (10 : ℝ) ≤ c * |Real.cos x| + 10 := by
        linarith [mul_nonneg hc_pos.le (abs_nonneg (Real.cos x))]
      rw [abs_div, abs_of_nonneg (sq_nonneg _),
        abs_of_pos (by linarith : 0 < c * |Real.cos x| + 10)]
      exact div_le_div₀ (by norm_num) (by nlinarith [abs_le.mp (Real.abs_cos_le_one x)])
        (by norm_num) hden
    rw [hid, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have htri := abs_add_le ((Real.sin x - Real.sin y) * q x) (Real.sin y * (q x - q y))
    rw [abs_mul, abs_mul] at htri
    nlinarith [hsin_lip x y, hq_lip x y, Real.abs_sin_le_one y,
      abs_nonneg (Real.sin x - Real.sin y), abs_nonneg (q x - q y)]
  have hPBar1_lip : ∀ x y : ℝ, |PBar1 x - PBar1 y| ≤ 2 * |x - y| := fun x y ↦ by
    have hRx := (hR1_bounds x).1
    have hRy := (hR1_bounds y).1
    have hprod_lip : |Real.cos x * Real.sin x - Real.cos y * Real.sin y| ≤ 2 * |x - y| := by
      have hid : Real.cos x * Real.sin x - Real.cos y * Real.sin y =
          (Real.cos x - Real.cos y) * Real.sin x + Real.cos y * (Real.sin x - Real.sin y) := by
        ring
      rw [hid]
      have htri := abs_add_le ((Real.cos x - Real.cos y) * Real.sin x)
        (Real.cos y * (Real.sin x - Real.sin y))
      rw [abs_mul, abs_mul] at htri
      nlinarith [hcos_lip x y, hsin_lip x y, Real.abs_sin_le_one x, Real.abs_cos_le_one y,
        abs_nonneg (Real.cos x - Real.cos y), abs_nonneg (Real.sin x - Real.sin y)]
    have hid : PBar1 x - PBar1 y =
        25 * ((Real.cos x * Real.sin x - Real.cos y * Real.sin y) * (R1 y + 10) +
          Real.cos y * Real.sin y * (R1 y - R1 x)) / ((R1 x + 10) * (R1 y + 10)) := by
      dsimp only [PBar1]
      field_simp [(show 0 < R1 x + 10 by linarith).ne', (show 0 < R1 y + 10 by linarith).ne']
      ring
    rw [hid, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 25),
      abs_of_pos (by nlinarith : 0 < (R1 x + 10) * (R1 y + 10))]
    have htri : |(Real.cos x * Real.sin x - Real.cos y * Real.sin y) * (R1 y + 10) +
        Real.cos y * Real.sin y * (R1 y - R1 x)| ≤
        |Real.cos x * Real.sin x - Real.cos y * Real.sin y| * (R1 y + 10) +
          (|Real.cos y| * |Real.sin y|) * |R1 x - R1 y| := by
      calc |(Real.cos x * Real.sin x - Real.cos y * Real.sin y) * (R1 y + 10) +
              Real.cos y * Real.sin y * (R1 y - R1 x)|
          ≤ |(Real.cos x * Real.sin x - Real.cos y * Real.sin y) * (R1 y + 10)| +
              |Real.cos y * Real.sin y * (R1 y - R1 x)| := abs_add_le _ _
        _ = |Real.cos x * Real.sin x - Real.cos y * Real.sin y| * (R1 y + 10) +
              (|Real.cos y| * |Real.sin y|) * |R1 x - R1 y| := by
            rw [abs_mul, abs_of_pos (by linarith : 0 < R1 y + 10), abs_mul, abs_mul,
              abs_sub_comm (R1 y) (R1 x)]
    have hcs_le : |Real.cos y| * |Real.sin y| ≤ 1 := by
      nlinarith [Real.abs_cos_le_one y, Real.abs_sin_le_one y,
        abs_nonneg (Real.cos y), abs_nonneg (Real.sin y)]
    have hden_ge : (6400 : ℝ) ≤ (R1 x + 10) * (R1 y + 10) := by nlinarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith [hR1_lip x y, (hR1_bounds y).2, abs_nonneg (R1 x - R1 y), abs_nonneg (x - y)]
  have hg_lip : ∀ x y : ℝ, |g x - g y| ≤ 2 * |x - y| := fun x y ↦ by
    have hRx := hR1_bounds x
    have hRy := hR1_bounds y
    have ht1 : |100 / (R1 x + 10) - 100 / (R1 y + 10)| ≤ |x - y| := by
      have hid : 100 / (R1 x + 10) - 100 / (R1 y + 10) =
          100 * (R1 y - R1 x) / ((R1 x + 10) * (R1 y + 10)) := by
        field_simp [(show 0 < R1 x + 10 by linarith).ne', (show 0 < R1 y + 10 by linarith).ne']
        ring
      have hden_ge : (6400 : ℝ) ≤ (R1 x + 10) * (R1 y + 10) := by nlinarith [hRx.1, hRy.1]
      rw [hid, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100), abs_sub_comm,
        abs_of_pos (by linarith : 0 < (R1 x + 10) * (R1 y + 10)), div_le_iff₀ (by linarith)]
      nlinarith [hR1_lip x y, abs_nonneg (x - y)]
    set A : ℝ → ℝ := fun u ↦ 25 * (2 * P1 u + PBar1 u)
    set B : ℝ → ℝ := fun u ↦ (R1 u + 10) ^ 2 * R1 u
    have hA_bd : |A y| ≤ 30 := by
      dsimp only [A]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 25)]
      have htri := abs_add_le (2 * P1 y) (PBar1 y)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      linarith [hP1_bd y, hPBar1_bd y]
    have hA_lip : |A x - A y| ≤ 100 * |x - y| := by
      have hid : A x - A y = 25 * (2 * (P1 x - P1 y) + (PBar1 x - PBar1 y)) := by
        dsimp only [A]; ring
      rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 25)]
      have htri := abs_add_le (2 * (P1 x - P1 y)) (PBar1 x - PBar1 y)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      linarith [hP1_lip x y, hPBar1_lip x y]
    have hBx : (400000 : ℝ) ≤ B x ∧ B x ≤ 500000 := by
      dsimp only [B]; constructor <;> nlinarith [hRx.1, hRx.2]
    have hBy : (400000 : ℝ) ≤ B y ∧ B y ≤ 500000 := by
      dsimp only [B]; constructor <;> nlinarith [hRy.1, hRy.2]
    have hB_lip : |B x - B y| ≤ 25000 * |x - y| := by
      have hid : B x - B y = (R1 x - R1 y) *
          ((R1 x + 10) ^ 2 + (R1 x + R1 y + 20) * R1 y) := by dsimp only [B]; ring
      rw [hid, abs_mul,
        abs_of_pos (by nlinarith [hRx.1, hRy.1] : 0 < (R1 x + 10) ^ 2 + (R1 x + R1 y + 20) * R1 y)]
      have hfac : (R1 x + 10) ^ 2 + (R1 x + R1 y + 20) * R1 y ≤ 25000 := by
        nlinarith [hRx.2, hRy.2]
      nlinarith [hR1_lip x y, abs_nonneg (R1 x - R1 y)]
    have ht2 : |A x / B x - A y / B y| ≤ |x - y| := by
      have hid : A x / B x - A y / B y =
          ((A x - A y) * B y + A y * (B y - B x)) / (B x * B y) := by
        field_simp [(show 0 < B x by linarith).ne', (show 0 < B y by linarith).ne']
        ring
      have hBB_ge : (160000000000 : ℝ) ≤ B x * B y := by nlinarith [hBx.1, hBy.1]
      rw [hid, abs_div, abs_of_pos (by linarith : 0 < B x * B y), div_le_iff₀ (by linarith)]
      have htri : |(A x - A y) * B y + A y * (B y - B x)| ≤
          |A x - A y| * B y + |A y| * |B x - B y| := by
        calc |(A x - A y) * B y + A y * (B y - B x)|
            ≤ |(A x - A y) * B y| + |A y * (B y - B x)| := abs_add_le _ _
          _ = |A x - A y| * B y + |A y| * |B x - B y| := by
              rw [abs_mul, abs_of_pos (by linarith [hBy.1] : 0 < B y), abs_mul,
                abs_sub_comm (B y) (B x)]
      nlinarith [hA_lip, hB_lip, hA_bd, hBx.1, hBy.1, hBy.2,
        abs_nonneg (A x - A y), abs_nonneg (B x - B y), abs_nonneg (x - y)]
    have hgsub : g x - g y = (100 / (R1 x + 10) - 100 / (R1 y + 10)) - (A x / B x - A y / B y) := by
      dsimp only [g, A, B]; ring
    rw [hgsub]
    exact (abs_sub _ _).trans (by linarith)
  refine ⟨2, ?_, fun θ ↦ by rw [hvec_eq θ]; exact hg_bounds (θ.ofLp 0)⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro θ₁ θ₂
  rw [dist_eq_norm, dist_eq_norm, norm_paramSpace1_eq, norm_paramSpace1_eq]
  change |(rmspropOutsideODEVec E (1 / 2) 10 (1 / 2) 1 θ₁).ofLp 0 -
      (rmspropOutsideODEVec E (1 / 2) 10 (1 / 2) 1 θ₂).ofLp 0| ≤
    (2 : ℝ) * |θ₁.ofLp 0 - θ₂.ofLp 0|
  rw [hvec_eq θ₁, hvec_eq θ₂]
  exact hg_lip (θ₁.ofLp 0) (θ₂.ofLp 0)

/-- Counterexample demonstrating that requiring the RMSProp-outside denominator lower bounds
(Assumption B.2(2), `ass:bounds`, `main.tex`) only at the discrete grid points $t_n = n h$
($n \le \lfloor T / h \rfloor$) does
not prevent $R_0^{(0)}(\tilde{\theta}(t))$ from vanishing at an interior time
$t^* \in [0, (\lfloor T / h \rfloor + 1) h]$. On a smooth 1D mini-batch loss with a genuine
piecewise modified ODE solution satisfying every literal discrete-grid condition (including both
trajectory and discrete-iterate squared-gradient bounds), $R_0^{(0)}(\tilde{\theta}(t^*)) = 0$ at
some $t^* \in [1/2, 1]$, so `RMSPropOutsideAssumptions` fails and
$t \mapsto (R_0^{(0)}(\tilde{\theta}(t)))^{-1}$ is not continuous on $[1/2, 1]$. -/
theorem erratum_discrete_grid_r_lower_insufficient :
    let E : ℕ → ParamSpace 1 → ℝ := fun k θ ↦
      if k = 0 then Real.sin (θ.ofLp 0) else -100 * θ.ofLp 0
    let θ₀ : ParamSpace 1 := WithLp.toLp 2 ![Real.pi / 2 - 1 / 4]
    let N : ℕ := Nat.floor ((1 / 2 : ℝ) / (1 / 2))
    HasBoundedFourDerivatives E 100 1 1 1 ∧
      ∃ θ_tilde : ℝ → ParamSpace 1,
        IsRMSPropOutsideODESolutionOn E (1 / 2) 10 (1 / 2) N θ₀ θ_tilde ∧
        (∀ n ≤ N, ∀ j : Fin 1,
          (1 / 20 : ℝ) ≤ rmspropOutsideR E (1 / 2) n j (θ_tilde ((n : ℝ) * (1 / 2)))) ∧
        (∀ n ≤ N, ∀ j : Fin 1,
          (1 / 20 : ℝ) ^ 2 ≤ rawExpAvg (1 / 2) n
            (fun k ↦ (partial1 (E k) j (θ_tilde ((k : ℝ) * (1 / 2)))) ^ 2)) ∧
        (∀ n ≤ N, ∀ j : Fin 1,
          (1 / 20 : ℝ) ^ 2 ≤ rawExpAvg (1 / 2) n
            (fun k ↦ (partial1 (E k) j
              (rmspropOutsideParam E (1 / 2) 10 (1 / 2) θ₀ k)) ^ 2)) ∧
        (∃ tstar ∈ Icc (0 : ℝ) (((N + 1 : ℕ) : ℝ) * (1 / 2)),
          rmspropOutsideR E (1 / 2) 0 0 (θ_tilde tstar) = 0) ∧
        ¬ RMSPropOutsideAssumptions E (1 / 2) 10 (1 / 2) (1 / 2) 100 1 1 1 (1 / 20) θ_tilde ∧
        ¬ ContinuousOn (fun t ↦ (rmspropOutsideR E (1 / 2) 0 0 (θ_tilde t))⁻¹)
          (Icc (1 / 2 : ℝ) 1) := by
  intro E θ₀ N
  have hN : N = 1 := by dsimp only [N]; norm_num
  -- Smoothness and explicit partials of E
  obtain ⟨hSmooth, hp1, _⟩ := hasBoundedFourDerivatives_1d (E := E)
    (M₁ := 100) (M₂ := 1) (M₃ := 1) (M₄ := 1)
    (f := fun k x ↦ if k = 0 then Real.sin x else -100 * x)
    (f' := fun k x ↦ if k = 0 then Real.cos x else -100)
    (f'' := fun k x ↦ if k = 0 then -Real.sin x else 0)
    (f''' := fun k x ↦ if k = 0 then -Real.cos x else 0)
    (f'''' := fun k x ↦ if k = 0 then Real.sin x else 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ ↦ rfl)
    (fun k ↦ by
      split_ifs
      · exact Real.contDiff_sin.of_le le_top
      · exact contDiff_const.mul contDiff_id)
    (fun k x ↦ by
      split_ifs
      · exact ⟨Real.hasDerivAt_sin x, Real.hasDerivAt_cos x,
          (Real.hasDerivAt_sin x).fun_neg, by simpa using (Real.hasDerivAt_cos x).fun_neg⟩
      · exact ⟨by simpa using (hasDerivAt_id x).const_mul (-100 : ℝ),
          hasDerivAt_const x (-100 : ℝ), hasDerivAt_const x (0 : ℝ), hasDerivAt_const x (0 : ℝ)⟩)
    (fun k x ↦ by
      split_ifs
      · refine ⟨(Real.abs_cos_le_one x).trans (by norm_num),
          by rw [abs_neg]; exact Real.abs_sin_le_one x,
          by rw [abs_neg]; exact Real.abs_cos_le_one x, Real.abs_sin_le_one x⟩
      · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
  -- Step 0: solve on [0, 1/2] using auxiliary constant-sin loss E₀ (so M₁ = 1)
  let E₀ : ℕ → ParamSpace 1 → ℝ := fun _ θ ↦ Real.sin (θ.ofLp 0)
  obtain ⟨hSmooth0, hp1_0, hp2_0⟩ := hasBoundedFourDerivatives_1d (E := E₀)
    (M₁ := 1) (M₂ := 1) (M₃ := 1) (M₄ := 1)
    (f := fun _ x ↦ Real.sin x) (f' := fun _ x ↦ Real.cos x) (f'' := fun _ x ↦ -Real.sin x)
    (f''' := fun _ x ↦ -Real.cos x) (f'''' := fun _ x ↦ Real.sin x)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ ↦ rfl) (fun _ ↦ Real.contDiff_sin.of_le le_top)
    (fun _ x ↦ ⟨Real.hasDerivAt_sin x, Real.hasDerivAt_cos x,
      (Real.hasDerivAt_sin x).fun_neg, by simpa using (Real.hasDerivAt_cos x).fun_neg⟩)
    (fun _ x ↦ ⟨Real.abs_cos_le_one x, by rw [abs_neg]; exact Real.abs_sin_le_one x,
      by rw [abs_neg]; exact Real.abs_cos_le_one x, Real.abs_sin_le_one x⟩)
  have hr_ball0 : ∀ l ≤ 0, ∀ (i : Fin 1) (θ : ParamSpace 1),
      θ ∈ Metric.ball θ₀ (1 / 8) → (1 / 20 : ℝ) ≤ rmspropOutsideR E₀ (1 / 2) l i θ := by
    intro l hl i θ hθ
    rw [Nat.le_zero.mp hl, fin1_eq_zero i, rmspropOutsideR_def, rawExpAvg_zero, hp1_0 0 θ]
    rw [Metric.mem_ball, dist_eq_norm, norm_paramSpace1_eq] at hθ
    change |θ.ofLp 0 - (Real.pi / 2 - 1 / 4)| < 1 / 8 at hθ
    have hbounds := abs_lt.mp hθ
    set u : ℝ := Real.pi / 2 - θ.ofLp 0
    have hu_lo : (1 / 8 : ℝ) < u := by dsimp only [u]; linarith
    have hu_hi : u ≤ Real.pi / 2 := by
      dsimp only [u]; linarith [Real.pi_gt_three]
    have hcos_eq : Real.cos (θ.ofLp 0) = Real.sin u := by
      dsimp only [u]; rw [Real.sin_pi_div_two_sub]
    have hsin_ge : (2 / Real.pi) * u ≤ Real.sin u :=
      Real.mul_le_sin (by linarith) hu_hi
    have hcos_ge : (1 / 13 : ℝ) ≤ Real.cos (θ.ofLp 0) := by
      rw [hcos_eq]
      have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
      have h1 : (1 / 13 : ℝ) ≤ (2 / Real.pi) * (1 / 8) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      have h2 : (2 / Real.pi) * (1 / 8) ≤ (2 / Real.pi) * u :=
        mul_le_mul_of_nonneg_left hu_lo.le (by positivity)
      linarith
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hstay0 : ((0 + 1 : ℕ) : ℝ) *
      (adamConstD1 1 1 1 (1 / 20) 10 0 (1 / 2) (1 / 2) * Real.sqrt ((1 : ℕ) : ℝ)) * (1 / 2) ≤
      1 / 10 := by
    rw [adamConstD1_zero, constD1_def, constC5_def, constC6_def, Nat.cast_one, Real.sqrt_one]
    norm_num
  obtain ⟨α₀, hα₀_ode, hα₀_ball⟩ := exists_isRMSPropOutsideODESolutionOn_ball (ε := 10)
    (h := 1 / 2) (r_ball := 1 / 10) 0 hSmooth0
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    θ₀ hr_ball0 hstay0
  have hode0_eq : ∀ θ : ParamSpace 1,
      rmspropOutsideODEVec E₀ (1 / 2) 10 (1 / 2) 0 θ =
        rmspropOutsideODEVec E (1 / 2) 10 (1 / 2) 0 θ := fun θ ↦ by
    have hE0_eq : E₀ 0 = E 0 := funext fun x ↦ by simp [E₀, E]
    ext j; rw [fin1_eq_zero j]
    simp only [rmspropOutsideODEVec_ofLp_apply, rmspropOutsideR_def, rmspropOutsideP_def,
      rmspropOutsidePBar_def, rawExpAvg_zero, hE0_eq, Finset.Ico_self, Finset.sum_empty]
  -- Step 1: solve on [1/2, 1] via Picard–Lindelöf using global Lipschitzness of step-1 vector field
  obtain ⟨K, hK_lip, hvec1_bd⟩ := lipschitz_step1_piece
  set v₁ : ParamSpace 1 → ParamSpace 1 := rmspropOutsideODEVec E (1 / 2) 10 (1 / 2) 1
  have hv₁_norm : ∀ θ : ParamSpace 1, ‖v₁ θ‖ ≤ (2 : ℝ≥0) := fun θ ↦ by
    rw [norm_paramSpace1_eq]
    have hb := hvec1_bd θ
    rw [abs_of_nonneg (by linarith [hb.1])]; exact hb.2
  let x₁ : ParamSpace 1 := α₀ (1 / 2)
  have hpl : IsPicardLindelof (fun _ ↦ v₁) (tmin := (1 / 2 : ℝ)) (tmax := 1)
      ⟨1 / 2, left_mem_Icc.mpr (by norm_num)⟩ x₁ (1 : ℝ≥0) 0 (2 : ℝ≥0) K :=
    IsPicardLindelof.of_time_independent (fun θ _ ↦ hv₁_norm θ) hK_lip.lipschitzOnWith (by
      rw [max_eq_left (by norm_num)]; norm_num)
  obtain ⟨α_fun, hα_fix⟩ := ODE.FunSpace.exists_isFixedPt_next hpl
    (Metric.mem_closedBall_self (NNReal.coe_nonneg _))
  let α₁ : ℝ → ParamSpace 1 := α_fun.compProj
  have hα₁_init : α₁ (1 / 2) = x₁ := by
    dsimp only [α₁]
    rw [ODE.FunSpace.compProj_of_mem (left_mem_Icc.mpr (by norm_num)), ← hα_fix,
      ODE.FunSpace.next_apply₀]
  have hα₁_ode : ∀ t ∈ Icc (1 / 2 : ℝ) 1,
      HasDerivWithinAt α₁ (v₁ (α₁ t)) (Icc (1 / 2 : ℝ) 1) t := by
    intro t ht
    apply (ODE.hasDerivWithinAt_picard_Icc (left_mem_Icc.mpr (by norm_num))
      hpl.continuousOn_uncurry α_fun.continuous_compProj.continuousOn
      (fun _ _ ↦ α_fun.compProj_mem_closedBall hpl.mul_max_le) x₁ ht).congr_of_mem _ ht
    intro t' ht'
    change α_fun.compProj t' = ODE.picard (fun _ ↦ v₁) (1 / 2) x₁ α_fun.compProj t'
    nth_rw 1 [← hα_fix]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
  -- Glue α₀ and α₁ into θ_tilde on [0, 1]
  let θ_tilde : ℝ → ParamSpace 1 := fun t ↦ if t ≤ 1 / 2 then α₀ t else α₁ t
  have hθ_eq0 : ∀ t ∈ Icc (0 : ℝ) (1 / 2), θ_tilde t = α₀ t := fun t ht ↦ by
    simp only [θ_tilde, ht.2, ↓reduceIte]
  have hθ_eq1 : ∀ t ∈ Icc (1 / 2 : ℝ) 1, θ_tilde t = α₁ t := fun t ht ↦ by
    dsimp only [θ_tilde]
    split_ifs with hle
    · have ht_eq : t = 1 / 2 := le_antisymm hle ht.1
      rw [ht_eq, hα₁_init]
    · rfl
  have hODE_on : IsRMSPropOutsideODESolutionOn E (1 / 2) 10 (1 / 2) N θ₀ θ_tilde := by
    refine ⟨by rw [hθ_eq0 0 ⟨le_rfl, by norm_num⟩, hα₀_ode.init], fun n hn t ht ↦ ?_⟩
    rw [hN] at hn
    have hn_cases : n = 0 ∨ n = 1 := by omega
    rcases hn_cases with rfl | rfl
    · have ht' : t ∈ Icc (0 : ℝ) (1 / 2) := by simpa using ht
      have hd0 := hα₀_ode.step_ode 0 le_rfl t ht
      rw [hode0_eq] at hd0
      have hcongr := hd0.congr (fun τ hτ ↦ hθ_eq0 τ (by simpa using hτ)) (hθ_eq0 t ht')
      rwa [← hθ_eq0 t ht'] at hcongr
    · have hIcc : Icc (((1 : ℕ) : ℝ) * (1 / 2)) (((1 + 1 : ℕ) : ℝ) * (1 / 2)) =
          Icc (1 / 2 : ℝ) 1 := by
        congr 1 <;> norm_num
      rw [hIcc] at ht ⊢
      have hcongr := (hα₁_ode t ht).congr (fun τ hτ ↦ hθ_eq1 τ hτ) (hθ_eq1 t ht)
      rwa [← hθ_eq1 t ht] at hcongr
  -- Check all discrete-grid lower bounds at n ∈ {0, 1}
  have hR0_init : (1 / 20 : ℝ) ≤ rmspropOutsideR E (1 / 2) 0 0 θ₀ := by
    have hE0_eq : E₀ 0 = E 0 := funext fun x ↦ by simp [E₀, E]
    have h := hr_ball0 0 le_rfl 0 θ₀ (Metric.mem_ball_self (by norm_num))
    simpa [rmspropOutsideR_def, rawExpAvg_zero, hE0_eq] using h
  have hR1_all : ∀ θ : ParamSpace 1, (70 : ℝ) ≤ rmspropOutsideR E (1 / 2) 1 0 θ := fun θ ↦ by
    rw [rmspropOutsideR_def, rawExpAvg_succ, rawExpAvg_zero, hp1 1 θ]
    simp only [one_ne_zero, ↓reduceIte]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (partial1 (E 0) 0 θ)])
  have hgrid_R : ∀ n ≤ N, ∀ j : Fin 1,
      (1 / 20 : ℝ) ≤ rmspropOutsideR E (1 / 2) n j (θ_tilde ((n : ℝ) * (1 / 2))) := by
    intro n hn j; rw [hN] at hn; rw [fin1_eq_zero j]
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · simpa [hODE_on.init] using hR0_init
    · exact (by norm_num : (1 / 20 : ℝ) ≤ 70).trans (hR1_all _)
  have hgrid_traj : ∀ n ≤ N, ∀ j : Fin 1,
      (1 / 20 : ℝ) ^ 2 ≤ rawExpAvg (1 / 2) n
        (fun k ↦ (partial1 (E k) j (θ_tilde ((k : ℝ) * (1 / 2)))) ^ 2) := by
    intro n hn j; rw [hN] at hn; rw [fin1_eq_zero j]
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · have h0 := hR0_init
      rw [rmspropOutsideR_def] at h0
      have hsq := mul_self_le_mul_self (by norm_num) h0
      rw [Real.mul_self_sqrt (rawExpAvg_sq_nonneg ⟨by norm_num, by norm_num⟩ 0 _)] at hsq
      simpa [sq, hODE_on.init] using hsq
    · rw [rawExpAvg_succ, rawExpAvg_zero, hp1 1]
      simp only [one_ne_zero, ↓reduceIte]
      nlinarith [sq_nonneg (partial1 (E 0) 0 (θ_tilde 0))]
  have hgrid_alg : ∀ n ≤ N, ∀ j : Fin 1,
      (1 / 20 : ℝ) ^ 2 ≤ rawExpAvg (1 / 2) n
        (fun k ↦ (partial1 (E k) j
          (rmspropOutsideParam E (1 / 2) 10 (1 / 2) θ₀ k)) ^ 2) := by
    intro n hn j; rw [hN] at hn; rw [fin1_eq_zero j]
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · have h0 := hR0_init
      rw [rmspropOutsideR_def] at h0
      have hsq := mul_self_le_mul_self (by norm_num) h0
      rw [Real.mul_self_sqrt (rawExpAvg_sq_nonneg ⟨by norm_num, by norm_num⟩ 0 _)] at hsq
      simpa [sq, rawExpAvg_zero, rmspropOutsideParam_zero] using hsq
    · rw [rawExpAvg_succ, rawExpAvg_zero, hp1 1]
      simp only [one_ne_zero, ↓reduceIte]
      nlinarith [sq_nonneg (partial1 (E 0) 0 θ₀)]
  -- Show (θ_tilde (1/2)).ofLp 0 < π/2 < (θ_tilde 1).ofLp 0 and apply IVT on [1/2, 1]
  let coord : ℝ → ℝ := fun t ↦ (θ_tilde t).ofLp 0
  have hcoord_half :
      Real.pi / 2 - 7 / 20 ≤ coord (1 / 2) ∧ coord (1 / 2) ≤ Real.pi / 2 - 3 / 20 := by
    have hmem := hα₀_ball (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [Metric.mem_closedBall, dist_eq_norm, norm_paramSpace1_eq] at hmem
    change |(α₀ (1 / 2)).ofLp 0 - (Real.pi / 2 - 1 / 4)| ≤ 1 / 10 at hmem
    have hEq : coord (1 / 2) = (α₀ (1 / 2)).ofLp 0 := by
      dsimp only [coord]; rw [hθ_eq0 (1 / 2) ⟨by norm_num, le_rfl⟩]
    rw [hEq]; constructor <;> linarith [(abs_le.mp hmem).1, (abs_le.mp hmem).2]
  have hcoord_deriv1 : ∀ t ∈ Icc (1 / 2 : ℝ) 1,
      HasDerivWithinAt coord ((v₁ (θ_tilde t)).ofLp 0) (Icc (1 / 2 : ℝ) 1) t := fun t ht ↦ by
    have hd := (hα₁_ode t ht).congr (fun τ hτ ↦ hθ_eq1 τ hτ) (hθ_eq1 t ht)
    rw [← hθ_eq1 t ht] at hd
    exact (EuclideanSpace.proj 0 : ParamSpace 1 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd
  have hcoord_cont1 : ContinuousOn coord (Icc (1 / 2 : ℝ) 1) :=
    fun t ht ↦ (hcoord_deriv1 t ht).continuousWithinAt
  have hcoord_one : Real.pi / 2 + 1 / 4 ≤ coord 1 := by
    let ψ : ℝ → ℝ := fun t ↦ coord t - (6 / 5 : ℝ) * t
    have hψ_deriv : ∀ t ∈ Icc (1 / 2 : ℝ) 1,
        HasDerivWithinAt ψ ((v₁ (θ_tilde t)).ofLp 0 - 6 / 5) (Icc (1 / 2 : ℝ) 1) t := fun t ht ↦
      (hcoord_deriv1 t ht).sub
        (by simpa using (hasDerivWithinAt_id t (Icc (1 / 2 : ℝ) 1)).const_mul (6 / 5 : ℝ))
    have hψ_mono : MonotoneOn ψ (Icc (1 / 2 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t ht ↦ (hψ_deriv t ht).continuousWithinAt)
        (fun t ht ↦ (hψ_deriv t (interior_subset ht)).differentiableWithinAt.mono interior_subset)
        (fun t ht ↦ ?_)
      have hnhds : Icc (1 / 2 : ℝ) 1 ∈ nhds t :=
        mem_nhds_iff.mpr ⟨interior (Icc (1 / 2 : ℝ) 1), interior_subset, isOpen_interior, ht⟩
      have hEq : deriv ψ t = (v₁ (θ_tilde t)).ofLp 0 - 6 / 5 :=
        ((hψ_deriv t (interior_subset ht)).hasDerivAt hnhds).deriv
      rw [hEq]
      linarith [(hvec1_bd (θ_tilde t)).1]
    have hle := hψ_mono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    dsimp only [ψ] at hle
    linarith [hcoord_half.1]
  have hpi_mem : Real.pi / 2 ∈ Icc (coord (1 / 2)) (coord 1) :=
    ⟨by linarith [hcoord_half.2], by linarith [hcoord_one]⟩
  obtain ⟨tstar, htstar_mem, htstar_eq⟩ :=
    intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1) hcoord_cont1 hpi_mem
  have hR0_zero : rmspropOutsideR E (1 / 2) 0 0 (θ_tilde tstar) = 0 := by
    rw [rmspropOutsideR_def, rawExpAvg_zero, hp1 0]
    simp only [↓reduceIte]
    change Real.sqrt ((1 - 1 / 2) * (Real.cos (coord tstar)) ^ 2) = 0
    rw [htstar_eq, Real.cos_pi_div_two]; norm_num
  have htstar_hor : tstar ∈ Icc (0 : ℝ) (((N + 1 : ℕ) : ℝ) * (1 / 2)) := by
    rw [hN]; constructor <;> linarith [htstar_mem.1, htstar_mem.2]
  have hnot_ass :
      ¬ RMSPropOutsideAssumptions E (1 / 2) 10 (1 / 2) (1 / 2) 100 1 1 1 (1 / 20) θ_tilde := by
    intro hAss
    have hle := hAss.r_lower 0 (Nat.zero_le _) 0 tstar htstar_hor
    rw [hR0_zero] at hle; norm_num at hle
  have hnot_cont : ¬ ContinuousOn (fun t ↦ (rmspropOutsideR E (1 / 2) 0 0 (θ_tilde t))⁻¹)
      (Icc (1 / 2 : ℝ) 1) := by
    intro hcont
    obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨1 / 2, left_mem_Icc.mpr (by norm_num)⟩ hcont
    set B : ℝ := (rmspropOutsideR E (1 / 2) 0 0 (θ_tilde t_max))⁻¹
    set M : ℝ := max B 1 + 1
    have hM_pos : 0 < M := by dsimp only [M]; linarith [le_max_right B (1 : ℝ)]
    set δ : ℝ := min (1 / 8 : ℝ) (1 / (2 * M))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_le_eighth : δ ≤ 1 / 8 := min_le_left _ _
    have hδ_le_inv : δ ≤ 1 / (2 * M) := min_le_right _ _
    have hmem_δ : Real.pi / 2 + δ ∈ Icc (coord (1 / 2)) (coord 1) :=
      ⟨by linarith [hcoord_half.2], by linarith [hcoord_one]⟩
    obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ :=
      intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1) hcoord_cont1 hmem_δ
    have hR0_t1 : rmspropOutsideR E (1 / 2) 0 0 (θ_tilde t₁) =
        Real.sqrt (1 / 2) * Real.sin δ := by
      rw [rmspropOutsideR_def, rawExpAvg_zero, hp1 0]
      simp only [↓reduceIte]
      change Real.sqrt ((1 - 1 / 2) * (Real.cos (coord t₁)) ^ 2) = _
      rw [ht₁_eq, add_comm, Real.cos_add_pi_div_two,
        show (1 - (1 / 2 : ℝ)) * (-Real.sin δ) ^ 2 = (1 / 2 : ℝ) * (Real.sin δ) ^ 2 by ring,
        Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi hδ_pos.le
          (by linarith [Real.pi_gt_three]))]
    have hsin_pos : 0 < Real.sin δ :=
      Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_gt_three])
    have hsin_le : Real.sin δ ≤ δ := Real.sin_le hδ_pos.le
    have hsqrt_le : Real.sqrt (1 / 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; norm_num
    have hR0_pos : 0 < rmspropOutsideR E (1 / 2) 0 0 (θ_tilde t₁) := by
      rw [hR0_t1]; exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) hsin_pos
    have hR0_lt : rmspropOutsideR E (1 / 2) 0 0 (θ_tilde t₁) < 1 / M := by
      rw [hR0_t1]
      calc Real.sqrt (1 / 2) * Real.sin δ ≤ 1 * δ :=
            mul_le_mul hsqrt_le hsin_le hsin_pos.le zero_le_one
        _ = δ := one_mul δ
        _ ≤ 1 / (2 * M) := hδ_le_inv
        _ < 1 / M := by
            rw [div_lt_div_iff₀ (by positivity) hM_pos]; linarith
    have hinv_gt : M < (rmspropOutsideR E (1 / 2) 0 0 (θ_tilde t₁))⁻¹ := by
      rw [lt_inv_comm₀ hM_pos hR0_pos]
      simpa [one_div] using hR0_lt
    have hle_B : (rmspropOutsideR E (1 / 2) 0 0 (θ_tilde t₁))⁻¹ ≤ B := ht_max ht₁_mem
    have hB_lt_M : B < M := by dsimp only [M]; linarith [le_max_left B (1 : ℝ)]
    linarith
  exact ⟨hSmooth, θ_tilde, hODE_on, hgrid_R, hgrid_traj, hgrid_alg,
    ⟨tstar, htstar_hor, hR0_zero⟩, hnot_ass, hnot_cont⟩

end Papers.arxiv_2309_00079
