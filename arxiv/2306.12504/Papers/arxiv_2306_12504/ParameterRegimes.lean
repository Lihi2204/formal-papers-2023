module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rossen Nenov, Dang-Khoa Nguyen, Peter
   Balazs, Radu Ioan Bot, "Accelerated Griffin-Lim algorithm: A fast and provably converging
   numerical method for phase retrieval", arXiv:2306.12504, https://arxiv.org/abs/2306.12504.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Parallelogram Identity and Parameter Regimes

This module formalizes the generalized parallelogram identity for real and complex inner product
spaces, the admissible parameter regimes for the Accelerated Griffin-Lim algorithm (AGLA), and the
auxiliary algebraic inequalities used in energy descent and step-length summability estimates.

## Main declarations

- `generalized_parallelogram`, `generalized_parallelogram_real`,
  `generalized_parallelogram_complex`: generalized parallelogram identity for real-scalar linear
  combinations in real and complex inner product spaces.
- `BetaGammaCond`, `AlphaUpperBound`, `AlphaCond`, `AlphaPosCond`: admissible parameter regime
  predicates and upper bound on `α` in terms of `β` and `γ`.
- `k1Case1`, `k2Case1`, `k1Case2`, `k2Case2`: descent coefficients in the cases `0 < γ ≤ 1` and
  `1 < γ < 2`.
- `lem_para_case1`, `lem_para_case1_nonneg`, `lem_para_case1_exists`, `lem_para_case2`,
  `lem_para_case2_nonneg`, `lem_para_case2_exists`: separation and positivity guarantees for the
  descent coefficients.
- `lem_ABC`, `lem_ABC_nonneg`, `lem_ABC_of_nonneg`: weighted AM-GM quadratic inequality.

## Source correspondence

- Generalized parallelogram identity (Section 3, equation `Star`):
  `generalized_parallelogram_real`, `generalized_parallelogram_complex`.
- Parameter regime conditions (Theorem `thm:Main`, equations `cond1` and `cond`):
  `BetaGammaCond`, `AlphaUpperBound`, `AlphaCond`, `AlphaPosCond`.
- Descent coefficient positivity and ordering (Appendix, Lemma `lem:para`):
  `lem_para_case1`, `lem_para_case2`, and non-negative `α` extensions.
- Weighted AM-GM inequality (Appendix, Lemma `lem:ABC`):
  `lem_ABC`, `lem_ABC_nonneg`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_12504

open scoped InnerProductSpace

section GeneralizedParallelogram

/-- Generalized parallelogram identity for a real-scalar linear combination
`(τ : 𝕜) • a + (σ : 𝕜) • b` in an inner product space over an `RCLike` scalar field `𝕜`. -/
theorem generalized_parallelogram {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (a b : E) (τ σ : ℝ) :
    ‖(τ : 𝕜) • a + (σ : 𝕜) • b‖ ^ 2 =
      (τ + σ) * τ * ‖a‖ ^ 2 + (τ + σ) * σ * ‖b‖ ^ 2 - τ * σ * ‖a - b‖ ^ 2 := by
  have h1 : ‖(τ : 𝕜) • a‖ ^ 2 = τ ^ 2 * ‖a‖ ^ 2 := by
    rw [norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]
  have h2 : ‖(σ : 𝕜) • b‖ ^ 2 = σ ^ 2 * ‖b‖ ^ 2 := by
    rw [norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]
  have h3 : RCLike.re ⟪(τ : 𝕜) • a, (σ : 𝕜) • b⟫_𝕜 = τ * σ * RCLike.re ⟪a, b⟫_𝕜 := by
    rw [inner_smul_left, inner_smul_right, RCLike.conj_ofReal, RCLike.re_ofReal_mul,
      RCLike.re_ofReal_mul]
    ring
  have hsub : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * RCLike.re ⟪a, b⟫_𝕜 + ‖b‖ ^ 2 :=
    norm_sub_sq a b
  rw [norm_add_sq (𝕜 := 𝕜), h1, h2, h3, hsub]
  ring

/-- Generalized parallelogram identity in a real inner product space. -/
theorem generalized_parallelogram_real {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b : E) (τ σ : ℝ) :
    ‖τ • a + σ • b‖ ^ 2 =
      (τ + σ) * τ * ‖a‖ ^ 2 + (τ + σ) * σ * ‖b‖ ^ 2 - τ * σ * ‖a - b‖ ^ 2 :=
  generalized_parallelogram (𝕜 := ℝ) a b τ σ

/-- Generalized parallelogram identity in a complex inner product space for real scalars. -/
theorem generalized_parallelogram_complex {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℂ E] (a b : E) (τ σ : ℝ) :
    ‖(τ : ℂ) • a + (σ : ℂ) • b‖ ^ 2 =
      (τ + σ) * τ * ‖a‖ ^ 2 + (τ + σ) * σ * ‖b‖ ^ 2 - τ * σ * ‖a - b‖ ^ 2 :=
  generalized_parallelogram (𝕜 := ℂ) a b τ σ

end GeneralizedParallelogram

section ParameterConditions

/-- Admissibility condition on the relaxation parameters `β` and `γ`. -/
def BetaGammaCond (β γ : ℝ) : Prop :=
  0 < γ ∧ γ < 2 ∧ 0 ≤ 2 * β * |1 - γ| ∧ 2 * β * |1 - γ| < 2 - γ

/-- Unfolding characterization of `BetaGammaCond`. -/
theorem betaGammaCond_def (β γ : ℝ) :
    BetaGammaCond β γ ↔ 0 < γ ∧ γ < 2 ∧ 0 ≤ 2 * β * |1 - γ| ∧ 2 * β * |1 - γ| < 2 - γ :=
  Iff.rfl

/-- For `γ = 1`, `BetaGammaCond β 1` holds for every real `β`. -/
theorem betaGammaCond_one (β : ℝ) : BetaGammaCond β 1 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · simp
  · simp

/-- Simplification of `BetaGammaCond` at `γ = 1`. -/
@[simp, grind =]
theorem betaGammaCond_one_iff (β : ℝ) : BetaGammaCond β 1 ↔ True :=
  iff_true_intro (betaGammaCond_one β)

/-- Characterization of `BetaGammaCond` when `γ < 1`. -/
@[simp, grind =]
theorem betaGammaCond_lt_one_iff (β : ℝ) {γ : ℝ} (hγ : γ < 1) :
    BetaGammaCond β γ ↔ 0 < γ ∧ 0 ≤ β ∧ 2 * β * (1 - γ) < 2 - γ := by
  have h1 : 0 < 1 - γ := sub_pos.mpr hγ
  rw [betaGammaCond_def, abs_of_pos h1]
  constructor
  · rintro ⟨hγ0, -, hβ0, hβ1⟩
    refine ⟨hγ0, ?_, hβ1⟩
    nlinarith
  · rintro ⟨hγ0, hβ0, hβ1⟩
    refine ⟨hγ0, by linarith, ?_, hβ1⟩
    positivity

/-- Characterization of `BetaGammaCond` when `1 < γ`. -/
@[simp, grind =]
theorem betaGammaCond_gt_one_iff (β : ℝ) {γ : ℝ} (hγ : 1 < γ) :
    BetaGammaCond β γ ↔ γ < 2 ∧ 0 ≤ β ∧ 2 * β * (γ - 1) < 2 - γ := by
  have h1 : 1 - γ < 0 := sub_neg.mpr hγ
  have habs : |1 - γ| = γ - 1 := by rw [abs_of_neg h1]; ring
  rw [betaGammaCond_def, habs]
  constructor
  · rintro ⟨-, hγ2, hβ0, hβ1⟩
    refine ⟨hγ2, ?_, hβ1⟩
    nlinarith
  · rintro ⟨hγ2, hβ0, hβ1⟩
    refine ⟨by linarith, hγ2, ?_, hβ1⟩
    positivity

/-- Whenever `BetaGammaCond β γ` holds with `γ ≠ 1`, the parameter `β` is non-negative. -/
theorem betaGammaCond_nonneg_beta {β γ : ℝ} (h : BetaGammaCond β γ) (hγ : γ ≠ 1) : 0 ≤ β := by
  rcases lt_or_gt_of_ne hγ with hlt | hgt
  · exact ((betaGammaCond_lt_one_iff β hlt).mp h).2.1
  · exact ((betaGammaCond_gt_one_iff β hgt).mp h).2.1

/-- Upper bound on the inertial parameter `α` as a function of `β` and `γ`. -/
noncomputable def AlphaUpperBound (β γ : ℝ) : ℝ :=
  if γ ≤ 1 then (1 - 1 / γ) * β + 1 / γ - 1 / 2 else 1 / (2 * β * (γ - 1) + γ) - 1 / 2

/-- Definitional unfolding of `AlphaUpperBound`. -/
theorem alphaUpperBound_def (β γ : ℝ) :
    AlphaUpperBound β γ =
      if γ ≤ 1 then (1 - 1 / γ) * β + 1 / γ - 1 / 2 else 1 / (2 * β * (γ - 1) + γ) - 1 / 2 :=
  rfl

/-- Evaluation of `AlphaUpperBound` in the regime `γ ≤ 1`. -/
@[simp, grind =]
theorem alphaUpperBound_le_one (β : ℝ) {γ : ℝ} (hγ : γ ≤ 1) :
    AlphaUpperBound β γ = (1 - 1 / γ) * β + 1 / γ - 1 / 2 := by
  rw [AlphaUpperBound, ite_eq_left_iff]
  intro h
  exact absurd hγ h

/-- Evaluation of `AlphaUpperBound` in the regime `1 < γ`. -/
@[simp, grind =]
theorem alphaUpperBound_gt_one (β : ℝ) {γ : ℝ} (hγ : 1 < γ) :
    AlphaUpperBound β γ = 1 / (2 * β * (γ - 1) + γ) - 1 / 2 := by
  rw [AlphaUpperBound, ite_eq_right_iff]
  intro h
  exact absurd h (not_le_of_gt hγ)

/-- At `γ = 1`, `AlphaUpperBound β 1` simplifies to `1 / 2` independently of `β`. -/
theorem alphaUpperBound_one (β : ℝ) : AlphaUpperBound β 1 = 1 / 2 := by
  rw [alphaUpperBound_le_one β le_rfl]
  ring

/-- Under `BetaGammaCond β γ`, the upper bound `AlphaUpperBound β γ` is strictly positive. -/
theorem alphaUpperBound_pos_of_betaGammaCond {β γ : ℝ} (h : BetaGammaCond β γ) :
    0 < AlphaUpperBound β γ := by
  rcases h with ⟨hγ0, hγ2, hβ0, hβ1⟩
  by_cases hγ1 : γ ≤ 1
  · rw [alphaUpperBound_le_one β hγ1]
    have habs : |1 - γ| = 1 - γ := abs_of_nonneg (sub_nonneg.mpr hγ1)
    rw [habs] at hβ1
    have hmul : 0 < 2 * γ * ((1 - 1 / γ) * β + 1 / γ - 1 / 2) := by
      have hid : 2 * γ * ((1 - 1 / γ) * β + 1 / γ - 1 / 2) = 2 - γ - 2 * β * (1 - γ) := by
        field_simp
        ring
      rw [hid]
      linarith
    have h2γ : 0 < 2 * γ := by positivity
    nlinarith
  · have h1γ : 1 < γ := lt_of_not_ge hγ1
    rw [alphaUpperBound_gt_one β h1γ]
    have habs : |1 - γ| = γ - 1 := by
      rw [abs_of_neg (sub_neg.mpr h1γ)]
      ring
    rw [habs] at hβ0 hβ1
    have hden_pos : 0 < 2 * β * (γ - 1) + γ := by linarith
    have hden_lt : 2 * β * (γ - 1) + γ < 2 := by linarith
    have hdiv : (1 : ℝ) / 2 < 1 / (2 * β * (γ - 1) + γ) := by
      rw [one_div_lt_one_div (by norm_num) hden_pos]
      exact hden_lt
    linarith

/-- Non-negative inertial parameter condition `0 ≤ α < AlphaUpperBound β γ`. -/
def AlphaCond (α β γ : ℝ) : Prop :=
  0 ≤ α ∧ α < AlphaUpperBound β γ

/-- Unfolding characterization of `AlphaCond`. -/
theorem alphaCond_def (α β γ : ℝ) : AlphaCond α β γ ↔ 0 ≤ α ∧ α < AlphaUpperBound β γ :=
  Iff.rfl

/-- Characterization of `AlphaCond` when `γ ≤ 1`. -/
theorem alphaCond_le_one_iff (α β : ℝ) {γ : ℝ} (hγ : γ ≤ 1) :
    AlphaCond α β γ ↔ 0 ≤ α ∧ α < (1 - 1 / γ) * β + 1 / γ - 1 / 2 := by
  rw [alphaCond_def, alphaUpperBound_le_one β hγ]

/-- Characterization of `AlphaCond` when `γ < 1`. -/
@[simp, grind =]
theorem alphaCond_lt_one_iff (α β : ℝ) {γ : ℝ} (hγ : γ < 1) :
    AlphaCond α β γ ↔ 0 ≤ α ∧ α < (1 - 1 / γ) * β + 1 / γ - 1 / 2 :=
  alphaCond_le_one_iff α β hγ.le

/-- Characterization of `AlphaCond` when `1 < γ`. -/
@[simp, grind =]
theorem alphaCond_gt_one_iff (α β : ℝ) {γ : ℝ} (hγ : 1 < γ) :
    AlphaCond α β γ ↔ 0 ≤ α ∧ α < 1 / (2 * β * (γ - 1) + γ) - 1 / 2 := by
  rw [alphaCond_def, alphaUpperBound_gt_one β hγ]

/-- Characterization of `AlphaCond` at `γ = 1`. -/
@[simp, grind =]
theorem alphaCond_one_iff (α β : ℝ) : AlphaCond α β 1 ↔ 0 ≤ α ∧ α < 1 / 2 := by
  rw [alphaCond_def, alphaUpperBound_one β]

/-- Strictly positive inertial parameter condition `0 < α < AlphaUpperBound β γ`. -/
def AlphaPosCond (α β γ : ℝ) : Prop :=
  0 < α ∧ α < AlphaUpperBound β γ

/-- Unfolding characterization of `AlphaPosCond`. -/
theorem alphaPosCond_def (α β γ : ℝ) : AlphaPosCond α β γ ↔ 0 < α ∧ α < AlphaUpperBound β γ :=
  Iff.rfl

/-- Characterization of `AlphaPosCond` when `γ ≤ 1`. -/
theorem alphaPosCond_le_one_iff (α β : ℝ) {γ : ℝ} (hγ : γ ≤ 1) :
    AlphaPosCond α β γ ↔ 0 < α ∧ α < (1 - 1 / γ) * β + 1 / γ - 1 / 2 := by
  rw [alphaPosCond_def, alphaUpperBound_le_one β hγ]

/-- Characterization of `AlphaPosCond` when `γ < 1`. -/
@[simp, grind =]
theorem alphaPosCond_lt_one_iff (α β : ℝ) {γ : ℝ} (hγ : γ < 1) :
    AlphaPosCond α β γ ↔ 0 < α ∧ α < (1 - 1 / γ) * β + 1 / γ - 1 / 2 :=
  alphaPosCond_le_one_iff α β hγ.le

/-- Characterization of `AlphaPosCond` when `1 < γ`. -/
@[simp, grind =]
theorem alphaPosCond_gt_one_iff (α β : ℝ) {γ : ℝ} (hγ : 1 < γ) :
    AlphaPosCond α β γ ↔ 0 < α ∧ α < 1 / (2 * β * (γ - 1) + γ) - 1 / 2 := by
  rw [alphaPosCond_def, alphaUpperBound_gt_one β hγ]

/-- Characterization of `AlphaPosCond` at `γ = 1`. -/
@[simp, grind =]
theorem alphaPosCond_one_iff (α β : ℝ) : AlphaPosCond α β 1 ↔ 0 < α ∧ α < 1 / 2 := by
  rw [alphaPosCond_def, alphaUpperBound_one β]

/-- `AlphaPosCond` implies `AlphaCond`. -/
theorem AlphaPosCond.alphaCond {α β γ : ℝ} (h : AlphaPosCond α β γ) : AlphaCond α β γ :=
  ⟨h.1.le, h.2⟩

end ParameterConditions

section DescentConstants

/-- Leading descent coefficient in the regime `0 < γ ≤ 1`. -/
noncomputable def k1Case1 (α β γ : ℝ) : ℝ :=
  (1 - γ) / γ * (1 + 2 * α + α ^ 2 - β - α * β) + 1 / γ * (1 - α - α ^ 2)

/-- Trailing descent coefficient in the regime `0 < γ ≤ 1`. -/
noncomputable def k2Case1 (α β γ : ℝ) : ℝ :=
  (1 - γ) / γ * (α ^ 2 + β - α * β) + 1 / γ * (α - α ^ 2)

/-- Leading descent coefficient in the regime `1 < γ < 2`. -/
noncomputable def k1Case2 (α β γ : ℝ) : ℝ :=
  (1 - γ) / γ * (1 + 2 * α + α ^ 2 + β + α * β) + 1 / γ * (1 - α - α ^ 2)

/-- Trailing descent coefficient in the regime `1 < γ < 2`. -/
noncomputable def k2Case2 (α β γ : ℝ) : ℝ :=
  (1 - γ) / γ * (α ^ 2 - β - 3 * α * β) + 1 / γ * (α - α ^ 2)

/-- Definitional unfolding of `k1Case1`. -/
theorem k1Case1_def (α β γ : ℝ) :
    k1Case1 α β γ =
      (1 - γ) / γ * (1 + 2 * α + α ^ 2 - β - α * β) + 1 / γ * (1 - α - α ^ 2) :=
  rfl

/-- Definitional unfolding of `k2Case1`. -/
theorem k2Case1_def (α β γ : ℝ) :
    k2Case1 α β γ = (1 - γ) / γ * (α ^ 2 + β - α * β) + 1 / γ * (α - α ^ 2) :=
  rfl

/-- Definitional unfolding of `k1Case2`. -/
theorem k1Case2_def (α β γ : ℝ) :
    k1Case2 α β γ =
      (1 - γ) / γ * (1 + 2 * α + α ^ 2 + β + α * β) + 1 / γ * (1 - α - α ^ 2) :=
  rfl

/-- Definitional unfolding of `k2Case2`. -/
theorem k2Case2_def (α β γ : ℝ) :
    k2Case2 α β γ = (1 - γ) / γ * (α ^ 2 - β - 3 * α * β) + 1 / γ * (α - α ^ 2) :=
  rfl

private theorem case1_ub_pos {β γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hβ1 : 2 * β * |1 - γ| < 2 - γ) :
    0 < (1 - 1 / γ) * β + 1 / γ - 1 / 2 := by
  have habs : |1 - γ| = 1 - γ := abs_of_nonneg (sub_nonneg.mpr hγ1)
  rw [habs] at hβ1
  have hid : 2 * γ * ((1 - 1 / γ) * β + 1 / γ - 1 / 2) = 2 - γ - 2 * β * (1 - γ) := by
    field_simp
    ring
  have hmul : 0 < 2 * γ * ((1 - 1 / γ) * β + 1 / γ - 1 / 2) := by
    rw [hid]
    linarith
  have h2γ : 0 < 2 * γ := by positivity
  nlinarith

private theorem case1_of_theta {β γ θ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hβ0 : 0 ≤ 2 * β * |1 - γ|) (hβ1 : 2 * β * |1 - γ| < 2 - γ) (hθ1 : θ < 1) :
    let ub := (1 - 1 / γ) * β + 1 / γ - 1 / 2
    k1Case1 (θ * ub) β γ > k2Case1 (θ * ub) β γ ∧
      0 ≤ (1 - γ) * β ∧
      0 < 1 - (1 - γ) * β - γ * (θ * ub) ∧
      γ * k2Case1 (θ * ub) β γ =
        θ * ub * (1 - (1 - γ) * β - γ * (θ * ub)) + (1 - γ) * β := by
  intro ub
  have habs : |1 - γ| = 1 - γ := abs_of_nonneg (sub_nonneg.mpr hγ1)
  rw [habs] at hβ0 hβ1
  have hu_nonneg : 0 ≤ (1 - γ) * β := by linarith
  have hub_gap : 0 < 2 - γ - 2 * ((1 - γ) * β) := by linarith
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hub_mul : 2 * γ * ub = 2 - γ - 2 * ((1 - γ) * β) := by
    dsimp [ub]
    field_simp
    ring
  have hdiff_id :
      γ * (k1Case1 (θ * ub) β γ - k2Case1 (θ * ub) β γ) =
        (2 - γ - 2 * ((1 - γ) * β)) * (1 - θ) := by
    have hraw :
        γ * (k1Case1 (θ * ub) β γ - k2Case1 (θ * ub) β γ) =
          2 - γ - 2 * ((1 - γ) * β) - θ * (2 * γ * ub) := by
      unfold k1Case1 k2Case1
      field_simp
      ring
    rw [hraw, hub_mul]
    ring
  have hdiff_pos : 0 < γ * (k1Case1 (θ * ub) β γ - k2Case1 (θ * ub) β γ) := by
    rw [hdiff_id]
    exact mul_pos hub_gap h1θ
  have hk1_gt_k2 : k1Case1 (θ * ub) β γ > k2Case1 (θ * ub) β γ := by nlinarith
  have hlin_id :
      2 * (1 - (1 - γ) * β - γ * (θ * ub)) = (2 - γ - 2 * ((1 - γ) * β)) * (1 - θ) + γ := by
    have hraw :
        2 * (1 - (1 - γ) * β - γ * (θ * ub)) =
          2 - 2 * ((1 - γ) * β) - θ * (2 * γ * ub) := by
      ring
    rw [hraw, hub_mul]
    ring
  have hlin_pos : 0 < 1 - (1 - γ) * β - γ * (θ * ub) := by
    have hpos : 0 < (2 - γ - 2 * ((1 - γ) * β)) * (1 - θ) + γ :=
      add_pos (mul_pos hub_gap h1θ) hγ0
    linarith
  have hk2_id :
      γ * k2Case1 (θ * ub) β γ =
        θ * ub * (1 - (1 - γ) * β - γ * (θ * ub)) + (1 - γ) * β := by
    unfold k2Case1
    field_simp
    ring
  exact ⟨hk1_gt_k2, hu_nonneg, hlin_pos, hk2_id⟩

/-- In the regime `0 < γ ≤ 1` with `0 < α`, the descent constants satisfy
`k1Case1 > k2Case1 > 0`. -/
theorem lem_para_case1 {α β γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hβ0 : 0 ≤ 2 * β * |1 - γ|) (hβ1 : 2 * β * |1 - γ| < 2 - γ)
    (hα0 : 0 < α) (hα1 : α < (1 - 1 / γ) * β + 1 / γ - 1 / 2) :
    k1Case1 α β γ > k2Case1 α β γ ∧ k2Case1 α β γ > 0 := by
  set ub : ℝ := (1 - 1 / γ) * β + 1 / γ - 1 / 2
  have hub : 0 < ub := case1_ub_pos hγ0 hγ1 hβ1
  set θ : ℝ := α / ub
  have hθ0 : 0 < θ := div_pos hα0 hub
  have hθ1 : θ < 1 := (div_lt_one hub).mpr hα1
  have hα_eq : θ * ub = α := div_mul_cancel₀ α hub.ne'
  obtain ⟨hk1_gt_k2, hu_nonneg, hlin_pos, hk2_id⟩ :=
    case1_of_theta hγ0 hγ1 hβ0 hβ1 hθ1
  rw [hα_eq] at hk1_gt_k2 hlin_pos hk2_id
  have hprod_pos : 0 < α * (1 - (1 - γ) * β - γ * α) := mul_pos hα0 hlin_pos
  have hk2_pos : 0 < γ * k2Case1 α β γ := by
    rw [hk2_id]
    linarith
  exact ⟨hk1_gt_k2, by nlinarith⟩

/-- Non-negative `α` version of the descent coefficient inequalities in the regime `0 < γ ≤ 1`. -/
theorem lem_para_case1_nonneg {α β γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hβ0 : 0 ≤ 2 * β * |1 - γ|) (hβ1 : 2 * β * |1 - γ| < 2 - γ)
    (hα0 : 0 ≤ α) (hα1 : α < (1 - 1 / γ) * β + 1 / γ - 1 / 2) :
    k1Case1 α β γ > k2Case1 α β γ ∧ k2Case1 α β γ ≥ 0 := by
  set ub : ℝ := (1 - 1 / γ) * β + 1 / γ - 1 / 2
  have hub : 0 < ub := case1_ub_pos hγ0 hγ1 hβ1
  set θ : ℝ := α / ub
  have hθ0 : 0 ≤ θ := div_nonneg hα0 hub.le
  have hθ1 : θ < 1 := (div_lt_one hub).mpr hα1
  have hα_eq : θ * ub = α := div_mul_cancel₀ α hub.ne'
  obtain ⟨hk1_gt_k2, hu_nonneg, hlin_pos, hk2_id⟩ :=
    case1_of_theta hγ0 hγ1 hβ0 hβ1 hθ1
  have hprod_nonneg : 0 ≤ θ * ub * (1 - (1 - γ) * β - γ * (θ * ub)) :=
    mul_nonneg (mul_nonneg hθ0 hub.le) hlin_pos.le
  rw [hα_eq] at hk1_gt_k2 hprod_nonneg hk2_id
  have hk2_nonneg : 0 ≤ γ * k2Case1 α β γ := by
    rw [hk2_id]
    linarith
  exact ⟨hk1_gt_k2, by nlinarith⟩

/-- Existence of strictly positive descent constants `K1 > K2 > 0` dominating `k2Case1` when `0 ≤ α`
and `0 < γ ≤ 1`. -/
theorem lem_para_case1_exists {α β γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hβ0 : 0 ≤ 2 * β * |1 - γ|) (hβ1 : 2 * β * |1 - γ| < 2 - γ)
    (hα0 : 0 ≤ α) (hα1 : α < (1 - 1 / γ) * β + 1 / γ - 1 / 2) :
    ∃ K1 K2 : ℝ, K1 > K2 ∧ K2 > 0 ∧ K1 = k1Case1 α β γ ∧ k2Case1 α β γ ≤ K2 := by
  obtain ⟨hk1_gt_k2, hk2_nonneg⟩ := lem_para_case1_nonneg hγ0 hγ1 hβ0 hβ1 hα0 hα1
  refine ⟨k1Case1 α β γ, (k1Case1 α β γ + k2Case1 α β γ) / 2, ?_, ?_, rfl, ?_⟩ <;> linarith

private theorem case2_ub_pos {β γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2)
    (hβ0 : 0 ≤ 2 * β * |1 - γ|) (hβ1 : 2 * β * |1 - γ| < 2 - γ) :
    0 < 1 / (2 * β * (γ - 1) + γ) - 1 / 2 := by
  by_cases hβ : β = 0
  · subst hβ
    have hγ0 : 0 < γ := lt_trans zero_lt_one hγ1
    have hdiv : (1 : ℝ) / 2 < 1 / (2 * 0 * (γ - 1) + γ) := by
      rw [mul_zero, zero_mul, zero_add, one_div_lt_one_div (by norm_num) hγ0]
      exact hγ2
    linarith
  · have habs : |1 - γ| = γ - 1 := by
      rw [abs_of_neg (sub_neg.mpr hγ1)]
      ring
    rw [habs] at hβ0 hβ1
    have hden_pos : 0 < 2 * β * (γ - 1) + γ := by linarith
    have hden_lt : 2 * β * (γ - 1) + γ < 2 := by linarith
    have hdiv : (1 : ℝ) / 2 < 1 / (2 * β * (γ - 1) + γ) := by
      rw [one_div_lt_one_div (by norm_num) hden_pos]
      exact hden_lt
    linarith

private theorem case2_of_theta {β γ θ : ℝ} (hγ1 : 1 < γ)
    (hβ0 : 0 ≤ 2 * β * |1 - γ|) (hβ1 : 2 * β * |1 - γ| < 2 - γ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    let ub := 1 / (2 * β * (γ - 1) + γ) - 1 / 2
    k1Case2 (θ * ub) β γ > k2Case2 (θ * ub) β γ ∧
      0 ≤ (γ - 1) * β ∧
      0 < 1 + 3 * ((γ - 1) * β) - γ * (θ * ub) ∧
      γ * k2Case2 (θ * ub) β γ =
        θ * ub * (1 + 3 * ((γ - 1) * β) - γ * (θ * ub)) + (γ - 1) * β := by
  intro ub
  have habs : |1 - γ| = γ - 1 := by
    rw [abs_of_neg (sub_neg.mpr hγ1)]
    ring
  rw [habs] at hβ0 hβ1
  have hu_nonneg : 0 ≤ (γ - 1) * β := by linarith
  have hden_pos : 0 < 2 * β * (γ - 1) + γ := by linarith
  have hub_gap : 0 < 2 - γ - 2 * β * (γ - 1) := by linarith
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hγ0 : γ ≠ 0 := by linarith
  have hub_mul : 2 * (2 * β * (γ - 1) + γ) * ub = 2 - γ - 2 * β * (γ - 1) := by
    dsimp [ub]
    rw [mul_sub, mul_assoc 2 _ _, mul_one_div_cancel hden_pos.ne']
    ring
  have hdiff_id :
      γ * (k1Case2 (θ * ub) β γ - k2Case2 (θ * ub) β γ) =
        (2 - γ - 2 * β * (γ - 1)) * (1 - θ) := by
    have hraw :
        γ * (k1Case2 (θ * ub) β γ - k2Case2 (θ * ub) β γ) =
          2 - γ - 2 * β * (γ - 1) - θ * (2 * (2 * β * (γ - 1) + γ) * ub) := by
      unfold k1Case2 k2Case2
      field_simp
      ring
    rw [hraw, hub_mul]
    ring
  have hdiff_pos : 0 < γ * (k1Case2 (θ * ub) β γ - k2Case2 (θ * ub) β γ) := by
    rw [hdiff_id]
    exact mul_pos hub_gap h1θ
  have hk1_gt_k2 : k1Case2 (θ * ub) β γ > k2Case2 (θ * ub) β γ := by nlinarith
  have hub_nonneg : 0 ≤ ub := by
    have h2den : 0 < 2 * (2 * β * (γ - 1) + γ) := by positivity
    nlinarith
  have hγα_le : 2 * γ * (θ * ub) ≤ 2 * (2 * β * (γ - 1) + γ) * (θ * ub) := by
    have hdiff :
        2 * (2 * β * (γ - 1) + γ) * (θ * ub) - 2 * γ * (θ * ub) =
          4 * ((γ - 1) * β) * (θ * ub) := by
      ring
    have hnonneg : 0 ≤ 4 * ((γ - 1) * β) * (θ * ub) := by positivity
    linarith
  have hgap_lt_one : 2 - γ - 2 * β * (γ - 1) < 1 := by linarith
  have hprod_lt_one : θ * (2 - γ - 2 * β * (γ - 1)) < 1 := by
    have h1 : θ * (2 - γ - 2 * β * (γ - 1)) < 1 * (2 - γ - 2 * β * (γ - 1)) :=
      mul_lt_mul_of_pos_right hθ1 hub_gap
    linarith
  have hmul_eq : 2 * (2 * β * (γ - 1) + γ) * (θ * ub) = θ * (2 - γ - 2 * β * (γ - 1)) := by
    calc
      2 * (2 * β * (γ - 1) + γ) * (θ * ub) = θ * (2 * (2 * β * (γ - 1) + γ) * ub) := by ring
      _ = θ * (2 - γ - 2 * β * (γ - 1)) := by rw [hub_mul]
  have hlin_pos : 0 < 1 + 3 * ((γ - 1) * β) - γ * (θ * ub) := by linarith
  have hk2_id :
      γ * k2Case2 (θ * ub) β γ =
        θ * ub * (1 + 3 * ((γ - 1) * β) - γ * (θ * ub)) + (γ - 1) * β := by
    unfold k2Case2
    field_simp
    ring
  exact ⟨hk1_gt_k2, hu_nonneg, hlin_pos, hk2_id⟩

/-- In the regime `1 < γ < 2` with `0 < α`, the descent constants satisfy
`k1Case2 > k2Case2 > 0`. -/
theorem lem_para_case2 {α β γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2)
    (hβ0 : 0 ≤ 2 * β * |1 - γ|) (hβ1 : 2 * β * |1 - γ| < 2 - γ)
    (hα0 : 0 < α) (hα1 : α < 1 / (2 * β * (γ - 1) + γ) - 1 / 2) :
    k1Case2 α β γ > k2Case2 α β γ ∧ k2Case2 α β γ > 0 := by
  set ub : ℝ := 1 / (2 * β * (γ - 1) + γ) - 1 / 2
  have hub : 0 < ub := case2_ub_pos hγ1 hγ2 hβ0 hβ1
  set θ : ℝ := α / ub
  have hθ0 : 0 < θ := div_pos hα0 hub
  have hθ1 : θ < 1 := (div_lt_one hub).mpr hα1
  have hα_eq : θ * ub = α := div_mul_cancel₀ α hub.ne'
  obtain ⟨hk1_gt_k2, hu_nonneg, hlin_pos, hk2_id⟩ :=
    case2_of_theta hγ1 hβ0 hβ1 hθ0.le hθ1
  rw [hα_eq] at hk1_gt_k2 hlin_pos hk2_id
  have hprod_pos : 0 < α * (1 + 3 * ((γ - 1) * β) - γ * α) := mul_pos hα0 hlin_pos
  have hk2_pos : 0 < γ * k2Case2 α β γ := by
    rw [hk2_id]
    linarith
  exact ⟨hk1_gt_k2, by nlinarith⟩

/-- Non-negative `α` version of the descent coefficient inequalities in the regime `1 < γ < 2`. -/
theorem lem_para_case2_nonneg {α β γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2)
    (hβ0 : 0 ≤ 2 * β * |1 - γ|) (hβ1 : 2 * β * |1 - γ| < 2 - γ)
    (hα0 : 0 ≤ α) (hα1 : α < 1 / (2 * β * (γ - 1) + γ) - 1 / 2) :
    k1Case2 α β γ > k2Case2 α β γ ∧ k2Case2 α β γ ≥ 0 := by
  set ub : ℝ := 1 / (2 * β * (γ - 1) + γ) - 1 / 2
  have hub : 0 < ub := case2_ub_pos hγ1 hγ2 hβ0 hβ1
  set θ : ℝ := α / ub
  have hθ0 : 0 ≤ θ := div_nonneg hα0 hub.le
  have hθ1 : θ < 1 := (div_lt_one hub).mpr hα1
  have hα_eq : θ * ub = α := div_mul_cancel₀ α hub.ne'
  obtain ⟨hk1_gt_k2, hu_nonneg, hlin_pos, hk2_id⟩ :=
    case2_of_theta hγ1 hβ0 hβ1 hθ0 hθ1
  have hprod_nonneg : 0 ≤ θ * ub * (1 + 3 * ((γ - 1) * β) - γ * (θ * ub)) :=
    mul_nonneg (mul_nonneg hθ0 hub.le) hlin_pos.le
  rw [hα_eq] at hk1_gt_k2 hprod_nonneg hk2_id
  have hk2_nonneg : 0 ≤ γ * k2Case2 α β γ := by
    rw [hk2_id]
    linarith
  exact ⟨hk1_gt_k2, by nlinarith⟩

/-- Existence of strictly positive descent constants `K1 > K2 > 0` dominating `k2Case2` when `0 ≤ α`
and `1 < γ < 2`. -/
theorem lem_para_case2_exists {α β γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2)
    (hβ0 : 0 ≤ 2 * β * |1 - γ|) (hβ1 : 2 * β * |1 - γ| < 2 - γ)
    (hα0 : 0 ≤ α) (hα1 : α < 1 / (2 * β * (γ - 1) + γ) - 1 / 2) :
    ∃ K1 K2 : ℝ, K1 > K2 ∧ K2 > 0 ∧ K1 = k1Case2 α β γ ∧ k2Case2 α β γ ≤ K2 := by
  obtain ⟨hk1_gt_k2, hk2_nonneg⟩ := lem_para_case2_nonneg hγ1 hγ2 hβ0 hβ1 hα0 hα1
  refine ⟨k1Case2 α β γ, (k1Case2 α β γ + k2Case2 α β γ) / 2, ?_, ?_, rfl, ?_⟩ <;> linarith

/-- Under `BetaGammaCond β γ` and `AlphaCond α β γ`, there exist strictly positive descent
constants `K1 > K2 > 0` matching the corresponding branch of `k1Case1`/`k2Case1` or
`k1Case2`/`k2Case2`. -/
theorem lem_para_exists_of_cond {α β γ : ℝ} (hβγ : BetaGammaCond β γ) (hα : AlphaCond α β γ) :
    ∃ K1 K2 : ℝ, K1 > K2 ∧ K2 > 0 ∧
      (γ ≤ 1 → K1 = k1Case1 α β γ ∧ k2Case1 α β γ ≤ K2) ∧
      (1 < γ → K1 = k1Case2 α β γ ∧ k2Case2 α β γ ≤ K2) := by
  rcases hβγ with ⟨hγ0, hγ2, hβ0, hβ1⟩
  rcases hα with ⟨hα0, hα1⟩
  by_cases hγ1 : γ ≤ 1
  · rw [alphaUpperBound_le_one β hγ1] at hα1
    obtain ⟨K1, K2, h12, h20, hK1, hK2⟩ :=
      lem_para_case1_exists hγ0 hγ1 hβ0 hβ1 hα0 hα1
    exact ⟨K1, K2, h12, h20, fun _ => ⟨hK1, hK2⟩, fun h => absurd h (not_lt_of_ge hγ1)⟩
  · have h1γ : 1 < γ := lt_of_not_ge hγ1
    rw [alphaUpperBound_gt_one β h1γ] at hα1
    obtain ⟨K1, K2, h12, h20, hK1, hK2⟩ :=
      lem_para_case2_exists h1γ hγ2 hβ0 hβ1 hα0 hα1
    exact ⟨K1, K2, h12, h20, fun h => absurd h hγ1, fun _ => ⟨hK1, hK2⟩⟩

end DescentConstants

section WeightedAMGM

/-- Non-negative quadratic bound: if `B + C > 0` and `(B + C) * A ≥ C ^ 2`, then
`9 / 4 * A ≥ 2 * C - B`. -/
theorem lem_ABC_nonneg {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hBC : 0 < B + C) (h : (B + C) * A ≥ C ^ 2) : 9 / 4 * A ≥ 2 * C - B := by
  by_cases hC0 : C = 0
  · have h1 : 2 * C - B ≤ 0 := by linarith only [hB, hC0]
    have h2 : 0 ≤ 9 / 4 * A := by linarith only [hA]
    linarith only [h1, h2]
  · have hsqrt_le : C ≤ Real.sqrt ((B + C) * A) := by
      calc
        C = Real.sqrt (C ^ 2) := (Real.sqrt_sq hC).symm
        _ ≤ Real.sqrt ((B + C) * A) := Real.sqrt_le_sqrt h
    let x : ℝ := Real.sqrt (2 / 3 * (B + C))
    let y : ℝ := Real.sqrt (3 / 2 * A)
    have hx : x ^ 2 = 2 / 3 * (B + C) := Real.sq_sqrt (by linarith only [hBC])
    have hy : y ^ 2 = 3 / 2 * A := Real.sq_sqrt (by linarith only [hA])
    have hxy : x * y = Real.sqrt ((B + C) * A) := by
      dsimp [x, y]
      rw [← Real.sqrt_mul (by linarith only [hBC])]
      ring_nf
    have hamgm : 2 * Real.sqrt ((B + C) * A) ≤ 2 / 3 * (B + C) + 3 / 2 * A := by
      have hsq : 2 * x * y ≤ x ^ 2 + y ^ 2 := two_mul_le_add_sq x y
      rw [mul_assoc, hxy, hx, hy] at hsq
      exact hsq
    linarith only [hsqrt_le, hamgm]

/-- Positive real version of the weighted AM-GM bound: for `A, B, C > 0`, `A ≥ C ^ 2 / (B + C)`
implies `9 / 4 * A ≥ 2 * C - B`. -/
theorem lem_ABC {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (h : A ≥ C ^ 2 / (B + C)) : 9 / 4 * A ≥ 2 * C - B := by
  have hBC : 0 < B + C := add_pos hB hC
  have hmul : (B + C) * A ≥ C ^ 2 := by
    rw [ge_iff_le, div_le_iff₀ hBC] at h
    linarith
  exact lem_ABC_nonneg hA.le hB.le hC.le hBC hmul

/-- Non-negative extension of the division form `A ≥ C ^ 2 / (B + C)` for `A, B, C ≥ 0`,
including the degenerate case `B = C = 0`. -/
theorem lem_ABC_of_nonneg {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : A ≥ C ^ 2 / (B + C)) : 9 / 4 * A ≥ 2 * C - B := by
  by_cases hBC : B + C = 0
  · have hB0 : B = 0 := by linarith
    have hC0 : C = 0 := by linarith
    subst hB0 hC0
    linarith
  · have hBC_pos : 0 < B + C := lt_of_le_of_ne (add_nonneg hB hC) (Ne.symm hBC)
    have hmul : (B + C) * A ≥ C ^ 2 := by
      rw [ge_iff_le, div_le_iff₀ hBC_pos] at h
      linarith
    exact lem_ABC_nonneg hA hB hC hBC_pos hmul

end WeightedAMGM

end Papers.arxiv_2306_12504
