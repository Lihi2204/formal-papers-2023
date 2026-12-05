module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaofan Pan, Manuel Pinto, Yonghui Xia,
   "Exponential trichotomy and global linearization of non-autonomous differential equations",
   arXiv:2303.00151 (v1), https://arxiv.org/abs/2303.00151. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00151.IntegrableLinearization
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Local Hölder Regularity of Conjugacies (Theorems 3.3 and 3.5)

This module formalizes the local Hölder regularity theorems of Pan, Pinto, and Xia for the
topological conjugacies `(ℋ, ℒ)` constructed under exponential trichotomy (Theorem 3.3) and under
$L^1$-integrable bounds with decomposed Green kernels (Theorem 3.5), together with joint
non-vacuity instantiations on the scalar `-tanh(t)` Examples 5.1 and 5.2.

## Main declarations

* `Papers.arxiv_2303_00151.IsHolderEquivalentFunctionPair`,
  `Papers.arxiv_2303_00151.holderCone`,
  `Papers.arxiv_2303_00151.zero_mem_holderCone`,
  `Papers.arxiv_2303_00151.isClosed_holderCone`: locally Hölder equivalent function pairs and
  the closed spatial Hölder cone in `(ℝ × X) →ᵇ X`.
* `Papers.arxiv_2303_00151.trichotomyFixedPoint_mem_holderCone`,
  `Papers.arxiv_2303_00151.norm_trichotomyFixedPoint_sub_le`,
  `Papers.arxiv_2303_00151.norm_trichotomyConjH_sub_le`,
  `Papers.arxiv_2303_00151.holderOnWith_trichotomyConjH_ball`,
  `Papers.arxiv_2303_00151.norm_trichotomyConjL_sub_le`,
  `Papers.arxiv_2303_00151.holderOnWith_trichotomyConjL_ball`,
  `Papers.arxiv_2303_00151.isHolderEquivalentFunctionPair_of_isExpTrichotomyWith`:
  local `(1 + p, q)`-Hölder continuity of `trichotomyConjH` and `trichotomyConjL` (Theorem 3.3).
* `Papers.arxiv_2303_00151.decompFixedPoint_mem_holderCone`,
  `Papers.arxiv_2303_00151.norm_decompFixedPoint_sub_le`,
  `Papers.arxiv_2303_00151.norm_decompConjH_sub_le`,
  `Papers.arxiv_2303_00151.holderOnWith_decompConjH_ball`,
  `Papers.arxiv_2303_00151.norm_decompConjL_sub_le`,
  `Papers.arxiv_2303_00151.holderOnWith_decompConjL_ball`,
  `Papers.arxiv_2303_00151.isHolderEquivalentFunctionPair_of_decompGreen_integrable`:
  local `(1 + p, q)`-Hölder continuity of `decompConjH` and `decompConjL` under integrable
  bounds (Theorem 3.5).
* `Papers.arxiv_2303_00151.isHolderEquivalentFunctionPair_negTanh_sin_sin`,
  `Papers.arxiv_2303_00151.isHolderEquivalentFunctionPair_negTanh_inv_one_add_sq_sin`:
  joint non-vacuity realizations of Theorems 3.3 and 3.5 on scalar Examples 5.1 and 5.2.

## Source correspondence

Corresponds to Chaofan Pan, Manuel Pinto, and Yonghui Xia, *Exponential trichotomy and global
linearization of non-autonomous differential equations*, `arXiv:2303.00151v1`:
* Theorem 3.3:
  `trichotomyFixedPoint_mem_holderCone`, `norm_trichotomyConjH_sub_le`,
  `holderOnWith_trichotomyConjH_ball`, `norm_trichotomyConjL_sub_le`,
  `holderOnWith_trichotomyConjL_ball`, `isHolderEquivalentFunctionPair_of_isExpTrichotomyWith`.
* Theorem 3.5:
  `decompFixedPoint_mem_holderCone`, `norm_decompConjH_sub_le`,
  `holderOnWith_decompConjH_ball`, `norm_decompConjL_sub_le`,
  `holderOnWith_decompConjL_ball`, `isHolderEquivalentFunctionPair_of_decompGreen_integrable`.
* Examples 5.1 & 5.2:
  `isHolderEquivalentFunctionPair_negTanh_sin_sin`,
  `isHolderEquivalentFunctionPair_negTanh_inv_one_add_sq_sin`.

## Formalization Notes

In `arXiv:2303.00151v1`, Theorem 3.3 and Theorem 3.5 write
`Δ₁^q(t, s)` and `Δ₂^q(t, s)` inside the `s`-integrals instead of `Δ₁^q(s, t)` and `Δ₂^q(s, t)`
as required by the flow separation estimates `‖y(s, t, η₁) - y(s, t, η₂)‖ ≤ Δ₁(s, t) ‖η₁ - η₂‖`
and `‖x(s, t, ξ₁) - x(s, t, ξ₂)‖ ≤ Δ₂(s, t) ‖ξ₁ - ξ₂‖`, and omit the positivity/range hypotheses
`0 < p` and `0 < q < 1`. In addition, Theorem 3.5 prints `q'` in place of `q` in the `ℒ` Hölder
exponent and inherits the smallness hypothesis `(β + 2 κ₁ + 2 κ₂) c₂ < 1` and nonnegativity of
`φ, ψ` from Theorem 3.4. All are corrected here.
-/

public section

open Filter Function MeasureTheory Set BoundedContinuousFunction
open scoped Topology Interval NNReal ENNReal

namespace Papers.arxiv_2303_00151

/-! ### 1. Locally Hölder Equivalent Pairs, Spatial Hölder Cone, and Interpolation -/

section HolderPreliminaries

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `IsHolderEquivalentFunctionPair A f H L C q` states that `(H, L)` is an equivalent function
pair between `x' = A(t) x + f(t, x)` and `y' = A(t) y` whose time slices `H t` and `L t` are
locally `(C, q)`-Hölder continuous on every ball of radius `1 / 2`. -/
@[expose] def IsHolderEquivalentFunctionPair (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X)
    (H L : ℝ → X → X) (C q : ℝ≥0) : Prop :=
  IsEquivalentFunctionPair A f H L ∧
  (∀ t : ℝ, ∀ x₀ : X, HolderOnWith C q (H t) (Metric.ball x₀ (1 / 2))) ∧
  (∀ t : ℝ, ∀ y₀ : X, HolderOnWith C q (L t) (Metric.ball y₀ (1 / 2)))

lemma isHolderEquivalentFunctionPair_def (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X)
    (H L : ℝ → X → X) (C q : ℝ≥0) :
    IsHolderEquivalentFunctionPair A f H L C q =
      (IsEquivalentFunctionPair A f H L ∧
      (∀ t : ℝ, ∀ x₀ : X, HolderOnWith C q (H t) (Metric.ball x₀ (1 / 2))) ∧
      (∀ t : ℝ, ∀ y₀ : X, HolderOnWith C q (L t) (Metric.ball y₀ (1 / 2)))) := rfl

@[simp, grind =]
lemma isHolderEquivalentFunctionPair_iff {A : ℝ → X →L[ℝ] X} {f H L : ℝ → X → X} {C q : ℝ≥0} :
    IsHolderEquivalentFunctionPair A f H L C q ↔
      IsEquivalentFunctionPair A f H L ∧
      (∀ t : ℝ, ∀ x₀ : X, HolderOnWith C q (H t) (Metric.ball x₀ (1 / 2))) ∧
      (∀ t : ℝ, ∀ y₀ : X, HolderOnWith C q (L t) (Metric.ball y₀ (1 / 2))) := Iff.rfl

/-- Closed subset of bounded continuous maps `w : (ℝ × X) →ᵇ X` satisfying the uniform spatial
`(p, q)`-Hölder condition `‖w (t, x₁) - w (t, x₂)‖ ≤ p * ‖x₁ - x₂‖ ^ q`. -/
@[expose] def holderCone (p q : ℝ) : Set ((ℝ × X) →ᵇ X) :=
  {w : (ℝ × X) →ᵇ X | ∀ t : ℝ, ∀ x₁ x₂ : X, ‖w (t, x₁) - w (t, x₂)‖ ≤ p * ‖x₁ - x₂‖ ^ q}

omit [NormedSpace ℝ X] in
lemma holderCone_def (p q : ℝ) :
    holderCone (X := X) p q =
      {w : (ℝ × X) →ᵇ X |
        ∀ t : ℝ, ∀ x₁ x₂ : X, ‖w (t, x₁) - w (t, x₂)‖ ≤ p * ‖x₁ - x₂‖ ^ q} := rfl

omit [NormedSpace ℝ X] in
@[simp, grind =]
lemma mem_holderCone_iff {p q : ℝ} {w : (ℝ × X) →ᵇ X} :
    w ∈ holderCone (X := X) p q ↔
      ∀ t : ℝ, ∀ x₁ x₂ : X, ‖w (t, x₁) - w (t, x₂)‖ ≤ p * ‖x₁ - x₂‖ ^ q := Iff.rfl

omit [NormedSpace ℝ X] in
/-- The zero function belongs to `holderCone p q` whenever `0 ≤ p`. -/
theorem zero_mem_holderCone {p q : ℝ} (hp : 0 ≤ p) :
    (0 : (ℝ × X) →ᵇ X) ∈ holderCone (X := X) p q := by
  intro t x₁ x₂
  simp only [FunLike.coe_zero, Pi.zero_apply, sub_self, norm_zero]
  positivity

omit [NormedSpace ℝ X] in
/-- `holderCone p q` is closed in the supremum-norm topology of `(ℝ × X) →ᵇ X`. -/
theorem isClosed_holderCone (p q : ℝ) : IsClosed (holderCone (X := X) p q) := by
  have heq : holderCone (X := X) p q =
      ⋂ t : ℝ, ⋂ x₁ : X, ⋂ x₂ : X,
        {w : (ℝ × X) →ᵇ X | ‖w (t, x₁) - w (t, x₂)‖ ≤ p * ‖x₁ - x₂‖ ^ q} := by
    ext w
    simp [holderCone_def]
  rw [heq]
  refine isClosed_iInter fun t ↦ isClosed_iInter fun x₁ ↦ isClosed_iInter fun x₂ ↦ ?_
  have hcont : Continuous (fun w : (ℝ × X) →ᵇ X ↦ ‖w (t, x₁) - w (t, x₂)‖) := by
    refine Metric.continuous_iff.mpr fun w₀ ε hε ↦ ⟨ε / 2, half_pos hε, fun w hw ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 : |‖w (t, x₁) - w (t, x₂)‖ - ‖w₀ (t, x₁) - w₀ (t, x₂)‖| ≤
        ‖(w (t, x₁) - w (t, x₂)) - (w₀ (t, x₁) - w₀ (t, x₂))‖ := abs_norm_sub_norm_le _ _
    have h2 : (w (t, x₁) - w (t, x₂)) - (w₀ (t, x₁) - w₀ (t, x₂)) =
        (w (t, x₁) - w₀ (t, x₁)) - (w (t, x₂) - w₀ (t, x₂)) := by abel
    have h3 : ‖w (t, x₁) - w₀ (t, x₁)‖ ≤ dist w w₀ := by
      rw [← dist_eq_norm]
      exact BoundedContinuousFunction.dist_coe_le_dist (t, x₁)
    have h4 : ‖w (t, x₂) - w₀ (t, x₂)‖ ≤ dist w w₀ := by
      rw [← dist_eq_norm]
      exact BoundedContinuousFunction.dist_coe_le_dist (t, x₂)
    calc |‖w (t, x₁) - w (t, x₂)‖ - ‖w₀ (t, x₁) - w₀ (t, x₂)‖|
      _ ≤ ‖(w (t, x₁) - w₀ (t, x₁)) - (w (t, x₂) - w₀ (t, x₂))‖ := h2 ▸ h1
      _ ≤ ‖w (t, x₁) - w₀ (t, x₁)‖ + ‖w (t, x₂) - w₀ (t, x₂)‖ := norm_sub_le _ _
      _ ≤ dist w w₀ + dist w w₀ := add_le_add h3 h4
      _ < ε := by linarith
  exact isClosed_le hcont continuous_const

omit [NormedSpace ℝ X] in
private lemma norm_sub_le_two_mul_rpow {u v : X} {a b r q : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hq₀ : 0 < q) (hq₁ : q < 1)
    (h1 : ‖u - v‖ ≤ 2 * a) (h2 : ‖u - v‖ ≤ b * r) :
    ‖u - v‖ ≤ 2 * a ^ (1 - q) * b ^ q * r ^ q := by
  set d : ℝ := ‖u - v‖
  have hd : 0 ≤ d := norm_nonneg _
  rcases eq_or_lt_of_le hd with hd0 | hd_pos
  · rw [← hd0]
    positivity
  · have hq_sub : 0 ≤ 1 - q := by linarith
    have hsplit : d = d ^ (1 - q) * d ^ q := by
      rw [← Real.rpow_add hd_pos, sub_add_cancel, Real.rpow_one]
    have hpow1 : d ^ (1 - q) ≤ (2 * a) ^ (1 - q) := Real.rpow_le_rpow hd h1 hq_sub
    have hpow2 : d ^ q ≤ (b * r) ^ q := Real.rpow_le_rpow hd h2 hq₀.le
    have htwo : (2 : ℝ) ^ (1 - q) ≤ 2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : 1 - q ≤ 1)
    calc d = d ^ (1 - q) * d ^ q := hsplit
      _ ≤ (2 * a) ^ (1 - q) * (b * r) ^ q :=
          mul_le_mul hpow1 hpow2 (Real.rpow_nonneg hd _) (Real.rpow_nonneg (by positivity) _)
      _ = ((2 : ℝ) ^ (1 - q) * a ^ (1 - q)) * (b ^ q * r ^ q) := by
          rw [Real.mul_rpow (by norm_num) ha, Real.mul_rpow hb hr]
      _ ≤ (2 * a ^ (1 - q)) * (b ^ q * r ^ q) := by
          gcongr
      _ = 2 * a ^ (1 - q) * b ^ q * r ^ q := by ring

private lemma min_mul_add_rpow_le {a b d p q m : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hp : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hb : 0 ≤ b) (hm_left : b ≤ m) (hm_right : 2 * a ^ (1 - q) * b ^ q ≤ m) :
    min (b * (d + p * d ^ q)) (2 * a ^ (1 - q) * b ^ q * (d + p * d ^ q) ^ q) ≤
      m * (1 + p) * d ^ q := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · simp [Real.zero_rpow hq₀.ne']
  · rcases le_or_gt d 1 with hd₁ | hd₁
    · refine (min_le_left _ _).trans ?_
      have hd_le : d ≤ d ^ q := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge hd_pos hd₁ hq₁.le
      calc b * (d + p * d ^ q)
        _ ≤ b * (d ^ q + p * d ^ q) := by gcongr
        _ = b * ((1 + p) * d ^ q) := by ring
        _ ≤ m * ((1 + p) * d ^ q) :=
            mul_le_mul_of_nonneg_right hm_left (mul_nonneg (by linarith) (Real.rpow_nonneg hd _))
        _ = m * (1 + p) * d ^ q := by ring
    · refine (min_le_right _ _).trans ?_
      have hd_le : d ^ q ≤ d := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hd₁.le hq₁.le
      have hsum_le : d + p * d ^ q ≤ (1 + p) * d := by
        calc d + p * d ^ q ≤ d + p * d := by gcongr
          _ = (1 + p) * d := by ring
      have hp_pow : (1 + p) ^ q ≤ 1 + p := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 1 + p) hq₁.le
      have hpow_le : (d + p * d ^ q) ^ q ≤ (1 + p) * d ^ q := by
        calc (d + p * d ^ q) ^ q
          _ ≤ ((1 + p) * d) ^ q := Real.rpow_le_rpow (by positivity) hsum_le hq₀.le
          _ = (1 + p) ^ q * d ^ q := Real.mul_rpow (by linarith) hd
          _ ≤ (1 + p) * d ^ q :=
              mul_le_mul_of_nonneg_right hp_pow (Real.rpow_nonneg hd _)
      calc 2 * a ^ (1 - q) * b ^ q * (d + p * d ^ q) ^ q
        _ ≤ (2 * a ^ (1 - q) * b ^ q) * ((1 + p) * d ^ q) :=
            mul_le_mul_of_nonneg_left hpow_le
              (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg ha _))
                (Real.rpow_nonneg hb _))
        _ ≤ m * ((1 + p) * d ^ q) :=
            mul_le_mul_of_nonneg_right hm_right (mul_nonneg (by linarith) (Real.rpow_nonneg hd _))
        _ = m * (1 + p) * d ^ q := by ring

private lemma rpow_le_self_of_le_one {d q : ℝ}
    (hd : 0 ≤ d) (hd₁ : d ≤ 1) (hq₀ : 0 < q) (hq₁ : q ≤ 1) : d ≤ d ^ q := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · simp [Real.zero_rpow hq₀.ne']
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hd_pos hd₁ hq₁

omit [NormedSpace ℝ X] in
private lemma holderOnWith_ball_of_norm_sub_le {g : X → X} {C q : ℝ}
    (hC : 0 ≤ C) (hq₀ : 0 < q)
    (hg : ∀ x₁ x₂ : X, ‖x₁ - x₂‖ ≤ 1 → ‖g x₁ - g x₂‖ ≤ C * ‖x₁ - x₂‖ ^ q) (x₀ : X) :
    HolderOnWith ⟨C, hC⟩ ⟨q, hq₀.le⟩ g (Metric.ball x₀ (1 / 2)) := by
  intro x₁ hx₁ x₂ hx₂
  have hdist : ‖x₁ - x₂‖ ≤ 1 := by
    rw [← dist_eq_norm]
    have h1 : dist x₁ x₀ < 1 / 2 := Metric.mem_ball.mp hx₁
    have h2 : dist x₀ x₂ < 1 / 2 := by rw [dist_comm]; exact Metric.mem_ball.mp hx₂
    linarith [dist_triangle x₁ x₀ x₂]
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
  calc ENNReal.ofReal ‖g x₁ - g x₂‖
    _ ≤ ENNReal.ofReal (C * ‖x₁ - x₂‖ ^ q) := ENNReal.ofReal_le_ofReal (hg x₁ x₂ hdist)
    _ = ENNReal.ofReal C * ENNReal.ofReal (‖x₁ - x₂‖ ^ q) := ENNReal.ofReal_mul hC
    _ = ENNReal.ofNNReal ⟨C, hC⟩ * (ENNReal.ofReal ‖x₁ - x₂‖) ^ (⟨q, hq₀.le⟩ : ℝ≥0).1 := by
        rw [ENNReal.ofReal_eq_coe_nnreal hC, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq₀.le]
        rfl

end HolderPreliminaries

/-! ### 2. Local Hölder Regularity under Exponential Trichotomy (Theorem 3.3) -/

section TrichotomyHolder

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma mapsTo_trichotomyOp_holderCone {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hT : IsExpTrichotomyWith A U P Q β α)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {μ γ : ℝ} (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ μ)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ γ * ‖x₁ - x₂‖)
    {Δ₁ : ℝ → ℝ → ℝ} (hΔ₁_nn : ∀ s t : ℝ, 0 ≤ Δ₁ s t)
    (hΔ₁_flow : ∀ s t : ℝ, ∀ y₁ y₂ : X,
      ‖linearFlow A s t y₁ - linearFlow A s t y₂‖ ≤ Δ₁ s t * ‖y₁ - y₂‖)
    {p q m : ℝ} (hp : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hγ_nn : 0 ≤ γ) (hm : max γ (2 * μ ^ (1 - q) * γ ^ q) ≤ m)
    (hΔ₁_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ ‖trichotomyGreen U P Q t s‖ * (Δ₁ s t) ^ q) volume)
    (hΔ₁_bound : ∀ t : ℝ, m * ∫ s : ℝ, ‖trichotomyGreen U P Q t s‖ * (Δ₁ s t) ^ q ≤ p / (1 + p)) :
    MapsTo (trichotomyOp hA hT hf hf_bdd) (holderCone (X := X) p q) (holderCone (X := X) p q) := by
  intro w hw t y₁ y₂
  have hμ : 0 ≤ μ := (norm_nonneg (f 0 0)).trans (hf_bdd 0 0)
  have hm_left : γ ≤ m := (max_le_iff.mp hm).1
  have hm_right : 2 * μ ^ (1 - q) * γ ^ q ≤ m := (max_le_iff.mp hm).2
  have hm_nn : 0 ≤ m := hγ_nn.trans hm_left
  let g : X → ℝ → X := fun y s ↦
    f s (linearFlow A s t y + w (s, linearFlow A s t y))
  have hg_cont : ∀ y : X, Continuous (g y) := fun y ↦ by
    have hflow_s : Continuous (fun s : ℝ ↦ linearFlow A s t y) :=
      (continuous_linearFlow hA).comp ((continuous_id : Continuous (id : ℝ → ℝ)).prodMk
        (continuous_const (y := (t, y))))
    exact hf.comp (continuous_id.prodMk (hflow_s.add (w.continuous.comp
      (continuous_id.prodMk hflow_s))))
  have hint₁ := integrable_trichotomyGreen_apply_of_bounded hA hT (hg_cont y₁)
    ⟨μ, fun s ↦ hf_bdd s _⟩ t
  have hint₂ := integrable_trichotomyGreen_apply_of_bounded hA hT (hg_cont y₂)
    ⟨μ, fun s ↦ hf_bdd s _⟩ t
  have hsub_eq :
      trichotomyOp hA hT hf hf_bdd w (t, y₁) - trichotomyOp hA hT hf hf_bdd w (t, y₂) =
      ∫ s : ℝ, trichotomyGreen U P Q t s (g y₁ s - g y₂ s) := by
    simp only [trichotomyOp_apply]
    rw [← integral_sub hint₁ hint₂]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    exact ((trichotomyGreen U P Q t s).map_sub _ _).symm
  have hpoint : ∀ s : ℝ,
      ‖trichotomyGreen U P Q t s (g y₁ s - g y₂ s)‖ ≤
        (‖trichotomyGreen U P Q t s‖ * (Δ₁ s t) ^ q) * (m * (1 + p) * ‖y₁ - y₂‖ ^ q) := by
    intro s
    set z₁ : X := linearFlow A s t y₁
    set z₂ : X := linearFlow A s t y₂
    set u₁ : X := z₁ + w (s, z₁)
    set u₂ : X := z₂ + w (s, z₂)
    set d : ℝ := ‖z₁ - z₂‖
    have hd : 0 ≤ d := norm_nonneg _
    have hu_le : ‖u₁ - u₂‖ ≤ d + p * d ^ q := by
      have hsub : u₁ - u₂ = (z₁ - z₂) + (w (s, z₁) - w (s, z₂)) := by
        dsimp only [u₁, u₂]; abel
      calc ‖u₁ - u₂‖ = ‖(z₁ - z₂) + (w (s, z₁) - w (s, z₂))‖ := congrArg norm hsub
        _ ≤ ‖z₁ - z₂‖ + ‖w (s, z₁) - w (s, z₂)‖ := norm_add_le _ _
        _ ≤ d + p * d ^ q := add_le_add le_rfl (hw s z₁ z₂)
    have hbdd_2μ : ‖g y₁ s - g y₂ s‖ ≤ 2 * μ := by
      calc ‖f s u₁ - f s u₂‖ ≤ ‖f s u₁‖ + ‖f s u₂‖ := norm_sub_le _ _
        _ ≤ μ + μ := add_le_add (hf_bdd s u₁) (hf_bdd s u₂)
        _ = 2 * μ := by ring
    have hlip_u : ‖g y₁ s - g y₂ s‖ ≤ γ * (d + p * d ^ q) :=
      (hf_lip s u₁ u₂).trans (mul_le_mul_of_nonneg_left hu_le hγ_nn)
    have hrpow_u : ‖g y₁ s - g y₂ s‖ ≤
        2 * μ ^ (1 - q) * γ ^ q * (d + p * d ^ q) ^ q :=
      norm_sub_le_two_mul_rpow hμ hγ_nn (by positivity) hq₀ hq₁ hbdd_2μ hlip_u
    have hfg_le : ‖g y₁ s - g y₂ s‖ ≤ m * (1 + p) * d ^ q :=
      (le_min hlip_u hrpow_u).trans
        (min_mul_add_rpow_le hμ hd hp hq₀ hq₁ hγ_nn hm_left hm_right)
    have hd_pow : d ^ q ≤ (Δ₁ s t) ^ q * ‖y₁ - y₂‖ ^ q := by
      calc d ^ q ≤ (Δ₁ s t * ‖y₁ - y₂‖) ^ q :=
            Real.rpow_le_rpow hd (hΔ₁_flow s t y₁ y₂) hq₀.le
        _ = (Δ₁ s t) ^ q * ‖y₁ - y₂‖ ^ q := Real.mul_rpow (hΔ₁_nn s t) (norm_nonneg _)
    calc ‖trichotomyGreen U P Q t s (g y₁ s - g y₂ s)‖
      _ ≤ ‖trichotomyGreen U P Q t s‖ * ‖g y₁ s - g y₂ s‖ :=
          (trichotomyGreen U P Q t s).le_opNorm _
      _ ≤ ‖trichotomyGreen U P Q t s‖ * (m * (1 + p) * d ^ q) :=
          mul_le_mul_of_nonneg_left hfg_le (norm_nonneg _)
      _ ≤ ‖trichotomyGreen U P Q t s‖ * (m * (1 + p) * ((Δ₁ s t) ^ q * ‖y₁ - y₂‖ ^ q)) := by
          gcongr
      _ = (‖trichotomyGreen U P Q t s‖ * (Δ₁ s t) ^ q) * (m * (1 + p) * ‖y₁ - y₂‖ ^ q) := by ring
  rw [hsub_eq]
  have hp1 : 1 + p ≠ 0 := by linarith
  have hint_sub :
      Integrable (fun s : ℝ ↦ ‖trichotomyGreen U P Q t s (g y₁ s - g y₂ s)‖) volume :=
    (hint₁.sub hint₂).norm.congr (Eventually.of_forall fun s ↦ by
      dsimp only [Pi.sub_apply]
      rw [← (trichotomyGreen U P Q t s).map_sub])
  calc ‖∫ s : ℝ, trichotomyGreen U P Q t s (g y₁ s - g y₂ s)‖
    _ ≤ ∫ s : ℝ, ‖trichotomyGreen U P Q t s (g y₁ s - g y₂ s)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s : ℝ, (‖trichotomyGreen U P Q t s‖ * (Δ₁ s t) ^ q) *
          (m * (1 + p) * ‖y₁ - y₂‖ ^ q) :=
        integral_mono hint_sub ((hΔ₁_int t).mul_const _) hpoint
    _ = (∫ s : ℝ, ‖trichotomyGreen U P Q t s‖ * (Δ₁ s t) ^ q) *
          (m * (1 + p) * ‖y₁ - y₂‖ ^ q) := integral_mul_const _ _
    _ = (m * ∫ s : ℝ, ‖trichotomyGreen U P Q t s‖ * (Δ₁ s t) ^ q) *
          ((1 + p) * ‖y₁ - y₂‖ ^ q) := by ring
    _ ≤ (p / (1 + p)) * ((1 + p) * ‖y₁ - y₂‖ ^ q) :=
        mul_le_mul_of_nonneg_right (hΔ₁_bound t) (by positivity)
    _ = p * ‖y₁ - y₂‖ ^ q := by field_simp [hp1]

/-- Spatial Hölder invariance of `trichotomyFixedPoint` (Theorem 3.3). -/
theorem trichotomyFixedPoint_mem_holderCone {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hT : IsExpTrichotomyWith A U P Q β α)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {μ γ : ℝ} (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ μ)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ γ * ‖x₁ - x₂‖)
    (hsmall : 3 * β * γ * α⁻¹ < 1)
    {Δ₁ : ℝ → ℝ → ℝ} (hΔ₁_nn : ∀ s t : ℝ, 0 ≤ Δ₁ s t)
    (hΔ₁_flow : ∀ s t : ℝ, ∀ y₁ y₂ : X,
      ‖linearFlow A s t y₁ - linearFlow A s t y₂‖ ≤ Δ₁ s t * ‖y₁ - y₂‖)
    {p q m : ℝ} (hp : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hγ_nn : 0 ≤ γ) (hm : max γ (2 * μ ^ (1 - q) * γ ^ q) ≤ m)
    (hΔ₁_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ ‖trichotomyGreen U P Q t s‖ * (Δ₁ s t) ^ q) volume)
    (hΔ₁_bound : ∀ t : ℝ, m * ∫ s : ℝ, ‖trichotomyGreen U P Q t s‖ * (Δ₁ s t) ^ q ≤ p / (1 + p)) :
    trichotomyFixedPoint hA hT hf hf_bdd hf_lip hsmall ∈ holderCone (X := X) p q := by
  rw [trichotomyFixedPoint_eq_fixedPoint]
  exact fixedPoint_mem_of_isClosed (contractingWith_trichotomyOp hA hT hf hf_bdd hf_lip hsmall)
    (isClosed_holderCone p q) 0 (zero_mem_holderCone hp.le)
    (mapsTo_trichotomyOp_holderCone hA hT hf hf_bdd hf_lip hΔ₁_nn hΔ₁_flow
      hp hq₀ hq₁ hγ_nn hm hΔ₁_int hΔ₁_bound)

/-- Pointwise spatial `(p, q)`-Hölder estimate for `trichotomyFixedPoint`. -/
theorem norm_trichotomyFixedPoint_sub_le {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hT : IsExpTrichotomyWith A U P Q β α)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {μ γ : ℝ} (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ μ)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ γ * ‖x₁ - x₂‖)
    (hsmall : 3 * β * γ * α⁻¹ < 1)
    {Δ₁ : ℝ → ℝ → ℝ} (hΔ₁_nn : ∀ s t : ℝ, 0 ≤ Δ₁ s t)
    (hΔ₁_flow : ∀ s t : ℝ, ∀ y₁ y₂ : X,
      ‖linearFlow A s t y₁ - linearFlow A s t y₂‖ ≤ Δ₁ s t * ‖y₁ - y₂‖)
    {p q m : ℝ} (hp : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hγ_nn : 0 ≤ γ) (hm : max γ (2 * μ ^ (1 - q) * γ ^ q) ≤ m)
    (hΔ₁_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ ‖trichotomyGreen U P Q t s‖ * (Δ₁ s t) ^ q) volume)
    (hΔ₁_bound : ∀ t : ℝ, m * ∫ s : ℝ, ‖trichotomyGreen U P Q t s‖ * (Δ₁ s t) ^ q ≤ p / (1 + p))
    (t : ℝ) (y₁ y₂ : X) :
    ‖trichotomyFixedPoint hA hT hf hf_bdd hf_lip hsmall (t, y₁) -
        trichotomyFixedPoint hA hT hf hf_bdd hf_lip hsmall (t, y₂)‖ ≤
      p * ‖y₁ - y₂‖ ^ q :=
  trichotomyFixedPoint_mem_holderCone hA hT hf hf_bdd hf_lip hsmall hΔ₁_nn hΔ₁_flow
    hp hq₀ hq₁ hγ_nn hm hΔ₁_int hΔ₁_bound t y₁ y₂

/-- Local `(1 + p, q)`-Hölder norm estimate for `trichotomyConjH` when `‖y₁ - y₂‖ ≤ 1`
(Theorem 3.3). -/
theorem norm_trichotomyConjH_sub_le {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hT : IsExpTrichotomyWith A U P Q β α)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {μ γ : ℝ} (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ μ)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ γ * ‖x₁ - x₂‖)
    (hsmall : 3 * β * γ * α⁻¹ < 1)
    {Δ₁ : ℝ → ℝ → ℝ} (hΔ₁_nn : ∀ s t : ℝ, 0 ≤ Δ₁ s t)
    (hΔ₁_flow : ∀ s t : ℝ, ∀ y₁ y₂ : X,
      ‖linearFlow A s t y₁ - linearFlow A s t y₂‖ ≤ Δ₁ s t * ‖y₁ - y₂‖)
    {p q m : ℝ} (hp : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hγ_nn : 0 ≤ γ) (hm : max γ (2 * μ ^ (1 - q) * γ ^ q) ≤ m)
    (hΔ₁_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ ‖trichotomyGreen U P Q t s‖ * (Δ₁ s t) ^ q) volume)
    (hΔ₁_bound : ∀ t : ℝ, m * ∫ s : ℝ, ‖trichotomyGreen U P Q t s‖ * (Δ₁ s t) ^ q ≤ p / (1 + p))
    (t : ℝ) {y₁ y₂ : X} (hy : ‖y₁ - y₂‖ ≤ 1) :
    ‖trichotomyConjH hA hT hf hf_bdd hf_lip hsmall t y₁ -
        trichotomyConjH hA hT hf hf_bdd hf_lip hsmall t y₂‖ ≤
      (1 + p) * ‖y₁ - y₂‖ ^ q := by
  let h := trichotomyFixedPoint hA hT hf hf_bdd hf_lip hsmall
  have hsub : trichotomyConjH hA hT hf hf_bdd hf_lip hsmall t y₁ -
      trichotomyConjH hA hT hf hf_bdd hf_lip hsmall t y₂ =
      (y₁ - y₂) + (h (t, y₁) - h (t, y₂)) := by
    simp only [trichotomyConjH_apply, h]; abel
  rw [hsub]
  calc ‖(y₁ - y₂) + (h (t, y₁) - h (t, y₂))‖
    _ ≤ ‖y₁ - y₂‖ + ‖h (t, y₁) - h (t, y₂)‖ := norm_add_le _ _
    _ ≤ ‖y₁ - y₂‖ ^ q + p * ‖y₁ - y₂‖ ^ q :=
        add_le_add (rpow_le_self_of_le_one (norm_nonneg _) hy hq₀ hq₁.le)
          (norm_trichotomyFixedPoint_sub_le hA hT hf hf_bdd hf_lip hsmall hΔ₁_nn hΔ₁_flow
            hp hq₀ hq₁ hγ_nn hm hΔ₁_int hΔ₁_bound t y₁ y₂)
    _ = (1 + p) * ‖y₁ - y₂‖ ^ q := by ring

/-- Local `HolderOnWith` certificate for `trichotomyConjH t` on `Metric.ball y₀ (1 / 2)`
(Theorem 3.3). -/
theorem holderOnWith_trichotomyConjH_ball {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hT : IsExpTrichotomyWith A U P Q β α)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {μ γ : ℝ} (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ μ)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ γ * ‖x₁ - x₂‖)
    (hsmall : 3 * β * γ * α⁻¹ < 1)
    {Δ₁ : ℝ → ℝ → ℝ} (hΔ₁_nn : ∀ s t : ℝ, 0 ≤ Δ₁ s t)
    (hΔ₁_flow : ∀ s t : ℝ, ∀ y₁ y₂ : X,
      ‖linearFlow A s t y₁ - linearFlow A s t y₂‖ ≤ Δ₁ s t * ‖y₁ - y₂‖)
    {p q m : ℝ} (hp : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hγ_nn : 0 ≤ γ) (hm : max γ (2 * μ ^ (1 - q) * γ ^ q) ≤ m)
    (hΔ₁_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ ‖trichotomyGreen U P Q t s‖ * (Δ₁ s t) ^ q) volume)
    (hΔ₁_bound : ∀ t : ℝ, m * ∫ s : ℝ, ‖trichotomyGreen U P Q t s‖ * (Δ₁ s t) ^ q ≤ p / (1 + p))
    (t : ℝ) (y₀ : X) :
    HolderOnWith ⟨1 + p, by linarith⟩ ⟨q, hq₀.le⟩
      (trichotomyConjH hA hT hf hf_bdd hf_lip hsmall t) (Metric.ball y₀ (1 / 2)) :=
  holderOnWith_ball_of_norm_sub_le (by linarith) hq₀
    (fun _ _ hy ↦ norm_trichotomyConjH_sub_le hA hT hf hf_bdd hf_lip hsmall hΔ₁_nn hΔ₁_flow
      hp hq₀ hq₁ hγ_nn hm hΔ₁_int hΔ₁_bound t hy) y₀

/-- Local `(1 + p, q)`-Hölder norm estimate for `trichotomyConjL` when `‖x₁ - x₂‖ ≤ 1`
(Theorem 3.3). -/
theorem norm_trichotomyConjL_sub_le {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hT : IsExpTrichotomyWith A U P Q β α)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {μ γ : ℝ} (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ μ)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ γ * ‖x₁ - x₂‖)
    {Δ₂ : ℝ → ℝ → ℝ} (hΔ₂_nn : ∀ s t : ℝ, 0 ≤ Δ₂ s t)
    (hΔ₂_flow : ∀ s t : ℝ, ∀ x₁ x₂ : X,
      ‖nonlinearFlow A f s t x₁ - nonlinearFlow A f s t x₂‖ ≤ Δ₂ s t * ‖x₁ - x₂‖)
    {p q m : ℝ} (hp : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hγ_nn : 0 ≤ γ) (hm : max γ (2 * μ ^ (1 - q) * γ ^ q) ≤ m)
    (hΔ₂_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ ‖trichotomyGreen U P Q t s‖ * (Δ₂ s t) ^ q) volume)
    (hΔ₂_bound : ∀ t : ℝ, m * ∫ s : ℝ, ‖trichotomyGreen U P Q t s‖ * (Δ₂ s t) ^ q ≤ p / (1 + p))
    (t : ℝ) {x₁ x₂ : X} (hx : ‖x₁ - x₂‖ ≤ 1) :
    ‖trichotomyConjL U P Q A f t x₁ - trichotomyConjL U P Q A f t x₂‖ ≤
      (1 + p) * ‖x₁ - x₂‖ ^ q := by
  have hμ : 0 ≤ μ := (norm_nonneg (f 0 0)).trans (hf_bdd 0 0)
  have hm_left : γ ≤ m := (max_le_iff.mp hm).1
  have hm_right : 2 * μ ^ (1 - q) * γ ^ q ≤ m := (max_le_iff.mp hm).2
  have hm_nn : 0 ≤ m := hγ_nn.trans hm_left
  have hnl_cont := continuous_nonlinearFlow hA hf (locallyIntegrable_const γ)
    (fun _ ↦ hγ_nn) hf_lip
  let g : X → ℝ → X := fun x s ↦ f s (nonlinearFlow A f s t x)
  have hg_cont : ∀ x : X, Continuous (g x) := fun x ↦
    hf.comp (continuous_id.prodMk (hnl_cont.comp ((continuous_id : Continuous (id : ℝ → ℝ)).prodMk
      (continuous_const (y := (t, x))))))
  have hint₁ := integrable_trichotomyGreen_apply_of_bounded hA hT (hg_cont x₁)
    ⟨μ, fun s ↦ hf_bdd s _⟩ t
  have hint₂ := integrable_trichotomyGreen_apply_of_bounded hA hT (hg_cont x₂)
    ⟨μ, fun s ↦ hf_bdd s _⟩ t
  have hsub_eq :
      trichotomyConjL U P Q A f t x₁ - trichotomyConjL U P Q A f t x₂ =
      (x₁ - x₂) - ∫ s : ℝ, trichotomyGreen U P Q t s (g x₁ s - g x₂ s) := by
    simp only [trichotomyConjL_apply]
    change (x₁ - ∫ s : ℝ, trichotomyGreen U P Q t s (g x₁ s)) -
        (x₂ - ∫ s : ℝ, trichotomyGreen U P Q t s (g x₂ s)) = _
    rw [sub_sub_sub_comm, ← integral_sub hint₁ hint₂]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    exact ((trichotomyGreen U P Q t s).map_sub _ _).symm
  have hpoint : ∀ s : ℝ,
      ‖trichotomyGreen U P Q t s (g x₁ s - g x₂ s)‖ ≤
        (‖trichotomyGreen U P Q t s‖ * (Δ₂ s t) ^ q) * (m * (1 + p) * ‖x₁ - x₂‖ ^ q) := by
    intro s
    set d : ℝ := ‖nonlinearFlow A f s t x₁ - nonlinearFlow A f s t x₂‖
    have hd : 0 ≤ d := norm_nonneg _
    have hbdd_2μ : ‖g x₁ s - g x₂ s‖ ≤ 2 * μ := by
      calc ‖g x₁ s - g x₂ s‖ ≤ ‖g x₁ s‖ + ‖g x₂ s‖ := norm_sub_le _ _
        _ ≤ μ + μ := add_le_add (hf_bdd s _) (hf_bdd s _)
        _ = 2 * μ := by ring
    have hlip_d : ‖g x₁ s - g x₂ s‖ ≤ γ * d := hf_lip s _ _
    have hrpow_d : ‖g x₁ s - g x₂ s‖ ≤ 2 * μ ^ (1 - q) * γ ^ q * d ^ q :=
      norm_sub_le_two_mul_rpow hμ hγ_nn hd hq₀ hq₁ hbdd_2μ hlip_d
    have hlip_add : ‖g x₁ s - g x₂ s‖ ≤ γ * (d + p * d ^ q) :=
      hlip_d.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hγ_nn)
    have hrpow_add : ‖g x₁ s - g x₂ s‖ ≤
        2 * μ ^ (1 - q) * γ ^ q * (d + p * d ^ q) ^ q :=
      hrpow_d.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hd (le_add_of_nonneg_right (by positivity)) hq₀.le)
        (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hμ _))
          (Real.rpow_nonneg hγ_nn _)))
    have hfg_le : ‖g x₁ s - g x₂ s‖ ≤ m * (1 + p) * d ^ q :=
      (le_min hlip_add hrpow_add).trans
        (min_mul_add_rpow_le hμ hd hp hq₀ hq₁ hγ_nn hm_left hm_right)
    have hd_pow : d ^ q ≤ (Δ₂ s t) ^ q * ‖x₁ - x₂‖ ^ q := by
      calc d ^ q ≤ (Δ₂ s t * ‖x₁ - x₂‖) ^ q :=
            Real.rpow_le_rpow hd (hΔ₂_flow s t x₁ x₂) hq₀.le
        _ = (Δ₂ s t) ^ q * ‖x₁ - x₂‖ ^ q := Real.mul_rpow (hΔ₂_nn s t) (norm_nonneg _)
    calc ‖trichotomyGreen U P Q t s (g x₁ s - g x₂ s)‖
      _ ≤ ‖trichotomyGreen U P Q t s‖ * ‖g x₁ s - g x₂ s‖ :=
          (trichotomyGreen U P Q t s).le_opNorm _
      _ ≤ ‖trichotomyGreen U P Q t s‖ * (m * (1 + p) * d ^ q) :=
          mul_le_mul_of_nonneg_left hfg_le (norm_nonneg _)
      _ ≤ ‖trichotomyGreen U P Q t s‖ * (m * (1 + p) * ((Δ₂ s t) ^ q * ‖x₁ - x₂‖ ^ q)) := by
          gcongr
      _ = (‖trichotomyGreen U P Q t s‖ * (Δ₂ s t) ^ q) * (m * (1 + p) * ‖x₁ - x₂‖ ^ q) := by ring
  have hp1 : 1 + p ≠ 0 := by linarith
  have hint_sub :
      Integrable (fun s : ℝ ↦ ‖trichotomyGreen U P Q t s (g x₁ s - g x₂ s)‖) volume :=
    (hint₁.sub hint₂).norm.congr (Eventually.of_forall fun s ↦ by
      dsimp only [Pi.sub_apply]
      rw [← (trichotomyGreen U P Q t s).map_sub])
  have hint_le : ‖∫ s : ℝ, trichotomyGreen U P Q t s (g x₁ s - g x₂ s)‖ ≤ p * ‖x₁ - x₂‖ ^ q := by
    calc ‖∫ s : ℝ, trichotomyGreen U P Q t s (g x₁ s - g x₂ s)‖
      _ ≤ ∫ s : ℝ, ‖trichotomyGreen U P Q t s (g x₁ s - g x₂ s)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s : ℝ, (‖trichotomyGreen U P Q t s‖ * (Δ₂ s t) ^ q) *
            (m * (1 + p) * ‖x₁ - x₂‖ ^ q) :=
          integral_mono hint_sub ((hΔ₂_int t).mul_const _) hpoint
      _ = (∫ s : ℝ, ‖trichotomyGreen U P Q t s‖ * (Δ₂ s t) ^ q) *
            (m * (1 + p) * ‖x₁ - x₂‖ ^ q) := integral_mul_const _ _
      _ = (m * ∫ s : ℝ, ‖trichotomyGreen U P Q t s‖ * (Δ₂ s t) ^ q) *
            ((1 + p) * ‖x₁ - x₂‖ ^ q) := by ring
      _ ≤ (p / (1 + p)) * ((1 + p) * ‖x₁ - x₂‖ ^ q) :=
          mul_le_mul_of_nonneg_right (hΔ₂_bound t) (by positivity)
      _ = p * ‖x₁ - x₂‖ ^ q := by field_simp [hp1]
  rw [hsub_eq]
  calc ‖(x₁ - x₂) - ∫ s : ℝ, trichotomyGreen U P Q t s (g x₁ s - g x₂ s)‖
    _ ≤ ‖x₁ - x₂‖ + ‖∫ s : ℝ, trichotomyGreen U P Q t s (g x₁ s - g x₂ s)‖ := norm_sub_le _ _
    _ ≤ ‖x₁ - x₂‖ ^ q + p * ‖x₁ - x₂‖ ^ q :=
        add_le_add (rpow_le_self_of_le_one (norm_nonneg _) hx hq₀ hq₁.le) hint_le
    _ = (1 + p) * ‖x₁ - x₂‖ ^ q := by ring

/-- Local `HolderOnWith` certificate for `trichotomyConjL t` on `Metric.ball x₀ (1 / 2)`
(Theorem 3.3). -/
theorem holderOnWith_trichotomyConjL_ball {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hT : IsExpTrichotomyWith A U P Q β α)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {μ γ : ℝ} (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ μ)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ γ * ‖x₁ - x₂‖)
    {Δ₂ : ℝ → ℝ → ℝ} (hΔ₂_nn : ∀ s t : ℝ, 0 ≤ Δ₂ s t)
    (hΔ₂_flow : ∀ s t : ℝ, ∀ x₁ x₂ : X,
      ‖nonlinearFlow A f s t x₁ - nonlinearFlow A f s t x₂‖ ≤ Δ₂ s t * ‖x₁ - x₂‖)
    {p q m : ℝ} (hp : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hγ_nn : 0 ≤ γ) (hm : max γ (2 * μ ^ (1 - q) * γ ^ q) ≤ m)
    (hΔ₂_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ ‖trichotomyGreen U P Q t s‖ * (Δ₂ s t) ^ q) volume)
    (hΔ₂_bound : ∀ t : ℝ, m * ∫ s : ℝ, ‖trichotomyGreen U P Q t s‖ * (Δ₂ s t) ^ q ≤ p / (1 + p))
    (t : ℝ) (x₀ : X) :
    HolderOnWith ⟨1 + p, by linarith⟩ ⟨q, hq₀.le⟩
      (trichotomyConjL U P Q A f t) (Metric.ball x₀ (1 / 2)) :=
  holderOnWith_ball_of_norm_sub_le (by linarith) hq₀
    (fun _ _ hx ↦ norm_trichotomyConjL_sub_le hA hT hf hf_bdd hf_lip hΔ₂_nn hΔ₂_flow
      hp hq₀ hq₁ hγ_nn hm hΔ₂_int hΔ₂_bound t hx) x₀

/-- Theorem 3.3: under the hypotheses of
Theorem 3.1 together with flow separation kernels `Δ₁, Δ₂` satisfying
`m ∫ ‖G(t, s)‖ Δᵢ(s, t)^q ds ≤ p / (1 + p)` (`i = 1, 2`), `(trichotomyConjL, trichotomyConjH)`
is a locally `(1 + p, q)`-Hölder equivalent function pair between `x' = A(t) x + f(t, x)` and
`y' = A(t) y`. -/
theorem isHolderEquivalentFunctionPair_of_isExpTrichotomyWith {A : ℝ → X →L[ℝ] X}
    (hA : Continuous A) {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ}
    (hT : IsExpTrichotomyWith A U P Q β α)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {μ γ : ℝ} (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ μ)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ γ * ‖x₁ - x₂‖)
    (hsmall : 3 * β * γ * α⁻¹ < 1)
    {Δ₁ Δ₂ : ℝ → ℝ → ℝ} (hΔ₁_nn : ∀ s t : ℝ, 0 ≤ Δ₁ s t)
    (hΔ₁_flow : ∀ s t : ℝ, ∀ y₁ y₂ : X,
      ‖linearFlow A s t y₁ - linearFlow A s t y₂‖ ≤ Δ₁ s t * ‖y₁ - y₂‖)
    (hΔ₂_nn : ∀ s t : ℝ, 0 ≤ Δ₂ s t)
    (hΔ₂_flow : ∀ s t : ℝ, ∀ x₁ x₂ : X,
      ‖nonlinearFlow A f s t x₁ - nonlinearFlow A f s t x₂‖ ≤ Δ₂ s t * ‖x₁ - x₂‖)
    {p q m : ℝ} (hp : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hγ_nn : 0 ≤ γ) (hm : max γ (2 * μ ^ (1 - q) * γ ^ q) ≤ m)
    (hΔ₁_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ ‖trichotomyGreen U P Q t s‖ * (Δ₁ s t) ^ q) volume)
    (hΔ₁_bound : ∀ t : ℝ, m * ∫ s : ℝ, ‖trichotomyGreen U P Q t s‖ * (Δ₁ s t) ^ q ≤ p / (1 + p))
    (hΔ₂_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ ‖trichotomyGreen U P Q t s‖ * (Δ₂ s t) ^ q) volume)
    (hΔ₂_bound : ∀ t : ℝ, m * ∫ s : ℝ, ‖trichotomyGreen U P Q t s‖ * (Δ₂ s t) ^ q ≤ p / (1 + p)) :
    IsHolderEquivalentFunctionPair A f
      (trichotomyConjL U P Q A f)
      (trichotomyConjH hA hT hf hf_bdd hf_lip hsmall)
      ⟨1 + p, by linarith⟩ ⟨q, hq₀.le⟩ :=
  ⟨isEquivalentFunctionPair_trichotomyConj hA hT hf hf_bdd hf_lip hsmall,
    holderOnWith_trichotomyConjL_ball hA hT hf hf_bdd hf_lip hΔ₂_nn hΔ₂_flow
      hp hq₀ hq₁ hγ_nn hm hΔ₂_int hΔ₂_bound,
    holderOnWith_trichotomyConjH_ball hA hT hf hf_bdd hf_lip hsmall hΔ₁_nn hΔ₁_flow
      hp hq₀ hq₁ hγ_nn hm hΔ₁_int hΔ₁_bound⟩

end TrichotomyHolder

/-! ### 3. Local Hölder Regularity under Integrable Bounds (Theorem 3.5) -/

section IntegrableHolder

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma integrable_decompGreen_apply_of_integrable_bound {A : ℝ → X →L[ℝ] X}
    (hA : Continuous A) {U : ℝ → X ≃L[ℝ] X} {P Q P₁ P₂₃ P₄ : X →L[ℝ] X} {β α : ℝ}
    (hT : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1)
    {g : ℝ → X} (hg_cont : Continuous g) {φ : ℝ → ℝ} (hφ : Integrable φ volume)
    (hg_bdd : ∀ s : ℝ, ‖g s‖ ≤ φ s) (t : ℝ) :
    Integrable (fun s : ℝ ↦ decompGreen U P₁ P₂₃ P₄ t s (g s)) volume := by
  rcases decomp_projections_eq hT hP_eq hQ_eq hsum_eq with ⟨hP₁, hP₂₃, hP₄⟩
  have hae : (fun s : ℝ ↦ decompGreen U P₁ P₂₃ P₄ t s (g s)) =ᶠ[ae volume]
      fun s : ℝ ↦ trichotomyGreen U P Q t s (g s) := by
    rw [hP₁, hP₂₃, hP₄]
    exact (decompGreen_ae_eq_trichotomyGreen U hT.2.2.2.2.2.2.1 t).mono fun s hs ↦
      congrArg (· (g s)) hs
  exact (integrable_trichotomyGreen_apply_of_integrable_bound hA hT hg_cont ⟨φ, hφ, hg_bdd⟩ t).congr
    hae.symm

private lemma mapsTo_decompOp_holderCone {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q P₁ P₂₃ P₄ : X →L[ℝ] X} {β α κ₁ κ₂ c₁ : ℝ}
    (hT : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1)
    (hκ₁_nn : 0 ≤ κ₁) (hκ₂_nn : 0 ≤ κ₂)
    (hκ₁ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₁ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₁)
    (hκ₂ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₄ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₂)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {φ ψ : ℝ → ℝ} (hφ : Integrable φ volume)
    (hφ_nn : ∀ t : ℝ, 0 ≤ φ t) (hψ_nn : ∀ t : ℝ, 0 ≤ ψ t)
    (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ φ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    (hφ_int : ∫ t : ℝ, φ t < c₁)
    {Δ₁ : ℝ → ℝ → ℝ} (hΔ₁_nn : ∀ s t : ℝ, 0 ≤ Δ₁ s t)
    (hΔ₁_flow : ∀ s t : ℝ, ∀ y₁ y₂ : X,
      ‖linearFlow A s t y₁ - linearFlow A s t y₂‖ ≤ Δ₁ s t * ‖y₁ - y₂‖)
    {p q : ℝ} (hp : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    {M : ℝ → ℝ} (hM : ∀ t : ℝ, max (ψ t) (2 * (φ t) ^ (1 - q) * (ψ t) ^ q) ≤ M t)
    (hΔ₁_int : ∀ t : ℝ,
      Integrable (fun s : ℝ ↦ ‖decompGreen U P₁ P₂₃ P₄ t s‖ * M s * (Δ₁ s t) ^ q) volume)
    (hΔ₁_bound : ∀ t : ℝ,
      ∫ s : ℝ, ‖decompGreen U P₁ P₂₃ P₄ t s‖ * M s * (Δ₁ s t) ^ q ≤ p / (1 + p)) :
    MapsTo (decompOp hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂ hf hφ hf_bdd hφ_int)
      (holderCone (X := X) p q) (holderCone (X := X) p q) := by
  intro w hw t y₁ y₂
  let g : X → ℝ → X := fun y s ↦
    f s (linearFlow A s t y + w (s, linearFlow A s t y))
  have hg_cont : ∀ y : X, Continuous (g y) := fun y ↦ by
    have hflow_s : Continuous (fun s : ℝ ↦ linearFlow A s t y) :=
      (continuous_linearFlow hA).comp ((continuous_id : Continuous (id : ℝ → ℝ)).prodMk
        (continuous_const (y := (t, y))))
    exact hf.comp (continuous_id.prodMk (hflow_s.add (w.continuous.comp
      (continuous_id.prodMk hflow_s))))
  have hint₁ := integrable_decompGreen_apply_of_integrable_bound hA hT hP_eq hQ_eq hsum_eq
    (hg_cont y₁) hφ (fun s ↦ hf_bdd s _) t
  have hint₂ := integrable_decompGreen_apply_of_integrable_bound hA hT hP_eq hQ_eq hsum_eq
    (hg_cont y₂) hφ (fun s ↦ hf_bdd s _) t
  have hsub_eq :
      decompOp hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂ hf hφ hf_bdd hφ_int w (t, y₁) -
        decompOp hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂ hf hφ hf_bdd hφ_int w (t, y₂) =
      ∫ s : ℝ, decompGreen U P₁ P₂₃ P₄ t s (g y₁ s - g y₂ s) := by
    simp only [decompOp_apply]
    rw [← integral_sub hint₁ hint₂]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    exact ((decompGreen U P₁ P₂₃ P₄ t s).map_sub _ _).symm
  have hpoint : ∀ s : ℝ,
      ‖decompGreen U P₁ P₂₃ P₄ t s (g y₁ s - g y₂ s)‖ ≤
        (‖decompGreen U P₁ P₂₃ P₄ t s‖ * M s * (Δ₁ s t) ^ q) * ((1 + p) * ‖y₁ - y₂‖ ^ q) := by
    intro s
    have hMs_left : ψ s ≤ M s := (max_le_iff.mp (hM s)).1
    have hMs_right : 2 * (φ s) ^ (1 - q) * (ψ s) ^ q ≤ M s := (max_le_iff.mp (hM s)).2
    have hMs_nn : 0 ≤ M s := (hψ_nn s).trans hMs_left
    set z₁ : X := linearFlow A s t y₁
    set z₂ : X := linearFlow A s t y₂
    set u₁ : X := z₁ + w (s, z₁)
    set u₂ : X := z₂ + w (s, z₂)
    set d : ℝ := ‖z₁ - z₂‖
    have hd : 0 ≤ d := norm_nonneg _
    have hu_le : ‖u₁ - u₂‖ ≤ d + p * d ^ q := by
      have hsub : u₁ - u₂ = (z₁ - z₂) + (w (s, z₁) - w (s, z₂)) := by
        dsimp only [u₁, u₂]; abel
      calc ‖u₁ - u₂‖ = ‖(z₁ - z₂) + (w (s, z₁) - w (s, z₂))‖ := congrArg norm hsub
        _ ≤ ‖z₁ - z₂‖ + ‖w (s, z₁) - w (s, z₂)‖ := norm_add_le _ _
        _ ≤ d + p * d ^ q := add_le_add le_rfl (hw s z₁ z₂)
    have hbdd_2φ : ‖g y₁ s - g y₂ s‖ ≤ 2 * φ s := by
      calc ‖f s u₁ - f s u₂‖ ≤ ‖f s u₁‖ + ‖f s u₂‖ := norm_sub_le _ _
        _ ≤ φ s + φ s := add_le_add (hf_bdd s u₁) (hf_bdd s u₂)
        _ = 2 * φ s := by ring
    have hlip_u : ‖g y₁ s - g y₂ s‖ ≤ ψ s * (d + p * d ^ q) :=
      (hf_lip s u₁ u₂).trans (mul_le_mul_of_nonneg_left hu_le (hψ_nn s))
    have hrpow_u : ‖g y₁ s - g y₂ s‖ ≤
        2 * (φ s) ^ (1 - q) * (ψ s) ^ q * (d + p * d ^ q) ^ q :=
      norm_sub_le_two_mul_rpow (hφ_nn s) (hψ_nn s) (by positivity) hq₀ hq₁ hbdd_2φ hlip_u
    have hfg_le : ‖g y₁ s - g y₂ s‖ ≤ M s * (1 + p) * d ^ q :=
      (le_min hlip_u hrpow_u).trans
        (min_mul_add_rpow_le (hφ_nn s) hd hp hq₀ hq₁ (hψ_nn s) hMs_left hMs_right)
    have hd_pow : d ^ q ≤ (Δ₁ s t) ^ q * ‖y₁ - y₂‖ ^ q := by
      calc d ^ q ≤ (Δ₁ s t * ‖y₁ - y₂‖) ^ q :=
            Real.rpow_le_rpow hd (hΔ₁_flow s t y₁ y₂) hq₀.le
        _ = (Δ₁ s t) ^ q * ‖y₁ - y₂‖ ^ q := Real.mul_rpow (hΔ₁_nn s t) (norm_nonneg _)
    calc ‖decompGreen U P₁ P₂₃ P₄ t s (g y₁ s - g y₂ s)‖
      _ ≤ ‖decompGreen U P₁ P₂₃ P₄ t s‖ * ‖g y₁ s - g y₂ s‖ :=
          (decompGreen U P₁ P₂₃ P₄ t s).le_opNorm _
      _ ≤ ‖decompGreen U P₁ P₂₃ P₄ t s‖ * (M s * (1 + p) * d ^ q) :=
          mul_le_mul_of_nonneg_left hfg_le (norm_nonneg _)
      _ ≤ ‖decompGreen U P₁ P₂₃ P₄ t s‖ * (M s * (1 + p) * ((Δ₁ s t) ^ q * ‖y₁ - y₂‖ ^ q)) := by
          gcongr
      _ = (‖decompGreen U P₁ P₂₃ P₄ t s‖ * M s * (Δ₁ s t) ^ q) *
            ((1 + p) * ‖y₁ - y₂‖ ^ q) := by ring
  rw [hsub_eq]
  have hp1 : 1 + p ≠ 0 := by linarith
  have hint_sub :
      Integrable (fun s : ℝ ↦ ‖decompGreen U P₁ P₂₃ P₄ t s (g y₁ s - g y₂ s)‖) volume :=
    (hint₁.sub hint₂).norm.congr (Eventually.of_forall fun s ↦ by
      dsimp only [Pi.sub_apply]
      rw [← (decompGreen U P₁ P₂₃ P₄ t s).map_sub])
  calc ‖∫ s : ℝ, decompGreen U P₁ P₂₃ P₄ t s (g y₁ s - g y₂ s)‖
    _ ≤ ∫ s : ℝ, ‖decompGreen U P₁ P₂₃ P₄ t s (g y₁ s - g y₂ s)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s : ℝ, (‖decompGreen U P₁ P₂₃ P₄ t s‖ * M s * (Δ₁ s t) ^ q) *
          ((1 + p) * ‖y₁ - y₂‖ ^ q) :=
        integral_mono hint_sub ((hΔ₁_int t).mul_const _) hpoint
    _ = (∫ s : ℝ, ‖decompGreen U P₁ P₂₃ P₄ t s‖ * M s * (Δ₁ s t) ^ q) *
          ((1 + p) * ‖y₁ - y₂‖ ^ q) := integral_mul_const _ _
    _ ≤ (p / (1 + p)) * ((1 + p) * ‖y₁ - y₂‖ ^ q) :=
        mul_le_mul_of_nonneg_right (hΔ₁_bound t) (by positivity)
    _ = p * ‖y₁ - y₂‖ ^ q := by field_simp [hp1]

/-- Spatial Hölder invariance of `decompFixedPoint` (Theorem 3.5). -/
theorem decompFixedPoint_mem_holderCone {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q P₁ P₂₃ P₄ : X →L[ℝ] X} {β α κ₁ κ₂ c₁ c₂ : ℝ}
    (hT : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1)
    (hκ₁_nn : 0 ≤ κ₁) (hκ₂_nn : 0 ≤ κ₂)
    (hκ₁ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₁ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₁)
    (hκ₂ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₄ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₂)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {φ ψ : ℝ → ℝ} (hφ : Integrable φ volume) (hψ : Integrable ψ volume)
    (hφ_nn : ∀ t : ℝ, 0 ≤ φ t) (hψ_nn : ∀ t : ℝ, 0 ≤ ψ t)
    (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ φ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    (hφ_int : ∫ t : ℝ, φ t < c₁) (hψ_int : ∫ t : ℝ, ψ t < c₂)
    (hc₂ : 0 < c₂) (hsmall : (β + 2 * κ₁ + 2 * κ₂) * c₂ < 1)
    {Δ₁ : ℝ → ℝ → ℝ} (hΔ₁_nn : ∀ s t : ℝ, 0 ≤ Δ₁ s t)
    (hΔ₁_flow : ∀ s t : ℝ, ∀ y₁ y₂ : X,
      ‖linearFlow A s t y₁ - linearFlow A s t y₂‖ ≤ Δ₁ s t * ‖y₁ - y₂‖)
    {p q : ℝ} (hp : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    {M : ℝ → ℝ} (hM : ∀ t : ℝ, max (ψ t) (2 * (φ t) ^ (1 - q) * (ψ t) ^ q) ≤ M t)
    (hΔ₁_int : ∀ t : ℝ,
      Integrable (fun s : ℝ ↦ ‖decompGreen U P₁ P₂₃ P₄ t s‖ * M s * (Δ₁ s t) ^ q) volume)
    (hΔ₁_bound : ∀ t : ℝ,
      ∫ s : ℝ, ‖decompGreen U P₁ P₂₃ P₄ t s‖ * M s * (Δ₁ s t) ^ q ≤ p / (1 + p)) :
    decompFixedPoint hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
      hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall ∈ holderCone (X := X) p q := by
  rw [decompFixedPoint_eq_fixedPoint]
  exact fixedPoint_mem_of_isClosed
    (contractingWith_decompOp hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
      hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall)
    (isClosed_holderCone p q) 0 (zero_mem_holderCone hp.le)
    (mapsTo_decompOp_holderCone hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
      hf hφ hφ_nn hψ_nn hf_bdd hf_lip hφ_int hΔ₁_nn hΔ₁_flow hp hq₀ hq₁ hM hΔ₁_int hΔ₁_bound)

/-- Pointwise spatial `(p, q)`-Hölder estimate for `decompFixedPoint`. -/
theorem norm_decompFixedPoint_sub_le {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q P₁ P₂₃ P₄ : X →L[ℝ] X} {β α κ₁ κ₂ c₁ c₂ : ℝ}
    (hT : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1)
    (hκ₁_nn : 0 ≤ κ₁) (hκ₂_nn : 0 ≤ κ₂)
    (hκ₁ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₁ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₁)
    (hκ₂ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₄ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₂)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {φ ψ : ℝ → ℝ} (hφ : Integrable φ volume) (hψ : Integrable ψ volume)
    (hφ_nn : ∀ t : ℝ, 0 ≤ φ t) (hψ_nn : ∀ t : ℝ, 0 ≤ ψ t)
    (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ φ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    (hφ_int : ∫ t : ℝ, φ t < c₁) (hψ_int : ∫ t : ℝ, ψ t < c₂)
    (hc₂ : 0 < c₂) (hsmall : (β + 2 * κ₁ + 2 * κ₂) * c₂ < 1)
    {Δ₁ : ℝ → ℝ → ℝ} (hΔ₁_nn : ∀ s t : ℝ, 0 ≤ Δ₁ s t)
    (hΔ₁_flow : ∀ s t : ℝ, ∀ y₁ y₂ : X,
      ‖linearFlow A s t y₁ - linearFlow A s t y₂‖ ≤ Δ₁ s t * ‖y₁ - y₂‖)
    {p q : ℝ} (hp : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    {M : ℝ → ℝ} (hM : ∀ t : ℝ, max (ψ t) (2 * (φ t) ^ (1 - q) * (ψ t) ^ q) ≤ M t)
    (hΔ₁_int : ∀ t : ℝ,
      Integrable (fun s : ℝ ↦ ‖decompGreen U P₁ P₂₃ P₄ t s‖ * M s * (Δ₁ s t) ^ q) volume)
    (hΔ₁_bound : ∀ t : ℝ,
      ∫ s : ℝ, ‖decompGreen U P₁ P₂₃ P₄ t s‖ * M s * (Δ₁ s t) ^ q ≤ p / (1 + p))
    (t : ℝ) (y₁ y₂ : X) :
    ‖decompFixedPoint hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
        hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall (t, y₁) -
      decompFixedPoint hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
        hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall (t, y₂)‖ ≤
      p * ‖y₁ - y₂‖ ^ q :=
  decompFixedPoint_mem_holderCone hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
    hf hφ hψ hφ_nn hψ_nn hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall
    hΔ₁_nn hΔ₁_flow hp hq₀ hq₁ hM hΔ₁_int hΔ₁_bound t y₁ y₂

/-- Local `(1 + p, q)`-Hölder norm estimate for `decompConjH` when `‖y₁ - y₂‖ ≤ 1`
(Theorem 3.5). -/
theorem norm_decompConjH_sub_le {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q P₁ P₂₃ P₄ : X →L[ℝ] X} {β α κ₁ κ₂ c₁ c₂ : ℝ}
    (hT : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1)
    (hκ₁_nn : 0 ≤ κ₁) (hκ₂_nn : 0 ≤ κ₂)
    (hκ₁ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₁ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₁)
    (hκ₂ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₄ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₂)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {φ ψ : ℝ → ℝ} (hφ : Integrable φ volume) (hψ : Integrable ψ volume)
    (hφ_nn : ∀ t : ℝ, 0 ≤ φ t) (hψ_nn : ∀ t : ℝ, 0 ≤ ψ t)
    (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ φ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    (hφ_int : ∫ t : ℝ, φ t < c₁) (hψ_int : ∫ t : ℝ, ψ t < c₂)
    (hc₂ : 0 < c₂) (hsmall : (β + 2 * κ₁ + 2 * κ₂) * c₂ < 1)
    {Δ₁ : ℝ → ℝ → ℝ} (hΔ₁_nn : ∀ s t : ℝ, 0 ≤ Δ₁ s t)
    (hΔ₁_flow : ∀ s t : ℝ, ∀ y₁ y₂ : X,
      ‖linearFlow A s t y₁ - linearFlow A s t y₂‖ ≤ Δ₁ s t * ‖y₁ - y₂‖)
    {p q : ℝ} (hp : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    {M : ℝ → ℝ} (hM : ∀ t : ℝ, max (ψ t) (2 * (φ t) ^ (1 - q) * (ψ t) ^ q) ≤ M t)
    (hΔ₁_int : ∀ t : ℝ,
      Integrable (fun s : ℝ ↦ ‖decompGreen U P₁ P₂₃ P₄ t s‖ * M s * (Δ₁ s t) ^ q) volume)
    (hΔ₁_bound : ∀ t : ℝ,
      ∫ s : ℝ, ‖decompGreen U P₁ P₂₃ P₄ t s‖ * M s * (Δ₁ s t) ^ q ≤ p / (1 + p))
    (t : ℝ) {y₁ y₂ : X} (hy : ‖y₁ - y₂‖ ≤ 1) :
    ‖decompConjH hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
        hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall t y₁ -
      decompConjH hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
        hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall t y₂‖ ≤
      (1 + p) * ‖y₁ - y₂‖ ^ q := by
  let ϱ := decompFixedPoint hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
    hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall
  have hsub : decompConjH hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
      hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall t y₁ -
      decompConjH hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
      hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall t y₂ =
      (y₁ - y₂) + (ϱ (t, y₁) - ϱ (t, y₂)) := by
    simp only [decompConjH_apply, ϱ]; abel
  rw [hsub]
  calc ‖(y₁ - y₂) + (ϱ (t, y₁) - ϱ (t, y₂))‖
    _ ≤ ‖y₁ - y₂‖ + ‖ϱ (t, y₁) - ϱ (t, y₂)‖ := norm_add_le _ _
    _ ≤ ‖y₁ - y₂‖ ^ q + p * ‖y₁ - y₂‖ ^ q :=
        add_le_add (rpow_le_self_of_le_one (norm_nonneg _) hy hq₀ hq₁.le)
          (norm_decompFixedPoint_sub_le hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
            hf hφ hψ hφ_nn hψ_nn hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall
            hΔ₁_nn hΔ₁_flow hp hq₀ hq₁ hM hΔ₁_int hΔ₁_bound t y₁ y₂)
    _ = (1 + p) * ‖y₁ - y₂‖ ^ q := by ring

/-- Local `HolderOnWith` certificate for `decompConjH t` on `Metric.ball y₀ (1 / 2)`
(Theorem 3.5). -/
theorem holderOnWith_decompConjH_ball {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q P₁ P₂₃ P₄ : X →L[ℝ] X} {β α κ₁ κ₂ c₁ c₂ : ℝ}
    (hT : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1)
    (hκ₁_nn : 0 ≤ κ₁) (hκ₂_nn : 0 ≤ κ₂)
    (hκ₁ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₁ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₁)
    (hκ₂ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₄ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₂)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {φ ψ : ℝ → ℝ} (hφ : Integrable φ volume) (hψ : Integrable ψ volume)
    (hφ_nn : ∀ t : ℝ, 0 ≤ φ t) (hψ_nn : ∀ t : ℝ, 0 ≤ ψ t)
    (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ φ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    (hφ_int : ∫ t : ℝ, φ t < c₁) (hψ_int : ∫ t : ℝ, ψ t < c₂)
    (hc₂ : 0 < c₂) (hsmall : (β + 2 * κ₁ + 2 * κ₂) * c₂ < 1)
    {Δ₁ : ℝ → ℝ → ℝ} (hΔ₁_nn : ∀ s t : ℝ, 0 ≤ Δ₁ s t)
    (hΔ₁_flow : ∀ s t : ℝ, ∀ y₁ y₂ : X,
      ‖linearFlow A s t y₁ - linearFlow A s t y₂‖ ≤ Δ₁ s t * ‖y₁ - y₂‖)
    {p q : ℝ} (hp : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    {M : ℝ → ℝ} (hM : ∀ t : ℝ, max (ψ t) (2 * (φ t) ^ (1 - q) * (ψ t) ^ q) ≤ M t)
    (hΔ₁_int : ∀ t : ℝ,
      Integrable (fun s : ℝ ↦ ‖decompGreen U P₁ P₂₃ P₄ t s‖ * M s * (Δ₁ s t) ^ q) volume)
    (hΔ₁_bound : ∀ t : ℝ,
      ∫ s : ℝ, ‖decompGreen U P₁ P₂₃ P₄ t s‖ * M s * (Δ₁ s t) ^ q ≤ p / (1 + p))
    (t : ℝ) (y₀ : X) :
    HolderOnWith ⟨1 + p, by linarith⟩ ⟨q, hq₀.le⟩
      (decompConjH hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
        hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall t) (Metric.ball y₀ (1 / 2)) :=
  holderOnWith_ball_of_norm_sub_le (by linarith) hq₀
    (fun _ _ hy ↦ norm_decompConjH_sub_le hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
      hf hφ hψ hφ_nn hψ_nn hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall
      hΔ₁_nn hΔ₁_flow hp hq₀ hq₁ hM hΔ₁_int hΔ₁_bound t hy) y₀

/-- Local `(1 + p, q)`-Hölder norm estimate for `decompConjL` when `‖x₁ - x₂‖ ≤ 1`
(Theorem 3.5). -/
theorem norm_decompConjL_sub_le {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q P₁ P₂₃ P₄ : X →L[ℝ] X} {β α : ℝ}
    (hT : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {φ ψ : ℝ → ℝ} (hφ : Integrable φ volume) (hψ : Integrable ψ volume)
    (hφ_nn : ∀ t : ℝ, 0 ≤ φ t) (hψ_nn : ∀ t : ℝ, 0 ≤ ψ t)
    (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ φ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    {Δ₂ : ℝ → ℝ → ℝ} (hΔ₂_nn : ∀ s t : ℝ, 0 ≤ Δ₂ s t)
    (hΔ₂_flow : ∀ s t : ℝ, ∀ x₁ x₂ : X,
      ‖nonlinearFlow A f s t x₁ - nonlinearFlow A f s t x₂‖ ≤ Δ₂ s t * ‖x₁ - x₂‖)
    {p q : ℝ} (hp : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    {M : ℝ → ℝ} (hM : ∀ t : ℝ, max (ψ t) (2 * (φ t) ^ (1 - q) * (ψ t) ^ q) ≤ M t)
    (hΔ₂_int : ∀ t : ℝ,
      Integrable (fun s : ℝ ↦ ‖decompGreen U P₁ P₂₃ P₄ t s‖ * M s * (Δ₂ s t) ^ q) volume)
    (hΔ₂_bound : ∀ t : ℝ,
      ∫ s : ℝ, ‖decompGreen U P₁ P₂₃ P₄ t s‖ * M s * (Δ₂ s t) ^ q ≤ p / (1 + p))
    (t : ℝ) {x₁ x₂ : X} (hx : ‖x₁ - x₂‖ ≤ 1) :
    ‖decompConjL U P₁ P₂₃ P₄ A f t x₁ - decompConjL U P₁ P₂₃ P₄ A f t x₂‖ ≤
      (1 + p) * ‖x₁ - x₂‖ ^ q := by
  have hnl_cont := continuous_nonlinearFlow hA hf hψ.locallyIntegrable hψ_nn hf_lip
  let g : X → ℝ → X := fun x s ↦ f s (nonlinearFlow A f s t x)
  have hg_cont : ∀ x : X, Continuous (g x) := fun x ↦
    hf.comp (continuous_id.prodMk (hnl_cont.comp ((continuous_id : Continuous (id : ℝ → ℝ)).prodMk
      (continuous_const (y := (t, x))))))
  have hint₁ := integrable_decompGreen_apply_of_integrable_bound hA hT hP_eq hQ_eq hsum_eq
    (hg_cont x₁) hφ (fun s ↦ hf_bdd s _) t
  have hint₂ := integrable_decompGreen_apply_of_integrable_bound hA hT hP_eq hQ_eq hsum_eq
    (hg_cont x₂) hφ (fun s ↦ hf_bdd s _) t
  have hsub_eq :
      decompConjL U P₁ P₂₃ P₄ A f t x₁ - decompConjL U P₁ P₂₃ P₄ A f t x₂ =
      (x₁ - x₂) - ∫ s : ℝ, decompGreen U P₁ P₂₃ P₄ t s (g x₁ s - g x₂ s) := by
    simp only [decompConjL_apply]
    change (x₁ - ∫ s : ℝ, decompGreen U P₁ P₂₃ P₄ t s (g x₁ s)) -
        (x₂ - ∫ s : ℝ, decompGreen U P₁ P₂₃ P₄ t s (g x₂ s)) = _
    rw [sub_sub_sub_comm, ← integral_sub hint₁ hint₂]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun s ↦
      ((decompGreen U P₁ P₂₃ P₄ t s).map_sub _ _).symm)
  have hpoint : ∀ s : ℝ,
      ‖decompGreen U P₁ P₂₃ P₄ t s (g x₁ s - g x₂ s)‖ ≤
        (‖decompGreen U P₁ P₂₃ P₄ t s‖ * M s * (Δ₂ s t) ^ q) * ((1 + p) * ‖x₁ - x₂‖ ^ q) := by
    intro s
    have hMs_left : ψ s ≤ M s := (max_le_iff.mp (hM s)).1
    have hMs_right : 2 * (φ s) ^ (1 - q) * (ψ s) ^ q ≤ M s := (max_le_iff.mp (hM s)).2
    have hMs_nn : 0 ≤ M s := (hψ_nn s).trans hMs_left
    set d : ℝ := ‖nonlinearFlow A f s t x₁ - nonlinearFlow A f s t x₂‖
    have hd : 0 ≤ d := norm_nonneg _
    have hbdd_2φ : ‖g x₁ s - g x₂ s‖ ≤ 2 * φ s := by
      calc ‖g x₁ s - g x₂ s‖ ≤ ‖g x₁ s‖ + ‖g x₂ s‖ := norm_sub_le _ _
        _ ≤ φ s + φ s := add_le_add (hf_bdd s _) (hf_bdd s _)
        _ = 2 * φ s := by ring
    have hlip_d : ‖g x₁ s - g x₂ s‖ ≤ ψ s * d := hf_lip s _ _
    have hrpow_d : ‖g x₁ s - g x₂ s‖ ≤ 2 * (φ s) ^ (1 - q) * (ψ s) ^ q * d ^ q :=
      norm_sub_le_two_mul_rpow (hφ_nn s) (hψ_nn s) hd hq₀ hq₁ hbdd_2φ hlip_d
    have hlip_add : ‖g x₁ s - g x₂ s‖ ≤ ψ s * (d + p * d ^ q) :=
      hlip_d.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (hψ_nn s))
    have hrpow_add : ‖g x₁ s - g x₂ s‖ ≤
        2 * (φ s) ^ (1 - q) * (ψ s) ^ q * (d + p * d ^ q) ^ q :=
      hrpow_d.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hd (le_add_of_nonneg_right (by positivity)) hq₀.le)
        (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (hφ_nn s) _))
          (Real.rpow_nonneg (hψ_nn s) _)))
    have hfg_le : ‖g x₁ s - g x₂ s‖ ≤ M s * (1 + p) * d ^ q :=
      (le_min hlip_add hrpow_add).trans
        (min_mul_add_rpow_le (hφ_nn s) hd hp hq₀ hq₁ (hψ_nn s) hMs_left hMs_right)
    have hd_pow : d ^ q ≤ (Δ₂ s t) ^ q * ‖x₁ - x₂‖ ^ q := by
      calc d ^ q ≤ (Δ₂ s t * ‖x₁ - x₂‖) ^ q :=
            Real.rpow_le_rpow hd (hΔ₂_flow s t x₁ x₂) hq₀.le
        _ = (Δ₂ s t) ^ q * ‖x₁ - x₂‖ ^ q := Real.mul_rpow (hΔ₂_nn s t) (norm_nonneg _)
    calc ‖decompGreen U P₁ P₂₃ P₄ t s (g x₁ s - g x₂ s)‖
      _ ≤ ‖decompGreen U P₁ P₂₃ P₄ t s‖ * ‖g x₁ s - g x₂ s‖ :=
          (decompGreen U P₁ P₂₃ P₄ t s).le_opNorm _
      _ ≤ ‖decompGreen U P₁ P₂₃ P₄ t s‖ * (M s * (1 + p) * d ^ q) :=
          mul_le_mul_of_nonneg_left hfg_le (norm_nonneg _)
      _ ≤ ‖decompGreen U P₁ P₂₃ P₄ t s‖ * (M s * (1 + p) * ((Δ₂ s t) ^ q * ‖x₁ - x₂‖ ^ q)) := by
          gcongr
      _ = (‖decompGreen U P₁ P₂₃ P₄ t s‖ * M s * (Δ₂ s t) ^ q) *
            ((1 + p) * ‖x₁ - x₂‖ ^ q) := by ring
  have hp1 : 1 + p ≠ 0 := by linarith
  have hint_sub :
      Integrable (fun s : ℝ ↦ ‖decompGreen U P₁ P₂₃ P₄ t s (g x₁ s - g x₂ s)‖) volume :=
    (hint₁.sub hint₂).norm.congr (Eventually.of_forall fun s ↦ by
      dsimp only [Pi.sub_apply]
      rw [← (decompGreen U P₁ P₂₃ P₄ t s).map_sub])
  have hint_le :
      ‖∫ s : ℝ, decompGreen U P₁ P₂₃ P₄ t s (g x₁ s - g x₂ s)‖ ≤ p * ‖x₁ - x₂‖ ^ q := by
    calc ‖∫ s : ℝ, decompGreen U P₁ P₂₃ P₄ t s (g x₁ s - g x₂ s)‖
      _ ≤ ∫ s : ℝ, ‖decompGreen U P₁ P₂₃ P₄ t s (g x₁ s - g x₂ s)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ s : ℝ, (‖decompGreen U P₁ P₂₃ P₄ t s‖ * M s * (Δ₂ s t) ^ q) *
            ((1 + p) * ‖x₁ - x₂‖ ^ q) :=
          integral_mono hint_sub ((hΔ₂_int t).mul_const _) hpoint
      _ = (∫ s : ℝ, ‖decompGreen U P₁ P₂₃ P₄ t s‖ * M s * (Δ₂ s t) ^ q) *
            ((1 + p) * ‖x₁ - x₂‖ ^ q) := integral_mul_const _ _
      _ ≤ (p / (1 + p)) * ((1 + p) * ‖x₁ - x₂‖ ^ q) :=
          mul_le_mul_of_nonneg_right (hΔ₂_bound t) (by positivity)
      _ = p * ‖x₁ - x₂‖ ^ q := by field_simp [hp1]
  rw [hsub_eq]
  calc ‖(x₁ - x₂) - ∫ s : ℝ, decompGreen U P₁ P₂₃ P₄ t s (g x₁ s - g x₂ s)‖
    _ ≤ ‖x₁ - x₂‖ + ‖∫ s : ℝ, decompGreen U P₁ P₂₃ P₄ t s (g x₁ s - g x₂ s)‖ := norm_sub_le _ _
    _ ≤ ‖x₁ - x₂‖ ^ q + p * ‖x₁ - x₂‖ ^ q :=
        add_le_add (rpow_le_self_of_le_one (norm_nonneg _) hx hq₀ hq₁.le) hint_le
    _ = (1 + p) * ‖x₁ - x₂‖ ^ q := by ring

/-- Local `HolderOnWith` certificate for `decompConjL t` on `Metric.ball x₀ (1 / 2)`
(Theorem 3.5). -/
theorem holderOnWith_decompConjL_ball {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q P₁ P₂₃ P₄ : X →L[ℝ] X} {β α : ℝ}
    (hT : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {φ ψ : ℝ → ℝ} (hφ : Integrable φ volume) (hψ : Integrable ψ volume)
    (hφ_nn : ∀ t : ℝ, 0 ≤ φ t) (hψ_nn : ∀ t : ℝ, 0 ≤ ψ t)
    (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ φ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    {Δ₂ : ℝ → ℝ → ℝ} (hΔ₂_nn : ∀ s t : ℝ, 0 ≤ Δ₂ s t)
    (hΔ₂_flow : ∀ s t : ℝ, ∀ x₁ x₂ : X,
      ‖nonlinearFlow A f s t x₁ - nonlinearFlow A f s t x₂‖ ≤ Δ₂ s t * ‖x₁ - x₂‖)
    {p q : ℝ} (hp : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    {M : ℝ → ℝ} (hM : ∀ t : ℝ, max (ψ t) (2 * (φ t) ^ (1 - q) * (ψ t) ^ q) ≤ M t)
    (hΔ₂_int : ∀ t : ℝ,
      Integrable (fun s : ℝ ↦ ‖decompGreen U P₁ P₂₃ P₄ t s‖ * M s * (Δ₂ s t) ^ q) volume)
    (hΔ₂_bound : ∀ t : ℝ,
      ∫ s : ℝ, ‖decompGreen U P₁ P₂₃ P₄ t s‖ * M s * (Δ₂ s t) ^ q ≤ p / (1 + p))
    (t : ℝ) (x₀ : X) :
    HolderOnWith ⟨1 + p, by linarith⟩ ⟨q, hq₀.le⟩
      (decompConjL U P₁ P₂₃ P₄ A f t) (Metric.ball x₀ (1 / 2)) :=
  holderOnWith_ball_of_norm_sub_le (by linarith) hq₀
    (fun _ _ hx ↦ norm_decompConjL_sub_le hA hT hP_eq hQ_eq hsum_eq
      hf hφ hψ hφ_nn hψ_nn hf_bdd hf_lip hΔ₂_nn hΔ₂_flow hp hq₀ hq₁ hM hΔ₂_int hΔ₂_bound t hx) x₀

/-- Theorem 3.5: under the hypotheses of
Theorem 3.4 together with flow separation kernels `Δ₁, Δ₂` satisfying
`∫ ‖G̃(t, s)‖ M(s) Δᵢ(s, t)^q ds ≤ p / (1 + p)` (`i = 1, 2`), `(decompConjL, decompConjH)` is a
locally `(1 + p, q)`-Hölder equivalent function pair between `x' = A(t) x + f(t, x)` and
`y' = A(t) y`. -/
theorem isHolderEquivalentFunctionPair_of_decompGreen_integrable {A : ℝ → X →L[ℝ] X}
    (hA : Continuous A) {U : ℝ → X ≃L[ℝ] X} {P Q P₁ P₂₃ P₄ : X →L[ℝ] X}
    {β α κ₁ κ₂ c₁ c₂ : ℝ} (hT : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1)
    (hκ₁_nn : 0 ≤ κ₁) (hκ₂_nn : 0 ≤ κ₂)
    (hκ₁ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₁ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₁)
    (hκ₂ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₄ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₂)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {φ ψ : ℝ → ℝ} (hφ : Integrable φ volume) (hψ : Integrable ψ volume)
    (hφ_nn : ∀ t : ℝ, 0 ≤ φ t) (hψ_nn : ∀ t : ℝ, 0 ≤ ψ t)
    (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ φ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    (hφ_int : ∫ t : ℝ, φ t < c₁) (hψ_int : ∫ t : ℝ, ψ t < c₂)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hsmall : (β + 2 * κ₁ + 2 * κ₂) * c₂ < 1)
    {Δ₁ Δ₂ : ℝ → ℝ → ℝ} (hΔ₁_nn : ∀ s t : ℝ, 0 ≤ Δ₁ s t)
    (hΔ₁_flow : ∀ s t : ℝ, ∀ y₁ y₂ : X,
      ‖linearFlow A s t y₁ - linearFlow A s t y₂‖ ≤ Δ₁ s t * ‖y₁ - y₂‖)
    (hΔ₂_nn : ∀ s t : ℝ, 0 ≤ Δ₂ s t)
    (hΔ₂_flow : ∀ s t : ℝ, ∀ x₁ x₂ : X,
      ‖nonlinearFlow A f s t x₁ - nonlinearFlow A f s t x₂‖ ≤ Δ₂ s t * ‖x₁ - x₂‖)
    {p q : ℝ} (hp : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    {M : ℝ → ℝ} (hM : ∀ t : ℝ, max (ψ t) (2 * (φ t) ^ (1 - q) * (ψ t) ^ q) ≤ M t)
    (hΔ₁_int : ∀ t : ℝ,
      Integrable (fun s : ℝ ↦ ‖decompGreen U P₁ P₂₃ P₄ t s‖ * M s * (Δ₁ s t) ^ q) volume)
    (hΔ₁_bound : ∀ t : ℝ,
      ∫ s : ℝ, ‖decompGreen U P₁ P₂₃ P₄ t s‖ * M s * (Δ₁ s t) ^ q ≤ p / (1 + p))
    (hΔ₂_int : ∀ t : ℝ,
      Integrable (fun s : ℝ ↦ ‖decompGreen U P₁ P₂₃ P₄ t s‖ * M s * (Δ₂ s t) ^ q) volume)
    (hΔ₂_bound : ∀ t : ℝ,
      ∫ s : ℝ, ‖decompGreen U P₁ P₂₃ P₄ t s‖ * M s * (Δ₂ s t) ^ q ≤ p / (1 + p)) :
    IsHolderEquivalentFunctionPair A f
      (decompConjL U P₁ P₂₃ P₄ A f)
      (decompConjH hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
        hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall)
      ⟨1 + p, by linarith⟩ ⟨q, hq₀.le⟩ :=
  ⟨isEquivalentFunctionPair_decompConj hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
      hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₁ hc₂ hsmall,
    holderOnWith_decompConjL_ball hA hT hP_eq hQ_eq hsum_eq
      hf hφ hψ hφ_nn hψ_nn hf_bdd hf_lip hΔ₂_nn hΔ₂_flow hp hq₀ hq₁ hM hΔ₂_int hΔ₂_bound,
    holderOnWith_decompConjH_ball hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
      hf hφ hψ hφ_nn hψ_nn hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall
      hΔ₁_nn hΔ₁_flow hp hq₀ hq₁ hM hΔ₁_int hΔ₁_bound⟩

end IntegrableHolder

/-! ### 4. Joint Non-Vacuity on Scalar Examples 5.1 and 5.2 -/

section ScalarHolderExamples

private lemma clm_real_norm_eq_norm_one (T : ℝ →L[ℝ] ℝ) : ‖T‖ = ‖T 1‖ := by
  refine le_antisymm ?_ (by simpa only [norm_one, mul_one] using T.le_opNorm 1)
  refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg _) fun x ↦ ?_
  have hx : T x = x * T 1 := by simpa only [smul_eq_mul, mul_one] using T.map_smul x 1
  simp only [hx, norm_mul, mul_comm, le_rfl]

private lemma norm_negTanhGen_le (t : ℝ) : ‖negTanhGen t‖ ≤ 1 := by
  have hpos : 0 < Real.exp t + Real.exp (-t) := add_pos (Real.exp_pos t) (Real.exp_pos (-t))
  have habs : |negTanhCoeff t| ≤ 1 := by
    rw [negTanhCoeff_def, abs_div, abs_neg, abs_of_pos hpos, div_le_one hpos]
    calc |Real.exp t - Real.exp (-t)|
      _ ≤ |Real.exp t| + |Real.exp (-t)| := abs_sub _ _
      _ = Real.exp t + Real.exp (-t) := by
          rw [abs_of_pos (Real.exp_pos t), abs_of_pos (Real.exp_pos (-t))]
  rw [negTanhGen_def, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
  exact habs

private lemma norm_linearFlow_negTanhGen_sub_le (s t y₁ y₂ : ℝ) :
    ‖linearFlow negTanhGen s t y₁ - linearFlow negTanhGen s t y₂‖ ≤
      Real.exp |s - t| * ‖y₁ - y₂‖ := by
  simpa only [one_mul] using
    norm_linearFlow_sub_le continuous_negTanhGen norm_negTanhGen_le s t y₁ y₂

private lemma norm_nonlinearFlow_negTanhGen_sub_le {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : ∀ t x₁ x₂ : ℝ, ‖f t x₁ - f t x₂‖ ≤ L * ‖x₁ - x₂‖)
    (s t x₁ x₂ : ℝ) :
    ‖nonlinearFlow negTanhGen f s t x₁ - nonlinearFlow negTanhGen f s t x₂‖ ≤
      Real.exp ((1 + L) * |s - t|) * ‖x₁ - x₂‖ := by
  have hnn : ∀ τ : ℝ, 0 ≤ ‖negTanhGen τ‖ + L := fun τ ↦ add_nonneg (norm_nonneg _) hL
  have hle : ∀ τ : ℝ, ‖negTanhGen τ‖ + L ≤ 1 + L := fun τ ↦
    add_le_add (norm_negTanhGen_le τ) le_rfl
  have hint_abs : |∫ τ in t..s, (‖negTanhGen τ‖ + L)| ≤ (1 + L) * |s - t| := by
    rcases lt_or_ge t s with hts | hst
    · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hts.le fun τ _ ↦ hnn τ),
        abs_of_nonneg (sub_nonneg.mpr hts.le)]
      exact (intervalIntegral.integral_mono_on hts.le
        ((continuous_negTanhGen.norm.add continuous_const).intervalIntegrable t s)
        intervalIntegrable_const fun τ _ ↦ hle τ).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
    · rw [intervalIntegral.integral_symm, abs_neg,
        abs_of_nonneg (intervalIntegral.integral_nonneg hst fun τ _ ↦ hnn τ),
        abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
      exact (intervalIntegral.integral_mono_on hst
        ((continuous_negTanhGen.norm.add continuous_const).intervalIntegrable s t)
        intervalIntegrable_const fun τ _ ↦ hle τ).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
  exact (norm_nonlinearFlow_sub_le continuous_negTanhGen hf (locallyIntegrable_const L)
    (fun _ ↦ hL) hf_lip s t x₁ x₂).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hint_abs) (norm_nonneg _))

private lemma two_mul_rpow_half_mul_rpow_half {x : ℝ} (hx : 0 ≤ x) :
    2 * x ^ (1 - (1 / 2 : ℝ)) * x ^ (1 / 2 : ℝ) = 2 * x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · norm_num
  · calc 2 * x ^ (1 - (1 / 2 : ℝ)) * x ^ (1 / 2 : ℝ)
      _ = 2 * (x ^ (1 - (1 / 2 : ℝ)) * x ^ (1 / 2 : ℝ)) := by ring
      _ = 2 * x ^ ((1 - (1 / 2 : ℝ)) + (1 / 2 : ℝ)) := by rw [← Real.rpow_add hx_pos]
      _ = 2 * x := by norm_num

private lemma integrable_and_integral_exp_kernel_rpow (C : ℝ) {r : ℝ} (hr : r < 2) (t : ℝ) :
    Integrable
        (fun s : ℝ ↦ (C * Real.exp (-|t - s|)) * (Real.exp (r * |s - t|)) ^ (1 / 2 : ℝ))
        volume ∧
      (∫ s : ℝ, (C * Real.exp (-|t - s|)) * (Real.exp (r * |s - t|)) ^ (1 / 2 : ℝ)) =
        2 * C * ((2 - r) / 2)⁻¹ := by
  have hα : 0 < (2 - r) / 2 := by linarith
  have heq :
      (fun s : ℝ ↦ (C * Real.exp (-|t - s|)) * (Real.exp (r * |s - t|)) ^ (1 / 2 : ℝ)) =
      fun s : ℝ ↦ C * Real.exp (-((2 - r) / 2) * |t - s|) := by
    funext s
    rw [← Real.exp_mul, abs_sub_comm s t, mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [heq]
  exact ⟨(integrable_exp_neg_mul_abs hα t).const_mul C, integral_exp_neg_mul_abs hα C t⟩

private lemma norm_decompGreen_negTanh_le (t s : ℝ) :
    ‖decompGreen negTanhFund (0 : ℝ →L[ℝ] ℝ) 1 0 t s‖ ≤ 2 * Real.exp (-|t - s|) := by
  have hrew : decompGreen negTanhFund (0 : ℝ →L[ℝ] ℝ) 1 0 t s =
      if 0 ≤ s ∧ s ≤ t then
        (negTanhFund t : ℝ →L[ℝ] ℝ) * 1 * ((negTanhFund s).symm : ℝ →L[ℝ] ℝ)
      else if t ≤ s ∧ s < 0 then
        -((negTanhFund t : ℝ →L[ℝ] ℝ) * 1 * ((negTanhFund s).symm : ℝ →L[ℝ] ℝ))
      else 0 := by
    rw [decompGreen_def]; simp
  rw [hrew]
  split_ifs with h1 h2
  · rw [abs_of_nonneg (sub_nonneg.mpr h1.2)]
    simpa only [neg_one_mul] using isExpTrichotomyWith_negTanh.2.2.2.2.2.2.2.1 s t h1.1 h1.2
  · rw [norm_neg, abs_of_nonpos (sub_nonpos.mpr h2.1), neg_sub]
    simpa only [neg_one_mul] using
      isExpTrichotomyWith_negTanh.2.2.2.2.2.2.2.2.2.1 s t h2.1 h2.2.le
  · rw [norm_zero]; positivity

private lemma aestronglyMeasurable_norm_trichotomyGreen_negTanh (t : ℝ) :
    AEStronglyMeasurable (fun s : ℝ ↦ ‖trichotomyGreen negTanhFund 1 1 t s‖) volume := by
  have heq : (fun s : ℝ ↦ ‖trichotomyGreen negTanhFund 1 1 t s‖) =
      fun s : ℝ ↦ ‖trichotomyGreen negTanhFund 1 1 t s 1‖ :=
    funext fun s ↦ clm_real_norm_eq_norm_one _
  rw [heq]
  exact (integrable_trichotomyGreen_apply_of_bounded continuous_negTanhGen
    isExpTrichotomyWith_negTanh continuous_const ⟨1, fun _ ↦ by norm_num⟩
    t).norm.aestronglyMeasurable

private lemma aestronglyMeasurable_norm_decompGreen_negTanh (t : ℝ) :
    AEStronglyMeasurable
      (fun s : ℝ ↦ ‖decompGreen negTanhFund (0 : ℝ →L[ℝ] ℝ) 1 0 t s‖) volume := by
  refine (aestronglyMeasurable_norm_trichotomyGreen_negTanh t).congr ?_
  filter_upwards [decompGreen_ae_eq_trichotomyGreen
    (P := (1 : ℝ →L[ℝ] ℝ)) (Q := 1) negTanhFund (by simp) t] with s hs
  simpa only [mul_one, sub_self] using congrArg norm hs.symm

private lemma integrable_and_integral_trichotomyGreen_negTanh_rpow {r : ℝ} (hr : r < 2) (t : ℝ) :
    Integrable
        (fun s : ℝ ↦ ‖trichotomyGreen negTanhFund 1 1 t s‖ * (Real.exp (r * |s - t|)) ^ (1 / 2 : ℝ))
        volume ∧
      (∫ s : ℝ, ‖trichotomyGreen negTanhFund 1 1 t s‖ * (Real.exp (r * |s - t|)) ^ (1 / 2 : ℝ)) ≤
        4 * ((2 - r) / 2)⁻¹ := by
  have hmaj := integrable_and_integral_exp_kernel_rpow 2 hr t
  have hpt : ∀ s : ℝ,
      ‖trichotomyGreen negTanhFund 1 1 t s‖ * (Real.exp (r * |s - t|)) ^ (1 / 2 : ℝ) ≤
        (2 * Real.exp (-|t - s|)) * (Real.exp (r * |s - t|)) ^ (1 / 2 : ℝ) := fun s ↦
    mul_le_mul_of_nonneg_right
      (by simpa only [neg_one_mul] using norm_trichotomyGreen_le isExpTrichotomyWith_negTanh t s)
      (Real.rpow_nonneg (Real.exp_nonneg _) _)
  have hint :
      Integrable
        (fun s : ℝ ↦ ‖trichotomyGreen negTanhFund 1 1 t s‖ * (Real.exp (r * |s - t|)) ^ (1 / 2 : ℝ))
        volume := by
    refine hmaj.1.mono'
      ((aestronglyMeasurable_norm_trichotomyGreen_negTanh t).mul
        ((Real.continuous_exp.comp (continuous_const.mul
          (continuous_id.sub continuous_const).abs)).rpow_const
          (fun _ ↦ Or.inl (Real.exp_pos _).ne')).aestronglyMeasurable) ?_
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpt s
  refine ⟨hint, (integral_mono hint hmaj.1 hpt).trans_eq ?_⟩
  rw [hmaj.2]; ring

private lemma integrable_and_integral_decompGreen_negTanh_rpow {ε r : ℝ} (hε₀ : 0 ≤ ε)
    (hr : r < 2) (t : ℝ) :
    Integrable
        (fun s : ℝ ↦
          ‖decompGreen negTanhFund (0 : ℝ →L[ℝ] ℝ) 1 0 t s‖ * (2 * (ε * (1 + s ^ 2)⁻¹)) *
            (Real.exp (r * |s - t|)) ^ (1 / 2 : ℝ))
        volume ∧
      (∫ s : ℝ,
        ‖decompGreen negTanhFund (0 : ℝ →L[ℝ] ℝ) 1 0 t s‖ * (2 * (ε * (1 + s ^ 2)⁻¹)) *
          (Real.exp (r * |s - t|)) ^ (1 / 2 : ℝ)) ≤
        8 * ε * ((2 - r) / 2)⁻¹ := by
  have hmaj := integrable_and_integral_exp_kernel_rpow (4 * ε) hr t
  have hpt : ∀ s : ℝ,
      ‖decompGreen negTanhFund (0 : ℝ →L[ℝ] ℝ) 1 0 t s‖ * (2 * (ε * (1 + s ^ 2)⁻¹)) *
          (Real.exp (r * |s - t|)) ^ (1 / 2 : ℝ) ≤
        ((4 * ε) * Real.exp (-|t - s|)) * (Real.exp (r * |s - t|)) ^ (1 / 2 : ℝ) := fun s ↦ by
    have hinv : (1 + s ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg s])
    have hMs : 2 * (ε * (1 + s ^ 2)⁻¹) ≤ 2 * ε := by nlinarith
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul (norm_decompGreen_negTanh_le t s) hMs (by positivity) (by positivity)).trans_eq
        (by ring))
      (Real.rpow_nonneg (Real.exp_nonneg _) _)
  have hint :
      Integrable
        (fun s : ℝ ↦
          ‖decompGreen negTanhFund (0 : ℝ →L[ℝ] ℝ) 1 0 t s‖ * (2 * (ε * (1 + s ^ 2)⁻¹)) *
            (Real.exp (r * |s - t|)) ^ (1 / 2 : ℝ))
        volume := by
    refine hmaj.1.mono'
      (((aestronglyMeasurable_norm_decompGreen_negTanh t).mul
        (continuous_const.mul (continuous_const.mul ((continuous_const.add
          (continuous_id.pow 2)).inv₀
          (fun s : ℝ ↦ by change (1 : ℝ) + s ^ 2 ≠ 0; positivity)))).aestronglyMeasurable).mul
        ((Real.continuous_exp.comp (continuous_const.mul
          (continuous_id.sub continuous_const).abs)).rpow_const
          (fun _ ↦ Or.inl (Real.exp_pos _).ne')).aestronglyMeasurable) ?_
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpt s
  refine ⟨hint, (integral_mono hint hmaj.1 hpt).trans_eq ?_⟩
  rw [hmaj.2]; ring

/-- Joint continuity of the Example 5.1 nonlinearity `(t, x) ↦ δ * sin t * sin x`. -/
theorem continuous_negTanhSinSin (δ : ℝ) :
    Continuous (Function.uncurry fun t x : ℝ ↦ δ * Real.sin t * Real.sin x) :=
  ((continuous_const (y := δ)).mul (Real.continuous_sin.comp continuous_fst)).mul
    (Real.continuous_sin.comp continuous_snd)

/-- Uniform norm bound `‖δ * sin t * sin x‖ ≤ δ` for `0 ≤ δ`. -/
theorem norm_negTanhSinSin_le {δ : ℝ} (hδ₀ : 0 ≤ δ) (t x : ℝ) :
    ‖δ * Real.sin t * Real.sin x‖ ≤ δ := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hδ₀]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one t) hδ₀)
    (Real.abs_sin_le_one x) (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- Uniform spatial Lipschitz bound `‖δ * sin t * sin x₁ - δ * sin t * sin x₂‖ ≤ δ * ‖x₁ - x₂‖`. -/
theorem norm_negTanhSinSin_sub_le {δ : ℝ} (hδ₀ : 0 ≤ δ) (t x₁ x₂ : ℝ) :
    ‖δ * Real.sin t * Real.sin x₁ - δ * Real.sin t * Real.sin x₂‖ ≤ δ * ‖x₁ - x₂‖ := by
  have hsub : δ * Real.sin t * Real.sin x₁ - δ * Real.sin t * Real.sin x₂ =
      (δ * Real.sin t) * (Real.sin x₁ - Real.sin x₂) := by ring
  rw [Real.norm_eq_abs, hsub, abs_mul, abs_mul, abs_of_nonneg hδ₀, Real.norm_eq_abs]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one t) hδ₀)
    (Real.abs_sin_sub_sin_le x₁ x₂) (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- Integrable majorant `t ↦ ε * (1 + t ^ 2)⁻¹` for Example 5.2. -/
@[expose] noncomputable def example52Bound (ε t : ℝ) : ℝ := ε * (1 + t ^ 2)⁻¹

lemma example52Bound_def (ε t : ℝ) : example52Bound ε t = ε * (1 + t ^ 2)⁻¹ := rfl

@[simp, grind =]
lemma example52Bound_apply (ε t : ℝ) : example52Bound ε t = ε * (1 + t ^ 2)⁻¹ := rfl

/-- Integrability of `example52Bound ε` on `ℝ`. -/
theorem integrable_example52Bound (ε : ℝ) : Integrable (example52Bound ε) volume :=
  integrable_inv_one_add_sq.const_mul ε

/-- Smallness bound `∫ t : ℝ, example52Bound ε t < 1 / 3` when `ε < 1 / 33`. -/
theorem integral_example52Bound_lt {ε : ℝ} (hε : ε < 1 / 33) :
    ∫ t : ℝ, example52Bound ε t < 1 / 3 := by
  have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
  have hpi_le : Real.pi ≤ 4 := Real.pi_le_four
  simp only [example52Bound_apply, integral_const_mul, integral_univ_inv_one_add_sq]
  nlinarith

/-- Joint continuity of the Example 5.2 nonlinearity `(t, x) ↦ (ε / (1 + t ^ 2)) * sin x`. -/
theorem continuous_negTanhInvOneAddSqSin (ε : ℝ) :
    Continuous (Function.uncurry fun t x : ℝ ↦ (ε / (1 + t ^ 2)) * Real.sin x) :=
  ((continuous_const (y := ε)).div ((continuous_const (y := (1 : ℝ))).add (continuous_fst.pow 2))
    (fun p : ℝ × ℝ ↦ by change (1 : ℝ) + p.1 ^ 2 ≠ 0; positivity)).mul
    (Real.continuous_sin.comp continuous_snd)

/-- Pointwise norm bound `‖(ε / (1 + t ^ 2)) * sin x‖ ≤ example52Bound ε t` for `0 ≤ ε`. -/
theorem norm_negTanhInvOneAddSqSin_le {ε : ℝ} (hε₀ : 0 ≤ ε) (t x : ℝ) :
    ‖(ε / (1 + t ^ 2)) * Real.sin x‖ ≤ example52Bound ε t := by
  have hden : 0 < 1 + t ^ 2 := by positivity
  rw [example52Bound_apply, Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg hε₀, abs_of_pos hden,
    div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one x) (by positivity)).trans_eq (mul_one _)

/-- Pointwise spatial Lipschitz bound for `(ε / (1 + t ^ 2)) * sin x` with rate
`example52Bound ε t`. -/
theorem norm_negTanhInvOneAddSqSin_sub_le {ε : ℝ} (hε₀ : 0 ≤ ε) (t x₁ x₂ : ℝ) :
    ‖(ε / (1 + t ^ 2)) * Real.sin x₁ - (ε / (1 + t ^ 2)) * Real.sin x₂‖ ≤
      example52Bound ε t * ‖x₁ - x₂‖ := by
  have hden : 0 < 1 + t ^ 2 := by positivity
  have hsub : (ε / (1 + t ^ 2)) * Real.sin x₁ - (ε / (1 + t ^ 2)) * Real.sin x₂ =
      (ε / (1 + t ^ 2)) * (Real.sin x₁ - Real.sin x₂) := by ring
  rw [example52Bound_apply, Real.norm_eq_abs, hsub, abs_mul, abs_div, abs_of_nonneg hε₀,
    abs_of_pos hden, div_eq_mul_inv, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le x₁ x₂) (by positivity)

private lemma isHolderEquivalentFunctionPair_congr_params {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {A : ℝ → X →L[ℝ] X} {f H L : ℝ → X → X} {C₁ C₂ q : ℝ≥0}
    (hC : C₁ = C₂) (h : IsHolderEquivalentFunctionPair A f H L C₁ q) :
    IsHolderEquivalentFunctionPair A f H L C₂ q :=
  hC ▸ h

/-- Joint non-vacuity realization of Theorem 3.3 on scalar Example 5.1: for `0 ≤ δ < 1 / 33`,
the conjugacies
`(trichotomyConjL, trichotomyConjH)` for `x' = -tanh(t) x + δ sin(t) sin(x)` form a locally
`(2, 1 / 2)`-Hölder equivalent function pair on every ball of radius `1 / 2`. -/
theorem isHolderEquivalentFunctionPair_negTanh_sin_sin {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ < 1 / 33) :
    IsHolderEquivalentFunctionPair negTanhGen (fun t x ↦ δ * Real.sin t * Real.sin x)
      (trichotomyConjL negTanhFund 1 1 negTanhGen (fun t x ↦ δ * Real.sin t * Real.sin x))
      (trichotomyConjH continuous_negTanhGen isExpTrichotomyWith_negTanh
        (continuous_negTanhSinSin δ) (norm_negTanhSinSin_le hδ₀)
        (norm_negTanhSinSin_sub_le hδ₀) (by linarith))
      ⟨2, by norm_num⟩ ⟨1 / 2, by norm_num⟩ := by
  let Δ₁ : ℝ → ℝ → ℝ := fun s t ↦ Real.exp (1 * |s - t|)
  let Δ₂ : ℝ → ℝ → ℝ := fun s t ↦ Real.exp ((1 + δ) * |s - t|)
  have hm_eq : max δ (2 * δ ^ (1 - (1 / 2 : ℝ)) * δ ^ (1 / 2 : ℝ)) = 2 * δ := by
    rw [two_mul_rpow_half_mul_rpow_half hδ₀]; exact max_eq_right (by linarith)
  have hbound₁ : ∀ t : ℝ,
      (2 * δ) * ∫ s : ℝ, ‖trichotomyGreen negTanhFund 1 1 t s‖ * (Δ₁ s t) ^ (1 / 2 : ℝ) ≤
        1 / (1 + 1) := fun t ↦ by
    have hle :=
      (integrable_and_integral_trichotomyGreen_negTanh_rpow (by norm_num : (1 : ℝ) < 2) t).2
    nlinarith
  have hbound₂ : ∀ t : ℝ,
      (2 * δ) * ∫ s : ℝ, ‖trichotomyGreen negTanhFund 1 1 t s‖ * (Δ₂ s t) ^ (1 / 2 : ℝ) ≤
        1 / (1 + 1) := fun t ↦ by
    have hle :=
      (integrable_and_integral_trichotomyGreen_negTanh_rpow (by linarith : 1 + δ < 2) t).2
    have hmul : (2 * δ) * (4 * ((2 - (1 + δ)) / 2)⁻¹) = (16 * δ) / (2 - (1 + δ)) := by
      rw [inv_div]; ring
    calc (2 * δ) * ∫ s : ℝ, ‖trichotomyGreen negTanhFund 1 1 t s‖ * (Δ₂ s t) ^ (1 / 2 : ℝ)
      _ ≤ (2 * δ) * (4 * ((2 - (1 + δ)) / 2)⁻¹) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ 1 / (1 + 1) := by
          rw [hmul, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hmain := isHolderEquivalentFunctionPair_of_isExpTrichotomyWith (p := 1) (q := 1 / 2)
    (m := 2 * δ) continuous_negTanhGen isExpTrichotomyWith_negTanh
    (continuous_negTanhSinSin δ) (norm_negTanhSinSin_le hδ₀)
    (norm_negTanhSinSin_sub_le hδ₀) (by linarith)
    (fun _ _ ↦ (Real.exp_pos _).le)
    (fun s t y₁ y₂ ↦ by
      simpa only [Δ₁, one_mul] using norm_linearFlow_negTanhGen_sub_le s t y₁ y₂)
    (fun _ _ ↦ (Real.exp_pos _).le)
    (norm_nonlinearFlow_negTanhGen_sub_le (continuous_negTanhSinSin δ) hδ₀
      (norm_negTanhSinSin_sub_le hδ₀))
    (by norm_num) (by norm_num) (by norm_num) hδ₀ hm_eq.le
    (fun t ↦ (integrable_and_integral_trichotomyGreen_negTanh_rpow (by norm_num : (1 : ℝ) < 2) t).1)
    hbound₁
    (fun t ↦ (integrable_and_integral_trichotomyGreen_negTanh_rpow (by linarith : 1 + δ < 2) t).1)
    hbound₂
  exact isHolderEquivalentFunctionPair_congr_params (by ext; norm_num) hmain

/-- Joint non-vacuity realization of Theorem 3.5 on scalar Example 5.2: for `0 ≤ ε < 1 / 33`,
the conjugacies
`(decompConjL, decompConjH)` for `x' = -tanh(t) x + (ε / (1 + t²)) sin(x)` form a locally
`(2, 1 / 2)`-Hölder equivalent function pair on every ball of radius `1 / 2`. -/
theorem isHolderEquivalentFunctionPair_negTanh_inv_one_add_sq_sin {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε < 1 / 33) :
    IsHolderEquivalentFunctionPair negTanhGen (fun t x ↦ (ε / (1 + t ^ 2)) * Real.sin x)
      (decompConjL negTanhFund 0 1 0 negTanhGen (fun t x ↦ (ε / (1 + t ^ 2)) * Real.sin x))
      (decompConjH continuous_negTanhGen isExpTrichotomyWith_negTanh
        (zero_add 1) (add_zero 1) (by simp)
        le_rfl le_rfl (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
        (continuous_negTanhInvOneAddSqSin ε)
        (integrable_example52Bound ε) (integrable_example52Bound ε)
        (norm_negTanhInvOneAddSqSin_le hε₀) (norm_negTanhInvOneAddSqSin_sub_le hε₀)
        (integral_example52Bound_lt hε) (integral_example52Bound_lt hε)
        (by norm_num) (by norm_num))
      ⟨2, by norm_num⟩ ⟨1 / 2, by norm_num⟩ := by
  have hφ_nn : ∀ t : ℝ, 0 ≤ example52Bound ε t := fun t ↦ by
    rw [example52Bound_apply]; positivity
  have hφ_le_eps : ∀ t : ℝ, example52Bound ε t ≤ ε := fun t ↦ by
    have hinv : (1 + t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg t])
    exact (mul_le_mul_of_nonneg_left hinv hε₀).trans_eq (mul_one ε)
  have hlip_eps : ∀ t x₁ x₂ : ℝ,
      ‖(ε / (1 + t ^ 2)) * Real.sin x₁ - (ε / (1 + t ^ 2)) * Real.sin x₂‖ ≤ ε * ‖x₁ - x₂‖ :=
    fun t x₁ x₂ ↦
      (norm_negTanhInvOneAddSqSin_sub_le hε₀ t x₁ x₂).trans
        (mul_le_mul_of_nonneg_right (hφ_le_eps t) (norm_nonneg _))
  let M : ℝ → ℝ := fun t ↦ 2 * example52Bound ε t
  let Δ₁ : ℝ → ℝ → ℝ := fun s t ↦ Real.exp (1 * |s - t|)
  let Δ₂ : ℝ → ℝ → ℝ := fun s t ↦ Real.exp ((1 + ε) * |s - t|)
  have hM_le : ∀ s : ℝ,
      max (example52Bound ε s)
        (2 * (example52Bound ε s) ^ (1 - (1 / 2 : ℝ)) * (example52Bound ε s) ^ (1 / 2 : ℝ)) ≤
        M s := fun s ↦ by
    change max (example52Bound ε s)
      (2 * (example52Bound ε s) ^ (1 - (1 / 2 : ℝ)) * (example52Bound ε s) ^ (1 / 2 : ℝ)) ≤
      2 * example52Bound ε s
    rw [two_mul_rpow_half_mul_rpow_half (hφ_nn s)]
    exact max_le (by linarith [hφ_nn s]) le_rfl
  have hbound₁ : ∀ t : ℝ,
      ∫ s : ℝ,
        ‖decompGreen negTanhFund (0 : ℝ →L[ℝ] ℝ) 1 0 t s‖ * M s * (Δ₁ s t) ^ (1 / 2 : ℝ) ≤
        1 / (1 + 1) := fun t ↦ by
    have hle :=
      (integrable_and_integral_decompGreen_negTanh_rpow hε₀ (by norm_num : (1 : ℝ) < 2) t).2
    simp only [M, Δ₁, one_mul, example52Bound_apply] at hle ⊢
    norm_num at hle ⊢; linarith
  have hbound₂ : ∀ t : ℝ,
      ∫ s : ℝ,
        ‖decompGreen negTanhFund (0 : ℝ →L[ℝ] ℝ) 1 0 t s‖ * M s * (Δ₂ s t) ^ (1 / 2 : ℝ) ≤
        1 / (1 + 1) := fun t ↦ by
    have hle :=
      (integrable_and_integral_decompGreen_negTanh_rpow hε₀ (by linarith : 1 + ε < 2) t).2
    simp only [M, Δ₂, example52Bound_apply] at hle ⊢
    have hmul : 8 * ε * ((2 - (1 + ε)) / 2)⁻¹ = (16 * ε) / (2 - (1 + ε)) := by
      rw [inv_div]; ring
    exact hle.trans (by rw [hmul, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hmain := isHolderEquivalentFunctionPair_of_decompGreen_integrable (p := 1) (q := 1 / 2)
    continuous_negTanhGen isExpTrichotomyWith_negTanh (zero_add 1) (add_zero 1) (by simp)
    le_rfl le_rfl (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (continuous_negTanhInvOneAddSqSin ε)
    (integrable_example52Bound ε) (integrable_example52Bound ε)
    hφ_nn hφ_nn (norm_negTanhInvOneAddSqSin_le hε₀) (norm_negTanhInvOneAddSqSin_sub_le hε₀)
    (integral_example52Bound_lt hε) (integral_example52Bound_lt hε)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ ↦ (Real.exp_pos _).le)
    (fun s t y₁ y₂ ↦ by
      simpa only [Δ₁, one_mul] using norm_linearFlow_negTanhGen_sub_le s t y₁ y₂)
    (fun _ _ ↦ (Real.exp_pos _).le)
    (norm_nonlinearFlow_negTanhGen_sub_le (continuous_negTanhInvOneAddSqSin ε) hε₀ hlip_eps)
    (by norm_num) (by norm_num) (by norm_num) hM_le
    (fun t ↦
      (integrable_and_integral_decompGreen_negTanh_rpow hε₀ (by norm_num : (1 : ℝ) < 2) t).1)
    hbound₁
    (fun t ↦
      (integrable_and_integral_decompGreen_negTanh_rpow hε₀ (by linarith : 1 + ε < 2) t).1)
    hbound₂
  exact isHolderEquivalentFunctionPair_congr_params (by ext; norm_num) hmain

end ScalarHolderExamples

end Papers.arxiv_2303_00151
