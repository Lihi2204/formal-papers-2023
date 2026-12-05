module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Los, Thomas Sauerwald, "An
   Improved Drift Theorem for Balanced Allocations", arXiv:2308.11083,
   https://arxiv.org/abs/2308.11083, DOI: https://doi.org/10.1145/3673900. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Exponential

/-!
# Exponential Taylor Inequalities and Finite-MGF Weight Distributions

This module formalizes the exponential Taylor estimates and finite moment-generating function
weight distributions for `arXiv:2308.11083`:
1. Quadratic and negative-exponential Taylor inequalities (`exp_le_one_add_add_sq`,
   `exp_neg_sub_sq_le_one_sub`, `exp_neg_two_mul_le_one_sub`).
2. Finite moment-generating function weight distributions (`IsFiniteMgfZeta`, `IsFiniteMgfWeight`),
   fourth-moment control under an exponential moment (`integral_pow_four_lt_of_integrable_exp_mul`,
   `integral_pow_four_lt_of_integrable_exp_mul_rv`), quadratic MGF bounds
   (`exists_isFiniteMgfWeight_of_isFiniteMgfZeta`, `exists_mgf_bound_of_isFiniteMgfZeta_rv`),
   exponential tail bounds (`IsFiniteMgfWeight.measureReal_gt_le`), and unit-mass and unit-rate
   exponential distribution witnesses (`isFiniteMgfWeight_dirac_one`,
   `isFiniteMgfZeta_dirac_one`, `isFiniteMgfZeta_expMeasure_one`).

## Main declarations

* `Papers.arxiv_2308_11083.exp_le_one_add_add_sq`,
  `Papers.arxiv_2308_11083.exp_neg_sub_sq_le_one_sub`,
  `Papers.arxiv_2308_11083.exp_neg_two_mul_le_one_sub`
* `Papers.arxiv_2308_11083.integral_pow_four_lt_of_integrable_exp_mul`,
  `Papers.arxiv_2308_11083.integral_pow_four_lt_of_integrable_exp_mul_rv`
* `Papers.arxiv_2308_11083.IsFiniteMgfZeta`,
  `Papers.arxiv_2308_11083.IsFiniteMgfWeight`,
  `Papers.arxiv_2308_11083.finiteMgfParam`,
  `Papers.arxiv_2308_11083.exists_isFiniteMgfWeight_of_isFiniteMgfZeta`,
  `Papers.arxiv_2308_11083.exists_mgf_bound_of_isFiniteMgfZeta_rv`,
  `Papers.arxiv_2308_11083.isFiniteMgfWeight_dirac_one`,
  `Papers.arxiv_2308_11083.isFiniteMgfZeta_dirac_one`,
  `Papers.arxiv_2308_11083.isFiniteMgfZeta_expMeasure_one`,
  `Papers.arxiv_2308_11083.IsFiniteMgfWeight.measureReal_gt_le`

## Source correspondence

* `arXiv:2308.11083`, `\label{lem:bounded_weight_moment}`:
  `Papers.arxiv_2308_11083.IsFiniteMgfZeta`,
  `Papers.arxiv_2308_11083.IsFiniteMgfWeight`,
  `Papers.arxiv_2308_11083.finiteMgfParam`,
  `Papers.arxiv_2308_11083.exists_isFiniteMgfWeight_of_isFiniteMgfZeta`,
  `Papers.arxiv_2308_11083.exists_mgf_bound_of_isFiniteMgfZeta_rv`,
  `Papers.arxiv_2308_11083.isFiniteMgfWeight_dirac_one`,
  `Papers.arxiv_2308_11083.isFiniteMgfZeta_dirac_one`,
  `Papers.arxiv_2308_11083.isFiniteMgfZeta_expMeasure_one`,
  `Papers.arxiv_2308_11083.IsFiniteMgfWeight.measureReal_gt_le`.
* `arXiv:2308.11083`, `\label{lem:s_bound}`:
  `Papers.arxiv_2308_11083.integral_pow_four_lt_of_integrable_exp_mul`,
  `Papers.arxiv_2308_11083.integral_pow_four_lt_of_integrable_exp_mul_rv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_11083

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

/-! ### 1. Elementary Exponential Taylor Inequalities -/

section ExpTaylor

/-- For every real $v$ with $|v| \le 1$, the exponential satisfies the quadratic upper bound
$\exp(v) \le 1 + v + v^2$. -/
theorem exp_le_one_add_add_sq {v : ℝ} (hv : |v| ≤ 1) :
    Real.exp v ≤ 1 + v + v ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le hv
  linarith [le_abs_self (Real.exp v - 1 - v)]

/-- For every $x \in [0, 1 / 2]$, $\exp(-x - x^2) \le 1 - x$. -/
theorem exp_neg_sub_sq_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-x - x ^ 2) ≤ 1 - x := by
  have hu_nn : 0 ≤ x + x ^ 2 := by positivity
  have hsum := Real.sum_le_exp_of_nonneg hu_nn 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    at hsum
  norm_num [Nat.factorial] at hsum
  have hpoly : 1 ≤ (1 - x) * (1 + (x + x ^ 2) + (x + x ^ 2) ^ 2 / 2) := by
    have hdiff : (1 - x) * (1 + (x + x ^ 2) + (x + x ^ 2) ^ 2 / 2) - 1 =
        (x ^ 2 / 2) * (1 - x - x ^ 2 - x ^ 3) := by ring
    have hrem : 0 ≤ 1 - x - x ^ 2 - x ^ 3 := by
      have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith
      have hx3 : x ^ 3 ≤ 1 / 8 := by nlinarith
      linarith
    have hprod_nn : 0 ≤ (x ^ 2 / 2) * (1 - x - x ^ 2 - x ^ 3) :=
      mul_nonneg (by positivity) hrem
    linarith
  have h1mx : 0 ≤ 1 - x := by linarith
  have hexp_prod : 1 ≤ (1 - x) * Real.exp (x + x ^ 2) :=
    hpoly.trans (mul_le_mul_of_nonneg_left hsum h1mx)
  have hmul := mul_le_mul_of_nonneg_right hexp_prod (Real.exp_nonneg (-x - x ^ 2))
  have hcancel : Real.exp (x + x ^ 2) * Real.exp (-x - x ^ 2) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  calc
    Real.exp (-x - x ^ 2) = 1 * Real.exp (-x - x ^ 2) := (one_mul _).symm
    _ ≤ ((1 - x) * Real.exp (x + x ^ 2)) * Real.exp (-x - x ^ 2) := hmul
    _ = (1 - x) * (Real.exp (x + x ^ 2) * Real.exp (-x - x ^ 2)) := by ring
    _ = 1 - x := by rw [hcancel, mul_one]

/-- For every $x \in [0, 1 / 2]$, $\exp(-2 x) \le 1 - x$. -/
theorem exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hle : -2 * x ≤ -x - x ^ 2 := by nlinarith
  exact (Real.exp_le_exp.mpr hle).trans (exp_neg_sub_sq_le_one_sub hx0 hx1)

end ExpTaylor

/-! ### 2. Finite-MGF Weight Distributions and Fourth-Moment Bounds -/

section FiniteMgf

private lemma pow_four_lt_add_exp_mul {ζ x : ℝ} (hζ : 0 < ζ) (hx : 0 ≤ x) :
    x ^ 4 < ((8 / ζ) * Real.log (8 / ζ)) ^ 4 + Real.exp (ζ * x) := by
  let κ : ℝ := (8 / ζ) * Real.log (8 / ζ)
  have hκ4_nn : 0 ≤ κ ^ 4 := by positivity
  by_cases hζ8 : ζ ≤ 8
  · have hdiv_ge : 1 ≤ 8 / ζ := (one_le_div hζ).mpr hζ8
    have hlog_nn : 0 ≤ Real.log (8 / ζ) := Real.log_nonneg hdiv_ge
    have hκ_nn : 0 ≤ κ := by positivity
    by_cases hxk : x ≤ κ
    · have hx4 : x ^ 4 ≤ κ ^ 4 := pow_le_pow_left₀ hx hxk 4
      linarith [Real.exp_pos (ζ * x)]
    · push Not at hxk
      have hx_pos : 0 < x := lt_of_le_of_lt hκ_nn hxk
      have hlog_lt : Real.log (8 / ζ) < ζ * x / 8 := by
        have h1 : (ζ / 8) * ((8 / ζ) * Real.log (8 / ζ)) < (ζ / 8) * x :=
          mul_lt_mul_of_pos_left hxk (by positivity)
        have hcancel : (ζ / 8) * ((8 / ζ) * Real.log (8 / ζ)) = Real.log (8 / ζ) := by
          field_simp [hζ.ne']
        linarith
      have hexp1 : 8 / ζ < Real.exp (ζ * x / 8) := by
        rw [← Real.exp_log (by positivity : 0 < 8 / ζ)]
        exact Real.exp_lt_exp.mpr hlog_lt
      have hexp2 : ζ * x / 8 < Real.exp (ζ * x / 8) :=
        lt_of_lt_of_le (lt_add_one _) (Real.add_one_le_exp _)
      have hx_lt_exp4 : x < Real.exp (ζ * x / 4) := by
        calc
          x = (8 / ζ) * (ζ * x / 8) := by field_simp [hζ.ne']
          _ < Real.exp (ζ * x / 8) * Real.exp (ζ * x / 8) :=
            mul_lt_mul'' hexp1 hexp2 (by positivity) (by positivity)
          _ = Real.exp (ζ * x / 4) := by
            rw [← Real.exp_add]
            congr 1
            ring
      have hx4_lt : x ^ 4 < Real.exp (ζ * x) := by
        calc
          x ^ 4 < (Real.exp (ζ * x / 4)) ^ 4 := pow_lt_pow_left₀ hx_lt_exp4 hx (by norm_num)
          _ = Real.exp (4 * (ζ * x / 4)) := (Real.exp_nat_mul (ζ * x / 4) 4).symm
          _ = Real.exp (ζ * x) := by
            congr 1
            ring
      linarith
  · push Not at hζ8
    have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hζ.le hx) 5
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hsum
    norm_num [Nat.factorial] at hsum
    have ht1 : 0 ≤ ζ * x := mul_nonneg hζ.le hx
    have ht2 : 0 ≤ (ζ * x) ^ 2 / 2 := by positivity
    have ht3 : 0 ≤ (ζ * x) ^ 3 / 6 := by positivity
    have h1_4 : 1 + (ζ * x) ^ 4 / 24 ≤ Real.exp (ζ * x) := by linarith
    have hζ4 : (24 : ℝ) ≤ ζ ^ 4 := by
      have h8 : (8 : ℝ) ^ 4 < ζ ^ 4 := pow_lt_pow_left₀ hζ8 (by norm_num) (by norm_num)
      norm_num at h8
      linarith
    have hx4_le : x ^ 4 ≤ (ζ * x) ^ 4 / 24 := by
      rw [mul_pow]
      have hx4_nn : 0 ≤ x ^ 4 := by positivity
      nlinarith
    linarith

private lemma integral_lt_of_ae_lt_prob {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (hlt : ∀ᵐ ω ∂P, f ω < g ω) :
    ∫ ω, f ω ∂P < ∫ ω, g ω ∂P := by
  have hsub_int : Integrable (fun ω ↦ g ω - f ω) P := hg.sub hf
  have hsub_pos : ∀ᵐ ω ∂P, 0 < g ω - f ω := by
    filter_upwards [hlt] with ω hω
    linarith
  have hsub_nn : 0 ≤ᵐ[P] fun ω ↦ g ω - f ω := by
    filter_upwards [hsub_pos] with ω hω
    exact hω.le
  have hint_nn : 0 ≤ ∫ ω, (g ω - f ω) ∂P := integral_nonneg_of_ae hsub_nn
  have hint_ne : ∫ ω, (g ω - f ω) ∂P ≠ 0 := by
    intro hzero
    have hae_zero : (fun ω ↦ g ω - f ω) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hsub_nn hsub_int).mp hzero
    have hfalse : ∀ᵐ _ ∂P, False := by
      filter_upwards [hsub_pos, hae_zero] with ω hpos hz
      simp only [Pi.zero_apply] at hz
      linarith
    rw [eventually_false_iff_eq_bot, ae_eq_bot] at hfalse
    exact MeasureTheory.IsProbabilityMeasure.ne_zero P hfalse
  have hint_pos : 0 < ∫ ω, (g ω - f ω) ∂P := lt_of_le_of_ne hint_nn hint_ne.symm
  rw [integral_sub hg hf] at hint_pos
  linarith

/-- Random-variable form of the fourth-moment bound under an exponential moment: if $W \ge 0$
almost surely on a probability space $(\Omega, P)$ and $\exp(\zeta W)$ is integrable for
$\zeta > 0$, then $W^4$ is integrable and
$\mathbb{E}[W^4] < ((8 / \zeta) \log(8 / \zeta))^4 + \mathbb{E}[\exp(\zeta W)]$. -/
theorem integral_pow_four_lt_of_integrable_exp_mul_rv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : AEMeasurable W P)
    (hw : 0 ≤ᵐ[P] W) {ζ : ℝ} (hζ : 0 < ζ)
    (hint : Integrable (fun ω ↦ Real.exp (ζ * W ω)) P) :
    Integrable (fun ω ↦ W ω ^ 4) P ∧
      ∫ ω, W ω ^ 4 ∂P < ((8 / ζ) * Real.log (8 / ζ)) ^ 4 + ∫ ω, Real.exp (ζ * W ω) ∂P := by
  let C : ℝ := ((8 / ζ) * Real.log (8 / ζ)) ^ 4
  have hdom_int : Integrable (fun ω ↦ C + Real.exp (ζ * W ω)) P :=
    (integrable_const C).add hint
  have hlt_ae : ∀ᵐ ω ∂P, W ω ^ 4 < C + Real.exp (ζ * W ω) := by
    filter_upwards [hw] with ω hω0
    exact pow_four_lt_add_exp_mul hζ hω0
  have hw4_int : Integrable (fun ω ↦ W ω ^ 4) P := by
    refine hdom_int.mono' (hW.pow_const 4).aestronglyMeasurable ?_
    filter_upwards [hlt_ae] with ω hωlt
    rw [Real.norm_of_nonneg (by positivity)]
    exact hωlt.le
  refine ⟨hw4_int, ?_⟩
  calc
    ∫ ω, W ω ^ 4 ∂P < ∫ ω, (C + Real.exp (ζ * W ω)) ∂P :=
      integral_lt_of_ae_lt_prob hw4_int hdom_int hlt_ae
    _ = C + ∫ ω, Real.exp (ζ * W ω) ∂P := by
      rw [integral_add (integrable_const C) hint, integral_const, probReal_univ, smul_eq_mul,
        one_mul]

/-- If a probability measure $\mu$ on $\mathbb{R}$ is supported on $[0, \infty)$ and admits a
finite exponential moment $\int \exp(\zeta w)\,\mathrm{d}\mu < \infty$ for some $\zeta > 0$, then
$w \mapsto w^4$ is $\mu$-integrable and
$\int w^4\,\mathrm{d}\mu < ((8 / \zeta) \log(8 / \zeta))^4 + \int \exp(\zeta w)\,\mathrm{d}\mu$. -/
theorem integral_pow_four_lt_of_integrable_exp_mul {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hw : ∀ᵐ w ∂μ, 0 ≤ w) {ζ : ℝ} (hζ : 0 < ζ)
    (hint : Integrable (fun w ↦ Real.exp (ζ * w)) μ) :
    Integrable (fun w ↦ w ^ 4) μ ∧
      ∫ w, w ^ 4 ∂μ < ((8 / ζ) * Real.log (8 / ζ)) ^ 4 + ∫ w, Real.exp (ζ * w) ∂μ :=
  integral_pow_four_lt_of_integrable_exp_mul_rv aemeasurable_id hw hζ hint

/-- Predicate asserting that $\mu$ is a probability distribution on $[0, \infty)$ of mean $1$
satisfying the $\mathrm{Finite\text{-}MGF}(\zeta)$ condition
$\int \exp(\zeta w)\,\mathrm{d}\mu \le M$ with $\zeta \in (0, 1]$. -/
def IsFiniteMgfZeta (ζ M : ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ 0 < ζ ∧ ζ ≤ 1 ∧ (∀ᵐ w ∂μ, 0 ≤ w) ∧ Integrable id μ ∧
    ∫ w, w ∂μ = 1 ∧ Integrable (fun w ↦ Real.exp (ζ * w)) μ ∧
    ∫ w, Real.exp (ζ * w) ∂μ ≤ M

lemma isFiniteMgfZeta_def (ζ M : ℝ) (μ : Measure ℝ) :
    IsFiniteMgfZeta ζ M μ =
      (IsProbabilityMeasure μ ∧ 0 < ζ ∧ ζ ≤ 1 ∧ (∀ᵐ w ∂μ, 0 ≤ w) ∧ Integrable id μ ∧
        ∫ w, w ∂μ = 1 ∧ Integrable (fun w ↦ Real.exp (ζ * w)) μ ∧
        ∫ w, Real.exp (ζ * w) ∂μ ≤ M) := by
  rfl

@[simp, grind =]
lemma isFiniteMgfZeta_iff {ζ M : ℝ} {μ : Measure ℝ} :
    IsFiniteMgfZeta ζ M μ ↔
      IsProbabilityMeasure μ ∧ 0 < ζ ∧ ζ ≤ 1 ∧ (∀ᵐ w ∂μ, 0 ≤ w) ∧ Integrable id μ ∧
        ∫ w, w ∂μ = 1 ∧ Integrable (fun w ↦ Real.exp (ζ * w)) μ ∧
        ∫ w, Real.exp (ζ * w) ∂μ ≤ M := by
  rfl

lemma IsFiniteMgfZeta.isProbabilityMeasure {ζ M : ℝ} {μ : Measure ℝ}
    (h : IsFiniteMgfZeta ζ M μ) : IsProbabilityMeasure μ := h.1

lemma IsFiniteMgfZeta.zeta_pos {ζ M : ℝ} {μ : Measure ℝ}
    (h : IsFiniteMgfZeta ζ M μ) : 0 < ζ := h.2.1

lemma IsFiniteMgfZeta.zeta_le_one {ζ M : ℝ} {μ : Measure ℝ}
    (h : IsFiniteMgfZeta ζ M μ) : ζ ≤ 1 := h.2.2.1

lemma IsFiniteMgfZeta.ae_nonneg {ζ M : ℝ} {μ : Measure ℝ}
    (h : IsFiniteMgfZeta ζ M μ) : ∀ᵐ w ∂μ, 0 ≤ w := h.2.2.2.1

lemma IsFiniteMgfZeta.integrable_id {ζ M : ℝ} {μ : Measure ℝ}
    (h : IsFiniteMgfZeta ζ M μ) : Integrable id μ := h.2.2.2.2.1

lemma IsFiniteMgfZeta.integral_eq_one {ζ M : ℝ} {μ : Measure ℝ}
    (h : IsFiniteMgfZeta ζ M μ) : ∫ w, w ∂μ = 1 := h.2.2.2.2.2.1

lemma IsFiniteMgfZeta.integrable_exp_mul {ζ M : ℝ} {μ : Measure ℝ}
    (h : IsFiniteMgfZeta ζ M μ) : Integrable (fun w ↦ Real.exp (ζ * w)) μ := h.2.2.2.2.2.2.1

lemma IsFiniteMgfZeta.integral_exp_mul_le {ζ M : ℝ} {μ : Measure ℝ}
    (h : IsFiniteMgfZeta ζ M μ) : ∫ w, Real.exp (ζ * w) ∂μ ≤ M := h.2.2.2.2.2.2.2

/-- Predicate asserting that $\mu$ is a probability distribution on $[0, \infty)$ of mean $1$
satisfying the quadratic moment-generating function bound
$\int \exp(\gamma \ell w)\,\mathrm{d}\mu \le 1 + \ell \gamma + S \ell^2 \gamma^2$ for all
$\gamma \in (0, 1 / S]$ and $\ell \in [-1, 1]$, with $S \ge 1$. -/
def IsFiniteMgfWeight (S : ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ 1 ≤ S ∧ (∀ᵐ w ∂μ, 0 ≤ w) ∧ Integrable id μ ∧
    ∫ w, w ∂μ = 1 ∧ ∀ γ ∈ Set.Ioc 0 (1 / S), ∀ ℓ ∈ Set.Icc (-1 : ℝ) 1,
      Integrable (fun w ↦ Real.exp (γ * ℓ * w)) μ ∧
        ∫ w, Real.exp (γ * ℓ * w) ∂μ ≤ 1 + ℓ * γ + S * ℓ ^ 2 * γ ^ 2

lemma isFiniteMgfWeight_def (S : ℝ) (μ : Measure ℝ) :
    IsFiniteMgfWeight S μ =
      (IsProbabilityMeasure μ ∧ 1 ≤ S ∧ (∀ᵐ w ∂μ, 0 ≤ w) ∧ Integrable id μ ∧
        ∫ w, w ∂μ = 1 ∧ ∀ γ ∈ Set.Ioc 0 (1 / S), ∀ ℓ ∈ Set.Icc (-1 : ℝ) 1,
          Integrable (fun w ↦ Real.exp (γ * ℓ * w)) μ ∧
            ∫ w, Real.exp (γ * ℓ * w) ∂μ ≤ 1 + ℓ * γ + S * ℓ ^ 2 * γ ^ 2) := by rfl

@[simp, grind =]
lemma isFiniteMgfWeight_iff {S : ℝ} {μ : Measure ℝ} :
    IsFiniteMgfWeight S μ ↔
      IsProbabilityMeasure μ ∧ 1 ≤ S ∧ (∀ᵐ w ∂μ, 0 ≤ w) ∧ Integrable id μ ∧
        ∫ w, w ∂μ = 1 ∧ ∀ γ ∈ Set.Ioc 0 (1 / S), ∀ ℓ ∈ Set.Icc (-1 : ℝ) 1,
          Integrable (fun w ↦ Real.exp (γ * ℓ * w)) μ ∧
            ∫ w, Real.exp (γ * ℓ * w) ∂μ ≤ 1 + ℓ * γ + S * ℓ ^ 2 * γ ^ 2 := by rfl

lemma IsFiniteMgfWeight.isProbabilityMeasure {S : ℝ} {μ : Measure ℝ}
    (h : IsFiniteMgfWeight S μ) : IsProbabilityMeasure μ := h.1

lemma IsFiniteMgfWeight.one_le {S : ℝ} {μ : Measure ℝ}
    (h : IsFiniteMgfWeight S μ) : 1 ≤ S := h.2.1

lemma IsFiniteMgfWeight.pos {S : ℝ} {μ : Measure ℝ}
    (h : IsFiniteMgfWeight S μ) : 0 < S := lt_of_lt_of_le zero_lt_one h.one_le

lemma IsFiniteMgfWeight.ae_nonneg {S : ℝ} {μ : Measure ℝ}
    (h : IsFiniteMgfWeight S μ) : ∀ᵐ w ∂μ, 0 ≤ w := h.2.2.1

lemma IsFiniteMgfWeight.integrable_id {S : ℝ} {μ : Measure ℝ}
    (h : IsFiniteMgfWeight S μ) : Integrable id μ := h.2.2.2.1

lemma IsFiniteMgfWeight.integral_eq_one {S : ℝ} {μ : Measure ℝ}
    (h : IsFiniteMgfWeight S μ) : ∫ w, w ∂μ = 1 := h.2.2.2.2.1

lemma IsFiniteMgfWeight.integrable_exp_mul {S : ℝ} {μ : Measure ℝ}
    (h : IsFiniteMgfWeight S μ) {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 (1 / S)) {ℓ : ℝ}
    (hℓ : ℓ ∈ Set.Icc (-1 : ℝ) 1) :
    Integrable (fun w ↦ Real.exp (γ * ℓ * w)) μ := (h.2.2.2.2.2 γ hγ ℓ hℓ).1

lemma IsFiniteMgfWeight.integral_exp_mul_le {S : ℝ} {μ : Measure ℝ}
    (h : IsFiniteMgfWeight S μ) {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 (1 / S)) {ℓ : ℝ}
    (hℓ : ℓ ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ w, Real.exp (γ * ℓ * w) ∂μ ≤ 1 + ℓ * γ + S * ℓ ^ 2 * γ ^ 2 := (h.2.2.2.2.2 γ hγ ℓ hℓ).2

/-- Under `IsFiniteMgfWeight`, $\exp(z w)$ is $\mu$-integrable for every $z \in \mathbb{R}$ with
$|z| \le 1 / S$. -/
theorem IsFiniteMgfWeight.integrable_exp_mul_of_abs_le {S : ℝ} {μ : Measure ℝ}
    (h : IsFiniteMgfWeight S μ) {z : ℝ} (hz : |z| ≤ 1 / S) :
    Integrable (fun w ↦ Real.exp (z * w)) μ := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  · rcases lt_or_gt_of_ne hz0 with hz_neg | hz_pos
    · have hγ : -z ∈ Set.Ioc 0 (1 / S) := ⟨by linarith, by simpa [abs_of_neg hz_neg] using hz⟩
      have hℓ : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
      simpa using h.integrable_exp_mul hγ hℓ
    · have hγ : z ∈ Set.Ioc 0 (1 / S) := ⟨hz_pos, by simpa [abs_of_pos hz_pos] using hz⟩
      have hℓ : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
      simpa using h.integrable_exp_mul hγ hℓ

/-- Under `IsFiniteMgfWeight`, for every $z \in \mathbb{R}$ with $|z| \le 1 / S$,
$\int \exp(z w)\,\mathrm{d}\mu \le 1 + z + S z^2$. -/
theorem IsFiniteMgfWeight.integral_exp_mul_le_of_abs_le {S : ℝ} {μ : Measure ℝ}
    (h : IsFiniteMgfWeight S μ) {z : ℝ} (hz : |z| ≤ 1 / S) :
    ∫ w, Real.exp (z * w) ∂μ ≤ 1 + z + S * z ^ 2 := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  · rcases lt_or_gt_of_ne hz0 with hz_neg | hz_pos
    · have hγ : -z ∈ Set.Ioc 0 (1 / S) := ⟨by linarith, by simpa [abs_of_neg hz_neg] using hz⟩
      have hℓ : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
      have hbound := h.integral_exp_mul_le hγ hℓ
      simpa [mul_comm, sq] using hbound
    · have hγ : z ∈ Set.Ioc 0 (1 / S) := ⟨hz_pos, by simpa [abs_of_pos hz_pos] using hz⟩
      have hℓ : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
      have hbound := h.integral_exp_mul_le hγ hℓ
      simpa using hbound

private lemma exp_le_one_add_add_sq_div_two_mul_exp {u B : ℝ} (hB : 0 ≤ B) (huB : u ≤ B) :
    Real.exp u ≤ 1 + u + (u ^ 2 / 2) * Real.exp B := by
  let Φ : ℝ → ℝ := fun t ↦ (1 + u - t) * Real.exp t + ((u - t) ^ 2 / 2) * Real.exp B
  have hΦ_deriv : ∀ t : ℝ,
      HasDerivAt Φ ((u - t) * (Real.exp t - Real.exp B)) t := fun t ↦ by
    have hd1 : HasDerivAt (fun s ↦ 1 + u - s) (-1) t := by
      convert (hasDerivAt_const t (1 + u)).sub (hasDerivAt_id t) using 1
      · rfl
      · ring
    have hd_prod : HasDerivAt (fun s ↦ (1 + u - s) * Real.exp s)
        ((-1) * Real.exp t + (1 + u - t) * Real.exp t) t :=
      hd1.mul (Real.hasDerivAt_exp t)
    have hd_sub : HasDerivAt (fun s ↦ u - s) (-1) t := by
      convert (hasDerivAt_const t u).sub (hasDerivAt_id t) using 1
      · rfl
      · ring
    have hd_sq : HasDerivAt (fun s ↦ ((u - s) ^ 2 / 2) * Real.exp B)
        (-(u - t) * Real.exp B) t := by
      have hpow : HasDerivAt (fun s ↦ (u - s) ^ 2) (2 * (u - t) ^ 1 * (-1)) t :=
        hd_sub.pow 2
      convert (hpow.div_const 2).mul_const (Real.exp B) using 1
      ring
    convert hd_prod.add hd_sq using 1
    ring
  have hΦ_cont : Continuous Φ := by fun_prop
  have hΦ0 : Φ 0 = 1 + u + (u ^ 2 / 2) * Real.exp B := by
    simp [Φ]
  have hΦu : Φ u = Real.exp u := by
    simp [Φ]
  rcases le_or_gt 0 u with hu0 | hu0
  · have hant : AntitoneOn Φ (Set.Icc 0 u) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 u) hΦ_cont.continuousOn
        (fun t _ ↦ (hΦ_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [(hΦ_deriv t).deriv]
      have ht_le_u : t ≤ u := (interior_subset ht).2
      have hexp_le : Real.exp t ≤ Real.exp B := Real.exp_le_exp.mpr (ht_le_u.trans huB)
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hcmp := hant (left_mem_Icc.mpr hu0) (right_mem_Icc.mpr hu0) hu0
    linarith [hΦ0, hΦu, hcmp]
  · have hmono : MonotoneOn Φ (Set.Icc u 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc u 0) hΦ_cont.continuousOn
        (fun t _ ↦ (hΦ_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [(hΦ_deriv t).deriv]
      have hu_le_t : u ≤ t := (interior_subset ht).1
      have ht_le_0 : t ≤ 0 := (interior_subset ht).2
      have hexp_le : Real.exp t ≤ Real.exp B := Real.exp_le_exp.mpr (ht_le_0.trans hB)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have hcmp := hmono (left_mem_Icc.mpr hu0.le) (right_mem_Icc.mpr hu0.le) hu0.le
    linarith [hΦ0, hΦu, hcmp]

private lemma exp_mul_le_quadratic_pow_four_add_exp {ζ z w : ℝ} (hζ : 0 < ζ) (hw : 0 ≤ w)
    (hz : |z| ≤ ζ / 2) :
    Real.exp (z * w) ≤ 1 + z * w + (z ^ 2 / 4) * (w ^ 4 + Real.exp (ζ * w)) := by
  have hB : 0 ≤ (ζ / 2) * w := by positivity
  have huB : z * w ≤ (ζ / 2) * w :=
    mul_le_mul_of_nonneg_right ((le_abs_self z).trans hz) hw
  have h1 := exp_le_one_add_add_sq_div_two_mul_exp hB huB
  have hamgm : w ^ 2 * Real.exp ((ζ / 2) * w) ≤ (1 / 2 : ℝ) * (w ^ 4 + Real.exp (ζ * w)) := by
    have hsq : 0 ≤ (w ^ 2 - Real.exp ((ζ / 2) * w)) ^ 2 := sq_nonneg _
    have hexp_sq : (Real.exp ((ζ / 2) * w)) ^ 2 = Real.exp (ζ * w) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    nlinarith [hsq, hexp_sq]
  calc
    Real.exp (z * w) ≤ 1 + z * w + (z ^ 2 / 2) * (w ^ 2 * Real.exp ((ζ / 2) * w)) := by
      convert h1 using 1
      ring
    _ ≤ 1 + z * w + (z ^ 2 / 2) * ((1 / 2 : ℝ) * (w ^ 4 + Real.exp (ζ * w))) := by
      gcongr
    _ = 1 + z * w + (z ^ 2 / 4) * (w ^ 4 + Real.exp (ζ * w)) := by ring

/-- Explicit quadratic-MGF parameter $S(\zeta, M)$ associated with a
$\mathrm{Finite\text{-}MGF}(\zeta)$ distribution satisfying $\mathbb{E}[\exp(\zeta W)] \le M$. -/
noncomputable def finiteMgfParam (ζ M : ℝ) : ℝ :=
  max (2 / ζ) ((1 / 4 : ℝ) * (((8 / ζ) * Real.log (8 / ζ)) ^ 4 + 2 * M))

lemma finiteMgfParam_def (ζ M : ℝ) :
    finiteMgfParam ζ M =
      max (2 / ζ) ((1 / 4 : ℝ) * (((8 / ζ) * Real.log (8 / ζ)) ^ 4 + 2 * M)) := by
  rfl

/-- For every $\zeta, M \in \mathbb{R}$, $2 / \zeta \le \mathrm{finiteMgfParam}(\zeta, M)$. -/
lemma two_div_le_finiteMgfParam (ζ M : ℝ) : 2 / ζ ≤ finiteMgfParam ζ M :=
  le_max_left _ _

/-- Under `IsFiniteMgfZeta`, for every $\gamma \in (0, \zeta / 2]$ and $\ell \in [-1, 1]$,
$\exp(\gamma \ell w)$ is $\mu$-integrable and bounded in expectation by
$1 + \ell \gamma + \mathrm{finiteMgfParam}(\zeta, M) \ell^2 \gamma^2$. -/
theorem IsFiniteMgfZeta.integrable_and_integral_exp_mul_le_finiteMgfParam {ζ M : ℝ}
    {μ : Measure ℝ} (hμ : IsFiniteMgfZeta ζ M μ) {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 (ζ / 2))
    {ℓ : ℝ} (hℓ : ℓ ∈ Set.Icc (-1 : ℝ) 1) :
    Integrable (fun w ↦ Real.exp (γ * ℓ * w)) μ ∧
      ∫ w, Real.exp (γ * ℓ * w) ∂μ ≤
        1 + ℓ * γ + finiteMgfParam ζ M * ℓ ^ 2 * γ ^ 2 := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hζ0 : 0 < ζ := hμ.zeta_pos
  let z : ℝ := γ * ℓ
  have hz_abs : |z| ≤ ζ / 2 := by
    rw [abs_mul, abs_of_pos hγ.1]
    have hℓ_abs : |ℓ| ≤ 1 := abs_le.mpr hℓ
    calc
      γ * |ℓ| ≤ γ * 1 := mul_le_mul_of_nonneg_left hℓ_abs hγ.1.le
      _ = γ := mul_one γ
      _ ≤ ζ / 2 := hγ.2
  have hz_le_ζ : z ≤ ζ := by
    linarith [le_abs_self z, hz_abs]
  have hexp_int : Integrable (fun w ↦ Real.exp (z * w)) μ := by
    refine hμ.integrable_exp_mul.mono' (by fun_prop) ?_
    filter_upwards [hμ.ae_nonneg] with w hw0
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hz_le_ζ hw0)
  obtain ⟨hw4_int, hw4_lt⟩ :=
    integral_pow_four_lt_of_integrable_exp_mul hμ.ae_nonneg hζ0 hμ.integrable_exp_mul
  have hw_int : Integrable (fun w ↦ w) μ := hμ.integrable_id
  have hlin_int : Integrable (fun w ↦ 1 + z * w) μ :=
    (integrable_const 1).add (hw_int.const_mul z)
  have hquad_int : Integrable (fun w ↦ (z ^ 2 / 4) * (w ^ 4 + Real.exp (ζ * w))) μ :=
    (hw4_int.add hμ.integrable_exp_mul).const_mul (z ^ 2 / 4)
  have hrhs_int :
      Integrable (fun w ↦ (1 + z * w) + (z ^ 2 / 4) * (w ^ 4 + Real.exp (ζ * w))) μ :=
    hlin_int.add hquad_int
  have hpt_ae : ∀ᵐ w ∂μ,
      Real.exp (z * w) ≤ (1 + z * w) + (z ^ 2 / 4) * (w ^ 4 + Real.exp (ζ * w)) := by
    filter_upwards [hμ.ae_nonneg] with w hw0
    exact exp_mul_le_quadratic_pow_four_add_exp hζ0 hw0 hz_abs
  refine ⟨hexp_int, ?_⟩
  have hint_le : ∫ w, Real.exp (z * w) ∂μ ≤
      ∫ w, ((1 + z * w) + (z ^ 2 / 4) * (w ^ 4 + Real.exp (ζ * w))) ∂μ :=
    integral_mono_ae hexp_int hrhs_int hpt_ae
  have hrhs_eval : ∫ w, ((1 + z * w) + (z ^ 2 / 4) * (w ^ 4 + Real.exp (ζ * w))) ∂μ =
      1 + z + (z ^ 2 / 4) * ((∫ w, w ^ 4 ∂μ) + ∫ w, Real.exp (ζ * w) ∂μ) := by
    rw [integral_add hlin_int hquad_int,
      integral_add (integrable_const 1) (hw_int.const_mul z),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
      integral_const_mul, integral_add hw4_int hμ.integrable_exp_mul,
      hμ.integral_eq_one, mul_one]
  have hcoef_le :
      (1 / 4 : ℝ) * ((∫ w, w ^ 4 ∂μ) + ∫ w, Real.exp (ζ * w) ∂μ) ≤ finiteMgfParam ζ M := by
    have hsum_le : (∫ w, w ^ 4 ∂μ) + ∫ w, Real.exp (ζ * w) ∂μ ≤
        ((8 / ζ) * Real.log (8 / ζ)) ^ 4 + 2 * M := by
      linarith [hw4_lt, hμ.integral_exp_mul_le]
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans (le_max_right _ _)
  calc
    ∫ w, Real.exp (γ * ℓ * w) ∂μ
      ≤ 1 + z + (z ^ 2 / 4) * ((∫ w, w ^ 4 ∂μ) + ∫ w, Real.exp (ζ * w) ∂μ) := by
        simpa [z, hrhs_eval] using hint_le
    _ = 1 + z + ((1 / 4 : ℝ) * ((∫ w, w ^ 4 ∂μ) + ∫ w, Real.exp (ζ * w) ∂μ)) * z ^ 2 := by ring
    _ ≤ 1 + z + finiteMgfParam ζ M * z ^ 2 := by
        gcongr
    _ = 1 + ℓ * γ + finiteMgfParam ζ M * ℓ ^ 2 * γ ^ 2 := by
        simp only [z]
        ring

/-- Every `IsFiniteMgfZeta` weight distribution satisfies `IsFiniteMgfWeight` with parameter
`finiteMgfParam`. -/
theorem IsFiniteMgfZeta.isFiniteMgfWeight_finiteMgfParam {ζ M : ℝ} {μ : Measure ℝ}
    (hμ : IsFiniteMgfZeta ζ M μ) :
    IsFiniteMgfWeight (finiteMgfParam ζ M) μ := by
  have hζ0 : 0 < ζ := hμ.zeta_pos
  have hζ1 : ζ ≤ 1 := hμ.zeta_le_one
  have h2ζ : 2 / ζ ≤ finiteMgfParam ζ M := two_div_le_finiteMgfParam ζ M
  have h1S : 1 ≤ finiteMgfParam ζ M := by
    have h2 : 2 ≤ 2 / ζ := by
      rw [le_div_iff₀ hζ0]
      linarith
    linarith
  have hS_pos : 0 < finiteMgfParam ζ M := lt_of_lt_of_le zero_lt_one h1S
  refine ⟨hμ.isProbabilityMeasure, h1S, hμ.ae_nonneg, hμ.integrable_id, hμ.integral_eq_one,
    fun γ hγ ℓ hℓ ↦ ?_⟩
  have hinv_le : 1 / finiteMgfParam ζ M ≤ ζ / 2 := by
    rw [div_le_div_iff₀ hS_pos (by norm_num : (0 : ℝ) < 2)]
    have hmul : 2 ≤ finiteMgfParam ζ M * ζ := (div_le_iff₀ hζ0).mp h2ζ
    linarith
  exact hμ.integrable_and_integral_exp_mul_le_finiteMgfParam ⟨hγ.1, hγ.2.trans hinv_le⟩ hℓ

/-- Any $\mathrm{Finite\text{-}MGF}(\zeta)$ weight distribution $\mu$ admits a parameter
$S \ge 2 / \zeta$ (hence $S \ge 1 / \zeta$ and $S \ge 1$) such that `IsFiniteMgfWeight S μ` holds
and $\int \exp(\gamma \ell w)\,\mathrm{d}\mu \le 1 + \ell \gamma + S \ell^2 \gamma^2$ for all
$\gamma \in (0, \zeta / 2]$ and $\ell \in [-1, 1]$. -/
theorem exists_isFiniteMgfWeight_of_isFiniteMgfZeta {ζ M : ℝ} {μ : Measure ℝ}
    (hμ : IsFiniteMgfZeta ζ M μ) :
    ∃ S : ℝ, 2 / ζ ≤ S ∧ IsFiniteMgfWeight S μ ∧
      ∀ γ ∈ Set.Ioc 0 (ζ / 2), ∀ ℓ ∈ Set.Icc (-1 : ℝ) 1,
        Integrable (fun w ↦ Real.exp (γ * ℓ * w)) μ ∧
          ∫ w, Real.exp (γ * ℓ * w) ∂μ ≤ 1 + ℓ * γ + S * ℓ ^ 2 * γ ^ 2 :=
  ⟨finiteMgfParam ζ M, two_div_le_finiteMgfParam ζ M, hμ.isFiniteMgfWeight_finiteMgfParam,
    fun _ hγ _ hℓ ↦ hμ.integrable_and_integral_exp_mul_le_finiteMgfParam hγ hℓ⟩

/-- Pushforward characterization of `IsFiniteMgfZeta` for an a.e.-measurable real random variable
$W$ on a probability space $(\Omega, P)$. -/
theorem isFiniteMgfZeta_map_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : AEMeasurable W P) {ζ M : ℝ} :
    IsFiniteMgfZeta ζ M (P.map W) ↔
      0 < ζ ∧ ζ ≤ 1 ∧ (0 ≤ᵐ[P] W) ∧ Integrable W P ∧ ∫ ω, W ω ∂P = 1 ∧
        Integrable (fun ω ↦ Real.exp (ζ * W ω)) P ∧
        ∫ ω, Real.exp (ζ * W ω) ∂P ≤ M := by
  have hprob : IsProbabilityMeasure (P.map W) := inferInstance
  have hae : (∀ᵐ w ∂(P.map W), 0 ≤ w) ↔ (0 ≤ᵐ[P] W) :=
    ae_map_iff hW measurableSet_Ici
  have hid_int : Integrable id (P.map W) ↔ Integrable W P :=
    integrable_map_measure aestronglyMeasurable_id hW
  have hid_eq : ∫ w, w ∂(P.map W) = ∫ ω, W ω ∂P :=
    integral_map hW aestronglyMeasurable_id
  have hexp_meas : Measurable (fun w : ℝ ↦ Real.exp (ζ * w)) := by fun_prop
  have hexp_int :
      Integrable (fun w ↦ Real.exp (ζ * w)) (P.map W) ↔
        Integrable (fun ω ↦ Real.exp (ζ * W ω)) P :=
    integrable_map_measure hexp_meas.aestronglyMeasurable hW
  have hexp_eq : ∫ w, Real.exp (ζ * w) ∂(P.map W) = ∫ ω, Real.exp (ζ * W ω) ∂P :=
    integral_map hW hexp_meas.aestronglyMeasurable
  simp only [isFiniteMgfZeta_iff, hprob, true_and, hae, hid_int, hid_eq, hexp_int, hexp_eq]

/-- Random-variable form of the quadratic MGF bound for a $\mathrm{Finite\text{-}MGF}(\zeta)$
weight random variable $W : \Omega \to \mathbb{R}$ on $(\Omega, P)$. -/
theorem exists_mgf_bound_of_isFiniteMgfZeta_rv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : Ω → ℝ} (hW : AEMeasurable W P) {ζ M : ℝ}
    (hμ : IsFiniteMgfZeta ζ M (P.map W)) :
    ∃ S : ℝ, 2 / ζ ≤ S ∧ IsFiniteMgfWeight S (P.map W) ∧
      ∀ γ ∈ Set.Ioc 0 (ζ / 2), ∀ ℓ ∈ Set.Icc (-1 : ℝ) 1,
        Integrable (fun ω ↦ Real.exp (γ * ℓ * W ω)) P ∧
          ∫ ω, Real.exp (γ * ℓ * W ω) ∂P ≤ 1 + ℓ * γ + S * ℓ ^ 2 * γ ^ 2 := by
  obtain ⟨S, hS_ge, hS_wt, hS_mgf⟩ := exists_isFiniteMgfWeight_of_isFiniteMgfZeta hμ
  refine ⟨S, hS_ge, hS_wt, fun γ hγ ℓ hℓ ↦ ?_⟩
  obtain ⟨hint_map, hle_map⟩ := hS_mgf γ hγ ℓ hℓ
  have hexp_meas : Measurable (fun w : ℝ ↦ Real.exp (γ * ℓ * w)) := by fun_prop
  refine ⟨(integrable_map_measure hexp_meas.aestronglyMeasurable hW).mp hint_map, ?_⟩
  rwa [← integral_map hW hexp_meas.aestronglyMeasurable]

/-- The unit point mass $\delta_1$ satisfies `IsFiniteMgfWeight` with $S = 1$. -/
theorem isFiniteMgfWeight_dirac_one : IsFiniteMgfWeight 1 (Measure.dirac (1 : ℝ)) := by
  refine ⟨inferInstance, le_rfl, ?_, integrable_dirac (by simp), by simp, fun γ hγ ℓ hℓ ↦ ?_⟩
  · rw [ae_dirac_iff measurableSet_Ici]
    norm_num
  · refine ⟨integrable_dirac (by simp), ?_⟩
    rw [integral_dirac]
    have habs : |ℓ * γ| ≤ 1 := by
      rw [abs_mul, abs_of_pos hγ.1]
      have hℓ_abs : |ℓ| ≤ 1 := abs_le.mpr hℓ
      have hγ1 : γ ≤ 1 := by simpa using hγ.2
      calc
        |ℓ| * γ ≤ 1 * γ := mul_le_mul_of_nonneg_right hℓ_abs hγ.1.le
        _ = γ := one_mul γ
        _ ≤ 1 := hγ1
    have hexp := exp_le_one_add_add_sq habs
    have hmul : γ * ℓ * 1 = ℓ * γ := by ring
    rw [hmul]
    linarith [show (ℓ * γ) ^ 2 = 1 * ℓ ^ 2 * γ ^ 2 by ring]

/-- The unit point mass $\delta_1$ satisfies `IsFiniteMgfZeta` with $\zeta = 1$ and $M = e$. -/
theorem isFiniteMgfZeta_dirac_one :
    IsFiniteMgfZeta 1 (Real.exp 1) (Measure.dirac (1 : ℝ)) := by
  refine ⟨inferInstance, zero_lt_one, le_rfl, ?_, integrable_dirac (by simp), by simp,
    integrable_dirac (by simp), ?_⟩
  · rw [ae_dirac_iff measurableSet_Ici]
    norm_num
  · simp

/-- The unit-rate exponential distribution `ProbabilityTheory.expMeasure 1` satisfies
`IsFiniteMgfZeta` with $\zeta = 1 / 2$ and $M = 2$. -/
theorem isFiniteMgfZeta_expMeasure_one :
    IsFiniteMgfZeta (1 / 2) 2 (expMeasure 1) := by
  have hprob : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let dNN : ℝ → ℝ≥0 := fun x ↦ ⟨gammaPDFReal 1 1 x, gammaPDFReal_nonneg zero_lt_one zero_lt_one x⟩
  have hdNN_meas : Measurable dNN :=
    (measurable_gammaPDFReal 1 1).subtype_mk
  have hexp_eq_wd : expMeasure 1 = volume.withDensity (fun x ↦ (dNN x : ℝ≥0∞)) := by
    change volume.withDensity (gammaPDF 1 1) = volume.withDensity (fun x ↦ (dNN x : ℝ≥0∞))
    congr 1
    ext x
    rw [gammaPDF, ENNReal.ofReal_eq_coe_nnreal (gammaPDFReal_nonneg zero_lt_one zero_lt_one x)]
    rfl
  have hae_nn : ∀ᵐ w ∂(expMeasure 1), 0 ≤ w := by
    rw [ae_iff]
    have hset : {w : ℝ | ¬ 0 ≤ w} = Set.Iio 0 := by
      ext w
      simp
    rw [hset, expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
    exact lintegral_gammaPDF_of_nonpos le_rfl
  have hdNN_coe : ∀ x : ℝ, (dNN x : ℝ) = if 0 ≤ x then Real.exp (-x) else 0 := fun x ↦ by
    change gammaPDFReal 1 1 x = if 0 ≤ x then Real.exp (-x) else 0
    simp [gammaPDFReal, Real.Gamma_one]
  have hae_ne_zero : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff]
    have hset0 : {x : ℝ | ¬ x ≠ 0} = {0} := by
      ext x
      simp
    rw [hset0]
    exact MeasureTheory.measure_singleton 0
  have hid_smul_ae : (fun x : ℝ ↦ dNN x • x) =ᵐ[volume]
      Set.indicator (Set.Ioi 0) (fun x ↦ Real.exp (-x) * x ^ ((2 : ℝ) - 1)) := by
    filter_upwards [hae_ne_zero] with x hx0
    rw [NNReal.smul_def, hdNN_coe x]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hnot0 : ¬ 0 ≤ x := not_le.mpr hx
      have hnot_pos : x ∉ Set.Ioi (0 : ℝ) := not_lt.mpr hx.le
      simp [hnot0, hnot_pos]
    · exact absurd rfl hx0
    · have h0 : 0 ≤ x := hx.le
      have hpos : x ∈ Set.Ioi (0 : ℝ) := hx
      have hrpow : x ^ ((2 : ℝ) - 1) = x := by norm_num
      simp [h0, hpos, hrpow]
  have hid_Ioi_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ ((2 : ℝ) - 1))
      (Set.Ioi 0) volume :=
    Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 2)
  have hid_int : Integrable id (expMeasure 1) := by
    rw [hexp_eq_wd, integrable_withDensity_iff_integrable_smul hdNN_meas]
    exact ((integrable_indicator_iff measurableSet_Ioi).mpr hid_Ioi_int).congr hid_smul_ae.symm
  have hid_mean : ∫ w, w ∂(expMeasure 1) = 1 := by
    change ∫ w, id w ∂(expMeasure 1) = 1
    rw [hexp_eq_wd, integral_withDensity_eq_integral_smul hdNN_meas]
    simp only [id_eq]
    rw [integral_congr_ae hid_smul_ae, integral_indicator measurableSet_Ioi]
    have hcomm : (fun x : ℝ ↦ Real.exp (-x) * x ^ ((2 : ℝ) - 1)) =
        fun x : ℝ ↦ x ^ ((2 : ℝ) - 1) * Real.exp (-(1 * x)) := by
      ext x
      ring_nf
    rw [hcomm, Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 2) zero_lt_one]
    have hg2 : Real.Gamma 2 = 1 := by simp
    rw [hg2]
    norm_num
  have hmgf_smul_ae : (fun x : ℝ ↦ dNN x • Real.exp ((1 / 2 : ℝ) * x)) =ᵐ[volume]
      Set.indicator (Set.Ioi 0) (fun x ↦ Real.exp (-((1 / 2 : ℝ) * x))) := by
    filter_upwards [hae_ne_zero] with x hx0
    rw [NNReal.smul_def, hdNN_coe x]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hnot0 : ¬ 0 ≤ x := not_le.mpr hx
      have hnot_pos : x ∉ Set.Ioi (0 : ℝ) := not_lt.mpr hx.le
      simp [hnot0, hnot_pos]
    · exact absurd rfl hx0
    · have h0 : 0 ≤ x := hx.le
      have hpos : x ∈ Set.Ioi (0 : ℝ) := hx
      rw [ite_eq_left h0, smul_eq_mul, Set.indicator_of_mem hpos, ← Real.exp_add]
      congr 1
      ring
  have hmgf_Ioi_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-((1 / 2 : ℝ) * x)))
      (Set.Ioi 0) volume := by
    simpa only [neg_mul] using exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 2)
  have hmgf_int : Integrable (fun w ↦ Real.exp ((1 / 2 : ℝ) * w)) (expMeasure 1) := by
    rw [hexp_eq_wd, integrable_withDensity_iff_integrable_smul hdNN_meas]
    exact ((integrable_indicator_iff measurableSet_Ioi).mpr hmgf_Ioi_int).congr hmgf_smul_ae.symm
  have hmgf_val : ∫ w, Real.exp ((1 / 2 : ℝ) * w) ∂(expMeasure 1) ≤ 2 := by
    rw [hexp_eq_wd, integral_withDensity_eq_integral_smul hdNN_meas,
      integral_congr_ae hmgf_smul_ae, integral_indicator measurableSet_Ioi]
    have hrpow0 : (fun x : ℝ ↦ Real.exp (-((1 / 2 : ℝ) * x))) =
        fun x : ℝ ↦ x ^ ((1 : ℝ) - 1) * Real.exp (-((1 / 2 : ℝ) * x)) := by
      ext x
      simp
    rw [hrpow0, Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2),
      Real.Gamma_one]
    norm_num
  exact ⟨hprob, by norm_num, by norm_num, hae_nn, hid_int, hid_mean, hmgf_int, hmgf_val⟩

/-- Exponential upper tail bound for any `IsFiniteMgfWeight` distribution:
for all $t \in \mathbb{R}$, $\mu(t, \infty) \le 3 \exp(-t / S)$. -/
theorem IsFiniteMgfWeight.measureReal_gt_le {S : ℝ} {μ : Measure ℝ}
    (hμ : IsFiniteMgfWeight S μ) (t : ℝ) :
    μ.real {w | t < w} ≤ 3 * Real.exp (-t / S) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hS1 : 1 ≤ S := hμ.one_le
  have hS0 : 0 < S := hμ.pos
  have hγ : 1 / S ∈ Set.Ioc 0 (1 / S) := ⟨by positivity, le_rfl⟩
  have hℓ : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hint : Integrable (fun w ↦ Real.exp ((1 / S) * w)) μ := by
    simpa using hμ.integrable_exp_mul hγ hℓ
  have hmgf : ∫ w, Real.exp ((1 / S) * w) ∂μ ≤ 3 := by
    have h1 := hμ.integral_exp_mul_le hγ hℓ
    simp only [mul_one] at h1
    have hinv_le : 1 / S ≤ 1 := div_le_one_of_le₀ hS1 hS0.le
    have hsimp : S * 1 ^ 2 * (1 / S) ^ 2 = 1 / S := by
      field_simp [hS0.ne']
    linarith
  have hsub : {w : ℝ | t < w} ⊆ {w : ℝ | Real.exp (t / S) ≤ Real.exp ((1 / S) * w)} := by
    intro w hw
    rw [Set.mem_ofPred_eq] at hw ⊢
    refine Real.exp_le_exp.mpr ?_
    have htw : t / S ≤ w / S := div_le_div_of_nonneg_right hw.le hS0.le
    linarith [show (1 / S) * w = w / S by ring]
  have hmarkov : Real.exp (t / S) * μ.real {w | t < w} ≤ 3 := by
    calc
      Real.exp (t / S) * μ.real {w | t < w}
        ≤ Real.exp (t / S) * μ.real {w | Real.exp (t / S) ≤ Real.exp ((1 / S) * w)} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_nonneg _)
      _ ≤ ∫ w, Real.exp ((1 / S) * w) ∂μ :=
          mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
            hint (Real.exp (t / S))
      _ ≤ 3 := hmgf
  have hmul := mul_le_mul_of_nonneg_right hmarkov (Real.exp_nonneg (-t / S))
  have hcancel : Real.exp (t / S) * μ.real {w | t < w} * Real.exp (-t / S) =
      μ.real {w | t < w} := by
    calc
      Real.exp (t / S) * μ.real {w | t < w} * Real.exp (-t / S)
        = μ.real {w | t < w} * (Real.exp (t / S) * Real.exp (-t / S)) := by ring
      _ = μ.real {w | t < w} * 1 := by
        rw [← Real.exp_add]
        have h0 : t / S + -t / S = 0 := by ring
        rw [h0, Real.exp_zero]
      _ = μ.real {w | t < w} := mul_one _
  linarith

end FiniteMgf

end Papers.arxiv_2308_11083
