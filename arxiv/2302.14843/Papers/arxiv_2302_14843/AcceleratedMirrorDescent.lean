module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Liu, Ta Duy Nguyen, Thien H.
   Nguyen, Alina Ene, Huy L. Nguyen, "High Probability Convergence of Stochastic Gradient
   Methods", arXiv:2302.14843v1, https://arxiv.org/abs/2302.14843. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14843.MirrorDescent

/-!
# Accelerated Stochastic Mirror Descent: Core Concentration (`arXiv:2302.14843`, Section 3.2)

This module formalizes Algorithm 2 (`alg:acc-md`, Accelerated Stochastic Mirror Descent), the
deterministic one-step accelerated descent inequality (`lem:acc-md-basic-analysis`), the
conditional exponential moment bound (`thm:acc-md-concentration-subgaussian`), and the general
weighted high-probability convergence bound (`cor:acc-md-convergence`) on an arbitrary real normed
vector space `E` under standard Lean axioms. Concrete step-size schedules, `thm:acc-md-convergence`,
and the Rademacher non-vacuity witness live in
`Papers.arxiv_2302_14843.AcceleratedMirrorDescentConvergence`.

## Main declarations

- `Papers.arxiv_2302_14843.asmdAlpha`: momentum weight schedule `α_t = 2 / (t + 1)`.
- `Papers.arxiv_2302_14843.IsASMDSequence`: formalization of Algorithm 2 (`alg:acc-md`).
- `Papers.arxiv_2302_14843.asmd_basic_analysis`: one-step deterministic descent inequality
  (`lem:acc-md-basic-analysis`).
- `Papers.arxiv_2302_14843.asmd_concentration_subgaussian`: conditional MGF bound
  (`thm:acc-md-concentration-subgaussian`).
- `Papers.arxiv_2302_14843.asmd_convergence_of_weights`: general weighted high-probability bound
  (`cor:acc-md-convergence`).

## Source correspondence

- `convex.tex:188-207`: `asmdAlpha`, `IsASMDSequence`.
- `convex.tex:225-233`, `appendix.tex:330-371`:
  `asmd_basic_analysis`.
- `convex.tex:246-252`, `appendix.tex:373-423`:
  `asmd_concentration_subgaussian`.
- `convex.tex:255-264`, `appendix.tex:425-453`:
  `asmd_convergence_of_weights`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2302_14843

/-! ### Momentum Weights, Algorithm 2 (`alg:acc-md`), and One-Step Descent -/

section AlgorithmAndBasic

/-- Momentum weight sequence `α_t = 2 / (t + 1)` used in Algorithm 2 (`alg:acc-md`). -/
noncomputable def asmdAlpha (t : ℕ) : ℝ :=
  2 / ((t : ℝ) + 1)

/-- Definitional unfolding of `asmdAlpha`. -/
theorem asmdAlpha_def (t : ℕ) : asmdAlpha t = 2 / ((t : ℝ) + 1) := by
  rfl

@[simp]
theorem asmdAlpha_one : asmdAlpha 1 = 1 := by
  rw [asmdAlpha_def]; norm_num

/-- Positivity of `asmdAlpha t` for every `t : ℕ`. -/
theorem asmdAlpha_pos (t : ℕ) : 0 < asmdAlpha t := by
  rw [asmdAlpha_def]; positivity

/-- Upper bound `asmdAlpha t ≤ 1` for every `1 ≤ t`. -/
theorem asmdAlpha_le_one {t : ℕ} (ht : 1 ≤ t) : asmdAlpha t ≤ 1 := by
  rw [asmdAlpha_def, div_le_one (by positivity)]
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  linarith

/-- Identity `1 / asmdAlpha t = (t + 1) / 2`. -/
theorem inv_asmdAlpha (t : ℕ) : 1 / asmdAlpha t = ((t : ℝ) + 1) / 2 := by
  rw [asmdAlpha_def, one_div_div]

/-- Identity `(1 - asmdAlpha t) / asmdAlpha t = (t - 1) / 2`. -/
theorem one_sub_asmdAlpha_div (t : ℕ) :
    (1 - asmdAlpha t) / asmdAlpha t = ((t : ℝ) - 1) / 2 := by
  rw [asmdAlpha_def]
  have hpos : (t : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hpos]
  ring

/-- Formalization of Algorithm 2 (`alg:acc-md`, Accelerated Stochastic Mirror Descent):
`x 0 = y 0 = z 0 ∈ 𝒳`, iterates `y t, z t` are `ℱ (t + 1)`-measurable and stay in `𝒳` for
`0 ≤ t ≤ T`, and for each `1 ≤ t ≤ T`, `x t`, `z t`, `y t` satisfy the Nesterov-style mirror
proximal update with momentum `α_t = 2 / (t + 1)`. -/
def IsASMDSequence {Ω E : Type*} [m0 : MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℱ : Filtration ℕ m0) (T : ℕ) (𝒳 : Set E) (ψ : E → ℝ) (η : ℕ → ℝ)
    (x y z : ℕ → Ω → E) (hn : ℕ → Ω → StrongDual ℝ E) : Prop :=
  (∀ ω, x 0 ω = z 0 ω ∧ y 0 ω = z 0 ω) ∧
  (∀ t ∈ Finset.Icc 0 T, StronglyMeasurable[ℱ (t + 1)] (y t) ∧
    StronglyMeasurable[ℱ (t + 1)] (z t) ∧ ∀ ω, y t ω ∈ 𝒳 ∧ z t ω ∈ 𝒳) ∧
  (∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (hn t) ∧
    ∀ ω, x t ω = (1 - asmdAlpha t) • y (t - 1) ω + asmdAlpha t • z (t - 1) ω ∧
      IsMinOn (Optimization.bregmanProxObj ψ (η t • hn t ω) 1 (z (t - 1) ω)) 𝒳 (z t ω) ∧
      y t ω = (1 - asmdAlpha t) • y (t - 1) ω + asmdAlpha t • z t ω)

/-- Definitional unfolding of `IsASMDSequence`. -/
theorem isASMDSequence_def {Ω E : Type*} [m0 : MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ℱ : Filtration ℕ m0) (T : ℕ) (𝒳 : Set E) (ψ : E → ℝ) (η : ℕ → ℝ)
    (x y z : ℕ → Ω → E) (hn : ℕ → Ω → StrongDual ℝ E) :
    IsASMDSequence ℱ T 𝒳 ψ η x y z hn =
      ((∀ ω, x 0 ω = z 0 ω ∧ y 0 ω = z 0 ω) ∧
      (∀ t ∈ Finset.Icc 0 T, StronglyMeasurable[ℱ (t + 1)] (y t) ∧
        StronglyMeasurable[ℱ (t + 1)] (z t) ∧ ∀ ω, y t ω ∈ 𝒳 ∧ z t ω ∈ 𝒳) ∧
      (∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (hn t) ∧
        ∀ ω, x t ω = (1 - asmdAlpha t) • y (t - 1) ω + asmdAlpha t • z (t - 1) ω ∧
          IsMinOn (Optimization.bregmanProxObj ψ (η t • hn t ω) 1 (z (t - 1) ω)) 𝒳 (z t ω) ∧
          y t ω = (1 - asmdAlpha t) • y (t - 1) ω + asmdAlpha t • z t ω)) := by
  rfl

/-- Logical equivalence characterizing `IsASMDSequence`. -/
@[simp]
theorem isASMDSequence_iff {Ω E : Type*} [m0 : MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ℱ : Filtration ℕ m0} {T : ℕ} {𝒳 : Set E} {ψ : E → ℝ} {η : ℕ → ℝ}
    {x y z : ℕ → Ω → E} {hn : ℕ → Ω → StrongDual ℝ E} :
    IsASMDSequence ℱ T 𝒳 ψ η x y z hn ↔
      (∀ ω, x 0 ω = z 0 ω ∧ y 0 ω = z 0 ω) ∧
      (∀ t ∈ Finset.Icc 0 T, StronglyMeasurable[ℱ (t + 1)] (y t) ∧
        StronglyMeasurable[ℱ (t + 1)] (z t) ∧ ∀ ω, y t ω ∈ 𝒳 ∧ z t ω ∈ 𝒳) ∧
      (∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (hn t) ∧
        ∀ ω, x t ω = (1 - asmdAlpha t) • y (t - 1) ω + asmdAlpha t • z (t - 1) ω ∧
          IsMinOn (Optimization.bregmanProxObj ψ (η t • hn t ω) 1 (z (t - 1) ω)) 𝒳 (z t ω) ∧
          y t ω = (1 - asmdAlpha t) • y (t - 1) ω + asmdAlpha t • z t ω) := by
  rfl

/-- One-step ASMD potential increment `B_t` from `lem:acc-md-basic-analysis`. -/
noncomputable def asmdIncrement {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f ψ : E → ℝ) (G L : ℝ) (η : ℕ → ℝ) (y z : ℕ → Ω → E) (xStar : E) (t : ℕ) (ω : Ω) : ℝ :=
  (η t / asmdAlpha t) * (f (y t ω) - f xStar) -
    (η t * (1 - asmdAlpha t) / asmdAlpha t) * (f (y (t - 1) ω) - f xStar) -
    (η t ^ 2 / (1 - L * asmdAlpha t * η t)) * G ^ 2 +
    bregmanDivergence ψ xStar (z t ω) - bregmanDivergence ψ xStar (z (t - 1) ω)

/-- Definitional unfolding of `asmdIncrement`. -/
theorem asmdIncrement_def {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f ψ : E → ℝ) (G L : ℝ) (η : ℕ → ℝ) (y z : ℕ → Ω → E) (xStar : E) (t : ℕ) :
    asmdIncrement f ψ G L η y z xStar t = fun ω ↦
      (η t / asmdAlpha t) * (f (y t ω) - f xStar) -
        (η t * (1 - asmdAlpha t) / asmdAlpha t) * (f (y (t - 1) ω) - f xStar) -
        (η t ^ 2 / (1 - L * asmdAlpha t * η t)) * G ^ 2 +
        bregmanDivergence ψ xStar (z t ω) - bregmanDivergence ψ xStar (z (t - 1) ω) := by
  rfl

@[simp]
theorem asmdIncrement_apply {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f ψ : E → ℝ) (G L : ℝ) (η : ℕ → ℝ) (y z : ℕ → Ω → E) (xStar : E) (t : ℕ) (ω : Ω) :
    asmdIncrement f ψ G L η y z xStar t ω =
      (η t / asmdAlpha t) * (f (y t ω) - f xStar) -
        (η t * (1 - asmdAlpha t) / asmdAlpha t) * (f (y (t - 1) ω) - f xStar) -
        (η t ^ 2 / (1 - L * asmdAlpha t * η t)) * G ^ 2 +
        bregmanDivergence ψ xStar (z t ω) - bregmanDivergence ψ xStar (z (t - 1) ω) := by
  rfl

/-- Weighted ASMD martingale increment `Z_t = w_t B_t - 6 σ^2 w_t^2 η_t^2 D_ψ(x*, z_{t-1})`. -/
noncomputable def asmdWeightedIncrement {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f ψ : E → ℝ) (G L σ : ℝ) (η w : ℕ → ℝ) (y z : ℕ → Ω → E) (xStar : E) (t : ℕ) (ω : Ω) :
    ℝ :=
  w t * asmdIncrement f ψ G L η y z xStar t ω -
    (6 * σ ^ 2 * w t ^ 2 * η t ^ 2) * bregmanDivergence ψ xStar (z (t - 1) ω)

/-- Definitional unfolding of `asmdWeightedIncrement`. -/
theorem asmdWeightedIncrement_def {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f ψ : E → ℝ) (G L σ : ℝ) (η w : ℕ → ℝ) (y z : ℕ → Ω → E) (xStar : E) (t : ℕ) :
    asmdWeightedIncrement f ψ G L σ η w y z xStar t = fun ω ↦
      w t * asmdIncrement f ψ G L η y z xStar t ω -
        (6 * σ ^ 2 * w t ^ 2 * η t ^ 2) * bregmanDivergence ψ xStar (z (t - 1) ω) := by
  rfl

@[simp]
theorem asmdWeightedIncrement_apply {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f ψ : E → ℝ) (G L σ : ℝ) (η w : ℕ → ℝ) (y z : ℕ → Ω → E) (xStar : E) (t : ℕ) (ω : Ω) :
    asmdWeightedIncrement f ψ G L σ η w y z xStar t ω =
      w t * asmdIncrement f ψ G L η y z xStar t ω -
        (6 * σ ^ 2 * w t ^ 2 * η t ^ 2) * bregmanDivergence ψ xStar (z (t - 1) ω) := by
  rfl

/-- One-step deterministic descent inequality for Accelerated Stochastic Mirror Descent
(`lem:acc-md-basic-analysis`). -/
theorem asmd_basic_analysis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {𝒳 : Set E} {f ψ : E → ℝ} {gradf : E → StrongDual ℝ E} {G L α η : ℝ}
    {x_curr y_prev y_curr z_prev z_curr xStar : E} {hn_t : StrongDual ℝ E}
    (hf : ConvexOn ℝ 𝒳 f) (hgradf : ∀ u ∈ 𝒳, HasFDerivWithinAt f (gradf u) 𝒳 u)
    (hsmooth : ∀ u ∈ 𝒳, ∀ v ∈ 𝒳,
      f v ≤ f u + gradf u (v - u) + G * ‖v - u‖ + (L / 2) * ‖v - u‖ ^ 2)
    (hψ : StrongConvexOn 𝒳 1 ψ) (hψ_diff : ∀ u ∈ 𝒳, DifferentiableAt ℝ ψ u)
    (hy_prev : y_prev ∈ 𝒳) (hz_prev : z_prev ∈ 𝒳) (hz_curr : z_curr ∈ 𝒳) (hxStar : xStar ∈ 𝒳)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hη0 : 0 < η) (hdenom : 0 < 1 - L * α * η)
    (hx_eq : x_curr = (1 - α) • y_prev + α • z_prev)
    (hy_eq : y_curr = (1 - α) • y_prev + α • z_curr)
    (hmin_prox : IsMinOn (Optimization.bregmanProxObj ψ (η • hn_t) 1 z_prev) 𝒳 z_curr) :
    (η / α) * (f y_curr - f xStar) - (η * (1 - α) / α) * (f y_prev - f xStar) -
        (η ^ 2 / (1 - L * α * η)) * G ^ 2 +
        bregmanDivergence ψ xStar z_curr - bregmanDivergence ψ xStar z_prev ≤
      η * (hn_t - gradf x_curr) (xStar - z_prev) +
        (η ^ 2 / (1 - L * α * η)) * ‖hn_t - gradf x_curr‖ ^ 2 := by
  have hx_mem : x_curr ∈ 𝒳 := by
    rw [hx_eq]; exact hf.1 hy_prev hz_prev (by linarith) hα0.le (by ring)
  have hy_mem : y_curr ∈ 𝒳 := by
    rw [hy_eq]; exact hf.1 hy_prev hz_curr (by linarith) hα0.le (by ring)
  have hdiff_yx : y_curr - x_curr = α • (z_curr - z_prev) := by
    rw [hy_eq, hx_eq, smul_sub]; abel
  have hnorm_yx : ‖y_curr - x_curr‖ = α * ‖z_curr - z_prev‖ := by
    rw [hdiff_yx, norm_smul, Real.norm_of_nonneg hα0.le]
  have hsplit_yx : y_curr - x_curr = (1 - α) • (y_prev - x_curr) + α • (z_curr - x_curr) := by
    rw [hy_eq, smul_sub, smul_sub, sub_add_sub_comm, ← add_smul]; simp
  have hsm := hsmooth x_curr hx_mem y_curr hy_mem
  have hgrad_split : gradf x_curr (y_curr - x_curr) =
      (1 - α) * gradf x_curr (y_prev - x_curr) + α * gradf x_curr (z_curr - x_curr) := by
    rw [hsplit_yx, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have htan_y : f x_curr + gradf x_curr (y_prev - x_curr) ≤ f y_prev :=
    (convexOn_iff_tangent_le_of_hasFDerivWithinAt hf.1 hgradf).mp hf y_prev hy_prev x_curr hx_mem
  have htan_star : f x_curr + gradf x_curr (xStar - x_curr) ≤ f xStar :=
    (convexOn_iff_tangent_le_of_hasFDerivWithinAt hf.1 hgradf).mp hf xStar hxStar x_curr hx_mem
  have hstep_f : f y_curr ≤ (1 - α) * f y_prev + α * (f x_curr + gradf x_curr (z_curr - x_curr)) +
      G * α * ‖z_curr - z_prev‖ + (L / 2) * α ^ 2 * ‖z_curr - z_prev‖ ^ 2 := by
    have hmul_y := mul_le_mul_of_nonneg_left htan_y (show (0 : ℝ) ≤ 1 - α by linarith)
    rw [hgrad_split, hnorm_yx, mul_pow] at hsm; linarith
  have hψ_conv : ConvexOn ℝ 𝒳 ψ := strongConvexOn_zero.mp (hψ.mono zero_le_one)
  have h3pt := Optimization.bregman_three_point_prox_le hψ_conv zero_le_one hz_curr hxStar
    hmin_prox (hψ_diff z_curr hz_curr)
  have h3pt' : bregmanDivergence ψ xStar z_curr - bregmanDivergence ψ xStar z_prev +
      bregmanDivergence ψ z_curr z_prev ≤ η * hn_t (xStar - z_curr) := by
    rw [show z_curr - xStar = -(xStar - z_curr) by abel, map_neg, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, one_mul] at h3pt
    linarith
  have hquad_z := Optimization.bregmanDivergence_ge_half_mul_norm_sq hψ hz_curr hz_prev
    (hψ_diff z_prev hz_prev)
  let ξ : StrongDual ℝ E := hn_t - gradf x_curr
  have hhn_split : hn_t (xStar - z_curr) = gradf x_curr (xStar - z_curr) + ξ (xStar - z_curr) := by
    simp only [ξ, FunLike.coe_sub, Pi.sub_apply]; ring
  have hgrad_comb : gradf x_curr (z_curr - x_curr) + gradf x_curr (xStar - z_curr) =
      gradf x_curr (xStar - x_curr) := by rw [← map_add]; congr 1; abel
  have hξ_split : ξ (xStar - z_curr) = ξ (xStar - z_prev) + ξ (z_prev - z_curr) := by
    rw [← map_add]; congr 1; abel
  have hξ_op : ξ (z_prev - z_curr) ≤ ‖ξ‖ * ‖z_curr - z_prev‖ := by
    calc
      ξ (z_prev - z_curr) ≤ |ξ (z_prev - z_curr)| := le_abs_self _
      _ = ‖ξ (z_prev - z_curr)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ξ‖ * ‖z_prev - z_curr‖ := ξ.le_opNorm _
      _ = ‖ξ‖ * ‖z_curr - z_prev‖ := by rw [norm_sub_rev z_prev z_curr]
  have h3pt_scaled :
      (α / η) * (bregmanDivergence ψ xStar z_curr - bregmanDivergence ψ xStar z_prev) +
        (α / (2 * η)) * ‖z_curr - z_prev‖ ^ 2 ≤
      α * gradf x_curr (xStar - z_curr) + α * ξ (xStar - z_prev) +
        α * ‖ξ‖ * ‖z_curr - z_prev‖ := by
    have hmul := mul_le_mul_of_nonneg_left h3pt' (show (0 : ℝ) ≤ α / η by positivity)
    have hquad_mul := mul_le_mul_of_nonneg_left hquad_z (show (0 : ℝ) ≤ α / η by positivity)
    have hα_mul : (α / η) * (η * hn_t (xStar - z_curr)) =
        α * gradf x_curr (xStar - z_curr) + α * ξ (xStar - z_prev) + α * ξ (z_prev - z_curr) := by
      rw [hhn_split, hξ_split]; field_simp [hη0.ne']; ring
    have hξ_mul := mul_le_mul_of_nonneg_left hξ_op hα0.le
    rw [hα_mul] at hmul
    linarith [show (α / η) * ((1 : ℝ) / 2 * ‖z_curr - z_prev‖ ^ 2) =
      (α / (2 * η)) * ‖z_curr - z_prev‖ ^ 2 by ring]
  have hcomb :
      f y_curr - f xStar +
          (α / η) * (bregmanDivergence ψ xStar z_curr - bregmanDivergence ψ xStar z_prev) ≤
        (1 - α) * (f y_prev - f xStar) + α * ξ (xStar - z_prev) +
          α * (‖ξ‖ + G) * ‖z_curr - z_prev‖ -
          α * ((1 - L * α * η) / (2 * η)) * ‖z_curr - z_prev‖ ^ 2 := by
    have htan_mul := mul_le_mul_of_nonneg_left htan_star hα0.le
    have hgrad_mul : α * gradf x_curr (z_curr - x_curr) + α * gradf x_curr (xStar - z_curr) =
        α * gradf x_curr (xStar - x_curr) := by rw [← mul_add, hgrad_comb]
    have hcoeff : α / (2 * η) - (L / 2) * α ^ 2 = α * ((1 - L * α * η) / (2 * η)) := by
      field_simp [hη0.ne']
    have hcoeff_mul :
        (α / (2 * η)) * ‖z_curr - z_prev‖ ^ 2 - (L / 2) * α ^ 2 * ‖z_curr - z_prev‖ ^ 2 =
          α * ((1 - L * α * η) / (2 * η)) * ‖z_curr - z_prev‖ ^ 2 := by rw [← sub_mul, hcoeff]
    linarith
  have hcomplete :
      α * (‖ξ‖ + G) * ‖z_curr - z_prev‖ -
          α * ((1 - L * α * η) / (2 * η)) * ‖z_curr - z_prev‖ ^ 2 ≤
        (α * η / (1 - L * α * η)) * (‖ξ‖ ^ 2 + G ^ 2) := by
    have hstep1 : (‖ξ‖ + G) * ‖z_curr - z_prev‖ -
        ((1 - L * α * η) / (2 * η)) * ‖z_curr - z_prev‖ ^ 2 ≤
        (η / (1 - L * α * η)) * (‖ξ‖ ^ 2 + G ^ 2) := by
      refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 2 * η * (1 - L * α * η) by positivity)
      have hl : 2 * η * (1 - L * α * η) * ((‖ξ‖ + G) * ‖z_curr - z_prev‖ -
          ((1 - L * α * η) / (2 * η)) * ‖z_curr - z_prev‖ ^ 2) =
          2 * η * (1 - L * α * η) * (‖ξ‖ + G) * ‖z_curr - z_prev‖ -
            (1 - L * α * η) ^ 2 * ‖z_curr - z_prev‖ ^ 2 := by field_simp [hη0.ne']
      have hr : 2 * η * (1 - L * α * η) * ((η / (1 - L * α * η)) * (‖ξ‖ ^ 2 + G ^ 2)) =
          2 * η ^ 2 * (‖ξ‖ ^ 2 + G ^ 2) := by
        rw [show 2 * η * (1 - L * α * η) * ((η / (1 - L * α * η)) * (‖ξ‖ ^ 2 + G ^ 2)) =
          2 * η ^ 2 * ((1 - L * α * η) / (1 - L * α * η)) * (‖ξ‖ ^ 2 + G ^ 2) by ring,
          div_self hdenom.ne', mul_one]
      rw [hl, hr]
      nlinarith [sq_nonneg ((1 - L * α * η) * ‖z_curr - z_prev‖ - η * (‖ξ‖ + G)),
        sq_nonneg (‖ξ‖ - G), sq_nonneg η]
    have hmul := mul_le_mul_of_nonneg_left hstep1 hα0.le
    linarith [show α * ((‖ξ‖ + G) * ‖z_curr - z_prev‖ -
        ((1 - L * α * η) / (2 * η)) * ‖z_curr - z_prev‖ ^ 2) =
      α * (‖ξ‖ + G) * ‖z_curr - z_prev‖ -
        α * ((1 - L * α * η) / (2 * η)) * ‖z_curr - z_prev‖ ^ 2 by ring,
      show α * ((η / (1 - L * α * η)) * (‖ξ‖ ^ 2 + G ^ 2)) =
        (α * η / (1 - L * α * η)) * (‖ξ‖ ^ 2 + G ^ 2) by ring]
  have hfinal := mul_le_mul_of_nonneg_left (hcomb.trans (by linarith : _ ≤
    (1 - α) * (f y_prev - f xStar) + α * ξ (xStar - z_prev) +
      (α * η / (1 - L * α * η)) * (‖ξ‖ ^ 2 + G ^ 2))) (show (0 : ℝ) ≤ η / α by positivity)
  have hlhs_eq : (η / α) * (f y_curr - f xStar +
      (α / η) * (bregmanDivergence ψ xStar z_curr - bregmanDivergence ψ xStar z_prev)) =
      (η / α) * (f y_curr - f xStar) +
        bregmanDivergence ψ xStar z_curr - bregmanDivergence ψ xStar z_prev := by
    field_simp [hα0.ne', hη0.ne']; ring
  have hrhs_eq : (η / α) * ((1 - α) * (f y_prev - f xStar) + α * ξ (xStar - z_prev) +
      (α * η / (1 - L * α * η)) * (‖ξ‖ ^ 2 + G ^ 2)) =
      (η * (1 - α) / α) * (f y_prev - f xStar) + η * ξ (xStar - z_prev) +
        (η ^ 2 / (1 - L * α * η)) * G ^ 2 + (η ^ 2 / (1 - L * α * η)) * ‖ξ‖ ^ 2 := by
    field_simp [hα0.ne', hdenom.ne']; ring
  rw [hlhs_eq, hrhs_eq] at hfinal
  linarith

end AlgorithmAndBasic

/-! ### Conditional MGF Concentration (`thm:acc-md-concentration-subgaussian`) and Weighted Bound -/

section Concentration

variable {Ω E : Type*} [m0 : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure[m0] Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma asmd_step_mgf_props (ℱ : Filtration ℕ m0) (T : ℕ) {𝒳 : Set E}
    {f ψ : E → ℝ} {gradf : E → StrongDual ℝ E} {G L σ : ℝ} {η w : ℕ → ℝ}
    {x y z : ℕ → Ω → E} {hn : ℕ → Ω → StrongDual ℝ E} {xStar : E}
    (hf : ConvexOn ℝ 𝒳 f) (hgradf : ∀ u ∈ 𝒳, HasFDerivWithinAt f (gradf u) 𝒳 u)
    (hsmooth : ∀ u ∈ 𝒳, ∀ v ∈ 𝒳,
      f v ≤ f u + gradf u (v - u) + G * ‖v - u‖ + (L / 2) * ‖v - u‖ ^ 2)
    (hψ : StrongConvexOn 𝒳 1 ψ) (hψ_diff : ∀ u ∈ 𝒳, DifferentiableAt ℝ ψ u)
    (hψ_fderiv_cont : ContinuousOn (fderiv ℝ ψ) 𝒳)
    (hxStar : xStar ∈ 𝒳)
    (hasmd : IsASMDSequence ℱ T 𝒳 ψ η x y z hn)
    (hξm : ∀ t ∈ Finset.Icc 1 T, AEStronglyMeasurable (fun ω ↦ hn t ω - gradf (x t ω)) P)
    (hξ_mean : ∀ t ∈ Finset.Icc 1 T, P[fun ω ↦ hn t ω - gradf (x t ω) | ℱ t] =ᵐ[P] 0)
    (hξ_sg : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussian (fun ω ↦ ‖hn t ω - gradf (x t ω)‖) σ (ℱ t) P)
    (hη : ∀ t ∈ Finset.Icc 1 T, 0 < η t)
    (hdenom : ∀ t ∈ Finset.Icc 1 T, 0 < 1 - L * asmdAlpha t * η t)
    (hw : ∀ t ∈ Finset.Icc 1 T, 0 ≤ w t)
    (hwη : ∀ t ∈ Finset.Icc 1 T,
      w t * η t ^ 2 / (1 - L * asmdAlpha t * η t) ≤ 1 / (4 * σ ^ 2)) :
    (∀ t ∈ Finset.Icc 1 T,
      StronglyMeasurable[ℱ (t + 1)] (asmdWeightedIncrement f ψ G L σ η w y z xStar t)) ∧
    (∀ t ∈ Finset.Icc 1 T,
      Integrable (fun ω ↦ Real.exp (asmdWeightedIncrement f ψ G L σ η w y z xStar t ω)) P) ∧
    (∀ t ∈ Finset.Icc 1 T,
      P[fun ω ↦ Real.exp (asmdWeightedIncrement f ψ G L σ η w y z xStar t ω) | ℱ t] ≤ᵐ[P]
        fun _ ↦ Real.exp (3 * σ ^ 2 * (w t * η t ^ 2 / (1 - L * asmdAlpha t * η t)))) := by
  have hf_cont : ContinuousOn f 𝒳 := fun u hu ↦ (hgradf u hu).continuousWithinAt
  have hD_cont : ContinuousOn (fun u ↦ bregmanDivergence ψ xStar u) 𝒳 :=
    continuousOn_bregmanDivergence_right hψ_diff hψ_fderiv_cont xStar
  have hseq := isASMDSequence_iff.mp hasmd
  have hZm : ∀ t ∈ Finset.Icc 1 T,
      StronglyMeasurable[ℱ (t + 1)] (asmdWeightedIncrement f ψ G L σ η w y z xStar t) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    have ht0 : t ∈ Finset.Icc 0 T := Finset.mem_Icc.mpr ⟨Nat.zero_le t, ht.2⟩
    have htp : t - 1 ∈ Finset.Icc 0 T := Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
    have hidx : t - 1 + 1 = t := Nat.sub_add_cancel ht.1
    have hy_prev_sm : StronglyMeasurable[ℱ (t + 1)] (y (t - 1)) := by
      have h1 := (hseq.2.1 (t - 1) htp).1
      rw [hidx] at h1
      exact h1.mono (ℱ.mono (Nat.le_succ t))
    have hz_prev_sm : StronglyMeasurable[ℱ (t + 1)] (z (t - 1)) := by
      have h1 := (hseq.2.1 (t - 1) htp).2.1
      rw [hidx] at h1
      exact h1.mono (ℱ.mono (Nat.le_succ t))
    have hfy : StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ f (y t ω)) :=
      ContinuousOn.comp_stronglyMeasurable_of_mem (hseq.2.1 t ht0).1
        (fun ω ↦ ((hseq.2.1 t ht0).2.2 ω).1) hf_cont
    have hfy_prev : StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ f (y (t - 1) ω)) :=
      ContinuousOn.comp_stronglyMeasurable_of_mem hy_prev_sm
        (fun ω ↦ ((hseq.2.1 (t - 1) htp).2.2 ω).1) hf_cont
    have hDz : StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ bregmanDivergence ψ xStar (z t ω)) :=
      ContinuousOn.comp_stronglyMeasurable_of_mem (hseq.2.1 t ht0).2.1
        (fun ω ↦ ((hseq.2.1 t ht0).2.2 ω).2) hD_cont
    have hDz_prev : StronglyMeasurable[ℱ (t + 1)]
        (fun ω ↦ bregmanDivergence ψ xStar (z (t - 1) ω)) :=
      ContinuousOn.comp_stronglyMeasurable_of_mem hz_prev_sm
        (fun ω ↦ ((hseq.2.1 (t - 1) htp).2.2 ω).2) hD_cont
    have hB : StronglyMeasurable[ℱ (t + 1)] (asmdIncrement f ψ G L η y z xStar t) := by
      rw [asmdIncrement_def]
      exact (((((hfy.sub stronglyMeasurable_const).const_mul _).sub
        ((hfy_prev.sub stronglyMeasurable_const).const_mul _)).sub
        stronglyMeasurable_const).add hDz).sub hDz_prev
    rw [asmdWeightedIncrement_def]
    exact (hB.const_mul (w t)).sub (hDz_prev.const_mul _)
  have hstep : ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun ω ↦ Real.exp (asmdWeightedIncrement f ψ G L σ η w y z xStar t ω)) P ∧
        P[fun ω ↦ Real.exp (asmdWeightedIncrement f ψ G L σ η w y z xStar t ω) | ℱ t] ≤ᵐ[P]
          fun _ ↦ Real.exp (3 * σ ^ 2 * (w t * η t ^ 2 / (1 - L * asmdAlpha t * η t))) := by
    intro t ht
    have ht_ge : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have ht_le : t ≤ T := (Finset.mem_Icc.mp ht).2
    have ht0 : t ∈ Finset.Icc 0 T := Finset.mem_Icc.mpr ⟨Nat.zero_le t, ht_le⟩
    have htp : t - 1 ∈ Finset.Icc 0 T := Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
    have hidx : t - 1 + 1 = t := Nat.sub_add_cancel ht_ge
    have hz_prev_sm : StronglyMeasurable[ℱ t] (z (t - 1)) := by
      have h1 := (hseq.2.1 (t - 1) htp).2.1
      rwa [hidx] at h1
    have hσ : 0 < σ := (hξ_sg t ht).pos
    let a : Ω → E := fun ω ↦ (w t * η t) • (xStar - z (t - 1) ω)
    let b : ℝ := Real.sqrt (w t * η t ^ 2 / (1 - L * asmdAlpha t * η t))
    let v_fn : Ω → ℝ :=
      fun ω ↦ (6 * σ ^ 2 * w t ^ 2 * η t ^ 2) * bregmanDivergence ψ xStar (z (t - 1) ω)
    have ha_sm : StronglyMeasurable[ℱ t] a :=
      (stronglyMeasurable_const.sub hz_prev_sm).const_smul (w t * η t)
    have hv_sm : StronglyMeasurable[ℱ t] v_fn :=
      (ContinuousOn.comp_stronglyMeasurable_of_mem hz_prev_sm
        (fun ω ↦ ((hseq.2.1 (t - 1) htp).2.2 ω).2) hD_cont).const_mul _
    have hb_arg_nn : 0 ≤ w t * η t ^ 2 / (1 - L * asmdAlpha t * η t) :=
      div_nonneg (mul_nonneg (hw t ht) (sq_nonneg _)) (hdenom t ht).le
    have hb0 : 0 ≤ b := Real.sqrt_nonneg _
    have hb_sq : b ^ 2 = w t * η t ^ 2 / (1 - L * asmdAlpha t * η t) := Real.sq_sqrt hb_arg_nn
    have hb1 : b ≤ 1 / (2 * σ) := by
      have hsq_le : b ^ 2 ≤ (1 / (2 * σ)) ^ 2 := by
        rw [hb_sq]; convert hwη t ht using 1; ring
      nlinarith [hb0, show (0 : ℝ) < 1 / (2 * σ) by positivity]
    have hc₀ : ∀ᵐ ω ∂P,
        3 * (‖a ω‖ ^ 2 + b ^ 2) * σ ^ 2 - v_fn ω ≤
          3 * σ ^ 2 * (w t * η t ^ 2 / (1 - L * asmdAlpha t * η t)) := by
      refine ae_of_all P fun ω ↦ ?_
      have hquad := Optimization.bregmanDivergence_ge_half_mul_norm_sq hψ hxStar
        ((hseq.2.1 (t - 1) htp).2.2 ω).2 (hψ_diff _ ((hseq.2.1 (t - 1) htp).2.2 ω).2)
      have hquad_mul := mul_le_mul_of_nonneg_left hquad
        (show (0 : ℝ) ≤ 6 * σ ^ 2 * w t ^ 2 * η t ^ 2 by positivity)
      have hanorm : ‖a ω‖ ^ 2 = (w t * η t) ^ 2 * ‖xStar - z (t - 1) ω‖ ^ 2 := by
        dsimp [a]
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hw t ht) (hη t ht).le), mul_pow]
      dsimp [v_fn]
      rw [hanorm, hb_sq]
      linarith [show 3 * ((w t * η t) ^ 2 * ‖xStar - z (t - 1) ω‖ ^ 2 +
            w t * η t ^ 2 / (1 - L * asmdAlpha t * η t)) * σ ^ 2 -
          6 * σ ^ 2 * w t ^ 2 * η t ^ 2 * (1 / 2 * ‖xStar - z (t - 1) ω‖ ^ 2) =
          3 * σ ^ 2 * (w t * η t ^ 2 / (1 - L * asmdAlpha t * η t)) by ring]
    have hZ_le : asmdWeightedIncrement f ψ G L σ η w y z xStar t ≤ᵐ[P]
        fun ω ↦ (hn t ω - gradf (x t ω)) (a ω) + b ^ 2 * ‖hn t ω - gradf (x t ω)‖ ^ 2 - v_fn ω := by
      refine ae_of_all P fun ω ↦ ?_
      have hstep_ω := (hseq.2.2 t ht).2 ω
      have hbas := asmd_basic_analysis hf hgradf hsmooth hψ hψ_diff
        ((hseq.2.1 (t - 1) htp).2.2 ω).1 ((hseq.2.1 (t - 1) htp).2.2 ω).2
        ((hseq.2.1 t ht0).2.2 ω).2 hxStar (asmdAlpha_pos t) (asmdAlpha_le_one ht_ge)
        (hη t ht) (hdenom t ht) hstep_ω.1 hstep_ω.2.2 hstep_ω.2.1
      have hmul := mul_le_mul_of_nonneg_left hbas (hw t ht)
      simp only [asmdWeightedIncrement_apply, asmdIncrement_apply, a, v_fn, map_smul, smul_eq_mul]
      rw [hb_sq]
      have hring : w t * (η t ^ 2 / (1 - L * asmdAlpha t * η t) * ‖hn t ω - gradf (x t ω)‖ ^ 2) =
          w t * η t ^ 2 / (1 - L * asmdAlpha t * η t) * ‖hn t ω - gradf (x t ω)‖ ^ 2 := by ring
      linarith
    have hres := condExp_exp_dual_le (ℱ.le t) (hξm t ht) (hξ_mean t ht) (hξ_sg t ht) ha_sm hb0 hb1
      hv_sm hc₀ ((hZm t ht).mono (ℱ.le (t + 1))).aestronglyMeasurable hZ_le
    refine ⟨hres.1, ?_⟩
    filter_upwards [hres.2, hc₀] with ω hω1 hω2
    exact hω1.trans (Real.exp_le_exp.mpr hω2)
  exact ⟨hZm, fun t ht ↦ (hstep t ht).1, fun t ht ↦ (hstep t ht).2⟩

/-- Conditional MGF bound for Accelerated Stochastic Mirror Descent
(`thm:acc-md-concentration-subgaussian`). -/
theorem asmd_concentration_subgaussian (ℱ : Filtration ℕ m0) (T : ℕ) {𝒳 : Set E}
    {f ψ : E → ℝ} {gradf : E → StrongDual ℝ E} {G L σ : ℝ} {η w : ℕ → ℝ}
    {x y z : ℕ → Ω → E} {hn : ℕ → Ω → StrongDual ℝ E} {xStar : E}
    (hf : ConvexOn ℝ 𝒳 f) (hgradf : ∀ u ∈ 𝒳, HasFDerivWithinAt f (gradf u) 𝒳 u)
    (hsmooth : ∀ u ∈ 𝒳, ∀ v ∈ 𝒳,
      f v ≤ f u + gradf u (v - u) + G * ‖v - u‖ + (L / 2) * ‖v - u‖ ^ 2)
    (hψ : StrongConvexOn 𝒳 1 ψ) (hψ_diff : ∀ u ∈ 𝒳, DifferentiableAt ℝ ψ u)
    (hψ_fderiv_cont : ContinuousOn (fderiv ℝ ψ) 𝒳)
    (hxStar : xStar ∈ 𝒳)
    (hasmd : IsASMDSequence ℱ T 𝒳 ψ η x y z hn)
    (hξm : ∀ t ∈ Finset.Icc 1 T, AEStronglyMeasurable (fun ω ↦ hn t ω - gradf (x t ω)) P)
    (hξ_mean : ∀ t ∈ Finset.Icc 1 T, P[fun ω ↦ hn t ω - gradf (x t ω) | ℱ t] =ᵐ[P] 0)
    (hξ_sg : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussian (fun ω ↦ ‖hn t ω - gradf (x t ω)‖) σ (ℱ t) P)
    (hη : ∀ t ∈ Finset.Icc 1 T, 0 < η t)
    (hdenom : ∀ t ∈ Finset.Icc 1 T, 0 < 1 - L * asmdAlpha t * η t)
    (hw : ∀ t ∈ Finset.Icc 1 T, 0 ≤ w t)
    (hwη : ∀ t ∈ Finset.Icc 1 T,
      w t * η t ^ 2 / (1 - L * asmdAlpha t * η t) ≤ 1 / (4 * σ ^ 2)) :
    ∀ t ∈ Finset.Icc 1 (T + 1),
      Integrable (fun ω ↦ Real.exp (∑ i ∈ Finset.Icc t T,
        asmdWeightedIncrement f ψ G L σ η w y z xStar i ω)) P ∧
      P[fun ω ↦ Real.exp (∑ i ∈ Finset.Icc t T,
          asmdWeightedIncrement f ψ G L σ η w y z xStar i ω) | ℱ t] ≤ᵐ[P]
        fun _ ↦ Real.exp (3 * σ ^ 2 *
          ∑ i ∈ Finset.Icc t T, w i * (η i ^ 2 / (1 - L * asmdAlpha i * η i))) := by
  obtain ⟨hZm, hZint, hZcond⟩ := asmd_step_mgf_props ℱ T hf hgradf hsmooth hψ hψ_diff
    hψ_fderiv_cont hxStar hasmd hξm hξ_mean hξ_sg hη hdenom hw hwη
  intro t ht
  have hmain := condExp_exp_sum_Icc_le ℱ T (asmdWeightedIncrement f ψ G L σ η w y z xStar)
    (fun i ↦ 3 * σ ^ 2 * (w i * η i ^ 2 / (1 - L * asmdAlpha i * η i))) hZm hZint hZcond t ht
  have hsum : ∑ i ∈ Finset.Icc t T, 3 * σ ^ 2 * (w i * η i ^ 2 / (1 - L * asmdAlpha i * η i)) =
      3 * σ ^ 2 * ∑ i ∈ Finset.Icc t T, w i * (η i ^ 2 / (1 - L * asmdAlpha i * η i)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  simpa only [hsum] using hmain

/-- General weighted high-probability convergence bound for Accelerated Stochastic Mirror Descent
(`cor:acc-md-convergence`, including the recurrence condition `w t + 6 σ^2 η_t^2 w_t^2 ≤ w_{t-1}`
from `appendix.tex:438`). -/
theorem asmd_convergence_of_weights (ℱ : Filtration ℕ m0) (T : ℕ) {𝒳 : Set E}
    {f ψ : E → ℝ} {gradf : E → StrongDual ℝ E} {G L σ δ : ℝ} {η w : ℕ → ℝ}
    {x y z : ℕ → Ω → E} {hn : ℕ → Ω → StrongDual ℝ E} {xStar : E}
    (hf : ConvexOn ℝ 𝒳 f) (hgradf : ∀ u ∈ 𝒳, HasFDerivWithinAt f (gradf u) 𝒳 u)
    (hsmooth : ∀ u ∈ 𝒳, ∀ v ∈ 𝒳,
      f v ≤ f u + gradf u (v - u) + G * ‖v - u‖ + (L / 2) * ‖v - u‖ ^ 2)
    (hψ : StrongConvexOn 𝒳 1 ψ) (hψ_diff : ∀ u ∈ 𝒳, DifferentiableAt ℝ ψ u)
    (hψ_fderiv_cont : ContinuousOn (fderiv ℝ ψ) 𝒳)
    (hxStar : xStar ∈ 𝒳)
    (hasmd : IsASMDSequence ℱ T 𝒳 ψ η x y z hn)
    (hξm : ∀ t ∈ Finset.Icc 1 T, AEStronglyMeasurable (fun ω ↦ hn t ω - gradf (x t ω)) P)
    (hξ_mean : ∀ t ∈ Finset.Icc 1 T, P[fun ω ↦ hn t ω - gradf (x t ω) | ℱ t] =ᵐ[P] 0)
    (hξ_sg : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussian (fun ω ↦ ‖hn t ω - gradf (x t ω)‖) σ (ℱ t) P)
    (hη : ∀ t ∈ Finset.Icc 1 T, 0 < η t)
    (hdenom : ∀ t ∈ Finset.Icc 1 T, 0 < 1 - L * asmdAlpha t * η t)
    (hw : ∀ t ∈ Finset.Icc 1 T, 0 ≤ w t)
    (hwη : ∀ t ∈ Finset.Icc 1 T,
      w t * η t ^ 2 / (1 - L * asmdAlpha t * η t) ≤ 1 / (4 * σ ^ 2))
    (hw_rec : ∀ t ∈ Finset.Icc 1 T, w t + 6 * σ ^ 2 * η t ^ 2 * w t ^ 2 ≤ w (t - 1))
    (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω |
      ∑ t ∈ Finset.Icc 1 T, w t *
          ((η t / asmdAlpha t) * (f (y t ω) - f xStar) -
            (η t * (1 - asmdAlpha t) / asmdAlpha t) * (f (y (t - 1) ω) - f xStar)) +
          w T * bregmanDivergence ψ xStar (z T ω) ≤
        w 0 * bregmanDivergence ψ xStar (z 0 ω) +
          (G ^ 2 + 3 * σ ^ 2) *
            ∑ t ∈ Finset.Icc 1 T, w t * (η t ^ 2 / (1 - L * asmdAlpha t * η t)) +
          Real.log (1 / δ)} := by
  obtain ⟨hZm, hZint, hZcond⟩ := asmd_step_mgf_props ℱ T hf hgradf hsmooth hψ hψ_diff
    hψ_fderiv_cont hxStar hasmd hξm hξ_mean hξ_sg hη hdenom hw hwη
  have hprob := measureReal_sum_Icc_le_prob ℱ T (asmdWeightedIncrement f ψ G L σ η w y z xStar)
    (fun i ↦ 3 * σ ^ 2 * (w i * η i ^ 2 / (1 - L * asmdAlpha i * η i))) hZm hZint hZcond hδ
  refine hprob.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hseq := isASMDSequence_iff.mp hasmd
  have htele : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N,
      (w t * bregmanDivergence ψ xStar (z t ω) -
        w (t - 1) * bregmanDivergence ψ xStar (z (t - 1) ω)) =
      w N * bregmanDivergence ψ xStar (z N ω) -
        w 0 * bregmanDivergence ψ xStar (z 0 ω) := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      simp only [Nat.add_sub_cancel]
      ring
  have hS1_ge :
      ∑ t ∈ Finset.Icc 1 T, w t *
          ((η t / asmdAlpha t) * (f (y t ω) - f xStar) -
            (η t * (1 - asmdAlpha t) / asmdAlpha t) * (f (y (t - 1) ω) - f xStar)) -
        G ^ 2 * ∑ t ∈ Finset.Icc 1 T, w t * (η t ^ 2 / (1 - L * asmdAlpha t * η t)) +
        (w T * bregmanDivergence ψ xStar (z T ω) -
          w 0 * bregmanDivergence ψ xStar (z 0 ω)) ≤
      ∑ t ∈ Finset.Icc 1 T, asmdWeightedIncrement f ψ G L σ η w y z xStar t ω := by
    have hterm : ∀ t ∈ Finset.Icc 1 T,
        w t * ((η t / asmdAlpha t) * (f (y t ω) - f xStar) -
            (η t * (1 - asmdAlpha t) / asmdAlpha t) * (f (y (t - 1) ω) - f xStar)) -
          G ^ 2 * (w t * (η t ^ 2 / (1 - L * asmdAlpha t * η t))) +
          (w t * bregmanDivergence ψ xStar (z t ω) -
            w (t - 1) * bregmanDivergence ψ xStar (z (t - 1) ω)) ≤
        asmdWeightedIncrement f ψ G L σ η w y z xStar t ω := fun t ht ↦ by
      have htp : t - 1 ∈ Finset.Icc 0 T :=
        Finset.mem_Icc.mpr ⟨Nat.zero_le _, by have := (Finset.mem_Icc.mp ht).2; omega⟩
      have hD_nn : 0 ≤ bregmanDivergence ψ xStar (z (t - 1) ω) := by
        have hq := Optimization.bregmanDivergence_ge_half_mul_norm_sq hψ hxStar
          ((hseq.2.1 (t - 1) htp).2.2 ω).2 (hψ_diff _ ((hseq.2.1 (t - 1) htp).2.2 ω).2)
        exact le_trans (by positivity) hq
      have hrec := hw_rec t ht
      simp only [asmdWeightedIncrement_apply, asmdIncrement_apply]
      nlinarith
    have hsum_le := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, htele T] at hsum_le
    exact hsum_le
  have hcsum : ∑ i ∈ Finset.Icc 1 T,
      3 * σ ^ 2 * (w i * η i ^ 2 / (1 - L * asmdAlpha i * η i)) =
      3 * σ ^ 2 * ∑ i ∈ Finset.Icc 1 T, w i * (η i ^ 2 / (1 - L * asmdAlpha i * η i)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Telescoping lower bound for the weighted accelerated function-gap sum when
`w_t * η_t * (1 - α_t) / α_t ≤ w_{t-1} * η_{t-1} / α_{t-1}` for all `2 ≤ t ≤ T`. -/
theorem asmd_telescope_func_gap {T : ℕ} (hT : 1 ≤ T) {w η g : ℕ → ℝ}
    (hg : ∀ t ∈ Finset.Icc 1 T, 0 ≤ g t)
    (hmono : ∀ t ∈ Finset.Icc 2 T,
      w t * (η t * (1 - asmdAlpha t) / asmdAlpha t) ≤
        w (t - 1) * (η (t - 1) / asmdAlpha (t - 1))) :
    w T * (η T / asmdAlpha T) * g T ≤
      ∑ t ∈ Finset.Icc 1 T, w t *
        ((η t / asmdAlpha t) * g t - (η t * (1 - asmdAlpha t) / asmdAlpha t) * g (t - 1)) := by
  have hind : ∀ N : ℕ, 1 ≤ N → N ≤ T →
      w N * (η N / asmdAlpha N) * g N ≤
        ∑ t ∈ Finset.Icc 1 N, w t *
          ((η t / asmdAlpha t) * g t - (η t * (1 - asmdAlpha t) / asmdAlpha t) * g (t - 1)) := by
    intro N hN1 hNT
    induction N with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, asmdAlpha_one, sub_self,
          mul_zero, zero_div, zero_mul, sub_zero]
        linarith
      · have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hih := ih hn (Nat.le_of_succ_le hNT)
        have hmon := hmono (n + 1) (Finset.mem_Icc.mpr ⟨by omega, hNT⟩)
        have hgn : 0 ≤ g n := hg n (Finset.mem_Icc.mpr ⟨hn, Nat.le_of_succ_le hNT⟩)
        simp only [Nat.add_sub_cancel] at hmon ⊢
        have hmul := mul_le_mul_of_nonneg_right hmon hgn
        linarith
  exact hind T hT le_rfl

/-- Shared backward-weight reduction for Accelerated Stochastic Mirror Descent: given step sizes
`ηs` with `0 < ηs t`, `1 / 2 ≤ 1 - L * α_t * ηs t`, and telescoping ratios
`ηs t * (1 - α_t) / α_t ≤ ηs (t - 1) / α_{t-1}`, the backward weight sequence yields the combined
high-probability bound in terms of `∑_{t=1}^T ηs t ^ 2`. -/
theorem asmd_backward_weight_bound (ℱ : Filtration ℕ m0) {T : ℕ} (hT : 1 ≤ T)
    {𝒳 : Set E} {f ψ : E → ℝ} {gradf : E → StrongDual ℝ E} {G L σ δ : ℝ} {ηs : ℕ → ℝ}
    {x y z : ℕ → Ω → E} {hn : ℕ → Ω → StrongDual ℝ E} {xStar : E}
    (hf : ConvexOn ℝ 𝒳 f) (hgradf : ∀ u ∈ 𝒳, HasFDerivWithinAt f (gradf u) 𝒳 u)
    (hsmooth : ∀ u ∈ 𝒳, ∀ v ∈ 𝒳,
      f v ≤ f u + gradf u (v - u) + G * ‖v - u‖ + (L / 2) * ‖v - u‖ ^ 2)
    (hψ : StrongConvexOn 𝒳 1 ψ) (hψ_diff : ∀ u ∈ 𝒳, DifferentiableAt ℝ ψ u)
    (hψ_fderiv_cont : ContinuousOn (fderiv ℝ ψ) 𝒳)
    (hxStar : xStar ∈ 𝒳) (hmin : ∀ u ∈ 𝒳, f xStar ≤ f u)
    (hδ : 0 < δ) (hηs_pos : ∀ t ∈ Finset.Icc 1 T, 0 < ηs t)
    (hdenom_half : ∀ t ∈ Finset.Icc 1 T, (1 : ℝ) / 2 ≤ 1 - L * asmdAlpha t * ηs t)
    (hratio : ∀ t ∈ Finset.Icc 2 T,
      ηs t * (1 - asmdAlpha t) / asmdAlpha t ≤ ηs (t - 1) / asmdAlpha (t - 1))
    (hasmd : IsASMDSequence ℱ T 𝒳 ψ ηs x y z hn)
    (hξm : ∀ t ∈ Finset.Icc 1 T, AEStronglyMeasurable (fun ω ↦ hn t ω - gradf (x t ω)) P)
    (hξ_mean : ∀ t ∈ Finset.Icc 1 T, P[fun ω ↦ hn t ω - gradf (x t ω) | ℱ t] =ᵐ[P] 0)
    (hξ_sg : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussian (fun ω ↦ ‖hn t ω - gradf (x t ω)‖) σ (ℱ t) P) :
    1 - δ ≤ P.real {ω |
      (ηs T * ((T : ℝ) + 1) / 2) * (f (y T ω) - f xStar) +
          bregmanDivergence ψ xStar (z T ω) ≤
        2 * bregmanDivergence ψ xStar (z 0 ω) +
          12 * (G ^ 2 + (1 + Real.log (1 / δ)) * σ ^ 2) * ∑ t ∈ Finset.Icc 1 T, ηs t ^ 2} := by
  have hσ : 0 < σ := (hξ_sg 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩)).pos
  let a : ℕ → ℝ := fun t ↦ 6 * σ ^ 2 * ηs t ^ 2
  have ha_nn : ∀ i ∈ Finset.Icc 1 T, 0 ≤ a i := fun _ _ ↦ by positivity
  set C : ℝ := ∑ i ∈ Finset.Icc 1 T, a i
  have hC_eq : C = 6 * σ ^ 2 * ∑ t ∈ Finset.Icc 1 T, ηs t ^ 2 := by
    rw [Finset.mul_sum]
  have hC_pos : 0 < C := Finset.sum_pos
    (fun i hi ↦ by dsimp [a]; exact mul_pos (by positivity) (sq_pos_of_pos (hηs_pos i hi)))
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
  let w := backwardWeightSeq a T (1 / (2 * C))
  obtain ⟨hw_lo, hw_hi, hw_anti⟩ := backwardWeightSeq_bounds ha_nn hC_pos
  have hw_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ w t := fun t ht ↦
    le_trans (by positivity : (0 : ℝ) ≤ 1 / (2 * C)) (hw_lo t (Finset.mem_Icc.mp ht).2)
  have hw_le_invC : ∀ t ≤ T, w t ≤ 1 / C := fun t ht ↦ by
    refine (hw_hi t ht).trans (one_div_le_one_div_of_le hC_pos ?_)
    have hsnn : 0 ≤ ∑ i ∈ Finset.Icc 1 t, a i :=
      Finset.sum_nonneg fun i hi ↦ ha_nn i (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hi).1, le_trans (Finset.mem_Icc.mp hi).2 ht⟩)
    linarith
  have hdenom : ∀ t ∈ Finset.Icc 1 T, 0 < 1 - L * asmdAlpha t * ηs t := fun t ht ↦
    lt_of_lt_of_le (by norm_num) (hdenom_half t ht)
  have hwη : ∀ t ∈ Finset.Icc 1 T,
      w t * ηs t ^ 2 / (1 - L * asmdAlpha t * ηs t) ≤ 1 / (4 * σ ^ 2) := fun t ht ↦ by
    have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
    have hηt_pos : 0 < ηs t := hηs_pos t ht
    have h1 : w t * ηs t ^ 2 / (1 - L * asmdAlpha t * ηs t) ≤ 2 * (w t * ηs t ^ 2) := by
      rw [div_le_iff₀ (hdenom t ht)]
      nlinarith [hdenom_half t ht, mul_nonneg (hw_nn t ht) (sq_nonneg (ηs t))]
    have ha_le_C : a t ≤ C := Finset.single_le_sum ha_nn ht
    have ha_le_sum : a t ≤ ∑ i ∈ Finset.Icc 1 t, a i :=
      Finset.single_le_sum (fun i hi ↦ ha_nn i (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hi).1, le_trans (Finset.mem_Icc.mp hi).2 htT⟩))
        (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, le_rfl⟩)
    have hw_bound : w t ≤ 1 / (12 * σ ^ 2 * ηs t ^ 2) := by
      refine (hw_hi t htT).trans (one_div_le_one_div_of_le (by positivity) ?_)
      dsimp [a] at ha_le_C ha_le_sum; linarith
    calc
      w t * ηs t ^ 2 / (1 - L * asmdAlpha t * ηs t) ≤ 2 * (w t * ηs t ^ 2) := h1
      _ ≤ 2 * (1 / (12 * σ ^ 2 * ηs t ^ 2) * ηs t ^ 2) := by gcongr
      _ = 1 / (6 * σ ^ 2) := by field_simp [hηt_pos.ne', hσ.ne']; ring
      _ ≤ 1 / (4 * σ ^ 2) := one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg σ])
  have hw_rec : ∀ t ∈ Finset.Icc 1 T, w t + 6 * σ ^ 2 * ηs t ^ 2 * w t ^ 2 ≤ w (t - 1) :=
    fun t ht ↦ by
      rw [Finset.mem_Icc] at ht
      exact le_of_eq (backwardWeightSeq_pred a (1 / (2 * C)) ht.1 ht.2).symm
  have hprob := asmd_convergence_of_weights ℱ T hf hgradf hsmooth hψ hψ_diff hψ_fderiv_cont hxStar
    hasmd hξm hξ_mean hξ_sg hηs_pos hdenom hw_nn hwη hw_rec hδ
  have hseq := isASMDSequence_iff.mp hasmd
  refine hprob.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have htele_f := asmd_telescope_func_gap hT (w := w) (η := ηs) (g := fun t ↦ f (y t ω) - f xStar)
    (fun t ht ↦ sub_nonneg.mpr (hmin _ ((hseq.2.1 t (Finset.mem_Icc.mpr
      ⟨Nat.zero_le t, (Finset.mem_Icc.mp ht).2⟩)).2.2 ω).1))
    (fun t ht ↦ by
      have ht_mem : t ∈ Finset.Icc 1 T :=
        Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp ht).1; omega, (Finset.mem_Icc.mp ht).2⟩
      have hratio_nn : 0 ≤ ηs t * (1 - asmdAlpha t) / asmdAlpha t := div_nonneg
        (mul_nonneg (hηs_pos t ht_mem).le (sub_nonneg.mpr (asmdAlpha_le_one
          (Finset.mem_Icc.mp ht_mem).1))) (asmdAlpha_pos t).le
      exact mul_le_mul (hw_anti t ht_mem) (hratio t ht) hratio_nn
        (le_trans (by positivity) (hw_lo (t - 1) (by have := (Finset.mem_Icc.mp ht).2; omega))))
  have hsum_err : ∑ t ∈ Finset.Icc 1 T, w t * (ηs t ^ 2 / (1 - L * asmdAlpha t * ηs t)) ≤
      (1 / C) * (2 * ∑ t ∈ Finset.Icc 1 T, ηs t ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have hdiv : ηs t ^ 2 / (1 - L * asmdAlpha t * ηs t) ≤ 2 * ηs t ^ 2 := by
      rw [div_le_iff₀ (hdenom t ht)]; nlinarith [hdenom_half t ht, sq_nonneg (ηs t)]
    have h1 := mul_le_mul (hw_le_invC t (Finset.mem_Icc.mp ht).2) hdiv
      (div_nonneg (sq_nonneg _) (hdenom t ht).le) (by positivity)
    linarith [show 1 / C * (2 * ηs t ^ 2) = 1 / C * 2 * ηs t ^ 2 by ring]
  have hD0_nn : 0 ≤ bregmanDivergence ψ xStar (z 0 ω) := le_trans (by positivity)
    (Optimization.bregmanDivergence_ge_half_mul_norm_sq hψ hxStar
      ((hseq.2.1 0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le T⟩)).2.2 ω).2
      (hψ_diff _ ((hseq.2.1 0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le T⟩)).2.2 ω).2))
  have hw0_le : w 0 * bregmanDivergence ψ xStar (z 0 ω) ≤
      (1 / C) * bregmanDivergence ψ xStar (z 0 ω) :=
    mul_le_mul_of_nonneg_right (hw_le_invC 0 (Nat.zero_le T)) hD0_nn
  have hwT_eq : w T = 1 / (2 * C) := backwardWeightSeq_top a T (1 / (2 * C))
  have hcomb_div :
      (1 / (2 * C)) * ((ηs T / asmdAlpha T) * (f (y T ω) - f xStar) +
          bregmanDivergence ψ xStar (z T ω)) ≤
      (1 / C) * bregmanDivergence ψ xStar (z 0 ω) +
        (G ^ 2 + 3 * σ ^ 2) * ((1 / C) * (2 * ∑ t ∈ Finset.Icc 1 T, ηs t ^ 2)) +
        Real.log (1 / δ) := by
    have hmul_sum := mul_le_mul_of_nonneg_left hsum_err
      (show (0 : ℝ) ≤ G ^ 2 + 3 * σ ^ 2 by positivity)
    rw [hwT_eq] at hω htele_f
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb_div (show (0 : ℝ) ≤ 2 * C by positivity)
  have hCne : C ≠ 0 := hC_pos.ne'
  have hcoef_eq : ηs T / asmdAlpha T = ηs T * ((T : ℝ) + 1) / 2 := by
    calc
      ηs T / asmdAlpha T = ηs T * (1 / asmdAlpha T) := by ring
      _ = ηs T * (((T : ℝ) + 1) / 2) := by rw [inv_asmdAlpha]
      _ = ηs T * ((T : ℝ) + 1) / 2 := by ring
  have hlhs : 2 * C * ((1 / (2 * C)) * ((ηs T / asmdAlpha T) * (f (y T ω) - f xStar) +
      bregmanDivergence ψ xStar (z T ω))) =
      (ηs T * ((T : ℝ) + 1) / 2) * (f (y T ω) - f xStar) +
        bregmanDivergence ψ xStar (z T ω) := by
    rw [hcoef_eq]; field_simp [hCne]
  have hrhs : 2 * C * ((1 / C) * bregmanDivergence ψ xStar (z 0 ω) +
      (G ^ 2 + 3 * σ ^ 2) * ((1 / C) * (2 * ∑ t ∈ Finset.Icc 1 T, ηs t ^ 2)) +
      Real.log (1 / δ)) =
      2 * bregmanDivergence ψ xStar (z 0 ω) +
        4 * (G ^ 2 + 3 * σ ^ 2) * ∑ t ∈ Finset.Icc 1 T, ηs t ^ 2 + 2 * C * Real.log (1 / δ) := by
    field_simp [hCne]; ring
  rw [hlhs, hrhs, hC_eq] at hmul
  have hS_nn : 0 ≤ ∑ t ∈ Finset.Icc 1 T, ηs t ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hfactor : 4 * (G ^ 2 + 3 * σ ^ 2) + 12 * σ ^ 2 * Real.log (1 / δ) ≤
      12 * (G ^ 2 + (1 + Real.log (1 / δ)) * σ ^ 2) := by
    nlinarith [sq_nonneg G]
  have hmul_S := mul_le_mul_of_nonneg_right hfactor hS_nn
  linarith

end Concentration

end Papers.arxiv_2302_14843
