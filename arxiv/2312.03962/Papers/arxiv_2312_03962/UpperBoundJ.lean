module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter H. Baxendale, "Lyapunov exponents and
   shear-induced chaos for a Hopf bifurcation with additive noise", arXiv:2312.03962,
   https://arxiv.org/abs/2312.03962, DOI: https://doi.org/10.1007/s00440-024-01301-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03962.RadialBounds

import PaperLib.Probability.GaussianTail.SzarekWerner

/-!
# Dimensionless Stability Threshold `hopfJhat` and Upper-Bound Lyapunov Criterion

This module develops the dimensionless upper-bound stability function
`Papers.«arxiv-2312.03962».hopfJ` and shear
threshold `Papers.«arxiv-2312.03962».hopfJhat` , its strict decrease and exact asymptotics as
`z → ±∞` , and the
resulting Furstenberg–Khasminskii negativity criterion for the stochastic Hopf bifurcation normal
form studied by Baxendale (`arXiv:2312.03962`).

## Main declarations

* `Papers.«arxiv-2312.03962».hopfJ` , `Papers.«arxiv-2312.03962».hopfJhat` : dimensionless
  upper-bound function `J(z, β)` and
  threshold curve `Ĵ(z)` characterizing `J(z, β) ≤ 0 ↔ |β| ≤ Ĵ(z)`.
* `Papers.«arxiv-2312.03962».hopfJhat_pos` , `Papers.«arxiv-2312.03962».hopfJhat_zero` ,
  `Papers.«arxiv-2312.03962».continuous_hopfJhat` ,
  `Papers.«arxiv-2312.03962».strictAnti_hopfJhat` , `Papers.«arxiv-2312.03962».hopfJ_nonpos_iff` ,
  `Papers.«arxiv-2312.03962».hopfJ_neg_iff` ,
  `Papers.«arxiv-2312.03962».hopfJ_eq_zero_iff` , `Papers.«arxiv-2312.03962».hopfJ_pos_iff` :
  positivity, value `Ĵ(0) = √3` ,
  continuity, strict decrease on `ℝ`, and exact sign characterizations for `J(z, β)`.
* `Papers.«arxiv-2312.03962».tendsto_hopfJhat_div_two_mul_sq_atBot` ,
  `Papers.«arxiv-2312.03962».tendsto_hopfJhat_mul_sqrt_atTop` ,
  `Papers.«arxiv-2312.03962».tendsto_hopfJhat_atBot` ,
  `Papers.«arxiv-2312.03962».tendsto_hopfJhat_atTop` : exact asymptotic
  equivalences `Ĵ(z) ~ 2 z²` as `z → -∞` (via Gordon and Szarek–Werner Mills-ratio bounds) and
  `Ĵ(z) ~ 1 / √(√π z exp(z²))` as `z → +∞`.
* `Papers.«arxiv-2312.03962».radialUpperBound_eq_hopfJ` ,
  `Papers.«arxiv-2312.03962».integral_hopfQ_lt_hopfJ` ,
  `Papers.«arxiv-2312.03962».integral_hopfQ_neg_of_abs_le_mul_hopfJhat`,
  `Papers.«arxiv-2312.03962».integral_hopfQ_neg_of_le_mul_hopfJhat`,
  `Papers.«arxiv-2312.03962».exists_pos_forall_integral_hopfQ_neg` : dimensionless scaling identity
  for the radial
  stretching upper bound and strict negativity `∫ hopfQ dμtilde < 0` whenever
  `|b| ≤ a * hopfJhat (μ / √(2 a σ²))` for any open-positive probability measure `μtilde` with
  radial marginal `radialMeasure μ a σ`.

## Source correspondence

* Equations `\eqref{J}`, `\eqref{lam J}`, and `\eqref{Jhat}` ↔ `Papers.«arxiv-2312.03962».hopfJ`,
  `Papers.«arxiv-2312.03962».radialUpperBound_eq_hopfJ` ,
  `Papers.«arxiv-2312.03962».integral_hopfQ_lt_hopfJ` , `Papers.«arxiv-2312.03962».hopfJhat` .
* Lemma `\ref{lem Jhat}` (positivity, strict decrease, `Ĵ(0) = √3`, and asymptotics as `z → ±∞`) ↔
  `Papers.«arxiv-2312.03962».hopfJhat_pos` , `Papers.«arxiv-2312.03962».hopfJhat_zero` ,
  `Papers.«arxiv-2312.03962».strictAnti_hopfJhat` ,
  `Papers.«arxiv-2312.03962».hopfJ_nonpos_iff` ,
  `Papers.«arxiv-2312.03962».tendsto_hopfJhat_div_two_mul_sq_atBot` ,
  `Papers.«arxiv-2312.03962».tendsto_hopfJhat_mul_sqrt_atTop`.
* Proposition `\ref{prop Jhat}` (negative Lyapunov upper bound for `0 ≤ b ≤ a Ĵ(μ / √(2 a σ²))`
  and existence of positive threshold `b₀ > 0`) ↔
  `Papers.«arxiv-2312.03962».integral_hopfQ_neg_of_abs_le_mul_hopfJhat`,
  `Papers.«arxiv-2312.03962».integral_hopfQ_neg_of_le_mul_hopfJhat`,
  `Papers.«arxiv-2312.03962».exists_pos_forall_integral_hopfQ_neg`.

## Formalization notes

* None in the dimensionless threshold analysis covered by this module.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace Papers.arxiv_2312_03962

/-! ### Part 1: Dimensionless stability function `hopfJ` and threshold `hopfJhat` -/

/-- Dimensionless upper-bound stability function
`J(z, β) = z + (-2 + √(1 + β²)) * (z + (1 / √π) * (exp(-z²) / erfc(-z)))`. -/
def hopfJ (z β : ℝ) : ℝ :=
  z + (-2 + Real.sqrt (1 + β ^ 2)) *
    (z + (1 / Real.sqrt Real.pi) * (Real.exp (-z ^ 2) / TauCeti.Real.erfc (-z)))

/-- Definitional expansion of `hopfJ`. -/
theorem hopfJ_def (z β : ℝ) :
    hopfJ z β =
      z + (-2 + Real.sqrt (1 + β ^ 2)) *
        (z + (1 / Real.sqrt Real.pi) * (Real.exp (-z ^ 2) / TauCeti.Real.erfc (-z))) := rfl

/-- `hopfJ z β` is even in the dimensionless shear parameter `β`. -/
@[simp, grind =]
theorem hopfJ_neg_right (z β : ℝ) : hopfJ z (-β) = hopfJ z β := by simp [hopfJ_def]

/-- Dimensionless stability threshold function
`Ĵ(z) = √((1 / D(z)) * (1 / D(z) + 2))`, where `D(z) = 1 + √π z exp(z²) erfc(-z)`. -/
def hopfJhat (z : ℝ) : ℝ :=
  Real.sqrt
    ((1 / (1 + Real.sqrt Real.pi * z * Real.exp (z ^ 2) * TauCeti.Real.erfc (-z))) *
      (1 / (1 + Real.sqrt Real.pi * z * Real.exp (z ^ 2) * TauCeti.Real.erfc (-z)) + 2))

/-- Definitional expansion of `hopfJhat`. -/
theorem hopfJhat_def (z : ℝ) :
    hopfJhat z =
      Real.sqrt
        ((1 / (1 + Real.sqrt Real.pi * z * Real.exp (z ^ 2) * TauCeti.Real.erfc (-z))) *
          (1 / (1 + Real.sqrt Real.pi * z * Real.exp (z ^ 2) * TauCeti.Real.erfc (-z)) + 2)) := rfl

private lemma one_add_sqrt_pi_mul_exp_sq_mul_erfc_eq_one_sub_millsRatio (z : ℝ) :
    1 + Real.sqrt Real.pi * z * Real.exp (z ^ 2) * TauCeti.Real.erfc (-z) =
      1 - (-z * Real.sqrt 2) * ProbabilityTheory.millsRatio (-z * Real.sqrt 2) := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hq := ProbabilityTheory.gaussianQ_eq_erfc_div_two (-z * Real.sqrt 2)
  rw [mul_div_cancel_right₀ (-z) hs2] at hq
  have herfc : TauCeti.Real.erfc (-z) =
      2 * ProbabilityTheory.millsRatio (-z * Real.sqrt 2) *
        ProbabilityTheory.gaussianPDFReal 0 1 (-z * Real.sqrt 2) := by
    linarith [ProbabilityTheory.gaussianQ_eq_millsRatio_mul_gaussianPDFReal (-z * Real.sqrt 2)]
  have hφ : ProbabilityTheory.gaussianPDFReal 0 1 (-z * Real.sqrt 2) =
      (Real.sqrt 2 * Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, Real.sqrt_mul zero_le_two,
      show (-z * Real.sqrt 2) ^ 2 / 2 = z ^ 2 by
        rw [mul_pow, neg_sq, Real.sq_sqrt zero_le_two]; ring]
  have hexp : Real.exp (z ^ 2) * Real.exp (-z ^ 2) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : (2 : ℝ) * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
    field_simp [hs2]; exact (Real.sq_sqrt zero_le_two).symm
  rw [herfc, hφ]
  calc 1 + Real.sqrt Real.pi * z * Real.exp (z ^ 2) *
        (2 * ProbabilityTheory.millsRatio (-z * Real.sqrt 2) *
          ((Real.sqrt 2 * Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2)))
    _ = 1 + z * (2 * (Real.sqrt 2)⁻¹) * (Real.sqrt Real.pi * (Real.sqrt Real.pi)⁻¹) *
          (Real.exp (z ^ 2) * Real.exp (-z ^ 2)) *
          ProbabilityTheory.millsRatio (-z * Real.sqrt 2) := by rw [mul_inv]; ring
    _ = 1 - (-z * Real.sqrt 2) * ProbabilityTheory.millsRatio (-z * Real.sqrt 2) := by
        rw [h2, mul_inv_cancel₀ hspi, hexp]; ring

/-- Strict positivity of `1 + √π z exp(z²) erfc(-z)` for every `z : ℝ`. -/
theorem one_add_sqrt_pi_mul_exp_sq_mul_erfc_pos (z : ℝ) :
    0 < 1 + Real.sqrt Real.pi * z * Real.exp (z ^ 2) * TauCeti.Real.erfc (-z) := by
  rw [one_add_sqrt_pi_mul_exp_sq_mul_erfc_eq_one_sub_millsRatio]
  exact sub_pos.mpr (ProbabilityTheory.mul_millsRatio_lt_one (-z * Real.sqrt 2))

/-- Strict monotonicity of `z ↦ 1 + √π z exp(z²) erfc(-z)` on `ℝ`. -/
theorem strictMono_one_add_sqrt_pi_mul_exp_sq_mul_erfc :
    StrictMono (fun z : ℝ ↦
      1 + Real.sqrt Real.pi * z * Real.exp (z ^ 2) * TauCeti.Real.erfc (-z)) := by
  intro z₁ z₂ hz; dsimp only
  rw [one_add_sqrt_pi_mul_exp_sq_mul_erfc_eq_one_sub_millsRatio,
    one_add_sqrt_pi_mul_exp_sq_mul_erfc_eq_one_sub_millsRatio]
  exact sub_lt_sub_left (ProbabilityTheory.strictMono_mul_millsRatio
    (mul_lt_mul_of_pos_right (neg_lt_neg hz) (Real.sqrt_pos.mpr zero_lt_two))) 1

/-- Strict positivity of `z + (1 / √π) (exp(-z²) / erfc(-z))`. -/
theorem add_inv_sqrt_pi_mul_exp_div_erfc_pos (z : ℝ) :
    0 < z + (1 / Real.sqrt Real.pi) * (Real.exp (-z ^ 2) / TauCeti.Real.erfc (-z)) := by
  have hD := one_add_sqrt_pi_mul_exp_sq_mul_erfc_pos z
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have herfc : 0 < TauCeti.Real.erfc (-z) := TauCeti.Real.erfc_pos (-z)
  have hexp_inv : Real.exp (-z ^ 2) * Real.exp (z ^ 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hid : z + (1 / Real.sqrt Real.pi) * (Real.exp (-z ^ 2) / TauCeti.Real.erfc (-z)) =
      Real.exp (-z ^ 2) *
        (1 + Real.sqrt Real.pi * z * Real.exp (z ^ 2) * TauCeti.Real.erfc (-z)) /
        (Real.sqrt Real.pi * TauCeti.Real.erfc (-z)) := by
    rw [eq_div_iff (mul_ne_zero hspi.ne' herfc.ne')]
    have lhs_eq :
        (z + (1 / Real.sqrt Real.pi) * (Real.exp (-z ^ 2) / TauCeti.Real.erfc (-z))) *
          (Real.sqrt Real.pi * TauCeti.Real.erfc (-z)) =
        z * Real.sqrt Real.pi * TauCeti.Real.erfc (-z) + Real.exp (-z ^ 2) := by
      field_simp [hspi.ne', herfc.ne']
    rw [lhs_eq]; linear_combination -z * Real.sqrt Real.pi * TauCeti.Real.erfc (-z) * hexp_inv
  rw [hid]; positivity

/-- Strict positivity of `hopfJhat z` for every `z : ℝ`. -/
theorem hopfJhat_pos (z : ℝ) : 0 < hopfJhat z := by
  rw [hopfJhat_def]
  have hD := one_add_sqrt_pi_mul_exp_sq_mul_erfc_pos z
  exact Real.sqrt_pos.mpr (by positivity)

/-- Value at zero `hopfJhat 0 = √3`. -/
@[simp, grind =]
theorem hopfJhat_zero : hopfJhat 0 = Real.sqrt 3 := by
  rw [hopfJhat_def]
  norm_num

/-- Continuity of `hopfJhat` on `ℝ`. -/
@[fun_prop]
theorem continuous_hopfJhat : Continuous hopfJhat := by
  rw [funext hopfJhat_def]
  have hD_cont : Continuous (fun z : ℝ ↦
      1 + Real.sqrt Real.pi * z * Real.exp (z ^ 2) * TauCeti.Real.erfc (-z)) := by
    have herfc : Continuous (fun z : ℝ ↦ TauCeti.Real.erfc (-z)) :=
      TauCeti.Real.continuous_erfc.comp continuous_neg
    fun_prop
  have hinv : Continuous (fun z : ℝ ↦
      1 / (1 + Real.sqrt Real.pi * z * Real.exp (z ^ 2) * TauCeti.Real.erfc (-z))) :=
    continuous_const.div hD_cont fun z ↦ (one_add_sqrt_pi_mul_exp_sq_mul_erfc_pos z).ne'
  exact Real.continuous_sqrt.comp (hinv.mul (hinv.add continuous_const))

/-- Strict decrease of `hopfJhat` on `ℝ`. -/
theorem strictAnti_hopfJhat : StrictAnti hopfJhat := by
  intro z₁ z₂ hz; rw [hopfJhat_def, hopfJhat_def]
  set D₁ := 1 + Real.sqrt Real.pi * z₁ * Real.exp (z₁ ^ 2) * TauCeti.Real.erfc (-z₁)
  set D₂ := 1 + Real.sqrt Real.pi * z₂ * Real.exp (z₂ ^ 2) * TauCeti.Real.erfc (-z₂)
  have hD₁_pos : 0 < D₁ := one_add_sqrt_pi_mul_exp_sq_mul_erfc_pos z₁
  have hD₂_pos : 0 < D₂ := one_add_sqrt_pi_mul_exp_sq_mul_erfc_pos z₂
  have hu_lt :=
    one_div_lt_one_div_of_lt hD₁_pos (strictMono_one_add_sqrt_pi_mul_exp_sq_mul_erfc hz)
  have hu₂_pos : 0 < 1 / D₂ := one_div_pos.mpr hD₂_pos
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

private lemma hopfJ_eq_factor (z β : ℝ) :
    hopfJ z β =
      (z + (1 / Real.sqrt Real.pi) * (Real.exp (-z ^ 2) / TauCeti.Real.erfc (-z))) *
        (Real.sqrt (1 + β ^ 2) -
          (1 / (1 + Real.sqrt Real.pi * z * Real.exp (z ^ 2) * TauCeti.Real.erfc (-z)) + 1)) := by
  rw [hopfJ_def]
  have hD_pos := one_add_sqrt_pi_mul_exp_sq_mul_erfc_pos z
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have herfc : 0 < TauCeti.Real.erfc (-z) := TauCeti.Real.erfc_pos (-z)
  have hexp_inv : Real.exp (-z ^ 2) * Real.exp (z ^ 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hrel :
      (z + (1 / Real.sqrt Real.pi) * (Real.exp (-z ^ 2) / TauCeti.Real.erfc (-z))) *
        (1 / (1 + Real.sqrt Real.pi * z * Real.exp (z ^ 2) * TauCeti.Real.erfc (-z))) =
      (1 / Real.sqrt Real.pi) * (Real.exp (-z ^ 2) / TauCeti.Real.erfc (-z)) := by
    rw [mul_one_div, div_eq_iff hD_pos.ne']
    field_simp [hspi.ne', herfc.ne']
    linear_combination z * Real.sqrt Real.pi * TauCeti.Real.erfc (-z) * hexp_inv.symm
  linarith

private lemma sq_hopfJhat_add_one (z : ℝ) :
    hopfJhat z ^ 2 + 1 =
      (1 / (1 + Real.sqrt Real.pi * z * Real.exp (z ^ 2) * TauCeti.Real.erfc (-z)) + 1) ^ 2 := by
  rw [hopfJhat_def]
  have hu : 0 < 1 / (1 + Real.sqrt Real.pi * z * Real.exp (z ^ 2) * TauCeti.Real.erfc (-z)) :=
    one_div_pos.mpr (one_add_sqrt_pi_mul_exp_sq_mul_erfc_pos z)
  rw [Real.sq_sqrt (by positivity)]; ring

/-- Nonpositivity characterization `J(z, β) ≤ 0 ↔ |β| ≤ Ĵ(z)`. -/
theorem hopfJ_nonpos_iff (z β : ℝ) : hopfJ z β ≤ 0 ↔ |β| ≤ hopfJhat z := by
  rw [hopfJ_eq_factor]
  have hfac := add_inv_sqrt_pi_mul_exp_div_erfc_pos z
  set u := 1 / (1 + Real.sqrt Real.pi * z * Real.exp (z ^ 2) * TauCeti.Real.erfc (-z))
  have hu : 0 < u := one_div_pos.mpr (one_add_sqrt_pi_mul_exp_sq_mul_erfc_pos z)
  have hu1 : 0 ≤ u + 1 := by positivity
  have hJhat_nn : 0 ≤ hopfJhat z := (hopfJhat_pos z).le
  have hsq_eq : hopfJhat z ^ 2 + 1 = (u + 1) ^ 2 := sq_hopfJhat_add_one z
  rw [mul_nonpos_iff]
  simp only [hfac.le, true_and, not_le.mpr hfac, false_and, or_false, sub_nonpos,
    Real.sqrt_le_iff, hu1, ← hsq_eq]
  refine ⟨fun hle ↦ (abs_le_of_sq_le_sq' (by rw [sq_abs]; linarith) hJhat_nn).2, fun hle ↦ ?_⟩
  have hsq : β ^ 2 ≤ hopfJhat z ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg β) hle 2
  linarith

/-- Strict negativity characterization `J(z, β) < 0 ↔ |β| < Ĵ(z)`. -/
theorem hopfJ_neg_iff (z β : ℝ) : hopfJ z β < 0 ↔ |β| < hopfJhat z := by
  rw [hopfJ_eq_factor]
  have hfac := add_inv_sqrt_pi_mul_exp_div_erfc_pos z
  set u := 1 / (1 + Real.sqrt Real.pi * z * Real.exp (z ^ 2) * TauCeti.Real.erfc (-z))
  have hu : 0 < u := one_div_pos.mpr (one_add_sqrt_pi_mul_exp_sq_mul_erfc_pos z)
  have hsq_eq : hopfJhat z ^ 2 + 1 = (u + 1) ^ 2 := sq_hopfJhat_add_one z
  rw [mul_neg_iff]
  simp only [hfac, true_and, not_lt.mpr hfac.le, false_and, or_false, sub_neg]
  rw [Real.sqrt_lt' (by positivity), ← hsq_eq]
  refine ⟨fun hlt ↦ lt_of_pow_lt_pow_left₀ 2 (hopfJhat_pos z).le (by rw [sq_abs]; linarith),
    fun hlt ↦ ?_⟩
  have hsq : β ^ 2 < hopfJhat z ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ hlt (abs_nonneg β) (by norm_num : 2 ≠ 0)
  linarith

/-- Zero-locus characterization `J(z, β) = 0 ↔ |β| = Ĵ(z)`. -/
theorem hopfJ_eq_zero_iff (z β : ℝ) : hopfJ z β = 0 ↔ |β| = hopfJhat z := by
  have h1 := hopfJ_nonpos_iff z β
  have h2 := (hopfJ_neg_iff z β).not
  push Not at h2
  exact ⟨fun h ↦ le_antisymm (h1.mp h.le) (h2.mp h.ge),
    fun h ↦ le_antisymm (h1.mpr h.le) (h2.mpr h.ge)⟩

/-- Strict positivity characterization `0 < J(z, β) ↔ Ĵ(z) < |β|`. -/
theorem hopfJ_pos_iff (z β : ℝ) : 0 < hopfJ z β ↔ hopfJhat z < |β| := by
  rw [← not_le, hopfJ_nonpos_iff, not_le]

/-! ### Part 2: Asymptotics of `hopfJhat` as `z → ±∞` -/

/-- Asymptotic equivalence `hopfJhat z ~ 2 z²` as `z → -∞`. -/
theorem tendsto_hopfJhat_div_two_mul_sq_atBot :
    Tendsto (fun z : ℝ ↦ hopfJhat z / (2 * z ^ 2)) atBot (𝓝 1) := by
  let lo : ℝ → ℝ := fun z ↦ Real.sqrt ((1 + 1 / (2 * z ^ 2)) * (1 + 3 / (2 * z ^ 2)))
  let hi : ℝ → ℝ := fun z ↦ Real.sqrt ((1 + 3 / (2 * z ^ 2)) * (1 + 5 / (2 * z ^ 2)))
  have hsq_top : Tendsto (fun z : ℝ ↦ 2 * z ^ 2) atBot atTop := by
    have hp : Tendsto (fun z : ℝ ↦ z ^ 2) atBot atTop := by
      simpa only [Function.comp_def, neg_sq] using
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_neg_atBot_atTop : Tendsto (fun x : ℝ ↦ -x) atBot atTop))
    exact Tendsto.const_mul_atTop zero_lt_two hp
  have hinv0 : Tendsto (fun z : ℝ ↦ (2 * z ^ 2)⁻¹) atBot (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsq_top
  have hconst_div : ∀ c : ℝ, Tendsto (fun z : ℝ ↦ 1 + c / (2 * z ^ 2)) atBot (𝓝 1) := fun c ↦ by
    have hc : Tendsto (fun z : ℝ ↦ c / (2 * z ^ 2)) atBot (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using hinv0.const_mul c
    simpa using hc.const_add 1
  have hlo_tend : Tendsto lo atBot (𝓝 1) := by
    have hmul :
        Tendsto (fun z : ℝ ↦ (1 + 1 / (2 * z ^ 2)) * (1 + 3 / (2 * z ^ 2))) atBot (𝓝 1) := by
      simpa using (hconst_div 1).mul (hconst_div 3)
    simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp hmul
  have hhi_tend : Tendsto hi atBot (𝓝 1) := by
    have hmul :
        Tendsto (fun z : ℝ ↦ (1 + 3 / (2 * z ^ 2)) * (1 + 5 / (2 * z ^ 2))) atBot (𝓝 1) := by
      simpa using (hconst_div 3).mul (hconst_div 5)
    simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend hhi_tend ?_ ?_
  · filter_upwards [Iio_mem_atBot (0 : ℝ)] with z (hz : z < 0)
    set x := -z * Real.sqrt 2
    have hx_pos : 0 < x := mul_pos (neg_pos.mpr hz) (Real.sqrt_pos.mpr zero_lt_two)
    have hx_sq : x ^ 2 = 2 * z ^ 2 := by
      dsimp only [x]; rw [mul_pow, neg_sq, Real.sq_sqrt zero_le_two, mul_comm]
    have hD_pos := one_add_sqrt_pi_mul_exp_sq_mul_erfc_pos z
    have hD_lt : 1 + Real.sqrt Real.pi * z * Real.exp (z ^ 2) * TauCeti.Real.erfc (-z) <
        1 / (2 * z ^ 2 + 1) := by
      rw [one_add_sqrt_pi_mul_exp_sq_mul_erfc_eq_one_sub_millsRatio, ← hx_sq]
      have hgordon := mul_lt_mul_of_pos_left (ProbabilityTheory.div_add_one_lt_millsRatio x) hx_pos
      rw [← mul_div_assoc, ← sq] at hgordon
      have h1 : 1 - x ^ 2 / (x ^ 2 + 1) = 1 / (x ^ 2 + 1) := by
        field_simp [show x ^ 2 + 1 ≠ 0 by positivity]; ring
      linarith
    have hu_gt : 2 * z ^ 2 + 1 <
        1 / (1 + Real.sqrt Real.pi * z * Real.exp (z ^ 2) * TauCeti.Real.erfc (-z)) := by
      simpa using one_div_lt_one_div_of_lt hD_pos hD_lt
    have hz2_pos : 0 < 2 * z ^ 2 := hx_sq ▸ sq_pos_of_pos hx_pos
    set u := 1 / (1 + Real.sqrt Real.pi * z * Real.exp (z ^ 2) * TauCeti.Real.erfc (-z))
    have hdiv_eq : hopfJhat z / (2 * z ^ 2) = Real.sqrt (u * (u + 2) / (2 * z ^ 2) ^ 2) := by
      rw [hopfJhat_def]
      conv_lhs => rw [← Real.sqrt_sq hz2_pos.le]
      exact (Real.sqrt_div (by positivity) _).symm
    change lo z ≤ hopfJhat z / (2 * z ^ 2)
    rw [hdiv_eq]
    refine Real.sqrt_le_sqrt ?_
    have hprod_le : (2 * z ^ 2 + 1) * (2 * z ^ 2 + 3) ≤ u * (u + 2) := by nlinarith
    calc (1 + 1 / (2 * z ^ 2)) * (1 + 3 / (2 * z ^ 2))
      _ = (2 * z ^ 2 + 1) * (2 * z ^ 2 + 3) / (2 * z ^ 2) ^ 2 := by field_simp [hz.ne]
      _ ≤ u * (u + 2) / (2 * z ^ 2) ^ 2 := div_le_div_of_nonneg_right hprod_le (sq_nonneg _)
  · filter_upwards [Iio_mem_atBot (0 : ℝ)] with z (hz : z < 0)
    set x := -z * Real.sqrt 2
    have hx_pos : 0 < x := mul_pos (neg_pos.mpr hz) (Real.sqrt_pos.mpr zero_lt_two)
    have hx_sq : x ^ 2 = 2 * z ^ 2 := by
      dsimp only [x]; rw [mul_pow, neg_sq, Real.sq_sqrt zero_le_two, mul_comm]
    have hD_gt : 1 / (2 * z ^ 2 + 3) <
        1 + Real.sqrt Real.pi * z * Real.exp (z ^ 2) * TauCeti.Real.erfc (-z) := by
      rw [one_add_sqrt_pi_mul_exp_sq_mul_erfc_eq_one_sub_millsRatio, ← hx_sq]
      have hsw := mul_lt_mul_of_pos_left
        (ProbabilityTheory.millsRatio_lt_szarekWerner (by linarith : -1 < x)) hx_pos
      have hden_pos : 0 < 3 * x + Real.sqrt (x ^ 2 + 8) := by positivity
      have hrat_le : x * (4 / (3 * x + Real.sqrt (x ^ 2 + 8))) ≤ (x ^ 2 + 2) / (x ^ 2 + 3) := by
        rw [← mul_div_assoc, div_le_div_iff₀ hden_pos (by positivity)]
        suffices h : x ^ 3 + 6 * x ≤ (x ^ 2 + 2) * Real.sqrt (x ^ 2 + 8) by linarith
        have hsq_diff :
            ((x ^ 2 + 2) * Real.sqrt (x ^ 2 + 8)) ^ 2 - (x ^ 3 + 6 * x) ^ 2 = 32 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        nlinarith [show 0 ≤ (x ^ 2 + 2) * Real.sqrt (x ^ 2 + 8) by positivity]
      have h1 : 1 - (x ^ 2 + 2) / (x ^ 2 + 3) = 1 / (x ^ 2 + 3) := by
        field_simp [show x ^ 2 + 3 ≠ 0 by positivity]; ring
      linarith
    have hu_lt :
        1 / (1 + Real.sqrt Real.pi * z * Real.exp (z ^ 2) * TauCeti.Real.erfc (-z)) <
          2 * z ^ 2 + 3 := by
      simpa using one_div_lt_one_div_of_lt (by positivity : 0 < 1 / (2 * z ^ 2 + 3)) hD_gt
    have hz2_pos : 0 < 2 * z ^ 2 := hx_sq ▸ sq_pos_of_pos hx_pos
    set u := 1 / (1 + Real.sqrt Real.pi * z * Real.exp (z ^ 2) * TauCeti.Real.erfc (-z))
    have hu_pos : 0 < u := one_div_pos.mpr (one_add_sqrt_pi_mul_exp_sq_mul_erfc_pos z)
    have hdiv_eq : hopfJhat z / (2 * z ^ 2) = Real.sqrt (u * (u + 2) / (2 * z ^ 2) ^ 2) := by
      rw [hopfJhat_def]
      conv_lhs => rw [← Real.sqrt_sq hz2_pos.le]
      exact (Real.sqrt_div (by positivity) _).symm
    change hopfJhat z / (2 * z ^ 2) ≤ hi z
    rw [hdiv_eq]
    refine Real.sqrt_le_sqrt ?_
    have hprod_le : u * (u + 2) ≤ (2 * z ^ 2 + 3) * (2 * z ^ 2 + 5) := by nlinarith
    calc u * (u + 2) / (2 * z ^ 2) ^ 2
      _ ≤ (2 * z ^ 2 + 3) * (2 * z ^ 2 + 5) / (2 * z ^ 2) ^ 2 :=
          div_le_div_of_nonneg_right hprod_le (sq_nonneg _)
      _ = (1 + 3 / (2 * z ^ 2)) * (1 + 5 / (2 * z ^ 2)) := by field_simp [hz.ne]

/-- Asymptotic equivalence `hopfJhat z ~ 1 / √(√π z exp(z²))` as `z → +∞`. -/
theorem tendsto_hopfJhat_mul_sqrt_atTop :
    Tendsto (fun z : ℝ ↦ hopfJhat z * Real.sqrt (Real.sqrt Real.pi * z * Real.exp (z ^ 2)))
      atTop (𝓝 1) := by
  let S : ℝ → ℝ := fun z ↦ Real.sqrt Real.pi * z * Real.exp (z ^ 2)
  have hS_top : Tendsto S atTop atTop :=
    Tendsto.atTop_mul_atTop₀
      (Tendsto.const_mul_atTop (Real.sqrt_pos.mpr Real.pi_pos) tendsto_id)
      (Real.tendsto_exp_atTop.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
  have hS_inv : Tendsto (fun z : ℝ ↦ 1 / S z) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hS_top
  have herfc2 : Tendsto (fun z : ℝ ↦ TauCeti.Real.erfc (-z)) atTop (𝓝 2) :=
    TauCeti.Real.tendsto_erfc_atBot.comp tendsto_neg_atTop_atBot
  have hsum : Tendsto (fun z : ℝ ↦ 1 / S z + TauCeti.Real.erfc (-z)) atTop (𝓝 2) := by
    simpa using hS_inv.add herfc2
  have hratio :
      Tendsto (fun z : ℝ ↦ 1 / (1 / S z + TauCeti.Real.erfc (-z))) atTop (𝓝 (1 / 2)) :=
    tendsto_const_nhds.div hsum (by norm_num)
  have hD_top : Tendsto (fun z : ℝ ↦ 1 + S z * TauCeti.Real.erfc (-z)) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (Tendsto.atTop_mul_pos zero_lt_two hS_top herfc2)
  have hu0 : Tendsto (fun z : ℝ ↦ 1 / (1 + S z * TauCeti.Real.erfc (-z))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hD_top
  have hu2 : Tendsto (fun z : ℝ ↦ 1 / (1 + S z * TauCeti.Real.erfc (-z)) + 2) atTop (𝓝 2) := by
    simpa using hu0.add (tendsto_const_nhds (x := (2 : ℝ)))
  have hmul : Tendsto (fun z : ℝ ↦
      (1 / (1 / S z + TauCeti.Real.erfc (-z))) *
        (1 / (1 + S z * TauCeti.Real.erfc (-z)) + 2)) atTop (𝓝 1) := by
    simpa using hratio.mul hu2
  have hsqrt_tend : Tendsto (fun z : ℝ ↦ Real.sqrt
      ((1 / (1 / S z + TauCeti.Real.erfc (-z))) *
        (1 / (1 + S z * TauCeti.Real.erfc (-z)) + 2))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp hmul
  refine hsqrt_tend.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with z (hz : 0 < z)
  have hS_pos : 0 < S z := by dsimp only [S]; positivity
  have hD_pos := one_add_sqrt_pi_mul_exp_sq_mul_erfc_pos z
  rw [hopfJhat_def, ← Real.sqrt_mul (by positivity)]
  congr 1; dsimp only [S] at hS_pos hD_pos ⊢
  have h2_pos : 0 < 1 / (Real.sqrt Real.pi * z * Real.exp (z ^ 2)) + TauCeti.Real.erfc (-z) :=
    add_pos (one_div_pos.mpr hS_pos) (TauCeti.Real.erfc_pos (-z))
  field_simp [hS_pos.ne', hD_pos.ne', h2_pos.ne']

/-- Divergence `hopfJhat z → +∞` as `z → -∞`. -/
theorem tendsto_hopfJhat_atBot : Tendsto hopfJhat atBot atTop := by
  have hsq : Tendsto (fun z : ℝ ↦ 2 * z ^ 2) atBot atTop := by
    have hp : Tendsto (fun z : ℝ ↦ z ^ 2) atBot atTop := by
      simpa only [Function.comp_def, neg_sq] using
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_neg_atBot_atTop : Tendsto (fun x : ℝ ↦ -x) atBot atTop))
    exact Tendsto.const_mul_atTop zero_lt_two hp
  refine (Tendsto.atTop_mul_pos zero_lt_one hsq tendsto_hopfJhat_div_two_mul_sq_atBot).congr' ?_
  filter_upwards [Iio_mem_atBot (0 : ℝ)] with z (hz : z < 0)
  exact mul_div_cancel₀ (hopfJhat z) (mul_pos zero_lt_two (sq_pos_of_neg hz)).ne'

/-- Decay `hopfJhat z → 0` as `z → +∞`. -/
theorem tendsto_hopfJhat_atTop : Tendsto hopfJhat atTop (𝓝 0) := by
  have hS_top :
      Tendsto (fun z : ℝ ↦ Real.sqrt (Real.sqrt Real.pi * z * Real.exp (z ^ 2))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp <|
      Tendsto.atTop_mul_atTop₀
        (Tendsto.const_mul_atTop (Real.sqrt_pos.mpr Real.pi_pos) tendsto_id)
        (Real.tendsto_exp_atTop.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
  have hinv0 :
      Tendsto (fun z : ℝ ↦ (Real.sqrt (Real.sqrt Real.pi * z * Real.exp (z ^ 2)))⁻¹)
        atTop (𝓝 0) := by
    simpa only [Function.comp_def] using tendsto_inv_atTop_zero.comp hS_top
  have hprod :
      Tendsto (fun z : ℝ ↦
        (hopfJhat z * Real.sqrt (Real.sqrt Real.pi * z * Real.exp (z ^ 2))) *
          (Real.sqrt (Real.sqrt Real.pi * z * Real.exp (z ^ 2)))⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_hopfJhat_mul_sqrt_atTop.mul hinv0
  refine hprod.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with z (hz : 0 < z)
  exact mul_inv_cancel_right₀ (Real.sqrt_pos.mpr (by positivity)).ne' (hopfJhat z)

/-! ### Part 3: Negative Furstenberg–Khasminskii upper-bound criterion -/

/-- Exact dimensionless identity
`μ + (√(a² + b²) - 2a) ∫ r² dν_{(μ, a, σ)} = √(2 a σ²) J(μ / √(2 a σ²), b / a)`. -/
theorem radialUpperBound_eq_hopfJ (μ : ℝ) {a : ℝ} (b : ℝ) {σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    μ + (Real.sqrt (a ^ 2 + b ^ 2) - 2 * a) *
        (∫ r : Set.Ioi (0 : ℝ), r.1 ^ 2 ∂(radialMeasure μ a σ)) =
      Real.sqrt (2 * a * σ ^ 2) *
        hopfJ (μ / Real.sqrt (2 * a * σ ^ 2)) (b / a) := by
  rw [integral_sq_radialMeasure μ ha hσ, hopfJ_def]
  let s : ℝ := Real.sqrt (2 * a * σ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : (μ / s) ^ 2 = μ ^ 2 / (2 * a * σ ^ 2) := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
  have hab : Real.sqrt (a ^ 2 + b ^ 2) = a * Real.sqrt (1 + (b / a) ^ 2) := by
    have hprod : a ^ 2 * (1 + (b / a) ^ 2) = a ^ 2 + b ^ 2 := by field_simp [ha.ne']
    rw [← hprod, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  have hcoef : a * Real.sqrt (2 * σ ^ 2 / (Real.pi * a)) = s / Real.sqrt Real.pi := by
    have hprod : a ^ 2 * (2 * σ ^ 2 / (Real.pi * a)) = 2 * a * σ ^ 2 / Real.pi := by
      field_simp [ha.ne', Real.pi_pos.ne']
    calc a * Real.sqrt (2 * σ ^ 2 / (Real.pi * a))
      _ = Real.sqrt (a ^ 2) * Real.sqrt (2 * σ ^ 2 / (Real.pi * a)) := by rw [Real.sqrt_sq ha.le]
      _ = Real.sqrt (a ^ 2 * (2 * σ ^ 2 / (Real.pi * a))) := (Real.sqrt_mul (sq_nonneg a) _).symm
      _ = s / Real.sqrt Real.pi := by rw [hprod, Real.sqrt_div (by positivity)]
  change μ + (Real.sqrt (a ^ 2 + b ^ 2) - 2 * a) *
      (μ / a + Real.sqrt (2 * σ ^ 2 / (Real.pi * a)) * Real.exp (-μ ^ 2 / (2 * a * σ ^ 2)) /
        TauCeti.Real.erfc (-μ / s)) =
    s * (μ / s + (-2 + Real.sqrt (1 + (b / a) ^ 2)) *
      (μ / s + 1 / Real.sqrt Real.pi * (Real.exp (-(μ / s) ^ 2) /
        TauCeti.Real.erfc (-(μ / s)))))
  rw [hs_sq, hab, neg_div, neg_div]
  have herfc_ne : TauCeti.Real.erfc (-(μ / s)) ≠ 0 := (TauCeti.Real.erfc_pos _).ne'
  have hspi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  calc
    μ + (a * Real.sqrt (1 + (b / a) ^ 2) - 2 * a) *
        (μ / a + Real.sqrt (2 * σ ^ 2 / (Real.pi * a)) * Real.exp (-(μ ^ 2 / (2 * a * σ ^ 2))) /
          TauCeti.Real.erfc (-(μ / s)))
      = μ + (-2 + Real.sqrt (1 + (b / a) ^ 2)) *
        (a * (μ / a) + (a * Real.sqrt (2 * σ ^ 2 / (Real.pi * a))) *
          Real.exp (-(μ ^ 2 / (2 * a * σ ^ 2))) / TauCeti.Real.erfc (-(μ / s))) := by ring
    _ = μ + (-2 + Real.sqrt (1 + (b / a) ^ 2)) *
        (μ + (s / Real.sqrt Real.pi) * Real.exp (-(μ ^ 2 / (2 * a * σ ^ 2))) /
          TauCeti.Real.erfc (-(μ / s))) := by rw [mul_div_cancel₀ μ ha.ne', hcoef]
    _ = s * (μ / s + (-2 + Real.sqrt (1 + (b / a) ^ 2)) *
        (μ / s + 1 / Real.sqrt Real.pi * (Real.exp (-(μ ^ 2 / (2 * a * σ ^ 2))) /
          TauCeti.Real.erfc (-(μ / s))))) := by field_simp [hs_pos.ne', hspi_ne, herfc_ne]

/-- Strict Furstenberg–Khasminskii upper bound in terms of `hopfJ`: for any open-positive
probability measure `μtilde` on `(0, ∞) × AddCircle π` with radial marginal `radialMeasure μ a σ`,
`∫ hopfQ μ a b dμtilde < √(2 a σ²) * hopfJ (μ / √(2 a σ²)) (b / a)`. -/
theorem integral_hopfQ_lt_hopfJ (μ : ℝ) {a : ℝ} (b : ℝ) {σ : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    {μtilde : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)} [IsProbabilityMeasure μtilde]
    [μtilde.IsOpenPosMeasure]
    (hfst : Measure.map Prod.fst μtilde = radialMeasure μ a σ) :
    (∫ p, hopfQ μ a b p ∂μtilde) <
      Real.sqrt (2 * a * σ ^ 2) * hopfJ (μ / Real.sqrt (2 * a * σ ^ 2)) (b / a) := by
  have hintQ := integrable_hopfQ_of_map_fst_eq_radialMeasure μ b hσ (Or.inl ha) hfst
  have hsq_rad := integrable_sq_radialMeasure μ ha hσ
  have hsq : Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ p.1.1 ^ 2) μtilde := by
    have hm : Integrable (fun r : Set.Ioi (0 : ℝ) ↦ r.1 ^ 2) (Measure.map Prod.fst μtilde) := by
      rwa [hfst]
    exact (integrable_map_measure hm.aestronglyMeasurable measurable_fst.aemeasurable).mp hm
  have hlt := integral_hopfQ_lt_of_isOpenPosMeasure μ (Or.inl ha.ne') μtilde hintQ hsq
  have hmarg :
      (∫ p, p.1.1 ^ 2 ∂μtilde) = ∫ r : Set.Ioi (0 : ℝ), r.1 ^ 2 ∂(radialMeasure μ a σ) := by
    have hmap := integral_map measurable_fst.aemeasurable
      (by rw [hfst]; exact hsq_rad.aestronglyMeasurable :
        AEStronglyMeasurable (fun r : Set.Ioi (0 : ℝ) ↦ r.1 ^ 2) (Measure.map Prod.fst μtilde))
    rw [hfst] at hmap; exact hmap.symm
  rwa [hmarg, radialUpperBound_eq_hopfJ μ b ha hσ] at hlt

/-- Symmetric stability criterion: if `|b| ≤ a * hopfJhat (μ / √(2 a σ²))`, then
`∫ hopfQ μ a b dμtilde < 0` for any open-positive probability measure `μtilde` with radial marginal
`radialMeasure μ a σ`. -/
theorem integral_hopfQ_neg_of_abs_le_mul_hopfJhat (μ : ℝ) {a : ℝ} (b : ℝ) {σ : ℝ}
    (ha : 0 < a) (hσ : 0 < σ)
    {μtilde : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)} [IsProbabilityMeasure μtilde]
    [μtilde.IsOpenPosMeasure]
    (hfst : Measure.map Prod.fst μtilde = radialMeasure μ a σ)
    (hb : |b| ≤ a * hopfJhat (μ / Real.sqrt (2 * a * σ ^ 2))) :
    (∫ p, hopfQ μ a b p ∂μtilde) < 0 := by
  refine (integral_hopfQ_lt_hopfJ μ b ha hσ hfst).trans_le ?_
  have hβ : |b / a| ≤ hopfJhat (μ / Real.sqrt (2 * a * σ ^ 2)) := by
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]; linarith
  exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) ((hopfJ_nonpos_iff _ _).mpr hβ)

/-- Nonnegative-shear stability criterion: if `0 ≤ b ≤ a * hopfJhat (μ / √(2 a σ²))`, then
`∫ hopfQ μ a b dμtilde < 0` for any open-positive probability measure `μtilde` with radial marginal
`radialMeasure μ a σ`. -/
theorem integral_hopfQ_neg_of_le_mul_hopfJhat (μ : ℝ) {a b σ : ℝ}
    (ha : 0 < a) (hσ : 0 < σ) (hb0 : 0 ≤ b)
    (hb : b ≤ a * hopfJhat (μ / Real.sqrt (2 * a * σ ^ 2)))
    {μtilde : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)} [IsProbabilityMeasure μtilde]
    [μtilde.IsOpenPosMeasure]
    (hfst : Measure.map Prod.fst μtilde = radialMeasure μ a σ) :
    (∫ p, hopfQ μ a b p ∂μtilde) < 0 :=
  integral_hopfQ_neg_of_abs_le_mul_hopfJhat μ b ha hσ hfst (by rwa [abs_of_nonneg hb0])

/-- Existence of a strictly positive shear threshold `b₀ > 0` below which
`∫ hopfQ μ a b dμtilde < 0` for every `b ∈ [0, b₀]` and every open-positive probability measure
`μtilde` with radial marginal `radialMeasure μ a σ`. -/
theorem exists_pos_forall_integral_hopfQ_neg (μ : ℝ) {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    ∃ b₀ : ℝ, 0 < b₀ ∧
      ∀ (b : ℝ) (μtilde : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi))
        [IsProbabilityMeasure μtilde] [μtilde.IsOpenPosMeasure],
        Measure.map Prod.fst μtilde = radialMeasure μ a σ →
        0 ≤ b → b ≤ b₀ → (∫ p, hopfQ μ a b p ∂μtilde) < 0 :=
  ⟨a * hopfJhat (μ / Real.sqrt (2 * a * σ ^ 2)), mul_pos ha (hopfJhat_pos _),
    fun _ _ _ _ hfst hb0 hb ↦ integral_hopfQ_neg_of_le_mul_hopfJhat μ ha hσ hb0 hb hfst⟩

end Papers.arxiv_2312_03962
