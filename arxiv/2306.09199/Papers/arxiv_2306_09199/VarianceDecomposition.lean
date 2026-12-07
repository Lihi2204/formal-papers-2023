module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Federica Ferrarese, Claudia
   Totzeck, "Kinetic based optimization enhanced by genetic dynamics", arXiv:2306.09199 (v2),
   https://arxiv.org/abs/2306.09199v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09199.Model

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Variance Decomposition, Remark 5, and Sharp Consensus-Mean Bounds (Section 4.1)

This module formalizes the static moment identities, Huygens–Steiner variance decomposition,
Remark 5, and sharp consensus-mean variance bounds for Section 4.1 of Giacomo Albi, Federica
Ferrarese, and Claudia Totzeck, *Kinetic based optimization enhanced by genetic dynamics*
(`arXiv:2306.09199v2`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Positivity and integrability of moments and variances**:
   `effectiveDiffusionCoeff_nonneg`, `speciesVariance_nonneg`, `totalSubpopVariance_nonneg`,
   `integrable_norm_sub_sq_mul`, `integrable_inner_sub_mul`, `integral_norm_sub_sq_mul`,
   `speciesVariance_eq_secondMoment_sub`, and `totalFirstMoment_eq_add_smul`.
2. **Remark 5 (`AFT_arxiv.tex:436–441`) and Huygens–Steiner variance decomposition**:
   `totalFirstMoment_eq_integral_totalDensity`, `totalSecondMoment_eq_integral_totalDensity`,
   `totalPopVariance_eq_totalSubpopVariance_add`, `remark5_totalSubpopVariance_lt_totalPopVariance`,
   `remark5_totalSubpopVariance_ne_totalPopVariance`, `integral_norm_sub_sq_totalDensity`, and
   `half_integral_follower_diffusion_sq_le`.
3. **Sharp Gibbs consensus-mean variance bounds**:
   `norm_weightedConsensusPoint_sub_mean_sq_le` (`‖xHat - m‖^2 ≤ (bHigh - 1) ∫ ‖y - m‖^2 g(y) dy`)
   and `integral_norm_weightedConsensusPoint_sub_sq_f₀_le`
   (`∫ ‖xHat - x‖^2 f₀(x) dx ≤ bHigh (V + ρ₀ ρ₁ ‖M₀ - M₁‖^2)`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2306_09199

/-! ### Positivity and moment integrability -/

/-- Nonnegativity of the effective diffusion coefficient `σTilde = k σ_F^2 exp(α (E_max - E_min))`.
-/
theorem effectiveDiffusionCoeff_nonneg (kind : DiffusionKind) (d : ℕ)
    (σ_F α eMin eMax : ℝ) :
    0 ≤ effectiveDiffusionCoeff kind d σ_F α eMin eMax := by
  rw [effectiveDiffusionCoeff_def]
  exact mul_nonneg
    (mul_nonneg (diffusionDimFactor_nonneg kind d) (sq_nonneg σ_F))
    (gibbsUpperFactor_pos α eMin eMax).le

/-- Nonnegativity of the unnormalized subpopulation variance `v_λ` for a nonnegative density. -/
theorem speciesVariance_nonneg {d : ℕ} (ρ : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    0 ≤ speciesVariance ρ f :=
  integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hf x)

/-- Nonnegativity of the total within-subpopulation variance `V = v₀ + v₁`. -/
theorem totalSubpopVariance_nonneg {d : ℕ} (ρ₀ ρ₁ : ℝ)
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₀ : ∀ x, 0 ≤ f₀ x) (hf₁ : ∀ x, 0 ≤ f₁ x) :
    0 ≤ totalSubpopVariance ρ₀ ρ₁ f₀ f₁ :=
  add_nonneg (speciesVariance_nonneg ρ₀ hf₀) (speciesVariance_nonneg ρ₁ hf₁)

/-! ### Moment and variance decomposition identities -/

/-- Integrability of `x ↦ ‖x - c‖^2 * f x` from integrability of `f` and `‖x‖^2 * f x`. -/
lemma integrable_norm_sub_sq_mul {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume)
    (hm2 : Integrable (fun x ↦ ‖x‖ ^ 2 * f x) volume) (c : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ ‖x - c‖ ^ 2 * f x) volume := by
  refine ((hm2.const_mul 2).add (hf_int.const_mul (2 * ‖c‖ ^ 2))).mono'
    ((((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).aestronglyMeasurable).mul
      hf_int.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hf_nonneg x))]
  have htri : ‖x - c‖ ≤ ‖x‖ + ‖c‖ := norm_sub_le x c
  have hsq : ‖x - c‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
    nlinarith [norm_nonneg (x - c), sq_nonneg (‖x‖ - ‖c‖)]
  have := mul_le_mul_of_nonneg_right hsq (hf_nonneg x)
  linarith [mul_comm (2 * ‖c‖ ^ 2) (f x)]

/-- Integrability of `x ↦ inner ℝ (x - c) v * f x` from integrability of `f` and `‖x‖ * f x`. -/
lemma integrable_inner_sub_mul {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume)
    (hm1 : Integrable (fun x ↦ ‖x‖ * f x) volume) (c v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ inner ℝ (x - c) v * f x) volume := by
  have hmeas : AEStronglyMeasurable (fun x ↦ inner ℝ (x - c) v * f x) volume :=
    ((Continuous.inner (continuous_id.sub continuous_const)
      continuous_const).aestronglyMeasurable).mul hf_int.aestronglyMeasurable
  refine ((hm1.const_mul ‖v‖).add (hf_int.const_mul (‖c‖ * ‖v‖))).mono' hmeas
    (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nonneg x)]
  have hcs : |inner ℝ (x - c) v| ≤ ‖x - c‖ * ‖v‖ := abs_real_inner_le_norm (x - c) v
  have htri : ‖x - c‖ ≤ ‖x‖ + ‖c‖ := norm_sub_le x c
  have hbound : |inner ℝ (x - c) v| * f x ≤ (‖x‖ + ‖c‖) * ‖v‖ * f x :=
    mul_le_mul_of_nonneg_right (hcs.trans (mul_le_mul_of_nonneg_right htri (norm_nonneg v)))
      (hf_nonneg x)
  linarith [show (‖x‖ + ‖c‖) * ‖v‖ * f x = ‖v‖ * (‖x‖ * f x) + ‖c‖ * ‖v‖ * f x by ring]

/-- Expanding the second moment around an arbitrary center `c`:
`∫ ‖x - c‖^2 f(x) dx = e - 2 ⟪m, c⟫ + mass * ‖c‖^2`. -/
theorem integral_norm_sub_sq_mul {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume)
    (hm1 : Integrable (fun x ↦ ‖x‖ * f x) volume)
    (hm2 : Integrable (fun x ↦ ‖x‖ ^ 2 * f x) volume)
    (c : EuclideanSpace ℝ (Fin d)) :
    ∫ x, ‖x - c‖ ^ 2 * f x ∂volume =
      secondMoment f - 2 * inner ℝ (firstMoment f) c + speciesMass f * ‖c‖ ^ 2 := by
  have hint_vec : Integrable (fun x ↦ f x • x) volume := by
    refine hm1.mono' (hf_int.aestronglyMeasurable.smul aestronglyMeasurable_id)
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf_nonneg x), mul_comm]
  have hint_inn := integrable_inner_sub_mul hf_nonneg hf_int hm1 0 c
  have hrew : (fun x ↦ ‖x - c‖ ^ 2 * f x) =
      fun x ↦ (‖x‖ ^ 2 * f x - 2 * (inner ℝ (x - 0) c * f x)) + ‖c‖ ^ 2 * f x := by
    funext x
    have hnorm : ‖x - c‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x c + ‖c‖ ^ 2 := by
      rw [norm_sub_sq_real]
    simp only [sub_zero]
    rw [hnorm]
    ring
  have hinn_eq :
      ∫ x, inner ℝ (x - 0) c * f x ∂volume = inner ℝ (firstMoment f) c := by
    have h1 : (fun x ↦ inner ℝ (x - 0) c * f x) = fun x ↦ innerSL ℝ c (f x • x) := by
      funext x
      simp [innerSL_apply_apply, real_inner_comm, mul_comm]
    rw [h1, firstMoment_def, (innerSL ℝ c).integral_comp_comm hint_vec, innerSL_apply_apply,
      real_inner_comm]
  rw [hrew]
  have hadd1 :
      ∫ x, (‖x‖ ^ 2 * f x - 2 * (inner ℝ (x - 0) c * f x)) + ‖c‖ ^ 2 * f x ∂volume =
        (∫ x, ‖x‖ ^ 2 * f x - 2 * (inner ℝ (x - 0) c * f x) ∂volume) +
          ∫ x, ‖c‖ ^ 2 * f x ∂volume :=
    integral_add (hm2.sub (hint_inn.const_mul 2)) (hf_int.const_mul (‖c‖ ^ 2))
  have hsub1 :
      ∫ x, ‖x‖ ^ 2 * f x - 2 * (inner ℝ (x - 0) c * f x) ∂volume =
        (∫ x, ‖x‖ ^ 2 * f x ∂volume) - ∫ x, 2 * (inner ℝ (x - 0) c * f x) ∂volume :=
    integral_sub hm2 (hint_inn.const_mul 2)
  rw [hadd1, hsub1, integral_const_mul, integral_const_mul, hinn_eq, secondMoment_def,
    speciesMass_def]
  ring

/-- Centered species variance identity `v_λ = e_λ - ρ_λ ‖M_λ‖^2` when `speciesMass f = ρ ≠ 0`. -/
theorem speciesVariance_eq_secondMoment_sub {d : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume)
    (hm1 : Integrable (fun x ↦ ‖x‖ * f x) volume)
    (hm2 : Integrable (fun x ↦ ‖x‖ ^ 2 * f x) volume)
    (hmass : speciesMass f = ρ) :
    speciesVariance ρ f = secondMoment f - ρ * ‖normFirstMoment ρ f‖ ^ 2 := by
  rw [speciesVariance_def, integral_norm_sub_sq_mul hf_nonneg hf_int hm1 hm2, hmass]
  have hm_eq : firstMoment f = ρ • normFirstMoment ρ f := by
    rw [normFirstMoment_def, smul_smul, mul_inv_cancel₀ hρ, one_smul]
  rw [hm_eq, inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]
  ring

/-- Convex combination representation `m = ρ₀ M₀ + ρ₁ M₁` when `ρ₀, ρ₁ ≠ 0`. -/
theorem totalFirstMoment_eq_add_smul {d : ℕ} {ρ₀ ρ₁ : ℝ} (hρ₀ : ρ₀ ≠ 0) (hρ₁ : ρ₁ ≠ 0)
    (f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ) :
    totalFirstMoment f₀ f₁ = ρ₀ • normFirstMoment ρ₀ f₀ + ρ₁ • normFirstMoment ρ₁ f₁ := by
  rw [totalFirstMoment_def, normFirstMoment_def, normFirstMoment_def, smul_smul, smul_smul,
    mul_inv_cancel₀ hρ₀, mul_inv_cancel₀ hρ₁, one_smul, one_smul]

/-- **Remark 5 (`AFT_arxiv.tex:438`)**: the total first moment `m = m₀ + m₁` equals the first
moment of the total population density `g = f₀ + f₁`. -/
theorem totalFirstMoment_eq_integral_totalDensity {d : ℕ}
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ₀ ρ₁ : ℝ}
    (hnorm : IsNormalizedTwoSpecies f₀ f₁ ρ₀ ρ₁)
    (hm1₀ : Integrable (fun x ↦ ‖x‖ * f₀ x) volume)
    (hm1₁ : Integrable (fun x ↦ ‖x‖ * f₁ x) volume) :
    totalFirstMoment f₀ f₁ = ∫ x, totalDensity f₀ f₁ x • x ∂volume := by
  have h1 : (fun x ↦ totalDensity f₀ f₁ x • x) = fun x ↦ f₀ x • x + f₁ x • x := by
    funext x; rw [totalDensity_def, add_smul]
  have hint₀ : Integrable (fun x ↦ f₀ x • x) volume :=
    hm1₀.mono' (hnorm.integrable_f₀.aestronglyMeasurable.smul aestronglyMeasurable_id)
      (ae_of_all _ fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hnorm.f₀_nonneg x), mul_comm])
  have hint₁ : Integrable (fun x ↦ f₁ x • x) volume :=
    hm1₁.mono' (hnorm.integrable_f₁.aestronglyMeasurable.smul aestronglyMeasurable_id)
      (ae_of_all _ fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hnorm.f₁_nonneg x), mul_comm])
  rw [h1, integral_add hint₀ hint₁, totalFirstMoment_def, firstMoment_def, firstMoment_def]

/-- **Remark 5 (`AFT_arxiv.tex:438`)**: the total second moment `e = e₀ + e₁` equals the second
moment of the total population density `g = f₀ + f₁`. -/
theorem totalSecondMoment_eq_integral_totalDensity {d : ℕ}
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm2₀ : Integrable (fun x ↦ ‖x‖ ^ 2 * f₀ x) volume)
    (hm2₁ : Integrable (fun x ↦ ‖x‖ ^ 2 * f₁ x) volume) :
    totalSecondMoment f₀ f₁ = ∫ x, ‖x‖ ^ 2 * totalDensity f₀ f₁ x ∂volume := by
  have h1 : (fun x ↦ ‖x‖ ^ 2 * totalDensity f₀ f₁ x) =
      fun x ↦ ‖x‖ ^ 2 * f₀ x + ‖x‖ ^ 2 * f₁ x := by
    funext x; rw [totalDensity_def]; ring
  rw [h1, integral_add hm2₀ hm2₁, totalSecondMoment_def, secondMoment_def, secondMoment_def]

/-- **Huygens–Steiner Variance Decomposition**:
`totalPopVariance f₀ f₁ = totalSubpopVariance ρ₀ ρ₁ f₀ f₁ + ρ₀ ρ₁ ‖M₀ - M₁‖^2`. -/
theorem totalPopVariance_eq_totalSubpopVariance_add {d : ℕ}
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ₀ ρ₁ : ℝ}
    (hnorm : IsNormalizedTwoSpecies f₀ f₁ ρ₀ ρ₁)
    (hm1₀ : Integrable (fun x ↦ ‖x‖ * f₀ x) volume)
    (hm1₁ : Integrable (fun x ↦ ‖x‖ * f₁ x) volume)
    (hm2₀ : Integrable (fun x ↦ ‖x‖ ^ 2 * f₀ x) volume)
    (hm2₁ : Integrable (fun x ↦ ‖x‖ ^ 2 * f₁ x) volume) :
    totalPopVariance f₀ f₁ =
      totalSubpopVariance ρ₀ ρ₁ f₀ f₁ +
        ρ₀ * ρ₁ * ‖normFirstMoment ρ₀ f₀ - normFirstMoment ρ₁ f₁‖ ^ 2 := by
  set M₀ := normFirstMoment ρ₀ f₀
  set M₁ := normFirstMoment ρ₁ f₁
  set m := totalFirstMoment f₀ f₁
  have hm_eq : m = ρ₀ • M₀ + ρ₁ • M₁ :=
    totalFirstMoment_eq_add_smul hnorm.ρ₀_pos.ne' hnorm.ρ₁_pos.ne' f₀ f₁
  have hm1_g : Integrable (fun x ↦ ‖x‖ * totalDensity f₀ f₁ x) volume := by
    have h1 : (fun x ↦ ‖x‖ * totalDensity f₀ f₁ x) = fun x ↦ ‖x‖ * f₀ x + ‖x‖ * f₁ x := by
      funext x; rw [totalDensity_def]; ring
    rw [h1]; exact hm1₀.add hm1₁
  have hm2_g : Integrable (fun x ↦ ‖x‖ ^ 2 * totalDensity f₀ f₁ x) volume := by
    have h1 : (fun x ↦ ‖x‖ ^ 2 * totalDensity f₀ f₁ x) =
        fun x ↦ ‖x‖ ^ 2 * f₀ x + ‖x‖ ^ 2 * f₁ x := by
      funext x; rw [totalDensity_def]; ring
    rw [h1]; exact hm2₀.add hm2₁
  have he_g : secondMoment (totalDensity f₀ f₁) = totalSecondMoment f₀ f₁ := by
    rw [secondMoment_def, totalSecondMoment_eq_integral_totalDensity hm2₀ hm2₁]
  have hm_g : firstMoment (totalDensity f₀ f₁) = m := by
    rw [firstMoment_def, ← totalFirstMoment_eq_integral_totalDensity hnorm hm1₀ hm1₁]
  have hpop : totalPopVariance f₀ f₁ = totalSecondMoment f₀ f₁ - ‖m‖ ^ 2 := by
    rw [totalPopVariance_def,
      integral_norm_sub_sq_mul hnorm.totalDensity_nonneg hnorm.integrable_totalDensity hm1_g hm2_g,
      he_g, hm_g, hnorm.mass_totalDensity_eq_one, real_inner_self_eq_norm_sq]
    ring
  have hv₀ := speciesVariance_eq_secondMoment_sub hnorm.ρ₀_pos.ne' hnorm.f₀_nonneg
    hnorm.integrable_f₀ hm1₀ hm2₀ hnorm.mass_f₀_eq
  have hv₁ := speciesVariance_eq_secondMoment_sub hnorm.ρ₁_pos.ne' hnorm.f₁_nonneg
    hnorm.integrable_f₁ hm1₁ hm2₁ hnorm.mass_f₁_eq
  have hdiff_id :
      ρ₀ * ‖M₀‖ ^ 2 + ρ₁ * ‖M₁‖ ^ 2 - ‖m‖ ^ 2 = ρ₀ * ρ₁ * ‖M₀ - M₁‖ ^ 2 := by
    rw [hm_eq, norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hnorm.ρ₀_pos, abs_of_pos hnorm.ρ₁_pos,
      inner_smul_left, inner_smul_right]
    have hsum1 : ρ₀ + ρ₁ = 1 := hnorm.sum_eq_one
    have h1 : ρ₀ - ρ₀ ^ 2 = ρ₀ * ρ₁ := by linear_combination -ρ₀ * hsum1
    have h2 : ρ₁ - ρ₁ ^ 2 = ρ₀ * ρ₁ := by linear_combination -ρ₁ * hsum1
    calc
      ρ₀ * ‖M₀‖ ^ 2 + ρ₁ * ‖M₁‖ ^ 2 -
          ((ρ₀ * ‖M₀‖) ^ 2 + 2 * (ρ₀ * (ρ₁ * inner ℝ M₀ M₁)) + (ρ₁ * ‖M₁‖) ^ 2)
        = (ρ₀ - ρ₀ ^ 2) * ‖M₀‖ ^ 2 + (ρ₁ - ρ₁ ^ 2) * ‖M₁‖ ^ 2 -
            2 * ρ₀ * ρ₁ * inner ℝ M₀ M₁ := by ring
      _ = (ρ₀ * ρ₁) * ‖M₀‖ ^ 2 + (ρ₀ * ρ₁) * ‖M₁‖ ^ 2 - 2 * ρ₀ * ρ₁ * inner ℝ M₀ M₁ := by
          rw [h1, h2]
      _ = ρ₀ * ρ₁ * (‖M₀‖ ^ 2 - 2 * inner ℝ M₀ M₁ + ‖M₁‖ ^ 2) := by ring
  rw [hpop, totalSubpopVariance_def, hv₀, hv₁, totalSecondMoment_def]
  linarith

/-- **Remark 5**: whenever both species have positive mass (`ρ₀, ρ₁ > 0`) and distinct centers
of mass (`M₀ ≠ M₁`), the sum of subpopulation variances `V = v₀ + v₁` is strictly smaller than
(and hence unequal to) the total population variance `∫ ‖x - m‖^2 g(x) dx`. -/
theorem remark5_totalSubpopVariance_lt_totalPopVariance {d : ℕ}
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ₀ ρ₁ : ℝ}
    (hnorm : IsNormalizedTwoSpecies f₀ f₁ ρ₀ ρ₁)
    (hm1₀ : Integrable (fun x ↦ ‖x‖ * f₀ x) volume)
    (hm1₁ : Integrable (fun x ↦ ‖x‖ * f₁ x) volume)
    (hm2₀ : Integrable (fun x ↦ ‖x‖ ^ 2 * f₀ x) volume)
    (hm2₁ : Integrable (fun x ↦ ‖x‖ ^ 2 * f₁ x) volume)
    (hne : normFirstMoment ρ₀ f₀ ≠ normFirstMoment ρ₁ f₁) :
    totalSubpopVariance ρ₀ ρ₁ f₀ f₁ < totalPopVariance f₀ f₁ := by
  rw [totalPopVariance_eq_totalSubpopVariance_add hnorm hm1₀ hm1₁ hm2₀ hm2₁]
  have hpos : 0 < ρ₀ * ρ₁ * ‖normFirstMoment ρ₀ f₀ - normFirstMoment ρ₁ f₁‖ ^ 2 :=
    mul_pos (mul_pos hnorm.ρ₀_pos hnorm.ρ₁_pos) (sq_pos_of_pos (norm_sub_pos_iff.mpr hne))
  linarith

/-- **Remark 5 (`AFT_arxiv.tex:440`)**: whenever both species have positive mass (`ρ₀, ρ₁ > 0`)
and distinct centers of mass (`M₀ ≠ M₁`), the sum of subpopulation variances `V = v₀ + v₁` is
unequal to the total population variance `∫ ‖x - m‖^2 g(x) dx`. -/
theorem remark5_totalSubpopVariance_ne_totalPopVariance {d : ℕ}
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ₀ ρ₁ : ℝ}
    (hnorm : IsNormalizedTwoSpecies f₀ f₁ ρ₀ ρ₁)
    (hm1₀ : Integrable (fun x ↦ ‖x‖ * f₀ x) volume)
    (hm1₁ : Integrable (fun x ↦ ‖x‖ * f₁ x) volume)
    (hm2₀ : Integrable (fun x ↦ ‖x‖ ^ 2 * f₀ x) volume)
    (hm2₁ : Integrable (fun x ↦ ‖x‖ ^ 2 * f₁ x) volume)
    (hne : normFirstMoment ρ₀ f₀ ≠ normFirstMoment ρ₁ f₁) :
    totalSubpopVariance ρ₀ ρ₁ f₀ f₁ ≠ totalPopVariance f₀ f₁ :=
  (remark5_totalSubpopVariance_lt_totalPopVariance hnorm hm1₀ hm1₁ hm2₀ hm2₁ hne).ne

/-- Pairwise second-moment integral over `totalDensity`:
`∫ y, ‖y - x‖^2 g(y) dy = totalPopVariance f₀ f₁ + ‖m - x‖^2`. -/
theorem integral_norm_sub_sq_totalDensity {d : ℕ}
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ₀ ρ₁ : ℝ}
    (hnorm : IsNormalizedTwoSpecies f₀ f₁ ρ₀ ρ₁)
    (hm1₀ : Integrable (fun x ↦ ‖x‖ * f₀ x) volume)
    (hm1₁ : Integrable (fun x ↦ ‖x‖ * f₁ x) volume)
    (hm2₀ : Integrable (fun x ↦ ‖x‖ ^ 2 * f₀ x) volume)
    (hm2₁ : Integrable (fun x ↦ ‖x‖ ^ 2 * f₁ x) volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y, ‖y - x‖ ^ 2 * totalDensity f₀ f₁ y ∂volume =
      totalPopVariance f₀ f₁ + ‖totalFirstMoment f₀ f₁ - x‖ ^ 2 := by
  have hm1_g : Integrable (fun y ↦ ‖y‖ * totalDensity f₀ f₁ y) volume := by
    have h1 : (fun y ↦ ‖y‖ * totalDensity f₀ f₁ y) = fun y ↦ ‖y‖ * f₀ y + ‖y‖ * f₁ y := by
      funext y; rw [totalDensity_def]; ring
    rw [h1]; exact hm1₀.add hm1₁
  have hm2_g : Integrable (fun y ↦ ‖y‖ ^ 2 * totalDensity f₀ f₁ y) volume := by
    have h1 : (fun y ↦ ‖y‖ ^ 2 * totalDensity f₀ f₁ y) =
        fun y ↦ ‖y‖ ^ 2 * f₀ y + ‖y‖ ^ 2 * f₁ y := by
      funext y; rw [totalDensity_def]; ring
    rw [h1]; exact hm2₀.add hm2₁
  have he_g : secondMoment (totalDensity f₀ f₁) = totalSecondMoment f₀ f₁ := by
    rw [secondMoment_def, totalSecondMoment_eq_integral_totalDensity hm2₀ hm2₁]
  have hm_g : firstMoment (totalDensity f₀ f₁) = totalFirstMoment f₀ f₁ := by
    rw [firstMoment_def, totalFirstMoment_eq_integral_totalDensity hnorm hm1₀ hm1₁]
  rw [integral_norm_sub_sq_mul hnorm.totalDensity_nonneg hnorm.integrable_totalDensity hm1_g hm2_g,
    he_g, hm_g, hnorm.mass_totalDensity_eq_one,
    totalPopVariance_def,
    integral_norm_sub_sq_mul hnorm.totalDensity_nonneg hnorm.integrable_totalDensity hm1_g hm2_g,
    he_g, hm_g, hnorm.mass_totalDensity_eq_one, real_inner_self_eq_norm_sq, norm_sub_sq_real]
  ring

/-- Integrated follower diffusion second moment bound:
`(1/2) ∫ (∫ ‖y - x‖^2 g(y) dy) f₀(x) dx ≤ totalPopVariance f₀ f₁ = V + ρ₀ ρ₁ ‖M₀ - M₁‖^2`. -/
theorem half_integral_follower_diffusion_sq_le {d : ℕ}
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ₀ ρ₁ : ℝ}
    (hnorm : IsNormalizedTwoSpecies f₀ f₁ ρ₀ ρ₁)
    (hm1₀ : Integrable (fun x ↦ ‖x‖ * f₀ x) volume)
    (hm1₁ : Integrable (fun x ↦ ‖x‖ * f₁ x) volume)
    (hm2₀ : Integrable (fun x ↦ ‖x‖ ^ 2 * f₀ x) volume)
    (hm2₁ : Integrable (fun x ↦ ‖x‖ ^ 2 * f₁ x) volume) :
    (1 / 2 : ℝ) *
        ∫ x, (∫ y, ‖y - x‖ ^ 2 * totalDensity f₀ f₁ y ∂volume) * f₀ x ∂volume ≤
      totalSubpopVariance ρ₀ ρ₁ f₀ f₁ +
        ρ₀ * ρ₁ * ‖normFirstMoment ρ₀ f₀ - normFirstMoment ρ₁ f₁‖ ^ 2 := by
  set M₀ := normFirstMoment ρ₀ f₀
  set M₁ := normFirstMoment ρ₁ f₁
  set m := totalFirstMoment f₀ f₁
  have hm_eq : m = ρ₀ • M₀ + ρ₁ • M₁ :=
    totalFirstMoment_eq_add_smul hnorm.ρ₀_pos.ne' hnorm.ρ₁_pos.ne' f₀ f₁
  have hsub_m : M₀ - m = ρ₁ • (M₀ - M₁) := by
    rw [hm_eq]
    have h1 : M₀ = (ρ₀ + ρ₁) • M₀ := by rw [hnorm.sum_eq_one, one_smul]
    calc
      M₀ - (ρ₀ • M₀ + ρ₁ • M₁) = (ρ₀ + ρ₁) • M₀ - (ρ₀ • M₀ + ρ₁ • M₁) := by rw [← h1]
      _ = ρ₁ • (M₀ - M₁) := by rw [add_smul, smul_sub]; abel
  have hint_f₀ := integrable_norm_sub_sq_mul hnorm.f₀_nonneg hnorm.integrable_f₀ hm2₀ m
  have houter :
      ∫ x, (∫ y, ‖y - x‖ ^ 2 * totalDensity f₀ f₁ y ∂volume) * f₀ x ∂volume =
        ρ₀ * totalPopVariance f₀ f₁ +
          ∫ x, ‖x - m‖ ^ 2 * f₀ x ∂volume := by
    have hrew :
        (fun x ↦ (∫ y, ‖y - x‖ ^ 2 * totalDensity f₀ f₁ y ∂volume) * f₀ x) =
          fun x ↦ totalPopVariance f₀ f₁ * f₀ x + ‖x - m‖ ^ 2 * f₀ x := by
      funext x
      rw [integral_norm_sub_sq_totalDensity hnorm hm1₀ hm1₁ hm2₀ hm2₁ x, norm_sub_rev]
      ring
    rw [hrew, integral_add (hnorm.integrable_f₀.const_mul _) hint_f₀, integral_const_mul]
    have hmass₀ : ∫ x, f₀ x ∂volume = ρ₀ := hnorm.mass_f₀_eq
    rw [hmass₀]
    ring
  have hcenter_f₀ :
      ∫ x, ‖x - m‖ ^ 2 * f₀ x ∂volume =
        speciesVariance ρ₀ f₀ + ρ₀ * ρ₁ ^ 2 * ‖M₀ - M₁‖ ^ 2 := by
    rw [integral_norm_sub_sq_mul hnorm.f₀_nonneg hnorm.integrable_f₀ hm1₀ hm2₀ m,
      speciesVariance_eq_secondMoment_sub hnorm.ρ₀_pos.ne' hnorm.f₀_nonneg hnorm.integrable_f₀
        hm1₀ hm2₀ hnorm.mass_f₀_eq,
      hnorm.mass_f₀_eq]
    have hm₀_eq : firstMoment f₀ = ρ₀ • M₀ := by
      rw [show M₀ = normFirstMoment ρ₀ f₀ from rfl, normFirstMoment_def, smul_smul,
        mul_inv_cancel₀ hnorm.ρ₀_pos.ne', one_smul]
    have hnorm_diff : ‖M₀ - m‖ ^ 2 = ρ₁ ^ 2 * ‖M₀ - M₁‖ ^ 2 := by
      rw [hsub_m, norm_smul, Real.norm_eq_abs, abs_of_pos hnorm.ρ₁_pos]
      ring
    have hinner : inner ℝ M₀ m = ‖M₀‖ ^ 2 - inner ℝ M₀ (M₀ - m) := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
      ring
    have hsub_sq : ‖M₀ - m‖ ^ 2 = ‖M₀‖ ^ 2 - 2 * inner ℝ M₀ m + ‖m‖ ^ 2 := norm_sub_sq_real M₀ m
    rw [hm₀_eq, inner_smul_left, conj_trivial]
    nlinarith [hnorm.ρ₀_pos]
  rw [houter, hcenter_f₀,
    totalPopVariance_eq_totalSubpopVariance_add hnorm hm1₀ hm1₁ hm2₀ hm2₁,
    totalSubpopVariance_def]
  have hv₀_nn := speciesVariance_nonneg ρ₀ hnorm.f₀_nonneg
  have hv₁_nn := speciesVariance_nonneg ρ₁ hnorm.f₁_nonneg
  have hρ₀_le : ρ₀ ≤ 1 := hnorm.ρ₀_lt_one.le
  have hρ₁_le : ρ₁ ≤ 1 := hnorm.ρ₁_lt_one.le
  have hsum : ρ₀ + ρ₁ = 1 := hnorm.sum_eq_one
  have hw_nn : 0 ≤ ‖M₀ - M₁‖ ^ 2 := sq_nonneg _
  have hc₁ : (1 / 2 : ℝ) * (ρ₀ + 1) ≤ 1 := by linarith
  have hc₂ : (1 / 2 : ℝ) * ρ₀ ≤ 1 := by linarith
  have hc₃ : (1 / 2 : ℝ) * (ρ₀ * (ρ₀ * ρ₁) + ρ₀ * ρ₁ ^ 2) = (1 / 2 : ℝ) * (ρ₀ * ρ₁) := by
    calc
      (1 / 2 : ℝ) * (ρ₀ * (ρ₀ * ρ₁) + ρ₀ * ρ₁ ^ 2)
        = (1 / 2 : ℝ) * (ρ₀ * ρ₁ * (ρ₀ + ρ₁)) := by ring
      _ = (1 / 2 : ℝ) * (ρ₀ * ρ₁ * 1) := by rw [hsum]
      _ = (1 / 2 : ℝ) * (ρ₀ * ρ₁) := by ring
  have h4 : (1 / 2 : ℝ) * (ρ₀ * (speciesVariance ρ₀ f₀ + speciesVariance ρ₁ f₁ +
      ρ₀ * ρ₁ * ‖M₀ - M₁‖ ^ 2) + (speciesVariance ρ₀ f₀ + ρ₀ * ρ₁ ^ 2 * ‖M₀ - M₁‖ ^ 2)) =
      ((1 / 2 : ℝ) * (ρ₀ + 1)) * speciesVariance ρ₀ f₀ +
        ((1 / 2 : ℝ) * ρ₀) * speciesVariance ρ₁ f₁ +
        ((1 / 2 : ℝ) * (ρ₀ * (ρ₀ * ρ₁) + ρ₀ * ρ₁ ^ 2)) * ‖M₀ - M₁‖ ^ 2 := by
    ring
  rw [h4, hc₃]
  have h5 : ((1 / 2 : ℝ) * (ρ₀ + 1)) * speciesVariance ρ₀ f₀ ≤ 1 * speciesVariance ρ₀ f₀ :=
    mul_le_mul_of_nonneg_right hc₁ hv₀_nn
  have h6 : ((1 / 2 : ℝ) * ρ₀) * speciesVariance ρ₁ f₁ ≤ 1 * speciesVariance ρ₁ f₁ :=
    mul_le_mul_of_nonneg_right hc₂ hv₁_nn
  have h7 : ((1 / 2 : ℝ) * (ρ₀ * ρ₁)) * ‖M₀ - M₁‖ ^ 2 ≤ (ρ₀ * ρ₁) * ‖M₀ - M₁‖ ^ 2 := by
    have hρ01_nn : 0 ≤ ρ₀ * ρ₁ := mul_nonneg hnorm.ρ₀_pos.le hnorm.ρ₁_pos.le
    nlinarith
  linarith

/-! ### Sharp consensus-mean variance bounds -/

/-- Sharp $L^2$ deviation bound of the Gibbs consensus estimator `xHat` around the mean `m = ∫ y g`:
`‖xHat - m‖^2 ≤ (gibbsUpperFactor α eMin eMax - 1) * ∫ ‖y - m‖^2 g(y) dy`. -/
theorem norm_weightedConsensusPoint_sub_mean_sq_le {d : ℕ} {E g : EuclideanSpace ℝ (Fin d) → ℝ}
    {α eMin eMax : ℝ} (hα : 0 ≤ α) (hE_meas : Measurable E) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g volume) (hg_mass : ∫ x, g x ∂volume = 1)
    (hE_low : ∀ x, eMin ≤ E x) (hE_high : ∀ x, E x ≤ eMax)
    (hm1 : Integrable (fun y ↦ ‖y‖ * g y) volume)
    (hm2 : Integrable (fun y ↦ ‖y‖ ^ 2 * g y) volume) :
    ‖weightedConsensusPoint E α g - firstMoment g‖ ^ 2 ≤
      (gibbsUpperFactor α eMin eMax - 1) * ∫ y, ‖y - firstMoment g‖ ^ 2 * g y ∂volume := by
  set Z := gibbsPartition E α g
  set bHigh := gibbsUpperFactor α eMin eMax
  set m := firstMoment g
  obtain ⟨hZ_low, _⟩ := gibbsPartition_bounds hα hE_meas hg_nonneg hg_int hg_mass hE_low hE_high
  have hZ_pos : 0 < Z := (Real.exp_pos _).trans_le hZ_low
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ Real.exp (-α * E y) * g y
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ Z⁻¹ * Real.exp (-α * E y)
  have hw_nonneg (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ w y :=
    mul_nonneg (Real.exp_nonneg _) (hg_nonneg y)
  have hw_int : Integrable w volume := integrable_gibbsWeight hα hE_meas hg_nonneg hg_int hE_low
  have hw_le (y : EuclideanSpace ℝ (Fin d)) : w y ≤ Real.exp (-α * eMin) * g y :=
    mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hE_low y) (neg_nonpos.mpr hα)))
      (hg_nonneg y)
  have hu_nonneg (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ u y :=
    mul_nonneg (inv_nonneg.mpr hZ_pos.le) (Real.exp_nonneg _)
  have hu_le (y : EuclideanSpace ℝ (Fin d)) : u y ≤ bHigh := by
    have hexp : Real.exp (-α * E y) ≤ Real.exp (-α * eMin) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hE_low y) (neg_nonpos.mpr hα))
    calc
      u y = Real.exp (-α * E y) / Z := by dsimp [u]; ring
      _ ≤ Real.exp (-α * eMin) / Real.exp (-α * eMax) :=
            div_le_div₀ (Real.exp_nonneg _) hexp (Real.exp_pos _) hZ_low
      _ = bHigh := by
            rw [← Real.exp_sub, show bHigh = gibbsUpperFactor α eMin eMax from rfl,
              gibbsUpperFactor_def]
            congr 1; ring
  have hu_meas : Measurable u :=
    measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul hE_meas))
  have hug_eq (y : EuclideanSpace ℝ (Fin d)) : u y * g y = Z⁻¹ * w y := by
    dsimp [u, w]; ring
  have hug_int : Integrable (fun y ↦ u y * g y) volume := by
    simpa only [hug_eq] using hw_int.const_mul Z⁻¹
  have hug_integral : ∫ y, u y * g y ∂volume = 1 := by
    have hZ_eq : (∫ y, w y ∂volume) = Z := rfl
    calc
      ∫ y, u y * g y ∂volume = ∫ y, Z⁻¹ * w y ∂volume := by simp_rw [hug_eq]
      _ = Z⁻¹ * ∫ y, w y ∂volume := integral_const_mul _ _
      _ = Z⁻¹ * Z := by rw [hZ_eq]
      _ = 1 := inv_mul_cancel₀ hZ_pos.ne'
  have hu_sq_g_int : Integrable (fun y ↦ u y ^ 2 * g y) volume := by
    refine (hg_int.const_mul (bHigh ^ 2)).mono'
      ((hu_meas.pow_const 2).aestronglyMeasurable.mul hg_int.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hg_nonneg y))]
    have hsq : u y ^ 2 ≤ bHigh ^ 2 := pow_le_pow_left₀ (hu_nonneg y) (hu_le y) 2
    exact mul_le_mul_of_nonneg_right hsq (hg_nonneg y)
  have hu2g_int : Integrable (fun y ↦ (u y - 1) ^ 2 * g y) volume := by
    have hrew : (fun y ↦ (u y - 1) ^ 2 * g y) =
        fun y ↦ (u y ^ 2 * g y - 2 * (u y * g y)) + g y := by
      funext y; ring
    rw [hrew]
    exact (hu_sq_g_int.sub (hug_int.const_mul 2)).add hg_int
  have hu2g_integral_le : ∫ y, (u y - 1) ^ 2 * g y ∂volume ≤ bHigh - 1 := by
    have hrew : (fun y ↦ (u y - 1) ^ 2 * g y) =
        fun y ↦ (u y ^ 2 * g y - 2 * (u y * g y)) + g y := by
      funext y; ring
    have hsq_le : ∫ y, u y ^ 2 * g y ∂volume ≤ bHigh := by
      calc
        ∫ y, u y ^ 2 * g y ∂volume
          ≤ ∫ y, bHigh * (u y * g y) ∂volume := by
              refine integral_mono hu_sq_g_int (hug_int.const_mul bHigh) fun y ↦ ?_
              have hmul : u y ^ 2 * g y = u y * (u y * g y) := by ring
              rw [hmul]
              exact mul_le_mul_of_nonneg_right (hu_le y) (mul_nonneg (hu_nonneg y) (hg_nonneg y))
        _ = bHigh * ∫ y, u y * g y ∂volume := integral_const_mul _ _
        _ = bHigh := by rw [hug_integral, mul_one]
    have h1 :
        ∫ y, (u y ^ 2 * g y - 2 * (u y * g y)) + g y ∂volume =
          (∫ y, u y ^ 2 * g y - 2 * (u y * g y) ∂volume) + ∫ y, g y ∂volume :=
      integral_add (hu_sq_g_int.sub (hug_int.const_mul 2)) hg_int
    have h2 :
        ∫ y, u y ^ 2 * g y - 2 * (u y * g y) ∂volume =
          (∫ y, u y ^ 2 * g y ∂volume) - ∫ y, 2 * (u y * g y) ∂volume :=
      integral_sub hu_sq_g_int (hug_int.const_mul 2)
    rw [hrew, h1, h2, integral_const_mul, hug_integral, hg_mass]
    linarith
  have hg_vec : Integrable (fun y ↦ g y • y) volume := by
    refine hm1.mono' (hg_int.aestronglyMeasurable.smul aestronglyMeasurable_id)
      (ae_of_all _ fun y ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg_nonneg y), mul_comm]
  have hw_vec : Integrable (fun y ↦ w y • y) volume := by
    refine (hm1.const_mul (Real.exp (-α * eMin))).mono'
      (hw_int.aestronglyMeasurable.smul aestronglyMeasurable_id) (ae_of_all _ fun y ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg y), mul_comm ‖y‖ (g y), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw_le y) (norm_nonneg y)
  have hug_vec : Integrable (fun y ↦ (u y * g y) • y) volume := by
    have hrew : (fun y ↦ (u y * g y) • y) = fun y ↦ Z⁻¹ • (w y • y) := by
      funext y; rw [hug_eq, smul_smul]
    rw [hrew]
    exact hw_vec.smul Z⁻¹
  have hdiff :
      weightedConsensusPoint E α g - m = ∫ y, ((u y - 1) * g y) • (y - m) ∂volume := by
    have hrew : (fun y ↦ ((u y - 1) * g y) • (y - m)) =
        fun y ↦ ((u y * g y) • y - g y • y) - ((u y * g y) • m - g y • m) := by
      funext y
      rw [sub_mul, one_mul, sub_smul, smul_sub, smul_sub]
      abel
    have hleft :
        ∫ y, (u y * g y) • y - g y • y ∂volume = weightedConsensusPoint E α g - m := by
      rw [integral_sub hug_vec hg_vec]
      have h1 : ∫ y, (u y * g y) • y ∂volume = weightedConsensusPoint E α g := by
        have hrew2 : (fun y ↦ (u y * g y) • y) = fun y ↦ Z⁻¹ • (w y • y) := by
          funext y; rw [hug_eq, smul_smul]
        rw [hrew2, integral_smul, weightedConsensusPoint_def]
      rw [h1, show (∫ y, g y • y ∂volume) = m from rfl]
    have hright : ∫ y, (u y * g y) • m - g y • m ∂volume = 0 := by
      rw [integral_sub (hug_int.smul_const m) (hg_int.smul_const m),
        integral_smul_const, integral_smul_const, hug_integral, hg_mass, sub_self]
    have hsub_all :
        ∫ y, ((u y * g y) • y - g y • y) - ((u y * g y) • m - g y • m) ∂volume =
          (∫ y, (u y * g y) • y - g y • y ∂volume) - ∫ y, (u y * g y) • m - g y • m ∂volume :=
      integral_sub (hug_vec.sub hg_vec) ((hug_int.smul_const m).sub (hg_int.smul_const m))
    rw [hrew, hsub_all, hleft, hright, sub_zero]
  have hnorm1 :
      ‖weightedConsensusPoint E α g - m‖ ≤ ∫ y, (|u y - 1| * ‖y - m‖) * g y ∂volume := by
    rw [hdiff]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nonneg y)]
    ring
  have hsub_m1 : Integrable (fun y ↦ ‖y - m‖ * g y) volume := by
    refine (hm1.add (hg_int.const_mul ‖m‖)).mono'
      (((continuous_norm.comp (continuous_id.sub continuous_const)).aestronglyMeasurable).mul
        hg_int.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hg_nonneg y))]
    have htri : ‖y - m‖ ≤ ‖y‖ + ‖m‖ := norm_sub_le y m
    have := mul_le_mul_of_nonneg_right htri (hg_nonneg y)
    linarith [mul_comm ‖m‖ (g y)]
  have hsub_m2 : Integrable (fun y ↦ ‖y - m‖ ^ 2 * g y) volume :=
    integrable_norm_sub_sq_mul hg_nonneg hg_int hm2 m
  have hu_norm1 : Integrable (fun y ↦ (|u y - 1| * ‖y - m‖) * g y) volume := by
    have hmeas : AEStronglyMeasurable (fun y ↦ (|u y - 1| * ‖y - m‖) * g y) volume :=
      (((continuous_abs.measurable.comp (hu_meas.sub measurable_const)).aestronglyMeasurable).mul
        (continuous_norm.comp (continuous_id.sub continuous_const)).aestronglyMeasurable).mul
        hg_int.aestronglyMeasurable
    refine (hsub_m1.const_mul (bHigh + 1)).mono' hmeas (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (hg_nonneg y))]
    have habs : |u y - 1| ≤ bHigh + 1 := by
      calc
        |u y - 1| ≤ |u y| + |1| := abs_sub (u y) 1
        _ = u y + 1 := by rw [abs_of_nonneg (hu_nonneg y), abs_one]
        _ ≤ bHigh + 1 := by linarith [hu_le y]
    calc
      (|u y - 1| * ‖y - m‖) * g y = |u y - 1| * (‖y - m‖ * g y) := by ring
      _ ≤ (bHigh + 1) * (‖y - m‖ * g y) :=
            mul_le_mul_of_nonneg_right habs (mul_nonneg (norm_nonneg _) (hg_nonneg y))
  set A := ∫ y, (u y - 1) ^ 2 * g y ∂volume
  set B := ∫ y, (|u y - 1| * ‖y - m‖) * g y ∂volume
  set C := ∫ y, ‖y - m‖ ^ 2 * g y ∂volume
  have hA_nn : 0 ≤ A := integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hg_nonneg y)
  have hC_nn : 0 ≤ C := integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hg_nonneg y)
  have hquad (t : ℝ) : 0 ≤ A * t ^ 2 + (2 * B) * t + C := by
    have hnn : 0 ≤ ∫ y, (t * |u y - 1| + ‖y - m‖) ^ 2 * g y ∂volume :=
      integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hg_nonneg y)
    have hrew : (fun y ↦ (t * |u y - 1| + ‖y - m‖) ^ 2 * g y) =
        fun y ↦ (t ^ 2 * ((u y - 1) ^ 2 * g y) + 2 * t * ((|u y - 1| * ‖y - m‖) * g y)) +
          ‖y - m‖ ^ 2 * g y := by
      funext y
      calc
        (t * |u y - 1| + ‖y - m‖) ^ 2 * g y
          = (t ^ 2 * (|u y - 1| ^ 2 * g y) + 2 * t * ((|u y - 1| * ‖y - m‖) * g y)) +
              ‖y - m‖ ^ 2 * g y := by ring
        _ = (t ^ 2 * ((u y - 1) ^ 2 * g y) + 2 * t * ((|u y - 1| * ‖y - m‖) * g y)) +
              ‖y - m‖ ^ 2 * g y := by rw [sq_abs]
    have hadd1 :
        ∫ y, (t ^ 2 * ((u y - 1) ^ 2 * g y) + 2 * t * ((|u y - 1| * ‖y - m‖) * g y)) +
            ‖y - m‖ ^ 2 * g y ∂volume =
          (∫ y, t ^ 2 * ((u y - 1) ^ 2 * g y) +
              2 * t * ((|u y - 1| * ‖y - m‖) * g y) ∂volume) +
            ∫ y, ‖y - m‖ ^ 2 * g y ∂volume :=
      integral_add ((hu2g_int.const_mul (t ^ 2)).add (hu_norm1.const_mul (2 * t))) hsub_m2
    have hadd2 :
        ∫ y, t ^ 2 * ((u y - 1) ^ 2 * g y) + 2 * t * ((|u y - 1| * ‖y - m‖) * g y) ∂volume =
          (∫ y, t ^ 2 * ((u y - 1) ^ 2 * g y) ∂volume) +
            ∫ y, 2 * t * ((|u y - 1| * ‖y - m‖) * g y) ∂volume :=
      integral_add (hu2g_int.const_mul (t ^ 2)) (hu_norm1.const_mul (2 * t))
    rw [hrew, hadd1, hadd2, integral_const_mul, integral_const_mul] at hnn
    linarith
  have hcs : B ^ 2 ≤ A * C := by
    rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
    · have hB0 : B = 0 := by
        by_contra hB_ne
        have hq := hquad (-(C + 1) / (2 * B))
        rw [← hA0] at hq
        have hlin : (0 : ℝ) * (-(C + 1) / (2 * B)) ^ 2 + (2 * B) * (-(C + 1) / (2 * B)) + C =
            -1 := by
          field_simp [hB_ne]
          ring
        linarith
      rw [hB0, ← hA0]
      norm_num
    · have hq := hquad (-B / A)
      have halg : A * (-B / A) ^ 2 + (2 * B) * (-B / A) + C = C - B ^ 2 / A := by
        field_simp [hA_pos.ne']
        ring
      rw [halg, sub_nonneg, div_le_iff₀ hA_pos] at hq
      linarith [mul_comm C A]
  have hsq1 : ‖weightedConsensusPoint E α g - m‖ ^ 2 ≤ B ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm1 2
  calc
    ‖weightedConsensusPoint E α g - m‖ ^ 2 ≤ B ^ 2 := hsq1
    _ ≤ A * C := hcs
    _ ≤ (bHigh - 1) * C := mul_le_mul_of_nonneg_right hu2g_integral_le hC_nn

/-- Sharp integrated follower deviation bound around the consensus point `xHat`:
`∫ ‖xHat - x‖^2 f₀(x) dx ≤ gibbsUpperFactor α eMin eMax * (V + ρ₀ ρ₁ ‖M₀ - M₁‖^2)`. -/
theorem integral_norm_weightedConsensusPoint_sub_sq_f₀_le {d : ℕ}
    {E f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ} {α ρ₀ ρ₁ eMin eMax : ℝ}
    (hα : 0 ≤ α) (hE_meas : Measurable E) (hnorm : IsNormalizedTwoSpecies f₀ f₁ ρ₀ ρ₁)
    (hE_low : ∀ x, eMin ≤ E x) (hE_high : ∀ x, E x ≤ eMax)
    (hm1₀ : Integrable (fun x ↦ ‖x‖ * f₀ x) volume)
    (hm1₁ : Integrable (fun x ↦ ‖x‖ * f₁ x) volume)
    (hm2₀ : Integrable (fun x ↦ ‖x‖ ^ 2 * f₀ x) volume)
    (hm2₁ : Integrable (fun x ↦ ‖x‖ ^ 2 * f₁ x) volume) :
    ∫ x, ‖weightedConsensusPoint E α (totalDensity f₀ f₁) - x‖ ^ 2 * f₀ x ∂volume ≤
      gibbsUpperFactor α eMin eMax *
        (totalSubpopVariance ρ₀ ρ₁ f₀ f₁ +
          ρ₀ * ρ₁ * ‖normFirstMoment ρ₀ f₀ - normFirstMoment ρ₁ f₁‖ ^ 2) := by
  set g := totalDensity f₀ f₁
  set xHat := weightedConsensusPoint E α g
  set m := totalFirstMoment f₀ f₁
  set bHigh := gibbsUpperFactor α eMin eMax
  have hm1_g : Integrable (fun x ↦ ‖x‖ * g x) volume := by
    have h1 : (fun x ↦ ‖x‖ * g x) = fun x ↦ ‖x‖ * f₀ x + ‖x‖ * f₁ x := by
      funext x; rw [show g x = totalDensity f₀ f₁ x from rfl, totalDensity_def]; ring
    rw [h1]; exact hm1₀.add hm1₁
  have hm2_g : Integrable (fun x ↦ ‖x‖ ^ 2 * g x) volume := by
    have h1 : (fun x ↦ ‖x‖ ^ 2 * g x) = fun x ↦ ‖x‖ ^ 2 * f₀ x + ‖x‖ ^ 2 * f₁ x := by
      funext x; rw [show g x = totalDensity f₀ f₁ x from rfl, totalDensity_def]; ring
    rw [h1]; exact hm2₀.add hm2₁
  have hint_f₀ : Integrable (fun x ↦ ‖xHat - x‖ ^ 2 * f₀ x) volume := by
    have hrew : (fun x ↦ ‖xHat - x‖ ^ 2 * f₀ x) = fun x ↦ ‖x - xHat‖ ^ 2 * f₀ x := by
      funext x; rw [norm_sub_rev]
    rw [hrew]
    exact integrable_norm_sub_sq_mul hnorm.f₀_nonneg hnorm.integrable_f₀ hm2₀ xHat
  have hint_g : Integrable (fun x ↦ ‖xHat - x‖ ^ 2 * g x) volume := by
    have hrew : (fun x ↦ ‖xHat - x‖ ^ 2 * g x) = fun x ↦ ‖x - xHat‖ ^ 2 * g x := by
      funext x; rw [norm_sub_rev]
    rw [hrew]
    exact integrable_norm_sub_sq_mul hnorm.totalDensity_nonneg hnorm.integrable_totalDensity
      hm2_g xHat
  have hf₀_le_g :
      ∫ x, ‖xHat - x‖ ^ 2 * f₀ x ∂volume ≤ ∫ x, ‖xHat - x‖ ^ 2 * g x ∂volume :=
    integral_mono hint_f₀ hint_g fun x ↦
      mul_le_mul_of_nonneg_left (hnorm.f₀_le_totalDensity x) (sq_nonneg _)
  have hg_eq :
      ∫ x, ‖xHat - x‖ ^ 2 * g x ∂volume = totalPopVariance f₀ f₁ + ‖xHat - m‖ ^ 2 := by
    have hrew : (fun x ↦ ‖xHat - x‖ ^ 2 * g x) = fun x ↦ ‖x - xHat‖ ^ 2 * g x := by
      funext x; rw [norm_sub_rev]
    rw [hrew, integral_norm_sub_sq_totalDensity hnorm hm1₀ hm1₁ hm2₀ hm2₁ xHat, norm_sub_rev]
  have hm_g : firstMoment g = m := by
    rw [firstMoment_def, ← totalFirstMoment_eq_integral_totalDensity hnorm hm1₀ hm1₁]
  have hxHat_bound : ‖xHat - m‖ ^ 2 ≤ (bHigh - 1) * totalPopVariance f₀ f₁ := by
    have hmean := norm_weightedConsensusPoint_sub_mean_sq_le hα hE_meas hnorm.totalDensity_nonneg
      hnorm.integrable_totalDensity hnorm.mass_totalDensity_eq_one hE_low hE_high hm1_g hm2_g
    rw [hm_g, ← totalPopVariance_def] at hmean
    exact hmean
  calc
    ∫ x, ‖xHat - x‖ ^ 2 * f₀ x ∂volume ≤ ∫ x, ‖xHat - x‖ ^ 2 * g x ∂volume := hf₀_le_g
    _ = totalPopVariance f₀ f₁ + ‖xHat - m‖ ^ 2 := hg_eq
    _ ≤ totalPopVariance f₀ f₁ + (bHigh - 1) * totalPopVariance f₀ f₁ := by
          linarith [hxHat_bound]
    _ = bHigh * totalPopVariance f₀ f₁ := by ring
    _ = bHigh * (totalSubpopVariance ρ₀ ρ₁ f₀ f₁ +
          ρ₀ * ρ₁ * ‖normFirstMoment ρ₀ f₀ - normFirstMoment ρ₁ f₁‖ ^ 2) := by
          rw [totalPopVariance_eq_totalSubpopVariance_add hnorm hm1₀ hm1₁ hm2₀ hm2₁]

end Papers.arxiv_2306_09199
