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

public import Papers.arxiv_2306_09199.Convergence

/-!
# Gibbs Partition Lower-Bound Differential Inequality (Section 4.2)

This module proves the weak-form `Ici 0` differential inequality for the squared Gibbs partition
function `M_α(t)^2` in Section 4.2 of Giacomo Albi, Federica Ferrarese, and Claudia Totzeck,
*Kinetic based optimization enhanced by genetic dynamics* (`arXiv:2306.09199v2`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **$L^1$ and $L^2$ consensus-point deviation bounds**: `norm_sub_weightedConsensusPoint_le_l1`,
   `norm_sub_weightedConsensusPoint_sq_le_l2`, and `double_l1_integral_totalDensity_le`.
2. **Weak-form differential inequality (`gibbsPartition_sq_deriv_lower`)**: derives the `Ici 0`
   lower bound `(M_α^2)'(t) ≥ -(A₁ √(VW(t)) + A₂ VW(t))` from `IsMeanFieldGCBOSolution` and
   `HasGibbsPartitionWeakEvolution`.

## Main declarations

- `Papers.arxiv_2306_09199.gibbsPartition_sq_deriv_lower`: weak-form `Ici 0` lower bound on
  the time derivative of `M_α(t)^2` (`(\ref{eq:proof_Malpha})`–`(\ref{eq:M_alpha3})`).

## Source correspondence

- Proposition 2 (`\label{prop:2}`, Equations `(\ref{eq:proof_Malpha})`–`(\ref{eq:M_alpha3})`)
  (`AFT_arxiv.tex`, Section 4.2).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2306_09199

private lemma integrable_norm_sub_mul {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg_int : Integrable g volume)
    (hm1 : Integrable (fun y ↦ ‖y‖ * g y) volume) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ ‖y - x‖ * g y) volume := by
  refine (hm1.add (hg_int.const_mul ‖x‖)).mono'
    (((continuous_norm.comp (continuous_id.sub continuous_const)).aestronglyMeasurable).mul
      hg_int.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hg_nonneg y))]
  have := mul_le_mul_of_nonneg_right (norm_sub_le y x) (hg_nonneg y)
  linarith [mul_comm ‖x‖ (g y)]

private lemma norm_sub_weightedConsensusPoint_le_l1 {d : ℕ}
    {E g : EuclideanSpace ℝ (Fin d) → ℝ} {α eMin : ℝ}
    (hα : 0 ≤ α) (hE_meas : Measurable E) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g volume) (hE_low : ∀ x, eMin ≤ E x)
    (hM_pos : 0 < gibbsPartition E α g)
    (hm1 : Integrable (fun y ↦ ‖y‖ * g y) volume) (x : EuclideanSpace ℝ (Fin d)) :
    ‖weightedConsensusPoint E α g - x‖ ≤
      (Real.exp (-α * eMin) / gibbsPartition E α g) * ∫ y, ‖y - x‖ * g y ∂volume := by
  set Z := gibbsPartition E α g
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ Real.exp (-α * E y) * g y
  have hw_nonneg (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ w y :=
    mul_nonneg (Real.exp_nonneg _) (hg_nonneg y)
  have hw_int : Integrable w volume := integrable_gibbsWeight hα hE_meas hg_nonneg hg_int hE_low
  have hw_le (y : EuclideanSpace ℝ (Fin d)) : w y ≤ Real.exp (-α * eMin) * g y :=
    mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hE_low y) (neg_nonpos.mpr hα)))
      (hg_nonneg y)
  have hsub_m1 := integrable_norm_sub_mul hg_nonneg hg_int hm1 x
  have hw_vec : Integrable (fun y ↦ w y • y) volume := by
    refine (hm1.const_mul (Real.exp (-α * eMin))).mono'
      (hw_int.aestronglyMeasurable.smul aestronglyMeasurable_id) (ae_of_all _ fun y ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg y), mul_comm ‖y‖ (g y), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw_le y) (norm_nonneg y)
  have hw_norm1 : Integrable (fun y ↦ w y * ‖y - x‖) volume := by
    refine (hsub_m1.const_mul (Real.exp (-α * eMin))).mono'
      (hw_int.aestronglyMeasurable.mul
        (continuous_norm.comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_nonneg y) (norm_nonneg _)),
      mul_comm ‖y - x‖ (g y), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw_le y) (norm_nonneg _)
  have hdiff : weightedConsensusPoint E α g - x = Z⁻¹ • ∫ y, w y • (y - x) ∂volume := by
    have hrew : (fun y ↦ w y • (y - x)) = fun y ↦ w y • y - w y • x := funext fun y ↦ smul_sub _ _ _
    have hZ_eq : (∫ y, w y ∂volume) = Z := rfl
    rw [weightedConsensusPoint_def, hrew, integral_sub hw_vec (hw_int.smul_const x),
      integral_smul_const, smul_sub, smul_smul, hZ_eq, inv_mul_cancel₀ hM_pos.ne', one_smul]
  have hnorm1 : ‖weightedConsensusPoint E α g - x‖ ≤ Z⁻¹ * ∫ y, w y * ‖y - x‖ ∂volume := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hM_pos.le)
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg y)]
  have hnum_le :
      ∫ y, w y * ‖y - x‖ ∂volume ≤ Real.exp (-α * eMin) * ∫ y, ‖y - x‖ * g y ∂volume := by
    calc
      ∫ y, w y * ‖y - x‖ ∂volume
        ≤ ∫ y, Real.exp (-α * eMin) * (‖y - x‖ * g y) ∂volume := by
            refine integral_mono hw_norm1 (hsub_m1.const_mul _) fun y ↦ ?_
            have : Real.exp (-α * eMin) * (‖y - x‖ * g y) =
                (Real.exp (-α * eMin) * g y) * ‖y - x‖ := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right (hw_le y) (norm_nonneg _)
      _ = Real.exp (-α * eMin) * ∫ y, ‖y - x‖ * g y ∂volume := integral_const_mul _ _
  calc
    ‖weightedConsensusPoint E α g - x‖
      ≤ Z⁻¹ * ∫ y, w y * ‖y - x‖ ∂volume := hnorm1
    _ ≤ Z⁻¹ * (Real.exp (-α * eMin) * ∫ y, ‖y - x‖ * g y ∂volume) :=
          mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.mpr hM_pos.le)
    _ = (Real.exp (-α * eMin) / Z) * ∫ y, ‖y - x‖ * g y ∂volume := by ring

private lemma norm_sub_weightedConsensusPoint_sq_le_l2 {d : ℕ}
    {E g : EuclideanSpace ℝ (Fin d) → ℝ} {α eMin : ℝ}
    (hα : 0 ≤ α) (hE_meas : Measurable E) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g volume) (hE_low : ∀ x, eMin ≤ E x)
    (hM_pos : 0 < gibbsPartition E α g)
    (hm1 : Integrable (fun y ↦ ‖y‖ * g y) volume)
    (hm2 : Integrable (fun y ↦ ‖y‖ ^ 2 * g y) volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖weightedConsensusPoint E α g - x‖ ^ 2 ≤
      (Real.exp (-α * eMin) / gibbsPartition E α g) * ∫ y, ‖y - x‖ ^ 2 * g y ∂volume := by
  set Z := gibbsPartition E α g
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ Real.exp (-α * E y) * g y
  have hw_nonneg (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ w y :=
    mul_nonneg (Real.exp_nonneg _) (hg_nonneg y)
  have hw_int : Integrable w volume := integrable_gibbsWeight hα hE_meas hg_nonneg hg_int hE_low
  have hw_le (y : EuclideanSpace ℝ (Fin d)) : w y ≤ Real.exp (-α * eMin) * g y :=
    mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hE_low y) (neg_nonpos.mpr hα)))
      (hg_nonneg y)
  have hsub_m1 := integrable_norm_sub_mul hg_nonneg hg_int hm1 x
  have hsub_m2 := integrable_norm_sub_sq_mul hg_nonneg hg_int hm2 x
  have hw_vec : Integrable (fun y ↦ w y • y) volume := by
    refine (hm1.const_mul (Real.exp (-α * eMin))).mono'
      (hw_int.aestronglyMeasurable.smul aestronglyMeasurable_id) (ae_of_all _ fun y ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg y), mul_comm ‖y‖ (g y), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw_le y) (norm_nonneg y)
  have hw_norm1 : Integrable (fun y ↦ w y * ‖y - x‖) volume := by
    refine (hsub_m1.const_mul (Real.exp (-α * eMin))).mono'
      (hw_int.aestronglyMeasurable.mul
        (continuous_norm.comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_nonneg y) (norm_nonneg _)),
      mul_comm ‖y - x‖ (g y), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw_le y) (norm_nonneg _)
  have hw_norm2 : Integrable (fun y ↦ w y * ‖y - x‖ ^ 2) volume := by
    refine (hsub_m2.const_mul (Real.exp (-α * eMin))).mono'
      (hw_int.aestronglyMeasurable.mul
        ((continuous_norm.comp
          (continuous_id.sub continuous_const)).pow 2).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_nonneg y) (sq_nonneg _)),
      mul_comm (‖y - x‖ ^ 2) (g y), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw_le y) (sq_nonneg _)
  have hdiff : weightedConsensusPoint E α g - x = Z⁻¹ • ∫ y, w y • (y - x) ∂volume := by
    have hrew : (fun y ↦ w y • (y - x)) = fun y ↦ w y • y - w y • x := funext fun y ↦ smul_sub _ _ _
    have hZ_eq : (∫ y, w y ∂volume) = Z := rfl
    rw [weightedConsensusPoint_def, hrew, integral_sub hw_vec (hw_int.smul_const x),
      integral_smul_const, smul_sub, smul_smul, hZ_eq, inv_mul_cancel₀ hM_pos.ne', one_smul]
  have hnorm1 : ‖weightedConsensusPoint E α g - x‖ ≤ Z⁻¹ * ∫ y, w y * ‖y - x‖ ∂volume := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hM_pos.le)
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg y)]
  have hcs : (∫ y, w y * ‖y - x‖ ∂volume) ^ 2 ≤ Z * ∫ y, w y * ‖y - x‖ ^ 2 ∂volume := by
    set B := ∫ y, w y * ‖y - x‖ ∂volume
    have hexp :
        ∫ y, w y * (-B + Z * ‖y - x‖) ^ 2 ∂volume =
          Z ^ 2 * (∫ y, w y * ‖y - x‖ ^ 2 ∂volume) - Z * B ^ 2 := by
      have h1 : (fun y ↦ w y * (-B + Z * ‖y - x‖) ^ 2) =
          fun y ↦ (B ^ 2 * w y - 2 * B * Z * (w y * ‖y - x‖)) +
            Z ^ 2 * (w y * ‖y - x‖ ^ 2) := by
        funext y; ring
      have hadd1 := integral_add
        (f := fun y ↦ B ^ 2 * w y - 2 * B * Z * (w y * ‖y - x‖))
        (g := fun y ↦ Z ^ 2 * (w y * ‖y - x‖ ^ 2))
        ((hw_int.const_mul (B ^ 2)).sub (hw_norm1.const_mul (2 * B * Z)))
        (hw_norm2.const_mul (Z ^ 2))
      have hsub1 := integral_sub
        (f := fun y ↦ B ^ 2 * w y)
        (g := fun y ↦ 2 * B * Z * (w y * ‖y - x‖))
        (hw_int.const_mul (B ^ 2)) (hw_norm1.const_mul (2 * B * Z))
      have hZ_eq : (∫ y, w y ∂volume) = Z := rfl
      rw [h1, hadd1, hsub1, integral_const_mul, integral_const_mul, integral_const_mul, hZ_eq]
      dsimp only [B]; ring
    have hq : 0 ≤ ∫ y, w y * (-B + Z * ‖y - x‖) ^ 2 ∂volume :=
      integral_nonneg fun y ↦ mul_nonneg (hw_nonneg y) (sq_nonneg _)
    rw [hexp] at hq
    nlinarith [hM_pos]
  have hnum2_le :
      ∫ y, w y * ‖y - x‖ ^ 2 ∂volume ≤ Real.exp (-α * eMin) * ∫ y, ‖y - x‖ ^ 2 * g y ∂volume := by
    calc
      ∫ y, w y * ‖y - x‖ ^ 2 ∂volume
        ≤ ∫ y, Real.exp (-α * eMin) * (‖y - x‖ ^ 2 * g y) ∂volume := by
            refine integral_mono hw_norm2 (hsub_m2.const_mul _) fun y ↦ ?_
            have : Real.exp (-α * eMin) * (‖y - x‖ ^ 2 * g y) =
                (Real.exp (-α * eMin) * g y) * ‖y - x‖ ^ 2 := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right (hw_le y) (sq_nonneg _)
      _ = Real.exp (-α * eMin) * ∫ y, ‖y - x‖ ^ 2 * g y ∂volume := integral_const_mul _ _
  have hnorm_sq : ‖weightedConsensusPoint E α g - x‖ ^ 2 ≤
      (Z⁻¹ * ∫ y, w y * ‖y - x‖ ∂volume) ^ 2 := by
    have hnn : 0 ≤ ‖weightedConsensusPoint E α g - x‖ := norm_nonneg _
    nlinarith
  calc
    ‖weightedConsensusPoint E α g - x‖ ^ 2
      ≤ (Z⁻¹ * ∫ y, w y * ‖y - x‖ ∂volume) ^ 2 := hnorm_sq
    _ = Z⁻¹ ^ 2 * (∫ y, w y * ‖y - x‖ ∂volume) ^ 2 := by ring
    _ ≤ Z⁻¹ ^ 2 * (Z * ∫ y, w y * ‖y - x‖ ^ 2 ∂volume) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = Z⁻¹ * ∫ y, w y * ‖y - x‖ ^ 2 ∂volume := by
          field_simp [hM_pos.ne']
    _ ≤ Z⁻¹ * (Real.exp (-α * eMin) * ∫ y, ‖y - x‖ ^ 2 * g y ∂volume) :=
          mul_le_mul_of_nonneg_left hnum2_le (inv_nonneg.mpr hM_pos.le)
    _ = (Real.exp (-α * eMin) / Z) * ∫ y, ‖y - x‖ ^ 2 * g y ∂volume := by ring

private lemma integral_norm_sub_mul_le_sqrt {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg_int : Integrable g volume) (hg_mass : ∫ x, g x ∂volume = 1)
    (hm1 : Integrable (fun y ↦ ‖y‖ * g y) volume)
    (hm2 : Integrable (fun y ↦ ‖y‖ ^ 2 * g y) volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y, ‖y - x‖ * g y ∂volume ≤ Real.sqrt (∫ y, ‖y - x‖ ^ 2 * g y ∂volume) := by
  have hsub1 := integrable_norm_sub_mul hg_nonneg hg_int hm1 x
  have hsub2 := integrable_norm_sub_sq_mul hg_nonneg hg_int hm2 x
  set B := ∫ y, ‖y - x‖ * g y ∂volume
  have hexp :
      ∫ y, g y * (-B + ‖y - x‖) ^ 2 ∂volume =
        (∫ y, ‖y - x‖ ^ 2 * g y ∂volume) - B ^ 2 := by
    have h1 : (fun y ↦ g y * (-B + ‖y - x‖) ^ 2) =
        fun y ↦ (B ^ 2 * g y - 2 * B * (‖y - x‖ * g y)) + ‖y - x‖ ^ 2 * g y := by
      funext y; ring
    have hadd1 := integral_add
      (f := fun y ↦ B ^ 2 * g y - 2 * B * (‖y - x‖ * g y))
      (g := fun y ↦ ‖y - x‖ ^ 2 * g y)
      ((hg_int.const_mul (B ^ 2)).sub (hsub1.const_mul (2 * B))) hsub2
    have hsub1' := integral_sub
      (f := fun y ↦ B ^ 2 * g y)
      (g := fun y ↦ 2 * B * (‖y - x‖ * g y))
      (hg_int.const_mul (B ^ 2)) (hsub1.const_mul (2 * B))
    rw [h1, hadd1, hsub1', integral_const_mul, integral_const_mul, hg_mass]
    dsimp only [B]; ring
  have hq : 0 ≤ ∫ y, g y * (-B + ‖y - x‖) ^ 2 ∂volume :=
    integral_nonneg fun y ↦ mul_nonneg (hg_nonneg y) (sq_nonneg _)
  rw [hexp] at hq
  have hsum_nn : 0 ≤ ∫ y, ‖y - x‖ ^ 2 * g y ∂volume :=
    integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hg_nonneg y)
  have hsq : B ^ 2 ≤ (Real.sqrt (∫ y, ‖y - x‖ ^ 2 * g y ∂volume)) ^ 2 := by
    rw [Real.sq_sqrt hsum_nn]; linarith
  nlinarith [Real.sqrt_nonneg (∫ y, ‖y - x‖ ^ 2 * g y ∂volume)]

private lemma integrable_sqrt_popVar_mul {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g volume) (hm1_g : Integrable (fun x ↦ ‖x‖ * g x) volume)
    (V : ℝ) (hV_nn : 0 ≤ V) (m : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ Real.sqrt (V + ‖x - m‖ ^ 2) * g x) volume := by
  have hdom : Integrable (fun x ↦ (Real.sqrt V + ‖x‖ + ‖m‖) * g x) volume := by
    have h1 : (fun x ↦ (Real.sqrt V + ‖x‖ + ‖m‖) * g x) =
        fun x ↦ (Real.sqrt V + ‖m‖) * g x + ‖x‖ * g x := by funext x; ring
    rw [h1]
    exact (hg_int.const_mul _).add hm1_g
  have hmeas : AEStronglyMeasurable (fun x ↦ Real.sqrt (V + ‖x - m‖ ^ 2) * g x) volume :=
    ((Real.continuous_sqrt.comp (continuous_const.add
      ((continuous_norm.comp
        (continuous_id.sub continuous_const)).pow 2))).aestronglyMeasurable).mul
      hg_int.aestronglyMeasurable
  refine hdom.mono' hmeas (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hg_nonneg x))]
  refine mul_le_mul_of_nonneg_right ?_ (hg_nonneg x)
  have hsq1 : Real.sqrt (V + ‖x - m‖ ^ 2) ≤ Real.sqrt V + Real.sqrt (‖x - m‖ ^ 2) :=
    sqrt_add_le_sqrt_add_sqrt hV_nn (sq_nonneg _)
  rw [Real.sqrt_sq (norm_nonneg _)] at hsq1
  linarith [norm_sub_le x m]

private lemma integrable_double_l1_totalDensity {d : ℕ}
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ₀ ρ₁ : ℝ}
    (hnorm : IsNormalizedTwoSpecies f₀ f₁ ρ₀ ρ₁)
    (hm1₀ : Integrable (fun x ↦ ‖x‖ * f₀ x) volume)
    (hm1₁ : Integrable (fun x ↦ ‖x‖ * f₁ x) volume)
    (hm2₀ : Integrable (fun x ↦ ‖x‖ ^ 2 * f₀ x) volume)
    (hm2₁ : Integrable (fun x ↦ ‖x‖ ^ 2 * f₁ x) volume) :
    let g := totalDensity f₀ f₁
    Integrable (fun x ↦ (∫ y, ‖y - x‖ * g y ∂volume) * g x) volume := by
  set g := totalDensity f₀ f₁
  have hm1_g : Integrable (fun y ↦ ‖y‖ * g y) volume := by
    have h1 : (fun y ↦ ‖y‖ * g y) = fun y ↦ ‖y‖ * f₀ y + ‖y‖ * f₁ y := by
      funext y; dsimp only [g]; rw [totalDensity_def]; ring
    rw [h1]; exact hm1₀.add hm1₁
  have hm2_g : Integrable (fun y ↦ ‖y‖ ^ 2 * g y) volume := by
    have h1 : (fun y ↦ ‖y‖ ^ 2 * g y) = fun y ↦ ‖y‖ ^ 2 * f₀ y + ‖y‖ ^ 2 * f₁ y := by
      funext y; dsimp only [g]; rw [totalDensity_def]; ring
    rw [h1]; exact hm2₀.add hm2₁
  set m := totalFirstMoment f₀ f₁
  have hV_nn : 0 ≤ totalPopVariance f₀ f₁ :=
    integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hnorm.totalDensity_nonneg x)
  have hdom := integrable_sqrt_popVar_mul hnorm.totalDensity_nonneg
    hnorm.integrable_totalDensity hm1_g (totalPopVariance f₀ f₁) hV_nn m
  have hmeas : AEStronglyMeasurable (fun x ↦ (∫ y, ‖y - x‖ * g y ∂volume) * g x) volume := by
    have hint_prod :
        AEStronglyMeasurable (fun x ↦ ∫ y, ‖y - x‖ * g y ∂volume) volume :=
      AEStronglyMeasurable.integral_prod_right'
        (((continuous_norm.comp
          (continuous_snd.sub continuous_fst)).aestronglyMeasurable).mul
          (hnorm.integrable_totalDensity.aestronglyMeasurable.comp_snd))
    exact hint_prod.mul hnorm.integrable_totalDensity.aestronglyMeasurable
  refine hdom.mono' hmeas (ae_of_all _ fun x ↦ ?_)
  have hnn : 0 ≤ ∫ y, ‖y - x‖ * g y ∂volume :=
    integral_nonneg fun y ↦ mul_nonneg (norm_nonneg _) (hnorm.totalDensity_nonneg y)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (hnorm.totalDensity_nonneg x))]
  refine mul_le_mul_of_nonneg_right ?_ (hnorm.totalDensity_nonneg x)
  have hpt := integral_norm_sub_mul_le_sqrt hnorm.totalDensity_nonneg hnorm.integrable_totalDensity
    hnorm.mass_totalDensity_eq_one hm1_g hm2_g x
  rwa [integral_norm_sub_sq_totalDensity hnorm hm1₀ hm1₁ hm2₀ hm2₁ x, norm_sub_rev] at hpt

private lemma double_l1_integral_totalDensity_le {d : ℕ}
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ₀ ρ₁ : ℝ}
    (hnorm : IsNormalizedTwoSpecies f₀ f₁ ρ₀ ρ₁)
    (hm1₀ : Integrable (fun x ↦ ‖x‖ * f₀ x) volume)
    (hm1₁ : Integrable (fun x ↦ ‖x‖ * f₁ x) volume)
    (hm2₀ : Integrable (fun x ↦ ‖x‖ ^ 2 * f₀ x) volume)
    (hm2₁ : Integrable (fun x ↦ ‖x‖ ^ 2 * f₁ x) volume) :
    let g := totalDensity f₀ f₁
    ∫ x, (∫ y, ‖y - x‖ * g y ∂volume) * g x ∂volume ≤
      Real.sqrt 2 *
        Real.sqrt (totalSubpopVariance ρ₀ ρ₁ f₀ f₁ +
          ρ₀ * ρ₁ * ‖normFirstMoment ρ₀ f₀ - normFirstMoment ρ₁ f₁‖ ^ 2) := by
  set g := totalDensity f₀ f₁
  have hm1_g : Integrable (fun y ↦ ‖y‖ * g y) volume := by
    have h1 : (fun y ↦ ‖y‖ * g y) = fun y ↦ ‖y‖ * f₀ y + ‖y‖ * f₁ y := by
      funext y; dsimp only [g]; rw [totalDensity_def]; ring
    rw [h1]; exact hm1₀.add hm1₁
  have hm2_g : Integrable (fun y ↦ ‖y‖ ^ 2 * g y) volume := by
    have h1 : (fun y ↦ ‖y‖ ^ 2 * g y) = fun y ↦ ‖y‖ ^ 2 * f₀ y + ‖y‖ ^ 2 * f₁ y := by
      funext y; dsimp only [g]; rw [totalDensity_def]; ring
    rw [h1]; exact hm2₀.add hm2₁
  have hg_mass : ∫ x, g x ∂volume = 1 := hnorm.mass_totalDensity_eq_one
  set m := totalFirstMoment f₀ f₁
  have hV_nn : 0 ≤ totalPopVariance f₀ f₁ :=
    integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hnorm.totalDensity_nonneg x)
  have hint_phi := integrable_sqrt_popVar_mul hnorm.totalDensity_nonneg
    hnorm.integrable_totalDensity hm1_g (totalPopVariance f₀ f₁) hV_nn m
  have hint_phi_sq :
      Integrable (fun x ↦ (Real.sqrt (totalPopVariance f₀ f₁ + ‖x - m‖ ^ 2)) ^ 2 * g x) volume := by
    have hrew : (fun x ↦ (Real.sqrt (totalPopVariance f₀ f₁ + ‖x - m‖ ^ 2)) ^ 2 * g x) =
        fun x ↦ totalPopVariance f₀ f₁ * g x + ‖x - m‖ ^ 2 * g x := by
      funext x; rw [Real.sq_sqrt (add_nonneg hV_nn (sq_nonneg _))]; ring
    rw [hrew]
    exact (hnorm.integrable_totalDensity.const_mul _).add
      (integrable_norm_sub_sq_mul hnorm.totalDensity_nonneg hnorm.integrable_totalDensity hm2_g m)
  have hmono1 :
      ∫ x, (∫ y, ‖y - x‖ * g y ∂volume) * g x ∂volume ≤
        ∫ x, Real.sqrt (totalPopVariance f₀ f₁ + ‖x - m‖ ^ 2) * g x ∂volume := by
    refine integral_mono (integrable_double_l1_totalDensity hnorm hm1₀ hm1₁ hm2₀ hm2₁)
      hint_phi fun x ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (hnorm.totalDensity_nonneg x)
    have hpt := integral_norm_sub_mul_le_sqrt hnorm.totalDensity_nonneg
      hnorm.integrable_totalDensity hg_mass hm1_g hm2_g x
    rwa [integral_norm_sub_sq_totalDensity hnorm hm1₀ hm1₁ hm2₀ hm2₁ x, norm_sub_rev] at hpt
  have hcs2 :
      (∫ x, Real.sqrt (totalPopVariance f₀ f₁ + ‖x - m‖ ^ 2) * g x ∂volume) ^ 2 ≤
        ∫ x, (Real.sqrt (totalPopVariance f₀ f₁ + ‖x - m‖ ^ 2)) ^ 2 * g x ∂volume := by
    set B := ∫ x, Real.sqrt (totalPopVariance f₀ f₁ + ‖x - m‖ ^ 2) * g x ∂volume
    have hexp :
        ∫ x, g x * (-B + Real.sqrt (totalPopVariance f₀ f₁ + ‖x - m‖ ^ 2)) ^ 2 ∂volume =
          (∫ x, (Real.sqrt (totalPopVariance f₀ f₁ + ‖x - m‖ ^ 2)) ^ 2 * g x ∂volume) - B ^ 2 := by
      have h1 :
          (fun x ↦ g x * (-B + Real.sqrt (totalPopVariance f₀ f₁ + ‖x - m‖ ^ 2)) ^ 2) =
            fun x ↦
              (B ^ 2 * g x - 2 * B * (Real.sqrt (totalPopVariance f₀ f₁ + ‖x - m‖ ^ 2) * g x)) +
                (Real.sqrt (totalPopVariance f₀ f₁ + ‖x - m‖ ^ 2)) ^ 2 * g x := by
        funext x; ring
      have hadd1 := integral_add
        (f := fun x ↦
          B ^ 2 * g x - 2 * B * (Real.sqrt (totalPopVariance f₀ f₁ + ‖x - m‖ ^ 2) * g x))
        (g := fun x ↦ (Real.sqrt (totalPopVariance f₀ f₁ + ‖x - m‖ ^ 2)) ^ 2 * g x)
        ((hnorm.integrable_totalDensity.const_mul (B ^ 2)).sub (hint_phi.const_mul (2 * B)))
        hint_phi_sq
      have hsub1 := integral_sub
        (f := fun x ↦ B ^ 2 * g x)
        (g := fun x ↦ 2 * B * (Real.sqrt (totalPopVariance f₀ f₁ + ‖x - m‖ ^ 2) * g x))
        (hnorm.integrable_totalDensity.const_mul (B ^ 2)) (hint_phi.const_mul (2 * B))
      rw [h1, hadd1, hsub1, integral_const_mul, integral_const_mul, hg_mass]
      dsimp only [B]; ring
    have hq : 0 ≤ ∫ x, g x * (-B + Real.sqrt (totalPopVariance f₀ f₁ + ‖x - m‖ ^ 2)) ^ 2 ∂volume :=
      integral_nonneg fun x ↦ mul_nonneg (hnorm.totalDensity_nonneg x) (sq_nonneg _)
    rw [hexp] at hq
    linarith
  have hsq_eval :
      ∫ x, (Real.sqrt (totalPopVariance f₀ f₁ + ‖x - m‖ ^ 2)) ^ 2 * g x ∂volume =
        2 * (totalSubpopVariance ρ₀ ρ₁ f₀ f₁ +
          ρ₀ * ρ₁ * ‖normFirstMoment ρ₀ f₀ - normFirstMoment ρ₁ f₁‖ ^ 2) := by
    have hrew : (fun x ↦ (Real.sqrt (totalPopVariance f₀ f₁ + ‖x - m‖ ^ 2)) ^ 2 * g x) =
        fun x ↦ totalPopVariance f₀ f₁ * g x + ‖x - m‖ ^ 2 * g x := by
      funext x; rw [Real.sq_sqrt (add_nonneg hV_nn (sq_nonneg _))]; ring
    rw [hrew, integral_add (hnorm.integrable_totalDensity.const_mul _)
      (integrable_norm_sub_sq_mul hnorm.totalDensity_nonneg hnorm.integrable_totalDensity hm2_g m),
      integral_const_mul, hg_mass, mul_one, ← totalPopVariance_def,
      totalPopVariance_eq_totalSubpopVariance_add hnorm hm1₀ hm1₁ hm2₀ hm2₁]
    ring
  have hVW_nn : 0 ≤ totalSubpopVariance ρ₀ ρ₁ f₀ f₁ +
      ρ₀ * ρ₁ * ‖normFirstMoment ρ₀ f₀ - normFirstMoment ρ₁ f₁‖ ^ 2 :=
    add_nonneg (totalSubpopVariance_nonneg ρ₀ ρ₁ hnorm.f₀_nonneg hnorm.f₁_nonneg)
      (mul_nonneg (mul_nonneg hnorm.ρ₀_pos.le hnorm.ρ₁_pos.le) (sq_nonneg _))
  have hlhs_nn : 0 ≤ ∫ x, (∫ y, ‖y - x‖ * g y ∂volume) * g x ∂volume :=
    integral_nonneg fun x ↦ mul_nonneg
      (integral_nonneg fun y ↦ mul_nonneg (norm_nonneg _) (hnorm.totalDensity_nonneg y))
      (hnorm.totalDensity_nonneg x)
  have hsq_final :
      (∫ x, (∫ y, ‖y - x‖ * g y ∂volume) * g x ∂volume) ^ 2 ≤
        (Real.sqrt 2 * Real.sqrt (totalSubpopVariance ρ₀ ρ₁ f₀ f₁ +
          ρ₀ * ρ₁ * ‖normFirstMoment ρ₀ f₀ - normFirstMoment ρ₁ f₁‖ ^ 2)) ^ 2 := by
    have h1 : (∫ x, (∫ y, ‖y - x‖ * g y ∂volume) * g x ∂volume) ^ 2 ≤
        (∫ x, Real.sqrt (totalPopVariance f₀ f₁ + ‖x - m‖ ^ 2) * g x ∂volume) ^ 2 := by nlinarith
    calc
      (∫ x, (∫ y, ‖y - x‖ * g y ∂volume) * g x ∂volume) ^ 2
        ≤ (∫ x, Real.sqrt (totalPopVariance f₀ f₁ + ‖x - m‖ ^ 2) * g x ∂volume) ^ 2 := h1
      _ ≤ ∫ x, (Real.sqrt (totalPopVariance f₀ f₁ + ‖x - m‖ ^ 2)) ^ 2 * g x ∂volume := hcs2
      _ = 2 * (totalSubpopVariance ρ₀ ρ₁ f₀ f₁ +
            ρ₀ * ρ₁ * ‖normFirstMoment ρ₀ f₀ - normFirstMoment ρ₁ f₁‖ ^ 2) := hsq_eval
      _ = (Real.sqrt 2 * Real.sqrt (totalSubpopVariance ρ₀ ρ₁ f₀ f₁ +
            ρ₀ * ρ₁ * ‖normFirstMoment ρ₀ f₀ - normFirstMoment ρ₁ f₁‖ ^ 2)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hVW_nn]
  by_contra hlt
  push Not at hlt
  have hB_nn :
      0 ≤ Real.sqrt 2 * Real.sqrt (totalSubpopVariance ρ₀ ρ₁ f₀ f₁ +
        ρ₀ * ρ₁ * ‖normFirstMoment ρ₀ f₀ - normFirstMoment ρ₁ f₁‖ ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg _)
  have hstrict :
      (Real.sqrt 2 * Real.sqrt (totalSubpopVariance ρ₀ ρ₁ f₀ f₁ +
        ρ₀ * ρ₁ * ‖normFirstMoment ρ₀ f₀ - normFirstMoment ρ₁ f₁‖ ^ 2)) ^ 2 <
      (∫ x, (∫ y, ‖y - x‖ * g y ∂volume) * g x ∂volume) ^ 2 := by nlinarith
  linarith

private lemma abs_integral_exp_fderiv_mul_le {d : ℕ}
    {E f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {α eMin c₁ C : ℝ}
    (hα : 0 ≤ α) (hc₁ : 0 ≤ c₁) (hC : 0 ≤ C)
    (hE_low : ∀ x, eMin ≤ E x) (hE_grad : ∀ x, ‖fderiv ℝ E x‖ ≤ c₁)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x) (hfg : ∀ x, f x ≤ g x)
    (hint_f : Integrable (fun x ↦ Real.exp (-α * E x) * fderiv ℝ E x (v x - x) * f x) volume)
    (hdom_l1 : Integrable (fun x ↦ (∫ y, ‖y - x‖ * g y ∂volume) * g x) volume)
    (hv_bound : ∀ x, ‖v x - x‖ ≤ C * ∫ y, ‖y - x‖ * g y ∂volume) :
    |∫ x, Real.exp (-α * E x) * fderiv ℝ E x (v x - x) * f x ∂volume| ≤
      Real.exp (-α * eMin) * c₁ * C * ∫ x, (∫ y, ‖y - x‖ * g y ∂volume) * g x ∂volume := by
  have h1 :
      |∫ x, Real.exp (-α * E x) * fderiv ℝ E x (v x - x) * f x ∂volume| ≤
        ∫ x, (Real.exp (-α * eMin) * c₁ * C) *
          ((∫ y, ‖y - x‖ * g y ∂volume) * g x) ∂volume := by
    refine (abs_integral_le_integral_abs).trans
      (integral_mono hint_f.abs (hdom_l1.const_mul _) fun x ↦ ?_)
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hf_nn x)]
    have hexp_x : Real.exp (-α * E x) ≤ Real.exp (-α * eMin) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hE_low x) (neg_nonpos.mpr hα))
    have hfd_x : |fderiv ℝ E x (v x - x)| ≤ c₁ * ‖v x - x‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hE_grad x) (norm_nonneg _))
    have hstep1 :
        Real.exp (-α * E x) * |fderiv ℝ E x (v x - x)| ≤
          Real.exp (-α * eMin) * (c₁ * (C * ∫ y, ‖y - x‖ * g y ∂volume)) :=
      mul_le_mul hexp_x (hfd_x.trans (mul_le_mul_of_nonneg_left (hv_bound x) hc₁))
        (abs_nonneg _) (Real.exp_nonneg _)
    calc
      Real.exp (-α * E x) * |fderiv ℝ E x (v x - x)| * f x
        ≤ (Real.exp (-α * eMin) * (c₁ * (C * ∫ y, ‖y - x‖ * g y ∂volume))) * g x :=
            mul_le_mul hstep1 (hfg x) (hf_nn x)
              (mul_nonneg (Real.exp_nonneg _)
                (mul_nonneg hc₁ (mul_nonneg hC
                  (integral_nonneg fun y ↦ mul_nonneg (norm_nonneg _) (hg_nn y)))))
      _ = (Real.exp (-α * eMin) * c₁ * C) * ((∫ y, ‖y - x‖ * g y ∂volume) * g x) := by ring
  rw [integral_const_mul] at h1
  exact h1

/-- Weak-form `Ici 0` differential inequality for `M_α(t)^2` in the proof of Proposition 2
(`(\ref{eq:proof_Malpha})`–`(\ref{eq:M_alpha3})`). -/
theorem gibbsPartition_sq_deriv_lower {d : ℕ} {kind : DiffusionKind}
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {α π_LF π_FL ν_F σ_F c₁ c₂ eMin eMax : ℝ}
    {f₀ f₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsMeanFieldGCBOSolution kind E α π_LF π_FL ν_F ν_F σ_F f₀ f₁)
    (hevol : HasGibbsPartitionWeakEvolution kind E α π_LF π_FL ν_F σ_F f₀ f₁)
    (hE_low : ∀ x, eMin ≤ E x) (hE_high : ∀ x, E x ≤ eMax)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hE_grad : ∀ x, ‖fderiv ℝ E x‖ ≤ c₁)
    (hE_hess : ∀ x, ‖fderiv ℝ (fderiv ℝ E) x‖ ≤ c₂)
    {t : ℝ} (ht : 0 ≤ t) :
    let ρ₀ := stationaryFollowerFraction π_LF π_FL
    let ρ₁ := stationaryLeaderFraction π_LF π_FL
    let VW := totalSubpopVariance ρ₀ ρ₁ (f₀ t) (f₁ t) +
      ρ₀ * ρ₁ * ‖normFirstMoment ρ₀ (f₀ t) - normFirstMoment ρ₁ (f₁ t)‖ ^ 2
    let A₁ := 2 * α * Real.exp (-2 * α * eMin) * (c₁ * Real.sqrt 2 * (2 * ν_F / ρ₁))
    let A₂ := 2 * α * Real.exp (-2 * α * eMin) * (c₂ * σ_F ^ 2 * diffusionDimFactor kind d)
    ∃ dM2 : ℝ,
      HasDerivWithinAt (fun s ↦ (gibbsPartition E α (totalDensity (f₀ s) (f₁ s))) ^ 2)
        dM2 (Ici 0) t ∧
      -(A₁ * Real.sqrt VW + A₂ * VW) ≤ dM2 := by
  set ρ₀ := stationaryFollowerFraction π_LF π_FL
  set ρ₁ := stationaryLeaderFraction π_LF π_FL
  have hρ₁_pos : 0 < ρ₁ := stationaryLeaderFraction_pos hsol.π_LF_pos hsol.π_FL_pos
  let V : ℝ → ℝ := fun s ↦ totalSubpopVariance ρ₀ ρ₁ (f₀ s) (f₁ s)
  let W : ℝ → ℝ := fun s ↦ ‖normFirstMoment ρ₀ (f₀ s) - normFirstMoment ρ₁ (f₁ s)‖ ^ 2
  let VW : ℝ → ℝ := fun s ↦ V s + ρ₀ * ρ₁ * W s
  let M : ℝ → ℝ := fun s ↦ gibbsPartition E α (totalDensity (f₀ s) (f₁ s))
  have hMt_pos : 0 < M t :=
    gibbsPartition_pos hsol.α_pos.le hsol.measurable_E (hsol.normalized t ht).totalDensity_nonneg
      (hsol.normalized t ht).integrable_totalDensity
      (hsol.normalized t ht).mass_totalDensity_eq_one hE_low hE_high
  have hMt_le : M t ≤ Real.exp (-α * eMin) :=
    (gibbsPartition_bounds hsol.α_pos.le hsol.measurable_E
      (hsol.normalized t ht).totalDensity_nonneg
      (hsol.normalized t ht).integrable_totalDensity
      (hsol.normalized t ht).mass_totalDensity_eq_one hE_low hE_high).2
  set A₁ := 2 * α * Real.exp (-2 * α * eMin) * (c₁ * Real.sqrt 2 * (2 * ν_F / ρ₁))
  set A₂ := 2 * α * Real.exp (-2 * α * eMin) * (c₂ * σ_F ^ 2 * diffusionDimFactor kind d)
  obtain ⟨hint_I1, hint_I2a, hint_I2b, hint_I3, hderiv_M⟩ := hevol t ht
  set M₁ := ρ₁⁻¹ • ∫ x, f₁ t x • x ∂volume
  have hM₁_def : normFirstMoment (stationaryLeaderFraction π_LF π_FL) (f₁ t) = M₁ := rfl
  have hρ₁_def : stationaryLeaderFraction π_LF π_FL = ρ₁ := rfl
  rw [hM₁_def, hρ₁_def] at hderiv_M
  refine ⟨_, hderiv_M.pow 2, ?_⟩
  set g := totalDensity (f₀ t) (f₁ t)
  have hnorm_t := hsol.normalized t ht
  have hm1₀_t : Integrable (fun x ↦ ‖x‖ * f₀ t x) volume := by
    simpa only [pow_one] using hsol.integrable_poly_f₀ t ht 1 (by omega)
  have hm1₁_t : Integrable (fun x ↦ ‖x‖ * f₁ t x) volume := by
    simpa only [pow_one] using hsol.integrable_poly_f₁ t ht 1 (by omega)
  have hm2₀_t : Integrable (fun x ↦ ‖x‖ ^ 2 * f₀ t x) volume :=
    hsol.integrable_poly_f₀ t ht 2 (by omega)
  have hm2₁_t : Integrable (fun x ↦ ‖x‖ ^ 2 * f₁ t x) volume :=
    hsol.integrable_poly_f₁ t ht 2 (by omega)
  have hm1_g : Integrable (fun y ↦ ‖y‖ * g y) volume := by
    have h1 : (fun y ↦ ‖y‖ * g y) = fun y ↦ ‖y‖ * f₀ t y + ‖y‖ * f₁ t y := by
      funext y; dsimp only [g]; rw [totalDensity_def]; ring
    rw [h1]; exact hm1₀_t.add hm1₁_t
  have hm2_g : Integrable (fun y ↦ ‖y‖ ^ 2 * g y) volume := by
    have h1 : (fun y ↦ ‖y‖ ^ 2 * g y) = fun y ↦ ‖y‖ ^ 2 * f₀ t y + ‖y‖ ^ 2 * f₁ t y := by
      funext y; dsimp only [g]; rw [totalDensity_def]; ring
    rw [h1]; exact hm2₀_t.add hm2₁_t
  have hexp_ratio : Real.exp (-α * eMin) ≤ Real.exp (-2 * α * eMin) / M t := by
    have hratio_ge : 1 ≤ Real.exp (-α * eMin) / M t := (one_le_div hMt_pos).mpr hMt_le
    calc
      Real.exp (-α * eMin) = Real.exp (-α * eMin) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-α * eMin) * (Real.exp (-α * eMin) / M t) :=
            mul_le_mul_of_nonneg_left hratio_ge (Real.exp_nonneg _)
      _ = (Real.exp (-α * eMin) * Real.exp (-α * eMin)) / M t := by ring
      _ = Real.exp (-2 * α * eMin) / M t := by rw [← Real.exp_add]; congr 2; ring
  have hdouble_l1 := double_l1_integral_totalDensity_le hnorm_t hm1₀_t hm1₁_t hm2₀_t hm2₁_t
  have hdom_l1 := integrable_double_l1_totalDensity hnorm_t hm1₀_t hm1₁_t hm2₀_t hm2₁_t
  have hM₁_sub (x : EuclideanSpace ℝ (Fin d)) :
      ‖M₁ - x‖ ≤ ρ₁⁻¹ * ∫ y, ‖y - x‖ * g y ∂volume := by
    have hsub_m1 := integrable_norm_sub_mul hnorm_t.totalDensity_nonneg
      hnorm_t.integrable_totalDensity hm1_g x
    have hint1_vec : Integrable (fun y ↦ f₁ t y • y) volume :=
      hm1₁_t.mono' (hnorm_t.integrable_f₁.aestronglyMeasurable.smul aestronglyMeasurable_id)
        (ae_of_all _ fun y ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hnorm_t.f₁_nonneg y), mul_comm])
    have hM₁_eq : M₁ - x = ρ₁⁻¹ • ∫ y, f₁ t y • (y - x) ∂volume := by
      have hrew : (fun y ↦ f₁ t y • (y - x)) = fun y ↦ f₁ t y • y - f₁ t y • x :=
        funext fun y ↦ smul_sub _ _ _
      have hm1_mass : ∫ y, f₁ t y ∂volume = ρ₁ := hnorm_t.mass_f₁_eq
      rw [hrew, integral_sub hint1_vec (hnorm_t.integrable_f₁.smul_const x),
        integral_smul_const, hm1_mass, smul_sub, smul_smul,
        inv_mul_cancel₀ hρ₁_pos.ne', one_smul]
    rw [hM₁_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ₁_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hρ₁_pos.le)
    have hnorm_le : ‖∫ y, f₁ t y • (y - x) ∂volume‖ ≤ ∫ y, ‖y - x‖ * f₁ t y ∂volume := by
      refine (norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
      dsimp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hnorm_t.f₁_nonneg y), mul_comm]
    have hf₁_le_g (y : EuclideanSpace ℝ (Fin d)) : f₁ t y ≤ g y := by
      dsimp only [g]; rw [totalDensity_def]; linarith [hnorm_t.f₀_nonneg y]
    have hf₁_dom : Integrable (fun y ↦ ‖y - x‖ * f₁ t y) volume := by
      refine hsub_m1.mono'
        (((continuous_norm.comp (continuous_id.sub continuous_const)).aestronglyMeasurable).mul
          hnorm_t.integrable_f₁.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hnorm_t.f₁_nonneg y))]
      exact mul_le_mul_of_nonneg_left (hf₁_le_g y) (norm_nonneg _)
    refine hnorm_le.trans (integral_mono hf₁_dom hsub_m1 fun y ↦ ?_)
    exact mul_le_mul_of_nonneg_left (hf₁_le_g y) (norm_nonneg _)
  have hf₀_le (x : EuclideanSpace ℝ (Fin d)) : f₀ t x ≤ g x := by
    dsimp only [g]; rw [totalDensity_def]; linarith [hnorm_t.f₁_nonneg x]
  have hf₁_le (x : EuclideanSpace ℝ (Fin d)) : f₁ t x ≤ g x := by
    dsimp only [g]; rw [totalDensity_def]; linarith [hnorm_t.f₀_nonneg x]
  have hI1_abs :
      |∫ x, Real.exp (-α * E x) * fderiv ℝ E x (M₁ - x) * f₀ t x ∂volume| ≤
        Real.exp (-α * eMin) * c₁ * ρ₁⁻¹ * (Real.sqrt 2 * Real.sqrt (VW t)) :=
    (abs_integral_exp_fderiv_mul_le hsol.α_pos.le hc₁ (inv_nonneg.mpr hρ₁_pos.le)
      hE_low hE_grad hnorm_t.f₀_nonneg hnorm_t.totalDensity_nonneg hf₀_le
      hint_I1 hdom_l1 hM₁_sub).trans
      (mul_le_mul_of_nonneg_left hdouble_l1
        (mul_nonneg (mul_nonneg (Real.exp_nonneg _) hc₁) (inv_nonneg.mpr hρ₁_pos.le)))
  set xHat := weightedConsensusPoint E α g
  have hI3_abs :
      |∫ x, Real.exp (-α * E x) * fderiv ℝ E x (xHat - x) * f₁ t x ∂volume| ≤
        Real.exp (-α * eMin) * c₁ * (Real.exp (-α * eMin) / M t) *
          (Real.sqrt 2 * Real.sqrt (VW t)) :=
    (abs_integral_exp_fderiv_mul_le hsol.α_pos.le hc₁ (div_nonneg (Real.exp_nonneg _) hMt_pos.le)
      hE_low hE_grad hnorm_t.f₁_nonneg hnorm_t.totalDensity_nonneg hf₁_le
      hint_I3 hdom_l1 (fun x ↦ norm_sub_weightedConsensusPoint_le_l1 hsol.α_pos.le
        hsol.measurable_E hnorm_t.totalDensity_nonneg hnorm_t.integrable_totalDensity
        hE_low hMt_pos hm1_g x)).trans
      (mul_le_mul_of_nonneg_left hdouble_l1
        (mul_nonneg (mul_nonneg (Real.exp_nonneg _) hc₁)
          (div_nonneg (Real.exp_nonneg _) hMt_pos.le)))
  let col : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun i x ↦
    WithLp.toLp 2 (diffusionMatrix kind (xHat - x) *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp)
  have hI2b_nonneg :
      0 ≤ (σ_F ^ 2 / 2) * α ^ 2 * ∫ x, Real.exp (-α * E x) *
        (∑ i : Fin d, (fderiv ℝ E x (col i x)) ^ 2) * f₀ t x ∂volume :=
    mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg σ_F) zero_le_two) (sq_nonneg _))
      (integral_nonneg fun x ↦ mul_nonneg (mul_nonneg (Real.exp_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (hnorm_t.f₀_nonneg x))
  have houter_rew : (fun x ↦ (∫ y, ‖y - x‖ ^ 2 * g y ∂volume) * g x) =
      fun x ↦ totalPopVariance (f₀ t) (f₁ t) * g x +
        ‖x - totalFirstMoment (f₀ t) (f₁ t)‖ ^ 2 * g x := by
    funext x
    rw [integral_norm_sub_sq_totalDensity hnorm_t hm1₀_t hm1₁_t hm2₀_t hm2₁_t x, norm_sub_rev]
    ring
  have hint_outer : Integrable (fun x ↦ (∫ y, ‖y - x‖ ^ 2 * g y ∂volume) * g x) volume := by
    rw [houter_rew]
    exact (hnorm_t.integrable_totalDensity.const_mul _).add
      (integrable_norm_sub_sq_mul hnorm_t.totalDensity_nonneg
        hnorm_t.integrable_totalDensity hm2_g _)
  have hint_outer_val :
      ∫ x, (∫ y, ‖y - x‖ ^ 2 * g y ∂volume) * g x ∂volume = 2 * VW t := by
    rw [houter_rew, integral_add (hnorm_t.integrable_totalDensity.const_mul _)
      (integrable_norm_sub_sq_mul hnorm_t.totalDensity_nonneg
        hnorm_t.integrable_totalDensity hm2_g _),
      integral_const_mul, ← speciesMass_def, hnorm_t.mass_totalDensity_eq_one, mul_one,
      ← totalPopVariance_def,
      totalPopVariance_eq_totalSubpopVariance_add hnorm_t hm1₀_t hm1₁_t hm2₀_t hm2₁_t]
    dsimp only [VW, V, W]; ring
  have hI2a_abs :
      |∫ x, Real.exp (-α * E x) *
          (∑ i : Fin d, fderiv ℝ (fderiv ℝ E) x (col i x) (col i x)) * f₀ t x ∂volume| ≤
        Real.exp (-α * eMin) * c₂ * diffusionDimFactor kind d *
          (Real.exp (-α * eMin) / M t) * (2 * VW t) := by
    have h1 :
        |∫ x, Real.exp (-α * E x) *
            (∑ i : Fin d, fderiv ℝ (fderiv ℝ E) x (col i x) (col i x)) * f₀ t x ∂volume| ≤
          ∫ x, (Real.exp (-α * eMin) * c₂ * diffusionDimFactor kind d *
            (Real.exp (-α * eMin) / M t)) *
              ((∫ y, ‖y - x‖ ^ 2 * g y ∂volume) * g x) ∂volume := by
      refine (abs_integral_le_integral_abs).trans
        (integral_mono hint_I2a.abs (hint_outer.const_mul _) fun x ↦ ?_)
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hnorm_t.f₀_nonneg x)]
      have hexp_x : Real.exp (-α * E x) ≤ Real.exp (-α * eMin) :=
        Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left (hE_low x) (neg_nonpos.mpr hsol.α_pos.le))
      have hsum_le :
          |∑ i : Fin d, fderiv ℝ (fderiv ℝ E) x (col i x) (col i x)| ≤
            c₂ * diffusionDimFactor kind d * ‖xHat - x‖ ^ 2 := by
        calc
          |∑ i : Fin d, fderiv ℝ (fderiv ℝ E) x (col i x) (col i x)|
            ≤ ∑ i : Fin d, |fderiv ℝ (fderiv ℝ E) x (col i x) (col i x)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin d, c₂ * ‖col i x‖ ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have hb1 : |fderiv ℝ (fderiv ℝ E) x (col i x) (col i x)| ≤
                    ‖fderiv ℝ (fderiv ℝ E) x (col i x)‖ * ‖col i x‖ :=
                  (Real.norm_eq_abs _).symm.trans_le (ContinuousLinearMap.le_opNorm _ _)
                have hb2 : ‖fderiv ℝ (fderiv ℝ E) x (col i x)‖ ≤ c₂ * ‖col i x‖ :=
                  (ContinuousLinearMap.le_opNorm _ _).trans
                    (mul_le_mul_of_nonneg_right (hE_hess x) (norm_nonneg _))
                nlinarith [norm_nonneg (col i x)]
          _ = c₂ * ∑ i : Fin d, ‖col i x‖ ^ 2 := (Finset.mul_sum _ _ _).symm
          _ = c₂ * (diffusionDimFactor kind d * ‖xHat - x‖ ^ 2) := by
                rw [sum_basis_norm_sq_diffusionMatrix]
          _ = c₂ * diffusionDimFactor kind d * ‖xHat - x‖ ^ 2 := by ring
      have hxHat_sq := norm_sub_weightedConsensusPoint_sq_le_l2 hsol.α_pos.le hsol.measurable_E
        hnorm_t.totalDensity_nonneg hnorm_t.integrable_totalDensity hE_low hMt_pos hm1_g hm2_g x
      have hstep1 :
          Real.exp (-α * E x) * |∑ i : Fin d, fderiv ℝ (fderiv ℝ E) x (col i x) (col i x)| ≤
            Real.exp (-α * eMin) * (c₂ * diffusionDimFactor kind d *
              ((Real.exp (-α * eMin) / M t) * ∫ y, ‖y - x‖ ^ 2 * g y ∂volume)) :=
        mul_le_mul hexp_x
          (hsum_le.trans (mul_le_mul_of_nonneg_left hxHat_sq
            (mul_nonneg hc₂ (diffusionDimFactor_nonneg kind d))))
          (abs_nonneg _) (Real.exp_nonneg _)
      calc
        Real.exp (-α * E x) *
            |∑ i : Fin d, fderiv ℝ (fderiv ℝ E) x (col i x) (col i x)| * f₀ t x
          ≤ (Real.exp (-α * eMin) * (c₂ * diffusionDimFactor kind d *
              ((Real.exp (-α * eMin) / M t) * ∫ y, ‖y - x‖ ^ 2 * g y ∂volume))) * g x :=
              mul_le_mul hstep1 (hf₀_le x) (hnorm_t.f₀_nonneg x)
                (mul_nonneg (Real.exp_nonneg _)
                  (mul_nonneg (mul_nonneg hc₂ (diffusionDimFactor_nonneg kind d))
                    (mul_nonneg (div_nonneg (Real.exp_nonneg _) hMt_pos.le)
                      (integral_nonneg fun y ↦
                        mul_nonneg (sq_nonneg _) (hnorm_t.totalDensity_nonneg y)))))
        _ = (Real.exp (-α * eMin) * c₂ * diffusionDimFactor kind d *
              (Real.exp (-α * eMin) / M t)) *
                ((∫ y, ‖y - x‖ ^ 2 * g y ∂volume) * g x) := by ring
    rw [integral_const_mul, hint_outer_val] at h1
    exact h1
  have hI1_term :
      -ν_F * α * (Real.exp (-α * eMin) * c₁ * ρ₁⁻¹ * (Real.sqrt 2 * Real.sqrt (VW t))) ≤
        -ν_F * α * ∫ x, Real.exp (-α * E x) * fderiv ℝ E x (M₁ - x) * f₀ t x ∂volume := by
    have h1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hI1_abs)
      (mul_nonneg hsol.ν_F_nonneg hsol.α_pos.le)
    linarith
  have hI3_term :
      -(ν_F / ρ₁) * α * (Real.exp (-α * eMin) * c₁ * (Real.exp (-α * eMin) / M t) *
          (Real.sqrt 2 * Real.sqrt (VW t))) ≤
        -(ν_F / ρ₁) * α *
          ∫ x, Real.exp (-α * E x) * fderiv ℝ E x (xHat - x) * f₁ t x ∂volume := by
    have h1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hI3_abs)
      (mul_nonneg (div_nonneg hsol.ν_F_nonneg hρ₁_pos.le) hsol.α_pos.le)
    linarith
  have hI2a_term :
      -(σ_F ^ 2 / 2) * α * (Real.exp (-α * eMin) * c₂ * diffusionDimFactor kind d *
          (Real.exp (-α * eMin) / M t) * (2 * VW t)) ≤
        -(σ_F ^ 2 / 2) * α * ∫ x, Real.exp (-α * E x) *
          (∑ i : Fin d, fderiv ℝ (fderiv ℝ E) x (col i x) (col i x)) * f₀ t x ∂volume := by
    have h1 :
        ((σ_F ^ 2 / 2) * α) * ∫ x, Real.exp (-α * E x) *
            (∑ i : Fin d, fderiv ℝ (fderiv ℝ E) x (col i x) (col i x)) * f₀ t x ∂volume ≤
          ((σ_F ^ 2 / 2) * α) * (Real.exp (-α * eMin) * c₂ * diffusionDimFactor kind d *
            (Real.exp (-α * eMin) / M t) * (2 * VW t)) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hI2a_abs)
        (mul_nonneg (div_nonneg (sq_nonneg σ_F) zero_le_two) hsol.α_pos.le)
    linarith
  have hexp2 : Real.exp (-α * eMin) * Real.exp (-α * eMin) = Real.exp (-2 * α * eMin) := by
    rw [← Real.exp_add]; congr 1; ring
  have hI1_upgrade :
      2 * M t * (ν_F * α * (Real.exp (-α * eMin) * c₁ * ρ₁⁻¹ *
        (Real.sqrt 2 * Real.sqrt (VW t)))) ≤
      2 * α * Real.exp (-2 * α * eMin) * c₁ * Real.sqrt 2 * (ν_F / ρ₁) * Real.sqrt (VW t) := by
    have hnn : 0 ≤ 2 * M t * (ν_F * α * (c₁ * ρ₁⁻¹ * (Real.sqrt 2 * Real.sqrt (VW t)))) := by
      have := hsol.ν_F_nonneg; have := hsol.α_pos.le; have := hρ₁_pos.le; positivity
    calc
      2 * M t * (ν_F * α * (Real.exp (-α * eMin) * c₁ * ρ₁⁻¹ *
          (Real.sqrt 2 * Real.sqrt (VW t))))
        = Real.exp (-α * eMin) *
            (2 * M t * (ν_F * α * (c₁ * ρ₁⁻¹ * (Real.sqrt 2 * Real.sqrt (VW t))))) := by ring
      _ ≤ (Real.exp (-2 * α * eMin) / M t) *
            (2 * M t * (ν_F * α * (c₁ * ρ₁⁻¹ * (Real.sqrt 2 * Real.sqrt (VW t))))) :=
            mul_le_mul_of_nonneg_right hexp_ratio hnn
      _ = 2 * α * Real.exp (-2 * α * eMin) * c₁ * Real.sqrt 2 * (ν_F / ρ₁) *
            Real.sqrt (VW t) := by field_simp [hMt_pos.ne', hρ₁_pos.ne']
  have hI3_simp :
      2 * M t * ((ν_F / ρ₁) * α * (Real.exp (-α * eMin) * c₁ * (Real.exp (-α * eMin) / M t) *
        (Real.sqrt 2 * Real.sqrt (VW t)))) =
      2 * α * Real.exp (-2 * α * eMin) * c₁ * Real.sqrt 2 * (ν_F / ρ₁) * Real.sqrt (VW t) := by
    have h1 : 2 * M t * ((ν_F / ρ₁) * α * (Real.exp (-α * eMin) * c₁ *
        (Real.exp (-α * eMin) / M t) * (Real.sqrt 2 * Real.sqrt (VW t)))) =
        2 * α * (Real.exp (-α * eMin) * Real.exp (-α * eMin)) * c₁ * Real.sqrt 2 *
          (ν_F / ρ₁) * Real.sqrt (VW t) := by field_simp [hMt_pos.ne']
    rw [h1, hexp2]
  have hI2a_simp :
      2 * M t * ((σ_F ^ 2 / 2) * α * (Real.exp (-α * eMin) * c₂ * diffusionDimFactor kind d *
        (Real.exp (-α * eMin) / M t) * (2 * VW t))) = A₂ * VW t := by
    have h1 : 2 * M t * ((σ_F ^ 2 / 2) * α * (Real.exp (-α * eMin) * c₂ *
        diffusionDimFactor kind d * (Real.exp (-α * eMin) / M t) * (2 * VW t))) =
        2 * α * (Real.exp (-α * eMin) * Real.exp (-α * eMin)) *
          (c₂ * σ_F ^ 2 * diffusionDimFactor kind d) * VW t := by field_simp [hMt_pos.ne']
    rw [h1, hexp2]
  have hA1_comb :
      2 * α * Real.exp (-2 * α * eMin) * c₁ * Real.sqrt 2 * (ν_F / ρ₁) * Real.sqrt (VW t) +
        2 * α * Real.exp (-2 * α * eMin) * c₁ * Real.sqrt 2 * (ν_F / ρ₁) * Real.sqrt (VW t) =
      A₁ * Real.sqrt (VW t) := by dsimp only [A₁]; ring
  have hM_deriv_bound :
      -(ν_F * α * (Real.exp (-α * eMin) * c₁ * ρ₁⁻¹ * (Real.sqrt 2 * Real.sqrt (VW t))) +
        (σ_F ^ 2 / 2) * α * (Real.exp (-α * eMin) * c₂ * diffusionDimFactor kind d *
          (Real.exp (-α * eMin) / M t) * (2 * VW t)) +
        (ν_F / ρ₁) * α * (Real.exp (-α * eMin) * c₁ * (Real.exp (-α * eMin) / M t) *
          (Real.sqrt 2 * Real.sqrt (VW t)))) ≤
      -ν_F * α * ∫ x, Real.exp (-α * E x) * fderiv ℝ E x (M₁ - x) * f₀ t x ∂volume -
        (σ_F ^ 2 / 2) * α * ∫ x, Real.exp (-α * E x) *
          (∑ i : Fin d, fderiv ℝ (fderiv ℝ E) x (col i x) (col i x)) * f₀ t x ∂volume +
        (σ_F ^ 2 / 2) * α ^ 2 * ∫ x, Real.exp (-α * E x) *
          (∑ i : Fin d, (fderiv ℝ E x (col i x)) ^ 2) * f₀ t x ∂volume -
        (ν_F / ρ₁) * α * ∫ x, Real.exp (-α * E x) *
          fderiv ℝ E x (xHat - x) * f₁ t x ∂volume := by linarith
  have hmul2 := mul_le_mul_of_nonneg_left hM_deriv_bound (by linarith : 0 ≤ 2 * M t)
  have hlhs_ge :
      -(A₁ * Real.sqrt (VW t) + A₂ * VW t) ≤
        2 * M t * -(ν_F * α * (Real.exp (-α * eMin) * c₁ * ρ₁⁻¹ *
          (Real.sqrt 2 * Real.sqrt (VW t))) +
          (σ_F ^ 2 / 2) * α * (Real.exp (-α * eMin) * c₂ * diffusionDimFactor kind d *
            (Real.exp (-α * eMin) / M t) * (2 * VW t)) +
          (ν_F / ρ₁) * α * (Real.exp (-α * eMin) * c₁ * (Real.exp (-α * eMin) / M t) *
            (Real.sqrt 2 * Real.sqrt (VW t)))) := by
    rw [mul_neg, mul_add, mul_add]; linarith
  rw [pow_one (M t)]
  simp only [Nat.cast_ofNat]
  exact hlhs_ge.trans hmul2

end Papers.arxiv_2306_09199
