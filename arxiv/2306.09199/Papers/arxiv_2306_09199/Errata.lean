module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Federica Ferrarese, Claudia
   Totzeck, "Kinetic based optimization enhanced by genetic dynamics", arXiv:2306.09199 (v1),
   https://arxiv.org/abs/2306.09199v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09199.Proposition2
public import Papers.arxiv_2306_09199.Discrete
public import Papers.arxiv_2306_09199.Witnesses
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Source Discrepancy Counterexamples and Proposition 2 Witness (`arXiv:2306.09199v1`)

This module constructs compiling counterexamples on genuine carriers satisfying all standing
assumptions of Giacomo Albi, Federica Ferrarese, and Claudia Totzeck,
*Kinetic based optimization enhanced by genetic dynamics* (`arXiv:2306.09199v1`), documenting the
minor source discrepancies recorded in `Papers/arxiv_2306_09199/README.md`
(`## Formalization Notes`), together with a joint non-vacuity witness for Proposition 2:

- `counterexample_cor1_negative_coordinate`: refutes the vector lower bound
  `xHat ≥ b_{\overline{\mathcal{E}}} m` (`(\ref{eq:estimate_xhat})` in Corollary 1) on a
  normalized density supported in `[-2, -1]` with smooth non-constant energy
  `E(x) = 1 - (1 / 2) exp(-‖x - 5 e₀‖^2)` (`inf E = 1 / 2` uniquely at `5 e₀`, `sup E = 1`) and
  `α = 2`.
- `counterexample_cor1_nonsymmetric_matrix` and
  `counterexample_cor1_nonsymmetric_matrix_from_params`: refute positive semidefiniteness of the
  non-symmetric transition-relaxation matrix in `(\ref{eq:derivative_M0M1})` (Corollary 1), both
  for `(C₀, C₁) = (1, 10)` and for the exact formulas at `AFT_arxiv.tex:598` under valid
  Corollary 1 parameters satisfying `(\ref{eq:conditions_cor})`.
- `counterexample_prop1_transition_sign`: refutes the printed negative sign
  `- π_LF ρ₁ - π_FL ρ₀` in Proposition 1 (`\label{prop:1}`, Eq. `(\ref{eq:estimates})`) on
  explicit normalized two-species densities `(f₀, f₁)` with `M₀ ≠ M₁` and valid Proposition 1
  parameters `(α, π_LF, π_FL, ν_F, σ_F) = (1 / 10, 1, 1, 10, 1)` (`σ_F > 0`,
  `ν_F > max{σTilde/2, ρ₁/2}`), showing the exact transition integral sum is strictly positive
  (`+ π_LF ρ₁ + π_FL ρ₀`).
- `counterexample_prop2_strict_inequality`: shows Proposition 2 (`\label{prop:2}`,
  `AFT_arxiv.tex:683–685, 806`) is a strict upper bound `E(xTilde) < eMin + r(α) + log 2 / α`
  rather than an equality for `E(x) = 2 - exp(-‖x‖^2)` and normalized initial density
  `g₀ = intervalBoxDensity 0 1`.
- `counterexample_laplace_missing_log`: shows Eq. `(\ref{eq:laplace})` converges to `0`
  instead of `inf_{x ∈ supp g} E(x) = 1` when `\log` is omitted before `gibbsPartition E α g`,
  for `E = witnessE` and `g = intervalBoxDensity 0 1`.
- `counterexample_prop2_laplacian_vs_hessian`: shows on `EuclideanSpace ℝ (Fin 2)` under
  `.anisotropic` diffusion (`AFT_arxiv.tex:659, 740`) that a globally bounded, strictly positive
  `C^2` objective with uniformly bounded gradient and Laplacian (`|ΔE| ≤ c₂`) can still violate
  both the printed `I₂` identity and the bound `|∑_i D²E(x)(D(xHat - x) e_i, D(xHat - x) e_i)| ≤
  c₂ k ‖xHat - x‖^2`, necessitating the uniform Hessian bound `sup ‖∇²E‖ ≤ c₂`.
- `exists_nondegenerate_prop2_wellPrepared_params` and
  `exists_large_alpha_prop2_wellPrepared_params`: prove joint intended-domain non-vacuity of
  all hypotheses of Proposition 2 (`prop2_convergence_to_global_minimizer`), including
  `IsNormalizedTwoSpecies`, `M₀ ≠ M₁`, Remark 5, `C^2` objective bounds,
  `IsHurwitzMomentParams`, and the initial well-preparedness condition `μ / M_α(0)^2 ≤ 3 / 4`,
  both at `α = 1 / 10` and in the large-`α` regime (`α = 5`, `σ_F = 1`).

## Main declarations

- `Papers.arxiv_2306_09199.counterexample_cor1_negative_coordinate`,
  `Papers.arxiv_2306_09199.counterexample_cor1_nonsymmetric_matrix`,
  `Papers.arxiv_2306_09199.counterexample_cor1_nonsymmetric_matrix_from_params`,
  `Papers.arxiv_2306_09199.counterexample_prop1_transition_sign`,
  `Papers.arxiv_2306_09199.counterexample_prop2_strict_inequality`,
  `Papers.arxiv_2306_09199.counterexample_laplace_missing_log`,
  `Papers.arxiv_2306_09199.counterexample_prop2_laplacian_vs_hessian`: compiling Lean
  counterexamples for the discrepancies documented in `Papers/arxiv_2306_09199/README.md`
  (`## Formalization Notes`).
- `Papers.arxiv_2306_09199.exists_nondegenerate_prop2_wellPrepared_params`,
  `Papers.arxiv_2306_09199.exists_large_alpha_prop2_wellPrepared_params`: joint non-vacuity
  witnesses for all static and well-preparedness hypotheses of Proposition 2
  (`prop2_convergence_to_global_minimizer`).

## Source correspondence

- Proposition 1 (`\label{prop:1}`, Eq. `(\ref{eq:estimates})`), Corollary 1 (`\label{corollary_1}`,
  Eqs. `(\ref{eq:derivative_M0M1})`–`(\ref{eq:estimate_xhat})`), and Proposition 2
  (`\label{prop:2}`, Eqs. `(\ref{eq:constants})`, `(\ref{eq:assumption_mu})`, `(\ref{eq:I_2})`,
  and `AFT_arxiv.tex:683–685, 806`) in `AFT_arxiv.tex`.
-/

@[expose] public section

namespace Papers.arxiv_2306_09199

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

/-! ### Helper lemmas for interval-box witnesses and transition integrals -/

private lemma intervalBoxDensity_def (a ρ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    intervalBoxDensity a ρ x = if x.ofLp 0 ∈ Icc a (a + 1) then ρ else 0 :=
  rfl

private lemma intervalBoxDensity_nonneg (a : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ intervalBoxDensity a ρ x := by
  rw [intervalBoxDensity_def]
  split_ifs <;> linarith

private lemma isNormalizedTwoSpecies_box :
    IsNormalizedTwoSpecies (intervalBoxDensity 0 (1 / 2)) (intervalBoxDensity 2 (1 / 2))
      (stationaryFollowerFraction 1 1) (stationaryLeaderFraction 1 1) := by
  have hρ₀ : stationaryFollowerFraction 1 1 = 1 / 2 := by
    rw [stationaryFollowerFraction_def]; norm_num
  have hρ₁ : stationaryLeaderFraction 1 1 = 1 / 2 := by
    rw [stationaryLeaderFraction_def]; norm_num
  exact
    { ρ₀_pos := by rw [hρ₀]; norm_num
      ρ₁_pos := by rw [hρ₁]; norm_num
      sum_eq_one := by rw [hρ₀, hρ₁]; norm_num
      f₀_nonneg := intervalBoxDensity_nonneg 0 (by norm_num)
      f₁_nonneg := intervalBoxDensity_nonneg 2 (by norm_num)
      integrable_f₀ := integrable_intervalBoxDensity 0 (1 / 2)
      integrable_f₁ := integrable_intervalBoxDensity 2 (1 / 2)
      mass_f₀_eq := by rw [hρ₀]; exact speciesMass_intervalBoxDensity 0 (1 / 2)
      mass_f₁_eq := by rw [hρ₁]; exact speciesMass_intervalBoxDensity 2 (1 / 2) }

private lemma integrable_smul_id_box (a ρ : ℝ) (hρ : 0 ≤ ρ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ intervalBoxDensity a ρ x • x) volume := by
  have hm1 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      ‖x‖ * intervalBoxDensity a ρ x) volume := by
    simpa only [pow_one] using integrable_norm_pow_intervalBoxDensity a ρ 1
  exact hm1.mono'
    ((integrable_intervalBoxDensity a ρ).aestronglyMeasurable.smul aestronglyMeasurable_id)
    (ae_of_all _ fun x ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (intervalBoxDensity_nonneg a hρ x), mul_comm])

private lemma normFirstMoment_box_ne :
    normFirstMoment (stationaryFollowerFraction 1 1) (intervalBoxDensity 0 (1 / 2)) ≠
      normFirstMoment (stationaryLeaderFraction 1 1) (intervalBoxDensity 2 (1 / 2)) := by
  intro heq
  let eval0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hρ₀ : stationaryFollowerFraction 1 1 = 1 / 2 := by
    rw [stationaryFollowerFraction_def]; norm_num
  have hρ₁ : stationaryLeaderFraction 1 1 = 1 / 2 := by
    rw [stationaryLeaderFraction_def]; norm_num
  have hint0 := integrable_smul_id_box 0 (1 / 2) (by norm_num)
  have hint1 := integrable_smul_id_box 2 (1 / 2) (by norm_num)
  have hupper0 : ∫ x : EuclideanSpace ℝ (Fin 1),
      intervalBoxDensity 0 (1 / 2) x * x.ofLp 0 ∂volume ≤ 1 / 2 := by
    calc
      ∫ x, intervalBoxDensity 0 (1 / 2) x * x.ofLp 0 ∂volume
        ≤ ∫ x, intervalBoxDensity 0 (1 / 2) x ∂volume := by
            refine integral_mono (eval0.integrable_comp hint0)
              (integrable_intervalBoxDensity 0 (1 / 2)) fun x ↦ ?_
            rw [intervalBoxDensity_def]
            split_ifs with hx
            · nlinarith [hx.1, hx.2]
            · simp
      _ = 1 / 2 := speciesMass_intervalBoxDensity 0 (1 / 2)
  have hlower1 : (1 : ℝ) ≤ ∫ x : EuclideanSpace ℝ (Fin 1),
      intervalBoxDensity 2 (1 / 2) x * x.ofLp 0 ∂volume := by
    calc
      (1 : ℝ) = ∫ x, 2 * intervalBoxDensity 2 (1 / 2) x ∂volume := by
            rw [integral_const_mul, ← speciesMass_def, speciesMass_intervalBoxDensity]
            norm_num
      _ ≤ ∫ x, intervalBoxDensity 2 (1 / 2) x * x.ofLp 0 ∂volume := by
            refine integral_mono ((integrable_intervalBoxDensity 2 (1 / 2)).const_mul 2)
              (eval0.integrable_comp hint1) fun x ↦ ?_
            rw [intervalBoxDensity_def]
            split_ifs with hx
            · nlinarith [hx.1]
            · simp
  have hc := congrArg eval0 heq
  rw [normFirstMoment_def, normFirstMoment_def, firstMoment_def, firstMoment_def,
    hρ₀, hρ₁, map_smul, map_smul, ← eval0.integral_comp_comm hint0,
    ← eval0.integral_comp_comm hint1] at hc
  dsimp [eval0] at hc
  linarith

private lemma integral_norm_sub_sq_transition_eq {d : ℕ}
    {fₐ f_b : EuclideanSpace ℝ (Fin d) → ℝ} {ρₐ ρ_b : ℝ} (hρₐ : ρₐ ≠ 0)
    (ha_nn : ∀ x, 0 ≤ fₐ x) (hb_nn : ∀ x, 0 ≤ f_b x)
    (ha_int : Integrable fₐ volume) (hb_int : Integrable f_b volume)
    (ha1 : Integrable (fun x ↦ ‖x‖ * fₐ x) volume)
    (ha2 : Integrable (fun x ↦ ‖x‖ ^ 2 * fₐ x) volume)
    (hb2 : Integrable (fun x ↦ ‖x‖ ^ 2 * f_b x) volume)
    (hma : speciesMass fₐ = ρₐ) (a b : ℝ) :
    ∫ x, ‖x - normFirstMoment ρ_b f_b‖ ^ 2 * (a * fₐ x - b * f_b x) ∂volume =
      a * (speciesVariance ρₐ fₐ + ρₐ * ‖normFirstMoment ρₐ fₐ - normFirstMoment ρ_b f_b‖ ^ 2) -
        b * speciesVariance ρ_b f_b := by
  set Mₐ := normFirstMoment ρₐ fₐ
  set M_b := normFirstMoment ρ_b f_b
  have hsq_a := integrable_norm_sub_sq_mul ha_nn ha_int ha2 M_b
  have hsq_b := integrable_norm_sub_sq_mul hb_nn hb_int hb2 M_b
  have hrew : (fun x ↦ ‖x - M_b‖ ^ 2 * (a * fₐ x - b * f_b x)) =
      fun x ↦ a * (‖x - M_b‖ ^ 2 * fₐ x) - b * (‖x - M_b‖ ^ 2 * f_b x) := by
    funext x; ring
  rw [hrew, integral_sub (hsq_a.const_mul _) (hsq_b.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_norm_sub_sq_mul ha_nn ha_int ha1 ha2 M_b,
    speciesVariance_eq_secondMoment_sub hρₐ ha_nn ha_int ha1 ha2 hma, hma]
  have hmₐ_eq : firstMoment fₐ = ρₐ • Mₐ := by
    rw [show Mₐ = normFirstMoment ρₐ fₐ from rfl, normFirstMoment_def, smul_smul,
      mul_inv_cancel₀ hρₐ, one_smul]
  rw [hmₐ_eq, inner_smul_left, conj_trivial, norm_sub_sq_real, speciesVariance_def]
  ring

private lemma norm_fin1_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x.ofLp 0| := by
  rw [← Real.sqrt_sq (norm_nonneg x), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
    Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma norm_normFirstMoment_box_le (a R : ℝ)
    (hR : ∀ x : EuclideanSpace ℝ (Fin 1), x.ofLp 0 ∈ Icc a (a + 1) → ‖x‖ ≤ R) :
    ‖normFirstMoment (1 / 2) (intervalBoxDensity a (1 / 2))‖ ≤ R := by
  have hint_norm : ∫ x : EuclideanSpace ℝ (Fin 1),
      ‖intervalBoxDensity a (1 / 2) x • x‖ ∂volume ≤ R * (1 / 2) := by
    have hm1 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
        ‖x‖ * intervalBoxDensity a (1 / 2) x) volume := by
      simpa only [pow_one] using integrable_norm_pow_intervalBoxDensity a (1 / 2) 1
    calc
      ∫ x : EuclideanSpace ℝ (Fin 1), ‖intervalBoxDensity a (1 / 2) x • x‖ ∂volume
        = ∫ x, ‖x‖ * intervalBoxDensity a (1 / 2) x ∂volume := by
            refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            dsimp only
            rw [norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (intervalBoxDensity_nonneg a (by norm_num) x), mul_comm]
      _ ≤ ∫ x, R * intervalBoxDensity a (1 / 2) x ∂volume := by
            refine integral_mono hm1 ((integrable_intervalBoxDensity a (1 / 2)).const_mul R)
              fun x ↦ ?_
            rw [intervalBoxDensity_def]
            split_ifs with hx
            · exact mul_le_mul_of_nonneg_right (hR x hx) (by norm_num)
            · simp
      _ = R * ∫ x, intervalBoxDensity a (1 / 2) x ∂volume := integral_const_mul _ _
      _ = R * (1 / 2) := by rw [← speciesMass_def, speciesMass_intervalBoxDensity]
  rw [normFirstMoment_def, firstMoment_def, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2))]
  have hle := (norm_integral_le_integral_norm _).trans hint_norm
  linarith

private lemma speciesVariance_box_le (a R : ℝ)
    (hbound : ∀ x : EuclideanSpace ℝ (Fin 1), x.ofLp 0 ∈ Icc a (a + 1) → ‖x‖ ≤ R) :
    speciesVariance (1 / 2) (intervalBoxDensity a (1 / 2)) ≤ (1 / 2) * R ^ 2 := by
  have hm1 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      ‖x‖ * intervalBoxDensity a (1 / 2) x) volume := by
    simpa only [pow_one] using integrable_norm_pow_intervalBoxDensity a (1 / 2) 1
  have hm2 := integrable_norm_pow_intervalBoxDensity a (1 / 2) 2
  rw [speciesVariance_eq_secondMoment_sub (by norm_num) (intervalBoxDensity_nonneg a (by norm_num))
    (integrable_intervalBoxDensity a (1 / 2)) hm1 hm2 (speciesMass_intervalBoxDensity a (1 / 2)),
    secondMoment_def]
  have hsec : ∫ x : EuclideanSpace ℝ (Fin 1),
      ‖x‖ ^ 2 * intervalBoxDensity a (1 / 2) x ∂volume ≤ (1 / 2) * R ^ 2 := by
    calc
      ∫ x : EuclideanSpace ℝ (Fin 1), ‖x‖ ^ 2 * intervalBoxDensity a (1 / 2) x ∂volume
        ≤ ∫ x, R ^ 2 * intervalBoxDensity a (1 / 2) x ∂volume := by
            refine integral_mono hm2 ((integrable_intervalBoxDensity a (1 / 2)).const_mul (R ^ 2))
              fun x ↦ ?_
            rw [intervalBoxDensity_def]
            split_ifs with hx
            · have hsq : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg x) (hbound x hx) 2
              exact mul_le_mul_of_nonneg_right hsq (by norm_num)
            · simp
      _ = R ^ 2 * ∫ x, intervalBoxDensity a (1 / 2) x ∂volume := integral_const_mul _ _
      _ = (1 / 2) * R ^ 2 := by
            rw [← speciesMass_def, speciesMass_intervalBoxDensity]; ring
  have hsub_nn : 0 ≤ (1 / 2 : ℝ) * ‖normFirstMoment (1 / 2) (intervalBoxDensity a (1 / 2))‖ ^ 2 :=
    by positivity
  linarith

/-! ### Compiling counterexamples for `README.md` (`## Formalization Notes`) -/

private lemma measurableSet_slab_fin1 (a b : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Icc a b} :=
  ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ))).measurable
    measurableSet_Icc

private lemma volume_slab_fin1 (a b : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Icc a b} = ENNReal.ofReal (b - a) := by
  have heq : {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Icc a b} =
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm ⁻¹'
        ((fun y : Fin 1 → ℝ ↦ y 0) ⁻¹' Icc a b) := rfl
  rw [heq,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 1)).measure_preimage
      ((measurable_pi_apply 0) measurableSet_Icc).nullMeasurableSet]
  have hpi : (fun y : Fin 1 → ℝ ↦ y 0) ⁻¹' Icc a b =
      Set.univ.pi fun _ : Fin 1 ↦ Icc a b := by
    ext y; exact ⟨fun h i _ ↦ by fin_cases i; exact h, fun h ↦ h 0 trivial⟩
  rw [hpi]
  exact (Measure.pi_pi (fun _ : Fin 1 ↦ (volume : Measure ℝ))
    (fun _ ↦ Icc a b)).trans (by simp [Real.volume_Icc])

private lemma intervalBoxDensity_ball_pos {r : ℝ} (hr : 0 < r) :
    0 < ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r, intervalBoxDensity 0 1 x ∂volume := by
  let b : ℝ := min (r / 2) 1
  have hb_pos : 0 < b := lt_min (half_pos hr) zero_lt_one
  have hb_le_one : b ≤ 1 := min_le_right _ _
  have hb_lt_r : b < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | x.ofLp 0 ∈ Icc 0 b}
  have hS_sub : S ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right, norm_fin1_eq_abs, abs_of_nonneg hx.1]
    exact hx.2.trans_lt hb_lt_r
  have hS_int : ∫ x in S, intervalBoxDensity 0 1 x ∂volume = b := by
    have hcongr : Set.EqOn (intervalBoxDensity 0 1) (fun _ ↦ (1 : ℝ)) S := fun x hx ↦ by
      rw [intervalBoxDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx.1, by linarith [hx.2]⟩ h]
    rw [setIntegral_congr_fun (measurableSet_slab_fin1 0 b) hcongr, setIntegral_const,
      Measure.real, volume_slab_fin1 0 b, ENNReal.toReal_ofReal (by linarith)]
    simp
  have hmono : ∫ x in S, intervalBoxDensity 0 1 x ∂volume ≤
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r, intervalBoxDensity 0 1 x ∂volume :=
    setIntegral_mono_set (integrable_intervalBoxDensity 0 1).integrableOn
      (ae_of_all _ (intervalBoxDensity_nonneg 0 zero_le_one))
      (Eventually.of_forall hS_sub)
  linarith

/-- Counterexample refuting the coordinatewise weighted-consensus lower bound
`xHat ≥ b_{\overline{\mathcal{E}}} m`: for the normalized density `g` supported on `[-2, -1]` in
`ℝ^1` (`0 ≤ g x`, `∫ g = 1`), the smooth non-constant objective
`E(x) = 1 - (1 / 2) exp(-‖x - 5 e₀‖^2)` (`ContDiff ℝ ⊤`, unique global minimizer at `5 e₀`
attaining `inf E = 1 / 2 = eMin`, and `sup E = 1 = eMax`), and `α = 2`, we have `-2 ≤ m₀`,
`xHat₀ ≤ -1`, and `b_{\overline{\mathcal{E}}} = exp(-1) < 2 / 5`, so
`xHat₀ ≤ -1 < -4 / 5 < b_{\overline{\mathcal{E}}} m₀`. -/
theorem counterexample_cor1_negative_coordinate :
    ∃ (g E : EuclideanSpace ℝ (Fin 1) → ℝ) (eMin eMax α : ℝ),
      0 < α ∧ 0 < eMin ∧ eMin ≤ eMax ∧
      (∀ x, 0 ≤ g x) ∧ Integrable g volume ∧ (∫ x, g x ∂volume = 1) ∧
      ContDiff ℝ ⊤ E ∧ (∃ x y, E x ≠ E y) ∧
      (∀ x, eMin ≤ E x) ∧
      (∃ xMin, E xMin = eMin ∧ ∀ y ≠ xMin, eMin < E y) ∧
      (∀ x, E x < eMax) ∧
      Tendsto (fun R : ℝ ↦ E (R • EuclideanSpace.single 0 1)) atTop (𝓝 eMax) ∧
      (weightedConsensusPoint E α g).ofLp 0 <
        gibbsLowerFactor α eMin eMax * (firstMoment g).ofLp 0 := by
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := intervalBoxDensity (-2) 1
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let x₀ : EuclideanSpace ℝ (Fin 1) := (5 : ℝ) • e₀
  let E : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun x ↦ 1 - (1 / 2 : ℝ) * Real.exp (-‖x - x₀‖ ^ 2)
  have hE_cinf : ContDiff ℝ ⊤ E :=
    contDiff_const.sub
      (contDiff_const.mul (((contDiff_id.sub contDiff_const).norm_sq (𝕜 := ℝ)).neg.exp))
  have hE_low : ∀ x, (1 / 2 : ℝ) ≤ E x := fun x ↦ by
    have hexp : Real.exp (-‖x - x₀‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
    dsimp [E]; linarith
  have hE_min : E x₀ = 1 / 2 := by simp [E]; norm_num
  have hE_uniq : ∀ y ≠ x₀, (1 / 2 : ℝ) < E y := fun y hy ↦ by
    have hsq_pos : 0 < ‖y - x₀‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hy)
    have hexp : Real.exp (-‖y - x₀‖ ^ 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    dsimp [E]; linarith
  have hx0_ne_zero : (0 : EuclideanSpace ℝ (Fin 1)) ≠ x₀ := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) heq
    simp [x₀, e₀, EuclideanSpace.single] at h0
  have hE_ne : ∃ x y, E x ≠ E y := ⟨x₀, 0, by linarith [hE_min, hE_uniq 0 hx0_ne_zero]⟩
  have hE_lt : ∀ x, E x < 1 := fun x ↦ by
    have hexp : 0 < Real.exp (-‖x - x₀‖ ^ 2) := Real.exp_pos _
    dsimp [E]; linarith
  have hE_tendsto : Tendsto (fun R : ℝ ↦ E (R • e₀)) atTop (𝓝 1) := by
    have hnorm_e0 : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    have hnorm_diff (R : ℝ) : ‖R • e₀ - x₀‖ ^ 2 = (R - 5) ^ 2 := by
      have hsub : R • e₀ - x₀ = (R - 5) • e₀ := by dsimp [x₀]; rw [sub_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, hnorm_e0, mul_one, sq_abs]
    have hneg : Tendsto (fun R : ℝ ↦ -‖R • e₀ - x₀‖ ^ 2) atTop atBot :=
      Filter.tendsto_atBot.mpr fun b ↦
        eventually_atTop.mpr ⟨5 + Real.sqrt (max (-b) 0), fun R hR ↦ by
          have hdiff : Real.sqrt (max (-b) 0) ≤ R - 5 := by linarith
          have hsq : max (-b) 0 ≤ (R - 5) ^ 2 :=
            (Real.sq_sqrt (le_max_right _ _)).symm.trans_le
              (pow_le_pow_left₀ (Real.sqrt_nonneg _) hdiff 2)
          rw [hnorm_diff R]; linarith [le_max_left (-b) 0]⟩
    have hexp : Tendsto (fun R : ℝ ↦ Real.exp (-‖R • e₀ - x₀‖ ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hexp)
    simpa [E, mul_zero, sub_zero] using hsub
  refine ⟨g, E, 1 / 2, 1, 2, by norm_num, by norm_num, by norm_num,
    intervalBoxDensity_nonneg (-2) zero_le_one,
    integrable_intervalBoxDensity (-2) 1,
    speciesMass_intervalBoxDensity (-2) 1,
    hE_cinf, hE_ne, hE_low, ⟨x₀, hE_min, hE_uniq⟩, hE_lt, hE_tendsto, ?_⟩
  let eval0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hint_vec : Integrable (fun x ↦ g x • x) volume := integrable_smul_id_box (-2) 1 zero_le_one
  have hg_mass : ∫ x, g x ∂volume = 1 := speciesMass_intervalBoxDensity (-2) 1
  have hm_ge : -2 ≤ (firstMoment g).ofLp 0 := by
    have hc : (firstMoment g).ofLp 0 = ∫ x, g x * x.ofLp 0 ∂volume := by
      change eval0 (firstMoment g) = ∫ x, eval0 (g x • x) ∂volume
      rw [firstMoment_def, ← eval0.integral_comp_comm hint_vec]
    rw [hc]
    calc
      (-2 : ℝ) = -2 * ∫ x, g x ∂volume := by rw [hg_mass, mul_one]
      _ = ∫ x, (-2 : ℝ) * g x ∂volume := (integral_const_mul (-2) g).symm
      _ ≤ ∫ x, g x * x.ofLp 0 ∂volume := by
          refine integral_mono ((integrable_intervalBoxDensity (-2) 1).const_mul (-2))
            (eval0.integrable_comp hint_vec) fun x ↦ ?_
          rw [show g = intervalBoxDensity (-2) 1 from rfl, intervalBoxDensity_def]
          split_ifs with hx
          · nlinarith [hx.1]
          · simp
  have hE_meas : Measurable E := hE_cinf.continuous.measurable
  have hg_nn : ∀ x, 0 ≤ g x := intervalBoxDensity_nonneg (-2) zero_le_one
  have hZ_pos : 0 < gibbsPartition E 2 g :=
    gibbsPartition_pos (by norm_num) hE_meas hg_nn (integrable_intervalBoxDensity (-2) 1)
      hg_mass hE_low fun x ↦ (hE_lt x).le
  let w : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.exp (-2 * E x) * g x
  have hw_nn (x : EuclideanSpace ℝ (Fin 1)) : 0 ≤ w x :=
    mul_nonneg (Real.exp_nonneg _) (hg_nn x)
  have hw_le (x : EuclideanSpace ℝ (Fin 1)) : w x ≤ Real.exp (-1) * g x := by
    refine mul_le_mul_of_nonneg_right ?_ (hg_nn x)
    exact Real.exp_le_exp.mpr (by linarith [hE_low x])
  have hw_int : Integrable w volume :=
    integrable_gibbsWeight (by norm_num) hE_meas hg_nn (integrable_intervalBoxDensity (-2) 1) hE_low
  have hw_vec : Integrable (fun x ↦ w x • x) volume := by
    have hm1 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ * g x) volume := by
      simpa only [pow_one] using integrable_norm_pow_intervalBoxDensity (-2) 1 1
    refine (hm1.const_mul (Real.exp (-1))).mono'
      (hw_int.aestronglyMeasurable.smul aestronglyMeasurable_id) (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nn x), mul_comm ‖x‖ (g x), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw_le x) (norm_nonneg x)
  have hxHat_le : (weightedConsensusPoint E 2 g).ofLp 0 ≤ -1 := by
    have hcoord : (weightedConsensusPoint E 2 g).ofLp 0 =
        (gibbsPartition E 2 g)⁻¹ * ∫ x, w x * x.ofLp 0 ∂volume := by
      change eval0 (weightedConsensusPoint E 2 g) = _
      rw [weightedConsensusPoint_def, map_smul, smul_eq_mul, ← eval0.integral_comp_comm hw_vec]
      rfl
    have hint_le : ∫ x, w x * x.ofLp 0 ∂volume ≤ -gibbsPartition E 2 g := by
      calc
        ∫ x, w x * x.ofLp 0 ∂volume ≤ ∫ x, -w x ∂volume := by
          refine integral_mono (eval0.integrable_comp hw_vec) hw_int.neg fun x ↦ ?_
          dsimp only [w]
          rw [show g = intervalBoxDensity (-2) 1 from rfl, intervalBoxDensity_def]
          split_ifs with hx
          · have hexp_nn : 0 ≤ Real.exp (-2 * E x) := Real.exp_nonneg _
            nlinarith [hx.2]
          · simp
        _ = -(∫ x, w x ∂volume) := integral_neg _
        _ = -gibbsPartition E 2 g := rfl
    rw [hcoord]
    have hinv_pos : 0 < (gibbsPartition E 2 g)⁻¹ := inv_pos.mpr hZ_pos
    calc
      (gibbsPartition E 2 g)⁻¹ * ∫ x, w x * x.ofLp 0 ∂volume
        ≤ (gibbsPartition E 2 g)⁻¹ * (-gibbsPartition E 2 g) :=
          mul_le_mul_of_nonneg_left hint_le hinv_pos.le
      _ = -1 := by rw [mul_neg, inv_mul_cancel₀ hZ_pos.ne']
  have hexp1_gt : (5 / 2 : ℝ) < Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg zero_le_one 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hb_eq : gibbsLowerFactor 2 (1 / 2) 1 = Real.exp (-1) := by
    rw [gibbsLowerFactor_def]; norm_num
  have hb_lt : gibbsLowerFactor 2 (1 / 2) 1 < 2 / 5 := by
    rw [hb_eq, Real.exp_neg]
    exact inv_lt_of_inv_lt₀ (by norm_num) (by norm_num; exact hexp1_gt)
  have hb_pos : 0 < gibbsLowerFactor 2 (1 / 2) 1 := gibbsLowerFactor_pos 2 (1 / 2) 1
  have hprod_gt : (-4 / 5 : ℝ) < gibbsLowerFactor 2 (1 / 2) 1 * (firstMoment g).ofLp 0 := by
    have h1 : (-4 / 5 : ℝ) < (-2 : ℝ) * gibbsLowerFactor 2 (1 / 2) 1 := by linarith
    have h2 : (-2 : ℝ) * gibbsLowerFactor 2 (1 / 2) 1 ≤
        gibbsLowerFactor 2 (1 / 2) 1 * (firstMoment g).ofLp 0 := by
      nlinarith
    linarith
  linarith

/-- Counterexample showing that for strictly positive parameters `C₀ = 1` and `C₁ = 10`, the
non-symmetric `2 × 2` relaxation matrix with rows `(C₀, -C₀)` and `(-C₁, C₁)` is not positive
semidefinite: at `v = (2, 1)`, the quadratic form evaluates to `-8 < 0`. -/
theorem counterexample_cor1_nonsymmetric_matrix :
    ∃ (C₀ C₁ : ℝ) (v : Fin 2 → ℝ),
      0 < C₀ ∧ 0 < C₁ ∧
      dotProduct v (Matrix.of (fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then C₀ else -C₀)
        else (if j = 0 then -C₁ else C₁)) *ᵥ v) < 0 := by
  refine ⟨1, 10, fun i ↦ if i = 0 then 2 else 1, zero_lt_one, by norm_num, ?_⟩
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  norm_num

/-- Counterexample showing that even when `(C₀, C₁)` are defined by the two-species mean
relaxation formulas from valid positive parameters `π_LF = 1`, `π_FL = 1`, `bLow = 1 / 2`, and
`ν_F = 5` satisfying both lower-bound thresholds on `ν_F` (yielding `C₀ = 1 / 2 > 0` and
`C₁ = 11 / 2 > 0`), the resulting non-symmetric `2 × 2` relaxation matrix with rows `(C₀, -C₀)`
and `(-C₁, C₁)` fails to be positive semidefinite: at `v = (2, 1)`, the quadratic form evaluates
to `-9 / 2 < 0`. -/
theorem counterexample_cor1_nonsymmetric_matrix_from_params :
    let π_LF : ℝ := 1
    let π_FL : ℝ := 1
    let bLow : ℝ := 1 / 2
    let ν_F : ℝ := 5
    let ρ₀ := stationaryFollowerFraction π_LF π_FL
    let ρ₁ := stationaryLeaderFraction π_LF π_FL
    let C₀ := (ν_F * ρ₀ * bLow - π_FL) / ρ₁
    let C₁ := (-π_LF * ρ₁ + ν_F * ρ₀ * (1 - ρ₁ * bLow)) / (ρ₀ * ρ₁)
    let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 1
    0 < π_LF ∧ 0 < π_FL ∧ 0 < bLow ∧ bLow ≤ 1 ∧
      π_LF * ρ₁ / (ρ₀ * (1 - bLow * ρ₁)) < ν_F ∧
      π_FL / (bLow * ρ₀) < ν_F ∧
      0 < C₀ ∧ 0 < C₁ ∧
      dotProduct v (Matrix.of (fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then C₀ else -C₀)
        else (if j = 0 then -C₁ else C₁)) *ᵥ v) < 0 := by
  dsimp only
  rw [stationaryFollowerFraction_def, stationaryLeaderFraction_def]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
    ↓reduceIte, one_ne_zero]
  norm_num

/-- Counterexample showing the sign of the label-transition contribution to the subpopulation
variance derivative: for normalized two-species densities `f₀ = intervalBoxDensity 0 (1 / 2)` and
`f₁ = intervalBoxDensity 2 (1 / 2)` (`ρ₀ = ρ₁ = 1 / 2`, `M₀ ≠ M₁`) with `α = 1 / 10`,
`π_LF = π_FL = 1`, `ν_F = 10`, `σ_F = 1`, `eMin = 1`, `eMax = 2` (satisfying
`max (σTilde / 2) (ρ₁ / 2) < ν_F`), the exact transition integral sum equals
`+(π_LF ρ₁ + π_FL ρ₀) ‖M₀ - M₁‖^2 > 0`, strictly exceeding the negated-transition expression
`(-2 ν_F + σTilde) V + (σTilde ρ₀ ρ₁ - π_LF ρ₁ - π_FL ρ₀) ‖M₀ - M₁‖^2`. -/
theorem counterexample_prop1_transition_sign :
    let f₀ : EuclideanSpace ℝ (Fin 1) → ℝ := intervalBoxDensity 0 (1 / 2)
    let f₁ : EuclideanSpace ℝ (Fin 1) → ℝ := intervalBoxDensity 2 (1 / 2)
    let α : ℝ := 1 / 10
    let π_LF : ℝ := 1
    let π_FL : ℝ := 1
    let ν_F : ℝ := 10
    let σ_F : ℝ := 1
    let eMin : ℝ := 1
    let eMax : ℝ := 2
    let ρ₀ := stationaryFollowerFraction π_LF π_FL
    let ρ₁ := stationaryLeaderFraction π_LF π_FL
    let M₀ := normFirstMoment ρ₀ f₀
    let M₁ := normFirstMoment ρ₁ f₁
    let V := totalSubpopVariance ρ₀ ρ₁ f₀ f₁
    let σTilde := effectiveDiffusionCoeff .anisotropic 1 σ_F α eMin eMax
    0 < α ∧ 0 < π_LF ∧ 0 < π_FL ∧ 0 < σ_F ∧ 0 < eMin ∧ eMin ≤ eMax ∧
      max (σTilde / 2) (ρ₁ / 2) < ν_F ∧
      IsNormalizedTwoSpecies f₀ f₁ ρ₀ ρ₁ ∧
      M₀ ≠ M₁ ∧
      0 < (∫ x, ‖x - M₀‖ ^ 2 * (π_LF * f₁ x - π_FL * f₀ x) ∂volume) +
        (∫ x, ‖x - M₁‖ ^ 2 * (π_FL * f₀ x - π_LF * f₁ x) ∂volume) ∧
      (-2 * ν_F + σTilde) * V + (σTilde * ρ₀ * ρ₁ - π_LF * ρ₁ - π_FL * ρ₀) * ‖M₀ - M₁‖ ^ 2 <
        (-2 * ν_F + σTilde) * V + (σTilde * ρ₀ * ρ₁ + π_LF * ρ₁ + π_FL * ρ₀) *
          ‖M₀ - M₁‖ ^ 2 := by
  dsimp only
  set f₀ : EuclideanSpace ℝ (Fin 1) → ℝ := intervalBoxDensity 0 (1 / 2)
  set f₁ : EuclideanSpace ℝ (Fin 1) → ℝ := intervalBoxDensity 2 (1 / 2)
  set ρ₀ := stationaryFollowerFraction 1 1
  set ρ₁ := stationaryLeaderFraction 1 1
  set M₀ := normFirstMoment ρ₀ f₀
  set M₁ := normFirstMoment ρ₁ f₁
  have hρ₁ : ρ₁ = 1 / 2 := by rw [show ρ₁ = stationaryLeaderFraction 1 1 from rfl,
    stationaryLeaderFraction_def]; norm_num
  have hσ_le : effectiveDiffusionCoeff .anisotropic 1 1 (1 / 10) 1 2 ≤ 10 / 9 := by
    have h1 : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10)) := by
      linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
    have hexp : Real.exp (1 / 10) ≤ 10 / 9 := by
      rw [show Real.exp (1 / 10) = (Real.exp (-(1 / 10)))⁻¹ by rw [Real.exp_neg, inv_inv]]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    rw [effectiveDiffusionCoeff_def, gibbsUpperFactor_def, diffusionDimFactor_anisotropic]
    norm_num
    exact hexp
  have hmax_lt :
      max (effectiveDiffusionCoeff .anisotropic 1 1 (1 / 10) 1 2 / 2) (ρ₁ / 2) < (10 : ℝ) :=
    max_lt (by linarith) (by rw [hρ₁]; norm_num)
  have hnorm : IsNormalizedTwoSpecies f₀ f₁ ρ₀ ρ₁ := isNormalizedTwoSpecies_box
  have hne : M₀ ≠ M₁ := normFirstMoment_box_ne
  have hm1₀ : Integrable (fun x ↦ ‖x‖ * f₀ x) volume := by
    simpa only [pow_one] using integrable_norm_pow_intervalBoxDensity 0 (1 / 2) 1
  have hm1₁ : Integrable (fun x ↦ ‖x‖ * f₁ x) volume := by
    simpa only [pow_one] using integrable_norm_pow_intervalBoxDensity 2 (1 / 2) 1
  have hm2₀ := integrable_norm_pow_intervalBoxDensity 0 (1 / 2) 2
  have hm2₁ := integrable_norm_pow_intervalBoxDensity 2 (1 / 2) 2
  have ht₀ := integral_norm_sub_sq_transition_eq (ρ_b := ρ₀) hnorm.ρ₁_pos.ne' hnorm.f₁_nonneg
    hnorm.f₀_nonneg hnorm.integrable_f₁ hnorm.integrable_f₀ hm1₁ hm2₁ hm2₀ hnorm.mass_f₁_eq 1 1
  have ht₁ := integral_norm_sub_sq_transition_eq (ρ_b := ρ₁) hnorm.ρ₀_pos.ne' hnorm.f₀_nonneg
    hnorm.f₁_nonneg hnorm.integrable_f₀ hnorm.integrable_f₁ hm1₀ hm2₀ hm2₁ hnorm.mass_f₀_eq 1 1
  have htrans_eq :
      (∫ x, ‖x - M₀‖ ^ 2 * (1 * f₁ x - 1 * f₀ x) ∂volume) +
        (∫ x, ‖x - M₁‖ ^ 2 * (1 * f₀ x - 1 * f₁ x) ∂volume) =
      (1 * ρ₁ + 1 * ρ₀) * ‖M₀ - M₁‖ ^ 2 := by
    rw [ht₀, ht₁, norm_sub_rev M₁ M₀]
    ring
  have hW_pos : 0 < ‖M₀ - M₁‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
  have hρ_pos : 0 < 1 * ρ₁ + 1 * ρ₀ := by linarith [hnorm.ρ₀_pos, hnorm.ρ₁_pos]
  refine ⟨by norm_num, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, by norm_num,
    hmax_lt, hnorm, hne, ?_, ?_⟩
  · rw [htrans_eq]
    exact mul_pos hρ_pos hW_pos
  · have hpos : 0 < (1 * ρ₁ + 1 * ρ₀) * ‖M₀ - M₁‖ ^ 2 := mul_pos hρ_pos hW_pos
    linarith

/-- Counterexample showing that the asymptotic energy estimate is a strict upper bound rather than
an equality when the limit point achieves the global minimum: for the smooth bounded objective
`E(x) = 2 - exp(-‖x‖^2)` (`eMin = 1 > 0`) and normalized initial density
`g₀ = intervalBoxDensity 0 1`, we have `0 ≤ gibbsModulus E g₀ eMin α`, so at `xTilde = 0` the
inequality `E xTilde < eMin + gibbsModulus E g₀ eMin α + log 2 / α` is strict for all `α > 0`. -/
theorem counterexample_prop2_strict_inequality {α : ℝ} (hα : 0 < α) :
    let E : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 2 - Real.exp (-‖x‖ ^ 2)
    let eMin : ℝ := 1
    let g₀ : EuclideanSpace ℝ (Fin 1) → ℝ := intervalBoxDensity 0 1
    let xTilde : EuclideanSpace ℝ (Fin 1) := 0
    speciesMass g₀ = 1 ∧
      (∀ x, eMin ≤ E x) ∧
      0 ≤ gibbsModulus E g₀ eMin α ∧
      E xTilde < eMin + gibbsModulus E g₀ eMin α + Real.log 2 / α := by
  dsimp only
  let E : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 2 - Real.exp (-‖x‖ ^ 2)
  let g₀ : EuclideanSpace ℝ (Fin 1) → ℝ := intervalBoxDensity 0 1
  have hmass : speciesMass g₀ = 1 := speciesMass_intervalBoxDensity 0 1
  have hE_low : ∀ x, (1 : ℝ) ≤ E x := fun x ↦ by
    have hexp : Real.exp (-‖x‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
    dsimp [E]; linarith
  have hE_high : ∀ x, E x ≤ (2 : ℝ) := fun x ↦ by
    have hexp : 0 < Real.exp (-‖x‖ ^ 2) := Real.exp_pos _
    dsimp [E]; linarith
  have hE_meas : Measurable E :=
    (continuous_const.sub (Real.continuous_exp.comp (continuous_norm.pow 2).neg)).measurable
  have hg_nn : ∀ x, 0 ≤ g₀ x := intervalBoxDensity_nonneg 0 zero_le_one
  obtain ⟨hM_low, hM_high⟩ := gibbsPartition_bounds hα.le hE_meas hg_nn
    (integrable_intervalBoxDensity 0 1) hmass hE_low hE_high
  have hM_pos : 0 < gibbsPartition E α g₀ := (Real.exp_pos _).trans_le hM_low
  have hmod_nn : 0 ≤ gibbsModulus E g₀ 1 α := by
    have hlog := Real.log_le_log hM_pos hM_high
    rw [Real.log_exp] at hlog
    rw [gibbsModulus_def]
    have h1 : α * 1 ≤ -Real.log (gibbsPartition E α g₀) := by linarith
    have h2 : (1 : ℝ) ≤ -(1 / α) * Real.log (gibbsPartition E α g₀) := by
      have hdiv : α * 1 / α ≤ (-Real.log (gibbsPartition E α g₀)) / α :=
        div_le_div_of_nonneg_right h1 hα.le
      rw [mul_one, div_self hα.ne'] at hdiv
      linarith [show (-Real.log (gibbsPartition E α g₀)) / α =
        -(1 / α) * Real.log (gibbsPartition E α g₀) from by ring]
    linarith
  refine ⟨hmass, hE_low, hmod_nn, ?_⟩
  have hEx0 : (2 : ℝ) - Real.exp (-‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2) = 1 := by
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      Real.exp_zero]
    norm_num
  rw [hEx0]
  linarith [div_pos (Real.log_pos one_lt_two) hα]

/-- Counterexample showing that omitting the logarithm before `gibbsPartition E α g` in the
Laplace principle formula yields the wrong limit: for the normalized density
`g = intervalBoxDensity 0 1` on `EuclideanSpace ℝ (Fin 1)` and the smooth non-constant objective
`E = witnessE` (`x ↦ 2 - exp(-‖x‖^2)`, uniquely minimized at `0 ∈ supp g` with
`inf_{x ∈ supp g} E(x) = 1` and `1 ≤ E x ≤ 2`), the expression `-(1 / α) * gibbsPartition E α g`
converges to `0` as `α → ∞`, whereas `-(1 / α) * Real.log (gibbsPartition E α g)` converges to
`1`. -/
theorem counterexample_laplace_missing_log :
    let E : EuclideanSpace ℝ (Fin 1) → ℝ := witnessE
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := intervalBoxDensity 0 1
    speciesMass g = 1 ∧
      ContDiff ℝ ⊤ E ∧
      (∃ x y, E x ≠ E y) ∧
      E 0 = 1 ∧
      (∀ y ≠ 0, 1 < E y) ∧
      (∀ x, 1 ≤ E x ∧ E x ≤ 2) ∧
      (∀ r : ℝ, 0 < r → 0 < ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r, g x ∂volume) ∧
      Tendsto (fun α : ℝ ↦ -(1 / α) * gibbsPartition E α g) atTop (𝓝 0) ∧
      Tendsto (fun α : ℝ ↦ -(1 / α) * Real.log (gibbsPartition E α g)) atTop (𝓝 1) := by
  dsimp only
  let E : EuclideanSpace ℝ (Fin 1) → ℝ := witnessE
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := intervalBoxDensity 0 1
  have hE_eq : E = fun x : EuclideanSpace ℝ (Fin 1) ↦ 2 - Real.exp (-‖x‖ ^ 2) := rfl
  have hE_cinf : ContDiff ℝ ⊤ E := by
    rw [hE_eq]
    exact contDiff_const.sub ((contDiff_id.norm_sq (𝕜 := ℝ)).neg.exp)
  have hE0 : E 0 = 1 := by
    rw [hE_eq]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      Real.exp_zero]
    norm_num
  have hE_uniq : ∀ y ≠ (0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ) < E y := fun y hy ↦ by
    have hsq_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
    have hexp : Real.exp (-‖y‖ ^ 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    rw [hE_eq]; linarith
  have hE_bounds : ∀ x, (1 : ℝ) ≤ E x ∧ E x ≤ 2 := fun x ↦ by
    have hexp_pos : 0 < Real.exp (-‖x‖ ^ 2) := Real.exp_pos _
    have hexp_le : Real.exp (-‖x‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
    rw [hE_eq]
    exact ⟨by linarith, by linarith⟩
  have hE_ne : ∃ x y, E x ≠ E y := by
    refine ⟨0, EuclideanSpace.single (0 : Fin 1) (1 : ℝ), ?_⟩
    have hne : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ≠ 0 := by
      intro heq
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) heq
      simp [EuclideanSpace.single] at h0
    linarith [hE0, hE_uniq _ hne]
  have hmass : speciesMass g = 1 := speciesMass_intervalBoxDensity 0 1
  have hg_nn : ∀ x, 0 ≤ g x := intervalBoxDensity_nonneg 0 zero_le_one
  have hg_int : Integrable g volume := integrable_intervalBoxDensity 0 1
  have hE_meas : Measurable E := hE_cinf.continuous.measurable
  have hlim_zero : Tendsto (fun α : ℝ ↦ -(1 / α) * gibbsPartition E α g) atTop (𝓝 0) := by
    have hlow : Tendsto (fun α : ℝ ↦ -(1 / α) * Real.exp (-α)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun α : ℝ ↦ -(1 / α)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id |>.neg
      have hexp : Tendsto (fun α : ℝ ↦ Real.exp (-α)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      simpa using hinv.mul hexp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · refine eventually_atTop.mpr ⟨1, fun α hα ↦ ?_⟩
      have hα_pos : 0 < α := zero_lt_one.trans_le hα
      have hpart := (gibbsPartition_bounds hα_pos.le hE_meas hg_nn hg_int hmass
        (fun x ↦ (hE_bounds x).1) (fun x ↦ (hE_bounds x).2)).2
      rw [mul_one] at hpart
      have hneg_nonpos : -(1 / α) ≤ 0 := neg_nonpos.mpr (one_div_nonneg.mpr hα_pos.le)
      exact mul_le_mul_of_nonpos_left hpart hneg_nonpos
    · refine eventually_atTop.mpr ⟨1, fun α hα ↦ ?_⟩
      have hα_pos : 0 < α := zero_lt_one.trans_le hα
      have hpart_nn : 0 ≤ gibbsPartition E α g :=
        (gibbsPartition_pos hα_pos.le hE_meas hg_nn hg_int hmass
          (fun x ↦ (hE_bounds x).1) (fun x ↦ (hE_bounds x).2)).le
      have hneg_nonpos : -(1 / α) ≤ 0 := neg_nonpos.mpr (one_div_nonneg.mpr hα_pos.le)
      exact mul_nonpos_of_nonpos_of_nonneg hneg_nonpos hpart_nn
  have hlim_log :
      Tendsto (fun α : ℝ ↦ -(1 / α) * Real.log (gibbsPartition E α g)) atTop (𝓝 1) := by
    have hlap := (laplace_principle_gibbsModulus_tendsto_zero hE_cinf.continuous hg_nn hg_int
      hmass (fun x ↦ (hE_bounds x).1) hE0 (fun r hr ↦ intervalBoxDensity_ball_pos hr)).1
    have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add hlap
    rw [add_zero] at hadd
    refine hadd.congr fun α ↦ ?_
    rw [gibbsModulus_def]
    ring
  exact ⟨hmass, hE_cinf, hE_ne, hE0, hE_uniq, hE_bounds,
    fun r hr ↦ intervalBoxDensity_ball_pos hr, hlim_zero, hlim_log⟩

/-! ### Counterexample 6: Laplacian vs. Hessian bound under anisotropic diffusion -/

private noncomputable def ce6Proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0

private noncomputable def ce6Proj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1

private noncomputable def ce6A : ℝ := Real.exp 5

private noncomputable def ce6H (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ce6Proj0 x ^ 2 - ce6Proj1 x ^ 2

private noncomputable def ce6S (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ce6Proj0 x ^ 2 + ce6Proj1 x ^ 2

private noncomputable def ce6Chi (s : ℝ) : ℝ :=
  Real.log (ce6A + s) - Real.log (1 + s)

private noncomputable def ce6ChiDeriv (s : ℝ) : ℝ :=
  (ce6A + s)⁻¹ - (1 + s)⁻¹

private noncomputable def ce6ChiDeriv2 (s : ℝ) : ℝ :=
  -((ce6A + s) ^ 2)⁻¹ + ((1 + s) ^ 2)⁻¹

private noncomputable def ce6G0 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * ce6Proj0 x * ce6Chi (ce6S x) + 2 * ce6Proj0 x * ce6H x * ce6ChiDeriv (ce6S x)

private noncomputable def ce6G1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(2 * ce6Proj1 x * ce6Chi (ce6S x)) + 2 * ce6Proj1 x * ce6H x * ce6ChiDeriv (ce6S x)

private noncomputable def ce6E (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ce6A + ce6H x * ce6Chi (ce6S x)

private lemma ce6A_gt_one : 1 < ce6A := by
  rw [ce6A]; exact Real.one_lt_exp_iff.mpr (by norm_num)

private lemma ce6S_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ ce6S x := by
  dsimp only [ce6S]; positivity

private lemma abs_ce6H_le_ce6S (x : EuclideanSpace ℝ (Fin 2)) : |ce6H x| ≤ ce6S x := by
  dsimp only [ce6H, ce6S]
  rw [abs_le]
  exact ⟨by nlinarith [sq_nonneg (ce6Proj0 x), sq_nonneg (ce6Proj1 x)],
    by nlinarith [sq_nonneg (ce6Proj0 x), sq_nonneg (ce6Proj1 x)]⟩

private lemma ce6Chi_bounds {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ ce6Chi s ∧ ce6Chi s ≤ (ce6A - 1) / (1 + s) := by
  have hA1 : 1 < ce6A := ce6A_gt_one
  have h1 : 0 < 1 + s := by linarith
  have h2 : 0 < ce6A + s := by linarith
  refine ⟨?_, ?_⟩
  · dsimp only [ce6Chi]
    have hlog := Real.log_le_log h1 (by linarith : 1 + s ≤ ce6A + s)
    linarith
  · dsimp only [ce6Chi]
    rw [← Real.log_div h2.ne' h1.ne']
    have hpos : 0 < (ce6A + s) / (1 + s) := div_pos h2 h1
    have hle := Real.log_le_sub_one_of_pos hpos
    have hsub : (ce6A + s) / (1 + s) - 1 = (ce6A - 1) / (1 + s) := by
      field_simp [h1.ne']; ring
    linarith

private lemma ce6E_bounds (x : EuclideanSpace ℝ (Fin 2)) :
    1 ≤ ce6E x ∧ ce6E x ≤ 2 * ce6A := by
  have hs := ce6S_nonneg x
  have h1 : 0 < 1 + ce6S x := by linarith
  obtain ⟨hchi_nn, hchi_le⟩ := ce6Chi_bounds hs
  have hA1 : 1 < ce6A := ce6A_gt_one
  have hprod : |ce6H x * ce6Chi (ce6S x)| ≤ ce6A - 1 := by
    rw [abs_mul, abs_of_nonneg hchi_nn]
    calc
      |ce6H x| * ce6Chi (ce6S x) ≤ ce6S x * ((ce6A - 1) / (1 + ce6S x)) :=
        mul_le_mul (abs_ce6H_le_ce6S x) hchi_le hchi_nn hs
      _ = (ce6A - 1) * (ce6S x / (1 + ce6S x)) := by ring
      _ ≤ (ce6A - 1) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        rw [div_le_one h1]; linarith
      _ = ce6A - 1 := mul_one _
  obtain ⟨hlo, hhi⟩ := abs_le.mp hprod
  dsimp only [ce6E]
  exact ⟨by linarith, by linarith⟩

private lemma contDiff_ce6E : ContDiff ℝ 2 ce6E := by
  have h0 : ContDiff ℝ 2 ce6Proj0 := ce6Proj0.contDiff
  have h1 : ContDiff ℝ 2 ce6Proj1 := ce6Proj1.contDiff
  have hH : ContDiff ℝ 2 ce6H := (h0.pow 2).sub (h1.pow 2)
  have hS : ContDiff ℝ 2 ce6S := (h0.pow 2).add (h1.pow 2)
  have hlogA : ContDiff ℝ 2 (fun x ↦ Real.log (ce6A + ce6S x)) :=
    (contDiff_const.add hS).log fun x ↦ by linarith [ce6A_gt_one, ce6S_nonneg x]
  have hlog1 : ContDiff ℝ 2 (fun x ↦ Real.log (1 + ce6S x)) :=
    (contDiff_const.add hS).log fun x ↦ by linarith [ce6S_nonneg x]
  exact contDiff_const.add (hH.mul (hlogA.sub hlog1))

private lemma hasDerivAt_ce6Chi {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt ce6Chi (ce6ChiDeriv s) s := by
  have h1 : 0 < 1 + s := by linarith
  have h2 : 0 < ce6A + s := by linarith [ce6A_gt_one]
  have hdA : HasDerivAt (fun u : ℝ ↦ Real.log (ce6A + u)) ((ce6A + s)⁻¹) s := by
    have h := ((hasDerivAt_id s).const_add ce6A).log h2.ne'
    simpa only [id_eq, one_div] using h
  have hd1 : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) ((1 + s)⁻¹) s := by
    have h := ((hasDerivAt_id s).const_add 1).log h1.ne'
    simpa only [id_eq, one_div] using h
  exact hdA.sub hd1

private lemma hasDerivAt_ce6ChiDeriv {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt ce6ChiDeriv (ce6ChiDeriv2 s) s := by
  have h1 : 0 < 1 + s := by linarith
  have h2 : 0 < ce6A + s := by linarith [ce6A_gt_one]
  have hdA : HasDerivAt (fun u : ℝ ↦ (ce6A + u)⁻¹) (-((ce6A + s) ^ 2)⁻¹) s := by
    have h := ((hasDerivAt_id s).const_add ce6A).inv h2.ne'
    exact h.congr_deriv (by simp [neg_div, one_div])
  have hd1 : HasDerivAt (fun u : ℝ ↦ (1 + u)⁻¹) (-((1 + s) ^ 2)⁻¹) s := by
    have h := ((hasDerivAt_id s).const_add 1).inv h1.ne'
    exact h.congr_deriv (by simp [neg_div, one_div])
  exact (hdA.sub hd1).congr_deriv (by dsimp only [ce6ChiDeriv2]; ring)

private lemma hasFDerivAt_proj_sq (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y ↦ L y ^ 2) ((2 * L x) • L) x := by
  have h := (L.hasFDerivAt (x := x)).mul (L.hasFDerivAt (x := x))
  have hfn : (⇑L * ⇑L : EuclideanSpace ℝ (Fin 2) → ℝ) = fun y ↦ L y ^ 2 :=
    funext fun y ↦ (sq (L y)).symm
  rw [hfn] at h
  refine h.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma hasFDerivAt_ce6H (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt ce6H ((2 * ce6Proj0 x) • ce6Proj0 - (2 * ce6Proj1 x) • ce6Proj1) x :=
  (hasFDerivAt_proj_sq ce6Proj0 x).sub (hasFDerivAt_proj_sq ce6Proj1 x)

private lemma hasFDerivAt_ce6S (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt ce6S ((2 * ce6Proj0 x) • ce6Proj0 + (2 * ce6Proj1 x) • ce6Proj1) x :=
  (hasFDerivAt_proj_sq ce6Proj0 x).add (hasFDerivAt_proj_sq ce6Proj1 x)

private lemma hasFDerivAt_ce6E (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt ce6E (ce6G0 x • ce6Proj0 + ce6G1 x • ce6Proj1) x := by
  have hchi : HasFDerivAt (fun y ↦ ce6Chi (ce6S y))
      (ce6ChiDeriv (ce6S x) • ((2 * ce6Proj0 x) • ce6Proj0 + (2 * ce6Proj1 x) • ce6Proj1)) x :=
    (hasDerivAt_ce6Chi (ce6S_nonneg x)).comp_hasFDerivAt x (hasFDerivAt_ce6S x)
  have hprod := ((hasFDerivAt_ce6H x).mul hchi).const_add ce6A
  refine hprod.congr_fderiv ?_
  ext v
  simp only [ce6G0, ce6G1, add_apply, sub_apply, smul_apply, smul_eq_mul]
  ring

private lemma norm_fderiv_ce6E_le (x : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ ce6E x‖ ≤ 4 * ce6A := by
  have hA1 : 1 < ce6A := ce6A_gt_one
  have hs := ce6S_nonneg x
  have h1 : 0 < 1 + ce6S x := by linarith
  have h2 : 0 < ce6A + ce6S x := by linarith
  obtain ⟨hchi_nn, hchi_le⟩ := ce6Chi_bounds hs
  have hchi_le' : ce6Chi (ce6S x) ≤ ce6A / (1 + ce6S x) := by
    refine hchi_le.trans (div_le_div_of_nonneg_right (by linarith) h1.le)
  have hchi'_abs : |ce6ChiDeriv (ce6S x)| ≤ ce6A / ((ce6A + ce6S x) * (1 + ce6S x)) := by
    have heq : ce6ChiDeriv (ce6S x) = -(ce6A - 1) / ((ce6A + ce6S x) * (1 + ce6S x)) := by
      dsimp only [ce6ChiDeriv]; field_simp [h1.ne', h2.ne']; ring
    rw [heq, abs_div, abs_neg, abs_of_pos (by linarith : 0 < ce6A - 1),
      abs_of_pos (mul_pos h2 h1)]
    exact div_le_div_of_nonneg_right (by linarith) (mul_pos h2 h1).le
  have hcoord0 : 2 * |ce6Proj0 x| ≤ 1 + ce6S x := by
    dsimp only [ce6S]
    nlinarith [sq_nonneg (|ce6Proj0 x| - 1), sq_abs (ce6Proj0 x), sq_nonneg (ce6Proj1 x)]
  have hcoord1 : 2 * |ce6Proj1 x| ≤ 1 + ce6S x := by
    dsimp only [ce6S]
    nlinarith [sq_nonneg (|ce6Proj1 x| - 1), sq_abs (ce6Proj1 x), sq_nonneg (ce6Proj0 x)]
  have hH_le : |ce6H x| ≤ ce6A + ce6S x := (abs_ce6H_le_ce6S x).trans (by linarith)
  have hbound_coord (s p : ℝ) (hsgn : s = 1 ∨ s = -1) (hp : 2 * |p| ≤ 1 + ce6S x) :
      |s * (2 * p * ce6Chi (ce6S x)) + 2 * p * ce6H x * ce6ChiDeriv (ce6S x)| ≤ 2 * ce6A := by
    have hs_abs : |s| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have ht1 : |s * (2 * p * ce6Chi (ce6S x))| ≤ ce6A := by
      rw [abs_mul, hs_abs, one_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two,
        abs_of_nonneg hchi_nn]
      calc 2 * |p| * ce6Chi (ce6S x) ≤ (1 + ce6S x) * (ce6A / (1 + ce6S x)) :=
            mul_le_mul hp hchi_le' hchi_nn h1.le
        _ = ce6A := mul_div_cancel₀ _ h1.ne'
    have ht2 : |2 * p * ce6H x * ce6ChiDeriv (ce6S x)| ≤ ce6A := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two]
      calc 2 * |p| * |ce6H x| * |ce6ChiDeriv (ce6S x)|
          ≤ ((1 + ce6S x) * (ce6A + ce6S x)) * (ce6A / ((ce6A + ce6S x) * (1 + ce6S x))) :=
            mul_le_mul (mul_le_mul hp hH_le (abs_nonneg _) h1.le) hchi'_abs
              (abs_nonneg _) (mul_pos h1 h2).le
        _ = ce6A := by field_simp [h1.ne', h2.ne']
    exact (abs_add_le _ _).trans (by linarith)
  have hb0 : |ce6G0 x| ≤ 2 * ce6A := by
    simpa [ce6G0] using hbound_coord 1 (ce6Proj0 x) (Or.inl rfl) hcoord0
  have hb1 : |ce6G1 x| ≤ 2 * ce6A := by
    rw [show ce6G1 x = (-1) * (2 * ce6Proj1 x * ce6Chi (ce6S x)) +
        2 * ce6Proj1 x * ce6H x * ce6ChiDeriv (ce6S x) by dsimp [ce6G1]; ring]
    exact hbound_coord (-1) (ce6Proj1 x) (Or.inr rfl) hcoord1
  have hp0 : ‖ce6Proj0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul]; exact PiLp.norm_apply_le v 0
  have hp1 : ‖ce6Proj1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul]; exact PiLp.norm_apply_le v 1
  rw [(hasFDerivAt_ce6E x).fderiv]
  refine (norm_add_le _ _).trans ?_
  have hsm0 : ‖ce6G0 x • ce6Proj0‖ ≤ |ce6G0 x| := (ContinuousLinearMap.opNorm_smul_le _ _).trans
    (by rw [Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg _) hp0)
  have hsm1 : ‖ce6G1 x • ce6Proj1‖ ≤ |ce6G1 x| := (ContinuousLinearMap.opNorm_smul_le _ _).trans
    (by rw [Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg _) hp1)
  linarith

private lemma ce6_fderiv2_diag (x : EuclideanSpace ℝ (Fin 2)) :
    let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
    fderiv ℝ (fderiv ℝ ce6E) x (e 0) (e 0) =
      2 * ce6Chi (ce6S x) + (8 * ce6Proj0 x ^ 2 + 2 * ce6H x) * ce6ChiDeriv (ce6S x) +
        4 * ce6Proj0 x ^ 2 * ce6H x * ce6ChiDeriv2 (ce6S x) ∧
    fderiv ℝ (fderiv ℝ ce6E) x (e 1) (e 1) =
      -2 * ce6Chi (ce6S x) + (-8 * ce6Proj1 x ^ 2 + 2 * ce6H x) * ce6ChiDeriv (ce6S x) +
        4 * ce6Proj1 x ^ 2 * ce6H x * ce6ChiDeriv2 (ce6S x) := by
  dsimp only
  have hfd : fderiv ℝ ce6E = fun y ↦ ce6G0 y • ce6Proj0 + ce6G1 y • ce6Proj1 :=
    funext fun y ↦ (hasFDerivAt_ce6E y).fderiv
  have hS := hasFDerivAt_ce6S x
  have hH := hasFDerivAt_ce6H x
  have hchi := (hasDerivAt_ce6Chi (ce6S_nonneg x)).comp_hasFDerivAt x hS
  have hchi' := (hasDerivAt_ce6ChiDeriv (ce6S_nonneg x)).comp_hasFDerivAt x hS
  have h2p0 : HasFDerivAt (fun y ↦ 2 * ce6Proj0 y) ((2 : ℝ) • ce6Proj0) x :=
    ce6Proj0.hasFDerivAt.const_mul 2
  have h2p1 : HasFDerivAt (fun y ↦ 2 * ce6Proj1 y) ((2 : ℝ) • ce6Proj1) x :=
    ce6Proj1.hasFDerivAt.const_mul 2
  have hG0 := (h2p0.mul hchi).add ((h2p0.mul hH).mul hchi')
  have hG1 := (h2p1.mul hchi).neg.add ((h2p1.mul hH).mul hchi')
  have h2_raw := (hG0.smul_const ce6Proj0).add (hG1.smul_const ce6Proj1)
  have h2_eq :
      ((fun y ↦
          ((fun y ↦ 2 * ce6Proj0 y) * ce6Chi ∘ ce6S +
            (fun y ↦ 2 * ce6Proj0 y) * ce6H * ce6ChiDeriv ∘ ce6S) y • ce6Proj0) +
        fun y ↦
          (-((fun y ↦ 2 * ce6Proj1 y) * ce6Chi ∘ ce6S) +
            (fun y ↦ 2 * ce6Proj1 y) * ce6H * ce6ChiDeriv ∘ ce6S) y • ce6Proj1) =
      fderiv ℝ ce6E := by
    rw [hfd]
    funext y
    rfl
  rw [h2_eq] at h2_raw
  have h00 : ce6Proj0 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 1 := by
    simp [ce6Proj0, EuclideanSpace.single]
  have h01 : ce6Proj0 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0 := by
    simp [ce6Proj0, EuclideanSpace.single]
  have h10 : ce6Proj1 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 0 := by
    simp [ce6Proj1, EuclideanSpace.single]
  have h11 : ce6Proj1 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 1 := by
    simp [ce6Proj1, EuclideanSpace.single]
  rw [h2_raw.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, sub_apply, neg_apply, smul_apply,
    smul_eq_mul, Pi.mul_apply, Function.comp_apply, h00, h01, h10, h11]
  constructor <;> ring

private lemma abs_ce6_laplacian_le (x : EuclideanSpace ℝ (Fin 2)) :
    |∑ i : Fin 2, fderiv ℝ (fderiv ℝ ce6E) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))| ≤ 8 := by
  obtain ⟨hd0, hd1⟩ := ce6_fderiv2_diag x
  have hsum : ∑ i : Fin 2, fderiv ℝ (fderiv ℝ ce6E) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) =
      4 * ce6H x * (3 * ce6ChiDeriv (ce6S x) + ce6S x * ce6ChiDeriv2 (ce6S x)) := by
    rw [Fin.sum_univ_two, hd0, hd1]
    dsimp only [ce6S, ce6H]
    ring
  rw [hsum]
  set s := ce6S x
  have hs : 0 ≤ s := ce6S_nonneg x
  have hA1 : 1 < ce6A := ce6A_gt_one
  have h1 : 0 < 1 + s := by linarith
  have h2 : 0 < ce6A + s := by linarith
  have hrew : 3 * ce6ChiDeriv s + s * ce6ChiDeriv2 s =
      (3 * ce6A + 2 * s) / (ce6A + s) ^ 2 - (3 + 2 * s) / (1 + s) ^ 2 := by
    dsimp only [ce6ChiDeriv, ce6ChiDeriv2]
    field_simp [h1.ne', h2.ne']
    ring
  rw [hrew]
  set T₁ := s * (3 * ce6A + 2 * s) / (ce6A + s) ^ 2
  set T₂ := s * (3 + 2 * s) / (1 + s) ^ 2
  have hT₁_nn : 0 ≤ T₁ := by dsimp only [T₁]; positivity
  have hT₁_le : T₁ ≤ 2 := by
    dsimp only [T₁]
    rw [div_le_iff₀ (sq_pos_of_pos h2)]
    nlinarith
  have hT₂_nn : 0 ≤ T₂ := by dsimp only [T₂]; positivity
  have hT₂_le : T₂ ≤ 2 := by
    dsimp only [T₂]
    rw [div_le_iff₀ (sq_pos_of_pos h1)]
    nlinarith
  have hdiff_le : |T₁ - T₂| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hfactor : s * |(3 * ce6A + 2 * s) / (ce6A + s) ^ 2 - (3 + 2 * s) / (1 + s) ^ 2| =
      |T₁ - T₂| := by
    calc
      s * |(3 * ce6A + 2 * s) / (ce6A + s) ^ 2 - (3 + 2 * s) / (1 + s) ^ 2|
        = |s| * |(3 * ce6A + 2 * s) / (ce6A + s) ^ 2 - (3 + 2 * s) / (1 + s) ^ 2| := by
            rw [abs_of_nonneg hs]
      _ = |s * ((3 * ce6A + 2 * s) / (ce6A + s) ^ 2 - (3 + 2 * s) / (1 + s) ^ 2)| :=
            (abs_mul _ _).symm
      _ = |T₁ - T₂| := by congr 1; dsimp only [T₁, T₂]; ring
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  calc
    4 * |ce6H x| * |(3 * ce6A + 2 * s) / (ce6A + s) ^ 2 - (3 + 2 * s) / (1 + s) ^ 2|
      ≤ 4 * s * |(3 * ce6A + 2 * s) / (ce6A + s) ^ 2 - (3 + 2 * s) / (1 + s) ^ 2| := by
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        exact mul_le_mul_of_nonneg_left (abs_ce6H_le_ce6S x) (by norm_num)
    _ = 4 * |T₁ - T₂| := by rw [mul_assoc, hfactor]
    _ ≤ 4 * 2 := mul_le_mul_of_nonneg_left hdiff_le (by norm_num)
    _ = 8 := by norm_num

/-- Counterexample showing that a uniform Laplacian bound `|ΔE| ≤ c₂` does not control the
anisotropic second-order diffusion trace: on `EuclideanSpace ℝ (Fin 2)` under `.anisotropic`
diffusion (`diffusionDimFactor .anisotropic 2 = 1`), the globally bounded, strictly positive
`C^2` objective `E(x) = e^5 + (x₀^2 - x₁^2) (log (e^5 + ‖x‖^2) - log (1 + ‖x‖^2))` satisfies
`1 ≤ E x ≤ 2 e^5`, `‖∇E(x)‖ ≤ 4 e^5`, and `|ΔE(x)| ≤ 8` everywhere on `ℝ^2`, yet at `x = 0` and
`xHat = e₀` (`‖xHat - x‖ = 1`), the exact anisotropic second-order diffusion trace
`∑ i, D²E(x)(D(xHat - x) e_i, D(xHat - x) e_i) = 10` both disagrees with
`ΔE(0) * k * ‖xHat - 0‖^2 = 0` and strictly exceeds `c₂ * k * ‖xHat - 0‖^2 = 8`, necessitating a
uniform Hessian operator-norm bound `sup ‖∇²E‖ ≤ c₂`. -/
theorem counterexample_prop2_laplacian_vs_hessian :
    ∃ (E : EuclideanSpace ℝ (Fin 2) → ℝ) (x xHat : EuclideanSpace ℝ (Fin 2))
      (eMin eMax c₁ c₂ : ℝ),
      let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
      let col : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦
        WithLp.toLp 2 (diffusionMatrix .anisotropic (xHat - x) *ᵥ (e i).ofLp)
      let lap : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
        ∑ i : Fin 2, fderiv ℝ (fderiv ℝ E) z (e i) (e i)
      0 < eMin ∧ eMin ≤ eMax ∧ 0 < c₁ ∧ 0 < c₂ ∧
      (∀ z, eMin ≤ E z) ∧ (∀ z, E z ≤ eMax) ∧
      ContDiff ℝ 2 E ∧
      (∀ z, ‖fderiv ℝ E z‖ ≤ c₁) ∧
      (∀ z, |lap z| ≤ c₂) ∧
      lap x * diffusionDimFactor .anisotropic 2 * ‖xHat - x‖ ^ 2 ≠
        ∑ i : Fin 2, fderiv ℝ (fderiv ℝ E) x (col i) (col i) ∧
      c₂ * diffusionDimFactor .anisotropic 2 * ‖xHat - x‖ ^ 2 <
        |∑ i : Fin 2, fderiv ℝ (fderiv ℝ E) x (col i) (col i)| := by
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  refine ⟨ce6E, 0, e 0, 1, 2 * ce6A, 4 * ce6A, 8, ?_⟩
  dsimp only
  have hA1 : 1 < ce6A := ce6A_gt_one
  have hcol0 :
      WithLp.toLp 2 (diffusionMatrix .anisotropic (e 0 - 0) *ᵥ (e 0).ofLp) = e 0 := by
    ext i
    fin_cases i <;>
      simp [e, diffusionMatrix_anisotropic, Matrix.mulVec, dotProduct, EuclideanSpace.single]
  have hcol1 :
      WithLp.toLp 2 (diffusionMatrix .anisotropic (e 0 - 0) *ᵥ (e 1).ofLp) = 0 := by
    ext i
    fin_cases i <;>
      simp [e, diffusionMatrix_anisotropic, Matrix.mulVec, dotProduct, EuclideanSpace.single]
  have hnorm_e0 : ‖e 0 - (0 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    simp [e]
  obtain ⟨hd0, hd1⟩ := ce6_fderiv2_diag 0
  have hp00 : ce6Proj0 0 = 0 := map_zero ce6Proj0
  have hp10 : ce6Proj1 0 = 0 := map_zero ce6Proj1
  have hS0 : ce6S 0 = 0 := by simp [ce6S, hp00, hp10]
  have hH0 : ce6H 0 = 0 := by simp [ce6H, hp00, hp10]
  have hchi0 : ce6Chi 0 = 5 := by
    simp [ce6Chi, ce6A, Real.log_exp]
  have hd0_val : fderiv ℝ (fderiv ℝ ce6E) 0 (e 0) (e 0) = 10 := by
    rw [hd0, hp00, hS0, hH0, hchi0]; norm_num
  have hd1_val : fderiv ℝ (fderiv ℝ ce6E) 0 (e 1) (e 1) = -10 := by
    rw [hd1, hp10, hS0, hH0, hchi0]; norm_num
  have htrace :
      ∑ i : Fin 2, fderiv ℝ (fderiv ℝ ce6E) 0
        (WithLp.toLp 2 (diffusionMatrix .anisotropic (e 0 - 0) *ᵥ (e i).ofLp))
        (WithLp.toLp 2 (diffusionMatrix .anisotropic (e 0 - 0) *ᵥ (e i).ofLp)) = 10 := by
    rw [Fin.sum_univ_two, hcol0, hcol1, hd0_val]
    simp
  have hlap0 :
      ∑ i : Fin 2, fderiv ℝ (fderiv ℝ ce6E) 0 (e i) (e i) = 0 := by
    rw [Fin.sum_univ_two, hd0_val, hd1_val]; norm_num
  refine ⟨zero_lt_one, by linarith, by linarith, by norm_num,
    fun z ↦ (ce6E_bounds z).1, fun z ↦ (ce6E_bounds z).2,
    contDiff_ce6E, norm_fderiv_ce6E_le, abs_ce6_laplacian_le, ?_, ?_⟩
  · rw [hlap0, htrace, diffusionDimFactor_anisotropic, hnorm_e0]
    norm_num
  · rw [htrace, diffusionDimFactor_anisotropic, hnorm_e0]
    norm_num

/-! ### Joint non-vacuity witnesses for Proposition 2 (`prop2_convergence_to_global_minimizer`) -/

private lemma exp_1_5000_bounds :
    1 ≤ Real.exp (1 / 5000) ∧ Real.exp (1 / 5000) ≤ 5000 / 4999 := by
  have hb_le : Real.exp (1 / 5000) ≤ 5000 / 4999 := by
    have h1 : (4999 / 5000 : ℝ) ≤ Real.exp (-(1 / 5000)) := by
      linarith [Real.add_one_le_exp (-(1 / 5000 : ℝ))]
    rw [show Real.exp (1 / 5000) = (Real.exp (-(1 / 5000)))⁻¹ by rw [Real.exp_neg, inv_inv]]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  exact ⟨Real.one_le_exp (by norm_num), hb_le⟩

private lemma isHurwitz_of_exp_1_5000 {α eMin eMax : ℝ}
    (hb_eq : gibbsUpperFactor α eMin eMax = Real.exp (1 / 5000)) :
    IsHurwitzMomentParams .anisotropic 1 α 1 1 10 1 eMin eMax := by
  have hρ₀ : stationaryFollowerFraction 1 1 = 1 / 2 := by
    rw [stationaryFollowerFraction_def]; norm_num
  have hρ₁ : stationaryLeaderFraction 1 1 = 1 / 2 := by
    rw [stationaryLeaderFraction_def]; norm_num
  have hσ_eq : effectiveDiffusionCoeff .anisotropic 1 1 α eMin eMax = Real.exp (1 / 5000) := by
    rw [effectiveDiffusionCoeff_def, hb_eq, diffusionDimFactor_anisotropic]; ring
  obtain ⟨hb_ge, hb_le⟩ := exp_1_5000_bounds
  refine
    { diag_variance_pos := by rw [hσ_eq]; linarith
      diag_mean_pos := by norm_num
      det_pos := by
        rw [hσ_eq, hρ₀, hρ₁, hb_eq]
        have h1 : 0 ≤ Real.exp (1 / 5000) * (1 / 2) * (1 / 2) + 1 * (1 / 2) + 1 * (1 / 2) ∧
            Real.exp (1 / 5000) * (1 / 2) * (1 / 2) + 1 * (1 / 2) + 1 * (1 / 2) ≤ 4 / 3 := by
          constructor <;> linarith
        have h2 : 0 ≤ 10 ^ 2 * (Real.exp (1 / 5000) - 1) / ((1 + 1 + 10) * (1 / 2) ^ 2) ∧
            10 ^ 2 * (Real.exp (1 / 5000) - 1) / ((1 + 1 + 10) * (1 / 2) ^ 2) ≤ 1 / 100 := by
          constructor <;> linarith
        nlinarith }

private lemma isHurwitz_prop2_witness :
    IsHurwitzMomentParams .anisotropic 1 (1 / 10) 1 1 10 1 (999 / 1000) (1001 / 1000) :=
  isHurwitz_of_exp_1_5000 (by rw [gibbsUpperFactor_def]; norm_num)

private lemma hurwitzLyapunovWeight_def (kind : DiffusionKind) (d : ℕ)
    (α π_LF π_FL ν_F σ_F eMin eMax : ℝ) :
    hurwitzLyapunovWeight kind d α π_LF π_FL ν_F σ_F eMin eMax =
      ((ν_F ^ 2 * (gibbsUpperFactor α eMin eMax - 1) /
          ((π_FL + π_LF + ν_F) * stationaryLeaderFraction π_LF π_FL ^ 2)) /
          (2 * ν_F - effectiveDiffusionCoeff kind d σ_F α eMin eMax) +
        (π_FL + π_LF + ν_F) /
          (effectiveDiffusionCoeff kind d σ_F α eMin eMax * stationaryFollowerFraction π_LF π_FL *
            stationaryLeaderFraction π_LF π_FL +
            π_LF * stationaryLeaderFraction π_LF π_FL +
            π_FL * stationaryFollowerFraction π_LF π_FL)) / 2 :=
  rfl

private lemma hurwitzDecayRate_def (kind : DiffusionKind) (d : ℕ)
    (α π_LF π_FL ν_F σ_F eMin eMax : ℝ) :
    hurwitzDecayRate kind d α π_LF π_FL ν_F σ_F eMin eMax =
      min ((hurwitzLyapunovWeight kind d α π_LF π_FL ν_F σ_F eMin eMax *
          (2 * ν_F - effectiveDiffusionCoeff kind d σ_F α eMin eMax) -
          ν_F ^ 2 * (gibbsUpperFactor α eMin eMax - 1) /
            ((π_FL + π_LF + ν_F) * stationaryLeaderFraction π_LF π_FL ^ 2)) /
          hurwitzLyapunovWeight kind d α π_LF π_FL ν_F σ_F eMin eMax)
        ((π_FL + π_LF + ν_F) -
          hurwitzLyapunovWeight kind d α π_LF π_FL ν_F σ_F eMin eMax *
          (effectiveDiffusionCoeff kind d σ_F α eMin eMax * stationaryFollowerFraction π_LF π_FL *
            stationaryLeaderFraction π_LF π_FL +
            π_LF * stationaryLeaderFraction π_LF π_FL +
            π_FL * stationaryFollowerFraction π_LF π_FL)) :=
  rfl

private lemma hurwitzWeight_decay_of_exp_1_5000 {α eMin eMax : ℝ}
    (hb_eq : gibbsUpperFactor α eMin eMax = Real.exp (1 / 5000)) :
    4 ≤ hurwitzLyapunovWeight .anisotropic 1 α 1 1 10 1 eMin eMax ∧
      hurwitzLyapunovWeight .anisotropic 1 α 1 1 10 1 eMin eMax ≤ 5 ∧
      5 ≤ hurwitzDecayRate .anisotropic 1 α 1 1 10 1 eMin eMax := by
  have hρ₀ : stationaryFollowerFraction 1 1 = 1 / 2 := by
    rw [stationaryFollowerFraction_def]; norm_num
  have hρ₁ : stationaryLeaderFraction 1 1 = 1 / 2 := by
    rw [stationaryLeaderFraction_def]; norm_num
  have hσ_eq : effectiveDiffusionCoeff .anisotropic 1 1 α eMin eMax = Real.exp (1 / 5000) := by
    rw [effectiveDiffusionCoeff_def, hb_eq, diffusionDimFactor_anisotropic]; ring
  obtain ⟨hb_ge, hb_le⟩ := exp_1_5000_bounds
  set σTilde := effectiveDiffusionCoeff .anisotropic 1 1 α eMin eMax
  set bHigh := gibbsUpperFactor α eMin eMax
  set a₁₁ := 2 * 10 - σTilde
  set a₁₂ := σTilde * (1 / 2) * (1 / 2) + 1 * (1 / 2) + 1 * (1 / 2)
  set a₂₁ := 10 ^ 2 * (bHigh - 1) / ((1 + 1 + 10) * (1 / 2) ^ 2)
  set a₂₂ : ℝ := 1 + 1 + 10
  have ha₁₁_lo : 18 ≤ a₁₁ := by dsimp [a₁₁]; rw [hσ_eq]; linarith
  have ha₁₁_hi : a₁₁ ≤ 19 := by dsimp [a₁₁]; rw [hσ_eq]; linarith
  have ha₁₂_lo : 5 / 4 ≤ a₁₂ := by dsimp [a₁₂]; rw [hσ_eq]; linarith
  have ha₁₂_hi : a₁₂ ≤ 4 / 3 := by dsimp [a₁₂]; rw [hσ_eq]; linarith
  have ha₂₁_nn : 0 ≤ a₂₁ := by dsimp [a₂₁]; rw [hb_eq]; linarith
  have ha₂₁_hi : a₂₁ ≤ 1 / 100 := by dsimp [a₂₁]; rw [hb_eq]; linarith
  have ha₂₂_eq : a₂₂ = 12 := by norm_num [a₂₂]
  have hq1_nn : 0 ≤ a₂₁ / a₁₁ := div_nonneg ha₂₁_nn (by linarith)
  have hq1_hi : a₂₁ / a₁₁ ≤ 1 / 100 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hq2_lo : 9 ≤ a₂₂ / a₁₂ := by rw [ha₂₂_eq, le_div_iff₀ (by linarith)]; linarith
  have hq2_hi : a₂₂ / a₁₂ ≤ 48 / 5 := by rw [ha₂₂_eq, div_le_iff₀ (by linarith)]; linarith
  set κ := hurwitzLyapunovWeight .anisotropic 1 α 1 1 10 1 eMin eMax
  have hκ_eq : κ = (a₂₁ / a₁₁ + a₂₂ / a₁₂) / 2 := by
    rw [show κ = hurwitzLyapunovWeight .anisotropic 1 α 1 1 10 1 eMin eMax from rfl,
      hurwitzLyapunovWeight_def, hρ₀, hρ₁]
  have hκ_lo : 4 ≤ κ := by rw [hκ_eq]; linarith
  have hκ_hi : κ ≤ 5 := by rw [hκ_eq]; linarith
  have hμ_eq :
      hurwitzDecayRate .anisotropic 1 α 1 1 10 1 eMin eMax =
        min ((κ * a₁₁ - a₂₁) / κ) (a₂₂ - κ * a₁₂) := by
    rw [hurwitzDecayRate_def, hρ₀, hρ₁]
  refine ⟨hκ_lo, hκ_hi, ?_⟩
  rw [hμ_eq]
  refine le_min ?_ (by rw [ha₂₂_eq]; nlinarith)
  rw [le_div_iff₀ (by linarith)]
  nlinarith

private lemma box_subpopVariance_and_meanDiff_le :
    let ρ₀ := stationaryFollowerFraction 1 1
    let ρ₁ := stationaryLeaderFraction 1 1
    let f₀ : EuclideanSpace ℝ (Fin 1) → ℝ := intervalBoxDensity 0 (1 / 2)
    let f₁ : EuclideanSpace ℝ (Fin 1) → ℝ := intervalBoxDensity 2 (1 / 2)
    totalSubpopVariance ρ₀ ρ₁ f₀ f₁ ≤ 5 ∧
      ‖normFirstMoment ρ₀ f₀ - normFirstMoment ρ₁ f₁‖ ^ 2 ≤ 16 := by
  dsimp only
  have hρ₀ : stationaryFollowerFraction 1 1 = 1 / 2 := by
    rw [stationaryFollowerFraction_def]; norm_num
  have hρ₁ : stationaryLeaderFraction 1 1 = 1 / 2 := by
    rw [stationaryLeaderFraction_def]; norm_num
  have hbox0 : ∀ x : EuclideanSpace ℝ (Fin 1), x.ofLp 0 ∈ Icc 0 (0 + 1) → ‖x‖ ≤ 1 := fun x hx ↦ by
    rw [norm_fin1_eq_abs, abs_le]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hbox2 : ∀ x : EuclideanSpace ℝ (Fin 1), x.ofLp 0 ∈ Icc 2 (2 + 1) → ‖x‖ ≤ 3 := fun x hx ↦ by
    rw [norm_fin1_eq_abs, abs_le]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨?_, ?_⟩
  · have hv₀ : speciesVariance (1 / 2) (intervalBoxDensity 0 (1 / 2)) ≤ 1 / 2 := by
      simpa only [one_pow, mul_one] using speciesVariance_box_le 0 1 hbox0
    have hv₁ : speciesVariance (1 / 2) (intervalBoxDensity 2 (1 / 2)) ≤ 9 / 2 := by
      have h := speciesVariance_box_le 2 3 hbox2
      norm_num at h
      exact h
    rw [totalSubpopVariance_def, hρ₀, hρ₁]
    linarith
  · have hm0 : ‖normFirstMoment (1 / 2) (intervalBoxDensity 0 (1 / 2))‖ ≤ 1 :=
      norm_normFirstMoment_box_le 0 1 hbox0
    have hm1 : ‖normFirstMoment (1 / 2) (intervalBoxDensity 2 (1 / 2))‖ ≤ 3 :=
      norm_normFirstMoment_box_le 2 3 hbox2
    have htri : ‖normFirstMoment (stationaryFollowerFraction 1 1) (intervalBoxDensity 0 (1 / 2)) -
        normFirstMoment (stationaryLeaderFraction 1 1) (intervalBoxDensity 2 (1 / 2))‖ ≤ 4 := by
      rw [hρ₀, hρ₁]
      exact (norm_sub_le _ _).trans (by linarith)
    nlinarith [norm_nonneg (normFirstMoment (stationaryFollowerFraction 1 1)
      (intervalBoxDensity 0 (1 / 2)) -
      normFirstMoment (stationaryLeaderFraction 1 1) (intervalBoxDensity 2 (1 / 2)))]

private lemma wellPreparedThreshold_of_alpha_delta {α δ : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (hprod : α * δ = 1 / 10000) :
    let ρ₀ := stationaryFollowerFraction 1 1
    let ρ₁ := stationaryLeaderFraction 1 1
    let f₀ : EuclideanSpace ℝ (Fin 1) → ℝ := intervalBoxDensity 0 (1 / 2)
    let f₁ : EuclideanSpace ℝ (Fin 1) → ℝ := intervalBoxDensity 2 (1 / 2)
    let V₀ := totalSubpopVariance ρ₀ ρ₁ f₀ f₁
    let W₀ := ‖normFirstMoment ρ₀ f₀ - normFirstMoment ρ₁ f₁‖ ^ 2
    prop2WellPreparedThreshold .anisotropic 1 α 1 1 10 1 δ δ (1 - δ) (1 + δ) V₀ W₀ ≤
      (33 / 1000) * Real.exp (-2 * α * (1 - δ)) := by
  dsimp only
  have hρ₀ : stationaryFollowerFraction 1 1 = 1 / 2 := by
    rw [stationaryFollowerFraction_def]; norm_num
  have hρ₁ : stationaryLeaderFraction 1 1 = 1 / 2 := by
    rw [stationaryLeaderFraction_def]; norm_num
  have hb_eq : gibbsUpperFactor α (1 - δ) (1 + δ) = Real.exp (1 / 5000) := by
    rw [gibbsUpperFactor_def]
    congr 1
    linarith
  obtain ⟨hκ_lo, hκ_hi, hμ₀_lo⟩ := hurwitzWeight_decay_of_exp_1_5000 hb_eq
  obtain ⟨hV₀_le, hW₀_le⟩ := box_subpopVariance_and_meanDiff_le
  set f₀ : EuclideanSpace ℝ (Fin 1) → ℝ := intervalBoxDensity 0 (1 / 2)
  set f₁ : EuclideanSpace ℝ (Fin 1) → ℝ := intervalBoxDensity 2 (1 / 2)
  set ρ₀ := stationaryFollowerFraction 1 1
  set ρ₁ := stationaryLeaderFraction 1 1
  set V₀ := totalSubpopVariance ρ₀ ρ₁ f₀ f₁
  set W₀ := ‖normFirstMoment ρ₀ f₀ - normFirstMoment ρ₁ f₁‖ ^ 2
  set κ := hurwitzLyapunovWeight .anisotropic 1 α 1 1 10 1 (1 - δ) (1 + δ)
  set μ₀ := hurwitzDecayRate .anisotropic 1 α 1 1 10 1 (1 - δ) (1 + δ)
  set C_VW := (1 / κ + ρ₀ * ρ₁) * (κ * V₀ + W₀)
  have hnorm : IsNormalizedTwoSpecies f₀ f₁ ρ₀ ρ₁ := isNormalizedTwoSpecies_box
  have hV₀_nn : 0 ≤ V₀ := totalSubpopVariance_nonneg ρ₀ ρ₁ hnorm.f₀_nonneg hnorm.f₁_nonneg
  have hW₀_nn : 0 ≤ W₀ := sq_nonneg _
  have hCVW_nn : 0 ≤ C_VW := by
    rw [show C_VW = (1 / κ + ρ₀ * ρ₁) * (κ * V₀ + W₀) from rfl, hρ₀, hρ₁]
    positivity
  have hCVW_le : C_VW ≤ 25 := by
    have hk_inv : 1 / κ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hκ_lo
    have h1 : 1 / κ + ρ₀ * ρ₁ ≤ 1 / 2 := by rw [hρ₀, hρ₁]; linarith
    have h1_nn : 0 ≤ 1 / κ + ρ₀ * ρ₁ := by rw [hρ₀, hρ₁]; positivity
    have h2 : κ * V₀ + W₀ ≤ 41 := by nlinarith
    nlinarith
  have hsqrt_CVW : Real.sqrt C_VW ≤ 5 :=
    (Real.sqrt_le_sqrt hCVW_le).trans_eq
      (by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  have hsqrt2 : Real.sqrt 2 ≤ 2 :=
    (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)).trans_eq (Real.sqrt_sq zero_le_two)
  have hdiv1 : 2 * Real.sqrt C_VW / μ₀ ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hdiv2 : C_VW / μ₀ ≤ 5 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hrho1 : 2 * (10 : ℝ) / ρ₁ = 40 := by rw [hρ₁]; norm_num
  have hterm1 : δ * Real.sqrt 2 * (2 * 10 / ρ₁) * (2 * Real.sqrt C_VW / μ₀) ≤ δ * 160 := by
    rw [hrho1]
    have ha : δ * Real.sqrt 2 * 40 ≤ δ * 2 * 40 := by nlinarith
    have ha_nn : 0 ≤ δ * Real.sqrt 2 * 40 := by positivity
    have hb_nn : 0 ≤ 2 * Real.sqrt C_VW / μ₀ := by positivity
    nlinarith
  have hterm2 : δ * 1 ^ 2 * diffusionDimFactor .anisotropic 1 * (C_VW / μ₀) ≤ δ * 5 := by
    rw [diffusionDimFactor_anisotropic]; nlinarith
  have hsum_le :
      δ * Real.sqrt 2 * (2 * 10 / ρ₁) * (2 * Real.sqrt C_VW / μ₀) +
        δ * 1 ^ 2 * diffusionDimFactor .anisotropic 1 * (C_VW / μ₀) ≤ 165 * δ := by
    linarith
  have hpre_nn : 0 ≤ 2 * α * Real.exp (-2 * α * (1 - δ)) := by positivity
  change 2 * α * Real.exp (-2 * α * (1 - δ)) *
      (δ * Real.sqrt 2 * (2 * 10 / ρ₁) * (2 * Real.sqrt C_VW / μ₀) +
        δ * 1 ^ 2 * diffusionDimFactor .anisotropic 1 * (C_VW / μ₀)) ≤
    (33 / 1000) * Real.exp (-2 * α * (1 - δ))
  calc
    2 * α * Real.exp (-2 * α * (1 - δ)) *
        (δ * Real.sqrt 2 * (2 * 10 / ρ₁) * (2 * Real.sqrt C_VW / μ₀) +
          δ * 1 ^ 2 * diffusionDimFactor .anisotropic 1 * (C_VW / μ₀))
      ≤ 2 * α * Real.exp (-2 * α * (1 - δ)) * (165 * δ) :=
        mul_le_mul_of_nonneg_left hsum_le hpre_nn
    _ = 330 * (α * δ) * Real.exp (-2 * α * (1 - δ)) := by ring
    _ = (33 / 1000) * Real.exp (-2 * α * (1 - δ)) := by rw [hprod]; ring

private lemma prop2_wellPrepared_ratio_of_alpha_delta {α δ : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (hprod : α * δ = 1 / 10000) :
    let f₀ : EuclideanSpace ℝ (Fin 1) → ℝ := intervalBoxDensity 0 (1 / 2)
    let f₁ : EuclideanSpace ℝ (Fin 1) → ℝ := intervalBoxDensity 2 (1 / 2)
    let E : EuclideanSpace ℝ (Fin 1) → ℝ := sinPerturbedEnergy δ
    let ρ₀ := stationaryFollowerFraction 1 1
    let ρ₁ := stationaryLeaderFraction 1 1
    let V₀ := totalSubpopVariance ρ₀ ρ₁ f₀ f₁
    let W₀ := ‖normFirstMoment ρ₀ f₀ - normFirstMoment ρ₁ f₁‖ ^ 2
    prop2WellPreparedThreshold .anisotropic 1 α 1 1 10 1 δ δ (1 - δ) (1 + δ) V₀ W₀ /
      (gibbsPartition E α (totalDensity f₀ f₁)) ^ 2 ≤ 3 / 4 := by
  dsimp only
  set f₀ : EuclideanSpace ℝ (Fin 1) → ℝ := intervalBoxDensity 0 (1 / 2)
  set f₁ : EuclideanSpace ℝ (Fin 1) → ℝ := intervalBoxDensity 2 (1 / 2)
  set E : EuclideanSpace ℝ (Fin 1) → ℝ := sinPerturbedEnergy δ
  have hnorm := isNormalizedTwoSpecies_box
  have hE_c2 : ContDiff ℝ 2 E := contDiff_sinPerturbedEnergy δ
  have hE_low : ∀ x, 1 - δ ≤ E x := fun x ↦ by
    have hb := (sinPerturbedEnergy_bounds δ x).1
    rwa [abs_of_pos hδ] at hb
  have hE_high : ∀ x, E x ≤ 1 + δ := fun x ↦ by
    have hb := (sinPerturbedEnergy_bounds δ x).2
    rwa [abs_of_pos hδ] at hb
  have hM₀_ge : Real.exp (-α * (1 + δ)) ≤ gibbsPartition E α (totalDensity f₀ f₁) :=
    (gibbsPartition_bounds hα.le hE_c2.continuous.measurable hnorm.totalDensity_nonneg
      hnorm.integrable_totalDensity hnorm.mass_totalDensity_eq_one hE_low hE_high).1
  have hM₀_pos : 0 < gibbsPartition E α (totalDensity f₀ f₁) :=
    (Real.exp_pos _).trans_le hM₀_ge
  have hM₀_sq_ge : Real.exp (-2 * α * (1 + δ)) ≤
      (gibbsPartition E α (totalDensity f₀ f₁)) ^ 2 := by
    have hsq : Real.exp (-α * (1 + δ)) ^ 2 ≤ (gibbsPartition E α (totalDensity f₀ f₁)) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_nonneg _) hM₀_ge 2
    have hexp : Real.exp (-α * (1 + δ)) ^ 2 = Real.exp (-2 * α * (1 + δ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    linarith
  have hthresh := wellPreparedThreshold_of_alpha_delta hα hδ hprod
  dsimp only at hthresh
  have hexp_ratio : Real.exp (-2 * α * (1 - δ)) ≤ 2 * Real.exp (-2 * α * (1 + δ)) := by
    have h2500 : Real.exp (1 / 2500) ≤ 2 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2500)) := by
        linarith [Real.add_one_le_exp (-(1 / 2500 : ℝ))]
      rw [show Real.exp (1 / 2500) = (Real.exp (-(1 / 2500)))⁻¹ by rw [Real.exp_neg, inv_inv]]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hsplit : Real.exp (-2 * α * (1 - δ)) =
        Real.exp (1 / 2500) * Real.exp (-2 * α * (1 + δ)) := by
      rw [← Real.exp_add]
      congr 1
      linarith
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right h2500 (Real.exp_nonneg _)
  rw [div_le_iff₀ (sq_pos_of_pos hM₀_pos)]
  have hexp_pos : 0 < Real.exp (-2 * α * (1 + δ)) := Real.exp_pos _
  nlinarith

private lemma box_remark5_lt :
    totalSubpopVariance (stationaryFollowerFraction 1 1) (stationaryLeaderFraction 1 1)
        (intervalBoxDensity 0 (1 / 2)) (intervalBoxDensity 2 (1 / 2)) <
      totalPopVariance (intervalBoxDensity 0 (1 / 2)) (intervalBoxDensity 2 (1 / 2)) :=
  remark5_totalSubpopVariance_lt_totalPopVariance isNormalizedTwoSpecies_box
    (by simpa only [pow_one] using integrable_norm_pow_intervalBoxDensity 0 (1 / 2) 1)
    (by simpa only [pow_one] using integrable_norm_pow_intervalBoxDensity 2 (1 / 2) 1)
    (integrable_norm_pow_intervalBoxDensity 0 (1 / 2) 2)
    (integrable_norm_pow_intervalBoxDensity 2 (1 / 2) 2)
    normFirstMoment_box_ne

private lemma sinPerturbedEnergy_deriv_bounds {δ : ℝ} (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin 1)) :
    1 - δ ≤ sinPerturbedEnergy δ x ∧ sinPerturbedEnergy δ x ≤ 1 + δ ∧
      ‖fderiv ℝ (sinPerturbedEnergy δ) x‖ ≤ δ ∧
      ‖fderiv ℝ (fderiv ℝ (sinPerturbedEnergy δ)) x‖ ≤ δ := by
  have hb := sinPerturbedEnergy_bounds δ x
  have hg := norm_fderiv_sinPerturbedEnergy_le δ x
  have hh := norm_fderiv2_sinPerturbedEnergy_le δ x
  rw [abs_of_pos hδ] at hb hg hh
  exact ⟨hb.1, hb.2, hg, hh⟩

/-- Joint intended-domain non-vacuity witness for `prop2_convergence_to_global_minimizer`:
explicit non-degenerate two-species densities `(f₀, f₁)` on `EuclideanSpace ℝ (Fin 1)` with distinct
means `M₀ ≠ M₁`, non-constant `C^2` objective `E = sinPerturbedEnergy (1 / 1000)`, and positive
parameters `(α, π_LF, π_FL, ν_F, σ_F) = (1 / 10, 1, 1, 10, 1)` jointly satisfying
`IsNormalizedTwoSpecies`, strict subpopulation-to-total variance inequality, derivative bounds
`(c₁, c₂) = (1 / 1000, 1 / 1000)`, `IsHurwitzMomentParams`, and the initial well-preparedness
bound `μ / M_α(0)^2 ≤ 3 / 4`. -/
theorem exists_nondegenerate_prop2_wellPrepared_params :
    ∃ (f₀ f₁ : EuclideanSpace ℝ (Fin 1) → ℝ)
      (E : EuclideanSpace ℝ (Fin 1) → ℝ)
      (α π_LF π_FL ν_F σ_F c₁ c₂ eMin eMax : ℝ),
      let ρ₀ := stationaryFollowerFraction π_LF π_FL
      let ρ₁ := stationaryLeaderFraction π_LF π_FL
      let V₀ := totalSubpopVariance ρ₀ ρ₁ f₀ f₁
      let W₀ := ‖normFirstMoment ρ₀ f₀ - normFirstMoment ρ₁ f₁‖ ^ 2
      0 < α ∧ 0 < π_LF ∧ 0 < π_FL ∧ 0 < ν_F ∧ 0 < σ_F ∧ 0 < eMin ∧
      IsNormalizedTwoSpecies f₀ f₁ ρ₀ ρ₁ ∧
      normFirstMoment ρ₀ f₀ ≠ normFirstMoment ρ₁ f₁ ∧
      totalSubpopVariance ρ₀ ρ₁ f₀ f₁ < totalPopVariance f₀ f₁ ∧
      (∀ x, eMin ≤ E x) ∧ (∀ x, E x ≤ eMax) ∧
      ContDiff ℝ 2 E ∧
      (∀ x, ‖fderiv ℝ E x‖ ≤ c₁) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ E) x‖ ≤ c₂) ∧
      (∃ x y, E x ≠ E y) ∧
      IsHurwitzMomentParams .anisotropic 1 α π_LF π_FL ν_F σ_F eMin eMax ∧
      prop2WellPreparedThreshold .anisotropic 1 α π_LF π_FL ν_F σ_F c₁ c₂ eMin eMax V₀ W₀ /
        (gibbsPartition E α (totalDensity f₀ f₁)) ^ 2 ≤ 3 / 4 := by
  let f₀ : EuclideanSpace ℝ (Fin 1) → ℝ := intervalBoxDensity 0 (1 / 2)
  let f₁ : EuclideanSpace ℝ (Fin 1) → ℝ := intervalBoxDensity 2 (1 / 2)
  let E : EuclideanSpace ℝ (Fin 1) → ℝ := sinPerturbedEnergy (1 / 1000)
  refine ⟨f₀, f₁, E, 1 / 10, 1, 1, 10, 1, 1 / 1000, 1 / 1000, 999 / 1000, 1001 / 1000, ?_⟩
  dsimp only
  have hE := fun x ↦ sinPerturbedEnergy_deriv_bounds (by norm_num : (0 : ℝ) < 1 / 1000) x
  refine ⟨by norm_num, zero_lt_one, zero_lt_one, by norm_num, zero_lt_one, by norm_num,
    isNormalizedTwoSpecies_box, normFirstMoment_box_ne, box_remark5_lt,
    fun x ↦ by linarith [(hE x).1], fun x ↦ by linarith [(hE x).2.1],
    contDiff_sinPerturbedEnergy (1 / 1000), fun x ↦ (hE x).2.2.1, fun x ↦ (hE x).2.2.2,
    sinPerturbedEnergy_nontrivial (by norm_num), isHurwitz_prop2_witness, ?_⟩
  have hratio := prop2_wellPrepared_ratio_of_alpha_delta (α := 1 / 10) (δ := 1 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at hratio
  exact hratio

/-- Large-`α` joint intended-domain non-vacuity witness for
`prop2_convergence_to_global_minimizer`: explicit non-degenerate two-species densities `(f₀, f₁)`
on `EuclideanSpace ℝ (Fin 1)` with distinct means `M₀ ≠ M₁`, non-constant `C^2` objective
`E = sinPerturbedEnergy (1 / 50000)`, large inverse temperature `α = 5`, and unit noise `σ_F = 1`
(`π_LF = π_FL = 1`, `ν_F = 10`) jointly satisfying `IsNormalizedTwoSpecies`, strict
subpopulation-to-total variance inequality, derivative bounds `(c₁, c₂) = (1 / 50000, 1 / 50000)`,
`IsHurwitzMomentParams`, and the initial well-preparedness bound `μ / M_α(0)^2 ≤ 3 / 4`. -/
theorem exists_large_alpha_prop2_wellPrepared_params :
    ∃ (f₀ f₁ : EuclideanSpace ℝ (Fin 1) → ℝ)
      (E : EuclideanSpace ℝ (Fin 1) → ℝ)
      (α π_LF π_FL ν_F σ_F c₁ c₂ eMin eMax : ℝ),
      let ρ₀ := stationaryFollowerFraction π_LF π_FL
      let ρ₁ := stationaryLeaderFraction π_LF π_FL
      let V₀ := totalSubpopVariance ρ₀ ρ₁ f₀ f₁
      let W₀ := ‖normFirstMoment ρ₀ f₀ - normFirstMoment ρ₁ f₁‖ ^ 2
      α = 5 ∧ 0 < π_LF ∧ 0 < π_FL ∧ 0 < ν_F ∧ σ_F = 1 ∧ 0 < eMin ∧
      IsNormalizedTwoSpecies f₀ f₁ ρ₀ ρ₁ ∧
      normFirstMoment ρ₀ f₀ ≠ normFirstMoment ρ₁ f₁ ∧
      totalSubpopVariance ρ₀ ρ₁ f₀ f₁ < totalPopVariance f₀ f₁ ∧
      (∀ x, eMin ≤ E x) ∧ (∀ x, E x ≤ eMax) ∧
      ContDiff ℝ 2 E ∧
      (∀ x, ‖fderiv ℝ E x‖ ≤ c₁) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ E) x‖ ≤ c₂) ∧
      (∃ x y, E x ≠ E y) ∧
      IsHurwitzMomentParams .anisotropic 1 α π_LF π_FL ν_F σ_F eMin eMax ∧
      prop2WellPreparedThreshold .anisotropic 1 α π_LF π_FL ν_F σ_F c₁ c₂ eMin eMax V₀ W₀ /
        (gibbsPartition E α (totalDensity f₀ f₁)) ^ 2 ≤ 3 / 4 := by
  let f₀ : EuclideanSpace ℝ (Fin 1) → ℝ := intervalBoxDensity 0 (1 / 2)
  let f₁ : EuclideanSpace ℝ (Fin 1) → ℝ := intervalBoxDensity 2 (1 / 2)
  let E : EuclideanSpace ℝ (Fin 1) → ℝ := sinPerturbedEnergy (1 / 50000)
  refine ⟨f₀, f₁, E, 5, 1, 1, 10, 1, 1 / 50000, 1 / 50000, 49999 / 50000, 50001 / 50000, ?_⟩
  dsimp only
  have hE := fun x ↦ sinPerturbedEnergy_deriv_bounds (by norm_num : (0 : ℝ) < 1 / 50000) x
  have hb_eq : gibbsUpperFactor 5 (49999 / 50000) (50001 / 50000) = Real.exp (1 / 5000) := by
    rw [gibbsUpperFactor_def]; norm_num
  refine ⟨rfl, zero_lt_one, zero_lt_one, by norm_num, rfl, by norm_num,
    isNormalizedTwoSpecies_box, normFirstMoment_box_ne, box_remark5_lt,
    fun x ↦ by linarith [(hE x).1], fun x ↦ by linarith [(hE x).2.1],
    contDiff_sinPerturbedEnergy (1 / 50000), fun x ↦ (hE x).2.2.1, fun x ↦ (hE x).2.2.2,
    sinPerturbedEnergy_nontrivial (by norm_num), isHurwitz_of_exp_1_5000 hb_eq, ?_⟩
  have hratio := prop2_wellPrepared_ratio_of_alpha_delta (α := 5) (δ := 1 / 50000)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at hratio
  exact hratio

end Papers.arxiv_2306_09199
