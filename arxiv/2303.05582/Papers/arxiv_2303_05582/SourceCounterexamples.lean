module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicky Kouni, Yannis Panagakis,
   "Generalization analysis of an unfolding network for analysis-based Compressed Sensing",
   arXiv:2303.05582 (v3), https://arxiv.org/abs/2303.05582, DOI:
   https://doi.org/10.1016/j.acha.2025.101787. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05582.LipschitzDecoder
public import Papers.arxiv_2303_05582.RademacherComplexity

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Source Discrepancy Counterexamples (`README.md#formalization-notes`)

Compiling Lean 4 counterexamples under all standing assumptions of `arXiv:2303.05582v3` for the
statement discrepancies documented in `README.md#formalization-notes`.

## Main declarations

- `Papers.«arxiv-2303.05582».counterexample_thm_radem_log_four_mul_delta`: disproves the printed
  `Real.log (4 * δ)` confidence term in Theorem `\ref{radem}` (`L366`, Eq. (33)) at `δ = 1 / 8`.
- `Papers.«arxiv-2303.05582».counterexample_prop_boundedoutput_paper_q`: disproves the printed
  `q = ρ / (α - ρ * opNorm (Aᵀ * A))` bound in Proposition `\ref{boundedoutput}` (`L429`,
  Eqs. (42) and (44)) in `m = 1 < n = 2 < N = 3` under Assumptions `\ref{assume1}` and
  `\ref{assume2}`.
- `Papers.«arxiv-2303.05582».counterexample_thm_gengentheorem_unbounded_signal`: disproves
  Theorem `\ref{gengentheorem}` (`L605–614`, Eq. (61)) when `‖z.2‖ ≤ B_out` is assumed without
  bounding signal norm `‖z.1‖`, for `A ≠ 0` satisfying Assumption `\ref{assume2}` in
  `m = 1 < n = 2 < N = 3`.
- `Papers.«arxiv-2303.05582».counterexample_cor_lipdec_unbounded_over_f_beta`: disproves any
  uniform Lipschitz constant `C` for Corollary `\ref{lipdec}` (`Eq. (47)`) over un-lower-bounded
  `ℱ_β = {Φ | IsUnit (frameOpMat Φ) ∧ opNorm (frameOpMat Φ) ≤ β}`.
- `Papers.«arxiv-2303.05582».counterexample_cor_lipdec_assume2_over_f_beta`: disproves
  Corollary `\ref{lipdec}` (`Eq. (47)`) with `lipschitzSigma` for any claimed uniform `0 < α ≤ 1`
  even when BOTH `Φ₁, Φ₂ ∈ ℱ_1` satisfy Assumption `\ref{assume1}` and Assumption `\ref{assume2}`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal
open scoped Pointwise ProbabilityTheory

namespace Papers.arxiv_2303_05582

private def cWitnessA : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

private def cWitnessPhi : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 then (if j.val = 0 then 1 else 0)
    else if i.val = 1 then (if j.val = 1 then 1 else 0)
    else (if j.val = 0 then 1 else 0)

private lemma cWitnessPhi_mem_frameClass : cWitnessPhi ∈ frameClass 3 2 1 2 := by
  rw [mem_frameClass_iff, isFrameWithBounds_iff_mulVec]
  refine ⟨zero_lt_one, by norm_num, fun x ↦ ?_⟩
  have hnorm_x : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hnorm_Φx : ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm (cWitnessPhi *ᵥ x.ofLp)‖ ^ 2 =
      2 * x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h0 : (cWitnessPhi *ᵥ x.ofLp) 0 = x.ofLp 0 := by
      simp [cWitnessPhi, Matrix.mulVec, dotProduct]
    have h1 : (cWitnessPhi *ᵥ x.ofLp) 1 = x.ofLp 1 := by
      simp [cWitnessPhi, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h2 : (cWitnessPhi *ᵥ x.ofLp) 2 = x.ofLp 0 := by
      simp [cWitnessPhi, Matrix.mulVec, dotProduct]
    change ‖(cWitnessPhi *ᵥ x.ofLp) 0‖ ^ 2 + ‖(cWitnessPhi *ᵥ x.ofLp) 1‖ ^ 2 +
        ‖(cWitnessPhi *ᵥ x.ofLp) 2‖ ^ 2 = 2 * x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2
    rw [h0, h1, h2]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  rw [hnorm_x, hnorm_Φx]
  exact ⟨by nlinarith [sq_nonneg (x.ofLp 0)], by nlinarith [sq_nonneg (x.ofLp 1)]⟩

private lemma opNorm_cWitnessA : opNorm cWitnessA = 1 := by
  refine le_antisymm (opNorm_le_bound cWitnessA zero_le_one fun x ↦ ?_) ?_
  · rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_two]
    have h0 : (cWitnessA *ᵥ x.ofLp) 0 = x.ofLp 0 := by
      simp [cWitnessA, Matrix.mulVec, dotProduct]
    change ‖(cWitnessA *ᵥ x.ofLp) 0‖ ^ 2 ≤ ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2
    rw [h0]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · let e₀ : EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun j ↦ if j = 0 then 1 else 0)
    have he₀_norm : ‖e₀‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [e₀]
    have hAe₀ : ‖(EuclideanSpace.equiv (Fin 1) ℝ).symm (cWitnessA *ᵥ e₀.ofLp)‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      have h0 : (cWitnessA *ᵥ e₀.ofLp) 0 = 1 := by
        simp [cWitnessA, e₀, Matrix.mulVec, dotProduct]
      change ‖(cWitnessA *ᵥ e₀.ofLp) 0‖ ^ 2 = 1 ^ 2
      rw [h0]
      simp
    have hmul := opNorm_mulVec_le cWitnessA e₀
    rw [he₀_norm, hAe₀, mul_one] at hmul
    exact hmul

private lemma opNorm_cWitnessPhi_inv : opNorm (frameOpMat cWitnessPhi)⁻¹ = 1 := by
  have hS_eq : frameOpMat cWitnessPhi =
      Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then (2 : ℝ) else 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [frameOpMat_def, Matrix.mul_apply, Function.swap, cWitnessPhi, Fin.sum_univ_three]
    norm_num
  have hSinv_eq : (frameOpMat cWitnessPhi)⁻¹ =
      Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then (1 / 2 : ℝ) else 1) := by
    rw [hS_eq]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine le_antisymm (opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
  · rw [one_mul, hSinv_eq]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : (Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then (1 / 2 : ℝ) else 1) *ᵥ x.ofLp) 0 =
        (1 / 2 : ℝ) * x.ofLp 0 := by simp [Matrix.mulVec_diagonal]
    have h1 : (Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then (1 / 2 : ℝ) else 1) *ᵥ x.ofLp) 1 =
        x.ofLp 1 := by simp [Matrix.mulVec_diagonal]
    change ‖((Matrix.diagonal _ *ᵥ x.ofLp) 0)‖ ^ 2 + ‖((Matrix.diagonal _ *ᵥ x.ofLp) 1)‖ ^ 2 ≤
      ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2
    rw [h0, h1]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x.ofLp 0)]
  · let e₁ : EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun j ↦ if j = 1 then 1 else 0)
    have he₁_norm : ‖e₁‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [e₁]
    have hSe₁ : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm
        ((frameOpMat cWitnessPhi)⁻¹ *ᵥ e₁.ofLp)‖ = 1 := by
      rw [hSinv_eq]
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : (Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then (1 / 2 : ℝ) else 1) *ᵥ
          e₁.ofLp) 0 = 0 := by simp [e₁, Matrix.mulVec_diagonal]
      have h1 : (Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then (1 / 2 : ℝ) else 1) *ᵥ
          e₁.ofLp) 1 = 1 := by simp [e₁, Matrix.mulVec_diagonal]
      change ‖((Matrix.diagonal _ *ᵥ e₁.ofLp) 0)‖ ^ 2 +
        ‖((Matrix.diagonal _ *ᵥ e₁.ofLp) 1)‖ ^ 2 = 1 ^ 2
      rw [h0, h1]
      simp
    have hmul := opNorm_mulVec_le (frameOpMat cWitnessPhi)⁻¹ e₁
    rw [he₁_norm, hSe₁, mul_one] at hmul
    exact hmul

/-- Counterexample for Discrepancy 1 (Theorem `\ref{radem}`, `L366`, Eq. (33) of
`arXiv:2303.05582v3`):
for the singleton bounded loss family `ℋ = {u}` (`ℓ u z = max 0 (min 1 ((z + 1) / 2)) ∈ [0, 1]`,
satisfying `|ℓ h z| ≤ 1` for all `z : ℝ`, `c = 1`) on Rademacher measure `𝒟`
(`P(1) = P(-1) = 1 / 2`), sample size `s = 1`, and confidence parameter `δ = 1 / 8 ∈ (0, 1)`, the
printed argument `4 * δ = 1 / 2` satisfies `Real.log (4 * δ) < 0`
(so `√(2 * Real.log (4 * δ) / s) = 0`), empirical Rademacher complexity of the singleton vanishes,
and the event `{S | 𝓛(u) ≤ 𝓛̂_S(u) + 2 * 𝓡_S + 4 * c * √(2 * log (4 * δ) / s)}` has
probability `1 / 2 < 7 / 8 = 1 - δ`. -/
theorem counterexample_thm_radem_log_four_mul_delta :
    ∃ (𝒟 : MeasureTheory.Measure ℝ) (_ : MeasureTheory.IsProbabilityMeasure 𝒟)
      (ℋ : Set Unit) (ℓ : Unit → ℝ → ℝ) (c δ : ℝ),
      0 < δ ∧ δ < 1 ∧ 0 < c ∧
      ProbabilityTheory.HasCountablePointwiseDense ((fun h z ↦ ℓ h z) '' ℋ) ∧
      (∀ h ∈ ℋ, Measurable (ℓ h)) ∧
      (∀ h ∈ ℋ, ∀ z : ℝ, |ℓ h z| ≤ c) ∧
      (∀ᵐ z ∂𝒟, z ∈ ({(-1 : ℝ), 1} : Set ℝ)) ∧
      Real.log (4 * δ) < 0 ∧
      (MeasureTheory.Measure.pi fun _ : Fin 1 ↦ 𝒟).real
        {S : Fin 1 → ℝ | ∀ h ∈ ℋ,
          (∫ z, ℓ h z ∂𝒟) ≤ ((1 : ℝ)⁻¹ * ∑ i : Fin 1, ℓ h (S i)) +
            2 * ProbabilityTheory.empiricalRademacherComplexity ((fun h z ↦ ℓ h z) '' ℋ) S +
            4 * c * √(2 * Real.log (4 * δ) / (1 : ℝ))} < 1 - δ := by
  let 𝒟 : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  have hprob : IsProbabilityMeasure 𝒟 := by
    refine ⟨?_⟩
    simp only [𝒟, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [← ENNReal.add_div, one_add_one_eq_two, ENNReal.div_self (by norm_num) (by norm_num)]
  let ℋ : Set Unit := {()}
  let ℓ : Unit → ℝ → ℝ := fun _ z ↦ max 0 (min 1 ((z + 1) / 2))
  have hsep : ProbabilityTheory.HasCountablePointwiseDense ((fun h z ↦ ℓ h z) '' ℋ) := by
    rw [Set.image_singleton]
    exact ProbabilityTheory.hasCountablePointwiseDense_singleton _
  have hmeas : ∀ h ∈ ℋ, Measurable (ℓ h) := fun _ _ ↦
    measurable_const.max (measurable_const.min ((measurable_id.add measurable_const).div_const 2))
  have hbdd : ∀ h ∈ ℋ, ∀ z : ℝ, |ℓ h z| ≤ 1 := by
    intro _ _ z
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  have hae : ∀ᵐ z ∂𝒟, z ∈ ({(-1 : ℝ), 1} : Set ℝ) := by
    rw [ae_iff]
    simp [𝒟]
  have hlog_neg : Real.log (4 * (1 / 8 : ℝ)) < 0 :=
    Real.log_neg (by norm_num) (by norm_num)
  have hint : ∫ z, ℓ () z ∂𝒟 = 1 / 2 := by
    have h_int_m1 : Integrable (ℓ ()) ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) :=
      (integrable_dirac (by norm_num [ℓ])).smul_measure (by norm_num)
    have h_int_1 : Integrable (ℓ ()) ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
      (integrable_dirac (by norm_num [ℓ])).smul_measure (by norm_num)
    simp only [𝒟]
    rw [integral_add_measure h_int_m1 h_int_1,
      integral_smul_measure, integral_smul_measure,
      integral_dirac _ (-1 : ℝ), integral_dirac _ (1 : ℝ)]
    simp [ℓ]
  let Ps := Measure.pi fun _ : Fin 1 ↦ 𝒟
  let E_good : Set (Fin 1 → ℝ) := {S : Fin 1 → ℝ | ∀ h ∈ ℋ,
    (∫ z, ℓ h z ∂𝒟) ≤ ((1 : ℝ)⁻¹ * ∑ i : Fin 1, ℓ h (S i)) +
      2 * ProbabilityTheory.empiricalRademacherComplexity ((fun h z ↦ ℓ h z) '' ℋ) S +
      4 * (1 : ℝ) * √(2 * Real.log (4 * (1 / 8 : ℝ)) / (1 : ℝ))}
  have hsqrt0 : √(2 * Real.log (4 * (1 / 8 : ℝ)) / (1 : ℝ)) = 0 :=
    Real.sqrt_eq_zero_of_nonpos (by linarith)
  have hsub_good : E_good ⊆ (fun S : Fin 1 → ℝ ↦ S 0) ⁻¹' Set.Ici (0 : ℝ) := by
    intro S hS
    have h1 := hS () (mem_singleton ())
    rw [Set.image_singleton, ProbabilityTheory.empiricalRademacherComplexity_singleton,
      hint, hsqrt0, Fin.sum_univ_one] at h1
    simp only [inv_one, one_mul, mul_zero, add_zero] at h1
    simp only [mem_preimage, mem_Ici]
    by_contra! hneg
    have hval : ℓ () (S 0) < 1 / 2 := by
      dsimp [ℓ]
      have hmin : min 1 ((S 0 + 1) / 2) = (S 0 + 1) / 2 := min_eq_right (by linarith)
      rw [hmin]
      exact max_lt (by norm_num) (by linarith)
    linarith
  have hprob_Ici : Ps.real ((fun S : Fin 1 → ℝ ↦ S 0) ⁻¹' Set.Ici (0 : ℝ)) = 1 / 2 := by
    have hmp := (measurePreserving_eval (fun _ : Fin 1 ↦ 𝒟) 0).map_eq
    have hm_set : MeasurableSet (Set.Ici (0 : ℝ)) := measurableSet_Ici
    have hpre : Ps ((fun S : Fin 1 → ℝ ↦ S 0) ⁻¹' Set.Ici (0 : ℝ)) = 𝒟 (Set.Ici 0) := by
      rw [← Measure.map_apply (measurable_pi_apply 0) hm_set, hmp]
    have h𝒟_Ici : 𝒟 (Set.Ici (0 : ℝ)) = 1 / 2 := by
      simp only [𝒟, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        Measure.dirac_apply' _ hm_set, smul_eq_mul]
      norm_num
    rw [Measure.real, hpre, h𝒟_Ici]
    norm_num
  have hlt_prob : Ps.real E_good < 1 - (1 / 8 : ℝ) :=
    (measureReal_mono hsub_good).trans_lt (by rw [hprob_Ici]; norm_num)
  exact ⟨𝒟, hprob, ℋ, ℓ, 1, 1 / 8, by norm_num, by norm_num, by norm_num, hsep, hmeas, hbdd,
    hae, hlog_neg, hlt_prob⟩

/-- Counterexample for Discrepancy 2 (Proposition `\ref{boundedoutput}`, `L429`, Eq. (44), and
Eq. (42)
of `arXiv:2303.05582v3`): in the standing compressed-sensing regime `m = 1 < n = 2 < N = 3`, the
redundant non-tight frame `cWitnessPhi` (`S = diag(2, 1)`, `α = 1`, `β = 2`), measurement
`A = [[3 / 2, 0]] ≠ 0` (`opNorm A = 3 / 2`), and penalty `ρ = 1 / 2 > 0` satisfy both
Assumption `\ref{assume1}` (`IsUnit (frameOpMat Φ)`) and Assumption `\ref{assume2}`
(`ρ * opNorm (frameOpMat Φ)⁻¹ * opNorm A = 3 / 4 < 1`), yet the paper's formula
`q_paper = ρ / (α - ρ * opNorm (Aᵀ * A))` equals `-4 < 0`, violating both Eq. (44)
(`opNorm (admmR A ρ Φ)⁻¹ ≤ q_paper`) and Eq. (42) (`frobNorm (f_Φ^1(Y)) ≤ 3 * ... * q_paper * √β`)
at `k = 1`, `Y = [[1]]`. -/
theorem counterexample_prop_boundedoutput_paper_q :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (Φ : Matrix (Fin 3) (Fin 2) ℝ)
      (Y : Matrix (Fin 1) (Fin 1) ℝ) (α β ρ lam : ℝ),
      1 < 2 ∧ 2 < 3 ∧ A ≠ 0 ∧ 0 < α ∧ α ≤ β ∧ 0 < ρ ∧ 0 < lam ∧
      IsUnit (frameOpMat Φ) ∧
      IsFrameWithBounds α β Φ ∧
      ρ * opNorm (frameOpMat Φ)⁻¹ * opNorm A < 1 ∧
      let q_paper := ρ / (α - ρ * opNorm (Aᵀ * A))
      q_paper < 0 ∧
      ¬ (opNorm (admmR A ρ Φ)⁻¹ ≤ q_paper) ∧
      ¬ (frobNorm (admmIntermediateDecoder A ρ lam Φ 1 Y) ≤
          3 * opNorm A * frobNorm Y * q_paper * √β *
            ∑ i ∈ Finset.range 1, 3 ^ i * (1 + 2 * q_paper * ρ * β) ^ i) := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := (3 / 2 : ℝ) • cWitnessA
  let Φ : Matrix (Fin 3) (Fin 2) ℝ := cWitnessPhi
  let Y : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have hA_ne : A ≠ 0 := by
    intro h0
    have h1 := congrArg (fun M : Matrix (Fin 1) (Fin 2) ℝ ↦ M 0 0) h0
    simp [A, cWitnessA] at h1
  have hΦ_frame : IsFrameWithBounds 1 2 Φ := mem_frameClass_iff.mp cWitnessPhi_mem_frameClass
  have hS_eq : frameOpMat Φ = Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then (2 : ℝ) else 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [frameOpMat_def, Matrix.mul_apply, Function.swap, Φ, cWitnessPhi,
        Fin.sum_univ_three]; norm_num
  have hS_unit : IsUnit (frameOpMat Φ) := by
    rw [hS_eq, Matrix.isUnit_iff_isUnit_det]
    norm_num
  have hopA : opNorm A = 3 / 2 := by
    rw [show A = (3 / 2 : ℝ) • cWitnessA from rfl, opNorm_smul, opNorm_cWitnessA]
    norm_num
  have hassume2 : (1 / 2 : ℝ) * opNorm (frameOpMat Φ)⁻¹ * opNorm A < 1 := by
    rw [show (frameOpMat Φ)⁻¹ = (frameOpMat cWitnessPhi)⁻¹ from rfl, opNorm_cWitnessPhi_inv, hopA]
    norm_num
  have hq_neg : (1 / 2 : ℝ) / (1 - (1 / 2 : ℝ) * opNorm (Aᵀ * A)) < 0 := by
    rw [opNorm_transpose_mul_self, hopA]
    norm_num
  have hnot_inv : ¬ (opNorm (admmR A (1 / 2) Φ)⁻¹ ≤
      (1 / 2 : ℝ) / (1 - (1 / 2 : ℝ) * opNorm (Aᵀ * A))) := by
    intro hle
    linarith [opNorm_nonneg (admmR A (1 / 2) Φ)⁻¹, hq_neg]
  have hfrobY : frobNorm Y = 1 := by
    rw [frobNorm_def, Fin.sum_univ_one, Fin.sum_univ_one]
    simp [Y]
  have hR_eq : admmR A (1 / 2) Φ =
      Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then (13 / 4 : ℝ) else 1 / 2) := by
    have hAtA : Aᵀ * A = Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then (9 / 4 : ℝ) else 0) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Function.swap, A, cWitnessA]
      norm_num
    have hΦtΦ : Φᵀ * Φ = Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then (2 : ℝ) else 1) := by
      rwa [frameOpMat_def] at hS_eq
    rw [admmR_def, hAtA, hΦtΦ]
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have hR_inv : (admmR A (1 / 2) Φ)⁻¹ =
      Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then (4 / 13 : ℝ) else 2) := by
    rw [hR_eq]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hB_entry : admmB A (1 / 2) Φ Y 0 0 ≠ 0 := by
    rw [admmB_def, admmTau_def, hR_inv]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.sum_univ_one,
      Φ, cWitnessPhi, A, cWitnessA, Y, Matrix.of_apply, Matrix.diagonal_apply]
    norm_num
  have hf1_pos : 0 < frobNorm (admmIntermediateDecoder A (1 / 2) 1 Φ 1 Y) := by
    rw [admmIntermediateDecoder_one, admmLayer1_def, admmIPrime_mul, admmIDoublePrime_mul]
    have hne : Matrix.fromRows (admmB A (1 / 2) Φ Y) (0 : Matrix (Fin 3) (Fin 1) ℝ) +
        Matrix.fromRows (-matSoftThreshold ((1 : ℝ) / (1 / 2)) (admmB A (1 / 2) Φ Y))
          (matSoftThreshold ((1 : ℝ) / (1 / 2)) (admmB A (1 / 2) Φ Y)) ≠ 0 := by
      intro h0
      have htop := congrArg (fun M : Matrix (Fin 3 ⊕ Fin 3) (Fin 1) ℝ ↦ M (Sum.inl 0) 0) h0
      have hbot := congrArg (fun M : Matrix (Fin 3 ⊕ Fin 3) (Fin 1) ℝ ↦ M (Sum.inr 0) 0) h0
      simp only [Matrix.add_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
        Matrix.zero_apply, Matrix.neg_apply, zero_add] at htop hbot
      rw [hbot, neg_zero, add_zero] at htop
      exact hB_entry htop
    exact lt_of_le_of_ne (frobNorm_nonneg _) (fun h0 ↦ hne (frobNorm_eq_zero.mp h0.symm))
  have hnot_f1 : ¬ (frobNorm (admmIntermediateDecoder A (1 / 2) 1 Φ 1 Y) ≤
      3 * opNorm A * frobNorm Y * ((1 / 2 : ℝ) / (1 - (1 / 2 : ℝ) * opNorm (Aᵀ * A))) * √2 *
        ∑ i ∈ Finset.range 1,
          3 ^ i * (1 + 2 * ((1 / 2 : ℝ) / (1 - (1 / 2 : ℝ) * opNorm (Aᵀ * A))) *
            (1 / 2) * 2) ^ i) := by
    intro hle
    rw [Finset.range_one, Finset.sum_singleton, pow_zero, pow_zero, mul_one, mul_one,
      hopA, hfrobY] at hle
    have hprod_neg :
        3 * (3 / 2 : ℝ) * 1 * ((1 / 2 : ℝ) / (1 - (1 / 2 : ℝ) * opNorm (Aᵀ * A))) * √2 < 0 :=
      mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (by norm_num) hq_neg) (Real.sqrt_pos.mpr (by norm_num))
    linarith
  exact ⟨A, Φ, Y, 1, 2, 1 / 2, 1, by decide, by decide, hA_ne, zero_lt_one, by norm_num,
    by norm_num, zero_lt_one, hS_unit, hΦ_frame, hassume2, hq_neg, hnot_inv, hnot_f1⟩

/-- Counterexample for Discrepancy 3 (Theorem `\ref{gengentheorem}`, `L605–614`, Eq. (61) of
`arXiv:2303.05582v3`): in the compressed-sensing regime `m = 1 < n = 2 < N = 3` (`L = 2`, `s = 1`,
`δ = 1 / 4`, `B_in = B_out = 1`, `ε_noise = 1`), `A = [[1 / 2, 0]] ≠ 0` satisfies Assumption
`\ref{assume2}` (`1 * opNorm (frameOpMat cWitnessPhi)⁻¹ * opNorm A = 1 / 2 < 1`) and has nontrivial
nullspace spanned by `(0, M)`. Putting mass `1 / 2` on `((0, 0), 0)` and `1 / 2` on `((0, M), 0)`
yields exact noiseless observations `y = A x + 0 = 0` (`‖y‖ = 0 ≤ B_out` almost surely), so every
sample matrix has `sampleMatY S = 0`, every clipped decoder output on `y = 0` is `0`,
`trueMSE = M ^ 2 / 2`, while on the probability-`1 / 2` event `S 0 = ((0, 0), 0)` the right-hand
side of Eq. `\eqref{genbound}` (Eq. (61)) is independent of `M`; choosing `M` above that bound
makes the event probability at most `1 / 2 < 3 / 4 = 1 - δ`. -/
theorem counterexample_thm_gengentheorem_unbounded_signal :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ)
      (𝒟 : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))),
      1 < 2 ∧ 2 < 3 ∧ A ≠ 0 ∧
      (∃ Φ ∈ frameClass 3 2 1 2, (1 : ℝ) * opNorm (frameOpMat Φ)⁻¹ * opNorm A < 1) ∧
      (enhancedHypothesisClass 3 A 1 1 1 1 2 2).Nonempty ∧
      ∃ (_ : MeasureTheory.IsProbabilityMeasure 𝒟),
        (∀ᵐ z ∂𝒟, ∃ e : EuclideanSpace ℝ (Fin 1), ‖e‖ ≤ (1 : ℝ) ∧
          z.2 = (EuclideanSpace.equiv (Fin 1) ℝ).symm (A *ᵥ z.1.ofLp) + e) ∧
        (∀ᵐ z ∂𝒟, ‖z.2‖ ≤ (1 : ℝ)) ∧
        (MeasureTheory.Measure.pi fun _ : Fin 1 ↦ 𝒟).real
          {S : Fin 1 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) |
            ∀ h ∈ enhancedHypothesisClass 3 A 1 1 1 1 2 2,
              trueMSE 𝒟 h ≤ empiricalTrainMSE S h +
                16 * (1 : ℝ) ^ 2 *
                  (√(((3 * 2 : ℕ) : ℝ) / (1 : ℝ)) *
                    √(Real.log (Real.exp 1 *
                      (1 + 2 * √(2 : ℝ) * lipschitzSigma A 1 1 2 2 (sampleMatY S) /
                        (√(1 : ℝ) * 1)))) +
                    √(2 * Real.log (4 / (1 / 4 : ℝ)) / (1 : ℝ)))} < 1 - (1 / 4 : ℝ) := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := (1 / 2 : ℝ) • cWitnessA
  have hA_ne : A ≠ 0 := by
    intro h0
    have h1 := congrArg (fun M : Matrix (Fin 1) (Fin 2) ℝ ↦ M 0 0) h0
    simp [A, cWitnessA] at h1
  have hassume2 : ∃ Φ ∈ frameClass 3 2 1 2, (1 : ℝ) * opNorm (frameOpMat Φ)⁻¹ * opNorm A < 1 := by
    refine ⟨cWitnessPhi, cWitnessPhi_mem_frameClass, ?_⟩
    rw [opNorm_cWitnessPhi_inv, show A = (1 / 2 : ℝ) • cWitnessA from rfl, opNorm_smul,
      opNorm_cWitnessA]
    norm_num
  let B_rhs : ℝ := 16 * (1 : ℝ) ^ 2 *
    (√(((3 * 2 : ℕ) : ℝ) / (1 : ℝ)) *
      √(Real.log (Real.exp 1 *
        (1 + 2 * √(2 : ℝ) * lipschitzSigma A 1 1 2 2 (0 : Matrix (Fin 1) (Fin 1) ℝ) /
          (√(1 : ℝ) * 1)))) +
      √(2 * Real.log (4 / (1 / 4 : ℝ)) / (1 : ℝ)))
  let M : ℝ := max 1 (√(2 * B_rhs + 4))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_sq_gt : 2 * B_rhs + 4 ≤ M ^ 2 := by
    have hge : √(2 * B_rhs + 4) ≤ M := le_max_right _ _
    by_cases hnn : 0 ≤ 2 * B_rhs + 4
    · exact (Real.sq_sqrt hnn).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2)
    · linarith [sq_nonneg M]
  let z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) := (0, 0)
  let x_M : EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun j ↦ if j = 1 then M else 0)
  let z_M : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) := (x_M, 0)
  let 𝒟 : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac z₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac z_M
  have hprob : IsProbabilityMeasure 𝒟 := by
    refine ⟨?_⟩
    simp only [𝒟, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [← ENNReal.add_div, one_add_one_eq_two, ENNReal.div_self (by norm_num) (by norm_num)]
  have hae_two : ∀ {P : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) → Prop},
      P z₀ → P z_M → ∀ᵐ z ∂𝒟, P z := fun {P} hp0 hp1 ↦ by
    rw [ae_iff]
    simp only [𝒟, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hd0 : Measure.dirac z₀ {z | ¬P z} = 0 := by simp [hp0]
    have hd1 : Measure.dirac z_M {z | ¬P z} = 0 := by simp [hp1]
    simp [hd0, hd1]
  have h_cs : ∀ᵐ z ∂𝒟, ∃ e : EuclideanSpace ℝ (Fin 1), ‖e‖ ≤ (1 : ℝ) ∧
      z.2 = (EuclideanSpace.equiv (Fin 1) ℝ).symm (A *ᵥ z.1.ofLp) + e := by
    refine hae_two ⟨0, by norm_num, ?_⟩ ⟨0, by norm_num, ?_⟩
    · ext i; fin_cases i; simp [z₀]
    · ext i; fin_cases i; simp [z_M, x_M, A, cWitnessA, Matrix.mulVec, dotProduct]
  have h_y : ∀ᵐ z ∂𝒟, ‖z.2‖ ≤ (1 : ℝ) := hae_two (by simp [z₀]) (by simp [z_M])
  let h₀ := admmDecoder A 1 1 1 cWitnessPhi 2
  have hh₀_mem : h₀ ∈ enhancedHypothesisClass 3 A 1 1 1 1 2 2 :=
    mem_enhancedHypothesisClass_iff.mpr ⟨cWitnessPhi, cWitnessPhi_mem_frameClass, rfl⟩
  have hh₀_zero : h₀ 0 = 0 := by
    dsimp [h₀]
    rw [admmDecoder_def]
    have hY0 : vecToColMat (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by ext i j; simp
    have htau0 : admmTau A 1 cWitnessPhi (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
      simp [admmTau_def]
    have hb0 : admmB A 1 cWitnessPhi (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
      simp [admmB_def, htau0]
    have hst0 : ∀ {p q : ℕ} {τ : ℝ}, 0 ≤ τ →
        matSoftThreshold τ (0 : Matrix (Fin p) (Fin q) ℝ) = 0 := fun {p q τ} hτ ↦ by
      ext i j; simp [Real.softThreshold_zero_right_of_nonneg hτ]
    have hl1 : admmLayer1 A 1 1 cWitnessPhi (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
      rw [admmLayer1_def, hb0, hst0 (by norm_num), Matrix.mul_zero, Matrix.mul_zero, add_zero]
    have hl2 : admmIntermediateDecoder A 1 1 cWitnessPhi 2 (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
      rw [admmIntermediateDecoder_succ_succ, admmIntermediateDecoder_one, hl1,
        admmLayerStep_def, hb0, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero,
        add_zero, add_zero, hst0 (by norm_num), Matrix.mul_zero, zero_add]
    have haff0 : admmAffineMap A 1 cWitnessPhi (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 = 0 := by
      rw [admmAffineMap_def, Matrix.mul_zero, htau0, add_zero]
    have hcol0 : colMatToVec (0 : Matrix (Fin 2) (Fin 1) ℝ) = 0 := by ext i; simp
    rw [hY0, hl2, haff0, hcol0, clipOut_def]
    simp
  have hxM_sq : ‖x_M‖ ^ 2 = M ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [x_M, Real.norm_eq_abs, sq_abs]
  have htrue : trueMSE 𝒟 h₀ = M ^ 2 / 2 := by
    rw [trueMSE_def]
    let f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ ‖h₀ z.2 - z.1‖ ^ 2
    have hi0 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac z₀) :=
      (integrable_dirac (by simp [f, z₀, hh₀_zero])).smul_measure (by norm_num)
    have hi1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac z_M) :=
      (integrable_dirac (by simp [f, z_M, hh₀_zero, hxM_sq])).smul_measure (by norm_num)
    change ∫ z, f z ∂𝒟 = M ^ 2 / 2
    simp only [𝒟]
    rw [integral_add_measure hi0 hi1, integral_smul_measure, integral_smul_measure,
      integral_dirac _ z₀, integral_dirac _ z_M]
    have hhalf : ((1 / 2 : ℝ≥0∞).toReal) = 1 / 2 := by norm_num
    simp only [smul_eq_mul, hhalf, f, z₀, z_M, hh₀_zero, zero_sub, norm_neg,
      norm_zero, hxM_sq]
    ring
  let Ps := Measure.pi fun _ : Fin 1 ↦ 𝒟
  let Ev : Set (Fin 1 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
    {S | ∀ h ∈ enhancedHypothesisClass 3 A 1 1 1 1 2 2,
      trueMSE 𝒟 h ≤ empiricalTrainMSE S h +
        16 * (1 : ℝ) ^ 2 *
          (√(((3 * 2 : ℕ) : ℝ) / (1 : ℝ)) *
            √(Real.log (Real.exp 1 *
              (1 + 2 * √(2 : ℝ) * lipschitzSigma A 1 1 2 2 (sampleMatY S) /
                (√(1 : ℝ) * 1)))) +
            √(2 * Real.log (4 / (1 / 4 : ℝ)) / (1 : ℝ)))}
  have hnot_z0 : (fun _ : Fin 1 ↦ z₀) ∉ Ev := by
    intro hmem
    have hineq := hmem h₀ hh₀_mem
    have hY0 : sampleMatY (fun _ : Fin 1 ↦ z₀) = 0 := by ext i j; simp [z₀]
    have htr0 : empiricalTrainMSE (fun _ : Fin 1 ↦ z₀) h₀ = 0 := by
      rw [empiricalTrainMSE_def, Fin.sum_univ_one]
      simp [z₀, hh₀_zero]
    rw [htrue, htr0, zero_add, hY0] at hineq
    change M ^ 2 / 2 ≤ B_rhs at hineq
    linarith [hM_sq_gt]
  have hsub_compl : Ev ⊆ ((fun S : Fin 1 → _ ↦ S 0) ⁻¹' ({z₀} : Set _)ᶜ) := by
    intro S hS
    simp only [mem_preimage, mem_compl_iff, mem_singleton_iff]
    intro hS0
    have hSeq : S = fun _ : Fin 1 ↦ z₀ := funext fun i ↦ by fin_cases i; exact hS0
    exact hnot_z0 (hSeq ▸ hS)
  have hzM_ne_z0 : z_M ≠ z₀ := by
    intro heq
    have h1 : x_M.ofLp 1 = (0 : EuclideanSpace ℝ (Fin 2)).ofLp 1 :=
      congrArg (fun p ↦ p.1.ofLp 1) heq
    simp [x_M] at h1
    linarith
  have hprob_compl : Ps.real ((fun S : Fin 1 → _ ↦ S 0) ⁻¹' ({z₀} : Set _)ᶜ) = 1 / 2 := by
    have hmp := (measurePreserving_eval (fun _ : Fin 1 ↦ 𝒟) 0).map_eq
    have hm_set :
        MeasurableSet (({z₀} : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)))ᶜ) :=
      (measurableSet_singleton z₀).compl
    have hpre : Ps ((fun S : Fin 1 → _ ↦ S 0) ⁻¹' ({z₀} : Set _)ᶜ) = 𝒟 ({z₀}ᶜ) := by
      rw [← Measure.map_apply (measurable_pi_apply 0) hm_set, hmp]
    have h𝒟_c : 𝒟 ({z₀}ᶜ) = 1 / 2 := by
      simp only [𝒟, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Measure.dirac_apply' _ hm_set, Measure.dirac_apply' _ hm_set]
      have hM_in : z_M ∈ ({z₀} : Set _)ᶜ := by simpa using hzM_ne_z0
      simp [Set.indicator_of_mem hM_in]
    rw [Measure.real, hpre, h𝒟_c]
    norm_num
  have hlt : Ps.real Ev < 1 - (1 / 4 : ℝ) :=
    (measureReal_mono hsub_compl).trans_lt (by rw [hprob_compl]; norm_num)
  exact ⟨A, 𝒟, by decide, by decide, hA_ne, hassume2, ⟨h₀, hh₀_mem⟩, hprob, h_cs, h_y, hlt⟩

private lemma opNorm_diag_two_inv_le {a b : ℝ} (ha_pos : 0 < a) (hle : a ≤ b) :
    opNorm (Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then b else a))⁻¹ ≤ a⁻¹ := by
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hle
  have hinv : (Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then b else a))⁻¹ =
      Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then b⁻¹ else a⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [ha_pos.ne', hb_pos.ne']
  rw [hinv]
  refine opNorm_le_bound _ (inv_nonneg.mpr ha_pos.le) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr ha_pos.le) (norm_nonneg x))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two]
  have hinv_le : b⁻¹ ^ 2 ≤ a⁻¹ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr hb_pos.le) ((inv_le_inv₀ hb_pos ha_pos).mpr hle) 2
  have h0 : (Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then b⁻¹ else a⁻¹) *ᵥ x.ofLp) 0 =
      b⁻¹ * x.ofLp 0 := by simp [Matrix.mulVec_diagonal]
  have h1 : (Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then b⁻¹ else a⁻¹) *ᵥ x.ofLp) 1 =
      a⁻¹ * x.ofLp 1 := by simp [Matrix.mulVec_diagonal]
  change ‖((Matrix.diagonal _ *ᵥ x.ofLp) 0)‖ ^ 2 + ‖((Matrix.diagonal _ *ᵥ x.ofLp) 1)‖ ^ 2 ≤
    a⁻¹ ^ 2 * (‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2)
  rw [h0, h1]
  simp only [Real.norm_eq_abs, sq_abs, mul_pow]
  nlinarith [sq_nonneg (x.ofLp 0)]

private noncomputable def diagCounterPhi (t : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 then (if j.val = 0 then 1 else 0)
    else if i.val = 1 then (if j.val = 1 then t else 0)
    else 0

private lemma diagCounterPhi_frameOpMat (t : ℝ) :
    frameOpMat (diagCounterPhi t) =
      Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) else t ^ 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frameOpMat_def, Matrix.mul_apply, Function.swap, diagCounterPhi,
      Fin.sum_univ_three]; ring

private lemma diagCounterPhi_isUnit {t : ℝ} (ht : t ≠ 0) :
    IsUnit (frameOpMat (diagCounterPhi t)) := by
  rw [diagCounterPhi_frameOpMat, Matrix.isUnit_iff_isUnit_det]
  simp [ht]

private lemma diagCounterPhi_opNorm_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    opNorm (frameOpMat (diagCounterPhi t)) ≤ 1 := by
  rw [diagCounterPhi_frameOpMat]
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have h0 : (Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) else t ^ 2) *ᵥ x.ofLp) 0 =
      x.ofLp 0 := by simp [Matrix.mulVec_diagonal]
  have h1 : (Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) else t ^ 2) *ᵥ x.ofLp) 1 =
      t ^ 2 * x.ofLp 1 := by simp [Matrix.mulVec_diagonal]
  change ‖((Matrix.diagonal _ *ᵥ x.ofLp) 0)‖ ^ 2 + ‖((Matrix.diagonal _ *ᵥ x.ofLp) 1)‖ ^ 2 ≤
    ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2
  rw [h0, h1]
  simp only [Real.norm_eq_abs, sq_abs, mul_pow]
  nlinarith [sq_nonneg (t ^ 2), sq_nonneg (x.ofLp 1), show (t ^ 2) ^ 2 ≤ 1 by nlinarith]

private lemma diagCounter_output_formula {a t lam : ℝ} (ht : 0 < t) (ha : 0 < a) (hlam : 0 < lam)
    (hb_gt : t * (a / (a ^ 2 + t ^ 2)) > lam)
    (hth_gt : (1 + t ^ 2 / (a ^ 2 + t ^ 2)) * (t * (a / (a ^ 2 + t ^ 2))) -
      (1 + 2 * (t ^ 2 / (a ^ 2 + t ^ 2))) * lam > lam) :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 0 else a
    let Φ := diagCounterPhi t
    let Y : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let r2 : ℝ := a ^ 2 + t ^ 2
    let tau1 : ℝ := a / r2
    let w : ℝ := t ^ 2 / r2
    let out1 : ℝ := (1 + w + w ^ 2) * tau1 - (t / r2) * (5 + 2 * w) * lam
    admmAffineMap A 1 Φ Y (admmIntermediateDecoder A 1 lam Φ 2 Y) =
      Matrix.of fun i _ ↦ if i = 0 then 0 else out1 := by
  intro A Φ Y r2 tau1 w out1
  have hr2 : 0 < r2 := by positivity
  have hR_eq : admmR A 1 Φ =
      Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) else r2) := by
    have hS : Φᵀ * Φ = Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) else t ^ 2) := by
      simpa [frameOpMat_def] using diagCounterPhi_frameOpMat t
    rw [admmR_def, one_smul, hS]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, r2, Matrix.mul_apply]; ring
  have hR_inv : (admmR A 1 Φ)⁻¹ =
      Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) else r2⁻¹) := by
    rw [hR_eq]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hr2.ne']
  have htau : admmTau A 1 Φ Y = Matrix.of fun i _ ↦ if i = 0 then 0 else tau1 := by
    rw [admmTau_def, hR_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Y, tau1, r2, div_eq_mul_inv, Matrix.mul_apply, Matrix.diagonal_apply]; ring
  have hb : admmB A 1 Φ Y = Matrix.of fun i _ ↦ if i.val = 1 then t * tau1 else 0 := by
    rw [admmB_def, htau]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Φ, diagCounterPhi, Matrix.mul_apply, Fin.sum_univ_two]
  have hst1 : matSoftThreshold (lam / 1) (admmB A 1 Φ Y) =
      Matrix.of fun i _ ↦ if i.val = 1 then t * tau1 - lam else 0 := by
    rw [div_one, hb]
    ext i j; fin_cases i <;> fin_cases j
    · simp [Real.softThreshold_zero_right_of_nonneg hlam.le]
    · simp only [matSoftThreshold_apply, Matrix.of_apply, ↓reduceIte]
      have hpos : lam < t * tau1 := by simpa [tau1, r2] using hb_gt
      exact Real.softThreshold_of_ge hlam.le hpos.le
    · simp [Real.softThreshold_zero_right_of_nonneg hlam.le]
  have hW : admmW A 1 Φ = Matrix.diagonal
      (fun i : Fin 3 ↦ if i.val = 0 then (1 : ℝ) else if i.val = 1 then w else 0) := by
    rw [admmW_def, one_smul, hR_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Φ, diagCounterPhi, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, w, r2,
        div_eq_mul_inv, sq]; ring
  have hL1 : admmIntermediateDecoder A 1 lam Φ 1 Y =
      Matrix.of fun r _ ↦ match r with
        | Sum.inl i => if i.val = 1 then lam else 0
        | Sum.inr i => if i.val = 1 then t * tau1 - lam else 0 := by
    rw [admmIntermediateDecoder_one, admmLayer1_def, admmIPrime_mul, admmIDoublePrime_mul, hst1, hb]
    ext (i | i) j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
  have hThV : admmTheta A 1 Φ * admmIntermediateDecoder A 1 lam Φ 1 Y + admmB A 1 Φ Y =
      Matrix.of fun i _ ↦ if i.val = 1 then (1 + w) * (t * tau1) - (1 + 2 * w) * lam else 0 := by
    rw [admmTheta_def, hL1, hb, hW]
    ext i j; fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
        Matrix.fromCols_apply_inr, Fin.sum_univ_three]
    · simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.of_apply, Matrix.sub_apply,
        Matrix.neg_apply, Matrix.one_apply, Matrix.diagonal_apply, Fin.sum_univ_three]
      norm_num; ring
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
        Matrix.fromCols_apply_inr, Fin.sum_univ_three]
  have hst2 : matSoftThreshold (lam / 1)
      (admmTheta A 1 Φ * admmIntermediateDecoder A 1 lam Φ 1 Y + admmB A 1 Φ Y) =
      Matrix.of fun i _ ↦
        if i.val = 1 then (1 + w) * (t * tau1) - (2 + 2 * w) * lam else 0 := by
    rw [div_one, hThV]
    ext i j; fin_cases i <;> fin_cases j
    · simp [Real.softThreshold_zero_right_of_nonneg hlam.le]
    · simp only [matSoftThreshold_apply, Matrix.of_apply, ↓reduceIte]
      have hpos : lam < (1 + w) * (t * tau1) - (1 + 2 * w) * lam := by
        simpa [w, tau1, r2] using hth_gt
      rw [Real.softThreshold_of_ge hlam.le hpos.le]
      ring
    · simp [Real.softThreshold_zero_right_of_nonneg hlam.le]
  have hL2 : admmIntermediateDecoder A 1 lam Φ 2 Y =
      Matrix.of fun r _ ↦ match r with
        | Sum.inl i => if i.val = 1 then 3 * lam else 0
        | Sum.inr i => if i.val = 1 then (1 + w) * (t * tau1) - (2 + 2 * w) * lam else 0 := by
    rw [admmIntermediateDecoder_succ_succ, admmLayerStep_def, hst2, hL1, admmThetaTilde_def,
      Matrix.fromRows_mul, Matrix.zero_mul, admmIPrime_mul, admmIDoublePrime_mul,
      admmLambda_def, hW, hb]
    ext (i | i) j <;> fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromRows_apply_inl,
        Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Fin.sum_univ_three]
    · simp only [Matrix.add_apply, Matrix.fromRows_apply_inl, Matrix.mul_apply,
        Fintype.sum_sum_type, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
        Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply,
        Fin.sum_univ_three, Matrix.neg_apply]
      norm_num; ring
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromRows_apply_inl,
        Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Fin.sum_univ_three]
    · simp [Matrix.fromRows_apply_inr]
    · simp [Matrix.fromRows_apply_inr]
    · simp [Matrix.fromRows_apply_inr]
  rw [admmAffineMap_def, admmCPhi_def, htau, hL2, hR_inv]
  ext i j; fin_cases i <;> fin_cases j
  · simp [Φ, diagCounterPhi, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Fin.sum_univ_three, Fin.sum_univ_two]
  · simp only [Matrix.add_apply, Φ, diagCounterPhi, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.smul_apply,
      Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three,
      Fin.sum_univ_two, smul_eq_mul, Matrix.neg_apply]
    norm_num
    dsimp [out1, w, tau1, r2]
    ring

/-- Counterexample 4a for Definition `\ref{frame}` / Remark `\ref{phibound}` / Corollary
`\ref{lipdec}` (`arXiv:2303.05582v3`): over the un-lower-bounded class
`ℱ_β = {Φ | IsUnit (frameOpMat Φ) ∧ opNorm (frameOpMat Φ) ≤ β}` (`β = 1`, `m = 1 < n = 2 < N = 3`,
fixed `A = [[1, 0]] ≠ 0`, `ρ = 1`, `lam = 1`, `B_out = 1`, `L = 2`, `Y = [[1]]`), no uniform
Lipschitz constant `C` (and hence no uniform `lipschitzSigma` for any fixed `α > 0`) can satisfy
Corollary `\ref{lipdec}` (`Eq. (47)`): choosing
`Φ₁(d) = [[1 / 2, d], [0, d ^ 2], [0, 0]]`, `Φ₂(d) = [[1 / 2, -d], [0, d ^ 2], [0, 0]]` with
`0 < d ≤ 1 / 4` keeps `Φ₁, Φ₂ ∈ ℱ_1` while forcing `‖dec(Φ₁) - dec(Φ₂)‖_F > 1` and
`‖Φ₂ - Φ₁‖_{2→2} ≤ 2 * d → 0`. -/
theorem counterexample_cor_lipdec_unbounded_over_f_beta :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let Y : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    1 < 2 ∧ 2 < 3 ∧ A ≠ 0 ∧
    ∀ C : ℝ, ∃ Φ₁ Φ₂ : Matrix (Fin 3) (Fin 2) ℝ,
      IsUnit (frameOpMat Φ₁) ∧ opNorm (frameOpMat Φ₁) ≤ 1 ∧
      IsUnit (frameOpMat Φ₂) ∧ opNorm (frameOpMat Φ₂) ≤ 1 ∧
      C * opNorm (Φ₂ - Φ₁) <
        frobNorm (clipOutMat 1 (admmAffineMap A 1 Φ₁ Y (admmIntermediateDecoder A 1 1 Φ₁ 2 Y)) -
          clipOutMat 1 (admmAffineMap A 1 Φ₂ Y (admmIntermediateDecoder A 1 1 Φ₂ 2 Y))) := by
  intro A Y
  have hA_ne : A ≠ 0 := by
    intro h0
    have h1 := congrArg (fun M : Matrix (Fin 1) (Fin 2) ℝ ↦ M 0 0) h0
    simp [A] at h1
  refine ⟨by decide, by decide, hA_ne, fun C ↦ ?_⟩
  let d : ℝ := min (1 / 4 : ℝ) (1 / (4 * max C 1 + 4))
  have hd_pos : 0 < d := lt_min (by norm_num) (by positivity)
  have hd_le_quarter : d ≤ 1 / 4 := min_le_left _ _
  have hd_C : 2 * C * d < 1 := by
    have hd_le : d ≤ 1 / (4 * max C 1 + 4) := min_le_right _ _
    have hden_pos : 0 < 4 * max C 1 + 4 := by positivity
    have hmul : d * (4 * max C 1 + 4) ≤ 1 := (le_div_iff₀ hden_pos).mp hd_le
    nlinarith [le_max_left C 1, le_max_right C 1]
  let P (t : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i.val = 0 then (if j.val = 0 then 1 / 2 else t)
      else if i.val = 1 then (if j.val = 1 then d ^ 2 else 0)
      else 0
  let Φ₁ := P d
  let Φ₂ := P (-d)
  let denom : ℝ := 1 + (5 / 4 : ℝ) * d ^ 2
  have hdenom : 0 < denom := by dsimp [denom]; positivity
  have hS_unit : ∀ t : ℝ, IsUnit (frameOpMat (P t)) := fun t ↦ by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hS : frameOpMat (P t) = Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (1 / 4 : ℝ) else t / 2)
        else (if j = 0 then t / 2 else t ^ 2 + d ^ 4) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [frameOpMat_def, Matrix.mul_apply, Function.swap, P, Fin.sum_univ_three] <;> ring
    have hdet : (frameOpMat (P t)).det = d ^ 4 / 4 := by
      rw [hS, Matrix.det_fin_two]
      simp [Matrix.of_apply]
      ring
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr (by positivity)
  have hS_norm : ∀ t : ℝ, |t| ≤ 1 / 4 → opNorm (frameOpMat (P t)) ≤ 1 := fun t ht ↦ by
    refine (opNorm_le_frobNorm (frameOpMat (P t))).trans ?_
    refine (sq_le_sq₀ (frobNorm_nonneg _) zero_le_one).mp ?_
    rw [frobNorm_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have hS : frameOpMat (P t) = Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (1 / 4 : ℝ) else t / 2)
        else (if j = 0 then t / 2 else t ^ 2 + d ^ 4) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [frameOpMat_def, Matrix.mul_apply, Function.swap, P, Fin.sum_univ_three] <;> ring
    rw [hS]
    simp only [Matrix.of_apply]
    norm_num
    have ht_ab := abs_le.mp ht
    have ht_sq : t ^ 2 ≤ 1 / 16 := by nlinarith only [ht_ab.1, ht_ab.2]
    have hd_sq : d ^ 2 ≤ 1 / 16 := by nlinarith only [hd_pos, hd_le_quarter]
    have hd4 : d ^ 4 ≤ 1 / 256 := by nlinarith only [hd_sq]
    have h1 : (t / 2) ^ 2 ≤ 1 / 64 := by nlinarith only [ht_sq]
    have h2 : (t ^ 2 + d ^ 4) ^ 2 ≤ (17 / 256 : ℝ) ^ 2 := by
      have hs : 0 ≤ t ^ 2 + d ^ 4 := by positivity
      have hb : t ^ 2 + d ^ 4 ≤ 17 / 256 := by linarith only [ht_sq, hd4]
      nlinarith only [hs, hb]
    linarith only [h1, h2]
  have hP1_diff : opNorm (Φ₂ - Φ₁) ≤ 2 * d := by
    refine (opNorm_le_frobNorm (Φ₂ - Φ₁)).trans ?_
    refine (sq_le_sq₀ (frobNorm_nonneg _) (by positivity)).mp ?_
    rw [frobNorm_sq, Fin.sum_univ_three]
    have hsub : Φ₂ - Φ₁ = Matrix.of fun i j ↦
        if i.val = 0 ∧ j.val = 1 then -2 * d else 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Φ₁, Φ₂, P]; ring
    rw [hsub]
    simp only [Fin.sum_univ_two, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  have hcalc_P : ∀ {t : ℝ}, |t| = d →
      let tau0 := (1 + d ^ 2) / denom
      let tau1 := -t / (2 * d ^ 2 * denom)
      admmAffineMap A 1 (P t) Y (admmIntermediateDecoder A 1 1 (P t) 2 Y) =
        Matrix.of fun i _ ↦ if i = 0 then tau0 ^ 3 else tau0 ^ 2 * tau1 := by
    intro t ht_abs tau0 tau1
    have ht_sq : t ^ 2 = d ^ 2 := by rw [← sq_abs t, ht_abs]
    have htt : t * t = d ^ 2 := by rw [← sq, ht_sq]
    have hd_sq : d ^ 2 ≤ 1 / 16 := by nlinarith only [hd_pos, hd_le_quarter]
    have ht_le_quarter : |t| ≤ 1 / 4 := ht_abs ▸ hd_le_quarter
    have hRt : admmR A 1 (P t) = Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (5 / 4 : ℝ) else t / 2)
        else (if j = 0 then t / 2 else d ^ 2 * (1 + d ^ 2)) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [admmR_def, P, A, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, one_smul, Fin.sum_univ_one, Fin.sum_univ_three]
      · norm_num
      · norm_num; ring
      · norm_num; ring
      · norm_num; rw [htt]; ring
    have hRt_det : (admmR A 1 (P t)).det = d ^ 2 * denom := by
      rw [hRt, Matrix.det_fin_two]
      simp only [Matrix.of_apply]
      calc (5 / 4 : ℝ) * (d ^ 2 * (1 + d ^ 2)) - t / 2 * (t / 2)
        _ = (5 / 4 : ℝ) * (d ^ 2 * (1 + d ^ 2)) - t ^ 2 / 4 := by ring
        _ = d ^ 2 * denom := by rw [ht_sq]; dsimp [denom]; ring
    have hRt_inv : (admmR A 1 (P t))⁻¹ = (1 / (d ^ 2 * denom)) • Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then d ^ 2 * (1 + d ^ 2) else -(t / 2))
        else (if j = 0 then -(t / 2) else 5 / 4) := by
      rw [hRt]
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul, denom]
      · field_simp; rw [ht_sq]; ring
      · ring
      · ring
      · field_simp; rw [ht_sq]; ring
    have htau : admmTau A 1 (P t) Y = Matrix.of fun i _ ↦ if i = 0 then tau0 else tau1 := by
      rw [admmTau_def, hRt_inv]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply,
          A, Y, Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one] <;>
        · dsimp [tau0, tau1, denom]; field_simp; ring
    have hb : admmB A 1 (P t) Y = Matrix.of fun i _ ↦
        if i.val = 0 then (d ^ 2 / 2) / denom else if i.val = 1 then -(t / 2) / denom else 0 := by
      rw [admmB_def, htau]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
      · dsimp [tau0, tau1, denom]; field_simp; rw [ht_sq]; ring
      · dsimp [tau0, tau1, denom]; field_simp; ring
      · simp
    have hst1 : matSoftThreshold (1 / 1) (admmB A 1 (P t) Y) = 0 := by
      rw [div_one, hb]
      ext i j; fin_cases i <;> fin_cases j
      · simp only [matSoftThreshold_apply, Matrix.of_apply, Matrix.zero_apply, ↓reduceIte]
        refine Real.softThreshold_of_abs_le ?_
        have hpos_val : 0 ≤ (d ^ 2 / 2) / denom := div_nonneg (by positivity) hdenom.le
        rw [abs_of_nonneg hpos_val]
        refine (div_le_one hdenom).mpr ?_
        dsimp [denom]
        nlinarith only [hd_sq, sq_nonneg d]
      · simp only [matSoftThreshold_apply, Matrix.of_apply, Matrix.zero_apply]
        norm_num
        refine Real.softThreshold_of_abs_le ?_
        rw [abs_div, abs_neg, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_of_pos hdenom]
        refine (div_le_one hdenom).mpr ?_
        dsimp [denom]
        nlinarith only [ht_le_quarter, sq_nonneg d]
      · simp only [matSoftThreshold_apply, Matrix.of_apply, Matrix.zero_apply]
        norm_num
        exact Real.softThreshold_zero_right_of_nonneg zero_le_one
    have hL1 : admmIntermediateDecoder A 1 1 (P t) 1 Y =
        Matrix.fromRows (admmB A 1 (P t) Y) (0 : Matrix (Fin 3) (Fin 1) ℝ) := by
      rw [admmIntermediateDecoder_one, admmLayer1_def, hst1, Matrix.mul_zero, add_zero,
        admmIPrime_mul]
    have hW_tau : (admmR A 1 (P t))⁻¹ * ((P t)ᵀ * admmB A 1 (P t) Y) =
        (1 - tau0) • admmTau A 1 (P t) Y := by
      have hS_tau : (P t)ᵀ * admmB A 1 (P t) Y = ((P t)ᵀ * P t) * admmTau A 1 (P t) Y := by
        rw [admmB_def, Matrix.mul_assoc]
      have hRR : (admmR A 1 (P t))⁻¹ * admmR A 1 (P t) = 1 :=
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rw [hRt_det]; positivity))
      have hsplit : ((P t)ᵀ * P t) = admmR A 1 (P t) - Aᵀ * A := by
        rw [admmR_def, one_smul]; abel
      rw [hS_tau, ← Matrix.mul_assoc, hsplit, Matrix.mul_sub, hRR, Matrix.sub_mul,
        Matrix.one_mul, Matrix.mul_assoc, htau, hRt_inv]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.smul_apply,
          smul_eq_mul, Matrix.transpose_apply, A, Fin.sum_univ_two]
      · norm_num; dsimp [tau0, denom]; field_simp
      · norm_num; dsimp [tau0, tau1, denom]; field_simp; ring
    have hThV : admmTheta A 1 (P t) * admmIntermediateDecoder A 1 1 (P t) 1 Y + admmB A 1 (P t) Y =
        -(1 - tau0) • admmB A 1 (P t) Y := by
      rw [hL1, admmTheta_def, admmW_def, one_smul, Matrix.fromCols_mul_fromRows, Matrix.mul_zero,
        add_zero]
      have hmul_b : (-1 - P t * (admmR A 1 (P t))⁻¹ * (P t)ᵀ) * admmB A 1 (P t) Y +
          admmB A 1 (P t) Y =
          -(P t * ((admmR A 1 (P t))⁻¹ * ((P t)ᵀ * admmB A 1 (P t) Y))) := by
        rw [Matrix.sub_mul, Matrix.neg_mul, Matrix.one_mul,
          Matrix.mul_assoc (P t * (admmR A 1 (P t))⁻¹), Matrix.mul_assoc (P t)]
        abel
      rw [hmul_b, hW_tau, Matrix.mul_smul, ← admmB_def]
      ext i j; simp; ring
    have hst2 : matSoftThreshold (1 / 1)
        (admmTheta A 1 (P t) * admmIntermediateDecoder A 1 1 (P t) 1 Y + admmB A 1 (P t) Y) =
        0 := by
      rw [div_one, hThV]
      have h1mt : 0 ≤ 1 - tau0 := by
        dsimp [tau0]; rw [sub_nonneg]
        refine (div_le_one hdenom).mpr ?_
        dsimp [denom]
        nlinarith only [sq_nonneg d]
      have h1mt_le : 1 - tau0 ≤ 1 := by
        dsimp [tau0]; linarith only [show 0 ≤ (1 + d ^ 2) / denom by positivity]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [matSoftThreshold_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
      · refine Real.softThreshold_of_abs_le ?_
        rw [abs_mul, abs_neg, abs_of_nonneg h1mt, hb]
        simp only [Matrix.of_apply]
        norm_num
        have hpos_val : 0 ≤ (d ^ 2 / 2) / denom := div_nonneg (by positivity) hdenom.le
        rw [abs_of_nonneg hpos_val]
        calc (1 - tau0) * ((d ^ 2 / 2) / denom) ≤ 1 * ((d ^ 2 / 2) / denom) :=
              mul_le_mul_of_nonneg_right h1mt_le hpos_val
          _ ≤ 1 := by
              rw [one_mul]; refine (div_le_one hdenom).mpr ?_
              dsimp [denom]; nlinarith only [hd_sq, sq_nonneg d]
      · refine Real.softThreshold_of_abs_le ?_
        rw [abs_mul, abs_neg, abs_of_nonneg h1mt, hb]
        simp only [Matrix.of_apply]
        norm_num
        rw [abs_div, abs_neg, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_of_pos hdenom]
        calc (1 - tau0) * ((|t| / 2) / denom) ≤ 1 * ((|t| / 2) / denom) :=
              mul_le_mul_of_nonneg_right h1mt_le (by positivity)
          _ ≤ 1 := by
              rw [one_mul]; refine (div_le_one hdenom).mpr ?_
              dsimp [denom]; nlinarith only [ht_le_quarter, sq_nonneg d]
      · rw [hb]
        simp only [Matrix.of_apply]
        norm_num
        exact Real.softThreshold_zero_right_of_nonneg zero_le_one
    have hL2 : admmIntermediateDecoder A 1 1 (P t) 2 Y =
        Matrix.fromRows ((2 : ℝ) • admmB A 1 (P t) Y - admmW A 1 (P t) * admmB A 1 (P t) Y)
          (0 : Matrix (Fin 3) (Fin 1) ℝ) := by
      rw [admmIntermediateDecoder_succ_succ, admmLayerStep_def, hst2, Matrix.mul_zero, add_zero,
        admmThetaTilde_def, Matrix.fromRows_mul, Matrix.zero_mul, hL1, admmIPrime_mul,
        admmLambda_def, Matrix.fromCols_mul_fromRows, Matrix.mul_zero, add_zero]
      ext (i | i) j <;> simp [Matrix.sub_mul, Matrix.one_mul, two_smul]; ring
    rw [admmAffineMap_def, hL2, admmCPhi_def, Matrix.fromCols_mul_fromRows, Matrix.mul_zero,
      add_zero, one_smul]
    have hC_b : (-((admmR A 1 (P t))⁻¹ * (P t)ᵀ)) *
        ((2 : ℝ) • admmB A 1 (P t) Y - admmW A 1 (P t) * admmB A 1 (P t) Y) =
        -((2 : ℝ) • ((admmR A 1 (P t))⁻¹ * ((P t)ᵀ * admmB A 1 (P t) Y))) +
          (admmR A 1 (P t))⁻¹ * ((P t)ᵀ * (admmW A 1 (P t) * admmB A 1 (P t) Y)) := by
      rw [Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_smul,
        Matrix.mul_assoc ((admmR A 1 (P t))⁻¹), Matrix.mul_assoc ((admmR A 1 (P t))⁻¹),
        sub_eq_add_neg, neg_add, neg_neg]
    have hWW : (admmR A 1 (P t))⁻¹ * ((P t)ᵀ * (admmW A 1 (P t) * admmB A 1 (P t) Y)) =
        (1 - tau0) ^ 2 • admmTau A 1 (P t) Y := by
      have hw_b : admmW A 1 (P t) * admmB A 1 (P t) Y =
          P t * ((admmR A 1 (P t))⁻¹ * ((P t)ᵀ * admmB A 1 (P t) Y)) := by
        rw [admmW_def, one_smul, Matrix.mul_assoc, Matrix.mul_assoc]
      rw [hw_b, hW_tau, Matrix.mul_smul, ← admmB_def, Matrix.mul_smul, Matrix.mul_smul,
        hW_tau, smul_smul, ← sq]
    have hsim : (-((admmR A 1 (P t))⁻¹ * (P t)ᵀ)) *
          ((2 : ℝ) • admmB A 1 (P t) Y - admmW A 1 (P t) * admmB A 1 (P t) Y) +
          admmTau A 1 (P t) Y =
        (tau0 ^ 2) • admmTau A 1 (P t) Y := by
      ext i j
      rw [Matrix.add_apply, hC_b, hW_tau, hWW]
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hsim, htau]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sq]; ring
  let tau0 : ℝ := (1 + d ^ 2) / denom
  let y1_abs : ℝ := tau0 ^ 2 / (2 * d * denom)
  have hd_sq : d ^ 2 ≤ 1 / 16 := by nlinarith only [hd_pos, hd_le_quarter]
  have htau0_ge : (4 / 5 : ℝ) ≤ tau0 := by
    dsimp [tau0]; rw [le_div_iff₀ hdenom]; dsimp [denom]; nlinarith only [hd_sq]
  have hy1_gt_one : 1 < y1_abs := by
    dsimp [y1_abs]
    have hnum_gt : (16 / 25 : ℝ) ≤ tau0 ^ 2 := by nlinarith only [htau0_ge]
    have hdenom_le : denom ≤ 69 / 64 := by dsimp [denom]; linarith only [hd_sq]
    have hden_lt : 2 * d * denom ≤ 69 / 128 := by nlinarith only [hd_pos, hd_le_quarter, hdenom_le]
    have hden_pos : 0 < 2 * d * denom := by positivity
    rw [one_lt_div hden_pos]
    linarith only [hnum_gt, hden_lt]
  let nrm_out : ℝ := √((tau0 ^ 3) ^ 2 + y1_abs ^ 2)
  have hnrm_gt_one : 1 < nrm_out := by
    dsimp [nrm_out]
    refine (Real.lt_sqrt_of_sq_lt ?_)
    nlinarith only [sq_nonneg (tau0 ^ 3), hy1_gt_one]
  have htau0_le_one : tau0 ≤ 1 := by
    dsimp [tau0]; refine (div_le_one hdenom).mpr ?_; dsimp [denom]; nlinarith only [sq_nonneg d]
  have hy1_div_nrm : (1 / 2 : ℝ) < y1_abs / nrm_out := by
    have htau0_nn : 0 ≤ tau0 := by dsimp [tau0]; positivity
    have hnrm_sq_le : nrm_out ^ 2 < 4 * y1_abs ^ 2 := by
      dsimp [nrm_out]
      rw [Real.sq_sqrt (by positivity)]
      have htau0_sq : tau0 ^ 2 ≤ 1 := by nlinarith only [htau0_nn, htau0_le_one]
      have htau3_sq : (tau0 ^ 3) ^ 2 ≤ 1 := by
        have htau3_le : tau0 ^ 3 ≤ 1 := by nlinarith only [htau0_nn, htau0_le_one, htau0_sq]
        have hnn : 0 ≤ tau0 ^ 3 := by positivity
        nlinarith only [hnn, htau3_le]
      nlinarith only [htau3_sq, hy1_gt_one]
    have hnrm_lt : nrm_out < 2 * y1_abs := by
      refine (sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
      linarith only [hnrm_sq_le]
    rw [lt_div_iff₀ (zero_lt_one.trans hnrm_gt_one)]
    linarith only [hnrm_lt]
  have hcol_clip : ∀ {t : ℝ}, t = d ∨ t = -d →
      clipOutMat 1 (admmAffineMap A 1 (P t) Y (admmIntermediateDecoder A 1 1 (P t) 2 Y)) 1 0 =
        -(t / d) * (y1_abs / nrm_out) := by
    intro t ht
    have ht_abs : |t| = d := by rcases ht with rfl | rfl <;> simp [abs_of_pos hd_pos]
    have haff : admmAffineMap A 1 (P t) Y (admmIntermediateDecoder A 1 1 (P t) 2 Y) =
        Matrix.of fun i _ ↦ if i = 0 then tau0 ^ 3 else tau0 ^ 2 * (-t / (2 * d ^ 2 * denom)) :=
      hcalc_P ht_abs
    let v : EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        (fun r ↦ admmAffineMap A 1 (P t) Y (admmIntermediateDecoder A 1 1 (P t) 2 Y) r 0)
    have hv_norm : ‖v‖ = nrm_out := by
      have h0 : v.ofLp 0 = tau0 ^ 3 := by dsimp [v]; rw [haff]; simp
      have h1 : v.ofLp 1 = tau0 ^ 2 * (-t / (2 * d ^ 2 * denom)) := by
        dsimp [v]; rw [haff]; simp
      dsimp [nrm_out]
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, h0, h1, Real.norm_eq_abs, sq_abs,
        Real.norm_eq_abs, sq_abs]
      congr 2
      have ht2 : t ^ 2 = d ^ 2 := by rw [← sq_abs t, ht_abs]
      have hd_ne : d ≠ 0 := hd_pos.ne'
      have hden_ne : denom ≠ 0 := hdenom.ne'
      dsimp [y1_abs]
      rw [mul_pow, div_pow, div_pow, div_pow, neg_sq, ht2]
      field_simp
    have hv_not : ¬ (‖v‖ ≤ 1) := by rw [hv_norm]; linarith only [hnrm_gt_one]
    rw [clipOutMat_apply, clipOut_def]
    change (if ‖v‖ ≤ 1 then v else (1 / ‖v‖) • v).ofLp 1 = _
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv_not, PiLp.smul_apply, smul_eq_mul]
    change (1 / ‖v‖) *
        (admmAffineMap A 1 (P t) Y (admmIntermediateDecoder A 1 1 (P t) 2 Y)) 1 0 =
      _
    rw [hv_norm, haff]
    simp only [Matrix.of_apply]
    norm_num
    have hd_ne : d ≠ 0 := hd_pos.ne'
    have hden_ne : denom ≠ 0 := hdenom.ne'
    have hnrm_ne : nrm_out ≠ 0 := (zero_lt_one.trans hnrm_gt_one).ne'
    dsimp [y1_abs]
    field_simp
  have hfrob_diff : 1 < frobNorm (clipOutMat 1 (admmAffineMap A 1 Φ₁ Y
      (admmIntermediateDecoder A 1 1 Φ₁ 2 Y)) -
      clipOutMat 1 (admmAffineMap A 1 Φ₂ Y (admmIntermediateDecoder A 1 1 Φ₂ 2 Y))) := by
    have hc1 := hcol_clip (Or.inl rfl)
    have hc2 := hcol_clip (Or.inr rfl)
    have hdiff_10 : (clipOutMat 1 (admmAffineMap A 1 Φ₁ Y
        (admmIntermediateDecoder A 1 1 Φ₁ 2 Y)) -
        clipOutMat 1 (admmAffineMap A 1 Φ₂ Y (admmIntermediateDecoder A 1 1 Φ₂ 2 Y))) 1 0 =
        -2 * (y1_abs / nrm_out) := by
      rw [Matrix.sub_apply]
      rw [hc1, hc2]
      have hd_ne : d ≠ 0 := hd_pos.ne'
      field_simp; ring
    have hsq_ge : (1 : ℝ) ^ 2 < frobNorm (clipOutMat 1 (admmAffineMap A 1 Φ₁ Y
        (admmIntermediateDecoder A 1 1 Φ₁ 2 Y)) -
        clipOutMat 1 (admmAffineMap A 1 Φ₂ Y (admmIntermediateDecoder A 1 1 Φ₂ 2 Y))) ^ 2 := by
      rw [frobNorm_sq, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one, hdiff_10]
      nlinarith only [sq_nonneg ((clipOutMat 1 (admmAffineMap A 1 Φ₁ Y
        (admmIntermediateDecoder A 1 1 Φ₁ 2 Y)) -
        clipOutMat 1 (admmAffineMap A 1 Φ₂ Y (admmIntermediateDecoder A 1 1 Φ₂ 2 Y))) 0 0),
        hy1_div_nrm]
    exact (sq_lt_sq₀ zero_le_one (frobNorm_nonneg _)).mp hsq_ge
  refine ⟨Φ₁, Φ₂, hS_unit d, hS_norm d (by simpa [abs_of_pos hd_pos] using hd_le_quarter),
    hS_unit (-d), hS_norm (-d) (by simpa [abs_neg, abs_of_pos hd_pos] using hd_le_quarter), ?_⟩
  by_cases hC0 : 0 ≤ C
  · exact (mul_le_mul_of_nonneg_left hP1_diff hC0).trans_lt (by linarith only [hd_C, hfrob_diff])
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC0) (opNorm_nonneg _)).trans_lt
      (zero_lt_one.trans hfrob_diff)

/-- Counterexample 4b for Corollary `\ref{lipdec}` (`Eq. (47)`) when Assumption `\ref{assume2}`
also holds on both frames (`arXiv:2303.05582v3`): for `m = 1 < n = 2 < N = 3`, `β = 1`, `ρ = 1`,
`B_out = 2`, `L = 2`, `Y = [[1]]`, and any claimed uniform lower frame bound `0 < α ≤ 1`, there
exist `A ≠ 0`, `lam > 0`, and `Φ₁, Φ₂ ∈ ℱ_1` both satisfying Assumption `\ref{assume1}`
(`IsUnit (frameOpMat Φᵢ)`) and Assumption `\ref{assume2}`
(`1 * opNorm (frameOpMat Φᵢ)⁻¹ * opNorm A < 1`), yet
`lipschitzSigma A 1 α 1 2 Y * opNorm (Φ₂ - Φ₁) < frobNorm (dec(Φ₁) - dec(Φ₂))`. -/
theorem counterexample_cor_lipdec_assume2_over_f_beta :
    ∀ {α : ℝ}, 0 < α → α ≤ 1 →
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (Φ₁ Φ₂ : Matrix (Fin 3) (Fin 2) ℝ)
      (Y : Matrix (Fin 1) (Fin 1) ℝ) (lam : ℝ),
      1 < 2 ∧ 2 < 3 ∧ A ≠ 0 ∧ 0 < lam ∧
      IsUnit (frameOpMat Φ₁) ∧ opNorm (frameOpMat Φ₁) ≤ 1 ∧
      IsUnit (frameOpMat Φ₂) ∧ opNorm (frameOpMat Φ₂) ≤ 1 ∧
      (1 : ℝ) * opNorm (frameOpMat Φ₁)⁻¹ * opNorm A < 1 ∧
      (1 : ℝ) * opNorm (frameOpMat Φ₂)⁻¹ * opNorm A < 1 ∧
      lipschitzSigma A 1 α 1 2 Y * opNorm (Φ₂ - Φ₁) <
        frobNorm (clipOutMat 2 (admmAffineMap A 1 Φ₁ Y (admmIntermediateDecoder A 1 lam Φ₁ 2 Y)) -
          clipOutMat 2 (admmAffineMap A 1 Φ₂ Y (admmIntermediateDecoder A 1 lam Φ₂ 2 Y))) := by
  intro α hα hα1
  let Y : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let S_ub : ℝ := lipschitzSigma (cWitnessA : Matrix (Fin 1) (Fin 2) ℝ) 1 α 1 2 Y
  have hS_ub_nn : 0 ≤ S_ub := lipschitzSigma_nonneg cWitnessA hα hα1 zero_lt_one 2 Y
  let d : ℝ := min (1 / 100 : ℝ) (1 / (4 * S_ub + 4))
  have hd_pos : 0 < d := lt_min (by norm_num) (by positivity)
  have hd_le_100 : d ≤ 1 / 100 := min_le_left _ _
  have hd_Sub : S_ub * d ≤ 1 / 4 := by
    have hd_le : d ≤ 1 / (4 * S_ub + 4) := min_le_right _ _
    have hden_pos : 0 < 4 * S_ub + 4 := by positivity
    have hmul : d * (4 * S_ub + 4) ≤ 1 := (le_div_iff₀ hden_pos).mp hd_le
    nlinarith
  let a : ℝ := d ^ 2 / 2
  let lam : ℝ := d ^ 3
  have ha_pos : 0 < a := by positivity
  have hlam_pos : 0 < lam := by positivity
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 0 else a
  let Φ₁ := diagCounterPhi d
  let Φ₂ := diagCounterPhi (2 * d)
  have hA_ne : A ≠ 0 := by
    intro h0
    have h1 := congrArg (fun M : Matrix (Fin 1) (Fin 2) ℝ ↦ M 0 1) h0
    simp [A] at h1
    linarith
  have hopA : opNorm A = a := by
    refine le_antisymm (opNorm_le_bound A ha_pos.le fun x ↦ ?_) ?_
    · refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ha_pos.le (norm_nonneg _))).mp ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
        Fin.sum_univ_two]
      have h0 : (A *ᵥ x.ofLp) 0 = a * x.ofLp 1 := by
        simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change ‖(A *ᵥ x.ofLp) 0‖ ^ 2 ≤ a ^ 2 * (‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2)
      rw [h0]
      simp only [Real.norm_eq_abs, sq_abs, mul_pow]
      nlinarith [sq_nonneg a, sq_nonneg (x.ofLp 0)]
    · let e₁ : EuclideanSpace ℝ (Fin 2) :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun j ↦ if j = 1 then 1 else 0)
      have he₁_norm : ‖e₁‖ = 1 := by
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₁]
      have hAe₁ : ‖(EuclideanSpace.equiv (Fin 1) ℝ).symm (A *ᵥ e₁.ofLp)‖ = a := by
        refine (sq_eq_sq₀ (norm_nonneg _) ha_pos.le).mp ?_
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        have h0 : (A *ᵥ e₁.ofLp) 0 = a := by
          simp [A, e₁, Matrix.mulVec, dotProduct]
        change ‖(A *ᵥ e₁.ofLp) 0‖ ^ 2 = a ^ 2
        rw [h0, Real.norm_eq_abs, sq_abs]
      have hmul := opNorm_mulVec_le A e₁
      rw [he₁_norm, hAe₁, mul_one] at hmul
      exact hmul
  have hS1_inv : opNorm (frameOpMat Φ₁)⁻¹ ≤ (d ^ 2)⁻¹ := by
    rw [diagCounterPhi_frameOpMat]
    exact opNorm_diag_two_inv_le (by positivity) (by nlinarith)
  have hS2_inv : opNorm (frameOpMat Φ₂)⁻¹ ≤ ((2 * d) ^ 2)⁻¹ := by
    rw [diagCounterPhi_frameOpMat]
    exact opNorm_diag_two_inv_le (by positivity) (by nlinarith)
  have hassume1 : (1 : ℝ) * opNorm (frameOpMat Φ₁)⁻¹ * opNorm A < 1 := by
    rw [hopA, one_mul]
    have hd2_pos : 0 < d ^ 2 := by positivity
    calc opNorm (frameOpMat Φ₁)⁻¹ * a ≤ (d ^ 2)⁻¹ * (d ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hS1_inv ha_pos.le
      _ = 1 / 2 := by field_simp [hd2_pos.ne']
      _ < 1 := by norm_num
  have hassume2 : (1 : ℝ) * opNorm (frameOpMat Φ₂)⁻¹ * opNorm A < 1 := by
    rw [hopA, one_mul]
    have h2d2_pos : 0 < (2 * d) ^ 2 := by positivity
    calc opNorm (frameOpMat Φ₂)⁻¹ * a ≤ ((2 * d) ^ 2)⁻¹ * (d ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hS2_inv ha_pos.le
      _ = 1 / 8 := by field_simp [hd_pos.ne']; ring
      _ < 1 := by norm_num
  have hSigma_le : lipschitzSigma A 1 α 1 2 Y ≤ S_ub := by
    have hopA_le : opNorm A ≤ opNorm (cWitnessA : Matrix (Fin 1) (Fin 2) ℝ) := by
      rw [hopA, opNorm_cWitnessA]; dsimp [a]; nlinarith
    have hq0 : 0 ≤ qConst α 1 := by rw [qConst_def]; positivity
    have hG0 : 0 ≤ gConst α 1 1 := by rw [gConst_def]; positivity
    have hK_le : lipschitzK A 1 α 1 2 Y ≤ lipschitzK cWitnessA 1 α 1 2 Y := by
      rw [lipschitzK_def, lipschitzK_def]
      refine add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ ?_)
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (pow_nonneg hG0 _)
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (frobNorm_nonneg Y))
        (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hG0 _)
      exact mul_le_mul_of_nonneg_left hopA_le (by positivity)
    dsimp [S_ub]
    rw [lipschitzSigma_def, lipschitzSigma_def]
    refine mul_le_mul_of_nonneg_left (add_le_add hK_le ?_) (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hopA_le (by norm_num))
        (frobNorm_nonneg Y)) hq0) (by positivity)
  have hdiff_phi : opNorm (Φ₂ - Φ₁) ≤ d := by
    refine (opNorm_le_frobNorm (Φ₂ - Φ₁)).trans ?_
    refine (sq_le_sq₀ (frobNorm_nonneg _) hd_pos.le).mp ?_
    rw [frobNorm_sq, Fin.sum_univ_three]
    have hsub : Φ₂ - Φ₁ = Matrix.of fun i j ↦
        if i.val = 1 ∧ j.val = 1 then d else 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Φ₁, Φ₂, diagCounterPhi]; ring
    rw [hsub]
    simp [Fin.sum_univ_two]
  have hlhs_le : lipschitzSigma A 1 α 1 2 Y * opNorm (Φ₂ - Φ₁) ≤ 1 / 4 := by
    have hSig_nn : 0 ≤ lipschitzSigma A 1 α 1 2 Y :=
      lipschitzSigma_nonneg A hα hα1 zero_lt_one 2 Y
    calc lipschitzSigma A 1 α 1 2 Y * opNorm (Φ₂ - Φ₁)
      _ ≤ lipschitzSigma A 1 α 1 2 Y * d := mul_le_mul_of_nonneg_left hdiff_phi hSig_nn
      _ ≤ S_ub * d := mul_le_mul_of_nonneg_right hSigma_le hd_pos.le
      _ ≤ 1 / 4 := hd_Sub
  let r2₁ : ℝ := a ^ 2 + d ^ 2
  let r2₂ : ℝ := a ^ 2 + (2 * d) ^ 2
  let out1₁ : ℝ := (1 + d ^ 2 / r2₁ + (d ^ 2 / r2₁) ^ 2) * (a / r2₁) -
    (d / r2₁) * (5 + 2 * (d ^ 2 / r2₁)) * lam
  let out1₂ : ℝ := (1 + (2 * d) ^ 2 / r2₂ + ((2 * d) ^ 2 / r2₂) ^ 2) * (a / r2₂) -
    ((2 * d) / r2₂) * (5 + 2 * ((2 * d) ^ 2 / r2₂)) * lam
  have hr2₁_pos : 0 < r2₁ := by dsimp [r2₁]; positivity
  have hr2₂_pos : 0 < r2₂ := by dsimp [r2₂]; positivity
  have hd2_ub : d ^ 2 ≤ 1 / 10000 := by nlinarith only [hd_pos, hd_le_100]
  have hd_lam₁ : d * (a / r2₁) > lam := by
    have hnum_gt : lam * r2₁ < d * a := by
      dsimp [lam, a, r2₁]
      have hsub : d ^ 3 * ((d ^ 2 / 2) ^ 2 + d ^ 2) = d ^ 3 * ((d ^ 2 / 4 + 1) * d ^ 2) := by
        ring
      have hfactor : d ^ 3 * ((d ^ 2 / 4 + 1) * d ^ 2) < d ^ 3 * (1 / 2) := by
        have h1 : d ^ 2 / 4 + 1 ≤ 2 := by linarith only [hd2_ub]
        have h2 : (d ^ 2 / 4 + 1) * d ^ 2 < 1 / 2 := by nlinarith only [h1, hd2_ub, sq_nonneg d]
        exact mul_lt_mul_of_pos_left h2 (pow_pos hd_pos 3)
      have hid : d * (d ^ 2 / 2) = d ^ 3 * (1 / 2) := by ring
      linarith only [hsub, hfactor, hid]
    rw [gt_iff_lt, mul_div_assoc']
    exact (lt_div_iff₀ hr2₁_pos).mpr hnum_gt
  have hth₁ : (1 + d ^ 2 / r2₁) * (d * (a / r2₁)) -
      (1 + 2 * (d ^ 2 / r2₁)) * lam > lam := by
    have hd2_le : d ^ 2 ≤ r2₁ := by dsimp [r2₁]; linarith only [sq_nonneg a]
    have hr2₁_le : r2₁ ≤ (5 / 4 : ℝ) * d ^ 2 := by
      dsimp [r2₁, a]
      have hd4 : d ^ 4 ≤ d ^ 2 := by nlinarith only [hd2_ub, sq_nonneg d]
      nlinarith only [hd4, sq_nonneg d]
    have hw_ge : (4 / 5 : ℝ) ≤ d ^ 2 / r2₁ :=
      (le_div_iff₀ hr2₁_pos).mpr (by linarith only [hr2₁_le])
    have hw_le : d ^ 2 / r2₁ ≤ 1 := (div_le_one hr2₁_pos).mpr hd2_le
    have hta_ge : (2 / 5 : ℝ) ≤ a / r2₁ := by
      rw [le_div_iff₀ hr2₁_pos]
      dsimp [a]; linarith only [hr2₁_le]
    have hdt_ge : (2 / 5 : ℝ) * d ≤ d * (a / r2₁) := by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hta_ge hd_pos.le
    have hlam_small : lam ≤ (1 / 10000 : ℝ) * d := by
      dsimp [lam]; nlinarith only [hd_pos, hd2_ub]
    have hw_nn : 0 ≤ d ^ 2 / r2₁ := by positivity
    nlinarith only [hw_ge, hw_le, hw_nn, hdt_ge, hlam_small, hlam_pos, hd_pos]
  have hd_lam₂ : (2 * d) * (a / r2₂) > lam := by
    have hmul : lam * r2₂ < (2 * d) * a := by
      dsimp [lam, a, r2₂]
      have hfactor : d ^ 3 * ((d ^ 2 / 4 + 4) * d ^ 2) < d ^ 3 := by
        have h1 : d ^ 2 / 4 + 4 ≤ 5 := by linarith only [hd2_ub]
        have h2 : (d ^ 2 / 4 + 4) * d ^ 2 < 1 := by nlinarith only [h1, hd2_ub, sq_nonneg d]
        calc d ^ 3 * ((d ^ 2 / 4 + 4) * d ^ 2) < d ^ 3 * 1 :=
              mul_lt_mul_of_pos_left h2 (pow_pos hd_pos 3)
          _ = d ^ 3 := mul_one _
      have hid1 : d ^ 3 * ((d ^ 2 / 2) ^ 2 + (2 * d) ^ 2) = d ^ 3 * ((d ^ 2 / 4 + 4) * d ^ 2) := by
        ring
      have hid2 : 2 * d * (d ^ 2 / 2) = d ^ 3 := by ring
      linarith only [hfactor, hid1, hid2]
    rw [gt_iff_lt, mul_div_assoc']
    exact (lt_div_iff₀ hr2₂_pos).mpr hmul
  have hth₂ : (1 + (2 * d) ^ 2 / r2₂) * ((2 * d) * (a / r2₂)) -
      (1 + 2 * ((2 * d) ^ 2 / r2₂)) * lam > lam := by
    have h4d2_le : (2 * d) ^ 2 ≤ r2₂ := by dsimp [r2₂]; linarith only [sq_nonneg a]
    have hr2₂_le : r2₂ ≤ (17 / 4 : ℝ) * d ^ 2 := by
      dsimp [r2₂, a]
      have hd4 : d ^ 4 ≤ d ^ 2 := by nlinarith only [hd2_ub, sq_nonneg d]
      nlinarith only [hd4, sq_nonneg d]
    have hw_ge : (16 / 17 : ℝ) ≤ (2 * d) ^ 2 / r2₂ :=
      (le_div_iff₀ hr2₂_pos).mpr (by linarith only [hr2₂_le])
    have hw_le : (2 * d) ^ 2 / r2₂ ≤ 1 := (div_le_one hr2₂_pos).mpr h4d2_le
    have hta_ge : (2 / 17 : ℝ) ≤ a / r2₂ := by
      rw [le_div_iff₀ hr2₂_pos]
      dsimp [a]; linarith only [hr2₂_le]
    have hdt_ge : (4 / 17 : ℝ) * d ≤ (2 * d) * (a / r2₂) := by
      have hm := mul_le_mul_of_nonneg_left hta_ge (by positivity : 0 ≤ 2 * d)
      linarith only [hm]
    have hlam_small : lam ≤ (1 / 10000 : ℝ) * d := by
      dsimp [lam]; nlinarith only [hd_pos, hd2_ub]
    have hw_nn : 0 ≤ (2 * d) ^ 2 / r2₂ := by positivity
    nlinarith only [hw_ge, hw_le, hw_nn, hdt_ge, hlam_small, hlam_pos, hd_pos]
  have haff₁ : admmAffineMap A 1 Φ₁ Y (admmIntermediateDecoder A 1 lam Φ₁ 2 Y) =
      Matrix.of fun i _ ↦ if i = 0 then 0 else out1₁ :=
    diagCounter_output_formula hd_pos ha_pos hlam_pos hd_lam₁ hth₁
  have haff₂ : admmAffineMap A 1 Φ₂ Y (admmIntermediateDecoder A 1 lam Φ₂ 2 Y) =
      Matrix.of fun i _ ↦ if i = 0 then 0 else out1₂ :=
    diagCounter_output_formula (by positivity) ha_pos hlam_pos hd_lam₂ hth₂
  have hout1₁_bounds : (6 / 5 : ℝ) ≤ out1₁ ∧ out1₁ ≤ 2 := by
    have hd2_le : d ^ 2 ≤ r2₁ := by dsimp [r2₁]; linarith only [sq_nonneg a]
    have hr2₁_le : r2₁ ≤ (10001 / 10000 : ℝ) * d ^ 2 := by
      dsimp [r2₁, a]
      nlinarith only [hd2_ub, sq_nonneg d]
    have hw_le : d ^ 2 / r2₁ ≤ 1 := (div_le_one hr2₁_pos).mpr hd2_le
    have hw_nn : 0 ≤ d ^ 2 / r2₁ := by positivity
    have hw_ge : (10000 / 10001 : ℝ) ≤ d ^ 2 / r2₁ :=
      (le_div_iff₀ hr2₁_pos).mpr (by linarith only [hr2₁_le])
    have htau_ge : (5000 / 10001 : ℝ) ≤ a / r2₁ := by
      rw [le_div_iff₀ hr2₁_pos]
      dsimp [a]; linarith only [hr2₁_le]
    have htau_le : a / r2₁ ≤ 1 / 2 := by
      rw [div_le_iff₀ hr2₁_pos]
      dsimp [r2₁, a]; nlinarith only [sq_nonneg (d ^ 2)]
    have htau_nn : 0 ≤ a / r2₁ := by positivity
    have hdr_le : d / r2₁ ≤ 1 / d := by
      rw [div_le_div_iff₀ hr2₁_pos hd_pos]
      dsimp [r2₁]; nlinarith only [sq_nonneg a, hd_pos]
    have hdr_lam_le : (d / r2₁) * (5 + 2 * (d ^ 2 / r2₁)) * lam ≤ 1 / 1000 := by
      have h1 : (d / r2₁) * lam ≤ d ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right hdr_le hlam_pos.le
        have heq : (1 / d) * lam = d ^ 2 := by dsimp [lam]; field_simp [hd_pos.ne']
        linarith only [hmul, heq]
      have h52 : 5 + 2 * (d ^ 2 / r2₁) ≤ 10 := by linarith only [hw_le]
      have hdr_nn : 0 ≤ (d / r2₁) * lam := by positivity
      have hm := mul_le_mul_of_nonneg_left h52 hdr_nn
      nlinarith only [h1, hm, hd2_ub, hdr_nn]
    have hhdr_lam_nn : 0 ≤ (d / r2₁) * (5 + 2 * (d ^ 2 / r2₁)) * lam := by positivity
    have hlead_ge : (6 / 5 : ℝ) + 1 / 1000 ≤ (1 + d ^ 2 / r2₁ + (d ^ 2 / r2₁) ^ 2) * (a / r2₁) := by
      have h1w : (299 / 100 : ℝ) ≤ 1 + d ^ 2 / r2₁ + (d ^ 2 / r2₁) ^ 2 := by nlinarith only [hw_ge]
      nlinarith only [h1w, htau_ge]
    have hlead_le : (1 + d ^ 2 / r2₁ + (d ^ 2 / r2₁) ^ 2) * (a / r2₁) ≤ 2 := by
      have h1w : 1 + d ^ 2 / r2₁ + (d ^ 2 / r2₁) ^ 2 ≤ 3 := by
        nlinarith only [hw_nn, hw_le]
      nlinarith only [h1w, htau_nn, htau_le]
    dsimp [out1₁]
    exact ⟨by linarith only [hlead_ge, hdr_lam_le], by linarith only [hlead_le, hhdr_lam_nn]⟩
  have hout1₂_bounds : 0 ≤ out1₂ ∧ out1₂ ≤ 2 / 5 := by
    have h4d2_le : (2 * d) ^ 2 ≤ r2₂ := by dsimp [r2₂]; linarith only [sq_nonneg a]
    have hw_le : (2 * d) ^ 2 / r2₂ ≤ 1 := (div_le_one hr2₂_pos).mpr h4d2_le
    have hw_nn : 0 ≤ (2 * d) ^ 2 / r2₂ := by positivity
    have htau_le : a / r2₂ ≤ 1 / 8 := by
      rw [div_le_iff₀ hr2₂_pos]
      dsimp [r2₂, a]; nlinarith only [sq_nonneg (d ^ 2)]
    have htau_nn : 0 ≤ a / r2₂ := by positivity
    have htau_ge : (1 / 9 : ℝ) ≤ a / r2₂ := by
      rw [le_div_iff₀ hr2₂_pos]
      dsimp [r2₂, a]; nlinarith only [hd2_ub, sq_nonneg d]
    have hdr_le : (2 * d) / r2₂ ≤ 1 / (2 * d) := by
      rw [div_le_div_iff₀ hr2₂_pos (by positivity)]
      dsimp [r2₂]; nlinarith only [sq_nonneg a, hd_pos]
    have hdr_lam_le : ((2 * d) / r2₂) * (5 + 2 * ((2 * d) ^ 2 / r2₂)) * lam ≤ 1 / 1000 := by
      have h1 : ((2 * d) / r2₂) * lam ≤ d ^ 2 / 2 := by
        have hmul := mul_le_mul_of_nonneg_right hdr_le hlam_pos.le
        have heq : (1 / (2 * d)) * lam = d ^ 2 / 2 := by dsimp [lam]; field_simp [hd_pos.ne']
        linarith only [hmul, heq]
      have h52 : 5 + 2 * ((2 * d) ^ 2 / r2₂) ≤ 10 := by linarith only [hw_le]
      have hdr_nn : 0 ≤ ((2 * d) / r2₂) * lam := by positivity
      have hm := mul_le_mul_of_nonneg_left h52 hdr_nn
      nlinarith only [h1, hm, hd2_ub, hdr_nn]
    have hhdr_lam_nn : 0 ≤ ((2 * d) / r2₂) * (5 + 2 * ((2 * d) ^ 2 / r2₂)) * lam := by positivity
    have hlead_ge : 1 / 9 ≤ (1 + (2 * d) ^ 2 / r2₂ + ((2 * d) ^ 2 / r2₂) ^ 2) * (a / r2₂) := by
      have h1w : 1 ≤ 1 + (2 * d) ^ 2 / r2₂ + ((2 * d) ^ 2 / r2₂) ^ 2 := by nlinarith only [hw_nn]
      nlinarith only [h1w, htau_ge]
    have hlead_le : (1 + (2 * d) ^ 2 / r2₂ + ((2 * d) ^ 2 / r2₂) ^ 2) * (a / r2₂) ≤ 3 / 8 := by
      have h1w : 1 + (2 * d) ^ 2 / r2₂ + ((2 * d) ^ 2 / r2₂) ^ 2 ≤ 3 := by
        nlinarith only [hw_nn, hw_le]
      nlinarith only [h1w, htau_nn, htau_le]
    dsimp [out1₂]
    exact ⟨by linarith only [hlead_ge, hdr_lam_le], by linarith only [hlead_le, hhdr_lam_nn]⟩
  have hclip_eq : ∀ {M : Matrix (Fin 2) (Fin 1) ℝ} {v : ℝ},
      M = Matrix.of (fun i _ ↦ if i = 0 then 0 else v) → 0 ≤ v → v ≤ 2 →
      clipOutMat 2 M = M := fun {M v} hM hv0 hv2 ↦ by
    ext i j
    obtain rfl : j = 0 := Fin.eq_zero j
    have hcol : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (fun r ↦ M r 0)‖ ≤ 2 := by
      refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hM]
      simp only [Matrix.of_apply]
      norm_num
      nlinarith only [hv0, hv2]
    rw [clipOutMat_apply, clipOut_def]
    change (if ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (fun r ↦ M r 0)‖ ≤ 2 then
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun r ↦ M r 0) else _).ofLp i = M i 0
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcol h]
    rfl
  have hclip₁ : clipOutMat 2 (admmAffineMap A 1 Φ₁ Y (admmIntermediateDecoder A 1 lam Φ₁ 2 Y)) =
      Matrix.of fun i _ ↦ if i = 0 then 0 else out1₁ :=
    (hclip_eq haff₁ (by linarith only [hout1₁_bounds.1]) hout1₁_bounds.2).trans haff₁
  have hclip₂ : clipOutMat 2 (admmAffineMap A 1 Φ₂ Y (admmIntermediateDecoder A 1 lam Φ₂ 2 Y)) =
      Matrix.of fun i _ ↦ if i = 0 then 0 else out1₂ :=
    (hclip_eq haff₂ hout1₂_bounds.1 (by linarith only [hout1₂_bounds.2])).trans haff₂
  have hrhs_gt : 1 / 2 <
      frobNorm (clipOutMat 2 (admmAffineMap A 1 Φ₁ Y (admmIntermediateDecoder A 1 lam Φ₁ 2 Y)) -
        clipOutMat 2 (admmAffineMap A 1 Φ₂ Y (admmIntermediateDecoder A 1 lam Φ₂ 2 Y))) := by
    rw [hclip₁, hclip₂]
    refine (sq_lt_sq₀ (by norm_num) (frobNorm_nonneg _)).mp ?_
    rw [frobNorm_sq, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Matrix.sub_apply, Matrix.of_apply]
    norm_num
    nlinarith only [hout1₁_bounds.1, hout1₂_bounds.2]
  exact ⟨A, Φ₁, Φ₂, Y, lam, by decide, by decide, hA_ne, hlam_pos,
    diagCounterPhi_isUnit hd_pos.ne',
    diagCounterPhi_opNorm_le hd_pos.le (by linarith only [hd_le_100]),
    diagCounterPhi_isUnit (by positivity),
    diagCounterPhi_opNorm_le (by positivity) (by linarith only [hd_le_100]),
    hassume1, hassume2, by linarith only [hlhs_le, hrhs_gt]⟩

end Papers.arxiv_2303_05582
