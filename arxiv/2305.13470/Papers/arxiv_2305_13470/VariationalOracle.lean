module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-François Coeurjolly, Ismaïla Ba, and
   Achmad Choiruddin, "Regularization techniques for inhomogeneous (spatial) point processes
   intensity and conditional intensity estimation", arXiv:2305.13470 (v1, 2023-05-22),
   https://arxiv.org/abs/2305.13470v1. Original paper copyright (c) 2023 Jean-François Coeurjolly,
   Ismaïla Ba, and Achmad Choiruddin, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2305_13470.PenalizedObjectives
public import Papers.arxiv_2305_13470.RegularizedCalculus
public import Papers.arxiv_2305_13470.SpatialPointProcesses

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Variational Sphere-Domination and KKT Proof Engine

Shared variational consistency and KKT sparsity theorems for penalized exponential-family
log-likelihood / log-pseudolikelihood objectives of the form
`Q(\beta) = \mu^{-1} (\langle \beta, S \rangle - \mathrm{intExp}(\nu, z, \beta)) - P_\tau(\beta)`.
Used by `MainTheorem.lean` to prove Theorem `\ref{thm}` (Appendix A)
simultaneously for `\rho` and `\lambda`.

## Main declarations

* `Papers.arxiv_2305_13470.consistency_event_linear_intExp`
* `Papers.arxiv_2305_13470.sparsity_event_linear_intExp`
* `Papers.arxiv_2305_13470.isBigOInProb_of_consistency_event`
* `Papers.arxiv_2305_13470.tendsto_prob_one_of_sparsity_event`

## Source correspondence

Formalizes the shared Appendix A (`\label{sec:proof}`, lines 465–603) sphere-domination and
KKT argument of `main.tex` (`arXiv:2305.13470v1`).

## Formalization Notes

Uses `cubicIntSup` and `crossIntSup` (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set
open scoped Topology InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2305_13470

open ProbabilityTheory

private lemma isFiniteMeasure_restrict_of_bdd {d : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWb : IsBounded W) :
    IsFiniteMeasure (volume.restrict W) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  by_cases hne : Nonempty (EuclideanSpace ℝ (Fin d))
  · obtain ⟨x₀⟩ := hne
    obtain ⟨r, hr⟩ := hWb.subset_closedBall x₀
    exact (measure_mono hr).trans_lt (isCompact_closedBall x₀ r).measure_lt_top
  · have : IsEmpty (EuclideanSpace ℝ (Fin d)) := not_nonempty_iff.mp hne
    rw [eq_empty_of_isEmpty W, measure_empty]
    exact ENNReal.zero_lt_top

private lemma measureReal_union_le_std {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A B : Set Ω) :
    P.real (A ∪ B) ≤ P.real A + P.real B := by
  rw [measureReal_def, measureReal_def, measureReal_def,
    ← ENNReal.toReal_add (measure_ne_top P A) (measure_ne_top P B)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top P A, measure_ne_top P B⟩) (measure_union_le A B)

private lemma one_sub_le_measureReal_of_compl {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {A : Set Ω} {ε : ℝ} (h : P.real Aᶜ ≤ ε) :
    1 - ε ≤ P.real A := by
  have huniv : (1 : ℝ) ≤ P.real A + P.real Aᶜ := by
    rw [← probReal_univ (μ := P), ← compl_union_self A]
    exact (measureReal_union_le_std P Aᶜ A).trans_eq (add_comm _ _)
  linarith

private lemma sphere_domination_linear_intExp {d p s : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWb : IsBounded W) (hWm : MeasurableSet W)
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable z) (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ W, ‖z u‖ ≤ B)
    (S β₀ : EuclideanSpace ℝ (Fin p)) {μ : ℝ} (hμ : 0 < μ) {τ : Fin p → ℝ}
    (hτ : ∀ j, 0 ≤ τ j) (hp : 0 < p) (hs : s ≤ p)
    (hzero : ∀ j : Fin p, j.1 < p - s → β₀ j = 0)
    {α L K : ℝ} (hα : 0 < α) (hK1 : 1 ≤ K) (hKL : 8 * L / α < K)
    (hscore : ‖S - ∫ u in W, Real.exp ⟪β₀, z u⟫_ℝ • z u‖ ≤ L * Real.sqrt (p * μ))
    (hquad : ∀ k : EuclideanSpace ℝ (Fin p),
      (3 * α / 4) * μ * ‖k‖ ^ 2 ≤ ∫ u in W, ⟪k, z u⟫_ℝ ^ 2 * expIntensity z β₀ u)
    (hcubic : (1 / 2) * μ⁻¹ * (K * Real.sqrt (p / μ)) ^ 3 *
      cubicIntSup W z β₀ (K * Real.sqrt (p / μ)) ≤ (α / 16) * (K * Real.sqrt (p / μ)) ^ 2)
    (hpen : maxActiveWeight p s τ * Real.sqrt (s * μ / p) ≤ α / 16) :
    ∀ k : EuclideanSpace ℝ (Fin p), ‖k‖ = K * Real.sqrt (p / μ) →
      (μ⁻¹ * (⟪β₀ + k, S⟫_ℝ - intExp (volume.restrict W) z (β₀ + k)) -
          weightedL1Penalty τ (β₀ + k)) <
        (μ⁻¹ * (⟪β₀, S⟫_ℝ - intExp (volume.restrict W) z β₀) - weightedL1Penalty τ β₀) := by
  have := isFiniteMeasure_restrict_of_bdd hWb
  obtain ⟨B, hB, hzB⟩ := hz_bdd
  let zW := W.indicator z
  have hzW_meas : Measurable zW := hz_meas.indicator hWm
  have hzW_bdd : ∃ B' : ℝ, 0 ≤ B' ∧ ∀ u, ‖zW u‖ ≤ B' :=
    ⟨B, hB, fun u ↦ by by_cases hu : u ∈ W <;> simp [zW, hu, hB, hzB]⟩
  have hintExp_eq (β : EuclideanSpace ℝ (Fin p)) :
      intExp (volume.restrict W) z β = intExp (volume.restrict W) zW β := by
    simp only [intExp_def]
    exact setIntegral_congr_fun hWm fun u hu ↦ by simp [zW, hu]
  have hint_exp_smul : Integrable (fun u ↦ Real.exp ⟪β₀, z u⟫_ℝ • z u) (volume.restrict W) := by
    have hm : AEStronglyMeasurable (fun u ↦ Real.exp ⟪β₀, z u⟫_ℝ • z u) (volume.restrict W) :=
      ((Real.continuous_exp.measurable.comp
        ((continuous_const.inner continuous_id).measurable.comp
          hz_meas)).aestronglyMeasurable).smul hz_meas.aestronglyMeasurable
    refine Integrable.of_bound hm (Real.exp (‖β₀‖ * B) * B) ?_
    filter_upwards [ae_restrict_mem hWm] with u hu
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (Real.exp_le_exp.mpr ((real_inner_le_norm β₀ (z u)).trans
      (mul_le_mul_of_nonneg_left (hzB u hu) (norm_nonneg β₀)))) (hzB u hu) (norm_nonneg _)
      (Real.exp_pos _).le
  intro k hk
  let δ := K * Real.sqrt ((p : ℝ) / μ)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hδ_pos : 0 < δ := mul_pos (by linarith) (Real.sqrt_pos.mpr (div_pos hp_pos hμ))
  have hk_norm : ‖k‖ = δ := hk
  obtain ⟨θ, hθ_mem, htaylor⟩ :=
    abs_intExp_taylor_two_sub_le (volume.restrict W) hzW_meas hzW_bdd β₀ k
  have h1_eq : (∫ u in W, ⟪k, zW u⟫_ℝ * Real.exp ⟪β₀, zW u⟫_ℝ) =
      ⟪k, ∫ u in W, Real.exp ⟪β₀, z u⟫_ℝ • z u⟫_ℝ := by
    have h1 : (∫ u in W, ⟪k, zW u⟫_ℝ * Real.exp ⟪β₀, zW u⟫_ℝ) =
        ∫ u in W, ⟪k, Real.exp ⟪β₀, z u⟫_ℝ • z u⟫_ℝ := by
      refine setIntegral_congr_fun hWm fun u hu ↦ ?_
      simp [zW, hu, real_inner_smul_right, mul_comm]
    rw [h1, show ⟪k, ∫ u in W, Real.exp ⟪β₀, z u⟫_ℝ • z u⟫_ℝ =
      innerSL ℝ k (∫ u in W, Real.exp ⟪β₀, z u⟫_ℝ • z u) from rfl,
      ← (innerSL ℝ k).integral_comp_comm hint_exp_smul]
    rfl
  have h2_eq : (∫ u in W, ⟪k, zW u⟫_ℝ ^ 2 * Real.exp ⟪β₀, zW u⟫_ℝ) =
      ∫ u in W, ⟪k, z u⟫_ℝ ^ 2 * expIntensity z β₀ u :=
    setIntegral_congr_fun hWm fun u hu ↦ by simp [zW, hu, expIntensity_apply]
  have h3_eq : (∫ u in W, ‖zW u‖ ^ 3 * Real.exp ⟪β₀ + θ • k, zW u⟫_ℝ) =
      ∫ u in W, ‖z u‖ ^ 3 * expIntensity z (β₀ + θ • k) u :=
    setIntegral_congr_fun hWm fun u hu ↦ by simp [zW, hu, expIntensity_apply]
  have hball : β₀ + θ • k ∈ Metric.closedBall β₀ δ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hθ_mem.1, hk_norm]
    exact mul_le_of_le_one_left hδ_pos.le hθ_mem.2
  have hcub_le : (∫ u in W, ‖z u‖ ^ 3 * expIntensity z (β₀ + θ • k) u) ≤
      cubicIntSup W z β₀ δ := le_cubicIntSup hWb hWm ⟨B, hB, hzB⟩ hball
  rw [h1_eq, h2_eq, h3_eq, ← hintExp_eq (β₀ + k), ← hintExp_eq β₀] at htaylor
  have hrem_upper : -(intExp (volume.restrict W) z (β₀ + k) - intExp (volume.restrict W) z β₀ -
        ⟪k, ∫ u in W, Real.exp ⟪β₀, z u⟫_ℝ • z u⟫_ℝ) ≤
      (-(1 / 2) * ∫ u in W, ⟪k, z u⟫_ℝ ^ 2 * expIntensity z β₀ u) +
        (1 / 2) * ‖k‖ ^ 3 * cubicIntSup W z β₀ δ := by
    have hneg := neg_le_abs (intExp (volume.restrict W) z (β₀ + k) -
      intExp (volume.restrict W) z β₀ - ⟪k, ∫ u in W, Real.exp ⟪β₀, z u⟫_ℝ • z u⟫_ℝ -
      (1 / 2) * ∫ u in W, ⟪k, z u⟫_ℝ ^ 2 * expIntensity z β₀ u)
    have hmul : (1 / 2) * ‖k‖ ^ 3 * ∫ u in W, ‖z u‖ ^ 3 * expIntensity z (β₀ + θ • k) u ≤
        (1 / 2) * ‖k‖ ^ 3 * cubicIntSup W z β₀ δ :=
      mul_le_mul_of_nonneg_left hcub_le (by positivity)
    have h1 := hneg.trans (htaylor.trans hmul)
    linarith
  have hlik_diff : (⟪β₀ + k, S⟫_ℝ - intExp (volume.restrict W) z (β₀ + k)) -
        (⟪β₀, S⟫_ℝ - intExp (volume.restrict W) z β₀) =
      ⟪k, S - ∫ u in W, Real.exp ⟪β₀, z u⟫_ℝ • z u⟫_ℝ -
        (intExp (volume.restrict W) z (β₀ + k) - intExp (volume.restrict W) z β₀ -
          ⟪k, ∫ u in W, Real.exp ⟪β₀, z u⟫_ℝ • z u⟫_ℝ) := by
    rw [inner_add_left, inner_sub_right]
    ring
  have hscore_term : μ⁻¹ * ⟪k, S - ∫ u in W, Real.exp ⟪β₀, z u⟫_ℝ • z u⟫_ℝ <
      (α / 8) * δ ^ 2 := by
    have hinner := (real_inner_le_norm k _).trans
      (mul_le_mul_of_nonneg_left hscore (norm_nonneg k))
    have hsqrt_prod : δ * Real.sqrt ((p : ℝ) * μ) = K * (p : ℝ) := by
      dsimp only [δ]
      rw [Real.sqrt_div (Nat.cast_nonneg p), Real.sqrt_mul (Nat.cast_nonneg p)]
      have hsμ : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
      field_simp [hsμ]
      rw [Real.sq_sqrt (Nat.cast_nonneg p)]
    have hμ_inv_prod : μ⁻¹ * (δ * (L * Real.sqrt ((p : ℝ) * μ))) = K * L * ((p : ℝ) / μ) := by
      calc
        μ⁻¹ * (δ * (L * Real.sqrt ((p : ℝ) * μ)))
            = μ⁻¹ * L * (δ * Real.sqrt ((p : ℝ) * μ)) := by ring
        _ = μ⁻¹ * L * (K * (p : ℝ)) := by rw [hsqrt_prod]
        _ = K * L * ((p : ℝ) / μ) := by ring
    have hKL_strict : K * L < (α / 8) * K ^ 2 := by
      have h1 : 8 * L < α * K := (div_lt_iff₀' hα).mp hKL
      have hKpos : 0 < K := by linarith
      nlinarith
    have hδ_sq : δ ^ 2 = K ^ 2 * ((p : ℝ) / μ) := by
      dsimp only [δ]
      rw [mul_pow, Real.sq_sqrt (div_pos hp_pos hμ).le]
    calc
      μ⁻¹ * ⟪k, S - ∫ u in W, Real.exp ⟪β₀, z u⟫_ℝ • z u⟫_ℝ
          ≤ μ⁻¹ * (‖k‖ * (L * Real.sqrt (p * μ))) :=
            mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr hμ.le)
      _ = K * L * ((p : ℝ) / μ) := by rw [hk_norm, hμ_inv_prod]
      _ < ((α / 8) * K ^ 2) * ((p : ℝ) / μ) :=
          mul_lt_mul_of_pos_right hKL_strict (div_pos hp_pos hμ)
      _ = (α / 8) * δ ^ 2 := by rw [hδ_sq]; ring
  have hquad_term : μ⁻¹ * (-(1 / 2) * ∫ u in W, ⟪k, z u⟫_ℝ ^ 2 * expIntensity z β₀ u) ≤
      -(3 * α / 8) * δ ^ 2 := by
    have hq := hquad k
    rw [hk_norm] at hq
    have h1 : μ⁻¹ * ((3 * α / 4) * μ * δ ^ 2) ≤
        μ⁻¹ * ∫ u in W, ⟪k, z u⟫_ℝ ^ 2 * expIntensity z β₀ u :=
      mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr hμ.le)
    have h2 : (3 * α / 4) * δ ^ 2 ≤ μ⁻¹ * ∫ u in W, ⟪k, z u⟫_ℝ ^ 2 * expIntensity z β₀ u := by
      have heq : μ⁻¹ * ((3 * α / 4) * μ * δ ^ 2) = (3 * α / 4) * δ ^ 2 := by
        field_simp [hμ.ne']
      linarith
    linarith
  have hcub_term : μ⁻¹ * ((1 / 2) * ‖k‖ ^ 3 * cubicIntSup W z β₀ δ) ≤ (α / 16) * δ ^ 2 := by
    calc
      μ⁻¹ * ((1 / 2) * ‖k‖ ^ 3 * cubicIntSup W z β₀ δ)
          = (1 / 2) * μ⁻¹ * (K * Real.sqrt (p / μ)) ^ 3 *
              cubicIntSup W z β₀ (K * Real.sqrt (p / μ)) := by rw [hk_norm]; ring
      _ ≤ (α / 16) * (K * Real.sqrt (p / μ)) ^ 2 := hcubic
      _ = (α / 16) * δ ^ 2 := rfl
  have hpen_term : weightedL1Penalty τ β₀ - weightedL1Penalty τ (β₀ + k) ≤ (α / 16) * δ ^ 2 := by
    have hsub := weightedL1Penalty_sub_le hτ (maxActiveWeight_nonneg hτ) hs hzero
      (fun j hj ↦ le_maxActiveWeight τ hj) (k := k)
    have hsqrt_eq : Real.sqrt (s : ℝ) * δ = K * Real.sqrt ((s : ℝ) * μ / p) * ((p : ℝ) / μ) := by
      dsimp only [δ]
      rw [Real.sqrt_div (mul_nonneg (Nat.cast_nonneg s) hμ.le),
        Real.sqrt_mul (Nat.cast_nonneg s), Real.sqrt_div (Nat.cast_nonneg p)]
      have hsp : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
      have hsμ : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
      field_simp [hsp, hsμ]
      rw [Real.sq_sqrt (Nat.cast_nonneg p), Real.sq_sqrt hμ.le]
      ring
    have hδ_sq : δ ^ 2 = K ^ 2 * ((p : ℝ) / μ) := by
      dsimp only [δ]
      rw [mul_pow, Real.sq_sqrt (div_pos hp_pos hμ).le]
    calc
      weightedL1Penalty τ β₀ - weightedL1Penalty τ (β₀ + k)
          ≤ maxActiveWeight p s τ * Real.sqrt (s : ℝ) * ‖k‖ := hsub
      _ = maxActiveWeight p s τ * (Real.sqrt (s : ℝ) * δ) := by rw [hk_norm]; ring
      _ = K * (maxActiveWeight p s τ * Real.sqrt ((s : ℝ) * μ / p)) * ((p : ℝ) / μ) := by
          rw [hsqrt_eq]; ring
      _ ≤ K * (α / 16) * ((p : ℝ) / μ) := by gcongr
      _ ≤ K ^ 2 * (α / 16) * ((p : ℝ) / μ) := by
          have hK_le : K ≤ K ^ 2 := by nlinarith
          gcongr
      _ = (α / 16) * δ ^ 2 := by rw [hδ_sq]; ring
  have hrem_mul :
      μ⁻¹ * (-(intExp (volume.restrict W) z (β₀ + k) - intExp (volume.restrict W) z β₀ -
          ⟪k, ∫ u in W, Real.exp ⟪β₀, z u⟫_ℝ • z u⟫_ℝ)) ≤
        μ⁻¹ * (-(1 / 2) * ∫ u in W, ⟪k, z u⟫_ℝ ^ 2 * expIntensity z β₀ u) +
          μ⁻¹ * ((1 / 2) * ‖k‖ ^ 3 * cubicIntSup W z β₀ δ) := by
    have h := mul_le_mul_of_nonneg_left hrem_upper (inv_nonneg.mpr hμ.le)
    rw [mul_add] at h
    exact h
  have hQ_diff : (μ⁻¹ * (⟪β₀ + k, S⟫_ℝ - intExp (volume.restrict W) z (β₀ + k)) -
        weightedL1Penalty τ (β₀ + k)) -
      (μ⁻¹ * (⟪β₀, S⟫_ℝ - intExp (volume.restrict W) z β₀) - weightedL1Penalty τ β₀) < 0 := by
    have hmain : (μ⁻¹ * (⟪β₀ + k, S⟫_ℝ - intExp (volume.restrict W) z (β₀ + k)) -
          weightedL1Penalty τ (β₀ + k)) -
        (μ⁻¹ * (⟪β₀, S⟫_ℝ - intExp (volume.restrict W) z β₀) - weightedL1Penalty τ β₀) =
        μ⁻¹ * ⟪k, S - ∫ u in W, Real.exp ⟪β₀, z u⟫_ℝ • z u⟫_ℝ +
          μ⁻¹ * (-(intExp (volume.restrict W) z (β₀ + k) - intExp (volume.restrict W) z β₀ -
            ⟪k, ∫ u in W, Real.exp ⟪β₀, z u⟫_ℝ • z u⟫_ℝ)) +
          (weightedL1Penalty τ β₀ - weightedL1Penalty τ (β₀ + k)) := by
      have hfactor : (μ⁻¹ * (⟪β₀ + k, S⟫_ℝ - intExp (volume.restrict W) z (β₀ + k)) -
            weightedL1Penalty τ (β₀ + k)) -
          (μ⁻¹ * (⟪β₀, S⟫_ℝ - intExp (volume.restrict W) z β₀) - weightedL1Penalty τ β₀) =
          μ⁻¹ * ((⟪β₀ + k, S⟫_ℝ - intExp (volume.restrict W) z (β₀ + k)) -
            (⟪β₀, S⟫_ℝ - intExp (volume.restrict W) z β₀)) +
          (weightedL1Penalty τ β₀ - weightedL1Penalty τ (β₀ + k)) := by ring
      rw [hfactor, hlik_diff]
      ring
    have hneg_sum : (α / 8) * δ ^ 2 + (-(3 * α / 8) * δ ^ 2 + (α / 16) * δ ^ 2) +
        (α / 16) * δ ^ 2 < 0 := by
      nlinarith [sq_pos_of_pos hδ_pos]
    linarith
  linarith

private lemma cubic_taylor_scale_le {p : ℕ} {μ K C α δ : ℝ} (hp : 0 < p) (hμ : 0 < μ)
    (hK : 0 ≤ K) (hδ : δ = K * Real.sqrt ((p : ℝ) / μ))
    (hcub : (1 / 2 : ℝ) * K * C * Real.sqrt ((p : ℝ) ^ 4 / μ) ≤ α / 16)
    {supVal : ℝ} (hsup : supVal ≤ C * (p : ℝ) * Real.sqrt p * μ) :
    (1 / 2 : ℝ) * μ⁻¹ * δ ^ 3 * supVal ≤ (α / 16) * δ ^ 2 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have halg : (1 / 2 : ℝ) * μ⁻¹ * δ ^ 3 * (C * (p : ℝ) * Real.sqrt p * μ) =
      ((1 / 2 : ℝ) * K * C * Real.sqrt ((p : ℝ) ^ 4 / μ)) * δ ^ 2 := by
    rw [hδ, Real.sqrt_div (Nat.cast_nonneg p), Real.sqrt_div (pow_nonneg (Nat.cast_nonneg p) 4)]
    have hsqrt4 : Real.sqrt ((p : ℝ) ^ 4) = (p : ℝ) ^ 2 := by
      rw [show (p : ℝ) ^ 4 = ((p : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
    rw [hsqrt4]
    have hsp : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
    have hsμ : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
    field_simp [hμ.ne', hsp, hsμ]
    rw [Real.sq_sqrt (Nat.cast_nonneg p)]
    ring
  have hcub_nonneg : 0 ≤ (1 / 2 : ℝ) * μ⁻¹ * δ ^ 3 := by
    rw [hδ]
    exact mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr hμ.le))
      (pow_nonneg (mul_nonneg hK (Real.sqrt_nonneg _)) 3)
  calc
    (1 / 2 : ℝ) * μ⁻¹ * δ ^ 3 * supVal
        ≤ (1 / 2 : ℝ) * μ⁻¹ * δ ^ 3 * (C * (p : ℝ) * Real.sqrt p * μ) :=
          mul_le_mul_of_nonneg_left hsup hcub_nonneg
    _ = ((1 / 2 : ℝ) * K * C * Real.sqrt ((p : ℝ) ^ 4 / μ)) * δ ^ 2 := halg
    _ ≤ (α / 16) * δ ^ 2 := mul_le_mul_of_nonneg_right hcub (sq_nonneg δ)

private lemma score_coord_abs_le_of_intExp_diff {d p s : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWb : IsBounded W) (hWm : MeasurableSet W)
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable z) (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ W, ‖z u‖ ≤ B)
    (S β₀ β_hat : EuclideanSpace ℝ (Fin p)) {r C L μ : ℝ} (hβ_hat : β_hat ∈ Metric.closedBall β₀ r)
    (hscore : ‖S - ∫ u in W, Real.exp ⟪β₀, z u⟫_ℝ • z u‖ ≤ L * Real.sqrt (p * μ))
    (hcross : crossIntSup W z β₀ r s ≤ C * Real.sqrt p * μ)
    (hμ : 0 < μ) (hp : 0 < p) {j : Fin p} (hj : j.1 < p - s) :
    |(S - ∫ u in W, Real.exp ⟪β_hat, z u⟫_ℝ • z u) j| ≤
      (L + (r / Real.sqrt (p / μ)) * C) * p * Real.sqrt μ := by
  have := isFiniteMeasure_restrict_of_bdd hWb
  obtain ⟨B, hB, hzB⟩ := hz_bdd
  let zW := W.indicator z
  have hzW_meas : Measurable zW := hz_meas.indicator hWm
  have hzW_bdd : ∃ B' : ℝ, 0 ≤ B' ∧ ∀ u, ‖zW u‖ ≤ B' :=
    ⟨B, hB, fun u ↦ by by_cases hu : u ∈ W <;> simp [zW, hu, hB, hzB]⟩
  have hcoord_eq (β : EuclideanSpace ℝ (Fin p)) :
      (S - ∫ u in W, Real.exp ⟪β, z u⟫_ℝ • z u) j =
        S j - ∫ u in W, z u j * Real.exp ⟪β, z u⟫_ℝ := by
    have hm : AEStronglyMeasurable (fun u ↦ Real.exp ⟪β, z u⟫_ℝ • z u) (volume.restrict W) :=
      ((Real.continuous_exp.measurable.comp
        ((continuous_const.inner continuous_id).measurable.comp
          hz_meas)).aestronglyMeasurable).smul hz_meas.aestronglyMeasurable
    have hint : Integrable (fun u ↦ Real.exp ⟪β, z u⟫_ℝ • z u) (volume.restrict W) := by
      refine Integrable.of_bound hm (Real.exp (‖β‖ * B) * B) ?_
      filter_upwards [ae_restrict_mem hWm] with u hu
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul (Real.exp_le_exp.mpr ((real_inner_le_norm β (z u)).trans
        (mul_le_mul_of_nonneg_left (hzB u hu) (norm_nonneg β)))) (hzB u hu) (norm_nonneg _)
        (Real.exp_pos _).le
    let pj : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ := PiLp.proj 2 (fun _ ↦ ℝ) j
    have hpj := pj.integral_comp_comm hint
    simp only [pj, PiLp.proj_apply, PiLp.sub_apply] at hpj ⊢
    rw [← hpj]
    congr 1
    refine setIntegral_congr_fun hWm fun u _ ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul, mul_comm]
  have hscore_j : |(S - ∫ u in W, Real.exp ⟪β₀, z u⟫_ℝ • z u) j| ≤ L * Real.sqrt (p * μ) := by
    have hj_norm : |(S - ∫ u in W, Real.exp ⟪β₀, z u⟫_ℝ • z u) j| ≤
        ‖S - ∫ u in W, Real.exp ⟪β₀, z u⟫_ℝ • z u‖ := by
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (S - ∫ u in W, Real.exp ⟪β₀, z u⟫_ℝ • z u) j
    exact hj_norm.trans hscore
  obtain ⟨θ, hθ_mem, hmvt⟩ :=
    abs_intExp_coord_diff_le (volume.restrict W) hzW_meas hzW_bdd β₀ β_hat j
  have hdiff_eq : (∫ u in W, zW u j * Real.exp ⟪β_hat, zW u⟫_ℝ) -
        (∫ u in W, zW u j * Real.exp ⟪β₀, zW u⟫_ℝ) =
      (∫ u in W, z u j * Real.exp ⟪β_hat, z u⟫_ℝ) -
        (∫ u in W, z u j * Real.exp ⟪β₀, z u⟫_ℝ) := by
    congr 1 <;> refine setIntegral_congr_fun hWm fun u hu ↦ by simp [zW, hu]
  have hrhs_eq : (∫ u in W, |zW u j| * ‖zW u‖ * Real.exp ⟪β₀ + θ • (β_hat - β₀), zW u⟫_ℝ) =
      ∫ u in W, |z u j| * ‖z u‖ * expIntensity z (β₀ + θ • (β_hat - β₀)) u :=
    setIntegral_congr_fun hWm fun u hu ↦ by simp [zW, hu, expIntensity_apply]
  have hdist : ‖β_hat - β₀‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hβ_hat
  have hr_nonneg : 0 ≤ r := (norm_nonneg (β_hat - β₀)).trans hdist
  have hball_θ : β₀ + θ • (β_hat - β₀) ∈ Metric.closedBall β₀ r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hθ_mem.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hθ_mem.2).trans hdist
  have hcross_le := le_crossIntSup hWb hWm ⟨B, hB, hzB⟩ hball_θ hj
  have hdiff_bound :
      |(S - ∫ u in W, Real.exp ⟪β_hat, z u⟫_ℝ • z u) j -
          (S - ∫ u in W, Real.exp ⟪β₀, z u⟫_ℝ • z u) j| ≤
        r * (C * Real.sqrt p * μ) := by
    have heq_sub :
        (S - ∫ u in W, Real.exp ⟪β_hat, z u⟫_ℝ • z u) j -
            (S - ∫ u in W, Real.exp ⟪β₀, z u⟫_ℝ • z u) j =
          -((∫ u in W, z u j * Real.exp ⟪β_hat, z u⟫_ℝ) -
            (∫ u in W, z u j * Real.exp ⟪β₀, z u⟫_ℝ)) := by
      rw [hcoord_eq β_hat, hcoord_eq β₀]
      ring
    rw [heq_sub, abs_neg, ← hdiff_eq]
    rw [hrhs_eq] at hmvt
    have hnonneg_int : 0 ≤ ∫ u in W, |z u j| * ‖z u‖ *
        expIntensity z (β₀ + θ • (β_hat - β₀)) u :=
      integral_nonneg fun u ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))
        (expIntensity_nonneg _ _ _)
    calc
      |(∫ u in W, zW u j * Real.exp ⟪β_hat, zW u⟫_ℝ) -
          (∫ u in W, zW u j * Real.exp ⟪β₀, zW u⟫_ℝ)|
          ≤ ‖β_hat - β₀‖ * ∫ u in W, |z u j| * ‖z u‖ *
              expIntensity z (β₀ + θ • (β_hat - β₀)) u := hmvt
      _ ≤ r * crossIntSup W z β₀ r s := mul_le_mul hdist hcross_le hnonneg_int hr_nonneg
      _ ≤ r * (C * Real.sqrt p * μ) := mul_le_mul_of_nonneg_left hcross hr_nonneg
  have htri : |(S - ∫ u in W, Real.exp ⟪β_hat, z u⟫_ℝ • z u) j| ≤
      L * Real.sqrt (p * μ) + r * (C * Real.sqrt p * μ) := by
    have h1 := abs_add_le
      ((S - ∫ u in W, Real.exp ⟪β_hat, z u⟫_ℝ • z u) j -
        (S - ∫ u in W, Real.exp ⟪β₀, z u⟫_ℝ • z u) j)
      ((S - ∫ u in W, Real.exp ⟪β₀, z u⟫_ℝ • z u) j)
    rw [sub_add_cancel] at h1
    linarith
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hp_ge1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hsqrt_le : Real.sqrt (p * μ) ≤ (p : ℝ) * Real.sqrt μ := by
    rw [Real.sqrt_mul (Nat.cast_nonneg p)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg p, by nlinarith⟩)
      (Real.sqrt_nonneg μ)
  have hL_nonneg : 0 ≤ L := by
    have : 0 ≤ L * Real.sqrt (p * μ) := (abs_nonneg _).trans hscore_j
    exact nonneg_of_mul_nonneg_left this (Real.sqrt_pos.mpr (mul_pos hp_pos hμ))
  have hprod_eq : r * (C * Real.sqrt p * μ) =
      (r / Real.sqrt (p / μ)) * C * p * Real.sqrt μ := by
    have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
    have hsμ : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
    rw [Real.sqrt_div (Nat.cast_nonneg p)]
    field_simp [hsp, hsμ]
    rw [Real.sq_sqrt (Nat.cast_nonneg p), Real.sq_sqrt hμ.le]
    ring
  calc
    |(S - ∫ u in W, Real.exp ⟪β_hat, z u⟫_ℝ • z u) j|
        ≤ L * Real.sqrt (p * μ) + r * (C * Real.sqrt p * μ) := htri
    _ ≤ L * (p * Real.sqrt μ) + r * (C * Real.sqrt p * μ) := by gcongr
    _ = (L + (r / Real.sqrt (p / μ)) * C) * p * Real.sqrt μ := by rw [hprod_eq]; ring

private lemma kkt_inactive_coord_threshold {p s : ℕ} {μ M τj : ℝ} (hμ : 0 < μ) (hM : 0 < M)
    (hj : ∃ j : Fin p, j.1 < p - s) (hnot : ¬(s < p ∧ Real.sqrt ((p : ℝ) ^ 2 / μ) ≥ M⁻¹ * τj)) :
    M * (p : ℝ) * Real.sqrt μ < μ * τj := by
  have hsp : s < p := by
    obtain ⟨j, hj'⟩ := hj
    omega
  have hgt : Real.sqrt ((p : ℝ) ^ 2 / μ) < M⁻¹ * τj := by
    by_contra hle
    exact hnot ⟨hsp, not_lt.mp hle⟩
  have hτ_gt : M * Real.sqrt ((p : ℝ) ^ 2 / μ) < τj := by
    have := mul_lt_mul_of_pos_left hgt hM
    rwa [mul_inv_cancel_left₀ hM.ne'] at this
  have halg : M * (p : ℝ) * Real.sqrt μ = μ * (M * Real.sqrt ((p : ℝ) ^ 2 / μ)) := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
    have hsμ : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
    field_simp [hμ.ne', hsμ]
    rw [Real.sq_sqrt hμ.le]
  rw [halg]
  exact mul_lt_mul_of_pos_left hτ_gt hμ

/-- Shared global-maximizer existence and rate theorem (complement-tail form) for any objective
`Q(\beta) = \mu^{-1} (\langle \beta, S \rangle - \mathrm{intExp}(\nu, z, \beta)) - P_\tau(\beta)`.
-/
theorem consistency_event_compl_linear_intExp
    {d : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {W : ℕ → Set (EuclideanSpace ℝ (Fin d))} {p s : ℕ → ℕ}
    {z_eff : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (p n))}
    {S : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin (p n))}
    {Q : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin (p n)) → ℝ}
    {β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin (p n))}
    {μ : ℕ → ℝ} {τ : (n : ℕ) → Ω n → Fin (p n) → ℝ}
    (hWb : ∀ᶠ n in atTop, IsBounded (W n))
    (hWm : ∀ᶠ n in atTop, MeasurableSet (W n))
    (hz_meas : ∀ᶠ n in atTop, ∀ ω, Measurable (z_eff n ω))
    (hz_bdd : ∀ᶠ n in atTop, ∀ ω, ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ W n, ‖z_eff n ω u‖ ≤ B)
    (hs_le : ∀ᶠ n in atTop, s n ≤ p n)
    (hzero : ∀ᶠ n in atTop, ∀ j : Fin (p n), j.1 < p n - s n → β₀ n j = 0)
    (hτ_nonneg : ∀ᶠ n in atTop, ∀ ω j, 0 ≤ τ n ω j)
    (hQ_eq : ∀ᶠ n in atTop, ∀ ω x, Q n ω x =
      (μ n)⁻¹ * (⟪x, S n ω⟫_ℝ - intExp (volume.restrict (W n)) (z_eff n ω) x) -
        weightedL1Penalty (τ n ω) x)
    (hQ_cont : ∀ᶠ n in atTop, ∀ ω, Continuous (Q n ω))
    (hQ_conc : ∀ᶠ n in atTop, ∀ ω, ConcaveOn ℝ univ (Q n ω))
    (hμ : Tendsto μ atTop atTop)
    (hscore : IsBigOInProb P
      (fun n ω ↦ S n ω - ∫ u in W n, Real.exp ⟪β₀ n, z_eff n ω u⟫_ℝ • z_eff n ω u)
      (fun n ↦ Real.sqrt (p n * μ n)))
    (hquad : ∃ α : ℝ, 0 < α ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (P n).real {ω | ¬ ∀ v : EuclideanSpace ℝ (Fin (p n)),
        (3 * α / 4) * μ n * ‖v‖ ^ 2 ≤
          ∫ u in W n, ⟪v, z_eff n ω u⟫_ℝ ^ 2 * expIntensity (z_eff n ω) (β₀ n) u} ≤ ε)
    (hC5 : Tendsto (fun n ↦ (p n : ℝ) ^ 4 / μ n) atTop (𝓝 0))
    (hC6_cubic : ∀ K : ℝ, 0 < K → IsBigOInProb P
      (fun n ω ↦ cubicIntSup (W n) (z_eff n ω) (β₀ n) (K * Real.sqrt (p n / μ n)))
      (fun n ↦ (p n : ℝ) * Real.sqrt (p n) * μ n))
    (hC7_1 : IsLittleOInProb P
      (fun n ω ↦ maxActiveWeight (p n) (s n) (τ n ω) * Real.sqrt (s n * μ n / p n))
      (fun _ ↦ 1)) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      (P n).real {ω | ¬ ((∃ β_hat : EuclideanSpace ℝ (Fin (p n)), IsMaxOn (Q n ω) univ β_hat) ∧
        ∀ β_hat : EuclideanSpace ℝ (Fin (p n)), IsMaxOn (Q n ω) univ β_hat →
          ‖β_hat - β₀ n‖ ≤ K * Real.sqrt ((p n : ℝ) / μ n))} ≤ ε := by
  intro ε hε
  obtain ⟨α, hα, hquad_ev⟩ := hquad
  obtain ⟨L, hL, hC3_ev⟩ := (isBigOInProb_iff.mp hscore) (ε / 4) (by positivity)
  let K : ℝ := max 1 (8 * L / α + 1)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := by linarith
  have hKL : 8 * L / α < K := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  obtain ⟨C, hC, hC6_ev⟩ := (isBigOInProb_iff.mp (hC6_cubic K hK_pos)) (ε / 4) (by positivity)
  have hμ_pos : ∀ᶠ n in atTop, 0 < μ n := hμ.eventually_gt_atTop 0
  have hquad_ev4 := hquad_ev (ε / 4) (by positivity)
  have hC7_ev : ∀ᶠ n in atTop,
      (P n).real {ω | (α / 16) * (1 : ℝ) ≤
        ‖maxActiveWeight (p n) (s n) (τ n ω) * Real.sqrt (s n * μ n / p n)‖} ≤ ε / 4 :=
    ((isLittleOInProb_iff.mp hC7_1) (α / 16) (by positivity)).eventually
      (Iic_mem_nhds (by positivity))
  have hC5_small : ∀ᶠ n in atTop,
      (1 / 2 : ℝ) * K * C * Real.sqrt ((p n : ℝ) ^ 4 / μ n) ≤ α / 16 := by
    have hsqrt_tend : Tendsto (fun n ↦ Real.sqrt ((p n : ℝ) ^ 4 / μ n)) atTop (𝓝 0) := by
      have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hC5
      rw [Real.sqrt_zero] at ht
      exact ht
    have hmul_tend : Tendsto (fun n ↦ (1 / 2 : ℝ) * K * C * Real.sqrt ((p n : ℝ) ^ 4 / μ n))
        atTop (𝓝 0) := by
      simpa using hsqrt_tend.const_mul ((1 / 2 : ℝ) * K * C)
    exact hmul_tend.eventually (Iic_mem_nhds (by positivity))
  refine ⟨K, hK_pos, ?_⟩
  filter_upwards [hWb, hWm, hz_meas, hz_bdd, hs_le, hzero, hτ_nonneg, hQ_eq, hQ_cont, hQ_conc,
    hμ_pos, hC3_ev, hquad_ev4, hC6_ev, hC7_ev, hC5_small] with
    n hWbn hWmn hz_mn hz_bn hsn hzn hτn hQeqn hQcontn hQconcn hμn hC3n hqn hC6n hC7n hC5n
  let B1 : Set (Ω n) :=
    {ω | L * Real.sqrt (p n * μ n) <
      ‖S n ω - ∫ u in W n, Real.exp ⟪β₀ n, z_eff n ω u⟫_ℝ • z_eff n ω u‖}
  let A2 : Set (Ω n) := {ω | ∀ v : EuclideanSpace ℝ (Fin (p n)),
    (3 * α / 4) * μ n * ‖v‖ ^ 2 ≤
      ∫ u in W n, ⟪v, z_eff n ω u⟫_ℝ ^ 2 * expIntensity (z_eff n ω) (β₀ n) u}
  let B3 : Set (Ω n) :=
    {ω | C * ((p n : ℝ) * Real.sqrt (p n) * μ n) <
      ‖cubicIntSup (W n) (z_eff n ω) (β₀ n) (K * Real.sqrt (p n / μ n))‖}
  let B4 : Set (Ω n) :=
    {ω | (α / 16) * (1 : ℝ) ≤
      ‖maxActiveWeight (p n) (s n) (τ n ω) * Real.sqrt (s n * μ n / p n)‖}
  let E_good : Set (Ω n) := B1ᶜ ∩ A2 ∩ B3ᶜ ∩ B4ᶜ
  have hE_good_sub : E_good ⊆ {ω |
      (∃ β_hat : EuclideanSpace ℝ (Fin (p n)), IsMaxOn (Q n ω) univ β_hat) ∧
      ∀ β_hat : EuclideanSpace ℝ (Fin (p n)), IsMaxOn (Q n ω) univ β_hat →
        ‖β_hat - β₀ n‖ ≤ K * Real.sqrt ((p n : ℝ) / μ n)} := by
    rintro ω ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    by_cases hp0 : p n = 0
    · have hzero_vec : ∀ x : EuclideanSpace ℝ (Fin (p n)), x = 0 :=
        fun x ↦ by ext i; exact absurd i.2 (by omega)
      refine ⟨⟨0, fun β _ ↦ ?_⟩, fun β_hat _ ↦ ?_⟩
      · rw [hzero_vec β]; exact le_rfl
      · rw [hzero_vec β_hat, hzero_vec (β₀ n), sub_self, norm_zero]
        positivity
    · have hp_pos : 0 < p n := Nat.pos_of_ne_zero hp0
      have hp_real_pos : (0 : ℝ) < p n := Nat.cast_pos.mpr hp_pos
      let δ : ℝ := K * Real.sqrt ((p n : ℝ) / μ n)
      have hδ_pos : 0 < δ := mul_pos hK_pos (Real.sqrt_pos.mpr (div_pos hp_real_pos hμn))
      have hscore_ω : ‖S n ω - ∫ u in W n, Real.exp ⟪β₀ n, z_eff n ω u⟫_ℝ • z_eff n ω u‖ ≤
          L * Real.sqrt (p n * μ n) := by
        simpa only [B1, mem_compl_iff, mem_ofPred_eq, not_lt] using h1
      have hcub_ω : cubicIntSup (W n) (z_eff n ω) (β₀ n) δ ≤
          C * (p n : ℝ) * Real.sqrt (p n) * μ n := by
        have hnot : ‖cubicIntSup (W n) (z_eff n ω) (β₀ n) δ‖ ≤
            C * ((p n : ℝ) * Real.sqrt (p n) * μ n) := by
          simpa only [B3, mem_compl_iff, mem_ofPred_eq, not_lt] using h3
        have hle := (le_abs_self _).trans hnot
        linarith
      have hpen_ω : maxActiveWeight (p n) (s n) (τ n ω) * Real.sqrt (s n * μ n / p n) ≤
          α / 16 := by
        have hnot : ‖maxActiveWeight (p n) (s n) (τ n ω) * Real.sqrt (s n * μ n / p n)‖ <
            (α / 16) * 1 := by
          simpa only [B4, mem_compl_iff, mem_ofPred_eq, not_le] using h4
        rw [Real.norm_eq_abs] at hnot
        exact (le_abs_self _).trans (by linarith)
      have hsphere : ∀ β : EuclideanSpace ℝ (Fin (p n)), ‖β - β₀ n‖ = δ →
          Q n ω β < Q n ω (β₀ n) := by
        intro β hβ
        let k := β - β₀ n
        rw [show β = β₀ n + k from (add_sub_cancel (β₀ n) β).symm, hQeqn ω (β₀ n + k),
          hQeqn ω (β₀ n)]
        exact sphere_domination_linear_intExp hWbn hWmn (hz_mn ω) (hz_bn ω) (S n ω) (β₀ n) hμn
          (hτn ω) hp_pos hsn hzn hα hK1 hKL hscore_ω h2
          (cubic_taylor_scale_le hp_pos hμn hK_pos.le rfl hC5n hcub_ω) hpen_ω k hβ
      obtain ⟨hex, hball⟩ :=
        exists_and_forall_isMaxOn_lt_of_concaveOn_sphere hδ_pos (hQcontn ω) (hQconcn ω) hsphere
      exact ⟨hex, fun β_hat hmax ↦ (hball β_hat hmax).le⟩
  have hsub : {ω | ¬ ((∃ β_hat : EuclideanSpace ℝ (Fin (p n)), IsMaxOn (Q n ω) univ β_hat) ∧
      ∀ β_hat : EuclideanSpace ℝ (Fin (p n)), IsMaxOn (Q n ω) univ β_hat →
        ‖β_hat - β₀ n‖ ≤ K * Real.sqrt ((p n : ℝ) / μ n))} ⊆ B1 ∪ A2ᶜ ∪ B3 ∪ B4 := by
    intro ω hω
    have hnotE : ω ∈ E_goodᶜ := fun hE ↦ hω (hE_good_sub hE)
    simp only [E_good, mem_compl_iff, mem_inter_iff, not_and, not_not, mem_union] at hnotE ⊢
    tauto
  have h12 := measureReal_union_le_std (P n) B1 A2ᶜ
  have h123 := measureReal_union_le_std (P n) (B1 ∪ A2ᶜ) B3
  have h1234 := measureReal_union_le_std (P n) (B1 ∪ A2ᶜ ∪ B3) B4
  have h2 : (P n).real A2ᶜ ≤ ε / 4 := hqn
  have h3 : (P n).real B3 ≤ ε / 4 := by simpa only [B3, mul_assoc] using hC6n
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (by linarith)

/-- Shared global-maximizer existence and rate theorem (`1 - ε` probability lower bound) for any
objective
`Q(\beta) = \mu^{-1} (\langle \beta, S \rangle - \mathrm{intExp}(\nu, z, \beta)) - P_\tau(\beta)`.
-/
theorem consistency_event_linear_intExp
    {d : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {W : ℕ → Set (EuclideanSpace ℝ (Fin d))} {p s : ℕ → ℕ}
    {z_eff : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (p n))}
    {S : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin (p n))}
    {Q : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin (p n)) → ℝ}
    {β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin (p n))}
    {μ : ℕ → ℝ} {τ : (n : ℕ) → Ω n → Fin (p n) → ℝ}
    (hWb : ∀ᶠ n in atTop, IsBounded (W n))
    (hWm : ∀ᶠ n in atTop, MeasurableSet (W n))
    (hz_meas : ∀ᶠ n in atTop, ∀ ω, Measurable (z_eff n ω))
    (hz_bdd : ∀ᶠ n in atTop, ∀ ω, ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ W n, ‖z_eff n ω u‖ ≤ B)
    (hs_le : ∀ᶠ n in atTop, s n ≤ p n)
    (hzero : ∀ᶠ n in atTop, ∀ j : Fin (p n), j.1 < p n - s n → β₀ n j = 0)
    (hτ_nonneg : ∀ᶠ n in atTop, ∀ ω j, 0 ≤ τ n ω j)
    (hQ_eq : ∀ᶠ n in atTop, ∀ ω x, Q n ω x =
      (μ n)⁻¹ * (⟪x, S n ω⟫_ℝ - intExp (volume.restrict (W n)) (z_eff n ω) x) -
        weightedL1Penalty (τ n ω) x)
    (hQ_cont : ∀ᶠ n in atTop, ∀ ω, Continuous (Q n ω))
    (hQ_conc : ∀ᶠ n in atTop, ∀ ω, ConcaveOn ℝ univ (Q n ω))
    (hμ : Tendsto μ atTop atTop)
    (hscore : IsBigOInProb P
      (fun n ω ↦ S n ω - ∫ u in W n, Real.exp ⟪β₀ n, z_eff n ω u⟫_ℝ • z_eff n ω u)
      (fun n ↦ Real.sqrt (p n * μ n)))
    (hquad : ∃ α : ℝ, 0 < α ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (P n).real {ω | ¬ ∀ v : EuclideanSpace ℝ (Fin (p n)),
        (3 * α / 4) * μ n * ‖v‖ ^ 2 ≤
          ∫ u in W n, ⟪v, z_eff n ω u⟫_ℝ ^ 2 * expIntensity (z_eff n ω) (β₀ n) u} ≤ ε)
    (hC5 : Tendsto (fun n ↦ (p n : ℝ) ^ 4 / μ n) atTop (𝓝 0))
    (hC6_cubic : ∀ K : ℝ, 0 < K → IsBigOInProb P
      (fun n ω ↦ cubicIntSup (W n) (z_eff n ω) (β₀ n) (K * Real.sqrt (p n / μ n)))
      (fun n ↦ (p n : ℝ) * Real.sqrt (p n) * μ n))
    (hC7_1 : IsLittleOInProb P
      (fun n ω ↦ maxActiveWeight (p n) (s n) (τ n ω) * Real.sqrt (s n * μ n / p n))
      (fun _ ↦ 1)) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      1 - ε ≤ (P n).real {ω |
        (∃ β_hat : EuclideanSpace ℝ (Fin (p n)), IsMaxOn (Q n ω) univ β_hat) ∧
        ∀ β_hat : EuclideanSpace ℝ (Fin (p n)), IsMaxOn (Q n ω) univ β_hat →
          ‖β_hat - β₀ n‖ ≤ K * Real.sqrt ((p n : ℝ) / μ n)} := by
  intro ε hε
  obtain ⟨K, hK, hcompl⟩ := consistency_event_compl_linear_intExp hWb hWm hz_meas hz_bdd hs_le hzero
    hτ_nonneg hQ_eq hQ_cont hQ_conc hμ hscore hquad hC5 hC6_cubic hC7_1 ε hε
  exact ⟨K, hK, hcompl.mono fun n hn ↦ one_sub_le_measureReal_of_compl (P n) hn⟩

/-- Shared KKT coordinate-sparsity theorem (complement-tail form) for penalized objectives
`Q = \mu^{-1} \ell - P_\tau` whose score decomposes as `S - \int \exp(\beta^\top z) z`. -/
theorem sparsity_event_compl_linear_intExp
    {d : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {W : ℕ → Set (EuclideanSpace ℝ (Fin d))} {p s : ℕ → ℕ}
    {z_eff : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (p n))}
    {S : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin (p n))}
    {ℓ : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin (p n)) → ℝ}
    {Q : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin (p n)) → ℝ}
    {β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin (p n))}
    {μ : ℕ → ℝ} {τ : (n : ℕ) → Ω n → Fin (p n) → ℝ}
    (hWb : ∀ᶠ n in atTop, IsBounded (W n))
    (hWm : ∀ᶠ n in atTop, MeasurableSet (W n))
    (hz_meas : ∀ᶠ n in atTop, ∀ ω, Measurable (z_eff n ω))
    (hz_bdd : ∀ᶠ n in atTop, ∀ ω, ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ W n, ‖z_eff n ω u‖ ≤ B)
    (hQ_ℓ : ∀ᶠ n in atTop, ∀ ω β, Q n ω β = (μ n)⁻¹ * ℓ n ω β - weightedL1Penalty (τ n ω) β)
    (hderiv : ∀ᶠ n in atTop, ∀ ω β (j : Fin (p n)),
      HasDerivAt (fun t ↦ ℓ n ω (coordUpdate β j t))
        ((S n ω - ∫ u in W n, Real.exp ⟪β, z_eff n ω u⟫_ℝ • z_eff n ω u) j) (β j))
    (hμ : Tendsto μ atTop atTop)
    (hcons : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      (P n).real {ω | ¬ ((∃ β_hat : EuclideanSpace ℝ (Fin (p n)), IsMaxOn (Q n ω) univ β_hat) ∧
        ∀ β_hat : EuclideanSpace ℝ (Fin (p n)), IsMaxOn (Q n ω) univ β_hat →
          ‖β_hat - β₀ n‖ ≤ K * Real.sqrt ((p n : ℝ) / μ n))} ≤ ε)
    (hscore : IsBigOInProb P
      (fun n ω ↦ S n ω - ∫ u in W n, Real.exp ⟪β₀ n, z_eff n ω u⟫_ℝ • z_eff n ω u)
      (fun n ↦ Real.sqrt (p n * μ n)))
    (hC6_cross : ∀ K : ℝ, 0 < K → IsBigOInProb P
      (fun n ω ↦ crossIntSup (W n) (z_eff n ω) (β₀ n) (K * Real.sqrt (p n / μ n)) (s n))
      (fun n ↦ Real.sqrt (p n) * μ n))
    (hC7_2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | s n < p n ∧ Real.sqrt ((p n : ℝ) ^ 2 / μ n) ≥
        ε * minInactiveWeight (p n) (s n) (τ n ω)}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real {ω | ¬
      ((∃ β_hat : EuclideanSpace ℝ (Fin (p n)), IsMaxOn (Q n ω) univ β_hat) ∧
      ∀ β_hat : EuclideanSpace ℝ (Fin (p n)), IsMaxOn (Q n ω) univ β_hat →
        ∀ j : Fin (p n), j.1 < p n - s n → β_hat j = 0)}) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨K, hK, hcons_ev⟩ := hcons (δ / 5) (by positivity)
  obtain ⟨L, hL, hC3_ev⟩ := (isBigOInProb_iff.mp hscore) (δ / 5) (by positivity)
  obtain ⟨C, hC, hC6_ev⟩ := (isBigOInProb_iff.mp (hC6_cross K hK)) (δ / 5) (by positivity)
  let M : ℝ := L + K * C + 1
  have hM_pos : 0 < M := by positivity
  have hC7_2_ev : ∀ᶠ n in atTop, (P n).real
      {ω | s n < p n ∧ Real.sqrt ((p n : ℝ) ^ 2 / μ n) ≥
        M⁻¹ * minInactiveWeight (p n) (s n) (τ n ω)} < δ / 5 :=
    (hC7_2 M⁻¹ (inv_pos.mpr hM_pos)).eventually (gt_mem_nhds (by positivity))
  have hμ_pos : ∀ᶠ n in atTop, 0 < μ n := hμ.eventually_gt_atTop 0
  have hev : ∀ᶠ n in atTop, (P n).real {ω | ¬
      ((∃ β_hat : EuclideanSpace ℝ (Fin (p n)), IsMaxOn (Q n ω) univ β_hat) ∧
      ∀ β_hat : EuclideanSpace ℝ (Fin (p n)), IsMaxOn (Q n ω) univ β_hat →
        ∀ j : Fin (p n), j.1 < p n - s n → β_hat j = 0)} < δ := by
    filter_upwards [hWb, hWm, hz_meas, hz_bdd, hQ_ℓ, hderiv, hμ_pos, hcons_ev, hC3_ev,
      hC6_ev, hC7_2_ev] with
      n hWbn hWmn hz_mn hz_bn hQℓn hdn hμn hconsn hC3n hC6n hC7n
    let A1 : Set (Ω n) := {ω |
      (∃ β_hat, IsMaxOn (Q n ω) univ β_hat) ∧
      ∀ β_hat, IsMaxOn (Q n ω) univ β_hat → ‖β_hat - β₀ n‖ ≤ K * Real.sqrt ((p n : ℝ) / μ n)}
    let A2 : Set (Ω n) :=
      {ω | ‖S n ω - ∫ u in W n, Real.exp ⟪β₀ n, z_eff n ω u⟫_ℝ • z_eff n ω u‖ ≤
        L * Real.sqrt (p n * μ n)}
    let A3 : Set (Ω n) :=
      {ω | crossIntSup (W n) (z_eff n ω) (β₀ n) (K * Real.sqrt (p n / μ n)) (s n) ≤
        C * Real.sqrt (p n) * μ n}
    let A4 : Set (Ω n) := {ω | ¬(s n < p n ∧ Real.sqrt ((p n : ℝ) ^ 2 / μ n) ≥
      M⁻¹ * minInactiveWeight (p n) (s n) (τ n ω))}
    have hA1c : (P n).real A1ᶜ ≤ δ / 5 := hconsn
    have hA2c : (P n).real A2ᶜ ≤ δ / 5 := by
      have hsub : A2ᶜ ⊆ {ω | L * Real.sqrt (p n * μ n) <
          ‖S n ω - ∫ u in W n, Real.exp ⟪β₀ n, z_eff n ω u⟫_ℝ • z_eff n ω u‖} := fun ω hω ↦ by
        simpa only [A2, mem_compl_iff, mem_ofPred_eq, not_le] using hω
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans hC3n
    have hA3c : (P n).real A3ᶜ ≤ δ / 5 := by
      have hsub : A3ᶜ ⊆ {ω | C * (Real.sqrt (p n) * μ n) <
          ‖crossIntSup (W n) (z_eff n ω) (β₀ n) (K * Real.sqrt (p n / μ n)) (s n)‖} := by
        intro ω hω
        simp only [A3, mem_compl_iff, mem_ofPred_eq, not_le] at hω
        simp only [mem_ofPred_eq, Real.norm_eq_abs]
        calc
          C * (Real.sqrt (p n) * μ n) = C * Real.sqrt (p n) * μ n := by ring
          _ < crossIntSup (W n) (z_eff n ω) (β₀ n) (K * Real.sqrt (p n / μ n)) (s n) := hω
          _ ≤ |crossIntSup (W n) (z_eff n ω) (β₀ n) (K * Real.sqrt (p n / μ n)) (s n)| :=
            le_abs_self _
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans hC6n
    have hA4c : (P n).real A4ᶜ < δ / 5 := by
      have hsub : A4ᶜ ⊆ {ω | s n < p n ∧ Real.sqrt ((p n : ℝ) ^ 2 / μ n) ≥
          M⁻¹ * minInactiveWeight (p n) (s n) (τ n ω)} := fun ω hω ↦ by
        simpa only [A4, mem_compl_iff, mem_ofPred_eq, not_not] using hω
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans_lt hC7n
    have hgood : A1 ∩ A2 ∩ A3 ∩ A4 ⊆ {ω |
        (∃ β_hat, IsMaxOn (Q n ω) univ β_hat) ∧
        ∀ β_hat, IsMaxOn (Q n ω) univ β_hat →
          ∀ j : Fin (p n), j.1 < p n - s n → β_hat j = 0} := by
      rintro ω ⟨⟨⟨⟨hex, hball⟩, hscore_ω⟩, hcross_ω⟩, hc7_ω⟩
      refine ⟨hex, fun β_hat hmax j hj ↦ ?_⟩
      have hp_pos : 0 < p n := by omega
      have hp_real_pos : (0 : ℝ) < p n := Nat.cast_pos.mpr hp_pos
      have hμτ_gt : M * (p n : ℝ) * Real.sqrt (μ n) < μ n * τ n ω j := by
        have h1 : M * (p n : ℝ) * Real.sqrt (μ n) < μ n * minInactiveWeight (p n) (s n) (τ n ω) :=
          kkt_inactive_coord_threshold hμn hM_pos ⟨j, hj⟩ hc7_ω
        exact h1.trans_le (mul_le_mul_of_nonneg_left (minInactiveWeight_le (τ n ω) hj) hμn.le)
      have hβ_mem : β_hat ∈ Metric.closedBall (β₀ n) (K * Real.sqrt ((p n : ℝ) / μ n)) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact hball β_hat hmax
      have hdiv_K : K * Real.sqrt ((p n : ℝ) / μ n) / Real.sqrt ((p n : ℝ) / μ n) = K := by
        have hsq_pos : 0 < Real.sqrt ((p n : ℝ) / μ n) :=
          Real.sqrt_pos.mpr (div_pos hp_real_pos hμn)
        field_simp [hsq_pos.ne']
      have hscore_hat := score_coord_abs_le_of_intExp_diff hWbn hWmn (hz_mn ω) (hz_bn ω) (S n ω)
        (β₀ n) β_hat hβ_mem hscore_ω hcross_ω hμn hp_pos hj
      rw [hdiv_K] at hscore_hat
      have hstrict :
          |(S n ω - ∫ u in W n, Real.exp ⟪β_hat, z_eff n ω u⟫_ℝ • z_eff n ω u) j| <
            μ n * τ n ω j := by
        have hlt : (L + K * C) * p n * Real.sqrt (μ n) <
            M * (p n : ℝ) * Real.sqrt (μ n) := by
          dsimp only [M]
          have : 0 < (p n : ℝ) * Real.sqrt (μ n) := mul_pos hp_real_pos (Real.sqrt_pos.mpr hμn)
          nlinarith
        exact hscore_hat.trans_lt (hlt.trans hμτ_gt)
      have hmax' :
          IsMaxOn (fun β ↦ (μ n)⁻¹ * ℓ n ω β - weightedL1Penalty (τ n ω) β) univ β_hat := by
        simpa only [← hQℓn ω] using hmax
      exact eq_zero_of_isMaxOn_sub_weightedL1Penalty hμn hmax' j (hdn ω β_hat j) hstrict
    have hcompl_sub : {ω | ¬
        ((∃ β_hat : EuclideanSpace ℝ (Fin (p n)), IsMaxOn (Q n ω) univ β_hat) ∧
        ∀ β_hat : EuclideanSpace ℝ (Fin (p n)), IsMaxOn (Q n ω) univ β_hat →
          ∀ j : Fin (p n), j.1 < p n - s n → β_hat j = 0)} ⊆ A1ᶜ ∪ A2ᶜ ∪ A3ᶜ ∪ A4ᶜ := by
      intro ω hω
      have hnot : ω ∉ A1 ∩ A2 ∩ A3 ∩ A4 := fun h ↦ hω (hgood h)
      simp only [mem_inter_iff, mem_compl_iff, mem_union, not_and] at hnot ⊢
      tauto
    have h12 := measureReal_union_le_std (P n) A1ᶜ A2ᶜ
    have h123 := measureReal_union_le_std (P n) (A1ᶜ ∪ A2ᶜ) A3ᶜ
    have h1234 := measureReal_union_le_std (P n) (A1ᶜ ∪ A2ᶜ ∪ A3ᶜ) A4ᶜ
    exact (measureReal_mono hcompl_sub (measure_ne_top _ _)).trans_lt (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact hN n hn

/-- Shared KKT coordinate-sparsity theorem (`𝓝 1` probability limit) for penalized objectives
`Q = \mu^{-1} \ell - P_\tau` whose score decomposes as `S - \int \exp(\beta^\top z) z`. -/
theorem sparsity_event_linear_intExp
    {d : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {W : ℕ → Set (EuclideanSpace ℝ (Fin d))} {p s : ℕ → ℕ}
    {z_eff : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (p n))}
    {S : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin (p n))}
    {ℓ : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin (p n)) → ℝ}
    {Q : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin (p n)) → ℝ}
    {β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin (p n))}
    {μ : ℕ → ℝ} {τ : (n : ℕ) → Ω n → Fin (p n) → ℝ}
    (hWb : ∀ᶠ n in atTop, IsBounded (W n))
    (hWm : ∀ᶠ n in atTop, MeasurableSet (W n))
    (hz_meas : ∀ᶠ n in atTop, ∀ ω, Measurable (z_eff n ω))
    (hz_bdd : ∀ᶠ n in atTop, ∀ ω, ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ W n, ‖z_eff n ω u‖ ≤ B)
    (hQ_ℓ : ∀ᶠ n in atTop, ∀ ω β, Q n ω β = (μ n)⁻¹ * ℓ n ω β - weightedL1Penalty (τ n ω) β)
    (hderiv : ∀ᶠ n in atTop, ∀ ω β (j : Fin (p n)),
      HasDerivAt (fun t ↦ ℓ n ω (coordUpdate β j t))
        ((S n ω - ∫ u in W n, Real.exp ⟪β, z_eff n ω u⟫_ℝ • z_eff n ω u) j) (β j))
    (hμ : Tendsto μ atTop atTop)
    (hcons : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      (P n).real {ω | ¬ ((∃ β_hat : EuclideanSpace ℝ (Fin (p n)), IsMaxOn (Q n ω) univ β_hat) ∧
        ∀ β_hat : EuclideanSpace ℝ (Fin (p n)), IsMaxOn (Q n ω) univ β_hat →
          ‖β_hat - β₀ n‖ ≤ K * Real.sqrt ((p n : ℝ) / μ n))} ≤ ε)
    (hscore : IsBigOInProb P
      (fun n ω ↦ S n ω - ∫ u in W n, Real.exp ⟪β₀ n, z_eff n ω u⟫_ℝ • z_eff n ω u)
      (fun n ↦ Real.sqrt (p n * μ n)))
    (hC6_cross : ∀ K : ℝ, 0 < K → IsBigOInProb P
      (fun n ω ↦ crossIntSup (W n) (z_eff n ω) (β₀ n) (K * Real.sqrt (p n / μ n)) (s n))
      (fun n ↦ Real.sqrt (p n) * μ n))
    (hC7_2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | s n < p n ∧ Real.sqrt ((p n : ℝ) ^ 2 / μ n) ≥
        ε * minInactiveWeight (p n) (s n) (τ n ω)}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real {ω |
      (∃ β_hat : EuclideanSpace ℝ (Fin (p n)), IsMaxOn (Q n ω) univ β_hat) ∧
      ∀ β_hat : EuclideanSpace ℝ (Fin (p n)), IsMaxOn (Q n ω) univ β_hat →
        ∀ j : Fin (p n), j.1 < p n - s n → β_hat j = 0}) atTop (𝓝 1) := by
  have hcompl := sparsity_event_compl_linear_intExp hWb hWm hz_meas hz_bdd hQ_ℓ hderiv hμ hcons
    hscore hC6_cross hC7_2
  rw [Metric.tendsto_atTop] at hcompl ⊢
  intro δ hδ
  obtain ⟨N, hN⟩ := hcompl δ hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h1
  have h2 : 1 - δ < (P n).real {ω |
      (∃ β_hat : EuclideanSpace ℝ (Fin (p n)), IsMaxOn (Q n ω) univ β_hat) ∧
      ∀ β_hat : EuclideanSpace ℝ (Fin (p n)), IsMaxOn (Q n ω) univ β_hat →
        ∀ j : Fin (p n), j.1 < p n - s n → β_hat j = 0} := by
    have hcompl_lt := h1
    have huniv : (1 : ℝ) ≤ (P n).real {ω |
        (∃ β_hat : EuclideanSpace ℝ (Fin (p n)), IsMaxOn (Q n ω) univ β_hat) ∧
        ∀ β_hat : EuclideanSpace ℝ (Fin (p n)), IsMaxOn (Q n ω) univ β_hat →
          ∀ j : Fin (p n), j.1 < p n - s n → β_hat j = 0} +
        (P n).real {ω | ¬ ((∃ β_hat : EuclideanSpace ℝ (Fin (p n)), IsMaxOn (Q n ω) univ β_hat) ∧
        ∀ β_hat : EuclideanSpace ℝ (Fin (p n)), IsMaxOn (Q n ω) univ β_hat →
          ∀ j : Fin (p n), j.1 < p n - s n → β_hat j = 0)} := by
      rw [← probReal_univ (μ := P n)]
      have hc : {ω | ¬ ((∃ β_hat : EuclideanSpace ℝ (Fin (p n)), IsMaxOn (Q n ω) univ β_hat) ∧
          ∀ β_hat : EuclideanSpace ℝ (Fin (p n)), IsMaxOn (Q n ω) univ β_hat →
            ∀ j : Fin (p n), j.1 < p n - s n → β_hat j = 0)} =
          ({ω | (∃ β_hat : EuclideanSpace ℝ (Fin (p n)), IsMaxOn (Q n ω) univ β_hat) ∧
          ∀ β_hat : EuclideanSpace ℝ (Fin (p n)), IsMaxOn (Q n ω) univ β_hat →
            ∀ j : Fin (p n), j.1 < p n - s n → β_hat j = 0})ᶜ := rfl
      rw [hc, ← compl_union_self _]
      exact (measureReal_union_le_std (P n) _ _).trans_eq (add_comm _ _)
    linarith
  have hle1 : (P n).real {ω |
      (∃ β_hat : EuclideanSpace ℝ (Fin (p n)), IsMaxOn (Q n ω) univ β_hat) ∧
      ∀ β_hat : EuclideanSpace ℝ (Fin (p n)), IsMaxOn (Q n ω) univ β_hat →
        ∀ j : Fin (p n), j.1 < p n - s n → β_hat j = 0} ≤ 1 := measureReal_le_one
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Extracts `IsBigOInProb` from an intrinsic consistency event for any estimator sequence that
maximizes `Q` with probability tending to `1` (`(P n).real {ω | ¬ IsMaxOn ...} → 0`). -/
theorem isBigOInProb_of_consistency_event
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {p : ℕ → ℕ} {Q : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin (p n)) → ℝ}
    {β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin (p n))}
    {μ : ℕ → ℝ} {β_hat : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin (p n))}
    (hevt : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      (P n).real {ω | ¬ ((∃ β_h, IsMaxOn (Q n ω) univ β_h) ∧
        ∀ β_h, IsMaxOn (Q n ω) univ β_h → ‖β_h - β₀ n‖ ≤ K * Real.sqrt ((p n : ℝ) / μ n))} ≤ ε)
    (hmax : Tendsto (fun n ↦ (P n).real {ω | ¬ IsMaxOn (Q n ω) univ (β_hat n ω)}) atTop (𝓝 0)) :
    IsBigOInProb P (fun n ω ↦ β_hat n ω - β₀ n) (fun n ↦ Real.sqrt ((p n : ℝ) / μ n)) := by
  rw [isBigOInProb_iff]
  intro ε hε
  obtain ⟨K, hK, hevent⟩ := hevt (ε / 2) (half_pos hε)
  have hmax_ev : ∀ᶠ n in atTop,
      (P n).real {ω | ¬ IsMaxOn (Q n ω) univ (β_hat n ω)} ≤ ε / 2 :=
    hmax.eventually (Iic_mem_nhds (half_pos hε))
  refine ⟨K, hK, ?_⟩
  filter_upwards [hevent, hmax_ev] with n hn hmn
  let Ac : Set (Ω n) := {ω | ¬ ((∃ β_h, IsMaxOn (Q n ω) univ β_h) ∧
    ∀ β_h, IsMaxOn (Q n ω) univ β_h → ‖β_h - β₀ n‖ ≤ K * Real.sqrt ((p n : ℝ) / μ n))}
  let Bc : Set (Ω n) := {ω | ¬ IsMaxOn (Q n ω) univ (β_hat n ω)}
  have hsub : {ω | K * Real.sqrt ((p n : ℝ) / μ n) < ‖β_hat n ω - β₀ n‖} ⊆ Ac ∪ Bc := by
    intro ω hω
    by_contra hmem
    simp only [Ac, Bc, mem_union, mem_ofPred_eq, not_or, not_not] at hmem
    exact not_lt_of_ge (hmem.1.2 (β_hat n ω) hmem.2) hω
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le_std (P n) Ac Bc).trans (by linarith))

/-- Extracts `Tendsto ... (𝓝 1)` for inactive-zero recovery from an intrinsic sparsity event
for any estimator sequence that maximizes `Q` with probability tending to `1`
(`(P n).real {ω | ¬ IsMaxOn ...} → 0`). -/
theorem tendsto_prob_one_of_sparsity_event
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {p s : ℕ → ℕ} {Q : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin (p n)) → ℝ}
    {β_hat : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin (p n))}
    (hsp : Tendsto (fun n ↦ (P n).real {ω | ¬
      ((∃ β_h, IsMaxOn (Q n ω) univ β_h) ∧
      ∀ β_h, IsMaxOn (Q n ω) univ β_h → ∀ j : Fin (p n), j.1 < p n - s n → β_h j = 0)})
      atTop (𝓝 0))
    (hmax : Tendsto (fun n ↦ (P n).real {ω | ¬ IsMaxOn (Q n ω) univ (β_hat n ω)}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real {ω | ∀ j : Fin (p n), j.1 < p n - s n → β_hat n ω j = 0})
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop] at hsp hmax ⊢
  intro ε hε
  obtain ⟨N1, hN1⟩ := hsp (ε / 2) (half_pos hε)
  obtain ⟨N2, hN2⟩ := hmax (ε / 2) (half_pos hε)
  refine ⟨max N1 N2, fun n hn ↦ ?_⟩
  have h1 := hN1 n (le_trans (le_max_left _ _) hn)
  have h2 := hN2 n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h1 h2
  let Ac : Set (Ω n) := {ω | ¬
    ((∃ β_h, IsMaxOn (Q n ω) univ β_h) ∧
      ∀ β_h, IsMaxOn (Q n ω) univ β_h → ∀ j : Fin (p n), j.1 < p n - s n → β_h j = 0)}
  let Bc : Set (Ω n) := {ω | ¬ IsMaxOn (Q n ω) univ (β_hat n ω)}
  let S : Set (Ω n) := {ω | ∀ j : Fin (p n), j.1 < p n - s n → β_hat n ω j = 0}
  have hsub : Sᶜ ⊆ Ac ∪ Bc := by
    intro ω hω
    by_contra hmem
    simp only [Ac, Bc, mem_union, mem_ofPred_eq, not_or, not_not] at hmem
    exact hω (hmem.1.2 (β_hat n ω) hmem.2)
  have hSc : (P n).real Sᶜ < ε := by
    have h12 : (P n).real Ac + (P n).real Bc < ε := by linarith
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans_lt
      ((measureReal_union_le_std (P n) Ac Bc).trans_lt h12)
  have huniv : (1 : ℝ) ≤ (P n).real S + (P n).real Sᶜ := by
    rw [← probReal_univ (μ := P n), ← compl_union_self S]
    exact (measureReal_union_le_std (P n) Sᶜ S).trans_eq (add_comm _ _)
  have hS_gt : 1 - ε < (P n).real S := by linarith
  have hS_le : (P n).real S ≤ 1 := measureReal_le_one
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Papers.arxiv_2305_13470

end
