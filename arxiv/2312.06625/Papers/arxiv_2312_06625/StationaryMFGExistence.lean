module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyan Guo, Chenchen Mou, Xianjin Yang,
   Chao Zhou, "Decoding Mean Field Games from Population and Environment Observations By
   Gaussian Processes", arXiv:2312.06625 (v2), https://arxiv.org/abs/2312.06625. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2312_06625.StationaryMFGSetup
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.OrderClosed

/-!
# Existence of Minimizers and Probabilistic Interpretation for Stationary MFG Optimal Recovery

This module formalizes the existence of minimizers for the stationary mean field game (MFG)
optimal recovery problem (`Theorem \ref{exi11}`), the unconditional finite-dimensional
`dualSubspace` existence theorem, a concrete Matérn RKHS counterexample when the Gram matrix is
singular, the Gaussian negative log-likelihood reformulation (`Subsection \ref{sub:probpersp}`),
an explicit counterexample for the unscaled penalty weight in the probabilistic display, and a
non-vacuity witness on `Real.MaternRKHS`, from Sections 3.4–3.5 of Guo, Mou, Yang, and Zhou,
"Decoding Mean Field Games from Population and Environment Observations By Gaussian Processes"
(`arXiv:2312.06625v2`), under standard Lean axioms.

## Main declarations

* `posDef_inv_coercive`, `stationarySublevelC1`, `stationaryCompactSetC`,
  `isCompact_stationaryCompactSetC`: positive-definite quadratic coercivity and compactness of
  the constrained sublevel set `\mathcal{C} = \{G = 0\} \cap \mathcal{C}_1`.
* `exists_minimizer_stationaryFinObjective`,
  `exists_minimizer_stationaryOptObjective_representer`: finite-dimensional and kernel
  representer minimizer existence (`Theorem \ref{exi11}`, `\eqref{exp1df}`).
* `exists_minimizer_stationaryOptObjective_dualSubspace`,
  `counterexample_representer_singular_dualGram`: unconditional global minimizer in
  `dualSubspace` without Gram positive definiteness, paired with a Matérn RKHS counterexample
  where duplicate functionals force `(dualGram ...)⁻¹ = 0` and break `\eqref{exp1df}`.
* `stationaryNegLogLikelihood`, `stationaryNegLogLikelihoodConst`,
  `stationaryNegLogLikelihood_eq_half_finObjective_add_const`,
  `isMinOn_stationaryNegLogLikelihood_iff`, `counterexample_probpersp_missing_half_factor`:
  Gaussian negative log-likelihood equivalence (`Subsection \ref{sub:probpersp}`) with penalty
  weight `β / 2` and a counterexample showing unscaled `β > 0` shifts the minimizer.
* `witness_stationaryMFG_matern_existence`: intended-domain non-vacuity witness instantiating
  `exists_minimizer_stationaryOptObjective_representer` on `Real.MaternRKHS`.

## Source correspondence

* Subsection `\ref{sub:eximi}` (`arXiv:2312.06625v2`, `Theorem \ref{exi11}`, `\eqref{exp1df}`,
  `\eqref{mfg1dform2}`): `stationarySublevelC1`, `stationaryCompactSetC`,
  `isCompact_stationaryCompactSetC`, `exists_minimizer_stationaryFinObjective`,
  `exists_minimizer_stationaryOptObjective_representer`,
  `exists_minimizer_stationaryOptObjective_dualSubspace`.
* Subsection `\ref{sub:probpersp}` (`arXiv:2312.06625v2`, lines 654–677):
  `stationaryNegLogLikelihood`, `stationaryNegLogLikelihood_eq_half_finObjective_add_const`,
  `isMinOn_stationaryNegLogLikelihood_iff`.

## Formalization Notes

* `Theorem \ref{exi11}` (`main.tex` lines 617–631) states the representer formula `\eqref{exp1df}`
  using `K(\boldsymbol{\phi}, \boldsymbol{\phi})^{-1}` without assuming linear independence of the
  functional vectors; `exists_minimizer_stationaryOptObjective_representer` makes positive
  definiteness of the three Gram matrices explicit,
  `exists_minimizer_stationaryOptObjective_dualSubspace` proves unconditional existence in
  `dualSubspace`, and `counterexample_representer_singular_dualGram` demonstrates failure of
  `\eqref{exp1df}` when an observation node coincides with a collocation node.
* In `Subsection \ref{sub:probpersp}` (`main.tex` lines 671–675), the negative log-likelihood
  terms `-\log p(\cdot)` carry a factor `1 / 2` on the quadratic RKHS and observation misfits,
  whereas the discretized mean-constraint penalties are written with unscaled weight `\beta`
  instead of `\beta / 2`; `stationaryNegLogLikelihood_eq_half_finObjective_add_const` proves
  exact equivalence at weight `β / 2`, and `counterexample_probpersp_missing_half_factor` proves
  that unscaled `β > 0` shifts the minimizer.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InnerProductSpace Set
open scoped InnerProductSpace Matrix Real NNReal ENNReal

namespace Papers.arxiv_2312_06625

/-! ### 1. Positive-Definite Quadratic Coercivity and Sublevel Compactness (`main.tex:634-652`) -/

section CoercivityAndCompactness

/-- Uniform quadratic coercivity of the inverse of a positive-definite matrix on `ι → ℝ`. -/
theorem posDef_inv_coercive {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℝ}
    (hG : G.PosDef) : ∃ c > 0, ∀ x : ι → ℝ, c * ‖x‖ ^ 2 ≤ x ⬝ᵥ (G⁻¹ *ᵥ x) := by
  have hGinv : G⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hG
  by_cases hne : Nonempty ι
  · let S : Set (ι → ℝ) := Metric.sphere (0 : ι → ℝ) 1
    have hS_ne : S.Nonempty := by
      inhabit ι
      exact ⟨Pi.single default 1, by simp [S, Pi.norm_single]⟩
    have hq_cont : Continuous (fun x : ι → ℝ ↦ x ⬝ᵥ (G⁻¹ *ᵥ x)) := by
      simp only [dotProduct, Matrix.mulVec]; fun_prop
    obtain ⟨x₀, hx₀S, hx₀_min⟩ := (isCompact_sphere (0 : ι → ℝ) 1).exists_isMinOn hS_ne
      hq_cont.continuousOn
    have hx₀_norm : ‖x₀‖ = 1 := by simpa [S] using hx₀S
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx₀_norm; norm_num at hx₀_norm
    let c : ℝ := x₀ ⬝ᵥ (G⁻¹ *ᵥ x₀)
    have hc_pos : 0 < c := by simpa [c] using hGinv.dotProduct_mulVec_pos hx₀_ne
    refine ⟨c, hc_pos, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let y : ι → ℝ := ‖x‖⁻¹ • x
      have hcy : c ≤ y ⬝ᵥ (G⁻¹ *ᵥ y) :=
        hx₀_min (by simp [y, norm_smul, inv_mul_cancel₀ hnx.ne'])
      have hy_quad : y ⬝ᵥ (G⁻¹ *ᵥ y) = (‖x‖ ^ 2)⁻¹ * (x ⬝ᵥ (G⁻¹ *ᵥ x)) := by
        simp only [y, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
      rw [hy_quad] at hcy
      have hnx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnx
      calc c * ‖x‖ ^ 2 ≤ ((‖x‖ ^ 2)⁻¹ * (x ⬝ᵥ (G⁻¹ *ᵥ x))) * ‖x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hcy hnx2.le
        _ = x ⬝ᵥ (G⁻¹ *ᵥ x) := by field_simp [hnx2.ne']
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    exact ⟨1, zero_lt_one, fun x ↦ by simp [Subsingleton.elim x 0]⟩

private lemma norm_le_sqrt_div_of_mul_sq_le {a c B : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (h : c * a ^ 2 ≤ B) : a ≤ √(B / c) := by
  rw [← Real.sqrt_sq ha]
  exact Real.sqrt_le_sqrt ((le_div_iff₀ hc).mpr (by linarith))

private lemma continuous_quadForm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    Continuous (fun v : ι → ℝ ↦ v ⬝ᵥ (A *ᵥ v)) := by
  simp only [dotProduct, Matrix.mulVec]
  fun_prop

section SublevelCompactness

variable {X U M : Type*} {N_v M_Ω M_bd N_m k_uOm k_uBd k_mOm k_mBd k_VOm k_VBd dP dB : ℕ}
  {V_comp : Fin N_v → Type*} {ι_V_obs : Type*} [Fintype ι_V_obs] [DecidableEq ι_V_obs]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] [RKHS ℝ U X ℝ]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M X ℝ]
  [∀ j, NormedAddCommGroup (V_comp j)] [∀ j, InnerProductSpace ℝ (V_comp j)]
  [∀ j, CompleteSpace (V_comp j)]
  (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X) (φ_m_obs : Fin N_m → (M →L[ℝ] ℝ))
  (L_uOm : X → Fin k_uOm → (U →L[ℝ] ℝ)) (L_uBd : X → Fin k_uBd → (U →L[ℝ] ℝ))
  (L_mOm : X → Fin k_mOm → (M →L[ℝ] ℝ)) (L_mBd : X → Fin k_mBd → (M →L[ℝ] ℝ))
  (L_VOm : X → Fin k_VOm → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
  (L_VBd : X → Fin k_VBd → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
  (φ_V_obs : ι_V_obs → (DiagProductRKHS X V_comp →L[ℝ] ℝ))

/-- Continuity of `stationaryFinObjective` on the finite-dimensional product space of latent
variables `(z, \rho, \overline{H}, v)`. -/
theorem continuous_stationaryFinObjective (γ : ℝ) (m_obs : Fin N_m → ℝ) (γ_V : ι_V_obs → ℝ)
    (V_obs : ι_V_obs → ℝ) (β : ℝ) :
    Continuous (fun p :
        (((Fin M_Ω ⊕ Fin M_bd) ⊕ ((Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd))) → ℝ) ×
        ((((Fin M_Ω ⊕ Fin M_bd) ⊕ Fin N_m) ⊕
          ((Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd))) → ℝ) × ℝ ×
        ((((Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd)) ⊕ ι_V_obs) → ℝ) ↦
      stationaryFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
        γ m_obs γ_V V_obs β p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let P :=
    (((Fin M_Ω ⊕ Fin M_bd) ⊕ ((Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd))) → ℝ) ×
    ((((Fin M_Ω ⊕ Fin M_bd) ⊕ Fin N_m) ⊕
      ((Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd))) → ℝ) × ℝ ×
    ((((Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd)) ⊕ ι_V_obs) → ℝ)
  simp only [stationaryFinObjective_def, zPart1Om_def, ρPart1Om_def, ρPart2_def, vPart2_def]
  have hq1 : Continuous (fun p : P ↦
      p.1 ⬝ᵥ ((dualGram U (stationaryPhiU x_int x_bd L_uOm L_uBd))⁻¹ *ᵥ p.1)) :=
    (continuous_quadForm _).comp continuous_fst
  have hq2 : Continuous (fun p : P ↦
      p.2.1 ⬝ᵥ ((dualGram M (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd))⁻¹ *ᵥ p.2.1)) :=
    (continuous_quadForm _).comp (continuous_fst.comp continuous_snd)
  have hq3 : Continuous (fun p : P ↦
      p.2.2.2 ⬝ᵥ ((dualGram (DiagProductRKHS X V_comp)
        (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs))⁻¹ *ᵥ p.2.2.2)) :=
    (continuous_quadForm _).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hmap : Continuous (fun p : P ↦
      ((fun i ↦ p.1 (Sum.inl (Sum.inl i))), (fun i ↦ p.2.1 (Sum.inl (Sum.inl (Sum.inl i)))),
       (fun l ↦ p.2.1 (Sum.inl (Sum.inr l))), p.2.2.1, (fun q ↦ p.2.2.2 (Sum.inr q)))) :=
    Continuous.prodMk (continuous_pi fun _ ↦ (continuous_apply _).comp continuous_fst)
      (Continuous.prodMk
        (continuous_pi fun _ ↦ (continuous_apply _).comp (continuous_fst.comp continuous_snd))
        (Continuous.prodMk
          (continuous_pi fun _ ↦ (continuous_apply _).comp (continuous_fst.comp continuous_snd))
          (Continuous.prodMk (continuous_fst.comp (continuous_snd.comp continuous_snd))
            (continuous_pi fun _ ↦ (continuous_apply _).comp
              (continuous_snd.comp (continuous_snd.comp continuous_snd))))))
  exact ((hq1.add hq2).add hq3).add
    ((continuous_stationaryDataPenalty γ m_obs γ_V V_obs β).comp hmap)

/-- Sublevel set `\mathcal{C}_1` of `stationaryFinObjective` below a prescribed bound `B`. -/
def stationarySublevelC1 (γ : ℝ) (m_obs : Fin N_m → ℝ) (γ_V : ι_V_obs → ℝ)
    (V_obs : ι_V_obs → ℝ) (β B : ℝ) :
    Set ((((Fin M_Ω ⊕ Fin M_bd) ⊕ ((Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd))) → ℝ) ×
      ((((Fin M_Ω ⊕ Fin M_bd) ⊕ Fin N_m) ⊕
        ((Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd))) → ℝ) × ℝ ×
      ((((Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd)) ⊕ ι_V_obs) → ℝ)) :=
  {p | stationaryFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
        γ m_obs γ_V V_obs β p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ B}

/-- Definitional equation for `stationarySublevelC1`. -/
theorem stationarySublevelC1_def (γ : ℝ) (m_obs : Fin N_m → ℝ) (γ_V : ι_V_obs → ℝ)
    (V_obs : ι_V_obs → ℝ) (β B : ℝ) :
    stationarySublevelC1 x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
        γ m_obs γ_V V_obs β B =
      {p | stationaryFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
            γ m_obs γ_V V_obs β p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ B} := by rfl

@[simp]
theorem mem_stationarySublevelC1_iff (γ : ℝ) (m_obs : Fin N_m → ℝ) (γ_V : ι_V_obs → ℝ)
    (V_obs : ι_V_obs → ℝ) (β B : ℝ)
    (p : (((Fin M_Ω ⊕ Fin M_bd) ⊕ ((Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd))) → ℝ) ×
      ((((Fin M_Ω ⊕ Fin M_bd) ⊕ Fin N_m) ⊕
        ((Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd))) → ℝ) × ℝ ×
      ((((Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd)) ⊕ ι_V_obs) → ℝ)) :
    p ∈ stationarySublevelC1 x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
        γ m_obs γ_V V_obs β B ↔
      stationaryFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
        γ m_obs γ_V V_obs β p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ B := by rfl

/-- Constrained sublevel set `\mathcal{C} = \{G = 0\} \cap \mathcal{C}_1` for the finite-dimensional
stationary MFG optimal recovery problem. -/
def stationaryCompactSetC
    (P_red : (Fin k_uOm → ℝ) → (Fin k_mOm → ℝ) → ℝ → (Fin k_VOm → ℝ) → (Fin dP → ℝ))
    (B_red : (Fin k_uBd → ℝ) → (Fin k_mBd → ℝ) → (Fin k_VBd → ℝ) → (Fin dB → ℝ))
    (γ : ℝ) (m_obs : Fin N_m → ℝ) (γ_V : ι_V_obs → ℝ) (V_obs : ι_V_obs → ℝ) (β B : ℝ) :
    Set ((((Fin M_Ω ⊕ Fin M_bd) ⊕ ((Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd))) → ℝ) ×
      ((((Fin M_Ω ⊕ Fin M_bd) ⊕ Fin N_m) ⊕
        ((Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd))) → ℝ) × ℝ ×
      ((((Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd)) ⊕ ι_V_obs) → ℝ)) :=
  {p | IsStationaryCptFeasible P_red B_red (zPart2 p.1) (ρPart3 p.2.1) p.2.2.1 (vPart1 p.2.2.2)} ∩
    stationarySublevelC1 x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
      γ m_obs γ_V V_obs β B

/-- Definitional equation for `stationaryCompactSetC`. -/
theorem stationaryCompactSetC_def
    (P_red : (Fin k_uOm → ℝ) → (Fin k_mOm → ℝ) → ℝ → (Fin k_VOm → ℝ) → (Fin dP → ℝ))
    (B_red : (Fin k_uBd → ℝ) → (Fin k_mBd → ℝ) → (Fin k_VBd → ℝ) → (Fin dB → ℝ))
    (γ : ℝ) (m_obs : Fin N_m → ℝ) (γ_V : ι_V_obs → ℝ) (V_obs : ι_V_obs → ℝ) (β B : ℝ) :
    stationaryCompactSetC x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
        P_red B_red γ m_obs γ_V V_obs β B =
      ({p | IsStationaryCptFeasible P_red B_red (zPart2 p.1) (ρPart3 p.2.1) p.2.2.1
          (vPart1 p.2.2.2)} ∩
        stationarySublevelC1 x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
          γ m_obs γ_V V_obs β B) := by rfl

@[simp]
theorem mem_stationaryCompactSetC_iff
    (P_red : (Fin k_uOm → ℝ) → (Fin k_mOm → ℝ) → ℝ → (Fin k_VOm → ℝ) → (Fin dP → ℝ))
    (B_red : (Fin k_uBd → ℝ) → (Fin k_mBd → ℝ) → (Fin k_VBd → ℝ) → (Fin dB → ℝ))
    (γ : ℝ) (m_obs : Fin N_m → ℝ) (γ_V : ι_V_obs → ℝ) (V_obs : ι_V_obs → ℝ) (β B : ℝ)
    (p : (((Fin M_Ω ⊕ Fin M_bd) ⊕ ((Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd))) → ℝ) ×
      ((((Fin M_Ω ⊕ Fin M_bd) ⊕ Fin N_m) ⊕
        ((Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd))) → ℝ) × ℝ ×
      ((((Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd)) ⊕ ι_V_obs) → ℝ)) :
    p ∈ stationaryCompactSetC x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
        P_red B_red γ m_obs γ_V V_obs β B ↔
      IsStationaryCptFeasible P_red B_red (zPart2 p.1) (ρPart3 p.2.1) p.2.2.1 (vPart1 p.2.2.2) ∧
      stationaryFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
        γ m_obs γ_V V_obs β p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ B := by rfl

/-- Compactness of `stationaryCompactSetC` under positive-definite Gram matrices, `0 ≤ β`, and
continuous reduced nonlinear operators `P_red`, `B_red`. -/
theorem isCompact_stationaryCompactSetC
    {P_red : (Fin k_uOm → ℝ) → (Fin k_mOm → ℝ) → ℝ → (Fin k_VOm → ℝ) → (Fin dP → ℝ)}
    {B_red : (Fin k_uBd → ℝ) → (Fin k_mBd → ℝ) → (Fin k_VBd → ℝ) → (Fin dB → ℝ)}
    (hP : Continuous (fun p : (Fin k_uOm → ℝ) × (Fin k_mOm → ℝ) × ℝ × (Fin k_VOm → ℝ) ↦
      P_red p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hB : Continuous (fun p : (Fin k_uBd → ℝ) × (Fin k_mBd → ℝ) × (Fin k_VBd → ℝ) ↦
      B_red p.1 p.2.1 p.2.2))
    (hGu : (dualGram U (stationaryPhiU x_int x_bd L_uOm L_uBd)).PosDef)
    (hGm : (dualGram M (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd)).PosDef)
    (hGV : (dualGram (DiagProductRKHS X V_comp)
      (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs)).PosDef)
    (γ : ℝ) (m_obs : Fin N_m → ℝ) (γ_V : ι_V_obs → ℝ) (V_obs : ι_V_obs → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (B : ℝ) :
    IsCompact (stationaryCompactSetC x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd
      φ_V_obs P_red B_red γ m_obs γ_V V_obs β B) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · rw [stationaryCompactSetC_def]
    refine IsClosed.inter ?_ ?_
    · simp only [IsStationaryCptFeasible_def, zPart2_def, ρPart3_def, vPart1_def]
      refine isClosed_eq ((continuous_stationaryNonlinearG hP hB).comp
        (f := fun p :
            (((Fin M_Ω ⊕ Fin M_bd) ⊕ ((Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd))) → ℝ) ×
            ((((Fin M_Ω ⊕ Fin M_bd) ⊕ Fin N_m) ⊕
              ((Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd))) → ℝ) × ℝ ×
            ((((Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd)) ⊕ ι_V_obs) → ℝ) ↦
          ((fun q ↦ p.1 (Sum.inr q)), (fun q ↦ p.2.1 (Sum.inr q)), p.2.2.1,
            (fun q ↦ p.2.2.2 (Sum.inl q)))) ?_) continuous_const
      exact Continuous.prodMk (continuous_pi fun _ ↦ (continuous_apply _).comp continuous_fst)
        (Continuous.prodMk
          (continuous_pi fun _ ↦ (continuous_apply _).comp (continuous_fst.comp continuous_snd))
          (Continuous.prodMk (continuous_fst.comp (continuous_snd.comp continuous_snd))
            (continuous_pi fun _ ↦ (continuous_apply _).comp
              (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
    · rw [stationarySublevelC1_def]
      exact isClosed_le (continuous_stationaryFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm
        L_mBd L_VOm L_VBd φ_V_obs γ m_obs γ_V V_obs β) continuous_const
  · obtain ⟨cu, hcu_pos, hcu⟩ := posDef_inv_coercive hGu
    obtain ⟨cm, hcm_pos, hcm⟩ := posDef_inv_coercive hGm
    obtain ⟨cV, hcV_pos, hcV⟩ := posDef_inv_coercive hGV
    let B₀ : ℝ := max B 0
    let R : ℝ := max (√(B₀ / cu)) (max (√(B₀ / cm)) (max (√B₀) (√(B₀ / cV))))
    rw [Metric.isBounded_iff_subset_closedBall (0 : _)]
    refine ⟨R, fun p hp ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases (mem_stationaryCompactSetC_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p).mp hp with
      ⟨_, hobj⟩
    have hobj₀ : stationaryFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd
        φ_V_obs γ m_obs γ_V V_obs β p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ B₀ := hobj.trans (le_max_left B 0)
    rw [stationaryFinObjective_def] at hobj₀
    have hqu_nn : 0 ≤ cu * ‖p.1‖ ^ 2 := mul_nonneg hcu_pos.le (sq_nonneg _)
    have hqm_nn : 0 ≤ cm * ‖p.2.1‖ ^ 2 := mul_nonneg hcm_pos.le (sq_nonneg _)
    have hqV_nn : 0 ≤ cV * ‖p.2.2.2‖ ^ 2 := mul_nonneg hcV_pos.le (sq_nonneg _)
    have hpen_nn := stationaryDataPenalty_nonneg γ m_obs γ_V V_obs hβ
      (zPart1Om p.1) (ρPart1Om p.2.1) (ρPart2 p.2.1) p.2.2.1 (vPart2 p.2.2.2)
    have hhbar_le := hbar_sq_le_stationaryDataPenalty γ m_obs γ_V V_obs hβ
      (zPart1Om p.1) (ρPart1Om p.2.1) (ρPart2 p.2.1) p.2.2.1 (vPart2 p.2.2.2)
    have hzu := hcu p.1; have hρm := hcm p.2.1; have hvV := hcV p.2.2.2
    have h1 : ‖p.1‖ ≤ √(B₀ / cu) :=
      norm_le_sqrt_div_of_mul_sq_le (norm_nonneg _) hcu_pos (by linarith)
    have h2 : ‖p.2.1‖ ≤ √(B₀ / cm) :=
      norm_le_sqrt_div_of_mul_sq_le (norm_nonneg _) hcm_pos (by linarith)
    have h3 : ‖p.2.2.1‖ ≤ √B₀ := by
      rw [← Real.sqrt_sq (norm_nonneg p.2.2.1)]
      exact Real.sqrt_le_sqrt (by rw [Real.norm_eq_abs, sq_abs]; linarith)
    have h4 : ‖p.2.2.2‖ ≤ √(B₀ / cV) :=
      norm_le_sqrt_div_of_mul_sq_le (norm_nonneg _) hcV_pos (by linarith)
    simp only [Prod.norm_def]
    refine max_le (h1.trans (le_max_left _ _)) (max_le ?_ (max_le ?_ ?_))
    · exact h2.trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact h3.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · exact h4.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

end SublevelCompactness

end CoercivityAndCompactness

/-! ### 2. Finite-Dimensional and Representer Minimizer Existence (`Theorem \ref{exi11}`) -/

section RepresenterExistence

variable {X U M : Type*} {N_v M_Ω M_bd N_m k_uOm k_uBd k_mOm k_mBd k_VOm k_VBd dP dB : ℕ}
  {V_comp : Fin N_v → Type*} {ι_V_obs : Type*} [Fintype ι_V_obs] [DecidableEq ι_V_obs]
  [TopologicalSpace X] [MeasureSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] [RKHS ℝ U X ℝ]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M X ℝ]
  [∀ j, NormedAddCommGroup (V_comp j)] [∀ j, InnerProductSpace ℝ (V_comp j)]
  [∀ j, CompleteSpace (V_comp j)] [∀ j, RKHS ℝ (V_comp j) X ℝ]
  {Ω : Set X}
  {P_op : (X → ℝ) → (X → ℝ) → ℝ → (X → EuclideanSpace ℝ (Fin N_v)) → X → Fin dP → ℝ}
  {B_op : (X → ℝ) → (X → ℝ) → (X → EuclideanSpace ℝ (Fin N_v)) → X → Fin dB → ℝ}
  {L_uOm : X → Fin k_uOm → (U →L[ℝ] ℝ)} {L_uBd : X → Fin k_uBd → (U →L[ℝ] ℝ)}
  {L_mOm : X → Fin k_mOm → (M →L[ℝ] ℝ)} {L_mBd : X → Fin k_mBd → (M →L[ℝ] ℝ)}
  {L_VOm : X → Fin k_VOm → (DiagProductRKHS X V_comp →L[ℝ] ℝ)}
  {L_VBd : X → Fin k_VBd → (DiagProductRKHS X V_comp →L[ℝ] ℝ)}
  {P_red : (Fin k_uOm → ℝ) → (Fin k_mOm → ℝ) → ℝ → (Fin k_VOm → ℝ) → (Fin dP → ℝ)}
  {B_red : (Fin k_uBd → ℝ) → (Fin k_mBd → ℝ) → (Fin k_VBd → ℝ) → (Fin dB → ℝ)}

/-- Existence of a global minimizer `(z^\dagger, \rho^\dagger, \overline{H}^\dagger, v^\dagger)`
of `stationaryFinObjective` over `IsStationaryCptFeasible` when the stationary MFG admits an RKHS
solution and the three dual Gram matrices are positive definite. -/
theorem exists_minimizer_stationaryFinObjective
    (hfac : FactorsViaLinearOps Ω P_op B_op L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd P_red B_red)
    {x_int : Fin M_Ω → X} {x_bd : Fin M_bd → X}
    (hx_int : ∀ i, x_int i ∈ interior Ω) (hx_bd : ∀ j, x_bd j ∈ frontier Ω)
    (φ_m_obs : Fin N_m → (M →L[ℝ] ℝ)) (φ_V_obs : ι_V_obs → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    {u_star : U} {m_star : M} {Hbar_star : ℝ} {V_star : DiagProductRKHS X V_comp}
    (hsol : SolvesStationaryMFG Ω P_op B_op (⇑u_star) (⇑m_star) Hbar_star (⇑V_star))
    (hGu : (dualGram U (stationaryPhiU x_int x_bd L_uOm L_uBd)).PosDef)
    (hGm : (dualGram M (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd)).PosDef)
    (hGV : (dualGram (DiagProductRKHS X V_comp)
      (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs)).PosDef)
    (γ : ℝ) (m_obs : Fin N_m → ℝ) (γ_V : ι_V_obs → ℝ) (V_obs : ι_V_obs → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) :
    ∃ z_dag ρ_dag Hbar_dag v_dag,
      IsStationaryCptFeasible P_red B_red (zPart2 z_dag) (ρPart3 ρ_dag) Hbar_dag
        (vPart1 v_dag) ∧
      ∀ z ρ Hbar v,
        IsStationaryCptFeasible P_red B_red (zPart2 z) (ρPart3 ρ) Hbar (vPart1 v) →
        stationaryFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
            γ m_obs γ_V V_obs β z_dag ρ_dag Hbar_dag v_dag ≤
          stationaryFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
            γ m_obs γ_V V_obs β z ρ Hbar v := by
  let z_star := dualEval U (stationaryPhiU x_int x_bd L_uOm L_uBd) u_star
  let ρ_star := dualEval M (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd) m_star
  let v_star := dualEval (DiagProductRKHS X V_comp)
    (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs) V_star
  let B_star := stationaryFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd
    φ_V_obs γ m_obs γ_V V_obs β z_star ρ_star Hbar_star v_star
  have hfeas_star : IsStationaryCptFeasible P_red B_red (zPart2 z_star) (ρPart3 ρ_star)
      Hbar_star (vPart1 v_star) :=
    (isStationaryOptFeasible_iff_cpt hfac hx_int hx_bd φ_m_obs φ_V_obs
      u_star m_star Hbar_star V_star).mp (solvesStationaryMFG_to_optFeasible hx_int hx_bd hsol)
  let C_set := stationaryCompactSetC x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd
    φ_V_obs P_red B_red γ m_obs γ_V V_obs β B_star
  have hfac_def := hfac; rw [FactorsViaLinearOps_def] at hfac_def
  have hC_cpt : IsCompact C_set :=
    isCompact_stationaryCompactSetC x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd
      φ_V_obs hfac_def.1 hfac_def.2.1 hGu hGm hGV γ m_obs γ_V V_obs hβ B_star
  have hC_ne : C_set.Nonempty := ⟨(z_star, ρ_star, Hbar_star, v_star),
    (mem_stationaryCompactSetC_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨hfeas_star, le_rfl⟩⟩
  obtain ⟨⟨z_dag, ρ_dag, Hbar_dag, v_dag⟩, hdag_mem, hdag_min⟩ := hC_cpt.exists_isMinOn hC_ne
    (continuous_stationaryFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd
      φ_V_obs γ m_obs γ_V V_obs β).continuousOn
  rcases (mem_stationaryCompactSetC_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hdag_mem with
    ⟨hdag_feas, hdag_le_star⟩
  refine ⟨z_dag, ρ_dag, Hbar_dag, v_dag, hdag_feas, fun z ρ Hbar v hfeas ↦ ?_⟩
  by_cases hle : stationaryFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd
      φ_V_obs γ m_obs γ_V V_obs β z ρ Hbar v ≤ B_star
  · exact hdag_min ((mem_stationaryCompactSetC_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (z, ρ, Hbar, v)).mpr ⟨hfeas, hle⟩)
  · push Not at hle; exact hdag_le_star.trans hle.le

/-- Existence of a global minimizer `(u^\dagger, m^\dagger, \overline{H}^\dagger, V^\dagger)` of
`stationaryOptObjective` given by the kernel representer formulas over a minimizer of
`stationaryFinObjective` under positive-definite dual Gram matrices. -/
theorem exists_minimizer_stationaryOptObjective_representer
    (hfac : FactorsViaLinearOps Ω P_op B_op L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd P_red B_red)
    {x_int : Fin M_Ω → X} {x_bd : Fin M_bd → X}
    (hx_int : ∀ i, x_int i ∈ interior Ω) (hx_bd : ∀ j, x_bd j ∈ frontier Ω)
    (φ_m_obs : Fin N_m → (M →L[ℝ] ℝ)) (φ_V_obs : ι_V_obs → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    {u_star : U} {m_star : M} {Hbar_star : ℝ} {V_star : DiagProductRKHS X V_comp}
    (hsol : SolvesStationaryMFG Ω P_op B_op (⇑u_star) (⇑m_star) Hbar_star (⇑V_star))
    (hGu : (dualGram U (stationaryPhiU x_int x_bd L_uOm L_uBd)).PosDef)
    (hGm : (dualGram M (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd)).PosDef)
    (hGV : (dualGram (DiagProductRKHS X V_comp)
      (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs)).PosDef)
    (γ : ℝ) (m_obs : Fin N_m → ℝ) (γ_V : ι_V_obs → ℝ) (V_obs : ι_V_obs → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) :
    ∃ z_dag ρ_dag Hbar_dag v_dag,
      let u_dag := dualInterpolant U (stationaryPhiU x_int x_bd L_uOm L_uBd) z_dag
      let m_dag := dualInterpolant M (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd) ρ_dag
      let V_dag := dualInterpolant (DiagProductRKHS X V_comp)
        (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs) v_dag
      IsStationaryCptFeasible P_red B_red (zPart2 z_dag) (ρPart3 ρ_dag) Hbar_dag
        (vPart1 v_dag) ∧
      (∀ z ρ Hbar v,
        IsStationaryCptFeasible P_red B_red (zPart2 z) (ρPart3 ρ) Hbar (vPart1 v) →
        stationaryFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
            γ m_obs γ_V V_obs β z_dag ρ_dag Hbar_dag v_dag ≤
          stationaryFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
            γ m_obs γ_V V_obs β z ρ Hbar v) ∧
      (∀ x : X, u_dag x =
        dualKerVec U (stationaryPhiU x_int x_bd L_uOm L_uBd) x ⬝ᵥ
          ((dualGram U (stationaryPhiU x_int x_bd L_uOm L_uBd))⁻¹ *ᵥ z_dag)) ∧
      (∀ x : X, m_dag x =
        dualKerVec M (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd) x ⬝ᵥ
          ((dualGram M (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd))⁻¹ *ᵥ ρ_dag)) ∧
      (∀ (x : X) (j : Fin N_v), V_dag x j =
        ∑ p, (dualRep (DiagProductRKHS X V_comp)
          (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs p) x j) *
          ((dualGram (DiagProductRKHS X V_comp)
            (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs))⁻¹ *ᵥ v_dag) p) ∧
      IsStationaryOptFeasible (V_comp := V_comp) P_op B_op x_int x_bd u_dag m_dag Hbar_dag
        V_dag ∧
      ∀ (u : U) (m : M) (Hbar : ℝ) (V : DiagProductRKHS X V_comp),
        IsStationaryOptFeasible (V_comp := V_comp) P_op B_op x_int x_bd u m Hbar V →
        stationaryOptObjective x_int φ_m_obs γ m_obs φ_V_obs γ_V V_obs β
            u_dag m_dag Hbar_dag V_dag ≤
          stationaryOptObjective x_int φ_m_obs γ m_obs φ_V_obs γ_V V_obs β u m Hbar V := by
  obtain ⟨z_dag, ρ_dag, Hbar_dag, v_dag, hfeas_dag, hmin_dag⟩ :=
    exists_minimizer_stationaryFinObjective hfac hx_int hx_bd φ_m_obs φ_V_obs hsol
      hGu hGm hGV γ m_obs γ_V V_obs hβ
  refine ⟨z_dag, ρ_dag, Hbar_dag, v_dag, ?_⟩
  dsimp only
  set u_dag := dualInterpolant U (stationaryPhiU x_int x_bd L_uOm L_uBd) z_dag
  set m_dag := dualInterpolant M (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd) ρ_dag
  set V_dag := dualInterpolant (DiagProductRKHS X V_comp)
    (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs) v_dag
  refine ⟨hfeas_dag, hmin_dag, fun x ↦ dualInterpolant_apply _ _ _ _,
    fun x ↦ dualInterpolant_apply _ _ _ _, fun x j ↦ ?_, ?_, fun u m Hbar V hfeas ↦ ?_⟩
  · let L_ev : DiagProductRKHS X V_comp →L[ℝ] ℝ :=
      (EuclideanSpace.proj j).comp (RKHS.eval (DiagProductRKHS X V_comp) x)
    have hev : ∀ f : DiagProductRKHS X V_comp, f x j = L_ev f := fun f ↦ by simp [L_ev]
    rw [hev V_dag, show V_dag = _ from dualInterpolant_def _ _ _, map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [map_smul, smul_eq_mul, ← hev, mul_comm]
  · rw [isStationaryOptFeasible_iff_cpt hfac hx_int hx_bd φ_m_obs φ_V_obs]
    rwa [dualEval_dualInterpolant hGu, dualEval_dualInterpolant hGm, dualEval_dualInterpolant hGV]
  · have hcpt := (isStationaryOptFeasible_iff_cpt hfac hx_int hx_bd φ_m_obs φ_V_obs u m Hbar V).mp
      hfeas
    calc stationaryOptObjective x_int φ_m_obs γ m_obs φ_V_obs γ_V V_obs β
            u_dag m_dag Hbar_dag V_dag
          = stationaryFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
              γ m_obs γ_V V_obs β z_dag ρ_dag Hbar_dag v_dag :=
            stationaryOptObjective_dualInterpolant_eq x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd
              L_VOm L_VBd φ_V_obs hGu hGm hGV γ m_obs γ_V V_obs β z_dag ρ_dag Hbar_dag v_dag
      _ ≤ stationaryFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
            γ m_obs γ_V V_obs β
            (dualEval U (stationaryPhiU x_int x_bd L_uOm L_uBd) u)
            (dualEval M (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd) m) Hbar
            (dualEval (DiagProductRKHS X V_comp)
              (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs) V) := hmin_dag _ _ _ _ hcpt
      _ ≤ stationaryOptObjective x_int φ_m_obs γ m_obs φ_V_obs γ_V V_obs β u m Hbar V :=
          stationaryFinObjective_eval_le_stationaryOptObjective x_int x_bd φ_m_obs L_uOm L_uBd
            L_mOm L_mBd L_VOm L_VBd φ_V_obs hGu hGm hGV γ m_obs γ_V V_obs β u m Hbar V

end RepresenterExistence

/-! ### 3. Unconditional `dualSubspace` Minimizer and Singular-Gram Counterexample -/

section UnconditionalSubspaceExistence

variable {X U M : Type*} {N_v M_Ω M_bd N_m k_uOm k_uBd k_mOm k_mBd k_VOm k_VBd dP dB : ℕ}
  {V_comp : Fin N_v → Type*} {ι_V_obs : Type*} [Fintype ι_V_obs]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [RKHS ℝ U X ℝ]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [RKHS ℝ M X ℝ]
  [∀ j, NormedAddCommGroup (V_comp j)] [∀ j, InnerProductSpace ℝ (V_comp j)]

private lemma continuous_dualEval_finite {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ : ι → (H →L[ℝ] ℝ)) : Continuous (dualEval H φ) := by
  rw [continuous_pi_iff]; intro i; simpa [dualEval_def] using (φ i).continuous

private lemma continuous_stationaryOptObjective_prod (x_int : Fin M_Ω → X)
    (φ_m_obs : Fin N_m → (M →L[ℝ] ℝ)) (γ : ℝ) (m_obs : Fin N_m → ℝ)
    (φ_V_obs : ι_V_obs → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (γ_V : ι_V_obs → ℝ) (V_obs : ι_V_obs → ℝ) (β : ℝ) :
    Continuous (fun q : U × M × ℝ × DiagProductRKHS X V_comp ↦
      stationaryOptObjective x_int φ_m_obs γ m_obs φ_V_obs γ_V V_obs β
        q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let Q := U × M × ℝ × DiagProductRKHS X V_comp
  simp only [stationaryOptObjective_def]
  have hn1 : Continuous (fun q : Q ↦ ‖q.1‖ ^ 2) := (continuous_norm.comp continuous_fst).pow 2
  have hn2 : Continuous (fun q : Q ↦ ‖q.2.1‖ ^ 2) :=
    (continuous_norm.comp (continuous_fst.comp continuous_snd)).pow 2
  have hn3 : Continuous (fun q : Q ↦ ‖q.2.2.2‖ ^ 2) :=
    (continuous_norm.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).pow 2
  have hmap : Continuous (fun q : Q ↦
      ((fun i ↦ q.1 (x_int i)), (fun i ↦ q.2.1 (x_int i)), dualEval M φ_m_obs q.2.1,
        q.2.2.1, dualEval (DiagProductRKHS X V_comp) φ_V_obs q.2.2.2)) := by
    have hu_cont : Continuous (fun q : Q ↦ fun i ↦ q.1 (x_int i)) := by
      have heq : (fun q : Q ↦ fun i ↦ q.1 (x_int i)) =
          fun q : Q ↦ fun i ↦ RKHS.eval U (x_int i) q.1 := by
        ext q i; rw [RKHS.eval_apply]
      rw [heq]; exact continuous_pi fun i ↦ (RKHS.eval U (x_int i)).continuous.comp continuous_fst
    have hm_cont : Continuous (fun q : Q ↦ fun i ↦ q.2.1 (x_int i)) := by
      have heq : (fun q : Q ↦ fun i ↦ q.2.1 (x_int i)) =
          fun q : Q ↦ fun i ↦ RKHS.eval M (x_int i) q.2.1 := by
        ext q i; rw [RKHS.eval_apply]
      rw [heq]
      exact continuous_pi fun i ↦
        (RKHS.eval M (x_int i)).continuous.comp (continuous_fst.comp continuous_snd)
    exact Continuous.prodMk hu_cont (Continuous.prodMk hm_cont
      (Continuous.prodMk
        ((continuous_dualEval_finite φ_m_obs).comp (continuous_fst.comp continuous_snd))
        (Continuous.prodMk (continuous_fst.comp (continuous_snd.comp continuous_snd))
          ((continuous_dualEval_finite φ_V_obs).comp
            (continuous_snd.comp (continuous_snd.comp continuous_snd))))))
  exact ((hn1.add hn2).add hn3).add
    ((continuous_stationaryDataPenalty γ m_obs γ_V V_obs β).comp hmap)

variable [TopologicalSpace X] [MeasureSpace X] [CompleteSpace U] [CompleteSpace M]
  [∀ j, CompleteSpace (V_comp j)] [∀ j, RKHS ℝ (V_comp j) X ℝ]

/-- Unconditional existence of a global minimizer `(u^\dagger, m^\dagger, \overline{H}^\dagger,`
`V^\dagger)` of `stationaryOptObjective` lying in the finite-dimensional Riesz spans
`dualSubspace` without assuming positive definiteness or linear independence of the dual Gram
matrices. -/
theorem exists_minimizer_stationaryOptObjective_dualSubspace
    {Ω : Set X}
    {P_op : (X → ℝ) → (X → ℝ) → ℝ → (X → EuclideanSpace ℝ (Fin N_v)) → X → Fin dP → ℝ}
    {B_op : (X → ℝ) → (X → ℝ) → (X → EuclideanSpace ℝ (Fin N_v)) → X → Fin dB → ℝ}
    {L_uOm : X → Fin k_uOm → (U →L[ℝ] ℝ)} {L_uBd : X → Fin k_uBd → (U →L[ℝ] ℝ)}
    {L_mOm : X → Fin k_mOm → (M →L[ℝ] ℝ)} {L_mBd : X → Fin k_mBd → (M →L[ℝ] ℝ)}
    {L_VOm : X → Fin k_VOm → (DiagProductRKHS X V_comp →L[ℝ] ℝ)}
    {L_VBd : X → Fin k_VBd → (DiagProductRKHS X V_comp →L[ℝ] ℝ)}
    {P_red : (Fin k_uOm → ℝ) → (Fin k_mOm → ℝ) → ℝ → (Fin k_VOm → ℝ) → (Fin dP → ℝ)}
    {B_red : (Fin k_uBd → ℝ) → (Fin k_mBd → ℝ) → (Fin k_VBd → ℝ) → (Fin dB → ℝ)}
    (hfac : FactorsViaLinearOps Ω P_op B_op L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd P_red B_red)
    {x_int : Fin M_Ω → X} {x_bd : Fin M_bd → X}
    (hx_int : ∀ i, x_int i ∈ interior Ω) (hx_bd : ∀ j, x_bd j ∈ frontier Ω)
    (φ_m_obs : Fin N_m → (M →L[ℝ] ℝ)) (φ_V_obs : ι_V_obs → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    {u_star : U} {m_star : M} {Hbar_star : ℝ} {V_star : DiagProductRKHS X V_comp}
    (hsol : SolvesStationaryMFG Ω P_op B_op (⇑u_star) (⇑m_star) Hbar_star (⇑V_star))
    (γ : ℝ) (m_obs : Fin N_m → ℝ) (γ_V : ι_V_obs → ℝ) (V_obs : ι_V_obs → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (u_dag : U) (m_dag : M) (Hbar_dag : ℝ) (V_dag : DiagProductRKHS X V_comp),
      u_dag ∈ dualSubspace U (stationaryPhiU x_int x_bd L_uOm L_uBd) ∧
      m_dag ∈ dualSubspace M (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd) ∧
      V_dag ∈ dualSubspace (DiagProductRKHS X V_comp)
        (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs) ∧
      IsStationaryOptFeasible (V_comp := V_comp) P_op B_op x_int x_bd u_dag m_dag Hbar_dag
        V_dag ∧
      ∀ (u : U) (m : M) (Hbar : ℝ) (V : DiagProductRKHS X V_comp),
        IsStationaryOptFeasible (V_comp := V_comp) P_op B_op x_int x_bd u m Hbar V →
        stationaryOptObjective x_int φ_m_obs γ m_obs φ_V_obs γ_V V_obs β
            u_dag m_dag Hbar_dag V_dag ≤
          stationaryOptObjective x_int φ_m_obs γ m_obs φ_V_obs γ_V V_obs β u m Hbar V := by
  let φU := stationaryPhiU x_int x_bd L_uOm L_uBd
  let φM := stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd
  let φV := stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs
  let SU := dualSubspace U φU; let SM := dualSubspace M φM
  let SV := dualSubspace (DiagProductRKHS X V_comp) φV
  have hproj_feas_le : ∀ (u : U) (m : M) (Hbar : ℝ) (V : DiagProductRKHS X V_comp),
      (IsStationaryOptFeasible (V_comp := V_comp) P_op B_op x_int x_bd u m Hbar V ↔
        IsStationaryOptFeasible (V_comp := V_comp) P_op B_op x_int x_bd
          (SU.starProjection u) (SM.starProjection m) Hbar (SV.starProjection V)) ∧
      stationaryOptObjective x_int φ_m_obs γ m_obs φ_V_obs γ_V V_obs β
          (SU.starProjection u) (SM.starProjection m) Hbar (SV.starProjection V) ≤
        stationaryOptObjective x_int φ_m_obs γ m_obs φ_V_obs γ_V V_obs β u m Hbar V := by
    intro u m Hbar V
    have hevU := dualEval_starProjection φU u
    have hevM := dualEval_starProjection φM m
    have hevV := dualEval_starProjection φV V
    constructor
    · rw [isStationaryOptFeasible_iff_cpt hfac hx_int hx_bd φ_m_obs φ_V_obs u m Hbar V,
        isStationaryOptFeasible_iff_cpt hfac hx_int hx_bd φ_m_obs φ_V_obs
          (SU.starProjection u) (SM.starProjection m) Hbar (SV.starProjection V)]
      change IsStationaryCptFeasible P_red B_red (zPart2 (dualEval U φU u))
          (ρPart3 (dualEval M φM m)) Hbar
          (vPart1 (dualEval (DiagProductRKHS X V_comp) φV V)) ↔
        IsStationaryCptFeasible P_red B_red (zPart2 (dualEval U φU (SU.starProjection u)))
          (ρPart3 (dualEval M φM (SM.starProjection m))) Hbar
          (vPart1 (dualEval (DiagProductRKHS X V_comp) φV (SV.starProjection V)))
      rw [hevU, hevM, hevV]
    · rw [stationaryOptObjective_def, stationaryOptObjective_def]
      have hu_int : (fun i ↦ (SU.starProjection u) (x_int i)) = fun i ↦ u (x_int i) := by
        rw [← zPart1Om_dualEval x_int x_bd L_uOm L_uBd, ← zPart1Om_dualEval x_int x_bd L_uOm L_uBd]
        exact congrArg zPart1Om hevU
      have hm_int : (fun i ↦ (SM.starProjection m) (x_int i)) = fun i ↦ m (x_int i) := by
        rw [← ρPart1Om_dualEval x_int x_bd φ_m_obs L_mOm L_mBd,
          ← ρPart1Om_dualEval x_int x_bd φ_m_obs L_mOm L_mBd]
        exact congrArg ρPart1Om hevM
      have hm_obs : dualEval M φ_m_obs (SM.starProjection m) = dualEval M φ_m_obs m := by
        rw [← ρPart2_dualEval x_int x_bd φ_m_obs L_mOm L_mBd,
          ← ρPart2_dualEval x_int x_bd φ_m_obs L_mOm L_mBd]
        exact congrArg ρPart2 hevM
      have hV_obs : dualEval (DiagProductRKHS X V_comp) φ_V_obs (SV.starProjection V) =
          dualEval (DiagProductRKHS X V_comp) φ_V_obs V := by
        rw [← vPart2_dualEval x_int x_bd L_VOm L_VBd φ_V_obs,
          ← vPart2_dualEval x_int x_bd L_VOm L_VBd φ_V_obs]
        exact congrArg vPart2 hevV
      rw [hu_int, hm_int, hm_obs, hV_obs]
      have hnu := norm_sq_le_of_dualEval_eq (Submodule.starProjection_apply_mem _ _) hevU rfl
      have hnm := norm_sq_le_of_dualEval_eq (Submodule.starProjection_apply_mem _ _) hevM rfl
      have hnV := norm_sq_le_of_dualEval_eq (Submodule.starProjection_apply_mem _ _) hevV rfl
      linarith
  let W := ↥SU × ↥SM × ℝ × ↥SV
  have : ProperSpace ↥SU := FiniteDimensional.proper ℝ ↥SU
  have : ProperSpace ↥SM := FiniteDimensional.proper ℝ ↥SM
  have : ProperSpace ↥SV := FiniteDimensional.proper ℝ ↥SV
  let emb : W → U × M × ℝ × DiagProductRKHS X V_comp :=
    fun w ↦ (w.1.1, w.2.1.1, w.2.2.1, w.2.2.2.1)
  have hemb_cont : Continuous emb :=
    Continuous.prodMk (continuous_subtype_val.comp continuous_fst)
      (Continuous.prodMk (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
        (Continuous.prodMk (continuous_fst.comp (continuous_snd.comp continuous_snd))
          (continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
  let objW : W → ℝ := fun w ↦ stationaryOptObjective x_int φ_m_obs γ m_obs φ_V_obs γ_V V_obs β
    w.1.1 w.2.1.1 w.2.2.1 w.2.2.2.1
  have hobjW_cont : Continuous objW :=
    (continuous_stationaryOptObjective_prod x_int φ_m_obs γ m_obs φ_V_obs γ_V V_obs β).comp
      hemb_cont
  let w_star : W :=
    (⟨SU.starProjection u_star, Submodule.starProjection_apply_mem _ _⟩,
     ⟨SM.starProjection m_star, Submodule.starProjection_apply_mem _ _⟩, Hbar_star,
     ⟨SV.starProjection V_star, Submodule.starProjection_apply_mem _ _⟩)
  have hw_star_feas : IsStationaryOptFeasible (V_comp := V_comp) P_op B_op x_int x_bd
      w_star.1.1 w_star.2.1.1 w_star.2.2.1 w_star.2.2.2.1 :=
    (hproj_feas_le u_star m_star Hbar_star V_star).1.mp
      (solvesStationaryMFG_to_optFeasible hx_int hx_bd hsol)
  let B₀ : ℝ := objW w_star
  let K : Set W := {w : W | IsStationaryOptFeasible (V_comp := V_comp) P_op B_op x_int x_bd
      w.1.1 w.2.1.1 w.2.2.1 w.2.2.2.1 ∧ objW w ≤ B₀}
  have hfac_def := hfac; rw [FactorsViaLinearOps_def] at hfac_def
  have hK_closed : IsClosed K := by
    have hK_eq : K = {w : W | stationaryNonlinearG P_red B_red
        (zPart2 (dualEval U φU w.1.1)) (ρPart3 (dualEval M φM w.2.1.1)) w.2.2.1
        (vPart1 (dualEval (DiagProductRKHS X V_comp) φV w.2.2.2.1)) = 0} ∩
        {w : W | objW w ≤ B₀} := by
      ext w
      change (IsStationaryOptFeasible (V_comp := V_comp) P_op B_op x_int x_bd
          w.1.1 w.2.1.1 w.2.2.1 w.2.2.2.1 ∧ objW w ≤ B₀) ↔
        stationaryNonlinearG P_red B_red (zPart2 (dualEval U φU w.1.1))
          (ρPart3 (dualEval M φM w.2.1.1)) w.2.2.1
          (vPart1 (dualEval (DiagProductRKHS X V_comp) φV w.2.2.2.1)) = 0 ∧ objW w ≤ B₀
      rw [isStationaryOptFeasible_iff_cpt hfac hx_int hx_bd φ_m_obs φ_V_obs
        w.1.1 w.2.1.1 w.2.2.1 w.2.2.2.1, IsStationaryCptFeasible_def]
    rw [hK_eq]
    refine IsClosed.inter ?_ (isClosed_le hobjW_cont continuous_const)
    simp only [zPart2_def, ρPart3_def, vPart1_def]
    refine isClosed_eq ((continuous_stationaryNonlinearG hfac_def.1 hfac_def.2.1).comp
      (f := fun w : W ↦
        ((fun p ↦ dualEval U φU w.1.1 (Sum.inr p)), (fun p ↦ dualEval M φM w.2.1.1 (Sum.inr p)),
         w.2.2.1, (fun p ↦ dualEval (DiagProductRKHS X V_comp) φV w.2.2.2.1 (Sum.inl p)))) ?_)
      continuous_const
    exact Continuous.prodMk
      (continuous_pi fun _ ↦ ((continuous_apply _).comp (continuous_dualEval_finite φU)).comp
        (continuous_subtype_val.comp continuous_fst))
      (Continuous.prodMk
        (continuous_pi fun _ ↦ ((continuous_apply _).comp (continuous_dualEval_finite φM)).comp
          (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))
        (Continuous.prodMk (continuous_fst.comp (continuous_snd.comp continuous_snd))
          (continuous_pi fun _ ↦ ((continuous_apply _).comp (continuous_dualEval_finite φV)).comp
            (continuous_subtype_val.comp
              (continuous_snd.comp (continuous_snd.comp continuous_snd))))))
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : W)]
    refine ⟨√B₀, fun w hw ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hw_le : objW w ≤ B₀ := hw.2
    dsimp only [objW] at hw_le; rw [stationaryOptObjective_def] at hw_le
    have hpen_nn := stationaryDataPenalty_nonneg γ m_obs γ_V V_obs hβ
      (fun i ↦ w.1.1 (x_int i)) (fun i ↦ w.2.1.1 (x_int i))
      (dualEval M φ_m_obs w.2.1.1) w.2.2.1
      (dualEval (DiagProductRKHS X V_comp) φ_V_obs w.2.2.2.1)
    have hhbar_le := hbar_sq_le_stationaryDataPenalty γ m_obs γ_V V_obs hβ
      (fun i ↦ w.1.1 (x_int i)) (fun i ↦ w.2.1.1 (x_int i))
      (dualEval M φ_m_obs w.2.1.1) w.2.2.1
      (dualEval (DiagProductRKHS X V_comp) φ_V_obs w.2.2.2.1)
    have hsq_le : ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ B₀ → x ≤ √B₀ := fun x hx h ↦ by
      rw [← Real.sqrt_sq hx]; exact Real.sqrt_le_sqrt h
    have h1 : ‖w.1‖ ≤ √B₀ := hsq_le ‖w.1.1‖ (norm_nonneg _)
      (by linarith [sq_nonneg ‖w.2.1.1‖, sq_nonneg ‖w.2.2.2.1‖])
    have h2 : ‖w.2.1‖ ≤ √B₀ := hsq_le ‖w.2.1.1‖ (norm_nonneg _)
      (by linarith [sq_nonneg ‖w.1.1‖, sq_nonneg ‖w.2.2.2.1‖])
    have h3 : ‖w.2.2.1‖ ≤ √B₀ := hsq_le ‖w.2.2.1‖ (norm_nonneg _)
      (by rw [Real.norm_eq_abs, sq_abs]
          linarith [sq_nonneg ‖w.1.1‖, sq_nonneg ‖w.2.1.1‖, sq_nonneg ‖w.2.2.2.1‖])
    have h4 : ‖w.2.2.2‖ ≤ √B₀ := hsq_le ‖w.2.2.2.1‖ (norm_nonneg _)
      (by linarith [sq_nonneg ‖w.1.1‖, sq_nonneg ‖w.2.1.1‖])
    change max ‖w.1‖ (max ‖w.2.1‖ (max ‖w.2.2.1‖ ‖w.2.2.2‖)) ≤ √B₀
    exact max_le h1 (max_le h2 (max_le h3 h4))
  obtain ⟨w_dag, hw_dag_mem, hw_dag_min⟩ :=
    (Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd).exists_isMinOn
      ⟨w_star, hw_star_feas, le_rfl⟩ hobjW_cont.continuousOn
  refine ⟨w_dag.1.1, w_dag.2.1.1, w_dag.2.2.1, w_dag.2.2.2.1,
    w_dag.1.2, w_dag.2.1.2, w_dag.2.2.2.2, hw_dag_mem.1, fun u m Hbar V hfeas ↦ ?_⟩
  let w_p : W :=
    (⟨SU.starProjection u, Submodule.starProjection_apply_mem _ _⟩,
     ⟨SM.starProjection m, Submodule.starProjection_apply_mem _ _⟩, Hbar,
     ⟨SV.starProjection V, Submodule.starProjection_apply_mem _ _⟩)
  have hw_p_feas : IsStationaryOptFeasible (V_comp := V_comp) P_op B_op x_int x_bd
      w_p.1.1 w_p.2.1.1 w_p.2.2.1 w_p.2.2.2.1 := (hproj_feas_le u m Hbar V).1.mp hfeas
  have hw_p_le : objW w_p ≤
      stationaryOptObjective x_int φ_m_obs γ m_obs φ_V_obs γ_V V_obs β u m Hbar V :=
    (hproj_feas_le u m Hbar V).2
  by_cases hle : objW w_p ≤ B₀
  · exact (hw_dag_min ⟨hw_p_feas, hle⟩).trans hw_p_le
  · push Not at hle; exact (hw_dag_mem.2.trans hle.le).trans hw_p_le

end UnconditionalSubspaceExistence

section SingularGramCounterexample

private lemma matern_setIntegral_Ioo_pos :
    let hν : (0 : ℝ) < 1 / 2 := by norm_num
    let ha : (0 : ℝ) < 1 := by norm_num
    0 < ∫ x in Set.Ioo (-1 : ℝ) 1, Real.maternKerElem (E := ℝ) hν ha 0 x := by
  intro hν ha
  have hcont : Continuous (fun x : ℝ ↦ Real.maternKerElem (E := ℝ) hν ha 0 x) := by
    have heq : (fun x : ℝ ↦ Real.maternKerElem (E := ℝ) hν ha 0 x) =
        fun x : ℝ ↦ Real.maternCorrelation (1 / 2) 1 (x - (0 : ℝ)) := by
      ext x; exact Real.maternKerElem_apply hν ha 0 x
    rw [heq]
    exact (Real.continuous_maternCorrelation hν ha).comp (continuous_id.sub continuous_const)
  have hint : IntegrableOn (fun x : ℝ ↦ Real.maternKerElem (E := ℝ) hν ha 0 x)
      (Set.Ioo (-1 : ℝ) 1) :=
    (hcont.integrableOn_Icc (a := (-1 : ℝ)) (b := 1)).mono_set Set.Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      fun x : ℝ ↦ Real.maternKerElem (E := ℝ) hν ha 0 x :=
    Filter.Eventually.of_forall fun x ↦ by
      change 0 ≤ Real.maternKerElem (E := ℝ) hν ha 0 x
      rw [Real.maternKerElem_apply]
      exact (Real.maternCorrelation_pos hν ha (x - 0)).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsupp : Function.support (fun x : ℝ ↦ Real.maternKerElem (E := ℝ) hν ha 0 x) ∩
      Set.Ioo (-1 : ℝ) 1 = Set.Ioo (-1 : ℝ) 1 := by
    ext x
    simp only [Set.mem_inter_iff, Function.mem_support, Real.maternKerElem_apply]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(Real.maternCorrelation_pos hν ha (x - 0)).ne', h⟩⟩
  rw [hsupp, Real.volume_Ioo]; norm_num

/-- Concrete intended-domain counterexample on `Real.MaternRKHS ℝ` showing that when an observation
functional coincides with an interior collocation point (`0 ∈ (-1, 1)`), the stationary MFG
`SolvesStationaryMFG` and `FactorsViaLinearOps` hypotheses hold and
`exists_minimizer_stationaryOptObjective_dualSubspace` yields a global minimizer, yet
`dualGram` for `stationaryPhiM` is singular, its nonsingular inverse vanishes, and NO latent vector
`\rho` can make `dualInterpolant` collocation-feasible. -/
theorem counterexample_representer_singular_dualGram :
    let hν : (0 : ℝ) < 1 / 2 := by norm_num
    let ha : (0 : ℝ) < 1 := by norm_num
    let H := Real.MaternRKHS ℝ hν ha
    let V_comp : Fin 1 → Type := fun _ ↦ H
    let Ω : Set ℝ := Set.Ioo (-1 : ℝ) 1
    let k₀ : H := Real.maternKerElem hν ha 0
    let I₀ : ℝ := ∫ x in Ω, k₀ x
    let m_star : H := I₀⁻¹ • k₀
    let V_star : DiagProductRKHS ℝ V_comp := ⟨WithLp.toLp 2 fun _ ↦ m_star⟩
    let P_op : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → (ℝ → EuclideanSpace ℝ (Fin 1)) → ℝ → Fin 1 → ℝ :=
      fun _ m Hbar V x _ ↦ m x - V x 0 - Hbar
    let B_op : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → EuclideanSpace ℝ (Fin 1)) → ℝ → Fin 0 → ℝ :=
      fun _ _ _ _ ↦ Fin.elim0
    let x_int : Fin 1 → ℝ := fun _ ↦ 0
    let x_bd : Fin 0 → ℝ := Fin.elim0
    let φ_m_obs : Fin 1 → (H →L[ℝ] ℝ) := fun _ ↦ RKHS.eval H 0
    let L_uOm : ℝ → Fin 0 → (H →L[ℝ] ℝ) := fun _ ↦ Fin.elim0
    let L_uBd : ℝ → Fin 0 → (H →L[ℝ] ℝ) := fun _ ↦ Fin.elim0
    let L_mOm : ℝ → Fin 1 → (H →L[ℝ] ℝ) := fun x _ ↦ RKHS.eval H x
    let L_mBd : ℝ → Fin 0 → (H →L[ℝ] ℝ) := fun _ ↦ Fin.elim0
    let L_VOm : ℝ → Fin 1 → (DiagProductRKHS ℝ V_comp →L[ℝ] ℝ) :=
      fun x _ ↦ (EuclideanSpace.proj (0 : Fin 1)).comp (RKHS.eval (DiagProductRKHS ℝ V_comp) x)
    let L_VBd : ℝ → Fin 0 → (DiagProductRKHS ℝ V_comp →L[ℝ] ℝ) := fun _ ↦ Fin.elim0
    let φ_V_obs : Fin 0 → (DiagProductRKHS ℝ V_comp →L[ℝ] ℝ) := Fin.elim0
    let P_red : (Fin 0 → ℝ) → (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
      fun _ rm Hbar rv _ ↦ rm 0 - rv 0 - Hbar
    let B_red : (Fin 0 → ℝ) → (Fin 0 → ℝ) → (Fin 0 → ℝ) → (Fin 0 → ℝ) :=
      fun _ _ _ ↦ Fin.elim0
    SolvesStationaryMFG Ω P_op B_op (⇑(0 : H)) (⇑m_star) 0 (⇑V_star) ∧
      FactorsViaLinearOps Ω P_op B_op L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd P_red B_red ∧
      (∀ i, x_int i ∈ interior Ω) ∧
      (∀ j, x_bd j ∈ frontier Ω) ∧
      (∃ (u_dag : H) (m_dag : H) (Hbar_dag : ℝ) (V_dag : DiagProductRKHS ℝ V_comp),
        m_dag ∈ dualSubspace H (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd) ∧
        IsStationaryOptFeasible (V_comp := V_comp) P_op B_op x_int x_bd u_dag m_dag Hbar_dag
          V_dag ∧
        ∀ (u : H) (m : H) (Hbar : ℝ) (V : DiagProductRKHS ℝ V_comp),
          IsStationaryOptFeasible (V_comp := V_comp) P_op B_op x_int x_bd u m Hbar V →
          stationaryOptObjective x_int φ_m_obs 1 0 φ_V_obs Fin.elim0 Fin.elim0 1
              u_dag m_dag Hbar_dag V_dag ≤
            stationaryOptObjective x_int φ_m_obs 1 0 φ_V_obs Fin.elim0 Fin.elim0 1
              u m Hbar V) ∧
      ¬ (dualGram H (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd)).PosDef ∧
      (dualGram H (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd))⁻¹ = 0 ∧
      (∀ ρ : (((Fin 1 ⊕ Fin 0) ⊕ Fin 1) ⊕ ((Fin 1 × Fin 1) ⊕ (Fin 0 × Fin 0))) → ℝ,
        dualInterpolant H (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd) ρ = 0) ∧
      ¬ ∃ ρ : (((Fin 1 ⊕ Fin 0) ⊕ Fin 1) ⊕ ((Fin 1 × Fin 1) ⊕ (Fin 0 × Fin 0))) → ℝ,
        IsStationaryOptFeasible (V_comp := V_comp) P_op B_op x_int x_bd (0 : H)
          (dualInterpolant H (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd) ρ) 0 V_star := by
  intro hν ha H V_comp Ω k₀ I₀ m_star V_star P_op B_op x_int x_bd φ_m_obs
    L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs P_red B_red
  have hI₀_pos : 0 < I₀ := matern_setIntegral_Ioo_pos
  have hm_apply : ∀ x : ℝ, m_star x = I₀⁻¹ * k₀ x := fun x ↦ by
    rw [← RKHS.eval_apply]; change RKHS.eval H x (I₀⁻¹ • k₀) = I₀⁻¹ * k₀ x
    rw [map_smul, RKHS.eval_apply, smul_eq_mul]
  have hV_apply : ∀ x : ℝ, V_star x 0 = m_star x := fun x ↦
    DiagProductRKHS.coe_apply_coord V_star x 0
  have hm0_pos : 0 < m_star 0 := by
    rw [hm_apply 0, show k₀ 0 = 1 by
      dsimp [k₀]; rw [Real.maternKerElem_apply, sub_self, Real.maternCorrelation_zero], mul_one]
    exact inv_pos.mpr hI₀_pos
  have hsol : SolvesStationaryMFG Ω P_op B_op (⇑(0 : H)) (⇑m_star) 0 (⇑V_star) := by
    rw [SolvesStationaryMFG_iff]
    refine ⟨fun x _ ↦ by ext a; simp only [P_op, hV_apply, sub_self, sub_zero, Pi.zero_apply],
      fun _ _ ↦ by ext a; exact Fin.elim0 a, ?_, ?_⟩
    · rw [show (⇑(0 : H) : ℝ → ℝ) = fun _ ↦ 0 from
        funext fun x ↦ by rw [← RKHS.eval_apply, map_zero]]
      simp
    · rw [show (⇑m_star : ℝ → ℝ) = fun x ↦ I₀⁻¹ * k₀ x from funext hm_apply, integral_const_mul]
      exact inv_mul_cancel₀ hI₀_pos.ne'
  have hfac : FactorsViaLinearOps Ω P_op B_op L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd P_red B_red := by
    rw [FactorsViaLinearOps_def]
    refine ⟨?_, continuous_pi fun a ↦ Fin.elim0 a, fun _ _ _ _ _ _ ↦ by
      ext a; simp [P_op, P_red, L_mOm, L_VOm], fun _ _ _ _ _ ↦ by ext a; exact Fin.elim0 a⟩
    change Continuous (fun p : (Fin 0 → ℝ) × (Fin 1 → ℝ) × ℝ × (Fin 1 → ℝ) ↦
      fun _ : Fin 1 ↦ p.2.1 0 - p.2.2.2 0 - p.2.2.1)
    fun_prop
  have hx_int : ∀ i, x_int i ∈ interior Ω := fun _ ↦ by
    dsimp [x_int, Ω]; rw [interior_Ioo]; constructor <;> norm_num
  have hx_bd : ∀ j, x_bd j ∈ frontier Ω := fun j ↦ Fin.elim0 j
  have hex_sub : ∃ (u_dag : H) (m_dag : H) (Hbar_dag : ℝ) (V_dag : DiagProductRKHS ℝ V_comp),
      m_dag ∈ dualSubspace H (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd) ∧
      IsStationaryOptFeasible (V_comp := V_comp) P_op B_op x_int x_bd u_dag m_dag Hbar_dag
        V_dag ∧
      ∀ (u : H) (m : H) (Hbar : ℝ) (V : DiagProductRKHS ℝ V_comp),
        IsStationaryOptFeasible (V_comp := V_comp) P_op B_op x_int x_bd u m Hbar V →
        stationaryOptObjective x_int φ_m_obs 1 0 φ_V_obs Fin.elim0 Fin.elim0 1
            u_dag m_dag Hbar_dag V_dag ≤
          stationaryOptObjective x_int φ_m_obs 1 0 φ_V_obs Fin.elim0 Fin.elim0 1 u m Hbar V := by
    obtain ⟨u_d, m_d, H_d, V_d, _, hm_mem, _, hfeas, hmin⟩ :=
      exists_minimizer_stationaryOptObjective_dualSubspace hfac hx_int hx_bd φ_m_obs φ_V_obs
        hsol 1 0 Fin.elim0 Fin.elim0 zero_le_one
    exact ⟨u_d, m_d, H_d, V_d, hm_mem, hfeas, hmin⟩
  let φM := stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd
  let idx₁ : ((Fin 1 ⊕ Fin 0) ⊕ Fin 1) ⊕ ((Fin 1 × Fin 1) ⊕ (Fin 0 × Fin 0)) :=
    Sum.inl (Sum.inl (Sum.inl 0))
  let idx₂ : ((Fin 1 ⊕ Fin 0) ⊕ Fin 1) ⊕ ((Fin 1 × Fin 1) ⊕ (Fin 0 × Fin 0)) := Sum.inl (Sum.inr 0)
  have hφ_eq : φM idx₁ = φM idx₂ := by
    dsimp [φM, idx₁, idx₂]; rw [stationaryPhiM_def]; simp [x_int, φ_m_obs]
  have hdet0 : (dualGram H φM).det = 0 :=
    Matrix.det_zero_of_row_eq (by decide : idx₁ ≠ idx₂)
      (by ext j; simp only [dualGram_apply, hφ_eq])
  have hnot_pd : ¬ (dualGram H φM).PosDef := fun hpd ↦ by
    have hpos := hpd.det_pos; rw [hdet0] at hpos; exact lt_irrefl 0 hpos
  have hinv0 : (dualGram H φM)⁻¹ = 0 :=
    Matrix.nonsing_inv_apply_not_isUnit _ (by rw [hdet0]; exact not_isUnit_zero)
  have hinterp0 : ∀ ρ, dualInterpolant H φM ρ = 0 := fun ρ ↦ by
    rw [dualInterpolant_def, hinv0]; simp
  have hnot_feas : ¬ ∃ ρ, IsStationaryOptFeasible (V_comp := V_comp) P_op B_op x_int x_bd (0 : H)
      (dualInterpolant H φM ρ) 0 V_star := by
    rintro ⟨ρ, hfeas⟩
    rw [IsStationaryOptFeasible_iff] at hfeas
    have h0 := congrFun (hfeas.1 0) 0
    rw [hinterp0 ρ] at h0
    have hzero : (0 : H) 0 = 0 := by rw [← RKHS.eval_apply, map_zero]
    simp only [P_op, x_int, hzero, hV_apply, sub_zero, zero_sub, Pi.zero_apply, neg_eq_zero] at h0
    linarith
  exact ⟨hsol, hfac, hx_int, hx_bd, hex_sub, hnot_pd, hinv0, hinterp0, hnot_feas⟩

end SingularGramCounterexample

/-! ### 4. Probabilistic Perspective (`Subsection \ref{sub:probpersp}`, `main.tex:654-677`) -/

section ProbabilisticPerspective

private lemma matrix_one_inv {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (1 : Matrix ι ι ℝ)⁻¹ = 1 := by
  have h := Matrix.mul_nonsing_inv (1 : Matrix ι ι ℝ) (by simp)
  rw [Matrix.one_mul] at h
  exact h

private lemma neg_log_multivariateGaussianPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : ι → ℝ) :
    -Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 x)) =
      (1 / 2 : ℝ) * (x ⬝ᵥ (S⁻¹ *ᵥ x)) +
        ((Fintype.card ι : ℝ) / 2) * Real.log (2 * π) + (1 / 2 : ℝ) * Real.log S.det := by
  have hdet : 0 < S.det := hS.det_pos
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hp1 : (0 : ℝ) < (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) := Real.rpow_pos_of_pos h2pi _
  have hp2 : (0 : ℝ) < S.det ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hdet _
  have hinner : ⟪WithLp.toLp 2 x - (0 : EuclideanSpace ℝ ι),
      S⁻¹.toEuclideanLin (WithLp.toLp 2 x - 0)⟫_ℝ = x ⬝ᵥ (S⁻¹ *ᵥ x) := by
    rw [sub_zero, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      PiLp.inner_apply, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [hinner, Real.log_mul (mul_pos hp1 hp2).ne' (Real.exp_pos _).ne',
    Real.log_mul hp1.ne' hp2.ne', Real.log_rpow h2pi, Real.log_rpow hdet, Real.log_exp]
  ring

private lemma neg_log_stdGaussianPDFReal (Hbar : ℝ) :
    -Real.log (ProbabilityTheory.gaussianPDFReal 0 1 Hbar) =
      (1 / 2 : ℝ) * Hbar ^ 2 + (1 / 2 : ℝ) * Real.log (2 * π) := by
  rw [ProbabilityTheory.gaussianPDFReal_def]
  dsimp only
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hsqrt : (0 : ℝ) < √(2 * π) := Real.sqrt_pos.mpr h2pi
  rw [NNReal.coe_one, mul_one, mul_one, sub_zero,
    Real.log_mul (inv_pos.mpr hsqrt).ne' (Real.exp_pos _).ne',
    Real.log_inv, Real.log_sqrt h2pi.le, Real.log_exp]
  ring

section StationaryNLL

variable {X U M : Type*} {N_v M_Ω M_bd N_m k_uOm k_uBd k_mOm k_mBd k_VOm k_VBd : ℕ}
  {V_comp : Fin N_v → Type*} {ι_V_obs : Type*} [Fintype ι_V_obs] [DecidableEq ι_V_obs]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] [RKHS ℝ U X ℝ]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M X ℝ]
  [∀ j, NormedAddCommGroup (V_comp j)] [∀ j, InnerProductSpace ℝ (V_comp j)]
  [∀ j, CompleteSpace (V_comp j)]
  (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X) (φ_m_obs : Fin N_m → (M →L[ℝ] ℝ))
  (L_uOm : X → Fin k_uOm → (U →L[ℝ] ℝ)) (L_uBd : X → Fin k_uBd → (U →L[ℝ] ℝ))
  (L_mOm : X → Fin k_mOm → (M →L[ℝ] ℝ)) (L_mBd : X → Fin k_mBd → (M →L[ℝ] ℝ))
  (L_VOm : X → Fin k_VOm → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
  (L_VBd : X → Fin k_VBd → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
  (φ_V_obs : ι_V_obs → (DiagProductRKHS X V_comp →L[ℝ] ℝ))

/-- Negative log-likelihood objective for the stationary MFG GP inverse problem with prior
densities `z ~ N(0, K_u)`, `\rho ~ N(0, K_m)`, `\overline{H} ~ N(0, 1)`, `v ~ N(0, K_V)`,
standardized observation noise densities `\gamma^{-1}(\rho^{(2)} - m^o) ~ N(0, I)` and
`\Sigma^{-1}(v^{(2)} - V^o) ~ N(0, I)`, and discretized mean-constraint weight `β_NLL`. -/
def stationaryNegLogLikelihood (γ : ℝ) (m_obs : Fin N_m → ℝ) (γ_V : ι_V_obs → ℝ)
    (V_obs : ι_V_obs → ℝ) (β_NLL : ℝ)
    (z : ((Fin M_Ω ⊕ Fin M_bd) ⊕ ((Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd))) → ℝ)
    (ρ : (((Fin M_Ω ⊕ Fin M_bd) ⊕ Fin N_m) ⊕
      ((Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd))) → ℝ)
    (Hbar : ℝ)
    (v : (((Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd)) ⊕ ι_V_obs) → ℝ) : ℝ :=
  -Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0
      (dualGram U (stationaryPhiU x_int x_bd L_uOm L_uBd)) (WithLp.toLp 2 z)) +
  -Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0
      (dualGram M (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd)) (WithLp.toLp 2 ρ)) +
  -Real.log (ProbabilityTheory.gaussianPDFReal 0 1 Hbar) +
  -Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0
      (dualGram (DiagProductRKHS X V_comp)
        (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs)) (WithLp.toLp 2 v)) +
  -Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0
      (1 : Matrix (Fin N_m) (Fin N_m) ℝ)
      (WithLp.toLp 2 fun l ↦ γ⁻¹ * (ρPart2 ρ l - m_obs l))) +
  -Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0
      (1 : Matrix ι_V_obs ι_V_obs ℝ)
      (WithLp.toLp 2 fun p ↦ (γ_V p)⁻¹ * (vPart2 v p - V_obs p))) +
  β_NLL * ((M_Ω : ℝ)⁻¹ * ∑ i : Fin M_Ω, zPart1Om z i) ^ 2 +
  β_NLL * ((M_Ω : ℝ)⁻¹ * ∑ i : Fin M_Ω, ρPart1Om ρ i - 1) ^ 2

/-- Definitional equation for `stationaryNegLogLikelihood`. -/
theorem stationaryNegLogLikelihood_def (γ : ℝ) (m_obs : Fin N_m → ℝ) (γ_V : ι_V_obs → ℝ)
    (V_obs : ι_V_obs → ℝ) (β_NLL : ℝ)
    (z : ((Fin M_Ω ⊕ Fin M_bd) ⊕ ((Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd))) → ℝ)
    (ρ : (((Fin M_Ω ⊕ Fin M_bd) ⊕ Fin N_m) ⊕
      ((Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd))) → ℝ)
    (Hbar : ℝ)
    (v : (((Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd)) ⊕ ι_V_obs) → ℝ) :
    stationaryNegLogLikelihood x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
        γ m_obs γ_V V_obs β_NLL z ρ Hbar v =
      -Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0
          (dualGram U (stationaryPhiU x_int x_bd L_uOm L_uBd)) (WithLp.toLp 2 z)) +
      -Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0
          (dualGram M (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd)) (WithLp.toLp 2 ρ)) +
      -Real.log (ProbabilityTheory.gaussianPDFReal 0 1 Hbar) +
      -Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0
          (dualGram (DiagProductRKHS X V_comp)
            (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs)) (WithLp.toLp 2 v)) +
      -Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0
          (1 : Matrix (Fin N_m) (Fin N_m) ℝ)
          (WithLp.toLp 2 fun l ↦ γ⁻¹ * (ρPart2 ρ l - m_obs l))) +
      -Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0
          (1 : Matrix ι_V_obs ι_V_obs ℝ)
          (WithLp.toLp 2 fun p ↦ (γ_V p)⁻¹ * (vPart2 v p - V_obs p))) +
      β_NLL * ((M_Ω : ℝ)⁻¹ * ∑ i : Fin M_Ω, zPart1Om z i) ^ 2 +
      β_NLL * ((M_Ω : ℝ)⁻¹ * ∑ i : Fin M_Ω, ρPart1Om ρ i - 1) ^ 2 := by rfl

/-- Constant log-normalizing offset between `stationaryNegLogLikelihood` (with weight `β / 2`)
and `(1 / 2) * stationaryFinObjective` (with weight `β`). -/
def stationaryNegLogLikelihoodConst : ℝ :=
  (((Fintype.card ((Fin M_Ω ⊕ Fin M_bd) ⊕ ((Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd))) : ℝ) /
      2) * Real.log (2 * π) +
    (1 / 2 : ℝ) * Real.log (dualGram U (stationaryPhiU x_int x_bd L_uOm L_uBd)).det) +
  (((Fintype.card (((Fin M_Ω ⊕ Fin M_bd) ⊕ Fin N_m) ⊕
      ((Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd))) : ℝ) / 2) * Real.log (2 * π) +
    (1 / 2 : ℝ) * Real.log (dualGram M (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd)).det) +
  (1 / 2 : ℝ) * Real.log (2 * π) +
  (((Fintype.card (((Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd)) ⊕ ι_V_obs) : ℝ) / 2) *
      Real.log (2 * π) +
    (1 / 2 : ℝ) * Real.log (dualGram (DiagProductRKHS X V_comp)
      (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs)).det) +
  ((Fintype.card (Fin N_m) : ℝ) / 2) * Real.log (2 * π) +
  ((Fintype.card ι_V_obs : ℝ) / 2) * Real.log (2 * π)

/-- Definitional equation for `stationaryNegLogLikelihoodConst`. -/
theorem stationaryNegLogLikelihoodConst_def :
    stationaryNegLogLikelihoodConst x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd
        φ_V_obs =
      (((Fintype.card ((Fin M_Ω ⊕ Fin M_bd) ⊕
            ((Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd))) : ℝ) / 2) * Real.log (2 * π) +
        (1 / 2 : ℝ) * Real.log (dualGram U (stationaryPhiU x_int x_bd L_uOm L_uBd)).det) +
      (((Fintype.card (((Fin M_Ω ⊕ Fin M_bd) ⊕ Fin N_m) ⊕
            ((Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd))) : ℝ) / 2) * Real.log (2 * π) +
        (1 / 2 : ℝ) * Real.log (dualGram M (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd)).det) +
      (1 / 2 : ℝ) * Real.log (2 * π) +
      (((Fintype.card (((Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd)) ⊕ ι_V_obs) : ℝ) / 2) *
          Real.log (2 * π) +
        (1 / 2 : ℝ) * Real.log (dualGram (DiagProductRKHS X V_comp)
          (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs)).det) +
      ((Fintype.card (Fin N_m) : ℝ) / 2) * Real.log (2 * π) +
      ((Fintype.card ι_V_obs : ℝ) / 2) * Real.log (2 * π) := by rfl

/-- Exact affine identity relating `stationaryNegLogLikelihood` (with discretized mean-constraint
weight `β / 2`) to `(1 / 2) * stationaryFinObjective` (with weight `β`) plus a constant independent
of `(z, \rho, \overline{H}, v)`. -/
theorem stationaryNegLogLikelihood_eq_half_finObjective_add_const
    (hGu : (dualGram U (stationaryPhiU x_int x_bd L_uOm L_uBd)).PosDef)
    (hGm : (dualGram M (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd)).PosDef)
    (hGV : (dualGram (DiagProductRKHS X V_comp)
      (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs)).PosDef)
    (γ : ℝ) (m_obs : Fin N_m → ℝ) (γ_V : ι_V_obs → ℝ) (V_obs : ι_V_obs → ℝ) (β : ℝ)
    (z : ((Fin M_Ω ⊕ Fin M_bd) ⊕ ((Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd))) → ℝ)
    (ρ : (((Fin M_Ω ⊕ Fin M_bd) ⊕ Fin N_m) ⊕
      ((Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd))) → ℝ)
    (Hbar : ℝ)
    (v : (((Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd)) ⊕ ι_V_obs) → ℝ) :
    stationaryNegLogLikelihood x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
        γ m_obs γ_V V_obs (β / 2) z ρ Hbar v =
      (1 / 2 : ℝ) *
        stationaryFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
          γ m_obs γ_V V_obs β z ρ Hbar v +
      stationaryNegLogLikelihoodConst x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd
        φ_V_obs := by
  rw [stationaryNegLogLikelihood_def, stationaryFinObjective_def, stationaryDataPenalty_def,
    stationaryNegLogLikelihoodConst_def,
    neg_log_multivariateGaussianPDFReal hGu z, neg_log_multivariateGaussianPDFReal hGm ρ,
    neg_log_stdGaussianPDFReal Hbar, neg_log_multivariateGaussianPDFReal hGV v,
    neg_log_multivariateGaussianPDFReal (Matrix.PosDef.one (n := Fin N_m)),
    neg_log_multivariateGaussianPDFReal (Matrix.PosDef.one (n := ι_V_obs))]
  simp only [Matrix.det_one, Real.log_one, mul_zero, add_zero, matrix_one_inv, Matrix.one_mulVec,
    dotProduct]
  have hm_sum : (∑ l : Fin N_m, (γ⁻¹ * (ρPart2 ρ l - m_obs l)) * (γ⁻¹ * (ρPart2 ρ l - m_obs l))) =
      (γ ^ 2)⁻¹ * ∑ l : Fin N_m, (ρPart2 ρ l - m_obs l) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hV_sum : (∑ p : ι_V_obs,
        ((γ_V p)⁻¹ * (vPart2 v p - V_obs p)) * ((γ_V p)⁻¹ * (vPart2 v p - V_obs p))) =
      ∑ p : ι_V_obs, ((γ_V p)⁻¹ * (vPart2 v p - V_obs p)) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hm_sum, hV_sum]; ring

/-- Exact equivalence of minimizers between `stationaryNegLogLikelihood ... (β / 2)` and
`stationaryFinObjective ... β` on any constraint set `S`. -/
theorem isMinOn_stationaryNegLogLikelihood_iff
    (hGu : (dualGram U (stationaryPhiU x_int x_bd L_uOm L_uBd)).PosDef)
    (hGm : (dualGram M (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd)).PosDef)
    (hGV : (dualGram (DiagProductRKHS X V_comp)
      (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs)).PosDef)
    (γ : ℝ) (m_obs : Fin N_m → ℝ) (γ_V : ι_V_obs → ℝ) (V_obs : ι_V_obs → ℝ) (β : ℝ)
    (S : Set ((((Fin M_Ω ⊕ Fin M_bd) ⊕ ((Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd))) → ℝ) ×
      ((((Fin M_Ω ⊕ Fin M_bd) ⊕ Fin N_m) ⊕
        ((Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd))) → ℝ) × ℝ ×
      ((((Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd)) ⊕ ι_V_obs) → ℝ)))
    (p₀ : (((Fin M_Ω ⊕ Fin M_bd) ⊕ ((Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd))) → ℝ) ×
      ((((Fin M_Ω ⊕ Fin M_bd) ⊕ Fin N_m) ⊕
        ((Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd))) → ℝ) × ℝ ×
      ((((Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd)) ⊕ ι_V_obs) → ℝ)) :
    IsMinOn (fun p ↦ stationaryNegLogLikelihood x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd
        L_VOm L_VBd φ_V_obs γ m_obs γ_V V_obs (β / 2) p.1 p.2.1 p.2.2.1 p.2.2.2) S p₀ ↔
      IsMinOn (fun p ↦ stationaryFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd
        L_VOm L_VBd φ_V_obs γ m_obs γ_V V_obs β p.1 p.2.1 p.2.2.1 p.2.2.2) S p₀ := by
  rw [isMinOn_iff, isMinOn_iff]
  refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · have hle := h p hp
    rw [stationaryNegLogLikelihood_eq_half_finObjective_add_const _ _ _ _ _ _ _ _ _ _
        hGu hGm hGV,
      stationaryNegLogLikelihood_eq_half_finObjective_add_const _ _ _ _ _ _ _ _ _ _
        hGu hGm hGV] at hle
    linarith
  · have hle := h p hp
    rw [stationaryNegLogLikelihood_eq_half_finObjective_add_const _ _ _ _ _ _ _ _ _ _
        hGu hGm hGV,
      stationaryNegLogLikelihood_eq_half_finObjective_add_const _ _ _ _ _ _ _ _ _ _
        hGu hGm hGV]
    linarith

end StationaryNLL

/-- Concrete counterexample on a 1-node `Real.MaternRKHS ℝ` problem showing that using the
unscaled mean-constraint penalty weight `β > 0` in `stationaryNegLogLikelihood` (rather than
`β / 2`) yields a strictly different global minimizer from `stationaryFinObjective ... β`:
`stationaryFinObjective` is minimized at `\rho_0 = β / (1 + β)` whereas
`stationaryNegLogLikelihood ... β` is minimized at `\rho_0 = 2 β / (1 + 2 β)`. -/
theorem counterexample_probpersp_missing_half_factor {β : ℝ} (hβ : 0 < β) :
    let hν : (0 : ℝ) < 1 / 2 := by norm_num
    let ha : (0 : ℝ) < 1 := by norm_num
    let H := Real.MaternRKHS ℝ hν ha
    let V_comp : Fin 1 → Type := fun _ ↦ H
    let x_int : Fin 1 → ℝ := fun _ ↦ 0
    let x_bd : Fin 0 → ℝ := Fin.elim0
    let φ_m_obs : Fin 0 → (H →L[ℝ] ℝ) := Fin.elim0
    let L_uOm : ℝ → Fin 0 → (H →L[ℝ] ℝ) := fun _ ↦ Fin.elim0
    let L_uBd : ℝ → Fin 0 → (H →L[ℝ] ℝ) := fun _ ↦ Fin.elim0
    let L_mOm : ℝ → Fin 0 → (H →L[ℝ] ℝ) := fun _ ↦ Fin.elim0
    let L_mBd : ℝ → Fin 0 → (H →L[ℝ] ℝ) := fun _ ↦ Fin.elim0
    let L_VOm : ℝ → Fin 0 → (DiagProductRKHS ℝ V_comp →L[ℝ] ℝ) := fun _ ↦ Fin.elim0
    let L_VBd : ℝ → Fin 0 → (DiagProductRKHS ℝ V_comp →L[ℝ] ℝ) := fun _ ↦ Fin.elim0
    let φ_V_obs : Fin 0 → (DiagProductRKHS ℝ V_comp →L[ℝ] ℝ) := Fin.elim0
    let p_fin := ((0 : ((Fin 1 ⊕ Fin 0) ⊕ ((Fin 1 × Fin 0) ⊕ (Fin 0 × Fin 0))) → ℝ),
      ρPack (fun _ ↦ β / (1 + β)) Fin.elim0 Fin.elim0 (Sum.elim (fun q ↦ Fin.elim0 q.2)
        (fun q ↦ Fin.elim0 q.1)),
      (0 : ℝ), (0 : (((Fin 1 × Fin 0) ⊕ (Fin 0 × Fin 0)) ⊕ Fin 0) → ℝ))
    let p_nll := ((0 : ((Fin 1 ⊕ Fin 0) ⊕ ((Fin 1 × Fin 0) ⊕ (Fin 0 × Fin 0))) → ℝ),
      ρPack (fun _ ↦ 2 * β / (1 + 2 * β)) Fin.elim0 Fin.elim0 (Sum.elim (fun q ↦ Fin.elim0 q.2)
        (fun q ↦ Fin.elim0 q.1)),
      (0 : ℝ), (0 : (((Fin 1 × Fin 0) ⊕ (Fin 0 × Fin 0)) ⊕ Fin 0) → ℝ))
    p_fin ≠ p_nll ∧
      IsMinOn (fun p ↦ stationaryFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm
        L_VBd φ_V_obs 1 Fin.elim0 Fin.elim0 Fin.elim0 β p.1 p.2.1 p.2.2.1 p.2.2.2)
        Set.univ p_fin ∧
      IsMinOn (fun p ↦ stationaryNegLogLikelihood x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm
        L_VBd φ_V_obs 1 Fin.elim0 Fin.elim0 Fin.elim0 β p.1 p.2.1 p.2.2.1 p.2.2.2)
        Set.univ p_nll ∧
      stationaryNegLogLikelihood x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
          1 Fin.elim0 Fin.elim0 Fin.elim0 β p_nll.1 p_nll.2.1 p_nll.2.2.1 p_nll.2.2.2 <
        stationaryNegLogLikelihood x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
          1 Fin.elim0 Fin.elim0 Fin.elim0 β p_fin.1 p_fin.2.1 p_fin.2.2.1 p_fin.2.2.2 := by
  intro hν ha H V_comp x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs p_fin p_nll
  let IU := (Fin 1 ⊕ Fin 0) ⊕ ((Fin 1 × Fin 0) ⊕ (Fin 0 × Fin 0))
  let IM := ((Fin 1 ⊕ Fin 0) ⊕ Fin 0) ⊕ ((Fin 1 × Fin 0) ⊕ (Fin 0 × Fin 0))
  let IV := ((Fin 1 × Fin 0) ⊕ (Fin 0 × Fin 0)) ⊕ Fin 0
  have hGu_eq : dualGram H (stationaryPhiU x_int x_bd L_uOm L_uBd) = 1 := by
    ext i j
    rcases i with (i | i) | (⟨_, a⟩ | ⟨j', _⟩)
    · rcases j with (j | j) | (⟨_, b⟩ | ⟨j'', _⟩)
      · fin_cases i; fin_cases j
        rw [dualGram_apply, stationaryPhiU_def]
        simp only [Sum.elim_inl, x_int, dualRep_eval, RKHS.inner_scalarKer_left,
          RKHS.scalarKer_apply, Matrix.one_apply_eq]
        dsimp only [H]
        rw [Real.kernel_maternRKHS_one hν ha, sub_self, Real.maternCorrelation_zero]
      · exact Fin.elim0 j
      · exact Fin.elim0 b
      · exact Fin.elim0 j''
    · exact Fin.elim0 i
    · exact Fin.elim0 a
    · exact Fin.elim0 j'
  have hGm_eq : dualGram H (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd) = 1 := by
    ext i j
    rcases i with ((i | i) | l) | (⟨_, a⟩ | ⟨j', _⟩)
    · rcases j with ((j | j) | l') | (⟨_, b⟩ | ⟨j'', _⟩)
      · fin_cases i; fin_cases j
        rw [dualGram_apply, stationaryPhiM_def]
        simp only [Sum.elim_inl, x_int, dualRep_eval, RKHS.inner_scalarKer_left,
          RKHS.scalarKer_apply, Matrix.one_apply_eq]
        dsimp only [H]
        rw [Real.kernel_maternRKHS_one hν ha, sub_self, Real.maternCorrelation_zero]
      · exact Fin.elim0 j
      · exact Fin.elim0 l'
      · exact Fin.elim0 b
      · exact Fin.elim0 j''
    · exact Fin.elim0 i
    · exact Fin.elim0 l
    · exact Fin.elim0 a
    · exact Fin.elim0 j'
  have hGV_eq : dualGram (DiagProductRKHS ℝ V_comp)
      (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs) = 1 := by
    ext i _; rcases i with (⟨_, a⟩ | ⟨j', _⟩) | l <;> [exact Fin.elim0 a; exact Fin.elim0 j';
      exact Fin.elim0 l]
  have hGu : (dualGram H (stationaryPhiU x_int x_bd L_uOm L_uBd)).PosDef := by
    rw [hGu_eq]; exact Matrix.PosDef.one
  have hGm : (dualGram H (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd)).PosDef := by
    rw [hGm_eq]; exact Matrix.PosDef.one
  have hGV : (dualGram (DiagProductRKHS ℝ V_comp)
      (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs)).PosDef := by
    rw [hGV_eq]; exact Matrix.PosDef.one
  have hfin_formula : ∀ (w : ℝ) (p : (IU → ℝ) × (IM → ℝ) × ℝ × (IV → ℝ)),
      stationaryFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
        1 Fin.elim0 Fin.elim0 Fin.elim0 w p.1 p.2.1 p.2.2.1 p.2.2.2 =
      (1 + w) * (p.1 (Sum.inl (Sum.inl 0))) ^ 2 +
      ((p.2.1 (Sum.inl (Sum.inl (Sum.inl 0)))) ^ 2 +
        w * (p.2.1 (Sum.inl (Sum.inl (Sum.inl 0))) - 1) ^ 2) + p.2.2.1 ^ 2 := by
    intro w p
    rw [stationaryFinObjective_def, stationaryDataPenalty_def, hGu_eq, hGm_eq, hGV_eq,
      matrix_one_inv, matrix_one_inv, matrix_one_inv]
    simp only [Matrix.one_mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero, Fin.sum_univ_one, mul_zero, zPart1Om_apply, ρPart1Om_apply,
      Nat.cast_one, inv_one, one_mul]
    ring
  have hquad_min : ∀ (w t : ℝ), 0 < w →
      (w / (1 + w)) ^ 2 + w * (w / (1 + w) - 1) ^ 2 ≤ t ^ 2 + w * (t - 1) ^ 2 := by
    intro w t hw
    have h1w : (0 : ℝ) < 1 + w := by linarith
    have hdiff : (t ^ 2 + w * (t - 1) ^ 2) - ((w / (1 + w)) ^ 2 + w * (w / (1 + w) - 1) ^ 2) =
        (1 + w) * (t - w / (1 + w)) ^ 2 := by field_simp [h1w.ne']; ring
    nlinarith [sq_nonneg (t - w / (1 + w))]
  have hne : p_fin ≠ p_nll := by
    intro h
    have hρ := congrFun (congrArg (fun p ↦ p.2.1) h) (Sum.inl (Sum.inl (Sum.inl 0)))
    simp only [p_fin, p_nll, ρPack_def, Sum.elim_inl] at hρ
    have h1b : (0 : ℝ) < 1 + β := by linarith
    have h12b : (0 : ℝ) < 1 + 2 * β := by linarith
    have hcross : β * (1 + 2 * β) = 2 * β * (1 + β) := by
      have := (div_eq_div_iff h1b.ne' h12b.ne').mp hρ; linarith
    nlinarith
  have hmin_fin : IsMinOn (fun p ↦ stationaryFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm
      L_mBd L_VOm L_VBd φ_V_obs 1 Fin.elim0 Fin.elim0 Fin.elim0 β p.1 p.2.1 p.2.2.1 p.2.2.2)
      Set.univ p_fin := by
    rw [isMinOn_iff]; intro p _
    rw [hfin_formula β p_fin, hfin_formula β p]
    simp only [p_fin, ρPack_def, Sum.elim_inl, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_add, add_zero]
    have h1 : 0 ≤ (1 + β) * (p.1 (Sum.inl (Sum.inl 0))) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith [hquad_min β (p.2.1 (Sum.inl (Sum.inl (Sum.inl 0)))) hβ, sq_nonneg p.2.2.1]
  have hmin_nll : IsMinOn (fun p ↦ stationaryNegLogLikelihood x_int x_bd φ_m_obs L_uOm L_uBd L_mOm
      L_mBd L_VOm L_VBd φ_V_obs 1 Fin.elim0 Fin.elim0 Fin.elim0 β p.1 p.2.1 p.2.2.1 p.2.2.2)
      Set.univ p_nll := by
    have hmin_2b : IsMinOn (fun p ↦ stationaryFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm
        L_mBd L_VOm L_VBd φ_V_obs 1 Fin.elim0 Fin.elim0 Fin.elim0 (2 * β)
        p.1 p.2.1 p.2.2.1 p.2.2.2) Set.univ p_nll := by
      rw [isMinOn_iff]; intro p _
      rw [hfin_formula (2 * β) p_nll, hfin_formula (2 * β) p]
      simp only [p_nll, ρPack_def, Sum.elim_inl, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, zero_add, add_zero]
      have h1 : 0 ≤ (1 + 2 * β) * (p.1 (Sum.inl (Sum.inl 0))) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      linarith [hquad_min (2 * β) (p.2.1 (Sum.inl (Sum.inl (Sum.inl 0)))) (by linarith),
        sq_nonneg p.2.2.1]
    have hiff := isMinOn_stationaryNegLogLikelihood_iff x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd
      L_VOm L_VBd φ_V_obs hGu hGm hGV 1 Fin.elim0 Fin.elim0 Fin.elim0 (2 * β) Set.univ p_nll
    simpa [show (2 * β) / 2 = β by ring] using hiff.mpr hmin_2b
  have hstrict :
      stationaryNegLogLikelihood x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
          1 Fin.elim0 Fin.elim0 Fin.elim0 β p_nll.1 p_nll.2.1 p_nll.2.2.1 p_nll.2.2.2 <
        stationaryNegLogLikelihood x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
          1 Fin.elim0 Fin.elim0 Fin.elim0 β p_fin.1 p_fin.2.1 p_fin.2.2.1 p_fin.2.2.2 := by
    have heq_nll := stationaryNegLogLikelihood_eq_half_finObjective_add_const x_int x_bd φ_m_obs
      L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs hGu hGm hGV 1 Fin.elim0 Fin.elim0 Fin.elim0
      (2 * β) p_nll.1 p_nll.2.1 p_nll.2.2.1 p_nll.2.2.2
    have heq_fin := stationaryNegLogLikelihood_eq_half_finObjective_add_const x_int x_bd φ_m_obs
      L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs hGu hGm hGV 1 Fin.elim0 Fin.elim0 Fin.elim0
      (2 * β) p_fin.1 p_fin.2.1 p_fin.2.2.1 p_fin.2.2.2
    rw [show (2 * β) / 2 = β by ring] at heq_nll heq_fin
    rw [heq_nll, heq_fin, hfin_formula (2 * β) p_nll, hfin_formula (2 * β) p_fin]
    simp only [p_nll, p_fin, ρPack_def, Sum.elim_inl, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_add, add_zero]
    have h1b : (0 : ℝ) < 1 + β := by linarith
    have h12b : (0 : ℝ) < 1 + 2 * β := by linarith
    have hgap : ((β / (1 + β)) ^ 2 + 2 * β * (β / (1 + β) - 1) ^ 2) -
        ((2 * β / (1 + 2 * β)) ^ 2 + 2 * β * (2 * β / (1 + 2 * β) - 1) ^ 2) =
        β ^ 2 / ((1 + β) ^ 2 * (1 + 2 * β)) := by field_simp [h1b.ne', h12b.ne']; ring
    have hgap_pos : 0 < β ^ 2 / ((1 + β) ^ 2 * (1 + 2 * β)) := by positivity
    linarith
  exact ⟨hne, hmin_fin, hmin_nll, hstrict⟩

end ProbabilisticPerspective

/-! ### 5. Intended-Domain Non-Vacuity Witness on `Real.MaternRKHS` -/

section MaternNonVacuityWitness

/-- Non-vacuity witness on the infinite-dimensional Matérn RKHS `Real.MaternRKHS ℝ` (`ν = 1 / 2`,
`a = 1`): with interior collocation node `0 ∈ (-1, 1)` and distinct observation node `1 / 2`, all
three dual Gram matrices are positive definite, `SolvesStationaryMFG` and `FactorsViaLinearOps`
hold for a non-trivial Matérn kernel density `m_star` and `V_star = 0`, and
`exists_minimizer_stationaryOptObjective_representer` produces a feasible kernel-representer
minimizer. -/
theorem witness_stationaryMFG_matern_existence :
    let hν : (0 : ℝ) < 1 / 2 := by norm_num
    let ha : (0 : ℝ) < 1 := by norm_num
    let H := Real.MaternRKHS ℝ hν ha
    let V_comp : Fin 1 → Type := fun _ ↦ H
    let Ω : Set ℝ := Set.Ioo (-1 : ℝ) 1
    let k₀ : H := Real.maternKerElem hν ha 0
    let I₀ : ℝ := ∫ x in Ω, k₀ x
    let m_star : H := I₀⁻¹ • k₀
    let P_op : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → (ℝ → EuclideanSpace ℝ (Fin 1)) → ℝ → Fin 1 → ℝ :=
      fun _ _ Hbar V x _ ↦ V x 0 - Hbar
    let B_op : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → EuclideanSpace ℝ (Fin 1)) → ℝ → Fin 0 → ℝ :=
      fun _ _ _ _ ↦ Fin.elim0
    let x_int : Fin 1 → ℝ := fun _ ↦ 0
    let x_bd : Fin 0 → ℝ := Fin.elim0
    let φ_m_obs : Fin 1 → (H →L[ℝ] ℝ) := fun _ ↦ RKHS.eval H (1 / 2 : ℝ)
    let L_uOm : ℝ → Fin 0 → (H →L[ℝ] ℝ) := fun _ ↦ Fin.elim0
    let L_uBd : ℝ → Fin 0 → (H →L[ℝ] ℝ) := fun _ ↦ Fin.elim0
    let L_mOm : ℝ → Fin 0 → (H →L[ℝ] ℝ) := fun _ ↦ Fin.elim0
    let L_mBd : ℝ → Fin 0 → (H →L[ℝ] ℝ) := fun _ ↦ Fin.elim0
    let L_VOm : ℝ → Fin 1 → (DiagProductRKHS ℝ V_comp →L[ℝ] ℝ) :=
      fun x _ ↦ liftComponentFunctional (X := ℝ) V_comp 0 (RKHS.eval H x)
    let L_VBd : ℝ → Fin 0 → (DiagProductRKHS ℝ V_comp →L[ℝ] ℝ) := fun _ ↦ Fin.elim0
    let φ_V_obs : Fin 1 → (DiagProductRKHS ℝ V_comp →L[ℝ] ℝ) :=
      fun _ ↦ liftComponentFunctional (X := ℝ) V_comp 0 (RKHS.eval H (1 / 2 : ℝ))
    let P_red : (Fin 0 → ℝ) → (Fin 0 → ℝ) → ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
      fun _ _ Hbar rv _ ↦ rv 0 - Hbar
    let B_red : (Fin 0 → ℝ) → (Fin 0 → ℝ) → (Fin 0 → ℝ) → (Fin 0 → ℝ) :=
      fun _ _ _ ↦ Fin.elim0
    Nontrivial H ∧
      SolvesStationaryMFG Ω P_op B_op (⇑(0 : H)) (⇑m_star) 0 (⇑(0 : DiagProductRKHS ℝ V_comp)) ∧
      FactorsViaLinearOps Ω P_op B_op L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd P_red B_red ∧
      (dualGram H (stationaryPhiU x_int x_bd L_uOm L_uBd)).PosDef ∧
      (dualGram H (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd)).PosDef ∧
      (dualGram (DiagProductRKHS ℝ V_comp)
        (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs)).PosDef ∧
      ∃ z_dag ρ_dag Hbar_dag v_dag,
        let u_dag := dualInterpolant H (stationaryPhiU x_int x_bd L_uOm L_uBd) z_dag
        let m_dag := dualInterpolant H (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd) ρ_dag
        let V_dag := dualInterpolant (DiagProductRKHS ℝ V_comp)
          (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs) v_dag
        IsStationaryOptFeasible (V_comp := V_comp) P_op B_op x_int x_bd u_dag m_dag
          Hbar_dag V_dag ∧
        ∀ (u : H) (m : H) (Hbar : ℝ) (V : DiagProductRKHS ℝ V_comp),
          IsStationaryOptFeasible (V_comp := V_comp) P_op B_op x_int x_bd u m Hbar V →
          stationaryOptObjective x_int φ_m_obs 1 (fun _ ↦ m_star (1 / 2 : ℝ)) φ_V_obs
              (fun _ ↦ 1) (fun _ ↦ 0) 1 u_dag m_dag Hbar_dag V_dag ≤
            stationaryOptObjective x_int φ_m_obs 1 (fun _ ↦ m_star (1 / 2 : ℝ)) φ_V_obs
              (fun _ ↦ 1) (fun _ ↦ 0) 1 u m Hbar V := by
  intro hν ha H V_comp Ω k₀ I₀ m_star P_op B_op x_int x_bd φ_m_obs
    L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs P_red B_red
  have hI₀_pos : 0 < I₀ := matern_setIntegral_Ioo_pos
  have hK_spd : Matrix.IsStrictlyPosDefKernel (fun a b : ℝ ↦ RKHS.kernel H a b 1) := by
    have hker_eq : (fun a b : ℝ ↦ RKHS.kernel H a b 1) = RadialBasis.maternC0Kernel 1 := by
      ext a b; dsimp only [H]
      rw [Real.kernel_maternRKHS_one hν ha, Real.maternCorrelation_one_half ha]
      simp [RadialBasis.maternC0Kernel_def, RadialBasis.maternC0Profile_def]
    rw [hker_eq]; exact RadialBasis.isStrictlyPosDefKernel_maternC0Kernel ha
  have hsol : SolvesStationaryMFG Ω P_op B_op (⇑(0 : H)) (⇑m_star) 0
      (⇑(0 : DiagProductRKHS ℝ V_comp)) := by
    rw [SolvesStationaryMFG_iff]
    refine ⟨fun _ _ ↦ by ext a; simp [P_op], fun _ _ ↦ by ext a; exact Fin.elim0 a, ?_, ?_⟩
    · rw [show (⇑(0 : H) : ℝ → ℝ) = fun _ ↦ 0 from
        funext fun x ↦ by rw [← RKHS.eval_apply, map_zero]]
      simp
    · have hm_apply : (⇑m_star : ℝ → ℝ) = fun x ↦ I₀⁻¹ * k₀ x := by
        ext x; rw [← RKHS.eval_apply]; change RKHS.eval H x (I₀⁻¹ • k₀) = I₀⁻¹ * k₀ x
        rw [map_smul, RKHS.eval_apply, smul_eq_mul]
      rw [hm_apply, integral_const_mul]; exact inv_mul_cancel₀ hI₀_pos.ne'
  have hfac : FactorsViaLinearOps Ω P_op B_op L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd P_red B_red := by
    rw [FactorsViaLinearOps_def]
    refine ⟨?_, continuous_pi fun a ↦ Fin.elim0 a, fun _ _ _ _ _ _ ↦ by
      ext a
      simp only [P_op, P_red, L_VOm, liftComponentFunctional_apply,
        DiagProductRKHS.coe_apply_coord]
      rw [RKHS.eval_apply],
      fun _ _ _ _ _ ↦ by ext a; exact Fin.elim0 a⟩
    change Continuous (fun p : (Fin 0 → ℝ) × (Fin 0 → ℝ) × ℝ × (Fin 1 → ℝ) ↦
      fun _ : Fin 1 ↦ p.2.2.2 0 - p.2.2.1)
    fun_prop
  have hx_int : ∀ i, x_int i ∈ interior Ω := fun _ ↦ by
    dsimp [x_int, Ω]; rw [interior_Ioo]; constructor <;> norm_num
  have hx_bd : ∀ j, x_bd j ∈ frontier Ω := fun j ↦ Fin.elim0 j
  have hGu : (dualGram H (stationaryPhiU x_int x_bd L_uOm L_uBd)).PosDef := by
    have hGu_eq : dualGram H (stationaryPhiU x_int x_bd L_uOm L_uBd) = 1 := by
      ext i j
      rcases i with (i | i) | (⟨_, a⟩ | ⟨j', _⟩)
      · rcases j with (j | j) | (⟨_, b⟩ | ⟨j'', _⟩)
        · fin_cases i; fin_cases j
          rw [dualGram_apply, stationaryPhiU_def]
          simp only [Sum.elim_inl, x_int, dualRep_eval, RKHS.inner_scalarKer_left,
            RKHS.scalarKer_apply, Matrix.one_apply_eq]
          dsimp only [H]
          rw [Real.kernel_maternRKHS_one hν ha, sub_self, Real.maternCorrelation_zero]
        · exact Fin.elim0 j
        · exact Fin.elim0 b
        · exact Fin.elim0 j''
      · exact Fin.elim0 i
      · exact Fin.elim0 a
      · exact Fin.elim0 j'
    rw [hGu_eq]; exact Matrix.PosDef.one
  let nodesM : (((Fin 1 ⊕ Fin 0) ⊕ Fin 1) ⊕ ((Fin 1 × Fin 0) ⊕ (Fin 0 × Fin 0))) → ℝ :=
    Sum.elim (Sum.elim (Sum.elim (fun _ ↦ (0 : ℝ)) Fin.elim0) (fun _ ↦ (1 / 2 : ℝ)))
      (Sum.elim (fun q ↦ Fin.elim0 q.2) (fun q ↦ Fin.elim0 q.1))
  have hnodesM_inj : Function.Injective nodesM := by
    intro a b hab
    rcases a with ((a | a) | a) | (⟨_, a⟩ | ⟨a, _⟩) <;>
      rcases b with ((b | b) | b) | (⟨_, b⟩ | ⟨b, _⟩) <;>
      first | exact Fin.elim0 a | exact Fin.elim0 b | (fin_cases a; fin_cases b; rfl) |
        (simp [nodesM] at hab)
  have hGm : (dualGram H (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd)).PosDef := by
    have hphiM : stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd =
        fun p ↦ RKHS.eval H (nodesM p) := by
      ext p f; rw [stationaryPhiM_def]
      rcases p with ((i | j) | l) | (⟨_, a⟩ | ⟨j, _⟩) <;>
        first | exact Fin.elim0 j | exact Fin.elim0 a | simp [nodesM, x_int, φ_m_obs]
    rw [hphiM, dualGram_eval]
    exact RKHS.posDef_collocationMatrix_of_isStrictlyPosDefKernel H hK_spd hnodesM_inj
  let nodesV : (((Fin 1 × Fin 1) ⊕ (Fin 0 × Fin 0)) ⊕ Fin 1) → ℝ :=
    Sum.elim (Sum.elim (fun _ ↦ (0 : ℝ)) (fun q ↦ Fin.elim0 q.1)) (fun _ ↦ (1 / 2 : ℝ))
  have hnodesV_inj : Function.Injective nodesV := by
    intro a b hab
    rcases a with (⟨a₁, a₂⟩ | ⟨a, _⟩) | a <;>
      rcases b with (⟨b₁, b₂⟩ | ⟨b, _⟩) | b <;>
      first | exact Fin.elim0 a | exact Fin.elim0 b |
        (fin_cases a₁; fin_cases a₂; fin_cases b₁; fin_cases b₂; rfl) |
        (fin_cases a; fin_cases b; rfl) | (simp [nodesV] at hab)
  have hGV : (dualGram (DiagProductRKHS ℝ V_comp)
      (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs)).PosDef := by
    have hgram_eq : dualGram (DiagProductRKHS ℝ V_comp)
        (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs) =
        RKHS.collocationMatrix H nodesV := by
      have hphiV : stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs =
          fun p ↦ liftComponentFunctional (X := ℝ) V_comp 0 (RKHS.eval H (nodesV p)) := by
        ext p f; rw [stationaryPhiV_def]
        rcases p with (⟨i, a⟩ | ⟨j, _⟩) | l <;>
          first | exact Fin.elim0 j | simp [nodesV, L_VOm, x_int, φ_V_obs]
      rw [hphiV]
      ext p q
      rw [dualGram_apply_eq_apply, liftComponentFunctional_apply, dualRep_liftComponentFunctional]
      change RKHS.eval H (nodesV p) (dualRep H (RKHS.eval H (nodesV q))) =
        RKHS.collocationMatrix H nodesV p q
      rw [dualRep_eval, RKHS.eval_apply, RKHS.scalarKer_apply, RKHS.collocationMatrix_apply]
    rw [hgram_eq]
    exact RKHS.posDef_collocationMatrix_of_isStrictlyPosDefKernel H hK_spd hnodesV_inj
  obtain ⟨z_dag, ρ_dag, Hbar_dag, v_dag, _, _, _, _, _, hfeas, hmin⟩ :=
    exists_minimizer_stationaryOptObjective_representer hfac hx_int hx_bd φ_m_obs φ_V_obs
      hsol hGu hGm hGV 1 (fun _ ↦ m_star (1 / 2 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 0) zero_le_one
  exact ⟨inferInstance, hsol, hfac, hGu, hGm, hGV, z_dag, ρ_dag, Hbar_dag, v_dag, hfeas, hmin⟩

end MaternNonVacuityWitness

end Papers.arxiv_2312_06625

end
