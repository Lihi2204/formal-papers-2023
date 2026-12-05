module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxun Li, Yanni Xiao, "Analysis of a
   stochastic SIR model with media effects", arXiv:2309.08126 (v1),
   https://arxiv.org/abs/2309.08126v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08126.Model
public import Papers.arxiv_2309_08126.PathwiseCalculus

import PaperLib.Probability.StochasticCalculus.ItoProcess
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Persistence Analysis for the Stochastic SIR Model with Media Effects

This module formalizes Section 2.3 of Li and Xiao (`arXiv:2309.08126v1`):
1. Auxiliary root, sign, and monotonicity properties of `f̃(Q, I)` and `h(x, y)` on `Γ'₀` when
   `R₀ˢ > 1` (Lemma 2.6, illustrated in Fig. 1 `\label{lemma3.8}`).
2. Pathwise and almost-sure weak persistence of `Q(t) = Λ / μ - S(t)` and `I(t)` when `R₀ˢ > 1`
   (Theorem 2.5 `\label{thm-persist}`).
3. Pathwise and almost-sure mean persistence `liminf_{t → ∞} ⟨I(t)⟩ > 0` when
   `R₀ˢ > 1 + α β Λ² / (4 μ² (μ + γ))` (Theorem 2.7 `\label{thm-mean-persistence}`).

## Main declarations

* `Papers.arxiv_2309_08126.StochasticSIRParams.persistenceRootXi`,
  `Papers.arxiv_2309_08126.StochasticSIRParams.persistenceRootEta`: unique root `ξ ∈ (0, Λ / μ)`
  of `f̃(ξ, ξ) = 0` and level-set roots `η_y ∈ [y, Λ / μ)` of `f̃(η_y, y) = 0`.
* `Papers.arxiv_2309_08126.StochasticSIRParams.lemma_persistence_aux`: all four assertions of
  Lemma 2.6 on `Γ'₀`.
* `Papers.arxiv_2309_08126.StochasticSIRParams.min_quadG_le_of_mem_Icc`: concavity lower bound
  for `quadG` on closed intervals.
* `Papers.arxiv_2309_08126.IsStochasticSIRSolution.thm_weak_persistence`: Theorem 2.5.
* `Papers.arxiv_2309_08126.IsStochasticSIRSolution.thm_mean_persistence`: Theorem 2.7.

## Source correspondence

* `LiXiao0131.tex` (`arXiv:2309.08126v1`, Section 2.3):
  * Lemma 2.6: `lemma_persistence_aux`.
  * Theorem 2.5: `IsStochasticSIRSolution.thm_weak_persistence`.
  * Theorem 2.7: `IsStochasticSIRSolution.thm_mean_persistence`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2309_08126

namespace StochasticSIRParams

section QuadraticAndDiagR

variable (p : StochasticSIRParams)

/-- Discriminant `Δ = β² - 2 σ² (μ + γ)` of the quadratic `g(x) = 0`. -/
def quadDisc : ℝ :=
  p.β ^ 2 - 2 * p.σ ^ 2 * (p.μ + p.γ)

/-- Positivity of the quadratic discriminant `Δ > 0` when `R₀ˢ > 1`. -/
theorem quadDisc_pos_of_stochasticR0_gt_one (hR : 1 < p.stochasticR0) :
    0 < p.quadDisc := by
  have hg : 0 < p.quadG (p.Λ / p.μ) := by
    rw [p.quadG_carrying]
    exact mul_pos p.add_pos_rates (sub_pos.mpr hR)
  rw [quadG_apply] at hg
  have hσ2 : 0 < 2 * p.σ ^ 2 := mul_pos zero_lt_two (sq_pos_of_pos p.hσ)
  have hsq : 0 ≤ (p.β - p.σ ^ 2 * (p.Λ / p.μ)) ^ 2 := sq_nonneg _
  have hid : p.quadDisc - (p.β - p.σ ^ 2 * (p.Λ / p.μ)) ^ 2 =
      2 * p.σ ^ 2 * (-(1 / 2) * p.σ ^ 2 * (p.Λ / p.μ) ^ 2 + p.β * (p.Λ / p.μ) - p.μ - p.γ) := by
    rw [quadDisc]; ring
  have hprod : 0 < 2 * p.σ ^ 2 *
      (-(1 / 2) * p.σ ^ 2 * (p.Λ / p.μ) ^ 2 + p.β * (p.Λ / p.μ) - p.μ - p.γ) :=
    mul_pos hσ2 hg
  linarith

/-- Smaller root `x₁ = (β - √Δ) / σ²` of `g(x) = 0` when `R₀ˢ > 1`. -/
def quadRoot1 : ℝ :=
  (p.β - Real.sqrt p.quadDisc) / p.σ ^ 2

/-- Larger root `x₂ = (β + √Δ) / σ²` of `g(x) = 0` when `R₀ˢ > 1`. -/
def quadRoot2 : ℝ :=
  (p.β + Real.sqrt p.quadDisc) / p.σ ^ 2

/-- Factored form `g(x) = -(1 / 2) σ² (x - x₁) (x - x₂)` when `R₀ˢ > 1`. -/
theorem quadG_factor (hR : 1 < p.stochasticR0) (x : ℝ) :
    p.quadG x = -(1 / 2) * p.σ ^ 2 * (x - p.quadRoot1) * (x - p.quadRoot2) := by
  have hΔ : 0 ≤ p.quadDisc := (p.quadDisc_pos_of_stochasticR0_gt_one hR).le
  have hsq : Real.sqrt p.quadDisc ^ 2 = p.quadDisc := Real.sq_sqrt hΔ
  have hσ : p.σ ≠ 0 := p.hσ.ne'
  rw [quadG_apply, quadRoot1, quadRoot2]
  have hΔdef : p.quadDisc = p.β ^ 2 - 2 * p.σ ^ 2 * (p.μ + p.γ) := rfl
  field_simp
  nlinarith [hsq, hΔdef]

/-- Root ordering `0 < x₁ < Λ / μ < x₂` when `R₀ˢ > 1`. -/
theorem quadRoot_bounds (hR : 1 < p.stochasticR0) :
    0 < p.quadRoot1 ∧ p.quadRoot1 < p.Λ / p.μ ∧ p.Λ / p.μ < p.quadRoot2 := by
  have hΔpos : 0 < p.quadDisc := p.quadDisc_pos_of_stochasticR0_gt_one hR
  have hsqrt_pos : 0 < Real.sqrt p.quadDisc := Real.sqrt_pos.mpr hΔpos
  have h12 : p.quadRoot1 < p.quadRoot2 := by
    rw [quadRoot1, quadRoot2]
    exact div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos p.hσ)
  have h0_lt : 0 < p.quadRoot1 := by
    rw [quadRoot1]
    refine div_pos ?_ (sq_pos_of_pos p.hσ)
    have hlt : Real.sqrt p.quadDisc < p.β := by
      have hsq : Real.sqrt p.quadDisc ^ 2 < p.β ^ 2 := by
        rw [Real.sq_sqrt hΔpos.le, quadDisc]
        have hpos2 : 0 < 2 * p.σ ^ 2 * (p.μ + p.γ) :=
          mul_pos (mul_pos zero_lt_two (sq_pos_of_pos p.hσ)) p.add_pos_rates
        linarith
      nlinarith [p.hβ, hsqrt_pos]
    linarith
  have hg_carry : 0 < p.quadG (p.Λ / p.μ) := by
    rw [p.quadG_carrying]
    exact mul_pos p.add_pos_rates (sub_pos.mpr hR)
  rw [p.quadG_factor hR] at hg_carry
  have hc : 0 < (1 / 2) * p.σ ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos p.hσ)
  have hneg_prod : (p.Λ / p.μ - p.quadRoot1) * (p.Λ / p.μ - p.quadRoot2) < 0 := by
    nlinarith
  rcases mul_neg_iff.mp hneg_prod with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h0_lt, sub_pos.mp h1, sub_neg.mp h2⟩
  · exfalso; linarith [sub_neg.mp h1, sub_pos.mp h2]

private lemma quadG_pos_iff_of_lt_carrying (hR : 1 < p.stochasticR0) {x : ℝ}
    (hx : x ≤ p.Λ / p.μ) : 0 < p.quadG x ↔ p.quadRoot1 < x := by
  have ⟨_, _, h2⟩ := p.quadRoot_bounds hR
  have hc : 0 < (1 / 2) * p.σ ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos p.hσ)
  have hx2 : 0 < p.quadRoot2 - x := sub_pos.mpr (lt_of_le_of_lt hx h2)
  have hrew : p.quadG x = ((1 / 2) * p.σ ^ 2 * (p.quadRoot2 - x)) * (x - p.quadRoot1) := by
    rw [p.quadG_factor hR]; ring
  rw [hrew, mul_pos_iff_of_pos_left (mul_pos hc hx2), sub_pos]

private lemma quadG_neg_iff_of_lt_carrying (hR : 1 < p.stochasticR0) {x : ℝ}
    (hx : x ≤ p.Λ / p.μ) : p.quadG x < 0 ↔ x < p.quadRoot1 := by
  have ⟨_, _, h2⟩ := p.quadRoot_bounds hR
  have hc : 0 < (1 / 2) * p.σ ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos p.hσ)
  have hx2 : 0 < p.quadRoot2 - x := sub_pos.mpr (lt_of_le_of_lt hx h2)
  have hrew : -p.quadG x = ((1 / 2) * p.σ ^ 2 * (p.quadRoot2 - x)) * (p.quadRoot1 - x) := by
    rw [p.quadG_factor hR]; ring
  rw [← neg_pos, hrew, mul_pos_iff_of_pos_left (mul_pos hc hx2), sub_pos]

private lemma quadG_eq_zero_iff_of_lt_carrying (hR : 1 < p.stochasticR0) {x : ℝ}
    (hx : x ≤ p.Λ / p.μ) : p.quadG x = 0 ↔ x = p.quadRoot1 := by
  have ⟨_, _, h2⟩ := p.quadRoot_bounds hR
  have hx2 : 0 < p.quadRoot2 - x := sub_pos.mpr (lt_of_le_of_lt hx h2)
  have hrew : p.quadG x = ((1 / 2) * p.σ ^ 2 * (p.quadRoot2 - x)) * (x - p.quadRoot1) := by
    rw [p.quadG_factor hR]; ring
  rw [hrew, mul_eq_zero]
  simp [p.hσ.ne', hx2.ne', sub_eq_zero]

/-- Diagonal profile `r(x) = (Λ / μ - x) e^{-α x}` is continuous on `ℝ`. -/
theorem continuous_diagR : Continuous p.diagR := by
  have h : p.diagR = fun x ↦ (p.Λ / p.μ - x) * Real.exp (-p.α * x) := funext p.diagR_apply
  rw [h]
  fun_prop

/-- Diagonal profile `r(x) = (Λ / μ - x) e^{-α x}` is strictly decreasing on `[0, Λ / μ]`. -/
theorem strictAntiOn_diagR : StrictAntiOn p.diagR (Set.Icc 0 (p.Λ / p.μ)) := by
  intro x _ y hy hxy
  simp only [diagR_apply]
  have h1 : p.Λ / p.μ - y < p.Λ / p.μ - x := by linarith
  have h2 : 0 ≤ p.Λ / p.μ - y := by linarith [hy.2]
  have h3 : Real.exp (-p.α * y) < Real.exp (-p.α * x) :=
    Real.exp_lt_exp.mpr (by nlinarith [p.hα])
  have h4 : 0 < Real.exp (-p.α * y) := Real.exp_pos _
  nlinarith

/-- Unique root existence for `r(ξ) = x₁` on `(0, Λ / μ)` when `R₀ˢ > 1`. -/
theorem existsUnique_diagR_eq_quadRoot1 (hR : 1 < p.stochasticR0) :
    ∃! ξ ∈ Set.Ioo 0 (p.Λ / p.μ), p.diagR ξ = p.quadRoot1 := by
  have ⟨hr0, hr_lt, _⟩ := p.quadRoot_bounds hR
  have h0_val : p.diagR 0 = p.Λ / p.μ := by simp [diagR_apply]
  have hcarry_val : p.diagR (p.Λ / p.μ) = 0 := by simp [diagR_apply]
  have hanti : StrictAntiOn p.diagR (Set.Icc 0 (p.Λ / p.μ)) := p.strictAntiOn_diagR
  have hmem_img : p.quadRoot1 ∈ Set.Icc (p.diagR (p.Λ / p.μ)) (p.diagR 0) := by
    rw [h0_val, hcarry_val]; exact ⟨hr0.le, hr_lt.le⟩
  obtain ⟨ξ, hξ_icc, hξ_eq⟩ :=
    intermediate_value_Icc' p.div_pos_carrying.le p.continuous_diagR.continuousOn hmem_img
  have hξ_ne0 : ξ ≠ 0 := by
    intro h0; rw [h0, h0_val] at hξ_eq; linarith
  have hξ_ne_carry : ξ ≠ p.Λ / p.μ := by
    intro hc; rw [hc, hcarry_val] at hξ_eq; linarith
  have hξ_ioo : ξ ∈ Set.Ioo 0 (p.Λ / p.μ) :=
    ⟨lt_of_le_of_ne hξ_icc.1 (Ne.symm hξ_ne0), lt_of_le_of_ne hξ_icc.2 hξ_ne_carry⟩
  refine ⟨ξ, ⟨hξ_ioo, hξ_eq⟩, fun ξ' ⟨hξ'_ioo, hξ'_eq⟩ ↦ ?_⟩
  exact hanti.injOn (Set.Ioo_subset_Icc_self hξ'_ioo) hξ_icc (hξ'_eq.trans hξ_eq.symm)

/-- Unique root `ξ ∈ (0, Λ / μ)` of `f̃(ξ, ξ) = 0` when `R₀ˢ > 1`. -/
def persistenceRootXi (hR : 1 < p.stochasticR0) : ℝ :=
  (p.existsUnique_diagR_eq_quadRoot1 hR).choose

/-- Properties of `persistenceRootXi`: `ξ ∈ (0, Λ / μ)`, `r(ξ) = x₁`, and `f̃(ξ, ξ) = 0`. -/
theorem persistenceRootXi_spec (hR : 1 < p.stochasticR0) :
    p.persistenceRootXi hR ∈ Set.Ioo 0 (p.Λ / p.μ) ∧
    p.diagR (p.persistenceRootXi hR) = p.quadRoot1 ∧
    p.reducedTildeF (p.persistenceRootXi hR) (p.persistenceRootXi hR) = 0 := by
  have hspec := (p.existsUnique_diagR_eq_quadRoot1 hR).choose_spec.1
  refine ⟨hspec.1, hspec.2, ?_⟩
  have hdiag_eq : p.reducedH (p.persistenceRootXi hR) (p.persistenceRootXi hR) =
      p.diagR (p.persistenceRootXi hR) := rfl
  rw [reducedTildeF_apply, hdiag_eq]
  have ⟨_, hr_lt, _⟩ := p.quadRoot_bounds hR
  exact (p.quadG_eq_zero_iff_of_lt_carrying hR (hspec.2.symm ▸ hr_lt.le)).mpr hspec.2

/-- Unique root `η_y = Λ / μ - x₁ e^{α y} ∈ [y, Λ / μ)` of `f̃(η_y, y) = 0` for `y ∈ [0, ξ]`. -/
def persistenceRootEta (y : ℝ) : ℝ :=
  p.Λ / p.μ - p.quadRoot1 * Real.exp (p.α * y)

/-- **Lemma 2.6** (`LiXiao0131.tex:347-355`, illustrated in Fig. 1 `\label{lemma3.8}`):
When `R₀ˢ > 1`:
1. There is a unique root `ξ ∈ (0, Λ / μ)` of `f̃(ξ, ξ) = 0`.
2. For each `y ∈ [0, ξ]`, `η_y = persistenceRootEta y` is the unique root in `[y, Λ / μ)` of
   `f̃(η_y, y) = 0`.
3. For each `(x, y) ∈ Γ'₀`, `f̃(x, y) > 0` if `y ∈ (0, ξ)` and `x ∈ (y, η_y)`, while
   `f̃(x, y) < 0` if (`y ∈ (0, ξ)` and `x ∈ (η_y, Λ / μ)`) or `y ∈ [ξ, Λ / μ)`.
4. For each `(x, y) ∈ Γ'₀`, `h(x, x) < h(x, y) < h(x, 0) < Λ / μ`. -/
theorem lemma_persistence_aux (hR : 1 < p.stochasticR0) :
    (∃! ξ ∈ Set.Ioo 0 (p.Λ / p.μ), p.reducedTildeF ξ ξ = 0) ∧
    (∀ y ∈ Set.Icc 0 (p.persistenceRootXi hR),
      p.persistenceRootEta y ∈ Set.Ico y (p.Λ / p.μ) ∧
      p.reducedTildeF (p.persistenceRootEta y) y = 0 ∧
      ∀ x ∈ Set.Ico y (p.Λ / p.μ), p.reducedTildeF x y = 0 → x = p.persistenceRootEta y) ∧
    (∀ x y : ℝ, (x, y) ∈ p.reducedDomainQ0 →
      (y ∈ Set.Ioo 0 (p.persistenceRootXi hR) ∧ x ∈ Set.Ioo y (p.persistenceRootEta y) →
        0 < p.reducedTildeF x y) ∧
      ((y ∈ Set.Ioo 0 (p.persistenceRootXi hR) ∧
          x ∈ Set.Ioo (p.persistenceRootEta y) (p.Λ / p.μ)) ∨
        y ∈ Set.Ico (p.persistenceRootXi hR) (p.Λ / p.μ) →
        p.reducedTildeF x y < 0)) ∧
    (∀ x y : ℝ, (x, y) ∈ p.reducedDomainQ0 →
      p.reducedH x x < p.reducedH x y ∧
      p.reducedH x y < p.reducedH x 0 ∧
      p.reducedH x 0 < p.Λ / p.μ) := by
  have ⟨hr0, _, _⟩ := p.quadRoot_bounds hR
  have ⟨hξ_ioo, hξ_diag, hξ_zero⟩ := p.persistenceRootXi_spec hR
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨p.persistenceRootXi hR, ⟨hξ_ioo, hξ_zero⟩, fun ξ' ⟨hξ'_ioo, hξ'_zero⟩ ↦ ?_⟩
    have hle : p.diagR ξ' ≤ p.Λ / p.μ := by
      rw [diagR_apply]
      have h1 : p.Λ / p.μ - ξ' ≤ p.Λ / p.μ := by linarith [hξ'_ioo.1]
      have h2 : Real.exp (-p.α * ξ') ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [p.hα, hξ'_ioo.1])
      nlinarith [Real.exp_pos (-p.α * ξ'), hξ'_ioo.2]
    have hdiag' : p.diagR ξ' = p.quadRoot1 :=
      (p.quadG_eq_zero_iff_of_lt_carrying hR hle).mp hξ'_zero
    exact (p.existsUnique_diagR_eq_quadRoot1 hR).unique ⟨hξ'_ioo, hdiag'⟩ ⟨hξ_ioo, hξ_diag⟩
  · intro y hy
    have hη_lt : p.persistenceRootEta y < p.Λ / p.μ := by
      rw [persistenceRootEta]
      have : 0 < p.quadRoot1 * Real.exp (p.α * y) := mul_pos hr0 (Real.exp_pos _)
      linarith
    have hy_icc : y ∈ Set.Icc 0 (p.Λ / p.μ) := ⟨hy.1, hy.2.trans hξ_ioo.2.le⟩
    have hξ_icc : p.persistenceRootXi hR ∈ Set.Icc 0 (p.Λ / p.μ) :=
      Set.Ioo_subset_Icc_self hξ_ioo
    have hanti_y : p.quadRoot1 ≤ p.diagR y := by
      rw [← hξ_diag]
      exact p.strictAntiOn_diagR.antitoneOn hy_icc hξ_icc hy.2
    have hy_le_η : y ≤ p.persistenceRootEta y := by
      rw [persistenceRootEta]
      rw [diagR_apply] at hanti_y
      have hexp_pos : 0 < Real.exp (-p.α * y) := Real.exp_pos _
      have hexp_mul : Real.exp (p.α * y) * Real.exp (-p.α * y) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith
    have hη_h : p.reducedH (p.persistenceRootEta y) y = p.quadRoot1 := by
      rw [reducedH_apply, persistenceRootEta]
      have hexp_mul : Real.exp (p.α * y) * Real.exp (-p.α * y) = 1 := by
        rw [← Real.exp_add]; simp
      calc
        (p.Λ / p.μ - (p.Λ / p.μ - p.quadRoot1 * Real.exp (p.α * y))) * Real.exp (-p.α * y)
          = p.quadRoot1 * (Real.exp (p.α * y) * Real.exp (-p.α * y)) := by ring
        _ = p.quadRoot1 := by rw [hexp_mul, mul_one]
    have hη_zero : p.reducedTildeF (p.persistenceRootEta y) y = 0 := by
      rw [reducedTildeF_apply, hη_h]
      have ⟨_, hr_lt, _⟩ := p.quadRoot_bounds hR
      exact (p.quadG_eq_zero_iff_of_lt_carrying hR hr_lt.le).mpr rfl
    refine ⟨⟨hy_le_η, hη_lt⟩, hη_zero, fun x hx hxz ↦ ?_⟩
    have hh_le : p.reducedH x y ≤ p.Λ / p.μ := by
      rw [reducedH_apply]
      have h1 : p.Λ / p.μ - x ≤ p.Λ / p.μ := by linarith [hy.1, hx.1]
      have h2 : Real.exp (-p.α * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [p.hα, hy.1])
      nlinarith [Real.exp_pos (-p.α * y), hx.2]
    have hh_eq : p.reducedH x y = p.quadRoot1 :=
      (p.quadG_eq_zero_iff_of_lt_carrying hR hh_le).mp hxz
    rw [reducedH_apply] at hh_eq
    rw [persistenceRootEta]
    have hexp_mul : Real.exp (p.α * y) * Real.exp (-p.α * y) = 1 := by
      rw [← Real.exp_add]; simp
    have hdiff : p.Λ / p.μ - x = p.quadRoot1 * Real.exp (p.α * y) := by
      calc
        p.Λ / p.μ - x = ((p.Λ / p.μ - x) * Real.exp (-p.α * y)) * Real.exp (p.α * y) := by
          rw [mul_assoc, mul_comm (Real.exp (-p.α * y)), hexp_mul, mul_one]
        _ = p.quadRoot1 * Real.exp (p.α * y) := by rw [hh_eq]
    linarith
  · intro x y hxy
    rw [mem_reducedDomainQ0_iff] at hxy
    have hh_le : p.reducedH x y ≤ p.Λ / p.μ := by
      rw [reducedH_apply]
      have h1 : p.Λ / p.μ - x ≤ p.Λ / p.μ := by linarith [hxy.1]
      have h2 : Real.exp (-p.α * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [p.hα, hxy.2.1])
      nlinarith [Real.exp_pos (-p.α * y), hxy.2.2.2]
    have hexp_pos : 0 < Real.exp (-p.α * y) := Real.exp_pos _
    have hexp_mul : Real.exp (p.α * y) * Real.exp (-p.α * y) = 1 := by
      rw [← Real.exp_add]; simp
    refine ⟨?_, ?_⟩
    · rintro ⟨_, hx_lt⟩
      rw [reducedTildeF_apply, p.quadG_pos_iff_of_lt_carrying hR hh_le, reducedH_apply]
      rw [persistenceRootEta] at hx_lt
      calc
        p.quadRoot1 = (p.quadRoot1 * Real.exp (p.α * y)) * Real.exp (-p.α * y) := by
          rw [mul_assoc, hexp_mul, mul_one]
        _ < (p.Λ / p.μ - x) * Real.exp (-p.α * y) :=
          mul_lt_mul_of_pos_right (by linarith [hx_lt.2]) hexp_pos
    · rintro (⟨_, hx_gt⟩ | hy_ge)
      · rw [reducedTildeF_apply, p.quadG_neg_iff_of_lt_carrying hR hh_le, reducedH_apply]
        rw [persistenceRootEta] at hx_gt
        calc
          (p.Λ / p.μ - x) * Real.exp (-p.α * y)
            < (p.quadRoot1 * Real.exp (p.α * y)) * Real.exp (-p.α * y) :=
              mul_lt_mul_of_pos_right (by linarith [hx_gt.1]) hexp_pos
          _ = p.quadRoot1 := by rw [mul_assoc, hexp_mul, mul_one]
      · rw [reducedTildeF_apply, p.quadG_neg_iff_of_lt_carrying hR hh_le]
        have hh_lt_diag : p.reducedH x y < p.diagR y := by
          rw [reducedH_apply, diagR_apply]
          exact mul_lt_mul_of_pos_right (by linarith [hxy.2.2.1]) hexp_pos
        have hdiag_le : p.diagR y ≤ p.quadRoot1 := by
          rw [← hξ_diag]
          exact p.strictAntiOn_diagR.antitoneOn
            (Set.Ioo_subset_Icc_self hξ_ioo) ⟨hξ_ioo.1.le.trans hy_ge.1, hy_ge.2.le⟩ hy_ge.1
        linarith
  · intro x y hxy
    rw [mem_reducedDomainQ0_iff] at hxy
    have hdiff_pos : 0 < p.Λ / p.μ - x := sub_pos.mpr hxy.2.2.2
    have hexp_xy : Real.exp (-p.α * x) < Real.exp (-p.α * y) :=
      Real.exp_lt_exp.mpr (by nlinarith [p.hα, hxy.2.2.1])
    have hexp_y0 : Real.exp (-p.α * y) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [p.hα, hxy.2.1])
    refine ⟨?_, ?_, ?_⟩
    · rw [reducedH_apply, reducedH_apply]
      exact mul_lt_mul_of_pos_left hexp_xy hdiff_pos
    · simp only [reducedH_apply, mul_zero, Real.exp_zero, mul_one]
      simpa only [mul_one] using mul_lt_mul_of_pos_left hexp_y0 hdiff_pos
    · simp only [reducedH_apply, mul_zero, Real.exp_zero, mul_one]
      linarith [hxy.1]

/-- Concavity lower bound on `quadG`: for `a ≤ u ≤ b`, `min (g a) (g b) ≤ g u`. -/
theorem min_quadG_le_of_mem_Icc {a u b : ℝ} (hau : a ≤ u) (hub : u ≤ b) :
    min (p.quadG a) (p.quadG b) ≤ p.quadG u := by
  by_cases hab : a = b
  · subst hab
    have hua : u = a := le_antisymm hub hau
    subst hua
    simp
  · have hab_lt : a < b := lt_of_le_of_ne (hau.trans hub) hab
    have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
    let t : ℝ := (u - a) / (b - a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hau) hba_pos.le
    have ht1 : t ≤ 1 := (div_le_one hba_pos).mpr (sub_le_sub_right hub a)
    have hu_eq : u = (1 - t) * a + t * b := by
      dsimp [t]; field_simp; ring
    have hconc : (1 - t) * p.quadG a + t * p.quadG b ≤ p.quadG ((1 - t) * a + t * b) := by
      rw [quadG_apply, quadG_apply, quadG_apply]
      have hdiff :
          -((1 / 2) * p.σ ^ 2 * ((1 - t) * a + t * b) ^ 2) +
              p.β * ((1 - t) * a + t * b) - p.μ - p.γ -
            ((1 - t) * (-(1 / 2) * p.σ ^ 2 * a ^ 2 + p.β * a - p.μ - p.γ) +
              t * (-(1 / 2) * p.σ ^ 2 * b ^ 2 + p.β * b - p.μ - p.γ)) =
          (1 / 2) * p.σ ^ 2 * t * (1 - t) * (b - a) ^ 2 := by ring
      have hnn : 0 ≤ (1 / 2) * p.σ ^ 2 * t * (1 - t) * (b - a) ^ 2 := by
        have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
        have hσ2 : 0 ≤ (1 / 2) * p.σ ^ 2 := by have := sq_nonneg p.σ; linarith
        exact mul_nonneg (mul_nonneg (mul_nonneg hσ2 ht0) h1t) (sq_nonneg _)
      linarith
    have hmin_le : min (p.quadG a) (p.quadG b) ≤ (1 - t) * p.quadG a + t * p.quadG b := by
      have h1 : (1 - t) * min (p.quadG a) (p.quadG b) ≤ (1 - t) * p.quadG a :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr ht1)
      have h2 : t * min (p.quadG a) (p.quadG b) ≤ t * p.quadG b :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) ht0
      linarith
    rw [hu_eq]
    exact hmin_le.trans hconc

end QuadraticAndDiagR

end StochasticSIRParams

section PersistenceHelpers

private lemma setIntegral_nnvolume_Ioc_eq {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, f s ∂nnvolume = ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), f s.toNNReal := by
  rw [← integral_timeMeasure_eq_setIntegral t f, timeMeasure_def, nnvolume_def]

private lemma continuous_quadG (p : StochasticSIRParams) : Continuous p.quadG := by
  have h1 : p.quadG = fun x ↦ -(1 / 2) * p.σ ^ 2 * x ^ 2 + p.β * x - p.μ - p.γ :=
    funext p.quadG_apply
  rw [h1]
  exact (((continuous_const.mul (continuous_id.pow 2)).add
    (continuous_const.mul continuous_id)).sub continuous_const).sub continuous_const

private lemma continuous_diagR_comp (p : StochasticSIRParams) : Continuous p.diagR := by
  have h1 : p.diagR = fun x ↦ (p.Λ / p.μ - x) * Real.exp (-p.α * x) :=
    funext p.diagR_apply
  rw [h1]
  exact (continuous_const.sub continuous_id).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))

private lemma continuous_driftLogI_comp (p : StochasticSIRParams) {s i : ℝ≥0 → ℝ}
    (hs : Continuous s) (hi : Continuous i) :
    Continuous (fun u : ℝ ↦ p.driftLogI (s u.toNNReal) (i u.toNNReal)) := by
  have h1 : p.driftLogI = fun x y ↦ p.β * Real.exp (-p.α * y) * x - (p.μ + p.γ) -
      (1 / 2) * p.σ ^ 2 * Real.exp (-2 * p.α * y) * x ^ 2 := funext₂ p.driftLogI_apply
  rw [h1]
  have hs' : Continuous (fun u : ℝ ↦ s u.toNNReal) := hs.comp continuous_real_toNNReal
  have hi' : Continuous (fun u : ℝ ↦ i u.toNNReal) := hi.comp continuous_real_toNNReal
  have he1 : Continuous (fun u : ℝ ↦ Real.exp (-p.α * i u.toNNReal)) :=
    Real.continuous_exp.comp (continuous_const.mul hi')
  have he2 : Continuous (fun u : ℝ ↦ Real.exp (-2 * p.α * i u.toNNReal)) :=
    Real.continuous_exp.comp (continuous_const.mul hi')
  exact (((continuous_const.mul he1).mul hs').sub continuous_const).sub
    ((continuous_const.mul he2).mul (hs'.pow 2))

private lemma tendsto_I_atTop_of_drift_ge {T₀ c : ℝ} (hc : 0 < c) {i : ℝ≥0 → ℝ}
    (hi_pos : ∀ t : ℝ≥0, 0 < i t) {l : ℝ → ℝ} {M : ℝ≥0 → ℝ}
    (hdecomp : ∀ t : ℝ≥0,
      Real.log (i t) = Real.log (i 0) + (∫ s in Set.Ioc (0 : ℝ) (t : ℝ), l s) + M t)
    (hM_lim : Tendsto (fun t : ℝ ↦ (1 / t) * M t.toNNReal) atTop (𝓝 0))
    (hl_int : ∀ t : ℝ, 0 ≤ t → IntegrableOn l (Set.Ioc 0 t))
    (hl_ge : ∀ s : ℝ, T₀ < s → c ≤ l s) :
    Tendsto (fun t : ℝ ↦ i t.toNNReal) atTop atTop := by
  let T₁ : ℝ := max T₀ 1
  have hT₁_pos : 0 < T₁ := lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1)
  let C₀ : ℝ := Real.log (i 0) + (∫ s in Set.Ioc 0 T₁, l s) - T₁ * c
  have hM_ev : ∀ᶠ t : ℝ in atTop, |(1 / t) * M t.toNNReal| < c / 4 := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hM_lim (c / 4) (by linarith)
    refine eventually_atTop.mpr ⟨N, fun t ht ↦ ?_⟩
    simpa [Real.dist_eq] using hN t ht
  have hev_log : ∀ᶠ t : ℝ in atTop, (c / 2) * t ≤ Real.log (i t.toNNReal) := by
    filter_upwards [eventually_ge_atTop (max T₁ ((4 * (|C₀| + 1)) / c)), hM_ev] with t ht hMt
    have ht_T₁ : T₁ ≤ t := (le_max_left _ _).trans ht
    have ht_pos : 0 < t := lt_of_lt_of_le hT₁_pos ht_T₁
    have hlog := hdecomp t.toNNReal
    rw [Real.coe_toNNReal t ht_pos.le] at hlog
    have hsplit : ∫ s in Set.Ioc 0 t, l s =
        (∫ s in Set.Ioc 0 T₁, l s) + (∫ s in Set.Ioc T₁ t, l s) := by
      have hunion : Set.Ioc 0 T₁ ∪ Set.Ioc T₁ t = Set.Ioc 0 t :=
        Set.Ioc_union_Ioc_eq_Ioc hT₁_pos.le ht_T₁
      rw [← hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hl_int T₁ hT₁_pos.le)
        ((hl_int t ht_pos.le).mono_set (Set.Ioc_subset_Ioc_left hT₁_pos.le))]
    have hint_ge : (t - T₁) * c ≤ ∫ s in Set.Ioc T₁ t, l s := by
      have hconst : ∫ _ in Set.Ioc T₁ t, c = (t - T₁) * c := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht_T₁]
      rw [← hconst]
      refine setIntegral_mono_on
        (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
        ((hl_int t ht_pos.le).mono_set (Set.Ioc_subset_Ioc_left hT₁_pos.le))
        measurableSet_Ioc fun s hs ↦ hl_ge s (lt_of_le_of_lt (le_max_left T₀ 1) hs.1)
    have hM_bound : -(c / 4) < (1 / t) * M t.toNNReal := (abs_lt.mp hMt).1
    have hC₀_bound : -(c / 4) ≤ (1 / t) * C₀ := by
      have h1 : -(|C₀| + 1) ≤ C₀ := by linarith [neg_abs_le C₀]
      have h2 : (4 * (|C₀| + 1)) / c ≤ t := (le_max_right _ _).trans ht
      have h3 : (|C₀| + 1) / t ≤ c / 4 := by
        rw [div_le_iff₀ ht_pos]
        have h4 : 4 * (|C₀| + 1) ≤ t * c := (div_le_iff₀ hc).mp h2
        linarith
      calc
        -(c / 4) ≤ -((|C₀| + 1) / t) := neg_le_neg h3
        _ = (-(|C₀| + 1)) / t := by ring
        _ ≤ C₀ / t := div_le_div_of_nonneg_right h1 ht_pos.le
        _ = (1 / t) * C₀ := (one_div_mul_eq_div t C₀).symm
    have hlog_ge : C₀ + t * c + M t.toNNReal ≤ Real.log (i t.toNNReal) := by
      have heq : C₀ + t * c = Real.log (i 0) + (∫ s in Set.Ioc 0 T₁, l s) + (t - T₁) * c := by
        dsimp [C₀]; ring
      linarith [hlog, hsplit, hint_ge]
    have hlin : (1 / t) * (C₀ + t * c + M t.toNNReal) =
        (1 / t) * C₀ + c + (1 / t) * M t.toNNReal := by
      field_simp
    have hdiv_ge : c / 2 ≤ (1 / t) * Real.log (i t.toNNReal) := by
      calc
        c / 2 ≤ -(c / 4) + c + -(c / 4) := by linarith
        _ ≤ (1 / t) * C₀ + c + (1 / t) * M t.toNNReal := by linarith
        _ = (1 / t) * (C₀ + t * c + M t.toNNReal) := hlin.symm
        _ ≤ (1 / t) * Real.log (i t.toNNReal) :=
            mul_le_mul_of_nonneg_left hlog_ge (one_div_nonneg.mpr ht_pos.le)
    have hmul := mul_le_mul_of_nonneg_left hdiv_ge ht_pos.le
    have hcancel : t * ((1 / t) * Real.log (i t.toNNReal)) = Real.log (i t.toNNReal) := by
      field_simp
    linarith
  have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp ((c / 2) * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (half_pos hc) tendsto_id)
  refine tendsto_atTop_mono' atTop ?_ hexp_lim
  filter_upwards [hev_log] with t ht
  calc
    Real.exp ((c / 2) * t) ≤ Real.exp (Real.log (i t.toNNReal)) := Real.exp_le_exp.mpr ht
    _ = i t.toNNReal := Real.exp_log (hi_pos _)

private lemma integral_exp_mul_Ioc' {a T₀ t : ℝ} (ha : a ≠ 0) (hTt : T₀ ≤ t) :
    ∫ s in Set.Ioc T₀ t, Real.exp (a * s) = (Real.exp (a * t) - Real.exp (a * T₀)) / a := by
  rw [← intervalIntegral.integral_of_le hTt]
  have hderiv : ∀ x ∈ Set.uIcc T₀ t,
      HasDerivAt (fun u ↦ Real.exp (a * u) / a) (Real.exp (a * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun u ↦ Real.exp (a * u)) (Real.exp (a * x) * a) x := by
      simpa using (HasDerivAt.const_mul a (hasDerivAt_id x)).exp
    simpa [mul_div_cancel_right₀ _ ha] using h1.div_const a
  have hcont : Continuous (fun u ↦ Real.exp (a * u)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable hcont T₀ t)]
  ring

end PersistenceHelpers

namespace IsStochasticSIRSolution

section PersistenceTheorems

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {p : StochasticSIRParams} {S₀ I₀ R₀ : ℝ} {S I R : ℝ≥0 → Ω → ℝ}

/-- **Theorem 2.5**: If `R₀ˢ > 1`, then for any initial value `(S₀, I₀, R₀) ∈ Γ`,
any positive solution `(S, I, R)` exhibits weak persistence almost surely:
* `limsup_{t → ∞} (Λ / μ - S(t)) ≥ ξ` `P`-a.s., where `ξ ∈ (0, Λ / μ)` is the unique root of
  `f̃(ξ, ξ) = 0`, and
* `limsup_{t → ∞} I(t) ≥ (1 + γ / μ)⁻¹ ξ` `P`-a.s. -/
theorem thm_weak_persistence
    (sol : IsStochasticSIRSolution ℱ B P p S₀ I₀ R₀ S I R)
    (h0 : (S₀, I₀, R₀) ∈ p.invariantSimplex)
    (hpos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (S t ω, I t ω, R t ω) ∈ positiveOctant)
    (hR : 1 < p.stochasticR0) :
    (∀ᵐ ω ∂P,
      p.persistenceRootXi hR ≤
        limsup (fun t : ℝ ↦ p.Λ / p.μ - S t.toNNReal ω) atTop) ∧
    (∀ᵐ ω ∂P,
      (1 + p.γ / p.μ)⁻¹ * p.persistenceRootXi hR ≤
        limsup (fun t : ℝ ↦ I t.toNNReal ω) atTop) := by
  have hinv := sol.ae_mem_invariantSimplex_of_ae_pos h0 hpos
  have hito := sol.ae_ito_log_I (hpos.mono fun ω hω t ↦ (hω t).2.1)
  have hslln := sol.ae_tendsto_martingale_log_I_zero hpos
  have htot := sol.ae_totalPopulation_eq
  have hrode := sol.ae_recovered_ode_eq
  have hinit := sol.1
  have hcS := sol.2.1.ae_continuous_X
  have hcI := sol.2.2.1.ae_continuous_X
  let ξ : ℝ := p.persistenceRootXi hR
  have haux := p.lemma_persistence_aux hR
  have ⟨hξ_ioo, hξ_diag, hξ_zero⟩ := p.persistenceRootXi_spec hR
  have hg_carry_pos : 0 < p.quadG (p.Λ / p.μ) := by
    rw [p.quadG_carrying]
    exact mul_pos p.add_pos_rates (sub_pos.mpr hR)
  have hq_weak : ∀ᵐ ω ∂P,
      ξ ≤ limsup (fun t : ℝ ↦ p.Λ / p.μ - S t.toNNReal ω) atTop := by
    filter_upwards [hinit, hpos, hinv, hito, hslln, hcS, hcI]
      with ω ⟨_, hI0, _⟩ hposω hinvω hitoω hsllnω hcSω hcIω
    by_contra hlt
    push Not at hlt
    have hcont_gd : Continuous (fun u : ℝ ↦ p.quadG (p.diagR u)) :=
      (continuous_quadG p).comp (continuous_diagR_comp p)
    have hgd_ξ : p.quadG (p.diagR ξ) = 0 := by
      have h1 : p.reducedTildeF ξ ξ = p.quadG (p.diagR ξ) := by
        rw [p.reducedTildeF_apply, p.reducedH_apply, p.diagR_apply]
      rw [← h1]; exact hξ_zero
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuous_iff.mp hcont_gd ξ (p.quadG (p.Λ / p.μ))
      hg_carry_pos
    let Lq : ℝ := limsup (fun t : ℝ ↦ p.Λ / p.μ - S t.toNNReal ω) atTop
    let ε : ℝ := min (min (δ₁ / 2) (ξ / 2)) ((ξ - Lq) / 2)
    have hε_pos : 0 < ε :=
      lt_min (lt_min (half_pos hδ₁_pos) (half_pos hξ_ioo.1)) (half_pos (sub_pos.mpr hlt))
    have hgd_lt_carry : p.quadG (p.diagR (ξ - ε)) < p.quadG (p.Λ / p.μ) := by
      have hdist : dist (ξ - ε) ξ < δ₁ := by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hε_pos]
        exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hδ₁_pos)
      have hd := hδ₁ (ξ - ε) hdist
      rw [Real.dist_eq, hgd_ξ, sub_zero] at hd
      exact (abs_lt.mp hd).2
    have hgd_pos : 0 < p.quadG (p.diagR (ξ - ε)) := by
      have ⟨hr0, hr_lt, _⟩ := p.quadRoot_bounds hR
      have hε_le_half : ε ≤ ξ / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have hε_lt_ξ : ξ - ε ∈ Set.Icc 0 (p.Λ / p.μ) :=
        ⟨by linarith, by linarith [hξ_ioo.2]⟩
      have hξ_icc : ξ ∈ Set.Icc 0 (p.Λ / p.μ) := Set.Ioo_subset_Icc_self hξ_ioo
      have hzero_icc : (0 : ℝ) ∈ Set.Icc 0 (p.Λ / p.μ) := ⟨le_rfl, p.div_pos_carrying.le⟩
      have h1 : p.quadRoot1 < p.diagR (ξ - ε) := by
        rw [← hξ_diag]
        exact p.strictAntiOn_diagR hε_lt_ξ hξ_icc (by linarith)
      have h2 : p.diagR (ξ - ε) < p.Λ / p.μ := by
        have hz : p.diagR 0 = p.Λ / p.μ := by simp [StochasticSIRParams.diagR_apply]
        rw [← hz]
        exact p.strictAntiOn_diagR hzero_icc hε_lt_ξ (by linarith)
      exact (p.quadG_pos_iff_of_lt_carrying (x := p.diagR (ξ - ε)) hR h2.le).mpr h1
    have hq_bdd : atTop.IsBoundedUnder (· ≤ ·)
        (fun t : ℝ ↦ p.Λ / p.μ - S t.toNNReal ω) := by
      refine isBoundedUnder_of_eventually_le (a := p.Λ / p.μ) ?_
      filter_upwards with t
      have ⟨⟨hSs, _, _⟩, _⟩ := hinvω t.toNNReal
      linarith
    have hLq_lt : Lq < ξ - ε := by
      have : ε ≤ (ξ - Lq) / 2 := min_le_right _ _
      linarith
    have hev_q : ∀ᶠ t : ℝ in atTop, p.Λ / p.μ - S t.toNNReal ω < ξ - ε :=
      eventually_lt_of_limsup_lt hLq_lt hq_bdd
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev_q
    have hI_atTop := tendsto_I_atTop_of_drift_ge (T₀ := max T₀ 0)
      (c := p.quadG (p.diagR (ξ - ε))) hgd_pos (fun t ↦ (hposω t).2.1)
      (fun t ↦ by rw [hI0]; exact hitoω t) hsllnω
      (fun t _ ↦
        ((continuous_driftLogI_comp p hcSω hcIω).continuousOn.integrableOn_Icc).mono_set
          Set.Ioc_subset_Icc_self)
      (fun s hs ↦ by
        have hTs : T₀ ≤ s := (le_max_left T₀ 0).trans hs.le
        have hq_lt := hT₀ s hTs
        have ⟨⟨hSs, hIs, hRs⟩, hsum⟩ := hinvω s.toNNReal
        have hq0 : (p.Λ / p.μ - S s.toNNReal ω, I s.toNNReal ω) ∈ p.reducedDomainQ0 := by
          rw [p.mem_reducedDomainQ0_iff]
          refine ⟨by linarith, hIs, ?_, by linarith⟩
          have : I s.toNNReal ω < I s.toNNReal ω + R s.toNNReal ω := lt_add_of_pos_right _ hRs
          linarith
        have h4 := haux.2.2.2 (p.Λ / p.μ - S s.toNNReal ω) (I s.toNNReal ω) hq0
        have hε_le_half : ε ≤ ξ / 2 := (min_le_left _ _).trans (min_le_right _ _)
        have hq_icc : p.Λ / p.μ - S s.toNNReal ω ∈ Set.Icc 0 (p.Λ / p.μ) :=
          ⟨by linarith, by linarith⟩
        have hε_icc : ξ - ε ∈ Set.Icc 0 (p.Λ / p.μ) :=
          ⟨by linarith, by linarith [hξ_ioo.2]⟩
        have hdiag_ge : p.diagR (ξ - ε) ≤ p.diagR (p.Λ / p.μ - S s.toNNReal ω) :=
          p.strictAntiOn_diagR.antitoneOn hq_icc hε_icc hq_lt.le
        have hdiag_eq_h : p.diagR (p.Λ / p.μ - S s.toNNReal ω) =
            p.reducedH (p.Λ / p.μ - S s.toNNReal ω) (p.Λ / p.μ - S s.toNNReal ω) := rfl
        have hm1 : p.quadG (p.diagR (ξ - ε)) ≤ p.quadG (p.diagR (p.Λ / p.μ - S s.toNNReal ω)) := by
          have := p.min_quadG_le_of_mem_Icc
            (a := p.diagR (ξ - ε)) (b := p.Λ / p.μ)
            (u := p.diagR (p.Λ / p.μ - S s.toNNReal ω))
            hdiag_ge (by linarith [h4.1, h4.2.1, h4.2.2])
          have hmin : min (p.quadG (p.diagR (ξ - ε))) (p.quadG (p.Λ / p.μ)) =
              p.quadG (p.diagR (ξ - ε)) := min_eq_left hgd_lt_carry.le
          linarith
        have hm2 : min (p.quadG (p.diagR (p.Λ / p.μ - S s.toNNReal ω))) (p.quadG (p.Λ / p.μ)) ≤
            p.driftLogI (S s.toNNReal ω) (I s.toNNReal ω) := by
          have h5 := p.min_quadG_le_of_mem_Icc
            (a := p.diagR (p.Λ / p.μ - S s.toNNReal ω)) (b := p.Λ / p.μ)
            (u := p.reducedH (p.Λ / p.μ - S s.toNNReal ω) (I s.toNNReal ω))
            (by rw [hdiag_eq_h]; exact h4.1.le) (by linarith [h4.2.1, h4.2.2])
          have heq_f : p.quadG (p.reducedH (p.Λ / p.μ - S s.toNNReal ω) (I s.toNNReal ω)) =
              p.driftLogI (S s.toNNReal ω) (I s.toNNReal ω) := by
            rw [← p.reducedTildeF_apply, ← p.driftLogI_sub_carrying_eq_reducedTildeF]; ring_nf
          linarith
        have hmin2 : min (p.quadG (p.diagR (p.Λ / p.μ - S s.toNNReal ω))) (p.quadG (p.Λ / p.μ)) ≥
            p.quadG (p.diagR (ξ - ε)) := le_min hm1 hgd_lt_carry.le
        linarith)
    obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (tendsto_atTop.mp hI_atTop (p.Λ / p.μ + 1))
    have hbig := hT₂ (max T₂ 0) (le_max_left _ _)
    have ⟨⟨_, _, _⟩, hsum⟩ := hinvω (max T₂ 0).toNNReal
    have ⟨hSnn, _, hRnn⟩ := hposω (max T₂ 0).toNNReal
    linarith
  refine ⟨hq_weak, ?_⟩
  filter_upwards [hinit, hpos, hinv, htot, hrode, hcI, hq_weak]
    with ω ⟨_, _, hR0⟩ hposω hinvω htotω hrodeω hcIω hqω
  by_contra hlt
  push Not at hlt
  have hfac_pos : 0 < 1 + p.γ / p.μ := by
    have : 0 < p.γ / p.μ := div_pos p.hγ p.hμ
    linarith
  let ξ' : ℝ := (1 + p.γ / p.μ)⁻¹ * ξ
  have hξ'_pos : 0 < ξ' := mul_pos (inv_pos.mpr hfac_pos) hξ_ioo.1
  let LI : ℝ := limsup (fun t : ℝ ↦ I t.toNNReal ω) atTop
  let ε : ℝ := min (ξ' / 2) ((ξ' - LI) / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hξ'_pos) (half_pos (sub_pos.mpr hlt))
  have hI_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun t : ℝ ↦ I t.toNNReal ω) := by
    refine isBoundedUnder_of_eventually_le (a := p.Λ / p.μ) ?_
    filter_upwards with t
    have ⟨⟨hSs, _, hRs⟩, hsum⟩ := hinvω t.toNNReal
    linarith
  have hLI_lt : LI < ξ' - ε := by
    have : ε ≤ (ξ' - LI) / 2 := min_le_right _ _
    linarith
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hLI_lt hI_bdd)
  let T₂ : ℝ := max T₁ 1
  have hT₂_pos : 0 < T₂ := lt_of_lt_of_le zero_lt_one (le_max_right T₁ 1)
  have hint_cont : Continuous (fun s : ℝ ↦ Real.exp (p.μ * s) * I s.toNNReal ω) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hcIω.comp continuous_real_toNNReal)
  let K₁ : ℝ := ∫ s in Set.Ioc 0 T₂, Real.exp (p.μ * s) * I s.toNNReal ω
  have hR_ev : ∀ᶠ t : ℝ in atTop,
      R t.toNNReal ω ≤ (p.γ / p.μ) * (ξ' - ε) + ((1 + p.γ / p.μ) * ε) / 4 := by
    have hexp_lim : Tendsto (fun t : ℝ ↦ (R₀ + p.γ * K₁) * Real.exp (-p.μ * t)) atTop (𝓝 0) := by
      have hneg : Tendsto (fun t : ℝ ↦ -p.μ * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr p.hμ) tendsto_id
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hneg)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hexp_lim (((1 + p.γ / p.μ) * ε) / 4)
      (by positivity)
    filter_upwards [eventually_ge_atTop (max T₂ N)] with t ht
    have ht_T₂ : T₂ ≤ t := (le_max_left _ _).trans ht
    have ht_pos : 0 < t := lt_of_lt_of_le hT₂_pos ht_T₂
    have hode_t := hrodeω t.toNNReal
    rw [Real.coe_toNNReal t ht_pos.le] at hode_t
    have hsplit : ∫ s in Set.Ioc 0 t, Real.exp (p.μ * s) * I s.toNNReal ω =
        K₁ + ∫ s in Set.Ioc T₂ t, Real.exp (p.μ * s) * I s.toNNReal ω := by
      have hunion : Set.Ioc 0 T₂ ∪ Set.Ioc T₂ t = Set.Ioc 0 t :=
        Set.Ioc_union_Ioc_eq_Ioc hT₂_pos.le ht_T₂
      dsimp [K₁]
      rw [← hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (hint_cont.continuousOn.integrableOn_Icc.mono_set
          ((Set.Ioc_subset_Ioc_left hT₂_pos.le).trans Set.Ioc_subset_Icc_self))]
    have hint_tail : ∫ s in Set.Ioc T₂ t, Real.exp (p.μ * s) * I s.toNNReal ω ≤
        (ξ' - ε) * ((Real.exp (p.μ * t) - Real.exp (p.μ * T₂)) / p.μ) := by
      rw [← integral_exp_mul_Ioc' p.hμ.ne' ht_T₂, ← integral_const_mul]
      refine setIntegral_mono_on
        (hint_cont.continuousOn.integrableOn_Icc.mono_set
          ((Set.Ioc_subset_Ioc_left hT₂_pos.le).trans Set.Ioc_subset_Icc_self))
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).continuousOn.integrableOn_Icc.mono_set
          ((Set.Ioc_subset_Ioc_left hT₂_pos.le).trans Set.Ioc_subset_Icc_self))
        measurableSet_Ioc fun s hs ↦ ?_
      have hIs_le : I s.toNNReal ω ≤ ξ' - ε :=
        (hT₁ s (le_trans (le_max_left T₁ 1) hs.1.le)).le
      have hmul := mul_le_mul_of_nonneg_left hIs_le (Real.exp_pos (p.μ * s)).le
      linarith
    have hfrac_le : (Real.exp (p.μ * t) - Real.exp (p.μ * T₂)) / p.μ ≤ Real.exp (p.μ * t) / p.μ :=
      div_le_div_of_nonneg_right (by linarith [Real.exp_pos (p.μ * T₂)]) p.hμ.le
    have hξ'_sub_nn : 0 ≤ ξ' - ε := by
      have : ε ≤ ξ' / 2 := min_le_left _ _
      linarith
    have hR_le1 : R t.toNNReal ω ≤
        (R₀ + p.γ * K₁) * Real.exp (-p.μ * t) + (p.γ / p.μ) * (ξ' - ε) := by
      have hexp_mul : Real.exp (-p.μ * t) * Real.exp (p.μ * t) = 1 := by
        rw [← Real.exp_add]; simp
      have hmul_le : p.γ * ((ξ' - ε) * ((Real.exp (p.μ * t) - Real.exp (p.μ * T₂)) / p.μ)) ≤
          ((p.γ / p.μ) * (ξ' - ε)) * Real.exp (p.μ * t) := by
        calc
          p.γ * ((ξ' - ε) * ((Real.exp (p.μ * t) - Real.exp (p.μ * T₂)) / p.μ))
            ≤ p.γ * ((ξ' - ε) * (Real.exp (p.μ * t) / p.μ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfrac_le hξ'_sub_nn) p.hγ.le
          _ = ((p.γ / p.μ) * (ξ' - ε)) * Real.exp (p.μ * t) := by ring
      have h1 : Real.exp (p.μ * t) * R t.toNNReal ω ≤
          (R₀ + p.γ * K₁) + ((p.γ / p.μ) * (ξ' - ε)) * Real.exp (p.μ * t) := by
        nlinarith [hode_t, hsplit, hint_tail, p.hγ]
      calc
        R t.toNNReal ω = Real.exp (-p.μ * t) * (Real.exp (p.μ * t) * R t.toNNReal ω) := by
          rw [← mul_assoc, hexp_mul, one_mul]
        _ ≤ Real.exp (-p.μ * t) *
            ((R₀ + p.γ * K₁) + ((p.γ / p.μ) * (ξ' - ε)) * Real.exp (p.μ * t)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = (R₀ + p.γ * K₁) * Real.exp (-p.μ * t) +
            ((p.γ / p.μ) * (ξ' - ε)) * (Real.exp (-p.μ * t) * Real.exp (p.μ * t)) := by ring
        _ = (R₀ + p.γ * K₁) * Real.exp (-p.μ * t) + (p.γ / p.μ) * (ξ' - ε) := by
          rw [hexp_mul, mul_one]
    have hN_t := hN t ((le_max_right _ _).trans ht)
    rw [Real.dist_eq, sub_zero] at hN_t
    linarith [(abs_lt.mp hN_t).2]
  have hQ_ev : ∀ᶠ t : ℝ in atTop,
      p.Λ / p.μ - S t.toNNReal ω ≤ ξ - ((1 + p.γ / p.μ) * ε) / 2 := by
    have hexp_N : Tendsto (fun t : ℝ ↦ (p.Λ / p.μ - (S₀ + I₀ + R₀)) * Real.exp (-p.μ * t))
        atTop (𝓝 0) := by
      have hneg : Tendsto (fun t : ℝ ↦ -p.μ * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr p.hμ) tendsto_id
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hneg)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hexp_N (((1 + p.γ / p.μ) * ε) / 4)
      (by positivity)
    filter_upwards [eventually_ge_atTop (max T₁ N₂), hR_ev] with t ht hRt
    have ht_T₁ : T₁ ≤ t := (le_max_left _ _).trans ht
    have hIt_le : I t.toNNReal ω ≤ ξ' - ε := (hT₁ t ht_T₁).le
    have hNt := htotω t.toNNReal
    have hN₂_t := hN₂ t ((le_max_right _ _).trans ht)
    rw [Real.dist_eq, sub_zero] at hN₂_t
    have hfac_id : (1 + p.γ / p.μ) * (ξ' - ε) = ξ - (1 + p.γ / p.μ) * ε := by
      dsimp [ξ']
      have : (1 + p.γ / p.μ) * ((1 + p.γ / p.μ)⁻¹ * ξ) = ξ := by
        rw [← mul_assoc, mul_inv_cancel₀ hfac_pos.ne', one_mul]
      linarith [show (1 + p.γ / p.μ) * (ξ' - ε) =
        (1 + p.γ / p.μ) * ξ' - (1 + p.γ / p.μ) * ε by ring]
    have hQ_eq : p.Λ / p.μ - S t.toNNReal ω =
        I t.toNNReal ω + R t.toNNReal ω +
          (p.Λ / p.μ - (S₀ + I₀ + R₀)) * Real.exp (-p.μ * (t.toNNReal : ℝ)) := by
      linarith
    have hexp_bound : (p.Λ / p.μ - (S₀ + I₀ + R₀)) * Real.exp (-p.μ * (t.toNNReal : ℝ)) ≤
        ((1 + p.γ / p.μ) * ε) / 4 := by
      by_cases ht0 : 0 ≤ t
      · rw [Real.coe_toNNReal t ht0]
        linarith [(abs_lt.mp hN₂_t).2]
      · push Not at ht0
        have h0_t := hN₂ 0 (le_trans (le_max_right T₁ N₂) (le_trans ht ht0.le))
        rw [Real.dist_eq, sub_zero, mul_zero, Real.exp_zero, mul_one] at h0_t
        rw [Real.toNNReal_of_nonpos ht0.le, NNReal.coe_zero, mul_zero, Real.exp_zero, mul_one]
        linarith [(abs_lt.mp h0_t).2]
    have hsum_IR : I t.toNNReal ω + R t.toNNReal ω ≤
        (1 + p.γ / p.μ) * (ξ' - ε) + ((1 + p.γ / p.μ) * ε) / 4 := by
      have : I t.toNNReal ω + R t.toNNReal ω ≤
          (ξ' - ε) + ((p.γ / p.μ) * (ξ' - ε) + ((1 + p.γ / p.μ) * ε) / 4) := by linarith
      linarith [show (ξ' - ε) + (p.γ / p.μ) * (ξ' - ε) = (1 + p.γ / p.μ) * (ξ' - ε) by ring]
    linarith
  have hcobdd : atTop.IsCoboundedUnder (· ≤ ·)
      (fun t : ℝ ↦ p.Λ / p.μ - S t.toNNReal ω) := by
    refine isCoboundedUnder_le_of_eventually_le atTop (x := 0) ?_
    filter_upwards with t
    have ⟨⟨hSs, hIs, hRs⟩, hsum⟩ := hinvω t.toNNReal
    linarith
  have hlimsup_le : limsup (fun t : ℝ ↦ p.Λ / p.μ - S t.toNNReal ω) atTop ≤
      ξ - ((1 + p.γ / p.μ) * ε) / 2 :=
    limsup_le_of_le hcobdd hQ_ev
  have : 0 < ((1 + p.γ / p.μ) * ε) / 2 := by positivity
  linarith

private lemma mean_persistence_algebraic_id (p : StochasticSIRParams)
    (t dSI dR intS intI intR : ℝ)
    (hSI : dSI = p.Λ * t - p.μ * intS - (p.μ + p.γ) * intI)
    (hR : dR = p.γ * intI - p.μ * intR) :
    (p.β * (p.μ + p.γ) / p.μ - (p.α * p.β * p.Λ * p.γ) / (4 * p.μ ^ 2)) * intI +
      (p.β / p.μ) * dSI + ((p.α * p.β * p.Λ) / (4 * p.μ ^ 2)) * dR =
    ((p.μ + p.γ) *
      (p.stochasticR0 - 1 - (p.α * p.β * p.Λ ^ 2) / (4 * p.μ ^ 2 * (p.μ + p.γ)))) * t -
      (p.β * intS - ((p.α * p.β * p.Λ ^ 2) / (4 * p.μ ^ 2)) * t +
        ((p.α * p.β * p.Λ) / (4 * p.μ)) * intR -
        (p.μ + p.γ) * t - (1 / 2) * p.σ ^ 2 * (p.Λ / p.μ) ^ 2 * t) := by
  rw [hSI, hR, StochasticSIRParams.stochasticR0_def]
  have hμ : p.μ ≠ 0 := p.hμ.ne'
  have hrates : p.μ + p.γ ≠ 0 := p.add_pos_rates.ne'
  field_simp
  ring

private lemma driftLogI_mean_persistence_pointwise (p : StochasticSIRParams)
    {s i r : ℝ} (hmem : (s, i, r) ∈ p.invariantSimplex) :
    p.β * s - (p.α * p.β * p.Λ ^ 2) / (4 * p.μ ^ 2) +
      ((p.α * p.β * p.Λ) / (4 * p.μ)) * r -
      (p.μ + p.γ) - (1 / 2) * p.σ ^ 2 * (p.Λ / p.μ) ^ 2 ≤ p.driftLogI s i := by
  obtain ⟨⟨hs, hi, hr⟩, hsum⟩ := hmem
  rw [p.driftLogI_apply]
  have hexp1 : 1 - p.α * i ≤ Real.exp (-p.α * i) := by
    linarith [Real.add_one_le_exp (-p.α * i)]
  have hterm1 : p.β * (1 - p.α * i) * s ≤ p.β * Real.exp (-p.α * i) * s :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp1 p.hβ.le) hs.le
  have hIS_le : i * s ≤ p.Λ ^ 2 / (4 * p.μ ^ 2) - (p.Λ / (4 * p.μ)) * r := by
    have h4 : 4 * (i * s) ≤ (p.Λ / p.μ - r) ^ 2 := by
      nlinarith [sq_nonneg (i - s)]
    have hRsq : r ^ 2 ≤ (p.Λ / p.μ) * r := by
      nlinarith
    have hμne : p.μ ≠ 0 := p.hμ.ne'
    have hexp_sq : (p.Λ / p.μ - r) ^ 2 ≤ p.Λ ^ 2 / p.μ ^ 2 - (p.Λ / p.μ) * r := by
      have hid : (p.Λ / p.μ - r) ^ 2 =
          p.Λ ^ 2 / p.μ ^ 2 - 2 * (p.Λ / p.μ) * r + r ^ 2 := by
        field_simp; ring
      linarith
    have hdiv4 : (p.Λ ^ 2 / p.μ ^ 2 - (p.Λ / p.μ) * r) / 4 =
        p.Λ ^ 2 / (4 * p.μ ^ 2) - (p.Λ / (4 * p.μ)) * r := by
      field_simp
    linarith
  have hterm1b :
      p.β * s - (p.α * p.β * p.Λ ^ 2) / (4 * p.μ ^ 2) +
        ((p.α * p.β * p.Λ) / (4 * p.μ)) * r ≤ p.β * (1 - p.α * i) * s := by
    have hmul_ab := mul_le_mul_of_nonneg_left hIS_le (mul_nonneg p.hα.le p.hβ.le)
    have hlin_id : p.β * (1 - p.α * i) * s = p.β * s - (p.α * p.β) * (i * s) := by ring
    have hlin_rhs : (p.α * p.β) * (p.Λ ^ 2 / (4 * p.μ ^ 2) - (p.Λ / (4 * p.μ)) * r) =
        (p.α * p.β * p.Λ ^ 2) / (4 * p.μ ^ 2) - ((p.α * p.β * p.Λ) / (4 * p.μ)) * r := by
      ring
    linarith
  have hexp2 : Real.exp (-2 * p.α * i) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [p.hα, hi])
  have hSsq : s ^ 2 ≤ (p.Λ / p.μ) ^ 2 := by
    nlinarith [p.div_pos_carrying]
  have hterm2 : (1 / 2) * p.σ ^ 2 * Real.exp (-2 * p.α * i) * s ^ 2 ≤
      (1 / 2) * p.σ ^ 2 * (p.Λ / p.μ) ^ 2 := by
    have hσ2 : 0 ≤ (1 / 2) * p.σ ^ 2 := by have := sq_nonneg p.σ; linarith
    calc
      (1 / 2) * p.σ ^ 2 * Real.exp (-2 * p.α * i) * s ^ 2
        ≤ ((1 / 2) * p.σ ^ 2 * 1) * s ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp2 hσ2) (sq_nonneg s)
      _ = (1 / 2) * p.σ ^ 2 * s ^ 2 := by ring
      _ ≤ (1 / 2) * p.σ ^ 2 * (p.Λ / p.μ) ^ 2 := mul_le_mul_of_nonneg_left hSsq hσ2
  linarith

private lemma setIntegral_SI_sum_rhs (p : StochasticSIRParams) {t : ℝ} (ht : 0 ≤ t)
    {fS fI : ℝ → ℝ} (hintS : IntegrableOn fS (Set.Ioc 0 t))
    (hintI : IntegrableOn fI (Set.Ioc 0 t)) :
    (∫ s in Set.Ioc 0 t,
      ((p.Λ - p.β * Real.exp (-p.α * fI s) * fS s * fI s - p.μ * fS s) +
        (p.β * Real.exp (-p.α * fI s) * fS s * fI s - (p.μ + p.γ) * fI s))) =
    p.Λ * t - p.μ * (∫ s in Set.Ioc 0 t, fS s) -
      (p.μ + p.γ) * (∫ s in Set.Ioc 0 t, fI s) := by
  have hcL : IntegrableOn (fun _ : ℝ ↦ p.Λ) (Set.Ioc 0 t) :=
    integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  have hcongr :
      (∫ s in Set.Ioc 0 t,
        ((p.Λ - p.β * Real.exp (-p.α * fI s) * fS s * fI s - p.μ * fS s) +
          (p.β * Real.exp (-p.α * fI s) * fS s * fI s - (p.μ + p.γ) * fI s))) =
      ∫ s in Set.Ioc 0 t, (p.Λ + (-p.μ * fS s + -(p.μ + p.γ) * fI s)) :=
    setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by ring
  have h1 := integral_add hcL ((hintS.const_mul (-p.μ)).add (hintI.const_mul (-(p.μ + p.γ))))
  have h2 := integral_add (hintS.const_mul (-p.μ)) (hintI.const_mul (-(p.μ + p.γ)))
  dsimp only [Pi.add_apply] at h1
  rw [hcongr, h1, h2, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht, sub_zero,
    integral_const_mul, integral_const_mul]
  ring

private lemma setIntegral_mean_persistence_rhs (p : StochasticSIRParams) {t : ℝ} (ht : 0 ≤ t)
    {fS fR : ℝ → ℝ} (hintS : IntegrableOn fS (Set.Ioc 0 t))
    (hintR : IntegrableOn fR (Set.Ioc 0 t)) :
    (∫ s in Set.Ioc 0 t,
      (p.β * fS s - (p.α * p.β * p.Λ ^ 2) / (4 * p.μ ^ 2) +
        ((p.α * p.β * p.Λ) / (4 * p.μ)) * fR s -
        (p.μ + p.γ) - (1 / 2) * p.σ ^ 2 * (p.Λ / p.μ) ^ 2)) =
    p.β * (∫ s in Set.Ioc 0 t, fS s) -
      ((p.α * p.β * p.Λ ^ 2) / (4 * p.μ ^ 2)) * t +
      ((p.α * p.β * p.Λ) / (4 * p.μ)) * (∫ s in Set.Ioc 0 t, fR s) -
      (p.μ + p.γ) * t - (1 / 2) * p.σ ^ 2 * (p.Λ / p.μ) ^ 2 * t := by
  let c₀ : ℝ := -(p.α * p.β * p.Λ ^ 2) / (4 * p.μ ^ 2) - (p.μ + p.γ) -
    (1 / 2) * p.σ ^ 2 * (p.Λ / p.μ) ^ 2
  let kR : ℝ := (p.α * p.β * p.Λ) / (4 * p.μ)
  have hc_int : IntegrableOn (fun _ : ℝ ↦ c₀) (Set.Ioc 0 t) :=
    integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  have hcongr :
      (∫ s in Set.Ioc 0 t,
        (p.β * fS s - (p.α * p.β * p.Λ ^ 2) / (4 * p.μ ^ 2) +
          ((p.α * p.β * p.Λ) / (4 * p.μ)) * fR s -
          (p.μ + p.γ) - (1 / 2) * p.σ ^ 2 * (p.Λ / p.μ) ^ 2)) =
      ∫ s in Set.Ioc 0 t, ((p.β * fS s + kR * fR s) + c₀) :=
    setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by dsimp [c₀, kR]; ring
  have h1 := integral_add ((hintS.const_mul p.β).add (hintR.const_mul kR)) hc_int
  have h2 := integral_add (hintS.const_mul p.β) (hintR.const_mul kR)
  dsimp only [Pi.add_apply] at h1
  rw [hcongr, h1, h2, integral_const_mul, integral_const_mul,
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht, sub_zero]
  dsimp [c₀, kR]
  ring

/-- **Theorem 2.7**: If `R₀ˢ > 1 + α β Λ² / (4 μ² (μ + γ))`, then for any initial
value `(S₀, I₀, R₀) ∈ Γ`, any positive solution `(S, I, R)` is persistent in the mean almost
surely:
`liminf_{t → ∞} ⟨I(t)⟩ > (μ / β) (R₀ˢ - 1 - α β Λ² / (4 μ² (μ + γ))) > 0`. -/
theorem thm_mean_persistence
    (sol : IsStochasticSIRSolution ℱ B P p S₀ I₀ R₀ S I R)
    (h0 : (S₀, I₀, R₀) ∈ p.invariantSimplex)
    (hpos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (S t ω, I t ω, R t ω) ∈ positiveOctant)
    (hR : 1 + (p.α * p.β * p.Λ ^ 2) / (4 * p.μ ^ 2 * (p.μ + p.γ)) < p.stochasticR0) :
    0 < (p.μ / p.β) *
      (p.stochasticR0 - 1 - (p.α * p.β * p.Λ ^ 2) / (4 * p.μ ^ 2 * (p.μ + p.γ))) ∧
    ∀ᵐ ω ∂P,
      (p.μ / p.β) *
        (p.stochasticR0 - 1 - (p.α * p.β * p.Λ ^ 2) / (4 * p.μ ^ 2 * (p.μ + p.γ))) <
        liminf (fun t : ℝ ↦ timeAvg (fun s ↦ I s.toNNReal ω) t) atTop := by
  let θ : ℝ :=
    (p.μ / p.β) * (p.stochasticR0 - 1 - (p.α * p.β * p.Λ ^ 2) / (4 * p.μ ^ 2 * (p.μ + p.γ)))
  have hθ_pos : 0 < θ :=
    mul_pos (div_pos p.hμ p.hβ) (by linarith)
  refine ⟨hθ_pos, ?_⟩
  have hinv := sol.ae_mem_invariantSimplex_of_ae_pos h0 hpos
  have hito := sol.ae_ito_log_I (hpos.mono fun ω hω t ↦ (hω t).2.1)
  have hslln := sol.ae_tendsto_martingale_log_I_zero hpos
  have hinit := sol.1
  have hcS := sol.2.1.ae_continuous_X
  have hcI := sol.2.2.1.ae_continuous_X
  have hcR := sol.2.2.2.ae_continuous_X
  have hB := sol.2.1.isFilteredPreBrownian
  have hcB := sol.2.1.ae_continuous_W
  let C_I : ℝ := p.β * (p.μ + p.γ) / p.μ - (p.α * p.β * p.Λ * p.γ) / (4 * p.μ ^ 2)
  let K₀ : ℝ := (p.μ + p.γ) *
    (p.stochasticR0 - 1 - (p.α * p.β * p.Λ ^ 2) / (4 * p.μ ^ 2 * (p.μ + p.γ)))
  have hK₀_pos : 0 < K₀ :=
    mul_pos p.add_pos_rates (by linarith)
  have hCI_pos : 0 < C_I := by
    have hR_raw := hR
    rw [StochasticSIRParams.stochasticR0_def] at hR_raw
    have hnoise_pos : 0 < p.σ ^ 2 * p.Λ ^ 2 / (2 * p.μ ^ 2 * (p.μ + p.γ)) :=
      div_pos (mul_pos (sq_pos_of_pos p.hσ) (sq_pos_of_pos p.hΛ))
        (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos p.hμ)) p.add_pos_rates)
    have h1 : (p.α * p.β * p.Λ ^ 2) / (4 * p.μ ^ 2 * (p.μ + p.γ)) <
        p.β * p.Λ / (p.μ * (p.μ + p.γ)) := by linarith
    have hμ : p.μ ≠ 0 := p.hμ.ne'
    have hΛ : p.Λ ≠ 0 := p.hΛ.ne'
    have hrates : p.μ + p.γ ≠ 0 := p.add_pos_rates.ne'
    have hmul := mul_lt_mul_of_pos_left h1 (div_pos (mul_pos p.hμ p.add_pos_rates) p.hΛ)
    have hsimp1 : (p.μ * (p.μ + p.γ) / p.Λ) *
        ((p.α * p.β * p.Λ ^ 2) / (4 * p.μ ^ 2 * (p.μ + p.γ))) =
        (p.α * p.β * p.Λ) / (4 * p.μ) := by field_simp
    have hsimp2 : (p.μ * (p.μ + p.γ) / p.Λ) * (p.β * p.Λ / (p.μ * (p.μ + p.γ))) = p.β := by
      field_simp
    rw [hsimp1, hsimp2] at hmul
    have hmul2 := mul_lt_mul_of_pos_right hmul (div_pos p.add_pos_rates p.hμ)
    have hsimp3 : ((p.α * p.β * p.Λ) / (4 * p.μ)) * ((p.μ + p.γ) / p.μ) =
        (p.α * p.β * p.Λ * p.μ + p.α * p.β * p.Λ * p.γ) / (4 * p.μ ^ 2) := by
      field_simp
    have hrem_pos : 0 < (p.α * p.β * p.Λ * p.μ) / (4 * p.μ ^ 2) :=
      div_pos (mul_pos (mul_pos (mul_pos p.hα p.hβ) p.hΛ) p.hμ)
        (mul_pos (by norm_num) (sq_pos_of_pos p.hμ))
    have hsplit : (p.α * p.β * p.Λ * p.μ + p.α * p.β * p.Λ * p.γ) / (4 * p.μ ^ 2) =
        (p.α * p.β * p.Λ * p.μ) / (4 * p.μ ^ 2) + (p.α * p.β * p.Λ * p.γ) / (4 * p.μ ^ 2) := by
      ring
    have hmul_assoc : p.β * ((p.μ + p.γ) / p.μ) = p.β * (p.μ + p.γ) / p.μ := by ring
    rw [hsimp3, hsplit, hmul_assoc] at hmul2
    dsimp [C_I]
    linarith
  have hθ_lt : θ < K₀ / C_I := by
    rw [lt_div_iff₀ hCI_pos]
    have hX_pos : 0 < p.stochasticR0 - 1 -
        (p.α * p.β * p.Λ ^ 2) / (4 * p.μ ^ 2 * (p.μ + p.γ)) := by linarith
    have hid : θ * C_I = K₀ -
        (p.stochasticR0 - 1 - (p.α * p.β * p.Λ ^ 2) / (4 * p.μ ^ 2 * (p.μ + p.γ))) *
          ((p.α * p.Λ * p.γ) / (4 * p.μ)) := by
      dsimp [θ, C_I, K₀]
      have hμ : p.μ ≠ 0 := p.hμ.ne'
      have hβ : p.β ≠ 0 := p.hβ.ne'
      field_simp
    have hrem_pos : 0 < (p.stochasticR0 - 1 -
        (p.α * p.β * p.Λ ^ 2) / (4 * p.μ ^ 2 * (p.μ + p.γ))) *
        ((p.α * p.Λ * p.γ) / (4 * p.μ)) :=
      mul_pos hX_pos (div_pos (mul_pos (mul_pos p.hα p.hΛ) p.hγ) (mul_pos (by norm_num) p.hμ))
    linarith
  have hlin_diff := hB.localItoIntegral_add_indist hcB
    (H := fun s ω' ↦ -p.σ * Real.exp (-p.α * I s ω') * S s ω' * I s ω')
    (G := fun s ω' ↦ p.σ * Real.exp (-p.α * I s ω') * S s ω' * I s ω')
    sol.2.1.locallyBrownianIntegrable_diff sol.2.2.1.locallyBrownianIntegrable_diff
  filter_upwards [hinit, hpos, hinv, hito, hslln, hcS, hcI, hcR,
    sol.2.1.eq_indist, sol.2.2.1.eq_indist, sol.2.2.2.eq_indist,
    hB.localItoIntegral_zero_indist hcB, hlin_diff]
    with ω ⟨hS0, hI0, hR0⟩ hposω hinvω hitoω hsllnω hcSω hcIω hcRω hSeq hIeq hReq hloc0 hlinω
  let M : ℝ≥0 → ℝ := fun t ↦ hB.localItoIntegral
    (fun s ω' ↦ p.σ * Real.exp (-p.α * I s ω') * S s ω') t ω
  let δ_gap : ℝ := (K₀ / C_I - θ) / 2
  have hδ_pos : 0 < δ_gap := half_pos (sub_pos.mpr hθ_lt)
  have hzero_fn : ((fun s ω' ↦ -p.σ * Real.exp (-p.α * I s ω') * S s ω' * I s ω') +
      (fun s ω' ↦ p.σ * Real.exp (-p.α * I s ω') * S s ω' * I s ω')) = 0 := by
    ext s ω'; simp
  have hev_avg : ∀ᶠ t : ℝ in atTop,
      θ + δ_gap ≤ timeAvg (fun s ↦ I s.toNNReal ω) t := by
    let B_rem : ℝ := (|Real.log (p.Λ / p.μ) - Real.log I₀| +
      (p.β / p.μ) * (4 * (p.Λ / p.μ)) +
      ((p.α * p.β * p.Λ) / (4 * p.μ ^ 2)) * (2 * (p.Λ / p.μ))) / C_I
    have hM_ev : ∀ᶠ t : ℝ in atTop, |(1 / t) * M t.toNNReal| < (C_I * δ_gap) / 2 := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsllnω ((C_I * δ_gap) / 2) (by positivity)
      refine eventually_atTop.mpr ⟨N, fun t ht ↦ ?_⟩
      simpa [M, Real.dist_eq] using hN t ht
    filter_upwards [eventually_ge_atTop (max 1 ((2 * (|B_rem| + 1)) / δ_gap)), hM_ev]
      with t ht hMt
    have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have ht_nn : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht_pos.le
    have hcontS : Continuous (fun s : ℝ ↦ S s.toNNReal ω) := hcSω.comp continuous_real_toNNReal
    have hcontI : Continuous (fun s : ℝ ↦ I s.toNNReal ω) := hcIω.comp continuous_real_toNNReal
    have hcontR : Continuous (fun s : ℝ ↦ R s.toNNReal ω) := hcRω.comp continuous_real_toNNReal
    have hintS : IntegrableOn (fun s : ℝ ↦ S s.toNNReal ω) (Set.Ioc 0 t) :=
      hcontS.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hintI : IntegrableOn (fun s : ℝ ↦ I s.toNNReal ω) (Set.Ioc 0 t) :=
      hcontI.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hintR : IntegrableOn (fun s : ℝ ↦ R s.toNNReal ω) (Set.Ioc 0 t) :=
      hcontR.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hSI_sum : (S t.toNNReal ω - S₀) + (I t.toNNReal ω - I₀) =
        p.Λ * t - p.μ * (∫ s in Set.Ioc 0 t, S s.toNNReal ω) -
          (p.μ + p.γ) * (∫ s in Set.Ioc 0 t, I s.toNNReal ω) := by
      have h1 := hSeq t.toNNReal
      have h2 := hIeq t.toNNReal
      rw [setIntegral_nnvolume_Ioc_eq, ht_nn] at h1 h2
      have hdiff_cancel : hB.localItoIntegral
          (fun s ω' ↦ -p.σ * Real.exp (-p.α * I s ω') * S s ω' * I s ω') t.toNNReal ω +
          hB.localItoIntegral
          (fun s ω' ↦ p.σ * Real.exp (-p.α * I s ω') * S s ω' * I s ω') t.toNNReal ω = 0 := by
        have hlt := hlinω t.toNNReal
        dsimp only [Pi.add_apply] at hlt
        rw [hzero_fn, hloc0 t.toNNReal] at hlt
        exact hlt.symm
      have hint_add :
          (∫ s in Set.Ioc 0 t,
            (p.Λ - p.β * Real.exp (-p.α * I s.toNNReal ω) * S s.toNNReal ω * I s.toNNReal ω -
              p.μ * S s.toNNReal ω)) +
          (∫ s in Set.Ioc 0 t,
            (p.β * Real.exp (-p.α * I s.toNNReal ω) * S s.toNNReal ω * I s.toNNReal ω -
              (p.μ + p.γ) * I s.toNNReal ω)) =
          p.Λ * t - p.μ * (∫ s in Set.Ioc 0 t, S s.toNNReal ω) -
            (p.μ + p.γ) * (∫ s in Set.Ioc 0 t, I s.toNNReal ω) := by
        have hcont1 : Continuous (fun s : ℝ ↦
            p.Λ - p.β * Real.exp (-p.α * I s.toNNReal ω) * S s.toNNReal ω * I s.toNNReal ω -
              p.μ * S s.toNNReal ω) :=
          (continuous_const.sub (((continuous_const.mul
            (Real.continuous_exp.comp (continuous_const.mul hcontI))).mul hcontS).mul hcontI)).sub
            (continuous_const.mul hcontS)
        have hcont2 : Continuous (fun s : ℝ ↦
            p.β * Real.exp (-p.α * I s.toNNReal ω) * S s.toNNReal ω * I s.toNNReal ω -
              (p.μ + p.γ) * I s.toNNReal ω) :=
          (((continuous_const.mul
            (Real.continuous_exp.comp (continuous_const.mul hcontI))).mul hcontS).mul hcontI).sub
            (continuous_const.mul hcontI)
        rw [← integral_add
          (hcont1.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          (hcont2.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)]
        exact setIntegral_SI_sum_rhs p ht_pos.le hintS hintI
      linarith
    have hR_diff : R t.toNNReal ω - R₀ =
        p.γ * (∫ s in Set.Ioc 0 t, I s.toNNReal ω) -
          p.μ * (∫ s in Set.Ioc 0 t, R s.toNNReal ω) := by
      have h3 := hReq t.toNNReal
      rw [setIntegral_nnvolume_Ioc_eq, ht_nn, hloc0 t.toNNReal] at h3
      dsimp only [Pi.zero_apply] at h3
      rw [integral_sub (hintI.const_mul p.γ) (hintR.const_mul p.μ),
        integral_const_mul, integral_const_mul] at h3
      linarith
    have hlog_eq := hitoω t.toNNReal
    rw [ht_nn] at hlog_eq
    have hdrift_ge :
        p.β * (∫ s in Set.Ioc 0 t, S s.toNNReal ω) -
          ((p.α * p.β * p.Λ ^ 2) / (4 * p.μ ^ 2)) * t +
          ((p.α * p.β * p.Λ) / (4 * p.μ)) * (∫ s in Set.Ioc 0 t, R s.toNNReal ω) -
          (p.μ + p.γ) * t - (1 / 2) * p.σ ^ 2 * (p.Λ / p.μ) ^ 2 * t ≤
        ∫ s in Set.Ioc 0 t, p.driftLogI (S s.toNNReal ω) (I s.toNNReal ω) := by
      have hcont_rhs : Continuous (fun s : ℝ ↦
          p.β * S s.toNNReal ω - (p.α * p.β * p.Λ ^ 2) / (4 * p.μ ^ 2) +
            ((p.α * p.β * p.Λ) / (4 * p.μ)) * R s.toNNReal ω -
            (p.μ + p.γ) - (1 / 2) * p.σ ^ 2 * (p.Λ / p.μ) ^ 2) :=
        ((((continuous_const.mul hcontS).sub continuous_const).add
          (continuous_const.mul hcontR)).sub continuous_const).sub continuous_const
      rw [← setIntegral_mean_persistence_rhs p ht_pos.le hintS hintR]
      exact setIntegral_mono_on
        (hcont_rhs.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        ((continuous_driftLogI_comp p hcSω hcIω).continuousOn.integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self)
        measurableSet_Ioc fun s _ ↦
          driftLogI_mean_persistence_pointwise p (hinvω s.toNNReal)
    have hCI_int : C_I * (∫ s in Set.Ioc 0 t, I s.toNNReal ω) ≥
        K₀ * t - (Real.log (I t.toNNReal ω) - Real.log I₀) + M t.toNNReal -
          (p.β / p.μ) * ((S t.toNNReal ω - S₀) + (I t.toNNReal ω - I₀)) -
          ((p.α * p.β * p.Λ) / (4 * p.μ ^ 2)) * (R t.toNNReal ω - R₀) := by
      have hcomb := mean_persistence_algebraic_id p t
        ((S t.toNNReal ω - S₀) + (I t.toNNReal ω - I₀)) (R t.toNNReal ω - R₀)
        (∫ s in Set.Ioc 0 t, S s.toNNReal ω) (∫ s in Set.Ioc 0 t, I s.toNNReal ω)
        (∫ s in Set.Ioc 0 t, R s.toNNReal ω) hSI_sum hR_diff
      have hlog_m : Real.log (I t.toNNReal ω) = Real.log I₀ +
          (∫ s in Set.Ioc 0 t, p.driftLogI (S s.toNNReal ω) (I s.toNNReal ω)) + M t.toNNReal :=
        hlog_eq
      dsimp [C_I, K₀] at hcomb ⊢
      linarith
    have hrem_upper :
        (Real.log (I t.toNNReal ω) - Real.log I₀) +
          (p.β / p.μ) * ((S t.toNNReal ω - S₀) + (I t.toNNReal ω - I₀)) +
          ((p.α * p.β * p.Λ) / (4 * p.μ ^ 2)) * (R t.toNNReal ω - R₀) ≤ C_I * B_rem := by
      have ⟨⟨hSt, hIt, hRt⟩, hsum_t⟩ := hinvω t.toNNReal
      have hlog_le : Real.log (I t.toNNReal ω) - Real.log I₀ ≤
          |Real.log (p.Λ / p.μ) - Real.log I₀| := by
        have := Real.log_le_log hIt (show I t.toNNReal ω ≤ p.Λ / p.μ by linarith)
        linarith [le_abs_self (Real.log (p.Λ / p.μ) - Real.log I₀)]
      have hSI_le : (S t.toNNReal ω - S₀) + (I t.toNNReal ω - I₀) ≤ 4 * (p.Λ / p.μ) := by
        linarith [h0.1.1, h0.1.2.1, h0.1.2.2, h0.2]
      have hR_le : R t.toNNReal ω - R₀ ≤ 2 * (p.Λ / p.μ) := by
        linarith [h0.1.1, h0.1.2.1, h0.1.2.2, h0.2]
      have hmul1 : (p.β / p.μ) * ((S t.toNNReal ω - S₀) + (I t.toNNReal ω - I₀)) ≤
          (p.β / p.μ) * (4 * (p.Λ / p.μ)) :=
        mul_le_mul_of_nonneg_left hSI_le (div_nonneg p.hβ.le p.hμ.le)
      have hmul2 : ((p.α * p.β * p.Λ) / (4 * p.μ ^ 2)) * (R t.toNNReal ω - R₀) ≤
          ((p.α * p.β * p.Λ) / (4 * p.μ ^ 2)) * (2 * (p.Λ / p.μ)) := by
        have hnonneg : 0 ≤ (p.α * p.β * p.Λ) / (4 * p.μ ^ 2) :=
          div_nonneg (mul_nonneg (mul_nonneg p.hα.le p.hβ.le) p.hΛ.le)
            (mul_nonneg (by norm_num) (sq_nonneg p.μ))
        exact mul_le_mul_of_nonneg_left hR_le hnonneg
      have hCI_ne : C_I ≠ 0 := hCI_pos.ne'
      have hB_eq : C_I * B_rem = |Real.log (p.Λ / p.μ) - Real.log I₀| +
          (p.β / p.μ) * (4 * (p.Λ / p.μ)) +
          ((p.α * p.β * p.Λ) / (4 * p.μ ^ 2)) * (2 * (p.Λ / p.μ)) := by
        dsimp [B_rem]; field_simp
      linarith
    have hB_bound : (1 / t) * B_rem ≤ δ_gap / 2 := by
      have h1 : B_rem ≤ |B_rem| + 1 := by linarith [le_abs_self B_rem]
      have h2 : (2 * (|B_rem| + 1)) / δ_gap ≤ t := (le_max_right _ _).trans ht
      have h3 : (|B_rem| + 1) / t ≤ δ_gap / 2 := by
        rw [div_le_iff₀ ht_pos]
        have h4 : 2 * (|B_rem| + 1) ≤ t * δ_gap := (div_le_iff₀ hδ_pos).mp h2
        linarith
      calc
        (1 / t) * B_rem = B_rem / t := one_div_mul_eq_div t B_rem
        _ ≤ (|B_rem| + 1) / t := div_le_div_of_nonneg_right h1 ht_pos.le
        _ ≤ δ_gap / 2 := h3
    have hM_bound : -(δ_gap / 2) < (1 / t) * (M t.toNNReal / C_I) := by
      have h1 : -((C_I * δ_gap) / 2) < (1 / t) * M t.toNNReal := (abs_lt.mp hMt).1
      have h2 : -((C_I * δ_gap) / 2) / C_I < ((1 / t) * M t.toNNReal) / C_I :=
        div_lt_div_of_pos_right h1 hCI_pos
      have h3 : -((C_I * δ_gap) / 2) / C_I = -(δ_gap / 2) := by
        have := hCI_pos.ne'; field_simp
      have h4 : ((1 / t) * M t.toNNReal) / C_I = (1 / t) * (M t.toNNReal / C_I) := by ring
      linarith
    have havg_ge : K₀ / C_I - (1 / t) * B_rem + (1 / t) * (M t.toNNReal / C_I) ≤
        timeAvg (fun s ↦ I s.toNNReal ω) t := by
      rw [timeAvg_apply]
      have h1 : K₀ * t - C_I * B_rem + M t.toNNReal ≤
          C_I * (∫ s in Set.Ioc 0 t, I s.toNNReal ω) := by linarith
      have h2 : (K₀ * t - C_I * B_rem + M t.toNNReal) / (C_I * t) ≤
          (1 / t) * (∫ s in Set.Ioc 0 t, I s.toNNReal ω) := by
        have hdiv := div_le_div_of_nonneg_right h1 (mul_pos hCI_pos ht_pos).le
        have hCI_ne : C_I ≠ 0 := hCI_pos.ne'
        have ht_ne : t ≠ 0 := ht_pos.ne'
        have hsimp : (C_I * (∫ s in Set.Ioc 0 t, I s.toNNReal ω)) / (C_I * t) =
            (1 / t) * (∫ s in Set.Ioc 0 t, I s.toNNReal ω) := by field_simp
        rwa [hsimp] at hdiv
      have hCI_ne : C_I ≠ 0 := hCI_pos.ne'
      have ht_ne : t ≠ 0 := ht_pos.ne'
      have hlin_lhs : (K₀ * t - C_I * B_rem + M t.toNNReal) / (C_I * t) =
          K₀ / C_I - (1 / t) * B_rem + (1 / t) * (M t.toNNReal / C_I) := by
        field_simp
      linarith
    dsimp [δ_gap] at havg_ge hB_bound hM_bound ⊢
    linarith
  have hcobdd : atTop.IsCoboundedUnder (· ≥ ·)
      (fun t : ℝ ↦ timeAvg (fun s ↦ I s.toNNReal ω) t) := by
    refine isCoboundedUnder_ge_of_eventually_le atTop (x := p.Λ / p.μ) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    rw [timeAvg_apply]
    have hconst : ∫ _ in Set.Ioc 0 t, (p.Λ / p.μ) = t * (p.Λ / p.μ) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht_pos.le, sub_zero]
    have hcontI : Continuous (fun s : ℝ ↦ I s.toNNReal ω) := hcIω.comp continuous_real_toNNReal
    have hint_le : ∫ s in Set.Ioc 0 t, I s.toNNReal ω ≤ t * (p.Λ / p.μ) := by
      rw [← hconst]
      refine setIntegral_mono_on
        (hcontI.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
        measurableSet_Ioc fun s _ ↦ ?_
      have ⟨⟨hSs, _, hRs⟩, hsum⟩ := hinvω s.toNNReal
      linarith
    calc
      (1 / t) * (∫ s in Set.Ioc 0 t, I s.toNNReal ω) ≤ (1 / t) * (t * (p.Λ / p.μ)) :=
        mul_le_mul_of_nonneg_left hint_le (one_div_nonneg.mpr ht_pos.le)
      _ = p.Λ / p.μ := by field_simp
  have hliminf_ge : θ + δ_gap ≤
      liminf (fun t : ℝ ↦ timeAvg (fun s ↦ I s.toNNReal ω) t) atTop :=
    le_liminf_of_le hcobdd hev_avg
  linarith

end PersistenceTheorems

end IsStochasticSIRSolution

end Papers.arxiv_2309_08126

end
