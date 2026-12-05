module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Renganathan, Kade E. Carlson,
   "qPOTS: Efficient batch multiobjective Bayesian optimization via Pareto optimal Thompson
   sampling", arXiv:2310.15788, https://arxiv.org/abs/2310.15788. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def

import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Gaussian Tail Inequalities and Discrete-Grid Confidence Band

This module formalizes the one-sided and two-sided Gaussian tail bounds and the multi-round
simultaneous discrete-grid confidence band from Section 3 and Appendix A.2 of Renganathan and
Carlson, *qPOTS: Efficient Batch Multiobjective Bayesian Optimization via Pareto Optimal Thompson
Sampling* (`preprint.tex`, `arXiv:2310.15788`):

- **Gaussian tail inequalities (Appendix A.2, Eqs. (11)–(12))**:
  1. One-sided standard normal tail bound $\mathbb{P}(Z > c) \le \frac{1}{2} e^{-c^2/2}$ for
     $Z \sim \mathcal{N}(0, 1)$ and $c \ge 0$ (`prob_gt_le_half_exp_of_hasGaussianLaw_std`),
     derived from `ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two`.
  2. Two-sided centered Gaussian tail bound $\mathbb{P}(|W| > c \sigma) \le e^{-c^2/2}$ for any
     centered real Gaussian variable `W` (`HasGaussianLaw W P` with `P[W] = 0`) and variance bound
     `Var[W; P] ≤ σ ^ 2` (`0 ≤ σ`, `0 ≤ c`), handling both $\sigma > 0$ and $\sigma = 0$
     (`prob_abs_gt_le_exp_of_hasGaussianLaw`). Note that Eq. (12) in the preprint drops a factor of
     $2$ when passing from the one-sided tail $\mathbb{P}(r > c)$ to the two-sided event
     $|f(x_i) - \mu_{n-1}(x_i)| > a_n \sigma_{n-1}(x_i)$; using the repaired scale
     `gridScaleFactor` $a_n = \sqrt{2 \log(2 K b_n |\tilde{\mathcal{X}}| / \delta)}$ restores the
     $\delta / (2 b_n)$ union-bound budget across all $K$ objectives.
- **Discrete-grid simultaneous confidence band (Eqs. (13)–(14))**:
  for a nonempty finite discretization $\tilde{\mathcal{X}}$, $K \ge 1$ objectives, weights
  $b_n > 0$ with $\sum_{n=0}^\infty 1 / b_n \le 1$, and `a_n = gridScaleFactor δ K |X̃| (b n)`,
  `prob_forall_grid_abs_sub_le_ge` proves that with probability at least $1 - \delta / 2$,
  simultaneously for all $n \in \mathbb{N}$, all $k \in \mathrm{Fin}\,K$, and all $\tilde{x} \in
  \tilde{\mathcal{X}}$, $|f_k(\tilde{x}) - \mu_{k,n}(\tilde{x})| \le a_n \sigma_{k,n}(\tilde{x})$.

## Main declarations

- `Papers.arxiv_2310_15788.prob_gt_le_half_exp_of_hasGaussianLaw_std`,
  `Papers.arxiv_2310_15788.prob_gt_mul_le_half_exp_of_hasGaussianLaw`,
  `Papers.arxiv_2310_15788.prob_abs_gt_le_exp_of_hasGaussianLaw`: one-sided and two-sided
  Gaussian tail bounds.
- `Papers.arxiv_2310_15788.gridScaleFactor`,
  `Papers.arxiv_2310_15788.exp_neg_sq_gridScaleFactor_div_two`,
  `Papers.arxiv_2310_15788.measure_compl_grid_abs_sub_le`,
  `Papers.arxiv_2310_15788.prob_forall_grid_abs_sub_le_ge`: repaired scaling sequence $a_n$ and
  simultaneous multi-round discrete-grid confidence band.

## Source correspondence

All references are to `preprint.tex`:
- Appendix A.2 (Eqs. (11)–(14), lines 686–717): `prob_gt_le_half_exp_of_hasGaussianLaw_std`,
  `prob_gt_mul_le_half_exp_of_hasGaussianLaw`, `prob_abs_gt_le_exp_of_hasGaussianLaw`,
  `gridScaleFactor`, `exp_neg_sq_gridScaleFactor_div_two`, `measure_compl_grid_abs_sub_le`,
  `prob_forall_grid_abs_sub_le_ge`.

## Formalization Notes

See `README.md#formalization-notes` (Section 3) for statement discrepancies in Eq. (12)
(two-sided vs. one-sided Gaussian factor), parenthesis placement in $a_n$, and the $K$-objective
union-bound factor.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2310_15788

private lemma measureReal_ge_one_sub_of_compl_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Set Ω} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hcompl : P Eᶜ ≤ ENNReal.ofReal δ) : 1 - δ ≤ P.real E := by
  have h1 : (1 : ℝ≥0∞) ≤ P E + P Eᶜ := by
    calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ = P (E ∪ Eᶜ) := by rw [Set.union_compl_self]
      _ ≤ P E + P Eᶜ := measure_union_le E Eᶜ
  have h2 : (1 : ℝ≥0∞) ≤ P E + ENNReal.ofReal δ :=
    h1.trans (add_le_add_right hcompl (P E))
  have hsub : ENNReal.ofReal (1 - δ) ≤ P E := by
    have htsub : (1 : ℝ≥0∞) - ENNReal.ofReal δ ≤ P E := tsub_le_iff_right.mpr h2
    have h1eq : (1 : ℝ≥0∞) - ENNReal.ofReal δ = ENNReal.ofReal (1 - δ) := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub _ hδ0]
    rwa [← h1eq]
  rw [measureReal_def]
  have hfin : P E ≠ ⊤ := measure_ne_top P E
  have := ENNReal.toReal_mono hfin hsub
  rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr hδ1)] at this

/-! ### Gaussian Tail Inequalities (Appendix A.2, Eqs. (11)–(12)) -/

section GaussianTails

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **One-sided standard Gaussian tail bound (Eq. (11))**: if `Z : Ω → ℝ` has standard Gaussian law
(`HasGaussianLaw Z P`, `P[Z] = 0`, `Var[Z; P] = 1`), then `P.real {ω | c < Z ω} ≤ (1 / 2) *
exp (-c ^ 2 / 2)` for every `c ≥ 0`. -/
theorem prob_gt_le_half_exp_of_hasGaussianLaw_std {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P)
    (hmean : P[Z] = 0) (hvar : Var[Z; P] = 1) {c : ℝ} (hc : 0 ≤ c) :
    P.real {ω | c < Z ω} ≤ (1 / 2 : ℝ) * Real.exp (-c ^ 2 / 2) := by
  have hZ_meas : AEMeasurable Z P := (HasGaussianLaw.integrable hZ).aemeasurable
  have hmap : P.map Z = gaussianReal 0 1 := by
    rw [hZ.map_eq_gaussianReal, hmean, hvar, Real.toNNReal_one]
  have hprob : P.real {ω | c < Z ω} = gaussianQ c := by
    rw [gaussianQ_eq_measureReal_Ioi, ← hmap,
      map_measureReal_apply_of_aemeasurable hZ_meas measurableSet_Ioi]
    rfl
  rw [hprob]
  exact gaussianQ_le_half_mul_exp_neg_sq_div_two hc

/-- One-sided tail bound for a centered Gaussian variable `W` with `Var[W; P] ≤ σ ^ 2`:
`P.real {ω | c * σ < W ω} ≤ (1 / 2) * exp (-c ^ 2 / 2)` for `c ≥ 0` and `σ ≥ 0`. -/
theorem prob_gt_mul_le_half_exp_of_hasGaussianLaw {W : Ω → ℝ} (hW : HasGaussianLaw W P)
    (hmean : P[W] = 0) {σ c : ℝ} (hσ : 0 ≤ σ) (hc : 0 ≤ c) (hvar : Var[W; P] ≤ σ ^ 2) :
    P.real {ω | c * σ < W ω} ≤ (1 / 2 : ℝ) * Real.exp (-c ^ 2 / 2) := by
  have _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hW_meas : AEMeasurable W P := (HasGaussianLaw.integrable hW).aemeasurable
  have hv_nn : 0 ≤ Var[W; P] := variance_nonneg W P
  rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
  · have hmap : P.map W = Measure.dirac 0 := by
      rw [hW.map_eq_gaussianReal, hmean, ← hv0, Real.toNNReal_zero, gaussianReal_zero_var]
    have hprob : P.real {ω | c * σ < W ω} =
        (Measure.dirac (0 : ℝ)).real (Set.Ioi (c * σ)) := by
      rw [← hmap, map_measureReal_apply_of_aemeasurable hW_meas measurableSet_Ioi]
      rfl
    have hdirac : (Measure.dirac (0 : ℝ)).real (Set.Ioi (c * σ)) = 0 := by
      have hnot : (0 : ℝ) ∉ Set.Ioi (c * σ) := by
        simp only [Set.mem_Ioi, not_lt]
        exact mul_nonneg hc hσ
      simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi, hnot]
    rw [hprob, hdirac]
    positivity
  · set s : ℝ := √(Var[W; P])
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hv_pos
    have hs_le : s ≤ σ := by
      calc s = √(Var[W; P]) := rfl
        _ ≤ √(σ ^ 2) := Real.sqrt_le_sqrt hvar
        _ = σ := Real.sqrt_sq hσ
    let Z : Ω → ℝ := fun ω ↦ s⁻¹ * W ω
    have hZ_gauss : HasGaussianLaw Z P := hW.fun_smul s⁻¹
    have hZ_mean : P[Z] = 0 := by
      change ∫ ω, s⁻¹ * W ω ∂P = 0
      rw [integral_const_mul, hmean, mul_zero]
    have hZ_var : Var[Z; P] = 1 := by
      change Var[fun ω ↦ s⁻¹ * W ω; P] = 1
      rw [variance_const_mul]
      have hs_sq : s ^ 2 = Var[W; P] := Real.sq_sqrt hv_pos.le
      have hs_ne : s ≠ 0 := hs_pos.ne'
      rw [inv_pow, ← hs_sq]
      exact inv_mul_cancel₀ (pow_ne_zero 2 hs_ne)
    have hsub : {ω | c * σ < W ω} ⊆ {ω | c < Z ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Z] at hω ⊢
      have hcs : c * s ≤ c * σ := mul_le_mul_of_nonneg_left hs_le hc
      have hlt : c * s < W ω := hcs.trans_lt hω
      exact (lt_inv_mul_iff₀ hs_pos).mpr (by linarith)
    calc P.real {ω | c * σ < W ω}
        ≤ P.real {ω | c < Z ω} := measureReal_mono hsub
      _ ≤ (1 / 2 : ℝ) * Real.exp (-c ^ 2 / 2) :=
          prob_gt_le_half_exp_of_hasGaussianLaw_std hZ_gauss hZ_mean hZ_var hc

/-- **Two-sided centered Gaussian tail bound (repaired Eq. (12))**: if `W : Ω → ℝ` has centered
Gaussian law (`HasGaussianLaw W P`, `P[W] = 0`) with `Var[W; P] ≤ σ ^ 2`, `0 ≤ σ`, and `0 ≤ c`,
then `P.real {ω | c * σ < |W ω|} ≤ exp (-c ^ 2 / 2)`. -/
theorem prob_abs_gt_le_exp_of_hasGaussianLaw {W : Ω → ℝ} (hW : HasGaussianLaw W P)
    (hmean : P[W] = 0) {σ c : ℝ} (hσ : 0 ≤ σ) (hc : 0 ≤ c) (hvar : Var[W; P] ≤ σ ^ 2) :
    P.real {ω | c * σ < |W ω|} ≤ Real.exp (-c ^ 2 / 2) := by
  have _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hneg : HasGaussianLaw (-W) P := hW.neg
  have hneg_mean : P[-W] = 0 := by
    change ∫ ω, -W ω ∂P = 0
    rw [integral_neg, hmean, neg_zero]
  have hneg_var : Var[-W; P] ≤ σ ^ 2 := by rwa [variance_neg]
  have heq : {ω | c * σ < |W ω|} = {ω | c * σ < W ω} ∪ {ω | c * σ < (-W) ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.neg_apply, lt_abs]
  rw [heq]
  calc P.real ({ω | c * σ < W ω} ∪ {ω | c * σ < (-W) ω})
      ≤ P.real {ω | c * σ < W ω} + P.real {ω | c * σ < (-W) ω} := measureReal_union_le _ _
    _ ≤ (1 / 2 : ℝ) * Real.exp (-c ^ 2 / 2) + (1 / 2 : ℝ) * Real.exp (-c ^ 2 / 2) :=
        add_le_add (prob_gt_mul_le_half_exp_of_hasGaussianLaw hW hmean hσ hc hvar)
          (prob_gt_mul_le_half_exp_of_hasGaussianLaw hneg hneg_mean hσ hc hneg_var)
    _ = Real.exp (-c ^ 2 / 2) := by ring

private lemma measure_le_ofReal_of_measureReal_le [IsProbabilityMeasure P] {E : Set Ω}
    {r : ℝ} (h : P.real E ≤ r) : P E ≤ ENNReal.ofReal r := by
  have hfin : P E ≠ ⊤ := measure_ne_top P E
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal h

end GaussianTails

/-! ### Discrete-Grid Simultaneous Confidence Band (Eqs. (13)–(14)) -/

section DiscreteGrid

/-- Repaired multiobjective discrete-grid confidence scale
`a_n = √(2 * log (2 * K * b_n * M / δ))` for confidence parameter `δ ∈ (0, 1)`, `K` objectives,
grid cardinality `M = |X̃|`, and round weight `b_n`. -/
noncomputable def gridScaleFactor (δ : ℝ) (K M : ℕ) (bn : ℝ) : ℝ :=
  √(2 * Real.log (2 * (K : ℝ) * bn * (M : ℝ) / δ))

/-- Definitional unfolding of `gridScaleFactor`. -/
theorem gridScaleFactor_def (δ : ℝ) (K M : ℕ) (bn : ℝ) :
    gridScaleFactor δ K M bn = √(2 * Real.log (2 * (K : ℝ) * bn * (M : ℝ) / δ)) := rfl

/-- `gridScaleFactor` is always nonnegative. -/
theorem gridScaleFactor_nonneg (δ : ℝ) (K M : ℕ) (bn : ℝ) :
    0 ≤ gridScaleFactor δ K M bn :=
  Real.sqrt_nonneg _

/-- Exponential identity `exp (-(gridScaleFactor δ K M bn) ^ 2 / 2) = δ / (2 * K * bn * M)`
whenever `δ > 0`, `δ ≤ 2`, `K ≥ 1`, `M ≥ 1`, and `bn ≥ 1`. -/
theorem exp_neg_sq_gridScaleFactor_div_two {δ bn : ℝ} {K M : ℕ}
    (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) (hK : 0 < K) (hM : 0 < M) (hbn : 1 ≤ bn) :
    Real.exp (-(gridScaleFactor δ K M bn) ^ 2 / 2) =
      δ / (2 * (K : ℝ) * bn * (M : ℝ)) := by
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hnum_ge : 2 ≤ 2 * (K : ℝ) * bn * (M : ℝ) := by
    have h1 : (2 : ℝ) ≤ 2 * (K : ℝ) := by linarith
    have h2 : 2 * (K : ℝ) ≤ 2 * (K : ℝ) * bn := le_mul_of_one_le_right (by linarith) hbn
    have h3 : 2 * (K : ℝ) * bn ≤ 2 * (K : ℝ) * bn * (M : ℝ) :=
      le_mul_of_one_le_right (by nlinarith) hM1
    exact h1.trans (h2.trans h3)
  have hratio_ge_one : 1 ≤ 2 * (K : ℝ) * bn * (M : ℝ) / δ := by
    rw [one_le_div hδ0]
    exact hδ2.trans hnum_ge
  have hratio_pos : 0 < 2 * (K : ℝ) * bn * (M : ℝ) / δ :=
    lt_of_lt_of_le zero_lt_one hratio_ge_one
  have hlog_nn : 0 ≤ 2 * Real.log (2 * (K : ℝ) * bn * (M : ℝ) / δ) :=
    mul_nonneg zero_le_two (Real.log_nonneg hratio_ge_one)
  rw [gridScaleFactor_def, Real.sq_sqrt hlog_nn]
  have hsimp : -(2 * Real.log (2 * (K : ℝ) * bn * (M : ℝ) / δ)) / 2 =
      -Real.log (2 * (K : ℝ) * bn * (M : ℝ) / δ) := by ring
  rw [hsimp, Real.exp_neg, Real.exp_log hratio_pos, inv_div]

/-- Outer-measure bound on the complement of the simultaneous discrete-grid confidence band
across all rounds `n : ℕ`, objectives `k : Fin K`, and grid points `x ∈ XGrid` (Eq. (14)). -/
theorem measure_compl_grid_abs_sub_le {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} (hK : 0 < K)
    {XGrid : Finset α} (hGrid : XGrid.Nonempty)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    {b : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n) (hb_sum : Summable (fun n ↦ 1 / b n))
    (hb_le_one : (∑' n, 1 / b n) ≤ 1)
    {err : ℕ → Fin K → α → Ω → ℝ} {σ : ℕ → Fin K → α → ℝ}
    (hσ : ∀ n k, ∀ x ∈ XGrid, 0 ≤ σ n k x)
    (hgauss : ∀ n k, ∀ x ∈ XGrid, HasGaussianLaw (err n k x) P)
    (hmean : ∀ n k, ∀ x ∈ XGrid, P[err n k x] = 0)
    (hvar : ∀ n k, ∀ x ∈ XGrid, Var[err n k x; P] ≤ (σ n k x) ^ 2) :
    P {ω | ∀ n : ℕ, ∀ k : Fin K, ∀ x ∈ XGrid,
      |err n k x ω| ≤ gridScaleFactor δ K XGrid.card (b n) * σ n k x}ᶜ ≤
      ENNReal.ofReal (δ / 2) := by
  have hM : 0 < XGrid.card := Finset.card_pos.mpr hGrid
  have hbn_ge_one : ∀ n, 1 ≤ b n := by
    intro n
    have hle : 1 / b n ≤ ∑' m, 1 / b m :=
      hb_sum.le_tsum n (fun m _ ↦ div_nonneg zero_le_one (hb_pos m).le)
    have h1 : 1 / b n ≤ 1 := hle.trans hb_le_one
    rwa [div_le_one (hb_pos n)] at h1
  let a : ℕ → ℝ := fun n ↦ gridScaleFactor δ K XGrid.card (b n)
  let badPt (n : ℕ) (k : Fin K) (x : XGrid) : Set Ω :=
    {ω | a n * σ n k x.1 < |err n k x.1 ω|}
  let badRound (n : ℕ) : Set Ω := ⋃ k : Fin K, ⋃ x : XGrid, badPt n k x
  let badAll : Set Ω := ⋃ n : ℕ, badRound n
  have hpt : ∀ (n : ℕ) (k : Fin K) (x : XGrid),
      P (badPt n k x) ≤ ENNReal.ofReal (δ / (2 * (K : ℝ) * b n * (XGrid.card : ℝ))) := by
    intro n k x
    have hreal := prob_abs_gt_le_exp_of_hasGaussianLaw (hgauss n k x.1 x.2)
      (hmean n k x.1 x.2) (hσ n k x.1 x.2) (gridScaleFactor_nonneg δ K XGrid.card (b n))
      (hvar n k x.1 x.2)
    rw [exp_neg_sq_gridScaleFactor_div_two hδ0 hδ2 hK hM (hbn_ge_one n)] at hreal
    exact measure_le_ofReal_of_measureReal_le hreal
  have hround : ∀ n : ℕ, P (badRound n) ≤ ENNReal.ofReal (δ / (2 * b n)) := by
    intro n
    let c : ℝ := δ / (2 * (K : ℝ) * b n * (XGrid.card : ℝ))
    calc P (badRound n)
        ≤ ∑' k : Fin K, P (⋃ x : XGrid, badPt n k x) := measure_iUnion_le _
      _ = ∑ k : Fin K, P (⋃ x : XGrid, badPt n k x) := tsum_fintype _
      _ ≤ ∑ _k : Fin K, ∑ _x : XGrid, ENNReal.ofReal c := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          calc P (⋃ x : XGrid, badPt n k x)
              ≤ ∑' x : XGrid, P (badPt n k x) := measure_iUnion_le _
            _ = ∑ x : XGrid, P (badPt n k x) := tsum_fintype _
            _ ≤ ∑ _x : XGrid, ENNReal.ofReal c := Finset.sum_le_sum fun x _ ↦ hpt n k x
      _ = (K : ℝ≥0∞) * ((XGrid.card : ℝ≥0∞) * ENNReal.ofReal c) := by
          simp [Finset.sum_const]
      _ = ENNReal.ofReal ((K : ℝ) * ((XGrid.card : ℝ) * c)) := by
          rw [← ENNReal.ofReal_natCast K, ← ENNReal.ofReal_natCast XGrid.card,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ = ENNReal.ofReal (δ / (2 * b n)) := by
          congr 1
          have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
          have hMne : (XGrid.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
          have hbne : b n ≠ 0 := (hb_pos n).ne'
          simp only [c]
          field_simp [hKne, hMne, hbne]
  have hsub_bad : {ω | ∀ n : ℕ, ∀ k : Fin K, ∀ x ∈ XGrid,
      |err n k x ω| ≤ a n * σ n k x}ᶜ ⊆ badAll := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
    rcases hω with ⟨n, k, x, hx, hgt⟩
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hgt⟩⟩⟩
  have hsum_scaled : Summable (fun n ↦ δ / (2 * b n)) := by
    have heq : (fun n ↦ δ / (2 * b n)) = fun n ↦ (δ / 2) * (1 / b n) := by
      ext n; ring
    rw [heq]
    exact hb_sum.mul_left (δ / 2)
  have hterm_nn : ∀ n, 0 ≤ δ / (2 * b n) := fun n ↦
    div_nonneg hδ0.le (mul_nonneg zero_le_two (hb_pos n).le)
  have htsum_le : (∑' n, δ / (2 * b n)) ≤ δ / 2 := by
    have heq : (fun n ↦ δ / (2 * b n)) = fun n ↦ (δ / 2) * (1 / b n) := by
      ext n; ring
    rw [heq, tsum_mul_left]
    exact mul_le_of_le_one_right (by linarith) hb_le_one
  calc P {ω | ∀ n : ℕ, ∀ k : Fin K, ∀ x ∈ XGrid, |err n k x ω| ≤ a n * σ n k x}ᶜ
      ≤ P badAll := measure_mono hsub_bad
    _ ≤ ∑' n : ℕ, P (badRound n) := measure_iUnion_le _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (δ / (2 * b n)) := tsum_le_tsum hround
    _ = ENNReal.ofReal (∑' n : ℕ, δ / (2 * b n)) :=
        (ENNReal.ofReal_tsum_of_nonneg hterm_nn hsum_scaled).symm
    _ ≤ ENNReal.ofReal (δ / 2) := ENNReal.ofReal_le_ofReal htsum_le

/-- **Simultaneous discrete-grid confidence band (repaired Eqs. (13)–(14))**:
with probability at least `1 - δ / 2`, simultaneously for all `n : ℕ`, `k : Fin K`, and
`x ∈ XGrid`, `|err n k x ω| ≤ gridScaleFactor δ K XGrid.card (b n) * σ n k x`. -/
theorem prob_forall_grid_abs_sub_le_ge {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} (hK : 0 < K)
    {XGrid : Finset α} (hGrid : XGrid.Nonempty)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    {b : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n) (hb_sum : Summable (fun n ↦ 1 / b n))
    (hb_le_one : (∑' n, 1 / b n) ≤ 1)
    {err : ℕ → Fin K → α → Ω → ℝ} {σ : ℕ → Fin K → α → ℝ}
    (hσ : ∀ n k, ∀ x ∈ XGrid, 0 ≤ σ n k x)
    (hgauss : ∀ n k, ∀ x ∈ XGrid, HasGaussianLaw (err n k x) P)
    (hmean : ∀ n k, ∀ x ∈ XGrid, P[err n k x] = 0)
    (hvar : ∀ n k, ∀ x ∈ XGrid, Var[err n k x; P] ≤ (σ n k x) ^ 2) :
    1 - δ / 2 ≤ P.real {ω | ∀ n : ℕ, ∀ k : Fin K, ∀ x ∈ XGrid,
      |err n k x ω| ≤ gridScaleFactor δ K XGrid.card (b n) * σ n k x} :=
  measureReal_ge_one_sub_of_compl_le (by linarith) (by linarith)
    (measure_compl_grid_abs_sub_le hK hGrid hδ0 hδ2 hb_pos hb_sum hb_le_one hσ hgauss hmean hvar)

end DiscreteGrid

end Papers.arxiv_2310_15788
