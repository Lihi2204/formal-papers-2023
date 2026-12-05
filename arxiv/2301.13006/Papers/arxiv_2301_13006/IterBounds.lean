module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Yanxi Chen, Yu Huang, Yuejie Chi,
   H. Vincent Poor, Yuxin Chen, "Fast Computation of Optimal Transport via Entropy-Regularized
   Extragradient Methods", arXiv:2301.13006, https://arxiv.org/abs/2301.13006v2, DOI:
   https://doi.org/10.1137/23m1581443. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SimplexMixture.MultiplicativeIter
public import Papers.arxiv_2301_13006.Algorithm

import Mathlib.Analysis.MeanInequalities
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Iterate Bounds, Dual Saturation, and Divergence Estimates

Formalization under standard Lean axioms of the discrete Pinsker inequalities, scalar KL-Sedrakyan
convexity bounds, entrywise primal exponential step bounds, active column sets, backward lower
bounds, dual ratio monotonicity, `τ₀`-step saturation, and `exp (-B)` dual tail estimates of Li,
Chen, Huang, Chi, Poor, and Chen, *Fast Computation of Optimal Transport via Entropy-Regularized
Extragradient Methods* (`arXiv:2301.13006`):

1. **Discrete Pinsker inequalities**: `l1NormVec_sq_le_two_mul_sum_mul_log_div` derived from
   `TauCeti.etvDist_sq_le_two_mul_klDiv` via
   `Optimization.SimplexMixture.klDiv_toPMF_toMeasure_eq_ofReal_sum`, and its 2D `Bool`
   specialization `sq_bool_diff_le_two_mul_sum_mul_log_div` via
   `Optimization.SimplexMixture.two_mul_sq_sub_le_sum_mul_log_div`.
2. **Scalar KL convexity and KL-Sedrakyan lower bound**: `three_mul_sq_sub_one_le`,
   `three_mul_sq_sum_sub_le_sum_mul_kl`, `sum_div_sq_sum_sub_le`, and `sum_mul_sq_sum_sub_le`.
3. **Entrywise exponential update bounds and active column set**: `activeColSet`,
   `otPUpdateStep_le`, `otPMid_le`, `otP_le`, exact `1 + Real.exp (-B)` lower bounds under
   `Real.log (Fintype.card κ) ≤ B` (`otPUpdateStep_ge_of_log_card_le`, `otPMid_ge_of_log_card_le`,
   `otPMid_ge_otP_of_log_card_le`) plus unconstrained-`B` variants (`otPUpdateStep_ge`, `otPMid_ge`,
   `otPMid_ge_otP`), `sum_mul_otPMid_lt_of_mem_activeColSet`, and
   `sum_mul_otP_lt_of_mem_activeColSet`.
4. **Backward lower bounds and early-iteration emptiness**: `sum_mul_otP_sub_le`,
   `sum_mul_otP_sub_ge_of_notMem`, `mem_activeColSet_of_mul_le_one`,
   `eq_activeColSet_of_mul_le_one`, `sum_mul_otPMid_sub_succ_ge_of_notMem_of_log_card_le`, and
   `sum_mul_otPMid_sub_succ_ge_of_notMem`.
5. **Dual ratio monotonicity, saturation, and `exp (-B)` tail bounds**: `otMuUpdateStep_bool_div`,
   `min_mul_exp_le_otMuAdj_bool_div`, `otMuAdj_bool_div_mono_step`,
   `otMuAdj_bool_div_eq_exp_of_forall_step`, `otMuAdj_bool_div_eq_exp_of_notMem`,
   `bool_false_le_exp_neg_of_exp_le_div`, `otMuAdj_neg_le_exp_neg`, `otMuMid_neg_le_exp_neg`, and
   `otMu_neg_le_exp_neg`.
6. **Sharpness witnesses**: sharpness witnesses for `habs` in
   `l1NormVec_sq_le_two_mul_sum_mul_log_div` and `0 ≤ x` in `three_mul_sq_sub_one_le`.

## Main declarations

* `Papers.arxiv_2301_13006.l1NormVec_sq_le_two_mul_sum_mul_log_div`,
  `Papers.arxiv_2301_13006.sq_bool_diff_le_two_mul_sum_mul_log_div`
* `Papers.arxiv_2301_13006.three_mul_sq_sub_one_le`,
  `Papers.arxiv_2301_13006.three_mul_sq_sum_sub_le_sum_mul_kl`,
  `Papers.arxiv_2301_13006.sum_div_sq_sum_sub_le`,
  `Papers.arxiv_2301_13006.sum_mul_sq_sum_sub_le`
* `Papers.arxiv_2301_13006.activeColSet`,
  `Papers.arxiv_2301_13006.otPUpdateStep_le`,
  `Papers.arxiv_2301_13006.otPMid_le`,
  `Papers.arxiv_2301_13006.otP_le`,
  `Papers.arxiv_2301_13006.otPUpdateStep_ge_of_log_card_le`,
  `Papers.arxiv_2301_13006.otPMid_ge_of_log_card_le`,
  `Papers.arxiv_2301_13006.otPMid_ge_otP_of_log_card_le`,
  `Papers.arxiv_2301_13006.otPUpdateStep_ge`,
  `Papers.arxiv_2301_13006.otPMid_ge`,
  `Papers.arxiv_2301_13006.otPMid_ge_otP`,
  `Papers.arxiv_2301_13006.sum_mul_otPMid_lt_of_mem_activeColSet`,
  `Papers.arxiv_2301_13006.sum_mul_otP_lt_of_mem_activeColSet`
* `Papers.arxiv_2301_13006.sum_mul_otP_sub_le`,
  `Papers.arxiv_2301_13006.sum_mul_otP_sub_ge_of_notMem`,
  `Papers.arxiv_2301_13006.mem_activeColSet_of_mul_le_one`,
  `Papers.arxiv_2301_13006.eq_activeColSet_of_mul_le_one`,
  `Papers.arxiv_2301_13006.sum_mul_otPMid_sub_succ_ge_of_notMem_of_log_card_le`,
  `Papers.arxiv_2301_13006.sum_mul_otPMid_sub_succ_ge_of_notMem`
* `Papers.arxiv_2301_13006.otMuUpdateStep_bool_div`,
  `Papers.arxiv_2301_13006.min_mul_exp_le_otMuAdj_bool_div`,
  `Papers.arxiv_2301_13006.otMuAdj_bool_div_mono_step`,
  `Papers.arxiv_2301_13006.otMuAdj_bool_div_eq_exp_of_forall_step`,
  `Papers.arxiv_2301_13006.otMuAdj_bool_div_eq_exp_of_notMem`,
  `Papers.arxiv_2301_13006.bool_false_le_exp_neg_of_exp_le_div`,
  `Papers.arxiv_2301_13006.otMuAdj_neg_le_exp_neg`,
  `Papers.arxiv_2301_13006.otMuMid_neg_le_exp_neg`,
  `Papers.arxiv_2301_13006.otMu_neg_le_exp_neg`

## Source correspondence

Anchored to `arXiv:2301.13006`:
* `analysis.tex` (, lines 230–237; ,
  lines 411–428): `l1NormVec_sq_le_two_mul_sum_mul_log_div`,
  `sq_bool_diff_le_two_mul_sum_mul_log_div`.
* `analysis.tex` (, lines 434–455): `three_mul_sq_sub_one_le`,
  `three_mul_sq_sum_sub_le_sum_mul_kl`, `sum_div_sq_sum_sub_le`, `sum_mul_sq_sum_sub_le`.
* `analysis.tex` (, , ,
  lines 382–385, 459–466, 526–580) and `analysis_part2.tex` (,
  lines 8–12, 80–83): `activeColSet`, `otPUpdateStep_le`, `otPMid_le`, `otP_le`,
  `otPUpdateStep_ge_of_log_card_le`, `otPMid_ge_of_log_card_le`, `otPMid_ge_otP_of_log_card_le`,
  `otPUpdateStep_ge`, `otPMid_ge`, `otPMid_ge_otP`, `sum_mul_otPMid_lt_of_mem_activeColSet`,
  `sum_mul_otP_lt_of_mem_activeColSet`.
* `analysis_part2.tex` (, ,
  , , lines 19–96):
  `sum_mul_otP_sub_le`, `sum_mul_otP_sub_ge_of_notMem`, `mem_activeColSet_of_mul_le_one`,
  `eq_activeColSet_of_mul_le_one`, `sum_mul_otPMid_sub_succ_ge_of_notMem_of_log_card_le`,
  `sum_mul_otPMid_sub_succ_ge_of_notMem`.
* `analysis_part2.tex` (, ,
  , lines 142–282): `otMuUpdateStep_bool_div`,
  `min_mul_exp_le_otMuAdj_bool_div`, `otMuAdj_bool_div_mono_step`,
  `otMuAdj_bool_div_eq_exp_of_forall_step`, `otMuAdj_bool_div_eq_exp_of_notMem`,
  `bool_false_le_exp_neg_of_exp_le_div`, `otMuAdj_neg_le_exp_neg`, `otMuMid_neg_le_exp_neg`,
  `otMu_neg_le_exp_neg`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.Elementwise

namespace Papers.arxiv_2301_13006

/-! ### 1. Discrete Pinsker inequalities -/

section DiscretePinsker

/-- **Discrete Pinsker inequality**: for finite probability
distributions `p, q` with `p ≪ q`, `‖p - q‖₁² ≤ 2 * ∑ a, p a * Real.log (p a / q a)`. -/
theorem l1NormVec_sq_le_two_mul_sum_mul_log_div {α : Type*} [Fintype α]
    {p q : α → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hq : ProbabilityTheory.IsProbDist q) (habs : ∀ a, q a = 0 → p a = 0) :
    GameTheory.l1NormVec (p - q) ^ 2 ≤ 2 * ∑ a, p a * Real.log (p a / q a) := by
  classical
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  let μ := hp.toPMF.toMeasure
  let ν := hq.toPMF.toMeasure
  have hkl :=
    PaperLib.Optimization.SimplexMixture.klDiv_toPMF_toMeasure_eq_ofReal_sum hq hp habs
  have hkl_nn : 0 ≤ ∑ a, p a * Real.log (p a / q a) := by
    have hterm : ∀ a : α, p a - q a ≤ p a * Real.log (p a / q a) := fun a ↦ by
      rcases (hp.nonneg a).eq_or_lt with hpa0 | hpa_pos
      · simp [← hpa0, hq.nonneg a]
      · have hqa_pos : 0 < q a := lt_of_le_of_ne (hq.nonneg a) (Ne.symm (mt (habs a) hpa_pos.ne'))
        have hlog := Real.log_le_sub_one_of_pos (div_pos hqa_pos hpa_pos)
        have hinv : -Real.log (p a / q a) = Real.log (q a / p a) := by
          rw [Real.log_div hpa_pos.ne' hqa_pos.ne', Real.log_div hqa_pos.ne' hpa_pos.ne']; ring
        have hmul := mul_le_mul_of_nonneg_left (hinv.symm ▸ hlog) hpa_pos.le
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hpa_pos.ne'] at hmul
        linarith
    have hsum_le := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ hterm a
    rw [Finset.sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one, sub_self] at hsum_le
    exact hsum_le
  have hetv : MeasureTheory.etvDist μ ν = ENNReal.ofReal (GameTheory.l1NormVec (p - q)) := by
    rw [GameTheory.l1NormVec_eq_two_mul_tvDistVec,
      ProbabilityTheory.two_mul_tvDistVec_eq_tvDist hp hq, MeasureTheory.tvDist,
      ENNReal.ofReal_toReal (MeasureTheory.etvDist_ne_top μ ν)]
  have hpin := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := μ) (ν := ν)
  rw [hetv, hkl, ← ENNReal.ofReal_pow (GameTheory.l1NormVec_nonneg _),
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at hpin
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) hkl_nn)).mp hpin

/-- **2D `Bool` Pinsker inequality**: for `Bool` probability
distributions `μ₁, μ₂` with `μ₁ ≪ μ₂`,
`(μ₁ true - μ₁ false - μ₂ true + μ₂ false) ^ 2 ≤ 2 * ∑ b : Bool, μ₁ b * Real.log (μ₁ b / μ₂ b)`. -/
theorem sq_bool_diff_le_two_mul_sum_mul_log_div
    {μ₁ μ₂ : Bool → ℝ} (hμ₁ : ProbabilityTheory.IsProbDist μ₁)
    (hμ₂ : ProbabilityTheory.IsProbDist μ₂) (habs : ∀ b, μ₂ b = 0 → μ₁ b = 0) :
    (μ₁ true - μ₁ false - μ₂ true + μ₂ false) ^ 2 ≤
      2 * ∑ b : Bool, μ₁ b * Real.log (μ₁ b / μ₂ b) := by
  have hsum1 : μ₁ true + μ₁ false = 1 := by simpa [Fintype.sum_bool] using hμ₁.sum_eq_one
  have hsum2 : μ₂ true + μ₂ false = 1 := by simpa [Fintype.sum_bool] using hμ₂.sum_eq_one
  have hdiff_eq : μ₁ true - μ₁ false - μ₂ true + μ₂ false = 2 * (μ₁ true - μ₂ true) := by linarith
  have hcoord :=
    PaperLib.Optimization.SimplexMixture.two_mul_sq_sub_le_sum_mul_log_div hμ₂ hμ₁ habs true
  rw [hdiff_eq, mul_pow]
  linarith

end DiscretePinsker

/-! ### 2. Scalar KL convexity and KL-Sedrakyan lower bound -/

section KLSedrakyan

variable {ι κ : Type*}

/-- Scalar KL quadratic lower bound: for all `0 ≤ x`,
`3 * (x - 1) ^ 2 ≤ 2 * (x + 2) * (x * Real.log x - x + 1)`. -/
theorem three_mul_sq_sub_one_le {x : ℝ} (hx : 0 ≤ x) :
    3 * (x - 1) ^ 2 ≤ 2 * (x + 2) * (x * Real.log x - x + 1) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · norm_num
  let φ : ℝ → ℝ := fun y ↦ 2 * (y + 2) * (y * Real.log y - y + 1) - 3 * (y - 1) ^ 2
  let φ' : ℝ → ℝ := fun y ↦ 4 * (y + 1) * Real.log y - 8 * (y - 1)
  let φ'' : ℝ → ℝ := fun y ↦ 4 * (Real.log y + y⁻¹ - 1)
  have hφ : ∀ y : ℝ, y ≠ 0 → HasDerivAt φ (φ' y) y := fun y hy ↦ by
    have hlog := Real.hasDerivAt_log hy
    have h1 := (((hasDerivAt_id' y).mul hlog).sub (hasDerivAt_id' y)).add_const 1
    have h2 := ((hasDerivAt_id' y).add_const 2).const_mul 2
    have h3 := (((hasDerivAt_id' y).sub_const 1).pow 2).const_mul 3
    convert (h2.mul h1).sub h3 using 1
    simp only [φ', mul_inv_cancel₀ hy, Pi.sub_apply, Pi.mul_apply]
    ring
  have hφ' : ∀ y : ℝ, y ≠ 0 → HasDerivAt φ' (φ'' y) y := fun y hy ↦ by
    have h1 := (((hasDerivAt_id' y).add_const 1).const_mul 4).mul (Real.hasDerivAt_log hy)
    have h2 := ((hasDerivAt_id' y).sub_const 1).const_mul 8
    convert h1.sub h2 using 1
    simp only [φ'']
    field_simp [hy]
    ring
  have hφ''_nn : ∀ y : ℝ, 0 < y → 0 ≤ φ'' y := fun y hy ↦ by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
    rw [Real.log_inv] at hinv
    simp only [φ'']
    linarith
  have hφ'_mono : MonotoneOn φ' (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun y hy ↦ (hφ' y hy.ne').continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioi]
      exact fun y hy ↦ (hφ' y hy.ne').differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro y hy
      rw [(hφ' y hy.ne').deriv]
      exact hφ''_nn y hy
  have hφ'_one : φ' 1 = 0 := by simp [φ']
  have hφ_one : φ 1 = 0 := by simp [φ]
  have hres : 0 ≤ φ x := by
    rcases le_total 1 x with h1x | hx1
    · have hφ_mono : MonotoneOn φ (Set.Ici 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
          (fun y hy ↦ (hφ y (lt_of_lt_of_le zero_lt_one hy).ne').continuousAt.continuousWithinAt)
          ?_ ?_
        · rw [interior_Ici]
          exact fun y hy ↦
            (hφ y (lt_trans zero_lt_one hy).ne').differentiableAt.differentiableWithinAt
        · rw [interior_Ici]
          intro y hy
          have hy0 : 0 < y := lt_trans zero_lt_one hy
          rw [(hφ y hy0.ne').deriv, ← hφ'_one]
          exact hφ'_mono (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr hy0) hy.le
      rw [← hφ_one]
      exact hφ_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h1x) h1x
    · have hφ_anti : AntitoneOn φ (Set.Ioc 0 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
          (fun y hy ↦ (hφ y hy.1.ne').continuousAt.continuousWithinAt) ?_ ?_
        · rw [interior_Ioc]
          exact fun y hy ↦ (hφ y hy.1.ne').differentiableAt.differentiableWithinAt
        · rw [interior_Ioc]
          intro y hy
          rw [(hφ y hy.1.ne').deriv, ← hφ'_one]
          exact hφ'_mono (Set.mem_Ioi.mpr hy.1) (Set.mem_Ioi.mpr zero_lt_one) hy.2.le
      rw [← hφ_one]
      exact hφ_anti ⟨hx_pos, hx1⟩ ⟨zero_lt_one, le_rfl⟩ hx1
  simp only [φ] at hres
  linarith

private lemma three_mul_sq_sub_le_coord {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    3 * (p - q) ^ 2 ≤ (4 * p + 2 * q) * (q * Real.log (q / p) - q + p) := by
  have h := mul_le_mul_of_nonneg_left (three_mul_sq_sub_one_le (div_nonneg hq hp.le)) (sq_nonneg p)
  have hdiv : p * (q / p) = q := mul_div_cancel₀ _ hp.ne'
  have hlhs : p ^ 2 * (3 * (q / p - 1) ^ 2) = 3 * (p - q) ^ 2 := by
    calc p ^ 2 * (3 * (q / p - 1) ^ 2) = 3 * (p * (q / p) - p) ^ 2 := by ring
      _ = 3 * (p - q) ^ 2 := by rw [hdiv]; ring
  have hrhs : p ^ 2 * (2 * (q / p + 2) * (q / p * Real.log (q / p) - q / p + 1)) =
      (4 * p + 2 * q) * (q * Real.log (q / p) - q + p) := by
    calc p ^ 2 * (2 * (q / p + 2) * (q / p * Real.log (q / p) - q / p + 1))
        = (2 * (p * (q / p) + 2 * p)) *
            ((p * (q / p)) * Real.log (q / p) - p * (q / p) + p) := by ring
      _ = (4 * p + 2 * q) * (q * Real.log (q / p) - q + p) := by rw [hdiv]; ring
  linarith

private lemma klCoord_nonneg {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    0 ≤ q * Real.log (q / p) - q + p := by
  have h := three_mul_sq_sub_le_coord hp hq
  exact nonneg_of_mul_nonneg_right ((mul_nonneg (by norm_num) (sq_nonneg _)).trans h) (by linarith)

private lemma three_mul_sq_sum_sub_le_coord [Fintype ι]
    {r : ι → ℝ} {p q : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 ≤ q i) :
    3 * (∑ i, r i * (p i - q i)) ^ 2 ≤
      (4 * ∑ i, r i * p i + 2 * ∑ i, r i * q i) *
        ∑ i, r i * (q i * Real.log (q i / p i) - q i + p i) := by
  classical
  let S : Finset ι := Finset.univ.filter (fun i ↦ 0 < r i)
  have hrest : ∀ f : ι → ℝ, ∑ i ∈ S, r i * f i = ∑ i, r i * f i := fun f ↦ by
    have hz : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ 0 < r i), r i * f i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp [le_antisymm (not_lt.mp (Finset.mem_filter.mp hi).2) (hr i)]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 0 < r i), hz, add_zero]
  rcases S.eq_empty_or_nonempty with hS | hS
  · have hr0 : ∀ i, r i = 0 := fun i ↦ by
      by_contra hne
      have hi : i ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, lt_of_le_of_ne (hr i) (Ne.symm hne)⟩
      rw [hS] at hi; exact (Finset.notMem_empty i) hi
    simp [hr0]
  · let g : ι → ℝ := fun i ↦ r i * (4 * p i + 2 * q i)
    have hg : ∀ i ∈ S, 0 < g i := fun i hi ↦
      mul_pos (Finset.mem_filter.mp hi).2 (by linarith [hp i, hq i])
    have hsed := Finset.sq_sum_div_le_sum_sq_div S (fun i ↦ r i * (p i - q i)) hg
    have hsum_f : ∑ i ∈ S, r i * (p i - q i) = ∑ i, r i * (p i - q i) :=
      hrest (fun i ↦ p i - q i)
    have hsum_g : ∑ i ∈ S, g i = 4 * ∑ i, r i * p i + 2 * ∑ i, r i * q i := by
      have hg_eq : ∑ i ∈ S, g i = ∑ i, g i := by
        simpa [g] using hrest (fun i ↦ 4 * p i + 2 * q i)
      rw [hg_eq]
      simp only [g, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
        (Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hrhs : ∑ i ∈ S, (r i * (p i - q i)) ^ 2 / g i ≤
        ∑ i ∈ S, r i * ((q i * Real.log (q i / p i) - q i + p i) / 3) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hri : 0 < r i := (Finset.mem_filter.mp hi).2
      have hden : 0 < 4 * p i + 2 * q i := by linarith [hp i, hq i]
      have hdiv : (p i - q i) ^ 2 / (4 * p i + 2 * q i) ≤
          (q i * Real.log (q i / p i) - q i + p i) / 3 := by
        rw [div_le_div_iff₀ hden (by norm_num)]
        linarith [three_mul_sq_sub_le_coord (hp i) (hq i)]
      calc (r i * (p i - q i)) ^ 2 / g i
          = r i * ((p i - q i) ^ 2 / (4 * p i + 2 * q i)) := by
            simp only [g]; field_simp [hri.ne', hden.ne']
        _ ≤ r i * ((q i * Real.log (q i / p i) - q i + p i) / 3) :=
            mul_le_mul_of_nonneg_left hdiv hri.le
    have hdiv_all := hsed.trans hrhs
    rw [hsum_f, hsum_g] at hdiv_all
    have hsum_g_pos : 0 < 4 * ∑ i, r i * p i + 2 * ∑ i, r i * q i :=
      hsum_g ▸ Finset.sum_pos hg hS
    have hmul := (div_le_iff₀ hsum_g_pos).mp hdiv_all
    have hrhs_eq : ∑ i ∈ S, r i * ((q i * Real.log (q i / p i) - q i + p i) / 3) =
        (∑ i, r i * (q i * Real.log (q i / p i) - q i + p i)) / 3 := by
      simp_rw [mul_div_assoc']
      rw [← Finset.sum_div, hrest]
    rw [hrhs_eq] at hmul
    linarith

private lemma sum_klCoord_eq_kl [Fintype ι] [Fintype κ]
    {r : ι → ℝ} {p q : ι → κ → ℝ} (hp_sum : ∀ i, ∑ k, p i k = 1)
    (hq_sum : ∀ i, ∑ k, q i k = 1) :
    ∑ k : κ, ∑ i : ι, r i * (q i k * Real.log (q i k / p i k) - q i k + p i k) =
      ∑ i : ι, r i * ∑ k : κ, q i k * Real.log (q i k / p i k) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hq_sum i, hp_sum i]
  ring

/-- **KL-Sedrakyan coordinate lower bound**: for nonnegative weights
`r`, strictly positive probability vectors `p i`, and probability vectors `q i`,
`3 * (∑ i, r i * (p i j - q i j)) ^ 2 ≤ (4 * ∑ i, r i * p i j + 2 * ∑ i, r i * q i j) *
∑ i, r i * ∑ k, q i k * Real.log (q i k / p i k)`. -/
theorem three_mul_sq_sum_sub_le_sum_mul_kl [Fintype ι] [Fintype κ]
    {r : ι → ℝ} {p q : ι → κ → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hp_pos : ∀ i k, 0 < p i k) (hp_sum : ∀ i, ∑ k, p i k = 1)
    (hq_nn : ∀ i k, 0 ≤ q i k) (hq_sum : ∀ i, ∑ k, q i k = 1) (j : κ) :
    3 * (∑ i, r i * (p i j - q i j)) ^ 2 ≤
      (4 * ∑ i, r i * p i j + 2 * ∑ i, r i * q i j) *
        ∑ i, r i * ∑ k, q i k * Real.log (q i k / p i k) := by
  have hcoord := three_mul_sq_sum_sub_le_coord hr (fun i ↦ hp_pos i j) (fun i ↦ hq_nn i j)
  have hden_nn : 0 ≤ 4 * ∑ i, r i * p i j + 2 * ∑ i, r i * q i j := by
    have h1 : 0 ≤ ∑ i, r i * p i j := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hr i) (hp_pos i j).le
    have h2 : 0 ≤ ∑ i, r i * q i j := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hr i) (hq_nn i j)
    linarith
  have hj_le : ∑ i, r i * (q i j * Real.log (q i j / p i j) - q i j + p i j) ≤
      ∑ i, r i * ∑ k, q i k * Real.log (q i k / p i k) := by
    rw [← sum_klCoord_eq_kl hp_sum hq_sum]
    exact Finset.single_le_sum
      (fun k _ ↦ Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hr i) (klCoord_nonneg (hp_pos i k) (hq_nn i k)))
      (Finset.mem_univ j)
  exact hcoord.trans (mul_le_mul_of_nonneg_left hj_le hden_nn)

/-- **KL-Sedrakyan summed ratio bound**: summing over any `J : Finset κ`
where denominators `2 * ∑ i, r i * p i j + ∑ i, r i * q i j` are strictly positive yields
`3 * ∑ j ∈ J, (∑ i, r i * (p i j - q i j)) ^ 2 / (2 * ∑ i, r i * p i j + ∑ i, r i * q i j) ≤
2 * ∑ i, r i * ∑ k, q i k * Real.log (q i k / p i k)`. -/
theorem sum_div_sq_sum_sub_le [Fintype ι] [Fintype κ]
    {r : ι → ℝ} {p q : ι → κ → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hp_pos : ∀ i k, 0 < p i k) (hp_sum : ∀ i, ∑ k, p i k = 1)
    (hq_nn : ∀ i k, 0 ≤ q i k) (hq_sum : ∀ i, ∑ k, q i k = 1)
    {J : Finset κ} (hJ : ∀ j ∈ J, 0 < 2 * ∑ i, r i * p i j + ∑ i, r i * q i j) :
    3 * ∑ j ∈ J, (∑ i, r i * (p i j - q i j)) ^ 2 /
        (2 * ∑ i, r i * p i j + ∑ i, r i * q i j) ≤
      2 * ∑ i, r i * ∑ k, q i k * Real.log (q i k / p i k) := by
  have hterm : ∀ j ∈ J, 3 * ((∑ i, r i * (p i j - q i j)) ^ 2 /
        (2 * ∑ i, r i * p i j + ∑ i, r i * q i j)) ≤
      2 * ∑ i, r i * (q i j * Real.log (q i j / p i j) - q i j + p i j) := fun j hj ↦ by
    have hcoord := three_mul_sq_sum_sub_le_coord hr (fun i ↦ hp_pos i j) (fun i ↦ hq_nn i j)
    rw [mul_div_assoc', div_le_iff₀ (hJ j hj)]
    calc 3 * (∑ i, r i * (p i j - q i j)) ^ 2
        ≤ (4 * ∑ i, r i * p i j + 2 * ∑ i, r i * q i j) *
            ∑ i, r i * (q i j * Real.log (q i j / p i j) - q i j + p i j) := hcoord
      _ = 2 * (∑ i, r i * (q i j * Real.log (q i j / p i j) - q i j + p i j)) *
            (2 * ∑ i, r i * p i j + ∑ i, r i * q i j) := by ring
  have hsum : 3 * ∑ j ∈ J, (∑ i, r i * (p i j - q i j)) ^ 2 /
        (2 * ∑ i, r i * p i j + ∑ i, r i * q i j) ≤
      2 * ∑ j ∈ J, ∑ i, r i * (q i j * Real.log (q i j / p i j) - q i j + p i j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hsubset : ∑ j ∈ J, ∑ i, r i * (q i j * Real.log (q i j / p i j) - q i j + p i j) ≤
      ∑ k : κ, ∑ i, r i * (q i k * Real.log (q i k / p i k) - q i k + p i k) :=
    Finset.sum_le_univ_sum_of_nonneg fun k ↦
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hr i) (klCoord_nonneg (hp_pos i k) (hq_nn i k))
  rw [sum_klCoord_eq_kl hp_sum hq_sum] at hsubset
  linarith

/-- **Weighted KL-Sedrakyan bound**: without needing strictly positive
denominators, whenever `0 ≤ ημ j` and `ημ j * (2 * ∑ i, r i * p i j + ∑ i, r i * q i j) ≤ M`
with `0 ≤ M` for all `j ∈ J`,
`3 * ∑ j ∈ J, ημ j * (∑ i, r i * (p i j - q i j)) ^ 2 ≤
2 * M * ∑ i, r i * ∑ k, q i k * Real.log (q i k / p i k)`. -/
theorem sum_mul_sq_sum_sub_le [Fintype ι] [Fintype κ]
    {r : ι → ℝ} {p q : ι → κ → ℝ} {ημ : κ → ℝ} {M : ℝ} (hr : ∀ i, 0 ≤ r i)
    (hp_pos : ∀ i k, 0 < p i k) (hp_sum : ∀ i, ∑ k, p i k = 1)
    (hq_nn : ∀ i k, 0 ≤ q i k) (hq_sum : ∀ i, ∑ k, q i k = 1)
    {J : Finset κ} (hημ : ∀ j ∈ J, 0 ≤ ημ j) (hM0 : 0 ≤ M)
    (hM : ∀ j ∈ J, ημ j * (2 * ∑ i, r i * p i j + ∑ i, r i * q i j) ≤ M) :
    3 * ∑ j ∈ J, ημ j * (∑ i, r i * (p i j - q i j)) ^ 2 ≤
      2 * M * ∑ i, r i * ∑ k, q i k * Real.log (q i k / p i k) := by
  have hterm : ∀ j ∈ J, 3 * (ημ j * (∑ i, r i * (p i j - q i j)) ^ 2) ≤
      2 * M * ∑ i, r i * (q i j * Real.log (q i j / p i j) - q i j + p i j) := fun j hj ↦ by
    have hcoord := three_mul_sq_sum_sub_le_coord hr (fun i ↦ hp_pos i j) (fun i ↦ hq_nn i j)
    have hkl_nn : 0 ≤ ∑ i, r i * (q i j * Real.log (q i j / p i j) - q i j + p i j) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hr i) (klCoord_nonneg (hp_pos i j) (hq_nn i j))
    have hmul := mul_le_mul_of_nonneg_left hcoord (hημ j hj)
    have hbound : ημ j * (4 * ∑ i, r i * p i j + 2 * ∑ i, r i * q i j) ≤ 2 * M := by
      linarith [hM j hj]
    calc 3 * (ημ j * (∑ i, r i * (p i j - q i j)) ^ 2)
        = ημ j * (3 * (∑ i, r i * (p i j - q i j)) ^ 2) := by ring
      _ ≤ (ημ j * (4 * ∑ i, r i * p i j + 2 * ∑ i, r i * q i j)) *
            ∑ i, r i * (q i j * Real.log (q i j / p i j) - q i j + p i j) := by linarith
      _ ≤ (2 * M) * ∑ i, r i * (q i j * Real.log (q i j / p i j) - q i j + p i j) :=
            mul_le_mul_of_nonneg_right hbound hkl_nn
  have hsum : 3 * ∑ j ∈ J, ημ j * (∑ i, r i * (p i j - q i j)) ^ 2 ≤
      (2 * M) * ∑ j ∈ J, ∑ i, r i * (q i j * Real.log (q i j / p i j) - q i j + p i j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hsubset : ∑ j ∈ J, ∑ i, r i * (q i j * Real.log (q i j / p i j) - q i j + p i j) ≤
      ∑ k : κ, ∑ i, r i * (q i k * Real.log (q i k / p i k) - q i k + p i k) :=
    Finset.sum_le_univ_sum_of_nonneg fun k ↦
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hr i) (klCoord_nonneg (hp_pos i k) (hq_nn i k))
  rw [sum_klCoord_eq_kl hp_sum hq_sum] at hsubset
  exact hsum.trans (mul_le_mul_of_nonneg_left hsubset (by linarith))

end KLSedrakyan

/-! ### 3. Entrywise exponential update bounds and active column set -/

section PrimalStepBounds

variable {ι κ : Type*}

/-- Active column set `activeColSet`: columns `j` satisfying
`∑ i, r i * otP ... t i j < 2 * Real.exp 1 * (c j + (Fintype.card κ : ℝ)⁻¹)`. -/
noncomputable def activeColSet [Fintype ι] [Fintype κ] (W : Matrix ι κ ℝ) (r : ι → ℝ)
    (c : κ → ℝ) (B η : ℝ) (ημ : κ → ℝ) (ηPR : ℝ) (t : ℕ) : Set κ :=
  {j | ∑ i, r i * otP W r c B η ημ ηPR t i j <
    2 * Real.exp 1 * (c j + (Fintype.card κ : ℝ)⁻¹)}

/-- Definitional equality for `activeColSet`. -/
theorem activeColSet_def [Fintype ι] [Fintype κ] (W : Matrix ι κ ℝ) (r : ι → ℝ)
    (c : κ → ℝ) (B η : ℝ) (ημ : κ → ℝ) (ηPR : ℝ) (t : ℕ) :
    activeColSet W r c B η ημ ηPR t =
      {j | ∑ i, r i * otP W r c B η ημ ηPR t i j <
        2 * Real.exp 1 * (c j + (Fintype.card κ : ℝ)⁻¹)} := rfl

@[simp, grind =] theorem mem_activeColSet_iff [Fintype ι] [Fintype κ] (W : Matrix ι κ ℝ)
    (r : ι → ℝ) (c : κ → ℝ) (B η : ℝ) (ημ : κ → ℝ) (ηPR : ℝ) (t : ℕ) (j : κ) :
    j ∈ activeColSet W r c B η ημ ηPR t ↔
      ∑ i, r i * otP W r c B η ημ ηPR t i j <
        2 * Real.exp 1 * (c j + (Fintype.card κ : ℝ)⁻¹) := Iff.rfl

private lemma abs_half_mul_entry_add_bool_diff_le [Fintype ι] [Fintype κ] {W : Matrix ι κ ℝ}
    {μGrad : κ → Bool → ℝ} (hW : ‖W‖ ≤ 1)
    (hμ : ∀ k, ProbabilityTheory.IsProbDist (μGrad k)) (i : ι) (k : κ) :
    |(1 / 2 : ℝ) * W i k + (μGrad k true - μGrad k false)| ≤ 3 / 2 := by
  have hw : |W i k| ≤ 1 :=
    (Real.norm_eq_abs (W i k) ▸ Matrix.norm_apply_le_norm W).trans hW
  have h1 := (hμ k).nonneg true
  have h2 := (hμ k).nonneg false
  have hsum : μGrad k true + μGrad k false = 1 := by
    simpa [Fintype.sum_bool] using (hμ k).sum_eq_one
  have hμ_abs : |μGrad k true - μGrad k false| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc |(1 / 2 : ℝ) * W i k + (μGrad k true - μGrad k false)|
      ≤ |(1 / 2 : ℝ) * W i k| + |μGrad k true - μGrad k false| := abs_add_le _ _
    _ = (1 / 2 : ℝ) * |W i k| + |μGrad k true - μGrad k false| := by
        rw [abs_mul, abs_of_pos (by norm_num)]
    _ ≤ (1 / 2 : ℝ) * 1 + 1 := by linarith
    _ = 3 / 2 := by norm_num

private lemma rpow_one_sub_le_linear_add_exp {x B η : ℝ}
    (hx : 0 < x) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    x ^ (1 - η) ≤ x * Real.exp (η * B) + Real.exp (-(1 - η) * B) := by
  rcases le_total x (Real.exp (-B)) with hle | hge
  · have hpow : x ^ (1 - η) ≤ (Real.exp (-B)) ^ (1 - η) :=
      Real.rpow_le_rpow hx.le hle (sub_nonneg.mpr hη1)
    have hexp : (Real.exp (-B)) ^ (1 - η) = Real.exp (-(1 - η) * B) := by
      rw [← Real.exp_mul]; ring_nf
    rw [hexp] at hpow
    linarith [mul_pos hx (Real.exp_pos (η * B))]
  · have hrpow_eq : x ^ (1 - η) = x * x ^ (-η) := by
      rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_one]
    have hneg : x ^ (-η) ≤ Real.exp (η * B) := by
      rw [Real.rpow_neg hx.le]
      have hη_le : (Real.exp (-B)) ^ η ≤ x ^ η :=
        Real.rpow_le_rpow (Real.exp_pos (-B)).le hge hη0
      have hinv := inv_anti₀ (Real.rpow_pos_of_pos (Real.exp_pos (-B)) η) hη_le
      have hexp : ((Real.exp (-B)) ^ η)⁻¹ = Real.exp (η * B) := by
        rw [← Real.exp_mul, ← Real.exp_neg]; ring_nf
      exact hinv.trans_eq hexp
    rw [hrpow_eq]
    have hmul := mul_le_mul_of_nonneg_left hneg hx.le
    linarith [Real.exp_pos (-(1 - η) * B)]

/-- **Single-step entrywise upper bound for `otPUpdateStep`**: under `‖W‖ ≤ 1`, dual simplex
weights, `0 ≤ η ≤ 1`, `0 ≤ ηPR`,
and strictly positive primal row probabilities `pBase i`,
`otPUpdateStep W η ηPR pBase μGrad i j ≤ (pBase i j + Real.exp (-B)) * Real.exp (3 * ηPR + η * B)`.
-/
theorem otPUpdateStep_le [Fintype ι] [Fintype κ] {W : Matrix ι κ ℝ} {η ηPR : ℝ} (B : ℝ)
    {pBase : ι → κ → ℝ} {μGrad : κ → Bool → ℝ} {i : ι} (j : κ)
    (hW : ‖W‖ ≤ 1) (hμ : ∀ k, ProbabilityTheory.IsProbDist (μGrad k))
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hηPR : 0 ≤ ηPR)
    (hp_pos : ∀ k, 0 < pBase i k) (hp_sum : ∑ k, pBase i k = 1) :
    otPUpdateStep W η ηPR pBase μGrad i j ≤
      (pBase i j + Real.exp (-B)) * Real.exp (3 * ηPR + η * B) := by
  let a : κ → ℝ := fun k ↦ (1 / 2 : ℝ) * W i k + (μGrad k true - μGrad k false)
  let w : κ → ℝ := fun k ↦ pBase i k ^ (1 - η) * Real.exp (-(ηPR * a k))
  have ha : ∀ k, |a k| ≤ 3 / 2 := fun k ↦ abs_half_mul_entry_add_bool_diff_le hW hμ i k
  have hp1 : ∀ k, pBase i k ≤ 1 := fun k ↦
    (Finset.single_le_sum (fun k' _ ↦ (hp_pos k').le) (Finset.mem_univ k)).trans_eq hp_sum
  have hw_ge : ∀ k, pBase i k * Real.exp (-((3 / 2 : ℝ) * ηPR)) ≤ w k := fun k ↦ by
    have hpow : pBase i k ≤ pBase i k ^ (1 - η) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge (hp_pos k) (hp1 k) (by linarith : 1 - η ≤ 1)
    have hexp : Real.exp (-((3 / 2 : ℝ) * ηPR)) ≤ Real.exp (-(ηPR * a k)) :=
      Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp (ha k)).2])
    exact mul_le_mul hpow hexp (Real.exp_pos _).le (Real.rpow_pos_of_pos (hp_pos k) _).le
  have hden_ge : Real.exp (-((3 / 2 : ℝ) * ηPR)) ≤ ∑ k, w k := by
    calc Real.exp (-((3 / 2 : ℝ) * ηPR))
        = ∑ k, pBase i k * Real.exp (-((3 / 2 : ℝ) * ηPR)) := by
          rw [← Finset.sum_mul, hp_sum, one_mul]
      _ ≤ ∑ k, w k := Finset.sum_le_sum fun k _ ↦ hw_ge k
  have hnum_le : w j ≤
      (pBase i j * Real.exp (η * B) + Real.exp (-(1 - η) * B)) * Real.exp ((3 / 2 : ℝ) * ηPR) :=
    mul_le_mul (rpow_one_sub_le_linear_add_exp (B := B) (hp_pos j) hη0 hη1)
      (Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp (ha j)).1])) (Real.exp_pos _).le
      (add_pos (mul_pos (hp_pos j) (Real.exp_pos _)) (Real.exp_pos _)).le
  have hstep : otPUpdateStep W η ηPR pBase μGrad i j = w j / ∑ k, w k := by
    rw [otPUpdateStep_apply, normalizeProb_apply]
  have hdiv : w j / ∑ k, w k ≤
      (pBase i j * Real.exp (η * B) + Real.exp (-(1 - η) * B)) * Real.exp ((3 / 2 : ℝ) * ηPR) /
        Real.exp (-((3 / 2 : ℝ) * ηPR)) :=
    div_le_div₀
      (mul_nonneg (add_pos (mul_pos (hp_pos j) (Real.exp_pos _)) (Real.exp_pos _)).le
        (Real.exp_pos _).le)
      hnum_le (Real.exp_pos _) hden_ge
  have hrhs_eq :
      (pBase i j * Real.exp (η * B) + Real.exp (-(1 - η) * B)) * Real.exp ((3 / 2 : ℝ) * ηPR) /
          Real.exp (-((3 / 2 : ℝ) * ηPR)) =
        (pBase i j + Real.exp (-B)) * Real.exp (3 * ηPR + η * B) := by
    have h1 : Real.exp (-(1 - η) * B) = Real.exp (-B) * Real.exp (η * B) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp ((3 / 2 : ℝ) * ηPR) / Real.exp (-((3 / 2 : ℝ) * ηPR)) =
        Real.exp (3 * ηPR) := by
      rw [← Real.exp_sub]; ring_nf
    have h3 : Real.exp (η * B) * Real.exp (3 * ηPR) = Real.exp (3 * ηPR + η * B) := by
      rw [← Real.exp_add]; ring_nf
    calc (pBase i j * Real.exp (η * B) + Real.exp (-(1 - η) * B)) * Real.exp ((3 / 2 : ℝ) * ηPR) /
            Real.exp (-((3 / 2 : ℝ) * ηPR))
        = (pBase i j + Real.exp (-B)) * Real.exp (η * B) *
            (Real.exp ((3 / 2 : ℝ) * ηPR) / Real.exp (-((3 / 2 : ℝ) * ηPR))) := by rw [h1]; ring
      _ = (pBase i j + Real.exp (-B)) * Real.exp (3 * ηPR + η * B) := by rw [h2, mul_assoc, h3]
  exact hstep.trans_le (hdiv.trans_eq hrhs_eq)

/-- **Primal midpoint upper bound**:
`otPMid ... (t + 1) i j ≤ (otP ... t i j + Real.exp (-B)) * Real.exp (3 * ηPR + η * B)`. -/
theorem otPMid_le [Fintype ι] [Fintype κ] [Nonempty κ]
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {B η : ℝ} {ημ : κ → ℝ} {ηPR : ℝ}
    (hW : ‖W‖ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hηPR : 0 ≤ ηPR)
    (t : ℕ) (i : ι) (j : κ) :
    otPMid W r c B η ημ ηPR (t + 1) i j ≤
      (otP W r c B η ημ ηPR t i j + Real.exp (-B)) * Real.exp (3 * ηPR + η * B) := by
  rw [otPMid_succ]
  exact otPUpdateStep_le B j hW (isProbDist_otMuAdj W r c B η ημ ηPR t) hη0 hη1 hηPR
    (otP_pos W r c B η ημ ηPR t i) (isProbDist_otP W r c B η ημ ηPR t i).sum_eq_one

/-- **Primal iterate upper bound**:
`otP ... (t + 1) i j ≤ (otP ... t i j + Real.exp (-B)) * Real.exp (3 * ηPR + η * B)`. -/
theorem otP_le [Fintype ι] [Fintype κ] [Nonempty κ]
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {B η : ℝ} {ημ : κ → ℝ} {ηPR : ℝ}
    (hW : ‖W‖ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hηPR : 0 ≤ ηPR)
    (t : ℕ) (i : ι) (j : κ) :
    otP W r c B η ημ ηPR (t + 1) i j ≤
      (otP W r c B η ημ ηPR t i j + Real.exp (-B)) * Real.exp (3 * ηPR + η * B) := by
  rw [otP_succ]
  exact otPUpdateStep_le B j hW (isProbDist_otMuMid W r c B η ημ ηPR (t + 1)) hη0 hη1 hηPR
    (otP_pos W r c B η ημ ηPR t i) (isProbDist_otP W r c B η ημ ηPR t i).sum_eq_one

private lemma otPUpdateStep_ge_of_sum_rpow_le [Fintype ι] [Fintype κ]
    {W : Matrix ι κ ℝ} {η ηPR B F : ℝ} {pBase : ι → κ → ℝ} {μGrad : κ → Bool → ℝ} {i : ι} (j : κ)
    (hW : ‖W‖ ≤ 1) (hμ : ∀ k, ProbabilityTheory.IsProbDist (μGrad k))
    (hη0 : 0 ≤ η) (hηPR : 0 ≤ ηPR) (hF : 0 < F)
    (hp_pos : ∀ k, 0 < pBase i k) (hp_sum : ∑ k, pBase i k = 1)
    (hsum_rpow : ∑ k, pBase i k ^ (1 - η) ≤ F * Real.exp (η * B)) :
    pBase i j ≤ F * Real.exp (3 * ηPR + η * B) * otPUpdateStep W η ηPR pBase μGrad i j := by
  let a : κ → ℝ := fun k ↦ (1 / 2 : ℝ) * W i k + (μGrad k true - μGrad k false)
  let w : κ → ℝ := fun k ↦ pBase i k ^ (1 - η) * Real.exp (-(ηPR * a k))
  have ha : ∀ k, |a k| ≤ 3 / 2 := fun k ↦ abs_half_mul_entry_add_bool_diff_le hW hμ i k
  have hp1 : ∀ k, pBase i k ≤ 1 := fun k ↦
    (Finset.single_le_sum (fun k' _ ↦ (hp_pos k').le) (Finset.mem_univ k)).trans_eq hp_sum
  have hnum_ge : pBase i j * Real.exp (-((3 / 2 : ℝ) * ηPR)) ≤ w j := by
    have hpow : pBase i j ≤ pBase i j ^ (1 - η) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge (hp_pos j) (hp1 j) (by linarith : 1 - η ≤ 1)
    have hexp : Real.exp (-((3 / 2 : ℝ) * ηPR)) ≤ Real.exp (-(ηPR * a j)) :=
      Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp (ha j)).2])
    exact mul_le_mul hpow hexp (Real.exp_pos _).le (Real.rpow_pos_of_pos (hp_pos j) _).le
  have hden_le : ∑ k, w k ≤ F * Real.exp (η * B + (3 / 2 : ℝ) * ηPR) := by
    calc ∑ k, w k
        ≤ ∑ k, pBase i k ^ (1 - η) * Real.exp ((3 / 2 : ℝ) * ηPR) := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp (ha k)).1]))
            (Real.rpow_pos_of_pos (hp_pos k) _).le
      _ = (∑ k, pBase i k ^ (1 - η)) * Real.exp ((3 / 2 : ℝ) * ηPR) := (Finset.sum_mul _ _ _).symm
      _ ≤ F * Real.exp (η * B) * Real.exp ((3 / 2 : ℝ) * ηPR) :=
          mul_le_mul_of_nonneg_right hsum_rpow (Real.exp_pos _).le
      _ = F * Real.exp (η * B + (3 / 2 : ℝ) * ηPR) := by rw [mul_assoc, ← Real.exp_add]
  have hw_pos : ∀ k, 0 < w k := fun k ↦
    mul_pos (Real.rpow_pos_of_pos (hp_pos k) _) (Real.exp_pos _)
  have hden_pos : 0 < ∑ k, w k := Finset.sum_pos (fun k _ ↦ hw_pos k) ⟨j, Finset.mem_univ j⟩
  have hstep : otPUpdateStep W η ηPR pBase μGrad i j = w j / ∑ k, w k := by
    rw [otPUpdateStep_apply, normalizeProb_apply]
  have hdiv : pBase i j * Real.exp (-((3 / 2 : ℝ) * ηPR)) /
        (F * Real.exp (η * B + (3 / 2 : ℝ) * ηPR)) ≤ w j / ∑ k, w k :=
    div_le_div₀ (hw_pos j).le hnum_ge hden_pos hden_le
  have hmul := mul_le_mul_of_nonneg_left (hdiv.trans_eq hstep.symm)
    (mul_nonneg hF.le (Real.exp_pos (3 * ηPR + η * B)).le)
  have hlhs_eq : F * Real.exp (3 * ηPR + η * B) *
      (pBase i j * Real.exp (-((3 / 2 : ℝ) * ηPR)) /
        (F * Real.exp (η * B + (3 / 2 : ℝ) * ηPR))) = pBase i j := by
    have hexp_eq : Real.exp (3 * ηPR + η * B) * Real.exp (-((3 / 2 : ℝ) * ηPR)) =
        Real.exp (η * B + (3 / 2 : ℝ) * ηPR) := by rw [← Real.exp_add]; ring_nf
    rw [div_eq_mul_inv, mul_inv]
    calc F * Real.exp (3 * ηPR + η * B) *
            (pBase i j * Real.exp (-((3 / 2 : ℝ) * ηPR)) *
              (F⁻¹ * (Real.exp (η * B + (3 / 2 : ℝ) * ηPR))⁻¹))
        = pBase i j * (F * F⁻¹) *
            ((Real.exp (3 * ηPR + η * B) * Real.exp (-((3 / 2 : ℝ) * ηPR))) *
              (Real.exp (η * B + (3 / 2 : ℝ) * ηPR))⁻¹) := by ring
      _ = pBase i j := by
            rw [mul_inv_cancel₀ hF.ne', hexp_eq, mul_inv_cancel₀ (Real.exp_ne_zero _),
              mul_one, mul_one]
  exact hlhs_eq.symm.trans_le hmul

private lemma sum_rpow_one_sub_le_of_log_card_le [Fintype κ] [Nonempty κ]
    {p : κ → ℝ} {B η : ℝ} (hp_pos : ∀ k, 0 < p k) (hp_sum : ∑ k, p k = 1)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hlogB : Real.log (Fintype.card κ) ≤ B) :
    ∑ k, p k ^ (1 - η) ≤ (1 + Real.exp (-B)) * Real.exp (η * B) := by
  have hn_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ k : κ, p k ^ (1 - η) * ((Fintype.card κ : ℝ)⁻¹) ^ η ≤
      (1 - η) * p k + η * (Fintype.card κ : ℝ)⁻¹ := fun k ↦
    Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hη1) hη0 (hp_pos k).le
      (inv_nonneg.mpr hn_pos.le) (sub_add_cancel 1 η)
  have hsum_amgm : (∑ k, p k ^ (1 - η)) * ((Fintype.card κ : ℝ)⁻¹) ^ η ≤ 1 := by
    rw [Finset.sum_mul]
    calc ∑ k, p k ^ (1 - η) * ((Fintype.card κ : ℝ)⁻¹) ^ η
        ≤ ∑ k, ((1 - η) * p k + η * (Fintype.card κ : ℝ)⁻¹) := Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (1 - η) * (∑ k, p k) + (Fintype.card κ : ℝ) * (η * (Fintype.card κ : ℝ)⁻¹) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
      _ = 1 := by rw [hp_sum, mul_one, mul_left_comm, mul_inv_cancel₀ hn_pos.ne', mul_one]; ring
  have hinv_pos : 0 < ((Fintype.card κ : ℝ)⁻¹) ^ η := Real.rpow_pos_of_pos (inv_pos.mpr hn_pos) η
  have hle_n_eta : ∑ k, p k ^ (1 - η) ≤ (Fintype.card κ : ℝ) ^ η := by
    have h1 := (le_div_iff₀ hinv_pos).mpr hsum_amgm
    rwa [one_div, Real.inv_rpow hn_pos.le, inv_inv] at h1
  calc ∑ k, p k ^ (1 - η)
      ≤ (Fintype.card κ : ℝ) ^ η := hle_n_eta
    _ = Real.exp (Real.log (Fintype.card κ) * η) := Real.rpow_def_of_pos hn_pos η
    _ ≤ Real.exp (η * B) := Real.exp_le_exp.mpr (by nlinarith)
    _ ≤ (1 + Real.exp (-B)) * Real.exp (η * B) := by
        linarith [mul_pos (Real.exp_pos (-B)) (Real.exp_pos (η * B))]

/-- **Single-step entrywise lower bound for `otPUpdateStep` under `Real.log |κ| ≤ B`**:
`pBase i j ≤ (1 + Real.exp (-B)) * Real.exp (3 * ηPR + η * B) *
otPUpdateStep W η ηPR pBase μGrad i j`. -/
theorem otPUpdateStep_ge_of_log_card_le [Fintype ι] [Fintype κ]
    {W : Matrix ι κ ℝ} {η ηPR B : ℝ} {pBase : ι → κ → ℝ} {μGrad : κ → Bool → ℝ} {i : ι} (j : κ)
    (hW : ‖W‖ ≤ 1) (hμ : ∀ k, ProbabilityTheory.IsProbDist (μGrad k))
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hηPR : 0 ≤ ηPR) (hlogB : Real.log (Fintype.card κ) ≤ B)
    (hp_pos : ∀ k, 0 < pBase i k) (hp_sum : ∑ k, pBase i k = 1) :
    pBase i j ≤ (1 + Real.exp (-B)) * Real.exp (3 * ηPR + η * B) *
      otPUpdateStep W η ηPR pBase μGrad i j := by
  have : Nonempty κ := ⟨j⟩
  exact otPUpdateStep_ge_of_sum_rpow_le j hW hμ hη0 hηPR (by positivity) hp_pos hp_sum
    (sum_rpow_one_sub_le_of_log_card_le hp_pos hp_sum hη0 hη1 hlogB)

/-- **Primal midpoint lower bound under `Real.log |κ| ≤ B`**:
`otP ... t i j ≤ (1 + Real.exp (-B)) * Real.exp (3 * ηPR + η * B) * otPMid ... (t + 1) i j`. -/
theorem otPMid_ge_of_log_card_le [Fintype ι] [Fintype κ] [Nonempty κ]
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {B η : ℝ} {ημ : κ → ℝ} {ηPR : ℝ}
    (hW : ‖W‖ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hηPR : 0 ≤ ηPR)
    (hlogB : Real.log (Fintype.card κ) ≤ B) (t : ℕ) (i : ι) (j : κ) :
    otP W r c B η ημ ηPR t i j ≤
      (1 + Real.exp (-B)) * Real.exp (3 * ηPR + η * B) *
        otPMid W r c B η ημ ηPR (t + 1) i j := by
  rw [otPMid_succ]
  exact otPUpdateStep_ge_of_log_card_le j hW (isProbDist_otMuAdj W r c B η ημ ηPR t)
    hη0 hη1 hηPR hlogB (otP_pos W r c B η ημ ηPR t i)
    (isProbDist_otP W r c B η ημ ηPR t i).sum_eq_one

/-- **Primal midpoint reciprocal lower bound under `Real.log |κ| ≤ B`**:
`((1 + Real.exp (-B)) * Real.exp (3 * ηPR + η * B))⁻¹ * otP ... t i j ≤
otPMid ... (t + 1) i j`. -/
theorem otPMid_ge_otP_of_log_card_le [Fintype ι] [Fintype κ] [Nonempty κ]
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {B η : ℝ} {ημ : κ → ℝ} {ηPR : ℝ}
    (hW : ‖W‖ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hηPR : 0 ≤ ηPR)
    (hlogB : Real.log (Fintype.card κ) ≤ B) (t : ℕ) (i : ι) (j : κ) :
    ((1 + Real.exp (-B)) * Real.exp (3 * ηPR + η * B))⁻¹ *
        otP W r c B η ημ ηPR t i j ≤
      otPMid W r c B η ημ ηPR (t + 1) i j := by
  have hpos : 0 < (1 + Real.exp (-B)) * Real.exp (3 * ηPR + η * B) := by positivity
  rw [inv_mul_eq_div, div_le_iff₀' hpos]
  exact otPMid_ge_of_log_card_le hW hη0 hη1 hηPR hlogB t i j

/-- **Single-step entrywise lower bound for `otPUpdateStep`** (for unconstrained `B : ℝ`):
`pBase i j ≤ (1 + (Fintype.card κ : ℝ) * Real.exp (-B)) * Real.exp (3 * ηPR + η * B) *
otPUpdateStep W η ηPR pBase μGrad i j`. -/
theorem otPUpdateStep_ge [Fintype ι] [Fintype κ] {W : Matrix ι κ ℝ} {η ηPR : ℝ} (B : ℝ)
    {pBase : ι → κ → ℝ} {μGrad : κ → Bool → ℝ} {i : ι} (j : κ)
    (hW : ‖W‖ ≤ 1) (hμ : ∀ k, ProbabilityTheory.IsProbDist (μGrad k))
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hηPR : 0 ≤ ηPR)
    (hp_pos : ∀ k, 0 < pBase i k) (hp_sum : ∑ k, pBase i k = 1) :
    pBase i j ≤ (1 + (Fintype.card κ : ℝ) * Real.exp (-B)) * Real.exp (3 * ηPR + η * B) *
      otPUpdateStep W η ηPR pBase μGrad i j := by
  refine otPUpdateStep_ge_of_sum_rpow_le j hW hμ hη0 hηPR (by positivity) hp_pos hp_sum ?_
  calc ∑ k, pBase i k ^ (1 - η)
      ≤ ∑ k, (pBase i k * Real.exp (η * B) + Real.exp (-(1 - η) * B)) :=
        Finset.sum_le_sum fun k _ ↦ rpow_one_sub_le_linear_add_exp (hp_pos k) hη0 hη1
    _ = (1 + (Fintype.card κ : ℝ) * Real.exp (-B)) * Real.exp (η * B) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        have h1 : Real.exp (-(1 - η) * B) = Real.exp (-B) * Real.exp (η * B) := by
          rw [← Real.exp_add]; ring_nf
        rw [h1]; ring

/-- **Primal midpoint lower bound** (for unconstrained `B : ℝ`):
`otP ... t i j ≤ (1 + (Fintype.card κ : ℝ) * Real.exp (-B)) * Real.exp (3 * ηPR + η * B) *
otPMid ... (t + 1) i j`. -/
theorem otPMid_ge [Fintype ι] [Fintype κ] [Nonempty κ]
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {B η : ℝ} {ημ : κ → ℝ} {ηPR : ℝ}
    (hW : ‖W‖ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hηPR : 0 ≤ ηPR)
    (t : ℕ) (i : ι) (j : κ) :
    otP W r c B η ημ ηPR t i j ≤
      (1 + (Fintype.card κ : ℝ) * Real.exp (-B)) * Real.exp (3 * ηPR + η * B) *
        otPMid W r c B η ημ ηPR (t + 1) i j := by
  rw [otPMid_succ]
  exact otPUpdateStep_ge B j hW (isProbDist_otMuAdj W r c B η ημ ηPR t) hη0 hη1 hηPR
    (otP_pos W r c B η ημ ηPR t i) (isProbDist_otP W r c B η ημ ηPR t i).sum_eq_one

/-- **Primal midpoint reciprocal lower bound** (for unconstrained `B : ℝ`):
`((1 + (Fintype.card κ : ℝ) * Real.exp (-B)) * Real.exp (3 * ηPR + η * B))⁻¹ *
otP ... t i j ≤ otPMid ... (t + 1) i j`. -/
theorem otPMid_ge_otP [Fintype ι] [Fintype κ] [Nonempty κ]
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {B η : ℝ} {ημ : κ → ℝ} {ηPR : ℝ}
    (hW : ‖W‖ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hηPR : 0 ≤ ηPR)
    (t : ℕ) (i : ι) (j : κ) :
    ((1 + (Fintype.card κ : ℝ) * Real.exp (-B)) * Real.exp (3 * ηPR + η * B))⁻¹ *
        otP W r c B η ημ ηPR t i j ≤
      otPMid W r c B η ημ ηPR (t + 1) i j := by
  have hpos : 0 < (1 + (Fintype.card κ : ℝ) * Real.exp (-B)) * Real.exp (3 * ηPR + η * B) := by
    positivity
  rw [inv_mul_eq_div, div_le_iff₀' hpos]
  exact otPMid_ge hW hη0 hη1 hηPR t i j

private lemma sum_mul_lt_of_step_le [Fintype ι] [Fintype κ]
    {r : ι → ℝ} {c : κ → ℝ} {B η ηPR : ℝ} {W : Matrix ι κ ℝ} {ημ : κ → ℝ} {t : ℕ} {j : κ}
    {q : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∑ i, r i = 1)
    (hS : 3 * ηPR + η * B ≤ Real.log 2)
    (hB : 2 * Real.exp (-B) ≤ Real.exp 1 * (Fintype.card κ : ℝ)⁻¹)
    (hstep : ∀ i, q i ≤ (otP W r c B η ημ ηPR t i j + Real.exp (-B)) * Real.exp (3 * ηPR + η * B))
    (hc : 0 ≤ c j) (hj : j ∈ activeColSet W r c B η ημ ηPR t) :
    ∑ i, r i * q i < 5 * Real.exp 1 * (c j + (Fintype.card κ : ℝ)⁻¹) := by
  have hexp_le : Real.exp (3 * ηPR + η * B) ≤ 2 :=
    (Real.exp_le_exp.mpr hS).trans_eq (Real.exp_log (by norm_num))
  have hrow : ∀ i, r i * q i ≤ 2 * (r i * otP W r c B η ημ ηPR t i j) + 2 * Real.exp (-B) * r i :=
    fun i ↦ by
      have hpos : 0 ≤ otP W r c B η ημ ηPR t i j + Real.exp (-B) :=
        add_nonneg (otP_pos W r c B η ημ ηPR t i j).le (Real.exp_pos _).le
      have h2 := (hstep i).trans (mul_le_mul_of_nonneg_left hexp_le hpos)
      nlinarith [hr0 i]
  have hsum : ∑ i, r i * q i ≤
      2 * (∑ i, r i * otP W r c B η ημ ηPR t i j) + 2 * Real.exp (-B) := by
    calc ∑ i, r i * q i
        ≤ ∑ i, (2 * (r i * otP W r c B η ημ ηPR t i j) + 2 * Real.exp (-B) * r i) :=
          Finset.sum_le_sum fun i _ ↦ hrow i
      _ = 2 * (∑ i, r i * otP W r c B η ημ ηPR t i j) + 2 * Real.exp (-B) * ∑ i, r i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 2 * (∑ i, r i * otP W r c B η ημ ηPR t i j) + 2 * Real.exp (-B) := by rw [hr1, mul_one]
  have hact := (mem_activeColSet_iff W r c B η ημ ηPR t j).mp hj
  have htail := hB.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hc) (Real.exp_pos 1).le)
  linarith

/-- **Active-column midpoint upper bound**: for `j ∈ activeColSet ... t`,
`∑ i, r i * otPMid ... (t + 1) i j < 5 * Real.exp 1 * (c j + (Fintype.card κ : ℝ)⁻¹)`. -/
theorem sum_mul_otPMid_lt_of_mem_activeColSet [Fintype ι] [Fintype κ] [Nonempty κ]
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {B η : ℝ} {ημ : κ → ℝ} {ηPR : ℝ}
    (hW : ‖W‖ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hηPR : 0 ≤ ηPR)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∑ i, r i = 1) (hS : 3 * ηPR + η * B ≤ Real.log 2)
    (hB : 2 * Real.exp (-B) ≤ Real.exp 1 * (Fintype.card κ : ℝ)⁻¹)
    {t : ℕ} {j : κ} (hc : 0 ≤ c j) (hj : j ∈ activeColSet W r c B η ημ ηPR t) :
    ∑ i, r i * otPMid W r c B η ημ ηPR (t + 1) i j <
      5 * Real.exp 1 * (c j + (Fintype.card κ : ℝ)⁻¹) :=
  sum_mul_lt_of_step_le hr0 hr1 hS hB
    (fun i ↦ otPMid_le (B := B) hW hη0 hη1 hηPR t i j) hc hj

/-- **Active-column main-iterate upper bound**: for `j ∈ activeColSet ... t`,
`∑ i, r i * otP ... (t + 1) i j < 5 * Real.exp 1 * (c j + (Fintype.card κ : ℝ)⁻¹)`. -/
theorem sum_mul_otP_lt_of_mem_activeColSet [Fintype ι] [Fintype κ] [Nonempty κ]
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {B η : ℝ} {ημ : κ → ℝ} {ηPR : ℝ}
    (hW : ‖W‖ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hηPR : 0 ≤ ηPR)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∑ i, r i = 1) (hS : 3 * ηPR + η * B ≤ Real.log 2)
    (hB : 2 * Real.exp (-B) ≤ Real.exp 1 * (Fintype.card κ : ℝ)⁻¹)
    {t : ℕ} {j : κ} (hc : 0 ≤ c j) (hj : j ∈ activeColSet W r c B η ημ ηPR t) :
    ∑ i, r i * otP W r c B η ημ ηPR (t + 1) i j <
      5 * Real.exp 1 * (c j + (Fintype.card κ : ℝ)⁻¹) :=
  sum_mul_lt_of_step_le hr0 hr1 hS hB
    (fun i ↦ otP_le (B := B) hW hη0 hη1 hηPR t i j) hc hj

end PrimalStepBounds

/-! ### 4. Backward lower bounds and early-iteration active-column coverage -/

section BackwardLowerBounds

variable {ι κ : Type*}

private lemma sum_mul_otP_step_back [Fintype ι] [Fintype κ] [Nonempty κ]
    {W : Matrix ι κ ℝ} {r : ι → ℝ} (c : κ → ℝ) (B η : ℝ) (ημ : κ → ℝ) (ηPR : ℝ)
    (hW : ‖W‖ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hηPR : 0 ≤ ηPR)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∑ i, r i = 1) (s : ℕ) (j : κ) :
    Real.exp (-(3 * ηPR + η * B)) * (∑ i, r i * otP W r c B η ημ ηPR (s + 1) i j) ≤
      ∑ i, r i * otP W r c B η ημ ηPR s i j + Real.exp (-B) := by
  let S := 3 * ηPR + η * B
  have hrow : ∀ i, Real.exp (-S) * (r i * otP W r c B η ημ ηPR (s + 1) i j) ≤
      r i * otP W r c B η ημ ηPR s i j + Real.exp (-B) * r i := fun i ↦ by
    have hmul := mul_le_mul_of_nonneg_left
      (otP_le (B := B) (r := r) (c := c) (ημ := ημ) hW hη0 hη1 hηPR s i j) (Real.exp_pos (-S)).le
    have hcancel : Real.exp (-S) *
        ((otP W r c B η ημ ηPR s i j + Real.exp (-B)) * Real.exp S) =
        otP W r c B η ημ ηPR s i j + Real.exp (-B) := by
      calc Real.exp (-S) * ((otP W r c B η ημ ηPR s i j + Real.exp (-B)) * Real.exp S)
          = (otP W r c B η ημ ηPR s i j + Real.exp (-B)) * (Real.exp (-S) * Real.exp S) := by ring
        _ = otP W r c B η ημ ηPR s i j + Real.exp (-B) := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have h2 := hmul.trans_eq hcancel
    linarith [mul_le_mul_of_nonneg_left h2 (hr0 i)]
  calc Real.exp (-S) * (∑ i, r i * otP W r c B η ημ ηPR (s + 1) i j)
      = ∑ i, Real.exp (-S) * (r i * otP W r c B η ημ ηPR (s + 1) i j) := Finset.mul_sum _ _ _
    _ ≤ ∑ i, (r i * otP W r c B η ημ ηPR s i j + Real.exp (-B) * r i) :=
        Finset.sum_le_sum fun i _ ↦ hrow i
    _ = ∑ i, r i * otP W r c B η ημ ηPR s i j + Real.exp (-B) * ∑ i, r i := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ∑ i, r i * otP W r c B η ημ ηPR s i j + Real.exp (-B) := by rw [hr1, mul_one]

private lemma sum_mul_otP_add_back [Fintype ι] [Fintype κ] [Nonempty κ]
    {W : Matrix ι κ ℝ} {r : ι → ℝ} (c : κ → ℝ) (B η : ℝ) (ημ : κ → ℝ) (ηPR : ℝ)
    (hW : ‖W‖ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hηPR : 0 ≤ ηPR)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∑ i, r i = 1) (m : ℕ) (j : κ) :
    ∀ k : ℕ, Real.exp (-(k : ℝ) * (3 * ηPR + η * B)) *
        (∑ i, r i * otP W r c B η ημ ηPR (m + k) i j) ≤
      ∑ i, r i * otP W r c B η ημ ηPR m i j +
        Real.exp (-B) * ∑ l ∈ Finset.range k, Real.exp (-(l : ℝ) * (3 * ηPR + η * B))
  | 0 => by simp
  | k + 1 => by
    let S := 3 * ηPR + η * B
    have hstep := sum_mul_otP_step_back c B η ημ ηPR hW hη0 hη1 hηPR hr0 hr1 (m + k) j
    have ih := sum_mul_otP_add_back c B η ημ ηPR hW hη0 hη1 hηPR hr0 hr1 m j k
    have hexp_eq : Real.exp (-((k + 1 : ℕ) : ℝ) * S) =
        Real.exp (-(k : ℝ) * S) * Real.exp (-S) := by
      rw [← Real.exp_add]; push_cast; ring_nf
    calc Real.exp (-((k + 1 : ℕ) : ℝ) * S) *
            (∑ i, r i * otP W r c B η ημ ηPR (m + (k + 1)) i j)
        = Real.exp (-(k : ℝ) * S) *
            (Real.exp (-S) * (∑ i, r i * otP W r c B η ημ ηPR (m + k + 1) i j)) := by
          rw [hexp_eq, Nat.add_assoc]; ring
      _ ≤ Real.exp (-(k : ℝ) * S) *
            (∑ i, r i * otP W r c B η ημ ηPR (m + k) i j + Real.exp (-B)) :=
          mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le
      _ ≤ (∑ i, r i * otP W r c B η ημ ηPR m i j +
            Real.exp (-B) * ∑ l ∈ Finset.range k, Real.exp (-(l : ℝ) * S)) +
            Real.exp (-B) * Real.exp (-(k : ℝ) * S) := by linarith
      _ = ∑ i, r i * otP W r c B η ημ ηPR m i j +
            Real.exp (-B) * ∑ l ∈ Finset.range (k + 1), Real.exp (-(l : ℝ) * S) := by
          rw [Finset.sum_range_succ]; ring

/-- **Multi-step backward primal inequality**: for `0 < S`
with `S := 3 * ηPR + η * B` and `k ≤ t`,
`Real.exp (-(k : ℝ) * S) * (∑ i, r i * otP ... t i j) - Real.exp (-B) / (1 - Real.exp (-S)) ≤
∑ i, r i * otP ... (t - k) i j`. -/
theorem sum_mul_otP_sub_le [Fintype ι] [Fintype κ] [Nonempty κ]
    {W : Matrix ι κ ℝ} {r : ι → ℝ} (c : κ → ℝ) {B η : ℝ} (ημ : κ → ℝ) {ηPR : ℝ}
    (hW : ‖W‖ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hηPR : 0 ≤ ηPR)
    (hS : 0 < 3 * ηPR + η * B) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∑ i, r i = 1)
    {t k : ℕ} (hk : k ≤ t) (j : κ) :
    Real.exp (-(k : ℝ) * (3 * ηPR + η * B)) * (∑ i, r i * otP W r c B η ημ ηPR t i j) -
        Real.exp (-B) / (1 - Real.exp (-(3 * ηPR + η * B))) ≤
      ∑ i, r i * otP W r c B η ημ ηPR (t - k) i j := by
  let S := 3 * ηPR + η * B
  have hadd := sum_mul_otP_add_back c B η ημ ηPR hW hη0 hη1 hηPR hr0 hr1 (t - k) j k
  rw [Nat.sub_add_cancel hk] at hadd
  have hexp_lt : Real.exp (-S) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hS)
  have hgeom_eq : ∑ l ∈ Finset.range k, Real.exp (-(l : ℝ) * S) =
      (1 - Real.exp (-S) ^ k) / (1 - Real.exp (-S)) := by
    have hpow : ∑ l ∈ Finset.range k, Real.exp (-(l : ℝ) * S) =
        ∑ l ∈ Finset.range k, (Real.exp (-S)) ^ l :=
      Finset.sum_congr rfl fun l _ ↦ by rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hpow, geom_sum_eq hexp_lt.ne, ← neg_div_neg_eq]; ring_nf
  have hgeom_le : ∑ l ∈ Finset.range k, Real.exp (-(l : ℝ) * S) ≤ 1 / (1 - Real.exp (-S)) := by
    rw [hgeom_eq]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (Real.exp_pos (-S)).le k])
      (sub_pos.mpr hexp_lt).le
  have htail := mul_le_mul_of_nonneg_left hgeom_le (Real.exp_pos (-B)).le
  rw [mul_one_div] at htail
  linarith

/-- **Multi-step backward lower bound off `activeColSet`**:
for `j ∉ activeColSet ... t`, `k ≤ t` with `(k : ℝ) * (3 * ηPR + η * B) ≤ 1`,
`Real.exp (-B) / (1 - Real.exp (-(3 * ηPR + η * B))) ≤ 2⁻¹ * (Fintype.card κ : ℝ)⁻¹`, and `0 ≤ c j`,
`2 * c j + (3 / 2 : ℝ) * (Fintype.card κ : ℝ)⁻¹ ≤ ∑ i, r i * otP ... (t - k) i j`. -/
theorem sum_mul_otP_sub_ge_of_notMem [Fintype ι] [Fintype κ] [Nonempty κ]
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {B η : ℝ} {ημ : κ → ℝ} {ηPR : ℝ}
    (hW : ‖W‖ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hηPR : 0 ≤ ηPR)
    (hS : 0 < 3 * ηPR + η * B) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∑ i, r i = 1)
    {t k : ℕ} (hk : k ≤ t) (hkS : (k : ℝ) * (3 * ηPR + η * B) ≤ 1)
    (hgeom : Real.exp (-B) / (1 - Real.exp (-(3 * ηPR + η * B))) ≤
      (2 : ℝ)⁻¹ * (Fintype.card κ : ℝ)⁻¹)
    {j : κ} (hcj : 0 ≤ c j) (hj : j ∉ activeColSet W r c B η ημ ηPR t) :
    2 * c j + (3 / 2 : ℝ) * (Fintype.card κ : ℝ)⁻¹ ≤
      ∑ i, r i * otP W r c B η ημ ηPR (t - k) i j := by
  have hj_ge : 2 * Real.exp 1 * (c j + (Fintype.card κ : ℝ)⁻¹) ≤
      ∑ i, r i * otP W r c B η ημ ηPR t i j :=
    not_lt.mp ((mem_activeColSet_iff W r c B η ημ ηPR t j).not.mp hj)
  have hcn_nn : 0 ≤ c j + (Fintype.card κ : ℝ)⁻¹ :=
    add_nonneg hcj (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hexp_ge : Real.exp (-1) ≤ Real.exp (-(k : ℝ) * (3 * ηPR + η * B)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hprod : 2 * (c j + (Fintype.card κ : ℝ)⁻¹) ≤
      Real.exp (-(k : ℝ) * (3 * ηPR + η * B)) *
        ∑ i, r i * otP W r c B η ημ ηPR t i j := by
    have h1 := mul_le_mul hexp_ge hj_ge
      (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 1).le) hcn_nn) (Real.exp_pos _).le
    have hid : Real.exp (-1) * (2 * Real.exp 1 * (c j + (Fintype.card κ : ℝ)⁻¹)) =
        2 * (c j + (Fintype.card κ : ℝ)⁻¹) := by
      calc Real.exp (-1) * (2 * Real.exp 1 * (c j + (Fintype.card κ : ℝ)⁻¹))
          = 2 * (Real.exp (-1) * Real.exp 1) * (c j + (Fintype.card κ : ℝ)⁻¹) := by ring
        _ = 2 * (c j + (Fintype.card κ : ℝ)⁻¹) := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    exact hid.symm.trans_le h1
  linarith [sum_mul_otP_sub_le c ημ hW hη0 hη1 hηPR hS hr0 hr1 hk j]

/-- **Early-iteration column membership**: when
`(t : ℝ) * (3 * ηPR + η * B) ≤ 1`,
`Real.exp (-B) / (1 - Real.exp (-(3 * ηPR + η * B))) ≤ 2⁻¹ * (Fintype.card κ : ℝ)⁻¹`, and
`0 ≤ c j`, column `j` lies in `activeColSet ... t`. -/
theorem mem_activeColSet_of_mul_le_one [Fintype ι] [Fintype κ] [Nonempty κ]
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {B η : ℝ} {ημ : κ → ℝ} {ηPR : ℝ}
    (hW : ‖W‖ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hηPR : 0 ≤ ηPR)
    (hS : 0 < 3 * ηPR + η * B) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∑ i, r i = 1)
    (hgeom : Real.exp (-B) / (1 - Real.exp (-(3 * ηPR + η * B))) ≤
      (2 : ℝ)⁻¹ * (Fintype.card κ : ℝ)⁻¹)
    {t : ℕ} (htS : (t : ℝ) * (3 * ηPR + η * B) ≤ 1) {j : κ} (hcj : 0 ≤ c j) :
    j ∈ activeColSet W r c B η ημ ηPR t := by
  by_contra hnot
  have hge := sum_mul_otP_sub_ge_of_notMem hW hη0 hη1 hηPR hS hr0 hr1 le_rfl htS hgeom hcj hnot
  have hzero : ∑ i, r i * otP W r c B η ημ ηPR (t - t) i j = (Fintype.card κ : ℝ)⁻¹ := by
    simp [otPInit_apply, ← Finset.sum_mul, hr1]
  rw [hzero] at hge
  have hinv_pos : (0 : ℝ) < (Fintype.card κ : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  linarith

/-- **Early-iteration completeness of `activeColSet`**: when
`(t : ℝ) * (3 * ηPR + η * B) ≤ 1` and `∀ j, 0 ≤ c j`, every column lies in `activeColSet ... t`,
so `activeColSet W r c B η ημ ηPR t = Set.univ`. -/
theorem eq_activeColSet_of_mul_le_one [Fintype ι] [Fintype κ] [Nonempty κ]
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {B η : ℝ} {ημ : κ → ℝ} {ηPR : ℝ}
    (hW : ‖W‖ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hηPR : 0 ≤ ηPR)
    (hS : 0 < 3 * ηPR + η * B) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∑ i, r i = 1)
    (hgeom : Real.exp (-B) / (1 - Real.exp (-(3 * ηPR + η * B))) ≤
      (2 : ℝ)⁻¹ * (Fintype.card κ : ℝ)⁻¹)
    {t : ℕ} (htS : (t : ℝ) * (3 * ηPR + η * B) ≤ 1) (hc : ∀ j, 0 ≤ c j) :
    activeColSet W r c B η ημ ηPR t = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun j ↦
    mem_activeColSet_of_mul_le_one hW hη0 hη1 hηPR hS hr0 hr1 hgeom htS (hc j)

private lemma sum_mul_otPMid_sub_succ_ge_of_step_low [Fintype ι] [Fintype κ]
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {B η : ℝ} {ημ : κ → ℝ} {ηPR M : ℝ}
    (hW : ‖W‖ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hηPR : 0 ≤ ηPR)
    (hS : 0 < 3 * ηPR + η * B) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∑ i, r i = 1)
    (hM_ge_one : 1 ≤ M) (hMadj : M ≤ Real.exp (1 / 2))
    (hgeom : Real.exp (-B) / (1 - Real.exp (-(3 * ηPR + η * B))) ≤
      (2 : ℝ)⁻¹ * (Fintype.card κ : ℝ)⁻¹)
    {t k : ℕ} (hk : k ≤ t) (hkS : (k : ℝ) * (3 * ηPR + η * B) ≤ 1 / 2)
    {j : κ} (hcj : 0 ≤ c j) (hj : j ∉ activeColSet W r c B η ημ ηPR t)
    (hlow : ∀ i, M⁻¹ * otP W r c B η ημ ηPR (t - k) i j ≤
      otPMid W r c B η ημ ηPR (t - k + 1) i j) :
    2 * c j + (3 / 2 : ℝ) * (Fintype.card κ : ℝ)⁻¹ ≤
      ∑ i, r i * otPMid W r c B η ημ ηPR (t - k + 1) i j := by
  let S := 3 * ηPR + η * B
  have : Nonempty κ := ⟨j⟩
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
  have hMinv_ge : Real.exp (-1 / 2 : ℝ) ≤ M⁻¹ := by
    have heq : (Real.exp (1 / 2))⁻¹ = Real.exp (-1 / 2 : ℝ) := by rw [← Real.exp_neg]; ring_nf
    exact heq ▸ inv_anti₀ hM_pos hMadj
  have hmid_step : M⁻¹ * ∑ i, r i * otP W r c B η ημ ηPR (t - k) i j ≤
      ∑ i, r i * otPMid W r c B η ημ ηPR (t - k + 1) i j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by linarith [mul_le_mul_of_nonneg_left (hlow i) (hr0 i)]
  have hback_mul := mul_le_mul_of_nonneg_left
    (sum_mul_otP_sub_le c ημ hW hη0 hη1 hηPR hS hr0 hr1 hk j) (inv_pos.mpr hM_pos).le
  have hj_ge : 2 * Real.exp 1 * (c j + (Fintype.card κ : ℝ)⁻¹) ≤
      ∑ i, r i * otP W r c B η ημ ηPR t i j :=
    not_lt.mp ((mem_activeColSet_iff W r c B η ημ ηPR t j).not.mp hj)
  have hcn_nn : 0 ≤ c j + (Fintype.card κ : ℝ)⁻¹ :=
    add_nonneg hcj (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hexp_ge : Real.exp (-1 / 2 : ℝ) ≤ Real.exp (-(k : ℝ) * S) :=
    Real.exp_le_exp.mpr (by linarith)
  have hcoeff_ge : Real.exp (-1) ≤ M⁻¹ * Real.exp (-(k : ℝ) * S) := by
    have h1 := mul_le_mul hMinv_ge hexp_ge (Real.exp_pos _).le (inv_pos.mpr hM_pos).le
    have heq : Real.exp (-1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) = Real.exp (-1) := by
      rw [← Real.exp_add]; ring_nf
    exact heq.symm.trans_le h1
  have hfirst_ge : 2 * (c j + (Fintype.card κ : ℝ)⁻¹) ≤
      M⁻¹ * (Real.exp (-(k : ℝ) * S) * ∑ i, r i * otP W r c B η ημ ηPR t i j) := by
    have h1 := mul_le_mul hcoeff_ge hj_ge
      (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 1).le) hcn_nn)
      (mul_nonneg (inv_pos.mpr hM_pos).le (Real.exp_pos _).le)
    have hid : Real.exp (-1) * (2 * Real.exp 1 * (c j + (Fintype.card κ : ℝ)⁻¹)) =
        2 * (c j + (Fintype.card κ : ℝ)⁻¹) := by
      rw [show Real.exp (-1) * (2 * Real.exp 1 * (c j + (Fintype.card κ : ℝ)⁻¹)) =
        2 * (Real.exp (-1) * Real.exp 1) * (c j + (Fintype.card κ : ℝ)⁻¹) by ring,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    exact (hid.symm.trans_le h1).trans_eq (by ring)
  have htail_le : M⁻¹ * (Real.exp (-B) / (1 - Real.exp (-S))) ≤
      (2 : ℝ)⁻¹ * (Fintype.card κ : ℝ)⁻¹ := by
    have hdiv_nn : 0 ≤ Real.exp (-B) / (1 - Real.exp (-S)) := div_nonneg (Real.exp_pos _).le
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hS.le)))
    exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hM_ge_one) hdiv_nn).trans
      ((one_mul _).trans_le hgeom)
  linarith

/-- **Multi-step backward midpoint lower bound off `activeColSet` under `Real.log |κ| ≤ B`**:
for all `k ≤ t` with `(k : ℝ) * S ≤ 1 / 2`, `(1 + Real.exp (-B)) * Real.exp S ≤ Real.exp (1 / 2)`,
`Real.exp (-B) / (1 - Real.exp (-S)) ≤ 2⁻¹ * (Fintype.card κ : ℝ)⁻¹`, and `j ∉ activeColSet ... t`,
`2 * c j + (3 / 2 : ℝ) * (Fintype.card κ : ℝ)⁻¹ ≤ ∑ i, r i * otPMid ... (t - k + 1) i j`. -/
theorem sum_mul_otPMid_sub_succ_ge_of_notMem_of_log_card_le [Fintype ι] [Fintype κ] [Nonempty κ]
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {B η : ℝ} {ημ : κ → ℝ} {ηPR : ℝ}
    (hW : ‖W‖ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hηPR : 0 ≤ ηPR)
    (hS : 0 < 3 * ηPR + η * B) (hlogB : Real.log (Fintype.card κ) ≤ B)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∑ i, r i = 1)
    (hMadj : (1 + Real.exp (-B)) * Real.exp (3 * ηPR + η * B) ≤ Real.exp (1 / 2))
    (hgeom : Real.exp (-B) / (1 - Real.exp (-(3 * ηPR + η * B))) ≤
      (2 : ℝ)⁻¹ * (Fintype.card κ : ℝ)⁻¹)
    {t k : ℕ} (hk : k ≤ t) (hkS : (k : ℝ) * (3 * ηPR + η * B) ≤ 1 / 2)
    {j : κ} (hcj : 0 ≤ c j) (hj : j ∉ activeColSet W r c B η ημ ηPR t) :
    2 * c j + (3 / 2 : ℝ) * (Fintype.card κ : ℝ)⁻¹ ≤
      ∑ i, r i * otPMid W r c B η ημ ηPR (t - k + 1) i j :=
  sum_mul_otPMid_sub_succ_ge_of_step_low hW hη0 hη1 hηPR hS hr0 hr1
    (one_le_mul_of_one_le_of_one_le (by linarith [Real.exp_pos (-B)]) (Real.one_le_exp hS.le))
    hMadj hgeom hk hkS hcj hj fun i ↦
    otPMid_ge_otP_of_log_card_le hW hη0 hη1 hηPR hlogB (t - k) i j

/-- **Multi-step backward midpoint lower bound off `activeColSet`** (for unconstrained `B : ℝ`):
for all `k ≤ t` with `(k : ℝ) * S ≤ 1 / 2`,
`(1 + (Fintype.card κ : ℝ) * Real.exp (-B)) * Real.exp S ≤ Real.exp (1 / 2)`,
`Real.exp (-B) / (1 - Real.exp (-S)) ≤ 2⁻¹ * (Fintype.card κ : ℝ)⁻¹`, and `j ∉ activeColSet ... t`,
`2 * c j + (3 / 2 : ℝ) * (Fintype.card κ : ℝ)⁻¹ ≤ ∑ i, r i * otPMid ... (t - k + 1) i j`. -/
theorem sum_mul_otPMid_sub_succ_ge_of_notMem [Fintype ι] [Fintype κ] [Nonempty κ]
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {B η : ℝ} {ημ : κ → ℝ} {ηPR : ℝ}
    (hW : ‖W‖ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hηPR : 0 ≤ ηPR)
    (hS : 0 < 3 * ηPR + η * B) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∑ i, r i = 1)
    (hMadj : (1 + (Fintype.card κ : ℝ) * Real.exp (-B)) * Real.exp (3 * ηPR + η * B) ≤
      Real.exp (1 / 2))
    (hgeom : Real.exp (-B) / (1 - Real.exp (-(3 * ηPR + η * B))) ≤
      (2 : ℝ)⁻¹ * (Fintype.card κ : ℝ)⁻¹)
    {t k : ℕ} (hk : k ≤ t) (hkS : (k : ℝ) * (3 * ηPR + η * B) ≤ 1 / 2)
    {j : κ} (hcj : 0 ≤ c j) (hj : j ∉ activeColSet W r c B η ημ ηPR t) :
    2 * c j + (3 / 2 : ℝ) * (Fintype.card κ : ℝ)⁻¹ ≤
      ∑ i, r i * otPMid W r c B η ημ ηPR (t - k + 1) i j :=
  sum_mul_otPMid_sub_succ_ge_of_step_low hW hη0 hη1 hηPR hS hr0 hr1
    (one_le_mul_of_one_le_of_one_le
      (by linarith [mul_nonneg (Nat.cast_nonneg (Fintype.card κ)) (Real.exp_pos (-B)).le])
      (Real.one_le_exp hS.le))
    hMadj hgeom hk hkS hcj hj fun i ↦ otPMid_ge_otP hW hη0 hη1 hηPR (t - k) i j

end BackwardLowerBounds

/-! ### 5. Dual ratio monotonicity, saturation, and `exp (-B)` tail bounds -/

section DualSaturation

variable {ι κ : Type*}

/-- Exact `Bool` coordinate ratio formula for `otMuUpdateStep`:
`otMuUpdateStep ... j true / otMuUpdateStep ... j false =
(μBase j true / μBase j false) ^ (1 - η) * Real.exp (2 * ημ j * ((∑ i, r i * pGrad i j) - c j))`.
-/
theorem otMuUpdateStep_bool_div [Fintype ι] (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (ημ : κ → ℝ)
    {μBase : κ → Bool → ℝ} (pGrad : ι → κ → ℝ) {j : κ} (hμ : ∀ b, 0 < μBase j b) :
    otMuUpdateStep r c η ημ μBase pGrad j true /
        otMuUpdateStep r c η ημ μBase pGrad j false =
      (μBase j true / μBase j false) ^ (1 - η) *
        Real.exp (2 * ημ j * ((∑ i, r i * pGrad i j) - c j)) := by
  let d : ℝ := (∑ i, r i * pGrad i j) - c j
  have hsum : 0 < ∑ b : Bool, μBase j b ^ (1 - η) *
      Real.exp (ημ j * (if b then (1 : ℝ) else -1) * d) :=
    Finset.sum_pos (fun b _ ↦ mul_pos (Real.rpow_pos_of_pos (hμ b) _) (Real.exp_pos _))
      Finset.univ_nonempty
  simp only [otMuUpdateStep_apply, normalizeProb_apply]
  rw [div_div_div_cancel_right₀ hsum.ne']
  have hpow : μBase j true ^ (1 - η) / μBase j false ^ (1 - η) =
      (μBase j true / μBase j false) ^ (1 - η) :=
    (Real.div_rpow (hμ true).le (hμ false).le (1 - η)).symm
  have hexp : Real.exp (ημ j * 1 * d) / Real.exp (ημ j * (-1) * d) =
      Real.exp (2 * ημ j * d) := by rw [← Real.exp_sub]; ring_nf
  calc (μBase j true ^ (1 - η) * Real.exp (ημ j * (if true then (1 : ℝ) else -1) * d)) /
          (μBase j false ^ (1 - η) * Real.exp (ημ j * (if false then (1 : ℝ) else -1) * d))
      = (μBase j true ^ (1 - η) / μBase j false ^ (1 - η)) *
          (Real.exp (ημ j * 1 * d) / Real.exp (ημ j * (-1) * d)) := by simp; ring
    _ = (μBase j true / μBase j false) ^ (1 - η) * Real.exp (2 * ημ j * d) := by rw [hpow, hexp]

/-- **One-step dual ratio lower bound**:
handling both `otMu ... (s + 1) j false ≤ true` and `true < false` uniformly via
`adjustVec_bool_div_eq_min` and `adjustVec_bool_div_eq_max`,
`min ((otMuAdj ... s j true / otMuAdj ... s j false) * Real.exp Δ) (Real.exp B) ≤
otMuAdj ... (s + 1) j true / otMuAdj ... (s + 1) j false`. -/
theorem min_mul_exp_le_otMuAdj_bool_div [Fintype ι] [Fintype κ]
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {B η : ℝ} {ημ : κ → ℝ} {ηPR : ℝ}
    (hB : 0 ≤ B) (hη0 : 0 ≤ η) {s : ℕ} {j : κ} {Δ : ℝ}
    (hΔ : Δ ≤ 2 * ημ j * ((∑ i, r i * otPMid W r c B η ημ ηPR (s + 1) i j) - c j) - η * B) :
    min ((otMuAdj W r c B η ημ ηPR s j true /
        otMuAdj W r c B η ημ ηPR s j false) * Real.exp Δ) (Real.exp B) ≤
      otMuAdj W r c B η ημ ηPR (s + 1) j true /
        otMuAdj W r c B η ημ ηPR (s + 1) j false := by
  let ρs := otMuAdj W r c B η ημ ηPR s j true / otMuAdj W r c B η ημ ηPR s j false
  let ρMid := otMu W r c B η ημ ηPR (s + 1) j true / otMu W r c B η ημ ηPR (s + 1) j false
  have hbounds := otMuAdj_bool_div_bounds W r c B η ημ ηPR hB s j
  have hρs_pos : 0 < ρs := (Real.exp_pos (-B)).trans_le hbounds.1
  have hstep : ρMid = ρs ^ (1 - η) *
      Real.exp (2 * ημ j * ((∑ i, r i * otPMid W r c B η ημ ηPR (s + 1) i j) - c j)) := by
    simp only [ρMid, ρs, otMu_succ]
    exact otMuUpdateStep_bool_div r c η ημ (otPMid W r c B η ημ ηPR (s + 1))
      (otMuAdj_pos W r c B η ημ ηPR s j)
  have hpow_ge : ρs * Real.exp (-η * B) ≤ ρs ^ (1 - η) := by
    have hsplit : ρs ^ (1 - η) = ρs * ρs ^ (-η) := by
      rw [sub_eq_add_neg, Real.rpow_add hρs_pos, Real.rpow_one]
    have hneg : Real.exp (-η * B) ≤ ρs ^ (-η) := by
      rw [Real.rpow_neg hρs_pos.le]
      have hinv := inv_anti₀ (Real.rpow_pos_of_pos hρs_pos η)
        (Real.rpow_le_rpow hρs_pos.le hbounds.2 hη0)
      have hexp : ((Real.exp B) ^ η)⁻¹ = Real.exp (-η * B) := by
        rw [← Real.exp_mul, ← Real.exp_neg]; ring_nf
      exact hexp ▸ hinv
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left hneg hρs_pos.le
  have hρMid_ge : ρs * Real.exp Δ ≤ ρMid := by
    have hexp_le : Real.exp Δ ≤
        Real.exp (-η * B) *
          Real.exp (2 * ημ j * ((∑ i, r i * otPMid W r c B η ημ ηPR (s + 1) i j) - c j)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    calc ρs * Real.exp Δ
        ≤ (ρs * Real.exp (-η * B)) *
            Real.exp (2 * ημ j * ((∑ i, r i * otPMid W r c B η ημ ηPR (s + 1) i j) - c j)) := by
          have := mul_le_mul_of_nonneg_left hexp_le hρs_pos.le; linarith
      _ ≤ ρs ^ (1 - η) *
            Real.exp (2 * ημ j * ((∑ i, r i * otPMid W r c B η ημ ηPR (s + 1) i j) - c j)) :=
          mul_le_mul_of_nonneg_right hpow_ge (Real.exp_pos _).le
      _ = ρMid := hstep.symm
  rw [otMuAdj_succ]
  rcases le_or_gt (otMu W r c B η ημ ηPR (s + 1) j false)
      (otMu W r c B η ημ ηPR (s + 1) j true) with hle | hlt
  · rw [adjustVec_bool_div_eq_min hB (otMu_pos W r c B η ημ ηPR (s + 1) j false) hle]
    exact le_min ((min_le_left _ _).trans hρMid_ge) (min_le_right _ _)
  · rw [adjustVec_bool_div_eq_max hB (otMu_pos W r c B η ημ ηPR (s + 1) j false) hlt]
    exact (min_le_left _ _).trans (hρMid_ge.trans (le_max_left _ _))

/-- **Dual ratio step monotonicity**:
when `0 ≤ Δ` and `Δ ≤ 2 * ημ j * (∑ i, r i * otPMid ... (s + 1) i j - c j) - η * B`,
`otMuAdj ... s j true / otMuAdj ... s j false ≤
otMuAdj ... (s + 1) j true / otMuAdj ... (s + 1) j false`. -/
theorem otMuAdj_bool_div_mono_step [Fintype ι] [Fintype κ]
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {B η : ℝ} {ημ : κ → ℝ} {ηPR : ℝ}
    (hB : 0 ≤ B) (hη0 : 0 ≤ η) {s : ℕ} {j : κ} {Δ : ℝ} (hΔ0 : 0 ≤ Δ)
    (hΔ : Δ ≤ 2 * ημ j * ((∑ i, r i * otPMid W r c B η ημ ηPR (s + 1) i j) - c j) - η * B) :
    otMuAdj W r c B η ημ ηPR s j true / otMuAdj W r c B η ημ ηPR s j false ≤
      otMuAdj W r c B η ημ ηPR (s + 1) j true / otMuAdj W r c B η ημ ηPR (s + 1) j false := by
  have hbounds := otMuAdj_bool_div_bounds W r c B η ημ ηPR hB s j
  have hρ_nn : 0 ≤ otMuAdj W r c B η ημ ηPR s j true / otMuAdj W r c B η ημ ηPR s j false :=
    (Real.exp_pos (-B)).le.trans hbounds.1
  have hmul : otMuAdj W r c B η ημ ηPR s j true / otMuAdj W r c B η ημ ηPR s j false ≤
      (otMuAdj W r c B η ημ ηPR s j true / otMuAdj W r c B η ημ ηPR s j false) * Real.exp Δ :=
    le_mul_of_one_le_right hρ_nn (Real.one_le_exp hΔ0)
  exact (le_min hmul hbounds.2).trans (min_mul_exp_le_otMuAdj_bool_div hB hη0 hΔ)

/-- **`τ₀`-step saturation from step bounds**: if every step `s ∈ [t - τ₀, t)` has dual drift at
least
`Δ ≥ 0` with `2 * B ≤ τ₀ * Δ`, then
`otMuAdj ... t j true / otMuAdj ... t j false = Real.exp B`. -/
theorem otMuAdj_bool_div_eq_exp_of_forall_step [Fintype ι] [Fintype κ]
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {B η : ℝ} {ημ : κ → ℝ} {ηPR : ℝ}
    (hB : 0 ≤ B) (hη0 : 0 ≤ η) {t τ₀ : ℕ} (hτ₀ : τ₀ ≤ t) {j : κ} {Δ : ℝ} (hΔ0 : 0 ≤ Δ)
    (hτ₀Δ : 2 * B ≤ (τ₀ : ℝ) * Δ)
    (hstep : ∀ s, t - τ₀ ≤ s → s < t →
      Δ ≤ 2 * ημ j * ((∑ i, r i * otPMid W r c B η ημ ηPR (s + 1) i j) - c j) - η * B) :
    otMuAdj W r c B η ημ ηPR t j true / otMuAdj W r c B η ημ ηPR t j false = Real.exp B := by
  let ρ : ℕ → ℝ := fun s ↦ otMuAdj W r c B η ημ ηPR s j true / otMuAdj W r c B η ημ ηPR s j false
  have hind : ∀ m : ℕ, m ≤ τ₀ → min (ρ (t - τ₀) * Real.exp ((m : ℝ) * Δ)) (Real.exp B) ≤
      ρ (t - τ₀ + m) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have ih_m := ih (Nat.le_of_succ_le hm)
      have h1 := min_mul_exp_le_otMuAdj_bool_div hB hη0
        (hstep (t - τ₀ + m) (Nat.le_add_right _ _) (by omega))
      have hmul := mul_le_mul_of_nonneg_right ih_m (Real.exp_pos Δ).le
      rw [min_mul_of_nonneg _ _ (Real.exp_pos Δ).le] at hmul
      have hexp1 : ρ (t - τ₀) * Real.exp ((m : ℝ) * Δ) * Real.exp Δ =
          ρ (t - τ₀) * Real.exp (((m + 1 : ℕ) : ℝ) * Δ) := by
        rw [mul_assoc, ← Real.exp_add]; push_cast; ring_nf
      have hexp2 : Real.exp B ≤ Real.exp B * Real.exp Δ :=
        le_mul_of_one_le_right (Real.exp_pos B).le (Real.one_le_exp hΔ0)
      rw [hexp1] at hmul
      have hmin_le : min (ρ (t - τ₀) * Real.exp (((m + 1 : ℕ) : ℝ) * Δ)) (Real.exp B) ≤
          min (ρ (t - τ₀ + m) * Real.exp Δ) (Real.exp B) :=
        le_min ((le_min (min_le_left _ _) ((min_le_right _ _).trans hexp2)).trans hmul)
          (min_le_right _ _)
      simpa [ρ, Nat.add_assoc] using hmin_le.trans h1
  have hfin := hind τ₀ le_rfl
  rw [Nat.sub_add_cancel hτ₀] at hfin
  have hbase := (otMuAdj_bool_div_bounds W r c B η ημ ηPR hB (t - τ₀) j).1
  have hgrow : Real.exp B ≤ ρ (t - τ₀) * Real.exp ((τ₀ : ℝ) * Δ) := by
    have hexp : Real.exp B ≤ Real.exp (-B) * Real.exp ((τ₀ : ℝ) * Δ) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    exact hexp.trans (mul_le_mul_of_nonneg_right hbase (Real.exp_pos ((τ₀ : ℝ) * Δ)).le)
  exact le_antisymm (otMuAdj_bool_div_bounds W r c B η ημ ηPR hB t j).2
    ((le_min hgrow le_rfl).trans hfin)

/-- **`τ₀`-step saturation off `activeColSet`**: for `j ∉ activeColSet ... t` (which automatically
forces
`τ₀ < t` when `(τ₀ : ℝ) * (3 * ηPR + η * B) ≤ 1 / 2`), if `2 * B ≤ τ₀ * Δ` and
`0 ≤ Δ ≤ 2 * ημ j * (c j + (3 / 2) * (Fintype.card κ : ℝ)⁻¹) - η * B`, then
`otMuAdj ... t j true / otMuAdj ... t j false = Real.exp B`. -/
theorem otMuAdj_bool_div_eq_exp_of_notMem [Fintype ι] [Fintype κ] [Nonempty κ]
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {B η : ℝ} {ημ : κ → ℝ} {ηPR : ℝ}
    (hW : ‖W‖ ≤ 1) (hB : 0 ≤ B) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hηPR : 0 ≤ ηPR)
    (hS : 0 < 3 * ηPR + η * B) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∑ i, r i = 1)
    (hMadj : (1 + (Fintype.card κ : ℝ) * Real.exp (-B)) * Real.exp (3 * ηPR + η * B) ≤
      Real.exp (1 / 2))
    (hgeom : Real.exp (-B) / (1 - Real.exp (-(3 * ηPR + η * B))) ≤
      (2 : ℝ)⁻¹ * (Fintype.card κ : ℝ)⁻¹)
    {t τ₀ : ℕ} (hτ₀S : (τ₀ : ℝ) * (3 * ηPR + η * B) ≤ 1 / 2)
    {j : κ} (hcj : 0 ≤ c j) (hημ : 0 ≤ ημ j) {Δ : ℝ} (hΔ0 : 0 ≤ Δ)
    (hτ₀Δ : 2 * B ≤ (τ₀ : ℝ) * Δ)
    (hΔ : Δ ≤ 2 * ημ j * (c j + (3 / 2 : ℝ) * (Fintype.card κ : ℝ)⁻¹) - η * B)
    (hj : j ∉ activeColSet W r c B η ημ ηPR t) :
    otMuAdj W r c B η ημ ηPR t j true / otMuAdj W r c B η ημ ηPR t j false = Real.exp B := by
  have hτ₀_lt_t : τ₀ < t := by
    by_contra hle
    have htS : (t : ℝ) * (3 * ηPR + η * B) ≤ 1 := by
      have hcast : (t : ℝ) ≤ (τ₀ : ℝ) := Nat.cast_le.mpr (Nat.le_of_not_lt hle)
      nlinarith [hS]
    exact hj (mem_activeColSet_of_mul_le_one hW hη0 hη1 hηPR hS hr0 hr1 hgeom htS hcj)
  refine otMuAdj_bool_div_eq_exp_of_forall_step hB hη0 hτ₀_lt_t.le hΔ0 hτ₀Δ fun s hs_ge hs_lt ↦ ?_
  let k := t - s
  have hkS : (k : ℝ) * (3 * ηPR + η * B) ≤ 1 / 2 := by
    have hcast : (k : ℝ) ≤ (τ₀ : ℝ) := Nat.cast_le.mpr (by omega)
    nlinarith [hS]
  have hpMid_ge := sum_mul_otPMid_sub_succ_ge_of_notMem hW hη0 hη1 hηPR hS hr0 hr1
    hMadj hgeom (Nat.sub_le t s) hkS hcj hj
  have hs_eq : t - k + 1 = s + 1 := by omega
  rw [hs_eq] at hpMid_ge
  have hdrift : c j + (3 / 2 : ℝ) * (Fintype.card κ : ℝ)⁻¹ ≤
      (∑ i, r i * otPMid W r c B η ημ ηPR (s + 1) i j) - c j := by linarith
  have hmul := mul_le_mul_of_nonneg_left hdrift (mul_nonneg zero_le_two hημ)
  linarith

/-- **2D simplex tail bound from ratio lower bound**:
if `ProbabilityTheory.IsProbDist q`, `∀ b, 0 < q b`, and `Real.exp B ≤ q true / q false`, then
`q false ≤ Real.exp (-B)`. -/
theorem bool_false_le_exp_neg_of_exp_le_div {q : Bool → ℝ} {B : ℝ}
    (hq : ProbabilityTheory.IsProbDist q) (hq_pos : ∀ b, 0 < q b)
    (hdiv : Real.exp B ≤ q true / q false) :
    q false ≤ Real.exp (-B) := by
  have hsum : q true + q false = 1 := by simpa [Fintype.sum_bool] using hq.sum_eq_one
  have hmul : Real.exp B * q false ≤ q true := (le_div_iff₀ (hq_pos false)).mp hdiv
  have hdiv1 : q false ≤ 1 / (1 + Real.exp B) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hexp_le : 1 / (1 + Real.exp B) ≤ Real.exp (-B) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos B) (by linarith)
  exact hdiv1.trans hexp_le

/-- **Adjusted dual tail bound off `activeColSet`**:
under the saturation hypotheses of `otMuAdj_bool_div_eq_exp_of_notMem`,
`otMuAdj ... t j false ≤ Real.exp (-B)`. -/
theorem otMuAdj_neg_le_exp_neg [Fintype ι] [Fintype κ] [Nonempty κ]
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {B η : ℝ} {ημ : κ → ℝ} {ηPR : ℝ}
    (hW : ‖W‖ ≤ 1) (hB : 0 ≤ B) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hηPR : 0 ≤ ηPR)
    (hS : 0 < 3 * ηPR + η * B) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∑ i, r i = 1)
    (hMadj : (1 + (Fintype.card κ : ℝ) * Real.exp (-B)) * Real.exp (3 * ηPR + η * B) ≤
      Real.exp (1 / 2))
    (hgeom : Real.exp (-B) / (1 - Real.exp (-(3 * ηPR + η * B))) ≤
      (2 : ℝ)⁻¹ * (Fintype.card κ : ℝ)⁻¹)
    {t τ₀ : ℕ} (hτ₀S : (τ₀ : ℝ) * (3 * ηPR + η * B) ≤ 1 / 2)
    {j : κ} (hcj : 0 ≤ c j) (hημ : 0 ≤ ημ j) {Δ : ℝ} (hΔ0 : 0 ≤ Δ)
    (hτ₀Δ : 2 * B ≤ (τ₀ : ℝ) * Δ)
    (hΔ : Δ ≤ 2 * ημ j * (c j + (3 / 2 : ℝ) * (Fintype.card κ : ℝ)⁻¹) - η * B)
    (hj : j ∉ activeColSet W r c B η ημ ηPR t) :
    otMuAdj W r c B η ημ ηPR t j false ≤ Real.exp (-B) :=
  bool_false_le_exp_neg_of_exp_le_div (isProbDist_otMuAdj W r c B η ημ ηPR t j)
    (otMuAdj_pos W r c B η ημ ηPR t j)
    (otMuAdj_bool_div_eq_exp_of_notMem hW hB hη0 hη1 hηPR hS hr0 hr1 hMadj hgeom hτ₀S hcj hημ hΔ0
      hτ₀Δ hΔ hj).ge

private lemma exp_le_otMuUpdateStep_bool_div_of_eq_exp [Fintype ι]
    {r : ι → ℝ} {c : κ → ℝ} {B η : ℝ} {ημ : κ → ℝ} {μBase : κ → Bool → ℝ} {pGrad : ι → κ → ℝ}
    {j : κ} (hμ : ∀ b, 0 < μBase j b) (hratio : μBase j true / μBase j false = Real.exp B)
    (hdrift : 0 ≤ 2 * ημ j * ((∑ i, r i * pGrad i j) - c j) - η * B) :
    Real.exp B ≤
      otMuUpdateStep r c η ημ μBase pGrad j true /
        otMuUpdateStep r c η ημ μBase pGrad j false := by
  rw [otMuUpdateStep_bool_div r c η ημ pGrad hμ, hratio, ← Real.exp_mul, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- **Midpoint dual tail bound off `activeColSet`**:
under the saturation hypotheses of `otMuAdj_bool_div_eq_exp_of_notMem`,
`otMuMid ... (t + 1) j false ≤ Real.exp (-B)`. -/
theorem otMuMid_neg_le_exp_neg [Fintype ι] [Fintype κ] [Nonempty κ]
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {B η : ℝ} {ημ : κ → ℝ} {ηPR : ℝ}
    (hW : ‖W‖ ≤ 1) (hB : 0 ≤ B) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hηPR : 0 ≤ ηPR)
    (hS : 0 < 3 * ηPR + η * B) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∑ i, r i = 1)
    (hMadj : (1 + (Fintype.card κ : ℝ) * Real.exp (-B)) * Real.exp (3 * ηPR + η * B) ≤
      Real.exp (1 / 2))
    (hgeom : Real.exp (-B) / (1 - Real.exp (-(3 * ηPR + η * B))) ≤
      (2 : ℝ)⁻¹ * (Fintype.card κ : ℝ)⁻¹)
    {t τ₀ : ℕ} (hτ₀S : (τ₀ : ℝ) * (3 * ηPR + η * B) ≤ 1 / 2)
    {j : κ} (hcj : 0 ≤ c j) (hημ : 0 ≤ ημ j) {Δ : ℝ} (hΔ0 : 0 ≤ Δ)
    (hτ₀Δ : 2 * B ≤ (τ₀ : ℝ) * Δ)
    (hΔ : Δ ≤ 2 * ημ j * (c j + (3 / 2 : ℝ) * (Fintype.card κ : ℝ)⁻¹) - η * B)
    (hj : j ∉ activeColSet W r c B η ημ ηPR t) :
    otMuMid W r c B η ημ ηPR (t + 1) j false ≤ Real.exp (-B) := by
  have hratio := otMuAdj_bool_div_eq_exp_of_notMem hW hB hη0 hη1 hηPR hS hr0 hr1 hMadj hgeom
    hτ₀S hcj hημ hΔ0 hτ₀Δ hΔ hj
  have hj_ge : 2 * Real.exp 1 * (c j + (Fintype.card κ : ℝ)⁻¹) ≤
      ∑ i, r i * otP W r c B η ημ ηPR t i j :=
    not_lt.mp ((mem_activeColSet_iff W r c B η ημ ηPR t j).not.mp hj)
  have hexp1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hp_ge : 2 * c j + (3 / 2 : ℝ) * (Fintype.card κ : ℝ)⁻¹ ≤
      ∑ i, r i * otP W r c B η ημ ηPR t i j := by
    have hc_le : 2 * c j ≤ 2 * Real.exp 1 * c j := by nlinarith
    have hn_le : (3 / 2 : ℝ) * (Fintype.card κ : ℝ)⁻¹ ≤
        2 * Real.exp 1 * (Fintype.card κ : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (Nat.cast_nonneg _))
    linarith
  have hsub : c j + (3 / 2 : ℝ) * (Fintype.card κ : ℝ)⁻¹ ≤
      (∑ i, r i * otP W r c B η ημ ηPR t i j) - c j := by linarith
  have hdrift : 0 ≤ 2 * ημ j * ((∑ i, r i * otP W r c B η ημ ηPR t i j) - c j) - η * B := by
    linarith [mul_le_mul_of_nonneg_left hsub (mul_nonneg zero_le_two hημ)]
  have hdiv : Real.exp B ≤
      otMuMid W r c B η ημ ηPR (t + 1) j true / otMuMid W r c B η ημ ηPR (t + 1) j false := by
    rw [otMuMid_succ]
    exact exp_le_otMuUpdateStep_bool_div_of_eq_exp (otMuAdj_pos W r c B η ημ ηPR t j) hratio hdrift
  exact bool_false_le_exp_neg_of_exp_le_div
    (isProbDist_otMuMid W r c B η ημ ηPR (t + 1) j) (otMuMid_pos W r c B η ημ ηPR (t + 1) j) hdiv

/-- **Main dual tail bound off `activeColSet`**:
under the saturation hypotheses of `otMuAdj_bool_div_eq_exp_of_notMem`,
`otMu ... (t + 1) j false ≤ Real.exp (-B)`. -/
theorem otMu_neg_le_exp_neg [Fintype ι] [Fintype κ] [Nonempty κ]
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {B η : ℝ} {ημ : κ → ℝ} {ηPR : ℝ}
    (hW : ‖W‖ ≤ 1) (hB : 0 ≤ B) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hηPR : 0 ≤ ηPR)
    (hS : 0 < 3 * ηPR + η * B) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∑ i, r i = 1)
    (hMadj : (1 + (Fintype.card κ : ℝ) * Real.exp (-B)) * Real.exp (3 * ηPR + η * B) ≤
      Real.exp (1 / 2))
    (hgeom : Real.exp (-B) / (1 - Real.exp (-(3 * ηPR + η * B))) ≤
      (2 : ℝ)⁻¹ * (Fintype.card κ : ℝ)⁻¹)
    {t τ₀ : ℕ} (hτ₀S : (τ₀ : ℝ) * (3 * ηPR + η * B) ≤ 1 / 2)
    {j : κ} (hcj : 0 ≤ c j) (hημ : 0 ≤ ημ j) {Δ : ℝ} (hΔ0 : 0 ≤ Δ)
    (hτ₀Δ : 2 * B ≤ (τ₀ : ℝ) * Δ)
    (hΔ : Δ ≤ 2 * ημ j * (c j + (3 / 2 : ℝ) * (Fintype.card κ : ℝ)⁻¹) - η * B)
    (hj : j ∉ activeColSet W r c B η ημ ηPR t) :
    otMu W r c B η ημ ηPR (t + 1) j false ≤ Real.exp (-B) := by
  have hratio := otMuAdj_bool_div_eq_exp_of_notMem hW hB hη0 hη1 hηPR hS hr0 hr1 hMadj hgeom
    hτ₀S hcj hημ hΔ0 hτ₀Δ hΔ hj
  have hpMid_ge := sum_mul_otPMid_sub_succ_ge_of_notMem hW hη0 hη1 hηPR hS hr0 hr1 hMadj hgeom
    (Nat.zero_le t) (by simp) hcj hj
  rw [Nat.sub_zero] at hpMid_ge
  have hsub : c j + (3 / 2 : ℝ) * (Fintype.card κ : ℝ)⁻¹ ≤
      (∑ i, r i * otPMid W r c B η ημ ηPR (t + 1) i j) - c j := by linarith
  have hdrift : 0 ≤
      2 * ημ j * ((∑ i, r i * otPMid W r c B η ημ ηPR (t + 1) i j) - c j) - η * B := by
    linarith [mul_le_mul_of_nonneg_left hsub (mul_nonneg zero_le_two hημ)]
  have hdiv : Real.exp B ≤
      otMu W r c B η ημ ηPR (t + 1) j true / otMu W r c B η ημ ηPR (t + 1) j false := by
    rw [otMu_succ]
    exact exp_le_otMuUpdateStep_bool_div_of_eq_exp (otMuAdj_pos W r c B η ημ ηPR t j) hratio hdrift
  exact bool_false_le_exp_neg_of_exp_le_div
    (isProbDist_otMu W r c B η ημ ηPR (t + 1) j) (otMu_pos W r c B η ημ ηPR (t + 1) j) hdiv

end DualSaturation

/-! ### 6. Sharpness witnesses -/

section Witnesses

/-- Sharpness of `habs : ∀ a, q a = 0 → p a = 0` in `l1NormVec_sq_le_two_mul_sum_mul_log_div`:
for `p = ![1, 0]` and `q = ![0, 1]` on `Bool`, the LHS is `4` while the totalized RHS is `0`. -/
theorem exists_not_l1NormVec_sq_le_of_not_absCont :
    ∃ p q : Bool → ℝ, ProbabilityTheory.IsProbDist p ∧ ProbabilityTheory.IsProbDist q ∧
      ¬ (∀ b, q b = 0 → p b = 0) ∧
      2 * ∑ b : Bool, p b * Real.log (p b / q b) < GameTheory.l1NormVec (p - q) ^ 2 := by
  let p : Bool → ℝ := fun b ↦ if b then 0 else 1
  let q : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hp : ProbabilityTheory.IsProbDist p :=
    ProbabilityTheory.isProbDist_iff.mpr ⟨fun b ↦ by cases b <;> norm_num [p], by simp [p]⟩
  have hq : ProbabilityTheory.IsProbDist q :=
    ProbabilityTheory.isProbDist_iff.mpr ⟨fun b ↦ by cases b <;> norm_num [q], by simp [q]⟩
  refine ⟨p, q, hp, hq, fun h ↦ by simpa [p, q] using h false (by simp [q]), ?_⟩
  have hl1 : GameTheory.l1NormVec (p - q) ^ 2 = 4 := by
    simp [GameTheory.l1NormVec_apply, p, q]; norm_num
  have hkl : 2 * ∑ b : Bool, p b * Real.log (p b / q b) = 0 := by simp [p, q]
  linarith

/-- Sharpness of `0 ≤ x` in `three_mul_sq_sub_one_le`: at `x = -2`,
`2 * (x + 2) * (x * Real.log x - x + 1) = 0 < 27 = 3 * (x - 1) ^ 2`. -/
theorem exists_three_mul_sq_sub_one_gt_of_neg :
    ∃ x : ℝ, x < 0 ∧ 2 * (x + 2) * (x * Real.log x - x + 1) < 3 * (x - 1) ^ 2 :=
  ⟨-2, by norm_num, by norm_num⟩

end Witnesses

end Papers.arxiv_2301_13006
end
