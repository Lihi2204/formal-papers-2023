module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. M. Schütz, "Mesoscale mode coupling
   theory for the weakly asymmetric simple exclusion process", arXiv:2306.14825 (v1),
   https://arxiv.org/abs/2306.14825v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14825.MCTIntegralEquations
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Positivity of Limiting MCT Functions and Supercritical Integral Equation

This module formalizes strict positivity of $\tilde{s}^\ast$, $\tilde{m}^\ast$, and
$\check{m}^\ast$, together with the derivation of the supercritical integral equation
`\label{checkMCT}` from `\label{MCTint}` in the proof of Theorem 1 of Schütz (`arXiv:2306.14825v1`)
under standard Lean axioms:

- `sTildeStar_pos_of_nonneg`, `mTildeStar_pos_of_pos`, `mTildeStar_pos_of_pos_right`, and
  `mCheckStar_pos_of_pos`.
- `satisfiesCheckMCTInt_of_satisfiesMCTInt`: taking the rescaling limit $R \to \infty$ in
  $\tilde{s}^\ast(Rx, Ry) = [1 + Ry + R^2 x^2 \tilde{m}^\ast(Rx, Ry)]^{-1}$ yields
  $\check{s}^\ast(x, y) = [y + x^2 \check{m}^\ast(x, y)]^{-1}$ for $(x, y) \neq (0, 0)$ in
  $\mathbb{R}_{\ge 0}^2$.

## Main declarations

- `Papers.arxiv_2306_14825.sTildeStar_pos_of_nonneg`
- `Papers.arxiv_2306_14825.mTildeStar_pos_of_pos`
- `Papers.arxiv_2306_14825.mTildeStar_pos_of_pos_right`
- `Papers.arxiv_2306_14825.mCheckStar_pos_of_pos`
- `Papers.arxiv_2306_14825.satisfiesCheckMCTInt_of_satisfiesMCTInt`

## Source correspondence

Corresponds to `PSPDEX_Schuetz_arxiv.tex` (`arXiv:2306.14825v1`):
- Proof of `\label{Theo:1}` Case (C), `\label{checkMCT}` (lines 1661–1673):
  `satisfiesCheckMCTInt_of_satisfiesMCTInt`
-/

public section

noncomputable section

namespace Papers.arxiv_2306_14825

open MeasureTheory Real Filter
open scoped Topology

/-! ### Positivity and derivation of `\label{checkMCT}` -/

section SupercriticalMCTLimits

private lemma integrable_comp_abs_mul_super' {b : ℝ → ℝ} (hb : IntegrableOn b (Set.Ioi 0))
    {r : ℝ} (hr : 0 < r) :
    Integrable (fun q : ℝ ↦ b (|q| * r)) := by
  have h_Ioi : IntegrableOn (fun q : ℝ ↦ b (|q| * r)) (Set.Ioi 0) := by
    have hcomp := (integrableOn_Ioi_comp_mul_right_iff b 0 hr).mpr (by simpa using hb)
    refine hcomp.congr_fun (fun q hq ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos (Set.mem_Ioi.mp hq)]
  have h_Iic : IntegrableOn (fun q : ℝ ↦ b (|q| * r)) (Set.Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ ↦ -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, Set.neg_preimage, Set.neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi h_Ioi
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact h_Iic.union h_Ioi

private lemma integral_comp_abs_mul_super' (b : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ q : ℝ, b (|q| * r)) = (2 / r) * ∫ w in Set.Ioi (0 : ℝ), b w := by
  have h1 : (∫ q : ℝ, b (|q| * r)) = 2 * ∫ q in Set.Ioi (0 : ℝ), b (q * r) :=
    _root_.integral_comp_abs (f := fun x ↦ b (x * r))
  have h2 := MeasureTheory.integral_comp_mul_right_Ioi b (0 : ℝ) hr
  simp only [zero_mul, smul_eq_mul] at h2
  rw [h1, h2]
  ring

private lemma memInner_cont_meas_super' {z₁ z₂ x y : ℝ} {s : ℝ → ℝ → ℝ}
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hs_cont : Continuous (Function.uncurry s)) :
    Continuous (Function.uncurry fun τ q : ℝ ↦
      s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
        s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂))) := by
  have hc1 : Continuous (fun p : ℝ × ℝ ↦
      (p.2 * (x * p.1) ^ (1 / z₁), p.2 * (y * p.1) ^ (1 / z₂))) := by
    refine Continuous.prodMk ?_ ?_
    · exact continuous_snd.mul ((continuous_const.mul continuous_fst).rpow_const
        (fun _ ↦ Or.inr (one_div_pos.mpr hz₁).le))
    · exact continuous_snd.mul ((continuous_const.mul continuous_fst).rpow_const
        (fun _ ↦ Or.inr (one_div_pos.mpr hz₂).le))
  have hc2 : Continuous (fun p : ℝ × ℝ ↦
      ((1 - p.2) * (x * p.1) ^ (1 / z₁), (1 - p.2) * (y * p.1) ^ (1 / z₂))) := by
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_const.sub continuous_snd).mul
        ((continuous_const.mul continuous_fst).rpow_const
          (fun _ ↦ Or.inr (one_div_pos.mpr hz₁).le))
    · exact (continuous_const.sub continuous_snd).mul
        ((continuous_const.mul continuous_fst).rpow_const
          (fun _ ↦ Or.inr (one_div_pos.mpr hz₂).le))
  exact (hs_cont.comp hc1).mul (hs_cont.comp hc2)

private lemma integrableOn_exp_neg_mul_rpow_div_super' {x z : ℝ} (hx : 0 < x) (hz : 1 < z) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ) / (x * τ) ^ (1 / z)) (Set.Ioi 0) := by
  have hs : -1 < -(1 / z) := by
    rw [neg_lt_neg_iff, div_lt_one (zero_lt_one.trans hz)]
    exact hz
  have hint := integrableOn_rpow_mul_exp_neg_mul_rpow hs one_pos one_pos
  have hint_c : IntegrableOn (fun τ : ℝ ↦ x ^ (-(1 / z)) * (τ ^ (-(1 / z)) *
      Real.exp (-1 * τ ^ (1 : ℝ)))) (Set.Ioi 0) := hint.const_mul (x ^ (-(1 / z)))
  refine IntegrableOn.congr_fun hint_c (fun τ hτ ↦ ?_) measurableSet_Ioi
  have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
  rw [Real.rpow_one, neg_one_mul, ← mul_assoc, ← Real.mul_rpow hx.le hτpos.le,
    Real.rpow_neg (mul_nonneg hx.le hτpos.le)]
  ring

/-- Positivity of $\tilde{s}^\ast(x, y)$ when $s \ge 0$ is continuous, bounded, and
$s(0, 0) = 1$. -/
theorem sTildeStar_pos_of_nonneg {z₁ z₂ x y M : ℝ} {s : ℝ → ℝ → ℝ}
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs_init : s 0 0 = 1) (hs_nn : ∀ u v, 0 ≤ s u v)
    (hs_cont : Continuous (Function.uncurry s)) (hM : ∀ u v, |s u v| ≤ M) :
    0 < sTildeStar z₁ z₂ s x y := by
  have hcont_tau : Continuous (fun τ : ℝ ↦
      Real.exp (-τ) * s ((x * τ) ^ (1 / z₁)) ((y * τ) ^ (1 / z₂))) := by
    refine (Real.continuous_exp.comp continuous_neg).mul (hs_cont.comp (Continuous.prodMk ?_ ?_))
    · exact (continuous_const.mul continuous_id).rpow_const
        (fun _ ↦ Or.inr (one_div_pos.mpr hz₁).le)
    · exact (continuous_const.mul continuous_id).rpow_const
        (fun _ ↦ Or.inr (one_div_pos.mpr hz₂).le)
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 0)
  have hint : IntegrableOn (fun τ : ℝ ↦
      Real.exp (-τ) * s ((x * τ) ^ (1 / z₁)) ((y * τ) ^ (1 / z₂))) (Set.Ioi 0) := by
    refine ((integrableOn_exp_neg_Ioi 0).const_mul M).mono
      hcont_tau.aestronglyMeasurable ?_
    filter_upwards with τ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hM_nn (Real.exp_pos _).le), mul_comm M _]
    exact mul_le_mul_of_nonneg_left (hM _ _) (Real.exp_pos _).le
  have hnear : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), 1 / 2 ≤ s p.1 p.2 := by
    have ht : Tendsto (Function.uncurry s) (𝓝 (0, 0)) (𝓝 1) := by
      simpa only [Function.uncurry_apply_pair, hs_init] using
        (hs_cont.continuousAt (x := (0, 0))).tendsto
    exact ht.eventually (Ici_mem_nhds (by norm_num))
  rcases Metric.mem_nhds_iff.mp hnear with ⟨δ, hδ_pos, hδ_mem⟩
  have hx_tend : Tendsto (fun τ : ℝ ↦ (x * τ) ^ (1 / z₁)) (𝓝[>] 0) (𝓝 0) := by
    have hm : Tendsto (fun τ : ℝ ↦ x * τ) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero x)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    exact hm.rpow_const_nhds_zero (one_div_pos.mpr hz₁)
  have hy_tend : Tendsto (fun τ : ℝ ↦ (y * τ) ^ (1 / z₂)) (𝓝[>] 0) (𝓝 0) := by
    have hm : Tendsto (fun τ : ℝ ↦ y * τ) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero y)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    exact hm.rpow_const_nhds_zero (one_div_pos.mpr hz₂)
  have hpair : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      |(x * τ) ^ (1 / z₁)| < δ ∧ |(y * τ) ^ (1 / z₂)| < δ := by
    have hmem : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
        dist ((x * τ) ^ (1 / z₁)) 0 < δ ∧ dist ((y * τ) ^ (1 / z₂)) 0 < δ :=
      (hx_tend.eventually (Metric.ball_mem_nhds 0 hδ_pos)).and
        (hy_tend.eventually (Metric.ball_mem_nhds 0 hδ_pos))
    simpa only [Real.dist_eq, sub_zero] using hmem
  have hmemIoi : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  rcases (hmemIoi.and hpair).exists with ⟨τ₀, hτ₀_mem, hτ₀_x, hτ₀_y⟩
  have hτ₀ : 0 < τ₀ := Set.mem_Ioi.mp hτ₀_mem
  have hnonneg : ∀ τ ∈ Set.Ioi (0 : ℝ),
      0 ≤ Real.exp (-τ) * s ((x * τ) ^ (1 / z₁)) ((y * τ) ^ (1 / z₂)) := fun τ _ ↦
    mul_nonneg (Real.exp_pos _).le (hs_nn _ _)
  have hset_le : (∫ τ in Set.Ioc (0 : ℝ) τ₀,
        Real.exp (-τ) * s ((x * τ) ^ (1 / z₁)) ((y * τ) ^ (1 / z₂))) ≤
      sTildeStar z₁ z₂ s x y := by
    rw [sTildeStar_def]
    exact MeasureTheory.setIntegral_mono_set hint
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hnonneg))
      (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr Set.Ioc_subset_Ioi_self,
        measure_empty]))
  have hlow : (τ₀ * (Real.exp (-τ₀) * (1 / 2))) ≤
      ∫ τ in Set.Ioc (0 : ℝ) τ₀,
        Real.exp (-τ) * s ((x * τ) ^ (1 / z₁)) ((y * τ) ^ (1 / z₂)) := by
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ Real.exp (-τ₀) * (1 / 2)) (Set.Ioc 0 τ₀) :=
      MeasureTheory.integrableOn_const
        (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    have hmono := MeasureTheory.setIntegral_mono_on hconst_int
      (hint.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun τ hτ ↦ by
      have hτpos : 0 < τ := hτ.1
      have hτle : τ ≤ τ₀ := hτ.2
      have hxp : (x * τ) ^ (1 / z₁) ≤ (x * τ₀) ^ (1 / z₁) :=
        Real.rpow_le_rpow (mul_nonneg hx hτpos.le) (mul_le_mul_of_nonneg_left hτle hx)
          (one_div_pos.mpr hz₁).le
      have hyp : (y * τ) ^ (1 / z₂) ≤ (y * τ₀) ^ (1 / z₂) :=
        Real.rpow_le_rpow (mul_nonneg hy hτpos.le) (mul_le_mul_of_nonneg_left hτle hy)
          (one_div_pos.mpr hz₂).le
      have h1 : |(x * τ) ^ (1 / z₁)| < δ := by
        have hnn := Real.rpow_nonneg (mul_nonneg hx hτpos.le) (1 / z₁)
        rw [abs_of_nonneg hnn]
        rw [abs_of_nonneg (Real.rpow_nonneg (mul_nonneg hx hτ₀.le) (1 / z₁))] at hτ₀_x
        exact hxp.trans_lt hτ₀_x
      have h2 : |(y * τ) ^ (1 / z₂)| < δ := by
        have hnn := Real.rpow_nonneg (mul_nonneg hy hτpos.le) (1 / z₂)
        rw [abs_of_nonneg hnn]
        rw [abs_of_nonneg (Real.rpow_nonneg (mul_nonneg hy hτ₀.le) (1 / z₂))] at hτ₀_y
        exact hyp.trans_lt hτ₀_y
      have hdist : dist ((x * τ) ^ (1 / z₁), (y * τ) ^ (1 / z₂)) (0, 0) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        simpa [Real.dist_eq] using ⟨by simpa only [one_div] using h1,
          by simpa only [one_div] using h2⟩
      have hs_ge : 1 / 2 ≤ s ((x * τ) ^ (1 / z₁)) ((y * τ) ^ (1 / z₂)) := hδ_mem hdist
      exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hτle)) hs_ge (by norm_num)
        (Real.exp_pos _).le
    have hc_val : (∫ _ in Set.Ioc (0 : ℝ) τ₀, Real.exp (-τ₀) * (1 / 2)) =
        τ₀ * (Real.exp (-τ₀) * (1 / 2)) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hτ₀.le,
        sub_zero]
    exact hc_val ▸ hmono
  have hpos : 0 < τ₀ * (Real.exp (-τ₀) * (1 / 2)) := by positivity
  exact hpos.trans_le (hlow.trans hset_le)

private lemma m_inner_pos_core {z₁ z₂ x y : ℝ} {s : ℝ → ℝ → ℝ}
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs_init : s 0 0 = 1) (hs_nn : ∀ u v, 0 ≤ s u v)
    (hs_cont : Continuous (Function.uncurry s))
    (hq_int : ∀ τ ∈ Set.Ioi (0 : ℝ), Integrable (fun q : ℝ ↦
      s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
        s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂)))) :
    ∃ τ₀ > (0 : ℝ), ∀ τ ∈ Set.Ioc (0 : ℝ) τ₀,
      (1 / 4 : ℝ) ≤ ∫ q : ℝ,
        s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
          s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂)) := by
  have hnear : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), 1 / 2 ≤ s p.1 p.2 := by
    have ht : Tendsto (Function.uncurry s) (𝓝 (0, 0)) (𝓝 1) := by
      simpa only [Function.uncurry_apply_pair, hs_init] using
        (hs_cont.continuousAt (x := (0, 0))).tendsto
    exact ht.eventually (Ici_mem_nhds (by norm_num))
  rcases Metric.mem_nhds_iff.mp hnear with ⟨δ, hδ_pos, hδ_mem⟩
  have hx_tend : Tendsto (fun τ : ℝ ↦ (x * τ) ^ (1 / z₁)) (𝓝[>] 0) (𝓝 0) := by
    have hm : Tendsto (fun τ : ℝ ↦ x * τ) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero x)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    exact hm.rpow_const_nhds_zero (one_div_pos.mpr hz₁)
  have hy_tend : Tendsto (fun τ : ℝ ↦ (y * τ) ^ (1 / z₂)) (𝓝[>] 0) (𝓝 0) := by
    have hm : Tendsto (fun τ : ℝ ↦ y * τ) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero y)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    exact hm.rpow_const_nhds_zero (one_div_pos.mpr hz₂)
  have hpair : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      |(x * τ) ^ (1 / z₁)| < δ ∧ |(y * τ) ^ (1 / z₂)| < δ := by
    have hmem : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
        dist ((x * τ) ^ (1 / z₁)) 0 < δ ∧ dist ((y * τ) ^ (1 / z₂)) 0 < δ :=
      (hx_tend.eventually (Metric.ball_mem_nhds 0 hδ_pos)).and
        (hy_tend.eventually (Metric.ball_mem_nhds 0 hδ_pos))
    simpa only [Real.dist_eq, sub_zero] using hmem
  have hmemIoi : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  rcases (hmemIoi.and hpair).exists with ⟨τ₀, hτ₀_mem, hτ₀_x, hτ₀_y⟩
  have hτ₀ : 0 < τ₀ := Set.mem_Ioi.mp hτ₀_mem
  refine ⟨τ₀, hτ₀, fun τ hτ ↦ ?_⟩
  have hτpos : 0 < τ := hτ.1
  have hτle : τ ≤ τ₀ := hτ.2
  have hxr_lt : (x * τ) ^ (1 / z₁) < δ := by
    rw [abs_of_nonneg (Real.rpow_nonneg (mul_nonneg hx hτ₀.le) (1 / z₁))] at hτ₀_x
    exact (Real.rpow_le_rpow (mul_nonneg hx hτpos.le) (mul_le_mul_of_nonneg_left hτle hx)
      (one_div_pos.mpr hz₁).le).trans_lt hτ₀_x
  have hyr_lt : (y * τ) ^ (1 / z₂) < δ := by
    rw [abs_of_nonneg (Real.rpow_nonneg (mul_nonneg hy hτ₀.le) (1 / z₂))] at hτ₀_y
    exact (Real.rpow_le_rpow (mul_nonneg hy hτpos.le) (mul_le_mul_of_nonneg_left hτle hy)
      (one_div_pos.mpr hz₂).le).trans_lt hτ₀_y
  have hi := hq_int τ hτpos
  have hset : (∫ q in Set.Ioc (0 : ℝ) 1,
        s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
          s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂))) ≤
      ∫ q : ℝ,
        s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
          s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂)) :=
    MeasureTheory.setIntegral_le_integral hi
      (Eventually.of_forall fun q ↦ mul_nonneg (hs_nn _ _) (hs_nn _ _))
  have hlow : (1 / 4 : ℝ) ≤ ∫ q in Set.Ioc (0 : ℝ) 1,
      s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
        s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂)) := by
    have hc_int : IntegrableOn (fun _ : ℝ ↦ (1 / 4 : ℝ)) (Set.Ioc 0 1) :=
      MeasureTheory.integrableOn_const
        (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    have hmono := MeasureTheory.setIntegral_mono_on hc_int hi.integrableOn measurableSet_Ioc
      fun q hq ↦ by
      have hq0 : 0 ≤ q := hq.1.le
      have hq1 : q ≤ 1 := hq.2
      have h1q0 : 0 ≤ 1 - q := sub_nonneg.mpr hq1
      have h1q1 : 1 - q ≤ 1 := by linarith
      have hx_nn := Real.rpow_nonneg (mul_nonneg hx hτpos.le) (1 / z₁)
      have hy_nn := Real.rpow_nonneg (mul_nonneg hy hτpos.le) (1 / z₂)
      have hd1 : dist (q * (x * τ) ^ (1 / z₁), q * (y * τ) ^ (1 / z₂)) (0, 0) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        simp only [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hq0, abs_of_nonneg hx_nn,
          abs_of_nonneg hy_nn]
        exact ⟨(mul_le_of_le_one_left hx_nn hq1).trans_lt hxr_lt,
          (mul_le_of_le_one_left hy_nn hq1).trans_lt hyr_lt⟩
      have hd2 :
          dist ((1 - q) * (x * τ) ^ (1 / z₁), (1 - q) * (y * τ) ^ (1 / z₂)) (0, 0) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        simp only [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg h1q0, abs_of_nonneg hx_nn,
          abs_of_nonneg hy_nn]
        exact ⟨(mul_le_of_le_one_left hx_nn h1q1).trans_lt hxr_lt,
          (mul_le_of_le_one_left hy_nn h1q1).trans_lt hyr_lt⟩
      have hs1 : (1 / 2 : ℝ) ≤ s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) :=
        hδ_mem hd1
      have hs2 : (1 / 2 : ℝ) ≤ s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂)) :=
        hδ_mem hd2
      nlinarith
    have hc_val : (∫ _ in Set.Ioc (0 : ℝ) 1, (1 / 4 : ℝ)) = 1 / 4 := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le zero_le_one,
        sub_zero, one_mul]
    exact hc_val ▸ hmono
  exact hlow.trans hset

/-- Positivity of $\tilde{m}^\ast(x, y)$ when $1 < z_1$, $x > 0$, $y \ge 0$, $s \ge 0$ is
continuous, bounded, $s(0, 0) = 1$, and $|s(u, v)| \le b_1(|u|)$ with $b_1 \in L^1(0, \infty)$. -/
theorem mTildeStar_pos_of_pos {z₁ z₂ x y M : ℝ} {s : ℝ → ℝ → ℝ} {b₁ : ℝ → ℝ}
    (hz₁ : 1 < z₁) (hz₂ : 0 < z₂) (hx : 0 < x) (hy : 0 ≤ y)
    (hs_init : s 0 0 = 1) (hs_nn : ∀ u v, 0 ≤ s u v)
    (hs_cont : Continuous (Function.uncurry s))
    (hM : ∀ u v, |s u v| ≤ M) (hb₁_bound : ∀ u v, |s u v| ≤ b₁ |u|)
    (hb₁_int : IntegrableOn b₁ (Set.Ioi 0)) :
    0 < mTildeStar z₁ z₂ s x y := by
  have hz₁_pos : 0 < z₁ := zero_lt_one.trans hz₁
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 0)
  have hb₁_nn : ∀ u ≥ 0, 0 ≤ b₁ u := fun u hu ↦ by
    have h := le_trans (abs_nonneg (s u 0)) (hb₁_bound u 0)
    rwa [abs_of_nonneg hu] at h
  have hb₁_int_nn : 0 ≤ ∫ w in Set.Ioi (0 : ℝ), b₁ w :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun w hw ↦ hb₁_nn w (Set.mem_Ioi.mp hw).le
  have hq_int : ∀ τ ∈ Set.Ioi (0 : ℝ), Integrable (fun q : ℝ ↦
      s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
        s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂))) := by
    intro τ hτ
    have hr : 0 < (x * τ) ^ (1 / z₁) := Real.rpow_pos_of_pos (mul_pos hx (Set.mem_Ioi.mp hτ)) _
    have hbd_q : Integrable (fun q : ℝ ↦ M * b₁ (|q| * (x * τ) ^ (1 / z₁))) :=
      (integrable_comp_abs_mul_super' hb₁_int hr).const_mul M
    have hmeas : AEStronglyMeasurable (fun q : ℝ ↦
        s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
          s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂))) volume :=
      ((memInner_cont_meas_super' (x := x) (y := y) hz₁_pos hz₂ hs_cont).comp
        (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable
    refine hbd_q.mono hmeas (Eventually.of_forall fun q ↦ ?_)
    have h1 := hb₁_bound (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂))
    rw [abs_mul, abs_of_pos hr] at h1
    have hnn : 0 ≤ M * b₁ (|q| * (x * τ) ^ (1 / z₁)) :=
      mul_nonneg hM_nn (hb₁_nn _ (mul_nonneg (abs_nonneg q) hr.le))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn, abs_mul, mul_comm M _]
    exact mul_le_mul h1 (hM _ _) (abs_nonneg _) (hb₁_nn _ (mul_nonneg (abs_nonneg q) hr.le))
  have houter_int : IntegrableOn (fun τ : ℝ ↦
      Real.exp (-τ) * ∫ q : ℝ,
        s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
          s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂))) (Set.Ioi 0) := by
    have hm_prod : AEStronglyMeasurable (Function.uncurry fun τ q : ℝ ↦
        s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
          s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂)))
        ((volume.restrict (Set.Ioi 0)).prod volume) :=
      (memInner_cont_meas_super' (x := x) (y := y) hz₁_pos hz₂ hs_cont).aestronglyMeasurable
    have hmeas := (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul
      hm_prod.integral_prod_right'
    have hdom := (integrableOn_exp_neg_mul_rpow_div_super' hx hz₁).const_mul
      (2 * M * ∫ w in Set.Ioi (0 : ℝ), b₁ w)
    refine hdom.mono hmeas ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun τ hτ ↦ ?_))
    set r := (x * τ) ^ (1 / z₁)
    set r₂ := (y * τ) ^ (1 / z₂)
    have hr : 0 < r := Real.rpow_pos_of_pos (mul_pos hx (Set.mem_Ioi.mp hτ)) _
    have hbd_q : Integrable (fun q : ℝ ↦ M * b₁ (|q| * r)) :=
      (integrable_comp_abs_mul_super' hb₁_int hr).const_mul M
    have hq_pt : ∀ q : ℝ, ‖s (q * r) (q * r₂) * s ((1 - q) * r) ((1 - q) * r₂)‖ ≤
        M * b₁ (|q| * r) := by
      intro q
      have h1 := hb₁_bound (q * r) (q * r₂)
      rw [abs_mul, abs_of_pos hr] at h1
      rw [Real.norm_eq_abs, abs_mul, mul_comm M _]
      exact mul_le_mul h1 (hM _ _) (abs_nonneg _) (hb₁_nn _ (mul_nonneg (abs_nonneg q) hr.le))
    have hq_norm := MeasureTheory.norm_integral_le_of_norm_le hbd_q (Eventually.of_forall hq_pt)
    rw [Real.norm_eq_abs, MeasureTheory.integral_const_mul,
      integral_comp_abs_mul_super' b₁ hr] at hq_norm
    have hdom_nn : 0 ≤ (2 * M * ∫ w in Set.Ioi (0 : ℝ), b₁ w) *
        (Real.exp (-τ) / r) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hdom_nn, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-τ) * |∫ q : ℝ, s (q * r) (q * r₂) * s ((1 - q) * r) ((1 - q) * r₂)|
        ≤ Real.exp (-τ) * (M * ((2 / r) * ∫ w in Set.Ioi (0 : ℝ), b₁ w)) :=
          mul_le_mul_of_nonneg_left hq_norm (Real.exp_pos _).le
      _ = (2 * M * ∫ w in Set.Ioi (0 : ℝ), b₁ w) * (Real.exp (-τ) / r) := by
          ring
  rcases m_inner_pos_core hz₁_pos hz₂ hx.le hy hs_init hs_nn hs_cont hq_int
    with ⟨τ₀, hτ₀, hinner⟩
  have houter_nn : ∀ τ ∈ Set.Ioi (0 : ℝ),
      0 ≤ Real.exp (-τ) * ∫ q : ℝ,
        s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
          s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂)) := fun τ _ ↦
    mul_nonneg (Real.exp_pos _).le
      (MeasureTheory.integral_nonneg fun _ ↦ mul_nonneg (hs_nn _ _) (hs_nn _ _))
  have hset : (∫ τ in Set.Ioc (0 : ℝ) τ₀,
        Real.exp (-τ) * ∫ q : ℝ,
          s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
            s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂))) ≤
      ∫ τ in Set.Ioi (0 : ℝ),
        Real.exp (-τ) * ∫ q : ℝ,
          s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
            s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂)) :=
    MeasureTheory.setIntegral_mono_set houter_int
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall houter_nn))
      (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr Set.Ioc_subset_Ioi_self,
        measure_empty]))
  have hlow : τ₀ * (Real.exp (-τ₀) * (1 / 4)) ≤
      ∫ τ in Set.Ioc (0 : ℝ) τ₀,
        Real.exp (-τ) * ∫ q : ℝ,
          s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
            s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂)) := by
    have hmono := MeasureTheory.setIntegral_mono_on
      (MeasureTheory.integrableOn_const
        (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) :
          IntegrableOn (fun _ : ℝ ↦ Real.exp (-τ₀) * (1 / 4)) (Set.Ioc 0 τ₀))
      (houter_int.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun τ hτ ↦
      mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hτ.2)) (hinner τ hτ) (by norm_num)
        (Real.exp_pos _).le
    have hc_val : (∫ _ in Set.Ioc (0 : ℝ) τ₀, Real.exp (-τ₀) * (1 / 4)) =
        τ₀ * (Real.exp (-τ₀) * (1 / 4)) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hτ₀.le,
        sub_zero]
    exact hc_val ▸ hmono
  rw [mTildeStar_def]
  have hpos : 0 < (1 / (2 * Real.pi)) * (τ₀ * (Real.exp (-τ₀) * (1 / 4))) := by positivity
  exact hpos.trans_le (mul_le_mul_of_nonneg_left (hlow.trans hset) (by positivity))

/-- Positivity of $\tilde{m}^\ast(0, y)$ when $1 < z_2$, $y > 0$, $s \ge 0$ is continuous, bounded,
$s(0, 0) = 1$, and $|s(u, v)| \le b_2(|v|)$ with $b_2 \in L^1(0, \infty)$. -/
theorem mTildeStar_pos_of_pos_right {z₁ z₂ y M : ℝ} {s : ℝ → ℝ → ℝ} {b₂ : ℝ → ℝ}
    (hz₁ : 0 < z₁) (hz₂ : 1 < z₂) (hy : 0 < y)
    (hs_init : s 0 0 = 1) (hs_nn : ∀ u v, 0 ≤ s u v)
    (hs_cont : Continuous (Function.uncurry s))
    (hM : ∀ u v, |s u v| ≤ M) (hb₂_bound : ∀ u v, |s u v| ≤ b₂ |v|)
    (hb₂_int : IntegrableOn b₂ (Set.Ioi 0)) :
    0 < mTildeStar z₁ z₂ s 0 y := by
  let s' : ℝ → ℝ → ℝ := fun v u ↦ s u v
  have hpos := mTildeStar_pos_of_pos (z₁ := z₂) (z₂ := z₁) (x := y) (y := 0) (s := s')
    hz₂ hz₁ hy le_rfl hs_init (fun a b ↦ hs_nn b a) (hs_cont.comp continuous_swap)
    (fun a b ↦ hM b a) (fun a b ↦ hb₂_bound b a) hb₂_int
  refine hpos.trans_le (le_of_eq ?_)
  simp only [mTildeStar_def, s']

/-- Positivity of $\check{m}^\ast(x, y)$ when $x > 0$, $y \ge 0$, $s \ge 0$ is continuous,
$s(0, 0) = 1$, and $s$ satisfies Proposition 2's $b_1$-decay hypotheses. -/
theorem mCheckStar_pos_of_pos {z₁ z₂ x y : ℝ} {s : ℝ → ℝ → ℝ} {b₁ : ℝ → ℝ}
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hx : 0 < x) (hy : 0 ≤ y)
    (hs_init : s 0 0 = 1) (hs_nn : ∀ u v, 0 ≤ s u v)
    (hs_cont : Continuous (Function.uncurry s))
    (hb₁_bound : ∀ u v, |s u v| ≤ b₁ |u|)
    (hb₁_int : IntegrableOn b₁ (Set.Ioi 0))
    (hb₁_anti : AntitoneOn b₁ (Set.Ici 0))
    (hb₁_tau_int :
      IntegrableOn (fun τ ↦ b₁ ((x * τ) ^ (1 / z₁) / 2) / (x * τ) ^ (1 / z₁)) (Set.Ioi 0)) :
    0 < mCheckStar z₁ z₂ s x y := by
  have hb₁_nn : ∀ u ≥ 0, 0 ≤ b₁ u := fun u hu ↦ by
    have h := le_trans (abs_nonneg (s u 0)) (hb₁_bound u 0)
    rwa [abs_of_nonneg hu] at h
  have hb₁_int_nn : 0 ≤ ∫ w in Set.Ioi (0 : ℝ), b₁ w :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun w hw ↦ hb₁_nn w (Set.mem_Ioi.mp hw).le
  have hq_int : ∀ τ ∈ Set.Ioi (0 : ℝ), Integrable (fun q : ℝ ↦
      s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
        s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂))) := fun τ hτ ↦
    (abs_memInner_le_left hz₁ hz₂ hx (Set.mem_Ioi.mp hτ) hs_cont hb₁_bound hb₁_int hb₁_anti).1
  have houter_int : IntegrableOn (fun τ : ℝ ↦ ∫ q : ℝ,
      s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
        s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂))) (Set.Ioi 0) := by
    have hm_prod : AEStronglyMeasurable (Function.uncurry fun τ q : ℝ ↦
        s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
          s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂)))
        ((volume.restrict (Set.Ioi 0)).prod volume) :=
      (memInner_cont_meas_super' hz₁ hz₂ hs_cont).aestronglyMeasurable
    have hdom := hb₁_tau_int.const_mul (4 * ∫ w in Set.Ioi (0 : ℝ), b₁ w)
    refine hdom.mono hm_prod.integral_prod_right'
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ hτ ↦ ?_))
    have hbd := (abs_memInner_le_left (y := y) hz₁ hz₂ hx (Set.mem_Ioi.mp hτ)
      hs_cont hb₁_bound hb₁_int hb₁_anti).2
    have hr : 0 < (x * τ) ^ (1 / z₁) := Real.rpow_pos_of_pos (mul_pos hx (Set.mem_Ioi.mp hτ)) _
    have hdom_nn : 0 ≤ (4 * ∫ w in Set.Ioi (0 : ℝ), b₁ w) *
        (b₁ ((x * τ) ^ (1 / z₁) / 2) / (x * τ) ^ (1 / z₁)) :=
      mul_nonneg (mul_nonneg (by norm_num) hb₁_int_nn)
        (div_nonneg (hb₁_nn _ (div_nonneg hr.le two_pos.le)) hr.le)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hdom_nn]
    exact hbd
  rcases m_inner_pos_core hz₁ hz₂ hx.le hy hs_init hs_nn hs_cont hq_int with ⟨τ₀, hτ₀, hinner⟩
  have houter_nn : ∀ τ ∈ Set.Ioi (0 : ℝ),
      0 ≤ ∫ q : ℝ,
        s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
          s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂)) := fun τ _ ↦
    MeasureTheory.integral_nonneg fun _ ↦ mul_nonneg (hs_nn _ _) (hs_nn _ _)
  have hset : (∫ τ in Set.Ioc (0 : ℝ) τ₀,
        ∫ q : ℝ,
          s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
            s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂))) ≤
      ∫ τ in Set.Ioi (0 : ℝ),
        ∫ q : ℝ,
          s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
            s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂)) :=
    MeasureTheory.setIntegral_mono_set houter_int
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall houter_nn))
      (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr Set.Ioc_subset_Ioi_self,
        measure_empty]))
  have hlow : τ₀ * (1 / 4 : ℝ) ≤
      ∫ τ in Set.Ioc (0 : ℝ) τ₀,
        ∫ q : ℝ,
          s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
            s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂)) := by
    have hmono := MeasureTheory.setIntegral_mono_on
      (MeasureTheory.integrableOn_const
        (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) :
          IntegrableOn (fun _ : ℝ ↦ (1 / 4 : ℝ)) (Set.Ioc 0 τ₀))
      (houter_int.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun τ hτ ↦ hinner τ hτ
    have hc_val : (∫ _ in Set.Ioc (0 : ℝ) τ₀, (1 / 4 : ℝ)) = τ₀ * (1 / 4 : ℝ) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hτ₀.le,
        sub_zero]
    exact hc_val ▸ hmono
  rw [mCheckStar_def]
  have hpos : 0 < (1 / (2 * Real.pi)) * (τ₀ * (1 / 4 : ℝ)) := by positivity
  exact hpos.trans_le (mul_le_mul_of_nonneg_left (hlow.trans hset) (by positivity))

/-- Derivation of `\label{checkMCT}` (`SatisfiesCheckMCTInt`) from `\label{MCTint}`
(`SatisfiesMCTInt`) by the rescaling limit $R \to \infty$ (lines 1661–1673 of Schütz). -/
theorem satisfiesCheckMCTInt_of_satisfiesMCTInt {z₁ z₂ : ℝ} {s : ℝ → ℝ → ℝ}
    {b₁ b₂ : ℝ → ℝ}
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (hs_init : s 0 0 = 1) (hs_nn : ∀ u v, 0 ≤ s u v)
    (hs_cont : Continuous (Function.uncurry s))
    (hmct : SatisfiesMCTInt z₁ z₂ s)
    (hb₁_bound : ∀ u v, |s u v| ≤ b₁ |u|) (hb₂_bound : ∀ u v, |s u v| ≤ b₂ |v|)
    (hb₁_int : IntegrableOn b₁ (Set.Ioi 0))
    (hb₁_anti : AntitoneOn b₁ (Set.Ici 0))
    (hb₁_s_tau_int : ∀ x > 0, IntegrableOn (fun τ ↦ b₁ ((x * τ) ^ (1 / z₁))) (Set.Ioi 0))
    (hb₂_s_tau_int : ∀ y > 0, IntegrableOn (fun τ ↦ b₂ ((y * τ) ^ (1 / z₂))) (Set.Ioi 0))
    (hb₁_m_tau_int : ∀ x > 0,
      IntegrableOn (fun τ ↦ b₁ ((x * τ) ^ (1 / z₁) / 2) / (x * τ) ^ (1 / z₁)) (Set.Ioi 0)) :
    SatisfiesCheckMCTInt z₁ z₂ s := by
  have hb₁_nn : ∀ u ≥ 0, 0 ≤ b₁ u := fun u hu ↦ by
    have h := le_trans (abs_nonneg (s u 0)) (hb₁_bound u 0)
    rwa [abs_of_nonneg hu] at h
  have hb₂_nn : ∀ u ≥ 0, 0 ≤ b₂ u := fun u hu ↦ by
    have h := le_trans (abs_nonneg (s 0 u)) (hb₂_bound 0 u)
    rwa [abs_of_nonneg hu] at h
  have hb₁_int_nn : 0 ≤ ∫ w in Set.Ioi (0 : ℝ), b₁ w :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun w hw ↦ hb₁_nn w (Set.mem_Ioi.mp hw).le
  have hexp_lim : ∀ σ : ℝ, Tendsto (fun R : ℝ ↦ Real.exp (-(R⁻¹ * σ))) atTop (𝓝 1) := fun σ ↦ by
    have h0 : Tendsto (fun R : ℝ ↦ -(R⁻¹ * σ)) atTop (𝓝 0) := by
      simpa only [zero_mul, neg_zero] using (tendsto_inv_atTop_zero.mul_const σ).neg
    simpa only [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp h0
  have hs_rescale : ∀ (x y R : ℝ), 0 ≤ x → 0 ≤ y → 0 < R →
      R * sTildeStar z₁ z₂ s (R * x) (R * y) =
        ∫ σ in Set.Ioi (0 : ℝ),
          Real.exp (-(R⁻¹ * σ)) * s ((x * σ) ^ (1 / z₁)) ((y * σ) ^ (1 / z₂)) := by
    intro x y R _ _ hR
    rw [sTildeStar_def]
    have hsub := MeasureTheory.integral_comp_mul_left_Ioi (a := (0 : ℝ)) (b := R⁻¹)
      (fun τ ↦ Real.exp (-τ) * s ((R * x * τ) ^ (1 / z₁)) ((R * y * τ) ^ (1 / z₂)))
      (inv_pos.mpr hR)
    simp only [mul_zero, smul_eq_mul, inv_inv] at hsub
    rw [← hsub]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun σ _ ↦ ?_
    rw [show R * x * (R⁻¹ * σ) = x * σ by field_simp [hR.ne'],
      show R * y * (R⁻¹ * σ) = y * σ by field_simp [hR.ne']]
  rw [satisfiesMCTInt_def] at hmct
  rw [satisfiesCheckMCTInt_def]
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · have hy_pos : 0 < y :=
      lt_of_le_of_ne hy (fun h ↦ hxy.elim (fun h0 ↦ h0 rfl) (fun h1 ↦ h1 h.symm))
    have hs_lim : Tendsto (fun R : ℝ ↦ R * sTildeStar z₁ z₂ s (R * 0) (R * y))
        atTop (𝓝 (sCheckStar z₁ z₂ s 0 y)) := by
      rw [sCheckStar_def]
      refine Tendsto.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        exact (hs_rescale 0 y R le_rfl hy_pos.le hR).symm) ?_
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun σ ↦ b₂ ((y * σ) ^ (1 / z₂))) ?_ ?_ (hb₂_s_tau_int y hy_pos) ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R _
        have hcont : Continuous (fun σ : ℝ ↦ Real.exp (-(R⁻¹ * σ)) *
            s ((0 * σ) ^ (1 / z₁)) ((y * σ) ^ (1 / z₂))) := by
          refine (Real.continuous_exp.comp (by fun_prop)).mul
            (hs_cont.comp (Continuous.prodMk ?_ ?_))
          · exact (continuous_const.mul continuous_id).rpow_const
              (fun _ ↦ Or.inr (one_div_pos.mpr hz₁).le)
          · exact (continuous_const.mul continuous_id).rpow_const
              (fun _ ↦ Or.inr (one_div_pos.mpr hz₂).le)
        exact hcont.aestronglyMeasurable
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun σ hσ ↦ ?_)
        have hσpos : 0 < σ := Set.mem_Ioi.mp hσ
        have hnn : 0 ≤ (y * σ) ^ (1 / z₂) := Real.rpow_nonneg (mul_nonneg hy_pos.le hσpos.le) _
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-(R⁻¹ * σ)) * |s _ ((y * σ) ^ (1 / z₂))|
            ≤ 1 * |s _ ((y * σ) ^ (1 / z₂))| :=
              mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr
                (neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr hR.le) hσpos.le))) (abs_nonneg _)
          _ ≤ b₂ |(y * σ) ^ (1 / z₂)| := by rw [one_mul]; exact hb₂_bound _ _
          _ = b₂ ((y * σ) ^ (1 / z₂)) := by rw [abs_of_nonneg hnn]
      · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun σ _ ↦ ?_)
        simpa only [one_mul] using (hexp_lim σ).mul tendsto_const_nhds
    have h_eq : ∀ᶠ R : ℝ in atTop, R * sTildeStar z₁ z₂ s (R * 0) (R * y) = (R⁻¹ + y)⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hm := (hmct (R * 0) (mul_nonneg hR.le le_rfl) (R * y) (mul_nonneg hR.le hy_pos.le)).2
      simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero] at hm ⊢
      rw [hm, show (1 + R * y) = R * (R⁻¹ + y) by field_simp [hR.ne'], mul_inv_rev]
      field_simp [hR.ne']
    have h_rhs : Tendsto (fun R : ℝ ↦ (R⁻¹ + y)⁻¹) atTop (𝓝 y⁻¹) := by
      have hadd : Tendsto (fun R : ℝ ↦ R⁻¹ + y) atTop (𝓝 y) := by
        simpa only [zero_add] using tendsto_inv_atTop_zero.add (tendsto_const_nhds (x := y))
      exact hadd.inv₀ hy_pos.ne'
    have h_res := tendsto_nhds_unique hs_lim (h_rhs.congr' (h_eq.mono fun _ h ↦ h.symm))
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero]
    exact ⟨hy_pos.ne', h_res⟩
  · have hs_lim : Tendsto (fun R : ℝ ↦ R * sTildeStar z₁ z₂ s (R * x) (R * y))
        atTop (𝓝 (sCheckStar z₁ z₂ s x y)) := by
      rw [sCheckStar_def]
      refine Tendsto.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        exact (hs_rescale x y R hx_pos.le hy hR).symm) ?_
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun σ ↦ b₁ ((x * σ) ^ (1 / z₁))) ?_ ?_ (hb₁_s_tau_int x hx_pos) ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R _
        have hcont : Continuous (fun σ : ℝ ↦ Real.exp (-(R⁻¹ * σ)) *
            s ((x * σ) ^ (1 / z₁)) ((y * σ) ^ (1 / z₂))) := by
          refine (Real.continuous_exp.comp (by fun_prop)).mul
            (hs_cont.comp (Continuous.prodMk ?_ ?_))
          · exact (continuous_const.mul continuous_id).rpow_const
              (fun _ ↦ Or.inr (one_div_pos.mpr hz₁).le)
          · exact (continuous_const.mul continuous_id).rpow_const
              (fun _ ↦ Or.inr (one_div_pos.mpr hz₂).le)
        exact hcont.aestronglyMeasurable
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun σ hσ ↦ ?_)
        have hσpos : 0 < σ := Set.mem_Ioi.mp hσ
        have hnn : 0 ≤ (x * σ) ^ (1 / z₁) := Real.rpow_nonneg (mul_nonneg hx_pos.le hσpos.le) _
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-(R⁻¹ * σ)) * |s ((x * σ) ^ (1 / z₁)) _|
            ≤ 1 * |s ((x * σ) ^ (1 / z₁)) _| :=
              mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr
                (neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr hR.le) hσpos.le))) (abs_nonneg _)
          _ ≤ b₁ |(x * σ) ^ (1 / z₁)| := by rw [one_mul]; exact hb₁_bound _ _
          _ = b₁ ((x * σ) ^ (1 / z₁)) := by rw [abs_of_nonneg hnn]
      · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun σ _ ↦ ?_)
        simpa only [one_mul] using (hexp_lim σ).mul tendsto_const_nhds
    have hm_rescale : ∀ R : ℝ, 0 < R →
        R * mTildeStar z₁ z₂ s (R * x) (R * y) =
          (1 / (2 * Real.pi)) * ∫ σ in Set.Ioi (0 : ℝ),
            Real.exp (-(R⁻¹ * σ)) *
              ∫ q : ℝ,
                s (q * (x * σ) ^ (1 / z₁)) (q * (y * σ) ^ (1 / z₂)) *
                  s ((1 - q) * (x * σ) ^ (1 / z₁)) ((1 - q) * (y * σ) ^ (1 / z₂)) := by
      intro R hR
      rw [mTildeStar_def]
      have hsub := MeasureTheory.integral_comp_mul_left_Ioi (a := (0 : ℝ)) (b := R⁻¹)
        (fun τ ↦ Real.exp (-τ) * ∫ q : ℝ,
          s (q * (R * x * τ) ^ (1 / z₁)) (q * (R * y * τ) ^ (1 / z₂)) *
            s ((1 - q) * (R * x * τ) ^ (1 / z₁)) ((1 - q) * (R * y * τ) ^ (1 / z₂)))
        (inv_pos.mpr hR)
      simp only [mul_zero, smul_eq_mul, inv_inv] at hsub
      rw [← mul_assoc, mul_comm R (1 / (2 * Real.pi)), mul_assoc (1 / (2 * Real.pi)) R _, ← hsub]
      congr 1
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun σ _ ↦ ?_
      rw [show R * x * (R⁻¹ * σ) = x * σ by field_simp [hR.ne'],
        show R * y * (R⁻¹ * σ) = y * σ by field_simp [hR.ne']]
    have hm_lim : Tendsto (fun R : ℝ ↦ R * mTildeStar z₁ z₂ s (R * x) (R * y))
        atTop (𝓝 (mCheckStar z₁ z₂ s x y)) := by
      rw [mCheckStar_def]
      refine Tendsto.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        exact (hm_rescale R hR).symm) ?_
      refine tendsto_const_nhds.mul ?_
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun σ ↦ (4 * ∫ w in Set.Ioi (0 : ℝ), b₁ w) *
          (b₁ ((x * σ) ^ (1 / z₁) / 2) / (x * σ) ^ (1 / z₁)))
        ?_ ?_ ((hb₁_m_tau_int x hx_pos).const_mul _) ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R _
        have hm_prod : AEStronglyMeasurable (Function.uncurry fun τ q : ℝ ↦
            s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
              s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂)))
            ((volume.restrict (Set.Ioi 0)).prod volume) :=
          (memInner_cont_meas_super' hz₁ hz₂ hs_cont).aestronglyMeasurable
        exact (Real.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul
          hm_prod.integral_prod_right'
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun σ hσ ↦ ?_)
        have hσpos : 0 < σ := Set.mem_Ioi.mp hσ
        have hexp_le : Real.exp (-(R⁻¹ * σ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr hR.le) hσpos.le))
        have hbd := (abs_memInner_le_left (y := y) hz₁ hz₂ hx_pos hσpos
          hs_cont hb₁_bound hb₁_int hb₁_anti).2
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-(R⁻¹ * σ)) * |∫ q : ℝ, _|
            ≤ 1 * |∫ q : ℝ, _| := mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
          _ ≤ (4 * ∫ w in Set.Ioi (0 : ℝ), b₁ w) *
                (b₁ ((x * σ) ^ (1 / z₁) / 2) / (x * σ) ^ (1 / z₁)) := by
              rw [one_mul]; exact hbd
      · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun σ _ ↦ ?_)
        simpa only [one_mul] using (hexp_lim σ).mul tendsto_const_nhds
    have h_eq : ∀ᶠ R : ℝ in atTop,
        R * sTildeStar z₁ z₂ s (R * x) (R * y) =
          (R⁻¹ + y + x ^ 2 * (R * mTildeStar z₁ z₂ s (R * x) (R * y)))⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hm := (hmct (R * x) (mul_nonneg hR.le hx_pos.le) (R * y) (mul_nonneg hR.le hy)).2
      rw [hm]
      have hfac : 1 + R * y + (R * x) ^ 2 * mTildeStar z₁ z₂ s (R * x) (R * y) =
          R * (R⁻¹ + y + x ^ 2 * (R * mTildeStar z₁ z₂ s (R * x) (R * y))) := by
        field_simp [hR.ne']
      rw [hfac, mul_inv_rev]
      field_simp [hR.ne']
    have hm_pos : 0 < mCheckStar z₁ z₂ s x y :=
      mCheckStar_pos_of_pos hz₁ hz₂ hx_pos hy hs_init hs_nn hs_cont hb₁_bound hb₁_int hb₁_anti
        (hb₁_m_tau_int x hx_pos)
    have hdenom_pos : 0 < y + x ^ 2 * mCheckStar z₁ z₂ s x y := by positivity
    have h_rhs : Tendsto
        (fun R : ℝ ↦ (R⁻¹ + y + x ^ 2 * (R * mTildeStar z₁ z₂ s (R * x) (R * y)))⁻¹)
        atTop (𝓝 (y + x ^ 2 * mCheckStar z₁ z₂ s x y)⁻¹) := by
      have hden_lim : Tendsto
          (fun R : ℝ ↦ R⁻¹ + y + x ^ 2 * (R * mTildeStar z₁ z₂ s (R * x) (R * y)))
          atTop (𝓝 (0 + y + x ^ 2 * mCheckStar z₁ z₂ s x y)) :=
        (tendsto_inv_atTop_zero.add tendsto_const_nhds).add (tendsto_const_nhds.mul hm_lim)
      rw [zero_add] at hden_lim
      exact hden_lim.inv₀ hdenom_pos.ne'
    have h_res := tendsto_nhds_unique hs_lim (h_rhs.congr' (h_eq.mono fun _ h ↦ h.symm))
    exact ⟨hdenom_pos.ne', h_res⟩

end SupercriticalMCTLimits

end Papers.arxiv_2306_14825

end

end
