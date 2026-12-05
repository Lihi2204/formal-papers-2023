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

public import Papers.arxiv_2306_14825.MainTheorem
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Theorem 1 Remarks 1–2 and Boundary Regularity of Limiting MCT Kernels

This module formalizes Remarks 1 and 2 in Section 4.2 of Schütz (`arXiv:2306.14825v1`) together
with strict positivity of $\tilde{m}_0$ and right/left coordinate-axis continuity of
$\tilde{s}^\ast$ and $\tilde{m}^\ast$ needed for boundary extension and regime uniqueness under
standard Lean axioms:

- **Positivity and boundary continuity**: `mTildeZero_pos_of_pos`, `mTildeZero_pos_of_pos_right`,
  `tendsto_sTildeStar_zero_right`, `tendsto_sTildeStar_zero_left`, and
  `tendsto_mTildeStar_zero_right`.
- **Remark 1** (`mctInt_pos_of_genMesosol_sbe`, `mctInt_of_genMesosol_sbe`): at the SBE crossover
  $(\kappa, \chi) = (1/2, 2)$ with parameters $(3/2, 2, \sqrt{2}|g|, D, 2, 2)$, the generalized
  mesoscopic solution condition `\label{dMCTLFT4Ac}` implies the full MCT integral equation
  `\label{MCTint}` (`SatisfiesMCTInt (3 / 2) 2 s`).
- **Remark 2** (`remark_2_extract_params`): reading off `\label{l1l2theo1}` and `\label{z1z2theo1}`
  from `\label{u1u2theo1}`.

## Main declarations

- `Papers.arxiv_2306_14825.mTildeZero_pos_of_pos`,
  `Papers.arxiv_2306_14825.mTildeZero_pos_of_pos_right`
- `Papers.arxiv_2306_14825.tendsto_sTildeStar_zero_right`,
  `Papers.arxiv_2306_14825.tendsto_sTildeStar_zero_left`,
  `Papers.arxiv_2306_14825.tendsto_mTildeStar_zero_right`
- `Papers.arxiv_2306_14825.mctInt_pos_of_genMesosol_sbe`,
  `Papers.arxiv_2306_14825.mctInt_of_genMesosol_sbe`
- `Papers.arxiv_2306_14825.remark_2_extract_params`

## Source correspondence

Corresponds to `PSPDEX_Schuetz_arxiv.tex` (`arXiv:2306.14825v1`):
- Remark 1 (lines 1704–1708): `mctInt_pos_of_genMesosol_sbe`, `mctInt_of_genMesosol_sbe`.
- Remark 2 `\label{l1l2theo1}`, `\label{z1z2theo1}` (lines 1710–1722):
  `remark_2_extract_params`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_14825

open MeasureTheory Real Filter
open scoped Topology

/-! ### Positivity of $\tilde{m}_0$ and boundary limits of $\tilde{s}^\ast, \tilde{m}^\ast$ -/

section LimitingKernelProperties

private lemma tendsto_rpow_nhdsWithin_zero_rem {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ ε ^ c) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).rpow_const_nhds_zero hc

private lemma bracket_tendsto_eq_inv_rem {f : ℝ → ℝ} {L S : ℝ}
    (hf : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L))
    (hne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε ≠ 0)
    (hinv : Tendsto (fun ε ↦ (f ε)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 S)) :
    L ≠ 0 ∧ S = L⁻¹ := by
  have hprod : Tendsto (fun ε ↦ f ε * (f ε)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 (L * S)) := hf.mul hinv
  have h1 : Tendsto (fun ε ↦ f ε * (f ε)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    tendsto_const_nhds.congr' (hne.mono fun _ h ↦ (mul_inv_cancel₀ h).symm)
  have hLS : L * S = 1 := tendsto_nhds_unique hprod h1
  exact ⟨left_ne_zero_of_mul_eq_one hLS, eq_inv_of_mul_eq_one_right hLS⟩

private lemma genMesosol_bracket_eq_inv_rem {D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ p ω L : ℝ}
    {s : ℝ → ℝ → ℝ}
    (hsol : IsGenMesosolFLT D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω)
    (hbr : Tendsto (dMCTLFT4Bracket D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    L ≠ 0 ∧
      sTildeDiamond χ χ₁ χ₂ z₁ z₂ s (scalVarTildeU l₁ z₁ p ω) (scalVarTildeU l₂ z₂ p ω) =
        L⁻¹ := by
  rw [isGenMesosolFLT_def] at hsol
  exact bracket_tendsto_eq_inv_rem hbr hsol.1 hsol.2

private lemma integrable_comp_abs_mul_rep' {b : ℝ → ℝ} (hb : IntegrableOn b (Set.Ioi 0))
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

private lemma integral_comp_abs_mul_rep' (b : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ q : ℝ, b (|q| * r)) = (2 / r) * ∫ w in Set.Ioi (0 : ℝ), b w := by
  have h1 : (∫ q : ℝ, b (|q| * r)) = 2 * ∫ q in Set.Ioi (0 : ℝ), b (q * r) :=
    _root_.integral_comp_abs (f := fun x ↦ b (x * r))
  have h2 := MeasureTheory.integral_comp_mul_right_Ioi b (0 : ℝ) hr
  simp only [zero_mul, smul_eq_mul] at h2
  rw [h1, h2]
  ring

private lemma integrableOn_exp_neg_mul_rpow_div_rep' {x z : ℝ} (hx : 0 < x) (hz : 1 < z) :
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

private lemma mZero_cont_meas {z₁ z₂ x y : ℝ} {s : ℝ → ℝ → ℝ}
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hs_cont : Continuous (Function.uncurry s)) :
    Continuous (Function.uncurry fun τ q : ℝ ↦
      s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
        s (-q * (x * τ) ^ (1 / z₁)) (-q * (y * τ) ^ (1 / z₂))) := by
  have hc1 : Continuous (fun p : ℝ × ℝ ↦
      (p.2 * (x * p.1) ^ (1 / z₁), p.2 * (y * p.1) ^ (1 / z₂))) := by
    refine Continuous.prodMk ?_ ?_
    · exact continuous_snd.mul ((continuous_const.mul continuous_fst).rpow_const
        (fun _ ↦ Or.inr (one_div_pos.mpr hz₁).le))
    · exact continuous_snd.mul ((continuous_const.mul continuous_fst).rpow_const
        (fun _ ↦ Or.inr (one_div_pos.mpr hz₂).le))
  have hc2 : Continuous (fun p : ℝ × ℝ ↦
      (-p.2 * (x * p.1) ^ (1 / z₁), -p.2 * (y * p.1) ^ (1 / z₂))) := by
    refine Continuous.prodMk ?_ ?_
    · exact continuous_snd.neg.mul ((continuous_const.mul continuous_fst).rpow_const
        (fun _ ↦ Or.inr (one_div_pos.mpr hz₁).le))
    · exact continuous_snd.neg.mul ((continuous_const.mul continuous_fst).rpow_const
        (fun _ ↦ Or.inr (one_div_pos.mpr hz₂).le))
  exact (hs_cont.comp hc1).mul (hs_cont.comp hc2)

/-- Strict positivity of the subcritical limiting memory integral $\tilde{m}_0(x, y)$ when
$1 < z_1$, $x > 0$, $y \ge 0$, and $s$ is continuous, bounded, nonnegative, normalized, and
$b_1$-integrable. -/
theorem mTildeZero_pos_of_pos {z₁ z₂ x y M : ℝ} {s : ℝ → ℝ → ℝ} {b₁ : ℝ → ℝ}
    (hz₁ : 1 < z₁) (hz₂ : 0 < z₂) (hx : 0 < x) (hy : 0 ≤ y)
    (hs_init : s 0 0 = 1) (hs_nn : ∀ u v, 0 ≤ s u v)
    (hs_cont : Continuous (Function.uncurry s))
    (hM : ∀ u v, |s u v| ≤ M) (hb₁_bound : ∀ u v, |s u v| ≤ b₁ |u|)
    (hb₁_int : IntegrableOn b₁ (Set.Ioi 0)) :
    0 < mTildeZero z₁ z₂ s x y := by
  have hz₁_pos : 0 < z₁ := zero_lt_one.trans hz₁
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 0)
  have hb₁_nn : ∀ u ≥ 0, 0 ≤ b₁ u := fun u hu ↦ by
    have h := le_trans (abs_nonneg (s u 0)) (hb₁_bound u 0)
    rwa [abs_of_nonneg hu] at h
  have hb₁_int_nn : 0 ≤ ∫ w in Set.Ioi (0 : ℝ), b₁ w :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun w hw ↦ hb₁_nn w (Set.mem_Ioi.mp hw).le
  have hq_int : ∀ τ ∈ Set.Ioi (0 : ℝ), Integrable (fun q : ℝ ↦
      s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
        s (-q * (x * τ) ^ (1 / z₁)) (-q * (y * τ) ^ (1 / z₂))) := by
    intro τ hτ
    have hr : 0 < (x * τ) ^ (1 / z₁) := Real.rpow_pos_of_pos (mul_pos hx (Set.mem_Ioi.mp hτ)) _
    have hbd_q : Integrable (fun q : ℝ ↦ M * b₁ (|q| * (x * τ) ^ (1 / z₁))) :=
      (integrable_comp_abs_mul_rep' hb₁_int hr).const_mul M
    have hmeas : AEStronglyMeasurable (fun q : ℝ ↦
        s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
          s (-q * (x * τ) ^ (1 / z₁)) (-q * (y * τ) ^ (1 / z₂))) volume :=
      ((mZero_cont_meas (x := x) (y := y) hz₁_pos hz₂ hs_cont).comp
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
          s (-q * (x * τ) ^ (1 / z₁)) (-q * (y * τ) ^ (1 / z₂))) (Set.Ioi 0) := by
    have hm_prod : AEStronglyMeasurable (Function.uncurry fun τ q : ℝ ↦
        s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
          s (-q * (x * τ) ^ (1 / z₁)) (-q * (y * τ) ^ (1 / z₂)))
        ((volume.restrict (Set.Ioi 0)).prod volume) :=
      (mZero_cont_meas (x := x) (y := y) hz₁_pos hz₂ hs_cont).aestronglyMeasurable
    have hmeas := (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul
      hm_prod.integral_prod_right'
    have hdom := (integrableOn_exp_neg_mul_rpow_div_rep' hx hz₁).const_mul
      (2 * M * ∫ w in Set.Ioi (0 : ℝ), b₁ w)
    refine hdom.mono hmeas ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun τ hτ ↦ ?_))
    set r := (x * τ) ^ (1 / z₁)
    set r₂ := (y * τ) ^ (1 / z₂)
    have hr : 0 < r := Real.rpow_pos_of_pos (mul_pos hx (Set.mem_Ioi.mp hτ)) _
    have hbd_q : Integrable (fun q : ℝ ↦ M * b₁ (|q| * r)) :=
      (integrable_comp_abs_mul_rep' hb₁_int hr).const_mul M
    have hq_pt : ∀ q : ℝ, ‖s (q * r) (q * r₂) * s (-q * r) (-q * r₂)‖ ≤
        M * b₁ (|q| * r) := by
      intro q
      have h1 := hb₁_bound (q * r) (q * r₂)
      rw [abs_mul, abs_of_pos hr] at h1
      rw [Real.norm_eq_abs, abs_mul, mul_comm M _]
      exact mul_le_mul h1 (hM _ _) (abs_nonneg _) (hb₁_nn _ (mul_nonneg (abs_nonneg q) hr.le))
    have hq_norm := MeasureTheory.norm_integral_le_of_norm_le hbd_q (Eventually.of_forall hq_pt)
    rw [Real.norm_eq_abs, MeasureTheory.integral_const_mul,
      integral_comp_abs_mul_rep' b₁ hr] at hq_norm
    have hdom_nn : 0 ≤ (2 * M * ∫ w in Set.Ioi (0 : ℝ), b₁ w) *
        (Real.exp (-τ) / r) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hdom_nn, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-τ) * |∫ q : ℝ, s (q * r) (q * r₂) * s (-q * r) (-q * r₂)|
        ≤ Real.exp (-τ) * (M * ((2 / r) * ∫ w in Set.Ioi (0 : ℝ), b₁ w)) :=
          mul_le_mul_of_nonneg_left hq_norm (Real.exp_pos _).le
      _ = (2 * M * ∫ w in Set.Ioi (0 : ℝ), b₁ w) * (Real.exp (-τ) / r) := by ring
  have hnear : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), 1 / 2 ≤ s p.1 p.2 := by
    have ht : Tendsto (Function.uncurry s) (𝓝 (0, 0)) (𝓝 1) := by
      simpa only [Function.uncurry_apply_pair, hs_init] using
        (hs_cont.continuousAt (x := (0, 0))).tendsto
    exact ht.eventually (Ici_mem_nhds (by norm_num))
  rcases Metric.mem_nhds_iff.mp hnear with ⟨δ, hδ_pos, hδ_mem⟩
  have hx_tend : Tendsto (fun τ : ℝ ↦ (x * τ) ^ (1 / z₁)) (𝓝[>] 0) (𝓝 0) :=
    (((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero x)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).rpow_const_nhds_zero (one_div_pos.mpr hz₁_pos)
  have hy_tend : Tendsto (fun τ : ℝ ↦ (y * τ) ^ (1 / z₂)) (𝓝[>] 0) (𝓝 0) :=
    (((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero y)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).rpow_const_nhds_zero (one_div_pos.mpr hz₂)
  have hpair : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      |(x * τ) ^ (1 / z₁)| < δ ∧ |(y * τ) ^ (1 / z₂)| < δ := by
    have hmem := (hx_tend.eventually (Metric.ball_mem_nhds 0 hδ_pos)).and
      (hy_tend.eventually (Metric.ball_mem_nhds 0 hδ_pos))
    simpa only [Real.dist_eq, sub_zero] using hmem
  have hcomb : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      τ ∈ Set.Ioi (0 : ℝ) ∧ |(x * τ) ^ (1 / z₁)| < δ ∧ |(y * τ) ^ (1 / z₂)| < δ :=
    Filter.Eventually.and (f := 𝓝[>] (0 : ℝ)) self_mem_nhdsWithin hpair
  rcases hcomb.exists with ⟨τ₀, hτ₀_mem, hτ₀_x, hτ₀_y⟩
  have hτ₀ : 0 < τ₀ := Set.mem_Ioi.mp hτ₀_mem
  have hinner : ∀ τ ∈ Set.Ioc (0 : ℝ) τ₀,
      (1 / 4 : ℝ) ≤ ∫ q : ℝ,
        s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
          s (-q * (x * τ) ^ (1 / z₁)) (-q * (y * τ) ^ (1 / z₂)) := by
    intro τ hτ
    have hτpos : 0 < τ := hτ.1
    have hτle : τ ≤ τ₀ := hτ.2
    have hxr_lt : (x * τ) ^ (1 / z₁) < δ := by
      rw [abs_of_nonneg (Real.rpow_nonneg (mul_nonneg hx.le hτ₀.le) (1 / z₁))] at hτ₀_x
      exact (Real.rpow_le_rpow (mul_nonneg hx.le hτpos.le) (mul_le_mul_of_nonneg_left hτle hx.le)
        (one_div_pos.mpr hz₁_pos).le).trans_lt hτ₀_x
    have hyr_lt : (y * τ) ^ (1 / z₂) < δ := by
      rw [abs_of_nonneg (Real.rpow_nonneg (mul_nonneg hy hτ₀.le) (1 / z₂))] at hτ₀_y
      exact (Real.rpow_le_rpow (mul_nonneg hy hτpos.le) (mul_le_mul_of_nonneg_left hτle hy)
        (one_div_pos.mpr hz₂).le).trans_lt hτ₀_y
    have hi := hq_int τ hτpos
    have hset := MeasureTheory.setIntegral_le_integral (s := Set.Ioc (0 : ℝ) 1) hi
      (Eventually.of_forall fun q ↦ mul_nonneg (hs_nn _ _) (hs_nn _ _))
    have hc_int : IntegrableOn (fun _ : ℝ ↦ (1 / 4 : ℝ)) (Set.Ioc 0 1) :=
      MeasureTheory.integrableOn_const
        (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    have hmono := MeasureTheory.setIntegral_mono_on hc_int hi.integrableOn measurableSet_Ioc
      fun q hq ↦ by
      have hq0 : 0 ≤ q := hq.1.le
      have hq1 : q ≤ 1 := hq.2
      have hx_nn := Real.rpow_nonneg (mul_nonneg hx.le hτpos.le) (1 / z₁)
      have hy_nn := Real.rpow_nonneg (mul_nonneg hy hτpos.le) (1 / z₂)
      have hd1 : dist (q * (x * τ) ^ (1 / z₁), q * (y * τ) ^ (1 / z₂)) (0, 0) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        simp only [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hq0, abs_of_nonneg hx_nn,
          abs_of_nonneg hy_nn]
        exact ⟨(mul_le_of_le_one_left hx_nn hq1).trans_lt hxr_lt,
          (mul_le_of_le_one_left hy_nn hq1).trans_lt hyr_lt⟩
      have hd2 : dist (-q * (x * τ) ^ (1 / z₁), -q * (y * τ) ^ (1 / z₂)) (0, 0) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        simp only [Real.dist_eq, sub_zero, abs_mul, abs_neg, abs_of_nonneg hq0,
          abs_of_nonneg hx_nn, abs_of_nonneg hy_nn]
        exact ⟨(mul_le_of_le_one_left hx_nn hq1).trans_lt hxr_lt,
          (mul_le_of_le_one_left hy_nn hq1).trans_lt hyr_lt⟩
      have hs1 : 1 / 2 ≤ s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) := hδ_mem hd1
      have hs2 : 1 / 2 ≤ s (-q * (x * τ) ^ (1 / z₁)) (-q * (y * τ) ^ (1 / z₂)) := hδ_mem hd2
      nlinarith
    have hc_val : (∫ _ in Set.Ioc (0 : ℝ) 1, (1 / 4 : ℝ)) = 1 / 4 := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le zero_le_one,
        sub_zero, one_mul]
    exact (hc_val ▸ hmono).trans hset
  have houter_nn : ∀ τ ∈ Set.Ioi (0 : ℝ),
      0 ≤ Real.exp (-τ) * ∫ q : ℝ,
        s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
          s (-q * (x * τ) ^ (1 / z₁)) (-q * (y * τ) ^ (1 / z₂)) := fun τ _ ↦
    mul_nonneg (Real.exp_pos _).le
      (MeasureTheory.integral_nonneg fun _ ↦ mul_nonneg (hs_nn _ _) (hs_nn _ _))
  have hset := MeasureTheory.setIntegral_mono_set (s := Set.Ioc (0 : ℝ) τ₀) houter_int
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall houter_nn))
    (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr Set.Ioc_subset_Ioi_self,
      measure_empty]))
  have hlow : τ₀ * (Real.exp (-τ₀) * (1 / 4)) ≤
      ∫ τ in Set.Ioc (0 : ℝ) τ₀,
        Real.exp (-τ) * ∫ q : ℝ,
          s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
            s (-q * (x * τ) ^ (1 / z₁)) (-q * (y * τ) ^ (1 / z₂)) := by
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
  rw [mTildeZero_def]
  have hpos : 0 < (1 / (2 * Real.pi)) * (τ₀ * (Real.exp (-τ₀) * (1 / 4))) := by positivity
  exact hpos.trans_le (mul_le_mul_of_nonneg_left (hlow.trans hset) (by positivity))

/-- Strict positivity of $\tilde{m}_0(0, y)$ when $1 < z_2$ and $y > 0$ under the
$b_2$-integrability hypothesis. -/
theorem mTildeZero_pos_of_pos_right {z₁ z₂ y M : ℝ} {s : ℝ → ℝ → ℝ} {b₂ : ℝ → ℝ}
    (hz₁ : 0 < z₁) (hz₂ : 1 < z₂) (hy : 0 < y)
    (hs_init : s 0 0 = 1) (hs_nn : ∀ u v, 0 ≤ s u v)
    (hs_cont : Continuous (Function.uncurry s))
    (hM : ∀ u v, |s u v| ≤ M) (hb₂_bound : ∀ u v, |s u v| ≤ b₂ |v|)
    (hb₂_int : IntegrableOn b₂ (Set.Ioi 0)) :
    0 < mTildeZero z₁ z₂ s 0 y := by
  let s' : ℝ → ℝ → ℝ := fun v u ↦ s u v
  have hpos := mTildeZero_pos_of_pos (z₁ := z₂) (z₂ := z₁) (x := y) (y := 0) (s := s')
    hz₂ hz₁ hy le_rfl hs_init (fun a b ↦ hs_nn b a) (hs_cont.comp continuous_swap)
    (fun a b ↦ hM b a) (fun a b ↦ hb₂_bound b a) hb₂_int
  refine hpos.trans_le (le_of_eq ?_)
  simp only [mTildeZero_def, s']

/-- Right-axis continuity of $\tilde{s}^\ast(x, y)$ as $y \to 0^+$ when $s$ is continuous and
uniformly bounded. -/
theorem tendsto_sTildeStar_zero_right {z₁ z₂ x M : ℝ} {s : ℝ → ℝ → ℝ}
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (hs_cont : Continuous (Function.uncurry s)) (hM : ∀ u v, |s u v| ≤ M) :
    Tendsto (fun y : ℝ ↦ sTildeStar z₁ z₂ s x y) (𝓝[>] (0 : ℝ))
      (𝓝 (sTildeStar z₁ z₂ s x 0)) := by
  simp only [sTildeStar_def]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun τ ↦ M * Real.exp (-τ)) ?_ ?_ ((integrableOn_exp_neg_Ioi 0).const_mul M) ?_
  · filter_upwards with y
    have hcont : Continuous (fun τ : ℝ ↦
        Real.exp (-τ) * s ((x * τ) ^ (1 / z₁)) ((y * τ) ^ (1 / z₂))) := by
      refine (Real.continuous_exp.comp continuous_neg).mul (hs_cont.comp (Continuous.prodMk ?_ ?_))
      · exact (continuous_const.mul continuous_id).rpow_const
          (fun _ ↦ Or.inr (one_div_pos.mpr hz₁).le)
      · exact (continuous_const.mul continuous_id).rpow_const
          (fun _ ↦ Or.inr (one_div_pos.mpr hz₂).le)
    exact hcont.aestronglyMeasurable
  · filter_upwards with y
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ _ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm M _]
    exact mul_le_mul_of_nonneg_left (hM _ _) (Real.exp_pos _).le
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ _ ↦ ?_)
    have hy0 : Tendsto (fun y : ℝ ↦ (y * τ) ^ (1 / z₂)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hm : Tendsto (fun y : ℝ ↦ y * τ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        ((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul τ)).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0))
      exact hm.rpow_const_nhds_zero (one_div_pos.mpr hz₂)
    have hp : Tendsto (fun y : ℝ ↦ ((x * τ) ^ (1 / z₁), (y * τ) ^ (1 / z₂)))
        (𝓝[>] (0 : ℝ)) (𝓝 ((x * τ) ^ (1 / z₁), 0)) := tendsto_const_nhds.prodMk_nhds hy0
    have hs_lim := (hs_cont.continuousAt.tendsto).comp hp
    simpa only [Function.comp_def, Function.uncurry_apply_pair, zero_mul,
      Real.zero_rpow (one_div_pos.mpr hz₂).ne'] using tendsto_const_nhds.mul hs_lim

/-- Left-axis continuity of $\tilde{s}^\ast(x, y)$ as $x \to 0^+$ when $s$ is continuous and
uniformly bounded. -/
theorem tendsto_sTildeStar_zero_left {z₁ z₂ y M : ℝ} {s : ℝ → ℝ → ℝ}
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (hs_cont : Continuous (Function.uncurry s)) (hM : ∀ u v, |s u v| ≤ M) :
    Tendsto (fun x : ℝ ↦ sTildeStar z₁ z₂ s x y) (𝓝[>] (0 : ℝ))
      (𝓝 (sTildeStar z₁ z₂ s 0 y)) := by
  let s' : ℝ → ℝ → ℝ := fun v u ↦ s u v
  have hs'_cont : Continuous (Function.uncurry s') := hs_cont.comp continuous_swap
  have hlim := tendsto_sTildeStar_zero_right (x := y) (s := s') hz₂ hz₁
    hs'_cont (fun a b ↦ hM b a)
  have heq0 : sTildeStar z₂ z₁ s' y 0 = sTildeStar z₁ z₂ s 0 y := by
    simp only [sTildeStar_def, s']
  rw [heq0] at hlim
  refine hlim.congr (fun x ↦ ?_)
  simp only [sTildeStar_def, s']

/-- Right-axis continuity of $\tilde{m}^\ast(x, y)$ as $y \to 0^+$ for $x > 0$ and $z_1 > 1$
under boundedness and $b_1$-integrability of $s$. -/
theorem tendsto_mTildeStar_zero_right {z₁ z₂ x M : ℝ} {s : ℝ → ℝ → ℝ} {b₁ : ℝ → ℝ}
    (hz₁ : 1 < z₁) (hz₂ : 0 < z₂) (hx : 0 < x)
    (hs_cont : Continuous (Function.uncurry s))
    (hM : ∀ u v, |s u v| ≤ M) (hb₁_bound : ∀ u v, |s u v| ≤ b₁ |u|)
    (hb₁_int : IntegrableOn b₁ (Set.Ioi 0)) :
    Tendsto (fun y : ℝ ↦ mTildeStar z₁ z₂ s x y) (𝓝[>] (0 : ℝ))
      (𝓝 (mTildeStar z₁ z₂ s x 0)) := by
  have hz₁_pos : 0 < z₁ := zero_lt_one.trans hz₁
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 0)
  have hb₁_nn : ∀ u ≥ 0, 0 ≤ b₁ u := fun u hu ↦ by
    have h := le_trans (abs_nonneg (s u 0)) (hb₁_bound u 0)
    rwa [abs_of_nonneg hu] at h
  have hb₁_int_nn : 0 ≤ ∫ w in Set.Ioi (0 : ℝ), b₁ w :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun w hw ↦ hb₁_nn w (Set.mem_Ioi.mp hw).le
  set C : ℝ := 2 * M * ∫ w in Set.Ioi (0 : ℝ), b₁ w
  have houter : Tendsto (fun y : ℝ ↦ ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) * ∫ q : ℝ,
        s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
          s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) * ∫ q : ℝ,
        s (q * (x * τ) ^ (1 / z₁)) (q * (0 * τ) ^ (1 / z₂)) *
          s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (0 * τ) ^ (1 / z₂)))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun τ ↦ C * (Real.exp (-τ) / (x * τ) ^ (1 / z₁))) ?_ ?_
      ((integrableOn_exp_neg_mul_rpow_div_rep' hx hz₁).const_mul C) ?_
    · filter_upwards with y
      have hm_prod : AEStronglyMeasurable (Function.uncurry fun τ q : ℝ ↦
          s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
            s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂)))
          ((volume.restrict (Set.Ioi 0)).prod volume) := by
        have hc1 : Continuous (fun p : ℝ × ℝ ↦
            (p.2 * (x * p.1) ^ (1 / z₁), p.2 * (y * p.1) ^ (1 / z₂))) :=
          Continuous.prodMk
            (continuous_snd.mul ((continuous_const.mul continuous_fst).rpow_const
              (fun _ ↦ Or.inr (one_div_pos.mpr hz₁_pos).le)))
            (continuous_snd.mul ((continuous_const.mul continuous_fst).rpow_const
              (fun _ ↦ Or.inr (one_div_pos.mpr hz₂).le)))
        have hc2 : Continuous (fun p : ℝ × ℝ ↦
            ((1 - p.2) * (x * p.1) ^ (1 / z₁), (1 - p.2) * (y * p.1) ^ (1 / z₂))) :=
          Continuous.prodMk
            ((continuous_const.sub continuous_snd).mul
              ((continuous_const.mul continuous_fst).rpow_const
                (fun _ ↦ Or.inr (one_div_pos.mpr hz₁_pos).le)))
            ((continuous_const.sub continuous_snd).mul
              ((continuous_const.mul continuous_fst).rpow_const
                (fun _ ↦ Or.inr (one_div_pos.mpr hz₂).le)))
        exact ((hs_cont.comp hc1).mul (hs_cont.comp hc2)).aestronglyMeasurable
      exact (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul
        hm_prod.integral_prod_right'
    · filter_upwards with y
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ hτ ↦ ?_)
      set r := (x * τ) ^ (1 / z₁)
      have hr : 0 < r := Real.rpow_pos_of_pos (mul_pos hx (Set.mem_Ioi.mp hτ)) _
      have hbd_q : Integrable (fun q : ℝ ↦ M * b₁ (|q| * r)) :=
        (integrable_comp_abs_mul_rep' hb₁_int hr).const_mul M
      have hq_pt : ∀ q : ℝ, ‖s (q * r) (q * (y * τ) ^ (1 / z₂)) *
            s ((1 - q) * r) ((1 - q) * (y * τ) ^ (1 / z₂))‖ ≤ M * b₁ (|q| * r) := by
        intro q
        have h1 := hb₁_bound (q * r) (q * (y * τ) ^ (1 / z₂))
        rw [abs_mul, abs_of_pos hr] at h1
        rw [Real.norm_eq_abs, abs_mul, mul_comm M _]
        exact mul_le_mul h1 (hM _ _) (abs_nonneg _) (hb₁_nn _ (mul_nonneg (abs_nonneg q) hr.le))
      have hq_norm := MeasureTheory.norm_integral_le_of_norm_le hbd_q (Eventually.of_forall hq_pt)
      rw [Real.norm_eq_abs, MeasureTheory.integral_const_mul,
        integral_comp_abs_mul_rep' b₁ hr] at hq_norm
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-τ) * |∫ q : ℝ, _|
          ≤ Real.exp (-τ) * (M * ((2 / r) * ∫ w in Set.Ioi (0 : ℝ), b₁ w)) :=
            mul_le_mul_of_nonneg_left hq_norm (Real.exp_pos _).le
        _ = C * (Real.exp (-τ) / r) := by dsimp [C]; ring
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ hτ ↦ ?_)
      set r := (x * τ) ^ (1 / z₁)
      have hr : 0 < r := Real.rpow_pos_of_pos (mul_pos hx (Set.mem_Ioi.mp hτ)) _
      refine tendsto_const_nhds.mul ?_
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun q ↦ M * b₁ (|q| * r)) ?_ ?_
        ((integrable_comp_abs_mul_rep' hb₁_int hr).const_mul M) ?_
      · filter_upwards with y
        have hcont : Continuous (fun q : ℝ ↦
            s (q * r) (q * (y * τ) ^ (1 / z₂)) *
              s ((1 - q) * r) ((1 - q) * (y * τ) ^ (1 / z₂))) :=
          (hs_cont.comp ((continuous_id.mul continuous_const).prodMk
            (continuous_id.mul continuous_const))).mul
            (hs_cont.comp (((continuous_const.sub continuous_id).mul continuous_const).prodMk
              ((continuous_const.sub continuous_id).mul continuous_const)))
        exact hcont.aestronglyMeasurable
      · filter_upwards with y
        refine Eventually.of_forall fun q ↦ ?_
        have h1 := hb₁_bound (q * r) (q * (y * τ) ^ (1 / z₂))
        rw [abs_mul, abs_of_pos hr] at h1
        rw [Real.norm_eq_abs, abs_mul, mul_comm M _]
        exact mul_le_mul h1 (hM _ _) (abs_nonneg _) (hb₁_nn _ (mul_nonneg (abs_nonneg q) hr.le))
      · refine Eventually.of_forall fun q ↦ ?_
        have hy0 : Tendsto (fun y : ℝ ↦ (y * τ) ^ (1 / z₂)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          (((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul τ)).mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi 0))).rpow_const_nhds_zero (one_div_pos.mpr hz₂)
        have h1 : Tendsto (fun y : ℝ ↦ (q * r, q * (y * τ) ^ (1 / z₂)))
            (𝓝[>] (0 : ℝ)) (𝓝 (q * r, 0)) := by
          simpa only [mul_zero] using
            tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.mul hy0)
        have h2 : Tendsto (fun y : ℝ ↦ ((1 - q) * r, (1 - q) * (y * τ) ^ (1 / z₂)))
            (𝓝[>] (0 : ℝ)) (𝓝 ((1 - q) * r, 0)) := by
          simpa only [mul_zero] using
            tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.mul hy0)
        simpa only [Function.comp_def, Function.uncurry_apply_pair, zero_mul,
          Real.zero_rpow (one_div_pos.mpr hz₂).ne', mul_zero] using
          ((hs_cont.continuousAt.tendsto).comp h1).mul
            ((hs_cont.continuousAt.tendsto).comp h2)
  simpa only [mTildeStar_def] using tendsto_const_nhds.mul houter

end LimitingKernelProperties

/-! ### Remarks 1 and 2 -/

section Remarks

private lemma eq_params_of_rpow_eq_rem {a b z₁ z₂ : ℝ} (ha : 0 < a)
    (heq : ∀ p > (0 : ℝ), a * p ^ z₁ = b * p ^ z₂) :
    a = b ∧ z₁ = z₂ := by
  have h1 := heq 1 one_pos
  simp only [Real.one_rpow, mul_one] at h1
  have h2 := heq 2 two_pos
  rw [← h1] at h2
  have hp : (2 : ℝ) ^ z₁ = (2 : ℝ) ^ z₂ := mul_left_cancel₀ ha.ne' h2
  exact ⟨h1, (Real.rpow_right_inj two_pos one_lt_two.ne').mp hp⟩

/-- **Theorem 1, Remark 1 (positive quadrant)**: at the SBE crossover $(\kappa, \chi) = (1/2, 2)$
with Theorem 1's parameters $(z_1, z_2, l_1, l_2, \chi_1, \chi_2) = (3/2, 2, \sqrt{2}|g|, D, 2, 2)$,
the generalized mesoscopic solution condition `\label{dMCTLFT4Ac}` is necessary for the full MCT
integral equation `\label{MCTint}` on $(0, \infty)^2$. -/
theorem mctInt_pos_of_genMesosol_sbe {D g : ℝ} {s : ℝ → ℝ → ℝ}
    (hD : 0 < D) (hg : g ≠ 0)
    (hsol : ∀ p > (0 : ℝ), ∀ ω > (0 : ℝ),
      IsGenMesosolFLT D g (1 / 2) 2 2 2 (3 / 2) 2 (Real.sqrt 2 * |g|) D s p ω) :
    ∀ x > (0 : ℝ), ∀ y > (0 : ℝ),
      1 + y + x ^ 2 * mTildeStar (3 / 2) 2 s x y ≠ 0 ∧
        sTildeStar (3 / 2) 2 s x y = (1 + y + x ^ 2 * mTildeStar (3 / 2) 2 s x y)⁻¹ := by
  intro x hx y hy
  set l₁ := Real.sqrt 2 * |g|
  have hl₁ : 0 < l₁ := by dsimp [l₁]; positivity
  have hz12 : (2 : ℝ) - 3 / 2 ≠ 0 := by norm_num
  set p := invFLTP (3 / 2) 2 l₁ D x y
  set ω := invFLTOmega (3 / 2) 2 l₁ D x y
  have hp : 0 < p := by dsimp [p]; rw [invFLTP_def]; positivity
  have hω : 0 < ω := by dsimp [ω]; rw [invFLTOmega_def]; positivity
  rcases scalVarTildeU_invFLT hl₁ hD hx hy hz12 with ⟨hu₁, hu₂⟩
  change scalVarTildeU l₁ (3 / 2) p ω = x at hu₁
  change scalVarTildeU D 2 p ω = y at hu₂
  have hθ : thetaRing 2 (2 : ℝ) 2 = 2 := by rw [thetaRing_def]; norm_num
  have hchi : chiRing (2 : ℝ) 2 = 2 := by rw [chiRing_def]; norm_num
  have hbr : Tendsto (dMCTLFT4Bracket D g (1 / 2) 2 2 2 (3 / 2) 2 l₁ D s p ω) (𝓝[>] (0 : ℝ))
      (𝓝 (1 + y + x ^ 2 * mTildeStar (3 / 2) 2 s x y)) := by
    have hfun : ∀ ε : ℝ, dMCTLFT4Bracket D g (1 / 2) 2 2 2 (3 / 2) 2 l₁ D s p ω ε =
        1 + (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
          (y + x ^ 2 * mTildeStar (3 / 2) 2 s x y) := by
      intro ε
      rw [dMCTLFT4Bracket_def, hθ, sub_self, Real.rpow_zero, one_mul,
        show (3 + 2 * (1 / 2 : ℝ) - 2 * 2) = 0 by norm_num, Real.rpow_zero, mul_one,
        mTildeDiamond_eq_eq hchi.symm rfl, hu₁, hu₂]
      have hy_eq : (|p| ^ 2 / ω) * D = y := by
        rw [← hu₂, scalVarTildeU_def, Real.rpow_two]; ring
      have hx_eq : 2 * g ^ 2 * (|p| ^ 3 / ω ^ 2) = x ^ 2 := by
        rw [← hu₁, scalVarTildeU_def, div_pow, mul_pow, mul_pow,
          Real.sq_sqrt two_pos.le, sq_abs,
          ← Real.rpow_natCast (|p| ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (abs_nonneg p)]
        norm_num
        ring
      rw [hy_eq, ← hx_eq]
    have hlim : Tendsto (fun ε : ℝ ↦ 1 + (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
          (y + x ^ 2 * mTildeStar (3 / 2) 2 s x y))
        (𝓝[>] (0 : ℝ)) (𝓝 (1 + 1 * (y + x ^ 2 * mTildeStar (3 / 2) 2 s x y))) :=
      tendsto_const_nhds.add ((tendsto_lapEigenval_div_sq hp.ne').mul tendsto_const_nhds)
    rw [one_mul, ← add_assoc] at hlim
    exact hlim.congr (fun ε ↦ (hfun ε).symm)
  have ⟨hne, hs⟩ := genMesosol_bracket_eq_inv_rem (hsol p hp ω hω) hbr
  rw [sTildeDiamond_eq_eq hchi.symm rfl, hu₁, hu₂] at hs
  exact ⟨hne, hs⟩

/-- **Theorem 1, Remark 1 (full $\mathbb{R}_{\ge 0}^2$)**: extending `mctInt_pos_of_genMesosol_sbe`
to the boundaries $x = 0$ and $y = 0$ by dominated convergence gives `SatisfiesMCTInt (3 / 2) 2 s`.
-/
theorem mctInt_of_genMesosol_sbe {D g M : ℝ} {s : ℝ → ℝ → ℝ} {b₁ : ℝ → ℝ}
    (hD : 0 < D) (hg : g ≠ 0)
    (hs_cont : Continuous (Function.uncurry s))
    (hM : ∀ u v, |s u v| ≤ M)
    (hb₁_bound : ∀ u v, |s u v| ≤ b₁ |u|)
    (hb₁_int : IntegrableOn b₁ (Set.Ioi 0))
    (hsol : ∀ p > (0 : ℝ), ∀ ω > (0 : ℝ),
      IsGenMesosolFLT D g (1 / 2) 2 2 2 (3 / 2) 2 (Real.sqrt 2 * |g|) D s p ω) :
    SatisfiesMCTInt (3 / 2) 2 s := by
  have hpos := mctInt_pos_of_genMesosol_sbe hD hg hsol
  have hz₁ : (1 : ℝ) < 3 / 2 := by norm_num
  have hz₁_pos : (0 : ℝ) < 3 / 2 := by norm_num
  have hz₂_pos : (0 : ℝ) < 2 := by norm_num
  have h_y0 : ∀ x > (0 : ℝ),
      1 + x ^ 2 * mTildeStar (3 / 2) 2 s x 0 ≠ 0 ∧
        sTildeStar (3 / 2) 2 s x 0 = (1 + x ^ 2 * mTildeStar (3 / 2) 2 s x 0)⁻¹ := by
    intro x hx
    have hs_lim := tendsto_sTildeStar_zero_right (x := x) hz₁_pos hz₂_pos hs_cont hM
    have hm_lim := tendsto_mTildeStar_zero_right hz₁ hz₂_pos hx hs_cont hM hb₁_bound hb₁_int
    have hden_lim : Tendsto (fun y : ℝ ↦ 1 + y + x ^ 2 * mTildeStar (3 / 2) 2 s x y)
        (𝓝[>] (0 : ℝ)) (𝓝 (1 + 0 + x ^ 2 * mTildeStar (3 / 2) 2 s x 0)) :=
      (tendsto_const_nhds.add (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))).add
        (tendsto_const_nhds.mul hm_lim)
    rw [add_zero] at hden_lim
    have hne_ev : ∀ᶠ y in 𝓝[>] (0 : ℝ),
        1 + y + x ^ 2 * mTildeStar (3 / 2) 2 s x y ≠ 0 :=
      eventually_mem_of_tendsto_nhdsWithin tendsto_id |>.mono fun y hy ↦ (hpos x hx y hy).1
    have hinv_ev : Tendsto (fun y : ℝ ↦ (1 + y + x ^ 2 * mTildeStar (3 / 2) 2 s x y)⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 (sTildeStar (3 / 2) 2 s x 0)) :=
      hs_lim.congr' (eventually_mem_of_tendsto_nhdsWithin tendsto_id |>.mono
        fun y hy ↦ (hpos x hx y hy).2)
    exact bracket_tendsto_eq_inv_rem hden_lim hne_ev hinv_ev
  have h_x0 : ∀ y ≥ (0 : ℝ), sTildeStar (3 / 2) 2 s 0 y = (1 + y)⁻¹ := by
    intro y hy
    have hs_lim := tendsto_sTildeStar_zero_left (y := y) hz₁_pos hz₂_pos hs_cont hM
    set Iτ : ℝ := ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) / τ ^ (1 / (3 / 2 : ℝ))
    have hbd : ∀ᶠ x in 𝓝[>] (0 : ℝ),
        ‖x ^ 2 * mTildeStar (3 / 2) 2 s x y‖ ≤
          ((M * (∫ w in Set.Ioi (0 : ℝ), b₁ w) / Real.pi) * Iτ) * x ^ (4 / 3 : ℝ) := by
      filter_upwards [eventually_mem_of_tendsto_nhdsWithin tendsto_id] with x hx
      have hxpos : 0 < x := Set.mem_Ioi.mp hx
      have hm := abs_mTildeStar_le_left (z₂ := 2) (y := y) hz₁ hxpos hM hb₁_bound hb₁_int
      have hrew : (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) / (x * τ) ^ (1 / (3 / 2 : ℝ))) =
          x ^ (-(2 / 3 : ℝ)) * Iτ := by
        dsimp [Iτ]
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
        have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
        rw [Real.mul_rpow hxpos.le hτpos.le, Real.rpow_neg hxpos.le]
        have hpow_eq : x ^ (1 / (3 / 2 : ℝ)) = x ^ (2 / 3 : ℝ) := by norm_num
        rw [hpow_eq]
        ring
      have hpow43 : x ^ 2 * x ^ (-(2 / 3 : ℝ)) = x ^ (4 / 3 : ℝ) := by
        rw [← Real.rpow_natCast x 2, ← Real.rpow_add hxpos]
        congr 1
        norm_num
      rw [hrew] at hm
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg x)]
      calc x ^ 2 * |mTildeStar (3 / 2) 2 s x y|
          ≤ x ^ 2 * ((M * (∫ w in Set.Ioi (0 : ℝ), b₁ w) / Real.pi) *
              (x ^ (-(2 / 3 : ℝ)) * Iτ)) := mul_le_mul_of_nonneg_left hm (sq_nonneg x)
        _ = ((M * (∫ w in Set.Ioi (0 : ℝ), b₁ w) / Real.pi) * Iτ) *
              (x ^ 2 * x ^ (-(2 / 3 : ℝ))) := by ring
        _ = ((M * (∫ w in Set.Ioi (0 : ℝ), b₁ w) / Real.pi) * Iτ) * x ^ (4 / 3 : ℝ) := by
            rw [hpow43]
    have hxm_zero : Tendsto (fun x : ℝ ↦ x ^ 2 * mTildeStar (3 / 2) 2 s x y)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hupper : Tendsto (fun x : ℝ ↦
            ((M * (∫ w in Set.Ioi (0 : ℝ), b₁ w) / Real.pi) * Iτ) * x ^ (4 / 3 : ℝ))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [mul_zero] using
          tendsto_const_nhds.mul (tendsto_rpow_nhdsWithin_zero_rem (by norm_num))
      exact tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
          (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd)
    have hden_lim : Tendsto (fun x : ℝ ↦ 1 + y + x ^ 2 * mTildeStar (3 / 2) 2 s x y)
        (𝓝[>] (0 : ℝ)) (𝓝 (1 + y)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hxm_zero
    have hinv_lim : Tendsto (fun x : ℝ ↦ (1 + y + x ^ 2 * mTildeStar (3 / 2) 2 s x y)⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 (1 + y)⁻¹) := hden_lim.inv₀ (by linarith)
    have hinv_congr : Tendsto (fun x : ℝ ↦ sTildeStar (3 / 2) 2 s x y)
        (𝓝[>] (0 : ℝ)) (𝓝 (1 + y)⁻¹) := by
      refine hinv_lim.congr' (eventually_mem_of_tendsto_nhdsWithin tendsto_id |>.mono fun x hx ↦ ?_)
      rcases eq_or_lt_of_le hy with rfl | hypos
      · simpa only [add_zero] using (h_y0 x hx).2.symm
      · exact (hpos x hx y hypos).2.symm
    exact tendsto_nhds_unique hs_lim hinv_congr
  rw [satisfiesMCTInt_def]
  intro x hx y hy
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero]
    exact ⟨by linarith, h_x0 y hy⟩
  · rcases eq_or_lt_of_le hy with rfl | hypos
    · simpa only [add_zero] using h_y0 x hxpos
    · exact hpos x hxpos y hypos

/-- **Theorem 1, Remark 2**: matching the scaling
variables `\label{scalvarFLT}` to `\label{u1u2theo1}` uniquely determines
$(l_1, l_2) = (\sqrt{2}|g|, D)$ and $(z_1, z_2) = (3/2, 2)$. -/
theorem remark_2_extract_params {D g l₁ l₂ z₁ z₂ : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (hu : ∀ p > (0 : ℝ), ∀ ω > (0 : ℝ),
      scalVarTildeU l₁ z₁ p ω = scalVarTildeU (Real.sqrt 2 * |g|) (3 / 2) p ω ∧
        scalVarTildeU l₂ z₂ p ω = scalVarTildeU D 2 p ω) :
    l₁ = Real.sqrt 2 * |g| ∧ l₂ = D ∧ z₁ = 3 / 2 ∧ z₂ = 2 := by
  have h1 : ∀ p > (0 : ℝ), l₁ * p ^ z₁ = (Real.sqrt 2 * |g|) * p ^ (3 / 2 : ℝ) := by
    intro p hp
    have h := (hu p hp 1 one_pos).1
    simpa only [scalVarTildeU_def, div_one, abs_of_pos hp] using h
  have h2 : ∀ p > (0 : ℝ), l₂ * p ^ z₂ = D * p ^ (2 : ℝ) := by
    intro p hp
    have h := (hu p hp 1 one_pos).2
    simpa only [scalVarTildeU_def, div_one, abs_of_pos hp] using h
  obtain ⟨rfl, rfl⟩ := eq_params_of_rpow_eq_rem hl₁ h1
  obtain ⟨rfl, rfl⟩ := eq_params_of_rpow_eq_rem hl₂ h2
  exact ⟨rfl, rfl, rfl, rfl⟩

end Remarks

end Papers.arxiv_2306_14825

end

end
