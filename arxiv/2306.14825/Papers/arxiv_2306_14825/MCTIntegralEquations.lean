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

public import Papers.arxiv_2306_14825.GeneralizedSolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mode Coupling Integral Equations and High-Frequency Memory Decay

This module formalizes the limiting mode coupling integral equations in Section 4.2–4.3 of Schütz
(`arXiv:2306.14825v1`) together with quantitative upper bounds and high-frequency decay of the
memory integral under standard Lean axioms:

- Full, supercritical, KPZ 1D, and Edwards-Wilkinson 1D MCT integral equations:
  `SatisfiesMCTInt`, `SatisfiesCheckMCTInt`,
  `SatisfiesMCTIntKPZ`, and `SatisfiesMCTIntEW`.
- Inner memory convolution bound `abs_memInner_le_left`.
- Quantitative decay bounds `abs_mTildeStar_le_left`, `abs_mTildeStar_le_right` and
  high-frequency limits `tendsto_inv_mul_mTildeStar_atTop_left`,
  `tendsto_inv_mul_mTildeStar_atTop_right` needed for uniqueness in Theorem 1.

## Main declarations

- `Papers.arxiv_2306_14825.SatisfiesMCTInt`,
  `Papers.arxiv_2306_14825.SatisfiesCheckMCTInt`,
  `Papers.arxiv_2306_14825.SatisfiesMCTIntKPZ`,
  `Papers.arxiv_2306_14825.SatisfiesMCTIntEW`
- `Papers.arxiv_2306_14825.satisfiesMCTIntKPZ_of_satisfiesMCTInt`,
  `Papers.arxiv_2306_14825.satisfiesMCTIntEW_of_satisfiesMCTInt`
- `Papers.arxiv_2306_14825.abs_memInner_le_left`,
  `Papers.arxiv_2306_14825.abs_mTildeStar_le_left`,
  `Papers.arxiv_2306_14825.tendsto_inv_mul_mTildeStar_atTop_left`,
  `Papers.arxiv_2306_14825.abs_mTildeStar_le_right`,
  `Papers.arxiv_2306_14825.tendsto_inv_mul_mTildeStar_atTop_right`

## Source correspondence

Corresponds to `PSPDEX_Schuetz_arxiv.tex` (`arXiv:2306.14825v1`):
- `\label{MCTint}`, `\label{MCTintEW}`:
  `SatisfiesMCTInt`, `SatisfiesCheckMCTInt`, `SatisfiesMCTIntKPZ`, `SatisfiesMCTIntEW`
-/

public section

noncomputable section

namespace Papers.arxiv_2306_14825

open MeasureTheory Real Filter
open scoped Topology

/-! ### Mode coupling integral equations and high-frequency decay bounds -/

section MCTIntegralEquations

/-- Full two-variable mode coupling integral equation `\label{MCTint}`:
$\tilde{s}^\ast(x, y) = [1 + y + x^2 \tilde{m}^\ast(x, y)]^{-1}$ for $x, y \ge 0$, with explicit
nonzero-denominator guard. -/
def SatisfiesMCTInt (z₁ z₂ : ℝ) (s : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ≥ (0 : ℝ), ∀ y ≥ (0 : ℝ),
    1 + y + x ^ 2 * mTildeStar z₁ z₂ s x y ≠ 0 ∧
      sTildeStar z₁ z₂ s x y = (1 + y + x ^ 2 * mTildeStar z₁ z₂ s x y)⁻¹

/-- Definitional expansion of `SatisfiesMCTInt`. -/
theorem satisfiesMCTInt_def (z₁ z₂ : ℝ) (s : ℝ → ℝ → ℝ) :
    SatisfiesMCTInt z₁ z₂ s =
      (∀ x ≥ (0 : ℝ), ∀ y ≥ (0 : ℝ),
        1 + y + x ^ 2 * mTildeStar z₁ z₂ s x y ≠ 0 ∧
          sTildeStar z₁ z₂ s x y = (1 + y + x ^ 2 * mTildeStar z₁ z₂ s x y)⁻¹) := by rfl

/-- Supercritical mode coupling integral equation `\label{checkMCT}`:
$\check{s}^\ast(x, y) = [y + x^2 \check{m}^\ast(x, y)]^{-1}$ for $(x, y) \neq (0, 0)$ in
$\mathbb{R}_{\ge 0}^2$. -/
def SatisfiesCheckMCTInt (z₁ z₂ : ℝ) (s : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ≥ (0 : ℝ), ∀ y ≥ (0 : ℝ), (x ≠ 0 ∨ y ≠ 0) →
    y + x ^ 2 * mCheckStar z₁ z₂ s x y ≠ 0 ∧
      sCheckStar z₁ z₂ s x y = (y + x ^ 2 * mCheckStar z₁ z₂ s x y)⁻¹

/-- Definitional expansion of `SatisfiesCheckMCTInt`. -/
theorem satisfiesCheckMCTInt_def (z₁ z₂ : ℝ) (s : ℝ → ℝ → ℝ) :
    SatisfiesCheckMCTInt z₁ z₂ s =
      (∀ x ≥ (0 : ℝ), ∀ y ≥ (0 : ℝ), (x ≠ 0 ∨ y ≠ 0) →
        y + x ^ 2 * mCheckStar z₁ z₂ s x y ≠ 0 ∧
          sCheckStar z₁ z₂ s x y = (y + x ^ 2 * mCheckStar z₁ z₂ s x y)⁻¹) := by rfl

/-- KPZ 1D restriction `\label{MCTintKPZ}` of the MCT integral equation on $x \ge 0, y = 0$. -/
def SatisfiesMCTIntKPZ (z₁ z₂ : ℝ) (s : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ≥ (0 : ℝ),
    1 + x ^ 2 * mTildeStar z₁ z₂ s x 0 ≠ 0 ∧
      sTildeStar z₁ z₂ s x 0 = (1 + x ^ 2 * mTildeStar z₁ z₂ s x 0)⁻¹

/-- Definitional expansion of `SatisfiesMCTIntKPZ`. -/
theorem satisfiesMCTIntKPZ_def (z₁ z₂ : ℝ) (s : ℝ → ℝ → ℝ) :
    SatisfiesMCTIntKPZ z₁ z₂ s =
      (∀ x ≥ (0 : ℝ),
        1 + x ^ 2 * mTildeStar z₁ z₂ s x 0 ≠ 0 ∧
          sTildeStar z₁ z₂ s x 0 = (1 + x ^ 2 * mTildeStar z₁ z₂ s x 0)⁻¹) := by rfl

/-- Edwards-Wilkinson 1D linear restriction `\label{MCTintEW}` on $x = 0, y \ge 0$. -/
def SatisfiesMCTIntEW (z₁ z₂ : ℝ) (s : ℝ → ℝ → ℝ) : Prop :=
  ∀ y ≥ (0 : ℝ), sTildeStar z₁ z₂ s 0 y = (1 + y)⁻¹

/-- Definitional expansion of `SatisfiesMCTIntEW`. -/
theorem satisfiesMCTIntEW_def (z₁ z₂ : ℝ) (s : ℝ → ℝ → ℝ) :
    SatisfiesMCTIntEW z₁ z₂ s = (∀ y ≥ (0 : ℝ), sTildeStar z₁ z₂ s 0 y = (1 + y)⁻¹) := by rfl

/-- Every solution of `SatisfiesMCTInt` satisfies `SatisfiesMCTIntKPZ`. -/
theorem satisfiesMCTIntKPZ_of_satisfiesMCTInt {z₁ z₂ : ℝ} {s : ℝ → ℝ → ℝ}
    (hmct : SatisfiesMCTInt z₁ z₂ s) : SatisfiesMCTIntKPZ z₁ z₂ s := by
  intro x hx
  simpa only [add_zero] using hmct x hx 0 le_rfl

/-- Every solution of `SatisfiesMCTInt` satisfies `SatisfiesMCTIntEW`. -/
theorem satisfiesMCTIntEW_of_satisfiesMCTInt {z₁ z₂ : ℝ} {s : ℝ → ℝ → ℝ}
    (hmct : SatisfiesMCTInt z₁ z₂ s) : SatisfiesMCTIntEW z₁ z₂ s := by
  intro y hy
  have h0 := (hmct 0 le_rfl y hy).2
  simpa only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero] using h0

private lemma integrable_comp_abs_mul' {b : ℝ → ℝ} (hb : IntegrableOn b (Set.Ioi 0))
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

private lemma integral_comp_abs_mul' (b : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ q : ℝ, b (|q| * r)) = (2 / r) * ∫ w in Set.Ioi (0 : ℝ), b w := by
  have h1 : (∫ q : ℝ, b (|q| * r)) = 2 * ∫ q in Set.Ioi (0 : ℝ), b (q * r) :=
    _root_.integral_comp_abs (f := fun x ↦ b (x * r))
  have h2 := MeasureTheory.integral_comp_mul_right_Ioi b (0 : ℝ) hr
  simp only [zero_mul, smul_eq_mul] at h2
  rw [h1, h2]
  ring

private lemma integrable_comp_abs_one_sub_mul' {b : ℝ → ℝ} (hb : IntegrableOn b (Set.Ioi 0))
    {r : ℝ} (hr : 0 < r) :
    Integrable (fun q : ℝ ↦ b (|1 - q| * r)) := by
  have hi := integrable_comp_abs_mul' hb hr
  have hsub := hi.comp_sub_left 1
  refine hsub.congr (Eventually.of_forall fun q ↦ ?_)
  simp

private lemma integral_comp_abs_one_sub_mul' (b : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ q : ℝ, b (|1 - q| * r)) = (2 / r) * ∫ w in Set.Ioi (0 : ℝ), b w := by
  have hsub : (∫ q : ℝ, b (|1 - q| * r)) = ∫ q : ℝ, b (|q| * r) := by
    simpa [Function.comp_def] using integral_sub_left_eq_self (fun x ↦ b (|x| * r)) volume 1
  rw [hsub, integral_comp_abs_mul' b hr]

private lemma antitone_abs_mul_le' {b : ℝ → ℝ} {r : ℝ}
    (hb_nn : ∀ u ≥ 0, 0 ≤ b u) (hb_anti : AntitoneOn b (Set.Ici 0)) (hr : 0 < r) (q : ℝ) :
    b (|q| * r) * b (|1 - q| * r) ≤ b (r / 2) * (b (|q| * r) + b (|1 - q| * r)) := by
  have hr2 : 0 ≤ r / 2 := div_nonneg hr.le two_pos.le
  have hq_nn : 0 ≤ |q| * r := mul_nonneg (abs_nonneg q) hr.le
  have h1q_nn : 0 ≤ |1 - q| * r := mul_nonneg (abs_nonneg (1 - q)) hr.le
  have hsum : (1 : ℝ) ≤ |q| + |1 - q| := by
    calc (1 : ℝ) = |q + (1 - q)| := by norm_num
      _ ≤ |q| + |1 - q| := abs_add_le q (1 - q)
  rcases le_or_gt (1 / 2 : ℝ) |q| with hq_ge | hq_lt
  · have hle : r / 2 ≤ |q| * r := by nlinarith
    have hb_le : b (|q| * r) ≤ b (r / 2) := hb_anti hr2 hq_nn hle
    calc b (|q| * r) * b (|1 - q| * r)
        ≤ b (r / 2) * b (|1 - q| * r) :=
          mul_le_mul_of_nonneg_right hb_le (hb_nn _ h1q_nn)
      _ ≤ b (r / 2) * (b (|q| * r) + b (|1 - q| * r)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hb_nn _ hq_nn)) (hb_nn _ hr2)
  · have h1q_ge : (1 / 2 : ℝ) ≤ |1 - q| := by linarith
    have hle : r / 2 ≤ |1 - q| * r := by nlinarith
    have hb_le : b (|1 - q| * r) ≤ b (r / 2) := hb_anti hr2 h1q_nn hle
    calc b (|q| * r) * b (|1 - q| * r)
        ≤ b (|q| * r) * b (r / 2) :=
          mul_le_mul_of_nonneg_left hb_le (hb_nn _ hq_nn)
      _ = b (r / 2) * b (|q| * r) := mul_comm _ _
      _ ≤ b (r / 2) * (b (|q| * r) + b (|1 - q| * r)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hb_nn _ h1q_nn)) (hb_nn _ hr2)

private lemma memInner_cont_meas {z₁ z₂ x y : ℝ} {s : ℝ → ℝ → ℝ}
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

/-- Integrability and $O(r^{-1} b_1(r/2))$ upper bound for the inner convolution integral in
$\tilde{m}^\ast$ and $\check{m}^\ast$ when $|s(u, v)| \le b_1(|u|)$ with $b_1$ antitone and
integrable on $(0, \infty)$. -/
theorem abs_memInner_le_left {z₁ z₂ x y τ : ℝ} {s : ℝ → ℝ → ℝ} {b₁ : ℝ → ℝ}
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hx : 0 < x) (hτ : 0 < τ)
    (hs_cont : Continuous (Function.uncurry s))
    (hb₁_bound : ∀ u v, |s u v| ≤ b₁ |u|)
    (hb₁_int : IntegrableOn b₁ (Set.Ioi 0))
    (hb₁_anti : AntitoneOn b₁ (Set.Ici 0)) :
    Integrable (fun q : ℝ ↦
      s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
        s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂))) ∧
      |∫ q : ℝ,
        s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
          s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂))| ≤
      (4 * ∫ w in Set.Ioi (0 : ℝ), b₁ w) *
        (b₁ ((x * τ) ^ (1 / z₁) / 2) / (x * τ) ^ (1 / z₁)) := by
  set r := (x * τ) ^ (1 / z₁)
  have hr : 0 < r := Real.rpow_pos_of_pos (mul_pos hx hτ) _
  have hb₁_nn : ∀ u ≥ 0, 0 ≤ b₁ u := fun u hu ↦ by
    have h := le_trans (abs_nonneg (s u 0)) (hb₁_bound u 0)
    rwa [abs_of_nonneg hu] at h
  have hi_sum : Integrable (fun q : ℝ ↦
      b₁ (r / 2) * (b₁ (|q| * r) + b₁ (|1 - q| * r))) :=
    ((integrable_comp_abs_mul' hb₁_int hr).add
      (integrable_comp_abs_one_sub_mul' hb₁_int hr)).const_mul (b₁ (r / 2))
  have hmeas : AEStronglyMeasurable (fun q : ℝ ↦
      s (q * r) (q * (y * τ) ^ (1 / z₂)) *
        s ((1 - q) * r) ((1 - q) * (y * τ) ^ (1 / z₂))) volume :=
    ((memInner_cont_meas hz₁ hz₂ hs_cont).comp
      (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable
  have hpt : ∀ q : ℝ,
      ‖s (q * r) (q * (y * τ) ^ (1 / z₂)) *
        s ((1 - q) * r) ((1 - q) * (y * τ) ^ (1 / z₂))‖ ≤
      b₁ (r / 2) * (b₁ (|q| * r) + b₁ (|1 - q| * r)) := by
    intro q
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := hb₁_bound (q * r) (q * (y * τ) ^ (1 / z₂))
    have h2 := hb₁_bound ((1 - q) * r) ((1 - q) * (y * τ) ^ (1 / z₂))
    rw [abs_mul, abs_of_pos hr] at h1 h2
    calc |s (q * r) _| * |s ((1 - q) * r) _|
        ≤ b₁ (|q| * r) * b₁ (|1 - q| * r) :=
          mul_le_mul h1 h2 (abs_nonneg _) (hb₁_nn _ (mul_nonneg (abs_nonneg q) hr.le))
      _ ≤ b₁ (r / 2) * (b₁ (|q| * r) + b₁ (|1 - q| * r)) :=
          antitone_abs_mul_le' hb₁_nn hb₁_anti hr q
  have hint : Integrable (fun q : ℝ ↦
      s (q * r) (q * (y * τ) ^ (1 / z₂)) *
        s ((1 - q) * r) ((1 - q) * (y * τ) ^ (1 / z₂))) :=
    hi_sum.mono hmeas (Eventually.of_forall fun q ↦ by
      have hnn : 0 ≤ b₁ (r / 2) * (b₁ (|q| * r) + b₁ (|1 - q| * r)) :=
        mul_nonneg (hb₁_nn _ (div_nonneg hr.le two_pos.le))
          (add_nonneg (hb₁_nn _ (mul_nonneg (abs_nonneg q) hr.le))
            (hb₁_nn _ (mul_nonneg (abs_nonneg (1 - q)) hr.le)))
      simpa only [Real.norm_eq_abs, abs_of_nonneg hnn] using hpt q)
  refine ⟨hint, ?_⟩
  have hle_int := MeasureTheory.norm_integral_le_of_norm_le hi_sum (Eventually.of_forall hpt)
  rw [Real.norm_eq_abs] at hle_int
  have h_eval : (∫ q : ℝ, b₁ (r / 2) * (b₁ (|q| * r) + b₁ (|1 - q| * r))) =
      (4 * ∫ w in Set.Ioi (0 : ℝ), b₁ w) * (b₁ (r / 2) / r) := by
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add (integrable_comp_abs_mul' hb₁_int hr)
        (integrable_comp_abs_one_sub_mul' hb₁_int hr),
      integral_comp_abs_mul' b₁ hr, integral_comp_abs_one_sub_mul' b₁ hr]
    ring
  exact hle_int.trans_eq h_eval

private lemma integrableOn_exp_neg_mul_rpow_div' {x z : ℝ} (hx : 0 < x) (hz : 1 < z) :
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

/-- Upper bound on $|\tilde{m}^\ast(x, y)|$ when $1 < z_1$ and $|s(u, v)| \le \min(M, b_1(|u|))$
with $b_1 \in L^1(0, \infty)$: $\tilde{m}^\ast(x, y) = O(x^{-1/z_1})$. -/
theorem abs_mTildeStar_le_left {z₁ z₂ x y M : ℝ} {s : ℝ → ℝ → ℝ} {b₁ : ℝ → ℝ}
    (hz₁ : 1 < z₁) (hx : 0 < x)
    (hM : ∀ u v, |s u v| ≤ M) (hb₁_bound : ∀ u v, |s u v| ≤ b₁ |u|)
    (hb₁_int : IntegrableOn b₁ (Set.Ioi 0)) :
    |mTildeStar z₁ z₂ s x y| ≤
      (M * (∫ w in Set.Ioi (0 : ℝ), b₁ w) / Real.pi) *
        (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) / (x * τ) ^ (1 / z₁)) := by
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 0)
  have hb₁_nn : ∀ u ≥ 0, 0 ≤ b₁ u := fun u hu ↦ by
    have h := le_trans (abs_nonneg (s u 0)) (hb₁_bound u 0)
    rwa [abs_of_nonneg hu] at h
  have hb₁_int_nn : 0 ≤ ∫ w in Set.Ioi (0 : ℝ), b₁ w :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun w hw ↦ hb₁_nn w (Set.mem_Ioi.mp hw).le
  set C : ℝ := 2 * M * ∫ w in Set.Ioi (0 : ℝ), b₁ w
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  have hdom : IntegrableOn (fun τ : ℝ ↦ C * (Real.exp (-τ) / (x * τ) ^ (1 / z₁)))
      (Set.Ioi 0) :=
    (integrableOn_exp_neg_mul_rpow_div' hx hz₁).const_mul C
  have hpt : ∀ τ ∈ Set.Ioi (0 : ℝ),
      ‖Real.exp (-τ) * ∫ q : ℝ,
          s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
            s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂))‖ ≤
        C * (Real.exp (-τ) / (x * τ) ^ (1 / z₁)) := by
    intro τ hτ
    have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
    set r := (x * τ) ^ (1 / z₁)
    have hr : 0 < r := Real.rpow_pos_of_pos (mul_pos hx hτpos) _
    have hbd_q : Integrable (fun q : ℝ ↦ M * b₁ (|q| * r)) :=
      (integrable_comp_abs_mul' hb₁_int hr).const_mul M
    have hq_pt : ∀ q : ℝ,
        ‖s (q * r) (q * (y * τ) ^ (1 / z₂)) *
          s ((1 - q) * r) ((1 - q) * (y * τ) ^ (1 / z₂))‖ ≤ M * b₁ (|q| * r) := by
      intro q
      rw [Real.norm_eq_abs, abs_mul, mul_comm M _]
      have h1 := hb₁_bound (q * r) (q * (y * τ) ^ (1 / z₂))
      rw [abs_mul, abs_of_pos hr] at h1
      exact mul_le_mul h1 (hM _ _) (abs_nonneg _) (hb₁_nn _ (mul_nonneg (abs_nonneg q) hr.le))
    have hq_norm := MeasureTheory.norm_integral_le_of_norm_le hbd_q (Eventually.of_forall hq_pt)
    rw [Real.norm_eq_abs, MeasureTheory.integral_const_mul,
      integral_comp_abs_mul' b₁ hr] at hq_norm
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-τ) * |∫ q : ℝ, s (q * r) _ * s ((1 - q) * r) _|
        ≤ Real.exp (-τ) * (M * ((2 / r) * ∫ w in Set.Ioi (0 : ℝ), b₁ w)) :=
          mul_le_mul_of_nonneg_left hq_norm (Real.exp_pos _).le
      _ = C * (Real.exp (-τ) / r) := by dsimp [C]; ring
  rw [mTildeStar_def, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
  have houter := MeasureTheory.norm_integral_le_of_norm_le hdom
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hpt))
  rw [Real.norm_eq_abs, MeasureTheory.integral_const_mul] at houter
  set I₁ : ℝ := ∫ w in Set.Ioi (0 : ℝ), b₁ w
  set I₂ : ℝ := ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) / (x * τ) ^ (1 / z₁)
  calc (1 / (2 * Real.pi)) * |∫ τ in Set.Ioi (0 : ℝ), _|
      ≤ (1 / (2 * Real.pi)) * (C * I₂) := mul_le_mul_of_nonneg_left houter (by positivity)
    _ = (M * I₁ / Real.pi) * I₂ := by
        dsimp [C]
        field_simp [Real.pi_ne_zero]
        ring

/-- Decay $\omega^{-1} \tilde{m}^\ast(l_1 p^{z_1} / \omega, l_2 p^{z_2} / \omega) \to 0$ as
$\omega \to \infty$ when $1 < z_1$ under Proposition 2's $b_1$-envelope. -/
theorem tendsto_inv_mul_mTildeStar_atTop_left {z₁ z₂ l₁ l₂ p M : ℝ}
    {s : ℝ → ℝ → ℝ} {b₁ : ℝ → ℝ}
    (hz₁ : 1 < z₁) (hl₁ : 0 < l₁) (hp : 0 < p)
    (hM : ∀ u v, |s u v| ≤ M) (hb₁_bound : ∀ u v, |s u v| ≤ b₁ |u|)
    (hb₁_int : IntegrableOn b₁ (Set.Ioi 0)) :
    Tendsto
      (fun ω : ℝ ↦ ω⁻¹ * mTildeStar z₁ z₂ s (l₁ * p ^ z₁ / ω) (l₂ * p ^ z₂ / ω))
      atTop (𝓝 0) := by
  have hz₁_pos : 0 < z₁ := zero_lt_one.trans hz₁
  have ha : 0 < l₁ * p ^ z₁ := by positivity
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 0)
  have hb₁_nn : ∀ u ≥ 0, 0 ≤ b₁ u := fun u hu ↦ by
    have h := le_trans (abs_nonneg (s u 0)) (hb₁_bound u 0)
    rwa [abs_of_nonneg hu] at h
  have hb₁_int_nn : 0 ≤ ∫ w in Set.Ioi (0 : ℝ), b₁ w :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun w hw ↦ hb₁_nn w (Set.mem_Ioi.mp hw).le
  set K₀ : ℝ := (M * (∫ w in Set.Ioi (0 : ℝ), b₁ w) / Real.pi) *
    (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) / (l₁ * p ^ z₁ * τ) ^ (1 / z₁))
  have hK₀_nn : 0 ≤ K₀ := by
    have hint_nn :
        0 ≤ ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) / (l₁ * p ^ z₁ * τ) ^ (1 / z₁) :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun τ hτ ↦
        div_nonneg (Real.exp_pos _).le
          (Real.rpow_nonneg (mul_nonneg ha.le (Set.mem_Ioi.mp hτ).le) _)
    dsimp [K₀]
    positivity
  have hbd : ∀ᶠ ω in (atTop : Filter ℝ),
      |ω⁻¹ * mTildeStar z₁ z₂ s (l₁ * p ^ z₁ / ω) (l₂ * p ^ z₂ / ω)| ≤
        K₀ * ω ^ (1 / z₁ - 1) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
    have hx : 0 < l₁ * p ^ z₁ / ω := div_pos ha hω
    have hle := abs_mTildeStar_le_left (z₂ := z₂) (y := l₂ * p ^ z₂ / ω)
      hz₁ hx hM hb₁_bound hb₁_int
    have hrew : (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) / (l₁ * p ^ z₁ / ω * τ) ^ (1 / z₁)) =
        ω ^ (1 / z₁) *
          (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) / (l₁ * p ^ z₁ * τ) ^ (1 / z₁)) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
      have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
      have hpow : (l₁ * p ^ z₁ / ω * τ) ^ (1 / z₁) =
          ω ^ (-(1 / z₁)) * (l₁ * p ^ z₁ * τ) ^ (1 / z₁) := by
        rw [show l₁ * p ^ z₁ / ω * τ = ω⁻¹ * (l₁ * p ^ z₁ * τ) by ring,
          Real.mul_rpow (inv_nonneg.mpr hω.le) (mul_nonneg ha.le hτpos.le),
          ← Real.rpow_neg_one ω, ← Real.rpow_mul hω.le, neg_one_mul]
      rw [hpow, Real.rpow_neg hω.le]
      field_simp [(Real.rpow_pos_of_pos hω (1 / z₁)).ne']
    have hω_pow : ω⁻¹ * ω ^ (1 / z₁) = ω ^ (1 / z₁ - 1) := by
      rw [← Real.rpow_neg_one ω, ← Real.rpow_add hω]
      congr 1
      ring
    rw [abs_mul, abs_of_pos (inv_pos.mpr hω)]
    calc ω⁻¹ * |mTildeStar z₁ z₂ s (l₁ * p ^ z₁ / ω) (l₂ * p ^ z₂ / ω)|
        ≤ ω⁻¹ * ((M * (∫ w in Set.Ioi (0 : ℝ), b₁ w) / Real.pi) *
            (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) / (l₁ * p ^ z₁ / ω * τ) ^ (1 / z₁))) :=
          mul_le_mul_of_nonneg_left hle (inv_pos.mpr hω).le
      _ = K₀ * (ω⁻¹ * ω ^ (1 / z₁)) := by rw [hrew]; dsimp [K₀]; ring
      _ = K₀ * ω ^ (1 / z₁ - 1) := by rw [hω_pow]
  have hexp_pos : 0 < 1 - 1 / z₁ := sub_pos.mpr ((div_lt_one hz₁_pos).mpr hz₁)
  have hlim : Tendsto (fun ω : ℝ ↦ K₀ * ω ^ (1 / z₁ - 1)) atTop (𝓝 0) := by
    simpa only [neg_sub, mul_zero] using
      tendsto_const_nhds.mul (tendsto_rpow_neg_atTop hexp_pos)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun ω ↦ norm_nonneg _) hbd

/-- Symmetry variant of `abs_mTildeStar_le_left` in the second coordinate $y > 0$ when $1 < z_2$. -/
theorem abs_mTildeStar_le_right {z₁ z₂ x y M : ℝ} {s : ℝ → ℝ → ℝ} {b₂ : ℝ → ℝ}
    (hz₂ : 1 < z₂) (hy : 0 < y)
    (hM : ∀ u v, |s u v| ≤ M) (hb₂_bound : ∀ u v, |s u v| ≤ b₂ |v|)
    (hb₂_int : IntegrableOn b₂ (Set.Ioi 0)) :
    |mTildeStar z₁ z₂ s x y| ≤
      (M * (∫ w in Set.Ioi (0 : ℝ), b₂ w) / Real.pi) *
        (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) / (y * τ) ^ (1 / z₂)) := by
  let s' : ℝ → ℝ → ℝ := fun v u ↦ s u v
  have hM' : ∀ v u, |s' v u| ≤ M := fun v u ↦ hM u v
  have hb' : ∀ v u, |s' v u| ≤ b₂ |v| := fun v u ↦ hb₂_bound u v
  have hswap := abs_mTildeStar_le_left (z₁ := z₂) (z₂ := z₁) (x := y) (y := x)
    hz₂ hy hM' hb' hb₂_int
  refine le_trans (le_of_eq ?_) hswap
  simp only [mTildeStar_def, s']

/-- Decay $\omega^{-1} \tilde{m}^\ast(0, l_2 p^{z_2} / \omega) \to 0$ as $\omega \to \infty$ when
$1 < z_2$ under Proposition 2's $b_2$-envelope. -/
theorem tendsto_inv_mul_mTildeStar_atTop_right {z₁ z₂ l₂ p M : ℝ}
    {s : ℝ → ℝ → ℝ} {b₂ : ℝ → ℝ}
    (hz₂ : 1 < z₂) (hl₂ : 0 < l₂) (hp : 0 < p)
    (hM : ∀ u v, |s u v| ≤ M) (hb₂_bound : ∀ u v, |s u v| ≤ b₂ |v|)
    (hb₂_int : IntegrableOn b₂ (Set.Ioi 0)) :
    Tendsto
      (fun ω : ℝ ↦ ω⁻¹ * mTildeStar z₁ z₂ s 0 (l₂ * p ^ z₂ / ω))
      atTop (𝓝 0) := by
  let s' : ℝ → ℝ → ℝ := fun v u ↦ s u v
  have hM' : ∀ v u, |s' v u| ≤ M := fun v u ↦ hM u v
  have hb' : ∀ v u, |s' v u| ≤ b₂ |v| := fun v u ↦ hb₂_bound u v
  have hlim := tendsto_inv_mul_mTildeStar_atTop_left
    (z₁ := z₂) (z₂ := z₁) (l₁ := l₂) (l₂ := 0) (p := p) hz₂ hl₂ hp hM' hb' hb₂_int
  refine hlim.congr' (Eventually.of_forall fun ω ↦ ?_)
  simp only [zero_mul, zero_div, mTildeStar_def, s']

end MCTIntegralEquations

end Papers.arxiv_2306_14825

end

end
