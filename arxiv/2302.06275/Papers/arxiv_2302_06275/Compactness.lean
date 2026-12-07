module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaywan Chung, Yong-Jung Kim, Min-Gi Lee,
   "Random walk with heterogeneous sojourn time", arXiv:2302.06275 (v1),
   https://arxiv.org/abs/2302.06275, DOI: https://doi.org/10.1007/s10884-025-10409-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06275.InterfaceAnalysis
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Function.L1Space.Dual
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Compactness of Continuum Interpolations

Sequential compactness (`Proposition 3.1`) and convergence of the lower-regularity
interpolations (`Corollary 3.1`) for Section 3.1 of Jaywan Chung, Yong-Jung Kim,
and Min-Gi Lee, *Random walk with heterogeneous sojourn time*
(`SojournTime_arxiv.tex`).

## Main declarations

- `exists_subseq_compactness` (`Proposition 3.1`): extracts a subsequence
  `w^{\varepsilon_{\varphi(k)}}` converging locally uniformly on `[0, \infty) \times \mathbb{R}` to
  a bounded globally Lipschitz limit `w \in C^{0,1}([0, \infty) \times \mathbb{R})`, together with
  weak-$*$ convergence in `L^\infty((0, \infty) \times \mathbb{R})` of
  `\partial_y w^{\varepsilon_{\varphi(k)}}` to the weak spatial derivative `w_y`.
- `tendsto_interpW123_compact` and `tendsto_interpDerivYW3_weakStar`
  (`Corollary 3.1`): along the same subsequence, `w_1^{\varepsilon_{\varphi(k)}}`,
  `w_2^{\varepsilon_{\varphi(k)}}`, and `w_3^{\varepsilon_{\varphi(k)}}` converge locally uniformly
  to `w`, and `\partial_y w_3^{\varepsilon_{\varphi(k)}}` converges weak-$*$ in
  `L^\infty((0, \infty) \times \mathbb{R})` to `w_y`.
-/

public noncomputable section

open MeasureTheory Set Filter Topology
open scoped Convolution Pointwise

namespace Papers.arxiv_2302_06275

/-! ### Measurability of Piecewise Interpolations and Derivatives -/

private lemma measurable_gridIndexT (ε : ℝ) : Measurable (gridIndexT ε) := by
  have h : gridIndexT ε = fun t ↦ Nat.floor (t / (2 * ε ^ 2)) := funext (gridIndexT_def ε)
  rw [h]
  exact (Nat.measurable_floor (R := ℝ)).comp (measurable_id.div_const _)

private lemma measurable_gridIndexY (ε : ℝ) : Measurable (gridIndexY ε) := by
  have h : gridIndexY ε = fun y ↦ if y < 0 then ⌊y / (2 * ε)⌋ else ⌊y / ε⌋ :=
    funext (gridIndexY_def ε)
  rw [h]
  exact Measurable.ite measurableSet_Iio
    ((Int.measurable_floor (R := ℝ)).comp (measurable_id.div_const _))
    ((Int.measurable_floor (R := ℝ)).comp (measurable_id.div_const _))

private lemma measurable_cellLambda (ε : ℝ) : Measurable (cellLambda ε) := by
  have h : cellLambda ε =
      fun t ↦ (t - gridTime ε (2 * gridIndexT ε t)) / (2 * ε ^ 2) :=
    funext (cellLambda_def ε)
  rw [h]
  exact (measurable_id.sub
    ((measurable_from_nat (f := fun n : ℕ ↦ gridTime ε (2 * n))).comp
      (measurable_gridIndexT ε))).div_const _

private lemma measurable_cellNu (ε : ℝ) : Measurable (cellNu ε) := by
  have h : cellNu ε =
      fun y ↦ (y - gridY ε (gridIndexY ε y)) /
        (gridY ε (gridIndexY ε y + 1) - gridY ε (gridIndexY ε y)) :=
    funext (cellNu_def ε)
  rw [h]
  exact (measurable_id.sub
      ((measurable_of_countable (fun j : ℤ ↦ gridY ε j)).comp (measurable_gridIndexY ε))).div
    ((measurable_of_countable (fun j : ℤ ↦ gridY ε (j + 1) - gridY ε j)).comp
      (measurable_gridIndexY ε))

private lemma measurable_gridCell (ε : ℝ) (f : ℕ → ℤ → ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ f (gridIndexT ε p.1) (gridIndexY ε p.2)) :=
  (measurable_of_countable (fun q : ℕ × ℤ ↦ f q.1 q.2)).comp
    ((measurable_gridIndexT ε).comp measurable_fst |>.prodMk
      ((measurable_gridIndexY ε).comp measurable_snd))

private lemma measurable_interpW3 (w₀ : ℝ → ℝ) (ε : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ interpW3 w₀ ε p.1 p.2) := by
  have h : (fun p : ℝ × ℝ ↦ interpW3 w₀ ε p.1 p.2) =
      fun p ↦ cellNu ε p.2 * discreteW w₀ ε (gridIndexT ε p.1) (gridIndexY ε p.2 + 1) +
        (1 - cellNu ε p.2) * discreteW w₀ ε (gridIndexT ε p.1) (gridIndexY ε p.2) := by
    ext p
    exact interpW3_def w₀ ε p.1 p.2
  rw [h]
  exact (((measurable_cellNu ε).comp measurable_snd).mul
      (measurable_gridCell ε fun ℓ j ↦ discreteW w₀ ε ℓ (j + 1))).add
    ((measurable_const.sub ((measurable_cellNu ε).comp measurable_snd)).mul
      (measurable_gridCell ε fun ℓ j ↦ discreteW w₀ ε ℓ j))

private lemma measurable_interpW (w₀ : ℝ → ℝ) (ε : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ interpW w₀ ε p.1 p.2) := by
  have h : (fun p : ℝ × ℝ ↦ interpW w₀ ε p.1 p.2) =
      fun p ↦
        cellLambda ε p.1 * cellNu ε p.2 *
            discreteW w₀ ε (gridIndexT ε p.1 + 1) (gridIndexY ε p.2 + 1) +
          cellLambda ε p.1 * (1 - cellNu ε p.2) *
            discreteW w₀ ε (gridIndexT ε p.1 + 1) (gridIndexY ε p.2) +
          (1 - cellLambda ε p.1) * cellNu ε p.2 *
            discreteW w₀ ε (gridIndexT ε p.1) (gridIndexY ε p.2 + 1) +
          (1 - cellLambda ε p.1) * (1 - cellNu ε p.2) *
            discreteW w₀ ε (gridIndexT ε p.1) (gridIndexY ε p.2) := by
    ext p
    exact interpW_def w₀ ε p.1 p.2
  rw [h]
  have hlam : Measurable (fun p : ℝ × ℝ ↦ cellLambda ε p.1) :=
    (measurable_cellLambda ε).comp measurable_fst
  have hnu : Measurable (fun p : ℝ × ℝ ↦ cellNu ε p.2) :=
    (measurable_cellNu ε).comp measurable_snd
  exact (((((hlam.mul hnu).mul
      (measurable_gridCell ε fun ℓ j ↦ discreteW w₀ ε (ℓ + 1) (j + 1))).add
    ((hlam.mul (measurable_const.sub hnu)).mul
      (measurable_gridCell ε fun ℓ j ↦ discreteW w₀ ε (ℓ + 1) j))).add
    (((measurable_const.sub hlam).mul hnu).mul
      (measurable_gridCell ε fun ℓ j ↦ discreteW w₀ ε ℓ (j + 1)))).add
    (((measurable_const.sub hlam).mul (measurable_const.sub hnu)).mul
      (measurable_gridCell ε fun ℓ j ↦ discreteW w₀ ε ℓ j)))

private lemma measurable_interpDerivYW3 (w₀ : ℝ → ℝ) (ε : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ interpDerivYW3 w₀ ε p.1 p.2) := by
  have h : (fun p : ℝ × ℝ ↦ interpDerivYW3 w₀ ε p.1 p.2) =
      fun p ↦ diffQuotL w₀ ε (gridIndexT ε p.1) (gridIndexY ε p.2) := by
    ext p
    exact interpDerivYW3_def w₀ ε p.1 p.2
  rw [h]
  exact measurable_gridCell ε fun ℓ j ↦ diffQuotL w₀ ε ℓ j

private lemma measurable_interpDerivYW (w₀ : ℝ → ℝ) (ε : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ interpDerivYW w₀ ε p.1 p.2) := by
  have h : (fun p : ℝ × ℝ ↦ interpDerivYW w₀ ε p.1 p.2) =
      fun p ↦ cellLambda ε p.1 * diffQuotL w₀ ε (gridIndexT ε p.1 + 1) (gridIndexY ε p.2) +
        (1 - cellLambda ε p.1) * diffQuotL w₀ ε (gridIndexT ε p.1) (gridIndexY ε p.2) := by
    ext p
    exact interpDerivYW_def w₀ ε p.1 p.2
  rw [h]
  exact (((measurable_cellLambda ε).comp measurable_fst).mul
      (measurable_gridCell ε fun ℓ j ↦ diffQuotL w₀ ε (ℓ + 1) j)).add
    ((measurable_const.sub ((measurable_cellLambda ε).comp measurable_fst)).mul
      (measurable_gridCell ε fun ℓ j ↦ diffQuotL w₀ ε ℓ j))

/-! ### Spatial Integration by Parts on `(0, \infty) \times \mathbb{R}` -/

private lemma intervalIntegral_mul_eq_neg_of_ftc {f g F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_int : IntervalIntegrable f volume a b)
    (hF : ∀ x ∈ Icc a b, ∫ y in a..x, f y = F x - F a)
    (hg : ContDiff ℝ 1 g) (hga : g a = 0) (hgb : g b = 0) :
    ∫ y in a..b, f y * g y = - ∫ y in a..b, F y * deriv g y := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  have hg_diff : ∀ x, DifferentiableAt ℝ g x := fun x ↦
    (hg.differentiable one_ne_zero).differentiableAt
  have hdg_cont : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hg_rep : ∀ y ∈ Ioc a b, g y = - ∫ u in Ioc a b, (Ioi y).indicator (deriv g) u := by
    intro y hy
    have hftc := intervalIntegral.integral_deriv_eq_sub (a := y) (b := b)
      (fun x _ ↦ hg_diff x) (hdg_cont.intervalIntegrable y b)
    rw [hgb, zero_sub, intervalIntegral.integral_of_le hy.2] at hftc
    have hset : Ioc a b ∩ Ioi y = Ioc y b := by
      ext u
      simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hy.1.trans h.1, h.2⟩, h.1⟩⟩
    rw [setIntegral_indicator measurableSet_Ioi, hset, hftc, neg_neg]
  have h_eq1 : ∫ y in Ioc a b, f y * g y =
      - ∫ y in Ioc a b, ∫ u in Ioc a b, (if y < u then f y * deriv g u else 0) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    rw [hg_rep y hy, mul_neg, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    by_cases hyu : y < u <;> simp [hyu]
  let μI : Measure ℝ := volume.restrict (Ioc a b)
  have hf_μI : Integrable f μI := hf_int.1
  have hdg_μI : Integrable (deriv g) μI := hdg_cont.integrableOn_Ioc
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ if p.1 < p.2 then f p.1 * deriv g p.2 else 0)
      (μI.prod μI) := by
    refine ((hf_μI.norm.mul_prod hdg_μI.norm).mono' ?_ ?_)
    · have hind : (fun p : ℝ × ℝ ↦ if p.1 < p.2 then f p.1 * deriv g p.2 else 0) =
          {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p ↦ f p.1 * deriv g p.2) := by
        ext p
        by_cases hlt : p.1 < p.2 <;> simp [hlt]
      rw [hind]
      exact ((hf_μI.aestronglyMeasurable.comp_fst).mul
        (hdg_μI.aestronglyMeasurable.comp_snd)).indicator
          (measurableSet_lt measurable_fst measurable_snd)
    · refine Eventually.of_forall fun p ↦ ?_
      by_cases hlt : p.1 < p.2
      · simp only [hlt, ↓reduceIte, Real.norm_eq_abs, abs_mul, le_rfl]
      · simp only [hlt, ↓reduceIte, norm_zero]
        positivity
  have hswap : ∫ y in Ioc a b, ∫ u in Ioc a b, (if y < u then f y * deriv g u else 0) =
      ∫ u in Ioc a b, ∫ y in Ioc a b, (if y < u then f y * deriv g u else 0) :=
    integral_integral_swap hprod_int
  have h_inner : ∀ u ∈ Ioc a b,
      (∫ y in Ioc a b, (if y < u then f y * deriv g u else 0)) = (F u - F a) * deriv g u := by
    intro u hu
    have hset : Ioc a b ∩ Iio u = Ioo a u := by
      ext y
      simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.le.trans hu.2⟩, h.2⟩⟩
    have h_ind : (fun y ↦ if y < u then f y * deriv g u else 0) =
        (Iio u).indicator (fun y ↦ f y * deriv g u) := by
      ext y
      by_cases hyu : y < u <;> simp [hyu]
    rw [h_ind, setIntegral_indicator measurableSet_Iio, hset, ← integral_Ioc_eq_integral_Ioo,
      integral_mul_const, ← intervalIntegral.integral_of_le hu.1.le, hF u ⟨hu.1.le, hu.2⟩]
  have h_eq2 : ∫ u in Ioc a b, ∫ y in Ioc a b, (if y < u then f y * deriv g u else 0) =
      ∫ u in Ioc a b, F u * deriv g u := by
    calc
      ∫ u in Ioc a b, ∫ y in Ioc a b, (if y < u then f y * deriv g u else 0)
        = ∫ u in Ioc a b, (F u - F a) * deriv g u :=
          setIntegral_congr_fun measurableSet_Ioc h_inner
      _ = ∫ u in Ioc a b, (F u * deriv g u - F a * deriv g u) := by
          refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
          ring
      _ = (∫ u in Ioc a b, F u * deriv g u) - ∫ u in Ioc a b, F a * deriv g u := by
          refine integral_sub ?_ (hdg_μI.const_mul _)
          have hf_Icc : IntegrableOn f (uIcc a b) volume := by
            rw [uIcc_of_le hab, integrableOn_Icc_iff_integrableOn_Ioc]
            exact hf_int.1
          have hprim_cont : ContinuousOn (fun z ↦ ∫ y in a..z, f y) (Icc a b) := by
            rw [← uIcc_of_le hab]
            exact intervalIntegral.continuousOn_primitive_interval hf_Icc
          have hF_cont : ContinuousOn F (Icc a b) := by
            refine (hprim_cont.add (continuousOn_const (c := F a))).congr fun z hz ↦ ?_
            dsimp
            rw [hF z hz]
            ring
          exact (hF_cont.mul hdg_cont.continuousOn).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      _ = ∫ u in Ioc a b, F u * deriv g u := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le hab (f := deriv g),
            intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hg_diff x)
              (hdg_cont.intervalIntegrable a b), hgb, hga, sub_self, mul_zero, sub_zero]
  rw [h_eq1, hswap, h_eq2]

private lemma integral_mul_eq_neg_integral_deriv_y {F F_y : ℝ → ℝ → ℝ}
    (hF_meas : Measurable (fun p : ℝ × ℝ ↦ F p.1 p.2))
    (hFy_meas : Measurable (fun p : ℝ × ℝ ↦ F_y p.1 p.2))
    {M₀ M₁ : ℝ} (hF_bdd : ∀ t > 0, ∀ y : ℝ, |F t y| ≤ M₀)
    (hFy_bdd : ∀ t > 0, ∀ y : ℝ, |F_y t y| ≤ M₁)
    (h_ftc : ∀ t > 0, ∀ a b : ℝ, ∫ y in a..b, F_y t y = F t b - F t a)
    {ϕ : ℝ → ℝ → ℝ} (hϕ_diff : ContDiff ℝ 1 (Function.uncurry ϕ))
    (hϕ_supp : HasCompactSupport (Function.uncurry ϕ)) :
    ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), F_y p.1 p.2 * ϕ p.1 p.2 =
      - ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), F p.1 p.2 * deriv (ϕ p.1) p.2 := by
  obtain ⟨R, hR_pos, hR_sub⟩ :
      ∃ R : ℝ, 0 < R ∧ tsupport (Function.uncurry ϕ) ⊆ Metric.closedBall 0 R := by
    obtain ⟨R, hR⟩ := hϕ_supp.isBounded.subset_closedBall 0
    exact ⟨max R 1, by positivity, hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
  let B : ℝ := R + 1
  have hB_pos : 0 < B := by positivity
  have hϕ_zero : ∀ t y : ℝ, (R < |t| ∨ R < |y|) → ϕ t y = 0 := by
    intro t y hty
    have hnot : (t, y) ∉ tsupport (Function.uncurry ϕ) := by
      intro hmem
      have hdist := Metric.mem_closedBall.mp (hR_sub hmem)
      simp only [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero] at hdist
      rcases hty with ht | hy
      · linarith [le_max_left |t| |y|]
      · linarith [le_max_right |t| |y|]
    change Function.uncurry ϕ (t, y) = 0
    exact image_eq_zero_of_notMem_tsupport hnot
  have hdϕ_zero : ∀ t y : ℝ, (B ≤ |t| ∨ B ≤ |y|) → deriv (ϕ t) y = 0 := by
    intro t y hty
    rcases hty with ht | hy
    · have hconst : ϕ t = fun _ ↦ (0 : ℝ) := funext fun z ↦
        hϕ_zero t z (Or.inl (by dsimp [B] at ht; linarith))
      rw [hconst, deriv_const]
    · have hnhds : ϕ t =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds y (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hz
        have hzR : R < |z| := by
          have htri := abs_sub_abs_le_abs_sub y z
          dsimp [B] at hy
          linarith [hz, htri]
        exact hϕ_zero t z (Or.inr hzR)
      rw [hnhds.deriv_eq, deriv_const]
  have hdϕ_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (ϕ p.1) p.2) := by
    have hfderiv : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry ϕ) p) :=
      hϕ_diff.continuous_fderiv one_ne_zero
    have heq : (fun p : ℝ × ℝ ↦ deriv (ϕ p.1) p.2) =
        fun p ↦ fderiv ℝ (Function.uncurry ϕ) p (0, 1) := by
      ext p
      have h1 : HasFDerivAt (Function.uncurry ϕ) (fderiv ℝ (Function.uncurry ϕ) p) p :=
        (hϕ_diff.differentiable one_ne_zero).differentiableAt.hasFDerivAt
      have h2 : HasDerivAt (fun y : ℝ ↦ (p.1, y)) (0, 1) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      exact (h1.comp_hasDerivAt p.2 h2).deriv
    rw [heq]
    exact hfderiv.clm_apply continuous_const
  have hdϕ_supp : HasCompactSupport (fun p : ℝ × ℝ ↦ deriv (ϕ p.1) p.2) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ) B) fun p hp ↦ ?_
    simp only [Metric.mem_closedBall, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq,
      sub_zero, not_le] at hp
    rcases lt_max_iff.mp hp with hp1 | hp2
    · exact hdϕ_zero p.1 p.2 (Or.inl hp1.le)
    · exact hdϕ_zero p.1 p.2 (Or.inr hp2.le)
  have h1d : ∀ t > 0, ∫ y : ℝ, F_y t y * ϕ t y = - ∫ y : ℝ, F t y * deriv (ϕ t) y := by
    intro t ht
    have hsupp1 : ∫ y : ℝ, F_y t y * ϕ t y = ∫ y in (-B)..B, F_y t y * ϕ t y := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hy
      have hyB : B ≤ |y| := by
        rcases hy with h1 | h2
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hyR : R < |y| := by
        dsimp [B] at hyB
        linarith
      simp only [hϕ_zero t y (Or.inr hyR), mul_zero]
    have hsupp2 : ∫ y : ℝ, F t y * deriv (ϕ t) y = ∫ y in (-B)..B, F t y * deriv (ϕ t) y := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hy
      have hyB : B ≤ |y| := by
        rcases hy with h1 | h2
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      simp only [hdϕ_zero t y (Or.inr hyB), mul_zero]
    rw [hsupp1, hsupp2]
    have hFy_t_meas : Measurable (F_y t) := hFy_meas.comp (measurable_const.prodMk measurable_id)
    have hFy_t_int : IntervalIntegrable (F_y t) volume (-B) B :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
        (Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hFy_t_meas.aestronglyMeasurable
          (M := M₁) (Eventually.of_forall fun y ↦ by
            rw [Real.norm_eq_abs]; exact hFy_bdd t ht y))
    have hϕt_diff : ContDiff ℝ 1 (ϕ t) :=
      hϕ_diff.comp (contDiff_const.prodMk contDiff_id)
    refine intervalIntegral_mul_eq_neg_of_ftc (by linarith) hFy_t_int
      (fun x _ ↦ h_ftc t ht (-B) x) hϕt_diff ?_ ?_
    · exact hϕ_zero t (-B) (Or.inr (by rw [abs_neg, abs_of_pos hB_pos]; dsimp [B]; linarith))
    · exact hϕ_zero t B (Or.inr (by rw [abs_of_pos hB_pos]; dsimp [B]; linarith))
  have hint1 : IntegrableOn (fun p : ℝ × ℝ ↦ F_y p.1 p.2 * ϕ p.1 p.2)
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) volume := by
    have hϕ_int : IntegrableOn (Function.uncurry ϕ) (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) volume :=
      (hϕ_diff.continuous.integrable_of_hasCompactSupport hϕ_supp).integrableOn
    refine hϕ_int.bdd_mul (c := M₁) (hFy_meas.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp
    rw [Real.norm_eq_abs]
    exact hFy_bdd p.1 hp.1 p.2
  have hint2 : IntegrableOn (fun p : ℝ × ℝ ↦ F p.1 p.2 * deriv (ϕ p.1) p.2)
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) volume := by
    have hdϕ_int : IntegrableOn (fun p : ℝ × ℝ ↦ deriv (ϕ p.1) p.2)
        (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) volume :=
      (hdϕ_cont.integrable_of_hasCompactSupport hdϕ_supp).integrableOn
    refine hdϕ_int.bdd_mul (c := M₀) (hF_meas.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp
    rw [Real.norm_eq_abs]
    exact hF_bdd p.1 hp.1 p.2
  rw [Measure.volume_eq_prod] at hint1 hint2 ⊢
  rw [setIntegral_prod _ hint1, setIntegral_prod _ hint2, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  simpa using h1d t ht

/-! ### Smooth Compactly Supported Density in `L^1((0, \infty) \times \mathbb{R})` -/

private def mollifier2D (δ : ℝ) (hδ : 0 < δ) : ℝ × ℝ → ℝ :=
  let ρ₁ : ContDiffBump (0 : ℝ) :=
    { rIn := δ / 2
      rOut := δ
      rIn_pos := half_pos hδ
      rIn_lt_rOut := half_lt_self hδ }
  fun p ↦ ρ₁.normed volume p.1 * ρ₁.normed volume p.2

private lemma mollifier2D_eq_zero {δ : ℝ} (hδ : 0 < δ) {p : ℝ × ℝ} (hp : δ ≤ dist p 0) :
    mollifier2D δ hδ p = 0 := by
  let ρ₁ : ContDiffBump (0 : ℝ) :=
    { rIn := δ / 2
      rOut := δ
      rIn_pos := half_pos hδ
      rIn_lt_rOut := half_lt_self hδ }
  have hρ₁_zero : ∀ x : ℝ, δ ≤ |x| → ρ₁.normed volume x = 0 := by
    intro x hx
    have hx_not : x ∉ Function.support (ρ₁ : ℝ → ℝ) := by
      rw [ρ₁.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero, not_lt]
      exact hx
    rw [ContDiffBump.normed_def, Function.notMem_support.mp hx_not, zero_div]
  simp only [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero, le_max_iff] at hp
  change ρ₁.normed volume p.1 * ρ₁.normed volume p.2 = 0
  rcases hp with hp1 | hp2
  · simp only [hρ₁_zero p.1 hp1, zero_mul]
  · simp only [hρ₁_zero p.2 hp2, mul_zero]

private lemma hasCompactSupport_mollifier2D {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (mollifier2D δ hδ) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ) δ) fun _ hp ↦
    mollifier2D_eq_zero hδ (not_le.mp (mt Metric.mem_closedBall.mpr hp)).le

private lemma contDiff_mollifier2D {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 1 (mollifier2D δ hδ) := by
  let ρ₁ : ContDiffBump (0 : ℝ) :=
    { rIn := δ / 2
      rOut := δ
      rIn_pos := half_pos hδ
      rIn_lt_rOut := half_lt_self hδ }
  exact ((ρ₁.contDiff_normed (n := 1)).comp contDiff_fst).mul
    ((ρ₁.contDiff_normed (n := 1)).comp contDiff_snd)

private lemma mollifier2D_nonneg {δ : ℝ} (hδ : 0 < δ) (p : ℝ × ℝ) :
    0 ≤ mollifier2D δ hδ p := by
  let ρ₁ : ContDiffBump (0 : ℝ) :=
    { rIn := δ / 2
      rOut := δ
      rIn_pos := half_pos hδ
      rIn_lt_rOut := half_lt_self hδ }
  exact mul_nonneg (ρ₁.nonneg_normed p.1) (ρ₁.nonneg_normed p.2)

private lemma integral_mollifier2D {δ : ℝ} (hδ : 0 < δ) :
    ∫ p : ℝ × ℝ, mollifier2D δ hδ p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) = 1 := by
  let ρ₁ : ContDiffBump (0 : ℝ) :=
    { rIn := δ / 2
      rOut := δ
      rIn_pos := half_pos hδ
      rIn_lt_rOut := half_lt_self hδ }
  change ∫ p : ℝ × ℝ, ρ₁.normed volume p.1 * ρ₁.normed volume p.2
    ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) = 1
  rw [integral_prod_mul, ρ₁.integral_normed, mul_one]

private lemma mollify2D_convolution_sub_le {g₁ : ℝ × ℝ → ℝ} (hg₁_cont : Continuous g₁)
    {δ η : ℝ} (hδ : 0 < δ) (p₀ : ℝ × ℝ)
    (hmod : ∀ t : ℝ × ℝ, dist t 0 < δ → |g₁ p₀ - g₁ (p₀ - t)| ≤ η) :
    |g₁ p₀ - ((mollifier2D δ hδ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
      (volume : Measure ℝ).prod (volume : Measure ℝ)] g₁) p₀| ≤ η := by
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let φ₂ : ℝ × ℝ → ℝ := mollifier2D δ hδ
  have hφ₂_supp : HasCompactSupport φ₂ := hasCompactSupport_mollifier2D hδ
  have hφ₂_diff : ContDiff ℝ 1 φ₂ := contDiff_mollifier2D hδ
  have hφ₂_int : ∫ p : ℝ × ℝ, φ₂ p ∂μ = 1 := integral_mollifier2D hδ
  have hg₁_int_prod : Integrable (fun t : ℝ × ℝ ↦ φ₂ t * g₁ (p₀ - t)) μ :=
    ((hφ₂_diff.continuous.mul
      (hg₁_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      hφ₂_supp.mul_right (μ := μ))
  have hg₁_const_int : Integrable (fun t : ℝ × ℝ ↦ φ₂ t * g₁ p₀) μ :=
    ((hφ₂_diff.continuous.integrable_of_hasCompactSupport hφ₂_supp (μ := μ)).mul_const _)
  have hdiff_eq :
      g₁ p₀ - (φ₂ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g₁) p₀ =
        ∫ t : ℝ × ℝ, φ₂ t * (g₁ p₀ - g₁ (p₀ - t)) ∂μ := by
    have h1 : g₁ p₀ = ∫ t : ℝ × ℝ, φ₂ t * g₁ p₀ ∂μ := by
      symm
      rw [integral_mul_const, hφ₂_int, one_mul]
    have h2 : (φ₂ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g₁) p₀ =
        ∫ t : ℝ × ℝ, φ₂ t * g₁ (p₀ - t) ∂μ := by
      rw [convolution_def]
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    conv_lhs => rw [h1, h2]
    rw [← integral_sub hg₁_const_int hg₁_int_prod]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    ring
  rw [hdiff_eq]
  have habs_le := norm_integral_le_integral_norm (μ := μ)
    (fun t : ℝ × ℝ ↦ φ₂ t * (g₁ p₀ - g₁ (p₀ - t)))
  rw [Real.norm_eq_abs] at habs_le
  calc
    |∫ t : ℝ × ℝ, φ₂ t * (g₁ p₀ - g₁ (p₀ - t)) ∂μ|
      ≤ ∫ t : ℝ × ℝ, ‖φ₂ t * (g₁ p₀ - g₁ (p₀ - t))‖ ∂μ := habs_le
    _ ≤ ∫ t : ℝ × ℝ, φ₂ t * η ∂μ := by
        refine integral_mono (hg₁_const_int.sub hg₁_int_prod |>.congr
          (Eventually.of_forall fun t ↦ by dsimp; ring)).norm
          ((hφ₂_diff.continuous.integrable_of_hasCompactSupport hφ₂_supp (μ := μ)).mul_const _)
          fun t ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollifier2D_nonneg hδ t)]
        by_cases ht : δ ≤ dist t 0
        · simp only [φ₂, mollifier2D_eq_zero hδ ht, zero_mul, le_rfl]
        · exact mul_le_mul_of_nonneg_left (hmod t (not_le.mp ht)) (mollifier2D_nonneg hδ t)
    _ = η * ∫ t : ℝ × ℝ, φ₂ t ∂μ := by
        rw [integral_mul_const, mul_comm]
    _ = η := by rw [hφ₂_int, mul_one]

private lemma exists_contDiff_hasCompactSupport_integral_sub_le_of_continuous
    {g₁ : ℝ × ℝ → ℝ} (hg₁_cont : Continuous g₁) (hg₁_supp : HasCompactSupport g₁)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧
      ∫ p : ℝ × ℝ, |g₁ p - ψ p| ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) ≤ ε := by
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let K : Set (ℝ × ℝ) := Metric.closedBall 0 1 + tsupport g₁
  have hK_comp : IsCompact K := (isCompact_closedBall (0 : ℝ × ℝ) 1).add hg₁_supp
  let M : ℝ := μ.real K + 1
  have hM_pos : 0 < M := by positivity
  have hg₁_ucont : UniformContinuous g₁ :=
    hg₁_supp.uniformContinuous_of_continuous hg₁_cont
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuous_iff.mp hg₁_ucont (ε / M) (by positivity)
  let δ : ℝ := min (δ₀ / 2) 1
  have hδ_pos : 0 < δ := by positivity
  set φ₂ : ℝ × ℝ → ℝ := mollifier2D δ hδ_pos with hφ₂_def
  have hφ₂_supp : HasCompactSupport φ₂ := by
    rw [hφ₂_def]
    exact hasCompactSupport_mollifier2D hδ_pos
  have hφ₂_diff : ContDiff ℝ 1 φ₂ := by
    rw [hφ₂_def]
    exact contDiff_mollifier2D hδ_pos
  set ψ : ℝ × ℝ → ℝ := φ₂ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g₁ with hψ_def
  have hψ_diff : ContDiff ℝ 1 ψ := by
    rw [hψ_def]
    exact hφ₂_supp.contDiff_convolution_left (L := ContinuousLinearMap.lsmul ℝ ℝ) (n := 1) hφ₂_diff
      (hg₁_cont.locallyIntegrable (μ := μ))
  have h_outside : ∀ p ∉ K, g₁ p = 0 ∧ ψ p = 0 := by
    intro p hp
    have hg₁_pt : ∀ t : ℝ × ℝ, dist t 0 < δ → g₁ (p - t) = 0 := by
      intro t ht
      have hnot : p - t ∉ tsupport g₁ := by
        intro hmem
        apply hp
        refine ⟨t, ?_, p - t, hmem, add_sub_cancel t p⟩
        rw [Metric.mem_closedBall]
        exact ht.le.trans (min_le_right _ _)
      exact image_eq_zero_of_notMem_tsupport hnot
    refine ⟨?_, ?_⟩
    · simpa using hg₁_pt 0 (by simpa using hδ_pos)
    · rw [hψ_def, convolution_def]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ ?_)
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, Pi.zero_apply]
      by_cases ht : δ ≤ dist t 0
      · simp only [hφ₂_def, mollifier2D_eq_zero hδ_pos ht, zero_mul]
      · simp only [hg₁_pt t (not_le.mp ht), mul_zero]
  have hψ_supp : HasCompactSupport ψ :=
    HasCompactSupport.intro hK_comp fun p hp ↦ (h_outside p hp).2
  have hψ_cont : Continuous ψ := hψ_diff.continuous
  refine ⟨ψ, hψ_diff, hψ_supp, ?_⟩
  have h_inside : ∀ p : ℝ × ℝ, |g₁ p - ψ p| ≤ ε / M := by
    intro p
    rw [hψ_def, hφ₂_def]
    refine mollify2D_convolution_sub_le hg₁_cont hδ_pos p fun t ht ↦ ?_
    have hdist : dist p (p - t) < δ₀ := by
      rw [dist_self_sub_right, ← dist_zero_right]
      have h2 : δ ≤ δ₀ / 2 := min_le_left _ _
      linarith
    rw [← Real.dist_eq]
    exact (hδ₀ hdist).le
  have h_eq : ∫ p : ℝ × ℝ, |g₁ p - ψ p| ∂μ = ∫ p in K, |g₁ p - ψ p| ∂μ := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ ?_).symm
    simp [h_outside p hp]
  rw [h_eq]
  calc
    ∫ p in K, |g₁ p - ψ p| ∂μ ≤ ∫ _ in K, (ε / M) ∂μ := by
      refine setIntegral_mono_on ?_ (integrableOn_const hK_comp.measure_lt_top.ne)
        hK_comp.measurableSet fun p _ ↦ h_inside p
      exact ((hg₁_cont.sub hψ_cont).norm.integrable_of_hasCompactSupport
        (hg₁_supp.sub hψ_supp).norm (μ := μ)).integrableOn
    _ = (ε / M) * μ.real K := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ (ε / M) * M := by
      gcongr
      dsimp [M]
      linarith
    _ = ε := by field_simp [hM_pos.ne']

private lemma exists_contDiff_hasCompactSupport_setIntegral_sub_le {g : ℝ × ℝ → ℝ}
    (hg : IntegrableOn g (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) volume) {η : ℝ} (hη : 0 < η) :
    ∃ ψ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧
      ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), |g p - ψ p| ≤ η := by
  rw [Measure.volume_eq_prod] at hg ⊢
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let S : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)
  have hS_meas : MeasurableSet S := measurableSet_Ioi.prod MeasurableSet.univ
  let g₀ : ℝ × ℝ → ℝ := S.indicator g
  have hg₀ : Integrable g₀ μ := (integrable_indicator_iff hS_meas).mpr hg
  obtain ⟨g₁, hg₁_supp, hg₁_int_le, hg₁_cont, _⟩ :=
    hg₀.exists_hasCompactSupport_integral_sub_le (half_pos hη)
  obtain ⟨ψ, hψ_diff, hψ_supp, hψ_int⟩ :=
    exists_contDiff_hasCompactSupport_integral_sub_le_of_continuous hg₁_cont hg₁_supp (half_pos hη)
  have hψ_cont : Continuous ψ := hψ_diff.continuous
  refine ⟨ψ, hψ_diff, hψ_supp, ?_⟩
  have h_int_g₀g₁ : ∫ p in S, |g p - g₁ p| ∂μ ≤ η / 2 := by
    have h1 : ∫ p in S, |g p - g₁ p| ∂μ = ∫ p in S, ‖(g₀ - g₁) p‖ ∂μ := by
      refine setIntegral_congr_fun hS_meas fun p hp ↦ ?_
      simp [g₀, hp, Real.norm_eq_abs]
    rw [h1]
    exact (setIntegral_le_integral
      (hg₀.sub (hg₁_cont.integrable_of_hasCompactSupport hg₁_supp (μ := μ))).norm
      (Eventually.of_forall fun _ ↦ norm_nonneg _)).trans hg₁_int_le
  have h_int_g₁ψ_S : ∫ p in S, |g₁ p - ψ p| ∂μ ≤ η / 2 := by
    have h1 : ∫ p in S, |g₁ p - ψ p| ∂μ = ∫ p in S, ‖(g₁ - ψ) p‖ ∂μ := by
      refine setIntegral_congr_fun hS_meas fun p _ ↦ ?_
      simp [Real.norm_eq_abs]
    rw [h1]
    exact (setIntegral_le_integral
      (((hg₁_cont.sub hψ_cont).integrable_of_hasCompactSupport (hg₁_supp.sub hψ_supp)
        (μ := μ))).norm
      (Eventually.of_forall fun _ ↦ norm_nonneg _)).trans hψ_int
  have hg₁_int_S : IntegrableOn g₁ S μ :=
    (hg₁_cont.integrable_of_hasCompactSupport hg₁_supp (μ := μ)).integrableOn
  have hψ_int_S : IntegrableOn ψ S μ :=
    (hψ_cont.integrable_of_hasCompactSupport hψ_supp (μ := μ)).integrableOn
  calc
    ∫ p in S, |g p - ψ p| ∂μ ≤ ∫ p in S, (|g p - g₁ p| + |g₁ p - ψ p|) ∂μ := by
      refine setIntegral_mono_on (hg.sub hψ_int_S).abs
        ((hg.sub hg₁_int_S).abs.add (hg₁_int_S.sub hψ_int_S).abs) hS_meas fun p _ ↦ ?_
      exact abs_sub_le (g p) (g₁ p) (ψ p)
    _ = (∫ p in S, |g p - g₁ p| ∂μ) + ∫ p in S, |g₁ p - ψ p| ∂μ :=
      integral_add (hg.sub hg₁_int_S).abs (hg₁_int_S.sub hψ_int_S).abs
    _ ≤ η / 2 + η / 2 := add_le_add h_int_g₀g₁ h_int_g₁ψ_S
    _ = η := add_halves η

/-! ### Sequential Compactness (`Proposition 3.1`) -/

private def projHalfPlane (p : ℝ × ℝ) : ℝ × ℝ :=
  (max p.1 0, p.2)

private lemma projHalfPlane_mem (p : ℝ × ℝ) :
    projHalfPlane p ∈ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) :=
  ⟨le_max_right _ _, mem_univ _⟩

private lemma projHalfPlane_eq_self {p : ℝ × ℝ}
    (hp : p ∈ Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) :
    projHalfPlane p = p := by
  ext
  · exact max_eq_left hp.1
  · rfl

private lemma lipschitzWith_projHalfPlane : LipschitzWith 1 projHalfPlane := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [NNReal.coe_one, one_mul, Prod.dist_eq, Prod.dist_eq]
  refine max_le ?_ (le_max_right _ _)
  have hmax : |max p.1 0 - max q.1 0| ≤ |p.1 - q.1| := by
    rcases le_total p.1 0 with hp | hp <;> rcases le_total q.1 0 with hq | hq
    · simp [max_eq_right hp, max_eq_right hq]
    · rw [max_eq_right hp, max_eq_left hq, zero_sub, abs_neg, abs_of_nonneg hq,
        abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left hp, max_eq_right hq, sub_zero, abs_of_nonneg hp,
        abs_of_nonneg (by linarith)]
      linarith
    · simp only [max_eq_left hp, max_eq_left hq, le_rfl]
  calc
    dist (projHalfPlane p).1 (projHalfPlane q).1
      = |max p.1 0 - max q.1 0| := Real.dist_eq _ _
    _ ≤ |p.1 - q.1| := hmax
    _ = dist p.1 q.1 := (Real.dist_eq _ _).symm
    _ ≤ max (dist p.1 q.1) (dist p.2 q.2) := le_max_left _ _

private lemma continuous_deriv_y {ϕ : ℝ → ℝ → ℝ} (hϕ_diff : ContDiff ℝ 1 (Function.uncurry ϕ)) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (ϕ p.1) p.2) := by
  have hfderiv : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry ϕ) p) :=
    hϕ_diff.continuous_fderiv one_ne_zero
  have heq : (fun p : ℝ × ℝ ↦ deriv (ϕ p.1) p.2) =
      fun p ↦ fderiv ℝ (Function.uncurry ϕ) p (0, 1) := by
    ext p
    have h1 : HasFDerivAt (Function.uncurry ϕ) (fderiv ℝ (Function.uncurry ϕ) p) p :=
      (hϕ_diff.differentiable one_ne_zero).differentiableAt.hasFDerivAt
    have h2 : HasDerivAt (fun y : ℝ ↦ (p.1, y)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact (h1.comp_hasDerivAt p.2 h2).deriv
  rw [heq]
  exact hfderiv.clm_apply continuous_const

private lemma hasCompactSupport_deriv_y {ϕ : ℝ → ℝ → ℝ}
    (hϕ_supp : HasCompactSupport (Function.uncurry ϕ)) :
    HasCompactSupport (fun p : ℝ × ℝ ↦ deriv (ϕ p.1) p.2) := by
  obtain ⟨R, hR⟩ := hϕ_supp.isBounded.subset_closedBall 0
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ) (max R 1 + 1)) fun p hp ↦ ?_
  simp only [Metric.mem_closedBall, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq,
    sub_zero, not_le] at hp
  have hnhds : ϕ p.1 =ᶠ[𝓝 p.2] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Metric.ball_mem_nhds p.2 (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
    rw [Metric.mem_ball, Real.dist_eq] at hz
    have hnot : (p.1, z) ∉ tsupport (Function.uncurry ϕ) := by
      intro hmem
      have hdist := Metric.mem_closedBall.mp (hR hmem)
      simp only [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero] at hdist
      rcases lt_max_iff.mp hp with hp1 | hp2
      · linarith [le_max_left |p.1| |z|, le_max_left R 1]
      · have hz_abs : max R 1 + 1 / 2 < |z| := by
          have := abs_sub_abs_le_abs_sub p.2 z
          rw [abs_sub_comm z p.2] at hz
          linarith [abs_lt.mp hz]
        linarith [le_max_right |p.1| |z|, le_max_left R 1]
    change Function.uncurry ϕ (p.1, z) = 0
    exact image_eq_zero_of_notMem_tsupport hnot
  rw [hnhds.deriv_eq, deriv_const]

private lemma exists_subseq_weakStar_sigmaFinite {α : Type*} [MeasurableSpace α]
    [MeasurableSpace.CountablyGenerated α] {μ : Measure α} [SigmaFinite μ]
    {u : ℕ → α → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hu_meas : ∀ n, AEStronglyMeasurable (u n) μ)
    (hu_bound : ∀ n, ∀ᵐ x ∂μ, ‖u n x‖ ≤ C) :
    ∃ u₀ : α → ℝ, AEStronglyMeasurable u₀ μ ∧ (∀ᵐ x ∂μ, ‖u₀ x‖ ≤ C) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ψ : α → ℝ, Integrable ψ μ →
        Tendsto (fun k ↦ ∫ x, u (φ k) x * ψ x ∂μ) atTop (𝓝 (∫ x, u₀ x * ψ x ∂μ)) := by
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_meas, hρ₀_lt⟩ :=
    exists_pos_lintegral_lt_of_sigmaFinite μ (ε := 1) one_ne_zero
  let ρ : α → ℝ := fun x ↦ (ρ₀ x : ℝ)
  let d : α → ENNReal := fun x ↦ (ρ₀ x : ENNReal)
  have hd_meas : Measurable d := hρ₀_meas.coe_nnreal_ennreal
  have hν_lt : ∫⁻ x, d x ∂μ ≠ ⊤ := (hρ₀_lt.trans ENNReal.one_lt_top).ne
  let ν : Measure α := μ.withDensity d
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity hν_lt
  have hνμ : ν ≪ μ := withDensity_absolutelyContinuous μ d
  have hμν : μ ≪ ν := withDensity_absolutelyContinuous' hd_meas.aemeasurable
    (ae_of_all _ fun x ↦ ENNReal.coe_ne_zero.mpr (hρ₀_pos x).ne')
  have hu_mem : ∀ n, MemLp (u n) ⊤ ν := fun n ↦
    memLp_top_of_bound ((hu_meas n).mono_ac hνμ) C (hνμ (hu_bound n))
  let g : ℕ → Lp ℝ ⊤ ν := fun n ↦ (hu_mem n).toLp (u n)
  have hg_norm : ∀ n, ‖g n‖ ≤ C := fun n ↦ by
    refine Lp.norm_top_le_of_ae_bound hC ?_
    filter_upwards [(hu_mem n).coeFn_toLp, hνμ (hu_bound n)] with x hgx hux
    rwa [hgx]
  have : Fact (1 ≤ (1 : ENNReal)) := ⟨le_rfl⟩
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  let e := Lp.dualOneEquiv ℝ ν
  let Φ : ℕ → WeakDual ℝ (Lp ℝ 1 ν) := fun n ↦ StrongDual.toWeakDual (e (g n))
  have hΦ_mem : ∀ n, Φ n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ (Lp ℝ 1 ν)) C := fun n ↦ by
    simpa [Φ, e.norm_map] using hg_norm n
  obtain ⟨ψ₀, hψ₀_mem, φ, hφ_mono, hφ_lim⟩ :=
    (WeakDual.isSeqCompact_closedBall ℝ (Lp ℝ 1 ν) 0 C) hΦ_mem
  let g₀ : Lp ℝ ⊤ ν := e.symm (WeakDual.toStrongDual ψ₀)
  have hg₀_norm : ‖g₀‖ ≤ C := by simpa [g₀, e.symm.norm_map] using hψ₀_mem
  refine ⟨g₀, (Lp.aestronglyMeasurable g₀).mono_ac hμν, ?_, φ, hφ_mono, fun ψ hψ ↦ ?_⟩
  · filter_upwards [hμν (Lp.ae_norm_le_norm_top g₀)] with x hx
    exact hx.trans hg₀_norm
  · let f_raw : α → ℝ := fun x ↦ (ρ x)⁻¹ * ψ x
    have hf_int : Integrable f_raw ν := by
      rw [integrable_withDensity_iff hd_meas (ae_of_all _ fun _ ↦ ENNReal.coe_lt_top)]
      refine hψ.congr (ae_of_all _ fun x ↦ ?_)
      have hne : (ρ₀ x : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (hρ₀_pos x)).ne'
      simp only [d, f_raw, ρ, ENNReal.coe_toReal]
      field_simp [hne]
    let f : Lp ℝ 1 ν := (memLp_one_iff_integrable.mpr hf_int).toLp f_raw
    have heval := (WeakDual.eval_continuous f).tendsto ψ₀ |>.comp hφ_lim
    have h_eq_k : ∀ k : ℕ, Φ (φ k) f = ∫ x, u (φ k) x * ψ x ∂μ := fun k ↦ by
      have h1 : Φ (φ k) f = ∫ x, g (φ k) x * f x ∂ν := by
        change e (g (φ k)) f = _
        rw [Lp.coe_dualOneEquiv, Lp.toDual_apply]
      rw [h1]
      have h2 : ∫ x, g (φ k) x * f x ∂ν = ∫ x, u (φ k) x * f_raw x ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [(hu_mem (φ k)).coeFn_toLp,
          (memLp_one_iff_integrable.mpr hf_int).coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2]
      rw [h2, integral_withDensity_eq_integral_toReal_smul hd_meas
        (ae_of_all _ fun _ ↦ ENNReal.coe_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hne : (ρ₀ x : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (hρ₀_pos x)).ne'
      simp only [d, f_raw, ρ, ENNReal.coe_toReal, smul_eq_mul]
      field_simp [hne]
    have h_eq_0 : ψ₀ f = ∫ x, g₀ x * ψ x ∂μ := by
      have h1 : ψ₀ f = ∫ x, g₀ x * f x ∂ν :=
        (Lp.integral_dualOneEquiv_symm_mul (WeakDual.toStrongDual ψ₀) f).symm
      rw [h1]
      have h2 : ∫ x, g₀ x * f x ∂ν = ∫ x, g₀ x * f_raw x ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [(memLp_one_iff_integrable.mpr hf_int).coeFn_toLp] with x hx
        rw [hx]
      rw [h2, integral_withDensity_eq_integral_toReal_smul hd_meas
        (ae_of_all _ fun _ ↦ ENNReal.coe_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hne : (ρ₀ x : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (hρ₀_pos x)).ne'
      simp only [d, f_raw, ρ, ENNReal.coe_toReal, smul_eq_mul]
      field_simp [hne]
    exact (heval.congr fun k ↦ h_eq_k k).trans_eq (congrArg 𝓝 h_eq_0)

/-- **Sequential compactness (`Proposition 3.1`)**: given
`w_0 \in W^{2,\infty}(\mathbb{R})` and a sequence `\varepsilon_k > 0` with
`\varepsilon_k \to 0`, there exist a strictly increasing subsequence `\varphi`, a bounded globally
Lipschitz function `w \in C^{0,1}([0, \infty) \times \mathbb{R})`, and a weak spatial derivative
`w_y \in L^\infty((0, \infty) \times \mathbb{R})` such that `w^{\varepsilon_{\varphi(k)}} \to w`
uniformly on every compact subset of `[0, \infty) \times \mathbb{R}` and
`\partial_y w^{\varepsilon_{\varphi(k)}} \rightharpoonup w_y` weak-$*$ in
`L^\infty((0, \infty) \times \mathbb{R})`. -/
theorem exists_subseq_compactness {w₀ w₀' : ℝ → ℝ} {C₀ C₁ C₂ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x)
    (hC₀ : ∀ x, |w₀ x| ≤ C₀)
    (hC₁ : ∀ x, |w₀' x| ≤ C₁)
    (hC₂ : ∀ x y, |w₀' x - w₀' y| ≤ C₂ * |x - y|)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (w : ℝ → ℝ → ℝ) (w_y : ℝ × ℝ → ℝ),
      StrictMono φ ∧
      (∀ t ≥ 0, ∀ y, |w t y| ≤ C₀) ∧
      LipschitzOnWith (Real.toNNReal ((3 / 2 : ℝ) * C₂ + C₁))
        (fun p : ℝ × ℝ ↦ w p.1 p.2) (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) ∧
      AEStronglyMeasurable w_y (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) ∧
      (∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))), |w_y p| ≤ C₁) ∧
      (∀ K : Set (ℝ × ℝ), IsCompact K →
        K ⊆ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) →
        ∀ δ > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ p ∈ K,
          |interpW w₀ (ε (φ k)) p.1 p.2 - w p.1 p.2| < δ) ∧
      (∀ g : ℝ × ℝ → ℝ, IntegrableOn g (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) volume →
        Tendsto
          (fun k ↦ ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
            deriv (interpW w₀ (ε (φ k)) p.1) p.2 * g p)
          atTop
          (𝓝 (∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), w_y p * g p))) ∧
      (∀ ϕ : ℝ → ℝ → ℝ, ContDiff ℝ 1 (Function.uncurry ϕ) →
        HasCompactSupport (Function.uncurry ϕ) →
        ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), w_y p * ϕ p.1 p.2 =
          - ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), w p.1 p.2 * deriv (ϕ p.1) p.2) := by
  have hC₀_nonneg : 0 ≤ C₀ := (abs_nonneg _).trans (hC₀ 0)
  have hC₁_nonneg : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0)
  have hC₂_nonneg : 0 ≤ C₂ := (abs_nonneg _).trans (by simpa using hC₂ 1 0)
  obtain ⟨N_ε, hN_ε⟩ := Metric.tendsto_atTop.mp hε_lim 1 zero_lt_one
  let E_max : ℝ := 1 + ∑ i ∈ Finset.range N_ε, ε i
  have hε_le : ∀ k, ε k ≤ E_max := fun k ↦ by
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range N_ε, ε i :=
      Finset.sum_nonneg fun i _ ↦ (hε_pos i).le
    by_cases hk : k < N_ε
    · have h1 : ε k ≤ ∑ i ∈ Finset.range N_ε, ε i :=
        Finset.single_le_sum (fun i _ ↦ (hε_pos i).le) (Finset.mem_range.mpr hk)
      dsimp [E_max]
      linarith
    · have h1 := hN_ε k (not_lt.mp hk)
      rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos k)] at h1
      dsimp [E_max]
      linarith
  let M_bdd : ℝ := C₀ + (E_max / 2) * C₁
  let L_shift : NNReal := Real.toNNReal ((3 / 2 : ℝ) * C₂ + (5 / 4 : ℝ) * C₁)
  let L : NNReal := Real.toNNReal ((3 / 2 : ℝ) * C₂ + C₁)
  let u_ext : ℕ → ℝ × ℝ → ℝ := fun k p ↦
    shiftedInterpW w₀ (w₀' 0) (ε k) (projHalfPlane p).1 (projHalfPlane p).2
  have hu_lip : ∀ k, LipschitzWith L_shift (u_ext k) := fun k ↦ by
    have h1 := lipschitzOnWith_shiftedInterpW hw₀' hC₁ hC₂ (hε_pos k)
    have h2 := h1.comp (lipschitzWith_projHalfPlane.lipschitzOnWith (s := univ))
      fun p _ ↦ projHalfPlane_mem p
    rwa [mul_one, lipschitzOnWith_univ] at h2
  have hu_bdd : ∀ k p, u_ext k p ∈ Icc (-M_bdd) M_bdd := fun k p ↦ by
    have h1 := abs_shiftedInterpW_le hC₀ hC₁ (hε_pos k) (projHalfPlane_mem p).1
      (projHalfPlane p).2
    have h2 : C₀ + (ε k / 2) * C₁ ≤ M_bdd := by
      dsimp [M_bdd]
      have := hε_le k
      nlinarith
    exact abs_le.mp (h1.trans h2)
  let G : ℕ → C(ℝ × ℝ, ℝ) := fun k ↦ ⟨u_ext k, (hu_lip k).continuous⟩
  have hG_equi : Equicontinuous fun k ↦ ⇑(G k) := by
    intro p
    rw [Metric.equicontinuousAt_iff]
    intro δ hδ
    refine ⟨δ / ((L_shift : ℝ) + 1), by positivity, fun q hq k ↦ ?_⟩
    have h1 : dist (G k p) (G k q) ≤ (L_shift : ℝ) * dist p q := (hu_lip k).dist_le_mul p q
    have hqp : dist p q < δ / ((L_shift : ℝ) + 1) := by rwa [dist_comm]
    have hL1 : (L_shift : ℝ) < (L_shift : ℝ) + 1 := lt_add_one _
    calc
      dist (G k p) (G k q) ≤ (L_shift : ℝ) * dist p q := h1
      _ ≤ ((L_shift : ℝ) + 1) * dist p q := by gcongr
      _ < ((L_shift : ℝ) + 1) * (δ / ((L_shift : ℝ) + 1)) := by gcongr
      _ = δ := mul_div_cancel₀ _ (by positivity)
  obtain ⟨g, -, φ₁, hφ₁_mono, hφ₁_lim⟩ :=
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous
      (f := G) hG_equi
      fun p ↦ ⟨Icc (-M_bdd) M_bdd, isCompact_Icc, fun k ↦ hu_bdd k p⟩).tendsto_subseq
      (fun n ↦ subset_closure (mem_range_self n))
  have hφ₁_loc : TendstoLocallyUniformly (fun k p ↦ u_ext (φ₁ k) p) g atTop :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hφ₁_lim
  let S_open : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)
  let μ : Measure (ℝ × ℝ) := volume.restrict S_open
  let v : ℕ → ℝ × ℝ → ℝ := fun k p ↦ interpDerivYW w₀ (ε (φ₁ k)) p.1 p.2
  have hv_meas : ∀ k, AEStronglyMeasurable (v k) μ := fun k ↦
    (measurable_interpDerivYW w₀ (ε (φ₁ k))).aestronglyMeasurable
  have hv_bdd : ∀ k, ∀ᵐ p ∂μ, ‖v k p‖ ≤ C₁ := fun k ↦ by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp
    rw [Real.norm_eq_abs]
    exact abs_interpDerivYW_le (hε_pos (φ₁ k))
      (abs_diffQuotL_zero_le_of_hasDerivAt hw₀' hC₁ (hε_pos (φ₁ k))) hp.1.le p.2
  obtain ⟨w_y, hwy_meas, hwy_bdd, φ₂, hφ₂_mono, hφ₂_lim⟩ :=
    exists_subseq_weakStar_sigmaFinite hC₁_nonneg hv_meas hv_bdd
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  let w : ℝ → ℝ → ℝ := fun t y ↦ g (t, y)
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  have hεφ_lim : Tendsto (fun k ↦ ε (φ k)) atTop (𝓝 0) :=
    hε_lim.comp hφ_mono.tendsto_atTop
  have hw_shift_unif : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) →
      ∀ δ > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ p ∈ K,
        |shiftedInterpW w₀ (w₀' 0) (ε (φ k)) p.1 p.2 - w p.1 p.2| < δ := by
    intro K hK hK_sub δ hδ
    have hK_unif : TendstoUniformlyOn (fun k p ↦ u_ext (φ₁ k) p) g atTop K :=
      tendstoLocallyUniformly_iff_forall_isCompact.mp hφ₁_loc K hK
    have hK_ev : ∀ᶠ k in atTop, ∀ p ∈ K, dist (g p) (u_ext (φ₁ k) p) < δ :=
      (Metric.tendstoUniformlyOn_iff.mp hK_unif) δ hδ
    rw [eventually_atTop] at hK_ev
    obtain ⟨N, hN⟩ := hK_ev
    refine ⟨N, fun k hk p hp ↦ ?_⟩
    have h1 := hN (φ₂ k) (hk.trans (hφ₂_mono.id_le k)) p hp
    rw [dist_comm, Real.dist_eq] at h1
    have hp_eq : projHalfPlane p = p := projHalfPlane_eq_self (hK_sub hp)
    simpa [u_ext, hp_eq, φ, w] using h1
  have hw_unif : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) →
      ∀ δ > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ p ∈ K,
        |interpW w₀ (ε (φ k)) p.1 p.2 - w p.1 p.2| < δ := by
    intro K hK hK_sub δ hδ
    obtain ⟨N₁, hN₁⟩ := hw_shift_unif K hK hK_sub (δ / 2) (by positivity)
    have hshift_lim : Tendsto (fun k ↦ (ε (φ k) / 2) * |w₀' 0|) atTop (𝓝 0) := by
      simpa using (hεφ_lim.div_const 2).mul tendsto_const_nhds
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hshift_lim (δ / 2) (by positivity)
    refine ⟨max N₁ N₂, fun k hk p hp ↦ ?_⟩
    have h1 := abs_interpW_sub_shiftedInterpW_le w₀ (w₀' 0) (hε_pos (φ k)) (hK_sub hp).1 p.2
    have h2 := hN₂ k ((le_max_right N₁ N₂).trans hk)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (by linarith [hε_pos (φ k)]) (abs_nonneg _))] at h2
    have h3 := hN₁ k ((le_max_left N₁ N₂).trans hk) p hp
    have htri := abs_sub_le (interpW w₀ (ε (φ k)) p.1 p.2)
      (shiftedInterpW w₀ (w₀' 0) (ε (φ k)) p.1 p.2) (w p.1 p.2)
    linarith
  have hw_shift_pt : ∀ t ≥ 0, ∀ y,
      Tendsto (fun k ↦ shiftedInterpW w₀ (w₀' 0) (ε (φ k)) t y) atTop (𝓝 (w t y)) := by
    intro t ht y
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := hw_shift_unif {(t, y)} isCompact_singleton
      (singleton_subset_iff.mpr ⟨ht, mem_univ y⟩) δ hδ
    exact ⟨N, fun k hk ↦ by rw [Real.dist_eq]; exact hN k hk (t, y) (mem_singleton _)⟩
  have hw_pt : ∀ t ≥ 0, ∀ y,
      Tendsto (fun k ↦ interpW w₀ (ε (φ k)) t y) atTop (𝓝 (w t y)) := by
    intro t ht y
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := hw_unif {(t, y)} isCompact_singleton
      (singleton_subset_iff.mpr ⟨ht, mem_univ y⟩) δ hδ
    exact ⟨N, fun k hk ↦ by rw [Real.dist_eq]; exact hN k hk (t, y) (mem_singleton _)⟩
  have hw_bdd : ∀ t ≥ 0, ∀ y, |w t y| ≤ C₀ := by
    intro t ht y
    refine le_of_tendsto ((hw_pt t ht y).abs) (Eventually.of_forall fun k ↦ ?_)
    exact abs_interpW_le (hε_pos (φ k))
      (fun j ↦ by rw [discreteW_zero]; exact abs_discreteInitW_le_of_bdd hC₀ (hε_pos (φ k)) j)
      ht y
  have hw_lip : LipschitzOnWith L (fun p : ℝ × ℝ ↦ w p.1 p.2) (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro p₁ hp₁ p₂ hp₂
    have htime : |w p₁.1 p₁.2 - w p₂.1 p₁.2| ≤ ((3 / 2 : ℝ) * C₂) * |p₁.1 - p₂.1| := by
      have hlim : Tendsto
          (fun k ↦ |shiftedInterpW w₀ (w₀' 0) (ε (φ k)) p₁.1 p₁.2 -
            shiftedInterpW w₀ (w₀' 0) (ε (φ k)) p₂.1 p₁.2|)
          atTop (𝓝 |w p₁.1 p₁.2 - w p₂.1 p₁.2|) :=
        ((hw_shift_pt p₁.1 hp₁.1 p₁.2).sub (hw_shift_pt p₂.1 hp₂.1 p₁.2)).abs
      refine le_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
      have h1 := abs_shiftedInterpW_sub_le hw₀' hC₁ hC₂ (hε_pos (φ k)) hp₁.1 hp₂.1 p₁.2 p₁.2
      simpa [sub_self, abs_zero] using h1
    have hspace : |w p₂.1 p₁.2 - w p₂.1 p₂.2| ≤ C₁ * |p₁.2 - p₂.2| := by
      have hlim : Tendsto
          (fun k ↦ |interpW w₀ (ε (φ k)) p₂.1 p₁.2 - interpW w₀ (ε (φ k)) p₂.1 p₂.2|)
          atTop (𝓝 |w p₂.1 p₁.2 - w p₂.1 p₂.2|) :=
        ((hw_pt p₂.1 hp₂.1 p₁.2).sub (hw_pt p₂.1 hp₂.1 p₂.2)).abs
      refine le_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
      exact abs_interpW_sub_same_time_le hw₀' hC₁ (hε_pos (φ k)) hp₂.1 p₁.2 p₂.2
    have ht_le : |p₁.1 - p₂.1| ≤ dist p₁ p₂ := by
      rw [← Real.dist_eq, Prod.dist_eq]
      exact le_max_left _ _
    have hy_le : |p₁.2 - p₂.2| ≤ dist p₁ p₂ := by
      rw [← Real.dist_eq, Prod.dist_eq]
      exact le_max_right _ _
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    have htri := abs_sub_le (w p₁.1 p₁.2) (w p₂.1 p₁.2) (w p₂.1 p₂.2)
    nlinarith
  have hwy_weakStar_interp : ∀ g' : ℝ × ℝ → ℝ, IntegrableOn g' S_open volume →
      Tendsto
        (fun k ↦ ∫ p in S_open, interpDerivYW w₀ (ε (φ k)) p.1 p.2 * g' p)
        atTop
        (𝓝 (∫ p in S_open, w_y p * g' p)) := fun g' hg' ↦ hφ₂_lim g' hg'
  have hwy_weakStar : ∀ g' : ℝ × ℝ → ℝ, IntegrableOn g' S_open volume →
      Tendsto
        (fun k ↦ ∫ p in S_open, deriv (interpW w₀ (ε (φ k)) p.1) p.2 * g' p)
        atTop
        (𝓝 (∫ p in S_open, w_y p * g' p)) := by
    intro g' hg'
    have hcongr : ∀ k : ℕ,
        (∫ p in S_open, deriv (interpW w₀ (ε (φ k)) p.1) p.2 * g' p) =
          ∫ p in S_open, interpDerivYW w₀ (ε (φ k)) p.1 p.2 * g' p := fun k ↦ by
      refine integral_congr_ae ?_
      filter_upwards [deriv_interpW_y_ae w₀ (hε_pos (φ k))] with p hp
      rw [hp]
    simpa only [hcongr] using hwy_weakStar_interp g' hg'
  have hweak_deriv : ∀ ϕ : ℝ → ℝ → ℝ, ContDiff ℝ 1 (Function.uncurry ϕ) →
      HasCompactSupport (Function.uncurry ϕ) →
      ∫ p in S_open, w_y p * ϕ p.1 p.2 =
        - ∫ p in S_open, w p.1 p.2 * deriv (ϕ p.1) p.2 := by
    intro ϕ hϕ_diff hϕ_supp
    have h_lhs : Tendsto
        (fun k ↦ ∫ p in S_open, interpDerivYW w₀ (ε (φ k)) p.1 p.2 * ϕ p.1 p.2)
        atTop
        (𝓝 (∫ p in S_open, w_y p * ϕ p.1 p.2)) :=
      hwy_weakStar_interp (Function.uncurry ϕ)
        (hϕ_diff.continuous.integrable_of_hasCompactSupport hϕ_supp).integrableOn
    have h_eq_k : ∀ k : ℕ,
        ∫ p in S_open, interpDerivYW w₀ (ε (φ k)) p.1 p.2 * ϕ p.1 p.2 =
          - ∫ p in S_open, interpW w₀ (ε (φ k)) p.1 p.2 * deriv (ϕ p.1) p.2 := fun k ↦
      integral_mul_eq_neg_integral_deriv_y
        (measurable_interpW w₀ (ε (φ k)))
        (measurable_interpDerivYW w₀ (ε (φ k)))
        (fun t ht y ↦ abs_interpW_le (hε_pos (φ k))
          (fun j ↦ by rw [discreteW_zero]; exact abs_discreteInitW_le_of_bdd hC₀ (hε_pos (φ k)) j)
          ht.le y)
        (fun t ht y ↦ abs_interpDerivYW_le (hε_pos (φ k))
          (abs_diffQuotL_zero_le_of_hasDerivAt hw₀' hC₁ (hε_pos (φ k))) ht.le y)
        (fun t _ a b ↦ intervalIntegral_interpDerivYW w₀ (hε_pos (φ k)) t a b)
        hϕ_diff hϕ_supp
    have hdϕ_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (ϕ p.1) p.2) :=
      continuous_deriv_y hϕ_diff
    have hdϕ_supp : HasCompactSupport (fun p : ℝ × ℝ ↦ deriv (ϕ p.1) p.2) :=
      hasCompactSupport_deriv_y hϕ_supp
    have h_rhs : Tendsto
        (fun k ↦ - ∫ p in S_open, interpW w₀ (ε (φ k)) p.1 p.2 * deriv (ϕ p.1) p.2)
        atTop
        (𝓝 (- ∫ p in S_open, w p.1 p.2 * deriv (ϕ p.1) p.2)) := by
      refine Tendsto.neg ?_
      have hdϕ_int : IntegrableOn (fun p : ℝ × ℝ ↦ deriv (ϕ p.1) p.2) S_open volume :=
        (hdϕ_cont.integrable_of_hasCompactSupport hdϕ_supp).integrableOn
      refine tendsto_integral_filter_of_dominated_convergence
        (fun p ↦ C₀ * |deriv (ϕ p.1) p.2|) ?_ ?_ (hdϕ_int.norm.const_mul C₀) ?_
      · exact Eventually.of_forall fun k ↦
          ((measurable_interpW w₀ (ε (φ k))).aestronglyMeasurable).mul
            hdϕ_cont.aestronglyMeasurable
      · refine Eventually.of_forall fun k ↦ ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (abs_interpW_le (hε_pos (φ k))
            (fun j ↦ by
              rw [discreteW_zero]; exact abs_discreteInitW_le_of_bdd hC₀ (hε_pos (φ k)) j)
            hp.1.le p.2)
          (abs_nonneg _)
      · filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp
        exact (hw_pt p.1 hp.1.le p.2).mul tendsto_const_nhds
    have h_lhs' : Tendsto
        (fun k ↦ - ∫ p in S_open, interpW w₀ (ε (φ k)) p.1 p.2 * deriv (ϕ p.1) p.2)
        atTop
        (𝓝 (∫ p in S_open, w_y p * ϕ p.1 p.2)) := by
      simpa only [h_eq_k] using h_lhs
    exact tendsto_nhds_unique h_lhs' h_rhs
  refine ⟨φ, w, w_y, hφ_mono, hw_bdd, hw_lip, hwy_meas, ?_, hw_unif, hwy_weakStar, hweak_deriv⟩
  filter_upwards [hwy_bdd] with p hp
  simpa [Real.norm_eq_abs] using hp

/-! ### Convergence of Lower-Regularity Interpolations (`Corollary 3.1`) -/

/-- **Uniform convergence of `w_1^{\varepsilon_{\varphi(k)}}, w_2^{\varepsilon_{\varphi(k)}},
w_3^{\varepsilon_{\varphi(k)}}` (`Corollary 3.1`, Part 1)**: along any subsequence
where `w^{\varepsilon_{\varphi(k)}} \to w` uniformly on compact subsets of
`[0, \infty) \times \mathbb{R}`, the three lower-regularity interpolations converge uniformly to
the same limit `w` on every compact subset of `[0, \infty) \times \mathbb{R}`. -/
theorem tendsto_interpW123_compact {w₀ w₀' : ℝ → ℝ} {C₁ C₂ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x)
    (hC₁ : ∀ x, |w₀' x| ≤ C₁)
    (hC₂ : ∀ x y, |w₀' x - w₀' y| ≤ C₂ * |x - y|)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {w : ℝ → ℝ → ℝ}
    (hw_lim : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) →
      ∀ δ > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ p ∈ K,
        |interpW w₀ (ε (φ k)) p.1 p.2 - w p.1 p.2| < δ)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hK_sub : K ⊆ Ici (0 : ℝ) ×ˢ (univ : Set ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    (∃ N : ℕ, ∀ k ≥ N, ∀ p ∈ K, |interpW1 w₀ (ε (φ k)) p.1 p.2 - w p.1 p.2| < δ) ∧
    (∃ N : ℕ, ∀ k ≥ N, ∀ p ∈ K, |interpW2 w₀ (ε (φ k)) p.1 p.2 - w p.1 p.2| < δ) ∧
    (∃ N : ℕ, ∀ k ≥ N, ∀ p ∈ K, |interpW3 w₀ (ε (φ k)) p.1 p.2 - w p.1 p.2| < δ) := by
  have hC₁_nonneg : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0)
  have hC₂_nonneg : 0 ≤ C₂ :=
    (abs_nonneg (w₀' 0 - w₀' 1)).trans (by simpa using hC₂ 0 1)
  have hεφ_lim : Tendsto (fun k ↦ ε (φ k)) atTop (𝓝 0) := hε_lim.comp hφ.tendsto_atTop
  obtain ⟨N₀, hN₀⟩ := hw_lim K hK hK_sub (δ / 3) (by positivity)
  have h_err3_lim : Tendsto (fun k ↦ (3 * C₂) * (ε (φ k)) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 3 * C₂)).mul (hεφ_lim.pow 2)
  have h_err1_lim : Tendsto (fun k ↦ 3 * (ε (φ k)) * C₁) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (3 : ℝ))).mul hεφ_lim).mul tendsto_const_nhds
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp h_err3_lim (δ / 3) (by positivity)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp h_err1_lim (δ / 3) (by positivity)
  refine ⟨⟨max N₀ (max N₁ N₃), fun k hk p hp ↦ ?_⟩,
    ⟨max N₀ N₁, fun k hk p hp ↦ ?_⟩,
    ⟨max N₀ (max N₁ N₃), fun k hk p hp ↦ ?_⟩⟩
  · have h1 := abs_interpW1_sub_interpW_le_of_w2inf hw₀' hC₁ hC₂ (hε_pos (φ k)) (hK_sub hp).1 p.2
    have h2 := hN₁ k ((le_max_left N₁ N₃).trans ((le_max_right N₀ _).trans hk))
    have h3 := hN₃ k ((le_max_right N₁ N₃).trans ((le_max_right N₀ _).trans hk))
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (hε_pos (φ k)).le) hC₁_nonneg)] at h2
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) hC₂_nonneg) (sq_nonneg _))] at h3
    have h4 := hN₀ k ((le_max_left N₀ _).trans hk) p hp
    have htri := abs_sub_le (interpW1 w₀ (ε (φ k)) p.1 p.2)
      (interpW w₀ (ε (φ k)) p.1 p.2) (w p.1 p.2)
    linarith
  · have h1 := abs_interpW2_sub_interpW_le_of_w2inf hw₀' hC₁ (hε_pos (φ k)) (hK_sub hp).1 p.2
    have h2 := hN₁ k ((le_max_right N₀ N₁).trans hk)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (hε_pos (φ k)).le) hC₁_nonneg)] at h2
    have h2' : 2 * ε (φ k) * C₁ ≤ 3 * ε (φ k) * C₁ := by
      have := hε_pos (φ k)
      nlinarith
    have h4 := hN₀ k ((le_max_left N₀ N₁).trans hk) p hp
    have htri := abs_sub_le (interpW2 w₀ (ε (φ k)) p.1 p.2)
      (interpW w₀ (ε (φ k)) p.1 p.2) (w p.1 p.2)
    linarith
  · have h1 := abs_interpW3_sub_interpW_le_of_w2inf hw₀' hC₁ hC₂ (hε_pos (φ k)) (hK_sub hp).1 p.2
    have h2 := hN₁ k ((le_max_left N₁ N₃).trans ((le_max_right N₀ _).trans hk))
    have h3 := hN₃ k ((le_max_right N₁ N₃).trans ((le_max_right N₀ _).trans hk))
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (hε_pos (φ k)).le) hC₁_nonneg)] at h2
    have h2' : ε (φ k) * C₁ ≤ 3 * ε (φ k) * C₁ := by
      have := hε_pos (φ k)
      nlinarith
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) hC₂_nonneg) (sq_nonneg _))] at h3
    have h4 := hN₀ k ((le_max_left N₀ _).trans hk) p hp
    have htri := abs_sub_le (interpW3 w₀ (ε (φ k)) p.1 p.2)
      (interpW w₀ (ε (φ k)) p.1 p.2) (w p.1 p.2)
    linarith

/-- **Weak-$*$ convergence of `\partial_y w_3^{\varepsilon_{\varphi(k)}}`
(`Corollary 3.1`, Part 2)**: along the same subsequence `\varphi` and limit
`(w, w_y)`, `\partial_y w_3^{\varepsilon_{\varphi(k)}}` converges weak-$*$ in
`L^\infty((0, \infty) \times \mathbb{R})` to `w_y`. -/
theorem tendsto_interpDerivYW3_weakStar {w₀ w₀' : ℝ → ℝ} {C₀ C₁ C₂ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x)
    (hC₀ : ∀ x, |w₀ x| ≤ C₀)
    (hC₁ : ∀ x, |w₀' x| ≤ C₁)
    (hC₂ : ∀ x y, |w₀' x - w₀' y| ≤ C₂ * |x - y|)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {w : ℝ → ℝ → ℝ} {w_y : ℝ × ℝ → ℝ}
    (hwy_meas : AEStronglyMeasurable w_y (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))))
    (hwy_bdd : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))), |w_y p| ≤ C₁)
    (hw_lim : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) →
      ∀ δ > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ p ∈ K,
        |interpW w₀ (ε (φ k)) p.1 p.2 - w p.1 p.2| < δ)
    (hweak : ∀ ϕ : ℝ → ℝ → ℝ, ContDiff ℝ 1 (Function.uncurry ϕ) →
      HasCompactSupport (Function.uncurry ϕ) →
      ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), w_y p * ϕ p.1 p.2 =
        - ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), w p.1 p.2 * deriv (ϕ p.1) p.2)
    {g : ℝ × ℝ → ℝ} (hg : IntegrableOn g (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) volume) :
    Tendsto
      (fun k ↦ ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
        deriv (interpW3 w₀ (ε (φ k)) p.1) p.2 * g p)
      atTop
      (𝓝 (∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), w_y p * g p)) := by
  have hcongr_w3 : ∀ k : ℕ,
      (∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
        deriv (interpW3 w₀ (ε (φ k)) p.1) p.2 * g p) =
        ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
          interpDerivYW3 w₀ (ε (φ k)) p.1 p.2 * g p := fun k ↦ by
    refine integral_congr_ae ?_
    filter_upwards [deriv_interpW3_y_ae w₀ (hε_pos (φ k))] with p hp
    rw [hp]
  simp_rw [hcongr_w3]
  let S_open : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)
  have hS_meas : MeasurableSet S_open := measurableSet_Ioi.prod MeasurableSet.univ
  have hC₀_nonneg : 0 ≤ C₀ := (abs_nonneg _).trans (hC₀ 0)
  have hC₁_nonneg : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0)
  have hw3_pt : ∀ t ≥ 0, ∀ y,
      Tendsto (fun k ↦ interpW3 w₀ (ε (φ k)) t y) atTop (𝓝 (w t y)) := by
    intro t ht y
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have ht' : (t, y).1 ∈ Ici (0 : ℝ) := mem_Ici.mpr (show 0 ≤ t from ht)
    obtain ⟨_, _, N, hN⟩ := tendsto_interpW123_compact hw₀' hC₁ hC₂ hε_pos hε_lim hφ hw_lim
      isCompact_singleton (singleton_subset_iff.mpr ⟨ht', mem_univ y⟩) hδ
    exact ⟨N, fun k hk ↦ by rw [Real.dist_eq]; exact hN k hk (t, y) (mem_singleton _)⟩
  have h_test : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      Tendsto
        (fun k ↦ ∫ p in S_open, interpDerivYW3 w₀ (ε (φ k)) p.1 p.2 * ψ p)
        atTop
        (𝓝 (∫ p in S_open, w_y p * ψ p)) := by
    intro ψ hψ_diff hψ_supp
    let ϕ : ℝ → ℝ → ℝ := fun t y ↦ ψ (t, y)
    have hϕ_eq : Function.uncurry ϕ = ψ := by
      ext ⟨t, y⟩
      rfl
    have hϕ_diff : ContDiff ℝ 1 (Function.uncurry ϕ) := hϕ_eq ▸ hψ_diff
    have hϕ_supp : HasCompactSupport (Function.uncurry ϕ) := hϕ_eq ▸ hψ_supp
    have h_eq_k : ∀ k : ℕ,
        ∫ p in S_open, interpDerivYW3 w₀ (ε (φ k)) p.1 p.2 * ψ p =
          - ∫ p in S_open, interpW3 w₀ (ε (φ k)) p.1 p.2 * deriv (ϕ p.1) p.2 := fun k ↦
      integral_mul_eq_neg_integral_deriv_y
        (measurable_interpW3 w₀ (ε (φ k)))
        (measurable_interpDerivYW3 w₀ (ε (φ k)))
        (fun t _ y ↦ abs_interpW3_le (hε_pos (φ k))
          (fun j ↦ by rw [discreteW_zero]; exact abs_discreteInitW_le_of_bdd hC₀ (hε_pos (φ k)) j)
          t y)
        (fun t _ y ↦ abs_interpDerivYW3_le (hε_pos (φ k))
          (abs_diffQuotL_zero_le_of_hasDerivAt hw₀' hC₁ (hε_pos (φ k))) t y)
        (fun t _ a b ↦ intervalIntegral_interpDerivYW3 w₀ (hε_pos (φ k)) t a b)
        hϕ_diff hϕ_supp
    have hdϕ_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (ϕ p.1) p.2) :=
      continuous_deriv_y hϕ_diff
    have hdϕ_supp : HasCompactSupport (fun p : ℝ × ℝ ↦ deriv (ϕ p.1) p.2) :=
      hasCompactSupport_deriv_y hϕ_supp
    have h_rhs : Tendsto
        (fun k ↦ - ∫ p in S_open, interpW3 w₀ (ε (φ k)) p.1 p.2 * deriv (ϕ p.1) p.2)
        atTop
        (𝓝 (- ∫ p in S_open, w p.1 p.2 * deriv (ϕ p.1) p.2)) := by
      refine Tendsto.neg ?_
      have hdϕ_int : IntegrableOn (fun p : ℝ × ℝ ↦ deriv (ϕ p.1) p.2) S_open volume :=
        (hdϕ_cont.integrable_of_hasCompactSupport hdϕ_supp).integrableOn
      refine tendsto_integral_filter_of_dominated_convergence
        (fun p ↦ C₀ * |deriv (ϕ p.1) p.2|) ?_ ?_ (hdϕ_int.norm.const_mul C₀) ?_
      · exact Eventually.of_forall fun k ↦
          ((measurable_interpW3 w₀ (ε (φ k))).aestronglyMeasurable).mul
            hdϕ_cont.aestronglyMeasurable
      · refine Eventually.of_forall fun k ↦ ?_
        filter_upwards [ae_restrict_mem hS_meas] with p _
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (abs_interpW3_le (hε_pos (φ k))
            (fun j ↦ by
              rw [discreteW_zero]; exact abs_discreteInitW_le_of_bdd hC₀ (hε_pos (φ k)) j)
            p.1 p.2)
          (abs_nonneg _)
      · filter_upwards [ae_restrict_mem hS_meas] with p hp
        exact (hw3_pt p.1 hp.1.le p.2).mul tendsto_const_nhds
    have h_weak_eq : - ∫ p in S_open, w p.1 p.2 * deriv (ϕ p.1) p.2 =
        ∫ p in S_open, w_y p * ψ p :=
      (hweak ϕ hϕ_diff hϕ_supp).symm
    rw [← h_weak_eq]
    simpa only [h_eq_k] using h_rhs
  rw [Metric.tendsto_atTop]
  intro η hη
  let M : ℝ := C₁ + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨ψ, hψ_diff, hψ_supp, hψ_int_le⟩ :=
    exists_contDiff_hasCompactSupport_setIntegral_sub_le hg (by positivity : 0 < η / (3 * M))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (h_test ψ hψ_diff hψ_supp) (η / 3) (by positivity)
  have hψ_int_S : IntegrableOn ψ S_open volume :=
    (hψ_diff.continuous.integrable_of_hasCompactSupport hψ_supp).integrableOn
  have hwy_norm_le : ∀ᵐ p ∂(volume.restrict S_open), ‖w_y p‖ ≤ M := by
    filter_upwards [hwy_bdd] with p hp
    rw [Real.norm_eq_abs]
    dsimp [M]
    linarith
  have h_wy_diff :
      |(∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), w_y p * g p) -
        ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), w_y p * ψ p| ≤ η / 3 := by
    have h_wy_int_g : IntegrableOn (fun p ↦ w_y p * g p) S_open volume :=
      hg.bdd_mul hwy_meas hwy_norm_le
    have h_wy_int_ψ : IntegrableOn (fun p ↦ w_y p * ψ p) S_open volume :=
      hψ_int_S.bdd_mul hwy_meas hwy_norm_le
    have h_abs_le := norm_integral_le_integral_norm (μ := volume.restrict S_open)
      (fun p ↦ w_y p * g p - w_y p * ψ p)
    rw [Real.norm_eq_abs] at h_abs_le
    calc
      |(∫ p in S_open, w_y p * g p) - ∫ p in S_open, w_y p * ψ p|
        = |∫ p in S_open, (w_y p * g p - w_y p * ψ p)| := by
          rw [← integral_sub h_wy_int_g h_wy_int_ψ]
      _ ≤ ∫ p in S_open, ‖w_y p * g p - w_y p * ψ p‖ := h_abs_le
      _ ≤ ∫ p in S_open, M * |g p - ψ p| := by
          refine setIntegral_mono_ae_restrict (h_wy_int_g.sub h_wy_int_ψ).norm
            ((hg.sub hψ_int_S).abs.const_mul M) ?_
          filter_upwards [hwy_bdd] with p hp
          rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          dsimp [M]
          linarith
      _ = M * ∫ p in S_open, |g p - ψ p| := integral_const_mul _ _
      _ ≤ M * (η / (3 * M)) := mul_le_mul_of_nonneg_left hψ_int_le hM_pos.le
      _ = η / 3 := by field_simp [hM_pos.ne']
  have h_wy_diff' :
      |(∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), w_y p * ψ p) -
        ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), w_y p * g p| ≤ η / 3 :=
    (abs_sub_comm _ _).trans_le h_wy_diff
  refine ⟨N, fun k hk ↦ ?_⟩
  have h_w3_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ interpDerivYW3 w₀ (ε (φ k)) p.1 p.2)
      (volume.restrict S_open) :=
    (measurable_interpDerivYW3 w₀ (ε (φ k))).aestronglyMeasurable
  have h_w3_norm_le : ∀ᵐ p ∂(volume.restrict S_open),
      ‖interpDerivYW3 w₀ (ε (φ k)) p.1 p.2‖ ≤ M := by
    refine Eventually.of_forall fun p ↦ ?_
    rw [Real.norm_eq_abs]
    have h1 := abs_interpDerivYW3_le (hε_pos (φ k))
      (abs_diffQuotL_zero_le_of_hasDerivAt hw₀' hC₁ (hε_pos (φ k))) p.1 p.2
    dsimp [M]
    linarith
  have h_w3_diff :
      |(∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), interpDerivYW3 w₀ (ε (φ k)) p.1 p.2 * g p) -
        ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), interpDerivYW3 w₀ (ε (φ k)) p.1 p.2 * ψ p| ≤
          η / 3 := by
    have h_int_g : IntegrableOn (fun p ↦ interpDerivYW3 w₀ (ε (φ k)) p.1 p.2 * g p)
        S_open volume :=
      hg.bdd_mul h_w3_meas h_w3_norm_le
    have h_int_ψ : IntegrableOn (fun p ↦ interpDerivYW3 w₀ (ε (φ k)) p.1 p.2 * ψ p)
        S_open volume :=
      hψ_int_S.bdd_mul h_w3_meas h_w3_norm_le
    have h_abs_le := norm_integral_le_integral_norm (μ := volume.restrict S_open)
      (fun p ↦ interpDerivYW3 w₀ (ε (φ k)) p.1 p.2 * g p -
        interpDerivYW3 w₀ (ε (φ k)) p.1 p.2 * ψ p)
    rw [Real.norm_eq_abs] at h_abs_le
    calc
      |(∫ p in S_open, interpDerivYW3 w₀ (ε (φ k)) p.1 p.2 * g p) -
          ∫ p in S_open, interpDerivYW3 w₀ (ε (φ k)) p.1 p.2 * ψ p|
        = |∫ p in S_open,
            (interpDerivYW3 w₀ (ε (φ k)) p.1 p.2 * g p -
              interpDerivYW3 w₀ (ε (φ k)) p.1 p.2 * ψ p)| := by
          rw [← integral_sub h_int_g h_int_ψ]
      _ ≤ ∫ p in S_open,
            ‖interpDerivYW3 w₀ (ε (φ k)) p.1 p.2 * g p -
              interpDerivYW3 w₀ (ε (φ k)) p.1 p.2 * ψ p‖ := h_abs_le
      _ ≤ ∫ p in S_open, M * |g p - ψ p| := by
          refine setIntegral_mono_ae_restrict (h_int_g.sub h_int_ψ).norm
            ((hg.sub hψ_int_S).abs.const_mul M) ?_
          refine Eventually.of_forall fun p ↦ ?_
          dsimp only
          rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have h1 := abs_interpDerivYW3_le (hε_pos (φ k))
            (abs_diffQuotL_zero_le_of_hasDerivAt hw₀' hC₁ (hε_pos (φ k))) p.1 p.2
          dsimp [M]
          linarith
      _ = M * ∫ p in S_open, |g p - ψ p| := integral_const_mul _ _
      _ ≤ M * (η / (3 * M)) := mul_le_mul_of_nonneg_left hψ_int_le hM_pos.le
      _ = η / 3 := by field_simp [hM_pos.ne']
  have h_mid :
      |(∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), interpDerivYW3 w₀ (ε (φ k)) p.1 p.2 * ψ p) -
        ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), w_y p * ψ p| < η / 3 := by
    have hNk := hN k hk
    rw [Real.dist_eq] at hNk
    exact hNk
  rw [Real.dist_eq]
  calc
    |(∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), interpDerivYW3 w₀ (ε (φ k)) p.1 p.2 * g p) -
        ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), w_y p * g p|
      ≤ |(∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), interpDerivYW3 w₀ (ε (φ k)) p.1 p.2 * g p) -
          ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), interpDerivYW3 w₀ (ε (φ k)) p.1 p.2 * ψ p| +
        |(∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), interpDerivYW3 w₀ (ε (φ k)) p.1 p.2 * ψ p) -
          ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), w_y p * g p| := abs_sub_le _ _ _
    _ ≤ |(∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), interpDerivYW3 w₀ (ε (φ k)) p.1 p.2 * g p) -
          ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), interpDerivYW3 w₀ (ε (φ k)) p.1 p.2 * ψ p| +
        (|(∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), interpDerivYW3 w₀ (ε (φ k)) p.1 p.2 * ψ p) -
          ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), w_y p * ψ p| +
         |(∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), w_y p * ψ p) -
          ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), w_y p * g p|) := by
        gcongr
        exact abs_sub_le _ _ _
    _ < η / 3 + (η / 3 + η / 3) := by linarith
    _ = η := by ring

end Papers.arxiv_2302_06275
