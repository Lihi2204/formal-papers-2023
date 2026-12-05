module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs,
   "Splitting-type variational problems with asymmetrical growth conditions", arXiv:2301.01072,
   https://arxiv.org/abs/2301.01072. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2301_01072.Assumptions

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
import TauCeti.Analysis.Sobolev.W1p.CompactSupport

/-!
# Model Bounds, General Growth Properties, Counterexamples, and Non-Vacuity Witnesses

Derived growth estimates for asymmetrical model integrands, embedding into
`IsRegularGrowthComponent`, the counterexample to the unrestricted lower bound on `|t| > 1`,
convexity/coercivity consequences of `IsRegularGrowthComponent`, and a concrete non-vacuity witness
on the planar unit ball.

## Main declarations

* `Papers.arxiv_2301_01072.IsAsymmetricModelComponent.deriv_bound`,
  `Papers.arxiv_2301_01072.IsAsymmetricModelComponent.val_upper_bound`,
  `Papers.arxiv_2301_01072.IsAsymmetricModelComponent.val_bounds_large`: derived bounds under
  model hypotheses.
* `Papers.arxiv_2301_01072.asymmetrical_splitting_eq_in13_counterexample`: counterexample to the
  unrestricted lower bound on `|t| > 1`.
* `Papers.arxiv_2301_01072.IsAsymmetricModelComponent.toIsRegularGrowthComponent`: embedding of
  the model class into `IsRegularGrowthComponent` with $\delta = \theta = 0$.
* `Papers.arxiv_2301_01072.IsRegularGrowthComponent.exists_le_mul_gammaWeight_rpow`,
  `Papers.arxiv_2301_01072.IsRegularGrowthComponent.tendsto_atTop_and_atBot`,
  `Papers.arxiv_2301_01072.IsRegularGrowthComponent.strictConvex`,
  `Papers.arxiv_2301_01072.IsRegularGrowthComponent.convexOn`,
  `Papers.arxiv_2301_01072.IsRegularGrowthComponent.exists_pos_le_secondDeriv_on_Icc`: convexity,
  global polynomial upper growth, coercivity, and uniform local ellipticity.
* `Papers.arxiv_2301_01072.asymmetricSecondDeriv`,
  `Papers.arxiv_2301_01072.asymmetricSmoothIntegrand`,
  `Papers.arxiv_2301_01072.exists_nontrivial_model_and_minimizer`: concrete genuinely asymmetric
  non-vacuity witness with a non-constant bounded affine local minimizer on the planar unit ball.

## Source correspondence

* `asymmetrical_splitting.tex` (`arXiv:2301.01072v1`):
  - Section 1 (`\ref{in 12}`–`\ref{in 13}`): `IsAsymmetricModelComponent.deriv_bound`,
    `IsAsymmetricModelComponent.val_bounds_large`, `asymmetrical_splitting_eq_in13_counterexample`.
  - Section 2 (Remark `\label{pre rem 1}` (i)):
    `IsAsymmetricModelComponent.toIsRegularGrowthComponent`.

## Formalization notes

* Equation `(\ref{in 13})` (lines 292–304) claims a positive lower bound
  $\underline{c}_i \Gamma^{q_i^\pm/2}(|t|) \le f_i(t)$ on $\{t < -1\} \cup \{t > 1\}$ from
  `(\ref{in 9})`–`(\ref{in 11})`. This is refuted by $f_i(t) = (t - 2)^2$
  (`asymmetrical_splitting_eq_in13_counterexample`); the bound holds for $|t|$ sufficiently large
  (`IsAsymmetricModelComponent.val_bounds_large`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2301_01072

/-! ### Elementary calculus properties of model and regular growth components -/

section ComponentProperties

private lemma contDiff_deriv_one {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) :=
  ((contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))).mp hf).2.2

private lemma continuous_deriv_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (deriv (deriv f)) :=
  (contDiff_deriv_one hf).continuous_deriv (by simp)

private lemma hasDerivAt_deriv_self {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    HasDerivAt (deriv f) (deriv (deriv f) t) t :=
  ((contDiff_deriv_one hf).differentiable one_ne_zero t).hasDerivAt

private lemma hasDerivAt_self {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    HasDerivAt f (deriv f t) t :=
  (hf.differentiable (by decide) t).hasDerivAt

private lemma continuous_gammaWeight_rpow (p : ℝ) :
    Continuous fun s : ℝ ↦ gammaWeight |s| ^ p :=
  ((contDiff_gammaWeight (m := 0)).continuous.comp continuous_abs).rpow_const fun s ↦
    Or.inl (gammaWeight_pos |s|).ne'

private lemma sq_rpow_half_eq {s : ℝ} (hs : 0 ≤ s) (p : ℝ) :
    (s ^ 2) ^ (p / 2) = s ^ p := by
  rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs]
  congr 1; ring

private lemma rpow_le_gammaWeight_rpow_half {s p : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p) :
    s ^ p ≤ gammaWeight |s| ^ (p / 2) := by
  have hsq : s ^ 2 ≤ gammaWeight |s| := by rw [gammaWeight_abs]; exact sq_le_gammaWeight s
  calc
    s ^ p = (s ^ 2) ^ (p / 2) := (sq_rpow_half_eq hs p).symm
    _ ≤ gammaWeight |s| ^ (p / 2) :=
        Real.rpow_le_rpow (sq_nonneg s) hsq (div_nonneg hp zero_le_two)

private lemma gammaWeight_rpow_half_le {t p : ℝ} (ht : 1 ≤ |t|) (hp : 0 ≤ p) :
    gammaWeight |t| ^ (p / 2) ≤ 2 ^ (p / 2) * |t| ^ p := by
  have hgam : gammaWeight |t| ≤ 2 * |t| ^ 2 := by
    rw [gammaWeight_def]; nlinarith
  calc
    gammaWeight |t| ^ (p / 2)
      ≤ (2 * |t| ^ 2) ^ (p / 2) :=
          Real.rpow_le_rpow (gammaWeight_pos _).le hgam (div_nonneg hp zero_le_two)
    _ = 2 ^ (p / 2) * |t| ^ p := by
          rw [Real.mul_rpow zero_le_two (sq_nonneg |t|), sq_rpow_half_eq (abs_nonneg t)]

private lemma add_le_const_mul_gammaWeight_rpow {a c m p t x : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p)
    (hx : x ≤ a + c * (m * gammaWeight |t| ^ p)) :
    x ≤ (a + c * m + 1) * gammaWeight |t| ^ p := by
  have h1 : a ≤ a * gammaWeight |t| ^ p :=
    le_mul_of_one_le_right ha (one_le_gammaWeight_rpow hp |t|)
  have h2 : 0 ≤ gammaWeight |t| ^ p := (gammaWeight_rpow_pos p |t|).le
  nlinarith

private lemma sub_le_integral_of_Ioi_le {φ φ' ψ : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt φ (φ' x) x) (hφ' : Continuous φ') (hψ : Continuous ψ)
    (hle : ∀ s > (1 : ℝ), φ' s ≤ ψ s) {t : ℝ} (ht : 1 ≤ t) :
    φ t - φ 1 ≤ ∫ s in (1 : ℝ)..t, ψ s := by
  have h1 : φ' 1 ≤ ψ 1 :=
    le_of_tendsto_of_tendsto (hφ'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hψ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun s hs ↦ hle s (mem_Ioi.mp hs))
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    (hφ'.intervalIntegrable 1 t)]
  refine intervalIntegral.integral_mono_on ht (hφ'.intervalIntegrable 1 t)
    (hψ.intervalIntegrable 1 t) fun s hs ↦ ?_
  rcases eq_or_lt_of_le hs.1 with rfl | hs1
  · exact h1
  · exact hle s hs1

private lemma integral_le_sub_of_Ioi_le {φ φ' ψ : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt φ (φ' x) x) (hφ' : Continuous φ') (hψ : Continuous ψ)
    (hle : ∀ s > (1 : ℝ), ψ s ≤ φ' s) {t : ℝ} (ht : 1 ≤ t) :
    (∫ s in (1 : ℝ)..t, ψ s) ≤ φ t - φ 1 := by
  have h := sub_le_integral_of_Ioi_le (φ := fun s ↦ -φ s) (φ' := fun s ↦ -φ' s)
    (ψ := fun s ↦ -ψ s) (fun x ↦ (hd x).neg) hφ'.neg hψ.neg
    (fun s hs ↦ neg_le_neg (hle s hs)) ht
  rw [intervalIntegral.integral_neg] at h
  linarith

private lemma reflection_data {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (fun t ↦ f (-t)) ∧
      (∀ t, deriv (fun s ↦ f (-s)) t = -deriv f (-t)) ∧
      (∀ t, deriv (deriv (fun s ↦ f (-s))) t = deriv (deriv f) (-t)) := by
  have hg : ContDiff ℝ 2 (fun t ↦ f (-t)) := hf.comp contDiff_neg
  have h1 : ∀ t, deriv (fun s ↦ f (-s)) t = -deriv f (-t) := fun t ↦ by
    simpa [Function.comp_def] using ((hasDerivAt_self hf (-t)).comp t (hasDerivAt_neg t)).deriv
  have h2 : ∀ t, deriv (deriv (fun s ↦ f (-s))) t = deriv (deriv f) (-t) := fun t ↦ by
    rw [show deriv (fun s ↦ f (-s)) = fun s ↦ -deriv f (-s) from funext h1]
    simpa [Function.comp_def] using
      (((hasDerivAt_deriv_self hf (-t)).comp t (hasDerivAt_neg t)).neg).deriv
  exact ⟨hg, h1, h2⟩

private lemma IsAsymmetricModelComponent.reflect {f h H : ℝ → ℝ} {qPos qNeg aLow aHigh : ℝ}
    (hf : IsAsymmetricModelComponent f h H qPos qNeg aLow aHigh) :
    IsAsymmetricModelComponent (fun t ↦ f (-t)) (fun t ↦ h (-t)) (fun t ↦ H (-t))
      qNeg qPos aLow aHigh := by
  obtain ⟨hqPos, hqNeg, haLow, haHigh, hf0, hC2, hh0, hH0, hhNeg, hhPos, hHNeg, hHPos, hb⟩ :=
    (isAsymmetricModelComponent_def _ _ _ _ _ _ _).mp hf
  obtain ⟨hgC2, _, hg_deriv2⟩ := reflection_data hC2
  rw [isAsymmetricModelComponent_def]
  refine ⟨hqNeg, hqPos, haLow, haHigh, fun t ↦ hf0 (-t), hgC2, fun t ↦ hh0 (-t),
    fun t ↦ hH0 (-t), fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ↦ ?_⟩
  · simpa only [abs_neg] using hhPos (-t) (by linarith)
  · simpa only [abs_neg] using hhNeg (-t) (by linarith)
  · simpa only [abs_neg] using hHPos (-t) (by linarith)
  · simpa only [abs_neg] using hHNeg (-t) (by linarith)
  · rw [hg_deriv2]; exact hb (-t)

private lemma integral_gammaWeight_rpow_pos_le {q : ℝ} (hq : 1 < q) {t : ℝ} (ht : 1 ≤ t) :
    (∫ s in (1 : ℝ)..t, gammaWeight |s| ^ ((q - 2) / 2)) ≤
      max (1 / (q - 1)) 1 * gammaWeight |t| ^ ((q - 1) / 2) := by
  have hcont : Continuous fun s : ℝ ↦ gammaWeight |s| ^ ((q - 2) / 2) :=
    continuous_gammaWeight_rpow ((q - 2) / 2)
  by_cases hq2 : q < 2
  · have hsub : ∀ s ∈ Icc (1 : ℝ) t,
        gammaWeight |s| ^ ((q - 2) / 2) ≤ s ^ (q - 2) := fun s hs ↦ by
      have hs1 : 0 < s := by linarith [hs.1]
      have hsq : s ^ 2 ≤ gammaWeight |s| := by rw [gammaWeight_abs]; exact sq_le_gammaWeight s
      have hbase : gammaWeight |s| ^ ((q - 2) / 2) ≤ (s ^ 2) ^ ((q - 2) / 2) :=
        Real.rpow_le_rpow_of_nonpos (pow_pos hs1 2) hsq
          (div_nonpos_of_nonpos_of_nonneg (by linarith) zero_le_two)
      rwa [sq_rpow_half_eq hs1.le] at hbase
    have hint := intervalIntegral.integral_mono_on ht (hcont.intervalIntegrable 1 t)
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < q - 2)) hsub
    rw [integral_rpow (Or.inl (by linarith : -1 < q - 2)), show q - 2 + 1 = q - 1 by ring,
      Real.one_rpow] at hint
    have h1 : (t ^ (q - 1) - 1) / (q - 1) ≤ (1 / (q - 1)) * t ^ (q - 1) := by
      rw [div_eq_inv_mul, one_div]
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (by linarith : 0 ≤ q - 1))
    exact (hint.trans h1).trans (mul_le_mul (le_max_left _ _)
      (rpow_le_gammaWeight_rpow_half (by linarith) (by linarith))
      (Real.rpow_nonneg (by linarith) _) (le_trans zero_le_one (le_max_right _ _)))
  · push Not at hq2
    have hsub : ∀ s ∈ Icc (1 : ℝ) t,
        gammaWeight |s| ^ ((q - 2) / 2) ≤ gammaWeight |t| ^ ((q - 2) / 2) := fun s hs ↦ by
      refine Real.rpow_le_rpow (gammaWeight_pos _).le ?_ (div_nonneg (by linarith) zero_le_two)
      rw [gammaWeight_abs, gammaWeight_abs, gammaWeight_def, gammaWeight_def]
      nlinarith [hs.1, hs.2]
    have hint : (∫ s in (1 : ℝ)..t, gammaWeight |s| ^ ((q - 2) / 2)) ≤
        (t - 1) * gammaWeight |t| ^ ((q - 2) / 2) := by
      simpa [smul_eq_mul] using intervalIntegral.integral_mono_on ht
        (hcont.intervalIntegrable 1 t) (intervalIntegrable_const (μ := volume)) hsub
    have ht1 : t - 1 ≤ gammaWeight |t| ^ (1 / 2 : ℝ) := by
      have h := abs_le_rpow_half_gammaWeight t
      rw [abs_of_nonneg (by linarith)] at h; rw [gammaWeight_abs]; linarith
    calc
      (∫ s in (1 : ℝ)..t, gammaWeight |s| ^ ((q - 2) / 2))
        ≤ gammaWeight |t| ^ (1 / 2 : ℝ) * gammaWeight |t| ^ ((q - 2) / 2) :=
          hint.trans (mul_le_mul_of_nonneg_right ht1 (gammaWeight_rpow_pos _ _).le)
      _ = gammaWeight |t| ^ ((q - 1) / 2) := by
          rw [← Real.rpow_add (gammaWeight_pos _)]; congr 1; ring
      _ ≤ max (1 / (q - 1)) 1 * gammaWeight |t| ^ ((q - 1) / 2) :=
          le_mul_of_one_le_left (gammaWeight_rpow_pos _ _).le (le_max_right _ _)

private lemma IsAsymmetricModelComponent.deriv_bound_pos {f h H : ℝ → ℝ}
    {qPos qNeg aLow aHigh : ℝ} (hf : IsAsymmetricModelComponent f h H qPos qNeg aLow aHigh) :
    ∃ b > 0, ∀ t > (1 : ℝ), |deriv f t| ≤ b * gammaWeight |t| ^ ((qPos - 1) / 2) := by
  obtain ⟨hq, _, _, haHigh, _, hg, hh0, _, _, _, _, hHPos, hbounds⟩ :=
    (isAsymmetricModelComponent_def _ _ _ _ _ _ _).mp hf
  let b : ℝ := |deriv f 1| + aHigh * max (1 / (qPos - 1)) 1 + 1
  have hb : 0 < b := by
    have : 0 ≤ aHigh * max (1 / (qPos - 1)) 1 :=
      mul_nonneg haHigh.le (le_trans zero_le_one (le_max_right _ _))
    linarith [abs_nonneg (deriv f 1)]
  refine ⟨b, hb, fun t ht ↦ ?_⟩
  have hlow : 0 ≤ deriv f t - deriv f 1 := by
    simpa using integral_le_sub_of_Ioi_le (ψ := fun _ ↦ 0) (hasDerivAt_deriv_self hg)
      (continuous_deriv_two hg) continuous_const
      (fun s _ ↦ ((hh0 s).trans_le (hbounds s).1).le) ht.le
  have hup : deriv f t - deriv f 1 ≤
      aHigh * (max (1 / (qPos - 1)) 1 * gammaWeight |t| ^ ((qPos - 1) / 2)) := by
    have hstep := sub_le_integral_of_Ioi_le
      (ψ := fun s ↦ aHigh * gammaWeight |s| ^ ((qPos - 2) / 2))
      (hasDerivAt_deriv_self hg) (continuous_deriv_two hg)
      (continuous_const.mul (continuous_gammaWeight_rpow ((qPos - 2) / 2)))
      (fun s hs ↦ (hbounds s).2.trans (hHPos s hs)) ht.le
    rw [intervalIntegral.integral_const_mul] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_left (integral_gammaWeight_rpow_pos_le hq ht.le)
      haHigh.le)
  have habs : |deriv f t| ≤ |deriv f 1| + (deriv f t - deriv f 1) := by
    calc
      |deriv f t| = |deriv f 1 + (deriv f t - deriv f 1)| := by ring_nf
      _ ≤ |deriv f 1| + |deriv f t - deriv f 1| := abs_add_le _ _
      _ = |deriv f 1| + (deriv f t - deriv f 1) := by rw [abs_of_nonneg hlow]
  exact add_le_const_mul_gammaWeight_rpow (abs_nonneg _)
    (div_nonneg (by linarith) zero_le_two) (by linarith)

private lemma IsAsymmetricModelComponent.val_upper_pos {f h H : ℝ → ℝ}
    {qPos qNeg aLow aHigh : ℝ} (hf : IsAsymmetricModelComponent f h H qPos qNeg aLow aHigh) :
    ∃ cHigh > 0, ∀ t > (1 : ℝ), f t ≤ cHigh * gammaWeight |t| ^ (qPos / 2) := by
  obtain ⟨b, hb, hdb⟩ := hf.deriv_bound_pos
  obtain ⟨hq, _, _, _, hg0, hg, _⟩ := (isAsymmetricModelComponent_def _ _ _ _ _ _ _).mp hf
  let cHigh : ℝ := f 1 + b * max (1 / qPos) 1 + 1
  have hcHigh : 0 < cHigh := by
    have : 0 ≤ b * max (1 / qPos) 1 := mul_nonneg hb.le (le_trans zero_le_one (le_max_right _ _))
    linarith [hg0 1]
  refine ⟨cHigh, hcHigh, fun t ht ↦ ?_⟩
  have hstep := sub_le_integral_of_Ioi_le
    (ψ := fun s ↦ b * gammaWeight |s| ^ ((qPos - 1) / 2))
    (hasDerivAt_self hg) (contDiff_deriv_one hg).continuous
    (continuous_const.mul (continuous_gammaWeight_rpow ((qPos - 1) / 2)))
    (fun s hs ↦ (le_abs_self _).trans (hdb s hs)) ht.le
  rw [intervalIntegral.integral_const_mul] at hstep
  have hpow : (∫ s in (1 : ℝ)..t, gammaWeight |s| ^ ((qPos - 1) / 2)) ≤
      max (1 / qPos) 1 * gammaWeight |t| ^ (qPos / 2) := by
    simpa [show qPos + 1 - 2 = qPos - 1 by ring, show qPos + 1 - 1 = qPos by ring] using
      integral_gammaWeight_rpow_pos_le (q := qPos + 1) (by linarith) ht.le
  have hint_ub := hstep.trans (mul_le_mul_of_nonneg_left hpow hb.le)
  exact add_le_const_mul_gammaWeight_rpow (hg0 1) (div_nonneg (by linarith) zero_le_two)
    (by linarith)

private lemma integral_rpow_pos_ge {q : ℝ} (hq : 1 < q) {aLow : ℝ} (haLow : 0 < aLow) :
    ∃ k > 0, ∀ t ≥ (1 : ℝ),
      k * (t ^ (q - 1) - 1) ≤ ∫ s in (1 : ℝ)..t, aLow * gammaWeight |s| ^ ((q - 2) / 2) := by
  let c0 : ℝ := min 1 (2 ^ ((q - 2) / 2))
  have hc0 : 0 < c0 := lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two _)
  let k : ℝ := aLow * c0 / (q - 1)
  have hk : 0 < k := div_pos (mul_pos haLow hc0) (by linarith)
  refine ⟨k, hk, fun t ht ↦ ?_⟩
  have hr_cont : Continuous fun s : ℝ ↦ aLow * gammaWeight |s| ^ ((q - 2) / 2) :=
    continuous_const.mul (continuous_gammaWeight_rpow ((q - 2) / 2))
  have hl_int : IntervalIntegrable (fun s : ℝ ↦ aLow * c0 * s ^ (q - 2)) volume 1 t :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < q - 2)).const_mul (aLow * c0)
  have hmono : ∀ s ∈ Icc (1 : ℝ) t,
      aLow * c0 * s ^ (q - 2) ≤ aLow * gammaWeight |s| ^ ((q - 2) / 2) := fun s hs ↦ by
    have hs0 : 0 < s := by linarith [hs.1]
    have hpow_s : c0 * s ^ (q - 2) ≤ gammaWeight |s| ^ ((q - 2) / 2) := by
      by_cases hq2 : 2 ≤ q
      · exact (mul_le_of_le_one_left (Real.rpow_nonneg hs0.le _) (min_le_left _ _)).trans
          (rpow_le_gammaWeight_rpow_half hs0.le (by linarith))
      · push Not at hq2
        have hgam_le : gammaWeight |s| ≤ 2 * s ^ 2 := by
          rw [gammaWeight_abs, gammaWeight_def]; nlinarith [hs.1]
        have hbase : (2 * s ^ 2) ^ ((q - 2) / 2) ≤ gammaWeight |s| ^ ((q - 2) / 2) :=
          Real.rpow_le_rpow_of_nonpos (gammaWeight_pos |s|) hgam_le
            (div_nonpos_of_nonpos_of_nonneg (by linarith) zero_le_two)
        rw [Real.mul_rpow zero_le_two (sq_nonneg s), sq_rpow_half_eq hs0.le] at hbase
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
          (Real.rpow_nonneg hs0.le _)).trans hbase
    calc
      aLow * c0 * s ^ (q - 2) = aLow * (c0 * s ^ (q - 2)) := by ring
      _ ≤ aLow * gammaWeight |s| ^ ((q - 2) / 2) := mul_le_mul_of_nonneg_left hpow_s haLow.le
  have hint := intervalIntegral.integral_mono_on ht hl_int (hr_cont.intervalIntegrable 1 t) hmono
  have hval : (∫ s in (1 : ℝ)..t, aLow * c0 * s ^ (q - 2)) = k * (t ^ (q - 1) - 1) := by
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < q - 2)),
      show q - 2 + 1 = q - 1 by ring, Real.one_rpow]
    dsimp [k]; ring
  exact hval ▸ hint

private lemma IsAsymmetricModelComponent.val_lower_pos {f h H : ℝ → ℝ}
    {qPos qNeg aLow aHigh : ℝ} (hf : IsAsymmetricModelComponent f h H qPos qNeg aLow aHigh) :
    Tendsto (fun t ↦ |deriv f t|) atTop atTop ∧
      ∃ c4 > 0, ∃ T ≥ (1 : ℝ), ∀ t ≥ T, c4 * gammaWeight |t| ^ (qPos / 2) ≤ f t := by
  obtain ⟨hq, _, haLow, _, hg0, hg, _, _, _, hhPos, _, _, hbounds⟩ :=
    (isAsymmetricModelComponent_def _ _ _ _ _ _ _).mp hf
  obtain ⟨k, hk, hint_k⟩ := integral_rpow_pos_ge hq haLow
  have hderiv_lb : ∀ t ≥ (1 : ℝ), deriv f 1 + k * (t ^ (qPos - 1) - 1) ≤ deriv f t := fun t ht ↦ by
    have hint_ge := integral_le_sub_of_Ioi_le
      (ψ := fun s ↦ aLow * gammaWeight |s| ^ ((qPos - 2) / 2))
      (hasDerivAt_deriv_self hg) (continuous_deriv_two hg)
      (continuous_const.mul (continuous_gammaWeight_rpow ((qPos - 2) / 2)))
      (fun s hs ↦ (hhPos s hs).trans (hbounds s).1) ht
    linarith [hint_k t ht]
  have htend_rpow : Tendsto (fun t : ℝ ↦ t ^ (qPos - 1)) atTop atTop :=
    tendsto_rpow_atTop (by linarith : 0 < qPos - 1)
  have htend_lb : Tendsto (fun t : ℝ ↦ deriv f 1 + k * (t ^ (qPos - 1) - 1)) atTop atTop :=
    tendsto_const_nhds.add_atTop ((htend_rpow.atTop_add tendsto_const_nhds).const_mul_atTop hk)
  have htend_deriv : Tendsto (fun t : ℝ ↦ |deriv f t|) atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_ge_atTop (1 : ℝ) |>.mono fun t ht ↦
      (hderiv_lb t ht).trans (le_abs_self _)) htend_lb
  obtain ⟨T0, hT0⟩ := eventually_atTop.mp
    (htend_rpow.eventually_ge_atTop ((2 * (|deriv f 1| + k)) / k))
  let T1 : ℝ := max T0 2
  have hT1_ge2 : 2 ≤ T1 := le_max_right _ _
  have hT1_deriv : ∀ t ≥ T1, (k / 2) * t ^ (qPos - 1) ≤ deriv f t := fun t ht ↦ by
    have hpow := hT0 t ((le_max_left _ _).trans ht)
    have h1 : |deriv f 1| + k ≤ (k / 2) * t ^ (qPos - 1) := by
      convert mul_le_mul_of_nonneg_left hpow (half_pos hk).le using 1
      field_simp [hk.ne']
    linarith [neg_abs_le (deriv f 1), hderiv_lb t (by linarith)]
  have hg_rpow_lb : ∀ t ≥ T1, (k / (2 * qPos)) * (t ^ qPos - T1 ^ qPos) ≤ f t := fun t ht ↦ by
    have hc1 : Continuous (deriv f) := (contDiff_deriv_one hg).continuous
    have hftc : ∫ s in T1..t, deriv f s = f t - f T1 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_self hg x)
        (hc1.intervalIntegrable T1 t)
    have hl2 : IntervalIntegrable (fun s : ℝ ↦ (k / 2) * s ^ (qPos - 1)) volume T1 t :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < qPos - 1)).const_mul (k / 2)
    have hint := intervalIntegral.integral_mono_on ht hl2 (hc1.intervalIntegrable T1 t)
      fun s hs ↦ hT1_deriv s hs.1
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < qPos - 1)),
      show qPos - 1 + 1 = qPos by ring] at hint
    have heq : (k / (2 * qPos)) * (t ^ qPos - T1 ^ qPos) =
        k / 2 * ((t ^ qPos - T1 ^ qPos) / qPos) := by ring
    linarith [hg0 T1]
  have hhalf_q : (1 / 2 : ℝ) ^ qPos < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  let c4_pow : ℝ := (k / (2 * qPos)) * (1 - (1 / 2 : ℝ) ^ qPos)
  have hc4_pow : 0 < c4_pow := mul_pos (div_pos hk (by linarith)) (sub_pos.mpr hhalf_q)
  let c4 : ℝ := c4_pow * 2 ^ (-(qPos / 2))
  have hc4 : 0 < c4 := mul_pos hc4_pow (Real.rpow_pos_of_pos zero_lt_two _)
  refine ⟨htend_deriv, c4, hc4, 2 * T1, by linarith, fun t ht ↦ ?_⟩
  have ht0 : 0 < t := by linarith
  have hdiv : T1 / t ≤ 1 / 2 := by rw [div_le_div_iff₀ ht0 zero_lt_two]; linarith
  have hT1_le : T1 ^ qPos ≤ (1 / 2 : ℝ) ^ qPos * t ^ qPos := by
    rw [← div_le_iff₀ (Real.rpow_pos_of_pos ht0 qPos), ← Real.div_rpow (by linarith) ht0.le]
    exact Real.rpow_le_rpow (by positivity) hdiv (by linarith)
  have hg_t : c4_pow * t ^ qPos ≤ f t := by
    calc
      c4_pow * t ^ qPos
        = (k / (2 * qPos)) * ((1 - (1 / 2 : ℝ) ^ qPos) * t ^ qPos) := by dsimp [c4_pow]; ring
      _ ≤ (k / (2 * qPos)) * (t ^ qPos - T1 ^ qPos) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_pos hk (by linarith : 0 < 2 * qPos)).le
      _ ≤ f t := hg_rpow_lb t (by linarith)
  have hpow_le : gammaWeight |t| ^ (qPos / 2) ≤ 2 ^ (qPos / 2) * t ^ qPos := by
    simpa [abs_of_pos ht0] using gammaWeight_rpow_half_le (t := t) (p := qPos)
      (by rw [abs_of_pos ht0]; linarith) (by linarith)
  have h2neg : c4 * 2 ^ (qPos / 2) = c4_pow := by
    dsimp [c4]
    rw [mul_assoc, ← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero, mul_one]
  calc
    c4 * gammaWeight |t| ^ (qPos / 2)
      ≤ c4 * (2 ^ (qPos / 2) * t ^ qPos) := mul_le_mul_of_nonneg_left hpow_le hc4.le
    _ = c4_pow * t ^ qPos := by rw [← mul_assoc, h2neg]
    _ ≤ f t := hg_t

private lemma IsAsymmetricModelComponent.large_bounds_pos {f h H : ℝ → ℝ}
    {qPos qNeg aLow aHigh : ℝ} (hf : IsAsymmetricModelComponent f h H qPos qNeg aLow aHigh) :
    Tendsto (fun t ↦ |deriv f t|) atTop atTop ∧
      (∃ c1 c2 c3 c4 c5 T : ℝ, 0 < c1 ∧ 0 < c2 ∧ 0 < c3 ∧ 0 < c4 ∧ 0 < c5 ∧ 1 ≤ T ∧
        ∀ t ≥ T,
          c1 * gammaWeight |t| * deriv (deriv f) t ≤ f t ∧
          f t ≤ c2 * deriv (deriv f) t * gammaWeight |t| ∧
          deriv f t ^ 2 ≤ c3 * deriv (deriv f) t * f t ∧
          c4 * gammaWeight |t| ^ (qPos / 2) ≤ f t ∧
          f t ≤ c5 * gammaWeight |t| ^ (qPos / 2)) := by
  obtain ⟨_, _, haLow, haHigh, _, _, hh0, _, _, hhPos, _, hHPos, hbounds⟩ :=
    (isAsymmetricModelComponent_def _ _ _ _ _ _ _).mp hf
  obtain ⟨htend_deriv, c4, hc4, T0, hT0, hgam_lb⟩ := hf.val_lower_pos
  obtain ⟨c5, hc5, hc5_ub⟩ := hf.val_upper_pos
  obtain ⟨b, hb, hb_ub⟩ := hf.deriv_bound_pos
  let c1 : ℝ := c4 / aHigh
  let c2 : ℝ := c5 / aLow
  let c3 : ℝ := b ^ 2 / (aLow * c4)
  refine ⟨htend_deriv, c1, c2, c3, c4, c5, max T0 2, div_pos hc4 haHigh, div_pos hc5 haLow,
    div_pos (sq_pos_of_pos hb) (mul_pos haLow hc4), hc4, hc5,
    hT0.trans (le_max_left _ _), fun t ht ↦ ?_⟩
  have ht1 : 1 < t := lt_of_lt_of_le one_lt_two ((le_max_right _ _).trans ht)
  have hlb : aLow * gammaWeight |t| ^ ((qPos - 2) / 2) ≤ deriv (deriv f) t :=
    (hhPos t ht1).trans (hbounds t).1
  have hub : deriv (deriv f) t ≤ aHigh * gammaWeight |t| ^ ((qPos - 2) / 2) :=
    (hbounds t).2.trans (hHPos t ht1)
  have hgl := hgam_lb t ((le_max_left _ _).trans ht)
  have hgu := hc5_ub t ht1
  have hsplit_q : gammaWeight |t| * gammaWeight |t| ^ ((qPos - 2) / 2) =
      gammaWeight |t| ^ (qPos / 2) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (gammaWeight |t|)]
    rw [← Real.rpow_add (gammaWeight_pos _)]; congr 1; ring
  have hsplit_sq : (gammaWeight |t| ^ ((qPos - 1) / 2)) ^ 2 =
      gammaWeight |t| ^ ((qPos - 2) / 2) * gammaWeight |t| ^ (qPos / 2) := by
    rw [← Real.rpow_natCast (gammaWeight |t| ^ ((qPos - 1) / 2)) 2,
      ← Real.rpow_mul (gammaWeight_pos _).le, ← Real.rpow_add (gammaWeight_pos _)]
    congr 1; push_cast; ring
  refine ⟨?_, ?_, ?_, hgl, hgu⟩
  · calc
      c1 * gammaWeight |t| * deriv (deriv f) t
        ≤ c1 * gammaWeight |t| * (aHigh * gammaWeight |t| ^ ((qPos - 2) / 2)) :=
            mul_le_mul_of_nonneg_left hub
              (mul_nonneg (div_pos hc4 haHigh).le (gammaWeight_pos _).le)
      _ = c4 * gammaWeight |t| ^ (qPos / 2) := by
            rw [show c1 * gammaWeight |t| * (aHigh * gammaWeight |t| ^ ((qPos - 2) / 2)) =
              (c1 * aHigh) * (gammaWeight |t| * gammaWeight |t| ^ ((qPos - 2) / 2)) by ring,
              hsplit_q]
            dsimp [c1]; field_simp [haHigh.ne']
      _ ≤ f t := hgl
  · calc
      f t ≤ c5 * gammaWeight |t| ^ (qPos / 2) := hgu
      _ = (c2 * gammaWeight |t|) * (aLow * gammaWeight |t| ^ ((qPos - 2) / 2)) := by
            rw [← hsplit_q]; dsimp [c2]; field_simp [haLow.ne']
      _ ≤ (c2 * gammaWeight |t|) * deriv (deriv f) t :=
            mul_le_mul_of_nonneg_left hlb (mul_nonneg (div_pos hc5 haLow).le (gammaWeight_pos _).le)
      _ = c2 * deriv (deriv f) t * gammaWeight |t| := by ring
  · have hsq : deriv f t ^ 2 ≤ b ^ 2 * (gammaWeight |t| ^ ((qPos - 1) / 2)) ^ 2 := by
      rw [← sq_abs (deriv f t), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb_ub t ht1) 2
    calc
      deriv f t ^ 2
        ≤ b ^ 2 * (gammaWeight |t| ^ ((qPos - 2) / 2) * gammaWeight |t| ^ (qPos / 2)) := by
            simpa only [hsplit_sq] using hsq
      _ = c3 * (aLow * gammaWeight |t| ^ ((qPos - 2) / 2)) *
            (c4 * gammaWeight |t| ^ (qPos / 2)) := by dsimp [c3]; field_simp [haLow.ne', hc4.ne']
      _ ≤ c3 * deriv (deriv f) t * f t := by
            have hc3 : 0 ≤ c3 := (div_pos (sq_pos_of_pos hb) (mul_pos haLow hc4)).le
            exact mul_le_mul (mul_le_mul_of_nonneg_left hlb hc3) hgl
              (mul_nonneg hc4.le (gammaWeight_rpow_pos _ _).le)
              (mul_nonneg hc3 ((hh0 t).trans_le (hbounds t).1).le)

/-- First-derivative upper growth bound on `{t < -1} ∪ {t > 1}` for any asymmetrical model
component `IsAsymmetricModelComponent f h H qPos qNeg aLow aHigh`. -/
theorem IsAsymmetricModelComponent.deriv_bound {f h H : ℝ → ℝ} {qPos qNeg aLow aHigh : ℝ}
    (hf : IsAsymmetricModelComponent f h H qPos qNeg aLow aHigh) :
    ∃ b > 0,
      (∀ t < (-1 : ℝ), |deriv f t| ≤ b * gammaWeight |t| ^ ((qNeg - 1) / 2)) ∧
      (∀ t > (1 : ℝ), |deriv f t| ≤ b * gammaWeight |t| ^ ((qPos - 1) / 2)) := by
  have hC2 := ((isAsymmetricModelComponent_def _ _ _ _ _ _ _).mp hf).2.2.2.2.2.1
  obtain ⟨_, hg_deriv, _⟩ := reflection_data hC2
  obtain ⟨bPos, hbPos, hPos⟩ := hf.deriv_bound_pos
  obtain ⟨bNeg, _, hNeg⟩ := hf.reflect.deriv_bound_pos
  refine ⟨max bPos bNeg, lt_max_of_lt_left hbPos, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h := hNeg (-t) (by linarith)
    rw [hg_deriv (-t), neg_neg, abs_neg, abs_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (gammaWeight_rpow_pos _ _).le)
  · exact (hPos t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (gammaWeight_rpow_pos _ _).le)

/-- Upper power-growth bound on `{t < -1} ∪ {t > 1}` for any asymmetrical model component
`IsAsymmetricModelComponent f h H qPos qNeg aLow aHigh`. -/
theorem IsAsymmetricModelComponent.val_upper_bound {f h H : ℝ → ℝ} {qPos qNeg aLow aHigh : ℝ}
    (hf : IsAsymmetricModelComponent f h H qPos qNeg aLow aHigh) :
    ∃ cHigh > 0,
      (∀ t < (-1 : ℝ), f t ≤ cHigh * gammaWeight |t| ^ (qNeg / 2)) ∧
      (∀ t > (1 : ℝ), f t ≤ cHigh * gammaWeight |t| ^ (qPos / 2)) := by
  obtain ⟨cPos, hcPos, hPos⟩ := hf.val_upper_pos
  obtain ⟨cNeg, _, hNeg⟩ := hf.reflect.val_upper_pos
  refine ⟨max cPos cNeg, lt_max_of_lt_left hcPos, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h := hNeg (-t) (by linarith)
    simp only [neg_neg, abs_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (gammaWeight_rpow_pos _ _).le)
  · exact (hPos t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (gammaWeight_rpow_pos _ _).le)

/-- Two-sided asymmetrical power-growth bounds for `|t|` sufficiently large under
`IsAsymmetricModelComponent f h H qPos qNeg aLow aHigh`. -/
theorem IsAsymmetricModelComponent.val_bounds_large {f h H : ℝ → ℝ} {qPos qNeg aLow aHigh : ℝ}
    (hf : IsAsymmetricModelComponent f h H qPos qNeg aLow aHigh) :
    ∃ cLow > 0, ∃ cHigh > 0, ∃ T ≥ (1 : ℝ), ∀ t, T ≤ |t| →
      cLow * gammaAsymPow qPos qNeg t ≤ f t ∧ f t ≤ cHigh * gammaAsymPow qPos qNeg t := by
  obtain ⟨_, _, _, _, c4p, c5p, Tp, _, _, _, hc4p, hc5p, hTp1, hp_all⟩ := hf.large_bounds_pos
  obtain ⟨_, _, _, _, c4n, c5n, Tn, _, _, _, hc4n, _, _, hn_all⟩ := hf.reflect.large_bounds_pos
  refine ⟨min c4p c4n, lt_min hc4p hc4n, max c5p c5n, lt_max_of_lt_left hc5p,
    max Tp Tn, le_trans hTp1 (le_max_left _ _), fun t ht ↦ ?_⟩
  rcases le_or_gt 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at ht
    have h := hp_all t ((le_max_left Tp Tn).trans ht)
    rw [gammaAsymPow_of_nonneg ht0]
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _)
      (gammaWeight_rpow_pos _ _).le).trans h.2.2.2.1,
      h.2.2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (gammaWeight_rpow_pos _ _).le)⟩
  · have h := hn_all (-t) ((le_max_right Tp Tn).trans (by rwa [abs_of_neg ht0] at ht))
    simp only [neg_neg, abs_neg] at h
    rw [gammaAsymPow_of_neg ht0]
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _)
      (gammaWeight_rpow_pos _ _).le).trans h.2.2.2.1,
      h.2.2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (gammaWeight_rpow_pos _ _).le)⟩

/-- Counterexample showing that `IsAsymmetricModelComponent` does not imply a positive lower
bound uniformly on `{t > 1}`: $f(t) = (t - 2)^2$ satisfies
`IsAsymmetricModelComponent f h H 2 2 2 2` with $h = H = 2$, yet $f(2) = 0$ violates
$\underline{c}\,\Gamma(|t|) \le f(t)$ at $t = 2 > 1$ for every $\underline{c} > 0$. -/
theorem asymmetrical_splitting_eq_in13_counterexample :
    let f : ℝ → ℝ := fun t ↦ (t - 2) ^ 2
    let h : ℝ → ℝ := fun _ ↦ 2
    let H : ℝ → ℝ := fun _ ↦ 2
    IsAsymmetricModelComponent f h H 2 2 2 2 ∧
      ¬ ∃ cLow > 0, ∀ t > (1 : ℝ), cLow * gammaWeight |t| ^ ((2 : ℝ) / 2) ≤ f t := by
  intro f h H
  have hderiv1 : deriv f = fun t : ℝ ↦ 2 * (t - 2) := funext fun t ↦ by
    have hd : HasDerivAt f (2 * (t - 2)) t := by
      simpa [Function.comp_def, f] using (hasDerivAt_pow 2 (t - 2)).comp t
        ((hasDerivAt_id t).sub_const 2)
    exact hd.deriv
  have hderiv2 : ∀ t : ℝ, deriv (deriv f) t = 2 := fun t ↦ by
    rw [hderiv1]
    have hd : HasDerivAt (fun s : ℝ ↦ 2 * (s - 2)) 2 t := by
      simpa using ((hasDerivAt_id t).sub_const 2).const_mul 2
    exact hd.deriv
  refine ⟨?_, ?_⟩
  · rw [isAsymmetricModelComponent_def]
    refine ⟨one_lt_two, one_lt_two, zero_lt_two, zero_lt_two, fun _ ↦ sq_nonneg _,
      by change ContDiff ℝ 2 fun t : ℝ ↦ (t - 2) ^ 2; fun_prop,
      fun _ ↦ zero_lt_two, fun _ ↦ zero_lt_two,
      fun _ _ ↦ by simp [h], fun _ _ ↦ by simp [h],
      fun _ _ ↦ by simp [H], fun _ _ ↦ by simp [H], fun t ↦ by simp [h, H, hderiv2 t]⟩
  · rintro ⟨cLow, hcLow, hbound⟩
    have h2 := hbound 2 one_lt_two
    have hg2 : gammaWeight |(2 : ℝ)| ^ ((2 : ℝ) / 2) = 5 := by simp; norm_num
    rw [show f 2 = 0 by simp [f], hg2] at h2
    linarith

/-- Every asymmetrical model component `IsAsymmetricModelComponent f h H qPos qNeg aLow aHigh`
satisfies the general regular growth hypotheses `IsRegularGrowthComponent f 0 0 qPos qNeg`. -/
theorem IsAsymmetricModelComponent.toIsRegularGrowthComponent {f h H : ℝ → ℝ}
    {qPos qNeg aLow aHigh : ℝ}
    (hf : IsAsymmetricModelComponent f h H qPos qNeg aLow aHigh) :
    IsRegularGrowthComponent f 0 0 qPos qNeg := by
  obtain ⟨hqPos, hqNeg, _, _, hf0, hC2, hhpos, _, _, _, _, _, hbounds⟩ :=
    (isAsymmetricModelComponent_def _ _ _ _ _ _ _).mp hf
  have hf2_pos : ∀ t, 0 < deriv (deriv f) t := fun t ↦ (hhpos t).trans_le (hbounds t).1
  obtain ⟨htend_pos, c1p, c2p, c3p, _, _, Tp, hc1p, hc2p, hc3p, _, _, hTp1, hp_all⟩ :=
    hf.large_bounds_pos
  obtain ⟨_, hg_deriv, hg_deriv2⟩ := reflection_data hC2
  obtain ⟨htend_neg_aux, c1n, c2n, c3n, _, _, Tn, hc1n, _, _, _, _, _, hn_all⟩ :=
    hf.reflect.large_bounds_pos
  have htend_neg : Tendsto (fun t : ℝ ↦ |deriv f t|) atBot atTop :=
    (htend_neg_aux.comp tendsto_neg_atBot_atTop).congr fun t ↦ by simp [hg_deriv (-t), abs_neg]
  have hpoly : ∃ s : ℝ, 0 < s ∧ ∃ c > 0, ∃ T > 0, ∀ t, T ≤ |t| → f t ≤ c * |t| ^ s := by
    obtain ⟨cHigh, hcHigh, hneg_ub, hpos_ub⟩ := hf.val_upper_bound
    let s : ℝ := max qPos qNeg
    have hs : 0 < s := by positivity
    let c : ℝ := cHigh * 2 ^ (s / 2)
    refine ⟨s, hs, c, mul_pos hcHigh (Real.rpow_pos_of_pos zero_lt_two _), 2, zero_lt_two,
      fun t ht ↦ ?_⟩
    have hpow_le : gammaWeight |t| ^ (s / 2) ≤ 2 ^ (s / 2) * |t| ^ s :=
      gammaWeight_rpow_half_le (by linarith) hs.le
    have hf_ub : f t ≤ cHigh * gammaWeight |t| ^ (s / 2) := by
      have hne : t ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at ht; linarith
      rcases lt_or_gt_of_ne hne with ht0 | ht0
      · exact (hneg_ub t (by rw [abs_of_neg ht0] at ht; linarith)).trans
          (mul_le_mul_of_nonneg_left (gammaWeight_rpow_le_gammaWeight_rpow
            (div_le_div_of_nonneg_right (le_max_right _ _) zero_le_two) _) hcHigh.le)
      · exact (hpos_ub t (by rw [abs_of_pos ht0] at ht; linarith)).trans
          (mul_le_mul_of_nonneg_left (gammaWeight_rpow_le_gammaWeight_rpow
            (div_le_div_of_nonneg_right (le_max_left _ _) zero_le_two) _) hcHigh.le)
    calc
      f t ≤ cHigh * gammaWeight |t| ^ (s / 2) := hf_ub
      _ ≤ cHigh * (2 ^ (s / 2) * |t| ^ s) := mul_le_mul_of_nonneg_left hpow_le hcHigh.le
      _ = c * |t| ^ s := by ring
  rw [isRegularGrowthComponent_def]
  refine ⟨hf0, hC2, hf2_pos, htend_pos, htend_neg, hpoly, hqPos, hqNeg, le_rfl, le_rfl,
    by norm_num, ?_, hf.val_bounds_large⟩
  refine ⟨min c1p c1n, lt_min hc1p hc1n, max c2p c2n, lt_max_of_lt_left hc2p,
    max c3p c3n, lt_max_of_lt_left hc3p, max Tp Tn, le_trans hTp1 (le_max_left _ _),
    fun t ht ↦ ?_⟩
  have hscale : ∀ {a b c : ℝ}, min c1p c1n ≤ a → b ≤ max c2p c2n → c ≤ max c3p c3n →
      a * gammaWeight |t| * deriv (deriv f) t ≤ f t →
      f t ≤ b * deriv (deriv f) t * gammaWeight |t| →
      deriv f t ^ 2 ≤ c * deriv (deriv f) t * f t →
      min c1p c1n * gammaWeight |t| ^ ((1 : ℝ) - 0) * deriv (deriv f) t ≤ f t ∧
        f t ≤ max c2p c2n * deriv (deriv f) t * gammaWeight |t| ^ ((1 : ℝ) + 0) ∧
        deriv f t ^ 2 ≤ max c3p c3n * deriv (deriv f) t * f t * gammaWeight |t| ^ (0 : ℝ) := by
    intro a b c ha hb hc h1 h2 h3
    simp only [sub_zero, add_zero, Real.rpow_one, Real.rpow_zero, mul_one]
    exact ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (gammaWeight_pos _).le)
      (hf2_pos t).le).trans h1,
      h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (hf2_pos t).le)
        (gammaWeight_pos _).le),
      h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (hf2_pos t).le)
        (hf0 t))⟩
  rcases le_or_gt 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at ht
    obtain ⟨h1, h2, h3, -, -⟩ := hp_all t ((le_max_left Tp Tn).trans ht)
    exact hscale (min_le_left _ _) (le_max_left _ _) (le_max_left _ _) h1 h2 h3
  · obtain ⟨h1, h2, h3, -, -⟩ := hn_all (-t)
      ((le_max_right Tp Tn).trans (by rwa [abs_of_neg ht0] at ht))
    simp only [neg_neg, abs_neg, hg_deriv, hg_deriv2, neg_sq] at h1 h2 h3
    exact hscale (min_le_right _ _) (le_max_right _ _) (le_max_right _ _) h1 h2 h3

/-- Global polynomial bound `f t ≤ C * (gammaWeight |t|) ^ τ` derived from
`IsRegularGrowthComponent`. -/
theorem IsRegularGrowthComponent.exists_le_mul_gammaWeight_rpow {f : ℝ → ℝ}
    {delta theta qPos qNeg : ℝ} (hf : IsRegularGrowthComponent f delta theta qPos qNeg) :
    ∃ C > 0, ∃ τ > (0 : ℝ), ∀ t : ℝ, f t ≤ C * gammaWeight |t| ^ τ := by
  rw [isRegularGrowthComponent_def] at hf
  rcases hf with ⟨_, hC2, _, _, _, ⟨s, hs, c, _, T, hT, hpoly⟩, _⟩
  obtain ⟨t0, _, ht0_max⟩ := isCompact_Icc.exists_isMaxOn (s := Icc (-T) T)
    ⟨0, by linarith, by linarith⟩ hC2.continuous.continuousOn
  let C : ℝ := max c (max (f t0) 1)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, hC, s, hs, fun t ↦ ?_⟩
  by_cases hbig : T ≤ |t|
  · have h2 : |t| ^ s ≤ gammaWeight |t| ^ s := by
      refine Real.rpow_le_rpow (abs_nonneg t) ?_ hs.le
      have : |t| ≤ 1 + |t| ^ 2 := by nlinarith [abs_nonneg t]
      simpa only [gammaWeight_apply, sq_abs] using this
    exact (hpoly t hbig).trans
      (mul_le_mul (le_max_left _ _) h2 (Real.rpow_nonneg (abs_nonneg t) s) hC.le)
  · push Not at hbig
    have hle : f t ≤ f t0 := ht0_max (abs_le.mp hbig.le)
    have h1 : f t0 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    exact hle.trans (h1.trans (le_mul_of_one_le_right hC.le
      (one_le_gammaWeight_rpow hs.le |t|)))

/-- Under `IsRegularGrowthComponent`, `f t → ∞` as `|t| → ∞`. -/
theorem IsRegularGrowthComponent.tendsto_atTop_and_atBot {f : ℝ → ℝ}
    {delta theta qPos qNeg : ℝ} (hf : IsRegularGrowthComponent f delta theta qPos qNeg) :
    Tendsto f atTop atTop ∧ Tendsto f atBot atTop := by
  rw [isRegularGrowthComponent_def] at hf
  rcases hf with ⟨_, _, _, _, _, _, hqPos, hqNeg, _, _, _, _, ⟨c4, hc4, _, _, T, _, h3⟩⟩
  have hgam_tend : ∀ (l : Filter ℝ) (p : ℝ), Tendsto abs l atTop → 0 < p →
      Tendsto (fun t : ℝ ↦ c4 * gammaWeight |t| ^ p) l atTop := fun l p habs hp ↦ by
    have hsq : Tendsto (fun t : ℝ ↦ gammaWeight |t|) l atTop := by
      simpa only [gammaWeight_apply, Function.comp_apply] using
        tendsto_const_nhds.add_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp habs)
    exact ((tendsto_rpow_atTop hp).comp hsq).const_mul_atTop hc4
  refine ⟨?_, ?_⟩
  · refine tendsto_atTop_mono' atTop (eventually_ge_atTop (max T 0) |>.mono fun t ht ↦ ?_)
      (hgam_tend atTop (qPos / 2) tendsto_abs_atTop_atTop (by positivity))
    have htT : T ≤ |t| := (le_max_left T 0).trans ht |>.trans (le_abs_self t)
    simpa [gammaAsymPow_of_nonneg ((le_max_right T 0).trans ht)] using (h3 t htT).1
  · refine tendsto_atTop_mono' atBot (eventually_le_atBot (-(max T 1)) |>.mono fun t ht ↦ ?_)
      (hgam_tend atBot (qNeg / 2) tendsto_abs_atBot_atTop (by positivity))
    have htneg : t < 0 := by linarith [le_max_right T 1]
    have htT : T ≤ |t| := by rw [abs_of_neg htneg]; linarith [le_max_left T 1]
    simpa [gammaAsymPow_of_neg htneg] using (h3 t htT).1

/-- Strict convexity on `ℝ` under `IsRegularGrowthComponent`. -/
theorem IsRegularGrowthComponent.strictConvex {f : ℝ → ℝ}
    {delta theta qPos qNeg : ℝ} (hf : IsRegularGrowthComponent f delta theta qPos qNeg) :
    StrictConvexOn ℝ univ f :=
  strictConvexOn_univ_of_deriv2_pos hf.contDiff.continuous fun t ↦ by
    change 0 < deriv (deriv f) t
    exact hf.secondDeriv_pos t

/-- Convexity on `ℝ` under `IsRegularGrowthComponent`. -/
theorem IsRegularGrowthComponent.convexOn {f : ℝ → ℝ}
    {delta theta qPos qNeg : ℝ} (hf : IsRegularGrowthComponent f delta theta qPos qNeg) :
    ConvexOn ℝ univ f :=
  hf.strictConvex.convexOn

/-- Positive uniform lower bound on $f''(t)$ over any bounded interval $[-T, T]$ under
`IsRegularGrowthComponent`. -/
theorem IsRegularGrowthComponent.exists_pos_le_secondDeriv_on_Icc {f : ℝ → ℝ}
    {delta theta qPos qNeg : ℝ} (hf : IsRegularGrowthComponent f delta theta qPos qNeg)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ m > 0, ∀ t ∈ Icc (-T) T, m ≤ deriv (deriv f) t := by
  have hcont : ContinuousOn (deriv (deriv f)) (Icc (-T) T) :=
    (continuous_deriv_two hf.contDiff).continuousOn
  obtain ⟨t0, _, ht0⟩ := isCompact_Icc.exists_isMinOn ⟨0, by linarith, hT⟩ hcont
  exact ⟨deriv (deriv f) t0, hf.secondDeriv_pos t0, fun t ht ↦ ht0 ht⟩

end ComponentProperties

/-! ### Non-vacuity witnesses with genuinely asymmetrical growth -/

section Witnesses

/-- Smooth positive weight interpolating between $\Gamma^{(q^--2)/2}(t)$ on $t \le 0$ and
$\Gamma^{(q^+-2)/2}(t)$ on $t \ge 1$. -/
def asymmetricSecondDeriv (qPos qNeg t : ℝ) : ℝ :=
  gammaWeight t ^ ((qPos - 2) / 2) * Real.smoothTransition t +
    gammaWeight t ^ ((qNeg - 2) / 2) * (1 - Real.smoothTransition t)

/-- Definitional formula for `asymmetricSecondDeriv`. -/
theorem asymmetricSecondDeriv_def (qPos qNeg t : ℝ) :
    asymmetricSecondDeriv qPos qNeg t =
      gammaWeight t ^ ((qPos - 2) / 2) * Real.smoothTransition t +
        gammaWeight t ^ ((qNeg - 2) / 2) * (1 - Real.smoothTransition t) := by
  rfl

/-- `asymmetricSecondDeriv` is strictly positive everywhere on `ℝ`. -/
theorem asymmetricSecondDeriv_pos (qPos qNeg t : ℝ) :
    0 < asymmetricSecondDeriv qPos qNeg t := by
  rw [asymmetricSecondDeriv_def]
  have hp1 : 0 < gammaWeight t ^ ((qPos - 2) / 2) := gammaWeight_rpow_pos _ _
  have hp2 : 0 < gammaWeight t ^ ((qNeg - 2) / 2) := gammaWeight_rpow_pos _ _
  have hs0 : 0 ≤ Real.smoothTransition t := Real.smoothTransition.nonneg t
  have hs1 : Real.smoothTransition t ≤ 1 := Real.smoothTransition.le_one t
  by_cases h : Real.smoothTransition t = 0
  · rw [h, mul_zero, zero_add, sub_zero, mul_one]; exact hp2
  · have hpos : 0 < Real.smoothTransition t := lt_of_le_of_ne hs0 (Ne.symm h)
    exact add_pos_of_pos_of_nonneg (mul_pos hp1 hpos) (mul_nonneg hp2.le (by linarith))

/-- `asymmetricSecondDeriv` is smooth on `ℝ`. -/
theorem contDiff_asymmetricSecondDeriv (qPos qNeg : ℝ) {m : ℕ∞} :
    ContDiff ℝ m (asymmetricSecondDeriv qPos qNeg) := by
  change ContDiff ℝ m fun t : ℝ ↦
    gammaWeight t ^ ((qPos - 2) / 2) * Real.smoothTransition t +
      gammaWeight t ^ ((qNeg - 2) / 2) * (1 - Real.smoothTransition t)
  have h1 : ContDiff ℝ m fun t : ℝ ↦ gammaWeight t ^ ((qPos - 2) / 2) :=
    (contDiff_gammaWeight (m := m)).rpow_const_of_ne fun t ↦ (gammaWeight_pos t).ne'
  have h2 : ContDiff ℝ m fun t : ℝ ↦ gammaWeight t ^ ((qNeg - 2) / 2) :=
    (contDiff_gammaWeight (m := m)).rpow_const_of_ne fun t ↦ (gammaWeight_pos t).ne'
  exact (h1.mul Real.smoothTransition.contDiff).add
    (h2.mul (contDiff_const.sub Real.smoothTransition.contDiff))

/-- Double antiderivative of `asymmetricSecondDeriv` normalized by $f(0) = f'(0) = 0$. -/
def asymmetricSmoothIntegrand (qPos qNeg t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s, asymmetricSecondDeriv qPos qNeg r

/-- Definitional formula for `asymmetricSmoothIntegrand`. -/
theorem asymmetricSmoothIntegrand_def (qPos qNeg t : ℝ) :
    asymmetricSmoothIntegrand qPos qNeg t =
      ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s, asymmetricSecondDeriv qPos qNeg r := by
  rfl

private lemma hasDerivAt_asymmetricSmoothIntegrand (qPos qNeg t : ℝ) :
    HasDerivAt (asymmetricSmoothIntegrand qPos qNeg)
      (∫ r in (0 : ℝ)..t, asymmetricSecondDeriv qPos qNeg r) t := by
  have hw_cont : Continuous (asymmetricSecondDeriv qPos qNeg) :=
    (contDiff_asymmetricSecondDeriv qPos qNeg (m := 0)).continuous
  have hg_cont : Continuous fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, asymmetricSecondDeriv qPos qNeg r :=
    intervalIntegral.continuous_primitive (fun a b ↦ hw_cont.intervalIntegrable a b) 0
  change HasDerivAt (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, ∫ r in (0 : ℝ)..s,
    asymmetricSecondDeriv qPos qNeg r) _ t
  exact intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
    (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt

/-- Second derivative and `C^2` regularity of `asymmetricSmoothIntegrand`. -/
theorem contDiff_and_secondDeriv_asymmetricSmoothIntegrand (qPos qNeg : ℝ) :
    ContDiff ℝ 2 (asymmetricSmoothIntegrand qPos qNeg) ∧
      ∀ t, deriv (deriv (asymmetricSmoothIntegrand qPos qNeg)) t =
        asymmetricSecondDeriv qPos qNeg t := by
  have hw_cont : Continuous (asymmetricSecondDeriv qPos qNeg) :=
    (contDiff_asymmetricSecondDeriv qPos qNeg (m := 1)).continuous
  have hderiv1 : deriv (asymmetricSmoothIntegrand qPos qNeg) =
      fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, asymmetricSecondDeriv qPos qNeg r :=
    funext fun t ↦ (hasDerivAt_asymmetricSmoothIntegrand qPos qNeg t).deriv
  have hd_g : ∀ s, HasDerivAt (fun x : ℝ ↦ ∫ r in (0 : ℝ)..x, asymmetricSecondDeriv qPos qNeg r)
      (asymmetricSecondDeriv qPos qNeg s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable 0 s)
      (hw_cont.stronglyMeasurableAtFilter _ _) hw_cont.continuousAt
  have hderiv2 : ∀ t, deriv (deriv (asymmetricSmoothIntegrand qPos qNeg)) t =
      asymmetricSecondDeriv qPos qNeg t := fun t ↦ by
    rw [hderiv1]; exact (hd_g t).deriv
  have hg_c1 : ContDiff ℝ 1 (deriv (asymmetricSmoothIntegrand qPos qNeg)) := by
    rw [hderiv1]
    refine contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hd_g s).differentiableAt, ?_⟩
    simpa [funext fun s ↦ (hd_g s).deriv] using hw_cont
  have hf_c2 : ContDiff ℝ 2 (asymmetricSmoothIntegrand qPos qNeg) := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) + 1) by rfl, contDiff_succ_iff_deriv]
    exact ⟨fun t ↦ (hasDerivAt_asymmetricSmoothIntegrand qPos qNeg t).differentiableAt,
      by simp, by simpa using hg_c1⟩
  exact ⟨hf_c2, hderiv2⟩

/-- Nonnegativity of `asymmetricSmoothIntegrand`. -/
theorem asymmetricSmoothIntegrand_nonneg (qPos qNeg t : ℝ) :
    0 ≤ asymmetricSmoothIntegrand qPos qNeg t := by
  rw [asymmetricSmoothIntegrand_def]
  rcases le_or_gt 0 t with ht | ht
  · refine intervalIntegral.integral_nonneg ht fun s hs ↦ ?_
    exact intervalIntegral.integral_nonneg hs.1 fun r _ ↦
      (asymmetricSecondDeriv_pos qPos qNeg r).le
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg ht.le fun s hs ↦ ?_
    rw [neg_nonneg, intervalIntegral.integral_symm, neg_nonpos]
    exact intervalIntegral.integral_nonneg hs.2 fun r _ ↦
      (asymmetricSecondDeriv_pos qPos qNeg r).le

/-- `asymmetricSmoothIntegrand` satisfies the asymmetrical model hypotheses for every pair of
exponents `1 < qPos`, `1 < qNeg`. -/
theorem asymmetricSmoothIntegrand_isAsymmetricModelComponent {qPos qNeg : ℝ}
    (hqPos : 1 < qPos) (hqNeg : 1 < qNeg) :
    IsAsymmetricModelComponent (asymmetricSmoothIntegrand qPos qNeg)
      (asymmetricSecondDeriv qPos qNeg) (asymmetricSecondDeriv qPos qNeg) qPos qNeg 1 1 := by
  obtain ⟨hf_c2, hderiv2⟩ := contDiff_and_secondDeriv_asymmetricSmoothIntegrand qPos qNeg
  have hneg : ∀ t < (-1 : ℝ),
      asymmetricSecondDeriv qPos qNeg t = 1 * gammaWeight |t| ^ ((qNeg - 2) / 2) := fun t ht ↦ by
    rw [asymmetricSecondDeriv_def, Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp
  have hpos : ∀ t > (1 : ℝ),
      asymmetricSecondDeriv qPos qNeg t = 1 * gammaWeight |t| ^ ((qPos - 2) / 2) := fun t ht ↦ by
    rw [asymmetricSecondDeriv_def, Real.smoothTransition.one_of_one_le ht.le]
    simp
  rw [isAsymmetricModelComponent_def]
  exact ⟨hqPos, hqNeg, zero_lt_one, zero_lt_one,
    asymmetricSmoothIntegrand_nonneg qPos qNeg, hf_c2,
    asymmetricSecondDeriv_pos qPos qNeg, asymmetricSecondDeriv_pos qPos qNeg,
    fun t ht ↦ (hneg t ht).symm.le, fun t ht ↦ (hpos t ht).symm.le,
    fun t ht ↦ (hneg t ht).le, fun t ht ↦ (hpos t ht).le,
    fun t ↦ by rw [hderiv2 t]; exact ⟨le_rfl, le_rfl⟩⟩

private lemma add_deriv_mul_sub_le {g : ℝ → ℝ} (hconv : ConvexOn ℝ univ g) (hg : ContDiff ℝ 2 g)
    (v z : ℝ) : g v + deriv g v * (z - v) ≤ g z := by
  have hd := hasDerivAt_self hg v
  rcases lt_trichotomy z v with hlt | rfl | hgt
  · have hsl := hconv.slope_le_of_hasDerivAt trivial trivial hlt hd
    rw [slope_def_field] at hsl
    linarith [(div_le_iff₀ (sub_pos.mpr hlt)).mp hsl]
  · simp
  · have hsl := hconv.le_slope_of_hasDerivAt trivial trivial hgt hd
    rw [slope_def_field] at hsl
    linarith [(le_div_iff₀ (sub_pos.mpr hgt)).mp hsl]

/-- Concrete non-vacuity witness on the planar unit ball $B_1(0) \subset \mathbb{R}^2$:
genuinely asymmetrical model energy densities with $q_0^+ = 4, q_0^- = 3/2, q_1^+ = 3, q_1^- = 2$,
satisfying the model bounds, the exponent gap conditions, bounded Lipschitz domain regularity, and
admitting the non-constant bounded affine local minimizer $u(x) = x_0 + 2 x_1$. -/
theorem exists_nontrivial_model_and_minimizer :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let qPos : Fin 2 → ℝ := ![4, 3]
    let qNeg : Fin 2 → ℝ := ![3 / 2, 2]
    let f : Fin 2 → ℝ → ℝ := fun i ↦ asymmetricSmoothIntegrand (qPos i) (qNeg i)
    let h : Fin 2 → ℝ → ℝ := fun i ↦ asymmetricSecondDeriv (qPos i) (qNeg i)
    Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (Ω : Set (EuclideanSpace ℝ (Fin 2))).IsLipschitzDomain ℝ ∧
      (∀ i, IsAsymmetricModelComponent (f i) (h i) (h i) (qPos i) (qNeg i) 1 1) ∧
      (∀ i, IsRegularGrowthComponent (f i) 0 0 (qPos i) (qNeg i)) ∧
      IsModelExponentGap qPos qNeg ∧
      IsAdmissibleExponentGap qPos qNeg 0 0 ∧
      ∃ u : W1p volume Ω 1,
        MemLp (W1p.value u) ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        IsLocalMinimizer f Ω u ∧
        W1p.value u ≠ 0 := by
  intro Ω qPos qNeg f h
  let E2 := EuclideanSpace ℝ (Fin 2)
  let Ωs : Set E2 := Ω
  have hΩ_bdd : Bornology.IsBounded Ωs := Metric.isBounded_ball
  have hΩ_lip : Ωs.IsLipschitzDomain ℝ := by
    let eLin : WithLp 2 (ℝ × ℝ) ≃ₗ[ℝ] E2 :=
      { toFun := fun p ↦ WithLp.toLp 2 ![p.fst, p.snd]
        invFun := fun x ↦ WithLp.toLp 2 (x 0, x 1)
        left_inv := fun p ↦ WithLp.ofLp_injective 2 (Prod.ext rfl rfl)
        right_inv := fun x ↦ by
          ext i; fin_cases i <;> rfl
        map_add' := fun p q ↦ by
          ext i; fin_cases i <;> rfl
        map_smul' := fun c p ↦ by
          ext i; fin_cases i <;> rfl }
    let eIso : WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] E2 :=
      { eLin with
        norm_map' := fun p ↦ by
          rw [PiLp.norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
          simp [eLin, Fin.sum_univ_two] }
    have hball_eq : (eIso.toAffineIsometryEquiv '' Metric.ball (0 : WithLp 2 (ℝ × ℝ)) 1) = Ωs := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        change dist (eIso y) 0 < 1
        rw [dist_zero_right, eIso.norm_map]
        simpa [Metric.mem_ball, dist_zero_right] using hy
      · intro hx
        refine ⟨eIso.symm x, ?_, eIso.apply_symm_apply x⟩
        change dist (eIso.symm x) 0 < 1
        rw [dist_zero_right, eIso.symm.norm_map]
        simpa [Ωs, Ω, Metric.mem_ball, dist_zero_right] using hx
    have hball_lip : (Metric.ball (0 : WithLp 2 (ℝ × ℝ)) 1).IsLipschitzDomain ℝ :=
      (isLipschitzDomainWith_ball (0 : WithLp 2 (ℝ × ℝ)) zero_lt_one
        (L := 1) zero_lt_one).isLipschitzDomain
    rw [← hball_eq]
    exact hball_lip.image eIso.toAffineIsometryEquiv
  have hqPos : ∀ i, 1 < qPos i := fun i ↦ by fin_cases i <;> norm_num [qPos]
  have hqNeg : ∀ i, 1 < qNeg i := fun i ↦ by fin_cases i <;> norm_num [qNeg]
  have hmod : ∀ i, IsAsymmetricModelComponent (f i) (h i) (h i) (qPos i) (qNeg i) 1 1 :=
    fun i ↦ asymmetricSmoothIntegrand_isAsymmetricModelComponent (hqPos i) (hqNeg i)
  have hreg : ∀ i, IsRegularGrowthComponent (f i) 0 0 (qPos i) (qNeg i) :=
    fun i ↦ (hmod i).toIsRegularGrowthComponent
  have hgap : IsModelExponentGap qPos qNeg := by
    rw [isModelExponentGap_iff]
    intro i j; fin_cases i <;> fin_cases j <;> simp [qPos, qNeg] <;> norm_num
  have hadm : IsAdmissibleExponentGap qPos qNeg 0 0 :=
    IsAdmissibleExponentGap.of_isModelExponentGap hqPos hqNeg hgap
  let ℓ : StrongDual ℝ E2 := EuclideanSpace.proj 0 + (2 : ℝ) • EuclideanSpace.proj 1
  obtain ⟨u, hu_val, hu_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (Omega := Ω) (p := 1)
      Metric.isBounded_ball ℓ
  let v₀ : E2 := (InnerProductSpace.toDual ℝ E2).symm ℓ
  have hfin : IsFiniteMeasure (volume.restrict Ωs) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hmem_linf : MemLp (W1p.value u) ⊤ (volume.restrict Ωs) := by
    refine MemLp.of_bound (Lp.aestronglyMeasurable _) ‖ℓ‖ ?_
    filter_upwards [hu_val, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hmx
    rw [hx, Real.norm_eq_abs]
    have hnorm : ‖x‖ < 1 := by
      change x ∈ Metric.ball (0 : E2) 1 at hmx
      simpa [Metric.mem_ball, dist_zero_right] using hmx
    exact (ℓ.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg ℓ) hnorm.le)
  have hint_base : IntegrableOn (fun _ : E2 ↦ splittingIntegrand f v₀) Ωs volume :=
    integrableOn_const (hs := measure_ball_lt_top.ne)
  have hu_eclass : IsInEnergyClass f Ω u :=
    isInEnergyClass_iff.mpr (hint_base.congr (hu_grad.mono fun x hx ↦ by dsimp only; rw [hx]))
  have hu_min : IsLocalMinimizer f Ω u := by
    rw [isLocalMinimizer_iff]
    refine ⟨hu_eclass, fun w hw ⟨K, hKΩ, hKc, hK_ae⟩ ↦ ?_⟩
    have hw_sub : w - u ∈ w1p0Submodule volume Ω 1 := by
      refine W1p.mem_w1p0Submodule_of_isCompact ENNReal.one_ne_top hKc hKΩ ?_
      have hsub_ae : (⇑(W1p.value (w - u)) : E2 → ℝ) =ᵐ[volume.restrict Ωs]
          fun x ↦ W1p.value w x - W1p.value u x := by
        rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply]
        exact Lp.coeFn_sub _ _
      filter_upwards [hsub_ae, hK_ae] with x hsub hx hxK
      rw [hsub, hx hxK, sub_self]
    let ξ₀ : E2 := WithLp.toLp 2 fun i : Fin 2 ↦ deriv (f i) (v₀ i)
    have hzero : ∫ x in Ωs, ⟪W1p.gradient (w - u) x, ξ₀⟫_ℝ = 0 :=
      W1p0.setIntegral_inner_gradient_eq_zero (mu := volume) (Omega := Ω) (p := 1)
        Metric.isBounded_ball ⟨w - u, hw_sub⟩ ξ₀
    have hint_grad : IntegrableOn (fun x ↦ ⟪W1p.gradient (w - u) x, ξ₀⟫_ℝ) Ωs volume :=
      (Lp.memLp (W1p.gradient (w - u))).integrable Fact.out |>.inner_const ξ₀
    have hpt : ∀ᵐ x ∂volume.restrict Ωs,
        splittingIntegrand f v₀ + ⟪W1p.gradient (w - u) x, ξ₀⟫_ℝ ≤
          splittingIntegrand f (W1p.gradient w x) := by
      have hgrad_sub : (⇑(W1p.gradient (w - u)) : E2 → E2) =ᵐ[volume.restrict Ωs]
          fun x ↦ W1p.gradient w x - W1p.gradient u x := by
        rw [← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply]
        exact Lp.coeFn_sub _ _
      filter_upwards [hgrad_sub, hu_grad] with x hxs hxu
      rw [hxs, hxu]
      have hinner_eq : ⟪W1p.gradient w x - v₀, ξ₀⟫_ℝ =
          ∑ i : Fin 2, deriv (f i) (v₀ i) * (W1p.gradient w x i - v₀ i) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial]; rfl
      rw [hinner_eq, splittingIntegrand_def, splittingIntegrand_def, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦
        add_deriv_mul_sub_le (hreg i).convexOn (hreg i).contDiff (v₀ i) (W1p.gradient w x i)
    rw [splittingEnergy_def, splittingEnergy_def]
    have hu_eq : (∫ x in Ωs, splittingIntegrand f (W1p.gradient u x)) =
        ∫ x in Ωs, (splittingIntegrand f v₀ + ⟪W1p.gradient (w - u) x, ξ₀⟫_ℝ) := by
      have h1 : (∫ x in Ωs, splittingIntegrand f (W1p.gradient u x)) =
          ∫ x in Ωs, splittingIntegrand f v₀ :=
        integral_congr_ae (hu_grad.mono fun x hx ↦ by dsimp only; rw [hx])
      rw [h1, integral_add hint_base hint_grad, hzero, add_zero]
    exact hu_eq.le.trans (integral_mono_ae (hint_base.add hint_grad) (isInEnergyClass_iff.mp hw)
      hpt)
  have hu_ne : W1p.value u ≠ 0 := by
    intro h0
    have hae : (ℓ : E2 → ℝ) =ᵐ[volume.restrict Ωs] 0 := by
      filter_upwards [hu_val, Lp.coeFn_zero ℝ 1 (volume.restrict Ωs)] with x hx hz
      rw [← hx, h0, hz]
    have hopen : IsOpen (Ωs ∩ {x | ℓ x ≠ 0}) :=
      Ω.isOpen.inter (isOpen_ne.preimage ℓ.continuous)
    have hnon : (Ωs ∩ {x | ℓ x ≠ 0}).Nonempty := by
      refine ⟨EuclideanSpace.single 0 (1 / 2 : ℝ), ?_, ?_⟩
      · change EuclideanSpace.single 0 (1 / 2 : ℝ) ∈ Metric.ball (0 : E2) 1
        rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single]
        norm_num
      · simp [ℓ, EuclideanSpace.coe_proj ℝ]
    have hpos_m : 0 < volume.restrict Ωs (Ωs ∩ {x | ℓ x ≠ 0}) := by
      rw [Measure.restrict_apply hopen.measurableSet, inter_assoc,
        inter_comm {x | ℓ x ≠ 0} Ωs, ← inter_assoc, inter_self]
      exact hopen.measure_pos volume hnon
    have hnull_ae : ∀ᵐ x ∂volume.restrict Ωs, x ∉ (Ωs ∩ {x | ℓ x ≠ 0}) := by
      filter_upwards [hae] with x hx ⟨_, hne⟩ using hne hx
    exact hpos_m.ne' (by simpa [Set.inter_def] using ae_iff.mp hnull_ae)
  exact ⟨hΩ_bdd, hΩ_lip, hmod, hreg, hgap, hadm, u, hmem_linf, hu_min, hu_ne⟩

end Witnesses

end Papers.arxiv_2301_01072
