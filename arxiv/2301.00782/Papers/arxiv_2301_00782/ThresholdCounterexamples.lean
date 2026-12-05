module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Maria I. Delova, "On
   Multidimensional Axisymmetric Oscillations of a Collisional Cold Plasma", arXiv:2301.00782,
   https://arxiv.org/abs/2301.00782. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00782.Characteristics
public import Papers.arxiv_2301_00782.Defs
public import Papers.arxiv_2301_00782.EulerianPDE
public import Papers.arxiv_2301_00782.ThresholdCriteria

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2301_00782.CharacteristicFlow

/-!
# Counterexamples and Sharpness Witnesses for Threshold and Damping Statements

Compiling witnesses and counterexamples under standard Lean axioms for Olga S. Rozanova and
Maria I. Delova, *On Radially Symmetric Oscillations of a Collisional Cold Plasma*
(`arXiv:2301.00782`):

1. `hillPotentialJ_le_jPlusPaper_dim3_of_lyapunovPhi`: in `d = 3`, along every Lyapunov sublevel
   curve `Φ(3, G, F) ≤ Φ(3, G_-, 0)` with `G_- ≤ G < 1 / 3` and `F ≤ F_+`, the paper's
   `jPlusPaper` upper bound holds.
2. `counterexample_fpFormulaPaper_dim3`: witnesses the printed exponent typo in `\eqref{Fp}`
   (`line 676`) for `d = 3`, `(G₀, F₀) = (0, 1)`, where `C₃ = 2` gives
   `((1 * C₃)^(1/3) - 1) / 3 < 1` while `maxFSqBound 3 0 1 = 7 / 3` bounds `F₀^2 = 1`.
3. `counterexample_theorem2c_no_blowup`: full PDE-level refutation of Theorem 2(c)
   (`\eqref{suffcond3}`, `lines 239–243`) in `d = 2` with `ν = 1 / 100`, constructing smooth radial
   data with `G₀ < 1 / 2`, `1 - div E₀ > 0`, and `f3FunctionalPaper = 1` at `r₀ = 1`, whose Radon
   denominator stays `> 9 / 10` for all `t ≥ 0` and which admits a full-space `C¹` radial
   cold-plasma PDE solution on `[0, π / ω] × ℝ²`.
4. `counterexample_inf_vs_sup_theorem2ab`: compactly supported `C^∞` radial data in `d = 2` with
   `G₀ ≡ 0` whose `f1Functional` vanishes on `[2, ∞)` (hence `sInf = 0 < 1`), yet along `r₀ = 1` the
   Radon denominator vanishes in finite time and no `C¹` radial PDE solution exists.
5. `counterexample_theorem3_nonpos_density_blowup`: smooth compactly supported radial data in
   `d = 2` with `G₀ < 1 / 2` everywhere but `1 - div E₀ = -1 < 0` on `‖x‖ = 1` for which, for every
   `ν > 2`, the Radon denominator along `r₀ = 1` vanishes in finite time and no `C¹` radial
   cold-plasma PDE solution exists.

All results in this module rely only on standard Lean axioms.
-/

public section

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2301_00782

/-! ### Private Helpers -/

private theorem exp_sin_antideriv {a ω : ℝ} (h : a ^ 2 + ω ^ 2 = 1) (s : ℝ) :
    HasDerivAt (fun τ ↦ (a * Real.sin (ω * τ) + ω * Real.cos (ω * τ)) * a * Real.exp (-a * τ))
      (-a * Real.sin (ω * s) * Real.exp (-a * s)) s := by
  have hs : HasDerivAt (fun τ ↦ Real.sin (ω * τ)) (Real.cos (ω * s) * ω) s :=
    by simpa [Function.comp_def] using
      (Real.hasDerivAt_sin (ω * s)).comp s ((hasDerivAt_id s).const_mul ω)
  have hc : HasDerivAt (fun τ ↦ Real.cos (ω * τ)) (-Real.sin (ω * s) * ω) s :=
    by simpa [Function.comp_def] using
      (Real.hasDerivAt_cos (ω * s)).comp s ((hasDerivAt_id s).const_mul ω)
  have he : HasDerivAt (fun τ ↦ Real.exp (-a * τ)) (Real.exp (-a * s) * (-a)) s :=
    by simpa [Function.comp_def] using
      (Real.hasDerivAt_exp (-a * s)).comp s ((hasDerivAt_id s).const_mul (-a))
  refine ((((hs.const_mul a).add (hc.const_mul ω)).mul_const a).mul he).congr_deriv ?_
  simp only [Pi.add_apply]
  linear_combination (-a * Real.sin (ω * s) * Real.exp (-a * s)) * h

private theorem lyapunovPhi_two_eq (G F : ℝ) : lyapunovPhi 2 G F =
    (2 * F ^ 2 + Real.log (1 - 2 * G) * (1 - 2 * G) + 1) / (2 * (1 - 2 * G)) := rfl

private theorem lyapunovPhi_three_eq (G F : ℝ) :
    lyapunovPhi 3 G F = (F ^ 2 - 2 * G + 1) / (1 - 3 * G) ^ (2 / 3 : ℝ) := by
  change (((3 : ℕ) - 2 : ℝ) * F ^ 2 - 2 * G + 1) /
      (((3 : ℕ) - 2 : ℝ) * (1 - (3 : ℕ) * G) ^ ((2 : ℝ) / (3 : ℕ))) = _; norm_num

private theorem maxFSqBound_three_eq (G₀ F₀ : ℝ) :
    maxFSqBound 3 G₀ F₀ = (lyapunovPhi 3 G₀ F₀ ^ (3 : ℝ) - 1) / 3 := by
  change ((((3 : ℕ) - 2 : ℝ) * lyapunovPhi 3 G₀ F₀) ^ ((3 : ℕ) / ((3 : ℕ) - 2 : ℝ)) - 1) /
      (3 : ℕ) = _; norm_num

private theorem lyapunovPhi_dim2_sublevel_small {G₀ G F : ℝ} (hG₀ : |G₀| ≤ 1 / 200)
    (hG : G < 1 / 2) (hlyap : lyapunovPhi 2 G F ≤ lyapunovPhi 2 G₀ 0) :
    -(1 / 20 : ℝ) ≤ G ∧ G ≤ 1 / 20 ∧ F ^ 2 ≤ 1 / 100 := by
  set u₀ : ℝ := 1 - 2 * G₀; set u : ℝ := 1 - 2 * G
  have hu₀_lo : 99 / 100 ≤ u₀ := by linarith [(abs_le.mp hG₀).2]
  have hu₀_hi : u₀ ≤ 101 / 100 := by linarith [(abs_le.mp hG₀).1]
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have hphi0_le : lyapunovPhi 2 G₀ 0 ≤ 1 / 2 + 1 / 10000 := by
    rw [lyapunovPhi_two_eq]; simp only [zero_pow two_ne_zero, mul_zero, zero_add]
    rw [show 1 - 2 * G₀ = u₀ from rfl, div_le_iff₀ (by linarith)]
    nlinarith [Real.log_le_sub_one_of_pos (by linarith : 0 < u₀)]
  have hlog_ge : (1 / Real.sqrt u - 1) ^ 2 + 1 ≤ Real.log u + u⁻¹ := by
    have h1 : -Real.log (Real.sqrt u) ≤ (Real.sqrt u)⁻¹ - 1 := by
      rw [← Real.log_inv]; exact Real.log_le_sub_one_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hu_pos))
    have h2 : Real.log u = 2 * Real.log (Real.sqrt u) := by
      rw [← Real.sq_sqrt hu_pos.le, Real.log_pow]; norm_num
    have h3 : u⁻¹ = (Real.sqrt u)⁻¹ ^ 2 := by rw [inv_pow, Real.sq_sqrt hu_pos.le]
    have h4 : (1 / Real.sqrt u - 1) ^ 2 + 1 = (Real.sqrt u)⁻¹ ^ 2 - 2 * (Real.sqrt u)⁻¹ + 2 := by
      rw [one_div]; ring
    linarith
  have hphi_eq : lyapunovPhi 2 G F = F ^ 2 / u + (1 / 2) * (Real.log u + u⁻¹) := by
    rw [lyapunovPhi_two_eq, show 1 - 2 * G = u from rfl]; field_simp [hu_pos.ne']; ring
  have hcomb : F ^ 2 / u + (1 / 2) * (1 / Real.sqrt u - 1) ^ 2 ≤ 1 / 10000 := by
    linarith [hlyap.trans hphi0_le]
  have hsq_r : (1 / Real.sqrt u - 1) ^ 2 ≤ 1 / 5000 := by
    linarith [div_nonneg (sq_nonneg F) hu_pos.le]
  have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  have hs_lo : 50 / 51 ≤ Real.sqrt u := (div_le_iff₀ (by norm_num)).mpr (by
    linarith [(div_le_iff₀ hsqrt_pos).mp (by nlinarith : 1 / Real.sqrt u ≤ 51 / 50)])
  have hs_hi : Real.sqrt u ≤ 50 / 49 := (le_div_iff₀ (by norm_num)).mpr (by
    linarith [(le_div_iff₀ hsqrt_pos).mp (by nlinarith : 49 / 50 ≤ 1 / Real.sqrt u)])
  have hu_lo : 9 / 10 ≤ u := by nlinarith [Real.sq_sqrt hu_pos.le]
  have hu_hi : u ≤ 11 / 10 := by nlinarith [Real.sq_sqrt hu_pos.le]
  refine ⟨by dsimp only [u] at hu_hi; linarith, by dsimp only [u] at hu_lo; linarith, ?_⟩
  linarith [(div_le_iff₀ hu_pos).mp (by nlinarith [sq_nonneg (1 / Real.sqrt u - 1)] :
    F ^ 2 / u ≤ 1 / 10000)]

private theorem contDiff_top_radialField_of_vanish_near_zero {d : ℕ} {H : ℝ → ℝ}
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) (hvan : ∀ r : ℝ, r < 1 / 2 → H r = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (radialField (d := d) H) := by
  rw [contDiff_iff_contDiffAt]; intro x
  by_cases hx : ‖x‖ < 1 / 2
  · refine (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin d)))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
    rw [radialField_apply, hvan ‖y‖ hy, zero_smul]
  · push Not at hx
    have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx; norm_num at hx
    have hnorm_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) x := by
      rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) = fun y ↦ Real.sqrt ⟪y, y⟫_ℝ from
        funext fun y ↦ by rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg y)]]
      exact ContDiffAt.comp (f := fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, y⟫_ℝ) (g := Real.sqrt) x
        (Real.contDiffAt_sqrt (inner_self_ne_zero.mpr hx_ne))
        ((contDiff_inner (𝕜 := ℝ)).contDiffAt.comp x (contDiffAt_id.prodMk contDiffAt_id))
    exact (isBoundedBilinearMap_smul.contDiff.contDiffAt).comp x
      ((hH.contDiffAt.comp x hnorm_cd).prodMk contDiffAt_id)

private theorem bump_eq_zero_of_abs_ge (ψ : ContDiffBump (1 : ℝ)) (hRout : ψ.rOut = 1 / 2)
    {r : ℝ} (hr : |r - 1| ≥ 1 / 2) : ψ r = 0 := by
  by_contra hne
  have hmem : r ∈ Function.support ψ := hne
  rw [ψ.support_eq, Metric.mem_ball, Real.dist_eq, hRout] at hmem; linarith

/-! ### 1. Exact `d = 3` Lyapunov Validity of `jPlusPaper` & `\eqref{Fp}` Exponent Typo -/

/-- **Validity of `jPlusPaper` in `d = 3` along Lyapunov sublevel curves**: for `ν ≥ 0`,
`GMinus ≤ G < 1 / 3`, `F ≤ FPlus`, and `lyapunovPhi 3 G F ≤ lyapunovPhi 3 GMinus 0`, the paper's
`jPlusPaper 3 ν GMinus FPlus` upper-bounds `hillPotentialJ 3 ν (fun _ ↦ F) (fun _ ↦ G) 0`. -/
theorem hillPotentialJ_le_jPlusPaper_dim3_of_lyapunovPhi {ν GMinus FPlus G F : ℝ}
    (hν : 0 ≤ ν) (hGMinus_lt : GMinus < 1 / 3) (hG_lo : GMinus ≤ G) (hG_hi : G < 1 / 3)
    (hF_le : F ≤ FPlus) (hlyap : lyapunovPhi 3 G F ≤ lyapunovPhi 3 GMinus 0) :
    hillPotentialJ 3 ν (fun _ ↦ F) (fun _ ↦ G) 0 ≤ jPlusPaper 3 ν GMinus FPlus := by
  have hu : 0 < 1 - 3 * G := by linarith
  have huM : 0 < 1 - 3 * GMinus := by linarith
  have hpowM_pos : 0 < (1 - 3 * GMinus) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos huM _
  have hphiM : lyapunovPhi 3 GMinus 0 = (1 - 2 * GMinus) / (1 - 3 * GMinus) ^ (2 / 3 : ℝ) := by
    rw [lyapunovPhi_three_eq]; ring
  rw [lyapunovPhi_three_eq, div_le_iff₀ (Real.rpow_pos_of_pos hu _)] at hlyap
  have hprod : lyapunovPhi 3 GMinus 0 * (1 - 3 * G) ^ (2 / 3 : ℝ) ≤ 1 - 2 * GMinus :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hu.le (by linarith : 1 - 3 * G ≤ 1 - 3 * GMinus) (by norm_num))
      (by rw [hphiM]; exact div_nonneg (by linarith) hpowM_pos.le)).trans_eq
      (by rw [hphiM, div_mul_cancel₀ _ hpowM_pos.ne'])
  simp only [hillPotentialJ_def, jPlusPaper_def, Nat.cast_ofNat, ↓reduceIte]
  nlinarith

/-- **Counterexample for the printed exponent typo in `\eqref{Fp}` (`line 676`)**: in `d = 3` at
`(G₀, F₀) = (0, 1)`, `C₃ = lyapunovPhi 3 0 1 = 2`, so the literal printed expression
`((1 * C₃)^(1/3) - 1) / 3 < 1 = F₀^2` fails to bound `F₀^2`, whereas the corrected formula
`maxFSqBound 3 0 1 = 7 / 3` satisfies `F₀^2 ≤ maxFSqBound 3 0 1`. -/
theorem counterexample_fpFormulaPaper_dim3 :
    let C₃ : ℝ := lyapunovPhi 3 0 1
    C₃ = 2 ∧
      ((1 * C₃) ^ (1 / 3 : ℝ) - 1) / 3 < (1 : ℝ) ^ 2 ∧
      maxFSqBound 3 0 1 = 7 / 3 ∧
      (1 : ℝ) ^ 2 ≤ maxFSqBound 3 0 1 := by
  intro C₃
  have hC₃ : C₃ = 2 := by dsimp only [C₃]; rw [lyapunovPhi_three_eq]; norm_num
  have hprinted : ((1 * C₃) ^ (1 / 3 : ℝ) - 1) / 3 < (1 : ℝ) ^ 2 := by
    rw [hC₃, one_mul]
    have hlt : (2 : ℝ) ^ (1 / 3 : ℝ) < 4 := by
      have h1 : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℝ) < (4 : ℝ) ^ (3 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      by_contra hge; push Not at hge
      linarith [Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 4) hge (by norm_num : (0 : ℝ) ≤ 3)]
    linarith
  have hmax : maxFSqBound 3 0 1 = 7 / 3 := by
    rw [maxFSqBound_three_eq, show lyapunovPhi 3 0 1 = 2 from hC₃]; norm_num
  exact ⟨hC₃, hprinted, hmax, by rw [hmax]; norm_num⟩

/-! ### 2. Full PDE-Level Refutation of Theorem 2(c) (`\eqref{suffcond3}`) -/

private theorem theorem2c_G0_props {ν ω : ℝ} (hν : ν = 1 / 100)
    (hω : ω = Real.sqrt (1 - ν ^ 2 / 4)) :
    let G₀ : ℝ → ℝ := fun r ↦ (ν * ω / 2) * (r - 1) * Real.exp (-((r - 1) ^ 2))
    let G₀' : ℝ → ℝ := fun r ↦ (ν * ω / 2) * (1 - 2 * (r - 1) ^ 2) * Real.exp (-((r - 1) ^ 2))
    (99 / 100 : ℝ) < ω ∧ ω < 1 ∧ (∀ r : ℝ, HasDerivAt G₀ (G₀' r) r) ∧
      (∀ r : ℝ, |G₀ r| ≤ 1 / 200) ∧ (∀ r : ℝ, |r * G₀' r| ≤ 1 / 50) := by
  intro G₀ G₀'
  have hω_sq : ω ^ 2 = 39999 / 40000 := by rw [hω, hν, Real.sq_sqrt (by norm_num)]; norm_num
  have hω_pos : 0 < ω := by rw [hω, hν]; exact Real.sqrt_pos.mpr (by norm_num)
  have hω_gt : (99 / 100 : ℝ) < ω := by
    have : (99 / 100 : ℝ) ^ 2 < ω ^ 2 := by rw [hω_sq]; norm_num
    nlinarith
  have hω_lt : ω < 1 := by nlinarith [sq_nonneg (ω - 1)]
  have hc : ν * ω / 2 ≤ 1 / 200 := by rw [hν]; nlinarith
  have hc_pos : 0 < ν * ω / 2 := by rw [hν]; positivity
  refine ⟨hω_gt, hω_lt, fun r ↦ ?_, fun r ↦ ?_, fun r ↦ ?_⟩
  · have hd1 : HasDerivAt (fun s ↦ (ν * ω / 2) * (s - 1)) (ν * ω / 2) r := by
      simpa using ((hasDerivAt_id r).sub_const 1).const_mul (ν * ω / 2)
    have hd2 : HasDerivAt (fun s ↦ Real.exp (-((s - 1) ^ 2)))
        (Real.exp (-((r - 1) ^ 2)) * (-2 * (r - 1))) r :=
      ((((hasDerivAt_id r).sub_const 1).pow 2).neg.exp).congr_deriv (by simp)
    exact (hd1.mul hd2).congr_deriv (by dsimp only [G₀']; ring)
  · dsimp only [G₀]
    rw [abs_mul, abs_mul, abs_of_pos hc_pos, abs_of_pos (Real.exp_pos _)]
    have hdiv : |r - 1| * Real.exp (-((r - 1) ^ 2)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      nlinarith [Real.add_one_le_exp ((r - 1) ^ 2), sq_nonneg (|r - 1| - 1 / 2), sq_abs (r - 1)]
    nlinarith [mul_nonneg (abs_nonneg (r - 1)) (Real.exp_pos (-((r - 1) ^ 2))).le]
  · set u : ℝ := r - 1
    have heq : r * G₀' r = (ν * ω / 2) * ((u + 1) * (1 - 2 * u ^ 2) * Real.exp (-(u ^ 2))) := by
      dsimp only [G₀', u]; ring
    rw [heq, abs_mul, abs_mul, abs_mul, abs_of_pos hc_pos, abs_of_pos (Real.exp_pos _)]
    have hexp_ge : 1 + u ^ 2 + u ^ 4 / 4 ≤ Real.exp (u ^ 2) := by
      have h1 : (1 + u ^ 2 / 2) ^ 2 ≤ Real.exp (u ^ 2 / 2) ^ 2 := by
        nlinarith [Real.add_one_le_exp (u ^ 2 / 2), sq_nonneg u]
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (u ^ 2 / 2) = u ^ 2 by push_cast; ring] at h1
      linarith
    have hpoly : |u + 1| * |1 - 2 * u ^ 2| ≤ 4 * (1 + u ^ 2 + u ^ 4 / 4) := by
      have h1 : |u + 1| ≤ |u| + 1 := by simpa [abs_one] using abs_add_le u 1
      have h2 : |1 - 2 * u ^ 2| ≤ 1 + 2 * u ^ 2 := by
        have := abs_sub (1 : ℝ) (2 * u ^ 2)
        rw [abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg (sq_nonneg u)] at this
        exact this
      have hprod := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
      have h4 : |u| ^ 4 = u ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq, ← pow_mul]
      nlinarith [sq_nonneg (|u| ^ 2 - |u|), sq_nonneg (|u| - 1 / 2)]
    have hratio : |u + 1| * |1 - 2 * u ^ 2| * Real.exp (-(u ^ 2)) ≤ 4 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; nlinarith
    nlinarith [mul_nonneg (mul_nonneg (abs_nonneg (u + 1)) (abs_nonneg (1 - 2 * u ^ 2)))
      (Real.exp_pos (-(u ^ 2))).le]

private theorem theorem2c_radonQ_ge_half {ν ω R R₀ : ℝ} (hν : ν = 1 / 100)
    (hω : ω = Real.sqrt (1 - ν ^ 2 / 4)) (hR : 0 < R) (hR₀ : 0 ≤ R₀) (hR₀R : R₀ < R) :
    let F₀ : ℝ → ℝ := fun _ ↦ 0
    let G₀ : ℝ → ℝ := fun r ↦ (ν * ω / 2) * (r - 1) * Real.exp (-((r - 1) ^ 2))
    let G₀' : ℝ → ℝ := fun r ↦ (ν * ω / 2) * (1 - 2 * (r - 1) ^ 2) * Real.exp (-((r - 1) ^ 2))
    (∀ r₀ ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ),
      (charState 2 ν R hR F₀ G₀ t r₀).1 ^ 2 + (charState 2 ν R hR F₀ G₀ t r₀).2.1 ^ 2 ≤ R₀ ^ 2 ∧
      (charState 2 ν R hR F₀ G₀ t r₀).2.1 < 1 / (2 : ℝ)) →
    ∀ r₀ ∈ Ici (0 : ℝ), ∀ t ∈ Icc 0 (Real.pi / ω),
      1 / 2 ≤ radonQ 2 ν R hR F₀ G₀ (fun _ ↦ 0) G₀' t r₀ := by
  intro F₀ G₀ G₀' hball_Ici r₀ hr₀ t ht
  obtain ⟨hω_gt, _, _, hG₀_abs, hrG₀'_abs⟩ := theorem2c_G0_props hν hω
  have hν0 : 0 < ν := by rw [hν]; norm_num
  have hν2 : ν < 2 := by rw [hν]; norm_num
  have hω_pos : 0 < ω := by linarith
  set T : ℝ := Real.pi / ω
  have hT_pos : 0 < T := div_pos Real.pi_pos hω_pos
  have hT_lt : T < 4 := by dsimp only [T]; rw [div_lt_iff₀ hω_pos]; linarith [Real.pi_lt_d2]
  have h0 : charState 2 ν R hR F₀ G₀ 0 r₀ = (F₀ r₀, G₀ r₀, 0) := by
    simp [charState_apply, smoothPlasmaFlow_zero]
  have hFc0 : (charState 2 ν R hR F₀ G₀ 0 r₀).1 = F₀ r₀ := congrArg Prod.fst h0
  have hGc0 : (charState 2 ν R hR F₀ G₀ 0 r₀).2.1 = G₀ r₀ := congrArg (Prod.fst ∘ Prod.snd) h0
  have hi0 : (charState 2 ν R hR F₀ G₀ 0 r₀).2.2 = 0 := congrArg (Prod.snd ∘ Prod.snd) h0
  have hball_lt : ∀ s ∈ Ici (0 : ℝ), (charState 2 ν R hR F₀ G₀ s r₀).1 ^ 2 +
      (charState 2 ν R hR F₀ G₀ s r₀).2.1 ^ 2 < R ^ 2 :=
    fun s hs ↦ (hball_Ici r₀ hr₀ s hs).1.trans_lt (by nlinarith)
  obtain ⟨hFG, hintF⟩ : IsCharacteristicFG 2 ν (fun s ↦ (charState 2 ν R hR F₀ G₀ s r₀).1)
      (fun s ↦ (charState 2 ν R hR F₀ G₀ s r₀).2.1) (Ici 0) ∧
      ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun u ↦ (charState 2 ν R hR F₀ G₀ u r₀).2.2)
        (charState 2 ν R hR F₀ G₀ s r₀).1 (Ici 0) s := by
    simpa only [charState_apply] using smoothPlasmaFlow_isCharacteristicFG hR
      fun s hs ↦ by simpa only [charState_apply] using (hball_lt s hs).le
  obtain ⟨hQP, hQ0, hP0⟩ := variational_isBlockLinearSolOn hR
    (F₀ := F₀) (G₀ := G₀) (F₀' := fun _ ↦ 0) (G₀' := G₀') (J := Ici 0) (r₀ := r₀) hball_lt
  obtain ⟨H, Z, hHZ, hH0, hZ0, _, hQeq⟩ := blockLinear_to_isHillSol ordConnected_Ici
    (le_rfl : (0 : ℝ) ≤ 0) hFG hintF hi0 hQP hQ0 hP0
  rw [hFc0] at hZ0
  have hbox : ∀ s ∈ Ici (0 : ℝ),
      -(1 / 20 : ℝ) ≤ (charState 2 ν R hR F₀ G₀ s r₀).2.1 ∧
      (charState 2 ν R hR F₀ G₀ s r₀).2.1 ≤ 1 / 20 ∧
      (charState 2 ν R hR F₀ G₀ s r₀).1 ^ 2 ≤ 1 / 100 := fun s hs ↦ by
    have hphi := antitoneOn_lyapunovPhi (by omega : 1 ≤ 2) hν0.le ordConnected_Ici hFG
      (fun u hu ↦ by simpa only [Nat.cast_ofNat] using (hball_Ici r₀ hr₀ u hu).2)
      (le_rfl : (0 : ℝ) ≤ 0) hs hs
    dsimp only at hphi; rw [hFc0, hGc0] at hphi
    exact lyapunovPhi_dim2_sublevel_small (hG₀_abs r₀) (hball_Ici r₀ hr₀ s hs).2 hphi
  have hH_bnd : ∀ τ ∈ Icc 0 t, |H τ| ≤ 1 / 30 := fun τ hτ ↦ by
    have hbell := bellman_hill_finiteHorizon_bound (d := 2) le_rfl hν0 hν2 hHZ
      (fun s hs ↦ (hFG s hs).1.continuousWithinAt) (fun s hs ↦ (hFG s hs).2.continuousWithinAt)
      hT_pos (fun s hs ↦ (hbox s hs.1).1) (fun s hs ↦ (hbox s hs.1).2.1)
      (fun s hs ↦ (hbox s hs.1).2.2) ⟨hτ.1, hτ.2.trans ht.2⟩
    have hω2 : 1 - ν ^ 2 / 4 = ω ^ 2 := by rw [hω, Real.sq_sqrt (by rw [hν]; norm_num)]
    have hamp : Real.sqrt (H 0 ^ 2 + (1 - ν ^ 2 / 4)⁻¹ * Z 0 ^ 2) ≤ 1 / 45 := by
      rw [hH0, hZ0, h0Val_def, h1Val_def, hω2, show F₀ r₀ = 0 from rfl]
      have hsq' : (r₀ * 0) ^ 2 + (ω ^ 2)⁻¹ *
          ((((2 : ℕ) - 2 : ℝ) / 2 * 0 - ν / 2) * (r₀ * 0) - r₀ * G₀' r₀) ^ 2 =
          (|r₀ * G₀' r₀| / ω) ^ 2 := by rw [div_pow, sq_abs]; ring
      rw [hsq', Real.sqrt_sq (div_nonneg (abs_nonneg _) hω_pos.le), div_le_iff₀ hω_pos]
      linarith [hrG₀'_abs r₀]
    have hphi_eq : phiAbsBound 2 ν (-(1 / 20)) (1 / 20) (1 / 100) = 1 / 10 := by
      simp [phiAbsBound_def]; norm_num
    have hexp_arg : (2 * Real.sqrt (1 - ν ^ 2 / 4))⁻¹ *
        phiAbsBound 2 ν (-(1 / 20)) (1 / 20) (1 / 100) * T ≤ 1 / 4 := by
      rw [hphi_eq, ← hω]
      have hinv : (2 * ω)⁻¹ ≤ 100 / 198 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
      nlinarith [hT_pos, hT_lt]
    have hexp_le : Real.exp ((2 * Real.sqrt (1 - ν ^ 2 / 4))⁻¹ *
        phiAbsBound 2 ν (-(1 / 20)) (1 / 20) (1 / 100) * T) ≤ 4 / 3 := by
      refine (Real.exp_le_exp.mpr hexp_arg).trans ?_
      have h1 : (3 / 4 : ℝ) ≤ (Real.exp (1 / 4 : ℝ))⁻¹ := by
        rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
      have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) h1
      rw [inv_inv] at h2; norm_num at h2; exact h2
    linarith [hbell.trans (mul_le_mul hamp hexp_le (Real.exp_pos _).le (by norm_num))]
  have hS_bnd : ∀ τ ∈ Icc 0 t,
      radonWeightS 2 (fun s ↦ (charState 2 ν R hR F₀ G₀ s r₀).2.2) τ ≤ 2 := fun τ hτ ↦ by
    have hGr : G₀ r₀ ≤ 1 / 200 := (abs_le.mp (hG₀_abs r₀)).2
    have hSm := (radonWeightS_bounds_of_G_bounds (by omega : 1 ≤ 2) ordConnected_Ici
      (le_rfl : (0 : ℝ) ≤ 0) hFG hintF hi0 (by rw [hGc0]; push_cast; linarith)
      (by norm_num : (1 / 20 : ℝ) < 1 / (2 : ℕ)) hτ.1
      (hbox τ hτ.1).1 (hbox τ hτ.1).2.1).2.2
    rw [hGc0, mFactor_def, show ((2 : ℕ) + 2 : ℝ) / (2 * (2 : ℕ)) = 1 by norm_num,
      Real.rpow_one] at hSm
    refine hSm.trans ?_
    rw [div_le_iff₀ (by push_cast; linarith)]; push_cast; linarith
  have hic : ContinuousOn (fun τ ↦ H τ * Real.exp (-(ν / 2) * τ) *
      radonWeightS 2 (fun s ↦ (charState 2 ν R hR F₀ G₀ s r₀).2.2) τ) (Icc 0 t) :=
    ((ContinuousOn.mono (fun s hs ↦ (hHZ s hs).1.continuousWithinAt) Icc_subset_Ici_self).mul
      (Continuous.continuousOn (by fun_prop))).mul (Continuous.comp_continuousOn Real.continuous_exp
        (continuousOn_const.mul
          (ContinuousOn.mono (fun s hs ↦ (hintF s hs).continuousWithinAt) Icc_subset_Ici_self)))
  have habs_int : |∫ τ in (0 : ℝ)..t, H τ * Real.exp (-(ν / 2) * τ) *
      radonWeightS 2 (fun s ↦ (charState 2 ν R hR F₀ G₀ s r₀).2.2) τ| ≤ (1 / 15) * t := by
    refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
    have hmono := intervalIntegral.integral_mono_on ht.1 (hic.norm.intervalIntegrable_of_Icc ht.1)
      (intervalIntegrable_const (c := (1 / 15 : ℝ)) (μ := volume)) fun τ hτ ↦ by
      rw [Real.norm_eq_abs, radonWeightS_def, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (Real.exp_pos _)]
      have hexp1 : Real.exp (-(ν / 2) * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hτ.1])
      have h1 : |H τ| * Real.exp (-(ν / 2) * τ) ≤ 1 / 30 := by
        nlinarith [hH_bnd τ hτ, Real.exp_pos (-(ν / 2) * τ), abs_nonneg (H τ)]
      have h2 : Real.exp (-(((2 : ℕ) + 2 : ℝ) / 2) *
          (charState 2 ν R hR F₀ G₀ τ r₀).2.2) ≤ 2 := hS_bnd τ hτ
      nlinarith [Real.exp_pos (-(((2 : ℕ) + 2 : ℝ) / 2) *
        (charState 2 ν R hR F₀ G₀ τ r₀).2.2), abs_nonneg (H τ), Real.exp_pos (-(ν / 2) * τ)]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at hmono
    exact hmono
  have hQt := hQeq t ht.1; simp only [Matrix.of_apply] at hQt
  rw [hQt]; linarith [(abs_le.mp habs_int).1, ht.2]

private theorem theorem2c_counterexample_pde :
    let ν : ℝ := 1 / 100
    let ω : ℝ := Real.sqrt (1 - ν ^ 2 / 4)
    let F₀ : ℝ → ℝ := fun _ ↦ 0
    let G₀ : ℝ → ℝ := fun r ↦ (ν * ω / 2) * (r - 1) * Real.exp (-((r - 1) ^ 2))
    ∃ F G F_r G_r : ℝ → ℝ → ℝ,
      (∀ r ∈ Ici (0 : ℝ), F 0 r = F₀ r ∧ G 0 r = G₀ r) ∧
      IsRadialColdPlasmaSol 2 ν F G F_r G_r (Icc 0 (Real.pi / ω)) (Ioi 0) ∧
      IsColdPlasmaSol ν (fun t ↦ radialField (d := 2) (F t))
        (fun t ↦ radialField (d := 2) (G t)) (Icc 0 (Real.pi / ω)) Set.univ ∧
      (∀ t ∈ Icc 0 (Real.pi / ω), ContDiff ℝ 1 (radialField (d := 2) (F t)) ∧
        ContDiff ℝ 1 (radialField (d := 2) (G t))) := by
  intro ν ω F₀ G₀
  set T : ℝ := Real.pi / ω
  let G₀' : ℝ → ℝ := fun r ↦ (ν * ω / 2) * (1 - 2 * (r - 1) ^ 2) * Real.exp (-((r - 1) ^ 2))
  obtain ⟨hω_gt, _, hG₀_deriv, hG₀_abs, hrG₀'_abs⟩ := theorem2c_G0_props (ν := ν) (ω := ω) rfl rfl
  have hT_pos : 0 < T := div_pos Real.pi_pos (by linarith)
  obtain ⟨R, hR, R₀, hR₀, hR₀R, hsub⟩ :=
    exists_uniform_subball_of_lyapunov (d := 2) le_rfl (ν := ν) (by dsimp only [ν]; norm_num)
      (B := 1 / 50) (GBar := 1 / 200) (by norm_num) (by norm_num)
  have hball_Ici : ∀ r₀ ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ),
      (charState 2 ν R hR F₀ G₀ t r₀).1 ^ 2 + (charState 2 ν R hR F₀ G₀ t r₀).2.1 ^ 2 ≤ R₀ ^ 2 ∧
      (charState 2 ν R hR F₀ G₀ t r₀).2.1 < 1 / (2 : ℝ) := fun r₀ _ t ht ↦ by
    have hG := hG₀_abs r₀
    simpa only [charState_apply, Nat.cast_ofNat] using
      (hsub (by simp [F₀]) (hG.trans (by norm_num)) ((abs_le.mp hG).2)).1 t ht
  obtain ⟨δ₁, hδ₁, hleft⟩ := extend_ball_and_radonQ_left (d := 2) (ν := ν) hR hR₀ hR₀R
    (B := 1 / 50) (by norm_num) (F₀ := F₀) (G₀ := G₀) (F₀' := fun _ ↦ 0) (G₀' := G₀')
    (fun r₀ hr₀ ↦ by
      simpa [charState_apply, smoothPlasmaFlow_zero] using (hball_Ici r₀ hr₀ 0 le_rfl).1)
    (fun r₀ _ ↦ ⟨by simp, hrG₀'_abs r₀⟩)
  have hQ_Icc := theorem2c_radonQ_ge_half (ν := ν) (ω := ω) rfl rfl hR hR₀ hR₀R hball_Ici
  obtain ⟨δ₂, hδ₂, hright⟩ := extend_ball_and_radonQ_right (d := 2) (ν := ν) hR hR₀ hR₀R
    (B := 1 / 50) (by norm_num) hT_pos.le (cQ := 1 / 2) (by norm_num)
    (F₀ := F₀) (G₀ := G₀) (F₀' := fun _ ↦ 0) (G₀' := G₀')
    (fun r₀ hr₀ t ht ↦ (hball_Ici r₀ hr₀ t ht.1).1)
    (fun r₀ hr₀ ↦ hQ_Icc r₀ hr₀ T ⟨hT_pos.le, le_rfl⟩) (fun r₀ _ ↦ ⟨by simp, hrG₀'_abs r₀⟩)
  obtain ⟨F, G, F_r, G_r, _, h0, hrad, hcp, hcd, _, _⟩ := exists_radialColdPlasmaSol_of_flow
    (d := 2) (ν := ν) hR (J_open := Ioo (-δ₁) (T + δ₂)) (I := Icc 0 T)
    isOpen_Ioo ordConnected_Ioo ⟨neg_lt_zero.mpr hδ₁, by linarith⟩
    (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun r _ ↦ (hasDerivAt_const r (0 : ℝ)).hasDerivWithinAt) continuousOn_const
    (fun r _ ↦ (hG₀_deriv r).hasDerivWithinAt) (Continuous.continuousOn (by fun_prop))
    (fun r₀ hr₀ t ht ↦ by
      rcases le_or_gt t 0 with ht0 | ht0
      · exact (hleft r₀ hr₀ t ⟨ht.1.le, ht0⟩).1
      · rcases le_or_gt t T with htT | htT
        exacts [(hball_Ici r₀ hr₀ t ht0.le).1.trans_lt (by nlinarith),
          (hright r₀ hr₀ t ⟨htT.le, ht.2.le⟩).1])
    (fun r₀ hr₀ t ht ↦ by
      rcases le_or_gt t 0 with ht0 | ht0
      · exact (hleft r₀ hr₀ t ⟨ht.1.le, ht0⟩).2
      · rcases le_or_gt t T with htT | htT
        exacts [by linarith [hQ_Icc r₀ hr₀ t ⟨ht0.le, htT⟩],
          (hright r₀ hr₀ t ⟨htT.le, ht.2.le⟩).2])
  exact ⟨F, G, F_r, G_r, h0.1, hrad, hcp, hcd⟩

/-- **Full PDE-level refutation of Theorem 2(c) (`\eqref{suffcond3}`, lines 239–243)**: for `d = 2`,
`ν = 1 / 100`, `ω = √(1 - ν^2 / 4)`, and smooth radial initial data `F₀(r) = 0`,
`G₀(r) = (ν ω / 2)(r - 1) exp(-(r - 1)^2)` satisfying both `G₀(r) < 1 / 2` and the standing
positivity condition `1 - div E₀(x) > 0` everywhere on `ℝ²`, at `r₀ = 1` we have `H₀ = 0 ≤ 0`,
`H₁ = -ν ω / 2 < 0`, `M_- = 1`, `J_+ = ω^2`, and `f3FunctionalPaper = 1 ≥ 1`, yet the exact
characteristic Hill solution `H(t) = -(ν / 2) sin(ω t)` keeps
`1 + ∫₀ᵗ H(τ) exp(-(ν/2) τ) dτ > 9 / 10 > 0` for all `t ≥ 0` and a full-space `C¹` radial
cold-plasma PDE solution exists on `[0, π / ω] × ℝ²` (no blowup). -/
theorem counterexample_theorem2c_no_blowup :
    let ν : ℝ := 1 / 100
    let ω : ℝ := Real.sqrt (1 - ν ^ 2 / 4)
    let F₀ : ℝ → ℝ := fun _ ↦ 0
    let G₀ : ℝ → ℝ := fun r ↦ (ν * ω / 2) * (r - 1) * Real.exp (-((r - 1) ^ 2))
    let H : ℝ → ℝ := fun t ↦ -(ν / 2) * Real.sin (ω * t)
    let Z : ℝ → ℝ := fun t ↦ -(ν * ω / 2) * Real.cos (ω * t)
    ContDiff ℝ (⊤ : ℕ∞) F₀ ∧ ContDiff ℝ (⊤ : ℕ∞) G₀ ∧
      (∀ r : ℝ, G₀ r < 1 / 2) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), 0 < 1 - euclidDiv (radialField (d := 2) G₀) x) ∧
      F₀ 1 = 0 ∧ G₀ 1 = 0 ∧ HasDerivAt G₀ (ν * ω / 2) 1 ∧
      h0Val 0 ≤ 0 ∧ h1Val 2 ν (F₀ 1) 0 (ν * ω / 2) < 0 ∧
      IsCharacteristicFG 2 ν (fun _ ↦ 0) (fun _ ↦ 0) (Ici 0) ∧
      IsHillSol 2 ν (fun _ ↦ 0) (fun _ ↦ 0) H Z (Ici 0) ∧
      H 0 = h0Val 0 ∧ Z 0 = h1Val 2 ν (F₀ 1) 0 (ν * ω / 2) ∧
      f3FunctionalPaper ν (mFactor 2 0 0) (jPlusSharp 2 ν 0 0)
        (h0Val 0) (h1Val 2 ν (F₀ 1) 0 (ν * ω / 2)) = 1 ∧
      (∀ t ∈ Ici (0 : ℝ), 9 / 10 <
        1 + ∫ τ in (0 : ℝ)..t, H τ * Real.exp (-(ν / 2) * τ) * radonWeightS 2 (fun _ ↦ 0) τ) ∧
      ∃ F G F_r G_r : ℝ → ℝ → ℝ,
        (∀ r ∈ Ici (0 : ℝ), F 0 r = F₀ r ∧ G 0 r = G₀ r) ∧
        IsRadialColdPlasmaSol 2 ν F G F_r G_r (Icc 0 (Real.pi / ω)) (Ioi 0) ∧
        IsColdPlasmaSol ν (fun t ↦ radialField (d := 2) (F t))
          (fun t ↦ radialField (d := 2) (G t)) (Icc 0 (Real.pi / ω)) Set.univ ∧
        (∀ t ∈ Icc 0 (Real.pi / ω), ContDiff ℝ 1 (radialField (d := 2) (F t)) ∧
          ContDiff ℝ 1 (radialField (d := 2) (G t))) := by
  intro ν ω F₀ G₀ H Z
  obtain ⟨hω_gt, hω_lt_one, hG₀_deriv, hG₀_abs, _⟩ := theorem2c_G0_props (ν := ν) (ω := ω) rfl rfl
  have hω_sq : ω ^ 2 = 39999 / 40000 := by
    dsimp only [ω, ν]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hω_pos : 0 < ω := by linarith
  have hc_lt : ν * ω / 2 < 1 / 200 := by dsimp only [ν]; nlinarith
  have hG₀_cd : ContDiff ℝ (⊤ : ℕ∞) G₀ := by dsimp only [G₀]; fun_prop
  have hG₀_deriv1 : HasDerivAt G₀ (ν * ω / 2) 1 := by simpa using hG₀_deriv 1
  have hn₀_pos : ∀ x : EuclideanSpace ℝ (Fin 2),
      0 < 1 - euclidDiv (radialField (d := 2) G₀) x := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; rw [euclidDiv_radialField_zero hG₀_cd.continuous.continuousAt]
      dsimp only [G₀]; norm_num; nlinarith [Real.exp_pos (-1 : ℝ)]
    · rw [euclidDiv_radialField_of_ne hx (hG₀_deriv ‖x‖)]
      set u : ℝ := ‖x‖ - 1
      have hpoly : 1 + 3 * u - 2 * u ^ 2 - 2 * u ^ 3 ≤ 10 * (1 + u ^ 2) := by
        have hu : 0 ≤ u + 1 := by dsimp only [u]; linarith [norm_nonneg x]
        nlinarith [mul_nonneg (sq_nonneg u) hu, sq_nonneg (u - 3 / 20)]
      have hratio : (1 + 3 * u - 2 * u ^ 2 - 2 * u ^ 3) * Real.exp (-(u ^ 2)) ≤ 10 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        linarith [Real.add_one_le_exp (u ^ 2)]
      have heq : (2 : ℕ) * G₀ ‖x‖ + ‖x‖ * ((ν * ω / 2) * (1 - 2 * (‖x‖ - 1) ^ 2) *
          Real.exp (-((‖x‖ - 1) ^ 2))) =
          (ν * ω / 2) * ((1 + 3 * u - 2 * u ^ 2 - 2 * u ^ 3) * Real.exp (-(u ^ 2))) := by
        dsimp only [G₀, u]; push_cast; ring
      rw [heq]; nlinarith
  have hFG0 : IsCharacteristicFG 2 ν (fun _ ↦ 0) (fun _ ↦ 0) (Ici 0) :=
    fun t _ ↦ ⟨by simpa using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt,
      by simpa using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt⟩
  have hHZ0 : IsHillSol 2 ν (fun _ ↦ 0) (fun _ ↦ 0) H Z (Ici 0) := fun t _ ↦
    ⟨((((Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).const_mul
      (-(ν / 2))).hasDerivWithinAt).congr_deriv (by dsimp only [Z, id_eq]; ring),
     ((((Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).const_mul
      (-(ν * ω / 2))).hasDerivWithinAt).congr_deriv (by
        dsimp only [H, id_eq]; rw [hillPotentialJ_def,
          show 1 - ν ^ 2 / 4 =
            ω ^ 2 by dsimp only [ω]; rw [Real.sq_sqrt (by dsimp only [ν]; norm_num)]]
        ring)⟩
  have hf3_eq : f3FunctionalPaper ν (mFactor 2 0 0) (jPlusSharp 2 ν 0 0)
      (h0Val 0) (h1Val 2 ν (F₀ 1) 0 (ν * ω / 2)) = 1 := by
    have hJ : jPlusSharp 2 ν 0 0 = ω ^ 2 := by
      simp only [jPlusSharp_def, ω]; rw [Real.sq_sqrt (by dsimp only [ν]; norm_num)]; norm_num
    simp only [f3FunctionalPaper_def, h0Val_def, h1Val_def, F₀, hJ, mFactor_def, Nat.cast_ofNat,
      sub_self, zero_div, zero_sub, mul_zero]
    rw [show 0 ^ 2 + (ω ^ 2)⁻¹ * (-(ν * ω / 2)) ^ 2 = (ν / 2) ^ 2 by
      field_simp [hω_pos.ne']; ring, Real.sqrt_sq (by dsimp only [ν]; norm_num)]
    dsimp only [ν]; norm_num
  refine ⟨contDiff_const, hG₀_cd,
    fun r ↦ by have hGr : G₀ r ≤ 1 / 200 := (abs_le.mp (hG₀_abs r)).2; linarith, hn₀_pos, rfl,
    by simp [G₀], hG₀_deriv1, by simp [h0Val_def],
    by simp only [h1Val_def, F₀, Nat.cast_ofNat, sub_self, zero_div, zero_sub, mul_zero]
       exact neg_lt_zero.mpr (by dsimp only [ν]; positivity),
    hFG0, hHZ0, by simp [H, h0Val_def], by simp [Z, h1Val_def, F₀], hf3_eq, fun t ht ↦ ?_,
    theorem2c_counterexample_pde⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ ↦ exp_sin_antideriv (by dsimp only [ν]; linarith : (ν / 2) ^ 2 + ω ^ 2 = 1) s)
    (Continuous.intervalIntegrable (by fun_prop) 0 t)
  rw [intervalIntegral.integral_congr (g := fun τ ↦ -(ν / 2) * Real.sin (ω * τ) *
      Real.exp (-(ν / 2) * τ)) (fun τ _ ↦ by simp [H, radonWeightS_def]), hftc]
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, Real.exp_zero, mul_one]
  have htrig_lo : -(ν / 2 + ω) ≤ (ν / 2) * Real.sin (ω * t) + ω * Real.cos (ω * t) := by
    dsimp only [ν]; nlinarith [Real.neg_one_le_sin (ω * t), Real.neg_one_le_cos (ω * t)]
  have hexp_le : (ν / 2) * Real.exp (-(ν / 2) * t) ≤ ν / 2 := by
    have h1 : Real.exp (-(ν / 2) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by dsimp only [ν]; nlinarith [show 0 ≤ t from ht])
    dsimp only [ν] at h1 ⊢; nlinarith
  have hprod := (mul_le_mul_of_nonpos_left hexp_le (by dsimp only [ν]; linarith)).trans
    (mul_le_mul_of_nonneg_right htrig_lo (by dsimp only [ν]; positivity))
  rw [← mul_assoc] at hprod; dsimp only [ν] at hprod ⊢; linarith [hω_lt_one]

/-! ### 3. Counterexample for `inf` vs `sup` in Theorem 2(a)–(b) -/

/-- **Counterexample (`inf` vs `sup` in Theorem 2(a)–(b), lines 222, 228)**: for `d = 2`, `ν = 1`,
and compactly supported `C^∞` radial initial data `(F₀, G₀)` with `G₀ ≡ 0` (so `G₀ < 1 / 2` and
initial electron density `1 - div E₀ ≡ 1 > 0` everywhere on `ℝ²`) vanishing identically for `r ≥ 2`
(so `f1Functional = 0 < 1` on `[2, ∞)` and `sInf = 0 < 1`), along the characteristic `r₀ = 1` the
Radon denominator `1 + ∫₀ᵗ H(τ) exp(-(1/2) τ) dτ` vanishes at some `t_* ∈ (0, π / (2 ω))`, and no
`C¹` radial cold-plasma PDE solution exists on `[0, t_*] × (0, ∞)`. -/
theorem counterexample_inf_vs_sup_theorem2ab :
    ∃ F₀ G₀ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) F₀ ∧ ContDiff ℝ (⊤ : ℕ∞) G₀ ∧
      ContDiff ℝ (⊤ : ℕ∞) (radialField (d := 2) F₀) ∧
      ContDiff ℝ (⊤ : ℕ∞) (radialField (d := 2) G₀) ∧
      (∀ r : ℝ, G₀ r < 1 / 2) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), 0 < 1 - euclidDiv (radialField (d := 2) G₀) x) ∧
      (∀ r ≥ 2, F₀ r = 0 ∧ G₀ r = 0 ∧ HasDerivAt F₀ 0 r ∧ HasDerivAt G₀ 0 r) ∧
      (∀ r ≥ 2, f1Functional 1 (mFactor 2 (G₀ r) (G₀ r))
        (h0Val 0) (h1Val 2 1 (F₀ r) 0 0) 0 = 0) ∧
      let ω : ℝ := Real.sqrt (3 / 4)
      let H : ℝ → ℝ := fun t ↦ -6 * Real.cos (ω * t) + (3 / ω) * Real.sin (ω * t)
      let Z : ℝ → ℝ := fun t ↦ (6 * ω) * Real.sin (ω * t) + 3 * Real.cos (ω * t)
      F₀ 1 = 0 ∧ G₀ 1 = 0 ∧ HasDerivAt F₀ (-6) 1 ∧ HasDerivAt G₀ 0 1 ∧
        IsHillSol 2 1 (fun _ ↦ 0) (fun _ ↦ 0) H Z (Ici 0) ∧
        H 0 = h0Val (-6) ∧ Z 0 = h1Val 2 1 (F₀ 1) (-6) 0 ∧
        ∃ t_star ∈ Ioo 0 (Real.pi / (2 * ω)),
          (1 + ∫ τ in (0 : ℝ)..t_star,
            H τ * Real.exp (-(1 / 2 : ℝ) * τ) * radonWeightS 2 (fun _ ↦ 0) τ = 0) ∧
          ¬ ∃ (F G F_r G_r : ℝ → ℝ → ℝ) (U : Set ℝ),
            IsOpen U ∧ Icc 0 t_star ⊆ U ∧
            ContDiffOn ℝ 1 (Function.uncurry F) (U ×ˢ Ioi 0) ∧
            ContDiffOn ℝ 1 (Function.uncurry G) (U ×ˢ Ioi 0) ∧
            IsRadialColdPlasmaSol 2 1 F G F_r G_r (Icc 0 t_star) (Ioi 0) ∧
            (∀ r ∈ Ioi (0 : ℝ), F 0 r = F₀ r ∧ G 0 r = G₀ r) := by
  set ψ : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  set F₀ : ℝ → ℝ := fun r ↦ -6 * (r - 1) * ψ r; set G₀ : ℝ → ℝ := fun _ ↦ 0
  have hF₀_cd : ContDiff ℝ (⊤ : ℕ∞) F₀ :=
    (contDiff_const.mul (contDiff_id.sub contDiff_const)).mul ψ.contDiff
  have hF₀_out : ∀ r : ℝ, |r - 1| ≥ 1 / 2 → F₀ r = 0 := fun r hr ↦ by
    simp [F₀, bump_eq_zero_of_abs_ge ψ rfl hr]
  have hradG0 : radialField (d := 2) G₀ = fun _ ↦ 0 :=
    funext fun x ↦ by simp [radialField_apply, G₀]
  have hF₀_far : ∀ r ≥ 2, F₀ r = 0 ∧ G₀ r = 0 ∧ HasDerivAt F₀ 0 r ∧ HasDerivAt G₀ 0 r :=
    fun r hr ↦ by
      have hev : F₀ =ᶠ[𝓝 r] 0 :=
        (eventually_gt_nhds (by linarith : (3 / 2 : ℝ) < r)).mono fun y hy ↦
          hF₀_out y (by rw [abs_of_pos (by linarith)]; linarith)
      exact ⟨hev.eq_of_nhds, rfl, (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev,
        hasDerivAt_const r 0⟩
  have hF₀_d1 : HasDerivAt F₀ (-6) 1 := by
    have hev : F₀ =ᶠ[𝓝 (1 : ℝ)] fun r ↦ -6 * (r - 1) :=
      ψ.eventuallyEq_one.mono fun r hr ↦ by simp [F₀, hr]
    exact (by simpa using ((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul (-6 : ℝ) :
      HasDerivAt (fun r : ℝ ↦ -6 * (r - 1)) (-6) 1).congr_of_eventuallyEq hev
  refine ⟨F₀, G₀, hF₀_cd, contDiff_const,
    contDiff_top_radialField_of_vanish_near_zero hF₀_cd fun r hr ↦
      hF₀_out r (by rw [abs_of_neg (by linarith)]; linarith),
    hradG0 ▸ contDiff_const, fun _ ↦ by dsimp only [G₀]; norm_num,
    fun x ↦ by rw [hradG0, euclidDiv_def]; simp, hF₀_far,
    fun r hr ↦ by simp [f1Functional_def, h0Val_def, h1Val_def, (hF₀_far r hr).1], ?_⟩
  intro ω H Z
  have hω_sq : ω ^ 2 = 3 / 4 := by dsimp only [ω]; rw [Real.sq_sqrt (by norm_num)]
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by norm_num)
  have hω_gt : (4 / 5 : ℝ) < ω := by
    nlinarith [show (4 / 5 : ℝ) ^ 2 < ω ^ 2 by rw [hω_sq]; norm_num]
  have hω_lt : ω < 1 := by nlinarith [sq_nonneg (ω - 1)]
  have hsc : ∀ t, HasDerivAt (fun s ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t := fun t ↦ by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)
  have hss : ∀ t, HasDerivAt (fun s ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t := fun t ↦ by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)
  have hHZ : IsHillSol 2 1 (fun _ ↦ 0) (fun _ ↦ 0) H Z (Ici 0) := fun t _ ↦
    ⟨((((hsc t).const_mul (-6)).add ((hss t).const_mul (3 / ω))).hasDerivWithinAt).congr_deriv
        (by dsimp only [Z]; field_simp [hω_pos.ne']),
      ((((hss t).const_mul (6 * ω)).add ((hsc t).const_mul 3)).hasDerivWithinAt).congr_deriv (by
        dsimp only [H]; rw [hillPotentialJ_def, show 1 - (1 : ℝ) ^ 2 / 4 = ω ^ 2 by linarith]
        field_simp [hω_pos.ne']; ring)⟩
  let Q : ℝ → ℝ := fun t ↦
    1 + ∫ τ in (0 : ℝ)..t, H τ * Real.exp (-(1 / 2 : ℝ) * τ) * radonWeightS 2 (fun _ ↦ 0) τ
  have hanti : ∀ s : ℝ, HasDerivAt
      (fun τ ↦ -(6 / ω) * Real.exp (-(1 / 2 : ℝ) * τ) * Real.sin (ω * τ))
      (H s * Real.exp (-(1 / 2 : ℝ) * s) * radonWeightS 2 (fun _ ↦ 0) s) s := fun s ↦ by
    have he : HasDerivAt (fun τ ↦ Real.exp (-(1 / 2 : ℝ) * τ))
        (Real.exp (-(1 / 2 : ℝ) * s) * (-(1 / 2 : ℝ))) s := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_exp (-(1 / 2 : ℝ) * s)).comp s ((hasDerivAt_id s).const_mul (-(1 / 2 : ℝ)))
    refine ((he.const_mul (-(6 / ω))).mul (hss s)).congr_deriv ?_
    simp only [H, radonWeightS_def, mul_zero, Real.exp_zero, mul_one]; field_simp [hω_pos.ne']; ring
  have hQ_eq : ∀ t : ℝ, Q t = 1 - (6 / ω) * Real.exp (-(1 / 2 : ℝ) * t) * Real.sin (ω * t) := by
    intro t; dsimp only [Q]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hanti s)
      (Continuous.intervalIntegrable (by dsimp only [H, radonWeightS_def]; fun_prop) 0 t)]
    simp only [mul_zero, Real.sin_zero, sub_zero]; ring
  set t₁ : ℝ := Real.pi / (2 * ω)
  have ht₁_pos : 0 < t₁ := div_pos Real.pi_pos (by positivity)
  have hQ_t₁ : Q t₁ < 0 := by
    rw [hQ_eq t₁, show ω * t₁ = Real.pi / 2 by dsimp only [t₁]; field_simp [hω_pos.ne'],
      Real.sin_pi_div_two, mul_one]
    have hexp_arg : (1 / 2 : ℝ) * t₁ < 1 := by
      dsimp only [t₁]; rw [show (1 / 2 : ℝ) * (Real.pi / (2 * ω)) = Real.pi / (4 * ω) by ring,
        div_lt_one (by positivity)]; linarith [Real.pi_lt_d2]
    have hexp_lt : Real.exp ((1 / 2 : ℝ) * t₁) < 3 :=
      (Real.exp_lt_exp.mpr hexp_arg).trans (Real.exp_one_lt_d9.trans (by norm_num))
    have hgt1 : 1 < (6 / ω) * Real.exp (-(1 / 2 : ℝ) * t₁) := by
      rw [show -(1 / 2 : ℝ) * t₁ = -((1 / 2 : ℝ) * t₁) by ring, Real.exp_neg, ← div_eq_mul_inv,
        one_lt_div (Real.exp_pos _)]
      linarith [(lt_div_iff₀ hω_pos).mpr (by linarith : (3 : ℝ) * ω < 6)]
    linarith
  obtain ⟨t_star, ht_mem, hQ_star⟩ := intermediate_value_Icc' ht₁_pos.le
    (show Continuous Q by rw [show Q = _ from funext hQ_eq]; fun_prop).continuousOn
    ⟨hQ_t₁.le, by rw [hQ_eq 0]; simp⟩
  have ht_pos : 0 < t_star :=
    ht_mem.1.lt_of_ne fun h0 ↦ by rw [← h0, hQ_eq 0] at hQ_star; norm_num at hQ_star
  have ht_lt : t_star < t₁ := ht_mem.2.lt_of_ne fun heq ↦ by rw [heq] at hQ_star; linarith
  have hFG0 : IsCharacteristicFG 2 1 (fun _ ↦ 0) (fun _ ↦ 0) (Icc 0 t_star) :=
    fun t _ ↦ ⟨by simpa using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt,
      by simpa using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt⟩
  have hH0 : H 0 = h0Val (-6) := by simp [H, h0Val_def]
  have hZ0 : Z 0 = h1Val 2 1 (F₀ 1) (-6) 0 := by simp [Z, h1Val_def, F₀]; norm_num
  obtain ⟨Qm, Pm, hQP, hQ0, hP0, _, hQeq⟩ := isHillSol_to_blockLinear ordConnected_Icc
    ⟨le_rfl, ht_pos.le⟩ hFG0 (fun t _ ↦ (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt) rfl
    (fun t ht ↦ ⟨(hHZ t ht.1).1.mono Icc_subset_Ici_self, (hHZ t ht.1).2.mono Icc_subset_Ici_self⟩)
    hH0 (by simpa [F₀] using hZ0)
  exact ⟨by simp [F₀], rfl, hF₀_d1, hasDerivAt_const 1 0, hHZ, hH0, hZ0, t_star, ⟨ht_pos, ht_lt⟩,
    hQ_star, not_exists_radialColdPlasmaSol_of_Q_eq_zero ht_pos (by norm_num : (0 : ℝ) < 1)
      hF₀_d1 (hasDerivAt_const 1 (0 : ℝ)) hFG0 (by simp [F₀]) rfl hQP hQ0 (by simpa using hP0)
      ((hQeq t_star ⟨ht_pos.le, le_rfl⟩).trans hQ_star)⟩

/-! ### 4. Necessity of Initial Density Positivity in Theorem 3 (`ν > 2`) -/

/-- **Necessity of `1 - div E₀ > 0` in Theorem 3 (`ν > 2`)**: for `d = 2`, smooth compactly
supported radial data `F₀ ≡ 0`, `G₀(r) = (2(r - 1) - 8(r - 1)^2) ψ(r)` satisfies `G₀(r) < 1 / 2`
everywhere on `ℝ`, yet has negative initial electron density `1 - div E₀(x) = -1 < 0` on
`‖x‖ = 1`. For **every** overdamped damping parameter `ν > 2`, the exact Radon denominator along
`r₀ = 1` satisfies `Q(t_blow) = 0` for some `t_blow > 0`, and no jointly `C¹` radial cold-plasma
PDE solution exists on `[0, t_blow] × (0, ∞)`. -/
theorem counterexample_theorem3_nonpos_density_blowup :
    ∃ F₀ G₀ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) F₀ ∧ ContDiff ℝ (⊤ : ℕ∞) G₀ ∧
      ContDiff ℝ (⊤ : ℕ∞) (radialField (d := 2) F₀) ∧
      ContDiff ℝ (⊤ : ℕ∞) (radialField (d := 2) G₀) ∧
      (∀ r : ℝ, G₀ r < 1 / 2) ∧
      F₀ 1 = 0 ∧ G₀ 1 = 0 ∧ HasDerivAt G₀ 2 1 ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ = 1 →
        1 - euclidDiv (radialField (d := 2) G₀) x = -1) ∧
      ∀ ν : ℝ, 2 < ν →
        let l₁ : ℝ := (ν - Real.sqrt (ν ^ 2 - 4)) / 2
        let l₂ : ℝ := (ν + Real.sqrt (ν ^ 2 - 4)) / 2
        let Q : ℝ → ℝ := fun t ↦
          -1 + 2 * (l₂ * Real.exp (-l₁ * t) - l₁ * Real.exp (-l₂ * t)) / (l₂ - l₁)
        let P₁ : ℝ → ℝ := fun t ↦
          2 * (Real.exp (-l₂ * t) - Real.exp (-l₁ * t)) / (l₂ - l₁)
        let P₂ : ℝ → ℝ := fun t ↦
          2 * (l₂ * Real.exp (-l₁ * t) - l₁ * Real.exp (-l₂ * t)) / (l₂ - l₁)
        Matrix.IsBlockLinearSolOn (fun _ ↦ 0) (fun _ ↦ Matrix.radonCouplingRow)
          (fun _ ↦ 0) (plasmaRiccatiM22 2 ν (fun _ ↦ 0) (fun _ ↦ 0))
          (fun t ↦ Matrix.of fun _ _ ↦ Q t) (uvMatrix P₁ P₂) (Ici 0) ∧
        Q 0 = 1 ∧ P₁ 0 = 0 ∧ P₂ 0 = 2 ∧
        ∃ t_blow > 0, Q t_blow = 0 ∧
          ¬ ∃ (F G F_r G_r : ℝ → ℝ → ℝ) (U : Set ℝ),
            IsOpen U ∧ Icc 0 t_blow ⊆ U ∧
            ContDiffOn ℝ 1 (Function.uncurry F) (U ×ˢ Ioi 0) ∧
            ContDiffOn ℝ 1 (Function.uncurry G) (U ×ˢ Ioi 0) ∧
            IsRadialColdPlasmaSol 2 ν F G F_r G_r (Icc 0 t_blow) (Ioi 0) ∧
            (∀ r ∈ Ioi (0 : ℝ), F 0 r = F₀ r ∧ G 0 r = G₀ r) := by
  set ψ : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  set F₀ : ℝ → ℝ := fun _ ↦ 0
  set G₀ : ℝ → ℝ := fun r ↦ (2 * (r - 1) - 8 * (r - 1) ^ 2) * ψ r
  have hG₀_cd : ContDiff ℝ (⊤ : ℕ∞) G₀ :=
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).sub
      (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2))).mul ψ.contDiff
  have hradF_zero : radialField (d := 2) F₀ = fun _ ↦ 0 := funext fun x ↦ by
    simp [radialField_apply, F₀]
  have hradG_cd : ContDiff ℝ (⊤ : ℕ∞) (radialField (d := 2) G₀) :=
    contDiff_top_radialField_of_vanish_near_zero hG₀_cd fun r hr ↦ by
      simp [G₀, bump_eq_zero_of_abs_ge ψ rfl (by rw [abs_of_neg (by linarith)]; linarith)]
  have hG₀_lt : ∀ r : ℝ, G₀ r < 1 / 2 := fun r ↦ by
    have hq : 2 * (r - 1) - 8 * (r - 1) ^ 2 ≤ 1 / 8 := by nlinarith [sq_nonneg (r - 1 - 1 / 8)]
    dsimp only [G₀]; nlinarith [ψ.nonneg (x := r), ψ.le_one (x := r)]
  have hG₀_deriv1 : HasDerivAt G₀ 2 1 := by
    have hev : G₀ =ᶠ[𝓝 (1 : ℝ)] fun r ↦ 2 * (r - 1) - 8 * (r - 1) ^ 2 :=
      ψ.eventuallyEq_one.mono fun r hr ↦ by simp [G₀, hr]
    have h1 : HasDerivAt (fun r : ℝ ↦ 2 * (r - 1)) 2 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun r : ℝ ↦ 8 * (r - 1) ^ 2) 0 1 := by
      simpa using (((hasDerivAt_id (1 : ℝ)).sub_const 1).pow 2).const_mul (8 : ℝ)
    have h12 : HasDerivAt (fun r : ℝ ↦ 2 * (r - 1) - 8 * (r - 1) ^ 2) 2 1 := by
      simpa using h1.fun_sub h2
    exact h12.congr_of_eventuallyEq hev
  have hn₀_neg : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ = 1 →
      1 - euclidDiv (radialField (d := 2) G₀) x = -1 := fun x hx ↦ by
    rw [euclidDiv_radialField_of_ne (fun h0 ↦ by simp [h0] at hx) (hx.symm ▸ hG₀_deriv1), hx]
    simp [G₀]; norm_num
  refine ⟨F₀, G₀, contDiff_const, hG₀_cd, hradF_zero ▸ contDiff_const, hradG_cd, hG₀_lt,
    rfl, by simp [G₀], hG₀_deriv1, hn₀_neg, ?_⟩
  intro ν hν l₁ l₂ Q P₁ P₂
  have hdisc : 0 < ν ^ 2 - 4 := by nlinarith
  set s : ℝ := Real.sqrt (ν ^ 2 - 4)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc
  have hs_sq : s ^ 2 = ν ^ 2 - 4 := Real.sq_sqrt hdisc.le
  have hdiff_ne : l₂ - l₁ ≠ 0 := by
    rw [show l₂ - l₁ = s by dsimp only [l₁, l₂, s]; ring]; exact hs_pos.ne'
  have hsum : l₁ + l₂ = ν := by dsimp only [l₁, l₂]; ring
  have hprod : l₁ * l₂ = 1 := by dsimp only [l₁, l₂]; linear_combination -(1 / 4 : ℝ) * hs_sq
  have hl₁_pos : 0 < l₁ := by
    have hlt : s < ν := by nlinarith [sq_nonneg (ν - s)]
    dsimp only [l₁, s]; linarith
  have hl₂_pos : 0 < l₂ := by dsimp only [l₂]; positivity
  have hexp_d : ∀ a t : ℝ, HasDerivAt (fun τ ↦ Real.exp (-a * τ)) (-a * Real.exp (-a * t)) t :=
    fun a t ↦ (((Real.hasDerivAt_exp (-a * t)).comp t
      ((hasDerivAt_id t).const_mul (-a)))).congr_deriv (by ring)
  have hP₁_deriv : ∀ t : ℝ, HasDerivAt P₁ (-ν * P₁ t - P₂ t) t := fun t ↦ by
    refine ((((hexp_d l₂ t).sub (hexp_d l₁ t)).const_mul 2).div_const (l₂ - l₁)).congr_deriv ?_
    dsimp only [P₁, P₂]; field_simp [hdiff_ne]
    linear_combination 2 * (Real.exp (-(l₂ * t)) - Real.exp (-(l₁ * t))) * hsum
  have hP₂_deriv : ∀ t : ℝ, HasDerivAt P₂ (P₁ t) t := fun t ↦ by
    refine (((((hexp_d l₁ t).const_mul l₂).sub ((hexp_d l₂ t).const_mul l₁)).const_mul 2).div_const
      (l₂ - l₁)).congr_deriv ?_
    dsimp only [P₁]; field_simp [hdiff_ne]
    linear_combination (Real.exp (-(l₂ * t)) - Real.exp (-(l₁ * t))) * hprod
  have hQP_Ici : Matrix.IsBlockLinearSolOn (fun _ ↦ 0) (fun _ ↦ Matrix.radonCouplingRow)
      (fun _ ↦ 0) (plasmaRiccatiM22 2 ν (fun _ ↦ 0) (fun _ ↦ 0))
      (fun t ↦ Matrix.of fun _ _ ↦ Q t) (uvMatrix P₁ P₂) (Ici 0) := by
    rw [Matrix.isBlockLinearSolOn_iff]; intro t _
    refine ⟨Matrix.hasDerivWithinAt_iff_entry.2 fun i j ↦ ?_,
      Matrix.hasDerivWithinAt_iff_entry.2 fun i j ↦ ?_⟩
    · fin_cases i; fin_cases j
      exact ((hP₂_deriv t).const_add (-1 : ℝ)).hasDerivWithinAt.congr_deriv
        (by simp [Matrix.mul_apply])
    · fin_cases i <;> fin_cases j
      · exact (hP₁_deriv t).hasDerivWithinAt.congr_deriv
          (by simp [Matrix.mul_apply, Fin.sum_univ_two]; ring)
      · exact (hP₂_deriv t).hasDerivWithinAt.congr_deriv
          (by simp [Matrix.mul_apply, Fin.sum_univ_two])
  have hQ0 : Q 0 = 1 := by dsimp only [Q]; simp; field_simp [hdiff_ne]; ring
  have hP₁0 : P₁ 0 = 0 := by dsimp only [P₁]; simp
  have hP₂0 : P₂ 0 = 2 := by dsimp only [P₂]; simp; field_simp [hdiff_ne]
  have hQ_lim : Tendsto Q atTop (𝓝 (-1 : ℝ)) := by
    have he : ∀ a : ℝ, 0 < a → Tendsto (fun t : ℝ ↦ Real.exp (-a * t)) atTop (𝓝 0) := fun a ha ↦
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) tendsto_id)
    have hlim : Tendsto Q atTop (𝓝 (-1 + 2 * (l₂ * 0 - l₁ * 0) / (l₂ - l₁))) :=
      tendsto_const_nhds.add ((tendsto_const_nhds.mul
        ((tendsto_const_nhds.mul (he l₁ hl₁_pos)).sub
          (tendsto_const_nhds.mul (he l₂ hl₂_pos)))).div_const (l₂ - l₁))
    simpa only [mul_zero, sub_zero, zero_div, add_zero] using hlim
  obtain ⟨T₁, hT₁⟩ := (tendsto_order.mp hQ_lim).2 0 (by norm_num) |>.exists_forall_of_atTop
  set t₁ : ℝ := max T₁ 1
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨t_blow, ht_mem, hQ_blow⟩ := intermediate_value_Icc' ht₁_pos.le
    (show Continuous Q by dsimp only [Q]; fun_prop).continuousOn
    ⟨(hT₁ t₁ (le_max_left _ _)).le, hQ0.symm ▸ zero_le_one⟩
  have ht_pos : 0 < t_blow :=
    ht_mem.1.lt_of_ne fun h0 ↦ by rw [← h0, hQ0] at hQ_blow; norm_num at hQ_blow
  have hFG0 : IsCharacteristicFG 2 ν (fun _ ↦ 0) (fun _ ↦ 0) (Icc 0 t_blow) :=
    fun t _ ↦ ⟨by simpa using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt,
      by simpa using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt⟩
  have hQP_Icc : Matrix.IsBlockLinearSolOn (fun _ ↦ 0) (fun _ ↦ Matrix.radonCouplingRow)
      (fun _ ↦ 0) (plasmaRiccatiM22 2 ν (fun _ ↦ 0) (fun _ ↦ 0))
      (fun t ↦ Matrix.of fun _ _ ↦ Q t) (uvMatrix P₁ P₂) (Icc 0 t_blow) := by
    rw [Matrix.isBlockLinearSolOn_iff] at hQP_Ici ⊢; intro t ht
    exact ⟨Matrix.hasDerivWithinAt_iff_entry.2 fun i j ↦
        (Matrix.hasDerivWithinAt_iff_entry.mp (hQP_Ici t ht.1).1 i j).mono Icc_subset_Ici_self,
      Matrix.hasDerivWithinAt_iff_entry.2 fun i j ↦
        (Matrix.hasDerivWithinAt_iff_entry.mp (hQP_Ici t ht.1).2 i j).mono Icc_subset_Ici_self⟩
  exact ⟨hQP_Ici, hQ0, hP₁0, hP₂0, t_blow, ht_pos, hQ_blow,
    not_exists_radialColdPlasmaSol_of_Q_eq_zero ht_pos (by norm_num : (0 : ℝ) < 1)
      (hasDerivAt_const 1 (0 : ℝ)) hG₀_deriv1 hFG0 rfl (by simp [G₀]) hQP_Icc
      (by ext i j; fin_cases i; fin_cases j; simp [hQ0])
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [hP₁0, hP₂0]) (by simp [hQ_blow])⟩

end Papers.arxiv_2301_00782

end
