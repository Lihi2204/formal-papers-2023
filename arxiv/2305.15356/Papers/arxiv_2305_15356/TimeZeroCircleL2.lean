module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Bieganowski, Tomasz Cieślak, Jakub
   Siemianowski, "Time-zero limits of Kaden's spirals and 2D Euler", arXiv:2305.15356,
   https://arxiv.org/abs/2305.15356. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15356.Defs
public import Papers.arxiv_2305_15356.TimeZeroRegularity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Spherical and Ball L^2 Norms of the Time-Zero Kaden Velocity

Formalization under standard Lean axioms of the spherical $L^2$ identities, disk kinetic energy
formula, local $L^2$ integrability, and critical/subcritical radial $L^2$ behavior of the
time-zero limit velocity field $v_\alpha$ from Section 1 and Section 3 (`\label{trzy}`,
Proposition 3.1 `\label{wlasnosci}`) of Bieganowski–Cieślak–Siemianowski (`arXiv:2305.15356`):

* Exact spherical $L^2$ norm `timeZeroVelocity_circle_l2_eq`
  ($\int_0^{2\pi} r \|v_\alpha(r e^{i\theta})\|^2\, d\theta =
  \frac{\pi \alpha^2}{2 \sin^2(\pi\alpha)} r^{2\alpha - 1}$, `\eqref{decays}`).
* Exact disk kinetic energy `integral_ball_timeZeroVelocity_norm_sq`
  ($\int_{B(0,r)} \|v_\alpha(x)\|^2\, dx =
  \frac{\pi \alpha^2}{2 \sin^2(\pi\alpha)} \frac{r^{2\alpha}}{2\alpha}$, `\eqref{kin_energ}`),
  local $L^2$ integrability `timeZeroVelocity_locallyIntegrable_sq`, and origin ball $L^2$
  vanishing `timeZeroVelocity_ball_l2_tendsto_zero` (Proposition 3.1).
* Subcritical spherical $L^2$ decay `timeZeroVelocity_circle_l2_tendsto_zero` for
  $\alpha \in (1/2, 1)$ (`\eqref{decay}`) and critical $\alpha = 1/2$ constant value $\pi/8$
  (`timeZeroVelocity_half_circle_l2_eq`) and non-decay
  (`timeZeroVelocity_half_circle_l2_not_tendsto_zero`).

## Source correspondence

* Section 1, `\eqref{kin_energ}`: `integral_ball_timeZeroVelocity_norm_sq`.
* Section 3, Proposition 3.1, `\eqref{decays}`:
  `timeZeroVelocity_circle_l2_eq`, `timeZeroVelocity_locallyIntegrable_sq`,
  `timeZeroVelocity_ball_l2_tendsto_zero`.
* Section 3, discussion following Proposition 3.1 (`\eqref{decay}`):
  `timeZeroVelocity_circle_l2_tendsto_zero`, `timeZeroVelocity_half_circle_l2_eq`,
  `timeZeroVelocity_half_circle_l2_not_tendsto_zero`.

## Formalization Notes

None in this section.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_15356

open Complex Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped InnerProductSpace Interval Real ENNReal

/-! ### Cotangent series identity and Fourier coefficients on the unit circle -/

private lemma ae_ne_real (c : ℝ) : ∀ᵐ θ : ℝ, θ ≠ c := by
  rw [ae_iff]
  have hset : {θ : ℝ | ¬ θ ≠ c} = {c} := by ext θ; simp
  rw [hset, Real.volume_singleton]

private lemma sin_pi_mul_ne_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Real.sin (Real.pi * α) ≠ 0 :=
  (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα0)
    (mul_lt_of_lt_one_right Real.pi_pos hα1)).ne'

private lemma tendsto_rpow_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun r : ℝ ↦ r ^ p) (𝓝[>] 0) (𝓝 0) := by
  have h0 : ContinuousAt (fun r : ℝ ↦ r ^ p) 0 :=
    (Real.continuous_rpow_const hp.le).continuousAt
  simpa [Real.zero_rpow hp.ne'] using h0.tendsto.mono_left nhdsWithin_le_nhds

private lemma summable_inv_nat_add_rpow_sq {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + c) ^ 2) := by
  have hbase : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    have h := Real.summable_one_div_nat_pow.mpr one_lt_two
    rw [← summable_nat_add_iff 1] at h
    exact h
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (hbase.mul_left (1 / c ^ 2))
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hle : c * ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) + c := by push_cast; nlinarith
  have hsq : c ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 ≤ ((n : ℝ) + c) ^ 2 := by
    nlinarith [mul_nonneg hc.le (Nat.cast_nonneg (n + 1) : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))]
  rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma tsum_inv_add_rpow_sq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∑' n : ℕ, 1 / ((n : ℝ) + α) ^ 2) + (∑' k : ℕ, 1 / ((k : ℝ) + 1 - α) ^ 2) =
      Real.pi ^ 2 / Real.sin (Real.pi * α) ^ 2 := by
  let t₀ : Set ℝ := Ioo (α / 2) ((α + 1) / 2)
  have ht₀_open : IsOpen t₀ := isOpen_Ioo
  have ht₀_conn : IsPreconnected t₀ := isPreconnected_Ioo
  have hα_mem : α ∈ t₀ := ⟨by linarith, by linarith⟩
  let g : ℕ → ℝ → ℝ := fun n x ↦ 1 / (x - ((n : ℝ) + 1)) + 1 / (x + ((n : ℝ) + 1))
  let g' : ℕ → ℝ → ℝ := fun n x ↦
    -(1 / (x - ((n : ℝ) + 1)) ^ 2) - 1 / (x + ((n : ℝ) + 1)) ^ 2
  let u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + (1 - α) / 2) ^ 2 + 1 / ((n : ℝ) + 1) ^ 2
  have hu : Summable u :=
    (summable_inv_nat_add_rpow_sq (by linarith) (by linarith)).add
      (summable_inv_nat_add_rpow_sq zero_lt_one le_rfl)
  have hg_deriv : ∀ (n : ℕ) (x : ℝ), x ∈ t₀ → HasDerivAt (g n) (g' n x) x := by
    intro n x hx
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hsub_ne : x - ((n : ℝ) + 1) ≠ 0 := by linarith [hx.2]
    have hadd_ne : x + ((n : ℝ) + 1) ≠ 0 := by linarith [hx.1]
    have hd1 : HasDerivAt (fun y : ℝ ↦ 1 / (y - ((n : ℝ) + 1)))
        (-(1 / (x - ((n : ℝ) + 1)) ^ 2)) x := by
      simp_rw [one_div]
      have h := ((hasDerivAt_id x).sub_const ((n : ℝ) + 1)).inv hsub_ne
      rw [id_eq] at h
      refine h.congr_deriv ?_
      ring
    have hd2 : HasDerivAt (fun y : ℝ ↦ 1 / (y + ((n : ℝ) + 1)))
        (-(1 / (x + ((n : ℝ) + 1)) ^ 2)) x := by
      simp_rw [one_div]
      have h := ((hasDerivAt_id x).add_const ((n : ℝ) + 1)).inv hadd_ne
      rw [id_eq] at h
      refine h.congr_deriv ?_
      ring
    exact (hd1.add hd2).congr_deriv (by dsimp [g']; ring)
  have hg'_bound : ∀ (n : ℕ) (x : ℝ), x ∈ t₀ → ‖g' n x‖ ≤ u n := by
    intro n x hx
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hsub_neg : x - ((n : ℝ) + 1) < 0 := by linarith [hx.2]
    have hadd_pos : 0 < x + ((n : ℝ) + 1) := by linarith [hx.1]
    have h1_sq : ((n : ℝ) + (1 - α) / 2) ^ 2 ≤ (x - ((n : ℝ) + 1)) ^ 2 := by
      rw [← sq_abs (x - ((n : ℝ) + 1)), abs_of_neg hsub_neg]
      exact pow_le_pow_left₀ (by linarith) (by linarith [hx.2]) 2
    have h2_sq : ((n : ℝ) + 1) ^ 2 ≤ (x + ((n : ℝ) + 1)) ^ 2 := by
      rw [← sq_abs (x + ((n : ℝ) + 1)), abs_of_pos hadd_pos]
      exact pow_le_pow_left₀ (by linarith) (by linarith [hx.1]) 2
    have hp1 : 0 < 1 / (x - ((n : ℝ) + 1)) ^ 2 := one_div_pos.mpr (sq_pos_of_neg hsub_neg)
    have hp2 : 0 < 1 / (x + ((n : ℝ) + 1)) ^ 2 := one_div_pos.mpr (sq_pos_of_pos hadd_pos)
    rw [Real.norm_eq_abs, abs_of_neg (by dsimp [g']; linarith)]
    have hterm1 := one_div_le_one_div_of_le (by positivity) h1_sq
    have hterm2 := one_div_le_one_div_of_le (by positivity) h2_sq
    dsimp [g', u]; linarith
  have hg0 : Summable (fun n : ℕ ↦ g n α) := by
    refine Summable.of_norm_bounded
      (g := fun n : ℕ ↦ 2 * α / (((n : ℝ) + 1) ^ 2 - α ^ 2)) ?_ ?_
    · have hbase := summable_inv_nat_add_rpow_sq zero_lt_one le_rfl
      refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
        (hbase.mul_left (2 * α / (1 - α ^ 2)))
      · have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have : α ^ 2 < ((n : ℝ) + 1) ^ 2 := by nlinarith
        positivity
      · have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hn1 : 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
        have h1 : 0 < 1 - α ^ 2 := by nlinarith
        have h2 : (1 - α ^ 2) * ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 - α ^ 2 := by nlinarith
        rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by linarith) (by positivity)]
        nlinarith
    · intro n
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hden_pos : 0 < ((n : ℝ) + 1) ^ 2 - α ^ 2 := by nlinarith
      have hid : g n α = -(2 * α / (((n : ℝ) + 1) ^ 2 - α ^ 2)) := by
        dsimp [g]; field_simp [(by linarith : α - ((n : ℝ) + 1) ≠ 0),
          (by linarith : α + ((n : ℝ) + 1) ≠ 0), hden_pos.ne']; ring
      rw [hid, norm_neg, Real.norm_of_nonneg (by positivity)]
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected (y := α) (y₀ := α) hu ht₀_open ht₀_conn
    hg_deriv hg'_bound hα_mem hg0 hα_mem
  have hcot_eq : ∀ x ∈ t₀,
      (∑' n : ℕ, g n x) = Real.pi * Real.cot (Real.pi * x) - 1 / x := by
    intro x hx
    have hx_mem : (x : ℂ) ∈ integerComplement := by
      rintro ⟨k, hk⟩
      have hre : (k : ℝ) = x := by exact_mod_cast congrArg Complex.re hk
      have hk_gt : (0 : ℤ) < k := by exact_mod_cast (by linarith [hx.1] : (0 : ℝ) < k)
      have hk_lt : k < (1 : ℤ) := by exact_mod_cast (by linarith [hx.2] : (k : ℝ) < 1)
      omega
    have hrep := congrArg Complex.re (cot_series_rep' hx_mem)
    have hcot_re : ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (x : ℂ)) - 1 / (x : ℂ)).re =
        Real.pi * Real.cot (Real.pi * x) - 1 / x := by
      rw [← Complex.ofReal_mul, Complex.cot, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_div, ← Real.cot_eq_cos_div_sin, ← Complex.ofReal_mul,
        ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.ofReal_re]
    have hx_pos : 0 < x := by linarith [hx.1]
    have hx_lt1 : x < 1 := by linarith [hx.2]
    have hg_summable : Summable (fun n : ℕ ↦ g n x) := by
      let c : ℝ := (1 - α) / 2
      have hc0 : 0 < c := by dsimp [c]; linarith
      have hc1 : c < 1 := by dsimp [c]; linarith
      have hxc : x < 1 - c := by dsimp [c]; linarith [hx.2]
      have hbase : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + c) ^ 2) := by
        simpa [Real.rpow_two] using
          (Real.summable_one_div_nat_add_rpow (s := (2 : ℝ)) (a := c)).mpr
            (by norm_num : (1 : ℝ) < 2)
      refine Summable.of_norm_bounded (g := fun n : ℕ ↦ 2 / ((n : ℝ) + c) ^ 2)
        (by simpa [div_eq_mul_inv] using hbase.mul_left 2) ?_
      intro n
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hden_pos : 0 < ((n : ℝ) + 1) ^ 2 - x ^ 2 := by nlinarith
      have hid : g n x = -(2 * x / (((n : ℝ) + 1) ^ 2 - x ^ 2)) := by
        dsimp [g]; field_simp [(by linarith : x - ((n : ℝ) + 1) ≠ 0),
          (by linarith : x + ((n : ℝ) + 1) ≠ 0), hden_pos.ne']; ring
      rw [hid, norm_neg, Real.norm_of_nonneg (by positivity),
        div_le_div_iff₀ hden_pos (by positivity)]
      nlinarith [sq_nonneg c, sq_nonneg (1 - c - x)]
    have hsum_c : Summable (fun n : ℕ ↦
        (1 / ((x : ℂ) - ((n : ℂ) + 1)) + 1 / ((x : ℂ) + ((n : ℂ) + 1)))) := by
      have hre_eq : (fun n : ℕ ↦
          (1 / ((x : ℂ) - ((n : ℂ) + 1)) + 1 / ((x : ℂ) + ((n : ℂ) + 1)))) =
          fun n : ℕ ↦ (g n x : ℂ) := by ext n; dsimp [g]; push_cast; rfl
      rw [hre_eq]
      exact Complex.summable_ofReal.mpr hg_summable
    rw [hcot_re, Complex.re_tsum hsum_c] at hrep
    symm; convert hrep using 2; ext n; dsimp [g]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_div,
      ← Complex.ofReal_div, Complex.ofReal_re, Complex.ofReal_re]
  have hcot_deriv : HasDerivAt (fun x : ℝ ↦ Real.pi * Real.cot (Real.pi * x) - 1 / x)
      (-(Real.pi ^ 2 / Real.sin (Real.pi * α) ^ 2) + 1 / α ^ 2) α := by
    have hsin_ne := sin_pi_mul_ne_zero hα0 hα1
    have hcot1 : HasDerivAt (fun y : ℝ ↦ Real.cot y)
        (-(1 / Real.sin (Real.pi * α) ^ 2)) (Real.pi * α) := by
      have hdiv := (Real.hasDerivAt_cos (Real.pi * α)).div
        (Real.hasDerivAt_sin (Real.pi * α)) hsin_ne
      rw [show Real.cot = fun y : ℝ ↦ Real.cos y / Real.sin y from
        funext Real.cot_eq_cos_div_sin]
      refine hdiv.congr_deriv ?_
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * α)
      field_simp [hsin_ne]; linarith
    have hcot2 : HasDerivAt (fun x : ℝ ↦ Real.pi * Real.cot (Real.pi * x))
        (-(Real.pi ^ 2 / Real.sin (Real.pi * α) ^ 2)) α := by
      have hmul : HasDerivAt (fun x : ℝ ↦ Real.pi * x) Real.pi α := by
        simpa using (hasDerivAt_id α).const_mul Real.pi
      exact ((hcot1.comp α hmul).const_mul Real.pi).congr_deriv (by ring)
    have hinv : HasDerivAt (fun x : ℝ ↦ 1 / x) (-(1 / α ^ 2)) α := by
      have h := (hasDerivAt_const α (1 : ℝ)).div (hasDerivAt_id α) hα0.ne'
      rw [id_eq] at h
      refine h.congr_deriv ?_
      ring
    exact (hcot2.sub hinv).congr_deriv (by ring)
  have hev_eq : (fun x : ℝ ↦ ∑' n : ℕ, g n x) =ᶠ[𝓝 α]
      (fun x : ℝ ↦ Real.pi * Real.cot (Real.pi * x) - 1 / x) := by
    filter_upwards [ht₀_open.mem_nhds hα_mem] with x hx; exact hcot_eq x hx
  have heq_deriv := (htsum_deriv.congr_of_eventuallyEq hev_eq.symm).unique hcot_deriv
  have hs1 := summable_inv_nat_add_rpow_sq hα0 hα1.le
  have hs2 := summable_inv_nat_add_rpow_sq (by linarith : 0 < 1 - α) (by linarith)
  have hs_shift : Summable (fun n : ℕ ↦ 1 / (α + ((n : ℝ) + 1)) ^ 2) := by
    rw [← summable_nat_add_iff 1] at hs1
    exact hs1.congr fun n ↦ by push_cast; ring
  have hs2' : Summable (fun n : ℕ ↦ 1 / (α - ((n : ℝ) + 1)) ^ 2) :=
    hs2.congr fun n ↦ by ring
  have htsum_split : (∑' n : ℕ, g' n α) =
      -(∑' n : ℕ, 1 / (α - ((n : ℝ) + 1)) ^ 2) - ∑' n : ℕ, 1 / (α + ((n : ℝ) + 1)) ^ 2 := by
    have h1 : (fun n : ℕ ↦ g' n α) =
        fun n : ℕ ↦ -(1 / (α - ((n : ℝ) + 1)) ^ 2) - 1 / (α + ((n : ℝ) + 1)) ^ 2 := rfl
    rw [h1, hs2'.neg.tsum_sub hs_shift, tsum_neg]
  rw [htsum_split] at heq_deriv
  have h1_shift : (∑' n : ℕ, 1 / ((n : ℝ) + α) ^ 2) =
      1 / α ^ 2 + ∑' n : ℕ, 1 / (α + ((n : ℝ) + 1)) ^ 2 := by
    rw [hs1.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one]
    exact congrArg _ (tsum_congr fun n ↦ by ring)
  have h2_eq : (∑' k : ℕ, 1 / ((k : ℝ) + 1 - α) ^ 2) =
      ∑' n : ℕ, 1 / (α - ((n : ℝ) + 1)) ^ 2 := tsum_congr fun n ↦ by ring
  linarith

private def timeZeroCircleCoeff (α : ℝ) (m : ℤ) : ℂ :=
  if 0 < m then
    Complex.I * (α : ℂ) / (2 * (Real.pi : ℂ) * (((m - 1).toNat : ℝ) + α))
  else
    -Complex.I * (α : ℂ) / (2 * (Real.pi : ℂ) * (((-m).toNat : ℝ) + 1 - α))

private lemma norm_timeZeroCircleCoeff_pos_sq {α : ℝ} (hα0 : 0 < α) (n : ℕ) :
    ‖timeZeroCircleCoeff α ((n + 1 : ℕ) : ℤ)‖ ^ 2 =
      (α ^ 2 / (4 * Real.pi ^ 2)) * (1 / ((n : ℝ) + α) ^ 2) := by
  have hm : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := Nat.cast_add_one_pos n
  have hto : (((n + 1 : ℕ) : ℤ) - 1).toNat = n := by push_cast; simp
  have hden : 0 < (n : ℝ) + α := by positivity
  simp only [timeZeroCircleCoeff, hm, ↓reduceIte, hto]
  rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hα0.le, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_of_nonneg hden.le]
  field_simp [Real.pi_ne_zero, hden.ne']
  ring

private lemma norm_timeZeroCircleCoeff_nonpos_sq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) :
    ‖timeZeroCircleCoeff α (-(k : ℤ))‖ ^ 2 =
      (α ^ 2 / (4 * Real.pi ^ 2)) * (1 / ((k : ℝ) + 1 - α) ^ 2) := by
  have hm : ¬ ((0 : ℤ) < -(k : ℤ)) := by omega
  have hto : (-(-(k : ℤ))).toNat = k := by simp
  have hden : 0 < (k : ℝ) + 1 - α := by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  simp only [timeZeroCircleCoeff, hm, ↓reduceIte, hto]
  rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hα0.le, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    ← Complex.ofReal_one, ← Complex.ofReal_add,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hden.le]
  field_simp [Real.pi_ne_zero, hden.ne']
  ring

private lemma circleMap_one_not_mem_halfLineSlit {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 2 * Real.pi) :
    ofComplex (circleMap 0 1 θ) ∉ halfLineSlit := by
  rw [ofComplex_mem_halfLineSlit_iff, mem_halfLineSlitC_iff]
  rintro ⟨hre, him⟩
  have hcircle : circleMap 0 1 θ = Complex.exp (θ * Complex.I) := by simp [circleMap]
  rw [hcircle, Complex.exp_mul_I] at hre him
  simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
    Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, zero_add] at hre him
  have hcos : Real.cos θ = 1 := by
    have hsq := Real.sin_sq_add_cos_sq θ
    rw [him] at hsq
    nlinarith
  rw [Real.cos_eq_one_iff] at hcos
  rcases hcos with ⟨k, rfl⟩
  have hk0 : (0 : ℤ) < k := by exact_mod_cast pos_of_mul_pos_left hθ0 Real.two_pi_pos.le
  have hk1 : k < (1 : ℤ) := by
    exact_mod_cast lt_of_mul_lt_mul_right
      (by linarith : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi)) Real.two_pi_pos.le
  omega

private lemma summable_norm_timeZeroCircleCoeff_sq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Summable (fun m : ℤ ↦ ‖timeZeroCircleCoeff α m‖ ^ 2) := by
  have hs1 := (summable_inv_nat_add_rpow_sq hα0 hα1.le).mul_left (α ^ 2 / (4 * Real.pi ^ 2))
  have hs2 := (summable_inv_nat_add_rpow_sq (by linarith : 0 < 1 - α) (by linarith)).mul_left
    (α ^ 2 / (4 * Real.pi ^ 2))
  have hpos : Summable (fun n : ℕ ↦ ‖timeZeroCircleCoeff α (n : ℤ)‖ ^ 2) := by
    rw [← summable_nat_add_iff 1]
    exact hs1.congr fun n ↦ (norm_timeZeroCircleCoeff_pos_sq hα0 n).symm
  have hnonpos : Summable (fun k : ℕ ↦ ‖timeZeroCircleCoeff α (-(k : ℤ))‖ ^ 2) :=
    hs2.congr fun k ↦ by
      rw [norm_timeZeroCircleCoeff_nonpos_sq hα0 hα1 k]
      congr 2
      ring
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hpos, hnonpos⟩

private lemma tsum_norm_timeZeroCircleCoeff_sq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∑' m : ℤ, ‖timeZeroCircleCoeff α m‖ ^ 2 = α ^ 2 / (4 * Real.sin (Real.pi * α) ^ 2) := by
  have hs1 := (summable_inv_nat_add_rpow_sq hα0 hα1.le).mul_left (α ^ 2 / (4 * Real.pi ^ 2))
  have hs2 := (summable_inv_nat_add_rpow_sq (by linarith : 0 < 1 - α) (by linarith)).mul_left
    (α ^ 2 / (4 * Real.pi ^ 2))
  have hpos_sum : Summable (fun n : ℕ ↦ ‖timeZeroCircleCoeff α (n : ℤ)‖ ^ 2) := by
    rw [← summable_nat_add_iff 1]
    exact hs1.congr fun n ↦ (norm_timeZeroCircleCoeff_pos_sq hα0 n).symm
  have hnonpos_sum : Summable (fun k : ℕ ↦ ‖timeZeroCircleCoeff α (-(k : ℤ))‖ ^ 2) :=
    hs2.congr fun k ↦ by
      rw [norm_timeZeroCircleCoeff_nonpos_sq hα0 hα1 k]
      congr 2
      ring
  have hneg_sum : Summable (fun n : ℕ ↦ ‖timeZeroCircleCoeff α (-((n + 1 : ℕ) : ℤ))‖ ^ 2) := by
    rw [← summable_nat_add_iff 1] at hnonpos_sum
    exact hnonpos_sum
  have hnonpos_split : (∑' k : ℕ, ‖timeZeroCircleCoeff α (-(k : ℤ))‖ ^ 2) =
      ‖timeZeroCircleCoeff α ((0 : ℕ) : ℤ)‖ ^ 2 +
        ∑' n : ℕ, ‖timeZeroCircleCoeff α (-((n : ℤ) + 1))‖ ^ 2 := by
    rw [hnonpos_sum.tsum_eq_zero_add]
    push_cast
    rfl
  rw [tsum_of_nat_of_neg_add_one hpos_sum hneg_sum, hpos_sum.tsum_eq_zero_add,
    add_right_comm, ← hnonpos_split]
  have h1 : (∑' n : ℕ, ‖timeZeroCircleCoeff α (((n + 1 : ℕ) : ℤ))‖ ^ 2) =
      (α ^ 2 / (4 * Real.pi ^ 2)) * ∑' n : ℕ, 1 / ((n : ℝ) + α) ^ 2 := by
    rw [← tsum_mul_left]; exact tsum_congr fun n ↦ norm_timeZeroCircleCoeff_pos_sq hα0 n
  have h2 : (∑' k : ℕ, ‖timeZeroCircleCoeff α (-(k : ℤ))‖ ^ 2) =
      (α ^ 2 / (4 * Real.pi ^ 2)) * ∑' k : ℕ, 1 / ((k : ℝ) + 1 - α) ^ 2 := by
    rw [← tsum_mul_left]; exact tsum_congr fun k ↦ norm_timeZeroCircleCoeff_nonpos_sq hα0 hα1 k
  rw [h1, h2, ← mul_add, add_comm, tsum_inv_add_rpow_sq hα0 hα1]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

private lemma star_exp_I_mul_ofReal (θ : ℝ) :
    star (Complex.exp (Complex.I * θ)) = Complex.exp (-Complex.I * θ) := by
  apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im]

private lemma norm_exp_neg_I_mul_ofReal (θ : ℝ) : ‖Complex.exp (-Complex.I * θ)‖ = 1 := by
  have heq : -Complex.I * (θ : ℂ) = Complex.I * ((-θ : ℝ) : ℂ) := by push_cast; ring
  rw [heq, Complex.norm_exp_I_mul_ofReal]

private lemma star_circleMap_one_not_mem_halfLineSlit {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 2 * Real.pi) :
    ofComplex (star (circleMap 0 1 θ)) ∉ halfLineSlit := by
  have h := circleMap_one_not_mem_halfLineSlit hθ0 hθ1
  rw [ofComplex_mem_halfLineSlit_iff, mem_halfLineSlitC_iff] at h ⊢
  simpa [Complex.star_def] using h

private lemma norm_star_sub_ofReal_eq (z : ℂ) (s : ℝ) :
    ‖star z - (s : ℂ)‖ = ‖ofComplex (star z) - !₂[s, 0]‖ := by
  rw [← norm_toComplex (ofComplex (star z) - !₂[s, 0])]
  congr 1
  apply Complex.ext
  · simp [toComplex_sub, toComplex_ofComplex, toComplex_apply_re]
  · simp [toComplex_sub, toComplex_ofComplex, toComplex_apply_im]

private lemma integrableOn_finset_sum' {ι E : Type*} [NormedAddCommGroup E]
    (s : Set ℝ) (I : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ I, IntegrableOn (f i) s) :
    IntegrableOn (fun x : ℝ ↦ ∑ i ∈ I, f i x) s := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a I)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set ℝ) (I : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ I, IntegrableOn (f i) s) :
    (∫ x in s, ∑ i ∈ I, f i x) = ∑ i ∈ I, ∫ x in s, f i x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a I))
      (integrableOn_finset_sum' s I f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma tendsto_fourier_inner_unitCircle {α : ℝ} (hα0 : 0 < α)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 2 * Real.pi) :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        ((1 / ((n : ℝ) + α) : ℝ) : ℂ) * Complex.exp (Complex.I * ((n + 1 : ℕ) : ℝ) * θ))
      atTop
      (𝓝 (∫ s in Ioo (0 : ℝ) 1,
        ((s ^ (α - 1) : ℝ) : ℂ) / (star (circleMap 0 1 θ) - (s : ℂ)))) := by
  let z : ℂ := circleMap 0 1 θ
  have hz_eq : z = Complex.exp (Complex.I * θ) := by simp [z, circleMap, mul_comm]
  have hstarz : star z = Complex.exp (-Complex.I * θ) := by rw [hz_eq, star_exp_I_mul_ofReal]
  have hstarz_ne : star z ≠ 0 := by rw [hstarz]; exact Complex.exp_ne_zero _
  have hinv_starz : (star z)⁻¹ = Complex.exp (Complex.I * θ) := by
    rw [hstarz, ← Complex.exp_neg]; congr 1; ring
  obtain ⟨δ, hδ, hlow⟩ := slit_dist_lower_bound (star_circleMap_one_not_mem_halfLineSlit hθ0 hθ1)
  let F : ℕ → ℝ → ℂ := fun N s ↦
    ((s ^ (α - 1) : ℝ) : ℂ) *
      ∑ n ∈ Finset.range N, (star z)⁻¹ * ((s : ℂ) / star z) ^ n
  have hsum_eq : ∀ N : ℕ,
      (∑ n ∈ Finset.range N,
        ((1 / ((n : ℝ) + α) : ℝ) : ℂ) * Complex.exp (Complex.I * ((n + 1 : ℕ) : ℝ) * θ)) =
      ∫ s in Ioo (0 : ℝ) 1, F N s := by
    intro N
    have hterm : ∀ n : ℕ,
        ((1 / ((n : ℝ) + α) : ℝ) : ℂ) * Complex.exp (Complex.I * ((n + 1 : ℕ) : ℝ) * θ) =
        ∫ s in Ioo (0 : ℝ) 1,
          ((s ^ (α - 1) : ℝ) : ℂ) * ((star z)⁻¹ * ((s : ℂ) / star z) ^ n) := by
      intro n
      have hcongr : EqOn
          (fun s : ℝ ↦ ((s ^ (α - 1) : ℝ) : ℂ) * ((star z)⁻¹ * ((s : ℂ) / star z) ^ n))
          (fun s : ℝ ↦ ((s ^ ((n : ℝ) + α - 1) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((n + 1 : ℕ) : ℝ) * θ)) (Ioo (0 : ℝ) 1) := by
        intro s hs
        dsimp only
        have hs0 : 0 < s := hs.1
        have hpow_r : s ^ ((n : ℝ) + α - 1) = s ^ (α - 1) * s ^ n := by
          rw [← Real.rpow_natCast s n, ← Real.rpow_add hs0]; congr 1; ring
        have hexp_n : Complex.exp (Complex.I * ((n + 1 : ℕ) : ℝ) * θ) =
            (Complex.exp (Complex.I * θ)) ^ (n + 1) := by
          rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
        rw [hpow_r, div_eq_mul_inv, mul_pow, ← Complex.ofReal_pow, hinv_starz, hexp_n, pow_succ']
        push_cast; ring
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_mul_const,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_ofReal, integral_rpow (Or.inl (by linarith)),
        Real.one_rpow, Real.zero_rpow (by linarith)]
      have hexp1 : (n : ℝ) + α - 1 + 1 = (n : ℝ) + α := by ring
      rw [hexp1, sub_zero]
    simp_rw [hterm]
    rw [← setIntegral_finset_sum]
    · simp_rw [F, Finset.mul_sum]
    · intro n _
      refine IntegrableOn.mono_set ?_ Ioo_subset_Ioc_self
      have hint_rpow : IntervalIntegrable (fun s : ℝ ↦ s ^ (α - 1)) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hint_rpow
      refine hint_rpow.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsp : 0 ≤ s ^ (α - 1) := Real.rpow_nonneg hs.1.le _
      rw [norm_mul, norm_mul, norm_inv, norm_pow, norm_div, hstarz,
        norm_exp_neg_I_mul_ofReal, inv_one, one_mul, Complex.norm_real s,
        Real.norm_of_nonneg hs.1.le, div_one, Complex.norm_real (s ^ (α - 1)),
        Real.norm_of_nonneg hsp]
      exact mul_le_of_le_one_right hsp (pow_le_one₀ hs.1.le hs.2)
  simp_rw [hsum_eq]
  have hdom : IntegrableOn (fun s : ℝ ↦ (2 / δ) * s ^ (α - 1)) (Ioo (0 : ℝ) 1) := by
    refine IntegrableOn.mono_set ?_ Ioo_subset_Ioc_self
    have hint_rpow : IntervalIntegrable (fun s : ℝ ↦ s ^ (α - 1)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hint_rpow
    exact hint_rpow.const_mul (2 / δ)
  refine tendsto_integral_of_dominated_convergence (fun s ↦ (2 / δ) * s ^ (α - 1))
    (fun N ↦ by fun_prop) hdom ?_ ?_
  · intro N
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsp : 0 ≤ s ^ (α - 1) := Real.rpow_nonneg hs.1.le _
    have hq_ne : (s : ℂ) / star z ≠ 1 := by
      intro h1
      have hnorm : ‖(s : ℂ)‖ = ‖star z‖ := congrArg norm ((div_eq_one_iff_eq hstarz_ne).mp h1)
      rw [Complex.norm_real, Real.norm_of_nonneg hs.1.le, hstarz,
        norm_exp_neg_I_mul_ofReal] at hnorm
      linarith [hs.2]
    have hgeom : (star z)⁻¹ * ∑ n ∈ Finset.range N, ((s : ℂ) / star z) ^ n =
        (1 - ((s : ℂ) / star z) ^ N) / (star z - (s : ℂ)) := by
      rw [geom_sum_eq hq_ne]
      have hden_ne : star z - (s : ℂ) ≠ 0 := fun h0 ↦ hq_ne
        ((div_eq_one_iff_eq hstarz_ne).mpr (sub_eq_zero.mp h0).symm)
      have hsub_ne : (s : ℂ) / star z - 1 ≠ 0 := sub_ne_zero.mpr hq_ne
      rw [inv_mul_eq_div, div_div, div_eq_div_iff (mul_ne_zero hsub_ne hstarz_ne) hden_ne]
      have hmul : star z * ((s : ℂ) / star z) = (s : ℂ) := mul_div_cancel₀ _ hstarz_ne
      calc (((s : ℂ) / star z) ^ N - 1) * (star z - (s : ℂ))
          = (((s : ℂ) / star z) ^ N - 1) * (star z - star z * ((s : ℂ) / star z)) := by rw [hmul]
        _ = (1 - ((s : ℂ) / star z) ^ N) * (star z * ((s : ℂ) / star z - 1)) := by ring
        _ = (1 - ((s : ℂ) / star z) ^ N) * (((s : ℂ) / star z - 1) * star z) := by
          rw [mul_comm (star z)]
    have hlow_s : δ ≤ ‖star z - (s : ℂ)‖ := by
      rw [norm_star_sub_ofReal_eq]; exact (hlow s hs.1.le).1
    have hstep : ‖((s ^ (α - 1) : ℝ) : ℂ) *
        ((star z)⁻¹ * ∑ n ∈ Finset.range N, ((s : ℂ) / star z) ^ n)‖ ≤ (2 / δ) * s ^ (α - 1) := by
      rw [hgeom, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hsp]
      have hnum_le : ‖1 - ((s : ℂ) / star z) ^ N‖ ≤ 2 := by
        calc ‖1 - ((s : ℂ) / star z) ^ N‖
            ≤ ‖(1 : ℂ)‖ + ‖((s : ℂ) / star z) ^ N‖ := norm_sub_le _ _
          _ = 1 + (s / 1) ^ N := by
              rw [norm_one, norm_pow, norm_div, hstarz, norm_exp_neg_I_mul_ofReal,
                Complex.norm_real, Real.norm_of_nonneg hs.1.le]
          _ ≤ 1 + 1 := by
              gcongr
              exact pow_le_one₀ (by linarith [hs.1]) (by linarith [hs.2])
          _ = 2 := by norm_num
      calc s ^ (α - 1) * (‖1 - ((s : ℂ) / star z) ^ N‖ / ‖star z - (s : ℂ)‖)
          ≤ s ^ (α - 1) * (2 / δ) :=
            mul_le_mul_of_nonneg_left (div_le_div₀ zero_le_two hnum_le hδ hlow_s) hsp
        _ = (2 / δ) * s ^ (α - 1) := by ring
    simpa only [F, Finset.mul_sum] using hstep
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hq_norm : ‖(s : ℂ) / star z‖ < 1 := by
      rw [norm_div, hstarz, norm_exp_neg_I_mul_ofReal, Complex.norm_real,
        Real.norm_of_nonneg hs.1.le, div_one]
      exact hs.2
    have hgeom_lim : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ((s : ℂ) / star z) ^ n)
        atTop (𝓝 ((1 - (s : ℂ) / star z)⁻¹)) :=
      (hasSum_geometric_of_norm_lt_one hq_norm).tendsto_sum_nat
    have hmul_lim := (hgeom_lim.const_mul (star z)⁻¹).const_mul ((s ^ (α - 1) : ℝ) : ℂ)
    have hlim_eq : ((s ^ (α - 1) : ℝ) : ℂ) * ((star z)⁻¹ * (1 - (s : ℂ) / star z)⁻¹) =
        ((s ^ (α - 1) : ℝ) : ℂ) / (star z - (s : ℂ)) := by
      have hden_ne : star z - (s : ℂ) ≠ 0 := by
        intro h0
        have hnorm : ‖star z‖ = ‖(s : ℂ)‖ := congrArg norm (sub_eq_zero.mp h0)
        rw [hstarz, norm_exp_neg_I_mul_ofReal, Complex.norm_real,
          Real.norm_of_nonneg hs.1.le] at hnorm
        linarith [hs.2]
      have h1_ne : 1 - (s : ℂ) / star z ≠ 0 := by
        intro h0; apply hden_ne
        have := sub_eq_zero.mp h0; field_simp [hstarz_ne] at this; exact sub_eq_zero.mpr this
      field_simp [hstarz_ne, hden_ne, h1_ne]
    rw [hlim_eq] at hmul_lim
    simpa [F, Finset.mul_sum] using hmul_lim

private lemma tendsto_fourier_outer_unitCircle {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 2 * Real.pi) :
    Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        (-((1 / ((k : ℝ) + 1 - α) : ℝ) : ℂ)) * Complex.exp (-Complex.I * (k : ℂ) * θ))
      atTop
      (𝓝 (∫ s in Ioi (1 : ℝ),
        ((s ^ (α - 1) : ℝ) : ℂ) / (star (circleMap 0 1 θ) - (s : ℂ)))) := by
  let z : ℂ := circleMap 0 1 θ
  have hz_eq : z = Complex.exp (Complex.I * θ) := by simp [z, circleMap, mul_comm]
  have hstarz : star z = Complex.exp (-Complex.I * θ) := by rw [hz_eq, star_exp_I_mul_ofReal]
  have hnot_slit := star_circleMap_one_not_mem_halfLineSlit hθ0 hθ1
  obtain ⟨δ, hδ, hlow⟩ := slit_dist_lower_bound hnot_slit
  let F : ℕ → ℝ → ℂ := fun N s ↦
    ((s ^ (α - 1) : ℝ) : ℂ) *
      ∑ k ∈ Finset.range N, (-(s : ℂ)⁻¹) * (star z / (s : ℂ)) ^ k
  have hsum_eq : ∀ N : ℕ,
      (∑ k ∈ Finset.range N,
        (-((1 / ((k : ℝ) + 1 - α) : ℝ) : ℂ)) * Complex.exp (-Complex.I * (k : ℂ) * θ)) =
      ∫ s in Ioi (1 : ℝ), F N s := by
    intro N
    have hterm : ∀ k : ℕ,
        (-((1 / ((k : ℝ) + 1 - α) : ℝ) : ℂ)) * Complex.exp (-Complex.I * (k : ℂ) * θ) =
        ∫ s in Ioi (1 : ℝ),
          ((s ^ (α - 1) : ℝ) : ℂ) * ((-(s : ℂ)⁻¹) * (star z / (s : ℂ)) ^ k) := by
      intro k
      have hk_lt : α - 2 - (k : ℝ) < -1 := by
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
      have hcongr : EqOn
          (fun s : ℝ ↦ ((s ^ (α - 1) : ℝ) : ℂ) * ((-(s : ℂ)⁻¹) * (star z / (s : ℂ)) ^ k))
          (fun s : ℝ ↦ (-((s ^ (α - 2 - (k : ℝ)) : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (k : ℂ) * θ)) (Ioi (1 : ℝ)) := by
        intro s hs
        dsimp only
        have hs0 : 0 < s := lt_trans zero_lt_one hs
        have hpow_r : s ^ (α - 2 - (k : ℝ)) = s ^ (α - 1) * s⁻¹ * (s⁻¹) ^ k := by
          rw [← Real.rpow_neg_one s, ← Real.rpow_natCast (s ^ (-1 : ℝ)) k,
            ← Real.rpow_mul hs0.le, ← Real.rpow_add hs0, ← Real.rpow_add hs0]
          congr 1; ring
        have hexp_k : Complex.exp (-Complex.I * (k : ℂ) * θ) = (star z) ^ k := by
          rw [hstarz, ← Complex.exp_nat_mul]; congr 1; ring
        rw [hpow_r, div_eq_mul_inv, mul_pow, ← Complex.ofReal_inv, ← Complex.ofReal_pow, hexp_k]
        push_cast; ring
      have hofReal :
          (∫ s in Ioi (1 : ℝ), ((s ^ (α - 2 - (k : ℝ)) : ℝ) : ℂ)) =
            Complex.ofReal (∫ s in Ioi (1 : ℝ), s ^ (α - 2 - (k : ℝ))) :=
        Complex.ofRealCLM.integral_comp_comm (φ := fun s : ℝ ↦ s ^ (α - 2 - (k : ℝ)))
          (integrableOn_Ioi_rpow_of_lt hk_lt zero_lt_one)
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_mul_const,
        integral_neg, hofReal,
        integral_Ioi_rpow_of_lt hk_lt zero_lt_one, Real.one_rpow]
      have hexp1 : α - 2 - (k : ℝ) + 1 = -((k : ℝ) + 1 - α) := by ring
      rw [hexp1]; push_cast
      field_simp [(by have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith :
        (k : ℝ) + 1 - α ≠ 0)]
    simp_rw [hterm]
    rw [← setIntegral_finset_sum]
    · simp_rw [F, Finset.mul_sum]
    · intro k _
      have hint_rpow := integrableOn_Ioi_rpow_of_lt (by linarith : α - 2 < -1) zero_lt_one
      refine hint_rpow.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := lt_trans zero_lt_one hs
      have hsp : 0 ≤ s ^ (α - 1) := Real.rpow_nonneg hs0.le _
      have hpow_r : s ^ (α - 2) = s ^ (α - 1) * s⁻¹ := by
        rw [← Real.rpow_neg_one s, ← Real.rpow_add hs0]; congr 1; ring
      rw [norm_mul, norm_mul, norm_neg, norm_inv, norm_pow, norm_div, hstarz,
        norm_exp_neg_I_mul_ofReal, Complex.norm_real s, Real.norm_of_nonneg hs0.le,
        Complex.norm_real (s ^ (α - 1)), Real.norm_of_nonneg hsp, hpow_r]
      calc s ^ (α - 1) * (s⁻¹ * (1 / s) ^ k)
          ≤ s ^ (α - 1) * (s⁻¹ * 1) := by
            gcongr; exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ hs.le hs0.le)
        _ = s ^ (α - 1) * s⁻¹ := by ring
  simp_rw [hsum_eq]
  let bound : ℝ → ℝ := fun s ↦ 2 * (s ^ (α - 1) / ‖star z - (s : ℂ)‖)
  have hdom : IntegrableOn bound (Ioi (1 : ℝ)) := by
    refine IntegrableOn.mono_set ?_ (Ioi_subset_Ioi zero_le_one)
    have hker := integrableOn_timeZero_kernel hα0 hα1 hnot_slit
    refine IntegrableOn.congr_fun (hker.norm.const_mul 2) (fun s hs ↦ ?_) measurableSet_Ioi
    dsimp only [bound, z]
    have hsp : 0 ≤ s ^ (α - 1) := Real.rpow_nonneg hs.out.le _
    have hnp : 0 < ‖ofComplex (star (circleMap 0 1 θ)) - !₂[s, 0]‖ :=
      lt_of_lt_of_le hδ (hlow s hs.out.le).1
    rw [norm_star_sub_ofReal_eq, norm_smul,
      Real.norm_of_nonneg (div_nonneg hsp (sq_nonneg _)), norm_perp, sq,
      div_mul_eq_div_div, div_mul_cancel₀ _ hnp.ne']
  refine tendsto_integral_of_dominated_convergence bound
    (fun N ↦ by fun_prop) hdom ?_ ?_
  · intro N
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := lt_trans zero_lt_one hs
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
    have hsp : 0 ≤ s ^ (α - 1) := Real.rpow_nonneg hs0.le _
    have hq_ne : star z / (s : ℂ) ≠ 1 := by
      intro h1
      have hnorm : ‖star z‖ = ‖(s : ℂ)‖ := congrArg norm ((div_eq_one_iff_eq hs_ne).mp h1)
      rw [hstarz, norm_exp_neg_I_mul_ofReal, Complex.norm_real,
        Real.norm_of_nonneg hs0.le] at hnorm
      linarith [hs.out]
    have hgeom : (-(s : ℂ)⁻¹) * ∑ k ∈ Finset.range N, (star z / (s : ℂ)) ^ k =
        (1 - (star z / (s : ℂ)) ^ N) / (star z - (s : ℂ)) := by
      rw [geom_sum_eq hq_ne]
      have hden_ne : star z - (s : ℂ) ≠ 0 := fun h0 ↦ hq_ne
        ((div_eq_one_iff_eq hs_ne).mpr (sub_eq_zero.mp h0))
      field_simp [hs_ne, hden_ne]; ring
    have hlow_s : δ ≤ ‖star z - (s : ℂ)‖ := by
      rw [norm_star_sub_ofReal_eq]; exact (hlow s hs0.le).1
    have hden_pos : 0 < ‖star z - (s : ℂ)‖ := lt_of_lt_of_le hδ hlow_s
    have hstep : ‖((s ^ (α - 1) : ℝ) : ℂ) *
        ((-(s : ℂ)⁻¹) * ∑ k ∈ Finset.range N, (star z / (s : ℂ)) ^ k)‖ ≤
        2 * (s ^ (α - 1) / ‖star z - (s : ℂ)‖) := by
      rw [hgeom, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hsp]
      have hnum_le : ‖1 - (star z / (s : ℂ)) ^ N‖ ≤ 2 := by
        calc ‖1 - (star z / (s : ℂ)) ^ N‖
            ≤ ‖(1 : ℂ)‖ + ‖(star z / (s : ℂ)) ^ N‖ := norm_sub_le _ _
          _ = 1 + (1 / s) ^ N := by
              rw [norm_one, norm_pow, norm_div, hstarz, norm_exp_neg_I_mul_ofReal,
                Complex.norm_real, Real.norm_of_nonneg hs0.le]
          _ ≤ 1 + 1 := by
              gcongr; exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ hs.le hs0.le)
          _ = 2 := by norm_num
      calc s ^ (α - 1) * (‖1 - (star z / (s : ℂ)) ^ N‖ / ‖star z - (s : ℂ)‖)
          ≤ s ^ (α - 1) * (2 / ‖star z - (s : ℂ)‖) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum_le hden_pos.le) hsp
        _ = 2 * (s ^ (α - 1) / ‖star z - (s : ℂ)‖) := by ring
    simpa only [F, bound, Finset.mul_sum] using hstep
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := lt_trans zero_lt_one hs
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
    have hq_norm : ‖star z / (s : ℂ)‖ < 1 := by
      rw [norm_div, hstarz, norm_exp_neg_I_mul_ofReal, Complex.norm_real,
        Real.norm_of_nonneg hs0.le, one_div]
      exact inv_lt_one_of_one_lt₀ hs
    have hgeom_lim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (star z / (s : ℂ)) ^ k)
        atTop (𝓝 ((1 - star z / (s : ℂ))⁻¹)) :=
      (hasSum_geometric_of_norm_lt_one hq_norm).tendsto_sum_nat
    have hmul_lim := (hgeom_lim.const_mul (-(s : ℂ)⁻¹)).const_mul ((s ^ (α - 1) : ℝ) : ℂ)
    have hlim_eq : ((s ^ (α - 1) : ℝ) : ℂ) * ((-(s : ℂ)⁻¹) * (1 - star z / (s : ℂ))⁻¹) =
        ((s ^ (α - 1) : ℝ) : ℂ) / (star z - (s : ℂ)) := by
      rw [one_sub_div hs_ne, inv_div, div_eq_mul_inv]
      congr 1
      have hneg : (s : ℂ) - star z = -(star z - (s : ℂ)) := by ring
      rw [hneg, inv_neg, mul_neg, neg_mul_neg, inv_mul_cancel_left₀ hs_ne]
    rw [hlim_eq] at hmul_lim
    simpa [F, Finset.mul_sum] using hmul_lim

private def toComplexCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := toComplex, map_add' := fun x y ↦ toComplex_add x y
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, Complex.real_smul]
        apply Complex.ext <;> simp [toComplex_apply_re, toComplex_apply_im] }
    1 (fun x ↦ by simp)

private lemma toComplex_timeZeroVelocity_eq_slitIntegral {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ halfLineSlit) :
    toComplex (timeZeroVelocity α x) =
      (Complex.I * (α : ℂ) / (2 * (Real.pi : ℂ))) *
        ∫ s in Ioi (0 : ℝ), ((s ^ (α - 1) : ℝ) : ℂ) / (star (toComplex x) - (s : ℂ)) := by
  rw [timeZeroVelocity_eq_integral hα0 hα1 hx]
  have hclm := toComplexCLM.integral_comp_comm (integrableOn_timeZero_kernel hα0 hα1 hx)
  change toComplexCLM ((α / (2 * Real.pi)) • _) = _
  rw [map_smul, Complex.real_smul, ← hclm]
  simp only [toComplexCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  have hy_slit : !₂[s, 0] = ofComplex (s : ℂ) := by
    ext i; fin_cases i <;> simp [ofComplex_apply_zero, ofComplex_apply_one]
  have hstar_s : star (s : ℂ) = (s : ℂ) := by apply Complex.ext <;> simp
  have hker := toComplex_biotSavart_kernel (x := x) (y := !₂[s, 0])
  rw [hy_slit, toComplex_ofComplex, hstar_s] at hker
  let v₀ : EuclideanSpace ℝ (Fin 2) :=
    (1 / (2 * Real.pi)) • ((1 / ‖x - !₂[s, 0]‖ ^ 2) • perp (x - !₂[s, 0]))
  have hsmul1 :
      (s ^ (α - 1) / ‖x - !₂[s, 0]‖ ^ 2) • perp (x - !₂[s, 0]) =
      ((2 * Real.pi) * s ^ (α - 1)) • v₀ := by
    dsimp only [v₀]; rw [smul_smul, smul_smul]; congr 1; field_simp [Real.pi_ne_zero]
  have htoC : toComplex (((2 * Real.pi) * s ^ (α - 1)) • v₀) =
      (((2 * Real.pi) * s ^ (α - 1) : ℝ) : ℂ) * toComplex v₀ := by
    apply Complex.ext <;> simp [toComplex_apply_re, toComplex_apply_im]
  rw [hsmul1, htoC]; dsimp only [v₀]; rw [hy_slit, hker]; push_cast
  have h2pi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  field_simp [h2pi]

private lemma tendsto_timeZeroCircle_partialSum {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 2 * Real.pi) :
    have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        timeZeroCircleCoeff α m * fourier (T := 2 * Real.pi) m (θ : AddCircle (2 * Real.pi)))
      atTop
      (𝓝 (toComplex (timeZeroVelocity α (ofComplex (circleMap 0 1 θ))))) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hfourier_eq : ∀ (m : ℤ),
      fourier (T := 2 * Real.pi) m (θ : AddCircle (2 * Real.pi)) =
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
    intro m; rw [fourier_coe_apply]; congr 1
    have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
    push_cast
    field_simp [h2pi]
  have hsplit : ∀ N : ℕ,
      (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        timeZeroCircleCoeff α m * fourier (T := 2 * Real.pi) m (θ : AddCircle (2 * Real.pi))) =
      (Complex.I * (α : ℂ) / (2 * (Real.pi : ℂ))) *
        ((∑ n ∈ Finset.range N,
          ((1 / ((n : ℝ) + α) : ℝ) : ℂ) * Complex.exp (Complex.I * ((n + 1 : ℕ) : ℝ) * θ)) +
         (∑ k ∈ Finset.range (N + 1),
          (-((1 / ((k : ℝ) + 1 - α) : ℝ) : ℂ)) * Complex.exp (-Complex.I * (k : ℂ) * θ))) := by
    intro N
    have hsplit_icc : Finset.Icc (-(N : ℤ)) (N : ℤ) =
        Finset.Icc (-(N : ℤ)) 0 ∪ Finset.Icc 1 (N : ℤ) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (-(N : ℤ)) 0) (Finset.Icc 1 (N : ℤ)) := by
      rw [Finset.disjoint_left]; intro m hm1 hm2; simp only [Finset.mem_Icc] at hm1 hm2; omega
    rw [hsplit_icc, Finset.sum_union hdisj, add_comm]
    have hpos_sum :
        (∑ m ∈ Finset.Icc 1 (N : ℤ),
          timeZeroCircleCoeff α m * fourier (T := 2 * Real.pi) m (θ : AddCircle (2 * Real.pi))) =
        (Complex.I * (α : ℂ) / (2 * (Real.pi : ℂ))) *
          ∑ n ∈ Finset.range N,
            ((1 / ((n : ℝ) + α) : ℝ) : ℂ) * Complex.exp (Complex.I * ((n + 1 : ℕ) : ℝ) * θ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun (m : ℤ) _ ↦ (m - 1).toNat) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega
      · intro m₁ hm₁ m₂ hm₂ h; simp only [Finset.mem_Icc] at hm₁ hm₂; omega
      · intro n hn; simp only [Finset.mem_range] at hn
        refine ⟨((n + 1 : ℕ) : ℤ), ?_, by push_cast; simp⟩
        simp only [Finset.mem_Icc]; omega
      · intro m hm; simp only [Finset.mem_Icc] at hm
        have hm0 : (0 : ℤ) < m := by omega
        have hm_cast : (m : ℂ) = (((m - 1).toNat : ℂ) + 1) := by
          exact_mod_cast (by omega : m = (((m - 1).toNat : ℤ) + 1))
        simp only [timeZeroCircleCoeff, hm0, ↓reduceIte, hfourier_eq, hm_cast]
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    have hneg_sum :
        (∑ m ∈ Finset.Icc (-(N : ℤ)) 0,
          timeZeroCircleCoeff α m * fourier (T := 2 * Real.pi) m (θ : AddCircle (2 * Real.pi))) =
        (Complex.I * (α : ℂ) / (2 * (Real.pi : ℂ))) *
          ∑ k ∈ Finset.range (N + 1),
            (-((1 / ((k : ℝ) + 1 - α) : ℝ) : ℂ)) * Complex.exp (-Complex.I * (k : ℂ) * θ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun (m : ℤ) _ ↦ (-m).toNat) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega
      · intro m₁ hm₁ m₂ hm₂ h; simp only [Finset.mem_Icc] at hm₁ hm₂; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        refine ⟨-(k : ℤ), ?_, by simp⟩; simp only [Finset.mem_Icc]; omega
      · intro m hm; simp only [Finset.mem_Icc] at hm
        have hm0 : ¬ ((0 : ℤ) < m) := by omega
        have hm_cast : (m : ℂ) = -((-m).toNat : ℂ) := by
          exact_mod_cast (by omega : m = -((-m).toNat : ℤ))
        simp only [timeZeroCircleCoeff, hm0, ↓reduceIte, hfourier_eq, hm_cast]
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    rw [hpos_sum, hneg_sum, ← mul_add]
  simp_rw [hsplit]
  have h1 := tendsto_fourier_inner_unitCircle hα0 hθ0 hθ1
  have h2 := (tendsto_fourier_outer_unitCircle hα0 hα1 hθ0 hθ1).comp (tendsto_add_atTop_nat 1)
  have hlim := (h1.add h2).const_mul (Complex.I * (α : ℂ) / (2 * (Real.pi : ℂ)))
  have hnot_slit := circleMap_one_not_mem_halfLineSlit hθ0 hθ1
  rw [toComplex_timeZeroVelocity_eq_slitIntegral hα0 hα1 hnot_slit, toComplex_ofComplex]
  have hsplit_int :
      (∫ s in Ioi (0 : ℝ), ((s ^ (α - 1) : ℝ) : ℂ) / (star (circleMap 0 1 θ) - (s : ℂ))) =
      (∫ s in Ioo (0 : ℝ) 1, ((s ^ (α - 1) : ℝ) : ℂ) / (star (circleMap 0 1 θ) - (s : ℂ))) +
        ∫ s in Ioi (1 : ℝ), ((s ^ (α - 1) : ℝ) : ℂ) / (star (circleMap 0 1 θ) - (s : ℂ)) := by
    have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) :=
      (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have hnot_slit_star := star_circleMap_one_not_mem_halfLineSlit hθ0 hθ1
    obtain ⟨δ, hδ, hlow⟩ := slit_dist_lower_bound hnot_slit_star
    have hint_all : IntegrableOn
        (fun s : ℝ ↦ ((s ^ (α - 1) : ℝ) : ℂ) / (star (circleMap 0 1 θ) - (s : ℂ)))
        (Ioi (0 : ℝ)) := by
      have hker := integrableOn_timeZero_kernel hα0 hα1 hnot_slit_star
      have hmeas : AEStronglyMeasurable
          (fun s : ℝ ↦ ((s ^ (α - 1) : ℝ) : ℂ) / (star (circleMap 0 1 θ) - (s : ℂ)))
          (volume.restrict (Ioi (0 : ℝ))) := by
        have hc : ContinuousOn
            (fun s : ℝ ↦ ((s ^ (α - 1) : ℝ) : ℂ) / (star (circleMap 0 1 θ) - (s : ℂ)))
            (Ioi (0 : ℝ)) := by
          refine ContinuousOn.div ?_ ?_ ?_
          · exact Complex.continuous_ofReal.comp_continuousOn
              (ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl hs.ne')
          · exact (continuous_const.sub Complex.continuous_ofReal).continuousOn
          · intro s hs; rw [← norm_pos_iff, norm_star_sub_ofReal_eq]
            exact lt_of_lt_of_le hδ (hlow s hs.le).1
        exact hc.aestronglyMeasurable measurableSet_Ioi
      refine hker.norm.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hsp : 0 ≤ s ^ (α - 1) := Real.rpow_nonneg hs.out.le _
      have hnp : 0 < ‖ofComplex (star (circleMap 0 1 θ)) - !₂[s, 0]‖ :=
        lt_of_lt_of_le hδ (hlow s hs.out.le).1
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hsp, norm_star_sub_ofReal_eq,
        norm_smul, Real.norm_of_nonneg (div_nonneg hsp (sq_nonneg _)), norm_perp, sq,
        div_mul_eq_div_div, div_mul_cancel₀ _ hnp.ne']
    rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_all.mono_set Ioc_subset_Ioi_self) (hint_all.mono_set (Ioi_subset_Ioi zero_le_one)),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hsplit_int]
  simpa [Function.comp] using hlim

private lemma exists_timeZero_haarAddCircle_l2 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    ∃ F : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) _),
      (∀ᵐ θ : ℝ ∂(volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))),
        ‖timeZeroVelocity α (ofComplex (circleMap 0 1 θ))‖ ^ 2 =
          ‖(F : AddCircle (2 * Real.pi) → ℂ) (θ : AddCircle (2 * Real.pi))‖ ^ 2) ∧
      (∫ u : AddCircle (2 * Real.pi),
        ‖(F : AddCircle (2 * Real.pi) → ℂ) u‖ ^ 2 ∂(@AddCircle.haarAddCircle (2 * Real.pi) _)) =
        α ^ 2 / (4 * Real.sin (Real.pi * α) ^ 2) := by
  let T : ℝ := 2 * Real.pi
  have : Fact (0 < T) := ⟨Real.two_pi_pos⟩
  have hmem_lp : Memℓp (timeZeroCircleCoeff α) 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simpa [Real.rpow_two] using summable_norm_timeZeroCircleCoeff_sq hα0 hα1
  let c_lp : lp (fun _ : ℤ ↦ ℂ) 2 := ⟨timeZeroCircleCoeff α, hmem_lp⟩
  let F : Lp ℂ 2 (@AddCircle.haarAddCircle T _) := fourierBasis.repr.symm c_lp
  have hrepr : fourierBasis.repr F = c_lp := fourierBasis.repr.apply_symm_apply c_lp
  have hhasSum : HasSum
      (fun m : ℤ ↦ timeZeroCircleCoeff α m • fourierBasis (T := T) m) F := by
    simpa [hrepr, c_lp] using fourierBasis.hasSum_repr F
  let S : ℕ → Lp ℂ 2 (@AddCircle.haarAddCircle T _) := fun N ↦
    ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      timeZeroCircleCoeff α m • fourierBasis (T := T) m
  have hS_tendsto : Tendsto S atTop (𝓝 F) := by
    have hnat : Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro s
      rw [Filter.eventually_atTop]
      by_cases hs : s.Nonempty
      · refine ⟨s.sup' hs (fun m : ℤ ↦ m.natAbs), fun N hN m hm ↦ ?_⟩
        have habs := Finset.le_sup' (fun k : ℤ ↦ k.natAbs) hm
        simp only [Finset.mem_Icc] at hm ⊢; omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
        exact ⟨0, fun _ _ _ hm ↦ absurd hm (Finset.notMem_empty _)⟩
    exact hhasSum.comp hnat
  obtain ⟨ns, hns_mono, hae_sub⟩ :=
    (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hS_tendsto).exists_seq_tendsto_ae
  have hae_S : ∀ N : ℕ,
      (S N : AddCircle T → ℂ) =ᵐ[@AddCircle.haarAddCircle T _]
        fun u : AddCircle T ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          timeZeroCircleCoeff α m * fourier (T := T) m u := by
    intro N
    have hfin : ∀ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ((timeZeroCircleCoeff α m • fourierBasis (T := T) m :
          Lp ℂ 2 (@AddCircle.haarAddCircle T _)) : AddCircle T → ℂ)
          =ᵐ[@AddCircle.haarAddCircle T _]
        fun u : AddCircle T ↦ timeZeroCircleCoeff α m * fourier (T := T) m u := by
      intro m _
      have hb : (fourierBasis (T := T) m : AddCircle T → ℂ) =ᵐ[@AddCircle.haarAddCircle T _]
          fourier (T := T) m := by rw [coe_fourierBasis]; exact coeFn_fourierLp 2 m
      filter_upwards [Lp.coeFn_smul (timeZeroCircleCoeff α m) (fourierBasis (T := T) m),
        hb] with u hu1 hu2
      rw [hu1, Pi.smul_apply, hu2, smul_eq_mul]
    have hsum_ae := (MeasureTheory.ae_ball_iff (Finset.countable_toSet _)).mpr hfin
    have hgen : ∀ (s : Finset ℤ),
        ((∑ m ∈ s, timeZeroCircleCoeff α m • fourierBasis (T := T) m :
          Lp ℂ 2 (@AddCircle.haarAddCircle T _)) : AddCircle T → ℂ)
          =ᵐ[@AddCircle.haarAddCircle T _]
        ∑ m ∈ s, ((timeZeroCircleCoeff α m • fourierBasis (T := T) m :
          Lp ℂ 2 (@AddCircle.haarAddCircle T _)) : AddCircle T → ℂ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using Lp.coeFn_zero ℂ 2 (@AddCircle.haarAddCircle T _)
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (timeZeroCircleCoeff α a • fourierBasis (T := T) a)
          (∑ m ∈ s, timeZeroCircleCoeff α m • fourierBasis (T := T) m), ih] with u hu1 hu2
        rw [hu1, Pi.add_apply, Pi.add_apply, hu2, Finset.sum_apply]
    filter_upwards [hgen (Finset.Icc (-(N : ℤ)) (N : ℤ)), hsum_ae] with u hu1 hu2
    rw [hu1, Finset.sum_apply]; exact Finset.sum_congr rfl fun m hm ↦ hu2 m hm
  have hae_F_circle : ∀ᵐ u ∂(@AddCircle.haarAddCircle T _),
      Tendsto (fun i : ℕ ↦ ∑ m ∈ Finset.Icc (-((ns i : ℕ) : ℤ)) ((ns i : ℕ) : ℤ),
        timeZeroCircleCoeff α m * fourier (T := T) m u)
        atTop (𝓝 ((F : AddCircle T → ℂ) u)) := by
    filter_upwards [hae_sub, ae_all_iff.mpr hae_S] with u hu1 hu2
    simpa [hu2] using hu1
  have hae_F_vol : ∀ᵐ u ∂(volume : Measure (AddCircle T)),
      Tendsto (fun i : ℕ ↦ ∑ m ∈ Finset.Icc (-((ns i : ℕ) : ℤ)) ((ns i : ℕ) : ℤ),
        timeZeroCircleCoeff α m * fourier (T := T) m u)
        atTop (𝓝 ((F : AddCircle T → ℂ) u)) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact Measure.ae_smul_measure hae_F_circle _
  have hae_F_ioc : ∀ᵐ θ : ℝ ∂(volume.restrict (Ioc (0 : ℝ) T)),
      Tendsto (fun i : ℕ ↦ ∑ m ∈ Finset.Icc (-((ns i : ℕ) : ℤ)) ((ns i : ℕ) : ℤ),
        timeZeroCircleCoeff α m * fourier (T := T) m (θ : AddCircle T))
        atTop (𝓝 ((F : AddCircle T → ℂ) (θ : AddCircle T))) := by
    let bad : Set (AddCircle T) :=
      {u | ¬ Tendsto (fun i : ℕ ↦ ∑ m ∈ Finset.Icc (-((ns i : ℕ) : ℤ)) ((ns i : ℕ) : ℤ),
        timeZeroCircleCoeff α m * fourier (T := T) m u)
        atTop (𝓝 ((F : AddCircle T → ℂ) u))}
    have hbad_meas : MeasurableSet bad := by
      have hm : Measurable (fun u : AddCircle T ↦ (F : AddCircle T → ℂ) u) :=
        (Lp.stronglyMeasurable F).measurable
      have hm2 : ∀ i : ℕ, Measurable (fun u : AddCircle T ↦
          ∑ m ∈ Finset.Icc (-((ns i : ℕ) : ℤ)) ((ns i : ℕ) : ℤ),
            timeZeroCircleCoeff α m * fourier (T := T) m u) := fun i ↦ by fun_prop
      have heq_set : bad =
          (⋂ k : ℕ, ⋃ N : ℕ, ⋂ i ≥ N,
            {u : AddCircle T |
              dist (∑ m ∈ Finset.Icc (-((ns i : ℕ) : ℤ)) ((ns i : ℕ) : ℤ),
                timeZeroCircleCoeff α m * fourier (T := T) m u) ((F : AddCircle T → ℂ) u) <
                1 / ((k : ℝ) + 1)})ᶜ := by
        ext u
        simp only [bad, mem_compl_iff, mem_ofPred_eq, mem_iInter, mem_iUnion, not_iff_not,
          Metric.tendsto_atTop]
        refine ⟨fun h k ↦ ?_, fun h ε hε ↦ ?_⟩
        · obtain ⟨N, hN⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
          exact ⟨N, fun i hi ↦ hN i hi⟩
        · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
          obtain ⟨N, hN⟩ := h k
          exact ⟨N, fun i hi ↦ lt_trans (hN i hi) hk⟩
      rw [heq_set]
      refine MeasurableSet.compl (MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
        MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ ?_)
      exact measurableSet_lt ((hm2 i).dist hm) measurable_const
    have hbad_vol : volume bad = 0 := ae_iff.mp hae_F_vol
    have hpre := AddCircle.lintegral_preimage T 0 (bad.indicator (1 : AddCircle T → ℝ≥0∞))
    have h0T : (0 : ℝ) + T = T := zero_add T
    rw [h0T, lintegral_indicator_one hbad_meas, hbad_vol] at hpre
    rw [ae_iff]
    have hpre_set : ((fun θ : ℝ ↦ (θ : AddCircle T)) ⁻¹' bad) =
        {θ : ℝ | ¬ Tendsto (fun i : ℕ ↦ ∑ m ∈ Finset.Icc (-((ns i : ℕ) : ℤ)) ((ns i : ℕ) : ℤ),
          timeZeroCircleCoeff α m * fourier (T := T) m (θ : AddCircle T))
          atTop (𝓝 ((F : AddCircle T → ℂ) (θ : AddCircle T)))} := rfl
    rw [← hpre_set]
    have hlint : ∫⁻ θ in Ioc (0 : ℝ) T, bad.indicator (1 : AddCircle T → ℝ≥0∞) (θ : AddCircle T) =
        (volume.restrict (Ioc (0 : ℝ) T)) ((fun θ : ℝ ↦ (θ : AddCircle T)) ⁻¹' bad) := by
      have hcomp : (fun θ : ℝ ↦ bad.indicator (1 : AddCircle T → ℝ≥0∞) (θ : AddCircle T)) =
          ((fun θ : ℝ ↦ (θ : AddCircle T)) ⁻¹' bad).indicator 1 := by
        ext θ; rfl
      rw [hcomp, lintegral_indicator_one (AddCircle.measurable_mk' hbad_meas)]
    rw [← hlint, hpre]
  refine ⟨F, ?_, ?_⟩
  · rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hae_F_ioc,
      ae_ne_real (2 * Real.pi)] with θ hlim1 hne hθ
    have hlim2 := (tendsto_timeZeroCircle_partialSum hα0 hα1 hθ.1 (lt_of_le_of_ne hθ.2 hne)).comp
      (StrictMono.tendsto_atTop hns_mono)
    rw [tendsto_nhds_unique (hlim1 hθ) hlim2, norm_toComplex]
  · have h := tsum_sq_fourierCoeff F
    simp_rw [← fourierBasis_repr, hrepr] at h
    rw [← h, tsum_norm_timeZeroCircleCoeff_sq hα0 hα1]

private lemma unitCircle_l2_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖timeZeroVelocity α (ofComplex (circleMap 0 1 θ))‖ ^ 2 =
        Real.pi * α ^ 2 / (2 * Real.sin (Real.pi * α) ^ 2) := by
  let T : ℝ := 2 * Real.pi
  have : Fact (0 < T) := ⟨Real.two_pi_pos⟩
  obtain ⟨F, hae_eq, hparseval⟩ := exists_timeZero_haarAddCircle_l2 hα0 hα1
  have hint_congr :
      (∫ θ in (0 : ℝ)..T, ‖timeZeroVelocity α (ofComplex (circleMap 0 1 θ))‖ ^ 2) =
      ∫ θ in (0 : ℝ)..T, ‖(F : AddCircle T → ℂ) (θ : AddCircle T)‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp hae_eq)
  have hpre_int : (∫ θ in (0 : ℝ)..T, ‖(F : AddCircle T → ℂ) (θ : AddCircle T)‖ ^ 2) =
      ∫ u : AddCircle T, ‖(F : AddCircle T → ℂ) u‖ ^ 2 := by
    simpa using AddCircle.intervalIntegral_preimage T 0
      (fun u : AddCircle T ↦ ‖(F : AddCircle T → ℂ) u‖ ^ 2)
  have hhaar := AddCircle.integral_haarAddCircle (T := T)
    (f := fun u : AddCircle T ↦ ‖(F : AddCircle T → ℂ) u‖ ^ 2)
  rw [smul_eq_mul] at hhaar
  have hint_F : (∫ θ in (0 : ℝ)..T, ‖(F : AddCircle T → ℂ) (θ : AddCircle T)‖ ^ 2) =
      T * ∫ u : AddCircle T, ‖(F : AddCircle T → ℂ) u‖ ^ 2 ∂(@AddCircle.haarAddCircle T _) := by
    rw [hpre_int, hhaar, mul_inv_cancel_left₀ Real.two_pi_pos.ne']
  rw [hint_congr, hint_F, hparseval]; dsimp [T]
  have hsin_ne := sin_pi_mul_ne_zero hα0 hα1
  field_simp [hsin_ne]; ring

/-! ### Exact spherical $L^2$ norm (`\eqref{decays}`), disk kinetic energy, and decay -/

private lemma scale_circleMap_zero (r θ : ℝ) :
    ofComplex (circleMap 0 r θ) = r • ofComplex (circleMap 0 1 θ) := by
  ext i; fin_cases i <;> simp [circleMap, ofComplex_apply_zero, ofComplex_apply_one]

private lemma rpow_mul_rpow_sub_one_sq {ρ : ℝ} (hρ0 : 0 < ρ) (α : ℝ) :
    ρ * (ρ ^ (α - 1)) ^ 2 = ρ ^ (2 * α - 1) := by
  calc ρ * (ρ ^ (α - 1)) ^ 2
      = ρ ^ (1 : ℝ) * ρ ^ (2 * (α - 1)) := by
          rw [Real.rpow_one, ← Real.rpow_natCast (ρ ^ (α - 1)) 2, ← Real.rpow_mul hρ0.le]; ring_nf
    _ = ρ ^ (1 + 2 * (α - 1)) := (Real.rpow_add hρ0 _ _).symm
    _ = ρ ^ (2 * α - 1) := by ring_nf

/-- Exact spherical $L^2$ norm:
$\int_0^{2\pi} r \|v_\alpha(r e^{i\theta})\|^2\, d\theta =
\frac{\pi \alpha^2}{2 \sin^2(\pi\alpha)} r^{2\alpha - 1}$ for $0 < \alpha < 1$ and $r > 0$. -/
theorem timeZeroVelocity_circle_l2_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {r : ℝ} (hr : 0 < r) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      r * ‖timeZeroVelocity α (ofComplex (circleMap 0 r θ))‖ ^ 2 =
        (Real.pi * α ^ 2 / (2 * Real.sin (Real.pi * α) ^ 2)) * r ^ (2 * α - 1) := by
  have hcongr :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        r * ‖timeZeroVelocity α (ofComplex (circleMap 0 r θ))‖ ^ 2) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        r ^ (2 * α - 1) * ‖timeZeroVelocity α (ofComplex (circleMap 0 1 θ))‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [ae_ne_real (2 * Real.pi)] with θ hneθ hθ
    rw [scale_circleMap_zero,
      timeZeroVelocity_smul_pos hα0 hα1 hr
        (circleMap_one_not_mem_halfLineSlit hθ.1 (lt_of_le_of_ne hθ.2 hneθ)),
      norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _), mul_pow, ← mul_assoc,
      rpow_mul_rpow_sub_one_sq hr]
  rw [hcongr, intervalIntegral.integral_const_mul, unitCircle_l2_eq hα0 hα1, mul_comm]

private def homeomorph_toComplex : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ :=
  { toFun := toComplex, invFun := ofComplex, left_inv := ofComplex_toComplex,
    right_inv := toComplex_ofComplex, continuous_toFun := continuous_toComplex,
    continuous_invFun := continuous_ofComplex }

private lemma measurePreserving_toComplex : MeasurePreserving toComplex volume volume := by
  have heq : toComplex = Complex.measurableEquivRealProd.symm ∘
      (MeasurableEquiv.finTwoArrow ∘ (@WithLp.ofLp 2 (Fin 2 → ℝ))) := by
    ext x; apply Complex.ext <;> simp [toComplex_apply_re, toComplex_apply_im]
  rw [heq]
  exact Complex.volume_preserving_equiv_real_prod.symm.comp
    ((MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2)))

private lemma ae_not_mem_halfLineSlit : ∀ᵐ x : EuclideanSpace ℝ (Fin 2), x ∉ halfLineSlit := by
  have hzero_c : volume {z : ℂ | z.im = 0} = 0 := by
    have hpre :
        Complex.measurableEquivRealProd ⁻¹' (Set.univ ×ˢ {(0 : ℝ)}) = {z : ℂ | z.im = 0} := by
      ext z; simp
    rw [← hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (MeasurableSet.univ.prod (measurableSet_singleton 0)).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hzero : volume {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} = 0 := by
    have hpre :
        toComplex ⁻¹' {z : ℂ | z.im = 0} = {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} := by
      ext x; simp [toComplex_apply_im]
    rw [← hpre]
    exact (measurePreserving_toComplex.measure_preimage
      (isClosed_singleton.preimage Complex.continuous_im).nullMeasurableSet).trans hzero_c
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hzero
  push Not at hx; exact (mem_halfLineSlit_iff.mp hx).2

private lemma aestronglyMeasurable_timeZeroVelocity_norm_sq
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖timeZeroVelocity α x‖ ^ 2) volume := by
  have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖timeZeroVelocity α x‖ ^ 2)
      halfLineSlitᶜ := ((timeZeroVelocity_contDiffOn hα0 hα1).continuousOn.norm).pow 2
  have hmeas_compl : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖timeZeroVelocity α x‖ ^ 2)
      (volume.restrict halfLineSlitᶜ) :=
    hcont.aestronglyMeasurable isOpen_compl_halfLineSlit.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem ae_not_mem_halfLineSlit] at hmeas_compl

private lemma lintegral_ball_timeZeroVelocity_norm_sq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
      ENNReal.ofReal (‖timeZeroVelocity α x‖ ^ 2) =
      ENNReal.ofReal ((Real.pi * α ^ 2 / (2 * Real.sin (Real.pi * α) ^ 2)) *
        (r ^ (2 * α) / (2 * α))) := by
  have hpre : toComplex ⁻¹' Metric.ball (0 : ℂ) r =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    ext x; simp [Metric.mem_ball, dist_zero_right]
  have hemb : MeasurableEmbedding toComplex := homeomorph_toComplex.measurableEmbedding
  have hcongr1 :
      (∫⁻ x in toComplex ⁻¹' Metric.ball (0 : ℂ) r,
        ENNReal.ofReal (‖timeZeroVelocity α x‖ ^ 2)) =
      ∫⁻ z in Metric.ball (0 : ℂ) r,
        ENNReal.ofReal (‖timeZeroVelocity α (ofComplex z)‖ ^ 2) := by
    rw [← lintegral_indicator (measurableSet_ball.preimage hemb.measurable),
      ← lintegral_indicator measurableSet_ball,
      show (volume : Measure ℂ) = Measure.map toComplex volume from
        measurePreserving_toComplex.map_eq.symm]
    have hcomp_ind :
        (toComplex ⁻¹' Metric.ball (0 : ℂ) r).indicator
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal (‖timeZeroVelocity α x‖ ^ 2)) =
        fun x : EuclideanSpace ℝ (Fin 2) ↦
          (Metric.ball (0 : ℂ) r).indicator
            (fun z : ℂ ↦ ENNReal.ofReal (‖timeZeroVelocity α (ofComplex z)‖ ^ 2))
            (toComplex x) := by
      ext x; simp [Set.indicator, Set.mem_preimage, ofComplex_toComplex]
    rw [hcomp_ind, hemb.lintegral_map]
  rw [← hpre, hcongr1, ← lintegral_indicator measurableSet_ball,
    ← Complex.lintegral_comp_polarCoord_symm]
  have hpolar_eq : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
      fun p : ℝ × ℝ ↦ (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) :=
    funext Complex.polarCoord_symm_apply
  have hpolar_cont : Continuous Complex.polarCoord.symm := by
    rw [hpolar_eq]; fun_prop
  have hm_polar : Measurable Complex.polarCoord.symm := hpolar_cont.measurable
  let U : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ (Ioo (-Real.pi) 0 ∪ Ioo 0 Real.pi)
  have hU_open : IsOpen U := isOpen_Ioi.prod (isOpen_Ioo.union isOpen_Ioo)
  have hU_maps : Set.MapsTo Complex.polarCoord.symm U halfLineSlitCᶜ := by
    rintro ⟨ρ, θ⟩ ⟨hρ, hθ⟩ hmem
    have him := (mem_halfLineSlitC_iff.mp hmem).2
    rw [Complex.polarCoord_symm_apply] at him
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add] at him
    ring_nf at him
    rcases mul_eq_zero.mp him with hρ0 | hsin0
    · linarith [show 0 < ρ from hρ]
    · rcases hθ with hθ1 | hθ2
      · linarith [Real.sin_neg_of_neg_of_neg_pi_lt hθ1.2 hθ1.1]
      · linarith [Real.sin_pos_of_pos_of_lt_pi hθ2.1 hθ2.2]
  have hcont_base : ContinuousOn
      (fun p : ℝ × ℝ ↦ timeZeroVelocity α (ofComplex (Complex.polarCoord.symm p))) U :=
    ((timeZeroVelocity_contDiffOn hα0 hα1).continuousOn.comp
      continuous_ofComplex.continuousOn (fun z hz ↦ ofComplex_mem_halfLineSlit_iff.not.mpr hz)).comp
      hpolar_cont.continuousOn hU_maps
  have hcont_U : ContinuousOn
      (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (‖timeZeroVelocity α (ofComplex (Complex.polarCoord.symm p))‖ ^ 2)) U :=
    ENNReal.continuous_ofReal.comp_continuousOn (hcont_base.norm.pow 2)
  have hsub_ae : (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi : Set (ℝ × ℝ)) =ᵐ[volume] U := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · have hnull : volume (Ioi (0 : ℝ) ×ˢ {(0 : ℝ)}) = 0 := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
      refine measure_mono_null ?_ hnull
      rintro ⟨ρ, θ⟩ ⟨⟨hρ, hθ⟩, hnot⟩
      change ρ ∈ Ioi (0 : ℝ) at hρ
      change θ ∈ Ioo (-Real.pi) Real.pi at hθ
      change ¬ (ρ ∈ Ioi (0 : ℝ) ∧ (θ ∈ Ioo (-Real.pi) 0 ∨ θ ∈ Ioo 0 Real.pi)) at hnot
      simp only [mem_Ioo, not_and_or, not_or, not_lt] at hρ hθ hnot
      refine ⟨hρ, mem_singleton_iff.mpr ?_⟩
      rcases hnot with h1 | ⟨h2, h3⟩
      · exact absurd hρ h1
      · rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> linarith [hθ.1, hθ.2]
    · refine measure_mono_null ?_ measure_empty
      rintro ⟨ρ, θ⟩ ⟨⟨hρ, hθ⟩, hnot⟩
      change ρ ∈ Ioi (0 : ℝ) at hρ
      change θ ∈ Ioo (-Real.pi) 0 ∨ θ ∈ Ioo 0 Real.pi at hθ
      change ¬ (ρ ∈ Ioi (0 : ℝ) ∧ θ ∈ Ioo (-Real.pi) Real.pi) at hnot
      simp only [mem_Ioo, not_and_or, not_lt] at hρ hθ hnot
      rcases hnot with h1 | h2 | h3
      · exact absurd hρ h1
      · rcases hθ with hθ | hθ <;> linarith [hθ.1, hθ.2, Real.pi_pos]
      · rcases hθ with hθ | hθ <;> linarith [hθ.1, hθ.2, Real.pi_pos]
  have hm_prod : AEMeasurable
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 *
        (Metric.ball (0 : ℂ) r).indicator
          (fun z ↦ ENNReal.ofReal (‖timeZeroVelocity α (ofComplex z)‖ ^ 2))
          (Complex.polarCoord.symm p))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, Measure.restrict_congr_set hsub_ae]
    have hcomp' : ∀ p : ℝ × ℝ,
        (Metric.ball (0 : ℂ) r).indicator
          (fun z ↦ ENNReal.ofReal (‖timeZeroVelocity α (ofComplex z)‖ ^ 2))
          (Complex.polarCoord.symm p) =
        (Complex.polarCoord.symm ⁻¹' Metric.ball (0 : ℂ) r).indicator
          (fun p : ℝ × ℝ ↦
            ENNReal.ofReal (‖timeZeroVelocity α (ofComplex (Complex.polarCoord.symm p))‖ ^ 2))
          p := by
      intro p; simp [Set.indicator]
    simp_rw [hcomp']
    exact (ENNReal.measurable_ofReal.comp measurable_fst).aemeasurable.mul
      ((hcont_U.aemeasurable hU_open.measurableSet).indicator
        (measurableSet_ball.preimage hm_polar))
  convert_to
    (∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 •
        (Metric.ball (0 : ℂ) r).indicator
          (fun z ↦ ENNReal.ofReal (‖timeZeroVelocity α (ofComplex z)‖ ^ 2))
          (Complex.polarCoord.symm p)) = _
  · erw [Complex.polarCoord_target]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  simp_rw [smul_eq_mul]
  rw [lintegral_prod _ hm_prod]
  let T : ℝ := 2 * Real.pi
  have : Fact (0 < T) := ⟨Real.two_pi_pos⟩
  obtain ⟨F, hae_F, hF_norm⟩ := exists_timeZero_haarAddCircle_l2 hα0 hα1
  have hsin_ne := sin_pi_mul_ne_zero hα0 hα1
  let C : ℝ := Real.pi * α ^ 2 / (2 * Real.sin (Real.pi * α) ^ 2)
  have hC_nonneg : 0 ≤ C := by positivity
  have hsymm_eq : ∀ ρ θ : ℝ, Complex.polarCoord.symm (ρ, θ) = circleMap 0 ρ θ := fun ρ θ ↦ by
    simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]
  have hinner : ∀ ρ ∈ Ioi (0 : ℝ),
      (∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal ρ *
        (Metric.ball (0 : ℂ) r).indicator
          (fun z ↦ ENNReal.ofReal (‖timeZeroVelocity α (ofComplex z)‖ ^ 2))
          (Complex.polarCoord.symm (ρ, θ))) =
      (Ioo (0 : ℝ) r).indicator (fun ρ : ℝ ↦ ENNReal.ofReal (C * ρ ^ (2 * α - 1))) ρ := by
    intro ρ hρ; have hρ0 : 0 < ρ := hρ
    by_cases hρr : ρ < r
    · rw [indicator_of_mem (show ρ ∈ Ioo (0 : ℝ) r from ⟨hρ0, hρr⟩)]
      have hcongr_θ : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal ρ * (Metric.ball (0 : ℂ) r).indicator
            (fun z ↦ ENNReal.ofReal (‖timeZeroVelocity α (ofComplex z)‖ ^ 2))
            (Complex.polarCoord.symm (ρ, θ)) =
          ENNReal.ofReal (ρ * ‖timeZeroVelocity α (ofComplex (circleMap 0 ρ θ))‖ ^ 2) := by
        intro θ _
        have hmem : circleMap 0 ρ θ ∈ Metric.ball (0 : ℂ) r := by
          simp [Metric.mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hρ0, hρr]
        rw [hsymm_eq, indicator_of_mem hmem, ← ENNReal.ofReal_mul hρ0.le]
      rw [setLIntegral_congr_fun measurableSet_Ioo hcongr_θ,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hshift :
          (∫⁻ θ in Ioc (-Real.pi) Real.pi,
            ENNReal.ofReal (ρ * ‖timeZeroVelocity α (ofComplex (circleMap 0 ρ θ))‖ ^ 2)) =
          ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (ρ * ‖timeZeroVelocity α (ofComplex (circleMap 0 ρ θ))‖ ^ 2) := by
        have hsplit1 : Ioc (-Real.pi) Real.pi = Ioc (-Real.pi) 0 ∪ Ioc 0 Real.pi :=
          (Ioc_union_Ioc_eq_Ioc (neg_nonpos.mpr Real.pi_pos.le) Real.pi_pos.le).symm
        have hsplit2 : Ioc (0 : ℝ) (2 * Real.pi) = Ioc 0 Real.pi ∪ Ioc Real.pi (2 * Real.pi) :=
          (Ioc_union_Ioc_eq_Ioc Real.pi_pos.le (by linarith [Real.pi_pos])).symm
        rw [hsplit1, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
          hsplit2, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl), add_comm]
        congr 1
        have hmap_add : Measure.map (fun θ : ℝ ↦ θ + 2 * Real.pi)
            (volume.restrict (Ioc (-Real.pi) 0)) = volume.restrict (Ioc Real.pi (2 * Real.pi)) := by
          have hpre_add : (fun θ : ℝ ↦ θ + 2 * Real.pi) ⁻¹' Ioc Real.pi (2 * Real.pi) =
              Ioc (-Real.pi) 0 := by
            ext u; simp only [mem_preimage, mem_Ioc]
            exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
          have hmeas_add : MeasurableEmbedding (fun θ : ℝ ↦ θ + 2 * Real.pi) :=
            (Homeomorph.addRight (2 * Real.pi)).measurableEmbedding
          rw [← hpre_add, ← hmeas_add.restrict_map, map_add_right_eq_self volume (2 * Real.pi)]
        have haemeas_pi : AEMeasurable
            (fun θ : ℝ ↦
              ENNReal.ofReal (ρ * ‖timeZeroVelocity α (ofComplex (circleMap 0 ρ θ))‖ ^ 2))
            (volume.restrict (Ioc Real.pi (2 * Real.pi))) := by
          rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
          have hcont_pi : ContinuousOn
              (fun θ : ℝ ↦
                ENNReal.ofReal (ρ * ‖timeZeroVelocity α (ofComplex (circleMap 0 ρ θ))‖ ^ 2))
              (Ioo Real.pi (2 * Real.pi)) := by
            refine ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_const.mul ?_)
            refine ((timeZeroVelocity_contDiffOn hα0 hα1).continuousOn.comp
              (continuous_ofComplex.comp (continuous_circleMap 0 ρ)).continuousOn ?_).norm.pow 2
            intro θ hθ
            dsimp only [Function.comp_apply]
            rw [scale_circleMap_zero, mem_compl_iff, mem_halfLineSlit_iff]
            have h1 := circleMap_one_not_mem_halfLineSlit (by linarith [hθ.1, Real.pi_pos]) hθ.2
            rw [mem_halfLineSlit_iff] at h1
            rintro ⟨h0, h1'⟩
            apply h1
            simp only [PiLp.smul_apply, smul_eq_mul] at h0 h1'
            exact ⟨nonneg_of_mul_nonneg_right h0 hρ0, (mul_eq_zero.mp h1').resolve_left hρ0.ne'⟩
          exact hcont_pi.aemeasurable measurableSet_Ioo
        rw [← hmap_add] at haemeas_pi
        rw [← hmap_add, lintegral_map' haemeas_pi (measurable_id.add_const _).aemeasurable]
        exact setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ by rw [periodic_circleMap 0 ρ θ]
      rw [hshift]
      have hae_rho : ∀ᵐ θ : ℝ ∂volume.restrict (Ioc (0 : ℝ) T),
          ρ * ‖timeZeroVelocity α (ofComplex (circleMap 0 ρ θ))‖ ^ 2 =
            ρ ^ (2 * α - 1) * ‖(F : AddCircle T → ℂ) (θ : AddCircle T)‖ ^ 2 := by
        have h_ae_ne : ∀ᵐ θ : ℝ ∂volume.restrict (Ioc (0 : ℝ) T), θ ≠ 2 * Real.pi :=
          ae_restrict_of_ae (ae_ne_real (2 * Real.pi))
        filter_upwards [hae_F, ae_restrict_mem measurableSet_Ioc, h_ae_ne] with θ hF_eq hθ hneθ
        rw [scale_circleMap_zero,
          timeZeroVelocity_smul_pos hα0 hα1 hρ0
            (circleMap_one_not_mem_halfLineSlit hθ.1 (lt_of_le_of_ne hθ.2 hneθ)),
          norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hρ0.le _), mul_pow, ← mul_assoc,
          rpow_mul_rpow_sub_one_sq hρ0, hF_eq]
      have hae_hom :
          (fun θ : ℝ ↦
            ENNReal.ofReal (ρ * ‖timeZeroVelocity α (ofComplex (circleMap 0 ρ θ))‖ ^ 2))
            =ᵐ[volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))]
          fun θ : ℝ ↦
            ENNReal.ofReal (ρ ^ (2 * α - 1) * ‖(F : AddCircle T → ℂ) (θ : AddCircle T)‖ ^ 2) :=
        hae_rho.mono fun _ h ↦ congrArg ENNReal.ofReal h
      rw [lintegral_congr_ae hae_hom]
      have hmem_vol : MemLp (F : AddCircle T → ℂ) 2 volume := (Lp.memLp F).of_haarAddCircle
      have hmul_fn :
          (fun θ : ℝ ↦
            ENNReal.ofReal (ρ ^ (2 * α - 1) * ‖(F : AddCircle T → ℂ) (θ : AddCircle T)‖ ^ 2)) =
          fun θ : ℝ ↦ ENNReal.ofReal (ρ ^ (2 * α - 1)) *
            ENNReal.ofReal (‖(F : AddCircle T → ℂ) (θ : AddCircle T)‖ ^ 2) := by
        ext θ; exact ENNReal.ofReal_mul (Real.rpow_nonneg hρ0.le _)
      rw [hmul_fn, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hpre := AddCircle.lintegral_preimage T 0
        (fun u : AddCircle T ↦ ENNReal.ofReal (‖(F : AddCircle T → ℂ) u‖ ^ 2))
      rw [zero_add] at hpre; rw [hpre]
      have hofReal_F := ofReal_integral_eq_lintegral_ofReal
        (hmem_vol.integrable_norm_pow (by norm_num)) (Eventually.of_forall fun _ ↦ sq_nonneg _)
      rw [← hofReal_F, ← ENNReal.ofReal_mul (Real.rpow_nonneg hρ0.le _)]
      congr 1
      have hhaar := AddCircle.integral_haarAddCircle (T := T)
        (f := fun u : AddCircle T ↦ ‖(F : AddCircle T → ℂ) u‖ ^ 2)
      rw [smul_eq_mul] at hhaar
      have h_int_F : ∫ u : AddCircle T, ‖(F : AddCircle T → ℂ) u‖ ^ 2 =
          T * ∫ u : AddCircle T, ‖(F : AddCircle T → ℂ) u‖ ^ 2 ∂(@AddCircle.haarAddCircle T _) := by
        rw [hhaar, mul_inv_cancel_left₀ Real.two_pi_pos.ne']
      rw [h_int_F, hF_norm]; dsimp [C, T]; field_simp [hsin_ne]; ring
    · have hind0 : (Ioo (0 : ℝ) r).indicator
          (fun ρ : ℝ ↦ ENNReal.ofReal (C * ρ ^ (2 * α - 1))) ρ = 0 :=
        indicator_of_notMem (show ρ ∉ Ioo (0 : ℝ) r from fun h ↦ hρr h.2) _
      rw [hind0]
      have hzero_fn : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal ρ *
            (Metric.ball (0 : ℂ) r).indicator
              (fun z ↦ ENNReal.ofReal (‖timeZeroVelocity α (ofComplex z)‖ ^ 2))
              (Complex.polarCoord.symm (ρ, θ)) = 0 := by
        intro θ _
        have hnmem : circleMap 0 ρ θ ∉ Metric.ball (0 : ℂ) r := by
          simp [Metric.mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hρ0, hρr]
        rw [hsymm_eq, indicator_of_notMem hnmem, mul_zero]
      exact setLIntegral_eq_zero measurableSet_Ioo hzero_fn
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner, lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, Ioo_inter_Ioi, max_self]
  have hint_rpow : IntegrableOn (fun ρ : ℝ ↦ C * ρ ^ (2 * α - 1)) (Ioo (0 : ℝ) r) := by
    refine IntegrableOn.mono_set ?_ Ioo_subset_Ioc_self
    have hi : IntervalIntegrable (fun ρ : ℝ ↦ ρ ^ (2 * α - 1)) volume 0 r :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le] at hi
    exact hi.const_mul C
  rw [← ofReal_integral_eq_lintegral_ofReal hint_rpow
    (ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ ↦
      mul_nonneg hC_nonneg (Real.rpow_nonneg hρ.1.le _)),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith)]
  have hexp : 2 * α - 1 + 1 = 2 * α := by ring
  rw [hexp, sub_zero]

private lemma integrableOn_ball_timeZeroVelocity_sq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖timeZeroVelocity α x‖ ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) volume := by
  refine ⟨(aestronglyMeasurable_timeZeroVelocity_norm_sq hα0 hα1).restrict, ?_⟩
  rw [HasFiniteIntegral]
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖‖timeZeroVelocity α x‖ ^ 2‖ₑ = ENNReal.ofReal (‖timeZeroVelocity α x‖ ^ 2) := fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
  simp_rw [hnorm, lintegral_ball_timeZeroVelocity_norm_sq hα0 hα1 hr]
  exact ENNReal.ofReal_lt_top

/-- Exact disk kinetic energy:
$\int_{B(0,r)} \|v_\alpha(x)\|^2\, dx =
\frac{\pi \alpha^2}{2 \sin^2(\pi\alpha)} \frac{r^{2\alpha}}{2\alpha}$ for $0 < \alpha < 1$ and
$r > 0$. -/
theorem integral_ball_timeZeroVelocity_norm_sq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {r : ℝ} (hr : 0 < r) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, ‖timeZeroVelocity α x‖ ^ 2 =
      (Real.pi * α ^ 2 / (2 * Real.sin (Real.pi * α) ^ 2)) * (r ^ (2 * α) / (2 * α)) := by
  have h1 := ofReal_integral_eq_lintegral_ofReal
    (integrableOn_ball_timeZeroVelocity_sq hα0 hα1 hr) (Eventually.of_forall fun _ ↦ sq_nonneg _)
  rw [lintegral_ball_timeZeroVelocity_norm_sq hα0 hα1 hr] at h1
  have hsin_ne := sin_pi_mul_ne_zero hα0 hα1
  exact (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _) (by positivity)).mp h1

/-- Local $L^2$ integrability $v_\alpha \in L^2_{\mathrm{loc}}(\mathbb{R}^2)$ for
$0 < \alpha < 1$. -/
theorem timeZeroVelocity_locallyIntegrable_sq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖timeZeroVelocity α x‖ ^ 2) volume := by
  intro x
  refine ⟨Metric.ball 0 (‖x‖ + 1), Metric.isOpen_ball.mem_nhds ?_,
    integrableOn_ball_timeZeroVelocity_sq hα0 hα1 (by positivity)⟩
  simp [Metric.mem_ball, dist_zero_right]

/-- Vanishing of disk $L^2$ norm $\int_{B(0,r)} \|v_\alpha(x)\|^2\, dx \to 0$ as $r \to 0^+$
for all $\alpha \in (0, 1)$. -/
theorem timeZeroVelocity_ball_l2_tendsto_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto
      (fun r : ℝ ↦ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
        ‖timeZeroVelocity α x‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  have hev : (fun r : ℝ ↦ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
      ‖timeZeroVelocity α x‖ ^ 2) =ᶠ[𝓝[>] (0 : ℝ)]
      fun r : ℝ ↦ (Real.pi * α ^ 2 / (2 * Real.sin (Real.pi * α) ^ 2)) *
        (r ^ (2 * α) / (2 * α)) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact integral_ball_timeZeroVelocity_norm_sq hα0 hα1 hr
  rw [tendsto_congr' hev]
  simpa using (((tendsto_rpow_nhdsGT_zero (by linarith : 0 < 2 * α)).div_const (2 * α)).const_mul
    (Real.pi * α ^ 2 / (2 * Real.sin (Real.pi * α) ^ 2)))

/-- Subcritical decay of spherical $L^2$ norms:
$\int_0^{2\pi} r \|v_\alpha(r e^{i\theta})\|^2\, d\theta \to 0$ as $r \to 0^+$
for $\alpha \in (1/2, 1)$. -/
theorem timeZeroVelocity_circle_l2_tendsto_zero {α : ℝ} (hα_half : 1 / 2 < α) (hα1 : α < 1) :
    Tendsto
      (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        r * ‖timeZeroVelocity α (ofComplex (circleMap 0 r θ))‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  have hev :
      (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        r * ‖timeZeroVelocity α (ofComplex (circleMap 0 r θ))‖ ^ 2) =ᶠ[𝓝[>] (0 : ℝ)]
      fun r : ℝ ↦ (Real.pi * α ^ 2 / (2 * Real.sin (Real.pi * α) ^ 2)) * r ^ (2 * α - 1) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact timeZeroVelocity_circle_l2_eq (by linarith) hα1 hr
  rw [tendsto_congr' hev]
  simpa using (tendsto_rpow_nhdsGT_zero (by linarith : 0 < 2 * α - 1)).const_mul
    (Real.pi * α ^ 2 / (2 * Real.sin (Real.pi * α) ^ 2))

/-- At the critical exponent $\alpha = 1/2$, the spherical $L^2$ integral is independent of
radius $r > 0$ and equals $\pi / 8$. -/
theorem timeZeroVelocity_half_circle_l2_eq {r : ℝ} (hr : 0 < r) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      r * ‖timeZeroVelocity (1 / 2) (ofComplex (circleMap 0 r θ))‖ ^ 2 = Real.pi / 8 := by
  rw [timeZeroVelocity_circle_l2_eq (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hr,
    show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two,
    show 2 * (1 / 2 : ℝ) - 1 = 0 by ring, Real.rpow_zero]
  ring

/-- At the critical exponent $\alpha = 1/2$, the spherical $L^2$ integral does not vanish as
$r \to 0^+$. -/
theorem timeZeroVelocity_half_circle_l2_not_tendsto_zero :
    ¬ Tendsto
      (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        r * ‖timeZeroVelocity (1 / 2) (ofComplex (circleMap 0 r θ))‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  intro hlim
  have hev :
      (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        r * ‖timeZeroVelocity (1 / 2) (ofComplex (circleMap 0 r θ))‖ ^ 2) =ᶠ[𝓝[>] (0 : ℝ)]
      fun _ : ℝ ↦ Real.pi / 8 := by
    filter_upwards [self_mem_nhdsWithin] with r hr; exact timeZeroVelocity_half_circle_l2_eq hr
  have heq : (0 : ℝ) = Real.pi / 8 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
  linarith [Real.pi_pos]

end Papers.arxiv_2305_15356
