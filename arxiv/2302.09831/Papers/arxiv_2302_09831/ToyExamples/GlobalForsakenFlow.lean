module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thomas Pethick, Puya Latafat, Panagiotis Patrinos, Olivier Fercoq, and Volkan Cevher, "Escaping
limit cycles: Global convergence for constrained nonconvex-nonconcave minimax problems",
arXiv:2302.09831, https://arxiv.org/abs/2302.09831. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/


public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2302_09831.ToyExamples.Forsaken
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Polar ODE Flow and Poincaré Return Maps of GlobalForsaken

Formalization of the clamped angular polar ODE, global flow, barrier estimates, and Poincaré
return fixed points `rAtt` and `rRep` for the `GlobalForsaken` polynomial saddle gradient
system on `EuclideanSpace ℝ (Fin 2)` from `arXiv:2302.09831`.

## Main declarations

- **Clamped polar vector field and flow**: `clampR`, `gfPolarSlope`, `gfPolarVec`,
  `gfPolarVec_lipschitzWith`, `gfPolarSol`, `gfPolarReturn`, `gfPolarBackReturn`,
  `hasDerivAt_gfPolarSol`, `gfPolarSol_add_int_two_pi`, `gfPolarSol_strictMono`.
- **Barriers and Poincaré fixed points**: `rAtt`, `rAtt_gt`, `rAtt_lt`, `gfPolarReturn_rAtt`,
  `rRep`, `rRep_gt`, `rRep_lt`, `gfPolarReturn_rRep`,
  `tendsto_iterate_gfPolarReturn_rAtt`, `tendsto_iterate_gfPolarBackReturn_rRep`.

## Source correspondence

- `\label{app:GlobalForsaken}` (`TeX/ICLRText/Supp/SuppToyExamples.tex`, lines 158–192) and
  `\label{ex:globalforsaken}` part 1 (`TeX/ICLRText/Sections/Experiments.tex`, line 53).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2302_09831

/-! ### Polar Helpers and Clamped Angular Vector Field -/

private lemma globalForsakenRDot_eq (r θ : ℝ) :
    globalForsakenRDot r θ =
      -(1 / 42) * r * (9 * r ^ 4 * Real.cos (4 * θ) - 14 * r ^ 2 * Real.cos (4 * θ) +
        15 * r ^ 4 - 42 * r ^ 2 + 28) := rfl

private lemma globalForsakenThetaDot_eq (r θ : ℝ) :
    globalForsakenThetaDot r θ = 1 + r ^ 2 * Real.sin (4 * θ) * (r ^ 2 / 7 - 1 / 3) := rfl

private lemma inv_sqrt_two_pos : 0 < 1 / Real.sqrt 2 := by positivity

private lemma inv_sqrt_two_lt_sqrt_three_halves : 1 / Real.sqrt 2 < Real.sqrt (3 / 2) := by
  have h1 : (1 / Real.sqrt 2) ^ 2 < Real.sqrt (3 / 2) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by norm_num)]; norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) h1

private lemma sqrt_three_halves_lt_two : Real.sqrt (3 / 2) < 2 :=
  (Real.sqrt_lt' zero_lt_two).mpr (by norm_num)

private lemma inv_sqrt_two_le_two : 1 / Real.sqrt 2 ≤ 2 :=
  (inv_sqrt_two_lt_sqrt_three_halves.trans sqrt_three_halves_lt_two).le

private lemma globalForsakenThetaDot_le_two {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) (θ : ℝ) :
    globalForsakenThetaDot r θ ≤ 2 := by
  have hu4 : r ^ 2 ≤ 4 := by nlinarith
  have hhi : r ^ 2 * (r ^ 2 / 7 - 1 / 3) ≤ 20 / 21 := by
    have : 20 / 21 - r ^ 2 * (r ^ 2 / 7 - 1 / 3) = (1 / 21) * (4 - r ^ 2) * (3 * r ^ 2 + 5) := by
      ring
    nlinarith [mul_nonneg (sub_nonneg.mpr hu4) (by positivity : 0 ≤ 3 * r ^ 2 + 5)]
  have hlo : -(20 / 21 : ℝ) ≤ r ^ 2 * (r ^ 2 / 7 - 1 / 3) := by
    have : r ^ 2 * (r ^ 2 / 7 - 1 / 3) + 20 / 21 = (1 / 7) * (r ^ 2 - 7 / 6) ^ 2 + 191 / 252 := by
      ring
    nlinarith [sq_nonneg (r ^ 2 - 7 / 6)]
  have habs : |r ^ 2 * Real.sin (4 * θ) * (r ^ 2 / 7 - 1 / 3)| ≤ 20 / 21 := by
    rw [show r ^ 2 * Real.sin (4 * θ) * (r ^ 2 / 7 - 1 / 3) =
      Real.sin (4 * θ) * (r ^ 2 * (r ^ 2 / 7 - 1 / 3)) by ring, abs_mul]
    exact (mul_le_mul (Real.abs_sin_le_one _) (abs_le.mpr ⟨hlo, hhi⟩) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul _)
  rw [globalForsakenThetaDot_eq]; linarith [(abs_le.mp habs).2]

/-- Radial clamping map projecting $\mathbb{R}$ onto $[1 / \sqrt{2}, 2]$. -/
noncomputable def clampR (r : ℝ) : ℝ := max (1 / Real.sqrt 2) (min 2 r)

theorem clampR_def (r : ℝ) : clampR r = max (1 / Real.sqrt 2) (min 2 r) := rfl

/-- Lower barrier bound $1 / \sqrt{2} \le \mathrm{clampR}(r)$. -/
theorem inv_sqrt_two_le_clampR (r : ℝ) : 1 / Real.sqrt 2 ≤ clampR r := le_max_left _ _

/-- Upper barrier bound $\mathrm{clampR}(r) \le 2$. -/
theorem clampR_le_two (r : ℝ) : clampR r ≤ 2 := max_le inv_sqrt_two_le_two (min_le_left _ _)

theorem clampR_eq_self {r : ℝ} (hr1 : 1 / Real.sqrt 2 ≤ r) (hr2 : r ≤ 2) : clampR r = r := by
  rw [clampR_def, min_eq_right hr2, max_eq_right hr1]

/-- `clampR` is $1$-Lipschitz. -/
theorem abs_clampR_sub_le (r₁ r₂ : ℝ) : |clampR r₁ - clampR r₂| ≤ |r₁ - r₂| := by
  have hmin : ∀ a b : ℝ, min 2 a ≤ min 2 b + |a - b| := fun a b ↦ by
    rw [← min_add_add_right]
    exact le_min ((min_le_left 2 a).trans (by linarith [abs_nonneg (a - b)]))
      ((min_le_right 2 a).trans (by linarith [le_abs_self (a - b)]))
  have hmax : ∀ a b : ℝ, max (1 / Real.sqrt 2) a ≤ max (1 / Real.sqrt 2) b + |a - b| :=
    fun a b ↦ max_le ((le_max_left _ b).trans (by linarith [abs_nonneg (a - b)]))
      (by linarith [le_max_right (1 / Real.sqrt 2) b, le_abs_self (a - b)])
  have hm : |min 2 r₁ - min 2 r₂| ≤ |r₁ - r₂| :=
    abs_le.mpr ⟨by rw [abs_sub_comm]; linarith [hmin r₂ r₁], by linarith [hmin r₁ r₂]⟩
  have h1 : clampR r₁ ≤ clampR r₂ + |r₁ - r₂| :=
    (hmax (min 2 r₁) (min 2 r₂)).trans (add_le_add le_rfl hm)
  have h2 : clampR r₂ ≤ clampR r₁ + |r₁ - r₂| :=
    (hmax (min 2 r₂) (min 2 r₁)).trans
      (by rw [abs_sub_comm (min 2 r₂)]; exact add_le_add le_rfl hm)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Polar radial-to-angular slope $\dot{r}(r, \theta) / \dot{\theta}(r, \theta)$. -/
noncomputable def gfPolarSlope (r θ : ℝ) : ℝ :=
  globalForsakenRDot r θ / globalForsakenThetaDot r θ

theorem gfPolarSlope_def (r θ : ℝ) :
    gfPolarSlope r θ = globalForsakenRDot r θ / globalForsakenThetaDot r θ := rfl

/-- Integer-$2\pi$ periodicity of `gfPolarSlope` in the angle variable. -/
theorem gfPolarSlope_add_int_two_pi (r θ : ℝ) (k : ℤ) :
    gfPolarSlope r (θ + k * (2 * Real.pi)) = gfPolarSlope r θ := by
  have h4 : 4 * (θ + k * (2 * Real.pi)) = 4 * θ + ((4 * k : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [gfPolarSlope_def, globalForsakenRDot_eq, globalForsakenThetaDot_eq, h4,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]; rfl

/-- Globally Lipschitz clamped angular-parameterized ODE vector field on $\mathbb{R}^2$. -/
noncomputable def gfPolarVec (p : ℝ × ℝ) : ℝ × ℝ := (gfPolarSlope (clampR p.1) p.2, 1)

theorem gfPolarVec_def (p : ℝ × ℝ) : gfPolarVec p = (gfPolarSlope (clampR p.1) p.2, 1) := rfl

private lemma abs_pow_sub_le {r₁ r₂ : ℝ} (h₁0 : 0 ≤ r₁) (h₁2 : r₁ ≤ 2)
    (h₂0 : 0 ≤ r₂) (h₂2 : r₂ ≤ 2) (k : ℕ) :
    |r₁ ^ k - r₂ ^ k| ≤ (k : ℝ) * 2 ^ k * |r₁ - r₂| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow2 : r₂ ^ k ≤ 2 ^ k := pow_le_pow_left₀ h₂0 h₂2 k
    rw [show r₁ ^ (k + 1) - r₂ ^ (k + 1) = r₁ * (r₁ ^ k - r₂ ^ k) + (r₁ - r₂) * r₂ ^ k by ring]
    calc |r₁ * (r₁ ^ k - r₂ ^ k) + (r₁ - r₂) * r₂ ^ k|
        ≤ |r₁| * |r₁ ^ k - r₂ ^ k| + |r₁ - r₂| * |r₂ ^ k| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ 2 * ((k : ℝ) * 2 ^ k * |r₁ - r₂|) + |r₁ - r₂| * 2 ^ k := by
          gcongr <;> [rwa [abs_of_nonneg h₁0]; rwa [abs_of_nonneg (pow_nonneg h₂0 k)]]
      _ = ((2 * (k : ℝ) + 1) * 2 ^ k) * |r₁ - r₂| := by ring
      _ ≤ ((k + 1 : ℕ) : ℝ) * 2 ^ (k + 1) * |r₁ - r₂| := by
          push_cast; rw [pow_succ]
          nlinarith [abs_nonneg (r₁ - r₂), pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) k]

private lemma abs_sub_mul_le (u₁ u₂ v₁ v₂ : ℝ) :
    |u₁ * v₁ - u₂ * v₂| ≤ |v₁| * |u₁ - u₂| + |u₂| * |v₁ - v₂| := by
  rw [show u₁ * v₁ - u₂ * v₂ = (u₁ - u₂) * v₁ + u₂ * (v₁ - v₂) by ring]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, mul_comm |u₁ - u₂|])

private lemma gfPolar_bounds_and_lip {r₁ r₂ θ₁ θ₂ : ℝ} (h₁0 : 0 ≤ r₁) (h₁2 : r₁ ≤ 2)
    (h₂0 : 0 ≤ r₂) (h₂2 : r₂ ≤ 2) :
    |globalForsakenRDot r₂ θ₂| ≤ 32 ∧
      |globalForsakenRDot r₁ θ₁ - globalForsakenRDot r₂ θ₂| ≤ 300 * max |r₁ - r₂| |θ₁ - θ₂| ∧
      |globalForsakenThetaDot r₁ θ₁ - globalForsakenThetaDot r₂ θ₂| ≤
        60 * max |r₁ - r₂| |θ₁ - θ₂| := by
  have hp := abs_pow_sub_le h₁0 h₁2 h₂0 h₂2
  have hp5 := hp 5; have hp4 := hp 4; have hp3 := hp 3; have hp2 := hp 2
  norm_num at hp5 hp4 hp3 hp2
  have h25 : r₂ ^ 5 ≤ 32 := (pow_le_pow_left₀ h₂0 h₂2 5).trans_eq (by norm_num)
  have h24 : r₂ ^ 4 ≤ 16 := (pow_le_pow_left₀ h₂0 h₂2 4).trans_eq (by norm_num)
  have h23 : r₂ ^ 3 ≤ 8 := (pow_le_pow_left₀ h₂0 h₂2 3).trans_eq (by norm_num)
  have h22' : r₂ ^ 2 ≤ 4 := (pow_le_pow_left₀ h₂0 h₂2 2).trans_eq (by norm_num)
  have hcos : |Real.cos (4 * θ₁) - Real.cos (4 * θ₂)| ≤ 4 * |θ₁ - θ₂| := by
    simpa [← mul_sub, abs_mul] using
      (Real.abs_cos_sub_cos_le (4 * θ₁) (4 * θ₂)).trans_eq (by rw [← mul_sub, abs_mul]; norm_num)
  have hsin : |Real.sin (4 * θ₁) - Real.sin (4 * θ₂)| ≤ 4 * |θ₁ - θ₂| := by
    simpa [← mul_sub, abs_mul] using
      (Real.abs_sin_sub_sin_le (4 * θ₁) (4 * θ₂)).trans_eq (by rw [← mul_sub, abs_mul]; norm_num)
  let q (r : ℝ) : ℝ := 9 * r ^ 5 - 14 * r ^ 3
  let s (r : ℝ) : ℝ := 15 * r ^ 5 - 42 * r ^ 3 + 28 * r
  let w (r : ℝ) : ℝ := r ^ 4 / 7 - r ^ 2 / 3
  have hfacR : ∀ r θ, globalForsakenRDot r θ = -(1 / 42) * (q r * Real.cos (4 * θ) + s r) :=
    fun r θ ↦ by rw [globalForsakenRDot_eq]; simp only [q, s]; ring
  have hfacT : ∀ r θ, globalForsakenThetaDot r θ = 1 + w r * Real.sin (4 * θ) := fun r θ ↦ by
    rw [globalForsakenThetaDot_eq]; simp only [w]; ring
  have hq₂ : |q r₂| ≤ 400 := by
    calc |q r₂| ≤ |9 * r₂ ^ 5| + |14 * r₂ ^ 3| := abs_sub _ _
      _ = 9 * r₂ ^ 5 + 14 * r₂ ^ 3 := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      _ ≤ 400 := by linarith
  have hs₂ : |s r₂| ≤ 872 := by
    calc |s r₂| ≤ |15 * r₂ ^ 5 - 42 * r₂ ^ 3| + |28 * r₂| := abs_add_le _ _
      _ ≤ (|15 * r₂ ^ 5| + |42 * r₂ ^ 3|) + |28 * r₂| := add_le_add (abs_sub _ _) le_rfl
      _ = 15 * r₂ ^ 5 + 42 * r₂ ^ 3 + 28 * r₂ := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
            abs_of_nonneg (by positivity)]
      _ ≤ 872 := by linarith
  have hR₂ : |globalForsakenRDot r₂ θ₂| ≤ 32 := by
    rw [hfacR, abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
    have h1 : |q r₂ * Real.cos (4 * θ₂)| ≤ |q r₂| := by
      simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (4 * θ₂)) (abs_nonneg (q r₂))
    linarith [abs_add_le (q r₂ * Real.cos (4 * θ₂)) (s r₂)]
  have hq_diff : |q r₁ - q r₂| ≤ 1800 * |r₁ - r₂| := by
    rw [show q r₁ - q r₂ = 9 * (r₁ ^ 5 - r₂ ^ 5) - 14 * (r₁ ^ 3 - r₂ ^ 3) by simp [q]; ring]
    calc |9 * (r₁ ^ 5 - r₂ ^ 5) - 14 * (r₁ ^ 3 - r₂ ^ 3)|
        ≤ 9 * |r₁ ^ 5 - r₂ ^ 5| + 14 * |r₁ ^ 3 - r₂ ^ 3| :=
          (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul]; norm_num)
      _ ≤ 9 * (160 * |r₁ - r₂|) + 14 * (24 * |r₁ - r₂|) := by gcongr
      _ ≤ 1800 * |r₁ - r₂| := by nlinarith [abs_nonneg (r₁ - r₂)]
  have hs_diff : |s r₁ - s r₂| ≤ 3500 * |r₁ - r₂| := by
    rw [show s r₁ - s r₂ = 15 * (r₁ ^ 5 - r₂ ^ 5) - 42 * (r₁ ^ 3 - r₂ ^ 3) + 28 * (r₁ - r₂) by
      simp [s]; ring]
    calc |15 * (r₁ ^ 5 - r₂ ^ 5) - 42 * (r₁ ^ 3 - r₂ ^ 3) + 28 * (r₁ - r₂)|
        ≤ (|15 * (r₁ ^ 5 - r₂ ^ 5)| + |42 * (r₁ ^ 3 - r₂ ^ 3)|) + |28 * (r₁ - r₂)| :=
          (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ = 15 * |r₁ ^ 5 - r₂ ^ 5| + 42 * |r₁ ^ 3 - r₂ ^ 3| + 28 * |r₁ - r₂| := by
          rw [abs_mul, abs_mul, abs_mul]; norm_num
      _ ≤ 15 * (160 * |r₁ - r₂|) + 42 * (24 * |r₁ - r₂|) + 28 * |r₁ - r₂| := by gcongr
      _ ≤ 3500 * |r₁ - r₂| := by nlinarith [abs_nonneg (r₁ - r₂)]
  have hd_r : |r₁ - r₂| ≤ max |r₁ - r₂| |θ₁ - θ₂| := le_max_left _ _
  have hd_t : |θ₁ - θ₂| ≤ max |r₁ - r₂| |θ₁ - θ₂| := le_max_right _ _
  have hmax0 : 0 ≤ max |r₁ - r₂| |θ₁ - θ₂| := (abs_nonneg _).trans hd_r
  have hR_diff : |globalForsakenRDot r₁ θ₁ - globalForsakenRDot r₂ θ₂| ≤
      300 * max |r₁ - r₂| |θ₁ - θ₂| := by
    rw [hfacR, hfacR, show -(1 / 42) * (q r₁ * Real.cos (4 * θ₁) + s r₁) -
        -(1 / 42) * (q r₂ * Real.cos (4 * θ₂) + s r₂) =
        -(1 / 42) * ((q r₁ * Real.cos (4 * θ₁) - q r₂ * Real.cos (4 * θ₂)) + (s r₁ - s r₂)) by
      ring, abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
    have hm := abs_sub_mul_le (q r₁) (q r₂) (Real.cos (4 * θ₁)) (Real.cos (4 * θ₂))
    have hmul1 : |Real.cos (4 * θ₁)| * |q r₁ - q r₂| ≤ 1 * (1800 * |r₁ - r₂|) :=
      mul_le_mul (Real.abs_cos_le_one _) hq_diff (abs_nonneg _) zero_le_one
    have hmul2 : |q r₂| * |Real.cos (4 * θ₁) - Real.cos (4 * θ₂)| ≤ 400 * (4 * |θ₁ - θ₂|) :=
      mul_le_mul hq₂ hcos (abs_nonneg _) (by norm_num)
    have h69 : |q r₁ * Real.cos (4 * θ₁) - q r₂ * Real.cos (4 * θ₂)| + |s r₁ - s r₂| ≤
        6900 * max |r₁ - r₂| |θ₁ - θ₂| := by
      have h53 : 5300 * |r₁ - r₂| ≤ 5300 * max |r₁ - r₂| |θ₁ - θ₂| := by gcongr
      have h16 : 1600 * |θ₁ - θ₂| ≤ 1600 * max |r₁ - r₂| |θ₁ - θ₂| := by gcongr
      linarith
    calc (1 / 42 : ℝ) * |(q r₁ * Real.cos (4 * θ₁) - q r₂ * Real.cos (4 * θ₂)) + (s r₁ - s r₂)|
        ≤ (1 / 42 : ℝ) * (|q r₁ * Real.cos (4 * θ₁) - q r₂ * Real.cos (4 * θ₂)| + |s r₁ - s r₂|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
      _ ≤ (1 / 42 : ℝ) * (6900 * max |r₁ - r₂| |θ₁ - θ₂|) := by gcongr
      _ ≤ 300 * max |r₁ - r₂| |θ₁ - θ₂| := by nlinarith [hmax0]
  have hw_diff : |w r₁ - w r₂| ≤ 12 * |r₁ - r₂| := by
    rw [show w r₁ - w r₂ = (1 / 7) * (r₁ ^ 4 - r₂ ^ 4) - (1 / 3) * (r₁ ^ 2 - r₂ ^ 2) by
      simp [w]; ring]
    calc |(1 / 7) * (r₁ ^ 4 - r₂ ^ 4) - (1 / 3) * (r₁ ^ 2 - r₂ ^ 2)|
        ≤ (1 / 7) * |r₁ ^ 4 - r₂ ^ 4| + (1 / 3) * |r₁ ^ 2 - r₂ ^ 2| :=
          (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul]; norm_num)
      _ ≤ (1 / 7) * (64 * |r₁ - r₂|) + (1 / 3) * (8 * |r₁ - r₂|) := by gcongr
      _ ≤ 12 * |r₁ - r₂| := by nlinarith [abs_nonneg (r₁ - r₂)]
  have hw₂ : |w r₂| ≤ 4 := by
    calc |w r₂| ≤ |r₂ ^ 4 / 7| + |r₂ ^ 2 / 3| := abs_sub _ _
      _ = r₂ ^ 4 / 7 + r₂ ^ 2 / 3 := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      _ ≤ 4 := by linarith
  have hT_diff : |globalForsakenThetaDot r₁ θ₁ - globalForsakenThetaDot r₂ θ₂| ≤
      60 * max |r₁ - r₂| |θ₁ - θ₂| := by
    rw [hfacT, hfacT, show 1 + w r₁ * Real.sin (4 * θ₁) - (1 + w r₂ * Real.sin (4 * θ₂)) =
      w r₁ * Real.sin (4 * θ₁) - w r₂ * Real.sin (4 * θ₂) by ring]
    have hm := abs_sub_mul_le (w r₁) (w r₂) (Real.sin (4 * θ₁)) (Real.sin (4 * θ₂))
    have hmul1 : |Real.sin (4 * θ₁)| * |w r₁ - w r₂| ≤ 1 * (12 * |r₁ - r₂|) :=
      mul_le_mul (Real.abs_sin_le_one _) hw_diff (abs_nonneg _) zero_le_one
    have hmul2 : |w r₂| * |Real.sin (4 * θ₁) - Real.sin (4 * θ₂)| ≤ 4 * (4 * |θ₁ - θ₂|) :=
      mul_le_mul hw₂ hsin (abs_nonneg _) (by norm_num)
    calc |w r₁ * Real.sin (4 * θ₁) - w r₂ * Real.sin (4 * θ₂)|
        ≤ 12 * |r₁ - r₂| + 16 * |θ₁ - θ₂| := by linarith
      _ ≤ 12 * max |r₁ - r₂| |θ₁ - θ₂| + 16 * max |r₁ - r₂| |θ₁ - θ₂| := by gcongr
      _ ≤ 60 * max |r₁ - r₂| |θ₁ - θ₂| := by linarith [hmax0]
  exact ⟨hR₂, hR_diff, hT_diff⟩

/-- `gfPolarVec` is globally Lipschitz on `ℝ × ℝ`. -/
theorem gfPolarVec_lipschitzWith : LipschitzWith 1200000 gfPolarVec := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  have h₁ : 0 ≤ clampR p.1 := inv_sqrt_two_pos.le.trans (inv_sqrt_two_le_clampR p.1)
  have h₂ : 0 ≤ clampR q.1 := inv_sqrt_two_pos.le.trans (inv_sqrt_two_le_clampR q.1)
  have h₁2 := clampR_le_two p.1; have h₂2 := clampR_le_two q.1
  have hb₁ := globalForsakenThetaDot_ge h₁ h₁2 p.2
  have hb₂ := globalForsakenThetaDot_ge h₂ h₂2 q.2
  have hb₂_le : |globalForsakenThetaDot (clampR q.1) q.2| ≤ 2 := by
    rw [abs_of_pos (by linarith)]; exact globalForsakenThetaDot_le_two h₂ h₂2 q.2
  obtain ⟨ha₂_le, ha_diff, hb_diff⟩ := gfPolar_bounds_and_lip (θ₁ := p.2) (θ₂ := q.2) h₁ h₁2 h₂ h₂2
  have hmax : max |clampR p.1 - clampR q.1| |p.2 - q.2| ≤ dist p q :=
    max_le ((abs_clampR_sub_le p.1 q.1).trans
      (by simpa [Real.dist_eq] using Prod.dist_eq (x := p) (y := q) ▸ le_max_left _ _))
      (by simpa [Real.dist_eq] using Prod.dist_eq (x := p) (y := q) ▸ le_max_right _ _)
  have hdiv : |gfPolarSlope (clampR p.1) p.2 - gfPolarSlope (clampR q.1) q.2| ≤
      1200000 * dist p q := by
    rw [gfPolarSlope_def, gfPolarSlope_def]
    set a₁ := globalForsakenRDot (clampR p.1) p.2; set a₂ := globalForsakenRDot (clampR q.1) q.2
    set b₁ := globalForsakenThetaDot (clampR p.1) p.2
    set b₂ := globalForsakenThetaDot (clampR q.1) q.2
    have hprod_pos : 0 < b₁ * b₂ := by positivity
    have hprod_ge : (1 / 441 : ℝ) ≤ b₁ * b₂ := by nlinarith
    have hid : a₁ / b₁ - a₂ / b₂ = (b₂ * (a₁ - a₂) - a₂ * (b₁ - b₂)) / (b₁ * b₂) := by
      field_simp [(by linarith : b₁ ≠ 0), (by linarith : b₂ ≠ 0)]; ring
    rw [hid, abs_div, abs_of_pos hprod_pos, div_le_iff₀ hprod_pos]
    have hnum : |b₂ * (a₁ - a₂) - a₂ * (b₁ - b₂)| ≤ |b₂| * |a₁ - a₂| + |a₂| * |b₁ - b₂| :=
      (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul])
    have hnum2 : |b₂| * |a₁ - a₂| + |a₂| * |b₁ - b₂| ≤ 2520 * dist p q := by
      calc |b₂| * |a₁ - a₂| + |a₂| * |b₁ - b₂|
          ≤ 2 * (300 * max |clampR p.1 - clampR q.1| |p.2 - q.2|) +
              32 * (60 * max |clampR p.1 - clampR q.1| |p.2 - q.2|) := by gcongr
        _ ≤ 2520 * dist p q := by linarith
    have hdist0 : 0 ≤ dist p q := dist_nonneg
    nlinarith
  have hdist_eq : dist (gfPolarVec p) (gfPolarVec q) =
      |gfPolarSlope (clampR p.1) p.2 - gfPolarSlope (clampR q.1) q.2| := by
    rw [Prod.dist_eq, gfPolarVec_def, gfPolarVec_def]; simp [Real.dist_eq]
  rw [hdist_eq]; simpa using hdiv

/-! ### Global Polar Flow and Poincaré Return Maps -/

/-- Global angular-parameterized radial solution `r(θ)` starting at `(r₀, 0)`. -/
noncomputable def gfPolarSol (r₀ θ : ℝ) : ℝ :=
  (ODE.globalSolution gfPolarVec gfPolarVec_lipschitzWith (r₀, 0) θ).1

theorem gfPolarSol_def (r₀ θ : ℝ) :
    gfPolarSol r₀ θ = (ODE.globalSolution gfPolarVec gfPolarVec_lipschitzWith (r₀, 0) θ).1 := rfl

/-- Forward Poincaré return map `r₀ ↦ gfPolarSol r₀ (2 * π)`. -/
noncomputable def gfPolarReturn (r₀ : ℝ) : ℝ := gfPolarSol r₀ (2 * Real.pi)

theorem gfPolarReturn_def (r₀ : ℝ) : gfPolarReturn r₀ = gfPolarSol r₀ (2 * Real.pi) := rfl

/-- Backward Poincaré return map `r₀ ↦ gfPolarSol r₀ (-(2 * π))`. -/
noncomputable def gfPolarBackReturn (r₀ : ℝ) : ℝ := gfPolarSol r₀ (-(2 * Real.pi))

theorem gfPolarBackReturn_def (r₀ : ℝ) :
    gfPolarBackReturn r₀ = gfPolarSol r₀ (-(2 * Real.pi)) := rfl

private lemma gfPolarFull_snd (r₀ θ : ℝ) :
    (ODE.globalSolution gfPolarVec gfPolarVec_lipschitzWith (r₀, 0) θ).2 = θ := by
  let g : ℝ → ℝ := fun s ↦ (ODE.globalSolution gfPolarVec gfPolarVec_lipschitzWith (r₀, 0) s).2 - s
  have hg : ∀ s, HasDerivAt g 0 s := fun s ↦ by
    have hsnd : HasDerivAt
        (fun u ↦ (ODE.globalSolution gfPolarVec gfPolarVec_lipschitzWith (r₀, 0) u).2) 1 s := by
      have hsol := ODE.hasDerivAt_globalSolution gfPolarVec gfPolarVec_lipschitzWith (r₀, 0) s
      refine ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hsol).congr_deriv ?_
      simp [gfPolarVec_def]
    exact (hsnd.sub (hasDerivAt_id s)).congr_deriv (sub_self 1)
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt)
    (fun s ↦ (hg s).deriv) θ 0
  linarith [hconst, show g 0 = 0 by simp [g]]

@[simp] theorem gfPolarSol_zero (r₀ : ℝ) : gfPolarSol r₀ 0 = r₀ := by simp [gfPolarSol_def]

/-- `gfPolarSol r₀` solves the clamped polar slope ODE at every angle `θ`. -/
theorem hasDerivAt_gfPolarSol (r₀ θ : ℝ) :
    HasDerivAt (gfPolarSol r₀) (gfPolarSlope (clampR (gfPolarSol r₀ θ)) θ) θ := by
  have hsol := ODE.hasDerivAt_globalSolution gfPolarVec gfPolarVec_lipschitzWith (r₀, 0) θ
  refine ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt θ hsol).congr_deriv ?_
  simp [gfPolarSol_def, gfPolarVec_def, gfPolarFull_snd]

/-- Joint continuity of `(r₀, θ) ↦ gfPolarSol r₀ θ`. -/
theorem continuous_gfPolarSol : Continuous (fun p : ℝ × ℝ ↦ gfPolarSol p.1 p.2) :=
  continuous_fst.comp ((ODE.continuous_globalSolution gfPolarVec gfPolarVec_lipschitzWith).comp
    (continuous_snd.prodMk (continuous_fst.prodMk continuous_const)))

/-- Flow shift by an integer multiple of $2\pi$ for `gfPolarSol`. -/
theorem gfPolarSol_add_int_two_pi (r₀ θ : ℝ) (k : ℤ) :
    gfPolarSol r₀ (k * (2 * Real.pi) + θ) = gfPolarSol (gfPolarSol r₀ (k * (2 * Real.pi))) θ := by
  let x₁ : ℝ × ℝ := (gfPolarSol r₀ (k * (2 * Real.pi)), k * (2 * Real.pi))
  have hx₁ : ODE.globalSolution gfPolarVec gfPolarVec_lipschitzWith (r₀, 0) (k * (2 * Real.pi)) =
      x₁ := Prod.ext rfl (gfPolarFull_snd r₀ (k * (2 * Real.pi)))
  let η : ℝ → ℝ × ℝ := fun s ↦
    (gfPolarSol (gfPolarSol r₀ (k * (2 * Real.pi))) s, k * (2 * Real.pi) + s)
  have hη : ∀ s, HasDerivAt η (gfPolarVec (η s)) s := fun s ↦ by
    have h1 := (hasDerivAt_gfPolarSol (gfPolarSol r₀ (k * (2 * Real.pi))) s).smul_const
      ((1 : ℝ), (0 : ℝ))
    have h2 := ((hasDerivAt_id s).const_add ((k : ℝ) * (2 * Real.pi))).smul_const
      ((0 : ℝ), (1 : ℝ))
    refine ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
      ext <;> simp [η])).congr_deriv ?_
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_one, mul_zero, add_zero, zero_add, gfPolarVec_def, η]
    rw [show (k : ℝ) * (2 * Real.pi) + s = s + (k : ℝ) * (2 * Real.pi) by ring,
      gfPolarSlope_add_int_two_pi]
  have heq := ODE.eq_globalSolution gfPolarVec gfPolarVec_lipschitzWith hη
  have hη0 : η 0 = x₁ := by simp [η, x₁]
  have hadd := ODE.globalSolution_add gfPolarVec gfPolarVec_lipschitzWith (r₀, 0)
    (k * (2 * Real.pi)) θ
  have hres : ODE.globalSolution gfPolarVec gfPolarVec_lipschitzWith (r₀, 0)
      (k * (2 * Real.pi) + θ) = η θ := by rw [hadd, hx₁, ← hη0, ← heq]
  exact (congrArg Prod.fst hres).trans rfl

/-- Flow shift by $+2\pi$. -/
theorem gfPolarSol_add_two_pi (r₀ θ : ℝ) :
    gfPolarSol r₀ (θ + 2 * Real.pi) = gfPolarSol (gfPolarReturn r₀) θ := by
  simpa [gfPolarReturn_def, add_comm] using gfPolarSol_add_int_two_pi r₀ θ 1

/-- Flow shift by $-2\pi$. -/
theorem gfPolarSol_sub_two_pi (r₀ θ : ℝ) :
    gfPolarSol r₀ (θ - 2 * Real.pi) = gfPolarSol (gfPolarBackReturn r₀) θ := by
  simpa [gfPolarBackReturn_def, sub_eq_neg_add] using gfPolarSol_add_int_two_pi r₀ θ (-1)

@[simp] theorem gfPolarBackReturn_gfPolarReturn (r₀ : ℝ) :
    gfPolarBackReturn (gfPolarReturn r₀) = r₀ := by
  rw [gfPolarBackReturn_def, ← gfPolarSol_add_two_pi, neg_add_cancel, gfPolarSol_zero]

@[simp] theorem gfPolarReturn_gfPolarBackReturn (r₀ : ℝ) :
    gfPolarReturn (gfPolarBackReturn r₀) = r₀ := by
  rw [gfPolarReturn_def, ← gfPolarSol_sub_two_pi, sub_self, gfPolarSol_zero]

/-- Forward iteration identity
`gfPolarSol r₀ (n * (2 * π) + θ) = gfPolarSol (gfPolarReturn^[n] r₀) θ`. -/
theorem gfPolarSol_add_nat_two_pi (r₀ θ : ℝ) (n : ℕ) :
    gfPolarSol r₀ (n * (2 * Real.pi) + θ) = gfPolarSol (gfPolarReturn^[n] r₀) θ := by
  induction n generalizing θ with
  | zero => simp
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) + θ =
        (n : ℝ) * (2 * Real.pi) + (θ + 2 * Real.pi) by push_cast; ring,
      ih (θ + 2 * Real.pi), gfPolarSol_add_two_pi, Function.iterate_succ_apply']

/-- Backward iteration identity
`gfPolarSol r₀ (-(n * (2 * π)) + θ) = gfPolarSol (gfPolarBackReturn^[n] r₀) θ`. -/
theorem gfPolarSol_sub_nat_two_pi (r₀ θ : ℝ) (n : ℕ) :
    gfPolarSol r₀ (-(n * (2 * Real.pi)) + θ) = gfPolarSol (gfPolarBackReturn^[n] r₀) θ := by
  induction n generalizing θ with
  | zero => simp
  | succ n ih =>
    rw [show -(((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) + θ =
        -((n : ℝ) * (2 * Real.pi)) + (θ - 2 * Real.pi) by push_cast; ring,
      ih (θ - 2 * Real.pi), gfPolarSol_sub_two_pi, Function.iterate_succ_apply']

/-- Strict monotonicity of `r₀ ↦ gfPolarSol r₀ θ` for every angle `θ`. -/
theorem gfPolarSol_strictMono {r₁ r₂ : ℝ} (h : r₁ < r₂) (θ : ℝ) :
    gfPolarSol r₁ θ < gfPolarSol r₂ θ := by
  by_contra hle; rw [not_lt] at hle
  let d : ℝ → ℝ := fun s ↦ gfPolarSol r₂ s - gfPolarSol r₁ s
  have hd_cont : Continuous d :=
    (continuous_gfPolarSol.comp (continuous_const.prodMk continuous_id)).sub
      (continuous_gfPolarSol.comp (continuous_const.prodMk continuous_id))
  have hd0 : 0 < d 0 := by simp [d, h]
  have hex : ∃ θ₀, d θ₀ = 0 := by
    rcases le_total 0 θ with h0θ | hθ0
    · exact (intermediate_value_Icc' h0θ hd_cont.continuousOn ⟨sub_nonpos.mpr hle, hd0.le⟩).imp
        fun _ hx ↦ hx.2
    · exact (intermediate_value_Icc hθ0 hd_cont.continuousOn ⟨sub_nonpos.mpr hle, hd0.le⟩).imp
        fun _ hx ↦ hx.2
  obtain ⟨θ₀, hθ₀⟩ := hex
  have hpt : ODE.globalSolution gfPolarVec gfPolarVec_lipschitzWith (r₁, 0) θ₀ =
      ODE.globalSolution gfPolarVec gfPolarVec_lipschitzWith (r₂, 0) θ₀ :=
    Prod.ext (sub_eq_zero.mp hθ₀).symm (by rw [gfPolarFull_snd, gfPolarFull_snd])
  have heq0 : ODE.globalSolution gfPolarVec gfPolarVec_lipschitzWith (r₁, 0) 0 =
      ODE.globalSolution gfPolarVec gfPolarVec_lipschitzWith (r₂, 0) 0 := by
    calc ODE.globalSolution gfPolarVec gfPolarVec_lipschitzWith (r₁, 0) 0
        = ODE.globalSolution gfPolarVec gfPolarVec_lipschitzWith (r₁, 0) (θ₀ + -θ₀) := by
          rw [add_neg_cancel]
      _ = ODE.globalSolution gfPolarVec gfPolarVec_lipschitzWith
            (ODE.globalSolution gfPolarVec gfPolarVec_lipschitzWith (r₁, 0) θ₀) (-θ₀) :=
          ODE.globalSolution_add _ _ _ _ _
      _ = ODE.globalSolution gfPolarVec gfPolarVec_lipschitzWith
            (ODE.globalSolution gfPolarVec gfPolarVec_lipschitzWith (r₂, 0) θ₀) (-θ₀) := by rw [hpt]
      _ = ODE.globalSolution gfPolarVec gfPolarVec_lipschitzWith (r₂, 0) (θ₀ + -θ₀) :=
          (ODE.globalSolution_add _ _ _ _ _).symm
      _ = ODE.globalSolution gfPolarVec gfPolarVec_lipschitzWith (r₂, 0) 0 := by rw [add_neg_cancel]
  exact h.ne (by simpa using congrArg Prod.fst heq0)

/-- Strict monotonicity of `gfPolarReturn`. -/
theorem strictMono_gfPolarReturn : StrictMono gfPolarReturn :=
  fun _ _ h ↦ gfPolarSol_strictMono h (2 * Real.pi)

/-- Strict monotonicity of `gfPolarBackReturn`. -/
theorem strictMono_gfPolarBackReturn : StrictMono gfPolarBackReturn :=
  fun _ _ h ↦ gfPolarSol_strictMono h (-(2 * Real.pi))

/-- Continuous dependence of `gfPolarSol` on initial radius `r₀`. -/
theorem abs_gfPolarSol_sub_le (r₁ r₂ θ : ℝ) :
    |gfPolarSol r₁ θ - gfPolarSol r₂ θ| ≤ |r₁ - r₂| * Real.exp (1200000 * |θ|) := by
  have h := ODE.dist_globalSolution_le gfPolarVec gfPolarVec_lipschitzWith (r₁, 0) (r₂, 0) θ
  have hdist_r : dist (r₁, (0 : ℝ)) (r₂, (0 : ℝ)) = |r₁ - r₂| := by
    simp [Prod.dist_eq, Real.dist_eq]
  have hdist_sol : |gfPolarSol r₁ θ - gfPolarSol r₂ θ| ≤
      dist (ODE.globalSolution gfPolarVec gfPolarVec_lipschitzWith (r₁, 0) θ)
        (ODE.globalSolution gfPolarVec gfPolarVec_lipschitzWith (r₂, 0) θ) := by
    simpa [Real.dist_eq, gfPolarSol_def] using
      Prod.dist_eq (x := ODE.globalSolution gfPolarVec gfPolarVec_lipschitzWith (r₁, 0) θ)
        (y := ODE.globalSolution gfPolarVec gfPolarVec_lipschitzWith (r₂, 0) θ) ▸ le_max_left _ _
  rw [hdist_r] at h; exact hdist_sol.trans (by simpa using h)

/-! ### Barrier Bounds, Monotone Poincaré Iteration, and Fixed Points -/

private lemma strict_barrier_of_nonneg_deriv_pos {u : ℝ → ℝ} {u' θ : ℝ} (hθ : 0 < θ)
    (hu : HasDerivAt u u' θ) (hu' : 0 < u') (hge : ∀ s ≥ 0, u θ ≤ u s) : False := by
  have hlt : Tendsto (slope u θ) (𝓝[<] θ) (𝓝 u') :=
    (hasDerivAt_iff_tendsto_slope.mp hu).mono_left (nhdsWithin_mono θ fun _ hx ↦ ne_of_lt hx)
  have hIoo : ∀ᶠ s in 𝓝[<] θ, s ∈ Ioo 0 θ := Ioo_mem_nhdsLT hθ
  obtain ⟨s, hsIoo, hsl⟩ := (hIoo.and (hlt.eventually (Ioi_mem_nhds hu'))).exists
  rw [slope_def_field] at hsl; have hsub : s - θ < 0 := sub_neg.mpr hsIoo.2
  have hus : u s < u θ := by
    nlinarith [mul_neg_of_pos_of_neg hsl hsub,
      show (u s - u θ) / (s - θ) * (s - θ) = u s - u θ by field_simp [hsub.ne]]
  exact (not_le_of_gt hus) (hge s hsIoo.1.le)

private lemma gfPolarSol_barrier_fwd {c σ : ℝ} (hc1 : 1 / Real.sqrt 2 ≤ c) (hc2 : c ≤ 2)
    (hσ : ∀ θ, 0 < σ * gfPolarSlope c θ) :
    (∀ θ ≥ 0, 0 ≤ σ * (gfPolarSol c θ - c)) ∧ (∀ θ > 0, 0 < σ * (gfPolarSol c θ - c)) := by
  let f : ℝ → ℝ := fun s ↦ -σ * (gfPolarSol c s - c)
  have hle : ∀ θ ≥ 0, f θ ≤ 0 := fun θ hθ ↦ by
    have hcont : ContinuousOn f (Icc 0 θ) :=
      (((continuous_gfPolarSol.comp (continuous_const.prodMk continuous_id)).sub
        continuous_const).const_smul (-σ)).continuousOn
    have hdrv : ∀ s ∈ Ico 0 θ,
        HasDerivWithinAt f (-σ * gfPolarSlope (clampR (gfPolarSol c s)) s) (Ici s) s :=
      fun s _ ↦ ((hasDerivAt_gfPolarSol c s).sub_const c).const_mul (-σ) |>.hasDerivWithinAt
    exact image_le_of_deriv_right_lt_deriv_boundary hcont hdrv
      (by simp [f]) (fun s ↦ hasDerivAt_const s 0) (fun s _ heq ↦ by
        have hcs : gfPolarSol c s = c := by
          have : -σ ≠ 0 := fun h0 ↦ by have := hσ s; rw [neg_eq_zero.mp h0] at this; simp at this
          exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left this)
        rw [hcs, clampR_eq_self hc1 hc2]; linarith [hσ s]) (right_mem_Icc.mpr hθ)
  refine ⟨fun θ hθ ↦ by linarith [hle θ hθ], fun θ hθ ↦ lt_of_le_of_ne
    (by linarith [hle θ hθ.le]) fun heq ↦ ?_⟩
  have hσne : σ ≠ 0 := fun h0 ↦ by have := hσ θ; simp [h0] at this
  have hcs : gfPolarSol c θ = c := sub_eq_zero.mp ((mul_eq_zero.mp heq.symm).resolve_left hσne)
  have hdrv : HasDerivAt (fun s ↦ σ * (gfPolarSol c s - c)) (σ * gfPolarSlope c θ) θ := by
    convert ((hasDerivAt_gfPolarSol c θ).sub_const c).const_mul σ using 1
    rw [hcs, clampR_eq_self hc1 hc2]
  exact strict_barrier_of_nonneg_deriv_pos hθ hdrv (hσ θ) fun s hs ↦ by
    rw [hcs, sub_self, mul_zero]; linarith [hle s hs]

private lemma gfPolarSol_barrier_bwd {c σ : ℝ} (hc1 : 1 / Real.sqrt 2 ≤ c) (hc2 : c ≤ 2)
    (hσ : ∀ θ, 0 < -σ * gfPolarSlope c θ) :
    (∀ θ ≤ 0, 0 ≤ σ * (gfPolarSol c θ - c)) ∧ (∀ θ < 0, 0 < σ * (gfPolarSol c θ - c)) := by
  let g : ℝ → ℝ := fun s ↦ σ * (gfPolarSol c (-s) - c)
  have hg_drv : ∀ s, HasDerivAt g (-σ * gfPolarSlope (clampR (gfPolarSol c (-s))) (-s)) s :=
    fun s ↦ (((((hasDerivAt_gfPolarSol c (-s)).comp s (hasDerivAt_neg s)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).sub_const c).const_mul σ).congr_deriv (by ring)
  have hge : ∀ s ≥ 0, 0 ≤ g s := fun s hs ↦ by
    have hcont : ContinuousOn (fun u ↦ -g u) (Icc 0 s) :=
      (((continuous_gfPolarSol.comp (continuous_const.prodMk continuous_neg)).sub
        continuous_const).const_smul σ).neg.continuousOn
    have hbd := image_le_of_deriv_right_lt_deriv_boundary hcont
      (fun u _ ↦ (hg_drv u).neg.hasDerivWithinAt) (by simp [g])
      (fun u ↦ hasDerivAt_const u 0) (fun u _ heq ↦ by
        have hσne : σ ≠ 0 := fun h0 ↦ by have := hσ (-u); simp [h0] at this
        have hgu : gfPolarSol c (-u) = c :=
          sub_eq_zero.mp ((mul_eq_zero.mp (neg_eq_zero.mp heq)).resolve_left hσne)
        rw [hgu, clampR_eq_self hc1 hc2]; linarith [hσ (-u)]) (right_mem_Icc.mpr hs)
    linarith
  refine ⟨fun θ hθ ↦ by simpa [g] using hge (-θ) (neg_nonneg.mpr hθ), fun θ hθ ↦ lt_of_le_of_ne
    (by simpa [g] using hge (-θ) (neg_nonneg.mpr hθ.le)) fun heq ↦ ?_⟩
  have hσne : σ ≠ 0 := fun h0 ↦ by have := hσ θ; simp [h0] at this
  have hcs : gfPolarSol c θ = c := sub_eq_zero.mp ((mul_eq_zero.mp heq.symm).resolve_left hσne)
  have hdrv := hg_drv (-θ)
  rw [neg_neg, hcs, clampR_eq_self hc1 hc2] at hdrv
  exact strict_barrier_of_nonneg_deriv_pos (neg_pos.mpr hθ) hdrv (hσ θ) fun s hs ↦ by
    change g (-θ) ≤ g s; simpa [g, hcs] using hge s hs

private lemma gfPolarSlope_sqrt_three_halves_pos (θ : ℝ) :
    0 < gfPolarSlope (Real.sqrt (3 / 2)) θ :=
  div_pos (globalForsakenRDot_sqrt_three_halves_pos θ)
    (by linarith [globalForsakenThetaDot_ge (Real.sqrt_nonneg _) sqrt_three_halves_lt_two.le θ])

private lemma gfPolarSlope_two_neg (θ : ℝ) : gfPolarSlope 2 θ < 0 :=
  div_neg_of_neg_of_pos (globalForsakenRDot_two_neg θ)
    (by linarith [globalForsakenThetaDot_ge (by norm_num) le_rfl θ])

private lemma gfPolarSlope_inv_sqrt_two_neg (θ : ℝ) : gfPolarSlope (1 / Real.sqrt 2) θ < 0 :=
  div_neg_of_neg_of_pos (globalForsakenRDot_small_neg inv_sqrt_two_pos le_rfl θ)
    (by linarith [globalForsakenThetaDot_ge inv_sqrt_two_pos.le inv_sqrt_two_le_two θ])

/-- Forward barrier at $\sqrt{3 / 2}$. -/
theorem gfPolarSol_sqrt_three_halves_fwd :
    (∀ θ ≥ 0, Real.sqrt (3 / 2) ≤ gfPolarSol (Real.sqrt (3 / 2)) θ) ∧
      Real.sqrt (3 / 2) < gfPolarReturn (Real.sqrt (3 / 2)) := by
  have hb := gfPolarSol_barrier_fwd inv_sqrt_two_lt_sqrt_three_halves.le
    sqrt_three_halves_lt_two.le (σ := 1) (by simpa using gfPolarSlope_sqrt_three_halves_pos)
  exact ⟨fun θ hθ ↦ by linarith [hb.1 θ hθ],
    by rw [gfPolarReturn_def]; linarith [hb.2 (2 * Real.pi) Real.two_pi_pos]⟩

/-- Forward barrier at $2$. -/
theorem gfPolarSol_two_fwd : (∀ θ ≥ 0, gfPolarSol 2 θ ≤ 2) ∧ gfPolarReturn 2 < 2 := by
  have hb := gfPolarSol_barrier_fwd inv_sqrt_two_le_two le_rfl (σ := -1) fun θ ↦ by
    simpa using neg_pos.mpr (gfPolarSlope_two_neg θ)
  exact ⟨fun θ hθ ↦ by linarith [hb.1 θ hθ],
    by rw [gfPolarReturn_def]; linarith [hb.2 (2 * Real.pi) Real.two_pi_pos]⟩

/-- Backward barrier at $1 / \sqrt{2}$. -/
theorem gfPolarSol_inv_sqrt_two_bwd :
    (∀ θ ≤ 0, 1 / Real.sqrt 2 ≤ gfPolarSol (1 / Real.sqrt 2) θ) ∧
      1 / Real.sqrt 2 < gfPolarBackReturn (1 / Real.sqrt 2) := by
  have hb := gfPolarSol_barrier_bwd le_rfl inv_sqrt_two_le_two (σ := 1) fun θ ↦ by
    simpa using neg_pos.mpr (gfPolarSlope_inv_sqrt_two_neg θ)
  refine ⟨fun θ hθ ↦ by linarith [hb.1 θ hθ], ?_⟩
  rw [gfPolarBackReturn_def]; linarith [hb.2 (-(2 * Real.pi)) (neg_lt_zero.mpr Real.two_pi_pos)]

/-- Backward barrier at $\sqrt{3 / 2}$. -/
theorem gfPolarSol_sqrt_three_halves_bwd :
    (∀ θ ≤ 0, gfPolarSol (Real.sqrt (3 / 2)) θ ≤ Real.sqrt (3 / 2)) ∧
      gfPolarBackReturn (Real.sqrt (3 / 2)) < Real.sqrt (3 / 2) := by
  have hb := gfPolarSol_barrier_bwd inv_sqrt_two_lt_sqrt_three_halves.le
    sqrt_three_halves_lt_two.le (σ := -1) fun θ ↦ by
    simpa using gfPolarSlope_sqrt_three_halves_pos θ
  refine ⟨fun θ hθ ↦ by linarith [hb.1 θ hθ], ?_⟩
  rw [gfPolarBackReturn_def]; linarith [hb.2 (-(2 * Real.pi)) (neg_lt_zero.mpr Real.two_pi_pos)]

/-- The trajectory starting at $(\sqrt{3 / 2}, 0)$ stays in $[1 / \sqrt{2}, 2]$ for all angles. -/
theorem gfPolarSol_sqrt_three_halves_mem_Icc (θ : ℝ) :
    gfPolarSol (Real.sqrt (3 / 2)) θ ∈ Set.Icc (1 / Real.sqrt 2) 2 := by
  rcases le_total 0 θ with hθ | hθ
  · exact ⟨inv_sqrt_two_lt_sqrt_three_halves.le.trans (gfPolarSol_sqrt_three_halves_fwd.1 θ hθ),
      (gfPolarSol_strictMono sqrt_three_halves_lt_two θ).le.trans (gfPolarSol_two_fwd.1 θ hθ)⟩
  · exact ⟨(gfPolarSol_inv_sqrt_two_bwd.1 θ hθ).trans
        (gfPolarSol_strictMono inv_sqrt_two_lt_sqrt_three_halves θ).le,
      (gfPolarSol_sqrt_three_halves_bwd.1 θ hθ).trans sqrt_three_halves_lt_two.le⟩

/-- Initial radius at $\theta = 0$ of the innermost attracting limit cycle in
$(\sqrt{3 / 2}, 2)$. -/
noncomputable def rAtt : ℝ := ⨆ n : ℕ, gfPolarReturn^[n] (Real.sqrt (3 / 2))

theorem rAtt_def : rAtt = ⨆ n : ℕ, gfPolarReturn^[n] (Real.sqrt (3 / 2)) := rfl

private lemma gfPolarReturn_iter_mono_and_bound :
    StrictMono (fun n : ℕ ↦ gfPolarReturn^[n] (Real.sqrt (3 / 2))) ∧
      ∀ n : ℕ, gfPolarReturn^[n] (Real.sqrt (3 / 2)) ≤ gfPolarReturn 2 := by
  have ha_step : ∀ n : ℕ,
      gfPolarReturn^[n] (Real.sqrt (3 / 2)) < gfPolarReturn^[n + 1] (Real.sqrt (3 / 2)) :=
    fun n ↦ by
      induction n with
      | zero => exact gfPolarSol_sqrt_three_halves_fwd.2
      | succ n ih =>
        simp only [Function.iterate_succ_apply'] at ih ⊢
        exact strictMono_gfPolarReturn ih
  have ha_lt_two : ∀ n : ℕ, gfPolarReturn^[n] (Real.sqrt (3 / 2)) < 2 := fun n ↦ by
    induction n with
    | zero => exact sqrt_three_halves_lt_two
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (strictMono_gfPolarReturn ih).trans gfPolarSol_two_fwd.2
  have ha_le : ∀ n : ℕ, gfPolarReturn^[n] (Real.sqrt (3 / 2)) ≤ gfPolarReturn 2 := fun n ↦ by
    cases n with
    | zero => exact (gfPolarSol_sqrt_three_halves_fwd.2.trans
        (strictMono_gfPolarReturn sqrt_three_halves_lt_two)).le
    | succ n => rw [Function.iterate_succ_apply']; exact (strictMono_gfPolarReturn (ha_lt_two n)).le
  exact ⟨strictMono_nat_of_lt_succ ha_step, ha_le⟩

/-- `rAtt` satisfies $\sqrt{3 / 2} < \mathrm{rAtt}$. -/
theorem rAtt_gt : Real.sqrt (3 / 2) < rAtt :=
  lt_of_lt_of_le (by simpa using gfPolarSol_sqrt_three_halves_fwd.2)
    (le_ciSup ⟨gfPolarReturn 2, Set.forall_mem_range.mpr gfPolarReturn_iter_mono_and_bound.2⟩ 1)

/-- `rAtt` satisfies $\mathrm{rAtt} < 2$. -/
theorem rAtt_lt : rAtt < 2 :=
  (ciSup_le gfPolarReturn_iter_mono_and_bound.2).trans_lt gfPolarSol_two_fwd.2

/-- `rAtt` is a fixed point of `gfPolarReturn`. -/
@[simp]
theorem gfPolarReturn_rAtt : gfPolarReturn rAtt = rAtt := by
  obtain ⟨hstrict, hbd⟩ := gfPolarReturn_iter_mono_and_bound
  have htend : Tendsto (fun n : ℕ ↦ gfPolarReturn^[n] (Real.sqrt (3 / 2))) atTop (𝓝 rAtt) :=
    tendsto_atTop_ciSup hstrict.monotone ⟨gfPolarReturn 2, Set.forall_mem_range.mpr hbd⟩
  have h1 := htend.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n : ℕ ↦ gfPolarReturn^[n + 1] (Real.sqrt (3 / 2)))
      atTop (𝓝 (gfPolarReturn rAtt)) := by
    simp only [Function.iterate_succ_apply']
    exact ((continuous_gfPolarSol.comp (continuous_id.prodMk continuous_const)).tendsto rAtt).comp
      htend
  exact tendsto_nhds_unique h2 h1

private lemma gfPolarSol_int_two_pi_of_fixed {r₀ : ℝ} (hfix : gfPolarReturn r₀ = r₀)
    (θ : ℝ) (k : ℤ) : gfPolarSol r₀ (θ + k * (2 * Real.pi)) = gfPolarSol r₀ θ := by
  have hfwd : ∀ n : ℕ, gfPolarSol r₀ (θ + n * (2 * Real.pi)) = gfPolarSol r₀ θ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show θ + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (θ + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi by push_cast; ring,
        gfPolarSol_add_two_pi, hfix, ih]
  have hbwd : ∀ n : ℕ, gfPolarSol r₀ (θ - n * (2 * Real.pi)) = gfPolarSol r₀ θ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hbfix : gfPolarBackReturn r₀ = r₀ := by
        nth_rw 1 [← hfix]; exact gfPolarBackReturn_gfPolarReturn r₀
      rw [show θ - ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (θ - (n : ℝ) * (2 * Real.pi)) - 2 * Real.pi by push_cast; ring,
        gfPolarSol_sub_two_pi, hbfix, ih]
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using hfwd n
  · simpa [sub_eq_add_neg] using hbwd n

/-- Integer-$2\pi$ periodicity of `gfPolarSol rAtt`. -/
theorem gfPolarSol_rAtt_add_int_two_pi (θ : ℝ) (k : ℤ) :
    gfPolarSol rAtt (θ + k * (2 * Real.pi)) = gfPolarSol rAtt θ :=
  gfPolarSol_int_two_pi_of_fixed gfPolarReturn_rAtt θ k

/-- Global annular containment $\sqrt{3 / 2} < \mathrm{gfPolarSol}(\mathrm{rAtt}, \theta) < 2$. -/
theorem gfPolarSol_rAtt_mem_Ioo (θ : ℝ) :
    Real.sqrt (3 / 2) < gfPolarSol rAtt θ ∧ gfPolarSol rAtt θ < 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((-θ) / (2 * Real.pi))
  have hpos : 0 ≤ θ + (n : ℝ) * (2 * Real.pi) := by
    have h1 := mul_lt_mul_of_pos_right hn Real.two_pi_pos
    rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at h1; linarith
  rw [← gfPolarSol_rAtt_add_int_two_pi θ n, Int.cast_natCast]
  exact ⟨(gfPolarSol_sqrt_three_halves_fwd.1 _ hpos).trans_lt (gfPolarSol_strictMono rAtt_gt _),
    (gfPolarSol_strictMono rAtt_lt _).trans_le (gfPolarSol_two_fwd.1 _ hpos)⟩

/-- Initial radius at $\theta = 0$ of the outermost repelling limit cycle in
$(1 / \sqrt{2}, \sqrt{3 / 2})$. -/
noncomputable def rRep : ℝ := ⨅ n : ℕ, gfPolarBackReturn^[n] (Real.sqrt (3 / 2))

theorem rRep_def : rRep = ⨅ n : ℕ, gfPolarBackReturn^[n] (Real.sqrt (3 / 2)) := rfl

private lemma gfPolarBackReturn_iter_anti_and_bound :
    StrictAnti (fun n : ℕ ↦ gfPolarBackReturn^[n] (Real.sqrt (3 / 2))) ∧
      ∀ n : ℕ, gfPolarBackReturn (1 / Real.sqrt 2) ≤ gfPolarBackReturn^[n] (Real.sqrt (3 / 2)) := by
  have hb_step : ∀ n : ℕ,
      gfPolarBackReturn^[n + 1] (Real.sqrt (3 / 2)) < gfPolarBackReturn^[n] (Real.sqrt (3 / 2)) :=
    fun n ↦ by
      induction n with
      | zero => exact gfPolarSol_sqrt_three_halves_bwd.2
      | succ n ih =>
        simp only [Function.iterate_succ_apply'] at ih ⊢; exact strictMono_gfPolarBackReturn ih
  have hb_gt : ∀ n : ℕ, 1 / Real.sqrt 2 < gfPolarBackReturn^[n] (Real.sqrt (3 / 2)) := fun n ↦ by
    induction n with
    | zero => exact inv_sqrt_two_lt_sqrt_three_halves
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact gfPolarSol_inv_sqrt_two_bwd.2.trans (strictMono_gfPolarBackReturn ih)
  have hb_ge : ∀ n : ℕ,
      gfPolarBackReturn (1 / Real.sqrt 2) ≤ gfPolarBackReturn^[n] (Real.sqrt (3 / 2)) := fun n ↦ by
    cases n with
    | zero => exact ((strictMono_gfPolarBackReturn inv_sqrt_two_lt_sqrt_three_halves).trans
        gfPolarSol_sqrt_three_halves_bwd.2).le
    | succ n => rw [Function.iterate_succ_apply']; exact (strictMono_gfPolarBackReturn (hb_gt n)).le
  exact ⟨strictAnti_nat_of_succ_lt hb_step, hb_ge⟩

/-- `rRep` satisfies $1 / \sqrt{2} < \mathrm{rRep}$. -/
theorem rRep_gt : 1 / Real.sqrt 2 < rRep :=
  gfPolarSol_inv_sqrt_two_bwd.2.trans_le (le_ciInf gfPolarBackReturn_iter_anti_and_bound.2)

/-- `rRep` satisfies $\mathrm{rRep} < \sqrt{3 / 2}$. -/
theorem rRep_lt : rRep < Real.sqrt (3 / 2) :=
  (ciInf_le ⟨gfPolarBackReturn (1 / Real.sqrt 2),
    Set.forall_mem_range.mpr gfPolarBackReturn_iter_anti_and_bound.2⟩ 1).trans_lt
    (by simpa using gfPolarSol_sqrt_three_halves_bwd.2)

/-- `rRep` is a fixed point of `gfPolarBackReturn`. -/
@[simp]
theorem gfPolarBackReturn_rRep : gfPolarBackReturn rRep = rRep := by
  obtain ⟨hanti, hbd⟩ := gfPolarBackReturn_iter_anti_and_bound
  have htend : Tendsto (fun n : ℕ ↦ gfPolarBackReturn^[n] (Real.sqrt (3 / 2))) atTop (𝓝 rRep) :=
    tendsto_atTop_ciInf hanti.antitone ⟨gfPolarBackReturn (1 / Real.sqrt 2),
      Set.forall_mem_range.mpr hbd⟩
  have h1 := htend.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n : ℕ ↦ gfPolarBackReturn^[n + 1] (Real.sqrt (3 / 2)))
      atTop (𝓝 (gfPolarBackReturn rRep)) := by
    simp only [Function.iterate_succ_apply']
    exact ((continuous_gfPolarSol.comp (continuous_id.prodMk continuous_const)).tendsto rRep).comp
      htend
  exact tendsto_nhds_unique h2 h1

/-- `rRep` is a fixed point of `gfPolarReturn`. -/
@[simp]
theorem gfPolarReturn_rRep : gfPolarReturn rRep = rRep := by
  calc gfPolarReturn rRep = gfPolarReturn (gfPolarBackReturn rRep) := by rw [gfPolarBackReturn_rRep]
    _ = rRep := gfPolarReturn_gfPolarBackReturn rRep

/-- Integer-$2\pi$ periodicity of `gfPolarSol rRep`. -/
theorem gfPolarSol_rRep_add_int_two_pi (θ : ℝ) (k : ℤ) :
    gfPolarSol rRep (θ + k * (2 * Real.pi)) = gfPolarSol rRep θ :=
  gfPolarSol_int_two_pi_of_fixed gfPolarReturn_rRep θ k

/-- Global containment
$1 / \sqrt{2} < \mathrm{gfPolarSol}(\mathrm{rRep}, \theta) < \sqrt{3 / 2}$. -/
theorem gfPolarSol_rRep_mem_Ioo (θ : ℝ) :
    1 / Real.sqrt 2 < gfPolarSol rRep θ ∧ gfPolarSol rRep θ < Real.sqrt (3 / 2) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (θ / (2 * Real.pi))
  have hnonpos : θ - (n : ℝ) * (2 * Real.pi) ≤ 0 := by
    have h1 := mul_lt_mul_of_pos_right hn Real.two_pi_pos
    rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at h1; linarith
  rw [← gfPolarSol_rRep_add_int_two_pi θ (-n), show θ + ((-n : ℤ) : ℝ) * (2 * Real.pi) =
    θ - (n : ℝ) * (2 * Real.pi) by push_cast; ring]
  exact ⟨(gfPolarSol_inv_sqrt_two_bwd.1 _ hnonpos).trans_lt (gfPolarSol_strictMono rRep_gt _),
    (gfPolarSol_strictMono rRep_lt _).trans_le (gfPolarSol_sqrt_three_halves_bwd.1 _ hnonpos)⟩

/-- Forward Poincaré iterates from $r_0 \in [\sqrt{3 / 2}, \mathrm{rAtt})$ increase strictly to
`rAtt`. -/
theorem tendsto_iterate_gfPolarReturn_rAtt {r₀ : ℝ}
    (hlo : Real.sqrt (3 / 2) ≤ r₀) (hhi : r₀ < rAtt) :
    r₀ < gfPolarReturn r₀ ∧ Tendsto (fun n : ℕ ↦ gfPolarReturn^[n] r₀) atTop (𝓝 rAtt) := by
  obtain ⟨hstrict, hbd⟩ := gfPolarReturn_iter_mono_and_bound
  have hsup : Tendsto (fun n : ℕ ↦ gfPolarReturn^[n] (Real.sqrt (3 / 2))) atTop (𝓝 rAtt) :=
    tendsto_atTop_ciSup hstrict.monotone ⟨gfPolarReturn 2, Set.forall_mem_range.mpr hbd⟩
  obtain ⟨m, hm⟩ := (hsup.eventually (Ioi_mem_nhds hhi)).exists
  have hmono_iter : ∀ k : ℕ, Monotone (gfPolarReturn^[k]) := fun k ↦ by
    induction k with
    | zero => exact monotone_id
    | succ k ih =>
      intro a b hab; simp only [Function.iterate_succ_apply']
      exact strictMono_gfPolarReturn.monotone (ih hab)
  have hgt : r₀ < gfPolarReturn r₀ := by
    by_contra hle; rw [not_lt] at hle
    have hanti : ∀ k : ℕ, gfPolarReturn^[k] r₀ ≤ r₀ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']; exact (strictMono_gfPolarReturn.monotone ih).trans hle
    linarith [(hmono_iter m hlo).trans (hanti m)]
  refine ⟨hgt, tendsto_of_tendsto_of_tendsto_of_le_of_le hsup (hsup.comp (tendsto_add_atTop_nat m))
    (fun n ↦ hmono_iter n hlo) fun n ↦ ?_⟩
  dsimp only [Function.comp_def]; rw [Function.iterate_add_apply]; exact hmono_iter n hm.le

/-- Backward Poincaré iterates from $r_0 \in (\mathrm{rRep}, \sqrt{3 / 2}]$ decrease strictly to
`rRep`. -/
theorem tendsto_iterate_gfPolarBackReturn_rRep {r₀ : ℝ}
    (hlo : rRep < r₀) (hhi : r₀ ≤ Real.sqrt (3 / 2)) :
    gfPolarBackReturn r₀ < r₀ ∧
      Tendsto (fun n : ℕ ↦ gfPolarBackReturn^[n] r₀) atTop (𝓝 rRep) := by
  obtain ⟨hanti, hbd⟩ := gfPolarBackReturn_iter_anti_and_bound
  have hinf : Tendsto (fun n : ℕ ↦ gfPolarBackReturn^[n] (Real.sqrt (3 / 2))) atTop (𝓝 rRep) :=
    tendsto_atTop_ciInf hanti.antitone ⟨gfPolarBackReturn (1 / Real.sqrt 2),
      Set.forall_mem_range.mpr hbd⟩
  obtain ⟨m, hm⟩ := (hinf.eventually (Iio_mem_nhds hlo)).exists
  have hmono_iter : ∀ k : ℕ, Monotone (gfPolarBackReturn^[k]) := fun k ↦ by
    induction k with
    | zero => exact monotone_id
    | succ k ih =>
      intro a b hab; simp only [Function.iterate_succ_apply']
      exact strictMono_gfPolarBackReturn.monotone (ih hab)
  have hlt : gfPolarBackReturn r₀ < r₀ := by
    by_contra hge; rw [not_lt] at hge
    have hge_iter : ∀ k : ℕ, r₀ ≤ gfPolarBackReturn^[k] r₀ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact hge.trans (strictMono_gfPolarBackReturn.monotone ih)
    linarith [(hge_iter m).trans (hmono_iter m hhi)]
  refine ⟨hlt, tendsto_of_tendsto_of_tendsto_of_le_of_le (hinf.comp (tendsto_add_atTop_nat m)) hinf
    (fun n ↦ ?_) (fun n ↦ hmono_iter n hhi)⟩
  dsimp only [Function.comp_def]; rw [Function.iterate_add_apply]; exact hmono_iter n hm.le


end Papers.arxiv_2302_09831
