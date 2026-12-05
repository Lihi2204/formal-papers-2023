module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Fasondini, J. R. King, J. A. C.
   Weideman, "Complex-plane singularity dynamics for blow up in a nonlinear heat equation:
   analysis and computation", arXiv:2308.03452, https://arxiv.org/abs/2308.03452, DOI:
   https://doi.org/10.1088/1361-6544/ad700b. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03452.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Small-Amplitude Asymptotic Regimes for the Quadratic NLH

Matched asymptotic expansions, rescaled PDE equivalences, Fourier mode ODEs, integration-by-parts
asymptotics, and singularity formulas across all five small-amplitude timescales for
`u_t = u_{xx} + u^2` with `u(x, 0) = ε * cos x`, following `arXiv:2308.03452`.

- **Main declarations**: `smallAmpW0`, `smallAmpW1`, `smallAmpW2`, `smallAmpW_hierarchy`,
  `smallAmpT1_Y_pde_iff`, `smallAmpT1_uY`, `smallAmpT1_uY_match`, `smallAmpT1_large_t_shift`,
  `smallAmpT2_pde_iff`, `smallAmpA1`, `smallAmpA1_ode`, `smallAmpPeakHeight`,
  `smallAmpPeakHeight_min`, `smallAmpI`, `smallAmpA2`, `smallAmpA2_ode_and_ibp`,
  `smallAmpT2_U0_asympt`, `smallAmpT2_U0_pde_iff`, `smallAmpT3A`, `smallAmpT3_A_ode_and_limits`,
  `smallAmpT3_pde_iff`, `smallAmpT3V0`, `smallAmpT3_V0_sol`, `smallAmpT4_pde_iff`,
  `smallAmpT4Uhat0`, `smallAmpT4_uhat0_sol`, `smallAmpT5_blowup_profile`.
- **Source correspondence**: `main_Nonlinearity.tex`
  (`arXiv:2308.03452`), Section 6 (`sec:smallamp`, lines 1024–1217) and Appendix D
  (`sec:appsmallamp`, lines 2244–2629).
- **Source discrepancies**: None.
-/

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory Asymptotics
open scoped Interval Topology
namespace Papers.arxiv_2308_03452

private lemma hasDerivAt_id' (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
private lemma hasDerivAt_exp_neg (s : ℝ) :
    HasDerivAt (fun r ↦ Real.exp (-r)) (-Real.exp (-s)) s :=
  ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id' s).fun_neg).congr_deriv (by ring)
private lemma hasDerivAt_exp_mul (a s : ℝ) :
    HasDerivAt (fun r ↦ Real.exp (a * r)) (a * Real.exp (a * s)) s :=
  ((Real.hasDerivAt_exp (a * s)).comp s ((hasDerivAt_id' s).const_mul a)).congr_deriv (by ring)
private lemma hasDerivAt_exp_div (c a s : ℝ) :
    HasDerivAt (fun r ↦ Real.exp (c * r / a)) ((c / a) * Real.exp (c * s / a)) s := by
  convert hasDerivAt_exp_mul (c / a) s using 3 <;> ring
private lemma deriv2_cos_add (c a k b m x : ℝ) :
    deriv (deriv (fun y ↦ c + a * Real.cos (k * y) + b * Real.cos (m * y))) x =
      -(a * k ^ 2 * Real.cos (k * x) + b * m ^ 2 * Real.cos (m * x)) := by
  have hc (q y : ℝ) := (Real.hasDerivAt_cos (q * y)).comp y ((hasDerivAt_id' y).const_mul q)
  have hs (q y : ℝ) := (Real.hasDerivAt_sin (q * y)).comp y ((hasDerivAt_id' y).const_mul q)
  rw [show deriv (fun y ↦ c + a * Real.cos (k * y) + b * Real.cos (m * y)) = fun y ↦
      -(a * k * Real.sin (k * y) + b * m * Real.sin (m * y)) from funext fun y ↦
    ((((hc k y).const_mul a).const_add c).fun_add ((hc m y).const_mul b)).deriv.trans (by ring)]
  exact ((((hs k x).const_mul (a * k)).fun_add
    ((hs m x).const_mul (b * m))).fun_neg).deriv.trans (by ring)
private lemma hasDerivAt_uncurry_comp {U : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {t g' : ℝ}
    (hU : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ U p.1 p.2) (g t, t)) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ U (g s) s) (g' * deriv (fun Z ↦ U Z t) (g t) + deriv (U (g t)) t) t := by
  have hf := hU.hasFDerivAt
  have hZ := hf.comp_hasDerivAt (g t) ((hasDerivAt_id' (g t)).prodMk (hasDerivAt_const (g t) t))
  have hS := hf.comp_hasDerivAt t ((hasDerivAt_const t (g t)).prodMk (hasDerivAt_id' t))
  have hC := hf.comp_hasDerivAt (f := fun s : ℝ ↦ (g s, s)) t (hg.prodMk (hasDerivAt_id' t))
  dsimp only [Function.comp_def] at hZ hS hC; rw [hZ.deriv, hS.deriv]
  exact hC.congr_deriv (by rw [show (g', (1 : ℝ)) = g' • ((1 : ℝ), 0) + (0, (1 : ℝ)) by
    ext <;> simp, map_add, map_smul, smul_eq_mul])
private lemma deriv2_add_left_eq {f : ℝ → ℝ} {a y : ℝ}
    (hf1 : ∀ᶠ ξ in 𝓝 (a + y), DifferentiableAt ℝ f ξ)
    (hf2 : DifferentiableAt ℝ (deriv f) (a + y)) :
    deriv (fun z ↦ f (a + z)) y = deriv f (a + y) ∧
      deriv (deriv (fun z ↦ f (a + z))) y = deriv (deriv f) (a + y) := by
  have hadd (z : ℝ) : HasDerivAt (fun w ↦ a + w) 1 z :=
    ((hasDerivAt_const z a).fun_add (hasDerivAt_id' z)).congr_deriv (by ring)
  have hev : (fun z ↦ deriv (fun w ↦ f (a + w)) z) =ᶠ[𝓝 y] fun z ↦ deriv f (a + z) :=
    ((by fun_prop : Continuous fun z ↦ a + z).continuousAt.tendsto.eventually hf1).mono
      fun z hz ↦ ((hz.hasDerivAt.comp z (hadd z)).congr_deriv (by ring)).deriv
  exact ⟨hev.self_of_nhds,
    (((hf2.hasDerivAt.comp y (hadd y)).congr_deriv (by ring)).congr_of_eventuallyEq hev).deriv⟩
private lemma imag_axis_shift_pde_iff {u_im : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {t ζ g' : ℝ}
    (hg : HasDerivAt g g' t)
    (hu_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ u_im p.1 p.2) (g t + ζ, t))
    (hu_y : ∀ᶠ w in 𝓝 (g t + ζ), DifferentiableAt ℝ (fun z ↦ u_im z t) w)
    (hu_yy : DifferentiableAt ℝ (fun w ↦ deriv (fun z ↦ u_im z t) w) (g t + ζ)) :
    let U : ℝ → ℝ → ℝ := fun ζ' s ↦ u_im (g s + ζ') s
    deriv (u_im (g t + ζ)) t = -deriv (deriv (fun w ↦ u_im w t)) (g t + ζ) +
        (u_im (g t + ζ) t) ^ 2 ↔
      deriv (U ζ) t - g' * deriv (fun ξ ↦ U ξ t) ζ =
        -deriv (deriv (fun ξ ↦ U ξ t)) ζ + (U ζ t) ^ 2 := by
  obtain ⟨hU1, hU2⟩ := deriv2_add_left_eq (f := fun w ↦ u_im w t) (a := g t) (y := ζ) hu_y hu_yy
  have hUt := hasDerivAt_uncurry_comp (g := fun s ↦ g s + ζ) hu_diff (hg.add_const ζ)
  dsimp only; rw [hUt.deriv, hU1, hU2]; constructor <;> intro h <;> linarith
private lemma integrableOn_exp_div_sub_pow {a T_c T : ℝ} (ha : 0 < a) (hT : T < T_c) (n : ℕ) :
    IntegrableOn (fun s ↦ Real.exp (a * s) / (T_c - s) ^ n) (Iic T) := by
  have hcont : ContinuousOn (fun s ↦ Real.exp (a * s) / (T_c - s) ^ n) (Iic T) := by
    fun_prop (disch := intro s hs; exact pow_ne_zero n (by linarith [mem_Iic.mp hs]))
  refine ((integrableOn_exp_mul_Iic ha T).div_const ((T_c - T) ^ n)).mono'
    (hcont.aestronglyMeasurable measurableSet_Iic) ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le
    (pow_nonneg (by linarith [mem_Iic.mp hs]) n))]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (pow_pos (sub_pos.mpr hT) n)
    (pow_le_pow_left₀ (sub_pos.mpr hT).le (by linarith [mem_Iic.mp hs]) n)

/-! ### 1. Timescale 1 (`t = O(1)`) -/

/-- Leading-order term `w₀(x, t) = exp(-t) * cos x` in the small-amplitude expansion. -/
def smallAmpW0 (x t : ℝ) : ℝ := Real.exp (-t) * Real.cos x
/-- Definitional unfolding of `smallAmpW0`. -/
theorem smallAmpW0_def (x t : ℝ) : smallAmpW0 x t = Real.exp (-t) * Real.cos x := rfl
/-- First-order correction `w₁(x, t)` in the small-amplitude expansion. -/
def smallAmpW1 (x t : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (1 - Real.exp (-2 * t) + (Real.exp (-2 * t) - Real.exp (-4 * t)) * Real.cos (2 * x))
/-- Definitional unfolding of `smallAmpW1`. -/
theorem smallAmpW1_def (x t : ℝ) : smallAmpW1 x t = (1 / 4 : ℝ) *
    (1 - Real.exp (-2 * t) + (Real.exp (-2 * t) - Real.exp (-4 * t)) * Real.cos (2 * x)) := rfl
/-- Second-order correction `w₂(x, t)` in the small-amplitude expansion. -/
def smallAmpW2 (x t : ℝ) : ℝ := (1 / 48 : ℝ) *
  ((24 * t + 6 * Real.exp (-2 * t) + 3 * Real.exp (-4 * t) - 9) * Real.exp (-t) * Real.cos x +
    (2 - 3 * Real.exp (-2 * t) + Real.exp (-6 * t)) * Real.exp (-3 * t) * Real.cos (3 * x))
/-- Definitional unfolding of `smallAmpW2`. -/
theorem smallAmpW2_def (x t : ℝ) : smallAmpW2 x t = (1 / 48 : ℝ) *
    ((24 * t + 6 * Real.exp (-2 * t) + 3 * Real.exp (-4 * t) - 9) * Real.exp (-t) * Real.cos x +
      (2 - 3 * Real.exp (-2 * t) + Real.exp (-6 * t)) * Real.exp (-3 * t) * Real.cos (3 * x)) :=
  rfl
/-- Exact initial data and linear PDE hierarchy for `smallAmpW0`, `smallAmpW1`, `smallAmpW2`. -/
theorem smallAmpW_hierarchy (x t : ℝ) :
    smallAmpW0 x 0 = Real.cos x ∧ smallAmpW1 x 0 = 0 ∧ smallAmpW2 x 0 = 0 ∧
      deriv (smallAmpW0 x) t = deriv (deriv (fun y ↦ smallAmpW0 y t)) x ∧
      deriv (smallAmpW1 x) t = deriv (deriv (fun y ↦ smallAmpW1 y t)) x + (smallAmpW0 x t) ^ 2 ∧
      deriv (smallAmpW2 x) t =
        deriv (deriv (fun y ↦ smallAmpW2 y t)) x + 2 * smallAmpW0 x t * smallAmpW1 x t := by
  let A : ℝ → ℝ := fun r ↦
    (24 * r + 6 * Real.exp (-2 * r) + 3 * Real.exp (-4 * r) - 9) * Real.exp (-r)
  let B : ℝ → ℝ := fun r ↦ (2 - 3 * Real.exp (-2 * r) + Real.exp (-6 * r)) * Real.exp (-3 * r)
  have hA := (((((hasDerivAt_id' t).const_mul 24).fun_add
    ((hasDerivAt_exp_mul (-2) t).const_mul 6)).fun_add
    ((hasDerivAt_exp_mul (-4) t).const_mul 3)).sub_const 9).mul (hasDerivAt_exp_neg t)
  have hB := ((((hasDerivAt_const t 2).fun_sub
    ((hasDerivAt_exp_mul (-2) t).const_mul 3)).fun_add (hasDerivAt_exp_mul (-6) t)).mul
    (hasDerivAt_exp_mul (-3) t))
  have hp (k : ℝ) (n : ℕ) (hk : k = -(n : ℝ)) : Real.exp (k * t) = Real.exp (-t) ^ n := by
    subst hk; rw [← Real.exp_nat_mul]; congr 1; ring
  have hw0_t : deriv (smallAmpW0 x) t = (-Real.exp (-t)) * Real.cos x :=
    ((hasDerivAt_exp_neg t).mul_const (Real.cos x)).deriv
  have hw1_t : deriv (smallAmpW1 x) t = _ := (((((hasDerivAt_const t (1 : ℝ)).fun_sub
    (hasDerivAt_exp_mul (-2) t)).fun_add (((hasDerivAt_exp_mul (-2) t).fun_sub
    (hasDerivAt_exp_mul (-4) t)).mul_const (Real.cos (2 * x)))).const_mul (1 / 4 : ℝ))).deriv
  have hw2_t : deriv (smallAmpW2 x) t = _ := (((hA.mul_const (Real.cos x)).fun_add
    (hB.mul_const (Real.cos (3 * x)))).const_mul (1 / 48 : ℝ)).deriv
  refine ⟨by simp [smallAmpW0], by simp [smallAmpW1], by simp [smallAmpW2]; ring, ?_, ?_, ?_⟩
  · rw [hw0_t, show (fun y ↦ smallAmpW0 y t) = fun y ↦ 0 + Real.exp (-t) * Real.cos (1 * y) +
      0 * Real.cos (1 * y) from funext fun y ↦ by simp [smallAmpW0], deriv2_cos_add]
    simp only [one_mul]; ring
  · rw [hw1_t, show (fun y ↦ smallAmpW1 y t) = fun y ↦ (1 / 4 : ℝ) * (1 - Real.exp (-2 * t)) +
      (1 / 4 : ℝ) * (Real.exp (-2 * t) - Real.exp (-4 * t)) * Real.cos (2 * y) +
      0 * Real.cos (1 * y) from funext fun y ↦ by simp [smallAmpW1]; ring, deriv2_cos_add]
    dsimp [smallAmpW0]; rw [Real.cos_two_mul, hp (-2) 2 (by norm_num)]; ring
  · rw [hw2_t, show (fun y ↦ smallAmpW2 y t) = fun y ↦ 0 + ((1 / 48 : ℝ) * A t) * Real.cos (1 * y)
      + ((1 / 48 : ℝ) * B t) * Real.cos (3 * y) from funext fun y ↦ by
        simp [smallAmpW2, A, B]; ring, deriv2_cos_add]
    simp only [one_mul]; dsimp [smallAmpW0, smallAmpW1, A, B]
    rw [Real.cos_two_mul, Real.cos_three_mul, hp (-2) 2 (by norm_num), hp (-3) 3 (by norm_num),
      hp (-4) 4 (by norm_num), hp (-6) 6 (by norm_num)]; ring
/-- Timescale 1 moving-coordinate PDE equivalence along `z = i y`: under
`y = 2 * t - log(sinh t) - log(ε / 2) + ζ` (`0 < t`),
`∂_t u_im = -∂_{yy} u_im + u_im^2` iff `∂_t U - (2 - coth t) ∂_ζ U = -∂_{ζζ} U + U^2`. -/
theorem smallAmpT1_Y_pde_iff {u_im : ℝ → ℝ → ℝ} {ε ζ t : ℝ} (ht : 0 < t)
    (hu_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ u_im p.1 p.2)
      (2 * t - Real.log (Real.sinh t) - Real.log (ε / 2) + ζ, t))
    (hu_y : ∀ᶠ w in 𝓝 (2 * t - Real.log (Real.sinh t) - Real.log (ε / 2) + ζ),
      DifferentiableAt ℝ (fun z ↦ u_im z t) w)
    (hu_yy : DifferentiableAt ℝ (fun w ↦ deriv (fun z ↦ u_im z t) w)
      (2 * t - Real.log (Real.sinh t) - Real.log (ε / 2) + ζ)) :
    let y : ℝ := 2 * t - Real.log (Real.sinh t) - Real.log (ε / 2) + ζ
    let U : ℝ → ℝ → ℝ := fun ζ' s ↦ u_im (2 * s - Real.log (Real.sinh s) - Real.log (ε / 2) + ζ') s
    deriv (u_im y) t = -deriv (deriv (fun w ↦ u_im w t)) y + (u_im y t) ^ 2 ↔
      deriv (U ζ) t - (2 - Real.cosh t / Real.sinh t) * deriv (fun ξ ↦ U ξ t) ζ =
        -deriv (deriv (fun ξ ↦ U ξ t)) ζ + (U ζ t) ^ 2 :=
  imag_axis_shift_pde_iff ((((hasDerivAt_id' t).const_mul 2).fun_sub ((Real.hasDerivAt_sinh t).log
    (Real.sinh_pos_iff.mpr ht).ne')).sub_const (Real.log (ε / 2)) |>.congr_deriv
    (by simp [div_eq_mul_inv])) hu_diff hu_y hu_yy
/-- Timescale 1 matched expansion in the moving variable `ζ`. -/
def smallAmpT1_uY (ε ζ t : ℝ) : ℝ :=
  Real.exp (ζ + t) / Real.sinh t + ((Real.exp (2 * t) - 1) / (2 * Real.sinh t ^ 2)) *
    Real.exp (2 * ζ) + ((2 * Real.exp (3 * t) - 3 * Real.exp t + Real.exp (-3 * t)) /
    (12 * Real.sinh t ^ 3)) * Real.exp (3 * ζ) + (ε ^ 2 / 4) * ((1 - Real.exp (-2 * t)) +
    ((8 * t * Real.exp t - 3 * Real.exp t + 2 * Real.exp (-t) + Real.exp (-3 * t)) /
      (4 * Real.sinh t)) * Real.exp ζ)
/-- Definitional unfolding of `smallAmpT1_uY`. -/
theorem smallAmpT1_uY_def (ε ζ t : ℝ) : smallAmpT1_uY ε ζ t =
    Real.exp (ζ + t) / Real.sinh t + ((Real.exp (2 * t) - 1) / (2 * Real.sinh t ^ 2)) *
      Real.exp (2 * ζ) + ((2 * Real.exp (3 * t) - 3 * Real.exp t + Real.exp (-3 * t)) /
      (12 * Real.sinh t ^ 3)) * Real.exp (3 * ζ) + (ε ^ 2 / 4) * ((1 - Real.exp (-2 * t)) +
      ((8 * t * Real.exp t - 3 * Real.exp t + 2 * Real.exp (-t) + Real.exp (-3 * t)) /
        (4 * Real.sinh t)) * Real.exp ζ) := rfl
/-- Exact algebraic match on the imaginary axis between `ε * (w₀ + ε w₁ + ε² w₂)` and
`smallAmpT1_uY`, together with an explicit `O(ε^2)` bound for the neglected `exp(-k y)` terms. -/
theorem smallAmpT1_uY_match {t : ℝ} (ht : 0 < t) (ζ : ℝ) :
    let u_im_approx : ℝ → ℝ := fun ε ↦
      let y := 2 * t - Real.log (Real.sinh t) - Real.log (ε / 2) + ζ
      ε * (Real.exp (-t) * Real.cosh y +
        ε * ((1 / 4 : ℝ) * (1 - Real.exp (-2 * t) +
          (Real.exp (-2 * t) - Real.exp (-4 * t)) * Real.cosh (2 * y))) +
        ε ^ 2 * ((1 / 48 : ℝ) *
          ((24 * t + 6 * Real.exp (-2 * t) + 3 * Real.exp (-4 * t) - 9) * Real.exp (-t) *
            Real.cosh y +
          (2 - 3 * Real.exp (-2 * t) + Real.exp (-6 * t)) * Real.exp (-3 * t) * Real.cosh (3 * y))))
    (∀ {ε : ℝ}, 0 < ε →
      let y := 2 * t - Real.log (Real.sinh t) - Real.log (ε / 2) + ζ
      let posPart := ε * (Real.exp (-t) * (Real.exp y / 2) +
        ε * ((1 / 4 : ℝ) * (1 - Real.exp (-2 * t) +
          (Real.exp (-2 * t) - Real.exp (-4 * t)) * (Real.exp (2 * y) / 2))) +
        ε ^ 2 * ((1 / 48 : ℝ) *
          ((24 * t + 6 * Real.exp (-2 * t) + 3 * Real.exp (-4 * t) - 9) * Real.exp (-t) *
            (Real.exp y / 2) +
          (2 - 3 * Real.exp (-2 * t) + Real.exp (-6 * t)) * Real.exp (-3 * t) *
            (Real.exp (3 * y) / 2))))
      let negPart := ε * (Real.exp (-t) * (Real.exp (-y) / 2) +
        ε * ((1 / 4 : ℝ) * ((Real.exp (-2 * t) - Real.exp (-4 * t)) * (Real.exp (-2 * y) / 2))) +
        ε ^ 2 * ((1 / 48 : ℝ) *
          ((24 * t + 6 * Real.exp (-2 * t) + 3 * Real.exp (-4 * t) - 9) * Real.exp (-t) *
            (Real.exp (-y) / 2) +
          (2 - 3 * Real.exp (-2 * t) + Real.exp (-6 * t)) * Real.exp (-3 * t) *
            (Real.exp (-3 * y) / 2))))
      posPart = smallAmpT1_uY ε ζ t ∧ u_im_approx ε = smallAmpT1_uY ε ζ t + negPart) ∧
    (∃ C ≥ 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → |u_im_approx ε - smallAmpT1_uY ε ζ t| ≤ C * ε ^ 2) ∧
    ((fun ε ↦ u_im_approx ε - smallAmpT1_uY ε ζ t) =O[𝓝[>] 0] fun ε ↦ ε ^ 2) := by
  intro u_im_approx; have hsh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  set A : ℝ := Real.sinh t * Real.exp (-(2 * t + ζ)) / 2
  let a0 := Real.exp (-t) * A / 2
  let a12 := (Real.exp (-2 * t) - Real.exp (-4 * t)) * A ^ 2 / 8 +
    (24 * t + 6 * Real.exp (-2 * t) + 3 * Real.exp (-4 * t) - 9) * Real.exp (-t) * A / 96
  let a3 := (2 - 3 * Real.exp (-2 * t) + Real.exp (-6 * t)) * Real.exp (-3 * t) * A ^ 3 / 96
  let C : ℝ := |a0| + |a12| + |a3|
  have hy {ε : ℝ} (hε : 0 < ε) :
      Real.exp (2 * t - Real.log (Real.sinh t) - Real.log (ε / 2) + ζ) =
        2 * Real.exp (2 * t + ζ) / (ε * Real.sinh t) := by
    rw [show 2 * t - Real.log (Real.sinh t) - Real.log (ε / 2) + ζ =
      (2 * t + ζ) - (Real.log (Real.sinh t) + Real.log (ε / 2)) by ring, Real.exp_sub,
      Real.exp_add, Real.exp_add, Real.exp_log hsh, Real.exp_log (by positivity)]
    field_simp [hε.ne', hsh.ne']
  refine (and_iff_left_of_imp fun hmatch ↦ ?_).mpr fun {ε} hε ↦ ?_
  · have hbd : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → |u_im_approx ε - smallAmpT1_uY ε ζ t| ≤ C * ε ^ 2 := by
      intro ε hε hε1; set y : ℝ := 2 * t - Real.log (Real.sinh t) - Real.log (ε / 2) + ζ
      have hny : Real.exp (-y) = ε * A := by
        rw [Real.exp_neg, hy hε]; dsimp [A]; rw [Real.exp_neg, Real.exp_add]
        field_simp [hε.ne', hsh.ne', (Real.exp_pos (2 * t)).ne', (Real.exp_pos ζ).ne']
      have hnp (k : ℝ) (n : ℕ) (hk : k = -(n : ℝ)) : Real.exp (k * y) = (ε * A) ^ n := by
        subst hk; rw [← hny, ← Real.exp_nat_mul]; congr 1; ring
      have hm (x : ℝ) (n : ℕ) : |x * ε ^ n| ≤ |x| := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hε.le n)]
        exact mul_le_of_le_one_right (abs_nonneg x) (pow_le_one₀ hε.le hε1)
      rw [(hmatch hε).2, add_sub_cancel_left, hny, hnp (-2) 2 (by norm_num),
        hnp (-3) 3 (by norm_num)]
      refine (congrArg abs (by dsimp [a0, a12, a3]; ring :
        _ = (a0 + a12 * ε ^ 2 + a3 * ε ^ 4) * ε ^ 2)).le.trans ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
      exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add le_rfl (hm a12 2))) (hm a3 4))) (sq_nonneg ε)
    refine ⟨⟨C, by dsimp [C]; positivity, hbd⟩, isBigO_iff.mpr ⟨C, ?_⟩⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds one_pos)] with ε hε hε1
    simpa [abs_of_nonneg (sq_nonneg ε)] using hbd hε hε1
  dsimp only; set y : ℝ := 2 * t - Real.log (Real.sinh t) - Real.log (ε / 2) + ζ
  refine (and_iff_left_of_imp fun hpos ↦ ?_).mpr ?_
  · have hc (k : ℝ) : Real.cosh (k * y) = (Real.exp (k * y) + Real.exp (-k * y)) / 2 := by
      rw [Real.cosh_eq, neg_mul]
    dsimp [u_im_approx]; rw [← hpos, Real.cosh_eq y, hc 2, hc 3]; ring
  have hp (u k : ℝ) (n : ℕ) (hk : k = n) : Real.exp (k * u) = Real.exp u ^ n := by
    subst hk; rw [← Real.exp_nat_mul]
  have hn (k : ℝ) (n : ℕ) (hk : k = -(n : ℝ)) : Real.exp (k * t) = (Real.exp t ^ n)⁻¹ := by
    subst hk; rw [neg_mul, Real.exp_neg, Real.exp_nat_mul]
  rw [hp y 2 2 rfl, hp y 3 3 rfl, hy hε]; dsimp [smallAmpT1_uY]
  rw [Real.exp_add, Real.exp_add, hp ζ 2 2 rfl, hp ζ 3 3 rfl, hp t 2 2 rfl, hp t 3 3 rfl,
    Real.exp_neg, hn (-2) 2 (by norm_num), hn (-3) 3 (by norm_num),
    hn (-4) 4 (by norm_num), hn (-6) 6 (by norm_num)]
  field_simp [hε.ne', hsh.ne', (Real.exp_pos t).ne']; ring
/-- Timescale 1 large-`t` shift `φ(ζ) = U(ζ - log 2)`: equivalence of `φ'' - φ' = φ^2` with
`U'' = U' + U^2` and of `φ(ζ) ~ exp ζ` with `U(η) ~ 2 * exp η` as `ζ, η → -∞`. -/
theorem smallAmpT1_large_t_shift (U : ℝ → ℝ) :
    let φ : ℝ → ℝ := fun ζ ↦ U (ζ - Real.log 2)
    (∀ ζ : ℝ, (∀ᶠ η in 𝓝 (ζ - Real.log 2), DifferentiableAt ℝ U η) →
        DifferentiableAt ℝ (deriv U) (ζ - Real.log 2) →
        (deriv (deriv φ) ζ - deriv φ ζ = (φ ζ) ^ 2 ↔
          deriv (deriv U) (ζ - Real.log 2) =
            deriv U (ζ - Real.log 2) + (U (ζ - Real.log 2)) ^ 2)) ∧
      ((φ ~[atBot] Real.exp) ↔ (U ~[atBot] fun η ↦ 2 * Real.exp η)) := by
  refine ⟨fun ζ h1 h2 ↦ ?_, ?_⟩
  · have hsh := deriv2_add_left_eq (f := U) (a := -Real.log 2) (y := ζ)
      (by simpa [sub_eq_neg_add] using h1) (by simpa [sub_eq_neg_add] using h2)
    have hfun : (fun z ↦ U (z - Real.log 2)) = fun z ↦ U (-Real.log 2 + z) := by ext z; ring_nf
    dsimp only; rw [hfun, hsh.1, hsh.2, show -Real.log 2 + ζ = ζ - Real.log 2 by ring]
    constructor <;> intro h <;> linarith
  · have hb (c : ℝ) : Tendsto (· + c) atBot atBot := tendsto_atBot.mpr fun b ↦
      (eventually_le_atBot (b - c)).mono fun _ hx ↦ by linarith
    have hexp (η : ℝ) : 2 * Real.exp η = Real.exp (η + Real.log 2) := by
      rw [Real.exp_add, Real.exp_log two_pos]; ring
    simp only [Asymptotics.isEquivalent_iff_tendsto_one (Eventually.of_forall fun _ ↦ by
      positivity : ∀ᶠ ζ in atBot, Real.exp ζ ≠ 0), Asymptotics.isEquivalent_iff_tendsto_one
      (Eventually.of_forall fun _ ↦ by positivity : ∀ᶠ η in atBot, 2 * Real.exp η ≠ 0)]
    exact ⟨fun h ↦ (h.comp (hb _)).congr fun η ↦ by dsimp; rw [add_sub_cancel_right, hexp],
      fun h ↦ (h.comp (by simpa [sub_eq_add_neg] using hb (-Real.log 2))).congr fun ζ ↦ by
        dsimp; rw [hexp, show ζ + -Real.log 2 = ζ - Real.log 2 by ring, sub_add_cancel]⟩

/-! ### 2. Timescale 2 (`t = T / ε^2`) -/

/-- Timescale 2 rescaling equivalence (`t = T / ε^2`, `u = ε^2 * v`, `ε ≠ 0`):
`u_t = u_{xx} + u^2` iff `ε^2 ∂_T v = ∂_{xx} v + ε^2 v^2`. -/
theorem smallAmpT2_pde_iff {v : ℝ → ℝ → ℝ} {x T ε : ℝ} (hε : ε ≠ 0)
    (hv_x : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ v z T) y)
    (hv_xx : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ v z T) y) x)
    (hv_T : DifferentiableAt ℝ (v x) T) :
    let u : ℝ → ℝ → ℝ := fun y s ↦ ε ^ 2 * v y (ε ^ 2 * s)
    deriv (u x) (T / ε ^ 2) =
        deriv (deriv (fun y ↦ u y (T / ε ^ 2))) x + (u x (T / ε ^ 2)) ^ 2 ↔
      ε ^ 2 * deriv (v x) T =
        deriv (deriv (fun y ↦ v y T)) x + ε ^ 2 * (v x T) ^ 2 := by
  have harg : ε ^ 2 * (T / ε ^ 2) = T := by field_simp [hε]
  have hdt : deriv (fun s ↦ ε ^ 2 * v x (ε ^ 2 * s)) (T / ε ^ 2) = ε ^ 4 * deriv (v x) T := by
    have h := ((harg ▸ hv_T).hasDerivAt.comp (T / ε ^ 2)
      ((hasDerivAt_id' (T / ε ^ 2)).const_mul (ε ^ 2))).const_mul (ε ^ 2)
    dsimp only [Function.comp_def] at h; rw [h.deriv, harg]; ring
  have hxx : deriv (deriv (fun y ↦ ε ^ 2 * v y (ε ^ 2 * (T / ε ^ 2)))) x =
      ε ^ 2 * deriv (deriv (fun y ↦ v y T)) x :=
    ((hv_xx.hasDerivAt.const_mul (ε ^ 2)).congr_of_eventuallyEq
      (hv_x.mono fun y _ ↦ by simp_rw [harg, deriv_const_mul_field])).deriv
  dsimp only; rw [hdt, hxx, harg]
  constructor <;> intro h <;> { field_simp [hε] at h ⊢; ring_nf at h ⊢; linarith }
/-- Timescale 2 first Fourier mode amplitude `a₁(T) = (16 / ε) * exp(-T / ε^2) / (T_c - T)^2`. -/
def smallAmpA1 (ε T_c T : ℝ) : ℝ := (16 / ε) * Real.exp (-T / ε ^ 2) / (T_c - T) ^ 2
/-- Definitional unfolding of `smallAmpA1`. -/
theorem smallAmpA1_def (ε T_c T : ℝ) :
    smallAmpA1 ε T_c T = (16 / ε) * Real.exp (-T / ε ^ 2) / (T_c - T) ^ 2 := rfl
/-- Exact ODE satisfied by `smallAmpA1`: `ε^2 * a₁'(T) = -a₁(T) + (2 ε^2 / (T_c - T)) * a₁(T)`. -/
theorem smallAmpA1_ode {ε T_c T : ℝ} (hε : ε ≠ 0) (hT : T ≠ T_c) :
    HasDerivAt (smallAmpA1 ε T_c) ((-1 / ε ^ 2 + 2 / (T_c - T)) * smallAmpA1 ε T_c T) T ∧
      ε ^ 2 * deriv (smallAmpA1 ε T_c) T =
        -smallAmpA1 ε T_c T + (2 * ε ^ 2 / (T_c - T)) * smallAmpA1 ε T_c T := by
  have hsub : T_c - T ≠ 0 := sub_ne_zero.mpr hT.symm
  have hden := ((hasDerivAt_const T T_c).fun_sub (hasDerivAt_id' T)).fun_pow 2
  have hd : HasDerivAt (smallAmpA1 ε T_c) ((-1 / ε ^ 2 + 2 / (T_c - T)) * smallAmpA1 ε T_c T) T :=
    ((((hasDerivAt_exp_div (-1) (ε ^ 2) T).const_mul (16 / ε)).fun_div hden
      (pow_ne_zero 2 hsub)).congr_of_eventuallyEq (Eventually.of_forall fun S ↦ by
      dsimp [smallAmpA1]; rw [show -1 * S / ε ^ 2 = -S / ε ^ 2 by ring])).congr_deriv (by
      dsimp [smallAmpA1]; rw [show -1 * T / ε ^ 2 = -T / ε ^ 2 by ring]
      field_simp [hε, hsub]; ring)
  exact ⟨hd, by rw [hd.deriv]; field_simp [hε, hsub]⟩
/-- Timescale 2 peak-to-trough height approximation `h(t) = 32 exp(-t) / (ε^3 (t_c - t)^2)`. -/
def smallAmpPeakHeight (ε t_c t : ℝ) : ℝ := 32 * Real.exp (-t) / (ε ^ 3 * (t_c - t) ^ 2)
/-- Definitional unfolding of `smallAmpPeakHeight`. -/
theorem smallAmpPeakHeight_def (ε t_c t : ℝ) :
    smallAmpPeakHeight ε t_c t = 32 * Real.exp (-t) / (ε ^ 3 * (t_c - t) ^ 2) := rfl
/-- Global minimum of `smallAmpPeakHeight ε t_c t` on `t < t_c`,
uniquely attained at `t = t_c - 2`. -/
theorem smallAmpPeakHeight_min {ε t_c : ℝ} (hε : 0 < ε) :
    smallAmpPeakHeight ε t_c (t_c - 2) = 8 * Real.exp 2 / ε ^ 3 * Real.exp (-t_c) ∧
      ∀ {t : ℝ}, t < t_c →
        8 * Real.exp 2 / ε ^ 3 * Real.exp (-t_c) ≤ smallAmpPeakHeight ε t_c t ∧
          (smallAmpPeakHeight ε t_c t = smallAmpPeakHeight ε t_c (t_c - 2) ↔ t = t_c - 2) := by
  have hval : smallAmpPeakHeight ε t_c (t_c - 2) = 8 * Real.exp 2 / ε ^ 3 * Real.exp (-t_c) := by
    dsimp [smallAmpPeakHeight]; rw [show -(t_c - 2) = 2 + (-t_c) by ring, Real.exp_add,
      show t_c - (t_c - 2) = 2 by ring]; field_simp [hε.ne']; ring
  refine ⟨hval, fun {t} ht ↦ ?_⟩
  set s : ℝ := (t_c - t) / 2; have hs : 0 < s := by dsimp [s]; linarith
  have hexp_id : Real.exp (2 * (s - 1)) * (Real.exp 2 * Real.exp (-t_c)) = Real.exp (-t) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [s]; ring
  have hdiff : smallAmpPeakHeight ε t_c t - 8 * Real.exp 2 / ε ^ 3 * Real.exp (-t_c) =
      8 * Real.exp 2 * Real.exp (-t_c) * (Real.exp (2 * (s - 1)) - s ^ 2) / (ε ^ 3 * s ^ 2) := by
    dsimp [smallAmpPeakHeight]; rw [← hexp_id, show t_c - t = 2 * s by dsimp [s]; ring]
    field_simp [hε.ne', hs.ne']; ring
  have hs_le : s ^ 2 ≤ Real.exp (2 * (s - 1)) := by
    rw [two_mul, Real.exp_add, ← sq]
    exact pow_le_pow_left₀ hs.le (by linarith [Real.add_one_le_exp (s - 1)]) 2
  refine ⟨by rw [← sub_nonneg, hdiff]; positivity, ⟨fun heq ↦ ?_, fun hteq ↦ by rw [hteq]⟩⟩
  rw [hval, ← sub_eq_zero, hdiff, div_eq_zero_iff] at heq
  by_contra hne; have hs1 : s - 1 ≠ 0 := fun h ↦ hne (by dsimp [s] at h; linarith)
  have hlt : s ^ 2 < Real.exp (2 * (s - 1)) := by
    rw [two_mul, Real.exp_add, ← sq]
    exact pow_lt_pow_left₀ (by linarith [Real.add_one_lt_exp hs1]) hs.le (by decide)
  rcases heq with h0 | h0 <;>
    [linarith [(mul_eq_zero.mp h0).resolve_left (by positivity)]; exact absurd h0 (by positivity)]
/-- Improper integral `∫_{-∞}^T exp(2 s / ε^2) / (T_c - s)^2 ds` in `smallAmpA2`. -/
def smallAmpI (ε T_c T : ℝ) : ℝ := ∫ s in Iic T, Real.exp (2 * s / ε ^ 2) / (T_c - s) ^ 2
/-- Definitional unfolding of `smallAmpI`. -/
theorem smallAmpI_def (ε T_c T : ℝ) :
    smallAmpI ε T_c T = ∫ s in Iic T, Real.exp (2 * s / ε ^ 2) / (T_c - s) ^ 2 := rfl
/-- Timescale 2 second Fourier mode amplitude `a₂(T)`. -/
def smallAmpA2 (ε T_c T : ℝ) : ℝ :=
  (128 / ε ^ 2) * Real.exp (-4 * T / ε ^ 2) / (T_c - T) ^ 2 * smallAmpI ε T_c T
/-- Definitional unfolding of `smallAmpA2`. -/
theorem smallAmpA2_def (ε T_c T : ℝ) : smallAmpA2 ε T_c T =
    (128 / ε ^ 2) * Real.exp (-4 * T / ε ^ 2) / (T_c - T) ^ 2 * smallAmpI ε T_c T := rfl
/-- ODE, integration-by-parts identity, quantitative `O(ε^2)` relative error bound, and `ε → 0⁺`
asymptotic limit for `smallAmpA2` at fixed `T < T_c`. -/
theorem smallAmpA2_ode_and_ibp {T_c T : ℝ} (hT : T < T_c) :
    (∀ {ε : ℝ}, ε ≠ 0 →
      IntegrableOn (fun s ↦ Real.exp (2 * s / ε ^ 2) / (T_c - s) ^ 2) (Iic T) ∧
      IntegrableOn (fun s ↦ Real.exp (2 * s / ε ^ 2) / (T_c - s) ^ 3) (Iic T) ∧
      DifferentiableAt ℝ (smallAmpA2 ε T_c) T ∧
      ε ^ 2 * deriv (smallAmpA2 ε T_c) T = -4 * smallAmpA2 ε T_c T +
        (ε ^ 2 / 2) * (smallAmpA1 ε T_c T) ^ 2 + (2 * ε ^ 2 / (T_c - T)) * smallAmpA2 ε T_c T ∧
      smallAmpI ε T_c T = (ε ^ 2 / 2) * Real.exp (2 * T / ε ^ 2) / (T_c - T) ^ 2 -
        ε ^ 2 * ∫ s in Iic T, Real.exp (2 * s / ε ^ 2) / (T_c - s) ^ 3 ∧
      |smallAmpA2 ε T_c T / (64 * Real.exp (-2 * T / ε ^ 2) / (T_c - T) ^ 4) - 1| ≤
        ε ^ 2 / (T_c - T)) ∧
    Tendsto (fun ε ↦ smallAmpA2 ε T_c T / (64 * Real.exp (-2 * T / ε ^ 2) / (T_c - T) ^ 4))
      (𝓝[>] 0) (𝓝 1) := by
  refine (and_iff_left_of_imp fun h ↦ ?_).mpr fun {ε} hε ↦ ?_
  · have hlim : Tendsto (fun ε : ℝ ↦ ε ^ 2 / (T_c - T)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).div_const (T_c - T)
    refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' ?_ hlim)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [Real.norm_eq_abs]; exact (h (mem_Ioi.mp hε).ne').2.2.2.2.2
  have hsub_pos : 0 < T_c - T := sub_pos.mpr hT; have ha : 0 < 2 / ε ^ 2 := by positivity
  have harg (n : ℕ) : (fun s ↦ Real.exp (2 * s / ε ^ 2) / (T_c - s) ^ n) =
      fun s ↦ Real.exp ((2 / ε ^ 2) * s) / (T_c - s) ^ n := funext fun s ↦ by congr 2; ring
  have hint2 := harg 2 ▸ integrableOn_exp_div_sub_pow ha hT 2
  have hint3 := harg 3 ▸ integrableOn_exp_div_sub_pow ha hT 3
  let f : ℝ → ℝ := fun s ↦ Real.exp (2 * s / ε ^ 2) / (T_c - s) ^ 2
  have hf_cont : ContinuousOn f (Iio T_c) :=
    (by fun_prop : Continuous fun s ↦ Real.exp (2 * s / ε ^ 2)).continuousOn.div
      ((continuous_const.sub continuous_id).pow 2).continuousOn
      fun s hs ↦ pow_ne_zero 2 (sub_ne_zero.mpr (mem_Iio.mp hs).ne')
  have hId : HasDerivAt (smallAmpI ε T_c) (f T) T := by
    refine ((intervalIntegral.integral_hasDerivAt_right (a := T) (b := T) (f := f) (by simp)
      (hf_cont.stronglyMeasurableAtFilter isOpen_Iio T hT) (hf_cont.continuousAt
      (isOpen_Iio.mem_nhds hT))).const_add (∫ s in Iic T, f s)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (by linarith : T < (T + T_c) / 2)] with S hS
    dsimp [smallAmpI]
    linarith [intervalIntegral.integral_Iic_sub_Iic hint2
      (harg 2 ▸ integrableOn_exp_div_sub_pow ha (by linarith [mem_Iio.mp hS] : S < T_c) 2)]
  have hpre := ((hasDerivAt_exp_div (-4) (ε ^ 2) T).const_mul (128 / ε ^ 2)).fun_div
    (((hasDerivAt_const T T_c).fun_sub (hasDerivAt_id' T)).fun_pow 2) (pow_ne_zero 2 hsub_pos.ne')
  have hA2d : HasDerivAt (smallAmpA2 ε T_c) _ T := hpre.fun_mul hId
  have hode : ε ^ 2 * deriv (smallAmpA2 ε T_c) T = -4 * smallAmpA2 ε T_c T +
      (ε ^ 2 / 2) * (smallAmpA1 ε T_c T) ^ 2 + (2 * ε ^ 2 / (T_c - T)) * smallAmpA2 ε T_c T := by
    rw [hA2d.deriv]; simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
    dsimp [smallAmpA1, smallAmpA2, f]
    rw [show Real.exp (2 * T / ε ^ 2) = Real.exp (4 * T / ε ^ 2) * Real.exp (-T / ε ^ 2) ^ 2 by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring,
      show Real.exp (-4 * T / ε ^ 2) = (Real.exp (4 * T / ε ^ 2))⁻¹ by
      rw [← Real.exp_neg]; congr 1; ring]
    field_simp [hε, hsub_pos.ne', (Real.exp_pos (4 * T / ε ^ 2)).ne']; ring
  have hibp : smallAmpI ε T_c T = (ε ^ 2 / 2) * Real.exp (2 * T / ε ^ 2) / (T_c - T) ^ 2 -
      ε ^ 2 * ∫ s in Iic T, Real.exp (2 * s / ε ^ 2) / (T_c - s) ^ 3 := by
    let u : ℝ → ℝ := fun s ↦ 1 / (T_c - s) ^ 2; let u' : ℝ → ℝ := fun s ↦ 2 / (T_c - s) ^ 3
    let v : ℝ → ℝ := fun s ↦ (ε ^ 2 / 2) * Real.exp (2 * s / ε ^ 2)
    let v' : ℝ → ℝ := fun s ↦ Real.exp (2 * s / ε ^ 2)
    have hu : ∀ s < T_c, HasDerivAt u (u' s) s := fun s hs ↦
      ((hasDerivAt_const s (1 : ℝ)).fun_div (((hasDerivAt_const s T_c).fun_sub
        (hasDerivAt_id' s)).fun_pow 2) (pow_ne_zero 2 (sub_ne_zero.mpr hs.ne'))).congr_deriv
        (by dsimp [u']; field_simp [sub_ne_zero.mpr hs.ne']; ring)
    have hv : ∀ s, HasDerivAt v (v' s) s := fun s ↦
      ((hasDerivAt_exp_div 2 (ε ^ 2) s).const_mul (ε ^ 2 / 2)).congr_deriv
        (by dsimp [v']; field_simp [hε])
    have h_zero : Tendsto (u * v) (𝓝[<] T)
        (𝓝 ((ε ^ 2 / 2) * Real.exp (2 * T / ε ^ 2) / (T_c - T) ^ 2)) := by
      rw [show (ε ^ 2 / 2) * Real.exp (2 * T / ε ^ 2) / (T_c - T) ^ 2 = u T * v T by
        dsimp [u, v]; ring]
      exact ((hu T hT).continuousAt.mul (hv T).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    have h_bot : Tendsto (u * v) atBot (𝓝 0) := by
      have hexp : Tendsto (fun s : ℝ ↦ Real.exp (2 * s / ε ^ 2)) atBot (𝓝 0) :=
        (tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot ha)).congr
          fun s ↦ by dsimp; congr 1; ring
      refine squeeze_zero_norm' ?_ (by simpa using hexp.const_mul (ε ^ 2 / 2 / (T_c - T) ^ 2))
      filter_upwards [Iic_mem_atBot T] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by dsimp [u]; positivity)
        (by dsimp [v]; positivity))]
      exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left zero_le_one
        (pow_pos hsub_pos 2) (pow_le_pow_left₀ hsub_pos.le (by linarith [mem_Iic.mp hs]) 2))
        (by dsimp [v]; positivity)).trans_eq (by dsimp [u, v]; ring)
    have h0 := integral_Iic_mul_deriv_eq_deriv_mul (fun s hs ↦ hu s ((mem_Iio.mp hs).trans hT))
      (fun s _ ↦ hv s) (hint2.congr_fun (fun s _ ↦ by dsimp [u, v']; ring) measurableSet_Iic)
      (IntegrableOn.congr_fun (hint3.const_mul (ε ^ 2)) (fun s _ ↦ by dsimp [u', v]; ring)
        measurableSet_Iic) h_zero h_bot
    rw [show (∫ s in Iic T, u s * v' s) = smallAmpI ε T_c T from setIntegral_congr_fun
      measurableSet_Iic fun s _ ↦ by dsimp [u, v']; ring,
      (setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by dsimp [u', v]; ring :
        (∫ s in Iic T, u' s * v s) =
          ∫ s in Iic T, ε ^ 2 * (Real.exp (2 * s / ε ^ 2) / (T_c - s) ^ 3)).trans
        (integral_const_mul _ _)] at h0; linarith
  have hrem_le : ∫ s in Iic T, Real.exp (2 * s / ε ^ 2) / (T_c - s) ^ 3 ≤
      (ε ^ 2 / 2) * Real.exp (2 * T / ε ^ 2) / (T_c - T) ^ 3 :=
    (setIntegral_mono_on hint3 ((integrableOn_exp_mul_Iic ha T).div_const ((T_c - T) ^ 3))
      measurableSet_Iic fun s hs ↦ by
      rw [show 2 * s / ε ^ 2 = (2 / ε ^ 2) * s by ring]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le (pow_pos hsub_pos 3)
        (pow_le_pow_left₀ hsub_pos.le (by linarith [mem_Iic.mp hs]) 3)).trans_eq (by
      rw [integral_div, integral_exp_mul_Iic ha T, show (2 / ε ^ 2) * T = 2 * T / ε ^ 2 by ring]
      field_simp [hε, hsub_pos.ne'])
  have hrat_eq : smallAmpA2 ε T_c T / (64 * Real.exp (-2 * T / ε ^ 2) / (T_c - T) ^ 4) - 1 =
      -(2 * (T_c - T) ^ 2 * Real.exp (-(2 * T / ε ^ 2)) *
        ∫ s in Iic T, Real.exp (2 * s / ε ^ 2) / (T_c - s) ^ 3) := by
    dsimp [smallAmpA2]; rw [hibp, show Real.exp (-4 * T / ε ^ 2) =
      (Real.exp (2 * T / ε ^ 2) ^ 2)⁻¹ by rw [show -4 * T / ε ^ 2 = -(2 * T / ε ^ 2 +
        2 * T / ε ^ 2) by ring, Real.exp_neg, Real.exp_add, ← sq],
      show -2 * T / ε ^ 2 = -(2 * T / ε ^ 2) by ring, Real.exp_neg]
    field_simp [hε, hsub_pos.ne', (Real.exp_pos (2 * T / ε ^ 2)).ne']; ring
  refine ⟨hint2, hint3, hA2d.differentiableAt, hode, hibp, ?_⟩
  rw [hrat_eq, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (setIntegral_nonneg
    measurableSet_Iic fun s hs ↦ div_nonneg (Real.exp_pos _).le
    (pow_nonneg (by linarith [mem_Iic.mp hs]) 3)))]
  exact (mul_le_mul_of_nonneg_left hrem_le (by positivity)).trans_eq
    (by rw [Real.exp_neg]; field_simp [hsub_pos.ne', (Real.exp_pos (2 * T / ε ^ 2)).ne'])
/-- Exact algebraic substitution in the timescale 2 inner coordinate `y`: leading-order Fourier
terms match `(e^Y + (1/2) e^{2Y}) / ε^2`. -/
theorem smallAmpT2_U0_asympt {ε T_c T Y : ℝ} (hε : 0 < ε) (hT : T < T_c) :
    let y : ℝ := T / ε ^ 2 + Real.log ((T_c - T) ^ 2 / (8 * ε)) + Y
    smallAmpA1 ε T_c T * (Real.exp y / 2) +
        (64 * Real.exp (-2 * T / ε ^ 2) / (T_c - T) ^ 4) * (Real.exp (2 * y) / 2) =
      (Real.exp Y + (1 / 2 : ℝ) * Real.exp (2 * Y)) / ε ^ 2 := by
  intro y; have hsub : 0 < T_c - T := sub_pos.mpr hT
  have hy : Real.exp y = Real.exp (T / ε ^ 2) * ((T_c - T) ^ 2 / (8 * ε)) * Real.exp Y := by
    dsimp [y]; rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity)]
  dsimp [smallAmpA1]
  rw [show Real.exp (2 * y) = Real.exp y ^ 2 by rw [two_mul, Real.exp_add, sq],
    show Real.exp (2 * Y) = Real.exp Y ^ 2 by rw [two_mul, Real.exp_add, sq], hy,
    show Real.exp (-T / ε ^ 2) = (Real.exp (T / ε ^ 2))⁻¹ by rw [neg_div, Real.exp_neg],
    (by rw [show -2 * T / ε ^ 2 = -(T / ε ^ 2 + T / ε ^ 2) by ring, Real.exp_neg,
      Real.exp_add, ← sq] : Real.exp (-2 * T / ε ^ 2) = (Real.exp (T / ε ^ 2) ^ 2)⁻¹)]
  field_simp [hε.ne', hsub.ne', (Real.exp_pos _).ne']; ring
/-- Timescale 2 inner PDE reduction along `Y = y - T / ε^2 - log((T_c - T)^2 / (8 ε))`:
`ε^2 ∂_T v_im = -∂_{yy} v_im + ε^2 v_im^2` iff
`∂_{YY} U - ∂_Y U - U^2 + ε^2 (∂_T U + (2 / (T_c - T)) ∂_Y U) = 0`. -/
theorem smallAmpT2_U0_pde_iff {U : ℝ → ℝ → ℝ} {ε T_c T y : ℝ} (hε : 0 < ε) (hT : T < T_c)
    (hU_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ U p.1 p.2)
      (y - T / ε ^ 2 - Real.log ((T_c - T) ^ 2 / (8 * ε)), T))
    (hU_Y : ∀ᶠ Y in 𝓝 (y - T / ε ^ 2 - Real.log ((T_c - T) ^ 2 / (8 * ε))),
      DifferentiableAt ℝ (fun Z ↦ U Z T) Y)
    (hU_YY : DifferentiableAt ℝ (fun Y ↦ deriv (fun Z ↦ U Z T) Y)
      (y - T / ε ^ 2 - Real.log ((T_c - T) ^ 2 / (8 * ε)))) :
    let Y : ℝ := y - T / ε ^ 2 - Real.log ((T_c - T) ^ 2 / (8 * ε))
    let v_im : ℝ → ℝ → ℝ := fun y' S ↦
      U (y' - S / ε ^ 2 - Real.log ((T_c - S) ^ 2 / (8 * ε))) S / ε ^ 2
    ε ^ 2 * deriv (v_im y) T = -deriv (deriv (fun w ↦ v_im w T)) y + ε ^ 2 * (v_im y T) ^ 2 ↔
      deriv (deriv (fun Z ↦ U Z T)) Y - deriv (fun Z ↦ U Z T) Y - (U Y T) ^ 2 +
        ε ^ 2 * (deriv (U Y) T + (2 / (T_c - T)) * deriv (fun Z ↦ U Z T) Y) = 0 := by
  have hsub : T_c - T ≠ 0 := (sub_pos.mpr hT).ne'
  set c : ℝ := -(T / ε ^ 2 + Real.log ((T_c - T) ^ 2 / (8 * ε)))
  set Y : ℝ := y - T / ε ^ 2 - Real.log ((T_c - T) ^ 2 / (8 * ε))
  have hyc : c + y = Y := by dsimp [Y, c]; ring
  have hlog := ((hasDerivAt_const T y).fun_sub ((hasDerivAt_id' T).div_const (ε ^ 2))).fun_sub
    (((((hasDerivAt_const T T_c).fun_sub (hasDerivAt_id' T)).fun_pow 2).div_const (8 * ε)).log
      (by positivity))
  have hvt := ((hasDerivAt_uncurry_comp hU_diff hlog).div_const (ε ^ 2)).deriv
  simp only [Nat.reduceSub, pow_one] at hvt
  have heq : (fun w ↦ U (w - T / ε ^ 2 - Real.log ((T_c - T) ^ 2 / (8 * ε))) T / ε ^ 2) =
      fun w ↦ U (c + w) T / ε ^ 2 := funext fun w ↦ by dsimp [c]; ring_nf
  have hdiv_eq : deriv (fun Z ↦ U Z T / ε ^ 2) = fun Z ↦ deriv (fun Z' ↦ U Z' T) Z / ε ^ 2 :=
    funext fun Z ↦ by rw [deriv_div_const]
  have hsh := deriv2_add_left_eq (f := fun Z ↦ U Z T / ε ^ 2) (a := c) (y := y)
    ((hyc ▸ hU_Y).mono fun Z hZ ↦ hZ.div_const (ε ^ 2))
    (by rw [hdiv_eq]; exact (hyc ▸ hU_YY).div_const (ε ^ 2))
  dsimp only at hvt ⊢; rw [hvt, heq, hsh.2, hyc, hdiv_eq, deriv_div_const, show y - T / ε ^ 2 -
    Real.log ((T_c - T) ^ 2 / (8 * ε)) = Y from rfl]
  constructor <;> intro h <;> { field_simp [hε.ne', hsub] at h ⊢; ring_nf at h ⊢; linarith }

/-! ### 3. Timescales 3, 4 & 5 -/

/-- Timescale 3 second-harmonic modulation `A(τ)` for `τ < 0`. -/
def smallAmpT3A (τ : ℝ) : ℝ :=
  128 * Real.exp (-4 * τ) / (-τ) ^ 2 * ∫ s in Iic τ, Real.exp (2 * s) / s ^ 2
/-- Definitional unfolding of `smallAmpT3A`. -/
theorem smallAmpT3A_def (τ : ℝ) : smallAmpT3A τ =
    128 * Real.exp (-4 * τ) / (-τ) ^ 2 * ∫ s in Iic τ, Real.exp (2 * s) / s ^ 2 := rfl
private lemma smallAmpT3A_zero_limit :
    Tendsto (fun τ ↦ smallAmpT3A τ * (-τ) ^ 3) (𝓝[<] 0) (𝓝 128) := by
  let f : ℝ → ℝ := fun s ↦ Real.exp (2 * s) / s ^ 2; let C₀ : ℝ := ∫ s in Iic (-1 : ℝ), f s
  have hf_int {s : ℝ} (hs : s < 0) : IntegrableOn f (Iic s) := by
    simpa using integrableOn_exp_div_sub_pow (a := 2) (T_c := 0) two_pos hs 2
  have hlim0 : Tendsto (fun τ : ℝ ↦ (-τ) * (|C₀| + 1) + 2 * ((-τ) * (-Real.log (-τ))))
      (𝓝[<] 0) (𝓝 0) := by
    simpa [mul_neg] using (((continuous_neg.mul_const (|C₀| + 1)).continuousAt
      (x := (0 : ℝ))).tendsto.add (((Real.continuous_mul_log.comp continuous_neg).neg.const_mul
      2).continuousAt (x := (0 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds
  have hI_lim : Tendsto (fun τ : ℝ ↦ (-τ) * ∫ s in Iic τ, f s) (𝓝[<] 0) (𝓝 1) := by
    refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' ?_ hlim0)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with τ hτ0 hτ1
    rw [mem_Iio] at hτ0; rw [mem_Ioi] at hτ1; have hτ_pos : 0 < -τ := neg_pos.mpr hτ0
    have hsplit : (∫ s in Iic τ, f s) = C₀ + ∫ s in (-1 : ℝ)..τ, f s := by
      linarith [intervalIntegral.integral_Iic_sub_Iic (hf_int (s := -1) (by norm_num)) (hf_int hτ0)]
    have hne : ∀ s ∈ uIcc (-1) τ, s ≠ 0 := fun s hs ↦ by
      rw [uIcc_of_le hτ1.le] at hs; linarith [hs.2]
    have hc1 : ContinuousOn (fun s : ℝ ↦ (1 : ℝ) / s ^ 2) (uIcc (-1) τ) := by
      fun_prop (disch := intro s hs; exact pow_ne_zero 2 (hne s hs))
    have hc2 : ContinuousOn (fun s : ℝ ↦ (Real.exp (2 * s) - 1) / s ^ 2) (uIcc (-1) τ) := by
      fun_prop (disch := intro s hs; exact pow_ne_zero 2 (hne s hs))
    have hc_log : ContinuousOn (fun s : ℝ ↦ 2 / (-s)) (uIcc (-1) τ) := by
      fun_prop (disch := intro s hs; exact neg_ne_zero.mpr (hne s hs))
    have hf_split : (∫ s in (-1 : ℝ)..τ, f s) = (∫ s in (-1 : ℝ)..τ, (1 : ℝ) / s ^ 2) +
        ∫ s in (-1 : ℝ)..τ, (Real.exp (2 * s) - 1) / s ^ 2 := by
      rw [← intervalIntegral.integral_add hc1.intervalIntegrable hc2.intervalIntegrable]
      exact intervalIntegral.integral_congr fun s _ ↦ by dsimp [f]; ring
    have hint_inv : (∫ s in (-1 : ℝ)..τ, (1 : ℝ) / s ^ 2) = 1 / (-τ) - 1 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun s ↦ (1 : ℝ) / s ^ 2)
        (fun s hs ↦ ((hasDerivAt_inv (hne s hs)).fun_neg).congr_deriv
          (by simp [div_eq_mul_inv])) hc1.intervalIntegrable]; field_simp [hτ0.ne]
    have hlog_eq : (∫ s in (-1 : ℝ)..τ, 2 / (-s)) = -2 * Real.log (-τ) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun s ↦ 2 / (-s)) (fun s hs ↦
        (((hasDerivAt_id' s).fun_neg.log (neg_ne_zero.mpr (hne s hs))).const_mul
          (-2)).congr_deriv (by field_simp [neg_ne_zero.mpr (hne s hs)]))
        hc_log.intervalIntegrable]; simp [Real.log_one]
    have hlog_bd : |∫ s in (-1 : ℝ)..τ, (Real.exp (2 * s) - 1) / s ^ 2| ≤ -2 * Real.log (-τ) := by
      rw [← hlog_eq]; refine (intervalIntegral.abs_integral_le_integral_abs hτ1.le).trans
        (intervalIntegral.integral_mono_on hτ1.le hc2.abs.intervalIntegrable
          hc_log.intervalIntegrable fun s hs ↦ ?_)
      have hs0 : s < 0 := hs.2.trans_lt hτ0
      rw [abs_div, abs_of_nonneg (sq_nonneg s), abs_sub_comm, abs_of_nonneg
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos zero_le_two
          hs0.le)))]
      exact (div_le_div_of_nonneg_right (by linarith [Real.add_one_le_exp (2 * s)] :
        1 - Real.exp (2 * s) ≤ 2 * (-s)) (sq_nonneg s)).trans_eq (by field_simp [hs0.ne])
    rw [Real.norm_eq_abs, show (-τ) * (∫ s in Iic τ, f s) - 1 = (-τ) * ((C₀ - 1) +
        ∫ s in (-1 : ℝ)..τ, (Real.exp (2 * s) - 1) / s ^ 2) by
      rw [hsplit, hf_split, hint_inv]; field_simp [hτ0.ne]; ring,
      abs_mul, abs_of_nonneg hτ_pos.le, show (-τ) * (|C₀| + 1) + 2 * ((-τ) * (-Real.log (-τ))) =
      (-τ) * (|C₀| + 1 + -2 * Real.log (-τ)) by ring]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add
      ((abs_sub_le C₀ 0 1).trans_eq (by simp)) hlog_bd)) hτ_pos.le
  have hexp_lim : Tendsto (fun τ : ℝ ↦ 128 * Real.exp (-4 * τ)) (𝓝[<] 0) (𝓝 128) :=
    (by fun_prop : ContinuousAt (fun τ : ℝ ↦ 128 * Real.exp (-4 * τ)) 0).tendsto.mono_left
      nhdsWithin_le_nhds |>.trans (by simp)
  simpa using (hexp_lim.mul hI_lim).congr' (eventually_mem_nhdsWithin.mono fun τ hτ ↦ by
    dsimp [smallAmpT3A, f]; field_simp [neg_ne_zero.mpr (mem_Iio.mp hτ).ne])
/-- Exact ODE and `τ → -∞`, `τ → 0⁻` asymptotic limits of `smallAmpT3A`. -/
theorem smallAmpT3_A_ode_and_limits :
    (∀ {τ : ℝ}, τ < 0 →
      IntegrableOn (fun s ↦ Real.exp (2 * s) / s ^ 2) (Iic τ) ∧
      HasDerivAt smallAmpT3A
        (-4 * smallAmpT3A τ + (2 / (-τ)) * smallAmpT3A τ + 128 * Real.exp (-2 * τ) / (-τ) ^ 4)
        τ ∧
      deriv smallAmpT3A τ =
        -4 * smallAmpT3A τ + (2 / (-τ)) * smallAmpT3A τ +
          128 * Real.exp (-2 * τ) / (-τ) ^ 4) ∧
    Tendsto (fun τ ↦ smallAmpT3A τ / (64 * Real.exp (-2 * τ) / (-τ) ^ 4)) atBot (𝓝 1) ∧
    Tendsto (fun τ ↦ smallAmpT3A τ * (-τ) ^ 3) (𝓝[<] 0) (𝓝 128) := by
  have hA_eq : smallAmpA2 1 0 = smallAmpT3A := funext fun s ↦ by
    simp [smallAmpA2_def, smallAmpI_def, smallAmpT3A_def]
  refine ⟨fun {τ} hτ ↦ ?_, tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' ?_
    (tendsto_inv_atTop_zero.comp tendsto_neg_atBot_atTop)), smallAmpT3A_zero_limit⟩
  · have hp := (smallAmpA2_ode_and_ibp (T_c := 0) hτ).1 one_ne_zero
    have hderiv : deriv smallAmpT3A τ = -4 * smallAmpT3A τ + (2 / (-τ)) * smallAmpT3A τ +
        128 * Real.exp (-2 * τ) / (-τ) ^ 4 := by
      have hode := hp.2.2.2.1; rw [hA_eq] at hode; dsimp [smallAmpA1] at hode
      simp only [one_pow, one_mul, div_one, zero_sub] at hode
      rw [div_pow, mul_pow, show Real.exp (-τ) ^ 2 = Real.exp (-2 * τ) by
        rw [← Real.exp_nat_mul]; congr 1; ring] at hode; ring_nf at hode ⊢; linarith
    exact ⟨by simpa using hp.1, hderiv ▸ (hA_eq ▸ hp.2.2.1).hasDerivAt, hderiv⟩
  · filter_upwards [Iio_mem_atBot (0 : ℝ)] with τ hτ
    have hbd := ((smallAmpA2_ode_and_ibp (T_c := 0) hτ).1 one_ne_zero).2.2.2.2.2
    rw [hA_eq] at hbd; rw [Real.norm_eq_abs]; simpa using hbd
/-- Timescale 3 moving-coordinate PDE equivalence along the imaginary axis: under
`y = T_c / ε^2 + τ - log(8 / (ε^3 (-τ)^2)) + Y` (`0 < ε`, `τ < 0`),
`∂_τ u_im = -∂_{yy} u_im + u_im^2` iff `∂_τ U + (2 / (-τ) - 1) ∂_Y U = -∂_{YY} U + U^2`. -/
theorem smallAmpT3_pde_iff {u_im : ℝ → ℝ → ℝ} {ε T_c τ Y : ℝ} (hε : 0 < ε) (hτ : τ < 0)
    (hu_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ u_im p.1 p.2)
      (T_c / ε ^ 2 + τ - Real.log (8 / (ε ^ 3 * (-τ) ^ 2)) + Y, τ))
    (hu_y : ∀ᶠ w in 𝓝 (T_c / ε ^ 2 + τ - Real.log (8 / (ε ^ 3 * (-τ) ^ 2)) + Y),
      DifferentiableAt ℝ (fun z ↦ u_im z τ) w)
    (hu_yy : DifferentiableAt ℝ (fun w ↦ deriv (fun z ↦ u_im z τ) w)
      (T_c / ε ^ 2 + τ - Real.log (8 / (ε ^ 3 * (-τ) ^ 2)) + Y)) :
    let y : ℝ := T_c / ε ^ 2 + τ - Real.log (8 / (ε ^ 3 * (-τ) ^ 2)) + Y
    let U : ℝ → ℝ → ℝ := fun Y' s ↦
      u_im (T_c / ε ^ 2 + s - Real.log (8 / (ε ^ 3 * (-s) ^ 2)) + Y') s
    deriv (u_im y) τ = -deriv (deriv (fun w ↦ u_im w τ)) y + (u_im y τ) ^ 2 ↔
      deriv (U Y) τ + (2 / (-τ) - 1) * deriv (fun ξ ↦ U ξ τ) Y =
        -deriv (deriv (fun ξ ↦ U ξ τ)) Y + (U Y τ) ^ 2 := by
  have hquot := (hasDerivAt_const τ (8 : ℝ)).fun_div
    (((hasDerivAt_id' τ).fun_neg.fun_pow 2).const_mul (ε ^ 3))
    (by have := neg_pos.mpr hτ; positivity)
  have hg : HasDerivAt (fun s ↦ T_c / ε ^ 2 + s - Real.log (8 / (ε ^ 3 * (-s) ^ 2)))
      (-(2 / (-τ) - 1)) τ := (((hasDerivAt_const τ (T_c / ε ^ 2)).fun_add
    (hasDerivAt_id' τ)).fun_sub (hquot.log (by have := neg_pos.mpr hτ; positivity))).congr_deriv
    (by simp only [Nat.reduceSub, pow_one]; field_simp [hε.ne', neg_ne_zero.mpr hτ.ne]; ring)
  simpa only [neg_mul, sub_neg_eq_add] using imag_axis_shift_pde_iff hg hu_diff hu_y hu_yy
/-- Timescale 3 `τ → 0⁻` inner profile `V₀(z) = 1 / (1 - exp z)`. -/
def smallAmpT3V0 (z : ℝ) : ℝ := 1 / (1 - Real.exp z)
/-- Definitional unfolding of `smallAmpT3V0`. -/
theorem smallAmpT3V0_def (z : ℝ) : smallAmpT3V0 z = 1 / (1 - Real.exp z) := rfl
/-- `smallAmpT3V0` solves `V₀'(z) + V₀(z) = V₀(z)^2` for `z ≠ 0`. -/
theorem smallAmpT3_V0_sol {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt smallAmpT3V0 (Real.exp z / (1 - Real.exp z) ^ 2) z ∧
      deriv smallAmpT3V0 z + smallAmpT3V0 z = (smallAmpT3V0 z) ^ 2 := by
  have hden : 1 - Real.exp z ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hz (by simpa using congrArg Real.log h.symm)
  have hd : HasDerivAt smallAmpT3V0 (Real.exp z / (1 - Real.exp z) ^ 2) z :=
    ((hasDerivAt_const z (1 : ℝ)).fun_div ((hasDerivAt_const z 1).fun_sub
      (Real.hasDerivAt_exp z)) hden).congr_deriv (by simp)
  exact ⟨hd, by rw [hd.deriv]; dsimp [smallAmpT3V0]; field_simp [hden]; ring⟩
/-- Timescale 4 rescaling equivalence (`t = T_c / ε^2 + λ * τ_hat`, `u = λ⁻¹ * u_hat`,
where `λ = exp(-T_c / ε^2) / ε^3`): `∂_t u = ∂_{xx} u + u^2` iff
`∂_{τ_hat} u_hat = λ * ∂_{xx} u_hat + u_hat^2`. -/
theorem smallAmpT4_pde_iff {u_hat : ℝ → ℝ → ℝ} {x T_c ε τ_hat : ℝ} (hε : 0 < ε)
    (hu_x : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ u_hat z τ_hat) y)
    (hu_xx : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ u_hat z τ_hat) y) x)
    (hu_t : DifferentiableAt ℝ (u_hat x) τ_hat) :
    let lam : ℝ := Real.exp (-T_c / ε ^ 2) / ε ^ 3
    let u : ℝ → ℝ → ℝ := fun y s ↦ lam⁻¹ * u_hat y ((s - T_c / ε ^ 2) / lam)
    let t : ℝ := T_c / ε ^ 2 + lam * τ_hat
    deriv (u x) t = deriv (deriv (fun y ↦ u y t)) x + (u x t) ^ 2 ↔
      deriv (u_hat x) τ_hat =
        lam * deriv (deriv (fun y ↦ u_hat y τ_hat)) x + (u_hat x τ_hat) ^ 2 := by
  dsimp only; set lam : ℝ := Real.exp (-T_c / ε ^ 2) / ε ^ 3
  have hlam : lam ≠ 0 := (div_pos (Real.exp_pos _) (pow_pos hε 3)).ne'
  have harg : (T_c / ε ^ 2 + lam * τ_hat - T_c / ε ^ 2) / lam = τ_hat := by field_simp [hlam]; ring
  have hdt : deriv (fun s ↦ lam⁻¹ * u_hat x ((s - T_c / ε ^ 2) / lam))
      (T_c / ε ^ 2 + lam * τ_hat) = lam⁻¹ ^ 2 * deriv (u_hat x) τ_hat := by
    have h0 := (((harg ▸ hu_t).hasDerivAt.comp (T_c / ε ^ 2 + lam * τ_hat)
      (((hasDerivAt_id' _).sub_const (T_c / ε ^ 2)).div_const lam)).const_mul lam⁻¹)
    dsimp only [Function.comp_def] at h0; rw [h0.deriv, harg]; ring
  have hxx : deriv (deriv (fun y ↦ lam⁻¹ * u_hat y ((T_c / ε ^ 2 + lam * τ_hat -
      T_c / ε ^ 2) / lam))) x = lam⁻¹ * deriv (deriv (fun y ↦ u_hat y τ_hat)) x :=
    ((hu_xx.hasDerivAt.const_mul lam⁻¹).congr_of_eventuallyEq
      (hu_x.mono fun y _ ↦ by simp_rw [harg, deriv_const_mul_field])).deriv
  rw [hdt, hxx, harg]
  constructor <;> intro h <;> { field_simp [hlam] at h ⊢; ring_nf at h ⊢; linarith }
/-- Timescale 4 leading-order solution `u_hat_0(x, τ_hat) = 1 / (-τ_hat - 16 cos x)`. -/
def smallAmpT4Uhat0 (x τ_hat : ℝ) : ℝ := 1 / (-τ_hat - 16 * Real.cos x)
/-- Definitional unfolding of `smallAmpT4Uhat0`. -/
theorem smallAmpT4Uhat0_def (x τ_hat : ℝ) :
    smallAmpT4Uhat0 x τ_hat = 1 / (-τ_hat - 16 * Real.cos x) := rfl
/-- `smallAmpT4Uhat0` solves `∂_{τ_hat} u_hat_0 = u_hat_0^2`, recovers the timescale 4 real
profile in original variables, and satisfies the `arcosh` singularity formula for `16 ≤ s`. -/
theorem smallAmpT4_uhat0_sol :
    (∀ {x τ_hat : ℝ}, -τ_hat - 16 * Real.cos x ≠ 0 →
      HasDerivAt (smallAmpT4Uhat0 x) ((smallAmpT4Uhat0 x τ_hat) ^ 2) τ_hat ∧
        deriv (smallAmpT4Uhat0 x) τ_hat = (smallAmpT4Uhat0 x τ_hat) ^ 2) ∧
    (∀ {ε s x : ℝ}, s - 16 * Real.cos x ≠ 0 →
      ε ^ 3 * Real.exp (4 / ε ^ 2) * smallAmpT4Uhat0 x (-s) =
        ε ^ 3 * Real.exp (4 / ε ^ 2) / (s - 16 * Real.cos x)) ∧
    (∀ {s : ℝ}, 16 ≤ s →
      Real.arcosh (s / 16) = Real.log (s + Real.sqrt (s ^ 2 - 256)) - 4 * Real.log 2) := by
  refine ⟨fun {x τ_hat} hden ↦ ?_, fun {ε s x} _ ↦ ?_, fun {s} hs ↦ ?_⟩
  · have hd : HasDerivAt (smallAmpT4Uhat0 x) ((smallAmpT4Uhat0 x τ_hat) ^ 2) τ_hat :=
      ((hasDerivAt_const τ_hat (1 : ℝ)).fun_div
        ((hasDerivAt_id' τ_hat).fun_neg.sub_const (16 * Real.cos x)) hden).congr_deriv
        (by dsimp [smallAmpT4Uhat0]; field_simp [hden]; ring)
    exact ⟨hd, hd.deriv⟩
  · dsimp [smallAmpT4Uhat0]; rw [neg_neg, mul_one_div]
  · have hsqrt : Real.sqrt ((s / 16) ^ 2 - 1) = Real.sqrt (s ^ 2 - 256) / 16 := by
      rw [show (s / 16) ^ 2 - 1 = (s ^ 2 - 256) / 16 ^ 2 by ring,
        Real.sqrt_div (by nlinarith), Real.sqrt_sq (by norm_num)]
    have hexp : Real.exp (Real.arcosh (s / 16)) = (s + Real.sqrt (s ^ 2 - 256)) / 16 := by
      rw [Real.exp_arcosh ((one_le_div (by norm_num : (0 : ℝ) < 16)).mpr hs), hsqrt]; ring
    rw [← Real.log_exp (Real.arcosh (s / 16)), hexp, Real.log_div
      (by positivity : 0 < s + Real.sqrt (s ^ 2 - 256)).ne' (by norm_num),
      show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
/-- Timescale 5 local spatial expansion `s - 16 cos x = s - 16 + 8 x^2 + O(x^4)` as `x → 0`
and self-similar factorization for `16 < s`. -/
theorem smallAmpT5_blowup_profile (s : ℝ) :
    (∀ x : ℝ, s - 16 * Real.cos x =
        s - 16 + 8 * x ^ 2 + (16 * (1 - Real.cos x - x ^ 2 / 2))) ∧
      ((fun x : ℝ ↦ (s - 16 * Real.cos x) - (s - 16 + 8 * x ^ 2)) =O[𝓝 0]
        fun x : ℝ ↦ x ^ 4) ∧
      (∀ {ε x : ℝ}, 16 < s →
        ε ^ 3 * Real.exp (4 / ε ^ 2) / (s - 16 + 8 * x ^ 2) =
          (ε ^ 3 * Real.exp (4 / ε ^ 2) / (s - 16)) *
            (1 / (1 + 8 * (x / Real.sqrt (s - 16)) ^ 2))) := by
  refine ⟨fun x ↦ by ring, ?_, fun {ε x} hs ↦ ?_⟩
  · have hcos : (fun x : ℝ ↦ 1 - Real.cos x - x ^ 2 / 2) =O[𝓝 0] fun x ↦ x ^ 4 := by
      refine isBigO_iff.mpr ⟨1 / 24, Eventually.of_forall fun x ↦ ?_⟩
      have hsin := Real.sin_sq_eq_half_sub (x / 2); rw [show 2 * (x / 2) = x by ring] at hsin
      have h1 : |x / 2 - Real.sin (x / 2)| ≤ |x| ^ 3 / 48 := (Real.abs_sub_sin_le (x / 2)).trans_eq
        (by rw [abs_div, (abs_of_pos two_pos : |(2 : ℝ)| = 2)]; ring)
      have h2 : |x / 2 + Real.sin (x / 2)| ≤ |x| := (abs_add_le _ _).trans (by
        have hs := Real.abs_sin_le_abs (x := x / 2)
        rw [abs_div, (abs_of_pos two_pos : |(2 : ℝ)| = 2)] at hs ⊢; linarith)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, show 1 - Real.cos x - x ^ 2 / 2 =
        -2 * (x / 2 - Real.sin (x / 2)) * (x / 2 + Real.sin (x / 2)) by linarith,
        abs_mul, abs_mul, abs_neg, (abs_of_pos two_pos : |(2 : ℝ)| = 2), ← pow_abs x 4]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    exact (hcos.const_mul_left 16).congr' (Eventually.of_forall fun x ↦ by ring) EventuallyEq.rfl
  · have hs0 : 0 < s - 16 := sub_pos.mpr hs; rw [div_pow, Real.sq_sqrt hs0.le]; field_simp [hs0.ne']

end Papers.arxiv_2308_03452
