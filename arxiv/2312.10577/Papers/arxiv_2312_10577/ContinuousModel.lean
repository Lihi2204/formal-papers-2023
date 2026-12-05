module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meijie Kong, Hongfei Fu, "A fast fractional
   block-centered finite difference method for two-sided space-fractional diffusion equations on
   general nonuniform grids", arXiv:2312.10577, https://arxiv.org/abs/2312.10577. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import PaperLib.Analysis.SpecialFunctions.RieszFlux
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.NumericalAnalysis.TimeIntegration.ThetaMethod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Continuous Two-Sided Space-Fractional Diffusion Models and Temporal Semi-Discretization

Formalizes the continuous one-dimensional and two-dimensional two-sided variable-coefficient
space-fractional diffusion equations (SFDEs) with fractional Neumann boundary conditions, the
auxiliary nonlocal Fickian flux reformulation and its equivalence with the primal PDE, the
Crank–Nicolson temporal semi-discretization together with its second-order $\mathcal{O}(\tau^2)$
truncation error bound, and exact closed-form analytical flux evaluations on benchmark problems
in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2312_10577.ContinuousSFDE2D`, `Papers.arxiv_2312_10577.flux2DX`,
  `Papers.arxiv_2312_10577.flux2DY`, `Papers.arxiv_2312_10577.IsContinuousSFDE2DSolution`,
  `Papers.arxiv_2312_10577.ContinuousSFDE2D.example5`,
  `Papers.arxiv_2312_10577.example5_isContinuousSFDE2DSolution`: two-dimensional two-sided
  variable-coefficient SFDE problem data, solution predicate, and benchmark instantiation.
- `Papers.arxiv_2312_10577.ContinuousSFDE1D`,
  `Papers.arxiv_2312_10577.leftFracIntegral`, `Papers.arxiv_2312_10577.rightFracIntegral`,
  `Papers.arxiv_2312_10577.auxiliaryFlux`, `Papers.arxiv_2312_10577.auxiliaryFlux_eq`,
  `Papers.arxiv_2312_10577.IsContinuousSFDE1DSolution`,
  `Papers.arxiv_2312_10577.IsFluxSystemSolution`,
  `Papers.arxiv_2312_10577.isContinuousSFDE1DSolution_iff_isFluxSystemSolution`:
  one-dimensional SFDE problem data, Riemann–Liouville fractional integral variables, auxiliary
  flux operator, and equivalence between the primal SFDE and first-order flux system.
- `Papers.arxiv_2312_10577.temporalNode`, `Papers.arxiv_2312_10577.temporalMidpoint`,
  `Papers.arxiv_2312_10577.temporalBackwardDiff`,
  `Papers.arxiv_2312_10577.IsSemiDiscreteCNSolution`,
  `Papers.arxiv_2312_10577.abs_crankNicolson_temporal_truncation_le`: uniform temporal mesh,
  midpoint average, backward Euler difference quotient, Crank–Nicolson semi-discrete solution
  predicate, and second-order temporal truncation estimate.
- `Papers.arxiv_2312_10577.ContinuousSFDE1D.example1`,
  `Papers.arxiv_2312_10577.example1_varpi`,
  `Papers.arxiv_2312_10577.example1_leftFracIntegral_eq`,
  `Papers.arxiv_2312_10577.example1_rightFracIntegral_eq`,
  `Papers.arxiv_2312_10577.example1_auxiliaryFlux_eq`,
  `Papers.arxiv_2312_10577.ContinuousSFDE1D.example2`,
  `Papers.arxiv_2312_10577.example2_varpi`,
  `Papers.arxiv_2312_10577.example2_auxiliaryFlux_eq`,
  `Papers.arxiv_2312_10577.ContinuousSFDE1D.example3`,
  `Papers.arxiv_2312_10577.example3_auxiliaryFlux_eq`: exact analytical flux evaluations and
  solution witnesses for the one-dimensional benchmark models.

## Source correspondence

* `Fast_BCFD.Revision.tex`:
  - `\eqref{model-2d:e1}`–`\eqref{model-2d:e3}`: `ContinuousSFDE2D`, `flux2DX`, `flux2DY`,
    `IsContinuousSFDE2DSolution`.
  - `\eqref{model-1d}`: `ContinuousSFDE1D`, `IsContinuousSFDE1DSolution`.
  - `\eqref{model:flux}`–`\eqref{model:flux:e2}`: `leftFracIntegral`, `rightFracIntegral`,
    `auxiliaryFlux`, `auxiliaryFlux_eq`.
  - `\eqref{equ:rewrite-model-1d}`: `IsFluxSystemSolution`,
    `isContinuousSFDE1DSolution_iff_isFluxSystemSolution`.
  - `\eqref{equ:time-semi-discrete}`: `temporalNode`, `temporalMidpoint`, `temporalBackwardDiff`,
    `IsSemiDiscreteCNSolution`, `abs_crankNicolson_temporal_truncation_le`.
  - `\label{exam:1d-1}`: `ContinuousSFDE1D.example1`, `example1_varpi`,
    `example1_leftFracIntegral_eq`, `example1_rightFracIntegral_eq`, `example1_auxiliaryFlux_eq`.
  - `\label{exam:1d-2}`: `ContinuousSFDE1D.example2`, `example2_varpi`,
    `example2_auxiliaryFlux_eq`.
  - `\label{exam:1d-3}`: `ContinuousSFDE1D.example3`, `example3_auxiliaryFlux_eq`.
  - `\label{exam:2d-1}`: `ContinuousSFDE2D.example5`, `example5_isContinuousSFDE2DSolution`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2312_10577

/-! ### Private Fractional Calculus Helpers on $[0, b]$ -/

private lemma riemannLiouvilleIntegral_zero_pow {α x : ℝ} (hα2 : α < 2) (hx : 0 < x) (k : ℕ) :
    MeasureTheory.riemannLiouvilleIntegral (2 - α) 0 (fun y : ℝ ↦ y ^ k) x =
      (k.factorial : ℝ) / Real.Gamma ((k : ℝ) + 3 - α) * x ^ ((k : ℝ) + 2 - α) := by
  have hcongr : MeasureTheory.riemannLiouvilleIntegral (2 - α) 0 (fun y : ℝ ↦ y ^ k) x =
      MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
        (fun y : ℝ ↦ (y - 0) ^ (k : ℝ)) x := by
    refine MeasureTheory.riemannLiouvilleIntegral_congr fun y _ ↦ ?_
    rw [sub_zero, Real.rpow_natCast]
  rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_sub_rpow (by linarith)
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) hx, sub_zero, Real.Gamma_nat_eq_factorial,
    show (2 - α) + (k : ℝ) + 1 = (k : ℝ) + 3 - α by ring,
    show (2 - α) + (k : ℝ) = (k : ℝ) + 2 - α by ring]

private lemma riemannLiouvilleIntegrable_zero_const_mul_pow {α x : ℝ} (hα2 : α < 2)
    (c : ℝ) (k : ℕ) :
    MeasureTheory.RiemannLiouvilleIntegrable (2 - α) 0 (fun y : ℝ ↦ c * y ^ k) x :=
  MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (by linarith) (by fun_prop)

private lemma riemannLiouvilleIntegral_zero_const_mul_pow {α x : ℝ} (hα2 : α < 2) (hx : 0 < x)
    (c : ℝ) (k : ℕ) :
    MeasureTheory.riemannLiouvilleIntegral (2 - α) 0 (fun y : ℝ ↦ c * y ^ k) x =
      c * ((k.factorial : ℝ) / Real.Gamma ((k : ℝ) + 3 - α) * x ^ ((k : ℝ) + 2 - α)) := by
  change MeasureTheory.riemannLiouvilleIntegral (2 - α) 0 (c • fun y : ℝ ↦ y ^ k) x = _
  rw [MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    riemannLiouvilleIntegral_zero_pow hα2 hx k]

private lemma rpow_mul_rpow_sub (x α : ℝ) (hx : 0 < x) (k : ℕ) :
    x ^ α * x ^ ((k : ℝ) - α) = x ^ k := by
  rw [← Real.rpow_add hx, add_sub_cancel, Real.rpow_natCast]

private lemma hasDerivAt_gamma_rpow (α : ℝ) {x : ℝ} (hx : 0 < x) (m0 m m1 : ℝ) (hm : m - α ≠ 0)
    (hm0 : m0 = m - 1) (hm1 : m1 = m + 1) (K : ℝ) :
    HasDerivAt (fun s : ℝ ↦ K * s ^ (m - α) / Real.Gamma (m1 - α))
      (K * x ^ (m0 - α) / Real.Gamma (m - α)) x := by
  subst hm0 hm1
  have hd : HasDerivAt (fun s : ℝ ↦ (K / Real.Gamma (m + 1 - α)) * s ^ (m - α))
      ((K / Real.Gamma (m + 1 - α)) * (1 * (m - α) * x ^ (m - α - 1))) x :=
    ((hasDerivAt_id' x).rpow_const (p := m - α) (Or.inl hx.ne')).const_mul _
  have hcongr : (fun s : ℝ ↦ K * s ^ (m - α) / Real.Gamma (m + 1 - α)) =
      fun s : ℝ ↦ (K / Real.Gamma (m + 1 - α)) * s ^ (m - α) := by
    ext s; ring
  rw [hcongr]
  refine hd.congr_deriv ?_
  have hgam : Real.Gamma (m + 1 - α) = (m - α) * Real.Gamma (m - α) := by
    rw [show m + 1 - α = (m - α) + 1 by ring]
    exact Real.Gamma_add_one hm
  rw [hgam, show m - α - 1 = m - 1 - α by ring]
  field_simp [hm]

private lemma hasDerivAt_gamma_rpow_comp_sub (α : ℝ) {x : ℝ} (hx : x < 2) (m0 m m1 : ℝ)
    (hm : m - α ≠ 0) (hm0 : m0 = m - 1) (hm1 : m1 = m + 1) (K : ℝ) :
    HasDerivAt (fun s : ℝ ↦ K * (2 - s) ^ (m - α) / Real.Gamma (m1 - α))
      (-(K * (2 - x) ^ (m0 - α) / Real.Gamma (m - α))) x := by
  have hsub : HasDerivAt (fun s : ℝ ↦ 2 - s) (-1) x := (hasDerivAt_id' x).const_sub 2
  exact ((hasDerivAt_gamma_rpow α (sub_pos.mpr hx) m0 m m1 hm hm0 hm1 K).comp x hsub).congr_deriv
    (by ring)

private lemma hasDerivAt_zero_of_abs_le_mul_sq {f : ℝ → ℝ} {C : ℝ}
    (hf0 : f 0 = 0) (hbd : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, |f y| ≤ C * y ^ 2) :
    HasDerivAt f 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hlim : Tendsto (fun t : ℝ ↦ C * |t|) (𝓝[≠] 0) (𝓝 (C * |0|)) :=
    (continuous_const.mul continuous_abs).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simp only [abs_zero, mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1)), self_mem_nhdsWithin] with t ht ht0
  rw [hf0, sub_zero, zero_add, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, ← div_eq_inv_mul]
  rw [div_le_iff₀ (abs_pos.mpr ht0)]
  calc |f t| ≤ C * t ^ 2 := hbd t ht
    _ = C * |t| * |t| := by rw [← sq_abs]; ring

private lemma poly2_rl_left {α x : ℝ} (hα2 : α < 2) (hx : 0 < x) :
    MeasureTheory.riemannLiouvilleIntegral (2 - α) 0 (fun y : ℝ ↦ y ^ 2 * (2 - y) ^ 2) x =
      8 * x ^ (4 - α) / Real.Gamma (5 - α) - 24 * x ^ (5 - α) / Real.Gamma (6 - α) +
        24 * x ^ (6 - α) / Real.Gamma (7 - α) := by
  have hcongr : MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
        (fun y : ℝ ↦ y ^ 2 * (2 - y) ^ 2) x =
      MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
        ((fun y : ℝ ↦ (4 : ℝ) * y ^ 2) +
          ((fun y : ℝ ↦ (-4 : ℝ) * y ^ 3) + (fun y : ℝ ↦ (1 : ℝ) * y ^ 4))) x := by
    refine MeasureTheory.riemannLiouvilleIntegral_congr fun y _ ↦ ?_
    simp only [Pi.add_apply]; ring
  have hi2 := riemannLiouvilleIntegrable_zero_const_mul_pow (x := x) hα2 4 2
  have hi3 := riemannLiouvilleIntegrable_zero_const_mul_pow (x := x) hα2 (-4) 3
  have hi4 := riemannLiouvilleIntegrable_zero_const_mul_pow (x := x) hα2 1 4
  rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_add hi2 (hi3.add hi4),
    MeasureTheory.riemannLiouvilleIntegral_add hi3 hi4,
    riemannLiouvilleIntegral_zero_const_mul_pow hα2 hx 4 2,
    riemannLiouvilleIntegral_zero_const_mul_pow hα2 hx (-4) 3,
    riemannLiouvilleIntegral_zero_const_mul_pow hα2 hx 1 4]
  norm_num [Nat.factorial]
  ring

private lemma poly2_rl_right {α x : ℝ} (hα2 : α < 2) (hx : x < 2) :
    MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 2
        (fun y : ℝ ↦ y ^ 2 * (2 - y) ^ 2) x =
      8 * (2 - x) ^ (4 - α) / Real.Gamma (5 - α) -
        24 * (2 - x) ^ (5 - α) / Real.Gamma (6 - α) +
        24 * (2 - x) ^ (6 - α) / Real.Gamma (7 - α) := by
  rw [MeasureTheory.riemannLiouvilleIntegralRight_eq_left_comp_sub (2 - α) 0 2 _ x,
    show (0 : ℝ) + 2 - x = 2 - x by ring]
  have hcongr : MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
        (fun s : ℝ ↦ (0 + 2 - s) ^ 2 * (2 - (0 + 2 - s)) ^ 2) (2 - x) =
      MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
        (fun s : ℝ ↦ s ^ 2 * (2 - s) ^ 2) (2 - x) :=
    MeasureTheory.riemannLiouvilleIntegral_congr fun s _ ↦ by ring
  rw [hcongr, poly2_rl_left hα2 (sub_pos.mpr hx)]

/-- Auxiliary fractional flux profile $\psi(\alpha, x)$ for $y \mapsto y^2 (2 - y)^2$ on $[0, 2]$.
-/
noncomputable def poly2FluxProfile (α x : ℝ) : ℝ :=
  8 * x ^ (3 - α) / Real.Gamma (4 - α) - 24 * x ^ (4 - α) / Real.Gamma (5 - α) +
    24 * x ^ (5 - α) / Real.Gamma (6 - α)

/-- Spatial derivative $\partial_x \psi(\alpha, x)$ of `poly2FluxProfile` on $(0, 2)$. -/
noncomputable def poly2FluxProfileDeriv (α x : ℝ) : ℝ :=
  8 * x ^ (2 - α) / Real.Gamma (3 - α) - 24 * x ^ (3 - α) / Real.Gamma (4 - α) +
    24 * x ^ (4 - α) / Real.Gamma (5 - α)

private lemma hasDerivAt_poly2FluxProfile {α x : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hx : 0 < x) :
    HasDerivAt (poly2FluxProfile α) (poly2FluxProfileDeriv α x) x := by
  have h1 := hasDerivAt_gamma_rpow α hx 2 3 4 (by linarith) (by norm_num) (by norm_num) 8
  have h2 := hasDerivAt_gamma_rpow α hx 3 4 5 (by linarith) (by norm_num) (by norm_num) 24
  have h3 := hasDerivAt_gamma_rpow α hx 4 5 6 (by linarith) (by norm_num) (by norm_num) 24
  exact (h1.sub h2).add h3

private lemma poly2FluxProfile_zero {α : ℝ} (hα2 : α < 2) : poly2FluxProfile α 0 = 0 := by
  simp [poly2FluxProfile, Real.zero_rpow (by linarith : 3 - α ≠ 0),
    Real.zero_rpow (by linarith : 4 - α ≠ 0), Real.zero_rpow (by linarith : 5 - α ≠ 0)]

private lemma hasDerivAt_poly2_rl_left_pos {α x : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hx : 0 < x) :
    HasDerivAt
      (MeasureTheory.riemannLiouvilleIntegral (2 - α) 0 (fun y : ℝ ↦ y ^ 2 * (2 - y) ^ 2))
      (poly2FluxProfile α x) x := by
  have hev : MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
        (fun y : ℝ ↦ y ^ 2 * (2 - y) ^ 2) =ᶠ[𝓝 x]
      fun s : ℝ ↦ 8 * s ^ (4 - α) / Real.Gamma (5 - α) -
        24 * s ^ (5 - α) / Real.Gamma (6 - α) +
        24 * s ^ (6 - α) / Real.Gamma (7 - α) := by
    filter_upwards [Ioi_mem_nhds hx] with s hs
    exact poly2_rl_left hα2 (mem_Ioi.mp hs)
  have h4 := hasDerivAt_gamma_rpow α hx 3 4 5 (by linarith) (by norm_num) (by norm_num) 8
  have h5 := hasDerivAt_gamma_rpow α hx 4 5 6 (by linarith) (by norm_num) (by norm_num) 24
  have h6 := hasDerivAt_gamma_rpow α hx 5 6 7 (by linarith) (by norm_num) (by norm_num) 24
  exact ((h4.sub h5).add h6).congr_of_eventuallyEq hev

private lemma hasDerivAt_poly2_rl_left_zero {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    HasDerivAt
      (MeasureTheory.riemannLiouvilleIntegral (2 - α) 0 (fun y : ℝ ↦ y ^ 2 * (2 - y) ^ 2))
      0 0 := by
  have hG5 : 0 < Real.Gamma (5 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hG6 : 0 < Real.Gamma (6 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hG7 : 0 < Real.Gamma (7 - α) := Real.Gamma_pos_of_pos (by linarith)
  let C : ℝ := 8 / Real.Gamma (5 - α) + 24 / Real.Gamma (6 - α) + 24 / Real.Gamma (7 - α)
  refine hasDerivAt_zero_of_abs_le_mul_sq (C := C)
    (MeasureTheory.riemannLiouvilleIntegral_of_le le_rfl _) ?_
  intro y hy
  rcases le_or_gt y 0 with hy0 | hy0
  · rw [MeasureTheory.riemannLiouvilleIntegral_of_le hy0 _, abs_zero]; positivity
  · rw [poly2_rl_left hα2 hy0]
    have hp : ∀ (k : ℕ) (m : ℝ), 2 ≤ k → m = (k : ℝ) + 2 → y ^ (m - α) ≤ y ^ 2 :=
      fun k m hk hm ↦ by
        subst hm
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        rw [show ((k : ℝ) + 2) - α = 2 + ((k : ℝ) - α) by ring, Real.rpow_add hy0,
          Real.rpow_two]
        exact mul_le_of_le_one_right (sq_nonneg y) (Real.rpow_le_one hy0.le hy.2.le (by linarith))
    have hp4 := hp 2 4 (by norm_num) (by norm_num)
    have hp5 := hp 3 5 (by norm_num) (by norm_num)
    have hp6 := hp 4 6 (by norm_num) (by norm_num)
    have hp4_nn : 0 ≤ y ^ (4 - α) := Real.rpow_nonneg hy0.le _
    have hp5_nn : 0 ≤ y ^ (5 - α) := Real.rpow_nonneg hy0.le _
    have hp6_nn : 0 ≤ y ^ (6 - α) := Real.rpow_nonneg hy0.le _
    calc |8 * y ^ (4 - α) / Real.Gamma (5 - α) - 24 * y ^ (5 - α) / Real.Gamma (6 - α) +
            24 * y ^ (6 - α) / Real.Gamma (7 - α)|
        ≤ |8 * y ^ (4 - α) / Real.Gamma (5 - α) - 24 * y ^ (5 - α) / Real.Gamma (6 - α)| +
            |24 * y ^ (6 - α) / Real.Gamma (7 - α)| := abs_add_le _ _
      _ ≤ (|8 * y ^ (4 - α) / Real.Gamma (5 - α)| + |24 * y ^ (5 - α) / Real.Gamma (6 - α)|) +
            |24 * y ^ (6 - α) / Real.Gamma (7 - α)| := by gcongr; exact abs_sub _ _
      _ = 8 / Real.Gamma (5 - α) * y ^ (4 - α) + 24 / Real.Gamma (6 - α) * y ^ (5 - α) +
            24 / Real.Gamma (7 - α) * y ^ (6 - α) := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
            abs_of_nonneg (by positivity)]
          ring
      _ ≤ 8 / Real.Gamma (5 - α) * y ^ 2 + 24 / Real.Gamma (6 - α) * y ^ 2 +
            24 / Real.Gamma (7 - α) * y ^ 2 := by gcongr
      _ = C * y ^ 2 := by dsimp [C]; ring

private lemma hasDerivAt_poly2_rl_right_lt {α x : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hx : x < 2) :
    HasDerivAt
      (MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 2 (fun y : ℝ ↦ y ^ 2 * (2 - y) ^ 2))
      (-poly2FluxProfile α (2 - x)) x := by
  have hev : MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 2
        (fun y : ℝ ↦ y ^ 2 * (2 - y) ^ 2) =ᶠ[𝓝 x]
      fun s : ℝ ↦ 8 * (2 - s) ^ (4 - α) / Real.Gamma (5 - α) -
        24 * (2 - s) ^ (5 - α) / Real.Gamma (6 - α) +
        24 * (2 - s) ^ (6 - α) / Real.Gamma (7 - α) := by
    filter_upwards [Iio_mem_nhds hx] with s hs
    exact poly2_rl_right hα2 (mem_Iio.mp hs)
  have h4 := hasDerivAt_gamma_rpow_comp_sub α hx 3 4 5 (by linarith) (by norm_num) (by norm_num) 8
  have h5 := hasDerivAt_gamma_rpow_comp_sub α hx 4 5 6 (by linarith) (by norm_num) (by norm_num) 24
  have h6 := hasDerivAt_gamma_rpow_comp_sub α hx 5 6 7 (by linarith) (by norm_num) (by norm_num) 24
  refine ((h4.sub h5).add h6).congr_of_eventuallyEq hev |>.congr_deriv ?_
  simp only [poly2FluxProfile]
  ring

private lemma hasDerivAt_poly2_rl_right_two {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    HasDerivAt
      (MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 2 (fun y : ℝ ↦ y ^ 2 * (2 - y) ^ 2))
      0 2 := by
  have heq : MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 2
        (fun y : ℝ ↦ y ^ 2 * (2 - y) ^ 2) =
      fun s : ℝ ↦ MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
        (fun y : ℝ ↦ y ^ 2 * (2 - y) ^ 2) (2 - s) := by
    ext s
    rw [MeasureTheory.riemannLiouvilleIntegralRight_eq_left_comp_sub (2 - α) 0 2 _ s,
      show (0 : ℝ) + 2 - s = 2 - s by ring]
    exact MeasureTheory.riemannLiouvilleIntegral_congr fun y _ ↦ by ring
  rw [heq]
  have hcomp := (hasDerivAt_poly2_rl_left_zero hα1 hα2).comp_of_eq (2 : ℝ)
    ((hasDerivAt_id' (2 : ℝ)).const_sub 2) (by norm_num)
  rw [zero_mul] at hcomp
  exact hcomp

private lemma rieszFlux_poly2_Icc {α γ x : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hx : x ∈ Set.Icc (0 : ℝ) 2) :
    MeasureTheory.rieszFickianFlux α γ 0 2 (fun _ ↦ 1) (fun _ ↦ 1)
        (fun y : ℝ ↦ y ^ 2 * (2 - y) ^ 2) x =
      γ * poly2FluxProfile α x - (1 - γ) * poly2FluxProfile α (2 - x) := by
  rw [MeasureTheory.rieszFickianFlux_def, mul_one, mul_one]
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [(hasDerivAt_poly2_rl_left_zero hα1 hα2).deriv,
      (hasDerivAt_poly2_rl_right_lt hα1 hα2 (by norm_num)).deriv, poly2FluxProfile_zero hα2]
    ring
  · rcases eq_or_lt_of_le hx.2 with rfl | hx2
    · rw [(hasDerivAt_poly2_rl_left_pos hα1 hα2 hx0).deriv,
        (hasDerivAt_poly2_rl_right_two hα1 hα2).deriv, sub_self, poly2FluxProfile_zero hα2]
      ring
    · rw [(hasDerivAt_poly2_rl_left_pos hα1 hα2 hx0).deriv,
        (hasDerivAt_poly2_rl_right_lt hα1 hα2 hx2).deriv]
      ring

/-! ### 1. Two-Dimensional Continuous Variable-Coefficient SFDE -/

/-- Problem specification for the two-dimensional two-sided variable-coefficient space-fractional
diffusion equation on $\Omega = (a, b) \times (c, d)$ over $(0, T]$ with fractional orders
$\alpha, \beta \in (1, 2)$, skewness weights $\gamma, \theta \in [0, 1]$, directional
diffusivities $K^{x,L}, K^{x,R}, K^{y,L}, K^{y,R}$, initial datum $u^o$, fractional Neumann
boundary fluxes $\phi^x, \varphi^x, \phi^y, \varphi^y$, and source term $f$. -/
structure ContinuousSFDE2D where
  /-- Left spatial endpoint in the $x$-direction. -/
  a : ℝ
  /-- Right spatial endpoint in the $x$-direction. -/
  b : ℝ
  /-- Lower spatial endpoint in the $y$-direction. -/
  c : ℝ
  /-- Upper spatial endpoint in the $y$-direction. -/
  d : ℝ
  /-- Final time horizon. -/
  T : ℝ
  /-- Space-fractional diffusion order along $x$. -/
  α : ℝ
  /-- Space-fractional diffusion order along $y$. -/
  β : ℝ
  /-- Left-to-right skewness weight along $x$. -/
  γ : ℝ
  /-- Lower-to-upper skewness weight along $y$. -/
  θ : ℝ
  /-- Ordering of the $x$-interval endpoints. -/
  hab : a < b
  /-- Ordering of the $y$-interval endpoints. -/
  hcd : c < d
  /-- Positivity of the time horizon. -/
  hT : 0 < T
  /-- Lower bound $\alpha > 1$. -/
  hα1 : 1 < α
  /-- Upper bound $\alpha < 2$. -/
  hα2 : α < 2
  /-- Lower bound $\beta > 1$. -/
  hβ1 : 1 < β
  /-- Upper bound $\beta < 2$. -/
  hβ2 : β < 2
  /-- Nonnegativity $\gamma \ge 0$. -/
  hγ0 : 0 ≤ γ
  /-- Upper bound $\gamma \le 1$. -/
  hγ1 : γ ≤ 1
  /-- Nonnegativity $\theta \ge 0$. -/
  hθ0 : 0 ≤ θ
  /-- Upper bound $\theta \le 1$. -/
  hθ1 : θ ≤ 1
  /-- Left-sided diffusion coefficient along $x$. -/
  K_xL : ℝ → ℝ → ℝ → ℝ
  /-- Right-sided diffusion coefficient along $x$. -/
  K_xR : ℝ → ℝ → ℝ → ℝ
  /-- Left-sided diffusion coefficient along $y$. -/
  K_yL : ℝ → ℝ → ℝ → ℝ
  /-- Right-sided diffusion coefficient along $y$. -/
  K_yR : ℝ → ℝ → ℝ → ℝ
  /-- Initial condition $u^o(x, y)$ on $[a, b] \times [c, d]$. -/
  u0 : ℝ → ℝ → ℝ
  /-- Fractional Neumann flux datum at $x = a$. -/
  phi_x : ℝ → ℝ → ℝ
  /-- Fractional Neumann flux datum at $x = b$. -/
  varphi_x : ℝ → ℝ → ℝ
  /-- Fractional Neumann flux datum at $y = c$. -/
  phi_y : ℝ → ℝ → ℝ
  /-- Fractional Neumann flux datum at $y = d$. -/
  varphi_y : ℝ → ℝ → ℝ
  /-- Distributed source function $f(x, y, t)$. -/
  f : ℝ → ℝ → ℝ → ℝ

/-- Weighted Riesz–Fickian fractional flux $\mathcal{D}_\gamma^{x,\alpha} u(x, y, t)$ along the
$x$-direction for a two-dimensional problem `P`. -/
noncomputable def flux2DX (P : ContinuousSFDE2D) (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  MeasureTheory.rieszFickianFlux P.α P.γ P.a P.b
    (fun x' ↦ P.K_xL x' y t) (fun x' ↦ P.K_xR x' y t) (fun x' ↦ u x' y t) x

/-- Definitional unfolding of `flux2DX`. -/
lemma flux2DX_def (P : ContinuousSFDE2D) (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    flux2DX P u x y t = MeasureTheory.rieszFickianFlux P.α P.γ P.a P.b
      (fun x' ↦ P.K_xL x' y t) (fun x' ↦ P.K_xR x' y t) (fun x' ↦ u x' y t) x := rfl

/-- Weighted Riesz–Fickian fractional flux $\mathcal{D}_\theta^{y,\beta} u(x, y, t)$ along the
$y$-direction for a two-dimensional problem `P`. -/
noncomputable def flux2DY (P : ContinuousSFDE2D) (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  MeasureTheory.rieszFickianFlux P.β P.θ P.c P.d
    (fun y' ↦ P.K_yL x y' t) (fun y' ↦ P.K_yR x y' t) (fun y' ↦ u x y' t) y

/-- Definitional unfolding of `flux2DY`. -/
lemma flux2DY_def (P : ContinuousSFDE2D) (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    flux2DY P u x y t = MeasureTheory.rieszFickianFlux P.β P.θ P.c P.d
      (fun y' ↦ P.K_yL x y' t) (fun y' ↦ P.K_yR x y' t) (fun y' ↦ u x y' t) y := rfl

/-- Classical solution predicate for the two-dimensional two-sided space-fractional diffusion
equation with fractional Neumann boundary conditions and initial datum. -/
def IsContinuousSFDE2DSolution (P : ContinuousSFDE2D) (u : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Ioo P.a P.b, ∀ y ∈ Set.Ioo P.c P.d, ∀ t ∈ Set.Ioc 0 P.T,
    deriv (fun s ↦ u x y s) t -
      deriv (fun x' ↦ flux2DX P u x' y t) x -
      deriv (fun y' ↦ flux2DY P u x y' t) y = P.f x y t) ∧
  (∀ y ∈ Set.Icc P.c P.d, ∀ t ∈ Set.Icc 0 P.T,
    flux2DX P u P.a y t = P.phi_x y t ∧ flux2DX P u P.b y t = P.varphi_x y t) ∧
  (∀ x ∈ Set.Icc P.a P.b, ∀ t ∈ Set.Icc 0 P.T,
    flux2DY P u x P.c t = P.phi_y x t ∧ flux2DY P u x P.d t = P.varphi_y x t) ∧
  (∀ x ∈ Set.Icc P.a P.b, ∀ y ∈ Set.Icc P.c P.d, u x y 0 = P.u0 x y)

/-- Unfolding equivalence for `IsContinuousSFDE2DSolution`. -/
lemma isContinuousSFDE2DSolution_iff (P : ContinuousSFDE2D) (u : ℝ → ℝ → ℝ → ℝ) :
    IsContinuousSFDE2DSolution P u ↔
      (∀ x ∈ Set.Ioo P.a P.b, ∀ y ∈ Set.Ioo P.c P.d, ∀ t ∈ Set.Ioc 0 P.T,
        deriv (fun s ↦ u x y s) t -
          deriv (fun x' ↦ flux2DX P u x' y t) x -
          deriv (fun y' ↦ flux2DY P u x y' t) y = P.f x y t) ∧
      (∀ y ∈ Set.Icc P.c P.d, ∀ t ∈ Set.Icc 0 P.T,
        flux2DX P u P.a y t = P.phi_x y t ∧ flux2DX P u P.b y t = P.varphi_x y t) ∧
      (∀ x ∈ Set.Icc P.a P.b, ∀ t ∈ Set.Icc 0 P.T,
        flux2DY P u x P.c t = P.phi_y x t ∧ flux2DY P u x P.d t = P.varphi_y x t) ∧
      (∀ x ∈ Set.Icc P.a P.b, ∀ y ∈ Set.Icc P.c P.d, u x y 0 = P.u0 x y) := Iff.rfl

/-- Concrete non-degenerate two-dimensional benchmark SFDE on $[0, 2]^2 \times [0, 1]$ with unit
diffusivities and smooth separable solution $u(x, y, t) = e^t x^2 (2 - x)^2 y^2 (2 - y)^2$. -/
noncomputable def ContinuousSFDE2D.example5 (α β γ θ : ℝ)
    (hα1 : 1 < α) (hα2 : α < 2) (hβ1 : 1 < β) (hβ2 : β < 2)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : ContinuousSFDE2D where
  a := 0
  b := 2
  c := 0
  d := 2
  T := 1
  α := α
  β := β
  γ := γ
  θ := θ
  hab := by norm_num
  hcd := by norm_num
  hT := zero_lt_one
  hα1 := hα1
  hα2 := hα2
  hβ1 := hβ1
  hβ2 := hβ2
  hγ0 := hγ0
  hγ1 := hγ1
  hθ0 := hθ0
  hθ1 := hθ1
  K_xL := fun _ _ _ ↦ 1
  K_xR := fun _ _ _ ↦ 1
  K_yL := fun _ _ _ ↦ 1
  K_yR := fun _ _ _ ↦ 1
  u0 := fun x y ↦ x ^ 2 * (2 - x) ^ 2 * y ^ 2 * (2 - y) ^ 2
  phi_x := fun y t ↦ -(1 - γ) * Real.exp t * y ^ 2 * (2 - y) ^ 2 * poly2FluxProfile α 2
  varphi_x := fun y t ↦ γ * Real.exp t * y ^ 2 * (2 - y) ^ 2 * poly2FluxProfile α 2
  phi_y := fun x t ↦ -(1 - θ) * Real.exp t * x ^ 2 * (2 - x) ^ 2 * poly2FluxProfile β 2
  varphi_y := fun x t ↦ θ * Real.exp t * x ^ 2 * (2 - x) ^ 2 * poly2FluxProfile β 2
  f := fun x y t ↦ Real.exp t * (x ^ 2 * (2 - x) ^ 2 * y ^ 2 * (2 - y) ^ 2 -
    y ^ 2 * (2 - y) ^ 2 * (γ * poly2FluxProfileDeriv α x +
      (1 - γ) * poly2FluxProfileDeriv α (2 - x)) -
    x ^ 2 * (2 - x) ^ 2 * (θ * poly2FluxProfileDeriv β y +
      (1 - θ) * poly2FluxProfileDeriv β (2 - y)))

private lemma flux2DX_example5_eq {α β γ θ x y t : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hβ1 : 1 < β) (hβ2 : β < 2)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 2) :
    flux2DX (ContinuousSFDE2D.example5 α β γ θ hα1 hα2 hβ1 hβ2 hγ0 hγ1 hθ0 hθ1)
        (fun x' y' t' ↦ Real.exp t' * x' ^ 2 * (2 - x') ^ 2 * y' ^ 2 * (2 - y') ^ 2) x y t =
      Real.exp t * y ^ 2 * (2 - y) ^ 2 *
        (γ * poly2FluxProfile α x - (1 - γ) * poly2FluxProfile α (2 - x)) := by
  rw [flux2DX_def]
  dsimp [ContinuousSFDE2D.example5]
  have hu : (fun x' : ℝ ↦ Real.exp t * x' ^ 2 * (2 - x') ^ 2 * y ^ 2 * (2 - y) ^ 2) =
      (Real.exp t * y ^ 2 * (2 - y) ^ 2) • fun x' : ℝ ↦ x' ^ 2 * (2 - x') ^ 2 := by
    ext x'; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hu, MeasureTheory.rieszFickianFlux_const_smul, rieszFlux_poly2_Icc hα1 hα2 hx]

private lemma flux2DY_example5_eq {α β γ θ x y t : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hβ1 : 1 < β) (hβ2 : β < 2)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 2) :
    flux2DY (ContinuousSFDE2D.example5 α β γ θ hα1 hα2 hβ1 hβ2 hγ0 hγ1 hθ0 hθ1)
        (fun x' y' t' ↦ Real.exp t' * x' ^ 2 * (2 - x') ^ 2 * y' ^ 2 * (2 - y') ^ 2) x y t =
      Real.exp t * x ^ 2 * (2 - x) ^ 2 *
        (θ * poly2FluxProfile β y - (1 - θ) * poly2FluxProfile β (2 - y)) := by
  rw [flux2DY_def]
  dsimp [ContinuousSFDE2D.example5]
  have hu : (fun y' : ℝ ↦ Real.exp t * x ^ 2 * (2 - x) ^ 2 * y' ^ 2 * (2 - y') ^ 2) =
      (Real.exp t * x ^ 2 * (2 - x) ^ 2) • fun y' : ℝ ↦ y' ^ 2 * (2 - y') ^ 2 := by
    ext y'; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hu, MeasureTheory.rieszFickianFlux_const_smul, rieszFlux_poly2_Icc hβ1 hβ2 hy]

/-- Verification that $u(x, y, t) = e^t x^2 (2 - x)^2 y^2 (2 - y)^2$ is a classical solution
of `ContinuousSFDE2D.example5`, establishing joint non-vacuity of `ContinuousSFDE2D` and
`IsContinuousSFDE2DSolution`. -/
theorem example5_isContinuousSFDE2DSolution {α β γ θ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hβ1 : 1 < β) (hβ2 : β < 2)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsContinuousSFDE2DSolution
      (ContinuousSFDE2D.example5 α β γ θ hα1 hα2 hβ1 hβ2 hγ0 hγ1 hθ0 hθ1)
      (fun x y t ↦ Real.exp t * x ^ 2 * (2 - x) ^ 2 * y ^ 2 * (2 - y) ^ 2) := by
  set P := ContinuousSFDE2D.example5 α β γ θ hα1 hα2 hβ1 hβ2 hγ0 hγ1 hθ0 hθ1
  set u : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ Real.exp t * x ^ 2 * (2 - x) ^ 2 * y ^ 2 * (2 - y) ^ 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx y hy t _
    dsimp [P, ContinuousSFDE2D.example5] at hx hy
    have hdt : deriv (fun s ↦ u x y s) t = u x y t := by
      have hd := (Real.hasDerivAt_exp t).mul_const (x ^ 2 * (2 - x) ^ 2 * y ^ 2 * (2 - y) ^ 2)
      have hcongr : (fun s ↦ u x y s) =
          fun s ↦ Real.exp s * (x ^ 2 * (2 - x) ^ 2 * y ^ 2 * (2 - y) ^ 2) := by
        ext s; dsimp [u]; ring
      rw [hcongr, hd.deriv]
      dsimp [u]; ring
    have hevX : (fun x' ↦ flux2DX P u x' y t) =ᶠ[𝓝 x]
        fun x' ↦ Real.exp t * y ^ 2 * (2 - y) ^ 2 *
          (γ * poly2FluxProfile α x' - (1 - γ) * poly2FluxProfile α (2 - x')) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with x' hx'
      exact flux2DX_example5_eq hα1 hα2 hβ1 hβ2 hγ0 hγ1 hθ0 hθ1 (Ioo_subset_Icc_self hx')
    have hdX_sub := ((hasDerivAt_poly2FluxProfile hα1 hα2 (sub_pos.mpr hx.2)).comp x
      ((hasDerivAt_id' x).const_sub 2)).congr_deriv
      (by ring : poly2FluxProfileDeriv α (2 - x) * -1 = -poly2FluxProfileDeriv α (2 - x))
    have hdX : HasDerivAt (fun x' ↦ Real.exp t * y ^ 2 * (2 - y) ^ 2 *
          (γ * poly2FluxProfile α x' - (1 - γ) * poly2FluxProfile α (2 - x')))
        (Real.exp t * y ^ 2 * (2 - y) ^ 2 *
          (γ * poly2FluxProfileDeriv α x + (1 - γ) * poly2FluxProfileDeriv α (2 - x))) x :=
      ((((hasDerivAt_poly2FluxProfile hα1 hα2 hx.1).const_mul γ).sub
        (hdX_sub.const_mul (1 - γ))).const_mul (Real.exp t * y ^ 2 * (2 - y) ^ 2)).congr_deriv
        (by ring)
    have hevY : (fun y' ↦ flux2DY P u x y' t) =ᶠ[𝓝 y]
        fun y' ↦ Real.exp t * x ^ 2 * (2 - x) ^ 2 *
          (θ * poly2FluxProfile β y' - (1 - θ) * poly2FluxProfile β (2 - y')) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with y' hy'
      exact flux2DY_example5_eq hα1 hα2 hβ1 hβ2 hγ0 hγ1 hθ0 hθ1 (Ioo_subset_Icc_self hy')
    have hdY_sub := ((hasDerivAt_poly2FluxProfile hβ1 hβ2 (sub_pos.mpr hy.2)).comp y
      ((hasDerivAt_id' y).const_sub 2)).congr_deriv
      (by ring : poly2FluxProfileDeriv β (2 - y) * -1 = -poly2FluxProfileDeriv β (2 - y))
    have hdY : HasDerivAt (fun y' ↦ Real.exp t * x ^ 2 * (2 - x) ^ 2 *
          (θ * poly2FluxProfile β y' - (1 - θ) * poly2FluxProfile β (2 - y')))
        (Real.exp t * x ^ 2 * (2 - x) ^ 2 *
          (θ * poly2FluxProfileDeriv β y + (1 - θ) * poly2FluxProfileDeriv β (2 - y))) y :=
      ((((hasDerivAt_poly2FluxProfile hβ1 hβ2 hy.1).const_mul θ).sub
        (hdY_sub.const_mul (1 - θ))).const_mul (Real.exp t * x ^ 2 * (2 - x) ^ 2)).congr_deriv
        (by ring)
    rw [hdt, (hdX.congr_of_eventuallyEq hevX).deriv, (hdY.congr_of_eventuallyEq hevY).deriv]
    dsimp [P, u, ContinuousSFDE2D.example5]
    ring
  · intro y _ t _
    refine ⟨?_, ?_⟩
    · change flux2DX P u 0 y t = _
      rw [flux2DX_example5_eq hα1 hα2 hβ1 hβ2 hγ0 hγ1 hθ0 hθ1 ⟨le_rfl, by norm_num⟩,
        poly2FluxProfile_zero hα2, sub_zero]
      change _ = -(1 - γ) * Real.exp t * y ^ 2 * (2 - y) ^ 2 * poly2FluxProfile α 2
      ring
    · change flux2DX P u 2 y t = _
      rw [flux2DX_example5_eq hα1 hα2 hβ1 hβ2 hγ0 hγ1 hθ0 hθ1 ⟨by norm_num, le_rfl⟩,
        sub_self, poly2FluxProfile_zero hα2]
      change _ = γ * Real.exp t * y ^ 2 * (2 - y) ^ 2 * poly2FluxProfile α 2
      ring
  · intro x _ t _
    refine ⟨?_, ?_⟩
    · change flux2DY P u x 0 t = _
      rw [flux2DY_example5_eq hα1 hα2 hβ1 hβ2 hγ0 hγ1 hθ0 hθ1 ⟨le_rfl, by norm_num⟩,
        poly2FluxProfile_zero hβ2, sub_zero]
      change _ = -(1 - θ) * Real.exp t * x ^ 2 * (2 - x) ^ 2 * poly2FluxProfile β 2
      ring
    · change flux2DY P u x 2 t = _
      rw [flux2DY_example5_eq hα1 hα2 hβ1 hβ2 hγ0 hγ1 hθ0 hθ1 ⟨by norm_num, le_rfl⟩,
        sub_self, poly2FluxProfile_zero hβ2]
      change _ = θ * Real.exp t * x ^ 2 * (2 - x) ^ 2 * poly2FluxProfile β 2
      ring
  · intro x _ y _
    simp [P, u, ContinuousSFDE2D.example5]

/-! ### 2. One-Dimensional Continuous SFDE, Auxiliary Flux, and Flux-System Equivalence -/

/-- Problem specification for the one-dimensional two-sided variable-coefficient space-fractional
diffusion equation on $(a, b) \times (0, T]$ with fractional order $\alpha \in (1, 2)$,
skewness weight $\gamma \in [0, 1]$, diffusivities $K^L, K^R$, initial datum $u^o$, fractional
Neumann boundary fluxes $\phi, \varphi$, and source term $f$. -/
structure ContinuousSFDE1D where
  /-- Left spatial endpoint. -/
  a : ℝ
  /-- Right spatial endpoint. -/
  b : ℝ
  /-- Final time horizon. -/
  T : ℝ
  /-- Space-fractional diffusion order. -/
  α : ℝ
  /-- Left-to-right skewness weight. -/
  γ : ℝ
  /-- Ordering of the spatial endpoints. -/
  hab : a < b
  /-- Positivity of the time horizon. -/
  hT : 0 < T
  /-- Lower bound $\alpha > 1$. -/
  hα1 : 1 < α
  /-- Upper bound $\alpha < 2$. -/
  hα2 : α < 2
  /-- Nonnegativity $\gamma \ge 0$. -/
  hγ0 : 0 ≤ γ
  /-- Upper bound $\gamma \le 1$. -/
  hγ1 : γ ≤ 1
  /-- Left-sided diffusion coefficient $K^L(x, t)$. -/
  K_L : ℝ → ℝ → ℝ
  /-- Right-sided diffusion coefficient $K^R(x, t)$. -/
  K_R : ℝ → ℝ → ℝ
  /-- Initial condition $u^o(x)$ on $[a, b]$. -/
  u0 : ℝ → ℝ
  /-- Left fractional Neumann boundary datum $\phi(t)$. -/
  phi : ℝ → ℝ
  /-- Right fractional Neumann boundary datum $\varphi(t)$. -/
  varphi : ℝ → ℝ
  /-- Distributed source function $f(x, t)$. -/
  f : ℝ → ℝ → ℝ

/-- Left-sided Riemann–Liouville fractional integral $g^L(x, t) = {}_a\mathcal{J}_x^{2 - \alpha}
u(x, t)$ associated with a one-dimensional SFDE problem `P`. -/
noncomputable def leftFracIntegral (P : ContinuousSFDE1D) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  MeasureTheory.riemannLiouvilleIntegral (2 - P.α) P.a (fun s ↦ u s t) x

/-- Definitional unfolding of `leftFracIntegral`. -/
lemma leftFracIntegral_def (P : ContinuousSFDE1D) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    leftFracIntegral P u x t =
      MeasureTheory.riemannLiouvilleIntegral (2 - P.α) P.a (fun s ↦ u s t) x := rfl

/-- Right-sided Riemann–Liouville fractional integral $g^R(x, t) = {}_x\mathcal{J}_b^{2 - \alpha}
u(x, t)$ associated with a one-dimensional SFDE problem `P`. -/
noncomputable def rightFracIntegral (P : ContinuousSFDE1D) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  MeasureTheory.riemannLiouvilleIntegralRight (2 - P.α) P.b (fun s ↦ u s t) x

/-- Definitional unfolding of `rightFracIntegral`. -/
lemma rightFracIntegral_def (P : ContinuousSFDE1D) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    rightFracIntegral P u x t =
      MeasureTheory.riemannLiouvilleIntegralRight (2 - P.α) P.b (fun s ↦ u s t) x := rfl

/-- Auxiliary fractional flux $p(x, t) = \gamma K^L(x, t)\,\partial_x g^L(x, t) +
(1 - \gamma) K^R(x, t)\,\partial_x g^R(x, t)$ for a one-dimensional SFDE problem `P`. -/
noncomputable def auxiliaryFlux (P : ContinuousSFDE1D) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  P.γ * P.K_L x t * deriv (fun s ↦ leftFracIntegral P u s t) x +
    (1 - P.γ) * P.K_R x t * deriv (fun s ↦ rightFracIntegral P u s t) x

/-- Definitional unfolding of `auxiliaryFlux`. -/
lemma auxiliaryFlux_def (P : ContinuousSFDE1D) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    auxiliaryFlux P u x t =
      P.γ * P.K_L x t * deriv (fun s ↦ leftFracIntegral P u s t) x +
        (1 - P.γ) * P.K_R x t * deriv (fun s ↦ rightFracIntegral P u s t) x := rfl

/-- Identification of `auxiliaryFlux` with `MeasureTheory.rieszFickianFlux`. -/
theorem auxiliaryFlux_eq (P : ContinuousSFDE1D) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    auxiliaryFlux P u x t =
      MeasureTheory.rieszFickianFlux P.α P.γ P.a P.b
        (fun s ↦ P.K_L s t) (fun s ↦ P.K_R s t) (fun s ↦ u s t) x := rfl

/-- Classical solution predicate for the primal one-dimensional two-sided SFDE with fractional
Neumann boundary conditions and initial datum. -/
def IsContinuousSFDE1DSolution (P : ContinuousSFDE1D) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Ioo P.a P.b, ∀ t ∈ Set.Ioc 0 P.T,
    deriv (fun s ↦ u x s) t -
      deriv (fun s ↦ MeasureTheory.rieszFickianFlux P.α P.γ P.a P.b
        (fun y ↦ P.K_L y t) (fun y ↦ P.K_R y t) (fun y ↦ u y t) s) x = P.f x t) ∧
  (∀ t ∈ Set.Icc 0 P.T,
    MeasureTheory.rieszFickianFlux P.α P.γ P.a P.b
      (fun y ↦ P.K_L y t) (fun y ↦ P.K_R y t) (fun y ↦ u y t) P.a = P.phi t ∧
    MeasureTheory.rieszFickianFlux P.α P.γ P.a P.b
      (fun y ↦ P.K_L y t) (fun y ↦ P.K_R y t) (fun y ↦ u y t) P.b = P.varphi t) ∧
  (∀ x ∈ Set.Icc P.a P.b, u x 0 = P.u0 x)

/-- Solution predicate for the reformulated first-order flux system in terms of the primal
variable `u` and its auxiliary fractional flux `auxiliaryFlux P u`. -/
def IsFluxSystemSolution (P : ContinuousSFDE1D) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Ioo P.a P.b, ∀ t ∈ Set.Ioc 0 P.T,
    deriv (fun s ↦ u x s) t - deriv (fun s ↦ auxiliaryFlux P u s t) x = P.f x t) ∧
  (∀ t ∈ Set.Icc 0 P.T,
    auxiliaryFlux P u P.a t = P.phi t ∧ auxiliaryFlux P u P.b t = P.varphi t) ∧
  (∀ x ∈ Set.Icc P.a P.b, u x 0 = P.u0 x)

/-- Exact equivalence between solutions of the primal one-dimensional two-sided SFDE and solutions
of the reformulated first-order flux system. -/
theorem isContinuousSFDE1DSolution_iff_isFluxSystemSolution
    (P : ContinuousSFDE1D) (u : ℝ → ℝ → ℝ) :
    IsContinuousSFDE1DSolution P u ↔ IsFluxSystemSolution P u := by
  simp only [IsContinuousSFDE1DSolution, IsFluxSystemSolution, auxiliaryFlux_eq]

/-! ### 3. Crank–Nicolson Temporal Semi-Discretization and Truncation Estimate -/

/-- Uniform temporal partition node $t_n = n \tau$ on $[0, T]$ with step size $\tau = T / N$. -/
noncomputable def temporalNode (T : ℝ) (N n : ℕ) : ℝ :=
  (n : ℝ) * (T / (N : ℝ))

/-- Definitional unfolding of `temporalNode`. -/
lemma temporalNode_def (T : ℝ) (N n : ℕ) :
    temporalNode T N n = (n : ℝ) * (T / (N : ℝ)) := rfl

@[simp, grind =] lemma temporalNode_zero (T : ℝ) (N : ℕ) :
    temporalNode T N 0 = 0 := by
  simp [temporalNode_def]

/-- Temporal midpoint average $\Phi^{n - 1/2} = (\Phi^n + \Phi^{n - 1}) / 2$ of a temporal grid
function $\Phi : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def temporalMidpoint (Φ : ℕ → ℝ) (n : ℕ) : ℝ :=
  (Φ n + Φ (n - 1)) / 2

/-- Definitional unfolding of `temporalMidpoint`. -/
lemma temporalMidpoint_def (Φ : ℕ → ℝ) (n : ℕ) :
    temporalMidpoint Φ n = (Φ n + Φ (n - 1)) / 2 := rfl

/-- Backward temporal difference quotient $\delta_t \Phi^n = (\Phi^n - \Phi^{n - 1}) / \tau$ with
time step $\tau$. -/
noncomputable def temporalBackwardDiff (τ : ℝ) (Φ : ℕ → ℝ) (n : ℕ) : ℝ :=
  (Φ n - Φ (n - 1)) / τ

/-- Definitional unfolding of `temporalBackwardDiff`. -/
lemma temporalBackwardDiff_def (τ : ℝ) (Φ : ℕ → ℝ) (n : ℕ) :
    temporalBackwardDiff τ Φ n = (Φ n - Φ (n - 1)) / τ := rfl

/-- Crank–Nicolson temporal semi-discretization predicate for a sequence of spatial profiles
`u : ℕ → ℝ → ℝ` over `N` uniform time steps on $[0, T]$. -/
def IsSemiDiscreteCNSolution (P : ContinuousSFDE1D) (N : ℕ) (u : ℕ → ℝ → ℝ) : Prop :=
  0 < N ∧
  (∀ n, 1 ≤ n → n ≤ N →
    let τ := P.T / (N : ℝ)
    let t := temporalNode P.T N
    let p := fun k x ↦ auxiliaryFlux P (fun s _ ↦ u k s) x (t k)
    (∀ x ∈ Set.Ioo P.a P.b,
      temporalBackwardDiff τ (fun k ↦ u k x) n - (1 / 2 : ℝ) * deriv (p n) x =
        (1 / 2 : ℝ) * deriv (p (n - 1)) x + P.f x (temporalMidpoint t n)) ∧
    (p n P.a = P.phi (t n) ∧ p n P.b = P.varphi (t n))) ∧
  (∀ x ∈ Set.Icc P.a P.b, u 0 x = P.u0 x)

/-- Second-order temporal truncation estimate for the Crank–Nicolson backward difference quotient:
for $g \in C^3([0, T])$ with $|g'''(s)| \le M_3$ on $[0, T]$, at every step $1 \le n \le N$ with
$\tau = T / N$,
$|\delta_t g(t_n) - g'(t_{n - 1/2})| \le \frac{1}{24} M_3 \tau^2$. -/
theorem abs_crankNicolson_temporal_truncation_le
    {g : ℝ → ℝ} {T M₃ : ℝ} (hT : 0 < T) {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (hg : ContDiffOn ℝ 3 g (Set.Icc 0 T))
    (hM₃ : ∀ s ∈ Set.Icc 0 T, |iteratedDeriv 3 g s| ≤ M₃) :
    |temporalBackwardDiff (T / (N : ℝ)) (fun k ↦ g (temporalNode T N k)) n -
        deriv g (temporalMidpoint (temporalNode T N) n)| ≤
      (1 / 24 : ℝ) * M₃ * (T / (N : ℝ)) ^ 2 := by
  have hN : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (hn1.trans hnN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set τ : ℝ := T / (N : ℝ)
  have hτ : 0 < τ := div_pos hT hN_pos
  set t₀ : ℝ := temporalNode T N (n - 1)
  have ht_eq : temporalNode T N n = t₀ + τ := by
    have hn_cast : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel hn1).symm
    dsimp only [t₀, τ]
    rw [temporalNode_def, temporalNode_def, hn_cast]
    ring
  have hmid_eq : temporalMidpoint (temporalNode T N) n = t₀ + τ / 2 := by
    rw [temporalMidpoint_def, ht_eq]
    ring
  have hdiff_eq : temporalBackwardDiff τ (fun k ↦ g (temporalNode T N k)) n =
      (g (t₀ + τ) - g t₀) / τ := by
    rw [temporalBackwardDiff_def, ht_eq]
  have hsub : Set.Icc t₀ (t₀ + τ) ⊆ Set.Icc 0 T := by
    intro s hs
    refine ⟨le_trans (by dsimp [t₀, temporalNode]; positivity) hs.1, hs.2.trans ?_⟩
    rw [← ht_eq, temporalNode_def]
    calc (n : ℝ) * (T / (N : ℝ)) ≤ (N : ℝ) * (T / (N : ℝ)) := by gcongr
      _ = T := mul_div_cancel₀ T hN_pos.ne'
  rw [hdiff_eq, hmid_eq]
  exact NumericalAnalysis.abs_diffQuot_sub_deriv_crankNicolson_le
    hτ (hg.mono hsub) fun s hs ↦ hM₃ s (hsub hs)

/-! ### 4. Analytical Flux Evaluations for One-Dimensional Benchmark Models -/

/-- Spatial flux profile $\varpi(x)$ appearing in the smooth benchmark SFDE on $[0, 2]$ with
$u(x, t) = e^t x^4 (2 - x)^4$. -/
noncomputable def example1_varpi (α x : ℝ) : ℝ :=
  384 * x ^ 5 / Real.Gamma (6 - α) - 3840 * x ^ 6 / Real.Gamma (7 - α) +
    17280 * x ^ 7 / Real.Gamma (8 - α) - 40320 * x ^ 8 / Real.Gamma (9 - α) +
    40320 * x ^ 9 / Real.Gamma (10 - α)

/-- Definitional unfolding of `example1_varpi`. -/
lemma example1_varpi_def (α x : ℝ) :
    example1_varpi α x =
      384 * x ^ 5 / Real.Gamma (6 - α) - 3840 * x ^ 6 / Real.Gamma (7 - α) +
        17280 * x ^ 7 / Real.Gamma (8 - α) - 40320 * x ^ 8 / Real.Gamma (9 - α) +
        40320 * x ^ 9 / Real.Gamma (10 - α) := rfl

/-- Spatial derivative $\varpi'(x)$ of `example1_varpi`. -/
noncomputable def example1_varpiDeriv (α x : ℝ) : ℝ :=
  1920 * x ^ 4 / Real.Gamma (6 - α) - 23040 * x ^ 5 / Real.Gamma (7 - α) +
    120960 * x ^ 6 / Real.Gamma (8 - α) - 322560 * x ^ 7 / Real.Gamma (9 - α) +
    362880 * x ^ 8 / Real.Gamma (10 - α)

/-- Smooth benchmark one-dimensional SFDE on $[0, 2] \times [0, 1]$ with diffusivities
$K^L(x, t) = t x^\alpha$ and $K^R(x, t) = t (2 - x)^\alpha$. -/
noncomputable def ContinuousSFDE1D.example1 (α γ : ℝ)
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : ContinuousSFDE1D where
  a := 0
  b := 2
  T := 1
  α := α
  γ := γ
  hab := by norm_num
  hT := zero_lt_one
  hα1 := hα1
  hα2 := hα2
  hγ0 := hγ0
  hγ1 := hγ1
  K_L := fun x t ↦ t * x ^ α
  K_R := fun x t ↦ t * (2 - x) ^ α
  u0 := fun x ↦ x ^ 4 * (2 - x) ^ 4
  phi := fun t ↦ -(1 - γ) * t * Real.exp t * example1_varpi α 2
  varphi := fun t ↦ γ * t * Real.exp t * example1_varpi α 2
  f := fun x t ↦ Real.exp t * x ^ 4 * (2 - x) ^ 4 -
    (γ * t * Real.exp t * example1_varpiDeriv α x +
      (1 - γ) * t * Real.exp t * example1_varpiDeriv α (2 - x))

private lemma poly4_rl_left_pos {α x : ℝ} (hα2 : α < 2) (hx : 0 < x) :
    MeasureTheory.riemannLiouvilleIntegral (2 - α) 0 (fun y : ℝ ↦ y ^ 4 * (2 - y) ^ 4) x =
      384 * x ^ (6 - α) / Real.Gamma (7 - α) - 3840 * x ^ (7 - α) / Real.Gamma (8 - α) +
        17280 * x ^ (8 - α) / Real.Gamma (9 - α) -
        40320 * x ^ (9 - α) / Real.Gamma (10 - α) +
        40320 * x ^ (10 - α) / Real.Gamma (11 - α) := by
  have hcongr : MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
        (fun y : ℝ ↦ y ^ 4 * (2 - y) ^ 4) x =
      MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
        ((fun y : ℝ ↦ (16 : ℝ) * y ^ 4) +
          ((fun y : ℝ ↦ (-32 : ℝ) * y ^ 5) +
            ((fun y : ℝ ↦ (24 : ℝ) * y ^ 6) +
              ((fun y : ℝ ↦ (-8 : ℝ) * y ^ 7) + (fun y : ℝ ↦ (1 : ℝ) * y ^ 8))))) x := by
    refine MeasureTheory.riemannLiouvilleIntegral_congr fun y _ ↦ ?_
    simp only [Pi.add_apply]; ring
  have hi4 := riemannLiouvilleIntegrable_zero_const_mul_pow (x := x) hα2 16 4
  have hi5 := riemannLiouvilleIntegrable_zero_const_mul_pow (x := x) hα2 (-32) 5
  have hi6 := riemannLiouvilleIntegrable_zero_const_mul_pow (x := x) hα2 24 6
  have hi7 := riemannLiouvilleIntegrable_zero_const_mul_pow (x := x) hα2 (-8) 7
  have hi8 := riemannLiouvilleIntegrable_zero_const_mul_pow (x := x) hα2 1 8
  rw [hcongr,
    MeasureTheory.riemannLiouvilleIntegral_add hi4 (hi5.add (hi6.add (hi7.add hi8))),
    MeasureTheory.riemannLiouvilleIntegral_add hi5 (hi6.add (hi7.add hi8)),
    MeasureTheory.riemannLiouvilleIntegral_add hi6 (hi7.add hi8),
    MeasureTheory.riemannLiouvilleIntegral_add hi7 hi8,
    riemannLiouvilleIntegral_zero_const_mul_pow hα2 hx 16 4,
    riemannLiouvilleIntegral_zero_const_mul_pow hα2 hx (-32) 5,
    riemannLiouvilleIntegral_zero_const_mul_pow hα2 hx 24 6,
    riemannLiouvilleIntegral_zero_const_mul_pow hα2 hx (-8) 7,
    riemannLiouvilleIntegral_zero_const_mul_pow hα2 hx 1 8]
  norm_num [Nat.factorial]
  ring

private lemma poly4_rl_right_lt {α x : ℝ} (hα2 : α < 2) (hx : x < 2) :
    MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 2 (fun y : ℝ ↦ y ^ 4 * (2 - y) ^ 4) x =
      384 * (2 - x) ^ (6 - α) / Real.Gamma (7 - α) -
        3840 * (2 - x) ^ (7 - α) / Real.Gamma (8 - α) +
        17280 * (2 - x) ^ (8 - α) / Real.Gamma (9 - α) -
        40320 * (2 - x) ^ (9 - α) / Real.Gamma (10 - α) +
        40320 * (2 - x) ^ (10 - α) / Real.Gamma (11 - α) := by
  rw [MeasureTheory.riemannLiouvilleIntegralRight_eq_left_comp_sub (2 - α) 0 2 _ x,
    show (0 : ℝ) + 2 - x = 2 - x by ring]
  have hcongr : MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
        (fun s : ℝ ↦ (0 + 2 - s) ^ 4 * (2 - (0 + 2 - s)) ^ 4) (2 - x) =
      MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
        (fun s : ℝ ↦ s ^ 4 * (2 - s) ^ 4) (2 - x) :=
    MeasureTheory.riemannLiouvilleIntegral_congr fun s _ ↦ by ring
  rw [hcongr, poly4_rl_left_pos hα2 (sub_pos.mpr hx)]

private lemma hasDerivAt_poly4_rl_left_pos {α x : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hx : 0 < x) :
    HasDerivAt
      (MeasureTheory.riemannLiouvilleIntegral (2 - α) 0 (fun y : ℝ ↦ y ^ 4 * (2 - y) ^ 4))
      (384 * x ^ (5 - α) / Real.Gamma (6 - α) - 3840 * x ^ (6 - α) / Real.Gamma (7 - α) +
        17280 * x ^ (7 - α) / Real.Gamma (8 - α) - 40320 * x ^ (8 - α) / Real.Gamma (9 - α) +
        40320 * x ^ (9 - α) / Real.Gamma (10 - α)) x := by
  have hev : MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
        (fun y : ℝ ↦ y ^ 4 * (2 - y) ^ 4) =ᶠ[𝓝 x]
      fun s : ℝ ↦ 384 * s ^ (6 - α) / Real.Gamma (7 - α) -
        3840 * s ^ (7 - α) / Real.Gamma (8 - α) +
        17280 * s ^ (8 - α) / Real.Gamma (9 - α) -
        40320 * s ^ (9 - α) / Real.Gamma (10 - α) +
        40320 * s ^ (10 - α) / Real.Gamma (11 - α) := by
    filter_upwards [Ioi_mem_nhds hx] with s hs
    exact poly4_rl_left_pos hα2 (mem_Ioi.mp hs)
  have h6 := hasDerivAt_gamma_rpow α hx 5 6 7 (by linarith) (by norm_num) (by norm_num) 384
  have h7 := hasDerivAt_gamma_rpow α hx 6 7 8 (by linarith) (by norm_num) (by norm_num) 3840
  have h8 := hasDerivAt_gamma_rpow α hx 7 8 9 (by linarith) (by norm_num) (by norm_num) 17280
  have h9 := hasDerivAt_gamma_rpow α hx 8 9 10 (by linarith) (by norm_num) (by norm_num) 40320
  have h10 := hasDerivAt_gamma_rpow α hx 9 10 11 (by linarith) (by norm_num) (by norm_num) 40320
  exact ((((h6.sub h7).add h8).sub h9).add h10).congr_of_eventuallyEq hev

private lemma hasDerivAt_poly4_rl_right_lt {α x : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hx : x < 2) :
    HasDerivAt
      (MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 2 (fun y : ℝ ↦ y ^ 4 * (2 - y) ^ 4))
      (-(384 * (2 - x) ^ (5 - α) / Real.Gamma (6 - α) -
        3840 * (2 - x) ^ (6 - α) / Real.Gamma (7 - α) +
        17280 * (2 - x) ^ (7 - α) / Real.Gamma (8 - α) -
        40320 * (2 - x) ^ (8 - α) / Real.Gamma (9 - α) +
        40320 * (2 - x) ^ (9 - α) / Real.Gamma (10 - α))) x := by
  have hev : MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 2
        (fun y : ℝ ↦ y ^ 4 * (2 - y) ^ 4) =ᶠ[𝓝 x]
      fun s : ℝ ↦ 384 * (2 - s) ^ (6 - α) / Real.Gamma (7 - α) -
        3840 * (2 - s) ^ (7 - α) / Real.Gamma (8 - α) +
        17280 * (2 - s) ^ (8 - α) / Real.Gamma (9 - α) -
        40320 * (2 - s) ^ (9 - α) / Real.Gamma (10 - α) +
        40320 * (2 - s) ^ (10 - α) / Real.Gamma (11 - α) := by
    filter_upwards [Iio_mem_nhds hx] with s hs
    exact poly4_rl_right_lt hα2 (mem_Iio.mp hs)
  have h6 := hasDerivAt_gamma_rpow_comp_sub α hx 5 6 7 (by linarith) (by norm_num) (by norm_num) 384
  have h7 :=
    hasDerivAt_gamma_rpow_comp_sub α hx 6 7 8 (by linarith) (by norm_num) (by norm_num) 3840
  have h8 :=
    hasDerivAt_gamma_rpow_comp_sub α hx 7 8 9 (by linarith) (by norm_num) (by norm_num) 17280
  have h9 :=
    hasDerivAt_gamma_rpow_comp_sub α hx 8 9 10 (by linarith) (by norm_num) (by norm_num) 40320
  have h10 :=
    hasDerivAt_gamma_rpow_comp_sub α hx 9 10 11 (by linarith) (by norm_num) (by norm_num) 40320
  exact (((((h6.sub h7).add h8).sub h9).add h10).congr_of_eventuallyEq hev).congr_deriv (by ring)

private lemma poly4_flux_mul {α x : ℝ} (hx : 0 < x) :
    x ^ α * (384 * x ^ (5 - α) / Real.Gamma (6 - α) - 3840 * x ^ (6 - α) / Real.Gamma (7 - α) +
        17280 * x ^ (7 - α) / Real.Gamma (8 - α) - 40320 * x ^ (8 - α) / Real.Gamma (9 - α) +
        40320 * x ^ (9 - α) / Real.Gamma (10 - α)) =
      example1_varpi α x := by
  have h5 := rpow_mul_rpow_sub x α hx 5; have h6 := rpow_mul_rpow_sub x α hx 6
  have h7 := rpow_mul_rpow_sub x α hx 7; have h8 := rpow_mul_rpow_sub x α hx 8
  have h9 := rpow_mul_rpow_sub x α hx 9
  norm_num at h5 h6 h7 h8 h9
  dsimp [example1_varpi]
  calc x ^ α * (384 * x ^ (5 - α) / Real.Gamma (6 - α) - 3840 * x ^ (6 - α) / Real.Gamma (7 - α) +
          17280 * x ^ (7 - α) / Real.Gamma (8 - α) - 40320 * x ^ (8 - α) / Real.Gamma (9 - α) +
          40320 * x ^ (9 - α) / Real.Gamma (10 - α))
      = 384 * (x ^ α * x ^ (5 - α)) / Real.Gamma (6 - α) -
          3840 * (x ^ α * x ^ (6 - α)) / Real.Gamma (7 - α) +
          17280 * (x ^ α * x ^ (7 - α)) / Real.Gamma (8 - α) -
          40320 * (x ^ α * x ^ (8 - α)) / Real.Gamma (9 - α) +
          40320 * (x ^ α * x ^ (9 - α)) / Real.Gamma (10 - α) := by ring
    _ = _ := by rw [h5, h6, h7, h8, h9]

/-- Exact closed-form evaluation of the left-sided Riemann–Liouville fractional integral
$g^L(x, t) = {}_0\mathcal{J}_x^{2 - \alpha}(e^t y^4 (2 - y)^4)$ on $(0, 2)$. -/
theorem example1_leftFracIntegral_eq {α γ x t : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hx : x ∈ Set.Ioo (0 : ℝ) 2) :
    leftFracIntegral (ContinuousSFDE1D.example1 α γ hα1 hα2 hγ0 hγ1)
        (fun y s ↦ Real.exp s * y ^ 4 * (2 - y) ^ 4) x t =
      Real.exp t * (384 * x ^ (6 - α) / Real.Gamma (7 - α) -
        3840 * x ^ (7 - α) / Real.Gamma (8 - α) +
        17280 * x ^ (8 - α) / Real.Gamma (9 - α) -
        40320 * x ^ (9 - α) / Real.Gamma (10 - α) +
        40320 * x ^ (10 - α) / Real.Gamma (11 - α)) := by
  rw [leftFracIntegral_def]
  dsimp [ContinuousSFDE1D.example1]
  have hcongr : MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
        (fun s : ℝ ↦ Real.exp t * s ^ 4 * (2 - s) ^ 4) x =
      MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
        (Real.exp t • fun y : ℝ ↦ y ^ 4 * (2 - y) ^ 4) x :=
    MeasureTheory.riemannLiouvilleIntegral_congr fun y _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    poly4_rl_left_pos hα2 hx.1]

/-- Exact closed-form evaluation of the right-sided Riemann–Liouville fractional integral
$g^R(x, t) = {}_x\mathcal{J}_2^{2 - \alpha}(e^t y^4 (2 - y)^4)$ on $(0, 2)$. -/
theorem example1_rightFracIntegral_eq {α γ x t : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hx : x ∈ Set.Ioo (0 : ℝ) 2) :
    rightFracIntegral (ContinuousSFDE1D.example1 α γ hα1 hα2 hγ0 hγ1)
        (fun y s ↦ Real.exp s * y ^ 4 * (2 - y) ^ 4) x t =
      Real.exp t * (384 * (2 - x) ^ (6 - α) / Real.Gamma (7 - α) -
        3840 * (2 - x) ^ (7 - α) / Real.Gamma (8 - α) +
        17280 * (2 - x) ^ (8 - α) / Real.Gamma (9 - α) -
        40320 * (2 - x) ^ (9 - α) / Real.Gamma (10 - α) +
        40320 * (2 - x) ^ (10 - α) / Real.Gamma (11 - α)) := by
  rw [rightFracIntegral_def]
  dsimp [ContinuousSFDE1D.example1]
  have hcongr : MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 2
        (fun s : ℝ ↦ Real.exp t * s ^ 4 * (2 - s) ^ 4) x =
      MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 2
        (Real.exp t • fun y : ℝ ↦ y ^ 4 * (2 - y) ^ 4) x :=
    MeasureTheory.riemannLiouvilleIntegralRight_congr fun y _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hcongr, MeasureTheory.riemannLiouvilleIntegralRight_smul, smul_eq_mul,
    poly4_rl_right_lt hα2 hx.2]

private lemma example1_fracIntegral_fun_eq (α γ t : ℝ)
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (fun s ↦ leftFracIntegral (ContinuousSFDE1D.example1 α γ hα1 hα2 hγ0 hγ1)
        (fun y r ↦ Real.exp r * y ^ 4 * (2 - y) ^ 4) s t) =
      Real.exp t •
        MeasureTheory.riemannLiouvilleIntegral (2 - α) 0 (fun y : ℝ ↦ y ^ 4 * (2 - y) ^ 4) ∧
    (fun s ↦ rightFracIntegral (ContinuousSFDE1D.example1 α γ hα1 hα2 hγ0 hγ1)
        (fun y r ↦ Real.exp r * y ^ 4 * (2 - y) ^ 4) s t) =
      Real.exp t • MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 2
        (fun y : ℝ ↦ y ^ 4 * (2 - y) ^ 4) := by
  refine ⟨?_, ?_⟩
  · ext s; rw [leftFracIntegral_def]; dsimp [ContinuousSFDE1D.example1]
    have hcongr : MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
          (fun y : ℝ ↦ Real.exp t * y ^ 4 * (2 - y) ^ 4) s =
        MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
          (Real.exp t • fun y : ℝ ↦ y ^ 4 * (2 - y) ^ 4) s :=
      MeasureTheory.riemannLiouvilleIntegral_congr fun y _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul]
  · ext s; rw [rightFracIntegral_def]; dsimp [ContinuousSFDE1D.example1]
    have hcongr : MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 2
          (fun y : ℝ ↦ Real.exp t * y ^ 4 * (2 - y) ^ 4) s =
        MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 2
          (Real.exp t • fun y : ℝ ↦ y ^ 4 * (2 - y) ^ 4) s :=
      MeasureTheory.riemannLiouvilleIntegralRight_congr fun y _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hcongr, MeasureTheory.riemannLiouvilleIntegralRight_smul, smul_eq_mul]

/-- Exact analytical evaluation of the auxiliary fractional flux for `ContinuousSFDE1D.example1`
on $(0, 2) \times \mathbb{R}$. -/
theorem example1_auxiliaryFlux_eq {α γ x t : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hx : x ∈ Set.Ioo (0 : ℝ) 2) :
    auxiliaryFlux (ContinuousSFDE1D.example1 α γ hα1 hα2 hγ0 hγ1)
        (fun y s ↦ Real.exp s * y ^ 4 * (2 - y) ^ 4) x t =
      γ * t * Real.exp t * example1_varpi α x -
        (1 - γ) * t * Real.exp t * example1_varpi α (2 - x) := by
  obtain ⟨hL_eq, hR_eq⟩ := example1_fracIntegral_fun_eq α γ t hα1 hα2 hγ0 hγ1
  rw [auxiliaryFlux_def, hL_eq, hR_eq, deriv_const_smul_field, deriv_const_smul_field,
    (hasDerivAt_poly4_rl_left_pos hα1 hα2 hx.1).deriv,
    (hasDerivAt_poly4_rl_right_lt hα1 hα2 hx.2).deriv, smul_eq_mul, smul_eq_mul]
  dsimp [ContinuousSFDE1D.example1]
  have hmulL := poly4_flux_mul (α := α) hx.1
  have hmulR := poly4_flux_mul (α := α) (sub_pos.mpr hx.2)
  have hring : γ * (t * x ^ α) * (Real.exp t * (384 * x ^ (5 - α) / Real.Gamma (6 - α) -
          3840 * x ^ (6 - α) / Real.Gamma (7 - α) +
          17280 * x ^ (7 - α) / Real.Gamma (8 - α) -
          40320 * x ^ (8 - α) / Real.Gamma (9 - α) +
          40320 * x ^ (9 - α) / Real.Gamma (10 - α))) +
        (1 - γ) * (t * (2 - x) ^ α) * (Real.exp t * -(384 * (2 - x) ^ (5 - α) /
          Real.Gamma (6 - α) - 3840 * (2 - x) ^ (6 - α) / Real.Gamma (7 - α) +
          17280 * (2 - x) ^ (7 - α) / Real.Gamma (8 - α) -
          40320 * (2 - x) ^ (8 - α) / Real.Gamma (9 - α) +
          40320 * (2 - x) ^ (9 - α) / Real.Gamma (10 - α))) =
      γ * t * Real.exp t * (x ^ α * (384 * x ^ (5 - α) / Real.Gamma (6 - α) -
          3840 * x ^ (6 - α) / Real.Gamma (7 - α) +
          17280 * x ^ (7 - α) / Real.Gamma (8 - α) -
          40320 * x ^ (8 - α) / Real.Gamma (9 - α) +
          40320 * x ^ (9 - α) / Real.Gamma (10 - α))) -
        (1 - γ) * t * Real.exp t * ((2 - x) ^ α * (384 * (2 - x) ^ (5 - α) /
          Real.Gamma (6 - α) - 3840 * (2 - x) ^ (6 - α) / Real.Gamma (7 - α) +
          17280 * (2 - x) ^ (7 - α) / Real.Gamma (8 - α) -
          40320 * (2 - x) ^ (8 - α) / Real.Gamma (9 - α) +
          40320 * (2 - x) ^ (9 - α) / Real.Gamma (10 - α))) := by ring
  rw [hring, hmulL, hmulR]

private lemma hasDerivAt_example1_varpi (α x : ℝ) :
    HasDerivAt (example1_varpi α) (example1_varpiDeriv α x) x := by
  have hp : ∀ (k : ℕ) (c : ℝ) (g : ℝ),
      HasDerivAt (fun s : ℝ ↦ c * s ^ k / g) (c * (k : ℝ) * x ^ (k - 1) / g) x :=
    fun k c g ↦ by simpa [mul_div_assoc] using
      (((hasDerivAt_pow k x).const_mul c).div_const g).congr_deriv (by ring)
  have h5 := hp 5 384 (Real.Gamma (6 - α))
  have h6 := hp 6 3840 (Real.Gamma (7 - α))
  have h7 := hp 7 17280 (Real.Gamma (8 - α))
  have h8 := hp 8 40320 (Real.Gamma (9 - α))
  have h9 := hp 9 40320 (Real.Gamma (10 - α))
  norm_num at h5 h6 h7 h8 h9
  exact (((h5.sub h6).add h7).sub h8).add h9

/-- Verification that $u(x, t) = e^t x^4 (2 - x)^4$ is a classical solution of
`ContinuousSFDE1D.example1`. -/
theorem example1_isContinuousSFDE1DSolution {α γ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    IsContinuousSFDE1DSolution (ContinuousSFDE1D.example1 α γ hα1 hα2 hγ0 hγ1)
      (fun x t ↦ Real.exp t * x ^ 4 * (2 - x) ^ 4) := by
  rw [isContinuousSFDE1DSolution_iff_isFluxSystemSolution]
  set P := ContinuousSFDE1D.example1 α γ hα1 hα2 hγ0 hγ1
  set u : ℝ → ℝ → ℝ := fun x t ↦ Real.exp t * x ^ 4 * (2 - x) ^ 4
  refine ⟨?_, ?_, ?_⟩
  · intro x hx t _
    dsimp [P, ContinuousSFDE1D.example1] at hx
    have hdt : deriv (fun s ↦ u x s) t = u x t := by
      have hd := (Real.hasDerivAt_exp t).mul_const (x ^ 4 * (2 - x) ^ 4)
      have hcongr : (fun s ↦ u x s) = fun s ↦ Real.exp s * (x ^ 4 * (2 - x) ^ 4) := by
        ext s; dsimp [u]; ring
      rw [hcongr, hd.deriv]
      dsimp [u]; ring
    have hev : (fun s ↦ auxiliaryFlux P u s t) =ᶠ[𝓝 x]
        fun s ↦ γ * t * Real.exp t * example1_varpi α s -
          (1 - γ) * t * Real.exp t * example1_varpi α (2 - s) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with s hs
      exact example1_auxiliaryFlux_eq hα1 hα2 hγ0 hγ1 hs
    have hd_sub := ((hasDerivAt_example1_varpi α (2 - x)).comp x
      ((hasDerivAt_id' x).const_sub 2)).congr_deriv
      (by ring : example1_varpiDeriv α (2 - x) * -1 = -example1_varpiDeriv α (2 - x))
    have hd_flux : HasDerivAt (fun s ↦ γ * t * Real.exp t * example1_varpi α s -
          (1 - γ) * t * Real.exp t * example1_varpi α (2 - s))
        (γ * t * Real.exp t * example1_varpiDeriv α x +
          (1 - γ) * t * Real.exp t * example1_varpiDeriv α (2 - x)) x :=
      (((hasDerivAt_example1_varpi α x).const_mul (γ * t * Real.exp t)).sub
        (hd_sub.const_mul ((1 - γ) * t * Real.exp t))).congr_deriv (by ring)
    rw [hdt, (hd_flux.congr_of_eventuallyEq hev).deriv]
    dsimp [P, u, ContinuousSFDE1D.example1]
  · intro t _
    obtain ⟨hL_eq, hR_eq⟩ := example1_fracIntegral_fun_eq α γ t hα1 hα2 hγ0 hγ1
    have hmul2 := poly4_flux_mul (α := α) (by norm_num : (0 : ℝ) < 2)
    refine ⟨?_, ?_⟩
    · rw [auxiliaryFlux_def, hR_eq]
      dsimp [P, ContinuousSFDE1D.example1]
      rw [deriv_const_smul_field,
        (hasDerivAt_poly4_rl_right_lt hα1 hα2 (by norm_num : (0 : ℝ) < 2)).deriv, smul_eq_mul,
        Real.zero_rpow (by linarith), mul_zero, mul_zero, zero_mul, zero_add, sub_zero]
      have hring : (1 - γ) * (t * (2 : ℝ) ^ α) * (Real.exp t * -(384 * (2 : ℝ) ^ (5 - α) /
              Real.Gamma (6 - α) - 3840 * (2 : ℝ) ^ (6 - α) / Real.Gamma (7 - α) +
              17280 * (2 : ℝ) ^ (7 - α) / Real.Gamma (8 - α) -
              40320 * (2 : ℝ) ^ (8 - α) / Real.Gamma (9 - α) +
              40320 * (2 : ℝ) ^ (9 - α) / Real.Gamma (10 - α))) =
          -(1 - γ) * t * Real.exp t * ((2 : ℝ) ^ α * (384 * (2 : ℝ) ^ (5 - α) /
              Real.Gamma (6 - α) - 3840 * (2 : ℝ) ^ (6 - α) / Real.Gamma (7 - α) +
              17280 * (2 : ℝ) ^ (7 - α) / Real.Gamma (8 - α) -
              40320 * (2 : ℝ) ^ (8 - α) / Real.Gamma (9 - α) +
              40320 * (2 : ℝ) ^ (9 - α) / Real.Gamma (10 - α))) := by ring
      rw [hring, hmul2]
    · rw [auxiliaryFlux_def, hL_eq]
      dsimp [P, ContinuousSFDE1D.example1]
      rw [deriv_const_smul_field,
        (hasDerivAt_poly4_rl_left_pos hα1 hα2 (by norm_num : (0 : ℝ) < 2)).deriv, smul_eq_mul,
        sub_self, Real.zero_rpow (by linarith), mul_zero, mul_zero, zero_mul, add_zero]
      have hring : γ * (t * (2 : ℝ) ^ α) * (Real.exp t * (384 * (2 : ℝ) ^ (5 - α) /
              Real.Gamma (6 - α) - 3840 * (2 : ℝ) ^ (6 - α) / Real.Gamma (7 - α) +
              17280 * (2 : ℝ) ^ (7 - α) / Real.Gamma (8 - α) -
              40320 * (2 : ℝ) ^ (8 - α) / Real.Gamma (9 - α) +
              40320 * (2 : ℝ) ^ (9 - α) / Real.Gamma (10 - α))) =
          γ * t * Real.exp t * ((2 : ℝ) ^ α * (384 * (2 : ℝ) ^ (5 - α) /
              Real.Gamma (6 - α) - 3840 * (2 : ℝ) ^ (6 - α) / Real.Gamma (7 - α) +
              17280 * (2 : ℝ) ^ (7 - α) / Real.Gamma (8 - α) -
              40320 * (2 : ℝ) ^ (8 - α) / Real.Gamma (9 - α) +
              40320 * (2 : ℝ) ^ (9 - α) / Real.Gamma (10 - α))) := by ring
      rw [hring, hmul2]
  · intro x _
    simp [P, u, ContinuousSFDE1D.example1]

/-- Spatial flux profile $\varpi(x)$ appearing in the weakly singular benchmark SFDE on $[0, 2]$
with $u(x, t) = e^{-t} x^2 (2 - x)^2$. -/
noncomputable def example2_varpi (α x : ℝ) : ℝ :=
  40 * x ^ (3 - α) / Real.Gamma (4 - α) - 120 * x ^ (4 - α) / Real.Gamma (5 - α) +
    120 * x ^ (5 - α) / Real.Gamma (6 - α) + 8 * x ^ 3 / Real.Gamma (4 - α) -
    24 * x ^ 4 / Real.Gamma (5 - α) + 24 * x ^ 5 / Real.Gamma (6 - α)

/-- Definitional unfolding of `example2_varpi`. -/
lemma example2_varpi_def (α x : ℝ) :
    example2_varpi α x =
      40 * x ^ (3 - α) / Real.Gamma (4 - α) - 120 * x ^ (4 - α) / Real.Gamma (5 - α) +
        120 * x ^ (5 - α) / Real.Gamma (6 - α) + 8 * x ^ 3 / Real.Gamma (4 - α) -
        24 * x ^ 4 / Real.Gamma (5 - α) + 24 * x ^ 5 / Real.Gamma (6 - α) := rfl

/-- Spatial derivative $\varpi'(x)$ of `example2_varpi`. -/
noncomputable def example2_varpiDeriv (α x : ℝ) : ℝ :=
  40 * x ^ (2 - α) / Real.Gamma (3 - α) - 120 * x ^ (3 - α) / Real.Gamma (4 - α) +
    120 * x ^ (4 - α) / Real.Gamma (5 - α) + 24 * x ^ 2 / Real.Gamma (4 - α) -
    96 * x ^ 3 / Real.Gamma (5 - α) + 120 * x ^ 4 / Real.Gamma (6 - α)

/-- Weakly singular benchmark one-dimensional SFDE on $[0, 2] \times [0, 1]$ with diffusivities
$K^L(x, t) = t (5 + x^\alpha)$ and $K^R(x, t) = t (5 + (2 - x)^\alpha)$. -/
noncomputable def ContinuousSFDE1D.example2 (α γ : ℝ)
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : ContinuousSFDE1D where
  a := 0
  b := 2
  T := 1
  α := α
  γ := γ
  hab := by norm_num
  hT := zero_lt_one
  hα1 := hα1
  hα2 := hα2
  hγ0 := hγ0
  hγ1 := hγ1
  K_L := fun x t ↦ t * (5 + x ^ α)
  K_R := fun x t ↦ t * (5 + (2 - x) ^ α)
  u0 := fun x ↦ x ^ 2 * (2 - x) ^ 2
  phi := fun t ↦ -(1 - γ) * t * Real.exp (-t) * example2_varpi α 2
  varphi := fun t ↦ γ * t * Real.exp (-t) * example2_varpi α 2
  f := fun x t ↦ -Real.exp (-t) * x ^ 2 * (2 - x) ^ 2 -
    (γ * t * Real.exp (-t) * example2_varpiDeriv α x +
      (1 - γ) * t * Real.exp (-t) * example2_varpiDeriv α (2 - x))

private lemma poly2_flux_mul {α x : ℝ} (hx : 0 < x) :
    (5 + x ^ α) * poly2FluxProfile α x = example2_varpi α x := by
  have h3 := rpow_mul_rpow_sub x α hx 3; have h4 := rpow_mul_rpow_sub x α hx 4
  have h5 := rpow_mul_rpow_sub x α hx 5
  norm_num at h3 h4 h5
  dsimp [poly2FluxProfile, example2_varpi]
  calc (5 + x ^ α) * (8 * x ^ (3 - α) / Real.Gamma (4 - α) -
          24 * x ^ (4 - α) / Real.Gamma (5 - α) +
          24 * x ^ (5 - α) / Real.Gamma (6 - α))
      = 40 * x ^ (3 - α) / Real.Gamma (4 - α) - 120 * x ^ (4 - α) / Real.Gamma (5 - α) +
          120 * x ^ (5 - α) / Real.Gamma (6 - α) +
          8 * (x ^ α * x ^ (3 - α)) / Real.Gamma (4 - α) -
          24 * (x ^ α * x ^ (4 - α)) / Real.Gamma (5 - α) +
          24 * (x ^ α * x ^ (5 - α)) / Real.Gamma (6 - α) := by ring
    _ = _ := by rw [h3, h4, h5]

private lemma example2_fracIntegral_fun_eq (α γ t : ℝ)
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (fun s ↦ leftFracIntegral (ContinuousSFDE1D.example2 α γ hα1 hα2 hγ0 hγ1)
        (fun y r ↦ Real.exp (-r) * y ^ 2 * (2 - y) ^ 2) s t) =
      Real.exp (-t) •
        MeasureTheory.riemannLiouvilleIntegral (2 - α) 0 (fun y : ℝ ↦ y ^ 2 * (2 - y) ^ 2) ∧
    (fun s ↦ rightFracIntegral (ContinuousSFDE1D.example2 α γ hα1 hα2 hγ0 hγ1)
        (fun y r ↦ Real.exp (-r) * y ^ 2 * (2 - y) ^ 2) s t) =
      Real.exp (-t) • MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 2
        (fun y : ℝ ↦ y ^ 2 * (2 - y) ^ 2) := by
  refine ⟨?_, ?_⟩
  · ext s; rw [leftFracIntegral_def]; dsimp [ContinuousSFDE1D.example2]
    have hcongr : MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
          (fun y : ℝ ↦ Real.exp (-t) * y ^ 2 * (2 - y) ^ 2) s =
        MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
          (Real.exp (-t) • fun y : ℝ ↦ y ^ 2 * (2 - y) ^ 2) s :=
      MeasureTheory.riemannLiouvilleIntegral_congr fun y _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul]
  · ext s; rw [rightFracIntegral_def]; dsimp [ContinuousSFDE1D.example2]
    have hcongr : MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 2
          (fun y : ℝ ↦ Real.exp (-t) * y ^ 2 * (2 - y) ^ 2) s =
        MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 2
          (Real.exp (-t) • fun y : ℝ ↦ y ^ 2 * (2 - y) ^ 2) s :=
      MeasureTheory.riemannLiouvilleIntegralRight_congr fun y _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hcongr, MeasureTheory.riemannLiouvilleIntegralRight_smul, smul_eq_mul]

/-- Exact analytical evaluation of the auxiliary fractional flux for `ContinuousSFDE1D.example2`
on $(0, 2) \times \mathbb{R}$. -/
theorem example2_auxiliaryFlux_eq {α γ x t : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hx : x ∈ Set.Ioo (0 : ℝ) 2) :
    auxiliaryFlux (ContinuousSFDE1D.example2 α γ hα1 hα2 hγ0 hγ1)
        (fun y s ↦ Real.exp (-s) * y ^ 2 * (2 - y) ^ 2) x t =
      γ * t * Real.exp (-t) * example2_varpi α x -
        (1 - γ) * t * Real.exp (-t) * example2_varpi α (2 - x) := by
  obtain ⟨hL_eq, hR_eq⟩ := example2_fracIntegral_fun_eq α γ t hα1 hα2 hγ0 hγ1
  rw [auxiliaryFlux_def, hL_eq, hR_eq, deriv_const_smul_field, deriv_const_smul_field,
    (hasDerivAt_poly2_rl_left_pos hα1 hα2 hx.1).deriv,
    (hasDerivAt_poly2_rl_right_lt hα1 hα2 hx.2).deriv, smul_eq_mul, smul_eq_mul]
  dsimp [ContinuousSFDE1D.example2]
  have hmulL := poly2_flux_mul (α := α) hx.1
  have hmulR := poly2_flux_mul (α := α) (sub_pos.mpr hx.2)
  have hring : γ * (t * (5 + x ^ α)) * (Real.exp (-t) * poly2FluxProfile α x) +
        (1 - γ) * (t * (5 + (2 - x) ^ α)) * (Real.exp (-t) * -poly2FluxProfile α (2 - x)) =
      γ * t * Real.exp (-t) * ((5 + x ^ α) * poly2FluxProfile α x) -
        (1 - γ) * t * Real.exp (-t) * ((5 + (2 - x) ^ α) * poly2FluxProfile α (2 - x)) := by ring
  rw [hring, hmulL, hmulR]

private lemma hasDerivAt_example2_varpi {α x : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hx : 0 < x) :
    HasDerivAt (example2_varpi α) (example2_varpiDeriv α x) x := by
  have h1 := hasDerivAt_gamma_rpow α hx 2 3 4 (by linarith) (by norm_num) (by norm_num) 40
  have h2 := hasDerivAt_gamma_rpow α hx 3 4 5 (by linarith) (by norm_num) (by norm_num) 120
  have h3 := hasDerivAt_gamma_rpow α hx 4 5 6 (by linarith) (by norm_num) (by norm_num) 120
  have hp : ∀ (k : ℕ) (c : ℝ) (g : ℝ),
      HasDerivAt (fun s : ℝ ↦ c * s ^ k / g) (c * (k : ℝ) * x ^ (k - 1) / g) x :=
    fun k c g ↦ by simpa [mul_div_assoc] using
      (((hasDerivAt_pow k x).const_mul c).div_const g).congr_deriv (by ring)
  have h4 := hp 3 8 (Real.Gamma (4 - α))
  have h5 := hp 4 24 (Real.Gamma (5 - α))
  have h6 := hp 5 24 (Real.Gamma (6 - α))
  norm_num at h4 h5 h6
  exact (((((h1.sub h2).add h3).add h4).sub h5).add h6)

/-- Verification that $u(x, t) = e^{-t} x^2 (2 - x)^2$ is a classical solution of
`ContinuousSFDE1D.example2`. -/
theorem example2_isContinuousSFDE1DSolution {α γ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    IsContinuousSFDE1DSolution (ContinuousSFDE1D.example2 α γ hα1 hα2 hγ0 hγ1)
      (fun x t ↦ Real.exp (-t) * x ^ 2 * (2 - x) ^ 2) := by
  rw [isContinuousSFDE1DSolution_iff_isFluxSystemSolution]
  set P := ContinuousSFDE1D.example2 α γ hα1 hα2 hγ0 hγ1
  set u : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (-t) * x ^ 2 * (2 - x) ^ 2
  refine ⟨?_, ?_, ?_⟩
  · intro x hx t _
    dsimp [P, ContinuousSFDE1D.example2] at hx
    have hdt : deriv (fun s ↦ u x s) t = -u x t := by
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
        ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
      have hd := hexp.mul_const (x ^ 2 * (2 - x) ^ 2)
      have hcongr : (fun s ↦ u x s) = fun s ↦ Real.exp (-s) * (x ^ 2 * (2 - x) ^ 2) := by
        ext s; dsimp [u]; ring
      rw [hcongr, hd.deriv]
      dsimp [u]; ring
    have hev : (fun s ↦ auxiliaryFlux P u s t) =ᶠ[𝓝 x]
        fun s ↦ γ * t * Real.exp (-t) * example2_varpi α s -
          (1 - γ) * t * Real.exp (-t) * example2_varpi α (2 - s) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with s hs
      exact example2_auxiliaryFlux_eq hα1 hα2 hγ0 hγ1 hs
    have hd_sub := ((hasDerivAt_example2_varpi hα1 hα2 (sub_pos.mpr hx.2)).comp x
      ((hasDerivAt_id' x).const_sub 2)).congr_deriv
      (by ring : example2_varpiDeriv α (2 - x) * -1 = -example2_varpiDeriv α (2 - x))
    have hd_flux : HasDerivAt (fun s ↦ γ * t * Real.exp (-t) * example2_varpi α s -
          (1 - γ) * t * Real.exp (-t) * example2_varpi α (2 - s))
        (γ * t * Real.exp (-t) * example2_varpiDeriv α x +
          (1 - γ) * t * Real.exp (-t) * example2_varpiDeriv α (2 - x)) x :=
      (((hasDerivAt_example2_varpi hα1 hα2 hx.1).const_mul (γ * t * Real.exp (-t))).sub
        (hd_sub.const_mul ((1 - γ) * t * Real.exp (-t)))).congr_deriv (by ring)
    rw [hdt, (hd_flux.congr_of_eventuallyEq hev).deriv]
    dsimp [P, u, ContinuousSFDE1D.example2]
    ring
  · intro t _
    obtain ⟨hL_eq, hR_eq⟩ := example2_fracIntegral_fun_eq α γ t hα1 hα2 hγ0 hγ1
    have hmul2 := poly2_flux_mul (α := α) (by norm_num : (0 : ℝ) < 2)
    refine ⟨?_, ?_⟩
    · rw [auxiliaryFlux_def, hL_eq, hR_eq]
      dsimp [P, ContinuousSFDE1D.example2]
      rw [deriv_const_smul_field, deriv_const_smul_field,
        (hasDerivAt_poly2_rl_left_zero hα1 hα2).deriv,
        (hasDerivAt_poly2_rl_right_lt hα1 hα2 (by norm_num : (0 : ℝ) < 2)).deriv,
        smul_zero, smul_eq_mul, sub_zero, mul_zero, zero_add]
      have hring : (1 - γ) * (t * (5 + (2 : ℝ) ^ α)) *
            (Real.exp (-t) * -poly2FluxProfile α 2) =
          -(1 - γ) * t * Real.exp (-t) * ((5 + (2 : ℝ) ^ α) * poly2FluxProfile α 2) := by ring
      rw [hring, hmul2]
    · rw [auxiliaryFlux_def, hL_eq, hR_eq]
      dsimp [P, ContinuousSFDE1D.example2]
      rw [deriv_const_smul_field, deriv_const_smul_field,
        (hasDerivAt_poly2_rl_left_pos hα1 hα2 (by norm_num : (0 : ℝ) < 2)).deriv,
        (hasDerivAt_poly2_rl_right_two hα1 hα2).deriv, smul_eq_mul, smul_zero, mul_zero, add_zero]
      have hring : γ * (t * (5 + (2 : ℝ) ^ α)) * (Real.exp (-t) * poly2FluxProfile α 2) =
          γ * t * Real.exp (-t) * ((5 + (2 : ℝ) ^ α) * poly2FluxProfile α 2) := by ring
      rw [hring, hmul2]
  · intro x _
    simp [P, u, ContinuousSFDE1D.example2]

/-- Low-regularity symmetric benchmark one-dimensional SFDE on $[0, 1] \times [0, 1]$ with
$\gamma = 1 / 2$ and diffusivities $K^L(x, t) = K^R(x, t) = t (1 + x (1 - x))$. -/
noncomputable def ContinuousSFDE1D.example3 (α : ℝ)
    (hα1 : 1 < α) (hα2 : α < 2) : ContinuousSFDE1D where
  a := 0
  b := 1
  T := 1
  α := α
  γ := 1 / 2
  hab := zero_lt_one
  hT := zero_lt_one
  hα1 := hα1
  hα2 := hα2
  hγ0 := by norm_num
  hγ1 := by norm_num
  K_L := fun x t ↦ t * (1 + x * (1 - x))
  K_R := fun x t ↦ t * (1 + x * (1 - x))
  u0 := fun x ↦ 4 * x ^ (α / 2) * (1 - x) ^ (α / 2)
  phi := fun t ↦ -2 * t * Real.exp t * Real.Gamma (α + 1) * Real.cos (Real.pi * α / 2)
  varphi := fun t ↦ 2 * t * Real.exp t * Real.Gamma (α + 1) * Real.cos (Real.pi * α / 2)
  f := fun x t ↦ 4 * Real.exp t * x ^ (α / 2) * (1 - x) ^ (α / 2) -
    4 * t * Real.exp t * Real.Gamma (α + 1) * Real.cos (Real.pi * α / 2) *
      (1 / 2 + 3 * x * (1 - x))

/-- Exact analytical evaluation of the auxiliary fractional flux for `ContinuousSFDE1D.example3`
on $(0, 1) \times \mathbb{R}$, proved via `MeasureTheory.rieszFickianFlux_symm_rpow`. -/
theorem example3_auxiliaryFlux_eq {α x t : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    auxiliaryFlux (ContinuousSFDE1D.example3 α hα1 hα2)
        (fun y s ↦ 4 * Real.exp s * y ^ (α / 2) * (1 - y) ^ (α / 2)) x t =
      4 * t * Real.exp t * Real.Gamma (α + 1) * Real.cos (Real.pi * α / 2) *
        (1 + x * (1 - x)) * (x - 1 / 2) := by
  rw [auxiliaryFlux_eq]
  dsimp [ContinuousSFDE1D.example3]
  let w : ℝ → ℝ := fun y ↦ y ^ (α / 2) * (1 - y) ^ (α / 2)
  have hu : (fun y : ℝ ↦ 4 * Real.exp t * y ^ (α / 2) * (1 - y) ^ (α / 2)) =
      (4 * Real.exp t) • w := by
    ext y; simp only [Pi.smul_apply, smul_eq_mul, w]; ring
  have hK : MeasureTheory.rieszFickianFlux α (1 / 2) 0 1
        (fun s ↦ t * (1 + s * (1 - s))) (fun s ↦ t * (1 + s * (1 - s)))
        ((4 * Real.exp t) • w) x =
      (t * (1 + x * (1 - x))) *
        MeasureTheory.rieszFickianFlux α (1 / 2) 0 1 (fun _ ↦ 1) (fun _ ↦ 1)
          ((4 * Real.exp t) • w) x := by
    simp only [MeasureTheory.rieszFickianFlux_def, mul_one]; ring
  rw [hu, hK, MeasureTheory.rieszFickianFlux_const_smul,
    MeasureTheory.rieszFickianFlux_symm_rpow hα1 hα2 hx]
  ring

end Papers.arxiv_2312_10577
