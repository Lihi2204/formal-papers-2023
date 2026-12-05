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

public import Papers.arxiv_2312_10577.ContinuousModel

import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
import PaperLib.Analysis.SpecialFunctions.RieszFlux
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Classical Solutions of the Remaining One-Dimensional SFDE Benchmarks

Completes the full classical solution verifications for the remaining one-dimensional two-sided
variable-coefficient space-fractional diffusion equation (SFDE) benchmarks in
`Papers.arxiv_2312_10577`:

- the degenerate-diffusivity benchmark `ContinuousSFDE1D.example4` on $[0, 2] \times [0, 1]$ with
  $K^L(x, t) = K^R(x, t) = x(2 - x)$ and exact solution $u(x, t) = 4 t x (2 - x)$, including the
  exact closed-form auxiliary flux profile `example4_varpi`, its spatial derivative
  `example4_varpiDeriv`, the interior flux formula `example4_auxiliaryFlux_eq`, and full PDE,
  boundary, and initial verification `example4_isContinuousSFDE1DSolution`;
- the low-regularity symmetric benchmark `ContinuousSFDE1D.example3` on $[0, 1] \times [0, 1]$ with
  $u(x, t) = 4 e^t x^{\alpha / 2}(1 - x)^{\alpha / 2}$, establishing genuine two-sided classical
  differentiability of the left- and right-sided Riemann–Liouville fractional integrals at both
  endpoints $x = 0$ and $x = 1$ (via dominated convergence and Euler's Beta integral for the
  exterior left limit at $x = 0$ together with reflection symmetry) to prove
  `example3_isContinuousSFDE1DSolution` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_10577.example4_varpi`,
  `Papers.arxiv_2312_10577.example4_varpiDeriv`,
  `Papers.arxiv_2312_10577.ContinuousSFDE1D.example4`,
  `Papers.arxiv_2312_10577.example4_auxiliaryFlux_eq`,
  `Papers.arxiv_2312_10577.example4_isContinuousSFDE1DSolution`:
  closed-form flux profile, spatial derivative, problem specification, auxiliary flux formula, and
  classical solution proof for the degenerate-diffusivity benchmark on $[0, 2] \times [0, 1]$.
- `Papers.arxiv_2312_10577.example3_isContinuousSFDE1DSolution`:
  full classical solution proof (interior PDE, two-sided boundary fluxes at $x = 0$ and $x = 1$,
  and initial condition) for `ContinuousSFDE1D.example3`.

## Source correspondence

* `Fast_BCFD.Revision.tex`:
  - `\label{exam:1d-3}`: `example3_isContinuousSFDE1DSolution`.
  - `\label{exam:1d-4}`: `example4_varpi`, `example4_varpiDeriv`, `ContinuousSFDE1D.example4`,
    `example4_auxiliaryFlux_eq`, `example4_isContinuousSFDE1DSolution`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2312_10577

/-! ### 1. Degenerate-Diffusivity Benchmark (`exam:1d-4`) -/

/-- Spatial flux profile $\varpi(\alpha, x)$ appearing in the degenerate-diffusivity benchmark SFDE
on $[0, 2]$ with $K^L = K^R = x(2 - x)$ and $u(x, t) = 4 t x (2 - x)$. -/
def example4_varpi (α x : ℝ) : ℝ :=
  (4 * (3 - α) * x ^ (3 - α) - (10 - 2 * α) * x ^ (4 - α) + 2 * x ^ (5 - α)) /
    Real.Gamma (4 - α)

/-- Definitional unfolding of `example4_varpi`. -/
lemma example4_varpi_def (α x : ℝ) :
    example4_varpi α x =
      (4 * (3 - α) * x ^ (3 - α) - (10 - 2 * α) * x ^ (4 - α) + 2 * x ^ (5 - α)) /
        Real.Gamma (4 - α) := by
  unfold example4_varpi; rfl

/-- Spatial derivative $\partial_x \varpi(\alpha, x)$ of `example4_varpi` on $(0, 2)$. -/
def example4_varpiDeriv (α x : ℝ) : ℝ :=
  (4 * (3 - α) ^ 2 * x ^ (2 - α) - (10 - 2 * α) * (4 - α) * x ^ (3 - α) +
      2 * (5 - α) * x ^ (4 - α)) / Real.Gamma (4 - α)

/-- Definitional unfolding of `example4_varpiDeriv`. -/
lemma example4_varpiDeriv_def (α x : ℝ) :
    example4_varpiDeriv α x =
      (4 * (3 - α) ^ 2 * x ^ (2 - α) - (10 - 2 * α) * (4 - α) * x ^ (3 - α) +
          2 * (5 - α) * x ^ (4 - α)) / Real.Gamma (4 - α) := by
  unfold example4_varpiDeriv; rfl

/-- Degenerate-diffusivity benchmark one-dimensional SFDE on $[0, 2] \times [0, 1]$ with
$K^L(x, t) = K^R(x, t) = x(2 - x)$ and exact solution $u(x, t) = 4 t x (2 - x)$. -/
def ContinuousSFDE1D.example4 (α γ : ℝ)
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
  K_L := fun x _ ↦ x * (2 - x)
  K_R := fun x _ ↦ x * (2 - x)
  u0 := fun _ ↦ 0
  phi := fun _ ↦ 0
  varphi := fun _ ↦ 0
  f := fun x t ↦ 4 * x * (2 - x) -
    4 * t * (γ * example4_varpiDeriv α x + (1 - γ) * example4_varpiDeriv α (2 - x))

/-- Definitional unfolding of `ContinuousSFDE1D.example4`. -/
lemma ContinuousSFDE1D.example4_def (α γ : ℝ)
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ContinuousSFDE1D.example4 α γ hα1 hα2 hγ0 hγ1 = {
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
      K_L := fun x _ ↦ x * (2 - x)
      K_R := fun x _ ↦ x * (2 - x)
      u0 := fun _ ↦ 0
      phi := fun _ ↦ 0
      varphi := fun _ ↦ 0
      f := fun x t ↦ 4 * x * (2 - x) -
        4 * t * (γ * example4_varpiDeriv α x + (1 - γ) * example4_varpiDeriv α (2 - x))
    } := by
  unfold ContinuousSFDE1D.example4; rfl

private lemma poly1_rl_left_pos {α x : ℝ} (hα2 : α < 2) (hx : 0 < x) :
    MeasureTheory.riemannLiouvilleIntegral (2 - α) 0 (fun y : ℝ ↦ y * (2 - y)) x =
      2 * x ^ (3 - α) / Real.Gamma (4 - α) - 2 * x ^ (4 - α) / Real.Gamma (5 - α) := by
  have hcongr : MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
        (fun y : ℝ ↦ y * (2 - y)) x =
      MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
        ((2 : ℝ) • (fun y : ℝ ↦ (y - 0) ^ (1 : ℝ)) +
          (-1 : ℝ) • (fun y : ℝ ↦ (y - 0) ^ (2 : ℝ))) x := by
    refine MeasureTheory.riemannLiouvilleIntegral_congr fun y _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_zero, Real.rpow_one, Real.rpow_two]
    ring
  have hi1 : MeasureTheory.RiemannLiouvilleIntegrable (2 - α) 0
      ((2 : ℝ) • fun y : ℝ ↦ (y - 0) ^ (1 : ℝ)) x :=
    (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (by linarith)
      (by fun_prop)).smul 2
  have hi2 : MeasureTheory.RiemannLiouvilleIntegrable (2 - α) 0
      ((-1 : ℝ) • fun y : ℝ ↦ (y - 0) ^ (2 : ℝ)) x :=
    (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (by linarith)
      (by fun_prop)).smul (-1)
  rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_add hi1 hi2,
    MeasureTheory.riemannLiouvilleIntegral_const_smul,
    MeasureTheory.riemannLiouvilleIntegral_const_smul,
    MeasureTheory.riemannLiouvilleIntegral_sub_rpow (by linarith) (by norm_num) hx,
    MeasureTheory.riemannLiouvilleIntegral_sub_rpow (by linarith) (by norm_num) hx,
    sub_zero, smul_eq_mul, smul_eq_mul,
    show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) + 1 = 3 by norm_num,
    Real.Gamma_two,
    show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
    show (2 - α) + 1 + 1 = 4 - α by ring, show (2 - α) + 1 = 3 - α by ring,
    show (2 - α) + 2 + 1 = 5 - α by ring, show (2 - α) + 2 = 4 - α by ring]
  norm_num [Nat.factorial]
  ring

private lemma poly1_rl_right_lt {α x : ℝ} (hα2 : α < 2) (hx : x < 2) :
    MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 2 (fun y : ℝ ↦ y * (2 - y)) x =
      2 * (2 - x) ^ (3 - α) / Real.Gamma (4 - α) -
        2 * (2 - x) ^ (4 - α) / Real.Gamma (5 - α) := by
  rw [MeasureTheory.riemannLiouvilleIntegralRight_eq_left_comp_sub (2 - α) 0 2 _ x,
    show (0 : ℝ) + 2 - x = 2 - x by ring]
  have hcongr : MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
        (fun s : ℝ ↦ (0 + 2 - s) * (2 - (0 + 2 - s))) (2 - x) =
      MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
        (fun s : ℝ ↦ s * (2 - s)) (2 - x) :=
    MeasureTheory.riemannLiouvilleIntegral_congr fun s _ ↦ by ring
  rw [hcongr, poly1_rl_left_pos hα2 (sub_pos.mpr hx)]

private def poly1FluxProfile (α x : ℝ) : ℝ :=
  2 * x ^ (2 - α) / Real.Gamma (3 - α) - 2 * x ^ (3 - α) / Real.Gamma (4 - α)

private lemma hasDerivAt_gamma_rpow_ex4 (α : ℝ) {x : ℝ} (hx : 0 < x) (m0 m m1 : ℝ)
    (hm : m - α ≠ 0) (hm0 : m0 = m - 1) (hm1 : m1 = m + 1) (K : ℝ) :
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

private lemma hasDerivAt_poly1_rl_left_pos {α x : ℝ} (hα2 : α < 2) (hx : 0 < x) :
    HasDerivAt
      (MeasureTheory.riemannLiouvilleIntegral (2 - α) 0 (fun y : ℝ ↦ y * (2 - y)))
      (poly1FluxProfile α x) x := by
  have hev : MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
        (fun y : ℝ ↦ y * (2 - y)) =ᶠ[𝓝 x]
      fun s : ℝ ↦ 2 * s ^ (3 - α) / Real.Gamma (4 - α) -
        2 * s ^ (4 - α) / Real.Gamma (5 - α) := by
    filter_upwards [Ioi_mem_nhds hx] with s hs
    exact poly1_rl_left_pos hα2 (mem_Ioi.mp hs)
  have h3 := hasDerivAt_gamma_rpow_ex4 α hx 2 3 4 (by linarith) (by norm_num) (by norm_num) 2
  have h4 := hasDerivAt_gamma_rpow_ex4 α hx 3 4 5 (by linarith) (by norm_num) (by norm_num) 2
  exact (h3.sub h4).congr_of_eventuallyEq hev

private lemma hasDerivAt_poly1_rl_right_lt {α x : ℝ} (hα2 : α < 2) (hx : x < 2) :
    HasDerivAt
      (MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 2 (fun y : ℝ ↦ y * (2 - y)))
      (-poly1FluxProfile α (2 - x)) x := by
  have hev : MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 2
        (fun y : ℝ ↦ y * (2 - y)) =ᶠ[𝓝 x]
      fun s : ℝ ↦ 2 * (2 - s) ^ (3 - α) / Real.Gamma (4 - α) -
        2 * (2 - s) ^ (4 - α) / Real.Gamma (5 - α) := by
    filter_upwards [Iio_mem_nhds hx] with s hs
    exact poly1_rl_right_lt hα2 (mem_Iio.mp hs)
  have h3 := (hasDerivAt_gamma_rpow_ex4 α (sub_pos.mpr hx) 2 3 4 (by linarith) (by norm_num)
    (by norm_num) 2).comp x ((hasDerivAt_id' x).const_sub 2)
  have h4 := (hasDerivAt_gamma_rpow_ex4 α (sub_pos.mpr hx) 3 4 5 (by linarith) (by norm_num)
    (by norm_num) 2).comp x ((hasDerivAt_id' x).const_sub 2)
  refine ((h3.sub h4).congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp [poly1FluxProfile]; ring

private lemma hasDerivAt_poly1_rl_left_zero {α : ℝ} (hα2 : α < 2) :
    HasDerivAt
      (MeasureTheory.riemannLiouvilleIntegral (2 - α) 0 (fun y : ℝ ↦ y * (2 - y)))
      0 0 := by
  let f := MeasureTheory.riemannLiouvilleIntegral (2 - α) 0 (fun y : ℝ ↦ y * (2 - y))
  have hf0 : f 0 = 0 := MeasureTheory.riemannLiouvilleIntegral_same (2 - α) 0 _
  have hG4 : 0 < Real.Gamma (4 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hG5 : 0 < Real.Gamma (5 - α) := Real.Gamma_pos_of_pos (by linarith)
  let C : ℝ := 2 / Real.Gamma (4 - α) + 2 / Real.Gamma (5 - α)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hlim : Tendsto (fun t : ℝ ↦ C * |t| ^ (2 - α)) (𝓝[≠] 0) (𝓝 (C * |0| ^ (2 - α))) := by
    refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
    exact continuousAt_const.mul
      (continuous_abs.continuousAt.rpow_const (Or.inr (by linarith : 0 ≤ 2 - α)))
  rw [abs_zero, Real.zero_rpow (by linarith), mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1)), self_mem_nhdsWithin] with t ht ht0
  change ‖t⁻¹ • (f (0 + t) - f 0)‖ ≤ C * |t| ^ (2 - α)
  rw [hf0, sub_zero, zero_add, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, ← div_eq_inv_mul,
    div_le_iff₀ (abs_pos.mpr ht0)]
  rcases le_or_gt t 0 with ht_le | ht_pos
  · have hft0 : f t = 0 := MeasureTheory.riemannLiouvilleIntegral_of_le ht_le _
    rw [hft0, abs_zero]
    exact mul_nonneg (mul_nonneg (by dsimp [C]; positivity) (Real.rpow_nonneg (abs_nonneg t) _))
      (abs_nonneg t)
  · have hft : f t = 2 * t ^ (3 - α) / Real.Gamma (4 - α) -
        2 * t ^ (4 - α) / Real.Gamma (5 - α) := poly1_rl_left_pos hα2 ht_pos
    have h4le3 : t ^ (4 - α) ≤ t ^ (3 - α) := by
      rw [show (4 : ℝ) - α = (3 - α) + 1 by ring, Real.rpow_add ht_pos, Real.rpow_one]
      exact mul_le_of_le_one_right (Real.rpow_nonneg ht_pos.le _) ht.2.le
    have h3eq : t ^ (3 - α) = t ^ (2 - α) * t := by
      rw [show (3 : ℝ) - α = (2 - α) + 1 by ring, Real.rpow_add ht_pos, Real.rpow_one]
    have h3nn : 0 ≤ t ^ (3 - α) := Real.rpow_nonneg ht_pos.le _
    have h4nn : 0 ≤ t ^ (4 - α) := Real.rpow_nonneg ht_pos.le _
    rw [hft, abs_of_pos ht_pos]
    calc |2 * t ^ (3 - α) / Real.Gamma (4 - α) - 2 * t ^ (4 - α) / Real.Gamma (5 - α)|
        ≤ |2 * t ^ (3 - α) / Real.Gamma (4 - α)| +
            |2 * t ^ (4 - α) / Real.Gamma (5 - α)| := abs_sub _ _
      _ = 2 / Real.Gamma (4 - α) * t ^ (3 - α) + 2 / Real.Gamma (5 - α) * t ^ (4 - α) := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; ring
      _ ≤ 2 / Real.Gamma (4 - α) * t ^ (3 - α) + 2 / Real.Gamma (5 - α) * t ^ (3 - α) := by
          gcongr
      _ = C * t ^ (2 - α) * t := by rw [h3eq]; dsimp [C]; ring

private lemma hasDerivAt_poly1_rl_right_two {α : ℝ} (hα2 : α < 2) :
    HasDerivAt
      (MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 2 (fun y : ℝ ↦ y * (2 - y)))
      0 2 := by
  have heq : MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 2 (fun y : ℝ ↦ y * (2 - y)) =
      fun s : ℝ ↦ MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
        (fun y : ℝ ↦ y * (2 - y)) (2 - s) := by
    ext s
    rw [MeasureTheory.riemannLiouvilleIntegralRight_eq_left_comp_sub (2 - α) 0 2 _ s,
      show (0 : ℝ) + 2 - s = 2 - s by ring]
    exact MeasureTheory.riemannLiouvilleIntegral_congr fun y _ ↦ by ring
  rw [heq]
  have hcomp := (hasDerivAt_poly1_rl_left_zero hα2).comp_of_eq (2 : ℝ)
    ((hasDerivAt_id' (2 : ℝ)).const_sub 2) (by norm_num)
  rw [zero_mul] at hcomp
  exact hcomp

private lemma poly1_flux_mul {α x : ℝ} (hα2 : α < 2) (hx : 0 < x) :
    x * (2 - x) * poly1FluxProfile α x = example4_varpi α x := by
  have hG3 : Real.Gamma (3 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h3α : (3 : ℝ) - α ≠ 0 := by linarith
  have hgam : Real.Gamma (4 - α) = (3 - α) * Real.Gamma (3 - α) := by
    rw [show (4 : ℝ) - α = (3 - α) + 1 by ring]
    exact Real.Gamma_add_one h3α
  have hpow3 : x ^ (2 - α) * x = x ^ (3 - α) := by
    rw [show (3 : ℝ) - α = (2 - α) + 1 by ring, Real.rpow_add hx, Real.rpow_one]
  have hpow4 : x ^ (2 - α) * x ^ 2 = x ^ (4 - α) := by
    rw [show (4 : ℝ) - α = (2 - α) + 2 by ring, Real.rpow_add hx, Real.rpow_two]
  have hpow4' : x ^ (3 - α) * x = x ^ (4 - α) := by
    rw [show (4 : ℝ) - α = (3 - α) + 1 by ring, Real.rpow_add hx, Real.rpow_one]
  have hpow5 : x ^ (3 - α) * x ^ 2 = x ^ (5 - α) := by
    rw [show (5 : ℝ) - α = (3 - α) + 2 by ring, Real.rpow_add hx, Real.rpow_two]
  dsimp [poly1FluxProfile]
  rw [example4_varpi_def, hgam]
  have hdiv : 2 * x ^ (2 - α) / Real.Gamma (3 - α) -
        2 * x ^ (3 - α) / ((3 - α) * Real.Gamma (3 - α)) =
      (2 * (3 - α) * x ^ (2 - α) - 2 * x ^ (3 - α)) / ((3 - α) * Real.Gamma (3 - α)) := by
    field_simp [h3α, hG3]
  rw [hdiv]
  calc x * (2 - x) *
        ((2 * (3 - α) * x ^ (2 - α) - 2 * x ^ (3 - α)) / ((3 - α) * Real.Gamma (3 - α)))
      = (4 * (3 - α) * (x ^ (2 - α) * x) - 2 * (3 - α) * (x ^ (2 - α) * x ^ 2) -
          4 * (x ^ (3 - α) * x) + 2 * (x ^ (3 - α) * x ^ 2)) /
          ((3 - α) * Real.Gamma (3 - α)) := by ring
    _ = (4 * (3 - α) * x ^ (3 - α) - (10 - 2 * α) * x ^ (4 - α) + 2 * x ^ (5 - α)) /
          ((3 - α) * Real.Gamma (3 - α)) := by
        rw [hpow3, hpow4, hpow4', hpow5]; ring

private lemma example4_fracIntegral_fun_eq (α γ t : ℝ)
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (fun s ↦ leftFracIntegral (ContinuousSFDE1D.example4 α γ hα1 hα2 hγ0 hγ1)
        (fun y r ↦ 4 * r * y * (2 - y)) s t) =
      (4 * t) • MeasureTheory.riemannLiouvilleIntegral (2 - α) 0 (fun y : ℝ ↦ y * (2 - y)) ∧
    (fun s ↦ rightFracIntegral (ContinuousSFDE1D.example4 α γ hα1 hα2 hγ0 hγ1)
        (fun y r ↦ 4 * r * y * (2 - y)) s t) =
      (4 * t) •
        MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 2 (fun y : ℝ ↦ y * (2 - y)) := by
  refine ⟨?_, ?_⟩
  · ext s; rw [leftFracIntegral_def, ContinuousSFDE1D.example4_def]
    have hcongr : MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
          (fun y : ℝ ↦ 4 * t * y * (2 - y)) s =
        MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
          ((4 * t) • fun y : ℝ ↦ y * (2 - y)) s :=
      MeasureTheory.riemannLiouvilleIntegral_congr fun y _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_const_smul]; rfl
  · ext s; rw [rightFracIntegral_def, ContinuousSFDE1D.example4_def]
    have hcongr : MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 2
          (fun y : ℝ ↦ 4 * t * y * (2 - y)) s =
        MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 2
          ((4 * t) • fun y : ℝ ↦ y * (2 - y)) s :=
      MeasureTheory.riemannLiouvilleIntegralRight_congr fun y _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hcongr, MeasureTheory.riemannLiouvilleIntegralRight_smul]; rfl

/-- Exact analytical evaluation of the auxiliary fractional flux for `ContinuousSFDE1D.example4`
on $(0, 2) \times \mathbb{R}$. -/
theorem example4_auxiliaryFlux_eq {α γ x t : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hx : x ∈ Set.Ioo (0 : ℝ) 2) :
    auxiliaryFlux (ContinuousSFDE1D.example4 α γ hα1 hα2 hγ0 hγ1)
        (fun y s ↦ 4 * s * y * (2 - y)) x t =
      4 * t * (γ * example4_varpi α x - (1 - γ) * example4_varpi α (2 - x)) := by
  obtain ⟨hL_eq, hR_eq⟩ := example4_fracIntegral_fun_eq α γ t hα1 hα2 hγ0 hγ1
  rw [auxiliaryFlux_def, hL_eq, hR_eq, deriv_const_smul_field, deriv_const_smul_field,
    (hasDerivAt_poly1_rl_left_pos hα2 hx.1).deriv,
    (hasDerivAt_poly1_rl_right_lt hα2 hx.2).deriv, smul_eq_mul, smul_eq_mul,
    ContinuousSFDE1D.example4_def]
  dsimp only
  have hmulL := poly1_flux_mul hα2 hx.1
  have hmulR := poly1_flux_mul hα2 (sub_pos.mpr hx.2)
  have hmulR' : x * (2 - x) * poly1FluxProfile α (2 - x) = example4_varpi α (2 - x) := by
    rw [show x * (2 - x) = (2 - x) * (2 - (2 - x)) by ring]
    exact hmulR
  calc γ * (x * (2 - x)) * (4 * t * poly1FluxProfile α x) +
        (1 - γ) * (x * (2 - x)) * (4 * t * -poly1FluxProfile α (2 - x))
      = 4 * t * (γ * (x * (2 - x) * poly1FluxProfile α x) -
          (1 - γ) * (x * (2 - x) * poly1FluxProfile α (2 - x))) := by ring
    _ = 4 * t * (γ * example4_varpi α x - (1 - γ) * example4_varpi α (2 - x)) := by
        rw [hmulL, hmulR']

private lemma hasDerivAt_example4_varpi {α x : ℝ} (hx : 0 < x) :
    HasDerivAt (example4_varpi α) (example4_varpiDeriv α x) x := by
  have hr : ∀ (c p : ℝ), HasDerivAt (fun s : ℝ ↦ c * s ^ p) (c * p * x ^ (p - 1)) x := by
    intro c p
    exact (((hasDerivAt_id' x).rpow_const (p := p) (Or.inl hx.ne')).const_mul c).congr_deriv
      (by ring)
  have h1 := hr (4 * (3 - α)) (3 - α)
  have h2 := hr (10 - 2 * α) (4 - α)
  have h3 := hr 2 (5 - α)
  have hcongr : example4_varpi α = fun s : ℝ ↦
      (4 * (3 - α) * s ^ (3 - α) - (10 - 2 * α) * s ^ (4 - α) + 2 * s ^ (5 - α)) /
        Real.Gamma (4 - α) := funext (example4_varpi_def α)
  rw [hcongr, example4_varpiDeriv_def]
  refine (((h1.sub h2).add h3).div_const (Real.Gamma (4 - α))).congr_deriv ?_
  rw [show (3 : ℝ) - α - 1 = 2 - α by ring, show (4 : ℝ) - α - 1 = 3 - α by ring,
    show (5 : ℝ) - α - 1 = 4 - α by ring]
  ring

/-- Verification that $u(x, t) = 4 t x (2 - x)$ is a classical solution of
`ContinuousSFDE1D.example4`. -/
theorem example4_isContinuousSFDE1DSolution {α γ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    IsContinuousSFDE1DSolution (ContinuousSFDE1D.example4 α γ hα1 hα2 hγ0 hγ1)
      (fun x t ↦ 4 * t * x * (2 - x)) := by
  rw [isContinuousSFDE1DSolution_iff_isFluxSystemSolution]
  set P := ContinuousSFDE1D.example4 α γ hα1 hα2 hγ0 hγ1
  set u : ℝ → ℝ → ℝ := fun x t ↦ 4 * t * x * (2 - x)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx t _
    have hx' : x ∈ Set.Ioo (0 : ℝ) 2 := by
      simpa [P, ContinuousSFDE1D.example4_def] using hx
    have hdt : deriv (fun s ↦ u x s) t = 4 * x * (2 - x) := by
      have hd : HasDerivAt (fun s : ℝ ↦ (4 * x * (2 - x)) * s) (4 * x * (2 - x)) t := by
        simpa using (hasDerivAt_id' t).const_mul (4 * x * (2 - x))
      have hcongr : (fun s ↦ u x s) = fun s ↦ (4 * x * (2 - x)) * s := by
        ext s; dsimp [u]; ring
      rw [hcongr, hd.deriv]
    have hev : (fun s ↦ auxiliaryFlux P u s t) =ᶠ[𝓝 x]
        fun s ↦ 4 * t * (γ * example4_varpi α s - (1 - γ) * example4_varpi α (2 - s)) := by
      filter_upwards [Ioo_mem_nhds hx'.1 hx'.2] with s hs
      exact example4_auxiliaryFlux_eq hα1 hα2 hγ0 hγ1 hs
    have hd_sub := ((hasDerivAt_example4_varpi (α := α) (sub_pos.mpr hx'.2)).comp x
      ((hasDerivAt_id' x).const_sub 2)).congr_deriv
      (by ring : example4_varpiDeriv α (2 - x) * -1 = -example4_varpiDeriv α (2 - x))
    have hd_flux : HasDerivAt
        (fun s ↦ 4 * t * (γ * example4_varpi α s - (1 - γ) * example4_varpi α (2 - s)))
        (4 * t * (γ * example4_varpiDeriv α x + (1 - γ) * example4_varpiDeriv α (2 - x))) x :=
      ((((hasDerivAt_example4_varpi (α := α) hx'.1).const_mul γ).sub
        (hd_sub.const_mul (1 - γ))).const_mul (4 * t)).congr_deriv (by ring)
    rw [hdt, (hd_flux.congr_of_eventuallyEq hev).deriv]
    dsimp [P]
    rw [ContinuousSFDE1D.example4_def]
  · intro t _
    obtain ⟨hL_eq, hR_eq⟩ := example4_fracIntegral_fun_eq α γ t hα1 hα2 hγ0 hγ1
    refine ⟨?_, ?_⟩
    · rw [auxiliaryFlux_def, hL_eq, hR_eq, deriv_const_smul_field, deriv_const_smul_field]
      dsimp [P]
      rw [ContinuousSFDE1D.example4_def]
      dsimp only
      rw [(hasDerivAt_poly1_rl_left_zero hα2).deriv,
        (hasDerivAt_poly1_rl_right_lt hα2 (by norm_num : (0 : ℝ) < 2)).deriv]
      ring
    · rw [auxiliaryFlux_def, hL_eq, hR_eq, deriv_const_smul_field, deriv_const_smul_field]
      dsimp [P]
      rw [ContinuousSFDE1D.example4_def]
      dsimp only
      rw [(hasDerivAt_poly1_rl_left_pos hα2 (by norm_num : (0 : ℝ) < 2)).deriv,
        (hasDerivAt_poly1_rl_right_two hα2).deriv]
      ring
  · intro x _
    dsimp [P]
    rw [ContinuousSFDE1D.example4_def]
    simp [u]

/-! ### 2. Low-Regularity Symmetric Benchmark (`exam:1d-3`) -/

private lemma example3_symm_fracIntegral_eq {α : ℝ} :
    MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 1
        (fun y : ℝ ↦ y ^ (α / 2) * (1 - y) ^ (α / 2)) =
      fun x : ℝ ↦ MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
        (fun y : ℝ ↦ y ^ (α / 2) * (1 - y) ^ (α / 2)) (1 - x) := by
  ext x
  rw [MeasureTheory.riemannLiouvilleIntegralRight_eq_left_comp_sub (2 - α) 0 1 _ x,
    show (0 : ℝ) + 1 - x = 1 - x by ring]
  refine MeasureTheory.riemannLiouvilleIntegral_congr fun s _ ↦ ?_
  rw [show (0 : ℝ) + 1 - s = 1 - s by ring, sub_sub_cancel, mul_comm]

private lemma hasDerivAt_example3_left_zero {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    HasDerivAt
      (MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
        (fun y : ℝ ↦ y ^ (α / 2) * (1 - y) ^ (α / 2))) 0 0 := by
  let w : ℝ → ℝ := fun y ↦ y ^ (α / 2) * (1 - y) ^ (α / 2)
  let I_L := MeasureTheory.riemannLiouvilleIntegral (2 - α) 0 w
  have hI0 : I_L 0 = 0 := MeasureTheory.riemannLiouvilleIntegral_same (2 - α) 0 w
  have hG3 : 0 < Real.Gamma (3 - α) := Real.Gamma_pos_of_pos (by linarith)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (1 - α / 2) / Real.Gamma (3 - α))
      (𝓝[≠] 0) (𝓝 (|0| ^ (1 - α / 2) / Real.Gamma (3 - α))) := by
    refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
    exact (continuous_abs.continuousAt.rpow_const
      (Or.inr (by linarith : 0 ≤ 1 - α / 2))).div_const _
  rw [abs_zero, Real.zero_rpow (by linarith), zero_div] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1)), self_mem_nhdsWithin] with t ht ht0
  change ‖t⁻¹ • (I_L (0 + t) - I_L 0)‖ ≤ |t| ^ (1 - α / 2) / Real.Gamma (3 - α)
  rw [hI0, sub_zero, zero_add, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, ← div_eq_inv_mul,
    div_le_iff₀ (abs_pos.mpr ht0)]
  rcases le_or_gt t 0 with ht_le | ht_pos
  · have hIt0 : I_L t = 0 := MeasureTheory.riemannLiouvilleIntegral_of_le ht_le w
    rw [hIt0, abs_zero]
    positivity
  · have hM : ∀ y ∈ Ioo (0 : ℝ) t, ‖w y‖ ≤ t ^ (α / 2) := by
      intro y hy
      have hy0 : 0 ≤ y := hy.1.le
      have h1y0 : 0 ≤ 1 - y := by linarith [hy.2, ht.2]
      have hy_le : y ^ (α / 2) ≤ t ^ (α / 2) :=
        Real.rpow_le_rpow hy0 hy.2.le (by positivity)
      have h1y_le : (1 - y) ^ (α / 2) ≤ 1 := by
        simpa using Real.rpow_le_rpow h1y0 (by linarith [hy.1] : 1 - y ≤ 1) (by positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hy0 _)
        (Real.rpow_nonneg h1y0 _))]
      exact (mul_le_of_le_one_right (Real.rpow_nonneg hy0 _) h1y_le).trans hy_le
    have hbd := MeasureTheory.norm_riemannLiouvilleIntegral_le (a := 0) (f := w)
      (by linarith : 0 < 2 - α) ht_pos.le hM
    have hpow : t ^ (α / 2) * t ^ (2 - α) = t ^ (1 - α / 2) * t := by
      rw [← Real.rpow_add ht_pos, show α / 2 + (2 - α) = (1 - α / 2) + 1 by ring,
        Real.rpow_add ht_pos, Real.rpow_one]
    rw [Real.norm_eq_abs, sub_zero, show (2 - α) + 1 = 3 - α by ring, hpow] at hbd
    rw [abs_of_pos ht_pos]
    calc |I_L t| ≤ t ^ (1 - α / 2) * t / Real.Gamma (3 - α) := hbd
      _ = t ^ (1 - α / 2) / Real.Gamma (3 - α) * t := by ring

private lemma symmBeta_gamma_deriv_eq {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    (α - 1) * Real.Gamma (1 - α / 2) * Real.Gamma (1 + α / 2) / Real.Gamma (2 - α) =
      -Real.Gamma (α + 1) * Real.cos (Real.pi * α / 2) := by
  let w : ℝ → ℝ := fun y ↦ y ^ (α / 2) * (1 - y) ^ (α / 2)
  let C : ℝ := Real.Gamma (1 - α / 2) * Real.Gamma (1 + α / 2) / (4 * Real.Gamma (2 - α))
  have hx : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hev : (fun y : ℝ ↦
        MeasureTheory.riemannLiouvilleIntegral (2 - α) 0 w y +
        MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 1 w y) =ᶠ[𝓝 (3 / 4 : ℝ)]
      fun y : ℝ ↦ C * (1 + 4 * (1 - α) * (y - 1 / 2) ^ 2) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 3 / 4)
      (by norm_num : (3 / 4 : ℝ) < 1)] with y hy
    exact MeasureTheory.riemannLiouvilleIntegral_add_right_symm_rpow hα1 hα2 hy
  have hd : HasDerivAt (fun y : ℝ ↦ C * (1 + 4 * (1 - α) * (y - 1 / 2) ^ 2))
      (C * (8 * (1 - α)) * (3 / 4 - 1 / 2)) (3 / 4) := by
    have hsub : HasDerivAt (fun y : ℝ ↦ y - 1 / 2) 1 (3 / 4) :=
      (hasDerivAt_id' (3 / 4)).sub_const (1 / 2)
    have hsq : HasDerivAt (fun y : ℝ ↦ (y - 1 / 2) ^ 2) (2 * ((3 / 4 : ℝ) - 1 / 2)) (3 / 4) := by
      simpa using hsub.fun_pow 2
    exact (((hsq.const_mul (4 * (1 - α))).const_add 1).const_mul C).congr_deriv (by ring)
  have h1 := (hd.congr_of_eventuallyEq hev).deriv
  have h2 := MeasureTheory.deriv_riemannLiouvilleIntegral_add_right_symm_rpow hα1 hα2 hx
  have hEq : C * (8 * (1 - α)) * (3 / 4 - 1 / 2) =
      2 * Real.Gamma (α + 1) * Real.cos (Real.pi * α / 2) * (3 / 4 - 1 / 2) := h1.symm.trans h2
  have hC : C * (8 * (1 - α)) = 2 * Real.Gamma (α + 1) * Real.cos (Real.pi * α / 2) := by
    linarith
  calc (α - 1) * Real.Gamma (1 - α / 2) * Real.Gamma (1 + α / 2) / Real.Gamma (2 - α)
      = -(C * (8 * (1 - α)) / 2) := by dsimp [C]; ring
    _ = -Real.Gamma (α + 1) * Real.cos (Real.pi * α / 2) := by rw [hC]; ring

private lemma continuous_symmBetaProfile {α : ℝ} (hα : 0 ≤ α) :
    Continuous (fun y : ℝ ↦ y ^ (α / 2) * (1 - y) ^ (α / 2)) := by
  refine continuous_iff_continuousAt.mpr fun y ↦ ?_
  exact (Real.continuousAt_rpow_const y (α / 2) (Or.inr (by positivity))).mul
    ((Real.continuousAt_rpow_const (1 - y) (α / 2) (Or.inr (by positivity))).comp
      (continuousAt_const.sub continuousAt_id))

private lemma hasDerivWithinAt_example3_right_Ici_zero {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    HasDerivWithinAt
      (MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 1
        (fun y : ℝ ↦ y ^ (α / 2) * (1 - y) ^ (α / 2)))
      (-Real.Gamma (α + 1) * Real.cos (Real.pi * α / 2)) (Ici 0) 0 := by
  let w : ℝ → ℝ := fun y ↦ y ^ (α / 2) * (1 - y) ^ (α / 2)
  let I_L := MeasureTheory.riemannLiouvilleIntegral (2 - α) 0 w
  let I_R := MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 1 w
  let C : ℝ := Real.Gamma (1 - α / 2) * Real.Gamma (1 + α / 2) / (4 * Real.Gamma (2 - α))
  let g : ℝ → ℝ := fun y ↦ C * (1 + 4 * (1 - α) * (y - 1 / 2) ^ 2)
  have hw_cont : Continuous w := continuous_symmBetaProfile (by linarith)
  have hIL_cont : ContinuousOn I_L (Icc 0 1) :=
    MeasureTheory.continuousOn_riemannLiouvilleIntegral (by linarith) zero_le_one
      hw_cont.continuousOn
  have hIR_cont : ContinuousOn I_R (Icc 0 1) := by
    have heq : I_R = fun x ↦ I_L (1 - x) := example3_symm_fracIntegral_eq
    rw [heq]
    exact hIL_cont.comp (continuous_const.sub continuous_id).continuousOn
      fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hsum_cont : ContinuousWithinAt (fun y ↦ I_L y + I_R y) (Ici 0) 0 :=
    ((hIL_cont.add hIR_cont).continuousWithinAt ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE zero_lt_one)
  have hg_cont : ContinuousWithinAt g (Ici 0) 0 :=
    (((continuousAt_const.add (continuousAt_const.mul
      (((continuousAt_id.sub continuousAt_const).pow 2)))).const_mul C)).continuousWithinAt
  have hlim_eq : Tendsto (fun y ↦ I_L y + I_R y) (𝓝[>] 0) (𝓝 (I_L 0 + I_R 0)) :=
    hsum_cont.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hlim_g : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
    hg_cont.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hev_Ioi : (fun y ↦ I_L y + I_R y) =ᶠ[𝓝[>] (0 : ℝ)] g := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
    exact MeasureTheory.riemannLiouvilleIntegral_add_right_symm_rpow hα1 hα2 hy
  have h0 : I_L 0 + I_R 0 = g 0 := tendsto_nhds_unique (hlim_eq.congr' hev_Ioi) hlim_g
  have hev_Ici : (fun y ↦ I_L y + I_R y) =ᶠ[𝓝[Ici (0 : ℝ)] 0] g := by
    filter_upwards [Ico_mem_nhdsGE zero_lt_one] with y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hy0
    · exact h0
    · exact MeasureTheory.riemannLiouvilleIntegral_add_right_symm_rpow hα1 hα2 ⟨hy0, hy.2⟩
  have hd_g : HasDerivAt g (-Real.Gamma (α + 1) * Real.cos (Real.pi * α / 2)) 0 := by
    have hsub : HasDerivAt (fun y : ℝ ↦ y - 1 / 2) 1 0 := (hasDerivAt_id' 0).sub_const (1 / 2)
    have hsq : HasDerivAt (fun y : ℝ ↦ (y - 1 / 2) ^ 2) (2 * ((0 : ℝ) - 1 / 2)) 0 := by
      simpa using hsub.fun_pow 2
    have hdg := (((hsq.const_mul (4 * (1 - α))).const_add 1).const_mul C).congr_deriv
      (show C * (4 * (1 - α) * (2 * ((0 : ℝ) - 1 / 2))) =
        (α - 1) * Real.Gamma (1 - α / 2) * Real.Gamma (1 + α / 2) / Real.Gamma (2 - α) by
        dsimp [C]; ring)
    rw [symmBeta_gamma_deriv_eq hα1 hα2] at hdg
    exact hdg
  have hd_sum : HasDerivWithinAt (fun y ↦ I_L y + I_R y)
      (-Real.Gamma (α + 1) * Real.cos (Real.pi * α / 2)) (Ici 0) 0 :=
    hd_g.hasDerivWithinAt.congr_of_eventuallyEq hev_Ici h0
  have hd_L : HasDerivWithinAt I_L 0 (Ici 0) 0 :=
    (hasDerivAt_example3_left_zero hα1 hα2).hasDerivWithinAt
  have hIR_eq : I_R = fun y ↦ (I_L y + I_R y) - I_L y := by ext y; ring
  change HasDerivWithinAt I_R (-Real.Gamma (α + 1) * Real.cos (Real.pi * α / 2)) (Ici 0) 0
  rw [show (-Real.Gamma (α + 1) * Real.cos (Real.pi * α / 2)) =
    (-Real.Gamma (α + 1) * Real.cos (Real.pi * α / 2)) - 0 by ring, hIR_eq]
  exact hd_sum.sub hd_L

private lemma example3_integrand_Ioo_neg_integrable {α ε : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hε0 : 0 < ε) (hε1 : ε < 1) :
    MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ (t + ε) ^ (1 - α) * (t ^ (α / 2) * (1 - t) ^ (α / 2))) (Ioo (-ε) 0) ∧
      |∫ t in Ioo (-ε) 0, (t + ε) ^ (1 - α) * (t ^ (α / 2) * (1 - t) ^ (α / 2))| ≤
        (2 : ℝ) ^ (α / 2) / (2 - α) * ε ^ (2 - α / 2) := by
  let w : ℝ → ℝ := fun y ↦ y ^ (α / 2) * (1 - y) ^ (α / 2)
  have hw_cont : Continuous w := continuous_symmBetaProfile (by linarith)
  have hker_int : MeasureTheory.IntegrableOn (fun t : ℝ ↦ (t + ε) ^ (1 - α)) (Ioo (-ε) 0) := by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (1 - α)) MeasureTheory.volume 0 ε :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h1 : IntervalIntegrable (fun t : ℝ ↦ (t + ε) ^ (1 - α)) MeasureTheory.volume (-ε) 0 := by
      simpa using (h0.comp_add_right ε)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp h1
  have hker_val : ∫ t in Ioo (-ε) 0, (t + ε) ^ (1 - α) = ε ^ (2 - α) / (2 - α) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : -ε ≤ 0),
      intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ u ^ (1 - α)) ε,
      neg_add_cancel, zero_add, integral_rpow (Or.inl (by linarith)),
      show (1 - α) + 1 = 2 - α by ring, Real.zero_rpow (by linarith), sub_zero]
  have hw_bd : ∀ t ∈ Ioo (-ε) 0, |w t| ≤ (2 : ℝ) ^ (α / 2) * ε ^ (α / 2) := by
    intro t ht
    have ht_neg : t < 0 := ht.2
    have hnt_pos : 0 < -t := neg_pos.mpr ht_neg
    have hnt_le : -t ≤ ε := by linarith [ht.1]
    have h1t_nn : 0 ≤ 1 - t := by linarith [ht_neg]
    have h1t_le : 1 - t ≤ 2 := by linarith [ht.1, hε1]
    have hpow_neg : |t ^ (α / 2)| ≤ ε ^ (α / 2) := by
      rw [Real.rpow_def_of_neg ht_neg, abs_mul,
        abs_of_pos (Real.exp_pos _), show Real.log t = Real.log (-t) by
          rw [← Real.log_abs, ← Real.log_abs, abs_of_neg ht_neg, abs_of_pos hnt_pos],
        ← Real.rpow_def_of_pos hnt_pos]
      calc (-t) ^ (α / 2) * |Real.cos (α / 2 * Real.pi)|
          ≤ (-t) ^ (α / 2) * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
            (Real.rpow_nonneg hnt_pos.le _)
        _ ≤ ε ^ (α / 2) := by
            rw [mul_one]
            exact Real.rpow_le_rpow hnt_pos.le hnt_le (by positivity)
    have h1t_pow : (1 - t) ^ (α / 2) ≤ (2 : ℝ) ^ (α / 2) :=
      Real.rpow_le_rpow h1t_nn h1t_le (by positivity)
    dsimp [w]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg h1t_nn _)]
    calc |t ^ (α / 2)| * (1 - t) ^ (α / 2)
        ≤ ε ^ (α / 2) * (2 : ℝ) ^ (α / 2) :=
          mul_le_mul hpow_neg h1t_pow (Real.rpow_nonneg h1t_nn _) (Real.rpow_nonneg hε0.le _)
      _ = (2 : ℝ) ^ (α / 2) * ε ^ (α / 2) := by ring
  let M : ℝ := (2 : ℝ) ^ (α / 2) * ε ^ (α / 2)
  have hdom : MeasureTheory.IntegrableOn (fun t : ℝ ↦ M * (t + ε) ^ (1 - α)) (Ioo (-ε) 0) :=
    hker_int.const_mul M
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun t : ℝ ↦ (t + ε) ^ (1 - α) * w t) (MeasureTheory.volume.restrict (Ioo (-ε) 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    exact ((continuousOn_id.add continuousOn_const).rpow_const
      fun t ht ↦ Or.inl (by linarith [ht.1] : t + ε ≠ 0)).mul hw_cont.continuousOn
  have hint : MeasureTheory.IntegrableOn (fun t : ℝ ↦ (t + ε) ^ (1 - α) * w t) (Ioo (-ε) 0) := by
    refine hdom.mono' hmeas ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht
    have hte_pos : 0 < t + ε := by linarith [ht.1]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hte_pos _)]
    calc (t + ε) ^ (1 - α) * |w t|
        ≤ (t + ε) ^ (1 - α) * M := mul_le_mul_of_nonneg_left (hw_bd t ht)
          (Real.rpow_nonneg hte_pos.le _)
      _ = M * (t + ε) ^ (1 - α) := by ring
  refine ⟨hint, ?_⟩
  have hnorm : |∫ t in Ioo (-ε) 0, (t + ε) ^ (1 - α) * w t| ≤
      ∫ t in Ioo (-ε) 0, M * (t + ε) ^ (1 - α) := by
    rw [← Real.norm_eq_abs]
    refine MeasureTheory.norm_integral_le_of_norm_le hdom ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht
    have hte_pos : 0 < t + ε := by linarith [ht.1]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hte_pos _)]
    calc (t + ε) ^ (1 - α) * |w t|
        ≤ (t + ε) ^ (1 - α) * M := mul_le_mul_of_nonneg_left (hw_bd t ht)
          (Real.rpow_nonneg hte_pos.le _)
      _ = M * (t + ε) ^ (1 - α) := by ring
  rw [MeasureTheory.integral_const_mul, hker_val] at hnorm
  have hpow : ε ^ (α / 2) * ε ^ (2 - α) = ε ^ (2 - α / 2) := by
    rw [← Real.rpow_add hε0]; congr 1; ring
  calc |∫ t in Ioo (-ε) 0, (t + ε) ^ (1 - α) * w t|
      ≤ M * (ε ^ (2 - α) / (2 - α)) := hnorm
    _ = (2 : ℝ) ^ (α / 2) / (2 - α) * (ε ^ (α / 2) * ε ^ (2 - α)) := by dsimp [M]; ring
    _ = (2 : ℝ) ^ (α / 2) / (2 - α) * ε ^ (2 - α / 2) := by rw [hpow]

private lemma hasDerivWithinAt_example3_right_Iic_zero {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    HasDerivWithinAt
      (MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 1
        (fun y : ℝ ↦ y ^ (α / 2) * (1 - y) ^ (α / 2)))
      (-Real.Gamma (α + 1) * Real.cos (Real.pi * α / 2)) (Iic 0) 0 := by
  let w : ℝ → ℝ := fun y ↦ y ^ (α / 2) * (1 - y) ^ (α / 2)
  let I_R := MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 1 w
  let d : ℝ := -Real.Gamma (α + 1) * Real.cos (Real.pi * α / 2)
  rw [← hasDerivWithinAt_Iio_iff_Iic, hasDerivWithinAt_iff_tendsto_slope]
  have hIio : Iio (0 : ℝ) \ {0} = Iio 0 := sdiff_singleton_eq_self (lt_irrefl 0)
  rw [hIio]
  have hneg : Tendsto (fun s : ℝ ↦ -s) (𝓝[<] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact neg_pos.mpr hs
  suffices hpos : Tendsto (fun ε : ℝ ↦ slope I_R 0 (-ε)) (𝓝[>] (0 : ℝ)) (𝓝 d) by
    exact (hpos.comp hneg).congr fun s ↦ by simp; rfl
  have hG2α : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hw_cont : Continuous w := continuous_symmBetaProfile (by linarith)
  have hJ2_0_int : MeasureTheory.IntegrableOn (fun t : ℝ ↦ t ^ (1 - α) * w t) (Ioo 0 1) := by
    have hc : ContinuousOn (fun t : ℝ ↦ t ^ (1 - α / 2) * (1 - t) ^ (α / 2)) (Icc 0 1) :=
      (ContinuousOn.rpow_const continuousOn_id
        fun _ _ ↦ Or.inr (by linarith : 0 ≤ 1 - α / 2)).mul
        (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
          fun _ _ ↦ Or.inr (by positivity))
    refine (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
    intro t ht
    dsimp [w]
    rw [← mul_assoc, ← Real.rpow_add ht.1, show (1 - α) + α / 2 = 1 - α / 2 by ring]
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Ioo (0 : ℝ) 1)
  let F : ℝ → ℝ → ℝ := fun ε t ↦ ((t ^ (1 - α) - (t + ε) ^ (1 - α)) / ε) * w t
  let f : ℝ → ℝ := fun t ↦ (α - 1) * t ^ (-α / 2) * (1 - t) ^ (α / 2)
  let bound : ℝ → ℝ := fun t ↦ (α - 1) * t ^ (-α / 2)
  have hF_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), MeasureTheory.AEStronglyMeasurable (F ε) μ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    have h1 : ContinuousOn (fun t : ℝ ↦ t ^ (1 - α)) (Ioo 0 1) :=
      continuousOn_id.rpow_const fun t ht ↦ Or.inl ht.1.ne'
    have h2 : ContinuousOn (fun t : ℝ ↦ (t + ε) ^ (1 - α)) (Ioo 0 1) :=
      (continuousOn_id.add continuousOn_const).rpow_const
        fun t ht ↦ Or.inl (by linarith [ht.1, hε.1] : t + ε ≠ 0)
    exact (((h1.sub h2).div_const ε).mul hw_cont.continuousOn)
  have h_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ t ∂μ, ‖F ε t‖ ≤ bound t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht
    have hg_cont : ContinuousOn (fun u : ℝ ↦ u ^ (1 - α)) (Icc t (t + ε)) :=
      continuousOn_id.rpow_const fun u hu ↦ Or.inl (by linarith [ht.1, hu.1] : u ≠ 0)
    have hg_deriv : ∀ u ∈ Ioo t (t + ε),
        HasDerivAt (fun s : ℝ ↦ s ^ (1 - α)) ((1 - α) * u ^ (-α)) u := by
      intro u hu
      have hd := (hasDerivAt_id' u).rpow_const (p := 1 - α)
        (Or.inl (by linarith [ht.1, hu.1] : u ≠ 0))
      rw [show (1 - α) - 1 = -α by ring] at hd
      simpa using hd
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ (1 - α))
      (fun u : ℝ ↦ (1 - α) * u ^ (-α)) (by linarith [hε.1] : t < t + ε) hg_cont hg_deriv
    have hF_eq : ((t ^ (1 - α) - (t + ε) ^ (1 - α)) / ε) = (α - 1) * ξ ^ (-α) := by
      have h1 : (1 - α) * ξ ^ (-α) = ((t + ε) ^ (1 - α) - t ^ (1 - α)) / ε := by
        simpa [add_sub_cancel_left] using hslope
      linarith [show ((t ^ (1 - α) - (t + ε) ^ (1 - α)) / ε) =
        -(((t + ε) ^ (1 - α) - t ^ (1 - α)) / ε) by ring]
    have hξ_pos : 0 < ξ := by linarith [ht.1, hξ.1]
    have hξ_le : ξ ^ (-α) ≤ t ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos ht.1 hξ.1.le (by linarith)
    have hw_nn : 0 ≤ w t := mul_nonneg (Real.rpow_nonneg ht.1.le _)
      (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)
    have hw_le : w t ≤ t ^ (α / 2) := by
      have h1t_le : (1 - t) ^ (α / 2) ≤ 1 := by
        simpa using Real.rpow_le_rpow (sub_pos.mpr ht.2).le (by linarith [ht.1] : 1 - t ≤ 1)
          (by positivity)
      dsimp [w]
      exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _) h1t_le
    have hpow_eq : t ^ (-α) * t ^ (α / 2) = t ^ (-α / 2) := by
      rw [← Real.rpow_add ht.1]; congr 1; ring
    have hF_nn : 0 ≤ F ε t := by
      dsimp [F]; rw [hF_eq]
      exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hξ_pos.le _)) hw_nn
    rw [Real.norm_eq_abs, abs_of_nonneg hF_nn]
    dsimp [F, bound]
    rw [hF_eq]
    calc (α - 1) * ξ ^ (-α) * w t
        ≤ (α - 1) * t ^ (-α) * t ^ (α / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hξ_le (by linarith)) hw_le hw_nn
            (mul_nonneg (by linarith) (Real.rpow_nonneg ht.1.le _))
      _ = (α - 1) * t ^ (-α / 2) := by rw [mul_assoc, hpow_eq]
  have bound_int : MeasureTheory.Integrable bound μ := by
    have h0 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-α / 2)) MeasureTheory.volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -α / 2)
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h0).const_mul (α - 1)
  have h_lim : ∀ᵐ t ∂μ, Tendsto (fun ε : ℝ ↦ F ε t) (𝓝[>] 0) (𝓝 (f t)) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht
    have hd : HasDerivAt (fun ε : ℝ ↦ (t + ε) ^ (1 - α)) ((1 - α) * t ^ (-α)) 0 := by
      have harg : HasDerivAt (fun ε : ℝ ↦ t + ε) 1 0 := (hasDerivAt_id' 0).const_add t
      have hr := harg.rpow_const (p := 1 - α) (by rw [add_zero]; exact Or.inl ht.1.ne')
      rw [add_zero, show (1 - α) - 1 = -α by ring] at hr
      simpa using hr
    have hslope : Tendsto (fun ε : ℝ ↦ ε⁻¹ • ((t + ε) ^ (1 - α) - t ^ (1 - α)))
        (𝓝[≠] 0) (𝓝 ((1 - α) * t ^ (-α))) := by
      simpa using hd.tendsto_slope_zero
    have hslope' : Tendsto (fun ε : ℝ ↦ ((t ^ (1 - α) - (t + ε) ^ (1 - α)) / ε) * w t)
        (𝓝[>] 0) (𝓝 ((α - 1) * t ^ (-α) * w t)) := by
      have hneg_slope : Tendsto (fun ε : ℝ ↦
          -(ε⁻¹ • ((t + ε) ^ (1 - α) - t ^ (1 - α))) * w t) (𝓝[≠] 0)
          (𝓝 (-((1 - α) * t ^ (-α)) * w t)) :=
        (hslope.neg).mul_const (w t)
      have hcongr : (fun ε : ℝ ↦ -(ε⁻¹ • ((t + ε) ^ (1 - α) - t ^ (1 - α))) * w t) =
          fun ε : ℝ ↦ ((t ^ (1 - α) - (t + ε) ^ (1 - α)) / ε) * w t := by
        ext ε; rw [smul_eq_mul, inv_mul_eq_div]; ring
      rw [hcongr, show -((1 - α) * t ^ (-α)) * w t = (α - 1) * t ^ (-α) * w t by ring] at hneg_slope
      exact hneg_slope.mono_left (nhdsWithin_mono _ fun _ hy ↦ ne_of_gt hy)
    have hf_eq : (α - 1) * t ^ (-α) * w t = f t := by
      dsimp [w, f]
      rw [mul_assoc ((α - 1)), ← mul_assoc (t ^ (-α)), ← Real.rpow_add ht.1,
        show -α + α / 2 = -α / 2 by ring]
      ring
    rwa [hf_eq] at hslope'
  have hdct : Tendsto (fun ε : ℝ ↦ ∫ t, F ε t ∂μ) (𝓝[>] 0) (𝓝 (∫ t, f t ∂μ)) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      bound hF_meas h_bound bound_int h_lim
  have hf_val : ∫ t, f t ∂μ =
      (α - 1) * Real.Gamma (1 - α / 2) * Real.Gamma (1 + α / 2) := by
    have hcongr : ∫ t in Ioo (0 : ℝ) 1, f t =
        (α - 1) * ∫ t in Ioo (0 : ℝ) 1, t ^ ((1 - α / 2) - 1) * (1 - t) ^ ((1 + α / 2) - 1) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      dsimp [f]
      rw [show (1 - α / 2) - 1 = -α / 2 by ring, show (1 + α / 2) - 1 = α / 2 by ring]; ring
    have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow
      (a := 1 - α / 2) (b := 1 + α / 2) (by linarith) (by linarith)
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ProbabilityTheory.beta, show (1 - α / 2) + (1 + α / 2) = 2 by ring, Real.Gamma_two,
      div_one] at hbeta
    change ∫ t in Ioo (0 : ℝ) 1, f t = _
    rw [hcongr, hbeta]; ring
  have hJ1_lim : Tendsto (fun ε : ℝ ↦
      (∫ t in Ioo (-ε) 0, (t + ε) ^ (1 - α) * w t) / (-ε)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hlim : Tendsto (fun ε : ℝ ↦ (2 : ℝ) ^ (α / 2) / (2 - α) * ε ^ (1 - α / 2))
        (𝓝[>] 0) (𝓝 ((2 : ℝ) ^ (α / 2) / (2 - α) * (0 : ℝ) ^ (1 - α / 2))) := by
      refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
      exact continuousAt_const.mul
        (Real.continuousAt_rpow_const 0 (1 - α / 2) (Or.inr (by linarith : 0 ≤ 1 - α / 2)))
    rw [Real.zero_rpow (by linarith), mul_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hbd := (example3_integrand_Ioo_neg_integrable hα1 hα2 hε.1 hε.2).2
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hε.1, div_le_iff₀ hε.1]
    have hpow : ε ^ (2 - α / 2) = ε ^ (1 - α / 2) * ε := by
      rw [show (2 : ℝ) - α / 2 = (1 - α / 2) + 1 by ring, Real.rpow_add hε.1, Real.rpow_one]
    calc |∫ t in Ioo (-ε) 0, (t + ε) ^ (1 - α) * w t|
        ≤ (2 : ℝ) ^ (α / 2) / (2 - α) * ε ^ (2 - α / 2) := hbd
      _ = (2 : ℝ) ^ (α / 2) / (2 - α) * ε ^ (1 - α / 2) * ε := by rw [hpow]; ring
  have hslope_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), slope I_R 0 (-ε) =
      (Real.Gamma (2 - α))⁻¹ *
        ((∫ t in Ioo (-ε) 0, (t + ε) ^ (1 - α) * w t) / (-ε) + ∫ t, F ε t ∂μ) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hint1 := (example3_integrand_Ioo_neg_integrable hα1 hα2 hε.1 hε.2).1
    have hint2 : MeasureTheory.IntegrableOn (fun t : ℝ ↦ (t + ε) ^ (1 - α) * w t) (Ioo 0 1) := by
      have h1 : ContinuousOn (fun t : ℝ ↦ (t + ε) ^ (1 - α)) (Icc 0 1) :=
        (continuousOn_id.add continuousOn_const).rpow_const
          fun t ht ↦ Or.inl (by linarith [ht.1, hε.1] : t + ε ≠ 0)
      exact (h1.mul hw_cont.continuousOn).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hii1 : IntervalIntegrable (fun t : ℝ ↦ (t + ε) ^ (1 - α) * w t)
        MeasureTheory.volume (-ε) 0 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [hε.1])).mpr hint1
    have hii2 : IntervalIntegrable (fun t : ℝ ↦ (t + ε) ^ (1 - α) * w t)
        MeasureTheory.volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hint2
    have hsplit : ∫ t in Ioo (-ε) 1, (t + ε) ^ (1 - α) * w t =
        (∫ t in Ioo (-ε) 0, (t + ε) ^ (1 - α) * w t) +
          ∫ t in Ioo 0 1, (t + ε) ^ (1 - α) * w t := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [hε.1] : -ε ≤ 1),
        ← intervalIntegral.integral_add_adjacent_intervals hii1 hii2,
        intervalIntegral.integral_of_le (by linarith [hε.1] : -ε ≤ 0),
        intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hIR_neg : I_R (-ε) = (Real.Gamma (2 - α))⁻¹ *
        ((∫ t in Ioo (-ε) 0, (t + ε) ^ (1 - α) * w t) +
          ∫ t in Ioo 0 1, (t + ε) ^ (1 - α) * w t) := by
      dsimp [I_R]
      rw [MeasureTheory.riemannLiouvilleIntegralRight_def, ← hsplit,
        ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      rw [smul_eq_mul, show t - (-ε) = t + ε by ring, show (2 - α) - 1 = 1 - α by ring]; ring
    have hIR_zero : I_R 0 = (Real.Gamma (2 - α))⁻¹ *
        ∫ t in Ioo 0 1, t ^ (1 - α) * w t := by
      dsimp [I_R]
      rw [MeasureTheory.riemannLiouvilleIntegralRight_def, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      rw [smul_eq_mul, sub_zero, show (2 - α) - 1 = 1 - α by ring]; ring
    have hsub : (∫ t in Ioo 0 1, (t + ε) ^ (1 - α) * w t) -
          (∫ t in Ioo 0 1, t ^ (1 - α) * w t) =
        ∫ t in Ioo 0 1, ((t + ε) ^ (1 - α) - t ^ (1 - α)) * w t := by
      rw [← MeasureTheory.integral_sub hint2 hJ2_0_int]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      ring
    have hF_int : ∫ t, F ε t ∂μ =
        -((∫ t in Ioo 0 1, ((t + ε) ^ (1 - α) - t ^ (1 - α)) * w t) / ε) := by
      change ∫ t in Ioo (0 : ℝ) 1, F ε t = _
      rw [← MeasureTheory.integral_div, ← MeasureTheory.integral_neg]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      dsimp [F]; ring
    rw [slope_def_field, sub_zero, hIR_neg, hIR_zero, ← mul_sub, mul_div_assoc, add_sub_assoc,
      hsub, add_div, hF_int]
    ring
  have hlim_all : Tendsto (fun ε : ℝ ↦ (Real.Gamma (2 - α))⁻¹ *
      ((∫ t in Ioo (-ε) 0, (t + ε) ^ (1 - α) * w t) / (-ε) + ∫ t, F ε t ∂μ))
      (𝓝[>] 0) (𝓝 ((Real.Gamma (2 - α))⁻¹ * (0 + ∫ t, f t ∂μ))) :=
    (hJ1_lim.add hdct).const_mul _
  rw [zero_add, hf_val, inv_mul_eq_div, symmBeta_gamma_deriv_eq hα1 hα2] at hlim_all
  exact hlim_all.congr' (hslope_eq.mono fun ε h ↦ h.symm)

private lemma hasDerivAt_example3_right_zero {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    HasDerivAt
      (MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 1
        (fun y : ℝ ↦ y ^ (α / 2) * (1 - y) ^ (α / 2)))
      (-Real.Gamma (α + 1) * Real.cos (Real.pi * α / 2)) 0 := by
  have h_union := (hasDerivWithinAt_example3_right_Iic_zero hα1 hα2).union
    (hasDerivWithinAt_example3_right_Ici_zero hα1 hα2)
  rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h_union

private lemma hasDerivAt_example3_left_one {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    HasDerivAt
      (MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
        (fun y : ℝ ↦ y ^ (α / 2) * (1 - y) ^ (α / 2)))
      (Real.Gamma (α + 1) * Real.cos (Real.pi * α / 2)) 1 := by
  have heq : MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
        (fun y : ℝ ↦ y ^ (α / 2) * (1 - y) ^ (α / 2)) =
      fun x : ℝ ↦ MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 1
        (fun y : ℝ ↦ y ^ (α / 2) * (1 - y) ^ (α / 2)) (1 - x) := by
    ext x; rw [example3_symm_fracIntegral_eq]; dsimp only; rw [sub_sub_cancel]
  rw [heq]
  exact ((hasDerivAt_example3_right_zero hα1 hα2).comp_of_eq 1
    ((hasDerivAt_id' (1 : ℝ)).const_sub 1) (by norm_num)).congr_deriv (by ring)

private lemma hasDerivAt_example3_right_one {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    HasDerivAt
      (MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 1
        (fun y : ℝ ↦ y ^ (α / 2) * (1 - y) ^ (α / 2))) 0 1 := by
  rw [example3_symm_fracIntegral_eq]
  have hcomp := (hasDerivAt_example3_left_zero hα1 hα2).comp_of_eq (1 : ℝ)
    ((hasDerivAt_id' (1 : ℝ)).const_sub 1) (by norm_num)
  rwa [zero_mul] at hcomp

private lemma example3_a (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2) :
    (ContinuousSFDE1D.example3 α hα1 hα2).a = 0 := rfl

private lemma example3_b (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2) :
    (ContinuousSFDE1D.example3 α hα1 hα2).b = 1 := rfl

private lemma example3_α (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2) :
    (ContinuousSFDE1D.example3 α hα1 hα2).α = α := rfl

private lemma example3_γ (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2) :
    (ContinuousSFDE1D.example3 α hα1 hα2).γ = 1 / 2 := rfl

private lemma example3_K_L (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2) :
    (ContinuousSFDE1D.example3 α hα1 hα2).K_L = fun x t ↦ t * (1 + x * (1 - x)) := rfl

private lemma example3_K_R (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2) :
    (ContinuousSFDE1D.example3 α hα1 hα2).K_R = fun x t ↦ t * (1 + x * (1 - x)) := rfl

private lemma example3_u0 (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2) :
    (ContinuousSFDE1D.example3 α hα1 hα2).u0 =
      fun x ↦ 4 * x ^ (α / 2) * (1 - x) ^ (α / 2) := rfl

private lemma example3_phi (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2) :
    (ContinuousSFDE1D.example3 α hα1 hα2).phi =
      fun t ↦ -2 * t * Real.exp t * Real.Gamma (α + 1) * Real.cos (Real.pi * α / 2) := rfl

private lemma example3_varphi (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2) :
    (ContinuousSFDE1D.example3 α hα1 hα2).varphi =
      fun t ↦ 2 * t * Real.exp t * Real.Gamma (α + 1) * Real.cos (Real.pi * α / 2) := rfl

private lemma example3_f (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2) :
    (ContinuousSFDE1D.example3 α hα1 hα2).f = fun x t ↦
      4 * Real.exp t * x ^ (α / 2) * (1 - x) ^ (α / 2) -
        4 * t * Real.exp t * Real.Gamma (α + 1) * Real.cos (Real.pi * α / 2) *
          (1 / 2 + 3 * x * (1 - x)) := rfl

private lemma example3_fracIntegral_fun_eq (α t : ℝ) (hα1 : 1 < α) (hα2 : α < 2) :
    (fun s ↦ leftFracIntegral (ContinuousSFDE1D.example3 α hα1 hα2)
        (fun y r ↦ 4 * Real.exp r * y ^ (α / 2) * (1 - y) ^ (α / 2)) s t) =
      (4 * Real.exp t) • MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
        (fun y : ℝ ↦ y ^ (α / 2) * (1 - y) ^ (α / 2)) ∧
    (fun s ↦ rightFracIntegral (ContinuousSFDE1D.example3 α hα1 hα2)
        (fun y r ↦ 4 * Real.exp r * y ^ (α / 2) * (1 - y) ^ (α / 2)) s t) =
      (4 * Real.exp t) • MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 1
        (fun y : ℝ ↦ y ^ (α / 2) * (1 - y) ^ (α / 2)) := by
  refine ⟨?_, ?_⟩
  · ext s; rw [leftFracIntegral_def, example3_a, example3_α]
    have hcongr : MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
          (fun y : ℝ ↦ 4 * Real.exp t * y ^ (α / 2) * (1 - y) ^ (α / 2)) s =
        MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
          ((4 * Real.exp t) • fun y : ℝ ↦ y ^ (α / 2) * (1 - y) ^ (α / 2)) s :=
      MeasureTheory.riemannLiouvilleIntegral_congr fun y _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_const_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
  · ext s; rw [rightFracIntegral_def, example3_b, example3_α]
    have hcongr : MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 1
          (fun y : ℝ ↦ 4 * Real.exp t * y ^ (α / 2) * (1 - y) ^ (α / 2)) s =
        MeasureTheory.riemannLiouvilleIntegralRight (2 - α) 1
          ((4 * Real.exp t) • fun y : ℝ ↦ y ^ (α / 2) * (1 - y) ^ (α / 2)) s :=
      MeasureTheory.riemannLiouvilleIntegralRight_congr fun y _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hcongr, MeasureTheory.riemannLiouvilleIntegralRight_smul]
    simp only [Pi.smul_apply, smul_eq_mul]

/-- Verification that $u(x, t) = 4 e^t x^{\alpha / 2} (1 - x)^{\alpha / 2}$ is a classical
solution of `ContinuousSFDE1D.example3` on $[0, 1] \times [0, 1]$, including two-sided classical
fractional flux derivatives at $x = 0$ and $x = 1$. -/
theorem example3_isContinuousSFDE1DSolution {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    IsContinuousSFDE1DSolution (ContinuousSFDE1D.example3 α hα1 hα2)
      (fun x t ↦ 4 * Real.exp t * x ^ (α / 2) * (1 - x) ^ (α / 2)) := by
  rw [isContinuousSFDE1DSolution_iff_isFluxSystemSolution]
  set P := ContinuousSFDE1D.example3 α hα1 hα2
  set u : ℝ → ℝ → ℝ := fun x t ↦ 4 * Real.exp t * x ^ (α / 2) * (1 - x) ^ (α / 2)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx t _
    dsimp [P] at hx
    rw [example3_a, example3_b] at hx
    have hdt : deriv (fun s ↦ u x s) t = u x t := by
      have hd := (Real.hasDerivAt_exp t).const_mul (4 * x ^ (α / 2) * (1 - x) ^ (α / 2))
      have hcongr : (fun s ↦ u x s) =
          fun s ↦ (4 * x ^ (α / 2) * (1 - x) ^ (α / 2)) * Real.exp s := by
        ext s; dsimp [u]; ring
      rw [hcongr, hd.deriv]
      dsimp [u]; ring
    have hev : (fun s ↦ auxiliaryFlux P u s t) =ᶠ[𝓝 x]
        fun s ↦ 4 * t * Real.exp t * Real.Gamma (α + 1) * Real.cos (Real.pi * α / 2) *
          (1 + s * (1 - s)) * (s - 1 / 2) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with s hs
      exact example3_auxiliaryFlux_eq hα1 hα2 hs
    have hpoly : HasDerivAt (fun s : ℝ ↦ (1 + s * (1 - s)) * (s - 1 / 2))
        (1 / 2 + 3 * x * (1 - x)) x := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s * (1 - s)) (1 - 2 * x) x := by
        have hid := hasDerivAt_id' x
        have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) x := hid.const_sub 1
        exact ((hid.mul hsub).const_add 1).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s : ℝ ↦ s - 1 / 2) 1 x := (hasDerivAt_id' x).sub_const (1 / 2)
      exact (h1.mul h2).congr_deriv (by ring)
    have hd_flux : HasDerivAt
        (fun s ↦ 4 * t * Real.exp t * Real.Gamma (α + 1) * Real.cos (Real.pi * α / 2) *
          (1 + s * (1 - s)) * (s - 1 / 2))
        (4 * t * Real.exp t * Real.Gamma (α + 1) * Real.cos (Real.pi * α / 2) *
          (1 / 2 + 3 * x * (1 - x))) x := by
      have hcongr : (fun s ↦ 4 * t * Real.exp t * Real.Gamma (α + 1) *
            Real.cos (Real.pi * α / 2) * (1 + s * (1 - s)) * (s - 1 / 2)) =
          fun s : ℝ ↦ (4 * t * Real.exp t * Real.Gamma (α + 1) *
            Real.cos (Real.pi * α / 2)) * ((1 + s * (1 - s)) * (s - 1 / 2)) := by
        ext s; ring
      rw [hcongr]
      exact hpoly.const_mul _
    rw [hdt, (hd_flux.congr_of_eventuallyEq hev).deriv]
    dsimp [P, u]
    rw [example3_f]
  · intro t _
    obtain ⟨hL_eq, hR_eq⟩ := example3_fracIntegral_fun_eq α t hα1 hα2
    refine ⟨?_, ?_⟩
    · rw [auxiliaryFlux_def, hL_eq, hR_eq, deriv_const_smul_field, deriv_const_smul_field]
      dsimp [P]
      rw [example3_a, example3_γ, example3_K_L, example3_K_R, example3_phi,
        (hasDerivAt_example3_left_zero hα1 hα2).deriv,
        (hasDerivAt_example3_right_zero hα1 hα2).deriv]
      dsimp only
      ring
    · rw [auxiliaryFlux_def, hL_eq, hR_eq, deriv_const_smul_field, deriv_const_smul_field]
      dsimp [P]
      rw [example3_b, example3_γ, example3_K_L, example3_K_R, example3_varphi,
        (hasDerivAt_example3_left_one hα1 hα2).deriv,
        (hasDerivAt_example3_right_one hα1 hα2).deriv]
      dsimp only
      ring
  · intro x _
    dsimp [P, u]
    rw [example3_u0]
    simp

end Papers.arxiv_2312_10577
