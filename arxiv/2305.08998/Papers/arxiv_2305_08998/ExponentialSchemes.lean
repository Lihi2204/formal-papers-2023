module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elvis do A. Soares, Amaro G. Barreto,
   Frederico W. Tavares, "Exponential Integrators for Phase-Field Equations using
   Pseudo-spectral Methods: A Python Implementation", arXiv:2305.08998,
   https://arxiv.org/abs/2305.08998. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.ForcedLinear
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.Mul

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# IMEX, Integrating Factor, and Exponential Time Differencing Schemes

Formalization of Section 2.3 of Soares, Barreto, and Tavares (`arXiv:2305.08998`,
`main.tex`, lines 176–220), covering the Implicit–Explicit (IMEX)
Euler method, the Integrating Factor (IF) method, the Exponential Time Differencing (ETD / ETD1)
method, the entire $\varphi_1$ function and its removable singularity at zero, asymptotic agreement
with IMEX for $|h| \cdot \|L\| \le 1 / 2$, equilibrium and constant-forcing preservation,
local and global error bounds, and the two Section 2.3 source discrepancies.

## Main declarations

- `etdPhi1`, `etdPhi1Real`, `etdPhi1_ofReal`, `etdPhi1_of_ne_zero`, `etdPhi1Real_of_ne_zero`,
  `etdPhi1_eq_integral`, `differentiable_etdPhi1`, `continuous_etdPhi1`,
  `tendsto_exp_sub_one_div_zero`, `etdPhi1Real_pos`, `etdPhi1Real_le_one_of_nonpos`,
  `norm_etdPhi1_le`, `norm_etdPhi1_sub_one_le`: entire $\varphi_1$ function via
  `NumericalAnalysis.phiSeries 1`, removable singularity at $0$, positivity, and norm estimates.
- `imexStep`, `imexIter`, `imex_difference_eq_iff`, `imex_unconditional_stability`,
  `imex_equilibrium_preserving`, `imex_local_truncation_error`,
  `imexIter_zero_forcing_tendsto_exp`, `erratum2_imex_convergent_beyond_unit_step`,
  `imex_neumann_series_iff`, `imex_neumann_series_tsum`: IMEX Euler scheme, unconditional
  $A$-stability for $\mathrm{Re}(L) \le 0$, $O(h^2)$ local defect, and Erratum 2 analysis.
- `ifStep`, `ifIter`, `if_difference_eq_iff`, `if_stability_of_re_nonpos`,
  `if_exact_of_zero_nonlinear`, `norm_ifStep_sub_imexStep_le`,
  `ifStep_not_equilibrium_preserving`: Integrating Factor scheme, stability, asymptotic proximity to
  IMEX, and failure to preserve nonzero equilibria.
- `etdStep`, `etdIter`, `etdSemilinearIter`, `etdStep_eq_duhamel_const_nonlinear`,
  `etdStep_real_eq_phi1LeftStep`, `etdStep_eq_phi1LeftStep`, `etdStep_eq_expEulerStep`,
  `etdSemilinearIter_eq_expEulerIter`, `etdStep_exact_of_const_nonlinear`,
  `etdStep_equilibrium_preserving`, `etdIter_equilibrium_preserving`,
  `norm_etdStep_sub_imexStep_le`, `erratum3_etd_ne_imex_small_L_large_h`,
  `etd_local_truncation_error`, `norm_etdSemilinearIter_sub_le`, `etd_global_error_bound`:
  ETD1 scheme, canonical bridges to `NumericalAnalysis.phi1LeftStep` and
  `TauCeti.Semigroups.StronglyContinuousSemigroup.expEulerStep`, exactness, Erratum 3, and
  first-order global convergence.

## Source correspondence

- `main.tex` (`\label{sec:time_integration}`, lines 176–220):
  - Lines 179–192: `imexStep`, `imexIter`, `imex_difference_eq_iff`,
    `imex_unconditional_stability`, `imex_equilibrium_preserving`, `imex_local_truncation_error`,
    `erratum2_imex_convergent_beyond_unit_step`, `imex_neumann_series_iff`.
  - Lines 193–208: `ifStep`, `ifIter`, `if_difference_eq_iff`,
    `if_stability_of_re_nonpos`, `if_exact_of_zero_nonlinear`, `norm_ifStep_sub_imexStep_le`,
    `ifStep_not_equilibrium_preserving`.
  - Lines 209–220: `etdPhi1`, `etdPhi1Real`, `etdStep`, `etdIter`,
    `etdStep_eq_duhamel_const_nonlinear`, `etdStep_real_eq_phi1LeftStep`,
    `etdStep_eq_expEulerStep`, `etdStep_exact_of_const_nonlinear`,
    `etdStep_equilibrium_preserving`, `norm_etdStep_sub_imexStep_le`,
    `erratum3_etd_ne_imex_small_L_large_h`, `etd_local_truncation_error`,
    `etd_global_error_bound`.

## Formalization Notes

- Erratum 2 (`main.tex`, line 191): asserts $h |\widetilde{\mathcal{L}}_{\vb*{k}}| < 1.0$ is
  necessary for IMEX convergence; counterexample in `erratum2_imex_convergent_beyond_unit_step`,
  with the Neumann-series radius characterized in `imex_neumann_series_iff`.
- Erratum 3 (`main.tex`, line 217): omits the step size $h$ when stating that ETD reduces to IMEX
  for $|\widetilde{\mathcal{L}}_{\vb*{k}}| \ll 1$; counterexample in
  `erratum3_etd_ne_imex_small_L_large_h` and repaired bound in `norm_etdStep_sub_imexStep_le`.
-/

@[expose] public section

open Filter MeasureTheory NormedSpace
open scoped Topology

namespace Papers.arxiv_2305_08998

/-! ### Entire $\varphi_1$ Function and Removable Singularity -/

section Phi1

/-- Entire $\varphi_1$ function $\varphi_1(z) = \sum_{k=0}^\infty \frac{z^k}{(k+1)!}$ on
$\mathbb{C}$, defined directly via `NumericalAnalysis.phiSeries 1`. -/
noncomputable def etdPhi1 (z : ℂ) : ℂ :=
  NumericalAnalysis.phiSeries 1 z

/-- Definitional unfolding of `etdPhi1`. -/
theorem etdPhi1_def (z : ℂ) : etdPhi1 z = NumericalAnalysis.phiSeries 1 z :=
  rfl

/-- Real-valued entire $\varphi_1$ function $\varphi_1(x) = \sum_{k=0}^\infty \frac{x^k}{(k+1)!}$
on $\mathbb{R}$, defined via `NumericalAnalysis.phiSeries 1`. -/
noncomputable def etdPhi1Real (x : ℝ) : ℝ :=
  NumericalAnalysis.phiSeries 1 x

/-- Definitional unfolding of `etdPhi1Real`. -/
theorem etdPhi1Real_def (x : ℝ) : etdPhi1Real x = NumericalAnalysis.phiSeries 1 x :=
  rfl

@[simp, grind =]
theorem etdPhi1_zero : etdPhi1 0 = 1 := by
  rw [etdPhi1_def, NumericalAnalysis.phiSeries_apply_zero_field]; norm_num

@[simp, grind =]
theorem etdPhi1Real_zero : etdPhi1Real 0 = 1 := by
  rw [etdPhi1Real_def, NumericalAnalysis.phiSeries_apply_zero_field]; norm_num

/-- Quotient formula $\varphi_1(z) = (\exp(z) - 1) / z$ for nonzero $z \in \mathbb{C}$. -/
theorem etdPhi1_of_ne_zero {z : ℂ} (hz : z ≠ 0) : etdPhi1 z = (Complex.exp z - 1) / z := by
  rw [etdPhi1_def, NumericalAnalysis.phiSeries_succ_eq_div 0 hz, NumericalAnalysis.phiSeries_zero,
    ← Complex.exp_eq_exp_ℂ]
  simp

/-- Quotient formula $\varphi_1(x) = (\exp(x) - 1) / x$ for nonzero $x \in \mathbb{R}$. -/
theorem etdPhi1Real_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    etdPhi1Real x = (Real.exp x - 1) / x := by
  rw [etdPhi1Real_def, NumericalAnalysis.phiSeries_succ_eq_div 0 hx,
    NumericalAnalysis.phiSeries_zero, ← Real.exp_eq_exp_ℝ]
  simp

/-- Compatibility of `etdPhi1` and `etdPhi1Real` along the real embedding $\mathbb{R} \to
\mathbb{C}$. -/
@[simp, grind =]
theorem etdPhi1_ofReal (x : ℝ) : etdPhi1 (x : ℂ) = (etdPhi1Real x : ℂ) := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [etdPhi1_of_ne_zero (Complex.ofReal_ne_zero.mpr hx), etdPhi1Real_of_ne_zero hx]
    push_cast
    rfl

/-- Integral representation $\varphi_1(z) = \int_0^1 \exp((1 - \theta) z)\,d\theta$ for every
$z \in \mathbb{C}$. -/
theorem etdPhi1_eq_integral (z : ℂ) :
    etdPhi1 z = ∫ θ in (0 : ℝ)..1, Complex.exp (((1 - θ : ℝ) : ℂ) * z) := by
  rw [etdPhi1_def, NumericalAnalysis.phiSeries_succ_eq_integral 0 z]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, Complex.exp_eq_exp_ℂ,
    Complex.real_smul]

/-- Complex differentiability of `etdPhi1` on all of $\mathbb{C}$ via the removable-singularity
theorem for `dslope Complex.exp 0`. -/
theorem differentiable_etdPhi1 : Differentiable ℂ etdPhi1 := by
  have heq : etdPhi1 = dslope Complex.exp 0 := by
    ext z
    by_cases hz : z = 0
    · subst hz; simp [dslope_same]
    · rw [etdPhi1_of_ne_zero hz, dslope_of_ne _ hz, slope_def_field]
      simp
  rw [heq, ← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr
    Complex.differentiable_exp.differentiableOn

/-- Continuity of `etdPhi1` on all of $\mathbb{C}$. -/
theorem continuous_etdPhi1 : Continuous etdPhi1 :=
  differentiable_etdPhi1.continuous

/-- Removable-singularity limit $\lim_{z \to 0} \frac{e^z - 1}{z} = 1$ on $\mathbb{C}$. -/
theorem tendsto_exp_sub_one_div_zero :
    Tendsto (fun z : ℂ ↦ (Complex.exp z - 1) / z) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
  have ht : Tendsto etdPhi1 (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    rw [← etdPhi1_zero]
    exact continuous_etdPhi1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact etdPhi1_of_ne_zero hz

/-- Strict positivity $\varphi_1(x) > 0$ for every $x \in \mathbb{R}$. -/
theorem etdPhi1Real_pos (x : ℝ) : 0 < etdPhi1Real x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [etdPhi1Real_of_ne_zero hx.ne]
    exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr hx)) hx
  · simp
  · rw [etdPhi1Real_of_ne_zero hx.ne']
    exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)) hx

/-- Upper bound $\varphi_1(x) \le 1$ on the nonpositive real half-line $x \le 0$. -/
theorem etdPhi1Real_le_one_of_nonpos {x : ℝ} (hx : x ≤ 0) : etdPhi1Real x ≤ 1 := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · simp
  · rw [etdPhi1Real_of_ne_zero hlt.ne, div_le_one_of_neg hlt]
    linarith [Real.add_one_le_exp x]

/-- Stiff norm bound $\|\varphi_1(z)\| \le \exp(\max(\mathrm{Re}(z), 0))$ for every
$z \in \mathbb{C}$. -/
theorem norm_etdPhi1_le (z : ℂ) : ‖etdPhi1 z‖ ≤ Real.exp (max z.re 0) := by
  rw [etdPhi1_eq_integral]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := Real.exp (max z.re 0)) fun θ hθ ↦ ?_).trans_eq (by norm_num)
  rw [Set.uIoc_of_le zero_le_one] at hθ
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Real.exp_le_exp]
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hθ.2)).trans
    (mul_le_of_le_one_left (le_max_right _ _) (by linarith [hθ.1]))

/-- First-order Taylor estimate $\|\varphi_1(z) - 1\| \le \frac{\|z\|}{2} e^{\|z\|}$ for every
$z \in \mathbb{C}$. -/
theorem norm_etdPhi1_sub_one_le (z : ℂ) : ‖etdPhi1 z - 1‖ ≤ (‖z‖ / 2) * Real.exp ‖z‖ := by
  have hs := NumericalAnalysis.summable_phiSeries_term 1 z
  have hsum : etdPhi1 z - 1 =
      ∑' k : ℕ, (((k + 2).factorial : ℚ)⁻¹) • z ^ (k + 1) := by
    rw [etdPhi1_def, NumericalAnalysis.phiSeries_def, hs.tsum_eq_zero_add]
    simp
  have hbound : Summable fun k : ℕ ↦ (‖z‖ / 2) * (‖z‖ ^ k / (k.factorial : ℝ)) :=
    (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) ‖z‖).summable.mul_left (‖z‖ / 2)
  have hnorm_sum : Summable fun k : ℕ ↦ ‖(((k + 2).factorial : ℚ)⁻¹) • z ^ (k + 1)‖ :=
    ((NumericalAnalysis.norm_summable_phiSeries_term 1 z).comp_injective Nat.succ_injective).congr
      fun k ↦ by simp [Nat.add_assoc]
  have hle_term : ∀ k : ℕ, ‖(((k + 2).factorial : ℚ)⁻¹) • z ^ (k + 1)‖ ≤
      (‖z‖ / 2) * (‖z‖ ^ k / (k.factorial : ℝ)) := fun k ↦ by
    rw [norm_smul, norm_inv, ← Rat.norm_cast_real, Rat.cast_natCast, Real.norm_natCast, norm_pow,
      pow_succ', div_mul_div_comm, div_eq_mul_inv, mul_comm (‖z‖ * ‖z‖ ^ k)]
    refine mul_le_mul_of_nonneg_right
      (inv_anti₀ (by positivity : (0 : ℝ) < 2 * (k.factorial : ℝ)) ?_)
      (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
    have h2 : 2 ≤ (k + 2) * (k + 1) := by nlinarith
    exact_mod_cast (show 2 * k.factorial ≤ (k + 2).factorial from by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      exact (Nat.mul_le_mul_right k.factorial h2).trans_eq (Nat.mul_assoc _ _ _))
  have htsum_eq : ∑' k : ℕ, (‖z‖ / 2) * (‖z‖ ^ k / (k.factorial : ℝ)) =
      (‖z‖ / 2) * Real.exp ‖z‖ := by
    rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hsum, ← htsum_eq]
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hle_term hbound)

end Phi1

/-! ### Implicit–Explicit Euler Method (IMEX) and Erratum 2 -/

section IMEX

/-- One step of the Implicit–Explicit (IMEX) Euler integrator for $u'(t) = L u(t) + N(t, u(t))$:
$\Phi^{\mathrm{IMEX}}_{L, N, h}(u) = \frac{u + h N}{1 - h L}$. -/
noncomputable def imexStep (L N : ℂ) (h : ℝ) (u : ℂ) : ℂ :=
  (u + (h : ℂ) * N) / (1 - (h : ℂ) * L)

/-- Definitional unfolding of `imexStep`. -/
theorem imexStep_def (L N : ℂ) (h : ℝ) (u : ℂ) :
    imexStep L N h u = (u + (h : ℂ) * N) / (1 - (h : ℂ) * L) :=
  rfl

@[simp, grind =]
theorem imexStep_zero_step (L N u : ℂ) : imexStep L N 0 u = u := by
  simp [imexStep_def]

/-- Discrete trajectory generated by `imexStep` for a sequence of nonlinear evaluations `N`. -/
noncomputable def imexIter (L : ℂ) (N : ℕ → ℂ) (h : ℝ) (u₀ : ℂ) : ℕ → ℂ :=
  Nat.rec u₀ fun n prev ↦ imexStep L (N n) h prev

/-- Definitional unfolding of `imexIter`. -/
theorem imexIter_def (L : ℂ) (N : ℕ → ℂ) (h : ℝ) (u₀ : ℂ) :
    imexIter L N h u₀ = Nat.rec u₀ fun n prev ↦ imexStep L (N n) h prev :=
  rfl

@[simp, grind =]
theorem imexIter_zero (L : ℂ) (N : ℕ → ℂ) (h : ℝ) (u₀ : ℂ) : imexIter L N h u₀ 0 = u₀ :=
  rfl

@[simp, grind =]
theorem imexIter_succ (L : ℂ) (N : ℕ → ℂ) (h : ℝ) (u₀ : ℂ) (n : ℕ) :
    imexIter L N h u₀ (n + 1) = imexStep L (N n) h (imexIter L N h u₀ n) :=
  rfl

/-- Exact algebraic equivalence between the semi-implicit finite-difference equation
$(u_1 - u_0) / h = L u_1 + N$ and the closed-form update $u_1 = \mathrm{imexStep}(L, N, h, u_0)$
when $h \ne 0$ and $1 - h L \ne 0$. -/
theorem imex_difference_eq_iff {L N u₀ u₁ : ℂ} {h : ℝ} (hh : h ≠ 0)
    (hden : 1 - (h : ℂ) * L ≠ 0) :
    (u₁ - u₀) / (h : ℂ) = L * u₁ + N ↔ u₁ = imexStep L N h u₀ := by
  have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  rw [imexStep_def, div_eq_iff hc, eq_div_iff hden]
  constructor <;> intro hEq <;> linear_combination hEq

/-- Unconditional $A$-stability of the IMEX linear amplification factor: for $h > 0$ and
$\mathrm{Re}(L) \le 0$, $1 - h L \ne 0$ and $\|(1 - h L)^{-1}\| \le 1$. -/
theorem imex_unconditional_stability {L : ℂ} {h : ℝ} (hh : 0 < h) (hL : L.re ≤ 0) :
    1 - (h : ℂ) * L ≠ 0 ∧ ‖(1 - (h : ℂ) * L)⁻¹‖ ≤ 1 := by
  have hre : 1 ≤ (1 - (h : ℂ) * L).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith
  have hnorm : 1 ≤ ‖1 - (h : ℂ) * L‖ := hre.trans (Complex.re_le_norm _)
  refine ⟨fun hz ↦ by rw [hz, norm_zero] at hnorm; linarith, ?_⟩
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ hnorm

/-- Equilibrium preservation for IMEX: if $L u + N = 0$ and $1 - h L \ne 0$, then
`imexStep L N h u = u`. -/
theorem imex_equilibrium_preserving {L N u : ℂ} {h : ℝ} (heq : L * u + N = 0)
    (hden : 1 - (h : ℂ) * L ≠ 0) : imexStep L N h u = u := by
  rw [imexStep_def, div_eq_iff hden]
  linear_combination (h : ℂ) * heq

private theorem norm_taylor_one_le_of_contDiffOn_two {u : ℝ → ℂ} {a b M₂ : ℝ} (hab : a ≤ b)
    (hu : ContDiffOn ℝ 2 u (Set.Icc a b))
    (hM₂ : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin 2 u (Set.Icc a b) t‖ ≤ M₂)
    {d₀ : ℂ} (hd₀ : HasDerivAt u d₀ a) :
    ‖u b - (u a + ((b - a : ℝ) : ℂ) * d₀)‖ ≤ (M₂ / 2) * (b - a) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · set s := Set.Icc a b
    set u' := derivWithin u s
    have hu' : ContDiffOn ℝ 1 u' s := hu.derivWithin (uniqueDiffOn_Icc hlt) (by norm_num)
    have hslope : ∀ t ∈ s, ‖u' t - d₀‖ ≤ M₂ * (t - a) := fun t ht ↦ by
      have ha_mem : a ∈ s := ⟨le_rfl, hlt.le⟩
      have hd_eq : u' a = d₀ := hd₀.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlt a ha_mem)
      rw [← hd_eq]
      have hbd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := u') (s := s)
        (fun x hx ↦ ((hu'.differentiableOn one_ne_zero) x hx).hasDerivWithinAt)
        (fun x hx ↦ by
          have heq : derivWithin u' s x = iteratedDerivWithin 2 u s x := by
            rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
          rw [heq]; exact hM₂ x hx)
        (convex_Icc a b) ha_mem ht
      simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] using hbd
    set Q : ℝ → ℂ := fun t ↦ u t - (u a + ((t - a : ℝ) : ℂ) * d₀)
    have hQ_cont : ContinuousOn Q s :=
      hu.continuousOn.sub (continuousOn_const.add
        (((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn).mul
          continuousOn_const))
    have hQ_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt Q (u' t - d₀) t := fun t ht ↦ by
      have h1 : HasDerivAt u (u' t) t :=
        ((hu.differentiableOn (by norm_num) t (Set.Ioo_subset_Icc_self ht)).hasDerivWithinAt
          ).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have h2 : HasDerivAt (fun x : ℝ ↦ u a + ((x - a : ℝ) : ℂ) * d₀) d₀ t := by
        have hlin : HasDerivAt (fun x : ℝ ↦ ((x - a : ℝ) : ℂ)) (1 : ℂ) t := by
          simpa using ((hasDerivAt_id t).sub_const a).ofReal_comp
        simpa using (hlin.mul_const d₀).const_add (u a)
      exact h1.sub h2
    have hint : IntervalIntegrable (fun t : ℝ ↦ u' t - d₀) volume a b :=
      (hu'.continuousOn.sub continuousOn_const).intervalIntegrable_of_Icc hab
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hQ_cont
      (fun t ht ↦ (hQ_deriv t ht).hasDerivWithinAt) hint
    rw [show Q a = 0 by simp [Q], sub_zero] at hftc
    change ‖Q b‖ ≤ (M₂ / 2) * (b - a) ^ 2
    rw [← hftc]
    have hgi : IntervalIntegrable (fun t : ℝ ↦ M₂ * (t - a)) volume a b :=
      (Continuous.intervalIntegrable (by fun_prop) a b)
    refine (intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall fun t ht ↦ hslope t ⟨ht.1.le, ht.2⟩) hgi).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (fun x ↦ x),
      sub_self, integral_id]
    ring

/-- Second-order local truncation error of `imexStep` for any $C^2$ trajectory $u$ satisfying
$u'(t_0) = L u(t_0) + N_0$ at $t_0$ ($h \ge 0$, $1 - h L \ne 0$). -/
theorem imex_local_truncation_error {L N₀ : ℂ} {u : ℝ → ℂ} {t₀ h M₂ : ℝ} (hh : 0 ≤ h)
    (hden : 1 - (h : ℂ) * L ≠ 0) (hu : ContDiffOn ℝ 2 u (Set.Icc t₀ (t₀ + h)))
    (hM₂ : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      ‖iteratedDerivWithin 2 u (Set.Icc t₀ (t₀ + h)) t‖ ≤ M₂)
    (hderiv : HasDerivAt u (L * u t₀ + N₀) t₀) :
    ‖imexStep L N₀ h (u t₀) - u (t₀ + h)‖ ≤
      (‖(1 - (h : ℂ) * L)⁻¹‖ * ‖L * (L * u t₀ + N₀)‖ + M₂ / 2) * h ^ 2 := by
  set R : ℂ := u (t₀ + h) - (u t₀ + (h : ℂ) * (L * u t₀ + N₀))
  have hR : ‖R‖ ≤ (M₂ / 2) * h ^ 2 := by
    simpa [R, add_sub_cancel_left] using
      norm_taylor_one_le_of_contDiffOn_two (by linarith) hu hM₂ hderiv
  have hid : imexStep L N₀ h (u t₀) - u (t₀ + h) =
      (1 - (h : ℂ) * L)⁻¹ * ((h : ℂ) ^ 2 * L * (L * u t₀ + N₀)) - R := by
    have hcancel : (1 - (h : ℂ) * L) *
        ((1 - (h : ℂ) * L)⁻¹ * ((h : ℂ) ^ 2 * L * (L * u t₀ + N₀))) =
        (h : ℂ) ^ 2 * L * (L * u t₀ + N₀) := by
      rw [← mul_assoc, mul_inv_cancel₀ hden, one_mul]
    apply mul_left_cancel₀ hden
    rw [mul_sub, mul_sub, imexStep_def, mul_div_cancel₀ _ hden, hcancel]
    dsimp [R]
    ring
  rw [hid]
  refine (norm_sub_le _ _).trans ?_
  have hfirst : ‖(1 - (h : ℂ) * L)⁻¹ * ((h : ℂ) ^ 2 * L * (L * u t₀ + N₀))‖ ≤
      ‖(1 - (h : ℂ) * L)⁻¹‖ * ‖L * (L * u t₀ + N₀)‖ * h ^ 2 := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hh, mul_assoc (h ^ 2), ← norm_mul L (L * u t₀ + N₀)]
    exact le_of_eq (by ring)
  linarith

/-- Closed-form power formula for homogeneous IMEX iterates ($N = 0$). -/
theorem imexIter_zero_forcing (L u₀ : ℂ) (h : ℝ) (n : ℕ) :
    imexIter L (fun _ ↦ 0) h u₀ n = (1 - (h : ℂ) * L)⁻¹ ^ n * u₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [imexIter_succ, ih, imexStep_def, mul_zero, add_zero, div_eq_mul_inv, pow_succ]
    ring

/-- Convergence of the Euler exponential approximation $(1 - \frac{L}{n+1})^{-(n+1)} u_0 \to
\exp(L) u_0$ along the step-size sequence $h_n = (n + 1)^{-1}$. -/
theorem imexIter_zero_forcing_tendsto_exp (L u₀ : ℂ) :
    Tendsto (fun n : ℕ ↦ imexIter L (fun _ ↦ 0) (1 / ((n : ℝ) + 1)) u₀ (n + 1))
      atTop (nhds (Complex.exp L * u₀)) := by
  have hbase : Tendsto (fun m : ℕ ↦ (1 + (-L) / (m : ℂ)) ^ m) atTop (nhds (Complex.exp (-L))) :=
    Complex.tendsto_one_add_div_pow_exp (-L)
  have hshift : Tendsto (fun n : ℕ ↦ (1 + (-L) / ((n + 1 : ℕ) : ℂ)) ^ (n + 1))
      atTop (nhds (Complex.exp (-L))) :=
    hbase.comp (tendsto_add_atTop_nat 1)
  have hinv : Tendsto (fun n : ℕ ↦ ((1 + (-L) / ((n + 1 : ℕ) : ℂ)) ^ (n + 1))⁻¹ * u₀)
      atTop (nhds ((Complex.exp (-L))⁻¹ * u₀)) :=
    (hshift.inv₀ (Complex.exp_ne_zero (-L))).mul_const u₀
  rw [← Complex.exp_neg, neg_neg] at hinv
  refine hinv.congr fun n ↦ ?_
  rw [imexIter_zero_forcing, inv_pow]
  congr 2
  push_cast
  ring

/-- Counterexample refuting the claim (`main.tex`, line 191) that $h |\widetilde{\mathcal{L}}| <
1$ is necessary for IMEX convergence: for $L = -2$ and $h = 1$, $h \|L\| = 2 \ge 1$, yet
$1 - h L = 3 \ne 0$, $\|u_n\| = 3^{-n} \|u_0\| \to 0$, and refining $h_n = (n + 1)^{-1}$
recovers $\exp(L) u_0$. -/
theorem erratum2_imex_convergent_beyond_unit_step (u₀ : ℂ) :
    let L : ℂ := -2
    let h : ℝ := 1
    h * ‖L‖ = 2 ∧ 1 ≤ h * ‖L‖ ∧ 1 - (h : ℂ) * L = 3 ∧ 1 - (h : ℂ) * L ≠ 0 ∧
      (∀ n : ℕ, ‖imexIter L (fun _ ↦ 0) h u₀ n‖ = (1 / 3 : ℝ) ^ n * ‖u₀‖) ∧
      Tendsto (fun n : ℕ ↦ imexIter L (fun _ ↦ 0) h u₀ n) atTop (nhds 0) ∧
      Tendsto (fun n : ℕ ↦ imexIter L (fun _ ↦ 0) (1 / ((n : ℝ) + 1)) u₀ (n + 1))
        atTop (nhds (Complex.exp L * u₀)) := by
  intro L h
  have hL : ‖L‖ = 2 := by dsimp [L]; norm_num
  have hden : 1 - (h : ℂ) * L = 3 := by dsimp [L, h]; norm_num
  have hnorm : ∀ n : ℕ, ‖imexIter L (fun _ ↦ 0) h u₀ n‖ = (1 / 3 : ℝ) ^ n * ‖u₀‖ := fun n ↦ by
    rw [imexIter_zero_forcing, hden, norm_mul, norm_pow, norm_inv]
    norm_num
  have ht0 : Tendsto (fun n : ℕ ↦ imexIter L (fun _ ↦ 0) h u₀ n) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [hnorm]
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num)
        (by norm_num)).mul_const ‖u₀‖
  refine ⟨by rw [hL]; norm_num, by rw [hL]; norm_num, hden, by rw [hden]; norm_num, hnorm, ht0,
    imexIter_zero_forcing_tendsto_exp L u₀⟩

/-- Characterization of the condition $|h| \|L\| < 1$: it is the exact radius of convergence of
the geometric Neumann series $\sum_{m=0}^\infty (h L)^m$. -/
theorem imex_neumann_series_iff (L : ℂ) (h : ℝ) :
    Summable (fun m : ℕ ↦ ((h : ℂ) * L) ^ m) ↔ |h| * ‖L‖ < 1 := by
  rw [summable_geometric_iff_norm_lt_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Exact sum of the IMEX Neumann series $\sum_{m=0}^\infty (h L)^m = (1 - h L)^{-1}$ when
$|h| \|L\| < 1$. -/
theorem imex_neumann_series_tsum {L : ℂ} {h : ℝ} (hhL : |h| * ‖L‖ < 1) :
    ∑' m : ℕ, ((h : ℂ) * L) ^ m = (1 - (h : ℂ) * L)⁻¹ := by
  refine tsum_geometric_of_norm_lt_one ?_
  rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs]

end IMEX

/-! ### Integrating Factor Method (IF) -/

section IF

/-- One step of the Integrating Factor (IF) scheme for $u'(t) = L u(t) + N(t, u(t))$:
$\Phi^{\mathrm{IF}}_{L, N, h}(u) = (u + h N) \exp(h L)$. -/
noncomputable def ifStep (L N : ℂ) (h : ℝ) (u : ℂ) : ℂ :=
  (u + (h : ℂ) * N) * Complex.exp ((h : ℂ) * L)

/-- Definitional unfolding of `ifStep`. -/
theorem ifStep_def (L N : ℂ) (h : ℝ) (u : ℂ) :
    ifStep L N h u = (u + (h : ℂ) * N) * Complex.exp ((h : ℂ) * L) :=
  rfl

@[simp, grind =]
theorem ifStep_zero_step (L N u : ℂ) : ifStep L N 0 u = u := by
  simp [ifStep_def]

@[simp, grind =]
theorem ifStep_zero_nonlinear (L : ℂ) (h : ℝ) (u : ℂ) :
    ifStep L 0 h u = u * Complex.exp ((h : ℂ) * L) := by
  simp [ifStep_def]

/-- Discrete trajectory generated by `ifStep` for a sequence of nonlinear evaluations `N`. -/
noncomputable def ifIter (L : ℂ) (N : ℕ → ℂ) (h : ℝ) (u₀ : ℂ) : ℕ → ℂ :=
  Nat.rec u₀ fun n prev ↦ ifStep L (N n) h prev

/-- Definitional unfolding of `ifIter`. -/
theorem ifIter_def (L : ℂ) (N : ℕ → ℂ) (h : ℝ) (u₀ : ℂ) :
    ifIter L N h u₀ = Nat.rec u₀ fun n prev ↦ ifStep L (N n) h prev :=
  rfl

@[simp, grind =]
theorem ifIter_zero (L : ℂ) (N : ℕ → ℂ) (h : ℝ) (u₀ : ℂ) : ifIter L N h u₀ 0 = u₀ :=
  rfl

@[simp, grind =]
theorem ifIter_succ (L : ℂ) (N : ℕ → ℂ) (h : ℝ) (u₀ : ℂ) (n : ℕ) :
    ifIter L N h u₀ (n + 1) = ifStep L (N n) h (ifIter L N h u₀ n) :=
  rfl

/-- Exact algebraic equivalence between the forward-Euler discretization of the integrating-factor
formulation and `ifStep` for every $h \ne 0$. -/
theorem if_difference_eq_iff {L N u₀ u₁ : ℂ} {t h : ℝ} (hh : h ≠ 0) :
    (u₁ * Complex.exp (-((t + h : ℝ) : ℂ) * L) - u₀ * Complex.exp (-(t : ℂ) * L)) / (h : ℂ) =
        N * Complex.exp (-(t : ℂ) * L) ↔ u₁ = ifStep L N h u₀ := by
  have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hexpt : Complex.exp (-(t : ℂ) * L) ≠ 0 := Complex.exp_ne_zero _
  have hexph : Complex.exp ((h : ℂ) * L) ≠ 0 := Complex.exp_ne_zero _
  have hsplit : Complex.exp (-((t + h : ℝ) : ℂ) * L) =
      Complex.exp (-(t : ℂ) * L) * Complex.exp (-((h : ℂ) * L)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [ifStep_def, div_eq_iff hc, hsplit]
  constructor
  · intro hEq
    have h1 : u₁ * Complex.exp (-((h : ℂ) * L)) * Complex.exp (-(t : ℂ) * L) =
        (u₀ + (h : ℂ) * N) * Complex.exp (-(t : ℂ) * L) := by
      linear_combination hEq
    have h2 : u₁ * Complex.exp (-((h : ℂ) * L)) = u₀ + (h : ℂ) * N :=
      mul_right_cancel₀ hexpt h1
    have h3 := congrArg (· * Complex.exp ((h : ℂ) * L)) h2
    simpa [mul_assoc, ← Complex.exp_add] using h3
  · intro hEq
    subst hEq
    calc (u₀ + (h : ℂ) * N) * Complex.exp ((h : ℂ) * L) *
          (Complex.exp (-(t : ℂ) * L) * Complex.exp (-((h : ℂ) * L))) -
          u₀ * Complex.exp (-(t : ℂ) * L)
        = (u₀ + (h : ℂ) * N) * Complex.exp (-(t : ℂ) * L) *
            (Complex.exp ((h : ℂ) * L) * Complex.exp (-((h : ℂ) * L))) -
            u₀ * Complex.exp (-(t : ℂ) * L) := by ring
      _ = (u₀ + (h : ℂ) * N) * Complex.exp (-(t : ℂ) * L) - u₀ * Complex.exp (-(t : ℂ) * L) := by
          rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      _ = (N * Complex.exp (-(t : ℂ) * L)) * (h : ℂ) := by ring

/-- Stability bound $\|\exp(h L)\| \le 1$ for dissipative linear operators $\mathrm{Re}(L) \le
0$ and $h \ge 0$. -/
theorem if_stability_of_re_nonpos {L : ℂ} {h : ℝ} (hh : 0 ≤ h) (hL : L.re ≤ 0) :
    ‖Complex.exp ((h : ℂ) * L)‖ ≤ 1 := by
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Real.exp_le_one_iff]
  exact mul_nonpos_of_nonneg_of_nonpos hh hL

/-- Exactness of `ifIter` for homogeneous linear problems ($N = 0$). -/
theorem if_exact_of_zero_nonlinear (L u₀ : ℂ) (h : ℝ) (n : ℕ) :
    ifIter L (fun _ ↦ 0) h u₀ n = u₀ * Complex.exp ((((n : ℕ) : ℝ) * h : ℝ) * L) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ifIter_succ, ih, ifStep_zero_nonlinear, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring

private lemma real_exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
    exact Real.exp_one_lt_three.trans (by norm_num)
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma norm_inv_one_sub_le_two {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    1 - z ≠ 0 ∧ ‖(1 - z)⁻¹‖ ≤ 2 := by
  have hlow : 1 / 2 ≤ ‖1 - z‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one] at htri
    linarith
  refine ⟨fun h0 ↦ by simp [h0] at hlow; norm_num at hlow, ?_⟩
  rw [norm_inv]
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hlow
  linarith

private lemma norm_exp_sub_inv_one_sub_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.exp z - (1 - z)⁻¹‖ ≤ 2 * ‖z‖ ^ 2 := by
  obtain ⟨hden, hinv⟩ := norm_inv_one_sub_le_two hz
  have hfac : Complex.exp z - (1 - z)⁻¹ = (1 - z)⁻¹ * ((1 - z) * Complex.exp z - 1) := by
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hden, one_mul, mul_one]
  have hid : (1 - z) * Complex.exp z - 1 =
      -(∑' k : ℕ, (((k + 1 : ℕ) : ℂ) / ((k + 2).factorial : ℂ)) * z ^ (k + 2)) := by
    have hsum_div : Summable fun k : ℕ ↦ z ^ k / (k.factorial : ℂ) :=
      (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) z).summable
    have hsum_exp : Summable fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) * z ^ k :=
      hsum_div.congr fun k ↦ by rw [div_eq_mul_inv, mul_comm]
    have h1 : Complex.exp z - 1 = ∑' k : ℕ, (((k + 1).factorial : ℂ)⁻¹) * z ^ (k + 1) := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
      dsimp only
      rw [hsum_div.tsum_eq_zero_add]
      simp [div_eq_mul_inv, mul_comm]
    have h2 : z * Complex.exp z = ∑' k : ℕ, ((k.factorial : ℂ)⁻¹) * z ^ (k + 1) := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
      dsimp only
      rw [show (∑' k : ℕ, z ^ k / (k.factorial : ℂ)) = ∑' k : ℕ, ((k.factorial : ℂ)⁻¹) * z ^ k from
        tsum_congr fun k ↦ by rw [div_eq_mul_inv, mul_comm]]
      rw [← hsum_exp.tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      rw [pow_succ']
      ring
    have hs1 : Summable fun k : ℕ ↦ (((k + 1).factorial : ℂ)⁻¹) * z ^ (k + 1) :=
      hsum_exp.comp_injective Nat.succ_injective
    have hs2 : Summable fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) * z ^ (k + 1) :=
      (hsum_exp.mul_right z).congr fun k ↦ by rw [mul_assoc, ← pow_succ]
    set g : ℕ → ℂ := fun k ↦ (((k + 1).factorial : ℂ)⁻¹ - (k.factorial : ℂ)⁻¹) * z ^ (k + 1)
    have hg : Summable g := (hs1.sub hs2).congr fun k ↦ by dsimp [g]; ring
    have hdiff : (1 - z) * Complex.exp z - 1 = ∑' k : ℕ, g k := by
      rw [show (1 - z) * Complex.exp z - 1 = (Complex.exp z - 1) - z * Complex.exp z by ring,
        h1, h2, ← hs1.tsum_sub hs2]
      refine tsum_congr fun k ↦ by dsimp [g]; ring
    rw [hdiff, hg.tsum_eq_zero_add]
    simp only [g, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one,
      sub_self, zero_mul, zero_add, ← tsum_neg]
    refine tsum_congr fun k ↦ ?_
    have hkf : ((k + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hk2 : ((k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    rw [Nat.factorial_succ (k + 1), Nat.cast_mul]
    field_simp
    push_cast
    ring
  have hnorm_sum : Summable fun k : ℕ ↦
      ‖(((k + 1 : ℕ) : ℂ) / ((k + 2).factorial : ℂ)) * z ^ (k + 2)‖ := by
    have hR : Summable fun k : ℕ ↦ (‖z‖ ^ 2 / 2) * (‖z‖ ^ k / (k.factorial : ℝ)) :=
      (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) ‖z‖).summable.mul_left (‖z‖ ^ 2 / 2)
    refine hR.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast,
      show ‖z‖ ^ (k + 2) = ‖z‖ ^ 2 * ‖z‖ ^ k by ring, Nat.factorial_succ (k + 1),
      Nat.factorial_succ k, Nat.cast_mul, Nat.cast_mul]
    have hkf : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [show ((k + 1 : ℕ) : ℝ) / (((k + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ))) =
        (((k + 2 : ℕ) : ℝ) * (k.factorial : ℝ))⁻¹ by field_simp,
      show (‖z‖ ^ 2 / 2) * (‖z‖ ^ k / (k.factorial : ℝ)) =
        (2 * (k.factorial : ℝ))⁻¹ * (‖z‖ ^ 2 * ‖z‖ ^ k) by ring]
    gcongr
    exact_mod_cast Nat.le_add_left 2 k
  have hbound : ‖(1 - z) * Complex.exp z - 1‖ ≤ (1 / 2 : ℝ) * ‖z‖ ^ 2 * Real.exp ‖z‖ := by
    rw [hid, norm_neg]
    have hsum_R : ∑' k : ℕ, (‖z‖ ^ 2 / 2) * (‖z‖ ^ k / (k.factorial : ℝ)) =
        (1 / 2 : ℝ) * ‖z‖ ^ 2 * Real.exp ‖z‖ := by
      rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      ring
    rw [← hsum_R]
    refine (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum (fun k ↦ ?_)
      ((NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) ‖z‖).summable.mul_left (‖z‖ ^ 2 / 2)))
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast,
      show ‖z‖ ^ (k + 2) = ‖z‖ ^ 2 * ‖z‖ ^ k by ring, Nat.factorial_succ (k + 1),
      Nat.factorial_succ k, Nat.cast_mul, Nat.cast_mul]
    have hkf : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [show ((k + 1 : ℕ) : ℝ) / (((k + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ))) =
        (((k + 2 : ℕ) : ℝ) * (k.factorial : ℝ))⁻¹ by field_simp,
      show (‖z‖ ^ 2 / 2) * (‖z‖ ^ k / (k.factorial : ℝ)) =
        (2 * (k.factorial : ℝ))⁻¹ * (‖z‖ ^ 2 * ‖z‖ ^ k) by ring]
    gcongr
    exact_mod_cast Nat.le_add_left 2 k
  have hexp_le : Real.exp ‖z‖ ≤ 2 := (Real.exp_le_exp.mpr hz).trans real_exp_half_le_two
  rw [hfac, norm_mul]
  calc ‖(1 - z)⁻¹‖ * ‖(1 - z) * Complex.exp z - 1‖
      ≤ 2 * ((1 / 2 : ℝ) * ‖z‖ ^ 2 * Real.exp ‖z‖) :=
        mul_le_mul hinv hbound (norm_nonneg _) (by positivity)
    _ = ‖z‖ ^ 2 * Real.exp ‖z‖ := by ring
    _ ≤ ‖z‖ ^ 2 * 2 := mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
    _ = 2 * ‖z‖ ^ 2 := by ring

/-- First-order asymptotic agreement between `ifStep` and `imexStep`: when $|h| \|L\| \le 1 / 2$,
$\|\Phi^{\mathrm{IF}}_{L, N, h}(u) - \Phi^{\mathrm{IMEX}}_{L, N, h}(u)\| \le
2 (|h| \|L\|)^2 (\|u\| + |h| \|N\|)$. -/
theorem norm_ifStep_sub_imexStep_le (L N u : ℂ) {h : ℝ} (hhL : |h| * ‖L‖ ≤ 1 / 2) :
    ‖ifStep L N h u - imexStep L N h u‖ ≤ 2 * (|h| * ‖L‖) ^ 2 * (‖u‖ + |h| * ‖N‖) := by
  have hz : ‖(h : ℂ) * L‖ ≤ 1 / 2 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hhL
  rw [ifStep_def, imexStep_def, div_eq_mul_inv, ← mul_sub, norm_mul]
  have hleft : ‖u + (h : ℂ) * N‖ ≤ ‖u‖ + |h| * ‖N‖ :=
    (norm_add_le _ _).trans (by simp [Complex.norm_real, Real.norm_eq_abs])
  have hright : ‖Complex.exp ((h : ℂ) * L) - (1 - (h : ℂ) * L)⁻¹‖ ≤ 2 * (|h| * ‖L‖) ^ 2 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using norm_exp_sub_inv_one_sub_le hz
  exact (mul_le_mul hleft hright (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Failure of `ifStep` to preserve nonzero equilibria: whenever $L, u \in \mathbb{R} \setminus
\{0\}$, $h > 0$, and $N = -L u$ (so $L u + N = 0$), $\Phi^{\mathrm{IF}}_{L, N, h}(u) \ne u$. -/
theorem ifStep_not_equilibrium_preserving {L h u : ℝ} (hL : L ≠ 0) (hh : 0 < h) (hu : u ≠ 0) :
    ifStep (L : ℂ) ((-L * u : ℝ) : ℂ) h (u : ℂ) ≠ (u : ℂ) := by
  intro heq
  have hre := congrArg Complex.re heq
  rw [ifStep_def] at hre
  have hcalc : (((u : ℂ) + (h : ℂ) * ((-L * u : ℝ) : ℂ)) *
      Complex.exp ((h : ℂ) * (L : ℂ))).re = (1 - h * L) * Real.exp (h * L) * u := by
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_exp, Complex.ofReal_re]
    ring
  rw [hcalc, Complex.ofReal_re] at hre
  have h1 : (1 - h * L) * Real.exp (h * L) = 1 :=
    mul_right_cancel₀ hu (by simpa [one_mul] using hre)
  have h2 : -(h * L) + 1 = Real.exp (-(h * L)) := by
    have hexp := congrArg (· * Real.exp (-(h * L))) h1
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, one_mul] at hexp
    linarith
  have hne : -(h * L) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hh.ne' hL)
  linarith [Real.add_one_lt_exp hne]

end IF

/-! ### Exponential Time Differencing Method (ETD / ETD1), Bridges, and Erratum 3 -/

section ETD

/-- One step of the first-order Exponential Time Differencing (ETD / ETD1) scheme for
$u'(t) = L u(t) + N(t, u(t))$:
$\Phi^{\mathrm{ETD}}_{L, N, h}(u) = u \exp(h L) + h N \varphi_1(h L)$. -/
noncomputable def etdStep (L N : ℂ) (h : ℝ) (u : ℂ) : ℂ :=
  u * Complex.exp ((h : ℂ) * L) + (h : ℂ) * N * etdPhi1 ((h : ℂ) * L)

/-- Definitional unfolding of `etdStep`. -/
theorem etdStep_def (L N : ℂ) (h : ℝ) (u : ℂ) :
    etdStep L N h u = u * Complex.exp ((h : ℂ) * L) + (h : ℂ) * N * etdPhi1 ((h : ℂ) * L) :=
  rfl

@[simp, grind =]
theorem etdStep_zero_step (L N u : ℂ) : etdStep L N 0 u = u := by
  simp [etdStep_def]

@[simp, grind =]
theorem etdStep_zero_nonlinear (L : ℂ) (h : ℝ) (u : ℂ) :
    etdStep L 0 h u = u * Complex.exp ((h : ℂ) * L) := by
  simp [etdStep_def]

/-- Discrete trajectory generated by `etdStep` for a sequence of nonlinear evaluations `N`. -/
noncomputable def etdIter (L : ℂ) (N : ℕ → ℂ) (h : ℝ) (u₀ : ℂ) : ℕ → ℂ :=
  Nat.rec u₀ fun n prev ↦ etdStep L (N n) h prev

/-- Definitional unfolding of `etdIter`. -/
theorem etdIter_def (L : ℂ) (N : ℕ → ℂ) (h : ℝ) (u₀ : ℂ) :
    etdIter L N h u₀ = Nat.rec u₀ fun n prev ↦ etdStep L (N n) h prev :=
  rfl

@[simp, grind =]
theorem etdIter_zero (L : ℂ) (N : ℕ → ℂ) (h : ℝ) (u₀ : ℂ) : etdIter L N h u₀ 0 = u₀ :=
  rfl

@[simp, grind =]
theorem etdIter_succ (L : ℂ) (N : ℕ → ℂ) (h : ℝ) (u₀ : ℂ) (n : ℕ) :
    etdIter L N h u₀ (n + 1) = etdStep L (N n) h (etdIter L N h u₀ n) :=
  rfl

/-- Discrete trajectory of `etdStep` applied to a state-dependent semilinear forcing
$N : \mathbb{R} \to \mathbb{C} \to \mathbb{C}$ on the uniform mesh $t_n = n h$. -/
noncomputable def etdSemilinearIter (L : ℂ) (N : ℝ → ℂ → ℂ) (h : ℝ) (u₀ : ℂ) : ℕ → ℂ :=
  Nat.rec u₀ fun n prev ↦ etdStep L (N ((n : ℝ) * h) prev) h prev

/-- Definitional unfolding of `etdSemilinearIter`. -/
theorem etdSemilinearIter_def (L : ℂ) (N : ℝ → ℂ → ℂ) (h : ℝ) (u₀ : ℂ) :
    etdSemilinearIter L N h u₀ =
      Nat.rec u₀ fun n prev ↦ etdStep L (N ((n : ℝ) * h) prev) h prev :=
  rfl

@[simp, grind =]
theorem etdSemilinearIter_zero (L : ℂ) (N : ℝ → ℂ → ℂ) (h : ℝ) (u₀ : ℂ) :
    etdSemilinearIter L N h u₀ 0 = u₀ :=
  rfl

@[simp, grind =]
theorem etdSemilinearIter_succ (L : ℂ) (N : ℝ → ℂ → ℂ) (h : ℝ) (u₀ : ℂ) (n : ℕ) :
    etdSemilinearIter L N h u₀ (n + 1) =
      etdStep L (N ((n : ℝ) * h) (etdSemilinearIter L N h u₀ n)) h
        (etdSemilinearIter L N h u₀ n) :=
  rfl

/-- Exact Duhamel integral identity for constant nonlinear forcing:
$\left(u + \int_0^h N e^{-\tau L}\,d\tau\right) e^{h L} = \Phi^{\mathrm{ETD}}_{L, N, h}(u)$
for every $L, N, u \in \mathbb{C}$ and $h \in \mathbb{R}$. -/
theorem etdStep_eq_duhamel_const_nonlinear (L N : ℂ) (h : ℝ) (u : ℂ) :
    (u + ∫ τ in (0 : ℝ)..h, N * Complex.exp (-(τ : ℂ) * L)) * Complex.exp ((h : ℂ) * L) =
      etdStep L N h u := by
  rw [etdStep_def, add_mul]
  congr 1
  rw [← intervalIntegral.integral_mul_const]
  have hcongr : ∫ τ in (0 : ℝ)..h, N * Complex.exp (-(τ : ℂ) * L) * Complex.exp ((h : ℂ) * L) =
      N * ∫ τ in (0 : ℝ)..h, Complex.exp (((h - τ : ℝ) : ℂ) * L) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hcongr]
  by_cases hh : h = 0
  · subst hh; simp
  · have hcomp := intervalIntegral.integral_comp_mul_left
      (fun τ : ℝ ↦ Complex.exp (((h - τ : ℝ) : ℂ) * L)) (a := (0 : ℝ)) (b := 1) hh
    simp only [mul_zero, mul_one] at hcomp
    have hsubst : ∫ τ in (0 : ℝ)..h, Complex.exp (((h - τ : ℝ) : ℂ) * L) =
        (h : ℂ) * etdPhi1 ((h : ℂ) * L) := by
      have h1 := congrArg (h • ·) hcomp
      rw [smul_inv_smul₀ hh] at h1
      rw [← h1, etdPhi1_eq_integral, Complex.real_smul]
      congr 1
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      congr 1
      push_cast
      ring
    rw [hsubst]
    ring

private lemma pow_clm_mul_apply {R : Type*} [NormedCommRing R] [NormedAlgebra ℝ R]
    (a v : R) (k : ℕ) : ((ContinuousLinearMap.mul ℝ R a) ^ k) v = a ^ k * v := by
  induction k with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
      pow_succ', ContinuousLinearMap.mul_apply', mul_assoc]

private lemma exp_clm_mul_apply {R : Type*} [NormedCommRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] (a v : R) :
    NormedSpace.exp (ContinuousLinearMap.mul ℝ R a) v = NormedSpace.exp a * v := by
  have hsum : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • ((ContinuousLinearMap.mul ℝ R a) ^ k))
      (NormedSpace.exp (ContinuousLinearMap.mul ℝ R a)) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) (ContinuousLinearMap.mul ℝ R a)).hasSum
  have hmap := (hsum.mapL (ContinuousLinearMap.apply ℝ R v)).congr_fun fun k ↦ by
    rw [ContinuousLinearMap.apply_apply, smul_apply, pow_clm_mul_apply]
  have hrhs : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (a ^ k * v))
      (NormedSpace.exp a * v) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact ((NormedSpace.expSeries_summable' (𝕂 := ℝ) a).hasSum.mul_right v).congr_fun fun k ↦
      (smul_mul_assoc _ _ _).symm
  exact hmap.unique hrhs

private lemma phiSeries_clm_mul_apply {R : Type*} [NormedCommRing R] [NormedAlgebra ℝ R]
    [NormedAlgebra ℚ R] [CompleteSpace R] (j : ℕ) (a v : R) :
    NumericalAnalysis.phiSeries j (ContinuousLinearMap.mul ℝ R a) v =
      NumericalAnalysis.phiSeries j a * v := by
  have hpow_le : ∀ k : ℕ, ‖(ContinuousLinearMap.mul ℝ R a) ^ k‖ ≤ ‖a‖ ^ k := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, pow_zero]
      exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ by simp
    | succ k ih =>
      rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (ContinuousLinearMap.opNorm_mul_apply_le ℝ R a) ih
          (norm_nonneg _) (norm_nonneg _))
  have hsum_R : Summable fun k : ℕ ↦
      (((k + j).factorial : ℝ)⁻¹) • ((ContinuousLinearMap.mul ℝ R a) ^ k) := by
    refine Summable.of_norm_bounded
      ((NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) ‖a‖).summable) fun k ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_mul_inv,
      mul_comm (‖a‖ ^ k)]
    gcongr
    · exact Nat.le_add_right k j
    · exact hpow_le k
  have hsum : Summable fun k : ℕ ↦
      (((k + j).factorial : ℚ)⁻¹) • ((ContinuousLinearMap.mul ℝ R a) ^ k) :=
    hsum_R.congr fun k ↦ by
      rw [← algebraMap_smul ℝ (((k + j).factorial : ℚ)⁻¹)]
      simp
  rw [NumericalAnalysis.phiSeries_def]
  change (ContinuousLinearMap.apply ℝ R v)
      (∑' k : ℕ, (((k + j).factorial : ℚ)⁻¹) • ((ContinuousLinearMap.mul ℝ R a) ^ k)) =
    NumericalAnalysis.phiSeries j a * v
  rw [(ContinuousLinearMap.apply ℝ R v).map_tsum hsum,
    ← ((NumericalAnalysis.hasSum_phiSeries j a).mul_right v).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [ContinuousLinearMap.apply_apply, smul_apply, pow_clm_mul_apply, Algebra.smul_mul_assoc]

/-- Bridge between real-coefficient `etdStep` and Layer 3 `NumericalAnalysis.phi1LeftStep`
on $\mathbb{R}$. -/
theorem etdStep_real_eq_phi1LeftStep (L : ℝ) (b : ℝ → ℝ) (t₀ h u : ℝ) :
    etdStep (L : ℂ) (b t₀ : ℂ) h (u : ℂ) =
      ((NumericalAnalysis.phi1LeftStep (ContinuousLinearMap.mul ℝ ℝ L) b t₀ h u : ℝ) : ℂ) := by
  rw [NumericalAnalysis.phi1LeftStep_def, show h • ContinuousLinearMap.mul ℝ ℝ L =
      ContinuousLinearMap.mul ℝ ℝ (h * L) by ext; simp,
    exp_clm_mul_apply, phiSeries_clm_mul_apply, ← Real.exp_eq_exp_ℝ, ← etdPhi1Real_def,
    etdStep_def, smul_eq_mul]
  push_cast
  rw [← etdPhi1_ofReal]
  push_cast
  ring

/-- Bridge between complex `etdStep` and Layer 3 `NumericalAnalysis.phi1LeftStep` on $\mathbb{C}$
viewed as a real Banach space. -/
theorem etdStep_eq_phi1LeftStep (L : ℂ) (b : ℝ → ℂ) (t₀ h : ℝ) (u : ℂ) :
    etdStep L (b t₀) h u =
      NumericalAnalysis.phi1LeftStep (ContinuousLinearMap.mul ℝ ℂ L) b t₀ h u := by
  rw [NumericalAnalysis.phi1LeftStep_def, show h • ContinuousLinearMap.mul ℝ ℂ L =
      ContinuousLinearMap.mul ℝ ℂ ((h : ℂ) * L) by ext x; simp [Complex.real_smul, mul_assoc],
    exp_clm_mul_apply, phiSeries_clm_mul_apply, ← Complex.exp_eq_exp_ℂ, ← etdPhi1_def,
    etdStep_def, Complex.real_smul]
  ring

/-- Bridge between `etdStep` ($h \ge 0$) and the Layer 3 $C_0$-semigroup Exponential Euler step
`TauCeti.Semigroups.StronglyContinuousSemigroup.expEulerStep`. -/
theorem etdStep_eq_expEulerStep (L : ℂ) (N : ℝ → ℂ → ℂ) (t : ℝ) {h : ℝ} (hh : 0 ≤ h) (u : ℂ) :
    etdStep L (N t u) h u =
      (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded
        (ContinuousLinearMap.mul ℝ ℂ L)).expEulerStep N t h u := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.expEulerStep_def,
    TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg _ hh,
    NumericalAnalysis.ofBounded_phiOperator_eq_phiSeries _ 1 hh]
  exact etdStep_eq_phi1LeftStep L (fun s ↦ N s u) t h u

/-- Bridge between `etdSemilinearIter` ($h \ge 0$) and `expEulerIter`. -/
theorem etdSemilinearIter_eq_expEulerIter (L : ℂ) (N : ℝ → ℂ → ℂ) {h : ℝ} (hh : 0 ≤ h)
    (u₀ : ℂ) (n : ℕ) :
    etdSemilinearIter L N h u₀ n =
      (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded
        (ContinuousLinearMap.mul ℝ ℂ L)).expEulerIter N h u₀ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [etdSemilinearIter_succ, TauCeti.Semigroups.StronglyContinuousSemigroup.expEulerIter_succ,
      ih, etdStep_eq_expEulerStep _ _ _ hh]

private theorem duhamel_eq_of_hasDerivAt {L : ℂ} {N u : ℝ → ℂ} {t₀ h : ℝ} (hh : 0 ≤ h)
    (hN_cont : ContinuousOn N (Set.Icc t₀ (t₀ + h)))
    (hode : ∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt u (L * u t + N t) t) :
    u (t₀ + h) = u t₀ * Complex.exp ((h : ℂ) * L) +
      ∫ τ in (0 : ℝ)..h, N (t₀ + τ) * Complex.exp (((h - τ : ℝ) : ℂ) * L) := by
  let F : ℝ → ℂ := fun τ ↦ u (t₀ + τ) * Complex.exp (-(τ : ℂ) * L)
  have hF_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) h,
      HasDerivAt F (N (t₀ + τ) * Complex.exp (-(τ : ℂ) * L)) τ := fun τ hτ ↦ by
    have hu_t : HasDerivAt (fun s : ℝ ↦ u (t₀ + s)) (L * u (t₀ + τ) + N (t₀ + τ)) τ := by
      simpa using (hode (t₀ + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).comp_const_add t₀ τ
    have hexp_t : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(s : ℂ) * L))
        ((-L) * Complex.exp (-(τ : ℂ) * L)) τ := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -(s : ℂ) * L) (-L) τ := by
        simpa using ((hasDerivAt_id τ).ofReal_comp.neg).mul_const L
      have hcomp : HasDerivAt (Complex.exp ∘ fun s : ℝ ↦ -(s : ℂ) * L)
          (Complex.exp (-(τ : ℂ) * L) * (-L)) τ :=
        (Complex.hasDerivAt_exp (-(τ : ℂ) * L)).comp τ hlin
      simpa [Function.comp_def, mul_comm] using hcomp
    exact (hu_t.mul hexp_t).congr_deriv (by ring)
  have hf_cont : ContinuousOn (fun τ : ℝ ↦ N (t₀ + τ) * Complex.exp (-(τ : ℂ) * L))
      (Set.Icc 0 h) :=
    (hN_cont.comp (Continuous.continuousOn (by fun_prop))
      (fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)).mul
      (Continuous.continuousOn (by fun_prop))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ hτ ↦ hF_deriv τ (by rwa [Set.uIcc_of_le hh] at hτ))
    (hf_cont.intervalIntegrable_of_Icc hh)
  have hmul := congrArg (· * Complex.exp ((h : ℂ) * L)) hftc
  rw [sub_mul, show F h * Complex.exp ((h : ℂ) * L) = u (t₀ + h) by
    dsimp [F]; rw [mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero,
      mul_one],
    show F 0 = u t₀ by simp [F], ← intervalIntegral.integral_mul_const] at hmul
  rw [eq_add_of_sub_eq' hmul.symm]
  congr 1
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Exactness of `etdStep` for constant nonlinear forcing: if $u'(t) = L u(t) + N_0$ on
$[t_0, t_0 + h]$ ($h \ge 0$), then $u(t_0 + h) = \Phi^{\mathrm{ETD}}_{L, N_0, h}(u(t_0))$. -/
theorem etdStep_exact_of_const_nonlinear {L N₀ : ℂ} {u : ℝ → ℂ} {t₀ h : ℝ} (hh : 0 ≤ h)
    (hode : ∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt u (L * u t + N₀) t) :
    u (t₀ + h) = etdStep L N₀ h (u t₀) := by
  rw [duhamel_eq_of_hasDerivAt hh continuousOn_const hode, ← etdStep_eq_duhamel_const_nonlinear,
    add_mul]
  congr 1
  rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Exact equilibrium preservation of `etdStep` for all $L, N, u \in \mathbb{C}$ and $h \in
\mathbb{R}$: whenever $L u + N = 0$, $\Phi^{\mathrm{ETD}}_{L, N, h}(u) = u$. -/
theorem etdStep_equilibrium_preserving {L N u : ℂ} (h : ℝ) (heq : L * u + N = 0) :
    etdStep L N h u = u := by
  have hN : N = -(L * u) := eq_neg_of_add_eq_zero_right heq
  have hrec := NumericalAnalysis.mul_phiSeries_succ 0 ((h : ℂ) * L)
  rw [NumericalAnalysis.phiSeries_zero, ← Complex.exp_eq_exp_ℂ, ← etdPhi1_def] at hrec
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul] at hrec
  rw [etdStep_def, hN]
  calc u * Complex.exp ((h : ℂ) * L) + (h : ℂ) * -(L * u) * etdPhi1 ((h : ℂ) * L)
      = u * Complex.exp ((h : ℂ) * L) - u * (((h : ℂ) * L) * etdPhi1 ((h : ℂ) * L)) := by ring
    _ = u * Complex.exp ((h : ℂ) * L) - u * (Complex.exp ((h : ℂ) * L) - 1) := by rw [hrec]
    _ = u := by ring

/-- Exact equilibrium preservation of `etdIter` for all $n \in \mathbb{N}$. -/
theorem etdIter_equilibrium_preserving {L N₀ u : ℂ} (h : ℝ) (heq : L * u + N₀ = 0) (n : ℕ) :
    etdIter L (fun _ ↦ N₀) h u n = u := by
  induction n with
  | zero => rfl
  | succ n ih => rw [etdIter_succ, ih, etdStep_equilibrium_preserving h heq]

private lemma norm_etdPhi1_sub_inv_one_sub_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖etdPhi1 z - (1 - z)⁻¹‖ ≤ 2 * ‖z‖ := by
  obtain ⟨hden, hinv⟩ := norm_inv_one_sub_le_two hz
  have hfac : etdPhi1 z - (1 - z)⁻¹ = (1 - z)⁻¹ * ((1 - z) * etdPhi1 z - 1) := by
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hden, one_mul, mul_one]
  have hid : (1 - z) * etdPhi1 z - 1 =
      -(∑' k : ℕ, (((k + 1 : ℕ) : ℂ) / ((k + 2).factorial : ℂ)) * z ^ (k + 1)) := by
    have hs1 : Summable fun k : ℕ ↦ (((k + 1).factorial : ℚ)⁻¹) • z ^ k :=
      NumericalAnalysis.summable_phiSeries_term 1 z
    have h1 : etdPhi1 z - 1 = ∑' k : ℕ, (((k + 2).factorial : ℚ)⁻¹) • z ^ (k + 1) := by
      rw [etdPhi1_def, NumericalAnalysis.phiSeries_def, hs1.tsum_eq_zero_add]
      simp
    have h2 : z * etdPhi1 z = ∑' k : ℕ, (((k + 1).factorial : ℚ)⁻¹) • z ^ (k + 1) := by
      rw [etdPhi1_def, NumericalAnalysis.phiSeries_def, ← hs1.tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      rw [Algebra.mul_smul_comm, pow_succ']
    have hs_tail : Summable fun k : ℕ ↦ (((k + 2).factorial : ℚ)⁻¹) • z ^ (k + 1) :=
      hs1.comp_injective Nat.succ_injective
    have hs_mul : Summable fun k : ℕ ↦ (((k + 1).factorial : ℚ)⁻¹) • z ^ (k + 1) := by
      simpa [Algebra.mul_smul_comm, pow_succ'] using hs1.mul_left z
    rw [show (1 - z) * etdPhi1 z - 1 = (etdPhi1 z - 1) - z * etdPhi1 z by ring,
      h1, h2, ← hs_tail.tsum_sub hs_mul, ← tsum_neg]
    refine tsum_congr fun k ↦ ?_
    rw [Rat.smul_def, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast, Rat.cast_inv, Rat.cast_natCast]
    have hk1 : ((k + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hk2 : ((k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    rw [Nat.factorial_succ (k + 1), Nat.cast_mul]
    field_simp
    push_cast
    ring
  have hnorm_sum : Summable fun k : ℕ ↦
      ‖(((k + 1 : ℕ) : ℂ) / ((k + 2).factorial : ℂ)) * z ^ (k + 1)‖ := by
    have hR : Summable fun k : ℕ ↦ (‖z‖ / 2) * (‖z‖ ^ k / (k.factorial : ℝ)) :=
      (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) ‖z‖).summable.mul_left (‖z‖ / 2)
    refine hR.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast, pow_succ',
      Nat.factorial_succ (k + 1), Nat.factorial_succ k, Nat.cast_mul, Nat.cast_mul]
    have hkf : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [show ((k + 1 : ℕ) : ℝ) / (((k + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ))) =
        (((k + 2 : ℕ) : ℝ) * (k.factorial : ℝ))⁻¹ by field_simp,
      show (‖z‖ / 2) * (‖z‖ ^ k / (k.factorial : ℝ)) =
        (2 * (k.factorial : ℝ))⁻¹ * (‖z‖ * ‖z‖ ^ k) by ring]
    gcongr
    exact_mod_cast Nat.le_add_left 2 k
  have hbound : ‖(1 - z) * etdPhi1 z - 1‖ ≤ (‖z‖ / 2) * Real.exp ‖z‖ := by
    rw [hid, norm_neg]
    have hsum_R : ∑' k : ℕ, (‖z‖ / 2) * (‖z‖ ^ k / (k.factorial : ℝ)) =
        (‖z‖ / 2) * Real.exp ‖z‖ := by
      rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [← hsum_R]
    refine (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum (fun k ↦ ?_)
      ((NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) ‖z‖).summable.mul_left (‖z‖ / 2)))
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast, pow_succ',
      Nat.factorial_succ (k + 1), Nat.factorial_succ k, Nat.cast_mul, Nat.cast_mul]
    have hkf : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [show ((k + 1 : ℕ) : ℝ) / (((k + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ))) =
        (((k + 2 : ℕ) : ℝ) * (k.factorial : ℝ))⁻¹ by field_simp,
      show (‖z‖ / 2) * (‖z‖ ^ k / (k.factorial : ℝ)) =
        (2 * (k.factorial : ℝ))⁻¹ * (‖z‖ * ‖z‖ ^ k) by ring]
    gcongr
    exact_mod_cast Nat.le_add_left 2 k
  have hexp_le : Real.exp ‖z‖ ≤ 2 := (Real.exp_le_exp.mpr hz).trans real_exp_half_le_two
  rw [hfac, norm_mul]
  calc ‖(1 - z)⁻¹‖ * ‖(1 - z) * etdPhi1 z - 1‖
      ≤ 2 * ((‖z‖ / 2) * Real.exp ‖z‖) :=
        mul_le_mul hinv hbound (norm_nonneg _) (by positivity)
    _ = ‖z‖ * Real.exp ‖z‖ := by ring
    _ ≤ ‖z‖ * 2 := mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
    _ = 2 * ‖z‖ := by ring

/-- Asymptotic comparison between `etdStep` and `imexStep` for $|h| \|L\| \le 1 / 2$:
$\|\Phi^{\mathrm{ETD}}_{L, N, h}(u) - \Phi^{\mathrm{IMEX}}_{L, N, h}(u)\| \le
2 (|h| \|L\|)^2 \|u\| + 2 (|h| \|L\|) (|h| \|N\|)$ (and $O((|h| \|L\|)^2)$ on the linear
part). -/
theorem norm_etdStep_sub_imexStep_le (L N u : ℂ) {h : ℝ} (hhL : |h| * ‖L‖ ≤ 1 / 2) :
    ‖etdStep L N h u - imexStep L N h u‖ ≤
      2 * (|h| * ‖L‖) ^ 2 * ‖u‖ + 2 * (|h| * ‖L‖) * (|h| * ‖N‖) := by
  have hz : ‖(h : ℂ) * L‖ ≤ 1 / 2 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hhL
  have hid : etdStep L N h u - imexStep L N h u =
      u * (Complex.exp ((h : ℂ) * L) - (1 - (h : ℂ) * L)⁻¹) +
        (h : ℂ) * N * (etdPhi1 ((h : ℂ) * L) - (1 - (h : ℂ) * L)⁻¹) := by
    rw [etdStep_def, imexStep_def, div_eq_mul_inv]
    ring
  rw [hid]
  have h1 : ‖u * (Complex.exp ((h : ℂ) * L) - (1 - (h : ℂ) * L)⁻¹)‖ ≤
      2 * (|h| * ‖L‖) ^ 2 * ‖u‖ := by
    rw [norm_mul]
    have hb := norm_exp_sub_inv_one_sub_le hz
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hb
    exact (mul_le_mul_of_nonneg_left hb (norm_nonneg u)).trans_eq (by ring)
  have h2 : ‖(h : ℂ) * N * (etdPhi1 ((h : ℂ) * L) - (1 - (h : ℂ) * L)⁻¹)‖ ≤
      2 * (|h| * ‖L‖) * (|h| * ‖N‖) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hb := norm_etdPhi1_sub_inv_one_sub_le hz
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hb
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Counterexample refuting the claim (`main.tex`, line 217) that ETD reduces to IMEX under
$|\widetilde{\mathcal{L}}| \ll 1$ alone without requiring $h |\widetilde{\mathcal{L}}| \ll 1$:
for $L = -1 / 10$ ($\|L\| = 1 / 10 < 1$) and $h = 100$, $\Phi^{\mathrm{ETD}}_{L, 0, h}(1) =
e^{-10} \ne \frac{1}{11} = \Phi^{\mathrm{IMEX}}_{L, 0, h}(1)$. -/
theorem erratum3_etd_ne_imex_small_L_large_h :
    let L : ℂ := -1 / 10
    let h : ℝ := 100
    ‖L‖ = 1 / 10 ∧ ‖L‖ < 1 ∧ etdStep L 0 h 1 = Complex.exp (-10) ∧
      imexStep L 0 h 1 = (1 / 11 : ℂ) ∧ etdStep L 0 h 1 ≠ imexStep L 0 h 1 := by
  intro L h
  have hL : ‖L‖ = 1 / 10 := by dsimp [L]; norm_num
  have het : etdStep L 0 h 1 = Complex.exp (-10) := by
    rw [etdStep_zero_nonlinear, one_mul]
    congr 1
    dsimp [L, h]
    norm_num
  have him : imexStep L 0 h 1 = (1 / 11 : ℂ) := by
    rw [imexStep_def]
    dsimp [L, h]
    norm_num
  have hne : Complex.exp (-10 : ℂ) ≠ (1 / 11 : ℂ) := by
    intro heq
    have hre := congrArg Complex.re heq
    rw [show (-10 : ℂ) = ((-10 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp, Complex.ofReal_re,
      show (1 / 11 : ℂ) = ((1 / 11 : ℝ) : ℂ) by norm_num, Complex.ofReal_re] at hre
    have hexp10 : (11 : ℝ) < Real.exp 10 := by
      have hpow : (2 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
        pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow
      linarith
    have hlt : Real.exp (-10) < 1 / 11 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) hexp10
    linarith
  refine ⟨hL, by rw [hL]; norm_num, het, him, fun hEq ↦ hne (het.symm.trans (hEq.trans him))⟩

/-- Second-order local truncation error of `etdStep` for any classical solution
$u'(t) = L u(t) + N(t)$ with $L_1$-Lipschitz forcing $N$ on $[t_0, t_0 + h]$ ($h \ge 0$). -/
theorem etd_local_truncation_error {L : ℂ} {N u : ℝ → ℂ} {t₀ h L₁ : ℝ} (hh : 0 ≤ h)
    (hode : ∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt u (L * u t + N t) t)
    (hN : ∀ s ∈ Set.Icc t₀ (t₀ + h), ∀ t ∈ Set.Icc t₀ (t₀ + h), ‖N s - N t‖ ≤ L₁ * |s - t|) :
    ‖etdStep L (N t₀) h (u t₀) - u (t₀ + h)‖ ≤
      (1 / 2 : ℝ) * Real.exp (h * max L.re 0) * L₁ * h ^ 2 := by
  have hN_cont : ContinuousOn N (Set.Icc t₀ (t₀ + h)) := by
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    refine ⟨ε / (max L₁ 1), div_pos hε (by positivity), fun s hs hdist ↦ ?_⟩
    calc dist (N s) (N t) = ‖N s - N t‖ := dist_eq_norm _ _
      _ ≤ L₁ * |s - t| := hN s hs t ht
      _ ≤ max L₁ 1 * |s - t| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
      _ < max L₁ 1 * (ε / max L₁ 1) :=
          mul_lt_mul_of_pos_left (by simpa [Real.dist_eq] using hdist) (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  have hdiff : etdStep L (N t₀) h (u t₀) - u (t₀ + h) =
      ∫ τ in (0 : ℝ)..h, (N t₀ - N (t₀ + τ)) * Complex.exp (((h - τ : ℝ) : ℂ) * L) := by
    rw [← etdStep_eq_duhamel_const_nonlinear,
      duhamel_eq_of_hasDerivAt hh hN_cont hode, add_mul, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_mul_const]
    have hint1 : IntervalIntegrable
        (fun τ : ℝ ↦ N t₀ * Complex.exp (-(τ : ℂ) * L) * Complex.exp ((h : ℂ) * L)) volume 0 h :=
      (Continuous.intervalIntegrable (by fun_prop) 0 h)
    have hint2 : IntervalIntegrable
        (fun τ : ℝ ↦ N (t₀ + τ) * Complex.exp (((h - τ : ℝ) : ℂ) * L)) volume 0 h := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hh]
      exact (hN_cont.comp (Continuous.continuousOn (by fun_prop))
        (fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)).mul
        (Continuous.continuousOn (by fun_prop))
    rw [← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [mul_assoc, ← Complex.exp_add]
    have hexp_eq : Complex.exp (-(τ : ℂ) * L + (h : ℂ) * L) =
        Complex.exp (((h - τ : ℝ) : ℂ) * L) := by
      congr 1; push_cast; ring
    rw [hexp_eq, sub_mul]
  rw [hdiff]
  have hgi : IntervalIntegrable (fun τ : ℝ ↦ (Real.exp (h * max L.re 0) * L₁) * τ) volume 0 h :=
    (Continuous.intervalIntegrable (by fun_prop) 0 h)
  have hle : ‖∫ τ in (0 : ℝ)..h, (N t₀ - N (t₀ + τ)) * Complex.exp (((h - τ : ℝ) : ℂ) * L)‖ ≤
      ∫ τ in (0 : ℝ)..h, (Real.exp (h * max L.re 0) * L₁) * τ := by
    refine intervalIntegral.norm_integral_le_of_norm_le hh
      (Filter.Eventually.of_forall fun τ hτ ↦ ?_) hgi
    rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hN_bd : ‖N t₀ - N (t₀ + τ)‖ ≤ L₁ * τ := by
      have h0 := hN t₀ ⟨le_rfl, by linarith⟩ (t₀ + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      simpa [abs_of_nonneg hτ.1.le] using h0
    have hexp_bd : Real.exp ((h - τ) * L.re) ≤ Real.exp (h * max L.re 0) := by
      rw [Real.exp_le_exp]
      exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hτ.2)).trans
        (mul_le_mul_of_nonneg_right (by linarith [hτ.1]) (le_max_right _ _))
    exact (mul_le_mul hN_bd hexp_bd (Real.exp_pos _).le ((norm_nonneg _).trans hN_bd)).trans_eq
      (by ring)
  refine hle.trans_eq ?_
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

/-- Explicit first-order global error bound for `etdSemilinearIter` along a semilinear ODE
solution $u'(t) = L u(t) + N(t, u(t))$ with $K_u$-Lipschitz $N(t, \cdot)$ and $K_f$-Lipschitz
trajectory forcing $t \mapsto N(t, u(t))$. -/
theorem norm_etdSemilinearIter_sub_le {L : ℂ} {N : ℝ → ℂ → ℂ} {u : ℝ → ℂ} (u₀ : ℂ)
    {T K_u K_f h : ℝ} {n : ℕ} (hh : 0 ≤ h) (hn : (n : ℝ) * h ≤ T) (hKu : 0 ≤ K_u) (hKf : 0 ≤ K_f)
    (hode : ∀ t ∈ Set.Icc 0 T, HasDerivAt u (L * u t + N t (u t)) t)
    (hNu : ∀ t ∈ Set.Icc 0 T, ∀ v₁ v₂ : ℂ, ‖N t v₁ - N t v₂‖ ≤ K_u * ‖v₁ - v₂‖)
    (hNf : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ‖N s (u s) - N t (u t)‖ ≤ K_f * |s - t|) :
    ‖etdSemilinearIter L N h u₀ n - u ((n : ℝ) * h)‖ ≤
      Real.exp ((max L.re 0 + K_u) * ((n : ℝ) * h)) *
        (‖u₀ - u 0‖ + (1 / 2 : ℝ) * K_f * ((n : ℝ) * h) * h) := by
  set α : ℝ := max L.re 0 + K_u
  have hα : 0 ≤ α := add_nonneg (le_max_right _ _) hKu
  set δ : ℝ := (1 / 2 : ℝ) * K_f * h ^ 2
  have hδ : 0 ≤ δ := by positivity
  suffices hrec : ∀ m ≤ n, ‖etdSemilinearIter L N h u₀ m - u ((m : ℝ) * h)‖ ≤
      Real.exp (α * ((m : ℝ) * h)) * (‖u₀ - u 0‖ + (m : ℝ) * δ) by
    refine (hrec n le_rfl).trans_eq ?_
    congr 2
    dsimp [δ]
    ring
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_lt : m < n := hm
    have ih' := ih hm_lt.le
    have htm_nn : 0 ≤ (m : ℝ) * h := mul_nonneg (Nat.cast_nonneg m) hh
    have htm1_le : (m : ℝ) * h + h ≤ T := by
      have : ((m : ℝ) + 1) * h ≤ (n : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hm_lt) hh
      linarith
    have htm_mem : (m : ℝ) * h ∈ Set.Icc 0 T := ⟨htm_nn, by linarith⟩
    have hsub_Icc : Set.Icc ((m : ℝ) * h) ((m : ℝ) * h + h) ⊆ Set.Icc 0 T :=
      Set.Icc_subset_Icc htm_nn htm1_le
    have hloc := etd_local_truncation_error (L := L) (N := fun t ↦ N t (u t)) hh
      (fun t ht ↦ hode t (hsub_Icc ht)) (fun s hs t ht ↦ hNf s (hsub_Icc hs) t (hsub_Icc ht))
    set uNum := etdSemilinearIter L N h u₀ m
    have hsplit : etdSemilinearIter L N h u₀ (m + 1) - u (((m + 1 : ℕ) : ℝ) * h) =
        (etdStep L (N ((m : ℝ) * h) uNum) h uNum -
          etdStep L (N ((m : ℝ) * h) (u ((m : ℝ) * h))) h (u ((m : ℝ) * h))) +
          (etdStep L (N ((m : ℝ) * h) (u ((m : ℝ) * h))) h (u ((m : ℝ) * h)) -
            u ((m : ℝ) * h + h)) := by
      rw [etdSemilinearIter_succ, show ((m + 1 : ℕ) : ℝ) * h = (m : ℝ) * h + h by push_cast; ring]
      dsimp [uNum]
      ring
    have hexp_bd : ‖Complex.exp ((h : ℂ) * L)‖ ≤ Real.exp (h * max L.re 0) := by
      rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) hh
    have hphi_bd : ‖etdPhi1 ((h : ℂ) * L)‖ ≤ Real.exp (h * max L.re 0) := by
      have hre : ((h : ℂ) * L).re = h * L.re := by simp
      refine (norm_etdPhi1_le ((h : ℂ) * L)).trans ?_
      rw [hre, Real.exp_le_exp]
      exact max_le (mul_le_mul_of_nonneg_left (le_max_left _ _) hh)
        (mul_nonneg hh (le_max_right _ _))
    have hstab : ‖etdStep L (N ((m : ℝ) * h) uNum) h uNum -
          etdStep L (N ((m : ℝ) * h) (u ((m : ℝ) * h))) h (u ((m : ℝ) * h))‖ ≤
        Real.exp (α * h) * ‖uNum - u ((m : ℝ) * h)‖ := by
      rw [etdStep_def, etdStep_def, show (uNum * Complex.exp ((h : ℂ) * L) +
            (h : ℂ) * N ((m : ℝ) * h) uNum * etdPhi1 ((h : ℂ) * L)) -
          (u ((m : ℝ) * h) * Complex.exp ((h : ℂ) * L) +
            (h : ℂ) * N ((m : ℝ) * h) (u ((m : ℝ) * h)) * etdPhi1 ((h : ℂ) * L)) =
          (uNum - u ((m : ℝ) * h)) * Complex.exp ((h : ℂ) * L) +
            (h : ℂ) * (N ((m : ℝ) * h) uNum - N ((m : ℝ) * h) (u ((m : ℝ) * h))) *
              etdPhi1 ((h : ℂ) * L) by ring]
      have hlip := hNu ((m : ℝ) * h) htm_mem uNum (u ((m : ℝ) * h))
      have hterm1 : ‖(uNum - u ((m : ℝ) * h)) * Complex.exp ((h : ℂ) * L)‖ ≤
          Real.exp (h * max L.re 0) * ‖uNum - u ((m : ℝ) * h)‖ := by
        rw [norm_mul, mul_comm (Real.exp _)]
        exact mul_le_mul_of_nonneg_left hexp_bd (norm_nonneg _)
      have hterm2 : ‖(h : ℂ) * (N ((m : ℝ) * h) uNum - N ((m : ℝ) * h) (u ((m : ℝ) * h))) *
            etdPhi1 ((h : ℂ) * L)‖ ≤
          Real.exp (h * max L.re 0) * (h * K_u) * ‖uNum - u ((m : ℝ) * h)‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh]
        calc h * ‖N ((m : ℝ) * h) uNum - N ((m : ℝ) * h) (u ((m : ℝ) * h))‖ *
              ‖etdPhi1 ((h : ℂ) * L)‖
            ≤ h * (K_u * ‖uNum - u ((m : ℝ) * h)‖) * Real.exp (h * max L.re 0) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hlip hh) hphi_bd (norm_nonneg _) (by positivity)
          _ = Real.exp (h * max L.re 0) * (h * K_u) * ‖uNum - u ((m : ℝ) * h)‖ := by ring
      have h1exp : 1 + h * K_u ≤ Real.exp (h * K_u) := by linarith [Real.add_one_le_exp (h * K_u)]
      calc ‖(uNum - u ((m : ℝ) * h)) * Complex.exp ((h : ℂ) * L) +
            (h : ℂ) * (N ((m : ℝ) * h) uNum - N ((m : ℝ) * h) (u ((m : ℝ) * h))) *
              etdPhi1 ((h : ℂ) * L)‖
          ≤ ‖(uNum - u ((m : ℝ) * h)) * Complex.exp ((h : ℂ) * L)‖ +
              ‖(h : ℂ) * (N ((m : ℝ) * h) uNum - N ((m : ℝ) * h) (u ((m : ℝ) * h))) *
                etdPhi1 ((h : ℂ) * L)‖ := norm_add_le _ _
        _ ≤ Real.exp (h * max L.re 0) * (1 + h * K_u) * ‖uNum - u ((m : ℝ) * h)‖ := by linarith
        _ ≤ Real.exp (h * max L.re 0) * Real.exp (h * K_u) * ‖uNum - u ((m : ℝ) * h)‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1exp (Real.exp_pos _).le) (norm_nonneg _)
        _ = Real.exp (α * h) * ‖uNum - u ((m : ℝ) * h)‖ := by
            rw [← Real.exp_add]; congr 2; dsimp [α]; ring
    have hloc' : ‖etdStep L (N ((m : ℝ) * h) (u ((m : ℝ) * h))) h (u ((m : ℝ) * h)) -
          u ((m : ℝ) * h + h)‖ ≤ Real.exp (α * h) * δ := by
      refine hloc.trans ?_
      have hexp_le : Real.exp (h * max L.re 0) ≤ Real.exp (α * h) := by
        rw [Real.exp_le_exp]; dsimp [α]; nlinarith
      calc (1 / 2 : ℝ) * Real.exp (h * max L.re 0) * K_f * h ^ 2
          = Real.exp (h * max L.re 0) * δ := by dsimp [δ]; ring
        _ ≤ Real.exp (α * h) * δ := mul_le_mul_of_nonneg_right hexp_le hδ
    have hm_exp : Real.exp (α * h) ≤ Real.exp (α * (((m + 1 : ℕ) : ℝ) * h)) := by
      rw [Real.exp_le_exp]
      have h1m : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by norm_cast; omega
      calc α * h = (α * h) * 1 := by ring
        _ ≤ (α * h) * ((m + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h1m (mul_nonneg hα hh)
        _ = α * (((m + 1 : ℕ) : ℝ) * h) := by ring
    have hprod_exp : Real.exp (α * h) * Real.exp (α * ((m : ℝ) * h)) =
        Real.exp (α * (((m + 1 : ℕ) : ℝ) * h)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [hsplit]
    calc ‖(etdStep L (N ((m : ℝ) * h) uNum) h uNum -
            etdStep L (N ((m : ℝ) * h) (u ((m : ℝ) * h))) h (u ((m : ℝ) * h))) +
          (etdStep L (N ((m : ℝ) * h) (u ((m : ℝ) * h))) h (u ((m : ℝ) * h)) -
            u ((m : ℝ) * h + h))‖
        ≤ Real.exp (α * h) * ‖uNum - u ((m : ℝ) * h)‖ + Real.exp (α * h) * δ :=
          (norm_add_le _ _).trans (add_le_add hstab hloc')
      _ ≤ Real.exp (α * h) * (Real.exp (α * ((m : ℝ) * h)) * (‖u₀ - u 0‖ + (m : ℝ) * δ)) +
            Real.exp (α * (((m + 1 : ℕ) : ℝ) * h)) * δ :=
          add_le_add (mul_le_mul_of_nonneg_left ih' (Real.exp_pos _).le)
            (mul_le_mul_of_nonneg_right hm_exp hδ)
      _ = Real.exp (α * (((m + 1 : ℕ) : ℝ) * h)) * (‖u₀ - u 0‖ + ((m + 1 : ℕ) : ℝ) * δ) := by
          rw [← mul_assoc, hprod_exp]; push_cast; ring

/-- Uniform $O(h)$ global error bound for `etdSemilinearIter` on $[0, T]$ ($T \ge 0$) when
$u'(t) = L u(t) + N(t, u(t))$ and $N$ is jointly Lipschitz in $(t, u)$. -/
theorem etd_global_error_bound {L : ℂ} {N : ℝ → ℂ → ℂ} {u : ℝ → ℂ} (u₀ : ℂ) {T K_t K_u : ℝ}
    (hT : 0 ≤ T) (hKt : 0 ≤ K_t) (hKu : 0 ≤ K_u)
    (hode : ∀ t ∈ Set.Icc 0 T, HasDerivAt u (L * u t + N t (u t)) t)
    (hN : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ v₁ v₂ : ℂ,
      ‖N s v₁ - N t v₂‖ ≤ K_t * |s - t| + K_u * ‖v₁ - v₂‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ) (n : ℕ), 0 ≤ h → (n : ℝ) * h ≤ T →
      ‖etdSemilinearIter L N h u₀ n - u ((n : ℝ) * h)‖ ≤
        Real.exp ((max L.re 0 + K_u) * T) * ‖u₀ - u 0‖ + C * h := by
  have hu_cont : ContinuousOn u (Set.Icc 0 T) := fun t ht ↦
    (hode t ht).continuousAt.continuousWithinAt
  have hNu_cont : ContinuousOn (fun t ↦ N t (u t)) (Set.Icc 0 T) := by
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    obtain ⟨δ, hδ, hδu⟩ := Metric.continuousOn_iff.mp hu_cont t ht (ε / (2 * max K_u 1))
      (div_pos hε (by positivity))
    refine ⟨min δ (ε / (2 * max K_t 1)), lt_min hδ (div_pos hε (by positivity)), fun s hs hst ↦ ?_⟩
    have h1 : K_t * |s - t| < ε / 2 := by
      have hst' : |s - t| < ε / (2 * max K_t 1) :=
        (lt_of_lt_of_le (by simpa [Real.dist_eq] using hst) (min_le_right _ _))
      calc K_t * |s - t| ≤ max K_t 1 * |s - t| :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
        _ < max K_t 1 * (ε / (2 * max K_t 1)) :=
            mul_lt_mul_of_pos_left hst' (by positivity)
        _ = ε / 2 := by field_simp
    have h2 : K_u * ‖u s - u t‖ < ε / 2 := by
      have hust' : ‖u s - u t‖ < ε / (2 * max K_u 1) := by
        simpa [dist_eq_norm] using hδu s hs
          (lt_of_lt_of_le hst (min_le_left _ _))
      calc K_u * ‖u s - u t‖ ≤ max K_u 1 * ‖u s - u t‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
        _ < max K_u 1 * (ε / (2 * max K_u 1)) :=
            mul_lt_mul_of_pos_left hust' (by positivity)
        _ = ε / 2 := by field_simp
    rw [dist_eq_norm]
    exact (hN s hs t ht (u s) (u t)).trans_lt (by linarith)
  have hrhs_cont : ContinuousOn (fun t ↦ L * u t + N t (u t)) (Set.Icc 0 T) :=
    (continuousOn_const.mul hu_cont).add hNu_cont
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hrhs_cont
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT⟩)
  have hu_lip : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ‖u s - u t‖ ≤ M * |s - t| :=
    fun s hs t ht ↦ by
      simpa [Real.norm_eq_abs, abs_sub_comm] using
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := u) (s := Set.Icc 0 T)
          (fun x hx ↦ (hode x hx).hasDerivWithinAt) hM (convex_Icc 0 T) ht hs
  have hNf : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
      ‖N s (u s) - N t (u t)‖ ≤ (K_t + K_u * M) * |s - t| := fun s hs t ht ↦ by
    calc ‖N s (u s) - N t (u t)‖ ≤ K_t * |s - t| + K_u * ‖u s - u t‖ :=
          hN s hs t ht (u s) (u t)
      _ ≤ K_t * |s - t| + K_u * (M * |s - t|) :=
          add_le_add_right (mul_le_mul_of_nonneg_left (hu_lip s hs t ht) hKu) (K_t * |s - t|)
      _ = (K_t + K_u * M) * |s - t| := by ring
  refine ⟨Real.exp ((max L.re 0 + K_u) * T) * ((1 / 2 : ℝ) * (K_t + K_u * M) * T),
    by positivity, fun h n hh hn ↦ ?_⟩
  have hbd := norm_etdSemilinearIter_sub_le u₀ hh hn hKu (by positivity) hode
    (fun t ht v₁ v₂ ↦ by simpa [sub_self, abs_zero, mul_zero, zero_add] using hN t ht t ht v₁ v₂)
    hNf
  have hexp_le : Real.exp ((max L.re 0 + K_u) * ((n : ℝ) * h)) ≤
      Real.exp ((max L.re 0 + K_u) * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn (add_nonneg (le_max_right _ _) hKu))
  have hnh_nn : 0 ≤ (n : ℝ) * h := mul_nonneg (Nat.cast_nonneg n) hh
  calc ‖etdSemilinearIter L N h u₀ n - u ((n : ℝ) * h)‖
      ≤ Real.exp ((max L.re 0 + K_u) * ((n : ℝ) * h)) * ‖u₀ - u 0‖ +
          Real.exp ((max L.re 0 + K_u) * ((n : ℝ) * h)) *
            ((1 / 2 : ℝ) * (K_t + K_u * M) * ((n : ℝ) * h) * h) := by
          simpa [mul_add] using hbd
    _ ≤ Real.exp ((max L.re 0 + K_u) * T) * ‖u₀ - u 0‖ +
          Real.exp ((max L.re 0 + K_u) * T) * ((1 / 2 : ℝ) * (K_t + K_u * M) * T) * h := by
          refine add_le_add (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)) ?_
          rw [mul_assoc (Real.exp _)]
          refine (mul_le_mul hexp_le
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by positivity)) hh)
            (by positivity) (Real.exp_pos _).le).trans_eq ?_
          ring

end ETD

end Papers.arxiv_2305_08998
