module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudra Kamat, "On Simultaneous Symplectic
   Diagonalization in the sense of Williamson's Theorem", arXiv:2308.00601,
   https://arxiv.org/abs/2308.00601v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.SymplecticEigenvalues
public import PaperLib.Geometry.SymplecticFloer.NonSqueezing
public import PaperLib.Geometry.SymplecticFloer.SymplecticCapacity
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Papers.arxiv_2308_00601.Defs
public import Papers.arxiv_2308_00601.SimultaneousDiagonalization

import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Applications and Appendices for `arXiv:2308.00601`

Formalization of the physical, constraint-geometric, symplectic-capacity, and computational
applications of simultaneous Williamson diagonalization from Rudra Kamat,
*"On Simultaneous Symplectic Diagonalization in the sense of Williamson's Theorem"*
(`arXiv:2308.00601`, submitted 2023-07-05).

## Main declarations

* **Appendix 6.3 (`gaussianParam`, `gaussian_integral_via_param`)**: evaluation of
  $\int_{-\infty}^{\infty} e^{-\alpha x^2}\,dx = \sqrt{\pi / \alpha}$ for $\alpha > 0$ via the
  one-parameter integral family $I(t) = \int_{-\infty}^{\infty} e^{-\alpha x^2}/(1 + (x/t)^2)\,dx$,
  differentiation under the integral sign, and integration over $(0, \infty)$.
* **Section 4.1 (`partitionFunction_nonInteracting`,
  `partitionFunction_interacting`)**: canonical partition functions of $N$
  non-interacting and interacting quadratic systems on $\mathbb{R}^{2Nd}$ via Williamson change of
  variables and product Gaussian integration.
* **Section 4.2 (`hormanderConstraints`, `hormanderConstraints_second_class`,
  `hormander_constraint_extension`)**: Dirac–Bergmann second-class constraint property of the
  Hörmander constraints ($\{\chi_a, \chi_b\} = J_{2(n-k)}$) and extension of a positive
  semidefinite Hamiltonian off the constraint surface $\Gamma$ (repaired to $0 \le k \le n$).
* **Section 4.2 (`symplecticCylinderAt`, `cylMatrix`, `ellMatrix`, `gromov_chained_ineq_false`,
  `gromov_constraint_disjunction`, `gromov_hypersurface_characterization`)**: connection to
  `TauCeti.SymplecticCapacity`, cylinder/ball matrices, disproof of the chained inequality
  $2 \le \alpha \le 0$, repaired non-squeezing disjunction $\alpha \le 0 \lor 2 \le \alpha$, and
  Gromov hypersurface characterization $\alpha = 0 \lor 2 \le \alpha$ for $\alpha \ge 0$.
* **Appendix 6.2 (`ex2Q`, `example_2x2_posDef`, `example_2x2_symplecticEigenvalues`, `ex4Q`,
  `example_4x4_posDef`, `example_4x4_symplecticEigenvalues`)**: explicit $2 \times 2$ and
  $4 \times 4$ symplectic eigenvalue and spectrum computations.

## Source correspondence

* Section 4.1 (`main.tex` L615–641): `partitionFunction_nonInteracting`,
  `partitionFunction_interacting`.
* Section 4.2 (`main.tex` L643–781): `hormanderConstraints`, `hormanderConstraintSurface`,
  `hormanderConstraints_second_class`, `hormander_constraint_extension`, `symplecticCylinderAt`,
  `cylMatrix`, `ellMatrix`, `gromov_chained_ineq_false`, `gromov_constraint_disjunction`,
  `gromov_hypersurface_characterization`.
* Appendix 6.2 (`main.tex` L946–985): `ex2Q`, `example_2x2_posDef`,
  `example_2x2_symplecticEigenvalues`, `ex4Q`, `example_4x4_posDef`,
  `example_4x4_symplecticEigenvalues`.
* Appendix 6.3 (`main.tex` L986–1002): `gaussianParam`, `gaussian_integral_via_param`.

## Formalization notes

See `Papers/arxiv_2308_00601/README.md` (`## Formalization Notes`) for:
1. Proposition `constr` (`main.tex` L714): extends seamlessly from $1 \le k \le n$ to
   $0 \le k \le n$.
2. Non-squeezing inequality (`main.tex` L780): repairs the impossible chained inequality
   $2 \le \chi_l C_{ll} \chi_l \le 0$ (`gromov_chained_ineq_false`) to the disjunction
   $\chi_l C_{ll} \chi_l \le 0 \lor 2 \le \chi_l C_{ll} \chi_l$ (`gromov_constraint_disjunction`).
-/

public section

noncomputable section

open Filter MeasureTheory Module Polynomial Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix Pointwise Topology

namespace Papers.arxiv_2308_00601

/-! ### 1. Appendix: Evaluation of the Gaussian Integral via One-Parameter Family -/

section GaussianAppendix

/-- The one-parameter integral family
$I(t) = \int_{-\infty}^{\infty} e^{-\alpha x^2} / (1 + (x / t)^2)\,dx$. -/
def gaussianParam (α t : ℝ) : ℝ :=
  ∫ x : ℝ, Real.exp (-α * x ^ 2) / (1 + (x / t) ^ 2)

/-- Definitional unfolding of `gaussianParam`. -/
theorem gaussianParam_def (α t : ℝ) :
    gaussianParam α t = ∫ x : ℝ, Real.exp (-α * x ^ 2) / (1 + (x / t) ^ 2) := by
  rw [gaussianParam]

private lemma gaussianParam_integrand_le_exp {α t x : ℝ} :
    ‖Real.exp (-α * x ^ 2) / (1 + (x / t) ^ 2)‖ ≤ Real.exp (-α * x ^ 2) := by
  have hpos : 0 < 1 + (x / t) ^ 2 := by positivity
  rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hpos.le)]
  exact div_le_self (Real.exp_pos _).le (le_add_of_nonneg_right (sq_nonneg _))

private lemma integrable_gaussianParam_integrand {α : ℝ} (hα : 0 < α) (t : ℝ) :
    Integrable fun x : ℝ ↦ Real.exp (-α * x ^ 2) / (1 + (x / t) ^ 2) :=
  (integrable_exp_neg_mul_sq hα).mono'
    (Continuous.div₀ (by fun_prop) (by fun_prop) fun _ ↦ by positivity).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ gaussianParam_integrand_le_exp)

/-- Substitution $u = x / t$ for $t > 0$:
$I(t) = t \int_{-\infty}^{\infty} e^{-\alpha u^2 t^2} / (1 + u^2)\,du$. -/
theorem gaussianParam_eq_mul_integral (α : ℝ) {t : ℝ} (ht : 0 < t) :
    gaussianParam α t = t * ∫ u : ℝ, Real.exp (-α * u ^ 2 * t ^ 2) / (1 + u ^ 2) := by
  have hsub := Measure.integral_comp_mul_left
    (fun y : ℝ ↦ Real.exp (-α * y ^ 2) / (1 + (y / t) ^ 2)) t
  rw [abs_of_pos (inv_pos.mpr ht), smul_eq_mul] at hsub
  rw [gaussianParam_def, show (∫ y : ℝ, Real.exp (-α * y ^ 2) / (1 + (y / t) ^ 2)) =
      t * ∫ u : ℝ, Real.exp (-α * (t * u) ^ 2) / (1 + (t * u / t) ^ 2) by
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only; rw [mul_div_cancel_left₀ u ht.ne']; ring_nf

/-- Small-parameter limit: $\lim_{t \to 0^+} I(t) / t = \pi$. -/
theorem tendsto_gaussianParam_div_zero_right {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t ↦ gaussianParam α t / t) (𝓝[>] 0) (𝓝 Real.pi) := by
  have heq : (fun t ↦ gaussianParam α t / t) =ᶠ[𝓝[>] 0]
      fun t ↦ ∫ u : ℝ, Real.exp (-α * u ^ 2 * t ^ 2) / (1 + u ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [gaussianParam_eq_mul_integral α ht, mul_div_cancel_left₀ _ ht.ne']
  rw [tendsto_congr' heq, ← integral_univ_inv_one_add_sq]
  refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ (1 + u ^ 2)⁻¹)
    (Eventually.of_forall fun _ ↦
      (Continuous.div₀ (by fun_prop) (by fun_prop) fun _ ↦ by positivity).aestronglyMeasurable)
    ?_ integrable_inv_one_add_sq ?_
  · filter_upwards [self_mem_nhdsWithin] with t _
    refine Eventually.of_forall fun u ↦ ?_
    have hden : 0 < 1 + u ^ 2 := by positivity
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hden.le), div_eq_mul_inv]
    refine mul_le_of_le_one_left (inv_nonneg.mpr hden.le) (Real.exp_le_one_iff.mpr ?_)
    linarith [mul_nonneg hα.le (mul_nonneg (sq_nonneg u) (sq_nonneg t))]
  · refine Eventually.of_forall fun u ↦ ?_
    have hcont : Continuous fun t : ℝ ↦ Real.exp (-α * u ^ 2 * t ^ 2) / (1 + u ^ 2) := by
      fun_prop
    simpa [one_div] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Large-parameter limit: $\lim_{t \to \infty} I(t) = \int_{-\infty}^{\infty} e^{-\alpha x^2}\,dx$.
-/
theorem tendsto_gaussianParam_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (gaussianParam α) atTop (𝓝 (∫ x : ℝ, Real.exp (-α * x ^ 2))) := by
  rw [show gaussianParam α = fun t ↦ ∫ x : ℝ, Real.exp (-α * x ^ 2) / (1 + (x / t) ^ 2) from
    funext (gaussianParam_def α)]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ Real.exp (-α * x ^ 2))
    (Eventually.of_forall fun _ ↦
      (Continuous.div₀ (by fun_prop) (by fun_prop) fun _ ↦ by positivity).aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ gaussianParam_integrand_le_exp)
    (integrable_exp_neg_mul_sq hα) (Eventually.of_forall fun x ↦ ?_)
  have hdiv : Tendsto (fun t : ℝ ↦ x / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hden : Tendsto (fun t : ℝ ↦ 1 + (x / t) ^ 2) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hdiv.pow 2)
  have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-α * x ^ 2) / (1 + (x / t) ^ 2)) atTop
      (𝓝 (Real.exp (-α * x ^ 2) / 1)) :=
    (tendsto_const_nhds (x := Real.exp (-α * x ^ 2))).div hden one_ne_zero
  simpa only [div_one] using hlim

/-- Vanishing at infinity: $\lim_{t \to \infty} e^{-\alpha t^2} I(t) / t = 0$. -/
theorem tendsto_exp_mul_gaussianParam_div_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t ↦ Real.exp (-α * t ^ 2) * gaussianParam α t / t) atTop (𝓝 0) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t ^ 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
  simpa [div_eq_mul_inv] using
    (hexp.mul (tendsto_gaussianParam_atTop hα)).mul tendsto_inv_atTop_zero

/-- Derivative identity on $(0, \infty)$:
$\frac{d}{dt}\left(\frac{e^{-\alpha t^2}}{t} I(t)\right) = -2\alpha e^{-\alpha t^2} I$. -/
theorem hasDerivAt_exp_mul_gaussianParam_div {α t₀ : ℝ} (hα : 0 < α) (ht₀ : 0 < t₀) :
    HasDerivAt (fun t ↦ Real.exp (-α * t ^ 2) * gaussianParam α t / t)
      (-2 * α * Real.exp (-α * t₀ ^ 2) * ∫ x : ℝ, Real.exp (-α * x ^ 2)) t₀ := by
  let F : ℝ → ℝ → ℝ := fun t u ↦ Real.exp (-α * t ^ 2 * (1 + u ^ 2)) / (1 + u ^ 2)
  let F' : ℝ → ℝ → ℝ := fun t u ↦ -2 * α * t * Real.exp (-α * t ^ 2 * (1 + u ^ 2))
  let δ : ℝ := t₀ / 2
  have hδ : 0 < δ := half_pos ht₀
  let bound : ℝ → ℝ := fun u ↦ 2 * α * (t₀ + δ) * Real.exp (-(α * (t₀ - δ) ^ 2) * u ^ 2)
  have hpos_lo : 0 < t₀ - δ := by dsimp [δ]; linarith
  have hbound_int : Integrable bound :=
    (integrable_exp_neg_mul_sq (mul_pos hα (sq_pos_of_pos hpos_lo))).const_mul _
  have hF_deriv : ∀ u : ℝ, ∀ t ∈ Metric.ball t₀ δ, HasDerivAt (F · u) (F' t u) t := by
    intro u t _
    have hden : (1 + u ^ 2) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun s : ℝ ↦ -α * s ^ 2 * (1 + u ^ 2))
        (-2 * α * t * (1 + u ^ 2)) t := by
      convert ((hasDerivAt_pow 2 t).const_mul (-α)).mul_const (1 + u ^ 2) using 1; ring
    convert h1.exp.div_const (1 + u ^ 2) using 1
    dsimp [F']; field_simp [hden]
  have hF_bound : ∀ u : ℝ, ∀ t ∈ Metric.ball t₀ δ, ‖F' t u‖ ≤ bound u := fun u t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    have ht_lo : t₀ - δ ≤ t := by linarith
    have ht_nn : 0 ≤ t := hpos_lo.le.trans ht_lo
    rw [Real.norm_eq_abs, show F' t u = -(2 * α * t * Real.exp (-α * t ^ 2 * (1 + u ^ 2))) by
      dsimp [F']; ring, abs_neg, abs_of_nonneg (by positivity)]
    have hsq : (t₀ - δ) ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith) ht_lo
    have h1 : 0 ≤ α * t ^ 2 := mul_nonneg hα.le (sq_nonneg t)
    have h2 : 0 ≤ α * (t ^ 2 - (t₀ - δ) ^ 2) * u ^ 2 :=
      mul_nonneg (mul_nonneg hα.le (sub_nonneg.mpr hsq)) (sq_nonneg u)
    exact mul_le_mul (by gcongr; linarith) (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_pos _).le (by positivity)
  have hF_int : Integrable (F t₀) := by
    refine integrable_inv_one_add_sq.mono'
      (Continuous.div₀ (by fun_prop) (by fun_prop) fun _ ↦ by positivity).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ ?_)
    have hden : 0 < 1 + u ^ 2 := by positivity
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hden.le), div_eq_mul_inv]
    refine mul_le_of_le_one_left (inv_nonneg.mpr hden.le) (Real.exp_le_one_iff.mpr ?_)
    linarith [mul_nonneg (mul_nonneg hα.le (sq_nonneg t₀)) (add_nonneg zero_le_one (sq_nonneg u))]
  obtain ⟨_, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t₀ hδ)
    (Eventually.of_forall fun _ ↦
      (Continuous.div₀ (by fun_prop) (by fun_prop) fun _ ↦ by positivity).aestronglyMeasurable)
    hF_int (by fun_prop) (Eventually.of_forall hF_bound) hbound_int (Eventually.of_forall hF_deriv)
  have hval_deriv : (∫ u : ℝ, F' t₀ u) =
      -2 * α * Real.exp (-α * t₀ ^ 2) * ∫ x : ℝ, Real.exp (-α * x ^ 2) := by
    have hfact : (fun u : ℝ ↦ F' t₀ u) =
        fun u ↦ (-2 * α * Real.exp (-α * t₀ ^ 2)) * (t₀ * Real.exp (-α * (t₀ * u) ^ 2)) := by
      ext u; dsimp [F']
      rw [show -α * t₀ ^ 2 * (1 + u ^ 2) = -α * t₀ ^ 2 + -α * (t₀ * u) ^ 2 by ring,
        Real.exp_add]; ring
    have hsub := Measure.integral_comp_mul_left (fun x : ℝ ↦ Real.exp (-α * x ^ 2)) t₀
    rw [abs_of_pos (inv_pos.mpr ht₀), smul_eq_mul] at hsub
    rw [hfact, integral_const_mul]; congr 1
    rw [integral_const_mul, hsub, ← mul_assoc, mul_inv_cancel₀ ht₀.ne', one_mul]
  rw [hval_deriv] at hderiv_int
  refine hderiv_int.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht₀] with t ht
  rw [gaussianParam_eq_mul_integral α ht, mul_div_assoc, mul_div_cancel_left₀ _ ht.ne',
    ← integral_const_mul]
  congr 1; ext u
  simp only [div_eq_mul_inv, ← mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- Integrating the differential equation on $(0, \infty)$ yields $-\pi = -\alpha I^2$. -/
theorem neg_pi_eq_neg_mul_gaussian_sq {α : ℝ} (hα : 0 < α) :
    -Real.pi = -α * (∫ x : ℝ, Real.exp (-α * x ^ 2)) ^ 2 := by
  let I : ℝ := ∫ x : ℝ, Real.exp (-α * x ^ 2)
  let gExt : ℝ → ℝ := fun t ↦
    if t = 0 then Real.pi else Real.exp (-α * t ^ 2) * gaussianParam α t / t
  have hlim_zero : Tendsto (fun t ↦ Real.exp (-α * t ^ 2) * gaussianParam α t / t)
      (𝓝[>] 0) (𝓝 Real.pi) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t ^ 2)) (𝓝[>] 0) (𝓝 1) := by
      simpa using (Continuous.tendsto (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-α * t ^ 2))
        0).mono_left nhdsWithin_le_nhds
    rw [show (fun t ↦ Real.exp (-α * t ^ 2) * gaussianParam α t / t) =
        fun t ↦ Real.exp (-α * t ^ 2) * (gaussianParam α t / t) by ext t; ring]
    simpa using hexp.mul (tendsto_gaussianParam_div_zero_right hα)
  have hcont : ContinuousWithinAt gExt (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
    simp only [gExt, ite_true]
    refine hlim_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht; simp [ne_of_gt ht]
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt gExt (-2 * α * Real.exp (-α * t ^ 2) * I) t := by
    intro t ht
    refine (hasDerivAt_exp_mul_gaussianParam_div hα ht).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs; simp [gExt, ne_of_gt hs]
  have hlim_top : Tendsto gExt atTop (𝓝 0) := by
    refine (tendsto_exp_mul_gaussianParam_div_atTop hα).congr' ?_
    filter_upwards [Ioi_mem_atTop 0] with t ht; simp [gExt, ne_of_gt ht]
  have hint_deriv : IntegrableOn (fun t ↦ -2 * α * Real.exp (-α * t ^ 2) * I) (Ioi 0) :=
    ((integrable_exp_neg_mul_sq hα).const_mul (-2 * α)).mul_const I |>.integrableOn
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint_deriv hlim_top
  simp only [gExt, ite_true, zero_sub] at hftc
  have hfull : (∫ t in Iic (0 : ℝ), Real.exp (-α * t ^ 2)) +
      (∫ t in Ioi (0 : ℝ), Real.exp (-α * t ^ 2)) = I := by
    simpa [I, compl_Iic] using
      integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic (integrable_exp_neg_mul_sq hα)
  have hsym := (integral_comp_neg_Ioi (0 : ℝ) fun t ↦ Real.exp (-α * t ^ 2)).symm
  simp only [neg_sq, neg_zero] at hsym
  have hhalf : ∫ t in Ioi (0 : ℝ), Real.exp (-α * t ^ 2) = I / 2 := by linarith
  have hlhs : ∫ t in Ioi (0 : ℝ), (-2 * α * Real.exp (-α * t ^ 2) * I) = -α * I ^ 2 := by
    rw [show (fun t : ℝ ↦ -2 * α * Real.exp (-α * t ^ 2) * I) =
        fun t ↦ (-2 * α * I) * Real.exp (-α * t ^ 2) by ext t; ring,
      integral_const_mul, hhalf]; ring
  rw [hlhs] at hftc
  exact hftc.symm

/-- **Appendix 6.3 Gaussian Integral**: for $\alpha > 0$,
$\int_{-\infty}^{\infty} e^{-\alpha x^2}\,dx = \sqrt{\pi / \alpha}$, proved via `gaussianParam`.
-/
theorem gaussian_integral_via_param {α : ℝ} (hα : 0 < α) :
    ∫ x : ℝ, Real.exp (-α * x ^ 2) = √(Real.pi / α) := by
  have hsq : (∫ x : ℝ, Real.exp (-α * x ^ 2)) ^ 2 = Real.pi / α := by
    have h := neg_pi_eq_neg_mul_gaussian_sq hα
    field_simp [hα.ne'] at h ⊢; linarith
  have hnn : 0 ≤ ∫ x : ℝ, Real.exp (-α * x ^ 2) := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  exact (sq_eq_sq₀ hnn (Real.sqrt_nonneg _)).mp (hsq.trans (Real.sq_sqrt (by positivity)).symm)

end GaussianAppendix

/-! ### 2. Section 4.1: Partition Functions via Simultaneous Williamson Diagonalization -/

section PartitionFunctions

private lemma quad_mulVec_left {ι : Type*} [Fintype ι]
    (S A : Matrix ι ι ℝ) (u v : ι → ℝ) :
    (S *ᵥ u) ⬝ᵥ (A *ᵥ (S *ᵥ v)) = u ⬝ᵥ ((Sᵀ * A * S) *ᵥ v) := by
  conv_lhs => lhs; rw [← Matrix.vecMul_transpose]
  rw [← Matrix.dotProduct_mulVec]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Symplectic linear change of variables `z = S *ᵥ u` preserves Lebesgue measure on `ℝ^{2k}`
since `det S = 1`. -/
theorem measurePreserving_mulVecLin_of_mem_symplecticGroup {k : ℕ}
    {S : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ}
    (hS : S ∈ Matrix.symplecticGroup (Fin k) ℝ) :
    MeasurePreserving S.mulVecLin volume volume := by
  have hmat : LinearMap.toMatrix (Pi.basisFun ℝ (Fin k ⊕ Fin k))
      (Pi.basisFun ℝ (Fin k ⊕ Fin k)) S.mulVecLin = S := by
    rw [LinearMap.toMatrix_eq_toMatrix', ← Matrix.toLin'_apply']; exact LinearMap.toMatrix'_toLin' S
  have hdet_lin : LinearMap.det S.mulVecLin = 1 := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin k ⊕ Fin k)), hmat,
      SymplecticGroup.det_eq_one hS]
  refine ⟨S.mulVecLin.continuous_of_finiteDimensional.measurable, ?_⟩
  change Measure.map S.mulVecLin volume = volume
  rw [Measure.map_linearMap_addHaar_pi_eq_smul_addHaar (f := S.mulVecLin)
    (by rw [hdet_lin]; exact one_ne_zero) volume]
  simp [hdet_lin]

/-- Symplectic coordinate change under the integral over `Fin k ⊕ Fin k → ℝ`. -/
theorem integral_comp_mulVec_of_mem_symplecticGroup {k : ℕ}
    {S : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ}
    (hS : S ∈ Matrix.symplecticGroup (Fin k) ℝ)
    (f : (Fin k ⊕ Fin k → ℝ) → ℝ) :
    (∫ z : Fin k ⊕ Fin k → ℝ, f z) = ∫ u : Fin k ⊕ Fin k → ℝ, f (S *ᵥ u) := by
  have hu : IsUnit S := (Matrix.isUnit_iff_isUnit_det S).mpr (SymplecticGroup.symplectic_det hS)
  let eL : (Fin k ⊕ Fin k → ℝ) ≃L[ℝ] (Fin k ⊕ Fin k → ℝ) :=
    (matrixLinearEquiv S hu).toContinuousLinearEquiv
  have hcoe : (eL : (Fin k ⊕ Fin k → ℝ) → (Fin k ⊕ Fin k → ℝ)) = S.mulVecLin := by
    ext u i; simp [eL, matrixLinearEquiv_apply]
  let eM : (Fin k ⊕ Fin k → ℝ) ≃ᵐ (Fin k ⊕ Fin k → ℝ) := eL.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving eM volume volume :=
    ⟨eM.measurable, by
      change Measure.map (eL : _ → _) volume = volume
      rw [hcoe]; exact (measurePreserving_mulVecLin_of_mem_symplecticGroup hS).map_eq⟩
  simpa [eM, eL, matrixLinearEquiv_apply] using (hmp.integral_comp' f).symm

/-- Gaussian integral of a positive-definite Williamson normal form:
$\int_{\mathbb{R}^{2k}} \exp(-\beta\, u^T D(d) u)\,du = (\pi / \beta)^k \prod_j d_j^{-1}$. -/
theorem integral_exp_neg_mul_williamsonDiag {k : ℕ} {β : ℝ} (hβ : 0 < β) {d : Fin k → ℝ}
    (hd : ∀ j, 0 < d j) :
    (∫ u : Fin k ⊕ Fin k → ℝ, Real.exp (-β * (u ⬝ᵥ (Matrix.williamsonDiag d *ᵥ u)))) =
      (Real.pi / β) ^ k * ∏ j : Fin k, (d j)⁻¹ := by
  have hquad : ∀ u : Fin k ⊕ Fin k → ℝ,
      Real.exp (-β * (u ⬝ᵥ (Matrix.williamsonDiag d *ᵥ u))) =
        ∏ x : Fin k ⊕ Fin k, Real.exp (-(β * Sum.elim d d x) * u x ^ 2) := fun u ↦ by
    rw [Matrix.williamsonDiag_eq_diagonal_sumElim, dotProduct]
    simp_rw [Matrix.mulVec_diagonal]
    rw [Finset.mul_sum, ← Real.exp_sum]
    congr 1; exact Finset.sum_congr rfl fun x _ ↦ by ring
  simp_rw [hquad, integral_fintype_prod_volume_eq_prod
    (fun (x : Fin k ⊕ Fin k) (y : ℝ) ↦ Real.exp (-(β * Sum.elim d d x) * y ^ 2)),
    integral_gaussian, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    ← Finset.prod_mul_distrib]
  have hprod : (∏ j : Fin k, √(Real.pi / (β * d j)) * √(Real.pi / (β * d j))) =
      ∏ j : Fin k, (Real.pi / β) * (d j)⁻¹ := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hdj := hd j
    rw [Real.mul_self_sqrt (by positivity), div_mul_eq_div_div, div_eq_mul_inv]
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma inv_two_pi_hbar_mul_pi_div {β hbar : ℝ} (hβ : 0 < β) (hhbar : 0 < hbar) (k : ℕ) :
    (1 / (2 * Real.pi * hbar) ^ k) * (Real.pi / β) ^ k = 1 / (2 * hbar * β) ^ k := by
  rw [div_pow, one_div, one_div, mul_pow, mul_pow, mul_pow, mul_pow]
  have : Real.pi ^ k ≠ 0 := by positivity
  have : hbar ^ k ≠ 0 := by positivity
  have : β ^ k ≠ 0 := by positivity
  have : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp

private lemma single_posDef_gaussian_integral {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {A : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hA : A.PosDef) :
    (∫ w : Fin d ⊕ Fin d → ℝ, Real.exp (-β * (w ⬝ᵥ (A *ᵥ w)))) =
      (Real.pi / β) ^ d * (√A.det)⁻¹ := by
  obtain ⟨S, hS, lam, hlam_pos, hlam_mono, hSAS⟩ := hA.exists_williamsonDiag
  have heigs := hA.symplecticEigenvalues_eq_of_williamson hS hlam_pos hlam_mono hSAS
  rw [integral_comp_mulVec_of_mem_symplecticGroup hS]
  simp_rw [quad_mulVec_left, hSAS]
  rw [integral_exp_neg_mul_williamsonDiag hβ hlam_pos, hA.det_eq_prod_symplecticEigenvalues_sq,
    heigs, Real.sqrt_prod _ fun j _ ↦ sq_nonneg (lam j), ← Finset.prod_inv_distrib]
  congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [Real.sqrt_sq (hlam_pos j).le]

/-- **Section 4.1 (Non-interacting canonical partition function)**:
for $N$ non-interacting particles in $\mathbb{R}^d$ with positive-definite quadratic Hamiltonians
$H_i$, Williamson diagonalization on each factor gives
$\mathcal{Z} = (2\pi\hbar)^{-Nd} \int_{\mathbb{R}^{2Nd}} e^{-\beta \sum_i z_i^T H_i z_i}\,dz
= (2\hbar\beta)^{-Nd} \prod_{i=1}^N (\det H_i)^{-1/2}$. -/
theorem partitionFunction_nonInteracting (N d : ℕ) {β hbar : ℝ} (hβ : 0 < β) (hhbar : 0 < hbar)
    (H : Fin N → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) (hH : ∀ i, (H i).PosDef) :
    (1 / (2 * Real.pi * hbar) ^ (N * d)) *
        (∫ z : Fin N → (Fin d ⊕ Fin d → ℝ),
          Real.exp (-β * ∑ i : Fin N, z i ⬝ᵥ (H i *ᵥ z i))) =
      (1 / (2 * hbar * β) ^ (N * d)) * ∏ i : Fin N, (√(H i).det)⁻¹ := by
  have hexp_prod : ∀ z : Fin N → (Fin d ⊕ Fin d → ℝ),
      Real.exp (-β * ∑ i : Fin N, z i ⬝ᵥ (H i *ᵥ z i)) =
        ∏ i : Fin N, Real.exp (-β * (z i ⬝ᵥ (H i *ᵥ z i))) := fun z ↦ by
    rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [hexp_prod, integral_fintype_prod_volume_eq_prod
      (fun (i : Fin N) (w : Fin d ⊕ Fin d → ℝ) ↦ Real.exp (-β * (w ⬝ᵥ (H i *ᵥ w)))),
    fun i ↦ single_posDef_gaussian_integral hβ (hH i), Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm d N,
    ← mul_assoc, inv_two_pi_hbar_mul_pi_div hβ hhbar (N * d)]

/-- **Section 4.1 (Interacting canonical partition function, given simultaneous diagonalizer)**:
if $S \in \mathrm{Sp}(k)$ simultaneously Williamson-diagonalizes $H_1, \dots, H_m$ with positive
symplectic eigenvalues $\lambda_{i,j}$, then
$\mathcal{Z}_{\mathrm{int}} = (2\pi\hbar)^{-k} \int_{\mathbb{R}^{2k}}
e^{-\beta \sum_i z^T H_i z}\,dz = (2\hbar\beta)^{-k}
\prod_{j=1}^k (\sum_{i=1}^m \lambda_{i,j})^{-1}$. -/
private lemma partitionFunction_interacting_of_williamson (m k : ℕ) (hm : 0 < m ∨ k = 0)
    {β hbar : ℝ} (hβ : 0 < β)
    (hhbar : 0 < hbar) (H : Fin m → Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ)
    {S : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ}
    (hS : S ∈ Matrix.symplecticGroup (Fin k) ℝ)
    (lam : Fin m → Fin k → ℝ) (hlam : ∀ i j, 0 < lam i j)
    (hdiag : ∀ i, Sᵀ * H i * S = Matrix.williamsonDiag (lam i)) :
    (1 / (2 * Real.pi * hbar) ^ k) *
        (∫ z : Fin k ⊕ Fin k → ℝ, Real.exp (-β * ∑ i : Fin m, z ⬝ᵥ (H i *ᵥ z))) =
      (1 / (2 * hbar * β) ^ k) * ∏ j : Fin k, (∑ i : Fin m, lam i j)⁻¹ := by
  rcases hm with hm_pos | rfl
  · rw [integral_comp_mulVec_of_mem_symplecticGroup hS]
    have hsum_quad : ∀ u : Fin k ⊕ Fin k → ℝ,
        (∑ i : Fin m, (S *ᵥ u) ⬝ᵥ (H i *ᵥ (S *ᵥ u))) =
          u ⬝ᵥ (Matrix.williamsonDiag (fun j ↦ ∑ i : Fin m, lam i j) *ᵥ u) := by
      intro u
      simp_rw [quad_mulVec_left, hdiag, Matrix.williamsonDiag_eq_diagonal_sumElim, dotProduct,
        Matrix.mulVec_diagonal]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      cases x with
      | inl j => simp only [Sum.elim_inl, ← Finset.mul_sum]; rw [← Finset.sum_mul]
      | inr j => simp only [Sum.elim_inr, ← Finset.mul_sum]; rw [← Finset.sum_mul]
    simp_rw [hsum_quad]
    have hsum_pos : ∀ j : Fin k, 0 < ∑ i : Fin m, lam i j := fun j ↦
      Finset.sum_pos (fun i _ ↦ hlam i j) ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    rw [integral_exp_neg_mul_williamsonDiag hβ hsum_pos, ← mul_assoc,
      inv_two_pi_hbar_mul_pi_div hβ hhbar k]
  · rw [Measure.volume_pi_eq_dirac]
    simp

/-- **Section 4.1 (Interacting canonical partition function)**:
for a system of $N$ interacting particles in $\mathbb{R}^d$ whose positive-definite
quadratic Hamiltonians $H_1, \dots, H_N$ pairwise Poisson-commute (`[J H_i, J H_j] = 0`),
Corollary `simulcor` (`simultaneous_williamson_family_posDef_matrix`) provides a common
symplectic diagonalizer $S \in \mathrm{Sp}(\mathbb{R}^{2Nd})$ and positive symplectic eigenvalues
$\lambda_{i,j} > 0$, yielding
$\mathcal{Z}_{\mathrm{int}} = (2\pi\hbar)^{-Nd} \int_{\mathbb{R}^{2Nd}}
e^{-\beta \sum_i z^T H_i z}\,dz = (2\hbar\beta)^{-Nd}
\prod_{j=1}^{Nd} (\sum_{i=1}^N \lambda_{i,j})^{-1}$. -/
theorem partitionFunction_interacting (N d : ℕ) {β hbar : ℝ}
    (hβ : 0 < β) (hhbar : 0 < hbar)
    (H : Fin N → Matrix (Fin (N * d) ⊕ Fin (N * d)) (Fin (N * d) ⊕ Fin (N * d)) ℝ)
    (hH : ∀ i, (H i).PosDef)
    (hcomm : ∀ i j,
      Commute (Matrix.symplecticJ (N * d) * H i) (Matrix.symplecticJ (N * d) * H j)) :
    ∃ S ∈ Matrix.symplecticGroup (Fin (N * d)) ℝ,
      ∃ lam : Fin N → Fin (N * d) → ℝ,
        (∀ i j, 0 < lam i j) ∧
        (∀ i, Sᵀ * H i * S = Matrix.williamsonDiag (lam i)) ∧
        (1 / (2 * Real.pi * hbar) ^ (N * d)) *
            (∫ z : Fin (N * d) ⊕ Fin (N * d) → ℝ,
              Real.exp (-β * ∑ i : Fin N, z ⬝ᵥ (H i *ᵥ z))) =
          (1 / (2 * hbar * β) ^ (N * d)) *
            ∏ j : Fin (N * d), (∑ i : Fin N, lam i j)⁻¹ := by
  obtain ⟨S, hS, lam, hdiag⟩ :=
    simultaneous_williamson_family_posDef_matrix (N * d) (Set.range H)
      (by rintro _ ⟨i, rfl⟩; exact hH i)
      (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hcomm i j)
  refine ⟨S, hS, fun i ↦ lam (H i), fun i ↦ (hdiag (H i) ⟨i, rfl⟩).1,
    fun i ↦ (hdiag (H i) ⟨i, rfl⟩).2, ?_⟩
  have hNm : 0 < N ∨ N * d = 0 := by
    cases N with
    | zero => exact Or.inr (Nat.zero_mul d)
    | succ n => exact Or.inl (Nat.succ_pos n)
  exact partitionFunction_interacting_of_williamson N (N * d) hNm hβ hhbar H hS
    (fun i ↦ lam (H i)) (fun i ↦ (hdiag (H i) ⟨i, rfl⟩).1)
    (fun i ↦ (hdiag (H i) ⟨i, rfl⟩).2)

end PartitionFunctions

/-! ### 3. Section 4.2: Hörmander Constraints and Proposition `constr` -/

section HormanderConstraints

/-- The $2(n - k)$ Hörmander constraints $\chi_a$ in Darboux coordinates $z = S^{-1} z'$:
$\chi_{\mathrm{inl}\,j}(z) = x_{k + j}$ and $\chi_{\mathrm{inr}\,j}(z) = p_{k + j}$ for
$j : \mathrm{Fin}\,(n - k)$. -/
def hormanderConstraints (n k : ℕ) (hk : k ≤ n) (a : Fin (n - k) ⊕ Fin (n - k))
    (z : Fin n ⊕ Fin n → ℝ) : ℝ :=
  Sum.elim (fun j ↦ z (Sum.inl ⟨k + j.1, by omega⟩))
    (fun j ↦ z (Sum.inr ⟨k + j.1, by omega⟩)) a

/-- Definitional unfolding of `hormanderConstraints`. -/
theorem hormanderConstraints_def (n k : ℕ) (hk : k ≤ n) (a : Fin (n - k) ⊕ Fin (n - k))
    (z : Fin n ⊕ Fin n → ℝ) :
    hormanderConstraints n k hk a z =
      Sum.elim (fun j ↦ z (Sum.inl ⟨k + j.1, by omega⟩))
        (fun j ↦ z (Sum.inr ⟨k + j.1, by omega⟩)) a := by
  rw [hormanderConstraints]

/-- Evaluation of `hormanderConstraints` on position coordinates `Sum.inl j`. -/
@[simp]
theorem hormanderConstraints_inl (n k : ℕ) (hk : k ≤ n) (j : Fin (n - k))
    (z : Fin n ⊕ Fin n → ℝ) :
    hormanderConstraints n k hk (Sum.inl j) z = z (Sum.inl ⟨k + j.1, by omega⟩) := by
  rw [hormanderConstraints_def, Sum.elim_inl]

/-- Evaluation of `hormanderConstraints` on momentum coordinates `Sum.inr j`. -/
@[simp]
theorem hormanderConstraints_inr (n k : ℕ) (hk : k ≤ n) (j : Fin (n - k))
    (z : Fin n ⊕ Fin n → ℝ) :
    hormanderConstraints n k hk (Sum.inr j) z = z (Sum.inr ⟨k + j.1, by omega⟩) := by
  rw [hormanderConstraints_def, Sum.elim_inr]

/-- The Hörmander constraint surface $\Gamma = \{z' \mid \forall a,\; \chi_a(S^{-1} z') = 0\}$. -/
def hormanderConstraintSurface (n k : ℕ) (hk : k ≤ n)
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : Set (Fin n ⊕ Fin n → ℝ) :=
  {z' | ∀ a, hormanderConstraints n k hk a (S⁻¹ *ᵥ z') = 0}

/-- Definitional unfolding of `hormanderConstraintSurface`. -/
theorem hormanderConstraintSurface_def (n k : ℕ) (hk : k ≤ n)
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    hormanderConstraintSurface n k hk S =
      {z' | ∀ a, hormanderConstraints n k hk a (S⁻¹ *ᵥ z') = 0} := by
  rw [hormanderConstraintSurface]

/-- Membership characterization for `hormanderConstraintSurface`. -/
@[simp]
theorem mem_hormanderConstraintSurface_iff {n k : ℕ} {hk : k ≤ n}
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} {z' : Fin n ⊕ Fin n → ℝ} :
    z' ∈ hormanderConstraintSurface n k hk S ↔
      ∀ a, hormanderConstraints n k hk a (S⁻¹ *ᵥ z') = 0 := by
  rw [hormanderConstraintSurface_def]; rfl

private lemma hamiltonianVectorField_proj_inl (n : ℕ) (i : Fin n) (z : Fin n ⊕ Fin n → ℝ) :
    (matrixSymplecticForm n).hamiltonianVectorField (fun w ↦ w (Sum.inl i)) z =
      -Pi.single (Sum.inr i) (1 : ℝ) := by
  symm; rw [(matrixSymplecticForm n).eq_hamiltonianVectorField_iff]
  intro v
  have hv : v = Sum.elim (fun r ↦ v (Sum.inl r)) (fun r ↦ v (Sum.inr r)) := by
    ext (r | r) <;> rfl
  have hfd : fderiv ℝ (fun w : Fin n ⊕ Fin n → ℝ ↦ w (Sum.inl i)) z =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n ↦ ℝ) (Sum.inl i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n ↦ ℝ) (Sum.inl i)).fderiv
  rw [hfd, ContinuousLinearMap.proj_apply, matrixSymplecticForm_apply, neg_dotProduct,
    single_dotProduct, one_mul]
  conv_lhs => rw [hv, symplecticJ_mulVec]; simp

private lemma hamiltonianVectorField_proj_inr (n : ℕ) (i : Fin n) (z : Fin n ⊕ Fin n → ℝ) :
    (matrixSymplecticForm n).hamiltonianVectorField (fun w ↦ w (Sum.inr i)) z =
      Pi.single (Sum.inl i) (1 : ℝ) := by
  symm; rw [(matrixSymplecticForm n).eq_hamiltonianVectorField_iff]
  intro v
  have hv : v = Sum.elim (fun r ↦ v (Sum.inl r)) (fun r ↦ v (Sum.inr r)) := by
    ext (r | r) <;> rfl
  have hfd : fderiv ℝ (fun w : Fin n ⊕ Fin n → ℝ ↦ w (Sum.inr i)) z =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n ↦ ℝ) (Sum.inr i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n ↦ ℝ) (Sum.inr i)).fderiv
  rw [hfd, ContinuousLinearMap.proj_apply, matrixSymplecticForm_apply, single_dotProduct, one_mul]
  conv_lhs => rw [hv, symplecticJ_mulVec]; simp

private lemma poissonBracket_comp_symplectic {n : ℕ}
    {T : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hT : T ∈ Matrix.symplecticGroup (Fin n) ℝ)
    {F G : (Fin n ⊕ Fin n → ℝ) → ℝ} {z : Fin n ⊕ Fin n → ℝ}
    (hF : DifferentiableAt ℝ F (T *ᵥ z)) (hG : DifferentiableAt ℝ G (T *ᵥ z)) :
    (matrixSymplecticForm n).poissonBracket (fun w ↦ F (T *ᵥ w)) (fun w ↦ G (T *ᵥ w)) z =
      (matrixSymplecticForm n).poissonBracket F G (T *ᵥ z) := by
  let symp := matrixSymplecticForm n
  let eL : (Fin n ⊕ Fin n → ℝ) ≃L[ℝ] (Fin n ⊕ Fin n → ℝ) :=
    (matrixLinearEquiv T
      ((Matrix.isUnit_iff_isUnit_det T).mpr
        (SymplecticGroup.symplectic_det hT))).toContinuousLinearEquiv
  have heL_apply : ∀ w, eL w = T *ᵥ w := fun w ↦ by simp [eL, matrixLinearEquiv_apply]
  have heL_symp : ∀ u v, symp (eL u) (eL v) = symp u v := fun u v ↦ by
    rw [heL_apply, heL_apply, matrixSymplecticForm_apply, matrixSymplecticForm_apply,
      quad_mulVec_left, Matrix.mem_symplecticGroup_iff_transpose_mul_symplecticJ_mul.mp hT]
  have hX : ∀ {H : (Fin n ⊕ Fin n → ℝ) → ℝ}, DifferentiableAt ℝ H (T *ᵥ z) →
      eL (symp.hamiltonianVectorField (fun w ↦ H (T *ᵥ w)) z) =
        symp.hamiltonianVectorField H (T *ᵥ z) := by
    intro H hH
    rw [symp.eq_hamiltonianVectorField_iff]; intro v
    obtain ⟨w, hw⟩ := eL.surjective v
    rw [← hw, heL_symp, symp.apply_hamiltonianVectorField]
    have hc : (fun y ↦ H (T *ᵥ y)) = H ∘ ⇑eL := funext fun y ↦ congrArg H (heL_apply y).symm
    have hHz : DifferentiableAt ℝ H (eL z) := (heL_apply z).symm ▸ hH
    have hfd : fderiv ℝ (fun y ↦ H (T *ᵥ y)) z =
        (fderiv ℝ H (eL z)).comp (eL : (Fin n ⊕ Fin n → ℝ) →L[ℝ] _) := by
      rw [hc, fderiv_comp z hHz eL.differentiableAt, eL.fderiv]
    rw [hfd, ContinuousLinearMap.comp_apply]
    change (fderiv ℝ H (eL z)) (eL w) = (fderiv ℝ H (T *ᵥ z)) (eL w)
    rw [heL_apply z]
  rw [symp.poissonBracket_def, symp.poissonBracket_def,
    ← heL_symp (symp.hamiltonianVectorField _ z), hX hF, hX hG]

private lemma differentiableAt_coord {n : ℕ} (a : Fin n ⊕ Fin n) (z : Fin n ⊕ Fin n → ℝ) :
    DifferentiableAt ℝ (fun w : Fin n ⊕ Fin n → ℝ ↦ w a) z :=
  ({ toFun := fun w : Fin n ⊕ Fin n → ℝ ↦ w a
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } :
    (Fin n ⊕ Fin n → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap.differentiableAt

private lemma hormanderConstraints_eq_inl (n k : ℕ) (hk : k ≤ n) (j : Fin (n - k)) :
    hormanderConstraints n k hk (Sum.inl j) = fun z ↦ z (Sum.inl ⟨k + j.1, by omega⟩) :=
  funext (hormanderConstraints_inl n k hk j)

private lemma hormanderConstraints_eq_inr (n k : ℕ) (hk : k ≤ n) (j : Fin (n - k)) :
    hormanderConstraints n k hk (Sum.inr j) = fun z ↦ z (Sum.inr ⟨k + j.1, by omega⟩) :=
  funext (hormanderConstraints_inr n k hk j)

/-- **Dirac–Bergmann second-class constraint property**: the Poisson bracket matrix
$W_{ab} = \{\chi_a, \chi_b\}$ of the Hörmander constraints equals $J_{2(n-k)}$ in Darboux
coordinates (and pulled back by $S^{-1}$ for $S \in \mathrm{Sp}(n)$), so $\det W = 1 \ne 0$. -/
theorem hormanderConstraints_second_class (n k : ℕ) (hk : k ≤ n)
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hS : S ∈ Matrix.symplecticGroup (Fin n) ℝ)
    (a b : Fin (n - k) ⊕ Fin (n - k)) (z' : Fin n ⊕ Fin n → ℝ) :
    (matrixSymplecticForm n).poissonBracket
        (fun w ↦ hormanderConstraints n k hk a (S⁻¹ *ᵥ w))
        (fun w ↦ hormanderConstraints n k hk b (S⁻¹ *ᵥ w)) z' =
      Matrix.symplecticJ (n - k) a b ∧ (Matrix.symplecticJ (n - k)).det = 1 := by
  have hSinv : S⁻¹ ∈ Matrix.symplecticGroup (Fin n) ℝ := by
    rw [← SymplecticGroup.coe_inv' ⟨S, hS⟩]
    exact (⟨S, hS⟩⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).2
  have hdiff : ∀ c : Fin (n - k) ⊕ Fin (n - k),
      DifferentiableAt ℝ (hormanderConstraints n k hk c) (S⁻¹ *ᵥ z') := by
    rintro (j | j)
    · rw [hormanderConstraints_eq_inl]; exact differentiableAt_coord _ _
    · rw [hormanderConstraints_eq_inr]; exact differentiableAt_coord _ _
  rw [poissonBracket_comp_symplectic hSinv (hdiff a) (hdiff b)]
  refine ⟨?_, Matrix.det_symplecticJ (n - k)⟩
  rw [(matrixSymplecticForm n).poissonBracket_def]
  have hsinl : ∀ r : Fin n,
      Pi.single (Sum.inl r : Fin n ⊕ Fin n) (1 : ℝ) = Sum.elim (Pi.single r 1) (0 : Fin n → ℝ) :=
    fun r ↦ by ext (s | s) <;> simp [Pi.single_apply]
  have hsinr : ∀ r : Fin n,
      Pi.single (Sum.inr r : Fin n ⊕ Fin n) (1 : ℝ) = Sum.elim (0 : Fin n → ℝ) (Pi.single r 1) :=
    fun r ↦ by ext (s | s) <;> simp [Pi.single_apply]
  cases a with
  | inl i => cases b with
    | inl j =>
      rw [hormanderConstraints_eq_inl, hormanderConstraints_eq_inl,
        hamiltonianVectorField_proj_inl, hamiltonianVectorField_proj_inl,
        matrixSymplecticForm_apply, neg_dotProduct, Matrix.mulVec_neg, dotProduct_neg, neg_neg,
        single_dotProduct, one_mul, hsinr, symplecticJ_mulVec]
      simp [Matrix.symplecticJ_def]
    | inr j =>
      rw [hormanderConstraints_eq_inl, hormanderConstraints_eq_inr,
        hamiltonianVectorField_proj_inl, hamiltonianVectorField_proj_inr,
        matrixSymplecticForm_apply, neg_dotProduct, single_dotProduct, one_mul, hsinl,
        symplecticJ_mulVec]
      simp [Pi.single_apply, Matrix.symplecticJ_def, Matrix.one_apply, Fin.ext_iff]
  | inr i => cases b with
    | inl j =>
      rw [hormanderConstraints_eq_inr, hormanderConstraints_eq_inl,
        hamiltonianVectorField_proj_inr, hamiltonianVectorField_proj_inl,
        matrixSymplecticForm_apply, Matrix.mulVec_neg, dotProduct_neg, single_dotProduct, one_mul,
        hsinr, symplecticJ_mulVec]
      simp [Pi.single_apply, Matrix.symplecticJ_def, Matrix.one_apply, Fin.ext_iff]
    | inr j =>
      rw [hormanderConstraints_eq_inr, hormanderConstraints_eq_inr,
        hamiltonianVectorField_proj_inr, hamiltonianVectorField_proj_inr,
        matrixSymplecticForm_apply, single_dotProduct, one_mul, hsinl, symplecticJ_mulVec]
      simp [Matrix.symplecticJ_def]

/-- Quadratic form expansion of a Williamson-diagonalized matrix: if $S^T M S = D(d)$, then
$\langle Sz, M Sz \rangle = \sum_i d_i (x_i^2 + p_i^2)$. -/
theorem toQuadraticMap_mulVec_of_williamsonDiag {n : ℕ}
    {M S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} {d : Fin n → ℝ}
    (hSMS : Sᵀ * M * S = Matrix.williamsonDiag d) (z : Fin n ⊕ Fin n → ℝ) :
    M.toBilin'.toQuadraticMap (S *ᵥ z) =
      ∑ i : Fin n, d i * (z (Sum.inl i) ^ 2 + z (Sum.inr i) ^ 2) := by
  rw [LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply', quad_mulVec_left, hSMS]
  simp_rw [Matrix.williamsonDiag_eq_diagonal_sumElim, dotProduct, Matrix.mulVec_diagonal,
    Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Sum.elim_inl, Sum.elim_inr]; ring

/-- **Proposition `constr` (Hörmander constraint extension, repaired to $0 \le k \le n$)**:
given $M \ge 0$ and $\tilde{M} > 0$ simultaneously Williamson-diagonalized by
$S \in \mathrm{Sp}(n)$ with matching leading symplectic eigenvalues
$\tilde{\lambda}_i = \lambda_i$ for $i < k$, $\tilde{H}$ agrees with $H$ on the Hörmander
constraint surface $\Gamma$ and extends $H$ globally by
$\tilde{H}(Sz) = H(Sz) + \sum_{a} C_a \chi_a(z)^2$ with positive weights $C_a > 0$. -/
theorem hormander_constraint_extension {n k : ℕ} (hk : k ≤ n)
    {M Mtilde S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M.PosSemidef) (hMtilde : Mtilde.PosDef)
    (hS : S ∈ Matrix.symplecticGroup (Fin n) ℝ)
    {lam : Fin k → ℝ} {lamTilde : Fin n → ℝ}
    (hM_decomp : ∀ z : Fin n ⊕ Fin n → ℝ, M.toBilin'.toQuadraticMap (S *ᵥ z) =
      ∑ i : Fin k, lam i * (z (Sum.inl (Fin.castLE hk i)) ^ 2 +
        z (Sum.inr (Fin.castLE hk i)) ^ 2))
    (hMtilde_decomp : ∀ z : Fin n ⊕ Fin n → ℝ, Mtilde.toBilin'.toQuadraticMap (S *ᵥ z) =
      ∑ i : Fin n, lamTilde i * (z (Sum.inl i) ^ 2 + z (Sum.inr i) ^ 2))
    (hagree : ∀ i : Fin k, lamTilde (Fin.castLE hk i) = lam i) :
    let C : Fin (n - k) ⊕ Fin (n - k) → ℝ :=
      Sum.elim (fun j ↦ lamTilde ⟨k + j.1, by omega⟩) (fun j ↦ lamTilde ⟨k + j.1, by omega⟩)
    (∀ i, 0 ≤ lam i) ∧ (∀ a, 0 < C a) ∧
      (∀ z' ∈ hormanderConstraintSurface n k hk S,
        Mtilde.toBilin'.toQuadraticMap z' = M.toBilin'.toQuadraticMap z') ∧
      (∀ z : Fin n ⊕ Fin n → ℝ,
        Mtilde.toBilin'.toQuadraticMap (S *ᵥ z) = M.toBilin'.toQuadraticMap (S *ᵥ z) +
          ∑ a : Fin (n - k) ⊕ Fin (n - k), C a * (hormanderConstraints n k hk a z) ^ 2) ∧
      (∀ z' : Fin n ⊕ Fin n → ℝ,
        Mtilde.toBilin'.toQuadraticMap z' = M.toBilin'.toQuadraticMap z' +
          ∑ a : Fin (n - k) ⊕ Fin (n - k),
            C a * (hormanderConstraints n k hk a (S⁻¹ *ᵥ z')) ^ 2) := by
  dsimp only
  let C : Fin (n - k) ⊕ Fin (n - k) → ℝ :=
    Sum.elim (fun j ↦ lamTilde ⟨k + j.1, by omega⟩) (fun j ↦ lamTilde ⟨k + j.1, by omega⟩)
  have huS : IsUnit S.det := SymplecticGroup.symplectic_det hS
  have hS_inj : Function.Injective (fun z : Fin n ⊕ Fin n → ℝ ↦ S *ᵥ z) :=
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det S).mpr huS)
  have hlam_nn : ∀ i : Fin k, 0 ≤ lam i := fun i ↦ by
    let e : Fin n ⊕ Fin n → ℝ := Pi.single (Sum.inl (Fin.castLE hk i)) (1 : ℝ)
    have hquad := hM.dotProduct_mulVec_nonneg (S *ᵥ e)
    have hval := hM_decomp e
    rw [LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply'] at hval
    have hsum : (∑ r : Fin k, lam r *
        (e (Sum.inl (Fin.castLE hk r)) ^ 2 + e (Sum.inr (Fin.castLE hk r)) ^ 2)) = lam i := by
      rw [Finset.sum_eq_single i]
      · simp [e]
      · intro r _ hri
        have hne : Fin.castLE hk r ≠ Fin.castLE hk i :=
          fun h ↦ hri (Fin.ext (by simpa using congrArg Fin.val h))
        simp [e, hne]
      · simp
    rw [hsum] at hval; rw [star_trivial] at hquad; rwa [hval] at hquad
  have hlamTilde_pos : ∀ i : Fin n, 0 < lamTilde i := fun i ↦ by
    let e : Fin n ⊕ Fin n → ℝ := Pi.single (Sum.inl i) (1 : ℝ)
    have hne : S *ᵥ e ≠ 0 := fun h0 ↦ by
      have h1 : e (Sum.inl i) = 0 :=
        congrFun (hS_inj ((Matrix.mulVec_zero S).symm ▸ h0)) (Sum.inl i)
      dsimp only [e] at h1
      simp at h1
    have hquad := hMtilde.dotProduct_mulVec_pos hne
    have hval := hMtilde_decomp e
    rw [LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply'] at hval
    have hsum : (∑ r : Fin n, lamTilde r * (e (Sum.inl r) ^ 2 + e (Sum.inr r) ^ 2)) =
        lamTilde i := by
      rw [Finset.sum_eq_single i]
      · simp [e]
      · intro r _ hri; simp [e, hri]
      · simp
    rw [hsum] at hval; rw [star_trivial] at hquad; rwa [hval] at hquad
  have hC_pos : ∀ a : Fin (n - k) ⊕ Fin (n - k), 0 < C a := by
    rintro (j | j) <;> simpa [C] using hlamTilde_pos ⟨k + j.1, by omega⟩
  have hext : ∀ z : Fin n ⊕ Fin n → ℝ,
      Mtilde.toBilin'.toQuadraticMap (S *ᵥ z) = M.toBilin'.toQuadraticMap (S *ᵥ z) +
        ∑ a : Fin (n - k) ⊕ Fin (n - k), C a * (hormanderConstraints n k hk a z) ^ 2 := fun z ↦ by
    rw [hMtilde_decomp z, hM_decomp z]
    let eFin : Fin k ⊕ Fin (n - k) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
    have heFin_inl : ∀ i : Fin k, eFin (Sum.inl i) = Fin.castLE hk i := fun i ↦ by ext; simp [eFin]
    have heFin_inr : ∀ j : Fin (n - k), eFin (Sum.inr j) = ⟨k + j.1, by omega⟩ :=
      fun j ↦ by ext; simp [eFin]
    rw [← Equiv.sum_comp eFin, Fintype.sum_sum_type]
    simp_rw [heFin_inl, heFin_inr, hagree]
    congr 1; rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [C, Sum.elim_inl, Sum.elim_inr, hormanderConstraints_inl, hormanderConstraints_inr]
    ring
  have hmul_inv : ∀ z' : Fin n ⊕ Fin n → ℝ, S *ᵥ (S⁻¹ *ᵥ z') = z' := fun z' ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S huS, Matrix.one_mulVec]
  have hext_inv : ∀ z' : Fin n ⊕ Fin n → ℝ,
      Mtilde.toBilin'.toQuadraticMap z' = M.toBilin'.toQuadraticMap z' +
        ∑ a : Fin (n - k) ⊕ Fin (n - k),
          C a * (hormanderConstraints n k hk a (S⁻¹ *ᵥ z')) ^ 2 := fun z' ↦ by
    simpa only [hmul_inv z'] using hext (S⁻¹ *ᵥ z')
  refine ⟨hlam_nn, hC_pos, ?_, hext, hext_inv⟩
  intro z' hz'; rw [hext_inv z']
  have hzero : (∑ a : Fin (n - k) ⊕ Fin (n - k),
      C a * (hormanderConstraints n k hk a (S⁻¹ *ᵥ z')) ^ 2) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by rw [mem_hormanderConstraintSurface_iff.mp hz' a]; ring
  rw [hzero, add_zero]

end HormanderConstraints

/-! ### 4. Section 4.2: Symplectic Capacities, `cyl`, `ell`, and Gromov Non-Squeezing -/

section SymplecticCapacitiesAndGromov

/-- Open symplectic cylinder $Z_j^{2n}(r) \subseteq \mathbb{R}^n \times \mathbb{R}^n$ of radius
$r$, bounding the $j$-th conjugate coordinate pair $\sqrt{q_j^2 + p_j^2} < r$. -/
def symplecticCylinderAt (n : ℕ) (j : Fin n) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {x | √((x.1 j) ^ 2 + (x.2 j) ^ 2) < r}

/-- Definitional characterization of `symplecticCylinderAt`. -/
theorem symplecticCylinderAt_def (n : ℕ) (j : Fin n) (r : ℝ) :
    symplecticCylinderAt n j r = {x | √((x.1 j) ^ 2 + (x.2 j) ^ 2) < r} := by
  rw [symplecticCylinderAt]

/-- Membership characterization for `symplecticCylinderAt`. -/
@[simp]
theorem mem_symplecticCylinderAt_iff {n : ℕ} {j : Fin n} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    x ∈ symplecticCylinderAt n j r ↔ √((x.1 j) ^ 2 + (x.2 j) ^ 2) < r := by
  rw [symplecticCylinderAt_def]; rfl

/-- For $r > 0$, membership in `symplecticCylinderAt n j r` is $q_j^2 + p_j^2 < r^2$. -/
theorem mem_symplecticCylinderAt_iff_sq {n : ℕ} {j : Fin n} {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    x ∈ symplecticCylinderAt n j r ↔ (x.1 j) ^ 2 + (x.2 j) ^ 2 < r ^ 2 := by
  rw [mem_symplecticCylinderAt_iff, Real.sqrt_lt' hr]

/-- At $j = 0$, `symplecticCylinderAt n 0 r` coincides with `TauCeti.symplecticCylinder n r`. -/
theorem symplecticCylinderAt_zero (n : ℕ) [NeZero n] (r : ℝ) :
    symplecticCylinderAt n 0 r = TauCeti.symplecticCylinder n r := by
  ext x; simp [TauCeti.mem_symplecticCylinder_iff]

/-- Every `symplecticCylinderAt n j r` is open in $\mathbb{R}^n \times \mathbb{R}^n$. -/
theorem isOpen_symplecticCylinderAt (n : ℕ) (j : Fin n) (r : ℝ) :
    IsOpen (symplecticCylinderAt n j r) :=
  isOpen_lt (Continuous.sqrt <|
    (((EuclideanSpace.proj j).continuous.comp continuous_fst).pow 2).add
      (((EuclideanSpace.proj j).continuous.comp continuous_snd).pow 2)) continuous_const

/-- For $r \le 0$, `symplecticCylinderAt n j r` is empty. -/
theorem symplecticCylinderAt_eq_empty_of_nonpos (n : ℕ) (j : Fin n) {r : ℝ} (hr : r ≤ 0) :
    symplecticCylinderAt n j r = ∅ := by
  ext x; simp only [mem_symplecticCylinderAt_iff, mem_empty_iff_false, iff_false, not_lt]
  exact hr.trans (Real.sqrt_nonneg _)

/-- Coordinate permutation swap `0 ↔ j` on `EuclideanSpace ℝ (Fin n)`. -/
def coordSwapFactor (n : ℕ) (j : Fin n) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, j.pos⟩ j
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q ↦ WithLp.toLp 2 (fun i ↦ q (σ i))
      invFun := fun q ↦ WithLp.toLp 2 (fun i ↦ q (σ i))
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp
      left_inv := fun q ↦ by ext i; simp [σ]
      right_inv := fun q ↦ by ext i; simp [σ] }

/-- Coordinate-wise evaluation of `coordSwapFactor`. -/
@[simp]
theorem coordSwapFactor_apply {n : ℕ} (j i : Fin n) (q : EuclideanSpace ℝ (Fin n)) :
    coordSwapFactor n j q i = q (Equiv.swap ⟨0, j.pos⟩ j i) := by
  rw [coordSwapFactor]; rfl

/-- `coordSwapFactor` is an involution. -/
@[simp]
theorem coordSwapFactor_symm_eq (n : ℕ) (j : Fin n) :
    (coordSwapFactor n j).symm = coordSwapFactor n j := by
  ext q i; rfl

/-- `coordSwapFactor` preserves the Euclidean inner product. -/
theorem coordSwapFactor_inner {n : ℕ} (j : Fin n) (q₁ q₂ : EuclideanSpace ℝ (Fin n)) :
    ⟪coordSwapFactor n j q₁, coordSwapFactor n j q₂⟫_ℝ = ⟪q₁, q₂⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    coordSwapFactor_apply]
  exact Equiv.sum_comp (Equiv.swap ⟨0, j.pos⟩ j) fun i ↦ q₂ i * q₁ i

/-- Continuous-linear coordinate swap `(0 ↔ j)` on both `q` and `p` of `ℝ^n × ℝ^n`. -/
def coordSwapCLE (n : ℕ) (j : Fin n) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  (coordSwapFactor n j).prodCongr (coordSwapFactor n j)

/-- Definitional unfolding of `coordSwapCLE`. -/
theorem coordSwapCLE_def (n : ℕ) (j : Fin n) :
    coordSwapCLE n j = (coordSwapFactor n j).prodCongr (coordSwapFactor n j) := by
  rw [coordSwapCLE]

/-- `coordSwapCLE` is an involution. -/
@[simp]
theorem coordSwapCLE_symm_eq (n : ℕ) (j : Fin n) :
    (coordSwapCLE n j).symm = coordSwapCLE n j := by
  ext x i <;> simp [coordSwapCLE_def]

/-- `coordSwapCLE n j` is a linear symplectomorphism for `stdSymplecticForm`. -/
theorem isSymplectomorphism_coordSwapCLE (n : ℕ) (j : Fin n) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplectomorphism
      TauCeti.stdSymplecticForm (coordSwapCLE n j).toLinearEquiv := by
  rw [TauCeti.SymplecticForm.isSymplectomorphism_iff]
  intro u v
  simp only [ContinuousLinearEquiv.coe_toLinearEquiv, coordSwapCLE_def,
    ContinuousLinearEquiv.prodCongr_apply, TauCeti.stdSymplecticForm_apply,
    coordSwapFactor_inner]

/-- `coordSwapCLE n j` preserves `TauCeti.symplecticBall n R`. -/
theorem mapsTo_coordSwapCLE_symplecticBall (n : ℕ) (j : Fin n) (R : ℝ) :
    Set.MapsTo (coordSwapCLE n j)
      (TauCeti.symplecticBall n R) (TauCeti.symplecticBall n R) := by
  intro x hx
  rw [TauCeti.mem_symplecticBall_iff] at hx ⊢
  simpa only [← real_inner_self_eq_norm_sq, coordSwapCLE_def,
    ContinuousLinearEquiv.prodCongr_apply, coordSwapFactor_inner] using hx

/-- `coordSwapCLE n j` maps `symplecticCylinderAt n j r` into
`TauCeti.symplecticCylinder n r`. -/
theorem mapsTo_coordSwapCLE_cylinderAt_cylinder (n : ℕ) [NeZero n] (j : Fin n) (r : ℝ) :
    Set.MapsTo (coordSwapCLE n j)
      (symplecticCylinderAt n j r) (TauCeti.symplecticCylinder n r) := by
  intro x hx
  rw [TauCeti.mem_symplecticCylinder_iff]
  rw [mem_symplecticCylinderAt_iff] at hx
  have h1 : (coordSwapCLE n j x).1 0 = x.1 j := by
    rw [coordSwapCLE_def, ContinuousLinearEquiv.prodCongr_apply, coordSwapFactor_apply,
      show (0 : Fin n) = ⟨0, j.pos⟩ from rfl, Equiv.swap_apply_left]
  have h2 : (coordSwapCLE n j x).2 0 = x.2 j := by
    rw [coordSwapCLE_def, ContinuousLinearEquiv.prodCongr_apply, coordSwapFactor_apply,
      show (0 : Fin n) = ⟨0, j.pos⟩ from rfl, Equiv.swap_apply_left]
  rwa [h1, h2]

/-- `coordSwapCLE n j` maps `TauCeti.symplecticCylinder n r` into
`symplecticCylinderAt n j r`. -/
theorem mapsTo_coordSwapCLE_cylinder_cylinderAt (n : ℕ) [NeZero n] (j : Fin n) (r : ℝ) :
    Set.MapsTo (coordSwapCLE n j)
      (TauCeti.symplecticCylinder n r) (symplecticCylinderAt n j r) := by
  intro x hx
  rw [mem_symplecticCylinderAt_iff]
  rw [TauCeti.mem_symplecticCylinder_iff] at hx
  have h1 : (coordSwapCLE n j x).1 j = x.1 0 := by simp [coordSwapCLE_def]
  have h2 : (coordSwapCLE n j x).2 j = x.2 0 := by simp [coordSwapCLE_def]
  rwa [h1, h2]

/-- Every normalized `TauCeti.SymplecticCapacity` evaluates to $\pi R^2$ on
`TauCeti.symplecticBall n R` ($R > 0$). -/
theorem symplecticCapacity_apply_symplecticBall {n : ℕ} [NeZero n]
    {c : TauCeti.SymplecticCapacity n} (hc : c.IsNormalized) {R : ℝ} (hR : 0 < R) :
    c (TauCeti.symplecticBall n R) = ENNReal.ofReal (Real.pi * R ^ 2) :=
  hc.apply_symplecticBall hR

/-- Every normalized `TauCeti.SymplecticCapacity` evaluates to $\pi r^2$ on
`symplecticCylinderAt n j r` ($r > 0$). -/
theorem symplecticCapacity_apply_symplecticCylinderAt {n : ℕ} [NeZero n]
    {c : TauCeti.SymplecticCapacity n} (hc : c.IsNormalized) (j : Fin n) {r : ℝ} (hr : 0 < r) :
    c (symplecticCylinderAt n j r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  have h1 : c (symplecticCylinderAt n j r) ≤ c (TauCeti.symplecticCylinder n r) :=
    c.mono (isOpen_symplecticCylinderAt n j r) (TauCeti.isOpen_symplecticCylinder n r)
      ⟨coordSwapCLE n j, TauCeti.SymplecticForm.IsSymplecticEmbeddingOn.of_linearEquiv
        (isSymplectomorphism_coordSwapCLE n j) (mapsTo_coordSwapCLE_cylinderAt_cylinder n j r)⟩
  have h2 : c (TauCeti.symplecticCylinder n r) ≤ c (symplecticCylinderAt n j r) :=
    c.mono (TauCeti.isOpen_symplecticCylinder n r) (isOpen_symplecticCylinderAt n j r)
      ⟨coordSwapCLE n j, TauCeti.SymplecticForm.IsSymplecticEmbeddingOn.of_linearEquiv
        (isSymplectomorphism_coordSwapCLE n j) (mapsTo_coordSwapCLE_cylinder_cylinderAt n j r)⟩
  exact (le_antisymm h1 h2).trans (hc.apply_symplecticCylinder hr)

/-- Conformality of a `TauCeti.SymplecticCapacity` for every nonzero real scalar $\lambda \ne 0$:
$c(\lambda U) = \lambda^2 c(U)$ on open sets $U$. -/
theorem symplecticCapacity_rescaling_ne_zero {n : ℕ} [NeZero n]
    (c : TauCeti.SymplecticCapacity n)
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {r : ℝ} (hr : r ≠ 0) :
    c (r • U) = ENNReal.ofReal (r ^ 2) * c U := by
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · have hsmul : r • U = (-r) • ((-1 : ℝ) • U) := by rw [smul_smul]; simp
    let negE : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ]
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := LinearEquiv.neg ℝ
    have hneg_symp :
        (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplectomorphism
          TauCeti.stdSymplecticForm negE := by
      rw [TauCeti.SymplecticForm.isSymplectomorphism_iff]
      intro u v; simp [negE, TauCeti.stdSymplecticForm_apply]; ring
    have hneg1 : c ((-1 : ℝ) • U) ≤ c U :=
      c.mono (hU.smul₀ (by norm_num)) hU
        ⟨negE, TauCeti.SymplecticForm.IsSymplecticEmbeddingOn.of_linearEquiv hneg_symp
          fun x hx ↦ by obtain ⟨y, hy, rfl⟩ := hx; simpa [negE, neg_smul] using hy⟩
    have hneg2 : c U ≤ c ((-1 : ℝ) • U) :=
      c.mono hU (hU.smul₀ (by norm_num))
        ⟨negE, TauCeti.SymplecticForm.IsSymplecticEmbeddingOn.of_linearEquiv hneg_symp
          fun x hx ↦ ⟨x, hx, by simp [negE]⟩⟩
    rw [hsmul, c.rescaling (-r) ((-1 : ℝ) • U) (hU.smul₀ (by norm_num)) (neg_pos.mpr hr_neg),
      le_antisymm hneg1 hneg2, neg_sq]
  · exact absurd rfl hr
  · exact c.rescaling r U hU hr_pos

/-- **Definition `cyl` (matrix representation of $Z_j(R)$)**: diagonal real symmetric matrix
$M_j = \mathrm{williamsonDiag}(i \mapsto \delta_{i, j} R^{-2})$. -/
def cylMatrix (n : ℕ) (j : Fin n) (R : ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.williamsonDiag (fun i ↦ if i = j then R⁻¹ ^ 2 else 0)

/-- Definitional unfolding of `cylMatrix`. -/
theorem cylMatrix_def (n : ℕ) (j : Fin n) (R : ℝ) :
    cylMatrix n j R = Matrix.williamsonDiag (fun i ↦ if i = j then R⁻¹ ^ 2 else 0) := by
  rw [cylMatrix]

/-- `cylMatrix n j R` is symmetric and positive semidefinite. -/
theorem cylMatrix_posSemidef (n : ℕ) (j : Fin n) (R : ℝ) :
    (cylMatrix n j R).PosSemidef := by
  rw [cylMatrix_def, Matrix.williamsonDiag_eq_diagonal_sumElim, Matrix.posSemidef_diagonal_iff]
  rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> positivity

/-- For $R \ne 0$, the kernel of `cylMatrix n j R` is the coordinate subspace
$\{x \mid x_j = 0 \land p_j = 0\}$. -/
theorem cylMatrix_ker_eq (n : ℕ) (j : Fin n) {R : ℝ} (hR : R ≠ 0) :
    (LinearMap.ker (cylMatrix n j R).mulVecLin : Set (Fin n ⊕ Fin n → ℝ)) =
      {x : Fin n ⊕ Fin n → ℝ | x (Sum.inl j) = 0 ∧ x (Sum.inr j) = 0} := by
  ext x; rw [SetLike.mem_coe, LinearMap.mem_ker, Set.mem_ofPred_eq]
  have hmul : (cylMatrix n j R).mulVecLin x = fun a : Fin n ⊕ Fin n ↦
      Sum.elim (fun i ↦ if i = j then R⁻¹ ^ 2 else 0)
        (fun i ↦ if i = j then R⁻¹ ^ 2 else 0) a * x a := by
    change cylMatrix n j R *ᵥ x = _; ext a
    rw [cylMatrix_def, Matrix.williamsonDiag_eq_diagonal_sumElim, Matrix.mulVec_diagonal]
  have hinv_ne : R⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hR)
  constructor
  · intro hx; rw [hmul] at hx
    have h1 := congrFun hx (Sum.inl j); have h2 := congrFun hx (Sum.inr j)
    simp only [Sum.elim_inl, Sum.elim_inr, ite_true, Pi.zero_apply, mul_eq_zero, hinv_ne,
      false_or] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; rw [hmul]
    ext (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply] <;>
      split_ifs with hij <;> simp [hij, h1, h2]

/-- The kernel of `cylMatrix n j R` ($R \ne 0$) is a symplectic subspace of dimension $2n - 2$. -/
theorem cylMatrix_ker_isSymplectic_and_finrank (n : ℕ) (j : Fin n) {R : ℝ} (hR : R ≠ 0) :
    (matrixSymplecticForm n).IsSymplectic (LinearMap.ker (cylMatrix n j R).mulVecLin) ∧
      Module.finrank ℝ (LinearMap.ker (cylMatrix n j R).mulVecLin) = 2 * n - 2 := by
  let K := LinearMap.ker (cylMatrix n j R).mulVecLin
  have hmem : ∀ x : Fin n ⊕ Fin n → ℝ,
      x ∈ K ↔ x (Sum.inl j) = 0 ∧ x (Sum.inr j) = 0 := fun x ↦ by
    rw [← SetLike.mem_coe (p := K), cylMatrix_ker_eq n j hR, Set.mem_ofPred_eq]
  have hsymp : (matrixSymplecticForm n).IsSymplectic K := by
    rw [TauCeti.SymplecticForm.isSymplectic_iff_disjoint, Submodule.disjoint_def]
    intro x hxK hxO; rw [(matrixSymplecticForm n).mem_orthogonal_iff'] at hxO
    ext (i | i)
    · by_cases hij : i = j
      · simp [hij, ((hmem x).1 hxK).1]
      · let y : Fin n ⊕ Fin n → ℝ := Sum.elim 0 (Pi.single i (1 : ℝ))
        have h0 := hxO y ((hmem y).2 ⟨by simp [y], by simp [y, Ne.symm hij]⟩)
        rw [matrixSymplecticForm_apply, symplecticJ_mulVec] at h0
        have he : (Sum.elim (Pi.single i (1 : ℝ)) (-0) : Fin n ⊕ Fin n → ℝ) =
            Pi.single (Sum.inl i) (1 : ℝ) := by ext (r | r) <;> simp [Pi.single_apply]
        rwa [he, dotProduct_single, mul_one] at h0
    · by_cases hij : i = j
      · simp [hij, ((hmem x).1 hxK).2]
      · let y : Fin n ⊕ Fin n → ℝ := Sum.elim (Pi.single i (1 : ℝ)) 0
        have h0 := hxO y ((hmem y).2 ⟨by simp [y, Ne.symm hij], by simp [y]⟩)
        rw [matrixSymplecticForm_apply, symplecticJ_mulVec] at h0
        have he : (Sum.elim (0 : Fin n → ℝ) (-Pi.single i (1 : ℝ)) : Fin n ⊕ Fin n → ℝ) =
            -Pi.single (Sum.inr i) (1 : ℝ) := by ext (r | r) <;> simp [Pi.single_apply]
        rwa [he, dotProduct_neg, dotProduct_single, mul_one, neg_eq_zero] at h0
  let e : K ≃ₗ[ℝ] ({i : Fin n // i ≠ j} ⊕ {i : Fin n // i ≠ j} → ℝ) :=
    { toFun := fun x ↦ Sum.elim (fun i ↦ x.1 (Sum.inl i.1)) (fun i ↦ x.1 (Sum.inr i.1))
      invFun := fun y ↦
        ⟨Sum.elim (fun i ↦ if h : i = j then 0 else y (Sum.inl ⟨i, h⟩))
          (fun i ↦ if h : i = j then 0 else y (Sum.inr ⟨i, h⟩)),
          (hmem _).2 ⟨by simp, by simp⟩⟩
      map_add' := fun _ _ ↦ by ext (i | i) <;> simp
      map_smul' := fun _ _ ↦ by ext (i | i) <;> simp
      left_inv := fun x ↦ by
        ext (i | i) <;> by_cases hij : i = j <;>
          simp [hij, ((hmem x.1).1 x.2).1, ((hmem x.1).1 x.2).2]
      right_inv := fun y ↦ by ext (i | i) <;> simp [i.2] }
  have hfin : Module.finrank ℝ K = 2 * n - 2 := by
    rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    have hn : 1 ≤ n := j.pos; omega
  exact ⟨hsymp, hfin⟩

/-- Quadratic form of `cylMatrix n j R`:
$\langle z, M_j z \rangle = R^{-2} (x_j^2 + p_j^2)$. -/
theorem cylMatrix_quadratic_eq (n : ℕ) (j : Fin n) (R : ℝ) (z : Fin n ⊕ Fin n → ℝ) :
    z ⬝ᵥ (cylMatrix n j R *ᵥ z) = R⁻¹ ^ 2 * (z (Sum.inl j) ^ 2 + z (Sum.inr j) ^ 2) := by
  simp_rw [cylMatrix_def, Matrix.williamsonDiag_eq_diagonal_sumElim, dotProduct,
    Matrix.mulVec_diagonal, Fintype.sum_sum_type]
  rw [Finset.sum_eq_single j, Finset.sum_eq_single j]
  · simp only [Sum.elim_inl, Sum.elim_inr, ite_true]; ring
  · intro i _ hi; simp [hi]
  · simp
  · intro i _ hi; simp [hi]
  · simp

/-- Open cylinder equivalence: for $R > 0$, $\langle x, M_j x \rangle < 1$ iff
$x \in Z_j^{2n}(R)$. -/
theorem cylMatrix_quadratic_lt_one_iff (n : ℕ) (j : Fin n) {R : ℝ} (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    stdCoordEquiv n x ⬝ᵥ (cylMatrix n j R *ᵥ stdCoordEquiv n x) < 1 ↔
      x ∈ symplecticCylinderAt n j R := by
  rw [cylMatrix_quadratic_eq, stdCoordEquiv_apply, Sum.elim_inl, Sum.elim_inr,
    mem_symplecticCylinderAt_iff_sq hR, inv_pow, inv_mul_lt_one₀ (sq_pos_of_pos hR)]

/-- Closed cylinder equivalence matching Definition `cyl`: for $R > 0$,
$\langle x, M_j x \rangle \le 1 \iff x_j^2 + p_j^2 \le R^2$. -/
theorem cylMatrix_quadratic_le_one_iff (n : ℕ) (j : Fin n) {R : ℝ} (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    stdCoordEquiv n x ⬝ᵥ (cylMatrix n j R *ᵥ stdCoordEquiv n x) ≤ 1 ↔
      (x.1 j) ^ 2 + (x.2 j) ^ 2 ≤ R ^ 2 := by
  rw [cylMatrix_quadratic_eq, stdCoordEquiv_apply, Sum.elim_inl, Sum.elim_inr,
    inv_pow, inv_mul_le_one₀ (sq_pos_of_pos hR)]

/-- **Definition `ell` (matrix representation of $B(R)$)**: diagonal real positive-definite
matrix $\tilde{M} = R^{-2} I_{2n}$. -/
def ellMatrix (n : ℕ) (R : ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.williamsonDiag (fun _ ↦ R⁻¹ ^ 2)

/-- Definitional unfolding of `ellMatrix`. -/
theorem ellMatrix_def (n : ℕ) (R : ℝ) :
    ellMatrix n R = Matrix.williamsonDiag (fun _ ↦ R⁻¹ ^ 2) := by
  rw [ellMatrix]

/-- For $R \ne 0$, `ellMatrix n R` is positive definite. -/
theorem ellMatrix_posDef (n : ℕ) {R : ℝ} (hR : R ≠ 0) : (ellMatrix n R).PosDef := by
  rw [ellMatrix_def, Matrix.posDef_williamsonDiag_iff]
  exact fun _ ↦ sq_pos_of_ne_zero (inv_ne_zero hR)

/-- Quadratic form of `ellMatrix n R`:
$\langle z, \tilde{M} z \rangle = R^{-2} \sum_i (x_i^2 + p_i^2)$. -/
theorem ellMatrix_quadratic_eq (n : ℕ) (R : ℝ) (z : Fin n ⊕ Fin n → ℝ) :
    z ⬝ᵥ (ellMatrix n R *ᵥ z) =
      R⁻¹ ^ 2 * ∑ i : Fin n, (z (Sum.inl i) ^ 2 + z (Sum.inr i) ^ 2) := by
  simp_rw [ellMatrix_def, Matrix.williamsonDiag_eq_diagonal_sumElim, dotProduct,
    Matrix.mulVec_diagonal, Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Sum.elim_inl, Sum.elim_inr]; ring

private lemma sum_sq_stdCoordEquiv (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, (stdCoordEquiv n x (Sum.inl i) ^ 2 + stdCoordEquiv n x (Sum.inr i) ^ 2)) =
      ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
  rw [stdCoordEquiv_apply, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]

/-- Open ball equivalence: for $R > 0$, $\langle x, \tilde{M} x \rangle < 1$ iff
$x \in B^{2n}(R)$. -/
theorem ellMatrix_quadratic_lt_one_iff (n : ℕ) {R : ℝ} (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    stdCoordEquiv n x ⬝ᵥ (ellMatrix n R *ᵥ stdCoordEquiv n x) < 1 ↔
      x ∈ TauCeti.symplecticBall n R := by
  rw [ellMatrix_quadratic_eq, TauCeti.mem_symplecticBall_iff_sq hR, sum_sq_stdCoordEquiv, inv_pow,
    inv_mul_lt_one₀ (sq_pos_of_pos hR)]

/-- Closed ball equivalence matching Definition `ell`: for $R > 0$,
$\langle x, \tilde{M} x \rangle \le 1 \iff \|x_1\|^2 + \|x_2\|^2 \le R^2$. -/
theorem ellMatrix_quadratic_le_one_iff (n : ℕ) {R : ℝ} (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    stdCoordEquiv n x ⬝ᵥ (ellMatrix n R *ᵥ stdCoordEquiv n x) ≤ 1 ↔
      ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 ≤ R ^ 2 := by
  rw [ellMatrix_quadratic_eq, sum_sq_stdCoordEquiv, inv_pow, inv_mul_le_one₀ (sq_pos_of_pos hR)]

/-- `Matrix.symplecticJ n * cylMatrix n j R` commutes with
`Matrix.symplecticJ n * ellMatrix n R`. -/
theorem commute_symplecticJ_cylMatrix_ellMatrix (n : ℕ) (j : Fin n) (R : ℝ) :
    Commute (Matrix.symplecticJ n * cylMatrix n j R)
      (Matrix.symplecticJ n * ellMatrix n R) := by
  have hc1 : Commute (Matrix.symplecticJ n) (cylMatrix n j R) :=
    (Matrix.commute_williamsonDiag_symplecticJ _).symm
  have hc2 : Commute (Matrix.symplecticJ n) (ellMatrix n R) :=
    (Matrix.commute_williamsonDiag_symplecticJ _).symm
  have hdiag : Commute (cylMatrix n j R) (ellMatrix n R) := by
    rw [Commute, SemiconjBy, cylMatrix_def, ellMatrix_def, Matrix.williamsonDiag_mul,
      Matrix.williamsonDiag_mul]
    congr 1; ext i; ring
  rw [Commute, SemiconjBy]
  calc Matrix.symplecticJ n * cylMatrix n j R * (Matrix.symplecticJ n * ellMatrix n R)
      = Matrix.symplecticJ n * (cylMatrix n j R * Matrix.symplecticJ n) * ellMatrix n R := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.symplecticJ n * (Matrix.symplecticJ n * cylMatrix n j R) * ellMatrix n R := by
          rw [← hc1.eq]
    _ = (Matrix.symplecticJ n * Matrix.symplecticJ n) * (cylMatrix n j R * ellMatrix n R) := by
          simp only [Matrix.mul_assoc]
    _ = (Matrix.symplecticJ n * Matrix.symplecticJ n) * (ellMatrix n R * cylMatrix n j R) := by
          rw [hdiag.eq]
    _ = Matrix.symplecticJ n * (Matrix.symplecticJ n * ellMatrix n R) * cylMatrix n j R := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.symplecticJ n * (ellMatrix n R * Matrix.symplecticJ n) * cylMatrix n j R := by
          rw [hc2.eq]
    _ = Matrix.symplecticJ n * ellMatrix n R * (Matrix.symplecticJ n * cylMatrix n j R) := by
          simp only [Matrix.mul_assoc]

/-- Extension of the cylinder quadratic form to the ball quadratic form off the transverse
coordinates $i \ne j$. -/
theorem ellMatrix_eq_cylMatrix_add_constraints (n : ℕ) (j : Fin n) (R : ℝ)
    (x : Fin n ⊕ Fin n → ℝ) :
    x ⬝ᵥ (ellMatrix n R *ᵥ x) =
      x ⬝ᵥ (cylMatrix n j R *ᵥ x) +
        R⁻¹ ^ 2 * ∑ i ∈ Finset.univ.erase j, (x (Sum.inl i) ^ 2 + x (Sum.inr i) ^ 2) := by
  rw [ellMatrix_quadratic_eq, cylMatrix_quadratic_eq, ← mul_add]; congr 1
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun i : Fin n ↦ x (Sum.inl i) ^ 2 + x (Sum.inr i) ^ 2) (Finset.mem_univ j)
  linarith

/-- Literal inequality disproof (`main.tex` L780): the chained inequality $2 \le \alpha \le 0$ has
no real solution. -/
theorem gromov_chained_ineq_false : ¬ (∃ α : ℝ, 2 ≤ α ∧ α ≤ 0) := by
  rintro ⟨α, h2, h0⟩; linarith

/-- General-coordinate Gromov non-squeezing: any symplectic embedding of `symplecticBall n R`
into `symplecticCylinderAt n j r` ($R, r > 0$) satisfies $R \le r$. -/
theorem gromov_nonSqueezing_at {n : ℕ} (j : Fin n) {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    {f : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hf : (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn
      (TauCeti.symplecticBall n R) (symplecticCylinderAt n j r) f) :
    R ≤ r := by
  have : NeZero n := ⟨j.pos.ne'⟩
  have hswap : (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn
      (symplecticCylinderAt n j r) (TauCeti.symplecticCylinder n r) (coordSwapCLE n j) :=
    TauCeti.SymplecticForm.IsSymplecticEmbeddingOn.of_linearEquiv
      (isSymplectomorphism_coordSwapCLE n j) (mapsTo_coordSwapCLE_cylinderAt_cylinder n j r)
  exact TauCeti.gromov_nonSqueezing hR hr
    (hswap.comp (TauCeti.isOpen_symplecticBall n R) (isOpen_symplecticCylinderAt n j r) hf)

/-- **Repaired Gromov constraint disjunction (`main.tex` L780)**: if $B^{2n}(R)$ embeds
symplectically into $Z_j^{2n}(R \sqrt{|1 - \alpha|})$ for $R > 0$, then
$R \le R \sqrt{|1 - \alpha|}$ and hence $\alpha \le 0 \lor 2 \le \alpha$. -/
theorem gromov_constraint_disjunction {n : ℕ} (j : Fin n) {R α : ℝ} (hR : 0 < R)
    {f : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hf : (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn
      (TauCeti.symplecticBall n R) (symplecticCylinderAt n j (R * √|1 - α|)) f) :
    R ≤ R * √|1 - α| ∧ (α ≤ 0 ∨ 2 ≤ α) := by
  by_cases hα : 1 - α = 0
  · exfalso
    have hf0 := (TauCeti.SymplecticForm.isSymplecticEmbeddingOn_iff.mp hf).2.1
      (TauCeti.zero_mem_symplecticBall hR)
    rw [hα, abs_zero, Real.sqrt_zero, mul_zero,
      symplecticCylinderAt_eq_empty_of_nonpos n j le_rfl] at hf0
    exact hf0
  · have hr : 0 < R * √|1 - α| := mul_pos hR (Real.sqrt_pos.mpr (abs_pos.mpr hα))
    have hRr : R ≤ R * √|1 - α| := gromov_nonSqueezing_at j hR hr hf
    have h1 : 1 ≤ √|1 - α| := by nlinarith
    have hsq : 1 ≤ |1 - α| := by
      have := sq_le_sq' (by linarith) h1; rwa [one_pow, Real.sq_sqrt (abs_nonneg _)] at this
    rcases le_abs.mp hsq with hle | hge
    · exact ⟨hRr, Or.inl (by linarith)⟩
    · exact ⟨hRr, Or.inr (by linarith)⟩

/-- **Gromov hypersurface characterization**: when $\alpha \ge 0$ (e.g.,
$\alpha = \sum_l C_{ll} \chi_l^2$ with $C_{ll} > 0$), a symplectic embedding
$B^{2n}(R) \to Z_j^{2n}(R \sqrt{|1 - \alpha|})$ forces either $\alpha = 0$ (the constraint
surface $\Gamma$) or $2 \le \alpha$ (bounded by the Gromov hypersurface $\alpha = 2$). -/
theorem gromov_hypersurface_characterization {n : ℕ} (j : Fin n) {R α : ℝ} (hR : 0 < R)
    (hα : 0 ≤ α)
    {f : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hf : (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn
      (TauCeti.symplecticBall n R) (symplecticCylinderAt n j (R * √|1 - α|)) f) :
    α = 0 ∨ 2 ≤ α := by
  rcases (gromov_constraint_disjunction j hR hf).2 with hle | hge
  · exact Or.inl (le_antisymm hle hα)
  · exact Or.inr hge

/-- Sharpness at the Gromov hypersurface $\alpha = 2$: the identity map is a symplectic embedding
$B^{2n}(R) \to Z_j^{2n}(R \sqrt{|1 - 2|}) = Z_j^{2n}(R)$, whereas no such embedding exists for
$0 < \alpha < 2$. -/
theorem gromov_hypersurface_sharpness {n : ℕ} (j : Fin n) {R : ℝ} (hR : 0 < R) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn
        (TauCeti.symplecticBall n R) (symplecticCylinderAt n j (R * √|1 - 2|)) id ∧
      ∀ α : ℝ, 0 < α → α < 2 →
        ¬ ∃ f, (TauCeti.stdSymplecticForm
          (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn
          (TauCeti.symplecticBall n R) (symplecticCylinderAt n j (R * √|1 - α|)) f := by
  have : NeZero n := ⟨j.pos.ne'⟩
  refine ⟨?_, ?_⟩
  · rw [show R * √|1 - (2 : ℝ)| = R by norm_num]
    refine TauCeti.SymplecticForm.IsSymplecticEmbeddingOn.id.mono_right fun x hx ↦ ?_
    have hsub := TauCeti.symplecticBall_subset_symplecticCylinder_of_le (n := n) (le_refl R)
    simpa [coordSwapCLE_def] using
      mapsTo_coordSwapCLE_cylinder_cylinderAt n j R
        (hsub (mapsTo_coordSwapCLE_symplecticBall n j R hx))
  · intro α hα0 hα2 ⟨f, hf⟩
    rcases gromov_hypersurface_characterization j hR hα0.le hf with rfl | h2
    · exact hα0.ne' rfl
    · linarith

end SymplecticCapacitiesAndGromov

/-! ### 5. Appendix 6.2: Explicit Symplectic Eigenvalue Computations -/

section ExamplesAppendix

/-- Explicit $2 \times 2$ matrix $Q_2 = \begin{bmatrix} 5 & 3 \\ 3 & 2 \end{bmatrix}$ from
Appendix 6.2 (i), indexed by `Fin 1 ⊕ Fin 1`. -/
def ex2Q : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks (Matrix.of ![![5]]) (Matrix.of ![![3]])
    (Matrix.of ![![3]]) (Matrix.of ![![2]])

/-- Definitional unfolding of `ex2Q`. -/
theorem ex2Q_def :
    ex2Q = Matrix.fromBlocks (Matrix.of ![![5]]) (Matrix.of ![![3]])
      (Matrix.of ![![3]]) (Matrix.of ![![2]]) := by
  rw [ex2Q]

/-- Positive definiteness of `ex2Q`. -/
theorem example_2x2_posDef : ex2Q.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun z hz ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [ex2Q_def]
  · have hquad : star z ⬝ᵥ ex2Q *ᵥ z =
        (1 / 2 : ℝ) * z (Sum.inl 0) ^ 2 +
          2 * (z (Sum.inr 0) + (3 / 2 : ℝ) * z (Sum.inl 0)) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_one,
        ex2Q_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.cons_val_zero]
      ring
    rw [hquad]
    by_cases hx : z (Sum.inl 0) = 0
    · have hy : z (Sum.inr 0) ≠ 0 := fun hy ↦ hz (funext fun x ↦ by
        rcases x with i | i <;> fin_cases i <;> [exact hx; exact hy])
      rw [hx, zero_pow two_ne_zero, mul_zero, zero_add, mul_zero, add_zero]
      exact mul_pos two_pos (sq_pos_of_ne_zero hy)
    · exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) (sq_pos_of_ne_zero hx))
        (by positivity)

/-- Explicit formula for $J_2 Q_2 = \begin{bmatrix} 3 & 2 \\ -5 & -3 \end{bmatrix}$. -/
theorem example_2x2_symplecticJ_mul :
    Matrix.symplecticJ 1 * ex2Q =
      Matrix.fromBlocks (Matrix.of ![![3]]) (Matrix.of ![![2]])
        (Matrix.of ![![-5]]) (Matrix.of ![![-3]]) := by
  rw [ex2Q_def, Matrix.symplecticJ_def, Matrix.fromBlocks_multiply]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp

/-- Characteristic polynomial $\chi_{J_2 Q_2}(X) = X^2 + 1$, spectrum $\{\pm i\}$, and
symplectic eigenvalue $1$ for `ex2Q`. -/
theorem example_2x2_symplecticEigenvalues :
    (Matrix.symplecticJ 1 * ex2Q).charpoly = Polynomial.X ^ 2 + 1 ∧
      spectrum ℂ ((Matrix.symplecticJ 1 * ex2Q).map Complex.ofReal) = {Complex.I, -Complex.I} ∧
      example_2x2_posDef.symplecticEigenvalues 0 = 1 := by
  have hchar : (Matrix.symplecticJ 1 * ex2Q).charpoly = Polynomial.X ^ 2 + 1 := by
    rw [example_2x2_symplecticJ_mul, Matrix.charpoly, Matrix.charmatrix_fromBlocks]
    have hcomm : Commute (-(Matrix.of ![![(-5 : ℝ)]]).map Polynomial.C)
        (Matrix.of ![![(-3 : ℝ)]]).charmatrix := by
      ext i j : 2; fin_cases i; fin_cases j; simp [Matrix.mul_apply]; ring
    rw [Matrix.det_fromBlocks_of_commute_bottom hcomm]
    simp only [Matrix.det_unique, Fin.default_eq_zero, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_one, Matrix.charmatrix_apply_eq, Matrix.neg_apply, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val_zero, map_neg, map_ofNat]
    ring
  have hcharC : ((Matrix.symplecticJ 1 * ex2Q).map Complex.ofReal).charpoly =
      Polynomial.X ^ 2 + 1 := by
    change ((Matrix.symplecticJ 1 * ex2Q).map Complex.ofRealHom).charpoly = _
    rw [Matrix.charpoly_map, hchar]; simp
  have hspec : spectrum ℂ ((Matrix.symplecticJ 1 * ex2Q).map Complex.ofReal) =
      {Complex.I, -Complex.I} := by
    ext μ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hcharC, Polynomial.IsRoot.def,
      Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [show μ ^ 2 + 1 = (μ - Complex.I) * (μ + Complex.I) by
        rw [show (μ - Complex.I) * (μ + Complex.I) = μ ^ 2 - Complex.I ^ 2 by ring, Complex.I_sq]
        ring,
      mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  have hdet_ex2Q : ex2Q.det = 1 := by
    rw [ex2Q_def]
    have hcomm : Commute (Matrix.of ![![(3 : ℝ)]]) (Matrix.of ![![(2 : ℝ)]]) := by
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]; ring
    rw [Matrix.det_fromBlocks_of_commute_bottom hcomm]
    simp; norm_num
  have heig_sq : example_2x2_posDef.symplecticEigenvalues 0 ^ 2 = 1 := by
    have hd := example_2x2_posDef.det_eq_prod_symplecticEigenvalues_sq
    rw [hdet_ex2Q, Fin.prod_univ_one] at hd; exact hd.symm
  have hpos := example_2x2_posDef.symplecticEigenvalues_pos 0
  exact ⟨hchar, hspec, by nlinarith⟩

/-- Explicit $4 \times 4$ block-diagonal matrix
$Q_4 = \mathrm{diag}(\mathrm{diag}(6, 3), \begin{bmatrix} 3 & -1 \\ -1 & 1 \end{bmatrix})$
from Appendix 6.2 (ii), indexed by `Fin 2 ⊕ Fin 2`. -/
def ex4Q : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal ![6, 3]) 0 0 (Matrix.of ![![3, -1], ![-1, 1]])

/-- Definitional unfolding of `ex4Q`. -/
theorem ex4Q_def :
    ex4Q = Matrix.fromBlocks (Matrix.diagonal ![6, 3]) 0 0
      (Matrix.of ![![3, -1], ![-1, 1]]) := by
  rw [ex4Q]

/-- Positive definiteness of `ex4Q`. -/
theorem example_4x4_posDef : ex4Q.PosDef := by
  rw [ex4Q_def]
  have hX : (Matrix.diagonal ![6, 3] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hY : (Matrix.of ![![(3 : ℝ), -1], ![-1, 1]]).PosDef := by
    have hsym : (Matrix.of ![![(3 : ℝ), -1], ![-1, 1]]).IsSymm := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [(Matrix.isHermitian_iff_isSymm.mpr hsym).posDef_fin_two_iff_trace_pos_and_det_pos]
    simp [Matrix.trace_fin_two, Matrix.det_fin_two]; norm_num
  exact hX.fromBlocks_zero hY

/-- Explicit formula for $J_4 Q_4$. -/
theorem example_4x4_symplecticJ_mul :
    Matrix.symplecticJ 2 * ex4Q =
      Matrix.fromBlocks 0 (Matrix.of ![![3, -1], ![-1, 1]])
        (-Matrix.diagonal ![6, 3]) 0 := by
  rw [ex4Q_def, Matrix.symplecticJ_def, Matrix.fromBlocks_multiply]; simp

/-- Characteristic polynomial $\chi_{J_4 Q_4}(X) = X^4 + 21 X^2 + 36$, complex eigenvalues
$\pm i \sqrt{\frac{3}{2}(7 \pm \sqrt{33})}$, and symplectic eigenvalues
$\sqrt{\frac{3}{2}(7 - \sqrt{33})}, \sqrt{\frac{3}{2}(7 + \sqrt{33})}$ for `ex4Q`. -/
theorem example_4x4_symplecticEigenvalues :
    (Matrix.symplecticJ 2 * ex4Q).charpoly =
        Polynomial.X ^ 4 + 21 * Polynomial.X ^ 2 + 36 ∧
      spectrum ℂ ((Matrix.symplecticJ 2 * ex4Q).map Complex.ofReal) =
        {Complex.I * (√((3 / 2 : ℝ) * (7 + √33)) : ℂ),
          -Complex.I * (√((3 / 2 : ℝ) * (7 + √33)) : ℂ),
          Complex.I * (√((3 / 2 : ℝ) * (7 - √33)) : ℂ),
          -Complex.I * (√((3 / 2 : ℝ) * (7 - √33)) : ℂ)} ∧
      example_4x4_posDef.symplecticEigenvalues 0 = √((3 / 2 : ℝ) * (7 - √33)) ∧
      example_4x4_posDef.symplecticEigenvalues 1 = √((3 / 2 : ℝ) * (7 + √33)) := by
  let Xmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![6, 3]
  let Ymat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, -1], ![-1, 1]]
  have hchar : (Matrix.symplecticJ 2 * ex4Q).charpoly =
      Polynomial.X ^ 4 + 21 * Polynomial.X ^ 2 + 36 := by
    rw [example_4x4_symplecticJ_mul]
    change (Matrix.fromBlocks 0 Ymat (-Xmat) 0).charpoly = _
    rw [Matrix.charpoly, Matrix.charmatrix_fromBlocks, Matrix.charmatrix_zero,
      Matrix.map_neg _ (map_neg Polynomial.C), neg_neg]
    have hcomm : Commute (Xmat.map Polynomial.C) (Matrix.scalar (Fin 2) Polynomial.X) :=
      (Matrix.scalar_commute Polynomial.X (fun _ ↦ Polynomial.commute_X _) _).symm
    rw [Matrix.det_fromBlocks_of_commute_bottom hcomm]
    have hred : Matrix.scalar (Fin 2) Polynomial.X * Matrix.scalar (Fin 2) Polynomial.X -
        (-Ymat.map Polynomial.C) * Xmat.map Polynomial.C =
        Matrix.of ![![Polynomial.X ^ 2 + 18, -3], ![-6, Polynomial.X ^ 2 + 3]] := by
      funext i j; fin_cases i <;> fin_cases j <;>
        simp [Xmat, Ymat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply,
          map_neg, map_one, map_ofNat] <;> ring
    rw [hred, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hcharC : ((Matrix.symplecticJ 2 * ex4Q).map Complex.ofReal).charpoly =
      Polynomial.X ^ 4 + 21 * Polynomial.X ^ 2 + 36 := by
    change ((Matrix.symplecticJ 2 * ex4Q).map Complex.ofRealHom).charpoly = _
    rw [Matrix.charpoly_map, hchar]; simp
  let r₀ : ℝ := √((3 / 2 : ℝ) * (7 - √33))
  let r₁ : ℝ := √((3 / 2 : ℝ) * (7 + √33))
  have h33_sq : √33 ^ 2 = (33 : ℝ) := Real.sq_sqrt (by norm_num)
  have h33_lt : √33 < 7 := by nlinarith [Real.sqrt_nonneg 33]
  have hr₀_sq : r₀ ^ 2 = (3 / 2 : ℝ) * (7 - √33) := Real.sq_sqrt (by nlinarith)
  have hr₁_sq : r₁ ^ 2 = (3 / 2 : ℝ) * (7 + √33) := Real.sq_sqrt (by positivity)
  have hsum_r : r₀ ^ 2 + r₁ ^ 2 = 21 := by rw [hr₀_sq, hr₁_sq]; ring
  have hprod_r : r₀ ^ 2 * r₁ ^ 2 = 36 := by rw [hr₀_sq, hr₁_sq]; nlinarith [h33_sq]
  have hspec : spectrum ℂ ((Matrix.symplecticJ 2 * ex4Q).map Complex.ofReal) =
      {Complex.I * (r₁ : ℂ), -Complex.I * (r₁ : ℂ),
        Complex.I * (r₀ : ℂ), -Complex.I * (r₀ : ℂ)} := by
    ext μ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hcharC, Polynomial.IsRoot.def,
      Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_ofNat]
    have hsumC : (r₀ : ℂ) ^ 2 + (r₁ : ℂ) ^ 2 = 21 := by exact_mod_cast hsum_r
    have hprodC : (r₀ : ℂ) ^ 2 * (r₁ : ℂ) ^ 2 = 36 := by exact_mod_cast hprod_r
    have hpoly_eq : μ ^ 4 + 21 * μ ^ 2 + 36 =
        (μ - Complex.I * (r₁ : ℂ)) * (μ + Complex.I * (r₁ : ℂ)) *
          ((μ - Complex.I * (r₀ : ℂ)) * (μ + Complex.I * (r₀ : ℂ))) := by
      calc μ ^ 4 + 21 * μ ^ 2 + 36
          = μ ^ 4 + ((r₀ : ℂ) ^ 2 + (r₁ : ℂ) ^ 2) * μ ^ 2 + (r₀ : ℂ) ^ 2 * (r₁ : ℂ) ^ 2 := by
              rw [hsumC, hprodC]
        _ = (μ ^ 2 - Complex.I ^ 2 * (r₁ : ℂ) ^ 2) * (μ ^ 2 - Complex.I ^ 2 * (r₀ : ℂ) ^ 2) := by
              rw [Complex.I_sq]; ring
        _ = _ := by ring
    rw [hpoly_eq]; simp [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]
  have hQ_eq : ex4Q = Matrix.fromBlocks Xmat 0 0 Ymat := by rw [ex4Q_def]
  have hpos' : (Matrix.fromBlocks Xmat 0 0 Ymat).PosDef := hQ_eq ▸ example_4x4_posDef
  have hcongr := Matrix.PosDef.symplecticEigenvalues_congr hQ_eq example_4x4_posDef hpos'
  have hsum_eig := hpos'.sum_symplecticEigenvalues_sq_fromBlocks_zero
  have hprod_eig := hpos'.prod_symplecticEigenvalues_sq_fromBlocks_zero
  rw [Fin.sum_univ_two, ← hcongr] at hsum_eig
  rw [Fin.prod_univ_two, ← hcongr] at hprod_eig
  have htrXY : (Xmat * Ymat).trace = 21 := by
    simp [Xmat, Ymat, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hdetXY : Xmat.det * Ymat.det = 36 := by simp [Xmat, Ymat, Matrix.det_fin_two]; norm_num
  rw [htrXY] at hsum_eig; rw [hdetXY] at hprod_eig
  let d₀ := example_4x4_posDef.symplecticEigenvalues 0
  let d₁ := example_4x4_posDef.symplecticEigenvalues 1
  have hmono : d₀ ≤ d₁ := example_4x4_posDef.symplecticEigenvalues_mono (by decide)
  have hd₀_pos : 0 < d₀ := example_4x4_posDef.symplecticEigenvalues_pos 0
  have hd₁_pos : 0 < d₁ := example_4x4_posDef.symplecticEigenvalues_pos 1
  have hdiff_sq : (d₁ ^ 2 - d₀ ^ 2) ^ 2 = (3 * √33) ^ 2 := by
    calc (d₁ ^ 2 - d₀ ^ 2) ^ 2 = (d₀ ^ 2 + d₁ ^ 2) ^ 2 - 4 * (d₀ ^ 2 * d₁ ^ 2) := by ring
      _ = 21 ^ 2 - 4 * 36 := by rw [hsum_eig, hprod_eig]
      _ = (3 * √33) ^ 2 := by rw [mul_pow, h33_sq]; norm_num
  have hdiff : d₁ ^ 2 - d₀ ^ 2 = 3 * √33 :=
    (sq_eq_sq₀ (by nlinarith [hmono, hd₀_pos.le]) (by positivity)).mp hdiff_sq
  have hd₀ : d₀ = r₀ := (sq_eq_sq₀ hd₀_pos.le (Real.sqrt_nonneg _)).mp (by rw [hr₀_sq]; linarith)
  have hd₁ : d₁ = r₁ := (sq_eq_sq₀ hd₁_pos.le (Real.sqrt_nonneg _)).mp (by rw [hr₁_sq]; linarith)
  exact ⟨hchar, hspec, hd₀, hd₁⟩

end ExamplesAppendix

end Papers.arxiv_2308_00601
