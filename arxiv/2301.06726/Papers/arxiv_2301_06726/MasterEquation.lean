module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kotaro Sakuraba, Wataru Kurebayashi, Masato Hisakado, Shintaro Mori,
"Self-exciting negative binomial distribution process and critical properties of intensity
distribution", arXiv:2301.06726v2 (20230501.v2.2.tex), https://arxiv.org/abs/2301.06726.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Analysis.FunctionalEquation.ConeHom
public import Papers.arxiv_2301_06726.DoubleExponential
public import Papers.arxiv_2301_06726.Model
public import Papers.arxiv_2301_06726.TrajectorySDE

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Marked Hawkes Master Equation and Laplace Representation

This module formalizes the Section 3 generator, state-space master equation, and `K`-dimensional
Laplace PDE of Sakuraba, Kurebayashi, Hisakado, and Mori (`arXiv:2301.06726v2`,
`20230501.v2.2.tex`), using standard Lean axioms, and re-exports the trajectory SDE declarations
from `Papers.«arxiv-2301.06726».TrajectorySDE`. It also proves the `C¹` regularity, positivity,
and stationary Laplace PDE bridge connecting `densityLaplace` and `hawkesMasterOp` to the
Lagrange--Charpit characteristic analysis.

## Main declarations

- **Master equation & K-dim Laplace PDE (`\eqref{master}`, `\eqref{laplace:z}`,
  `\eqref{laplace:master}`, `\eqref{laplace:nu}`)**:
  `HawkesNBD.orthantNonneg`, `HawkesNBD.orthantPos`, `HawkesNBD.multiLaplace`,
  `HawkesNBD.intensityLaplace`, `HawkesNBD.intensityLaplace_map_totalIntensity`,
  `HawkesNBD.integrable_exp_neg_dotProduct`, `HawkesNBD.integrable_coord_mul_exp_neg_dotProduct`,
  `HawkesNBD.hasDerivAt_multiLaplace_update`, `HawkesNBD.hawkesGenerator`,
  `HawkesNBD.integral_hawkesGenerator_exp_neg_dotProduct`, `HawkesNBD.densityLaplace`,
  `HawkesNBD.densityLaplace_eq_multiLaplace`, `HawkesNBD.hasDerivAt_densityLaplace_update`,
  `HawkesNBD.hawkesMasterOp`, `HawkesNBD.integral_exp_neg_dotProduct_hawkesMasterOp`,
  `HawkesNBD.hawkesLaplaceMasterLiteral`, `HawkesNBD.hawkesLaplaceMasterLiteral_eq`,
  `HawkesNBD.laplaceMaster_literal_operator_order_counterexample`,
  `HawkesNBD.contDiffOn_densityLaplace_orthantPos`, `HawkesNBD.densityLaplace_pos_of_nonneg`,
  `HawkesNBD.densityLaplace_steadyState_pde`.

## Source correspondence

- `20230501.v2.2.tex` (Section 3, lines 466--497):
  `\eqref{master}`, `\eqref{laplace:z}`, `\eqref{laplace:master}`, and `\eqref{laplace:nu}`.

## Formalization Notes

- `\eqref{laplace:master}` (`20230501.v2.2.tex`, line 490; repeated for $K = 1$ at line 504 with
  $\lambda_0$ for $\nu_0$ and $nk$ for $nm$) prints $(\nu_0 - \sum_{k=1}^K \partial_{s_k})$ to the
  left of $(\mathrm{e}^{-\boldsymbol{h}\cdot \boldsymbol{s}} - 1)\tilde{P}_t(\boldsymbol{s})$ rather
  than $(\mathrm{e}^{-\boldsymbol{h}\cdot \boldsymbol{s}} - 1)(\nu_0 - \sum_{k=1}^K
  \partial_{s_k})\tilde{P}_t(\boldsymbol{s})$. Formalized in the commuted order in
  `integral_exp_neg_dotProduct_hawkesMasterOp` and disproved in the literal order by
  `hawkesLaplaceMasterLiteral_eq` and `laplaceMaster_literal_operator_order_counterexample`; see
  `Papers/arxiv-2301.06726/README.md`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_06726.HawkesNBD

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal MeasureTheory NNReal Topology

/-! ### Generator, master equation, and K-dimensional Laplace PDE -/

section MasterAndLaplace

/-- Closed nonnegative orthant `[0, ∞)^K` in `Fin K → ℝ`. -/
abbrev orthantNonneg (K : ℕ) : Set (Fin K → ℝ) := Real.posOrthant (Fin K)

/-- Open positive orthant `(0, ∞)^K` in `Fin K → ℝ`. -/
abbrev orthantPos (K : ℕ) : Set (Fin K → ℝ) := Real.openPosOrthant (Fin K)

/-- Definitional unfolding of `HawkesNBD.orthantNonneg`. -/
theorem orthantNonneg_def (K : ℕ) : orthantNonneg K = {z | ∀ k, 0 ≤ z k} := rfl

/-- Definitional unfolding of `HawkesNBD.orthantPos`. -/
theorem orthantPos_def (K : ℕ) : orthantPos K = {z | ∀ k, 0 < z k} := rfl

/-- Membership characterization for `HawkesNBD.orthantNonneg`. -/
theorem mem_orthantNonneg_iff {K : ℕ} {z : Fin K → ℝ} : z ∈ orthantNonneg K ↔ ∀ k, 0 ≤ z k :=
  Iff.rfl

/-- Membership characterization for `HawkesNBD.orthantPos`. -/
theorem mem_orthantPos_iff {K : ℕ} {z : Fin K → ℝ} : z ∈ orthantPos K ↔ ∀ k, 0 < z k := Iff.rfl

private lemma orthantPos_eq_pi (K : ℕ) :
    orthantPos K = Set.univ.pi fun _ : Fin K ↦ Set.Ioi (0 : ℝ) := by
  ext z; simp only [mem_orthantPos_iff, Set.mem_pi, Set.mem_univ, Set.mem_Ioi, forall_true_left]

private lemma orthantNonneg_eq_pi (K : ℕ) :
    orthantNonneg K = Set.univ.pi fun _ : Fin K ↦ Set.Ici (0 : ℝ) := by
  ext z; simp only [mem_orthantNonneg_iff, Set.mem_pi, Set.mem_univ, Set.mem_Ici, forall_true_left]

/-- The open positive orthant `orthantPos K` is open in `Fin K → ℝ`. -/
theorem isOpen_orthantPos (K : ℕ) : IsOpen (orthantPos K) := by
  rw [orthantPos_eq_pi]; exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi

/-- Measurability of `orthantPos K`. -/
theorem measurableSet_orthantPos (K : ℕ) : MeasurableSet (orthantPos K) :=
  (isOpen_orthantPos K).measurableSet

/-- Measurability of `orthantNonneg K`. -/
theorem measurableSet_orthantNonneg (K : ℕ) : MeasurableSet (orthantNonneg K) := by
  rw [orthantNonneg_eq_pi]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici

private lemma orthantPos_ae_eq_orthantNonneg (K : ℕ) : orthantPos K =ᵐ[volume] orthantNonneg K := by
  rw [orthantPos_eq_pi, orthantNonneg_eq_pi]
  exact Measure.pi_Ioi_ae_eq_pi_Ici (μ := fun _ : Fin K ↦ volume)

/-- `K`-dimensional Laplace transform `\eqref{laplace:z}` of a measure `μ` on `Fin K → ℝ`. -/
def multiLaplace {K : ℕ} (μ : Measure (Fin K → ℝ)) (s : Fin K → ℝ) : ℝ :=
  ∫ z, Real.exp (-(s ⬝ᵥ z)) ∂μ

/-- Definitional unfolding of `HawkesNBD.multiLaplace`. -/
theorem multiLaplace_def {K : ℕ} (μ : Measure (Fin K → ℝ)) (s : Fin K → ℝ) :
    multiLaplace μ s = ∫ z, Real.exp (-(s ⬝ᵥ z)) ∂μ := rfl

/-- Nonnegativity of `multiLaplace`. -/
theorem multiLaplace_nonneg {K : ℕ} (μ : Measure (Fin K → ℝ)) (s : Fin K → ℝ) :
    0 ≤ multiLaplace μ s := integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- Evaluation of `multiLaplace μ 0` as `μ.real Set.univ`. -/
@[simp, grind =]
theorem multiLaplace_zero {K : ℕ} (μ : Measure (Fin K → ℝ)) :
    multiLaplace μ 0 = μ.real Set.univ := by simp [multiLaplace_def]

/-- One-dimensional intensity Laplace transform `Q̃(s) = ∫ lam, exp (-s * lam) ∂μ`. -/
def intensityLaplace (μ : Measure ℝ) (s : ℝ) : ℝ := ∫ lam, Real.exp (-s * lam) ∂μ

/-- Definitional unfolding of `HawkesNBD.intensityLaplace`. -/
theorem intensityLaplace_def (μ : Measure ℝ) (s : ℝ) :
    intensityLaplace μ s = ∫ lam, Real.exp (-s * lam) ∂μ := rfl

/-- Nonnegativity of `intensityLaplace`. -/
theorem intensityLaplace_nonneg (μ : Measure ℝ) (s : ℝ) : 0 ≤ intensityLaplace μ s :=
  integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- Evaluation of `intensityLaplace μ 0` as `μ.real Set.univ`. -/
@[simp, grind =]
theorem intensityLaplace_zero (μ : Measure ℝ) : intensityLaplace μ 0 = μ.real Set.univ := by
  simp [intensityLaplace_def]

/-- Identity `\eqref{laplace:nu}`: `Q̃(s) = exp (-ν₀ * s) * P̃(s, ..., s)`. -/
theorem intensityLaplace_map_totalIntensity {K : ℕ} (μ : Measure (Fin K → ℝ)) (ν₀ s : ℝ) :
    intensityLaplace (μ.map (fun z ↦ ν₀ + ∑ k, z k)) s =
      Real.exp (-ν₀ * s) * multiLaplace μ (fun _ ↦ s) := by
  have hmeas : Measurable (fun z : Fin K → ℝ ↦ ν₀ + ∑ k, z k) := by fun_prop
  have hg : AEStronglyMeasurable (fun lam : ℝ ↦ Real.exp (-s * lam))
      (μ.map (fun z : Fin K → ℝ ↦ ν₀ + ∑ k, z k)) :=
    (by fun_prop : Continuous fun lam : ℝ ↦ Real.exp (-s * lam)).aestronglyMeasurable
  rw [intensityLaplace_def, integral_map hmeas.aemeasurable hg, multiLaplace_def,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all μ fun z ↦ ?_)
  have harg : -s * (ν₀ + ∑ k, z k) = -ν₀ * s + -((fun _ : Fin K ↦ s) ⬝ᵥ z) := by
    simp only [dotProduct, ← Finset.mul_sum]; ring
  dsimp only; rw [harg, Real.exp_add]

/-- Integrability of `z ↦ exp (-(s ⬝ᵥ z))` on `orthantNonneg K` when `∀ k, 0 ≤ s k`. -/
theorem integrable_exp_neg_dotProduct {K : ℕ} {μ : Measure (Fin K → ℝ)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ z ∂μ, z ∈ orthantNonneg K) {s : Fin K → ℝ} (hs : ∀ k, 0 ≤ s k) :
    Integrable (fun z ↦ Real.exp (-(s ⬝ᵥ z))) μ := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (by fun_prop : Continuous fun z : Fin K → ℝ ↦ Real.exp (-(s ⬝ᵥ z))).aestronglyMeasurable ?_
  filter_upwards [hμ] with z hz
  have hdot : 0 ≤ s ⬝ᵥ z := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hs k) (hz k)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]; linarith

private lemma coord_mul_exp_neg_dot_le {K : ℕ} {s z : Fin K → ℝ} (hz : ∀ j, 0 ≤ z j)
    {k : Fin K} (hs_k : 0 < s k) (hs_other : ∀ j, 0 ≤ s j) :
    |z k * Real.exp (-(s ⬝ᵥ z))| ≤ (s k)⁻¹ := by
  have hdot : s k * z k ≤ s ⬝ᵥ z :=
    Finset.single_le_sum (fun j _ ↦ mul_nonneg (hs_other j) (hz j)) (Finset.mem_univ k)
  have hexp1 : Real.exp (-(s ⬝ᵥ z)) ≤ Real.exp (-(s k * z k)) :=
    Real.exp_le_exp.mpr (neg_le_neg hdot)
  have hexp2 : s k * z k ≤ Real.exp (s k * z k) := by linarith [Real.add_one_le_exp (s k * z k)]
  have hmul : z k * Real.exp (-(s k * z k)) ≤ (s k)⁻¹ := by
    rw [← div_one (s k)⁻¹, le_div_iff₀ one_pos, mul_one, ← one_div, le_div_iff₀ hs_k]
    calc z k * Real.exp (-(s k * z k)) * s k = (s k * z k) * Real.exp (-(s k * z k)) := by ring
      _ ≤ Real.exp (s k * z k) * Real.exp (-(s k * z k)) :=
          mul_le_mul_of_nonneg_right hexp2 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [abs_of_nonneg (mul_nonneg (hz k) (Real.exp_pos _).le)]
  exact (mul_le_mul_of_nonneg_left hexp1 (hz k)).trans hmul

/-- Integrability of `z ↦ z k * exp (-(s ⬝ᵥ z))` on `orthantNonneg K` at `∀ j, 0 < s j`. -/
theorem integrable_coord_mul_exp_neg_dotProduct {K : ℕ} {μ : Measure (Fin K → ℝ)}
    [IsFiniteMeasure μ] (hμ : ∀ᵐ z ∂μ, z ∈ orthantNonneg K) {s : Fin K → ℝ}
    (hs : ∀ j, 0 < s j) (k : Fin K) :
    Integrable (fun z ↦ z k * Real.exp (-(s ⬝ᵥ z))) μ := by
  refine Integrable.mono' (integrable_const ((s k)⁻¹))
    (by fun_prop : Continuous fun z : Fin K → ℝ ↦ z k * Real.exp (-(s ⬝ᵥ z))).aestronglyMeasurable
    ?_
  filter_upwards [hμ] with z hz
  rw [Real.norm_eq_abs]; exact coord_mul_exp_neg_dot_le hz (hs k) (fun j ↦ (hs j).le)

private lemma hasDerivAt_integral_exp_neg_dotProduct_update {K : ℕ} {μ : Measure (Fin K → ℝ)}
    {w : (Fin K → ℝ) → ℝ} (hw_int : Integrable w μ) (hμ : ∀ᵐ z ∂μ, z ∈ orthantNonneg K)
    {s : Fin K → ℝ} (hs : ∀ j, 0 < s j) (k : Fin K) :
    HasDerivAt (fun x ↦ ∫ z, Real.exp (-(Function.update s k x ⬝ᵥ z)) * w z ∂μ)
      (-∫ z, Real.exp (-(s ⬝ᵥ z)) * (z k * w z) ∂μ) (s k) := by
  let F : ℝ → (Fin K → ℝ) → ℝ := fun x z ↦ Real.exp (-(Function.update s k x ⬝ᵥ z)) * w z
  let F' : ℝ → (Fin K → ℝ) → ℝ := fun x z ↦ -z k * Real.exp (-(Function.update s k x ⬝ᵥ z)) * w z
  have hF_meas : ∀ᶠ x in 𝓝 (s k), AEStronglyMeasurable (F x) μ := Eventually.of_forall fun x ↦
    ((by fun_prop : Continuous fun z : Fin K → ℝ ↦
      Real.exp (-(Function.update s k x ⬝ᵥ z))).aestronglyMeasurable).mul hw_int.1
  have hF_int : Integrable (F (s k)) μ := (hw_int.norm.const_mul 1).mono'
      hF_meas.self_of_nhds (hμ.mono fun z hz ↦ by
    have hdot : 0 ≤ s ⬝ᵥ z := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hs j).le (hz j)
    dsimp only [F]; rw [Function.update_eq_self, Real.norm_eq_abs, abs_mul, one_mul,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by linarith)))
  have hF'_meas : AEStronglyMeasurable (F' (s k)) μ :=
    ((by fun_prop : Continuous fun z : Fin K → ℝ ↦
      -z k * Real.exp (-(Function.update s k (s k) ⬝ᵥ z))).aestronglyMeasurable).mul hw_int.1
  have h_bound : ∀ᵐ z ∂μ, ∀ x ∈ Metric.ball (s k) (s k / 2), ‖F' x z‖ ≤ (2 / s k) * ‖w z‖ := by
    filter_upwards [hμ] with z hz x hx
    have hx_gt : s k / 2 < x := by
      linarith [(abs_lt.mp (by rwa [Metric.mem_ball, Real.dist_eq] at hx)).1]
    have hup (j : Fin K) : 0 ≤ Function.update s k x j := by
      rcases eq_or_ne j k with rfl | hjk
      · rw [Function.update_self]; linarith [hs j]
      · rw [Function.update_of_ne hjk]; exact (hs j).le
    have hle := coord_mul_exp_neg_dot_le hz (by rw [Function.update_self]; linarith [hs k]) hup
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show F' x z =
      -(z k * Real.exp (-(Function.update s k x ⬝ᵥ z))) * w z by dsimp only [F']; ring,
      abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right (hle.trans (by
      rw [Function.update_self, show (2 / s k : ℝ) = (s k / 2)⁻¹ by ring]
      exact inv_anti₀ (half_pos (hs k)) hx_gt.le)) (abs_nonneg _)
  have h_diff : ∀ᵐ z ∂μ, ∀ x ∈ Metric.ball (s k) (s k / 2),
      HasDerivAt (fun x' ↦ F x' z) (F' x z) x := ae_of_all μ fun z x _ ↦ by
    have hlin : HasDerivAt (fun x' : ℝ ↦ -(Function.update s k x' ⬝ᵥ z)) (-z k) x := by
      refine (((hasDerivAt_id x).const_mul (-z k)).const_add
        (-(∑ j ∈ Finset.univ.erase k, s j * z j))).congr_of_eventuallyEq
        (Eventually.of_forall fun x' ↦ ?_) |>.congr_deriv (by ring)
      rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self,
        Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
      simp only [id_eq]; ring
    exact ((hlin.exp).mul_const (w z)).congr_deriv (by dsimp only [F']; ring)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (s k) (half_pos (hs k)))
    hF_meas hF_int hF'_meas h_bound (hw_int.norm.const_mul _) h_diff).2.congr_deriv ?_
  simp only [F', Function.update_eq_self]; rw [← integral_neg]
  exact integral_congr_ae (ae_of_all μ fun z ↦ by ring)

/-- Differentiation under the integral sign for `multiLaplace` at `∀ j, 0 < s j`. -/
theorem hasDerivAt_multiLaplace_update {K : ℕ} {μ : Measure (Fin K → ℝ)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ z ∂μ, z ∈ orthantNonneg K) {s : Fin K → ℝ} (hs : ∀ j, 0 < s j) (k : Fin K) :
    HasDerivAt (fun x ↦ multiLaplace μ (Function.update s k x))
      (-∫ z, z k * Real.exp (-(s ⬝ᵥ z)) ∂μ) (s k) := by
  have h := hasDerivAt_integral_exp_neg_dotProduct_update (integrable_const (1 : ℝ)) hμ hs k
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
    simp [multiLaplace_def])).congr_deriv ?_
  simp only [mul_one, mul_comm]

/-- Infinitesimal generator of the `K`-dimensional marked Hawkes process. -/
def hawkesGenerator {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ)
    (f : (Fin K → ℝ) → ℝ) (grad : (Fin K → ℝ) → Fin K → ℝ) (z : Fin K → ℝ) : ℝ :=
  -(∑ k : Fin K, (z k / τVec k) * grad z k) +
    (ν₀ + ∑ k : Fin K, z k) *
      ∑' m : ℕ, (1 / (((m + 1 : ℕ) : ℝ) * ω)) * (ω / (ω + 1)) ^ (m + 1) *
        (f (z + hawkesJumpVec nVec τVec (m + 1)) - f z)

/-- Definitional unfolding of `HawkesNBD.hawkesGenerator`. -/
theorem hawkesGenerator_def {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ)
    (f : (Fin K → ℝ) → ℝ) (grad : (Fin K → ℝ) → Fin K → ℝ) (z : Fin K → ℝ) :
    hawkesGenerator ν₀ ω nVec τVec f grad z =
      -(∑ k : Fin K, (z k / τVec k) * grad z k) +
        (ν₀ + ∑ k : Fin K, z k) *
          ∑' m : ℕ, (1 / (((m + 1 : ℕ) : ℝ) * ω)) * (ω / (ω + 1)) ^ (m + 1) *
            (f (z + hawkesJumpVec nVec τVec (m + 1)) - f z) := rfl

private lemma dotProduct_hawkesJumpVec {K : ℕ} (s nVec τVec : Fin K → ℝ) (m : ℕ) :
    s ⬝ᵥ hawkesJumpVec nVec τVec m = (m : ℝ) * ∑ k : Fin K, (nVec k / τVec k) * s k := by
  simp only [dotProduct, hawkesJumpVec_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Pointwise evaluation of `hawkesGenerator` on `z ↦ Real.exp (-(s ⬝ᵥ z))`. -/
theorem hawkesGenerator_exp_neg_dotProduct {K : ℕ} (ν₀ ω : ℝ) (nVec τVec s z : Fin K → ℝ) :
    hawkesGenerator ν₀ ω nVec τVec (fun y ↦ Real.exp (-(s ⬝ᵥ y)))
        (fun y k ↦ -s k * Real.exp (-(s ⬝ᵥ y))) z =
      (∑ k : Fin K, (s k / τVec k) * (z k * Real.exp (-(s ⬝ᵥ z)))) +
        nbdSeriesSum ω (∑ k : Fin K, (nVec k / τVec k) * s k) *
          (ν₀ * Real.exp (-(s ⬝ᵥ z)) + ∑ k : Fin K, z k * Real.exp (-(s ⬝ᵥ z))) := by
  rw [hawkesGenerator_def]
  have hdrift : -(∑ k : Fin K, (z k / τVec k) * (-s k * Real.exp (-(s ⬝ᵥ z)))) =
      ∑ k : Fin K, (s k / τVec k) * (z k * Real.exp (-(s ⬝ᵥ z))) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hjump : (∑' m : ℕ, (1 / (((m + 1 : ℕ) : ℝ) * ω)) * (ω / (ω + 1)) ^ (m + 1) *
        (Real.exp (-(s ⬝ᵥ (z + hawkesJumpVec nVec τVec (m + 1)))) - Real.exp (-(s ⬝ᵥ z)))) =
      nbdSeriesSum ω (∑ k : Fin K, (nVec k / τVec k) * s k) * Real.exp (-(s ⬝ᵥ z)) := by
    rw [nbdSeriesSum_def, ← tsum_mul_right]; refine tsum_congr fun m ↦ ?_
    have hexp : Real.exp (-(s ⬝ᵥ (z + hawkesJumpVec nVec τVec (m + 1)))) =
        Real.exp (-(s ⬝ᵥ z)) *
          Real.exp (-((m + 1 : ℕ) : ℝ) * ∑ k : Fin K, (nVec k / τVec k) * s k) := by
      rw [← Real.exp_add, dotProduct_add, dotProduct_hawkesJumpVec]; congr 1; ring
    rw [hexp]; ring
  rw [hdrift, hjump]; simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
  congr 1; congr 1 <;> [ring; exact Finset.sum_congr rfl fun _ _ ↦ by ring]

/-- Exact Laplace-domain Master PDE duality (using the commuted factor order
$(e^{-\boldsymbol{h}\cdot \boldsymbol{s}} - 1)(\nu_0 - \sum_{k=1}^K \partial_{s_k}) \tilde{P}$
repairing `\eqref{laplace:master}` at `20230501.v2.2.tex`, line 490; see
`Papers/arxiv-2301.06726/README.md`). -/
theorem integral_hawkesGenerator_exp_neg_dotProduct {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ)
    {μ : Measure (Fin K → ℝ)} [IsFiniteMeasure μ] (hμ : ∀ᵐ z ∂μ, z ∈ orthantNonneg K)
    {s : Fin K → ℝ} (hs : ∀ k, 0 < s k) :
    ∫ z, hawkesGenerator ν₀ ω nVec τVec (fun y ↦ Real.exp (-(s ⬝ᵥ y)))
        (fun y k ↦ -s k * Real.exp (-(s ⬝ᵥ y))) z ∂μ =
      -(∑ k : Fin K, (s k / τVec k) *
          (deriv (fun x ↦ multiLaplace μ (Function.update s k x)) (s k))) +
        nbdSeriesSum ω (∑ k : Fin K, (nVec k / τVec k) * s k) *
          (ν₀ * multiLaplace μ s -
            ∑ k : Fin K, deriv (fun x ↦ multiLaplace μ (Function.update s k x)) (s k)) := by
  have hint_exp := integrable_exp_neg_dotProduct hμ (fun k ↦ (hs k).le)
  have hint_coord := integrable_coord_mul_exp_neg_dotProduct hμ hs
  have hderiv (k : Fin K) : ∫ z, z k * Real.exp (-(s ⬝ᵥ z)) ∂μ =
      -deriv (fun x ↦ multiLaplace μ (Function.update s k x)) (s k) := by
    linarith [(hasDerivAt_multiLaplace_update hμ hs k).deriv]
  simp_rw [hawkesGenerator_exp_neg_dotProduct]
  have h1 : Integrable (fun z ↦ ∑ k : Fin K, (s k / τVec k) * (z k * Real.exp (-(s ⬝ᵥ z)))) μ :=
    integrable_finsetSum Finset.univ fun k _ ↦ (hint_coord k).const_mul _
  have h2 : Integrable (fun z ↦ nbdSeriesSum ω (∑ k : Fin K, (nVec k / τVec k) * s k) *
      (ν₀ * Real.exp (-(s ⬝ᵥ z)) + ∑ k : Fin K, z k * Real.exp (-(s ⬝ᵥ z)))) μ :=
    ((hint_exp.const_mul ν₀).add
      (integrable_finsetSum Finset.univ fun k _ ↦ hint_coord k)).const_mul _
  rw [integral_add h1 h2, integral_finsetSum Finset.univ fun k _ ↦ (hint_coord k).const_mul _,
    integral_const_mul,
    integral_add (hint_exp.const_mul ν₀) (integrable_finsetSum Finset.univ fun k _ ↦ hint_coord k),
    integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hint_coord k]
  simp_rw [integral_const_mul, hderiv]; rw [← Finset.sum_neg_distrib]
  simp only [mul_neg, sub_eq_add_neg, Finset.sum_neg_distrib, multiLaplace_def]

/-- Laplace transform `\eqref{laplace:z}` of a state-space density `P` on `(0, ∞)^K`. -/
def densityLaplace {K : ℕ} (P : (Fin K → ℝ) → ℝ) (s : Fin K → ℝ) : ℝ :=
  ∫ z in orthantPos K, Real.exp (-(s ⬝ᵥ z)) * P z

/-- Definitional unfolding of `HawkesNBD.densityLaplace`. -/
theorem densityLaplace_def {K : ℕ} (P : (Fin K → ℝ) → ℝ) (s : Fin K → ℝ) :
    densityLaplace P s = ∫ z in orthantPos K, Real.exp (-(s ⬝ᵥ z)) * P z := rfl

/-- Identification of `densityLaplace P s` with `multiLaplace` of the density measure. -/
theorem densityLaplace_eq_multiLaplace {K : ℕ} {P : (Fin K → ℝ) → ℝ}
    (hP_meas : Measurable P) (hP_nonneg : ∀ z ∈ orthantNonneg K, 0 ≤ P z) (s : Fin K → ℝ) :
    densityLaplace P s =
      multiLaplace
        ((volume.restrict (orthantNonneg K)).withDensity (fun z ↦ ENNReal.ofReal (P z))) s := by
  rw [densityLaplace_def, multiLaplace_def,
    setIntegral_congr_set (orthantPos_ae_eq_orthantNonneg K),
    integral_withDensity_eq_integral_toReal_smul (hP_meas.ennreal_ofReal)
      (ae_restrict_of_forall_mem (measurableSet_orthantNonneg K) fun z _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun (measurableSet_orthantNonneg K) fun z hz ↦ ?_
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hP_nonneg z hz), mul_comm]

/-- Differentiation under the integral sign for `densityLaplace P`. -/
theorem hasDerivAt_densityLaplace_update {K : ℕ} {P : (Fin K → ℝ) → ℝ}
    (hP_int : IntegrableOn P (orthantPos K)) {s : Fin K → ℝ} (hs : ∀ j, 0 < s j) (k : Fin K) :
    HasDerivAt (fun x ↦ densityLaplace P (Function.update s k x))
      (-∫ z in orthantPos K, Real.exp (-(s ⬝ᵥ z)) * (z k * P z)) (s k) :=
  hasDerivAt_integral_exp_neg_dotProduct_update hP_int
    ((ae_restrict_mem (measurableSet_orthantPos K)).mono fun _ hz j ↦ (hz j).le) hs k

/-- Forward master operator `\eqref{master}` acting on a density `P : (Fin K → ℝ) → ℝ`. -/
def hawkesMasterOp {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ)
    (P : (Fin K → ℝ) → ℝ) (z : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K, deriv (fun u ↦ (u / τVec k) * P (Function.update z k u)) (z k)) +
    ∑' m : ℕ, (1 / (((m + 1 : ℕ) : ℝ) * ω)) * (ω / (ω + 1)) ^ (m + 1) *
      ((ν₀ + ∑ k : Fin K, (z k - hawkesJumpVec nVec τVec (m + 1) k)) *
          P (z - hawkesJumpVec nVec τVec (m + 1)) -
        (ν₀ + ∑ k : Fin K, z k) * P z)

/-- Definitional unfolding of `HawkesNBD.hawkesMasterOp`. -/
theorem hawkesMasterOp_def {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ)
    (P : (Fin K → ℝ) → ℝ) (z : Fin K → ℝ) :
    hawkesMasterOp ν₀ ω nVec τVec P z =
      (∑ k : Fin K, deriv (fun u ↦ (u / τVec k) * P (Function.update z k u)) (z k)) +
        ∑' m : ℕ, (1 / (((m + 1 : ℕ) : ℝ) * ω)) * (ω / (ω + 1)) ^ (m + 1) *
          ((ν₀ + ∑ k : Fin K, (z k - hawkesJumpVec nVec τVec (m + 1) k)) *
              P (z - hawkesJumpVec nVec τVec (m + 1)) -
            (ν₀ + ∑ k : Fin K, z k) * P z) := rfl

private lemma integral_exp_neg_mul_deriv_Ioi_of_tendsto_zero {ψ : ℝ → ℝ} {s : ℝ}
    (hlim0 : Tendsto ψ (𝓝[>] 0) (𝓝 0)) (hderiv : ∀ u ∈ Ioi (0 : ℝ), DifferentiableAt ℝ ψ u)
    (hψ_int : IntegrableOn (fun u ↦ Real.exp (-(s * u)) * ψ u) (Ioi 0))
    (hψ'_int : IntegrableOn (fun u ↦ Real.exp (-(s * u)) * deriv ψ u) (Ioi 0)) :
    (∫ u in Ioi (0 : ℝ), Real.exp (-(s * u)) * deriv ψ u) =
      s * ∫ u in Ioi (0 : ℝ), Real.exp (-(s * u)) * ψ u := by
  let ψ₀ : ℝ → ℝ := fun u ↦ if u = 0 then 0 else ψ u
  let w : ℝ → ℝ := fun u ↦ Real.exp (-(s * u)) * ψ₀ u
  let w' : ℝ → ℝ := fun u ↦ Real.exp (-(s * u)) * deriv ψ u - s * (Real.exp (-(s * u)) * ψ₀ u)
  have hψ₀_cont : ContinuousWithinAt ψ₀ (Ici 0) 0 := by
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim0 ε hε
    refine ⟨δ, hδ, fun u hu hdist ↦ ?_⟩
    rcases eq_or_lt_of_le (mem_Ici.mp hu) with rfl | hu_pos
    · simpa [ψ₀] using hε
    · simpa [ψ₀, ne_of_gt hu_pos] using hδ_lt hu_pos hdist
  have hw_cont : ContinuousWithinAt w (Ici 0) 0 :=
    ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-(s * u))).continuousWithinAt).mul hψ₀_cont
  have hw_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt w (w' u) u := fun u hu ↦ by
    have hev : ψ₀ =ᶠ[𝓝 u] ψ := Filter.Eventually.mono (isOpen_Ioi.mem_nhds hu) fun _ hx ↦ by
      simp [ψ₀, ne_of_gt hx]
    have hlin : HasDerivAt (fun x : ℝ ↦ -(s * x)) (-s) u :=
      (((hasDerivAt_id u).const_mul s).neg).congr_deriv (by simp)
    exact ((hlin.exp).mul ((hderiv u hu).hasDerivAt.congr_of_eventuallyEq hev)).congr_deriv
      (by dsimp only [w']; ring)
  have hψ₀_int : IntegrableOn (fun u ↦ Real.exp (-(s * u)) * ψ₀ u) (Ioi 0) :=
    hψ_int.congr_fun (fun u hu ↦ by simp [ψ₀, ne_of_gt hu]) measurableSet_Ioi
  have hw'_int : IntegrableOn w' (Ioi 0) := hψ'_int.sub (hψ₀_int.const_mul s)
  have hw_tend : Tendsto w atTop (𝓝 0) := by
    let L := w 1 + ∫ u in Ioi (1 : ℝ), w' u
    have hw'_int1 : IntegrableOn w' (Ioi 1) := hw'_int.mono_set (Ioi_subset_Ioi zero_le_one)
    have hw_lim_L : Tendsto w atTop (𝓝 L) := by
      refine (tendsto_const_nhds.add (intervalIntegral_tendsto_integral_Ioi 1 hw'_int1
        tendsto_id)).congr' (Eventually.mono (eventually_ge_atTop (1 : ℝ)) fun T hT ↦ ?_)
      dsimp only [id_eq]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu ↦ hw_deriv u (lt_of_lt_of_le zero_lt_one ((uIcc_of_le hT).symm ▸ hu).1))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
          (hw'_int1.mono_set Ioc_subset_Ioi_self)), add_sub_cancel]
    have hL_zero : L = 0 := by
      by_contra hL
      have hpos : 0 < ‖L‖ / 2 := half_pos (norm_pos_iff.mpr hL)
      obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (((hw_lim_L.norm.eventually (Ioi_mem_nhds
        (half_lt_self (norm_pos_iff.mpr hL)))).mono fun _ ht ↦ ht.le).and
        (eventually_gt_atTop (0 : ℝ)))
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ ‖L‖ / 2) (Ioi T₀) :=
        (hψ₀_int.mono_set (Ioi_subset_Ioi (hT₀ T₀ le_rfl).2.le)).norm.mono'
          aestronglyMeasurable_const <| by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            rw [Real.norm_eq_abs, abs_of_pos hpos]; exact (hT₀ u hu.le).1
      rcases integrable_const_iff.mp hconst_int with hzero | hfin
      · exact hpos.ne' hzero
      · have hlt := @IsFiniteMeasure.measure_univ_lt_top _ _ _ hfin
        rw [Measure.restrict_apply_univ, Real.volume_Ioi] at hlt; exact lt_irrefl _ hlt
    rwa [hL_zero] at hw_lim_L
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hw_cont hw_deriv hw'_int hw_tend
  have hψ_eq : (∫ u in Ioi (0 : ℝ), Real.exp (-(s * u)) * ψ₀ u) =
      ∫ u in Ioi (0 : ℝ), Real.exp (-(s * u)) * ψ u :=
    setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by simp [ψ₀, ne_of_gt hu]
  rw [show w 0 = 0 by simp [w, ψ₀], zero_sub, integral_sub hψ'_int (hψ₀_int.const_mul s),
    integral_const_mul, hψ_eq] at hftc
  linarith

private lemma insertNth_mem_orthantPos_iff {m : ℕ} (k : Fin (m + 1)) (u : ℝ) (y : Fin m → ℝ) :
    Fin.insertNth (α := fun _ ↦ ℝ) k u y ∈ orthantPos (m + 1) ↔
      u ∈ Set.Ioi (0 : ℝ) ∧ y ∈ orthantPos m := by
  simp only [mem_orthantPos_iff, Set.mem_Ioi, k.forall_iff_succAbove, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove]

private lemma update_insertNth {m : ℕ} (k : Fin (m + 1)) (u₀ u : ℝ) (y : Fin m → ℝ) :
    Function.update (Fin.insertNth (α := fun _ ↦ ℝ) k u₀ y) k u =
      Fin.insertNth (α := fun _ ↦ ℝ) k u y := by
  ext i; rcases eq_or_ne i k with rfl | hik
  · simp
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik; simp [Fin.succAbove_ne]

private lemma setIntegral_orthantPos_succAbove {m : ℕ} (k : Fin (m + 1))
    {F : (Fin (m + 1) → ℝ) → ℝ} (hF : IntegrableOn F (orthantPos (m + 1))) :
    Integrable (fun p : ℝ × (Fin m → ℝ) ↦ F (Fin.insertNth (α := fun _ ↦ ℝ) k p.1 p.2))
        ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (orthantPos m))) ∧
      (∫ z in orthantPos (m + 1), F z) =
        ∫ y in orthantPos m, ∫ u in Set.Ioi (0 : ℝ),
          F (Fin.insertNth (α := fun _ ↦ ℝ) k u y) := by
  set e : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) k).symm
  have hem : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k).symm _
  have he_pre : e ⁻¹' orthantPos (m + 1) = Set.Ioi (0 : ℝ) ×ˢ orthantPos m := by
    ext p; exact insertNth_mem_orthantPos_iff k p.1 p.2
  have hcomp := (hem.integrableOn_comp_preimage e.measurableEmbedding).mpr hF
  rw [he_pre, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hcomp
  have hcomp' : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ F (e p))
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (orthantPos m))) := hcomp
  refine ⟨hcomp'.congr (ae_of_all _ fun p ↦ by simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]),
    ?_⟩
  rw [← hem.map_eq, setIntegral_map_equiv, he_pre, Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_symm _ hcomp']
  refine setIntegral_congr_fun (measurableSet_orthantPos m) fun y _ ↦
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]

private lemma integrableOn_exp_neg_dot_const_mul {K : ℕ} (c : ℝ) {P : (Fin K → ℝ) → ℝ}
    (hP_int : IntegrableOn P (orthantPos K)) {s : Fin K → ℝ} (hs : ∀ j, 0 < s j) :
    IntegrableOn (fun z ↦ Real.exp (-(s ⬝ᵥ z)) * (c * P z)) (orthantPos K) := by
  refine (hP_int.norm.const_mul |c|).mono'
    (((by fun_prop : Continuous fun z : Fin K → ℝ ↦
      Real.exp (-(s ⬝ᵥ z))).aestronglyMeasurable).mul (hP_int.1.const_mul c)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_orthantPos K)] with z hz
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hdot : 0 ≤ s ⬝ᵥ z := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hs j).le (hz j).le
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith))
    (by positivity)).trans_eq (one_mul _)

private lemma integrableOn_exp_neg_dot_coord_mul {K : ℕ} {P : (Fin K → ℝ) → ℝ}
    (hP_int : IntegrableOn P (orthantPos K)) {s : Fin K → ℝ} (hs : ∀ j, 0 < s j) (k : Fin K) :
    IntegrableOn (fun z ↦ Real.exp (-(s ⬝ᵥ z)) * (z k * P z)) (orthantPos K) := by
  refine (hP_int.norm.const_mul (s k)⁻¹).mono'
    (((by fun_prop : Continuous fun z : Fin K → ℝ ↦
      z k * Real.exp (-(s ⬝ᵥ z))).aestronglyMeasurable).mul hP_int.1 |>.congr
      (ae_of_all _ fun z ↦ by dsimp only [Pi.mul_apply]; ring)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_orthantPos K)] with z hz
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show Real.exp (-(s ⬝ᵥ z)) * (z k * P z) =
    (z k * Real.exp (-(s ⬝ᵥ z))) * P z by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (coord_mul_exp_neg_dot_le (fun j ↦ (hz j).le) (hs k) (fun j ↦ (hs j).le)) (abs_nonneg _)

private lemma integral_exp_neg_dotProduct_drift_coord {K : ℕ} (τVec : Fin K → ℝ)
    {P : (Fin K → ℝ) → ℝ} (hP_diff : DifferentiableOn ℝ P (orthantPos K))
    (hP_zero : ∀ z ∈ orthantPos K, ∀ k,
      Tendsto (fun u ↦ u * P (Function.update z k u)) (𝓝[>] 0) (𝓝 0))
    (hP_int : IntegrableOn P (orthantPos K)) {s : Fin K → ℝ} (hs : ∀ j, 0 < s j) (k : Fin K)
    (hPk_int : IntegrableOn (fun z ↦ Real.exp (-(s ⬝ᵥ z)) *
      deriv (fun u ↦ (u / τVec k) * P (Function.update z k u)) (z k)) (orthantPos K)) :
    (∫ z in orthantPos K, Real.exp (-(s ⬝ᵥ z)) *
        deriv (fun u ↦ (u / τVec k) * P (Function.update z k u)) (z k)) =
      (s k / τVec k) * ∫ z in orthantPos K, Real.exp (-(s ⬝ᵥ z)) * (z k * P z) := by
  cases K with
  | zero => exact Fin.elim0 k
  | succ m =>
    let ins := Fin.insertNth (α := fun _ ↦ ℝ) k
    obtain ⟨hA_prod, hA_int⟩ :=
      setIntegral_orthantPos_succAbove k (integrableOn_exp_neg_dot_coord_mul hP_int hs k)
    obtain ⟨hB_prod, hB_int⟩ := setIntegral_orthantPos_succAbove k hPk_int
    have hslice : ∀ᵐ y ∂(volume.restrict (orthantPos m)),
        (∫ u in Ioi (0 : ℝ), Real.exp (-(s ⬝ᵥ ins u y)) *
          deriv (fun u' ↦ (u' / τVec k) * P (ins u' y)) u) =
        (s k / τVec k) * ∫ u in Ioi (0 : ℝ),
          Real.exp (-(s ⬝ᵥ ins u y)) * (u * P (ins u y)) := by
      filter_upwards [ae_restrict_mem (measurableSet_orthantPos m),
        hA_prod.prod_left_ae, hB_prod.prod_left_ae] with y hy hAy hBy
      let tail : ℝ := ∑ j : Fin m, s (k.succAbove j) * y j
      have hdot : ∀ u : ℝ, Real.exp (-(s ⬝ᵥ ins u y)) = Real.exp (-tail) * Real.exp (-(s k * u)) :=
        fun u ↦ by rw [← Real.exp_add, dotProduct, Fin.sum_univ_succAbove _ k]; simp [ins, tail]
      have hinv : Real.exp tail * Real.exp (-tail) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hAy' : IntegrableOn (fun u ↦ Real.exp (-(s k * u)) *
          ((u / τVec k) * P (ins u y))) (Ioi 0) :=
        (hAy.const_mul (Real.exp tail / τVec k)).congr (ae_of_all _ fun u ↦ by
          dsimp only; rw [hdot u, Fin.insertNth_apply_same]
          calc Real.exp tail / τVec k * (Real.exp (-tail) * Real.exp (-(s k * u)) *
                (u * P (ins u y)))
              = (Real.exp tail * Real.exp (-tail)) * Real.exp (-(s k * u)) *
                ((u / τVec k) * P (ins u y)) := by ring
            _ = _ := by rw [hinv, one_mul])
      have hBy' : IntegrableOn (fun u ↦ Real.exp (-(s k * u)) *
          deriv (fun u' ↦ (u' / τVec k) * P (ins u' y)) u) (Ioi 0) :=
        (hBy.const_mul (Real.exp tail)).congr (ae_of_all _ fun u ↦ by
          dsimp only; rw [hdot u, Fin.insertNth_apply_same, show
            deriv (fun u' ↦ (u' / τVec k) * P (Function.update (ins u y) k u')) u =
            deriv (fun u' ↦ (u' / τVec k) * P (ins u' y)) u by
              congr 1; ext u'; rw [update_insertNth]]
          calc Real.exp tail * (Real.exp (-tail) * Real.exp (-(s k * u)) *
                deriv (fun u' ↦ (u' / τVec k) * P (ins u' y)) u)
              = (Real.exp tail * Real.exp (-tail)) * Real.exp (-(s k * u)) *
                  deriv (fun u' ↦ (u' / τVec k) * P (ins u' y)) u := by ring
            _ = _ := by rw [hinv, one_mul])
      have hlim0 : Tendsto (fun u ↦ (u / τVec k) * P (ins u y)) (𝓝[>] 0) (𝓝 0) := by
        have h0 := (hP_zero (ins 1 y) ((insertNth_mem_orthantPos_iff k 1 y).mpr ⟨one_pos, hy⟩)
          k).div_const (τVec k)
        rw [zero_div] at h0
        exact h0.congr' (Eventually.of_forall fun u ↦ by rw [update_insertNth]; ring)
      have hdiff_y : ∀ u ∈ Ioi (0 : ℝ),
          DifferentiableAt ℝ (fun u' ↦ (u' / τVec k) * P (ins u' y)) u := fun u hu ↦ by
        have hmem := (insertNth_mem_orthantPos_iff k u y).mpr ⟨hu, hy⟩
        have hins : DifferentiableAt ℝ (fun u' : ℝ ↦ ins u' y) u := by
          rw [differentiableAt_pi]; intro i
          rcases eq_or_ne i k with rfl | hik
          · simp [ins]
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
            simp [ins, Fin.insertNth_apply_succAbove]
        exact (differentiableAt_id.div_const _).mul
          (((hP_diff _ hmem).differentiableAt ((isOpen_orthantPos (m + 1)).mem_nhds hmem)).comp u
            hins)
      have hibp := integral_exp_neg_mul_deriv_Ioi_of_tendsto_zero hlim0 hdiff_y hAy' hBy'
      simp_rw [hdot, mul_assoc]; rw [integral_const_mul, integral_const_mul, hibp]
      simp_rw [← mul_assoc]
      rw [show (fun u ↦ Real.exp (-(s k * u)) * (u / τVec k) * P (ins u y)) =
          fun u ↦ (τVec k)⁻¹ * (Real.exp (-(s k * u)) * u * P (ins u y)) by ext u; ring,
        integral_const_mul]; ring
    simp only [Fin.insertNth_apply_same] at hA_int hB_int
    have hB_eq : (∫ y in orthantPos m, ∫ u in Ioi (0 : ℝ), Real.exp (-(s ⬝ᵥ ins u y)) *
          deriv (fun u' ↦ (u' / τVec k) * P (Function.update (ins u y) k u')) u) =
        ∫ y in orthantPos m, ∫ u in Ioi (0 : ℝ), Real.exp (-(s ⬝ᵥ ins u y)) *
          deriv (fun u' ↦ (u' / τVec k) * P (ins u' y)) u :=
      setIntegral_congr_fun (measurableSet_orthantPos m) fun y _ ↦
        setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by congr 2; ext u'; rw [update_insertNth]
    rw [hB_int, hA_int, hB_eq,
      setIntegral_congr_ae (measurableSet_orthantPos m) (ae_imp_of_ae_restrict hslice),
      integral_const_mul]

private lemma shifted_jump_ae_eq {K : ℕ} (ν₀ : ℝ) {P : (Fin K → ℝ) → ℝ}
    (hP_supp : ∀ z, (∃ k, z k < 0) → P z = 0) {h s : Fin K → ℝ} (hh : ∀ k, 0 ≤ h k) :
    (fun z ↦ (orthantPos K).indicator (fun w ↦ Real.exp (-(s ⬝ᵥ w)) *
        ((ν₀ + ∑ k : Fin K, (w k - h k)) * P (w - h))) (z + h)) =ᵐ[volume]
      (orthantPos K).indicator (fun z ↦ Real.exp (-(s ⬝ᵥ h)) *
        (Real.exp (-(s ⬝ᵥ z)) * ((ν₀ + ∑ k : Fin K, z k) * P z))) := by
  filter_upwards [orthantPos_ae_eq_orthantNonneg K] with z hz
  by_cases hzp : z ∈ orthantPos K
  · have hzh : z + h ∈ orthantPos K := fun k ↦ add_pos_of_pos_of_nonneg (hzp k) (hh k)
    rw [Set.indicator_of_mem hzh, Set.indicator_of_mem hzp, add_sub_cancel_right]
    have hsum : ∑ k : Fin K, ((z + h) k - h k) = ∑ k : Fin K, z k :=
      Finset.sum_congr rfl fun k _ ↦ by simp
    have hexp : Real.exp (-(s ⬝ᵥ (z + h))) = Real.exp (-(s ⬝ᵥ h)) * Real.exp (-(s ⬝ᵥ z)) := by
      rw [← Real.exp_add, dotProduct_add]; congr 1; ring
    rw [hsum, hexp]; ring
  · have hzn : z ∉ orthantNonneg K := by rwa [← hz]
    rw [mem_orthantNonneg_iff, not_forall] at hzn; obtain ⟨k₀, hk₀⟩ := hzn
    have hP0 : P z = 0 := hP_supp z ⟨k₀, not_le.mp hk₀⟩
    rw [Set.indicator_of_notMem hzp]
    by_cases hzh : z + h ∈ orthantPos K
    · rw [Set.indicator_of_mem hzh, add_sub_cancel_right, hP0, mul_zero, mul_zero]
    · rw [Set.indicator_of_notMem hzh]

private lemma integrable_tsum_of_summable_integral_norm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℕ → α → ℝ} (hF_int : ∀ m, Integrable (F m) μ)
    (hF_sum : Summable fun m ↦ ∫ a, ‖F m a‖ ∂μ) :
    Integrable (fun a ↦ ∑' m, F m a) μ := by
  have hsum_enorm : ∑' m, ∫⁻ a, ‖F m a‖ₑ ∂μ ≠ ∞ := by
    rw [funext fun m ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hF_int m)).symm]
    exact hF_sum.tsum_ofReal_lt_top.ne
  have h_ae_sum : ∀ᵐ a ∂μ, Summable fun m ↦ ‖F m a‖ := by
    rw [← lintegral_tsum (fun m ↦ (hF_int m).1.eNorm)] at hsum_enorm
    exact (ae_lt_top' (AEMeasurable.tsum fun m ↦ (hF_int m).1.eNorm) hsum_enorm).mono fun _ ha ↦
      ENNReal.tsum_coe_ne_top_iff_summable_coe.mp (by simpa [eNorm_eq_nnNorm] using ha.ne)
  have h_meas : AEStronglyMeasurable (fun a ↦ ∑' m, F m a) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun m _ ↦ (hF_int m).1)
      (h_ae_sum.mono fun _ ha ↦ ha.of_norm.hasSum.tendsto_sum_nat)
  refine ⟨h_meas, lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr hsum_enorm)⟩
  calc (∫⁻ a, ‖∑' m, F m a‖ₑ ∂μ) ≤ ∫⁻ a, ∑' m, ‖F m a‖ₑ ∂μ :=
        lintegral_mono_ae (h_ae_sum.mono fun _ _ ↦ eNorm_tsum_le_tsum_eNorm)
    _ = ∑' m, ∫⁻ a, ‖F m a‖ₑ ∂μ := lintegral_tsum fun m ↦ (hF_int m).1.eNorm

private lemma summable_nbdJumpCoeff {ω : ℝ} (hω : 0 < ω) :
    Summable fun m : ℕ ↦ (1 / (((m + 1 : ℕ) : ℝ) * ω)) * (ω / (ω + 1)) ^ (m + 1) := by
  have hq0 : 0 ≤ ω / (ω + 1) := div_nonneg hω.le (by linarith)
  have hq1 : ω / (ω + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  refine ((Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg hq0])).summable.mul_left
    (1 / ω)).congr fun m ↦ ?_
  push_cast; field_simp [hω.ne']

/-- Smooth-density integration-by-parts duality between `\eqref{master}` and the commuted
Laplace master operator on `[0, ∞)^K` (repairing the factor order in `\eqref{laplace:master}` at
`20230501.v2.2.tex`, line 490; see `Papers/arxiv-2301.06726/README.md`). -/
theorem integral_exp_neg_dotProduct_hawkesMasterOp {K : ℕ} (ν₀ ω : ℝ) {nVec τVec : Fin K → ℝ}
    (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 < τVec k) {P : (Fin K → ℝ) → ℝ}
    (hP_supp : ∀ z, (∃ k, z k < 0) → P z = 0)
    (hP_diff : DifferentiableOn ℝ P (orthantPos K))
    (hP_zero : ∀ z ∈ orthantPos K, ∀ k,
      Tendsto (fun u ↦ u * P (Function.update z k u)) (𝓝[>] 0) (𝓝 0))
    (hP_int : IntegrableOn P (orthantPos K)) {s : Fin K → ℝ} (hs : ∀ k, 0 < s k)
    (hP_deriv_int : ∀ k, IntegrableOn (fun z ↦ Real.exp (-(s ⬝ᵥ z)) *
      deriv (fun u ↦ (u / τVec k) * P (Function.update z k u)) (z k)) (orthantPos K)) :
    (∫ z in orthantPos K, Real.exp (-(s ⬝ᵥ z)) * hawkesMasterOp ν₀ ω nVec τVec P z) =
      -(∑ k : Fin K, (s k / τVec k) *
          (deriv (fun x ↦ densityLaplace P (Function.update s k x)) (s k))) +
        nbdSeriesSum ω (∑ k : Fin K, (nVec k / τVec k) * s k) *
          (ν₀ * densityLaplace P s -
            ∑ k : Fin K, deriv (fun x ↦ densityLaplace P (Function.update s k x)) (s k)) := by
  let μ := volume.restrict (orthantPos K)
  let c : ℕ → ℝ := fun m ↦ (1 / (((m + 1 : ℕ) : ℝ) * ω)) * (ω / (ω + 1)) ^ (m + 1)
  let h : ℕ → Fin K → ℝ := fun m ↦ hawkesJumpVec nVec τVec (m + 1)
  let B : (Fin K → ℝ) → ℝ := fun z ↦ Real.exp (-(s ⬝ᵥ z)) * ((ν₀ + ∑ k : Fin K, z k) * P z)
  let S : ℕ → (Fin K → ℝ) → ℝ := fun m z ↦
    Real.exp (-(s ⬝ᵥ z)) * ((ν₀ + ∑ k : Fin K, (z k - h m k)) * P (z - h m))
  let G : ℕ → (Fin K → ℝ) → ℝ := fun m z ↦ c m * (S m z - B z)
  have h0_int := integrableOn_exp_neg_dot_const_mul ν₀ hP_int hs
  have hzk_int := fun k ↦ integrableOn_exp_neg_dot_coord_mul hP_int hs k
  have hB_int : Integrable B μ :=
    (h0_int.add (integrable_finsetSum Finset.univ fun k _ ↦ hzk_int k)).congr (ae_of_all _ fun z ↦
      by dsimp only [Pi.add_apply, B]; rw [add_mul, Finset.sum_mul, mul_add, Finset.mul_sum])
  have hS_int (m : ℕ) : Integrable (S m) μ :=
    (integrable_indicator_iff (measurableSet_orthantPos K)).mp
      ((((((integrable_indicator_iff (measurableSet_orthantPos K)).mpr (hB_int.const_mul _)).congr
        (shifted_jump_ae_eq ν₀ hP_supp (hawkesJumpVec_nonneg hn (fun j ↦ (hτ j).le)
          (m + 1))).symm).comp_sub_right (h m))).congr
        (ae_of_all _ fun z ↦ by dsimp only [Function.comp_def, S, h]; rw [sub_add_cancel]))
  have hS_int_eq (m : ℕ) :
      (∫ z in orthantPos K, S m z) = Real.exp (-(s ⬝ᵥ h m)) * ∫ z in orthantPos K, B z := by
    rw [← integral_indicator (measurableSet_orthantPos K),
      ← integral_add_right_eq_self ((orthantPos K).indicator (S m)) (h m),
      integral_congr_ae (shifted_jump_ae_eq ν₀ hP_supp
        (hawkesJumpVec_nonneg hn (fun j ↦ (hτ j).le) (m + 1))),
      integral_indicator (measurableSet_orthantPos K), integral_const_mul]
  have hS_norm_le (m : ℕ) : (∫ z in orthantPos K, ‖S m z‖) ≤ ∫ z in orthantPos K, ‖B z‖ := by
    have hh := hawkesJumpVec_nonneg hn (fun j ↦ (hτ j).le) (m + 1)
    have hs_h : 0 ≤ s ⬝ᵥ h m := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hs k).le (hh k)
    have hnorm_ae : (fun z ↦ (orthantPos K).indicator (fun w ↦ ‖S m w‖) (z + h m)) =ᵐ[volume]
        (orthantPos K).indicator (fun z ↦ Real.exp (-(s ⬝ᵥ h m)) * ‖B z‖) := by
      filter_upwards [shifted_jump_ae_eq ν₀ hP_supp hh] with z hz
      have hL : (orthantPos K).indicator (fun w ↦ ‖S m w‖) (z + h m) =
          ‖(orthantPos K).indicator (S m) (z + h m)‖ := by
        by_cases hzm : z + h m ∈ orthantPos K <;> simp [hzm]
      have hR : (orthantPos K).indicator (fun z ↦ Real.exp (-(s ⬝ᵥ h m)) * ‖B z‖) z =
          ‖(orthantPos K).indicator (fun z ↦ Real.exp (-(s ⬝ᵥ h m)) * B z) z‖ := by
        by_cases hzm : z ∈ orthantPos K <;> simp [hzm, norm_mul, abs_of_pos (Real.exp_pos _)]
      rw [hL, hR, hz]
    rw [← integral_indicator (measurableSet_orthantPos K),
      ← integral_add_right_eq_self ((orthantPos K).indicator (fun w ↦ ‖S m w‖)) (h m),
      integral_congr_ae hnorm_ae, integral_indicator (measurableSet_orthantPos K),
      integral_const_mul]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith))
      (integral_nonneg fun _ ↦ norm_nonneg _)).trans_eq (one_mul _)
  have hc_nonneg (m : ℕ) : 0 ≤ c m := by dsimp only [c]; positivity
  have hG_int (m : ℕ) : Integrable (G m) μ := ((hS_int m).sub hB_int).const_mul (c m)
  have hG_norm_sum : Summable fun m : ℕ ↦ ∫ z in orthantPos K, ‖G m z‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((summable_nbdJumpCoeff hω).mul_right (2 * ∫ z in orthantPos K, ‖B z‖))
    calc (∫ z in orthantPos K, ‖G m z‖)
        ≤ ∫ z in orthantPos K, c m * (‖S m z‖ + ‖B z‖) :=
            integral_mono (hG_int m).norm (((hS_int m).norm.add hB_int.norm).const_mul _) fun z ↦ by
              dsimp only [G]; rw [norm_mul, Real.norm_of_nonneg (hc_nonneg m)]
              exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hc_nonneg m)
      _ ≤ c m * (2 * ∫ z in orthantPos K, ‖B z‖) := by
          rw [integral_const_mul, integral_add (hS_int m).norm hB_int.norm]
          exact mul_le_mul_of_nonneg_left (by linarith [hS_norm_le m]) (hc_nonneg m)
  have h_split : (fun z ↦ Real.exp (-(s ⬝ᵥ z)) * hawkesMasterOp ν₀ ω nVec τVec P z) =
      fun z ↦ (∑ k : Fin K, Real.exp (-(s ⬝ᵥ z)) *
          deriv (fun u ↦ (u / τVec k) * P (Function.update z k u)) (z k)) + ∑' m : ℕ, G m z := by
    ext z; rw [hawkesMasterOp_def, mul_add, Finset.mul_sum, ← tsum_mul_left]
    congr 1; exact tsum_congr fun m ↦ by dsimp only [G, c, S, B, h]; ring
  rw [h_split, integral_add (integrable_finsetSum Finset.univ fun k _ ↦ hP_deriv_int k)
      (integrable_tsum_of_summable_integral_norm hG_int hG_norm_sum),
    integral_finsetSum Finset.univ fun k _ ↦ hP_deriv_int k,
    ← integral_tsum_of_summable_integral_norm hG_int hG_norm_sum]
  have hdrift_eq : (∑ k : Fin K, ∫ z in orthantPos K, Real.exp (-(s ⬝ᵥ z)) *
        deriv (fun u ↦ (u / τVec k) * P (Function.update z k u)) (z k)) =
      -(∑ k : Fin K, (s k / τVec k) *
        deriv (fun x ↦ densityLaplace P (Function.update s k x)) (s k)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_exp_neg_dotProduct_drift_coord τVec hP_diff hP_zero hP_int hs k (hP_deriv_int k),
      (hasDerivAt_densityLaplace_update hP_int hs k).deriv]; ring
  have hG_int_eq (m : ℕ) : (∫ z, G m z ∂μ) =
      (c m * (Real.exp (-((m + 1 : ℕ) : ℝ) * ∑ k : Fin K, (nVec k / τVec k) * s k) - 1)) *
        ∫ z in orthantPos K, B z := by
    have hdot : -(s ⬝ᵥ h m) = -((m + 1 : ℕ) : ℝ) * ∑ k : Fin K, (nVec k / τVec k) * s k := by
      rw [dotProduct_hawkesJumpVec s nVec τVec (m + 1)]; ring
    dsimp only [G]; rw [integral_const_mul, integral_sub (hS_int m) hB_int,
      show ∫ z, B z ∂μ = ∫ z in orthantPos K, B z from rfl,
      show ∫ z, S m z ∂μ = ∫ z in orthantPos K, S m z from rfl, hS_int_eq m, hdot]; ring
  have hB_eq : (∫ z in orthantPos K, B z) = ν₀ * densityLaplace P s -
      ∑ k : Fin K, deriv (fun x ↦ densityLaplace P (Function.update s k x)) (s k) := by
    have hB_split : B = fun z ↦ Real.exp (-(s ⬝ᵥ z)) * (ν₀ * P z) +
        ∑ k : Fin K, Real.exp (-(s ⬝ᵥ z)) * (z k * P z) := by
      ext z; dsimp only [B]; rw [add_mul, Finset.sum_mul, mul_add, Finset.mul_sum]
    have hderiv (k : Fin K) : (∫ z in orthantPos K, Real.exp (-(s ⬝ᵥ z)) * (z k * P z)) =
        -deriv (fun x ↦ densityLaplace P (Function.update s k x)) (s k) := by
      linarith [(hasDerivAt_densityLaplace_update hP_int hs k).deriv]
    rw [hB_split, integral_add h0_int (integrable_finsetSum Finset.univ fun k _ ↦ hzk_int k),
      integral_finsetSum Finset.univ fun k _ ↦ hzk_int k]
    change (∫ z in orthantPos K, Real.exp (-(s ⬝ᵥ z)) * (ν₀ * P z)) +
        ∑ k : Fin K, (∫ z in orthantPos K, Real.exp (-(s ⬝ᵥ z)) * (z k * P z)) = _
    rw [show (∫ z in orthantPos K, Real.exp (-(s ⬝ᵥ z)) * (ν₀ * P z)) =
        ν₀ * densityLaplace P s by
      rw [setIntegral_congr_fun (measurableSet_orthantPos K)
          (fun _ _ ↦ by ring : ∀ z ∈ orthantPos K,
            Real.exp (-(s ⬝ᵥ z)) * (ν₀ * P z) = ν₀ * (Real.exp (-(s ⬝ᵥ z)) * P z)),
        integral_const_mul, ← densityLaplace_def]]
    simp_rw [hderiv, Finset.sum_neg_distrib]; ring
  simp_rw [hG_int_eq, tsum_mul_right, hdrift_eq, hB_eq, nbdSeriesSum_def]; rfl

/-- Literal right-hand side printed in `\eqref{laplace:master}` (`20230501.v2.2.tex`, line 490),
applying $(\nu_0 - \sum_{k=1}^K \partial_{s_k})$ to
$(e^{-\boldsymbol{h}\cdot \boldsymbol{s}} - 1)\tilde{P}(\boldsymbol{s})$. -/
def hawkesLaplaceMasterLiteral {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ)
    (P_tilde : (Fin K → ℝ) → ℝ) (s : Fin K → ℝ) : ℝ :=
  -(∑ k : Fin K, (s k / τVec k) * deriv (fun x ↦ P_tilde (Function.update s k x)) (s k)) +
    ∑' m : ℕ, (1 / (((m + 1 : ℕ) : ℝ) * ω)) * (ω / (ω + 1)) ^ (m + 1) *
      (ν₀ * ((Real.exp (-(hawkesJumpVec nVec τVec (m + 1) ⬝ᵥ s)) - 1) * P_tilde s) -
        ∑ k : Fin K, deriv (fun x ↦
          (Real.exp (-(hawkesJumpVec nVec τVec (m + 1) ⬝ᵥ Function.update s k x)) - 1) *
            P_tilde (Function.update s k x)) (s k))

/-- Definitional unfolding of `HawkesNBD.hawkesLaplaceMasterLiteral`. -/
theorem hawkesLaplaceMasterLiteral_def {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ)
    (P_tilde : (Fin K → ℝ) → ℝ) (s : Fin K → ℝ) :
    hawkesLaplaceMasterLiteral ν₀ ω nVec τVec P_tilde s =
      -(∑ k : Fin K, (s k / τVec k) * deriv (fun x ↦ P_tilde (Function.update s k x)) (s k)) +
        ∑' m : ℕ, (1 / (((m + 1 : ℕ) : ℝ) * ω)) * (ω / (ω + 1)) ^ (m + 1) *
          (ν₀ * ((Real.exp (-(hawkesJumpVec nVec τVec (m + 1) ⬝ᵥ s)) - 1) * P_tilde s) -
            ∑ k : Fin K, deriv (fun x ↦
              (Real.exp (-(hawkesJumpVec nVec τVec (m + 1) ⬝ᵥ Function.update s k x)) - 1) *
                P_tilde (Function.update s k x)) (s k)) := rfl

private lemma hasSum_spurious_laplaceMaster {ω u : ℝ} (hω : 0 < ω) (hu : 0 ≤ u) :
    HasSum (fun m : ℕ ↦ (1 / (((m + 1 : ℕ) : ℝ) * ω)) * (ω / (ω + 1)) ^ (m + 1) *
        (((m + 1 : ℕ) : ℝ) * Real.exp (-((m + 1 : ℕ) : ℝ) * u)))
      (1 / ((ω + 1) * Real.exp u - ω)) := by
  let q : ℝ := (ω / (ω + 1)) * Real.exp (-u)
  have hq_lt : q < 1 := (mul_le_of_le_one_right (div_nonneg hω.le (by linarith))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))).trans_lt ((div_lt_one (by linarith)).mpr
    (by linarith))
  have hgeom := ((hasSum_geometric_of_lt_one
    (mul_nonneg (div_nonneg hω.le (by linarith)) (Real.exp_pos _).le) hq_lt).mul_left q).mul_left
    ω⁻¹
  have heq_fn : (fun m : ℕ ↦ ω⁻¹ * (q * q ^ m)) = fun m : ℕ ↦
      (1 / (((m + 1 : ℕ) : ℝ) * ω)) * (ω / (ω + 1)) ^ (m + 1) *
        (((m + 1 : ℕ) : ℝ) * Real.exp (-((m + 1 : ℕ) : ℝ) * u)) := funext fun m ↦ by
    rw [show Real.exp (-((m + 1 : ℕ) : ℝ) * u) = Real.exp (-u) ^ (m + 1) by
        rw [← Real.exp_nat_mul]; congr 1; ring,
      show q * q ^ m = (ω / (ω + 1)) ^ (m + 1) * Real.exp (-u) ^ (m + 1) by
        dsimp [q]; rw [← pow_succ', mul_pow]]
    field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m), hω.ne']
  have heq_sum : ω⁻¹ * (q * (1 - q)⁻¹) = 1 / ((ω + 1) * Real.exp u - ω) := by
    have hden1 : 1 - q ≠ 0 := sub_ne_zero.mpr hq_lt.ne'
    have hden2 : (ω + 1) * Real.exp u - ω ≠ 0 := by have := Real.one_le_exp hu; nlinarith
    dsimp only [q] at hden1 ⊢; rw [Real.exp_neg u] at hden1 ⊢
    field_simp [hω.ne', (Real.exp_pos u).ne', (by linarith : ω + 1 ≠ 0)] at hden1 ⊢
  rwa [heq_fn, heq_sum] at hgeom

/-- Exact product-rule identity for `hawkesLaplaceMasterLiteral` (`20230501.v2.2.tex`, line 490):
applying $(\nu_0 - \sum_k \partial_{s_k})$ to $(e^{-\boldsymbol{h}\cdot \boldsymbol{s}} - 1)
\tilde{P}(\boldsymbol{s})$ adds $(\sum_k n_k/\tau_k) / ((\omega + 1)\exp(\sum_k (n_k/\tau_k)s_k)
- \omega)\,\tilde{P}(\boldsymbol{s})$ to the true commuted Laplace master operator. -/
theorem hawkesLaplaceMasterLiteral_eq {K : ℕ} (ν₀ : ℝ) {ω : ℝ} (hω : 0 < ω)
    {nVec τVec : Fin K → ℝ} (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 < τVec k)
    {P_tilde : (Fin K → ℝ) → ℝ} {s : Fin K → ℝ} (hs : ∀ k, 0 ≤ s k)
    (hdiff : ∀ k, DifferentiableAt ℝ (fun x ↦ P_tilde (Function.update s k x)) (s k)) :
    hawkesLaplaceMasterLiteral ν₀ ω nVec τVec P_tilde s =
      (-(∑ k : Fin K, (s k / τVec k) *
          deriv (fun x ↦ P_tilde (Function.update s k x)) (s k)) +
        nbdSeriesSum ω (∑ k : Fin K, (nVec k / τVec k) * s k) *
          (ν₀ * P_tilde s -
            ∑ k : Fin K, deriv (fun x ↦ P_tilde (Function.update s k x)) (s k))) +
      ((∑ k : Fin K, nVec k / τVec k) /
        ((ω + 1) * Real.exp (∑ k : Fin K, (nVec k / τVec k) * s k) - ω)) * P_tilde s := by
  let u : ℝ := ∑ k : Fin K, (nVec k / τVec k) * s k
  have hu : 0 ≤ u := Finset.sum_nonneg fun k _ ↦ mul_nonneg (div_nonneg (hn k) (hτ k).le) (hs k)
  let c : ℕ → ℝ := fun m ↦ (1 / (((m + 1 : ℕ) : ℝ) * ω)) * (ω / (ω + 1)) ^ (m + 1)
  have hterm (m : ℕ) :
      c m * (ν₀ * ((Real.exp (-(hawkesJumpVec nVec τVec (m + 1) ⬝ᵥ s)) - 1) * P_tilde s) -
          ∑ k : Fin K, deriv (fun x ↦
            (Real.exp (-(hawkesJumpVec nVec τVec (m + 1) ⬝ᵥ Function.update s k x)) - 1) *
              P_tilde (Function.update s k x)) (s k)) =
        c m * (Real.exp (-((m + 1 : ℕ) : ℝ) * u) - 1) *
          (ν₀ * P_tilde s - ∑ k : Fin K, deriv (fun x ↦ P_tilde (Function.update s k x)) (s k)) +
        (∑ k : Fin K, nVec k / τVec k) * P_tilde s *
          (c m * (((m + 1 : ℕ) : ℝ) * Real.exp (-((m + 1 : ℕ) : ℝ) * u))) := by
    have hdot_s : -(hawkesJumpVec nVec τVec (m + 1) ⬝ᵥ s) = -((m + 1 : ℕ) : ℝ) * u := by
      simp only [dotProduct, hawkesJumpVec_apply, u, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hderiv_k (k : Fin K) :
        deriv (fun x ↦ (Real.exp (-(hawkesJumpVec nVec τVec (m + 1) ⬝ᵥ
            Function.update s k x)) - 1) * P_tilde (Function.update s k x)) (s k) =
          -(nVec k / τVec k) *
              (((m + 1 : ℕ) : ℝ) * Real.exp (-((m + 1 : ℕ) : ℝ) * u) * P_tilde s) +
            (Real.exp (-((m + 1 : ℕ) : ℝ) * u) - 1) *
              deriv (fun x ↦ P_tilde (Function.update s k x)) (s k) := by
      have hlin : HasDerivAt (fun x ↦ -(hawkesJumpVec nVec τVec (m + 1) ⬝ᵥ Function.update s k x))
          (-hawkesJumpVec nVec τVec (m + 1) k) (s k) := by
        refine (((hasDerivAt_id (s k)).const_mul (-hawkesJumpVec nVec τVec (m + 1) k)).const_add
          (-(∑ j ∈ Finset.univ.erase k, hawkesJumpVec nVec τVec (m + 1) j * s j)))
            |>.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_) |>.congr_deriv (by ring)
        rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self,
          Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
        simp only [id_eq]; ring
      have hexp1 : HasDerivAt (fun x ↦
          Real.exp (-(hawkesJumpVec nVec τVec (m + 1) ⬝ᵥ Function.update s k x)) - 1)
          (-hawkesJumpVec nVec τVec (m + 1) k *
            Real.exp (-(hawkesJumpVec nVec τVec (m + 1) ⬝ᵥ s))) (s k) := by
        refine (hlin.exp.sub_const 1).congr_deriv ?_; rw [Function.update_eq_self]; ring
      rw [(hexp1.fun_mul (hdiff k).hasDerivAt).deriv, Function.update_eq_self, hdot_s,
        hawkesJumpVec_apply]; ring
    have hsum_d : (∑ k : Fin K, deriv (fun x ↦
          (Real.exp (-(hawkesJumpVec nVec τVec (m + 1) ⬝ᵥ Function.update s k x)) - 1) *
            P_tilde (Function.update s k x)) (s k)) =
        -(∑ k : Fin K, nVec k / τVec k) *
            (((m + 1 : ℕ) : ℝ) * Real.exp (-((m + 1 : ℕ) : ℝ) * u) * P_tilde s) +
          (Real.exp (-((m + 1 : ℕ) : ℝ) * u) - 1) *
            ∑ k : Fin K, deriv (fun x ↦ P_tilde (Function.update s k x)) (s k) := by
      simp_rw [hderiv_k, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_neg_distrib,
        ← Finset.mul_sum]
    rw [hsum_d, hdot_s]; ring
  have hsum1 : HasSum (fun m : ℕ ↦ c m * (Real.exp (-((m + 1 : ℕ) : ℝ) * u) - 1) *
      (ν₀ * P_tilde s - ∑ k : Fin K, deriv (fun x ↦ P_tilde (Function.update s k x)) (s k)))
      (nbdSeriesSum ω u * (ν₀ * P_tilde s -
        ∑ k : Fin K, deriv (fun x ↦ P_tilde (Function.update s k x)) (s k))) := by
    have h1 : Summable (fun m : ℕ ↦ c m * (Real.exp (-((m + 1 : ℕ) : ℝ) * u) - 1)) := by
      refine Summable.of_norm_bounded ((summable_nbdJumpCoeff hω).mul_right 1) fun m ↦ ?_
      have hc_nn : 0 ≤ c m := by dsimp only [c]; positivity
      have hle : Real.exp (-((m + 1 : ℕ) : ℝ) * u) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hu)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc_nn]
      exact mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith [Real.exp_pos (-((m + 1 : ℕ) : ℝ) * u)], by linarith⟩) hc_nn
    simpa [nbdSeriesSum_def, c, u] using h1.hasSum.mul_right _
  have hsum2 := (hasSum_spurious_laplaceMaster hω hu).mul_left
    ((∑ k : Fin K, nVec k / τVec k) * P_tilde s)
  rw [hawkesLaplaceMasterLiteral_def, tsum_congr hterm, (hsum1.add hsum2).tsum_eq]; ring

private lemma integrableOn_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-c * u)) (Ioi 0) :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun (fun _ _ ↦ by simp [neg_mul])
    measurableSet_Ioi

private lemma integral_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-c * u) = c⁻¹ := by
  have hder : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -c⁻¹ * Real.exp (-c * x)) (Real.exp (-c * u)) u := fun u _ ↦ by
    refine (((((hasDerivAt_id u).const_mul (-c)).exp).const_mul (-c⁻¹))).congr_deriv ?_
    rw [id_eq]; field_simp [hc.ne']
  have htend : Tendsto (fun x : ℝ ↦ -c⁻¹ * Real.exp (-c * x)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_const_nhds (x := -c⁻¹)).mul
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)))
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto (by fun_prop : Continuous _).continuousWithinAt
    hder (integrableOn_exp_neg_mul_Ioi hc) htend

private lemma integrableOn_orthantPos_pi_prod : ∀ {K : ℕ} (f : Fin K → ℝ → ℝ),
    (∀ k, IntegrableOn (f k) (Ioi 0)) →
    IntegrableOn (fun z : Fin K → ℝ ↦ ∏ k : Fin K, f k (z k)) (orthantPos K) ∧
      (∫ z in orthantPos K, ∏ k : Fin K, f k (z k)) = ∏ k : Fin K, ∫ u in Ioi (0 : ℝ), f k u
  | 0, f, _ => by
    have huniv : orthantPos 0 = Set.univ := by ext z; simp
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      rw [volume_pi, Measure.pi_univ]; simp
    exact ⟨by simp [IntegrableOn, huniv], by simp [huniv, hvol, Measure.real]⟩
  | m + 1, f, hf => by
    obtain ⟨hm_int, hm_eq⟩ := integrableOn_orthantPos_pi_prod (fun j : Fin m ↦ f j.succ)
      fun j ↦ hf j.succ
    set e : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) (0 : Fin (m + 1))).symm
    have hem : MeasurePreserving e :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm _
    have he_pre : e ⁻¹' orthantPos (m + 1) = Ioi (0 : ℝ) ×ˢ orthantPos m := by
      ext p; simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply] using
        insertNth_mem_orthantPos_iff (0 : Fin (m + 1)) p.1 p.2
    have hprod_int : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ ∏ k : Fin (m + 1), f k (e p k))
        ((volume.restrict (Ioi 0)).prod (volume.restrict (orthantPos m))) :=
      ((hf 0).mul_prod hm_int).congr (ae_of_all _ fun p ↦ by
        dsimp only; rw [Fin.prod_univ_succ]; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply])
    have hF_int : IntegrableOn (fun z : Fin (m + 1) → ℝ ↦ ∏ k : Fin (m + 1), f k (z k))
        (orthantPos (m + 1)) := by
      have hiff := hem.integrableOn_comp_preimage e.measurableEmbedding (s := orthantPos (m + 1))
        (f := fun z : Fin (m + 1) → ℝ ↦ ∏ k : Fin (m + 1), f k (z k))
      rw [he_pre, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hiff
      exact hiff.mp hprod_int
    obtain ⟨_, hsplit⟩ := setIntegral_orthantPos_succAbove (0 : Fin (m + 1)) hF_int
    refine ⟨hF_int, ?_⟩
    rw [hsplit, setIntegral_congr_fun (measurableSet_orthantPos m) fun y _ ↦ ?_,
      integral_const_mul, hm_eq, Fin.prod_univ_succ]
    rw [← integral_mul_const]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      rw [Fin.prod_univ_succ]; simp [Fin.insertNth_apply_same]

private lemma integrableOn_one_sub_mul_exp_neg_mul_Ioi (τ c : ℝ) (hτ : 0 < τ) (hc : 1 < c) :
    IntegrableOn (fun u : ℝ ↦ ((1 - u) / τ) * Real.exp (-c * u)) (Ioi 0) := by
  refine ((integrableOn_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
    (2 / τ)).mono' (by fun_prop : Continuous fun u : ℝ ↦
      ((1 - u) / τ) * Real.exp (-c * u)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have h1u : |1 - u| ≤ 2 * Real.exp (u / 2) := abs_le.mpr
    ⟨by linarith [Real.add_one_le_exp (u / 2), Real.one_le_exp (by positivity : 0 ≤ u / 2)],
      by linarith [Real.one_le_exp (by positivity : 0 ≤ u / 2)]⟩
  have hexp_le : Real.exp (-c * u) ≤ Real.exp (-(1 / 2) * u) * Real.exp (-(u / 2)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hτ, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul (div_le_div_of_nonneg_right h1u hτ.le) hexp_le (Real.exp_pos _).le
    (by positivity)).trans_eq ?_
  rw [show (2 * Real.exp (u / 2) / τ) * (Real.exp (-(1 / 2) * u) * Real.exp (-(u / 2))) =
    (2 / τ) * Real.exp (-(1 / 2) * u) * (Real.exp (u / 2) * Real.exp (-(u / 2))) by ring,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma prodExpOrthant_laplace {K : ℕ} {s : Fin K → ℝ} (hs : ∀ k, -1 < s k) :
    let P₀ : (Fin K → ℝ) → ℝ := fun z ↦
      if (∀ k, 0 ≤ z k) then ∏ k : Fin K, Real.exp (-z k) else 0
    IntegrableOn (fun z ↦ Real.exp (-(s ⬝ᵥ z)) * P₀ z) (orthantPos K) ∧
      densityLaplace P₀ s = ∏ k : Fin K, (1 + s k)⁻¹ := by
  intro P₀
  obtain ⟨hint, heq⟩ := integrableOn_orthantPos_pi_prod (fun k u ↦ Real.exp (-(1 + s k) * u))
    fun k ↦ integrableOn_exp_neg_mul_Ioi (by linarith [hs k])
  have hcongr : ∀ z ∈ orthantPos K, Real.exp (-(s ⬝ᵥ z)) * P₀ z =
      ∏ k : Fin K, Real.exp (-(1 + s k) * z k) := fun z hz ↦ by
    rw [show P₀ z = ∏ k : Fin K, Real.exp (-z k) from ite_eq_left fun k ↦ (hz k).le,
      dotProduct, Real.exp_neg, ← Real.exp_neg, ← Finset.sum_neg_distrib, Real.exp_sum,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [← Real.exp_add]; congr 1; ring
  refine ⟨hint.congr_fun (fun z hz ↦ (hcongr z hz).symm) (measurableSet_orthantPos K), ?_⟩
  rw [densityLaplace_def, setIntegral_congr_fun (measurableSet_orthantPos K) hcongr, heq]
  exact Finset.prod_congr rfl fun k _ ↦ integral_exp_neg_mul_Ioi (by linarith [hs k])

private lemma prodExpOrthant_drift_int {K : ℕ} {τVec s : Fin K → ℝ} (hτ : ∀ k, 0 < τVec k)
    (hs : ∀ k, 0 < s k) (k : Fin K) :
    let P₀ : (Fin K → ℝ) → ℝ := fun z ↦
      if (∀ k, 0 ≤ z k) then ∏ k : Fin K, Real.exp (-z k) else 0
    IntegrableOn (fun z ↦ Real.exp (-(s ⬝ᵥ z)) *
      deriv (fun u ↦ (u / τVec k) * P₀ (Function.update z k u)) (z k)) (orthantPos K) := by
  intro P₀
  let f : Fin K → ℝ → ℝ := fun j u ↦
    if j = k then ((1 - u) / τVec k) * Real.exp (-(1 + s k) * u) else Real.exp (-(1 + s j) * u)
  obtain ⟨hprod, _⟩ := integrableOn_orthantPos_pi_prod f fun j ↦ by
    dsimp only [f]; split_ifs
    · exact integrableOn_one_sub_mul_exp_neg_mul_Ioi (τVec k) (1 + s k) (hτ k) (by linarith [hs k])
    · exact integrableOn_exp_neg_mul_Ioi (by linarith [hs j])
  refine hprod.congr_fun (fun z hz ↦ ?_) (measurableSet_orthantPos K)
  have hderiv_z : deriv (fun u ↦ (u / τVec k) * P₀ (Function.update z k u)) (z k) =
      ((1 - z k) / τVec k) * ∏ j : Fin K, Real.exp (-z j) := by
    have hev : (fun u ↦ (u / τVec k) * P₀ (Function.update z k u)) =ᶠ[𝓝 (z k)]
        fun u ↦ ((u / τVec k) * Real.exp (-u)) * ∏ j ∈ Finset.univ.erase k, Real.exp (-z j) := by
      filter_upwards [isOpen_Ioi.mem_nhds (hz k)] with u (hu : 0 < u)
      dsimp only [P₀]
      rw [ite_eq_left fun j ↦ (eq_or_ne j k).elim (fun h ↦ by simpa [h] using hu.le)
            (fun hjk ↦ by rw [Function.update_of_ne hjk]; exact (hz j).le),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self,
        Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]; ring
    have hd1 : HasDerivAt (fun u : ℝ ↦ (u / τVec k) * Real.exp (-u))
        (((1 - z k) / τVec k) * Real.exp (-z k)) (z k) := by
      refine (((hasDerivAt_id (z k)).div_const (τVec k)).mul
        (hasDerivAt_neg (z k)).exp).congr_deriv ?_
      rw [id_eq]; field_simp [(hτ k).ne']; ring
    rw [hev.deriv_eq, (hd1.mul_const _).deriv,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]; ring
  have h1 (j : Fin K) : f j (z j) =
      (if j = k then (1 - z k) / τVec k else 1) * (Real.exp (-(s j * z j)) * Real.exp (-z j)) := by
    dsimp only [f]; split_ifs with hj
    · subst hj; rw [← Real.exp_add]; congr 2; ring
    · rw [one_mul, ← Real.exp_add]; congr 1; ring
  dsimp only; rw [hderiv_z]
  simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ k),
    dotProduct, ← Finset.sum_neg_distrib, Real.exp_sum]; ring

/-- **Source discrepancy counterexample (`\eqref{laplace:master}`, `20230501.v2.2.tex`, line 490)**:
(1) for every smooth integrable nonnegative density `P` with `0 < densityLaplace P s`, the
literal line-490 RHS strictly exceeds the true Laplace transform of `hawkesMasterOp`; and
(2) on the normalized product-exponential density `P₀(z) = ∏ k, exp (-z k)` on `[0, ∞)^K`, `P₀`
satisfies every hypothesis of `integral_exp_neg_dotProduct_hawkesMasterOp`, `densityLaplace P₀ 0
= 1`, yet `hawkesLaplaceMasterLiteral ... (densityLaplace P₀) 0 = ∑ k, nVec k / τVec k > 0`
(violating `\partial_t \tilde{P}_t(0) = 0`) and strictly exceeds the true Laplace master operator
at every `∀ k, 0 < s k`. See `Papers/arxiv-2301.06726/README.md`. -/
theorem laplaceMaster_literal_operator_order_counterexample {K : ℕ} (ν₀ : ℝ) {ω : ℝ}
    (hω : 0 < ω) {nVec τVec : Fin K → ℝ} (hn : ∀ k, 0 ≤ nVec k) (hn_pos : ∃ k, 0 < nVec k)
    (hτ : ∀ k, 0 < τVec k) :
    (∀ {P : (Fin K → ℝ) → ℝ} {s : Fin K → ℝ},
      (∀ z, (∃ k, z k < 0) → P z = 0) → DifferentiableOn ℝ P (orthantPos K) →
      (∀ z ∈ orthantPos K, ∀ k, Tendsto (fun u ↦ u * P (Function.update z k u)) (𝓝[>] 0) (𝓝 0)) →
      IntegrableOn P (orthantPos K) → (∀ k, 0 < s k) →
      (∀ k, IntegrableOn (fun z ↦ Real.exp (-(s ⬝ᵥ z)) *
        deriv (fun u ↦ (u / τVec k) * P (Function.update z k u)) (z k)) (orthantPos K)) →
      0 < densityLaplace P s →
      (∫ z in orthantPos K, Real.exp (-(s ⬝ᵥ z)) * hawkesMasterOp ν₀ ω nVec τVec P z) <
        hawkesLaplaceMasterLiteral ν₀ ω nVec τVec (densityLaplace P) s) ∧
    (let P₀ : (Fin K → ℝ) → ℝ := fun z ↦
        if (∀ k, 0 ≤ z k) then ∏ k : Fin K, Real.exp (-z k) else 0;
      (∀ z, (∃ k, z k < 0) → P₀ z = 0) ∧ DifferentiableOn ℝ P₀ (orthantPos K) ∧
      (∀ z ∈ orthantPos K, ∀ k,
        Tendsto (fun u ↦ u * P₀ (Function.update z k u)) (𝓝[>] 0) (𝓝 0)) ∧
      IntegrableOn P₀ (orthantPos K) ∧ densityLaplace P₀ 0 = 1 ∧
      hawkesLaplaceMasterLiteral ν₀ ω nVec τVec (densityLaplace P₀) 0 =
        ∑ k : Fin K, nVec k / τVec k ∧
      0 < hawkesLaplaceMasterLiteral ν₀ ω nVec τVec (densityLaplace P₀) 0 ∧
      ∀ s : Fin K → ℝ, (∀ k, 0 < s k) →
        (∀ k, IntegrableOn (fun z ↦ Real.exp (-(s ⬝ᵥ z)) *
          deriv (fun u ↦ (u / τVec k) * P₀ (Function.update z k u)) (z k)) (orthantPos K)) ∧
        (∫ z in orthantPos K, Real.exp (-(s ⬝ᵥ z)) * hawkesMasterOp ν₀ ω nVec τVec P₀ z) <
          hawkesLaplaceMasterLiteral ν₀ ω nVec τVec (densityLaplace P₀) s) := by
  obtain ⟨k₀, hk₀⟩ := hn_pos
  have hsum_pos : 0 < ∑ k : Fin K, nVec k / τVec k :=
    Finset.sum_pos' (fun k _ ↦ div_nonneg (hn k) (hτ k).le)
      ⟨k₀, Finset.mem_univ _, div_pos hk₀ (hτ k₀)⟩
  have hgap_pos : ∀ {s : Fin K → ℝ}, (∀ k, 0 ≤ s k) →
      0 < (∑ k : Fin K, nVec k / τVec k) /
        ((ω + 1) * Real.exp (∑ k : Fin K, (nVec k / τVec k) * s k) - ω) := fun {s} hs ↦ by
    have hu : 0 ≤ ∑ k : Fin K, (nVec k / τVec k) * s k :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (div_nonneg (hn k) (hτ k).le) (hs k)
    have : 1 ≤ Real.exp (∑ k : Fin K, (nVec k / τVec k) * s k) := Real.one_le_exp hu
    exact div_pos hsum_pos (by nlinarith)
  refine ⟨fun {P s} hP_supp hP_diff hP_zero hP_int hs hP_deriv_int hs_pos ↦ ?_, ?_⟩
  · rw [integral_exp_neg_dotProduct_hawkesMasterOp ν₀ ω hω hn hτ hP_supp hP_diff hP_zero hP_int
        hs hP_deriv_int, hawkesLaplaceMasterLiteral_eq ν₀ hω hn hτ (fun k ↦ (hs k).le)
        fun k ↦ (hasDerivAt_densityLaplace_update hP_int hs k).differentiableAt]
    linarith [mul_pos (hgap_pos fun k ↦ (hs k).le) hs_pos]
  · intro P₀
    have hP₀_supp : ∀ z, (∃ k, z k < 0) → P₀ z = 0 := fun z ⟨k, hk⟩ ↦
      ite_eq_right fun h ↦ absurd (h k) hk.not_ge
    have hP₀_diff : DifferentiableOn ℝ P₀ (orthantPos K) :=
      (by fun_prop : Differentiable ℝ fun z : Fin K → ℝ ↦
        ∏ k : Fin K, Real.exp (-z k)).differentiableOn.congr fun z hz ↦
          ite_eq_left fun k ↦ (hz k).le
    have hP₀_zero : ∀ z ∈ orthantPos K, ∀ k,
        Tendsto (fun u ↦ u * P₀ (Function.update z k u)) (𝓝[>] 0) (𝓝 0) := fun z hz k ↦ by
      have hc : ContinuousAt (fun u : ℝ ↦ u * ∏ j : Fin K, Real.exp (-(Function.update z k u j)))
          0 := by fun_prop
      exact (by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto (fun u ↦ u * ∏ j : Fin K, Real.exp (-(Function.update z k u j)))
          (𝓝[>] 0) (𝓝 0)).congr' (Eventually.mono self_mem_nhdsWithin fun u (hu : 0 < u) ↦
        congrArg (u * ·) (ite_eq_left fun j ↦ (eq_or_ne j k).elim
          (fun h ↦ by simpa [h] using hu.le)
          fun hjk ↦ by rw [Function.update_of_ne hjk]; exact (hz j).le).symm)
    have hP₀_0 := prodExpOrthant_laplace (K := K) (s := 0) fun _ ↦ by norm_num
    have hP₀_int : IntegrableOn P₀ (orthantPos K) := by simpa using hP₀_0.1
    have hP₀_zero_lap : densityLaplace P₀ 0 = 1 := by simpa using hP₀_0.2
    have hdiff_zero (k : Fin K) : DifferentiableAt ℝ
        (fun x ↦ densityLaplace P₀ (Function.update (fun _ ↦ 0) k x)) 0 := by
      refine (((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).fun_inv
        (by norm_num)).differentiableAt.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (-1 : ℝ) < 0)] with x (hx : -1 < x)
      have hup (j : Fin K) : -1 < Function.update (fun _ : Fin K ↦ (0 : ℝ)) k x j := by
        rcases eq_or_ne j k with rfl | hjk <;> simp [*]
      rw [(prodExpOrthant_laplace hup).2,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self,
        Finset.prod_eq_one fun j hj ↦ by
          simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)], mul_one]; rfl
    have hlit_zero : hawkesLaplaceMasterLiteral ν₀ ω nVec τVec (densityLaplace P₀) 0 =
        ∑ k : Fin K, nVec k / τVec k := by
      rw [show (0 : Fin K → ℝ) = fun _ ↦ 0 from rfl,
        hawkesLaplaceMasterLiteral_eq ν₀ hω hn hτ (fun _ ↦ le_rfl) hdiff_zero,
        show (fun _ : Fin K ↦ (0 : ℝ)) = (0 : Fin K → ℝ) from rfl, hP₀_zero_lap]; simp
    refine ⟨hP₀_supp, hP₀_diff, hP₀_zero, hP₀_int, hP₀_zero_lap, hlit_zero, hlit_zero ▸ hsum_pos,
      fun s hs ↦ ?_⟩
    have hs_pos : 0 < densityLaplace P₀ s := by
      rw [(prodExpOrthant_laplace fun k ↦ by linarith [hs k]).2]
      exact Finset.prod_pos fun k _ ↦ inv_pos.mpr (by linarith [hs k])
    refine ⟨fun k ↦ prodExpOrthant_drift_int hτ hs k, ?_⟩
    rw [integral_exp_neg_dotProduct_hawkesMasterOp ν₀ ω hω hn hτ hP₀_supp hP₀_diff hP₀_zero
        hP₀_int hs (fun k ↦ prodExpOrthant_drift_int hτ hs k),
      hawkesLaplaceMasterLiteral_eq ν₀ hω hn hτ (fun k ↦ (hs k).le)
        fun k ↦ (hasDerivAt_densityLaplace_update hP₀_int hs k).differentiableAt]
    linarith [mul_pos (hgap_pos fun k ↦ (hs k).le) hs_pos]

private lemma exists_pos_half_le_orthantPos {K : ℕ} {s : Fin K → ℝ} (hs : s ∈ orthantPos K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k : Fin K, 2 * δ ≤ s k := by
  cases K with
  | zero => exact ⟨1, one_pos, fun k ↦ Fin.elim0 k⟩
  | succ m =>
    refine ⟨(Finset.univ.inf' Finset.univ_nonempty s) / 2, ?_, fun k ↦ ?_⟩
    · exact half_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hs k)
    · have hle : Finset.univ.inf' Finset.univ_nonempty s ≤ s k :=
        Finset.inf'_le s (Finset.mem_univ k)
      linarith

private lemma opNorm_proj_le_one {K : ℕ} (k : Fin K) :
    ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa [one_mul] using norm_le_pi_norm v k

private lemma hasFDerivAt_densityLaplace_orthantPos {K : ℕ} {P : (Fin K → ℝ) → ℝ}
    (hP_int : IntegrableOn P (orthantPos K)) {s : Fin K → ℝ} (hs : s ∈ orthantPos K) :
    HasFDerivAt (densityLaplace P)
      (∑ k : Fin K, (-∫ z in orthantPos K, Real.exp (-(s ⬝ᵥ z)) * (z k * P z)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k) s := by
  let μ := volume.restrict (orthantPos K)
  let proj : Fin K → ((Fin K → ℝ) →L[ℝ] ℝ) := fun k ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k
  let F : (Fin K → ℝ) → (Fin K → ℝ) → ℝ := fun x z ↦ Real.exp (-(x ⬝ᵥ z)) * P z
  let F' : (Fin K → ℝ) → (Fin K → ℝ) → ((Fin K → ℝ) →L[ℝ] ℝ) := fun x z ↦
    ∑ k : Fin K, (-z k * Real.exp (-(x ⬝ᵥ z)) * P z) • proj k
  obtain ⟨δ, hδ, hδ_le⟩ := exists_pos_half_le_orthantPos hs
  have hball_gt : ∀ {x : Fin K → ℝ}, x ∈ Metric.ball s δ → ∀ k : Fin K, δ < x k := by
    intro x hx k
    have hdist : |x k - s k| < δ := by
      rw [Metric.mem_ball, dist_eq_norm] at hx
      exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm (x - s) k).trans_lt hx
    linarith [(abs_lt.mp hdist).1, hδ_le k]
  have hF_meas : ∀ᶠ x in 𝓝 s, AEStronglyMeasurable (F x) μ := Eventually.of_forall fun x ↦
    ((by fun_prop : Continuous fun z : Fin K → ℝ ↦
      Real.exp (-(x ⬝ᵥ z))).aestronglyMeasurable).mul hP_int.1
  have hF_int : Integrable (F s) μ :=
    (integrableOn_exp_neg_dot_const_mul 1 hP_int hs).congr (ae_of_all _ fun z ↦ by
      dsimp only [F]; ring)
  have hF'_meas : AEStronglyMeasurable (F' s) μ :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
      (((by fun_prop : Continuous fun z : Fin K → ℝ ↦
        -z k * Real.exp (-(s ⬝ᵥ z))).aestronglyMeasurable).mul hP_int.1).smul_const (proj k)
  have h_bound : ∀ᵐ z ∂μ, ∀ x ∈ Metric.ball s δ, ‖F' x z‖ ≤ ((K : ℝ) * δ⁻¹) * ‖P z‖ := by
    filter_upwards [ae_restrict_mem (measurableSet_orthantPos K)] with z hz x hx
    have hx_pos : ∀ k, 0 < x k := fun k ↦ hδ.trans (hball_gt hx k)
    calc ‖F' x z‖ ≤ ∑ k : Fin K, ‖(-z k * Real.exp (-(x ⬝ᵥ z)) * P z) • proj k‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k : Fin K, δ⁻¹ * ‖P z‖ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, show -z k * Real.exp (-(x ⬝ᵥ z)) * P z =
            -(z k * Real.exp (-(x ⬝ᵥ z))) * P z by ring, abs_mul, abs_neg]
          have hle := coord_mul_exp_neg_dot_le (fun j ↦ (hz j).le) (hx_pos k)
            (fun j ↦ (hx_pos j).le)
          have hinv : (x k)⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ (hball_gt hx k).le
          calc |z k * Real.exp (-(x ⬝ᵥ z))| * |P z| * ‖proj k‖
              ≤ (x k)⁻¹ * |P z| * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_right hle (abs_nonneg _)) (opNorm_proj_le_one k)
                  (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr (hx_pos k).le) (abs_nonneg _))
            _ ≤ δ⁻¹ * ‖P z‖ := by
                rw [mul_one, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_right hinv (abs_nonneg _)
      _ = ((K : ℝ) * δ⁻¹) * ‖P z‖ := by simp [mul_assoc]
  have h_diff : ∀ᵐ z ∂μ, ∀ x ∈ Metric.ball s δ,
      HasFDerivAt (fun x' ↦ F x' z) (F' x z) x := ae_of_all μ fun z x _ ↦ by
    let Lz : (Fin K → ℝ) →L[ℝ] ℝ := ∑ k : Fin K, (-z k) • proj k
    have hLz : (fun x' : Fin K → ℝ ↦ -(x' ⬝ᵥ z)) = fun x' ↦ Lz x' := funext fun x' ↦ by
      simp only [Lz, proj, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        dotProduct, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hlin : HasFDerivAt (fun x' : Fin K → ℝ ↦ -(x' ⬝ᵥ z)) Lz x := by
      rw [hLz]; exact Lz.hasFDerivAt
    have hF_fd := (hlin.exp).mul_const (P z)
    have hEq : (P z • (Real.exp (-(x ⬝ᵥ z)) • Lz)) = F' x z := by
      ext v
      simp only [Lz, F', proj, FunLike.coe_smul, FunLike.coe_sum,
        Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rwa [hEq] at hF_fd
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds s hδ)
    hF_meas hF_int hF'_meas h_bound (hP_int.norm.const_mul _) h_diff
  have hint_eq : (∫ z, F' s z ∂μ) =
      ∑ k : Fin K, (-∫ z in orthantPos K, Real.exp (-(s ⬝ᵥ z)) * (z k * P z)) • proj k := by
    have hterm_int (k : Fin K) :
        Integrable (fun z ↦ (-z k * Real.exp (-(s ⬝ᵥ z)) * P z) • proj k) μ :=
      ((integrableOn_exp_neg_dot_coord_mul hP_int hs k).neg.congr (ae_of_all _ fun z ↦ by
        dsimp only [Pi.neg_apply]; ring)).smul_const (proj k)
    rw [show (∫ z, F' s z ∂μ) = ∑ k : Fin K, ∫ z, (-z k * Real.exp (-(s ⬝ᵥ z)) * P z) • proj k ∂μ
        from integral_finsetSum Finset.univ fun k _ ↦ hterm_int k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_smul_const, ← integral_neg]
    congr 1; exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
  rwa [hint_eq] at hmain

private lemma continuousAt_integral_exp_neg_dot_coord_mul {K : ℕ} {P : (Fin K → ℝ) → ℝ}
    (hP_int : IntegrableOn P (orthantPos K)) {s : Fin K → ℝ} (hs : s ∈ orthantPos K) (k : Fin K) :
    ContinuousAt (fun x : Fin K → ℝ ↦ ∫ z in orthantPos K, Real.exp (-(x ⬝ᵥ z)) * (z k * P z))
      s := by
  let μ := volume.restrict (orthantPos K)
  obtain ⟨δ, hδ, hδ_le⟩ := exists_pos_half_le_orthantPos hs
  refine continuousAt_of_dominated (bound := fun z ↦ δ⁻¹ * ‖P z‖) ?_ ?_ (hP_int.norm.const_mul δ⁻¹)
    ?_
  · exact Eventually.of_forall fun x ↦
      ((by fun_prop : Continuous fun z : Fin K → ℝ ↦
        Real.exp (-(x ⬝ᵥ z)) * z k).aestronglyMeasurable).mul hP_int.1 |>.congr
        (ae_of_all _ fun z ↦ by dsimp only [Pi.mul_apply]; ring)
  · filter_upwards [Metric.ball_mem_nhds s hδ] with x hx
    filter_upwards [ae_restrict_mem (measurableSet_orthantPos K)] with z hz
    have hx_gt (j : Fin K) : δ < x j := by
      have hdist : |x j - s j| < δ := by
        rw [Metric.mem_ball, dist_eq_norm] at hx
        exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm (x - s) j).trans_lt hx
      linarith [(abs_lt.mp hdist).1, hδ_le j]
    have hx_pos (j : Fin K) : 0 < x j := hδ.trans (hx_gt j)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show Real.exp (-(x ⬝ᵥ z)) * (z k * P z) =
      (z k * Real.exp (-(x ⬝ᵥ z))) * P z by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((coord_mul_exp_neg_dot_le (fun j ↦ (hz j).le) (hx_pos k) (fun j ↦ (hx_pos j).le)).trans
        (inv_anti₀ hδ (hx_gt k).le)) (abs_nonneg _)
  · exact ae_of_all μ fun z ↦ (by fun_prop : Continuous fun x : Fin K → ℝ ↦
      Real.exp (-(x ⬝ᵥ z)) * (z k * P z)).continuousAt

/-- `C¹` regularity of `densityLaplace P` on the open positive orthant `orthantPos K`, together
with identification of its directional Fréchet derivatives along `Pi.single k 1` and its
coordinate partial derivatives. -/
theorem contDiffOn_densityLaplace_orthantPos {K : ℕ} {P : (Fin K → ℝ) → ℝ}
    (hP_int : IntegrableOn P (orthantPos K)) :
    ContDiffOn ℝ 1 (densityLaplace P) (orthantPos K) ∧
      ∀ s ∈ orthantPos K, ∀ k : Fin K,
        fderiv ℝ (densityLaplace P) s (Pi.single k 1) =
          deriv (fun x ↦ densityLaplace P (Function.update s k x)) (s k) := by
  have hfderiv_eq (s : Fin K → ℝ) (hs : s ∈ orthantPos K) :
      fderiv ℝ (densityLaplace P) s =
        ∑ k : Fin K, (-∫ z in orthantPos K, Real.exp (-(s ⬝ᵥ z)) * (z k * P z)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k :=
    (hasFDerivAt_densityLaplace_orthantPos hP_int hs).fderiv
  have hcont : ContinuousOn (fderiv ℝ (densityLaplace P)) (orthantPos K) := by
    intro s hs
    have hcont_sum : ContinuousAt
        (fun x : Fin K → ℝ ↦ ∑ k : Fin K,
          (-∫ z in orthantPos K, Real.exp (-(x ⬝ᵥ z)) * (z k * P z)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k) s := by
      have hterm (k : Fin K) : ContinuousAt
          (fun x : Fin K → ℝ ↦
            (-∫ z in orthantPos K, Real.exp (-(x ⬝ᵥ z)) * (z k * P z)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k) s :=
        (continuousAt_integral_exp_neg_dot_coord_mul hP_int hs k).neg.smul continuousAt_const
      exact tendsto_finsetSum Finset.univ fun k _ ↦ hterm k
    exact hcont_sum.continuousWithinAt.congr
      (fun x hx ↦ hfderiv_eq x hx) (hfderiv_eq s hs)
  have hdiff : DifferentiableOn ℝ (densityLaplace P) (orthantPos K) := fun s hs ↦
    (hasFDerivAt_densityLaplace_orthantPos hP_int hs).differentiableAt.differentiableWithinAt
  have hC1 : ContDiffOn ℝ 1 (densityLaplace P) (orthantPos K) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl,
      contDiffOn_succ_iff_fderivWithin (isOpen_orthantPos K).uniqueDiffOn]
    refine ⟨hdiff, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hcont.congr fun x hx ↦ fderivWithin_of_isOpen (isOpen_orthantPos K) hx
  refine ⟨hC1, fun s hs k ↦ ?_⟩
  rw [hfderiv_eq s hs, (hasDerivAt_densityLaplace_update hP_int hs k).deriv]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Strict positivity of `densityLaplace P` on `orthantPos K` for any nonnegative integrable
density `P` with strictly positive total mass on `orthantPos K`. -/
theorem densityLaplace_pos_of_nonneg {K : ℕ} {P : (Fin K → ℝ) → ℝ}
    (hP_int : IntegrableOn P (orthantPos K))
    (hP_nonneg : ∀ z ∈ orthantPos K, 0 ≤ P z)
    (hP_pos : 0 < ∫ z in orthantPos K, P z) :
    ∀ s ∈ orthantPos K, 0 < densityLaplace P s := by
  intro s hs
  have hnonneg : 0 ≤ densityLaplace P s :=
    setIntegral_nonneg (measurableSet_orthantPos K) fun z hz ↦
      mul_nonneg (Real.exp_pos _).le (hP_nonneg z hz)
  refine lt_of_le_of_ne hnonneg (fun hzero ↦ ?_)
  have hint : IntegrableOn (fun z ↦ Real.exp (-(s ⬝ᵥ z)) * P z) (orthantPos K) :=
    (integrableOn_exp_neg_dot_const_mul 1 hP_int hs).congr (ae_of_all _ fun z ↦ by simp)
  have hae_nn : 0 ≤ᵐ[volume.restrict (orthantPos K)] fun z ↦ Real.exp (-(s ⬝ᵥ z)) * P z :=
    (ae_restrict_mem (measurableSet_orthantPos K)).mono fun z hz ↦
      mul_nonneg (Real.exp_pos _).le (hP_nonneg z hz)
  have hae_zero : (fun z ↦ Real.exp (-(s ⬝ᵥ z)) * P z) =ᵐ[volume.restrict (orthantPos K)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hae_nn hint).mp hzero.symm
  have hP_ae_zero : P =ᵐ[volume.restrict (orthantPos K)] 0 :=
    hae_zero.mono fun z hz ↦ (mul_eq_zero.mp hz).resolve_left (Real.exp_pos _).ne'
  have hP_int_zero : ∫ z in orthantPos K, P z = 0 := by
    rw [integral_congr_ae hP_ae_zero]
    simp
  linarith

/-- End-to-end stationary Laplace PDE bridge: if a smooth integrable density `P` satisfies the
stationary master equation `hawkesMasterOp ν₀ ω nVec τVec P z = 0` on `orthantPos K`, then its
Laplace transform `densityLaplace P` satisfies the steady-state `K`-dimensional Laplace PDE on
`orthantPos K` in Fréchet-derivative form, matching `lagrangeCharpit_steadyState` and
`lagrangeCharpit_steadyState_K`. -/
theorem densityLaplace_steadyState_pde {K : ℕ} (ν₀ ω : ℝ) {nVec τVec : Fin K → ℝ}
    (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 < τVec k) {P : (Fin K → ℝ) → ℝ}
    (hP_supp : ∀ z, (∃ k, z k < 0) → P z = 0)
    (hP_diff : DifferentiableOn ℝ P (orthantPos K))
    (hP_zero : ∀ z ∈ orthantPos K, ∀ k,
      Tendsto (fun u ↦ u * P (Function.update z k u)) (𝓝[>] 0) (𝓝 0))
    (hP_int : IntegrableOn P (orthantPos K))
    (hP_deriv_int : ∀ s ∈ orthantPos K, ∀ k, IntegrableOn (fun z ↦ Real.exp (-(s ⬝ᵥ z)) *
      deriv (fun u ↦ (u / τVec k) * P (Function.update z k u)) (z k)) (orthantPos K))
    (hP_stat : ∀ z ∈ orthantPos K, hawkesMasterOp ν₀ ω nVec τVec P z = 0) :
    ∀ s ∈ orthantPos K,
      -(∑ k : Fin K, (s k / τVec k) * fderiv ℝ (densityLaplace P) s (Pi.single k 1)) +
        nbdSeriesSum ω (∑ k : Fin K, (nVec k / τVec k) * s k) *
          (ν₀ * densityLaplace P s -
            ∑ k : Fin K, fderiv ℝ (densityLaplace P) s (Pi.single k 1)) = 0 := by
  intro s hs
  have hfderiv := (contDiffOn_densityLaplace_orthantPos hP_int).2 s hs
  simp_rw [hfderiv]
  have hduality := integral_exp_neg_dotProduct_hawkesMasterOp ν₀ ω hω hn hτ hP_supp hP_diff
    hP_zero hP_int hs (hP_deriv_int s hs)
  have hzero : ∫ z in orthantPos K, Real.exp (-(s ⬝ᵥ z)) * hawkesMasterOp ν₀ ω nVec τVec P z =
      0 := by
    rw [setIntegral_congr_fun (measurableSet_orthantPos K) fun z hz ↦ by
      rw [hP_stat z hz, mul_zero]]
    exact integral_zero _ _
  linarith

end MasterAndLaplace

end Papers.arxiv_2301_06726.HawkesNBD
