module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clarice Poon, Gabriel Peyré,
   "Super-resolved Lasso", arXiv:2311.09928v1, https://arxiv.org/abs/2311.09928v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09928.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# SR-Lasso Taylor Remainder, Multivariate Metric, and Continuous Basis Pursuit

Formalizes the first-order Taylor expansion and quantitative remainder bound for the 1D
super-resolved Lasso forward model (Section 2.2), the multivariate Riemannian metric
`𝔤_x = ∇φ(x)^* ∇φ(x)` and its kernel curvature identities (Section 2.3), and the Continuous
Basis Pursuit (C-BP) reformulation as positive Lasso together with the third-order Taylor
asymptotics and failure of `(IC_h)` for fine grids (Section 6.1).

## Main declarations

- `srTaylorRemainder`, `sum_smul_shift_eq_groupOp_add_srTaylorRemainder`,
  `srShift_eq_of_shift_param`, `abs_srShift_le`, `norm_taylor_remainder_one_le`,
  `norm_srTaylorRemainder_le`, `norm_srTaylorRemainder_le_of_abs_le`: SR-Lasso Taylor
  expansion, shift recovery, and `O(h²)` remainder bounds.
- `multiMetric`, `multiMetric_adjoint`, `inner_multiMetric_eq`, `inner_multiMetric_self`,
  `inner_multiMetric_self_nonneg`, `inner_fderiv_self_eq_zero`,
  `iteratedDeriv_two_kernel_left`, `deriv_deriv_kernel_cross`, `eq_normmultivar_identities`,
  `multiMetric_finOne_eq_smul`, `fderiv_finOne_normalized`: multivariate metric `𝔤_x`, kernel
  derivative identities (`eq:normmultivar`), and 1D normalization recovery
  (`eq:normalizing-psi`).
- `IsCBPFeasible`, `cbpObj`, `cbpPosOp`, `cbpPosLassoObj`, `cbpFromPos`, `cbpToPos`,
  `cbpObj_eq_cbpPosLassoObj`, `isCBPMinimizer_iff_isCBPPosLassoMinimizer`: C-BP objective,
  positive-Lasso reformulation (`eq:cbp`), and exact equivalence.
- `SatisfiesCBPICh`, `cbp_taylor_plus_isBigO`, `cbp_taylor_minus_isBigO`,
  `exists_cbp_ic_violation`, `not_satisfiesCBPICh_of_iteratedDeriv_three_ne_zero`: C-BP dual
  certificate Taylor expansions and failure of `(IC_h)` when `η_V'''(x_0) ≠ 0`.

## Source correspondence

- `arXiv:2311.09928`, Section 2 (`sections/super-resolve-lasso.tex`: `eq:taylorexp`,
  `eq:remainder`, `eq:recovering-measure`, `sec:multidim`, `eq:normmultivar`).
- `arXiv:2311.09928`, Section 6.1 (`sections/cBP.tex`: `eq:cbp`, `cond:ICh`).

## Formalization notes

- In `sections/cBP.tex` (lines 32–36), the second displayed Taylor expansion evaluates `η_V'` at
  `x_i + h` instead of `x_i - h`, and the cubic term signs in both lines are reversed: the true
  expansions are `η_V(x_i + h) - (h/2) η_V'(x_i + h) = 1 - (h³/12) η_V'''(x_i) + O(h⁴)` and
  `η_V(x_i - h) + (h/2) η_V'(x_i - h) = 1 + (h³/12) η_V'''(x_i) + O(h⁴)`. The instability
  conclusion when `η_V'''(x_i) ≠ 0` remains valid and is proved here. See
  `Papers/arxiv-2311.09928/README.md#formalization-notes`.
-/

namespace Papers.arxiv_2311_09928

open scoped RealInnerProductSpace
open Asymptotics Filter Set

public section

/-! ### Section 2.2: SR-Lasso Taylor Expansion, Shift Recovery, and Remainder Bounds -/

section SRTaylorRemainder

variable {ι : Type*}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- First-order Taylor remainder `w = ∑_{j ∈ I} a_j φ(x_j + t_j) - ∑_{j ∈ I} a_j φ(x_j) -
∑_{j ∈ I} a_j t_j φ'(x_j)` from `eq:taylorexp` and `eq:remainder`. -/
noncomputable def srTaylorRemainder (φ : ℝ → H) (I : Finset ι) (xGrid a t : ι → ℝ) : H :=
  (∑ j ∈ I, a j • φ (xGrid j + t j)) - (∑ j ∈ I, a j • φ (xGrid j)) -
    (∑ j ∈ I, (a j * t j) • deriv φ (xGrid j))

lemma srTaylorRemainder_def (φ : ℝ → H) (I : Finset ι) (xGrid a t : ι → ℝ) :
    srTaylorRemainder φ I xGrid a t =
      (∑ j ∈ I, a j • φ (xGrid j + t j)) - (∑ j ∈ I, a j • φ (xGrid j)) -
        (∑ j ∈ I, (a j * t j) • deriv φ (xGrid j)) := by
  rfl

/-- Exact decomposition `∑_{j ∈ I} a_j φ(x_j + t_j) = Γ (a, b) + w` under the SR-Lasso
reparameterization `b_j = a_j t_j ‖φ'(x_j)‖ / τ` (`eq:taylorexp`). -/
theorem sum_smul_shift_eq_groupOp_add_srTaylorRemainder [Fintype ι] (φ : ℝ → H)
    (I : Finset ι) (xGrid a b t : ι → ℝ) {τ : ℝ} (hτ : τ ≠ 0)
    (ha_supp : ∀ j ∉ I, a j = 0) (hb_supp : ∀ j ∉ I, b j = 0)
    (hb_eq : ∀ j ∈ I, b j = a j * t j * ‖deriv φ (xGrid j)‖ / τ)
    (hφ'_ne : ∀ j ∈ I, deriv φ (xGrid j) ≠ 0) :
    (∑ j ∈ I, a j • φ (xGrid j + t j)) =
      groupOp (discretizedGamma (srAtoms φ τ) xGrid) (srPack a b) +
        srTaylorRemainder φ I xGrid a t := by
  have hOp : groupOp (discretizedGamma (srAtoms φ τ) xGrid) (srPack a b) =
      (∑ j ∈ I, a j • φ (xGrid j)) + (∑ j ∈ I, (a j * t j) • deriv φ (xGrid j)) := by
    rw [groupOp_apply, ← Finset.sum_add_distrib]
    have hsub : ∑ j : ι, discretizedGamma (srAtoms φ τ) xGrid j (srPack a b j) =
        ∑ j ∈ I, discretizedGamma (srAtoms φ τ) xGrid j (srPack a b j) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ I) fun j _ hj ↦ ?_
      rw [discretizedGamma_apply, discretizedBlockOp_apply, Fin.sum_univ_two,
        srPack_apply_zero, srPack_apply_one, ha_supp j hj, hb_supp j hj]
      simp
    rw [hsub]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [discretizedGamma_apply, discretizedBlockOp_apply, Fin.sum_univ_two,
      srPack_apply_zero, srPack_apply_one, srAtoms_zero, srAtoms_one, normalizedDeriv_def,
      smul_smul, smul_smul, hb_eq j hj]
    congr 2
    have hnorm : ‖deriv φ (xGrid j)‖ ≠ 0 := norm_ne_zero_iff.mpr (hφ'_ne j hj)
    field_simp [hτ, hnorm]
  rw [hOp, srTaylorRemainder_def]
  abel

/-- Exact shift recovery formula `t_j = τ b_j / (a_j ‖φ'(x_j)‖)` (`eq:recovering-measure`). -/
theorem srShift_eq_of_shift_param (φ : ℝ → H) {τ x a b t : ℝ} (hτ : τ ≠ 0)
    (ha : a ≠ 0) (hφ' : deriv φ x ≠ 0) (hb : b = a * t * ‖deriv φ x‖ / τ) :
    srShift φ τ x a b = t := by
  have hnorm : ‖deriv φ x‖ ≠ 0 := norm_ne_zero_iff.mpr hφ'
  rw [srShift_def, hb]
  field_simp [hτ, ha, hnorm]

/-- If `|b| ≤ |a| h ‖φ'(x)‖ / τ`, then the recovered shift satisfies `|srShift φ τ x a b| ≤ h`. -/
theorem abs_srShift_le (φ : ℝ → H) {τ x a b h : ℝ} (hτ : 0 < τ)
    (ha : a ≠ 0) (hφ' : deriv φ x ≠ 0) (hb : |b| ≤ |a| * h * ‖deriv φ x‖ / τ) :
    |srShift φ τ x a b| ≤ h := by
  have hnorm : 0 < ‖deriv φ x‖ := norm_pos_iff.mpr hφ'
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  rw [srShift_def, abs_div, abs_mul, abs_mul, abs_of_pos hτ, abs_of_pos hnorm,
    div_le_iff₀ (mul_pos ha_pos hnorm)]
  have hb' : |b| * τ ≤ |a| * h * ‖deriv φ x‖ := (le_div_iff₀ hτ).mp hb
  linarith

/-- Single-point first-order Taylor remainder bound: if `φ` is `C^2` with `‖φ''(ξ)‖ ≤ M₂`
everywhere, then `‖φ(x₀ + t) - φ(x₀) - t φ'(x₀)‖ ≤ (M₂ / 2) t²` for all `t : ℝ`. -/
theorem norm_taylor_remainder_one_le {φ : ℝ → H} (hφ : ContDiff ℝ 2 φ) {M2 : ℝ}
    (hM2 : ∀ ξ : ℝ, ‖iteratedDeriv 2 φ ξ‖ ≤ M2) (x₀ t : ℝ) :
    ‖φ (x₀ + t) - φ x₀ - t • deriv φ x₀‖ ≤ (M2 / 2) * t ^ 2 := by
  have hM2_nonneg : 0 ≤ M2 := le_trans (norm_nonneg _) (hM2 0)
  rcases eq_or_ne t 0 with rfl | ht
  · simp [add_zero, sub_self, zero_smul, norm_zero]
  · set u : H := φ (x₀ + t) - φ x₀ - t • deriv φ x₀
    by_cases hu : u = 0
    · rw [hu, norm_zero]
      positivity
    · let g : ℝ → ℝ := fun s ↦ ⟪u, φ s⟫
      have hφd : Differentiable ℝ φ := hφ.differentiable (by decide)
      have hφ'd : Differentiable ℝ (deriv φ) := by
        have h := hφ.differentiable_iteratedDeriv' 1
        rwa [iteratedDeriv_one] at h
      have hg : ContDiff ℝ 2 g := (innerSL ℝ u).contDiff.comp hφ
      have hg1 : ∀ s : ℝ, deriv g s = ⟪u, deriv φ s⟫ := fun s ↦ by
        have hd : HasDerivAt g (⟪u, deriv φ s⟫) s := by
          simpa [g, inner_zero_left] using (hasDerivAt_const s u).inner ℝ (hφd s).hasDerivAt
        exact hd.deriv
      have hg2 : ∀ s : ℝ, iteratedDeriv 2 g s = ⟪u, iteratedDeriv 2 φ s⟫ := fun s ↦ by
        rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
        have heq : deriv g = fun y ↦ ⟪u, deriv φ y⟫ := funext hg1
        rw [heq]
        have hd : HasDerivAt (fun y ↦ ⟪u, deriv φ y⟫) ⟪u, deriv (deriv φ) s⟫ s := by
          simpa [inner_zero_left] using (hasDerivAt_const s u).inner ℝ (hφ'd s).hasDerivAt
        exact hd.deriv
      have hne : x₀ ≠ x₀ + t := fun h ↦ ht (by linarith)
      obtain ⟨ξ, _, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := g)
        (x := x₀ + t) (x₀ := x₀) (n := 1) hne hg.contDiffOn
      have huniq : UniqueDiffOn ℝ (uIcc x₀ (x₀ + t)) := uniqueDiffOn_uIcc hne
      have htaylor : taylorWithinEval g 1 (uIcc x₀ (x₀ + t)) x₀ (x₀ + t) =
          g x₀ + t * deriv g x₀ := by
        rw [taylorWithinEval_succ, taylor_within_zero_eval]
        have hd1 : iteratedDerivWithin 1 g (uIcc x₀ (x₀ + t)) x₀ = deriv g x₀ := by
          rw [iteratedDerivWithin_eq_iteratedDeriv huniq
            (hg.contDiffAt.of_le (by decide)) left_mem_uIcc, iteratedDeriv_one]
        rw [hd1]
        simp [add_sub_cancel_left]
      have hlhs : g (x₀ + t) - (g x₀ + t * deriv g x₀) = ‖u‖ ^ 2 := by
        simp only [g, hg1, u]
        rw [← real_inner_self_eq_norm_sq, inner_sub_right, inner_sub_right, inner_smul_right]
        ring
      rw [htaylor, hlhs, hg2 ξ] at hlag
      have hrhs : ⟪u, iteratedDeriv 2 φ ξ⟫ * (x₀ + t - x₀) ^ (1 + 1) / ((1 + 1 : ℕ).factorial : ℝ) ≤
          ‖u‖ * ((M2 / 2) * t ^ 2) := by
        have hcs : ⟪u, iteratedDeriv 2 φ ξ⟫ ≤ ‖u‖ * M2 :=
          (real_inner_le_norm u (iteratedDeriv 2 φ ξ)).trans
            (mul_le_mul_of_nonneg_left (hM2 ξ) (norm_nonneg u))
        have hfac : ((1 + 1 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
        rw [add_sub_cancel_left, hfac]
        have hsq : 0 ≤ t ^ 2 := sq_nonneg t
        nlinarith
      have hsq_le : ‖u‖ ^ 2 ≤ ‖u‖ * ((M2 / 2) * t ^ 2) := hlag ▸ hrhs
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      nlinarith

/-- Quantitative Taylor remainder bound (`eq:remainder`):
`‖srTaylorRemainder φ I xGrid a t‖ ≤ (M₂ / 2) ∑_{j ∈ I} |a_j| t_j²`. -/
theorem norm_srTaylorRemainder_le {φ : ℝ → H} (hφ : ContDiff ℝ 2 φ) {M2 : ℝ}
    (hM2 : ∀ ξ : ℝ, ‖iteratedDeriv 2 φ ξ‖ ≤ M2) (I : Finset ι) (xGrid a t : ι → ℝ) :
    ‖srTaylorRemainder φ I xGrid a t‖ ≤ (M2 / 2) * ∑ j ∈ I, |a j| * t j ^ 2 := by
  have hrew : srTaylorRemainder φ I xGrid a t =
      ∑ j ∈ I, a j • (φ (xGrid j + t j) - φ (xGrid j) - t j • deriv φ (xGrid j)) := by
    rw [srTaylorRemainder_def, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_sub, smul_sub, smul_smul]
  rw [hrew, Finset.mul_sum]
  calc
    ‖∑ j ∈ I, a j • (φ (xGrid j + t j) - φ (xGrid j) - t j • deriv φ (xGrid j))‖
        ≤ ∑ j ∈ I, ‖a j • (φ (xGrid j + t j) - φ (xGrid j) - t j • deriv φ (xGrid j))‖ :=
      norm_sum_le _ _
    _ = ∑ j ∈ I, |a j| * ‖φ (xGrid j + t j) - φ (xGrid j) - t j • deriv φ (xGrid j)‖ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ j ∈ I, |a j| * ((M2 / 2) * t j ^ 2) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (norm_taylor_remainder_one_le hφ hM2 (xGrid j) (t j))
        (abs_nonneg _)
    _ = ∑ j ∈ I, M2 / 2 * (|a j| * t j ^ 2) := by
      refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Uniform-shift Taylor remainder bound: if `|t_j| ≤ T` for all `j ∈ I`, then
`‖srTaylorRemainder φ I xGrid a t‖ ≤ (M₂ / 2) (∑_{j ∈ I} |a_j|) T²`. -/
theorem norm_srTaylorRemainder_le_of_abs_le {φ : ℝ → H} (hφ : ContDiff ℝ 2 φ) {M2 : ℝ}
    (hM2 : ∀ ξ : ℝ, ‖iteratedDeriv 2 φ ξ‖ ≤ M2) (I : Finset ι) (xGrid a t : ι → ℝ)
    {T : ℝ} (ht : ∀ j ∈ I, |t j| ≤ T) :
    ‖srTaylorRemainder φ I xGrid a t‖ ≤ (M2 / 2) * (∑ j ∈ I, |a j|) * T ^ 2 := by
  have hM2_nonneg : 0 ≤ M2 := le_trans (norm_nonneg _) (hM2 0)
  have hbase := norm_srTaylorRemainder_le hφ hM2 I xGrid a t
  have hsum : ∑ j ∈ I, |a j| * t j ^ 2 ≤ (∑ j ∈ I, |a j|) * T ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hsq : t j ^ 2 ≤ T ^ 2 := by
      rw [← sq_abs (t j)]
      exact pow_le_pow_left₀ (abs_nonneg _) (ht j hj) 2
    exact mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
  calc
    ‖srTaylorRemainder φ I xGrid a t‖ ≤ (M2 / 2) * ∑ j ∈ I, |a j| * t j ^ 2 := hbase
    _ ≤ (M2 / 2) * ((∑ j ∈ I, |a j|) * T ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (M2 / 2) * (∑ j ∈ I, |a j|) * T ^ 2 := by ring

end SRTaylorRemainder

/-! ### Section 2.3: Multivariate Metric and Kernel Curvature Identities -/

section MultivariateMetric

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Multivariate metric `𝔤_x = (Dφ(x))^* Dφ(x)` on `ℝ^d` (`sec:multidim`), whose `(i, j)`-entry
is `⟪∂_i φ(x), ∂_j φ(x)⟫`. -/
noncomputable def multiMetric {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → H)
    (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (fderiv ℝ φ x).adjoint.comp (fderiv ℝ φ x)

lemma multiMetric_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → H)
    (x : EuclideanSpace ℝ (Fin d)) :
    multiMetric φ x = (fderiv ℝ φ x).adjoint.comp (fderiv ℝ φ x) := by
  rfl

@[simp]
lemma multiMetric_apply {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → H)
    (x v : EuclideanSpace ℝ (Fin d)) :
    multiMetric φ x v = (fderiv ℝ φ x).adjoint (fderiv ℝ φ x v) := by
  rfl

/-- `multiMetric φ x` is self-adjoint on `EuclideanSpace ℝ (Fin d)`. -/
theorem multiMetric_adjoint {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → H)
    (x : EuclideanSpace ℝ (Fin d)) :
    (multiMetric φ x).adjoint = multiMetric φ x := by
  rw [multiMetric_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

/-- Bilinear form identity `⟪v, 𝔤_x w⟫ = ⟪Dφ(x) v, Dφ(x) w⟫`. -/
theorem inner_multiMetric_eq {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → H)
    (x v w : EuclideanSpace ℝ (Fin d)) :
    ⟪v, multiMetric φ x w⟫ = ⟪fderiv ℝ φ x v, fderiv ℝ φ x w⟫ := by
  rw [multiMetric_apply, ContinuousLinearMap.adjoint_inner_right]

/-- Quadratic form identity `⟪v, 𝔤_x v⟫ = ‖Dφ(x) v‖²`. -/
theorem inner_multiMetric_self {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → H)
    (x v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, multiMetric φ x v⟫ = ‖fderiv ℝ φ x v‖ ^ 2 := by
  rw [inner_multiMetric_eq, real_inner_self_eq_norm_sq]

/-- Positive semidefiniteness `0 ≤ ⟪v, 𝔤_x v⟫`. -/
theorem inner_multiMetric_self_nonneg {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → H)
    (x v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪v, multiMetric φ x v⟫ := by
  rw [inner_multiMetric_self]
  exact sq_nonneg _

omit [CompleteSpace H] in
private lemma hasDerivAt_comp_line {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → H}
    (hφ : Differentiable ℝ φ) (x v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ φ (x + s • v)) (fderiv ℝ φ (x + t • v) v) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  exact (hφ (x + t • v)).hasFDerivAt.comp_hasDerivAt t hline

omit [CompleteSpace H] in
/-- For a unit-norm feature map `⟪φ(x), φ(x)⟫ = 1`, every directional derivative `Dφ(x) v` is
orthogonal to `φ(x)`. -/
theorem inner_fderiv_self_eq_zero {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → H}
    (hφ : Differentiable ℝ φ) (hnorm : ∀ x, ⟪φ x, φ x⟫ = 1)
    (x v : EuclideanSpace ℝ (Fin d)) :
    ⟪fderiv ℝ φ x v, φ x⟫ = 0 := by
  have hline := hasDerivAt_comp_line hφ x v 0
  have hd1 : HasDerivAt (fun t : ℝ ↦ ⟪φ (x + t • v), φ (x + t • v)⟫)
      (⟪φ x, fderiv ℝ φ x v⟫ + ⟪fderiv ℝ φ x v, φ x⟫) 0 := by
    simpa [zero_smul, add_zero] using hline.inner ℝ hline
  have hd2 : HasDerivAt (fun t : ℝ ↦ ⟪φ (x + t • v), φ (x + t • v)⟫) 0 0 := by
    have hconst : (fun t : ℝ ↦ ⟪φ (x + t • v), φ (x + t • v)⟫) = fun _ ↦ (1 : ℝ) := by
      ext t; exact hnorm (x + t • v)
    rw [hconst]
    exact hasDerivAt_const (0 : ℝ) (1 : ℝ)
  have heq := hd1.unique hd2
  have hcomm : ⟪φ x, fderiv ℝ φ x v⟫ = ⟪fderiv ℝ φ x v, φ x⟫ := real_inner_comm _ _
  linarith

/-- Second directional derivative of `K(·, x) = ⟪φ(·), φ(x)⟫` along `v` at `x`:
`∂_t²|_{t=0} ⟪φ(x + t v), φ(x)⟫ = -⟪v, 𝔤_x v⟫` (`eq:normmultivar`). -/
theorem iteratedDeriv_two_kernel_left {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → H}
    (hφ : ContDiff ℝ 2 φ) (hnorm : ∀ x, ⟪φ x, φ x⟫ = 1)
    (x v : EuclideanSpace ℝ (Fin d)) :
    iteratedDeriv 2 (fun t : ℝ ↦ ⟪φ (x + t • v), φ x⟫) 0 = -⟪v, multiMetric φ x v⟫ := by
  have hφd : Differentiable ℝ φ := hφ.differentiable (by decide)
  let g : ℝ → H := fun t ↦ φ (x + t • v)
  have hg : ContDiff ℝ 2 g := hφ.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hg' : ∀ t : ℝ, deriv g t = fderiv ℝ φ (x + t • v) v := fun t ↦
    (hasDerivAt_comp_line hφd x v t).deriv
  have hgd : Differentiable ℝ g := hg.differentiable (by decide)
  have hg'd : Differentiable ℝ (deriv g) := by
    have h := hg.differentiable_iteratedDeriv' 1
    rwa [iteratedDeriv_one] at h
  have horth : ∀ t : ℝ, ⟪deriv g t, g t⟫ = 0 := fun t ↦ by
    rw [hg' t]
    exact inner_fderiv_self_eq_zero hφd hnorm (x + t • v) v
  have hd_orth1 : HasDerivAt (fun t : ℝ ↦ ⟪deriv g t, g t⟫)
      (⟪deriv g 0, deriv g 0⟫ + ⟪deriv (deriv g) 0, g 0⟫) 0 :=
    (hg'd 0).hasDerivAt.inner ℝ (hgd 0).hasDerivAt
  have hd_orth2 : HasDerivAt (fun t : ℝ ↦ ⟪deriv g t, g t⟫) 0 0 := by
    rw [show (fun t : ℝ ↦ ⟪deriv g t, g t⟫) = fun _ ↦ (0 : ℝ) from funext horth]
    exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hsum_zero : ⟪deriv g 0, deriv g 0⟫ + ⟪deriv (deriv g) 0, g 0⟫ = 0 :=
    hd_orth1.unique hd_orth2
  have hfirst : deriv (fun t : ℝ ↦ ⟪g t, φ x⟫) = fun t ↦ ⟪deriv g t, φ x⟫ := by
    ext t
    simpa [inner_zero_right] using ((hgd t).hasDerivAt.inner ℝ (hasDerivAt_const t (φ x))).deriv
  have hsecond : deriv (fun t : ℝ ↦ ⟪deriv g t, φ x⟫) 0 = ⟪deriv (deriv g) 0, φ x⟫ := by
    simpa [inner_zero_right] using
      ((hg'd 0).hasDerivAt.inner ℝ (hasDerivAt_const (0 : ℝ) (φ x))).deriv
  have hiter : iteratedDeriv 2 (fun t : ℝ ↦ ⟪g t, φ x⟫) 0 = ⟪deriv (deriv g) 0, φ x⟫ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hfirst, hsecond]
  have hg0 : g 0 = φ x := by simp [g]
  have hg'0 : deriv g 0 = fderiv ℝ φ x v := by simpa [zero_smul, add_zero] using hg' 0
  rw [show (fun t : ℝ ↦ ⟪φ (x + t • v), φ x⟫) = fun t ↦ ⟪g t, φ x⟫ from rfl, hiter,
    inner_multiMetric_eq]
  rw [hg0, hg'0] at hsum_zero
  linarith

/-- Mixed directional derivative `∂_t|_{0} ∂_s|_{0} ⟪φ(x + t v), φ(x + s w)⟫ = ⟪v, 𝔤_x w⟫`
(`eq:normmultivar`). -/
theorem deriv_deriv_kernel_cross {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → H}
    (hφ : Differentiable ℝ φ) (x v w : EuclideanSpace ℝ (Fin d)) :
    deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦ ⟪φ (x + t • v), φ (x + s • w)⟫) 0) 0 =
      ⟪v, multiMetric φ x w⟫ := by
  have hinner : (fun t : ℝ ↦ deriv (fun s : ℝ ↦ ⟪φ (x + t • v), φ (x + s • w)⟫) 0) =
      fun t ↦ ⟪φ (x + t • v), fderiv ℝ φ x w⟫ := by
    ext t
    have hline := hasDerivAt_comp_line hφ x w 0
    have hd : HasDerivAt (fun s : ℝ ↦ ⟪φ (x + t • v), φ (x + s • w)⟫)
        ⟪φ (x + t • v), fderiv ℝ φ x w⟫ 0 := by
      simpa [inner_zero_left, zero_smul, add_zero] using
        (hasDerivAt_const (0 : ℝ) (φ (x + t • v))).inner ℝ hline
    exact hd.deriv
  rw [hinner, inner_multiMetric_eq]
  have hline := hasDerivAt_comp_line hφ x v 0
  have hd : HasDerivAt (fun t : ℝ ↦ ⟪φ (x + t • v), fderiv ℝ φ x w⟫)
      ⟪fderiv ℝ φ x v, fderiv ℝ φ x w⟫ 0 := by
    simpa [inner_zero_right, zero_smul, add_zero] using
      hline.inner ℝ (hasDerivAt_const (0 : ℝ) (fderiv ℝ φ x w))
  exact hd.deriv

/-- Combined `eq:normmultivar` identity: for a `C^2` unit-norm feature map `φ`,
`-∂_1² K(x, x)[v, v] = ∂_1 ∂_2 K(x, x)[v, v] = ⟪v, 𝔤_x v⟫ = ‖Dφ(x) v‖²`. -/
theorem eq_normmultivar_identities {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → H}
    (hφ : ContDiff ℝ 2 φ) (hnorm : ∀ x, ⟪φ x, φ x⟫ = 1)
    (x v : EuclideanSpace ℝ (Fin d)) :
    -iteratedDeriv 2 (fun t : ℝ ↦ ⟪φ (x + t • v), φ x⟫) 0 = ⟪v, multiMetric φ x v⟫ ∧
      deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦ ⟪φ (x + t • v), φ (x + s • v)⟫) 0) 0 =
        ⟪v, multiMetric φ x v⟫ ∧
      ⟪v, multiMetric φ x v⟫ = ‖fderiv ℝ φ x v‖ ^ 2 := by
  refine ⟨?_, ?_, inner_multiMetric_self φ x v⟩
  · rw [iteratedDeriv_two_kernel_left hφ hnorm x v, neg_neg]
  · exact deriv_deriv_kernel_cross (hφ.differentiable (by decide)) x v v

omit [CompleteSpace H] in
private lemma fderiv_finOne_apply {φ : ℝ → H} {x : ℝ} (hφ : DifferentiableAt ℝ φ x)
    (v : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 1) ↦ φ (u 0)) (EuclideanSpace.single 0 x) v =
      (v 0) • deriv φ x := by
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hfun : (fun u : EuclideanSpace ℝ (Fin 1) ↦ φ (u 0)) = φ ∘ proj0 := rfl
  have hx0 : proj0 (EuclideanSpace.single 0 x) = x := by simp [proj0]
  have hf : HasFDerivAt (φ ∘ proj0)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv φ x)).comp proj0)
      (EuclideanSpace.single 0 x) := by
    have hφf : HasFDerivAt φ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv φ x))
        (proj0 (EuclideanSpace.single 0 x)) := by
      rw [hx0]
      exact hφ.hasDerivAt.hasFDerivAt
    exact hφf.comp (EuclideanSpace.single 0 x) proj0.hasFDerivAt
  rw [hfun, hf.fderiv]
  simp [proj0]

/-- Reduction to 1D (`d = 1`): `multiMetric` acts on `EuclideanSpace ℝ (Fin 1)` as scalar
multiplication by `‖φ'(x)‖²`. -/
theorem multiMetric_finOne_eq_smul {φ : ℝ → H} {x : ℝ} (hφ : DifferentiableAt ℝ φ x) :
    multiMetric (fun u : EuclideanSpace ℝ (Fin 1) ↦ φ (u 0)) (EuclideanSpace.single 0 x) =
      (‖deriv φ x‖ ^ 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℝ
  intro w
  rw [inner_multiMetric_eq, fderiv_finOne_apply hφ w, fderiv_finOne_apply hφ v,
    inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq,
    smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
    PiLp.inner_apply, Fin.sum_univ_one]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

omit [CompleteSpace H] in
/-- Applying `Dφ(x)` to `𝔤_x^{-1/2} e_0 = ‖φ'(x)‖⁻¹ e_0` in dimension `d = 1` recovers the
1D normalized derivative `normalizedDeriv φ x` (`eq:normalizing-psi`). -/
theorem fderiv_finOne_normalized {φ : ℝ → H} {x : ℝ} (hφ : DifferentiableAt ℝ φ x) :
    fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 1) ↦ φ (u 0)) (EuclideanSpace.single 0 x)
        ((‖deriv φ x‖)⁻¹ • EuclideanSpace.single 0 (1 : ℝ)) =
      normalizedDeriv φ x := by
  rw [fderiv_finOne_apply hφ, normalizedDeriv_def]
  simp

end MultivariateMetric

/-! ### Section 6.1: Continuous Basis Pursuit (C-BP) and Failure of `(IC_h)` -/

section ContinuousBasisPursuit

variable {ι : Type*}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Feasibility predicate for Continuous Basis Pursuit (C-BP): `a ≥ 0` and `|b_i| ≤ (h/2) a_i`. -/
def IsCBPFeasible (h : ℝ) (a b : ι → ℝ) : Prop :=
  (∀ i : ι, 0 ≤ a i) ∧ ∀ i : ι, |b i| ≤ (h / 2) * a i

lemma isCBPFeasible_iff (h : ℝ) (a b : ι → ℝ) :
    IsCBPFeasible h a b ↔ (∀ i : ι, 0 ≤ a i) ∧ ∀ i : ι, |b i| ≤ (h / 2) * a i := by
  rfl

/-- Constrained C-BP objective `(1/2) ‖y - Φ_X a - Φ_X' b‖² + λ ‖a‖₁` (`sections/cBP.tex`). -/
noncomputable def cbpObj [Fintype ι] (φ : ℝ → H) (xGrid : ι → ℝ) (lam : ℝ) (y : H)
    (a b : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖y - (∑ i : ι, a i • φ (xGrid i)) - (∑ i : ι, b i • deriv φ (xGrid i))‖ ^ 2 +
    lam * ∑ i : ι, |a i|

lemma cbpObj_def [Fintype ι] (φ : ℝ → H) (xGrid : ι → ℝ) (lam : ℝ) (y : H) (a b : ι → ℝ) :
    cbpObj φ xGrid lam y a b =
      (1 / 2 : ℝ) * ‖y - (∑ i : ι, a i • φ (xGrid i)) - (∑ i : ι, b i • deriv φ (xGrid i))‖ ^ 2 +
        lam * ∑ i : ι, |a i| := by
  rfl

/-- Positive-Lasso forward operator `A_h (r, l) = ∑_i (r_i (φ(x_i) + (h/2) φ'(x_i)) +
l_i (φ(x_i) - (h/2) φ'(x_i)))` from `eq:cbp`. -/
noncomputable def cbpPosOp [Fintype ι] (φ : ℝ → H) (xGrid : ι → ℝ) (h : ℝ)
    (r l : ι → ℝ) : H :=
  ∑ i : ι, (r i • (φ (xGrid i) + (h / 2) • deriv φ (xGrid i)) +
    l i • (φ (xGrid i) - (h / 2) • deriv φ (xGrid i)))

lemma cbpPosOp_def [Fintype ι] (φ : ℝ → H) (xGrid : ι → ℝ) (h : ℝ) (r l : ι → ℝ) :
    cbpPosOp φ xGrid h r l =
      ∑ i : ι, (r i • (φ (xGrid i) + (h / 2) • deriv φ (xGrid i)) +
        l i • (φ (xGrid i) - (h / 2) • deriv φ (xGrid i))) := by
  rfl

/-- Positive-Lasso reformulation objective `λ ‖r‖₁ + λ ‖l‖₁ + (1/2) ‖y - A_h (r, l)‖²`
(`eq:cbp`). -/
noncomputable def cbpPosLassoObj [Fintype ι] (φ : ℝ → H) (xGrid : ι → ℝ) (h lam : ℝ) (y : H)
    (r l : ι → ℝ) : ℝ :=
  lam * (∑ i : ι, |r i|) + lam * (∑ i : ι, |l i|) +
    (1 / 2 : ℝ) * ‖y - cbpPosOp φ xGrid h r l‖ ^ 2

lemma cbpPosLassoObj_def [Fintype ι] (φ : ℝ → H) (xGrid : ι → ℝ) (h lam : ℝ) (y : H)
    (r l : ι → ℝ) :
    cbpPosLassoObj φ xGrid h lam y r l =
      lam * (∑ i : ι, |r i|) + lam * (∑ i : ι, |l i|) +
        (1 / 2 : ℝ) * ‖y - cbpPosOp φ xGrid h r l‖ ^ 2 := by
  rfl

/-- Forward change of variables `(r, l) ↦ (r + l, (h/2)(r - l))` from `eq:cbp`. -/
noncomputable def cbpFromPos (h : ℝ) (r l : ι → ℝ) : (ι → ℝ) × (ι → ℝ) :=
  (fun i ↦ r i + l i, fun i ↦ (h / 2) * (r i - l i))

/-- Inverse change of variables `(a, b) ↦ ((a + (2/h) b)/2, (a - (2/h) b)/2)` for `eq:cbp`. -/
noncomputable def cbpToPos (h : ℝ) (a b : ι → ℝ) : (ι → ℝ) × (ι → ℝ) :=
  (fun i ↦ (a i + (2 / h) * b i) / 2, fun i ↦ (a i - (2 / h) * b i) / 2)

/-- Nonnegative `(r, l)` maps under `cbpFromPos h` to a C-BP feasible pair `(a, b)`. -/
theorem cbpFromPos_feasible {h : ℝ} (hh : 0 < h) {r l : ι → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hl : ∀ i, 0 ≤ l i) :
    IsCBPFeasible h (cbpFromPos h r l).1 (cbpFromPos h r l).2 := by
  refine ⟨fun i ↦ add_nonneg (hr i) (hl i), fun i ↦ ?_⟩
  dsimp [cbpFromPos]
  rw [abs_mul, abs_of_pos (by positivity : 0 < h / 2)]
  have habs : |r i - l i| ≤ r i + l i := abs_le.mpr ⟨by linarith [hr i], by linarith [hl i]⟩
  exact mul_le_mul_of_nonneg_left habs (by positivity)

/-- Every C-BP feasible pair `(a, b)` maps under `cbpToPos h` to a nonnegative pair `(r, l)`. -/
theorem cbpToPos_nonneg {h : ℝ} (hh : 0 < h) {a b : ι → ℝ} (hfeas : IsCBPFeasible h a b) :
    (∀ i, 0 ≤ (cbpToPos h a b).1 i) ∧ ∀ i, 0 ≤ (cbpToPos h a b).2 i := by
  obtain ⟨_, hb⟩ := (isCBPFeasible_iff h a b).mp hfeas
  constructor <;> intro i
  · dsimp [cbpToPos]
    have h1 := (abs_le.mp (hb i)).1
    have h2 : -a i ≤ (2 / h) * b i := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / h)
      have hsimp : (2 / h) * -((h / 2) * a i) = -a i := by field_simp [ne_of_gt hh]
      linarith
    linarith
  · dsimp [cbpToPos]
    have h1 := (abs_le.mp (hb i)).2
    have h2 : (2 / h) * b i ≤ a i := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / h)
      have hsimp : (2 / h) * ((h / 2) * a i) = a i := by field_simp [ne_of_gt hh]
      linarith
    linarith

/-- Left inverse identity `cbpFromPos h (cbpToPos h a b) = (a, b)` for `h ≠ 0`. -/
theorem cbpFromPos_cbpToPos {h : ℝ} (hh : h ≠ 0) (a b : ι → ℝ) :
    cbpFromPos h (cbpToPos h a b).1 (cbpToPos h a b).2 = (a, b) := by
  ext i <;> dsimp [cbpFromPos, cbpToPos]
  · ring
  · field_simp [hh]
    ring

/-- Right inverse identity `cbpToPos h (cbpFromPos h r l) = (r, l)` for `h ≠ 0`. -/
theorem cbpToPos_cbpFromPos {h : ℝ} (hh : h ≠ 0) (r l : ι → ℝ) :
    cbpToPos h (cbpFromPos h r l).1 (cbpFromPos h r l).2 = (r, l) := by
  ext i <;> dsimp [cbpFromPos, cbpToPos] <;> field_simp [hh] <;> ring

/-- Exact forward-operator identity `Φ_X a + Φ_X' b = A_h (r, l)` under `cbpFromPos`. -/
theorem cbpOp_eq_cbpPosOp [Fintype ι] (φ : ℝ → H) (xGrid : ι → ℝ) (h : ℝ) (r l : ι → ℝ) :
    (∑ i : ι, (cbpFromPos h r l).1 i • φ (xGrid i)) +
        (∑ i : ι, (cbpFromPos h r l).2 i • deriv φ (xGrid i)) =
      cbpPosOp φ xGrid h r l := by
  rw [cbpPosOp_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp [cbpFromPos]
  rw [add_smul, smul_add, smul_sub, mul_sub, sub_smul, smul_smul, smul_smul]
  have h1 : (h / 2 * r i) • deriv φ (xGrid i) = (r i * (h / 2)) • deriv φ (xGrid i) := by
    rw [mul_comm]
  have h2 : (h / 2 * l i) • deriv φ (xGrid i) = (l i * (h / 2)) • deriv φ (xGrid i) := by
    rw [mul_comm]
  rw [h1, h2]
  abel

/-- Objective-value equivalence between constrained C-BP and positive Lasso (`eq:cbp`). -/
theorem cbpObj_eq_cbpPosLassoObj [Fintype ι] (φ : ℝ → H) (xGrid : ι → ℝ) (h lam : ℝ) (y : H)
    {r l : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (hl : ∀ i, 0 ≤ l i) :
    cbpObj φ xGrid lam y (cbpFromPos h r l).1 (cbpFromPos h r l).2 =
      cbpPosLassoObj φ xGrid h lam y r l := by
  rw [cbpObj_def, cbpPosLassoObj_def]
  have hfit : y - (∑ i : ι, (cbpFromPos h r l).1 i • φ (xGrid i)) -
      (∑ i : ι, (cbpFromPos h r l).2 i • deriv φ (xGrid i)) = y - cbpPosOp φ xGrid h r l := by
    rw [sub_sub, cbpOp_eq_cbpPosOp]
  have hpen : ∑ i : ι, |(cbpFromPos h r l).1 i| = (∑ i : ι, |r i|) + (∑ i : ι, |l i|) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [cbpFromPos]
    rw [abs_of_nonneg (add_nonneg (hr i) (hl i)), abs_of_nonneg (hr i), abs_of_nonneg (hl i)]
  rw [hfit, hpen]
  ring

/-- Predicate that `(a, b)` minimizes the constrained C-BP problem. -/
def IsCBPMinimizer [Fintype ι] (φ : ℝ → H) (xGrid : ι → ℝ) (h lam : ℝ) (y : H)
    (a b : ι → ℝ) : Prop :=
  IsCBPFeasible h a b ∧
    ∀ a' b' : ι → ℝ, IsCBPFeasible h a' b' →
      cbpObj φ xGrid lam y a b ≤ cbpObj φ xGrid lam y a' b'

/-- Predicate that `(r, l)` minimizes the positive-Lasso C-BP reformulation (`eq:cbp`). -/
def IsCBPPosLassoMinimizer [Fintype ι] (φ : ℝ → H) (xGrid : ι → ℝ) (h lam : ℝ) (y : H)
    (r l : ι → ℝ) : Prop :=
  ((∀ i, 0 ≤ r i) ∧ (∀ i, 0 ≤ l i)) ∧
    ∀ r' l' : ι → ℝ, (∀ i, 0 ≤ r' i) → (∀ i, 0 ≤ l' i) →
      cbpPosLassoObj φ xGrid h lam y r l ≤ cbpPosLassoObj φ xGrid h lam y r' l'

/-- Exact equivalence of global minimizers between constrained C-BP and positive Lasso (`eq:cbp`)
for `h > 0`. -/
theorem isCBPMinimizer_iff_isCBPPosLassoMinimizer [Fintype ι] (φ : ℝ → H) (xGrid : ι → ℝ)
    {h : ℝ} (hh : 0 < h) (lam : ℝ) (y : H) (r l : ι → ℝ) :
    ((∀ i, 0 ≤ r i) ∧ (∀ i, 0 ≤ l i) ∧
        IsCBPMinimizer φ xGrid h lam y (cbpFromPos h r l).1 (cbpFromPos h r l).2) ↔
      IsCBPPosLassoMinimizer φ xGrid h lam y r l := by
  constructor
  · rintro ⟨hr, hl, _, hmin⟩
    refine ⟨⟨hr, hl⟩, fun r' l' hr' hl' ↦ ?_⟩
    rw [← cbpObj_eq_cbpPosLassoObj φ xGrid h lam y hr hl,
      ← cbpObj_eq_cbpPosLassoObj φ xGrid h lam y hr' hl']
    exact hmin _ _ (cbpFromPos_feasible hh hr' hl')
  · rintro ⟨⟨hr, hl⟩, hmin⟩
    refine ⟨hr, hl, cbpFromPos_feasible hh hr hl, fun a' b' hfeas' ↦ ?_⟩
    obtain ⟨hr', hl'⟩ := cbpToPos_nonneg hh hfeas'
    set r' := (cbpToPos h a' b').1
    set l' := (cbpToPos h a' b').2
    have hinv : cbpFromPos h r' l' = (a', b') := cbpFromPos_cbpToPos (ne_of_gt hh) a' b'
    have hobj' : cbpObj φ xGrid lam y a' b' = cbpPosLassoObj φ xGrid h lam y r' l' := by
      have ha' : (cbpFromPos h r' l').1 = a' := congrArg Prod.fst hinv
      have hb' : (cbpFromPos h r' l').2 = b' := congrArg Prod.snd hinv
      rw [← ha', ← hb', cbpObj_eq_cbpPosLassoObj φ xGrid h lam y hr' hl']
    rw [cbpObj_eq_cbpPosLassoObj φ xGrid h lam y hr hl, hobj']
    exact hmin r' l' hr' hl'

/-- Condition `(IC_h)` for Continuous Basis Pursuit (`cond:ICh` in `sections/cBP.tex`):
for every off-support index `i ∉ J`, `η_V(x_i) ± (h/2) η_V'(x_i) < 1`. -/
def SatisfiesCBPICh (ηV : ℝ → ℝ) (xGrid : ι → ℝ) (J : Finset ι) (h : ℝ) : Prop :=
  ∀ i ∉ J, ηV (xGrid i) + (h / 2) * deriv ηV (xGrid i) < 1 ∧
    ηV (xGrid i) - (h / 2) * deriv ηV (xGrid i) < 1

lemma satisfiesCBPICh_iff (ηV : ℝ → ℝ) (xGrid : ι → ℝ) (J : Finset ι) (h : ℝ) :
    SatisfiesCBPICh ηV xGrid J h ↔
      ∀ i ∉ J, ηV (xGrid i) + (h / 2) * deriv ηV (xGrid i) < 1 ∧
        ηV (xGrid i) - (h / 2) * deriv ηV (xGrid i) < 1 := by
  rfl

private lemma exists_taylor_three_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (x₀ : ℝ) :
    ∃ C ≥ 0, ∀ h : ℝ, |h| ≤ 1 →
      |f (x₀ + h) - (f x₀ + deriv f x₀ * h +
        iteratedDeriv 2 f x₀ * h ^ 2 / 2 + iteratedDeriv 3 f x₀ * h ^ 3 / 6)| ≤
        C * |h| ^ 4 := by
  have hcont4 : Continuous (iteratedDeriv 4 f) := by
    rw [iteratedDeriv_eq_iterate]
    exact (hf.iterate_deriv' 0 4).continuous
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := x₀ - 1) (b := x₀ + 1)).exists_bound_of_continuousOn
    hcont4.continuousOn
  have hM_nonneg : 0 ≤ M :=
    le_trans (norm_nonneg _) (hM x₀ ⟨by linarith, by linarith⟩)
  refine ⟨M / 24, by positivity, fun h hh ↦ ?_⟩
  rcases eq_or_ne h 0 with rfl | hne
  · simp
  · have hne' : x₀ ≠ x₀ + h := fun heq ↦ hne (by linarith)
    obtain ⟨ξ, hξ, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := f)
      (x := x₀ + h) (x₀ := x₀) (n := 3) hne' hf.contDiffOn
    have huniq : UniqueDiffOn ℝ (uIcc x₀ (x₀ + h)) := uniqueDiffOn_uIcc hne'
    have htaylor : taylorWithinEval f 3 (uIcc x₀ (x₀ + h)) x₀ (x₀ + h) =
        f x₀ + deriv f x₀ * h + iteratedDeriv 2 f x₀ * h ^ 2 / 2 +
          iteratedDeriv 3 f x₀ * h ^ 3 / 6 := by
      have h1 : iteratedDerivWithin 1 f (uIcc x₀ (x₀ + h)) x₀ = deriv f x₀ := by
        rw [iteratedDerivWithin_eq_iteratedDeriv huniq
          (hf.contDiffAt.of_le (by decide)) left_mem_uIcc, iteratedDeriv_one]
      have h2 : iteratedDerivWithin 2 f (uIcc x₀ (x₀ + h)) x₀ = iteratedDeriv 2 f x₀ :=
        iteratedDerivWithin_eq_iteratedDeriv huniq (hf.contDiffAt.of_le (by decide)) left_mem_uIcc
      have h3 : iteratedDerivWithin 3 f (uIcc x₀ (x₀ + h)) x₀ = iteratedDeriv 3 f x₀ :=
        iteratedDerivWithin_eq_iteratedDeriv huniq (hf.contDiffAt.of_le (by decide)) left_mem_uIcc
      rw [taylorWithinEval_succ, taylorWithinEval_succ, taylorWithinEval_succ,
        taylor_within_zero_eval, h1, h2, h3]
      simp only [add_sub_cancel_left, smul_eq_mul, Nat.factorial]
      norm_num
      ring
    have hξ_mem : ξ ∈ Icc (x₀ - 1) (x₀ + 1) := by
      have h1 : min x₀ (x₀ + h) < ξ := hξ.1
      have h2 : ξ < max x₀ (x₀ + h) := hξ.2
      have habs := abs_le.mp hh
      refine ⟨?_, ?_⟩
      · have hmin : x₀ - 1 ≤ min x₀ (x₀ + h) := le_min (by linarith) (by linarith)
        linarith
      · have hmax : max x₀ (x₀ + h) ≤ x₀ + 1 := max_le (by linarith) (by linarith)
        linarith
    have hMξ : |iteratedDeriv 4 f ξ| ≤ M := by
      simpa [Real.norm_eq_abs] using hM ξ hξ_mem
    rw [htaylor] at hlag
    rw [hlag, add_sub_cancel_left, abs_div, abs_mul, abs_pow]
    have hfac : |((3 + 1 : ℕ).factorial : ℝ)| = 24 := by norm_num [Nat.factorial]
    rw [hfac]
    have hpow : 0 ≤ |h| ^ 4 := by positivity
    have hle : |iteratedDeriv 4 f ξ| * |h| ^ 4 ≤ M * |h| ^ 4 :=
      mul_le_mul_of_nonneg_right hMξ hpow
    linarith

private lemma exists_taylor_two_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (x₀ : ℝ) :
    ∃ C ≥ 0, ∀ h : ℝ, |h| ≤ 1 →
      |f (x₀ + h) - (f x₀ + deriv f x₀ * h + iteratedDeriv 2 f x₀ * h ^ 2 / 2)| ≤
        C * |h| ^ 3 := by
  have hcont3 : Continuous (iteratedDeriv 3 f) := by
    rw [iteratedDeriv_eq_iterate]
    exact (hf.iterate_deriv' 0 3).continuous
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := x₀ - 1) (b := x₀ + 1)).exists_bound_of_continuousOn
    hcont3.continuousOn
  have hM_nonneg : 0 ≤ M :=
    le_trans (norm_nonneg _) (hM x₀ ⟨by linarith, by linarith⟩)
  refine ⟨M / 6, by positivity, fun h hh ↦ ?_⟩
  rcases eq_or_ne h 0 with rfl | hne
  · simp
  · have hne' : x₀ ≠ x₀ + h := fun heq ↦ hne (by linarith)
    obtain ⟨ξ, hξ, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := f)
      (x := x₀ + h) (x₀ := x₀) (n := 2) hne' hf.contDiffOn
    have huniq : UniqueDiffOn ℝ (uIcc x₀ (x₀ + h)) := uniqueDiffOn_uIcc hne'
    have htaylor : taylorWithinEval f 2 (uIcc x₀ (x₀ + h)) x₀ (x₀ + h) =
        f x₀ + deriv f x₀ * h + iteratedDeriv 2 f x₀ * h ^ 2 / 2 := by
      have h1 : iteratedDerivWithin 1 f (uIcc x₀ (x₀ + h)) x₀ = deriv f x₀ := by
        rw [iteratedDerivWithin_eq_iteratedDeriv huniq
          (hf.contDiffAt.of_le (by decide)) left_mem_uIcc, iteratedDeriv_one]
      have h2 : iteratedDerivWithin 2 f (uIcc x₀ (x₀ + h)) x₀ = iteratedDeriv 2 f x₀ :=
        iteratedDerivWithin_eq_iteratedDeriv huniq (hf.contDiffAt.of_le (by decide)) left_mem_uIcc
      rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval, h1, h2]
      simp only [add_sub_cancel_left, smul_eq_mul, Nat.factorial]
      norm_num
      ring
    have hξ_mem : ξ ∈ Icc (x₀ - 1) (x₀ + 1) := by
      have h1 : min x₀ (x₀ + h) < ξ := hξ.1
      have h2 : ξ < max x₀ (x₀ + h) := hξ.2
      have habs := abs_le.mp hh
      refine ⟨?_, ?_⟩
      · have hmin : x₀ - 1 ≤ min x₀ (x₀ + h) := le_min (by linarith) (by linarith)
        linarith
      · have hmax : max x₀ (x₀ + h) ≤ x₀ + 1 := max_le (by linarith) (by linarith)
        linarith
    have hMξ : |iteratedDeriv 3 f ξ| ≤ M := by
      simpa [Real.norm_eq_abs] using hM ξ hξ_mem
    rw [htaylor] at hlag
    rw [hlag, add_sub_cancel_left, abs_div, abs_mul, abs_pow]
    have hfac : |((2 + 1 : ℕ).factorial : ℝ)| = 6 := by norm_num [Nat.factorial]
    rw [hfac]
    have hpow : 0 ≤ |h| ^ 3 := by positivity
    have hle : |iteratedDeriv 3 f ξ| * |h| ^ 3 ≤ M * |h| ^ 3 :=
      mul_le_mul_of_nonneg_right hMξ hpow
    linarith

private lemma exists_cbp_taylor_bound {ηV : ℝ → ℝ} (hη : ContDiff ℝ 4 ηV) {x₀ : ℝ}
    (h0 : ηV x₀ = 1) (h1 : deriv ηV x₀ = 0) :
    ∃ C ≥ 0, ∀ h : ℝ, |h| ≤ 1 →
      |ηV (x₀ + h) - (h / 2) * deriv ηV (x₀ + h) -
          (1 - (h ^ 3 / 12) * iteratedDeriv 3 ηV x₀)| ≤ C * |h| ^ 4 := by
  obtain ⟨C1, hC1, hb1⟩ := exists_taylor_three_bound hη x₀
  have hη' : ContDiff ℝ 3 (deriv ηV) := by
    simpa [iteratedDeriv_eq_iterate] using hη.iterate_deriv' 3 1
  obtain ⟨C2, hC2, hb2⟩ := exists_taylor_two_bound hη' x₀
  refine ⟨C1 + C2 / 2, by positivity, fun h hh ↦ ?_⟩
  have h1' := hb1 h hh
  have h2' := hb2 h hh
  have hd1 : deriv (deriv ηV) x₀ = iteratedDeriv 2 ηV x₀ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd2 : iteratedDeriv 2 (deriv ηV) x₀ = iteratedDeriv 3 ηV x₀ := by
    rw [← iteratedDeriv_succ']
  rw [h0, h1] at h1'
  rw [h1, hd1, hd2] at h2'
  have hsplit : ηV (x₀ + h) - (h / 2) * deriv ηV (x₀ + h) -
      (1 - (h ^ 3 / 12) * iteratedDeriv 3 ηV x₀) =
      (ηV (x₀ + h) - (1 + 0 * h + iteratedDeriv 2 ηV x₀ * h ^ 2 / 2 +
        iteratedDeriv 3 ηV x₀ * h ^ 3 / 6)) -
      (h / 2) * (deriv ηV (x₀ + h) - (0 + iteratedDeriv 2 ηV x₀ * h +
        iteratedDeriv 3 ηV x₀ * h ^ 2 / 2)) := by ring
  rw [hsplit]
  have htri := abs_sub
    (ηV (x₀ + h) - (1 + 0 * h + iteratedDeriv 2 ηV x₀ * h ^ 2 / 2 +
      iteratedDeriv 3 ηV x₀ * h ^ 3 / 6))
    ((h / 2) * (deriv ηV (x₀ + h) - (0 + iteratedDeriv 2 ηV x₀ * h +
      iteratedDeriv 3 ηV x₀ * h ^ 2 / 2)))
  have h2abs : |h / 2| = |h| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [abs_mul, h2abs] at htri
  have hterm2 : |h| / 2 * |deriv ηV (x₀ + h) - (0 + iteratedDeriv 2 ηV x₀ * h +
      iteratedDeriv 3 ηV x₀ * h ^ 2 / 2)| ≤ C2 / 2 * |h| ^ 4 := by
    calc
      |h| / 2 * |deriv ηV (x₀ + h) - (0 + iteratedDeriv 2 ηV x₀ * h +
          iteratedDeriv 3 ηV x₀ * h ^ 2 / 2)|
          ≤ |h| / 2 * (C2 * |h| ^ 3) := mul_le_mul_of_nonneg_left h2' (by positivity)
      _ = C2 / 2 * |h| ^ 4 := by ring
  linarith

/-- C-BP Taylor expansion at `x₀ + h` (`sections/cBP.tex`, corrected cubic sign):
`η_V(x₀ + h) - (h/2) η_V'(x₀ + h) = 1 - (h³/12) η_V'''(x₀) + O(h⁴)`. -/
theorem cbp_taylor_plus_isBigO {ηV : ℝ → ℝ} (hη : ContDiff ℝ 4 ηV) {x₀ : ℝ}
    (h0 : ηV x₀ = 1) (h1 : deriv ηV x₀ = 0) :
    (fun h : ℝ ↦ ηV (x₀ + h) - (h / 2) * deriv ηV (x₀ + h) -
      (1 - (h ^ 3 / 12) * iteratedDeriv 3 ηV x₀)) =O[nhds 0] (fun h : ℝ ↦ h ^ 4) := by
  obtain ⟨C, _, hbd⟩ := exists_cbp_taylor_bound hη h0 h1
  rw [isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
  have habs : |h| ≤ 1 := by
    have hlt : |h| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hh
    exact le_of_lt hlt
  simpa [Real.norm_eq_abs, abs_pow] using hbd h habs

/-- C-BP Taylor expansion at `x₀ - h` (`sections/cBP.tex`, corrected `x₀ - h` argument and cubic
sign): `η_V(x₀ - h) + (h/2) η_V'(x₀ - h) = 1 + (h³/12) η_V'''(x₀) + O(h⁴)`. -/
theorem cbp_taylor_minus_isBigO {ηV : ℝ → ℝ} (hη : ContDiff ℝ 4 ηV) {x₀ : ℝ}
    (h0 : ηV x₀ = 1) (h1 : deriv ηV x₀ = 0) :
    (fun h : ℝ ↦ ηV (x₀ - h) + (h / 2) * deriv ηV (x₀ - h) -
      (1 + (h ^ 3 / 12) * iteratedDeriv 3 ηV x₀)) =O[nhds 0] (fun h : ℝ ↦ h ^ 4) := by
  obtain ⟨C, _, hbd⟩ := exists_cbp_taylor_bound hη h0 h1
  rw [isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
  have habs : |-h| ≤ 1 := by
    rw [abs_neg]
    have hlt : |h| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hh
    exact le_of_lt hlt
  have hneg := hbd (-h) habs
  have hrew : ηV (x₀ + -h) - (-h / 2) * deriv ηV (x₀ + -h) -
      (1 - ((-h) ^ 3 / 12) * iteratedDeriv 3 ηV x₀) =
      ηV (x₀ - h) + (h / 2) * deriv ηV (x₀ - h) -
        (1 + (h ^ 3 / 12) * iteratedDeriv 3 ηV x₀) := by
    rw [← sub_eq_add_neg]
    ring
  rw [hrew, abs_neg] at hneg
  simpa [Real.norm_eq_abs, abs_pow] using hneg

/-- Whenever `η_V'''(x₀) ≠ 0`, one of `η_V(x₀ + h) - (h/2) η_V'(x₀ + h)` or
`η_V(x₀ - h) + (h/2) η_V'(x₀ - h)` strictly exceeds `1` for all sufficiently small `h > 0`. -/
theorem exists_cbp_ic_violation {ηV : ℝ → ℝ} (hη : ContDiff ℝ 4 ηV) {x₀ : ℝ}
    (h0 : ηV x₀ = 1) (h1 : deriv ηV x₀ = 0) (h3 : iteratedDeriv 3 ηV x₀ ≠ 0) :
    ∃ h₀ > 0, ∀ h : ℝ, 0 < h → h < h₀ →
      1 < ηV (x₀ + h) - (h / 2) * deriv ηV (x₀ + h) ∨
        1 < ηV (x₀ - h) + (h / 2) * deriv ηV (x₀ - h) := by
  obtain ⟨C, hC, hbd⟩ := exists_cbp_taylor_bound hη h0 h1
  set c3 : ℝ := iteratedDeriv 3 ηV x₀
  have hc3_pos : 0 < |c3| := abs_pos.mpr h3
  set h₀ : ℝ := min 1 (|c3| / (12 * (C + 1)))
  have hh₀_pos : 0 < h₀ := lt_min zero_lt_one (div_pos hc3_pos (by positivity))
  refine ⟨h₀, hh₀_pos, fun h hh_pos hh_lt ↦ ?_⟩
  have hh_le1 : |h| ≤ 1 := by
    rw [abs_of_pos hh_pos]
    exact le_of_lt (lt_of_lt_of_le hh_lt (min_le_left _ _))
  have hh_small : C * h ^ 4 < (|c3| / 12) * h ^ 3 := by
    have hlt_frac : h < |c3| / (12 * (C + 1)) := lt_of_lt_of_le hh_lt (min_le_right _ _)
    have hmul : h * (12 * (C + 1)) < |c3| := (lt_div_iff₀ (by positivity)).mp hlt_frac
    have hC_lt : C * h < |c3| / 12 := by nlinarith
    have hpow : 0 < h ^ 3 := pow_pos hh_pos 3
    nlinarith
  rcases lt_or_gt_of_ne h3 with hc3_neg | hc3_gt
  · left
    have hplus := hbd h hh_le1
    rw [abs_of_pos hh_pos] at hplus
    have hlow := (abs_le.mp hplus).1
    have habs : |c3| = -c3 := abs_of_neg hc3_neg
    rw [habs] at hh_small
    linarith
  · right
    have hminus := hbd (-h) (by rwa [abs_neg])
    have hrew : ηV (x₀ + -h) - (-h / 2) * deriv ηV (x₀ + -h) -
        (1 - ((-h) ^ 3 / 12) * c3) =
        ηV (x₀ - h) + (h / 2) * deriv ηV (x₀ - h) - (1 + (h ^ 3 / 12) * c3) := by
      rw [← sub_eq_add_neg]; ring
    rw [hrew, abs_neg, abs_of_pos hh_pos] at hminus
    have hlow := (abs_le.mp hminus).1
    have habs : |c3| = c3 := abs_of_pos hc3_gt
    rw [habs] at hh_small
    linarith

/-- Failure of `(IC_h)` on a fine grid containing adjacent off-support neighbors `x₀ ± h`
whenever `η_V'''(x₀) ≠ 0` (`sections/cBP.tex`). -/
theorem not_satisfiesCBPICh_of_iteratedDeriv_three_ne_zero {ηV : ℝ → ℝ} (hη : ContDiff ℝ 4 ηV)
    {x₀ : ℝ} (h0 : ηV x₀ = 1) (h1 : deriv ηV x₀ = 0) (h3 : iteratedDeriv 3 ηV x₀ ≠ 0) :
    ∃ h₀ > 0, ∀ (h : ℝ), 0 < h → h < h₀ →
      ∀ (xGrid : ι → ℝ) (J : Finset ι) (iPlus iMinus : ι),
        iPlus ∉ J → iMinus ∉ J →
        xGrid iPlus = x₀ + h → xGrid iMinus = x₀ - h →
        ¬ SatisfiesCBPICh ηV xGrid J h := by
  obtain ⟨h₀, hh₀, hviol⟩ := exists_cbp_ic_violation hη h0 h1 h3
  refine ⟨h₀, hh₀, fun h hh_pos hh_lt xGrid J iPlus iMinus hiP hiM hxP hxM hIC ↦ ?_⟩
  have hP := ((satisfiesCBPICh_iff ηV xGrid J h).mp hIC iPlus hiP).2
  have hM := ((satisfiesCBPICh_iff ηV xGrid J h).mp hIC iMinus hiM).1
  rw [hxP] at hP
  rw [hxM] at hM
  rcases hviol h hh_pos hh_lt with h1_lt | h2_lt <;> linarith

end ContinuousBasisPursuit

end

end Papers.arxiv_2311_09928
