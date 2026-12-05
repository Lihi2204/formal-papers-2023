/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. F. Prudente, D. R. Souza, "Global
   convergence of a BFGS-type algorithm for nonconvex multiobjective optimization problems",
   arXiv:2307.08429, https://arxiv.org/abs/2307.08429, DOI:
   https://doi.org/10.1007/s10589-024-00571-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2307_08429.GlobalConvergence
public import Papers.arxiv_2307_08429.WeightedBFGS
public import Papers.arxiv_2307_08429.Witnesses

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Dennis–Moré Characterization and Superlinear Local Convergence of Modified BFGS

This module formalizes under standard Lean axioms the Dennis–Moré characterization, eventual
admissibility of the unit step size, superlinear local convergence rate, regularization-multiplier
corollaries (Section 4 and Section 4.1), and concrete two-variable, two-objective benchmark
instantiations from L. F. Prudente and D. R. Souza, *Global convergence of a BFGS-type algorithm
for nonconvex multiobjective optimization problems* (`arXiv:2307.08429v1`).

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2307_08429`:

- **Weighted angle-cosine and Rayleigh-quotient convergence and Dennis–Moré characterization**:
  `tendsto_sq_mbfgsCosBetaTilde_one`, `tendsto_mbfgsQTilde_one`,
  `tendsto_dennisMore_isMBFGSSequence`, `tendsto_dennisMore_toEuclideanCLM_isMBFGSSequence`.
- **Direction decay, eventual unit step, and superlinear local convergence**:
  `eventually_norm_quasiNewtonDir_le_isMBFGSSequence`,
  `tendsto_quasiNewtonDir_zero_of_isMBFGSSequence`,
  `eventually_unitStep_isMultiobjectiveWolfeStep`,
  `eventually_step_eq_one_of_isMBFGSSequence`,
  `tendsto_superlinear_rate_isMBFGSSequence`,
  `isLittleO_superlinear_isMBFGSSequence`,
  `unitStep_and_superlinear_convergence_isMBFGSSequence`.
- **End-to-end superlinear convergence under regularization choices**:
  `superlinear_convergence_of_steepestDescentMultiplier`,
  `superlinear_convergence_of_kktMultiplier`.
- **Concrete two-variable, two-objective benchmark instantiations**:
  `nonconvexBench_global_convergence`, `strictConvexBench_full_convergence`,
  `nonconvexBench_dennisMore_and_superlinear`.

## Source correspondence

Anchored to `BFGS-Global.tex` (`arXiv:2307.08429v1`):

- `\eqref{palmas}`, `\eqref{aracaju}`:
  `tendsto_sq_mbfgsCosBetaTilde_one`, `tendsto_mbfgsQTilde_one`,
  `tendsto_dennisMore_isMBFGSSequence`, `tendsto_dennisMore_toEuclideanCLM_isMBFGSSequence`.
- Section 4 unlabelled unit-step and superlinear-convergence theorem (lines 663–668 + Footnote 1):
  `eventually_norm_quasiNewtonDir_le_isMBFGSSequence`,
  `tendsto_quasiNewtonDir_zero_of_isMBFGSSequence`,
  `eventually_unitStep_isMultiobjectiveWolfeStep`,
  `eventually_step_eq_one_of_isMBFGSSequence`,
  `tendsto_superlinear_rate_isMBFGSSequence`,
  `isLittleO_superlinear_isMBFGSSequence`,
  `unitStep_and_superlinear_convergence_isMBFGSSequence`.
- `\label{sec:rjk}` (Choices 1 and 2, lines 676–688):
  `superlinear_convergence_of_steepestDescentMultiplier`,
  `superlinear_convergence_of_kktMultiplier`.
- Concrete benchmark trajectories (`Witnesses.lean`):
  `nonconvexBench_global_convergence`, `strictConvexBench_full_convergence`,
  `nonconvexBench_dennisMore_and_superlinear`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_08429

open Multiobjective Filter Matrix Topology
open scoped ContDiff InnerProductSpace Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace

/-! ### Calculus, Euclidean-matrix, and KKT helpers -/

section Helpers

private lemma inner_eq_ofLp_dotProduct {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma norm_toLp_sq_eq_dotProduct {n : ℕ} (u : Fin n → ℝ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_ofLp_dotProduct, WithLp.ofLp_toLp]

private lemma abs_dotProduct_mulVec_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    |u.ofLp ⬝ᵥ (A *ᵥ v.ofLp)| ≤ ‖A‖ * ‖u‖ * ‖v‖ := by
  rw [← Matrix.inner_toEuclideanCLM A u v]
  calc |⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) A v⟫_ℝ|
      ≤ ‖u‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A v‖ := abs_real_inner_le_norm u _
    _ ≤ ‖u‖ * (‖A‖ * ‖v‖) := mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) A) v) (norm_nonneg u)
    _ = ‖A‖ * ‖u‖ * ‖v‖ := by ring

private lemma abs_inner_toLp_mulVec_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {d : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (herr : ‖WithLp.toLp 2 (A *ᵥ d.ofLp)‖ ≤ c) :
    |d.ofLp ⬝ᵥ (A *ᵥ d.ofLp)| ≤ c * ‖d‖ := by
  have hinner : d.ofLp ⬝ᵥ (A *ᵥ d.ofLp) = ⟪d, WithLp.toLp 2 (A *ᵥ d.ofLp)⟫_ℝ := by
    rw [inner_eq_ofLp_dotProduct, WithLp.ofLp_toLp]
  rw [hinner]
  calc |⟪d, WithLp.toLp 2 (A *ᵥ d.ofLp)⟫_ℝ|
      ≤ ‖d‖ * ‖WithLp.toLp 2 (A *ᵥ d.ofLp)‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖d‖ * c := mul_le_mul_of_nonneg_left herr (norm_nonneg d)
    _ = c * ‖d‖ := mul_comm _ _

private lemma contDiff_coord {n m : ℕ} {k : WithTop ℕ∞}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (hF : ContDiff ℝ k F) (j : Fin m) :
    ContDiff ℝ k (fun y ↦ F y j) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).contDiff).comp hF

private lemma hasDerivAt_seg_euc {n : ℕ} (y₁ d : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ y₁ + s • d) d t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add y₁

private lemma inner_gradient_ray_hasDerivAt {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (y₁ d : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ φ (y₁ + s • d)) ⟪gradient φ (y₁ + t • d), d⟫_ℝ t := by
  have hdiff : DifferentiableAt ℝ φ (y₁ + t • d) := (hφ.differentiable (by norm_num)) _
  have hfderiv : HasFDerivAt φ (innerSL ℝ (gradient φ (y₁ + t • d))) (y₁ + t • d) := by
    convert hdiff.hasGradientAt.hasFDerivAt using 1
    ext v; simp [toDual_gradient]
  simpa only [Function.comp_def, innerSL_apply_apply] using
    hfderiv.comp_hasDerivAt t (hasDerivAt_seg_euc y₁ d t)

private lemma gradient_ray_hasDerivAt {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (y₁ d : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ gradient φ (y₁ + s • d))
      (fderiv ℝ (gradient φ) (y₁ + t • d) d) t := by
  have hgrad_cd : ContDiff ℝ 1 (gradient φ) := by
    have heq : gradient φ =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘ fderiv ℝ φ := by
      ext y; simp [← toDual_gradient]
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
      (hφ.fderiv_right (m := 1) (by norm_num))
  exact ((hgrad_cd.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_seg_euc y₁ d t)

private lemma inner_fderiv_gradient_eq_quad {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (y u v : EuclideanSpace ℝ (Fin n)) :
    ⟪fderiv ℝ (gradient φ) y u, v⟫_ℝ =
      u.ofLp ⬝ᵥ (Optimization.hessianMatrix φ y *ᵥ v.ofLp) := by
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ φ) y :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) y
  have hgrad : gradient φ =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘ fderiv ℝ φ := by
    ext z; simp [← toDual_gradient]
  have hfderiv_grad : fderiv ℝ (gradient φ) y =
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap).comp
        (fderiv ℝ (fderiv ℝ φ) y) := by
    rw [hgrad]
    exact ((InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap.hasFDerivAt.comp y
        hdiff_fd.hasFDerivAt).fderiv
  rw [hfderiv_grad, ContinuousLinearMap.comp_apply]
  change ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    (fderiv ℝ (fderiv ℝ φ) y u), v⟫_ℝ = _
  rw [InnerProductSpace.toDual_symm_apply, Optimization.fderiv_fderiv_eq_dotProduct_mulVec]

private lemma fderiv_gradient_eq_hessian_mulVec {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (y d : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (gradient φ) y d = WithLp.toLp 2 (Optimization.hessianMatrix φ y *ᵥ d.ofLp) := by
  have hsymm : (Optimization.hessianMatrix φ y).IsSymm :=
    Optimization.hessianMatrix_isSymm hφ.contDiffAt
  let err := fderiv ℝ (gradient φ) y d -
    WithLp.toLp 2 (Optimization.hessianMatrix φ y *ᵥ d.ofLp)
  have herr0 : ⟪err, err⟫_ℝ = 0 := by
    have hpair : ∀ u : EuclideanSpace ℝ (Fin n),
        ⟪fderiv ℝ (gradient φ) y d, u⟫_ℝ =
          ⟪WithLp.toLp 2 (Optimization.hessianMatrix φ y *ᵥ d.ofLp), u⟫_ℝ := fun u ↦ by
      rw [inner_fderiv_gradient_eq_quad hφ, inner_eq_ofLp_dotProduct, WithLp.ofLp_toLp,
        hsymm.dotProduct_mulVec_comm, dotProduct_comm]
    rw [inner_sub_left, hpair err, sub_self]
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at herr0
  exact sub_eq_zero.mp herr0

private lemma norm_hessian_eventually_le {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {xStar : EuclideanSpace ℝ (Fin n)} {ν M : ℝ}
    (hν : ν ∈ Set.Ioc (0 : ℝ) 1)
    (hHolder : ∀ᶠ y in 𝓝 xStar, ∀ j,
      ‖Optimization.hessianMatrix (fun z ↦ F z j) y -
        Optimization.hessianMatrix (fun z ↦ F z j) xStar‖ ≤ M * ‖y - xStar‖ ^ ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y ∈ Metric.ball xStar δ, ∀ j,
      ‖Optimization.hessianMatrix (fun z ↦ F z j) y -
        Optimization.hessianMatrix (fun z ↦ F z j) xStar‖ ≤ ε := by
  have hsub : Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - xStar‖) (𝓝 xStar) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id
  have hrpow : Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - xStar‖ ^ ν) (𝓝 xStar) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ t ^ ν) := Real.continuous_rpow_const hν.1.le
    simpa only [Function.comp_def, Real.zero_rpow hν.1.ne'] using (hc.tendsto 0).comp hsub
  have hlim : Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ M * ‖y - xStar‖ ^ ν) (𝓝 xStar) (𝓝 0) := by
    simpa only [mul_zero] using hrpow.const_mul M
  have hev : ∀ᶠ y in 𝓝 xStar, ∀ j,
      ‖Optimization.hessianMatrix (fun z ↦ F z j) y -
        Optimization.hessianMatrix (fun z ↦ F z j) xStar‖ ≤ ε := by
    filter_upwards [hHolder, hlim.eventually (Iic_mem_nhds hε)] with y hy_hol hy_sm j
    exact (hy_hol j).trans hy_sm
  exact Metric.eventually_nhds_iff.mp hev

private lemma norm_gradient_sub_hessian_mulVec_le {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 2 φ)
    {x d : EuclideanSpace ℝ (Fin n)} {HStar : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    (hH : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖Optimization.hessianMatrix φ (x + t • d) - HStar‖ ≤ ε)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖gradient φ (x + s • d) - gradient φ x - s • WithLp.toLp 2 (HStar *ᵥ d.ofLp)‖ ≤
      ε * s * ‖d‖ := by
  let g : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    gradient φ (x + t • d) - t • WithLp.toLp 2 (HStar *ᵥ d.ofLp)
  have hderiv : ∀ t, HasDerivAt g
      (WithLp.toLp 2 ((Optimization.hessianMatrix φ (x + t • d) - HStar) *ᵥ d.ofLp)) t := by
    intro t
    have hg1 := gradient_ray_hasDerivAt hφ x d t
    rw [fderiv_gradient_eq_hessian_mulVec hφ] at hg1
    have hg2 : HasDerivAt (fun r : ℝ ↦ r • WithLp.toLp 2 (HStar *ᵥ d.ofLp))
        (WithLp.toLp 2 (HStar *ᵥ d.ofLp)) t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const (WithLp.toLp 2 (HStar *ᵥ d.ofLp))
    convert hg1.sub hg2 using 1
    apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_sub, Matrix.sub_mulVec]
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) s,
      ‖WithLp.toLp 2 ((Optimization.hessianMatrix φ (x + t • d) - HStar) *ᵥ d.ofLp)‖ ≤
        ε * ‖d‖ := fun t ht ↦
    (Matrix.l2_opNorm_mulVec _ d).trans
      (mul_le_mul_of_nonneg_right (hH t ⟨ht.1, ht.2.trans hs.2⟩) (norm_nonneg d))
  have hmvt := (convex_Icc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hderiv t).hasDerivWithinAt) hbound
    (⟨le_rfl, hs.1⟩ : (0 : ℝ) ∈ Set.Icc 0 s) (⟨hs.1, le_rfl⟩ : s ∈ Set.Icc 0 s)
  have hg_diff : g s - g 0 =
      gradient φ (x + s • d) - gradient φ x - s • WithLp.toLp 2 (HStar *ᵥ d.ofLp) := by
    simp only [g, zero_smul, add_zero, sub_zero]; abel
  rw [hg_diff, sub_zero, Real.norm_of_nonneg hs.1] at hmvt
  linarith [hmvt]

private lemma abs_taylor_second_order_sub_le {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 2 φ)
    {x d : EuclideanSpace ℝ (Fin n)} {HStar : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    (hε : 0 ≤ ε)
    (hH : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖Optimization.hessianMatrix φ (x + t • d) - HStar‖ ≤ ε) :
    |φ (x + d) - φ x - ⟪gradient φ x, d⟫_ℝ - (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (HStar *ᵥ d.ofLp))| ≤
      ε * ‖d‖ ^ 2 := by
  let q : ℝ := d.ofLp ⬝ᵥ (HStar *ᵥ d.ofLp)
  let ψ : ℝ → ℝ := fun t ↦ φ (x + t • d) - φ x - t * ⟪gradient φ x, d⟫_ℝ - (t ^ 2 / 2) * q
  let ψ' : ℝ → ℝ := fun t ↦
    ⟪gradient φ (x + t • d) - gradient φ x - t • WithLp.toLp 2 (HStar *ᵥ d.ofLp), d⟫_ℝ
  have hderiv : ∀ t, HasDerivAt ψ (ψ' t) t := fun t ↦ by
    have h1 := inner_gradient_ray_hasDerivAt hφ x d t
    have h2 : HasDerivAt (fun s : ℝ ↦ s * ⟪gradient φ x, d⟫_ℝ) ⟪gradient φ x, d⟫_ℝ t := by
      simpa only [one_mul] using (hasDerivAt_id' t).mul_const ⟪gradient φ x, d⟫_ℝ
    have h3 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) * q) (t * q) t := by
      have hs2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        convert ((hasDerivAt_pow 2 t).div_const 2) using 1; simp
      simpa only [mul_assoc] using hs2.mul_const q
    convert ((h1.sub_const (φ x)).sub h2).sub h3 using 1
    dsimp only [ψ', q]
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left,
      inner_eq_ofLp_dotProduct (WithLp.toLp 2 (HStar *ᵥ d.ofLp)), WithLp.ofLp_toLp,
      dotProduct_comm (HStar *ᵥ d.ofLp)]
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' zero_lt_one
    (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) (fun t _ ↦ hderiv t)
  have hψ_diff : (ψ 1 - ψ 0) / (1 - 0) =
      φ (x + d) - φ x - ⟪gradient φ x, d⟫_ℝ - (1 / 2 : ℝ) * q := by
    simp only [ψ, one_smul, zero_smul, add_zero, sub_self, one_mul, zero_mul, one_pow,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero, div_one]
  rw [hψ_diff] at hslope
  rw [← hslope]
  have hgrad := norm_gradient_sub_hessian_mulVec_le hφ hH (Set.Ioo_subset_Icc_self hc)
  have hc1 : ε * c * ‖d‖ ≤ ε * ‖d‖ :=
    mul_le_mul_of_nonneg_right (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hc.2.le hε)
      (norm_nonneg d)
  calc |ψ' c|
      ≤ ‖gradient φ (x + c • d) - gradient φ x - c • WithLp.toLp 2 (HStar *ᵥ d.ofLp)‖ * ‖d‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ (ε * c * ‖d‖) * ‖d‖ := mul_le_mul_of_nonneg_right hgrad (norm_nonneg d)
    _ ≤ (ε * ‖d‖) * ‖d‖ := mul_le_mul_of_nonneg_right hc1 (norm_nonneg d)
    _ = ε * ‖d‖ ^ 2 := by ring

private lemma norm_sum_smul_le_of_stdSimplexSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {lam : Fin m → ℝ} (hlam : lam ∈ stdSimplexSet m) {v : Fin m → E} {C : ℝ}
    (hv : ∀ j, ‖v j‖ ≤ C) :
    ‖∑ j, lam j • v j‖ ≤ C := by
  obtain ⟨hlam_nn, hlam_sum⟩ := mem_stdSimplexSet_iff.mp hlam
  calc ‖∑ j, lam j • v j‖
      ≤ ∑ j, ‖lam j • v j‖ := norm_sum_le _ _
    _ = ∑ j, lam j * ‖v j‖ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hlam_nn j)]
    _ ≤ ∑ j, lam j * C := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hv j) (hlam_nn j)
    _ = C := by rw [← Finset.sum_mul, hlam_sum, one_mul]

private lemma sum_smul_gradient_add_kkt {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {B : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ}
    (hKKT : IsQuasiNewtonKKTMultiplier F B x lam) (HStar : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    let d := quasiNewtonDir F B x
    ∑ j, lam j • gradient (fun y ↦ F y j) (x + d) =
      (∑ j, lam j • (gradient (fun y ↦ F y j) (x + d) - gradient (fun y ↦ F y j) x -
        WithLp.toLp 2 (HStar j *ᵥ d.ofLp))) +
      ∑ j, lam j • WithLp.toLp 2 ((HStar j - B j) *ᵥ d.ofLp) := by
  intro d
  obtain ⟨_, hstat, -⟩ := isQuasiNewtonKKTMultiplier_iff.mp hKKT
  apply WithLp.ofLp_injective 2
  have hstat_vec :
      ∑ j, lam j • (B j *ᵥ d.ofLp) + ∑ j, lam j • (gradient (fun y ↦ F y j) x).ofLp = 0 := by
    have h1 : (∑ j, lam j • B j) *ᵥ d.ofLp = ∑ j, lam j • (B j *ᵥ d.ofLp) := by
      rw [sum_mulVec]; exact Finset.sum_congr rfl fun j _ ↦ smul_mulVec _ _ _
    rw [← h1, hstat, neg_add_cancel]
  simp only [WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_sub,
    Matrix.sub_mulVec, smul_sub]
  rw [← Finset.sum_add_distrib]
  have hsum_simp :
      ∑ j, (lam j • (gradient (fun y ↦ F y j) (x + d)).ofLp -
          lam j • (gradient (fun y ↦ F y j) x).ofLp - lam j • (HStar j *ᵥ d.ofLp) +
          (lam j • (HStar j *ᵥ d.ofLp) - lam j • (B j *ᵥ d.ofLp))) =
        ∑ j, lam j • (gradient (fun y ↦ F y j) (x + d)).ofLp -
          (∑ j, lam j • (B j *ᵥ d.ofLp) + ∑ j, lam j • (gradient (fun y ↦ F y j) x).ofLp) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]; abel
  rw [hsum_simp, hstat_vec, sub_zero]

end Helpers

/-! ### Dennis–Moré characterization along modified BFGS sequences -/

section DennisMore

private lemma mbfgs_secant_step_bound {n : ℕ} {HStar : Matrix (Fin n) (Fin n) ℝ}
    (hHStar : HStar.PosDef) {sTilde yTilde gTilde : EuclideanSpace ℝ (Fin n)}
    {r cBar eps : ℝ} (hs_pos : 0 < ‖sTilde‖) (hr_nn : 0 ≤ r) (hr1 : r ≤ 1)
    (heps_nn : 0 ≤ eps) (hcBar_pos : 0 < cBar) (hc_eps : cBar * eps < 1 / 2)
    (hdiff : ‖yTilde - sTilde‖ ≤ cBar * eps * ‖sTilde‖)
    (hgam : gTilde.ofLp = yTilde.ofLp + r • (HStar⁻¹ *ᵥ sTilde.ofLp)) :
    let aTilde := (gTilde.ofLp ⬝ᵥ sTilde.ofLp) / (sTilde.ofLp ⬝ᵥ sTilde.ofLp)
    let bTilde := (gTilde.ofLp ⬝ᵥ gTilde.ofLp) / (gTilde.ofLp ⬝ᵥ sTilde.ofLp)
    let C : ℝ := max (7 * cBar) (6 * ‖HStar⁻¹‖ + 2 * ‖HStar⁻¹‖ ^ 2 + 1)
    bTilde - Real.log aTilde - 1 ≤ 2 * C * eps + C * r := by
  intro aTilde bTilde C
  have htri := abs_le.mp (abs_norm_sub_norm_le yTilde sTilde)
  have hy_low : (1 - cBar * eps) * ‖sTilde‖ ≤ ‖yTilde‖ := by nlinarith [htri.1]
  have hy_upp : ‖yTilde‖ ≤ (1 + cBar * eps) * ‖sTilde‖ := by nlinarith [htri.2]
  have hy_dot_ge : (1 - cBar * eps) * ‖sTilde‖ ^ 2 ≤ yTilde.ofLp ⬝ᵥ sTilde.ofLp := by
    have hsq : ‖yTilde - sTilde‖ ^ 2 ≤ (cBar * eps * ‖sTilde‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdiff 2
    have hy_sq : ((1 - cBar * eps) * ‖sTilde‖) ^ 2 ≤ ‖yTilde‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) hs_pos.le) hy_low 2
    rw [norm_sub_sq_real, inner_eq_ofLp_dotProduct] at hsq
    nlinarith
  have hgam_dot_ge : (1 - cBar * eps) * ‖sTilde‖ ^ 2 ≤ gTilde.ofLp ⬝ᵥ sTilde.ofLp := by
    have hpos_inv : 0 ≤ sTilde.ofLp ⬝ᵥ (HStar⁻¹ *ᵥ sTilde.ofLp) := by
      simpa only [star_trivial] using hHStar.inv.posSemidef.dotProduct_mulVec_nonneg _
    have hdot : gTilde.ofLp ⬝ᵥ sTilde.ofLp =
        yTilde.ofLp ⬝ᵥ sTilde.ofLp + r * (sTilde.ofLp ⬝ᵥ (HStar⁻¹ *ᵥ sTilde.ofLp)) := by
      rw [hgam, add_dotProduct, smul_dotProduct, smul_eq_mul,
        dotProduct_comm (HStar⁻¹ *ᵥ sTilde.ofLp)]
    rw [hdot]; nlinarith
  have hs_sq_eq : sTilde.ofLp ⬝ᵥ sTilde.ofLp = ‖sTilde‖ ^ 2 := by
    rw [← inner_eq_ofLp_dotProduct, real_inner_self_eq_norm_sq]
  have ha_ge : 1 - cBar * eps ≤ aTilde := by
    dsimp only [aTilde]; rw [hs_sq_eq]
    exact (le_div_iff₀ (sq_pos_of_pos hs_pos)).mpr hgam_dot_ge
  have hlog_a : -Real.log aTilde ≤ C * eps := by
    have hlog1 : Real.log (1 - cBar * eps) ≤ Real.log aTilde := Real.log_le_log (by linarith) ha_ge
    have hlog2 := neg_div_one_sub_le_log_one_sub (tBar := cBar * eps) (by linarith)
    have hdiv_le : cBar * eps / (1 - cBar * eps) ≤ 2 * (cBar * eps) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [mul_nonneg hcBar_pos.le heps_nn]
    have hce_le : 2 * (cBar * eps) ≤ C * eps := by
      have h2c : 2 * cBar ≤ C := (by linarith : 2 * cBar ≤ 7 * cBar).trans (le_max_left _ _)
      nlinarith
    rw [neg_div] at hlog2; linarith
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (HStar⁻¹ *ᵥ sTilde.ofLp)
  have hg_lp : gTilde = yTilde + r • w := by
    apply WithLp.ofLp_injective 2
    simpa only [w, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_toLp] using hgam
  have hw_norm : ‖w‖ ≤ ‖HStar⁻¹‖ * ‖sTilde‖ := HStar⁻¹.l2_opNorm_mulVec sTilde
  have hcs_yw : |⟪yTilde, w⟫_ℝ| ≤ (3 / 2 : ℝ) * ‖HStar⁻¹‖ * ‖sTilde‖ ^ 2 := by
    calc |⟪yTilde, w⟫_ℝ| ≤ ‖yTilde‖ * ‖w‖ := abs_real_inner_le_norm _ _
      _ ≤ ((3 / 2 : ℝ) * ‖sTilde‖) * (‖HStar⁻¹‖ * ‖sTilde‖) :=
          mul_le_mul (by nlinarith) hw_norm (norm_nonneg w) (by positivity)
      _ = (3 / 2 : ℝ) * ‖HStar⁻¹‖ * ‖sTilde‖ ^ 2 := by ring
  have hg_sq : ‖gTilde‖ ^ 2 ≤
      ((1 + cBar * eps) ^ 2 + 3 * ‖HStar⁻¹‖ * r + ‖HStar⁻¹‖ ^ 2 * r ^ 2) * ‖sTilde‖ ^ 2 := by
    rw [hg_lp, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hr_nn]
    have hy_sq : ‖yTilde‖ ^ 2 ≤ ((1 + cBar * eps) * ‖sTilde‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hy_upp 2
    have hw_sq : ‖w‖ ^ 2 ≤ (‖HStar⁻¹‖ * ‖sTilde‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_norm 2
    nlinarith [(le_abs_self _).trans hcs_yw, sq_nonneg r]
  have hgam_half : (1 / 2 : ℝ) * ‖sTilde‖ ^ 2 ≤ gTilde.ofLp ⬝ᵥ sTilde.ofLp := by
    nlinarith [sq_pos_of_pos hs_pos]
  have hgam_pos : 0 < gTilde.ofLp ⬝ᵥ sTilde.ofLp := lt_of_lt_of_le (by positivity) hgam_half
  have hb_eq : bTilde = ‖gTilde‖ ^ 2 / (gTilde.ofLp ⬝ᵥ sTilde.ofLp) := by
    dsimp only [bTilde]; rw [← inner_eq_ofLp_dotProduct, real_inner_self_eq_norm_sq]
  have hterm1 : (1 + cBar * eps) ^ 2 / (1 - cBar * eps) ≤ 1 + 7 * cBar * eps := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [mul_nonneg hcBar_pos.le heps_nn]
  have hs_ne0 : ‖sTilde‖ ^ 2 ≠ 0 := (sq_pos_of_pos hs_pos).ne'
  have hb_split : bTilde ≤
      ((1 + cBar * eps) ^ 2 * ‖sTilde‖ ^ 2) / ((1 - cBar * eps) * ‖sTilde‖ ^ 2) +
      ((3 * ‖HStar⁻¹‖ * r + ‖HStar⁻¹‖ ^ 2 * r ^ 2) * ‖sTilde‖ ^ 2) /
        ((1 / 2 : ℝ) * ‖sTilde‖ ^ 2) := by
    rw [hb_eq]
    have hg_split : ‖gTilde‖ ^ 2 ≤
        (1 + cBar * eps) ^ 2 * ‖sTilde‖ ^ 2 +
        (3 * ‖HStar⁻¹‖ * r + ‖HStar⁻¹‖ ^ 2 * r ^ 2) * ‖sTilde‖ ^ 2 := by linarith
    have hd1 :
        (1 + cBar * eps) ^ 2 * ‖sTilde‖ ^ 2 / (gTilde.ofLp ⬝ᵥ sTilde.ofLp) ≤
        (1 + cBar * eps) ^ 2 * ‖sTilde‖ ^ 2 / ((1 - cBar * eps) * ‖sTilde‖ ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos (by linarith) (sq_pos_of_pos hs_pos))
        hgam_dot_ge
    have hd2 :
        (3 * ‖HStar⁻¹‖ * r + ‖HStar⁻¹‖ ^ 2 * r ^ 2) * ‖sTilde‖ ^ 2 / (gTilde.ofLp ⬝ᵥ sTilde.ofLp) ≤
        (3 * ‖HStar⁻¹‖ * r + ‖HStar⁻¹‖ ^ 2 * r ^ 2) * ‖sTilde‖ ^ 2 / ((1 / 2 : ℝ) * ‖sTilde‖ ^ 2) :=
      div_le_div_of_nonneg_left (mul_nonneg (add_nonneg (by positivity) (by positivity))
        (sq_nonneg _)) (mul_pos (by norm_num) (sq_pos_of_pos hs_pos)) hgam_half
    exact ((div_le_div_of_nonneg_right hg_split hgam_pos.le).trans_eq (add_div _ _ _)).trans
      (add_le_add hd1 hd2)
  rw [mul_div_mul_right _ _ hs_ne0, mul_div_mul_right _ _ hs_ne0] at hb_split
  have hb_simp :
      (3 * ‖HStar⁻¹‖ * r + ‖HStar⁻¹‖ ^ 2 * r ^ 2) / (1 / 2 : ℝ) =
        6 * ‖HStar⁻¹‖ * r + 2 * ‖HStar⁻¹‖ ^ 2 * r ^ 2 := by ring
  rw [hb_simp] at hb_split
  have hC1 : 7 * cBar * eps ≤ C * eps := mul_le_mul_of_nonneg_right (le_max_left _ _) heps_nn
  have hr_sq : r ^ 2 ≤ r := by rw [sq]; exact mul_le_of_le_one_left hr_nn hr1
  have hC2 : 6 * ‖HStar⁻¹‖ * r + 2 * ‖HStar⁻¹‖ ^ 2 * r ^ 2 ≤ C * r := by
    have hle1 : 6 * ‖HStar⁻¹‖ * r + 2 * ‖HStar⁻¹‖ ^ 2 * r ^ 2 ≤
        (6 * ‖HStar⁻¹‖ + 2 * ‖HStar⁻¹‖ ^ 2 + 1) * r := by
      have hterm2 : 2 * ‖HStar⁻¹‖ ^ 2 * r ^ 2 ≤ 2 * ‖HStar⁻¹‖ ^ 2 * r :=
        mul_le_mul_of_nonneg_left hr_sq (by positivity)
      linarith [hr_nn]
    exact hle1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr_nn)
  have hb_final : bTilde ≤ 1 + C * eps + C * r := by
    have h1 := hb_split.trans (add_le_add hterm1 (le_refl _))
    have h2 : 1 + 7 * cBar * eps + (6 * ‖HStar⁻¹‖ * r + 2 * ‖HStar⁻¹‖ ^ 2 * r ^ 2) ≤
        1 + C * eps + C * r := by linarith [hC1, hC2]
    exact h1.trans h2
  have hfinal : bTilde - Real.log aTilde - 1 ≤ 2 * C * eps + C * r := by
    have h1 : bTilde + (-Real.log aTilde) - 1 ≤ (1 + C * eps + C * r) + C * eps - 1 :=
      sub_le_sub_right (add_le_add hb_final hlog_a) 1
    linarith [h1]
  exact hfinal

private lemma mbfgs_cosBetaTilde_and_qTilde_tendsto_one {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax ν M : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (hF2 : ContDiff ℝ 2 F)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hOpt : IsLocallyEfficient Set.univ F xStar)
    (hHess : ∀ j, (Optimization.hessianMatrix (fun y ↦ F y j) xStar).PosDef)
    (hν : ν ∈ Set.Ioc (0 : ℝ) 1) (hM : 0 < M)
    (hHolder : ∀ᶠ y in 𝓝 xStar, ∀ j,
      ‖Optimization.hessianMatrix (fun z ↦ F z j) y -
        Optimization.hessianMatrix (fun z ↦ F z j) xStar‖ ≤ M * ‖y - xStar‖ ^ ν)
    (hr_sum : ∀ j, Summable fun k ↦ mbfgsRegParam F (x k) (x (k + 1)) (μ k) (ϑ k) j) :
    ∀ j,
      Tendsto (fun k ↦ (mbfgsCosBetaTilde F xStar x B k j) ^ 2) atTop (𝓝 1) ∧
      Tendsto (fun k ↦ mbfgsQTilde F xStar x B k j) atTop (𝓝 1) := by
  have hrel := exists_mbfgsYTilde_sub_sTilde_bound hseq hF2 hx_lim hOpt hHess hν hM hHolder
  have hnorm_sum : Summable fun k ↦ ‖x k - xStar‖ ^ ν :=
    summable_norm_sub_rpow_of_mem_Ioc hseq hF2 hx_lim hOpt hHess hν
  let eps : ℕ → ℝ := fun k ↦ max (‖x (k + 1) - xStar‖ ^ ν) (‖x k - xStar‖ ^ ν)
  have heps_nn : ∀ k, 0 ≤ eps k := fun k ↦ le_max_of_le_right (Real.rpow_nonneg (norm_nonneg _) ν)
  have heps_sum : Summable eps :=
    (((summable_nat_add_iff 1).mpr hnorm_sum).add hnorm_sum).of_nonneg_of_le heps_nn fun k ↦
      max_le (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) ν))
        (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) ν))
  intro j
  obtain ⟨cBar, hcBar_pos, hcBar_bound⟩ := hrel j
  set HStar := Optimization.hessianMatrix (fun y ↦ F y j) xStar
  let rSeq : ℕ → ℝ := fun k ↦ mbfgsRegParam F (x k) (x (k + 1)) (μ k) (ϑ k) j
  let cos2 : ℕ → ℝ := fun k ↦ (mbfgsCosBetaTilde F xStar x B k j) ^ 2
  let qTilde : ℕ → ℝ := fun k ↦ mbfgsQTilde F xStar x B k j
  have hs_ne : ∀ k, mbfgsSTilde F xStar x k j ≠ 0 := fun k ↦ mbfgsSTilde_ne_zero hseq hHess k j
  have hs_norm_pos : ∀ k, 0 < ‖WithLp.toLp 2 (mbfgsSTilde F xStar x k j)‖ := fun k ↦
    norm_pos_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr (hs_ne k))
  have hr_nn : ∀ k, 0 ≤ rSeq k := fun k ↦ by
    dsimp only [rSeq]; rw [mbfgsRegParam_def]
    exact add_nonneg (le_max_right _ _)
      (mul_nonneg (hseq.ϑMin_pos.le.trans (hseq.ϑ_mem k).1) (norm_nonneg _))
  have hev_eps : ∀ᶠ k in atTop, cBar * eps k < 1 / 2 :=
    (heps_sum.tendsto_atTop_zero.const_mul cBar).eventually
      (Iio_mem_nhds (by norm_num : cBar * 0 < 1 / 2))
  have hev_r : ∀ᶠ k in atTop, rSeq k ≤ 1 :=
    (hr_sum j).tendsto_atTop_zero.eventually (Iic_mem_nhds zero_lt_one)
  let C : ℝ := max (7 * cBar) (6 * ‖HStar⁻¹‖ + 2 * ‖HStar⁻¹‖ ^ 2 + 1)
  have hev_bound : ∀ᶠ k in atTop,
      mbfgsBTildeSecant F xStar x μ ϑ k j - Real.log (mbfgsATilde F xStar x μ ϑ k j) - 1 ≤
        2 * C * eps k + C * rSeq k := by
    filter_upwards [hev_eps, hev_r] with k hk_eps hk_r
    have hdiff_le : ‖WithLp.toLp 2 (mbfgsYTilde F xStar x k j) -
        WithLp.toLp 2 (mbfgsSTilde F xStar x k j)‖ ≤
        cBar * eps k * ‖WithLp.toLp 2 (mbfgsSTilde F xStar x k j)‖ :=
      (div_le_iff₀ (hs_norm_pos k)).mp (hcBar_bound k)
    have hgam_eq := mbfgsGammaTilde_eq_add F xStar x μ ϑ (hHess j) (k := k)
    have hbd := mbfgs_secant_step_bound (hHess j) (hs_norm_pos k) (hr_nn k) hk_r (heps_nn k)
      hcBar_pos hk_eps hdiff_le (by simpa only [WithLp.ofLp_toLp] using hgam_eq)
    rw [mbfgsBTildeSecant_def, mbfgsATilde_def]
    exact hbd
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hev_bound
  let u : ℕ → ℝ := fun k ↦ -Real.log (cos2 k)
  let v : ℕ → ℝ := fun k ↦ -natalAuxFun (qTilde k / cos2 k)
  have hcos_pos : ∀ k, 0 < cos2 k := fun k ↦
    sq_bfgsCosAngle_pos (posDef_mbfgsBTilde hseq hHess k j) (hs_ne k)
  have hq_pos : ∀ k, 0 < qTilde k := fun k ↦
    bfgsRayleigh_pos (posDef_mbfgsBTilde hseq hHess k j) (hs_ne k)
  have hu_nn : ∀ k, 0 ≤ u k := fun k ↦
    neg_nonneg.mpr (Real.log_nonpos (hcos_pos k).le
      (sq_bfgsCosAngle_le_one (posDef_mbfgsBTilde hseq hHess k j) (hs_ne k)))
  have hv_nn : ∀ k, 0 ≤ v k := fun k ↦
    neg_nonneg.mpr (natalAuxFun_nonpos (div_pos (hq_pos k) (hcos_pos k)))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hsum_uv_shift : Summable fun ℓ ↦ u (k₀ + ℓ) + v (k₀ + ℓ) := by
    let B₀ : ℝ := bfgsPotential (mbfgsBTilde F xStar B k₀ j) +
      2 * C * (∑' ℓ, eps (k₀ + ℓ)) + C * (∑' ℓ, rSeq (k₀ + ℓ))
    have heps_shift : Summable fun ℓ ↦ eps (k₀ + ℓ) :=
      heps_sum.comp_injective (add_right_injective k₀)
    have hr_shift : Summable fun ℓ ↦ rSeq (k₀ + ℓ) :=
      (hr_sum j).comp_injective (add_right_injective k₀)
    refine summable_of_sum_range_le (c := B₀) (fun ℓ ↦ add_nonneg (hu_nn _) (hv_nn _)) fun N ↦ ?_
    have hstep : ∀ ℓ, u (k₀ + ℓ) + v (k₀ + ℓ) ≤
        bfgsPotential (mbfgsBTilde F xStar B (k₀ + ℓ) j) -
          bfgsPotential (mbfgsBTilde F xStar B (k₀ + ℓ + 1) j) +
          (2 * C * eps (k₀ + ℓ) + C * rSeq (k₀ + ℓ)) := fun ℓ ↦ by
      have hpot := bfgsPotential_mbfgsBTilde_succ_le hseq hHess (k₀ + ℓ) j
      have hbd := hk₀ (k₀ + ℓ) (Nat.le_add_right k₀ ℓ)
      dsimp only [u, v, cos2, qTilde]; rw [natalAuxFun_def]
      linarith
    calc ∑ ℓ ∈ Finset.range N, (u (k₀ + ℓ) + v (k₀ + ℓ))
        ≤ ∑ ℓ ∈ Finset.range N,
            (bfgsPotential (mbfgsBTilde F xStar B (k₀ + ℓ) j) -
              bfgsPotential (mbfgsBTilde F xStar B (k₀ + ℓ + 1) j) +
              (2 * C * eps (k₀ + ℓ) + C * rSeq (k₀ + ℓ))) :=
          Finset.sum_le_sum fun ℓ _ ↦ hstep ℓ
      _ = (bfgsPotential (mbfgsBTilde F xStar B k₀ j) -
            bfgsPotential (mbfgsBTilde F xStar B (k₀ + N) j)) +
            (2 * C * ∑ ℓ ∈ Finset.range N, eps (k₀ + ℓ) +
              C * ∑ ℓ ∈ Finset.range N, rSeq (k₀ + ℓ)) := by
          simp only [Nat.add_assoc]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            Finset.sum_range_sub' (fun ℓ ↦ bfgsPotential (mbfgsBTilde F xStar B (k₀ + ℓ) j)) N,
            Nat.add_zero]
      _ ≤ B₀ := by
          have hpot_nn := bfgsPotential_nonneg (posDef_mbfgsBTilde hseq hHess (k₀ + N) j)
          have hs1 := heps_shift.sum_le_tsum (Finset.range N) fun ℓ _ ↦ heps_nn (k₀ + ℓ)
          have hs2 := hr_shift.sum_le_tsum (Finset.range N) fun ℓ _ ↦ hr_nn (k₀ + ℓ)
          dsimp only [B₀]; nlinarith
  have hlim_uv : Tendsto (fun k ↦ u k + v k) atTop (𝓝 0) :=
    ((summable_nat_add_iff k₀).mp
      (hsum_uv_shift.congr fun ℓ ↦ by rw [Nat.add_comm])).tendsto_atTop_zero
  have hu_lim : Tendsto u atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_uv hu_nn
      fun k ↦ le_add_of_nonneg_right (hv_nn k)
  have hv_lim : Tendsto v atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_uv hv_nn
      fun k ↦ le_add_of_nonneg_left (hu_nn k)
  have hcos_lim : Tendsto cos2 atTop (𝓝 1) := by
    have hlog_lim : Tendsto (fun k ↦ Real.log (cos2 k)) atTop (𝓝 0) := by
      simpa only [u, neg_neg, neg_zero] using hu_lim.neg
    have hexp_lim : Tendsto (fun k ↦ Real.exp (Real.log (cos2 k))) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using
        (Real.continuous_exp.tendsto 0).comp hlog_lim
    exact hexp_lim.congr fun k ↦ Real.exp_log (hcos_pos k)
  have hq_div_cos_lim : Tendsto (fun k ↦ qTilde k / cos2 k) atTop (𝓝 1) :=
    tendsto_one_of_tendsto_natalAuxFun_zero
      (Eventually.of_forall fun k ↦ div_pos (hq_pos k) (hcos_pos k))
      (by simpa only [v, neg_neg, neg_zero] using hv_lim.neg)
  have hq_lim : Tendsto qTilde atTop (𝓝 1) := by
    have hmul : Tendsto (fun k ↦ (qTilde k / cos2 k) * cos2 k) atTop (𝓝 1) := by
      simpa only [mul_one] using hq_div_cos_lim.mul hcos_lim
    exact hmul.congr fun k ↦ div_mul_cancel₀ _ (hcos_pos k).ne'
  exact ⟨hcos_lim, hq_lim⟩

/-- Along a convergent modified BFGS sequence with locally Pareto efficient limit `xStar`,
positive definite coordinate Hessians at `xStar`, locally Hölder-continuous Hessians around
`xStar`, and summable regularization parameters `r_j^k`, the squared whitened angle cosines
`(mbfgsCosBetaTilde F xStar x B k j) ^ 2` converge to `1` for every objective `j`. -/
theorem tendsto_sq_mbfgsCosBetaTilde_one {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax ν M : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (hF2 : ContDiff ℝ 2 F)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hOpt : IsLocallyEfficient Set.univ F xStar)
    (hHess : ∀ j, (Optimization.hessianMatrix (fun y ↦ F y j) xStar).PosDef)
    (hν : ν ∈ Set.Ioc (0 : ℝ) 1) (hM : 0 < M)
    (hHolder : ∀ᶠ y in 𝓝 xStar, ∀ j,
      ‖Optimization.hessianMatrix (fun z ↦ F z j) y -
        Optimization.hessianMatrix (fun z ↦ F z j) xStar‖ ≤ M * ‖y - xStar‖ ^ ν)
    (hr_sum : ∀ j, Summable fun k ↦ mbfgsRegParam F (x k) (x (k + 1)) (μ k) (ϑ k) j) :
    ∀ j, Tendsto (fun k ↦ (mbfgsCosBetaTilde F xStar x B k j) ^ 2) atTop (𝓝 1) := fun j ↦
  (mbfgs_cosBetaTilde_and_qTilde_tendsto_one
    hseq hF2 hx_lim hOpt hHess hν hM hHolder hr_sum j).1

/-- Along a convergent modified BFGS sequence with locally Pareto efficient limit `xStar`,
positive definite coordinate Hessians at `xStar`, locally Hölder-continuous Hessians around
`xStar`, and summable regularization parameters `r_j^k`, the whitened Rayleigh quotients
`mbfgsQTilde F xStar x B k j` converge to `1` for every objective `j`. -/
theorem tendsto_mbfgsQTilde_one {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax ν M : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (hF2 : ContDiff ℝ 2 F)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hOpt : IsLocallyEfficient Set.univ F xStar)
    (hHess : ∀ j, (Optimization.hessianMatrix (fun y ↦ F y j) xStar).PosDef)
    (hν : ν ∈ Set.Ioc (0 : ℝ) 1) (hM : 0 < M)
    (hHolder : ∀ᶠ y in 𝓝 xStar, ∀ j,
      ‖Optimization.hessianMatrix (fun z ↦ F z j) y -
        Optimization.hessianMatrix (fun z ↦ F z j) xStar‖ ≤ M * ‖y - xStar‖ ^ ν)
    (hr_sum : ∀ j, Summable fun k ↦ mbfgsRegParam F (x k) (x (k + 1)) (μ k) (ϑ k) j) :
    ∀ j, Tendsto (fun k ↦ mbfgsQTilde F xStar x B k j) atTop (𝓝 1) := fun j ↦
  (mbfgs_cosBetaTilde_and_qTilde_tendsto_one
    hseq hF2 hx_lim hOpt hHess hν hM hHolder hr_sum j).2

/-- Multiobjective Dennis–Moré characterization along a convergent modified BFGS sequence:
for every objective `j`,
`‖(B k j - ∇²F_j(xStar)) *ᵥ d k‖ / ‖d k‖ → 0` as `k → ∞`, where
`d k = quasiNewtonDir F (B k) (x k)`. -/
theorem tendsto_dennisMore_isMBFGSSequence {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax ν M : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (hF2 : ContDiff ℝ 2 F)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hOpt : IsLocallyEfficient Set.univ F xStar)
    (hHess : ∀ j, (Optimization.hessianMatrix (fun y ↦ F y j) xStar).PosDef)
    (hν : ν ∈ Set.Ioc (0 : ℝ) 1) (hM : 0 < M)
    (hHolder : ∀ᶠ y in 𝓝 xStar, ∀ j,
      ‖Optimization.hessianMatrix (fun z ↦ F z j) y -
        Optimization.hessianMatrix (fun z ↦ F z j) xStar‖ ≤ M * ‖y - xStar‖ ^ ν)
    (hr_sum : ∀ j, Summable fun k ↦ mbfgsRegParam F (x k) (x (k + 1)) (μ k) (ϑ k) j) :
    ∀ j, Tendsto (fun k ↦
      ‖WithLp.toLp 2 ((B k j - Optimization.hessianMatrix (fun y ↦ F y j) xStar) *ᵥ
        (quasiNewtonDir F (B k) (x k)).ofLp)‖ /
      ‖quasiNewtonDir F (B k) (x k)‖) atTop (𝓝 0) := by
  have hlim_all := mbfgs_cosBetaTilde_and_qTilde_tendsto_one
    hseq hF2 hx_lim hOpt hHess hν hM hHolder hr_sum
  intro j
  obtain ⟨hcos_lim, hq_lim⟩ := hlim_all j
  set HStar := Optimization.hessianMatrix (fun y ↦ F y j) xStar
  let R := HStar ^ (1 / 2 : ℝ)
  let S := HStar ^ (-(1 / 2 : ℝ))
  let q_tilde : ℕ → ℝ := fun k ↦
    ‖WithLp.toLp 2 ((mbfgsBTilde F xStar B k j - 1) *ᵥ mbfgsSTilde F xStar x k j)‖ /
      ‖WithLp.toLp 2 (mbfgsSTilde F xStar x k j)‖
  have hq_tilde_sq_lim : Tendsto (fun k ↦ (q_tilde k) ^ 2) atTop (𝓝 0) := by
    have hrhs : Tendsto (fun k ↦
        (mbfgsQTilde F xStar x B k j) ^ 2 / (mbfgsCosBetaTilde F xStar x B k j) ^ 2 -
          2 * mbfgsQTilde F xStar x B k j + 1) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦
          (mbfgsQTilde F xStar x B k j) ^ 2 / (mbfgsCosBetaTilde F xStar x B k j) ^ 2 -
            2 * mbfgsQTilde F xStar x B k j + 1)
          atTop (𝓝 ((1 : ℝ) ^ 2 / 1 - 2 * 1 + 1)) :=
        (((hq_lim.pow 2).div hcos_lim one_ne_zero).sub (hq_lim.const_mul 2)).add tendsto_const_nhds
      simpa only [one_pow, div_one, mul_one, show (1 : ℝ) - 2 + 1 = 0 by norm_num] using h1
    refine hrhs.congr fun k ↦ ?_
    have heq := norm_sub_one_mulVec_sq_div_eq (posDef_mbfgsBTilde hseq hHess k j)
      (mbfgsSTilde_ne_zero hseq hHess k j)
    rw [← mbfgsQTilde_def, ← mbfgsCosBetaTilde_def] at heq
    rw [← heq, div_pow]
  have hq_tilde_lim : Tendsto q_tilde atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun k ↦ Real.sqrt ((q_tilde k) ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hq_tilde_sq_lim
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (div_nonneg (norm_nonneg _) (norm_nonneg _))
  have hstep_quot : ∀ k,
      ‖WithLp.toLp 2 ((B k j - HStar) *ᵥ (quasiNewtonDir F (B k) (x k)).ofLp)‖ /
          ‖quasiNewtonDir F (B k) (x k)‖ ≤
        ‖R‖ ^ 2 * q_tilde k := fun k ↦ by
    let dk := quasiNewtonDir F (B k) (x k)
    let sk := x (k + 1) - x k
    have hα_pos : 0 < α k := (hseq.wolfeStep k).1
    have hsk_eq : sk = α k • dk := hseq.step_eq k
    have hsTilde_pos : 0 < ‖WithLp.toLp 2 (mbfgsSTilde F xStar x k j)‖ :=
      norm_pos_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr (mbfgsSTilde_ne_zero hseq hHess k j))
    have hsk_pos : 0 < ‖sk‖ := norm_pos_iff.mpr (hseq.step_ne_zero k)
    have hscale :
        ‖WithLp.toLp 2 ((B k j - HStar) *ᵥ dk.ofLp)‖ / ‖dk‖ =
          ‖WithLp.toLp 2 ((B k j - HStar) *ᵥ sk.ofLp)‖ / ‖sk‖ := by
      have hvec : WithLp.toLp 2 ((B k j - HStar) *ᵥ sk.ofLp) =
          α k • WithLp.toLp 2 ((B k j - HStar) *ᵥ dk.ofLp) := by
        apply WithLp.ofLp_injective 2
        rw [hsk_eq, WithLp.ofLp_smul, mulVec_smul, WithLp.ofLp_toLp, WithLp.ofLp_smul,
          WithLp.ofLp_toLp]
      rw [hvec, hsk_eq, norm_smul, norm_smul, Real.norm_of_nonneg hα_pos.le,
        mul_div_mul_left _ _ hα_pos.ne']
    have hwhitened :
        S *ᵥ ((B k j - HStar) *ᵥ sk.ofLp) =
          (mbfgsBTilde F xStar B k j - 1) *ᵥ mbfgsSTilde F xStar x k j := by
      rw [mbfgsBTilde_def, mbfgsSTilde_def]
      exact rpow_neg_half_mulVec_sub_self (hHess j) (B k j) sk.ofLp
    have h1 :
        ‖WithLp.toLp 2 ((B k j - HStar) *ᵥ sk.ofLp)‖ ≤
          ‖R‖ * ‖WithLp.toLp 2 ((mbfgsBTilde F xStar B k j - 1) *ᵥ mbfgsSTilde F xStar x k j)‖ := by
      have hid : WithLp.toLp 2 ((B k j - HStar) *ᵥ sk.ofLp) =
          WithLp.toLp 2 (R *ᵥ (WithLp.toLp 2 (S *ᵥ ((B k j - HStar) *ᵥ sk.ofLp))).ofLp) := by
        apply WithLp.ofLp_injective 2
        rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp, mulVec_mulVec,
          rpow_half_mul_rpow_neg_half (hHess j), one_mulVec]
      rw [hid, ← hwhitened]
      exact R.l2_opNorm_mulVec _
    have h2 : ‖WithLp.toLp 2 (mbfgsSTilde F xStar x k j)‖ ≤ ‖R‖ * ‖sk‖ := by
      rw [mbfgsSTilde_def]; exact R.l2_opNorm_mulVec sk
    rw [hscale]
    calc ‖WithLp.toLp 2 ((B k j - HStar) *ᵥ sk.ofLp)‖ / ‖sk‖
        ≤ (‖R‖ * ‖WithLp.toLp 2 ((mbfgsBTilde F xStar B k j - 1) *ᵥ
              mbfgsSTilde F xStar x k j)‖) / ‖sk‖ :=
          div_le_div_of_nonneg_right h1 hsk_pos.le
      _ = (‖R‖ * q_tilde k) * (‖WithLp.toLp 2 (mbfgsSTilde F xStar x k j)‖ / ‖sk‖) := by
          dsimp only [q_tilde]; field_simp [hsTilde_pos.ne', hsk_pos.ne']
      _ ≤ (‖R‖ * q_tilde k) * ‖R‖ :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ hsk_pos).mpr h2)
            (mul_nonneg (norm_nonneg R) (div_nonneg (norm_nonneg _) (norm_nonneg _)))
      _ = ‖R‖ ^ 2 * q_tilde k := by ring
  refine squeeze_zero (fun k ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)) hstep_quot ?_
  simpa only [mul_zero] using hq_tilde_lim.const_mul (‖R‖ ^ 2)

/-- Operator-action form of the multiobjective Dennis–Moré characterization in terms of
`Matrix.toEuclideanCLM`. -/
theorem tendsto_dennisMore_toEuclideanCLM_isMBFGSSequence {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax ν M : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (hF2 : ContDiff ℝ 2 F)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hOpt : IsLocallyEfficient Set.univ F xStar)
    (hHess : ∀ j, (Optimization.hessianMatrix (fun y ↦ F y j) xStar).PosDef)
    (hν : ν ∈ Set.Ioc (0 : ℝ) 1) (hM : 0 < M)
    (hHolder : ∀ᶠ y in 𝓝 xStar, ∀ j,
      ‖Optimization.hessianMatrix (fun z ↦ F z j) y -
        Optimization.hessianMatrix (fun z ↦ F z j) xStar‖ ≤ M * ‖y - xStar‖ ^ ν)
    (hr_sum : ∀ j, Summable fun k ↦ mbfgsRegParam F (x k) (x (k + 1)) (μ k) (ϑ k) j) :
    ∀ j, Tendsto (fun k ↦
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (B k j - Optimization.hessianMatrix (fun y ↦ F y j) xStar)
        (quasiNewtonDir F (B k) (x k))‖ /
      ‖quasiNewtonDir F (B k) (x k)‖) atTop (𝓝 0) := by
  have hdm := tendsto_dennisMore_isMBFGSSequence
    hseq hF2 hx_lim hOpt hHess hν hM hHolder hr_sum
  intro j
  refine (hdm j).congr fun k ↦ ?_
  have hid :
      WithLp.toLp 2 ((B k j - Optimization.hessianMatrix (fun y ↦ F y j) xStar) *ᵥ
        (quasiNewtonDir F (B k) (x k)).ofLp) =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (B k j - Optimization.hessianMatrix (fun y ↦ F y j) xStar)
        (quasiNewtonDir F (B k) (x k)) := rfl
  rw [hid]

end DennisMore

/-! ### Direction decay, eventual unit step, and superlinear local convergence -/

section SuperlinearConvergence

private lemma eventually_quad_B_ge_half_L_low {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax ν M : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (hF2 : ContDiff ℝ 2 F)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hOpt : IsLocallyEfficient Set.univ F xStar)
    (hHess : ∀ j, (Optimization.hessianMatrix (fun y ↦ F y j) xStar).PosDef)
    (hν : ν ∈ Set.Ioc (0 : ℝ) 1) (hM : 0 < M)
    (hHolder : ∀ᶠ y in 𝓝 xStar, ∀ j,
      ‖Optimization.hessianMatrix (fun z ↦ F z j) y -
        Optimization.hessianMatrix (fun z ↦ F z j) xStar‖ ≤ M * ‖y - xStar‖ ^ ν)
    (hr_sum : ∀ j, Summable fun k ↦ mbfgsRegParam F (x k) (x (k + 1)) (μ k) (ϑ k) j) :
    ∃ r₀ > 0, ∃ L_low > 0, ∃ L_high > 0,
      (∀ j, ∀ y₁ ∈ Metric.ball xStar r₀, ∀ y₂ ∈ Metric.ball xStar r₀,
        F y₁ j + ⟪gradient (fun w ↦ F w j) y₁, y₂ - y₁⟫_ℝ +
          (L_low / 2) * ‖y₂ - y₁‖ ^ 2 ≤ F y₂ j) ∧
      (∀ j, ∀ y₁ ∈ Metric.ball xStar r₀, ∀ y₂ ∈ Metric.ball xStar r₀,
        ‖gradient (fun w ↦ F w j) y₁ - gradient (fun w ↦ F w j) y₂‖ ≤
          L_high * ‖y₁ - y₂‖) ∧
      ∀ᶠ k in atTop, ∀ j,
        (L_low / 2) * ‖quasiNewtonDir F (B k) (x k)‖ ^ 2 ≤
          (quasiNewtonDir F (B k) (x k)).ofLp ⬝ᵥ
            (B k j *ᵥ (quasiNewtonDir F (B k) (x k)).ofLp) := by
  obtain ⟨r₀, hr₀, L_low, hL_low, L_high, hL_high, _, hhess, hsc, _, hlip⟩ :=
    exists_ball_hessian_bounds hF2 hHess
  have hdm := tendsto_dennisMore_isMBFGSSequence
    hseq hF2 hx_lim hOpt hHess hν hM hHolder hr_sum
  have hev_dm : ∀ᶠ k in atTop, ∀ j,
      ‖WithLp.toLp 2 ((B k j - Optimization.hessianMatrix (fun y ↦ F y j) xStar) *ᵥ
        (quasiNewtonDir F (B k) (x k)).ofLp)‖ /
        ‖quasiNewtonDir F (B k) (x k)‖ ≤ L_low / 2 := by
    rw [Filter.eventually_all]; intro j
    exact (hdm j).eventually (Iic_mem_nhds (half_pos hL_low))
  refine ⟨r₀, hr₀, L_low, hL_low, L_high, hL_high, hsc, hlip, ?_⟩
  filter_upwards [hev_dm] with k hk j
  let dk := quasiNewtonDir F (B k) (x k)
  have hdk_pos : 0 < ‖dk‖ := norm_pos_iff.mpr (hseq.dir_ne_zero k)
  have hcs := abs_inner_toLp_mulVec_le ((div_le_iff₀ hdk_pos).mp (hk j))
  have hdiff_dot :
      dk.ofLp ⬝ᵥ ((B k j - Optimization.hessianMatrix (fun y ↦ F y j) xStar) *ᵥ dk.ofLp) =
        dk.ofLp ⬝ᵥ (B k j *ᵥ dk.ofLp) -
          dk.ofLp ⬝ᵥ (Optimization.hessianMatrix (fun y ↦ F y j) xStar *ᵥ dk.ofLp) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
  have hstar_low := (hhess j xStar (Metric.mem_ball_self hr₀) dk).1
  have habs := (abs_le.mp hcs).1
  rw [hdiff_dot] at habs
  linarith

private lemma eventually_seg_hessian_and_dennisMore {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax ν M : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hν : ν ∈ Set.Ioc (0 : ℝ) 1)
    (hHolder : ∀ᶠ y in 𝓝 xStar, ∀ j,
      ‖Optimization.hessianMatrix (fun z ↦ F z j) y -
        Optimization.hessianMatrix (fun z ↦ F z j) xStar‖ ≤ M * ‖y - xStar‖ ^ ν)
    (hd_lim : Tendsto (fun k ↦ quasiNewtonDir F (B k) (x k)) atTop (𝓝 0))
    (hdm : ∀ j, Tendsto (fun k ↦
      ‖WithLp.toLp 2 ((B k j - Optimization.hessianMatrix (fun y ↦ F y j) xStar) *ᵥ
        (quasiNewtonDir F (B k) (x k)).ofLp)‖ /
      ‖quasiNewtonDir F (B k) (x k)‖) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      (∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖Optimization.hessianMatrix (fun z ↦ F z j)
            (x k + t • quasiNewtonDir F (B k) (x k)) -
          Optimization.hessianMatrix (fun z ↦ F z j) xStar‖ ≤ ε) ∧
      ∀ j,
        ‖WithLp.toLp 2 ((B k j - Optimization.hessianMatrix (fun y ↦ F y j) xStar) *ᵥ
          (quasiNewtonDir F (B k) (x k)).ofLp)‖ ≤
          ε * ‖quasiNewtonDir F (B k) (x k)‖ := by
  obtain ⟨δ, hδ_pos, hδ⟩ := norm_hessian_eventually_le hν hHolder hε
  have hev_x : ∀ᶠ k in atTop, x k ∈ Metric.ball xStar (δ / 2) :=
    hx_lim.eventually (Metric.ball_mem_nhds xStar (half_pos hδ_pos))
  have hev_d : ∀ᶠ k in atTop, ‖quasiNewtonDir F (B k) (x k)‖ < δ / 2 := by
    simpa only [dist_zero_right] using hd_lim.eventually (Metric.ball_mem_nhds 0 (half_pos hδ_pos))
  have hev_dm : ∀ᶠ k in atTop, ∀ j,
      ‖WithLp.toLp 2 ((B k j - Optimization.hessianMatrix (fun y ↦ F y j) xStar) *ᵥ
        (quasiNewtonDir F (B k) (x k)).ofLp)‖ /
        ‖quasiNewtonDir F (B k) (x k)‖ ≤ ε := by
    rw [Filter.eventually_all]; intro j; exact (hdm j).eventually (Iic_mem_nhds hε)
  filter_upwards [hev_x, hev_d, hev_dm] with k hxk hdk hdm_k
  let dk := quasiNewtonDir F (B k) (x k)
  refine ⟨fun j t ht ↦ hδ (x k + t • dk) ?_ j, fun j ↦ ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have hdist_x : ‖x k - xStar‖ < δ / 2 := by simpa only [Metric.mem_ball, dist_eq_norm] using hxk
    calc ‖(x k + t • dk) - xStar‖
        = ‖(x k - xStar) + t • dk‖ := by congr 1; abel
      _ ≤ ‖x k - xStar‖ + ‖t • dk‖ := norm_add_le _ _
      _ = ‖x k - xStar‖ + t * ‖dk‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1]
      _ ≤ ‖x k - xStar‖ + 1 * ‖dk‖ := by gcongr; exact ht.2
      _ < δ / 2 + δ / 2 := by linarith
      _ = δ := add_halves δ
  · exact (div_le_iff₀ (norm_pos_iff.mpr (hseq.dir_ne_zero k))).mp (hdm_k j)

private lemma eventually_neg_quasiNewtonVal_ge {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax L_low : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ)
    (hquad : ∀ᶠ k in atTop, ∀ j,
      (L_low / 2) * ‖quasiNewtonDir F (B k) (x k)‖ ^ 2 ≤
        (quasiNewtonDir F (B k) (x k)).ofLp ⬝ᵥ (B k j *ᵥ (quasiNewtonDir F (B k) (x k)).ofLp)) :
    ∀ᶠ k in atTop,
      (L_low / 4) * ‖quasiNewtonDir F (B k) (x k)‖ ^ 2 ≤ -quasiNewtonVal F (B k) (x k) := by
  filter_upwards [hquad] with k hk
  let dk := quasiNewtonDir F (B k) (x k)
  obtain ⟨lamk, hKKT⟩ := exists_isQuasiNewtonKKTMultiplier F (x k) (hseq.posDef_B k)
  have hval := quasiNewtonVal_eq_neg_half_quad hKKT
  obtain ⟨hlam_nn, hlam_sum⟩ := mem_stdSimplexSet_iff.mp hKKT.1
  have hquad_exp : dk.ofLp ⬝ᵥ ((∑ j, lamk j • B k j) *ᵥ dk.ofLp) =
      ∑ j, lamk j * (dk.ofLp ⬝ᵥ (B k j *ᵥ dk.ofLp)) := by
    rw [sum_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hsum_ge : (L_low / 2) * ‖dk‖ ^ 2 ≤
      dk.ofLp ⬝ᵥ ((∑ j, lamk j • B k j) *ᵥ dk.ofLp) := by
    rw [hquad_exp]
    calc (L_low / 2) * ‖dk‖ ^ 2
        = ∑ j, lamk j * ((L_low / 2) * ‖dk‖ ^ 2) := by rw [← Finset.sum_mul, hlam_sum, one_mul]
      _ ≤ ∑ j, lamk j * (dk.ofLp ⬝ᵥ (B k j *ᵥ dk.ofLp)) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hk j) (hlam_nn j)
  linarith

/-- Quantitative eventual bound `‖quasiNewtonDir F (B k) (x k)‖ ≤ C * ‖x k - xStar‖` along a
convergent modified BFGS sequence under the Dennis–Moré hypotheses. -/
theorem eventually_norm_quasiNewtonDir_le_isMBFGSSequence {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax ν M : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (hF2 : ContDiff ℝ 2 F)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hOpt : IsLocallyEfficient Set.univ F xStar)
    (hHess : ∀ j, (Optimization.hessianMatrix (fun y ↦ F y j) xStar).PosDef)
    (hν : ν ∈ Set.Ioc (0 : ℝ) 1) (hM : 0 < M)
    (hHolder : ∀ᶠ y in 𝓝 xStar, ∀ j,
      ‖Optimization.hessianMatrix (fun z ↦ F z j) y -
        Optimization.hessianMatrix (fun z ↦ F z j) xStar‖ ≤ M * ‖y - xStar‖ ^ ν)
    (hr_sum : ∀ j, Summable fun k ↦ mbfgsRegParam F (x k) (x (k + 1)) (μ k) (ϑ k) j) :
    ∃ C > 0, ∀ᶠ k in atTop, ‖quasiNewtonDir F (B k) (x k)‖ ≤ C * ‖x k - xStar‖ := by
  obtain ⟨r₀, hr₀, L_low, hL_low, L_high, hL_high, _, hlip, hquad⟩ :=
    eventually_quad_B_ge_half_L_low hseq hF2 hx_lim hOpt hHess hν hM hHolder hr_sum
  have hcrit : IsParetoCritical F xStar :=
    hOpt.isLocallyWeaklyEfficient.isParetoCritical fun j ↦
      ((contDiff_coord (hF2.of_le one_le_two) j).differentiable one_ne_zero) xStar
  obtain ⟨lamStar, hlam_nn, hlam_sum, hlam_grad⟩ := isParetoCritical_iff_gradient.mp hcrit
  refine ⟨4 * L_high / L_low, by positivity, ?_⟩
  filter_upwards [hx_lim.eventually (Metric.ball_mem_nhds xStar hr₀), hquad] with k hxk hquad_k
  let dk := quasiNewtonDir F (B k) (x k)
  have hdk_pos : 0 < ‖dk‖ := norm_pos_iff.mpr (hseq.dir_ne_zero k)
  have hsub_j : ∀ j, ⟪gradient (fun y ↦ F y j) (x k), dk⟫_ℝ +
      (1 / 2 : ℝ) * (dk.ofLp ⬝ᵥ (B k j *ᵥ dk.ofLp)) ≤ 0 := fun j ↦ by
    have hle := Finset.le_sup' (f := fun i ↦ ⟪gradient (fun y ↦ F y i) (x k), dk⟫_ℝ +
      (1 / 2 : ℝ) * (dk.ofLp ⬝ᵥ (B k i *ᵥ dk.ofLp))) (Finset.mem_univ j)
    rw [← quasiNewtonSubObj_apply, ← quasiNewtonVal_def] at hle
    exact hle.trans (quasiNewtonVal_nonpos (hseq.posDef_B k))
  have hsum_le : ∑ j, lamStar j * (⟪gradient (fun y ↦ F y j) (x k), dk⟫_ℝ +
      (1 / 2 : ℝ) * (dk.ofLp ⬝ᵥ (B k j *ᵥ dk.ofLp))) ≤ 0 :=
    (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hsub_j j) (hlam_nn j)).trans_eq
      (by simp)
  have hquad_sum : (L_low / 4) * ‖dk‖ ^ 2 ≤
      ∑ j, lamStar j * ((1 / 2 : ℝ) * (dk.ofLp ⬝ᵥ (B k j *ᵥ dk.ofLp))) := by
    calc (L_low / 4) * ‖dk‖ ^ 2
        = ∑ j, lamStar j * ((1 / 2 : ℝ) * ((L_low / 2) * ‖dk‖ ^ 2)) := by
          rw [← Finset.sum_mul, hlam_sum, one_mul]; ring
      _ ≤ ∑ j, lamStar j * ((1 / 2 : ℝ) * (dk.ofLp ⬝ᵥ (B k j *ᵥ dk.ofLp))) :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hquad_k j) (by norm_num))
              (hlam_nn j)
  have hgrad_star_zero : ∑ j, lamStar j * ⟪gradient (fun y ↦ F y j) xStar, dk⟫_ℝ = 0 := by
    calc ∑ j, lamStar j * ⟪gradient (fun y ↦ F y j) xStar, dk⟫_ℝ
        = ⟪∑ j, lamStar j • gradient (fun y ↦ F y j) xStar, dk⟫_ℝ := by
          rw [sum_inner]; exact Finset.sum_congr rfl fun j _ ↦ (real_inner_smul_left _ _ _).symm
      _ = 0 := by rw [hlam_grad, inner_zero_left]
  have hgrad_diff_le :
      -(∑ j, lamStar j * ⟪gradient (fun y ↦ F y j) (x k), dk⟫_ℝ) ≤
        L_high * ‖x k - xStar‖ * ‖dk‖ := by
    have hsplit : -(∑ j, lamStar j * ⟪gradient (fun y ↦ F y j) (x k), dk⟫_ℝ) =
        ∑ j, lamStar j * (-⟪gradient (fun y ↦ F y j) (x k) -
          gradient (fun y ↦ F y j) xStar, dk⟫_ℝ) := by
      calc -(∑ j, lamStar j * ⟪gradient (fun y ↦ F y j) (x k), dk⟫_ℝ)
          = -(∑ j, lamStar j * ⟪gradient (fun y ↦ F y j) (x k), dk⟫_ℝ) +
              ∑ j, lamStar j * ⟪gradient (fun y ↦ F y j) xStar, dk⟫_ℝ := by
            rw [hgrad_star_zero, add_zero]
        _ = ∑ j, lamStar j * (-⟪gradient (fun y ↦ F y j) (x k) -
              gradient (fun y ↦ F y j) xStar, dk⟫_ℝ) := by
            rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [inner_sub_left]; ring
    rw [hsplit]
    calc ∑ j, lamStar j * (-⟪gradient (fun y ↦ F y j) (x k) -
            gradient (fun y ↦ F y j) xStar, dk⟫_ℝ)
        ≤ ∑ j, lamStar j * (‖gradient (fun y ↦ F y j) (x k) -
            gradient (fun y ↦ F y j) xStar‖ * ‖dk‖) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)) (hlam_nn j)
      _ ≤ ∑ j, lamStar j * ((L_high * ‖x k - xStar‖) * ‖dk‖) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hlip j (x k) hxk xStar (Metric.mem_ball_self hr₀))
              hdk_pos.le) (hlam_nn j)
      _ = L_high * ‖x k - xStar‖ * ‖dk‖ := by rw [← Finset.sum_mul, hlam_sum, one_mul]
  simp only [mul_add, Finset.sum_add_distrib] at hsum_le
  have hsq_le : (L_low / 4) * ‖dk‖ * ‖dk‖ ≤ (L_high * ‖x k - xStar‖) * ‖dk‖ := by
    simpa only [sq, mul_assoc] using (by linarith : (L_low / 4) * ‖dk‖ ^ 2 ≤
      L_high * ‖x k - xStar‖ * ‖dk‖)
  calc ‖dk‖ = (4 / L_low) * ((L_low / 4) * ‖dk‖) := by field_simp [hL_low.ne']
    _ ≤ (4 / L_low) * (L_high * ‖x k - xStar‖) :=
        mul_le_mul_of_nonneg_left (le_of_mul_le_mul_right hsq_le hdk_pos) (by positivity)
    _ = (4 * L_high / L_low) * ‖x k - xStar‖ := by ring

/-- Along a convergent modified BFGS sequence under the Dennis–Moré hypotheses, the quasi-Newton
search directions `quasiNewtonDir F (B k) (x k)` converge to `0`. -/
theorem tendsto_quasiNewtonDir_zero_of_isMBFGSSequence {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax ν M : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (hF2 : ContDiff ℝ 2 F)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hOpt : IsLocallyEfficient Set.univ F xStar)
    (hHess : ∀ j, (Optimization.hessianMatrix (fun y ↦ F y j) xStar).PosDef)
    (hν : ν ∈ Set.Ioc (0 : ℝ) 1) (hM : 0 < M)
    (hHolder : ∀ᶠ y in 𝓝 xStar, ∀ j,
      ‖Optimization.hessianMatrix (fun z ↦ F z j) y -
        Optimization.hessianMatrix (fun z ↦ F z j) xStar‖ ≤ M * ‖y - xStar‖ ^ ν)
    (hr_sum : ∀ j, Summable fun k ↦ mbfgsRegParam F (x k) (x (k + 1)) (μ k) (ϑ k) j) :
    Tendsto (fun k ↦ quasiNewtonDir F (B k) (x k)) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := eventually_norm_quasiNewtonDir_le_isMBFGSSequence
    hseq hF2 hx_lim hOpt hHess hν hM hHolder hr_sum
  have h1 : Tendsto (fun k ↦ ‖x k - xStar‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hx_lim.sub (tendsto_const_nhds (x := xStar))).norm
  exact squeeze_zero_norm' hC (by simpa only [mul_zero] using h1.const_mul C)

/-- Eventual admissibility of the unit step size `α = 1` for the multiobjective standard Wolfe
conditions along a convergent modified BFGS sequence under the Dennis–Moré hypotheses. -/
theorem eventually_unitStep_isMultiobjectiveWolfeStep {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax ν M : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (hF2 : ContDiff ℝ 2 F)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hOpt : IsLocallyEfficient Set.univ F xStar)
    (hHess : ∀ j, (Optimization.hessianMatrix (fun y ↦ F y j) xStar).PosDef)
    (hν : ν ∈ Set.Ioc (0 : ℝ) 1) (hM : 0 < M)
    (hHolder : ∀ᶠ y in 𝓝 xStar, ∀ j,
      ‖Optimization.hessianMatrix (fun z ↦ F z j) y -
        Optimization.hessianMatrix (fun z ↦ F z j) xStar‖ ≤ M * ‖y - xStar‖ ^ ν)
    (hr_sum : ∀ j, Summable fun k ↦ mbfgsRegParam F (x k) (x (k + 1)) (μ k) (ϑ k) j) :
    ∀ᶠ k in atTop,
      IsMultiobjectiveWolfeStep F ρ σ (x k) (quasiNewtonDir F (B k) (x k)) 1 := by
  obtain ⟨_, _, L_low, hL_low, _, _, _, _, hquad⟩ :=
    eventually_quad_B_ge_half_L_low hseq hF2 hx_lim hOpt hHess hν hM hHolder hr_sum
  have hneg_val := eventually_neg_quasiNewtonVal_ge hseq hquad
  have hd_lim := tendsto_quasiNewtonDir_zero_of_isMBFGSSequence
    hseq hF2 hx_lim hOpt hHess hν hM hHolder hr_sum
  have hdm := tendsto_dennisMore_isMBFGSSequence
    hseq hF2 hx_lim hOpt hHess hν hM hHolder hr_sum
  have hσ_pos : 0 < σ := hseq.ρ_mem.1.trans hseq.σ_mem.1
  have h1m2ρ_pos : 0 < 1 / 2 - ρ := sub_pos.mpr hseq.ρ_mem.2
  let ε : ℝ := min ((1 / 2 - ρ) * L_low / 6) (σ * L_low / 8)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hev := eventually_seg_hessian_and_dennisMore hseq hx_lim hν hHolder hd_lim hdm hε_pos
  filter_upwards [hneg_val, hev] with k hval_k ⟨hseg_H, hdm_k⟩
  let dk := quasiNewtonDir F (B k) (x k)
  have hdm_quad : ∀ j,
      |dk.ofLp ⬝ᵥ ((B k j - Optimization.hessianMatrix (fun z ↦ F z j) xStar) *ᵥ dk.ofLp)| ≤
        ε * ‖dk‖ ^ 2 := fun j ↦
    (abs_inner_toLp_mulVec_le (hdm_k j)).trans_eq (by ring)
  have hD_lt_val :=
    (not_isParetoCritical_quasiNewton_bounds (hseq.posDef_B k) (hseq.not_isParetoCritical k)).2.1
  have hval_le_half := quasiNewtonVal_le_half_maxDirDeriv (F := F) (x := x k) (hseq.posDef_B k)
  rw [isMultiobjectiveWolfeStep_iff]
  refine ⟨zero_lt_one, fun j ↦ ?_, ?_⟩
  · have htaylor := abs_taylor_second_order_sub_le (contDiff_coord hF2 j) hε_pos.le (hseg_H j)
    have hquad_j := abs_le.mp (hdm_quad j)
    have hdiff_dot :
        dk.ofLp ⬝ᵥ ((B k j - Optimization.hessianMatrix (fun z ↦ F z j) xStar) *ᵥ dk.ofLp) =
          dk.ofLp ⬝ᵥ (B k j *ᵥ dk.ofLp) -
            dk.ofLp ⬝ᵥ (Optimization.hessianMatrix (fun z ↦ F z j) xStar *ᵥ dk.ofLp) := by
      rw [Matrix.sub_mulVec, dotProduct_sub]
    rw [hdiff_dot] at hquad_j
    have hsub_le_val : ⟪gradient (fun y ↦ F y j) (x k), dk⟫_ℝ +
        (1 / 2 : ℝ) * (dk.ofLp ⬝ᵥ (B k j *ᵥ dk.ofLp)) ≤ quasiNewtonVal F (B k) (x k) := by
      rw [quasiNewtonVal_def, quasiNewtonSubObj_apply]
      exact Finset.le_sup' (f := fun i ↦ ⟪gradient (fun y ↦ F y i) (x k), dk⟫_ℝ +
        (1 / 2 : ℝ) * (dk.ofLp ⬝ᵥ (B k i *ᵥ dk.ofLp))) (Finset.mem_univ j)
    have hF_le : F (x k + (1 : ℝ) • dk) j - F (x k) j ≤
        quasiNewtonVal F (B k) (x k) + (3 / 2 : ℝ) * ε * ‖dk‖ ^ 2 := by
      rw [one_smul]; linarith [(abs_le.mp htaylor).2, hquad_j.1]
    have hε_arm : (3 / 2 : ℝ) * ε ≤ (1 / 2 - ρ) * L_low / 4 := by
      have h1 : ε ≤ (1 / 2 - ρ) * L_low / 6 := min_le_left _ _; linarith
    have hval_arm : quasiNewtonVal F (B k) (x k) - ρ * maxDirDeriv F (x k) dk ≤
        -((1 / 2 - ρ) * L_low / 4) * ‖dk‖ ^ 2 := by
      have h1 : quasiNewtonVal F (B k) (x k) - ρ * maxDirDeriv F (x k) dk ≤
          (1 / 2 - ρ) * maxDirDeriv F (x k) dk := by linarith
      have h2 : (1 / 2 - ρ) * maxDirDeriv F (x k) dk ≤
          (1 / 2 - ρ) * (-(L_low / 4 * ‖dk‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) h1m2ρ_pos.le
      linarith
    have hrem : (3 / 2 : ℝ) * ε * ‖dk‖ ^ 2 ≤ ((1 / 2 - ρ) * L_low / 4) * ‖dk‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hε_arm (sq_nonneg _)
    linarith
  · obtain ⟨lamk, hKKT⟩ := exists_isQuasiNewtonKKTMultiplier F (x k) (hseq.posDef_B k)
    obtain ⟨hlam_mem, hstat, -⟩ := isQuasiNewtonKKTMultiplier_iff.mp hKKT
    obtain ⟨hlam_nn, hlam_sum⟩ := mem_stdSimplexSet_iff.mp hlam_mem
    let g : ℝ → ℝ := fun t ↦ ∑ j, lamk j * ⟪gradient (fun y ↦ F y j) (x k + t • dk), dk⟫_ℝ
    let g' : ℝ → ℝ := fun t ↦ ∑ j, lamk j *
      (dk.ofLp ⬝ᵥ (Optimization.hessianMatrix (fun z ↦ F z j) (x k + t • dk) *ᵥ dk.ofLp))
    have hg_deriv : ∀ t, HasDerivAt g (g' t) t := fun t ↦ by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have h2 := (gradient_ray_hasDerivAt (contDiff_coord hF2 j) (x k) dk t).inner ℝ
        (hasDerivAt_const t dk)
      simp only [inner_zero_right, zero_add] at h2
      rw [inner_fderiv_gradient_eq_quad (contDiff_coord hF2 j)] at h2
      exact h2.const_mul (lamk j)
    obtain ⟨tk, htk, hslope⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hg_deriv t)
    rw [sub_zero, div_one] at hslope
    have hg0 : g 0 = -(∑ j, lamk j * (dk.ofLp ⬝ᵥ (B k j *ᵥ dk.ofLp))) := by
      dsimp only [g]; simp only [zero_smul, add_zero]
      have h1 : ∑ j, lamk j * ⟪gradient (fun y ↦ F y j) (x k), dk⟫_ℝ =
          (∑ j, lamk j • (gradient (fun y ↦ F y j) (x k)).ofLp) ⬝ᵥ dk.ofLp := by
        rw [sum_dotProduct]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [smul_dotProduct, smul_eq_mul, inner_eq_ofLp_dotProduct, dotProduct_comm]
      have h2 : (∑ j, lamk j • (gradient (fun y ↦ F y j) (x k)).ofLp) ⬝ᵥ dk.ofLp =
          -((∑ j, lamk j • B k j) *ᵥ dk.ofLp) ⬝ᵥ dk.ofLp := by rw [hstat, neg_neg]
      have h3 : ((∑ j, lamk j • B k j) *ᵥ dk.ofLp) ⬝ᵥ dk.ofLp =
          ∑ j, lamk j * (dk.ofLp ⬝ᵥ (B k j *ᵥ dk.ofLp)) := by
        rw [sum_mulVec, sum_dotProduct]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [smul_mulVec, smul_dotProduct, smul_eq_mul, dotProduct_comm]
      rw [h1, h2, neg_dotProduct, h3]
    have hg1 : g 1 = ∑ j, lamk j *
        (dk.ofLp ⬝ᵥ ((Optimization.hessianMatrix (fun z ↦ F z j) (x k + tk • dk) - B k j) *ᵥ
          dk.ofLp)) := by
      rw [show g 1 = g 0 + g' tk by linarith, hg0, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.sub_mulVec, dotProduct_sub]; ring
    have hg1_abs : |g 1| ≤ 2 * ε * ‖dk‖ ^ 2 := by
      rw [hg1]
      calc |∑ j, lamk j * (dk.ofLp ⬝ᵥ
              ((Optimization.hessianMatrix (fun z ↦ F z j) (x k + tk • dk) - B k j) *ᵥ dk.ofLp))|
          ≤ ∑ j, |lamk j * (dk.ofLp ⬝ᵥ
              ((Optimization.hessianMatrix (fun z ↦ F z j) (x k + tk • dk) - B k j) *ᵥ dk.ofLp))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, lamk j * |dk.ofLp ⬝ᵥ
              ((Optimization.hessianMatrix (fun z ↦ F z j) (x k + tk • dk) - B k j) *ᵥ dk.ofLp)| :=
            Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hlam_nn j)]
        _ ≤ ∑ j, lamk j * (2 * ε * ‖dk‖ ^ 2) := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hlam_nn j)
            have hsp : dk.ofLp ⬝ᵥ
                ((Optimization.hessianMatrix (fun z ↦ F z j) (x k + tk • dk) - B k j) *ᵥ dk.ofLp) =
                dk.ofLp ⬝ᵥ ((Optimization.hessianMatrix (fun z ↦ F z j) (x k + tk • dk) -
                  Optimization.hessianMatrix (fun z ↦ F z j) xStar) *ᵥ dk.ofLp) -
                dk.ofLp ⬝ᵥ ((B k j - Optimization.hessianMatrix (fun z ↦ F z j) xStar) *ᵥ
                  dk.ofLp) := by
              have hm : Optimization.hessianMatrix (fun z ↦ F z j) (x k + tk • dk) - B k j =
                  (Optimization.hessianMatrix (fun z ↦ F z j) (x k + tk • dk) -
                    Optimization.hessianMatrix (fun z ↦ F z j) xStar) -
                  (B k j - Optimization.hessianMatrix (fun z ↦ F z j) xStar) := by abel
              rw [hm, Matrix.sub_mulVec, dotProduct_sub]
            have hterm1 :
                |dk.ofLp ⬝ᵥ ((Optimization.hessianMatrix (fun z ↦ F z j) (x k + tk • dk) -
                    Optimization.hessianMatrix (fun z ↦ F z j) xStar) *ᵥ dk.ofLp)| ≤
                  ε * ‖dk‖ ^ 2 := by
              calc |dk.ofLp ⬝ᵥ ((Optimization.hessianMatrix (fun z ↦ F z j) (x k + tk • dk) -
                      Optimization.hessianMatrix (fun z ↦ F z j) xStar) *ᵥ dk.ofLp)|
                  ≤ ‖Optimization.hessianMatrix (fun z ↦ F z j) (x k + tk • dk) -
                      Optimization.hessianMatrix (fun z ↦ F z j) xStar‖ * ‖dk‖ * ‖dk‖ :=
                    abs_dotProduct_mulVec_le _ dk dk
                _ ≤ ε * ‖dk‖ * ‖dk‖ := by gcongr; exact hseg_H j tk (Set.Ioo_subset_Icc_self htk)
                _ = ε * ‖dk‖ ^ 2 := by ring
            rw [hsp]
            linarith [abs_sub
              (dk.ofLp ⬝ᵥ ((Optimization.hessianMatrix (fun z ↦ F z j) (x k + tk • dk) -
                Optimization.hessianMatrix (fun z ↦ F z j) xStar) *ᵥ dk.ofLp))
              (dk.ofLp ⬝ᵥ ((B k j - Optimization.hessianMatrix (fun z ↦ F z j) xStar) *ᵥ dk.ofLp)),
              hterm1, hdm_quad j]
        _ = 2 * ε * ‖dk‖ ^ 2 := by rw [← Finset.sum_mul, hlam_sum, one_mul]
    have hg1_le_max : g 1 ≤ maxDirDeriv F (x k + (1 : ℝ) • dk) dk := by
      dsimp only [g]; rw [one_smul]
      calc ∑ j, lamk j * ⟪gradient (fun y ↦ F y j) (x k + dk), dk⟫_ℝ
          ≤ ∑ j, lamk j * maxDirDeriv F (x k + dk) dk :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (inner_gradient_le_maxDirDeriv F (x k + dk) dk j)
                (hlam_nn j)
        _ = maxDirDeriv F (x k + dk) dk := by rw [← Finset.sum_mul, hlam_sum, one_mul]
    have hε_curv : 2 * ε ≤ σ * L_low / 4 := by
      have h1 : ε ≤ σ * L_low / 8 := min_le_right _ _; linarith
    have hD_neg : maxDirDeriv F (x k) dk ≤ -(L_low / 4 * ‖dk‖ ^ 2) := by linarith
    have hσD : σ * maxDirDeriv F (x k) dk ≤ -(σ * L_low / 4) * ‖dk‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hD_neg hσ_pos.le).trans_eq (by ring)
    have hcurv_rem : -(σ * L_low / 4) * ‖dk‖ ^ 2 ≤ -(2 * ε * ‖dk‖ ^ 2) := by
      nlinarith [sq_nonneg ‖dk‖]
    linarith [(abs_le.mp hg1_abs).1]

/-- Eventual acceptance of the exact unit step size `α k = 1` along a convergent modified BFGS
sequence under the Dennis–Moré hypotheses. -/
theorem eventually_step_eq_one_of_isMBFGSSequence {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax ν M : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (hF2 : ContDiff ℝ 2 F)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hOpt : IsLocallyEfficient Set.univ F xStar)
    (hHess : ∀ j, (Optimization.hessianMatrix (fun y ↦ F y j) xStar).PosDef)
    (hν : ν ∈ Set.Ioc (0 : ℝ) 1) (hM : 0 < M)
    (hHolder : ∀ᶠ y in 𝓝 xStar, ∀ j,
      ‖Optimization.hessianMatrix (fun z ↦ F z j) y -
        Optimization.hessianMatrix (fun z ↦ F z j) xStar‖ ≤ M * ‖y - xStar‖ ^ ν)
    (hr_sum : ∀ j, Summable fun k ↦ mbfgsRegParam F (x k) (x (k + 1)) (μ k) (ϑ k) j) :
    ∀ᶠ k in atTop, α k = 1 :=
  (eventually_unitStep_isMultiobjectiveWolfeStep
    hseq hF2 hx_lim hOpt hHess hν hM hHolder hr_sum).mono fun k hk ↦ hseq.unit_step k hk

/-- Superlinear local convergence in `IsLittleO` form along a convergent modified BFGS sequence
under the Dennis–Moré hypotheses. -/
theorem isLittleO_superlinear_isMBFGSSequence {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax ν M : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (hF2 : ContDiff ℝ 2 F)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hOpt : IsLocallyEfficient Set.univ F xStar)
    (hHess : ∀ j, (Optimization.hessianMatrix (fun y ↦ F y j) xStar).PosDef)
    (hν : ν ∈ Set.Ioc (0 : ℝ) 1) (hM : 0 < M)
    (hHolder : ∀ᶠ y in 𝓝 xStar, ∀ j,
      ‖Optimization.hessianMatrix (fun z ↦ F z j) y -
        Optimization.hessianMatrix (fun z ↦ F z j) xStar‖ ≤ M * ‖y - xStar‖ ^ ν)
    (hr_sum : ∀ j, Summable fun k ↦ mbfgsRegParam F (x k) (x (k + 1)) (μ k) (ϑ k) j) :
    Asymptotics.IsLittleO atTop (fun k ↦ x (k + 1) - xStar) (fun k ↦ x k - xStar) := by
  obtain ⟨r₀, hr₀, L_low, hL_low, _, _, _, _, hsc, _, _⟩ :=
    exists_ball_hessian_bounds hF2 hHess
  obtain ⟨Cd, hCd_pos, hdir_le⟩ := eventually_norm_quasiNewtonDir_le_isMBFGSSequence
    hseq hF2 hx_lim hOpt hHess hν hM hHolder hr_sum
  have hd_lim := tendsto_quasiNewtonDir_zero_of_isMBFGSSequence
    hseq hF2 hx_lim hOpt hHess hν hM hHolder hr_sum
  have hdm := tendsto_dennisMore_isMBFGSSequence
    hseq hF2 hx_lim hOpt hHess hν hM hHolder hr_sum
  have hunit := eventually_step_eq_one_of_isMBFGSSequence
    hseq hF2 hx_lim hOpt hHess hν hM hHolder hr_sum
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let ε : ℝ := c * L_low / (2 * Cd)
  have hε_pos : 0 < ε := by positivity
  have hev := eventually_seg_hessian_and_dennisMore
    hseq hx_lim hν hHolder hd_lim hdm (half_pos hε_pos)
  have hev_x_next : ∀ᶠ k in atTop, x (k + 1) ∈ Metric.ball xStar r₀ :=
    (hx_lim.comp (tendsto_add_atTop_nat 1)).eventually (Metric.ball_mem_nhds xStar hr₀)
  filter_upwards [hunit, hev_x_next, hdir_le, hev] with
    k hk_unit hxk1 hdir_k ⟨hseg_H, hdm_k⟩
  let dk := quasiNewtonDir F (B k) (x k)
  have hx_succ : x (k + 1) = x k + dk := by rw [hseq.x_succ k, hk_unit, one_smul]
  have hsd_bound : ‖x (k + 1) - xStar‖ ≤ (2 / L_low) * ‖steepestDescentDirAt F (x (k + 1))‖ :=
    norm_sub_le_div_steepestDescentDirAt_of_quad_lower hL_low (Metric.mem_ball_self hr₀) hsc hxk1
      fun j ↦ (forall_obj_lt_of_tendsto_isMBFGSSequence hseq (hF2.of_le one_le_two) hx_lim
        (k + 1) j).le
  obtain ⟨lamk, hKKT⟩ := exists_isQuasiNewtonKKTMultiplier F (x k) (hseq.posDef_B k)
  let HStar : Fin m → Matrix (Fin n) (Fin n) ℝ := fun j ↦
    Optimization.hessianMatrix (fun y ↦ F y j) xStar
  have hsd_le_sum : ‖steepestDescentDirAt F (x (k + 1))‖ ≤
      ‖∑ j, lamk j • gradient (fun y ↦ F y j) (x k + dk)‖ := by
    rw [← hx_succ]; exact norm_steepestDescentDirAt_le_norm_sum_smul F (x (k + 1)) hKKT.1
  have hterm1 :
      ‖∑ j, lamk j • (gradient (fun y ↦ F y j) (x k + dk) - gradient (fun y ↦ F y j) (x k) -
          WithLp.toLp 2 (HStar j *ᵥ dk.ofLp))‖ ≤ (ε / 2) * ‖dk‖ :=
    norm_sum_smul_le_of_stdSimplexSet hKKT.1 fun j ↦ by
      simpa only [one_smul, mul_one] using norm_gradient_sub_hessian_mulVec_le
        (contDiff_coord hF2 j) (hseg_H j) ⟨zero_le_one, le_rfl⟩
  have hterm2 :
      ‖∑ j, lamk j • WithLp.toLp 2 ((HStar j - B k j) *ᵥ dk.ofLp)‖ ≤ (ε / 2) * ‖dk‖ :=
    norm_sum_smul_le_of_stdSimplexSet hKKT.1 fun j ↦ by
      have hneg : WithLp.toLp 2 ((HStar j - B k j) *ᵥ dk.ofLp) =
          -WithLp.toLp 2 ((B k j - HStar j) *ᵥ dk.ofLp) := by
        apply WithLp.ofLp_injective 2; simp only [WithLp.ofLp_neg, Matrix.sub_mulVec]; abel
      rw [hneg, norm_neg]; exact hdm_k j
  have hsum_norm : ‖∑ j, lamk j • gradient (fun y ↦ F y j) (x k + dk)‖ ≤ ε * ‖dk‖ := by
    rw [sum_smul_gradient_add_kkt hKKT HStar]
    exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))
  calc ‖x (k + 1) - xStar‖
      ≤ (2 / L_low) * ‖steepestDescentDirAt F (x (k + 1))‖ := hsd_bound
    _ ≤ (2 / L_low) * ‖∑ j, lamk j • gradient (fun y ↦ F y j) (x k + dk)‖ :=
        mul_le_mul_of_nonneg_left hsd_le_sum (by positivity)
    _ ≤ (2 / L_low) * (ε * ‖dk‖) := mul_le_mul_of_nonneg_left hsum_norm (by positivity)
    _ ≤ (2 / L_low) * (ε * (Cd * ‖x k - xStar‖)) := by gcongr
    _ = c * ‖x k - xStar‖ := by dsimp only [ε]; field_simp [hL_low.ne', hCd_pos.ne']

/-- Superlinear local convergence ratio `‖x (k + 1) - xStar‖ / ‖x k - xStar‖ → 0` along a
convergent modified BFGS sequence under the Dennis–Moré hypotheses. -/
theorem tendsto_superlinear_rate_isMBFGSSequence {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax ν M : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (hF2 : ContDiff ℝ 2 F)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hOpt : IsLocallyEfficient Set.univ F xStar)
    (hHess : ∀ j, (Optimization.hessianMatrix (fun y ↦ F y j) xStar).PosDef)
    (hν : ν ∈ Set.Ioc (0 : ℝ) 1) (hM : 0 < M)
    (hHolder : ∀ᶠ y in 𝓝 xStar, ∀ j,
      ‖Optimization.hessianMatrix (fun z ↦ F z j) y -
        Optimization.hessianMatrix (fun z ↦ F z j) xStar‖ ≤ M * ‖y - xStar‖ ^ ν)
    (hr_sum : ∀ j, Summable fun k ↦ mbfgsRegParam F (x k) (x (k + 1)) (μ k) (ϑ k) j) :
    Tendsto (fun k ↦ ‖x (k + 1) - xStar‖ / ‖x k - xStar‖) atTop (𝓝 0) := by
  have hlo := isLittleO_superlinear_isMBFGSSequence
    hseq hF2 hx_lim hOpt hHess hν hM hHolder hr_sum
  have hne : ∀ k, x k ≠ xStar := fun k ↦
    ne_limit_of_isLocallyWeaklyEfficient hseq (hF2.of_le one_le_two)
      hOpt.isLocallyWeaklyEfficient k
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.mp (Asymptotics.isLittleO_iff.mp hlo (half_pos hε))
  refine ⟨K, fun k hk ↦ ?_⟩
  have hpos : 0 < ‖x k - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne k))
  have hdiv : ‖x (k + 1) - xStar‖ / ‖x k - xStar‖ ≤ ε / 2 := (div_le_iff₀ hpos).mpr (hK k hk)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) hpos.le)]
  linarith

/-- Combined eventual unit-step admissibility and superlinear local convergence theorem along a
convergent modified BFGS sequence under positive definite Hessians at `xStar`, local Hölder
continuity of Hessians, and summable regularization parameters. -/
theorem unitStep_and_superlinear_convergence_isMBFGSSequence {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax ν M : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (hF2 : ContDiff ℝ 2 F)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hOpt : IsLocallyEfficient Set.univ F xStar)
    (hHess : ∀ j, (Optimization.hessianMatrix (fun y ↦ F y j) xStar).PosDef)
    (hν : ν ∈ Set.Ioc (0 : ℝ) 1) (hM : 0 < M)
    (hHolder : ∀ᶠ y in 𝓝 xStar, ∀ j,
      ‖Optimization.hessianMatrix (fun z ↦ F z j) y -
        Optimization.hessianMatrix (fun z ↦ F z j) xStar‖ ≤ M * ‖y - xStar‖ ^ ν)
    (hr_sum : ∀ j, Summable fun k ↦ mbfgsRegParam F (x k) (x (k + 1)) (μ k) (ϑ k) j) :
    (∀ᶠ k in atTop,
      IsMultiobjectiveWolfeStep F ρ σ (x k) (quasiNewtonDir F (B k) (x k)) 1 ∧ α k = 1) ∧
      Tendsto (fun k ↦ ‖x (k + 1) - xStar‖ / ‖x k - xStar‖) atTop (𝓝 0) ∧
      Asymptotics.IsLittleO atTop (fun k ↦ x (k + 1) - xStar) (fun k ↦ x k - xStar) :=
  ⟨(eventually_unitStep_isMultiobjectiveWolfeStep
      hseq hF2 hx_lim hOpt hHess hν hM hHolder hr_sum).and
      (eventually_step_eq_one_of_isMBFGSSequence
        hseq hF2 hx_lim hOpt hHess hν hM hHolder hr_sum),
    tendsto_superlinear_rate_isMBFGSSequence
      hseq hF2 hx_lim hOpt hHess hν hM hHolder hr_sum,
    isLittleO_superlinear_isMBFGSSequence
      hseq hF2 hx_lim hOpt hHess hν hM hHolder hr_sum⟩

end SuperlinearConvergence

/-! ### Regularization multiplier choices yielding superlinear convergence -/

section MultiplierChoices

/-- Eventual unit step size and superlinear local convergence under the steepest-descent Lagrange
multiplier choice `-(∑ i, μ k i • ∇F_i(x k)) = steepestDescentDirAt F (x k)`, without assuming
regularization summability externally. -/
theorem superlinear_convergence_of_steepestDescentMultiplier {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax ν M : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (hF2 : ContDiff ℝ 2 F)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hOpt : IsLocallyEfficient Set.univ F xStar)
    (hHess : ∀ j, (Optimization.hessianMatrix (fun y ↦ F y j) xStar).PosDef)
    (hν : ν ∈ Set.Ioc (0 : ℝ) 1) (hM : 0 < M)
    (hHolder : ∀ᶠ y in 𝓝 xStar, ∀ j,
      ‖Optimization.hessianMatrix (fun z ↦ F z j) y -
        Optimization.hessianMatrix (fun z ↦ F z j) xStar‖ ≤ M * ‖y - xStar‖ ^ ν)
    (hChoice1 : ∀ k,
      -(∑ i, μ k i • gradient (fun y ↦ F y i) (x k)) = steepestDescentDirAt F (x k)) :
    (∀ᶠ k in atTop,
      IsMultiobjectiveWolfeStep F ρ σ (x k) (quasiNewtonDir F (B k) (x k)) 1 ∧ α k = 1) ∧
      Tendsto (fun k ↦ ‖x (k + 1) - xStar‖ / ‖x k - xStar‖) atTop (𝓝 0) ∧
      Asymptotics.IsLittleO atTop (fun k ↦ x (k + 1) - xStar) (fun k ↦ x k - xStar) :=
  unitStep_and_superlinear_convergence_isMBFGSSequence hseq hF2 hx_lim hOpt hHess hν hM hHolder
    (summable_mbfgsRegParam_of_steepestDescentMultiplier hseq hF2 hx_lim hOpt hHess hChoice1)

/-- Eventual unit step size and superlinear local convergence under the quasi-Newton KKT
multiplier choice `IsQuasiNewtonKKTMultiplier F (B k) (x k) (μ k)` whenever both `{B k j}` and
`{(B k j)⁻¹}` are uniformly bounded for every objective `j`. -/
theorem superlinear_convergence_of_kktMultiplier {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax ν M : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (hF2 : ContDiff ℝ 2 F)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hOpt : IsLocallyEfficient Set.univ F xStar)
    (hHess : ∀ j, (Optimization.hessianMatrix (fun y ↦ F y j) xStar).PosDef)
    (hν : ν ∈ Set.Ioc (0 : ℝ) 1) (hM : 0 < M)
    (hHolder : ∀ᶠ y in 𝓝 xStar, ∀ j,
      ‖Optimization.hessianMatrix (fun z ↦ F z j) y -
        Optimization.hessianMatrix (fun z ↦ F z j) xStar‖ ≤ M * ‖y - xStar‖ ^ ν)
    (hChoice2 : ∀ k, IsQuasiNewtonKKTMultiplier F (B k) (x k) (μ k))
    (hB_bdd : ∀ j, Bornology.IsBounded (Set.range fun k ↦ B k j))
    (hBinv_bdd : ∀ j, Bornology.IsBounded (Set.range fun k ↦ (B k j)⁻¹)) :
    (∀ᶠ k in atTop,
      IsMultiobjectiveWolfeStep F ρ σ (x k) (quasiNewtonDir F (B k) (x k)) 1 ∧ α k = 1) ∧
      Tendsto (fun k ↦ ‖x (k + 1) - xStar‖ / ‖x k - xStar‖) atTop (𝓝 0) ∧
      Asymptotics.IsLittleO atTop (fun k ↦ x (k + 1) - xStar) (fun k ↦ x k - xStar) :=
  unitStep_and_superlinear_convergence_isMBFGSSequence hseq hF2 hx_lim hOpt hHess hν hM hHolder
    (summable_mbfgsRegParam_of_kktMultiplier hseq hF2 hx_lim hOpt hHess hChoice2 hB_bdd hBinv_bdd)

end MultiplierChoices

/-! ### Concrete two-variable, two-objective benchmark instantiations -/

section BenchmarkInstantiations

/-- End-to-end global convergence instantiation of the modified multiobjective BFGS theorem on the
genuinely nonconvex two-variable, two-objective benchmark `nonconvexBenchObj`. -/
theorem nonconvexBench_global_convergence :
    Filter.liminf (fun k ↦ ‖steepestDescentDirAt nonconvexBenchObj (benchIter k)‖)
        Filter.atTop = 0 ∧
      ∃ xStar ∈ levelSet nonconvexBenchObj (benchIter 0),
        MapClusterPt xStar Filter.atTop benchIter ∧ IsParetoCritical nonconvexBenchObj xStar := by
  obtain ⟨N, hN_open, hN_sub, L, hL_nn, hLip⟩ :=
    exists_open_lipschitz_grad_nonconvexBenchObj (benchIter 0)
  exact global_convergence_isMBFGSSequence isMBFGSSequence_nonconvexBench
    contDiff_one_nonconvexBenchObj (isBounded_levelSet_nonconvexBenchObj (benchIter 0))
    ⟨N, hN_open, hN_sub, L, hL_nn, fun j u hu v hv ↦ hLip u hu v hv j⟩

/-- End-to-end full-sequence convergence instantiation on the strictly convex two-variable,
two-objective benchmark `strictConvexBenchObj`. -/
theorem strictConvexBench_full_convergence :
    ∃ xStar, IsEfficient Set.univ strictConvexBenchObj xStar ∧
      Filter.Tendsto benchIter Filter.atTop (nhds xStar) := by
  obtain ⟨N, hN_open, hN_sub, L, hL_nn, hLip⟩ :=
    exists_open_lipschitz_grad_strictConvexBenchObj (benchIter 0)
  exact exists_isEfficient_and_tendsto_of_strictConvexOn isMBFGSSequence_strictConvexBench
    contDiff_one_strictConvexBenchObj (isBounded_levelSet_strictConvexBenchObj (benchIter 0))
    ⟨N, hN_open, hN_sub, L, hL_nn, fun j u hu v hv ↦ hLip u hu v hv j⟩
    strictConvexOn_strictConvexBenchObj

/-- Simultaneous non-vacuity instantiation of nonconvexity, the Dennis–Moré characterization,
eventual unit-step admissibility, and superlinear local convergence via both steepest-descent and
KKT regularization multiplier choices on `nonconvexBenchObj`. -/
theorem nonconvexBench_dennisMore_and_superlinear :
    (¬ ConvexOn ℝ Set.univ (fun y ↦ nonconvexBenchObj y 0) ∧
      ¬ ConvexOn ℝ Set.univ (fun y ↦ nonconvexBenchObj y 1)) ∧
    (∀ j, Tendsto (fun k ↦
      ‖WithLp.toLp 2 ((benchHessApprox k j -
        Optimization.hessianMatrix (fun y ↦ nonconvexBenchObj y j) 0) *ᵥ
        (quasiNewtonDir nonconvexBenchObj (benchHessApprox k) (benchIter k)).ofLp)‖ /
      ‖quasiNewtonDir nonconvexBenchObj (benchHessApprox k) (benchIter k)‖)
        atTop (𝓝 0)) ∧
    (∀ᶠ k in atTop,
      IsMultiobjectiveWolfeStep nonconvexBenchObj (1 / 4) (3 / 4) (benchIter k)
        (quasiNewtonDir nonconvexBenchObj (benchHessApprox k) (benchIter k)) 1 ∧
      benchStep k = 1) ∧
    Tendsto (fun k ↦ ‖benchIter (k + 1) - 0‖ / ‖benchIter k - 0‖) atTop (𝓝 0) ∧
    Asymptotics.IsLittleO atTop (fun k ↦ benchIter (k + 1) - 0) (fun k ↦ benchIter k - 0) := by
  obtain ⟨ν, hν, M, hM, hHolderBall⟩ := exists_hessian_holder_nonconvexBenchObj
  have hHolder : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), ∀ j,
      ‖Optimization.hessianMatrix (fun z ↦ nonconvexBenchObj z j) y -
        Optimization.hessianMatrix (fun z ↦ nonconvexBenchObj z j) 0‖ ≤ M * ‖y - 0‖ ^ ν :=
    Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, fun {y} hy ↦ hHolderBall y hy⟩
  have hDM := tendsto_dennisMore_isMBFGSSequence isMBFGSSequence_nonconvexBench
    contDiff_nonconvexBenchObj tendsto_benchIter_zero isLocallyEfficient_nonconvexBenchObj_zero
    posDef_hessianMatrix_nonconvexBenchObj_zero hν hM hHolder summable_mbfgsRegParam_nonconvexBench
  have hChoice1 := superlinear_convergence_of_steepestDescentMultiplier
    isMBFGSSequence_nonconvexBench contDiff_nonconvexBenchObj tendsto_benchIter_zero
    isLocallyEfficient_nonconvexBenchObj_zero posDef_hessianMatrix_nonconvexBenchObj_zero
    hν hM hHolder neg_sum_benchMu_gradient_nonconvexBenchObj_eq_steepestDescentDirAt
  have hChoice2 := superlinear_convergence_of_kktMultiplier
    isMBFGSSequence_nonconvexBench contDiff_nonconvexBenchObj tendsto_benchIter_zero
    isLocallyEfficient_nonconvexBenchObj_zero posDef_hessianMatrix_nonconvexBenchObj_zero
    hν hM hHolder isQuasiNewtonKKTMultiplier_nonconvexBenchObj_benchMu
    isBounded_range_benchHessApprox isBounded_range_inv_benchHessApprox
  exact ⟨⟨not_convexOn_nonconvexBenchObj_zero, not_convexOn_nonconvexBenchObj_one⟩,
    hDM, hChoice1.1, hChoice2.2.1, hChoice2.2.2⟩

end BenchmarkInstantiations

end Papers.arxiv_2307_08429
