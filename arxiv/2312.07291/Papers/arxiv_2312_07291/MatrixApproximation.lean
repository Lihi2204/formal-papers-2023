module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. D. Khoroshikh, V. G. Kurbatov, "An
   approximation of matrix exponential by a truncated Laguerre series", arXiv:2312.07291,
   https://arxiv.org/abs/2312.07291. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_07291.LaguerreBasis
public import Papers.arxiv_2312_07291.MatrixCalculus

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Matrix Exponential Accuracy Bounds, `α = 0` Recurrence, and Applications

Formalizes the main matrix accuracy estimates and applications of `arXiv:2312.07291`:
- Corollary 3: recursive computation of $S_{n,\tau,0,A}$ for
  $\alpha = 0$ via $(2A - \tau\mathbf{1})^{-1}$ and
  $(2A + \tau\mathbf{1})(2A - \tau\mathbf{1})^{-1}$.
- Proposition 3: exact $L_2(0,\infty)$ Frobenius error formula and
  maximum-eigenvalue upper bound for diagonal stable matrices $D$.
- Theorem 1: eigenvalue lower bound (`\eqref{e:est:below}`) and condition-number
  upper bound (`\eqref{e:est:above}`) for general and diagonalizable stable matrices $A$.
- Example 1: discrete $n$-section RLCG transmission-line matrix and proof of its
  stability for positive circuit parameters, plus a joint non-vacuity witness for Theorem 1 and a
  counterexample to the formal differentiation typo in `LO.tex` lines 322–323.

## Main declarations

- `Papers.arxiv_2312_07291.isUnit_two_smul_sub_smul_one`,
  `Papers.arxiv_2312_07291.matrixLaguerreCoeff_zero_alpha_zero`,
  `Papers.arxiv_2312_07291.matrixLaguerreCoeff_zero_alpha_succ`: Corollary 3 for $\alpha = 0$.
- `Papers.arxiv_2312_07291.matrixExpApproxError_diagonal`,
  `Papers.arxiv_2312_07291.matrixExpApproxError_diagonal_le`: Proposition 3 for diagonal matrices.
- `Papers.arxiv_2312_07291.matrixExpApproxError_ge_sqrt_scalarApproxErrorSq`,
  `Papers.arxiv_2312_07291.matrixExpApproxError_ge_sqrt_sup_scalarApproxErrorSq`,
  `Papers.arxiv_2312_07291.matrixExpApproxError_le_condNumber2_mul`,
  `Papers.arxiv_2312_07291.matrixExpApproxError_le_condNumber2_mul_sup`: Theorem 1 bounds.
- `Papers.arxiv_2312_07291.rlcgTransmissionMatrix`,
  `Papers.arxiv_2312_07291.isStableMatrix_rlcgTransmissionMatrix`: Example 1 transmission-line
  model and stability proof.
- `Papers.arxiv_2312_07291.theorem1_joint_nonvacuity`,
  `Papers.arxiv_2312_07291.deriv_scalarLaguerreCoeff_ne_mul_self`: non-vacuity and errata witness.

## Source correspondence

Corresponds to Section 4 (`\label{s:estimate}`, lines 401–512), Section 6
(`\label{c:reccur r_n:func cal}`, lines 607–617), and Section 8 (`\label{ex:1}`, lines 695–726) of
`LO.tex` (`arXiv:2312.07291`).

## Formalization Notes

- In `LO.tex` lines 322–323, $\partial^j s_{n,\tau,\alpha,\lambda}/\partial\lambda^j$ is printed as
  $t^j s_{n,\tau,\alpha,\lambda}$ instead of $q_{n,\tau,\alpha,j,\lambda}$; disproved in
  `deriv_scalarLaguerreCoeff_ne_mul_self`.
- In `LO.tex` lines 107, 408, 445, 450–452, 479, 644, 666, the eigenvalue sum index starts at
  $k = 0$ instead of $k = 1$; formalized over `Finset.univ : Finset ι`.
-/

public section

open MeasureTheory Set Filter Topology TopologicalSpace Complex
open scoped Matrix Interval Nat

namespace Papers.arxiv_2312_07291

/-! ### Section 6 Corollary 3: Matrix recurrence for `α = 0` -/

section AlphaZeroRecurrence

open scoped Matrix.Norms.Frobenius

private lemma two_mul_sub_tau_ne_zero {τ : ℝ} (hτ : 0 < τ) {z : ℂ} (hz : z ∈ leftHalfPlane) :
    2 * z - (τ : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have hzre : z.re < 0 := mem_leftHalfPlane_iff.mp hz
  simp at hre
  linarith

private noncomputable def twoSubTauInvHolFun {τ : ℝ} (hτ : 0 < τ) :
    TauCeti.holomorphicFunctions leftHalfPlane :=
  TauCeti.HolomorphicFunctions.of leftHalfPlane (fun z : ℂ ↦ (2 * z - (τ : ℂ))⁻¹)
    (fun _ hz ↦
      ((DifferentiableAt.const_mul differentiableAt_id (2 : ℂ)).sub_const (τ : ℂ) |>.inv
        (two_mul_sub_tau_ne_zero hτ hz)).differentiableWithinAt)

private lemma twoSubTauInvHolFun_apply {τ : ℝ} (hτ : 0 < τ) (z : leftHalfPlane) :
    (twoSubTauInvHolFun hτ).1 z = (2 * z.1 - (τ : ℂ))⁻¹ :=
  TauCeti.HolomorphicFunctions.of_apply _ _ z

private noncomputable def twoSubTauHolFun (τ : ℝ) :
    TauCeti.holomorphicFunctions leftHalfPlane :=
  TauCeti.HolomorphicFunctions.of leftHalfPlane (fun z : ℂ ↦ 2 * z - (τ : ℂ))
    (by fun_prop)

private lemma twoSubTauHolFun_apply (τ : ℝ) (z : leftHalfPlane) :
    (twoSubTauHolFun τ).1 z = 2 * z.1 - (τ : ℂ) :=
  TauCeti.HolomorphicFunctions.of_apply _ _ z

private noncomputable def twoAddTauHolFun (τ : ℝ) :
    TauCeti.holomorphicFunctions leftHalfPlane :=
  TauCeti.HolomorphicFunctions.of leftHalfPlane (fun z : ℂ ↦ 2 * z + (τ : ℂ))
    (by fun_prop)

private lemma twoAddTauHolFun_apply (τ : ℝ) (z : leftHalfPlane) :
    (twoAddTauHolFun τ).1 z = 2 * z.1 + (τ : ℂ) :=
  TauCeti.HolomorphicFunctions.of_apply _ _ z

private lemma holomorphicCalculusOn_twoSubTauHolFun {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsStableMatrix A) (τ : ℝ) :
    TauCeti.holomorphicCalculusOn A leftHalfPlane hA.subset_leftHalfPlane
      (twoSubTauHolFun τ) = 2 • A - (τ : ℂ) • (1 : Matrix ι ι ℂ) := by
  let idF : TauCeti.holomorphicFunctions leftHalfPlane :=
    TauCeti.HolomorphicFunctions.of leftHalfPlane id differentiableOn_id
  have heq : twoSubTauHolFun τ =
      (2 : ℂ) • idF - algebraMap ℂ (TauCeti.holomorphicFunctions leftHalfPlane) (τ : ℂ) := by
    ext z
    simp [twoSubTauHolFun, idF, smul_eq_mul]
  rw [heq, map_sub, map_smul, TauCeti.holomorphicCalculusOn_id, AlgHom.commutes,
    Algebra.algebraMap_eq_smul_one, two_smul, two_smul]

private lemma holomorphicCalculusOn_twoAddTauHolFun {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsStableMatrix A) (τ : ℝ) :
    TauCeti.holomorphicCalculusOn A leftHalfPlane hA.subset_leftHalfPlane
      (twoAddTauHolFun τ) = 2 • A + (τ : ℂ) • (1 : Matrix ι ι ℂ) := by
  let idF : TauCeti.holomorphicFunctions leftHalfPlane :=
    TauCeti.HolomorphicFunctions.of leftHalfPlane id differentiableOn_id
  have heq : twoAddTauHolFun τ =
      (2 : ℂ) • idF + algebraMap ℂ (TauCeti.holomorphicFunctions leftHalfPlane) (τ : ℂ) := by
    ext z
    simp [twoAddTauHolFun, idF, smul_eq_mul]
  rw [heq, map_add, map_smul, TauCeti.holomorphicCalculusOn_id, AlgHom.commutes,
    Algebra.algebraMap_eq_smul_one, two_smul, two_smul]

private lemma holomorphicCalculusOn_twoSubTauInvHolFun {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsStableMatrix A) {τ : ℝ} (hτ : 0 < τ) :
    TauCeti.holomorphicCalculusOn A leftHalfPlane hA.subset_leftHalfPlane
      (twoSubTauInvHolFun hτ) = (2 • A - (τ : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ := by
  let Φ := TauCeti.holomorphicCalculusOn A leftHalfPlane hA.subset_leftHalfPlane
  have hprod1 : twoSubTauHolFun τ * twoSubTauInvHolFun hτ = 1 := by
    ext z
    change (twoSubTauHolFun τ).1 z * (twoSubTauInvHolFun hτ).1 z = 1
    rw [twoSubTauHolFun_apply, twoSubTauInvHolFun_apply]
    exact mul_inv_cancel₀ (two_mul_sub_tau_ne_zero hτ z.2)
  have h1 : (2 • A - (τ : ℂ) • (1 : Matrix ι ι ℂ)) * Φ (twoSubTauInvHolFun hτ) = 1 := by
    rw [← holomorphicCalculusOn_twoSubTauHolFun hA τ, ← map_mul, hprod1, map_one]
  exact Matrix.inv_eq_right_inv h1 |>.symm

/-- For a stable matrix `A` and `0 < τ`, the matrix `2 • A - τ • 1` is invertible. -/
theorem isUnit_two_smul_sub_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsStableMatrix A) {τ : ℝ} (hτ : 0 < τ) :
    IsUnit (2 • A - (τ : ℂ) • (1 : Matrix ι ι ℂ)) := by
  let Φ := TauCeti.holomorphicCalculusOn A leftHalfPlane hA.subset_leftHalfPlane
  have hprod1 : twoSubTauHolFun τ * twoSubTauInvHolFun hτ = 1 := by
    ext z
    change (twoSubTauHolFun τ).1 z * (twoSubTauInvHolFun hτ).1 z = 1
    rw [twoSubTauHolFun_apply, twoSubTauInvHolFun_apply]
    exact mul_inv_cancel₀ (two_mul_sub_tau_ne_zero hτ z.2)
  have hprod2 : twoSubTauInvHolFun hτ * twoSubTauHolFun τ = 1 := by
    ext z
    change (twoSubTauInvHolFun hτ).1 z * (twoSubTauHolFun τ).1 z = 1
    rw [twoSubTauInvHolFun_apply, twoSubTauHolFun_apply]
    exact inv_mul_cancel₀ (two_mul_sub_tau_ne_zero hτ z.2)
  refine ⟨⟨2 • A - (τ : ℂ) • 1, Φ (twoSubTauInvHolFun hτ), ?_, ?_⟩, rfl⟩
  · rw [← holomorphicCalculusOn_twoSubTauHolFun hA τ, ← map_mul, hprod1, map_one]
  · rw [← holomorphicCalculusOn_twoSubTauHolFun hA τ, ← map_mul, hprod2, map_one]

/-- Corollary `\ref{c:reccur r_n:func cal}` (base case `n = 0`, `LO.tex` line 611):
`S_{0,τ,0,A} = -2 * √τ * (2A - τ 1)⁻¹`. -/
theorem matrixLaguerreCoeff_zero_alpha_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {τ : ℝ} (hτ : 0 < τ) {A : Matrix ι ι ℂ} (hA : IsStableMatrix A) :
    matrixLaguerreCoeff 0 τ 0 A =
      (-2 * ((Real.sqrt τ : ℝ) : ℂ)) • (2 • A - (τ : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ := by
  rw [matrixLaguerreCoeff_eq_holomorphicCalculus hτ (by norm_num : (-1 : ℝ) < 0) 0 hA]
  let c : ℂ := -2 * ((Real.sqrt τ : ℝ) : ℂ)
  have heq : scalarLaguerreHolFun hτ (by norm_num : (-1 : ℝ) < 0) 0 =
      algebraMap ℂ (TauCeti.holomorphicFunctions leftHalfPlane) c * twoSubTauInvHolFun hτ := by
    ext z
    have hz : z.1.re < 0 := mem_leftHalfPlane_iff.mp z.2
    change (scalarLaguerreHolFun hτ (by norm_num : (-1 : ℝ) < 0) 0).1 z =
      (algebraMap ℂ (TauCeti.holomorphicFunctions leftHalfPlane) c).1 z *
        (twoSubTauInvHolFun hτ).1 z
    rw [scalarLaguerreHolFun_apply, twoSubTauInvHolFun_apply,
      scalarLaguerreCoeff_zero_alpha_zero hτ hz]
    change _ = c * (2 * z.1 - (τ : ℂ))⁻¹
    dsimp only [c]
    ring
  rw [heq, map_mul, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    holomorphicCalculusOn_twoSubTauInvHolFun hA hτ]

/-- Corollary `\ref{c:reccur r_n:func cal}` (recurrence step, `LO.tex` line 612):
`S_{n+1,τ,0,A} = (2A + τ 1)(2A - τ 1)⁻¹ * S_{n,τ,0,A}`. -/
theorem matrixLaguerreCoeff_zero_alpha_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {τ : ℝ} (hτ : 0 < τ) (n : ℕ) {A : Matrix ι ι ℂ} (hA : IsStableMatrix A) :
    matrixLaguerreCoeff (n + 1) τ 0 A =
      ((2 • A + (τ : ℂ) • (1 : Matrix ι ι ℂ)) *
        (2 • A - (τ : ℂ) • (1 : Matrix ι ι ℂ))⁻¹) * matrixLaguerreCoeff n τ 0 A := by
  have hα : (-1 : ℝ) < 0 := by norm_num
  rw [matrixLaguerreCoeff_eq_holomorphicCalculus hτ hα (n + 1) hA,
    matrixLaguerreCoeff_eq_holomorphicCalculus hτ hα n hA]
  have heq : scalarLaguerreHolFun hτ hα (n + 1) =
      (twoAddTauHolFun τ * twoSubTauInvHolFun hτ) * scalarLaguerreHolFun hτ hα n := by
    ext z
    have hz : z.1.re < 0 := mem_leftHalfPlane_iff.mp z.2
    change (scalarLaguerreHolFun hτ hα (n + 1)).1 z =
      ((twoAddTauHolFun τ).1 z * (twoSubTauInvHolFun hτ).1 z) *
        (scalarLaguerreHolFun hτ hα n).1 z
    rw [scalarLaguerreHolFun_apply, scalarLaguerreHolFun_apply, twoAddTauHolFun_apply,
      twoSubTauInvHolFun_apply, scalarLaguerreCoeff_zero_alpha_succ hτ n hz]
    ring
  rw [heq, map_mul, map_mul, holomorphicCalculusOn_twoAddTauHolFun hA τ,
    holomorphicCalculusOn_twoSubTauInvHolFun hA hτ]

end AlphaZeroRecurrence

/-! ### Section 4 Proposition 3 and Theorem 1 -/

section AccuracyEstimates

open scoped Matrix.Norms.Frobenius

private lemma integrableOn_finset_sum_real {κ : Type*} (s : Finset κ) (f : κ → ℝ → ℝ)
    (hf : ∀ k ∈ s, IntegrableOn (f k) (Set.Ioi (0 : ℝ))) :
    IntegrableOn (fun t : ℝ ↦ ∑ k ∈ s, f k t) (Set.Ioi (0 : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    simp_rw [Finset.sum_insert hks]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_Ioi_finset_sum_real {κ : Type*} (s : Finset κ) (f : κ → ℝ → ℝ)
    (hf : ∀ k ∈ s, IntegrableOn (f k) (Set.Ioi (0 : ℝ))) :
    ∫ t : ℝ in Set.Ioi (0 : ℝ), ∑ k ∈ s, f k t =
      ∑ k ∈ s, ∫ t : ℝ in Set.Ioi (0 : ℝ), f k t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    simp_rw [Finset.sum_insert hks]
    rw [MeasureTheory.integral_add (hf k (Finset.mem_insert_self k s))
      (integrableOn_finset_sum_real s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma matrixExpKernel_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) (t : ℝ) :
    matrixExpKernel (Matrix.diagonal d) t =
      Matrix.diagonal (fun k : ι ↦ expKernel (d k) t) := by
  rw [matrixExpKernel_def, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  ext k
  simp [expKernel_def, mul_comm, Complex.exp_eq_exp_ℂ]

private lemma isStableMatrix_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℂ} (hd : ∀ k : ι, (d k).re < 0) :
    IsStableMatrix (Matrix.diagonal d) := by
  rw [isStableMatrix_iff]
  intro lam hlam
  rw [spectrum.mem_iff] at hlam
  by_contra hnot
  apply hlam
  have hdiag : algebraMap ℂ (Matrix ι ι ℂ) lam - Matrix.diagonal d =
      Matrix.diagonal (fun k ↦ lam - d k) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Algebra.algebraMap_eq_smul_one]
    · simp [Algebra.algebraMap_eq_smul_one, hij]
  rw [hdiag, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
  refine Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun k _ hk ↦ ?_)
  have hdk : lam = d k := sub_eq_zero.mp hk
  exact hnot (hdk ▸ hd k)

private lemma matrixLaguerreCoeff_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α) (n : ℕ) {d : ι → ℂ} (hd : ∀ k : ι, (d k).re < 0) :
    matrixLaguerreCoeff n τ α (Matrix.diagonal d) =
      Matrix.diagonal (fun k : ι ↦ scalarLaguerreCoeff n τ α (d k)) := by
  have hstab : IsStableMatrix (Matrix.diagonal d) := isStableMatrix_diagonal hd
  ext i j
  let entry : Matrix ι ι ℂ →L[ℂ] ℂ :=
    { toLinearMap :=
        { toFun := fun M ↦ M i j
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      cont := by fun_prop }
  have hcomm := continuousLinearMap_matrixLaguerreCoeff hτ hα n hstab entry
  by_cases hij : i = j
  · subst hij
    change entry (matrixLaguerreCoeff n τ α (Matrix.diagonal d)) = _
    rw [hcomm, Matrix.diagonal_apply_eq, scalarLaguerreCoeff_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    change ((genLaguerreFun n τ α t : ℂ) • matrixExpKernel (Matrix.diagonal d) t) i i = _
    rw [matrixExpKernel_diagonal, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
      mul_comm]
  · change entry (matrixLaguerreCoeff n τ α (Matrix.diagonal d)) = _
    rw [hcomm, Matrix.diagonal_apply_ne _ hij]
    have hzero : (fun t : ℝ ↦ entry ((genLaguerreFun n τ α t : ℂ) •
        matrixExpKernel (Matrix.diagonal d) t)) = fun _ ↦ 0 := by
      ext t
      change ((genLaguerreFun n τ α t : ℂ) • matrixExpKernel (Matrix.diagonal d) t) i j = 0
      rw [matrixExpKernel_diagonal, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij, smul_zero]
    rw [hzero, integral_zero]

private lemma integrableOn_scalarApproxDiff_sq {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α) (N : ℕ)
    {lam : ℂ} (hlam : lam.re < 0) :
    IntegrableOn (fun t : ℝ ↦ ‖expKernel lam t - scalarExpApprox N τ α lam t‖ ^ 2)
      (Set.Ioi (0 : ℝ)) := by
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  have hr : 0 < -2 * lam.re := by linarith
  have hexp_mem : MemLp (expKernel lam) 2 μ := by
    have hfun : expKernel lam = fun t : ℝ ↦ Complex.exp (lam * (t : ℂ)) :=
      funext (expKernel_def lam)
    have hmeas : AEStronglyMeasurable (expKernel lam) μ := by
      rw [hfun]
      fun_prop
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi zero_lt_one hr).congr_fun
      (fun t _ ↦ ?_) measurableSet_Ioi
    rw [expKernel_def, Complex.norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
      ← Real.exp_nat_mul]
    simp only [sub_self, Real.rpow_zero, one_mul]
    congr 1; push_cast; ring
  have hsum_mem : MemLp (scalarExpApprox N τ α lam) 2 μ := by
    have hfun : scalarExpApprox N τ α lam = fun t : ℝ ↦
        ∑ n ∈ Finset.range (N + 1),
          scalarLaguerreCoeff n τ α lam * ((genLaguerreFun n τ α t : ℝ) : ℂ) :=
      funext (scalarExpApprox_def N τ α lam)
    rw [hfun]
    classical
    induction Finset.range (N + 1) using Finset.induction_on with
    | empty => simp
    | @insert n s hns ih =>
      simp_rw [Finset.sum_insert hns]
      have hn : MemLp (fun t : ℝ ↦
          scalarLaguerreCoeff n τ α lam * ((genLaguerreFun n τ α t : ℝ) : ℂ)) 2 μ := by
        have hn_meas : AEStronglyMeasurable (fun t : ℝ ↦
            scalarLaguerreCoeff n τ α lam * ((genLaguerreFun n τ α t : ℝ) : ℂ)) μ :=
          (Complex.continuous_ofReal.comp_aestronglyMeasurable
            (memLp_genLaguerreFun hτ hα n).aestronglyMeasurable).const_mul _
        rw [memLp_two_iff_integrable_sq_norm hn_meas]
        have hint_n : IntegrableOn (fun t : ℝ ↦
            ‖scalarLaguerreCoeff n τ α lam‖ ^ 2 * ‖genLaguerreFun n τ α t‖ ^ 2)
            (Set.Ioi (0 : ℝ)) :=
          ((memLp_two_iff_integrable_sq_norm
            (memLp_genLaguerreFun hτ hα n).aestronglyMeasurable).mp
            (memLp_genLaguerreFun hτ hα n)).const_mul _
        refine hint_n.congr (ae_of_all _ fun t ↦ ?_)
        simp [mul_pow]
      exact hn.add ih
  exact (memLp_two_iff_integrable_sq_norm (hexp_mem.sub hsum_mem).aestronglyMeasurable).mp
    (hexp_mem.sub hsum_mem)

private lemma frobeniusNorm_diagonal_diff_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α) (N : ℕ) {d : ι → ℂ} (hd : ∀ k : ι, (d k).re < 0)
    (t : ℝ) :
    frobeniusNorm (matrixExpKernel (Matrix.diagonal d) t -
      matrixExpApprox N τ α (Matrix.diagonal d) t) ^ 2 =
    ∑ k : ι, ‖expKernel (d k) t - scalarExpApprox N τ α (d k) t‖ ^ 2 := by
  rw [frobeniusNorm_sq]
  have hdiag_diff : matrixExpKernel (Matrix.diagonal d) t -
      matrixExpApprox N τ α (Matrix.diagonal d) t =
      Matrix.diagonal (fun k : ι ↦ expKernel (d k) t - scalarExpApprox N τ α (d k) t) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [matrixExpApprox_def, matrixExpKernel_diagonal,
        matrixLaguerreCoeff_diagonal hτ hα _ hd, scalarExpApprox_def, Matrix.sum_apply,
        mul_comm]
    · simp [matrixExpApprox_def, matrixExpKernel_diagonal,
        matrixLaguerreCoeff_diagonal hτ hα _ hd, Matrix.diagonal_apply_ne _ hij,
        Matrix.sum_apply]
  rw [hdiag_diff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Matrix.diagonal_apply_ne _ hji.symm]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

private lemma aestronglyMeasurable_finset_sum_real {κ : Type*} (s : Finset κ) (f : κ → ℝ → ℝ)
    (hf : ∀ k ∈ s, AEStronglyMeasurable (f k) (volume.restrict (Set.Ioi (0 : ℝ)))) :
    AEStronglyMeasurable (fun t : ℝ ↦ ∑ k ∈ s, f k t) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aestronglyMeasurable_const]
  | @insert k s hks ih =>
    simp_rw [Finset.sum_insert hks]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma aestronglyMeasurable_finset_sum_complex {κ : Type*} (s : Finset κ) (f : κ → ℝ → ℂ)
    (hf : ∀ k ∈ s, AEStronglyMeasurable (f k) (volume.restrict (Set.Ioi (0 : ℝ)))) :
    AEStronglyMeasurable (fun t : ℝ ↦ ∑ k ∈ s, f k t) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aestronglyMeasurable_const]
  | @insert k s hks ih =>
    simp_rw [Finset.sum_insert hks]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma aestronglyMeasurable_frobeniusNorm_diff_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α) (N : ℕ) (A : Matrix ι ι ℂ) :
    AEStronglyMeasurable
      (fun t : ℝ ↦ frobeniusNorm (matrixExpKernel A t - matrixExpApprox N τ α A t) ^ 2)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  simp_rw [frobeniusNorm_sq]
  refine aestronglyMeasurable_finset_sum_real Finset.univ _ fun i _ ↦
    aestronglyMeasurable_finset_sum_real Finset.univ _ fun j _ ↦ ?_
  have hentry : AEStronglyMeasurable
      (fun t : ℝ ↦ (matrixExpKernel A t - matrixExpApprox N τ α A t) i j)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    simp only [Matrix.sub_apply, matrixExpApprox_def, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    refine ((continuous_apply_apply i j).comp
      (matrixExpKernel_continuous A)).aestronglyMeasurable.sub ?_
    refine aestronglyMeasurable_finset_sum_complex (Finset.range (N + 1)) _ fun n _ ↦ ?_
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (memLp_genLaguerreFun hτ hα n).aestronglyMeasurable).mul_const _
  exact (continuous_pow 2).comp_aestronglyMeasurable hentry.norm

/-- Proposition `\ref{p:G_D-G_D,N}` (`LO.tex` lines 401–412): for a diagonal matrix `D` with
diagonal entries `d k` satisfying `Re(d k) < 0`,
`‖H_D - H_{N,τ,α,D}‖_{L₂} = √(∑ k, ζ(N, τ, α, d k))`. -/
theorem matrixExpApproxError_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α) (N : ℕ) {d : ι → ℂ} (hd : ∀ k : ι, (d k).re < 0) :
    matrixExpApproxError N τ α (Matrix.diagonal d) =
      Real.sqrt (∑ k : ι, scalarApproxErrorSq N τ α (d k)) := by
  rw [matrixExpApproxError_def, matrixExpApproxErrorSq_def]
  congr 1
  simp_rw [frobeniusNorm_diagonal_diff_sq hτ hα N hd, scalarApproxErrorSq_def]
  rw [integral_Ioi_finset_sum_real _ _
    (fun k _ ↦ integrableOn_scalarApproxDiff_sq hτ hα N (hd k))]

/-- Upper bound in Proposition `\ref{p:G_D-G_D,N}` (`LO.tex` line 409):
`‖H_D - H_{N,τ,α,D}‖_{L₂} ≤ √(card ι * max_k ζ(N, τ, α, d k))`. -/
theorem matrixExpApproxError_diagonal_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α) (N : ℕ) {d : ι → ℂ} (hd : ∀ k : ι, (d k).re < 0) :
    matrixExpApproxError N τ α (Matrix.diagonal d) ≤
      Real.sqrt ((Fintype.card ι : ℝ) *
        Finset.univ.sup' Finset.univ_nonempty (fun k : ι ↦ scalarApproxErrorSq N τ α (d k))) := by
  rw [matrixExpApproxError_diagonal hτ hα N hd]
  refine Real.sqrt_le_sqrt ?_
  have hle : ∑ k : ι, scalarApproxErrorSq N τ α (d k) ≤
      ∑ _k : ι, Finset.univ.sup' Finset.univ_nonempty
        (fun k : ι ↦ scalarApproxErrorSq N τ α (d k)) :=
    Finset.sum_le_sum fun k _ ↦ Finset.le_sup' (fun j : ι ↦ scalarApproxErrorSq N τ α (d j))
      (Finset.mem_univ k)
  simpa [Finset.sum_const, nsmul_eq_mul] using hle

/-- Theorem `\ref{t:1}` lower bound (`\eqref{e:est:below}`, `LO.tex` line 473): for any eigenvalue
`λ` of a stable matrix `A` with nonzero eigenvector `v`,
`√(ζ(N, τ, α, λ)) ≤ ‖H_A - H_{N,τ,α,A}‖_{L₂}`. -/
theorem matrixExpApproxError_ge_sqrt_scalarApproxErrorSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α) (N : ℕ) {A : Matrix ι ι ℂ} (hA : IsStableMatrix A)
    {lam : ℂ} {v : ι → ℂ} (hv0 : v ≠ 0) (hv : A *ᵥ v = lam • v) :
    Real.sqrt (scalarApproxErrorSq N τ α lam) ≤ matrixExpApproxError N τ α A := by
  rw [matrixExpApproxError_def, matrixExpApproxErrorSq_def, scalarApproxErrorSq_def]
  refine Real.sqrt_le_sqrt ?_
  have hnorm_pos : 0 < euclideanNorm v := by
    have hsq := euclideanNorm_sq_pos_of_ne_zero hv0
    nlinarith [euclideanNorm_nonneg v]
  let c : ℂ := ((euclideanNorm v : ℝ) : ℂ)⁻¹
  let w : ι → ℂ := c • v
  have hw_norm : euclideanNorm w = 1 := by
    rw [euclideanNorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
      inv_mul_cancel₀ hnorm_pos.ne']
  have hw_eig : A *ᵥ w = lam • w := by
    simp only [w]
    rw [Matrix.mulVec_smul, hv, smul_smul, smul_smul, mul_comm]
  have hpt : ∀ t : ℝ,
      ‖expKernel lam t - scalarExpApprox N τ α lam t‖ ^ 2 ≤
        frobeniusNorm (matrixExpKernel A t - matrixExpApprox N τ α A t) ^ 2 := by
    intro t
    have hvec : (matrixExpKernel A t - matrixExpApprox N τ α A t) *ᵥ w =
        (expKernel lam t - scalarExpApprox N τ α lam t) • w := by
      rw [Matrix.sub_mulVec, matrixExpKernel_mulVec_of_eigenvector hw_eig t,
        matrixExpApprox_mulVec_of_eigenvector hτ hα N hA hw_eig t, ← sub_smul]
    have h1 : euclideanNorm ((matrixExpKernel A t - matrixExpApprox N τ α A t) *ᵥ w) =
        ‖expKernel lam t - scalarExpApprox N τ α lam t‖ := by
      rw [hvec, euclideanNorm_smul, hw_norm, mul_one]
    have h2 := euclideanNorm_mulVec_le_frobeniusNorm
      (matrixExpKernel A t - matrixExpApprox N τ α A t) w
    rw [h1, hw_norm, mul_one] at h2
    exact sq_le_sq.mpr (by
      rwa [abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (frobeniusNorm_nonneg _)])
  have hlam_re : lam.re < 0 := by
    apply (isStableMatrix_iff.mp hA) lam
    rw [spectrum.mem_iff]
    intro hu
    have hinj := Matrix.mulVec_injective_of_isUnit hu
    have hzero : (algebraMap ℂ (Matrix ι ι ℂ) lam - A) *ᵥ v = 0 := by
      rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
        hv, sub_self]
    exact hv0 (hinj (hzero.trans (Matrix.mulVec_zero _).symm))
  have hint_rhs : IntegrableOn
      (fun t : ℝ ↦ frobeniusNorm (matrixExpKernel A t - matrixExpApprox N τ α A t) ^ 2)
      (Set.Ioi (0 : ℝ)) := by
    obtain ⟨C, δ, _, hδ, hdecay⟩ := exists_norm_matrixExpKernel_le hA
    have hdom : IntegrableOn (fun t : ℝ ↦
        2 * (C * Real.exp (-δ * t)) ^ 2 +
          2 * (∑ n ∈ Finset.range (N + 1),
            |genLaguerreFun n τ α t| * frobeniusNorm (matrixLaguerreCoeff n τ α A)) ^ 2)
        (Set.Ioi (0 : ℝ)) := by
      refine Integrable.add ?_ ?_
      · have h1 := (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi zero_lt_one
          (by linarith : 0 < 2 * δ)).const_mul (2 * C ^ 2)
        refine h1.congr (EventuallyEq.rfl.trans (ae_of_all _ fun t ↦ ?_))
        simp only [sub_self, Real.rpow_zero, one_mul, mul_pow, ← Real.exp_nat_mul]
        rw [← mul_assoc]
        congr 2; push_cast; ring
      · have hsum_lp : MemLp (fun t : ℝ ↦ ∑ n ∈ Finset.range (N + 1),
            |genLaguerreFun n τ α t| * frobeniusNorm (matrixLaguerreCoeff n τ α A))
            2 (volume.restrict (Set.Ioi (0 : ℝ))) := by
          classical
          induction Finset.range (N + 1) using Finset.induction_on with
          | empty => simp
          | @insert n s hns ih =>
            simp_rw [Finset.sum_insert hns]
            exact ((memLp_genLaguerreFun hτ hα n).norm.mul_const _).add ih
        exact ((memLp_two_iff_integrable_sq hsum_lp.aestronglyMeasurable).mp hsum_lp).const_mul 2
    refine hdom.mono' (aestronglyMeasurable_frobeniusNorm_diff_sq hτ hα N A) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : frobeniusNorm (matrixExpKernel A t - matrixExpApprox N τ α A t) ≤
        C * Real.exp (-δ * t) + ∑ n ∈ Finset.range (N + 1),
          |genLaguerreFun n τ α t| * frobeniusNorm (matrixLaguerreCoeff n τ α A) := by
      simp_rw [frobeniusNorm_eq_norm]
      calc
        ‖matrixExpKernel A t - matrixExpApprox N τ α A t‖
          ≤ ‖matrixExpKernel A t‖ + ‖matrixExpApprox N τ α A t‖ := norm_sub_le _ _
        _ ≤ C * Real.exp (-δ * t) + ∑ n ∈ Finset.range (N + 1),
              |genLaguerreFun n τ α t| * ‖matrixLaguerreCoeff n τ α A‖ := by
              refine add_le_add ?_ ?_
              · rw [← frobeniusNorm_eq_norm]
                exact hdecay t (le_of_lt ht)
              · rw [matrixExpApprox_def]
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
                rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hsq1 : frobeniusNorm (matrixExpKernel A t - matrixExpApprox N τ α A t) ^ 2 ≤
        (C * Real.exp (-δ * t) + ∑ n ∈ Finset.range (N + 1),
          |genLaguerreFun n τ α t| * frobeniusNorm (matrixLaguerreCoeff n τ α A)) ^ 2 := by
      gcongr
      exact frobeniusNorm_nonneg _
    have hsq2 : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
      nlinarith [sq_nonneg (a - b)]
    exact hsq1.trans (hsq2 _ _)
  exact setIntegral_mono_on (integrableOn_scalarApproxDiff_sq hτ hα N hlam_re) hint_rhs
    measurableSet_Ioi fun t _ ↦ hpt t

/-- Supremum form of Theorem `\ref{t:1}` lower bound (`\eqref{e:est:below}`, `LO.tex` line 473):
`√(max_k ζ(N, τ, α, λ_k)) ≤ ‖H_A - H_{N,τ,α,A}‖_{L₂}`. -/
theorem matrixExpApproxError_ge_sqrt_sup_scalarApproxErrorSq {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [Nonempty κ] {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α) (N : ℕ)
    {A : Matrix ι ι ℂ} (hA : IsStableMatrix A) {lam : κ → ℂ} {v : κ → ι → ℂ}
    (hv0 : ∀ k : κ, v k ≠ 0) (hv : ∀ k : κ, A *ᵥ v k = lam k • v k) :
    Real.sqrt (Finset.univ.sup' Finset.univ_nonempty
        (fun k : κ ↦ scalarApproxErrorSq N τ α (lam k))) ≤
      matrixExpApproxError N τ α A := by
  rw [matrixExpApproxError_def]
  refine Real.sqrt_le_iff.mpr ⟨Real.sqrt_nonneg _, ?_⟩
  rw [Finset.sup'_le_iff]
  intro k _
  have h := matrixExpApproxError_ge_sqrt_scalarApproxErrorSq hτ hα N hA (hv0 k) (hv k)
  rw [matrixExpApproxError_def] at h
  exact (Real.sqrt_le_iff.mp h).2

private lemma matrixExpKernel_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℂ} (hT : IsUnit T) (D : Matrix ι ι ℂ) (t : ℝ) :
    matrixExpKernel (T * D * T⁻¹) t = T * matrixExpKernel D t * T⁻¹ := by
  rw [matrixExpKernel_def, matrixExpKernel_def]
  have hsmul : (t : ℂ) • (T * D * T⁻¹) = T * ((t : ℂ) • D) * T⁻¹ := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hsmul]
  exact Matrix.exp_conj T ((t : ℂ) • D) hT

private lemma matrixLaguerreCoeff_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α) (n : ℕ) {T D : Matrix ι ι ℂ} (hT : IsUnit T)
    (hD : IsStableMatrix D) :
    matrixLaguerreCoeff n τ α (T * D * T⁻¹) = T * matrixLaguerreCoeff n τ α D * T⁻¹ := by
  ext i j
  let L : Matrix ι ι ℂ →L[ℂ] ℂ :=
    { toLinearMap :=
        { toFun := fun M ↦ (T * M * T⁻¹) i j
          map_add' := fun M N ↦ by simp [Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun c M ↦ by simp }
      cont := by
        simp only [Matrix.mul_apply]
        fun_prop }
  have hcomm := continuousLinearMap_matrixLaguerreCoeff hτ hα n hD L
  have hTD : IsStableMatrix (T * D * T⁻¹) := by
    rw [isStableMatrix_iff] at hD ⊢
    intro lam hlam
    apply hD lam
    rw [spectrum.mem_iff] at hlam ⊢
    intro hu
    apply hlam
    obtain ⟨u, rfl⟩ := hT
    have hconj : algebraMap ℂ (Matrix ι ι ℂ) lam - (u : Matrix ι ι ℂ) * D * (u : Matrix ι ι ℂ)⁻¹ =
        (u : Matrix ι ι ℂ) * ((algebraMap ℂ (Matrix ι ι ℂ) lam - D) * (u : Matrix ι ι ℂ)⁻¹) := by
      simp [mul_sub, sub_mul, Algebra.algebraMap_eq_smul_one, mul_assoc]
    rw [hconj, ← Matrix.coe_units_inv]
    exact u.isUnit.mul (hu.mul u⁻¹.isUnit)
  let entry : Matrix ι ι ℂ →L[ℂ] ℂ :=
    { toLinearMap :=
        { toFun := fun M ↦ M i j
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      cont := by fun_prop }
  have hcomm2 := continuousLinearMap_matrixLaguerreCoeff hτ hα n hTD entry
  change entry (matrixLaguerreCoeff n τ α (T * D * T⁻¹)) = L (matrixLaguerreCoeff n τ α D)
  rw [hcomm2, hcomm]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  change ((genLaguerreFun n τ α t : ℂ) • matrixExpKernel (T * D * T⁻¹) t) i j =
    (T * ((genLaguerreFun n τ α t : ℂ) • matrixExpKernel D t) * T⁻¹) i j
  rw [matrixExpKernel_conj hT D t, mul_smul_comm, smul_mul_assoc]

/-- Theorem `\ref{t:1}` upper bound (`\eqref{e:est:above}`, `LO.tex` line 479): for a stable
diagonalizable matrix `A = T * diagonal d * T⁻¹` with invertible `T`,
`‖H_A - H_{N,τ,α,A}‖_{L₂} ≤ κ(T) * √(∑ k, ζ(N, τ, α, d k))`. -/
theorem matrixExpApproxError_le_condNumber2_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α) (N : ℕ) {A T : Matrix ι ι ℂ} (hT : IsUnit T)
    {d : ι → ℂ} (hd : ∀ k : ι, (d k).re < 0) (hdiag : A = T * Matrix.diagonal d * T⁻¹) :
    matrixExpApproxError N τ α A ≤
      condNumber2 T * Real.sqrt (∑ k : ι, scalarApproxErrorSq N τ α (d k)) := by
  have hD_stab : IsStableMatrix (Matrix.diagonal d) := isStableMatrix_diagonal hd
  rw [← matrixExpApproxError_diagonal hτ hα N hd, matrixExpApproxError_def,
    matrixExpApproxError_def, matrixExpApproxErrorSq_def, matrixExpApproxErrorSq_def,
    ← Real.sqrt_sq (condNumber2_nonneg T),
    ← Real.sqrt_mul (sq_nonneg (condNumber2 T))]
  refine Real.sqrt_le_sqrt ?_
  have hpt : ∀ t : ℝ,
      frobeniusNorm (matrixExpKernel A t - matrixExpApprox N τ α A t) ^ 2 ≤
        condNumber2 T ^ 2 *
          frobeniusNorm (matrixExpKernel (Matrix.diagonal d) t -
            matrixExpApprox N τ α (Matrix.diagonal d) t) ^ 2 := by
    intro t
    have hconj_diff : matrixExpKernel A t - matrixExpApprox N τ α A t =
        T * (matrixExpKernel (Matrix.diagonal d) t -
          matrixExpApprox N τ α (Matrix.diagonal d) t) * T⁻¹ := by
      rw [hdiag, matrixExpKernel_conj hT (Matrix.diagonal d) t, matrixExpApprox_def,
        matrixExpApprox_def, mul_sub, sub_mul]
      congr 1
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [matrixLaguerreCoeff_conj hτ hα n hT hD_stab, mul_smul_comm, smul_mul_assoc]
    rw [hconj_diff, ← mul_pow]
    have hcb := frobeniusNorm_conj_le_condNumber2 T
      (matrixExpKernel (Matrix.diagonal d) t - matrixExpApprox N τ α (Matrix.diagonal d) t)
    exact sq_le_sq.mpr (by
      rwa [abs_of_nonneg (frobeniusNorm_nonneg _),
        abs_of_nonneg (mul_nonneg (condNumber2_nonneg T) (frobeniusNorm_nonneg _))])
  have hint_diag : IntegrableOn
      (fun t : ℝ ↦ condNumber2 T ^ 2 *
        frobeniusNorm (matrixExpKernel (Matrix.diagonal d) t -
          matrixExpApprox N τ α (Matrix.diagonal d) t) ^ 2) (Set.Ioi (0 : ℝ)) := by
    have hsum_int : IntegrableOn
        (fun t : ℝ ↦ ∑ k : ι, ‖expKernel (d k) t - scalarExpApprox N τ α (d k) t‖ ^ 2)
        (Set.Ioi (0 : ℝ)) :=
      integrableOn_finset_sum_real _ _ fun k _ ↦ integrableOn_scalarApproxDiff_sq hτ hα N (hd k)
    refine (hsum_int.const_mul (condNumber2 T ^ 2)).congr
      (EventuallyEq.rfl.trans (ae_of_all _ fun t ↦ ?_))
    dsimp only
    rw [frobeniusNorm_diagonal_diff_sq hτ hα N hd t]
  have hint_lhs : IntegrableOn
      (fun t : ℝ ↦ frobeniusNorm (matrixExpKernel A t - matrixExpApprox N τ α A t) ^ 2)
      (Set.Ioi (0 : ℝ)) := by
    refine hint_diag.mono' (aestronglyMeasurable_frobeniusNorm_diff_sq hτ hα N A) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt t
  calc
    ∫ t : ℝ in Set.Ioi (0 : ℝ),
        frobeniusNorm (matrixExpKernel A t - matrixExpApprox N τ α A t) ^ 2
      ≤ ∫ t : ℝ in Set.Ioi (0 : ℝ),
          condNumber2 T ^ 2 *
            frobeniusNorm (matrixExpKernel (Matrix.diagonal d) t -
              matrixExpApprox N τ α (Matrix.diagonal d) t) ^ 2 :=
          setIntegral_mono_on hint_lhs hint_diag measurableSet_Ioi fun t _ ↦ hpt t
    _ = condNumber2 T ^ 2 * ∫ t : ℝ in Set.Ioi (0 : ℝ),
          frobeniusNorm (matrixExpKernel (Matrix.diagonal d) t -
            matrixExpApprox N τ α (Matrix.diagonal d) t) ^ 2 :=
          integral_const_mul _ _

/-- Maximum-eigenvalue form of Theorem `\ref{t:1}` upper bound (`\eqref{e:est:above}`, `LO.tex`
line 480):
`‖H_A - H_{N,τ,α,A}‖_{L₂} ≤ κ(T) * √(card ι * max_k ζ(N, τ, α, d k))`. -/
theorem matrixExpApproxError_le_condNumber2_mul_sup {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α) (N : ℕ) {A T : Matrix ι ι ℂ}
    (hT : IsUnit T) {d : ι → ℂ} (hd : ∀ k : ι, (d k).re < 0)
    (hdiag : A = T * Matrix.diagonal d * T⁻¹) :
    matrixExpApproxError N τ α A ≤
      condNumber2 T * Real.sqrt ((Fintype.card ι : ℝ) *
        Finset.univ.sup' Finset.univ_nonempty (fun k : ι ↦ scalarApproxErrorSq N τ α (d k))) := by
  refine (matrixExpApproxError_le_condNumber2_mul hτ hα N hT hd hdiag).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (condNumber2_nonneg T)
  refine Real.sqrt_le_sqrt ?_
  have hle : ∑ k : ι, scalarApproxErrorSq N τ α (d k) ≤
      ∑ _k : ι, Finset.univ.sup' Finset.univ_nonempty
        (fun k : ι ↦ scalarApproxErrorSq N τ α (d k)) :=
    Finset.sum_le_sum fun k _ ↦ Finset.le_sup' (fun j : ι ↦ scalarApproxErrorSq N τ α (d j))
      (Finset.mem_univ k)
  simpa [Finset.sum_const, nsmul_eq_mul] using hle

end AccuracyEstimates

/-! ### Section 8 Example 1, non-vacuity witness, and errata counterexample -/

/-- Discrete `n`-section RLCG transmission-line matrix `A` (`2n × 2n` over `Fin n ⊕ Fin n`) from
Example `\ref{ex:1}` (`LO.tex` lines 695–696), with per-section parameters
`C = C₀ / n`, `L = L₀ / n`, `R = R₀ / n`, `G = G₀ / n`. -/
noncomputable def rlcgTransmissionMatrix (n : ℕ) (C₀ L₀ R₀ G₀ : ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  let C : ℂ := ((C₀ / (n : ℝ) : ℝ) : ℂ)
  let L : ℂ := ((L₀ / (n : ℝ) : ℝ) : ℂ)
  let R : ℂ := ((R₀ / (n : ℝ) : ℝ) : ℂ)
  let G : ℂ := ((G₀ / (n : ℝ) : ℝ) : ℂ)
  Matrix.of fun p q ↦ match p, q with
    | Sum.inl i, Sum.inl j => if i = j then -(G / C) else 0
    | Sum.inl i, Sum.inr j =>
        (if i = j then -1 / C else 0) + (if (i : ℕ) + 1 = (j : ℕ) then 1 / C else 0)
    | Sum.inr i, Sum.inl j =>
        (if i = j then 1 / L else 0) + (if (j : ℕ) + 1 = (i : ℕ) then -1 / L else 0)
    | Sum.inr i, Sum.inr j => if i = j then -(R / L) else 0

/-- For positive circuit parameters `0 < n`, `0 < C₀`, `0 < L₀`, `0 < R₀`, `0 < G₀`, the discrete
RLCG transmission-line matrix `rlcgTransmissionMatrix n C₀ L₀ R₀ G₀` is stable (`Re(λ) < 0` for
every `λ ∈ spectrum ℂ A`). -/
theorem isStableMatrix_rlcgTransmissionMatrix {n : ℕ} (hn : 0 < n) {C₀ L₀ R₀ G₀ : ℝ}
    (hC₀ : 0 < C₀) (hL₀ : 0 < L₀) (hR₀ : 0 < R₀) (hG₀ : 0 < G₀) :
    IsStableMatrix (rlcgTransmissionMatrix n C₀ L₀ R₀ G₀) := by
  rw [isStableMatrix_iff]
  intro lam hlam
  rw [spectrum.mem_iff] at hlam
  have hnot_inj : ¬ Function.Injective (Matrix.mulVecLin
      (algebraMap ℂ (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) lam -
        rlcgTransmissionMatrix n C₀ L₀ R₀ G₀)) := by
    intro hinj
    exact hlam ((Matrix.mulVec_injective_iff_isUnit).mp hinj)
  rw [injective_iff_map_eq_zero] at hnot_inj
  push Not at hnot_inj
  obtain ⟨v, hv_ker, hv0⟩ := hnot_inj
  have hv : rlcgTransmissionMatrix n C₀ L₀ R₀ G₀ *ᵥ v = lam • v := by
    have h1 := congrArg (fun u ↦ u + rlcgTransmissionMatrix n C₀ L₀ R₀ G₀ *ᵥ v) hv_ker
    simp only [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mulVec, Matrix.one_mulVec, sub_add_cancel, zero_add] at h1
    exact h1.symm
  let C : ℝ := C₀ / (n : ℝ)
  let L : ℝ := L₀ / (n : ℝ)
  let R : ℝ := R₀ / (n : ℝ)
  let G : ℝ := G₀ / (n : ℝ)
  have hC : 0 < C := div_pos hC₀ (Nat.cast_pos.mpr hn)
  have hL : 0 < L := div_pos hL₀ (Nat.cast_pos.mpr hn)
  have hR : 0 < R := div_pos hR₀ (Nat.cast_pos.mpr hn)
  have hG : 0 < G := div_pos hG₀ (Nat.cast_pos.mpr hn)
  let E : ℝ := C * ∑ i : Fin n, Complex.normSq (v (Sum.inl i)) +
    L * ∑ i : Fin n, Complex.normSq (v (Sum.inr i))
  have hE_pos : 0 < E := by
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hv0
    cases p with
    | inl i =>
      have h1 : 0 < ∑ j : Fin n, Complex.normSq (v (Sum.inl j)) :=
        Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _)
          ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hp⟩
      have h2 : 0 ≤ L * ∑ j : Fin n, Complex.normSq (v (Sum.inr j)) :=
        mul_nonneg hL.le (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
      dsimp only [E]
      nlinarith
    | inr i =>
      have h1 : 0 ≤ C * ∑ j : Fin n, Complex.normSq (v (Sum.inl j)) :=
        mul_nonneg hC.le (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
      have h2 : 0 < ∑ j : Fin n, Complex.normSq (v (Sum.inr j)) :=
        Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _)
          ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hp⟩
      dsimp only [E]
      nlinarith
  have hstar_mul : ∀ z : ℂ, star z * z = (Complex.normSq z : ℂ) := fun z ↦ by
    apply Complex.ext <;> simp [Complex.normSq_apply, mul_re, mul_im]; ring
  have h_re_lhs :
      ((C : ℂ) * ∑ i : Fin n, star (v (Sum.inl i)) *
          (rlcgTransmissionMatrix n C₀ L₀ R₀ G₀ *ᵥ v) (Sum.inl i) +
        (L : ℂ) * ∑ i : Fin n, star (v (Sum.inr i)) *
          (rlcgTransmissionMatrix n C₀ L₀ R₀ G₀ *ᵥ v) (Sum.inr i)).re =
      lam.re * E := by
    have h1 : ∀ i : Fin n,
        (rlcgTransmissionMatrix n C₀ L₀ R₀ G₀ *ᵥ v) (Sum.inl i) = lam * v (Sum.inl i) := fun i ↦ by
      simpa using congrFun hv (Sum.inl i)
    have h2 : ∀ i : Fin n,
        (rlcgTransmissionMatrix n C₀ L₀ R₀ G₀ *ᵥ v) (Sum.inr i) = lam * v (Sum.inr i) := fun i ↦ by
      simpa using congrFun hv (Sum.inr i)
    simp_rw [h1, h2]
    have hrew : (C : ℂ) * ∑ i : Fin n, star (v (Sum.inl i)) * (lam * v (Sum.inl i)) +
        (L : ℂ) * ∑ i : Fin n, star (v (Sum.inr i)) * (lam * v (Sum.inr i)) =
        lam * (((C : ℂ) * ∑ i : Fin n, (Complex.normSq (v (Sum.inl i)) : ℂ)) +
          ((L : ℂ) * ∑ i : Fin n, (Complex.normSq (v (Sum.inr i)) : ℂ))) := by
      have hterm1 : ∀ i : Fin n,
          star (v (Sum.inl i)) * (lam * v (Sum.inl i)) =
            lam * (Complex.normSq (v (Sum.inl i)) : ℂ) := fun i ↦ by
        calc
          star (v (Sum.inl i)) * (lam * v (Sum.inl i))
            = lam * (star (v (Sum.inl i)) * v (Sum.inl i)) := by ring
          _ = lam * (Complex.normSq (v (Sum.inl i)) : ℂ) := by rw [hstar_mul]
      have hterm2 : ∀ i : Fin n,
          star (v (Sum.inr i)) * (lam * v (Sum.inr i)) =
            lam * (Complex.normSq (v (Sum.inr i)) : ℂ) := fun i ↦ by
        calc
          star (v (Sum.inr i)) * (lam * v (Sum.inr i))
            = lam * (star (v (Sum.inr i)) * v (Sum.inr i)) := by ring
          _ = lam * (Complex.normSq (v (Sum.inr i)) : ℂ) := by rw [hstar_mul]
      simp_rw [hterm1, hterm2, ← Finset.mul_sum]
      ring
    rw [hrew]
    simp [E, mul_re]
  have h_re_rhs :
      ((C : ℂ) * ∑ i : Fin n, star (v (Sum.inl i)) *
          (rlcgTransmissionMatrix n C₀ L₀ R₀ G₀ *ᵥ v) (Sum.inl i) +
        (L : ℂ) * ∑ i : Fin n, star (v (Sum.inr i)) *
          (rlcgTransmissionMatrix n C₀ L₀ R₀ G₀ *ᵥ v) (Sum.inr i)).re =
      -(G * ∑ i : Fin n, Complex.normSq (v (Sum.inl i)) +
        R * ∑ i : Fin n, Complex.normSq (v (Sum.inr i))) := by
    have hinl : ∀ i : Fin n,
        (C : ℂ) * (rlcgTransmissionMatrix n C₀ L₀ R₀ G₀ *ᵥ v) (Sum.inl i) =
          -(G : ℂ) * v (Sum.inl i) - v (Sum.inr i) +
            ∑ j : Fin n, (if (i : ℕ) + 1 = (j : ℕ) then v (Sum.inr j) else 0) := by
      intro i
      let Cc : ℂ := ((C₀ / (n : ℝ) : ℝ) : ℂ)
      let Gc : ℂ := ((G₀ / (n : ℝ) : ℝ) : ℂ)
      have hCc : Cc ≠ 0 := Complex.ofReal_ne_zero.mpr hC.ne'
      change Cc * (rlcgTransmissionMatrix n C₀ L₀ R₀ G₀ *ᵥ v) (Sum.inl i) =
        -Gc * v (Sum.inl i) - v (Sum.inr i) +
          ∑ j : Fin n, (if (i : ℕ) + 1 = (j : ℕ) then v (Sum.inr j) else 0)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, rlcgTransmissionMatrix,
        Matrix.of_apply]
      change Cc * ((∑ j : Fin n, (if i = j then -(Gc / Cc) else 0) * v (Sum.inl j)) +
        (∑ j : Fin n, ((if i = j then -1 / Cc else 0) +
          (if (i : ℕ) + 1 = (j : ℕ) then 1 / Cc else 0)) * v (Sum.inr j))) = _
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      have hsum1 : ∑ j : Fin n, Cc * ((if i = j then -(Gc / Cc) else 0) * v (Sum.inl j)) =
          -Gc * v (Sum.inl i) := by
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte]
          field_simp [hCc]
        · intro j _ hji; simp [hji.symm]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      have hsum2 : ∑ j : Fin n, Cc * (((if i = j then -1 / Cc else 0) +
            (if (i : ℕ) + 1 = (j : ℕ) then 1 / Cc else 0)) * v (Sum.inr j)) =
          -v (Sum.inr i) +
            ∑ j : Fin n, (if (i : ℕ) + 1 = (j : ℕ) then v (Sum.inr j) else 0) := by
        have hsplit : ∀ j : Fin n, Cc * (((if i = j then -1 / Cc else 0) +
              (if (i : ℕ) + 1 = (j : ℕ) then 1 / Cc else 0)) * v (Sum.inr j)) =
            (if i = j then -v (Sum.inr j) else 0) +
              (if (i : ℕ) + 1 = (j : ℕ) then v (Sum.inr j) else 0) := by
          intro j
          split_ifs with h1 h2 <;> field_simp [hCc] <;> ring
        simp_rw [hsplit, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji.symm]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      rw [hsum1, hsum2]
      ring
    have hinr : ∀ i : Fin n,
        (L : ℂ) * (rlcgTransmissionMatrix n C₀ L₀ R₀ G₀ *ᵥ v) (Sum.inr i) =
          -(R : ℂ) * v (Sum.inr i) + v (Sum.inl i) -
            ∑ j : Fin n, (if (j : ℕ) + 1 = (i : ℕ) then v (Sum.inl j) else 0) := by
      intro i
      let Lc : ℂ := ((L₀ / (n : ℝ) : ℝ) : ℂ)
      let Rc : ℂ := ((R₀ / (n : ℝ) : ℝ) : ℂ)
      have hLc : Lc ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
      change Lc * (rlcgTransmissionMatrix n C₀ L₀ R₀ G₀ *ᵥ v) (Sum.inr i) =
        -Rc * v (Sum.inr i) + v (Sum.inl i) -
          ∑ j : Fin n, (if (j : ℕ) + 1 = (i : ℕ) then v (Sum.inl j) else 0)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, rlcgTransmissionMatrix,
        Matrix.of_apply]
      change Lc * ((∑ j : Fin n, ((if i = j then 1 / Lc else 0) +
          (if (j : ℕ) + 1 = (i : ℕ) then -1 / Lc else 0)) * v (Sum.inl j)) +
        (∑ j : Fin n, (if i = j then -(Rc / Lc) else 0) * v (Sum.inr j))) = _
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      have hsum1 : ∑ j : Fin n, Lc * (((if i = j then 1 / Lc else 0) +
            (if (j : ℕ) + 1 = (i : ℕ) then -1 / Lc else 0)) * v (Sum.inl j)) =
          v (Sum.inl i) -
            ∑ j : Fin n, (if (j : ℕ) + 1 = (i : ℕ) then v (Sum.inl j) else 0) := by
        have hsplit : ∀ j : Fin n, Lc * (((if i = j then 1 / Lc else 0) +
              (if (j : ℕ) + 1 = (i : ℕ) then -1 / Lc else 0)) * v (Sum.inl j)) =
            (if i = j then v (Sum.inl j) else 0) -
              (if (j : ℕ) + 1 = (i : ℕ) then v (Sum.inl j) else 0) := by
          intro j
          split_ifs with h1 h2 <;> field_simp [hLc] <;> ring
        simp_rw [hsplit, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji.symm]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      have hsum2 : ∑ j : Fin n, Lc * ((if i = j then -(Rc / Lc) else 0) * v (Sum.inr j)) =
          -Rc * v (Sum.inr i) := by
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte]
          field_simp [hLc]
        · intro j _ hji; simp [hji.symm]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      rw [hsum1, hsum2]
      ring
    have h_expand :
        (C : ℂ) * ∑ i : Fin n, star (v (Sum.inl i)) *
            (rlcgTransmissionMatrix n C₀ L₀ R₀ G₀ *ᵥ v) (Sum.inl i) +
          (L : ℂ) * ∑ i : Fin n, star (v (Sum.inr i)) *
            (rlcgTransmissionMatrix n C₀ L₀ R₀ G₀ *ᵥ v) (Sum.inr i) =
        -(G : ℂ) * ∑ i : Fin n, (Complex.normSq (v (Sum.inl i)) : ℂ) -
          (R : ℂ) * ∑ i : Fin n, (Complex.normSq (v (Sum.inr i)) : ℂ) +
          ∑ i : Fin n, (star (v (Sum.inr i)) * v (Sum.inl i) -
            star (v (Sum.inl i)) * v (Sum.inr i)) +
          (∑ i : Fin n, ∑ j : Fin n,
            (if (i : ℕ) + 1 = (j : ℕ) then star (v (Sum.inl i)) * v (Sum.inr j) else 0) -
          ∑ i : Fin n, ∑ j : Fin n,
            (if (j : ℕ) + 1 = (i : ℕ) then star (v (Sum.inr i)) * v (Sum.inl j) else 0)) := by
      have h1 : (C : ℂ) * ∑ i : Fin n, star (v (Sum.inl i)) *
          (rlcgTransmissionMatrix n C₀ L₀ R₀ G₀ *ᵥ v) (Sum.inl i) =
          ∑ i : Fin n, star (v (Sum.inl i)) *
            ((C : ℂ) * (rlcgTransmissionMatrix n C₀ L₀ R₀ G₀ *ᵥ v) (Sum.inl i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have h2 : (L : ℂ) * ∑ i : Fin n, star (v (Sum.inr i)) *
          (rlcgTransmissionMatrix n C₀ L₀ R₀ G₀ *ᵥ v) (Sum.inr i) =
          ∑ i : Fin n, star (v (Sum.inr i)) *
            ((L : ℂ) * (rlcgTransmissionMatrix n C₀ L₀ R₀ G₀ *ᵥ v) (Sum.inr i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hG_term : ∀ i : Fin n,
          star (v (Sum.inl i)) * (-(G : ℂ) * v (Sum.inl i)) =
            -(G : ℂ) * (Complex.normSq (v (Sum.inl i)) : ℂ) := fun i ↦ by
        calc
          star (v (Sum.inl i)) * (-(G : ℂ) * v (Sum.inl i))
            = -(G : ℂ) * (star (v (Sum.inl i)) * v (Sum.inl i)) := by ring
          _ = -(G : ℂ) * (Complex.normSq (v (Sum.inl i)) : ℂ) := by rw [hstar_mul]
      have hR_term : ∀ i : Fin n,
          star (v (Sum.inr i)) * (-(R : ℂ) * v (Sum.inr i)) =
            -(R : ℂ) * (Complex.normSq (v (Sum.inr i)) : ℂ) := fun i ↦ by
        calc
          star (v (Sum.inr i)) * (-(R : ℂ) * v (Sum.inr i))
            = -(R : ℂ) * (star (v (Sum.inr i)) * v (Sum.inr i)) := by ring
          _ = -(R : ℂ) * (Complex.normSq (v (Sum.inr i)) : ℂ) := by rw [hstar_mul]
      rw [h1, h2]
      simp only [hinl, hinr, mul_add, mul_sub, mul_ite, mul_zero, Finset.mul_sum,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, hG_term, hR_term]
      simp only [neg_mul, Finset.sum_neg_distrib]
      ring
    rw [h_expand]
    have hskew1 : (∑ i : Fin n, (star (v (Sum.inr i)) * v (Sum.inl i) -
        star (v (Sum.inl i)) * v (Sum.inr i))).re = 0 := by
      rw [Complex.re_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Complex.sub_re, Complex.mul_re, Complex.mul_re]
      change (v (Sum.inr i)).re * (v (Sum.inl i)).re -
          (-(v (Sum.inr i)).im) * (v (Sum.inl i)).im -
        ((v (Sum.inl i)).re * (v (Sum.inr i)).re -
          (-(v (Sum.inl i)).im) * (v (Sum.inr i)).im) = 0
      ring
    have hskew2 : (∑ i : Fin n, ∑ j : Fin n,
        (if (i : ℕ) + 1 = (j : ℕ) then star (v (Sum.inl i)) * v (Sum.inr j) else 0) -
      ∑ i : Fin n, ∑ j : Fin n,
        (if (j : ℕ) + 1 = (i : ℕ) then star (v (Sum.inr i)) * v (Sum.inl j) else 0)).re = 0 := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
        (t := (Finset.univ : Finset (Fin n)))
        (f := fun i j ↦
          if (j : ℕ) + 1 = (i : ℕ) then star (v (Sum.inr i)) * v (Sum.inl j) else 0)]
      rw [← Finset.sum_sub_distrib, Complex.re_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib, Complex.re_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hij : (i : ℕ) + 1 = (j : ℕ)
      · simp only [hij, ↓reduceIte, Complex.sub_re, Complex.mul_re]
        change (v (Sum.inl i)).re * (v (Sum.inr j)).re -
            (-(v (Sum.inl i)).im) * (v (Sum.inr j)).im -
          ((v (Sum.inr j)).re * (v (Sum.inl i)).re -
            (-(v (Sum.inr j)).im) * (v (Sum.inl i)).im) = 0
        ring
      · simp [hij]
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.neg_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_sum, Complex.im_sum, hskew1, hskew2]
    ring
  have h_diss : -(G * ∑ i : Fin n, Complex.normSq (v (Sum.inl i)) +
      R * ∑ i : Fin n, Complex.normSq (v (Sum.inr i))) < 0 := by
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hv0
    cases p with
    | inl i =>
      have h1 : 0 < ∑ j : Fin n, Complex.normSq (v (Sum.inl j)) :=
        Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _)
          ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hp⟩
      have h2 : 0 ≤ R * ∑ j : Fin n, Complex.normSq (v (Sum.inr j)) :=
        mul_nonneg hR.le (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
      nlinarith
    | inr i =>
      have h1 : 0 ≤ G * ∑ j : Fin n, Complex.normSq (v (Sum.inl j)) :=
        mul_nonneg hG.le (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
      have h2 : 0 < ∑ j : Fin n, Complex.normSq (v (Sum.inr j)) :=
        Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _)
          ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hp⟩
      nlinarith
  have hprod_lt : lam.re * E < 0 := by
    rw [← h_re_lhs, h_re_rhs]
    exact h_diss
  nlinarith

/-- Joint non-vacuity witness for Theorem `\ref{t:1}` on a non-degenerate `2 × 2` stable
diagonalizable matrix `A = diag(-1, -2)` with `N = 0`, `τ = 2`, `α = 0`. -/
theorem theorem1_joint_nonvacuity :
    ∃ (A T : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin 2 → ℂ) (v : Fin 2 → Fin 2 → ℂ),
      IsStableMatrix A ∧ IsUnit T ∧ (∀ k : Fin 2, (d k).re < 0) ∧
      A = T * Matrix.diagonal d * T⁻¹ ∧
      (∀ k : Fin 2, v k ≠ 0 ∧ A *ᵥ v k = d k • v k) ∧
      Real.sqrt (Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin 2 ↦ scalarApproxErrorSq 0 2 0 (d k))) ≤ matrixExpApproxError 0 2 0 A ∧
      matrixExpApproxError 0 2 0 A ≤
        condNumber2 T * Real.sqrt (∑ k : Fin 2, scalarApproxErrorSq 0 2 0 (d k)) := by
  let d : Fin 2 → ℂ := ![(-1 : ℂ), -2]
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal d
  let T : Matrix (Fin 2) (Fin 2) ℂ := 1
  let v : Fin 2 → Fin 2 → ℂ := fun k ↦ Pi.single k 1
  have hd : ∀ k : Fin 2, (d k).re < 0 := by
    intro k
    fin_cases k <;> simp [d]
  have hA : IsStableMatrix A := isStableMatrix_diagonal hd
  have hv : ∀ k : Fin 2, v k ≠ 0 ∧ A *ᵥ v k = d k • v k := by
    intro k
    refine ⟨?_, ?_⟩
    · intro h0
      have hk := congrFun h0 k
      simp [v] at hk
    · ext i
      by_cases hik : i = k
      · subst hik; simp [A, v]
      · simp [A, v, hik]
  refine ⟨A, T, d, v, hA, isUnit_one, hd, by simp [A, T], hv, ?_, ?_⟩
  · exact matrixExpApproxError_ge_sqrt_sup_scalarApproxErrorSq zero_lt_two
      (by norm_num : (-1 : ℝ) < 0) 0 hA (fun k ↦ (hv k).1) (fun k ↦ (hv k).2)
  · exact matrixExpApproxError_le_condNumber2_mul zero_lt_two (by norm_num : (-1 : ℝ) < 0) 0
      isUnit_one hd (by simp [A])

/-- Counterexample to the formal differentiation typo in `LO.tex` lines 322–323
(`\partial s_{n,\tau,\alpha,\lambda} / \partial \lambda = t s_{n,\tau,\alpha,\lambda}`):
at `n = 0`, `τ = 2`, `α = 0`, `λ = -1`, and `t = 0`, `deriv (scalarLaguerreCoeff 0 2 0) (-1)`
is nonzero while `0 * scalarLaguerreCoeff 0 2 0 (-1) = 0`. -/
theorem deriv_scalarLaguerreCoeff_ne_mul_self :
    deriv (scalarLaguerreCoeff 0 2 0) (-1 : ℂ) ≠
      (0 : ℂ) * scalarLaguerreCoeff 0 2 0 (-1 : ℂ) := by
  have hτ : (0 : ℝ) < 2 := zero_lt_two
  have hα : (-1 : ℝ) < 0 := by norm_num
  have hlam : ((-1 : ℂ)).re < 0 := by norm_num
  have h1 : deriv (scalarLaguerreCoeff 0 2 0) (-1 : ℂ) =
      weightedLaguerreCoeff 0 2 0 1 (-1 : ℂ) := by
    simpa [iteratedDeriv_one] using iteratedDeriv_scalarLaguerreCoeff hτ hα 0 1 hlam
  rw [h1, weightedLaguerreCoeff_eq_hypergeometric hτ hα 0 1 hlam, zero_mul]
  have h2f1 : ₂F₁ (0 : ℂ) (2 : ℂ) (1 : ℂ) (1 : ℂ) = 1 := by
    have hp := isPolynomial_hypergeometric_coeff 0 (2 : ℂ) (1 : ℂ) (1 : ℂ)
    simpa [ordinaryHypergeometricCoefficient] using hp
  have hgamma2 : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  simp only [Nat.cast_zero, Nat.cast_one, neg_zero, mul_one,
    Ring.choose_zero_right, Nat.factorial_zero]
  have harg1 : (0 : ℝ) / 2 + 1 + 1 = 2 := by norm_num
  have harg2 : (2 : ℝ) / 2 = 1 := by norm_num
  rw [harg1, harg2, hgamma2]
  simp only [ofReal_one, one_div]
  have hpow : ((1 : ℂ) - (-1 : ℂ)) ^ ((2 : ℝ) : ℂ) = (2 : ℂ) ^ (2 : ℂ) := by
    congr 1; ring
  have h2f1' : ₂F₁ 0 ((2 : ℝ) : ℂ) (((0 : ℝ) + 1 : ℝ) : ℂ) (((2 : ℝ) : ℂ) / (1 - -1)) = 1 := by
    have h1' : ((2 : ℝ) : ℂ) = 2 := by norm_num
    have h2' : (((0 : ℝ) + 1 : ℝ) : ℂ) = 1 := by norm_num
    have h3' : (2 : ℂ) / (1 - -1) = 1 := by norm_num
    rw [h1', h2', h3']
    exact h2f1
  rw [hpow, h2f1']
  norm_num

end Papers.arxiv_2312_07291
