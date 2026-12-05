module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binxu Wang, John J. Vastola, "The Hidden
   Linear Structure in Score-Based Models and its Application", arXiv:2311.10892 (v1),
   https://arxiv.org/abs/2311.10892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10892.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Closed-Form Solution of the VP-SDE Gaussian Probability Flow ODE

This module formalizes the analytical solution, uniqueness, and ideal denoiser trajectory for
the variance-preserving (VP-SDE) probability flow ODE under a Gaussian score model from
Binxu Wang and John J. Vastola, *The Hidden Linear Structure in Score-Based Models and its
Application* (`arXiv:2311.10892v1`, Section 7.2).

## Main declarations

* `Papers.arxiv_2311_10892.vp_sigma_mul_deriv_eq`: differential identity
  $\sigma_t \dot{\sigma}_t = \beta_t \alpha_t^2$ implied by $\alpha_t^2 + \sigma_t^2 = 1$.
* `Papers.arxiv_2311_10892.vp_woodbury_cov_mul_inv` and `vpGaussianScore_eq_woodbury`:
  Woodbury inverse $(\sigma^2 I + \alpha^2 S)^{-1} = \sigma^{-2}(I - U \tilde{\Lambda} U^\top)$
  and factored VP-SDE Gaussian score.
* `Papers.arxiv_2311_10892.vpGaussianTrajectory_self`: terminal value
  $\mathbf{x}_T = \mathbf{x}_T$ at $t = T$.
* `Papers.arxiv_2311_10892.hasDerivAt_vpGaussianTrajectory`: verification that
  `vpGaussianTrajectory` solves $\dot{\mathbf{x}}_t = -\beta_t \mathbf{x}_t - \beta_t \mathbf{s}$.
* `Papers.arxiv_2311_10892.vpGaussianTrajectory_unique`: uniqueness of differentiable
  solutions on $[a, b]$ via invariant modal and off-manifold coordinates.
* `Papers.arxiv_2311_10892.vpIdealDenoiser_vpGaussianTrajectory_eq`: closed-form ideal
  denoiser trajectory $D(\mathbf{x}_t, \sigma_t) = (\mathbf{x}_t + \sigma_t^2 \mathbf{s})/\alpha_t$.

## Source correspondence

* Compiled source: `neurips_2023.tex` (`arXiv:2311.10892v1`).
* Section 7.2.
-/

public section

namespace Papers.arxiv_2311_10892

open scoped Matrix

/-! ### Schedule Differential Identity -/

/-- Differentiating the VP-SDE variance-preserving identity `α(s)^2 + σ(s)^2 = 1` along
`α'(t) = -β * α(t)` yields `σ(t) * σ'(t) = β * α(t)^2`. -/
theorem vp_sigma_mul_deriv_eq {α σ : ℝ → ℝ} {β σ' t : ℝ}
    (hα : HasDerivAt α (-β * α t) t) (hσ : HasDerivAt σ σ' t)
    (hunit : ∀ s, α s ^ 2 + σ s ^ 2 = 1) :
    σ t * σ' = β * α t ^ 2 := by
  have h1 : HasDerivAt (fun s ↦ α s ^ 2 + σ s ^ 2)
      (2 * α t ^ (2 - 1) * (-β * α t) + 2 * σ t ^ (2 - 1) * σ') t :=
    (hα.pow 2).add (hσ.pow 2)
  have h2 : HasDerivAt (fun s ↦ α s ^ 2 + σ s ^ 2) 0 t := by
    have hc : (fun s ↦ α s ^ 2 + σ s ^ 2) = fun _ ↦ (1 : ℝ) := funext hunit
    rw [hc]
    exact hasDerivAt_const t (1 : ℝ)
  have heq := h1.unique h2
  norm_num at heq
  linarith

private lemma vp_sigma_mul_deriv_eq_of_mem_Icc {α σ : ℝ → ℝ} {β σ' a b t : ℝ}
    (hab : a < b) (ht : t ∈ Set.Icc a b)
    (hα : HasDerivAt α (-β * α t) t) (hσ : HasDerivAt σ σ' t)
    (hunit : ∀ s ∈ Set.Icc a b, α s ^ 2 + σ s ^ 2 = 1) :
    σ t * σ' = β * α t ^ 2 := by
  have h1 : HasDerivWithinAt (fun s ↦ α s ^ 2 + σ s ^ 2)
      (2 * α t ^ (2 - 1) * (-β * α t) + 2 * σ t ^ (2 - 1) * σ') (Set.Icc a b) t :=
    ((hα.pow 2).add (hσ.pow 2)).hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun s ↦ α s ^ 2 + σ s ^ 2) 0 (Set.Icc a b) t :=
    (hasDerivWithinAt_const t (Set.Icc a b) (1 : ℝ)).congr hunit (hunit t ht)
  have heq := UniqueDiffWithinAt.eq_deriv (Set.Icc a b) (uniqueDiffOn_Icc hab t ht) h1 h2
  norm_num at heq
  linarith

/-! ### Woodbury Matrix Inverse and Factored Score -/

/-- Woodbury matrix inverse identity `(σ^2 I + α^2 S)⁻¹ = σ⁻² (I - U Λ̃_{α,σ} Uᵀ)` for a compact
eigendecomposition `S = U Λ Uᵀ` with `Uᵀ U = I`. -/
theorem vp_woodbury_cov_mul_inv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {S : Matrix ι ι ℝ} {U : Matrix ι κ ℝ} {lam : κ → ℝ} {α σ : ℝ}
    (hcomp : IsCompactEigendecomp S U lam) (hσ : σ ≠ 0)
    (hden : ∀ k, α ^ 2 * lam k + σ ^ 2 ≠ 0) :
    ((σ ^ 2) • (1 : Matrix ι ι ℝ) + (α ^ 2) • S)⁻¹ =
      (1 / σ ^ 2) • ((1 : Matrix ι ι ℝ) -
        U * Matrix.diagonal (vpWoodburyEigenFilter lam α σ) * Uᵀ) := by
  rcases isCompactEigendecomp_iff.mp hcomp with ⟨hU, hS⟩
  rw [isSemiOrthogonal_iff] at hU
  apply Matrix.inv_eq_right_inv
  set Dlam := Matrix.diagonal lam
  set Dfilt := Matrix.diagonal (vpWoodburyEigenFilter lam α σ)
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hdiag : ((α ^ 2) * (1 / σ ^ 2)) • (Dlam - Dlam * Dfilt) = Dfilt := by
    ext j k
    simp only [Dlam, Dfilt, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, vpWoodburyEigenFilter_apply, smul_eq_mul]
    split_ifs with hjk
    · subst hjk
      have hd := hden j
      field_simp [hσ2, hd]
      ring
    · ring
  calc
    ((σ ^ 2) • (1 : Matrix ι ι ℝ) + (α ^ 2) • S) *
        ((1 / σ ^ 2) • ((1 : Matrix ι ι ℝ) - U * Dfilt * Uᵀ))
      = ((σ ^ 2) * (1 / σ ^ 2)) • ((1 : Matrix ι ι ℝ) * ((1 : Matrix ι ι ℝ) - U * Dfilt * Uᵀ)) +
          ((α ^ 2) * (1 / σ ^ 2)) • ((U * Dlam * Uᵀ) * ((1 : Matrix ι ι ℝ) - U * Dfilt * Uᵀ)) := by
        rw [hS, add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = ((1 : Matrix ι ι ℝ) - U * Dfilt * Uᵀ) +
          ((α ^ 2) * (1 / σ ^ 2)) • (U * (Dlam - Dlam * Dfilt) * Uᵀ) := by
        have h1 : σ ^ 2 * (1 / σ ^ 2) = 1 := mul_one_div_cancel hσ2
        rw [h1, one_smul, one_mul]
        congr 2
        calc
          (U * Dlam * Uᵀ) * ((1 : Matrix ι ι ℝ) - U * Dfilt * Uᵀ)
            = U * Dlam * Uᵀ - U * (Dlam * ((Uᵀ * U) * (Dfilt * Uᵀ))) := by
              rw [mul_sub, mul_one]
              simp only [Matrix.mul_assoc]
          _ = U * Dlam * Uᵀ - U * (Dlam * Dfilt) * Uᵀ := by
              rw [hU, Matrix.one_mul]
              simp only [Matrix.mul_assoc]
          _ = U * (Dlam - Dlam * Dfilt) * Uᵀ := by
              rw [Matrix.mul_sub, Matrix.sub_mul]
    _ = ((1 : Matrix ι ι ℝ) - U * Dfilt * Uᵀ) + U * Dfilt * Uᵀ := by
        congr 1
        calc
          ((α ^ 2) * (1 / σ ^ 2)) • (U * (Dlam - Dlam * Dfilt) * Uᵀ)
            = (U * (((α ^ 2) * (1 / σ ^ 2)) • (Dlam - Dlam * Dfilt))) * Uᵀ := by
              rw [Matrix.mul_smul, Matrix.smul_mul]
          _ = U * Dfilt * Uᵀ := by rw [hdiag]
    _ = 1 := sub_add_cancel _ _

/-- Woodbury-factored representation of the VP-SDE Gaussian score `(σ^2 I + α^2 S)⁻¹ (α μ - x)`. -/
theorem vpGaussianScore_eq_woodbury {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} {U : Matrix ι κ ℝ} {lam : κ → ℝ}
    {α σ : ℝ} (x : EuclideanSpace ℝ ι)
    (hcomp : IsCompactEigendecomp S U lam) (hσ : σ ≠ 0)
    (hden : ∀ k, α ^ 2 * lam k + σ ^ 2 ≠ 0) :
    vpGaussianScore μ S α σ x =
      ((1 / σ ^ 2) • ((1 : Matrix ι ι ℝ) -
        U * Matrix.diagonal (vpWoodburyEigenFilter lam α σ) * Uᵀ)).toEuclideanLin (α • μ - x) := by
  rw [vpGaussianScore_apply, vp_woodbury_cov_mul_inv hcomp hσ hden]

/-! ### Orthogonal Decomposition and Projection Identities -/

private lemma toEuclideanLin_apply_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) (i : ι) :
    (M.toEuclideanLin v) i = (M.mulVec v.ofLp) i := rfl

private lemma toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    A.toEuclideanLin (B.toEuclideanLin v) = (A * B).toEuclideanLin v := by
  ext i; simp [toEuclideanLin_apply_coord, Matrix.mulVec_mulVec]

private lemma euclidean_sum_apply {ι κ : Type*} (s : Finset κ)
    (f : κ → EuclideanSpace ℝ ι) (i : ι) : (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih => simp [Finset.sum_insert hnot, ih]

private lemma sum_mul_comm_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → κ → ℝ) (b : ι → ℝ) (c : κ → ℝ) :
    ∑ j : ι, (∑ k : κ, a j k * c k) * b j = ∑ k : κ, (∑ j : ι, a j k * b j) * c k := by
  calc
    ∑ j : ι, (∑ k : κ, a j k * c k) * b j
      = ∑ j : ι, ∑ k : κ, (a j k * c k) * b j :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul Finset.univ _ (b j)
    _ = ∑ k : κ, ∑ j : ι, (a j k * c k) * b j := Finset.sum_comm
    _ = ∑ k : κ, (∑ j : ι, a j k * b j) * c k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma ortho_decomp {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (U : Matrix ι κ ℝ) (m x : EuclideanSpace ℝ ι) :
    x - m = offManifoldProj U m x + ∑ k : κ, eigenModeCoeff U m x k • eigenColumn U k := by
  ext i
  rw [offManifoldProj_def, PiLp.add_apply, euclidean_sum_apply, toEuclideanLin_apply_coord,
    Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  have h1 : ((U * Uᵀ).mulVec (x - m).ofLp) i =
      ∑ j : ι, (∑ k : κ, U j k * U i k) * (x - m).ofLp j := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun j _ ↦
      congrArg (· * _) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  have h2 : ∑ k : κ, (eigenModeCoeff U m x k • eigenColumn U k) i =
      ∑ k : κ, (∑ j : ι, U j k * (x - m).ofLp j) * U i k :=
    Finset.sum_congr rfl fun k _ ↦ by
      simp [PiLp.smul_apply, smul_eq_mul, eigenModeCoeff_apply, eigenColumn_apply,
        Matrix.mulVec, dotProduct]
  rw [h1, h2, sum_mul_comm_sum (fun j k ↦ U j k) (fun j ↦ (x - m).ofLp j) (fun k ↦ U i k)]
  exact (sub_add_cancel _ _).symm

private lemma woodbury_lin_offManifoldProj {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {U : Matrix ι κ ℝ} (hU : IsSemiOrthogonal U) (d : κ → ℝ) (c : ℝ)
    (m x : EuclideanSpace ℝ ι) :
    (c • ((1 : Matrix ι ι ℝ) - U * Matrix.diagonal d * Uᵀ)).toEuclideanLin
        (offManifoldProj U m x) = c • offManifoldProj U m x := by
  rw [isSemiOrthogonal_iff] at hU
  rw [offManifoldProj_def]
  have hmat : (c • ((1 : Matrix ι ι ℝ) - U * Matrix.diagonal d * Uᵀ)) *
      ((1 : Matrix ι ι ℝ) - U * Uᵀ) = c • ((1 : Matrix ι ι ℝ) - U * Uᵀ) := by
    rw [Matrix.smul_mul]
    congr 1
    calc
      ((1 : Matrix ι ι ℝ) - U * Matrix.diagonal d * Uᵀ) * ((1 : Matrix ι ι ℝ) - U * Uᵀ)
        = ((1 : Matrix ι ι ℝ) - U * Uᵀ) -
            (U * Matrix.diagonal d * Uᵀ - U * (Matrix.diagonal d * ((Uᵀ * U) * Uᵀ))) := by
          rw [sub_mul, mul_sub, mul_sub, one_mul, Matrix.one_mul, mul_one]
          simp only [Matrix.mul_assoc]
      _ = (1 : Matrix ι ι ℝ) - U * Uᵀ := by
          rw [hU, Matrix.one_mul]
          simp only [Matrix.mul_assoc, sub_self, sub_zero]
  rw [toEuclideanLin_mul_apply, hmat, map_smul, LinearMap.smul_apply]

private lemma woodbury_lin_eigenColumn {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {U : Matrix ι κ ℝ} (hU : IsSemiOrthogonal U) (d : κ → ℝ) (c : ℝ) (k : κ) :
    (c • ((1 : Matrix ι ι ℝ) - U * Matrix.diagonal d * Uᵀ)).toEuclideanLin (eigenColumn U k) =
      (c * (1 - d k)) • eigenColumn U k := by
  rw [isSemiOrthogonal_iff] at hU
  ext i
  rw [map_smul, LinearMap.smul_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, toEuclideanLin_apply_coord,
    Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  have hdiag_mul : ∀ p l, (U * Matrix.diagonal d * Uᵀ) p l =
      ∑ m : κ, U l m * (U p m * d m) := by
    intro p l
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hdm : ∑ j : κ, U p j * Matrix.diagonal d j m = U p m * d m := by
      simp [Matrix.diagonal_apply]
    rw [hdm]
    ring
  have hcol : ∀ m : κ, ∑ l : ι, U l m * U l k = if m = k then 1 else 0 := by
    intro m
    have hmk := congr_fun (congr_fun hU m) k
    simpa [Matrix.mul_apply, Matrix.one_apply] using hmk
  have hsum : ((U * Matrix.diagonal d * Uᵀ).mulVec (eigenColumn U k).ofLp) i = d k * U i k := by
    simp only [Matrix.mulVec, dotProduct, hdiag_mul, eigenColumn_apply]
    rw [sum_mul_comm_sum (fun l m ↦ U l m) (fun l ↦ U l k) (fun m ↦ U i m * d m)]
    calc
      ∑ m : κ, (∑ l : ι, U l m * U l k) * (U i m * d m)
        = ∑ m : κ, (if m = k then (1 : ℝ) else 0) * (U i m * d m) := by
          refine Finset.sum_congr rfl fun m _ ↦ by rw [hcol m]
      _ = d k * U i k := by simp [mul_comm]
  rw [hsum, eigenColumn_apply]
  ring

private lemma vpGaussianScore_on_decomp {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} {U : Matrix ι κ ℝ} {lam : κ → ℝ}
    {α σ : ℝ} (x : EuclideanSpace ℝ ι)
    (hcomp : IsCompactEigendecomp S U lam) (hσ : σ ≠ 0)
    (hden : ∀ k, α ^ 2 * lam k + σ ^ 2 ≠ 0) :
    vpGaussianScore μ S α σ x =
      (-(1 / σ ^ 2)) • offManifoldProj U (α • μ) x -
        ∑ k : κ, ((1 / (α ^ 2 * lam k + σ ^ 2)) *
          eigenModeCoeff U (α • μ) x k) • eigenColumn U k := by
  have hU := (isCompactEigendecomp_iff.mp hcomp).1
  rw [vpGaussianScore_eq_woodbury μ x hcomp hσ hden]
  have hneg : α • μ - x = -(x - α • μ) := (neg_sub x (α • μ)).symm
  rw [hneg, map_neg, ortho_decomp U (α • μ) x, map_add, map_sum]
  rw [woodbury_lin_offManifoldProj hU]
  have hterm : ∀ k : κ,
      ((1 / σ ^ 2) • ((1 : Matrix ι ι ℝ) -
        U * Matrix.diagonal (vpWoodburyEigenFilter lam α σ) * Uᵀ)).toEuclideanLin
          (eigenModeCoeff U (α • μ) x k • eigenColumn U k) =
        ((1 / (α ^ 2 * lam k + σ ^ 2)) *
          eigenModeCoeff U (α • μ) x k) • eigenColumn U k := by
    intro k
    rw [map_smul, woodbury_lin_eigenColumn hU, smul_smul, vpWoodburyEigenFilter_apply]
    congr 1
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
    have hd := hden k
    field_simp [hσ2, hd]
    ring
  simp_rw [hterm]
  rw [neg_add, neg_smul]
  rfl

private lemma vp_ode_rhs_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} {U : Matrix ι κ ℝ} {lam : κ → ℝ}
    {α σ β : ℝ} (x : EuclideanSpace ℝ ι)
    (hcomp : IsCompactEigendecomp S U lam) (hlam : ∀ k, 0 ≤ lam k)
    (hunit : α ^ 2 + σ ^ 2 = 1) (hσ : 0 < σ) :
    (-β) • x - β • vpGaussianScore μ S α σ x =
      (-β * α) • μ + ((β * α ^ 2) / σ ^ 2) • offManifoldProj U (α • μ) x +
        ∑ k : κ, (((β * α ^ 2 * (1 - lam k)) / (α ^ 2 * lam k + σ ^ 2)) *
          eigenModeCoeff U (α • μ) x k) • eigenColumn U k := by
  have hden : ∀ k : κ, α ^ 2 * lam k + σ ^ 2 ≠ 0 := by
    intro k
    have : 0 ≤ α ^ 2 * lam k := mul_nonneg (sq_nonneg _) (hlam k)
    nlinarith [sq_pos_of_pos hσ]
  rw [vpGaussianScore_on_decomp μ x hcomp hσ.ne' hden]
  set p := offManifoldProj U (α • μ) x
  set c : κ → ℝ := eigenModeCoeff U (α • μ) x
  have hx : x = α • μ + p + ∑ k : κ, c k • eigenColumn U k := by
    dsimp [p, c]
    rw [add_assoc, ← ortho_decomp U (α • μ) x, add_sub_cancel]
  rw [hx]
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hperp_coeff : (-β) + β * (1 / σ ^ 2) = (β * α ^ 2) / σ ^ 2 := by
    have h1 : α ^ 2 = 1 - σ ^ 2 := by linarith
    rw [h1]
    field_simp [hσ_ne]
    ring
  have hmode_coeff : ∀ k : κ,
      (-β) * c k + β * ((1 / (α ^ 2 * lam k + σ ^ 2)) * c k) =
      ((β * α ^ 2 * (1 - lam k)) / (α ^ 2 * lam k + σ ^ 2)) * c k := by
    intro k
    have hd := hden k
    have h1 : 1 - (α ^ 2 * lam k + σ ^ 2) = α ^ 2 * (1 - lam k) := by linarith
    field_simp [hd]
    linear_combination β * c k * h1
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, euclidean_sum_apply, smul_eq_mul]
  have hlhs :
      (-β) * (α * μ i + p i + ∑ x_1 : κ, c x_1 * eigenColumn U x_1 i) -
        β * (-(1 / σ ^ 2) * p i -
          ∑ x_1 : κ, 1 / (α ^ 2 * lam x_1 + σ ^ 2) * c x_1 * eigenColumn U x_1 i) =
      (-β * α) * μ i + ((-β + β * (1 / σ ^ 2)) * p i) +
        ((-β) * ∑ k : κ, c k * eigenColumn U k i +
          β * ∑ k : κ, 1 / (α ^ 2 * lam k + σ ^ 2) * c k * eigenColumn U k i) := by
    ring
  rw [hlhs, hperp_coeff, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := hmode_coeff k
  linear_combination eigenColumn U k i * hk

private lemma projLin_offManifoldProj {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {U : Matrix ι κ ℝ} (hU : IsSemiOrthogonal U) (m x : EuclideanSpace ℝ ι) :
    ((1 : Matrix ι ι ℝ) - U * Uᵀ).toEuclideanLin (offManifoldProj U m x) =
      offManifoldProj U m x := by
  have h1 : ((1 : Matrix ι ι ℝ) - U * Matrix.diagonal (fun _ : κ ↦ (1 : ℝ)) * Uᵀ) =
      (1 : Matrix ι ι ℝ) - U * Uᵀ := by
    have hd1 : Matrix.diagonal (fun _ : κ ↦ (1 : ℝ)) = 1 := Matrix.diagonal_one
    rw [hd1, Matrix.mul_one]
  have hp := woodbury_lin_offManifoldProj hU (fun _ : κ ↦ (1 : ℝ)) 1 m x
  rw [h1, one_smul, one_smul] at hp
  exact hp

private lemma projLin_eigenColumn {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {U : Matrix ι κ ℝ} (hU : IsSemiOrthogonal U) (k : κ) :
    ((1 : Matrix ι ι ℝ) - U * Uᵀ).toEuclideanLin (eigenColumn U k) = 0 := by
  have h1 : ((1 : Matrix ι ι ℝ) - U * Matrix.diagonal (fun _ : κ ↦ (1 : ℝ)) * Uᵀ) =
      (1 : Matrix ι ι ℝ) - U * Uᵀ := by
    have hd1 : Matrix.diagonal (fun _ : κ ↦ (1 : ℝ)) = 1 := Matrix.diagonal_one
    rw [hd1, Matrix.mul_one]
  have hc := woodbury_lin_eigenColumn hU (fun _ : κ ↦ (1 : ℝ)) 1 k
  have hz : (1 : ℝ) * (1 - (fun _ : κ ↦ (1 : ℝ)) k) = 0 := by ring
  rw [h1, one_smul, hz, zero_smul] at hc
  exact hc

private lemma eigenModeCoeff_offManifoldProj {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {U : Matrix ι κ ℝ} (hU : IsSemiOrthogonal U) (m₁ m₂ x : EuclideanSpace ℝ ι) (k : κ) :
    eigenModeCoeff U m₁ (offManifoldProj U m₂ x + m₁) k = 0 := by
  rw [isSemiOrthogonal_iff] at hU
  rw [eigenModeCoeff_apply, add_sub_cancel_right, offManifoldProj_def]
  have hsub : ((1 : Matrix ι ι ℝ) - U * Uᵀ).toEuclideanLin (x - m₂) =
      (x - m₂) - (U * Uᵀ).toEuclideanLin (x - m₂) := by
    ext i
    rw [PiLp.sub_apply, toEuclideanLin_apply_coord, toEuclideanLin_apply_coord,
      Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  rw [hsub, WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply]
  have hcol : ∀ l : κ, ∑ i : ι, U i k * U i l = if k = l then 1 else 0 := by
    intro l
    have hkl := congr_fun (congr_fun hU k) l
    simpa [Matrix.mul_apply, Matrix.one_apply] using hkl
  have hUU : (Uᵀ.mulVec ((U * Uᵀ).toEuclideanLin (x - m₂)).ofLp) k =
      (Uᵀ.mulVec (x - m₂).ofLp) k := by
    have h1 : ∀ i : ι, ((U * Uᵀ).toEuclideanLin (x - m₂)) i =
        ∑ j : ι, (∑ l : κ, U i l * U j l) * (x - m₂).ofLp j := by
      intro i
      rw [toEuclideanLin_apply_coord]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have h2 : ∑ i : ι, U i k * ((U * Uᵀ).toEuclideanLin (x - m₂)) i =
        ∑ i : ι, (∑ j : ι, (∑ l : κ, U i l * U j l) * (x - m₂).ofLp j) * U i k := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [h1 i, mul_comm]
    change ∑ i : ι, U i k * ((U * Uᵀ).toEuclideanLin (x - m₂)) i =
      ∑ j : ι, U j k * (x - m₂).ofLp j
    rw [h2, sum_mul_comm_sum
      (fun i j ↦ ∑ l : κ, U i l * U j l) (fun i ↦ U i k) (fun j ↦ (x - m₂).ofLp j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [sum_mul_comm_sum (fun i l ↦ U i l) (fun i ↦ U i k) (fun l ↦ U j l)]
    have h3 : ∑ l : κ, (∑ i : ι, U i l * U i k) * U j l =
        ∑ l : κ, (if k = l then (1 : ℝ) else 0) * U j l := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hc : ∑ i : ι, U i l * U i k = ∑ i : ι, U i k * U i l :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hc, hcol l]
    rw [h3]
    simp
  rw [hUU, sub_self]

private lemma eigenModeCoeff_eigenColumn {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {U : Matrix ι κ ℝ} (hU : IsSemiOrthogonal U) (m : EuclideanSpace ℝ ι) (j k : κ) :
    eigenModeCoeff U m (eigenColumn U j + m) k = if k = j then 1 else 0 := by
  rw [isSemiOrthogonal_iff] at hU
  rw [eigenModeCoeff_apply, add_sub_cancel_right]
  have hkj := congr_fun (congr_fun hU k) j
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, eigenColumn_apply] using hkj

private lemma offManifoldProj_vpGaussianTrajectory {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (μ : EuclideanSpace ℝ ι) {U : Matrix ι κ ℝ} (hU : IsSemiOrthogonal U)
    (lam : κ → ℝ) (α σ : ℝ → ℝ) (T : ℝ) (xT : EuclideanSpace ℝ ι) (t : ℝ) :
    offManifoldProj U (α t • μ) (vpGaussianTrajectory μ U lam α σ T xT t) =
      (σ t / σ T) • offManifoldProj U (α T • μ) xT := by
  have hdiff : vpGaussianTrajectory μ U lam α σ T xT t - α t • μ =
      (σ t / σ T) • offManifoldProj U (α T • μ) xT +
        ∑ k : κ, (vpPsi (α t) (σ t) (α T) (σ T) (lam k) *
          eigenModeCoeff U (α T • μ) xT k) • eigenColumn U k := by
    rw [vpGaussianTrajectory_apply]
    abel
  rw [offManifoldProj_def, hdiff, map_add, map_smul, map_sum,
    projLin_offManifoldProj hU]
  simp_rw [map_smul, projLin_eigenColumn hU, smul_zero, Finset.sum_const_zero, add_zero]

private lemma eigenModeCoeff_smul_add {ι κ : Type*} [Fintype ι]
    (U : Matrix ι κ ℝ) (m v : EuclideanSpace ℝ ι) (c : ℝ) (k : κ) :
    eigenModeCoeff U m (c • v + m) k = c * eigenModeCoeff U m (v + m) k := by
  rw [eigenModeCoeff_apply, eigenModeCoeff_apply, add_sub_cancel_right, add_sub_cancel_right,
    WithLp.ofLp_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

private lemma eigenModeCoeff_vpGaussianTrajectory {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (μ : EuclideanSpace ℝ ι) {U : Matrix ι κ ℝ} (hU : IsSemiOrthogonal U)
    (lam : κ → ℝ) (α σ : ℝ → ℝ) (T : ℝ) (xT : EuclideanSpace ℝ ι) (t : ℝ) (k : κ) :
    eigenModeCoeff U (α t • μ) (vpGaussianTrajectory μ U lam α σ T xT t) k =
      vpPsi (α t) (σ t) (α T) (σ T) (lam k) * eigenModeCoeff U (α T • μ) xT k := by
  have hdiff : vpGaussianTrajectory μ U lam α σ T xT t =
      (σ t / σ T) • offManifoldProj U (α T • μ) xT +
        (∑ j : κ, (vpPsi (α t) (σ t) (α T) (σ T) (lam j) *
          eigenModeCoeff U (α T • μ) xT j) • eigenColumn U j) + α t • μ := by
    rw [vpGaussianTrajectory_apply]
    abel
  have hlin : ∀ v w : EuclideanSpace ℝ ι,
      eigenModeCoeff U (α t • μ) (v + w + α t • μ) k =
        eigenModeCoeff U (α t • μ) (v + α t • μ) k +
          eigenModeCoeff U (α t • μ) (w + α t • μ) k := by
    intro v w
    simp only [eigenModeCoeff_apply, add_sub_cancel_right, WithLp.ofLp_add,
      Matrix.mulVec_add, Pi.add_apply]
  rw [hdiff, hlin]
  have hperp0 : eigenModeCoeff U (α t • μ)
      ((σ t / σ T) • offManifoldProj U (α T • μ) xT + α t • μ) k = 0 := by
    rw [eigenModeCoeff_smul_add, eigenModeCoeff_offManifoldProj hU, mul_zero]
  rw [hperp0, zero_add]
  have hsum_coeff : ∀ s : Finset κ,
      eigenModeCoeff U (α t • μ)
        ((∑ j ∈ s, (vpPsi (α t) (σ t) (α T) (σ T) (lam j) *
          eigenModeCoeff U (α T • μ) xT j) • eigenColumn U j) + α t • μ) k =
        ∑ j ∈ s, (vpPsi (α t) (σ t) (α T) (σ T) (lam j) *
          eigenModeCoeff U (α T • μ) xT j) *
          eigenModeCoeff U (α t • μ) (eigenColumn U j + α t • μ) k := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp [eigenModeCoeff_apply, Matrix.mulVec]
    | insert j s hjs ih =>
      rw [Finset.sum_insert hjs, Finset.sum_insert hjs, hlin, ih, eigenModeCoeff_smul_add]
  rw [hsum_coeff]
  simp_rw [eigenModeCoeff_eigenColumn hU]
  simp

/-! ### Terminal Condition and Forward Trajectory Verification -/

private lemma vpPsi_pos (αt : ℝ) {σt : ℝ} (αT : ℝ) {σT lam : ℝ}
    (hlam : 0 ≤ lam) (hσt : 0 < σt) (hσT : 0 < σT) :
    0 < vpPsi αt σt αT σT lam := by
  rw [vpPsi_def]
  apply Real.sqrt_pos.mpr
  apply div_pos
  · have : 0 ≤ lam * αt ^ 2 := mul_nonneg hlam (sq_nonneg _)
    nlinarith [sq_pos_of_pos hσt]
  · have : 0 ≤ lam * αT ^ 2 := mul_nonneg hlam (sq_nonneg _)
    nlinarith [sq_pos_of_pos hσT]

private lemma vpPsi_self (αT : ℝ) {σT lam : ℝ} (hlam : 0 ≤ lam) (hσT : 0 < σT) :
    vpPsi αT σT αT σT lam = 1 := by
  rw [vpPsi_def]
  have hden : 0 < σT ^ 2 + lam * αT ^ 2 := by
    have : 0 ≤ lam * αT ^ 2 := mul_nonneg hlam (sq_nonneg _)
    nlinarith [sq_pos_of_pos hσT]
  rw [div_self hden.ne', Real.sqrt_one]

/-- At the terminal time `t = T`, the closed-form VP-SDE trajectory evaluates to `xT`. -/
theorem vpGaussianTrajectory_self {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (μ : EuclideanSpace ℝ ι) {U : Matrix ι κ ℝ} {lam : κ → ℝ} {α σ : ℝ → ℝ}
    {T : ℝ} (xT : EuclideanSpace ℝ ι)
    (hU : IsSemiOrthogonal U) (hσT : 0 < σ T) (hlam : ∀ k, 0 ≤ lam k) :
    vpGaussianTrajectory μ U lam α σ T xT T = xT := by
  have hp := offManifoldProj_vpGaussianTrajectory μ hU lam α σ T xT T
  rw [div_self hσT.ne', one_smul] at hp
  have hc : ∀ k : κ, eigenModeCoeff U (α T • μ) (vpGaussianTrajectory μ U lam α σ T xT T) k =
      eigenModeCoeff U (α T • μ) xT k := by
    intro k
    rw [eigenModeCoeff_vpGaussianTrajectory μ hU, vpPsi_self (α T) (hlam k) hσT, one_mul]
  have h1 := ortho_decomp U (α T • μ) (vpGaussianTrajectory μ U lam α σ T xT T)
  have h2 := ortho_decomp U (α T • μ) xT
  rw [hp] at h1
  simp_rw [hc] at h1
  exact sub_left_inj.mp (h1.trans h2.symm)

private lemma hasDerivAt_vpPsi {α σ : ℝ → ℝ} (αT : ℝ) {σT lam β σ' t : ℝ}
    (hlam : 0 ≤ lam) (hσt : 0 < σ t) (hσT : 0 < σT)
    (hα : HasDerivAt α (-β * α t) t) (hσ : HasDerivAt σ σ' t)
    (hprod : σ t * σ' = β * α t ^ 2) :
    HasDerivAt (fun s ↦ vpPsi (α s) (σ s) αT σT lam)
      (((β * α t ^ 2 * (1 - lam)) / (α t ^ 2 * lam + σ t ^ 2)) *
        vpPsi (α t) (σ t) αT σT lam) t := by
  have hnum_pos : 0 < σ t ^ 2 + lam * α t ^ 2 := by
    have : 0 ≤ lam * α t ^ 2 := mul_nonneg hlam (sq_nonneg _)
    nlinarith [sq_pos_of_pos hσt]
  have hden_pos : 0 < σT ^ 2 + lam * αT ^ 2 := by
    have : 0 ≤ lam * αT ^ 2 := mul_nonneg hlam (sq_nonneg _)
    nlinarith [sq_pos_of_pos hσT]
  let f : ℝ → ℝ := fun s ↦ (σ s ^ 2 + lam * α s ^ 2) / (σT ^ 2 + lam * αT ^ 2)
  have hf_deriv : HasDerivAt f
      ((2 * σ t ^ (2 - 1) * σ' + lam * (2 * α t ^ (2 - 1) * (-β * α t))) /
        (σT ^ 2 + lam * αT ^ 2)) t :=
    (((hσ.pow 2).add ((hα.pow 2).const_mul lam)).div_const _)
  have hf_pos : 0 < f t := div_pos hnum_pos hden_pos
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (f s))
      (((2 * σ t ^ (2 - 1) * σ' + lam * (2 * α t ^ (2 - 1) * (-β * α t))) /
        (σT ^ 2 + lam * αT ^ 2)) / (2 * Real.sqrt (f t))) t :=
    hf_deriv.sqrt hf_pos.ne'
  have hcongr : (fun s ↦ vpPsi (α s) (σ s) αT σT lam) = fun s ↦ Real.sqrt (f s) := by
    ext s
    rw [vpPsi_def]
  rw [hcongr]
  convert hsqrt using 1
  have hsq : Real.sqrt (f t) ^ 2 = f t := Real.sq_sqrt hf_pos.le
  have hsqrt_ne : Real.sqrt (f t) ≠ 0 := (Real.sqrt_pos.mpr hf_pos).ne'
  have hnum_ne : α t ^ 2 * lam + σ t ^ 2 ≠ 0 := by linarith
  have hden_ne : σT ^ 2 + lam * αT ^ 2 ≠ 0 := hden_pos.ne'
  rw [vpPsi_def]
  change ((β * α t ^ 2 * (1 - lam)) / (α t ^ 2 * lam + σ t ^ 2)) * Real.sqrt (f t) =
    ((2 * σ t ^ (2 - 1) * σ' + lam * (2 * α t ^ (2 - 1) * (-β * α t))) /
      (σT ^ 2 + lam * αT ^ 2)) / (2 * Real.sqrt (f t))
  have hnum_eq : 2 * σ t ^ (2 - 1) * σ' + lam * (2 * α t ^ (2 - 1) * (-β * α t)) =
      2 * β * α t ^ 2 * (1 - lam) := by
    change 2 * σ t ^ 1 * σ' + lam * (2 * α t ^ 1 * (-β * α t)) = 2 * β * α t ^ 2 * (1 - lam)
    rw [pow_one, pow_one]
    linear_combination 2 * hprod
  rw [hnum_eq]
  field_simp [hsqrt_ne, hnum_ne, hden_ne]
  rw [hsq]
  dsimp [f]
  field_simp [hden_ne]
  ring

/-- The closed-form trajectory `vpGaussianTrajectory` solves the VP-SDE probability flow ODE
`dx/dt = -β x - β s(x, t)` at time `t`. -/
theorem hasDerivAt_vpGaussianTrajectory {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} {U : Matrix ι κ ℝ} {lam : κ → ℝ}
    {α σ : ℝ → ℝ} {T : ℝ} (xT : EuclideanSpace ℝ ι) {β σ' t : ℝ}
    (hcomp : IsCompactEigendecomp S U lam) (hlam : ∀ k, 0 ≤ lam k)
    (hα : HasDerivAt α (-β * α t) t) (hσ : HasDerivAt σ σ' t)
    (hunit : ∀ s, α s ^ 2 + σ s ^ 2 = 1) (hσt : 0 < σ t) (hσT : 0 < σ T) :
    HasDerivAt (vpGaussianTrajectory μ U lam α σ T xT)
      ((-β) • vpGaussianTrajectory μ U lam α σ T xT t -
        β • vpGaussianScore μ S (α t) (σ t)
          (vpGaussianTrajectory μ U lam α σ T xT t)) t := by
  have hU := (isCompactEigendecomp_iff.mp hcomp).1
  have hprod : σ t * σ' = β * α t ^ 2 := vp_sigma_mul_deriv_eq hα hσ hunit
  have hα_term : HasDerivAt (fun s ↦ α s • μ) ((-β * α t) • μ) t := hα.smul_const μ
  have hperp_scalar : HasDerivAt (fun s ↦ σ s / σ T)
      (((β * α t ^ 2) / σ t ^ 2) * (σ t / σ T)) t := by
    convert hσ.div_const (σ T) using 1
    have hσt_ne : σ t ≠ 0 := hσt.ne'
    have hσT_ne : σ T ≠ 0 := hσT.ne'
    field_simp [hσt_ne, hσT_ne]
    linarith
  have hperp_term : HasDerivAt
      (fun s ↦ (σ s / σ T) • offManifoldProj U (α T • μ) xT)
      ((((β * α t ^ 2) / σ t ^ 2) * (σ t / σ T)) • offManifoldProj U (α T • μ) xT) t :=
    hperp_scalar.smul_const _
  have hmode_term : ∀ k ∈ (Finset.univ : Finset κ),
      HasDerivAt (fun s ↦ (vpPsi (α s) (σ s) (α T) (σ T) (lam k) *
          eigenModeCoeff U (α T • μ) xT k) • eigenColumn U k)
        ((((β * α t ^ 2 * (1 - lam k)) / (α t ^ 2 * lam k + σ t ^ 2)) *
          (vpPsi (α t) (σ t) (α T) (σ T) (lam k) *
            eigenModeCoeff U (α T • μ) xT k)) • eigenColumn U k) t := by
    intro k _
    have hpsi := hasDerivAt_vpPsi (α T) (hlam k) hσt hσT hα hσ hprod
    convert (hpsi.mul_const (eigenModeCoeff U (α T • μ) xT k)).smul_const (eigenColumn U k) using 2
    ring
  have hsum_term : HasDerivAt
      (fun s ↦ ∑ k : κ, (vpPsi (α s) (σ s) (α T) (σ T) (lam k) *
        eigenModeCoeff U (α T • μ) xT k) • eigenColumn U k)
      (∑ k : κ, (((β * α t ^ 2 * (1 - lam k)) / (α t ^ 2 * lam k + σ t ^ 2)) *
        (vpPsi (α t) (σ t) (α T) (σ T) (lam k) *
          eigenModeCoeff U (α T • μ) xT k)) • eigenColumn U k) t :=
    HasDerivAt.fun_sum hmode_term
  have htraj : vpGaussianTrajectory μ U lam α σ T xT = fun s ↦
      α s • μ + (σ s / σ T) • offManifoldProj U (α T • μ) xT +
        ∑ k : κ, (vpPsi (α s) (σ s) (α T) (σ T) (lam k) *
          eigenModeCoeff U (α T • μ) xT k) • eigenColumn U k :=
    vpGaussianTrajectory_def μ U lam α σ T xT
  have hsum_deriv : HasDerivAt (vpGaussianTrajectory μ U lam α σ T xT)
      ((-β * α t) • μ +
        (((β * α t ^ 2) / σ t ^ 2) * (σ t / σ T)) • offManifoldProj U (α T • μ) xT +
        ∑ k : κ, (((β * α t ^ 2 * (1 - lam k)) / (α t ^ 2 * lam k + σ t ^ 2)) *
          (vpPsi (α t) (σ t) (α T) (σ T) (lam k) *
            eigenModeCoeff U (α T • μ) xT k)) • eigenColumn U k) t := by
    rw [htraj]
    exact (hα_term.add hperp_term).add hsum_term
  convert hsum_deriv using 1
  rw [vp_ode_rhs_eq μ _ hcomp hlam (hunit t) hσt,
    offManifoldProj_vpGaussianTrajectory μ hU, smul_smul]
  simp_rw [eigenModeCoeff_vpGaussianTrajectory μ hU]

/-! ### Uniqueness of Solutions on `[a, b]` -/

private lemma isConst_on_Icc_of_hasDerivAt_zero {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : ℝ → G} {a b : ℝ} (hab : a < b)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f 0 t) :
    ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, f t = f s := by
  have hdiff : DifferentiableOn ℝ f (Set.Icc a b) :=
    fun t ht ↦ (hf t ht).differentiableAt.differentiableWithinAt
  have hfderiv : ∀ t ∈ Set.Icc a b, fderivWithin ℝ f (Set.Icc a b) t = 0 := by
    intro t ht
    have h1 := (hdiff t ht).hasFDerivWithinAt
    have h2 : HasFDerivWithinAt f (0 : ℝ →L[ℝ] G) (Set.Icc a b) t := by
      simpa using (hf t ht).hasFDerivAt.hasFDerivWithinAt (s := Set.Icc a b)
    exact (uniqueDiffOn_Icc hab t ht).eq h1 h2
  exact fun t ht s hs ↦
    (convex_Icc a b).is_const_of_fderivWithin_eq_zero hdiff hfderiv ht hs

private lemma inner_eigenColumn_eq_eigenModeCoeff {ι κ : Type*} [Fintype ι]
    (U : Matrix ι κ ℝ) (v : EuclideanSpace ℝ ι) (k : κ) :
    @inner ℝ (EuclideanSpace ℝ ι) _ (eigenColumn U k) v = (Uᵀ.mulVec v.ofLp) k := by
  simp [PiLp.inner_apply, eigenColumn_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Any differentiable solution `x` on `[a, b]` to the VP-SDE probability flow ODE
`dx/dt = -β(t) x - β(t) s(x, t)` with terminal condition `x(T) = xT` agrees with
`vpGaussianTrajectory` on `[a, b]`. -/
theorem vpGaussianTrajectory_unique {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} {U : Matrix ι κ ℝ} {lam : κ → ℝ}
    {α σ β : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ ι} {a b T : ℝ} {xT : EuclideanSpace ℝ ι}
    (hcomp : IsCompactEigendecomp S U lam) (hlam : ∀ k, 0 ≤ lam k)
    (hT : T ∈ Set.Icc a b) (hxT : x T = xT)
    (hode : ∀ t ∈ Set.Icc a b,
      HasDerivAt x ((-β t) • x t - (β t) • vpGaussianScore μ S (α t) (σ t) (x t)) t)
    (hα : ∀ t ∈ Set.Icc a b, HasDerivAt α (-β t * α t) t)
    (hσ : ∀ t ∈ Set.Icc a b, HasDerivAt σ (deriv σ t) t)
    (hunit : ∀ t ∈ Set.Icc a b, α t ^ 2 + σ t ^ 2 = 1)
    (hσpos : ∀ t ∈ Set.Icc a b, 0 < σ t) :
    ∀ t ∈ Set.Icc a b, x t = vpGaussianTrajectory μ U lam α σ T xT t := by
  have hU := (isCompactEigendecomp_iff.mp hcomp).1
  rcases eq_or_lt_of_le (hT.1.trans hT.2) with rfl | hab
  · intro t ht
    have htT : t = T := le_antisymm (ht.2.trans hT.1) (hT.2.trans ht.1)
    rw [htT, hxT, vpGaussianTrajectory_self μ xT hU (hσpos T hT) hlam]
  · have hprod : ∀ t ∈ Set.Icc a b, σ t * deriv σ t = β t * α t ^ 2 :=
      fun t ht ↦ vp_sigma_mul_deriv_eq_of_mem_Icc hab ht (hα t ht) (hσ t ht) hunit
    let y : ℝ → EuclideanSpace ℝ ι := fun s ↦ x s - α s • μ
    have hy_deriv : ∀ t ∈ Set.Icc a b,
        HasDerivAt y (((β t * α t ^ 2) / σ t ^ 2) • offManifoldProj U (α t • μ) (x t) +
          ∑ k : κ, (((β t * α t ^ 2 * (1 - lam k)) / (α t ^ 2 * lam k + σ t ^ 2)) *
            eigenModeCoeff U (α t • μ) (x t) k) • eigenColumn U k) t := by
      intro t ht
      convert (hode t ht).sub ((hα t ht).smul_const μ) using 1
      rw [vp_ode_rhs_eq μ (x t) hcomp hlam (hunit t ht) (hσpos t ht)]
      abel
    let Lperp : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
      ((1 : Matrix ι ι ℝ) - U * Uᵀ).toEuclideanLin.toContinuousLinearMap
    have hperp_deriv : ∀ t ∈ Set.Icc a b,
        HasDerivAt (fun s ↦ offManifoldProj U (α s • μ) (x s))
          (((β t * α t ^ 2) / σ t ^ 2) • offManifoldProj U (α t • μ) (x t)) t := by
      intro t ht
      have hc : (fun s ↦ offManifoldProj U (α s • μ) (x s)) = Lperp ∘ y :=
        funext fun s ↦ by rw [offManifoldProj_def]; rfl
      rw [hc]
      convert Lperp.hasFDerivAt.comp_hasDerivAt t (hy_deriv t ht) using 1
      have hL : ∀ v : EuclideanSpace ℝ ι,
          Lperp v = ((1 : Matrix ι ι ℝ) - U * Uᵀ).toEuclideanLin v := fun _ ↦ rfl
      rw [hL, map_add, map_smul, map_sum, projLin_offManifoldProj hU]
      simp_rw [map_smul, projLin_eigenColumn hU, smul_zero, Finset.sum_const_zero, add_zero]
    let zPerp : ℝ → EuclideanSpace ℝ ι := fun s ↦ (σ s)⁻¹ • offManifoldProj U (α s • μ) (x s)
    have hzPerp_zero : ∀ t ∈ Set.Icc a b, HasDerivAt zPerp 0 t := by
      intro t ht
      have hinv := (hσ t ht).inv (hσpos t ht).ne'
      convert hinv.smul (hperp_deriv t ht) using 1
      dsimp
      rw [smul_smul, ← add_smul]
      have hσt_ne : σ t ≠ 0 := (hσpos t ht).ne'
      have hpt := hprod t ht
      have hscalar : (σ t)⁻¹ * ((β t * α t ^ 2) / σ t ^ 2) + -(deriv σ t) / σ t ^ 2 = 0 := by
        field_simp [hσt_ne]
        linarith
      rw [hscalar, zero_smul]
    have hzPerp_const := isConst_on_Icc_of_hasDerivAt_zero hab hzPerp_zero
    have hperp_sol : ∀ t ∈ Set.Icc a b,
        offManifoldProj U (α t • μ) (x t) =
          (σ t / σ T) • offManifoldProj U (α T • μ) xT := by
      intro t ht
      have h1 := hzPerp_const t ht T hT
      dsimp [zPerp] at h1
      rw [hxT] at h1
      calc
        offManifoldProj U (α t • μ) (x t)
          = σ t • ((σ t)⁻¹ • offManifoldProj U (α t • μ) (x t)) := by
            rw [smul_smul, mul_inv_cancel₀ (hσpos t ht).ne', one_smul]
        _ = σ t • ((σ T)⁻¹ • offManifoldProj U (α T • μ) xT) := by rw [h1]
        _ = (σ t / σ T) • offManifoldProj U (α T • μ) xT := by
            rw [smul_smul, div_eq_mul_inv]
    have hcoeff_sol : ∀ k : κ, ∀ t ∈ Set.Icc a b,
        eigenModeCoeff U (α t • μ) (x t) k =
          vpPsi (α t) (σ t) (α T) (σ T) (lam k) * eigenModeCoeff U (α T • μ) xT k := by
      intro k
      let φk : EuclideanSpace ℝ ι →L[ℝ] ℝ := innerSL ℝ (eigenColumn U k)
      have hck_deriv : ∀ t ∈ Set.Icc a b,
          HasDerivAt (fun s ↦ eigenModeCoeff U (α s • μ) (x s) k)
            (((β t * α t ^ 2 * (1 - lam k)) / (α t ^ 2 * lam k + σ t ^ 2)) *
              eigenModeCoeff U (α t • μ) (x t) k) t := by
        intro t ht
        have hc : (fun s ↦ eigenModeCoeff U (α s • μ) (x s) k) = φk ∘ y := by
          ext s
          rw [eigenModeCoeff_apply, Function.comp_apply]
          exact (inner_eigenColumn_eq_eigenModeCoeff U (y s) k).symm
        rw [hc]
        convert φk.hasFDerivAt.comp_hasDerivAt t (hy_deriv t ht) using 1
        have hφ : ∀ v : EuclideanSpace ℝ ι,
            φk v = @inner ℝ (EuclideanSpace ℝ ι) _ (eigenColumn U k) v := fun _ ↦ rfl
        rw [hφ, inner_add_right, inner_smul_right, inner_sum]
        have hp0 : @inner ℝ (EuclideanSpace ℝ ι) _ (eigenColumn U k)
            (offManifoldProj U (α t • μ) (x t)) = 0 := by
          rw [inner_eigenColumn_eq_eigenModeCoeff]
          have hp : eigenModeCoeff U (α t • μ)
              (offManifoldProj U (α t • μ) (x t) + α t • μ) k = 0 :=
            eigenModeCoeff_offManifoldProj hU (α t • μ) (α t • μ) (x t) k
          simpa [eigenModeCoeff_apply] using hp
        rw [hp0, mul_zero, zero_add]
        have hcol : ∀ j : κ, @inner ℝ (EuclideanSpace ℝ ι) _ (eigenColumn U k)
            (eigenColumn U j) = if k = j then 1 else 0 := by
          intro j
          rw [inner_eigenColumn_eq_eigenModeCoeff]
          have hcj := eigenModeCoeff_eigenColumn hU (α t • μ) j k
          simpa [eigenModeCoeff_apply] using hcj
        simp_rw [inner_smul_right, hcol]
        simp
      let ψk : ℝ → ℝ := fun s ↦ vpPsi (α s) (σ s) (α T) (σ T) (lam k)
      let wk : ℝ → ℝ := fun s ↦ (ψk s)⁻¹ * eigenModeCoeff U (α s • μ) (x s) k
      have hwk_zero : ∀ t ∈ Set.Icc a b, HasDerivAt wk 0 t := by
        intro t ht
        have hψ_pos := vpPsi_pos (α t) (α T) (hlam k) (hσpos t ht) (hσpos T hT)
        have hψ_deriv := hasDerivAt_vpPsi (α T) (hlam k) (hσpos t ht) (hσpos T hT)
          (hα t ht) (hσ t ht) (hprod t ht)
        have hinv := hψ_deriv.inv hψ_pos.ne'
        convert hinv.mul (hck_deriv t ht) using 1
        have hψ_ne : ψk t ≠ 0 := hψ_pos.ne'
        change 0 = (-(_ * ψk t) / ψk t ^ 2) * eigenModeCoeff U (α t • μ) (x t) k +
          (ψk t)⁻¹ * (_ * eigenModeCoeff U (α t • μ) (x t) k)
        field_simp [hψ_ne]
        ring
      have hwk_const := isConst_on_Icc_of_hasDerivAt_zero hab hwk_zero
      intro t ht
      have h1 := hwk_const t ht T hT
      dsimp [wk, ψk] at h1
      rw [hxT, vpPsi_self (α T) (hlam k) (hσpos T hT), inv_one, one_mul] at h1
      have hψ_ne : vpPsi (α t) (σ t) (α T) (σ T) (lam k) ≠ 0 :=
        (vpPsi_pos (α t) (α T) (hlam k) (hσpos t ht) (hσpos T hT)).ne'
      calc
        eigenModeCoeff U (α t • μ) (x t) k
          = vpPsi (α t) (σ t) (α T) (σ T) (lam k) *
              ((vpPsi (α t) (σ t) (α T) (σ T) (lam k))⁻¹ *
                eigenModeCoeff U (α t • μ) (x t) k) := by
            rw [← mul_assoc, mul_inv_cancel₀ hψ_ne, one_mul]
        _ = vpPsi (α t) (σ t) (α T) (σ T) (lam k) * eigenModeCoeff U (α T • μ) xT k := by
            rw [h1]
    intro t ht
    rw [vpGaussianTrajectory_apply, ← hperp_sol t ht]
    simp_rw [← hcoeff_sol _ t ht]
    rw [add_assoc, ← ortho_decomp U (α t • μ) (x t), add_sub_cancel]

/-! ### Ideal Denoiser Trajectory -/

/-- Along the closed-form VP-SDE trajectory, the ideal denoiser
`D(x_t, σ_t) = (x_t + σ_t^2 s(x_t, t)) / α_t` equals `vpGaussianDenoiserTrajectory`. -/
theorem vpIdealDenoiser_vpGaussianTrajectory_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} {U : Matrix ι κ ℝ} {lam : κ → ℝ}
    {α σ : ℝ → ℝ} {T : ℝ} (xT : EuclideanSpace ℝ ι) {t : ℝ}
    (hcomp : IsCompactEigendecomp S U lam) (hlam : ∀ k, 0 ≤ lam k)
    (hαt : α t ≠ 0) (hσt : 0 < σ t) (hσT : 0 < σ T) :
    vpIdealDenoiser (fun x _ ↦ vpGaussianScore μ S (α t) (σ t) x) (α t) (σ t)
      (vpGaussianTrajectory μ U lam α σ T xT t) =
      vpGaussianDenoiserTrajectory μ U lam α σ T xT t := by
  have hU := (isCompactEigendecomp_iff.mp hcomp).1
  have hden : ∀ k : κ, α t ^ 2 * lam k + σ t ^ 2 ≠ 0 := by
    intro k
    have : 0 ≤ α t ^ 2 * lam k := mul_nonneg (sq_nonneg _) (hlam k)
    nlinarith [sq_pos_of_pos hσt]
  rw [vpIdealDenoiser_apply, vpGaussianDenoiserTrajectory_apply,
    vpGaussianScore_on_decomp μ _ hcomp hσt.ne' hden,
    offManifoldProj_vpGaussianTrajectory μ hU]
  simp_rw [eigenModeCoeff_vpGaussianTrajectory μ hU]
  rw [vpGaussianTrajectory_apply]
  have hσt_ne : σ t ≠ 0 := hσt.ne'
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, euclidean_sum_apply, smul_eq_mul]
  have hperp_cancel :
      (σ t / σ T) * offManifoldProj U (α T • μ) xT i +
        σ t ^ 2 * (-(1 / σ t ^ 2) * ((σ t / σ T) * offManifoldProj U (α T • μ) xT i)) = 0 := by
    field_simp [hσt_ne]
    ring
  have hlhs :
      1 / α t *
        (α t * μ i + σ t / σ T * offManifoldProj U (α T • μ) xT i +
          ∑ k : κ, vpPsi (α t) (σ t) (α T) (σ T) (lam k) *
            eigenModeCoeff U (α T • μ) xT k * eigenColumn U k i +
          σ t ^ 2 * (-(1 / σ t ^ 2) * (σ t / σ T * offManifoldProj U (α T • μ) xT i) -
            ∑ k : κ, 1 / (α t ^ 2 * lam k + σ t ^ 2) *
              (vpPsi (α t) (σ t) (α T) (σ T) (lam k) *
                eigenModeCoeff U (α T • μ) xT k) * eigenColumn U k i)) =
      (1 / α t * α t) * μ i +
        1 / α t * ((σ t / σ T) * offManifoldProj U (α T • μ) xT i +
          σ t ^ 2 * (-(1 / σ t ^ 2) * ((σ t / σ T) * offManifoldProj U (α T • μ) xT i))) +
        (1 / α t * ∑ k : κ, vpPsi (α t) (σ t) (α T) (σ T) (lam k) *
            eigenModeCoeff U (α T • μ) xT k * eigenColumn U k i -
          1 / α t * (σ t ^ 2 * ∑ k : κ, 1 / (α t ^ 2 * lam k + σ t ^ 2) *
              (vpPsi (α t) (σ t) (α T) (σ T) (lam k) *
                eigenModeCoeff U (α T • μ) xT k) * eigenColumn U k i)) := by
    ring
  rw [hlhs, hperp_cancel, mul_zero, add_zero, one_div_mul_cancel hαt, one_mul]
  congr 1
  simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hnum_pos : 0 < α t ^ 2 * lam k + σ t ^ 2 := by
    have : 0 ≤ α t ^ 2 * lam k := mul_nonneg (sq_nonneg _) (hlam k)
    nlinarith [sq_pos_of_pos hσt]
  have hden_pos : 0 < α T ^ 2 * lam k + σ T ^ 2 := by
    have : 0 ≤ α T ^ 2 * lam k := mul_nonneg (sq_nonneg _) (hlam k)
    nlinarith [sq_pos_of_pos hσT]
  have hpsi_eq : vpPsi (α t) (σ t) (α T) (σ T) (lam k) =
      Real.sqrt (α t ^ 2 * lam k + σ t ^ 2) / Real.sqrt (α T ^ 2 * lam k + σ T ^ 2) := by
    rw [vpPsi_def]
    have hc1 : σ t ^ 2 + lam k * α t ^ 2 = α t ^ 2 * lam k + σ t ^ 2 := by ring
    have hc2 : σ T ^ 2 + lam k * α T ^ 2 = α T ^ 2 * lam k + σ T ^ 2 := by ring
    rw [hc1, hc2, Real.sqrt_div hnum_pos.le]
  rw [hpsi_eq, Real.sqrt_mul hnum_pos.le]
  set r1 := Real.sqrt (α t ^ 2 * lam k + σ t ^ 2)
  set r2 := Real.sqrt (α T ^ 2 * lam k + σ T ^ 2)
  have hr1_sq : r1 ^ 2 = α t ^ 2 * lam k + σ t ^ 2 := Real.sq_sqrt hnum_pos.le
  have hr1_ne : r1 ≠ 0 := (Real.sqrt_pos.mpr hnum_pos).ne'
  have hr2_ne : r2 ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
  have hd : α t ^ 2 * lam k + σ t ^ 2 ≠ 0 := hden k
  field_simp [hαt, hd, hr1_ne, hr2_ne]
  linear_combination eigenModeCoeff U (α T • μ) xT k * eigenColumn U k i * (α t ^ 2 * lam k) *
    hr1_sq

end Papers.arxiv_2311_10892

end
