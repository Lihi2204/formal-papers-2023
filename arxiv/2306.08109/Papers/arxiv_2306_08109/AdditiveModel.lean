module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangshuo Liao, Anastasios Kyrillidis,
   "Provable Accelerated Convergence of Nesterov's Momentum for Deep ReLU Neural Networks",
   arXiv:2306.08109 (v2), https://arxiv.org/abs/2306.08109. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2306_08109.NesterovConvergence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Additive Model: Standing Assumptions, Accelerated Convergence, and ReLU Witness

Formalization of the additive linear-plus-nonlinear toy example (Section 4.1),
verification of all six standing assumptions (Lemma 12), accelerated
convergence of Nesterov's momentum (Theorem 13), partition-agnostic flat-iterate
correspondence, and a concrete `(m = 1, d = 1)` ReLU witness demonstrating joint satisfiability,
non-convexity, and non-differentiability for `arXiv:2306.08109v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_08109.additiveModelMap`, `Papers.arxiv_2306_08109.additiveMseLoss`,
  `Papers.arxiv_2306_08109.additiveModelObj`,
  `Papers.arxiv_2306_08109.hasLipschitzGrad_additiveMseLoss`,
  `Papers.arxiv_2306_08109.grad₁_additiveModelObj`,
  `Papers.arxiv_2306_08109.additiveModelObj_taylor`: additive model map, MSE loss, objective,
  first-block gradient, and exact quadratic Taylor expansion.
* `Papers.arxiv_2306_08109.additive_satisfies_assumptions`: Lemma 12 establishing all six
  partitioned optimization assumptions with `Rx = Ru = ⊤`.
* `Papers.arxiv_2306_08109.additive_nesterov_convergence_explicit`,
  `Papers.arxiv_2306_08109.additive_nesterov_convergence`,
  `Papers.arxiv_2306_08109.additive_nesterov_flat_convergence`: Theorem 13 accelerated
  convergence rate and partition-agnostic `nesterovFlatIter` formulation.
* `Papers.arxiv_2306_08109.reluVec`, `Papers.arxiv_2306_08109.reluVec_one_lipschitz`,
  `Papers.arxiv_2306_08109.exists_additive_relu_nonconvex_nonsmooth_witness`: coordinatewise
  ReLU activation and concrete non-convex, non-smooth, jointly non-vacuous `(1, 1)` witness.

## Source correspondence

Read against `alt2024-sample.tex` (`arXiv:2306.08109v2`):

* Section 4.1 (additive model MSE objective): `additiveModelMap`,
  `additiveMseLoss`, `additiveModelObj`.
* Lemma 12 (Section 4.1): `additive_satisfies_assumptions`.
* Theorem 13 (Section 4.1): `additive_nesterov_convergence`, `additive_nesterov_flat_convergence`.
* Section 4.1 (ReLU activation discussion): `reluVec`,
  `reluVec_one_lipschitz`, `exists_additive_relu_nonconvex_nonsmooth_witness`.
-/

public section

namespace Papers.arxiv_2306_08109

open Filter Metric Set
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

local notation "Euc" d:max => EuclideanSpace ℝ (Fin d)

/-! ### 1. Additive model, MSE loss, and objective -/

/-- Additive model map `h(x, u) = A₁ x + σ(A₂ u)` on `Euc m × Euc d`. -/
noncomputable def additiveModelMap {m d : ℕ} (A₁ : Matrix (Fin m) (Fin m) ℝ)
    (A₂ : Matrix (Fin m) (Fin d) ℝ) (σ : Euc m → Euc m) (p : Euc m × Euc d) : Euc m :=
  A₁.toEuclideanLin p.1 + σ (A₂.toEuclideanLin p.2)

/-- Definitional expansion of `additiveModelMap`. -/
theorem additiveModelMap_def {m d : ℕ} (A₁ : Matrix (Fin m) (Fin m) ℝ)
    (A₂ : Matrix (Fin m) (Fin d) ℝ) (σ : Euc m → Euc m) :
    additiveModelMap A₁ A₂ σ = fun p ↦ A₁.toEuclideanLin p.1 + σ (A₂.toEuclideanLin p.2) := by
  rfl

/-- Evaluation of `additiveModelMap`. -/
@[simp, grind =]
theorem additiveModelMap_apply {m d : ℕ} (A₁ : Matrix (Fin m) (Fin m) ℝ)
    (A₂ : Matrix (Fin m) (Fin d) ℝ) (σ : Euc m → Euc m) (p : Euc m × Euc d) :
    additiveModelMap A₁ A₂ σ p = A₁.toEuclideanLin p.1 + σ (A₂.toEuclideanLin p.2) := by rfl

/-- Euclidean MSE loss `g(s) = ‖s - b‖² / 2` on `Euc m`. -/
noncomputable def additiveMseLoss {m : ℕ} (b s : Euc m) : ℝ := ‖s - b‖ ^ 2 / 2

/-- Definitional expansion of `additiveMseLoss`. -/
theorem additiveMseLoss_def {m : ℕ} (b : Euc m) :
    additiveMseLoss b = fun s ↦ ‖s - b‖ ^ 2 / 2 := by rfl

/-- Evaluation of `additiveMseLoss`. -/
@[simp, grind =]
theorem additiveMseLoss_apply {m : ℕ} (b s : Euc m) :
    additiveMseLoss b s = ‖s - b‖ ^ 2 / 2 := by rfl

/-- Nonnegativity of `additiveMseLoss`. -/
theorem additiveMseLoss_nonneg {m : ℕ} (b s : Euc m) : 0 ≤ additiveMseLoss b s := by
  rw [additiveMseLoss_apply]; positivity

/-- `additiveMseLoss b` is `1`-smooth (`TauCeti.HasLipschitzGrad 1`) with global infimum `0`. -/
theorem hasLipschitzGrad_additiveMseLoss {m : ℕ} (b : Euc m) :
    TauCeti.HasLipschitzGrad 1 (additiveMseLoss b) (gradient (additiveMseLoss b)) ∧
      IsGLB (Set.range (additiveMseLoss b)) 0 := by
  have hfd : ∀ s : Euc m, HasFDerivAt (additiveMseLoss b) (innerSL ℝ (s - b)) s := fun s ↦ by
    rw [additiveMseLoss_def]
    have hhalf := (TauCeti.hasLipschitzGrad_half_norm_sq (E := Euc m)).hasFDerivAt (s - b)
    refine (hhalf.comp s ((hasFDerivAt_id s).sub_const b)).congr_fderiv ?_
    ext v; simp
  have hgrad : ∀ s : Euc m, gradient (additiveMseLoss b) s = s - b := fun s ↦ by
    have hg := grad₁_eq_of_hasFDerivAt
      (f := fun q : Euc m × Euc 0 ↦ additiveMseLoss b q.1) (u := 0) (hfd s)
    rw [grad₁_def] at hg
    exact hg
  refine ⟨TauCeti.hasLipschitzGrad_iff.mpr ⟨zero_le_one, fun s ↦ hgrad s ▸ hfd s, ?_⟩,
    ⟨fun _ ⟨s, hs⟩ ↦ hs ▸ additiveMseLoss_nonneg b s,
     fun c hc ↦ by simpa [additiveMseLoss_apply] using hc ⟨b, rfl⟩⟩⟩
  intro s₁ s₂
  rw [hgrad s₁, hgrad s₂, sub_sub_sub_cancel_right, one_mul]

/-- Additive-model MSE objective `f(x, u) = ‖A₁ x + σ(A₂ u) - b‖² / 2` (Section 4.1). -/
noncomputable def additiveModelObj {m d : ℕ} (A₁ : Matrix (Fin m) (Fin m) ℝ)
    (A₂ : Matrix (Fin m) (Fin d) ℝ) (σ : Euc m → Euc m) (b : Euc m)
    (p : Euc m × Euc d) : ℝ :=
  additiveMseLoss b (additiveModelMap A₁ A₂ σ p)

/-- Definitional expansion of `additiveModelObj`. -/
theorem additiveModelObj_def {m d : ℕ} (A₁ : Matrix (Fin m) (Fin m) ℝ)
    (A₂ : Matrix (Fin m) (Fin d) ℝ) (σ : Euc m → Euc m) (b : Euc m) :
    additiveModelObj A₁ A₂ σ b =
      fun p ↦ additiveMseLoss b (additiveModelMap A₁ A₂ σ p) := by rfl

/-- Evaluation of `additiveModelObj`. -/
@[simp, grind =]
theorem additiveModelObj_apply {m d : ℕ} (A₁ : Matrix (Fin m) (Fin m) ℝ)
    (A₂ : Matrix (Fin m) (Fin d) ℝ) (σ : Euc m → Euc m) (b : Euc m)
    (p : Euc m × Euc d) :
    additiveModelObj A₁ A₂ σ b p =
      ‖A₁.toEuclideanLin p.1 + σ (A₂.toEuclideanLin p.2) - b‖ ^ 2 / 2 := by rfl

private lemma inner_toEuclideanLin_eq_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : Euc m) (x : Euc n) :
    ⟪y, A.toEuclideanLin x⟫_ℝ = ⟪Aᵀ.toEuclideanLin y, x⟫_ℝ := by
  have hconj : Aᵀ = Aᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

/-- Exact partial Euclidean gradient `∇₁f(x, u) = A₁ᵀ (A₁ x + σ(A₂ u) - b)` of
`additiveModelObj`. -/
theorem grad₁_additiveModelObj {m d : ℕ} (A₁ : Matrix (Fin m) (Fin m) ℝ)
    (A₂ : Matrix (Fin m) (Fin d) ℝ) (σ : Euc m → Euc m) (b : Euc m)
    (x : Euc m) (u : Euc d) :
    grad₁ (additiveModelObj A₁ A₂ σ b) x u =
      A₁ᵀ.toEuclideanLin (A₁.toEuclideanLin x + σ (A₂.toEuclideanLin u) - b) := by
  let T : Euc m →L[ℝ] Euc m := LinearMap.toContinuousLinearMap A₁.toEuclideanLin
  let c : Euc m := σ (A₂.toEuclideanLin u) - b
  have hfn : (fun x' : Euc m ↦ additiveModelObj A₁ A₂ σ b (x', u)) =
      fun x' ↦ ‖T x' + c‖ ^ 2 / 2 := funext fun x' ↦ by
    rw [additiveModelObj_apply]; dsimp only [T, c]; rw [← add_sub_assoc]; rfl
  have hhalf := (TauCeti.hasLipschitzGrad_half_norm_sq (E := Euc m)).hasFDerivAt (T x + c)
  have hcomp := hhalf.comp x (T.hasFDerivAt.add_const c)
  refine grad₁_eq_of_hasFDerivAt ?_
  rw [hfn]
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, id_eq]
  have hrew : T x + c = A₁.toEuclideanLin x + σ (A₂.toEuclideanLin u) - b := by
    dsimp only [T, c]; rw [← add_sub_assoc]; rfl
  rw [hrew]
  exact inner_toEuclideanLin_eq_transpose A₁ (A₁.toEuclideanLin x + σ (A₂.toEuclideanLin u) - b) v

/-- Exact quadratic expansion of `additiveModelObj` in its first parameter block. -/
theorem additiveModelObj_taylor {m d : ℕ} (A₁ : Matrix (Fin m) (Fin m) ℝ)
    (A₂ : Matrix (Fin m) (Fin d) ℝ) (σ : Euc m → Euc m) (b : Euc m)
    (u : Euc d) (x y : Euc m) :
    additiveModelObj A₁ A₂ σ b (y, u) =
      additiveModelObj A₁ A₂ σ b (x, u) +
        ⟪grad₁ (additiveModelObj A₁ A₂ σ b) x u, y - x⟫_ℝ +
        ‖A₁.toEuclideanLin (y - x)‖ ^ 2 / 2 := by
  set r : Euc m := A₁.toEuclideanLin x + σ (A₂.toEuclideanLin u) - b
  set δ : Euc m := A₁.toEuclideanLin (y - x)
  have hsplit : A₁.toEuclideanLin y + σ (A₂.toEuclideanLin u) - b = r + δ := by
    dsimp only [r, δ]; rw [map_sub]; abel
  have hin : ⟪grad₁ (additiveModelObj A₁ A₂ σ b) x u, y - x⟫_ℝ = ⟪r, δ⟫_ℝ := by
    rw [grad₁_additiveModelObj]
    exact (inner_toEuclideanLin_eq_transpose A₁ r (y - x)).symm
  rw [additiveModelObj_apply, additiveModelObj_apply, hsplit, hin, norm_add_sq_real]
  ring

/-! ### 2. Standing assumptions for the additive model (Lemma 12) -/

private lemma pos_dim_and_nonneg_lip_of_singularValue_pos {m : ℕ}
    {A₁ : Matrix (Fin m) (Fin m) ℝ} {σ : Euc m → Euc m} {B : ℝ}
    (hσ : ∀ z₁ z₂ : Euc m, ‖σ z₁ - σ z₂‖ ≤ B * ‖z₁ - z₂‖)
    (hA₁ : 0 < A₁.singularValue (m - 1)) :
    1 ≤ m ∧ A₁.rank = m ∧ LinearMap.range A₁.toEuclideanLin = ⊤ ∧ 0 ≤ B := by
  have hlt : m - 1 < A₁.rank := (Matrix.singularValue_pos_iff A₁ (m - 1)).mp hA₁
  have hle : A₁.rank ≤ m := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin
  have hm : 1 ≤ m := by omega
  have hrank : A₁.rank = m := by omega
  have htop : LinearMap.range A₁.toEuclideanLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      ((Matrix.rank_eq_finrank_range_toEuclideanLin A₁).symm.trans
        (hrank.trans finrank_euclideanSpace_fin.symm))
  have hB : 0 ≤ B := by
    let e₀ : Euc m := EuclideanSpace.single ⟨0, hm⟩ 1
    have he₀ : ‖e₀ - 0‖ = 1 := by simp [e₀]
    have hlip := hσ e₀ 0
    rw [he₀, mul_one] at hlip
    exact (norm_nonneg _).trans hlip
  exact ⟨hm, hrank, htop, hB⟩

/-- Lemma 12 (Section 4.1): when `σ` is `B`-Lipschitz and
`0 < A₁.singularValue (m - 1)`, the additive model `additiveModelObj A₁ A₂ σ b` satisfies all
six partitioned optimization assumptions globally (`Rx = ⊤`, `Ru = ⊤`, `fStar = 0`) with
`μ = σ_min(A₁)²`, `L₁ = σ_max(A₁)²`, `L₂ = 1`, `G₁ = B σ_max(A₂)`, and
`G₂ = B σ_max(A₁) σ_max(A₂)`. -/
theorem additive_satisfies_assumptions {m d : ℕ} (A₁ : Matrix (Fin m) (Fin m) ℝ)
    (A₂ : Matrix (Fin m) (Fin d) ℝ) (σ : Euc m → Euc m) (b : Euc m) {B : ℝ}
    (hσ : ∀ z₁ z₂ : Euc m, ‖σ z₁ - σ z₂‖ ≤ B * ‖z₁ - z₂‖)
    (hA₁ : 0 < A₁.singularValue (m - 1)) (x₀ : Euc m) (u₀ : Euc d) :
    let f := additiveModelObj A₁ A₂ σ b
    let h := additiveModelMap A₁ A₂ σ
    let g := additiveMseLoss b
    IsPartialStronglyConvex f u₀ ⊤ (A₁.singularValue (m - 1) ^ 2) ∧
      IsPartialSmooth f u₀ ⊤ (A₁.spectralNorm ^ 2) ∧
      IsLossSmoothMatch f g h 1 0 ∧
      IsSecondLipschitz h x₀ ⊤ u₀ ⊤ (B * A₂.spectralNorm) ∧
      IsFirstGradSecondLipschitz f x₀ ⊤ u₀ ⊤ (B * A₁.spectralNorm * A₂.spectralNorm) ∧
      HasUniversalPartialMin f u₀ ⊤ 0 := by
  intro f h g
  obtain ⟨hm, _, htop, hB⟩ := pos_dim_and_nonneg_lip_of_singularValue_pos hσ hA₁
  have hStrong : IsPartialStronglyConvex f u₀ ⊤ (A₁.singularValue (m - 1) ^ 2) := by
    refine isPartialStronglyConvex_iff.mpr ⟨sq_pos_of_pos hA₁, fun u _ x y ↦ ?_⟩
    have hlow := Matrix.singularValue_min_mul_norm_le_norm_apply hm A₁ (y - x)
    have hsq := pow_le_pow_left₀
      (mul_nonneg (Matrix.singularValue_nonneg A₁ (m - 1)) (norm_nonneg (y - x))) hlow 2
    rw [mul_pow] at hsq
    dsimp only [f]
    rw [additiveModelObj_taylor A₁ A₂ σ b u x y]; linarith
  have hSmooth : IsPartialSmooth f u₀ ⊤ (A₁.spectralNorm ^ 2) := by
    refine isPartialSmooth_iff.mpr ⟨sq_nonneg _, fun u _ x y ↦ ?_⟩
    have hupp := Matrix.norm_toEuclideanLin_le_spectralNorm A₁ (y - x)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hupp 2
    rw [mul_pow] at hsq
    dsimp only [f]
    rw [additiveModelObj_taylor A₁ A₂ σ b u x y]; linarith
  have hUniv : HasUniversalPartialMin f u₀ ⊤ 0 :=
    hasUniversalPartialMin_of_eq_fStar
      (fun x u ↦ additiveMseLoss_nonneg b (additiveModelMap A₁ A₂ σ (x, u)))
      fun u _ ↦ by
        obtain ⟨x, hx⟩ := LinearMap.mem_range.mp (htop ▸ Submodule.mem_top :
          b - σ (A₂.toEuclideanLin u) ∈ LinearMap.range A₁.toEuclideanLin)
        refine ⟨x, ?_⟩
        dsimp only [f]
        rw [additiveModelObj_apply, hx, sub_add_cancel, sub_self, norm_zero, sq, zero_mul,
          zero_div]
  have hMse := hasLipschitzGrad_additiveMseLoss b
  have hLoss : IsLossSmoothMatch f g h 1 0 :=
    isLossSmoothMatch_iff.mpr ⟨fun _ _ ↦ by rfl, hMse.1, hMse.2, hUniv.1⟩
  have hσA₂ : ∀ u v : Euc d,
      ‖σ (A₂.toEuclideanLin u) - σ (A₂.toEuclideanLin v)‖ ≤
        B * A₂.spectralNorm * ‖u - v‖ := fun u v ↦ by
    have h1 := hσ (A₂.toEuclideanLin u) (A₂.toEuclideanLin v)
    rw [← map_sub] at h1
    have h2 :=
      mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_spectralNorm A₂ (u - v)) hB
    exact h1.trans (h2.trans_eq (by ring))
  have hLip : IsSecondLipschitz h x₀ ⊤ u₀ ⊤ (B * A₂.spectralNorm) := by
    refine isSecondLipschitz_iff.mpr ⟨mul_nonneg hB (Matrix.spectralNorm_nonneg _), ?_⟩
    intro x _ u _ v _
    dsimp only [h]
    rw [additiveModelMap_apply, additiveModelMap_apply, add_sub_add_left_eq_sub]
    exact hσA₂ u v
  have hGradLip :
      IsFirstGradSecondLipschitz f x₀ ⊤ u₀ ⊤ (B * A₁.spectralNorm * A₂.spectralNorm) := by
    refine isFirstGradSecondLipschitz_iff.mpr
      ⟨mul_nonneg (mul_nonneg hB (Matrix.spectralNorm_nonneg _)) (Matrix.spectralNorm_nonneg _),
       ?_⟩
    intro x _ u _ v _
    dsimp only [f]
    rw [grad₁_additiveModelObj, grad₁_additiveModelObj, ← map_sub]
    have hsub : (A₁.toEuclideanLin x + σ (A₂.toEuclideanLin u) - b) -
        (A₁.toEuclideanLin x + σ (A₂.toEuclideanLin v) - b) =
        σ (A₂.toEuclideanLin u) - σ (A₂.toEuclideanLin v) := by abel
    rw [hsub]
    have h1 := Matrix.norm_toEuclideanLin_le_spectralNorm A₁ᵀ
      (σ (A₂.toEuclideanLin u) - σ (A₂.toEuclideanLin v))
    rw [Matrix.spectralNorm_transpose] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left (hσA₂ u v)
      (Matrix.spectralNorm_nonneg _)).trans_eq (by ring))
  exact ⟨hStrong, hSmooth, hLoss, hLip, hGradLip, hUniv⟩

/-! ### 3. Accelerated convergence of Nesterov's momentum (Theorem 13) -/

/-- Explicit coupling constant `CTilde = 20000` for Theorem 13 (Section 4.1). -/
noncomputable def additiveConstCTilde : ℝ := 20000

/-- Definitional expansion of `additiveConstCTilde`. -/
theorem additiveConstCTilde_def : additiveConstCTilde = 20000 := by rfl

/-- Positivity of `additiveConstCTilde`. -/
theorem additiveConstCTilde_pos : 0 < additiveConstCTilde := by
  rw [additiveConstCTilde_def]; norm_num

private lemma rpow_point625_pow_four {κ : ℝ} (hκ : 1 ≤ κ) :
    (κ ^ (0.625 : ℝ)) ^ (4 : ℕ) = κ ^ 2 * Real.sqrt κ := by
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ
  rw [← Real.rpow_natCast (κ ^ (0.625 : ℝ)) 4, ← Real.rpow_mul hκ_pos.le]
  rw [show (0.625 : ℝ) * (4 : ℕ) = (2 : ℕ) + 1 / 2 by norm_num]
  rw [Real.rpow_add hκ_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]

/-- Theorem 13 (Section 4.1) with explicit universal constants `c = nesterovConstC`
and `CTilde = additiveConstCTilde`. -/
theorem additive_nesterov_convergence_explicit {m d : ℕ} (A₁ : Matrix (Fin m) (Fin m) ℝ)
    (A₂ : Matrix (Fin m) (Fin d) ℝ) (σ : Euc m → Euc m) (b : Euc m) {B : ℝ}
    (hσ : ∀ z₁ z₂ : Euc m, ‖σ z₁ - σ z₂‖ ≤ B * ‖z₁ - z₂‖)
    (hA₁ : 0 < A₁.singularValue (m - 1)) :
    let c := nesterovConstC; let CTilde := additiveConstCTilde
    let μ := A₁.singularValue (m - 1) ^ 2; let L₁ := A₁.spectralNorm ^ 2
    let κ := conditionNumber L₁ μ
    CTilde * A₂.spectralNorm * B * κ ^ (0.75 : ℝ) ≤ A₁.singularValue (m - 1) →
    let η := c / L₁; let β := nesterovBeta κ c
    ∀ (x₀ : Euc m) (u₀ : Euc d) (k : ℕ),
      let f := additiveModelObj A₁ A₂ σ b
      f (nesterovX f η β x₀ u₀ k, nesterovU f η β x₀ u₀ k) ≤
        2 * (1 - c / (4 * Real.sqrt κ)) ^ k * f (x₀, u₀) := by
  intro c CTilde μ L₁ κ hreq η β x₀ u₀ k f
  obtain ⟨hm, _, _, hB⟩ := pos_dim_and_nonneg_lip_of_singularValue_pos hσ hA₁
  obtain ⟨hStrong, hSmooth, hLoss, hLip, hGradLip, hUniv⟩ :=
    additive_satisfies_assumptions A₁ A₂ σ b hσ hA₁ x₀ u₀
  obtain ⟨_, _, hκ⟩ := hStrong.mu_le_and_one_le_conditionNumber hm hSmooth
  have hμ_pos : 0 < μ := sq_pos_of_pos hA₁
  have hc_pos : 0 < c := nesterovConstC_pos
  have hCTilde_pos : 0 < CTilde := additiveConstCTilde_pos
  have hC₁_pos : 0 < nesterovConstC₁ := nesterovConstC₁_pos
  have hC₂_pos : 0 < nesterovConstC₂ := nesterovConstC₂_pos
  have hsc_eq : Real.sqrt c = 1 / 400 := by
    dsimp only [c]
    rw [nesterovConstC_def, show (1 / 20 : ℝ) ^ 4 = (1 / 400 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ
  have hsk_ge : 1 ≤ Real.sqrt κ := Real.one_le_sqrt.mpr hκ
  have hsk_pos : 0 < Real.sqrt κ := zero_lt_one.trans_le hsk_ge
  have hβ_ge : 1 / 2 ≤ β := (nesterovBeta_bounds hκ hc_pos (by rw [hsc_eq]; norm_num)).1
  have hβ_lt : β < 1 := (nesterovBeta_bounds hκ hc_pos (by rw [hsc_eq]; norm_num)).2.1
  have h1mb_ge : 1 / (250 * Real.sqrt κ) ≤ 1 - β := by
    have h85 := one_sub_nesterovBeta_ge_8_5 hκ hc_pos (by rw [hsc_eq])
    rw [hsc_eq] at h85
    exact h85.trans_eq' (by ring)
  have h1pb_pos : 0 < 1 + β := by linarith
  have h1pb_le : 1 + β ≤ 2 := by linarith
  have hrat_ge : 1 / (500 * Real.sqrt κ) ≤ (1 - β) / (1 + β) := by
    refine (div_le_div_of_nonneg_left (by positivity) h1pb_pos h1pb_le).trans' ?_
    exact (div_le_div_of_nonneg_right h1mb_ge zero_le_two).trans_eq' (by ring)
  set G₁ : ℝ := B * A₂.spectralNorm
  set G₂ : ℝ := B * A₁.spectralNorm * A₂.spectralNorm
  have hG₁_nn : 0 ≤ G₁ := mul_nonneg hB (Matrix.spectralNorm_nonneg _)
  have hκ625_le : κ ^ (0.625 : ℝ) ≤ κ ^ (0.75 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hκ (by norm_num)
  have hlin_bd : CTilde * G₁ * κ ^ (0.625 : ℝ) ≤ A₁.singularValue (m - 1) := by
    have hmul : CTilde * G₁ * κ ^ (0.625 : ℝ) ≤ CTilde * G₁ * κ ^ (0.75 : ℝ) :=
      mul_le_mul_of_nonneg_left hκ625_le (mul_nonneg hCTilde_pos.le hG₁_nn)
    exact hmul.trans (hreq.trans_eq' (by dsimp only [G₁]; ring))
  have hpow4 : (CTilde * G₁ * κ ^ (0.625 : ℝ)) ^ (4 : ℕ) ≤ μ ^ 2 := by
    have h4 := pow_le_pow_left₀ (by positivity) hlin_bd 4
    exact h4.trans_eq (by dsimp only [μ]; ring)
  have hG₁4_core : G₁ ^ 4 * (CTilde ^ 4 * (κ ^ 2 * Real.sqrt κ)) ≤ μ ^ 2 := by
    calc G₁ ^ 4 * (CTilde ^ 4 * (κ ^ 2 * Real.sqrt κ))
        = (CTilde * G₁ * κ ^ (0.625 : ℝ)) ^ 4 := by
          rw [mul_pow, mul_pow, rpow_point625_pow_four hκ]; ring
      _ ≤ μ ^ 2 := hpow4
  have hG₁4_div : G₁ ^ 4 ≤ μ ^ 2 / (CTilde ^ 4 * (κ ^ 2 * Real.sqrt κ)) :=
    (le_div_iff₀ (by positivity)).mpr hG₁4_core
  have hC₁_bd : G₁ ^ 4 ≤
      nesterovConstC₁ * μ ^ 2 / (1 * (1 + 1) ^ 2) * ((1 - β) / (1 + β)) ^ 3 := by
    have hrat3 : (1 / (500 * Real.sqrt κ)) ^ 3 ≤ ((1 - β) / (1 + β)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hrat_ge 3
    have hconst : (nesterovConstC₁ * μ ^ 2 / (1 * (1 + 1) ^ 2)) *
        (1 / (500 * Real.sqrt κ)) ^ 3 =
        μ ^ 2 / ((5 * 10 ^ 16 : ℝ) * (κ * Real.sqrt κ)) := by
      simp only [nesterovConstC₁_def, div_pow, mul_pow, one_pow,
        show Real.sqrt κ ^ 3 = κ * Real.sqrt κ by
          rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, Real.sq_sqrt hκ_pos.le]]
      ring
    have hden : (5 * 10 ^ 16 : ℝ) * (κ * Real.sqrt κ) ≤ CTilde ^ 4 * (κ ^ 2 * Real.sqrt κ) := by
      have hk12 : κ * Real.sqrt κ ≤ κ ^ 2 * Real.sqrt κ :=
        mul_le_mul_of_nonneg_right (by nlinarith) hsk_pos.le
      have hCT : (5 * 10 ^ 16 : ℝ) ≤ CTilde ^ 4 := by
        dsimp only [CTilde]; rw [additiveConstCTilde_def]; norm_num
      exact mul_le_mul hCT hk12 (by positivity) (by positivity)
    have hdiv : μ ^ 2 / (CTilde ^ 4 * (κ ^ 2 * Real.sqrt κ)) ≤
        μ ^ 2 / ((5 * 10 ^ 16 : ℝ) * (κ * Real.sqrt κ)) :=
      div_le_div_of_nonneg_left (sq_nonneg μ) (by positivity) hden
    have hmul_rhs := mul_le_mul_of_nonneg_left hrat3
      (by positivity : 0 ≤ nesterovConstC₁ * μ ^ 2 / (1 * (1 + 1) ^ 2))
    exact hG₁4_div.trans (hdiv.trans (hconst ▸ hmul_rhs))
  have hC₂_bd : G₁ ^ 2 * G₂ ^ 2 ≤
      nesterovConstC₂ * μ ^ 3 / (1 * (1 + 1) * Real.sqrt κ) * ((1 - β) / (1 + β)) ^ 2 := by
    have hL₁_eq : L₁ = κ * μ := by
      dsimp only [κ]; rw [conditionNumber_def, div_mul_cancel₀ _ hμ_pos.ne']
    have hlhs : G₁ ^ 2 * G₂ ^ 2 = G₁ ^ 4 * (κ * μ) := by
      dsimp only [G₁, G₂]
      calc (B * A₂.spectralNorm) ^ 2 * (B * A₁.spectralNorm * A₂.spectralNorm) ^ 2
          = (B * A₂.spectralNorm) ^ 4 * L₁ := by dsimp only [L₁]; ring
        _ = (B * A₂.spectralNorm) ^ 4 * (κ * μ) := by rw [hL₁_eq]
    have hrat2 : (1 / (500 * Real.sqrt κ)) ^ 2 ≤ ((1 - β) / (1 + β)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hrat_ge 2
    have hconst : (nesterovConstC₂ * μ ^ 3 / (1 * (1 + 1) * Real.sqrt κ)) *
        (1 / (500 * Real.sqrt κ)) ^ 2 =
        μ ^ 3 / ((5 * 10 ^ 15 : ℝ) * (κ * Real.sqrt κ)) := by
      simp only [nesterovConstC₂_def, div_pow, mul_pow, one_pow, Real.sq_sqrt hκ_pos.le]
      ring
    have hG₁4_km : G₁ ^ 4 * (κ * μ) ≤ μ ^ 3 / (CTilde ^ 4 * (κ * Real.sqrt κ)) := by
      have h1 := mul_le_mul_of_nonneg_right hG₁4_div (mul_nonneg hκ_pos.le hμ_pos.le)
      refine h1.trans_eq ?_
      field_simp [hκ_pos.ne', hμ_pos.ne', hsk_pos.ne', hCTilde_pos.ne']
    have hden : (5 * 10 ^ 15 : ℝ) * (κ * Real.sqrt κ) ≤ CTilde ^ 4 * (κ * Real.sqrt κ) := by
      have hCT : (5 * 10 ^ 15 : ℝ) ≤ CTilde ^ 4 := by
        dsimp only [CTilde]; rw [additiveConstCTilde_def]; norm_num
      exact mul_le_mul_of_nonneg_right hCT (by positivity)
    have hdiv : μ ^ 3 / (CTilde ^ 4 * (κ * Real.sqrt κ)) ≤
        μ ^ 3 / ((5 * 10 ^ 15 : ℝ) * (κ * Real.sqrt κ)) :=
      div_le_div_of_nonneg_left (pow_nonneg hμ_pos.le 3) (by positivity) hden
    have hmul_rhs := mul_le_mul_of_nonneg_left hrat2
      (by positivity : 0 ≤ nesterovConstC₂ * μ ^ 3 / (1 * (1 + 1) * Real.sqrt κ))
    rw [hlhs]
    exact hG₁4_km.trans (hdiv.trans (hconst ▸ hmul_rhs))
  have hconv := nesterov_accelerated_convergence_explicit hm hStrong hSmooth hLoss hLip hGradLip
    hUniv (Or.inl (by simp)) hC₁_bd hC₂_bd le_top le_top k
  simpa only [sub_zero] using hconv.2.2.2.2

/-- Theorem 13 (Section 4.1): accelerated `O((1 - c / (4 √κ))^k)` convergence of
Nesterov's momentum for the additive model `additiveModelObj A₁ A₂ σ b` whenever `σ` is
`B`-Lipschitz and `CTilde * A₂.spectralNorm * B * κ ^ (0.75 : ℝ) ≤ A₁.singularValue (m - 1)`. -/
theorem additive_nesterov_convergence :
    ∃ c CTilde : ℝ, 0 < c ∧ 0 < CTilde ∧
      ∀ {m d : ℕ} (A₁ : Matrix (Fin m) (Fin m) ℝ) (A₂ : Matrix (Fin m) (Fin d) ℝ)
        (σ : Euc m → Euc m) (b : Euc m) {B : ℝ},
        (∀ z₁ z₂ : Euc m, ‖σ z₁ - σ z₂‖ ≤ B * ‖z₁ - z₂‖) →
        0 < A₁.singularValue (m - 1) →
        let μ := A₁.singularValue (m - 1) ^ 2
        let L₁ := A₁.spectralNorm ^ 2
        let κ := conditionNumber L₁ μ
        CTilde * A₂.spectralNorm * B * κ ^ (0.75 : ℝ) ≤ A₁.singularValue (m - 1) →
        let η := c / L₁
        let β := nesterovBeta κ c
        ∀ (x₀ : Euc m) (u₀ : Euc d) (k : ℕ),
          let f := additiveModelObj A₁ A₂ σ b
          f (nesterovX f η β x₀ u₀ k, nesterovU f η β x₀ u₀ k) ≤
            2 * (1 - c / (4 * Real.sqrt κ)) ^ k * f (x₀, u₀) :=
  ⟨nesterovConstC, additiveConstCTilde, nesterovConstC_pos, additiveConstCTilde_pos,
    fun {_ _} A₁ A₂ σ b {_} hσ hA₁ ↦ additive_nesterov_convergence_explicit A₁ A₂ σ b hσ hA₁⟩

/-- Partition-agnostic form of Theorem 13 (Section 4.1) for any differentiable
flat objective `fHat : Euc dTotal → ℝ` satisfying `IsPartitionedEquiv`: unpartitioned
Nesterov momentum `nesterovFlatIter fHat η β w₀` achieves the same accelerated rate. -/
theorem additive_nesterov_flat_convergence :
    ∃ c CTilde : ℝ, 0 < c ∧ 0 < CTilde ∧
      ∀ {m d dTotal : ℕ} (A₁ : Matrix (Fin m) (Fin m) ℝ) (A₂ : Matrix (Fin m) (Fin d) ℝ)
        (σ : Euc m → Euc m) (b : Euc m) {B : ℝ},
        (∀ z₁ z₂ : Euc m, ‖σ z₁ - σ z₂‖ ≤ B * ‖z₁ - z₂‖) →
        0 < A₁.singularValue (m - 1) →
        let μ := A₁.singularValue (m - 1) ^ 2
        let L₁ := A₁.spectralNorm ^ 2
        let κ := conditionNumber L₁ μ
        CTilde * A₂.spectralNorm * B * κ ^ (0.75 : ℝ) ≤ A₁.singularValue (m - 1) →
        let η := c / L₁
        let β := nesterovBeta κ c
        ∀ {fHat : Euc dTotal → ℝ}, Differentiable ℝ fHat →
          IsPartitionedEquiv (additiveModelObj A₁ A₂ σ b) fHat →
          ∀ (w₀ : Euc dTotal) (k : ℕ),
            fHat (nesterovFlatIter fHat η β w₀ k).1 ≤
              2 * (1 - c / (4 * Real.sqrt κ)) ^ k * fHat w₀ := by
  obtain ⟨c, CTilde, hc, hCTilde, hconv⟩ := additive_nesterov_convergence
  refine ⟨c, CTilde, hc, hCTilde,
    fun {m d dTotal} A₁ A₂ σ b {_} hσ hA₁ hreq {fHat} hDiff hPart w₀ k ↦ ?_⟩
  obtain ⟨hd, π, hf⟩ := isPartitionedEquiv_iff.mp hPart
  let f := additiveModelObj A₁ A₂ σ b
  let p₀ := (concatPermEquiv hd π w₀).ofLp
  let η := c / A₁.spectralNorm ^ 2
  let β := nesterovBeta (conditionNumber (A₁.spectralNorm ^ 2) (A₁.singularValue (m - 1) ^ 2)) c
  have hpart_k := nesterovFlatIter_partition_agnostic hd π hDiff hf η β w₀ k
  have hfst : (concatPermEquiv hd π (nesterovFlatIter fHat η β w₀ k).1).ofLp =
      (nesterovX f η β p₀.1 p₀.2 k, nesterovU f η β p₀.1 p₀.2 k) := by
    have h1 := congrArg Prod.fst hpart_k
    rw [nesterovX_def, nesterovU_def]
    exact h1.trans Prod.mk.eta.symm
  rw [hf _, hfst, hf w₀]
  exact hconv A₁ A₂ σ b hσ hA₁ hreq p₀.1 p₀.2 k

/-! ### 4. Coordinatewise ReLU and non-convex, non-smooth witness -/

/-- Coordinatewise ReLU activation `σ(z)_i = max 0 (z_i)` on `Euc m`. -/
noncomputable def reluVec {m : ℕ} (z : Euc m) : Euc m :=
  WithLp.toLp 2 fun i ↦ max 0 (z.ofLp i)

/-- Definitional expansion of `reluVec`. -/
theorem reluVec_def {m : ℕ} (z : Euc m) :
    reluVec z = WithLp.toLp 2 fun i ↦ max 0 (z.ofLp i) := by rfl

/-- Coordinate evaluation of `reluVec`. -/
@[simp, grind =]
theorem reluVec_apply {m : ℕ} (z : Euc m) (i : Fin m) :
    (reluVec z).ofLp i = max 0 (z.ofLp i) := by rfl

private lemma abs_max_zero_sub_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha, abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _

/-- `reluVec` is `1`-Lipschitz in the Euclidean norm. -/
theorem reluVec_one_lipschitz {m : ℕ} :
    ∀ z₁ z₂ : Euc m, ‖reluVec z₁ - reluVec z₂‖ ≤ 1 * ‖z₁ - z₂‖ := by
  intro z₁ z₂
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply, reluVec_apply, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_max_zero_sub_le (z₁.ofLp i) (z₂.ofLp i)) 2

private lemma spectralNorm_fin_one_const (a : ℝ) :
    (Matrix.of fun (_ _ : Fin 1) ↦ a).spectralNorm = |a| := by
  let M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ a
  have hnorm_apply : ∀ x : Euc 1, ‖M.toEuclideanLin x‖ = |a| * ‖x‖ := fun x ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg a) (norm_nonneg x))).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
      Fin.sum_univ_one]
    change ‖(M *ᵥ x.ofLp) 0‖ ^ 2 = |a| ^ 2 * ‖x.ofLp 0‖ ^ 2
    simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue, Matrix.of_apply,
      Real.norm_eq_abs, sq_abs, mul_pow]
  refine le_antisymm
    ((Matrix.spectralNorm_le_iff (abs_nonneg a)).mpr fun x ↦ (hnorm_apply x).le) ?_
  let e₀ : Euc 1 := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hle := Matrix.norm_toEuclideanLin_le_spectralNorm M e₀
  rw [hnorm_apply e₀, he₀, mul_one, mul_one] at hle
  exact hle

/-- Concrete `(m = 1, d = 1)` additive ReLU model with `A₂ ≠ 0` and `b ≠ 0` that simultaneously:
1. satisfies all hypotheses of `additive_nesterov_convergence` (hence is jointly non-vacuous and
   enjoys the `O((1 - c / (4 √κ))^k)` accelerated convergence rate),
2. is not convex on `Euc 1 × Euc 1`, and
3. is not everywhere differentiable on `WithLp 2 (Euc 1 × Euc 1)`. -/
theorem exists_additive_relu_nonconvex_nonsmooth_witness :
    let A₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let A₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / additiveConstCTilde
    let b : Euc 1 := EuclideanSpace.single 0 1
    let f := additiveModelObj A₁ A₂ reluVec b
    let μ := A₁.singularValue (1 - 1) ^ 2
    let L₁ := A₁.spectralNorm ^ 2
    let κ := conditionNumber L₁ μ
    let η := nesterovConstC / L₁
    let β := nesterovBeta κ nesterovConstC
    A₂ ≠ 0 ∧ b ≠ 0 ∧
      (∀ z₁ z₂ : Euc 1, ‖reluVec z₁ - reluVec z₂‖ ≤ 1 * ‖z₁ - z₂‖) ∧
      0 < A₁.singularValue (1 - 1) ∧
      additiveConstCTilde * A₂.spectralNorm * 1 * κ ^ (0.75 : ℝ) ≤
        A₁.singularValue (1 - 1) ∧
      (∀ (x₀ u₀ : Euc 1) (k : ℕ),
        f (nesterovX f η β x₀ u₀ k, nesterovU f η β x₀ u₀ k) ≤
          2 * (1 - nesterovConstC / (4 * Real.sqrt κ)) ^ k * f (x₀, u₀)) ∧
      ¬ ConvexOn ℝ Set.univ f ∧
      ¬ Differentiable ℝ (fun p : WithLp 2 (Euc 1 × Euc 1) ↦ f p.ofLp) := by
  intro A₁ A₂ b f μ L₁ κ η β
  have hA₁_spec : A₁.spectralNorm = 1 := by
    simpa [A₁] using (spectralNorm_fin_one_const 1).trans (by norm_num)
  have hA₁_sv : A₁.singularValue (1 - 1) = 1 := by
    rw [Nat.sub_self, Matrix.singularValue_zero_eq_spectralNorm, hA₁_spec]
  have hA₂_spec : A₂.spectralNorm = 1 / additiveConstCTilde := by
    dsimp only [A₂]
    rw [spectralNorm_fin_one_const, abs_of_pos (div_pos one_pos additiveConstCTilde_pos)]
  have hA₂_ne : A₂ ≠ 0 := fun h ↦ by
    have := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h
    simp [A₂, additiveConstCTilde_def] at this
  have hb_ne : b ≠ 0 := fun h ↦ by
    have := congrArg (fun v : Euc 1 ↦ v.ofLp 0) h
    simp [b] at this
  have hκ_eq : κ = 1 := by
    dsimp only [κ, L₁, μ]
    rw [conditionNumber_def, hA₁_spec, hA₁_sv]; norm_num
  have hreq :
      additiveConstCTilde * A₂.spectralNorm * 1 * κ ^ (0.75 : ℝ) ≤ A₁.singularValue (1 - 1) := by
    rw [hA₂_spec, hA₁_sv, hκ_eq, Real.one_rpow, mul_one, mul_one,
      mul_div_cancel₀ _ additiveConstCTilde_pos.ne']
  have hsv_pos : 0 < A₁.singularValue (1 - 1) := by rw [hA₁_sv]; exact zero_lt_one
  have hconv : ∀ (x₀ u₀ : Euc 1) (k : ℕ),
      f (nesterovX f η β x₀ u₀ k, nesterovU f η β x₀ u₀ k) ≤
        2 * (1 - nesterovConstC / (4 * Real.sqrt κ)) ^ k * f (x₀, u₀) :=
    fun x₀ u₀ k ↦ additive_nesterov_convergence_explicit A₁ A₂ reluVec b
      reluVec_one_lipschitz hsv_pos hreq x₀ u₀ k
  have hf_eval : ∀ x u : Euc 1,
      f (x, u) = (x.ofLp 0 + max 0 (u.ofLp 0 / additiveConstCTilde) - 1) ^ 2 / 2 := by
    intro x u
    dsimp only [f]
    rw [additiveModelObj_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    have h1 : (A₁.toEuclideanLin x).ofLp 0 = x.ofLp 0 := by
      change (A₁ *ᵥ x.ofLp) 0 = x.ofLp 0
      simp [A₁, Matrix.mulVec, dotProduct]
    have h2 : (A₂.toEuclideanLin u).ofLp 0 = u.ofLp 0 / additiveConstCTilde := by
      change (A₂ *ᵥ u.ofLp) 0 = u.ofLp 0 / additiveConstCTilde
      simp [A₂, Matrix.mulVec, dotProduct]; ring
    have hb0 : b.ofLp 0 = 1 := by simp [b]
    change ‖(A₁.toEuclideanLin x).ofLp 0 +
      (reluVec (A₂.toEuclideanLin u)).ofLp 0 - b.ofLp 0‖ ^ 2 / 2 = _
    rw [reluVec_apply, h1, h2, hb0, Real.norm_eq_abs, sq_abs]
  have hnonconv : ¬ ConvexOn ℝ Set.univ f := by
    intro hcv
    let p₁ : Euc 1 × Euc 1 := (0, EuclideanSpace.single 0 (-additiveConstCTilde))
    let p₂ : Euc 1 × Euc 1 := (0, EuclideanSpace.single 0 additiveConstCTilde)
    have hineq := hcv.2 (Set.mem_univ p₁) (Set.mem_univ p₂)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid : (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ = (0, 0) := by
      apply Prod.ext <;> ext i <;> fin_cases i
      · simp [p₁, p₂]
      · simp [p₁, p₂]
    rw [hmid] at hineq
    have hp₁ : f p₁ = 1 / 2 := by
      rw [hf_eval]
      have hdiv : (-additiveConstCTilde) / additiveConstCTilde = -1 := by
        field_simp [additiveConstCTilde_pos.ne']
      simp [hdiv]
    have hp₂ : f p₂ = 0 := by
      rw [hf_eval]
      have hdiv : additiveConstCTilde / additiveConstCTilde = 1 :=
        div_self additiveConstCTilde_pos.ne'
      simp [hdiv]
    have hp₀ : f (0, 0) = 1 / 2 := by
      rw [hf_eval]; simp
    rw [hp₁, hp₂, hp₀] at hineq
    simp only [smul_eq_mul] at hineq
    linarith
  have hnondiff : ¬ Differentiable ℝ (fun p : WithLp 2 (Euc 1 × Euc 1) ↦ f p.ofLp) := by
    intro hdiff
    let v₀ : WithLp 2 (Euc 1 × Euc 1) := WithLp.toLp 2 (0, EuclideanSpace.single 0 1)
    have hpath : HasDerivAt (fun t : ℝ ↦ t • v₀) v₀ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v₀
    have hcomp := (zero_smul ℝ v₀ ▸ (hdiff 0).hasFDerivAt).comp_hasDerivAt 0 hpath
    have hphi_eq : ∀ t : ℝ, f (t • v₀).ofLp =
        (max 0 (t / additiveConstCTilde) - 1) ^ 2 / 2 := fun t ↦ by
      rw [hf_eval]
      have hx0 : (t • v₀).ofLp.1.ofLp 0 = 0 := by simp [v₀]
      have hu0 : (t • v₀).ofLp.2.ofLp 0 = t := by simp [v₀]
      rw [hx0, hu0, zero_add]
    have hleft : HasDerivWithinAt (fun t : ℝ ↦ f (t • v₀).ofLp) 0 (Set.Iic 0) 0 := by
      have hconst : HasDerivWithinAt (fun _ : ℝ ↦ (1 / 2 : ℝ)) 0 (Set.Iic 0) 0 :=
        hasDerivWithinAt_const 0 (Set.Iic 0) (1 / 2 : ℝ)
      refine hconst.congr (fun t ht ↦ ?_) ?_
      · rw [hphi_eq t]
        have hle : t / additiveConstCTilde ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg ht additiveConstCTilde_pos.le
        rw [max_eq_left hle]; ring
      · rw [hphi_eq 0, zero_div, max_self]; ring
    have hright : HasDerivWithinAt (fun t : ℝ ↦ f (t • v₀).ofLp)
        (-1 / additiveConstCTilde) (Set.Ici 0) 0 := by
      let ψ : ℝ → ℝ := fun t ↦ (t / additiveConstCTilde - 1) ^ 2 / 2
      have hψ : HasDerivAt ψ (-1 / additiveConstCTilde) 0 := by
        have hlin : HasDerivAt (fun t : ℝ ↦ t / additiveConstCTilde - 1)
            (1 / additiveConstCTilde) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).div_const additiveConstCTilde).sub_const 1
        convert (hlin.pow 2).div_const 2 using 1
        simp; ring
      refine hψ.hasDerivWithinAt.congr (fun t ht ↦ ?_) ?_
      · rw [hphi_eq t]
        have hge : 0 ≤ t / additiveConstCTilde :=
          div_nonneg ht additiveConstCTilde_pos.le
        rw [max_eq_right hge]
      · rw [hphi_eq 0, zero_div, max_self]
        dsimp only [ψ]; rw [zero_div]
    have hd1 : fderiv ℝ (fun p : WithLp 2 (Euc 1 × Euc 1) ↦ f p.ofLp) ((0 : ℝ) • v₀) v₀ = 0 :=
      ContinuousLinearMap.toSpanSingleton_inj.mp
        ((uniqueDiffWithinAt_Iic 0).eq hcomp.hasDerivWithinAt.hasFDerivWithinAt
          hleft.hasFDerivWithinAt)
    have hd2 : fderiv ℝ (fun p : WithLp 2 (Euc 1 × Euc 1) ↦ f p.ofLp) ((0 : ℝ) • v₀) v₀ =
        -1 / additiveConstCTilde :=
      ContinuousLinearMap.toSpanSingleton_inj.mp
        ((uniqueDiffWithinAt_Ici 0).eq hcomp.hasDerivWithinAt.hasFDerivWithinAt
          hright.hasFDerivWithinAt)
    have h0 : (0 : ℝ) = -1 / additiveConstCTilde := hd1.symm.trans hd2
    have hneg : -1 / additiveConstCTilde < 0 := by
      rw [neg_div, neg_lt_zero]
      exact div_pos one_pos additiveConstCTilde_pos
    linarith
  exact ⟨hA₂_ne, hb_ne, reluVec_one_lipschitz, hsv_pos, hreq, hconv, hnonconv, hnondiff⟩

end Papers.arxiv_2306_08109
