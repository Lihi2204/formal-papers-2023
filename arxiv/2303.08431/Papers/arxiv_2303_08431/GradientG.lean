module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinbin Han, Meisam Razaviyayn, Renyuan Xu,
   "Policy Gradient Converges to the Globally Optimal Policy for Nearly Linear-Quadratic
   Regulators", arXiv:2303.08431 (v1), https://arxiv.org/abs/2303.08431. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2303_08431.CostDifference

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Gradient of the Residual Value Function `G_K` and Local Lipschitz Continuity

This module establishes the Fréchet differentiability of the residual value function `G_K`, the
series representation of its Riesz gradient `gradG_K`, the origin property `gradG_K ... 0 = 0`, and
the local `L_G`-Lipschitz continuity of `gradG_K` (Lemma 6.8) for the nearly linear-quadratic
regulator under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_08431.isSymm_F22_K`, `gradGStage`, `hasFDerivAt_gStage`,
  `norm_gradGStage_le`: symmetry of `F22_K`, stage gradient `gradGStage`, Fréchet derivative of
  `gStage`, and linear growth bound.
* `Papers.arxiv_2303_08431.hasFDerivAt_G_K`, `differentiable_G_K`, `gradG_K_eq_tsum`,
  `gradG_K_zero`: Fréchet differentiability and gradient series representation of `G_K`.
* `Papers.arxiv_2303_08431.spectralNorm_F21_K_le`, `norm_gradG_K_sub_le`, `norm_gradG_K_le`:
  operator norm bound on `F21_K` and local `L_G`-Lipschitz continuity of `gradG_K`.

## Source correspondence

* `arxiv.tex`, Lemma 6.8 and Equation
  `\label{eq:L}`, `arXiv:2303.08431v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2303_08431

variable {n p d : ℕ}
  {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
  {C : Matrix (Fin n) (Fin d) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
  {R : Matrix (Fin p) (Fin p) ℝ}
  {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
  {K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ}
  {ℓ ℓ' c₁ ρ₁ c₂ σ δ D₀ : ℝ}

/-! ### 1. Stage Cost Symmetry, Gradient, and Linear Growth -/

private theorem isSymm_conj_mul {m k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsSymm)
    (N : Matrix (Fin k) (Fin m) ℝ) : (Nᵀ * M * N).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hM.eq, Matrix.mul_assoc]

/-- Symmetry of the kernel-quadratic coupling matrix `F22_K` when `Q` and `R` are symmetric and
`K ∈ Omega`. -/
theorem isSymm_F22_K (hQ : Q.IsSymm) (hR : R.IsSymm) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) :
    (F22_K A B C Q R K).IsSymm := by
  rw [F22_K_def]
  exact (isSymm_conj_mul hR (k2 K)).add (isSymm_conj_mul (isSymm_P_K1 hQ hR hρ₁ hK) _)

/-- Explicit expansion of `F21_K = (F12_K)ᵀ` when `Q` and `R` are symmetric and `K ∈ Omega`. -/
theorem F21_K_eq_of_isSymm (hQ : Q.IsSymm) (hR : R.IsSymm) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) :
    F21_K A B C Q R K =
      (k2 K)ᵀ * R * k1 K + (C - B * k2 K)ᵀ * P_K1 A B Q R (k1 K) * (A - B * k1 K) := by
  have hP := isSymm_P_K1 hQ hR hρ₁ hK
  rw [F21_K_def, F12_K_def, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose, hR.eq, hP.eq, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Stage gradient vector `∇gStage(x)` of the per-step residual cost `gStage`. -/
def gradGStage {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  2 • ((F12_K A B C Q R K).toEuclideanLin (φ x) +
    (fderiv ℝ φ x).adjoint (-((k2 K)ᵀ * R).toEuclideanLin (policyAct φ K x) +
      ((C - B * k2 K)ᵀ * P_K1 A B Q R (k1 K)).toEuclideanLin (traj A B C φ K x 1)))

theorem gradGStage_def {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradGStage A B C Q R φ K x =
      2 • ((F12_K A B C Q R K).toEuclideanLin (φ x) +
        (fderiv ℝ φ x).adjoint (-((k2 K)ᵀ * R).toEuclideanLin (policyAct φ K x) +
          ((C - B * k2 K)ᵀ * P_K1 A B Q R (k1 K)).toEuclideanLin (traj A B C φ K x 1))) := by
  rfl

/-- Simplified expression for `gradGStage` in terms of `F12_K`, `F21_K`, and `F22_K`. -/
theorem gradGStage_eq (hQ : Q.IsSymm) (hR : R.IsSymm) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (x : EuclideanSpace ℝ (Fin n)) :
    gradGStage A B C Q R φ K x =
      2 • ((F12_K A B C Q R K).toEuclideanLin (φ x) +
        (fderiv ℝ φ x).adjoint
          ((F22_K A B C Q R K).toEuclideanLin (φ x) +
            (F21_K A B C Q R K).toEuclideanLin x)) := by
  rw [gradGStage_def]
  have hx1 : traj A B C φ K x 1 =
      (A - B * k1 K).toEuclideanLin x + (C - B * k2 K).toEuclideanLin (φ x) := by
    simpa only [traj_zero] using traj_succ A B C φ K x 0
  have h1 : -((k2 K)ᵀ * R).toEuclideanLin (policyAct φ K x) =
      ((k2 K)ᵀ * R * k1 K).toEuclideanLin x + ((k2 K)ᵀ * R * k2 K).toEuclideanLin (φ x) := by
    rw [policyAct_eq_neg_k1_sub_k2, map_neg, neg_neg, map_add, toEuclideanLin_mul_apply,
      toEuclideanLin_mul_apply]
  have h2 : ((C - B * k2 K)ᵀ * P_K1 A B Q R (k1 K)).toEuclideanLin (traj A B C φ K x 1) =
      ((C - B * k2 K)ᵀ * P_K1 A B Q R (k1 K) * (A - B * k1 K)).toEuclideanLin x +
        ((C - B * k2 K)ᵀ * P_K1 A B Q R (k1 K) * (C - B * k2 K)).toEuclideanLin (φ x) := by
    rw [hx1, map_add, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
  have hsum : -((k2 K)ᵀ * R).toEuclideanLin (policyAct φ K x) +
      ((C - B * k2 K)ᵀ * P_K1 A B Q R (k1 K)).toEuclideanLin (traj A B C φ K x 1) =
      (F22_K A B C Q R K).toEuclideanLin (φ x) + (F21_K A B C Q R K).toEuclideanLin x := by
    rw [h1, h2, F22_K_def, F21_K_eq_of_isSymm hQ hR hρ₁ hK, map_add, map_add,
      LinearMap.add_apply, LinearMap.add_apply]
    abel
  rw [hsum]

/-- Fréchet differentiability of the per-step residual cost `gStage`. -/
theorem hasFDerivAt_gStage (hQ : Q.IsSymm) (hR : R.IsSymm) (hFeat : FeatureAssump φ ℓ ℓ')
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (gStage A B C Q R φ K) (innerSL ℝ (gradGStage A B C Q R φ K x)) x := by
  let L22 := LinearMap.toContinuousLinearMap (F22_K A B C Q R K).toEuclideanLin
  let L12 := LinearMap.toContinuousLinearMap (F12_K A B C Q R K).toEuclideanLin
  let Tφ := fderiv ℝ φ x
  have hφx : HasFDerivAt φ Tφ x := (hFeat.differentiable x).hasFDerivAt
  have h1 : HasFDerivAt (fun y ↦ ⟪φ y, L22 (φ y)⟫_ℝ)
      ((fderivInnerCLM ℝ (φ x, L22 (φ x))).comp (Tφ.prod (L22.comp Tφ))) x :=
    hφx.inner ℝ (L22.hasFDerivAt.comp x hφx)
  have h2 : HasFDerivAt (fun y ↦ 2 * ⟪y, L12 (φ y)⟫_ℝ)
      ((2 : ℝ) • ((fderivInnerCLM ℝ (x, L12 (φ x))).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod (L12.comp Tφ)))) x :=
    ((hasFDerivAt_id x).inner ℝ (L12.hasFDerivAt.comp x hφx)).const_mul 2
  have hsum : HasFDerivAt (gStage A B C Q R φ K)
      ((fderivInnerCLM ℝ (φ x, L22 (φ x))).comp (Tφ.prod (L22.comp Tφ)) +
        (2 : ℝ) • ((fderivInnerCLM ℝ (x, L12 (φ x))).comp
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod (L12.comp Tφ)))) x := by
    rw [show gStage A B C Q R φ K = fun y ↦ ⟪φ y, L22 (φ y)⟫_ℝ + 2 * ⟪y, L12 (φ y)⟫_ℝ from
      funext (gStage_def A B C Q R φ K)]
    exact h1.add h2
  convert hsum using 1
  ext v
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    smul_apply, ContinuousLinearMap.coe_id', id_eq, fderivInnerCLM_apply, smul_eq_mul,
    innerSL_apply_apply]
  have hF22 := isSymm_F22_K hQ hR hρ₁ hK
  have ha : ⟪φ x, L22 (Tφ v)⟫_ℝ = ⟪Tφ.adjoint (L22 (φ x)), v⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left]
    have ht := inner_toEuclideanLin_transpose (F22_K A B C Q R K) (φ x) (Tφ v)
    rw [hF22.eq] at ht; exact ht.symm
  have hb : ⟪Tφ v, L22 (φ x)⟫_ℝ = ⟪Tφ.adjoint (L22 (φ x)), v⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  have hc : ⟪x, L12 (Tφ v)⟫_ℝ =
      ⟪Tφ.adjoint ((F21_K A B C Q R K).toEuclideanLin x), v⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left, F21_K_def]
    exact (real_inner_comm _ _).trans
      ((inner_toEuclideanLin_transpose (F12_K A B C Q R K) (Tφ v) x).trans
        (real_inner_comm _ _))
  have hd : ⟪v, L12 (φ x)⟫_ℝ = ⟪L12 (φ x), v⟫_ℝ := real_inner_comm _ _
  rw [gradGStage_eq hQ hR hρ₁ hK x, two_smul]
  simp only [inner_add_left, map_add]
  rw [ha, hb, hc, hd]
  dsimp [L12, L22]; ring

/-- Linear growth bound `‖gradGStage ... x‖ ≤ C_g * ‖x‖` for the stage gradient. -/
theorem norm_gradGStage_le (hQ : Q.IsSymm) (hR : R.IsSymm) (hFeat : FeatureAssump φ ℓ ℓ')
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖gradGStage A B C Q R φ K x‖ ≤
      2 * (2 * Matrix.spectralNorm (F12_K A B C Q R K) * ℓ +
        Matrix.spectralNorm (F22_K A B C Q R K) * ℓ ^ 2) * ‖x‖ := by
  rw [gradGStage_eq hQ hR hρ₁ hK x, two_smul ℕ, ← two_smul ℝ, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hφx : ‖φ x‖ ≤ ℓ * ‖x‖ := hFeat.norm_le x
  have h1 : ‖(F12_K A B C Q R K).toEuclideanLin (φ x)‖ ≤
      Matrix.spectralNorm (F12_K A B C Q R K) * ℓ * ‖x‖ :=
    (Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans <|
      (mul_le_mul_of_nonneg_left hφx (Matrix.spectralNorm_nonneg _)).trans_eq (by ring)
  have h21_sn : Matrix.spectralNorm (F21_K A B C Q R K) =
      Matrix.spectralNorm (F12_K A B C Q R K) := by
    rw [F21_K_def, Matrix.spectralNorm_transpose]
  have h2 : ‖(fderiv ℝ φ x).adjoint
      ((F22_K A B C Q R K).toEuclideanLin (φ x) + (F21_K A B C Q R K).toEuclideanLin x)‖ ≤
      (Matrix.spectralNorm (F22_K A B C Q R K) * ℓ ^ 2 +
        Matrix.spectralNorm (F12_K A B C Q R K) * ℓ) * ‖x‖ := by
    have hadj : ‖(fderiv ℝ φ x).adjoint‖ ≤ ℓ := by
      rw [LinearIsometryEquiv.norm_map]; exact hFeat.opNorm_fderiv_le x
    have h22 : ‖(F22_K A B C Q R K).toEuclideanLin (φ x)‖ ≤
        Matrix.spectralNorm (F22_K A B C Q R K) * ℓ * ‖x‖ :=
      (Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans <|
        (mul_le_mul_of_nonneg_left hφx (Matrix.spectralNorm_nonneg _)).trans_eq (by ring)
    have h21 : ‖(F21_K A B C Q R K).toEuclideanLin x‖ ≤
        Matrix.spectralNorm (F12_K A B C Q R K) * ‖x‖ := by
      rw [← h21_sn]; exact Matrix.norm_toEuclideanLin_le_spectralNorm _ _
    exact (ContinuousLinearMap.le_opNorm _ _).trans <|
      (mul_le_mul hadj ((norm_add_le _ _).trans (add_le_add h22 h21)) (norm_nonneg _)
        hFeat.pos_lip.le).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2))
    (by norm_num)).trans_eq (by ring)

/-! ### 2. Fréchet Differentiability of `G_K` and Gradient Series Formula -/

/-- Summability of the trajectory-adjoint gradient series defining `gradG_K`. -/
theorem summable_adjoint_fderiv_traj_gradGStage (hQ : Q.IsSymm) (hR : R.IsSymm)
    (hFeat : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4)
    (x : EuclideanSpace ℝ (Fin n)) :
    Summable (fun t : ℕ ↦
      (fderiv ℝ (fun y ↦ traj A B C φ K y t) x).adjoint
        (gradGStage A B C Q R φ K (traj A B C φ K x t))) := by
  let C_g := 2 * (2 * Matrix.spectralNorm (F12_K A B C Q R K) * ℓ +
    Matrix.spectralNorm (F22_K A B C Q R K) * ℓ ^ 2)
  have hCg_nn : 0 ≤ C_g := by
    have := hFeat.pos_lip.le; have := Matrix.spectralNorm_nonneg (F12_K A B C Q R K)
    have := Matrix.spectralNorm_nonneg (F22_K A B C Q R K); positivity
  let ρ := (ρ₁ + 1) / 2
  have hρ_eq : (ρ₁ + 1) / 2 = ρ := rfl
  have hρ_pos : 0 < ρ := by linarith [hρ₁.1, hρ₁.2, hρ_eq]
  have hρ_sq_lt : ρ ^ 2 < 1 := by nlinarith [hρ₁.1, hρ₁.2, hρ_eq]
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by positivity) hρ_sq_lt).mul_left
      (C_g * (2 * c₁) ^ 2 * ‖x‖)) fun t ↦ ?_
  have hJ := opNorm_fderiv_traj_init_le hFeat hc₁ hρ₁ hK hℓ x t
  have hxt := traj_norm_le hFeat hc₁ hρ₁ hK hℓ x t
  have hgs := norm_gradGStage_le hQ hR hFeat hρ₁ hK (traj A B C φ K x t)
  rw [hρ_eq] at hJ hxt
  calc ‖(fderiv ℝ (fun y ↦ traj A B C φ K y t) x).adjoint
          (gradGStage A B C Q R φ K (traj A B C φ K x t))‖
      ≤ ‖(fderiv ℝ (fun y ↦ traj A B C φ K y t) x).adjoint‖ *
          ‖gradGStage A B C Q R φ K (traj A B C φ K x t)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (2 * c₁ * ρ ^ t) * (C_g * (2 * c₁ * ρ ^ t * ‖x‖)) := by
        rw [LinearIsometryEquiv.norm_map]
        exact mul_le_mul hJ (hgs.trans (mul_le_mul_of_nonneg_left hxt hCg_nn))
          (norm_nonneg _) (by positivity)
    _ = C_g * (2 * c₁) ^ 2 * ‖x‖ * (ρ ^ 2) ^ t := by ring

/-- Fréchet differentiability of the residual value function `G_K` with explicit Riesz gradient
series. -/
theorem hasFDerivAt_G_K (hQ : Q.IsSymm) (hR : R.IsSymm) (hFeat : FeatureAssump φ ℓ ℓ')
    (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (G_K A B C Q R φ K)
      (innerSL ℝ (∑' t : ℕ,
        (fderiv ℝ (fun y ↦ traj A B C φ K y t) x).adjoint
          (gradGStage A B C Q R φ K (traj A B C φ K x t)))) x := by
  let C_g := 2 * (2 * Matrix.spectralNorm (F12_K A B C Q R K) * ℓ +
    Matrix.spectralNorm (F22_K A B C Q R K) * ℓ ^ 2)
  have hCg_nn : 0 ≤ C_g := by
    have := hFeat.pos_lip.le; have := Matrix.spectralNorm_nonneg (F12_K A B C Q R K)
    have := Matrix.spectralNorm_nonneg (F22_K A B C Q R K); positivity
  let ρ := (ρ₁ + 1) / 2
  have hρ_eq : (ρ₁ + 1) / 2 = ρ := rfl
  have hρ_sq_lt : ρ ^ 2 < 1 := by nlinarith [hρ₁.1, hρ₁.2, hρ_eq]
  let u : ℕ → ℝ := fun t ↦ C_g * (2 * c₁) ^ 2 * (‖x‖ + 1) * (ρ ^ 2) ^ t
  have hu : Summable u :=
    (summable_geometric_of_lt_one (by positivity) hρ_sq_lt).mul_left _
  let s : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 (‖x‖ + 1)
  have hderiv : ∀ (t : ℕ) (y : EuclideanSpace ℝ (Fin n)), y ∈ s →
      HasFDerivAt (fun z ↦ gStage A B C Q R φ K (traj A B C φ K z t))
        (innerSL ℝ ((fderiv ℝ (fun z ↦ traj A B C φ K z t) y).adjoint
          (gradGStage A B C Q R φ K (traj A B C φ K y t)))) y := fun t y _ ↦ by
    have hcomp := (hasFDerivAt_gStage hQ hR hFeat hρ₁ hK (traj A B C φ K y t)).comp y
      ((differentiable_traj_init A B C hFeat K t y).hasFDerivAt)
    rwa [ContinuousLinearMap.innerSL_apply_comp] at hcomp
  have hbd : ∀ (t : ℕ) (y : EuclideanSpace ℝ (Fin n)), y ∈ s →
      ‖innerSL ℝ ((fderiv ℝ (fun z ↦ traj A B C φ K z t) y).adjoint
        (gradGStage A B C Q R φ K (traj A B C φ K y t)))‖ ≤ u t := fun t y hy ↦ by
    rw [innerSL_apply_norm]
    have hy_le : ‖y‖ ≤ ‖x‖ + 1 := by
      dsimp [s] at hy; rw [Metric.mem_ball, dist_zero_right] at hy; exact hy.le
    have hJ := opNorm_fderiv_traj_init_le hFeat hc₁ hρ₁ hK hℓ y t
    have hyt := traj_norm_le hFeat hc₁ hρ₁ hK hℓ y t
    have hgs := norm_gradGStage_le hQ hR hFeat hρ₁ hK (traj A B C φ K y t)
    rw [hρ_eq] at hJ hyt
    calc ‖(fderiv ℝ (fun z ↦ traj A B C φ K z t) y).adjoint
            (gradGStage A B C Q R φ K (traj A B C φ K y t))‖
        ≤ ‖(fderiv ℝ (fun z ↦ traj A B C φ K z t) y).adjoint‖ *
            ‖gradGStage A B C Q R φ K (traj A B C φ K y t)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (2 * c₁ * ρ ^ t) * (C_g * (2 * c₁ * ρ ^ t * (‖x‖ + 1))) := by
          rw [LinearIsometryEquiv.norm_map]
          have hyt' : ‖traj A B C φ K y t‖ ≤ 2 * c₁ * ρ ^ t * (‖x‖ + 1) :=
            hyt.trans (mul_le_mul_of_nonneg_left hy_le (by have := hρ₁.1; positivity))
          exact mul_le_mul hJ (hgs.trans (mul_le_mul_of_nonneg_left hyt' hCg_nn))
            (norm_nonneg _) (by have := hρ₁.1; positivity)
      _ = u t := by dsimp [u]; ring
  have hx_mem : x ∈ s := by simp [s, Metric.mem_ball, dist_zero_right]
  have hf_tsum := hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    Metric.isPreconnected_ball hderiv hbd hx_mem (summable_gStage_traj Q R hFeat hc₁ hρ₁ hK hℓ x)
    hx_mem
  have hsum_eq : (∑' t : ℕ, innerSL ℝ ((fderiv ℝ (fun y ↦ traj A B C φ K y t) x).adjoint
        (gradGStage A B C Q R φ K (traj A B C φ K x t)))) =
      innerSL ℝ (∑' t : ℕ, (fderiv ℝ (fun y ↦ traj A B C φ K y t) x).adjoint
        (gradGStage A B C Q R φ K (traj A B C φ K x t))) :=
    ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).map_tsum
      (summable_adjoint_fderiv_traj_gradGStage hQ hR hFeat hc₁ hρ₁ hK hℓ x)).symm
  rw [← hsum_eq, show G_K A B C Q R φ K =
    fun y ↦ ∑' t : ℕ, gStage A B C Q R φ K (traj A B C φ K y t) from
    funext (G_K_def A B C Q R φ K)]
  exact hf_tsum

/-- Differentiability of `G_K` everywhere when `Q` and `R` are symmetric and `K ∈ Omega`. -/
theorem differentiable_G_K (hQ : Q.IsSymm) (hR : R.IsSymm) (hFeat : FeatureAssump φ ℓ ℓ')
    (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) :
    Differentiable ℝ (G_K A B C Q R φ K) :=
  fun x ↦ (hasFDerivAt_G_K hQ hR hFeat hc₁ hρ₁ hK hℓ x).differentiableAt

/-- Infinite-series representation of the Euclidean Riesz gradient `gradG_K`. -/
theorem gradG_K_eq_tsum (hQ : Q.IsSymm) (hR : R.IsSymm) (hFeat : FeatureAssump φ ℓ ℓ')
    (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) (x : EuclideanSpace ℝ (Fin n)) :
    gradG_K A B C Q R φ K x =
      ∑' t : ℕ, (fderiv ℝ (fun y ↦ traj A B C φ K y t) x).adjoint
        (gradGStage A B C Q R φ K (traj A B C φ K x t)) := by
  rw [gradG_K_def, (hasFDerivAt_G_K hQ hR hFeat hc₁ hρ₁ hK hℓ x).fderiv]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm_apply_eq.mpr rfl

/-- Vanishing of `gradG_K` at the origin `0`. -/
theorem gradG_K_zero (hQ : Q.IsSymm) (hR : R.IsSymm) (hFeat : FeatureAssump φ ℓ ℓ')
    (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) :
    gradG_K A B C Q R φ K 0 = 0 := by
  rw [gradG_K_eq_tsum hQ hR hFeat hc₁ hρ₁ hK hℓ 0]
  have hterm : ∀ t : ℕ, (fderiv ℝ (fun y ↦ traj A B C φ K y t) 0).adjoint
      (gradGStage A B C Q R φ K (traj A B C φ K 0 t)) = 0 := fun t ↦ by
    rw [traj_zero_init A B C hFeat.map_zero K t, gradGStage_eq hQ hR hρ₁ hK 0, hFeat.map_zero]
    simp only [map_zero, add_zero, smul_zero]
  simp_rw [hterm, tsum_zero]

/-! ### 3. Local Lipschitz Continuity of `gradG_K` (Lemma 6.8) -/

private theorem isSymm_of_posDef {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) :
    M.IsSymm := by
  simpa only [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq

private theorem spectralNorm_k1_mul_k2_le (hK_lam : K ∈ Lambda (linK A B C Q R) δ)
    (hδ : δ ≤ 1) :
    Matrix.spectralNorm (k1 K) * Matrix.spectralNorm (k2 K) ≤
      (1 / 2 : ℝ) * (1 + Gamma A B C Q R) ^ 2 := by
  have hk1 : Matrix.spectralNorm (k1 K) ≤ ‖k1 K‖ := Matrix.spectralNorm_le_frobenius_norm _
  have hk2 : Matrix.spectralNorm (k2 K) ≤ ‖k2 K‖ := Matrix.spectralNorm_le_frobenius_norm _
  have hsq : ‖K‖ ^ 2 = ‖k1 K‖ ^ 2 + ‖k2 K‖ ^ 2 := frobenius_norm_sq_eq_k1_add_k2 K
  have hK : ‖K‖ ≤ 1 + Gamma A B C Q R := norm_le_one_add_gamma_of_mem_lambda hK_lam hδ
  have h2ab : 2 * (‖k1 K‖ * ‖k2 K‖) ≤ (1 + Gamma A B C Q R) ^ 2 := by
    have hsq_le : ‖K‖ ^ 2 ≤ (1 + Gamma A B C Q R) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hK 2
    nlinarith [sq_nonneg (‖k1 K‖ - ‖k2 K‖)]
  calc Matrix.spectralNorm (k1 K) * Matrix.spectralNorm (k2 K)
      ≤ ‖k1 K‖ * ‖k2 K‖ :=
        mul_le_mul hk1 hk2 (Matrix.spectralNorm_nonneg _) (norm_nonneg _)
    _ ≤ (1 / 2 : ℝ) * (1 + Gamma A B C Q R) ^ 2 := by linarith

private theorem spectralNorm_k2_sq_le (hK_lam : K ∈ Lambda (linK A B C Q R) δ) (hδ : δ ≤ 1) :
    Matrix.spectralNorm (k2 K) ^ 2 ≤ (1 + Gamma A B C Q R) ^ 2 := by
  have hk2 : Matrix.spectralNorm (k2 K) ≤ 1 + Gamma A B C Q R :=
    (spectralNorm_k2_le K).trans <|
      (Matrix.spectralNorm_le_frobenius_norm K).trans
        (norm_le_one_add_gamma_of_mem_lambda hK_lam hδ)
  exact pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hk2 2

/-- Spectral norm upper bound on `F21_K` in `Omega ∩ Lambda(δ)`. -/
theorem spectralNorm_F21_K_le (hCost : CostAssump B Q R σ) (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hK_lam : K ∈ Lambda (linK A B C Q R) δ) (hδ : δ ≤ 1) :
    Matrix.spectralNorm (F21_K A B C Q R K) ≤
      (5 / 2 : ℝ) * c₂ * c₁ ^ 3 * (1 + Gamma A B C Q R) ^ 2 / (1 - ρ₁) := by
  let Γ := Gamma A B C Q R
  have h1m : 0 < 1 - ρ₁ := sub_pos.mpr hρ₁.2
  obtain ⟨_, hQ_pd, hR_pd, _, hR_sn, _⟩ := costAssump_iff.mp hCost
  have hk12 := spectralNorm_k1_mul_k2_le hK_lam hδ
  have hA_cl : Matrix.spectralNorm (A - B * k1 K) ≤ c₁ := by
    have h1 := spectralNorm_pow_le_of_mem_omega hc₁ hK 1
    rw [pow_one, pow_one] at h1
    exact h1.trans (mul_le_of_le_one_right (by positivity) hρ₁.2.le)
  have hC_cl : Matrix.spectralNorm (C - B * k2 K) ≤ c₂ := (mem_omega_iff.mp hK).2
  have hP := spectralNorm_P_K1_le_C_P hCost hc₁ hρ₁ hK hK_lam hδ
  have hterm1 : Matrix.spectralNorm ((k2 K)ᵀ * R * k1 K) ≤ (1 / 2 : ℝ) * (1 + Γ) ^ 2 := by
    calc Matrix.spectralNorm ((k2 K)ᵀ * R * k1 K)
        ≤ (Matrix.spectralNorm (k2 K)ᵀ * Matrix.spectralNorm R) * Matrix.spectralNorm (k1 K) :=
          (Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            (Matrix.spectralNorm_mul_le _ _) (Matrix.spectralNorm_nonneg _))
      _ = Matrix.spectralNorm R * (Matrix.spectralNorm (k1 K) * Matrix.spectralNorm (k2 K)) := by
          rw [Matrix.spectralNorm_transpose]; ring
      _ ≤ 1 * ((1 / 2 : ℝ) * (1 + Γ) ^ 2) :=
          mul_le_mul hR_sn hk12
            (mul_nonneg (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _)) zero_le_one
      _ = (1 / 2 : ℝ) * (1 + Γ) ^ 2 := one_mul _
  have hterm2 : Matrix.spectralNorm ((C - B * k2 K)ᵀ * P_K1 A B Q R (k1 K) * (A - B * k1 K)) ≤
      2 * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) := by
    calc Matrix.spectralNorm ((C - B * k2 K)ᵀ * P_K1 A B Q R (k1 K) * (A - B * k1 K))
        ≤ (Matrix.spectralNorm (C - B * k2 K)ᵀ * Matrix.spectralNorm (P_K1 A B Q R (k1 K))) *
            Matrix.spectralNorm (A - B * k1 K) :=
          (Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            (Matrix.spectralNorm_mul_le _ _) (Matrix.spectralNorm_nonneg _))
      _ ≤ (c₂ * C_P c₁ ρ₁ Γ) * c₁ := by
          rw [Matrix.spectralNorm_transpose]
          exact mul_le_mul (mul_le_mul hC_cl hP (Matrix.spectralNorm_nonneg _) (by positivity))
            hA_cl (Matrix.spectralNorm_nonneg _) (by rw [C_P_def]; positivity)
      _ = 2 * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) := by rw [C_P_def]; ring
  have h1_le : (1 / 2 : ℝ) * (1 + Γ) ^ 2 ≤
      (1 / 2 : ℝ) * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) := by
    rw [le_div_iff₀ h1m]
    have h1m_le : 1 - ρ₁ ≤ 1 := by linarith [hρ₁.1]
    have hc_ge : 1 ≤ c₂ * c₁ ^ 3 := by nlinarith [pow_le_pow_left₀ zero_le_one hc₁ 3]
    nlinarith [sq_nonneg (1 + Γ)]
  rw [F21_K_eq_of_isSymm (isSymm_of_posDef hQ_pd) (isSymm_of_posDef hR_pd) hρ₁ hK]
  exact (Matrix.spectralNorm_add_le _ _).trans <|
    (add_le_add hterm1 hterm2).trans (by
      calc (1 / 2 : ℝ) * (1 + Γ) ^ 2 + 2 * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁)
          ≤ (1 / 2 : ℝ) * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) +
              2 * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) := add_le_add h1_le le_rfl
        _ = (5 / 2 : ℝ) * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) := by ring)

/-- Spectral norm upper bound on `F12_K` in `Omega ∩ Lambda(δ)`. -/
theorem spectralNorm_F12_K_le (hCost : CostAssump B Q R σ) (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hK_lam : K ∈ Lambda (linK A B C Q R) δ) (hδ : δ ≤ 1) :
    Matrix.spectralNorm (F12_K A B C Q R K) ≤
      (5 / 2 : ℝ) * c₂ * c₁ ^ 3 * (1 + Gamma A B C Q R) ^ 2 / (1 - ρ₁) := by
  simpa only [F21_K_def, Matrix.spectralNorm_transpose] using
    spectralNorm_F21_K_le hCost hc₁ hc₂ hρ₁ hK hK_lam hδ

private theorem lip_le_quarter (hFeat : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) :
    ℓ ≤ 1 / 4 := by
  have h1 : 1 ≤ c₁ * c₂ := by nlinarith
  have h2 : ℓ ≤ c₁ * c₂ * ℓ := le_mul_of_one_le_left hFeat.pos_lip.le h1
  linarith [hρ₁.1]

private theorem norm_k2_R_policyAct_sub_le (hCost : CostAssump B Q R σ)
    (hFeat : FeatureAssump φ ℓ ℓ') (hK_lam : K ∈ Lambda (linK A B C Q R) δ) (hδ : δ ≤ 1)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ‖-((k2 K)ᵀ * R).toEuclideanLin (policyAct φ K u) -
        (-((k2 K)ᵀ * R).toEuclideanLin (policyAct φ K v))‖ ≤
      (1 / 2 + ℓ) * (1 + Gamma A B C Q R) ^ 2 * ‖u - v‖ := by
  obtain ⟨_, _, _, _, hR_sn, _⟩ := costAssump_iff.mp hCost
  have hdiff : -((k2 K)ᵀ * R).toEuclideanLin (policyAct φ K u) -
      (-((k2 K)ᵀ * R).toEuclideanLin (policyAct φ K v)) =
      ((k2 K)ᵀ * R).toEuclideanLin
        ((k1 K).toEuclideanLin (u - v) + (k2 K).toEuclideanLin (φ u - φ v)) := by
    rw [policyAct_eq_neg_k1_sub_k2, policyAct_eq_neg_k1_sub_k2, map_neg, map_neg, neg_neg,
      neg_neg, ← map_sub, add_sub_add_comm, ← map_sub, ← map_sub]
  rw [hdiff]
  have hM : Matrix.spectralNorm ((k2 K)ᵀ * R) ≤ Matrix.spectralNorm (k2 K) :=
    (Matrix.spectralNorm_mul_le _ _).trans <| by
      rw [Matrix.spectralNorm_transpose]
      exact mul_le_of_le_one_right (Matrix.spectralNorm_nonneg _) hR_sn
  have harg : ‖(k1 K).toEuclideanLin (u - v) + (k2 K).toEuclideanLin (φ u - φ v)‖ ≤
      (Matrix.spectralNorm (k1 K) + ℓ * Matrix.spectralNorm (k2 K)) * ‖u - v‖ := by
    have h1 := Matrix.norm_toEuclideanLin_le_spectralNorm (k1 K) (u - v)
    have h2 : ‖(k2 K).toEuclideanLin (φ u - φ v)‖ ≤
        ℓ * Matrix.spectralNorm (k2 K) * ‖u - v‖ :=
      (Matrix.norm_toEuclideanLin_le_spectralNorm (k2 K) (φ u - φ v)).trans
        ((mul_le_mul_of_nonneg_left (hFeat.lip u v) (Matrix.spectralNorm_nonneg _)).trans_eq
          (by ring))
    exact (norm_add_le _ _).trans (by linarith)
  have hk12 := spectralNorm_k1_mul_k2_le hK_lam hδ
  have hk22 := spectralNorm_k2_sq_le hK_lam hδ
  have hcoeff : Matrix.spectralNorm (k2 K) *
      (Matrix.spectralNorm (k1 K) + ℓ * Matrix.spectralNorm (k2 K)) ≤
      (1 / 2 + ℓ) * (1 + Gamma A B C Q R) ^ 2 := by
    have hℓ_nn := hFeat.pos_lip.le
    calc Matrix.spectralNorm (k2 K) *
          (Matrix.spectralNorm (k1 K) + ℓ * Matrix.spectralNorm (k2 K))
        = Matrix.spectralNorm (k1 K) * Matrix.spectralNorm (k2 K) +
            ℓ * Matrix.spectralNorm (k2 K) ^ 2 := by ring
      _ ≤ (1 / 2 : ℝ) * (1 + Gamma A B C Q R) ^ 2 + ℓ * (1 + Gamma A B C Q R) ^ 2 :=
          add_le_add hk12 (mul_le_mul_of_nonneg_left hk22 hℓ_nn)
      _ = (1 / 2 + ℓ) * (1 + Gamma A B C Q R) ^ 2 := by ring
  calc ‖((k2 K)ᵀ * R).toEuclideanLin
          ((k1 K).toEuclideanLin (u - v) + (k2 K).toEuclideanLin (φ u - φ v))‖
      ≤ Matrix.spectralNorm ((k2 K)ᵀ * R) *
          ‖(k1 K).toEuclideanLin (u - v) + (k2 K).toEuclideanLin (φ u - φ v)‖ :=
        Matrix.norm_toEuclideanLin_le_spectralNorm _ _
    _ ≤ Matrix.spectralNorm (k2 K) *
          ((Matrix.spectralNorm (k1 K) + ℓ * Matrix.spectralNorm (k2 K)) * ‖u - v‖) :=
        mul_le_mul hM harg (norm_nonneg _) (Matrix.spectralNorm_nonneg _)
    _ ≤ (1 / 2 + ℓ) * (1 + Gamma A B C Q R) ^ 2 * ‖u - v‖ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)

private theorem norm_gradGStage_traj_sub_le (hCost : CostAssump B Q R σ)
    (hFeat : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hK_lam : K ∈ Lambda (linK A B C Q R) δ) (hδ : δ ≤ 1) (hD₀ : 0 < D₀)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) {x x' : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ ≤ (c₁ + c₂) * (2 * c₁) * D₀) (hx' : ‖x'‖ ≤ (c₁ + c₂) * (2 * c₁) * D₀) (t : ℕ) :
    ‖gradGStage A B C Q R φ K (traj A B C φ K x t) -
        gradGStage A B C Q R φ K (traj A B C φ K x' t)‖ ≤
      2 * (5 * ℓ * c₂ * c₁ ^ 4 * (1 + Gamma A B C Q R) ^ 2 / (1 - ρ₁) +
        2 * (ℓ + (c₁ + c₂) * (2 * c₁) ^ 2 * D₀ * ℓ') * (1 + Gamma A B C Q R) ^ 2 * c₁ +
        4 * c₂ * c₁ ^ 3 * (1 + Gamma A B C Q R) ^ 2 / (1 - ρ₁) *
          (ℓ + (c₁ + c₂) * (2 * c₁) ^ 2 * D₀ * ℓ')) * ‖x - x'‖ := by
  let Γ := Gamma A B C Q R; let c := 2 * c₁; let ρ := (ρ₁ + 1) / 2
  let D := (c₁ + c₂) * c ^ 2 * D₀
  let xt := traj A B C φ K x t; let xt' := traj A B C φ K x' t
  let xt1 := traj A B C φ K x (t + 1); let xt1' := traj A B C φ K x' (t + 1)
  have h1m : 0 < 1 - ρ₁ := sub_pos.mpr hρ₁.2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [hρ₁.1]
  have hρ_lt1 : ρ < 1 := by dsimp [ρ]; linarith [hρ₁.2]
  have hρ_pow : ∀ k : ℕ, ρ ^ k ≤ 1 := fun k ↦ pow_le_one₀ hρ_pos.le hρ_lt1.le
  have hℓ_q : ℓ ≤ 1 / 4 := lip_le_quarter hFeat hc₁ hc₂ hρ₁ hℓ
  have hxt_diff : ‖xt - xt'‖ ≤ c * ‖x - x'‖ :=
    (traj_sub_norm_le hFeat hc₁ hρ₁ hK hℓ x x' t).trans <|
      mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) (hρ_pow t)) (norm_nonneg _)
  have hxt1_diff : ‖xt1 - xt1'‖ ≤ c * ‖x - x'‖ :=
    (traj_sub_norm_le hFeat hc₁ hρ₁ hK hℓ x x' (t + 1)).trans <|
      mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) (hρ_pow (t + 1))) (norm_nonneg _)
  have hxt_bd : ‖xt‖ ≤ D :=
    (traj_norm_le hFeat hc₁ hρ₁ hK hℓ x t).trans <|
      (mul_le_mul (mul_le_of_le_one_right (by positivity) (hρ_pow t)) hx (norm_nonneg _)
        (by positivity)).trans_eq (by dsimp [D, c]; ring)
  have hxt1'_bd : ‖xt1'‖ ≤ D :=
    (traj_norm_le hFeat hc₁ hρ₁ hK hℓ x' (t + 1)).trans <|
      (mul_le_mul (mul_le_of_le_one_right (by positivity) (hρ_pow (t + 1))) hx' (norm_nonneg _)
        (by positivity)).trans_eq (by dsimp [D, c]; ring)
  let M12 := F12_K A B C Q R K
  let M2 := -((k2 K)ᵀ * R).toEuclideanLin (policyAct φ K xt)
  let M2' := -((k2 K)ᵀ * R).toEuclideanLin (policyAct φ K xt')
  let MC := (C - B * k2 K)ᵀ * P_K1 A B Q R (k1 K)
  have h1 : ‖M12.toEuclideanLin (φ xt) - M12.toEuclideanLin (φ xt')‖ ≤
      5 * ℓ * c₂ * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁) * ‖x - x'‖ := by
    rw [← map_sub]
    calc ‖M12.toEuclideanLin (φ xt - φ xt')‖
        ≤ Matrix.spectralNorm M12 * ‖φ xt - φ xt'‖ :=
          Matrix.norm_toEuclideanLin_le_spectralNorm _ _
      _ ≤ ((5 / 2 : ℝ) * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁)) * (ℓ * (c * ‖x - x'‖)) :=
          mul_le_mul (spectralNorm_F12_K_le hCost hc₁ hc₂ hρ₁ hK hK_lam hδ)
            ((hFeat.lip xt xt').trans (mul_le_mul_of_nonneg_left hxt_diff hFeat.pos_lip.le))
            (norm_nonneg _) (by positivity)
      _ = 5 * ℓ * c₂ * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁) * ‖x - x'‖ := by dsimp [c]; ring
  have hM2 : ‖M2‖ ≤ (1 / 2 + ℓ) * (1 + Γ) ^ 2 * D := by
    have h0 : -((k2 K)ᵀ * R).toEuclideanLin (policyAct φ K 0) = 0 := by
      rw [policyAct_eq_neg_k1_sub_k2, map_zero, hFeat.map_zero, map_zero, add_zero, neg_zero,
        map_zero, neg_zero]
    have hm := norm_k2_R_policyAct_sub_le hCost hFeat hK_lam hδ xt 0
    rw [h0, sub_zero, sub_zero] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hxt_bd (by have := hFeat.pos_lip.le; positivity))
  have hadj_xt : ‖(fderiv ℝ φ xt).adjoint‖ ≤ ℓ := by
    rw [LinearIsometryEquiv.norm_map]; exact hFeat.opNorm_fderiv_le xt
  have hadj_xt' : ‖(fderiv ℝ φ xt').adjoint‖ ≤ ℓ := by
    rw [LinearIsometryEquiv.norm_map]; exact hFeat.opNorm_fderiv_le xt'
  have hadj_diff : ‖(fderiv ℝ φ xt).adjoint - (fderiv ℝ φ xt').adjoint‖ ≤ ℓ' * c * ‖x - x'‖ := by
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    exact (hFeat.gradLip xt xt').trans
      ((mul_le_mul_of_nonneg_left hxt_diff hFeat.pos_gradLip.le).trans_eq (by ring))
  have h2 : ‖(fderiv ℝ φ xt).adjoint M2 - (fderiv ℝ φ xt').adjoint M2'‖ ≤
      2 * (ℓ + D * ℓ') * (1 + Γ) ^ 2 * c₁ * ‖x - x'‖ := by
    rw [show (fderiv ℝ φ xt).adjoint M2 - (fderiv ℝ φ xt').adjoint M2' =
        (fderiv ℝ φ xt').adjoint (M2 - M2') +
          ((fderiv ℝ φ xt).adjoint - (fderiv ℝ φ xt').adjoint) M2
        by simp only [map_sub, sub_apply]; abel]
    have h2a : ‖(fderiv ℝ φ xt').adjoint (M2 - M2')‖ ≤
        ℓ * ((1 / 2 + ℓ) * (1 + Γ) ^ 2 * (c * ‖x - x'‖)) := by
      have hm := (norm_k2_R_policyAct_sub_le hCost hFeat hK_lam hδ xt xt').trans
        (mul_le_mul_of_nonneg_left hxt_diff (by have := hFeat.pos_lip.le; positivity))
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hadj_xt' hm (norm_nonneg _) hFeat.pos_lip.le)
    have h2b : ‖((fderiv ℝ φ xt).adjoint - (fderiv ℝ φ xt').adjoint) M2‖ ≤
        ℓ' * c * ‖x - x'‖ * ((1 / 2 + ℓ) * (1 + Γ) ^ 2 * D) :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hadj_diff hM2 (norm_nonneg _) (by have := hFeat.pos_gradLip.le; positivity))
    have hhalf : 1 / 2 + ℓ ≤ 1 := by linarith
    calc ‖(fderiv ℝ φ xt').adjoint (M2 - M2') +
            ((fderiv ℝ φ xt).adjoint - (fderiv ℝ φ xt').adjoint) M2‖
        ≤ ℓ * ((1 / 2 + ℓ) * (1 + Γ) ^ 2 * (c * ‖x - x'‖)) +
            ℓ' * c * ‖x - x'‖ * ((1 / 2 + ℓ) * (1 + Γ) ^ 2 * D) :=
          (norm_add_le _ _).trans (add_le_add h2a h2b)
      _ = (1 / 2 + ℓ) * ((ℓ + D * ℓ') * (1 + Γ) ^ 2 * c * ‖x - x'‖) := by ring
      _ ≤ 1 * ((ℓ + D * ℓ') * (1 + Γ) ^ 2 * c * ‖x - x'‖) :=
          mul_le_mul_of_nonneg_right hhalf
            (by have := hFeat.pos_lip.le; have := hFeat.pos_gradLip.le; positivity)
      _ = 2 * (ℓ + D * ℓ') * (1 + Γ) ^ 2 * c₁ * ‖x - x'‖ := by dsimp [c]; ring
  have hMC : Matrix.spectralNorm MC ≤ 2 * c₂ * c₁ ^ 2 * (1 + Γ) ^ 2 / (1 - ρ₁) := by
    calc Matrix.spectralNorm MC
        ≤ Matrix.spectralNorm (C - B * k2 K)ᵀ *
            Matrix.spectralNorm (P_K1 A B Q R (k1 K)) := Matrix.spectralNorm_mul_le _ _
      _ ≤ c₂ * C_P c₁ ρ₁ Γ := by
          rw [Matrix.spectralNorm_transpose]
          exact mul_le_mul (mem_omega_iff.mp hK).2
            (spectralNorm_P_K1_le_C_P hCost hc₁ hρ₁ hK hK_lam hδ)
            (Matrix.spectralNorm_nonneg _) (by positivity)
      _ = 2 * c₂ * c₁ ^ 2 * (1 + Γ) ^ 2 / (1 - ρ₁) := by rw [C_P_def]; ring
  have htraj1 : traj A B C φ K xt 1 = xt1 := by dsimp [xt, xt1]; rw [← traj_add, Nat.add_comm 1 t]
  have htraj1' : traj A B C φ K xt' 1 = xt1' := by
    dsimp [xt', xt1']; rw [← traj_add, Nat.add_comm 1 t]
  have h3 : ‖(fderiv ℝ φ xt).adjoint (MC.toEuclideanLin (traj A B C φ K xt 1)) -
        (fderiv ℝ φ xt').adjoint (MC.toEuclideanLin (traj A B C φ K xt' 1))‖ ≤
      4 * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) * (ℓ + D * ℓ') * ‖x - x'‖ := by
    rw [htraj1, htraj1', show (fderiv ℝ φ xt).adjoint (MC.toEuclideanLin xt1) -
        (fderiv ℝ φ xt').adjoint (MC.toEuclideanLin xt1') =
        (fderiv ℝ φ xt).adjoint (MC.toEuclideanLin (xt1 - xt1')) +
          ((fderiv ℝ φ xt).adjoint - (fderiv ℝ φ xt').adjoint) (MC.toEuclideanLin xt1') by
      simp only [map_sub, sub_apply]; abel]
    have h3a : ‖(fderiv ℝ φ xt).adjoint (MC.toEuclideanLin (xt1 - xt1'))‖ ≤
        ℓ * ((2 * c₂ * c₁ ^ 2 * (1 + Γ) ^ 2 / (1 - ρ₁)) * (c * ‖x - x'‖)) :=
      (ContinuousLinearMap.le_opNorm _ _).trans <|
        mul_le_mul hadj_xt ((Matrix.norm_toEuclideanLin_le_spectralNorm MC _).trans
          (mul_le_mul hMC hxt1_diff (norm_nonneg _) (by positivity)))
          (norm_nonneg _) hFeat.pos_lip.le
    have h3b : ‖((fderiv ℝ φ xt).adjoint - (fderiv ℝ φ xt').adjoint)
          (MC.toEuclideanLin xt1')‖ ≤
        (ℓ' * c * ‖x - x'‖) * ((2 * c₂ * c₁ ^ 2 * (1 + Γ) ^ 2 / (1 - ρ₁)) * D) :=
      (ContinuousLinearMap.le_opNorm _ _).trans <|
        mul_le_mul hadj_diff ((Matrix.norm_toEuclideanLin_le_spectralNorm MC _).trans
          (mul_le_mul hMC hxt1'_bd (norm_nonneg _) (by positivity)))
          (norm_nonneg _) (by have := hFeat.pos_gradLip.le; positivity)
    exact ((norm_add_le _ _).trans (add_le_add h3a h3b)).trans_eq (by dsimp [c]; ring)
  rw [gradGStage_def, gradGStage_def, ← smul_sub, two_smul ℕ, ← two_smul ℝ, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hsub_eq : (M12.toEuclideanLin (φ xt) + (fderiv ℝ φ xt).adjoint (M2 + MC.toEuclideanLin
        (traj A B C φ K xt 1))) -
      (M12.toEuclideanLin (φ xt') + (fderiv ℝ φ xt').adjoint (M2' + MC.toEuclideanLin
        (traj A B C φ K xt' 1))) =
      (M12.toEuclideanLin (φ xt) - M12.toEuclideanLin (φ xt')) +
        (((fderiv ℝ φ xt).adjoint M2 - (fderiv ℝ φ xt').adjoint M2') +
          ((fderiv ℝ φ xt).adjoint (MC.toEuclideanLin (traj A B C φ K xt 1)) -
            (fderiv ℝ φ xt').adjoint (MC.toEuclideanLin (traj A B C φ K xt' 1)))) := by
    simp only [map_add]; abel
  dsimp only [M12, MC] at hsub_eq
  rw [hsub_eq]
  have h123 : ‖(M12.toEuclideanLin (φ xt) - M12.toEuclideanLin (φ xt')) +
      (((fderiv ℝ φ xt).adjoint M2 - (fderiv ℝ φ xt').adjoint M2') +
        ((fderiv ℝ φ xt).adjoint (MC.toEuclideanLin (traj A B C φ K xt 1)) -
          (fderiv ℝ φ xt').adjoint (MC.toEuclideanLin (traj A B C φ K xt' 1))))‖ ≤
      (5 * ℓ * c₂ * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁) +
        2 * (ℓ + D * ℓ') * (1 + Γ) ^ 2 * c₁ +
        4 * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) * (ℓ + D * ℓ')) * ‖x - x'‖ := by
    calc ‖(M12.toEuclideanLin (φ xt) - M12.toEuclideanLin (φ xt')) +
            (((fderiv ℝ φ xt).adjoint M2 - (fderiv ℝ φ xt').adjoint M2') +
              ((fderiv ℝ φ xt).adjoint (MC.toEuclideanLin (traj A B C φ K xt 1)) -
                (fderiv ℝ φ xt').adjoint (MC.toEuclideanLin (traj A B C φ K xt' 1))))‖
        ≤ ‖M12.toEuclideanLin (φ xt) - M12.toEuclideanLin (φ xt')‖ +
            (‖(fderiv ℝ φ xt).adjoint M2 - (fderiv ℝ φ xt').adjoint M2'‖ +
              ‖(fderiv ℝ φ xt).adjoint (MC.toEuclideanLin (traj A B C φ K xt 1)) -
                (fderiv ℝ φ xt').adjoint (MC.toEuclideanLin (traj A B C φ K xt' 1))‖) :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ ≤ 5 * ℓ * c₂ * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁) * ‖x - x'‖ +
            (2 * (ℓ + D * ℓ') * (1 + Γ) ^ 2 * c₁ * ‖x - x'‖ +
              4 * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) * (ℓ + D * ℓ') * ‖x - x'‖) :=
          add_le_add h1 (add_le_add h2 h3)
      _ = (5 * ℓ * c₂ * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁) +
            2 * (ℓ + D * ℓ') * (1 + Γ) ^ 2 * c₁ +
            4 * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) * (ℓ + D * ℓ')) * ‖x - x'‖ := by ring
  exact (mul_le_mul_of_nonneg_left h123 (by norm_num)).trans_eq (by dsimp [Γ, D, c]; ring)

private theorem norm_gradGStage_traj_le (hCost : CostAssump B Q R σ) (hFeat : FeatureAssump φ ℓ ℓ')
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hK_lam : K ∈ Lambda (linK A B C Q R) δ) (hδ : δ ≤ 1)
    (hD₀ : 0 < D₀) (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) {x' : EuclideanSpace ℝ (Fin n)}
    (hx' : ‖x'‖ ≤ (c₁ + c₂) * (2 * c₁) * D₀) (t : ℕ) :
    ‖gradGStage A B C Q R φ K (traj A B C φ K x' t)‖ ≤
      2 * (21 / 4 : ℝ) * ℓ * ((c₁ + c₂) * (2 * c₁) ^ 2 * D₀) * c₂ * c₁ ^ 3 *
        (1 + Gamma A B C Q R) ^ 2 / (1 - ρ₁) * ((ρ₁ + 1) / 2) ^ t := by
  let Γ := Gamma A B C Q R; let c := 2 * c₁; let ρ := (ρ₁ + 1) / 2
  let D := (c₁ + c₂) * c ^ 2 * D₀
  let xt' := traj A B C φ K x' t; let xt1' := traj A B C φ K x' (t + 1)
  have h1m : 0 < 1 - ρ₁ := sub_pos.mpr hρ₁.2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [hρ₁.1]
  have hρ_lt1 : ρ < 1 := by dsimp [ρ]; linarith [hρ₁.2]
  have hℓ_q : ℓ ≤ 1 / 4 := lip_le_quarter hFeat hc₁ hc₂ hρ₁ hℓ
  have hxt' : ‖xt'‖ ≤ D * ρ ^ t :=
    (traj_norm_le hFeat hc₁ hρ₁ hK hℓ x' t).trans
      ((mul_le_mul_of_nonneg_left hx' (by positivity)).trans_eq (by dsimp [D, c, ρ]; ring))
  have hxt1' : ‖xt1'‖ ≤ D * ρ ^ t := by
    have hp : ρ ^ (t + 1) ≤ ρ ^ t := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hρ_pos.le t) hρ_lt1.le
    calc ‖xt1'‖ ≤ 2 * c₁ * ρ ^ (t + 1) * ‖x'‖ := traj_norm_le hFeat hc₁ hρ₁ hK hℓ x' (t + 1)
      _ ≤ 2 * c₁ * ρ ^ t * ((c₁ + c₂) * (2 * c₁) * D₀) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) hx' (norm_nonneg _)
            (by positivity)
      _ = D * ρ ^ t := by dsimp [D, c]; ring
  have h1 : ‖(F12_K A B C Q R K).toEuclideanLin (φ xt')‖ ≤
      (5 / 2 : ℝ) * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) * (ℓ * D * ρ ^ t) :=
    (Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans <|
      mul_le_mul (spectralNorm_F12_K_le hCost hc₁ hc₂ hρ₁ hK hK_lam hδ)
        ((hFeat.norm_le xt').trans ((mul_le_mul_of_nonneg_left hxt' hFeat.pos_lip.le).trans_eq
          (by ring))) (norm_nonneg _) (by positivity)
  have hadj : ‖(fderiv ℝ φ xt').adjoint‖ ≤ ℓ := by
    rw [LinearIsometryEquiv.norm_map]; exact hFeat.opNorm_fderiv_le xt'
  have h2 : ‖(fderiv ℝ φ xt').adjoint (-((k2 K)ᵀ * R).toEuclideanLin (policyAct φ K xt'))‖ ≤
      (3 / 4 : ℝ) * ℓ * D * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) * ρ ^ t := by
    have hm : ‖-((k2 K)ᵀ * R).toEuclideanLin (policyAct φ K xt')‖ ≤
        (1 / 2 + ℓ) * (1 + Γ) ^ 2 * (D * ρ ^ t) := by
      have h0 : -((k2 K)ᵀ * R).toEuclideanLin (policyAct φ K 0) = 0 := by
        rw [policyAct_eq_neg_k1_sub_k2, map_zero, hFeat.map_zero, map_zero, add_zero, neg_zero,
          map_zero, neg_zero]
      have hsub := norm_k2_R_policyAct_sub_le hCost hFeat hK_lam hδ xt' 0
      rw [h0, sub_zero, sub_zero] at hsub
      exact hsub.trans (mul_le_mul_of_nonneg_left hxt' (by have := hFeat.pos_lip.le; positivity))
    have hhalf : 1 / 2 + ℓ ≤ 3 / 4 := by linarith
    have hm' : ‖-((k2 K)ᵀ * R).toEuclideanLin (policyAct φ K xt')‖ ≤
        (3 / 4 : ℝ) * (1 + Γ) ^ 2 * (D * ρ ^ t) :=
      hm.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhalf (sq_nonneg _))
        (by positivity))
    have hbd1 : ‖(fderiv ℝ φ xt').adjoint
          (-((k2 K)ᵀ * R).toEuclideanLin (policyAct φ K xt'))‖ ≤
        ℓ * ((3 / 4 : ℝ) * (1 + Γ) ^ 2 * D * ρ ^ t) :=
      (ContinuousLinearMap.le_opNorm _ _).trans <|
        (mul_le_mul hadj hm' (norm_nonneg _) hFeat.pos_lip.le).trans_eq (by ring)
    have h1m_le : 1 - ρ₁ ≤ 1 := by linarith [hρ₁.1]
    have hc_ge : 1 ≤ c₂ * c₁ ^ 3 := by nlinarith [pow_le_pow_left₀ zero_le_one hc₁ 3]
    have hdiv : (1 : ℝ) ≤ c₂ * c₁ ^ 3 / (1 - ρ₁) := (le_div_iff₀ h1m).mpr (by linarith)
    have hpos : 0 ≤ ℓ * ((3 / 4 : ℝ) * (1 + Γ) ^ 2 * D * ρ ^ t) := by
      have := hFeat.pos_lip.le; positivity
    calc ‖(fderiv ℝ φ xt').adjoint (-((k2 K)ᵀ * R).toEuclideanLin (policyAct φ K xt'))‖
        ≤ ℓ * ((3 / 4 : ℝ) * (1 + Γ) ^ 2 * D * ρ ^ t) := hbd1
      _ = 1 * (ℓ * ((3 / 4 : ℝ) * (1 + Γ) ^ 2 * D * ρ ^ t)) := (one_mul _).symm
      _ ≤ (c₂ * c₁ ^ 3 / (1 - ρ₁)) * (ℓ * ((3 / 4 : ℝ) * (1 + Γ) ^ 2 * D * ρ ^ t)) :=
          mul_le_mul_of_nonneg_right hdiv hpos
      _ = (3 / 4 : ℝ) * ℓ * D * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) * ρ ^ t := by ring
  have h3 : ‖(fderiv ℝ φ xt').adjoint
      (((C - B * k2 K)ᵀ * P_K1 A B Q R (k1 K)).toEuclideanLin (traj A B C φ K xt' 1))‖ ≤
      2 * ℓ * D * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) * ρ ^ t := by
    have htraj1' : traj A B C φ K xt' 1 = xt1' := by
      dsimp [xt', xt1']; rw [← traj_add, Nat.add_comm 1 t]
    have hm : Matrix.spectralNorm ((C - B * k2 K)ᵀ * P_K1 A B Q R (k1 K)) ≤
        2 * c₂ * c₁ ^ 2 * (1 + Γ) ^ 2 / (1 - ρ₁) := by
      calc Matrix.spectralNorm ((C - B * k2 K)ᵀ * P_K1 A B Q R (k1 K))
          ≤ Matrix.spectralNorm (C - B * k2 K)ᵀ * Matrix.spectralNorm (P_K1 A B Q R (k1 K)) :=
            Matrix.spectralNorm_mul_le _ _
        _ ≤ c₂ * C_P c₁ ρ₁ Γ := by
            rw [Matrix.spectralNorm_transpose]
            exact mul_le_mul (mem_omega_iff.mp hK).2
              (spectralNorm_P_K1_le_C_P hCost hc₁ hρ₁ hK hK_lam hδ)
              (Matrix.spectralNorm_nonneg _) (by positivity)
        _ = 2 * c₂ * c₁ ^ 2 * (1 + Γ) ^ 2 / (1 - ρ₁) := by rw [C_P_def]; ring
    have hbd1 : ‖(fderiv ℝ φ xt').adjoint
        (((C - B * k2 K)ᵀ * P_K1 A B Q R (k1 K)).toEuclideanLin (traj A B C φ K xt' 1))‖ ≤
        ℓ * ((2 * c₂ * c₁ ^ 2 * (1 + Γ) ^ 2 / (1 - ρ₁)) * (D * ρ ^ t)) := by
      rw [htraj1']
      exact (ContinuousLinearMap.le_opNorm _ _).trans <|
        mul_le_mul hadj ((Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans
          (mul_le_mul hm hxt1' (norm_nonneg _) (by positivity)))
          (norm_nonneg _) hFeat.pos_lip.le
    have hmul : 2 * c₂ * c₁ ^ 2 ≤ 2 * c₂ * c₁ ^ 3 := by
      have : c₁ ^ 2 ≤ c₁ ^ 3 := by nlinarith
      nlinarith
    calc ‖(fderiv ℝ φ xt').adjoint
          (((C - B * k2 K)ᵀ * P_K1 A B Q R (k1 K)).toEuclideanLin (traj A B C φ K xt' 1))‖
        ≤ (2 * c₂ * c₁ ^ 2) * (ℓ * D * (1 + Γ) ^ 2 / (1 - ρ₁) * ρ ^ t) :=
          hbd1.trans_eq (by ring)
      _ ≤ (2 * c₂ * c₁ ^ 3) * (ℓ * D * (1 + Γ) ^ 2 / (1 - ρ₁) * ρ ^ t) :=
          mul_le_mul_of_nonneg_right hmul (by have := hFeat.pos_lip.le; positivity)
      _ = 2 * ℓ * D * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) * ρ ^ t := by ring
  rw [gradGStage_def, two_smul ℕ, ← two_smul ℝ, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), map_add]
  have hsum : ‖(F12_K A B C Q R K).toEuclideanLin (φ xt') +
      ((fderiv ℝ φ xt').adjoint (-((k2 K)ᵀ * R).toEuclideanLin (policyAct φ K xt')) +
        (fderiv ℝ φ xt').adjoint
          (((C - B * k2 K)ᵀ * P_K1 A B Q R (k1 K)).toEuclideanLin (traj A B C φ K xt' 1)))‖ ≤
      (21 / 4 : ℝ) * ℓ * D * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) * ρ ^ t := by
    calc ‖(F12_K A B C Q R K).toEuclideanLin (φ xt') +
            ((fderiv ℝ φ xt').adjoint (-((k2 K)ᵀ * R).toEuclideanLin (policyAct φ K xt')) +
              (fderiv ℝ φ xt').adjoint
                (((C - B * k2 K)ᵀ * P_K1 A B Q R (k1 K)).toEuclideanLin
                  (traj A B C φ K xt' 1)))‖
        ≤ ‖(F12_K A B C Q R K).toEuclideanLin (φ xt')‖ +
            (‖(fderiv ℝ φ xt').adjoint (-((k2 K)ᵀ * R).toEuclideanLin (policyAct φ K xt'))‖ +
              ‖(fderiv ℝ φ xt').adjoint
                (((C - B * k2 K)ᵀ * P_K1 A B Q R (k1 K)).toEuclideanLin
                  (traj A B C φ K xt' 1))‖) :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ ≤ (5 / 2 : ℝ) * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) * (ℓ * D * ρ ^ t) +
            ((3 / 4 : ℝ) * ℓ * D * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) * ρ ^ t +
              2 * ℓ * D * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) * ρ ^ t) :=
          add_le_add h1 (add_le_add h2 h3)
      _ = (21 / 4 : ℝ) * ℓ * D * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) * ρ ^ t := by ring
  exact (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_eq (by dsimp [Γ, D, c, ρ]; ring)

private theorem tsum_geom_odd_le {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt1 : ρ < 1) :
    (∑' t : ℕ, ρ ^ (2 * t + 1)) ≤ 1 / (2 * (1 - ρ)) := by
  have hρ_sq_lt : ρ ^ 2 < 1 := by nlinarith
  have hsum : (∑' t : ℕ, ρ ^ (2 * t + 1)) = ρ / (1 - ρ ^ 2) := by
    have hcongr : (fun t : ℕ ↦ ρ ^ (2 * t + 1)) = fun t : ℕ ↦ ρ * (ρ ^ 2) ^ t := by
      ext t; rw [pow_succ', ← pow_mul, mul_comm 2 t]
    rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hρ_sq_lt]; ring
  rw [hsum, div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith

private theorem term1_coeff_le {c₁ c₂ ρ₁ Γ D ℓ ℓ' : ℝ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hΓ : 1 ≤ Γ) (hD : 0 ≤ D) (hℓ : 0 ≤ ℓ) (hℓ' : 0 ≤ ℓ') :
    (2 * c₁ / (1 - (ρ₁ + 1) / 2)) * (2 * (5 * ℓ * c₂ * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁) +
      2 * (ℓ + D * ℓ') * (1 + Γ) ^ 2 * c₁ +
      4 * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) * (ℓ + D * ℓ'))) ≤
      40 * c₂ * c₁ ^ 5 * (1 + Γ) ^ 4 / (1 - ρ₁) ^ 2 * ℓ +
        48 * D * c₂ ^ 2 * c₁ ^ 6 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 3 * ℓ' := by
  have h1m : 0 < 1 - ρ₁ := sub_pos.mpr hρ₁.2
  have h1m_le : 1 - ρ₁ ≤ 1 := by linarith [hρ₁.1]
  have hc1_3 : c₁ ≤ c₂ * c₁ ^ 3 := by
    have : 1 ≤ c₂ * c₁ ^ 2 := by nlinarith [sq_nonneg c₁]
    nlinarith
  have hm1 : 2 * (1 + Γ) ^ 2 * c₁ ≤ 2 * c₂ * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁) := by
    rw [le_div_iff₀ h1m]
    have h1 : c₁ * (1 - ρ₁) ≤ c₂ * c₁ ^ 4 :=
      (mul_le_of_le_one_right (by positivity) h1m_le).trans (by nlinarith)
    calc 2 * (1 + Γ) ^ 2 * c₁ * (1 - ρ₁)
        = (2 * (1 + Γ) ^ 2) * (c₁ * (1 - ρ₁)) := by ring
      _ ≤ (2 * (1 + Γ) ^ 2) * (c₂ * c₁ ^ 4) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * c₂ * c₁ ^ 4 * (1 + Γ) ^ 2 := by ring
  have hm2 : 4 * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) ≤
      4 * c₂ * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁) := by
    have : c₁ ^ 3 ≤ c₁ ^ 4 := by nlinarith [pow_le_pow_left₀ zero_le_one hc₁ 3]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity))
        (sq_nonneg _)) h1m.le
  have hm3 : 2 * D * (1 + Γ) ^ 2 * c₁ ≤ 2 * D * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) := by
    rw [le_div_iff₀ h1m]
    have h1 : c₁ * (1 - ρ₁) ≤ c₂ * c₁ ^ 3 :=
      (mul_le_of_le_one_right (by positivity) h1m_le).trans hc1_3
    calc 2 * D * (1 + Γ) ^ 2 * c₁ * (1 - ρ₁)
        = (2 * D * (1 + Γ) ^ 2) * (c₁ * (1 - ρ₁)) := by ring
      _ ≤ (2 * D * (1 + Γ) ^ 2) * (c₂ * c₁ ^ 3) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * D * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 := by ring
  have hinner : 2 * (5 * ℓ * c₂ * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁) +
      2 * (ℓ + D * ℓ') * (1 + Γ) ^ 2 * c₁ +
      4 * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) * (ℓ + D * ℓ')) ≤
      22 * c₂ * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁) * ℓ +
        12 * D * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) * ℓ' := by
    have ha1 : 2 * (2 * (1 + Γ) ^ 2 * c₁) ≤
        2 * (2 * c₂ * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁)) :=
      mul_le_mul_of_nonneg_left hm1 (by norm_num)
    have ha2 : 2 * (4 * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁)) ≤
        2 * (4 * c₂ * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁)) :=
      mul_le_mul_of_nonneg_left hm2 (by norm_num)
    have hb1 : 2 * (2 * D * (1 + Γ) ^ 2 * c₁) ≤
        2 * (2 * D * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁)) :=
      mul_le_mul_of_nonneg_left hm3 (by norm_num)
    calc 2 * (5 * ℓ * c₂ * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁) +
            2 * (ℓ + D * ℓ') * (1 + Γ) ^ 2 * c₁ +
            4 * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) * (ℓ + D * ℓ'))
        = (10 * c₂ * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁) + 2 * (2 * (1 + Γ) ^ 2 * c₁) +
            2 * (4 * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁))) * ℓ +
          (2 * (2 * D * (1 + Γ) ^ 2 * c₁) +
            8 * D * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁)) * ℓ' := by ring
      _ ≤ (10 * c₂ * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁) +
            2 * (2 * c₂ * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁)) +
            2 * (4 * c₂ * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁))) * ℓ +
          (2 * (2 * D * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁)) +
            8 * D * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁)) * ℓ' :=
          add_le_add
            (mul_le_mul_of_nonneg_right (add_le_add (add_le_add le_rfl ha1) ha2) hℓ)
            (mul_le_mul_of_nonneg_right (add_le_add hb1 le_rfl) hℓ')
      _ = 22 * c₂ * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁) * ℓ +
            12 * D * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) * ℓ' := by ring
  have houter : 2 * c₁ / (1 - (ρ₁ + 1) / 2) = 4 * c₁ / (1 - ρ₁) := by
    rw [show 1 - (ρ₁ + 1) / 2 = (1 - ρ₁) / 2 by ring]; field_simp [h1m.ne']; ring
  have h88 : 88 * c₂ * c₁ ^ 5 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 2 * ℓ ≤
      40 * c₂ * c₁ ^ 5 * (1 + Γ) ^ 4 / (1 - ρ₁) ^ 2 * ℓ := by
    have h4Γ : (4 : ℝ) ≤ (1 + Γ) ^ 2 := by nlinarith
    have hsqΓ : 4 * (1 + Γ) ^ 2 ≤ (1 + Γ) ^ 4 :=
      (mul_le_mul_of_nonneg_right h4Γ (sq_nonneg (1 + Γ))).trans_eq (by ring)
    have h88_40 : 88 * (1 + Γ) ^ 2 ≤ 40 * (1 + Γ) ^ 4 := by
      have : 0 ≤ (1 + Γ) ^ 4 := pow_nonneg (by positivity) 4
      linarith
    have hpos : 0 ≤ c₂ * c₁ ^ 5 / (1 - ρ₁) ^ 2 * ℓ := by positivity
    calc 88 * c₂ * c₁ ^ 5 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 2 * ℓ
        = (88 * (1 + Γ) ^ 2) * (c₂ * c₁ ^ 5 / (1 - ρ₁) ^ 2 * ℓ) := by ring
      _ ≤ (40 * (1 + Γ) ^ 4) * (c₂ * c₁ ^ 5 / (1 - ρ₁) ^ 2 * ℓ) :=
          mul_le_mul_of_nonneg_right h88_40 hpos
      _ = 40 * c₂ * c₁ ^ 5 * (1 + Γ) ^ 4 / (1 - ρ₁) ^ 2 * ℓ := by ring
  have h48 : 48 * D * c₂ * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 2 * ℓ' ≤
      48 * D * c₂ ^ 2 * c₁ ^ 6 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 3 * ℓ' := by
    have hdiv : 1 / (1 - ρ₁) ^ 2 ≤ c₂ * c₁ ^ 2 / (1 - ρ₁) ^ 3 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos h1m) (pow_pos h1m 3)]
      have hc1_2 : 1 ≤ c₂ * c₁ ^ 2 := by nlinarith [sq_nonneg c₁]
      nlinarith [sq_nonneg (1 - ρ₁)]
    have hpos : 0 ≤ 48 * D * c₂ * c₁ ^ 4 * (1 + Γ) ^ 2 * ℓ' := by positivity
    calc 48 * D * c₂ * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 2 * ℓ'
        = (48 * D * c₂ * c₁ ^ 4 * (1 + Γ) ^ 2 * ℓ') * (1 / (1 - ρ₁) ^ 2) := by ring
      _ ≤ (48 * D * c₂ * c₁ ^ 4 * (1 + Γ) ^ 2 * ℓ') * (c₂ * c₁ ^ 2 / (1 - ρ₁) ^ 3) :=
          mul_le_mul_of_nonneg_left hdiv hpos
      _ = 48 * D * c₂ ^ 2 * c₁ ^ 6 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 3 * ℓ' := by ring
  rw [houter]
  calc (4 * c₁ / (1 - ρ₁)) * (2 * (5 * ℓ * c₂ * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁) +
          2 * (ℓ + D * ℓ') * (1 + Γ) ^ 2 * c₁ +
          4 * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) * (ℓ + D * ℓ')))
      ≤ (4 * c₁ / (1 - ρ₁)) * (22 * c₂ * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁) * ℓ +
          12 * D * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) * ℓ') :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = 88 * c₂ * c₁ ^ 5 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 2 * ℓ +
          48 * D * c₂ * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 2 * ℓ' := by
        field_simp [h1m.ne']; ring
    _ ≤ 40 * c₂ * c₁ ^ 5 * (1 + Γ) ^ 4 / (1 - ρ₁) ^ 2 * ℓ +
          48 * D * c₂ ^ 2 * c₁ ^ 6 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 3 * ℓ' := add_le_add h88 h48

/-- Local `L_G`-Lipschitz continuity of `gradG_K` (Lemma 6.8). -/
theorem norm_gradG_K_sub_le (hCost : CostAssump B Q R σ) (hFeat : FeatureAssump φ ℓ ℓ')
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hK_lam : K ∈ Lambda (linK A B C Q R) δ) (hδ : δ ≤ 1)
    (hD₀ : 0 < D₀) (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4)
    {x x' : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ (c₁ + c₂) * (2 * c₁) * D₀)
    (hx' : ‖x'‖ ≤ (c₁ + c₂) * (2 * c₁) * D₀) :
    ‖gradG_K A B C Q R φ K x - gradG_K A B C Q R φ K x'‖ ≤
      L_G c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' * ‖x - x'‖ := by
  let Γ := Gamma A B C Q R; let c := 2 * c₁; let ρ := (ρ₁ + 1) / 2
  let D := (c₁ + c₂) * c ^ 2 * D₀
  have h1m : 0 < 1 - ρ₁ := sub_pos.mpr hρ₁.2
  have hρ_eq : (ρ₁ + 1) / 2 = ρ := rfl
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [hρ₁.1]
  have hρ_lt1 : ρ < 1 := by dsimp [ρ]; linarith [hρ₁.2]
  have h1mρ : 1 - ρ = (1 - ρ₁) / 2 := by dsimp [ρ]; ring
  have hℓ_q : ℓ ≤ 1 / 4 := lip_le_quarter hFeat hc₁ hc₂ hρ₁ hℓ
  have hΓ : 1 ≤ Γ := one_le_gamma A B C Q R
  obtain ⟨_, hQ_pd, hR_pd, _, _, _⟩ := costAssump_iff.mp hCost
  have hQ_symm := isSymm_of_posDef hQ_pd
  have hR_symm := isSymm_of_posDef hR_pd
  have hsum_x := summable_adjoint_fderiv_traj_gradGStage hQ_symm hR_symm hFeat hc₁ hρ₁ hK hℓ x
  have hsum_x' := summable_adjoint_fderiv_traj_gradGStage hQ_symm hR_symm hFeat hc₁ hρ₁ hK hℓ x'
  rw [gradG_K_eq_tsum hQ_symm hR_symm hFeat hc₁ hρ₁ hK hℓ x,
    gradG_K_eq_tsum hQ_symm hR_symm hFeat hc₁ hρ₁ hK hℓ x', ← hsum_x.tsum_sub hsum_x']
  let J := fun z t ↦ (fderiv ℝ (fun y ↦ traj A B C φ K y t) z).adjoint
  let g := fun z t ↦ gradGStage A B C Q R φ K (traj A B C φ K z t)
  let A1 : ℝ := 2 * (5 * ℓ * c₂ * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁) +
    2 * (ℓ + D * ℓ') * (1 + Γ) ^ 2 * c₁ +
    4 * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) * (ℓ + D * ℓ'))
  let A2 : ℝ := 2 * (21 / 4 : ℝ) * ℓ * D * c₂ * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁)
  let B2 : ℝ := c₂ * ℓ' * c ^ 3 / (1 - ρ)
  have hA1_nn : 0 ≤ A1 := by
    have := hFeat.pos_lip.le; have := hFeat.pos_gradLip.le; positivity
  have hA2_nn : 0 ≤ A2 := by have := hFeat.pos_lip.le; positivity
  have hB2_nn : 0 ≤ B2 := by
    have := hFeat.pos_gradLip.le; have : 0 < 1 - ρ := sub_pos.mpr hρ_lt1; positivity
  have hbd1 : ∀ t : ℕ, ‖J x t (g x t - g x' t)‖ ≤ (c * A1 * ‖x - x'‖) * ρ ^ t := fun t ↦ by
    have hJ : ‖J x t‖ ≤ c * ρ ^ t := by
      dsimp [J]; rw [LinearIsometryEquiv.norm_map]
      exact opNorm_fderiv_traj_init_le hFeat hc₁ hρ₁ hK hℓ x t
    have hg := norm_gradGStage_traj_sub_le hCost hFeat hc₁ hc₂ hρ₁ hK hK_lam hδ hD₀ hℓ hx hx' t
    exact (ContinuousLinearMap.le_opNorm _ _).trans <|
      (mul_le_mul hJ hg (norm_nonneg _) (by positivity)).trans_eq (by dsimp [A1, D, c]; ring)
  have hbd2_zero : ‖(J x 0 - J x' 0) (g x' 0)‖ = 0 := by
    dsimp [J]
    rw [fderiv_traj_init_zero, fderiv_traj_init_zero, sub_self, zero_apply, norm_zero]
  have hbd2_succ : ∀ t : ℕ,
      ‖(J x (t + 1) - J x' (t + 1)) (g x' (t + 1))‖ ≤ (B2 * A2 * ‖x - x'‖) * ρ ^ (2 * t + 1) :=
    fun t ↦ by
      have hJ : ‖J x (t + 1) - J x' (t + 1)‖ ≤ (B2 * ‖x - x'‖) * ρ ^ t := by
        dsimp [J]; rw [← map_sub, LinearIsometryEquiv.norm_map]
        have hf := fderiv_traj_init_sub_norm_le hFeat hc₁ hρ₁ hK hℓ x x' (t + 1)
        simpa only [Nat.add_sub_cancel, hρ_eq] using hf.trans_eq (by dsimp [B2, c]; ring)
      have hg := norm_gradGStage_traj_le hCost hFeat hc₁ hc₂ hρ₁ hK hK_lam hδ hD₀ hℓ hx' (t + 1)
      exact (ContinuousLinearMap.le_opNorm _ _).trans <|
        (mul_le_mul hJ hg (norm_nonneg _) (by positivity)).trans_eq (by
          dsimp [B2, A2, D, c, ρ]; rw [show 2 * t + 1 = t + (t + 1) by omega, pow_add]; ring)
  have hsum_1 : Summable (fun t : ℕ ↦ J x t (g x t - g x' t)) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hρ_pos.le hρ_lt1).mul_left
      (c * A1 * ‖x - x'‖)) hbd1
  have hsum_2 : Summable (fun t : ℕ ↦ (J x t - J x' t) (g x' t)) := by
    have hρ_sq_lt : ρ ^ 2 < 1 := by nlinarith
    have hs : Summable (fun t : ℕ ↦ (J x (t + 1) - J x' (t + 1)) (g x' (t + 1))) :=
      Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity) hρ_sq_lt).mul_left
        (B2 * A2 * ‖x - x'‖ * ρ)) fun t ↦ (hbd2_succ t).trans_eq (by
          rw [show 2 * t + 1 = 2 * t + 1 from rfl, pow_add, pow_one, mul_comm 2 t, pow_mul]; ring)
    exact (summable_nat_add_iff 1).mp hs
  have hsplit : (∑' t : ℕ, (J x t (g x t) - J x' t (g x' t))) =
      (∑' t : ℕ, J x t (g x t - g x' t)) + (∑' t : ℕ, (J x t - J x' t) (g x' t)) := by
    rw [← hsum_1.tsum_add hsum_2]
    refine tsum_congr fun t ↦ ?_
    simp only [map_sub, sub_apply]; abel
  have hT1 : ‖∑' t : ℕ, J x t (g x t - g x' t)‖ ≤
      (40 * c₂ * c₁ ^ 5 * (1 + Γ) ^ 4 / (1 - ρ₁) ^ 2 * ℓ +
        48 * D * c₂ ^ 2 * c₁ ^ 6 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 3 * ℓ') * ‖x - x'‖ := by
    have hgeom : Summable (fun t : ℕ ↦ (c * A1 * ‖x - x'‖) * ρ ^ t) :=
      (summable_geometric_of_lt_one hρ_pos.le hρ_lt1).mul_left _
    have hts : ‖∑' t : ℕ, J x t (g x t - g x' t)‖ ≤ (c / (1 - ρ) * A1) * ‖x - x'‖ :=
      (norm_tsum_le_tsum_norm hsum_1.norm).trans <|
        (hsum_1.norm.tsum_le_tsum hbd1 hgeom).trans_eq <| by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hρ_pos.le hρ_lt1]; ring
    have hD_nn : 0 ≤ D := by dsimp [D, c]; positivity
    exact hts.trans <| mul_le_mul_of_nonneg_right
      (term1_coeff_le hc₁ hc₂ hρ₁ hΓ hD_nn hFeat.pos_lip.le hFeat.pos_gradLip.le)
      (norm_nonneg _)
  have hT2 : ‖∑' t : ℕ, (J x t - J x' t) (g x' t)‖ ≤
      (42 * D * c₂ ^ 2 * c₁ ^ 6 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 3 * ℓ') * ‖x - x'‖ := by
    have hρ_sq_lt : ρ ^ 2 < 1 := by nlinarith
    have hgeom : Summable (fun t : ℕ ↦ (B2 * A2 * ‖x - x'‖) * ρ ^ (2 * t + 1)) :=
      ((summable_geometric_of_lt_one (by positivity) hρ_sq_lt).mul_left
        (B2 * A2 * ‖x - x'‖ * ρ)).congr fun t ↦ by
        rw [pow_add, pow_one, mul_comm 2 t, pow_mul]; ring
    have hshift : (∑' t : ℕ, ‖(J x t - J x' t) (g x' t)‖) =
        ∑' t : ℕ, ‖(J x (t + 1) - J x' (t + 1)) (g x' (t + 1))‖ := by
      rw [tsum_eq_zero_add_succ hsum_2.norm, hbd2_zero, zero_add]
    have hts : ‖∑' t : ℕ, (J x t - J x' t) (g x' t)‖ ≤ (B2 * A2 / (2 * (1 - ρ))) * ‖x - x'‖ :=
      calc ‖∑' t : ℕ, (J x t - J x' t) (g x' t)‖
          ≤ ∑' t : ℕ, ‖(J x t - J x' t) (g x' t)‖ := norm_tsum_le_tsum_norm hsum_2.norm
        _ = ∑' t : ℕ, ‖(J x (t + 1) - J x' (t + 1)) (g x' (t + 1))‖ := hshift
        _ ≤ ∑' t : ℕ, (B2 * A2 * ‖x - x'‖) * ρ ^ (2 * t + 1) :=
            (hsum_2.norm.comp_injective Nat.succ_injective).tsum_le_tsum hbd2_succ hgeom
        _ = (B2 * A2 * ‖x - x'‖) * ∑' t : ℕ, ρ ^ (2 * t + 1) := tsum_mul_left
        _ ≤ (B2 * A2 * ‖x - x'‖) * (1 / (2 * (1 - ρ))) :=
            mul_le_mul_of_nonneg_left (tsum_geom_odd_le hρ_pos hρ_lt1) (by positivity)
        _ = (B2 * A2 / (2 * (1 - ρ))) * ‖x - x'‖ := by ring
    have h_eq : B2 * A2 / (2 * (1 - ρ)) =
        168 * ℓ * ℓ' * D * c₂ ^ 2 * c₁ ^ 6 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 3 := by
      dsimp [B2, A2, c]; rw [h1mρ]; field_simp [h1m.ne']; ring
    refine hts.trans <| mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [h_eq]
    have h168 : 168 * ℓ ≤ 42 := by linarith
    have hpos : 0 ≤ ℓ' * D * c₂ ^ 2 * c₁ ^ 6 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 3 := by
      have := hFeat.pos_gradLip.le; positivity
    calc 168 * ℓ * ℓ' * D * c₂ ^ 2 * c₁ ^ 6 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 3
        = (168 * ℓ) * (ℓ' * D * c₂ ^ 2 * c₁ ^ 6 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 3) := by ring
      _ ≤ 42 * (ℓ' * D * c₂ ^ 2 * c₁ ^ 6 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 3) :=
          mul_le_mul_of_nonneg_right h168 hpos
      _ = 42 * D * c₂ ^ 2 * c₁ ^ 6 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 3 * ℓ' := by ring
  have hLG_eq : L_G c₁ ρ₁ c₂ Γ D₀ ℓ ℓ' =
      40 * c₂ * c₁ ^ 5 * (1 + Γ) ^ 4 / (1 - ρ₁) ^ 2 * ℓ +
        96 * D * c₂ ^ 2 * c₁ ^ 6 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 3 * ℓ' := by
    rw [L_G_def, show 1 - (ρ₁ + 1) / 2 = (1 - ρ₁) / 2 by ring]
    dsimp [D, c]; field_simp [h1m.ne']; ring
  have hpos : 0 ≤ D * c₂ ^ 2 * c₁ ^ 6 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 3 * ℓ' := by
    have := hFeat.pos_gradLip.le; positivity
  have hsum_le :
      40 * c₂ * c₁ ^ 5 * (1 + Γ) ^ 4 / (1 - ρ₁) ^ 2 * ℓ +
        48 * D * c₂ ^ 2 * c₁ ^ 6 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 3 * ℓ' +
        42 * D * c₂ ^ 2 * c₁ ^ 6 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 3 * ℓ' ≤
      40 * c₂ * c₁ ^ 5 * (1 + Γ) ^ 4 / (1 - ρ₁) ^ 2 * ℓ +
        96 * D * c₂ ^ 2 * c₁ ^ 6 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 3 * ℓ' := by
    calc _ = 40 * c₂ * c₁ ^ 5 * (1 + Γ) ^ 4 / (1 - ρ₁) ^ 2 * ℓ +
            90 * (D * c₂ ^ 2 * c₁ ^ 6 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 3 * ℓ') := by ring
      _ ≤ 40 * c₂ * c₁ ^ 5 * (1 + Γ) ^ 4 / (1 - ρ₁) ^ 2 * ℓ +
            96 * (D * c₂ ^ 2 * c₁ ^ 6 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 3 * ℓ') :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) hpos)
      _ = _ := by ring
  rw [hsplit]
  refine ((norm_add_le _ _).trans (add_le_add hT1 hT2)).trans ?_
  rw [hLG_eq, ← add_mul]
  exact mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _)

/-- Linear norm bound `‖gradG_K ... x‖ ≤ L_G ... * ‖x‖` inside the local radius
`(c₁ + c₂) * (2 * c₁) * D₀`. -/
theorem norm_gradG_K_le (hCost : CostAssump B Q R σ) (hFeat : FeatureAssump φ ℓ ℓ')
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hK_lam : K ∈ Lambda (linK A B C Q R) δ) (hδ : δ ≤ 1)
    (hD₀ : 0 < D₀) (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ (c₁ + c₂) * (2 * c₁) * D₀) :
    ‖gradG_K A B C Q R φ K x‖ ≤ L_G c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' * ‖x‖ := by
  obtain ⟨_, hQ_pd, hR_pd, _, _, _⟩ := costAssump_iff.mp hCost
  have h0 : gradG_K A B C Q R φ K 0 = 0 :=
    gradG_K_zero (isSymm_of_posDef hQ_pd) (isSymm_of_posDef hR_pd) hFeat hc₁ hρ₁ hK hℓ
  have h0_le : ‖(0 : EuclideanSpace ℝ (Fin n))‖ ≤ (c₁ + c₂) * (2 * c₁) * D₀ := by
    rw [norm_zero]; positivity
  simpa only [h0, sub_zero] using
    norm_gradG_K_sub_le hCost hFeat hc₁ hc₂ hρ₁ hK hK_lam hδ hD₀ hℓ hx h0_le

end Papers.arxiv_2303_08431

end
end
