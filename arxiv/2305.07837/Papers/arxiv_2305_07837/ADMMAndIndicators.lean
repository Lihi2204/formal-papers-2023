module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqun Qi, Rui Yan, Ziyan Luo, Hong Yan,
   Gaohang Yu, "Variable T-Product and Zero-Padding Tensor Completion with Applications",
   arXiv:2305.07837, https://arxiv.org/abs/2305.07837. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07837.PAMClosedForm

/-!
# ADMM Subproblems, DCT-II Sylvester Solver, Algorithm 1, and Numerical Indicators

Formalization of the ADMM `Q₁`, `Q₂`, and `C` subproblems, DCT-II orthogonal diagonalization of
the 1D Neumann Laplacian Sylvester system, Algorithm 1 (`VTCTF-TV`), and the Section 4 image
quality indicators (`PSNR` and `SSIM`) of Qi, Yan, Luo, Yan, and Yu (`arXiv:2305.07837`).

## Main declarations

* **ADMM subproblems, dual updates, and DCT-II Sylvester solver (§3.4)**: `softThreshold`,
  `isMin_softThreshold_scalar`, `tensor3SoftThreshold`, `admmEq5Obj`, `admmEq5Obj_eq_pamCSubObj`,
  `admmQ1SubObj`, `admmQ2SubObj`, `isMin_admmQ1SubObj_iff`, `isMin_admmQ2SubObj_iff`,
  `sylvesterApply`, `sylvesterSolve`, `sylvesterApply_sylvesterSolve`,
  `sylvesterSolve_sylvesterApply`, `admmCRhs`, `admmCSubObj`, `admmCStepEq17`,
  `existsUnique_isMin_admmCSubObj`, `isMin_admmCSubObj_admmCStepEq17_of_empty`,
  `erratum_admmC_eq17_false`, `admmSUpdate`, `admmTUpdate`, `admmInnerStep`,
  `isTCTFFeasible_admmInnerStep`.
* **Algorithm 1 and numerical quality indicators (§3.4, §4)**: `vtctfTVRelChange`,
  `vtctfTVStopCrit`, `vtctfTVAlgoStep`, `isTCTFFeasible_vtctfTVAlgoStep`, `tensor3InfNorm`,
  `tensor3Mean`, `tensor3Var`, `tensor3Std`, `tensor3Cov`, `psnr`, `ssim`, `ssim_comm`.

## Formalization Notes

1. Missing squared Frobenius norms in `(8)` and the Fourier-domain `C`-subproblem of Section 3.4.
2. ADMM `C`-overwrite step `(17)` solves the `C`-subproblem when `Ω = ∅`
   (`isMin_admmCSubObj_admmCStepEq17_of_empty`), but fails when `Ω ≠ ∅`
   (`erratum_admmC_eq17_false`, witnessed at `p = 2, v = 3 = 2p - 1`).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2305_07837

/-! ### Section 3.4e: ADMM Subproblems, Soft Thresholding, and Sylvester Solver -/

section ADMMSubproblems

/-- Scalar soft-thresholding operator `T_η(x) = max(|x| - η, 0) sign(x)`. -/
noncomputable def softThreshold (η x : ℝ) : ℝ :=
  if |x| > η then (|x| - η) * Real.sign x else 0

/-- Definitional formula for `softThreshold`. -/
theorem softThreshold_def (η x : ℝ) :
    softThreshold η x = if |x| > η then (|x| - η) * Real.sign x else 0 := rfl

/-- Scalar proximal optimality of `softThreshold` for `η |q| + (1/2) (q - y)^2` when `0 ≤ η`. -/
theorem isMin_softThreshold_scalar {η y : ℝ} (hη : 0 ≤ η) (q : ℝ) :
    η * |softThreshold η y| + (1 / 2 : ℝ) * (softThreshold η y - y) ^ 2 ≤
      η * |q| + (1 / 2 : ℝ) * (q - y) ^ 2 := by
  have hq : ∀ s : ℝ, s = 1 ∨ s = -1 → η * (s * q) ≤ η * |q| := fun s hs ↦
    mul_le_mul_of_nonneg_left (by
      rcases hs with rfl | rfl
      · rw [one_mul]; exact le_abs_self q
      · rw [neg_one_mul]; exact neg_le_abs q) hη
  rw [softThreshold_def]
  split_ifs with hy
  · rcases lt_trichotomy y 0 with hyneg | rfl | hypos
    · have hst : (|y| - η) * Real.sign y = y + η := by
        rw [abs_of_neg hyneg, Real.sign_of_neg hyneg]; ring
      rw [hst, abs_of_neg (by linarith [abs_of_neg hyneg])]
      have h1 := hq (-1) (Or.inr rfl); linarith [sq_nonneg (q - (y + η))]
    · simp at hy; linarith
    · have hst : (|y| - η) * Real.sign y = y - η := by
        rw [abs_of_pos hypos, Real.sign_of_pos hypos]; ring
      rw [hst, abs_of_pos (by linarith [abs_of_pos hypos])]
      have h1 := hq 1 (Or.inl rfl); linarith [sq_nonneg (q - (y - η))]
  · push Not at hy
    rw [abs_zero, mul_zero, zero_add, zero_sub, neg_sq]
    have hle : y * q ≤ |y| * |q| := (le_abs_self _).trans (abs_mul y q).le
    have h2 : |y| * |q| ≤ η * |q| := mul_le_mul_of_nonneg_right hy (abs_nonneg q)
    linarith [sq_nonneg q]

/-- Entrywise soft-thresholding operator on real third-order tensors. -/
noncomputable def tensor3SoftThreshold {m n p : ℕ} (η : ℝ)
    (A : RealTensor3 m n p) : RealTensor3 m n p :=
  fun i j k ↦ softThreshold η (A i j k)

/-- Definitional formula for `tensor3SoftThreshold`. -/
theorem tensor3SoftThreshold_def {m n p : ℕ} (η : ℝ) (A : RealTensor3 m n p) :
    tensor3SoftThreshold η A = fun i j k ↦ softThreshold η (A i j k) := rfl

/-- Pointwise entry evaluation of `tensor3SoftThreshold`. -/
@[simp, grind =] theorem tensor3SoftThreshold_apply {m n p : ℕ} (η : ℝ) (A : RealTensor3 m n p)
    (i : Fin m) (j : Fin n) (k : Fin p) :
    tensor3SoftThreshold η A i j k = softThreshold η (A i j k) := rfl

/-- Constrained equality-split objective `(5)` for the PAM `C`-subproblem prior to
Lagrangian relaxation (`Q₁ = D₁ *_v C`, `Q₂ = C *_v D₂`). -/
noncomputable def admmEq5Obj {m q n p : ℕ} (v : ℕ) (α₁ α₂ ρ₃ : ℝ)
    (Ω : Set (Fin m × Fin n × Fin p)) (G : RealTensor3 m n p) (Xk1 : RealTensor3 m q p)
    (Yk1 : RealTensor3 q n p) (Ck C Q₁ Q₂ : RealTensor3 m n p) : EReal :=
  (((1 / 2 : ℝ) * tensor3FrobSq (varTProd v Xk1 Yk1 - C) +
    α₁ * tensor3L1Norm Q₁ + α₂ * tensor3L1Norm Q₂ +
    (ρ₃ / 2 : ℝ) * tensor3FrobSq (C - Ck)) : EReal) + obsIndicator Ω G C

/-- Definitional formula for `admmEq5Obj`. -/
theorem admmEq5Obj_def {m q n p : ℕ} (v : ℕ) (α₁ α₂ ρ₃ : ℝ)
    (Ω : Set (Fin m × Fin n × Fin p)) (G : RealTensor3 m n p) (Xk1 : RealTensor3 m q p)
    (Yk1 : RealTensor3 q n p) (Ck C Q₁ Q₂ : RealTensor3 m n p) :
    admmEq5Obj v α₁ α₂ ρ₃ Ω G Xk1 Yk1 Ck C Q₁ Q₂ =
      (((1 / 2 : ℝ) * tensor3FrobSq (varTProd v Xk1 Yk1 - C) +
        α₁ * tensor3L1Norm Q₁ + α₂ * tensor3L1Norm Q₂ +
        (ρ₃ / 2 : ℝ) * tensor3FrobSq (C - Ck)) : EReal) + obsIndicator Ω G C := rfl

/-- When `Q₁ = D₁ *_v C` and `Q₂ = C *_v D₂`, `(5)` equals `pamCSubObj`. -/
theorem admmEq5Obj_eq_pamCSubObj {m q n p : ℕ} (v : ℕ) (α₁ α₂ ρ₃ : ℝ)
    (Ω : Set (Fin m × Fin n × Fin p)) (G : RealTensor3 m n p) (Xk1 : RealTensor3 m q p)
    (Yk1 : RealTensor3 q n p) (Ck C : RealTensor3 m n p) :
    admmEq5Obj v α₁ α₂ ρ₃ Ω G Xk1 Yk1 Ck C
        (varTProd v (diffTensorLeft m p) C) (varTProd v C (diffTensorRight n p)) =
      pamCSubObj v α₁ α₂ ρ₃ Ω G Xk1 Yk1 Ck C := by
  simp only [admmEq5Obj_def, pamCSubObj_def, vtctfTVObj_def, vtctfTVSmooth_def,
    EReal.coe_add, EReal.coe_mul]
  ac_rfl

/-- ADMM `Q₁`-subproblem objective `α₁ ‖Q₁‖₁ + (β/2) ‖Q₁ - D₁ *_v C + S / β‖_F^2`. -/
noncomputable def admmQ1SubObj {m n p : ℕ} (v : ℕ) (α₁ β : ℝ)
    (C Q₁ S : RealTensor3 m n p) : ℝ :=
  α₁ * tensor3L1Norm Q₁ +
    (β / 2 : ℝ) * tensor3FrobSq (Q₁ - varTProd v (diffTensorLeft m p) C + (1 / β : ℝ) • S)

/-- Definitional formula for `admmQ1SubObj`. -/
theorem admmQ1SubObj_def {m n p : ℕ} (v : ℕ) (α₁ β : ℝ) (C Q₁ S : RealTensor3 m n p) :
    admmQ1SubObj v α₁ β C Q₁ S = α₁ * tensor3L1Norm Q₁ +
      (β / 2 : ℝ) * tensor3FrobSq (Q₁ - varTProd v (diffTensorLeft m p) C + (1 / β : ℝ) • S) := rfl

/-- ADMM `Q₂`-subproblem objective `α₂ ‖Q₂‖₁ + (μ/2) ‖Q₂ - C *_v D₂ + T / μ‖_F^2`. -/
noncomputable def admmQ2SubObj {m n p : ℕ} (v : ℕ) (α₂ μ : ℝ)
    (C Q₂ T : RealTensor3 m n p) : ℝ :=
  α₂ * tensor3L1Norm Q₂ +
    (μ / 2 : ℝ) * tensor3FrobSq (Q₂ - varTProd v C (diffTensorRight n p) + (1 / μ : ℝ) • T)

/-- Definitional formula for `admmQ2SubObj`. -/
theorem admmQ2SubObj_def {m n p : ℕ} (v : ℕ) (α₂ μ : ℝ) (C Q₂ T : RealTensor3 m n p) :
    admmQ2SubObj v α₂ μ C Q₂ T = α₂ * tensor3L1Norm Q₂ +
      (μ / 2 : ℝ) * tensor3FrobSq (Q₂ - varTProd v C (diffTensorRight n p) + (1 / μ : ℝ) • T) := rfl

private lemma isMin_l1_frobSq_iff {m n p : ℕ} {α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 < γ)
    (Z Qstar : RealTensor3 m n p) :
    (∀ Q : RealTensor3 m n p,
        α * tensor3L1Norm Qstar + (γ / 2 : ℝ) * tensor3FrobSq (Qstar - Z) ≤
          α * tensor3L1Norm Q + (γ / 2 : ℝ) * tensor3FrobSq (Q - Z)) ↔
      Qstar = tensor3SoftThreshold (α / γ) Z := by
  let U := tensor3SoftThreshold (α / γ) Z
  have hsc (y q : ℝ) : α * |softThreshold (α / γ) y| + (γ / 2) * (softThreshold (α / γ) y - y) ^ 2 ≤
      α * |q| + (γ / 2) * (q - y) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left
      (isMin_softThreshold_scalar (y := y) (div_nonneg hα hγ.le) q) hγ.le
    have hαγ : γ * (α / γ) = α := mul_div_cancel₀ α hγ.ne'
    linarith [show γ * ((α / γ) * |softThreshold (α / γ) y| +
        (1 / 2) * (softThreshold (α / γ) y - y) ^ 2) =
      α * |softThreshold (α / γ) y| + (γ / 2) * (softThreshold (α / γ) y - y) ^ 2 by
      rw [mul_add, ← mul_assoc, hαγ]; ring,
      show γ * ((α / γ) * |q| + (1 / 2) * (q - y) ^ 2) = α * |q| + (γ / 2) * (q - y) ^ 2 by
      rw [mul_add, ← mul_assoc, hαγ]; ring]
  constructor
  · intro hmin; ext i j k
    let Q : RealTensor3 m n p := fun i' j' k' ↦
      if (i', j', k') = (i, j, k) then U i j k else Qstar i' j' k'
    have hle := hmin Q
    simp only [tensor3L1Norm_def, tensor3FrobSq_def, Pi.sub_apply] at hle
    have hsub : ∀ Q' : RealTensor3 m n p, α * ∑ a : Fin m, ∑ b : Fin n, ∑ c : Fin p, |Q' a b c| +
        (γ / 2) * ∑ a : Fin m, ∑ b : Fin n, ∑ c : Fin p, (Q' a b c - Z a b c) ^ 2 =
        ∑ idx : Fin m × Fin n × Fin p,
          (α * |Q' idx.1 idx.2.1 idx.2.2| +
            (γ / 2) * (Q' idx.1 idx.2.1 idx.2.2 - Z idx.1 idx.2.1 idx.2.2) ^ 2) :=
      fun Q' ↦ by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Fintype.sum_prod_type']
    rw [hsub Qstar, hsub Q] at hle
    have hdiff : ∑ idx ∈ Finset.univ.erase (i, j, k),
        (α * |Qstar idx.1 idx.2.1 idx.2.2| +
          (γ / 2) * (Qstar idx.1 idx.2.1 idx.2.2 - Z idx.1 idx.2.1 idx.2.2) ^ 2) =
        ∑ idx ∈ Finset.univ.erase (i, j, k),
        (α * |Q idx.1 idx.2.1 idx.2.2| +
          (γ / 2) * (Q idx.1 idx.2.1 idx.2.2 - Z idx.1 idx.2.1 idx.2.2) ^ 2) := by
      refine Finset.sum_congr rfl fun idx hidx ↦ ?_
      have hne : (idx.1, idx.2.1, idx.2.2) ≠ (i, j, k) := fun h ↦
        Finset.ne_of_mem_erase hidx (Prod.ext (congrArg Prod.fst h)
          (Prod.ext (congrArg (fun x ↦ x.2.1) h) (congrArg (fun x ↦ x.2.2) h)))
      simp only [Q, hne, ↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (i, j, k)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (i, j, k)), hdiff] at hle
    dsimp only [Q] at hle
    have hpt : α * |Qstar i j k| + (γ / 2) * (Qstar i j k - Z i j k) ^ 2 ≤
        α * |U i j k| + (γ / 2) * (U i j k - Z i j k) ^ 2 := by
      have hite : (if (i, j, k) = (i, j, k) then U i j k else Qstar i j k) = U i j k :=
        ite_eq_left rfl
      rw [hite] at hle; linarith
    have hmid := hsc (Z i j k) ((Qstar i j k + U i j k) / 2)
    have htri : |((Qstar i j k + U i j k) / 2)| ≤ (|Qstar i j k| + |U i j k|) / 2 := by
      calc |(Qstar i j k + U i j k) / 2| = |Qstar i j k / 2 + U i j k / 2| := by ring_nf
        _ ≤ |Qstar i j k / 2| + |U i j k / 2| := abs_add_le _ _
        _ = (|Qstar i j k| + |U i j k|) / 2 := by simp [abs_div]; ring
    have hsq : ((Qstar i j k + U i j k) / 2 - Z i j k) ^ 2 =
        ((Qstar i j k - Z i j k) ^ 2 + (U i j k - Z i j k) ^ 2) / 2 -
          (Qstar i j k - U i j k) ^ 2 / 4 := by ring
    change α * |U i j k| + (γ / 2) * (U i j k - Z i j k) ^ 2 ≤ _ at hmid
    have hsq0 : (γ / 8) * (Qstar i j k - U i j k) ^ 2 ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left htri hα]
    have hsq1 : (Qstar i j k - U i j k) ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq1 (sq_nonneg _)))
  · rintro rfl Q
    simp only [tensor3L1Norm_def, tensor3FrobSq_def, Pi.sub_apply, Finset.mul_sum]
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
      hsc (Z i j k) (Q i j k)

/-- Exact characterization of the unique minimizer of `admmQ1SubObj`. -/
theorem isMin_admmQ1SubObj_iff {m n p : ℕ} (v : ℕ) {α₁ β : ℝ} (hα₁ : 0 ≤ α₁) (hβ : 0 < β)
    (C Q₁star S : RealTensor3 m n p) :
    (∀ Q₁ : RealTensor3 m n p, admmQ1SubObj v α₁ β C Q₁star S ≤ admmQ1SubObj v α₁ β C Q₁ S) ↔
      Q₁star = tensor3SoftThreshold (α₁ / β)
        (varTProd v (diffTensorLeft m p) C - (1 / β : ℝ) • S) := by
  have heq (Q₁ : RealTensor3 m n p) : admmQ1SubObj v α₁ β C Q₁ S =
      α₁ * tensor3L1Norm Q₁ + (β / 2 : ℝ) *
        tensor3FrobSq (Q₁ - (varTProd v (diffTensorLeft m p) C - (1 / β : ℝ) • S)) := by
    rw [admmQ1SubObj_def]; congr 3; abel
  simp_rw [heq]; exact isMin_l1_frobSq_iff hα₁ hβ _ Q₁star

/-- Exact characterization of the unique minimizer of `admmQ2SubObj`. -/
theorem isMin_admmQ2SubObj_iff {m n p : ℕ} (v : ℕ) {α₂ μ : ℝ} (hα₂ : 0 ≤ α₂) (hμ : 0 < μ)
    (C Q₂star T : RealTensor3 m n p) :
    (∀ Q₂ : RealTensor3 m n p, admmQ2SubObj v α₂ μ C Q₂star T ≤ admmQ2SubObj v α₂ μ C Q₂ T) ↔
      Q₂star = tensor3SoftThreshold (α₂ / μ)
        (varTProd v C (diffTensorRight n p) - (1 / μ : ℝ) • T) := by
  have heq (Q₂ : RealTensor3 m n p) : admmQ2SubObj v α₂ μ C Q₂ T =
      α₂ * tensor3L1Norm Q₂ + (μ / 2 : ℝ) *
        tensor3FrobSq (Q₂ - (varTProd v C (diffTensorRight n p) - (1 / μ : ℝ) • T)) := by
    rw [admmQ2SubObj_def]; congr 3; abel
  simp_rw [heq]; exact isMin_l1_frobSq_iff hα₂ hμ _ Q₂star

/-- Spatial Sylvester operator `(1 + ρ₃) M + β H_m M + μ M H_n`. -/
noncomputable def sylvesterApply {m n : ℕ} (ρ₃ β μ : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  (1 + ρ₃) • M + β • (Matrix.neumannLaplacian1D m * M) + μ • (M * Matrix.neumannLaplacian1D n)

/-- Definitional formula for `sylvesterApply`. -/
theorem sylvesterApply_def {m n : ℕ} (ρ₃ β μ : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    sylvesterApply ρ₃ β μ M =
      (1 + ρ₃) • M + β • (Matrix.neumannLaplacian1D m * M) +
        μ • (M * Matrix.neumannLaplacian1D n) := rfl

/-- DCT-II diagonalized Sylvester solver `K_m (Rhat ./ (1 + ρ₃ + β λ_m + μ λ_n)) K_nᵀ`. -/
noncomputable def sylvesterSolve {m n : ℕ} (ρ₃ β μ : ℝ) (R : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  let Km := Matrix.dctTwoMatrix m
  let Kn := Matrix.dctTwoMatrix n
  let Rhat := Kmᵀ * R * Kn
  Km * Matrix.of (fun i j ↦ Rhat i j / (1 + ρ₃ + β * Matrix.neumannLaplacian1DEig m i +
    μ * Matrix.neumannLaplacian1DEig n j)) * Knᵀ

/-- Definitional formula for `sylvesterSolve`. -/
theorem sylvesterSolve_def {m n : ℕ} (ρ₃ β μ : ℝ) (R : Matrix (Fin m) (Fin n) ℝ) :
    sylvesterSolve ρ₃ β μ R = Matrix.dctTwoMatrix m * Matrix.of (fun i j ↦
      ((Matrix.dctTwoMatrix m)ᵀ * R * Matrix.dctTwoMatrix n) i j /
        (1 + ρ₃ + β * Matrix.neumannLaplacian1DEig m i +
          μ * Matrix.neumannLaplacian1DEig n j)) * (Matrix.dctTwoMatrix n)ᵀ := rfl

private lemma sylvesterApply_dct (m n : ℕ) (ρ₃ β μ : ℝ) (Chat : Matrix (Fin m) (Fin n) ℝ) :
    sylvesterApply ρ₃ β μ (Matrix.dctTwoMatrix m * Chat * (Matrix.dctTwoMatrix n)ᵀ) =
      Matrix.dctTwoMatrix m * Matrix.of (fun i j ↦
        (1 + ρ₃ + β * Matrix.neumannLaplacian1DEig m i +
          μ * Matrix.neumannLaplacian1DEig n j) * Chat i j) * (Matrix.dctTwoMatrix n)ᵀ := by
  let Km := Matrix.dctTwoMatrix m; let Kn := Matrix.dctTwoMatrix n
  have hL : Matrix.neumannLaplacian1D m * (Km * Chat * Knᵀ) =
      Km * (Matrix.diagonal (Matrix.neumannLaplacian1DEig m) * Chat) * Knᵀ := by
    calc Matrix.neumannLaplacian1D m * (Km * Chat * Knᵀ)
        = (Km * Matrix.diagonal (Matrix.neumannLaplacian1DEig m) * Kmᵀ) * (Km * Chat * Knᵀ) := by
          rw [Matrix.neumannLaplacian1D_eq_dctTwoMatrix_mul_diagonal]
      _ = Km * Matrix.diagonal (Matrix.neumannLaplacian1DEig m) * (Kmᵀ * Km) * Chat * Knᵀ := by
          simp only [Matrix.mul_assoc]
      _ = Km * (Matrix.diagonal (Matrix.neumannLaplacian1DEig m) * Chat) * Knᵀ := by
          rw [Matrix.dctTwoMatrix_transpose_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hR : (Km * Chat * Knᵀ) * Matrix.neumannLaplacian1D n =
      Km * (Chat * Matrix.diagonal (Matrix.neumannLaplacian1DEig n)) * Knᵀ := by
    calc (Km * Chat * Knᵀ) * Matrix.neumannLaplacian1D n
        = (Km * Chat * Knᵀ) * (Kn * Matrix.diagonal (Matrix.neumannLaplacian1DEig n) * Knᵀ) := by
          rw [Matrix.neumannLaplacian1D_eq_dctTwoMatrix_mul_diagonal]
      _ = Km * Chat * (Knᵀ * Kn) * Matrix.diagonal (Matrix.neumannLaplacian1DEig n) * Knᵀ := by
          simp only [Matrix.mul_assoc]
      _ = Km * (Chat * Matrix.diagonal (Matrix.neumannLaplacian1DEig n)) * Knᵀ := by
          rw [Matrix.dctTwoMatrix_transpose_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [sylvesterApply_def, hL, hR]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.of_apply, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- Right-inverse property `sylvesterApply ρ₃ β μ (sylvesterSolve ρ₃ β μ R) = R`. -/
theorem sylvesterApply_sylvesterSolve {m n : ℕ} {ρ₃ β μ : ℝ} (hρ₃ : 0 ≤ ρ₃) (hβ : 0 ≤ β)
    (hμ : 0 ≤ μ) (R : Matrix (Fin m) (Fin n) ℝ) :
    sylvesterApply ρ₃ β μ (sylvesterSolve ρ₃ β μ R) = R := by
  rw [sylvesterSolve_def, sylvesterApply_dct]
  have hdiv : Matrix.of (fun i j ↦
      (1 + ρ₃ + β * Matrix.neumannLaplacian1DEig m i + μ * Matrix.neumannLaplacian1DEig n j) *
        (Matrix.of (fun a b ↦
          ((Matrix.dctTwoMatrix m)ᵀ * R * Matrix.dctTwoMatrix n) a b /
            (1 + ρ₃ + β * Matrix.neumannLaplacian1DEig m a +
              μ * Matrix.neumannLaplacian1DEig n b)) i j)) =
      (Matrix.dctTwoMatrix m)ᵀ * R * Matrix.dctTwoMatrix n := by
    ext i j; simp only [Matrix.of_apply]
    have hpos : 0 < 1 + ρ₃ + β * Matrix.neumannLaplacian1DEig m i +
        μ * Matrix.neumannLaplacian1DEig n j := by
      have hm := Matrix.neumannLaplacian1DEig_nonneg m i
      have hn := Matrix.neumannLaplacian1DEig_nonneg n j; nlinarith
    exact mul_div_cancel₀ _ hpos.ne'
  rw [hdiv]; simp only [Matrix.mul_assoc, Matrix.dctTwoMatrix_mul_transpose, Matrix.mul_one]
  rw [← Matrix.mul_assoc, Matrix.dctTwoMatrix_mul_transpose, Matrix.one_mul]

/-- Left-inverse property `sylvesterSolve ρ₃ β μ (sylvesterApply ρ₃ β μ M) = M`. -/
theorem sylvesterSolve_sylvesterApply {m n : ℕ} {ρ₃ β μ : ℝ} (hρ₃ : 0 ≤ ρ₃) (hβ : 0 ≤ β)
    (hμ : 0 ≤ μ) (M : Matrix (Fin m) (Fin n) ℝ) :
    sylvesterSolve ρ₃ β μ (sylvesterApply ρ₃ β μ M) = M := by
  let Km := Matrix.dctTwoMatrix m; let Kn := Matrix.dctTwoMatrix n
  have hM : M = Km * (Kmᵀ * M * Kn) * Knᵀ := by
    simp only [Matrix.mul_assoc, Matrix.dctTwoMatrix_mul_transpose, Matrix.mul_one, Km, Kn]
    rw [← Matrix.mul_assoc, Matrix.dctTwoMatrix_mul_transpose, Matrix.one_mul]
  conv_lhs => rw [hM]
  rw [sylvesterApply_dct, sylvesterSolve_def]
  have hmul : Kmᵀ * (Km * Matrix.of (fun i j ↦
      (1 + ρ₃ + β * Matrix.neumannLaplacian1DEig m i +
        μ * Matrix.neumannLaplacian1DEig n j) * (Kmᵀ * M * Kn) i j) * Knᵀ) * Kn =
      Matrix.of (fun i j ↦
        (1 + ρ₃ + β * Matrix.neumannLaplacian1DEig m i +
          μ * Matrix.neumannLaplacian1DEig n j) * (Kmᵀ * M * Kn) i j) := by
    dsimp [Km, Kn]
    rw [← Matrix.mul_assoc (Matrix.dctTwoMatrix m)ᵀ,
      ← Matrix.mul_assoc (Matrix.dctTwoMatrix m)ᵀ,
      Matrix.dctTwoMatrix_transpose_mul_self, Matrix.one_mul,
      Matrix.mul_assoc _ (Matrix.dctTwoMatrix n)ᵀ (Matrix.dctTwoMatrix n),
      Matrix.dctTwoMatrix_transpose_mul_self, Matrix.mul_one]
  have hdiv : Matrix.of (fun i j ↦
      ((Kmᵀ * (Km * Matrix.of (fun a b ↦
        (1 + ρ₃ + β * Matrix.neumannLaplacian1DEig m a +
          μ * Matrix.neumannLaplacian1DEig n b) * (Kmᵀ * M * Kn) a b) * Knᵀ) * Kn) i j) /
        (1 + ρ₃ + β * Matrix.neumannLaplacian1DEig m i +
          μ * Matrix.neumannLaplacian1DEig n j)) = Kmᵀ * M * Kn := by
    ext i j; simp only [Matrix.of_apply]
    have hmul_ij := congrArg (fun N : Matrix (Fin m) (Fin n) ℝ ↦ N i j) hmul
    simp only [Matrix.of_apply] at hmul_ij; rw [hmul_ij]
    have hpos : 0 < 1 + ρ₃ + β * Matrix.neumannLaplacian1DEig m i +
        μ * Matrix.neumannLaplacian1DEig n j := by
      have hm := Matrix.neumannLaplacian1DEig_nonneg m i
      have hn := Matrix.neumannLaplacian1DEig_nonneg n j; nlinarith
    exact mul_div_cancel_left₀ _ hpos.ne'
  rw [hdiv, ← hM]

/-- Right-hand side `R^k` of the ADMM `C`-subproblem normal equation. -/
noncomputable def admmCRhs {m q n p : ℕ} (v : ℕ) (β μ ρ₃ : ℝ)
    (Xk1 : RealTensor3 m q p) (Yk1 : RealTensor3 q n p) (Ck : RealTensor3 m n p)
    (Q₁ Q₂ S T : RealTensor3 m n p) : RealTensor3 m n p :=
  varTProd v Xk1 Yk1 +
    varTProd v (tensor3Transpose (diffTensorLeft m p)) (β • Q₁ + S) +
    varTProd v (μ • Q₂ + T) (tensor3Transpose (diffTensorRight n p)) +
    ρ₃ • Ck

/-- Definitional formula for `admmCRhs`. -/
theorem admmCRhs_def {m q n p : ℕ} (v : ℕ) (β μ ρ₃ : ℝ)
    (Xk1 : RealTensor3 m q p) (Yk1 : RealTensor3 q n p) (Ck : RealTensor3 m n p)
    (Q₁ Q₂ S T : RealTensor3 m n p) :
    admmCRhs v β μ ρ₃ Xk1 Yk1 Ck Q₁ Q₂ S T = varTProd v Xk1 Yk1 +
      varTProd v (tensor3Transpose (diffTensorLeft m p)) (β • Q₁ + S) +
      varTProd v (μ • Q₂ + T) (tensor3Transpose (diffTensorRight n p)) + ρ₃ • Ck := rfl

/-- ADMM `C`-subproblem objective. -/
noncomputable def admmCSubObj {m q n p : ℕ} (v : ℕ) (β μ ρ₃ : ℝ)
    (Ω : Set (Fin m × Fin n × Fin p)) (G : RealTensor3 m n p) (Xk1 : RealTensor3 m q p)
    (Yk1 : RealTensor3 q n p) (Ck Q₁ Q₂ S T C : RealTensor3 m n p) : EReal :=
  (((1 / 2 : ℝ) * tensor3FrobSq (varTProd v Xk1 Yk1 - C) +
    (β / 2 : ℝ) * tensor3FrobSq (Q₁ - varTProd v (diffTensorLeft m p) C + (1 / β : ℝ) • S) +
    (μ / 2 : ℝ) * tensor3FrobSq (Q₂ - varTProd v C (diffTensorRight n p) + (1 / μ : ℝ) • T) +
    (ρ₃ / 2 : ℝ) * tensor3FrobSq (C - Ck)) : EReal) + obsIndicator Ω G C

/-- Definitional formula for `admmCSubObj`. -/
theorem admmCSubObj_def {m q n p : ℕ} (v : ℕ) (β μ ρ₃ : ℝ)
    (Ω : Set (Fin m × Fin n × Fin p)) (G : RealTensor3 m n p) (Xk1 : RealTensor3 m q p)
    (Yk1 : RealTensor3 q n p) (Ck Q₁ Q₂ S T C : RealTensor3 m n p) :
    admmCSubObj v β μ ρ₃ Ω G Xk1 Yk1 Ck Q₁ Q₂ S T C =
      (((1 / 2 : ℝ) * tensor3FrobSq (varTProd v Xk1 Yk1 - C) +
        (β / 2 : ℝ) * tensor3FrobSq (Q₁ - varTProd v (diffTensorLeft m p) C + (1 / β : ℝ) • S) +
        (μ / 2 : ℝ) * tensor3FrobSq (Q₂ - varTProd v C (diffTensorRight n p) + (1 / μ : ℝ) • T) +
        (ρ₃ / 2 : ℝ) * tensor3FrobSq (C - Ck)) : EReal) + obsIndicator Ω G C := rfl

/-- Complex extension of `sylvesterSolve` applied slicewise in the variable Fourier domain. -/
noncomputable def sylvesterSolveC {m n : ℕ} (ρ₃ β μ : ℝ)
    (R : Matrix (Fin m) (Fin n) ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  (sylvesterSolve ρ₃ β μ (R.map Complex.re)).map Complex.ofReal +
    Complex.I • (sylvesterSolve ρ₃ β μ (R.map Complex.im)).map Complex.ofReal

/-- ADMM closed-form `C`-update step from `(17)` via DCT-II Sylvester inversion and
`Ω`-overwrite. -/
noncomputable def admmCStepEq17 {m q n p : ℕ} (v : ℕ) (β μ ρ₃ : ℝ)
    (Ω : Set (Fin m × Fin n × Fin p)) (G : RealTensor3 m n p) (Xk1 : RealTensor3 m q p)
    (Yk1 : RealTensor3 q n p) (Ck Q₁ Q₂ S T : RealTensor3 m n p) : RealTensor3 m n p := by
  classical
  let Rbar := zdftAlongMode3 v (admmCRhs v β μ ρ₃ Xk1 Yk1 Ck Q₁ Q₂ S T)
  let Cbar : ComplexTensor3 m n v := fun i j l ↦ sylvesterSolveC ρ₃ β μ (frontalSlice Rbar l) i j
  exact fun i j k ↦ if (i, j, k) ∈ Ω then G i j k else (izdftAlongMode3 v p Cbar i j k).re

/-- Definitional formula for `admmCStepEq17`. -/
theorem admmCStepEq17_def {m q n p : ℕ} (v : ℕ) (β μ ρ₃ : ℝ)
    (Ω : Set (Fin m × Fin n × Fin p)) (G : RealTensor3 m n p) (Xk1 : RealTensor3 m q p)
    (Yk1 : RealTensor3 q n p) (Ck Q₁ Q₂ S T : RealTensor3 m n p) [DecidablePred (· ∈ Ω)] :
    admmCStepEq17 v β μ ρ₃ Ω G Xk1 Yk1 Ck Q₁ Q₂ S T =
      let Rbar := zdftAlongMode3 v (admmCRhs v β μ ρ₃ Xk1 Yk1 Ck Q₁ Q₂ S T)
      let Cbar : ComplexTensor3 m n v := fun i j l ↦
        sylvesterSolveC ρ₃ β μ (frontalSlice Rbar l) i j
      fun i j k ↦ if (i, j, k) ∈ Ω then G i j k else (izdftAlongMode3 v p Cbar i j k).re := by
  classical rw [admmCStepEq17]; ext i j k; split_ifs <;> rfl

/-- Existence and uniqueness of the global minimizer of `admmCSubObj` for `0 ≤ β, μ` and
`0 < ρ₃`. -/
theorem existsUnique_isMin_admmCSubObj {m q n p : ℕ} (v : ℕ) {β μ ρ₃ : ℝ}
    (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hρ₃ : 0 < ρ₃) (Ω : Set (Fin m × Fin n × Fin p))
    (G : RealTensor3 m n p) (Xk1 : RealTensor3 m q p) (Yk1 : RealTensor3 q n p)
    (Ck Q₁ Q₂ S T : RealTensor3 m n p) :
    ∃! Cstar : RealTensor3 m n p, ∀ C : RealTensor3 m n p,
      admmCSubObj v β μ ρ₃ Ω G Xk1 Yk1 Ck Q₁ Q₂ S T Cstar ≤
        admmCSubObj v β μ ρ₃ Ω G Xk1 Yk1 Ck Q₁ Q₂ S T C := by
  let f : RealTensor3 m n p → ℝ := fun C ↦
    (1 / 2 : ℝ) * tensor3FrobSq (varTProd v Xk1 Yk1 - C) +
      (β / 2 : ℝ) * tensor3FrobSq (Q₁ - varTProd v (diffTensorLeft m p) C + (1 / β : ℝ) • S) +
      (μ / 2 : ℝ) * tensor3FrobSq (Q₂ - varTProd v C (diffTensorRight n p) + (1 / μ : ℝ) • T) +
      (ρ₃ / 2 : ℝ) * tensor3FrobSq (C - Ck)
  refine existsUnique_isMin_ereal_feasible Ω G Ck f
    (admmCSubObj v β μ ρ₃ Ω G Xk1 Yk1 Ck Q₁ Q₂ S T) (fun _ ↦ rfl) ?_ hρ₃ ?_ ?_
  · refine (((continuous_const.mul (continuous_tensor3FrobSq.comp
      (continuous_const.sub continuous_id))).add
      (continuous_const.mul (continuous_tensor3FrobSq.comp
        ((continuous_const.sub (continuous_varTProd_right (diffTensorLeft m p))).add
          continuous_const)))).add
      (continuous_const.mul (continuous_tensor3FrobSq.comp
        ((continuous_const.sub (continuous_varTProd_left (diffTensorRight n p))).add
          continuous_const)))).add
      (continuous_const.mul (continuous_tensor3FrobSq.comp (continuous_id.sub continuous_const)))
  · intro C; dsimp [f]
    have h1 := mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)
      (tensor3FrobSq_nonneg (varTProd v Xk1 Yk1 - C))
    have h2 := mul_nonneg (by positivity : (0 : ℝ) ≤ β / 2)
      (tensor3FrobSq_nonneg (Q₁ - varTProd v (diffTensorLeft m p) C + (1 / β : ℝ) • S))
    have h3 := mul_nonneg (by positivity : (0 : ℝ) ≤ μ / 2)
      (tensor3FrobSq_nonneg (Q₂ - varTProd v C (diffTensorRight n p) + (1 / μ : ℝ) • T))
    linarith
  · intro U V; dsimp [f]
    have hab : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    have h1 : tensor3FrobSq (varTProd v Xk1 Yk1 - ((1 / 2 : ℝ) • U + (1 / 2 : ℝ) • V)) ≤
        (1 / 2 : ℝ) * tensor3FrobSq (varTProd v Xk1 Yk1 - U) +
        (1 / 2 : ℝ) * tensor3FrobSq (varTProd v Xk1 Yk1 - V) := by
      have ha : varTProd v Xk1 Yk1 - ((1 / 2 : ℝ) • U + (1 / 2 : ℝ) • V) =
          (1 / 2 : ℝ) • (varTProd v Xk1 Yk1 - U) + (1 / 2 : ℝ) • (varTProd v Xk1 Yk1 - V) := by
        calc varTProd v Xk1 Yk1 - ((1 / 2 : ℝ) • U + (1 / 2 : ℝ) • V)
            = ((1 / 2 : ℝ) + 1 / 2) • varTProd v Xk1 Yk1 - ((1 / 2 : ℝ) • U + (1 / 2 : ℝ) • V) := by
                rw [hab, one_smul]
          _ = _ := by rw [add_smul, smul_sub, smul_sub]; abel
      rw [ha]; exact tensor3FrobSq_convex_le (by norm_num) (by norm_num) hab _ _
    have h2 : tensor3FrobSq
        (Q₁ - varTProd v (diffTensorLeft m p) ((1 / 2 : ℝ) • U + (1 / 2 : ℝ) • V) +
          (1 / β : ℝ) • S) ≤
        (1 / 2 : ℝ) * tensor3FrobSq (Q₁ - varTProd v (diffTensorLeft m p) U + (1 / β : ℝ) • S) +
        (1 / 2 : ℝ) * tensor3FrobSq
          (Q₁ - varTProd v (diffTensorLeft m p) V + (1 / β : ℝ) • S) := by
      have ha : Q₁ - varTProd v (diffTensorLeft m p)
          ((1 / 2 : ℝ) • U + (1 / 2 : ℝ) • V) + (1 / β : ℝ) • S =
          (1 / 2 : ℝ) • (Q₁ - varTProd v (diffTensorLeft m p) U + (1 / β : ℝ) • S) +
          (1 / 2 : ℝ) • (Q₁ - varTProd v (diffTensorLeft m p) V + (1 / β : ℝ) • S) := by
        rw [varTProd_add_right, varTProd_smul_right, varTProd_smul_right]
        calc Q₁ - ((1 / 2 : ℝ) • varTProd v (diffTensorLeft m p) U +
              (1 / 2 : ℝ) • varTProd v (diffTensorLeft m p) V) + (1 / β : ℝ) • S
            = ((1 / 2 : ℝ) + 1 / 2) • (Q₁ + (1 / β : ℝ) • S) -
              ((1 / 2 : ℝ) • varTProd v (diffTensorLeft m p) U +
                (1 / 2 : ℝ) • varTProd v (diffTensorLeft m p) V) := by rw [hab, one_smul]; abel
          _ = _ := by rw [add_smul]; simp only [smul_add, smul_sub]; abel
      rw [ha]; exact tensor3FrobSq_convex_le (by norm_num) (by norm_num) hab _ _
    have h3 : tensor3FrobSq
        (Q₂ - varTProd v ((1 / 2 : ℝ) • U + (1 / 2 : ℝ) • V) (diffTensorRight n p) +
          (1 / μ : ℝ) • T) ≤
        (1 / 2 : ℝ) * tensor3FrobSq
          (Q₂ - varTProd v U (diffTensorRight n p) + (1 / μ : ℝ) • T) +
        (1 / 2 : ℝ) *
          tensor3FrobSq (Q₂ - varTProd v V (diffTensorRight n p) + (1 / μ : ℝ) • T) := by
      have ha : Q₂ - varTProd v
          ((1 / 2 : ℝ) • U + (1 / 2 : ℝ) • V) (diffTensorRight n p) + (1 / μ : ℝ) • T =
          (1 / 2 : ℝ) • (Q₂ - varTProd v U (diffTensorRight n p) + (1 / μ : ℝ) • T) +
          (1 / 2 : ℝ) • (Q₂ - varTProd v V (diffTensorRight n p) + (1 / μ : ℝ) • T) := by
        rw [varTProd_add_left, varTProd_smul_left, varTProd_smul_left]
        calc Q₂ - ((1 / 2 : ℝ) • varTProd v U (diffTensorRight n p) +
              (1 / 2 : ℝ) • varTProd v V (diffTensorRight n p)) + (1 / μ : ℝ) • T
            = ((1 / 2 : ℝ) + 1 / 2) • (Q₂ + (1 / μ : ℝ) • T) -
              ((1 / 2 : ℝ) • varTProd v U (diffTensorRight n p) +
                (1 / 2 : ℝ) • varTProd v V (diffTensorRight n p)) := by rw [hab, one_smul]; abel
          _ = _ := by rw [add_smul]; simp only [smul_add, smul_sub]; abel
      rw [ha]; exact tensor3FrobSq_convex_le (by norm_num) (by norm_num) hab _ _
    rw [frobSq_sub_midpoint]; nlinarith

private lemma re_izdftAlongMode3_linearMap {v m n p : ℕ} (hv : 0 < v) (hpv : p ≤ v)
    (L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ)
    (A : RealTensor3 m n p) (i₀ : Fin m) (j₀ : Fin n) (k : Fin p) :
    (izdftAlongMode3 v p (fun i j l ↦
      ((L ((frontalSlice (zdftAlongMode3 v A) l).map Complex.re)).map Complex.ofReal +
        Complex.I • (L ((frontalSlice (zdftAlongMode3 v A) l).map Complex.im)).map Complex.ofReal)
        i j) i₀ j₀ k).re = L (frontalSlice A k) i₀ j₀ := by
  let w : Fin v → ℂ := fun l ↦ (v : ℂ)⁻¹ * star (dftOmega v) ^ (l.1 * k.1)
  have h1 : (izdftAlongMode3 v p (fun i j l ↦
      ((L ((frontalSlice (zdftAlongMode3 v A) l).map Complex.re)).map Complex.ofReal +
        Complex.I • (L ((frontalSlice (zdftAlongMode3 v A) l).map Complex.im)).map Complex.ofReal)
        i j) i₀ j₀ k).re =
      (∑ l : Fin v, ((w l).re • L ((frontalSlice (zdftAlongMode3 v A) l).map Complex.re) -
        (w l).im • L ((frontalSlice (zdftAlongMode3 v A) l).map Complex.im))) i₀ j₀ := by
    rw [izdftAlongMode3_apply, zdftAdjMap_apply, Finset.mul_sum, Complex.re_sum]
    simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← mul_assoc]; dsimp [w]; simp [Complex.mul_re]
  rw [h1]
  have hlin : (∑ l : Fin v, ((w l).re • L ((frontalSlice (zdftAlongMode3 v A) l).map Complex.re) -
      (w l).im • L ((frontalSlice (zdftAlongMode3 v A) l).map Complex.im))) =
      L (∑ l : Fin v, ((w l).re • (frontalSlice (zdftAlongMode3 v A) l).map Complex.re -
        (w l).im • (frontalSlice (zdftAlongMode3 v A) l).map Complex.im)) := by
    simp_rw [map_sum, map_sub, map_smul]
  rw [hlin]
  have hmat : (∑ l : Fin v, ((w l).re • (frontalSlice (zdftAlongMode3 v A) l).map Complex.re -
      (w l).im • (frontalSlice (zdftAlongMode3 v A) l).map Complex.im)) = frontalSlice A k := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      frontalSlice_apply, smul_eq_mul]
    have hid := congrArg Complex.re (izdftAlongMode3_zdftAlongMode3_apply hv hpv A i j k)
    rw [izdftAlongMode3_apply, zdftAdjMap_apply, Finset.mul_sum, Complex.re_sum] at hid
    simpa [w, ← mul_assoc, Complex.mul_re] using hid
  rw [hmat]

private lemma frontalSlice_varTProd_transpose_diffTensorLeft {v m n p : ℕ} (hpv : p ≤ v)
    (A : RealTensor3 m n p) (k : Fin p) :
    frontalSlice (varTProd v (tensor3Transpose (diffTensorLeft m p)) A) k =
      (tvDiffMatrix m)ᵀ * frontalSlice A k := by
  have hne : NeZero p := ⟨(Nat.zero_lt_of_lt k.isLt).ne'⟩
  ext i j; rw [frontalSlice_apply, varTProd_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have ht : tubalScalar (tensor3Transpose (diffTensorLeft m p)) i s =
      (tvDiffMatrix m)ᵀ i s • tubalId p := by
    ext t; rw [tubalScalar_apply, tensor3Transpose_apply, tubalTranspose_def]
    dsimp only
    rw [tubalScalar_apply, diffTensorLeft_apply, Pi.smul_apply, tubalId_apply, smul_eq_mul,
      Matrix.transpose_apply]
    by_cases ht0 : t.1 = 0 <;> simp [ht0]; have := t.isLt; omega
  rw [ht, varVecProd_smul_left, tubalId_varVecProd hpv, Pi.smul_apply, smul_eq_mul,
    tubalScalar_apply, frontalSlice_apply]

private lemma frontalSlice_varTProd_transpose_diffTensorRight {v m n p : ℕ} (hpv : p ≤ v)
    (B : RealTensor3 m n p) (k : Fin p) :
    frontalSlice (varTProd v B (tensor3Transpose (diffTensorRight n p))) k =
      frontalSlice B k * tvDiffMatrix n := by
  have hne : NeZero p := ⟨(Nat.zero_lt_of_lt k.isLt).ne'⟩
  ext i j; rw [frontalSlice_apply, varTProd_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have ht : tubalScalar (tensor3Transpose (diffTensorRight n p)) s j =
      tvDiffMatrix n s j • tubalId p := by
    ext t; rw [tubalScalar_apply, tensor3Transpose_apply, tubalTranspose_def]
    dsimp only
    rw [tubalScalar_apply, diffTensorRight_apply, Pi.smul_apply, tubalId_apply, smul_eq_mul,
      Matrix.transpose_apply]
    by_cases ht0 : t.1 = 0 <;> simp [ht0]; have := t.isLt; omega
  rw [ht, varVecProd_smul_right, varVecProd_tubalId hpv, Pi.smul_apply, smul_eq_mul,
    tubalScalar_apply, frontalSlice_apply, mul_comm]

private lemma matrixInner_mul_left {a b c : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
    (A : Matrix (Fin b) (Fin c) ℝ) (B : Matrix (Fin a) (Fin c) ℝ) :
    ∑ i : Fin a, ∑ j : Fin c, (M * A) i j * B i j =
      ∑ r : Fin b, ∑ j : Fin c, A r j * (Mᵀ * B) r j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun i _ ↦ by ring

private lemma matrixInner_mul_right {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (M : Matrix (Fin b) (Fin c) ℝ) (B : Matrix (Fin a) (Fin c) ℝ) :
    ∑ i : Fin a, ∑ j : Fin c, (A * M) i j * B i j =
      ∑ i : Fin a, ∑ r : Fin b, A i r * (B * Mᵀ) i r := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sum3_swap_last {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    ∑ i : α, ∑ j : β, ∑ k : γ, f i j k = ∑ k : γ, ∑ i : α, ∑ j : β, f i j k := by
  calc ∑ i : α, ∑ j : β, ∑ k : γ, f i j k
      = ∑ i : α, ∑ k : γ, ∑ j : β, f i j k := Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ k : γ, ∑ i : α, ∑ j : β, f i j k := Finset.sum_comm

/-- When `Ω = ∅`, `0 < v`, `p ≤ v`, `0 < β`, `0 < μ`, `0 < ρ₃`, the closed-form formula
`admmCStepEq17` globally minimizes `admmCSubObj`. -/
theorem isMin_admmCSubObj_admmCStepEq17_of_empty {m q n p v : ℕ} (hv : 0 < v) (hpv : p ≤ v)
    {β μ ρ₃ : ℝ} (hβ : 0 < β) (hμ : 0 < μ) (hρ₃ : 0 < ρ₃) (G : RealTensor3 m n p)
    (Xk1 : RealTensor3 m q p) (Yk1 : RealTensor3 q n p) (Ck Q₁ Q₂ S T C : RealTensor3 m n p) :
    admmCSubObj v β μ ρ₃ ∅ G Xk1 Yk1 Ck Q₁ Q₂ S T
        (admmCStepEq17 v β μ ρ₃ ∅ G Xk1 Yk1 Ck Q₁ Q₂ S T) ≤
      admmCSubObj v β μ ρ₃ ∅ G Xk1 Yk1 Ck Q₁ Q₂ S T C := by
  let R := admmCRhs v β μ ρ₃ Xk1 Yk1 Ck Q₁ Q₂ S T
  let U := admmCStepEq17 v β μ ρ₃ ∅ G Xk1 Yk1 Ck Q₁ Q₂ S T
  let F : RealTensor3 m n p → ℝ := fun Z ↦
    (1 / 2 : ℝ) * tensor3FrobSq (varTProd v Xk1 Yk1 - Z) +
      (β / 2 : ℝ) * tensor3FrobSq (Q₁ - varTProd v (diffTensorLeft m p) Z + (1 / β : ℝ) • S) +
      (μ / 2 : ℝ) * tensor3FrobSq (Q₂ - varTProd v Z (diffTensorRight n p) + (1 / μ : ℝ) • T) +
      (ρ₃ / 2 : ℝ) * tensor3FrobSq (Z - Ck)
  have hobs (Z : RealTensor3 m n p) :
      admmCSubObj v β μ ρ₃ ∅ G Xk1 Yk1 Ck Q₁ Q₂ S T Z = (F Z : EReal) := by
    rw [admmCSubObj_def, obsIndicator_eq_zero_of_isTCTFFeasible (fun _ _ _ h ↦ absurd h id),
      add_zero]
    push_cast [F]; rfl
  rw [hobs U, hobs C, EReal.coe_le_coe_iff]
  let L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ :=
    { toFun := sylvesterSolve ρ₃ β μ
      map_add' := fun A B ↦ by
        ext i j
        simp only [sylvesterSolve_def, Matrix.mul_apply, Matrix.of_apply, Matrix.add_apply,
          Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [add_mul, mul_add, Finset.sum_add_distrib, add_div]
      map_smul' := fun c A ↦ by
        ext i j
        simp only [sylvesterSolve_def, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        have hsm : ∑ x : Fin n, ∑ x_1 : Fin m,
            (Matrix.dctTwoMatrix m)ᵀ s x_1 * (c * A x_1 x) * Matrix.dctTwoMatrix n x r =
            c * ∑ x : Fin n, ∑ x_1 : Fin m,
              (Matrix.dctTwoMatrix m)ᵀ s x_1 * A x_1 x * Matrix.dctTwoMatrix n x r := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x_1 _ ↦ by ring
        rw [hsm, mul_div_assoc]
        ring }
  have hU_eq (i : Fin m) (j : Fin n) (k : Fin p) :
      U i j k = sylvesterSolve ρ₃ β μ (frontalSlice R k) i j := by
    classical
    have hd :=
      congrFun (congrFun (congrFun (admmCStepEq17_def v β μ ρ₃ ∅ G Xk1 Yk1 Ck Q₁ Q₂ S T) i) j) k
    simp only [Set.mem_empty_iff_false, ↓reduceIte] at hd
    dsimp [U]; rw [hd]; exact re_izdftAlongMode3_linearMap hv hpv L R i j k
  have hsylv (k : Fin p) : sylvesterApply ρ₃ β μ (frontalSlice U k) = frontalSlice R k := by
    have hslice : frontalSlice U k = sylvesterSolve ρ₃ β μ (frontalSlice R k) := by
      ext i j; exact hU_eq i j k
    rw [hslice]; exact sylvesterApply_sylvesterSolve hρ₃.le hβ.le hμ.le _
  let qf : RealTensor3 m n p → ℝ := fun H ↦
    (1 / 2 : ℝ) * tensor3FrobSq H +
      (β / 2 : ℝ) * tensor3FrobSq (varTProd v (diffTensorLeft m p) H) +
      (μ / 2 : ℝ) * tensor3FrobSq (varTProd v H (diffTensorRight n p))
  have hquad : ∀ Z, F U ≤ F Z := (isMin_quad_pos_iff F qf hρ₃ U 0
    (fun H ↦ by dsimp [qf]; positivity [tensor3FrobSq_nonneg H,
      tensor3FrobSq_nonneg (varTProd v (diffTensorLeft m p) H),
      tensor3FrobSq_nonneg (varTProd v H (diffTensorRight n p))])
    (fun _ ↦ by simp only [qf, smul_zero, varTProd_zero_left, varTProd_zero_right,
      tensor3FrobSq_def, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, mul_zero, add_zero])
    fun H ↦ ?_).mpr rfl
  · exact hquad C
  · have ht0 : tensor3Inner (0 : RealTensor3 m n p) H = 0 := by simp [tensor3Inner_def]
    rw [ht0, zero_add]
    have h1 : (1 / 2 : ℝ) * tensor3FrobSq (varTProd v Xk1 Yk1 - (U + H)) -
        (1 / 2 : ℝ) * tensor3FrobSq (varTProd v Xk1 Yk1 - U) =
        tensor3Inner (U - varTProd v Xk1 Yk1) H + (1 / 2 : ℝ) * tensor3FrobSq H := by
      have ha : varTProd v Xk1 Yk1 - (U + H) = (varTProd v Xk1 Yk1 - U) + (-H) := by abel
      rw [ha, tensor3FrobSq_add_eq]
      have hn1 : tensor3FrobSq (-H) = tensor3FrobSq H := by simp [tensor3FrobSq_def]
      have hn2 : tensor3Inner (varTProd v Xk1 Yk1 - U) (-H) =
          tensor3Inner (U - varTProd v Xk1 Yk1) H := by
        simp only [tensor3Inner_def, Pi.sub_apply, Pi.neg_apply]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hn1, hn2]; ring
    have h4 : (ρ₃ / 2 : ℝ) * tensor3FrobSq ((U + H) - Ck) - (ρ₃ / 2 : ℝ) * tensor3FrobSq (U - Ck) =
        tensor3Inner (ρ₃ • (U - Ck)) H + (ρ₃ / 2 : ℝ) * tensor3FrobSq H := by
      have ha : (U + H) - Ck = (U - Ck) + H := by abel
      rw [ha, tensor3FrobSq_add_eq, tensor3Inner_smul_left]; ring
    have h2 : (β / 2 : ℝ) *
        tensor3FrobSq (Q₁ - varTProd v (diffTensorLeft m p) (U + H) + (1 / β : ℝ) • S) -
        (β / 2 : ℝ) *
        tensor3FrobSq (Q₁ - varTProd v (diffTensorLeft m p) U + (1 / β : ℝ) • S) =
        tensor3Inner (fun i j k ↦ (β • (Matrix.neumannLaplacian1D m * frontalSlice U k) -
          frontalSlice (varTProd v (tensor3Transpose (diffTensorLeft m p)) (β • Q₁ + S)) k) i j) H +
        (β / 2 : ℝ) * tensor3FrobSq (varTProd v (diffTensorLeft m p) H) := by
      let W : RealTensor3 m n p := Q₁ - varTProd v (diffTensorLeft m p) U + (1 / β : ℝ) • S
      have ha : Q₁ - varTProd v (diffTensorLeft m p) (U + H) + (1 / β : ℝ) • S =
          W + (-varTProd v (diffTensorLeft m p) H) := by
        dsimp [W]; rw [varTProd_add_right]; abel
      rw [ha, tensor3FrobSq_add_eq]
      have hn1 : tensor3FrobSq (-varTProd v (diffTensorLeft m p) H) =
          tensor3FrobSq (varTProd v (diffTensorLeft m p) H) := by simp [tensor3FrobSq_def]
      have hW_slice (k : Fin p) :
          β • frontalSlice W k =
            frontalSlice (β • Q₁ + S) k - β • (tvDiffMatrix m * frontalSlice U k) := by
        ext i j
        have hfl := congrFun (congrFun (frontalSlice_varTProd_diffTensorLeft hpv U k) i) j
        simp only [W, frontalSlice_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
          Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hfl ⊢
        rw [hfl]; field_simp [hβ.ne']; ring
      have hinner : β * tensor3Inner W (-varTProd v (diffTensorLeft m p) H) =
          tensor3Inner (fun i j k ↦ (β • (Matrix.neumannLaplacian1D m * frontalSlice U k) -
            frontalSlice (varTProd v (tensor3Transpose (diffTensorLeft m p))
              (β • Q₁ + S)) k) i j) H := by
        simp only [tensor3Inner_def, Finset.mul_sum]
        conv_lhs => rw [sum3_swap_last]
        conv_rhs => rw [sum3_swap_last]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hstep1 : ∑ i : Fin m, ∑ j : Fin n,
            β * (W i j k * (-varTProd v (diffTensorLeft m p) H) i j k) =
            -(∑ i : Fin m, ∑ j : Fin n,
              (tvDiffMatrix m * frontalSlice H k) i j * (β • frontalSlice W k) i j) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hfl := congrFun (congrFun (frontalSlice_varTProd_diffTensorLeft hpv H k) i) j
          simp only [frontalSlice_apply, Pi.neg_apply, Matrix.smul_apply, smul_eq_mul] at hfl ⊢
          rw [hfl]; ring
        rw [hstep1, matrixInner_mul_left, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hmul : (tvDiffMatrix m)ᵀ * (β • frontalSlice W k) =
            frontalSlice (varTProd v (tensor3Transpose (diffTensorLeft m p)) (β • Q₁ + S)) k -
              β • (Matrix.neumannLaplacian1D m * frontalSlice U k) := by
          rw [hW_slice k, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc,
            tvDiffMatrix_transpose_mul_self,
            frontalSlice_varTProd_transpose_diffTensorLeft hpv (β • Q₁ + S) k]
        have hij := congrFun (congrFun hmul i) j
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, frontalSlice_apply] at hij ⊢
        rw [hij]; ring
      rw [hn1]; linarith [hinner]
    have h3 : (μ / 2 : ℝ) *
        tensor3FrobSq (Q₂ - varTProd v (U + H) (diffTensorRight n p) + (1 / μ : ℝ) • T) -
        (μ / 2 : ℝ) *
        tensor3FrobSq (Q₂ - varTProd v U (diffTensorRight n p) + (1 / μ : ℝ) • T) =
        tensor3Inner (fun i j k ↦ (μ • (frontalSlice U k * Matrix.neumannLaplacian1D n) -
          frontalSlice (varTProd v (μ • Q₂ + T)
            (tensor3Transpose (diffTensorRight n p))) k) i j) H +
        (μ / 2 : ℝ) * tensor3FrobSq (varTProd v H (diffTensorRight n p)) := by
      let W₂ : RealTensor3 m n p := Q₂ - varTProd v U (diffTensorRight n p) + (1 / μ : ℝ) • T
      have ha : Q₂ - varTProd v (U + H) (diffTensorRight n p) + (1 / μ : ℝ) • T =
          W₂ + (-varTProd v H (diffTensorRight n p)) := by
        dsimp [W₂]; rw [varTProd_add_left]; abel
      rw [ha, tensor3FrobSq_add_eq]
      have hn1 : tensor3FrobSq (-varTProd v H (diffTensorRight n p)) =
          tensor3FrobSq (varTProd v H (diffTensorRight n p)) := by simp [tensor3FrobSq_def]
      have hW₂_slice (k : Fin p) :
          μ • frontalSlice W₂ k =
            frontalSlice (μ • Q₂ + T) k - μ • (frontalSlice U k * (tvDiffMatrix n)ᵀ) := by
        ext i j
        have hfr := congrFun (congrFun (frontalSlice_varTProd_diffTensorRight hpv U k) i) j
        simp only [W₂, frontalSlice_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
          Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hfr ⊢
        rw [hfr]; field_simp [hμ.ne']; ring
      have hinner : μ * tensor3Inner W₂ (-varTProd v H (diffTensorRight n p)) =
          tensor3Inner (fun i j k ↦ (μ • (frontalSlice U k * Matrix.neumannLaplacian1D n) -
            frontalSlice (varTProd v (μ • Q₂ + T)
              (tensor3Transpose (diffTensorRight n p))) k) i j) H := by
        simp only [tensor3Inner_def, Finset.mul_sum]
        conv_lhs => rw [sum3_swap_last]
        conv_rhs => rw [sum3_swap_last]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hstep1 : ∑ i : Fin m, ∑ j : Fin n,
            μ * (W₂ i j k * (-varTProd v H (diffTensorRight n p)) i j k) =
            -(∑ i : Fin m, ∑ j : Fin n,
              (frontalSlice H k * (tvDiffMatrix n)ᵀ) i j * (μ • frontalSlice W₂ k) i j) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hfr := congrFun (congrFun (frontalSlice_varTProd_diffTensorRight hpv H k) i) j
          simp only [frontalSlice_apply, Pi.neg_apply, Matrix.smul_apply, smul_eq_mul] at hfr ⊢
          rw [hfr]; ring
        rw [hstep1, matrixInner_mul_right, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hmul : (μ • frontalSlice W₂ k) * ((tvDiffMatrix n)ᵀ)ᵀ =
            frontalSlice (varTProd v (μ • Q₂ + T) (tensor3Transpose (diffTensorRight n p))) k -
              μ • (frontalSlice U k * Matrix.neumannLaplacian1D n) := by
          rw [Matrix.transpose_transpose, hW₂_slice k, Matrix.sub_mul, Matrix.smul_mul,
            Matrix.mul_assoc, tvDiffMatrix_transpose_mul_self,
            frontalSlice_varTProd_transpose_diffTensorRight hpv (μ • Q₂ + T) k]
        have hij := congrFun (congrFun hmul i) j
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, frontalSlice_apply] at hij ⊢
        rw [hij]; ring
      rw [hn1]; linarith [hinner]
    have hzero : tensor3Inner (U - varTProd v Xk1 Yk1 +
        (fun i j k ↦ (β • (Matrix.neumannLaplacian1D m * frontalSlice U k) -
          frontalSlice (varTProd v (tensor3Transpose (diffTensorLeft m p)) (β • Q₁ + S)) k) i j) +
        (fun i j k ↦ (μ • (frontalSlice U k * Matrix.neumannLaplacian1D n) -
          frontalSlice (varTProd v (μ • Q₂ + T) (tensor3Transpose (diffTensorRight n p))) k) i j) +
        ρ₃ • (U - Ck)) H = 0 := by
      have heq0 : U - varTProd v Xk1 Yk1 +
          (fun i j k ↦ (β • (Matrix.neumannLaplacian1D m * frontalSlice U k) -
            frontalSlice (varTProd v (tensor3Transpose (diffTensorLeft m p)) (β • Q₁ + S)) k) i j) +
          (fun i j k ↦ (μ • (frontalSlice U k * Matrix.neumannLaplacian1D n) -
            frontalSlice (varTProd v (μ • Q₂ + T)
              (tensor3Transpose (diffTensorRight n p))) k) i j) +
          ρ₃ • (U - Ck) = 0 := by
        ext i j k
        have hs := congrFun (congrFun (hsylv k) i) j
        dsimp [R] at hs
        simp only [sylvesterApply_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          frontalSlice_apply, admmCRhs_def, Pi.add_apply, Pi.smul_apply] at hs
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
          Matrix.sub_apply, Matrix.smul_apply, frontalSlice_apply]
        linarith
      rw [heq0]; simp [tensor3Inner_def]
    rw [tensor3Inner_add_left, tensor3Inner_add_left, tensor3Inner_add_left] at hzero
    dsimp [F, qf]; linarith

/-- Erratum counterexample showing that the ADMM overwrite step `(17)` does not minimize
`admmCSubObj` when `Ω ≠ ∅`, satisfying the standing hypotheses `m, n, p, v ≥ 1` and
`v = 2p - 1 > p` (`p = 2, v = 3`). -/
theorem erratum_admmC_eq17_false :
    let Ω : Set (Fin 2 × Fin 1 × Fin 2) := {(0, 0, 0)}
    let G : RealTensor3 2 1 2 := fun i _ k ↦ if i.1 = 0 ∧ k.1 = 0 then 2 else 0
    let Calt : RealTensor3 2 1 2 := fun i _ k ↦
      if i.1 = 0 ∧ k.1 = 0 then 2 else if i.1 = 1 ∧ k.1 = 0 then 1 else 0
    let C17 := admmCStepEq17 3 1 1 1 Ω G
      (0 : RealTensor3 2 1 2) (0 : RealTensor3 1 1 2) 0 0 0 0 0
    IsTCTFFeasible Ω G Calt ∧
      admmCSubObj 3 1 1 1 Ω G (0 : RealTensor3 2 1 2) (0 : RealTensor3 1 1 2) 0 0 0 0 0 Calt <
        admmCSubObj 3 1 1 1 Ω G (0 : RealTensor3 2 1 2) (0 : RealTensor3 1 1 2) 0 0 0 0 0 C17 := by
  intro Ω G Calt C17
  have hR0 : admmCRhs 3 1 1 1 (0 : RealTensor3 2 1 2) (0 : RealTensor3 1 1 2) 0 0 0 0 0 = 0 := by
    ext i j k; simp [admmCRhs_def, varTProd_zero_left, varTProd_zero_right]
  have hC17 : C17 = G := by
    classical
    have hd := admmCStepEq17_def 3 1 1 1 Ω G (0 : RealTensor3 2 1 2) (0 : RealTensor3 1 1 2)
      0 0 0 0 0
    change C17 = _ at hd
    rw [hR0] at hd
    have hs0 : sylvesterSolve (m := 2) (n := 1) 1 1 1 0 = 0 := by
      ext i j; simp [sylvesterSolve_def, Matrix.mul_apply]
    have hsc0 : sylvesterSolveC (m := 2) (n := 1) 1 1 1 0 = 0 := by
      simp [sylvesterSolveC, Matrix.map_zero, hs0]
    have hzd0 : zdftAlongMode3 3 (0 : RealTensor3 2 1 2) = 0 := by
      ext a b c; simp [zdftAlongMode3_apply]
    have hslice (l : Fin 3) : frontalSlice (zdftAlongMode3 3 (0 : RealTensor3 2 1 2)) l = 0 := by
      rw [hzd0]; rfl
    have hpt (i : Fin 2) (j : Fin 1) (k : Fin 2) :
        C17 i j k = if (i, j, k) ∈ Ω then G i j k else 0 := by
      have hi := congrFun (congrFun (congrFun hd i) j) k
      simpa only [hslice, hsc0, izdftAlongMode3_apply, zdftAdjMap_apply, Matrix.zero_apply,
        mul_zero, Finset.sum_const_zero, Complex.zero_re] using hi
    ext i j k; rw [hpt]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [Ω, G]
  have hfeas_alt : IsTCTFFeasible Ω G Calt := fun i j k h ↦ by
    simp only [Ω, Set.mem_singleton_iff, Prod.ext_iff] at h
    rcases h with ⟨rfl, rfl, rfl⟩; simp [G, Calt]
  have hfeas_G : IsTCTFFeasible Ω G G := isTCTFFeasible_self Ω G
  have hD2 : diffTensorRight 1 2 = 0 := by
    ext i j k; fin_cases i; fin_cases j; fin_cases k <;>
      simp [diffTensorRight_apply, tvDiffMatrix_apply]
  have hD1_alt : varTProd 3 (diffTensorLeft 2 2) Calt =
      fun i _ k ↦ if i.1 = 1 ∧ k.1 = 0 then -1 else 0 := by
    ext i j k; change frontalSlice (varTProd 3 (diffTensorLeft 2 2) Calt) k i j = _
    rw [frontalSlice_varTProd_diffTensorLeft (by decide)]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [Matrix.mul_apply, tvDiffMatrix_apply, Calt, Fin.sum_univ_two]
    norm_num
  have hD1_G : varTProd 3 (diffTensorLeft 2 2) G =
      fun i _ k ↦ if i.1 = 1 ∧ k.1 = 0 then -2 else 0 := by
    ext i j k; change frontalSlice (varTProd 3 (diffTensorLeft 2 2) G) k i j = _
    rw [frontalSlice_varTProd_diffTensorLeft (by decide)]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [Matrix.mul_apply, tvDiffMatrix_apply, G]
  refine ⟨hfeas_alt, ?_⟩
  rw [hC17, admmCSubObj_def, admmCSubObj_def, obsIndicator_eq_zero_of_isTCTFFeasible hfeas_alt,
    obsIndicator_eq_zero_of_isTCTFFeasible hfeas_G, add_zero, add_zero]
  simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_lt_coe_iff]
  simp only [zero_sub, smul_zero, add_zero, sub_zero, hD2, varTProd_zero_right,
    hD1_alt, hD1_G, tensor3FrobSq_def, Fin.sum_univ_two, Fin.sum_univ_one, Calt, G]
  norm_num

/-- ADMM dual multiplier update `(9)`: `S = S + β (Q₁ - D₁ *_v C)`. -/
noncomputable def admmSUpdate {m n p : ℕ} (v : ℕ) (β : ℝ)
    (C Q₁ S : RealTensor3 m n p) : RealTensor3 m n p :=
  S + β • (Q₁ - varTProd v (diffTensorLeft m p) C)

/-- Definitional formula for `admmSUpdate`. -/
theorem admmSUpdate_def {m n p : ℕ} (v : ℕ) (β : ℝ) (C Q₁ S : RealTensor3 m n p) :
    admmSUpdate v β C Q₁ S = S + β • (Q₁ - varTProd v (diffTensorLeft m p) C) := rfl

/-- ADMM dual multiplier update `(10)`: `T = T + μ (Q₂ - C *_v D₂)`. -/
noncomputable def admmTUpdate {m n p : ℕ} (v : ℕ) (μ : ℝ)
    (C Q₂ T : RealTensor3 m n p) : RealTensor3 m n p :=
  T + μ • (Q₂ - varTProd v C (diffTensorRight n p))

/-- Definitional formula for `admmTUpdate`. -/
theorem admmTUpdate_def {m n p : ℕ} (v : ℕ) (μ : ℝ) (C Q₂ T : RealTensor3 m n p) :
    admmTUpdate v μ C Q₂ T = T + μ • (Q₂ - varTProd v C (diffTensorRight n p)) := rfl

/-- One inner ADMM cycle `(6)`–`(10)` combining `(11)`, `(12)`, `(17)`, `(9)`, and `(10)`
on `(Q₁, Q₂, C, S, T)`. -/
noncomputable def admmInnerStep {m q n p : ℕ} (v : ℕ) (α₁ α₂ β μ ρ₃ : ℝ)
    (Ω : Set (Fin m × Fin n × Fin p)) (G : RealTensor3 m n p) (Xk1 : RealTensor3 m q p)
    (Yk1 : RealTensor3 q n p) (Ck : RealTensor3 m n p)
    (state : RealTensor3 m n p × RealTensor3 m n p × RealTensor3 m n p ×
      RealTensor3 m n p × RealTensor3 m n p) :
    RealTensor3 m n p × RealTensor3 m n p × RealTensor3 m n p ×
      RealTensor3 m n p × RealTensor3 m n p :=
  let C := state.2.2.1
  let S := state.2.2.2.1
  let T := state.2.2.2.2
  let Q₁ := tensor3SoftThreshold (α₁ / β) (varTProd v (diffTensorLeft m p) C - (1 / β : ℝ) • S)
  let Q₂ := tensor3SoftThreshold (α₂ / μ) (varTProd v C (diffTensorRight n p) - (1 / μ : ℝ) • T)
  let C1 := admmCStepEq17 v β μ ρ₃ Ω G Xk1 Yk1 Ck Q₁ Q₂ S T
  let S1 := admmSUpdate v β C1 Q₁ S
  let T1 := admmTUpdate v μ C1 Q₂ T
  (Q₁, Q₂, C1, S1, T1)

/-- The `C`-iterate of `admmInnerStep` satisfies `IsTCTFFeasible Ω G`. -/
theorem isTCTFFeasible_admmInnerStep {m q n p : ℕ} (v : ℕ) (α₁ α₂ β μ ρ₃ : ℝ)
    (Ω : Set (Fin m × Fin n × Fin p)) (G : RealTensor3 m n p) (Xk1 : RealTensor3 m q p)
    (Yk1 : RealTensor3 q n p) (Ck : RealTensor3 m n p)
    (state : RealTensor3 m n p × RealTensor3 m n p × RealTensor3 m n p ×
      RealTensor3 m n p × RealTensor3 m n p) :
    IsTCTFFeasible Ω G (admmInnerStep v α₁ α₂ β μ ρ₃ Ω G Xk1 Yk1 Ck state).2.2.1 := by
  classical
  intro i j k hmem
  dsimp [admmInnerStep]
  rw [admmCStepEq17_def]
  simp [hmem]

/-- The `Q₁`-iterate of `admmInnerStep` globally minimizes `admmQ1SubObj`. -/
theorem isMin_admmQ1SubObj_admmInnerStep {m q n p : ℕ} (v : ℕ) {α₁ β : ℝ} (hα₁ : 0 ≤ α₁)
    (hβ : 0 < β) (α₂ μ ρ₃ : ℝ) (Ω : Set (Fin m × Fin n × Fin p)) (G : RealTensor3 m n p)
    (Xk1 : RealTensor3 m q p) (Yk1 : RealTensor3 q n p) (Ck : RealTensor3 m n p)
    (state : RealTensor3 m n p × RealTensor3 m n p × RealTensor3 m n p ×
      RealTensor3 m n p × RealTensor3 m n p) (Q₁ : RealTensor3 m n p) :
    admmQ1SubObj v α₁ β state.2.2.1
        (admmInnerStep v α₁ α₂ β μ ρ₃ Ω G Xk1 Yk1 Ck state).1 state.2.2.2.1 ≤
      admmQ1SubObj v α₁ β state.2.2.1 Q₁ state.2.2.2.1 :=
  (isMin_admmQ1SubObj_iff v hα₁ hβ state.2.2.1 _ state.2.2.2.1).mpr rfl Q₁

/-- The `Q₂`-iterate of `admmInnerStep` globally minimizes `admmQ2SubObj`. -/
theorem isMin_admmQ2SubObj_admmInnerStep {m q n p : ℕ} (v : ℕ) {α₂ μ : ℝ} (hα₂ : 0 ≤ α₂)
    (hμ : 0 < μ) (α₁ β ρ₃ : ℝ) (Ω : Set (Fin m × Fin n × Fin p)) (G : RealTensor3 m n p)
    (Xk1 : RealTensor3 m q p) (Yk1 : RealTensor3 q n p) (Ck : RealTensor3 m n p)
    (state : RealTensor3 m n p × RealTensor3 m n p × RealTensor3 m n p ×
      RealTensor3 m n p × RealTensor3 m n p) (Q₂ : RealTensor3 m n p) :
    admmQ2SubObj v α₂ μ state.2.2.1
        (admmInnerStep v α₁ α₂ β μ ρ₃ Ω G Xk1 Yk1 Ck state).2.1 state.2.2.2.2 ≤
      admmQ2SubObj v α₂ μ state.2.2.1 Q₂ state.2.2.2.2 :=
  (isMin_admmQ2SubObj_iff v hα₂ hμ state.2.2.1 _ state.2.2.2.2).mpr rfl Q₂

end ADMMSubproblems

/-! ### Section 4: Numerical Image Quality Indicators (PSNR and SSIM) -/

section NumericalIndicators

/-- Sample mean `μ_C = (m n p)⁻¹ ∑_{i,j,k} C(i, j, k)`. -/
noncomputable def tensor3Mean {m n p : ℕ} (C : RealTensor3 m n p) : ℝ :=
  (∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin p, C i j k) / ((m * n * p : ℕ) : ℝ)

/-- Definitional formula for `tensor3Mean`. -/
theorem tensor3Mean_def {m n p : ℕ} (C : RealTensor3 m n p) :
    tensor3Mean C = (∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin p, C i j k) / ((m * n * p : ℕ) : ℝ) :=
  rfl

/-- Sample variance `σ_C² = (m n p)⁻¹ ∑_{i,j,k} (C(i, j, k) - μ_C)²`. -/
noncomputable def tensor3Var {m n p : ℕ} (C : RealTensor3 m n p) : ℝ :=
  let μ := tensor3Mean C
  (∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin p, (C i j k - μ) ^ 2) / ((m * n * p : ℕ) : ℝ)

/-- Definitional formula for `tensor3Var`. -/
theorem tensor3Var_def {m n p : ℕ} (C : RealTensor3 m n p) :
    tensor3Var C = (∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin p, (C i j k - tensor3Mean C) ^ 2) /
      ((m * n * p : ℕ) : ℝ) := rfl

/-- Sample standard deviation `σ_C = √(tensor3Var C)`. -/
noncomputable def tensor3Std {m n p : ℕ} (C : RealTensor3 m n p) : ℝ :=
  Real.sqrt (tensor3Var C)

/-- Definitional formula for `tensor3Std`. -/
theorem tensor3Std_def {m n p : ℕ} (C : RealTensor3 m n p) :
    tensor3Std C = Real.sqrt (tensor3Var C) := rfl

/-- Sample covariance
`σ_{C, C_true} = (m n p)⁻¹ ∑_{i,j,k} (C(i,j,k) - μ_C)(C_true(i,j,k) - μ_{C_true})`. -/
noncomputable def tensor3Cov {m n p : ℕ} (C Ctrue : RealTensor3 m n p) : ℝ :=
  let μ₁ := tensor3Mean C
  let μ₂ := tensor3Mean Ctrue
  (∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin p, (C i j k - μ₁) * (Ctrue i j k - μ₂)) /
    ((m * n * p : ℕ) : ℝ)

/-- Definitional formula for `tensor3Cov`. -/
theorem tensor3Cov_def {m n p : ℕ} (C Ctrue : RealTensor3 m n p) :
    tensor3Cov C Ctrue =
      (∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin p,
        (C i j k - tensor3Mean C) * (Ctrue i j k - tensor3Mean Ctrue)) /
        ((m * n * p : ℕ) : ℝ) := rfl

/-- Peak Signal-to-Noise Ratio `PSNR = 10 log₁₀(m n p ‖C_true‖_∞² / ‖C - C_true‖_F²)`. -/
noncomputable def psnr {m n p : ℕ} (C Ctrue : RealTensor3 m n p) : ℝ :=
  10 * Real.logb 10 (((m * n * p : ℕ) : ℝ) * tensor3InfNorm Ctrue ^ 2 / tensor3FrobSq (C - Ctrue))

/-- Definitional formula for `psnr`. -/
theorem psnr_def {m n p : ℕ} (C Ctrue : RealTensor3 m n p) :
    psnr C Ctrue = 10 * Real.logb 10
      (((m * n * p : ℕ) : ℝ) * tensor3InfNorm Ctrue ^ 2 / tensor3FrobSq (C - Ctrue)) := rfl

/-- Structural Similarity Index `SSIM` implementing the displayed formula of Section 4 verbatim:
`(2 μ_C μ_{C_true})(2 σ_{C, C_true} + c₂) / ((μ_C² μ_{C_true}² + c₁)(σ_C² + σ_{C_true}² + c₂))`. -/
noncomputable def ssim {m n p : ℕ} (c₁ c₂ : ℝ) (C Ctrue : RealTensor3 m n p) : ℝ :=
  let μ₁ := tensor3Mean C
  let μ₂ := tensor3Mean Ctrue
  let v₁ := tensor3Var C
  let v₂ := tensor3Var Ctrue
  let cov := tensor3Cov C Ctrue
  (2 * μ₁ * μ₂) * (2 * cov + c₂) / ((μ₁ ^ 2 * μ₂ ^ 2 + c₁) * (v₁ + v₂ + c₂))

/-- Definitional formula for `ssim`. -/
theorem ssim_def {m n p : ℕ} (c₁ c₂ : ℝ) (C Ctrue : RealTensor3 m n p) :
    ssim c₁ c₂ C Ctrue =
      (2 * tensor3Mean C * tensor3Mean Ctrue) * (2 * tensor3Cov C Ctrue + c₂) /
        ((tensor3Mean C ^ 2 * tensor3Mean Ctrue ^ 2 + c₁) *
          (tensor3Var C + tensor3Var Ctrue + c₂)) := rfl

/-- Symmetry of `ssim` in its two tensor arguments. -/
theorem ssim_comm {m n p : ℕ} (c₁ c₂ : ℝ) (C Ctrue : RealTensor3 m n p) :
    ssim c₁ c₂ C Ctrue = ssim c₁ c₂ Ctrue C := by
  have hcov : tensor3Cov C Ctrue = tensor3Cov Ctrue C := by
    simp only [tensor3Cov_def]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  simp only [ssim_def, hcov]; ring

end NumericalIndicators

/-! ### Algorithm 1: The VTCTF-TV Iterative Scheme -/

section AlgorithmVTCTFTV

/-- Relative Frobenius change `‖C^{k+1} - C^k‖_F^2 / ‖C^{k+1}‖_F^2` in Step 4 of Algorithm 1. -/
noncomputable def vtctfTVRelChange {m n p : ℕ} (Ck Ck1 : RealTensor3 m n p) : ℝ :=
  tensor3FrobSq (Ck1 - Ck) / tensor3FrobSq Ck1

/-- Definitional formula for `vtctfTVRelChange`. -/
theorem vtctfTVRelChange_def {m n p : ℕ} (Ck Ck1 : RealTensor3 m n p) :
    vtctfTVRelChange Ck Ck1 = tensor3FrobSq (Ck1 - Ck) / tensor3FrobSq Ck1 := rfl

/-- Termination criterion `‖C^{k+1} - C^k‖_F^2 / ‖C^{k+1}‖_F^2 ≤ ε` in Step 4 of Algorithm 1. -/
def vtctfTVStopCrit {m n p : ℕ} (ε : ℝ) (Ck Ck1 : RealTensor3 m n p) : Prop :=
  vtctfTVRelChange Ck Ck1 ≤ ε

/-- Definitional formula for `vtctfTVStopCrit`. -/
theorem vtctfTVStopCrit_def {m n p : ℕ} (ε : ℝ) (Ck Ck1 : RealTensor3 m n p) :
    vtctfTVStopCrit ε Ck Ck1 = (vtctfTVRelChange Ck Ck1 ≤ ε) := rfl

/-- One outer iteration of Algorithm 1 (`VTCTF-TV`):
1. `X^{k+1} = argmin_X pamXSubObj v α₁ α₂ ρ₁ X^k Y^k C^k` (implemented at `v = p` by `(3)`),
2. `Y^{k+1} = argmin_Y pamYSubObj v α₁ α₂ ρ₂ X^{k+1} Y^k C^k` (implemented at `v = p` by `(4)`),
3. `C^{k+1}` updated via the closed-form step `admmCStepEq17` (`(17)`). -/
noncomputable def vtctfTVAlgoStep {m q n p : ℕ} (v : ℕ) (α₁ α₂ β μ : ℝ) {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (ρ₃ : ℝ) (Ω : Set (Fin m × Fin n × Fin p))
    (G : RealTensor3 m n p) (state : RealTensor3 m q p × RealTensor3 q n p × RealTensor3 m n p) :
    RealTensor3 m q p × RealTensor3 q n p × RealTensor3 m n p :=
  let Xk := state.1
  let Yk := state.2.1
  let Ck := state.2.2
  let Xk1 := Classical.choose (existsUnique_isMin_pamXSubObj v α₁ α₂ hρ₁ Xk Yk Ck)
  let Yk1 := Classical.choose (existsUnique_isMin_pamYSubObj v α₁ α₂ hρ₂ Xk1 Yk Ck)
  let Q₁ := tensor3SoftThreshold (α₁ / β) (varTProd v (diffTensorLeft m p) Ck)
  let Q₂ := tensor3SoftThreshold (α₂ / μ) (varTProd v Ck (diffTensorRight n p))
  let Ck1 := admmCStepEq17 v β μ ρ₃ Ω G Xk1 Yk1 Ck Q₁ Q₂ 0 0
  (Xk1, Yk1, Ck1)

/-- Every `vtctfTVAlgoStep` produces a `C^{k+1}` satisfying the observation constraint
`C^{k+1}_Ω = G_Ω`. -/
theorem isTCTFFeasible_vtctfTVAlgoStep {m q n p : ℕ} (v : ℕ) (α₁ α₂ β μ : ℝ) {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (ρ₃ : ℝ) (Ω : Set (Fin m × Fin n × Fin p))
    (G : RealTensor3 m n p) (state : RealTensor3 m q p × RealTensor3 q n p × RealTensor3 m n p) :
    IsTCTFFeasible Ω G
      (vtctfTVAlgoStep v α₁ α₂ β μ hρ₁ hρ₂ ρ₃ Ω G state).2.2 := by
  classical
  intro i j k hmem
  dsimp [vtctfTVAlgoStep]
  rw [admmCStepEq17_def]
  simp [hmem]

end AlgorithmVTCTFTV

end Papers.arxiv_2305_07837
