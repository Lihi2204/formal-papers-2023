module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Brugnano, Gianmarco Gurioli, Felice
   Iavernaro, "A shooting-Newton procedure for solving fractional terminal value problems",
   arXiv:2312.08516v5, https://arxiv.org/abs/2312.08516, DOI:
   https://doi.org/10.1016/j.amc.2024.129164. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2312_08516.DiscretizationDefs

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Piecewise Quasi-Polynomial `FHBVM(k, s)` Discretization and Stage Well-Posedness

Establishes shifted Jacobi basis orthonormality, endpoint fractional integrals, nodal continuity,
Gauss–Jacobi quadrature exactness, Kronecker block-system representations, and Banach contraction
well-posedness of `FHBVM(k, s)` for `arXiv:2312.08516v5` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2312.08516».intervalIntegral_fhbvmWeight`,
  `Papers.«arxiv-2312.08516».integral_fhbvmWeight_mul_fhbvmBasisPoly`,
  `Papers.«arxiv-2312.08516».integral_fhbvmBasisPoly_one_mul`.
- `Papers.«arxiv-2312.08516».fhbvmBasisRL_one`, `Papers.«arxiv-2312.08516».fhbvmMemoryKernel_one`,
  `Papers.«arxiv-2312.08516».fhbvmQuasiPoly_one`,
  `Papers.«arxiv-2312.08516».fhbvmQuasiPoly_succ_zero`,
  `Papers.«arxiv-2312.08516».fhbvmVarQuasiPoly_succ_zero`.
- `Papers.«arxiv-2312.08516».integral_fhbvmWeight_mul_eq_sum_fhbvmQuadWeight`,
  `Papers.«arxiv-2312.08516».transpose_fhbvmEvalMat_mul_fhbvmWeightDiag_mul_self`,
  `Papers.«arxiv-2312.08516».isFHBVMStageSolution_iff_kronecker`,
  `Papers.«arxiv-2312.08516».isFHBVMVariationalStageSolution_iff_kronecker`.
- `Papers.«arxiv-2312.08516».existsUnique_isFHBVMStageSolution`,
  `Papers.«arxiv-2312.08516».existsUnique_isFHBVMVariationalStageSolution`,
  `Papers.«arxiv-2312.08516».unexponentiatedStageIter_counterexample`.

## Source correspondence

- `ShootingNewton5.tex` (`arXiv:2312.08516v5`): Section 3.1
  (`\label{sign}`–`\label{PsiT}`, Definition 1 `\label{fhbvm}`, Remark 4 `\label{noncosta}`,
  Remark 5) and Section 4 (line 683 stage fixed-point display).

## Formalization notes

In `ShootingNewton5.tex` (`arXiv:2312.08516v5`, line 683), the
unnumbered fixed-point display writes $h_n \mathcal{I}_s^\alpha \otimes I_m \bm{\gamma}^{n, j}$
with unexponentiated $h_n$ rather than $h_n^\alpha$ as in `\label{vform}` (line 554).
`unexponentiatedStageIter_counterexample` shows on a smooth scalar linear step that the
unexponentiated map has a strictly distinct unique fixed point from `IsFHBVMStageSolution`.
-/

public section

namespace Papers.arxiv_2312_08516

open Filter MeasureTheory Polynomial Set
open scoped Kronecker Matrix Matrix.Norms.L2Operator NNReal Topology

/-! ### Shifted Weight and Orthonormal Jacobi Polynomial Basis on `[0, 1]` -/

private lemma intervalIntegral_fhbvmWeight_comp_two_mul_sub_one {α : ℝ} (hα : 0 < α) (h : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..1, fhbvmWeight α x * h (2 * x - 1) =
      (α / (2 : ℝ) ^ α) * ∫ u in (-1 : ℝ)..1, jacobiWeight (α - 1) 0 u * h u := by
  have hae : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 → fhbvmWeight α x * h (2 * x - 1) =
      (α / (2 : ℝ) ^ (α - 1)) * (jacobiWeight (α - 1) 0 (2 * x - 1) * h (2 * x - 1)) := by
    filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ 1 by rw [ae_iff]; simp] with x hx1 hx
    rw [uIoc_of_le zero_le_one] at hx
    have hsub : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_ne hx.2 hx1)
    rw [fhbvmWeight_apply, jacobiWeight_def, show 1 - (2 * x - 1) = 2 * (1 - x) by ring,
      Real.mul_rpow zero_le_two hsub.le, Real.rpow_zero, mul_one]
    field_simp [(Real.rpow_pos_of_pos two_pos (α - 1)).ne']
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul]
  have hcomp := intervalIntegral.integral_comp_mul_sub (fun u ↦ jacobiWeight (α - 1) 0 u * h u)
    (a := (0 : ℝ)) (b := 1) (c := (2 : ℝ)) (by norm_num) (d := 1)
  rw [show 2 * (0 : ℝ) - 1 = -1 by norm_num, show 2 * (1 : ℝ) - 1 = 1 by norm_num,
    smul_eq_mul] at hcomp
  rw [hcomp, ← mul_assoc]; congr 1
  rw [show (2 : ℝ) ^ α = (2 : ℝ) ^ (α - 1) * 2 by
    rw [← Real.rpow_add_one two_pos.ne', sub_add_cancel]]
  field_simp [(Real.rpow_pos_of_pos two_pos (α - 1)).ne']

private lemma jacobiNormSq_fhbvm_param {α : ℝ} (hα : 0 < α) (j : ℕ) :
    jacobiNormSq (α - 1) 0 j = (2 : ℝ) ^ α / (2 * (j : ℝ) + α) := by
  rw [jacobiNormSq_eq (by linarith) neg_one_lt_zero j (Or.inr (by linarith)),
    show α - 1 + 0 + 1 = α by ring, show 2 * (j : ℝ) + (α - 1) + 0 + 1 = 2 * (j : ℝ) + α by ring,
    show (j : ℝ) + (α - 1) + 1 = (j : ℝ) + α by ring, show (j : ℝ) + 0 + 1 = (j : ℝ) + 1 by ring,
    show (j : ℝ) + (α - 1) + 0 + 1 = (j : ℝ) + α by ring, Real.Gamma_nat_eq_factorial,
    div_self (mul_ne_zero (Real.Gamma_pos_of_pos (by positivity)).ne'
      (Nat.cast_ne_zero.mpr j.factorial_ne_zero)), mul_one]

/-- Unit-mass normalization of `fhbvmWeight α` as an interval integral on `[0, 1]` for `0 < α`. -/
theorem intervalIntegral_fhbvmWeight {α : ℝ} (hα : 0 < α) :
    ∫ x in (0 : ℝ)..1, fhbvmWeight α x = 1 := by
  have h := intervalIntegral_fhbvmWeight_comp_two_mul_sub_one hα (fun _ ↦ 1)
  have hint : ∫ u in (-1 : ℝ)..1, jacobiWeight (α - 1) 0 u * 1 = jacobiNormSq (α - 1) 0 0 := by
    simp [jacobiNormSq_def, jacobiPoly_zero]
  simp only [mul_one] at h hint
  rw [h, hint, jacobiNormSq_fhbvm_param hα 0]; simp only [Nat.cast_zero, mul_zero, zero_add]
  field_simp [(Real.rpow_pos_of_pos two_pos α).ne', hα.ne']

/-- Unit-mass normalization of `fhbvmWeight α` on `(0, 1)` for `0 < α`. -/
theorem integral_fhbvmWeight_Ioo {α : ℝ} (hα : 0 < α) :
    ∫ x in Ioo (0 : ℝ) 1, fhbvmWeight α x = 1 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral_fhbvmWeight hα

/-- For `0 < α`, the degree-`0` shifted Jacobi basis polynomial `fhbvmBasisPoly α 0` is `1`. -/
theorem fhbvmBasisPoly_zero {α : ℝ} (hα : 0 < α) : fhbvmBasisPoly α 0 = 1 := by
  rw [fhbvmBasisPoly_def, show (2 * ((0 : ℕ) : ℝ) + α) / α = 1 by simp [div_self hα.ne'],
    Real.sqrt_one, map_one, one_mul, jacobiPoly_zero, one_comp]

/-- Pointwise evaluation of `fhbvmBasisPoly α 0` equals `1` for `0 < α`. -/
theorem eval_fhbvmBasisPoly_zero {α : ℝ} (hα : 0 < α) (x : ℝ) :
    (fhbvmBasisPoly α 0).eval x = 1 := by rw [fhbvmBasisPoly_zero hα, eval_one]

/-- Exact polynomial degree `(fhbvmBasisPoly α j).natDegree = j` for `0 < α`. -/
theorem natDegree_fhbvmBasisPoly {α : ℝ} (hα : 0 < α) (j : ℕ) :
    (fhbvmBasisPoly α j).natDegree = j := by
  have hlin : (C (2 : ℝ) * X - 1 : ℝ[X]).natDegree = 1 := by
    rw [← C_1, natDegree_sub_C, natDegree_C_mul_X _ (by norm_num)]
  rw [fhbvmBasisPoly_def, natDegree_C_mul (Real.sqrt_pos_of_pos (div_pos (by positivity) hα)).ne',
    natDegree_comp, natDegree_jacobiPoly_of_gt_neg_one (by linarith) neg_one_lt_zero j, hlin,
    mul_one]

/-- Continuous `L²([0, 1], fhbvmWeight α)` orthonormality of `fhbvmBasisPoly α` for `0 < α`. -/
theorem integral_fhbvmWeight_mul_fhbvmBasisPoly {α : ℝ} (hα : 0 < α) (i j : ℕ) :
    ∫ x in (0 : ℝ)..1,
        fhbvmWeight α x * (fhbvmBasisPoly α i).eval x * (fhbvmBasisPoly α j).eval x =
      if i = j then 1 else 0 := by
  let ci := Real.sqrt ((2 * (i : ℝ) + α) / α); let cj := Real.sqrt ((2 * (j : ℝ) + α) / α)
  let g : ℝ → ℝ := fun u ↦ (jacobiPoly ℝ (α - 1) 0 i).eval u * (jacobiPoly ℝ (α - 1) 0 j).eval u
  rw [intervalIntegral.integral_congr fun x _ ↦
      show fhbvmWeight α x * (fhbvmBasisPoly α i).eval x * (fhbvmBasisPoly α j).eval x =
        (ci * cj) * (fhbvmWeight α x * g (2 * x - 1)) by
        simp only [eval_fhbvmBasisPoly, ci, cj, g]; ring,
    intervalIntegral.integral_const_mul, intervalIntegral_fhbvmWeight_comp_two_mul_sub_one hα g]
  split_ifs with hij
  · subst hij
    have hsq : ∫ u in (-1 : ℝ)..1, jacobiWeight (α - 1) 0 u * g u = jacobiNormSq (α - 1) 0 i := by
      simp [jacobiNormSq_def, g, sq]
    rw [hsq, jacobiNormSq_fhbvm_param hα i, ← mul_assoc,
      show ci * ci = (2 * (i : ℝ) + α) / α from
        Real.mul_self_sqrt (div_nonneg (by positivity) hα.le)]
    field_simp [(Real.rpow_pos_of_pos two_pos α).ne', hα.ne',
      (show 2 * (i : ℝ) + α ≠ 0 by positivity)]
  · have hzero : ∫ u in (-1 : ℝ)..1, jacobiWeight (α - 1) 0 u * g u = 0 := by
      rw [show (fun u ↦ jacobiWeight (α - 1) 0 u * g u) = fun u ↦ (1 - u) ^ (α - 1) *
          (1 + u) ^ (0 : ℝ) * (jacobiPoly ℝ (α - 1) 0 i).eval u *
          (jacobiPoly ℝ (α - 1) 0 j).eval u by ext u; simp only [jacobiWeight_def, g]; ring]
      exact integral_jacobiPoly_mul_eq_zero (by linarith) neg_one_lt_zero hij
    rw [hzero, mul_zero, mul_zero]

/-- At `α = 1`, the weight `fhbvmWeight 1` reduces identically to `1`. -/
theorem fhbvmWeight_one (x : ℝ) : fhbvmWeight 1 x = 1 := by simp [fhbvmWeight_apply]

/-- At `α = 1`, `fhbvmBasisPoly 1 j` reduces to the normalized shifted Legendre polynomial on
`[0, 1]` (Remark 5). -/
theorem fhbvmBasisPoly_one (j : ℕ) : fhbvmBasisPoly 1 j =
    C (Real.sqrt (2 * (j : ℝ) + 1)) * (jacobiPoly ℝ 0 0 j).comp (C 2 * X - 1) := by
  rw [fhbvmBasisPoly_def]; simp

/-- Unweighted `L²([0, 1])` orthonormality of the shifted Legendre basis `fhbvmBasisPoly 1`. -/
theorem integral_fhbvmBasisPoly_one_mul (i j : ℕ) :
    ∫ x in (0 : ℝ)..1, (fhbvmBasisPoly 1 i).eval x * (fhbvmBasisPoly 1 j).eval x =
      if i = j then 1 else 0 := by
  simpa [fhbvmWeight_one] using integral_fhbvmWeight_mul_fhbvmBasisPoly zero_lt_one i j

/-! ### Endpoint Fractional Integrals and Nodal Continuity Across Mesh Points -/

/-- At `x = 1`, `fhbvmMemoryKernel α j 1` coincides with `fhbvmBasisRL α j 1`. -/
theorem fhbvmMemoryKernel_one_eq_fhbvmBasisRL_one (α : ℝ) (j : ℕ) :
    fhbvmMemoryKernel α j 1 = fhbvmBasisRL α j 1 := by
  rw [fhbvmMemoryKernel_def, fhbvmBasisRL_def, riemannLiouvilleIntegral_def,
    ← MeasureTheory.integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by
    simp only [smul_eq_mul, div_eq_mul_inv]; ring

/-- Endpoint fractional integral $(I^\alpha P_j)(1) = \delta_{j, 0} / \Gamma(\alpha + 1)$ for
`0 < α`. -/
theorem fhbvmBasisRL_one {α : ℝ} (hα : 0 < α) (j : ℕ) :
    fhbvmBasisRL α j 1 = if j = 0 then (Real.Gamma (α + 1))⁻¹ else 0 := by
  rw [fhbvmBasisRL_def, riemannLiouvilleIntegral_def,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hfun : (fun t ↦ ((1 - t) ^ (α - 1) / Real.Gamma α) • (fhbvmBasisPoly α j).eval t) =
      fun t ↦ (Real.Gamma (α + 1))⁻¹ *
        (fhbvmWeight α t * (fhbvmBasisPoly α 0).eval t * (fhbvmBasisPoly α j).eval t) := by
    ext t; rw [eval_fhbvmBasisPoly_zero hα, mul_one, fhbvmWeight_apply, Real.Gamma_add_one hα.ne',
      smul_eq_mul]; field_simp [hα.ne', (Real.Gamma_pos_of_pos hα).ne']
  rw [hfun, intervalIntegral.integral_const_mul, integral_fhbvmWeight_mul_fhbvmBasisPoly hα 0 j]
  by_cases hj : j = 0 <;> simp [hj, eq_comm]

/-- Endpoint memory-kernel evaluation $J_j^\alpha(1) = \delta_{j, 0} / \Gamma(\alpha + 1)$ for
`0 < α`. -/
theorem fhbvmMemoryKernel_one {α : ℝ} (hα : 0 < α) (j : ℕ) :
    fhbvmMemoryKernel α j 1 = if j = 0 then (Real.Gamma (α + 1))⁻¹ else 0 := by
  rw [fhbvmMemoryKernel_one_eq_fhbvmBasisRL_one, fhbvmBasisRL_one hα]

private lemma sum_fhbvmBasisRL_one_smul {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : ℕ} [NeZero s] {α : ℝ} (hα : 0 < α) (hStep : ℝ) (v : Fin s → E) :
    hStep ^ α • ∑ j : Fin s, fhbvmBasisRL α j.val 1 • v j =
      (hStep ^ α / Real.Gamma (α + 1)) • v ⟨0, NeZero.pos s⟩ := by
  rw [Finset.sum_eq_single ⟨0, NeZero.pos s⟩]
  · simp [fhbvmBasisRL_one hα 0, smul_smul, div_eq_mul_inv]
  · intro j _ hj; simp [fhbvmBasisRL_one hα j.val, Fin.val_ne_of_ne hj]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Evaluating `fhbvmQuasiPoly` at `c = 1` yields `fhbvmNodalUpdate` for `0 < α` and `s ≠ 0`. -/
theorem fhbvmQuasiPoly_one {m s : ℕ} [NeZero s] {α : ℝ} (hα : 0 < α) (hStep : ℝ)
    (φ : ℝ → EuclideanSpace ℝ (Fin m)) (γ : Fin s → EuclideanSpace ℝ (Fin m)) :
    fhbvmQuasiPoly α hStep φ γ 1 = fhbvmNodalUpdate α hStep (φ 1) γ := by
  rw [fhbvmQuasiPoly_apply, fhbvmNodalUpdate_apply, sum_fhbvmBasisRL_one_smul hα]

/-- Evaluating `fhbvmVarQuasiPoly` at `c = 1` yields `fhbvmVarNodalUpdate` (`0 < α`, `s ≠ 0`). -/
theorem fhbvmVarQuasiPoly_one {m s : ℕ} [NeZero s] {α : ℝ} (hα : 0 < α) (hStep : ℝ)
    (Θ : ℝ → Matrix (Fin m) (Fin m) ℝ) (Γ : Fin s → Matrix (Fin m) (Fin m) ℝ) :
    fhbvmVarQuasiPoly α hStep Θ Γ 1 = fhbvmVarNodalUpdate α hStep (Θ 1) Γ := by
  rw [fhbvmVarQuasiPoly_apply, fhbvmVarNodalUpdate_apply, sum_fhbvmBasisRL_one_smul hα]

/-- Interface transition identity `meshKernelShift r (d + 1) 0 = meshKernelShift r d 1`. -/
theorem meshKernelShift_succ_zero (r : ℝ) (d : ℕ) :
    meshKernelShift r (d + 1) 0 = meshKernelShift r d 1 := by
  rw [meshKernelShift_def, meshKernelShift_def, Finset.sum_range_succ]; ring

private lemma memorySum_succ_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : ℕ} [NeZero s] {α : ℝ} (hα : 0 < α) (h₁ r : ℝ) (base : E) (hist : ℕ → Fin s → E) (n : ℕ) :
    base + ∑ ν ∈ Finset.range (n + 1), (gradedStep h₁ r ν) ^ α •
        ∑ j : Fin s, fhbvmMemoryKernel α j.val (meshKernelShift r (n + 1 - ν) 0) • hist ν j =
      (base + ∑ ν ∈ Finset.range n, (gradedStep h₁ r ν) ^ α •
          ∑ j : Fin s, fhbvmMemoryKernel α j.val (meshKernelShift r (n - ν) 1) • hist ν j) +
        ((gradedStep h₁ r n) ^ α / Real.Gamma (α + 1)) • hist n ⟨0, NeZero.pos s⟩ := by
  rw [Finset.sum_range_succ, ← add_assoc]; congr 1
  · congr 1; refine Finset.sum_congr rfl fun ν hν ↦ ?_
    have hlt : ν < n := Finset.mem_range.mp hν
    rw [show n + 1 - ν = (n - ν) + 1 by omega, meshKernelShift_succ_zero]
  · rw [Nat.add_sub_cancel_left, meshKernelShift_succ_zero,
      show meshKernelShift r 0 1 = 1 by simp [meshKernelShift_def]]
    simp_rw [fhbvmMemoryKernel_one_eq_fhbvmBasisRL_one]
    exact sum_fhbvmBasisRL_one_smul hα (gradedStep h₁ r n) (hist n)

/-- Global nodal continuity of the state quasi-polynomial across $t_{n+1}$:
$\sigma_{n+2}(0) = \sigma_{n+1}(h_{n+1})$. -/
theorem fhbvmQuasiPoly_succ_zero {m s : ℕ} [NeZero s] {α : ℝ} (hα : 0 < α) (h₁ r : ℝ)
    (ρ : EuclideanSpace ℝ (Fin m)) (γHist : ℕ → Fin s → EuclideanSpace ℝ (Fin m)) (n : ℕ) :
    fhbvmQuasiPoly α (gradedStep h₁ r (n + 1))
        (fhbvmMemoryApprox α h₁ r ρ γHist (n + 1)) (γHist (n + 1)) 0 =
      fhbvmNodalUpdate α (gradedStep h₁ r n)
        (fhbvmMemoryApprox α h₁ r ρ γHist n 1) (γHist n) := by
  simp only [fhbvmQuasiPoly_apply, fhbvmBasisRL_zero_arg, zero_smul, Finset.sum_const_zero,
    smul_zero, add_zero, fhbvmMemoryApprox_def, fhbvmNodalUpdate_apply]
  exact memorySum_succ_zero hα h₁ r ρ γHist n

/-- Global nodal continuity of the variational matrix quasi-polynomial across $t_{n+1}$:
$\Psi_{n+2}(0) = \Psi_{n+1}(h_{n+1})$. -/
theorem fhbvmVarQuasiPoly_succ_zero {m s : ℕ} [NeZero s] {α : ℝ} (hα : 0 < α) (h₁ r : ℝ)
    (ΓHist : ℕ → Fin s → Matrix (Fin m) (Fin m) ℝ) (n : ℕ) :
    fhbvmVarQuasiPoly α (gradedStep h₁ r (n + 1))
        (fhbvmVarMemoryApprox α h₁ r ΓHist (n + 1)) (ΓHist (n + 1)) 0 =
      fhbvmVarNodalUpdate α (gradedStep h₁ r n)
        (fhbvmVarMemoryApprox α h₁ r ΓHist n 1) (ΓHist n) := by
  simp only [fhbvmVarQuasiPoly_apply, fhbvmBasisRL_zero_arg, zero_smul, Finset.sum_const_zero,
    smul_zero, add_zero, fhbvmVarMemoryApprox_def, fhbvmVarNodalUpdate_apply]
  exact memorySum_succ_zero hα h₁ r 1 ΓHist n

/-! ### Shifted Gauss–Jacobi Quadrature, Discrete Orthonormality, and Kronecker Systems -/

/-- Each shifted Gauss–Jacobi quadrature node `fhbvmQuadNode α k i` lies in `(0, 1)` (`0 < α`). -/
theorem fhbvmQuadNode_mem_Ioo {α : ℝ} (hα : 0 < α) (k : ℕ) (i : Fin k) :
    fhbvmQuadNode α k i ∈ Ioo (0 : ℝ) 1 := by
  have hz := jacobiZero_mem_Ioo (by linarith : -1 < α - 1) neg_one_lt_zero k i
  rw [fhbvmQuadNode_def]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-- Every shifted Gauss–Jacobi node `fhbvmQuadNode α k i` is a root of `fhbvmBasisPoly α k`. -/
theorem eval_fhbvmBasisPoly_fhbvmQuadNode {α : ℝ} (hα : 0 < α) (k : ℕ) (i : Fin k) :
    (fhbvmBasisPoly α k).eval (fhbvmQuadNode α k i) = 0 := by
  rw [eval_fhbvmBasisPoly, fhbvmQuadNode_def,
    show 2 * ((1 + jacobiZero (α - 1) 0 k i) / 2) - 1 = jacobiZero (α - 1) 0 k i by ring,
    eval_jacobiZero (by linarith) neg_one_lt_zero k i, mul_zero]

/-- Strict positivity of every shifted Gauss–Jacobi quadrature weight for `0 < α`. -/
theorem fhbvmQuadWeight_pos {α : ℝ} (hα : 0 < α) (k : ℕ) (i : Fin k) :
    0 < fhbvmQuadWeight α k i := by
  rw [fhbvmQuadWeight_def]
  exact mul_pos (div_pos hα (Real.rpow_pos_of_pos two_pos α))
    (gaussJacobiWeight_pos (by linarith) neg_one_lt_zero k i)

/-- For `0 < α` and `0 < k`, the shifted Gauss–Jacobi quadrature weights sum to `1`. -/
theorem sum_fhbvmQuadWeight {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 0 < k) :
    ∑ i : Fin k, fhbvmQuadWeight α k i = 1 := by
  simp_rw [fhbvmQuadWeight_def, ← Finset.mul_sum]
  rw [sum_gaussJacobiWeight (by linarith) neg_one_lt_zero hk, jacobiNormSq_fhbvm_param hα 0]
  simp only [Nat.cast_zero, mul_zero, zero_add]
  field_simp [(Real.rpow_pos_of_pos two_pos α).ne', hα.ne']

/-- Exactness of the `k`-point shifted Gauss–Jacobi quadrature rule on `[0, 1]` against
`fhbvmWeight α` for all real polynomials `p` with `p.natDegree < 2 * k` and `0 < α`. -/
theorem integral_fhbvmWeight_mul_eq_sum_fhbvmQuadWeight {α : ℝ} (hα : 0 < α) {k : ℕ} {p : ℝ[X]}
    (hp : p.natDegree < 2 * k) :
    ∫ x in (0 : ℝ)..1, fhbvmWeight α x * p.eval x =
      ∑ i : Fin k, fhbvmQuadWeight α k i * p.eval (fhbvmQuadNode α k i) := by
  let q : ℝ[X] := p.comp (C (2 : ℝ)⁻¹ * (X + 1))
  have hlin_le : (C (2 : ℝ)⁻¹ * (X + 1) : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans (by rw [← C_1, natDegree_add_C, natDegree_X])
  have hq_deg : q.natDegree < 2 * k :=
    natDegree_comp_le.trans_lt ((Nat.mul_le_mul_left p.natDegree hlin_le).trans_lt (by omega))
  rw [intervalIntegral.integral_congr (g := fun x ↦ fhbvmWeight α x * q.eval (2 * x - 1))
      fun x _ ↦ by
        dsimp only [q]; rw [eval_comp]; simp only [eval_mul, eval_C, eval_add, eval_X, eval_one]
        exact congrArg (fhbvmWeight α x * p.eval ·) (by ring),
    intervalIntegral_fhbvmWeight_comp_two_mul_sub_one hα (fun u ↦ q.eval u),
    integral_jacobiWeight_mul_eq_sum_gaussJacobiWeight_of_natDegree_lt (by linarith)
      neg_one_lt_zero hq_deg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fhbvmQuadWeight_def, fhbvmQuadNode_def, mul_assoc]; congr 2
  simp only [q, eval_comp, eval_mul, eval_C, eval_add, eval_X, eval_one]
  exact congrArg p.eval (by ring)

/-- Discrete Gauss–Jacobi orthonormality $\mathcal{P}_s^\top \Omega \mathcal{P}_s = I_s$ whenever
`0 < α` and `s ≤ k`. -/
theorem transpose_fhbvmEvalMat_mul_fhbvmWeightDiag_mul_self {α : ℝ} (hα : 0 < α) {k s : ℕ}
    (hsk : s ≤ k) :
    (fhbvmEvalMat α k s)ᵀ * fhbvmWeightDiag α k * fhbvmEvalMat α k s = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  have hdeg : (fhbvmBasisPoly α i.val * fhbvmBasisPoly α j.val).natDegree < 2 * k := by
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_fhbvmBasisPoly hα, natDegree_fhbvmBasisPoly hα]; omega
  have hsum : ∑ r : Fin k,
      ((fhbvmEvalMat α k s)ᵀ * fhbvmWeightDiag α k) i r * fhbvmEvalMat α k s r j =
      ∑ r : Fin k, fhbvmQuadWeight α k r *
        (fhbvmBasisPoly α i.val * fhbvmBasisPoly α j.val).eval (fhbvmQuadNode α k r) :=
    Finset.sum_congr rfl fun r _ ↦ by
      rw [fhbvmWeightDiag_def, Matrix.mul_diagonal]
      simp only [Matrix.transpose_apply, fhbvmEvalMat_apply, eval_mul]; ring
  rw [hsum, ← integral_fhbvmWeight_mul_eq_sum_fhbvmQuadWeight hα hdeg,
    intervalIntegral.integral_congr
      (g := fun x ↦ fhbvmWeight α x * (fhbvmBasisPoly α i.val).eval x *
        (fhbvmBasisPoly α j.val).eval x)
      fun x _ ↦ by dsimp only; rw [eval_mul, mul_assoc],
    integral_fhbvmWeight_mul_fhbvmBasisPoly hα i.val j.val]
  simp [Fin.ext_iff]

/-- Inverse block-unflattening map reconstructing `Fin r → EuclideanSpace ℝ (Fin m)` from
`Fin r × Fin m → ℝ`. -/
def unflattenBlockVec {r m : ℕ} (w : Fin r × Fin m → ℝ) : Fin r → EuclideanSpace ℝ (Fin m) :=
  fun i ↦ WithLp.toLp 2 fun l ↦ w (i, l)

@[simp, grind =] theorem unflattenBlockVec_apply_ofLp {r m : ℕ}
    (w : Fin r × Fin m → ℝ) (i : Fin r) (l : Fin m) :
    (unflattenBlockVec w i).ofLp l = w (i, l) := by rfl

@[simp] theorem unflattenBlockVec_flattenBlockVec {r m : ℕ}
    (v : Fin r → EuclideanSpace ℝ (Fin m)) : unflattenBlockVec (flattenBlockVec v) = v := by
  ext i l; simp

@[simp] theorem flattenBlockVec_unflattenBlockVec {r m : ℕ} (w : Fin r × Fin m → ℝ) :
    flattenBlockVec (unflattenBlockVec w) = w := by ext ⟨i, l⟩; simp

private lemma flattenBlockVec_injective {r m : ℕ} :
    Function.Injective (flattenBlockVec (r := r) (m := m)) := fun _ _ h ↦ by
  simpa using congrArg unflattenBlockVec h

/-- Action of a Kronecker block operator `A ⊗ₖ I_m` on `flattenBlockVec v`. -/
theorem kronecker_one_mulVec_flattenBlockVec {p q m : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (v : Fin q → EuclideanSpace ℝ (Fin m)) :
    (A ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ flattenBlockVec v =
      flattenBlockVec fun i ↦ ∑ r : Fin q, A i r • v r := by
  ext ⟨i, l⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, flattenBlockVec_apply, WithLp.ofLp_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.sum_eq_single l]
  · simp
  · intro l' _ hll'; simp [Ne.symm hll']
  · intro hl; exact absurd (Finset.mem_univ l) hl

/-- Equivalence between `IsFHBVMStageSolution` and the flattened Kronecker stage equation
$\boldsymbol{\gamma} = (\mathcal{P}_s^\top \Omega \otimes I_m)\,
f(\boldsymbol{\phi} + h^\alpha (\mathcal{I}_s^\alpha \otimes I_m)\boldsymbol{\gamma})$. -/
theorem isFHBVMStageSolution_iff_kronecker {m : ℕ} (α : ℝ) (k s : ℕ) (hStep : ℝ)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (φ : Fin k → EuclideanSpace ℝ (Fin m)) (γ : Fin s → EuclideanSpace ℝ (Fin m)) :
    IsFHBVMStageSolution α k s hStep f φ γ ↔
      flattenBlockVec γ =
        (((fhbvmEvalMat α k s)ᵀ * fhbvmWeightDiag α k) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ
          flattenBlockVec fun i ↦ f (unflattenBlockVec (flattenBlockVec φ + hStep ^ α •
            ((fhbvmIntegralMat α k s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ
              flattenBlockVec γ)) i) := by
  have hstage : unflattenBlockVec (flattenBlockVec φ + hStep ^ α •
      ((fhbvmIntegralMat α k s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ flattenBlockVec γ)) =
      fun i ↦ φ i + hStep ^ α • ∑ r : Fin s, fhbvmIntegralMat α k s i r • γ r := by
    ext i l; rw [kronecker_one_mulVec_flattenBlockVec]; simp
  rw [hstage, kronecker_one_mulVec_flattenBlockVec]
  have hrhs : (fun j : Fin s ↦ ∑ i : Fin k,
      (((fhbvmEvalMat α k s)ᵀ * fhbvmWeightDiag α k) j i) •
        f (φ i + hStep ^ α • ∑ r : Fin s, fhbvmIntegralMat α k s i r • γ r)) =
      fhbvmStageRHS α k s hStep f φ γ := _root_.funext fun j ↦ by
    rw [fhbvmStageRHS_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [fhbvmWeightDiag_def, Matrix.mul_diagonal, Matrix.transpose_apply]
  rw [hrhs, isFHBVMStageSolution_iff, ← funext_iff, flattenBlockVec_injective.eq_iff]

/-- At `hStep = 0` with `0 < α`, `IsFHBVMStageSolution` reduces to Kronecker quadrature projection
of `f ∘ φ`. -/
theorem isFHBVMStageSolution_zero_step_iff_kronecker {m : ℕ} {α : ℝ} (hα : 0 < α) (k s : ℕ)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (φ : Fin k → EuclideanSpace ℝ (Fin m)) (γ : Fin s → EuclideanSpace ℝ (Fin m)) :
    IsFHBVMStageSolution α k s 0 f φ γ ↔
      flattenBlockVec γ =
        (((fhbvmEvalMat α k s)ᵀ * fhbvmWeightDiag α k) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ
          flattenBlockVec fun i ↦ f (φ i) := by
  rw [isFHBVMStageSolution_iff_kronecker, Real.zero_rpow hα.ne', zero_smul, add_zero]; simp

/-- Vertical block-column matrix stacking `r` square matrices of size `m × m`. -/
def stackBlockMat {r m : ℕ} (M : Fin r → Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin r × Fin m) (Fin m) ℝ := Matrix.of fun p col ↦ M p.1 p.2 col

@[simp, grind =] theorem stackBlockMat_apply {r m : ℕ}
    (M : Fin r → Matrix (Fin m) (Fin m) ℝ) (i : Fin r) (row col : Fin m) :
    stackBlockMat M (i, row) col = M i row col := by rfl

private lemma stackBlockMat_injective {r m : ℕ} :
    Function.Injective (stackBlockMat (r := r) (m := m)) := fun _ _ h ↦ by
  ext i row col; exact congrArg (fun X ↦ X (i, row) col) h

/-- Block-diagonal matrix on `Fin k × Fin m` with diagonal blocks `J i`. -/
def diagBlockMat {k m : ℕ} (J : Fin k → Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin k × Fin m) (Fin k × Fin m) ℝ :=
  (Matrix.blockDiagonal J).submatrix Prod.swap Prod.swap

@[simp, grind =] theorem diagBlockMat_apply {k m : ℕ}
    (J : Fin k → Matrix (Fin m) (Fin m) ℝ) (i₁ i₂ : Fin k) (l₁ l₂ : Fin m) :
    diagBlockMat J (i₁, l₁) (i₂, l₂) = if i₁ = i₂ then J i₁ l₁ l₂ else 0 := by
  simp [diagBlockMat, Matrix.blockDiagonal_apply]

private lemma kronecker_one_mul_stackBlockMat {p q m : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) :
    (A ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) * stackBlockMat M =
      stackBlockMat fun i ↦ ∑ r : Fin q, A i r • M r := by
  ext ⟨i, row⟩ col
  rw [Matrix.mul_apply, Fintype.sum_prod_type, stackBlockMat_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.sum_eq_single row]
  · simp
  · intro l' _ hrl'; simp [Ne.symm hrl']
  · intro hmem; exact absurd (Finset.mem_univ row) hmem

private lemma diagBlockMat_mul_stackBlockMat {k m : ℕ} (J M : Fin k → Matrix (Fin m) (Fin m) ℝ) :
    diagBlockMat J * stackBlockMat M = stackBlockMat fun i ↦ J i * M i := by
  ext ⟨i, row⟩ col; rw [Matrix.mul_apply, Fintype.sum_prod_type, stackBlockMat_apply,
    Matrix.mul_apply, Finset.sum_eq_single i]
  · simp
  · intro i' _ hii'; simp [Ne.symm hii']
  · intro hmem; exact absurd (Finset.mem_univ i) hmem

/-- Equivalence between `IsFHBVMVariationalStageSolution` and the Kronecker block-matrix equation
$\boldsymbol{\Gamma} = (\mathcal{P}_s^\top \Omega \otimes I_m)\,\mathrm{diag}(J)\,
(\boldsymbol{\Theta} + h^\alpha (\mathcal{I}_s^\alpha \otimes I_m)\boldsymbol{\Gamma})$. -/
theorem isFHBVMVariationalStageSolution_iff_kronecker {m : ℕ} (α : ℝ) (k s : ℕ) (hStep : ℝ)
    (J Θ : Fin k → Matrix (Fin m) (Fin m) ℝ) (Γ : Fin s → Matrix (Fin m) (Fin m) ℝ) :
    IsFHBVMVariationalStageSolution α k s hStep J Θ Γ ↔
      stackBlockMat Γ =
        (((fhbvmEvalMat α k s)ᵀ * fhbvmWeightDiag α k) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *
          diagBlockMat J * (stackBlockMat Θ + hStep ^ α •
            ((fhbvmIntegralMat α k s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) * stackBlockMat Γ)) := by
  have hadd : stackBlockMat Θ +
      hStep ^ α • ((fhbvmIntegralMat α k s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) * stackBlockMat Γ) =
      stackBlockMat fun i ↦ Θ i + hStep ^ α • ∑ r : Fin s, fhbvmIntegralMat α k s i r • Γ r := by
    rw [kronecker_one_mul_stackBlockMat]; ext ⟨i, row⟩ col; simp
  rw [Matrix.mul_assoc, hadd, diagBlockMat_mul_stackBlockMat, kronecker_one_mul_stackBlockMat]
  have hrhs : (fun j : Fin s ↦ ∑ i : Fin k,
      (((fhbvmEvalMat α k s)ᵀ * fhbvmWeightDiag α k) j i) •
        (J i * (Θ i + hStep ^ α • ∑ r : Fin s, fhbvmIntegralMat α k s i r • Γ r))) =
      fhbvmVarStageRHS α k s hStep J Θ Γ := _root_.funext fun j ↦ by
    rw [fhbvmVarStageRHS_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [fhbvmWeightDiag_def, Matrix.mul_diagonal, Matrix.transpose_apply]
  rw [hrhs, isFHBVMVariationalStageSolution_iff, ← funext_iff, stackBlockMat_injective.eq_iff]

/-- `flattenBlockVec` is a bijection onto `Fin s × Fin m → ℝ`, whose index cardinality is `s * m`
independently of the quadrature order `k` (Remark 4). -/
theorem bijective_flattenBlockVec_and_card (s m : ℕ) :
    Function.Bijective (flattenBlockVec (r := s) (m := m)) ∧
      Fintype.card (Fin s × Fin m) = s * m :=
  ⟨⟨flattenBlockVec_injective,
    fun w ↦ ⟨unflattenBlockVec w, flattenBlockVec_unflattenBlockVec w⟩⟩, by simp⟩

/-- Discrete state-history causality: `fhbvmMemoryApprox` at step `n` depends only on `γHist ν`
for `ν < n`. -/
theorem fhbvmMemoryApprox_congr_lt {m s : ℕ} (α h₁ r : ℝ) (ρ : EuclideanSpace ℝ (Fin m))
    {γHist₁ γHist₂ : ℕ → Fin s → EuclideanSpace ℝ (Fin m)} {n : ℕ}
    (h : ∀ ν < n, γHist₁ ν = γHist₂ ν) (c : ℝ) :
    fhbvmMemoryApprox α h₁ r ρ γHist₁ n c = fhbvmMemoryApprox α h₁ r ρ γHist₂ n c := by
  rw [fhbvmMemoryApprox_def, fhbvmMemoryApprox_def]
  exact congrArg (ρ + ·) (Finset.sum_congr rfl fun ν hν ↦ by rw [h ν (Finset.mem_range.mp hν)])

/-- Discrete variational-history causality: `fhbvmVarMemoryApprox` at step `n` depends only on
`ΓHist ν` for `ν < n`. -/
theorem fhbvmVarMemoryApprox_congr_lt {m s : ℕ} (α h₁ r : ℝ)
    {ΓHist₁ ΓHist₂ : ℕ → Fin s → Matrix (Fin m) (Fin m) ℝ} {n : ℕ}
    (h : ∀ ν < n, ΓHist₁ ν = ΓHist₂ ν) (c : ℝ) :
    fhbvmVarMemoryApprox α h₁ r ΓHist₁ n c = fhbvmVarMemoryApprox α h₁ r ΓHist₂ n c := by
  rw [fhbvmVarMemoryApprox_def, fhbvmVarMemoryApprox_def]
  exact congrArg (1 + ·) (Finset.sum_congr rfl fun ν hν ↦ by rw [h ν (Finset.mem_range.mp hν)])

/-! ### Banach Contraction Well-Posedness and Unexponentiated-Step Counterexample -/

/-- Dimension-independent quadrature-and-integral norm constant bounding the stage operators of
`FHBVM(k, s)`, depending only on `(α, k, s)`. -/
noncomputable def fhbvmStageNormConst (α : ℝ) (k s : ℕ) : ℝ :=
  ∑ i : Fin k, (∑ j : Fin s, |fhbvmEvalMat α k s i j * fhbvmQuadWeight α k i|) *
    (∑ r : Fin s, |fhbvmIntegralMat α k s i r|)

/-- Definitional unfolding of `fhbvmStageNormConst`. -/
lemma fhbvmStageNormConst_def (α : ℝ) (k s : ℕ) : fhbvmStageNormConst α k s =
    ∑ i : Fin k, (∑ j : Fin s, |fhbvmEvalMat α k s i j * fhbvmQuadWeight α k i|) *
      (∑ r : Fin s, |fhbvmIntegralMat α k s i r|) := by rfl

/-- Nonnegativity of `fhbvmStageNormConst α k s`. -/
theorem fhbvmStageNormConst_nonneg (α : ℝ) (k s : ℕ) : 0 ≤ fhbvmStageNormConst α k s := by
  rw [fhbvmStageNormConst_def]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

private lemma contractingWith_stageSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} (k s : ℕ) {L : ℝ} (hL : 0 ≤ L) (G : Fin k → E → E)
    (hG : ∀ i x y, ‖G i x - G i y‖ ≤ L * ‖x - y‖) (hcontr : L * fhbvmStageNormConst α k s < 1) :
    ContractingWith
      (⟨L * fhbvmStageNormConst α k s, mul_nonneg hL (fhbvmStageNormConst_nonneg α k s)⟩ : ℝ≥0)
      (fun (v : Fin s → E) (j : Fin s) ↦ ∑ i : Fin k,
        (fhbvmEvalMat α k s i j * fhbvmQuadWeight α k i) •
          G i (∑ r : Fin s, fhbvmIntegralMat α k s i r • v r)) := by
  have hq0 : 0 ≤ L * fhbvmStageNormConst α k s := mul_nonneg hL (fhbvmStageNormConst_nonneg α k s)
  refine ⟨hcontr, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
  change dist _ _ ≤ (L * fhbvmStageNormConst α k s) * dist v₁ v₂; simp only [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hq0 (norm_nonneg _))).mpr fun j ↦ ?_
  rw [Pi.sub_apply, ← Finset.sum_sub_distrib]
  have hterm : ∀ i : Fin k,
      ‖(fhbvmEvalMat α k s i j * fhbvmQuadWeight α k i) •
          G i (∑ r : Fin s, fhbvmIntegralMat α k s i r • v₁ r) -
        (fhbvmEvalMat α k s i j * fhbvmQuadWeight α k i) •
          G i (∑ r : Fin s, fhbvmIntegralMat α k s i r • v₂ r)‖ ≤
      ((∑ j' : Fin s, |fhbvmEvalMat α k s i j' * fhbvmQuadWeight α k i|) *
        (∑ r : Fin s, |fhbvmIntegralMat α k s i r|)) * (L * ‖v₁ - v₂‖) := fun i ↦ by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    have hj_le := Finset.single_le_sum
      (f := fun j' : Fin s ↦ |fhbvmEvalMat α k s i j' * fhbvmQuadWeight α k i|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have harg : ‖G i (∑ r : Fin s, fhbvmIntegralMat α k s i r • v₁ r) -
        G i (∑ r : Fin s, fhbvmIntegralMat α k s i r • v₂ r)‖ ≤
        L * ((∑ r : Fin s, |fhbvmIntegralMat α k s i r|) * ‖v₁ - v₂‖) := by
      refine (hG i _ _).trans ?_; rw [← Finset.sum_sub_distrib]; gcongr
      refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [← smul_sub, norm_smul, Real.norm_eq_abs]; gcongr; exact norm_le_pi_norm (v₁ - v₂) r
    exact (mul_le_mul hj_le harg (norm_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).trans_eq (by ring)
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq
    (by rw [← Finset.sum_mul, ← fhbvmStageNormConst_def]; ring))

/-- For `LipschitzWith K f`, `0 ≤ hStep`, and `hStep ^ α * K * fhbvmStageNormConst α k s < 1`, the
nonlinear stage operator `fhbvmStageRHS α k s hStep f φ` is a strict contraction. -/
theorem contractingWith_fhbvmStageRHS {m : ℕ} {α : ℝ} (k s : ℕ) {hStep : ℝ} (hh : 0 ≤ hStep)
    {K : ℝ≥0} {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hf : LipschitzWith K f)
    (φ : Fin k → EuclideanSpace ℝ (Fin m))
    (hcontr : hStep ^ α * (K : ℝ) * fhbvmStageNormConst α k s < 1) :
    ContractingWith (⟨hStep ^ α * (K : ℝ) * fhbvmStageNormConst α k s,
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hh α) K.coe_nonneg)
        (fhbvmStageNormConst_nonneg α k s)⟩ : ℝ≥0) (fhbvmStageRHS α k s hStep f φ) := by
  rw [_root_.funext fun γ ↦ _root_.funext fun j ↦ fhbvmStageRHS_apply α k s hStep f φ γ j]
  refine contractingWith_stageSum k s (mul_nonneg (Real.rpow_nonneg hh α) K.coe_nonneg)
    (fun i z ↦ f (φ i + hStep ^ α • z)) (fun i x y ↦ ?_) hcontr
  rw [← dist_eq_norm]; refine (hf.dist_le_mul _ _).trans_eq ?_
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hh α)]; ring

/-- Non-vacuity of the small-step contraction regime: for `0 < α`, there exists `hMax > 0` such
that every `hStep ∈ Ioo (0 : ℝ) hMax` satisfies `hStep ^ α * K * fhbvmStageNormConst α k s < 1`.
-/
theorem exists_pos_step_contracting_fhbvmStageRHS {α : ℝ} (hα : 0 < α) (k s : ℕ) (K : ℝ≥0) :
    ∃ hMax : ℝ, 0 < hMax ∧ ∀ hStep ∈ Ioo (0 : ℝ) hMax,
      hStep ^ α * (K : ℝ) * fhbvmStageNormConst α k s < 1 := by
  let M : ℝ := (K : ℝ) * fhbvmStageNormConst α k s + 1
  have hKM : 0 ≤ (K : ℝ) * fhbvmStageNormConst α k s :=
    mul_nonneg K.coe_nonneg (fhbvmStageNormConst_nonneg α k s)
  have hMpos : 0 < M := by dsimp [M]; linarith
  refine ⟨(M⁻¹) ^ α⁻¹, Real.rpow_pos_of_pos (inv_pos.mpr hMpos) _, fun hStep hh ↦ ?_⟩
  have hpow : hStep ^ α < M⁻¹ := (Real.rpow_lt_rpow hh.1.le hh.2 hα).trans_eq <| by
    rw [← Real.rpow_mul (inv_nonneg.mpr hMpos.le), inv_mul_cancel₀ hα.ne', Real.rpow_one]
  refine (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hpow.le hKM :
    hStep ^ α * (K : ℝ) * fhbvmStageNormConst α k s ≤
      M⁻¹ * ((K : ℝ) * fhbvmStageNormConst α k s)).trans_lt ?_
  exact (mul_lt_mul_of_pos_left (by dsimp [M]; linarith) (inv_pos.mpr hMpos)).trans_eq
    (inv_mul_cancel₀ hMpos.ne')

/-- Unique solvability of `IsFHBVMStageSolution` under the small-step contraction bound. -/
theorem existsUnique_isFHBVMStageSolution {m : ℕ} {α : ℝ} (k s : ℕ) {hStep : ℝ} (hh : 0 ≤ hStep)
    {K : ℝ≥0} {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hf : LipschitzWith K f)
    (φ : Fin k → EuclideanSpace ℝ (Fin m))
    (hcontr : hStep ^ α * (K : ℝ) * fhbvmStageNormConst α k s < 1) :
    ∃! γ : Fin s → EuclideanSpace ℝ (Fin m), IsFHBVMStageSolution α k s hStep f φ γ := by
  have hc := contractingWith_fhbvmStageRHS k s hh hf φ hcontr
  exact ⟨ContractingWith.fixedPoint (fhbvmStageRHS α k s hStep f φ) hc,
    isFHBVMStageSolution_iff.mpr fun j ↦ (congrFun hc.fixedPoint_isFixedPt.eq j).symm,
    fun γ hγ ↦ hc.fixedPoint_unique
      (_root_.funext fun j ↦ (isFHBVMStageSolution_iff.mp hγ j).symm)⟩

/-- Geometric convergence of `(fhbvmStageRHS α k s hStep f φ)^[n] 0` to any solution `γ` of
`IsFHBVMStageSolution` in the contraction regime. -/
theorem tendsto_iterate_fhbvmStageRHS {m : ℕ} {α : ℝ} {k s : ℕ} {hStep : ℝ} (hh : 0 ≤ hStep)
    {K : ℝ≥0} {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hf : LipschitzWith K f)
    {φ : Fin k → EuclideanSpace ℝ (Fin m)}
    (hcontr : hStep ^ α * (K : ℝ) * fhbvmStageNormConst α k s < 1)
    {γ : Fin s → EuclideanSpace ℝ (Fin m)} (hγ : IsFHBVMStageSolution α k s hStep f φ γ) :
    Tendsto (fun n ↦ (fhbvmStageRHS α k s hStep f φ)^[n] 0) atTop (𝓝 γ) ∧
      ∀ n : ℕ, ‖(fhbvmStageRHS α k s hStep f φ)^[n] 0 - γ‖ ≤
        ‖fhbvmStageRHS α k s hStep f φ 0‖ *
          (hStep ^ α * (K : ℝ) * fhbvmStageNormConst α k s) ^ n /
          (1 - hStep ^ α * (K : ℝ) * fhbvmStageNormConst α k s) := by
  have hc := contractingWith_fhbvmStageRHS k s hh hf φ hcontr
  obtain rfl : γ = ContractingWith.fixedPoint (fhbvmStageRHS α k s hStep f φ) hc :=
    hc.fixedPoint_unique (_root_.funext fun j ↦ (isFHBVMStageSolution_iff.mp hγ j).symm)
  refine ⟨hc.tendsto_iterate_fixedPoint 0, fun n ↦ ?_⟩
  have hb := hc.apriori_dist_iterate_fixedPoint_le 0 n
  rwa [dist_eq_norm, dist_zero_left] at hb

/-- For `0 ≤ hStep` and `hStep ^ α * ‖J‖ * fhbvmStageNormConst α k s < 1` (under
`Matrix.Norms.L2Operator`), `fhbvmVarStageRHS α k s hStep J Θ` is a strict contraction. -/
theorem contractingWith_fhbvmVarStageRHS {m : ℕ} {α : ℝ} (k s : ℕ) {hStep : ℝ} (hh : 0 ≤ hStep)
    (J Θ : Fin k → Matrix (Fin m) (Fin m) ℝ)
    (hcontr : hStep ^ α * ‖J‖ * fhbvmStageNormConst α k s < 1) :
    ContractingWith (⟨hStep ^ α * ‖J‖ * fhbvmStageNormConst α k s,
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hh α) (norm_nonneg J))
        (fhbvmStageNormConst_nonneg α k s)⟩ : ℝ≥0) (fhbvmVarStageRHS α k s hStep J Θ) := by
  rw [_root_.funext fun Γ ↦ _root_.funext fun j ↦ fhbvmVarStageRHS_apply α k s hStep J Θ Γ j]
  refine contractingWith_stageSum k s (mul_nonneg (Real.rpow_nonneg hh α) (norm_nonneg J))
    (fun i z ↦ J i * (Θ i + hStep ^ α • z)) (fun i x y ↦ ?_) hcontr
  rw [← Matrix.mul_sub, add_sub_add_left_eq_sub, ← smul_sub]; refine (norm_mul_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hh α)]
  exact (mul_le_mul_of_nonneg_right (norm_le_pi_norm J i)
    (mul_nonneg (Real.rpow_nonneg hh α) (norm_nonneg (x - y)))).trans_eq (by ring)

/-- Unique solvability of `IsFHBVMVariationalStageSolution` under the contraction bound. -/
theorem existsUnique_isFHBVMVariationalStageSolution {m : ℕ} {α : ℝ} (k s : ℕ) {hStep : ℝ}
    (hh : 0 ≤ hStep) (J Θ : Fin k → Matrix (Fin m) (Fin m) ℝ)
    (hcontr : hStep ^ α * ‖J‖ * fhbvmStageNormConst α k s < 1) :
    ∃! Γ : Fin s → Matrix (Fin m) (Fin m) ℝ,
      IsFHBVMVariationalStageSolution α k s hStep J Θ Γ := by
  have hc := contractingWith_fhbvmVarStageRHS k s hh J Θ hcontr
  exact ⟨ContractingWith.fixedPoint (fhbvmVarStageRHS α k s hStep J Θ) hc,
    isFHBVMVariationalStageSolution_iff.mpr fun j ↦ (congrFun hc.fixedPoint_isFixedPt.eq j).symm,
    fun Γ hΓ ↦ hc.fixedPoint_unique
      (_root_.funext fun j ↦ (isFHBVMVariationalStageSolution_iff.mp hΓ j).symm)⟩

/-- Geometric convergence of `(fhbvmVarStageRHS α k s hStep J Θ)^[n] 0` to any solution `Γ` of
`IsFHBVMVariationalStageSolution` in the contraction regime. -/
theorem tendsto_iterate_fhbvmVarStageRHS {m : ℕ} {α : ℝ} {k s : ℕ} {hStep : ℝ} (hh : 0 ≤ hStep)
    {J Θ : Fin k → Matrix (Fin m) (Fin m) ℝ}
    (hcontr : hStep ^ α * ‖J‖ * fhbvmStageNormConst α k s < 1)
    {Γ : Fin s → Matrix (Fin m) (Fin m) ℝ}
    (hΓ : IsFHBVMVariationalStageSolution α k s hStep J Θ Γ) :
    Tendsto (fun n ↦ (fhbvmVarStageRHS α k s hStep J Θ)^[n] 0) atTop (𝓝 Γ) ∧
      ∀ n : ℕ, ‖(fhbvmVarStageRHS α k s hStep J Θ)^[n] 0 - Γ‖ ≤
        ‖fhbvmVarStageRHS α k s hStep J Θ 0‖ *
          (hStep ^ α * ‖J‖ * fhbvmStageNormConst α k s) ^ n /
          (1 - hStep ^ α * ‖J‖ * fhbvmStageNormConst α k s) := by
  have hc := contractingWith_fhbvmVarStageRHS k s hh J Θ hcontr
  obtain rfl : Γ = ContractingWith.fixedPoint (fhbvmVarStageRHS α k s hStep J Θ) hc :=
    hc.fixedPoint_unique
      (_root_.funext fun j ↦ (isFHBVMVariationalStageSolution_iff.mp hΓ j).symm)
  refine ⟨hc.tendsto_iterate_fixedPoint 0, fun n ↦ ?_⟩
  have hb := hc.apriori_dist_iterate_fixedPoint_le 0 n
  rwa [dist_eq_norm, dist_zero_left] at hb

/-- Unexponentiated stage fixed-point map obtained by replacing $h^\alpha$ in `fhbvmStageRHS` with
the unexponentiated step size $h$. -/
noncomputable def unexponentiatedStageIter {m : ℕ} (α : ℝ) (k s : ℕ) (hStep : ℝ)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (φ : Fin k → EuclideanSpace ℝ (Fin m))
    (γ : Fin s → EuclideanSpace ℝ (Fin m)) (j : Fin s) : EuclideanSpace ℝ (Fin m) :=
  ∑ i : Fin k, (fhbvmEvalMat α k s i j * fhbvmQuadWeight α k i) •
    f (φ i + hStep • ∑ r : Fin s, fhbvmIntegralMat α k s i r • γ r)

/-- Definitional unfolding of `unexponentiatedStageIter`. -/
lemma unexponentiatedStageIter_def {m : ℕ} (α : ℝ) (k s : ℕ) (hStep : ℝ)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (φ : Fin k → EuclideanSpace ℝ (Fin m)) :
    unexponentiatedStageIter α k s hStep f φ = fun γ j ↦
      ∑ i : Fin k, (fhbvmEvalMat α k s i j * fhbvmQuadWeight α k i) •
        f (φ i + hStep • ∑ r : Fin s, fhbvmIntegralMat α k s i r • γ r) := by rfl

@[simp, grind =] theorem unexponentiatedStageIter_apply {m : ℕ} (α : ℝ) (k s : ℕ) (hStep : ℝ)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (φ : Fin k → EuclideanSpace ℝ (Fin m))
    (γ : Fin s → EuclideanSpace ℝ (Fin m)) (j : Fin s) :
    unexponentiatedStageIter α k s hStep f φ γ j =
      ∑ i : Fin k, (fhbvmEvalMat α k s i j * fhbvmQuadWeight α k i) •
        f (φ i + hStep • ∑ r : Fin s, fhbvmIntegralMat α k s i r • γ r) := by rfl

/-- On the smooth 1D linear problem `m = 1`, `k = 1`, `s = 1`, `α = 3 / 10`, `hStep = 1 / 10`,
`f = id`, `φ _ = EuclideanSpace.single 0 1`, both `IsFHBVMStageSolution` and the fixed-point
equation of `unexponentiatedStageIter` admit unique solutions, and their unique fixed points are
strictly unequal. -/
theorem unexponentiatedStageIter_counterexample :
    ∃ γTrue γUnexp : Fin 1 → EuclideanSpace ℝ (Fin 1),
      (IsFHBVMStageSolution (3 / 10) 1 1 (1 / 10) id
          (fun _ ↦ EuclideanSpace.single 0 1) γTrue ∧
        ∀ γ, IsFHBVMStageSolution (3 / 10) 1 1 (1 / 10) id
          (fun _ ↦ EuclideanSpace.single 0 1) γ → γ = γTrue) ∧
      (Function.IsFixedPt (unexponentiatedStageIter (3 / 10) 1 1 (1 / 10) id
          (fun _ ↦ EuclideanSpace.single 0 1)) γUnexp ∧
        ∀ γ, Function.IsFixedPt (unexponentiatedStageIter (3 / 10) 1 1 (1 / 10) id
          (fun _ ↦ EuclideanSpace.single 0 1)) γ → γ = γUnexp) ∧
      γTrue ≠ γUnexp := by
  let α : ℝ := 3 / 10; let h : ℝ := 1 / 10
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hα : 0 < α := by norm_num [α]
  have hc0_mem : fhbvmQuadNode α 1 0 ∈ Ioo (0 : ℝ) 1 := fhbvmQuadNode_mem_Ioo hα 1 0
  have heval : fhbvmEvalMat α 1 1 0 0 = 1 := by
    rw [fhbvmEvalMat_apply, Fin.val_zero, eval_fhbvmBasisPoly_zero hα]
  have hwt : fhbvmQuadWeight α 1 0 = 1 := by
    have hs := sum_fhbvmQuadWeight hα Nat.zero_lt_one; rwa [Fin.sum_univ_one] at hs
  let I₀ : ℝ := fhbvmIntegralMat α 1 1 0 0
  have hI₀_eq : I₀ = (fhbvmQuadNode α 1 0) ^ α / Real.Gamma (α + 1) := by
    dsimp only [I₀]; rw [fhbvmIntegralMat_apply, Fin.val_zero, fhbvmBasisRL_def,
      show (fun τ ↦ (fhbvmBasisPoly α 0).eval τ) = fun _ : ℝ ↦ (1 : ℝ) from
        _root_.funext (eval_fhbvmBasisPoly_zero hα),
      riemannLiouvilleIntegral_const hα hc0_mem.1.le (1 : ℝ)]; simp
  have hG_ge : (10 / 13 : ℝ) ≤ Real.Gamma (α + 1) := by
    have hconv := Real.convexOn_Gamma.2 (mem_Ioi.mpr zero_lt_one)
      (mem_Ioi.mpr (by norm_num : (0 : ℝ) < 23 / 10))
      (by norm_num : (0 : ℝ) ≤ 3 / 13) (by norm_num : (0 : ℝ) ≤ 10 / 13) (by norm_num)
    have hstep : Real.Gamma (23 / 10 : ℝ) = (13 / 10) * Real.Gamma (13 / 10) := by
      have h1 := Real.Gamma_add_one (s := (13 / 10 : ℝ)) (by norm_num)
      norm_num at h1 ⊢; exact h1
    rw [show (3 / 13 : ℝ) • (1 : ℝ) + (10 / 13 : ℝ) • (23 / 10 : ℝ) = 2 by norm_num,
      Real.Gamma_two, Real.Gamma_one, hstep] at hconv
    rw [show α + 1 = 13 / 10 by norm_num [α]]; dsimp [smul_eq_mul] at hconv; linarith
  have hG_pos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hI₀_pos : 0 < I₀ := hI₀_eq ▸ div_pos (Real.rpow_pos_of_pos hc0_mem.1 α) hG_pos
  have hI₀_lt : I₀ < 13 / 10 := hI₀_eq ▸
    (div_lt_div_of_pos_right (Real.rpow_lt_one hc0_mem.1.le hc0_mem.2 hα) hG_pos).trans_le
      ((one_div_le_one_div_of_le (by norm_num) hG_ge).trans_eq (by norm_num))
  have hhα_lt : h ^ α < 3 / 5 := lt_of_pow_lt_pow_left₀ 10 (by norm_num) <| by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num [h] : 0 ≤ h),
      show α * (10 : ℕ) = (3 : ℕ) by norm_num [α], Real.rpow_natCast]; norm_num [h]
  have hq1_lt : h ^ α * I₀ < 1 := by nlinarith
  have hq2_lt : h * I₀ < 1 := by change (1 / 10 : ℝ) * I₀ < 1; linarith
  have hh_lt_hα : h < h ^ α := by
    simpa using Real.rpow_lt_rpow_of_exponent_gt
      (by norm_num [h] : 0 < h) (by norm_num [h] : h < 1) (by norm_num [α] : α < 1)
  let γTrue : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ (1 - h ^ α * I₀)⁻¹ • e₀
  let γUnexp : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ (1 - h * I₀)⁻¹ • e₀
  have hlin : ∀ (c : ℝ), 1 - c * I₀ ≠ 0 → ∀ v : EuclideanSpace ℝ (Fin 1),
      v = e₀ + (c * I₀) • v ↔ v = (1 - c * I₀)⁻¹ • e₀ := fun c hne v ↦
    ⟨fun hv ↦ by
      have hs : (1 - c * I₀) • v = e₀ := by rw [sub_smul, one_smul, sub_eq_of_eq_add hv]
      rw [← hs, smul_smul, inv_mul_cancel₀ hne, one_smul],
     by rintro rfl; rw [smul_smul]; nth_rw 2 [← one_smul ℝ e₀]
        rw [← add_smul]; congr 1; field_simp [hne]; ring⟩
  have hchar_true : ∀ γ, IsFHBVMStageSolution α 1 1 h id (fun _ ↦ e₀) γ ↔ γ = γTrue := fun γ ↦ by
    rw [isFHBVMStageSolution_iff, Fin.forall_fin_one, fhbvmStageRHS_apply, Fin.sum_univ_one,
      Fin.sum_univ_one, heval, hwt, mul_one, one_smul, id_eq, smul_smul]
    change (γ 0 = e₀ + (h ^ α * I₀) • γ 0) ↔ γ = γTrue; rw [hlin (h ^ α) (by linarith) (γ 0)]
    exact ⟨fun h0 ↦ _root_.funext fun i ↦ Fin.eq_zero i ▸ h0, fun hγ ↦ congrFun hγ 0⟩
  have hchar_unexp : ∀ γ,
      Function.IsFixedPt (unexponentiatedStageIter α 1 1 h id (fun _ ↦ e₀)) γ ↔ γ = γUnexp :=
    fun γ ↦ by
      rw [Function.IsFixedPt, funext_iff, Fin.forall_fin_one, unexponentiatedStageIter_apply,
        Fin.sum_univ_one, Fin.sum_univ_one, heval, hwt, mul_one, one_smul, id_eq, smul_smul]
      change (e₀ + (h * I₀) • γ 0 = γ 0) ↔ γ = γUnexp; rw [eq_comm, hlin h (by linarith) (γ 0)]
      exact ⟨fun h0 ↦ _root_.funext fun i ↦ Fin.eq_zero i ▸ h0, fun hγ ↦ congrFun hγ 0⟩
  refine ⟨γTrue, γUnexp, ⟨(hchar_true γTrue).mpr rfl, fun γ hγ ↦ (hchar_true γ).mp hγ⟩,
    ⟨(hchar_unexp γUnexp).mpr rfl, fun γ hγ ↦ (hchar_unexp γ).mp hγ⟩, fun heq ↦ ?_⟩
  have h0 := congrArg (fun v : Fin 1 → EuclideanSpace ℝ (Fin 1) ↦ (v 0).ofLp 0) heq
  have he0 : e₀.ofLp 0 = 1 := by
    change (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0 = 1; simp
  simp only [γTrue, γUnexp, WithLp.ofLp_smul, Pi.smul_apply, he0, smul_eq_mul, mul_one] at h0
  have hh_eq : h ^ α = h := mul_right_cancel₀ hI₀_pos.ne' (by linarith [inv_injective h0])
  linarith

end Papers.arxiv_2312_08516
