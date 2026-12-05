module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ao Chen, Chengkai Zhu, Keming He,
   Mingrui Jing, Xin Wang, "Virtual Quantum Markov Chains", arXiv:2312.02031,
   https://arxiv.org/abs/2312.02031, DOI: https://doi.org/10.1109/tit.2025.3568128. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02031.SamplingOverheadDuality

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Tensor-Product Sampling Overhead, QMC Additivity, and Proposition 4 Disproof

Tensor-product subadditivity `ν(ρ ⊗ σ) ≤ ν(ρ) + ν(σ)`, sharp additivity repairs under
symmetric dual optimizers or when one factor is a quantum Markov chain (`IsQMC`), and an exact
rational disproof and non-vacuity witness for Proposition 4 (`main.tex:560-609`), showing strict
subadditivity `ν(ρ ⊗ ρ) < 2 ν(ρ)`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2312_02031

/-! ### 1. Tripartite Tensor Product, Subadditivity, and Sharp Additivity Repairs -/

section TensorProduct

/-- Tripartite tensor product `ρ_{ABC} ⊗ σ_{\hat{A}\hat{B}\hat{C}}` reindexed into
`(A₁ × A₂) × ((B₁ × B₂) × (C₁ × C₂))`. -/
def tripartiteTensor {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    (ρ : CStarMatrix (A₁ × (B₁ × C₁)) (A₁ × (B₁ × C₁)) ℂ)
    (σ : CStarMatrix (A₂ × (B₂ × C₂)) (A₂ × (B₂ × C₂)) ℂ) :
    CStarMatrix ((A₁ × A₂) × ((B₁ × B₂) × (C₁ × C₂)))
      ((A₁ × A₂) × ((B₁ × B₂) × (C₁ × C₂))) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun ⟨⟨a₁, a₂⟩, ⟨⟨b₁, b₂⟩, ⟨c₁, c₂⟩⟩⟩
      ⟨⟨a₁', a₂'⟩, ⟨⟨b₁', b₂'⟩, ⟨c₁', c₂'⟩⟩⟩ ↦
    ρ (a₁, (b₁, c₁)) (a₁', (b₁', c₁')) * σ (a₂, (b₂, c₂)) (a₂', (b₂', c₂')))

theorem tripartiteTensor_def {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    (ρ : CStarMatrix (A₁ × (B₁ × C₁)) (A₁ × (B₁ × C₁)) ℂ)
    (σ : CStarMatrix (A₂ × (B₂ × C₂)) (A₂ × (B₂ × C₂)) ℂ) :
    tripartiteTensor ρ σ = CStarMatrix.ofMatrix (Matrix.of
      fun ⟨⟨a₁, a₂⟩, ⟨⟨b₁, b₂⟩, ⟨c₁, c₂⟩⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨⟨b₁', b₂'⟩, ⟨c₁', c₂'⟩⟩⟩ ↦
        ρ (a₁, (b₁, c₁)) (a₁', (b₁', c₁')) * σ (a₂, (b₂, c₂)) (a₂', (b₂', c₂'))) := by rfl

@[simp] theorem tripartiteTensor_apply {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    (ρ : CStarMatrix (A₁ × (B₁ × C₁)) (A₁ × (B₁ × C₁)) ℂ)
    (σ : CStarMatrix (A₂ × (B₂ × C₂)) (A₂ × (B₂ × C₂)) ℂ)
    (a₁ a₁' : A₁) (a₂ a₂' : A₂) (b₁ b₁' : B₁) (b₂ b₂' : B₂) (c₁ c₁' : C₁) (c₂ c₂' : C₂) :
    tripartiteTensor ρ σ ((a₁, a₂), ((b₁, b₂), (c₁, c₂)))
        ((a₁', a₂'), ((b₁', b₂'), (c₁', c₂'))) =
      ρ (a₁, (b₁, c₁)) (a₁', (b₁', c₁')) * σ (a₂, (b₂, c₂)) (a₂', (b₂', c₂')) := by rfl

private def tripartiteSwapEquiv (A₁ B₁ C₁ A₂ B₂ C₂ : Type*) :
    (A₁ × (B₁ × C₁)) × (A₂ × (B₂ × C₂)) ≃ (A₁ × A₂) × ((B₁ × B₂) × (C₁ × C₂)) where
  toFun p := ((p.1.1, p.2.1), ((p.1.2.1, p.2.2.1), (p.1.2.2, p.2.2.2)))
  invFun q := ((q.1.1, (q.2.1.1, q.2.2.1)), (q.1.2, (q.2.1.2, q.2.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

theorem tripartiteTensor_isDensityMatrix {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    [Fintype A₁] [Fintype B₁] [Fintype C₁] [Fintype A₂] [Fintype B₂] [Fintype C₂]
    {ρ : CStarMatrix (A₁ × (B₁ × C₁)) (A₁ × (B₁ × C₁)) ℂ}
    {σ : CStarMatrix (A₂ × (B₂ × C₂)) (A₂ × (B₂ × C₂)) ℂ}
    (hρ : CStarMatrix.IsDensityMatrix ρ) (hσ : CStarMatrix.IsDensityMatrix σ) :
    CStarMatrix.IsDensityMatrix (tripartiteTensor ρ σ) := by
  classical
  refine (CStarMatrix.isDensityMatrix_iff _).mpr ⟨?_, ?_⟩
  · rw [CStarMatrix.nonneg_iff_posSemidef]
    have hρ' := CStarMatrix.nonneg_iff_posSemidef.mp hρ.nonneg
    have hσ' := CStarMatrix.nonneg_iff_posSemidef.mp hσ.nonneg
    have heq : CStarMatrix.ofMatrix.symm (tripartiteTensor ρ σ) =
        (CStarMatrix.ofMatrix.symm ρ ⊗ₖ CStarMatrix.ofMatrix.symm σ).submatrix
          (tripartiteSwapEquiv A₁ B₁ C₁ A₂ B₂ C₂).symm
          (tripartiteSwapEquiv A₁ B₁ C₁ A₂ B₂ C₂).symm := by
      ext p q; rfl
    rw [heq]
    exact (hρ'.kronecker hσ').submatrix _
  · have heq : CStarMatrix.trace (tripartiteTensor ρ σ) =
        (CStarMatrix.ofMatrix.symm ρ ⊗ₖ CStarMatrix.ofMatrix.symm σ).trace := by
      simp only [CStarMatrix.trace_def, Matrix.trace, Matrix.diag_apply]
      exact (Fintype.sum_equiv (tripartiteSwapEquiv A₁ B₁ C₁ A₂ B₂ C₂).symm
        (fun p ↦ CStarMatrix.ofMatrix.symm (tripartiteTensor ρ σ) p p)
        (fun q ↦ (CStarMatrix.ofMatrix.symm ρ ⊗ₖ CStarMatrix.ofMatrix.symm σ) q q)
        (fun _ ↦ rfl))
    rw [heq, Matrix.trace_kronecker, ← CStarMatrix.trace_def, ← CStarMatrix.trace_def,
      hρ.trace_eq_one, hσ.trace_eq_one, mul_one]

theorem partialTraceC_tripartiteTensor {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    [Fintype C₁] [Fintype C₂]
    (ρ : CStarMatrix (A₁ × (B₁ × C₁)) (A₁ × (B₁ × C₁)) ℂ)
    (σ : CStarMatrix (A₂ × (B₂ × C₂)) (A₂ × (B₂ × C₂)) ℂ)
    (a₁ a₁' : A₁) (a₂ a₂' : A₂) (b₁ b₁' : B₁) (b₂ b₂' : B₂) :
    partialTraceC (A₁ × A₂) (B₁ × B₂) (C₁ × C₂) (tripartiteTensor ρ σ)
        ((a₁, a₂), (b₁, b₂)) ((a₁', a₂'), (b₁', b₂')) =
      partialTraceC A₁ B₁ C₁ ρ (a₁, b₁) (a₁', b₁') *
        partialTraceC A₂ B₂ C₂ σ (a₂, b₂) (a₂', b₂') := by
  simp only [partialTraceC_apply, Fintype.sum_prod_type, tripartiteTensor_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]

private def swapBCEquiv (B₁ B₂ C₁ C₂ : Type*) :
    ((B₁ × (B₁ × C₁)) × (B₂ × (B₂ × C₂))) ≃ ((B₁ × B₂) × ((B₁ × B₂) × (C₁ × C₂))) where
  toFun p := ((p.1.1, p.2.1), ((p.1.2.1, p.2.2.1), (p.1.2.2, p.2.2.2)))
  invFun q := ((q.1.1, (q.2.1.1, q.2.2.1)), (q.1.2, (q.2.1.2, q.2.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Tensor product of Choi operators `J₁` on `B₁ × (B₁ × C₁)` and `J₂` on `B₂ × (B₂ × C₂)`,
reindexed onto `(B₁ × B₂) × ((B₁ × B₂) × (C₁ × C₂))`. -/
def tensorChoi {B₁ C₁ B₂ C₂ : Type*}
    (J₁ : CStarMatrix (B₁ × (B₁ × C₁)) (B₁ × (B₁ × C₁)) ℂ)
    (J₂ : CStarMatrix (B₂ × (B₂ × C₂)) (B₂ × (B₂ × C₂)) ℂ) :
    CStarMatrix ((B₁ × B₂) × ((B₁ × B₂) × (C₁ × C₂)))
      ((B₁ × B₂) × ((B₁ × B₂) × (C₁ × C₂))) ℂ :=
  CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm J₁ ⊗ₖ CStarMatrix.ofMatrix.symm J₂).submatrix
    (swapBCEquiv B₁ B₂ C₁ C₂).symm (swapBCEquiv B₁ B₂ C₁ C₂).symm)

theorem tensorChoi_def {B₁ C₁ B₂ C₂ : Type*}
    (J₁ : CStarMatrix (B₁ × (B₁ × C₁)) (B₁ × (B₁ × C₁)) ℂ)
    (J₂ : CStarMatrix (B₂ × (B₂ × C₂)) (B₂ × (B₂ × C₂)) ℂ) :
    tensorChoi J₁ J₂ = CStarMatrix.ofMatrix (Matrix.of
      fun ⟨⟨b₁, b₂⟩, ⟨⟨b₁'', b₂''⟩, ⟨c₁'', c₂''⟩⟩⟩
        ⟨⟨b₁', b₂'⟩, ⟨⟨b₁''', b₂'''⟩, ⟨c₁''', c₂'''⟩⟩⟩ ↦
        J₁ (b₁, (b₁'', c₁'')) (b₁', (b₁''', c₁''')) *
          J₂ (b₂, (b₂'', c₂'')) (b₂', (b₂''', c₂'''))) := by rfl

@[simp] theorem tensorChoi_apply {B₁ C₁ B₂ C₂ : Type*}
    (J₁ : CStarMatrix (B₁ × (B₁ × C₁)) (B₁ × (B₁ × C₁)) ℂ)
    (J₂ : CStarMatrix (B₂ × (B₂ × C₂)) (B₂ × (B₂ × C₂)) ℂ)
    (b₁ b₁' b₁'' b₁''' : B₁) (b₂ b₂' b₂'' b₂''' : B₂) (c₁'' c₁''' : C₁) (c₂'' c₂''' : C₂) :
    tensorChoi J₁ J₂ ((b₁, b₂), ((b₁'', b₂''), (c₁'', c₂'')))
        ((b₁', b₂'), ((b₁''', b₂'''), (c₁''', c₂'''))) =
      J₁ (b₁, (b₁'', c₁'')) (b₁', (b₁''', c₁''')) *
        J₂ (b₂, (b₂'', c₂'')) (b₂', (b₂''', c₂''')) := by rfl

private lemma tensorChoi_nonneg {B₁ C₁ B₂ C₂ : Type*} [Fintype B₁] [Fintype C₁]
    [Fintype B₂] [Fintype C₂]
    {J₁ : CStarMatrix (B₁ × (B₁ × C₁)) (B₁ × (B₁ × C₁)) ℂ}
    {J₂ : CStarMatrix (B₂ × (B₂ × C₂)) (B₂ × (B₂ × C₂)) ℂ}
    (h₁ : 0 ≤ J₁) (h₂ : 0 ≤ J₂) : 0 ≤ tensorChoi J₁ J₂ := by
  rw [CStarMatrix.nonneg_iff_posSemidef]
  have heq : CStarMatrix.ofMatrix.symm (tensorChoi J₁ J₂) =
      (CStarMatrix.ofMatrix.symm J₁ ⊗ₖ CStarMatrix.ofMatrix.symm J₂).submatrix
        (swapBCEquiv B₁ B₂ C₁ C₂).symm (swapBCEquiv B₁ B₂ C₁ C₂).symm := by
    ext p q; rfl
  rw [heq]
  exact ((CStarMatrix.nonneg_iff_posSemidef.mp h₁).kronecker
    (CStarMatrix.nonneg_iff_posSemidef.mp h₂)).submatrix _

private lemma partialTraceRight_tensorChoi {B₁ C₁ B₂ C₂ : Type*}
    [Fintype B₁] [Fintype C₁] [Fintype B₂] [Fintype C₂] [DecidableEq B₁] [DecidableEq B₂]
    (J₁ : CStarMatrix (B₁ × (B₁ × C₁)) (B₁ × (B₁ × C₁)) ℂ)
    (J₂ : CStarMatrix (B₂ × (B₂ × C₂)) (B₂ × (B₂ × C₂)) ℂ)
    {c₁ c₂ : ℝ}
    (hpt₁ : CStarMatrix.partialTraceRightLinearMap B₁ (B₁ × C₁) J₁ = (c₁ : ℂ) • 1)
    (hpt₂ : CStarMatrix.partialTraceRightLinearMap B₂ (B₂ × C₂) J₂ = (c₂ : ℂ) • 1) :
    CStarMatrix.partialTraceRightLinearMap (B₁ × B₂) ((B₁ × B₂) × (C₁ × C₂))
        (tensorChoi J₁ J₂) =
      ((c₁ * c₂ : ℝ) : ℂ) • (1 : CStarMatrix (B₁ × B₂) (B₁ × B₂) ℂ) := by
  ext ⟨b₁, b₂⟩ ⟨b₁', b₂'⟩
  simp only [CStarMatrix.partialTraceRightLinearMap_apply, Fintype.sum_prod_type, tensorChoi_apply,
    CStarMatrix.smul_apply, CStarMatrix.one_apply, smul_eq_mul, Complex.ofReal_mul]
  have h1 := congrArg (fun X : CStarMatrix B₁ B₁ ℂ ↦ X b₁ b₁') hpt₁
  have h2 := congrArg (fun X : CStarMatrix B₂ B₂ ℂ ↦ X b₂ b₂') hpt₂
  simp only [CStarMatrix.partialTraceRightLinearMap_apply, Fintype.sum_prod_type,
    CStarMatrix.smul_apply, CStarMatrix.one_apply, smul_eq_mul] at h1 h2
  calc ∑ b₁'' : B₁, ∑ b₂'' : B₂, ∑ c₁'' : C₁, ∑ c₂'' : C₂,
        J₁ (b₁, (b₁'', c₁'')) (b₁', (b₁'', c₁'')) * J₂ (b₂, (b₂'', c₂'')) (b₂', (b₂'', c₂''))
      = ∑ b₁'' : B₁, ∑ c₁'' : C₁, ∑ b₂'' : B₂, ∑ c₂'' : C₂,
          J₁ (b₁, (b₁'', c₁'')) (b₁', (b₁'', c₁'')) *
            J₂ (b₂, (b₂'', c₂'')) (b₂', (b₂'', c₂'')) := by
        apply Finset.sum_congr rfl; intro b₁'' _
        exact Finset.sum_comm
    _ = (∑ b₁'' : B₁, ∑ c₁'' : C₁, J₁ (b₁, (b₁'', c₁'')) (b₁', (b₁'', c₁''))) *
          (∑ b₂'' : B₂, ∑ c₂'' : C₂, J₂ (b₂, (b₂'', c₂'')) (b₂', (b₂'', c₂''))) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = ((c₁ : ℂ) * (if b₁ = b₁' then 1 else 0)) *
          ((c₂ : ℂ) * (if b₂ = b₂' then 1 else 0)) := by rw [h1, h2]
    _ = (c₁ : ℂ) * (c₂ : ℂ) * if (b₁, b₂) = (b₁', b₂') then 1 else 0 := by
        by_cases hb1 : b₁ = b₁' <;> by_cases hb2 : b₂ = b₂' <;>
          simp [hb1, hb2, Prod.ext_iff]

private lemma samplingChoiAction_tripartiteTensor_tensorChoi {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    [Fintype B₁] [Fintype C₁] [Fintype B₂] [Fintype C₂]
    (ρ : CStarMatrix (A₁ × (B₁ × C₁)) (A₁ × (B₁ × C₁)) ℂ)
    (σ : CStarMatrix (A₂ × (B₂ × C₂)) (A₂ × (B₂ × C₂)) ℂ)
    (J₁ : CStarMatrix (B₁ × (B₁ × C₁)) (B₁ × (B₁ × C₁)) ℂ)
    (J₂ : CStarMatrix (B₂ × (B₂ × C₂)) (B₂ × (B₂ × C₂)) ℂ) :
    samplingChoiAction (tripartiteTensor ρ σ) (tensorChoi J₁ J₂) =
      tripartiteTensor (samplingChoiAction ρ J₁) (samplingChoiAction σ J₂) := by
  ext ⟨⟨a₁, a₂⟩, ⟨⟨b₁'', b₂''⟩, ⟨c₁'', c₂''⟩⟩⟩
    ⟨⟨a₁', a₂'⟩, ⟨⟨b₁''', b₂'''⟩, ⟨c₁''', c₂'''⟩⟩⟩
  simp only [samplingChoiAction_apply, Fintype.sum_prod_type, partialTraceC_tripartiteTensor,
    tensorChoi_apply, tripartiteTensor_apply]
  calc ∑ b₁ : B₁, ∑ b₂ : B₂, ∑ b₁' : B₁, ∑ b₂' : B₂,
        partialTraceC A₁ B₁ C₁ ρ (a₁, b₁) (a₁', b₁') *
          partialTraceC A₂ B₂ C₂ σ (a₂, b₂) (a₂', b₂') *
          (J₁ (b₁, (b₁'', c₁'')) (b₁', (b₁''', c₁''')) *
            J₂ (b₂, (b₂'', c₂'')) (b₂', (b₂''', c₂''')))
      = ∑ b₁ : B₁, ∑ b₂ : B₂, ∑ b₁' : B₁, ∑ b₂' : B₂,
          (partialTraceC A₁ B₁ C₁ ρ (a₁, b₁) (a₁', b₁') *
            J₁ (b₁, (b₁'', c₁'')) (b₁', (b₁''', c₁'''))) *
          (partialTraceC A₂ B₂ C₂ σ (a₂, b₂) (a₂', b₂') *
            J₂ (b₂, (b₂'', c₂'')) (b₂', (b₂''', c₂'''))) := by
        refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦
          Finset.sum_congr rfl fun b₁' _ ↦ Finset.sum_congr rfl fun b₂' _ ↦ ?_
        ring
    _ = ∑ b₁ : B₁, ∑ b₁' : B₁, ∑ b₂ : B₂, ∑ b₂' : B₂,
          (partialTraceC A₁ B₁ C₁ ρ (a₁, b₁) (a₁', b₁') *
            J₁ (b₁, (b₁'', c₁'')) (b₁', (b₁''', c₁'''))) *
          (partialTraceC A₂ B₂ C₂ σ (a₂, b₂) (a₂', b₂') *
            J₂ (b₂, (b₂'', c₂'')) (b₂', (b₂''', c₂'''))) := by
        apply Finset.sum_congr rfl; intro b₁ _
        exact Finset.sum_comm
    _ = (∑ b₁ : B₁, ∑ b₁' : B₁,
          partialTraceC A₁ B₁ C₁ ρ (a₁, b₁) (a₁', b₁') *
            J₁ (b₁, (b₁'', c₁'')) (b₁', (b₁''', c₁'''))) *
          (∑ b₂ : B₂, ∑ b₂' : B₂,
            partialTraceC A₂ B₂ C₂ σ (a₂, b₂) (a₂', b₂') *
              J₂ (b₂, (b₂'', c₂'')) (b₂', (b₂''', c₂'''))) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

theorem samplingPrimalFeasible_tripartiteTensor {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    [Fintype B₁] [Fintype C₁] [Fintype B₂] [Fintype C₂]
    {ρ : CStarMatrix (A₁ × (B₁ × C₁)) (A₁ × (B₁ × C₁)) ℂ}
    {σ : CStarMatrix (A₂ × (B₂ × C₂)) (A₂ × (B₂ × C₂)) ℂ}
    {c₁ c₂ d₁ d₂ : ℝ}
    {J₁ J₂ : CStarMatrix (B₁ × (B₁ × C₁)) (B₁ × (B₁ × C₁)) ℂ}
    {L₁ L₂ : CStarMatrix (B₂ × (B₂ × C₂)) (B₂ × (B₂ × C₂)) ℂ}
    (hp₁ : SamplingPrimalFeasible ρ c₁ c₂ J₁ J₂)
    (hp₂ : SamplingPrimalFeasible σ d₁ d₂ L₁ L₂) :
    SamplingPrimalFeasible (tripartiteTensor ρ σ) (c₁ * d₁ + c₂ * d₂) (c₁ * d₂ + c₂ * d₁)
      (tensorChoi J₁ L₁ + tensorChoi J₂ L₂) (tensorChoi J₁ L₂ + tensorChoi J₂ L₁) := by
  classical
  obtain ⟨hc₁, hc₂, hJ₁, hJ₂, hpt₁, hpt₂, hact₁⟩ :=
    (samplingPrimalFeasible_iff ρ c₁ c₂ J₁ J₂).mp hp₁
  obtain ⟨hd₁, hd₂, hL₁, hL₂, hptL₁, hptL₂, hact₂⟩ :=
    (samplingPrimalFeasible_iff σ d₁ d₂ L₁ L₂).mp hp₂
  rw [samplingPrimalFeasible_iff]
  refine ⟨by nlinarith, by nlinarith,
    add_nonneg (tensorChoi_nonneg hJ₁ hL₁) (tensorChoi_nonneg hJ₂ hL₂),
    add_nonneg (tensorChoi_nonneg hJ₁ hL₂) (tensorChoi_nonneg hJ₂ hL₁), ?_, ?_, ?_⟩
  · rw [map_add, partialTraceRight_tensorChoi J₁ L₁ hpt₁ hptL₁,
      partialTraceRight_tensorChoi J₂ L₂ hpt₂ hptL₂, ← add_smul, Complex.ofReal_add]
  · rw [map_add, partialTraceRight_tensorChoi J₁ L₂ hpt₁ hptL₂,
      partialTraceRight_tensorChoi J₂ L₁ hpt₂ hptL₁, ← add_smul, Complex.ofReal_add]
  · have hdiff : (tensorChoi J₁ L₁ + tensorChoi J₂ L₂) - (tensorChoi J₁ L₂ + tensorChoi J₂ L₁) =
        (tensorChoi J₁ L₁ - tensorChoi J₁ L₂) - (tensorChoi J₂ L₁ - tensorChoi J₂ L₂) := by
      abel
    rw [hdiff, samplingChoiAction_sub, samplingChoiAction_sub, samplingChoiAction_sub,
      samplingChoiAction_tripartiteTensor_tensorChoi,
      samplingChoiAction_tripartiteTensor_tensorChoi,
      samplingChoiAction_tripartiteTensor_tensorChoi,
      samplingChoiAction_tripartiteTensor_tensorChoi]
    ext ⟨⟨a₁, a₂⟩, ⟨⟨b₁'', b₂''⟩, ⟨c₁'', c₂''⟩⟩⟩
      ⟨⟨a₁', a₂'⟩, ⟨⟨b₁''', b₂'''⟩, ⟨c₁''', c₂'''⟩⟩⟩
    have e1 := congrArg (fun X : CStarMatrix (A₁ × (B₁ × C₁)) _ ℂ ↦
      X (a₁, (b₁'', c₁'')) (a₁', (b₁''', c₁'''))) hact₁
    have e2 := congrArg (fun Y : CStarMatrix (A₂ × (B₂ × C₂)) _ ℂ ↦
      Y (a₂, (b₂'', c₂'')) (a₂', (b₂''', c₂'''))) hact₂
    rw [samplingChoiAction_sub] at e1 e2
    simp only [CStarMatrix.sub_apply, tripartiteTensor_apply] at e1 e2 ⊢
    rw [← e1, ← e2]
    ring

/-- Tensor product of two VQMCs is a VQMC. -/
theorem tripartiteTensor_isVQMC {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    [Fintype A₁] [Fintype B₁] [Fintype C₁] [Fintype A₂] [Fintype B₂] [Fintype C₂]
    {ρ : CStarMatrix (A₁ × (B₁ × C₁)) (A₁ × (B₁ × C₁)) ℂ}
    {σ : CStarMatrix (A₂ × (B₂ × C₂)) (A₂ × (B₂ × C₂)) ℂ}
    (hρ : IsVQMC ρ) (hσ : IsVQMC σ) : IsVQMC (tripartiteTensor ρ σ) := by
  obtain ⟨r₁, hr₁⟩ := qpdOverheadSet_nonempty_of_isVQMC hρ
  obtain ⟨r₂, hr₂⟩ := qpdOverheadSet_nonempty_of_isVQMC hσ
  obtain ⟨c₁, c₂, J₁, J₂, hp₁, _⟩ := (samplingPrimal_iff_qpd hρ.isDensityMatrix r₁).mp hr₁
  obtain ⟨d₁, d₂, L₁, L₂, hp₂, _⟩ := (samplingPrimal_iff_qpd hσ.isDensityMatrix r₂).mp hr₂
  exact isVQMC_of_samplingPrimalFeasible
    (tripartiteTensor_isDensityMatrix hρ.isDensityMatrix hσ.isDensityMatrix)
    (samplingPrimalFeasible_tripartiteTensor hp₁ hp₂)

/-- General submultiplicativity `2^{ν(ρ ⊗ σ)} ≤ 2^{ν(ρ)} · 2^{ν(σ)}` (`main.tex:568-581`). -/
theorem expSamplingOverhead_tripartiteTensor_le {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    [Fintype A₁] [Fintype B₁] [Fintype C₁] [Fintype A₂] [Fintype B₂] [Fintype C₂]
    {ρ : CStarMatrix (A₁ × (B₁ × C₁)) (A₁ × (B₁ × C₁)) ℂ}
    {σ : CStarMatrix (A₂ × (B₂ × C₂)) (A₂ × (B₂ × C₂)) ℂ}
    (hρ : IsVQMC ρ) (hσ : IsVQMC σ) :
    expSamplingOverhead (tripartiteTensor ρ σ) ≤
      expSamplingOverhead ρ * expSamplingOverhead σ := by
  have hden := tripartiteTensor_isDensityMatrix hρ.isDensityMatrix hσ.isDensityMatrix
  have hprod_le : ∀ r₁ ∈ qpdOverheadSet ρ, ∀ r₂ ∈ qpdOverheadSet σ,
      expSamplingOverhead (tripartiteTensor ρ σ) ≤ r₁ * r₂ := by
    intro r₁ hr₁ r₂ hr₂
    obtain ⟨c₁, c₂, J₁, J₂, hp₁, rfl⟩ := (samplingPrimal_iff_qpd hρ.isDensityMatrix r₁).mp hr₁
    obtain ⟨d₁, d₂, L₁, L₂, hp₂, rfl⟩ := (samplingPrimal_iff_qpd hσ.isDensityMatrix r₂).mp hr₂
    have hle := expSamplingOverhead_le_of_primalFeasible hden
      (samplingPrimalFeasible_tripartiteTensor hp₁ hp₂)
    linarith
  have h_right (r₁ : ℝ) (hr₁ : r₁ ∈ qpdOverheadSet ρ) :
      expSamplingOverhead (tripartiteTensor ρ σ) ≤ r₁ * expSamplingOverhead σ := by
    have hr₁_pos : 0 < r₁ :=
      lt_of_lt_of_le one_pos (one_le_of_mem_qpdOverheadSet hρ.isDensityMatrix hr₁)
    have hle_div : expSamplingOverhead (tripartiteTensor ρ σ) / r₁ ≤ expSamplingOverhead σ := by
      conv_rhs => rw [expSamplingOverhead_def]
      refine le_csInf (qpdOverheadSet_nonempty_of_isVQMC hσ) fun r₂ hr₂ ↦ ?_
      rw [div_le_iff₀ hr₁_pos, mul_comm]
      exact hprod_le r₁ hr₁ r₂ hr₂
    rw [mul_comm]
    exact (div_le_iff₀ hr₁_pos).mp hle_div
  have hσ_pos : 0 < expSamplingOverhead σ :=
    lt_of_lt_of_le one_pos (one_le_expSamplingOverhead hσ)
  have hle_div : expSamplingOverhead (tripartiteTensor ρ σ) / expSamplingOverhead σ ≤
      expSamplingOverhead ρ := by
    conv_rhs => rw [expSamplingOverhead_def]
    refine le_csInf (qpdOverheadSet_nonempty_of_isVQMC hρ) fun r₁ hr₁ ↦ ?_
    rw [div_le_iff₀ hσ_pos]
    exact h_right r₁ hr₁
  exact (div_le_iff₀ hσ_pos).mp hle_div

/-- General subadditivity `ν(ρ ⊗ σ) ≤ ν(ρ) + ν(σ)` (`main.tex:568-581`). -/
theorem samplingOverhead_tripartiteTensor_le {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    [Fintype A₁] [Fintype B₁] [Fintype C₁] [Fintype A₂] [Fintype B₂] [Fintype C₂]
    {ρ : CStarMatrix (A₁ × (B₁ × C₁)) (A₁ × (B₁ × C₁)) ℂ}
    {σ : CStarMatrix (A₂ × (B₂ × C₂)) (A₂ × (B₂ × C₂)) ℂ}
    (hρ : IsVQMC ρ) (hσ : IsVQMC σ) :
    samplingOverhead (tripartiteTensor ρ σ) ≤ samplingOverhead ρ + samplingOverhead σ := by
  have hρ_pos : 0 < expSamplingOverhead ρ :=
    lt_of_lt_of_le one_pos (one_le_expSamplingOverhead hρ)
  have hσ_pos : 0 < expSamplingOverhead σ :=
    lt_of_lt_of_le one_pos (one_le_expSamplingOverhead hσ)
  have ht_pos : 0 < expSamplingOverhead (tripartiteTensor ρ σ) :=
    lt_of_lt_of_le one_pos (one_le_expSamplingOverhead (tripartiteTensor_isVQMC hρ hσ))
  rw [samplingOverhead_def, samplingOverhead_def, samplingOverhead_def,
    ← Real.logb_mul hρ_pos.ne' hσ_pos.ne']
  exact Real.logb_le_logb_of_le (by norm_num) ht_pos
    (expSamplingOverhead_tripartiteTensor_le hρ hσ)

private lemma isSelfAdjoint_tripartiteTensor {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    {X₁ : CStarMatrix (A₁ × (B₁ × C₁)) (A₁ × (B₁ × C₁)) ℂ}
    {X₂ : CStarMatrix (A₂ × (B₂ × C₂)) (A₂ × (B₂ × C₂)) ℂ}
    (h₁ : IsSelfAdjoint X₁) (h₂ : IsSelfAdjoint X₂) :
    IsSelfAdjoint (tripartiteTensor X₁ X₂) := by
  rw [IsSelfAdjoint]
  ext ⟨⟨a₁, a₂⟩, ⟨⟨b₁, b₂⟩, ⟨c₁, c₂⟩⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨⟨b₁', b₂'⟩, ⟨c₁', c₂'⟩⟩⟩
  have e1 := congrArg (fun X : CStarMatrix (A₁ × (B₁ × C₁)) _ ℂ ↦
    X (a₁, (b₁, c₁)) (a₁', (b₁', c₁'))) h₁.star_eq
  have e2 := congrArg (fun Y : CStarMatrix (A₂ × (B₂ × C₂)) _ ℂ ↦
    Y (a₂, (b₂, c₂)) (a₂', (b₂', c₂'))) h₂.star_eq
  simp only [CStarMatrix.star_apply, tripartiteTensor_apply, star_mul'] at e1 e2 ⊢
  rw [e1, e2, mul_comm]

private lemma isSelfAdjoint_kronecker_cstar {B₁ B₂ : Type*}
    {M₁ : CStarMatrix B₁ B₁ ℂ} {M₂ : CStarMatrix B₂ B₂ ℂ}
    (h₁ : IsSelfAdjoint M₁) (h₂ : IsSelfAdjoint M₂) :
    IsSelfAdjoint
      (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm M₁ ⊗ₖ CStarMatrix.ofMatrix.symm M₂)) := by
  rw [CStarMatrix.isSelfAdjoint_iff_isHermitian, Equiv.symm_apply_apply, Matrix.IsHermitian,
    Matrix.conjTranspose_kronecker,
    (CStarMatrix.isSelfAdjoint_iff_isHermitian _).mp h₁,
    (CStarMatrix.isSelfAdjoint_iff_isHermitian _).mp h₂]

private lemma samplingDualContraction_tripartiteTensor {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    [Fintype A₁] [Fintype C₁] [Fintype A₂] [Fintype C₂]
    (ρ K₁ : CStarMatrix (A₁ × (B₁ × C₁)) (A₁ × (B₁ × C₁)) ℂ)
    (σ K₂ : CStarMatrix (A₂ × (B₂ × C₂)) (A₂ × (B₂ × C₂)) ℂ) :
    samplingDualContraction (tripartiteTensor ρ σ) (tripartiteTensor K₁ K₂) =
      tensorChoi (samplingDualContraction ρ K₁) (samplingDualContraction σ K₂) := by
  ext ⟨⟨b₁, b₂⟩, ⟨⟨b₁'', b₂''⟩, ⟨c₁'', c₂''⟩⟩⟩
    ⟨⟨b₁', b₂'⟩, ⟨⟨b₁''', b₂'''⟩, ⟨c₁''', c₂'''⟩⟩⟩
  simp only [samplingDualContraction_apply, Fintype.sum_prod_type, partialTraceC_tripartiteTensor,
    tripartiteTensor_apply, tensorChoi_apply]
  calc ∑ a₁ : A₁, ∑ a₂ : A₂, ∑ a₁' : A₁, ∑ a₂' : A₂,
        partialTraceC A₁ B₁ C₁ ρ (a₁', b₁') (a₁, b₁) *
          partialTraceC A₂ B₂ C₂ σ (a₂', b₂') (a₂, b₂) *
          (K₁ (a₁, (b₁'', c₁'')) (a₁', (b₁''', c₁''')) *
            K₂ (a₂, (b₂'', c₂'')) (a₂', (b₂''', c₂''')))
      = ∑ a₁ : A₁, ∑ a₂ : A₂, ∑ a₁' : A₁, ∑ a₂' : A₂,
          (partialTraceC A₁ B₁ C₁ ρ (a₁', b₁') (a₁, b₁) *
            K₁ (a₁, (b₁'', c₁'')) (a₁', (b₁''', c₁'''))) *
          (partialTraceC A₂ B₂ C₂ σ (a₂', b₂') (a₂, b₂) *
            K₂ (a₂, (b₂'', c₂'')) (a₂', (b₂''', c₂'''))) := by
        refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦
          Finset.sum_congr rfl fun a₁' _ ↦ Finset.sum_congr rfl fun a₂' _ ↦ ?_
        ring
    _ = ∑ a₁ : A₁, ∑ a₁' : A₁, ∑ a₂ : A₂, ∑ a₂' : A₂,
          (partialTraceC A₁ B₁ C₁ ρ (a₁', b₁') (a₁, b₁) *
            K₁ (a₁, (b₁'', c₁'')) (a₁', (b₁''', c₁'''))) *
          (partialTraceC A₂ B₂ C₂ σ (a₂', b₂') (a₂, b₂) *
            K₂ (a₂, (b₂'', c₂'')) (a₂', (b₂''', c₂'''))) := by
        apply Finset.sum_congr rfl; intro a₁ _
        exact Finset.sum_comm
    _ = (∑ a₁ : A₁, ∑ a₁' : A₁,
          partialTraceC A₁ B₁ C₁ ρ (a₁', b₁') (a₁, b₁) *
            K₁ (a₁, (b₁'', c₁'')) (a₁', (b₁''', c₁'''))) *
          (∑ a₂ : A₂, ∑ a₂' : A₂,
            partialTraceC A₂ B₂ C₂ σ (a₂', b₂') (a₂, b₂) *
              K₂ (a₂, (b₂'', c₂'')) (a₂', (b₂''', c₂'''))) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

private lemma trace_tripartiteTensor_mul {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    [Fintype A₁] [Fintype B₁] [Fintype C₁] [Fintype A₂] [Fintype B₂] [Fintype C₂]
    (K₁ ρ : CStarMatrix (A₁ × (B₁ × C₁)) (A₁ × (B₁ × C₁)) ℂ)
    (K₂ σ : CStarMatrix (A₂ × (B₂ × C₂)) (A₂ × (B₂ × C₂)) ℂ) :
    CStarMatrix.trace (tripartiteTensor K₁ K₂ * tripartiteTensor ρ σ) =
      CStarMatrix.trace (K₁ * ρ) * CStarMatrix.trace (K₂ * σ) := by
  simp only [CStarMatrix.trace_def, Matrix.trace, Matrix.diag_apply,
    CStarMatrix.ofMatrix_symm_apply, CStarMatrix.mul_apply]
  let f : ((A₁ × (B₁ × C₁)) × (A₁ × (B₁ × C₁))) ×
      ((A₂ × (B₂ × C₂)) × (A₂ × (B₂ × C₂))) → ℂ := fun x ↦
    (K₁ x.1.1 x.1.2 * ρ x.1.2 x.1.1) * (K₂ x.2.1 x.2.2 * σ x.2.2 x.2.1)
  let g : ((A₁ × A₂) × ((B₁ × B₂) × (C₁ × C₂))) ×
      ((A₁ × A₂) × ((B₁ × B₂) × (C₁ × C₂))) → ℂ := fun y ↦
    tripartiteTensor K₁ K₂ y.1 y.2 * tripartiteTensor ρ σ y.2 y.1
  let e : (((A₁ × (B₁ × C₁)) × (A₁ × (B₁ × C₁))) ×
        ((A₂ × (B₂ × C₂)) × (A₂ × (B₂ × C₂)))) ≃
      (((A₁ × A₂) × ((B₁ × B₂) × (C₁ × C₂))) ×
        ((A₁ × A₂) × ((B₁ × B₂) × (C₁ × C₂)))) :=
    { toFun := fun ⟨⟨p₁, q₁⟩, ⟨p₂, q₂⟩⟩ ↦
        ⟨tripartiteSwapEquiv A₁ B₁ C₁ A₂ B₂ C₂ (p₁, p₂),
          tripartiteSwapEquiv A₁ B₁ C₁ A₂ B₂ C₂ (q₁, q₂)⟩
      invFun := fun ⟨u, v⟩ ↦
        ⟨⟨((tripartiteSwapEquiv A₁ B₁ C₁ A₂ B₂ C₂).symm u).1,
            ((tripartiteSwapEquiv A₁ B₁ C₁ A₂ B₂ C₂).symm v).1⟩,
          ⟨((tripartiteSwapEquiv A₁ B₁ C₁ A₂ B₂ C₂).symm u).2,
            ((tripartiteSwapEquiv A₁ B₁ C₁ A₂ B₂ C₂).symm v).2⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hsum : ∑ x, f x = ∑ y, g y := by
    refine Fintype.sum_equiv e f g fun ⟨⟨⟨a₁, ⟨b₁, c₁⟩⟩, ⟨a₁', ⟨b₁', c₁'⟩⟩⟩,
        ⟨⟨a₂, ⟨b₂, c₂⟩⟩, ⟨a₂', ⟨b₂', c₂'⟩⟩⟩⟩ ↦ ?_
    simp only [f, g, e, Equiv.coe_fn_mk, tripartiteSwapEquiv, tripartiteTensor_apply]
    ring
  have hlhs : (∑ x : (A₁ × A₂) × ((B₁ × B₂) × (C₁ × C₂)),
      ∑ y : (A₁ × A₂) × ((B₁ × B₂) × (C₁ × C₂)),
        tripartiteTensor K₁ K₂ x y * tripartiteTensor ρ σ y x) = ∑ y, g y :=
    (Fintype.sum_prod_type g).symm
  have hrhs : (∑ x₁ : A₁ × (B₁ × C₁), ∑ y₁ : A₁ × (B₁ × C₁), K₁ x₁ y₁ * ρ y₁ x₁) *
      (∑ x₂ : A₂ × (B₂ × C₂), ∑ y₂ : A₂ × (B₂ × C₂), K₂ x₂ y₂ * σ y₂ x₂) = ∑ x, f x := by
    symm
    rw [Fintype.sum_prod_type]
    simp only [f]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, Fintype.sum_prod_type]
  rw [hlhs, hrhs, hsum]

private lemma ite_prod_swap_eq_mul {B₁ C₁ B₂ C₂ : Type*}
    [DecidableEq (B₁ × C₁)] [DecidableEq (B₂ × C₂)] [DecidableEq ((B₁ × B₂) × (C₁ × C₂))]
    (b₁'' b₁''' : B₁) (b₂'' b₂''' : B₂) (c₁'' c₁''' : C₁) (c₂'' c₂''' : C₂) :
    (if ((b₁'', b₂''), (c₁'', c₂'')) = ((b₁''', b₂'''), (c₁''', c₂''')) then (1 : ℂ) else 0) =
      (if (b₁'', c₁'') = (b₁''', c₁''') then 1 else 0) *
        (if (b₂'', c₂'') = (b₂''', c₂''') then 1 else 0) := by
  by_cases h1 : (b₁'', c₁'') = (b₁''', c₁''') <;> by_cases h2 : (b₂'', c₂'') = (b₂''', c₂''')
  · rcases Prod.ext_iff.mp h1 with ⟨rfl, rfl⟩
    rcases Prod.ext_iff.mp h2 with ⟨rfl, rfl⟩
    simp
  · have h12 : ((b₁'', b₂''), (c₁'', c₂'')) ≠ ((b₁''', b₂'''), (c₁''', c₂''')) := fun h ↦
      h2 (Prod.ext (congrArg (Prod.snd ∘ Prod.fst) h) (congrArg (Prod.snd ∘ Prod.snd) h))
    simp [h12, h2]
  · have h12 : ((b₁'', b₂''), (c₁'', c₂'')) ≠ ((b₁''', b₂'''), (c₁''', c₂''')) := fun h ↦
      h1 (Prod.ext (congrArg (Prod.fst ∘ Prod.fst) h) (congrArg (Prod.fst ∘ Prod.snd) h))
    simp [h12, h1]
  · have h12 : ((b₁'', b₂''), (c₁'', c₂'')) ≠ ((b₁''', b₂'''), (c₁''', c₂''')) := fun h ↦
      h1 (Prod.ext (congrArg (Prod.fst ∘ Prod.fst) h) (congrArg (Prod.fst ∘ Prod.snd) h))
    simp [h12, h1]

private lemma two_smul_tensor_slack {B₁ C₁ B₂ C₂ : Type*}
    [DecidableEq (B₁ × C₁)] [DecidableEq (B₂ × C₂)] [DecidableEq ((B₁ × B₂) × (C₁ × C₂))]
    (M₁ : CStarMatrix B₁ B₁ ℂ) (M₂ : CStarMatrix B₂ B₂ ℂ)
    (X₁ : CStarMatrix (B₁ × (B₁ × C₁)) (B₁ × (B₁ × C₁)) ℂ)
    (X₂ : CStarMatrix (B₂ × (B₂ × C₂)) (B₂ × (B₂ × C₂)) ℂ) (s : ℝ) :
    ((2 : ℝ) : ℂ) • (CStarMatrix.ofMatrix
      (CStarMatrix.ofMatrix.symm (CStarMatrix.ofMatrix
        (CStarMatrix.ofMatrix.symm M₁ ⊗ₖ CStarMatrix.ofMatrix.symm M₂)) ⊗ₖ
        (1 : Matrix ((B₁ × B₂) × (C₁ × C₂)) ((B₁ × B₂) × (C₁ × C₂)) ℂ)) +
      (s : ℂ) • tensorChoi X₁ X₂) =
      tensorChoi
        (CStarMatrix.ofMatrix
          (CStarMatrix.ofMatrix.symm M₁ ⊗ₖ (1 : Matrix (B₁ × C₁) (B₁ × C₁) ℂ)) + X₁)
        (CStarMatrix.ofMatrix
          (CStarMatrix.ofMatrix.symm M₂ ⊗ₖ (1 : Matrix (B₂ × C₂) (B₂ × C₂) ℂ)) +
          (s : ℂ) • X₂) +
      tensorChoi
        (CStarMatrix.ofMatrix
          (CStarMatrix.ofMatrix.symm M₁ ⊗ₖ (1 : Matrix (B₁ × C₁) (B₁ × C₁) ℂ)) - X₁)
        (CStarMatrix.ofMatrix
          (CStarMatrix.ofMatrix.symm M₂ ⊗ₖ (1 : Matrix (B₂ × C₂) (B₂ × C₂) ℂ)) -
          (s : ℂ) • X₂) := by
  ext ⟨⟨b₁, b₂⟩, ⟨⟨b₁'', b₂''⟩, ⟨c₁'', c₂''⟩⟩⟩
    ⟨⟨b₁', b₂'⟩, ⟨⟨b₁''', b₂'''⟩, ⟨c₁''', c₂'''⟩⟩⟩
  simp only [CStarMatrix.smul_apply, CStarMatrix.sub_apply, CStarMatrix.add_apply,
    tensorChoi_apply, CStarMatrix.ofMatrix_apply, Matrix.kronecker_apply,
    CStarMatrix.ofMatrix_symm_apply, Matrix.one_apply, smul_eq_mul]
  rw [ite_prod_swap_eq_mul]
  push_cast
  ring

/-- **Sharp Repair 1 of Proposition 4**: Additivity holds whenever both factors admit symmetric
dual feasible triples `(K₁, M₁, M₁)` and `(K₂, M₂, M₂)` achieving `expSamplingOverhead`. -/
theorem samplingDualFeasible_tripartiteTensor_of_symmetric {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    [Fintype A₁] [Fintype B₁] [Fintype C₁] [Fintype A₂] [Fintype B₂] [Fintype C₂]
    {ρ K₁ : CStarMatrix (A₁ × (B₁ × C₁)) (A₁ × (B₁ × C₁)) ℂ} {M₁ : CStarMatrix B₁ B₁ ℂ}
    {σ K₂ : CStarMatrix (A₂ × (B₂ × C₂)) (A₂ × (B₂ × C₂)) ℂ} {M₂ : CStarMatrix B₂ B₂ ℂ}
    (h₁ : SamplingDualFeasible ρ K₁ M₁ M₁) (h₂ : SamplingDualFeasible σ K₂ M₂ M₂)
    (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂) :
    SamplingDualFeasible (tripartiteTensor ρ σ) (tripartiteTensor K₁ K₂)
      (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm M₁ ⊗ₖ CStarMatrix.ofMatrix.symm M₂))
      (CStarMatrix.ofMatrix
        (CStarMatrix.ofMatrix.symm M₁ ⊗ₖ CStarMatrix.ofMatrix.symm M₂)) := by
  classical
  obtain ⟨hK₁, hM₁, _, htrM₁, _, hposM₁p, hposM₁n⟩ := (samplingDualFeasible_iff ρ K₁ M₁ M₁).mp h₁
  obtain ⟨hK₂, hM₂, _, htrM₂, _, hposM₂p, hposM₂n⟩ := (samplingDualFeasible_iff σ K₂ M₂ M₂).mp h₂
  rw [samplingDualFeasible_iff]
  have hM12_sa := isSelfAdjoint_kronecker_cstar hM₁ hM₂
  have htrM₁_nn : 0 ≤ (CStarMatrix.trace M₁).re :=
    (RCLike.nonneg_iff.mp (CStarMatrix.nonneg_iff_posSemidef.mp hM₁_nn).trace_nonneg).1
  have htrM₂_nn : 0 ≤ (CStarMatrix.trace M₂).re :=
    (RCLike.nonneg_iff.mp (CStarMatrix.nonneg_iff_posSemidef.mp hM₂_nn).trace_nonneg).1
  have htr12 : (CStarMatrix.trace (CStarMatrix.ofMatrix
      (CStarMatrix.ofMatrix.symm M₁ ⊗ₖ CStarMatrix.ofMatrix.symm M₂))).re ≤ 1 := by
    rw [CStarMatrix.trace_def, Equiv.symm_apply_apply, Matrix.trace_kronecker,
      ← CStarMatrix.trace_def, ← CStarMatrix.trace_def, Complex.mul_re,
      trace_im_eq_zero_of_isSelfAdjoint hM₁, trace_im_eq_zero_of_isSelfAdjoint hM₂,
      mul_zero, sub_zero]
    nlinarith
  let A₁p := CStarMatrix.ofMatrix
    (CStarMatrix.ofMatrix.symm M₁ ⊗ₖ (1 : Matrix (B₁ × C₁) (B₁ × C₁) ℂ)) +
    samplingDualContraction ρ K₁
  let A₁m := CStarMatrix.ofMatrix
    (CStarMatrix.ofMatrix.symm M₁ ⊗ₖ (1 : Matrix (B₁ × C₁) (B₁ × C₁) ℂ)) -
    samplingDualContraction ρ K₁
  let A₂p := CStarMatrix.ofMatrix
    (CStarMatrix.ofMatrix.symm M₂ ⊗ₖ (1 : Matrix (B₂ × C₂) (B₂ × C₂) ℂ)) +
    samplingDualContraction σ K₂
  let A₂m := CStarMatrix.ofMatrix
    (CStarMatrix.ofMatrix.symm M₂ ⊗ₖ (1 : Matrix (B₂ × C₂) (B₂ × C₂) ℂ)) -
    samplingDualContraction σ K₂
  have hpos_sum_pm : 0 ≤ tensorChoi A₁p A₂m + tensorChoi A₁m A₂p :=
    add_nonneg (tensorChoi_nonneg hposM₁n hposM₂p) (tensorChoi_nonneg hposM₁p hposM₂n)
  have hpos_sum_pp : 0 ≤ tensorChoi A₁p A₂p + tensorChoi A₁m A₂m :=
    add_nonneg (tensorChoi_nonneg hposM₁n hposM₂n) (tensorChoi_nonneg hposM₁p hposM₂p)
  have hid_sub : ((2 : ℝ) : ℂ) • (CStarMatrix.ofMatrix
      (CStarMatrix.ofMatrix.symm (CStarMatrix.ofMatrix
        (CStarMatrix.ofMatrix.symm M₁ ⊗ₖ CStarMatrix.ofMatrix.symm M₂)) ⊗ₖ
        (1 : Matrix ((B₁ × B₂) × (C₁ × C₂)) ((B₁ × B₂) × (C₁ × C₂)) ℂ)) -
      samplingDualContraction (tripartiteTensor ρ σ) (tripartiteTensor K₁ K₂)) =
      tensorChoi A₁p A₂m + tensorChoi A₁m A₂p := by
    rw [samplingDualContraction_tripartiteTensor]
    have hs := two_smul_tensor_slack M₁ M₂
      (samplingDualContraction ρ K₁) (samplingDualContraction σ K₂) (-1)
    simpa [A₁p, A₁m, A₂p, A₂m, sub_eq_add_neg, neg_smul] using hs
  have hid_add : ((2 : ℝ) : ℂ) • (CStarMatrix.ofMatrix
      (CStarMatrix.ofMatrix.symm (CStarMatrix.ofMatrix
        (CStarMatrix.ofMatrix.symm M₁ ⊗ₖ CStarMatrix.ofMatrix.symm M₂)) ⊗ₖ
        (1 : Matrix ((B₁ × B₂) × (C₁ × C₂)) ((B₁ × B₂) × (C₁ × C₂)) ℂ)) +
      samplingDualContraction (tripartiteTensor ρ σ) (tripartiteTensor K₁ K₂)) =
      tensorChoi A₁p A₂p + tensorChoi A₁m A₂m := by
    rw [samplingDualContraction_tripartiteTensor]
    have hs := two_smul_tensor_slack M₁ M₂
      (samplingDualContraction ρ K₁) (samplingDualContraction σ K₂) 1
    simpa [A₁p, A₁m, A₂p, A₂m, sub_eq_add_neg] using hs
  have unscale_nonneg : ∀ X : CStarMatrix ((B₁ × B₂) × ((B₁ × B₂) × (C₁ × C₂)))
      ((B₁ × B₂) × ((B₁ × B₂) × (C₁ × C₂))) ℂ, 0 ≤ ((2 : ℝ) : ℂ) • X → 0 ≤ X := by
    intro X hX
    rw [CStarMatrix.nonneg_iff_posSemidef] at hX ⊢
    have hsm : CStarMatrix.ofMatrix.symm X =
        (2⁻¹ : ℝ) • CStarMatrix.ofMatrix.symm (((2 : ℝ) : ℂ) • X) := by
      ext i j
      simp only [CStarMatrix.ofMatrix_symm_apply, Matrix.smul_apply, CStarMatrix.smul_apply,
        Complex.real_smul, smul_eq_mul, Complex.ofReal_ofNat]
      push_cast; ring
    rw [hsm]
    exact hX.smul (by norm_num)
  exact ⟨isSelfAdjoint_tripartiteTensor hK₁ hK₂, hM12_sa, hM12_sa, htr12, htr12,
    unscale_nonneg _ (hid_sub.symm ▸ hpos_sum_pm),
    unscale_nonneg _ (hid_add.symm ▸ hpos_sum_pp)⟩

theorem samplingOverhead_tripartiteTensor_eq_of_symmetric_dual {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    [Fintype A₁] [Fintype B₁] [Fintype C₁] [Fintype A₂] [Fintype B₂] [Fintype C₂]
    {ρ : CStarMatrix (A₁ × (B₁ × C₁)) (A₁ × (B₁ × C₁)) ℂ}
    {σ : CStarMatrix (A₂ × (B₂ × C₂)) (A₂ × (B₂ × C₂)) ℂ}
    (hρ : IsVQMC ρ) (hσ : IsVQMC σ)
    (hsym₁ : ∃ K₁ M₁, SamplingDualFeasible ρ K₁ M₁ M₁ ∧ 0 ≤ M₁ ∧
      (CStarMatrix.trace (K₁ * ρ)).re = expSamplingOverhead ρ)
    (hsym₂ : ∃ K₂ M₂, SamplingDualFeasible σ K₂ M₂ M₂ ∧ 0 ≤ M₂ ∧
      (CStarMatrix.trace (K₂ * σ)).re = expSamplingOverhead σ) :
    samplingOverhead (tripartiteTensor ρ σ) = samplingOverhead ρ + samplingOverhead σ := by
  classical
  obtain ⟨K₁, M₁, hd₁, hM₁_nn, hobj₁⟩ := hsym₁
  obtain ⟨K₂, M₂, hd₂, hM₂_nn, hobj₂⟩ := hsym₂
  have hd12 := samplingDualFeasible_tripartiteTensor_of_symmetric hd₁ hd₂ hM₁_nn hM₂_nn
  have hK1_im : (CStarMatrix.trace (K₁ * ρ)).im = 0 := by
    have hK₁_sa := ((samplingDualFeasible_iff ρ K₁ M₁ M₁).mp hd₁).1
    have hρ_sa := (CStarMatrix.isSelfAdjoint_iff_isHermitian _).mpr
      (CStarMatrix.nonneg_iff_posSemidef.mp hρ.isDensityMatrix.nonneg).isHermitian
    exact trace_mul_im_eq_zero_of_isSelfAdjoint hK₁_sa hρ_sa
  have hK2_im : (CStarMatrix.trace (K₂ * σ)).im = 0 := by
    have hK₂_sa := ((samplingDualFeasible_iff σ K₂ M₂ M₂).mp hd₂).1
    have hσ_sa := (CStarMatrix.isSelfAdjoint_iff_isHermitian _).mpr
      (CStarMatrix.nonneg_iff_posSemidef.mp hσ.isDensityMatrix.nonneg).isHermitian
    exact trace_mul_im_eq_zero_of_isSelfAdjoint hK₂_sa hσ_sa
  have hge_exp : expSamplingOverhead ρ * expSamplingOverhead σ ≤
      expSamplingOverhead (tripartiteTensor ρ σ) := by
    have hle := re_trace_le_expSamplingOverhead_of_dualFeasible
      (tripartiteTensor_isVQMC hρ hσ) hd12
    rw [trace_tripartiteTensor_mul, Complex.mul_re, hK1_im, hK2_im, mul_zero, sub_zero,
      hobj₁, hobj₂] at hle
    exact hle
  have heq_exp : expSamplingOverhead (tripartiteTensor ρ σ) =
      expSamplingOverhead ρ * expSamplingOverhead σ :=
    le_antisymm (expSamplingOverhead_tripartiteTensor_le hρ hσ) hge_exp
  have hρ_pos : 0 < expSamplingOverhead ρ :=
    lt_of_lt_of_le one_pos (one_le_expSamplingOverhead hρ)
  have hσ_pos : 0 < expSamplingOverhead σ :=
    lt_of_lt_of_le one_pos (one_le_expSamplingOverhead hσ)
  rw [samplingOverhead_def, samplingOverhead_def, samplingOverhead_def, heq_exp,
    Real.logb_mul hρ_pos.ne' hσ_pos.ne']

private lemma samplingDualContraction_one {A B C : Type*} [Fintype A] [Fintype C]
    [DecidableEq (A × (B × C))] [DecidableEq (B × C)]
    (σ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    samplingDualContraction σ 1 =
      CStarMatrix.ofMatrix
        (CStarMatrix.ofMatrix.symm (partialTraceAOfAB A B (partialTraceC A B C σ)).transpose ⊗ₖ
          (1 : Matrix (B × C) (B × C) ℂ)) := by
  ext ⟨b, bc⟩ ⟨b', bc'⟩
  simp only [samplingDualContraction_apply, CStarMatrix.one_apply,
    CStarMatrix.ofMatrix_apply, Matrix.kronecker_apply, CStarMatrix.ofMatrix_symm_apply,
    CStarMatrix.transpose_apply, partialTraceAOfAB_apply, Matrix.one_apply]
  by_cases hbc : bc = bc'
  · subst hbc
    simp only [↓reduceIte, mul_one]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ ha'
      have hne : (a, bc) ≠ (a', bc) := fun h ↦ ha' (congrArg Prod.fst h).symm
      simp [hne]
    · intro h; exact (h (Finset.mem_univ a)).elim
  · simp only [hbc, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun a' _ ↦ ?_
    have hne : (a, bc) ≠ (a', bc') := fun h ↦ hbc (congrArg Prod.snd h)
    simp [hne]

private lemma partialTraceB_transpose_props {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    {σ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hσ : CStarMatrix.IsDensityMatrix σ) :
    0 ≤ (partialTraceAOfAB A B (partialTraceC A B C σ)).transpose ∧
      IsSelfAdjoint (partialTraceAOfAB A B (partialTraceC A B C σ)).transpose ∧
      CStarMatrix.trace (partialTraceAOfAB A B (partialTraceC A B C σ)).transpose = 1 := by
  have hAB := partialTraceC_isDensityMatrix hσ
  have hσB_nn : 0 ≤ partialTraceAOfAB A B (partialTraceC A B C σ) := by
    rw [CStarMatrix.nonneg_iff_posSemidef, partialTraceAOfAB_def]
    exact (CStarMatrix.nonneg_iff_posSemidef.mp hAB.nonneg).partialTraceLeft
  have hσB_tr : CStarMatrix.trace (partialTraceAOfAB A B (partialTraceC A B C σ)) = 1 := by
    rw [partialTraceAOfAB_def, ← CStarMatrix.toLinearMap_partialTraceLeftCP A B]
    exact (CStarMatrix.trace_partialTraceLeftCP A B (partialTraceC A B C σ)).trans hAB.trace_eq_one
  have hnn : 0 ≤ (partialTraceAOfAB A B (partialTraceC A B C σ)).transpose :=
    (CStarMatrix.transpose_nonneg_iff _).mpr hσB_nn
  have hsa : IsSelfAdjoint (partialTraceAOfAB A B (partialTraceC A B C σ)).transpose :=
    (CStarMatrix.isSelfAdjoint_iff_isHermitian _).mpr
      (CStarMatrix.nonneg_iff_posSemidef.mp hnn).isHermitian
  have htr : CStarMatrix.trace (partialTraceAOfAB A B (partialTraceC A B C σ)).transpose = 1 := by
    rw [← hσB_tr, CStarMatrix.trace_def, CStarMatrix.trace_def]
    simp only [Matrix.trace, Matrix.diag_apply, CStarMatrix.ofMatrix_symm_apply,
      CStarMatrix.transpose_apply]
  exact ⟨hnn, hsa, htr⟩

private lemma tensorChoi_kronecker_slack_right {B₁ C₁ B₂ C₂ : Type*}
    [DecidableEq (B₁ × C₁)] [DecidableEq (B₂ × C₂)] [DecidableEq ((B₁ × B₂) × (C₁ × C₂))]
    (M₁ : CStarMatrix B₁ B₁ ℂ) (σBt : CStarMatrix B₂ B₂ ℂ)
    (dc₁ : CStarMatrix (B₁ × (B₁ × C₁)) (B₁ × (B₁ × C₁)) ℂ) (s : ℝ) :
    CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm
        (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm M₁ ⊗ₖ CStarMatrix.ofMatrix.symm σBt)) ⊗ₖ
        (1 : Matrix ((B₁ × B₂) × (C₁ × C₂)) ((B₁ × B₂) × (C₁ × C₂)) ℂ)) +
      (s : ℂ) • tensorChoi dc₁ (CStarMatrix.ofMatrix
        (CStarMatrix.ofMatrix.symm σBt ⊗ₖ (1 : Matrix (B₂ × C₂) (B₂ × C₂) ℂ))) =
      tensorChoi
        (CStarMatrix.ofMatrix
          (CStarMatrix.ofMatrix.symm M₁ ⊗ₖ (1 : Matrix (B₁ × C₁) (B₁ × C₁) ℂ)) +
          (s : ℂ) • dc₁)
        (CStarMatrix.ofMatrix
          (CStarMatrix.ofMatrix.symm σBt ⊗ₖ (1 : Matrix (B₂ × C₂) (B₂ × C₂) ℂ))) := by
  ext ⟨⟨b₁, b₂⟩, ⟨⟨b₁'', b₂''⟩, ⟨c₁'', c₂''⟩⟩⟩
    ⟨⟨b₁', b₂'⟩, ⟨⟨b₁''', b₂'''⟩, ⟨c₁''', c₂'''⟩⟩⟩
  simp only [CStarMatrix.add_apply, CStarMatrix.smul_apply, smul_eq_mul, tensorChoi_apply,
    CStarMatrix.ofMatrix_apply, Matrix.kronecker_apply, CStarMatrix.ofMatrix_symm_apply,
    Matrix.one_apply]
  rw [ite_prod_swap_eq_mul]
  ring

private lemma tensorChoi_kronecker_slack_left {B₁ C₁ B₂ C₂ : Type*}
    [DecidableEq (B₁ × C₁)] [DecidableEq (B₂ × C₂)] [DecidableEq ((B₁ × B₂) × (C₁ × C₂))]
    (ρBt : CStarMatrix B₁ B₁ ℂ) (M₂ : CStarMatrix B₂ B₂ ℂ)
    (dc₂ : CStarMatrix (B₂ × (B₂ × C₂)) (B₂ × (B₂ × C₂)) ℂ) (s : ℝ) :
    CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm
        (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm ρBt ⊗ₖ CStarMatrix.ofMatrix.symm M₂)) ⊗ₖ
        (1 : Matrix ((B₁ × B₂) × (C₁ × C₂)) ((B₁ × B₂) × (C₁ × C₂)) ℂ)) +
      (s : ℂ) • tensorChoi
        (CStarMatrix.ofMatrix
          (CStarMatrix.ofMatrix.symm ρBt ⊗ₖ (1 : Matrix (B₁ × C₁) (B₁ × C₁) ℂ))) dc₂ =
      tensorChoi
        (CStarMatrix.ofMatrix
          (CStarMatrix.ofMatrix.symm ρBt ⊗ₖ (1 : Matrix (B₁ × C₁) (B₁ × C₁) ℂ)))
        (CStarMatrix.ofMatrix
          (CStarMatrix.ofMatrix.symm M₂ ⊗ₖ (1 : Matrix (B₂ × C₂) (B₂ × C₂) ℂ)) +
          (s : ℂ) • dc₂) := by
  ext ⟨⟨b₁, b₂⟩, ⟨⟨b₁'', b₂''⟩, ⟨c₁'', c₂''⟩⟩⟩
    ⟨⟨b₁', b₂'⟩, ⟨⟨b₁''', b₂'''⟩, ⟨c₁''', c₂'''⟩⟩⟩
  simp only [CStarMatrix.add_apply, CStarMatrix.smul_apply, smul_eq_mul, tensorChoi_apply,
    CStarMatrix.ofMatrix_apply, Matrix.kronecker_apply, CStarMatrix.ofMatrix_symm_apply,
    Matrix.one_apply]
  rw [ite_prod_swap_eq_mul]
  ring

private lemma expSamplingOverhead_left_le_tripartiteTensor {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    [Fintype A₁] [Fintype B₁] [Fintype C₁] [Fintype A₂] [Fintype B₂] [Fintype C₂]
    {ρ : CStarMatrix (A₁ × (B₁ × C₁)) (A₁ × (B₁ × C₁)) ℂ}
    {σ : CStarMatrix (A₂ × (B₂ × C₂)) (A₂ × (B₂ × C₂)) ℂ}
    (hρ : IsVQMC ρ) (hσ : IsVQMC σ) :
    expSamplingOverhead ρ ≤ expSamplingOverhead (tripartiteTensor ρ σ) := by
  classical
  have ⟨hdual_opt, _⟩ := samplingDualOpt_eq_expSamplingOverhead_and_exists_optimal hρ
  rw [← hdual_opt, samplingDualOpt_def]
  refine csSup_le ⟨0, (mem_samplingDualObjectiveSet_iff ρ 0).mpr ?_⟩ ?_
  · have hzk : CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm (0 : CStarMatrix B₁ B₁ ℂ) ⊗ₖ
        (1 : Matrix (B₁ × C₁) (B₁ × C₁) ℂ)) = 0 := by ext ⟨_, _⟩ ⟨_, _⟩; simp
    exact ⟨0, 0, 0, (samplingDualFeasible_iff ρ 0 0 0).mpr
      ⟨IsSelfAdjoint.zero _, IsSelfAdjoint.zero _, IsSelfAdjoint.zero _, by simp, by simp,
        by simp [samplingDualContraction_zero, hzk], by simp [samplingDualContraction_zero, hzk]⟩,
      by simp⟩
  · intro v hv
    rw [mem_samplingDualObjectiveSet_iff] at hv
    rcases hv with ⟨K₁, M₁, N₁, hd₁, rfl⟩
    obtain ⟨hK₁, hM₁, hN₁, htrM₁, htrN₁, hposM₁, hposN₁⟩ :=
      (samplingDualFeasible_iff ρ K₁ M₁ N₁).mp hd₁
    let σBt := (partialTraceAOfAB A₂ B₂ (partialTraceC A₂ B₂ C₂ σ)).transpose
    obtain ⟨hσBt_nn, hσBt_sa, hσBt_tr⟩ := partialTraceB_transpose_props hσ.isDensityMatrix
    let M := CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm M₁ ⊗ₖ CStarMatrix.ofMatrix.symm σBt)
    let N := CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm N₁ ⊗ₖ CStarMatrix.ofMatrix.symm σBt)
    let rhs₂ := CStarMatrix.ofMatrix
      (CStarMatrix.ofMatrix.symm σBt ⊗ₖ (1 : Matrix (B₂ × C₂) (B₂ × C₂) ℂ))
    have hrhs₂_nn : 0 ≤ rhs₂ := by
      rw [CStarMatrix.nonneg_iff_posSemidef, Equiv.symm_apply_apply]
      exact (CStarMatrix.nonneg_iff_posSemidef.mp hσBt_nn).kronecker Matrix.PosSemidef.one
    have htr1 : (CStarMatrix.ofMatrix.symm σBt).trace = 1 := by
      rw [← CStarMatrix.trace_def]; exact hσBt_tr
    have htrM : (CStarMatrix.trace M).re ≤ 1 := by
      rw [CStarMatrix.trace_def, Equiv.symm_apply_apply, Matrix.trace_kronecker, htr1, mul_one,
        ← CStarMatrix.trace_def]
      exact htrM₁
    have htrN : (CStarMatrix.trace N).re ≤ 1 := by
      rw [CStarMatrix.trace_def, Equiv.symm_apply_apply, Matrix.trace_kronecker, htr1, mul_one,
        ← CStarMatrix.trace_def]
      exact htrN₁
    have hd12 : SamplingDualFeasible (tripartiteTensor ρ σ) (tripartiteTensor K₁ 1) M N := by
      rw [samplingDualFeasible_iff]
      refine ⟨isSelfAdjoint_tripartiteTensor hK₁ (IsSelfAdjoint.one _),
        isSelfAdjoint_kronecker_cstar hM₁ hσBt_sa, isSelfAdjoint_kronecker_cstar hN₁ hσBt_sa,
        htrM, htrN, ?_, ?_⟩
      · rw [samplingDualContraction_tripartiteTensor, samplingDualContraction_one σ]
        have hsub : CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm M ⊗ₖ
              (1 : Matrix ((B₁ × B₂) × (C₁ × C₂)) ((B₁ × B₂) × (C₁ × C₂)) ℂ)) -
            tensorChoi (samplingDualContraction ρ K₁) rhs₂ =
            tensorChoi
              (CStarMatrix.ofMatrix
                (CStarMatrix.ofMatrix.symm M₁ ⊗ₖ (1 : Matrix (B₁ × C₁) (B₁ × C₁) ℂ)) -
                samplingDualContraction ρ K₁) rhs₂ := by
          have hs := tensorChoi_kronecker_slack_right (C₂ := C₂)
            M₁ σBt (samplingDualContraction ρ K₁) (-1)
          simpa [M, rhs₂, sub_eq_add_neg, neg_smul] using hs
        rw [hsub]
        exact tensorChoi_nonneg hposM₁ hrhs₂_nn
      · rw [samplingDualContraction_tripartiteTensor, samplingDualContraction_one σ]
        have hadd : CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm N ⊗ₖ
              (1 : Matrix ((B₁ × B₂) × (C₁ × C₂)) ((B₁ × B₂) × (C₁ × C₂)) ℂ)) +
            tensorChoi (samplingDualContraction ρ K₁) rhs₂ =
            tensorChoi
              (CStarMatrix.ofMatrix
                (CStarMatrix.ofMatrix.symm N₁ ⊗ₖ (1 : Matrix (B₁ × C₁) (B₁ × C₁) ℂ)) +
                samplingDualContraction ρ K₁) rhs₂ := by
          have hs := tensorChoi_kronecker_slack_right (C₂ := C₂)
            N₁ σBt (samplingDualContraction ρ K₁) 1
          simpa [N, rhs₂] using hs
        rw [hadd]
        exact tensorChoi_nonneg hposN₁ hrhs₂_nn
    have hle := re_trace_le_expSamplingOverhead_of_dualFeasible
      (tripartiteTensor_isVQMC hρ hσ) hd12
    rw [trace_tripartiteTensor_mul, one_mul, hσ.isDensityMatrix.trace_eq_one, mul_one] at hle
    exact hle

private lemma expSamplingOverhead_right_le_tripartiteTensor {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    [Fintype A₁] [Fintype B₁] [Fintype C₁] [Fintype A₂] [Fintype B₂] [Fintype C₂]
    {ρ : CStarMatrix (A₁ × (B₁ × C₁)) (A₁ × (B₁ × C₁)) ℂ}
    {σ : CStarMatrix (A₂ × (B₂ × C₂)) (A₂ × (B₂ × C₂)) ℂ}
    (hρ : IsVQMC ρ) (hσ : IsVQMC σ) :
    expSamplingOverhead σ ≤ expSamplingOverhead (tripartiteTensor ρ σ) := by
  classical
  have ⟨hdual_opt, _⟩ := samplingDualOpt_eq_expSamplingOverhead_and_exists_optimal hσ
  rw [← hdual_opt, samplingDualOpt_def]
  refine csSup_le ⟨0, (mem_samplingDualObjectiveSet_iff σ 0).mpr ?_⟩ ?_
  · have hzk : CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm (0 : CStarMatrix B₂ B₂ ℂ) ⊗ₖ
        (1 : Matrix (B₂ × C₂) (B₂ × C₂) ℂ)) = 0 := by ext ⟨_, _⟩ ⟨_, _⟩; simp
    exact ⟨0, 0, 0, (samplingDualFeasible_iff σ 0 0 0).mpr
      ⟨IsSelfAdjoint.zero _, IsSelfAdjoint.zero _, IsSelfAdjoint.zero _, by simp, by simp,
        by simp [samplingDualContraction_zero, hzk], by simp [samplingDualContraction_zero, hzk]⟩,
      by simp⟩
  · intro v hv
    rw [mem_samplingDualObjectiveSet_iff] at hv
    rcases hv with ⟨K₂, M₂, N₂, hd₂, rfl⟩
    obtain ⟨hK₂, hM₂, hN₂, htrM₂, htrN₂, hposM₂, hposN₂⟩ :=
      (samplingDualFeasible_iff σ K₂ M₂ N₂).mp hd₂
    let ρBt := (partialTraceAOfAB A₁ B₁ (partialTraceC A₁ B₁ C₁ ρ)).transpose
    obtain ⟨hρBt_nn, hρBt_sa, hρBt_tr⟩ := partialTraceB_transpose_props hρ.isDensityMatrix
    let M := CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm ρBt ⊗ₖ CStarMatrix.ofMatrix.symm M₂)
    let N := CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm ρBt ⊗ₖ CStarMatrix.ofMatrix.symm N₂)
    let lhs₁ := CStarMatrix.ofMatrix
      (CStarMatrix.ofMatrix.symm ρBt ⊗ₖ (1 : Matrix (B₁ × C₁) (B₁ × C₁) ℂ))
    have hlhs₁_nn : 0 ≤ lhs₁ := by
      rw [CStarMatrix.nonneg_iff_posSemidef, Equiv.symm_apply_apply]
      exact (CStarMatrix.nonneg_iff_posSemidef.mp hρBt_nn).kronecker Matrix.PosSemidef.one
    have htr1 : (CStarMatrix.ofMatrix.symm ρBt).trace = 1 := by
      rw [← CStarMatrix.trace_def]; exact hρBt_tr
    have htrM : (CStarMatrix.trace M).re ≤ 1 := by
      rw [CStarMatrix.trace_def, Equiv.symm_apply_apply, Matrix.trace_kronecker, htr1, one_mul,
        ← CStarMatrix.trace_def]
      exact htrM₂
    have htrN : (CStarMatrix.trace N).re ≤ 1 := by
      rw [CStarMatrix.trace_def, Equiv.symm_apply_apply, Matrix.trace_kronecker, htr1, one_mul,
        ← CStarMatrix.trace_def]
      exact htrN₂
    have hd12 : SamplingDualFeasible (tripartiteTensor ρ σ) (tripartiteTensor 1 K₂) M N := by
      rw [samplingDualFeasible_iff]
      refine ⟨isSelfAdjoint_tripartiteTensor (IsSelfAdjoint.one _) hK₂,
        isSelfAdjoint_kronecker_cstar hρBt_sa hM₂, isSelfAdjoint_kronecker_cstar hρBt_sa hN₂,
        htrM, htrN, ?_, ?_⟩
      · rw [samplingDualContraction_tripartiteTensor, samplingDualContraction_one ρ]
        have hsub : CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm M ⊗ₖ
              (1 : Matrix ((B₁ × B₂) × (C₁ × C₂)) ((B₁ × B₂) × (C₁ × C₂)) ℂ)) -
            tensorChoi lhs₁ (samplingDualContraction σ K₂) =
            tensorChoi lhs₁
              (CStarMatrix.ofMatrix
                (CStarMatrix.ofMatrix.symm M₂ ⊗ₖ (1 : Matrix (B₂ × C₂) (B₂ × C₂) ℂ)) -
                samplingDualContraction σ K₂) := by
          have hs := tensorChoi_kronecker_slack_left (C₁ := C₁)
            ρBt M₂ (samplingDualContraction σ K₂) (-1)
          simpa [M, lhs₁, sub_eq_add_neg, neg_smul] using hs
        rw [hsub]
        exact tensorChoi_nonneg hlhs₁_nn hposM₂
      · rw [samplingDualContraction_tripartiteTensor, samplingDualContraction_one ρ]
        have hadd : CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm N ⊗ₖ
              (1 : Matrix ((B₁ × B₂) × (C₁ × C₂)) ((B₁ × B₂) × (C₁ × C₂)) ℂ)) +
            tensorChoi lhs₁ (samplingDualContraction σ K₂) =
            tensorChoi lhs₁
              (CStarMatrix.ofMatrix
                (CStarMatrix.ofMatrix.symm N₂ ⊗ₖ (1 : Matrix (B₂ × C₂) (B₂ × C₂) ℂ)) +
                samplingDualContraction σ K₂) := by
          have hs := tensorChoi_kronecker_slack_left (C₁ := C₁)
            ρBt N₂ (samplingDualContraction σ K₂) 1
          simpa [N, lhs₁] using hs
        rw [hadd]
        exact tensorChoi_nonneg hlhs₁_nn hposN₂
    have hle := re_trace_le_expSamplingOverhead_of_dualFeasible
      (tripartiteTensor_isVQMC hρ hσ) hd12
    rw [trace_tripartiteTensor_mul, one_mul, hρ.isDensityMatrix.trace_eq_one, one_mul] at hle
    exact hle

/-- **Sharp Repair 2 of Proposition 4 (right QMC)**: Additivity holds when the right factor
is a QMC. -/
theorem samplingOverhead_tripartiteTensor_eq_of_isQMC_right {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    [Fintype A₁] [Fintype B₁] [Fintype C₁] [Fintype A₂] [Fintype B₂] [Fintype C₂]
    {ρ : CStarMatrix (A₁ × (B₁ × C₁)) (A₁ × (B₁ × C₁)) ℂ}
    {σ : CStarMatrix (A₂ × (B₂ × C₂)) (A₂ × (B₂ × C₂)) ℂ}
    (hρ : IsVQMC ρ) (hσ : IsQMC σ) :
    samplingOverhead (tripartiteTensor ρ σ) = samplingOverhead ρ + samplingOverhead σ := by
  have hσ0 : samplingOverhead σ = 0 := (samplingOverhead_eq_zero_iff_isQMC hσ.isVQMC).mpr hσ
  have hle := samplingOverhead_tripartiteTensor_le hρ hσ.isVQMC
  have hρ_pos : 0 < expSamplingOverhead ρ :=
    lt_of_lt_of_le one_pos (one_le_expSamplingOverhead hρ)
  have hge : samplingOverhead ρ ≤ samplingOverhead (tripartiteTensor ρ σ) := by
    rw [samplingOverhead_def, samplingOverhead_def]
    exact Real.logb_le_logb_of_le (by norm_num) hρ_pos
      (expSamplingOverhead_left_le_tripartiteTensor hρ hσ.isVQMC)
  linarith

/-- **Sharp Repair 2 of Proposition 4 (left QMC)**: Additivity holds when the left factor
is a QMC. -/
theorem samplingOverhead_tripartiteTensor_eq_of_isQMC_left {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    [Fintype A₁] [Fintype B₁] [Fintype C₁] [Fintype A₂] [Fintype B₂] [Fintype C₂]
    {ρ : CStarMatrix (A₁ × (B₁ × C₁)) (A₁ × (B₁ × C₁)) ℂ}
    {σ : CStarMatrix (A₂ × (B₂ × C₂)) (A₂ × (B₂ × C₂)) ℂ}
    (hρ : IsQMC ρ) (hσ : IsVQMC σ) :
    samplingOverhead (tripartiteTensor ρ σ) = samplingOverhead ρ + samplingOverhead σ := by
  have hρ0 : samplingOverhead ρ = 0 := (samplingOverhead_eq_zero_iff_isQMC hρ.isVQMC).mpr hρ
  have hle := samplingOverhead_tripartiteTensor_le hρ.isVQMC hσ
  have hσ_pos : 0 < expSamplingOverhead σ :=
    lt_of_lt_of_le one_pos (one_le_expSamplingOverhead hσ)
  have hge : samplingOverhead σ ≤ samplingOverhead (tripartiteTensor ρ σ) := by
    rw [samplingOverhead_def, samplingOverhead_def]
    exact Real.logb_le_logb_of_le (by norm_num) hσ_pos
      (expSamplingOverhead_right_le_tripartiteTensor hρ.isVQMC hσ)
  linarith

end TensorProduct

/-! ### 2. Exact Rational Disproof and Non-Vacuity of Proposition 4 (`main.tex:560-609`) -/

section Prop4Disproof

private def diagScaled {ι : Type*} [DecidableEq ι] (s : ℝ) (f : ι → ℤ) :
    CStarMatrix ι ι ℂ :=
  CStarMatrix.ofMatrix (Matrix.diagonal fun i ↦ ((s * (f i : ℝ) : ℝ) : ℂ))

private lemma diagScaled_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℝ} {f : ι → ℤ}
    (hs : 0 ≤ s) (hf : ∀ i, 0 ≤ f i) : 0 ≤ diagScaled s f := by
  rw [CStarMatrix.nonneg_iff_posSemidef, diagScaled, Equiv.symm_apply_apply]
  exact Matrix.PosSemidef.diagonal fun i ↦
    Complex.zero_le_real.mpr (mul_nonneg hs (Int.cast_nonneg (hf i)))

private lemma diagScaled_isSelfAdjoint {ι : Type*} [DecidableEq ι] (s : ℝ) (f : ι → ℤ) :
    IsSelfAdjoint (diagScaled s f) := by
  rw [CStarMatrix.isSelfAdjoint_iff_isHermitian, diagScaled, Equiv.symm_apply_apply,
    Matrix.isHermitian_diagonal_iff]
  intro i
  rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]

private lemma diagScaled_isDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℝ} {f : ι → ℤ} {d : ℤ} (hs : 0 ≤ s) (hf : ∀ i, 0 ≤ f i)
    (hsum : ∑ i, f i = d) (hsd : s * (d : ℝ) = 1) :
    CStarMatrix.IsDensityMatrix (diagScaled s f) := by
  refine (CStarMatrix.isDensityMatrix_iff _).mpr ⟨diagScaled_nonneg hs hf, ?_⟩
  change (Matrix.diagonal fun i ↦ ((s * (f i : ℝ) : ℝ) : ℂ)).trace = 1
  rw [Matrix.trace_diagonal]
  simp_rw [← Complex.ofReal_sum, ← Finset.mul_sum, ← Int.cast_sum, hsum]
  rw [hsd, Complex.ofReal_one]

private lemma diagScaled_partialTraceRight {B C : Type*} [Fintype B] [Fintype C]
    [DecidableEq B] [DecidableEq C] (s : ℝ) (j : B × (B × C) → ℤ) (cNum : ℤ)
    (hsum : ∀ b : B, ∑ bc : B × C, j (b, bc) = cNum) :
    CStarMatrix.partialTraceRightLinearMap B (B × C) (diagScaled s j) =
      ((s * (cNum : ℝ) : ℝ) : ℂ) • (1 : CStarMatrix B B ℂ) := by
  ext b b'
  simp only [CStarMatrix.partialTraceRightLinearMap_apply, diagScaled, CStarMatrix.ofMatrix_apply,
    Matrix.diagonal_apply, Prod.mk.injEq, CStarMatrix.smul_apply, CStarMatrix.one_apply,
    smul_eq_mul]
  by_cases hb : b = b'
  · subst hb
    simp only [true_and, ↓reduceIte, mul_one, ← Finset.mul_sum, ← Complex.ofReal_sum]
    congr 2
    exact mod_cast hsum b
  · simp [hb]

private lemma diagScaled_samplingPrimalFeasible {A B C : Type*}
    [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {sp sj : ℝ} (_ : 0 ≤ sp) (hsj : 0 ≤ sj)
    {p : A × (B × C) → ℤ} {j₁ j₂ : B × (B × C) → ℤ} {c₁Num c₂Num den : ℤ}
    (hc₁ : 0 ≤ c₁Num) (hc₂ : 0 ≤ c₂Num)
    (hj₁ : ∀ x, 0 ≤ j₁ x) (hj₂ : ∀ x, 0 ≤ j₂ x)
    (hpt₁ : ∀ b : B, ∑ bc : B × C, j₁ (b, bc) = c₁Num)
    (hpt₂ : ∀ b : B, ∑ bc : B × C, j₂ (b, bc) = c₂Num)
    (hact : ∀ a b' c', ∑ b : B, (∑ c : C, p (a, (b, c))) *
      (j₁ (b, (b', c')) - j₂ (b, (b', c'))) = den * p (a, (b', c')))
    (hsj_den : sj * (den : ℝ) = 1) :
    SamplingPrimalFeasible (diagScaled sp p) (sj * (c₁Num : ℝ)) (sj * (c₂Num : ℝ))
      (diagScaled sj j₁) (diagScaled sj j₂) := by
  rw [samplingPrimalFeasible_iff]
  refine ⟨mul_nonneg hsj (Int.cast_nonneg hc₁), mul_nonneg hsj (Int.cast_nonneg hc₂),
    diagScaled_nonneg hsj hj₁, diagScaled_nonneg hsj hj₂,
    diagScaled_partialTraceRight sj j₁ c₁Num hpt₁,
    diagScaled_partialTraceRight sj j₂ c₂Num hpt₂, ?_⟩
  ext ⟨a, ⟨b', c'⟩⟩ ⟨a', ⟨b'', c''⟩⟩
  rw [samplingChoiAction_apply]
  simp only [CStarMatrix.sub_apply, partialTraceC_apply, diagScaled, CStarMatrix.ofMatrix_apply,
    Matrix.diagonal_apply]
  by_cases heq : (a, (b', c')) = (a', (b'', c''))
  · rcases Prod.ext_iff.mp heq with ⟨rfl, hbc⟩
    rcases Prod.ext_iff.mp hbc with ⟨rfl, rfl⟩
    simp only [↓reduceIte]
    have hsum_b : ∀ b : B, (∑ b₀ : B,
        (∑ c : C, if (a, (b, c)) = (a, (b₀, c)) then
            ((sp * (p (a, (b, c)) : ℝ) : ℝ) : ℂ) else 0) *
          ((if (b, (b', c')) = (b₀, (b', c')) then
              ((sj * (j₁ (b, (b', c')) : ℝ) : ℝ) : ℂ) else 0) -
           (if (b, (b', c')) = (b₀, (b', c')) then
              ((sj * (j₂ (b, (b', c')) : ℝ) : ℝ) : ℂ) else 0))) =
        ((sp * sj : ℝ) : ℂ) * (((∑ c : C, p (a, (b, c))) *
          (j₁ (b, (b', c')) - j₂ (b, (b', c'))) : ℤ) : ℂ) := by
      intro b
      rw [Finset.sum_eq_single b]
      · simp only [↓reduceIte, ← Finset.mul_sum, ← Complex.ofReal_sum, ← Int.cast_sum]
        push_cast; ring
      · intro b₀ _ hb₀
        have h1 : ∀ c : C, (a, (b, c)) ≠ (a, (b₀, c)) := fun c h ↦
          hb₀ (congrArg (Prod.fst ∘ Prod.snd) h).symm
        simp [h1]
      · intro h; exact (h (Finset.mem_univ b)).elim
    simp_rw [hsum_b]
    rw [← Finset.mul_sum, ← Int.cast_sum, hact a b' c']
    push_cast
    calc ((sp : ℂ) * sj) * ((den : ℂ) * (p (a, (b', c')) : ℂ))
        = (sp : ℂ) * ((sj * (den : ℝ) : ℝ) : ℂ) * (p (a, (b', c')) : ℂ) := by
          push_cast; ring
      _ = (sp : ℂ) * (p (a, (b', c')) : ℂ) := by
          rw [hsj_den, Complex.ofReal_one, mul_one]
  · simp only [heq, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun b₀ _ ↦ ?_
    by_cases ha : a = a' ∧ b = b₀
    · rcases ha with ⟨rfl, rfl⟩
      have hbc : (b, (b', c')) ≠ (b, (b'', c'')) := fun h ↦
        heq (Prod.ext rfl (Prod.ext_iff.mp h).2)
      simp [hbc]
    · have hne : ∀ c : C, (a, (b, c)) ≠ (a', (b₀, c)) := fun c h ↦
        ha ⟨congrArg Prod.fst h, congrArg (Prod.fst ∘ Prod.snd) h⟩
      simp [hne]

private lemma diagScaled_samplingDualFeasible {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {sp sk smn : ℝ} (hsmn : 0 ≤ smn) (hprod : sp * sk = smn)
    {p k : A × (B × C) → ℤ} {m n : B → ℤ}
    (hm_tr : smn * ((∑ b : B, m b : ℤ) : ℝ) ≤ 1)
    (hn_tr : smn * ((∑ b : B, n b : ℤ) : ℝ) ≤ 1)
    (hm_pos : ∀ (b : B) (bc : B × C),
      0 ≤ m b - ∑ a : A, (∑ c : C, p (a, (b, c))) * k (a, bc))
    (hn_pos : ∀ (b : B) (bc : B × C),
      0 ≤ n b + ∑ a : A, (∑ c : C, p (a, (b, c))) * k (a, bc)) :
    SamplingDualFeasible (diagScaled sp p) (diagScaled sk k)
      (diagScaled smn m) (diagScaled smn n) := by
  rw [samplingDualFeasible_iff]
  have htr_m : (CStarMatrix.trace (diagScaled smn m)).re ≤ 1 := by
    change ((Matrix.diagonal fun i ↦ ((smn * (m i : ℝ) : ℝ) : ℂ)).trace).re ≤ 1
    rw [Matrix.trace_diagonal, Complex.re_sum]
    simpa [← Finset.mul_sum, ← Int.cast_sum] using hm_tr
  have htr_n : (CStarMatrix.trace (diagScaled smn n)).re ≤ 1 := by
    change ((Matrix.diagonal fun i ↦ ((smn * (n i : ℝ) : ℝ) : ℂ)).trace).re ≤ 1
    rw [Matrix.trace_diagonal, Complex.re_sum]
    simpa [← Finset.mul_sum, ← Int.cast_sum] using hn_tr
  have hdc : samplingDualContraction (diagScaled sp p) (diagScaled sk k) =
      diagScaled smn (fun (b, bc) ↦ ∑ a : A, (∑ c : C, p (a, (b, c))) * k (a, bc)) := by
    ext ⟨b, bc⟩ ⟨b', bc'⟩
    rw [samplingDualContraction_apply]
    simp only [partialTraceC_apply, diagScaled, CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply]
    by_cases heq : (b, bc) = (b', bc')
    · rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
      simp only [↓reduceIte]
      have hsum_a : ∀ a : A, (∑ a' : A,
          (∑ c : C, if (a', (b, c)) = (a, (b, c)) then
            ((sp * (p (a', (b, c)) : ℝ) : ℝ) : ℂ) else 0) *
          (if (a, bc) = (a', bc) then ((sk * (k (a, bc) : ℝ) : ℝ) : ℂ) else 0)) =
          ((smn * (((∑ c : C, p (a, (b, c))) * k (a, bc) : ℤ) : ℝ) : ℝ) : ℂ) := by
        intro a
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte, ← Finset.mul_sum, ← Complex.ofReal_sum, ← Int.cast_sum]
          rw [← hprod]
          push_cast; ring
        · intro a' _ ha'
          have h1 : (a, bc) ≠ (a', bc) := fun h ↦ ha' (congrArg Prod.fst h).symm
          simp [h1]
        · intro h; exact (h (Finset.mem_univ a)).elim
      simp_rw [hsum_a, ← Complex.ofReal_sum, ← Finset.mul_sum, ← Int.cast_sum]
    · simp only [heq, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun a' _ ↦ ?_
      by_cases ha : a' = a ∧ b' = b
      · rcases ha with ⟨rfl, rfl⟩
        have hbc : (a', bc) ≠ (a', bc') := fun h ↦
          heq (Prod.ext rfl (Prod.ext_iff.mp h).2)
        simp [hbc]
      · have hne : ∀ c : C, (a', (b', c)) ≠ (a, (b, c)) := fun c h ↦
          ha ⟨congrArg Prod.fst h, congrArg (Prod.fst ∘ Prod.snd) h⟩
        simp [hne]
  have hk_m : CStarMatrix.ofMatrix
      (CStarMatrix.ofMatrix.symm (diagScaled smn m) ⊗ₖ
        (1 : Matrix (B × C) (B × C) ℂ)) -
      samplingDualContraction (diagScaled sp p) (diagScaled sk k) =
      diagScaled smn (fun (b, bc) ↦ m b - ∑ a : A, (∑ c : C, p (a, (b, c))) * k (a, bc)) := by
    rw [hdc]
    ext ⟨b, bc⟩ ⟨b', bc'⟩
    simp only [CStarMatrix.sub_apply, diagScaled, CStarMatrix.ofMatrix_apply,
      Matrix.kronecker_apply, CStarMatrix.ofMatrix_symm_apply, Matrix.diagonal_apply,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases hb : b = b' <;> by_cases hbc : bc = bc'
    · subst hb; subst hbc; simp; ring
    · simp [hbc]
    · simp [hb]
    · simp [hb]
  have hk_n : CStarMatrix.ofMatrix
      (CStarMatrix.ofMatrix.symm (diagScaled smn n) ⊗ₖ
        (1 : Matrix (B × C) (B × C) ℂ)) +
      samplingDualContraction (diagScaled sp p) (diagScaled sk k) =
      diagScaled smn (fun (b, bc) ↦ n b + ∑ a : A, (∑ c : C, p (a, (b, c))) * k (a, bc)) := by
    rw [hdc]
    ext ⟨b, bc⟩ ⟨b', bc'⟩
    simp only [CStarMatrix.add_apply, diagScaled, CStarMatrix.ofMatrix_apply,
      Matrix.kronecker_apply, CStarMatrix.ofMatrix_symm_apply, Matrix.diagonal_apply,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases hb : b = b' <;> by_cases hbc : bc = bc'
    · subst hb; subst hbc; simp; ring
    · simp [hbc]
    · simp [hb]
    · simp [hb]
  refine ⟨diagScaled_isSelfAdjoint sk k, diagScaled_isSelfAdjoint smn m,
    diagScaled_isSelfAdjoint smn n, htr_m, htr_n, ?_, ?_⟩
  · rw [hk_m]
    exact diagScaled_nonneg hsmn fun x : B × (B × C) ↦ hm_pos x.1 x.2
  · rw [hk_n]
    exact diagScaled_nonneg hsmn fun x : B × (B × C) ↦ hn_pos x.1 x.2

private lemma diagScaled_trace_mul_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s t : ℝ) (f g : ι → ℤ) :
    (CStarMatrix.trace (diagScaled s f * diagScaled t g)).re =
      (s * t) * ((∑ i : ι, f i * g i : ℤ) : ℝ) := by
  change (CStarMatrix.ofMatrix.symm (diagScaled s f * diagScaled t g)).trace.re = _
  simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.mul_apply, Matrix.trace,
    Matrix.diag_apply, diagScaled, CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply]
  have hterm : ∀ i : ι, (∑ k : ι,
      (if i = k then ((s * (f i : ℝ) : ℝ) : ℂ) else 0) *
        (if k = i then ((t * (g k : ℝ) : ℝ) : ℂ) else 0)) =
      (((s * t) * ((f i * g i : ℤ) : ℝ) : ℝ) : ℂ) := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ i)).elim
  simp_rw [hterm, Complex.re_sum, Complex.ofReal_re, ← Finset.mul_sum, ← Int.cast_sum]

private def pNum : Fin 2 × (Fin 3 × Fin 2) → ℤ
  | (0, (0, 0)) => 1
  | (0, (1, 1)) => 1
  | (0, (2, 0)) => 2
  | (1, (0, 0)) => 1
  | (1, (0, 1)) => 1
  | (1, (1, 1)) => 1
  | (1, (2, 1)) => 1
  | _ => 0

private def j1Num : Fin 3 × (Fin 3 × Fin 2) → ℤ
  | (0, (0, 1)) => 16
  | (0, (1, 1)) => 3
  | (0, (2, 1)) => 14
  | (1, (0, 0)) => 21
  | (1, (1, 1)) => 12
  | (2, (1, 1)) => 3
  | (2, (2, 0)) => 30
  | _ => 0

private def j2Num : Fin 3 × (Fin 3 × Fin 2) → ℤ
  | (0, (2, 0)) => 12
  | (1, (0, 1)) => 6
  | (1, (2, 0)) => 6
  | (2, (0, 1)) => 5
  | (2, (2, 1)) => 7
  | _ => 0

private def m2Num : Fin 3 → ℤ
  | 0 => -2
  | 1 => 14
  | 2 => 44

private def n2Num : Fin 3 → ℤ
  | 0 => 50
  | 1 => 2
  | 2 => 4

private def kNum : Fin 2 × (Fin 3 × Fin 2) → ℤ
  | (0, (0, 0)) => 30
  | (0, (0, 1)) => -2
  | (0, (1, 0)) => 30
  | (0, (1, 1)) => 30
  | (0, (2, 0)) => 46
  | (0, (2, 1)) => -2
  | (1, (0, 0)) => -16
  | (1, (1, 0)) => -16
  | (1, (1, 1)) => -16
  | (1, (2, 0)) => -48
  | _ => 0

private def l1Nat (x : (Fin 3 × Fin 3) × ((Fin 3 × Fin 3) × (Fin 2 × Fin 2))) : ℕ :=
  let b := 3 * x.1.1.1 + x.1.2.1
  let b' := 3 * x.2.1.1.1 + x.2.1.2.1
  let c' := 2 * x.2.2.1.1 + x.2.2.2.1
  match b with
  | 0 => match b', c' with
    | 0, 3 => 5 | 2, 3 => 4 | 5, 3 => 3 | 6, 3 => 4 | 8, 0 => 4 | 8, 3 => 4 | _, _ => 0
  | 1 => match b', c' with
    | 0, 2 => 6 | 1, 3 => 6 | 6, 2 => 6 | 7, 3 => 6 | _, _ => 0
  | 2 => match b', c' with
    | 2, 0 => 2 | 2, 2 => 8 | 4, 3 => 1 | 6, 1 => 2 | 8, 1 => 3 | 8, 2 => 8 | _, _ => 0
  | 3 => match b', c' with
    | 0, 0 => 3 | 0, 1 => 6 | 2, 1 => 6 | 3, 3 => 6 | 4, 3 => 3 | _, _ => 0
  | 4 => match b', c' with
    | 1, 1 => 9 | 3, 2 => 9 | 4, 3 => 6 | _, _ => 0
  | 5 => match b', c' with
    | 0, 0 => 3 | 2, 0 => 6 | 5, 2 => 12 | 8, 3 => 3 | _, _ => 0
  | 6 => match b', c' with
    | 2, 2 => 2 | 5, 3 => 3 | 6, 1 => 9 | 8, 1 => 8 | 8, 2 => 2 | _, _ => 0
  | 7 => match b', c' with
    | 6, 0 => 12 | 7, 1 => 12 | _, _ => 0
  | 8 => match b', c' with
    | 0, 3 => 3 | 2, 0 => 2 | 2, 3 => 1 | 4, 3 => 1 | 6, 3 => 1 | 8, 0 => 16 | _, _ => 0
  | _ => 0

private def l2Nat (x : (Fin 3 × Fin 3) × ((Fin 3 × Fin 3) × (Fin 2 × Fin 2))) : ℕ :=
  let b := 3 * x.1.1.1 + x.1.2.1
  let b' := 3 * x.2.1.1.1 + x.2.1.2.1
  let c' := 2 * x.2.2.1.1 + x.2.2.2.1
  match b with
  | 0 => match b', c' with
    | 2, 2 => 4 | 6, 1 => 4 | 8, 1 => 3 | 8, 2 => 4 | _, _ => 0
  | 1 => match b', c' with
    | 6, 0 => 6 | 7, 1 => 6 | 8, 1 => 3 | _, _ => 0
  | 2 => match b', c' with
    | 2, 3 => 2 | 6, 3 => 2 | 8, 0 => 8 | 8, 3 => 3 | _, _ => 0
  | 3 => match b', c' with
    | 0, 3 => 3 | 2, 0 => 6 | 5, 2 => 6 | _, _ => 0
  | 4 => match b', c' with
    | 4, 3 => 6 | 5, 3 => 9 | _, _ => 0
  | 5 => match b', c' with
    | 0, 1 => 3 | 0, 3 => 6 | 2, 1 => 3 | 3, 3 => 3 | _, _ => 0
  | 6 => match b', c' with
    | 0, 3 => 1 | 2, 3 => 2 | 6, 3 => 2 | 8, 0 => 8 | 8, 3 => 2 | _, _ => 0
  | 7 => match b', c' with
    | 0, 2 => 3 | 1, 3 => 3 | 6, 1 => 3 | 6, 2 => 3 | 7, 3 => 3 | _, _ => 0
  | 8 => match b', c' with
    | 2, 2 => 4 | 6, 1 => 3 | 8, 1 => 4 | 8, 2 => 4 | _, _ => 0
  | _ => 0

private def l1Num (x : (Fin 3 × Fin 3) × ((Fin 3 × Fin 3) × (Fin 2 × Fin 2))) : ℤ :=
  (l1Nat x : ℤ)

private def l2Num (x : (Fin 3 × Fin 3) × ((Fin 3 × Fin 3) × (Fin 2 × Fin 2))) : ℤ :=
  (l2Nat x : ℤ)

private def pTensorNum :
    (Fin 2 × Fin 2) × ((Fin 3 × Fin 3) × (Fin 2 × Fin 2)) → ℤ := fun x ↦
  pNum (x.1.1, (x.2.1.1, x.2.2.1)) * pNum (x.1.2, (x.2.1.2, x.2.2.2))

private lemma pNum_nonneg : ∀ x, 0 ≤ pNum x := by decide
private lemma pNum_sum : ∑ x, pNum x = 8 := by decide
private lemma j1Num_nonneg : ∀ x, 0 ≤ j1Num x := by decide
private lemma j2Num_nonneg : ∀ x, 0 ≤ j2Num x := by decide
private lemma j1Num_pt : ∀ b : Fin 3, ∑ bc : Fin 3 × Fin 2, j1Num (b, bc) = 33 := by decide
private lemma j2Num_pt : ∀ b : Fin 3, ∑ bc : Fin 3 × Fin 2, j2Num (b, bc) = 12 := by decide
private lemma j_act : ∀ a b' c',
    ∑ b : Fin 3, (∑ c : Fin 2, pNum (a, (b, c))) *
      (j1Num (b, (b', c')) - j2Num (b, (b', c'))) = 21 * pNum (a, (b', c')) := by decide

private lemma m2Num_sum : ∑ b : Fin 3, m2Num b = 56 := by decide
private lemma n2Num_sum : ∑ b : Fin 3, n2Num b = 56 := by decide
private lemma m2Num_slack : ∀ (b : Fin 3) (bc : Fin 3 × Fin 2),
    0 ≤ m2Num b - ∑ a : Fin 2, (∑ c : Fin 2, pNum (a, (b, c))) * kNum (a, bc) := by decide
private lemma n2Num_slack : ∀ (b : Fin 3) (bc : Fin 3 × Fin 2),
    0 ≤ n2Num b + ∑ a : Fin 2, (∑ c : Fin 2, pNum (a, (b, c))) * kNum (a, bc) := by decide
private lemma kNum_pNum_dot : ∑ x, kNum x * pNum x = 120 := by decide

private lemma l1Num_nonneg : ∀ x, 0 ≤ l1Num x := fun _ ↦ Int.natCast_nonneg _
private lemma l2Num_nonneg : ∀ x, 0 ≤ l2Num x := fun _ ↦ Int.natCast_nonneg _
private lemma l1Num_pt : ∀ b : Fin 3 × Fin 3,
    ∑ bc : (Fin 3 × Fin 3) × (Fin 2 × Fin 2), l1Num (b, bc) = 24 := by decide
private lemma l2Num_pt : ∀ b : Fin 3 × Fin 3,
    ∑ bc : (Fin 3 × Fin 3) × (Fin 2 × Fin 2), l2Num (b, bc) = 15 := by decide
private lemma l_act : ∀ a b' c',
    ∑ b : Fin 3 × Fin 3, (∑ c : Fin 2 × Fin 2, pTensorNum (a, (b, c))) *
      (l1Num (b, (b', c')) - l2Num (b, (b', c'))) = 9 * pTensorNum (a, (b', c')) := by decide

/-- **Proposition 4 Counterexample (strict subadditivity)**: there exists a diagonal VQMC state
`ρ` on `Fin 2 × (Fin 3 × Fin 2)` with `ν(ρ ⊗ ρ) < 2 ν(ρ)`. -/
theorem prop4_strict_subadditivity_exists :
    ∃ (ρ σ : CStarMatrix (Fin 2 × (Fin 3 × Fin 2)) (Fin 2 × (Fin 3 × Fin 2)) ℂ),
      IsVQMC ρ ∧ IsVQMC σ ∧
      samplingOverhead (tripartiteTensor ρ σ) < samplingOverhead ρ + samplingOverhead σ := by
  let ρ : CStarMatrix (Fin 2 × (Fin 3 × Fin 2)) (Fin 2 × (Fin 3 × Fin 2)) ℂ :=
    diagScaled (8⁻¹ : ℝ) pNum
  have hρ_den : CStarMatrix.IsDensityMatrix ρ :=
    diagScaled_isDensityMatrix (by norm_num) pNum_nonneg pNum_sum (by norm_num)
  have hp_ρ : SamplingPrimalFeasible ρ ((21⁻¹ : ℝ) * 33) ((21⁻¹ : ℝ) * 12)
      (diagScaled (21⁻¹ : ℝ) j1Num) (diagScaled (21⁻¹ : ℝ) j2Num) :=
    diagScaled_samplingPrimalFeasible (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      j1Num_nonneg j2Num_nonneg j1Num_pt j2Num_pt j_act (by norm_num)
  have hρ_vqmc : IsVQMC ρ := isVQMC_of_samplingPrimalFeasible hρ_den hp_ρ
  have hd_ρ : SamplingDualFeasible ρ (diagScaled (7⁻¹ : ℝ) kNum)
      (diagScaled (56⁻¹ : ℝ) m2Num) (diagScaled (56⁻¹ : ℝ) n2Num) :=
    diagScaled_samplingDualFeasible (by norm_num) (by norm_num)
      (by rw [m2Num_sum]; norm_num) (by rw [n2Num_sum]; norm_num) m2Num_slack n2Num_slack
  have hexp_ρ_ge : (15 / 7 : ℝ) ≤ expSamplingOverhead ρ := by
    have hle := re_trace_le_expSamplingOverhead_of_dualFeasible hρ_vqmc hd_ρ
    rw [diagScaled_trace_mul_re, kNum_pNum_dot] at hle
    linarith
  have ht_eq : tripartiteTensor ρ ρ = diagScaled ((8⁻¹ : ℝ) * (8⁻¹ : ℝ)) pTensorNum := by
    ext ⟨⟨a₁, a₂⟩, ⟨⟨b₁, b₂⟩, ⟨c₁, c₂⟩⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨⟨b₁', b₂'⟩, ⟨c₁', c₂'⟩⟩⟩
    simp only [tripartiteTensor_apply, ρ, diagScaled, CStarMatrix.ofMatrix_apply,
      Matrix.diagonal_apply, pTensorNum]
    split_ifs with h1 h2 h3 <;> simp_all [Prod.ext_iff]; ring
  have hp_tensor : SamplingPrimalFeasible (tripartiteTensor ρ ρ) ((9⁻¹ : ℝ) * 24) ((9⁻¹ : ℝ) * 15)
      (diagScaled (9⁻¹ : ℝ) l1Num) (diagScaled (9⁻¹ : ℝ) l2Num) := by
    rw [ht_eq]
    exact diagScaled_samplingPrimalFeasible (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      l1Num_nonneg l2Num_nonneg l1Num_pt l2Num_pt l_act (by norm_num)
  have hρρ_den := tripartiteTensor_isDensityMatrix hρ_den hρ_den
  have hexp_ρρ_le : expSamplingOverhead (tripartiteTensor ρ ρ) ≤ 13 / 3 := by
    have hle := expSamplingOverhead_le_of_primalFeasible hρρ_den hp_tensor
    linarith
  have hexp_lt : expSamplingOverhead (tripartiteTensor ρ ρ) <
      expSamplingOverhead ρ * expSamplingOverhead ρ := by
    have hsq : (13 / 3 : ℝ) < (15 / 7) * (15 / 7) := by norm_num
    have hmul : (15 / 7 : ℝ) * (15 / 7) ≤ expSamplingOverhead ρ * expSamplingOverhead ρ :=
      mul_le_mul hexp_ρ_ge hexp_ρ_ge (by norm_num) (by linarith)
    linarith
  have hρ_pos : 0 < expSamplingOverhead ρ :=
    lt_of_lt_of_le one_pos (one_le_expSamplingOverhead hρ_vqmc)
  have hρρ_pos : 0 < expSamplingOverhead (tripartiteTensor ρ ρ) :=
    lt_of_lt_of_le one_pos (one_le_expSamplingOverhead (tripartiteTensor_isVQMC hρ_vqmc hρ_vqmc))
  refine ⟨ρ, ρ, hρ_vqmc, hρ_vqmc, ?_⟩
  rw [samplingOverhead_def, samplingOverhead_def, ← Real.logb_mul hρ_pos.ne' hρ_pos.ne']
  exact Real.logb_lt_logb (by norm_num) hρρ_pos hexp_lt

/-- **Disproof of Proposition 4 (`main.tex:560-609`)**: `ν(ρ ⊗ σ) = ν(ρ) + ν(σ)` does NOT hold
for all VQMCs `ρ, σ`, even on `Fin 2 × (Fin 3 × Fin 2)`. -/
theorem prop4_disproof_samplingOverhead_not_additive :
    ¬ ∀ (ρ σ : CStarMatrix (Fin 2 × (Fin 3 × Fin 2)) (Fin 2 × (Fin 3 × Fin 2)) ℂ),
      IsVQMC ρ → IsVQMC σ →
      samplingOverhead (tripartiteTensor ρ σ) = samplingOverhead ρ + samplingOverhead σ := by
  intro hall
  obtain ⟨ρ, σ, hρ, hσ, hlt⟩ := prop4_strict_subadditivity_exists
  exact hlt.ne (hall ρ σ hρ hσ)

/-- **Non-vacuity of Proposition 4 hypotheses**: there exist genuine VQMCs on
`Fin 2 × (Fin 3 × Fin 2)` (e.g., the product pure state `|000⟩⟨000|`) satisfying additivity. -/
theorem prop4_nonvacuous_samplingOverhead :
    ∃ (ρ σ : CStarMatrix (Fin 2 × (Fin 3 × Fin 2)) (Fin 2 × (Fin 3 × Fin 2)) ℂ),
      IsVQMC ρ ∧ IsVQMC σ ∧
      samplingOverhead (tripartiteTensor ρ σ) = samplingOverhead ρ + samplingOverhead σ := by
  let ρ₀ : CStarMatrix (Fin 2 × (Fin 3 × Fin 2)) (Fin 2 × (Fin 3 × Fin 2)) ℂ :=
    CStarMatrix.stdBasis ((0 : Fin 2), ((0 : Fin 3), (0 : Fin 2)))
      ((0 : Fin 2), ((0 : Fin 3), (0 : Fin 2)))
  have hden : CStarMatrix.IsDensityMatrix ρ₀ :=
    CStarMatrix.isDensityMatrix_pure_stdBasis ((0 : Fin 2), ((0 : Fin 3), (0 : Fin 2)))
  let R := QuantumInformation.QuantumChannel.replace (n := Fin 3) (k := Fin 3 × Fin 2)
    (CStarMatrix.stdBasis ((0 : Fin 3), (0 : Fin 2)) ((0 : Fin 3), (0 : Fin 2)))
    (CStarMatrix.isDensityMatrix_pure_stdBasis ((0 : Fin 3), (0 : Fin 2)))
  have hqmc : IsQMC ρ₀ := by
    rw [isQMC_iff]
    refine ⟨⟨hden.nonneg, hden.trace_eq_one⟩, R, ?_⟩
    change ((QuantumInformation.QuantumChannel.id (Fin 2)).kronecker R).toCP.toLinearMap
        (partialTraceC (Fin 2) (Fin 3) (Fin 2) ρ₀) = ρ₀
    rw [← idTensorLinearMap_kronecker_channel]
    ext ⟨a, bc⟩ ⟨a', bc'⟩
    rw [idTensorLinearMap_apply]
    let B₀ : CStarMatrix (Fin 3) (Fin 3) ℂ :=
      CStarMatrix.ofMatrix
        ((CStarMatrix.ofMatrix.symm (partialTraceC (Fin 2) (Fin 3) (Fin 2) ρ₀)).submatrix
          (a, ·) (a', ·))
    have htr : CStarMatrix.trace B₀ = if 0 = a ∧ 0 = a' then 1 else 0 := by
      simp only [B₀, CStarMatrix.trace_def, Matrix.trace, Matrix.diag_apply,
        CStarMatrix.ofMatrix_symm_apply, Matrix.submatrix_apply, CStarMatrix.ofMatrix_apply,
        partialTraceC_apply, ρ₀, CStarMatrix.stdBasis_apply, Prod.mk.injEq]
      rw [Finset.sum_eq_single (0 : Fin 3)]
      · rw [Finset.sum_eq_single (0 : Fin 2)]
        · by_cases ha : 0 = a <;> by_cases ha' : 0 = a' <;> simp [ha, ha']
        · intro c _ hc; simp [Ne.symm hc]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro b _ hb
        exact Finset.sum_eq_zero fun c _ ↦ by simp [Ne.symm hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    change R B₀ bc bc' = ρ₀ (a, bc) (a', bc')
    rw [QuantumInformation.QuantumChannel.replace_apply, htr]
    simp only [CStarMatrix.smul_apply, smul_eq_mul, ρ₀, CStarMatrix.stdBasis_apply, Prod.mk.injEq]
    by_cases ha : a = 0 <;> by_cases ha' : a' = 0
    · subst ha; subst ha'; simp [Prod.ext_iff, and_assoc]
    · simp [Ne.symm ha']
    · simp [Ne.symm ha]
    · simp [Ne.symm ha]
  exact ⟨ρ₀, ρ₀, hqmc.isVQMC, hqmc.isVQMC,
    samplingOverhead_tripartiteTensor_eq_of_isQMC_right hqmc.isVQMC hqmc⟩

end Prop4Disproof

end Papers.arxiv_2312_02031
