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

public import Papers.arxiv_2312_02031.Defs
public import PaperLib.Optimization.Conic.HermitianSemidefinite

import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Optimal Sampling Overhead SDP and Weak Duality

Primal and dual semidefinite programs (Eq. (53) and Appendix B) for the optimal sampling overhead
`ν(ρ_{ABC})` of virtual recovery: Choi recovery operator, dual contraction, primal/dual
feasibility predicates, exact equivalence between QPD sampling overhead costs and primal SDP values,
and weak duality.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2312_02031

/-! ### 1. Choi Recovery Operator, Dual Contraction, and Primal/Dual SDPs -/

section PrimalDualSDP

/-- Choi-state recovery operator
`Tr_B[(ρ_{AB}^{T_B} ⊗ I_{B'C})(I_A ⊗ J_{BB'C})]` sending `J ∈ M_{B × (B × C)}(ℂ)` to
`M_{A × (B × C)}(ℂ)`. -/
def samplingChoiAction {A B C : Type*} [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ)
    (J : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ) :
    CStarMatrix (A × (B × C)) (A × (B × C)) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun (a, bc) (a', bc') ↦
    ∑ b : B, ∑ b' : B, partialTraceC A B C ρ (a, b) (a', b') * J (b, bc) (b', bc'))

theorem samplingChoiAction_def {A B C : Type*} [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ)
    (J : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ) :
    samplingChoiAction ρ J = CStarMatrix.ofMatrix (Matrix.of fun (a, bc) (a', bc') ↦
      ∑ b : B, ∑ b' : B, partialTraceC A B C ρ (a, b) (a', b') * J (b, bc) (b', bc')) := by rfl

@[simp] theorem samplingChoiAction_apply {A B C : Type*} [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ)
    (J : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ) (a a' : A) (bc bc' : B × C) :
    samplingChoiAction ρ J (a, bc) (a', bc') =
      ∑ b : B, ∑ b' : B, partialTraceC A B C ρ (a, b) (a', b') * J (b, bc) (b', bc') := by rfl

@[simp] theorem samplingChoiAction_zero {A B C : Type*} [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    samplingChoiAction ρ 0 = 0 := by ext ⟨a, bc⟩ ⟨a', bc'⟩; simp

@[simp] theorem samplingChoiAction_add {A B C : Type*} [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ)
    (J₁ J₂ : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ) :
    samplingChoiAction ρ (J₁ + J₂) = samplingChoiAction ρ J₁ + samplingChoiAction ρ J₂ := by
  ext ⟨a, bc⟩ ⟨a', bc'⟩
  simp [mul_add, Finset.sum_add_distrib]

@[simp] theorem samplingChoiAction_sub {A B C : Type*} [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ)
    (J₁ J₂ : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ) :
    samplingChoiAction ρ (J₁ - J₂) = samplingChoiAction ρ J₁ - samplingChoiAction ρ J₂ := by
  ext ⟨a, bc⟩ ⟨a', bc'⟩
  simp [mul_sub, Finset.sum_sub_distrib]

@[simp] theorem samplingChoiAction_smul {A B C : Type*} [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (c : ℂ)
    (J : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ) :
    samplingChoiAction ρ (c • J) = c • samplingChoiAction ρ J := by
  ext ⟨a, bc⟩ ⟨a', bc'⟩
  simp only [samplingChoiAction_apply, CStarMatrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun b' _ ↦ by ring

/-- Dual contraction `Tr_A[(K_{AB'C} ⊗ I_B)(ρ_{AB}^{T_B} ⊗ I_{B'C})]` sending
`K ∈ M_{A × (B × C)}(ℂ)` to `M_{B × (B × C)}(ℂ)`. -/
def samplingDualContraction {A B C : Type*} [Fintype A] [Fintype C]
    (ρ K : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    CStarMatrix (B × (B × C)) (B × (B × C)) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun (b, bc) (b', bc') ↦
    ∑ a : A, ∑ a' : A, partialTraceC A B C ρ (a', b') (a, b) * K (a, bc) (a', bc'))

theorem samplingDualContraction_def {A B C : Type*} [Fintype A] [Fintype C]
    (ρ K : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    samplingDualContraction ρ K = CStarMatrix.ofMatrix (Matrix.of fun (b, bc) (b', bc') ↦
      ∑ a : A, ∑ a' : A, partialTraceC A B C ρ (a', b') (a, b) * K (a, bc) (a', bc')) := by rfl

@[simp] theorem samplingDualContraction_apply {A B C : Type*} [Fintype A] [Fintype C]
    (ρ K : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (b b' : B) (bc bc' : B × C) :
    samplingDualContraction ρ K (b, bc) (b', bc') =
      ∑ a : A, ∑ a' : A, partialTraceC A B C ρ (a', b') (a, b) * K (a, bc) (a', bc') := by rfl

@[simp] theorem samplingDualContraction_zero {A B C : Type*} [Fintype A] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    samplingDualContraction ρ 0 = 0 := by ext ⟨b, bc⟩ ⟨b', bc'⟩; simp

@[simp] theorem samplingDualContraction_add {A B C : Type*} [Fintype A] [Fintype C]
    (ρ K₁ K₂ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    samplingDualContraction ρ (K₁ + K₂) =
      samplingDualContraction ρ K₁ + samplingDualContraction ρ K₂ := by
  ext ⟨b, bc⟩ ⟨b', bc'⟩
  simp [mul_add, Finset.sum_add_distrib]

@[simp] theorem samplingDualContraction_smul {A B C : Type*} [Fintype A] [Fintype C]
    (ρ K : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (c : ℂ) :
    samplingDualContraction ρ (c • K) = c • samplingDualContraction ρ K := by
  ext ⟨b, bc⟩ ⟨b', bc'⟩
  simp only [samplingDualContraction_apply, CStarMatrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦ by ring

theorem isSelfAdjoint_samplingDualContraction {A B C : Type*} [Fintype A] [Fintype C]
    {ρ K : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ}
    (hρ : IsSelfAdjoint ρ) (hK : IsSelfAdjoint K) :
    IsSelfAdjoint (samplingDualContraction ρ K) := by
  rw [IsSelfAdjoint]
  ext ⟨b, bc⟩ ⟨b', bc'⟩
  simp only [CStarMatrix.star_apply, samplingDualContraction_apply, star_sum, star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
  have hK' : star (K (a', bc') (a, bc)) = K (a, bc) (a', bc') := by
    have := congrArg (fun X : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ ↦ X (a, bc) (a', bc'))
      hK.star_eq
    simpa [CStarMatrix.star_apply] using this
  have hρ' : star (partialTraceC A B C ρ (a, b) (a', b')) =
      partialTraceC A B C ρ (a', b') (a, b) := by
    have hpt : (partialTraceC A B C ρ).conjTranspose = partialTraceC A B C ρ := by
      rw [partialTraceC_conjTranspose, ← CStarMatrix.star_eq_conjTranspose, hρ.star_eq]
    have := congrArg (fun X : CStarMatrix (A × B) (A × B) ℂ ↦ X (a', b') (a, b)) hpt
    simpa [CStarMatrix.conjTranspose_apply] using this
  rw [hK', hρ', mul_comm]

/-- Trace adjointness `Tr[K · samplingChoiAction ρ J] = Tr[samplingDualContraction ρ K · J]`. -/
theorem trace_mul_samplingChoiAction {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ K : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ)
    (J : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ) :
    CStarMatrix.trace (K * samplingChoiAction ρ J) =
      CStarMatrix.trace (samplingDualContraction ρ K * J) := by
  simp only [CStarMatrix.trace_def, Matrix.trace, Matrix.diag_apply,
    CStarMatrix.ofMatrix_symm_apply, CStarMatrix.mul_apply, Fintype.sum_prod_type,
    samplingChoiAction_apply, samplingDualContraction_apply, Finset.mul_sum, Finset.sum_mul]
  have h0 : ∑ a : A, ∑ b₁ : B, ∑ c₁ : C, ∑ a' : A, ∑ b₂ : B, ∑ c₂ : C,
        ∑ b : B, ∑ b' : B,
          K (a, b₁, c₁) (a', b₂, c₂) *
            (partialTraceC A B C ρ (a', b) (a, b') * J (b, b₂, c₂) (b', b₁, c₁)) =
      ∑ a : A, ∑ b₁ : B, ∑ c₁ : C, ∑ a' : A, ∑ b₂ : B, ∑ c₂ : C,
        ∑ b : B, ∑ b' : B,
          partialTraceC A B C ρ (a', b) (a, b') * K (a, b₁, c₁) (a', b₂, c₂) *
            J (b, b₂, c₂) (b', b₁, c₁) := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b₁ _ ↦
      Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun a' _ ↦
      Finset.sum_congr rfl fun b₂ _ ↦ Finset.sum_congr rfl fun c₂ _ ↦
      Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
    ring
  calc ∑ a : A, ∑ b₁ : B, ∑ c₁ : C, ∑ a' : A, ∑ b₂ : B, ∑ c₂ : C,
        ∑ b : B, ∑ b' : B,
          K (a, b₁, c₁) (a', b₂, c₂) *
            (partialTraceC A B C ρ (a', b) (a, b') * J (b, b₂, c₂) (b', b₁, c₁))
      = ∑ a : A, ∑ b₁ : B, ∑ c₁ : C, ∑ a' : A, ∑ b₂ : B, ∑ c₂ : C,
          ∑ b : B, ∑ b' : B,
            partialTraceC A B C ρ (a', b) (a, b') * K (a, b₁, c₁) (a', b₂, c₂) *
              J (b, b₂, c₂) (b', b₁, c₁) := h0
    _ = ∑ b' : B, ∑ b₁ : B, ∑ c₁ : C, ∑ b : B, ∑ b₂ : B, ∑ c₂ : C,
          ∑ a : A, ∑ a' : A,
            partialTraceC A B C ρ (a', b) (a, b') * K (a, b₁, c₁) (a', b₂, c₂) *
              J (b, b₂, c₂) (b', b₁, c₁) := by
        let f : ((A × (B × C)) × (A × (B × C))) × (B × B) → ℂ := fun x ↦
          partialTraceC A B C ρ (x.1.2.1, x.2.1) (x.1.1.1, x.2.2) *
            K (x.1.1.1, x.1.1.2) (x.1.2.1, x.1.2.2) *
            J (x.2.1, x.1.2.2) (x.2.2, x.1.1.2)
        let g : ((B × (B × C)) × (B × (B × C))) × (A × A) → ℂ := fun y ↦
          partialTraceC A B C ρ (y.2.2, y.1.2.1) (y.2.1, y.1.1.1) *
            K (y.2.1, y.1.1.2) (y.2.2, y.1.2.2) *
            J (y.1.2.1, y.1.2.2) (y.1.1.1, y.1.1.2)
        let e : (((A × (B × C)) × (A × (B × C))) × (B × B)) ≃
            (((B × (B × C)) × (B × (B × C))) × (A × A)) :=
          { toFun := fun ⟨⟨⟨a, bc₁⟩, ⟨a', bc₂⟩⟩, ⟨b, b'⟩⟩ ↦ ⟨⟨⟨b', bc₁⟩, ⟨b, bc₂⟩⟩, ⟨a, a'⟩⟩
            invFun := fun ⟨⟨⟨b', bc₁⟩, ⟨b, bc₂⟩⟩, ⟨a, a'⟩⟩ ↦ ⟨⟨⟨a, bc₁⟩, ⟨a', bc₂⟩⟩, ⟨b, b'⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        have heq : (∑ x, f x) = ∑ y, g y := Fintype.sum_equiv e f g fun _ ↦ rfl
        have hlhs : (∑ a : A, ∑ b₁ : B, ∑ c₁ : C, ∑ a' : A, ∑ b₂ : B, ∑ c₂ : C,
            ∑ b : B, ∑ b' : B,
              partialTraceC A B C ρ (a', b) (a, b') * K (a, b₁, c₁) (a', b₂, c₂) *
                J (b, b₂, c₂) (b', b₁, c₁)) = ∑ x, f x := by
          simp only [f, Fintype.sum_prod_type]
        have hrhs : (∑ b' : B, ∑ b₁ : B, ∑ c₁ : C, ∑ b : B, ∑ b₂ : B, ∑ c₂ : C,
            ∑ a : A, ∑ a' : A,
              partialTraceC A B C ρ (a', b) (a, b') * K (a, b₁, c₁) (a', b₂, c₂) *
                J (b, b₂, c₂) (b', b₁, c₁)) = ∑ y, g y := by
          simp only [g, Fintype.sum_prod_type]
        rw [hlhs, hrhs, heq]

/-- Relationship between `idTensorLinearMap A Φ (partialTraceC ρ)` and `samplingChoiAction` of
the flattened Choi matrix of `Φ`. -/
theorem idTensorLinearMap_partialTraceC_eq_samplingChoiAction {A B C : Type*}
    [Fintype B] [Fintype C] [DecidableEq B]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ)
    (Φ : CStarMatrix B B ℂ →ₗ[ℂ] CStarMatrix (B × C) (B × C) ℂ) :
    idTensorLinearMap A Φ (partialTraceC A B C ρ) =
      samplingChoiAction ρ (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix Φ)) := by
  ext ⟨a, bc⟩ ⟨a', bc'⟩
  rw [idTensorLinearMap_apply_eq_sum_condBlockB, CStarMatrix.apply_eq_sum_choiMatrix Φ,
    samplingChoiAction_apply]
  simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
    CStarMatrix.blockNonUnitalStarAlgEquiv_apply, condBlockB_eq_block_partialTraceC]

/-- Primal feasibility predicate for the sampling-overhead SDP (Eq. (53) / Appendix B). -/
def SamplingPrimalFeasible {A B C : Type*} [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (c₁ c₂ : ℝ)
    (J₁ J₂ : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ) : Prop :=
  let _ := Classical.decEq B
  0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ J₁ ∧ 0 ≤ J₂ ∧
    CStarMatrix.partialTraceRightLinearMap B (B × C) J₁ = (c₁ : ℂ) • 1 ∧
    CStarMatrix.partialTraceRightLinearMap B (B × C) J₂ = (c₂ : ℂ) • 1 ∧
    samplingChoiAction ρ (J₁ - J₂) = ρ

theorem samplingPrimalFeasible_def {A B C : Type*} [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (c₁ c₂ : ℝ)
    (J₁ J₂ : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ) :
    SamplingPrimalFeasible ρ c₁ c₂ J₁ J₂ =
      (let _ := Classical.decEq B
      0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ J₁ ∧ 0 ≤ J₂ ∧
        CStarMatrix.partialTraceRightLinearMap B (B × C) J₁ = (c₁ : ℂ) • 1 ∧
        CStarMatrix.partialTraceRightLinearMap B (B × C) J₂ = (c₂ : ℂ) • 1 ∧
        samplingChoiAction ρ (J₁ - J₂) = ρ) := by rfl

theorem samplingPrimalFeasible_iff {A B C : Type*} [Fintype B] [Fintype C] [DecidableEq B]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (c₁ c₂ : ℝ)
    (J₁ J₂ : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ) :
    SamplingPrimalFeasible ρ c₁ c₂ J₁ J₂ ↔
      0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ J₁ ∧ 0 ≤ J₂ ∧
        CStarMatrix.partialTraceRightLinearMap B (B × C) J₁ = (c₁ : ℂ) • 1 ∧
        CStarMatrix.partialTraceRightLinearMap B (B × C) J₂ = (c₂ : ℂ) • 1 ∧
        samplingChoiAction ρ (J₁ - J₂) = ρ := by
  rw [samplingPrimalFeasible_def, Subsingleton.elim (Classical.decEq B) ‹DecidableEq B›]

/-- Auxiliary lemma: a PSD matrix with zero trace is zero. -/
private lemma eq_zero_of_nonneg_of_trace_eq_zero {n : Type*} [Fintype n]
    {X : CStarMatrix n n ℂ} (hX : 0 ≤ X) (htr : CStarMatrix.trace X = 0) : X = 0 := by
  classical
  have hpsd : (CStarMatrix.ofMatrix.symm X).PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp hX
  have h1 : (1 : Matrix n n ℂ).PosSemidef := Matrix.PosSemidef.one
  have hinner : Matrix.hermTraceInner (CStarMatrix.ofMatrix.symm X) (1 : Matrix n n ℂ) = 0 := by
    rw [Matrix.hermTraceInner_def, Matrix.mul_one]
    have htr' : (CStarMatrix.ofMatrix.symm X).trace = 0 := htr
    rw [htr', Complex.zero_re]
  have hmul : CStarMatrix.ofMatrix.symm X * (1 : Matrix n n ℂ) = 0 :=
    (hpsd.hermTraceInner_eq_zero_iff_mul_eq_zero h1).mp hinner
  rw [Matrix.mul_one] at hmul
  ext i j
  simpa using congrArg (fun M : Matrix n n ℂ ↦ M i j) hmul

/-- Construct a quantum channel `N` whose flattened Choi matrix scales to `J` when `J ≥ 0` and
`Tr_{B'C} J = c I_B` (`c ≥ 0`), assuming `Nonempty (B × C)`. -/
private lemma exists_channel_of_choi_nonneg_partialTraceRight {B C : Type*}
    [Fintype B] [Fintype C] [DecidableEq B] [Nonempty (B × C)]
    {c : ℝ} {J : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ}
    (hc : 0 ≤ c) (hJ : 0 ≤ J)
    (hpt : CStarMatrix.partialTraceRightLinearMap B (B × C) J = (c : ℂ) • 1) :
    ∃ N : QuantumInformation.QuantumChannel B (B × C),
      (c : ℂ) • CStarMatrix.blockNonUnitalStarAlgEquiv
          (CStarMatrix.choiMatrix N.toCP.toLinearMap) = J := by
  by_cases hc0 : c = 0
  · subst hc0
    have htr : CStarMatrix.trace J = 0 := by
      have h0 := CStarMatrix.trace_partialTraceRightCP B (B × C) J
      change CStarMatrix.trace
          ((CStarMatrix.partialTraceRightCP B (B × C)).toLinearMap J) = _ at h0
      rw [CStarMatrix.toLinearMap_partialTraceRightCP, hpt, Complex.ofReal_zero, zero_smul,
        CStarMatrix.trace_zero] at h0
      exact h0.symm
    have hJ0 : J = 0 := eq_zero_of_nonneg_of_trace_eq_zero hJ htr
    classical
    let bc₀ : B × C := Classical.arbitrary (B × C)
    let N := QuantumInformation.QuantumChannel.replace (n := B) (k := B × C)
      (CStarMatrix.stdBasis bc₀ bc₀) (CStarMatrix.isDensityMatrix_pure_stdBasis bc₀)
    exact ⟨N, by simp [hJ0]⟩
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    let J' : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ := ((c⁻¹ : ℝ) : ℂ) • J
    have hJ' : 0 ≤ J' := by
      rw [CStarMatrix.nonneg_iff_posSemidef] at hJ ⊢
      have hsm : CStarMatrix.ofMatrix.symm J' = c⁻¹ • CStarMatrix.ofMatrix.symm J := by
        ext i j
        simp only [J', CStarMatrix.ofMatrix_symm_apply, CStarMatrix.smul_apply, Matrix.smul_apply,
          Complex.real_smul, smul_eq_mul, Complex.ofReal_inv]
      rw [hsm]
      exact hJ.smul (inv_nonneg.mpr hc)
    let Φ : CStarMatrix B B ℂ →ₗ[ℂ] CStarMatrix (B × C) (B × C) ℂ :=
      (CStarMatrix.choiEquiv (n := B) (A := CStarMatrix (B × C) (B × C) ℂ)).symm
        (CStarMatrix.blockNonUnitalStarAlgEquiv.symm J')
    have hchoi : CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix Φ) = J' := by
      have h1 : CStarMatrix.choiMatrix Φ = CStarMatrix.blockNonUnitalStarAlgEquiv.symm J' :=
        (CStarMatrix.choiEquiv (n := B) (A := CStarMatrix (B × C) (B × C) ℂ)).apply_symm_apply
          (CStarMatrix.blockNonUnitalStarAlgEquiv.symm J')
      rw [h1]
      exact CStarMatrix.blockNonUnitalStarAlgEquiv.apply_symm_apply J'
    have hchoi_nn : 0 ≤ CStarMatrix.choiMatrix Φ := by
      rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff, hchoi]
      exact hJ'
    have htp : QuantumInformation.IsTracePreserving Φ := by
      rw [QuantumInformation.isTracePreserving_iff_choiMatrix, hchoi]
      simp only [J', map_smul, hpt, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hcpos.ne',
        Complex.ofReal_one, one_smul]
    let N : QuantumInformation.QuantumChannel B (B × C) :=
      ⟨CompletelyPositiveMap.ofChoiNonneg Φ hchoi_nn, htp⟩
    refine ⟨N, ?_⟩
    have hlin : N.toCP.toLinearMap = Φ := CompletelyPositiveMap.toLinearMap_ofChoiNonneg Φ hchoi_nn
    rw [hlin, hchoi]
    simp only [J', smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hcpos.ne',
      Complex.ofReal_one, one_smul]

/-- Exact equivalence between QPD sampling overhead costs and primal SDP feasible values. -/
theorem samplingPrimal_iff_qpd {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ)
    (r : ℝ) :
    r ∈ qpdOverheadSet ρ ↔
      ∃ (c₁ c₂ : ℝ) (J₁ J₂ : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ),
        SamplingPrimalFeasible ρ c₁ c₂ J₁ J₂ ∧ r = c₁ + c₂ := by
  classical
  rw [mem_qpdOverheadSet_iff]
  constructor
  · rintro ⟨c₁, c₂, N₁, N₂, hc₁, hc₂, rfl, hrec⟩
    let J₁ := (c₁ : ℂ) •
      CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix N₁.toCP.toLinearMap)
    let J₂ := (c₂ : ℂ) •
      CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix N₂.toCP.toLinearMap)
    refine ⟨c₁, c₂, J₁, J₂, (samplingPrimalFeasible_iff ρ c₁ c₂ J₁ J₂).mpr ?_, rfl⟩
    have hJ1_nn : 0 ≤ J₁ := by
      rw [CStarMatrix.nonneg_iff_posSemidef]
      have h0 := CStarMatrix.nonneg_iff_posSemidef.mp
        ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr
          (CompletelyPositiveMap.choiMatrix_nonneg N₁.toCP))
      have hsm : CStarMatrix.ofMatrix.symm J₁ = c₁ • CStarMatrix.ofMatrix.symm
          (CStarMatrix.blockNonUnitalStarAlgEquiv
            (CStarMatrix.choiMatrix N₁.toCP.toLinearMap)) := by
        ext i j
        simp only [J₁, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.smul_apply, Matrix.smul_apply,
          Complex.real_smul, smul_eq_mul]
      rw [hsm]; exact h0.smul hc₁
    have hJ2_nn : 0 ≤ J₂ := by
      rw [CStarMatrix.nonneg_iff_posSemidef]
      have h0 := CStarMatrix.nonneg_iff_posSemidef.mp
        ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr
          (CompletelyPositiveMap.choiMatrix_nonneg N₂.toCP))
      have hsm : CStarMatrix.ofMatrix.symm J₂ = c₂ • CStarMatrix.ofMatrix.symm
          (CStarMatrix.blockNonUnitalStarAlgEquiv
            (CStarMatrix.choiMatrix N₂.toCP.toLinearMap)) := by
        ext i j
        simp only [J₂, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.smul_apply, Matrix.smul_apply,
          Complex.real_smul, smul_eq_mul]
      rw [hsm]; exact h0.smul hc₂
    have hpt1 : CStarMatrix.partialTraceRightLinearMap B (B × C) J₁ = (c₁ : ℂ) • 1 := by
      simp only [J₁, map_smul,
        (QuantumInformation.isTracePreserving_iff_choiMatrix _).mp N₁.isTracePreserving]
    have hpt2 : CStarMatrix.partialTraceRightLinearMap B (B × C) J₂ = (c₂ : ℂ) • 1 := by
      simp only [J₂, map_smul,
        (QuantumInformation.isTracePreserving_iff_choiMatrix _).mp N₂.isTracePreserving]
    have hact : samplingChoiAction ρ (J₁ - J₂) = ρ := by
      rw [samplingChoiAction_sub, samplingChoiAction_smul, samplingChoiAction_smul,
        ← idTensorLinearMap_partialTraceC_eq_samplingChoiAction ρ N₁.toCP.toLinearMap,
        ← idTensorLinearMap_partialTraceC_eq_samplingChoiAction ρ N₂.toCP.toLinearMap]
      rw [idTensorLinearMap_sub, idTensorLinearMap_smul, idTensorLinearMap_smul,
        LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply] at hrec
      exact hrec
    exact ⟨hc₁, hc₂, hJ1_nn, hJ2_nn, hpt1, hpt2, hact⟩
  · rintro ⟨c₁, c₂, J₁, J₂, hfeas, rfl⟩
    obtain ⟨hc₁, hc₂, hJ₁, hJ₂, hpt₁, hpt₂, hact⟩ :=
      (samplingPrimalFeasible_iff ρ c₁ c₂ J₁ J₂).mp hfeas
    have : Nonempty (B × C) := ⟨hρ.nonempty.some.2⟩
    obtain ⟨N₁, hN₁⟩ := exists_channel_of_choi_nonneg_partialTraceRight hc₁ hJ₁ hpt₁
    obtain ⟨N₂, hN₂⟩ := exists_channel_of_choi_nonneg_partialTraceRight hc₂ hJ₂ hpt₂
    refine ⟨c₁, c₂, N₁, N₂, hc₁, hc₂, rfl, ?_⟩
    rw [idTensorLinearMap_sub, idTensorLinearMap_smul, idTensorLinearMap_smul,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      idTensorLinearMap_partialTraceC_eq_samplingChoiAction ρ N₁.toCP.toLinearMap,
      idTensorLinearMap_partialTraceC_eq_samplingChoiAction ρ N₂.toCP.toLinearMap,
      ← samplingChoiAction_smul, ← samplingChoiAction_smul, ← samplingChoiAction_sub,
      hN₁, hN₂, hact]

/-- Dual feasibility predicate for the sampling-overhead SDP (Appendix B, Eq. (S13),
with `Tr M ≤ 1, Tr N ≤ 1`). -/
def SamplingDualFeasible {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ K : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (M N : CStarMatrix B B ℂ) : Prop :=
  let _ := Classical.decEq (B × C)
  IsSelfAdjoint K ∧ IsSelfAdjoint M ∧ IsSelfAdjoint N ∧
    (CStarMatrix.trace M).re ≤ 1 ∧ (CStarMatrix.trace N).re ≤ 1 ∧
    0 ≤ CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm M ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) -
      samplingDualContraction ρ K ∧
    0 ≤ CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm N ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) +
      samplingDualContraction ρ K

theorem samplingDualFeasible_def {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ K : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (M N : CStarMatrix B B ℂ) :
    SamplingDualFeasible ρ K M N =
      (let _ := Classical.decEq (B × C)
      IsSelfAdjoint K ∧ IsSelfAdjoint M ∧ IsSelfAdjoint N ∧
        (CStarMatrix.trace M).re ≤ 1 ∧ (CStarMatrix.trace N).re ≤ 1 ∧
        0 ≤ CStarMatrix.ofMatrix
          (CStarMatrix.ofMatrix.symm M ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) -
            samplingDualContraction ρ K ∧
        0 ≤ CStarMatrix.ofMatrix
          (CStarMatrix.ofMatrix.symm N ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) +
            samplingDualContraction ρ K) := by rfl

theorem samplingDualFeasible_iff {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq (B × C)] (ρ K : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ)
    (M N : CStarMatrix B B ℂ) :
    SamplingDualFeasible ρ K M N ↔
      IsSelfAdjoint K ∧ IsSelfAdjoint M ∧ IsSelfAdjoint N ∧
        (CStarMatrix.trace M).re ≤ 1 ∧ (CStarMatrix.trace N).re ≤ 1 ∧
        0 ≤ CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm M ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) -
          samplingDualContraction ρ K ∧
        0 ≤ CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm N ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) +
          samplingDualContraction ρ K := by
  rw [samplingDualFeasible_def,
    Subsingleton.elim (Classical.decEq (B × C)) ‹DecidableEq (B × C)›]

/-- Equality-trace dual feasibility predicate (Eq. (53), `Tr M = 1, Tr N = 1`). -/
def SamplingDualEqFeasible {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ K : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (M N : CStarMatrix B B ℂ) : Prop :=
  SamplingDualFeasible ρ K M N ∧ CStarMatrix.trace M = 1 ∧ CStarMatrix.trace N = 1

theorem samplingDualEqFeasible_def {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ K : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (M N : CStarMatrix B B ℂ) :
    SamplingDualEqFeasible ρ K M N =
      (SamplingDualFeasible ρ K M N ∧ CStarMatrix.trace M = 1 ∧ CStarMatrix.trace N = 1) := by rfl

@[simp] theorem samplingDualEqFeasible_iff {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ K : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (M N : CStarMatrix B B ℂ) :
    SamplingDualEqFeasible ρ K M N ↔
      SamplingDualFeasible ρ K M N ∧ CStarMatrix.trace M = 1 ∧ CStarMatrix.trace N = 1 := by rfl

/-- Set of dual SDP objective values `(Tr(K ρ)).re` under `SamplingDualFeasible`. -/
def samplingDualObjectiveSet {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) : Set ℝ :=
  { v : ℝ | ∃ (K : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (M N : CStarMatrix B B ℂ),
      SamplingDualFeasible ρ K M N ∧ v = (CStarMatrix.trace (K * ρ)).re }

theorem samplingDualObjectiveSet_def {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    samplingDualObjectiveSet ρ =
      { v : ℝ | ∃ (K : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (M N : CStarMatrix B B ℂ),
          SamplingDualFeasible ρ K M N ∧ v = (CStarMatrix.trace (K * ρ)).re } := by rfl

@[simp] theorem mem_samplingDualObjectiveSet_iff {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (v : ℝ) :
    v ∈ samplingDualObjectiveSet ρ ↔
      ∃ (K : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (M N : CStarMatrix B B ℂ),
        SamplingDualFeasible ρ K M N ∧ v = (CStarMatrix.trace (K * ρ)).re := by rfl

/-- Optimal value of the dual sampling-overhead SDP. -/
def samplingDualOpt {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) : ℝ :=
  sSup (samplingDualObjectiveSet ρ)

theorem samplingDualOpt_def {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    samplingDualOpt ρ = sSup (samplingDualObjectiveSet ρ) := by rfl

/-- Set of dual SDP objective values under the equality-trace form `Tr M = 1, Tr N = 1`. -/
def samplingDualEqObjectiveSet {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) : Set ℝ :=
  { v : ℝ | ∃ (K : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (M N : CStarMatrix B B ℂ),
      SamplingDualEqFeasible ρ K M N ∧ v = (CStarMatrix.trace (K * ρ)).re }

/-- Trace of a self-adjoint `CStarMatrix` has zero imaginary part. -/
theorem trace_im_eq_zero_of_isSelfAdjoint {n : Type*} [Fintype n]
    {X : CStarMatrix n n ℂ} (hX : IsSelfAdjoint X) : (CStarMatrix.trace X).im = 0 := by
  have h1 : star (CStarMatrix.trace X) = CStarMatrix.trace X := by
    have hH := (CStarMatrix.isSelfAdjoint_iff_isHermitian X).mp hX
    simpa [CStarMatrix.trace_def, Matrix.trace_conjTranspose] using congrArg Matrix.trace hH
  exact (Complex.im_eq_zero_iff_isSelfAdjoint _).mpr h1

/-- Trace of the product of two self-adjoint `CStarMatrix` objects has zero imaginary part. -/
theorem trace_mul_im_eq_zero_of_isSelfAdjoint {n : Type*} [Fintype n]
    {X Y : CStarMatrix n n ℂ} (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    (CStarMatrix.trace (X * Y)).im = 0 := by
  have h1 : star (CStarMatrix.trace (X * Y)) = CStarMatrix.trace (X * Y) := by
    rw [CStarMatrix.trace_def, ← Matrix.trace_conjTranspose]
    have hHX := (CStarMatrix.isSelfAdjoint_iff_isHermitian _).mp hX
    have hHY := (CStarMatrix.isSelfAdjoint_iff_isHermitian _).mp hY
    have hmul : CStarMatrix.ofMatrix.symm (X * Y) =
        CStarMatrix.ofMatrix.symm X * CStarMatrix.ofMatrix.symm Y := rfl
    rw [hmul, Matrix.conjTranspose_mul, hHX.eq, hHY.eq, Matrix.trace_mul_comm]
  exact (Complex.im_eq_zero_iff_isSelfAdjoint _).mpr h1

theorem samplingDualEqObjectiveSet_eq {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Nonempty B] (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    samplingDualEqObjectiveSet ρ = samplingDualObjectiveSet ρ := by
  classical
  ext v
  refine ⟨fun ⟨K, M, N, h, hv⟩ ↦ ⟨K, M, N, h.1, hv⟩, fun ⟨K, M, N, h, hv⟩ ↦ ?_⟩
  obtain ⟨hK, hM, hN, htrM, htrN, hposM, hposN⟩ := (samplingDualFeasible_iff ρ K M N).mp h
  have hBpos : (0 : ℝ) < (Fintype.card B : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let δM : ℝ := (1 - (CStarMatrix.trace M).re) / (Fintype.card B : ℝ)
  let δN : ℝ := (1 - (CStarMatrix.trace N).re) / (Fintype.card B : ℝ)
  have hδM : 0 ≤ δM := div_nonneg (sub_nonneg.mpr htrM) hBpos.le
  have hδN : 0 ≤ δN := div_nonneg (sub_nonneg.mpr htrN) hBpos.le
  let M' : CStarMatrix B B ℂ := M + (δM : ℂ) • (1 : CStarMatrix B B ℂ)
  let N' : CStarMatrix B B ℂ := N + (δN : ℂ) • (1 : CStarMatrix B B ℂ)
  have hM'_sa : IsSelfAdjoint M' := by
    rw [IsSelfAdjoint, star_add, star_smul, hM.star_eq, star_one, Complex.star_def,
      Complex.conj_ofReal]
  have hN'_sa : IsSelfAdjoint N' := by
    rw [IsSelfAdjoint, star_add, star_smul, hN.star_eq, star_one, Complex.star_def,
      Complex.conj_ofReal]
  have htr1 : CStarMatrix.trace (1 : CStarMatrix B B ℂ) = (Fintype.card B : ℂ) := by
    change Matrix.trace (1 : Matrix B B ℂ) = _; simp
  have htrM' : CStarMatrix.trace M' = 1 := by
    apply Complex.ext
    · simp only [M', CStarMatrix.trace_add, CStarMatrix.trace_smul, smul_eq_mul, htr1,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
        Complex.natCast_im, mul_zero, sub_zero, Complex.one_re, δM]
      rw [div_mul_cancel₀ _ hBpos.ne']; ring
    · simp only [M', CStarMatrix.trace_add, CStarMatrix.trace_smul, smul_eq_mul, htr1,
        Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
        Complex.natCast_im, mul_zero, zero_mul, add_zero, Complex.one_im,
        trace_im_eq_zero_of_isSelfAdjoint hM]
  have htrN' : CStarMatrix.trace N' = 1 := by
    apply Complex.ext
    · simp only [N', CStarMatrix.trace_add, CStarMatrix.trace_smul, smul_eq_mul, htr1,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
        Complex.natCast_im, mul_zero, sub_zero, Complex.one_re, δN]
      rw [div_mul_cancel₀ _ hBpos.ne']; ring
    · simp only [N', CStarMatrix.trace_add, CStarMatrix.trace_smul, smul_eq_mul, htr1,
        Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
        Complex.natCast_im, mul_zero, zero_mul, add_zero, Complex.one_im,
        trace_im_eq_zero_of_isSelfAdjoint hN]
  have hadd_nn (δ : ℝ) (hδ : 0 ≤ δ) :
      0 ≤ CStarMatrix.ofMatrix
        (((δ : ℂ) • (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) := by
    rw [CStarMatrix.nonneg_iff_posSemidef, Equiv.symm_apply_apply]
    have hsm : ((δ : ℂ) • (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ) =
        δ • (1 : Matrix (B × (B × C)) (B × (B × C)) ℂ) := by
      rw [Matrix.smul_kronecker, Matrix.one_kronecker_one]
      ext i j; simp [Complex.real_smul]
    rw [hsm]; exact Matrix.PosSemidef.one.smul hδ
  have hposM' : 0 ≤ CStarMatrix.ofMatrix
      (CStarMatrix.ofMatrix.symm M' ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) -
      samplingDualContraction ρ K := by
    have heq : CStarMatrix.ofMatrix
        (CStarMatrix.ofMatrix.symm M' ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) -
        samplingDualContraction ρ K =
      (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm M ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) -
        samplingDualContraction ρ K) +
      CStarMatrix.ofMatrix (((δM : ℂ) • (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) := by
      ext ⟨b, bc⟩ ⟨b', bc'⟩
      simp only [M', CStarMatrix.sub_apply, CStarMatrix.add_apply, CStarMatrix.ofMatrix_apply,
        Matrix.kronecker_apply, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.smul_apply,
        Matrix.smul_apply, smul_eq_mul, CStarMatrix.one_apply, Matrix.one_apply]
      ring
    rw [heq]; exact add_nonneg hposM (hadd_nn δM hδM)
  have hposN' : 0 ≤ CStarMatrix.ofMatrix
      (CStarMatrix.ofMatrix.symm N' ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) +
      samplingDualContraction ρ K := by
    have heq : CStarMatrix.ofMatrix
        (CStarMatrix.ofMatrix.symm N' ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) +
        samplingDualContraction ρ K =
      (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm N ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) +
        samplingDualContraction ρ K) +
      CStarMatrix.ofMatrix (((δN : ℂ) • (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) := by
      ext ⟨b, bc⟩ ⟨b', bc'⟩
      simp only [N', CStarMatrix.add_apply, CStarMatrix.ofMatrix_apply, Matrix.kronecker_apply,
        CStarMatrix.ofMatrix_symm_apply, CStarMatrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
        CStarMatrix.one_apply, Matrix.one_apply]
      ring
    rw [heq]; exact add_nonneg hposN (hadd_nn δN hδN)
  refine ⟨K, M', N', ⟨(samplingDualFeasible_iff ρ K M' N').mpr ?_, htrM', htrN'⟩, hv⟩
  exact ⟨hK, hM'_sa, hN'_sa, by rw [htrM']; simp, by rw [htrN']; simp, hposM', hposN'⟩

/-- Trace inner product identity `Tr[(M ⊗ I_D) * J] = Tr[M * Tr_D(J)]`. -/
theorem trace_kronecker_one_mul {B D : Type*} [Fintype B] [Fintype D] [DecidableEq D]
    (M : CStarMatrix B B ℂ) (J : CStarMatrix (B × D) (B × D) ℂ) :
    CStarMatrix.trace
        (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm M ⊗ₖ (1 : Matrix D D ℂ)) * J) =
      CStarMatrix.trace (M * CStarMatrix.partialTraceRightLinearMap B D J) := by
  simp only [CStarMatrix.trace_def, Matrix.trace, Matrix.diag_apply,
    CStarMatrix.ofMatrix_symm_apply, CStarMatrix.mul_apply, Fintype.sum_prod_type,
    CStarMatrix.ofMatrix_apply, Matrix.kronecker_apply, Matrix.one_apply,
    CStarMatrix.partialTraceRightLinearMap_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hlhs : ∑ d : D, ∑ b' : B, ∑ d' : D,
      M b b' * (if d = d' then (1 : ℂ) else 0) * J (b', d') (b, d) =
      ∑ d : D, ∑ b' : B, M b b' * J (b', d) (b, d) := by
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
    rw [Finset.sum_eq_single d]
    · simp
    · intro d' _ hd'; simp [Ne.symm hd']
    · intro h; exact (h (Finset.mem_univ d)).elim
  rw [hlhs, Finset.sum_comm]

/-- **Weak Duality** for the sampling-overhead SDP: every dual feasible `(K, M, N)` lower-bounds
every primal feasible cost `c₁ + c₂`. -/
theorem samplingSDP_weak_duality {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ}
    {c₁ c₂ : ℝ} {J₁ J₂ : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ}
    {K : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} {M N : CStarMatrix B B ℂ}
    (hp : SamplingPrimalFeasible ρ c₁ c₂ J₁ J₂) (hd : SamplingDualFeasible ρ K M N) :
    (CStarMatrix.trace (K * ρ)).re ≤ c₁ + c₂ := by
  classical
  obtain ⟨hc₁, hc₂, hJ₁, hJ₂, hpt₁, hpt₂, hact⟩ := (samplingPrimalFeasible_iff ρ c₁ c₂ J₁ J₂).mp hp
  obtain ⟨_, _, _, htrM, htrN, hposM, hposN⟩ := (samplingDualFeasible_iff ρ K M N).mp hd
  have h1 : 0 ≤ (CStarMatrix.trace
      ((CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm M ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) -
        samplingDualContraction ρ K) * J₁)).re := by
    have hA := CStarMatrix.nonneg_iff_posSemidef.mp hposM
    have hB := CStarMatrix.nonneg_iff_posSemidef.mp hJ₁
    exact hA.hermTraceInner_nonneg hB
  have h2 : 0 ≤ (CStarMatrix.trace
      ((CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm N ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) +
        samplingDualContraction ρ K) * J₂)).re := by
    have hA := CStarMatrix.nonneg_iff_posSemidef.mp hposN
    have hB := CStarMatrix.nonneg_iff_posSemidef.mp hJ₂
    exact hA.hermTraceInner_nonneg hB
  have hM_tr : (CStarMatrix.trace
      (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm M ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) *
        J₁)).re = c₁ * (CStarMatrix.trace M).re := by
    rw [trace_kronecker_one_mul, hpt₁, mul_smul_comm, mul_one, CStarMatrix.trace_smul,
      smul_eq_mul, Complex.re_ofReal_mul]
  have hN_tr : (CStarMatrix.trace
      (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm N ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) *
        J₂)).re = c₂ * (CStarMatrix.trace N).re := by
    rw [trace_kronecker_one_mul, hpt₂, mul_smul_comm, mul_one, CStarMatrix.trace_smul,
      smul_eq_mul, Complex.re_ofReal_mul]
  have hKρ : CStarMatrix.trace (K * ρ) =
      CStarMatrix.trace (samplingDualContraction ρ K * J₁) -
      CStarMatrix.trace (samplingDualContraction ρ K * J₂) := by
    conv_lhs => rw [← hact]
    rw [trace_mul_samplingChoiAction, mul_sub, CStarMatrix.trace_sub]
  rw [sub_mul, CStarMatrix.trace_sub, Complex.sub_re, hM_tr] at h1
  rw [add_mul, CStarMatrix.trace_add, Complex.add_re, hN_tr] at h2
  have hKρ_re : (CStarMatrix.trace (K * ρ)).re =
      (CStarMatrix.trace (samplingDualContraction ρ K * J₁)).re -
      (CStarMatrix.trace (samplingDualContraction ρ K * J₂)).re := by
    rw [hKρ, Complex.sub_re]
  have hc1M : c₁ * (CStarMatrix.trace M).re ≤ c₁ := by nlinarith
  have hc2N : c₂ * (CStarMatrix.trace N).re ≤ c₂ := by nlinarith
  linarith

/-- Dual lower bound on `expSamplingOverhead ρ` from any `SamplingDualFeasible` witness. -/
theorem re_trace_le_expSamplingOverhead_of_dualFeasible {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    {ρ K : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} {M N : CStarMatrix B B ℂ}
    (hρ : IsVQMC ρ) (hd : SamplingDualFeasible ρ K M N) :
    (CStarMatrix.trace (K * ρ)).re ≤ expSamplingOverhead ρ := by
  rw [expSamplingOverhead_def]
  refine le_csInf (qpdOverheadSet_nonempty_of_isVQMC hρ) fun r hr ↦ ?_
  obtain ⟨c₁, c₂, J₁, J₂, hp, rfl⟩ := (samplingPrimal_iff_qpd hρ.isDensityMatrix r).mp hr
  exact samplingSDP_weak_duality hp hd

/-- Primal upper bound on `expSamplingOverhead ρ` from any `SamplingPrimalFeasible` witness. -/
theorem expSamplingOverhead_le_of_primalFeasible {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ)
    {c₁ c₂ : ℝ} {J₁ J₂ : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ}
    (hp : SamplingPrimalFeasible ρ c₁ c₂ J₁ J₂) :
    expSamplingOverhead ρ ≤ c₁ + c₂ := by
  rw [expSamplingOverhead_def]
  exact csInf_le (bddBelow_qpdOverheadSet hρ)
    ((samplingPrimal_iff_qpd hρ (c₁ + c₂)).mpr ⟨c₁, c₂, J₁, J₂, hp, rfl⟩)

/-- A primal feasible witness for a density matrix `ρ` directly implies `IsVQMC ρ`. -/
theorem isVQMC_of_samplingPrimalFeasible {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ)
    {c₁ c₂ : ℝ} {J₁ J₂ : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ}
    (hp : SamplingPrimalFeasible ρ c₁ c₂ J₁ J₂) : IsVQMC ρ := by
  have hmem : c₁ + c₂ ∈ qpdOverheadSet ρ :=
    (samplingPrimal_iff_qpd hρ (c₁ + c₂)).mpr ⟨c₁, c₂, J₁, J₂, hp, rfl⟩
  rw [mem_qpdOverheadSet_iff] at hmem
  obtain ⟨c₁', c₂', N₁, N₂, _, _, _, hrec⟩ := hmem
  exact isVQMC_of_two_channels hρ N₁ N₂ hrec

end PrimalDualSDP

end Papers.arxiv_2312_02031
