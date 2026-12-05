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

public import Papers.arxiv_2312_02031.SamplingOverhead

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Slater Strong Duality, Primal Attainment, and Zero-Overhead Characterization

Strong duality `samplingDualOpt ρ = expSamplingOverhead ρ` and primal attainment for the
optimal sampling overhead SDP via `HermitianSDP` Slater duality, together with the zero-overhead
characterization `samplingOverhead ρ = 0 ↔ IsQMC ρ`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2312_02031

/-! ### 2. Slater Strong Duality, Primal Attainment, and Zero-Overhead Characterization -/

section StrongDuality

private def basisGen {n : Type*} [DecidableEq n] (k : Fin 2) (pq : n × n) :
    Matrix n n ℂ :=
  if k = 0 then Matrix.single pq.1 pq.2 1 + Matrix.single pq.2 pq.1 1
  else Matrix.single pq.1 pq.2 Complex.I + Matrix.single pq.2 pq.1 (-Complex.I)

private lemma basisGen_isHermitian {n : Type*} [DecidableEq n] (k : Fin 2) (pq : n × n) :
    (basisGen k pq).IsHermitian := by
  rw [Matrix.IsHermitian]
  by_cases hk : k = 0
  · simp [basisGen, hk, Matrix.conjTranspose_add, add_comm]
  · simp [basisGen, hk, Matrix.conjTranspose_add, add_comm]

private lemma eq_zero_of_hermTraceInner_basisGen_eq_zero {n : Type*} [DecidableEq n]
    [Fintype n] {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (h : ∀ (k : Fin 2) (pq : n × n), Matrix.hermTraceInner (basisGen k pq) A = 0) :
    A = 0 := by
  ext p q
  have hr := h 0 (p, q)
  have hi := h 1 (p, q)
  simp only [basisGen, ↓reduceIte, Matrix.hermTraceInner_def, Matrix.add_mul,
    Matrix.trace_add, Matrix.trace_single_mul, one_smul, Complex.add_re] at hr
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [basisGen, h10, ↓reduceIte, Matrix.hermTraceInner_def, Matrix.add_mul,
    Matrix.trace_add, Matrix.trace_single_mul, smul_eq_mul, Complex.add_re] at hi
  have hqp : A q p = star (A p q) := by
    have h0 := congrArg (fun M : Matrix n n ℂ ↦ M q p) hA.eq
    simpa [Matrix.conjTranspose_apply] using h0.symm
  rw [hqp] at hr hi
  have hre : (A p q).re = 0 := by
    simp only [Complex.star_def, Complex.conj_re] at hr
    linarith
  have him : (A p q).im = 0 := by
    simp at hi
    linarith
  exact Complex.ext hre him

private abbrev samplingConstraintIndex (A B C : Type*) : Type _ :=
  (Fin 2 × (Fin 2 × (B × B))) ⊕ (Fin 2 × ((A × (B × C)) × (A × (B × C))))

private abbrev samplingVarIndex (B C : Type*) : Type _ :=
  (B × (B × C)) ⊕ (B × (B × C))

/-- Embeds a pair `(H₁, H₂)` of matrices on `B × (B × C)` as a block-diagonal matrix on
`samplingVarIndex B C`. -/
private def diagBlock {B C : Type*} (H₁ H₂ : Matrix (B × (B × C)) (B × (B × C)) ℂ) :
    Matrix (samplingVarIndex B C) (samplingVarIndex B C) ℂ :=
  Matrix.fromBlocks H₁ 0 0 H₂

private lemma isHermitian_diagBlock {B C : Type*}
    {H₁ H₂ : Matrix (B × (B × C)) (B × (B × C)) ℂ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) :
    (diagBlock H₁ H₂).IsHermitian := by
  rw [Matrix.IsHermitian, diagBlock, Matrix.fromBlocks_conjTranspose, h₁.eq, h₂.eq,
    Matrix.conjTranspose_zero]

private lemma posSemidef_diagBlock {B C : Type*} [Finite B] [Finite C]
    {H₁ H₂ : Matrix (B × (B × C)) (B × (B × C)) ℂ}
    (h₁ : H₁.PosSemidef) (h₂ : H₂.PosSemidef) :
    (diagBlock H₁ H₂).PosSemidef := by
  have : Fintype B := Fintype.ofFinite B
  have : Fintype C := Fintype.ofFinite C
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_diagBlock h₁.isHermitian h₂.isHermitian) fun x ↦ ?_
  have h1 : star (x ∘ Sum.inl) ⬝ᵥ H₁.mulVec (x ∘ Sum.inl) ≥ 0 := h₁.dotProduct_mulVec_nonneg _
  have h2 : star (x ∘ Sum.inr) ⬝ᵥ H₂.mulVec (x ∘ Sum.inr) ≥ 0 := h₂.dotProduct_mulVec_nonneg _
  have hsum : star x ⬝ᵥ (diagBlock H₁ H₂).mulVec x =
      star (x ∘ Sum.inl) ⬝ᵥ H₁.mulVec (x ∘ Sum.inl) +
        star (x ∘ Sum.inr) ⬝ᵥ H₂.mulVec (x ∘ Sum.inr) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, diagBlock,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add]
    rfl
  rw [hsum]
  exact add_nonneg h1 h2

private lemma hermTraceInner_diagBlock {B C : Type*} [Fintype B] [Fintype C]
    (H₁ H₂ : Matrix (B × (B × C)) (B × (B × C)) ℂ)
    (X : Matrix (samplingVarIndex B C) (samplingVarIndex B C) ℂ) :
    Matrix.hermTraceInner (diagBlock H₁ H₂) X =
      Matrix.hermTraceInner H₁ X.toBlocks₁₁ + Matrix.hermTraceInner H₂ X.toBlocks₂₂ := by
  have hX : X = Matrix.fromBlocks X.toBlocks₁₁ X.toBlocks₁₂ X.toBlocks₂₁ X.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks X).symm
  conv_lhs => rw [hX]
  rw [Matrix.hermTraceInner_def, diagBlock, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, add_zero, zero_add]
  have htr : ∀ A B' C' D : Matrix (B × (B × C)) (B × (B × C)) ℂ,
      (Matrix.fromBlocks A B' C' D).trace = A.trace + D.trace := by
    intro A B' C' D
    simp [Matrix.trace, Fintype.sum_sum_type]
  rw [htr, Complex.add_re, ← Matrix.hermTraceInner_def, ← Matrix.hermTraceInner_def]

private lemma trace_varBlocks {B C : Type*} [Fintype B] [Fintype C]
    (X : Matrix (samplingVarIndex B C) (samplingVarIndex B C) ℂ) :
    X.trace = X.toBlocks₁₁.trace + X.toBlocks₂₂.trace := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks X]
  simp [Matrix.trace, Fintype.sum_sum_type]

private lemma posSemidef_toBlocks_of_posSemidef {B C : Type*} [Finite B] [Finite C]
    {X : Matrix (samplingVarIndex B C) (samplingVarIndex B C) ℂ} (hX : X.PosSemidef) :
    X.toBlocks₁₁.PosSemidef ∧ X.toBlocks₂₂.PosSemidef := by
  have : Fintype B := Fintype.ofFinite B
  have : Fintype C := Fintype.ofFinite C
  constructor
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j
      have h := congrArg (fun M : Matrix _ _ ℂ ↦ M (Sum.inl i) (Sum.inl j)) hX.isHermitian.eq
      simpa [Matrix.conjTranspose_apply, Matrix.toBlocks₁₁] using h
    · have h := hX.dotProduct_mulVec_nonneg (Sum.elim x 0)
      have heq : star (Sum.elim x 0) ⬝ᵥ X.mulVec (Sum.elim x 0) =
          star x ⬝ᵥ X.toBlocks₁₁.mulVec x := by
        simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.toBlocks₁₁]
      rwa [← heq]
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j
      have h := congrArg (fun M : Matrix _ _ ℂ ↦ M (Sum.inr i) (Sum.inr j)) hX.isHermitian.eq
      simpa [Matrix.conjTranspose_apply, Matrix.toBlocks₂₂] using h
    · have h := hX.dotProduct_mulVec_nonneg (Sum.elim 0 x)
      have heq : star (Sum.elim 0 x) ⬝ᵥ X.mulVec (Sum.elim 0 x) =
          star x ⬝ᵥ X.toBlocks₂₂.mulVec x := by
        simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.toBlocks₂₂]
      rwa [← heq]

private lemma partialTraceRight_eq_smul_of_constraints {B C : Type*}
    [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C] [Nonempty B]
    {J : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ}
    (hJpsd : (CStarMatrix.ofMatrix.symm J).PosSemidef)
    (hcon : ∀ (k : Fin 2) (pq : B × B),
      Matrix.hermTraceInner
        ((basisGen k pq - (((Fintype.card B : ℝ)⁻¹ * (basisGen k pq).trace.re : ℝ) •
          (1 : Matrix B B ℂ))) ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ))
        (CStarMatrix.ofMatrix.symm J) = 0) :
    CStarMatrix.partialTraceRightLinearMap B (B × C) J =
      (((Fintype.card B : ℝ)⁻¹ * (CStarMatrix.trace J).re : ℝ) : ℂ) • 1 := by
  let dB : ℝ := (Fintype.card B : ℝ)
  have hdB_pos : 0 < dB := Nat.cast_pos.mpr Fintype.card_pos
  let c : ℝ := dB⁻¹ * (CStarMatrix.trace J).re
  let Δ : Matrix B B ℂ :=
    CStarMatrix.ofMatrix.symm (CStarMatrix.partialTraceRightLinearMap B (B × C) J) -
      (c : ℂ) • (1 : Matrix B B ℂ)
  have hΔ_herm : Δ.IsHermitian := by
    have hJH : (CStarMatrix.ofMatrix.symm J).IsHermitian := hJpsd.isHermitian
    have hptH : (CStarMatrix.ofMatrix.symm
        (CStarMatrix.partialTraceRightLinearMap B (B × C) J)).IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, CStarMatrix.ofMatrix_symm_apply,
        CStarMatrix.partialTraceRightLinearMap_apply, star_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h0 := congrArg (fun M : Matrix _ _ ℂ ↦ M (i, k) (j, k)) hJH.eq
      simpa [Matrix.conjTranspose_apply] using h0
    have hcsa : IsSelfAdjoint (c : ℂ) := by
      rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]
    exact hptH.sub (Matrix.isHermitian_one.smul hcsa)
  have hΔ_zero : Δ = 0 := by
    refine eq_zero_of_hermTraceInner_basisGen_eq_zero hΔ_herm fun k pq ↦ ?_
    have heq := hcon k pq
    let H : Matrix B B ℂ :=
      basisGen k pq - ((dB⁻¹ * (basisGen k pq).trace.re : ℝ) • (1 : Matrix B B ℂ))
    have h1 := congrArg Complex.re (trace_kronecker_one_mul (CStarMatrix.ofMatrix H) J)
    have hleft : Matrix.hermTraceInner (H ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ))
        (CStarMatrix.ofMatrix.symm J) =
        (CStarMatrix.trace (CStarMatrix.ofMatrix
          (CStarMatrix.ofMatrix.symm (CStarMatrix.ofMatrix H) ⊗ₖ
            (1 : Matrix (B × C) (B × C) ℂ)) * J)).re := by
      rw [Matrix.hermTraceInner_def, CStarMatrix.trace_def]
      rfl
    have htrpt : ((CStarMatrix.ofMatrix.symm
        (CStarMatrix.partialTraceRightLinearMap B (B × C) J)).trace).re =
        (CStarMatrix.trace J).re := by
      have htr := CStarMatrix.trace_partialTraceRightCP B (B × C) J
      rw [← CStarMatrix.toLinearMap_partialTraceRightCP]
      exact congrArg Complex.re htr
    have h1t : Matrix.hermTraceInner (1 : Matrix B B ℂ)
        (CStarMatrix.ofMatrix.symm (CStarMatrix.partialTraceRightLinearMap B (B × C) J)) =
        (CStarMatrix.trace J).re := by
      rw [Matrix.hermTraceInner_def, Matrix.one_mul, htrpt]
    have h2t : Matrix.hermTraceInner (basisGen k pq) (1 : Matrix B B ℂ) =
        (basisGen k pq).trace.re := by
      rw [Matrix.hermTraceInner_def, Matrix.mul_one]
    have hceq : (c : ℂ) • (1 : Matrix B B ℂ) = c • (1 : Matrix B B ℂ) := by
      ext i j; simp [Complex.real_smul]
    have hright : (CStarMatrix.trace (CStarMatrix.ofMatrix H *
        CStarMatrix.partialTraceRightLinearMap B (B × C) J)).re =
        Matrix.hermTraceInner (basisGen k pq) Δ := by
      change Matrix.hermTraceInner H
        (CStarMatrix.ofMatrix.symm (CStarMatrix.partialTraceRightLinearMap B (B × C) J)) =
        Matrix.hermTraceInner (basisGen k pq) Δ
      dsimp only [H, Δ]
      rw [Matrix.hermTraceInner_sub_left, Matrix.hermTraceInner_smul_left,
        Matrix.hermTraceInner_sub_right, hceq, Matrix.hermTraceInner_smul_right, h1t, h2t]
      dsimp only [c]
      ring
    rw [← hright, ← h1, ← hleft]
    exact heq
  exact CStarMatrix.ofMatrix.symm.injective (sub_eq_zero.mp hΔ_zero)

private lemma isHermitian_finset_sum {ι n : Type*} (s : Finset ι) {f : ι → Matrix n n ℂ}
    (hf : ∀ i ∈ s, (f i).IsHermitian) : (∑ i ∈ s, f i).IsHermitian :=
  Finset.sum_induction f Matrix.IsHermitian (fun _ _ ha hb ↦ ha.add hb)
    Matrix.isHermitian_zero hf

private lemma samplingDualContraction_sum {A B C ι : Type*} [Fintype A] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (s : Finset ι)
    (f : ι → CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    samplingDualContraction ρ (∑ i ∈ s, f i) = ∑ i ∈ s, samplingDualContraction ρ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [samplingDualContraction_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, samplingDualContraction_add, ih]

/-- **Slater Strong Duality and Primal Attainment** for the sampling-overhead SDP:
for every VQMC `ρ`, `samplingDualOpt ρ = expSamplingOverhead ρ`, and the infimum in
`expSamplingOverhead ρ` is attained by a pair of channels `N₁, N₂` with `c₁ + c₂ = 2^{ν(ρ)}`. -/
theorem samplingDualOpt_eq_expSamplingOverhead_and_exists_optimal {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : IsVQMC ρ) :
    samplingDualOpt ρ = expSamplingOverhead ρ ∧
      ∃ (c₁ c₂ : ℝ) (N₁ N₂ : QuantumInformation.QuantumChannel B (B × C)),
        0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₁ + c₂ = expSamplingOverhead ρ ∧
        idTensorLinearMap A ((c₁ : ℂ) • N₁.toCP.toLinearMap - (c₂ : ℂ) • N₂.toCP.toLinearMap)
          (partialTraceC A B C ρ) = ρ := by
  classical
  have hρ_den : CStarMatrix.IsDensityMatrix ρ := hρ.isDensityMatrix
  have hρ_sa : IsSelfAdjoint ρ :=
    (CStarMatrix.isSelfAdjoint_iff_isHermitian ρ).mpr
      (CStarMatrix.nonneg_iff_posSemidef.mp hρ_den.nonneg).isHermitian
  have : Nonempty A := ⟨hρ_den.nonempty.some.1⟩
  have : Nonempty B := ⟨hρ_den.nonempty.some.2.1⟩
  have : Nonempty C := ⟨hρ_den.nonempty.some.2.2⟩
  let dB : ℝ := (Fintype.card B : ℝ)
  have hdB_pos : 0 < dB := Nat.cast_pos.mpr Fintype.card_pos
  let tracelessOp (H : Matrix B B ℂ) : Matrix (B × (B × C)) (B × (B × C)) ℂ :=
    (H - (dB⁻¹ * H.trace.re : ℝ) • (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)
  have htraceless_herm (H : Matrix B B ℂ) (hH : H.IsHermitian) :
      (tracelessOp H).IsHermitian := by
    dsimp only [tracelessOp]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    congr 1
    rw [Matrix.conjTranspose_sub, hH.eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp
  let dualContrMat (K : Matrix (A × (B × C)) (A × (B × C)) ℂ) :
      Matrix (B × (B × C)) (B × (B × C)) ℂ :=
    CStarMatrix.ofMatrix.symm (samplingDualContraction ρ (CStarMatrix.ofMatrix K))
  have hdualContrMat_herm (K : Matrix (A × (B × C)) (A × (B × C)) ℂ) (hK : K.IsHermitian) :
      (dualContrMat K).IsHermitian :=
    (CStarMatrix.isSelfAdjoint_iff_isHermitian _).mp
      (isSelfAdjoint_samplingDualContraction hρ_sa
        ((CStarMatrix.isSelfAdjoint_iff_isHermitian (CStarMatrix.ofMatrix K)).mpr hK))
  let P : HermitianSDP (samplingConstraintIndex A B C) (samplingVarIndex B C) :=
    { cost := (dB⁻¹ : ℝ) • (1 : Matrix (samplingVarIndex B C) (samplingVarIndex B C) ℂ)
      constraint := Sum.elim
        (fun ⟨s, k, pq⟩ ↦
          if s = 0 then diagBlock (tracelessOp (basisGen k pq)) 0
          else diagBlock 0 (tracelessOp (basisGen k pq)))
        (fun ⟨k, pq⟩ ↦
          diagBlock (dualContrMat (basisGen k pq)) (-dualContrMat (basisGen k pq)))
      rhs := Sum.elim (fun _ ↦ 0)
        (fun ⟨k, pq⟩ ↦ Matrix.hermTraceInner (basisGen k pq) (CStarMatrix.ofMatrix.symm ρ)) }
  have hP_herm : P.IsHermitian := by
    refine ⟨Matrix.isHermitian_one.smul (IsSelfAdjoint.all dB⁻¹), ?_⟩
    rintro (⟨s, k, pq⟩ | ⟨k, pq⟩)
    · dsimp [P]
      split_ifs
      · exact isHermitian_diagBlock (htraceless_herm _ (basisGen_isHermitian k pq))
          Matrix.isHermitian_zero
      · exact isHermitian_diagBlock Matrix.isHermitian_zero
          (htraceless_herm _ (basisGen_isHermitian k pq))
    · dsimp [P]
      exact isHermitian_diagBlock (hdualContrMat_herm _ (basisGen_isHermitian k pq))
        (hdualContrMat_herm _ (basisGen_isHermitian k pq)).neg
  have h_slater : P.IsStrictlyDualFeasible 0 := by
    rw [HermitianSDP.isStrictlyDualFeasible_iff, HermitianSDP.dualSlack_def]
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero]
    exact Matrix.PosDef.one.smul (inv_pos.mpr hdB_pos)
  have hP_feas_to_primal : ∀ X, P.IsPrimalFeasible X →
      ∃ c₁ c₂, SamplingPrimalFeasible ρ c₁ c₂
          (CStarMatrix.ofMatrix X.toBlocks₁₁) (CStarMatrix.ofMatrix X.toBlocks₂₂) ∧
        P.primalObjective X = c₁ + c₂ := by
    intro X hX
    obtain ⟨hXpsd, hXeq⟩ := hX
    obtain ⟨hX1, hX2⟩ := posSemidef_toBlocks_of_posSemidef hXpsd
    let J₁ := CStarMatrix.ofMatrix X.toBlocks₁₁
    let J₂ := CStarMatrix.ofMatrix X.toBlocks₂₂
    let c₁ : ℝ := dB⁻¹ * (CStarMatrix.trace J₁).re
    let c₂ : ℝ := dB⁻¹ * (CStarMatrix.trace J₂).re
    have hc₁ : 0 ≤ c₁ := mul_nonneg (inv_nonneg.mpr hdB_pos.le)
      (RCLike.nonneg_iff.mp hX1.trace_nonneg).1
    have hc₂ : 0 ≤ c₂ := mul_nonneg (inv_nonneg.mpr hdB_pos.le)
      (RCLike.nonneg_iff.mp hX2.trace_nonneg).1
    have hJ₁ : 0 ≤ J₁ := by rwa [CStarMatrix.nonneg_iff_posSemidef, Equiv.symm_apply_apply]
    have hJ₂ : 0 ≤ J₂ := by rwa [CStarMatrix.nonneg_iff_posSemidef, Equiv.symm_apply_apply]
    have hpt₁ : CStarMatrix.partialTraceRightLinearMap B (B × C) J₁ = (c₁ : ℂ) • 1 := by
      refine partialTraceRight_eq_smul_of_constraints
        (by simpa [J₁] using hX1) fun k pq ↦ ?_
      have heq := hXeq (Sum.inl (0, k, pq))
      dsimp [P] at heq
      rw [hermTraceInner_diagBlock, Matrix.hermTraceInner_zero_left, add_zero] at heq
      exact heq
    have hpt₂ : CStarMatrix.partialTraceRightLinearMap B (B × C) J₂ = (c₂ : ℂ) • 1 := by
      refine partialTraceRight_eq_smul_of_constraints
        (by simpa [J₂] using hX2) fun k pq ↦ ?_
      have heq := hXeq (Sum.inl (1, k, pq))
      dsimp [P] at heq
      rw [hermTraceInner_diagBlock, Matrix.hermTraceInner_zero_left, zero_add] at heq
      exact heq
    have hact : samplingChoiAction ρ (J₁ - J₂) = ρ := by
      have hact_sa : IsSelfAdjoint (samplingChoiAction ρ (J₁ - J₂)) := by
        have hJ_sa : IsSelfAdjoint (J₁ - J₂) :=
          ((CStarMatrix.isSelfAdjoint_iff_isHermitian _).mpr hX1.isHermitian).sub
            ((CStarMatrix.isSelfAdjoint_iff_isHermitian _).mpr hX2.isHermitian)
        let M : CStarMatrix B B ℂ →ₗ[ℂ] CStarMatrix (B × C) (B × C) ℂ :=
          (CStarMatrix.choiEquiv (n := B) (A := CStarMatrix (B × C) (B × C) ℂ)).symm
            (CStarMatrix.blockNonUnitalStarAlgEquiv.symm (J₁ - J₂))
        have hchoi : CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix M) =
            J₁ - J₂ := by
          have h1 : CStarMatrix.choiMatrix M = CStarMatrix.blockNonUnitalStarAlgEquiv.symm
              (J₁ - J₂) :=
            (CStarMatrix.choiEquiv (n := B) (A := CStarMatrix (B × C) (B × C) ℂ)).apply_symm_apply _
          rw [h1]; exact CStarMatrix.blockNonUnitalStarAlgEquiv.apply_symm_apply _
        have hM_hp : QuantumInformation.IsHermitianPreserving M := by
          rw [QuantumInformation.isHermitianPreserving_iff_choiMatrix, hchoi]; exact hJ_sa
        rw [← hchoi, ← idTensorLinearMap_partialTraceC_eq_samplingChoiAction]
        refine (isHermitianPreserving_idTensorLinearMap A hM_hp).map_isSelfAdjoint ?_
        rw [isSelfAdjoint_iff, CStarMatrix.star_eq_conjTranspose, partialTraceC_conjTranspose,
          ← CStarMatrix.star_eq_conjTranspose, hρ_sa.star_eq]
      let Δact : Matrix (A × (B × C)) (A × (B × C)) ℂ :=
        CStarMatrix.ofMatrix.symm (samplingChoiAction ρ (J₁ - J₂) - ρ)
      have hΔact_herm : Δact.IsHermitian :=
        (CStarMatrix.isSelfAdjoint_iff_isHermitian _).mp (hact_sa.sub hρ_sa)
      have hΔact_zero : Δact = 0 := by
        refine eq_zero_of_hermTraceInner_basisGen_eq_zero hΔact_herm fun k pq ↦ ?_
        have heq := hXeq (Sum.inr (k, pq))
        dsimp [P] at heq
        rw [hermTraceInner_diagBlock, Matrix.hermTraceInner_neg_left, ← sub_eq_add_neg] at heq
        have htr : Matrix.hermTraceInner (dualContrMat (basisGen k pq)) X.toBlocks₁₁ -
            Matrix.hermTraceInner (dualContrMat (basisGen k pq)) X.toBlocks₂₂ =
            Matrix.hermTraceInner (basisGen k pq)
              (CStarMatrix.ofMatrix.symm (samplingChoiAction ρ (J₁ - J₂))) := by
          rw [← Matrix.hermTraceInner_sub_right]
          have h1 := congrArg Complex.re
            (trace_mul_samplingChoiAction ρ (CStarMatrix.ofMatrix (basisGen k pq)) (J₁ - J₂))
          have hm1 : CStarMatrix.ofMatrix.symm (CStarMatrix.ofMatrix (basisGen k pq) *
              samplingChoiAction ρ (J₁ - J₂)) =
              basisGen k pq * CStarMatrix.ofMatrix.symm (samplingChoiAction ρ (J₁ - J₂)) := rfl
          have hm2 : CStarMatrix.ofMatrix.symm
              (samplingDualContraction ρ (CStarMatrix.ofMatrix (basisGen k pq)) * (J₁ - J₂)) =
              dualContrMat (basisGen k pq) * (X.toBlocks₁₁ - X.toBlocks₂₂) := rfl
          rw [CStarMatrix.trace_def, CStarMatrix.trace_def, hm1, hm2] at h1
          change _ = ((basisGen k pq * CStarMatrix.ofMatrix.symm
            (samplingChoiAction ρ (J₁ - J₂))).trace).re
          rw [h1]
          rfl
        rw [htr] at heq
        change Matrix.hermTraceInner (basisGen k pq)
          (CStarMatrix.ofMatrix.symm (samplingChoiAction ρ (J₁ - J₂)) -
            CStarMatrix.ofMatrix.symm ρ) = 0
        rw [Matrix.hermTraceInner_sub_right, heq, sub_self]
      exact CStarMatrix.ofMatrix.symm.injective (sub_eq_zero.mp hΔact_zero)
    have hobj : P.primalObjective X = c₁ + c₂ := by
      rw [HermitianSDP.primalObjective_def]
      dsimp [P]
      rw [Matrix.hermTraceInner_smul_left, Matrix.hermTraceInner_def, Matrix.one_mul,
        trace_varBlocks, Complex.add_re]
      change dB⁻¹ * ((CStarMatrix.trace J₁).re + (CStarMatrix.trace J₂).re) = c₁ + c₂
      dsimp [c₁, c₂]; ring
    exact ⟨c₁, c₂, (samplingPrimalFeasible_iff ρ c₁ c₂ J₁ J₂).mpr
      ⟨hc₁, hc₂, hJ₁, hJ₂, hpt₁, hpt₂, hact⟩, hobj⟩
  have h_primal_to_P_feas : ∀ c₁ c₂ J₁ J₂, SamplingPrimalFeasible ρ c₁ c₂ J₁ J₂ →
      P.IsPrimalFeasible (diagBlock (CStarMatrix.ofMatrix.symm J₁) (CStarMatrix.ofMatrix.symm J₂)) ∧
        P.primalObjective
          (diagBlock (CStarMatrix.ofMatrix.symm J₁) (CStarMatrix.ofMatrix.symm J₂)) = c₁ + c₂ := by
    intro c₁ c₂ J₁ J₂ hfeas
    obtain ⟨hc₁, hc₂, hJ₁, hJ₂, hpt₁, hpt₂, hact⟩ :=
      (samplingPrimalFeasible_iff ρ c₁ c₂ J₁ J₂).mp hfeas
    have hpsd₁ : (CStarMatrix.ofMatrix.symm J₁).PosSemidef :=
      CStarMatrix.nonneg_iff_posSemidef.mp hJ₁
    have hpsd₂ : (CStarMatrix.ofMatrix.symm J₂).PosSemidef :=
      CStarMatrix.nonneg_iff_posSemidef.mp hJ₂
    have htr₁ : (CStarMatrix.trace J₁).re = dB * c₁ := by
      have h0 := CStarMatrix.trace_partialTraceRightCP B (B × C) J₁
      change CStarMatrix.trace
        ((CStarMatrix.partialTraceRightCP B (B × C)).toLinearMap J₁) = _ at h0
      rw [CStarMatrix.toLinearMap_partialTraceRightCP, hpt₁, CStarMatrix.trace_smul,
        smul_eq_mul] at h0
      have htr1 : CStarMatrix.trace (1 : CStarMatrix B B ℂ) = (Fintype.card B : ℂ) := by
        change Matrix.trace (1 : Matrix B B ℂ) = _; simp
      rw [htr1] at h0
      simpa [dB, mul_comm] using congrArg Complex.re h0.symm
    have htr₂ : (CStarMatrix.trace J₂).re = dB * c₂ := by
      have h0 := CStarMatrix.trace_partialTraceRightCP B (B × C) J₂
      change CStarMatrix.trace
        ((CStarMatrix.partialTraceRightCP B (B × C)).toLinearMap J₂) = _ at h0
      rw [CStarMatrix.toLinearMap_partialTraceRightCP, hpt₂, CStarMatrix.trace_smul,
        smul_eq_mul] at h0
      have htr1 : CStarMatrix.trace (1 : CStarMatrix B B ℂ) = (Fintype.card B : ℂ) := by
        change Matrix.trace (1 : Matrix B B ℂ) = _; simp
      rw [htr1] at h0
      simpa [dB, mul_comm] using congrArg Complex.re h0.symm
    let X := diagBlock (CStarMatrix.ofMatrix.symm J₁) (CStarMatrix.ofMatrix.symm J₂)
    have hXpsd : X.PosSemidef := posSemidef_diagBlock hpsd₁ hpsd₂
    have htraceless_inner : ∀ {c : ℝ} {J : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ}
        (hpt : CStarMatrix.partialTraceRightLinearMap B (B × C) J = (c : ℂ) • 1)
        (k : Fin 2) (pq : B × B),
        Matrix.hermTraceInner (tracelessOp (basisGen k pq)) (CStarMatrix.ofMatrix.symm J) = 0 := by
      intro c J hpt k pq
      have h1 := congrArg Complex.re (trace_kronecker_one_mul
        (CStarMatrix.ofMatrix (basisGen k pq -
          (dB⁻¹ * (basisGen k pq).trace.re : ℝ) • (1 : Matrix B B ℂ))) J)
      rw [hpt] at h1
      have hL : Matrix.hermTraceInner (tracelessOp (basisGen k pq))
          (CStarMatrix.ofMatrix.symm J) =
          (CStarMatrix.trace (CStarMatrix.ofMatrix
            (CStarMatrix.ofMatrix.symm (CStarMatrix.ofMatrix (basisGen k pq -
              (dB⁻¹ * (basisGen k pq).trace.re : ℝ) • (1 : Matrix B B ℂ))) ⊗ₖ
              (1 : Matrix (B × C) (B × C) ℂ)) * J)).re := by
        rw [Matrix.hermTraceInner_def, CStarMatrix.trace_def]; rfl
      rw [hL, h1]
      change Matrix.hermTraceInner (basisGen k pq -
          (dB⁻¹ * (basisGen k pq).trace.re : ℝ) • (1 : Matrix B B ℂ))
        ((c : ℂ) • (1 : Matrix B B ℂ)) = 0
      rw [Matrix.hermTraceInner_sub_left, Matrix.hermTraceInner_smul_left]
      have hceq : (c : ℂ) • (1 : Matrix B B ℂ) = c • (1 : Matrix B B ℂ) := by
        ext i j; simp [Complex.real_smul]
      rw [hceq, Matrix.hermTraceInner_smul_right, Matrix.hermTraceInner_smul_right,
        Matrix.hermTraceInner_def, Matrix.hermTraceInner_def, Matrix.mul_one,
        Matrix.one_mul, Matrix.trace_one, Complex.natCast_re]
      change c * (basisGen k pq).trace.re - dB⁻¹ * (basisGen k pq).trace.re * (c * dB) = 0
      field_simp [hdB_pos.ne']; ring
    have hXeq : ∀ l : samplingConstraintIndex A B C,
        Matrix.hermTraceInner (P.constraint l) X = P.rhs l := by
      rintro (⟨s, k, pq⟩ | ⟨k, pq⟩)
      · by_cases hs : s = 0
        · subst hs; dsimp [P, X]
          rw [hermTraceInner_diagBlock, Matrix.hermTraceInner_zero_left, add_zero]
          exact htraceless_inner hpt₁ k pq
        · have hs1 : s = 1 := Fin.ext (by omega)
          subst hs1; dsimp [P, X]
          rw [hermTraceInner_diagBlock, Matrix.hermTraceInner_zero_left, zero_add]
          exact htraceless_inner hpt₂ k pq
      · dsimp [P, X]
        rw [hermTraceInner_diagBlock, Matrix.hermTraceInner_neg_left, ← sub_eq_add_neg]
        change Matrix.hermTraceInner (dualContrMat (basisGen k pq))
            (CStarMatrix.ofMatrix.symm J₁) -
            Matrix.hermTraceInner (dualContrMat (basisGen k pq))
              (CStarMatrix.ofMatrix.symm J₂) =
            Matrix.hermTraceInner (basisGen k pq) (CStarMatrix.ofMatrix.symm ρ)
        rw [← Matrix.hermTraceInner_sub_right]
        have h1 := congrArg Complex.re
          (trace_mul_samplingChoiAction ρ (CStarMatrix.ofMatrix (basisGen k pq)) (J₁ - J₂))
        rw [hact] at h1
        have hm1 : CStarMatrix.ofMatrix.symm (CStarMatrix.ofMatrix (basisGen k pq) * ρ) =
            basisGen k pq * CStarMatrix.ofMatrix.symm ρ := rfl
        have hm2 : CStarMatrix.ofMatrix.symm
            (samplingDualContraction ρ (CStarMatrix.ofMatrix (basisGen k pq)) * (J₁ - J₂)) =
            dualContrMat (basisGen k pq) *
              (CStarMatrix.ofMatrix.symm J₁ - CStarMatrix.ofMatrix.symm J₂) := rfl
        rw [CStarMatrix.trace_def, CStarMatrix.trace_def, hm1, hm2] at h1
        exact h1.symm
    have hobj : P.primalObjective X = c₁ + c₂ := by
      rw [HermitianSDP.primalObjective_def]
      dsimp [P, X]
      rw [Matrix.hermTraceInner_smul_left, Matrix.hermTraceInner_def, Matrix.one_mul,
        trace_varBlocks, Complex.add_re]
      change dB⁻¹ * ((CStarMatrix.trace J₁).re + (CStarMatrix.trace J₂).re) = c₁ + c₂
      rw [htr₁, htr₂]; field_simp [hdB_pos.ne']
    exact ⟨⟨hXpsd, hXeq⟩, hobj⟩
  obtain ⟨r₀, hr₀⟩ := qpdOverheadSet_nonempty_of_isVQMC hρ
  obtain ⟨c₁₀, c₂₀, J₁₀, J₂₀, hfeas₀, _⟩ := (samplingPrimal_iff_qpd hρ_den r₀).mp hr₀
  obtain ⟨hPfeas₀, _⟩ := h_primal_to_P_feas c₁₀ c₂₀ J₁₀ J₂₀ hfeas₀
  obtain ⟨hSlater_eq, X_opt, hX_opt_feas, hX_opt_val⟩ :=
    HermitianSDP.dualValue_eq_primalValue_of_slater hP_herm hPfeas₀ h_slater
  obtain ⟨c₁opt, c₂opt, hfeas_opt, hobj_opt⟩ := hP_feas_to_primal X_opt hX_opt_feas
  have hP_val_eq : P.primalValue = expSamplingOverhead ρ := by
    have hset : P.primalObjectiveSet = qpdOverheadSet ρ := by
      ext r; constructor
      · rintro ⟨X, hX, rfl⟩
        obtain ⟨c₁, c₂, hfeas, hobj⟩ := hP_feas_to_primal X hX
        exact (samplingPrimal_iff_qpd hρ_den _).mpr ⟨c₁, c₂, _, _, hfeas, hobj⟩
      · intro hr
        obtain ⟨c₁, c₂, J₁, J₂, hfeas, rfl⟩ := (samplingPrimal_iff_qpd hρ_den r).mp hr
        obtain ⟨hX, hobj⟩ := h_primal_to_P_feas c₁ c₂ J₁ J₂ hfeas
        exact ⟨_, hX, hobj⟩
    rw [HermitianSDP.primalValue_def, expSamplingOverhead_def, hset]
  have hDual_le : P.dualValue ≤ samplingDualOpt ρ := by
    have hne_dual : P.dualObjectiveSet.Nonempty :=
      ⟨P.dualObjective 0, 0, h_slater.posSemidef, rfl⟩
    rw [HermitianSDP.dualValue_def, samplingDualOpt_def]
    refine csSup_le hne_dual ?_
    rintro v ⟨y, hy, rfl⟩
    change P.IsDualFeasible y at hy
    rw [HermitianSDP.isDualFeasible_iff, HermitianSDP.dualSlack_def] at hy
    let M0 : Matrix B B ℂ := ∑ k : Fin 2, ∑ pq : B × B,
      y (Sum.inl (0, k, pq)) • (basisGen k pq - (dB⁻¹ * (basisGen k pq).trace.re : ℝ) • 1)
    let N0 : Matrix B B ℂ := ∑ k : Fin 2, ∑ pq : B × B,
      y (Sum.inl (1, k, pq)) • (basisGen k pq - (dB⁻¹ * (basisGen k pq).trace.re : ℝ) • 1)
    let K0 : Matrix (A × (B × C)) (A × (B × C)) ℂ :=
      ∑ k : Fin 2, ∑ pq : (A × (B × C)) × (A × (B × C)), y (Sum.inr (k, pq)) • basisGen k pq
    let M : CStarMatrix B B ℂ := CStarMatrix.ofMatrix ((dB⁻¹ : ℝ) • (1 : Matrix B B ℂ) - M0)
    let N : CStarMatrix B B ℂ := CStarMatrix.ofMatrix ((dB⁻¹ : ℝ) • (1 : Matrix B B ℂ) - N0)
    let K : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ := CStarMatrix.ofMatrix K0
    have hM_herm : M0.IsHermitian :=
      isHermitian_finset_sum _ fun k _ ↦ isHermitian_finset_sum _ fun pq _ ↦
        ((basisGen_isHermitian k pq).sub (Matrix.isHermitian_one.smul
          (IsSelfAdjoint.all _))).smul (IsSelfAdjoint.all _)
    have hN_herm : N0.IsHermitian :=
      isHermitian_finset_sum _ fun k _ ↦ isHermitian_finset_sum _ fun pq _ ↦
        ((basisGen_isHermitian k pq).sub (Matrix.isHermitian_one.smul
          (IsSelfAdjoint.all _))).smul (IsSelfAdjoint.all _)
    have hK_herm : K0.IsHermitian :=
      isHermitian_finset_sum _ fun k _ ↦ isHermitian_finset_sum _ fun pq _ ↦
        (basisGen_isHermitian k pq).smul (IsSelfAdjoint.all _)
    have hterm_tr (k : Fin 2) (pq : B × B) :
        (basisGen k pq - (dB⁻¹ * (basisGen k pq).trace.re : ℝ) • (1 : Matrix B B ℂ)).trace = 0 := by
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Complex.real_smul]
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, Complex.zero_re]
        change (basisGen k pq).trace.re - dB⁻¹ * (basisGen k pq).trace.re * dB = 0
        field_simp [hdB_pos.ne']; ring
      · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.natCast_re, Complex.natCast_im, mul_zero, zero_mul, add_zero, Complex.zero_im]
        have h1 : star (basisGen k pq).trace = (basisGen k pq).trace := by
          simpa [Matrix.trace_conjTranspose] using congrArg Matrix.trace (basisGen_isHermitian k pq)
        rw [sub_zero]
        exact (Complex.im_eq_zero_iff_isSelfAdjoint _).mpr h1
    have hM0_tr : M0.trace = 0 := by
      simp only [M0, Matrix.trace_sum, Matrix.trace_smul, hterm_tr, smul_zero,
        Finset.sum_const_zero]
    have hN0_tr : N0.trace = 0 := by
      simp only [N0, Matrix.trace_sum, Matrix.trace_smul, hterm_tr, smul_zero,
        Finset.sum_const_zero]
    have htrM : (CStarMatrix.trace M).re ≤ 1 := by
      change ((dB⁻¹ : ℝ) • (1 : Matrix B B ℂ) - M0).trace.re ≤ 1
      rw [Matrix.trace_sub, hM0_tr, sub_zero, Matrix.trace_smul, Matrix.trace_one,
        Complex.real_smul, Complex.re_ofReal_mul, Complex.natCast_re]
      change dB⁻¹ * dB ≤ 1
      rw [inv_mul_cancel₀ hdB_pos.ne']
    have htrN : (CStarMatrix.trace N).re ≤ 1 := by
      change ((dB⁻¹ : ℝ) • (1 : Matrix B B ℂ) - N0).trace.re ≤ 1
      rw [Matrix.trace_sub, hN0_tr, sub_zero, Matrix.trace_smul, Matrix.trace_one,
        Complex.real_smul, Complex.re_ofReal_mul, Complex.natCast_re]
      change dB⁻¹ * dB ≤ 1
      rw [inv_mul_cancel₀ hdB_pos.ne']
    have hsum_split :
        (∑ l : samplingConstraintIndex A B C, y l • P.constraint l) =
          diagBlock (M0 ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ) + dualContrMat K0)
            (N0 ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ) - dualContrMat K0) := by
      rw [Fintype.sum_sum_type]
      have hL : (∑ x : Fin 2 × Fin 2 × B × B, y (Sum.inl x) • P.constraint (Sum.inl x)) =
          diagBlock (M0 ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ))
            (N0 ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) := by
        rw [Fintype.sum_prod_type, Fin.sum_univ_two]
        have hL0 : (∑ x : Fin 2 × B × B, y (Sum.inl (0, x)) • P.constraint (Sum.inl (0, x))) =
            diagBlock (M0 ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) 0 := by
          dsimp [P]
          simp only [diagBlock, Matrix.fromBlocks_smul, smul_zero]
          rw [Fintype.sum_prod_type]
          ext i j
          rcases i with i | i <;> rcases j with j | j <;>
            simp [M0, tracelessOp, Matrix.sum_apply, Finset.sum_mul, add_mul, mul_assoc]
        have hL1 : (∑ x : Fin 2 × B × B, y (Sum.inl (1, x)) • P.constraint (Sum.inl (1, x))) =
            diagBlock 0 (N0 ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) := by
          dsimp [P]
          simp only [diagBlock, Matrix.fromBlocks_smul, smul_zero]
          rw [Fintype.sum_prod_type]
          ext i j
          rcases i with i | i <;> rcases j with j | j <;>
            simp [N0, tracelessOp, Matrix.sum_apply, Finset.sum_mul, add_mul, mul_assoc]
        simp only [hL0, hL1, diagBlock, Matrix.fromBlocks_add, add_zero, zero_add]
      have hK_cstar : K = ∑ k : Fin 2, ∑ pq : (A × (B × C)) × (A × (B × C)),
          ((y (Sum.inr (k, pq)) : ℝ) : ℂ) • CStarMatrix.ofMatrix (basisGen k pq) := by
        ext i j
        simp [K, K0, Matrix.sum_apply, CStarMatrix.sum_apply, Complex.real_smul]
      have hdc_K0 : dualContrMat K0 = ∑ k : Fin 2, ∑ pq : (A × (B × C)) × (A × (B × C)),
          y (Sum.inr (k, pq)) • dualContrMat (basisGen k pq) := by
        have h1 : samplingDualContraction ρ K = ∑ k : Fin 2, ∑ pq : (A × (B × C)) × (A × (B × C)),
            ((y (Sum.inr (k, pq)) : ℝ) : ℂ) •
              samplingDualContraction ρ (CStarMatrix.ofMatrix (basisGen k pq)) := by
          rw [hK_cstar, samplingDualContraction_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [samplingDualContraction_sum]
          exact Finset.sum_congr rfl fun pq _ ↦ samplingDualContraction_smul _ _ _
        ext i j
        have he := congrArg (fun X : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ ↦ X i j) h1
        simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul] at he
        simp only [dualContrMat, CStarMatrix.ofMatrix_symm_apply, Matrix.sum_apply,
          Matrix.smul_apply, Complex.real_smul]
        exact he
      have hR : (∑ x : Fin 2 × (A × (B × C)) × (A × (B × C)),
            y (Sum.inr x) • P.constraint (Sum.inr x)) =
          diagBlock (dualContrMat K0) (-dualContrMat K0) := by
        dsimp [P]
        rw [Fintype.sum_prod_type, hdc_K0]
        ext i j
        rcases i with i | i <;> rcases j with j | j <;>
          simp [diagBlock, Matrix.sum_apply, Complex.real_smul, Finset.sum_neg_distrib]
      simp only [hL, hR, diagBlock, Matrix.fromBlocks_add, add_zero, sub_eq_add_neg]
    have hslack_eq : P.dualSlack y =
        diagBlock (CStarMatrix.ofMatrix.symm
            (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm M ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) -
              samplingDualContraction ρ K))
          (CStarMatrix.ofMatrix.symm
            (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm N ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) +
              samplingDualContraction ρ K)) := by
      rw [HermitianSDP.dualSlack_def, hsum_split]
      dsimp [P, diagBlock]
      ext i j
      rcases i with i | i <;> rcases j with j | j
      · by_cases h1 : i.1 = j.1 <;> by_cases h2 : i.2 = j.2 <;>
          simp [M, K, dualContrMat, Matrix.one_apply, Prod.ext_iff, h1, h2] <;> ring
      · simp
      · simp
      · by_cases h1 : i.1 = j.1 <;> by_cases h2 : i.2 = j.2 <;>
          simp [N, K, dualContrMat, Matrix.one_apply, Prod.ext_iff, h1, h2] <;> ring
    change (P.dualSlack y).PosSemidef at hy
    rw [hslack_eq] at hy
    obtain ⟨hposM_mat, hposN_mat⟩ := posSemidef_toBlocks_of_posSemidef hy
    have hposM : 0 ≤ CStarMatrix.ofMatrix
        (CStarMatrix.ofMatrix.symm M ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) -
        samplingDualContraction ρ K := by
      rw [CStarMatrix.nonneg_iff_posSemidef]
      exact hposM_mat
    have hposN : 0 ≤ CStarMatrix.ofMatrix
        (CStarMatrix.ofMatrix.symm N ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) +
        samplingDualContraction ρ K := by
      rw [CStarMatrix.nonneg_iff_posSemidef]
      exact hposN_mat
    have hd_feas : SamplingDualFeasible ρ K M N :=
      (samplingDualFeasible_iff ρ K M N).mpr
        ⟨(CStarMatrix.isSelfAdjoint_iff_isHermitian _).mpr hK_herm,
         (CStarMatrix.isSelfAdjoint_iff_isHermitian _).mpr
           ((Matrix.isHermitian_one.smul (IsSelfAdjoint.all dB⁻¹)).sub hM_herm),
         (CStarMatrix.isSelfAdjoint_iff_isHermitian _).mpr
           ((Matrix.isHermitian_one.smul (IsSelfAdjoint.all dB⁻¹)).sub hN_herm),
         htrM, htrN, hposM, hposN⟩
    have hobj_eq : P.dualObjective y = (CStarMatrix.trace (K * ρ)).re := by
      rw [HermitianSDP.dualObjective_def, Fintype.sum_sum_type]
      dsimp [P]
      simp only [zero_mul, Finset.sum_const_zero, zero_add]
      rw [Fintype.sum_prod_type]
      have hmulK : CStarMatrix.ofMatrix.symm (K * ρ) = K0 * CStarMatrix.ofMatrix.symm ρ := rfl
      rw [CStarMatrix.trace_def, hmulK]
      simp only [K0, Matrix.hermTraceInner_def, Matrix.sum_mul, Matrix.trace_sum,
        Complex.re_sum, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
        Complex.re_ofReal_mul]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun pq _ ↦ mul_comm _ _
    refine le_csSup ?_ ((mem_samplingDualObjectiveSet_iff _ _).mpr
        ⟨K, M, N, hd_feas, hobj_eq⟩)
    refine ⟨c₁₀ + c₂₀, fun v hv ↦ ?_⟩
    rw [mem_samplingDualObjectiveSet_iff] at hv
    rcases hv with ⟨K', M', N', hd', rfl⟩
    exact samplingSDP_weak_duality hfeas₀ hd'
  have hDual_ge : samplingDualOpt ρ ≤ expSamplingOverhead ρ := by
    rw [samplingDualOpt_def]
    have hne : (samplingDualObjectiveSet ρ).Nonempty := by
      refine ⟨0, ?_⟩
      rw [mem_samplingDualObjectiveSet_iff]
      refine ⟨0, 0, 0, (samplingDualFeasible_iff ρ 0 0 0).mpr ?_, by simp⟩
      have hzk : CStarMatrix.ofMatrix
          (CStarMatrix.ofMatrix.symm (0 : CStarMatrix B B ℂ) ⊗ₖ
            (1 : Matrix (B × C) (B × C) ℂ)) = 0 := by
        ext ⟨b, bc⟩ ⟨b', bc'⟩; simp
      exact ⟨by simp, by simp, by simp, by simp, by simp,
        by simp [samplingDualContraction_zero, hzk],
        by simp [samplingDualContraction_zero, hzk]⟩
    refine csSup_le hne ?_
    intro v hv
    rw [mem_samplingDualObjectiveSet_iff] at hv
    rcases hv with ⟨K, M, N, hd, rfl⟩
    exact re_trace_le_expSamplingOverhead_of_dualFeasible hρ hd
  have hstrong : samplingDualOpt ρ = expSamplingOverhead ρ := by linarith
  have hmem_opt : c₁opt + c₂opt ∈ qpdOverheadSet ρ :=
    (samplingPrimal_iff_qpd hρ_den (c₁opt + c₂opt)).mpr
      ⟨c₁opt, c₂opt, CStarMatrix.ofMatrix X_opt.toBlocks₁₁,
        CStarMatrix.ofMatrix X_opt.toBlocks₂₂, hfeas_opt, rfl⟩
  rw [mem_qpdOverheadSet_iff] at hmem_opt
  obtain ⟨c₁', c₂', N₁', N₂', hc₁', hc₂', hsum', hrec'⟩ := hmem_opt
  refine ⟨hstrong, c₁', c₂', N₁', N₂', hc₁', hc₂', ?_, hrec'⟩
  linarith

theorem samplingDualOpt_eq_expSamplingOverhead {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : IsVQMC ρ) :
    samplingDualOpt ρ = expSamplingOverhead ρ :=
  (samplingDualOpt_eq_expSamplingOverhead_and_exists_optimal hρ).1

theorem exists_optimal_qpd_of_isVQMC {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : IsVQMC ρ) :
    ∃ (c₁ c₂ : ℝ) (N₁ N₂ : QuantumInformation.QuantumChannel B (B × C)),
      0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₁ + c₂ = expSamplingOverhead ρ ∧
      idTensorLinearMap A ((c₁ : ℂ) • N₁.toCP.toLinearMap - (c₂ : ℂ) • N₂.toCP.toLinearMap)
        (partialTraceC A B C ρ) = ρ :=
  (samplingDualOpt_eq_expSamplingOverhead_and_exists_optimal hρ).2

/-- Zero-overhead characterization (`main.tex:553`): for a VQMC `ρ`, `ν(ρ) = 0 ↔ IsQMC ρ`. -/
theorem samplingOverhead_eq_zero_iff_isQMC {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : IsVQMC ρ) :
    samplingOverhead ρ = 0 ↔ IsQMC ρ := by
  constructor
  · intro h0
    have hexp : expSamplingOverhead ρ = 1 := by
      rw [← two_rpow_samplingOverhead hρ, h0, Real.rpow_zero]
    obtain ⟨c₁, c₂, N₁, N₂, hc₁, hc₂, hsum, hrec⟩ := exists_optimal_qpd_of_isVQMC hρ
    rw [hexp] at hsum
    have htr_diff : c₁ - c₂ = 1 := by
      have h1 := isTracePreserving_idTensorLinearMap N₁.isTracePreserving (partialTraceC A B C ρ)
      have h2 := isTracePreserving_idTensorLinearMap N₂.isTracePreserving (partialTraceC A B C ρ)
      rw [trace_partialTraceC, hρ.isDensityMatrix.trace_eq_one] at h1 h2
      have htr := congrArg CStarMatrix.trace hrec
      rw [hρ.isDensityMatrix.trace_eq_one, idTensorLinearMap_sub, idTensorLinearMap_smul,
        idTensorLinearMap_smul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        CStarMatrix.trace_sub, CStarMatrix.trace_smul, CStarMatrix.trace_smul, smul_eq_mul,
        smul_eq_mul, h1, h2, mul_one, mul_one, ← Complex.ofReal_sub] at htr
      exact Complex.ofReal_inj.mp htr
    have hc1_eq : c₁ = 1 := by linarith
    have hc2_eq : c₂ = 0 := by linarith
    subst hc1_eq; subst hc2_eq
    refine (isQMC_iff ρ).mpr ⟨(CStarMatrix.isDensityMatrix_iff ρ).mp hρ.isDensityMatrix, N₁, ?_⟩
    change ((QuantumInformation.QuantumChannel.id A).kronecker N₁).toCP.toLinearMap
        (partialTraceC A B C ρ) = ρ
    rw [← idTensorLinearMap_kronecker_channel]
    simp only [Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, sub_zero] at hrec
    exact hrec
  · intro hqmc
    obtain ⟨_, R, hR⟩ := (isQMC_iff ρ).mp hqmc
    have hmem : (1 : ℝ) ∈ qpdOverheadSet ρ := by
      rw [mem_qpdOverheadSet_iff]
      refine ⟨1, 0, R, R, zero_le_one, le_rfl, (add_zero 1).symm, ?_⟩
      simp only [Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, sub_zero,
        idTensorLinearMap_kronecker_channel]
      exact hR
    have hexp_le : expSamplingOverhead ρ ≤ 1 := by
      rw [expSamplingOverhead_def]
      exact csInf_le (bddBelow_qpdOverheadSet hρ.isDensityMatrix) hmem
    have hexp_eq : expSamplingOverhead ρ = 1 :=
      le_antisymm hexp_le (one_le_expSamplingOverhead hρ)
    rw [samplingOverhead_def, hexp_eq, Real.logb_one]

end StrongDuality

end Papers.arxiv_2312_02031
