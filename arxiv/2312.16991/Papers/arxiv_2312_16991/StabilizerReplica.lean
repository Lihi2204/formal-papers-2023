module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanchen Zhao, Dong E. Liu, "Extracting
   Error Thresholds through the Framework of Approximate Quantum Error Correction Condition",
   arXiv:2312.16991 (v1), https://arxiv.org/abs/2312.16991, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.043258. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_16991/README.md.
-/

public import Papers.arxiv_2312_16991.StabilizerWeyl

import Papers.arxiv_2312_16991.RecoveryBounds
import PaperLib.InformationTheory.Quantum.ArakiLiebBhattacharyya
import PaperLib.InformationTheory.QuantumEntropy.DataProcessing
import PaperLib.InformationTheory.QuantumEntropy.StrongSubadditivity
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Stabilizer Replica Traces and Coset Partition Functions

Formalizes the entropy-difference identity for general `QECSystem`s and the coset partition
functions and integer replica power traces for prime-dimension `n`-qudit stabilizer codes under
stochastic Weyl noise:

1. **Entropy-difference identity**: for any `QECSystem`, `S(Λ) = S(ρ_E) + log K` and
   `S(Λ + B ‖ Λ) = S(Λ) - S(Λ + B)`.
2. **Coset partition functions and integer replica traces**: defines the stabilizer coset
   partition function `partitionZ`, the canonical logical-coset partition function
   `partitionZLogical` on `LogicalSpace S.M`, and the syndrome-coset probability `syndromeProbZ`,
   and proves exact integer replica trace formulas for `Tr(Λ^R)` and `Tr((Λ + B)^R)` valid for
   all primes `d ≥ 2` (including `d = 2`).

Carlson analytic continuation and the `R → 1` replica limit are formalized downstream in
`StabilizerReplicaCarlson`. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_16991.QECSystem.aqecLambdaMatrix_vonNeumannEntropy`,
  `Papers.arxiv_2312_16991.QECSystem.aqecRelativeEntropy_eq_vonNeumannEntropy_sub`
- `Papers.arxiv_2312_16991.StabilizerQECSystem.partitionZ`,
  `Papers.arxiv_2312_16991.StabilizerQECSystem.partitionZLogical`,
  `Papers.arxiv_2312_16991.StabilizerQECSystem.syndromeProbZ`,
  `Papers.arxiv_2312_16991.StabilizerQECSystem.trace_aqecLambdaMatrix_pow`,
  `Papers.arxiv_2312_16991.StabilizerQECSystem.trace_aqecTotalMatrix_pow`

## Source correspondence

Corresponds to Yuanchen Zhao and Dong E. Liu, *"Extracting Error Thresholds through the Framework
of Approximate Quantum Error Correction Condition"*, `arXiv:2312.16991v1`, Supplemental
Information Secs. SII.B and SII.D (Eqs. S33–S45, S57).
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2312_16991

/-! ### Section 1: Entropy-Difference Identity for General `QECSystem` -/

namespace QECSystem

private lemma aqecLambdaMatrix_eq_envState_transpose_kronecker (S : QECSystem) :
    S.aqecLambdaMatrix =
      S.envStateᵀ ⊗ₖ ((S.codeDim : ℝ)⁻¹ • (1 : Matrix S.CodeIdx S.CodeIdx ℂ)) := by
  ext ⟨u, q₁⟩ ⟨v, q₂⟩
  rw [S.aqecLambdaMatrix_apply, Matrix.kronecker_apply, Matrix.transpose_apply, S.envState_apply,
    Matrix.smul_apply, Matrix.one_apply, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_inv,
    RCLike.ofReal_natCast]
  by_cases hq : q₁ = q₂
  · subst hq; simp [mul_comm]
  · simp [hq]

/-- Von Neumann entropy of the diagonal Knill–Laflamme block matrix `Λ` equals
`S(ρ_E) + log K`. -/
theorem aqecLambdaMatrix_vonNeumannEntropy (S : QECSystem) :
    S.aqecLambdaMatrix.vonNeumannEntropy = S.envState.vonNeumannEntropy + Real.log S.codeDim := by
  have hlam := S.isDensityMatrix_aqecLambdaMatrix
  have henvT_psd : (S.envStateᵀ).PosSemidef := S.isDensityMatrix_envState.posSemidef.transpose
  have hc_pos : 0 < (S.codeDim : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr S.codeDim_pos)
  have hlam_eq := S.aqecLambdaMatrix_eq_envState_transpose_kronecker
  have hker : LinearMap.ker
      (S.envStateᵀ ⊗ₖ ((S.codeDim : ℝ)⁻¹ • (1 : Matrix S.CodeIdx S.CodeIdx ℂ))).mulVecLin ≤
      LinearMap.ker S.aqecLambdaMatrix.mulVecLin := by
    rw [← hlam_eq]
  have hlog := hlam.posSemidef.re_trace_mul_cfc_log_kronecker_smul_one henvT_psd hc_pos hker
  rw [← hlam_eq, S.partialTraceRight_aqecLambdaMatrix, hlam.re_trace, mul_one,
    Real.log_inv] at hlog
  have hS_lam := hlam.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log
  have hS_envT := henvT_psd.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log
  have hS_env := Matrix.vonNeumannEntropy_transpose S.envState
  linarith

/-- AQEC relative entropy equals the von Neumann entropy difference
`S(Λ + B ‖ Λ) = S(Λ) - S(Λ + B)`. -/
theorem aqecRelativeEntropy_eq_vonNeumannEntropy_sub (S : QECSystem) :
    S.aqecRelativeEntropy =
      S.aqecLambdaMatrix.vonNeumannEntropy - S.aqecTotalMatrix.vonNeumannEntropy := by
  have htot := Matrix.vonNeumannEntropy_transpose S.ancillaEnvState
  rw [← S.aqecTotalMatrix_eq_transpose_ancillaEnvState] at htot
  linarith [S.aqecRelativeEntropy_eq_neg_coherentInformation_add_log,
    S.coherentInformation_eq_ancillaEnv_sub_env, S.aqecLambdaMatrix_vonNeumannEntropy]

end QECSystem

/-! ### Section 2: Coset Partition Functions and Integer Replica Power Traces -/

namespace StabilizerQECSystem

section

variable {d n : ℕ} [Fact d.Prime] (S : StabilizerQECSystem d n)

/-- Stabilizer coset partition function `Z(η) = ∑ m ∈ M, Pr(η + m)`. -/
def partitionZ (η : PhaseSpace d n) : ℝ :=
  let _ : DecidablePred (· ∈ S.M) := Classical.decPred _
  ∑ m : S.M, S.prob (η + m.1)

/-- Definitional expansion of `StabilizerQECSystem.partitionZ`. -/
theorem partitionZ_def [Fintype S.M] :
    S.partitionZ = fun η ↦ ∑ m : S.M, S.prob (η + m.1) := by
  funext η
  rw [partitionZ]
  convert rfl

/-- Evaluation of `StabilizerQECSystem.partitionZ`. -/
@[simp, grind =]
theorem partitionZ_apply [Fintype S.M] (η : PhaseSpace d n) :
    S.partitionZ η = ∑ m : S.M, S.prob (η + m.1) := by
  rw [partitionZ]
  convert rfl

/-- Nonnegativity `0 ≤ Z(η)` of the coset partition function. -/
theorem partitionZ_nonneg (η : PhaseSpace d n) : 0 ≤ S.partitionZ η := by
  classical
  rw [S.partitionZ_apply]
  exact Finset.sum_nonneg fun m _ ↦ S.prob_nonneg (η + m.1)

/-- Individual error probability bound `Pr(η) ≤ Z(η)`. -/
theorem prob_le_partitionZ (η : PhaseSpace d n) : S.prob η ≤ S.partitionZ η := by
  classical
  rw [S.partitionZ_apply]
  have h0 : S.prob η = S.prob (η + (0 : S.M).1) := by simp
  rw [h0]
  exact Finset.single_le_sum (fun m _ ↦ S.prob_nonneg (η + m.1)) (Finset.mem_univ (0 : S.M))

/-- Upper bound `Z(η) ≤ 1` from total probability normalization. -/
theorem partitionZ_le_one (η : PhaseSpace d n) : S.partitionZ η ≤ 1 := by
  classical
  rw [S.partitionZ_apply, ← S.sum_prob]
  have hinj : Function.Injective (fun m : S.M ↦ η + m.1) :=
    (add_right_injective η).comp Subtype.coe_injective
  have hle : (∑ m : S.M, S.prob (η + m.1)) =
      ∑ u ∈ Finset.univ.image (fun m : S.M ↦ η + m.1), S.prob u := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
  rw [hle]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun u _ _ ↦ S.prob_nonneg u)

/-- Translation invariance `Z(η + m) = Z(η)` under stabilizer shifts `m ∈ M`. -/
theorem partitionZ_add_mem (η : PhaseSpace d n) {m : PhaseSpace d n} (hm : m ∈ S.M) :
    S.partitionZ (η + m) = S.partitionZ η := by
  classical
  rw [S.partitionZ_apply, S.partitionZ_apply]
  refine Fintype.sum_equiv (Equiv.addLeft ⟨m, hm⟩) _ _ fun x ↦ ?_
  simp only [Equiv.coe_addLeft, add_assoc]
  rfl

/-- Shift invariance of `partitionZ` along the equivalence relation of `LogicalSpace S.M`. -/
theorem partitionZLogical_sound (η : PhaseSpace d n) {w₁ w₂ : symplecticPerp S.M}
    (h : (Submodule.quotientRel (S.M.comap (symplecticPerp S.M).subtype)).r w₁ w₂) :
    S.partitionZ (η + w₁.1) = S.partitionZ (η + w₂.1) := by
  rw [Submodule.quotientRel_def] at h
  have hmem : w₂.1 - w₁.1 ∈ S.M := by
    have hneg := S.M.neg_mem (Submodule.mem_comap.mp h)
    simpa [sub_eq_add_neg, add_comm] using hneg
  have heq : η + w₂.1 = (η + w₁.1) + (w₂.1 - w₁.1) := by abel
  rw [heq, S.partitionZ_add_mem (η + w₁.1) hmem]

/-- Canonical logical-coset partition function `Z(η + l)` on `LogicalSpace S.M = M⊥ / M`. -/
def partitionZLogical (η : PhaseSpace d n) (l : LogicalSpace S.M) : ℝ :=
  Quotient.liftOn l (fun w : symplecticPerp S.M ↦ S.partitionZ (η + w.1))
    (fun _ _ h ↦ S.partitionZLogical_sound η h)

/-- Definitional expansion of `StabilizerQECSystem.partitionZLogical`. -/
theorem partitionZLogical_def (η : PhaseSpace d n) :
    S.partitionZLogical η = fun l : LogicalSpace S.M ↦
      Quotient.liftOn l (fun w : symplecticPerp S.M ↦ S.partitionZ (η + w.1))
        (fun _ _ h ↦ S.partitionZLogical_sound η h) := by
  rfl

/-- Evaluation of `partitionZLogical` on a quotient representative `w ∈ M⊥`. -/
@[simp, grind =]
theorem partitionZLogical_mk (η : PhaseSpace d n) (w : symplecticPerp S.M) :
    S.partitionZLogical η (Submodule.Quotient.mk w) = S.partitionZ (η + w.1) := by
  rfl

/-- Nonnegativity `0 ≤ Z(η + l)` of the logical-coset partition function. -/
theorem partitionZLogical_nonneg (η : PhaseSpace d n) (l : LogicalSpace S.M) :
    0 ≤ S.partitionZLogical η l :=
  Submodule.Quotient.induction_on _ l fun w ↦ S.partitionZ_nonneg (η + w.1)

/-- At the trivial logical class `0`, `partitionZLogical η 0 = partitionZ η`. -/
@[simp]
theorem partitionZLogical_zero (η : PhaseSpace d n) :
    S.partitionZLogical η 0 = S.partitionZ η := by
  have h0 : (0 : LogicalSpace S.M) = Submodule.Quotient.mk 0 := rfl
  rw [h0, partitionZLogical_mk]
  simp

/-- Translation invariance `Z((η + m) + l) = Z(η + l)` under stabilizer shifts `m ∈ M`. -/
theorem partitionZLogical_add_mem (η : PhaseSpace d n) {m : PhaseSpace d n} (hm : m ∈ S.M)
    (l : LogicalSpace S.M) :
    S.partitionZLogical (η + m) l = S.partitionZLogical η l := by
  refine Submodule.Quotient.induction_on _ l fun w ↦ ?_
  rw [partitionZLogical_mk, partitionZLogical_mk,
    show η + m + w.1 = (η + w.1) + m by abel]
  exact S.partitionZ_add_mem (η + w.1) hm

/-- Syndrome-coset probability `Z⊥(η) = ∑ w ∈ M⊥, Pr(η + w)`. -/
def syndromeProbZ (η : PhaseSpace d n) : ℝ :=
  let _ : DecidablePred (· ∈ symplecticPerp S.M) := Classical.decPred _
  ∑ w : symplecticPerp S.M, S.prob (η + w.1)

/-- Definitional expansion of `StabilizerQECSystem.syndromeProbZ`. -/
theorem syndromeProbZ_def [Fintype (symplecticPerp S.M)] :
    S.syndromeProbZ = fun η ↦ ∑ w : symplecticPerp S.M, S.prob (η + w.1) := by
  funext η
  rw [syndromeProbZ]
  convert rfl

/-- Evaluation of `StabilizerQECSystem.syndromeProbZ`. -/
@[simp, grind =]
theorem syndromeProbZ_apply [Fintype (symplecticPerp S.M)] (η : PhaseSpace d n) :
    S.syndromeProbZ η = ∑ w : symplecticPerp S.M, S.prob (η + w.1) := by
  rw [syndromeProbZ]
  convert rfl

/-- Nonnegativity `0 ≤ Z⊥(η)` of the syndrome-coset probability. -/
theorem syndromeProbZ_nonneg (η : PhaseSpace d n) : 0 ≤ S.syndromeProbZ η := by
  classical
  rw [S.syndromeProbZ_apply]
  exact Finset.sum_nonneg fun w _ ↦ S.prob_nonneg (η + w.1)

/-- Decomposition `Z⊥(η) = ∑ l ∈ M⊥/M, Z(η + l)` over logical cosets. -/
theorem syndromeProbZ_eq_sum_partitionZLogical [Fintype (LogicalSpace S.M)]
    (η : PhaseSpace d n) :
    S.syndromeProbZ η = ∑ l : LogicalSpace S.M, S.partitionZLogical η l := by
  classical
  let Q := S.M.comap (symplecticPerp S.M).subtype
  have hle : S.M ≤ symplecticPerp S.M := (isIsotropic_iff_le_symplecticPerp S.M).mp S.isotropic
  rw [S.syndromeProbZ_apply, ← Finset.sum_fiberwise Finset.univ (Submodule.Quotient.mk (p := Q))
    (fun w : symplecticPerp S.M ↦ S.prob (η + w.1))]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  refine Submodule.Quotient.induction_on Q l fun w₀ ↦ ?_
  rw [partitionZLogical_mk, S.partitionZ_apply]
  symm
  refine Finset.sum_bij' (fun (m : S.M) _ ↦ w₀ + ⟨m.1, hle m.2⟩)
    (fun (w : symplecticPerp S.M) hw ↦ ⟨w.1 - w₀.1, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hq : w - w₀ ∈ Q := by
        simpa [Q] using (Submodule.Quotient.eq Q).mp hw
      exact Submodule.mem_comap.mp hq⟩) ?_ ?_ ?_ ?_ ?_
  · intro m _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Submodule.Quotient.eq]
    have hmem : (⟨m.1, hle m.2⟩ : symplecticPerp S.M) ∈ Q := Submodule.mem_comap.mpr m.2
    simpa using hmem
  · intro w _
    exact Finset.mem_univ _
  · intro m _
    exact Subtype.ext (by simp)
  · intro w _
    exact Subtype.ext (by simp)
  · intro m _
    simp [add_assoc]

/-- Bound `Z(η) ≤ Z⊥(η)` comparing the stabilizer coset and syndrome coset sums. -/
theorem partitionZ_le_syndromeProbZ (η : PhaseSpace d n) :
    S.partitionZ η ≤ S.syndromeProbZ η := by
  classical
  rw [S.syndromeProbZ_eq_sum_partitionZLogical, ← S.partitionZLogical_zero η]
  exact Finset.single_le_sum (fun l _ ↦ S.partitionZLogical_nonneg η l)
    (Finset.mem_univ (0 : LogicalSpace S.M))

/-- Upper bound `Z⊥(η) ≤ 1` from total probability normalization. -/
theorem syndromeProbZ_le_one (η : PhaseSpace d n) : S.syndromeProbZ η ≤ 1 := by
  classical
  rw [S.syndromeProbZ_apply, ← S.sum_prob]
  have hinj : Function.Injective (fun w : symplecticPerp S.M ↦ η + w.1) :=
    (add_right_injective η).comp Subtype.coe_injective
  have hle : (∑ w : symplecticPerp S.M, S.prob (η + w.1)) =
      ∑ u ∈ Finset.univ.image (fun w : symplecticPerp S.M ↦ η + w.1), S.prob u := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
  rw [hle]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun u _ _ ↦ S.prob_nonneg u)

/-- Translation invariance `Z⊥(η + w) = Z⊥(η)` under `w ∈ M⊥`. -/
theorem syndromeProbZ_add_mem_perp (η : PhaseSpace d n) {w : PhaseSpace d n}
    (hw : w ∈ symplecticPerp S.M) :
    S.syndromeProbZ (η + w) = S.syndromeProbZ η := by
  classical
  rw [S.syndromeProbZ_apply, S.syndromeProbZ_apply]
  refine Fintype.sum_equiv (Equiv.addLeft ⟨w, hw⟩) _ _ fun x ↦ ?_
  simp only [Equiv.coe_addLeft, add_assoc]
  rfl

end

/-! #### Integer Replica Power Traces -/

private lemma kronecker_pow {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) (R : ℕ) :
    (A ⊗ₖ B) ^ R = (A ^ R) ⊗ₖ (B ^ R) := by
  induction R with
  | zero => simp
  | succ R ih => rw [pow_succ, pow_succ, pow_succ, ih, Matrix.mul_kronecker_mul]

private def finHeadTailEquiv (ι : Type*) (k : ℕ) : (Fin (k + 1) → ι) ≃ ι × (Fin k → ι) where
  toFun f := (f 0, Fin.tail f)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by ext i; refine Fin.cases rfl (fun j ↦ rfl) i
  right_inv p := by ext <;> simp

private def blockChain {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : ι → ι → Matrix κ κ ℂ) : ∀ k : ℕ, ι → ι → (Fin k → ι) → Matrix κ κ ℂ
  | 0, i, j, _ => B i j
  | k + 1, i, j, y => B i (y 0) * blockChain B k (y 0) j (Fin.tail y)

private lemma block_pow_succ' {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix (ι × κ) (ι × κ) ℂ) (k : ℕ) (i j : ι) :
    Matrix.of (fun q₁ q₂ ↦ (A ^ (k + 1)) (i, q₁) (j, q₂)) =
      ∑ y : Fin k → ι,
        blockChain (fun u v ↦ Matrix.of fun q₁ q₂ ↦ A (u, q₁) (v, q₂)) k i j y := by
  let B : ι → ι → Matrix κ κ ℂ := fun u v ↦ Matrix.of fun q₁ q₂ ↦ A (u, q₁) (v, q₂)
  induction k generalizing i with
  | zero =>
    ext q₁ q₂
    simp [blockChain]
  | succ k ih =>
    have hmul : Matrix.of (fun q₁ q₂ ↦ (A ^ (k + 2)) (i, q₁) (j, q₂)) =
        ∑ p : ι, B i p * Matrix.of (fun q₁ q₂ ↦ (A ^ (k + 1)) (p, q₁) (j, q₂)) := by
      ext q₁ q₂
      rw [pow_succ']
      simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply, B]
    rw [hmul]
    simp_rw [ih, Matrix.mul_sum]
    rw [← Fintype.sum_prod_type']
    dsimp only [B]
    exact Fintype.sum_equiv (finHeadTailEquiv ι k).symm
      (fun p : ι × (Fin k → ι) ↦
        (Matrix.of fun q₁ q₂ ↦ A (i, q₁) (p.1, q₂)) *
          blockChain (fun u v ↦ Matrix.of fun q₁ q₂ ↦ A (u, q₁) (v, q₂)) k p.1 j p.2)
      (fun y : Fin (k + 1) → ι ↦
        blockChain (fun u v ↦ Matrix.of fun q₁ q₂ ↦ A (u, q₁) (v, q₂)) (k + 1) i j y)
      fun p ↦ rfl

private lemma blockChain_eq_list_prod {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : ι → ι → Matrix κ κ ℂ) :
    ∀ (k : ℕ) (f : Fin (k + 1) → ι) (j : ι),
      blockChain B k (f 0) j (Fin.tail f) =
        (List.ofFn fun i : Fin k ↦ B (f i.castSucc) (f i.succ)).prod * B (f (Fin.last k)) j
  | 0, f, j => by simp [blockChain]
  | k + 1, f, j => by
    have ih := blockChain_eq_list_prod B k (Fin.tail f) j
    have hdef : blockChain B (k + 1) (f 0) j (Fin.tail f) =
        B (f 0) ((Fin.tail f) 0) *
          blockChain B k ((Fin.tail f) 0) j (Fin.tail (Fin.tail f)) := rfl
    rw [hdef, ih, List.ofFn_succ, List.prod_cons, Matrix.mul_assoc]
    rfl

private lemma trace_pow_block {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix (ι × κ) (ι × κ) ℂ) (m : ℕ) :
    (A ^ (m + 1)).trace =
      ∑ f : Fin (m + 1) → ι,
        (List.ofFn fun α : Fin (m + 1) ↦
          Matrix.of (fun q₁ q₂ ↦ A (f α, q₁) (f (α + 1), q₂))).prod.trace := by
  let B : ι → ι → Matrix κ κ ℂ := fun u v ↦ Matrix.of fun q₁ q₂ ↦ A (u, q₁) (v, q₂)
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply]
  have hrow : ∀ i : ι, (∑ q : κ, (A ^ (m + 1)) (i, q) (i, q)) =
      ∑ y : Fin m → ι, (blockChain B m i i y).trace := fun i ↦ by
    have htr : (∑ q : κ, (A ^ (m + 1)) (i, q) (i, q)) =
        (Matrix.of fun q₁ q₂ ↦ (A ^ (m + 1)) (i, q₁) (i, q₂)).trace := by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.of_apply]
    rw [htr, block_pow_succ' A m i i, Matrix.trace_sum]
  simp_rw [hrow]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (finHeadTailEquiv ι m).symm
    (fun p : ι × (Fin m → ι) ↦ (blockChain B m p.1 p.1 p.2).trace)
    (fun f : Fin (m + 1) → ι ↦
      (List.ofFn fun α : Fin (m + 1) ↦
        Matrix.of (fun q₁ q₂ ↦ A (f α, q₁) (f (α + 1), q₂))).prod.trace)
    fun p ↦ ?_
  set f : Fin (m + 1) → ι := Fin.cons p.1 p.2
  have h0 : p.1 = f 0 := rfl
  have htail : p.2 = Fin.tail f := by simp [f]
  rw [h0, htail, blockChain_eq_list_prod B m f (f 0)]
  congr 1
  change (List.ofFn fun i : Fin m ↦ B (f i.castSucc) (f i.succ)).prod * B (f (Fin.last m)) (f 0) =
    (List.ofFn fun α : Fin (m + 1) ↦ B (f α) (f (α + 1))).prod
  rw [List.ofFn_succ' (f := fun α : Fin (m + 1) ↦ B (f α) (f (α + 1))), List.prod_concat]
  have hlast : f (Fin.last m + 1) = f 0 := by
    congr 1
    ext
    simp
  have hcast : (fun i : Fin m ↦ B (f i.castSucc) (f (i.castSucc + 1))) =
      fun i : Fin m ↦ B (f i.castSucc) (f i.succ) := by
    funext i
    congr 2
    exact Fin.ext (by simp)
  rw [hlast, hcast]

private def scalarChain {ι : Type*} (A : Matrix ι ι ℂ) :
    ∀ k : ℕ, ι → ι → (Fin k → ι) → ℂ
  | 0, i, j, _ => A i j
  | k + 1, i, j, y => A i (y 0) * scalarChain A k (y 0) j (Fin.tail y)

private lemma scalar_pow_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (k : ℕ) (i j : ι) :
    (A ^ (k + 1)) i j = ∑ y : Fin k → ι, scalarChain A k i j y := by
  induction k generalizing i with
  | zero => simp [scalarChain]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (finHeadTailEquiv ι k).symm
      (fun p : ι × (Fin k → ι) ↦ A i p.1 * scalarChain A k p.1 j p.2)
      (fun y : Fin (k + 1) → ι ↦ scalarChain A (k + 1) i j y)
      fun p ↦ rfl

private lemma scalarChain_eq_prod {ι : Type*} (A : Matrix ι ι ℂ) :
    ∀ (k : ℕ) (f : Fin (k + 1) → ι) (j : ι),
      scalarChain A k (f 0) j (Fin.tail f) =
        (∏ i : Fin k, A (f i.castSucc) (f i.succ)) * A (f (Fin.last k)) j
  | 0, f, j => by simp [scalarChain]
  | k + 1, f, j => by
    have ih := scalarChain_eq_prod A k (Fin.tail f) j
    have hdef : scalarChain A (k + 1) (f 0) j (Fin.tail f) =
        A (f 0) ((Fin.tail f) 0) * scalarChain A k ((Fin.tail f) 0) j (Fin.tail (Fin.tail f)) :=
      rfl
    rw [hdef, ih, Fin.prod_univ_succ, mul_assoc]
    rfl

private lemma trace_pow_scalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (m : ℕ) :
    (A ^ (m + 1)).trace = ∑ f : Fin (m + 1) → ι, ∏ α : Fin (m + 1), A (f α) (f (α + 1)) := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, scalar_pow_succ]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (finHeadTailEquiv ι m).symm
    (fun p : ι × (Fin m → ι) ↦ scalarChain A m p.1 p.1 p.2)
    (fun f : Fin (m + 1) → ι ↦ ∏ α : Fin (m + 1), A (f α) (f (α + 1)))
    fun p ↦ ?_
  set f : Fin (m + 1) → ι := Fin.cons p.1 p.2
  have h0 : p.1 = f 0 := rfl
  have htail : p.2 = Fin.tail f := by simp [f]
  change scalarChain A m p.1 p.1 p.2 = ∏ α : Fin (m + 1), A (f α) (f (α + 1))
  rw [h0, htail, scalarChain_eq_prod A m f (f 0), Fin.prod_univ_castSucc]
  have hlast : f (Fin.last m + 1) = f 0 := by
    congr 1
    ext
    simp
  have hcast : (fun i : Fin m ↦ A (f i.castSucc) (f (i.castSucc + 1))) =
      fun i : Fin m ↦ A (f i.castSucc) (f i.succ) := by
    funext i
    have hidx : i.castSucc + 1 = i.succ := by
      ext
      simp
    rw [hidx]
  rw [hlast, hcast]

private lemma submodule_cycle_decomp {d n m : ℕ}
    (K : Submodule (ZMod d) (PhaseSpace d n)) (f : Fin (m + 1) → PhaseSpace d n)
    (hf : ∀ α : Fin (m + 1), f (α + 1) - f α ∈ K) :
    ∀ α : Fin (m + 1), f α - f 0 ∈ K := by
  intro α
  rcases α with ⟨k, hk⟩
  induction k with
  | zero => simp [K.zero_mem]
  | succ k ih =>
    have hk' : k < m + 1 := Nat.lt_of_succ_lt hk
    have hstep := hf ⟨k, hk'⟩
    have hsucc : (⟨k, hk'⟩ : Fin (m + 1)) + 1 = ⟨k + 1, hk⟩ := by
      ext
      simp [Fin.val_add, Nat.mod_eq_of_lt hk]
    rw [hsucc] at hstep
    have heq : f ⟨k + 1, hk⟩ - f 0 = (f ⟨k + 1, hk⟩ - f ⟨k, hk'⟩) + (f ⟨k, hk'⟩ - f 0) := by
      abel
    rw [heq]
    exact K.add_mem hstep (ih hk')

private noncomputable def submoduleCycleEquiv {d n m : ℕ}
    (K : Submodule (ZMod d) (PhaseSpace d n)) :
    {f : Fin (m + 1) → PhaseSpace d n // ∀ α : Fin (m + 1), f (α + 1) - f α ∈ K} ≃
      PhaseSpace d n × (Fin m → K) where
  toFun f := (f.1 0, fun j ↦ ⟨f.1 j.succ - f.1 0, submodule_cycle_decomp K f.1 f.2 j.succ⟩)
  invFun p :=
    ⟨fun α ↦ if h0 : α = 0 then p.1 else p.1 + (p.2 (α.pred h0)).1, fun α ↦ by
      have hmem : ∀ β : Fin (m + 1),
          (if h0 : β = 0 then p.1 else p.1 + (p.2 (β.pred h0)).1) - p.1 ∈ K := by
        intro β
        split_ifs
        · simp [K.zero_mem]
        · simp
      have hdiff : ∀ u v : PhaseSpace d n, u - p.1 ∈ K → v - p.1 ∈ K → v - u ∈ K := by
        intro u v hu hv
        rw [show v - u = (v - p.1) - (u - p.1) by abel]
        exact K.sub_mem hv hu
      exact hdiff _ _ (hmem α) (hmem (α + 1))⟩
  left_inv f := by
    ext α i
    · by_cases h0 : α = 0 <;> simp [h0]
    · by_cases h0 : α = 0 <;> simp [h0]
  right_inv p := Prod.ext rfl (funext fun j ↦ Subtype.ext (by simp))

private lemma star_mul_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]

private lemma prod_cycle_star_mul {m : ℕ} (c : Fin (m + 1) → ℂ) (hc : ∀ α, ‖c α‖ = 1) :
    ∏ α : Fin (m + 1), (star (c α) * c (α + 1)) = 1 := by
  rw [Finset.prod_mul_distrib]
  have hshift : ∏ α : Fin (m + 1), c (α + 1) = ∏ α : Fin (m + 1), c α :=
    Fintype.prod_equiv (Equiv.addRight (1 : Fin (m + 1))) _ _ fun _ ↦ rfl
  rw [hshift, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun α _ ↦ star_mul_of_norm_eq_one (hc α)

private lemma prod_cycle_sqrt_mul {m : ℕ} (p : Fin (m + 1) → ℝ) (hp : ∀ α, 0 ≤ p α) :
    ∏ α : Fin (m + 1), ((Real.sqrt (p α * p (α + 1)) : ℝ) : ℂ) =
      ∏ α : Fin (m + 1), (p α : ℂ) := by
  have hterm : ∀ α : Fin (m + 1),
      ((Real.sqrt (p α * p (α + 1)) : ℝ) : ℂ) =
        (Real.sqrt (p α) : ℂ) * (Real.sqrt (p (α + 1)) : ℂ) := fun α ↦ by
    rw [Real.sqrt_mul (hp α), Complex.ofReal_mul]
  simp_rw [hterm, Finset.prod_mul_distrib]
  have hshift : ∏ α : Fin (m + 1), (Real.sqrt (p (α + 1)) : ℂ) =
      ∏ α : Fin (m + 1), (Real.sqrt (p α) : ℂ) :=
    Fintype.prod_equiv (Equiv.addRight (1 : Fin (m + 1))) _ _ fun _ ↦ rfl
  rw [hshift, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α _ ↦ ?_
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp α)]

private lemma weylOp_add_eq_star_cocycle {d n : ℕ} [NeZero d] (η w : PhaseSpace d n) :
    weylOp (η + w) = star (weylCocycle η w) • (weylOp η * weylOp w) := by
  rw [weylOp_mul, smul_smul, star_mul_of_norm_eq_one (norm_weylCocycle η w), one_smul]

private lemma list_prod_smul {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (l : List (ℂ × Matrix α α ℂ)),
      (l.map fun p ↦ p.1 • p.2).prod = (l.map Prod.fst).prod • (l.map Prod.snd).prod
  | [] => by simp
  | (c, M) :: l => by
    simp only [List.map_cons, List.prod_cons, list_prod_smul l, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]
    rw [mul_comm]

section

variable {d n : ℕ} [Fact d.Prime] (S : StabilizerQECSystem d n)

private lemma aqecLambdaScalar_add_mem (η₀ : PhaseSpace d n) (m₁ m₂ : S.M) :
    S.toQECSystem.aqecLambdaScalar (η₀ + m₁.1) (η₀ + m₂.1) =
      ((Real.sqrt (S.prob (η₀ + m₁.1) * S.prob (η₀ + m₂.1)) : ℝ) : ℂ) *
        (star (star (weylCocycle η₀ m₁.1) * star (stabPhase S.isotropic m₁)) *
          (star (weylCocycle η₀ m₂.1) * star (stabPhase S.isotropic m₂))) := by
  let φ : S.M → ℂ := fun m ↦ star (weylCocycle η₀ m.1) * star (stabPhase S.isotropic m)
  have hW : ∀ m : S.M, weylOp (η₀ + m.1) = φ m • (weylOp η₀ * stabilizerOp S.isotropic m) := by
    intro m
    have hstab : weylOp m.1 = star (stabPhase S.isotropic m) • stabilizerOp S.isotropic m := by
      rw [stabilizerOp_eq_stabPhase_smul, smul_smul,
        star_mul_of_norm_eq_one (norm_stabPhase S.isotropic m), one_smul]
    rw [weylOp_add_eq_star_cocycle, hstab, Matrix.mul_smul, smul_smul]
  have hE : S.toQECSystem.codeProj * (S.toQECSystem.kraus (η₀ + m₁.1))ᴴ *
      S.toQECSystem.kraus (η₀ + m₂.1) * S.toQECSystem.codeProj =
      (((Real.sqrt (S.prob (η₀ + m₁.1) * S.prob (η₀ + m₂.1)) : ℝ) : ℂ) *
        (star (φ m₁) * φ m₂)) • S.toQECSystem.codeProj := by
    rw [S.toQECSystem_codeProj, S.toQECSystem_kraus, S.toQECSystem_kraus]
    simp only [Matrix.conjTranspose_smul, hW m₁, hW m₂, Matrix.conjTranspose_mul,
      stabilizerOp_conjTranspose, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    congr 1
    · simp only [RCLike.star_def, map_mul, Complex.conj_ofReal]
      have hsq : (Real.sqrt (S.prob (η₀ + m₁.1)) : ℂ) *
          (Real.sqrt (S.prob (η₀ + m₂.1)) : ℂ) =
          ((Real.sqrt (S.prob (η₀ + m₁.1) * S.prob (η₀ + m₂.1)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.sqrt_mul (S.prob_nonneg (η₀ + m₁.1))]
      linear_combination (starRingEnd ℂ (φ m₁) * φ m₂) * hsq
    · calc stabilizerProj S.isotropic * (stabilizerOp S.isotropic (-m₁) * (weylOp η₀)ᴴ) *
              (weylOp η₀ * stabilizerOp S.isotropic m₂) * stabilizerProj S.isotropic
          = (stabilizerProj S.isotropic * stabilizerOp S.isotropic (-m₁)) *
              ((weylOp η₀)ᴴ * weylOp η₀) *
              (stabilizerOp S.isotropic m₂ * stabilizerProj S.isotropic) := by
              simp only [Matrix.mul_assoc]
        _ = stabilizerProj S.isotropic := by
              rw [stabilizerProj_mul_stabilizerOp, weylOp_conjTranspose_mul_self,
                stabilizerOp_mul_stabilizerProj, Matrix.mul_one, stabilizerProj_mul_self]
  rw [QECSystem.aqecLambdaScalar_def, hE, Matrix.trace_smul, S.toQECSystem.trace_codeProj,
    smul_eq_mul, mul_comm _ (S.toQECSystem.codeDim : ℂ), ← mul_assoc,
    inv_mul_cancel₀ S.toQECSystem.codeDim_complex_ne_zero, one_mul]

private lemma list_prod_encodeIso_weylOp_perp :
    ∀ (m : ℕ) (w : Fin (m + 1) → symplecticPerp S.M),
      (List.ofFn fun α : Fin (m + 1) ↦
        (stabilizerEncodeIso S.isotropic)ᴴ * (weylOp (w α).1)ᴴ *
          weylOp (w (α + 1)).1 * stabilizerEncodeIso S.isotropic).prod = 1 := by
  let V := stabilizerEncodeIso S.isotropic
  let P := stabilizerProj S.isotropic
  have hP_comm_adj : ∀ u : symplecticPerp S.M, (weylOp u.1)ᴴ * P = P * (weylOp u.1)ᴴ := by
    intro u
    have hneg : (-u.1) ∈ symplecticPerp S.M := (symplecticPerp S.M).neg_mem u.2
    rw [weylOp_conjTranspose, weylOp_mul_stabilizerProj_of_mem_perp S.isotropic hneg]
  have hVP : Vᴴ * P = Vᴴ := by
    change Vᴴ * stabilizerProj S.isotropic = Vᴴ
    rw [← stabilizerEncodeIso_mul_conjTranspose S.isotropic, ← Matrix.mul_assoc,
      conjTranspose_mul_stabilizerEncodeIso S.isotropic, Matrix.one_mul]
  have hstep : ∀ a b c : symplecticPerp S.M,
      (Vᴴ * (weylOp a.1)ᴴ * weylOp b.1 * V) * (Vᴴ * (weylOp b.1)ᴴ * weylOp c.1 * V) =
        Vᴴ * (weylOp a.1)ᴴ * weylOp c.1 * V := by
    intro a b c
    calc (Vᴴ * (weylOp a.1)ᴴ * weylOp b.1 * V) * (Vᴴ * (weylOp b.1)ᴴ * weylOp c.1 * V)
        = Vᴴ * (weylOp a.1)ᴴ * (weylOp b.1 * (V * Vᴴ) * (weylOp b.1)ᴴ) * weylOp c.1 * V := by
            simp only [Matrix.mul_assoc]
      _ = Vᴴ * (weylOp a.1)ᴴ * P * weylOp c.1 * V := by
            rw [stabilizerEncodeIso_mul_conjTranspose,
              weylOp_mul_stabilizerProj_of_mem_perp S.isotropic b.2,
              show P * weylOp b.1 * (weylOp b.1)ᴴ = P * (weylOp b.1 * (weylOp b.1)ᴴ) by
                simp only [Matrix.mul_assoc],
              weylOp_mul_conjTranspose_self, Matrix.mul_one]
      _ = (Vᴴ * P) * (weylOp a.1)ᴴ * weylOp c.1 * V := by
            rw [Matrix.mul_assoc Vᴴ (weylOp a.1)ᴴ P, hP_comm_adj a]
            simp only [Matrix.mul_assoc]
      _ = Vᴴ * (weylOp a.1)ᴴ * weylOp c.1 * V := by rw [hVP]
  have hchain : ∀ (k : ℕ) (u : Fin (k + 2) → symplecticPerp S.M),
      (List.ofFn fun i : Fin (k + 1) ↦
        Vᴴ * (weylOp (u i.castSucc).1)ᴴ * weylOp (u i.succ).1 * V).prod =
        Vᴴ * (weylOp (u 0).1)ᴴ * weylOp (u (Fin.last (k + 1))).1 * V := by
    intro k
    induction k with
    | zero =>
      intro u
      simp [Fin.last]
    | succ k ih =>
      intro u
      rw [List.ofFn_succ, List.prod_cons]
      have htail := ih (Fin.tail u)
      have hlast : (Fin.tail u) (Fin.last (k + 1)) = u (Fin.last (k + 2)) := rfl
      have hfirst : (Fin.tail u) 0 = u 1 := rfl
      rw [hlast, hfirst] at htail
      change (Vᴴ * (weylOp (u 0).1)ᴴ * weylOp (u 1).1 * V) * _ = _
      rw [show (fun i : Fin (k + 1) ↦ Vᴴ * (weylOp (u i.succ.castSucc).1)ᴴ *
          weylOp (u i.succ.succ).1 * V) =
          fun i : Fin (k + 1) ↦ Vᴴ * (weylOp ((Fin.tail u) i.castSucc).1)ᴴ *
            weylOp ((Fin.tail u) i.succ).1 * V from by
          funext i; dsimp only [Fin.tail]; rw [Fin.succ_castSucc],
        htail, hstep]
  intro m w
  cases m with
  | zero =>
    rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, Matrix.mul_one]
    have h0 : (0 : Fin 1) + 1 = 0 := by ext; simp
    rw [h0]
    calc Vᴴ * (weylOp (w 0).1)ᴴ * weylOp (w 0).1 * V
        = Vᴴ * ((weylOp (w 0).1)ᴴ * weylOp (w 0).1) * V := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [weylOp_conjTranspose_mul_self, Matrix.mul_one,
          conjTranspose_mul_stabilizerEncodeIso]
  | succ k =>
    rw [List.ofFn_succ', List.prod_concat]
    have hlast : (Fin.last (k + 1) : Fin (k + 2)) + 1 = 0 := by ext; simp
    have hcast : (fun i : Fin (k + 1) ↦ Vᴴ * (weylOp (w i.castSucc).1)ᴴ *
        weylOp (w (i.castSucc + 1)).1 * V) =
        fun i : Fin (k + 1) ↦ Vᴴ * (weylOp (w i.castSucc).1)ᴴ *
          weylOp (w i.succ).1 * V := by
      funext i
      have hidx : i.castSucc + 1 = i.succ := by
        ext
        simp
      rw [hidx]
    rw [hlast, hcast, hchain k w, hstep]
    calc Vᴴ * (weylOp (w 0).1)ᴴ * weylOp (w 0).1 * V
        = Vᴴ * ((weylOp (w 0).1)ᴴ * weylOp (w 0).1) * V := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [weylOp_conjTranspose_mul_self, Matrix.mul_one,
          conjTranspose_mul_stabilizerEncodeIso]

/-- Exact integer replica trace formula for `Λ^R` (`1 ≤ R`):
`Tr(Λ^R) = d^{-k(R-1)} ∑ η, Pr(η) Z(η)^{R-1}`. -/
theorem trace_aqecLambdaMatrix_pow {R : ℕ} (hR : 1 ≤ R) :
    (S.toQECSystem.aqecLambdaMatrix ^ R).trace =
      (((d : ℝ) ^ (S.logicalQudits * (R - 1)))⁻¹ : ℂ) *
        ∑ η : PhaseSpace d n, ((S.prob η * S.partitionZ η ^ (R - 1) : ℝ) : ℂ) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, R = m + 1 := ⟨R - 1, (Nat.sub_add_cancel hR).symm⟩
  simp only [Nat.add_sub_cancel]
  have hlam_eq := S.toQECSystem.aqecLambdaMatrix_eq_envState_transpose_kronecker
  rw [hlam_eq, kronecker_pow, Matrix.trace_kronecker, smul_pow, one_pow,
    Matrix.trace_smul, Matrix.trace_one, S.toQECSystem.codeDim_def, Fintype.card_fin,
    RCLike.real_smul_eq_coe_mul, RCLike.ofReal_pow, RCLike.ofReal_inv, RCLike.ofReal_natCast,
    Nat.cast_pow]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : d.Prime).ne_zero
  have hK : ((d : ℂ) ^ S.logicalQudits)⁻¹ ^ (m + 1) * (d : ℂ) ^ S.logicalQudits =
      (((d : ℝ) ^ (S.logicalQudits * m))⁻¹ : ℂ) := by
    rw [pow_succ, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hd), mul_one, ← inv_pow,
      ← pow_mul, mul_comm S.logicalQudits m, inv_pow]
    push_cast
    rfl
  rw [hK, mul_comm _ ((((d : ℝ) ^ (S.logicalQudits * m))⁻¹ : ℂ))]
  congr 1
  rw [trace_pow_scalar]
  have hzero : ∀ f : Fin (m + 1) → PhaseSpace d n,
      (∏ α : Fin (m + 1), S.toQECSystem.envStateᵀ (f α) (f (α + 1))) ≠ 0 →
      ∀ α : Fin (m + 1), f (α + 1) - f α ∈ S.M := by
    intro f hne α
    by_contra hnot
    apply hne
    refine Finset.prod_eq_zero (Finset.mem_univ α) ?_
    rw [Matrix.transpose_apply, S.toQECSystem.envState_apply]
    exact S.aqecLambdaScalar_eq_zero_of_sub_not_mem hnot
  rw [← Finset.sum_filter_of_ne (fun f _ ↦ hzero f)]
  symm
  have hsum_eq : (∑ η : PhaseSpace d n, ((S.prob η * S.partitionZ η ^ m : ℝ) : ℂ)) =
      ∑ p : PhaseSpace d n × (Fin m → S.M),
        ∏ α : Fin (m + 1),
          S.toQECSystem.envStateᵀ (((submoduleCycleEquiv S.M).symm p).1 α)
            (((submoduleCycleEquiv S.M).symm p).1 (α + 1)) := by
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun η₀ _ ↦ ?_
    have hZ : ((S.prob η₀ * S.partitionZ η₀ ^ m : ℝ) : ℂ) =
        (S.prob η₀ : ℂ) * ∑ m' : Fin m → S.M, ∏ j : Fin m, (S.prob (η₀ + (m' j).1) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_pow, S.partitionZ_apply, Complex.ofReal_sum,
        Fintype.sum_pow]
    rw [hZ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    let m₀ : Fin (m + 1) → S.M := fun α ↦ if h0 : α = 0 then 0 else m' (α.pred h0)
    have hm₀_0 : m₀ 0 = 0 := by simp [m₀]
    have hm₀_succ : ∀ j : Fin m, m₀ j.succ = m' j := fun j ↦ by
      simp [m₀, Fin.succ_ne_zero, Fin.pred_succ]
    have heq_f : ∀ α : Fin (m + 1),
        ((submoduleCycleEquiv S.M).symm (η₀, m')).1 α = η₀ + (m₀ α).1 := fun α ↦ by
      change (if h0 : α = 0 then η₀ else η₀ + (m' (α.pred h0)).1) = _
      by_cases h0 : α = 0 <;> simp [m₀, h0]
    let ψ : Fin (m + 1) → ℂ := fun α ↦
      star (weylCocycle η₀ (m₀ α).1) * star (stabPhase S.isotropic (m₀ α))
    have hterm : ∀ α : Fin (m + 1),
        S.toQECSystem.envStateᵀ (((submoduleCycleEquiv S.M).symm (η₀, m')).1 α)
          (((submoduleCycleEquiv S.M).symm (η₀, m')).1 (α + 1)) =
        ((Real.sqrt (S.prob (η₀ + (m₀ α).1) * S.prob (η₀ + (m₀ (α + 1)).1)) : ℝ) : ℂ) *
          (star (ψ α) * ψ (α + 1)) := fun α ↦ by
      rw [heq_f α, heq_f (α + 1), Matrix.transpose_apply, S.toQECSystem.envState_apply]
      exact S.aqecLambdaScalar_add_mem η₀ (m₀ α) (m₀ (α + 1))
    simp_rw [hterm]
    rw [Finset.prod_mul_distrib, prod_cycle_sqrt_mul _ (fun α ↦ S.prob_nonneg _),
      prod_cycle_star_mul ψ (fun α ↦ by
        simp [ψ, norm_weylCocycle, norm_stabPhase]),
      mul_one, Fin.prod_univ_succ, hm₀_0, ZeroMemClass.coe_zero, add_zero]
    congr 1
  rw [hsum_eq]
  refine Finset.sum_bij (fun p _ ↦ ((submoduleCycleEquiv S.M).symm p).1)
    (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((submoduleCycleEquiv S.M).symm p).2⟩)
    (fun p₁ _ p₂ _ h ↦ (submoduleCycleEquiv S.M).symm.injective (Subtype.ext h))
    (fun f hf ↦ ?_) (fun _ _ ↦ rfl)
  refine ⟨submoduleCycleEquiv S.M ⟨f, (Finset.mem_filter.mp hf).2⟩, Finset.mem_univ _, ?_⟩
  simp

/-- Exact integer replica trace formula for `(Λ + B)^R` (`1 ≤ R`):
`Tr((Λ + B)^R) = d^{-k(R-1)} ∑ η, Pr(η) Z⊥(η)^{R-1}`. -/
theorem trace_aqecTotalMatrix_pow {R : ℕ} (hR : 1 ≤ R) :
    (S.toQECSystem.aqecTotalMatrix ^ R).trace =
      (((d : ℝ) ^ (S.logicalQudits * (R - 1)))⁻¹ : ℂ) *
        ∑ η : PhaseSpace d n, ((S.prob η * S.syndromeProbZ η ^ (R - 1) : ℝ) : ℂ) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, R = m + 1 := ⟨R - 1, (Nat.sub_add_cancel hR).symm⟩
  simp only [Nat.add_sub_cancel]
  let K : ℕ := S.toQECSystem.codeDim
  let V := stabilizerEncodeIso S.isotropic
  let B : PhaseSpace d n → PhaseSpace d n → Matrix (Fin (d ^ S.logicalQudits))
      (Fin (d ^ S.logicalQudits)) ℂ :=
    fun u v ↦ Matrix.of fun q₁ q₂ ↦ S.toQECSystem.aqecTotalMatrix (u, q₁) (v, q₂)
  have hB_eq : ∀ u v : PhaseSpace d n,
      B u v = (K : ℂ)⁻¹ • (Vᴴ * (S.toQECSystem.kraus u)ᴴ * S.toQECSystem.kraus v * V) :=
    fun u v ↦ by
      ext q₁ q₂
      rw [Matrix.smul_apply, smul_eq_mul]
      dsimp only [B, K, V]
      rw [Matrix.of_apply, QECSystem.aqecTotalMatrix_apply]
  have hB_zero : ∀ u v : PhaseSpace d n, v - u ∉ symplecticPerp S.M → B u v = 0 := by
    intro u v hnot
    have hp := S.codeProj_mul_kraus_eq_zero_of_sub_not_mem_perp hnot
    have hV : Vᴴ * (S.toQECSystem.kraus u)ᴴ * S.toQECSystem.kraus v * V = 0 := by
      calc Vᴴ * (S.toQECSystem.kraus u)ᴴ * S.toQECSystem.kraus v * V
          = (S.toQECSystem.encodeIsoᴴ * S.toQECSystem.codeProj) *
              (S.toQECSystem.kraus u)ᴴ * S.toQECSystem.kraus v *
              (S.toQECSystem.codeProj * S.toQECSystem.encodeIso) := by
              rw [S.toQECSystem.encodeIso_conjTranspose_mul_codeProj,
                S.toQECSystem.codeProj_mul_encodeIso]
        _ = S.toQECSystem.encodeIsoᴴ * (S.toQECSystem.codeProj * (S.toQECSystem.kraus u)ᴴ *
              S.toQECSystem.kraus v * S.toQECSystem.codeProj) * S.toQECSystem.encodeIso := by
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hp, Matrix.mul_zero, Matrix.zero_mul]
    rw [hB_eq, hV, smul_zero]
  rw [trace_pow_block]
  have hzero : ∀ f : Fin (m + 1) → PhaseSpace d n,
      (List.ofFn fun α : Fin (m + 1) ↦ B (f α) (f (α + 1))).prod.trace ≠ 0 →
      ∀ α : Fin (m + 1), f (α + 1) - f α ∈ symplecticPerp S.M := by
    intro f hne α
    by_contra hnot
    apply hne
    have hmem : (0 : Matrix (Fin (d ^ S.logicalQudits)) (Fin (d ^ S.logicalQudits)) ℂ) ∈
        List.ofFn fun α : Fin (m + 1) ↦ B (f α) (f (α + 1)) := by
      rw [← hB_zero (f α) (f (α + 1)) hnot]
      exact List.mem_ofFn.mpr ⟨α, rfl⟩
    rw [List.prod_eq_zero hmem, Matrix.trace_zero]
  rw [← Finset.sum_filter_of_ne (fun f _ ↦ hzero f)]
  have hK_eq : (((d : ℝ) ^ (S.logicalQudits * m))⁻¹ : ℂ) = (K : ℂ)⁻¹ ^ (m + 1) * (K : ℂ) := by
    have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : d.Prime).ne_zero
    have hK_val : (K : ℂ) = (d : ℂ) ^ S.logicalQudits := by
      simp [K, S.toQECSystem_codeDim]
    rw [hK_val, pow_succ, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hd), mul_one, inv_pow,
      ← pow_mul, mul_comm S.logicalQudits m]
    push_cast
    rfl
  symm
  have hsum_eq :
      ((((d : ℝ) ^ (S.logicalQudits * m))⁻¹ : ℂ) *
        ∑ η : PhaseSpace d n, ((S.prob η * S.syndromeProbZ η ^ m : ℝ) : ℂ)) =
      ∑ p : PhaseSpace d n × (Fin m → symplecticPerp S.M),
        (List.ofFn fun α : Fin (m + 1) ↦
          B (((submoduleCycleEquiv (symplecticPerp S.M)).symm p).1 α)
            (((submoduleCycleEquiv (symplecticPerp S.M)).symm p).1 (α + 1))).prod.trace := by
    rw [hK_eq, Finset.mul_sum]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun η₀ _ ↦ ?_
    have hZ : ((S.prob η₀ * S.syndromeProbZ η₀ ^ m : ℝ) : ℂ) =
        (S.prob η₀ : ℂ) * ∑ w' : Fin m → symplecticPerp S.M,
          ∏ j : Fin m, (S.prob (η₀ + (w' j).1) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_pow, S.syndromeProbZ_apply, Complex.ofReal_sum,
        Fintype.sum_pow]
    rw [hZ, ← mul_assoc, mul_comm ((K : ℂ)⁻¹ ^ (m + 1) * (K : ℂ)) (S.prob η₀ : ℂ), mul_assoc,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w' _ ↦ ?_
    let w₀ : Fin (m + 1) → symplecticPerp S.M :=
      fun α ↦ if h0 : α = 0 then 0 else w' (α.pred h0)
    have hw₀_0 : w₀ 0 = 0 := by simp [w₀]
    have hw₀_succ : ∀ j : Fin m, w₀ j.succ = w' j := fun j ↦ by
      simp [w₀, Fin.succ_ne_zero, Fin.pred_succ]
    have heq_f : ∀ α : Fin (m + 1),
        ((submoduleCycleEquiv (symplecticPerp S.M)).symm (η₀, w')).1 α = η₀ + (w₀ α).1 :=
      fun α ↦ by
        change (if h0 : α = 0 then η₀ else η₀ + (w' (α.pred h0)).1) = _
        by_cases h0 : α = 0 <;> simp [w₀, h0]
    let c : Fin (m + 1) → ℂ := fun α ↦ star (weylCocycle η₀ (w₀ α).1)
    have hc_norm : ∀ α, ‖c α‖ = 1 := fun α ↦ by simp [c]
    have hB_factor : ∀ α : Fin (m + 1),
        B (η₀ + (w₀ α).1) (η₀ + (w₀ (α + 1)).1) =
          ((K : ℂ)⁻¹ *
            ((Real.sqrt (S.prob (η₀ + (w₀ α).1) * S.prob (η₀ + (w₀ (α + 1)).1)) : ℝ) : ℂ) *
            (star (c α) * c (α + 1))) •
            (Vᴴ * (weylOp (w₀ α).1)ᴴ * weylOp (w₀ (α + 1)).1 * V) := fun α ↦ by
      rw [hB_eq, S.toQECSystem_kraus, S.toQECSystem_kraus,
        weylOp_add_eq_star_cocycle η₀ (w₀ α).1, weylOp_add_eq_star_cocycle η₀ (w₀ (α + 1)).1]
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
        Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      congr 1
      · simp only [RCLike.star_def, map_mul, Complex.conj_ofReal]
        have hsq : (Real.sqrt (S.prob (η₀ + (w₀ α).1)) : ℂ) *
            (Real.sqrt (S.prob (η₀ + (w₀ (α + 1)).1)) : ℂ) =
            ((Real.sqrt (S.prob (η₀ + (w₀ α).1) * S.prob (η₀ + (w₀ (α + 1)).1)) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Real.sqrt_mul (S.prob_nonneg _)]
        change (K : ℂ)⁻¹ * _ = (K : ℂ)⁻¹ * _ * _
        dsimp only [c]
        simp only [RCLike.star_def, starRingEnd_self_apply]
        linear_combination ((K : ℂ)⁻¹ * (starRingEnd ℂ (weylCocycle η₀ (w₀ (α + 1)).1)) *
          weylCocycle η₀ (w₀ α).1) * hsq
      · calc Vᴴ * ((weylOp (w₀ α).1)ᴴ * (weylOp η₀)ᴴ) * (weylOp η₀ * weylOp (w₀ (α + 1)).1) * V
            = Vᴴ * (weylOp (w₀ α).1)ᴴ * ((weylOp η₀)ᴴ * weylOp η₀) *
                weylOp (w₀ (α + 1)).1 * V := by simp only [Matrix.mul_assoc]
          _ = Vᴴ * (weylOp (w₀ α).1)ᴴ * weylOp (w₀ (α + 1)).1 * V := by
              rw [weylOp_conjTranspose_mul_self, Matrix.mul_one]
    simp_rw [heq_f, hB_factor]
    have hmap : (List.ofFn fun α : Fin (m + 1) ↦
        ((K : ℂ)⁻¹ *
          ((Real.sqrt (S.prob (η₀ + (w₀ α).1) * S.prob (η₀ + (w₀ (α + 1)).1)) : ℝ) : ℂ) *
          (star (c α) * c (α + 1))) •
          (Vᴴ * (weylOp (w₀ α).1)ᴴ * weylOp (w₀ (α + 1)).1 * V)) =
        (List.ofFn fun α : Fin (m + 1) ↦
          (((K : ℂ)⁻¹ *
            ((Real.sqrt (S.prob (η₀ + (w₀ α).1) * S.prob (η₀ + (w₀ (α + 1)).1)) : ℝ) : ℂ) *
            (star (c α) * c (α + 1))),
            Vᴴ * (weylOp (w₀ α).1)ᴴ * weylOp (w₀ (α + 1)).1 * V)).map
          fun p ↦ p.1 • p.2 := by
      rw [List.map_ofFn]
      rfl
    rw [hmap, list_prod_smul, List.map_ofFn, List.map_ofFn]
    simp only [Function.comp_def, Fin.prod_ofFn]
    rw [list_prod_encodeIso_weylOp_perp S m w₀, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, ← S.toQECSystem_codeDim, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      prod_cycle_sqrt_mul _ (fun α ↦ S.prob_nonneg _), prod_cycle_star_mul c hc_norm, mul_one,
      Fin.prod_univ_succ, hw₀_0, ZeroMemClass.coe_zero, add_zero]
    have hprod_w' : (∏ j : Fin m, (S.prob (η₀ + (w₀ j.succ).1) : ℂ)) =
        ∏ j : Fin m, (S.prob (η₀ + (w' j).1) : ℂ) :=
      Finset.prod_congr rfl fun j _ ↦ by rw [hw₀_succ j]
    rw [hprod_w']
    change _ = _ * (K : ℂ)
    ring
  rw [hsum_eq]
  refine Finset.sum_bij (fun p _ ↦ ((submoduleCycleEquiv (symplecticPerp S.M)).symm p).1)
    (fun p _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ((submoduleCycleEquiv (symplecticPerp S.M)).symm p).2⟩)
    (fun p₁ _ p₂ _ h ↦ (submoduleCycleEquiv (symplecticPerp S.M)).symm.injective (Subtype.ext h))
    (fun f hf ↦ ?_) (fun _ _ ↦ rfl)
  refine ⟨submoduleCycleEquiv (symplecticPerp S.M) ⟨f, (Finset.mem_filter.mp hf).2⟩,
    Finset.mem_univ _, ?_⟩
  simp

end

end StabilizerQECSystem

end Papers.arxiv_2312_16991
