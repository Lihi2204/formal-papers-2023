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

public import Papers.arxiv_2312_16991.Defs

import PaperLib.InformationTheory.Quantum.ArakiLiebBhattacharyya
import PaperLib.InformationTheory.QuantumEntropy.DataProcessing
import PaperLib.InformationTheory.QuantumEntropy.StrongSubadditivity
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Coherent Information, CPTP Monotonicity, and Petz Recovery Lower Bound

Formalizes the exact identity relating AQEC relative entropy `S(Λ + B ‖ Λ)` to coherent
information (`Lemma 0`), purification duality between the environment and post-error states, the
value range `0 ≤ S(Λ + B ‖ Λ) ≤ 2 log K`, CPTP monotonicity of Umegaki relative entropy and
coherent information data processing, the explicit Barnum–Knill / Petz transpose recovery channel,
and the finite-size entanglement fidelity lower bound
`1 - √(2 S(Λ + B ‖ Λ)) ≤ F_e(R_Petz ∘ N ∘ E)`. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_16991.QECSystem.coherentInformation_bounds`,
  `QECSystem.vonNeumannEntropy_envState_eq_postErrorState`,
  `QECSystem.coherentInformation_eq_ancillaEnv_sub_env`,
  `QECSystem.aqecRelativeEntropy_eq_neg_coherentInformation_add_log`,
  `QECSystem.aqecRelativeEntropy_le_two_mul_log`
- `Papers.arxiv_2312_16991.QuantumChannel.relativeEntropy_apply_le`,
  `Papers.arxiv_2312_16991.QuantumChannel.coherentInformation_tensorLeft_le`,
  `Papers.arxiv_2312_16991.QECSystem.coherentInformation_recovery_le`
- `Papers.arxiv_2312_16991.QECSystem.petzKraus`,
  `Papers.arxiv_2312_16991.QECSystem.petzRecoveryChannel`,
  `Papers.arxiv_2312_16991.QECSystem.exp_neg_aqecRelativeEntropy_le_entanglementFidelity_petz`,
  `Papers.arxiv_2312_16991.QECSystem.one_sub_sqrt_two_mul_aqecRelativeEntropy_le_petz`,
  `Papers.arxiv_2312_16991.QECSystem.exists_recovery_entanglementFidelity_ge`,
  `Papers.arxiv_2312_16991.QECSystem.exists_logical_recovery_entanglementFidelity_ge`

## Source correspondence

Corresponds to Yuanchen Zhao and Dong E. Liu, *"Extracting Error Thresholds through the Framework
of Approximate Quantum Error Correction Condition"*, `arXiv:2312.16991v1`, Main Text Eqs. (3)–(5)
and Supplemental Information Sec. SI (Lemma 0, Eqs. S7–S15).
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2312_16991

/-! ### Section 1: Lemma 0, Purification Duality, and AQEC Relative Entropy Range -/

namespace QECSystem

variable (S : QECSystem)

/-- Coherent information bounds `-log K ≤ I_c ≤ log K`. -/
theorem coherentInformation_bounds :
    -Real.log S.codeDim ≤ S.coherentInformation ∧
      S.coherentInformation ≤ Real.log S.codeDim := by
  have hρ := S.isDensityMatrix_postErrorState
  have hA : S.postErrorState.partialTraceRight.vonNeumannEntropy = Real.log S.codeDim := by
    rw [S.partialTraceRight_postErrorState, S.vonNeumannEntropy_maxMixedLogical]
  have hsub := hρ.posSemidef.vonNeumannEntropy_le_partialTraceRight_add_partialTraceLeft hρ.trace
  have hal := hρ.vonNeumannEntropy_partialTraceLeft_le_add
  rw [S.coherentInformation_def]
  exact ⟨by linarith, by linarith⟩

private def stinespringGram : Matrix S.Q (S.ErrIdx × S.CodeIdx) ℂ :=
  Matrix.of fun x p ↦ (((Real.sqrt S.codeDim)⁻¹ : ℝ) : ℂ) * (S.kraus p.1 * S.encodeIso) x p.2

private lemma ofReal_inv_sqrt_codeDim_mul_self :
    (((Real.sqrt S.codeDim)⁻¹ : ℝ) : ℂ) * (((Real.sqrt S.codeDim)⁻¹ : ℝ) : ℂ) =
      (S.codeDim : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_inv, Complex.ofReal_natCast]

private lemma conjTranspose_mul_stinespringGram :
    (S.stinespringGram)ᴴ * S.stinespringGram = S.aqecTotalMatrix := by
  ext ⟨u, q₁⟩ ⟨v, q₂⟩
  have hassoc : S.encodeIsoᴴ * (S.kraus u)ᴴ * S.kraus v * S.encodeIso =
      (S.kraus u * S.encodeIso)ᴴ * (S.kraus v * S.encodeIso) := by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [S.aqecTotalMatrix_apply, hassoc, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [stinespringGram, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul,
    RCLike.star_def, Complex.conj_ofReal]
  linear_combination
    (starRingEnd ℂ) ((S.kraus u * S.encodeIso) x q₁) * (S.kraus v * S.encodeIso) x q₂ *
      S.ofReal_inv_sqrt_codeDim_mul_self

private lemma stinespringGram_mul_conjTranspose :
    S.stinespringGram * (S.stinespringGram)ᴴ = S.postErrorState.partialTraceLeft := by
  ext x₁ x₂
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.partialTraceLeft_apply]
  simp_rw [S.postErrorState_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [stinespringGram, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul,
    RCLike.star_def, Complex.conj_ofReal]
  linear_combination
    (S.kraus u * S.encodeIso) x₁ q * (starRingEnd ℂ) ((S.kraus u * S.encodeIso) x₂ q) *
      S.ofReal_inv_sqrt_codeDim_mul_self

private lemma vonNeumannEntropy_aqecTotalMatrix_eq_partialTraceLeft :
    S.aqecTotalMatrix.vonNeumannEntropy =
      S.postErrorState.partialTraceLeft.vonNeumannEntropy := by
  rw [← S.conjTranspose_mul_stinespringGram, ← S.stinespringGram_mul_conjTranspose,
    Matrix.vonNeumannEntropy_conjTranspose_mul_self]

/-- Purification duality between the reduced environment state and the joint post-error state:
`S(ρ_E) = S(ρ_AQ)` (SI Eqs. S9–S10). -/
theorem vonNeumannEntropy_envState_eq_postErrorState :
    S.envState.vonNeumannEntropy = S.postErrorState.vonNeumannEntropy := by
  let M : Matrix (S.CodeIdx × S.Q) S.ErrIdx ℂ :=
    Matrix.of fun qx u ↦ S.stinespringGram qx.2 (u, qx.1)
  have hMMH : M * Mᴴ = S.postErrorState := by
    ext ⟨q₁, x₁⟩ ⟨q₂, x₂⟩
    rw [Matrix.mul_apply, S.postErrorState_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [M, stinespringGram, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul,
      RCLike.star_def, Complex.conj_ofReal]
    linear_combination
      (S.kraus u * S.encodeIso) x₁ q₁ * (starRingEnd ℂ) ((S.kraus u * S.encodeIso) x₂ q₂) *
        S.ofReal_inv_sqrt_codeDim_mul_self
  have hMHM : Mᴴ * M = S.envStateᵀ := by
    ext u v
    have hassoc : S.encodeIsoᴴ * (S.kraus u)ᴴ * S.kraus v * S.encodeIso =
        (S.kraus u * S.encodeIso)ᴴ * (S.kraus v * S.encodeIso) := by
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.transpose_apply, S.envState_apply,
      S.aqecLambdaScalar_eq_trace_encodeIso, hassoc, Matrix.trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [M, stinespringGram, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul,
      RCLike.star_def, Complex.conj_ofReal]
    linear_combination
      (starRingEnd ℂ) ((S.kraus u * S.encodeIso) x q) * (S.kraus v * S.encodeIso) x q *
        S.ofReal_inv_sqrt_codeDim_mul_self
  rw [← Matrix.vonNeumannEntropy_transpose S.envState,
    ← hMHM, ← hMMH, Matrix.vonNeumannEntropy_conjTranspose_mul_self]

/-- Purification duality `I_c = S(ρ_AE) - S(ρ_E)`. -/
theorem coherentInformation_eq_ancillaEnv_sub_env :
    S.coherentInformation =
      S.ancillaEnvState.vonNeumannEntropy - S.envState.vonNeumannEntropy := by
  have hAE : S.ancillaEnvState.vonNeumannEntropy =
      S.postErrorState.partialTraceLeft.vonNeumannEntropy := by
    rw [← Matrix.vonNeumannEntropy_transpose S.ancillaEnvState,
      ← S.aqecTotalMatrix_eq_transpose_ancillaEnvState,
      S.vonNeumannEntropy_aqecTotalMatrix_eq_partialTraceLeft]
  rw [S.coherentInformation_def, hAE, S.vonNeumannEntropy_envState_eq_postErrorState]

private lemma aqecLambdaMatrix_eq_envState_transpose_kronecker :
    S.aqecLambdaMatrix =
      S.envStateᵀ ⊗ₖ ((S.codeDim : ℝ)⁻¹ • (1 : Matrix S.CodeIdx S.CodeIdx ℂ)) := by
  ext ⟨u, q₁⟩ ⟨v, q₂⟩
  rw [S.aqecLambdaMatrix_apply, Matrix.kronecker_apply, Matrix.transpose_apply, S.envState_apply,
    Matrix.smul_apply, Matrix.one_apply, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_inv,
    RCLike.ofReal_natCast]
  by_cases hq : q₁ = q₂
  · subst hq; simp [mul_comm]
  · simp [hq]

/-- Exact identity `S(Λ + B ‖ Λ) = -I_c + log K` relating the AQEC relative entropy to coherent
information and code subspace dimension. -/
theorem aqecRelativeEntropy_eq_neg_coherentInformation_add_log :
    S.aqecRelativeEntropy = -S.coherentInformation + Real.log S.codeDim := by
  have htot := S.isDensityMatrix_aqecTotalMatrix
  have henvT_psd : (S.envStateᵀ).PosSemidef := S.isDensityMatrix_envState.posSemidef.transpose
  have hc_pos : 0 < (S.codeDim : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr S.codeDim_pos)
  have hker := S.ker_aqecLambdaMatrix_le_ker_aqecTotalMatrix
  have hrel := S.coe_aqecRelativeEntropy
  rw [htot.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker,
    EReal.coe_eq_coe_iff] at hrel
  have hker_kron : LinearMap.ker
      (S.envStateᵀ ⊗ₖ ((S.codeDim : ℝ)⁻¹ • (1 : Matrix S.CodeIdx S.CodeIdx ℂ))).mulVecLin ≤
      LinearMap.ker S.aqecTotalMatrix.mulVecLin := by
    rwa [← S.aqecLambdaMatrix_eq_envState_transpose_kronecker]
  have hlog_pair := htot.posSemidef.re_trace_mul_cfc_log_kronecker_smul_one
    henvT_psd hc_pos hker_kron
  rw [← S.aqecLambdaMatrix_eq_envState_transpose_kronecker, S.partialTraceRight_aqecTotalMatrix,
    htot.re_trace, mul_one, Real.log_inv] at hlog_pair
  have henv_log : RCLike.re (S.envStateᵀ * cfc Real.log S.envStateᵀ).trace =
      -S.postErrorState.vonNeumannEntropy := by
    linarith [henvT_psd.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
      Matrix.vonNeumannEntropy_transpose S.envState,
      S.vonNeumannEntropy_envState_eq_postErrorState]
  rw [hrel, hlog_pair, henv_log, S.vonNeumannEntropy_aqecTotalMatrix_eq_partialTraceLeft,
    S.coherentInformation_def]
  ring

/-- Upper bound `S(Λ + B ‖ Λ) ≤ 2 log K` on AQEC relative entropy. -/
theorem aqecRelativeEntropy_le_two_mul_log :
    S.aqecRelativeEntropy ≤ 2 * Real.log S.codeDim := by
  linarith [S.aqecRelativeEntropy_eq_neg_coherentInformation_add_log,
    S.coherentInformation_bounds.1]

end QECSystem

/-! ### Section 2: CPTP Monotonicity and Coherent Information Data Processing -/

/-- **Quantum data processing inequality for CPTP channels**: applying any quantum channel `Φ`
cannot increase Umegaki relative entropy between positive semidefinite matrices. -/
theorem QuantumChannel.relativeEntropy_apply_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : QuantumChannel m n) {ρ σ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    Matrix.relativeEntropy (Φ.apply ρ) (Φ.apply σ) ≤ Matrix.relativeEntropy ρ σ := by
  rw [← Φ.partialTraceLeft_stinespringIso_conj ρ, ← Φ.partialTraceLeft_stinespringIso_conj σ]
  exact (Matrix.relativeEntropy_partialTraceLeft_le
    (hρ.mul_mul_conjTranspose_same Φ.stinespringIso)
    (hσ.mul_mul_conjTranspose_same Φ.stinespringIso)).trans_eq
    (Matrix.relativeEntropy_conj_of_conjTranspose_mul_self Φ.conjTranspose_mul_stinespringIso ρ σ)

private lemma tensorLeft_apply_one_kronecker {k m n : Type*} [Fintype k] [DecidableEq k]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : QuantumChannel m n) (A : Matrix m m ℂ) :
    (Φ.tensorLeft k).apply ((1 : Matrix k k ℂ) ⊗ₖ A) = (1 : Matrix k k ℂ) ⊗ₖ Φ.apply A := by
  ext ⟨a₁, y₁⟩ ⟨a₂, y₂⟩
  rw [QuantumChannel.tensorLeft_apply, Matrix.kronecker_apply, Φ.apply_apply]
  simp only [Matrix.kronecker_apply, Matrix.one_apply]
  by_cases ha : a₁ = a₂
  · subst ha; simp
  · simp [ha]

private lemma ker_one_kronecker_partialTraceLeft_le {k m : Type*} [Fintype k] [DecidableEq k]
    [Fintype m] {τ : Matrix (k × m) (k × m) ℂ} (hτ : τ.PosSemidef) :
    LinearMap.ker ((1 : Matrix k k ℂ) ⊗ₖ τ.partialTraceLeft).mulVecLin ≤
      LinearMap.ker τ.mulVecLin := by
  intro w hw
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw ⊢
  have hslice_mem : ∀ a : k,
      (fun p : k × m ↦ if p.1 = a then w (a, p.2) else 0) ∈ LinearMap.ker τ.mulVecLin := by
    intro a
    set va : m → ℂ := fun x ↦ w (a, x)
    have hva : τ.partialTraceLeft *ᵥ va = 0 := by
      ext x
      have hwx := congr_fun hw (a, x)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
        Matrix.one_apply, Pi.zero_apply] at hwx ⊢
      rw [Finset.sum_eq_single a] at hwx
      · simpa [va] using hwx
      · intro b _ hb; simp [hb.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hdot_sum : star va ⬝ᵥ (τ.partialTraceLeft *ᵥ va) =
        ∑ b : k, star (fun p : k × m ↦ if p.1 = b then va p.2 else 0) ⬝ᵥ
          (τ *ᵥ fun p : k × m ↦ if p.1 = b then va p.2 else 0) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.partialTraceLeft_apply, Pi.star_apply]
      trans ∑ x : m, ∑ y : m, ∑ b : k, star (va x) * (τ (b, x) (b, y) * va y)
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by rw [Finset.sum_mul, Finset.mul_sum]
      · conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
        · simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_eq_single b]
          · simp
          · intro c _ hc; simp [hc]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro c _ hc; simp [hc]
        · intro h; exact (h (Finset.mem_univ _)).elim
    have hzero_sum : ∑ b : k, star (fun p : k × m ↦ if p.1 = b then va p.2 else 0) ⬝ᵥ
        (τ *ᵥ fun p : k × m ↦ if p.1 = b then va p.2 else 0) = 0 := by
      rw [← hdot_sum, hva, dotProduct_zero]
    have hua_dot := (Finset.sum_eq_zero_iff_of_nonneg
      (fun b _ ↦ hτ.dotProduct_mulVec_nonneg _)).mp hzero_sum a (Finset.mem_univ a)
    exact LinearMap.mem_ker.mpr (hτ.dotProduct_mulVec_zero_iff.mp hua_dot)
  have hw_eq : w = ∑ a : k, fun p : k × m ↦ if p.1 = a then w (a, p.2) else 0 := by
    ext ⟨b, x⟩
    rw [Finset.sum_apply, Finset.sum_eq_single b]
    · simp
    · intro a _ ha; simp [ha.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hw_eq]
  exact LinearMap.mem_ker.mp (Submodule.sum_mem _ fun a _ ↦ hslice_mem a)

private lemma relativeEntropy_one_kronecker_partialTraceLeft {k m : Type*}
    [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m]
    {τ : Matrix (k × m) (k × m) ℂ} (hτ : τ.PosSemidef) :
    Matrix.relativeEntropy τ ((1 : Matrix k k ℂ) ⊗ₖ τ.partialTraceLeft) =
      ((τ.partialTraceLeft.vonNeumannEntropy - τ.vonNeumannEntropy : ℝ) : EReal) := by
  let e : m × k ≃ k × m := Equiv.prodComm m k
  have hτ_swap : (τ.submatrix e e).PosSemidef := hτ.submatrix e
  have hptr_swap : (τ.submatrix e e).partialTraceRight = τ.partialTraceLeft := by
    ext x y; simp [Matrix.partialTraceRight_apply, Matrix.partialTraceLeft_apply, e]
  have hkron_swap : ((1 : Matrix k k ℂ) ⊗ₖ τ.partialTraceLeft).submatrix e e =
      τ.partialTraceLeft ⊗ₖ ((1 : ℝ) • (1 : Matrix k k ℂ)) := by
    ext ⟨x₁, a₁⟩ ⟨x₂, a₂⟩; simp [e, Matrix.one_apply, mul_comm]
  have hker_swap : LinearMap.ker
      (τ.partialTraceLeft ⊗ₖ ((1 : ℝ) • (1 : Matrix k k ℂ))).mulVecLin ≤
      LinearMap.ker (τ.submatrix e e).mulVecLin := by
    rw [← hkron_swap, ← not_not (a := LinearMap.ker _ ≤ LinearMap.ker _),
      ← Matrix.relativeEntropy_eq_top_iff, Matrix.relativeEntropy_submatrix_equiv e,
      Matrix.relativeEntropy_eq_top_iff, not_not]
    exact ker_one_kronecker_partialTraceLeft_le hτ
  rw [← Matrix.relativeEntropy_submatrix_equiv e τ, hkron_swap,
    hτ_swap.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker_swap,
    Matrix.vonNeumannEntropy_submatrix_equiv e τ,
    hτ_swap.re_trace_mul_cfc_log_kronecker_smul_one hτ.partialTraceLeft zero_lt_one hker_swap,
    hptr_swap, Real.log_one, zero_mul, add_zero]
  congr 1
  linarith [hτ.partialTraceLeft.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log]

/-- **Quantum data processing for coherent information**: for any bipartite positive semidefinite
matrix `τ` on `k × m` and any quantum channel `Φ : QuantumChannel m n`, applying `id_k ⊗ Φ`
cannot increase `S(Tr₁ τ) - S(τ)`. -/
theorem QuantumChannel.coherentInformation_tensorLeft_le {k m n : Type*}
    [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : QuantumChannel m n) {τ : Matrix (k × m) (k × m) ℂ} (hτ : τ.PosSemidef) :
    ((Φ.tensorLeft k).apply τ).partialTraceLeft.vonNeumannEntropy -
      ((Φ.tensorLeft k).apply τ).vonNeumannEntropy ≤
      τ.partialTraceLeft.vonNeumannEntropy - τ.vonNeumannEntropy := by
  have hτ' : ((Φ.tensorLeft k).apply τ).PosSemidef := (Φ.tensorLeft k).posSemidef_apply hτ
  have h1_psd : ((1 : Matrix k k ℂ) ⊗ₖ τ.partialTraceLeft).PosSemidef :=
    Matrix.PosDef.one.posSemidef.kronecker hτ.partialTraceLeft
  have hmono := (Φ.tensorLeft k).relativeEntropy_apply_le hτ h1_psd
  rw [tensorLeft_apply_one_kronecker, ← Φ.partialTraceLeft_tensorLeft k τ,
    relativeEntropy_one_kronecker_partialTraceLeft hτ',
    relativeEntropy_one_kronecker_partialTraceLeft hτ, EReal.coe_le_coe_iff] at hmono
  exact hmono

/-- Applying any recovery channel `R : QuantumChannel S.Q M` to the physical register of
`S.postErrorState` cannot increase coherent information. -/
theorem QECSystem.coherentInformation_recovery_le (S : QECSystem) {M : Type*}
    [Fintype M] [DecidableEq M] (R : QuantumChannel S.Q M) :
    ((R.tensorLeft S.CodeIdx).apply S.postErrorState).partialTraceLeft.vonNeumannEntropy -
      ((R.tensorLeft S.CodeIdx).apply S.postErrorState).vonNeumannEntropy ≤
      S.coherentInformation := by
  rw [S.coherentInformation_def]
  exact R.coherentInformation_tensorLeft_le S.isDensityMatrix_postErrorState.posSemidef

/-! ### Section 3: Petz Transpose Recovery Channel and Finite-Size Lower Bound -/

private def petzInvSqrtFun (x : ℝ) : ℝ := if 0 < x then (Real.sqrt x)⁻¹ else 0

private def petzSuppFun (x : ℝ) : ℝ := if 0 < x then (1 : ℝ) else 0

private lemma cfc_sqrt_mul_self_of_posSemidef {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℂ} (hA : A.PosSemidef) :
    cfc Real.sqrt A * cfc Real.sqrt A = A := by
  rw [← cfc_mul Real.sqrt Real.sqrt A (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)]
  have hc : cfc (fun x : ℝ ↦ Real.sqrt x * Real.sqrt x) A = cfc (fun x : ℝ ↦ x) A := by
    refine cfc_congr fun x hx ↦ ?_
    rw [hA.1.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
  rw [hc, cfc_id' ℝ A hA.1.isSelfAdjoint]

private lemma cfc_sqrt_eq_of_posSemidef_mul_self {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M A : Matrix κ κ ℂ} (hM : M.PosSemidef) (hMA : M * M = A) :
    cfc Real.sqrt A = M := by
  have hM_sq : M * M = cfc (fun x : ℝ ↦ x * x) M := by
    conv_lhs => rw [← cfc_id' ℝ M hM.1.isSelfAdjoint]
    rw [← cfc_mul (fun x : ℝ ↦ x) (fun x : ℝ ↦ x) M
      (M.finite_real_spectrum.continuousOn _) (M.finite_real_spectrum.continuousOn _)]
  rw [← hMA, hM_sq, ← cfc_comp' Real.sqrt (fun x : ℝ ↦ x * x) M
    ((M.finite_real_spectrum.image _).continuousOn _)
    (M.finite_real_spectrum.continuousOn _) hM.1.isSelfAdjoint]
  have hcongr : cfc (fun x : ℝ ↦ Real.sqrt (x * x)) M = cfc (fun x : ℝ ↦ x) M := by
    refine cfc_congr fun x hx ↦ ?_
    rw [hM.1.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact Real.sqrt_mul_self (hM.eigenvalues_nonneg i)
  rw [hcongr, cfc_id' ℝ M hM.1.isSelfAdjoint]

private lemma posSemidef_cfc_nonneg {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℂ) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (cfc f A).PosSemidef := by
  by_cases hA : A.IsHermitian
  · set R : Matrix κ κ ℂ := cfc (fun x ↦ Real.sqrt (f x)) A
    have hRH : Rᴴ = R :=
      Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate (fun x ↦ Real.sqrt (f x)) A)
    have hRR : Rᴴ * R = cfc f A := by
      rw [hRH, ← cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
        (A.finite_real_spectrum.continuousOn _)]
      exact cfc_congr fun x _ ↦ Real.mul_self_sqrt (hf x)
    rw [← hRR]; exact Matrix.posSemidef_conjTranspose_mul_self R
  · rw [cfc_apply_of_not_predicate A (mt Matrix.isHermitian_iff_isSelfAdjoint.mpr hA)]
    exact Matrix.PosSemidef.zero

private lemma eq_zero_of_mul_conjTranspose_eq_zero {α β : Type*} [Fintype β]
    {X : Matrix α β ℂ} (h : X * Xᴴ = 0) : X = 0 := by
  ext i j
  have hdiag := congrArg Complex.re (congr_fun₂ h i i)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply, Complex.re_sum,
    Complex.zero_re] at hdiag
  have hterm : ∀ k : β, (X i k * star (X i k)).re = ‖X i k‖ ^ 2 := fun k ↦ by
    rw [mul_comm, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  simp_rw [hterm] at hdiag
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ ↦ sq_nonneg ‖X i k‖)).mp hdiag j (Finset.mem_univ j)))

private lemma one_sub_sqrt_two_mul_le_exp_neg {x : ℝ} (hx : 0 ≤ x) :
    1 - Real.sqrt (2 * x) ≤ Real.exp (-x) := by
  by_cases ht1 : 1 ≤ Real.sqrt (2 * x)
  · linarith [Real.exp_pos (-x)]
  · push Not at ht1
    have htsq : Real.sqrt (2 * x) ^ 2 = 2 * x := Real.sq_sqrt (by positivity)
    have hxt : x ≤ Real.sqrt (2 * x) := by nlinarith [Real.sqrt_nonneg (2 * x)]
    linarith [Real.add_one_le_exp (-x)]

namespace QECSystem

variable (S : QECSystem)

/-- Kraus operators of the Barnum–Knill / Petz transpose recovery channel on `Option S.ErrIdx`:
`some u` acts by `K⁻¹/² P Eᵤᴴ ρ_Q⁻¹/²` on the support of `ρ_Q = Tr_A(ρ_AQ)`, and `none` projects
onto the kernel complement `1 - Π_{supp(ρ_Q)}`. -/
def petzKraus : Option S.ErrIdx → Matrix S.Q S.Q ℂ
  | none =>
      1 - cfc (fun x : ℝ ↦ if 0 < x then (1 : ℝ) else 0) S.postErrorState.partialTraceLeft
  | some u =>
      (((Real.sqrt S.codeDim)⁻¹ : ℝ) : ℂ) •
        (S.codeProj * (S.kraus u)ᴴ *
          cfc (fun x : ℝ ↦ if 0 < x then (Real.sqrt x)⁻¹ else 0)
            S.postErrorState.partialTraceLeft)

/-- Evaluation of `petzKraus` at `none`. -/
@[simp, grind =]
theorem petzKraus_none :
    S.petzKraus none =
      1 - cfc (fun x : ℝ ↦ if 0 < x then (1 : ℝ) else 0) S.postErrorState.partialTraceLeft := by
  rfl

/-- Evaluation of `petzKraus` at `some u`. -/
@[simp, grind =]
theorem petzKraus_some (u : S.ErrIdx) :
    S.petzKraus (some u) =
      (((Real.sqrt S.codeDim)⁻¹ : ℝ) : ℂ) •
        (S.codeProj * (S.kraus u)ᴴ *
          cfc (fun x : ℝ ↦ if 0 < x then (Real.sqrt x)⁻¹ else 0)
            S.postErrorState.partialTraceLeft) := by
  rfl

private lemma cfc_petzInvSqrt_mul_self :
    let σQ := S.postErrorState.partialTraceLeft
    cfc petzInvSqrtFun σQ * σQ * cfc petzInvSqrtFun σQ = cfc petzSuppFun σQ := by
  intro σQ
  have hσQ := S.isDensityMatrix_postErrorState.posSemidef.partialTraceLeft
  conv_lhs => arg 1; arg 2; rw [← cfc_id' ℝ σQ hσQ.1.isSelfAdjoint]
  rw [← cfc_mul petzInvSqrtFun (fun x : ℝ ↦ x) σQ
      (σQ.finite_real_spectrum.continuousOn _) (σQ.finite_real_spectrum.continuousOn _),
    ← cfc_mul _ petzInvSqrtFun σQ
      (σQ.finite_real_spectrum.continuousOn _) (σQ.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  dsimp only [petzInvSqrtFun, petzSuppFun]
  split_ifs with hpos
  · calc (Real.sqrt x)⁻¹ * x * (Real.sqrt x)⁻¹
        = x * ((Real.sqrt x)⁻¹ * (Real.sqrt x)⁻¹) := by ring
      _ = 1 := by rw [← mul_inv, Real.mul_self_sqrt hpos.le, mul_inv_cancel₀ hpos.ne']
  · simp

private lemma one_sub_cfc_petzSupp_idem :
    let σQ := S.postErrorState.partialTraceLeft
    (1 - cfc petzSuppFun σQ)ᴴ * (1 - cfc petzSuppFun σQ) = 1 - cfc petzSuppFun σQ := by
  intro σQ
  have hσQ := S.isDensityMatrix_postErrorState.posSemidef.partialTraceLeft
  have hH : (cfc petzSuppFun σQ)ᴴ = cfc petzSuppFun σQ :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate petzSuppFun σQ)
  have hsub : 1 - cfc petzSuppFun σQ = cfc (fun x : ℝ ↦ 1 - petzSuppFun x) σQ := by
    rw [cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) petzSuppFun σQ
      (σQ.finite_real_spectrum.continuousOn _) (σQ.finite_real_spectrum.continuousOn _),
      cfc_const_one ℝ σQ hσQ.1.isSelfAdjoint]
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH, hsub,
    ← cfc_mul _ _ σQ (σQ.finite_real_spectrum.continuousOn _)
      (σQ.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  dsimp only [petzSuppFun]; split_ifs <;> norm_num

/-- Trace-preservation identity `∑ o, (petzKraus o)ᴴ * petzKraus o = 1`. -/
theorem sum_conjTranspose_mul_petzKraus :
    ∑ o : Option S.ErrIdx, (S.petzKraus o)ᴴ * S.petzKraus o = 1 := by
  set σQ := S.postErrorState.partialTraceLeft
  set invSqrt := cfc petzInvSqrtFun σQ
  set suppProj := cfc petzSuppFun σQ
  have hinvH : invSqrtᴴ = invSqrt :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate petzInvSqrtFun σQ)
  rw [Fintype.sum_option]
  change (1 - suppProj)ᴴ * (1 - suppProj) +
    ∑ u : S.ErrIdx, (S.petzKraus (some u))ᴴ * S.petzKraus (some u) = 1
  have hsome : ∀ u : S.ErrIdx,
      (S.petzKraus (some u))ᴴ * S.petzKraus (some u) =
        invSqrt * (S.kraus u * ((S.codeDim : ℝ)⁻¹ • S.codeProj) * (S.kraus u)ᴴ) * invSqrt := by
    intro u
    change ((((Real.sqrt S.codeDim)⁻¹ : ℝ) : ℂ) • (S.codeProj * (S.kraus u)ᴴ * invSqrt))ᴴ *
        ((((Real.sqrt S.codeDim)⁻¹ : ℝ) : ℂ) • (S.codeProj * (S.kraus u)ᴴ * invSqrt)) = _
    rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, S.ofReal_inv_sqrt_codeDim_mul_self,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hinvH, S.isHermitian_codeProj.eq]
    have hassoc : invSqrt * (S.kraus u * S.codeProj) * (S.codeProj * (S.kraus u)ᴴ * invSqrt) =
        invSqrt * (S.kraus u * S.codeProj * (S.kraus u)ᴴ) * invSqrt := by
      calc invSqrt * (S.kraus u * S.codeProj) * (S.codeProj * (S.kraus u)ᴴ * invSqrt)
          = invSqrt * (S.kraus u * (S.codeProj * S.codeProj) * (S.kraus u)ᴴ) * invSqrt := by
              simp only [Matrix.mul_assoc]
        _ = invSqrt * (S.kraus u * S.codeProj * (S.kraus u)ᴴ) * invSqrt := by
              rw [S.codeProj_mul_self]
    rw [hassoc]; ext x y; simp [RCLike.real_smul_eq_coe_mul]
  rw [Finset.sum_congr rfl fun u _ ↦ hsome u, ← Matrix.sum_mul, ← Matrix.mul_sum,
    ← S.noiseChannel_apply, ← S.partialTraceLeft_postErrorState]
  have h1 := S.one_sub_cfc_petzSupp_idem
  have h2 := S.cfc_petzInvSqrt_mul_self
  dsimp only at h1 h2
  rw [h1, h2, sub_add_cancel]

/-- Explicit Barnum–Knill / Petz transpose CPTP recovery channel `R_Petz : Q → Q`. -/
def petzRecoveryChannel : QuantumChannel S.Q S.Q :=
  QuantumChannel.ofKraus S.petzKraus S.sum_conjTranspose_mul_petzKraus

/-- Definitional expansion of `QECSystem.petzRecoveryChannel`. -/
theorem petzRecoveryChannel_def :
    S.petzRecoveryChannel =
      QuantumChannel.ofKraus S.petzKraus S.sum_conjTranspose_mul_petzKraus := by
  rfl

/-- Action of `petzRecoveryChannel` via `petzKraus`. -/
@[simp, grind =]
theorem petzRecoveryChannel_apply (ρ : Matrix S.Q S.Q ℂ) :
    S.petzRecoveryChannel.apply ρ =
      ∑ o : Option S.ErrIdx, S.petzKraus o * ρ * (S.petzKraus o)ᴴ := by
  rw [petzRecoveryChannel_def, QuantumChannel.ofKraus_apply]

/-- Exponential AQEC relative-entropy lower bound on Petz recovery entanglement fidelity:
`exp (-S(Λ + B ‖ Λ)) ≤ F_e(R_Petz ∘ N ∘ E)`. -/
theorem exp_neg_aqecRelativeEntropy_le_entanglementFidelity_petz :
    Real.exp (-S.aqecRelativeEntropy) ≤ S.entanglementFidelity S.petzRecoveryChannel := by
  set σQ := S.postErrorState.partialTraceLeft
  set invSqrt := cfc petzInvSqrtFun σQ
  set suppProj := cfc petzSuppFun σQ
  set T := S.stinespringGram
  set M : Matrix (S.ErrIdx × S.CodeIdx) (S.ErrIdx × S.CodeIdx) ℂ := Tᴴ * invSqrt * T
  have hσQ := S.isDensityMatrix_postErrorState.posSemidef.partialTraceLeft
  have hinv_psd : invSqrt.PosSemidef :=
    posSemidef_cfc_nonneg σQ fun x ↦ by dsimp only [petzInvSqrtFun]; split_ifs <;> positivity
  have hM_psd : M.PosSemidef := by simpa [M] using hinv_psd.mul_mul_conjTranspose_same Tᴴ
  have hsupp_T : suppProj * T = T := by
    have hH : (1 - suppProj)ᴴ = 1 - suppProj := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate petzSuppFun σQ)]
    have hsub : 1 - suppProj = cfc (fun x : ℝ ↦ 1 - petzSuppFun x) σQ := by
      rw [cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) petzSuppFun σQ
        (σQ.finite_real_spectrum.continuousOn _) (σQ.finite_real_spectrum.continuousOn _),
        cfc_const_one ℝ σQ hσQ.1.isSelfAdjoint]
    have hprod0 : ((1 - suppProj) * T) * ((1 - suppProj) * T)ᴴ = 0 := by
      calc ((1 - suppProj) * T) * ((1 - suppProj) * T)ᴴ
          = (1 - suppProj) * (T * Tᴴ) * (1 - suppProj) := by
              rw [Matrix.conjTranspose_mul, hH]; simp only [Matrix.mul_assoc]
        _ = (1 - suppProj) * σQ * (1 - suppProj) := by
              dsimp only [T, σQ]; rw [S.stinespringGram_mul_conjTranspose]
        _ = cfc (fun _ : ℝ ↦ (0 : ℝ)) σQ := by
              rw [hsub]
              conv_lhs => arg 1; arg 2; rw [← cfc_id' ℝ σQ hσQ.1.isSelfAdjoint]
              rw [← cfc_mul _ _ σQ (σQ.finite_real_spectrum.continuousOn _)
                  (σQ.finite_real_spectrum.continuousOn _),
                ← cfc_mul _ _ σQ (σQ.finite_real_spectrum.continuousOn _)
                  (σQ.finite_real_spectrum.continuousOn _)]
              refine cfc_congr fun x hx ↦ ?_
              rw [hσQ.1.spectrum_real_eq_range_eigenvalues] at hx
              obtain ⟨i, rfl⟩ := hx
              dsimp only [petzSuppFun]; split_ifs with hp
              · simp
              · simp [le_antisymm (not_lt.mp hp) (hσQ.eigenvalues_nonneg i)]
        _ = 0 := cfc_zero ℝ σQ
    have h0 := eq_zero_of_mul_conjTranspose_eq_zero hprod0
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h0
    exact h0.symm
  have hM_sq : M * M = S.aqecTotalMatrix := by
    have h1 : M * M = Tᴴ * (invSqrt * (T * Tᴴ) * invSqrt) * T := by
      dsimp only [M]; simp only [Matrix.mul_assoc]
    have h2 := S.cfc_petzInvSqrt_mul_self
    dsimp only at h2
    rw [h1, S.stinespringGram_mul_conjTranspose, h2,
      show Tᴴ * suppProj * T = Tᴴ * (suppProj * T) by simp only [Matrix.mul_assoc],
      hsupp_T, S.conjTranspose_mul_stinespringGram]
  have hsqrt_tot : cfc Real.sqrt S.aqecTotalMatrix = M :=
    cfc_sqrt_eq_of_posSemidef_mul_self hM_psd hM_sq
  have henvT_psd : (S.envStateᵀ).PosSemidef := S.isDensityMatrix_envState.posSemidef.transpose
  set Nmat : Matrix S.ErrIdx S.ErrIdx ℂ := cfc Real.sqrt S.envStateᵀ
  set cR : ℝ := (Real.sqrt S.codeDim)⁻¹
  set L : Matrix (S.ErrIdx × S.CodeIdx) (S.ErrIdx × S.CodeIdx) ℂ :=
    Nmat ⊗ₖ (cR • (1 : Matrix S.CodeIdx S.CodeIdx ℂ))
  have hN_psd : Nmat.PosSemidef := posSemidef_cfc_nonneg _ Real.sqrt_nonneg
  have hNN : Nmat * Nmat = S.envStateᵀ := cfc_sqrt_mul_self_of_posSemidef henvT_psd
  have hL_psd : L.PosSemidef :=
    hN_psd.kronecker (Matrix.PosDef.one.posSemidef.smul (by positivity))
  have hL_sq : L * L = S.aqecLambdaMatrix := by
    have hcR_sq : cR * cR = (S.codeDim : ℝ)⁻¹ := by
      dsimp only [cR]; rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    calc L * L
        = (Nmat * Nmat) ⊗ₖ ((cR • (1 : Matrix S.CodeIdx S.CodeIdx ℂ)) *
            (cR • (1 : Matrix S.CodeIdx S.CodeIdx ℂ))) := (Matrix.mul_kronecker_mul _ _ _ _).symm
      _ = S.envStateᵀ ⊗ₖ ((S.codeDim : ℝ)⁻¹ • (1 : Matrix S.CodeIdx S.CodeIdx ℂ)) := by
          rw [hNN, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, hcR_sq]
      _ = S.aqecLambdaMatrix := S.aqecLambdaMatrix_eq_envState_transpose_kronecker.symm
  have hsqrt_lam : cfc Real.sqrt S.aqecLambdaMatrix = L :=
    cfc_sqrt_eq_of_posSemidef_mul_self hL_psd hL_sq
  have hML_tr : (M * L).trace =
      ∑ u : S.ErrIdx, ∑ v : S.ErrIdx, ((cR : ℂ) * M.partialTraceRight u v) * Nmat v u := by
    have hL_kron : L = (cR • Nmat) ⊗ₖ (1 : Matrix S.CodeIdx S.CodeIdx ℂ) := by
      ext ⟨u, q₁⟩ ⟨v, q₂⟩
      by_cases hq : q₁ = q₂
      · subst hq; simp [L, RCLike.real_smul_eq_coe_mul, mul_comm]
      · simp [L, hq]
    rw [hL_kron, ← Matrix.trace_partialTraceRight (M * _),
      Matrix.partialTraceRight_mul_kronecker_one, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply,
      RCLike.real_smul_eq_coe_mul, RCLike.ofReal_eq_complex_ofReal]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  have hM_ptr : ∀ u v : S.ErrIdx,
      (cR : ℂ) * M.partialTraceRight u v =
        (S.codeDim : ℂ)⁻¹ *
          (S.codeProj * S.petzKraus (some u) * S.kraus v * S.codeProj).trace := by
    intro u v
    have hM_entry : ∀ q : S.CodeIdx,
        M (u, q) (v, q) = (S.codeDim : ℂ)⁻¹ *
          (S.encodeIsoᴴ * ((S.kraus u)ᴴ * invSqrt * S.kraus v) * S.encodeIso) q q := by
      intro q
      let T₀ : Matrix S.Q (S.ErrIdx × S.CodeIdx) ℂ :=
        Matrix.of fun x p ↦ (S.kraus p.1 * S.encodeIso) x p.2
      have hT_smul : T = (cR : ℂ) • T₀ := by ext x p; simp [T, T₀, stinespringGram, cR]
      have hM_smul : M = (S.codeDim : ℂ)⁻¹ • (T₀ᴴ * invSqrt * T₀) := by
        dsimp only [M]
        rw [hT_smul, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
        congr 1; exact S.ofReal_inv_sqrt_codeDim_mul_self
      have hT₀_entry : (T₀ᴴ * invSqrt * T₀) (u, q) (v, q) =
          ((S.kraus u * S.encodeIso)ᴴ * invSqrt * (S.kraus v * S.encodeIso)) q q := by
        set Eu := S.kraus u * S.encodeIso
        set Ev := S.kraus v * S.encodeIso
        simp only [T₀, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]; rfl
      rw [hM_smul, Matrix.smul_apply, smul_eq_mul, hT₀_entry, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    have hptr_eq : M.partialTraceRight u v = (S.codeDim : ℂ)⁻¹ *
        (S.encodeIsoᴴ * ((S.kraus u)ᴴ * invSqrt * S.kraus v) * S.encodeIso).trace := by
      rw [Matrix.partialTraceRight_apply, Matrix.trace]
      simp only [Matrix.diag_apply, hM_entry, Finset.mul_sum]
    have hproj_tr : (S.encodeIsoᴴ * ((S.kraus u)ᴴ * invSqrt * S.kraus v) * S.encodeIso).trace =
        (S.codeProj * ((S.kraus u)ᴴ * invSqrt * S.kraus v) * S.codeProj).trace := by
      have hconj : S.codeProj * ((S.kraus u)ᴴ * invSqrt * S.kraus v) * S.codeProj =
          S.encodeIso * (S.encodeIsoᴴ * ((S.kraus u)ᴴ * invSqrt * S.kraus v) * S.encodeIso) *
            S.encodeIsoᴴ := by rw [S.codeProj_def]; simp only [Matrix.mul_assoc]
      rw [hconj, Matrix.trace_conj_of_conjTranspose_mul_self S.isometry]
    have hk_eq : S.codeProj * S.petzKraus (some u) * S.kraus v * S.codeProj =
        (cR : ℂ) • (S.codeProj * ((S.kraus u)ᴴ * invSqrt * S.kraus v) * S.codeProj) := by
      change S.codeProj * ((cR : ℂ) • (S.codeProj * (S.kraus u)ᴴ * invSqrt)) * S.kraus v *
          S.codeProj = _
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
      congr 1
      calc S.codeProj * (S.codeProj * (S.kraus u)ᴴ * invSqrt) * S.kraus v * S.codeProj
          = (S.codeProj * S.codeProj) * ((S.kraus u)ᴴ * invSqrt * S.kraus v) * S.codeProj := by
              simp only [Matrix.mul_assoc]
        _ = S.codeProj * ((S.kraus u)ᴴ * invSqrt * S.kraus v) * S.codeProj := by
              rw [S.codeProj_mul_self]
    rw [hptr_eq, hproj_tr, hk_eq, Matrix.trace_smul, smul_eq_mul]; ring
  have hN_norm_sum : ∑ p : S.ErrIdx × S.ErrIdx, ‖Nmat p.2 p.1‖ ^ 2 = 1 := by
    have htr1 : RCLike.re (Nmatᴴ * Nmat).trace = 1 := by
      rw [hN_psd.isHermitian.eq, hNN, Matrix.trace_transpose, S.isDensityMatrix_envState.re_trace]
    rw [← htr1, Matrix.trace, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, RCLike.re_eq_complex_re,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hA_sum_le : ∑ p : S.ErrIdx × S.ErrIdx,
      ‖(cR : ℂ) * M.partialTraceRight p.1 p.2‖ ^ 2 ≤
      S.entanglementFidelity S.petzRecoveryChannel := by
    rw [S.petzRecoveryChannel_def, S.entanglementFidelity_ofKraus, Fintype.sum_option,
      Fintype.sum_prod_type]
    simp_rw [hM_ptr]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hbhatt :=
    S.isDensityMatrix_aqecTotalMatrix.exp_neg_toReal_relativeEntropy_le_sq_re_trace_sqrt
      S.isDensityMatrix_aqecLambdaMatrix S.ker_aqecLambdaMatrix_le_ker_aqecTotalMatrix
  rw [← S.aqecRelativeEntropy_def, hsqrt_tot, hsqrt_lam] at hbhatt
  have hF_pos :=
    (S.isDensityMatrix_aqecTotalMatrix.neg_two_mul_log_re_trace_sqrt_le_relativeEntropy
      S.isDensityMatrix_aqecLambdaMatrix S.ker_aqecLambdaMatrix_le_ker_aqecTotalMatrix).1
  rw [hsqrt_tot, hsqrt_lam] at hF_pos
  have hre_le : RCLike.re (M * L).trace ≤
      ∑ p : S.ErrIdx × S.ErrIdx, ‖(cR : ℂ) * M.partialTraceRight p.1 p.2‖ * ‖Nmat p.2 p.1‖ := by
    calc RCLike.re (M * L).trace
        ≤ ‖(M * L).trace‖ := RCLike.re_le_norm _
      _ ≤ ∑ u : S.ErrIdx, ‖∑ v : S.ErrIdx, ((cR : ℂ) * M.partialTraceRight u v) * Nmat v u‖ := by
            rw [hML_tr]; exact norm_sum_le _ _
      _ ≤ ∑ u : S.ErrIdx, ∑ v : S.ErrIdx,
            ‖((cR : ℂ) * M.partialTraceRight u v) * Nmat v u‖ :=
            Finset.sum_le_sum fun u _ ↦ norm_sum_le _ _
      _ = ∑ p : S.ErrIdx × S.ErrIdx,
            ‖(cR : ℂ) * M.partialTraceRight p.1 p.2‖ * ‖Nmat p.2 p.1‖ := by
            rw [Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ norm_mul _ _
  have hsq_le : (RCLike.re (M * L).trace) ^ 2 ≤ S.entanglementFidelity S.petzRecoveryChannel := by
    calc (RCLike.re (M * L).trace) ^ 2
        ≤ (∑ p : S.ErrIdx × S.ErrIdx,
            ‖(cR : ℂ) * M.partialTraceRight p.1 p.2‖ * ‖Nmat p.2 p.1‖) ^ 2 :=
          pow_le_pow_left₀ hF_pos.le hre_le 2
      _ ≤ (∑ p : S.ErrIdx × S.ErrIdx, ‖(cR : ℂ) * M.partialTraceRight p.1 p.2‖ ^ 2) *
            (∑ p : S.ErrIdx × S.ErrIdx, ‖Nmat p.2 p.1‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ ≤ S.entanglementFidelity S.petzRecoveryChannel := by
          rw [hN_norm_sum, mul_one]; exact hA_sum_le
  exact hbhatt.trans hsq_le

/-- Finite-size lower bound on physical-output Petz recovery entanglement fidelity:
`1 - √(2 S(Λ + B ‖ Λ)) ≤ F_e(R_Petz ∘ N ∘ E)` (Main Text Eq. 5, SI Eq. S15). -/
theorem one_sub_sqrt_two_mul_aqecRelativeEntropy_le_petz :
    1 - Real.sqrt (2 * S.aqecRelativeEntropy) ≤ S.entanglementFidelity S.petzRecoveryChannel :=
  (one_sub_sqrt_two_mul_le_exp_neg S.aqecRelativeEntropy_nonneg).trans
    S.exp_neg_aqecRelativeEntropy_le_entanglementFidelity_petz

/-- Existence of a physical-output recovery channel `R : Q → Q` satisfying
`1 - √(2 S(Λ + B ‖ Λ)) ≤ F_e(R ∘ N ∘ E) ≤ 1` (Main Text Eq. 5, SI Eq. S15). -/
theorem exists_recovery_entanglementFidelity_ge :
    ∃ R : QuantumChannel S.Q S.Q,
      1 - Real.sqrt (2 * S.aqecRelativeEntropy) ≤ S.entanglementFidelity R ∧
        S.entanglementFidelity R ≤ 1 :=
  ⟨S.petzRecoveryChannel, S.one_sub_sqrt_two_mul_aqecRelativeEntropy_le_petz,
    S.entanglementFidelity_le_one S.petzRecoveryChannel⟩

/-- Existence of a logical-output recovery channel `R : Q → CodeIdx` satisfying
`1 - √(2 S(Λ + B ‖ Λ)) ≤ F_e(R ∘ N ∘ E) ≤ 1` (Main Text Eq. 5, SI Eq. S15). -/
theorem exists_logical_recovery_entanglementFidelity_ge :
    ∃ R : QuantumChannel S.Q S.CodeIdx,
      1 - Real.sqrt (2 * S.aqecRelativeEntropy) ≤ S.logicalEntanglementFidelity R ∧
        S.logicalEntanglementFidelity R ≤ 1 := by
  obtain ⟨q₀⟩ := S.nonemptyCode
  refine ⟨(S.decodeChannel q₀).comp S.petzRecoveryChannel, ?_,
    S.logicalEntanglementFidelity_le_one _⟩
  exact S.one_sub_sqrt_two_mul_aqecRelativeEntropy_le_petz.trans
    (S.entanglementFidelity_le_logicalEntanglementFidelity_decodeChannel q₀ S.petzRecoveryChannel)

end QECSystem

end Papers.arxiv_2312_16991
