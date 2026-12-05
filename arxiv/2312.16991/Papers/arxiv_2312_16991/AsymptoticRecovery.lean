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

public import Papers.arxiv_2312_16991.RecoveryBounds

import PaperLib.InformationTheory.Quantum.ArakiLiebBhattacharyya
import PaperLib.InformationTheory.QuantumEntropy.DataProcessing
import PaperLib.InformationTheory.QuantumEntropy.StrongSubadditivity
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Quantum Fano Bound, Exact Recovery Equivalence, and Asymptotic Recoverability

Formalizes the quantum Fano inequality and finite-size upper bound
`S(Λ + B ‖ Λ) ≤ 2 h_K(1 - F_e(R ∘ N ∘ E))`, the exact Knill–Laflamme recovery equivalence,
asymptotic recoverability below and above the intrinsic error threshold (`Theorem 1`, parts
(1)–(3)), quantitative infidelity scaling for diverging code dimension (`Remark 1`, SI Eq. S19),
concrete non-vacuous QEC family witnesses, and the counterexample refuting the factor-2-omitted
SI Eq. (S18) (`counterexample_si_eq_S18`). Together with `RecoveryBounds`, all results are proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_16991.bellState_vonNeumannEntropy_le_binaryQuantumFano`,
  `QECSystem.aqecRelativeEntropy_le_two_mul_binaryQuantumFano_logical`,
  `QECSystem.aqecRelativeEntropy_le_two_mul_binaryQuantumFano`
- `Papers.arxiv_2312_16991.QuantumChannel.entanglementFidelity_eq_one_iff`,
  `QECSystem.logicalEntanglementFidelity_eq_one_iff`,
  `QECSystem.exists_exact_logical_recovery_iff_aqecRelativeEntropy_eq_zero`,
  `QECSystem.exists_exact_logical_recovery_iff_aqecBMatrix_eq_zero`,
  `QECSystem.exists_exact_logical_recovery_iff_forall_errorOp`
- `Papers.arxiv_2312_16991.exists_logical_recovery_tendsto_entanglementFidelity_one`,
  `exists_recovery_tendsto_entanglementFidelity_one`,
  `not_tendsto_entanglementFidelity_one_of_isAboveIntrinsicThreshold`,
  `not_tendsto_logicalEntanglementFidelity_one_of_isAboveIntrinsicThreshold`,
  `not_tendsto_entanglementFidelity_one_of_not_tendsto_density_zero`,
  `not_tendsto_logicalEntanglementFidelity_one_of_not_tendsto_density_zero`
- `QECSystem.aqecRelativeEntropy_le_two_log_two_add_four_infidelity_mul_log`,
  `eventually_inv_log_codeDim_le_infidelity`, `eventually_const_le_infidelity_of_density_ge`,
  `exists_qec_families_below_and_above_threshold`, `counterexample_si_eq_S18`

## Source correspondence

Corresponds to Yuanchen Zhao and Dong E. Liu, *"Extracting Error Thresholds through the Framework
of Approximate Quantum Error Correction Condition"*, `arXiv:2312.16991v1`, Main Text Eq. (6),
Theorem 1, Remark 1, and Supplemental Information Sec. SI (Theorem 1, Eqs. S16–S19).
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2312_16991

/-! ### Section 1: Quantum Fano Inequality and Finite-Size Upper Bound -/

private lemma mul_eq_zero_of_conj_posSemidef_eq_zero {κ : Type*} [Fintype κ]
    {Q τ : Matrix κ κ ℂ} (hQ : Q.IsHermitian) (hτ : τ.PosSemidef) (h0 : Q * τ * Q = 0) :
    Q * τ = 0 := by
  classical
  have hτQ : τ * Q = 0 := by
    ext i j
    let e : κ → ℂ := fun k ↦ if k = j then 1 else 0
    have hdot : star (Q *ᵥ e) ⬝ᵥ (τ *ᵥ (Q *ᵥ e)) = 0 := by
      calc star (Q *ᵥ e) ⬝ᵥ (τ *ᵥ (Q *ᵥ e))
          = (star e ᵥ* Qᴴ) ⬝ᵥ (τ *ᵥ (Q *ᵥ e)) := by rw [Matrix.star_mulVec]
        _ = star e ⬝ᵥ (Qᴴ *ᵥ (τ *ᵥ (Q *ᵥ e))) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star e ⬝ᵥ ((Q * τ * Q) *ᵥ e) := by
              rw [hQ.eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = 0 := by rw [h0, Matrix.zero_mulVec, dotProduct_zero]
    have hmulv := hτ.dotProduct_mulVec_zero_iff.mp hdot
    rw [Matrix.mulVec_mulVec] at hmulv
    have hi := congr_fun hmulv i
    simpa [e, Matrix.mulVec, dotProduct] using hi
  rw [← Matrix.conjTranspose_conjTranspose (Q * τ), Matrix.conjTranspose_mul,
    hτ.isHermitian.eq, hQ.eq, hτQ, Matrix.conjTranspose_zero]

private def bellBra (m : Type*) [Fintype m] [DecidableEq m] : Matrix Unit (m × m) ℂ :=
  Matrix.of fun _ p ↦ if p.1 = p.2 then (((Real.sqrt (Fintype.card m))⁻¹ : ℝ) : ℂ) else 0

private lemma conjTranspose_mul_bellBra {m : Type*} [Fintype m] [DecidableEq m] :
    (bellBra m)ᴴ * bellBra m = bellState m := by
  have hsq : (((Real.sqrt (Fintype.card m))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (Fintype.card m))⁻¹ : ℝ) : ℂ) = (Fintype.card m : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_inv, Complex.ofReal_natCast]
  ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bellState_apply, Finset.univ_unique,
    PUnit.default_eq_unit, Finset.sum_singleton, bellBra, Matrix.of_apply]
  by_cases h1 : x₁ = y₁ <;> by_cases h2 : x₂ = y₂
  · simp only [h1, h2, and_self, ↓reduceIte, RCLike.star_def, Complex.conj_ofReal]; exact hsq
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

private lemma bellBra_mul_conjTranspose {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m] :
    bellBra m * (bellBra m)ᴴ = 1 := by
  ext ⟨⟩ ⟨⟩
  have htr := (isDensityMatrix_bellState (m := m)).trace
  rw [← conjTranspose_mul_bellBra, Matrix.trace_mul_comm, Matrix.trace] at htr
  simpa [Finset.univ_unique] using htr

private lemma bellState_mul_self {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m] :
    bellState m * bellState m = bellState m := by
  rw [← conjTranspose_mul_bellBra]
  calc ((bellBra m)ᴴ * bellBra m) * ((bellBra m)ᴴ * bellBra m)
      = (bellBra m)ᴴ * (bellBra m * (bellBra m)ᴴ) * bellBra m := by simp only [Matrix.mul_assoc]
    _ = (bellBra m)ᴴ * bellBra m := by rw [bellBra_mul_conjTranspose, Matrix.mul_one]

private lemma vonNeumannEntropy_bellState {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m] :
    (bellState m).vonNeumannEntropy = 0 := by
  rw [← conjTranspose_mul_bellBra, Matrix.vonNeumannEntropy_conjTranspose_mul_self,
    bellBra_mul_conjTranspose, Matrix.vonNeumannEntropy_one]

private lemma bellState_mul_mul_bellState {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix (m × m) (m × m) ℂ) :
    bellState m * X * bellState m = (bellState m * X).trace • bellState m := by
  have hunit : ∀ Y : Matrix Unit Unit ℂ, Y = Y.trace • (1 : Matrix Unit Unit ℂ) := fun Y ↦ by
    ext ⟨⟩ ⟨⟩; simp [Matrix.trace]
  have htr : (bellBra m * X * (bellBra m)ᴴ).trace = (bellState m * X).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, conjTranspose_mul_bellBra,
      Matrix.trace_mul_comm]
  calc bellState m * X * bellState m
      = (bellBra m)ᴴ * (bellBra m * X * (bellBra m)ᴴ) * bellBra m := by
          rw [← conjTranspose_mul_bellBra]; simp only [Matrix.mul_assoc]
    _ = (bellBra m)ᴴ * ((bellState m * X).trace • (1 : Matrix Unit Unit ℂ)) * bellBra m := by
          rw [hunit (bellBra m * X * (bellBra m)ᴴ), htr]
    _ = (bellState m * X).trace • bellState m := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, conjTranspose_mul_bellBra]

private lemma bellState_overlap_bounds_and_eq_iff {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] {τ : Matrix (m × m) (m × m) ℂ} (hτ : τ.IsDensityMatrix) :
    0 ≤ RCLike.re (bellState m * τ).trace ∧
      RCLike.re (bellState m * τ).trace ≤ 1 ∧
      (RCLike.re (bellState m * τ).trace = 1 ↔ τ = bellState m) := by
  set P := bellState m
  set Q : Matrix (m × m) (m × m) ℂ := 1 - P
  have hPH : P.IsHermitian := isDensityMatrix_bellState.isHermitian
  have hQH : Q.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPH.eq]
  have hQ_idem : Q * Q = Q := by
    dsimp only [Q]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, bellState_mul_self,
      sub_self, sub_zero]
  have hPTP_psd : (P * τ * P).PosSemidef := by
    simpa only [hPH.eq] using hτ.posSemidef.mul_mul_conjTranspose_same P
  have hQTQ_psd : (Q * τ * Q).PosSemidef := by
    simpa only [hQH.eq] using hτ.posSemidef.mul_mul_conjTranspose_same Q
  have hPTP_tr : (P * τ * P).trace = (P * τ).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, bellState_mul_self]
  have hQTQ_tr : (Q * τ * Q).trace = 1 - (P * τ).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ_idem]
    dsimp only [Q]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hτ.trace]
  have hF0 : 0 ≤ RCLike.re (P * τ).trace := by
    rw [← hPTP_tr]; exact RCLike.nonneg_iff.mp hPTP_psd.trace_nonneg |>.1
  have hQF0 : 0 ≤ 1 - RCLike.re (P * τ).trace := by
    have hre : RCLike.re (Q * τ * Q).trace = 1 - RCLike.re (P * τ).trace := by
      rw [hQTQ_tr, map_sub, RCLike.one_re]
    rw [← hre]; exact RCLike.nonneg_iff.mp hQTQ_psd.trace_nonneg |>.1
  refine ⟨hF0, by linarith, ⟨fun hF1 ↦ ?_, fun h_eq ↦ ?_⟩⟩
  · have hQ_re0 : RCLike.re (Q * τ * Q).trace = 0 := by
      rw [hQTQ_tr, map_sub, RCLike.one_re, hF1, sub_self]
    have hQτ0 : Q * τ = 0 := mul_eq_zero_of_conj_posSemidef_eq_zero hQH hτ.posSemidef
      (hQTQ_psd.re_trace_eq_zero_iff.mp hQ_re0)
    have hτQ0 : τ * Q = 0 := by
      rw [← hτ.isHermitian.eq, ← hQH.eq, ← Matrix.conjTranspose_mul, hQτ0,
        Matrix.conjTranspose_zero]
    have hτ_eq_PTP : τ = P * τ * P := by
      calc τ = (P + Q) * τ * (P + Q) := by
              rw [add_sub_cancel P 1, Matrix.one_mul, Matrix.mul_one]
        _ = P * τ * P + P * (τ * Q) + (Q * τ) * P + (Q * τ) * Q := by noncomm_ring
        _ = P * τ * P := by simp [hQτ0, hτQ0]
    have htr_one : (P * τ).trace = 1 := by
      have hre_im := RCLike.nonneg_iff.mp hPTP_psd.trace_nonneg
      rw [hPTP_tr] at hre_im; exact Complex.ext hF1 hre_im.2
    rw [hτ_eq_PTP, bellState_mul_mul_bellState, htr_one, one_smul]
  · rw [h_eq, bellState_mul_self, isDensityMatrix_bellState.re_trace]

private lemma cfc_log_smul_proj_add_smul_compl {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Matrix κ κ ℂ} (hP : P.IsHermitian) (hP2 : P * P = P) (a b : ℝ) :
    cfc Real.log (a • P + b • (1 - P)) = Real.log a • P + Real.log b • (1 - P) := by
  have heig : ∀ x ∈ spectrum ℝ P, x = 0 ∨ x = 1 := by
    intro x hx
    rw [hP.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    set f : ℝ → ℝ := fun t ↦ (t * t - t) ^ 2
    have hcfc0 : cfc f P = 0 := by
      have hf_eq : cfc f P = (P * P - P) * (P * P - P) := by
        have hid : P = cfc (fun t : ℝ ↦ t) P := (cfc_id' ℝ P hP.isSelfAdjoint).symm
        conv_rhs =>
          rw [hid, ← cfc_mul _ _ P (P.finite_real_spectrum.continuousOn _)
            (P.finite_real_spectrum.continuousOn _),
            ← cfc_sub _ _ P (P.finite_real_spectrum.continuousOn _)
              (P.finite_real_spectrum.continuousOn _),
            ← cfc_mul _ _ P (P.finite_real_spectrum.continuousOn _)
              (P.finite_real_spectrum.continuousOn _)]
        exact cfc_congr fun t _ ↦ by dsimp only [f]; ring
      rw [hf_eq, hP2, sub_self, Matrix.mul_zero]
    have htr0 : ∑ j : κ, f (hP.eigenvalues j) = 0 := by
      have h := congrArg RCLike.re (hP.trace_cfc f)
      rw [hcfc0, Matrix.trace_zero, map_zero, map_sum] at h
      simpa using h.symm
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp
      htr0 i (Finset.mem_univ i)
    rcases mul_eq_zero.mp (show hP.eigenvalues i * (hP.eigenvalues i - 1) = 0 by
      linarith [sq_eq_zero_iff.mp hterm0]) with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hlin : ∀ c d : ℝ,
      c • P + d • (1 - P) = cfc (fun t : ℝ ↦ (c - d) * t + d) P := fun c d ↦ by
    rw [cfc_add_const d (fun t : ℝ ↦ (c - d) * t) P
        (P.finite_real_spectrum.continuousOn _) hP.isSelfAdjoint,
      cfc_const_mul (c - d) (fun t : ℝ ↦ t) P (P.finite_real_spectrum.continuousOn _),
      cfc_id' ℝ P hP.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
    module
  rw [hlin a b, ← cfc_comp' Real.log (fun t : ℝ ↦ (a - b) * t + b) P
    ((P.finite_real_spectrum.image _).continuousOn _)
    (P.finite_real_spectrum.continuousOn _) hP.isSelfAdjoint, hlin (Real.log a) (Real.log b)]
  refine cfc_congr fun x hx ↦ ?_
  rcases heig x hx with rfl | rfl <;> simp

/-- **Quantum Fano inequality for Bell-state overlap**: for any bipartite density matrix `τ` on
`m × m` (`[Nonempty m]`), `S(τ) ≤ h_K(1 - Re Tr(|Φ⁺⟩⟨Φ⁺| τ))`, where `K = card m`. -/
theorem bellState_vonNeumannEntropy_le_binaryQuantumFano {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] {τ : Matrix (m × m) (m × m) ℂ} (hτ : τ.IsDensityMatrix) :
    τ.vonNeumannEntropy ≤
      binaryQuantumFano (Fintype.card m) (1 - RCLike.re (bellState m * τ).trace) := by
  set K := Fintype.card m
  set P := bellState m
  set F := RCLike.re (P * τ).trace
  obtain ⟨hF0, hF1, hF1_iff⟩ := bellState_overlap_bounds_and_eq_iff hτ
  by_cases hK2 : 2 ≤ K
  · by_cases hFeq1 : F = 1
    · rw [hF1_iff.mp hFeq1, hFeq1, sub_self, binaryQuantumFano_zero, vonNeumannEntropy_bellState]
    · have hF_lt1 : F < 1 := lt_of_le_of_ne hF1 hFeq1
      have hK_real : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
      have hK2_pos : 0 < (K : ℝ) ^ 2 - 1 := by nlinarith
      set b : ℝ := (1 - F) / ((K : ℝ) ^ 2 - 1)
      have hb_pos : 0 < b := div_pos (sub_pos.mpr hF_lt1) hK2_pos
      set Q : Matrix (m × m) (m × m) ℂ := 1 - P
      set σ : Matrix (m × m) (m × m) ℂ := F • P + b • Q
      have hPH : P.IsHermitian := isDensityMatrix_bellState.isHermitian
      have hQH : Q.IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPH.eq]
      have hQ_idem : Q * Q = Q := by
        dsimp only [Q]
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, bellState_mul_self,
          sub_self, sub_zero]
      have hPQ0 : P * Q = 0 := by
        dsimp only [Q]; rw [Matrix.mul_sub, Matrix.mul_one, bellState_mul_self, sub_self]
      have hQP0 : Q * P = 0 := by
        dsimp only [Q]; rw [Matrix.sub_mul, Matrix.one_mul, bellState_mul_self, sub_self]
      have hQ_psd : Q.PosSemidef := by
        have hQQ : Qᴴ * Q = Q := by rw [hQH.eq, hQ_idem]
        rw [← hQQ]; exact Matrix.posSemidef_conjTranspose_mul_self Q
      have hσ_dens : σ.IsDensityMatrix := by
        refine Matrix.isDensityMatrix_iff.mpr
          ⟨(isDensityMatrix_bellState.posSemidef.smul hF0).add (hQ_psd.smul hb_pos.le), ?_⟩
        dsimp only [σ, Q]
        rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sub,
          Matrix.trace_one, isDensityMatrix_bellState.trace, Fintype.card_prod]
        change (F : ℂ) * 1 + (b : ℂ) * (((K * K : ℕ) : ℂ) - 1) = 1
        have hb_mul : F + b * ((K : ℝ) ^ 2 - 1) = 1 := by
          rw [div_mul_cancel₀ _ hK2_pos.ne']; ring
        have hcast : ((F + b * ((K : ℝ) ^ 2 - 1) : ℝ) : ℂ) = 1 := by rw [hb_mul]; simp
        push_cast [sq] at hcast ⊢
        linear_combination hcast
      have hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker τ.mulVecLin := by
        intro v hv
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
        have hQv : Q *ᵥ v = 0 := by
          have hQσ : Q * σ = b • Q := by
            dsimp only [σ]
            rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hQP0, smul_zero, zero_add,
              hQ_idem]
          have h1 : (Q * σ) *ᵥ v = 0 := by rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
          rw [hQσ, Matrix.smul_mulVec] at h1
          exact (smul_eq_zero.mp h1).resolve_left hb_pos.ne'
        have hv_eq : v = P *ᵥ v := by
          calc v = (P + Q) *ᵥ v := by rw [add_sub_cancel P 1, Matrix.one_mulVec]
            _ = P *ᵥ v + Q *ᵥ v := Matrix.add_mulVec P Q v
            _ = P *ᵥ v := by rw [hQv, add_zero]
        by_cases hFz : F = 0
        · have hPTP_psd : (P * τ * P).PosSemidef := by
            simpa only [hPH.eq] using hτ.posSemidef.mul_mul_conjTranspose_same P
          have hPTP_re0 : RCLike.re (P * τ * P).trace = 0 := by
            rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, bellState_mul_self]; exact hFz
          have hPτ0 : P * τ = 0 := mul_eq_zero_of_conj_posSemidef_eq_zero hPH hτ.posSemidef
            (hPTP_psd.re_trace_eq_zero_iff.mp hPTP_re0)
          have hτP0 : τ * P = 0 := by
            rw [← hτ.isHermitian.eq, ← hPH.eq, ← Matrix.conjTranspose_mul, hPτ0,
              Matrix.conjTranspose_zero]
          rw [hv_eq, Matrix.mulVec_mulVec, hτP0, Matrix.zero_mulVec]
        · have hPv : P *ᵥ v = 0 := by
            have hPσ : P * σ = F • P := by
              dsimp only [σ]
              rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, bellState_mul_self, hPQ0,
                smul_zero, add_zero]
            have h1 : (P * σ) *ᵥ v = 0 := by rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
            rw [hPσ, Matrix.smul_mulVec] at h1
            exact (smul_eq_zero.mp h1).resolve_left hFz
          rw [hv_eq, hPv, Matrix.mulVec_zero]
      have hrel := hτ.relativeEntropy_nonneg hσ_dens
      rw [hτ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker,
        EReal.coe_nonneg] at hrel
      have hlog_σ : cfc Real.log σ = Real.log F • P + Real.log b • Q :=
        cfc_log_smul_proj_add_smul_compl hPH bellState_mul_self F b
      have hpair : RCLike.re (τ * cfc Real.log σ).trace = -binaryQuantumFano K (1 - F) := by
        have hre_smul : ∀ (r : ℝ) (z : ℂ), RCLike.re (r • z) = r * RCLike.re z := fun r z ↦ by
          rw [RCLike.real_smul_eq_coe_mul, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im,
            zero_mul, sub_zero]
        rw [hlog_σ, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
          Matrix.trace_smul, Matrix.trace_smul, map_add, hre_smul, hre_smul]
        have hτP : RCLike.re (τ * P).trace = F := by rw [Matrix.trace_mul_comm]
        have hτQ : RCLike.re (τ * Q).trace = 1 - F := by
          dsimp only [Q]
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, map_sub, hτ.re_trace, hτP]
        rw [hτP, hτQ, binaryQuantumFano_def,
          Real.log_div (sub_pos.mpr hF_lt1).ne' hK2_pos.ne',
          show 1 - (1 - F) = F by ring, Real.negMulLog, Real.negMulLog]
        ring
      linarith
  · have hK1 : K = 1 := by have := Fintype.card_pos (α := m); omega
    have hcard_prod : Fintype.card (m × m) = 1 := by
      rw [Fintype.card_prod]; change K * K = 1; rw [hK1, mul_one]
    have hS_le : τ.vonNeumannEntropy ≤ 0 := by
      have h := hτ.vonNeumannEntropy_le_log_card
      rwa [hcard_prod, Nat.cast_one, Real.log_one] at h
    have hfano_nn : 0 ≤ binaryQuantumFano K (1 - F) := by
      rw [hK1, binaryQuantumFano_def]; norm_num [Real.log_zero]
      exact add_nonneg (Real.negMulLog_nonneg (sub_nonneg.mpr hF1) (by linarith))
        (Real.negMulLog_nonneg (by linarith) (by linarith))
    exact hS_le.trans hfano_nn

namespace QECSystem

variable (S : QECSystem)

/-- **Finite-size upper bound (Main Text Eq. 6 / SI Eq. S16, logical recovery)**: for every
logical-output recovery channel `R : Q → CodeIdx`,
`S(Λ + B ‖ Λ) ≤ 2 h_K(1 - F_e(R ∘ N ∘ E))`. -/
theorem aqecRelativeEntropy_le_two_mul_binaryQuantumFano_logical
    (R : QuantumChannel S.Q S.CodeIdx) :
    S.aqecRelativeEntropy ≤
      2 * binaryQuantumFano S.codeDim (1 - S.logicalEntanglementFidelity R) := by
  set Ψ := R.comp (S.noiseChannel.comp S.encodingChannel)
  set τ := (R.tensorLeft S.CodeIdx).apply S.postErrorState
  have hτ_eq : τ = (Ψ.tensorLeft S.CodeIdx).apply (bellState S.CodeIdx) := by
    dsimp only [τ, Ψ]
    rw [S.postErrorState_def, S.encodedBellState_def, S.logicalBellState_def,
      QuantumChannel.tensorLeft_comp, QuantumChannel.tensorLeft_comp,
      QuantumChannel.comp_apply, QuantumChannel.comp_apply]
  have hτ_dens : τ.IsDensityMatrix :=
    (R.tensorLeft S.CodeIdx).isDensityMatrix_apply S.isDensityMatrix_postErrorState
  have hτ_right : τ.partialTraceRight.vonNeumannEntropy = Real.log S.codeDim := by
    dsimp only [τ]
    rw [QuantumChannel.partialTraceRight_tensorLeft, S.partialTraceRight_postErrorState,
      S.vonNeumannEntropy_maxMixedLogical]
  have hal : Real.log S.codeDim ≤ τ.vonNeumannEntropy + τ.partialTraceLeft.vonNeumannEntropy := by
    simpa only [hτ_right] using hτ_dens.vonNeumannEntropy_partialTraceRight_le_add
  have hdp := S.coherentInformation_recovery_le R
  change τ.partialTraceLeft.vonNeumannEntropy - τ.vonNeumannEntropy ≤ S.coherentInformation at hdp
  have hF_eq : RCLike.re (bellState S.CodeIdx * τ).trace = S.logicalEntanglementFidelity R := by
    rw [hτ_eq, ← QuantumChannel.entanglementFidelity_def, ← S.logicalEntanglementFidelity_def]
  have hfano := bellState_vonNeumannEntropy_le_binaryQuantumFano hτ_dens
  rw [← S.codeDim_def, hF_eq] at hfano
  linarith [S.aqecRelativeEntropy_eq_neg_coherentInformation_add_log]

/-- **Finite-size upper bound (Main Text Eq. 6 / SI Eq. S16, physical recovery)**: for every
physical-output recovery channel `R : Q → Q`,
`S(Λ + B ‖ Λ) ≤ 2 h_K(1 - F_e(R ∘ N ∘ E))`. -/
theorem aqecRelativeEntropy_le_two_mul_binaryQuantumFano
    (R : QuantumChannel S.Q S.Q) :
    S.aqecRelativeEntropy ≤
      2 * binaryQuantumFano S.codeDim (1 - S.entanglementFidelity R) := by
  obtain ⟨q₀⟩ := S.nonemptyCode
  set R_log := (S.decodeChannel q₀).comp R
  set x_phys := 1 - S.entanglementFidelity R
  set x_log := 1 - S.logicalEntanglementFidelity R_log
  have hF_le := S.entanglementFidelity_le_logicalEntanglementFidelity_decodeChannel q₀ R
  have hx_log0 : 0 ≤ x_log := sub_nonneg.mpr (S.logicalEntanglementFidelity_le_one R_log)
  have hx_le : x_log ≤ x_phys := sub_le_sub_left hF_le 1
  have hx_phys1 : x_phys ≤ 1 := by dsimp only [x_phys]; linarith [S.entanglementFidelity_nonneg R]
  by_cases hK : 2 ≤ S.codeDim
  · set c_crit : ℝ := 1 - ((S.codeDim : ℝ) ^ 2)⁻¹
    by_cases hcrit : x_phys ≤ c_crit
    · have hmono := monotoneOn_binaryQuantumFano hK ⟨hx_log0, hx_le.trans hcrit⟩
        ⟨hx_log0.trans hx_le, hcrit⟩ hx_le
      exact (S.aqecRelativeEntropy_le_two_mul_binaryQuantumFano_logical R_log).trans (by linarith)
    · push Not at hcrit
      have hK_real : (2 : ℝ) ≤ (S.codeDim : ℝ) := by exact_mod_cast hK
      have hlog_le : Real.log S.codeDim ≤ binaryQuantumFano S.codeDim 1 := by
        rw [binaryQuantumFano_one]; exact Real.log_le_log (by positivity) (by nlinarith)
      have hc_le1 : c_crit ≤ 1 := sub_le_self 1 (inv_nonneg.mpr (sq_nonneg (S.codeDim : ℝ)))
      have hanti := antitoneOn_binaryQuantumFano hK ⟨hcrit.le, hx_phys1⟩ ⟨hc_le1, le_rfl⟩ hx_phys1
      linarith [S.aqecRelativeEntropy_le_two_mul_log]
  · have hK1 : S.codeDim = 1 := by have := S.codeDim_pos; omega
    have hS0 : S.aqecRelativeEntropy = 0 := by
      have hle := S.aqecRelativeEntropy_le_two_mul_log
      rw [hK1, Nat.cast_one, Real.log_one, mul_zero] at hle
      exact le_antisymm hle S.aqecRelativeEntropy_nonneg
    have hfano_nn : 0 ≤ binaryQuantumFano 1 x_phys := by
      rw [binaryQuantumFano_def]; norm_num [Real.log_zero]
      exact add_nonneg (Real.negMulLog_nonneg (hx_log0.trans hx_le) hx_phys1)
        (Real.negMulLog_nonneg (by linarith) (by linarith))
    rw [hS0, hK1]; linarith

end QECSystem

/-! ### Section 2: Exact Knill–Laflamme Recovery Equivalence -/

/-- A quantum channel `Φ : QuantumChannel m m` on a nonempty finite type `m` achieves unit
Schumacher entanglement fidelity if and only if `Φ` is the identity channel. -/
theorem QuantumChannel.entanglementFidelity_eq_one_iff {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] (Φ : QuantumChannel m m) :
    Φ.entanglementFidelity = 1 ↔ Φ = QuantumChannel.id m := by
  refine ⟨fun h1 ↦ ?_, fun h ↦ by rw [h, QuantumChannel.entanglementFidelity_id]⟩
  have hτ_dens : ((Φ.tensorLeft m).apply (bellState m)).IsDensityMatrix :=
    (Φ.tensorLeft m).isDensityMatrix_apply isDensityMatrix_bellState
  rw [QuantumChannel.entanglementFidelity_def] at h1
  have hbell := (bellState_overlap_bounds_and_eq_iff hτ_dens).2.2.mp h1
  have hentry : ∀ (Ψ : QuantumChannel m m) (x₁ y₁ x₂ y₂ : m),
      (Ψ.tensorLeft m).apply (bellState m) (x₁, y₁) (x₂, y₂) =
        (Fintype.card m : ℂ)⁻¹ * Ψ.choi (x₁, y₁) (x₂, y₂) := by
    intro Ψ x₁ y₁ x₂ y₂
    rw [QuantumChannel.tensorLeft_apply]
    simp only [bellState_apply]
    rw [Finset.sum_eq_single x₁]
    · simp only [true_and]
      rw [Finset.sum_eq_single x₂]
      · simp [mul_comm]
      · intro a₂ _ ha₂; simp [ha₂.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a₁ _ ha₁; exact Finset.sum_eq_zero fun a₂ _ ↦ by simp [ha₁.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hid_bell : ((QuantumChannel.id m).tensorLeft m).apply (bellState m) = bellState m := by
    rw [QuantumChannel.tensorLeft_id, QuantumChannel.id_apply]
  refine QuantumChannel.ext (Matrix.ext fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ ?_)
  have heq := congr_fun₂ (hbell.trans hid_bell.symm) (x₁, y₁) (x₂, y₂)
  rw [hentry Φ, hentry (QuantumChannel.id m)] at heq
  exact mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) heq

namespace QECSystem

variable (S : QECSystem)

/-- A logical-output recovery channel `R : Q → CodeIdx` achieves unit entanglement fidelity if and
only if `R ∘ (N ∘ E) = id`. -/
theorem logicalEntanglementFidelity_eq_one_iff (R : QuantumChannel S.Q S.CodeIdx) :
    S.logicalEntanglementFidelity R = 1 ↔
      R.comp (S.noiseChannel.comp S.encodingChannel) = QuantumChannel.id S.CodeIdx := by
  rw [S.logicalEntanglementFidelity_def, QuantumChannel.entanglementFidelity_eq_one_iff]

/-- **Exact QEC characterization via AQEC relative entropy**: an exact CPTP recovery channel
`R : Q → CodeIdx` satisfying `R ∘ (N ∘ E) = id` exists if and only if `S(Λ + B ‖ Λ) = 0`
(Main Text p. 2). -/
theorem exists_exact_logical_recovery_iff_aqecRelativeEntropy_eq_zero :
    (∃ R : QuantumChannel S.Q S.CodeIdx,
      R.comp (S.noiseChannel.comp S.encodingChannel) = QuantumChannel.id S.CodeIdx) ↔
      S.aqecRelativeEntropy = 0 := by
  refine ⟨fun ⟨R, hR⟩ ↦ ?_, fun h0 ↦ ?_⟩
  · have hle := S.aqecRelativeEntropy_le_two_mul_binaryQuantumFano_logical R
    rw [(S.logicalEntanglementFidelity_eq_one_iff R).mpr hR, sub_self, binaryQuantumFano_zero,
      mul_zero] at hle
    exact le_antisymm hle S.aqecRelativeEntropy_nonneg
  · obtain ⟨R, hge, hle⟩ := S.exists_logical_recovery_entanglementFidelity_ge
    rw [h0, mul_zero, Real.sqrt_zero, sub_zero] at hge
    exact ⟨R, (S.logicalEntanglementFidelity_eq_one_iff R).mp (le_antisymm hle hge)⟩

/-- **Knill–Laflamme exact recovery theorem**: an exact CPTP recovery channel `R : Q → CodeIdx`
satisfying `R ∘ (N ∘ E) = id` exists if and only if `B = 0` (Main Text line 233). -/
theorem exists_exact_logical_recovery_iff_aqecBMatrix_eq_zero :
    (∃ R : QuantumChannel S.Q S.CodeIdx,
      R.comp (S.noiseChannel.comp S.encodingChannel) = QuantumChannel.id S.CodeIdx) ↔
      S.aqecBMatrix = 0 := by
  rw [S.exists_exact_logical_recovery_iff_aqecRelativeEntropy_eq_zero,
    S.aqecRelativeEntropy_eq_zero_iff]

/-- Exact recovery equivalence in terms of projected Knill–Laflamme error operators `P Bᵤᵥ P = 0`
(Main Text Eq. 1). -/
theorem exists_exact_logical_recovery_iff_forall_errorOp :
    (∃ R : QuantumChannel S.Q S.CodeIdx,
      R.comp (S.noiseChannel.comp S.encodingChannel) = QuantumChannel.id S.CodeIdx) ↔
      ∀ u v : S.ErrIdx, S.codeProj * S.aqecErrorOp u v * S.codeProj = 0 := by
  rw [S.exists_exact_logical_recovery_iff_aqecRelativeEntropy_eq_zero,
    S.aqecRelativeEntropy_eq_zero_iff_forall_errorOp]

end QECSystem

/-! ### Section 3: Theorem 1, Diverging-`K` Scaling, and Concrete QEC Family Witnesses -/

section Theorem1

universe uQ uC uE

/-- **Theorem 1(1) (logical recovery)**: below the intrinsic error threshold
(`lim_{n → ∞} S(Λ_n + B_n ‖ Λ_n) = 0`), there exists a family of logical recovery maps `{R_n}`
whose entanglement fidelity converges to `1` (Main Text Eq. 4, SI Eq. S14). -/
theorem exists_logical_recovery_tendsto_entanglementFidelity_one
    {fam : ℕ → QECSystem.{uQ, uC, uE}} (hbelow : IsBelowIntrinsicThreshold fam) :
    ∃ R : ∀ n, QuantumChannel (fam n).Q (fam n).CodeIdx,
      Filter.Tendsto (fun n ↦ (fam n).logicalEntanglementFidelity (R n))
        Filter.atTop (nhds 1) := by
  choose R hR_ge hR_le using fun n ↦ (fam n).exists_logical_recovery_entanglementFidelity_ge
  refine ⟨R, tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hR_ge hR_le⟩
  have hsqrt : Filter.Tendsto
      (fun n ↦ Real.sqrt (2 * (fam n).aqecRelativeEntropy)) Filter.atTop (nhds 0) := by
    have h0 : (0 : ℝ) = Real.sqrt (2 * 0) := by simp
    rw [h0]
    exact (Real.continuous_sqrt.tendsto _).comp
      (tendsto_const_nhds.mul (isBelowIntrinsicThreshold_iff.mp hbelow))
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsqrt

/-- **Theorem 1(1) (physical recovery)**: below the intrinsic error threshold
(`lim_{n → ∞} S(Λ_n + B_n ‖ Λ_n) = 0`), there exists a family of physical recovery maps `{R_n}`
whose entanglement fidelity converges to `1` (Main Text Eq. 4, SI Eq. S14). -/
theorem exists_recovery_tendsto_entanglementFidelity_one
    {fam : ℕ → QECSystem.{uQ, uC, uE}} (hbelow : IsBelowIntrinsicThreshold fam) :
    ∃ R : ∀ n, QuantumChannel (fam n).Q (fam n).Q,
      Filter.Tendsto (fun n ↦ (fam n).entanglementFidelity (R n)) Filter.atTop (nhds 1) := by
  obtain ⟨R_log, hR_log⟩ := exists_logical_recovery_tendsto_entanglementFidelity_one hbelow
  refine ⟨fun n ↦ (fam n).encodingChannel.comp (R_log n), ?_⟩
  simpa only [QECSystem.entanglementFidelity_encodingChannel_comp] using hR_log

private lemma binaryQuantumFano_mono_codeDim {K M : ℕ} (hKM : K ≤ M) (hM2 : 2 ≤ M)
    {x : ℝ} (hx : 0 ≤ x) :
    binaryQuantumFano K x ≤ binaryQuantumFano M x := by
  rw [binaryQuantumFano_def, binaryQuantumFano_def]
  have hM_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
  have hM_sq : (1 : ℝ) ≤ (M : ℝ) ^ 2 - 1 := by nlinarith
  have hlog_le : Real.log ((K : ℝ) ^ 2 - 1) ≤ Real.log ((M : ℝ) ^ 2 - 1) := by
    by_cases hK2 : 2 ≤ K
    · have hK_real : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
      have hKM_real : (K : ℝ) ≤ (M : ℝ) := by exact_mod_cast hKM
      exact Real.log_le_log (by nlinarith) (by nlinarith)
    · rcases (by omega : K = 0 ∨ K = 1) with rfl | rfl <;> simp [Real.log_nonneg hM_sq]
  linarith [mul_le_mul_of_nonneg_left hlog_le hx]

/-- **Theorem 1(2) (physical recovery)**: above the intrinsic error threshold, if `K = O(1)`
(`∃ M, ∀ᶠ n, codeDim ≤ M`), then for every family of physical recovery channels `{R_n}`, the
entanglement fidelity cannot converge to `1` (Main Text Theorem 1(2), SI Theorem 1(2)). -/
theorem not_tendsto_entanglementFidelity_one_of_isAboveIntrinsicThreshold
    {fam : ℕ → QECSystem.{uQ, uC, uE}} (habove : IsAboveIntrinsicThreshold fam)
    (hbdd : ∃ M : ℕ, ∀ᶠ n in Filter.atTop, (fam n).codeDim ≤ M)
    (R : ∀ n, QuantumChannel (fam n).Q (fam n).Q) :
    ¬ Filter.Tendsto (fun n ↦ (fam n).entanglementFidelity (R n)) Filter.atTop (nhds 1) := by
  intro hF
  obtain ⟨M, hM⟩ := hbdd
  set M' : ℕ := max M 2
  have hx_tendsto : Filter.Tendsto
      (fun n ↦ 1 - (fam n).entanglementFidelity (R n)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hF
  have hupper_tendsto : Filter.Tendsto
      (fun n ↦ 2 * binaryQuantumFano M' (1 - (fam n).entanglementFidelity (R n)))
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul
        ((tendsto_binaryQuantumFano_zero M').comp hx_tendsto)
  have hev_le : ∀ᶠ n in Filter.atTop,
      (fam n).aqecRelativeEntropy ≤
        2 * binaryQuantumFano M' (1 - (fam n).entanglementFidelity (R n)) := by
    filter_upwards [hM] with n hn
    exact ((fam n).aqecRelativeEntropy_le_two_mul_binaryQuantumFano (R n)).trans
      (mul_le_mul_of_nonneg_left (binaryQuantumFano_mono_codeDim
        (hn.trans (le_max_left M 2)) (le_max_right M 2)
        (sub_nonneg.mpr ((fam n).entanglementFidelity_le_one (R n)))) zero_le_two)
  exact (isAboveIntrinsicThreshold_iff.mp habove)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto
      (Filter.Eventually.of_forall fun n ↦ (fam n).aqecRelativeEntropy_nonneg) hev_le)

/-- **Theorem 1(2) (logical recovery)**: above the intrinsic error threshold, if `K = O(1)`, then
for every family of logical recovery channels `{R_n}`, the entanglement fidelity cannot converge
to `1` (Main Text Theorem 1(2), SI Theorem 1(2)). -/
theorem not_tendsto_logicalEntanglementFidelity_one_of_isAboveIntrinsicThreshold
    {fam : ℕ → QECSystem.{uQ, uC, uE}} (habove : IsAboveIntrinsicThreshold fam)
    (hbdd : ∃ M : ℕ, ∀ᶠ n in Filter.atTop, (fam n).codeDim ≤ M)
    (R : ∀ n, QuantumChannel (fam n).Q (fam n).CodeIdx) :
    ¬ Filter.Tendsto (fun n ↦ (fam n).logicalEntanglementFidelity (R n))
      Filter.atTop (nhds 1) := by
  intro hF
  refine not_tendsto_entanglementFidelity_one_of_isAboveIntrinsicThreshold habove hbdd
    (fun n ↦ (fam n).encodingChannel.comp (R n)) ?_
  simpa only [QECSystem.entanglementFidelity_encodingChannel_comp] using hF

private lemma log_sq_sub_one_le_two_mul_log {K : ℕ} (hK : 2 ≤ K) :
    Real.log ((K : ℝ) ^ 2 - 1) ≤ 2 * Real.log K := by
  have hK_real : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hle : Real.log ((K : ℝ) ^ 2 - 1) ≤ Real.log ((K : ℝ) ^ 2) :=
    Real.log_le_log (by nlinarith) (by linarith)
  rwa [Real.log_pow, Nat.cast_ofNat] at hle

/-- **Theorem 1(3) (physical recovery)**: when the code dimension diverges (`K_n → ∞`) and the
AQEC relative entropy density `s(Λ_n + B_n ‖ Λ_n) = S(Λ_n + B_n ‖ Λ_n) / log K_n` does not
converge to `0`, the entanglement fidelity cannot converge to `1` for any family of physical
recovery channels `{R_n}` (Main Text Theorem 1(3), SI Theorem 1(3)). -/
theorem not_tendsto_entanglementFidelity_one_of_not_tendsto_density_zero
    {fam : ℕ → QECSystem.{uQ, uC, uE}}
    (hK : Filter.Tendsto (fun n ↦ (fam n).codeDim) Filter.atTop Filter.atTop)
    (hs : ¬ Filter.Tendsto (fun n ↦ (fam n).aqecRelativeEntropyDensity) Filter.atTop (nhds 0))
    (R : ∀ n, QuantumChannel (fam n).Q (fam n).Q) :
    ¬ Filter.Tendsto (fun n ↦ (fam n).entanglementFidelity (R n)) Filter.atTop (nhds 1) := by
  intro hF
  set x : ℕ → ℝ := fun n ↦ 1 - (fam n).entanglementFidelity (R n)
  have hx_tendsto : Filter.Tendsto x Filter.atTop (nhds 0) := by
    simpa [x] using (tendsto_const_nhds (x := (1 : ℝ))).sub hF
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbin_tendsto : Filter.Tendsto
      (fun n ↦ 2 * ((Real.negMulLog (x n) + Real.negMulLog (1 - x n)) / Real.log 2 + 2 * x n))
      Filter.atTop (nhds 0) := by
    have hcont : Continuous fun t : ℝ ↦
        2 * ((Real.negMulLog t + Real.negMulLog (1 - t)) / Real.log 2 + 2 * t) :=
      continuous_const.mul
        (((Real.continuous_negMulLog.add
          (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).div_const
          (Real.log 2)).add (continuous_const.mul continuous_id))
    simpa [Function.comp_def] using (hcont.tendsto 0).comp hx_tendsto
  have hev_nn : ∀ᶠ n in Filter.atTop, 0 ≤ (fam n).aqecRelativeEntropyDensity := by
    filter_upwards [hK.eventually (Filter.eventually_ge_atTop 2)] with n hn
    have hlogK_pos : 0 < Real.log (fam n).codeDim :=
      Real.log_pos (by exact_mod_cast (lt_of_lt_of_le one_lt_two hn))
    rw [QECSystem.aqecRelativeEntropyDensity_def]
    exact div_nonneg (fam n).aqecRelativeEntropy_nonneg hlogK_pos.le
  have hev_le : ∀ᶠ n in Filter.atTop,
      (fam n).aqecRelativeEntropyDensity ≤
        2 * ((Real.negMulLog (x n) + Real.negMulLog (1 - x n)) / Real.log 2 + 2 * x n) := by
    filter_upwards [hK.eventually (Filter.eventually_ge_atTop 2)] with n hn
    have hx0 : 0 ≤ x n := sub_nonneg.mpr ((fam n).entanglementFidelity_le_one (R n))
    have hx1 : x n ≤ 1 := by dsimp only [x]; linarith [(fam n).entanglementFidelity_nonneg (R n)]
    have hH2_nn : 0 ≤ Real.negMulLog (x n) + Real.negMulLog (1 - x n) :=
      add_nonneg (Real.negMulLog_nonneg hx0 hx1)
        (Real.negMulLog_nonneg (sub_nonneg.mpr hx1) (by linarith))
    have hlogK_ge : Real.log 2 ≤ Real.log (fam n).codeDim :=
      Real.log_le_log zero_lt_two (by exact_mod_cast hn)
    have hlogK_pos : 0 < Real.log (fam n).codeDim := lt_of_lt_of_le hlog2_pos hlogK_ge
    have hdiv1 : (Real.negMulLog (x n) + Real.negMulLog (1 - x n)) / Real.log (fam n).codeDim ≤
        (Real.negMulLog (x n) + Real.negMulLog (1 - x n)) / Real.log 2 :=
      div_le_div_of_nonneg_left hH2_nn hlog2_pos hlogK_ge
    have hdiv2 : x n * Real.log (((fam n).codeDim : ℝ) ^ 2 - 1) / Real.log (fam n).codeDim ≤
        2 * x n := by
      have hmul := mul_le_mul_of_nonneg_left (log_sq_sub_one_le_two_mul_log hn) hx0
      exact (div_le_iff₀ hlogK_pos).mpr (by linarith)
    have hfano := (fam n).aqecRelativeEntropy_le_two_mul_binaryQuantumFano (R n)
    rw [QECSystem.aqecRelativeEntropyDensity_def]
    have hfano_div : (fam n).aqecRelativeEntropy / Real.log (fam n).codeDim ≤
        2 * (binaryQuantumFano (fam n).codeDim (x n) / Real.log (fam n).codeDim) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hfano hlogK_pos.le
    rw [binaryQuantumFano_def, add_div] at hfano_div
    linarith
  exact hs (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbin_tendsto
    hev_nn hev_le)

/-- **Theorem 1(3) (logical recovery)**: when `K_n → ∞` and the AQEC relative entropy density
`s(Λ_n + B_n ‖ Λ_n)` does not converge to `0`, the entanglement fidelity cannot converge to `1`
for any family of logical recovery channels `{R_n}` (Main Text Theorem 1(3), SI Theorem 1(3)). -/
theorem not_tendsto_logicalEntanglementFidelity_one_of_not_tendsto_density_zero
    {fam : ℕ → QECSystem.{uQ, uC, uE}}
    (hK : Filter.Tendsto (fun n ↦ (fam n).codeDim) Filter.atTop Filter.atTop)
    (hs : ¬ Filter.Tendsto (fun n ↦ (fam n).aqecRelativeEntropyDensity) Filter.atTop (nhds 0))
    (R : ∀ n, QuantumChannel (fam n).Q (fam n).CodeIdx) :
    ¬ Filter.Tendsto (fun n ↦ (fam n).logicalEntanglementFidelity (R n))
      Filter.atTop (nhds 1) := by
  intro hF
  refine not_tendsto_entanglementFidelity_one_of_not_tendsto_density_zero hK hs
    (fun n ↦ (fam n).encodingChannel.comp (R n)) ?_
  simpa only [QECSystem.entanglementFidelity_encodingChannel_comp] using hF

private lemma binaryEntropy_le_log_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.negMulLog x + Real.negMulLog (1 - x) ≤ Real.log 2 := by
  have hconc := @Real.concaveOn_negMulLog.2 x (Set.mem_Ici.mpr hx0)
    (1 - x) (Set.mem_Ici.mpr (sub_nonneg.mpr hx1)) (2⁻¹) (2⁻¹)
    (by positivity) (by positivity) (by norm_num)
  have hmid : (2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • (1 - x) = 2⁻¹ := by simp [smul_eq_mul]; ring
  rw [hmid] at hconc
  simp only [smul_eq_mul, Real.negMulLog, Real.log_inv] at hconc ⊢
  linarith

/-- Finite-size linear-logarithmic upper bound for `2 ≤ codeDim`:
`S(Λ + B ‖ Λ) ≤ 2 log 2 + 4 (1 - F_e(R ∘ N ∘ E)) log K` (Remark 1, SI Eq. S19 discussion). -/
theorem QECSystem.aqecRelativeEntropy_le_two_log_two_add_four_infidelity_mul_log
    (S : QECSystem) (hK : 2 ≤ S.codeDim) (R : QuantumChannel S.Q S.Q) :
    S.aqecRelativeEntropy ≤
      2 * Real.log 2 + 4 * (1 - S.entanglementFidelity R) * Real.log S.codeDim := by
  set x := 1 - S.entanglementFidelity R
  have hx0 : 0 ≤ x := sub_nonneg.mpr (S.entanglementFidelity_le_one R)
  have hx1 : x ≤ 1 := by dsimp only [x]; linarith [S.entanglementFidelity_nonneg R]
  have hfano := S.aqecRelativeEntropy_le_two_mul_binaryQuantumFano R
  rw [binaryQuantumFano_def] at hfano
  linarith [binaryEntropy_le_log_two hx0 hx1,
    mul_le_mul_of_nonneg_left (log_sq_sub_one_le_two_mul_log hK) hx0]

/-- **Remark 1 / SI Eq. (S19) `Ω(1 / log K)` infidelity scaling**: if `K_n → ∞` and
`S(Λ_n + B_n ‖ Λ_n) ≥ c > 0` eventually, then for every recovery family `{R_n}`, the entanglement
infidelity satisfies `1 - F_e ≥ (c / 8) / log K_n` eventually. -/
theorem eventually_inv_log_codeDim_le_infidelity
    {fam : ℕ → QECSystem.{uQ, uC, uE}}
    (hK : Filter.Tendsto (fun n ↦ (fam n).codeDim) Filter.atTop Filter.atTop)
    {c : ℝ} (hc : 0 < c)
    (hS : ∀ᶠ n in Filter.atTop, c ≤ (fam n).aqecRelativeEntropy)
    (R : ∀ n, QuantumChannel (fam n).Q (fam n).Q) :
    ∀ᶠ n in Filter.atTop,
      (c / 8) / Real.log (fam n).codeDim ≤ 1 - (fam n).entanglementFidelity (R n) := by
  have hcont : ContinuousAt (fun t : ℝ ↦ Real.negMulLog t + Real.negMulLog (1 - t)) 0 :=
    (Real.continuous_negMulLog.add
      (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (c / 4) (by positivity)
  have hlog_atTop : Filter.Tendsto
      (fun n ↦ Real.log (fam n).codeDim) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hK)
  have hsmall : ∀ᶠ n in Filter.atTop, (c / 8) / Real.log (fam n).codeDim < δ :=
    (tendsto_const_nhds.div_atTop hlog_atTop).eventually (gt_mem_nhds hδ_pos)
  filter_upwards [hK.eventually (Filter.eventually_ge_atTop 2), hS, hsmall] with n hn2 hcn hδn
  by_contra hlt
  push Not at hlt
  set x := 1 - (fam n).entanglementFidelity (R n)
  have hx0 : 0 ≤ x := sub_nonneg.mpr ((fam n).entanglementFidelity_le_one (R n))
  have hlog_pos : 0 < Real.log (fam n).codeDim :=
    Real.log_pos (by exact_mod_cast (lt_of_lt_of_le one_lt_two hn2))
  have hx_lt_δ : dist x 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0]; exact hlt.trans hδn
  have hbin_lt : Real.negMulLog x + Real.negMulLog (1 - x) < c / 4 := by
    have hd := hδ hx_lt_δ
    simp only [Real.dist_eq, Real.negMulLog_zero, Real.negMulLog_one, sub_zero, add_zero] at hd
    exact (le_abs_self _).trans_lt hd
  have hlin_lt : x * Real.log (((fam n).codeDim : ℝ) ^ 2 - 1) < c / 4 := by
    calc x * Real.log (((fam n).codeDim : ℝ) ^ 2 - 1)
        ≤ x * (2 * Real.log (fam n).codeDim) :=
          mul_le_mul_of_nonneg_left (log_sq_sub_one_le_two_mul_log hn2) hx0
      _ < ((c / 8) / Real.log (fam n).codeDim) * (2 * Real.log (fam n).codeDim) :=
          mul_lt_mul_of_pos_right hlt (by positivity)
      _ = c / 4 := by field_simp [hlog_pos.ne']; ring
  have hfano := (fam n).aqecRelativeEntropy_le_two_mul_binaryQuantumFano (R n)
  rw [binaryQuantumFano_def] at hfano
  linarith

/-- **SI Eq. (S19) uniform infidelity lower bound**: when `K_n → ∞` and
`S(Λ_n + B_n ‖ Λ_n) ≥ 2 c log K_n` (`0 < c`) eventually, for every `ε > 0` and every recovery
family `{R_n}`, eventually `c / 2 - ε ≤ 1 - F_e(R_n ∘ N_n ∘ E_n)`. -/
theorem eventually_const_le_infidelity_of_density_ge
    {fam : ℕ → QECSystem.{uQ, uC, uE}}
    (hK : Filter.Tendsto (fun n ↦ (fam n).codeDim) Filter.atTop Filter.atTop)
    {c ε : ℝ} (hε : 0 < ε)
    (hS : ∀ᶠ n in Filter.atTop,
      2 * c * Real.log (fam n).codeDim ≤ (fam n).aqecRelativeEntropy)
    (R : ∀ n, QuantumChannel (fam n).Q (fam n).Q) :
    ∀ᶠ n in Filter.atTop, c / 2 - ε ≤ 1 - (fam n).entanglementFidelity (R n) := by
  have hlog_atTop : Filter.Tendsto
      (fun n ↦ Real.log (fam n).codeDim) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hK)
  have hrem : ∀ᶠ n in Filter.atTop,
      (2 * Real.log 2) / Real.log (fam n).codeDim ≤ 4 * ε :=
    (tendsto_const_nhds.div_atTop hlog_atTop).eventually (ge_mem_nhds (by positivity))
  filter_upwards [hK.eventually (Filter.eventually_ge_atTop 2), hS, hrem] with n hn2 hcn hremn
  have hlog_pos : 0 < Real.log (fam n).codeDim :=
    Real.log_pos (by exact_mod_cast (lt_of_lt_of_le one_lt_two hn2))
  have hub := (fam n).aqecRelativeEntropy_le_two_log_two_add_four_infidelity_mul_log hn2 (R n)
  have hmul_eps : 2 * Real.log 2 ≤ 4 * ε * Real.log (fam n).codeDim :=
    (div_le_iff₀ hlog_pos).mp hremn
  nlinarith

end Theorem1

/-! ### Concrete Non-Vacuous Bit-Flip QEC Family Witnesses -/

private def pauliX2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

private lemma pauliX2_conjTranspose : pauliX2ᴴ = pauliX2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX2]

private lemma pauliX2_mul_self : pauliX2 * pauliX2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma trace_pauliX2 : pauliX2.trace = 0 := by
  simp [pauliX2, Matrix.trace, Fin.sum_univ_two]

private lemma sum_ulift_fin2.{u} {M : Type*} [AddCommMonoid M]
    (f : ULift.{u} (Fin 2) → M) :
    ∑ x : ULift.{u} (Fin 2), f x = f ⟨0⟩ + f ⟨1⟩ := by
  rw [← Equiv.ulift.symm.sum_comp, Fin.sum_univ_two]; rfl

private def bitFlipQECSystem.{uQ, uC, uE} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    QECSystem.{uQ, uC, uE} where
  Q := ULift.{uQ} (Fin 2)
  CodeIdx := ULift.{uC} (Fin 2)
  ErrIdx := ULift.{uE} (Fin 2)
  encodeIso := Matrix.of fun x q ↦ if x.down = q.down then 1 else 0
  isometry := by
    ext ⟨q₁⟩ ⟨q₂⟩
    rw [Matrix.mul_apply, sum_ulift_fin2]
    fin_cases q₁ <;> fin_cases q₂ <;> simp
  kraus u :=
    if u.down = 0 then ((Real.sqrt (1 - p) : ℝ) : ℂ) • 1
    else ((Real.sqrt p : ℝ) : ℂ) • pauliX2.submatrix ULift.down ULift.down
  trace_preserving := by
    ext ⟨x₁⟩ ⟨x₂⟩
    rw [Matrix.sum_apply, sum_ulift_fin2]
    simp only [Matrix.mul_apply, sum_ulift_fin2, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.submatrix_apply, smul_eq_mul, pauliX2, ↓reduceIte,
      Fin.isValue, Fin.reduceEq]
    fin_cases x₁ <;> fin_cases x₂ <;>
      norm_num [← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr hp1),
        Real.mul_self_sqrt hp0]

private lemma bitFlipQECSystem_kraus_conjTranspose.{uQ, uC, uE}
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : (bitFlipQECSystem.{uQ, uC, uE} p hp0 hp1).ErrIdx) :
    ((bitFlipQECSystem.{uQ, uC, uE} p hp0 hp1).kraus u)ᴴ =
      (bitFlipQECSystem.{uQ, uC, uE} p hp0 hp1).kraus u := by
  dsimp only [bitFlipQECSystem]
  split_ifs
  · rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_one]
  · rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_submatrix, pauliX2_conjTranspose]

private lemma bitFlipQECSystem_codeDim.{uQ, uC, uE} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bitFlipQECSystem.{uQ, uC, uE} p hp0 hp1).codeDim = 2 := by
  simp [QECSystem.codeDim_def, bitFlipQECSystem]

private lemma vonNeumannEntropy_diagonal_fin2 (a b : ℝ) :
    (Matrix.diagonal ![(a : ℂ), (b : ℂ)]).vonNeumannEntropy =
      Real.negMulLog a + Real.negMulLog b := by
  set D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(a : ℂ), (b : ℂ)]
  have hD : D.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [D]
  have hdiag : ∀ i : Fin 2,
      cfc Real.negMulLog D i i = (Real.negMulLog (![a, b] i) : ℂ) := fun i ↦ by
    let V : Matrix (Fin 2) Unit ℂ := Matrix.of fun j _ ↦ if j = i then 1 else 0
    have hB : ((![a, b] i) • (1 : Matrix Unit Unit ℂ)).IsHermitian := by
      ext ⟨⟩ ⟨⟩; simp [RCLike.real_smul_eq_coe_mul]
    have hDV : D * V = V * ((![a, b] i) • (1 : Matrix Unit Unit ℂ)) := by
      ext j ⟨⟩; fin_cases i <;> fin_cases j <;>
        simp [D, V, Matrix.mul_apply, RCLike.real_smul_eq_coe_mul]
    have hcfc := congr_fun₂ (hD.cfc_mul_eq_mul_cfc hB hDV Real.negMulLog) i ()
    rw [← Algebra.algebraMap_eq_smul_one, cfc_algebraMap, Algebra.algebraMap_eq_smul_one] at hcfc
    simpa [V, Matrix.mul_apply, Fintype.sum_unique, RCLike.real_smul_eq_coe_mul] using hcfc
  rw [Matrix.vonNeumannEntropy_def, Matrix.trace, Fin.sum_univ_two]
  simp [Matrix.diag_apply, hdiag]

private lemma bitFlipQECSystem_aqecRelativeEntropy.{uQ, uC, uE}
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bitFlipQECSystem.{uQ, uC, uE} p hp0 hp1).aqecRelativeEntropy =
      Real.negMulLog (1 - p) + Real.negMulLog p := by
  let S := bitFlipQECSystem.{uQ, uC, uE} p hp0 hp1
  let eQ : S.Q ≃ Fin 2 := Equiv.ulift
  let eC : S.CodeIdx ≃ Fin 2 := Equiv.ulift
  let eE : Fin 2 ≃ S.ErrIdx := Equiv.ulift.symm
  have hcode : S.codeProj = 1 := by
    ext x₁ x₂
    rw [QECSystem.codeProj_def, Matrix.mul_apply, Matrix.one_apply]
    have hentry : ∀ (x : S.Q) (q : S.CodeIdx),
        S.encodeIso x q = if eQ x = eC q then (1 : ℂ) else 0 := fun x q ↦ rfl
    have hconj : ∀ (q : S.CodeIdx) (x : S.Q),
        S.encodeIsoᴴ q x = if eQ x = eC q then (1 : ℂ) else 0 := fun q x ↦ by
      rw [Matrix.conjTranspose_apply, hentry]; split_ifs <;> simp
    simp_rw [hentry, hconj]
    rw [Fintype.sum_equiv eC _ (fun i ↦
        (if eQ x₁ = i then (1 : ℂ) else 0) * (if eQ x₂ = i then (1 : ℂ) else 0))
      (fun q ↦ by simp [eC])]
    rw [Fin.sum_univ_two]
    have hfin : ∀ t : Fin 2, t ≠ 0 → t = 1 := by decide
    simp only [← eQ.injective.eq_iff]
    by_cases h1 : eQ x₁ = 0 <;> by_cases h2 : eQ x₂ = 0
    · simp [h1, h2]
    · simp [h1, hfin _ h2]
    · simp [hfin _ h1, h2]
    · simp [hfin _ h1, hfin _ h2]
  have hρQ : S.postErrorState.partialTraceLeft =
      (Fintype.card S.Q : ℝ)⁻¹ • (1 : Matrix S.Q S.Q ℂ) := by
    rw [S.partialTraceLeft_postErrorState, S.noiseChannel_apply, hcode,
      bitFlipQECSystem_codeDim, Fintype.card_congr eQ, Fintype.card_fin]
    simp_rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Finset.smul_sum]
    congr 1
    calc ∑ u : S.ErrIdx, S.kraus u * (S.kraus u)ᴴ
        = ∑ u : S.ErrIdx, (S.kraus u)ᴴ * S.kraus u :=
          Finset.sum_congr rfl fun u _ ↦ by rw [bitFlipQECSystem_kraus_conjTranspose]
      _ = 1 := S.trace_preserving
  have hS_Q : S.postErrorState.partialTraceLeft.vonNeumannEntropy = Real.log 2 := by
    have : Nonempty S.Q := ⟨eQ.symm 0⟩
    rw [hρQ, Matrix.vonNeumannEntropy_inv_card_smul_one,
      Fintype.card_congr eQ, Fintype.card_fin, Nat.cast_ofNat]
  have hX_sub : pauliX2.submatrix eQ eQ * pauliX2.submatrix eQ eQ = 1 := by
    rw [Matrix.submatrix_mul_equiv pauliX2 pauliX2 eQ eQ eQ, pauliX2_mul_self]
    ext x₁ x₂; simp [Matrix.one_apply, eQ.injective.eq_iff]
  have hX_tr : (pauliX2.submatrix eQ eQ).trace = 0 := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.submatrix_apply]
    rw [Fintype.sum_equiv eQ _ (fun i ↦ pauliX2 i i) (fun _ ↦ rfl)]
    simpa [Matrix.trace] using trace_pauliX2
  have henv : S.envState.submatrix eE eE =
      Matrix.diagonal ![((1 - p : ℝ) : ℂ), ((p : ℝ) : ℂ)] := by
    have hkraus_herm : ∀ w : S.ErrIdx, (S.kraus w)ᴴ = S.kraus w :=
      fun w ↦ bitFlipQECSystem_kraus_conjTranspose p hp0 hp1 w
    have hkraus0 : S.kraus (eE 0) = ((Real.sqrt (1 - p) : ℝ) : ℂ) • (1 : Matrix S.Q S.Q ℂ) := rfl
    have hkraus1 : S.kraus (eE 1) = ((Real.sqrt p : ℝ) : ℂ) • pauliX2.submatrix eQ eQ := rfl
    have htr1 : (1 : Matrix S.Q S.Q ℂ).trace = 2 := by
      rw [Matrix.trace_one, Fintype.card_congr eQ, Fintype.card_fin, Nat.cast_ofNat]
    ext u v
    rw [Matrix.submatrix_apply, S.envState_apply, S.aqecLambdaScalar_def, hcode,
      bitFlipQECSystem_codeDim, Matrix.mul_one, Matrix.one_mul, hkraus_herm]
    fin_cases u <;> fin_cases v <;> dsimp only <;>
      simp only [Fin.zero_eta, Fin.mk_one]
    · rw [hkraus0, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
        ← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr hp1), Matrix.trace_smul,
        htr1, smul_eq_mul]
      simp [Complex.ofReal_sub]; ring
    · rw [hkraus0, hkraus1, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
        Matrix.trace_smul, hX_tr]
      simp
    · rw [hkraus1, hkraus0, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.trace_smul,
        Matrix.trace_smul, hX_tr]
      simp
    · rw [hkraus1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt hp0, hX_sub, Matrix.trace_smul, htr1, smul_eq_mul]
      simp; ring
  have hS_E : S.envState.vonNeumannEntropy = Real.negMulLog (1 - p) + Real.negMulLog p := by
    rw [← Matrix.vonNeumannEntropy_submatrix_equiv eE S.envState, henv,
      vonNeumannEntropy_diagonal_fin2]
  rw [S.aqecRelativeEntropy_eq_neg_coherentInformation_add_log, S.coherentInformation_def,
    ← S.vonNeumannEntropy_envState_eq_postErrorState, hS_Q, hS_E, bitFlipQECSystem_codeDim,
    Nat.cast_ofNat]
  ring

/-- Universe-polymorphic QEC family witnesses instantiating both phases of the intrinsic error
threshold with nontrivial code dimension `K = 2` and genuinely nonzero finite-size gKL logical
error (`aqecBMatrix ≠ 0`) at every finite `n`. -/
theorem exists_qec_families_below_and_above_threshold.{uQ, uC, uE} :
    ∃ fam_below fam_above : ℕ → QECSystem.{uQ, uC, uE},
      (∀ n, (fam_below n).codeDim = 2 ∧ (fam_below n).aqecBMatrix ≠ 0) ∧
      IsBelowIntrinsicThreshold fam_below ∧
      (∀ n, (fam_above n).codeDim = 2) ∧
      IsAboveIntrinsicThreshold fam_above := by
  let pseq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
  have hp0 : ∀ n, 0 ≤ pseq n := fun n ↦ by positivity
  have hp1 : ∀ n, pseq n ≤ 1 := fun n ↦ inv_le_one_of_one_le₀ (by linarith)
  let fam_below : ℕ → QECSystem.{uQ, uC, uE} :=
    fun n ↦ bitFlipQECSystem (pseq n) (hp0 n) (hp1 n)
  let fam_above : ℕ → QECSystem.{uQ, uC, uE} :=
    fun _ ↦ bitFlipQECSystem (2⁻¹ : ℝ) (by norm_num) (by norm_num)
  refine ⟨fam_below, fam_above, fun n ↦ ⟨bitFlipQECSystem_codeDim _ _ _, ?_⟩, ?_,
    fun _ ↦ bitFlipQECSystem_codeDim _ _ _, ?_⟩
  · rw [ne_eq, ← (fam_below n).aqecRelativeEntropy_eq_zero_iff]
    dsimp only [fam_below]
    rw [bitFlipQECSystem_aqecRelativeEntropy]
    have hp_pos : 0 < pseq n := by dsimp only [pseq]; positivity
    have hp_lt1 : pseq n < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have h1 : 0 < Real.negMulLog (pseq n) := by
      rw [Real.negMulLog, neg_mul, ← mul_neg]
      exact mul_pos hp_pos (neg_pos.mpr (Real.log_neg hp_pos hp_lt1))
    have h2 : 0 ≤ Real.negMulLog (1 - pseq n) :=
      Real.negMulLog_nonneg (sub_nonneg.mpr hp_lt1.le) (by linarith)
    linarith
  · rw [isBelowIntrinsicThreshold_iff]
    have hp_tendsto : Filter.Tendsto pseq Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right Filter.atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
    have hcont : Continuous fun t : ℝ ↦ Real.negMulLog (1 - t) + Real.negMulLog t :=
      (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id)).add
        Real.continuous_negMulLog
    have hlim := (hcont.tendsto 0).comp hp_tendsto
    simp only [Function.comp_def, sub_zero, Real.negMulLog_one, Real.negMulLog_zero,
      add_zero] at hlim
    simpa only [fam_below, bitFlipQECSystem_aqecRelativeEntropy] using hlim
  · rw [isAboveIntrinsicThreshold_iff]
    intro h0
    have hconst : (fun n ↦ (fam_above n).aqecRelativeEntropy) = fun _ ↦ Real.log 2 := by
      ext n
      dsimp only [fam_above]
      rw [bitFlipQECSystem_aqecRelativeEntropy, Real.negMulLog, Real.negMulLog]
      norm_num [Real.log_div]; ring
    rw [hconst] at h0
    have heq := tendsto_nhds_unique h0 tendsto_const_nhds
    linarith [Real.log_pos one_lt_two]

private lemma sum_ulift_fin3.{u} {M : Type*} [AddCommMonoid M]
    (f : ULift.{u} (Fin 3) → M) :
    ∑ x : ULift.{u} (Fin 3), f x = f ⟨0⟩ + f ⟨1⟩ + f ⟨2⟩ := by
  rw [← Equiv.ulift.symm.sum_comp, Fin.sum_univ_three]
  rfl

private def eraseToZeroQEC.{uQ, uC, uE} : QECSystem.{uQ, uC, uE} where
  Q := ULift.{uQ} (Fin 3)
  CodeIdx := ULift.{uC} (Fin 2)
  ErrIdx := ULift.{uE} (Fin 3)
  encodeIso := Matrix.of fun x q ↦ if x.down.val = q.down.val then 1 else 0
  isometry := by
    ext ⟨q₁⟩ ⟨q₂⟩
    rw [Matrix.mul_apply, sum_ulift_fin3]
    fin_cases q₁ <;> fin_cases q₂ <;> simp
  kraus u := Matrix.single ⟨0⟩ ⟨u.down⟩ (1 : ℂ)
  trace_preserving := by
    ext ⟨x₁⟩ ⟨x₂⟩
    rw [Matrix.sum_apply, sum_ulift_fin3]
    simp only [Matrix.mul_apply, sum_ulift_fin3, Matrix.conjTranspose_single, star_one,
      Matrix.single_apply, Matrix.one_apply]
    fin_cases x₁ <;> fin_cases x₂ <;> simp

private def orthoResetKraus.{uQ, uC, uE} (w : eraseToZeroQEC.{uQ, uC, uE}.Q) :
    Matrix eraseToZeroQEC.{uQ, uC, uE}.Q eraseToZeroQEC.{uQ, uC, uE}.Q ℂ :=
  Matrix.of fun x y ↦ if x.down = 2 ∧ y.down = w.down then (1 : ℂ) else 0

private lemma orthoResetKraus_apply_eq.{uQ, uC, uE}
    (w : eraseToZeroQEC.{uQ, uC, uE}.Q) :
    orthoResetKraus.{uQ, uC, uE} w (⟨2⟩ : eraseToZeroQEC.{uQ, uC, uE}.Q) w = 1 := by
  change (if (2 : Fin 3) = 2 ∧ w.down = w.down then (1 : ℂ) else 0) = 1
  simp

private lemma orthoResetKraus_apply_ne_row.{uQ, uC, uE}
    (w x y : eraseToZeroQEC.{uQ, uC, uE}.Q)
    (hx : (⟨2⟩ : eraseToZeroQEC.{uQ, uC, uE}.Q) ≠ x) :
    orthoResetKraus.{uQ, uC, uE} w x y = 0 := by
  have hxd : x.down ≠ 2 := fun h ↦ hx (by cases x; cases h; rfl)
  simp [orthoResetKraus, hxd]

private lemma orthoResetKraus_apply_ne_col.{uQ, uC, uE}
    (w x y : eraseToZeroQEC.{uQ, uC, uE}.Q) (hy : w ≠ y) :
    orthoResetKraus.{uQ, uC, uE} w x y = 0 := by
  have hyd : y.down ≠ w.down := fun h ↦ hy (by cases w; cases y; cases h; rfl)
  simp [orthoResetKraus, hyd]

private lemma sum_conjTranspose_mul_orthoResetKraus.{uQ, uC, uE} :
    ∑ w : eraseToZeroQEC.{uQ, uC, uE}.Q,
      (orthoResetKraus.{uQ, uC, uE} w)ᴴ * orthoResetKraus.{uQ, uC, uE} w = 1 := by
  let z2 : eraseToZeroQEC.{uQ, uC, uE}.Q := ⟨2⟩
  ext x₁ x₂
  have hm (w : eraseToZeroQEC.{uQ, uC, uE}.Q) :
      ((orthoResetKraus.{uQ, uC, uE} w)ᴴ * orthoResetKraus.{uQ, uC, uE} w) x₁ x₂ =
        if w = x₁ ∧ w = x₂ then (1 : ℂ) else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single z2]
    · rcases eq_or_ne w x₁ with rfl | h1 <;> rcases eq_or_ne w x₂ with rfl | h2
      · rw [Matrix.conjTranspose_apply]
        dsimp only [z2]
        rw [orthoResetKraus_apply_eq]
        simp
      · rw [orthoResetKraus_apply_ne_col w z2 x₂ h2, mul_zero]
        simp [h2]
      · rw [Matrix.conjTranspose_apply, orthoResetKraus_apply_ne_col w z2 x₁ h1, star_zero,
          zero_mul]
        simp [h1]
      · rw [orthoResetKraus_apply_ne_col w z2 x₂ h2, mul_zero]
        simp [h1]
    · intro y hy; rw [orthoResetKraus_apply_ne_row w y x₂ hy.symm, mul_zero]
  rw [Matrix.sum_apply]
  simp_rw [hm]
  rw [Finset.sum_eq_single x₁]
  · simp [Matrix.one_apply]
  · intro w _ hw; simp [hw]
  · intro hx; exact absurd (Finset.mem_univ x₁) hx

private def orthoResetChannel.{uQ, uC, uE} :
    QuantumChannel eraseToZeroQEC.{uQ, uC, uE}.Q eraseToZeroQEC.{uQ, uC, uE}.Q :=
  QuantumChannel.ofKraus orthoResetKraus.{uQ, uC, uE}
    sum_conjTranspose_mul_orthoResetKraus.{uQ, uC, uE}

private lemma eraseToZeroQEC_codeDim.{uQ, uC, uE} :
    eraseToZeroQEC.{uQ, uC, uE}.codeDim = 2 := by
  simp [QECSystem.codeDim_def, eraseToZeroQEC]

private lemma eraseToZeroQEC_aqecRelativeEntropy.{uQ, uC, uE} :
    eraseToZeroQEC.{uQ, uC, uE}.aqecRelativeEntropy = 2 * Real.log 2 := by
  let S := eraseToZeroQEC.{uQ, uC, uE}
  let eQ : S.Q ≃ Fin 3 := Equiv.ulift
  let eC : S.CodeIdx ≃ Fin 2 := Equiv.ulift
  let eE : S.ErrIdx ≃ Fin 3 := Equiv.ulift
  have hcode : S.codeProj =
      Matrix.single (eQ.symm 0) (eQ.symm 0) (1 : ℂ) +
        Matrix.single (eQ.symm 1) (eQ.symm 1) (1 : ℂ) := by
    ext x₁ x₂
    have hentry (x : S.Q) (q : S.CodeIdx) :
        S.encodeIso x q = if x.down.val = q.down.val then (1 : ℂ) else 0 := rfl
    have hconj (q : S.CodeIdx) (x : S.Q) :
        S.encodeIsoᴴ q x = if x.down.val = q.down.val then (1 : ℂ) else 0 := by
      rw [Matrix.conjTranspose_apply, hentry]; split_ifs <;> simp
    have heQs (i : Fin 3) : eQ.symm i = (⟨i⟩ : S.Q) := rfl
    have heCs (i : Fin 2) : (eC.symm i).down = i := rfl
    rw [QECSystem.codeProj_def, Matrix.mul_apply]
    simp_rw [hentry, hconj]
    rw [← eC.symm.sum_comp, Fin.sum_univ_two, Matrix.add_apply, Matrix.single_apply,
      Matrix.single_apply, heQs 0, heQs 1, heCs 0, heCs 1]
    dsimp only [S, eraseToZeroQEC]
    rcases x₁ with ⟨x₁⟩; rcases x₂ with ⟨x₂⟩
    fin_cases x₁ <;> fin_cases x₂ <;> simp
  have hkraus (u : Fin 3) :
      S.kraus (eE.symm u) = Matrix.single (eQ.symm 0) (eQ.symm u) (1 : ℂ) := by
    ext x y
    change Matrix.single (⟨0⟩ : ULift (Fin 3)) ⟨u⟩ (1 : ℂ) x y =
      Matrix.single (eQ.symm 0) (eQ.symm u) (1 : ℂ) x y
    simp only [Matrix.single_apply]
    rfl
  have hsingle_conj (a b c x₁ x₂ : S.Q) (A : Matrix S.Q S.Q ℂ) :
      (Matrix.single a b (1 : ℂ) * A * (Matrix.single a c (1 : ℂ))ᴴ) x₁ x₂ =
        if x₁ = a ∧ x₂ = a then A b c else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single c]
    · rw [Matrix.mul_apply, Fintype.sum_eq_single b]
      · simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
        rcases eq_or_ne a x₁ with rfl | h1 <;> rcases eq_or_ne a x₂ with rfl | h2
        · simp
        · simp [h2, h2.symm]
        · simp [h1, h1.symm]
        · simp [h1, h2, h1.symm]
      · intro k hk; simp [hk.symm]
    · intro k hk; simp [Matrix.conjTranspose_apply, hk.symm]
  have hku (u : Fin 3) :
      S.kraus (eE.symm u) * S.codeProj * (S.kraus (eE.symm u))ᴴ =
        if u = 2 then 0 else Matrix.single (eQ.symm 0) (eQ.symm 0) (1 : ℂ) := by
    rw [hkraus u, hcode]
    ext x₁ x₂
    rw [hsingle_conj, Matrix.add_apply, Matrix.single_apply, Matrix.single_apply]
    have h01 : eQ.symm 0 ≠ eQ.symm 1 := eQ.symm.injective.ne (by decide)
    rcases (by fin_cases u <;> simp : u = 0 ∨ u = 1 ∨ u = 2) with rfl | rfl | rfl
    · conv_rhs => simp [Matrix.single_apply]
      rcases eq_or_ne (eQ.symm 0) x₁ with rfl | h1 <;> rcases eq_or_ne (eQ.symm 0) x₂ with rfl | h2
      · simp
      · simp [h2, h2.symm]
      · simp [h1, h1.symm]
      · simp [h1, h2, h1.symm]
    · conv_rhs => simp [Matrix.single_apply]
      rcases eq_or_ne (eQ.symm 0) x₁ with rfl | h1 <;> rcases eq_or_ne (eQ.symm 0) x₂ with rfl | h2
      · simp [h01]
      · simp [h2, h2.symm]
      · simp [h1, h1.symm]
      · simp [h1, h2, h1.symm]
    · have h02 : eQ.symm 0 ≠ eQ.symm 2 := eQ.symm.injective.ne (by decide)
      have h12 : eQ.symm 1 ≠ eQ.symm 2 := eQ.symm.injective.ne (by decide)
      conv_rhs => simp
      simp [h02, h12]
  let W : Matrix S.Q Unit ℂ := Matrix.single (eQ.symm 0) () (1 : ℂ)
  have hW_iso : Wᴴ * W = 1 := by
    ext ⟨⟩ ⟨⟩
    rw [Matrix.mul_apply, Fintype.sum_eq_single (eQ.symm 0)]
    · simp [W, Matrix.conjTranspose_apply]
    · intro x hx; simp [W, Matrix.conjTranspose_apply, hx.symm]
  have hρQ : S.postErrorState.partialTraceLeft = W * Wᴴ := by
    rw [S.partialTraceLeft_postErrorState, S.noiseChannel_apply, eraseToZeroQEC_codeDim]
    simp_rw [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]
    have hku_all (u : S.ErrIdx) :
        S.kraus u * S.codeProj * (S.kraus u)ᴴ =
          if eE u = 2 then 0 else Matrix.single (eQ.symm 0) (eQ.symm 0) (1 : ℂ) := by
      rw [← eE.symm_apply_apply u]
      exact hku (eE u)
    simp_rw [hku_all]
    rw [← eE.symm.sum_comp, Fin.sum_univ_three]
    simp only [eE.apply_symm_apply]
    ext x₁ x₂
    rw [Matrix.mul_apply, Fintype.sum_unique, PUnit.default_eq_unit]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, Matrix.conjTranspose_apply,
      RCLike.real_smul_eq_coe_mul, Nat.cast_ofNat, W]
    by_cases h1 : eQ.symm 0 = x₁ <;> by_cases h2 : eQ.symm 0 = x₂
    · simp only [← h1, ← h2, ↓reduceIte, and_self, star_one, mul_one, Fin.isValue, Fin.reduceEq]
      norm_num
    · simp [← h1, h2]
    · simp [h1, ← h2]
    · simp [h1, h2]
  have hS_Q : S.postErrorState.partialTraceLeft.vonNeumannEntropy = 0 := by
    rw [hρQ, show W * Wᴴ = (Wᴴ)ᴴ * Wᴴ by rw [Matrix.conjTranspose_conjTranspose],
      Matrix.vonNeumannEntropy_conjTranspose_mul_self,
      Matrix.conjTranspose_conjTranspose, hW_iso, Matrix.vonNeumannEntropy_one]
  have henv_idx (u v : Fin 3) :
      S.envState (eE.symm u) (eE.symm v) =
        if u = v ∧ (u = 0 ∨ u = 1) then (2 : ℂ)⁻¹ else 0 := by
    rw [QECSystem.envState_apply, S.aqecLambdaScalar_eq_trace_encodeIso, eraseToZeroQEC_codeDim,
      Nat.cast_ofNat]
    have hcyc :
        (S.encodeIsoᴴ * (S.kraus (eE.symm v))ᴴ * S.kraus (eE.symm u) * S.encodeIso).trace =
          ((S.kraus (eE.symm v))ᴴ * S.kraus (eE.symm u) * S.codeProj).trace := by
      simp only [Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm S.encodeIsoᴴ, Matrix.mul_assoc, Matrix.mul_assoc,
        ← QECSystem.codeProj_def, ← Matrix.mul_assoc]
    have hkmul :
        (S.kraus (eE.symm v))ᴴ * S.kraus (eE.symm u) =
          Matrix.single (eQ.symm v) (eQ.symm u) (1 : ℂ) := by
      rw [hkraus v, hkraus u]
      ext x y
      rw [Matrix.mul_apply, Matrix.single_apply, Fintype.sum_eq_single (eQ.symm 0)]
      · simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
        by_cases h1 : eQ.symm v = x <;> by_cases h2 : eQ.symm u = y
        · simp [← h1, ← h2]
        · simp [← h1, h2]
        · simp [h1, ← h2]
        · simp [h1, h2]
      · intro z hz; simp [Matrix.conjTranspose_apply, hz.symm]
    have htr_single :
        (Matrix.single (eQ.symm v) (eQ.symm u) (1 : ℂ) * S.codeProj).trace =
          S.codeProj (eQ.symm u) (eQ.symm v) := by
      rw [Matrix.trace]
      simp_rw [Matrix.diag_apply, Matrix.mul_apply]
      rw [Fintype.sum_eq_single (eQ.symm v)]
      · rw [Fintype.sum_eq_single (eQ.symm u)]
        · simp
        · intro y hy; simp [hy.symm]
      · intro x hx
        exact Finset.sum_eq_zero fun y _ ↦ by simp [hx.symm]
    rw [hcyc, hkmul, htr_single, hcode, Matrix.add_apply, Matrix.single_apply,
      Matrix.single_apply]
    fin_cases u <;> fin_cases v <;> norm_num [eQ]
  let W_E : Matrix (Fin 2) S.ErrIdx ℂ :=
    Matrix.of fun i v ↦ if (eE v).val = i.val then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hWE_env : W_Eᴴ * W_E = S.envState := by
    ext u v
    rw [← eE.symm_apply_apply u, ← eE.symm_apply_apply v, henv_idx, Matrix.mul_apply,
      Fin.sum_univ_two]
    simp only [W_E, Matrix.conjTranspose_apply, Matrix.of_apply, eE.apply_symm_apply]
    generalize eE u = du
    generalize eE v = dv
    fin_cases du <;> fin_cases dv <;> simp [RCLike.star_def, hsq2]
  have hWE_id : W_E * W_Eᴴ = (Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hWE_entry (i : Fin 2) (v : S.ErrIdx) :
        W_E i v = if (eE v).val = i.val then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := rfl
    ext i j
    rw [Matrix.mul_apply]
    simp_rw [Matrix.conjTranspose_apply, hWE_entry]
    rw [← eE.symm.sum_comp, Fin.sum_univ_three, Fintype.card_fin, Nat.cast_ofNat,
      Matrix.smul_apply, Matrix.one_apply, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_inv]
    simp only [eE.apply_symm_apply]
    fin_cases i <;> fin_cases j <;> simp [RCLike.star_def, hsq2]
  have hS_AQ : S.postErrorState.vonNeumannEntropy = Real.log 2 := by
    rw [← S.vonNeumannEntropy_envState_eq_postErrorState, ← hWE_env,
      Matrix.vonNeumannEntropy_conjTranspose_mul_self, hWE_id,
      Matrix.vonNeumannEntropy_inv_card_smul_one, Fintype.card_fin, Nat.cast_ofNat]
  rw [S.aqecRelativeEntropy_eq_neg_coherentInformation_add_log, S.coherentInformation_def,
    hS_Q, hS_AQ, eraseToZeroQEC_codeDim, Nat.cast_ofNat]
  ring

/-- Counterexample refuting SI Eq. (S18) `S(Λ + B ‖ Λ) ≤ h_K(1 - F_e(R ∘ N ∘ E))` (missing
factor of `2` relative to Main Text Eq. 6 and SI Eq. S16): for a 2-dimensional code (`K = 2`)
inside a 3-dimensional physical space with replacement noise `N(ρ) = Tr(ρ) |0⟩⟨0|` and
orthogonal-state recovery `R(σ) = Tr(σ) |2⟩⟨2|`, `S(Λ + B ‖ Λ) = 2 log 2 = log 4` whereas
`F_e(R ∘ N ∘ E) = 0` and `h_2(1) = log 3 < 2 log 2`. -/
theorem counterexample_si_eq_S18.{uQ, uC, uE} :
    ∃ (S : QECSystem.{uQ, uC, uE}) (R : QuantumChannel S.Q S.Q),
      S.codeDim = 2 ∧
      S.aqecRelativeEntropy = 2 * Real.log 2 ∧
      S.entanglementFidelity R = 0 ∧
      binaryQuantumFano S.codeDim (1 - S.entanglementFidelity R) = Real.log 3 ∧
      binaryQuantumFano S.codeDim (1 - S.entanglementFidelity R) < S.aqecRelativeEntropy := by
  have hFe0 :
      eraseToZeroQEC.{uQ, uC, uE}.entanglementFidelity orthoResetChannel.{uQ, uC, uE} = 0 := by
    rw [orthoResetChannel, QECSystem.entanglementFidelity_ofKraus]
    refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
    have hEF :
        eraseToZeroQEC.{uQ, uC, uE}.encodeIsoᴴ * orthoResetKraus.{uQ, uC, uE} w = 0 := by
      ext q y
      let z2 : eraseToZeroQEC.{uQ, uC, uE}.Q := ⟨2⟩
      rw [Matrix.mul_apply, Fintype.sum_eq_single z2]
      · have h0 : eraseToZeroQEC.{uQ, uC, uE}.encodeIsoᴴ q z2 = 0 := by
          rw [Matrix.conjTranspose_apply]
          change star (if (2 : ℕ) = q.down.val then (1 : ℂ) else 0) = 0
          have hq : q.down.val < 2 := q.down.isLt
          simp [Nat.ne_of_gt hq]
        rw [h0, zero_mul, Matrix.zero_apply]
      · intro z hz; simp [orthoResetKraus_apply_ne_row w z y hz.symm]
    have hPF0 :
        eraseToZeroQEC.{uQ, uC, uE}.codeProj * orthoResetKraus.{uQ, uC, uE} w = 0 := by
      rw [QECSystem.codeProj_def, Matrix.mul_assoc, hEF, Matrix.mul_zero]
    have htr0 : (eraseToZeroQEC.{uQ, uC, uE}.codeProj * orthoResetKraus.{uQ, uC, uE} w *
        eraseToZeroQEC.{uQ, uC, uE}.kraus u *
        eraseToZeroQEC.{uQ, uC, uE}.codeProj).trace = 0 := by
      rw [hPF0, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero]
    rw [htr0, mul_zero, norm_zero, sq, mul_zero]
  have hfano : binaryQuantumFano eraseToZeroQEC.{uQ, uC, uE}.codeDim
      (1 - eraseToZeroQEC.{uQ, uC, uE}.entanglementFidelity orthoResetChannel.{uQ, uC, uE}) =
      Real.log 3 := by
    rw [eraseToZeroQEC_codeDim, hFe0, sub_zero, binaryQuantumFano_one]
    norm_num
  have hlt : binaryQuantumFano eraseToZeroQEC.{uQ, uC, uE}.codeDim
      (1 - eraseToZeroQEC.{uQ, uC, uE}.entanglementFidelity orthoResetChannel.{uQ, uC, uE}) <
      eraseToZeroQEC.{uQ, uC, uE}.aqecRelativeEntropy := by
    rw [hfano, eraseToZeroQEC_aqecRelativeEntropy]
    have hlog4 : 2 * Real.log 2 = Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
    rw [hlog4]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  exact ⟨eraseToZeroQEC.{uQ, uC, uE}, orthoResetChannel.{uQ, uC, uE}, eraseToZeroQEC_codeDim,
    eraseToZeroQEC_aqecRelativeEntropy, hFe0, hfano, hlt⟩

end Papers.arxiv_2312_16991
