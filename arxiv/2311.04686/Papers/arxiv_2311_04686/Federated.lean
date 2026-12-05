module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhanbo Feng, Yuanjie Wang, Jie Li, Fan
   Yang, Jiong Lou, Tiebin Mi, Robert. C. Qiu, Zhenyu Liao, "Robust and Communication-Efficient
   Federated Domain Adaptation via Random Features", arXiv:2311.04686,
   https://arxiv.org/abs/2311.04686. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04686.Defs
public import Papers.arxiv_2311_04686.LinearAlgebra
public import Papers.arxiv_2311_04686.PerformanceGuarantee

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Federated Domain Adaptation (Section 4), Remark 2, and Non-Vacuity Witness (`arXiv:2311.04686`)

This module formalizes the federated domain adaptation properties of Section 4 and Remark 2 of
`arXiv:2311.04686`, together with an unconditional intended-domain non-vacuity witness:

* **Pairwise FedRF-TCA MMD equivalence (`fedRfTcaMmdLoss_eq_rfTcaLoss_zero`, `eq:def_mmd_loss`)**:
  `(Φ_S ℓ_S + Φ_T ℓ_T)ᵀ W Wᵀ (Φ_S ℓ_S + Φ_T ℓ_T)` equals the unregularized RF-TCA MMD objective
  `rfTcaLoss Φ ℓ 0 W` on the concatenated feature matrix `Φ = [Φ_S | Φ_T]`.
* **Remark 2 (`rem:feature_protection`, privacy properties)**:
  - Sample-size non-identifiability (`rem_feature_protection_sample_size`): replicating a client
    dataset `k ≥ 1` times preserves `compressedSourceMessage` and `compressedTargetMessage`.
  - Raw-data non-uniqueness (`rem_feature_protection_periodic_shift`,
    `rem_feature_protection_exists_distinct_of_isUnit`,
    `rem_feature_protection_exists_distinct_of_lt`,
    `rem_feature_protection_unknown_omega_scaling`): distinct data matrices `X' ≠ X` yield the
    exact same `rffMatrix Ω X` via `2π`-periodicity shifts, kernel shifts when `N < p`, and
    unknown-`Ω` rescaling.
* **Joint non-vacuity witness (`nonvacuity_witness_rff_tca`)**:
  A concrete 4-point 2D Gaussian kernel dataset (`p = 2, n = 4, n_S = n_T = 2, m = 1, σ = 1, γ = 1`)
  simultaneously satisfying strict positive definiteness of `K` and a strictly positive top
  eigen-gap `λ_0(A_R) - λ_1(A_R) ≥ 1 / 20 > 0`.
-/

public section

noncomputable section

open Real
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2311_04686

/-! ### 1. Section 4 (`eq:def_mmd_loss`) and Remark 2 (`rem:feature_protection`) -/

section FederatedProperties

/-- **Section 4.1 (`eq:def_mmd_loss`)**:
The pairwise FedRF-TCA MMD loss `(Φ_S ℓ_S + Φ_T ℓ_T)ᵀ W Wᵀ (Φ_S ℓ_S + Φ_T ℓ_T)` equals the
unregularized RF-TCA MMD objective `rfTcaLoss Φ ℓ 0 W` on the concatenated feature matrix
`Φ = [Φ_S | Φ_T] ∈ ℝ^{2N × (n_S + n_T)}`. -/
theorem fedRfTcaMmdLoss_eq_rfTcaLoss_zero {N nS nT m : ℕ}
    (ΦS : Matrix (Fin N ⊕ Fin N) (Fin nS) ℝ)
    (ΦT : Matrix (Fin N ⊕ Fin N) (Fin nT) ℝ)
    (W : Matrix (Fin N ⊕ Fin N) (Fin m) ℝ) :
    let Φ : Matrix (Fin N ⊕ Fin N) (Fin (nS + nT)) ℝ :=
      Matrix.of fun r i ↦ if h : (i : ℕ) < nS then ΦS r ⟨(i : ℕ), h⟩
        else ΦT r ⟨(i : ℕ) - nS, by omega⟩
    let isSource : Fin (nS + nT) → Bool := fun i ↦ decide ((i : ℕ) < nS)
    fedRfTcaMmdLoss ΦS ΦT W = rfTcaLoss Φ (tcaLabelVec isSource) 0 W := by
  dsimp only
  let Φ : Matrix (Fin N ⊕ Fin N) (Fin (nS + nT)) ℝ :=
    Matrix.of fun r i ↦ if h : (i : ℕ) < nS then ΦS r ⟨(i : ℕ), h⟩
      else ΦT r ⟨(i : ℕ) - nS, by omega⟩
  let isSource : Fin (nS + nT) → Bool := fun i ↦ decide ((i : ℕ) < nS)
  have hS : sourceCount isSource = nS := by
    rw [sourceCount_eq_card]
    have hcm : (Finset.univ.filter fun i : Fin (nS + nT) ↦ isSource i = true).card =
        (Finset.univ : Finset (Fin nS)).card := by
      refine Finset.card_bij
        (fun (i : Fin (nS + nT)) hi ↦
          (⟨(i : ℕ), by simpa [isSource] using (Finset.mem_filter.mp hi).2⟩ : Fin nS))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)) ?_
      intro j _
      exact ⟨⟨(j : ℕ), by omega⟩, by simp [isSource, j.isLt], Fin.ext rfl⟩
    simpa using hcm
  have hT : targetCount isSource = nT := by
    have hsum := sourceCount_add_targetCount isSource
    omega
  have hv_eq : Φ *ᵥ tcaLabelVec isSource =
      compressedSourceMessage ΦS + compressedTargetMessage ΦT := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, compressedSourceMessage_eq,
      compressedTargetMessage_eq, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, onesVec_apply,
      mul_one]
    rw [Fin.sum_univ_add]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsrc : isSource (Fin.castAdd nT j) = true := by simp [isSource]
      simp [Φ, tcaLabelVec_apply, hsrc, hS, mul_comm]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have htgt : isSource (Fin.natAdd nS j) = false := by simp [isSource]
      simp [Φ, tcaLabelVec_apply, htgt, hT, mul_comm]
  rw [fedRfTcaMmdLoss_eq_quad, rfTcaLoss_eq_add, zero_mul, add_zero, ← hv_eq]
  set v := Φ *ᵥ tcaLabelVec isSource
  have hM : Φ * Matrix.vecMulVec (tcaLabelVec isSource) (tcaLabelVec isSource) * Φᵀ =
      Matrix.vecMulVec v v := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply, v, Matrix.mulVec,
      dotProduct]
    rw [Finset.sum_mul]
    calc
      ∑ i : Fin (nS + nT), (∑ j : Fin (nS + nT), Φ a j * (tcaLabelVec isSource j *
            tcaLabelVec isSource i)) * Φ b i
        = ∑ i : Fin (nS + nT), ∑ j : Fin (nS + nT),
            (Φ a j * tcaLabelVec isSource j) * (Φ b i * tcaLabelVec isSource i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin (nS + nT), ∑ i : Fin (nS + nT),
            (Φ a j * tcaLabelVec isSource j) * (Φ b i * tcaLabelVec isSource i) :=
          Finset.sum_comm
      _ = ∑ j : Fin (nS + nT), Φ a j * tcaLabelVec isSource j *
            ∑ i : Fin (nS + nT), Φ b i * tcaLabelVec isSource i := by
          refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum ..).symm
  have htr :
      (Wᵀ * Φ * Matrix.vecMulVec (tcaLabelVec isSource) (tcaLabelVec isSource) * Φᵀ * W).trace =
      (Wᵀ * Matrix.vecMulVec v v * W).trace := by
    rw [← hM]; simp [Matrix.mul_assoc]
  rw [htr]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
  calc
    ∑ r : Fin N ⊕ Fin N, v r * ∑ s : Fin N ⊕ Fin N, (∑ j : Fin m, W r j * W s j) * v s
      = ∑ r : Fin N ⊕ Fin N, ∑ s : Fin N ⊕ Fin N, ∑ j : Fin m, W r j * v r * (v s * W s j) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ s : Fin N ⊕ Fin N, ∑ r : Fin N ⊕ Fin N, ∑ j : Fin m, W r j * v r * (v s * W s j) :=
        Finset.sum_comm
    _ = ∑ s : Fin N ⊕ Fin N, ∑ j : Fin m, ∑ r : Fin N ⊕ Fin N, W r j * v r * (v s * W s j) := by
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
    _ = ∑ j : Fin m, ∑ s : Fin N ⊕ Fin N, ∑ r : Fin N ⊕ Fin N, W r j * v r * (v s * W s j) :=
        Finset.sum_comm
    _ = ∑ j : Fin m, ∑ s : Fin N ⊕ Fin N, (∑ r : Fin N ⊕ Fin N, W r j * (v r * v s)) * W s j := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ by ring

/-- **Remark 2(i) (`rem:feature_protection`, sample-size non-identifiability)**:
Duplicating every client sample `k ≥ 1` times multiplies the sample size from `n_S` to `k * n_S`
while leaving `compressedSourceMessage` (and `compressedTargetMessage`) identically unchanged in
`ℝ^{2N}`. Thus no observer seeing only compressed messages can infer `n_S` or `n_T`. -/
theorem rem_feature_protection_sample_size {N nS k : ℕ} (hnS : 1 ≤ nS) (hk : 1 ≤ k)
    (ΦS : Matrix (Fin N ⊕ Fin N) (Fin nS) ℝ) :
    let ΦS_rep : Matrix (Fin N ⊕ Fin N) (Fin (k * nS)) ℝ :=
      Matrix.of fun r j ↦ ΦS r ⟨(j : ℕ) % nS, Nat.mod_lt _ (by omega)⟩
    compressedSourceMessage ΦS_rep = compressedSourceMessage ΦS ∧
      compressedTargetMessage ΦS_rep = compressedTargetMessage ΦS := by
  dsimp only
  let ΦS_rep : Matrix (Fin N ⊕ Fin N) (Fin (k * nS)) ℝ :=
    Matrix.of fun r j ↦ ΦS r ⟨(j : ℕ) % nS, Nat.mod_lt _ (by omega)⟩
  have hnS_pos : 0 < nS := by omega
  have hsum : ∀ r : Fin N ⊕ Fin N,
      ∑ j : Fin (k * nS), ΦS_rep r j = (k : ℝ) * ∑ i : Fin nS, ΦS r i := by
    intro r
    let e : Fin k × Fin nS ≃ Fin (k * nS) :=
      { toFun := fun p ↦ ⟨(p.1 : ℕ) * nS + (p.2 : ℕ), by
          have h1 : (p.1 : ℕ) + 1 ≤ k := p.1.isLt
          have h2 : (p.1 : ℕ) * nS + nS ≤ k * nS := by nlinarith
          omega⟩
        invFun := fun j ↦ (⟨(j : ℕ) / nS, Nat.div_lt_of_lt_mul (by
            simpa [Nat.mul_comm] using j.isLt)⟩, ⟨(j : ℕ) % nS, Nat.mod_lt _ hnS_pos⟩)
        left_inv := fun ⟨a, i⟩ ↦ by
          ext
          · dsimp
            rw [Nat.mul_comm (a : ℕ) nS, Nat.mul_add_div hnS_pos, Nat.div_eq_of_lt i.isLt, add_zero]
          · dsimp
            rw [Nat.mul_comm (a : ℕ) nS, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
        right_inv := fun j ↦ by
          ext
          dsimp
          rw [mul_comm, Nat.div_add_mod] }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hval : ∀ (a : Fin k) (i : Fin nS), ΦS_rep r (e (a, i)) = ΦS r i := by
      intro a i
      have hmod : ((e (a, i) : Fin (k * nS)) : ℕ) % nS = (i : ℕ) := by
        dsimp [e]
        rw [Nat.mul_comm (a : ℕ) nS, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
      simp [ΦS_rep, hmod]
    simp_rw [hval]
    simp
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (nS : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · ext r
    change (compressedSourceMessage ΦS_rep) r = (compressedSourceMessage ΦS) r
    rw [compressedSourceMessage_eq, compressedSourceMessage_eq, Matrix.mulVec_smul,
      Matrix.mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, onesVec_apply, mul_one]
    rw [hsum r]
    push_cast
    field_simp [hk0, hn0]
  · ext r
    change (compressedTargetMessage ΦS_rep) r = (compressedTargetMessage ΦS) r
    rw [compressedTargetMessage_eq, compressedTargetMessage_eq, Matrix.mulVec_smul,
      Matrix.mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, onesVec_apply, mul_one]
    rw [hsum r]
    push_cast
    field_simp [hk0, hn0]

/-- **Remark 2(ii) (`rem:feature_protection`, periodicity non-uniqueness for fixed `Ω`)**:
Any shift vector `v ∈ ℝ^p` satisfying `(Ω v)_k ∈ 2π ℤ` for all `k : Fin N` leaves
`rffMatrix Ω X` invariant when added to the columns of `X`. -/
theorem rem_feature_protection_periodic_shift {N p n : ℕ}
    (Ω : Matrix (Fin N) (Fin p) ℝ) (X : Matrix (Fin p) (Fin n) ℝ)
    (v : Fin p → ℝ) (z : Fin N → ℤ) (hz : ∀ k : Fin N, (Ω *ᵥ v) k = (z k : ℝ) * (2 * Real.pi)) :
    let X' : Matrix (Fin p) (Fin n) ℝ := Matrix.of fun a j ↦ X a j + v a
    rffMatrix Ω X' = rffMatrix Ω X := by
  intro X'
  have hmul : ∀ k j, (Ω * X') k j = (Ω * X) k j + (z k : ℝ) * (2 * Real.pi) := fun k j ↦ by
    have h1 : (Ω * X') k j = (Ω * X) k j + (Ω *ᵥ v) k := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, X', Matrix.of_apply, mul_add,
        Finset.sum_add_distrib]
    rw [h1, hz k]
  ext r j
  cases r with
  | inl k =>
    rw [rffMatrix_inl_apply, rffMatrix_inl_apply, hmul k j, Real.cos_add_int_mul_two_pi]
  | inr k =>
    rw [rffMatrix_inr_apply, rffMatrix_inr_apply, hmul k j, Real.sin_add_int_mul_two_pi]

/-- **Remark 2(ii) (`rem:feature_protection`, existence of distinct raw data `X' ≠ X` for fixed
invertible square `Ω`)**: for `1 ≤ p`, `1 ≤ n`, and any invertible `Ω ∈ ℝ^{p × p}`, there exists
`X' ≠ X` with `rffMatrix Ω X' = rffMatrix Ω X` (constructed via `v = Ω⁻¹ (2π 1_p)`). -/
theorem rem_feature_protection_exists_distinct_of_isUnit {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {Ω : Matrix (Fin p) (Fin p) ℝ} (hΩ : IsUnit Ω) (X : Matrix (Fin p) (Fin n) ℝ) :
    ∃ X' : Matrix (Fin p) (Fin n) ℝ, X' ≠ X ∧ rffMatrix Ω X' = rffMatrix Ω X := by
  let b : Fin p → ℝ := fun _ ↦ 2 * Real.pi
  let v : Fin p → ℝ := Ω⁻¹ *ᵥ b
  have hΩmul : Ω * Ω⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Ω ((Matrix.isUnit_iff_isUnit_det Ω).mp hΩ)
  have hΩv : ∀ k : Fin p, (Ω *ᵥ v) k = ((1 : ℤ) : ℝ) * (2 * Real.pi) := fun k ↦ by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, hΩmul, Matrix.one_mulVec]
    simp [b]
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h0 := hΩv ⟨0, by omega⟩
    rw [hv0, Matrix.mulVec_zero, Pi.zero_apply] at h0
    have hpi : 0 < 2 * Real.pi := by positivity
    simp only [Int.cast_one, one_mul] at h0
    linarith
  let X' : Matrix (Fin p) (Fin n) ℝ := Matrix.of fun a j ↦ X a j + v a
  refine ⟨X', ?_, rem_feature_protection_periodic_shift Ω X v (fun _ ↦ 1) hΩv⟩
  intro hEq
  apply hv_ne
  ext a
  have h := congrFun (congrFun hEq a) ⟨0, by omega⟩
  simp only [X', Matrix.of_apply, add_eq_left] at h
  exact h

/-- **Remark 2(ii) (`rem:feature_protection`, existence of distinct raw data `X' ≠ X` when
`N < p`)**: whenever `N < p` and `1 ≤ n`, every `(Ω, X)` admits `X' ≠ X` with
`rffMatrix Ω X' = rffMatrix Ω X` (via any nonzero kernel vector of `Ω`). -/
theorem rem_feature_protection_exists_distinct_of_lt {N p n : ℕ} (hNp : N < p) (hn : 1 ≤ n)
    (Ω : Matrix (Fin N) (Fin p) ℝ) (X : Matrix (Fin p) (Fin n) ℝ) :
    ∃ X' : Matrix (Fin p) (Fin n) ℝ, X' ≠ X ∧ rffMatrix Ω X' = rffMatrix Ω X := by
  let f : (Fin p → ℝ) →ₗ[ℝ] (Fin N → ℝ) := Matrix.mulVecLin Ω
  have hfin : Module.finrank ℝ (Fin N → ℝ) < Module.finrank ℝ (Fin p → ℝ) := by
    simp [hNp]
  have hnot_inj : ¬ Function.Injective f := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  have hker_ne : LinearMap.ker f ≠ ⊥ := by
    intro hbot
    exact hnot_inj (LinearMap.ker_eq_bot.mp hbot)
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hΩv : ∀ k : Fin N, (Ω *ᵥ v) k = ((0 : ℤ) : ℝ) * (2 * Real.pi) := fun k ↦ by
    have h0 : Ω *ᵥ v = 0 := hv_ker
    simp [h0]
  let X' : Matrix (Fin p) (Fin n) ℝ := Matrix.of fun a j ↦ X a j + v a
  refine ⟨X', ?_, rem_feature_protection_periodic_shift Ω X v (fun _ ↦ 0) hΩv⟩
  intro hEq
  apply hv_ne
  ext a
  have h := congrFun (congrFun hEq a) ⟨0, by omega⟩
  simp only [X', Matrix.of_apply, add_eq_left] at h
  exact h

/-- **Remark 2(ii) (`rem:feature_protection`, unknown-`Ω` scaling symmetry)**:
For any nonzero `c : ℝ`, `(c • Ω, c⁻¹ • X)` produces the exact same `rffMatrix` as `(Ω, X)`. -/
theorem rem_feature_protection_unknown_omega_scaling {N p n : ℕ}
    (Ω : Matrix (Fin N) (Fin p) ℝ) (X : Matrix (Fin p) (Fin n) ℝ) {c : ℝ} (hc : c ≠ 0) :
    rffMatrix (c • Ω) (c⁻¹ • X) = rffMatrix Ω X := by
  have hmul : (c • Ω) * (c⁻¹ • X) = Ω * X := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  ext r j
  cases r with
  | inl k => simp only [rffMatrix_inl_apply, hmul]
  | inr k => simp only [rffMatrix_inr_apply, hmul]

end FederatedProperties

/-! ### 2. Joint Non-Vacuity Witness on an Intended-Domain 2D Gaussian Kernel Instance -/

section NonVacuityWitness

/-- Explicit 4-point 2D dataset `X = [(-1, 0), (1, 0), (0, -2), (0, 2)]`. -/
private abbrev witnessX : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![-1, 1, 0, 0], ![0, 0, -2, 2]]

/-- Explicit Gaussian kernel entry formulas for `witnessX` at `σ = 1`. -/
private lemma witness_kernel_entries :
    let K := gaussianKernelMatrix 1 witnessX
    let a := Real.exp (-2)
    let b := Real.exp (-8)
    let c := Real.exp (-(5 / 2 : ℝ))
    K 0 0 = 1 ∧ K 1 1 = 1 ∧ K 2 2 = 1 ∧ K 3 3 = 1 ∧
    K 0 1 = a ∧ K 1 0 = a ∧ K 2 3 = b ∧ K 3 2 = b ∧
    K 0 2 = c ∧ K 0 3 = c ∧ K 1 2 = c ∧ K 1 3 = c ∧
    K 2 0 = c ∧ K 3 0 = c ∧ K 2 1 = c ∧ K 3 1 = c := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [gaussianKernelMatrix_apply, witnessX, Fin.sum_univ_two]
    <;> norm_num

/-- Numerical exponential bounds for `a = exp(-2)`, `b = exp(-8)`, `c = exp(-5/2)`. -/
private lemma witness_exp_bounds :
    (1 / 9 : ℝ) < Real.exp (-2) ∧ Real.exp (-2) < 1 / 4 ∧
      Real.exp (-8) < 1 / 256 ∧ Real.exp (-(5 / 2 : ℝ)) < 1 / 4 := by
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (x := (1 : ℝ)) (by norm_num)
    linarith
  have he_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have ha_gt : (1 / 9 : ℝ) < Real.exp (-2) := by
    have h1 : Real.exp 2 < 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (Real.exp_pos 2) h1
  have ha_lt : Real.exp (-2) < 1 / 4 := by
    have h1 : (4 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) h1
  have hb_lt : Real.exp (-8) < 1 / 256 := by
    have h1 : (256 : ℝ) < Real.exp 8 := by
      have h2 : (4 : ℝ) < Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
      have h4 : (16 : ℝ) < Real.exp 4 := by
        rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 2]
      rw [show (8 : ℝ) = 4 + 4 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 4]
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) h1
  have hc_lt : Real.exp (-(5 / 2 : ℝ)) < 1 / 4 :=
    lt_trans (Real.exp_lt_exp.mpr (by norm_num)) ha_lt
  exact ⟨ha_gt, ha_lt, hb_lt, hc_lt⟩

/-- Strict positive definiteness of `gaussianKernelMatrix 1 witnessX`. -/
private lemma witness_posDef : (gaussianKernelMatrix 1 witnessX).PosDef := by
  let K := gaussianKernelMatrix 1 witnessX
  set a := Real.exp (-2)
  set b := Real.exp (-8)
  set c := Real.exp (-(5 / 2 : ℝ))
  have ha_pos : 0 < a := Real.exp_pos _
  have hb_pos : 0 < b := Real.exp_pos _
  have hc_pos : 0 < c := Real.exp_pos _
  obtain ⟨_, ha_lt, hb_lt, hc_lt⟩ := witness_exp_bounds
  obtain ⟨hK00, hK11, hK22, hK33, hK01, hK10, hK23, hK32,
    hK02, hK03, hK12, hK13, hK20, hK30, hK21, hK31⟩ := witness_kernel_entries
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨gaussianKernelMatrix_isHermitian 1 witnessX, fun u hu ↦ ?_⟩
  simp only [star_trivial]
  have hquad : u ⬝ᵥ (K *ᵥ u) =
      (1 - a) / 2 * (u 0 - u 1) ^ 2 + (1 - b) / 2 * (u 2 - u 3) ^ 2 +
      (1 + a) / 2 * (u 0 + u 1) ^ 2 + (1 + b) / 2 * (u 2 + u 3) ^ 2 +
      2 * c * (u 0 + u 1) * (u 2 + u 3) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, K,
      hK00, hK11, hK22, hK33, hK01, hK10, hK23, hK32,
      hK02, hK03, hK12, hK13, hK20, hK30, hK21, hK31]
    ring
  change 0 < u ⬝ᵥ (K *ᵥ u)
  rw [hquad]
  have hcross : -((1 / 4 : ℝ) * ((u 0 + u 1) ^ 2 + (u 2 + u 3) ^ 2)) ≤
      2 * c * (u 0 + u 1) * (u 2 + u 3) := by
    have h1 : 0 ≤ c * (u 0 + u 1 + (u 2 + u 3)) ^ 2 := by positivity
    have h2 : 0 ≤ (1 / 4 - c) * ((u 0 + u 1) ^ 2 + (u 2 + u 3) ^ 2) :=
      mul_nonneg (by linarith) (by positivity)
    have h5 : (1 / 4 : ℝ) * ((u 0 + u 1) ^ 2 + (u 2 + u 3) ^ 2) +
        2 * c * (u 0 + u 1) * (u 2 + u 3) =
        c * (u 0 + u 1 + (u 2 + u 3)) ^ 2 +
        (1 / 4 - c) * ((u 0 + u 1) ^ 2 + (u 2 + u 3) ^ 2) := by ring
    linarith
  have hlb : (1 / 4 : ℝ) * ((u 0 - u 1) ^ 2 + (u 2 - u 3) ^ 2 +
      (u 0 + u 1) ^ 2 + (u 2 + u 3) ^ 2) ≤
      (1 - a) / 2 * (u 0 - u 1) ^ 2 + (1 - b) / 2 * (u 2 - u 3) ^ 2 +
      (1 + a) / 2 * (u 0 + u 1) ^ 2 + (1 + b) / 2 * (u 2 + u 3) ^ 2 +
      2 * c * (u 0 + u 1) * (u 2 + u 3) := by
    have h1 : 0 ≤ ((1 - a) / 2 - 1 / 4) * (u 0 - u 1) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have h2 : 0 ≤ ((1 - b) / 2 - 1 / 4) * (u 2 - u 3) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have h3 : 0 ≤ ((1 + a) / 2 - 1 / 2) * (u 0 + u 1) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have h4 : 0 ≤ ((1 + b) / 2 - 1 / 2) * (u 2 + u 3) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hsum_pos : 0 < (u 0 - u 1) ^ 2 + (u 2 - u 3) ^ 2 +
      (u 0 + u 1) ^ 2 + (u 2 + u 3) ^ 2 := by
    have heq : (u 0 - u 1) ^ 2 + (u 2 - u 3) ^ 2 + (u 0 + u 1) ^ 2 + (u 2 + u 3) ^ 2 =
        2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by ring
    rw [heq]
    have hne : ∃ i : Fin 4, u i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hu (funext hall)
    obtain ⟨i, hi⟩ := hne
    have hs0 := sq_nonneg (u 0)
    have hs1 := sq_nonneg (u 1)
    have hs2 := sq_nonneg (u 2)
    have hs3 := sq_nonneg (u 3)
    fin_cases i
    · have h0 : u 0 ≠ 0 := hi; linarith [sq_pos_of_ne_zero h0]
    · have h1 : u 1 ≠ 0 := hi; linarith [sq_pos_of_ne_zero h1]
    · have h2 : u 2 ≠ 0 := hi; linarith [sq_pos_of_ne_zero h2]
    · have h3 : u 3 ≠ 0 := hi; linarith [sq_pos_of_ne_zero h3]
  linarith

/-- Label-vector entry values for the 4-point balanced witness. -/
private lemma witness_label_vals :
    let isSource : Fin 4 → Bool := fun i ↦ decide ((i : ℕ) < 2)
    let ℓ := tcaLabelVec isSource
    sourceCount isSource = 2 ∧ targetCount isSource = 2 ∧
      ℓ 0 = 1 / 2 ∧ ℓ 1 = 1 / 2 ∧ ℓ 2 = -(1 / 2) ∧ ℓ 3 = -(1 / 2) := by
  dsimp only
  let isSource : Fin 4 → Bool := fun i ↦ decide ((i : ℕ) < 2)
  have hS : sourceCount isSource = 2 := by rw [sourceCount_eq_card]; decide
  have hT : targetCount isSource = 2 := by rw [targetCount_eq_card]; decide
  have h0 : isSource 0 = true := by decide
  have h1 : isSource 1 = true := by decide
  have h2 : isSource 2 = false := by decide
  have h3 : isSource 3 = false := by decide
  refine ⟨hS, hT, ?_, ?_, ?_, ?_⟩
  · change tcaLabelVec isSource 0 = 1 / 2
    rw [tcaLabelVec_apply, h0]; simp [hS]
  · change tcaLabelVec isSource 1 = 1 / 2
    rw [tcaLabelVec_apply, h1]; simp [hS]
  · change tcaLabelVec isSource 2 = -(1 / 2)
    rw [tcaLabelVec_apply, h2]; simp [hT]
  · change tcaLabelVec isSource 3 = -(1 / 2)
    rw [tcaLabelVec_apply, h3]; simp [hT]

/-- Lower bound `1 - exp(-8) ≤ λ_0(A_R)` on the 4-point witness. -/
private lemma witness_lam0_ge :
    let ℓ := tcaLabelVec (fun i : Fin 4 ↦ decide ((i : ℕ) < 2))
    let hAR := rTcaOperator_isHermitian (gaussianKernelMatrix_isHermitian 1 witnessX) ℓ 1
    1 - Real.exp (-8) ≤ Matrix.OrderedSVD.hermitianEigVal hAR ⟨0, by omega⟩ := by
  dsimp only
  let ℓ := tcaLabelVec (fun i : Fin 4 ↦ decide ((i : ℕ) < 2))
  let K := gaussianKernelMatrix 1 witnessX
  let hK := gaussianKernelMatrix_isHermitian 1 witnessX
  let hAR := rTcaOperator_isHermitian hK ℓ 1
  set b := Real.exp (-8)
  obtain ⟨_, _, hℓ0, hℓ1, hℓ2, hℓ3⟩ := witness_label_vals
  obtain ⟨_, _, _, _, _, _, hK23, hK32, hK02, hK03, hK12, hK13, _, _, _, _⟩ :=
    witness_kernel_entries
  let eB : Fin 4 → ℝ := ![0, 0, (Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹]
  have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hHeB : centeringMatrix 4 *ᵥ eB = eB := by
    apply centeringMatrix_mulVec_of_sum_eq_zero
    simp [Fin.sum_univ_four, eB]
  have hKeB : K *ᵥ eB = (1 - b) • eB := by
    ext i; fin_cases i
    · change (K *ᵥ eB) 0 = ((1 - b) • eB) 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, eB, K, hK02, hK03]
    · change (K *ᵥ eB) 1 = ((1 - b) • eB) 1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, eB, K, hK12, hK13]
    · change (K *ᵥ eB) 2 = ((1 - b) • eB) 2
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, eB, K, hK23]; ring
    · change (K *ᵥ eB) 3 = ((1 - b) • eB) 3
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, eB, K, hK32]; ring
  have hℓKeB : (K *ᵥ ℓ) ⬝ᵥ eB = 0 := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK.isSymm, hKeB,
      smul_dotProduct, smul_eq_mul]
    have hℓeB : eB ⬝ᵥ ℓ = 0 := by
      simp only [dotProduct, Fin.sum_univ_four, ℓ, hℓ0, hℓ1, hℓ2, hℓ3, eB, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hℓeB, mul_zero]
  have hAR_eB : rTcaOperator K ℓ 1 *ᵥ eB = (1 - b) • eB := by
    rw [rTcaOperator_eq_smul, inv_one, one_smul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hHeB, schurTcaKernel_eq_sub, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hℓKeB]
    simp [hKeB, Matrix.mulVec_smul, hHeB]
  have heB_norm : eB ⬝ᵥ eB = 1 := by
    simp only [dotProduct, Fin.sum_univ_four, eB, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linarith [hsq2]
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hAR
  let bas := hsym.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
  let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 eB
  have hx_norm : ∑ i : Fin 4, (bas.repr x i) ^ 2 = 1 := by
    have h1 : ∑ i : Fin 4, (bas.repr x i) ^ 2 = ‖x‖ ^ 2 := by
      rw [← bas.repr.norm_map x, EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [h1, EuclideanSpace.norm_sq_eq]
    simpa [dotProduct, x, Real.norm_eq_abs, sq_abs, sq] using heB_norm
  have hx_quad : eB ⬝ᵥ (rTcaOperator K ℓ 1 *ᵥ eB) =
      ∑ i : Fin 4, Matrix.OrderedSVD.hermitianEigVal hAR i * (bas.repr x i) ^ 2 := by
    have hx : x = ∑ i : Fin 4, (bas.repr x i) • bas i := (bas.sum_repr x).symm
    have hAx : Matrix.toEuclideanLin (rTcaOperator K ℓ 1) x =
        ∑ i : Fin 4, (bas.repr x i * Matrix.OrderedSVD.hermitianEigVal hAR i) • bas i := by
      conv_lhs => rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hsym.apply_eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)),
        Matrix.OrderedSVD.hermitianEigVal_def, smul_smul]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      rfl
    have hinn : eB ⬝ᵥ (rTcaOperator K ℓ 1 *ᵥ eB) =
        ⟪x, Matrix.toEuclideanLin (rTcaOperator K ℓ 1) x⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Matrix.toLpLin_apply, x, mul_comm]
    rw [hinn, hAx, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, real_inner_comm, ← OrthonormalBasis.repr_apply_apply]
    ring
  have hlhs : eB ⬝ᵥ (rTcaOperator K ℓ 1 *ᵥ eB) = 1 - b := by
    rw [hAR_eB, dotProduct_smul, heB_norm, smul_eq_mul, mul_one]
  have hle : ∑ i : Fin 4, Matrix.OrderedSVD.hermitianEigVal hAR i * (bas.repr x i) ^ 2 ≤
      Matrix.OrderedSVD.hermitianEigVal hAR ⟨0, by omega⟩ *
        ∑ i : Fin 4, (bas.repr x i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (Matrix.OrderedSVD.hermitianEigVal_antitone hAR (Fin.zero_le i)) (sq_nonneg _)
  rw [hx_norm, mul_one] at hle
  linarith

/-- Quadratic form upper bound for `schurTcaKernel` on centered vectors with `y 2 = y 3`. -/
private lemma witness_schur_upper (y : Fin 4 → ℝ)
    (hy_sum : y 0 + y 1 + y 2 + y 3 = 0) (hy23 : y 2 = y 3) (hy_norm_le : y ⬝ᵥ y ≤ 1) :
    let ℓ := tcaLabelVec (fun i : Fin 4 ↦ decide ((i : ℕ) < 2))
    let K := gaussianKernelMatrix 1 witnessX
    y ⬝ᵥ (schurTcaKernel K ℓ 1 *ᵥ y) ≤ 1 - Real.exp (-2) := by
  dsimp only
  let ℓ := tcaLabelVec (fun i : Fin 4 ↦ decide ((i : ℕ) < 2))
  let K := gaussianKernelMatrix 1 witnessX
  set a := Real.exp (-2)
  set b := Real.exp (-8)
  set c := Real.exp (-(5 / 2 : ℝ))
  have ha_pos : 0 < a := Real.exp_pos _
  have hb_pos : 0 < b := Real.exp_pos _
  have hc_pos : 0 < c := Real.exp_pos _
  obtain ⟨_, ha_lt, hb_lt, _⟩ := witness_exp_bounds
  obtain ⟨_, _, hℓ0, hℓ1, hℓ2, hℓ3⟩ := witness_label_vals
  obtain ⟨hK00, hK11, hK22, hK33, hK01, hK10, hK23, hK32,
    hK02, hK03, hK12, hK13, hK20, hK30, hK21, hK31⟩ := witness_kernel_entries
  set p := y 0 - y 1
  set q := y 0 + y 1
  have hy0 : y 0 = (q + p) / 2 := by ring
  have hy1 : y 1 = (q - p) / 2 := by ring
  have hy2 : y 2 = -q / 2 := by linarith
  have hy3 : y 3 = -q / 2 := by linarith
  have hy_sq : y ⬝ᵥ y = p ^ 2 / 2 + q ^ 2 := by
    simp only [dotProduct, Fin.sum_univ_four]
    rw [hy0, hy1, hy2, hy3]; ring
  set dL : ℝ := 1 + (a + b) / 2 - 2 * c
  have hℓKℓ : ℓ ⬝ᵥ (K *ᵥ ℓ) = dL := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, K, ℓ, hℓ0, hℓ1, hℓ2, hℓ3,
      hK00, hK11, hK22, hK33, hK01, hK10, hK23, hK32,
      hK02, hK03, hK12, hK13, hK20, hK30, hK21, hK31, dL]
    ring
  have hyKℓ : y ⬝ᵥ (K *ᵥ ℓ) = dL * q := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, K, ℓ, hℓ0, hℓ1, hℓ2, hℓ3,
      hK00, hK11, hK22, hK33, hK01, hK10, hK23, hK32,
      hK02, hK03, hK12, hK13, hK20, hK30, hK21, hK31, dL]
    rw [hy0, hy1, hy2, hy3]; ring
  have hyKy : y ⬝ᵥ (K *ᵥ y) = (1 - a) * (p ^ 2 / 2) + dL * q ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, K,
      hK00, hK11, hK22, hK33, hK01, hK10, hK23, hK32,
      hK02, hK03, hK12, hK13, hK20, hK30, hK21, hK31, dL]
    rw [hy0, hy1, hy2, hy3]; ring
  have hdL_nn : 0 ≤ dL := by
    rw [← hℓKℓ]
    simpa only [star_trivial] using
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp witness_posDef.posSemidef).2 ℓ
  have hdL_le : dL ≤ 1 + (1 / 4 + 1 / 256) / 2 := by dsimp only [dL]; linarith
  have hschur_y : y ⬝ᵥ (schurTcaKernel K ℓ 1 *ᵥ y) =
      (1 - a) * (p ^ 2 / 2) + (dL / (1 + dL)) * q ^ 2 := by
    rw [schurTcaKernel_eq_sub, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, Matrix.vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, op_smul_eq_mul]
    have hsym_dot : (K *ᵥ ℓ) ⬝ᵥ y = y ⬝ᵥ (K *ᵥ ℓ) := dotProduct_comm _ _
    rw [hsym_dot, hyKy, hyKℓ, hℓKℓ]
    have hden : (1 : ℝ) + dL ≠ 0 := by linarith
    have halg : dL - (1 + dL)⁻¹ * (dL * dL) = dL / (1 + dL) := by
      rw [div_eq_mul_inv, eq_comm]
      calc
        dL * (1 + dL)⁻¹ = (dL * (1 + dL) - dL * dL) * (1 + dL)⁻¹ := by ring
        _ = dL * ((1 + dL) * (1 + dL)⁻¹) - (1 + dL)⁻¹ * (dL * dL) := by ring
        _ = dL - (1 + dL)⁻¹ * (dL * dL) := by rw [mul_inv_cancel₀ hden, mul_one]
    calc
      (1 - a) * (p ^ 2 / 2) + dL * q ^ 2 - (1 + dL)⁻¹ * (dL * q * (dL * q))
          = (1 - a) * (p ^ 2 / 2) + (dL - (1 + dL)⁻¹ * (dL * dL)) * q ^ 2 := by ring
      _ = (1 - a) * (p ^ 2 / 2) + (dL / (1 + dL)) * q ^ 2 := by rw [halg]
  have hfrac_le : dL / (1 + dL) ≤ 1 - a := by
    rw [div_le_iff₀ (by linarith)]
    have h1a : a * (1 + dL) ≤ (1 / 4) * (1 + dL) :=
      mul_le_mul_of_nonneg_right ha_lt.le (by linarith)
    linarith
  rw [hschur_y]
  have h1 : (dL / (1 + dL)) * q ^ 2 ≤ (1 - a) * q ^ 2 :=
    mul_le_mul_of_nonneg_right hfrac_le (sq_nonneg q)
  have h2 : (1 - a) * (p ^ 2 / 2 + q ^ 2) ≤ (1 - a) * 1 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

/-- Upper bound `λ_1(A_R) ≤ 1 - exp(-2)` on the 4-point witness. -/
private lemma witness_lam1_le :
    let ℓ := tcaLabelVec (fun i : Fin 4 ↦ decide ((i : ℕ) < 2))
    let hAR := rTcaOperator_isHermitian (gaussianKernelMatrix_isHermitian 1 witnessX) ℓ 1
    Matrix.OrderedSVD.hermitianEigVal hAR ⟨1, by omega⟩ ≤ 1 - Real.exp (-2) := by
  dsimp only
  let ℓ := tcaLabelVec (fun i : Fin 4 ↦ decide ((i : ℕ) < 2))
  let K := gaussianKernelMatrix 1 witnessX
  let hK := gaussianKernelMatrix_isHermitian 1 witnessX
  let hAR := rTcaOperator_isHermitian hK ℓ 1
  let eB : Fin 4 → ℝ := ![0, 0, (Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹]
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hAR
  let bas := hsym.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
  let w0 := bas ⟨0, by omega⟩
  let w1 := bas ⟨1, by omega⟩
  let c0 : ℝ := eB ⬝ᵥ w1.ofLp
  let c1 : ℝ := -(eB ⬝ᵥ w0.ofLp)
  obtain ⟨α, β, hαβ_sq, horth⟩ :
      ∃ α β : ℝ, α ^ 2 + β ^ 2 = 1 ∧ eB ⬝ᵥ (α • w0.ofLp + β • w1.ofLp) = 0 := by
    by_cases h0 : c0 = 0 ∧ c1 = 0
    · refine ⟨1, 0, by norm_num, ?_⟩
      simp only [one_smul, zero_smul, add_zero]
      dsimp only [c1] at h0
      linarith
    · have hpos : 0 < c0 ^ 2 + c1 ^ 2 := by
        by_cases hc0 : c0 = 0
        · have hc1 : c1 ≠ 0 := fun h ↦ h0 ⟨hc0, h⟩
          linarith [sq_pos_of_ne_zero hc1, sq_nonneg c0]
        · linarith [sq_pos_of_ne_zero hc0, sq_nonneg c1]
      let r := Real.sqrt (c0 ^ 2 + c1 ^ 2)
      have hr : 0 < r := Real.sqrt_pos.mpr hpos
      refine ⟨c0 / r, c1 / r, ?_, ?_⟩
      · rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hpos.le, div_self hpos.ne']
      · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        dsimp only [c0, c1]
        field_simp [hr.ne']
        ring
  let v : Fin 4 → ℝ := α • w0.ofLp + β • w1.ofLp
  have h00 : w0.ofLp ⬝ᵥ w0.ofLp = 1 := by
    have h := EuclideanSpace.norm_sq_eq w0
    rw [bas.norm_eq_one _, one_pow] at h
    simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using h.symm
  have h11 : w1.ofLp ⬝ᵥ w1.ofLp = 1 := by
    have h := EuclideanSpace.norm_sq_eq w1
    rw [bas.norm_eq_one _, one_pow] at h
    simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using h.symm
  have h01 : w0.ofLp ⬝ᵥ w1.ofLp = 0 := by
    have h : ⟪w0, w1⟫_ℝ = 0 :=
      bas.orthonormal.2 (show (⟨0, by omega⟩ : Fin 4) ≠ ⟨1, by omega⟩ by decide)
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [dotProduct, w0, w1, mul_comm] using h
  have h10 : w1.ofLp ⬝ᵥ w0.ofLp = 0 := by rw [dotProduct_comm, h01]
  have hv_norm : v ⬝ᵥ v = 1 := by
    dsimp only [v]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      h00, h11, h01, h10, smul_eq_mul]
    linarith
  have hv_ge : Matrix.OrderedSVD.hermitianEigVal hAR ⟨1, by omega⟩ ≤
      v ⬝ᵥ (rTcaOperator K ℓ 1 *ᵥ v) := by
    have hw0 : rTcaOperator K ℓ 1 *ᵥ w0.ofLp =
        Matrix.OrderedSVD.hermitianEigVal hAR ⟨0, by omega⟩ • w0.ofLp := by
      have h := hsym.apply_eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
        ⟨0, by omega⟩
      rw [Matrix.OrderedSVD.hermitianEigVal_def]
      exact congrArg WithLp.ofLp h
    have hw1 : rTcaOperator K ℓ 1 *ᵥ w1.ofLp =
        Matrix.OrderedSVD.hermitianEigVal hAR ⟨1, by omega⟩ • w1.ofLp := by
      have h := hsym.apply_eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
        ⟨1, by omega⟩
      rw [Matrix.OrderedSVD.hermitianEigVal_def]
      exact congrArg WithLp.ofLp h
    have hquad : v ⬝ᵥ (rTcaOperator K ℓ 1 *ᵥ v) =
        α ^ 2 * Matrix.OrderedSVD.hermitianEigVal hAR ⟨0, by omega⟩ +
        β ^ 2 * Matrix.OrderedSVD.hermitianEigVal hAR ⟨1, by omega⟩ := by
      dsimp only [v]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hw0, hw1,
        add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        h00, h11, h01, h10, smul_eq_mul]
      ring
    rw [hquad]
    have hanti := Matrix.OrderedSVD.hermitianEigVal_antitone hAR
      (show (⟨0, by omega⟩ : Fin 4) ≤ ⟨1, by omega⟩ by decide)
    have hmul : α ^ 2 * Matrix.OrderedSVD.hermitianEigVal hAR ⟨1, by omega⟩ ≤
        α ^ 2 * Matrix.OrderedSVD.hermitianEigVal hAR ⟨0, by omega⟩ :=
      mul_le_mul_of_nonneg_left hanti (sq_nonneg α)
    have hcomb : (α ^ 2 + β ^ 2) * Matrix.OrderedSVD.hermitianEigVal hAR ⟨1, by omega⟩ =
        Matrix.OrderedSVD.hermitianEigVal hAR ⟨1, by omega⟩ := by
      rw [hαβ_sq, one_mul]
    linarith
  have hv23 : v 2 = v 3 := by
    have h : (Real.sqrt 2)⁻¹ * v 2 - (Real.sqrt 2)⁻¹ * v 3 = 0 := by
      have := horth
      simp only [dotProduct, Fin.sum_univ_four, eB, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, zero_mul, zero_add] at this
      linarith
    have hne : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hfac : (Real.sqrt 2)⁻¹ * (v 2 - v 3) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact absurd h0 hne
    · linarith
  let y : Fin 4 → ℝ := centeringMatrix 4 *ᵥ v
  have hy_sum : y 0 + y 1 + y 2 + y 3 = 0 := by
    simp only [y, centeringMatrix_mulVec_apply, Fin.sum_univ_four]
    ring
  have hy23 : y 2 = y 3 := by
    have h2 : y 2 = v 2 - (4 : ℝ)⁻¹ * ∑ j : Fin 4, v j := by
      simpa [y] using centeringMatrix_mulVec_apply 4 v 2
    have h3 : y 3 = v 3 - (4 : ℝ)⁻¹ * ∑ j : Fin 4, v j := by
      simpa [y] using centeringMatrix_mulVec_apply 4 v 3
    linarith
  have hy_norm_le : y ⬝ᵥ y ≤ 1 := by
    have h1 : y ⬝ᵥ y = v ⬝ᵥ (centeringMatrix 4 *ᵥ v) := by
      dsimp only [y]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, centeringMatrix_transpose,
        Matrix.mulVec_mulVec, centeringMatrix_mul_self, dotProduct_comm]
    rw [h1]
    have h2 := le_trans (le_abs_self _) (abs_dotProduct_mulVec_le_norm (centeringMatrix 4) v)
    have h3 := norm_centeringMatrix_le_one 4
    rw [hv_norm, mul_one] at h2
    linarith
  have hARv : v ⬝ᵥ (rTcaOperator K ℓ 1 *ᵥ v) = y ⬝ᵥ (schurTcaKernel K ℓ 1 *ᵥ y) := by
    rw [rTcaOperator_eq_smul, inv_one, one_smul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      centeringMatrix_transpose, dotProduct_comm]
  exact le_trans hv_ge (hARv ▸ witness_schur_upper y hy_sum hy23 hy_norm_le)

/-- **Joint Non-Vacuity Witness**:
There exists a concrete non-degenerate 4-point 2D dataset
`X = [(-1, 0), (1, 0), (0, -2), (0, 2)] ∈ ℝ^{2 × 4}` (`p = 2`, `n = 4`, `n_S = n_T = 2`, `m = 1`,
`σ = 1`, `γ = 1`) whose Gaussian kernel matrix `K = gaussianKernelMatrix 1 X` is strictly positive
definite and whose R-TCA operator `A_R = rTcaOperator K ℓ 1` has strictly positive top eigen-gap
`λ_0(A_R) - λ_1(A_R) ≥ 1 / 20 > 0`, thereby simultaneously inhabiting all hypotheses of Theorem 2,
Repaired Corollary 1, and Repaired Theorem 1. -/
theorem nonvacuity_witness_rff_tca :
    let X : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![-1, 1, 0, 0], ![0, 0, -2, 2]]
    let isSource : Fin 4 → Bool := fun i ↦ decide ((i : ℕ) < 2)
    let ℓ := tcaLabelVec isSource
    let K := gaussianKernelMatrix 1 X
    let hAR := rTcaOperator_isHermitian (gaussianKernelMatrix_isHermitian 1 X) ℓ 1
    (∀ i j : Fin 4, i ≠ j → (fun k ↦ X k i) ≠ (fun k ↦ X k j)) ∧
      sourceCount isSource = 2 ∧ targetCount isSource = 2 ∧
      K.PosDef ∧
      (1 / 20 : ℝ) ≤ Matrix.OrderedSVD.hermitianEigVal hAR ⟨0, by omega⟩ -
        Matrix.OrderedSVD.hermitianEigVal hAR ⟨1, by omega⟩ := by
  dsimp only
  obtain ⟨hS, hT, _, _, _, _⟩ := witness_label_vals
  obtain ⟨ha_gt, _, hb_lt, _⟩ := witness_exp_bounds
  have hdist : ∀ i j : Fin 4, i ≠ j → (fun k ↦ witnessX k i) ≠ (fun k ↦ witnessX k j) := by
    intro i j hij hEq
    have h0 := congrFun hEq 0
    have h1 := congrFun hEq 1
    fin_cases i <;> fin_cases j <;>
      first | exact hij rfl | (norm_num [witnessX] at h0; done) | norm_num [witnessX] at h1
  have h0 := witness_lam0_ge
  have h1 := witness_lam1_le
  exact ⟨hdist, hS, hT, witness_posDef, by linarith⟩

end NonVacuityWitness

end Papers.arxiv_2311_04686
