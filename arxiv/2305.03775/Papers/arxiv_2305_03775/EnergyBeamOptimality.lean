module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhang, Yuanwei Liu, Zhaolin Wang,
   Xidong Mu, Jian Chen, "Simultaneous Wireless Information and Power Transfer in Near-Field
   Communications", arXiv:2305.03775 (v1), https://arxiv.org/abs/2305.03775. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv_2305_03775/README.md. -/
public import Papers.arxiv_2305_03775.RankOneSDR
public import Papers.arxiv_2305_03775.HybridBeamforming
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.Spectrum

/-! # Strong Duality, Nullspace Rank Reduction, and Dedicated-Energy-Beam Non-Necessity

Conic duality, complementarity, per-block Hermitian nullspace rank reduction, the sharp `L ≤ 2`
rank-one optimality regime, rank-one sum collinearity, dedicated-energy-beam elimination, Stage-2
digital synthesis, and an `8`-antenna near-field `L = 2` witness (`arXiv:2305.03775v1`):
1. Dual feasibility of `0`, weak and Slater strong duality with dual attainment for `(P1.3)` and
   `(P1.4)`, primal attainment under `(analogGram P).PosDef`, and complementary slackness.
2. Compressed Hermitian constraints, exact real-dimension criterion for nonzero trace-null
   perturbations, and the per-block nullspace rank-reduction step.
3. Unconditional Huang–Palomar bound `∑ k, (Wbreve k).rank ^ 2 ≤ K + L` and rank-one optimality
   for `L ≤ 2` across `(P1.3)`, `(P1.2)`, and `(P1.1)`.
4. Rank-one PSD sum collinearity, end-to-end `Lbar = 0` optimality for `(P1.1)`, joint `(P1)`, and
   `twoStageAnalogPrecoder`, plus a non-degenerate `M = 8, M_RF = 4, K = 2, L = 2` witness.

## Main declarations
- `Papers.arxiv_2305_03775.{isFeasibleP14_zero,weak_duality_p13,dualValue_eq_primalValue_p13}`
- `Papers.arxiv_2305_03775.{exists_isOptimalP13_of_posDef_analogGram,complementary_slackness_p13}`
- `Papers.arxiv_2305_03775.{conjTranspose_mul_dualSlackP14_mul_eq_zero,compressedConstraintP13}`
- `Papers.arxiv_2305_03775.{inner_compressedConstraintP13_eq,rank_reduction_step_block_p13}`
- `Papers.arxiv_2305_03775.{exists_nonzero_nullspace_perturbation_iff}`
- `Papers.arxiv_2305_03775.{exists_nonzero_nullspace_perturbation_of_add_lt_sq}`
- `Papers.arxiv_2305_03775.{exists_rank_lt_block_p13_of_add_lt_rank_sq}`
- `Papers.arxiv_2305_03775.{proposition_three_rank_sq_bound,proposition_three_of_eh_le_two}`
- `Papers.arxiv_2305_03775.{posSemidef_collinear_of_rank_add_smul_eq_one}`
- `Papers.arxiv_2305_03775.{energy_eq_zero_of_rank_add_smul_eq_one_of_indep}`
- `Papers.arxiv_2305_03775.{no_dedicated_energy_beams_of_eh_le_two}`
- `Papers.arxiv_2305_03775.{joint_p1_no_dedicated_energy_beams_of_eh_le_two}`
- `Papers.arxiv_2305_03775.{exists_isOptimalP1_zero_of_isOptimalP1_of_eh_le_two}`
- `Papers.arxiv_2305_03775.{twoStage_optimal_digital_of_eh_le_two}`
- `Papers.arxiv_2305_03775.{exists_nearField_swipt_eh_two_witness}`

## Source correspondence & errata
Corresponds to `NF_SWIPT.tex` (`arXiv:2305.03775v1`), Section III-B
(`L479–574`: Proposition 3 `\label{Proposition_3}`, `\label{18a}`–`\label{29}`) and Section IV-B
(`L891–906`: `\label{44}`–`\label{45}`, Stage-2 synthesis). In `NF_SWIPT.tex:522–527`, complex
matrix rank $\mathrm{rank}(\bar{B}_k) \le b_k$ does not bound $\dim_{\mathbb{R}}
\mathrm{span}_{\mathbb{R}} \{T_k^H \bar{A}_{n,k} T_k\}_n \le b_k^2$, and `\label{25}` requires an
extremal-magnitude eigenvalue sign when $M_k \preceq 0$. Proposition 3 holds sharply for $L \le 2$;
counterexamples for $L \ge 3$ appear in `Papers/arxiv_2305_03775/NearFieldCounterexample.lean`
(see `README.md#formalization-notes`). -/

public section
open scoped ComplexConjugate ComplexOrder Matrix
namespace Papers.arxiv_2305_03775

/-! ### Section III-B: Strong Duality, Primal Attainment, and Complementarity for `(P1.3)/(P1.4)` -/
section DualityAndComplementarity
variable {M M_RF K L b : ℕ} {hID : Fin K → Fin M → ℂ} {hEH : Fin L → Fin M → ℂ}
  {σSq η : ℝ} {Cbar : Fin K → ℝ} {Qbar : Fin L → ℝ} {P : Matrix (Fin M) (Fin M_RF) ℂ}

/-- The zero multiplier `0` is always dual feasible for `(P1.4)` since `analogGram P` is PSD. -/
theorem isFeasibleP14_zero (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ) :
    IsFeasibleP14 hID hEH σSq η Cbar Qbar P 0 := by
  rw [isFeasibleP14_iff, Optimization.SeparableHermitianSDP.isDualFeasible_iff]
  refine ⟨fun _ ↦ le_rfl, fun k ↦ ?_⟩
  rw [Optimization.SeparableHermitianSDP.dualSlack_zero, sdpP13_cost]; exact posSemidef_analogGram P

/-- Pointwise weak duality between `(P1.4)` and `(P1.3)`. -/
theorem weak_duality_p13 {W : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ} {y : Fin K ⊕ Fin L → ℝ}
    (hPrimal : IsFeasibleP13 hID hEH σSq η Cbar Qbar P W)
    (hDual : IsFeasibleP14 hID hEH σSq η Cbar Qbar P y) :
    dualObjP14 hID hEH σSq η Cbar Qbar P y ≤
      (sdpP13 hID hEH σSq η Cbar Qbar P).primalObjective W := by
  rw [dualObjP14_def]; exact Optimization.SeparableHermitianSDP.weak_duality
    (isFeasibleP13_iff.mp hPrimal) (isFeasibleP14_iff.mp hDual)

/-- Primal attainment for `(P1.3)` when `(analogGram P).PosDef` and `(P1.3)` is feasible. -/
theorem exists_isOptimalP13_of_posDef_analogGram (hPD : (analogGram P).PosDef)
    {W₀ : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ}
    (hFeas : IsFeasibleP13 hID hEH σSq η Cbar Qbar P W₀) :
    ∃ W : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ, IsOptimalP13 hID hEH σSq η Cbar Qbar P W := by
  obtain ⟨W, hW⟩ :=
    Optimization.SeparableHermitianSDP.exists_isPrimalOptimal_of_feasible_of_posDef_cost
      (isHermitian_sdpP13 hID hEH σSq η Cbar Qbar P)
      (fun _ ↦ by rw [sdpP13_cost]; exact hPD) (isFeasibleP13_iff.mp hFeas)
  exact ⟨W, isOptimalP13_iff.mpr hW⟩

/-- Primal Slater strong duality and dual attainment for `(P1.3)` and `(P1.4)`. -/
theorem dualValue_eq_primalValue_p13 {W₀ : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ}
    (hSlater : (sdpP13 hID hEH σSq η Cbar Qbar P).IsStrictlyPrimalFeasible W₀) :
    (sdpP13 hID hEH σSq η Cbar Qbar P).dualValue =
      (sdpP13 hID hEH σSq η Cbar Qbar P).primalValue ∧
    ∃ y : Fin K ⊕ Fin L → ℝ, IsOptimalP14 hID hEH σSq η Cbar Qbar P y ∧
      dualObjP14 hID hEH σSq η Cbar Qbar P y = (sdpP13 hID hEH σSq η Cbar Qbar P).primalValue := by
  obtain ⟨hVal, y, hyOpt, hyEq⟩ :=
    Optimization.SeparableHermitianSDP.dualValue_eq_primalValue_of_primalSlater
      (isHermitian_sdpP13 hID hEH σSq η Cbar Qbar P) hSlater
      (isFeasibleP14_iff.mp (isFeasibleP14_zero hID hEH σSq η Cbar Qbar P))
  exact ⟨hVal, y, isOptimalP14_iff.mpr hyOpt, by rw [dualObjP14_def, hyEq]⟩

/-- Zero-duality-gap optimality certificate and blockwise trace complementarity for `(P1.3)` and
`(P1.4)`. -/
theorem complementary_slackness_p13 {Wtilde : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ}
    {y : Fin K ⊕ Fin L → ℝ} (hPrimal : IsFeasibleP13 hID hEH σSq η Cbar Qbar P Wtilde)
    (hDual : IsFeasibleP14 hID hEH σSq η Cbar Qbar P y)
    (hGap : (sdpP13 hID hEH σSq η Cbar Qbar P).primalObjective Wtilde =
      dualObjP14 hID hEH σSq η Cbar Qbar P y) :
    (IsOptimalP13 hID hEH σSq η Cbar Qbar P Wtilde ∧
      IsOptimalP14 hID hEH σSq η Cbar Qbar P y) ∧
    (∀ k : Fin K,
      Matrix.hermTraceInner (dualSlackP14 hID hEH σSq η Cbar Qbar P y k) (Wtilde k) = 0) ∧
    (∀ m : Fin K ⊕ Fin L, y m * ((∑ k : Fin K, Matrix.hermTraceInner
      ((sdpP13 hID hEH σSq η Cbar Qbar P).constraint m k) (Wtilde k)) -
      (sdpP13 hID hEH σSq η Cbar Qbar P).rhs m) = 0) := by
  have hP := isFeasibleP13_iff.mp hPrimal; have hD := isFeasibleP14_iff.mp hDual
  rw [dualObjP14_def] at hGap
  obtain ⟨hOptP, hOptD⟩ :=
    Optimization.SeparableHermitianSDP.isPrimalOptimal_and_isDualOptimal_of_eq hP hD hGap
  have hP' := Optimization.SeparableHermitianSDP.isPrimalFeasible_iff.mp hP
  have hD' := Optimization.SeparableHermitianSDP.isDualFeasible_iff.mp hD
  have hsub := (sdpP13 hID hEH σSq η Cbar Qbar P).primalObjective_sub_dualObjective Wtilde y
  rw [hGap, sub_self] at hsub
  have ht1 (k : Fin K) := (hD'.2 k).hermTraceInner_nonneg (hP'.1 k)
  have ht2 (m : Fin K ⊕ Fin L) := mul_nonneg (hD'.1 m) (sub_nonneg.mpr (hP'.2 m))
  have hs1 : (∑ k : Fin K, Matrix.hermTraceInner
      ((sdpP13 hID hEH σSq η Cbar Qbar P).dualSlack y k) (Wtilde k)) = 0 :=
    le_antisymm (by linarith [Finset.sum_nonneg (s := Finset.univ) fun m _ ↦ ht2 m])
      (Finset.sum_nonneg fun k _ ↦ ht1 k)
  have hs2 : (∑ m : Fin K ⊕ Fin L, y m * ((∑ k : Fin K, Matrix.hermTraceInner
      ((sdpP13 hID hEH σSq η Cbar Qbar P).constraint m k) (Wtilde k)) -
      (sdpP13 hID hEH σSq η Cbar Qbar P).rhs m)) = 0 := by linarith
  refine ⟨⟨isOptimalP13_iff.mpr hOptP, isOptimalP14_iff.mpr hOptD⟩, fun k ↦ ?_, fun m ↦ ?_⟩
  · rw [dualSlackP14_def]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ ht1 j).mp hs1 k (Finset.mem_univ k)
  · exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ ht2 j).mp hs2 m (Finset.mem_univ m)

/-- Factor-compressed complementary slackness: `Wtilde k = T * Tᴴ` and zero trace pairing against
`dualSlackP14` force `Tᴴ * dualSlackP14 ... y k * T = 0`. -/
theorem conjTranspose_mul_dualSlackP14_mul_eq_zero {Wtilde : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ}
    {y : Fin K ⊕ Fin L → ℝ} {k : Fin K} {T : Matrix (Fin M_RF) (Fin b) ℂ}
    (hDual : IsFeasibleP14 hID hEH σSq η Cbar Qbar P y)
    (hComp : Matrix.hermTraceInner (dualSlackP14 hID hEH σSq η Cbar Qbar P y k) (Wtilde k) = 0)
    (hT : Wtilde k = T * Tᴴ) : Tᴴ * dualSlackP14 hID hEH σSq η Cbar Qbar P y k * T = 0 := by
  have hS : (dualSlackP14 hID hEH σSq η Cbar Qbar P y k).PosSemidef := by
    rw [dualSlackP14_def]
    exact (Optimization.SeparableHermitianSDP.isDualFeasible_iff.mp
      (isFeasibleP14_iff.mp hDual)).2 k
  set S := dualSlackP14 hID hEH σSq η Cbar Qbar P y k
  have hQ : (Tᴴ * S * T).PosSemidef := by
    simpa [Matrix.conjTranspose_conjTranspose] using hS.mul_mul_conjTranspose_same Tᴴ
  have htr0 : Matrix.hermTraceInner (Tᴴ * S * T) 1 = 0 := by
    rw [Matrix.hermTraceInner_def, Matrix.mul_one, Matrix.mul_assoc,
      Matrix.trace_mul_comm Tᴴ (S * T), Matrix.mul_assoc, ← hT, ← Matrix.hermTraceInner_def]
    exact hComp
  simpa using (hQ.hermTraceInner_eq_zero_iff_mul_eq_zero Matrix.PosSemidef.one).mp htr0
end DualityAndComplementarity

/-! ### Section III-B: Per-Block Nullspace Perturbations and Rank-Reduction Step -/
section BlockRankReduction
variable {M M_RF K L b : ℕ} {hID : Fin K → Fin M → ℂ} {hEH : Fin L → Fin M → ℂ}
  {σSq η : ℝ} {Cbar : Fin K → ℝ} {Qbar : Fin L → ℝ} {P : Matrix (Fin M) (Fin M_RF) ℂ}

/-- Factor-compressed Hermitian constraint matrix $\mathbf{T}^H \bar{\mathbf{A}}_{m, k} \mathbf{T}$
in `Matrix.HermFrobenius (Fin b)`. -/
noncomputable def compressedConstraintP13 (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (T : Matrix (Fin M_RF) (Fin b) ℂ) (m : Fin K ⊕ Fin L) (k : Fin K) :
    Matrix.HermFrobenius (Fin b) :=
  Matrix.HermFrobenius.ofIsHermitian
    (Tᴴ * (sdpP13 hID hEH σSq η Cbar Qbar P).constraint m k * T) <| by
    have hH := (Optimization.SeparableHermitianSDP.isHermitian_iff.mp
      (isHermitian_sdpP13 hID hEH σSq η Cbar Qbar P)).2 m k
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]

@[simp, grind =] lemma toMatrix_compressedConstraintP13 (hID : Fin K → Fin M → ℂ)
    (hEH : Fin L → Fin M → ℂ) (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ)
    (P : Matrix (Fin M) (Fin M_RF) ℂ) (T : Matrix (Fin M_RF) (Fin b) ℂ)
    (m : Fin K ⊕ Fin L) (k : Fin K) :
    (compressedConstraintP13 hID hEH σSq η Cbar Qbar P T m k).toMatrix =
      Tᴴ * (sdpP13 hID hEH σSq η Cbar Qbar P).constraint m k * T := by rfl

/-- Real Frobenius inner product with `compressedConstraintP13` equals the ambient trace pairing
against `T * Mk.toMatrix * Tᴴ`. -/
theorem inner_compressedConstraintP13_eq (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (T : Matrix (Fin M_RF) (Fin b) ℂ) (m : Fin K ⊕ Fin L) (k : Fin K)
    (Mk : Matrix.HermFrobenius (Fin b)) :
    inner ℝ (compressedConstraintP13 hID hEH σSq η Cbar Qbar P T m k) Mk =
      Matrix.hermTraceInner ((sdpP13 hID hEH σSq η Cbar Qbar P).constraint m k)
        (T * Mk.toMatrix * Tᴴ) := by
  rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, toMatrix_compressedConstraintP13,
    Matrix.hermTraceInner_def]; congr 1
  rw [Matrix.mul_assoc Tᴴ _ T, Matrix.mul_assoc Tᴴ _ Mk.toMatrix, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Exact real-dimension characterization of the existence of a nonzero Hermitian nullspace
perturbation `Mk : Matrix.HermFrobenius (Fin b)` on block `k`. -/
theorem exists_nonzero_nullspace_perturbation_iff (hID : Fin K → Fin M → ℂ)
    (hEH : Fin L → Fin M → ℂ) (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ)
    (P : Matrix (Fin M) (Fin M_RF) ℂ) (T : Matrix (Fin M_RF) (Fin b) ℂ) (k : Fin K) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun m : Fin K ⊕ Fin L ↦
      compressedConstraintP13 hID hEH σSq η Cbar Qbar P T m k)) < b ^ 2 ↔
    ∃ Mk : Matrix.HermFrobenius (Fin b), Mk ≠ 0 ∧ ∀ m : Fin K ⊕ Fin L, Matrix.hermTraceInner
      ((sdpP13 hID hEH σSq η Cbar Qbar P).constraint m k) (T * Mk.toMatrix * Tᴴ) = 0 := by
  set f := fun m : Fin K ⊕ Fin L ↦ compressedConstraintP13 hID hEH σSq η Cbar Qbar P T m k
  set S : Submodule ℝ (Matrix.HermFrobenius (Fin b)) := Submodule.span ℝ (Set.range f)
  have hmem (Mk : Matrix.HermFrobenius (Fin b)) : Mk ∈ Sᗮ ↔ ∀ m : Fin K ⊕ Fin L,
      Matrix.hermTraceInner ((sdpP13 hID hEH σSq η Cbar Qbar P).constraint m k)
        (T * Mk.toMatrix * Tᴴ) = 0 := by
    simp_rw [← inner_compressedConstraintP13_eq, Submodule.mem_orthogonal]
    refine ⟨fun h m ↦ h (f m) (Submodule.subset_span ⟨m, rfl⟩), fun h x hx ↦ ?_⟩
    exact Submodule.span_induction (fun y hy ↦ by rcases hy with ⟨m, rfl⟩; exact h m) (by simp)
      (fun u v _ _ hu hv ↦ by rw [inner_add_left, hu, hv, add_zero])
      (fun r u _ hu ↦ by rw [inner_smul_left, hu, mul_zero]) hx
  have hdim := S.finrank_add_finrank_orthogonal
  rw [Matrix.HermFrobenius.finrank_eq_card_sq, Fintype.card_fin] at hdim
  have hex : (∃ Mk : Matrix.HermFrobenius (Fin b), Mk ≠ 0 ∧ Mk ∈ Sᗮ) ↔ Sᗮ ≠ ⊥ := by
    rw [ne_eq, Submodule.eq_bot_iff]; push Not; exact exists_congr fun _ ↦ and_comm
  have hbot : Sᗮ ≠ ⊥ ↔ Module.finrank ℝ ↥Sᗮ ≠ 0 := not_congr Submodule.finrank_eq_zero.symm
  simp_rw [← hmem]; rw [hex, hbot]; omega

/-- Whenever `K + L < b ^ 2`, there exists a nonzero Hermitian perturbation annihilating all
`K + L` constraint traces on block `k`. -/
theorem exists_nonzero_nullspace_perturbation_of_add_lt_sq (hID : Fin K → Fin M → ℂ)
    (hEH : Fin L → Fin M → ℂ) (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ)
    (P : Matrix (Fin M) (Fin M_RF) ℂ) (T : Matrix (Fin M_RF) (Fin b) ℂ) (k : Fin K)
    (hlt : K + L < b ^ 2) : ∃ Mk : Matrix.HermFrobenius (Fin b), Mk ≠ 0 ∧
      ∀ m : Fin K ⊕ Fin L, Matrix.hermTraceInner
        ((sdpP13 hID hEH σSq η Cbar Qbar P).constraint m k) (T * Mk.toMatrix * Tᴴ) = 0 := by
  classical
  refine (exists_nonzero_nullspace_perturbation_iff hID hEH σSq η Cbar Qbar P T k).mp ?_
  exact (finrank_span_le_card _).trans_lt <| (show _ ≤ K + L by
    rw [Set.toFinset_range]; exact Finset.card_image_le.trans_eq
      (by rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin])).trans_lt hlt

/-- Per-block Hermitian nullspace rank-reduction step for `(P1.3)`: given optimal `Wtilde`,
`Wtilde k = T * Tᴴ`, and nonzero trace-null `Mk : Matrix.HermFrobenius (Fin b)`, produces `t₀ : ℝ`
and `Wbreve` preserving constraint traces, optimality, objective, and dual complementarity while
strictly lowering `(Wbreve k).rank < b`. -/
theorem rank_reduction_step_block_p13 {Wtilde : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ}
    {k : Fin K} {T : Matrix (Fin M_RF) (Fin b) ℂ} {Mk : Matrix.HermFrobenius (Fin b)}
    (hOpt : IsOptimalP13 hID hEH σSq η Cbar Qbar P Wtilde) (hT : Wtilde k = T * Tᴴ)
    (hMk : Mk ≠ 0) (horth : ∀ m : Fin K ⊕ Fin L, Matrix.hermTraceInner
      ((sdpP13 hID hEH σSq η Cbar Qbar P).constraint m k) (T * Mk.toMatrix * Tᴴ) = 0) :
    ∃ t₀ : ℝ, let Wbreve := Function.update Wtilde k (T * (1 + t₀ • Mk.toMatrix) * Tᴴ)
      (1 + t₀ • Mk.toMatrix).PosSemidef ∧
      (∀ m : Fin K ⊕ Fin L,
        Matrix.hermTraceInner ((sdpP13 hID hEH σSq η Cbar Qbar P).constraint m k) (Wbreve k) =
          Matrix.hermTraceInner ((sdpP13 hID hEH σSq η Cbar Qbar P).constraint m k) (Wtilde k)) ∧
      IsOptimalP13 hID hEH σSq η Cbar Qbar P Wbreve ∧
      (sdpP13 hID hEH σSq η Cbar Qbar P).primalObjective Wbreve =
        (sdpP13 hID hEH σSq η Cbar Qbar P).primalObjective Wtilde ∧
      (∀ y : Fin K ⊕ Fin L → ℝ, IsFeasibleP14 hID hEH σSq η Cbar Qbar P y →
        Matrix.hermTraceInner (dualSlackP14 hID hEH σSq η Cbar Qbar P y k) (Wtilde k) = 0 →
        Matrix.hermTraceInner (dualSlackP14 hID hEH σSq η Cbar Qbar P y k) (Wbreve k) = 0) ∧
      (Wbreve k).rank < b := by
  classical
  have hPOpt := Optimization.SeparableHermitianSDP.isPrimalOptimal_iff.mp
    (isOptimalP13_iff.mp hOpt)
  have hPFeas := Optimization.SeparableHermitianSDP.isPrimalFeasible_iff.mp hPOpt.1
  let eig : Fin b → ℝ := Mk.isHermitian_toMatrix.eigenvalues
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin b, eig i ≠ 0 := by
    by_contra! hall; apply hMk; ext i j
    rw [show Mk.toMatrix = 0 from Mk.isHermitian_toMatrix.eigenvalues_eq_zero_iff.mp (funext hall)]
    rfl
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_mem_eq_sup'
    (⟨i₀, Finset.mem_univ i₀⟩ : Finset.univ.Nonempty) (fun i : Fin b ↦ |eig i|)
  let Mmax : ℝ := |eig i₁|
  have hM_le (i : Fin b) : |eig i| ≤ Mmax := by
    dsimp [Mmax]; rw [← hi₁]; exact Finset.le_sup' (fun j : Fin b ↦ |eig j|) (Finset.mem_univ i)
  have hM_pos : 0 < Mmax := lt_of_lt_of_le (abs_pos.mpr hi₀) (hM_le i₀)
  let t₀ : ℝ := if 0 ≤ eig i₁ then -Mmax⁻¹ else Mmax⁻¹
  let W_of (t : ℝ) := Function.update Wtilde k (T * (1 + t • Mk.toMatrix) * Tᴴ)
  have hsplit (t : ℝ) : T * (1 + t • Mk.toMatrix) * Tᴴ = Wtilde k + t • (T * Mk.toMatrix * Tᴴ) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hT, Matrix.mul_smul, Matrix.smul_mul]
  have hpsd_of (t : ℝ) (ht : |t| ≤ Mmax⁻¹) : (1 + t • Mk.toMatrix).PosSemidef := by
    rw [Mk.isHermitian_toMatrix.posSemidef_one_add_smul_iff]; intro i
    have hmul : |t * eig i| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_mul ht (hM_le i) (abs_nonneg _)
        (inv_nonneg.mpr hM_pos.le)).trans_eq (inv_mul_cancel₀ hM_pos.ne')
    linarith [(abs_le.mp hmul).1]
  have htr_eq (t : ℝ) (m : Fin K ⊕ Fin L) :
      Matrix.hermTraceInner ((sdpP13 hID hEH σSq η Cbar Qbar P).constraint m k) (W_of t k) =
        Matrix.hermTraceInner ((sdpP13 hID hEH σSq η Cbar Qbar P).constraint m k) (Wtilde k) := by
    simp only [W_of, Function.update_self, hsplit, Matrix.hermTraceInner_add_right,
      Matrix.hermTraceInner_smul_right, horth m, mul_zero, add_zero]
  have hfeas_of (t : ℝ) (ht : |t| ≤ Mmax⁻¹) :
      (sdpP13 hID hEH σSq η Cbar Qbar P).IsPrimalFeasible (W_of t) := by
    rw [Optimization.SeparableHermitianSDP.isPrimalFeasible_iff]
    refine ⟨fun j ↦ ?_, fun m ↦ (hPFeas.2 m).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)⟩
    · by_cases hjk : j = k
      · subst hjk; simpa [W_of] using (hpsd_of t ht).mul_mul_conjTranspose_same T
      · simpa [W_of, Function.update_of_ne hjk] using hPFeas.1 j
    · by_cases hjk : j = k
      · subst hjk; exact (htr_eq t m).symm
      · simp [W_of, Function.update_of_ne hjk]
  let cΔ : ℝ := Matrix.hermTraceInner (analogGram P) (T * Mk.toMatrix * Tᴴ)
  have hobj_of (t : ℝ) : (sdpP13 hID hEH σSq η Cbar Qbar P).primalObjective (W_of t) =
      (sdpP13 hID hEH σSq η Cbar Qbar P).primalObjective Wtilde + t * cΔ := by
    rw [Optimization.SeparableHermitianSDP.primalObjective_def,
      Optimization.SeparableHermitianSDP.primalObjective_def,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ (fun j ↦ Matrix.hermTraceInner
        ((sdpP13 hID hEH σSq η Cbar Qbar P).cost j) (Wtilde j)) (Finset.mem_univ k)]
    have herase : (∑ j ∈ Finset.univ.erase k, Matrix.hermTraceInner
        ((sdpP13 hID hEH σSq η Cbar Qbar P).cost j) (W_of t j)) =
      ∑ j ∈ Finset.univ.erase k, Matrix.hermTraceInner
        ((sdpP13 hID hEH σSq η Cbar Qbar P).cost j) (Wtilde j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        dsimp [W_of]; rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp only [sdpP13_cost, W_of, Function.update_self, hsplit, Matrix.hermTraceInner_add_right,
      Matrix.hermTraceInner_smul_right, cΔ] at herase ⊢; linarith
  have hcΔ : cΔ = 0 := by
    have h1 := hPOpt.2 _ (hfeas_of Mmax⁻¹ (by rw [abs_of_pos (inv_pos.mpr hM_pos)]))
    have h2 := hPOpt.2 _ (hfeas_of (-Mmax⁻¹) (by rw [abs_neg, abs_of_pos (inv_pos.mpr hM_pos)]))
    rw [hobj_of] at h1 h2; nlinarith [inv_pos.mpr hM_pos]
  have ht₀_abs : |t₀| ≤ Mmax⁻¹ := by
    dsimp [t₀]; split_ifs
    · rw [abs_neg, abs_of_pos (inv_pos.mpr hM_pos)]
    · rw [abs_of_pos (inv_pos.mpr hM_pos)]
  have hzero_eig : 1 + t₀ * eig i₁ = 0 := by
    dsimp [t₀]; split_ifs with hsign
    · rw [(abs_of_nonneg hsign).symm, neg_mul, inv_mul_cancel₀ hM_pos.ne', add_neg_cancel]
    · push Not at hsign
      rw [show eig i₁ = -Mmax by have := abs_of_neg hsign; dsimp [Mmax]; linarith,
        mul_neg, inv_mul_cancel₀ hM_pos.ne', add_neg_cancel]
  refine ⟨t₀, hpsd_of t₀ ht₀_abs, htr_eq t₀, ?_, by rw [hobj_of t₀, hcΔ, mul_zero, add_zero],
    fun y hy hcomp ↦ ?_, ?_⟩
  · rw [isOptimalP13_iff, Optimization.SeparableHermitianSDP.isPrimalOptimal_iff]
    exact ⟨hfeas_of t₀ ht₀_abs, fun W' hW' ↦ by
      rw [hobj_of t₀, hcΔ, mul_zero, add_zero]; exact hPOpt.2 W' hW'⟩
  · have hTST := conjTranspose_mul_dualSlackP14_mul_eq_zero hy hcomp hT
    simp only [Function.update_self, Matrix.hermTraceInner_def]
    rw [show dualSlackP14 hID hEH σSq η Cbar Qbar P y k * (T * (1 + t₀ • Mk.toMatrix) * Tᴴ) =
        (dualSlackP14 hID hEH σSq η Cbar Qbar P y k * T * (1 + t₀ • Mk.toMatrix)) * Tᴴ by
          simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm, ← Matrix.mul_assoc Tᴴ _ _, ← Matrix.mul_assoc Tᴴ _ T, hTST,
      Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
  · simp only [Function.update_self]
    exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans_lt <| by
      rw [Mk.isHermitian_toMatrix.rank_one_add_smul t₀, Fintype.card_subtype]
      exact (Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
        ⟨i₁, Finset.mem_univ i₁, by simpa using hzero_eig⟩)).trans_eq (by simp)

/-- Single-block rank reduction when `K + L < (Wtilde k).rank ^ 2`. -/
theorem exists_rank_lt_block_p13_of_add_lt_rank_sq
    {Wtilde : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ} {k : Fin K}
    (hOpt : IsOptimalP13 hID hEH σSq η Cbar Qbar P Wtilde) (hlt : K + L < (Wtilde k).rank ^ 2) :
    ∃ Wbreve : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ,
      IsOptimalP13 hID hEH σSq η Cbar Qbar P Wbreve ∧
      (sdpP13 hID hEH σSq η Cbar Qbar P).primalObjective Wbreve =
        (sdpP13 hID hEH σSq η Cbar Qbar P).primalObjective Wtilde ∧
      (∀ j : Fin K, j ≠ k → Wbreve j = Wtilde j) ∧ (Wbreve k).rank < (Wtilde k).rank := by
  have hPFeas := Optimization.SeparableHermitianSDP.isPrimalFeasible_iff.mp
    (Optimization.SeparableHermitianSDP.isPrimalOptimal_iff.mp (isOptimalP13_iff.mp hOpt)).1
  obtain ⟨A, hA⟩ := (hPFeas.1 k).exists_eq_conjTranspose_mul_self_of_rank_le
    (m := Fin (Wtilde k).rank) (by simp)
  have hT : Wtilde k = Aᴴ * (Aᴴ)ᴴ := by simpa [Matrix.conjTranspose_conjTranspose] using hA
  obtain ⟨Mk, hMk, horth⟩ := exists_nonzero_nullspace_perturbation_of_add_lt_sq
    hID hEH σSq η Cbar Qbar P Aᴴ k hlt
  obtain ⟨t₀, -, -, hOptB, hObjB, -, hRankB⟩ := rank_reduction_step_block_p13 hOpt hT hMk horth
  exact ⟨Function.update Wtilde k (Aᴴ * (1 + t₀ • Mk.toMatrix) * (Aᴴ)ᴴ),
    hOptB, hObjB, fun j hj ↦ Function.update_of_ne hj _ _, hRankB⟩
end BlockRankReduction

/-! ### Section III-B: Unconditional Huang–Palomar Bound and Sharp Rank-One Regime `L ≤ 2` -/
section HuangPalomarAndRankOne
variable {M M_RF K L : ℕ} {hID : Fin K → Fin M → ℂ} {hEH : Fin L → Fin M → ℂ}
  {σSq η : ℝ} {Cbar : Fin K → ℝ} {Qbar : Fin L → ℝ} {P : Matrix (Fin M) (Fin M_RF) ℂ}

private lemma exists_vecMulVec_of_posSemidef_rank_le_one {n : Type*} [Fintype n]
    {B : Matrix n n ℂ} (hB : B.PosSemidef) (hr : B.rank ≤ 1) :
    ∃ u : n → ℂ, B = Matrix.vecMulVec u (star u) := by
  obtain ⟨A, rfl⟩ := hB.exists_eq_conjTranspose_mul_self_of_rank_le (m := Fin 1) (by simpa)
  exact ⟨fun j ↦ star (A 0 j), by
    ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply]⟩

/-- Unconditional Huang–Palomar rank-square bound for `(P1.3)`: from any optimal `Wtilde`, there
exists an optimal `Wbreve` with identical objective, `(Wbreve k).rank ≤ (Wtilde k).rank`, and
`∑ k : Fin K, (Wbreve k).rank ^ 2 ≤ K + L`. -/
theorem proposition_three_rank_sq_bound {Wtilde : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ}
    (hOpt : IsOptimalP13 hID hEH σSq η Cbar Qbar P Wtilde) :
    ∃ Wbreve : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ,
      IsOptimalP13 hID hEH σSq η Cbar Qbar P Wbreve ∧
      (sdpP13 hID hEH σSq η Cbar Qbar P).primalObjective Wbreve =
        (sdpP13 hID hEH σSq η Cbar Qbar P).primalObjective Wtilde ∧
      (∀ k : Fin K, (Wbreve k).rank ≤ (Wtilde k).rank) ∧
      ∑ k : Fin K, (Wbreve k).rank ^ 2 ≤ K + L := by
  have hPOpt := isOptimalP13_iff.mp hOpt
  obtain ⟨Wbreve, hOptB, hRankLe, hSq⟩ :=
    Optimization.SeparableHermitianSDP.exists_isPrimalOptimal_sum_rank_sq_le hPOpt
  have hPOpt' := Optimization.SeparableHermitianSDP.isPrimalOptimal_iff.mp hPOpt
  have hOptB' := Optimization.SeparableHermitianSDP.isPrimalOptimal_iff.mp hOptB
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hSq
  exact ⟨Wbreve, isOptimalP13_iff.mpr hOptB,
    le_antisymm (hOptB'.2 Wtilde hPOpt'.1) (hPOpt'.2 Wbreve hOptB'.1), hRankLe, hSq⟩

/-- Sharp rank-one optimality for `L ≤ 2`: under `L ≤ 2`, `0 < σSq`, and `∀ k, 0 < Cbar k`, any
optimal `Wtilde` of `(P1.3)` refines to an optimal rank-one tuple `Wbreve k = wbreve k (wbreve k)ᴴ`,
yielding global optimality for `(P1.2)` and `(P1.1)` with `Lbar = 0` (`0 < K`, `0 < η`). -/
theorem proposition_three_of_eh_le_two {Wtilde : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ}
    (hL : L ≤ 2) (hσ : 0 < σSq) (hC : ∀ k : Fin K, 0 < Cbar k)
    (hOpt : IsOptimalP13 hID hEH σSq η Cbar Qbar P Wtilde) :
    ∃ (Wbreve : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ) (wbreve : Fin K → Fin M_RF → ℂ),
      IsOptimalP13 hID hEH σSq η Cbar Qbar P Wbreve ∧
      (sdpP13 hID hEH σSq η Cbar Qbar P).primalObjective Wbreve =
        (sdpP13 hID hEH σSq η Cbar Qbar P).primalObjective Wtilde ∧
      (∀ k : Fin K, (Wbreve k).rank = 1) ∧
      (∀ k : Fin K, Wbreve k = Matrix.vecMulVec (wbreve k) (star (wbreve k))) ∧
      (0 < K → IsOptimalP12 hID hEH σSq η Cbar Qbar P Wbreve 0 ∧
        IsOptimalP12Relaxed hID hEH σSq η Cbar Qbar P Wbreve 0) ∧
      (0 < K → 0 < η → IsOptimalP11 hID hEH σSq η Cbar Qbar P 0 wbreve ![] ∧
        txPower P wbreve ![] = objP12 P Wtilde 0) := by
  obtain ⟨Wbreve, hOptB, hObjB, -, hSq⟩ := proposition_three_rank_sq_bound hOpt
  have hRelB := isFeasibleP13_iff_isFeasibleP12Relaxed_zero.mp (isFeasibleP13_iff.mpr
    (Optimization.SeparableHermitianSDP.isPrimalOptimal_iff.mp (isOptimalP13_iff.mp hOptB)).1)
  have hne : ∀ k : Fin K, Wbreve k ≠ 0 := fun k h0 ↦ by
    have hpos := re_effVec_mulVec_pos_of_isFeasibleP12Relaxed hRelB hσ (hC k); simp [h0] at hpos
  have hRank1 : ∀ k : Fin K, (Wbreve k).rank = 1 := fun k ↦
    Optimization.SeparableHermitianSDP.rank_eq_one_of_sum_sq_le_card_add_two hne
      (by rw [Fintype.card_fin]; omega) k
  choose wbreve hwbreve using fun k ↦
    exists_vecMulVec_of_posSemidef_rank_le_one ((isFeasibleP12Relaxed_iff.mp hRelB).1 k)
      (hRank1 k).le
  have hP12 (hK : 0 < K) : IsOptimalP12 hID hEH σSq η Cbar Qbar P Wbreve 0 ∧
      IsOptimalP12Relaxed hID hEH σSq η Cbar Qbar P Wbreve 0 := by
    have hRelOpt := isOptimalP12Relaxed_zero_of_isOptimalP13 hK hC hOptB
    exact ⟨(isOptimalP12_iff_isOptimalP12Relaxed_and_rank hσ hC).mpr
      ⟨hRelOpt, hRank1⟩, hRelOpt⟩
  refine ⟨Wbreve, wbreve, hOptB, hObjB, hRank1, hwbreve, hP12, fun hK hη ↦ ?_⟩
  have hzero : (0 : Matrix (Fin M_RF) (Fin M_RF) ℂ) =
      ∑ l : Fin 0, Matrix.vecMulVec (![] l) (star (![] l)) := by simp
  refine ⟨by rw [isOptimalP11_iff_isOptimalP12_vecMulVec hσ hη hC, ← funext hwbreve, ← hzero]
             exact (hP12 hK).1, ?_⟩
  rw [← objP12_vecMulVec_eq_txPower P wbreve ![], ← funext hwbreve, ← hzero,
    ← primalObjective_sdpP13_eq_objP12_zero hID hEH σSq η Cbar Qbar P Wbreve, hObjB,
    primalObjective_sdpP13_eq_objP12_zero]
end HuangPalomarAndRankOne

/-! ### Section III-B & IV-B: Rank-One Collinearity, `Lbar = 0` Optimality, Stage 2, and Witness -/
section EnergyBeamNonNecessityAndWitness

private lemma ker_add_le_of_posSemidef {n : Type*} [Fintype n] {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    LinearMap.ker (A + B).mulVecLin ≤ LinearMap.ker A.mulVecLin := by
  intro x hx; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
  obtain ⟨M, hA_eq⟩ := hA.exists_eq_conjTranspose_mul_self_of_rank_le (m := Fin A.rank) (by simp)
  rw [hA_eq] at hx ⊢
  have hsum : star x ⬝ᵥ ((Mᴴ * M) *ᵥ x) + star x ⬝ᵥ (B *ᵥ x) = 0 := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, hx, dotProduct_zero]
  have h1 : 0 ≤ (star x ⬝ᵥ ((Mᴴ * M) *ᵥ x)).re := (RCLike.nonneg_iff.mp
    ((Matrix.posSemidef_conjTranspose_mul_self M).dotProduct_mulVec_nonneg x)).1
  have h2 : 0 ≤ (star x ⬝ᵥ (B *ᵥ x)).re := (RCLike.nonneg_iff.mp (hB.dotProduct_mulVec_nonneg x)).1
  have hre0 : (star x ⬝ᵥ ((Mᴴ * M) *ᵥ x)).re = 0 := by
    have := congrArg Complex.re hsum; simp only [Complex.add_re, Complex.zero_re] at this; linarith
  have hmv : star x ⬝ᵥ ((Mᴴ * M) *ᵥ x) = star (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  have hMx : star (M *ᵥ x) ⬝ᵥ (M *ᵥ x) = 0 := by
    have him : (star (M *ᵥ x) ⬝ᵥ (M *ᵥ x)).im = 0 := by
      rw [← hmv]
      exact (RCLike.nonneg_iff.mp
        ((Matrix.posSemidef_conjTranspose_mul_self M).dotProduct_mulVec_nonneg x)).2
    exact Complex.ext (hmv ▸ hre0) him
  rw [← Matrix.mulVec_mulVec, dotProduct_star_self_eq_zero.mp hMx, Matrix.mulVec_zero]

private lemma exists_nonneg_smul_of_posSemidef_ker_le_vecMulVec {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} {s : n → ℂ} (hA : A.PosSemidef) (hs : s ≠ 0)
    (hker : LinearMap.ker (Matrix.vecMulVec s (star s)).mulVecLin ≤ LinearMap.ker A.mulVecLin) :
    ∃ γ : ℝ, 0 ≤ γ ∧ A = γ • Matrix.vecMulVec s (star s) := by
  have hS_le : (Matrix.vecMulVec s (star s)).rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
  have hA_le : A.rank ≤ 1 := by
    have h1 := (Matrix.vecMulVec s (star s)).mulVecLin.finrank_range_add_finrank_ker
    have h2 := A.mulVecLin.finrank_range_add_finrank_ker
    have h3 := Submodule.finrank_mono hker; simp only [Matrix.rank] at hS_le ⊢; omega
  obtain ⟨u, rfl⟩ := exists_vecMulVec_of_posSemidef_rank_le_one hA hA_le
  by_cases hu : u = 0
  · refine ⟨0, le_rfl, ?_⟩; subst hu; ext i j; simp [Matrix.vecMulVec_apply]
  · have hss : star s ⬝ᵥ s ≠ 0 := mt dotProduct_star_self_eq_zero.mp hs
    let c : ℂ := (star s ⬝ᵥ u) / (star s ⬝ᵥ s); let x : n → ℂ := u - c • s
    have hsx : star s ⬝ᵥ x = 0 := by
      simp only [x, dotProduct_sub, dotProduct_smul, smul_eq_mul, c,
        div_mul_cancel₀ _ hss, sub_self]
    have hAx : Matrix.vecMulVec u (star u) *ᵥ x = 0 := by
      simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hker (show x ∈
        LinearMap.ker (Matrix.vecMulVec s (star s)).mulVecLin from by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext i
          simp [Matrix.vecMulVec_mulVec, hsx])
    have hux : star u ⬝ᵥ x = 0 :=
      (smul_eq_zero.mp (show (star u ⬝ᵥ x) • u = 0 from by
        ext i; simpa [Matrix.vecMulVec_mulVec, mul_comm] using congrFun hAx i)).resolve_right hu
    have hxx : star x ⬝ᵥ x = 0 := by
      calc star x ⬝ᵥ x = star u ⬝ᵥ x - star c * (star s ⬝ᵥ x) := by
            simp only [x, star_sub, sub_dotProduct, smul_dotProduct, star_smul, smul_eq_mul]
        _ = 0 := by rw [hux, hsx, mul_zero, sub_zero]
    rw [sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp hxx)]
    refine ⟨Complex.normSq c, Complex.normSq_nonneg c, ?_⟩; ext i j
    simp only [Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul,
      Matrix.smul_apply, Complex.real_smul, Complex.normSq_eq_conj_mul_self, Complex.star_def]
    ring

/-- Rank-one positive semidefinite sum collinearity: if `W` and `V` are positive semidefinite,
`W ≠ 0`, `0 < α`, and `(W + α • V).rank = 1`, then `V = β • W` for some `0 ≤ β`. -/
theorem posSemidef_collinear_of_rank_add_smul_eq_one {n : Type*} [Fintype n]
    {W V : Matrix n n ℂ} {α : ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0) (hV : V.PosSemidef)
    (hα : 0 < α) (hrank : (W + α • V).rank = 1) : ∃ β : ℝ, 0 ≤ β ∧ V = β • W := by
  classical
  obtain ⟨s, hs_eq⟩ :=
    exists_vecMulVec_of_posSemidef_rank_le_one (hW.add (hV.smul hα.le)) hrank.le
  have hs0 : s ≠ 0 := fun h0 ↦ by
    subst h0; have : (Matrix.vecMulVec (0 : n → ℂ) (star (0 : n → ℂ))).rank = 0 := by
      rw [show Matrix.vecMulVec (0 : n → ℂ) (star (0 : n → ℂ)) = 0 from by
        ext i j; simp [Matrix.vecMulVec_apply], Matrix.rank_zero]
    rw [← hs_eq, hrank] at this; exact one_ne_zero this
  obtain ⟨γ₁, hγ₁, hW_eq⟩ := exists_nonneg_smul_of_posSemidef_ker_le_vecMulVec hW hs0
    (hs_eq ▸ ker_add_le_of_posSemidef hW (hV.smul hα.le))
  obtain ⟨γ₂, hγ₂, hV_eq⟩ := exists_nonneg_smul_of_posSemidef_ker_le_vecMulVec (hV.smul hα.le) hs0
    (by rw [← hs_eq, add_comm]; exact ker_add_le_of_posSemidef (hV.smul hα.le) hW)
  have hγ₁_ne : γ₁ ≠ 0 := fun h0 ↦ hW0 (by rw [hW_eq, h0, zero_smul])
  refine ⟨α⁻¹ * γ₂ * γ₁⁻¹, by positivity, ?_⟩
  have hS : Matrix.vecMulVec s (star s) = γ₁⁻¹ • W := by
    rw [hW_eq, smul_smul, inv_mul_cancel₀ hγ₁_ne, one_smul]
  calc V = α⁻¹ • (α • V) := by rw [smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
    _ = (α⁻¹ * γ₂ * γ₁⁻¹) • W := by rw [hV_eq, hS, smul_smul, smul_smul, mul_assoc]

/-- If `(Wdot k + α k • Vhat).rank = 1` across `k : Fin K` with `Wdot k` nonzero PSD, `Vhat` PSD,
`0 < α k`, and two blocks `Wdot k₁`, `Wdot k₂` are `ℝ`-linearly independent, then `Vhat = 0`. -/
theorem energy_eq_zero_of_rank_add_smul_eq_one_of_indep {K : ℕ} {n : Type*} [Fintype n]
    {Wdot : Fin K → Matrix n n ℂ} {Vhat : Matrix n n ℂ} {α : Fin K → ℝ}
    (hW : ∀ k : Fin K, (Wdot k).PosSemidef) (hW0 : ∀ k : Fin K, Wdot k ≠ 0) (hV : Vhat.PosSemidef)
    (hα : ∀ k : Fin K, 0 < α k) (hrank : ∀ k : Fin K, (Wdot k + α k • Vhat).rank = 1)
    (hindep : ∃ k₁ k₂ : Fin K, ∀ c : ℝ, Wdot k₁ ≠ c • Wdot k₂) : Vhat = 0 ∧ Vhat.rank = 0 := by
  classical
  obtain ⟨k₁, k₂, hne⟩ := hindep
  obtain ⟨β₁, -, hβ₁⟩ :=
    posSemidef_collinear_of_rank_add_smul_eq_one (hW k₁) (hW0 k₁) hV (hα k₁) (hrank k₁)
  obtain ⟨β₂, -, hβ₂⟩ :=
    posSemidef_collinear_of_rank_add_smul_eq_one (hW k₂) (hW0 k₂) hV (hα k₂) (hrank k₂)
  have hV0 : Vhat = 0 := by
    by_cases hb1 : β₁ = 0
    · rw [hβ₁, hb1, zero_smul]
    · exfalso; refine hne (β₁⁻¹ * β₂) ?_
      calc Wdot k₁ = β₁⁻¹ • (β₁ • Wdot k₁) := by rw [smul_smul, inv_mul_cancel₀ hb1, one_smul]
        _ = (β₁⁻¹ * β₂) • Wdot k₂ := by rw [← hβ₁, hβ₂, smul_smul]
  exact ⟨hV0, by rw [hV0, Matrix.rank_zero]⟩

section EndToEndOptimality
variable {M M_RF K L : ℕ} {hID : Fin K → Fin M → ℂ} {hEH : Fin L → Fin M → ℂ}
  {σSq η : ℝ} {Cbar : Fin K → ℝ} {Qbar : Fin L → ℝ} {P : Matrix (Fin M) (Fin M_RF) ℂ}

private lemma ker_analogGram_le_ker_constraint (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (m : Fin K ⊕ Fin L) (k : Fin K) :
    LinearMap.ker ((sdpP13 hID hEH σSq η Cbar Qbar P).cost k).mulVecLin ≤
      LinearMap.ker ((sdpP13 hID hEH σSq η Cbar Qbar P).constraint m k).mulVecLin := by
  intro x hx; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, sdpP13_cost, analogGram_def] at hx
  have hPx0 : P *ᵥ x = 0 := dotProduct_star_self_eq_zero.mp <| by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hx, dotProduct_zero]
  have heff0 (h : Fin M → ℂ) : effMat P h *ᵥ x = 0 := by
    have hd : star (effVec P h) ⬝ᵥ x = 0 := by rw [effVec_dotProduct_eq, hPx0, dotProduct_zero]
    rw [effMat_def]; ext i; simp [Matrix.vecMulVec_mulVec, hd]
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, sdpP13_constraint]
  cases m with
  | inl n =>
      rw [constraintMatP13_inl]; split_ifs
      · rw [Matrix.smul_mulVec, heff0, smul_zero]
      · rw [Matrix.neg_mulVec, heff0, neg_zero]
  | inr l => rw [constraintMatP13_inr, heff0]

private lemma exists_isOptimalP13_of_isFeasibleP13 {W₀ : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ}
    (hFeas : IsFeasibleP13 hID hEH σSq η Cbar Qbar P W₀) :
    ∃ W : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ, IsOptimalP13 hID hEH σSq η Cbar Qbar P W := by
  obtain ⟨W, hW⟩ :=
    Optimization.SeparableHermitianSDP.exists_isPrimalOptimal_of_feasible_of_posSemidef_ker
      (isHermitian_sdpP13 hID hEH σSq η Cbar Qbar P)
      (fun _ ↦ by rw [sdpP13_cost]; exact posSemidef_analogGram P)
      (ker_analogGram_le_ker_constraint hID hEH σSq η Cbar Qbar P) (isFeasibleP13_iff.mp hFeas)
  exact ⟨W, isOptimalP13_iff.mpr hW⟩

private lemma uniform_weights_nonneg_and_sum {K : ℕ} (hK : 0 < K) :
    (∀ _ : Fin K, 0 ≤ (1 : ℝ) / (K : ℝ)) ∧ (∑ _ : Fin K, (1 : ℝ) / (K : ℝ)) = 1 :=
  ⟨fun _ ↦ by positivity, by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hK.ne')]⟩

/-- End-to-end dedicated-energy-beam non-necessity (`Lbar = 0`) for fixed analog precoder `P` when
`0 < K` and `L ≤ 2`: chains rank-one SDR projection, uniform energy folding, and rank reduction to
obtain `wbreve` globally optimal for `(P1.1)` with zero dedicated energy beams. -/
theorem no_dedicated_energy_beams_of_eh_le_two
    {Wstar : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ} {Vstar : Matrix (Fin M_RF) (Fin M_RF) ℂ}
    (hK : 0 < K) (hL : L ≤ 2) (hσ : 0 < σSq) (hη : 0 < η) (hC : ∀ k : Fin K, 0 < Cbar k)
    (hOpt : IsOptimalP12Relaxed hID hEH σSq η Cbar Qbar P Wstar Vstar) :
    ∃ (Wbreve : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ) (wbreve : Fin K → Fin M_RF → ℂ),
      (∀ k : Fin K, Wbreve k = Matrix.vecMulVec (wbreve k) (star (wbreve k))) ∧
      (∀ k : Fin K, (Wbreve k).rank = 1) ∧ IsOptimalP13 hID hEH σSq η Cbar Qbar P Wbreve ∧
      IsOptimalP12 hID hEH σSq η Cbar Qbar P Wbreve 0 ∧
      IsOptimalP11 hID hEH σSq η Cbar Qbar P 0 wbreve ![] ∧
      txPower P wbreve ![] = objP12 P Wstar Vstar := by
  obtain ⟨-, hOpt1, hObj1⟩ := proposition_one hσ hC hOpt
  obtain ⟨hα0, hα1⟩ := uniform_weights_nonneg_and_sum hK
  obtain ⟨hOpt2, hObj2⟩ := proposition_two hC hα0 hα1 hOpt1
  obtain ⟨Wbreve, wbreve, hOpt3, _, hRank3, hVec3, hP12_3, hP11_3⟩ :=
    proposition_three_of_eh_le_two hL hσ hC hOpt2
  obtain ⟨hOpt11, hPow⟩ := hP11_3 hK hη
  rw [← primalObjective_sdpP13_eq_objP12_zero hID hEH σSq η Cbar Qbar P, hObj2, hObj1] at hPow
  exact ⟨Wbreve, wbreve, hVec3, hRank3, hOpt3, (hP12_3 hK).1, hOpt11, hPow⟩

private lemma exists_isOptimalP12Relaxed_of_isFeasibleP11 {Lbar₀ : ℕ}
    {w₀ : Fin K → Fin M_RF → ℂ} {v₀ : Fin Lbar₀ → Fin M_RF → ℂ}
    (hK : 0 < K) (hσ : 0 < σSq) (hη : 0 < η) (hC : ∀ k : Fin K, 0 < Cbar k)
    (hFeas : IsFeasibleP11 hID hEH σSq η Cbar Qbar P Lbar₀ w₀ v₀) :
    ∃ W : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ,
      IsOptimalP12Relaxed hID hEH σSq η Cbar Qbar P W 0 := by
  have hRel0 := (isFeasibleP12_iff.mp
    ((isFeasibleP11_iff_isFeasibleP12_vecMulVec hσ hη hC).mp hFeas)).1
  obtain ⟨hα0, hα1⟩ := uniform_weights_nonneg_and_sum hK
  obtain ⟨W, hOpt13⟩ := exists_isOptimalP13_of_isFeasibleP13
    (isFeasibleP13_prop2Mat hC hα0 hα1 hRel0)
  exact ⟨W, isOptimalP12Relaxed_zero_of_isOptimalP13 hK hC hOpt13⟩

/-- Joint hybrid beamforming `(P1)` optimality of `Lbar = 0` when `0 < K` and `L ≤ 2`: any
unit-modulus `(P, w)` optimal among `Lbar = 0` designs is globally optimal across all `Lbar'`. -/
theorem joint_p1_no_dedicated_energy_beams_of_eh_le_two {w : Fin K → Fin M_RF → ℂ}
    (hK : 0 < K) (hL : L ≤ 2) (hσ : 0 < σSq) (hη : 0 < η) (hC : ∀ k : Fin K, 0 < Cbar k)
    (hP : IsUnitModulus P) (hFeas : IsFeasibleP11 hID hEH σSq η Cbar Qbar P 0 w ![])
    (hOptZero : ∀ (P' : Matrix (Fin M) (Fin M_RF) ℂ) (w'' : Fin K → Fin M_RF → ℂ),
      IsUnitModulus P' → IsFeasibleP11 hID hEH σSq η Cbar Qbar P' 0 w'' ![] →
        txPower P w ![] ≤ txPower P' w'' ![]) :
    IsOptimalP1 hID hEH σSq η Cbar Qbar 0 P w ![] := by
  refine isOptimalP1_zero_of_forall_unitModulus (fun P' Lbar' w' v' _ hF' ↦ ?_) hP hFeas hOptZero
  obtain ⟨W₀, hOptRel⟩ := exists_isOptimalP12Relaxed_of_isFeasibleP11 hK hσ hη hC hF'
  obtain ⟨-, w'', -, -, -, -, hOpt11, -⟩ :=
    no_dedicated_energy_beams_of_eh_le_two hK hL hσ hη hC hOptRel
  obtain ⟨hF'', hMin''⟩ := isOptimalP11_iff.mp hOpt11
  exact ⟨w'', hF'', hMin'' Lbar' w' v' hF'⟩

/-- Any globally optimal `(Lbar, P, w, v)` of `(P1)` under `0 < K` and `L ≤ 2` can be replaced by a
globally optimal `Lbar = 0` solution `(0, P, wbreve, ![])` with identical transmit power. -/
theorem exists_isOptimalP1_zero_of_isOptimalP1_of_eh_le_two {Lbar : ℕ}
    {w : Fin K → Fin M_RF → ℂ} {v : Fin Lbar → Fin M_RF → ℂ}
    (hK : 0 < K) (hL : L ≤ 2) (hσ : 0 < σSq) (hη : 0 < η) (hC : ∀ k : Fin K, 0 < Cbar k)
    (hOpt : IsOptimalP1 hID hEH σSq η Cbar Qbar Lbar P w v) :
    ∃ wbreve : Fin K → Fin M_RF → ℂ, IsOptimalP1 hID hEH σSq η Cbar Qbar 0 P wbreve ![] ∧
      IsOptimalP11 hID hEH σSq η Cbar Qbar P 0 wbreve ![] ∧
      txPower P wbreve ![] = txPower P w v := by
  obtain ⟨hFeas1, hMin1⟩ := isOptimalP1_iff.mp hOpt
  obtain ⟨hP, hFeas11⟩ := isFeasibleP1_iff.mp hFeas1
  obtain ⟨W₀, hOptRel⟩ := exists_isOptimalP12Relaxed_of_isFeasibleP11 hK hσ hη hC hFeas11
  obtain ⟨-, wbreve, -, -, -, -, hOpt11, -⟩ :=
    no_dedicated_energy_beams_of_eh_le_two hK hL hσ hη hC hOptRel
  obtain ⟨hFeas0, hMin11⟩ := isOptimalP11_iff.mp hOpt11
  have heq : txPower P wbreve ![] = txPower P w v := le_antisymm (hMin11 Lbar w v hFeas11)
    (hMin1 0 P wbreve ![] (isFeasibleP1_iff.mpr ⟨hP, hFeas0⟩))
  exact ⟨wbreve, joint_p1_no_dedicated_energy_beams_of_eh_le_two hK hL hσ hη hC hP hFeas0
    fun P' w'' hP' hF' ↦ heq ▸ hMin1 0 P' w'' ![] (isFeasibleP1_iff.mpr ⟨hP', hF'⟩), hOpt11, heq⟩

/-- Stage-2 optimal rank-one digital synthesis on `twoStageAnalogPrecoder` for `0 < K` and
`L ≤ 2`. -/
theorem twoStage_optimal_digital_of_eh_le_two {Lbar₀ : ℕ}
    (rID θID : Fin K → ℝ) (rEH θEH : Fin L → ℝ) (d f c : ℝ)
    {w₀ : Fin K → Fin M_RF → ℂ} {v₀ : Fin Lbar₀ → Fin M_RF → ℂ}
    (hK : 0 < K) (hL : L ≤ 2) (hσ : 0 < σSq) (hη : 0 < η) (hC : ∀ k : Fin K, 0 < Cbar k)
    (hFeas : IsFeasibleP11 hID hEH σSq η Cbar Qbar
      (twoStageAnalogPrecoder M M_RF d f c rID θID rEH θEH) Lbar₀ w₀ v₀) :
    let P_ts := twoStageAnalogPrecoder M M_RF d f c rID θID rEH θEH
    IsUnitModulus P_ts ∧
    ∃ (Wbreve : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ) (wbreve : Fin K → Fin M_RF → ℂ),
      (∀ k : Fin K, Wbreve k = Matrix.vecMulVec (wbreve k) (star (wbreve k))) ∧
      IsOptimalP13 hID hEH σSq η Cbar Qbar P_ts Wbreve ∧
      IsOptimalP12 hID hEH σSq η Cbar Qbar P_ts Wbreve 0 ∧
      IsOptimalP11 hID hEH σSq η Cbar Qbar P_ts 0 wbreve ![] ∧
      IsFeasibleP1 hID hEH σSq η Cbar Qbar 0 P_ts wbreve ![] := by
  intro P_ts
  have hUnit := isUnitModulus_twoStageAnalogPrecoder M M_RF d f c rID θID rEH θEH
  obtain ⟨W₀, hOptRel⟩ := exists_isOptimalP12Relaxed_of_isFeasibleP11 hK hσ hη hC hFeas
  obtain ⟨Wbreve, wbreve, hVec, -, hOpt13, hOpt12, hOpt11, -⟩ :=
    no_dedicated_energy_beams_of_eh_le_two hK hL hσ hη hC hOptRel
  exact ⟨hUnit, Wbreve, wbreve, hVec, hOpt13, hOpt12, hOpt11,
    isFeasibleP1_iff.mpr ⟨hUnit, (isOptimalP11_iff.mp hOpt11).1⟩⟩
end EndToEndOptimality

/-! ### Explicit `M = 8, M_RF = 4, K = 2, L = 2` Near-Field Spherical-Wave SWIPT Witness -/

private lemma arrayResponse_eight_endfire {r : ℝ} (hr : 7 / 2 ≤ r) (m : Fin 8) :
    arrayResponse 8 1 1 4 r (Real.pi / 2) m =
      Complex.exp (Complex.I * ((7 * Real.pi / 4 : ℝ) : ℂ)) * (-Complex.I) ^ m.1 ∧
    arrayResponse 8 1 1 4 r (-Real.pi / 2) m =
      Complex.exp (-Complex.I * ((7 * Real.pi / 4 : ℝ) : ℂ)) * Complex.I ^ m.1 := by
  have hm7 : (m.1 : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ m.is_lt
  have hm_le : ulaOffset 8 1 m * 1 ≤ r := by rw [ulaOffset_def]; norm_num; linarith [m.is_lt]
  have hm_ge : 0 ≤ r + ulaOffset 8 1 m * 1 := by rw [ulaOffset_def]; norm_num; linarith
  have hsin_neg : Real.sin (-Real.pi / 2) = -1 := by rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]
  refine ⟨?_, ?_⟩
  · rw [arrayResponse_apply, antennaDist_of_sin_eq_one Real.sin_pi_div_two hm_le, ulaOffset_def,
      show -Complex.I * ((2 * Real.pi * 1 / 4 *
        (r - (((8 : ℕ) : ℝ) / 2 - ((m.1 : ℝ) + 1) + 1 / 2) * 1 - r) : ℝ) : ℂ) =
        Complex.I * ((7 * Real.pi / 4 : ℝ) : ℂ) +
          (m.1 : ℕ) * (((-Real.pi / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_nat_mul, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, neg_div, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
      Real.sin_pi_div_two]; push_cast; ring
  · rw [arrayResponse_apply, antennaDist_of_sin_eq_neg_one hsin_neg hm_ge, ulaOffset_def,
      show -Complex.I * ((2 * Real.pi * 1 / 4 *
        (r + (((8 : ℕ) : ℝ) / 2 - ((m.1 : ℝ) + 1) + 1 / 2) * 1 - r) : ℝ) : ℂ) =
        -Complex.I * ((7 * Real.pi / 4 : ℝ) : ℂ) +
          (m.1 : ℕ) * (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_nat_mul, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]; push_cast; ring

/-- Non-degenerate intended-domain near-field spherical-wave SWIPT witness (`M = 8`, `M_RF = 4`,
`K = 2`, `L = 2`, `f = 1`, `c = 4`, `d = 1`, `D = 7`) with near-field distances in
`(0, rayleighDist 7 1 4)`, `HasFreeSpaceGain`, `IsUnitModulus P`, `(analogGram P).PosDef`, strict
primal Slater feasibility, and a globally optimal rank-one `Lbar = 0` digital beamformer. -/
theorem exists_nearField_swipt_eh_two_witness :
    ∃ (rID θID : Fin 2 → ℝ) (gID : Fin 2 → ℂ) (rEH θEH : Fin 2 → ℝ) (gEH : Fin 2 → ℂ)
      (P : Matrix (Fin 8) (Fin 4) ℂ) (σSq η : ℝ) (Cbar : Fin 2 → ℝ) (Qbar : Fin 2 → ℝ)
      (W₀ : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) (wbreve : Fin 2 → Fin 4 → ℂ),
      let hID : Fin 2 → Fin 8 → ℂ := fun k ↦ losChannel 8 1 1 4 (rID k) (θID k) (gID k)
      let hEH : Fin 2 → Fin 8 → ℂ := fun l ↦ losChannel 8 1 1 4 (rEH l) (θEH l) (gEH l)
      (∀ k : Fin 2, IsInNearField 7 1 4 (rID k) ∧ HasFreeSpaceGain 1 4 (rID k) (gID k)) ∧
      (∀ l : Fin 2, IsInNearField 7 1 4 (rEH l) ∧ HasFreeSpaceGain 1 4 (rEH l) (gEH l)) ∧
      IsUnitModulus P ∧ (analogGram P).PosDef ∧
      0 < σSq ∧ 0 < η ∧ (∀ k : Fin 2, 0 < Cbar k) ∧ (∀ l : Fin 2, 0 < Qbar l) ∧
      (sdpP13 hID hEH σSq η Cbar Qbar P).IsStrictlyPrimalFeasible W₀ ∧
      IsOptimalP11 hID hEH σSq η Cbar Qbar P 0 wbreve ![] := by
  let rID : Fin 2 → ℝ := ![8, 12]; let θID : Fin 2 → ℝ := ![Real.pi / 2, -Real.pi / 2]
  let gID : Fin 2 → ℂ := fun k ↦ ((4 / (4 * Real.pi * 1 * rID k) : ℝ) : ℂ)
  let rEH : Fin 2 → ℝ := ![6, 10]; let θEH : Fin 2 → ℝ := ![Real.pi / 2, -Real.pi / 2]
  let gEH : Fin 2 → ℂ := fun l ↦ ((4 / (4 * Real.pi * 1 * rEH l) : ℝ) : ℂ)
  let aPos := arrayResponse 8 1 1 4 8 (Real.pi / 2)
  let aNeg := arrayResponse 8 1 1 4 12 (-Real.pi / 2)
  let P : Matrix (Fin 8) (Fin 4) ℂ := Matrix.of fun m j ↦
    match j with | 0 => aPos m | 1 => aNeg m | 2 => 1 | 3 => (-1 : ℂ) ^ m.1
  let W₀ : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ := fun k ↦
    if k = 0 then Matrix.diagonal ![((1000 : ℝ) : ℂ), ((1 : ℝ) : ℂ), 1, 1]
    else Matrix.diagonal ![((1 : ℝ) : ℂ), ((1000 : ℝ) : ℂ), 1, 1]
  have hRay : rayleighDist 7 1 4 = 49 / 2 := by rw [rayleighDist_def, wavelength_def]; norm_num
  have hπ : 0 < Real.pi := Real.pi_pos
  have hNF_ID : ∀ k : Fin 2, IsInNearField 7 1 4 (rID k) ∧ HasFreeSpaceGain 1 4 (rID k) (gID k) :=
    Fin.forall_fin_two.mpr ⟨⟨by rw [isInNearField_iff, hRay]; dsimp [rID]; norm_num,
        by rw [hasFreeSpaceGain_iff]; dsimp [gID, rID]
           rw [Complex.norm_of_nonneg (by positivity)]⟩,
      ⟨by rw [isInNearField_iff, hRay]; dsimp [rID]; norm_num,
        by rw [hasFreeSpaceGain_iff]; dsimp [gID, rID]
           rw [Complex.norm_of_nonneg (by positivity)]⟩⟩
  have hNF_EH : ∀ l : Fin 2, IsInNearField 7 1 4 (rEH l) ∧ HasFreeSpaceGain 1 4 (rEH l) (gEH l) :=
    Fin.forall_fin_two.mpr ⟨⟨by rw [isInNearField_iff, hRay]; dsimp [rEH]; norm_num,
        by rw [hasFreeSpaceGain_iff]; dsimp [gEH, rEH]
           rw [Complex.norm_of_nonneg (by positivity)]⟩,
      ⟨by rw [isInNearField_iff, hRay]; dsimp [rEH]; norm_num,
        by rw [hasFreeSpaceGain_iff]; dsimp [gEH, rEH]
           rw [Complex.norm_of_nonneg (by positivity)]⟩⟩
  have hUnit : IsUnitModulus P := by
    rw [isUnitModulus_iff]; intro m j
    fin_cases j <;> simp [P, aPos, aNeg, norm_arrayResponse_apply]
  set φ : ℂ := Complex.exp (Complex.I * ((7 * Real.pi / 4 : ℝ) : ℂ))
  have hφ_conj : (starRingEnd ℂ) φ * φ = 1 := by
    have hn : ‖φ‖ = 1 := by
      dsimp [φ]; rw [show Complex.I * ((7 * Real.pi / 4 : ℝ) : ℂ) =
        ((7 * Real.pi / 4 : ℝ) : ℂ) * Complex.I by ring]; exact Complex.norm_exp_ofReal_mul_I _
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, one_pow, Complex.ofReal_one]
  have hφ_conj' : φ * (starRingEnd ℂ) φ = 1 := by rw [mul_comm]; exact hφ_conj
  have hφ_inv : Complex.exp (-Complex.I * ((7 * Real.pi / 4 : ℝ) : ℂ)) = star φ := by
    dsimp [φ]; rw [← Complex.exp_conj]; congr 1
    rw [show ((7 * Real.pi / 4 : ℝ) : ℂ) = ((7 * Real.pi / 4 : ℝ) : ℂ) from rfl]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  have haPos (m : Fin 8) : aPos m = φ * (-Complex.I) ^ m.1 :=
    (arrayResponse_eight_endfire (by norm_num) m).1
  have haNeg (m : Fin 8) : aNeg m = star φ * Complex.I ^ m.1 := by
    rw [show aNeg m = arrayResponse 8 1 1 4 12 (-Real.pi / 2) m from rfl,
      (arrayResponse_eight_endfire (by norm_num) m).2, hφ_inv]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
  have hI4 : Complex.I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hI2]; norm_num
  have hI5 : Complex.I ^ 5 = Complex.I := by rw [pow_succ, hI4, one_mul]
  have hI6 : Complex.I ^ 6 = -1 := by rw [pow_succ, hI5, ← sq, Complex.I_sq]
  have hI7 : Complex.I ^ 7 = -Complex.I := by rw [pow_succ, hI6]; ring
  have hGram : analogGram P = (8 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    have hP0 : ∀ m : Fin 8, P m 0 = φ * (-Complex.I) ^ m.1 := haPos
    have hP1 : ∀ m : Fin 8, P m 1 = star φ * Complex.I ^ m.1 := haNeg
    have hP2 : ∀ m : Fin 8, P m 2 = 1 := fun _ ↦ rfl
    have hP3 : ∀ m : Fin 8, P m 3 = (-1 : ℂ) ^ m.1 := fun _ ↦ rfl
    have hc0 : ∀ m : Fin 8, star (P m 0) = star φ * Complex.I ^ m.1 := by
      intro m; rw [hP0 m, star_mul, star_pow, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
        mul_comm]
    have hc1 : ∀ m : Fin 8, star (P m 1) = φ * (-Complex.I) ^ m.1 := by
      intro m; rw [hP1 m, star_mul, star_pow, Complex.star_def, Complex.conj_I,
        ← Complex.star_def, star_star, mul_comm]
    have hc2 : ∀ m : Fin 8, star (P m 2) = 1 := fun _ ↦ star_one ℂ
    have hc3 : ∀ m : Fin 8, star (P m 3) = (-1 : ℂ) ^ m.1 := by
      intro m; rw [hP3 m, star_pow, star_neg, star_one]
    have hs : ∀ m : Fin 8, (-Complex.I) ^ m.1 * Complex.I ^ m.1 = 1 := by
      intro m; rw [← mul_pow]; norm_num
    have hs' : ∀ m : Fin 8, Complex.I ^ m.1 * (-Complex.I) ^ m.1 = 1 := by
      intro m; rw [← mul_pow]; norm_num
    have h12 : (∑ m : Fin 8, Complex.I ^ m.1) = 0 := by
      simp [Fin.sum_univ_eight, hI2, hI3, hI4, hI5, hI6, hI7]
    have h02 : (∑ m : Fin 8, (-Complex.I) ^ m.1) = 0 := by
      have hc : (∑ m : Fin 8, (-Complex.I) ^ m.1) = star (∑ m : Fin 8, Complex.I ^ m.1) := by
        rw [star_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [star_pow, Complex.star_def, Complex.conj_I]
      rw [hc, h12, star_zero]
    have hs_sq' : (∑ m : Fin 8, Complex.I ^ m.1 * Complex.I ^ m.1) = 0 := by
      have hf : ∀ m : Fin 8, Complex.I ^ m.1 * Complex.I ^ m.1 = (-1 : ℂ) ^ m.1 := by
        intro m; rw [← mul_pow, ← sq, Complex.I_sq]
      simp_rw [hf, Fin.sum_univ_eight]; norm_num
    have hs_sq : (∑ m : Fin 8, (-Complex.I) ^ m.1 * (-Complex.I) ^ m.1) = 0 := by
      have hf : ∀ m : Fin 8, (-Complex.I) ^ m.1 * (-Complex.I) ^ m.1 = (-1 : ℂ) ^ m.1 := by
        intro m; rw [← mul_pow, neg_mul_neg, ← sq, Complex.I_sq]
      simp_rw [hf, Fin.sum_univ_eight]; norm_num
    have h03 : (∑ m : Fin 8, (-Complex.I) ^ m.1 * (-1 : ℂ) ^ m.1) = 0 := by
      simp only [← mul_pow, neg_mul_neg, mul_one]; exact h12
    have h13 : (∑ m : Fin 8, Complex.I ^ m.1 * (-1 : ℂ) ^ m.1) = 0 := by
      simp only [← mul_pow, mul_neg_one]; exact h02
    have hφ_st : φ * star φ = 1 := hφ_conj'
    rw [analogGram_def]; ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul]
    simp only [Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;>
      · dsimp only
        first
        | (change ∑ m : Fin 8, star (P m 0) * P m 0 = ((8 : ℝ) : ℂ) * 1
           trans (φ * star φ) * ∑ _m : Fin 8, (1 : ℂ)
           · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
             rw [hc0 m, hP0 m]
             calc (star φ * Complex.I ^ m.1) * (φ * (-Complex.I) ^ m.1)
                 = (φ * star φ) * (Complex.I ^ m.1 * (-Complex.I) ^ m.1) := by ring
               _ = (φ * star φ) * 1 := by rw [hs' m]
           · rw [hφ_st]; simp)
        | (change ∑ m : Fin 8, star (P m 0) * P m 1 = ((8 : ℝ) : ℂ) * 0
           trans (star φ * star φ) * ∑ m : Fin 8, Complex.I ^ m.1 * Complex.I ^ m.1
           · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
             rw [hc0 m, hP1 m]; ring
           · rw [hs_sq', mul_zero]; simp)
        | (change ∑ m : Fin 8, star (P m 0) * P m 2 = ((8 : ℝ) : ℂ) * 0
           trans star φ * ∑ m : Fin 8, Complex.I ^ m.1
           · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
             rw [hc0 m, hP2 m]; ring
           · rw [h12, mul_zero]; simp)
        | (change ∑ m : Fin 8, star (P m 0) * P m 3 = ((8 : ℝ) : ℂ) * 0
           trans star φ * ∑ m : Fin 8, Complex.I ^ m.1 * (-1 : ℂ) ^ m.1
           · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
             rw [hc0 m, hP3 m]; ring
           · rw [h13, mul_zero]; simp)
        | (change ∑ m : Fin 8, star (P m 1) * P m 0 = ((8 : ℝ) : ℂ) * 0
           trans (φ * φ) * ∑ m : Fin 8, (-Complex.I) ^ m.1 * (-Complex.I) ^ m.1
           · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
             rw [hc1 m, hP0 m]; ring
           · rw [hs_sq, mul_zero]; simp)
        | (change ∑ m : Fin 8, star (P m 1) * P m 1 = ((8 : ℝ) : ℂ) * 1
           trans (φ * star φ) * ∑ _m : Fin 8, (1 : ℂ)
           · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
             rw [hc1 m, hP1 m]
             calc (φ * (-Complex.I) ^ m.1) * (star φ * Complex.I ^ m.1)
                 = (φ * star φ) * ((-Complex.I) ^ m.1 * Complex.I ^ m.1) := by ring
               _ = (φ * star φ) * 1 := by rw [hs m]
           · rw [hφ_st]; simp)
        | (change ∑ m : Fin 8, star (P m 1) * P m 2 = ((8 : ℝ) : ℂ) * 0
           trans φ * ∑ m : Fin 8, (-Complex.I) ^ m.1
           · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
             rw [hc1 m, hP2 m]; ring
           · rw [h02, mul_zero]; simp)
        | (change ∑ m : Fin 8, star (P m 1) * P m 3 = ((8 : ℝ) : ℂ) * 0
           trans φ * ∑ m : Fin 8, (-Complex.I) ^ m.1 * (-1 : ℂ) ^ m.1
           · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
             rw [hc1 m, hP3 m]; ring
           · rw [h03, mul_zero]; simp)
        | (change ∑ m : Fin 8, star (P m 2) * P m 0 = ((8 : ℝ) : ℂ) * 0
           trans φ * ∑ m : Fin 8, (-Complex.I) ^ m.1
           · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
             rw [hc2 m, hP0 m]; ring
           · rw [h02, mul_zero]; simp)
        | (change ∑ m : Fin 8, star (P m 2) * P m 1 = ((8 : ℝ) : ℂ) * 0
           trans star φ * ∑ m : Fin 8, Complex.I ^ m.1
           · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
             rw [hc2 m, hP1 m]; ring
           · rw [h12, mul_zero]; simp)
        | (change ∑ m : Fin 8, star (P m 2) * P m 2 = ((8 : ℝ) : ℂ) * 1
           simp [hP2])
        | (change ∑ m : Fin 8, star (P m 2) * P m 3 = ((8 : ℝ) : ℂ) * 0
           simp [hc2, hP3, Fin.sum_univ_eight]; norm_num)
        | (change ∑ m : Fin 8, star (P m 3) * P m 0 = ((8 : ℝ) : ℂ) * 0
           trans φ * ∑ m : Fin 8, (-Complex.I) ^ m.1 * (-1 : ℂ) ^ m.1
           · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
             rw [hc3 m, hP0 m]; ring
           · rw [h03, mul_zero]; simp)
        | (change ∑ m : Fin 8, star (P m 3) * P m 1 = ((8 : ℝ) : ℂ) * 0
           trans star φ * ∑ m : Fin 8, Complex.I ^ m.1 * (-1 : ℂ) ^ m.1
           · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
             rw [hc3 m, hP1 m]; ring
           · rw [h13, mul_zero]; simp)
        | (change ∑ m : Fin 8, star (P m 3) * P m 2 = ((8 : ℝ) : ℂ) * 0
           trans ∑ m : Fin 8, (-1 : ℂ) ^ m.1
           · refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [hc3 m, hP2 m, mul_one]
           · simp [Fin.sum_univ_eight]; norm_num)
        | (change ∑ m : Fin 8, star (P m 3) * P m 3 = ((8 : ℝ) : ℂ) * 1
           trans ∑ _m : Fin 8, (1 : ℂ)
           · refine Finset.sum_congr rfl fun m _ ↦ ?_
             rw [hc3 m, hP3 m, ← mul_pow, neg_mul_neg, one_mul, one_pow]
           · simp)
  have hPD : (analogGram P).PosDef := by rw [hGram]; exact Matrix.PosDef.one.smul (by norm_num)
  let hID : Fin 2 → Fin 8 → ℂ := fun k ↦ losChannel 8 1 1 4 (rID k) (θID k) (gID k)
  let hEH : Fin 2 → Fin 8 → ℂ := fun l ↦ losChannel 8 1 1 4 (rEH l) (θEH l) (gEH l)
  have heff_pos (r : ℝ) (hr : 7 / 2 ≤ r) (g : ℂ) :
      effVec P (losChannel 8 1 1 4 r (Real.pi / 2) g) = ![8 * g, 0, 0, 0] := by
    have hch : losChannel 8 1 1 4 r (Real.pi / 2) g = g • aPos := by
      ext m; rw [losChannel_apply, Pi.smul_apply, smul_eq_mul,
        (arrayResponse_eight_endfire hr m).1, haPos m]
    have hcol0 : Pᴴ *ᵥ aPos = ![8, 0, 0, 0] := by
      ext i; have hi := congrFun (congrFun hGram i) 0; rw [analogGram_def] at hi
      fin_cases i <;> simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, P] using hi
    rw [hch, effVec_def, Matrix.mulVec_smul, hcol0]; ext i; fin_cases i <;> simp [mul_comm]
  have heff_neg (r : ℝ) (hr : 7 / 2 ≤ r) (g : ℂ) :
      effVec P (losChannel 8 1 1 4 r (-Real.pi / 2) g) = ![0, 8 * g, 0, 0] := by
    have hch : losChannel 8 1 1 4 r (-Real.pi / 2) g = g • aNeg := by
      ext m; rw [losChannel_apply, Pi.smul_apply, smul_eq_mul,
        (arrayResponse_eight_endfire hr m).2, hφ_inv, haNeg m]
    have hcol1 : Pᴴ *ᵥ aNeg = ![0, 8, 0, 0] := by
      ext i; have hi := congrFun (congrFun hGram i) 1; rw [analogGram_def] at hi
      fin_cases i <;> simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, P] using hi
    rw [hch, effVec_def, Matrix.mulVec_smul, hcol1]; ext i; fin_cases i <;> simp [mul_comm]
  have htr0 (r : ℝ) (hr : 7 / 2 ≤ r) (g d0 d1 : ℝ) :
      Matrix.hermTraceInner (effMat P (losChannel 8 1 1 4 r (Real.pi / 2) (g : ℂ)))
        (Matrix.diagonal ![((d0 : ℝ) : ℂ), ((d1 : ℝ) : ℂ), 1, 1]) = (8 * g) ^ 2 * d0 := by
    rw [Matrix.hermTraceInner_comm, effMat_def, Matrix.hermTraceInner_vecMulVec_self_star,
      heff_pos r hr (g : ℂ)]; simp [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_four]; ring
  have htr1 (r : ℝ) (hr : 7 / 2 ≤ r) (g d0 d1 : ℝ) :
      Matrix.hermTraceInner (effMat P (losChannel 8 1 1 4 r (-Real.pi / 2) (g : ℂ)))
        (Matrix.diagonal ![((d0 : ℝ) : ℂ), ((d1 : ℝ) : ℂ), 1, 1]) = (8 * g) ^ 2 * d1 := by
    rw [Matrix.hermTraceInner_comm, effMat_def, Matrix.hermTraceInner_vecMulVec_self_star,
      heff_neg r hr (g : ℂ)]; simp [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_four]; ring
  have hπ2 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hγ1 : sinrThresh 1 = 1 := by rw [sinrThresh_def]; norm_num
  have hSlater : (sdpP13 hID hEH 1 1 (fun _ ↦ 1) (fun _ ↦ 1) P).IsStrictlyPrimalFeasible W₀ := by
    rw [Optimization.SeparableHermitianSDP.isStrictlyPrimalFeasible_iff]
    refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Sum.forall.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
        Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩⟩
    · dsimp [W₀]; rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
    · dsimp [W₀]; rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
    · simp only [sdpP13_rhs, rhsP13_inl, sdpP13_constraint, Fin.sum_univ_two, constraintMatP13_inl,
        Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.hermTraceInner_smul_left,
        Matrix.hermTraceInner_neg_left, hγ1, inv_one, one_mul, hID, rID, θID, gID, W₀,
        Matrix.cons_val_zero]
      rw [htr0 8 (by norm_num) _ 1000 1, htr0 8 (by norm_num) _ 1 1000,
        show (8 * (4 / (4 * Real.pi * 1 * 8))) ^ 2 = 1 / Real.pi ^ 2 by field_simp [hπ.ne'],
        show 1 / Real.pi ^ 2 * 1000 + -(1 / Real.pi ^ 2 * 1) = 999 / Real.pi ^ 2 by ring,
        lt_div_iff₀ (sq_pos_of_pos hπ)]; linarith
    · simp only [sdpP13_rhs, rhsP13_inl, sdpP13_constraint, Fin.sum_univ_two, constraintMatP13_inl,
        Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte, Matrix.hermTraceInner_smul_left,
        Matrix.hermTraceInner_neg_left, hγ1, inv_one, one_mul, hID, rID, θID, gID, W₀,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [htr1 12 (by norm_num) _ 1000 1, htr1 12 (by norm_num) _ 1 1000,
        show (8 * (4 / (4 * Real.pi * 1 * 12))) ^ 2 = 4 / (9 * Real.pi ^ 2) by
          field_simp [hπ.ne']; ring,
        show -(4 / (9 * Real.pi ^ 2) * 1) + 4 / (9 * Real.pi ^ 2) * 1000 =
          444 / Real.pi ^ 2 by ring, lt_div_iff₀ (sq_pos_of_pos hπ)]; linarith
    · simp only [sdpP13_rhs, rhsP13_inr, div_one, sdpP13_constraint, Fin.sum_univ_two,
        constraintMatP13_inr, Fin.isValue, hEH, rEH, θEH, gEH, W₀, ↓reduceIte, one_ne_zero,
        Matrix.cons_val_zero]
      rw [htr0 6 (by norm_num) _ 1000 1, htr0 6 (by norm_num) _ 1 1000,
        show (8 * (4 / (4 * Real.pi * 1 * 6))) ^ 2 = 16 / (9 * Real.pi ^ 2) by
          field_simp [hπ.ne']; ring,
        show 16 / (9 * Real.pi ^ 2) * 1000 + 16 / (9 * Real.pi ^ 2) * 1 =
          16016 / (9 * Real.pi ^ 2) by ring, lt_div_iff₀ (by positivity)]; linarith
    · simp only [sdpP13_rhs, rhsP13_inr, div_one, sdpP13_constraint, Fin.sum_univ_two,
        constraintMatP13_inr, Fin.isValue, hEH, rEH, θEH, gEH, W₀, ↓reduceIte, one_ne_zero,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [htr1 10 (by norm_num) _ 1000 1, htr1 10 (by norm_num) _ 1 1000,
        show (8 * (4 / (4 * Real.pi * 1 * 10))) ^ 2 = 16 / (25 * Real.pi ^ 2) by
          field_simp [hπ.ne']; ring,
        show 16 / (25 * Real.pi ^ 2) * 1 + 16 / (25 * Real.pi ^ 2) * 1000 =
          16016 / (25 * Real.pi ^ 2) by ring, lt_div_iff₀ (by positivity)]; linarith
  obtain ⟨Wtilde, hOpt13⟩ := exists_isOptimalP13_of_posDef_analogGram hPD
    (isFeasibleP13_iff.mpr hSlater.isPrimalFeasible)
  obtain ⟨_, wbreve, -, -, -, -, -, hP11⟩ := proposition_three_of_eh_le_two
    (le_rfl : 2 ≤ 2) zero_lt_one (fun _ ↦ zero_lt_one) hOpt13
  exact ⟨rID, θID, gID, rEH, θEH, gEH, P, 1, 1, fun _ ↦ 1, fun _ ↦ 1, W₀, wbreve,
    hNF_ID, hNF_EH, hUnit, hPD, zero_lt_one, zero_lt_one, fun _ ↦ zero_lt_one,
    fun _ ↦ zero_lt_one, hSlater, (hP11 (by norm_num) zero_lt_one).1⟩
end EnergyBeamNonNecessityAndWitness

end Papers.arxiv_2305_03775
