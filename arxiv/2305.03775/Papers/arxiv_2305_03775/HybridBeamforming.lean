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
public import Papers.arxiv_2305_03775.Defs
public import TauCeti.Analysis.Matrix.Frobenius
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Penalty-Based Two-Layer and Two-Stage Hybrid Beamforming Design

Hybrid analog-digital beamforming formulations, closed-form updates, descent guarantees, and
low-complexity array-response precoding for near-field SWIPT (`arXiv:2305.03775v1`, Section IV):
augmented-penalty `(P2)`/`(P2.1)` zero-residual `(P1)` equivalences, SCA `(P3.1)` → `(P3.2)`
descent, closed-form least-squares digital update, element-wise unit-modulus BCD analog update
(with a `Fin 2` counterexample to `\label{41}`), geometric outer penalty schedule, inner-layer
three-step descent `\label{43}`, and two-stage LoS/composite-EH analog precoding.

## Main declarations
- `Papers.arxiv_2305_03775.{digitalMat,ptlObjective,slackID,slackEH,IsFeasibleP2,IsFeasibleP21}`
- `Papers.arxiv_2305_03775.{IsFeasibleP31,isFeasibleP2_iff_isFeasibleP1,scaQuadBound}`
- `Papers.arxiv_2305_03775.{isFeasibleP21_slack_iff_isFeasibleP1,IsFeasibleP32,IsOptimalP32}`
- `Papers.arxiv_2305_03775.{sca_step_descent,ptlDigitalUpdate,ptlMatY,ptlMatZ,ptlPsi}`
- `Papers.arxiv_2305_03775.{ptlAnalogEntryUpdate,ptlAnalogStep,ptlAnalogSweep,ptlPenaltySeq}`
- `Papers.arxiv_2305_03775.{eq_41_literal_index_counterexample,ptl_inner_iteration_descent}`
- `Papers.arxiv_2305_03775.{ehCompositeVec,twoStageAnalogPrecoder}`

## Source correspondence & errata
Corresponds to `NF_SWIPT.tex` (`arXiv:2305.03775v1`), Section IV
(`\label{Section_4}`, `L639–906`, `\label{30a}`–`\label{45}`, `Algorithm 1`, `Algorithm 2`).
In `\label{31e}`, `(P2.1)` cites `\eqref{30d}` on eliminated `\mathbf{W}_k` alongside `\eqref{30e}`;
`Algorithm 1` line 3 writes `(P3.1)` for `(P3.2)`; `\label{37a}` writes `\mathrm{Tr}(\mathbf{P}
\mathbf{Z})` for `\mathrm{Tr}(\mathbf{P}^H \mathbf{Z})`, `\label{38a}` omits conjugation on
`\psi_{i,j}`, and `\label{41}` writes `\mathbf{Z}^{[j,j]}` and `\mathbf{X}` for `\mathbf{Z}^{[i,j]}`
and `\mathbf{Y}` (`eq_41_literal_index_counterexample`); `\label{44}`–`\label{45}` overlap at
`1`-indexed `j = K + L`. See `README.md#formalization-notes`. -/

public section
namespace Papers.arxiv_2305_03775
open scoped ComplexConjugate ComplexOrder Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Section IV-A: Augmented-Penalty Formulations `(P2)` and `(P2.1)` -/
section PenaltyFormulations
variable {M M_RF K L : ℕ}

/-- Baseband digital beamformer matrix whose `k`-th column is `w k`. -/
def digitalMat (w : Fin K → Fin M_RF → ℂ) : Matrix (Fin M_RF) (Fin K) ℂ := Matrix.of fun j k ↦ w k j
@[simp, grind =] lemma digitalMat_apply (w : Fin K → Fin M_RF → ℂ) (j : Fin M_RF) (k : Fin K) :
    digitalMat w j k = w k j := by rfl

/-- Augmented-penalty objective of `(P2)` and `(P2.1)`. -/
noncomputable def ptlObjective (ϱ : ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (W_I : Matrix (Fin M_RF) (Fin K) ℂ) (U_I : Matrix (Fin M) (Fin K) ℂ) : ℝ :=
  ‖U_I‖ ^ 2 + (1 / (2 * ϱ)) * ‖P * W_I - U_I‖ ^ 2
lemma ptlObjective_def (ϱ : ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (W_I : Matrix (Fin M_RF) (Fin K) ℂ) (U_I : Matrix (Fin M) (Fin K) ℂ) :
    ptlObjective ϱ P W_I U_I = ‖U_I‖ ^ 2 + (1 / (2 * ϱ)) * ‖P * W_I - U_I‖ ^ 2 := by rfl
/-- The augmented-penalty objective is nonnegative for any positive penalty factor `ϱ`. -/
theorem ptlObjective_nonneg {ϱ : ℝ} (hϱ : 0 < ϱ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (W_I : Matrix (Fin M_RF) (Fin K) ℂ) (U_I : Matrix (Fin M) (Fin K) ℂ) :
    0 ≤ ptlObjective ϱ P W_I U_I := by rw [ptlObjective_def]; positivity
private lemma norm_toLp_sq_eq_sum_normSq {n : ℕ} (x : Fin n → ℂ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : Fin n, Complex.normSq (x i) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_congr rfl fun i _ ↦ (Complex.normSq_eq_norm_sq (x i)).symm

/-- At zero coupling residual `U_I = P * digitalMat w`, `ptlObjective` equals `txPower P w ![]`. -/
theorem ptlObjective_eq_txPower_of_eq (ϱ : ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (w : Fin K → Fin M_RF → ℂ) {U_I : Matrix (Fin M) (Fin K) ℂ} (hU : U_I = P * digitalMat w) :
    ptlObjective ϱ P (digitalMat w) U_I = txPower P w ![] := by
  rw [ptlObjective_def, hU, sub_self, norm_zero, txPower_zero_energy,
    Matrix.frobenius_norm_sq_eq_sum_normSq, Finset.sum_comm, show (∑ x : Fin K, ∑ y : Fin M,
        Complex.normSq ((P * digitalMat w) y x)) = ∑ k : Fin K, beamPower P (w k) from
      Finset.sum_congr rfl fun k _ ↦ by
        rw [beamPower_def, norm_toLp_sq_eq_sum_normSq]; exact Finset.sum_congr rfl fun m _ ↦ by
          simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]]; ring

/-- Channel projection slack vector at information decoder `k`. -/
def slackID (hID : Fin K → Fin M → ℂ) (U_I : Matrix (Fin M) (Fin K) ℂ) (k : Fin K) : Fin K → ℂ :=
  fun i ↦ star (hID k) ⬝ᵥ fun m ↦ U_I m i
@[simp, grind =] lemma slackID_apply (hID : Fin K → Fin M → ℂ) (U_I : Matrix (Fin M) (Fin K) ℂ)
    (k i : Fin K) : slackID hID U_I k i = star (hID k) ⬝ᵥ fun m ↦ U_I m i := by rfl
/-- Channel projection slack vector at energy harvester `l`. -/
def slackEH (hEH : Fin L → Fin M → ℂ) (U_I : Matrix (Fin M) (Fin K) ℂ) (l : Fin L) : Fin K → ℂ :=
  fun i ↦ star (hEH l) ⬝ᵥ fun m ↦ U_I m i
@[simp, grind =] lemma slackEH_apply (hEH : Fin L → Fin M → ℂ) (U_I : Matrix (Fin M) (Fin K) ℂ)
    (l : Fin L) (i : Fin K) : slackEH hEH U_I l i = star (hEH l) ⬝ᵥ fun m ↦ U_I m i := by rfl

/-- Feasibility for `(P2)` coupling rank-one covariance blocks `W k` to the columns of `W_I`. -/
def IsFeasibleP2 (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ) (σSq η : ℝ) (Cbar : Fin K → ℝ)
    (Qbar : Fin L → ℝ) (W : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ)
    (W_I : Matrix (Fin M_RF) (Fin K) ℂ) (P : Matrix (Fin M) (Fin M_RF) ℂ) : Prop :=
  IsUnitModulus P ∧ IsFeasibleP12 hID hEH σSq η Cbar Qbar P W 0 ∧
    ∀ k : Fin K, W k = Matrix.vecMulVec (fun j ↦ W_I j k) (star fun j ↦ W_I j k)
/-- Feasibility for the slack subproblem `(P3.1)` with respect to `(U_I, p, q)`. -/
def IsFeasibleP31 (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ) (σSq η : ℝ)
    (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (U_I : Matrix (Fin M) (Fin K) ℂ)
    (p : Fin K → Fin K → ℂ) (q : Fin L → Fin K → ℂ) : Prop :=
  (∀ k : Fin K, ‖WithLp.toLp 2 (p k)‖ ^ 2 + σSq ≤
      (1 + sinrThresh (Cbar k)) * Complex.normSq (p k k) / sinrThresh (Cbar k)) ∧
    (∀ l : Fin L, Qbar l / η ≤ ∑ i : Fin K, Complex.normSq (q l i)) ∧
    (∀ k : Fin K, p k = slackID hID U_I k) ∧ (∀ l : Fin L, q l = slackEH hEH U_I l)
/-- Feasibility for `(P2.1)` combining `IsUnitModulus P` with `(P3.1)` slack constraints. -/
def IsFeasibleP21 (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ) (σSq η : ℝ)
    (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (U_I : Matrix (Fin M) (Fin K) ℂ) (p : Fin K → Fin K → ℂ) (q : Fin L → Fin K → ℂ) : Prop :=
  IsUnitModulus P ∧ IsFeasibleP31 hID hEH σSq η Cbar Qbar U_I p q

section PenaltyEquivalences
variable {hID : Fin K → Fin M → ℂ} {hEH : Fin L → Fin M → ℂ} {σSq η : ℝ} {Cbar : Fin K → ℝ}
  {Qbar : Fin L → ℝ}
@[simp, grind =] lemma isFeasibleP2_iff {W : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ}
    {W_I : Matrix (Fin M_RF) (Fin K) ℂ} {P : Matrix (Fin M) (Fin M_RF) ℂ} :
    IsFeasibleP2 hID hEH σSq η Cbar Qbar W W_I P ↔ IsUnitModulus P ∧
      IsFeasibleP12 hID hEH σSq η Cbar Qbar P W 0 ∧
        ∀ k : Fin K, W k = Matrix.vecMulVec (fun j ↦ W_I j k) (star fun j ↦ W_I j k) := by rfl
@[simp, grind =] lemma isFeasibleP31_iff {U_I : Matrix (Fin M) (Fin K) ℂ} {p : Fin K → Fin K → ℂ}
    {q : Fin L → Fin K → ℂ} : IsFeasibleP31 hID hEH σSq η Cbar Qbar U_I p q ↔
      (∀ k : Fin K, ‖WithLp.toLp 2 (p k)‖ ^ 2 + σSq ≤
          (1 + sinrThresh (Cbar k)) * Complex.normSq (p k k) / sinrThresh (Cbar k)) ∧
        (∀ l : Fin L, Qbar l / η ≤ ∑ i : Fin K, Complex.normSq (q l i)) ∧
        (∀ k : Fin K, p k = slackID hID U_I k) ∧ (∀ l : Fin L, q l = slackEH hEH U_I l) := by rfl
@[simp, grind =] lemma isFeasibleP21_iff {P : Matrix (Fin M) (Fin M_RF) ℂ}
    {U_I : Matrix (Fin M) (Fin K) ℂ} {p : Fin K → Fin K → ℂ} {q : Fin L → Fin K → ℂ} :
    IsFeasibleP21 hID hEH σSq η Cbar Qbar P U_I p q ↔
      IsUnitModulus P ∧ IsFeasibleP31 hID hEH σSq η Cbar Qbar U_I p q := by rfl
private lemma rank_vecMulVec_self_star_eq_one {n : ℕ} {u : Fin n → ℂ} (hu : u ≠ 0) :
    (Matrix.vecMulVec u (star u)).rank = 1 := by
  have hmul (x : Fin n → ℂ) : Matrix.vecMulVec u (star u) *ᵥ x = (star u ⬝ᵥ x) • u := by
    ext i; simp [Matrix.vecMulVec_mulVec, mul_comm]
  refine le_antisymm ((Submodule.finrank_mono (show LinearMap.range
        (Matrix.vecMulVec u (star u)).mulVecLin ≤ Submodule.span ℂ {u} from fun _ ⟨x, hx⟩ ↦
      hx ▸ (Matrix.mulVecLin_apply _ x).symm ▸ hmul x ▸
        Submodule.smul_mem _ _ (Submodule.subset_span rfl))).trans
      (finrank_span_singleton hu).le) (Nat.pos_of_ne_zero fun h0 ↦ ?_)
  have hmem : (Matrix.vecMulVec u (star u)).mulVecLin u ∈ (⊥ : Submodule ℂ (Fin n → ℂ)) :=
    Submodule.finrank_eq_zero.mp h0 ▸ ⟨u, rfl⟩
  exact hu (by simpa [Matrix.mulVecLin_apply, hmul] using hmem)
private lemma rate_iff_sinr_margin {P : Matrix (Fin M) (Fin M_RF) ℂ} {w : Fin K → Fin M_RF → ℂ}
    (hσ : 0 < σSq) (k : Fin K) : Cbar k ≤ achievableRate hID P w ![] σSq k ↔
      ((∑ i ∈ Finset.univ.erase k, linkGainSq (hID k) P (w i)) + σSq) * sinrThresh (Cbar k) ≤
        linkGainSq (hID k) P (w k) := by
  have hInt : 0 ≤ ∑ i ∈ Finset.univ.erase k, linkGainSq (hID k) P (w i) :=
    Finset.sum_nonneg fun _ _ ↦ by rw [linkGainSq_def]; exact Complex.normSq_nonneg _
  have hSig : 0 ≤ linkGainSq (hID k) P (w k) := by
    rw [linkGainSq_def]; exact Complex.normSq_nonneg _
  have hArg : 0 < 1 + sinrID hID P w ![] σSq k := by
    rw [sinrID_def]; simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]; positivity
  rw [achievableRate_def, Real.le_logb_iff_rpow_le (by norm_num) hArg, sinrID_def]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]; rw [show (2 : ℝ) ^ Cbar k =
    1 + sinrThresh (Cbar k) by rw [sinrThresh_def]; ring, add_le_add_iff_left,
    le_div_iff₀ (add_pos_of_nonneg_of_pos hInt hσ), mul_comm]

/-- Equivalence between `(P2)` at `W k = w k (w k)ᴴ, W_I = digitalMat w` and `(P1)` (`Lbar = 0`). -/
theorem isFeasibleP2_iff_isFeasibleP1 {P : Matrix (Fin M) (Fin M_RF) ℂ} {w : Fin K → Fin M_RF → ℂ}
    (hσ : 0 < σSq) (hη : 0 < η) (hc : ∀ k : Fin K, 0 < Cbar k) :
    IsFeasibleP2 hID hEH σSq η Cbar Qbar (fun k ↦ Matrix.vecMulVec (w k) (star (w k)))
        (digitalMat w) P ↔ IsFeasibleP1 hID hEH σSq η Cbar Qbar 0 P w ![] := by
  rw [isFeasibleP2_iff, isFeasibleP12_iff, isFeasibleP12Relaxed_iff, isFeasibleP1_iff,
    isFeasibleP11_iff]; refine and_congr_right fun _ ↦ ?_
  have hEff (h : Fin M → ℂ) (u : Fin M_RF → ℂ) :
      Matrix.hermTraceInner (effMat P h) (Matrix.vecMulVec u (star u)) = linkGainSq h P u := by
    rw [Matrix.hermTraceInner_vecMulVec_self_star, effMat_def, effVec_def, linkGainSq_def,
      show Matrix.vecMulVec (Pᴴ *ᵥ h) (star (Pᴴ *ᵥ h)) *ᵥ u = (star (Pᴴ *ᵥ h) ⬝ᵥ u) • (Pᴴ *ᵥ h) by
        ext j; simp [Matrix.vecMulVec_mulVec, mul_comm],
      dotProduct_smul, smul_eq_mul, show star u ⬝ᵥ (Pᴴ *ᵥ h) = star (star (Pᴴ *ᵥ h) ⬝ᵥ u) by
        simp [dotProduct, mul_comm], Complex.star_def, Complex.mul_conj, Matrix.star_mulVec,
      Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec, Complex.ofReal_re]
  have hQos (k : Fin K) : σSq ≤ qosMarginP12 hID Cbar P (fun i ↦
      Matrix.vecMulVec (w i) (star (w i))) 0 k ↔ Cbar k ≤ achievableRate hID P w ![] σSq k := by
    rw [rate_iff_sinr_margin hσ k, qosMarginP12_def, Matrix.hermTraceInner_zero_right, sub_zero,
      hEff, show (∑ i ∈ Finset.univ.erase k, Matrix.hermTraceInner (effMat P (hID k))
        (Matrix.vecMulVec (w i) (star (w i)))) = ∑ i ∈ Finset.univ.erase k,
          linkGainSq (hID k) P (w i) from Finset.sum_congr rfl fun i _ ↦ hEff (hID k) (w i),
      le_sub_iff_add_le, add_comm σSq, le_div_iff₀ (sinrThresh_pos (hc k))]
  have hEH_iff (l : Fin L) : Qbar l / η ≤ ehPowerP12 hEH P (fun i ↦
      Matrix.vecMulVec (w i) (star (w i))) 0 l ↔ Qbar l ≤ harvestedPower hEH P w ![] η l := by
    rw [div_le_iff₀ hη, ehPowerP12_def, Matrix.hermTraceInner_zero_right, add_zero,
      harvestedPower_def]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, hEff, mul_comm η]
  refine ⟨fun ⟨⟨⟨_, _, h1, h2⟩, _⟩, _⟩ ↦ ⟨fun k ↦ (hQos k).mp (h1 k),
      fun l ↦ (hEH_iff l).mp (h2 l)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨⟨⟨fun k ↦ Matrix.posSemidef_vecMulVec_self_star (w k), Matrix.PosSemidef.zero,
      fun k ↦ (hQos k).mpr (h1 k), fun l ↦ (hEH_iff l).mpr (h2 l)⟩, fun k ↦ ?_⟩, fun _ ↦ rfl⟩⟩
  refine rank_vecMulVec_self_star_eq_one fun hwk ↦ ?_
  have hInt : 0 ≤ ∑ i ∈ Finset.univ.erase k, linkGainSq (hID k) P (w i) :=
    Finset.sum_nonneg fun _ _ ↦ by rw [linkGainSq_def]; exact Complex.normSq_nonneg _
  have hpos := mul_pos (add_pos_of_nonneg_of_pos hInt hσ) (sinrThresh_pos (hc k))
  linarith [(rate_iff_sinr_margin hσ k).mp (h1 k),
    show linkGainSq (hID k) P (w k) = 0 by simp [linkGainSq_def, hwk]]

/-- Zero-residual equivalence between `(P2.1)` at `(slackID hID U_I, slackEH hEH U_I)` and `(P1)`
with zero dedicated energy beams when `U_I = P * digitalMat w`. -/
theorem isFeasibleP21_slack_iff_isFeasibleP1 {P : Matrix (Fin M) (Fin M_RF) ℂ}
    {w : Fin K → Fin M_RF → ℂ} {U_I : Matrix (Fin M) (Fin K) ℂ} (hU : U_I = P * digitalMat w)
    (hσ : 0 < σSq) (hη : 0 < η) (hc : ∀ k : Fin K, 0 < Cbar k) :
    IsFeasibleP21 hID hEH σSq η Cbar Qbar P U_I (slackID hID U_I) (slackEH hEH U_I) ↔
      IsFeasibleP1 hID hEH σSq η Cbar Qbar 0 P w ![] := by
  subst hU; rw [isFeasibleP21_iff, isFeasibleP31_iff, isFeasibleP1_iff, isFeasibleP11_iff]
  refine and_congr_right fun _ ↦ ?_
  have hSl (h : Fin M → ℂ) (i : Fin K) :
      Complex.normSq (star h ⬝ᵥ fun m ↦ (P * digitalMat w) m i) = linkGainSq h P (w i) := by
    rw [show (fun m ↦ (P * digitalMat w) m i) = P *ᵥ w i by
      ext m; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct], linkGainSq_def]
  have hRate : (∀ k : Fin K, ‖WithLp.toLp 2 (slackID hID (P * digitalMat w) k)‖ ^ 2 + σSq ≤
      (1 + sinrThresh (Cbar k)) * Complex.normSq (slackID hID (P * digitalMat w) k k) /
        sinrThresh (Cbar k)) ↔ ∀ k : Fin K, Cbar k ≤ achievableRate hID P w ![] σSq k :=
    forall_congr' fun k ↦ by
      rw [rate_iff_sinr_margin hσ k, norm_toLp_sq_eq_sum_normSq, show (∑ i : Fin K,
          Complex.normSq (slackID hID (P * digitalMat w) k i)) = ∑ i : Fin K,
          linkGainSq (hID k) P (w i) from Finset.sum_congr rfl fun i _ ↦ hSl (hID k) i,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ k), slackID_apply, hSl,
        le_div_iff₀ (sinrThresh_pos (hc k))]; constructor <;> intro h <;> linarith
  have hEH_iff : (∀ l : Fin L, Qbar l / η ≤ ∑ i : Fin K,
        Complex.normSq (slackEH hEH (P * digitalMat w) l i)) ↔
      ∀ l : Fin L, Qbar l ≤ harvestedPower hEH P w ![] η l := forall_congr' fun l ↦ by
    rw [div_le_iff₀ hη, harvestedPower_def]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, slackEH_apply, hSl, mul_comm η]
  simp only [hRate, hEH_iff, implies_true, and_true]
end PenaltyEquivalences
end PenaltyFormulations

/-! ### Section IV-A.1: Inner Subproblem 1 — SCA Convex Approximation `(P3.1)` → `(P3.2)` -/
section SCASubproblem
/-- First-order Taylor concave lower bound $2 \Re(\dot{z}^* z) - |\dot{z}|^2$ for $|z|^2$. -/
noncomputable def scaQuadBound (zDot z : ℂ) : ℝ := 2 * (star zDot * z).re - Complex.normSq zDot
/-- Global quadratic upper-bound inequality `scaQuadBound zDot z ≤ Complex.normSq z`. -/
theorem scaQuadBound_le_normSq (zDot z : ℂ) : scaQuadBound zDot z ≤ Complex.normSq z := by
  rw [scaQuadBound, Complex.normSq_apply, Complex.normSq_apply]; simp only [Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
  nlinarith [sq_nonneg (z.re - zDot.re), sq_nonneg (z.im - zDot.im)]
/-- Tightness of the Taylor bound at the expansion anchor `zDot = z`. -/
@[simp] theorem scaQuadBound_self (z : ℂ) : scaQuadBound z z = Complex.normSq z := by
  rw [scaQuadBound, Complex.normSq_apply]; simp only [Complex.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]; ring
variable {M M_RF K L : ℕ}

/-- Feasibility for the convexified SCA subproblem `(P3.2)` around anchor `(pDot, qDot)`. -/
def IsFeasibleP32 (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ) (σSq η : ℝ)
    (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (pDot : Fin K → Fin K → ℂ) (qDot : Fin L → Fin K → ℂ)
    (U_I : Matrix (Fin M) (Fin K) ℂ) (p : Fin K → Fin K → ℂ) (q : Fin L → Fin K → ℂ) : Prop :=
  (∀ k : Fin K, ‖WithLp.toLp 2 (p k)‖ ^ 2 + σSq ≤
      (1 + sinrThresh (Cbar k)) * scaQuadBound (pDot k k) (p k k) / sinrThresh (Cbar k)) ∧
    (∀ l : Fin L, Qbar l / η ≤ ∑ i : Fin K, scaQuadBound (qDot l i) (q l i)) ∧
    (∀ k : Fin K, p k = slackID hID U_I k) ∧ (∀ l : Fin L, q l = slackEH hEH U_I l)
/-- Global optimality of `(U_I, p, q)` for the convexified SCA subproblem `(P3.2)`. -/
def IsOptimalP32 (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ) (σSq η ϱ : ℝ)
    (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (W_I : Matrix (Fin M_RF) (Fin K) ℂ) (pDot : Fin K → Fin K → ℂ) (qDot : Fin L → Fin K → ℂ)
    (U_I : Matrix (Fin M) (Fin K) ℂ) (p : Fin K → Fin K → ℂ) (q : Fin L → Fin K → ℂ) : Prop :=
  IsFeasibleP32 hID hEH σSq η Cbar Qbar pDot qDot U_I p q ∧
    ∀ (U_I' : Matrix (Fin M) (Fin K) ℂ) (p' : Fin K → Fin K → ℂ) (q' : Fin L → Fin K → ℂ),
      IsFeasibleP32 hID hEH σSq η Cbar Qbar pDot qDot U_I' p' q' →
        ptlObjective ϱ P W_I U_I ≤ ptlObjective ϱ P W_I U_I'

section SCAProperties
variable {hID : Fin K → Fin M → ℂ} {hEH : Fin L → Fin M → ℂ} {σSq η ϱ : ℝ} {Cbar : Fin K → ℝ}
  {Qbar : Fin L → ℝ}
@[simp, grind =] lemma isFeasibleP32_iff {pDot p : Fin K → Fin K → ℂ} {qDot q : Fin L → Fin K → ℂ}
    {U_I : Matrix (Fin M) (Fin K) ℂ} : IsFeasibleP32 hID hEH σSq η Cbar Qbar pDot qDot U_I p q ↔
      (∀ k : Fin K, ‖WithLp.toLp 2 (p k)‖ ^ 2 + σSq ≤
          (1 + sinrThresh (Cbar k)) * scaQuadBound (pDot k k) (p k k) / sinrThresh (Cbar k)) ∧
        (∀ l : Fin L, Qbar l / η ≤ ∑ i : Fin K, scaQuadBound (qDot l i) (q l i)) ∧
        (∀ k : Fin K, p k = slackID hID U_I k) ∧ (∀ l : Fin L, q l = slackEH hEH U_I l) := by rfl
/-- Inner-approximation soundness: every feasible point of `(P3.2)` is feasible for `(P3.1)`. -/
theorem IsFeasibleP32.isFeasibleP31 {pDot p : Fin K → Fin K → ℂ} {qDot q : Fin L → Fin K → ℂ}
    {U_I : Matrix (Fin M) (Fin K) ℂ} (hc : ∀ k : Fin K, 0 < Cbar k)
    (h : IsFeasibleP32 hID hEH σSq η Cbar Qbar pDot qDot U_I p q) :
    IsFeasibleP31 hID hEH σSq η Cbar Qbar U_I p q := by
  rcases h with ⟨hID_in, hEH_in, hp, hq⟩; refine ⟨fun k ↦ (hID_in k).trans ?_,
    fun l ↦ (hEH_in l).trans (Finset.sum_le_sum fun _ _ ↦ scaQuadBound_le_normSq _ _), hp, hq⟩
  have hγ := sinrThresh_pos (hc k); exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (scaQuadBound_le_normSq _ _) (by linarith)) hγ.le
/-- Anchor feasibility: any `(P3.1)`-feasible `(U_I, pDot, qDot)` is `(P3.2)`-feasible at itself. -/
theorem IsFeasibleP31.isFeasibleP32_self {U_I : Matrix (Fin M) (Fin K) ℂ}
    {pDot : Fin K → Fin K → ℂ} {qDot : Fin L → Fin K → ℂ}
    (h : IsFeasibleP31 hID hEH σSq η Cbar Qbar U_I pDot qDot) :
    IsFeasibleP32 hID hEH σSq η Cbar Qbar pDot qDot U_I pDot qDot := by
  simpa only [isFeasibleP32_iff, isFeasibleP31_iff, scaQuadBound_self] using h
/-- Monotonic descent and `(P3.1)` feasibility preservation for an SCA update solving `(P3.2)`. -/
theorem sca_step_descent {P : Matrix (Fin M) (Fin M_RF) ℂ} {W_I : Matrix (Fin M_RF) (Fin K) ℂ}
    {U_prev U_next : Matrix (Fin M) (Fin K) ℂ} {p_prev p_next : Fin K → Fin K → ℂ}
    {q_prev q_next : Fin L → Fin K → ℂ} (hc : ∀ k : Fin K, 0 < Cbar k)
    (hPrev : IsFeasibleP31 hID hEH σSq η Cbar Qbar U_prev p_prev q_prev)
    (hOpt : IsOptimalP32 hID hEH σSq η ϱ Cbar Qbar P W_I p_prev q_prev U_next p_next q_next) :
    IsFeasibleP31 hID hEH σSq η Cbar Qbar U_next p_next q_next ∧
      ptlObjective ϱ P W_I U_next ≤ ptlObjective ϱ P W_I U_prev :=
  ⟨hOpt.1.isFeasibleP31 hc, hOpt.2 U_prev p_prev q_prev hPrev.isFeasibleP32_self⟩
end SCAProperties
end SCASubproblem

/-! ### Section IV-A.2: Inner Subproblem 2 — Closed-Form Digital Least-Squares Update -/
section DigitalUpdate
variable {M M_RF K : ℕ}
/-- Closed-form least-squares digital update `(Pᴴ * P)⁻¹ * Pᴴ * U_I`. -/
noncomputable def ptlDigitalUpdate (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (U_I : Matrix (Fin M) (Fin K) ℂ) : Matrix (Fin M_RF) (Fin K) ℂ := (Pᴴ * P)⁻¹ * Pᴴ * U_I
/-- Normal equation `Pᴴ * (P * ptlDigitalUpdate P U_I - U_I) = 0` when `Pᴴ * P` is nonsingular. -/
theorem conjTranspose_mul_ptlDigitalUpdate_sub {P : Matrix (Fin M) (Fin M_RF) ℂ}
    (hP : IsUnit (Pᴴ * P)) (U_I : Matrix (Fin M) (Fin K) ℂ) :
    Pᴴ * (P * ptlDigitalUpdate P U_I - U_I) = 0 := by
  rw [ptlDigitalUpdate, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP), Matrix.one_mul, sub_self]
/-- Exact Frobenius Pythagorean decomposition around `ptlDigitalUpdate P U_I`. -/
theorem frobenius_norm_sq_sub_eq_ptlDigitalUpdate_add {P : Matrix (Fin M) (Fin M_RF) ℂ}
    (hP : IsUnit (Pᴴ * P)) (W_I : Matrix (Fin M_RF) (Fin K) ℂ) (U_I : Matrix (Fin M) (Fin K) ℂ) :
    ‖P * W_I - U_I‖ ^ 2 =
      ‖P * ptlDigitalUpdate P U_I - U_I‖ ^ 2 + ‖P * (W_I - ptlDigitalUpdate P U_I)‖ ^ 2 := by
  set R := P * ptlDigitalUpdate P U_I - U_I; set Δ := P * (W_I - ptlDigitalUpdate P U_I)
  have hsplit : P * W_I - U_I = R + Δ := by simp only [R, Δ, Matrix.mul_sub]; abel
  have horth : ⟪R, Δ⟫_ℂ = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, show Rᴴ * Δ = 0 by
      calc Rᴴ * (P * (W_I - ptlDigitalUpdate P U_I))
          = (Pᴴ * R)ᴴ * (W_I - ptlDigitalUpdate P U_I) := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = 0 := by rw [conjTranspose_mul_ptlDigitalUpdate_sub hP U_I,
            Matrix.conjTranspose_zero, Matrix.zero_mul], Matrix.trace_zero]
  rw [hsplit, sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero R Δ horth]
/-- Global Frobenius optimality of `ptlDigitalUpdate P U_I` over all digital matrices `W_I`. -/
theorem frobenius_norm_sq_ptlDigitalUpdate_le {P : Matrix (Fin M) (Fin M_RF) ℂ}
    (hP : IsUnit (Pᴴ * P)) (W_I : Matrix (Fin M_RF) (Fin K) ℂ) (U_I : Matrix (Fin M) (Fin K) ℂ) :
    ‖P * ptlDigitalUpdate P U_I - U_I‖ ^ 2 ≤ ‖P * W_I - U_I‖ ^ 2 := by
  rw [frobenius_norm_sq_sub_eq_ptlDigitalUpdate_add hP W_I U_I]
  linarith [sq_nonneg ‖P * (W_I - ptlDigitalUpdate P U_I)‖]
/-- Monotonic descent of `ptlObjective` under the closed-form digital least-squares update. -/
theorem ptlObjective_ptlDigitalUpdate_le {ϱ : ℝ} (hϱ : 0 < ϱ) {P : Matrix (Fin M) (Fin M_RF) ℂ}
    (hP : IsUnit (Pᴴ * P)) (W_I : Matrix (Fin M_RF) (Fin K) ℂ) (U_I : Matrix (Fin M) (Fin K) ℂ) :
    ptlObjective ϱ P (ptlDigitalUpdate P U_I) U_I ≤ ptlObjective ϱ P W_I U_I := by
  rw [ptlObjective_def, ptlObjective_def]; linarith [mul_le_mul_of_nonneg_left
    (frobenius_norm_sq_ptlDigitalUpdate_le hP W_I U_I) (show 0 ≤ 1 / (2 * ϱ) by positivity)]
end DigitalUpdate

/-! ### Section IV-A.3: Inner Subproblem 3 — Element-Wise Unit-Modulus Analog BCD Update -/
section AnalogBCD
variable {M M_RF K : ℕ}
/-- Auxiliary Hermitian digital Gram matrix `W_I * W_Iᴴ`. -/
def ptlMatY (W_I : Matrix (Fin M_RF) (Fin K) ℂ) : Matrix (Fin M_RF) (Fin M_RF) ℂ := W_I * W_Iᴴ
/-- Auxiliary cross-correlation matrix `U_I * W_Iᴴ`. -/
def ptlMatZ (U_I : Matrix (Fin M) (Fin K) ℂ) (W_I : Matrix (Fin M_RF) (Fin K) ℂ) :
    Matrix (Fin M) (Fin M_RF) ℂ := U_I * W_Iᴴ
/-- Exact trace reformulation of `‖P * W_I - U_I‖ ^ 2` via `ptlMatY` and `ptlMatZ`. -/
theorem frobenius_norm_sq_sub_eq_trace_ptlMatYZ (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (W_I : Matrix (Fin M_RF) (Fin K) ℂ) (U_I : Matrix (Fin M) (Fin K) ℂ) : ‖P * W_I - U_I‖ ^ 2 =
      ((Pᴴ * P * ptlMatY W_I).trace).re - 2 * ((Pᴴ * ptlMatZ U_I W_I).trace).re + ‖U_I‖ ^ 2 := by
  have htr {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : ‖A‖ ^ 2 = ((Aᴴ * A).trace).re := by
    rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul A A, inner_self_eq_norm_sq_to_K]
    change ‖A‖ ^ 2 = (((‖A‖ : ℂ) ^ 2).re); rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [htr (P * W_I - U_I), htr U_I, show (P * W_I - U_I)ᴴ * (P * W_I - U_I) =
      W_Iᴴ * Pᴴ * P * W_I - W_Iᴴ * Pᴴ * U_I - (W_Iᴴ * Pᴴ * U_I)ᴴ + U_Iᴴ * U_I by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_conjTranspose,
    show (W_Iᴴ * Pᴴ * P * W_I).trace = (Pᴴ * P * ptlMatY W_I).trace by
      rw [ptlMatY, Matrix.mul_assoc (W_Iᴴ) (Pᴴ) P, Matrix.mul_assoc (W_Iᴴ) (Pᴴ * P) W_I,
        Matrix.trace_mul_comm, Matrix.mul_assoc],
    show (W_Iᴴ * Pᴴ * U_I).trace = (Pᴴ * ptlMatZ U_I W_I).trace by
      rw [ptlMatZ, Matrix.mul_assoc (W_Iᴴ) (Pᴴ) U_I, Matrix.trace_mul_comm, Matrix.mul_assoc]]
  simp only [Complex.add_re, Complex.sub_re, Complex.star_def, Complex.conj_re]; ring

/-- Coordinate-update coefficient `Z i j - (Pdot * Y) i j + Pdot i j * Y j j`. -/
def ptlPsi (Pdot : Matrix (Fin M) (Fin M_RF) ℂ) (U_I : Matrix (Fin M) (Fin K) ℂ)
    (W_I : Matrix (Fin M_RF) (Fin K) ℂ) (i : Fin M) (j : Fin M_RF) : ℂ :=
  ptlMatZ U_I W_I i j - (Pdot * ptlMatY W_I) i j + Pdot i j * ptlMatY W_I j j
/-- Closed-form unit-modulus entry update `ψ / ‖ψ‖` (or `Pdot i j` when `ψ = 0`). -/
noncomputable def ptlAnalogEntryUpdate (Pdot : Matrix (Fin M) (Fin M_RF) ℂ)
    (U_I : Matrix (Fin M) (Fin K) ℂ) (W_I : Matrix (Fin M_RF) (Fin K) ℂ) (i : Fin M)
    (j : Fin M_RF) : ℂ := if ptlPsi Pdot U_I W_I i j = 0 then Pdot i j
  else ptlPsi Pdot U_I W_I i j / (‖ptlPsi Pdot U_I W_I i j‖ : ℂ)
/-- Single-coordinate analog BCD update replacing entry `(i, j)` of `Pdot`. -/
noncomputable def ptlAnalogStep (Pdot : Matrix (Fin M) (Fin M_RF) ℂ)
    (U_I : Matrix (Fin M) (Fin K) ℂ) (W_I : Matrix (Fin M_RF) (Fin K) ℂ)
    (i : Fin M) (j : Fin M_RF) : Matrix (Fin M) (Fin M_RF) ℂ :=
  Matrix.of fun i' j' ↦ Function.update (fun p : Fin M × Fin M_RF ↦ Pdot p.1 p.2) (i, j)
    (ptlAnalogEntryUpdate Pdot U_I W_I i j) (i', j')
/-- Full row-major coordinate sweep updating all `(i, j) ∈ Fin M × Fin M_RF` entries of `Pdot`. -/
noncomputable def ptlAnalogSweep (Pdot : Matrix (Fin M) (Fin M_RF) ℂ)
    (U_I : Matrix (Fin M) (Fin K) ℂ) (W_I : Matrix (Fin M_RF) (Fin K) ℂ) :
    Matrix (Fin M) (Fin M_RF) ℂ := (List.finRange M).foldl
  (fun P i ↦ (List.finRange M_RF).foldl (fun P' j ↦ ptlAnalogStep P' U_I W_I i j) P) Pdot

/-- Single-entry Frobenius difference when `P'` agrees with `Pdot` away from `(i, j)`. -/
theorem frobenius_norm_sq_sub_single_entry {Pdot P' : Matrix (Fin M) (Fin M_RF) ℂ}
    (U_I : Matrix (Fin M) (Fin K) ℂ) (W_I : Matrix (Fin M_RF) (Fin K) ℂ) (i : Fin M) (j : Fin M_RF)
    (hoff : ∀ (i' : Fin M) (j' : Fin M_RF), (i', j') ≠ (i, j) → P' i' j' = Pdot i' j')
    (hPdot : ‖Pdot i j‖ = 1) (hP' : ‖P' i j‖ = 1) :
    ‖P' * W_I - U_I‖ ^ 2 - ‖Pdot * W_I - U_I‖ ^ 2 = 2 *
      ((star (Pdot i j) * ptlPsi Pdot U_I W_I i j).re -
        (star (P' i j) * ptlPsi Pdot U_I W_I i j).re) := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    show (∑ m ∈ Finset.univ.erase i, ∑ k : Fin K, Complex.normSq ((P' * W_I - U_I) m k)) =
      ∑ m ∈ Finset.univ.erase i, ∑ k : Fin K, Complex.normSq ((Pdot * W_I - U_I) m k) from
      Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun k _ ↦ by
        congr 1; simp only [Matrix.sub_apply, Matrix.mul_apply]; congr 1
        exact Finset.sum_congr rfl fun j' _ ↦
          congrArg (· * W_I j' k) (hoff m j' fun h ↦ Finset.ne_of_mem_erase hm (Prod.mk.inj h).1),
    add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  let c : Fin K → ℂ := fun k ↦ (∑ j' ∈ Finset.univ.erase j, Pdot i j' * W_I j' k) - U_I i k
  have hsplit (Q : Matrix (Fin M) (Fin M_RF) ℂ) (hQ : ∀ j' ≠ j, Q i j' = Pdot i j') (k : Fin K) :
      (Q * W_I - U_I) i k = c k + Q i j * W_I j k := by
    simp only [c, Matrix.sub_apply, Matrix.mul_apply]; rw [← Finset.add_sum_erase _ _
      (Finset.mem_univ j), Finset.sum_congr rfl fun j' hj' ↦ by
        rw [hQ j' (Finset.ne_of_mem_erase hj')]]; ring
  have hsqPdot : Complex.normSq (Pdot i j) = 1 := by rw [Complex.normSq_eq_norm_sq, hPdot, one_pow]
  have hsqP' : Complex.normSq (P' i j) = 1 := by rw [Complex.normSq_eq_norm_sq, hP', one_pow]
  have hterm (k : Fin K) : Complex.normSq ((P' * W_I - U_I) i k) -
      Complex.normSq ((Pdot * W_I - U_I) i k) = 2 * ((star (P' i j) * (c k * star (W_I j k))).re -
        (star (Pdot i j) * (c k * star (W_I j k))).re) := by
    rw [hsplit P' (fun j' hj' ↦ hoff i j' fun h ↦ hj' (Prod.mk.inj h).2) k,
      hsplit Pdot (fun _ _ ↦ rfl) k, Complex.normSq_add, Complex.normSq_add, Complex.normSq_mul,
      Complex.normSq_mul, hsqP', hsqPdot]
    simp only [Complex.star_def, map_mul, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]; ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Complex.re_sum, ← Finset.mul_sum]
  have hc_sum : (∑ k : Fin K, c k * star (W_I j k)) = -ptlPsi Pdot U_I W_I i j := by
    simp_rw [show ∀ k, c k = (Pdot * W_I) i k - Pdot i j * W_I j k - U_I i k from fun k ↦ by
        have hk := hsplit Pdot (fun _ _ ↦ rfl) k; rw [Matrix.sub_apply] at hk
        linear_combination -hk, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [show (∑ k : Fin K, (Pdot * W_I) i k * star (W_I j k)) = (Pdot * ptlMatY W_I) i j by
          rw [ptlMatY, ← Matrix.mul_assoc, Matrix.mul_apply]; rfl,
        show (∑ k : Fin K, W_I j k * star (W_I j k)) = ptlMatY W_I j j by
          rw [ptlMatY, Matrix.mul_apply]; rfl,
        show (∑ k : Fin K, U_I i k * star (W_I j k)) = ptlMatZ U_I W_I i j by
          rw [ptlMatZ, Matrix.mul_apply]; rfl, ptlPsi]; ring
  rw [hc_sum, mul_neg, mul_neg, Complex.neg_re, Complex.neg_re]; ring
private lemma norm_ptlAnalogEntryUpdate {Pdot : Matrix (Fin M) (Fin M_RF) ℂ}
    (U_I : Matrix (Fin M) (Fin K) ℂ) (W_I : Matrix (Fin M_RF) (Fin K) ℂ) {i : Fin M} {j : Fin M_RF}
    (hPdot : ‖Pdot i j‖ = 1) : ‖ptlAnalogEntryUpdate Pdot U_I W_I i j‖ = 1 := by
  rw [ptlAnalogEntryUpdate]; split_ifs with hψ <;> simp_all
@[simp] lemma ptlAnalogStep_apply_same (Pdot : Matrix (Fin M) (Fin M_RF) ℂ)
    (U_I : Matrix (Fin M) (Fin K) ℂ) (W_I : Matrix (Fin M_RF) (Fin K) ℂ)
    (i : Fin M) (j : Fin M_RF) :
    ptlAnalogStep Pdot U_I W_I i j i j = ptlAnalogEntryUpdate Pdot U_I W_I i j := by
  rw [ptlAnalogStep, Matrix.of_apply, Function.update_self]
lemma ptlAnalogStep_apply_of_ne (Pdot : Matrix (Fin M) (Fin M_RF) ℂ)
    (U_I : Matrix (Fin M) (Fin K) ℂ) (W_I : Matrix (Fin M_RF) (Fin K) ℂ) {i i' : Fin M}
    {j j' : Fin M_RF} (hne : (i', j') ≠ (i, j)) :
    ptlAnalogStep Pdot U_I W_I i j i' j' = Pdot i' j' := by
  rw [ptlAnalogStep, Matrix.of_apply, Function.update_of_ne hne]
/-- `ptlAnalogStep` preserves `IsUnitModulus`. -/
theorem isUnitModulus_ptlAnalogStep {Pdot : Matrix (Fin M) (Fin M_RF) ℂ}
    (hPdot : IsUnitModulus Pdot) (U_I : Matrix (Fin M) (Fin K) ℂ)
    (W_I : Matrix (Fin M_RF) (Fin K) ℂ) (i : Fin M) (j : Fin M_RF) :
    IsUnitModulus (ptlAnalogStep Pdot U_I W_I i j) := by
  rw [isUnitModulus_iff] at hPdot ⊢; intro i' j'; by_cases h : (i', j') = (i, j)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    rw [ptlAnalogStep_apply_same]; exact norm_ptlAnalogEntryUpdate U_I W_I (hPdot i' j')
  · rw [ptlAnalogStep_apply_of_ne Pdot U_I W_I h]; exact hPdot i' j'
/-- Global single-entry optimality of `ptlAnalogStep` over unit-modulus updates at `(i, j)`. -/
theorem frobenius_norm_sq_ptlAnalogStep_le {Pdot P' : Matrix (Fin M) (Fin M_RF) ℂ}
    (U_I : Matrix (Fin M) (Fin K) ℂ) (W_I : Matrix (Fin M_RF) (Fin K) ℂ) (i : Fin M) (j : Fin M_RF)
    (hoff : ∀ (i' : Fin M) (j' : Fin M_RF), (i', j') ≠ (i, j) → P' i' j' = Pdot i' j')
    (hPdot : ‖Pdot i j‖ = 1) (hP' : ‖P' i j‖ = 1) :
    ‖ptlAnalogStep Pdot U_I W_I i j * W_I - U_I‖ ^ 2 ≤ ‖P' * W_I - U_I‖ ^ 2 := by
  have h1 := frobenius_norm_sq_sub_single_entry U_I W_I i j
    (fun i' j' hne ↦ ptlAnalogStep_apply_of_ne Pdot U_I W_I hne) hPdot
    (by rw [ptlAnalogStep_apply_same]; exact norm_ptlAnalogEntryUpdate U_I W_I hPdot)
  have h2 := frobenius_norm_sq_sub_single_entry U_I W_I i j hoff hPdot hP'
  have hre : (star (ptlAnalogEntryUpdate Pdot U_I W_I i j) * ptlPsi Pdot U_I W_I i j).re =
      ‖ptlPsi Pdot U_I W_I i j‖ := by
    rw [ptlAnalogEntryUpdate]; set ψ := ptlPsi Pdot U_I W_I i j; split_ifs with hψ
    · simp [hψ]
    · rw [show star (ψ / (‖ψ‖ : ℂ)) * ψ = (‖ψ‖ : ℂ) by
        rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul',
          ← Complex.ofReal_pow, ← Complex.ofReal_div, sq,
          mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hψ)], Complex.ofReal_re]
  rw [ptlAnalogStep_apply_same, hre] at h1
  have hcs : (star (P' i j) * ptlPsi Pdot U_I W_I i j).re ≤ ‖ptlPsi Pdot U_I W_I i j‖ :=
    (Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_star, hP', one_mul]); linarith
private lemma foldl_inv_le {α β : Type*} (xs : List β) (s : α → β → α) (I : α → Prop) (f : α → ℝ)
    (hs : ∀ a b, I a → I (s a b) ∧ f (s a b) ≤ f a) (a : α) (ha : I a) :
    I (xs.foldl s a) ∧ f (xs.foldl s a) ≤ f a := by
  induction xs generalizing a with
  | nil => exact ⟨ha, le_rfl⟩
  | cons b xs ih => exact ⟨(ih _ (hs a b ha).1).1, (ih _ (hs a b ha).1).2.trans (hs a b ha).2⟩
private lemma isUnitModulus_and_frobenius_le_ptlAnalogSweep {Pdot : Matrix (Fin M) (Fin M_RF) ℂ}
    (hPdot : IsUnitModulus Pdot) (U_I : Matrix (Fin M) (Fin K) ℂ)
    (W_I : Matrix (Fin M_RF) (Fin K) ℂ) : IsUnitModulus (ptlAnalogSweep Pdot U_I W_I) ∧
      ‖ptlAnalogSweep Pdot U_I W_I * W_I - U_I‖ ^ 2 ≤ ‖Pdot * W_I - U_I‖ ^ 2 :=
  foldl_inv_le (List.finRange M) _ IsUnitModulus (fun P ↦ ‖P * W_I - U_I‖ ^ 2)
    (fun P i hP ↦ foldl_inv_le (List.finRange M_RF) _ IsUnitModulus (fun P' ↦ ‖P' * W_I - U_I‖ ^ 2)
      (fun _ j hP' ↦ ⟨isUnitModulus_ptlAnalogStep hP' U_I W_I i j,
        frobenius_norm_sq_ptlAnalogStep_le U_I W_I i j (fun _ _ _ ↦ rfl)
          (isUnitModulus_iff.mp hP' i j) (isUnitModulus_iff.mp hP' i j)⟩) P hP) Pdot hPdot
/-- `ptlAnalogSweep` preserves `IsUnitModulus`. -/
theorem isUnitModulus_ptlAnalogSweep {Pdot : Matrix (Fin M) (Fin M_RF) ℂ}
    (hPdot : IsUnitModulus Pdot) (U_I : Matrix (Fin M) (Fin K) ℂ)
    (W_I : Matrix (Fin M_RF) (Fin K) ℂ) : IsUnitModulus (ptlAnalogSweep Pdot U_I W_I) :=
  (isUnitModulus_and_frobenius_le_ptlAnalogSweep hPdot U_I W_I).1
/-- Monotonic descent of `ptlObjective` under the full element-wise analog BCD sweep. -/
theorem ptlObjective_ptlAnalogSweep_le {ϱ : ℝ} (hϱ : 0 < ϱ) {Pdot : Matrix (Fin M) (Fin M_RF) ℂ}
    (hPdot : IsUnitModulus Pdot) (U_I : Matrix (Fin M) (Fin K) ℂ)
    (W_I : Matrix (Fin M_RF) (Fin K) ℂ) :
    ptlObjective ϱ (ptlAnalogSweep Pdot U_I W_I) W_I U_I ≤ ptlObjective ϱ Pdot W_I U_I := by
  rw [ptlObjective_def, ptlObjective_def]; linarith [mul_le_mul_of_nonneg_left
    (isUnitModulus_and_frobenius_le_ptlAnalogSweep hPdot U_I W_I).2
    (show 0 ≤ 1 / (2 * ϱ) by positivity)]
/-- Genuine `Fin 2` counterexample where `ptlMatZ U_I W_I j j` at `(0, 1)` raises `0` to `4`. -/
theorem eq_41_literal_index_counterexample :
    let W_I : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Pdot : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
    let U_I : Matrix (Fin 2) (Fin 2) ℂ := Pdot
    let ψ_lit : ℂ := ptlMatZ U_I W_I 1 1 - (Pdot * ptlMatY W_I) 0 1 + Pdot 0 1 * ptlMatY W_I 1 1
    let P_bad : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
      Function.update (fun p : Fin 2 × Fin 2 ↦ Pdot p.1 p.2) (0, 1) (ψ_lit / (‖ψ_lit‖ : ℂ)) (i, j)
    IsUnitModulus Pdot ∧ IsUnitModulus P_bad ∧ ‖Pdot * W_I - U_I‖ ^ 2 = 0 ∧
      ‖P_bad * W_I - U_I‖ ^ 2 = 4 ∧
      ∀ ϱ : ℝ, 0 < ϱ → ptlObjective ϱ Pdot W_I U_I < ptlObjective ϱ P_bad W_I U_I := by
  intro W_I Pdot U_I ψ_lit P_bad; have hdiv : ψ_lit / (‖ψ_lit‖ : ℂ) = -1 := by
    rw [show ψ_lit = -1 by simp [ψ_lit, W_I, U_I, ptlMatY, ptlMatZ, Pdot]]; simp
  have hres4 : ‖P_bad * W_I - U_I‖ ^ 2 = 4 := by rw [Matrix.frobenius_norm_sq_eq_sum_normSq]; simp [
    Fin.sum_univ_two, P_bad, Function.update_apply, Pdot, W_I, U_I, hdiv]; norm_num
  refine ⟨by rw [isUnitModulus_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp [Pdot],
    by rw [isUnitModulus_iff]; intro i j
       fin_cases i <;> fin_cases j <;> simp [P_bad, Function.update_apply, Pdot, hdiv],
    by simp [W_I, U_I], hres4, fun ϱ hϱ ↦ ?_⟩
  rw [ptlObjective_def, ptlObjective_def, show ‖Pdot * W_I - U_I‖ ^ 2 = 0 by simp [W_I, U_I], hres4]
  linarith [show 0 < (1 / (2 * ϱ)) * 4 by positivity]
end AnalogBCD

/-! ### Section IV-A.4: Outer Penalty Schedule and Full PTL Inner-Iteration Descent Chain -/
section OuterPenaltyAndDescent
/-- Geometric outer-layer penalty sequence $\varrho_n = \varrho_0 / (c')^n$. -/
noncomputable def ptlPenaltySeq (ϱ₀ c' : ℝ) (n : ℕ) : ℝ := ϱ₀ / c' ^ n
@[simp] lemma ptlPenaltySeq_zero (ϱ₀ c' : ℝ) : ptlPenaltySeq ϱ₀ c' 0 = ϱ₀ := by simp [ptlPenaltySeq]
/-- Every outer penalty factor `ptlPenaltySeq ϱ₀ c' n` is strictly positive for `ϱ₀ > 0, c' > 1`. -/
theorem ptlPenaltySeq_pos {ϱ₀ c' : ℝ} (hϱ₀ : 0 < ϱ₀) (hc' : 1 < c') (n : ℕ) :
    0 < ptlPenaltySeq ϱ₀ c' n := by
  rw [ptlPenaltySeq]; have : 0 < c' := zero_lt_one.trans hc'; positivity
/-- `ptlPenaltySeq ϱ₀ c'` is strictly decreasing when `ϱ₀ > 0` and `c' > 1`. -/
theorem ptlPenaltySeq_strictAnti {ϱ₀ c' : ℝ} (hϱ₀ : 0 < ϱ₀) (hc' : 1 < c') :
    StrictAnti (ptlPenaltySeq ϱ₀ c') := fun m _ hmn ↦
  div_lt_div_of_pos_left hϱ₀ (pow_pos (zero_lt_one.trans hc') m) (pow_lt_pow_right₀ hc' hmn)
/-- `ptlPenaltySeq ϱ₀ c'` converges to `0` as the outer iteration index tends to infinity. -/
theorem tendsto_ptlPenaltySeq_atTop_zero (ϱ₀ : ℝ) {c' : ℝ} (hc' : 1 < c') :
    Filter.Tendsto (ptlPenaltySeq ϱ₀ c') Filter.atTop (nhds 0) := by
  rw [show ptlPenaltySeq ϱ₀ c' = fun n : ℕ ↦ ϱ₀ * (c'⁻¹) ^ n from
      funext fun n ↦ by rw [ptlPenaltySeq, div_eq_mul_inv, inv_pow], ← mul_zero ϱ₀]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (zero_le_one.trans hc'.le))
    (inv_lt_one_of_one_lt₀ hc')).const_mul ϱ₀
variable {M M_RF K L : ℕ}
/-- Sublevel-set coupling bound `‖P * W_I - U_I‖ ^ 2 ≤ 2 * ϱ * B` when `ptlObjective ≤ B`. -/
theorem frobenius_norm_sq_sub_le_of_ptlObjective_le {ϱ B : ℝ} (hϱ : 0 < ϱ)
    {P : Matrix (Fin M) (Fin M_RF) ℂ} {W_I : Matrix (Fin M_RF) (Fin K) ℂ}
    {U_I : Matrix (Fin M) (Fin K) ℂ} (hB : ptlObjective ϱ P W_I U_I ≤ B) :
    ‖P * W_I - U_I‖ ^ 2 ≤ 2 * ϱ * B := by
  rw [ptlObjective_def, one_div_mul_eq_div] at hB
  exact (div_le_iff₀' (by positivity)).mp (by linarith [sq_nonneg ‖U_I‖])
/-- Full three-step inner-layer PTL descent chain across `(U_I)`, `(W_I)`, and `(P)` updates. -/
theorem ptl_inner_iteration_descent {hID : Fin K → Fin M → ℂ} {hEH : Fin L → Fin M → ℂ}
    {σSq η ϱ : ℝ} {Cbar : Fin K → ℝ} {Qbar : Fin L → ℝ} {P_prev : Matrix (Fin M) (Fin M_RF) ℂ}
    {W_prev : Matrix (Fin M_RF) (Fin K) ℂ} {U_prev U_next : Matrix (Fin M) (Fin K) ℂ}
    {p_prev p_next : Fin K → Fin K → ℂ} {q_prev q_next : Fin L → Fin K → ℂ} (hϱ : 0 < ϱ)
    (hc : ∀ k : Fin K, 0 < Cbar k) (hUnit : IsUnitModulus P_prev)
    (hGram : IsUnit (P_prevᴴ * P_prev))
    (hPrev : IsFeasibleP31 hID hEH σSq η Cbar Qbar U_prev p_prev q_prev)
    (hSCA : IsOptimalP32 hID hEH σSq η ϱ Cbar Qbar P_prev W_prev p_prev q_prev
      U_next p_next q_next) :
    let W_next := ptlDigitalUpdate P_prev U_next; let P_next := ptlAnalogSweep P_prev U_next W_next
    IsFeasibleP31 hID hEH σSq η Cbar Qbar U_next p_next q_next ∧ IsUnitModulus P_next ∧
      0 ≤ ptlObjective ϱ P_next W_next U_next ∧
      ptlObjective ϱ P_next W_next U_next ≤ ptlObjective ϱ P_prev W_next U_next ∧
      ptlObjective ϱ P_prev W_next U_next ≤ ptlObjective ϱ P_prev W_prev U_next ∧
      ptlObjective ϱ P_prev W_prev U_next ≤ ptlObjective ϱ P_prev W_prev U_prev := by
  intro W_next P_next; obtain ⟨hFeasNext, hStepA⟩ := sca_step_descent hc hPrev hSCA
  exact ⟨hFeasNext, isUnitModulus_ptlAnalogSweep hUnit U_next W_next,
    ptlObjective_nonneg hϱ P_next W_next U_next,
    ptlObjective_ptlAnalogSweep_le hϱ hUnit U_next W_next,
    ptlObjective_ptlDigitalUpdate_le hϱ hGram W_prev U_next, hStepA⟩
end OuterPenaltyAndDescent

/-! ### Section IV-B: Low-Complexity Two-Stage Hybrid Beamforming Design -/
section TwoStageDesign
variable {K L : ℕ}
/-- Composite energy-harvester LoS steering vector sum across all `L` harvesters. -/
noncomputable def ehCompositeVec (M : ℕ) (d f c : ℝ) (rEH θEH : Fin L → ℝ) : Fin M → ℂ :=
  ∑ l : Fin L, arrayResponse M d f c (rEH l) (θEH l)
@[simp, grind =] lemma ehCompositeVec_apply (M : ℕ) (d f c : ℝ) (rEH θEH : Fin L → ℝ) (m : Fin M) :
    ehCompositeVec M d f c rEH θEH m = ∑ l : Fin L, arrayResponse M d f c (rEH l) (θEH l) m := by
  simp [ehCompositeVec]
/-- Low-complexity two-stage analog precoder aligned with user LoS and composite EH vectors. -/
noncomputable def twoStageAnalogPrecoder (M M_RF : ℕ) (d f c : ℝ) (rID θID : Fin K → ℝ)
    (rEH θEH : Fin L → ℝ) : Matrix (Fin M) (Fin M_RF) ℂ := Matrix.of fun m j ↦
  if hjK : j.1 < K then arrayResponse M d f c (rID ⟨j.1, hjK⟩) (θID ⟨j.1, hjK⟩) m
  else if hjKL : j.1 < K + L then
    arrayResponse M d f c (rEH ⟨j.1 - K, by omega⟩) (θEH ⟨j.1 - K, by omega⟩) m
  else if ehCompositeVec M d f c rEH θEH m = 0 then 1
  else ehCompositeVec M d f c rEH θEH m / (‖ehCompositeVec M d f c rEH θEH m‖ : ℂ)
/-- `twoStageAnalogPrecoder` satisfies the entrywise unit-modulus constraint. -/
theorem isUnitModulus_twoStageAnalogPrecoder (M M_RF : ℕ) (d f c : ℝ) (rID θID : Fin K → ℝ)
    (rEH θEH : Fin L → ℝ) :
    IsUnitModulus (twoStageAnalogPrecoder M M_RF d f c rID θID rEH θEH) := by
  rw [isUnitModulus_iff]; intro m j; rw [twoStageAnalogPrecoder, Matrix.of_apply]
  split_ifs with h1 h2 h0 <;> simp_all [norm_arrayResponse_apply]
/-- Array-gain upper bound `‖star (arrayResponse ...) ⬝ᵥ col‖ ≤ M` on unit-modulus `col`. -/
theorem norm_dotProduct_arrayResponse_le {M : ℕ} (d f c r θ : ℝ) {col : Fin M → ℂ}
    (hcol : ∀ m : Fin M, ‖col m‖ = 1) : ‖star (arrayResponse M d f c r θ) ⬝ᵥ col‖ ≤ (M : ℝ) := by
  rw [dotProduct]; exact (norm_sum_le _ _).trans_eq (by rw [Finset.sum_congr rfl fun m _ ↦ by
    rw [Pi.star_apply, norm_mul, norm_star, norm_arrayResponse_apply, hcol m, one_mul]]; simp)
/-- Maximum LoS array gain `M` is attained on columns `j.1 < K + L` of `twoStageAnalogPrecoder`. -/
theorem norm_dotProduct_twoStageAnalogPrecoder_lt {M M_RF : ℕ} (d f c : ℝ) (rID θID : Fin K → ℝ)
    (rEH θEH : Fin L → ℝ) (j : Fin M_RF) (hj : j.1 < K + L) :
    let col := fun m ↦ twoStageAnalogPrecoder M M_RF d f c rID θID rEH θEH m j
    if hjK : j.1 < K then
      ‖star (arrayResponse M d f c (rID ⟨j.1, hjK⟩) (θID ⟨j.1, hjK⟩)) ⬝ᵥ col‖ = (M : ℝ)
    else
      ‖star (arrayResponse M d f c (rEH ⟨j.1 - K, by omega⟩) (θEH ⟨j.1 - K, by omega⟩)) ⬝ᵥ col‖ =
        (M : ℝ) := by
  have hself (r θ : ℝ) :
      star (arrayResponse M d f c r θ) ⬝ᵥ arrayResponse M d f c r θ = (M : ℂ) := by
    rw [dotProduct, show (∑ m : Fin M, (star (arrayResponse M d f c r θ)) m *
        arrayResponse M d f c r θ m) = ∑ _m : Fin M, (1 : ℂ) from Finset.sum_congr rfl fun m _ ↦ by
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        norm_arrayResponse_apply, one_pow, Complex.ofReal_one]]; simp
  intro col; split_ifs with hjK
  · rw [show col = arrayResponse M d f c (rID ⟨j.1, hjK⟩) (θID ⟨j.1, hjK⟩) by
      ext m; simp [col, twoStageAnalogPrecoder, hjK], hself, Complex.norm_natCast]
  · rw [show col = arrayResponse M d f c (rEH ⟨j.1 - K, by omega⟩) (θEH ⟨j.1 - K, by omega⟩) by
      ext m; simp [col, twoStageAnalogPrecoder, hjK, hj], hself, Complex.norm_natCast]
/-- Universal real composite-EH array-gain upper bound `(star c ⬝ᵥ col).re ≤ ∑ m, ‖c m‖`. -/
theorem re_dotProduct_ehCompositeVec_le {M : ℕ} (d f c : ℝ) (rEH θEH : Fin L → ℝ)
    {col : Fin M → ℂ} (hcol : ∀ m : Fin M, ‖col m‖ = 1) :
    (star (ehCompositeVec M d f c rEH θEH) ⬝ᵥ col).re ≤
      ∑ m : Fin M, ‖ehCompositeVec M d f c rEH θEH m‖ := by
  rw [dotProduct, Complex.re_sum]; exact Finset.sum_le_sum fun m _ ↦ (Complex.re_le_norm _).trans_eq
    (by rw [Pi.star_apply, norm_mul, norm_star, hcol m, mul_one])
/-- Columns `j.1 ≥ K + L` of `twoStageAnalogPrecoder` attain `∑ m, ‖ehCompositeVec ... m‖`. -/
theorem re_dotProduct_ehCompositeVec_twoStageAnalogPrecoder {M M_RF : ℕ} (d f c : ℝ)
    (rID θID : Fin K → ℝ) (rEH θEH : Fin L → ℝ) (j : Fin M_RF) (hj : K + L ≤ j.1) :
    (star (ehCompositeVec M d f c rEH θEH) ⬝ᵥ
      fun m ↦ twoStageAnalogPrecoder M M_RF d f c rID θID rEH θEH m j).re =
      ∑ m : Fin M, ‖ehCompositeVec M d f c rEH θEH m‖ := by
  have ⟨hjK, hjKL⟩ : ¬ j.1 < K ∧ ¬ j.1 < K + L := by omega
  rw [dotProduct, Complex.re_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [twoStageAnalogPrecoder, Matrix.of_apply, Pi.star_apply]; simp only [hjK, hjKL, ↓reduceDIte]
  set cm := ehCompositeVec M d f c rEH θEH m; split_ifs with h0
  · simp [h0]
  · rw [show star cm * (cm / (‖cm‖ : ℂ)) = (‖cm‖ : ℂ) by
      rw [mul_div_assoc', Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        ← Complex.ofReal_div, sq, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr h0)],
      Complex.ofReal_re]
end TwoStageDesign
end Papers.arxiv_2305_03775
