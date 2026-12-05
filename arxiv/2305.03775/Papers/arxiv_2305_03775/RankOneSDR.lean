module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhang, Yuanwei Liu, Zhaolin Wang,
   Xidong Mu, Jian Chen, "Simultaneous Wireless Information and Power Transfer in Near-Field
   Communications", arXiv:2305.03775 (v1), https://arxiv.org/abs/2305.03775. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03775.Defs
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Rank-One Semidefinite Relaxation Equivalence and Energy-Beam Folding

Problem reformulations, Cauchy–Schwarz rank-one projection recovery, and dedicated-energy-beam
absorption for fixed-analog-precoder near-field SWIPT optimization:
1. Quadratic-to-trace identities, rate-to-SINR-margin and harvested-power equivalences, rank-one
   Gram lifting and converse factorization `(P1.1) ↔ (P1.2)`, and joint `(P1)` reduction.
2. Closed-form rank-one information beamforming `prop1Vec`, `prop1Mat`, and residual energy
   covariance `prop1EnergyMat`, proving SDR tightness of `(P1.2)` and Gram beam synthesis.
3. Convex-combination folding `prop2Mat` of dedicated energy covariance into information
   covariances and equivalence between `(P1.3)` and the `V = 0` slice of rank-relaxed `(P1.2)`.

## Main declarations

- `Papers.arxiv_2305_03775.{effVec_dotProduct_eq,hermTraceInner_effMat_vecMulVec}`
- `Papers.arxiv_2305_03775.{hermTraceInner_analogGram_vecMulVec,objP12_vecMulVec_eq_txPower}`
- `Papers.arxiv_2305_03775.{achievableRate_ge_iff_qosMargin,harvestedPower_ge_iff_ehPower}`
- `Papers.arxiv_2305_03775.{isFeasibleP11_iff_isFeasibleP12_vecMulVec}`
- `Papers.arxiv_2305_03775.{exists_isFeasibleP11_of_isFeasibleP12}`
- `Papers.arxiv_2305_03775.{isOptimalP11_iff_isOptimalP12_vecMulVec}`
- `Papers.arxiv_2305_03775.{exists_isOptimalP11_of_isOptimalP12}`
- `Papers.arxiv_2305_03775.{isOptimalP1_zero_of_forall_unitModulus}`
- `Papers.arxiv_2305_03775.{prop1Vec,prop1Mat,prop1EnergyMat,appendixA_eq_A3_counterexample}`
- `Papers.arxiv_2305_03775.{proposition_one,isOptimalP12_iff_isOptimalP12Relaxed_and_rank}`
- `Papers.arxiv_2305_03775.{proposition_one_energy_decomposition}`
- `Papers.arxiv_2305_03775.{isFeasibleP13_iff_isFeasibleP12Relaxed_zero,prop2Mat}`
- `Papers.arxiv_2305_03775.{proposition_two,proposition_two_of_isOptimalP12}`
- `Papers.arxiv_2305_03775.{isOptimalP12Relaxed_zero_of_isOptimalP13}`

## Source correspondence

Corresponds to `NF_SWIPT.tex` (`arXiv:2305.03775v1`):
- Section III-A & III-B (`L365–393`): fixed-analog reduction (`L365–368`), `(P1.1)`
  `\label{13a}`–`\label{13c}`, and matrix problem `(P1.2)` `\label{14a}`–`\label{14e}`.
- Proposition 1 (`\label{Proposition_1}`, `L394–417`), Remark 1 (`\label{Remark_1}`, `L421–423`),
  and Appendix A (`L1114–1170`, `\label{15}`–`\label{16}`, `\label{A-1a}`–`\label{A-7}`).
- Proposition 2 (`\label{Proposition_2}`, `L440–453`) and Appendix B (`L1172–1197`,
  `\label{B-1}`–`\label{B-3}`).

## Formalization Notes

In Appendix A, display `(A-3)` (`\label{A-3}`, `NF_SWIPT.tex:1137–1141`) shadows the outer user
index `k` as the summation index in `\hat{V}` and claims `\mathrm{Tr}(\bar{\mathbf{H}}_{\mathrm{ID},
k} \hat{\mathbf{V}}) = \mathrm{Tr}(\bar{\mathbf{H}}_{\mathrm{ID},k} \mathbf{V}^*)`. Because `(A-2)`
applies only to user `i`'s own channel, this isolated equality fails for `K \ge 2` (witnessed by
`appendixA_eq_A3_counterexample`), whereas the `i \ne k` terms cancel in `(A-4)`
(`sum_erase_prop1Mat_add_prop1EnergyMat`), so Proposition 1 holds without modification.
-/

public section
open scoped ComplexConjugate ComplexOrder Matrix
namespace Papers.arxiv_2305_03775

/-! ### Section III-A & III-B: Quadratic-Trace Bridges and `(P1.1) ↔ (P1.2)` Equivalence -/

section ProblemEquivalences
variable {M M_RF K L Lbar : ℕ} {hID : Fin K → Fin M → ℂ} {hEH : Fin L → Fin M → ℂ}
  {σSq η : ℝ} {Cbar : Fin K → ℝ} {Qbar : Fin L → ℝ} {P : Matrix (Fin M) (Fin M_RF) ℂ}
  {W : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ} {V : Matrix (Fin M_RF) (Fin M_RF) ℂ}
  {w : Fin K → Fin M_RF → ℂ} {v : Fin Lbar → Fin M_RF → ℂ}

/-- Adjointness $\bar{\mathbf{h}}^H \mathbf{u} = \mathbf{h}^H \mathbf{P} \mathbf{u}$ between
`effVec P h` and the analog precoder `P`. -/
theorem effVec_dotProduct_eq (P : Matrix (Fin M) (Fin M_RF) ℂ) (h : Fin M → ℂ)
    (u : Fin M_RF → ℂ) : star (effVec P h) ⬝ᵥ u = star h ⬝ᵥ (P *ᵥ u) := by
  rw [effVec_def, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]

/-- Effective squared link gain is always nonnegative. -/
theorem linkGainSq_nonneg (h : Fin M → ℂ) (P : Matrix (Fin M) (Fin M_RF) ℂ) (u : Fin M_RF → ℂ) :
    0 ≤ linkGainSq h P u := by rw [linkGainSq_def]; exact Complex.normSq_nonneg _

/-- Trace pairing of `effMat P h` against $\mathbf{u} \mathbf{u}^H$ equals `linkGainSq h P u`. -/
theorem hermTraceInner_effMat_vecMulVec (P : Matrix (Fin M) (Fin M_RF) ℂ) (h : Fin M → ℂ)
    (u : Fin M_RF → ℂ) :
    Matrix.hermTraceInner (effMat P h) (Matrix.vecMulVec u (star u)) = linkGainSq h P u := by
  rw [Matrix.hermTraceInner_vecMulVec_self_star, effMat_def, linkGainSq_def,
    ← effVec_dotProduct_eq P h u]
  set z : ℂ := star (effVec P h) ⬝ᵥ u
  have hz : star u ⬝ᵥ (Matrix.vecMulVec (effVec P h) (star (effVec P h)) *ᵥ u) = star z * z := by
    simp only [z, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, star_sum,
      star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hz, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

/-- Trace pairing of `analogGram P` against $\mathbf{u} \mathbf{u}^H$ equals `beamPower P u`. -/
theorem hermTraceInner_analogGram_vecMulVec (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (u : Fin M_RF → ℂ) :
    Matrix.hermTraceInner (analogGram P) (Matrix.vecMulVec u (star u)) = beamPower P u := by
  rw [Matrix.hermTraceInner_vecMulVec_self_star, analogGram_def, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, beamPower_def, EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Lifting digital beamformers `(w, v)` to rank-one outer products preserves transmit power. -/
theorem objP12_vecMulVec_eq_txPower (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (w : Fin K → Fin M_RF → ℂ) (v : Fin Lbar → Fin M_RF → ℂ) :
    objP12 P (fun k ↦ Matrix.vecMulVec (w k) (star (w k)))
      (∑ l : Fin Lbar, Matrix.vecMulVec (v l) (star (v l))) = txPower P w v := by
  rw [objP12_def, txPower_def, Matrix.hermTraceInner_sum_right]
  simp only [hermTraceInner_analogGram_vecMulVec]

/-- Equivalence between $C_k \ge \bar{C}_k$ and $\sigma^2 \le \mathrm{qosMarginP12}$ when
`0 < σSq` and `0 < Cbar k`. -/
theorem achievableRate_ge_iff_qosMargin (hID : Fin K → Fin M → ℂ) (Cbar : Fin K → ℝ)
    (P : Matrix (Fin M) (Fin M_RF) ℂ) (w : Fin K → Fin M_RF → ℂ) (v : Fin Lbar → Fin M_RF → ℂ)
    {σSq : ℝ} {k : Fin K} (hσ : 0 < σSq) (hC : 0 < Cbar k) :
    Cbar k ≤ achievableRate hID P w v σSq k ↔
      σSq ≤ qosMarginP12 hID Cbar P (fun i ↦ Matrix.vecMulVec (w i) (star (w i)))
        (∑ l : Fin Lbar, Matrix.vecMulVec (v l) (star (v l))) k := by
  rw [achievableRate_def, sinrID_def, qosMarginP12_def, Matrix.hermTraceInner_sum_right]
  simp only [hermTraceInner_effMat_vecMulVec]
  set I : ℝ := (∑ i ∈ Finset.univ.erase k, linkGainSq (hID k) P (w i)) +
    ∑ l : Fin Lbar, linkGainSq (hID k) P (v l)
  have hI : 0 ≤ I := add_nonneg (Finset.sum_nonneg fun _ _ ↦ linkGainSq_nonneg _ _ _)
    (Finset.sum_nonneg fun _ _ ↦ linkGainSq_nonneg _ _ _)
  have hD : 0 < I + σSq := by linarith
  have h1 : 0 < 1 + linkGainSq (hID k) P (w k) / (I + σSq) :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (linkGainSq_nonneg _ _ _) hD.le)
  rw [Real.le_logb_iff_rpow_le (by norm_num) h1, ← sub_le_iff_le_add', ← sinrThresh_def,
    le_div_iff₀ hD, mul_comm, ← le_div_iff₀ (sinrThresh_pos hC)]
  dsimp [I]; constructor <;> intro h <;> linarith

/-- Equivalence between $Q_l \ge \bar{Q}_l$ and $\bar{Q}_l / \eta \le \mathrm{ehPowerP12}$ when
`0 < η`. -/
theorem harvestedPower_ge_iff_ehPower (hEH : Fin L → Fin M → ℂ) (Qbar : Fin L → ℝ)
    (P : Matrix (Fin M) (Fin M_RF) ℂ) (w : Fin K → Fin M_RF → ℂ) (v : Fin Lbar → Fin M_RF → ℂ)
    {η : ℝ} (hη : 0 < η) (l : Fin L) :
    Qbar l ≤ harvestedPower hEH P w v η l ↔
      Qbar l / η ≤ ehPowerP12 hEH P (fun i ↦ Matrix.vecMulVec (w i) (star (w i)))
        (∑ m : Fin Lbar, Matrix.vecMulVec (v m) (star (v m))) l := by
  rw [harvestedPower_def, ehPowerP12_def, Matrix.hermTraceInner_sum_right, div_le_iff₀' hη]
  simp only [hermTraceInner_effMat_vecMulVec]

private lemma posSemidef_sum {n ι : Type*} (s : Finset ι) (f : ι → Matrix n n ℂ)
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_sum_vecMulVec_of_posSemidef_rank_le {n : Type*} [Fintype n]
    {B : Matrix n n ℂ} {r : ℕ} (hB : B.PosSemidef) (hr : B.rank ≤ r) :
    ∃ u : Fin r → n → ℂ, B = ∑ l : Fin r, Matrix.vecMulVec (u l) (star (u l)) := by
  classical
  obtain ⟨A, rfl⟩ := hB.exists_eq_conjTranspose_mul_self_of_rank_le (m := Fin r) (by simpa using hr)
  refine ⟨fun l j ↦ star (A l j), ?_⟩
  ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply]

private lemma exists_vecMulVec_of_posSemidef_rank_le_one {n : Type*} [Fintype n]
    {B : Matrix n n ℂ} (hB : B.PosSemidef) (hr : B.rank ≤ 1) :
    ∃ u : n → ℂ, B = Matrix.vecMulVec u (star u) := by
  obtain ⟨u, rfl⟩ := exists_sum_vecMulVec_of_posSemidef_rank_le hB hr
  exact ⟨u 0, by rw [Fin.sum_univ_one]⟩

private lemma hermTraceInner_effMat_pos_of_isFeasibleP12Relaxed
    (hFeas : IsFeasibleP12Relaxed hID hEH σSq η Cbar Qbar P W V)
    (hσ : 0 < σSq) {k : Fin K} (hC : 0 < Cbar k) :
    0 < Matrix.hermTraceInner (effMat P (hID k)) (W k) := by
  obtain ⟨hW, hV, hqos, _⟩ := isFeasibleP12Relaxed_iff.mp hFeas
  have hk := hqos k; rw [qosMarginP12_def] at hk
  have hsum : 0 ≤ ∑ i ∈ Finset.univ.erase k, Matrix.hermTraceInner (effMat P (hID k)) (W i) :=
    Finset.sum_nonneg fun i _ ↦ (posSemidef_effMat P (hID k)).hermTraceInner_nonneg (hW i)
  have hv0 : 0 ≤ Matrix.hermTraceInner (effMat P (hID k)) V :=
    (posSemidef_effMat P (hID k)).hermTraceInner_nonneg hV
  exact (div_pos_iff_of_pos_right (sinrThresh_pos hC)).mp (by linarith)

/-- Exact feasibility equivalence between `(P1.1)` and `(P1.2)` under the rank-one lift. -/
theorem isFeasibleP11_iff_isFeasibleP12_vecMulVec (hσ : 0 < σSq) (hη : 0 < η)
    (hC : ∀ k : Fin K, 0 < Cbar k) :
    IsFeasibleP11 hID hEH σSq η Cbar Qbar P Lbar w v ↔
      IsFeasibleP12 hID hEH σSq η Cbar Qbar P (fun k ↦ Matrix.vecMulVec (w k) (star (w k)))
        (∑ l : Fin Lbar, Matrix.vecMulVec (v l) (star (v l))) := by
  rw [isFeasibleP11_iff, isFeasibleP12_iff, isFeasibleP12Relaxed_iff,
    forall_congr' fun k ↦ achievableRate_ge_iff_qosMargin hID Cbar P w v hσ (hC k),
    forall_congr' fun l ↦ harvestedPower_ge_iff_ehPower hEH Qbar P w v hη l]
  refine ⟨fun ⟨hq, he⟩ ↦ ?_, fun ⟨⟨_, _, hq, he⟩, _⟩ ↦ ⟨hq, he⟩⟩
  have hrel : IsFeasibleP12Relaxed hID hEH σSq η Cbar Qbar P
      (fun k ↦ Matrix.vecMulVec (w k) (star (w k)))
      (∑ l : Fin Lbar, Matrix.vecMulVec (v l) (star (v l))) :=
    isFeasibleP12Relaxed_iff.mpr ⟨fun k ↦ Matrix.posSemidef_vecMulVec_self_star (w k),
      posSemidef_sum _ _ fun l _ ↦ Matrix.posSemidef_vecMulVec_self_star (v l), hq, he⟩
  refine ⟨isFeasibleP12Relaxed_iff.mp hrel,
    fun k ↦ le_antisymm (Matrix.rank_vecMulVec_le _ _) ?_⟩
  by_contra hlt
  have hpos := hermTraceInner_effMat_pos_of_isFeasibleP12Relaxed hrel hσ (hC k)
  rw [Matrix.hermTraceInner_comm, effMat_def, Matrix.hermTraceInner_vecMulVec_self_star] at hpos
  have hmem : Matrix.vecMulVec (w k) (star (w k)) *ᵥ effVec P (hID k) ∈
      LinearMap.range (Matrix.vecMulVec (w k) (star (w k))).mulVecLin := ⟨_, rfl⟩
  rw [Submodule.finrank_eq_zero.mp (Nat.lt_one_iff.mp (not_le.mp hlt)), Submodule.mem_bot] at hmem
  simp [hmem] at hpos

/-- Converse rank-one and Gram extraction from `(P1.2)` feasibility to `(P1.1)` beamformers with
`Lbar = V.rank` and equal transmit power. -/
theorem exists_isFeasibleP11_of_isFeasibleP12 (hσ : 0 < σSq) (hη : 0 < η)
    (hC : ∀ k : Fin K, 0 < Cbar k) (hFeas : IsFeasibleP12 hID hEH σSq η Cbar Qbar P W V) :
    ∃ (w : Fin K → Fin M_RF → ℂ) (v : Fin V.rank → Fin M_RF → ℂ),
      (∀ k : Fin K, W k = Matrix.vecMulVec (w k) (star (w k))) ∧
      V = (∑ l : Fin V.rank, Matrix.vecMulVec (v l) (star (v l))) ∧
      IsFeasibleP11 hID hEH σSq η Cbar Qbar P V.rank w v ∧ txPower P w v = objP12 P W V := by
  obtain ⟨hRel, hRank⟩ := isFeasibleP12_iff.mp hFeas
  obtain ⟨hW, hV, _, _⟩ := isFeasibleP12Relaxed_iff.mp hRel
  choose w hw using fun k ↦ exists_vecMulVec_of_posSemidef_rank_le_one (hW k) (hRank k).le
  obtain ⟨v, hv⟩ := exists_sum_vecMulVec_of_posSemidef_rank_le hV le_rfl
  refine ⟨w, v, hw, hv, (isFeasibleP11_iff_isFeasibleP12_vecMulVec hσ hη hC).mpr ?_, ?_⟩
  · rwa [← funext hw, ← hv]
  · rw [← objP12_vecMulVec_eq_txPower, ← funext hw, ← hv]

/-- Global optimality equivalence between `(P1.1)` and `(P1.2)` under the rank-one lift. -/
theorem isOptimalP11_iff_isOptimalP12_vecMulVec (hσ : 0 < σSq) (hη : 0 < η)
    (hC : ∀ k : Fin K, 0 < Cbar k) :
    IsOptimalP11 hID hEH σSq η Cbar Qbar P Lbar w v ↔
      IsOptimalP12 hID hEH σSq η Cbar Qbar P (fun k ↦ Matrix.vecMulVec (w k) (star (w k)))
        (∑ l : Fin Lbar, Matrix.vecMulVec (v l) (star (v l))) := by
  rw [isOptimalP11_iff, isOptimalP12_iff, isFeasibleP11_iff_isFeasibleP12_vecMulVec hσ hη hC]
  refine and_congr_right fun _ ↦ ⟨fun hmin W' V' hFeas' ↦ ?_, fun hmin Lbar' w' v' hFeas' ↦ ?_⟩
  · obtain ⟨w', v', _, _, hP11', hpow'⟩ := exists_isFeasibleP11_of_isFeasibleP12 hσ hη hC hFeas'
    rw [objP12_vecMulVec_eq_txPower, ← hpow']; exact hmin V'.rank w' v' hP11'
  · rw [← objP12_vecMulVec_eq_txPower P w v, ← objP12_vecMulVec_eq_txPower P w' v']
    exact hmin _ _ ((isFeasibleP11_iff_isFeasibleP12_vecMulVec hσ hη hC).mp hFeas')

/-- Any globally optimal pair `(W, V)` of `(P1.2)` factors into `(P1.1)`-optimal beamformers
`(w, v)` with `Lbar = V.rank` and identical transmit power. -/
theorem exists_isOptimalP11_of_isOptimalP12 (hσ : 0 < σSq) (hη : 0 < η)
    (hC : ∀ k : Fin K, 0 < Cbar k) (hOpt : IsOptimalP12 hID hEH σSq η Cbar Qbar P W V) :
    ∃ (w : Fin K → Fin M_RF → ℂ) (v : Fin V.rank → Fin M_RF → ℂ),
      (∀ k : Fin K, W k = Matrix.vecMulVec (w k) (star (w k))) ∧
      V = (∑ l : Fin V.rank, Matrix.vecMulVec (v l) (star (v l))) ∧
      IsOptimalP11 hID hEH σSq η Cbar Qbar P V.rank w v ∧ txPower P w v = objP12 P W V := by
  obtain ⟨w, v, hw, hv, _, hpow⟩ :=
    exists_isFeasibleP11_of_isFeasibleP12 hσ hη hC (isOptimalP12_iff.mp hOpt).1
  refine ⟨w, v, hw, hv, (isOptimalP11_iff_isOptimalP12_vecMulVec hσ hη hC).mpr ?_, hpow⟩
  rwa [← funext hw, ← hv]

/-- Fixed-analog-to-joint `(P1)` reduction: if for every unit-modulus `P'` any feasible `(P1.1)`
solution is matched or improved at `Lbar = 0`, then any optimal unit-modulus `Lbar = 0` solution
`(P, w)` is globally optimal for `(P1)`. -/
theorem isOptimalP1_zero_of_forall_unitModulus
    (hred : ∀ (P' : Matrix (Fin M) (Fin M_RF) ℂ) (Lbar' : ℕ)
      (w' : Fin K → Fin M_RF → ℂ) (v' : Fin Lbar' → Fin M_RF → ℂ),
      IsUnitModulus P' → IsFeasibleP11 hID hEH σSq η Cbar Qbar P' Lbar' w' v' →
        ∃ w'' : Fin K → Fin M_RF → ℂ, IsFeasibleP11 hID hEH σSq η Cbar Qbar P' 0 w'' ![] ∧
          txPower P' w'' ![] ≤ txPower P' w' v')
    (hP : IsUnitModulus P) (hFeas : IsFeasibleP11 hID hEH σSq η Cbar Qbar P 0 w ![])
    (hOptZero : ∀ (P' : Matrix (Fin M) (Fin M_RF) ℂ) (w'' : Fin K → Fin M_RF → ℂ),
      IsUnitModulus P' → IsFeasibleP11 hID hEH σSq η Cbar Qbar P' 0 w'' ![] →
        txPower P w ![] ≤ txPower P' w'' ![]) :
    IsOptimalP1 hID hEH σSq η Cbar Qbar 0 P w ![] := by
  rw [isOptimalP1_iff, isFeasibleP1_iff]
  refine ⟨⟨hP, hFeas⟩, fun Lbar' P' w' v' hF' ↦ ?_⟩
  obtain ⟨hP', hP11'⟩ := isFeasibleP1_iff.mp hF'
  obtain ⟨w'', hP11'', hle⟩ := hred P' Lbar' w' v' hP' hP11'
  exact (hOptZero P' w'' hP' hP11'').trans hle
end ProblemEquivalences

/-! ### Section III-B & Appendix A: Rank-One SDR Projection and Dedicated Energy Covariance -/

section RankOneProjection
variable {M M_RF K L : ℕ} {hID : Fin K → Fin M → ℂ} {hEH : Fin L → Fin M → ℂ}
  {σSq η : ℝ} {Cbar : Fin K → ℝ} {Qbar : Fin L → ℝ} {P : Matrix (Fin M) (Fin M_RF) ℂ}
  {Wstar : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ} {Vstar : Matrix (Fin M_RF) (Fin M_RF) ℂ}

/-- Rank-one information beamformer extracted from `Wstar k` along `effVec P (hID k)`. -/
noncomputable def prop1Vec (Wstar : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ)
    (P : Matrix (Fin M) (Fin M_RF) ℂ) (hID : Fin K → Fin M → ℂ) (k : Fin K) : Fin M_RF → ℂ :=
  Matrix.PosSemidef.rankOneVec (Wstar k) (effVec P (hID k))
lemma prop1Vec_def (Wstar : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ)
    (P : Matrix (Fin M) (Fin M_RF) ℂ) (hID : Fin K → Fin M → ℂ) (k : Fin K) :
    prop1Vec Wstar P hID k = Matrix.PosSemidef.rankOneVec (Wstar k) (effVec P (hID k)) := by rfl

/-- Rank-one information covariance $\hat{\mathbf{W}}_k = \hat{\mathbf{w}}_k \hat{\mathbf{w}}_k^H$
constructed by Cauchy–Schwarz projection along `effVec P (hID k)`. -/
noncomputable def prop1Mat (Wstar : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ)
    (P : Matrix (Fin M) (Fin M_RF) ℂ) (hID : Fin K → Fin M → ℂ) (k : Fin K) :
    Matrix (Fin M_RF) (Fin M_RF) ℂ :=
  Matrix.PosSemidef.rankOneProj (Wstar k) (effVec P (hID k))
lemma prop1Mat_def (Wstar : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ)
    (P : Matrix (Fin M) (Fin M_RF) ℂ) (hID : Fin K → Fin M → ℂ) (k : Fin K) :
    prop1Mat Wstar P hID k = Matrix.PosSemidef.rankOneProj (Wstar k) (effVec P (hID k)) := by rfl

/-- Outer-product factorization of `prop1Mat` in terms of `prop1Vec`. -/
theorem prop1Mat_eq_vecMulVec (Wstar : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ)
    (P : Matrix (Fin M) (Fin M_RF) ℂ) (hID : Fin K → Fin M → ℂ) (k : Fin K) :
    prop1Mat Wstar P hID k =
      Matrix.vecMulVec (prop1Vec Wstar P hID k) (star (prop1Vec Wstar P hID k)) := by
  rw [prop1Mat_def, prop1Vec_def, Matrix.PosSemidef.rankOneProj_def]

/-- Residual dedicated-energy covariance
$\hat{\mathbf{V}} = \sum_k \mathbf{W}_k^* + \mathbf{V}^* - \sum_k \hat{\mathbf{W}}_k$. -/
noncomputable def prop1EnergyMat (Wstar : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ)
    (Vstar : Matrix (Fin M_RF) (Fin M_RF) ℂ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (hID : Fin K → Fin M → ℂ) : Matrix (Fin M_RF) (Fin M_RF) ℂ :=
  (∑ k : Fin K, Wstar k) + Vstar - ∑ k : Fin K, prop1Mat Wstar P hID k
lemma prop1EnergyMat_def (Wstar : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ)
    (Vstar : Matrix (Fin M_RF) (Fin M_RF) ℂ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (hID : Fin K → Fin M → ℂ) :
    prop1EnergyMat Wstar Vstar P hID =
      (∑ k : Fin K, Wstar k) + Vstar - ∑ k : Fin K, prop1Mat Wstar P hID k := by rfl

private lemma sum_prop1Mat_add_prop1EnergyMat :
    (∑ k : Fin K, prop1Mat Wstar P hID k) + prop1EnergyMat Wstar Vstar P hID =
      (∑ k : Fin K, Wstar k) + Vstar := by rw [prop1EnergyMat_def, add_sub_cancel]

/-- Exact objective preservation of `objP12` under `(prop1Mat, prop1EnergyMat)`. -/
theorem objP12_prop1_eq (Wstar : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ)
    (Vstar : Matrix (Fin M_RF) (Fin M_RF) ℂ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (hID : Fin K → Fin M → ℂ) :
    objP12 P (prop1Mat Wstar P hID) (prop1EnergyMat Wstar Vstar P hID) =
      objP12 P Wstar Vstar := by
  rw [objP12_def, objP12_def, ← Matrix.hermTraceInner_sum_right, ← Matrix.hermTraceInner_sum_right,
    ← Matrix.hermTraceInner_add_right, ← Matrix.hermTraceInner_add_right,
    sum_prop1Mat_add_prop1EnergyMat]

/-- Exact harvested-power preservation of `ehPowerP12` under `(prop1Mat, prop1EnergyMat)`. -/
theorem ehPowerP12_prop1_eq (hEH : Fin L → Fin M → ℂ)
    (Wstar : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ) (Vstar : Matrix (Fin M_RF) (Fin M_RF) ℂ)
    (P : Matrix (Fin M) (Fin M_RF) ℂ) (hID : Fin K → Fin M → ℂ) (l : Fin L) :
    ehPowerP12 hEH P (prop1Mat Wstar P hID) (prop1EnergyMat Wstar Vstar P hID) l =
      ehPowerP12 hEH P Wstar Vstar l := by
  rw [ehPowerP12_def, ehPowerP12_def, ← Matrix.hermTraceInner_sum_right,
    ← Matrix.hermTraceInner_sum_right, ← Matrix.hermTraceInner_add_right,
    ← Matrix.hermTraceInner_add_right, sum_prop1Mat_add_prop1EnergyMat]

/-- Strict positivity $\mathrm{Re}(\bar{\mathbf{h}}_{\mathrm{ID}, k}^H \mathbf{W}_k^*
\bar{\mathbf{h}}_{\mathrm{ID}, k}) > 0$ under SDR feasibility, `0 < σSq`, and `0 < Cbar k`. -/
theorem re_effVec_mulVec_pos_of_isFeasibleP12Relaxed
    (hFeas : IsFeasibleP12Relaxed hID hEH σSq η Cbar Qbar P Wstar Vstar)
    (hσ : 0 < σSq) {k : Fin K} (hC : 0 < Cbar k) :
    0 < (star (effVec P (hID k)) ⬝ᵥ (Wstar k *ᵥ effVec P (hID k))).re := by
  have hpos := hermTraceInner_effMat_pos_of_isFeasibleP12Relaxed hFeas hσ hC
  rwa [Matrix.hermTraceInner_comm, effMat_def, Matrix.hermTraceInner_vecMulVec_self_star] at hpos

/-- Direct-link trace preservation and exact rank `1` of `prop1Mat Wstar P hID k` under SDR
feasibility, `0 < σSq`, and `0 < Cbar k`. -/
theorem hermTraceInner_effMat_prop1Mat_and_rank
    (hFeas : IsFeasibleP12Relaxed hID hEH σSq η Cbar Qbar P Wstar Vstar)
    (hσ : 0 < σSq) {k : Fin K} (hC : 0 < Cbar k) :
    Matrix.hermTraceInner (effMat P (hID k)) (prop1Mat Wstar P hID k) =
      Matrix.hermTraceInner (effMat P (hID k)) (Wstar k) ∧
      (prop1Mat Wstar P hID k).rank = 1 := by
  obtain ⟨hW, _, _, _⟩ := isFeasibleP12Relaxed_iff.mp hFeas
  have hpos := re_effVec_mulVec_pos_of_isFeasibleP12Relaxed hFeas hσ hC
  refine ⟨?_, by rw [prop1Mat_def]; exact Matrix.PosSemidef.rank_rankOneProj_eq_one (hW k) hpos⟩
  rw [Matrix.hermTraceInner_comm, prop1Mat_def, effMat_def,
    Matrix.PosSemidef.hermTraceInner_rankOneProj (hW k) hpos, Matrix.hermTraceInner_comm]

/-- Invariance of the combined interference-plus-energy trace at user `k` under
`(prop1Mat, prop1EnergyMat)`. -/
theorem sum_erase_prop1Mat_add_prop1EnergyMat
    (hFeas : IsFeasibleP12Relaxed hID hEH σSq η Cbar Qbar P Wstar Vstar)
    (hσ : 0 < σSq) {k : Fin K} (hC : 0 < Cbar k) :
    (∑ i ∈ Finset.univ.erase k,
        Matrix.hermTraceInner (effMat P (hID k)) (prop1Mat Wstar P hID i)) +
      Matrix.hermTraceInner (effMat P (hID k)) (prop1EnergyMat Wstar Vstar P hID) =
    (∑ i ∈ Finset.univ.erase k, Matrix.hermTraceInner (effMat P (hID k)) (Wstar i)) +
      Matrix.hermTraceInner (effMat P (hID k)) Vstar := by
  have hk := (hermTraceInner_effMat_prop1Mat_and_rank hFeas hσ hC).1
  rw [prop1EnergyMat_def, Matrix.hermTraceInner_sub_right, Matrix.hermTraceInner_add_right,
    Matrix.hermTraceInner_sum_right, Matrix.hermTraceInner_sum_right,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ (fun i ↦ Matrix.hermTraceInner (effMat P (hID k))
      (prop1Mat Wstar P hID i)) (Finset.mem_univ k), hk]; ring

/-- Exact invariance of `qosMarginP12` at user `k` under `(prop1Mat, prop1EnergyMat)`. -/
theorem qosMarginP12_prop1_eq (hFeas : IsFeasibleP12Relaxed hID hEH σSq η Cbar Qbar P Wstar Vstar)
    (hσ : 0 < σSq) {k : Fin K} (hC : 0 < Cbar k) :
    qosMarginP12 hID Cbar P (prop1Mat Wstar P hID) (prop1EnergyMat Wstar Vstar P hID) k =
      qosMarginP12 hID Cbar P Wstar Vstar k := by
  have hk := (hermTraceInner_effMat_prop1Mat_and_rank hFeas hσ hC).1
  have hsum := sum_erase_prop1Mat_add_prop1EnergyMat hFeas hσ hC
  rw [qosMarginP12_def, qosMarginP12_def, hk]; linarith

/-- Positive semidefiniteness of each Cauchy–Schwarz residual `Wstar k - prop1Mat Wstar P hID k`. -/
theorem posSemidef_sub_prop1Mat {k : Fin K} (hW : (Wstar k).PosSemidef)
    (P : Matrix (Fin M) (Fin M_RF) ℂ) (hID : Fin K → Fin M → ℂ) :
    (Wstar k - prop1Mat Wstar P hID k).PosSemidef := by
  rw [prop1Mat_def]; exact Matrix.PosSemidef.posSemidef_sub_rankOneProj hW (effVec P (hID k))

/-- Positive semidefiniteness of the constructed dedicated-energy covariance `prop1EnergyMat`. -/
theorem posSemidef_prop1EnergyMat (hW : ∀ k : Fin K, (Wstar k).PosSemidef)
    (hV : Vstar.PosSemidef) (P : Matrix (Fin M) (Fin M_RF) ℂ) (hID : Fin K → Fin M → ℂ) :
    (prop1EnergyMat Wstar Vstar P hID).PosSemidef := by
  rw [show prop1EnergyMat Wstar Vstar P hID =
    (∑ k : Fin K, (Wstar k - prop1Mat Wstar P hID k)) + Vstar by
      rw [prop1EnergyMat_def, Finset.sum_sub_distrib, sub_add_eq_add_sub]]
  exact (posSemidef_sum _ _ fun k _ ↦ posSemidef_sub_prop1Mat (hW k) P hID).add hV

/-- Any SDR-feasible `(Wstar, Vstar)` maps under `(prop1Mat, prop1EnergyMat)` to a rank-one
feasible solution of `(P1.2)` whenever `0 < σSq` and `∀ k, 0 < Cbar k`. -/
theorem isFeasibleP12_prop1_of_isFeasibleP12Relaxed (hσ : 0 < σSq) (hC : ∀ k : Fin K, 0 < Cbar k)
    (hFeas : IsFeasibleP12Relaxed hID hEH σSq η Cbar Qbar P Wstar Vstar) :
    IsFeasibleP12 hID hEH σSq η Cbar Qbar P
      (prop1Mat Wstar P hID) (prop1EnergyMat Wstar Vstar P hID) := by
  obtain ⟨hW, hV, hqos, heh⟩ := isFeasibleP12Relaxed_iff.mp hFeas
  rw [isFeasibleP12_iff, isFeasibleP12Relaxed_iff]
  refine ⟨⟨fun k ↦ ?_, posSemidef_prop1EnergyMat hW hV P hID, fun k ↦ ?_, fun l ↦ ?_⟩,
    fun k ↦ (hermTraceInner_effMat_prop1Mat_and_rank hFeas hσ (hC k)).2⟩
  · rw [prop1Mat_def]; exact Matrix.PosSemidef.posSemidef_rankOneProj (Wstar k) (effVec P (hID k))
  · rw [qosMarginP12_prop1_eq hFeas hσ (hC k)]; exact hqos k
  · rw [ehPowerP12_prop1_eq]; exact heh l

/-- Genuine `2 × 2` (`K = 2, L = 1, M = 2, M_RF = 2`) witness with unit-modulus analog precoder
showing that $\mathrm{Tr}(\bar{\mathbf{H}}_{\mathrm{ID}, k} \hat{\mathbf{V}}) =
\mathrm{Tr}(\bar{\mathbf{H}}_{\mathrm{ID}, k} \mathbf{V}^*)$ fails (`4 ≠ 0` at `k = 0`) on
SDR-feasible `(Wstar, Vstar)`, while `qosMarginP12` and `IsFeasibleP12` hold identically. -/
theorem appendixA_eq_A3_counterexample :
    ∃ (hID : Fin 2 → Fin 2 → ℂ) (hEH : Fin 1 → Fin 2 → ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ)
      (Wstar : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (Vstar : Matrix (Fin 2) (Fin 2) ℂ),
      IsUnitModulus P ∧ IsFeasibleP12Relaxed hID hEH 1 1 (fun _ ↦ 1) (fun _ ↦ 1) P Wstar Vstar ∧
      Matrix.hermTraceInner (effMat P (hID 0)) (prop1EnergyMat Wstar Vstar P hID) ≠
        Matrix.hermTraceInner (effMat P (hID 0)) Vstar ∧
      qosMarginP12 hID (fun _ ↦ 1) P (prop1Mat Wstar P hID) (prop1EnergyMat Wstar Vstar P hID) 0 =
        qosMarginP12 hID (fun _ ↦ 1) P Wstar Vstar 0 ∧
      IsFeasibleP12 hID hEH 1 1 (fun _ ↦ 1) (fun _ ↦ 1) P
        (prop1Mat Wstar P hID) (prop1EnergyMat Wstar Vstar P hID) := by
  let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then (-1 : ℂ) else 1
  let hID : Fin 2 → Fin 2 → ℂ := fun k ↦ if k = 0 then ![1, 1] else ![1, -1]
  let hEH : Fin 1 → Fin 2 → ℂ := fun _ ↦ ![1, 1]
  let Wstar : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun k ↦ if k = 0 then Matrix.diagonal ![3, 1] else Matrix.diagonal ![1, 3]
  have hP : IsUnitModulus P := isUnitModulus_iff.mpr <| Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨by simp [P], by simp [P]⟩,
      Fin.forall_fin_two.mpr ⟨by simp [P], by simp [P]⟩⟩
  have heff : (effVec P (hID 0) = ![2, 0]) ∧ (effVec P (hID 1) = ![0, 2]) := by
    refine ⟨funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩), funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩ <;>
      (simp only [effVec_apply, P, hID, one_ne_zero, ↓reduceIte, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
  have hdiag (u : Fin 2 → ℂ) (a b : ℂ) : (star u ⬝ᵥ (Matrix.diagonal ![a, b] *ᵥ u)).re =
      (star (u 0) * (a * u 0) + star (u 1) * (b * u 1)).re := by
    simp [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two]
  have htr : (Matrix.hermTraceInner (effMat P (hID 0)) (Wstar 0) = 12 ∧
      Matrix.hermTraceInner (effMat P (hID 0)) (Wstar 1) = 4) ∧
      (Matrix.hermTraceInner (effMat P (hID 1)) (Wstar 1) = 12 ∧
      Matrix.hermTraceInner (effMat P (hID 1)) (Wstar 0) = 4) := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [Matrix.hermTraceInner_comm, effMat_def, Matrix.hermTraceInner_vecMulVec_self_star,
        heff.1, heff.2, Wstar, one_ne_zero, ↓reduceIte, hdiag] <;> norm_num
  have hγ : sinrThresh 1 = 1 := by rw [sinrThresh_def]; norm_num
  have hFeas : IsFeasibleP12Relaxed hID hEH 1 1 (fun _ ↦ 1) (fun _ ↦ 1) P Wstar 0 := by
    rw [isFeasibleP12Relaxed_iff]
    refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Matrix.PosSemidef.zero,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_one.mpr ?_⟩
    · dsimp [Wstar]; rw [Matrix.posSemidef_diagonal_iff]
      exact Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩
    · dsimp [Wstar]; rw [Matrix.posSemidef_diagonal_iff]
      exact Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩
    · rw [qosMarginP12_def, hγ, htr.1.1, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
        Finset.sum_singleton, htr.1.2, Matrix.hermTraceInner_zero_right]; norm_num
    · rw [qosMarginP12_def, hγ, htr.2.1, show Finset.univ.erase (1 : Fin 2) = {0} by decide,
        Finset.sum_singleton, htr.2.2, Matrix.hermTraceInner_zero_right]; norm_num
    · rw [ehPowerP12_def, Fin.sum_univ_two, show hEH 0 = hID 0 from rfl, htr.1.1, htr.1.2,
        Matrix.hermTraceInner_zero_right]; norm_num
  have hhat01 : Matrix.hermTraceInner (effMat P (hID 0)) (prop1Mat Wstar P hID 1) = 0 := by
    have hv0 : prop1Vec Wstar P hID 1 0 = 0 := by
      rw [prop1Vec_def, heff.2, Matrix.PosSemidef.rankOneVec_apply]
      simp [Wstar, Matrix.mulVec_diagonal]
    rw [prop1Mat_eq_vecMulVec, Matrix.hermTraceInner_vecMulVec_self_star, effMat_def, heff.1]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecMulVec_apply, hv0]
  have hVhat_ne : Matrix.hermTraceInner (effMat P (hID 0)) (prop1EnergyMat Wstar 0 P hID) ≠
      Matrix.hermTraceInner (effMat P (hID 0)) 0 := by
    have hsum := sum_erase_prop1Mat_add_prop1EnergyMat hFeas zero_lt_one (k := 0) zero_lt_one
    rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton,
      Finset.sum_singleton, hhat01, htr.1.2, Matrix.hermTraceInner_zero_right] at hsum
    intro heq; rw [Matrix.hermTraceInner_zero_right] at heq; linarith
  exact ⟨hID, hEH, P, Wstar, 0, hP, hFeas, hVhat_ne,
    qosMarginP12_prop1_eq hFeas zero_lt_one zero_lt_one,
    isFeasibleP12_prop1_of_isFeasibleP12Relaxed zero_lt_one (fun _ ↦ zero_lt_one) hFeas⟩

/-- Rank-one SDR recovery: from any optimal `(Wstar, Vstar)` of rank-relaxed `(P1.2)` under
`0 < σSq` and `∀ k, 0 < Cbar k`, `(prop1Mat Wstar P hID, prop1EnergyMat Wstar Vstar P hID)` is
globally optimal for both `(P1.2)` and its SDR relaxation with identical `objP12`. -/
theorem proposition_one (hσ : 0 < σSq) (hC : ∀ k : Fin K, 0 < Cbar k)
    (hOpt : IsOptimalP12Relaxed hID hEH σSq η Cbar Qbar P Wstar Vstar) :
    IsOptimalP12 hID hEH σSq η Cbar Qbar P
      (prop1Mat Wstar P hID) (prop1EnergyMat Wstar Vstar P hID) ∧
    IsOptimalP12Relaxed hID hEH σSq η Cbar Qbar P
      (prop1Mat Wstar P hID) (prop1EnergyMat Wstar Vstar P hID) ∧
    objP12 P (prop1Mat Wstar P hID) (prop1EnergyMat Wstar Vstar P hID) =
      objP12 P Wstar Vstar := by
  obtain ⟨hFeas, hMin⟩ := isOptimalP12Relaxed_iff.mp hOpt
  have hFeas12 := isFeasibleP12_prop1_of_isFeasibleP12Relaxed hσ hC hFeas
  have hObj := objP12_prop1_eq Wstar Vstar P hID
  refine ⟨isOptimalP12_iff.mpr ⟨hFeas12, fun W' V' hF' ↦ hObj ▸ hMin W' V'
      (isFeasibleP12_iff.mp hF').1⟩,
    isOptimalP12Relaxed_iff.mpr ⟨(isFeasibleP12_iff.mp hFeas12).1, fun W' V' hF' ↦
      hObj ▸ hMin W' V' hF'⟩, hObj⟩

/-- Exact SDR tightness with dedicated energy beams: under `0 < σSq` and `∀ k, 0 < Cbar k`,
`(Wstar, Vstar)` is optimal for `(P1.2)` iff it is SDR-optimal and every `Wstar k` has rank `1`. -/
theorem isOptimalP12_iff_isOptimalP12Relaxed_and_rank (hσ : 0 < σSq)
    (hC : ∀ k : Fin K, 0 < Cbar k) :
    IsOptimalP12 hID hEH σSq η Cbar Qbar P Wstar Vstar ↔
      IsOptimalP12Relaxed hID hEH σSq η Cbar Qbar P Wstar Vstar ∧
        ∀ k : Fin K, (Wstar k).rank = 1 := by
  rw [isOptimalP12_iff, isFeasibleP12_iff, isOptimalP12Relaxed_iff]
  refine ⟨fun ⟨⟨hRel, hRank⟩, hMin⟩ ↦ ⟨⟨hRel, fun W' V' hF' ↦ ?_⟩, hRank⟩,
    fun ⟨⟨hRel, hMin⟩, hRank⟩ ↦
      ⟨⟨hRel, hRank⟩, fun W' V' hF' ↦ hMin W' V' (isFeasibleP12_iff.mp hF').1⟩⟩
  calc objP12 P Wstar Vstar
      ≤ objP12 P (prop1Mat W' P hID) (prop1EnergyMat W' V' P hID) :=
        hMin _ _ (isFeasibleP12_prop1_of_isFeasibleP12Relaxed hσ hC hF')
    _ = objP12 P W' V' := objP12_prop1_eq W' V' P hID

/-- Dedicated-energy-beam synthesis from an optimal SDR solution `(Wstar, Vstar)` via Gram
factorization into `(prop1EnergyMat Wstar Vstar P hID).rank` outer products. -/
theorem proposition_one_energy_decomposition (hσ : 0 < σSq) (hη : 0 < η)
    (hC : ∀ k : Fin K, 0 < Cbar k)
    (hOpt : IsOptimalP12Relaxed hID hEH σSq η Cbar Qbar P Wstar Vstar) :
    ∃ vhat : Fin (prop1EnergyMat Wstar Vstar P hID).rank → Fin M_RF → ℂ,
      prop1EnergyMat Wstar Vstar P hID = (∑ l, Matrix.vecMulVec (vhat l) (star (vhat l))) ∧
      IsOptimalP11 hID hEH σSq η Cbar Qbar P
        (prop1EnergyMat Wstar Vstar P hID).rank (prop1Vec Wstar P hID) vhat ∧
      txPower P (prop1Vec Wstar P hID) vhat = objP12 P Wstar Vstar := by
  obtain ⟨hOpt12, _, hObj⟩ := proposition_one hσ hC hOpt
  obtain ⟨hW, hV, _, _⟩ := isFeasibleP12Relaxed_iff.mp (isOptimalP12Relaxed_iff.mp hOpt).1
  obtain ⟨vhat, hvhat⟩ :=
    exists_sum_vecMulVec_of_posSemidef_rank_le (posSemidef_prop1EnergyMat hW hV P hID) le_rfl
  have hMat := funext (prop1Mat_eq_vecMulVec Wstar P hID)
  refine ⟨vhat, hvhat, (isOptimalP11_iff_isOptimalP12_vecMulVec hσ hη hC).mpr ?_, ?_⟩
  · rwa [← hMat, ← hvhat]
  · rw [← objP12_vecMulVec_eq_txPower, ← hMat, ← hvhat, hObj]
end RankOneProjection

/-! ### Section III-B & Appendix B: Energy-Beam Folding and Equivalence with `(P1.3)` -/

section EnergyBeamFolding
variable {M M_RF K L : ℕ} {hID : Fin K → Fin M → ℂ} {hEH : Fin L → Fin M → ℂ}
  {σSq η : ℝ} {Cbar : Fin K → ℝ} {Qbar : Fin L → ℝ} {P : Matrix (Fin M) (Fin M_RF) ℂ}
  {What W : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ} {Vhat : Matrix (Fin M_RF) (Fin M_RF) ℂ}
  {α : Fin K → ℝ}

/-- Primal objective of `sdpP13` coincides with `objP12 P W 0`. -/
theorem primalObjective_sdpP13_eq_objP12_zero (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (W : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ) :
    (sdpP13 hID hEH σSq η Cbar Qbar P).primalObjective W = objP12 P W 0 := by
  rw [Optimization.SeparableHermitianSDP.primalObjective_def, objP12_zero_energy]
  simp only [sdpP13_cost]

/-- Primal feasibility for `(P1.3)` coincides with rank-relaxed `(P1.2)` feasibility at `V = 0`. -/
theorem isFeasibleP13_iff_isFeasibleP12Relaxed_zero :
    IsFeasibleP13 hID hEH σSq η Cbar Qbar P W ↔
      IsFeasibleP12Relaxed hID hEH σSq η Cbar Qbar P W 0 := by
  rw [isFeasibleP13_iff, Optimization.SeparableHermitianSDP.isPrimalFeasible_iff,
    isFeasibleP12Relaxed_iff, Sum.forall]
  have hqos_eq (n : Fin K) :
      (∑ k : Fin K, Matrix.hermTraceInner
        ((sdpP13 hID hEH σSq η Cbar Qbar P).constraint (Sum.inl n) k) (W k)) =
      qosMarginP12 hID Cbar P W 0 n := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n), qosMarginP12_def,
      Matrix.hermTraceInner_zero_right, sub_zero]
    simp only [sdpP13_constraint, constraintMatP13_inl, ↓reduceIte,
      Matrix.hermTraceInner_smul_left, inv_mul_eq_div]
    have herase : (∑ x ∈ Finset.univ.erase n,
        Matrix.hermTraceInner (if x = n then (sinrThresh (Cbar n))⁻¹ • effMat P (hID n)
          else -effMat P (hID n)) (W x)) =
        -∑ x ∈ Finset.univ.erase n, Matrix.hermTraceInner (effMat P (hID n)) (W x) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp only [Finset.ne_of_mem_erase hx, ↓reduceIte, Matrix.hermTraceInner_neg_left]
    rw [herase, sub_eq_add_neg]
  have heh_eq (l : Fin L) :
      (∑ k : Fin K, Matrix.hermTraceInner
        ((sdpP13 hID hEH σSq η Cbar Qbar P).constraint (Sum.inr l) k) (W k)) =
      ehPowerP12 hEH P W 0 l := by
    rw [ehPowerP12_def, Matrix.hermTraceInner_zero_right, add_zero]
    simp only [sdpP13_constraint, constraintMatP13_inr]
  simp only [sdpP13_rhs, rhsP13_inl, rhsP13_inr, hqos_eq, heh_eq]
  exact ⟨fun ⟨hW, hq, he⟩ ↦ ⟨hW, Matrix.PosSemidef.zero, hq, he⟩,
    fun ⟨hW, _, hq, he⟩ ↦ ⟨hW, hq, he⟩⟩

/-- Convex-combination absorption $\tilde{\mathbf{W}}_k = \hat{\mathbf{W}}_k + \alpha_k
\hat{\mathbf{V}}$ folding `Vhat` into the information covariances. -/
noncomputable def prop2Mat (What : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ)
    (Vhat : Matrix (Fin M_RF) (Fin M_RF) ℂ) (α : Fin K → ℝ) (k : Fin K) :
    Matrix (Fin M_RF) (Fin M_RF) ℂ :=
  What k + α k • Vhat
lemma prop2Mat_def (What : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ)
    (Vhat : Matrix (Fin M_RF) (Fin M_RF) ℂ) (α : Fin K → ℝ) (k : Fin K) :
    prop2Mat What Vhat α k = What k + α k • Vhat := by rfl

private lemma sum_prop2Mat (hsum : ∑ k : Fin K, α k = 1) :
    ∑ k : Fin K, prop2Mat What Vhat α k = (∑ k : Fin K, What k) + Vhat := by
  simp only [prop2Mat_def, Finset.sum_add_distrib, ← Finset.sum_smul, hsum, one_smul]

/-- Objective invariance of `prop2Mat` when $\sum_k \alpha_k = 1$. -/
theorem primalObjective_sdpP13_prop2Mat (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (What : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ) (Vhat : Matrix (Fin M_RF) (Fin M_RF) ℂ)
    (hsum : ∑ k : Fin K, α k = 1) :
    (sdpP13 hID hEH σSq η Cbar Qbar P).primalObjective (prop2Mat What Vhat α) =
      objP12 P What Vhat := by
  rw [primalObjective_sdpP13_eq_objP12_zero, objP12_zero_energy, objP12_def,
    ← Matrix.hermTraceInner_sum_right, ← Matrix.hermTraceInner_sum_right,
    ← Matrix.hermTraceInner_add_right, sum_prop2Mat hsum]

/-- Harvested-power invariance of `prop2Mat` when $\sum_k \alpha_k = 1$. -/
theorem ehPowerP12_prop2Mat_zero (hEH : Fin L → Fin M → ℂ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (What : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ) (Vhat : Matrix (Fin M_RF) (Fin M_RF) ℂ)
    (hsum : ∑ k : Fin K, α k = 1) (l : Fin L) :
    ehPowerP12 hEH P (prop2Mat What Vhat α) 0 l = ehPowerP12 hEH P What Vhat l := by
  rw [ehPowerP12_def, ehPowerP12_def, Matrix.hermTraceInner_zero_right, add_zero,
    ← Matrix.hermTraceInner_sum_right, ← Matrix.hermTraceInner_sum_right,
    ← Matrix.hermTraceInner_add_right, sum_prop2Mat hsum]

/-- Monotonicity of `qosMarginP12` under energy-beam folding `prop2Mat` when `Vhat` is PSD,
`0 ≤ α k`, `∑ i, α i = 1`, and `0 < Cbar k`. -/
theorem qosMarginP12_le_prop2Mat (hID : Fin K → Fin M → ℂ) (Cbar : Fin K → ℝ)
    (P : Matrix (Fin M) (Fin M_RF) ℂ) (What : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ)
    (hV : Vhat.PosSemidef) (hsum : ∑ i : Fin K, α i = 1) {k : Fin K}
    (hαk : 0 ≤ α k) (hCk : 0 < Cbar k) :
    qosMarginP12 hID Cbar P What Vhat k ≤
      qosMarginP12 hID Cbar P (prop2Mat What Vhat α) 0 k := by
  have herase_α : ∑ i ∈ Finset.univ.erase k, α i = 1 - α k := by
    linarith [Finset.add_sum_erase Finset.univ α (Finset.mem_univ k)]
  have htrV : 0 ≤ Matrix.hermTraceInner (effMat P (hID k)) Vhat :=
    (posSemidef_effMat P (hID k)).hermTraceInner_nonneg hV
  have hbonus : 0 ≤ α k * (Matrix.hermTraceInner (effMat P (hID k)) Vhat / sinrThresh (Cbar k) +
      Matrix.hermTraceInner (effMat P (hID k)) Vhat) :=
    mul_nonneg hαk (add_nonneg (div_nonneg htrV (sinrThresh_pos hCk).le) htrV)
  rw [qosMarginP12_def, qosMarginP12_def, Matrix.hermTraceInner_zero_right, sub_zero, prop2Mat_def,
    Matrix.hermTraceInner_add_right, Matrix.hermTraceInner_smul_right, add_div, mul_div_assoc]
  have hinterf : (∑ i ∈ Finset.univ.erase k,
      Matrix.hermTraceInner (effMat P (hID k)) (prop2Mat What Vhat α i)) =
      (∑ i ∈ Finset.univ.erase k, Matrix.hermTraceInner (effMat P (hID k)) (What i)) +
        (1 - α k) * Matrix.hermTraceInner (effMat P (hID k)) Vhat := by
    simp only [prop2Mat_def, Matrix.hermTraceInner_add_right, Matrix.hermTraceInner_smul_right,
      Finset.sum_add_distrib, ← Finset.sum_mul, herase_α]
  rw [hinterf]; linarith

/-- Any `(What, Vhat)` feasible for rank-relaxed `(P1.2)` folds via `prop2Mat What Vhat α` (`0 ≤ α`,
`∑ α = 1`) into a primal-feasible tuple for `(P1.3)` whenever `∀ k, 0 < Cbar k`. -/
theorem isFeasibleP13_prop2Mat (hC : ∀ k : Fin K, 0 < Cbar k)
    (hα_nonneg : ∀ k : Fin K, 0 ≤ α k) (hα_sum : ∑ k : Fin K, α k = 1)
    (hFeas : IsFeasibleP12Relaxed hID hEH σSq η Cbar Qbar P What Vhat) :
    IsFeasibleP13 hID hEH σSq η Cbar Qbar P (prop2Mat What Vhat α) := by
  obtain ⟨hW, hV, hqos, heh⟩ := isFeasibleP12Relaxed_iff.mp hFeas
  rw [isFeasibleP13_iff_isFeasibleP12Relaxed_zero, isFeasibleP12Relaxed_iff]
  refine ⟨fun k ↦ ?_, Matrix.PosSemidef.zero, fun k ↦ ?_, fun l ↦ ?_⟩
  · rw [prop2Mat_def]; exact (hW k).add (hV.smul (hα_nonneg k))
  · exact (hqos k).trans (qosMarginP12_le_prop2Mat hID Cbar P What hV hα_sum (hα_nonneg k) (hC k))
  · rw [ehPowerP12_prop2Mat_zero hEH P What Vhat hα_sum l]; exact heh l

/-- Optimality of no-energy-beam folding: if `(What, Vhat)` is globally optimal for rank-relaxed
`(P1.2)` and `0 ≤ α`, `∑ α = 1`, then `prop2Mat What Vhat α` is primal-optimal for `(P1.3)`. -/
theorem proposition_two (hC : ∀ k : Fin K, 0 < Cbar k)
    (hα_nonneg : ∀ k : Fin K, 0 ≤ α k) (hα_sum : ∑ k : Fin K, α k = 1)
    (hOpt : IsOptimalP12Relaxed hID hEH σSq η Cbar Qbar P What Vhat) :
    IsOptimalP13 hID hEH σSq η Cbar Qbar P (prop2Mat What Vhat α) ∧
      (sdpP13 hID hEH σSq η Cbar Qbar P).primalObjective (prop2Mat What Vhat α) =
        objP12 P What Vhat := by
  obtain ⟨hFeas, hMin⟩ := isOptimalP12Relaxed_iff.mp hOpt
  have hObj := primalObjective_sdpP13_prop2Mat hID hEH σSq η Cbar Qbar P What Vhat hα_sum
  refine ⟨?_, hObj⟩
  rw [isOptimalP13_iff, Optimization.SeparableHermitianSDP.isPrimalOptimal_iff, ← isFeasibleP13_iff]
  refine ⟨isFeasibleP13_prop2Mat hC hα_nonneg hα_sum hFeas, fun W' hW' ↦ ?_⟩
  rw [hObj, primalObjective_sdpP13_eq_objP12_zero]
  exact hMin W' 0 (isFeasibleP13_iff_isFeasibleP12Relaxed_zero.mp (isFeasibleP13_iff.mpr hW'))

/-- Optimality of `prop2Mat What Vhat α` starting from an unrelaxed optimal solution `(What, Vhat)`
of `(P1.2)` under `0 < σSq`, `∀ k, 0 < Cbar k`, `∀ k, 0 ≤ α k`, and `∑ k, α k = 1`. -/
theorem proposition_two_of_isOptimalP12 (hσ : 0 < σSq) (hC : ∀ k : Fin K, 0 < Cbar k)
    (hα_nonneg : ∀ k : Fin K, 0 ≤ α k) (hα_sum : ∑ k : Fin K, α k = 1)
    (hOpt : IsOptimalP12 hID hEH σSq η Cbar Qbar P What Vhat) :
    IsOptimalP13 hID hEH σSq η Cbar Qbar P (prop2Mat What Vhat α) ∧
      (sdpP13 hID hEH σSq η Cbar Qbar P).primalObjective (prop2Mat What Vhat α) =
        objP12 P What Vhat :=
  proposition_two hC hα_nonneg hα_sum
    ((isOptimalP12_iff_isOptimalP12Relaxed_and_rank hσ hC).mp hOpt).1

/-- Converse optimality embedding from `(P1.3)` into rank-relaxed `(P1.2)` at `V = 0` when `0 < K`
and `∀ k, 0 < Cbar k`. -/
theorem isOptimalP12Relaxed_zero_of_isOptimalP13 (hK : 0 < K) (hC : ∀ k : Fin K, 0 < Cbar k)
    (hOpt : IsOptimalP13 hID hEH σSq η Cbar Qbar P W) :
    IsOptimalP12Relaxed hID hEH σSq η Cbar Qbar P W 0 := by
  obtain ⟨hFeas13, hMin13⟩ :=
    Optimization.SeparableHermitianSDP.isPrimalOptimal_iff.mp (isOptimalP13_iff.mp hOpt)
  rw [isOptimalP12Relaxed_iff]
  refine ⟨isFeasibleP13_iff_isFeasibleP12Relaxed_zero.mp (isFeasibleP13_iff.mpr hFeas13),
    fun W' V' hF' ↦ ?_⟩
  let α' : Fin K → ℝ := Pi.single ⟨0, hK⟩ 1
  have hα_nonneg : ∀ k : Fin K, 0 ≤ α' k := fun k ↦ by
    by_cases hk : k = ⟨0, hK⟩ <;> simp [α', hk]
  have hα_sum : ∑ k : Fin K, α' k = 1 := by simp [α']
  have hF13' := isFeasibleP13_iff.mp (isFeasibleP13_prop2Mat hC hα_nonneg hα_sum hF')
  calc objP12 P W 0
      = (sdpP13 hID hEH σSq η Cbar Qbar P).primalObjective W :=
        (primalObjective_sdpP13_eq_objP12_zero hID hEH σSq η Cbar Qbar P W).symm
    _ ≤ (sdpP13 hID hEH σSq η Cbar Qbar P).primalObjective (prop2Mat W' V' α') := hMin13 _ hF13'
    _ = objP12 P W' V' :=
        primalObjective_sdpP13_prop2Mat hID hEH σSq η Cbar Qbar P W' V' hα_sum
end EnergyBeamFolding

end Papers.arxiv_2305_03775
