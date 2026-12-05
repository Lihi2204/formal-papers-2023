module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziheng Zhang, Wen Chen, Qingqing Wu,
   Zhendong Li, Xusheng Zhu, Jinhong Yuan, "Intelligent Omni Surfaces assisted Integrated Multi
   Target Sensing and Multi User MIMO Communications", arXiv:2307.06605 (v1),
   https://arxiv.org/abs/2307.06605v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_06605/README.md.
-/

public import Papers.arxiv_2307_06605.ProtocolsAndConvergence

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Protocol and Algorithm 1 Non-Vacuity Witnesses for IOS-Assisted ISAC

Constructive non-degenerate networks, IOS allocations, protocol separation (`ES`/`MS`/`TS`),
mode-switching (P4), time-switching (P5), and Algorithm 1 convergence witnesses for Zhang et al.
(`arXiv:2307.06605v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2307_06605

noncomputable section

open scoped ComplexOrder Matrix Topology

private def signMat {m n : ℕ} (s : ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else s
private def e0 {n : ℕ} : Fin n → ℂ := fun r ↦ if (r : ℕ) = 0 then 1 else 0
private lemma const_vec_two_eq_e0 {m n : ℕ} (hn : n = 2) (g : Fin m → Fin n → ℂ)
    (hg : g = fun _ ↦ hn ▸ ![(1 : ℂ), 0]) : g = fun _ ↦ e0 := by
  subst hn hg; funext _; ext r; fin_cases r <;> simp [e0]
private lemma e0_ne_zero {n : ℕ} (hn : 0 < n) : (e0 (n := n)) ≠ 0 :=
  fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [e0] using congrFun h ⟨0, hn⟩)
private lemma sum_fin_two {n : ℕ} {α : Type*} [AddCommMonoid α] (hn : n = 2) (f : Fin n → α) :
    ∑ x : Fin n, f x = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by subst hn; simp [Fin.sum_univ_two]
private lemma sum_fin_one {n : ℕ} (hn : n = 1) (f : Fin n → ℂ) :
    ∑ x : Fin n, f x = f ⟨0, by omega⟩ := by subst hn; simp
private lemma fin_two_val {n : ℕ} (hn : n = 2) (i : Fin n) :
    (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by subst hn; omega
private lemma mat_cast_eq {m n : ℕ} (hm : m = 2) (hn : n = 2) (A : Matrix (Fin m) (Fin n) ℂ)
    (f : ℕ → ℕ → ℂ) (h : ∀ a b : Fin 2, A ⟨a, by omega⟩ ⟨b, by omega⟩ = f a b)
    (a : Fin m) (b : Fin n) : A a b = f a b := by subst hm hn; exact h a b
private lemma vecMulVec_two (u v : Fin 2 → ℂ) : Matrix.vecMulVec u v =
    Matrix.of ![![u 0 * v 0, u 0 * v 1], ![u 1 * v 0, u 1 * v 1]] := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl
private lemma steeringVec_zero_two : steeringVec 0 2 = ![1, 1] := by
  ext m; fin_cases m <;> simp [steeringVec_apply]
private lemma steeringVec_half_two : steeringVec (1 / 2) 2 = ![1, -1] := by
  ext m; fin_cases m; · simp [steeringVec_apply]
  change steeringVec (1 / 2) 2 1 = -1
  rw [steeringVec_apply, Fin.val_one, Nat.cast_one, mul_one]; push_cast
  rw [show Complex.I * (2 * (Real.pi : ℂ) * (1 / 2)) = (Real.pi : ℂ) * Complex.I by ring,
    Complex.exp_pi_mul_I]
private lemma upaSteerVec_two_one (phi : ℝ) (v : Fin 2 → ℂ) (hv : steeringVec phi 2 = v) :
    upaSteerVec phi 0 2 1 = v := by
  ext idx; fin_cases idx <;> [change upaSteerVec phi 0 2 1 (finProdFinEquiv (0, 0)) = v 0;
    change upaSteerVec phi 0 2 1 (finProdFinEquiv (1, 0)) = v 1] <;>
    (rw [upaSteerVec_finProdFinEquiv, hv]; simp [steeringVec_apply])
private lemma ricianChannel_zero_nlos {m n : ℕ} {beta c : ℝ} (hbeta : 0 ≤ beta) (hc : 0 ≤ c)
    (hval : beta * (1 / 1 : ℝ) ^ (-(2 : ℝ)) * (1 / (1 + 1)) = c ^ 2)
    (M : Matrix (Fin m) (Fin n) ℂ) : ricianChannel beta 1 1 2 1 M 0 = (c : ℂ) • M := by
  rw [ricianChannel_def, smul_zero, add_zero, smul_smul, ← Complex.ofReal_mul,
    ← Real.sqrt_mul (by positivity), hval, Real.sqrt_sq hc]
private lemma rician_std_hUR_entry (k a b : Fin 2) :
    (if (k : ℕ) = 0 then ricianChannel 8 1 1 2 1 (Matrix.vecMulVec (steeringVec 0 2)
      (star (upaSteerVec 0 0 2 1))) 0 else ricianChannel 8 1 1 2 1 (Matrix.vecMulVec
      (steeringVec (1 / 2) 2) (star (upaSteerVec (1 / 2) 0 2 1))) 0) a b =
      (2 : ℂ) * signMat (if (k : ℕ) = 0 then 1 else -1) a b := by
  fin_cases k <;> simp only [↓reduceIte, one_ne_zero] <;>
    rw [ricianChannel_zero_nlos (c := 2) (by norm_num) (by norm_num) (by norm_num)] <;>
    [rw [upaSteerVec_two_one 0 _ steeringVec_zero_two, steeringVec_zero_two];
     rw [upaSteerVec_two_one (1 / 2) _ steeringVec_half_two, steeringVec_half_two]] <;>
    (rw [vecMulVec_two]; fin_cases a <;> fin_cases b <;> simp [signMat])
private lemma es_pt {a b br : ℝ} (hab : a + b = 1) (hbr1 : br < 2 * Real.pi)
    (ha0 : 0 ≤ a := by norm_num) (ha1 : a ≤ 1 := by norm_num) (hb0 : 0 ≤ b := by norm_num)
    (hb1 : b ≤ 1 := by norm_num) (hbr0 : 0 ≤ br := by norm_num) : 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧
    b ≤ 1 ∧ a + b = 1 ∧ 0 ≤ br ∧ br < 2 * Real.pi ∧ 0 ≤ (0 : ℝ) ∧ (0 : ℝ) < 2 * Real.pi :=
  ⟨ha0, ha1, hb0, hb1, hab, hbr0, hbr1, le_rfl, Real.two_pi_pos⟩
private lemma sample_sqrt_two_sq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
private lemma sameSectorTargets_empty_of_one {net : IsacNetwork} (hR : net.targetsRefl = 1)
    (hT : net.targetsTrans = 1) (i : Fin net.numTargets) : net.sameSectorTargets i = ∅ := by
  ext o; simp only [IsacNetwork.mem_sameSectorTargets, IsacNetwork.targetSide_def,
    Finset.notMem_empty, iff_false, not_and]; intro _ hside
  have ho : (o : ℕ) < net.targetsRefl + net.targetsTrans := o.isLt
  have hi : (i : ℕ) < net.targetsRefl + net.targetsTrans := i.isLt
  rw [hR] at hside
  by_cases h1 : (o : ℕ) < 1 <;> by_cases h2 : (i : ℕ) < 1 <;> simp_all [Fin.ext_iff]; omega

private lemma fin_two_val_apply {α : Type*} (v : Fin 2 → α) (i : Fin 2) :
    v i = if (i : ℕ) = 0 then v 0 else v 1 := by
  fin_cases i <;> rfl

private lemma fin_one_val_apply {α : Type*} (v : Fin 1 → α) (i : Fin 1) :
    v i = v 0 := by
  fin_cases i; rfl

/-! ### 1. Intended-Domain Network and Protocol Allocations -/

/-- Explicit non-degenerate 2-antenna, 2-IOS-element, 2-user, 2-target ISAC network built
from Rician channels and ULA/UPA steering vectors across reflective and transmissive sectors. -/
@[expose] def sampleIsacNetwork : IsacNetwork :=
  { numTx := 2, numRx := 2, iosHoriz := 2, iosVert := 1, usersRefl := 1, usersTrans := 1,
    targetsRefl := 1, targetsTrans := 1, numTx_pos := by decide, numRx_pos := by decide,
    iosHoriz_pos := by decide, iosVert_pos := by decide, users_pos := by decide,
    targets_pos := by decide, rxUsers := fun _ ↦ 2,
    streams := fun _ ↦ 1, streams_pos := fun _ ↦ by decide, streams_le_tx := fun _ ↦ by decide,
    streams_le_rx := fun _ ↦ by decide, rcsCoeff := fun _ ↦ 1, userNoiseVar := fun _ ↦ 1,
    userNoiseVar_pos := fun _ ↦ by norm_num, targetNoiseVar := fun _ ↦ 1,
    targetNoiseVar_pos := fun _ ↦ by norm_num, maxPower := 4, maxPower_pos := by norm_num,
    rateThreshold := Real.log 2 / 2,
    hRB := ricianChannel (1 / 2) 1 1 2 1 (Matrix.vecMulVec (upaSteerVec 0 0 2 1)
      (star (steeringVec 0 2))) (Matrix.vecMulVec (upaSteerVec (1 / 2) 0 2 1)
      (star (steeringVec (1 / 2) 2))),
    hUR := fun k ↦ if (k : ℕ) = 0 then ricianChannel 8 1 1 2 1 (Matrix.vecMulVec
      (steeringVec 0 2) (star (upaSteerVec 0 0 2 1))) 0 else ricianChannel 8 1 1 2 1
      (Matrix.vecMulVec (steeringVec (1 / 2) 2) (star (upaSteerVec (1 / 2) 0 2 1))) 0,
    targetResp := fun i ↦ if (i : ℕ) = 0 then targetRespMatrix 0 0 0 2 2 1
      else targetRespMatrix (1 / 2) (1 / 2) 0 2 2 1 }

/-- Balanced 50/50 energy-splitting (ES) IOS allocation across 2 elements. -/
def sampleIosES : IosAllocation 2 := ⟨![1 / 2, 1 / 2], ![1 / 2, 1 / 2], 0, 0⟩
theorem sampleIosES_def : sampleIosES =
    { alphaR := ![1 / 2, 1 / 2], alphaT := ![1 / 2, 1 / 2], betaR := 0, betaT := 0 } := by rfl
/-- Mode-switching (MS) IOS allocation: element `0` reflective, element `1` transmissive. -/
def sampleIosMS : IosAllocation 2 := ⟨![1, 0], ![0, 1], 0, 0⟩
theorem sampleIosMS_def :
    sampleIosMS = { alphaR := ![1, 0], alphaT := ![0, 1], betaR := 0, betaT := 0 } := by rfl
/-- Balanced time-switching (TS) IOS schedule with equal duty cycles `λ_R = λ_T = 1 / 2`. -/
def sampleTS : TimeSwitchSchedule 2 := ⟨1 / 2, 1 / 2, 0, 0⟩
theorem sampleTS_def :
    sampleTS = { lambdaR := 1 / 2, lambdaT := 1 / 2, betaR := 0, betaT := 0 } := by rfl
/-- Orthogonal active transmit beamformer for `sampleIsacNetwork` with scaled sensing streams. -/
def sampleTxBeamformer : TxBeamformer sampleIsacNetwork where
  comm k := if (k : ℕ) = 0 then Matrix.of fun r _ ↦ (1 / 2 : ℂ) * steeringVec 0 2 r
    else Matrix.of fun r _ ↦ (1 / 2 : ℂ) * steeringVec (1 / 2) 2 r
  sensing t := if (t : ℕ) = 0 then ![1 / 2, 0] else ![0, 1 / 2]
theorem sampleTxBeamformer_def : sampleTxBeamformer =
    { comm := fun k ↦ if (k : ℕ) = 0 then Matrix.of fun r _ ↦ (1 / 2 : ℂ) * steeringVec 0 2 r
        else Matrix.of fun r _ ↦ (1 / 2 : ℂ) * steeringVec (1 / 2) 2 r,
      sensing := fun t ↦ if (t : ℕ) = 0 then ![1 / 2, 0] else ![0, 1 / 2] } := by rfl

/-- Mode-switching feasibility of `sampleIosMS`. -/
theorem sample_msFeasible : MSFeasible sampleIosMS := by
  rw [MSFeasible_iff]; refine ⟨?_, fun n ↦ by fin_cases n <;> simp [sampleIosMS_def]⟩
  rw [ESFeasible_iff]; intro n; fin_cases n <;> simp only [sampleIosMS_def, Pi.zero_apply] <;>
    exact es_pt (by norm_num) Real.two_pi_pos
/-- Separation check: the 50/50 energy-splitting `sampleIosES` is not MS-feasible. -/
theorem sample_not_msFeasible_es : ¬ MSFeasible sampleIosES := fun h ↦ by
  rcases ((MSFeasible_iff sampleIosES).mp h).2 0 |>.1 with h0 | h0 <;>
    norm_num [sampleIosES_def] at h0
/-- Time-switching feasibility of `sampleTS`. -/
theorem sample_tsFeasible : TSFeasible sampleTS := by
  rw [TSFeasible_iff]; simp only [sampleTS_def, Pi.zero_apply]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ ↦ ⟨by norm_num, Real.two_pi_pos, by norm_num, Real.two_pi_pos⟩⟩

private lemma sampleIosES_feasible : ESFeasible sampleIosES := by
  rw [ESFeasible_iff]; intro n; fin_cases n <;> simp only [sampleIosES_def, Pi.zero_apply] <;>
    exact es_pt (by norm_num) Real.two_pi_pos
private lemma iosMatrix_of_es {N : ℕ} (hN : N = 2) (ios : IosAllocation N)
    (h : ios = hN ▸ sampleIosES) (s : AreaSide) : iosMatrix ios s =
    ((Real.sqrt (1 / 2) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  subst hN h; cases s <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [sampleIosES_def, thetaR_apply, thetaT_apply]
private lemma sampleIsacNetwork_hRB_entry (a : Fin sampleIsacNetwork.numIos)
    (b : Fin sampleIsacNetwork.numTx) : sampleIsacNetwork.hRB a b = signMat 0 a b := by
  refine mat_cast_eq rfl rfl sampleIsacNetwork.hRB (fun x y ↦ if x = y then 1 else 0)
    (fun x y ↦ ?_) a b
  change ricianChannel (1 / 2) 1 1 2 1 (Matrix.vecMulVec (upaSteerVec 0 0 2 1)
    (star (steeringVec 0 2))) (Matrix.vecMulVec (upaSteerVec (1 / 2) 0 2 1)
    (star (steeringVec (1 / 2) 2))) x y = _
  rw [ricianChannel_def, show Real.sqrt ((1 / 2 : ℝ) * (1 / 1) ^ (-(2 : ℝ))) = Real.sqrt (1 / 2)
    by norm_num, show Real.sqrt ((1 : ℝ) / (1 + 1)) = Real.sqrt (1 / 2) by norm_num, smul_add,
    smul_smul, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num),
    upaSteerVec_two_one 0 _ steeringVec_zero_two, upaSteerVec_two_one (1 / 2) _
    steeringVec_half_two, steeringVec_zero_two, steeringVec_half_two, vecMulVec_two, vecMulVec_two]
  fin_cases x <;> fin_cases y <;> simp <;> norm_num
private lemma sampleIsacNetwork_hUR_entry (k : Fin sampleIsacNetwork.numUsers)
    (a : Fin (sampleIsacNetwork.rxUsers k)) (b : Fin sampleIsacNetwork.numIos) :
    sampleIsacNetwork.hUR k a b = (2 : ℂ) * signMat (if (k : ℕ) = 0 then 1 else -1) a b := by
  refine mat_cast_eq rfl rfl (sampleIsacNetwork.hUR k)
    (fun x y ↦ (2 : ℂ) * (if x = y then 1 else if (k : ℕ) = 0 then 1 else -1))
    (fun x y ↦ ?_) a b
  have h := rician_std_hUR_entry ⟨k, k.isLt⟩ x y
  simp only [signMat] at h; exact h
private lemma sampleIsacNetwork_targetResp_entry (i : Fin sampleIsacNetwork.numTargets)
    (a : Fin sampleIsacNetwork.numRx) (b : Fin sampleIsacNetwork.numIos) :
    sampleIsacNetwork.targetResp i a b = signMat (if (i : ℕ) = 0 then 1 else -1) a b := by
  refine mat_cast_eq rfl rfl (sampleIsacNetwork.targetResp i)
    (fun x y ↦ if x = y then 1 else if (i : ℕ) = 0 then 1 else -1) (fun x y ↦ ?_) a b
  rcases fin_two_val (rfl : sampleIsacNetwork.numTargets = 2) i with hi | hi <;>
    [change (if (i : ℕ) = 0 then targetRespMatrix 0 0 0 2 2 1 else _) x y = _;
     change (if (i : ℕ) = 0 then _ else targetRespMatrix (1 / 2) (1 / 2) 0 2 2 1) x y = _] <;>
    simp only [hi, ↓reduceIte, one_ne_zero, targetRespMatrix_apply] <;>
    [rw [steeringVec_zero_two, upaSteerVec_two_one 0 _ steeringVec_zero_two];
     rw [steeringVec_half_two, upaSteerVec_two_one (1 / 2) _ steeringVec_half_two]] <;>
    (fin_cases x <;> fin_cases y <;> simp)
private lemma sampleTx_comm_fin2 (k a : Fin 2) (s : Fin 1) :
    sampleTxBeamformer.comm k a s =
      if (k : ℕ) = 0 then (1 / 2 : ℂ) else if (a : ℕ) = 0 then 1 / 2 else -(1 / 2) := by
  rw [sampleTxBeamformer_def, steeringVec_zero_two, steeringVec_half_two]
  have hs' : s = 0 := Fin.ext (by omega)
  rcases fin_two_val rfl k with hk | hk <;> rcases fin_two_val rfl a with ha | ha
  · have hk' : k = 0 := Fin.ext hk; have ha' : a = 0 := Fin.ext ha; subst hk' ha' hs'
    change 1 / 2 * (![1, 1] : Fin 2 → ℂ) 0 = 1 / 2; simp
  · have hk' : k = 0 := Fin.ext hk; have ha' : a = 1 := Fin.ext ha; subst hk' ha' hs'
    change 1 / 2 * (![1, 1] : Fin 2 → ℂ) 1 = 1 / 2; simp
  · have hk' : k = 1 := Fin.ext hk; have ha' : a = 0 := Fin.ext ha; subst hk' ha' hs'
    change 1 / 2 * (![1, -1] : Fin 2 → ℂ) 0 = 1 / 2; simp
  · have hk' : k = 1 := Fin.ext hk; have ha' : a = 1 := Fin.ext ha; subst hk' ha' hs'
    change 1 / 2 * (![1, -1] : Fin 2 → ℂ) 1 = -(1 / 2); simp
private lemma sampleTx_comm_entry (k : Fin sampleIsacNetwork.numUsers)
    (a : Fin sampleIsacNetwork.numTx) (s : Fin (sampleIsacNetwork.streams k)) :
    sampleTxBeamformer.comm k a s =
      if (k : ℕ) = 0 then (1 / 2 : ℂ) else if (a : ℕ) = 0 then 1 / 2 else -(1 / 2) :=
  sampleTx_comm_fin2 ⟨k, k.isLt⟩ ⟨a, a.isLt⟩ ⟨s, s.isLt⟩
private lemma sampleTx_sensing_fin2 (t a : Fin 2) :
    sampleTxBeamformer.sensing t a = if (a : ℕ) = (t : ℕ) then (1 / 2 : ℂ) else 0 := by
  rw [sampleTxBeamformer_def]
  fin_cases t <;> fin_cases a <;> simp
private lemma sampleTx_sensing_entry (t a : Fin sampleIsacNetwork.numTx) :
    sampleTxBeamformer.sensing t a = if (a : ℕ) = (t : ℕ) then (1 / 2 : ℂ) else 0 :=
  sampleTx_sensing_fin2 ⟨t, t.isLt⟩ ⟨a, a.isLt⟩
private lemma sampleTx_commCov (k : Fin sampleIsacNetwork.numUsers) :
    sampleTxBeamformer.toSdr.commCov k = (1 / 4 : ℂ) • signMat (if (k : ℕ) = 0 then 1 else -1) := by
  rw [TxBeamformer.toSdr_commCov]; ext a b
  rw [Matrix.mul_apply, sum_fin_one (rfl : sampleIsacNetwork.streams k = 1),
    Matrix.conjTranspose_apply, sampleTx_comm_entry, sampleTx_comm_entry, Matrix.smul_apply,
    smul_eq_mul, signMat]
  rcases fin_two_val rfl k with hk | hk <;> rcases fin_two_val rfl a with ha | ha <;>
    rcases fin_two_val rfl b with hb | hb <;> simp [hk, ha, hb] <;> norm_num
private lemma sampleTx_sensingCov (t : Fin sampleIsacNetwork.numTx) :
    sampleTxBeamformer.toSdr.sensingCov t = Matrix.of fun (a b : Fin sampleIsacNetwork.numTx) ↦
      if (a : ℕ) = (t : ℕ) ∧ (b : ℕ) = (t : ℕ) then (1 / 4 : ℂ) else 0 := by
  rw [TxBeamformer.toSdr_sensingCov]; ext a b
  rw [Matrix.vecMulVec_apply, Pi.star_apply, sampleTx_sensing_entry, sampleTx_sensing_entry]
  by_cases ha : (a : ℕ) = (t : ℕ) <;> by_cases hb : (b : ℕ) = (t : ℕ) <;> simp [ha, hb]
  norm_num
private lemma sampleTxBeamformer_totalCov_eq : sampleTxBeamformer.toSdr.totalCov =
    (3 / 4 : ℂ) • (1 : Matrix (Fin sampleIsacNetwork.numTx) (Fin sampleIsacNetwork.numTx) ℂ) := by
  rw [SdrTxBeamformer.totalCov_def]; ext a b
  rw [Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply,
    sum_fin_two (rfl : sampleIsacNetwork.numUsers = 2),
    sum_fin_two (rfl : sampleIsacNetwork.numTx = 2), sampleTx_commCov, sampleTx_commCov,
    sampleTx_sensingCov, sampleTx_sensingCov]
  rcases fin_two_val (rfl : sampleIsacNetwork.numTx = 2) a with ha | ha <;>
    rcases fin_two_val (rfl : sampleIsacNetwork.numTx = 2) b with hb | hb <;>
    simp [ha, hb, signMat, Matrix.one_apply, Fin.ext_iff] <;> norm_num
private lemma signMat_sq {m k n : ℕ} (hm : m = 2) (hk : k = 2) (hn : n = 2)
    (s : ℂ) (hs : s = 1 ∨ s = -1) :
    signMat (m := m) (n := k) s * signMat (m := k) (n := n) s = (2 : ℂ) • signMat s := by
  subst hm hk hn; ext a b; rw [Matrix.mul_apply, Fin.sum_univ_two]
  rcases hs with rfl | rfl <;> fin_cases a <;> fin_cases b <;> simp [signMat] <;> norm_num
private lemma signMat_conjTranspose {m n : ℕ} {s : ℂ} (hs : s = 1 ∨ s = -1) :
    (signMat (m := m) (n := n) s)ᴴ = signMat s := by
  ext a b; rcases hs with rfl | rfl <;> simp [signMat, eq_comm]; split_ifs <;> simp
private lemma signMat_triple {m n : ℕ} (hm : m = 2) (hn : n = 2) {s : ℂ} (hs : s = 1 ∨ s = -1) :
    signMat (m := m) (n := n) s * signMat (m := n) (n := n) s * signMat (m := n) (n := m) s =
      (4 : ℂ) • signMat s := by
  rw [signMat_sq hm hn hn s hs, Matrix.smul_mul, signMat_sq hm hn hm s hs, smul_smul]; norm_num
private lemma signMat_quad_diag {m n : ℕ} (hm : m = 2) (hn : n = 2) (a : ℝ) (b : ℂ) (s : ℂ)
    (hs : s = 1 ∨ s = -1) : (((a : ℂ) • signMat (m := m) (n := n) s) * (b • (1 : Matrix (Fin n)
      (Fin n) ℂ)) * ((a : ℂ) • signMat (m := m) (n := n) s)ᴴ) =
      ((2 : ℂ) * (a : ℂ) * (a : ℂ) * b) • signMat s := by
  subst hm hn; rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, Matrix.mul_smul, Matrix.smul_mul,
    signMat_conjTranspose hs, signMat_sq rfl rfl rfl s hs, smul_smul, smul_smul, smul_smul]
  congr 1; ring
private lemma det_one_add_signMat {n : ℕ} (hn : n = 2) (c s : ℂ) (hs : s = 1 ∨ s = -1) :
    (1 + c • signMat (m := n) (n := n) s).det = (1 + c) ^ 2 - c ^ 2 := by
  subst hn; rw [Matrix.det_fin_two]; rcases hs with rfl | rfl <;> simp [signMat] <;> ring
private lemma quad_signMat {m n : ℕ} (hm : m = 2) (hn : n = 2) (a : ℝ) (b : ℂ) {s : ℂ}
    (hs : s = 1 ∨ s = -1) :
    Complex.re (star (e0 (n := m)) ⬝ᵥ ((((a : ℂ) • signMat (m := m) (n := n) s) * (b • (1 :
      Matrix (Fin n) (Fin n) ℂ)) * ((a : ℂ) • signMat (m := m) (n := n) s)ᴴ) *ᵥ e0)) =
      Complex.re ((2 : ℂ) * (a : ℂ) * (a : ℂ) * b) := by
  subst hm hn; rw [signMat_quad_diag rfl rfl a b s hs, Matrix.smul_mulVec, dotProduct_smul,
    show star (e0 (n := 2)) ⬝ᵥ (signMat (m := 2) (n := 2) s *ᵥ (e0 (n := 2))) = 1 by
      rcases hs with rfl | rfl <;> simp [e0, signMat, dotProduct, Matrix.mulVec],
    smul_eq_mul, mul_one]
private lemma p31WmmseFeasible_of_p3Feasible {net : IsacNetwork} {W : TxBeamformer net}
    {ios : IosAllocation net.numIos} (hP3 : ProblemP3Feasible net W ios) :
    ProblemP31WmmseFeasible net W
      (fun k ↦ (mseMatrix net ios W k (optMmseEqualizer net ios W k))⁻¹)
      (fun k ↦ optMmseEqualizer net ios W k) ios := by
  have hP3' := (ProblemP3Feasible_iff net W ios).mp hP3
  rw [ProblemP31WmmseFeasible_def]; refine ⟨hP3'.1, fun k ↦ ?_⟩
  rw [← wmmseRateObj_eq_trace_homogLift_one]
  exact (prop3_rate_ge_iff_wmmse_at_opt net ios W k).mp (hP3'.2 k)

/-! ### 2. Mode-Switching (P4) Witnesses -/

/-- Sample network with positive rate threshold `log (7 / 5)` tailored for verifying exact
mode-switching feasibility at `sampleIosMS`. -/
@[expose] def sampleMsNetwork : IsacNetwork :=
  { sampleIsacNetwork with rateThreshold := Real.log (7 / 5) }
theorem sampleMsNetwork_def :
    sampleMsNetwork = { sampleIsacNetwork with rateThreshold := Real.log (7 / 5) } := by rfl
/-- Active transmit beamformer `sampleTxBeamformer` cast onto `sampleMsNetwork`. -/
def sampleMsTxBeamformer : TxBeamformer sampleMsNetwork :=
  ⟨sampleTxBeamformer.comm, sampleTxBeamformer.sensing⟩
theorem sampleMsTxBeamformer_def : sampleMsTxBeamformer =
    { comm := sampleTxBeamformer.comm, sensing := sampleTxBeamformer.sensing } := by rfl

private lemma sampleMs_commChannel_entry (k : Fin sampleMsNetwork.numUsers)
    (a : Fin (sampleMsNetwork.rxUsers k)) (b : Fin sampleMsNetwork.numTx) :
    commChannel sampleMsNetwork sampleIosMS k a b =
      if (k : ℕ) = 0 then (if (b : ℕ) = 0 then 2 else 0)
      else (if (b : ℕ) = 1 then (if (a : ℕ) = 0 then -2 else 2) else 0) := by
  let ios : IosAllocation sampleMsNetwork.numIos := sampleIosMS
  change commChannel sampleMsNetwork ios k a b = _
  rw [commChannel_def, iosMatrix_eq_diagonal_iosTheta]
  simp_rw [Matrix.mul_apply, sum_fin_two (rfl : sampleMsNetwork.numIos = 2),
    Matrix.diagonal_apply]
  have hUR0 (k0 : Fin sampleMsNetwork.numUsers) (hk0 : (k0 : ℕ) = 0)
      (u : Fin (sampleMsNetwork.rxUsers k0)) (v : Fin sampleMsNetwork.numIos) :
      sampleMsNetwork.hUR k0 u v = 2 := by
    let k0' : Fin sampleIsacNetwork.numUsers := ⟨k0, k0.isLt⟩
    have hk' : k0' = ⟨0, sampleIsacNetwork.users_pos⟩ := Fin.ext hk0
    have h := sampleIsacNetwork_hUR_entry k0' ⟨u, u.isLt⟩ ⟨v, v.isLt⟩
    have hEq : sampleMsNetwork.hUR k0 u v =
        sampleIsacNetwork.hUR k0' ⟨u, u.isLt⟩ ⟨v, v.isLt⟩ := rfl
    rw [hEq, h, hk']; simp [signMat]
  have hUR1 (k1 : Fin sampleMsNetwork.numUsers) (hk1 : (k1 : ℕ) = 1)
      (u : Fin (sampleMsNetwork.rxUsers k1)) (v : Fin sampleMsNetwork.numIos) :
      sampleMsNetwork.hUR k1 u v = (2 : ℂ) * (if (u : ℕ) = (v : ℕ) then 1 else -1) := by
    let k1' : Fin sampleIsacNetwork.numUsers := ⟨k1, k1.isLt⟩
    have hk' : k1' = ⟨1, by decide⟩ := Fin.ext hk1
    have h := sampleIsacNetwork_hUR_entry k1' ⟨u, u.isLt⟩ ⟨v, v.isLt⟩
    have hEq : sampleMsNetwork.hUR k1 u v =
        sampleIsacNetwork.hUR k1' ⟨u, u.isLt⟩ ⟨v, v.isLt⟩ := rfl
    rw [hEq, h, hk']; simp [signMat]
  have hRB (u : Fin sampleMsNetwork.numIos) (v : Fin sampleMsNetwork.numTx) :
      sampleMsNetwork.hRB u v = if (u : ℕ) = (v : ℕ) then (1 : ℂ) else 0 := by
    have h := sampleIsacNetwork_hRB_entry ⟨u, u.isLt⟩ ⟨v, v.isLt⟩
    have hEq : sampleMsNetwork.hRB u v = sampleIsacNetwork.hRB ⟨u, u.isLt⟩ ⟨v, v.isLt⟩ := rfl
    rw [hEq, h]; simp [signMat]
  have haR0 : ios.alphaR ⟨0, sampleMsNetwork.numIos_pos⟩ = 1 := rfl
  have haR1 : ios.alphaR ⟨1, by decide⟩ = 0 := rfl
  have hbR0 : ios.betaR ⟨0, sampleMsNetwork.numIos_pos⟩ = 0 := rfl
  have hbR1 : ios.betaR ⟨1, by decide⟩ = 0 := rfl
  have haT0 : ios.alphaT ⟨0, sampleMsNetwork.numIos_pos⟩ = 0 := rfl
  have haT1 : ios.alphaT ⟨1, by decide⟩ = 1 := rfl
  have hbT0 : ios.betaT ⟨0, sampleMsNetwork.numIos_pos⟩ = 0 := rfl
  have hbT1 : ios.betaT ⟨1, by decide⟩ = 0 := rfl
  rcases fin_two_val (rfl : sampleMsNetwork.numUsers = 2) k with hk | hk
  · have hs : sampleMsNetwork.userSide k = .reflective := by
      rw [IsacNetwork.userSide_def, hk]; rfl
    rw [hs, hUR0 k hk, hUR0 k hk, hRB, hRB]
    simp_rw [iosTheta_reflective, thetaR_apply]
    rw [haR0, haR1, hbR0, hbR1]
    rcases fin_two_val (rfl : sampleMsNetwork.rxUsers k = 2) a with ha | ha <;>
      rcases fin_two_val (rfl : sampleMsNetwork.numTx = 2) b with hb | hb <;>
      simp [hk, hb]
  · have hs : sampleMsNetwork.userSide k = .transmissive := by
      rw [IsacNetwork.userSide_def, hk]; rfl
    rw [hs, hUR1 k hk, hUR1 k hk, hRB, hRB]
    simp_rw [iosTheta_transmissive, thetaT_apply]
    rw [haT0, haT1, hbT0, hbT1]
    rcases fin_two_val (rfl : sampleMsNetwork.rxUsers k = 2) a with ha | ha <;>
      rcases fin_two_val (rfl : sampleMsNetwork.numTx = 2) b with hb | hb <;>
      simp [hk, ha, hb]

private lemma sampleMsTx_comm_entry (k : Fin sampleMsNetwork.numUsers)
    (a : Fin sampleMsNetwork.numTx) (s : Fin (sampleMsNetwork.streams k)) :
    sampleMsTxBeamformer.comm k a s =
      if (k : ℕ) = 0 then (1 / 2 : ℂ) else if (a : ℕ) = 0 then 1 / 2 else -(1 / 2) := by
  rw [sampleMsTxBeamformer_def]
  exact sampleTx_comm_entry ⟨k, k.isLt⟩ ⟨a, a.isLt⟩ ⟨s, s.isLt⟩

private lemma sampleMsTx_sensing_entry (t a : Fin sampleMsNetwork.numTx) :
    sampleMsTxBeamformer.sensing t a = if (a : ℕ) = (t : ℕ) then (1 / 2 : ℂ) else 0 := by
  rw [sampleMsTxBeamformer_def]
  exact sampleTx_sensing_entry ⟨t, t.isLt⟩ ⟨a, a.isLt⟩

private lemma sampleMsTx_commCov (k : Fin sampleMsNetwork.numUsers) :
    sampleMsTxBeamformer.toSdr.commCov k =
      (1 / 4 : ℂ) • signMat (if (k : ℕ) = 0 then 1 else -1) := by
  rw [TxBeamformer.toSdr_commCov]; ext a b
  rw [Matrix.mul_apply, sum_fin_one (rfl : sampleMsNetwork.streams k = 1),
    Matrix.conjTranspose_apply, sampleMsTx_comm_entry, sampleMsTx_comm_entry, Matrix.smul_apply,
    smul_eq_mul, signMat]
  rcases fin_two_val rfl k with hk | hk <;> rcases fin_two_val rfl a with ha | ha <;>
    rcases fin_two_val rfl b with hb | hb <;> simp [hk, ha, hb] <;> norm_num

private lemma sampleMsTx_sensingCov (t : Fin sampleMsNetwork.numTx) :
    sampleMsTxBeamformer.toSdr.sensingCov t = Matrix.of fun (a b : Fin sampleMsNetwork.numTx) ↦
      if (a : ℕ) = (t : ℕ) ∧ (b : ℕ) = (t : ℕ) then (1 / 4 : ℂ) else 0 := by
  rw [TxBeamformer.toSdr_sensingCov]; ext a b
  rw [Matrix.vecMulVec_apply, Pi.star_apply, sampleMsTx_sensing_entry, sampleMsTx_sensing_entry]
  by_cases ha : (a : ℕ) = (t : ℕ) <;> by_cases hb : (b : ℕ) = (t : ℕ) <;> simp [ha, hb]
  norm_num

private lemma sampleMsTxBeamformer_totalCov_eq : sampleMsTxBeamformer.toSdr.totalCov =
    (3 / 4 : ℂ) • (1 : Matrix (Fin sampleMsNetwork.numTx) (Fin sampleMsNetwork.numTx) ℂ) := by
  rw [SdrTxBeamformer.totalCov_def]; ext a b
  rw [Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply,
    sum_fin_two (rfl : sampleMsNetwork.numUsers = 2),
    sum_fin_two (rfl : sampleMsNetwork.numTx = 2), sampleMsTx_commCov, sampleMsTx_commCov,
    sampleMsTx_sensingCov, sampleMsTx_sensingCov]
  rcases fin_two_val (rfl : sampleMsNetwork.numTx = 2) a with ha | ha <;>
    rcases fin_two_val (rfl : sampleMsNetwork.numTx = 2) b with hb | hb <;>
    simp [ha, hb, signMat, Matrix.one_apply, Fin.ext_iff] <;> norm_num

private lemma sampleMs_covs_eq (k : Fin sampleMsNetwork.numUsers) :
    interferenceNoiseCov sampleMsNetwork sampleIosMS sampleMsTxBeamformer.toSdr k =
        1 + (2 : ℂ) • signMat (if (k : ℕ) = 0 then 1 else -1) ∧
      totalRxCov sampleMsNetwork sampleIosMS sampleMsTxBeamformer.toSdr k =
        1 + (3 : ℂ) • signMat (if (k : ℕ) = 0 then 1 else -1) := by
  let net := sampleMsNetwork; let ios : IosAllocation net.numIos := sampleIosMS
  let W : SdrTxBeamformer net := sampleMsTxBeamformer.toSdr
  have hS : totalRxCov net ios W k = 1 + (3 : ℂ) • signMat (if (k : ℕ) = 0 then 1 else -1) := by
    rw [totalRxCov_eq_add_totalCov, show net.userNoiseVar k = 1 from rfl, one_smul]
    ext a b
    rw [Matrix.add_apply, Matrix.mul_apply, sum_fin_two (rfl : net.numTx = 2),
      Matrix.mul_apply, sum_fin_two (rfl : net.numTx = 2),
      Matrix.mul_apply, sum_fin_two (rfl : net.numTx = 2),
      Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
      sampleMsTxBeamformer_totalCov_eq, sampleMs_commChannel_entry, sampleMs_commChannel_entry,
      sampleMs_commChannel_entry, sampleMs_commChannel_entry]
    simp only [Matrix.smul_apply, smul_eq_mul, signMat]
    rcases fin_two_val rfl k with hk | hk <;> rcases fin_two_val rfl a with ha | ha <;>
      rcases fin_two_val rfl b with hb | hb <;>
      simp [hk, ha, hb, Matrix.one_apply, Fin.ext_iff] <;> norm_num
  refine ⟨?_, hS⟩; rw [eq_sub_of_add_eq (totalRxCov_def net ios W k).symm, hS]
  ext a b
  rw [Matrix.sub_apply, Matrix.mul_apply, sum_fin_two (rfl : net.numTx = 2),
    Matrix.mul_apply, sum_fin_two (rfl : net.numTx = 2),
    Matrix.mul_apply, sum_fin_two (rfl : net.numTx = 2),
    Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
    sampleMsTx_commCov, sampleMs_commChannel_entry, sampleMs_commChannel_entry,
    sampleMs_commChannel_entry, sampleMs_commChannel_entry]
  simp only [Matrix.smul_apply, smul_eq_mul, signMat]
  rcases fin_two_val rfl k with hk | hk <;> rcases fin_two_val rfl a with ha | ha <;>
    rcases fin_two_val rfl b with hb | hb <;>
    simp [hk, ha, hb, Matrix.one_apply, Fin.ext_iff] <;> norm_num

/-- Mode-switching Problem (P3) feasibility of `(sampleMsNetwork, sampleMsTxBeamformer,
sampleIosMS)`. -/
theorem sample_ms_problemP3Feasible :
    ProblemP3Feasible sampleMsNetwork sampleMsTxBeamformer sampleIosMS := by
  let net := sampleMsNetwork; let ios : IosAllocation net.numIos := sampleIosMS
  change ProblemP3Feasible net sampleMsTxBeamformer ios
  refine (ProblemP3Feasible_iff net sampleMsTxBeamformer ios).mpr
    ⟨((MSFeasible_iff _).mp sample_msFeasible).1, fun k ↦ ?_⟩
  obtain ⟨hJ, hS⟩ := sampleMs_covs_eq k
  have hs : (if (k : ℕ) = 0 then (1 : ℂ) else -1) = 1 ∨
      (if (k : ℕ) = 0 then (1 : ℂ) else -1) = -1 := by by_cases h : (k : ℕ) = 0 <;> simp [h]
  rw [achievableRate_eq_logDet_sub, hS, hJ,
    det_one_add_signMat (rfl : net.rxUsers k = 2) 3 _ hs,
    det_one_add_signMat (rfl : net.rxUsers k = 2) 2 _ hs]
  change Real.log (7 / 5) ≤ Real.log (Complex.re ((1 + 3) ^ 2 - 3 ^ 2)) -
    Real.log (Complex.re ((1 + 2) ^ 2 - 2 ^ 2))
  norm_num; rw [Real.log_div (by norm_num) (by norm_num)]

/-- Feasibility witness for Mode-Switching Problem (P4) on `(sampleMsNetwork, sampleIosMS)`. -/
theorem sample_problemP4Feasible :
    let g : Fin sampleMsNetwork.numTargets → (Fin sampleMsNetwork.numRx → ℂ) :=
      fun _ ↦ ![(1 : ℂ), 0]
    let q := minTargetSINR sampleMsNetwork sampleIosMS sampleMsTxBeamformer g
    ProblemP4Feasible sampleMsNetwork sampleMsTxBeamformer
      (fun k ↦ (mseMatrix sampleMsNetwork sampleIosMS sampleMsTxBeamformer k
        (optMmseEqualizer sampleMsNetwork sampleIosMS sampleMsTxBeamformer k))⁻¹)
      (fun k ↦ optMmseEqualizer sampleMsNetwork sampleIosMS sampleMsTxBeamformer k)
      g q q sampleIosMS := by
  intro g q; let net := sampleMsNetwork; let ios : IosAllocation net.numIos := sampleIosMS
  have hg : ∀ i : Fin net.numTargets, g i ≠ 0 := fun _ h ↦
    (one_ne_zero : (1 : ℂ) ≠ 0) (congrFun h ⟨0, net.numRx_pos⟩)
  change ProblemP4Feasible net sampleMsTxBeamformer _ _ g q q ios
  rw [ProblemP4Feasible_def]
  refine ⟨p31WmmseFeasible_of_p3Feasible sample_ms_problemP3Feasible, fun i ↦ ?_⟩
  rw [← le_div_iff₀ (sensingNoiseCoeff_pos net (hg i)), ← p31TargetMargin_def]
  exact (le_p31MinMargin_iff net sampleMsTxBeamformer.toSdr g q ios).mp
    ((le_p31MinMargin_iff_le_minTargetSINRSdr net sampleMsTxBeamformer.toSdr hg q ios).mpr
      (minTargetSINR_eq_sdr net ios sampleMsTxBeamformer g).le) i

/-- Non-degenerate Mode-Switching Problem (P4) monotonicity witness instantiating
`ms_p4_monotone` on `(sampleMsNetwork, sampleIosMS, sampleMsTxBeamformer)`. -/
theorem sample_ms_p4_monotone :
    let g : Fin sampleMsNetwork.numTargets → (Fin sampleMsNetwork.numRx → ℂ) :=
      fun _ ↦ ![(1 : ℂ), 0]
    let q := minTargetSINR sampleMsNetwork sampleIosMS sampleMsTxBeamformer g
    ProblemP4Feasible sampleMsNetwork sampleMsTxBeamformer
      (fun k ↦ (mseMatrix sampleMsNetwork sampleIosMS sampleMsTxBeamformer k
        (optMmseEqualizer sampleMsNetwork sampleIosMS sampleMsTxBeamformer k))⁻¹)
      (fun k ↦ optMmseEqualizer sampleMsNetwork sampleIosMS sampleMsTxBeamformer k)
      g q q sampleIosMS ∧
    ProblemP3Feasible sampleMsNetwork sampleMsTxBeamformer sampleIosMS ∧
    q ≤ minTargetSINR sampleMsNetwork sampleIosMS sampleMsTxBeamformer g := by
  intro g q
  exact ms_p4_monotone sampleMsNetwork sampleMsTxBeamformer g
    (fun _ h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (congrFun h ⟨0, sampleMsNetwork.numRx_pos⟩))
    sampleIosMS sampleIosMS sample_msFeasible sample_ms_problemP3Feasible zero_le_one
    sample_problemP4Feasible le_rfl

/-! ### 3. Time-Switching (P5) Witnesses -/

private lemma iosMatrix_sampleTS {N : ℕ} (hN : N = 2) (ts : TimeSwitchSchedule N)
    (hts : ts = hN ▸ sampleTS) (s : AreaSide) : iosMatrix ts.toIosAllocation s = 1 := by
  subst hN hts; cases s <;>
    [rw [iosMatrix_reflective, ThetaR_toIosAllocation];
     rw [iosMatrix_transmissive, ThetaT_toIosAllocation]] <;>
    (ext a b; fin_cases a <;> fin_cases b <;> simp [tsThetaR_apply, tsThetaT_apply, sampleTS_def])

private lemma sampleTS_commChannel (hIos : sampleIsacNetwork.numIos = 2)
    (ts : TimeSwitchSchedule sampleIsacNetwork.numIos) (hts : ts = hIos ▸ sampleTS)
    (k : Fin sampleIsacNetwork.numUsers) :
    commChannel sampleIsacNetwork ts.toIosAllocation k =
      ((2 : ℝ) : ℂ) • signMat (if (k : ℕ) = 0 then 1 else -1) := by
  rw [commChannel_def, iosMatrix_sampleTS hIos ts hts, Matrix.mul_one]
  ext a b; rw [Matrix.mul_apply, sum_fin_two hIos, sampleIsacNetwork_hUR_entry,
    sampleIsacNetwork_hUR_entry, sampleIsacNetwork_hRB_entry, sampleIsacNetwork_hRB_entry,
    Matrix.smul_apply, smul_eq_mul, signMat]
  fin_cases k <;> fin_cases a <;> fin_cases b <;> simp [signMat]

private lemma sampleTS_covs_eq (hIos : sampleIsacNetwork.numIos = 2)
    (ts : TimeSwitchSchedule sampleIsacNetwork.numIos) (hts : ts = hIos ▸ sampleTS)
    (k : Fin sampleIsacNetwork.numUsers) :
    interferenceNoiseCov sampleIsacNetwork ts.toIosAllocation sampleTxBeamformer.toSdr k =
        1 + (2 : ℂ) • signMat (if (k : ℕ) = 0 then 1 else -1) ∧
      totalRxCov sampleIsacNetwork ts.toIosAllocation sampleTxBeamformer.toSdr k =
        1 + (6 : ℂ) • signMat (if (k : ℕ) = 0 then 1 else -1) := by
  let net := sampleIsacNetwork; let ios := ts.toIosAllocation
  let W := sampleTxBeamformer.toSdr; let s : ℂ := if (k : ℕ) = 0 then 1 else -1
  have hs : s = 1 ∨ s = -1 := by by_cases h : (k : ℕ) = 0 <;> simp [s, h]
  have hH : commChannel net ios k = ((2 : ℝ) : ℂ) • signMat s :=
    sampleTS_commChannel hIos ts hts k
  have htot : commChannel net ios k * W.totalCov * (commChannel net ios k)ᴴ =
      (6 : ℂ) • signMat s := by
    rw [hH, sampleTxBeamformer_totalCov_eq, signMat_quad_diag (rfl : net.rxUsers k = 2)
      (rfl : net.numTx = 2) 2 (3 / 4) s hs]; norm_num
  have hcomm : commChannel net ios k * W.commCov k * (commChannel net ios k)ᴴ =
      (4 : ℂ) • signMat s := by
    rw [hH, sampleTx_commCov k, Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, Matrix.mul_smul, Matrix.smul_mul,
      signMat_conjTranspose hs, Matrix.smul_mul,
      show (if (k : ℕ) = 0 then (1 : ℂ) else -1) = s from rfl,
      signMat_triple (rfl : net.rxUsers k = 2) (rfl : net.numTx = 2) hs,
      smul_smul, smul_smul, smul_smul]; congr 1; norm_num
  have hS : totalRxCov net ios W k = 1 + (6 : ℂ) • signMat s := by
    rw [totalRxCov_eq_add_totalCov, htot, show net.userNoiseVar k = 1 from rfl, one_smul]
  have hJ : interferenceNoiseCov net ios W k = 1 + (2 : ℂ) • signMat s := by
    rw [eq_sub_of_add_eq (totalRxCov_def net ios W k).symm, hS, hcomm, add_sub_assoc,
      ← sub_smul]; norm_num
  exact ⟨hJ, hS⟩

private lemma sampleTS_rate_ge (hIos : sampleIsacNetwork.numIos = 2)
    (ts : TimeSwitchSchedule sampleIsacNetwork.numIos) (hts : ts = hIos ▸ sampleTS)
    (k : Fin sampleIsacNetwork.numUsers) :
    sampleIsacNetwork.rateThreshold ≤ tsAchievableRate sampleIsacNetwork ts
      sampleTxBeamformer k := by
  let net := sampleIsacNetwork; obtain ⟨hJ, hS⟩ := sampleTS_covs_eq hIos ts hts k
  have hs : (if (k : ℕ) = 0 then (1 : ℂ) else -1) = 1 ∨
      (if (k : ℕ) = 0 then (1 : ℂ) else -1) = -1 := by by_cases h : (k : ℕ) = 0 <;> simp [h]
  have hw : tsTimeWeightUser net ts k = 1 / 2 := by
    rw [tsTimeWeightUser_def]; subst hts; split_ifs <;> simp [sampleTS_def]
  rw [tsAchievableRate_def, hw, achievableRate_eq_logDet_sub, hS, hJ,
    det_one_add_signMat (rfl : net.rxUsers k = 2) 6 _ hs,
    det_one_add_signMat (rfl : net.rxUsers k = 2) 2 _ hs]
  change Real.log 2 / 2 ≤ 1 / 2 * (Real.log (Complex.re ((1 + 6) ^ 2 - 6 ^ 2)) -
    Real.log (Complex.re ((1 + 2) ^ 2 - 2 ^ 2)))
  norm_num; rw [← Real.log_div (by norm_num) (by norm_num),
    show (1 / 2 : ℝ) * Real.log (13 / 5) = Real.log (13 / 5) / 2 by ring]
  exact div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) (by norm_num)) (by norm_num)

private lemma sampleTS_sensing_quad_eq (hIos : sampleIsacNetwork.numIos = 2)
    (ts : TimeSwitchSchedule sampleIsacNetwork.numIos) (hts : ts = hIos ▸ sampleTS)
    (i : Fin sampleIsacNetwork.numTargets) :
    Complex.re (star (e0 (n := sampleIsacNetwork.numRx)) ⬝ᵥ
      ((sensingChannel sampleIsacNetwork ts.toIosAllocation i *
        sampleTxBeamformer.toSdr.totalCov *
        (sensingChannel sampleIsacNetwork ts.toIosAllocation i)ᴴ) *ᵥ e0)) = 3 / 2 := by
  let net := sampleIsacNetwork; let ios := ts.toIosAllocation
  let s : ℂ := if (i : ℕ) = 0 then 1 else -1
  have hs : s = 1 ∨ s = -1 := by by_cases h : (i : ℕ) = 0 <;> simp [s, h]
  have hS : sensingChannel net ios i = ((1 : ℝ) : ℂ) • signMat s := by
    rw [Complex.ofReal_one, one_smul, sensingChannel_def, iosMatrix_sampleTS hIos ts hts,
      Matrix.mul_one]
    ext a b; rw [Matrix.mul_apply, sum_fin_two hIos, sampleIsacNetwork_targetResp_entry,
      sampleIsacNetwork_targetResp_entry, sampleIsacNetwork_hRB_entry, sampleIsacNetwork_hRB_entry]
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [s, signMat]
  rw [hS, sampleTxBeamformer_totalCov_eq,
    quad_signMat (rfl : net.numRx = 2) (rfl : net.numTx = 2) 1 (3 / 4) hs]; norm_num

private lemma sampleTS_minTargetSINR_eq :
    tsMinTargetSINR sampleIsacNetwork sampleTS sampleTxBeamformer (fun _ ↦ ![(1 : ℂ), 0]) =
      3 / 4 := by
  let net := sampleIsacNetwork; let ts : TimeSwitchSchedule net.numIos := sampleTS
  have hterm (i : Fin net.numTargets) :
      tsTargetSINRSdr net ts sampleTxBeamformer.toSdr (fun _ ↦ e0) i = 3 / 4 := by
    rw [tsTargetSINRSdr_def, targetSINRSdr_eq_sum, sameSectorTargets_empty_of_one rfl rfl i,
      Finset.sum_empty, zero_add, sampleTS_sensing_quad_eq rfl ts rfl i,
      show tsTimeWeightTarget net ts i = 1 / 2 by
        rw [tsTimeWeightTarget_def]; split_ifs <;> simp [ts, sampleTS_def],
      show net.rcsCoeff i = 1 from rfl, show net.targetNoiseVar i = 1 from rfl]
    change (1 / 2 : ℝ) * (1 ^ 2 * (3 / 2) / (1 * ∑ r : Fin 2, ‖(e0 : Fin 2 → ℂ) r‖ ^ 2)) = 3 / 4
    simp [e0]; norm_num
  have hg := const_vec_two_eq_e0 (rfl : net.numRx = 2) (fun _ : Fin net.numTargets ↦ ![(1 : ℂ), 0])
    rfl
  change tsMinTargetSINR net ts sampleTxBeamformer (fun _ ↦ ![(1 : ℂ), 0]) = 3 / 4
  rw [hg, tsMinTargetSINR_eq_sdr, tsMinTargetSINRSdr_def]
  exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ (⟨0, net.targets_pos⟩ :
    Fin net.numTargets))).trans_eq (hterm ⟨0, net.targets_pos⟩))
    (Finset.le_inf' _ _ fun i _ ↦ (hterm i).ge)

/-- Feasibility witness for Time-Switching Problem (P5) on `(sampleIsacNetwork, sampleTS)`. -/
theorem sample_problemP5Feasible :
    let g : Fin sampleIsacNetwork.numTargets → (Fin sampleIsacNetwork.numRx → ℂ) :=
      fun _ ↦ ![(1 : ℂ), 0]
    let aRef := fun i ↦ tsTimeWeightTarget sampleIsacNetwork sampleTS i
    let bRef := fun i ↦ Complex.re (sensingLiftSig sampleIsacNetwork sampleTxBeamformer.toSdr g i *
      homogLift (iosThetaForTarget sampleIsacNetwork sampleTS.toIosAllocation i) 1).trace
    ProblemP5Feasible sampleIsacNetwork sampleTxBeamformer
      (fun k ↦ (mseMatrix sampleIsacNetwork sampleTS.toIosAllocation sampleTxBeamformer k
        (optMmseEqualizer sampleIsacNetwork sampleTS.toIosAllocation sampleTxBeamformer k))⁻¹)
      (fun k ↦ optMmseEqualizer sampleIsacNetwork sampleTS.toIosAllocation sampleTxBeamformer k)
      g (3 / 4) (3 / 4) aRef bRef sampleTS := by
  intro g aRef bRef; let net := sampleIsacNetwork; let ts : TimeSwitchSchedule net.numIos :=
    sampleTS
  have hg : g = fun _ ↦ e0 := const_vec_two_eq_e0 (rfl : net.numRx = 2) g rfl
  change ProblemP5Feasible net sampleTxBeamformer _ _ g (3 / 4) (3 / 4) aRef bRef ts
  rw [ProblemP5Feasible_def]; refine ⟨sample_tsFeasible, fun k ↦ ?_, fun i ↦ ?_⟩
  · rw [tsWmmseConstraintRepaired_def]
    change tsTimeWeightUser net ts k * wmmseRateObj
      (mseMatrix net ts.toIosAllocation sampleTxBeamformer k
        (optMmseEqualizer net ts.toIosAllocation sampleTxBeamformer k))⁻¹
      (mseMatrix net ts.toIosAllocation sampleTxBeamformer k
        (optMmseEqualizer net ts.toIosAllocation sampleTxBeamformer k)) ≤
      tsTimeWeightUser net ts k * ↑(net.streams k) - net.rateThreshold
    rw [wmmseRateObj_at_opt]
    have hr := sampleTS_rate_ge rfl ts rfl k; rw [tsAchievableRate_def] at hr; linarith
  · change (3 / 4 : ℝ) * sensingNoiseCoeff net g i ≤ tsDcLowerBound
      (tsTimeWeightTarget net ts i)
      (Complex.re (sensingLiftSig net sampleTxBeamformer.toSdr g i *
        homogLift (iosThetaForTarget net ts.toIosAllocation i) 1).trace)
      (tsTimeWeightTarget net ts i)
      (Complex.re (sensingLiftSig net sampleTxBeamformer.toSdr g i *
        homogLift (iosThetaForTarget net ts.toIosAllocation i) 1).trace) -
      (3 / 4 : ℝ) * Complex.re (sensingLiftInterf net sampleTxBeamformer.toSdr g i *
        homogLift (iosThetaForTarget net ts.toIosAllocation i) 1).trace
    rw [tsDcLowerBound_self, hg, re_trace_sensingLiftSig_mul_homogLift,
      re_trace_sensingLiftInterf_mul_homogLift, sameSectorTargets_empty_of_one rfl rfl i,
      Finset.sum_empty, sensingNoiseCoeff_def, show net.rcsCoeff i = 1 from rfl,
      show net.targetNoiseVar i = 1 from rfl, one_pow,
      one_mul, sampleTS_sensing_quad_eq rfl ts rfl i,
      show tsTimeWeightTarget net ts i = 1 / 2 by
        rw [tsTimeWeightTarget_def]; split_ifs <;> simp [ts, sampleTS_def]]
    rw [sum_fin_two (rfl : net.numRx = 2)]; simp [e0]; norm_num

/-- Non-degenerate Time-Switching Problem (P5) monotonicity witness instantiating
`ts_p5_monotone` on `(sampleIsacNetwork, sampleTS, sampleTxBeamformer)`. -/
theorem sample_ts_p5_monotone :
    let g : Fin sampleIsacNetwork.numTargets → (Fin sampleIsacNetwork.numRx → ℂ) :=
      fun _ ↦ ![(1 : ℂ), 0]
    let q := tsMinTargetSINR sampleIsacNetwork sampleTS sampleTxBeamformer g
    let aRef := fun i ↦ tsTimeWeightTarget sampleIsacNetwork sampleTS i
    let bRef := fun i ↦ Complex.re (sensingLiftSig sampleIsacNetwork sampleTxBeamformer.toSdr g i *
      homogLift (iosThetaForTarget sampleIsacNetwork sampleTS.toIosAllocation i) 1).trace
    ProblemP5Feasible sampleIsacNetwork sampleTxBeamformer
      (fun k ↦ (mseMatrix sampleIsacNetwork sampleTS.toIosAllocation sampleTxBeamformer k
        (optMmseEqualizer sampleIsacNetwork sampleTS.toIosAllocation sampleTxBeamformer k))⁻¹)
      (fun k ↦ optMmseEqualizer sampleIsacNetwork sampleTS.toIosAllocation sampleTxBeamformer k)
      g q q aRef bRef sampleTS ∧
    (∀ k : Fin sampleIsacNetwork.numUsers,
      sampleIsacNetwork.rateThreshold ≤
        tsAchievableRate sampleIsacNetwork sampleTS sampleTxBeamformer k) ∧
    q ≤ tsMinTargetSINR sampleIsacNetwork sampleTS sampleTxBeamformer g := by
  intro g q aRef bRef
  have hp5 : ProblemP5Feasible sampleIsacNetwork sampleTxBeamformer
      (fun k ↦ (mseMatrix sampleIsacNetwork sampleTS.toIosAllocation sampleTxBeamformer k
        (optMmseEqualizer sampleIsacNetwork sampleTS.toIosAllocation sampleTxBeamformer k))⁻¹)
      (fun k ↦ optMmseEqualizer sampleIsacNetwork sampleTS.toIosAllocation sampleTxBeamformer k)
      g q q aRef bRef sampleTS := by
    have h := sample_problemP5Feasible
    dsimp only at h
    rwa [← sampleTS_minTargetSINR_eq] at h
  exact ts_p5_monotone sampleIsacNetwork sampleTxBeamformer g
    (fun _ h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (congrFun h ⟨0, sampleIsacNetwork.numRx_pos⟩))
    sampleTS sampleTS sample_tsFeasible (sampleTS_rate_ge rfl sampleTS rfl) q le_rfl hp5

/-! ### 4. Algorithm 1 Fixed-Point and Convergence Witness -/

/-- Non-degenerate 2-Tx, 2-Rx, 2-IOS-element, 2-user, 2-target network on which
`(sampleIosES, sampleAlg1Beamformer, g*)` forms an exact Algorithm 1 fixed point. -/
@[expose] def sampleAlg1Network : IsacNetwork :=
  { numTx := 2, numRx := 2, iosHoriz := 2, iosVert := 1, usersRefl := 1, usersTrans := 1,
    targetsRefl := 1, targetsTrans := 1, numTx_pos := by decide, numRx_pos := by decide,
    iosHoriz_pos := by decide, iosVert_pos := by decide, users_pos := by decide,
    targets_pos := by decide, rxUsers := fun _ ↦ 2, streams := fun _ ↦ 1,
    streams_pos := fun _ ↦ by decide, streams_le_tx := fun _ ↦ by decide,
    streams_le_rx := fun _ ↦ by decide, rcsCoeff := fun _ ↦ 1, userNoiseVar := fun _ ↦ 1,
    userNoiseVar_pos := fun _ ↦ by norm_num, targetNoiseVar := fun _ ↦ 1,
    targetNoiseVar_pos := fun _ ↦ by norm_num, maxPower := 2, maxPower_pos := by norm_num,
    rateThreshold := Real.log (6 / 5) / 2, hRB := (1 : Matrix (Fin 2) (Fin 2) ℂ),
    hUR := fun k ↦ if (k : ℕ) = 0 then Matrix.of ![![1, 0], ![0, 0]]
      else Matrix.of ![![0, 0], ![0, 1]],
    targetResp := fun _ ↦ Matrix.of ![![1, 0], ![0, 0]] }
theorem sampleAlg1Network_def : sampleAlg1Network = {
    numTx := 2, numRx := 2, iosHoriz := 2, iosVert := 1, usersRefl := 1, usersTrans := 1,
    targetsRefl := 1, targetsTrans := 1, numTx_pos := by decide, numRx_pos := by decide,
    iosHoriz_pos := by decide, iosVert_pos := by decide, users_pos := by decide,
    targets_pos := by decide, rxUsers := fun _ ↦ 2, streams := fun _ ↦ 1,
    streams_pos := fun _ ↦ by decide, streams_le_tx := fun _ ↦ by decide,
    streams_le_rx := fun _ ↦ by decide, rcsCoeff := fun _ ↦ 1, userNoiseVar := fun _ ↦ 1,
    userNoiseVar_pos := fun _ ↦ by norm_num, targetNoiseVar := fun _ ↦ 1,
    targetNoiseVar_pos := fun _ ↦ by norm_num, maxPower := 2, maxPower_pos := by norm_num,
    rateThreshold := Real.log (6 / 5) / 2, hRB := 1,
    hUR := fun k ↦ if (k : ℕ) = 0 then Matrix.of ![![1, 0], ![0, 0]]
      else Matrix.of ![![0, 0], ![0, 1]],
    targetResp := fun _ ↦ Matrix.of ![![1, 0], ![0, 0]] } := by rfl

/-- Orthogonal active transmit beamformer for `sampleAlg1Network` attaining `totalCov = 1` and
power `tr(totalCov) = 2 = maxPower`. -/
def sampleAlg1Beamformer : TxBeamformer sampleAlg1Network where
  comm k := if (k : ℕ) = 0 then Matrix.of ![![((Real.sqrt (1 / 2) : ℝ) : ℂ)], ![0]]
    else Matrix.of ![![0], ![((Real.sqrt (1 / 2) : ℝ) : ℂ)]]
  sensing t := if (t : ℕ) = 0 then ![((Real.sqrt (1 / 2) : ℝ) : ℂ), 0]
    else ![0, ((Real.sqrt (1 / 2) : ℝ) : ℂ)]
theorem sampleAlg1Beamformer_def : sampleAlg1Beamformer =
    { comm := fun k ↦ if (k : ℕ) = 0 then Matrix.of ![![((Real.sqrt (1 / 2) : ℝ) : ℂ)], ![0]]
        else Matrix.of ![![0], ![((Real.sqrt (1 / 2) : ℝ) : ℂ)]],
      sensing := fun t ↦ if (t : ℕ) = 0 then ![((Real.sqrt (1 / 2) : ℝ) : ℂ), 0]
        else ![0, ((Real.sqrt (1 / 2) : ℝ) : ℂ)] } := by rfl

private lemma sqrt_half_sq :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
  rw [← mul_inv, sample_sqrt_two_sq]; norm_num
private lemma sampleAlg1_comm_fin2 (k a : Fin 2) (s : Fin 1) :
    sampleAlg1Beamformer.comm k a s =
      if (a : ℕ) = (k : ℕ) then ((Real.sqrt (1 / 2) : ℝ) : ℂ) else 0 := by
  rw [sampleAlg1Beamformer_def]
  fin_cases k <;> fin_cases a <;> fin_cases s <;> rfl
private lemma sampleAlg1_comm_entry (k : Fin sampleAlg1Network.numUsers)
    (a : Fin sampleAlg1Network.numTx) (s : Fin (sampleAlg1Network.streams k)) :
    sampleAlg1Beamformer.comm k a s =
      if (a : ℕ) = (k : ℕ) then ((Real.sqrt (1 / 2) : ℝ) : ℂ) else 0 :=
  sampleAlg1_comm_fin2 ⟨k, k.isLt⟩ ⟨a, a.isLt⟩ ⟨s, s.isLt⟩
private lemma sampleAlg1_sensing_fin2 (t a : Fin 2) :
    sampleAlg1Beamformer.sensing t a =
      if (a : ℕ) = (t : ℕ) then ((Real.sqrt (1 / 2) : ℝ) : ℂ) else 0 := by
  rw [sampleAlg1Beamformer_def]
  fin_cases t <;> fin_cases a <;> rfl
private lemma sampleAlg1_sensing_entry (t a : Fin sampleAlg1Network.numTx) :
    sampleAlg1Beamformer.sensing t a =
      if (a : ℕ) = (t : ℕ) then ((Real.sqrt (1 / 2) : ℝ) : ℂ) else 0 :=
  sampleAlg1_sensing_fin2 ⟨t, t.isLt⟩ ⟨a, a.isLt⟩
private lemma sampleAlg1_commCov_entry (k : Fin sampleAlg1Network.numUsers)
    (a b : Fin sampleAlg1Network.numTx) :
    sampleAlg1Beamformer.toSdr.commCov k a b =
      if (a : ℕ) = (k : ℕ) ∧ (b : ℕ) = (k : ℕ) then (1 / 2 : ℂ) else 0 := by
  rw [TxBeamformer.toSdr_commCov, Matrix.mul_apply,
    sum_fin_one (rfl : sampleAlg1Network.streams k = 1), Matrix.conjTranspose_apply,
    sampleAlg1_comm_entry, sampleAlg1_comm_entry]
  rcases fin_two_val rfl k with hk | hk <;> rcases fin_two_val rfl a with ha | ha <;>
    rcases fin_two_val rfl b with hb | hb <;> simp [hk, ha, hb, sqrt_half_sq]
private lemma sampleAlg1_sensingCov_entry (t a b : Fin sampleAlg1Network.numTx) :
    sampleAlg1Beamformer.toSdr.sensingCov t a b =
      if (a : ℕ) = (t : ℕ) ∧ (b : ℕ) = (t : ℕ) then (1 / 2 : ℂ) else 0 := by
  rw [TxBeamformer.toSdr_sensingCov, Matrix.vecMulVec_apply, Pi.star_apply,
    sampleAlg1_sensing_entry, sampleAlg1_sensing_entry]
  by_cases ha : (a : ℕ) = (t : ℕ) <;> by_cases hb : (b : ℕ) = (t : ℕ) <;>
    simp [ha, hb, sqrt_half_sq]
private lemma sampleAlg1_totalCov : sampleAlg1Beamformer.toSdr.totalCov =
    (1 : Matrix (Fin sampleAlg1Network.numTx) (Fin sampleAlg1Network.numTx) ℂ) := by
  rw [SdrTxBeamformer.totalCov_def]; ext a b
  rw [Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply,
    sum_fin_two (rfl : sampleAlg1Network.numUsers = 2),
    sum_fin_two (rfl : sampleAlg1Network.numTx = 2), sampleAlg1_commCov_entry,
    sampleAlg1_commCov_entry, sampleAlg1_sensingCov_entry, sampleAlg1_sensingCov_entry]
  rcases fin_two_val rfl a with ha | ha <;> rcases fin_two_val rfl b with hb | hb <;>
    simp [ha, hb, Matrix.one_apply, Fin.ext_iff] <;> norm_num
private lemma sampleAlg1_commChannel_entry (k : Fin sampleAlg1Network.numUsers)
    (a : Fin (sampleAlg1Network.rxUsers k)) (b : Fin sampleAlg1Network.numTx) :
    commChannel sampleAlg1Network sampleIosES k a b =
      if (a : ℕ) = (k : ℕ) ∧ (b : ℕ) = (k : ℕ) then ((Real.sqrt (1 / 2) : ℝ) : ℂ) else 0 := by
  let ios : IosAllocation sampleAlg1Network.numIos := sampleIosES
  change commChannel sampleAlg1Network ios k a b = _
  rw [commChannel_def, iosMatrix_eq_diagonal_iosTheta]
  simp_rw [Matrix.mul_apply, sum_fin_two (rfl : sampleAlg1Network.numIos = 2),
    Matrix.diagonal_apply]
  have hUR0 (k0 : Fin sampleAlg1Network.numUsers) (hk0 : (k0 : ℕ) = 0)
      (u : Fin (sampleAlg1Network.rxUsers k0)) (v : Fin sampleAlg1Network.numIos) :
      sampleAlg1Network.hUR k0 u v = if (u : ℕ) = 0 ∧ (v : ℕ) = 0 then (1 : ℂ) else 0 := by
    have hk' : k0 = ⟨0, sampleAlg1Network.users_pos⟩ := Fin.ext hk0
    subst hk'
    rcases fin_two_val (rfl : sampleAlg1Network.rxUsers _ = 2) u with hu | hu <;>
      rcases fin_two_val (rfl : sampleAlg1Network.numIos = 2) v with hv | hv
    · have hu' : u = ⟨0, by decide⟩ := Fin.ext hu
      have hv' : v = ⟨0, sampleAlg1Network.numIos_pos⟩ := Fin.ext hv
      subst hu' hv'; rfl
    · have hu' : u = ⟨0, by decide⟩ := Fin.ext hu
      have hv' : v = ⟨1, by decide⟩ := Fin.ext hv
      subst hu' hv'; rfl
    · have hu' : u = ⟨1, by decide⟩ := Fin.ext hu
      have hv' : v = ⟨0, sampleAlg1Network.numIos_pos⟩ := Fin.ext hv
      subst hu' hv'; rfl
    · have hu' : u = ⟨1, by decide⟩ := Fin.ext hu
      have hv' : v = ⟨1, by decide⟩ := Fin.ext hv
      subst hu' hv'; rfl
  have hUR1 (k1 : Fin sampleAlg1Network.numUsers) (hk1 : (k1 : ℕ) = 1)
      (u : Fin (sampleAlg1Network.rxUsers k1)) (v : Fin sampleAlg1Network.numIos) :
      sampleAlg1Network.hUR k1 u v = if (u : ℕ) = 1 ∧ (v : ℕ) = 1 then (1 : ℂ) else 0 := by
    have hk' : k1 = ⟨1, by decide⟩ := Fin.ext hk1
    subst hk'
    rcases fin_two_val (rfl : sampleAlg1Network.rxUsers _ = 2) u with hu | hu <;>
      rcases fin_two_val (rfl : sampleAlg1Network.numIos = 2) v with hv | hv
    · have hu' : u = ⟨0, by decide⟩ := Fin.ext hu
      have hv' : v = ⟨0, sampleAlg1Network.numIos_pos⟩ := Fin.ext hv
      subst hu' hv'; rfl
    · have hu' : u = ⟨0, by decide⟩ := Fin.ext hu
      have hv' : v = ⟨1, by decide⟩ := Fin.ext hv
      subst hu' hv'; rfl
    · have hu' : u = ⟨1, by decide⟩ := Fin.ext hu
      have hv' : v = ⟨0, sampleAlg1Network.numIos_pos⟩ := Fin.ext hv
      subst hu' hv'; rfl
    · have hu' : u = ⟨1, by decide⟩ := Fin.ext hu
      have hv' : v = ⟨1, by decide⟩ := Fin.ext hv
      subst hu' hv'; rfl
  have hRB (u : Fin sampleAlg1Network.numIos) (v : Fin sampleAlg1Network.numTx) :
      sampleAlg1Network.hRB u v = if (u : ℕ) = (v : ℕ) then (1 : ℂ) else 0 := by
    rcases fin_two_val (rfl : sampleAlg1Network.numIos = 2) u with hu | hu <;>
      rcases fin_two_val (rfl : sampleAlg1Network.numTx = 2) v with hv | hv
    · have hu' : u = ⟨0, sampleAlg1Network.numIos_pos⟩ := Fin.ext hu
      have hv' : v = ⟨0, sampleAlg1Network.numTx_pos⟩ := Fin.ext hv
      subst hu' hv'; rfl
    · have hu' : u = ⟨0, sampleAlg1Network.numIos_pos⟩ := Fin.ext hu
      have hv' : v = ⟨1, by decide⟩ := Fin.ext hv
      subst hu' hv'; rfl
    · have hu' : u = ⟨1, by decide⟩ := Fin.ext hu
      have hv' : v = ⟨0, sampleAlg1Network.numTx_pos⟩ := Fin.ext hv
      subst hu' hv'; rfl
    · have hu' : u = ⟨1, by decide⟩ := Fin.ext hu
      have hv' : v = ⟨1, by decide⟩ := Fin.ext hv
      subst hu' hv'; rfl
  have haR0 : ios.alphaR ⟨0, sampleAlg1Network.numIos_pos⟩ = 1 / 2 := rfl
  have haR1 : ios.alphaR ⟨1, by decide⟩ = 1 / 2 := rfl
  have hbR0 : ios.betaR ⟨0, sampleAlg1Network.numIos_pos⟩ = 0 := rfl
  have hbR1 : ios.betaR ⟨1, by decide⟩ = 0 := rfl
  have haT0 : ios.alphaT ⟨0, sampleAlg1Network.numIos_pos⟩ = 1 / 2 := rfl
  have haT1 : ios.alphaT ⟨1, by decide⟩ = 1 / 2 := rfl
  have hbT0 : ios.betaT ⟨0, sampleAlg1Network.numIos_pos⟩ = 0 := rfl
  have hbT1 : ios.betaT ⟨1, by decide⟩ = 0 := rfl
  rcases fin_two_val (rfl : sampleAlg1Network.numUsers = 2) k with hk | hk
  · have hs : sampleAlg1Network.userSide k = .reflective := by
      rw [IsacNetwork.userSide_def, hk]; rfl
    rw [hs, hUR0 k hk, hUR0 k hk, hRB, hRB]
    simp_rw [iosTheta_reflective, thetaR_apply]
    rw [haR0, haR1, hbR0, hbR1]
    rcases fin_two_val (rfl : sampleAlg1Network.rxUsers k = 2) a with ha | ha <;>
      rcases fin_two_val (rfl : sampleAlg1Network.numTx = 2) b with hb | hb <;>
      simp [hk, ha, hb]
  · have hs : sampleAlg1Network.userSide k = .transmissive := by
      rw [IsacNetwork.userSide_def, hk]; rfl
    rw [hs, hUR1 k hk, hUR1 k hk, hRB, hRB]
    simp_rw [iosTheta_transmissive, thetaT_apply]
    rw [haT0, haT1, hbT0, hbT1]
    rcases fin_two_val (rfl : sampleAlg1Network.rxUsers k = 2) a with ha | ha <;>
      rcases fin_two_val (rfl : sampleAlg1Network.numTx = 2) b with hb | hb <;>
      simp [hk, ha, hb]
private lemma sampleAlg1_covs_eq (k : Fin sampleAlg1Network.numUsers) :
    interferenceNoiseCov sampleAlg1Network sampleIosES sampleAlg1Beamformer.toSdr k =
        (if (k : ℕ) = 0 then Matrix.of ![![5 / 4, 0], ![0, 1]]
        else Matrix.of ![![1, 0], ![0, 5 / 4]]) ∧
      totalRxCov sampleAlg1Network sampleIosES sampleAlg1Beamformer.toSdr k =
        (if (k : ℕ) = 0 then Matrix.of ![![3 / 2, 0], ![0, 1]]
        else Matrix.of ![![1, 0], ![0, 3 / 2]]) := by
  let net := sampleAlg1Network; let ios : IosAllocation net.numIos := sampleIosES
  let W := sampleAlg1Beamformer.toSdr
  have hS : totalRxCov net ios W k = if (k : ℕ) = 0 then Matrix.of ![![3 / 2, 0], ![0, 1]]
      else Matrix.of ![![1, 0], ![0, 3 / 2]] := by
    rw [totalRxCov_eq_add_totalCov, show net.userNoiseVar k = 1 from rfl, one_smul]
    ext a b
    rw [Matrix.add_apply]
    have hadd : (1 : Matrix (Fin (net.rxUsers k)) (Fin (net.rxUsers k)) ℂ) a b +
        (commChannel net ios k * W.totalCov * (commChannel net ios k)ᴴ) a b =
        (if (k : ℕ) = 0 then (Matrix.of ![![3 / 2, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℂ)
        else Matrix.of ![![1, 0], ![0, 3 / 2]]) ⟨a, a.isLt⟩ ⟨b, b.isLt⟩ := by
      rw [Matrix.mul_apply, sum_fin_two (rfl : net.numTx = 2),
        Matrix.mul_apply, sum_fin_two (rfl : net.numTx = 2),
        Matrix.mul_apply, sum_fin_two (rfl : net.numTx = 2),
        Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
        sampleAlg1_totalCov, sampleAlg1_commChannel_entry, sampleAlg1_commChannel_entry,
        sampleAlg1_commChannel_entry, sampleAlg1_commChannel_entry]
      have h1 : (1 : Matrix (Fin (net.rxUsers k)) (Fin (net.rxUsers k)) ℂ) a b =
          if (a : ℕ) = (b : ℕ) then 1 else 0 := by
        simp only [Matrix.one_apply, Fin.ext_iff]
      rw [h1]
      rcases fin_two_val rfl k with hk | hk <;> rcases fin_two_val rfl a with ha | ha <;>
        rcases fin_two_val rfl b with hb | hb <;>
        simp [hk, ha, hb, sqrt_half_sq] <;> norm_num
    exact hadd
  refine ⟨?_, hS⟩
  have hJ : interferenceNoiseCov net ios W k =
      totalRxCov net ios W k - commChannel net ios k * W.commCov k * (commChannel net ios k)ᴴ :=
    eq_sub_of_add_eq (totalRxCov_def net ios W k).symm
  ext a b
  rw [hJ, Matrix.sub_apply, hS]
  have hsub : (if (k : ℕ) = 0 then (Matrix.of ![![3 / 2, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℂ)
      else Matrix.of ![![1, 0], ![0, 3 / 2]]) ⟨a, a.isLt⟩ ⟨b, b.isLt⟩ -
      (commChannel net ios k * W.commCov k * (commChannel net ios k)ᴴ) a b =
      (if (k : ℕ) = 0 then (Matrix.of ![![5 / 4, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℂ)
      else Matrix.of ![![1, 0], ![0, 5 / 4]]) ⟨a, a.isLt⟩ ⟨b, b.isLt⟩ := by
    rw [Matrix.mul_apply, sum_fin_two (rfl : net.numTx = 2),
      Matrix.mul_apply, sum_fin_two (rfl : net.numTx = 2),
      Matrix.mul_apply, sum_fin_two (rfl : net.numTx = 2),
      Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
      sampleAlg1_commChannel_entry, sampleAlg1_commChannel_entry,
      sampleAlg1_commChannel_entry, sampleAlg1_commChannel_entry,
      sampleAlg1_commCov_entry, sampleAlg1_commCov_entry,
      sampleAlg1_commCov_entry, sampleAlg1_commCov_entry]
    rcases fin_two_val rfl k with hk | hk <;> rcases fin_two_val rfl a with ha | ha <;>
      rcases fin_two_val rfl b with hb | hb <;>
      simp only [hk, ha, hb, Matrix.of_apply, ↓reduceIte, one_ne_zero, zero_ne_one,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, and_self, and_false, and_true,
        one_div, Real.sqrt_inv, Complex.ofReal_inv, mul_zero,
        zero_mul, add_zero, zero_add, sub_zero, star_inv₀, RCLike.star_def,
        Complex.conj_ofReal, star_zero] <;>
      rw [mul_right_comm ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ _ _, sqrt_half_sq] <;>
      norm_num
  exact hsub

/-- Feasibility of `(sampleAlg1Network, sampleIosES, sampleAlg1Beamformer)` for Problem (P0). -/
theorem sampleAlg1_problemP0Feasible :
    ProblemP0Feasible sampleAlg1Network sampleIosES sampleAlg1Beamformer := by
  let net := sampleAlg1Network; let ios : IosAllocation net.numIos := sampleIosES
  change ProblemP0Feasible net ios sampleAlg1Beamformer
  refine (ProblemP0Feasible_iff net ios sampleAlg1Beamformer).mpr ⟨sampleIosES_feasible, ?_,
    fun k ↦ ?_⟩
  · rw [txPowerMat_def, sampleAlg1_totalCov, Matrix.trace_one, Fintype.card_fin]
    change ((2 : ℕ) : ℝ) ≤ 2; norm_num
  · obtain ⟨hJ, hS⟩ := sampleAlg1_covs_eq k
    have hdetS : (totalRxCov net ios sampleAlg1Beamformer.toSdr k).det = 3 / 2 := by
      rw [hS]
      rcases fin_two_val rfl k with hk | hk
      · have hk' : k = ⟨0, by decide⟩ := Fin.ext hk; subst hk'
        change (Matrix.of ![![(3 / 2 : ℂ), 0], ![0, 1]]).det = 3 / 2
        rw [Matrix.det_fin_two]; simp
      · have hk' : k = ⟨1, by decide⟩ := Fin.ext hk; subst hk'
        change (Matrix.of ![![(1 : ℂ), 0], ![0, 3 / 2]]).det = 3 / 2
        rw [Matrix.det_fin_two]; simp
    have hdetJ : (interferenceNoiseCov net ios sampleAlg1Beamformer.toSdr k).det = 5 / 4 := by
      rw [hJ]
      rcases fin_two_val rfl k with hk | hk
      · have hk' : k = ⟨0, by decide⟩ := Fin.ext hk; subst hk'
        change (Matrix.of ![![(5 / 4 : ℂ), 0], ![0, 1]]).det = 5 / 4
        rw [Matrix.det_fin_two]; simp
      · have hk' : k = ⟨1, by decide⟩ := Fin.ext hk; subst hk'
        change (Matrix.of ![![(1 : ℂ), 0], ![0, 5 / 4]]).det = 5 / 4
        rw [Matrix.det_fin_two]; simp
    rw [achievableRate_eq_logDet_sub, hdetS, hdetJ]; norm_num
    rw [← Real.log_div (by norm_num) (by norm_num)]
    have hpos : (0 : ℝ) < Real.log (6 / 5) := Real.log_pos (by norm_num)
    have hrth : net.rateThreshold = Real.log (6 / 5) / 2 := rfl
    rw [hrth]; norm_num; linarith

private lemma sampleAlg1_radarSignalCov_entry (ios : IosAllocation sampleAlg1Network.numIos)
    (i : Fin sampleAlg1Network.numTargets) (a b : Fin sampleAlg1Network.numRx) :
    radarSignalCov sampleAlg1Network ios sampleAlg1Beamformer.toSdr i a b =
      if (a : ℕ) = 0 ∧ (b : ℕ) = 0 then ((‖iosTheta ios (sampleAlg1Network.targetSide i)
        ⟨0, sampleAlg1Network.numIos_pos⟩‖ ^ 2 : ℝ) : ℂ) else 0 := by
  rw [radarSignalCov_def, sampleAlg1_totalCov, Matrix.mul_one,
    show sampleAlg1Network.rcsCoeff i = 1 from rfl, one_pow, one_smul,
    Matrix.mul_apply, sum_fin_two (rfl : sampleAlg1Network.numTx = 2)]
  simp only [Matrix.conjTranspose_apply, sensingChannel_def, iosMatrix_eq_diagonal_iosTheta]
  simp_rw [Matrix.mul_apply, sum_fin_two (rfl : sampleAlg1Network.numIos = 2),
    Matrix.diagonal_apply]
  fin_cases a <;> fin_cases b <;>
    simp [sampleAlg1Network, Complex.mul_conj, Complex.normSq_eq_norm_sq]
private lemma sampleAlg1_theta_norm_sq {ios : IosAllocation sampleAlg1Network.numIos}
    (hES : ESFeasible ios) (i : Fin sampleAlg1Network.numTargets) :
    ‖iosTheta ios (sampleAlg1Network.targetSide i) ⟨0, sampleAlg1Network.numIos_pos⟩‖ ^ 2 =
      if (i : ℕ) = 0 then ios.alphaR ⟨0, sampleAlg1Network.numIos_pos⟩
      else ios.alphaT ⟨0, sampleAlg1Network.numIos_pos⟩ := by
  rcases fin_two_val (rfl : sampleAlg1Network.numTargets = 2) i with hi | hi
  · have hs : sampleAlg1Network.targetSide i = .reflective := by
      rw [IsacNetwork.targetSide_def, hi]; rfl
    simp only [hi, ↓reduceIte, hs, iosTheta_reflective]
    exact normSq_thetaR ios (hES.alphaR_nonneg _)
  · have hs : sampleAlg1Network.targetSide i = .transmissive := by
      rw [IsacNetwork.targetSide_def, hi]; rfl
    simp only [hi, one_ne_zero, ↓reduceIte, hs, iosTheta_transmissive]
    exact normSq_thetaT ios (hES.alphaT_nonneg _)
private lemma sampleAlg1_targetSINR_eq (ios : IosAllocation sampleAlg1Network.numIos)
    (hES : ESFeasible ios) (i : Fin sampleAlg1Network.numTargets) :
    let gStar := optimalRadarRxVector sampleAlg1Network sampleIosES sampleAlg1Beamformer.toSdr
    targetSINR sampleAlg1Network ios sampleAlg1Beamformer gStar i =
      if (i : ℕ) = 0 then ios.alphaR ⟨0, sampleAlg1Network.numIos_pos⟩
      else ios.alphaT ⟨0, sampleAlg1Network.numIos_pos⟩ := by
  intro gStar; let net := sampleAlg1Network; let ios0 : IosAllocation net.numIos := sampleIosES
  let W := sampleAlg1Beamformer.toSdr
  have hT (j : IosAllocation net.numIos) : radarInterfNoiseCov net j W i = 1 := by
    rw [radarInterfNoiseCov_def, sameSectorTargets_empty_of_one rfl rfl i, Finset.sum_empty,
      zero_add, show net.targetNoiseVar i = 1 from rfl, one_smul]
  obtain ⟨hg1, hg0⟩ : gStar i ⟨1, by decide⟩ = 0 ∧ ‖gStar i ⟨0, net.numRx_pos⟩‖ ^ 2 = 1 := by
    let Q := radarSignalCov net ios0 W i; let T := radarInterfNoiseCov net ios0 W i
    let : NeZero net.numRx := ⟨net.numRx_pos.ne'⟩
    let hM := isHermitian_whitenedCov (radarSignalCov_posSemidef net ios0 W i) T
    have hQ (a b : Fin net.numRx) : Q a b = if (a : ℕ) = 0 ∧
      (b : ℕ) = 0 then (1 / 2 : ℂ) else 0 := by
      dsimp only [Q]; rw [sampleAlg1_radarSignalCov_entry,
        sampleAlg1_theta_norm_sq sampleIosES_feasible i]
      have h0R : ios0.alphaR ⟨0, net.numIos_pos⟩ = 1 / 2 := rfl
      have h0T : ios0.alphaT ⟨0, net.numIos_pos⟩ = 1 / 2 := rfl
      split_ifs with h1 h2
      · rw [h0R]; norm_num
      · rw [h0T]; norm_num
      · rfl
    have hmax_pos : 0 < hM.maxEigenvalue := by
      have hray := optimalRadarRxVector_rayleigh_eq_maxEigenvalue net ios0 W i
      have hle := optimalRadarRxVector_isMax net ios0 W i (e0_ne_zero net.numRx_pos)
      have he0 : generalizedRayleigh Q T (e0 (n := net.numRx)) = 1 / 2 := by
        rw [generalizedRayleigh_def]
        rw [show T = 1 from hT ios0, Matrix.one_mulVec]
        simp [dotProduct, Matrix.mulVec, sum_fin_two (rfl : net.numRx = 2), hQ, e0]
      dsimp only [Q, T, hM] at hray hle he0 ⊢; linarith
    have hcoord1 := congrFun (optimalRadarRxVector_mulVec_eq net ios0 W i) ⟨1, by decide⟩
    change (radarSignalCov net ios0 W i *ᵥ gStar i) ⟨1, by decide⟩ =
      ((hM.maxEigenvalue : ℂ) • (radarInterfNoiseCov net ios0 W i *ᵥ gStar i)) ⟨1, by decide⟩
      at hcoord1
    rw [hT ios0, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      sum_fin_two (rfl : net.numRx = 2)] at hcoord1
    have hQ10 : radarSignalCov net ios0 W i ⟨1, by decide⟩ ⟨0, net.numRx_pos⟩ = 0 := by
      change Q ⟨1, by decide⟩ ⟨0, net.numRx_pos⟩ = 0; rw [hQ]; simp
    have hQ11 : radarSignalCov net ios0 W i ⟨1, by decide⟩ ⟨1, by decide⟩ = 0 := by
      change Q ⟨1, by decide⟩ ⟨1, by decide⟩ = 0; rw [hQ]; simp
    rw [hQ10, hQ11, zero_mul, zero_mul, add_zero] at hcoord1
    have hg1 : gStar i ⟨1, by decide⟩ = 0 :=
      (mul_eq_zero.mp hcoord1.symm).resolve_left (Complex.ofReal_ne_zero.mpr hmax_pos.ne')
    have hnorm := optimalRadarRxVector_norm_sq net ios0 W i
    change ∑ r : Fin net.numRx, ‖gStar i r‖ ^ 2 = 1 at hnorm
    rw [sum_fin_two (rfl : net.numRx = 2), hg1] at hnorm
    change ‖gStar i ⟨0, net.numRx_pos⟩‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1 at hnorm
    rw [norm_zero, zero_pow two_ne_zero, add_zero] at hnorm
    exact ⟨hg1, hnorm⟩
  rw [targetSINR_eq_generalizedRayleigh, hT ios, generalizedRayleigh_one, complexRayleigh_def]
  have hden : Complex.re (star (gStar i) ⬝ᵥ gStar i) = 1 := by
    rw [dotProduct, sum_fin_two (rfl : net.numRx = 2), Pi.star_apply, Pi.star_apply, hg1,
      star_zero, mul_zero, add_zero, Complex.star_def,
      show (starRingEnd ℂ) (gStar i ⟨0, net.numRx_pos⟩) * gStar i ⟨0, net.numRx_pos⟩ =
        gStar i ⟨0, net.numRx_pos⟩ * (starRingEnd ℂ) (gStar i ⟨0, net.numRx_pos⟩) from mul_comm _ _,
      Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, hg0]
  have hnum : Complex.re (star (gStar i) ⬝ᵥ (radarSignalCov sampleAlg1Network ios W i *ᵥ gStar i)) =
      ‖iosTheta ios (sampleAlg1Network.targetSide i) ⟨0, sampleAlg1Network.numIos_pos⟩‖ ^ 2 := by
    rw [dotProduct, sum_fin_two (rfl : sampleAlg1Network.numRx = 2), Pi.star_apply, Pi.star_apply,
      Matrix.mulVec, dotProduct, sum_fin_two (rfl : sampleAlg1Network.numRx = 2),
      Matrix.mulVec, dotProduct, sum_fin_two (rfl : sampleAlg1Network.numRx = 2),
      sampleAlg1_radarSignalCov_entry, sampleAlg1_radarSignalCov_entry,
      sampleAlg1_radarSignalCov_entry, sampleAlg1_radarSignalCov_entry]
    simp only [hg1, mul_zero, add_zero, and_self, ↓reduceIte]
    have hmul : star (gStar i ⟨0, sampleAlg1Network.numRx_pos⟩) *
        (((‖iosTheta ios (sampleAlg1Network.targetSide i) ⟨0, sampleAlg1Network.numIos_pos⟩‖ ^ 2 :
          ℝ) : ℂ) * gStar i ⟨0, sampleAlg1Network.numRx_pos⟩) =
        ((‖iosTheta ios (sampleAlg1Network.targetSide i) ⟨0, sampleAlg1Network.numIos_pos⟩‖ ^ 2 :
          ℝ) : ℂ) * (gStar i ⟨0, sampleAlg1Network.numRx_pos⟩ *
          (starRingEnd ℂ) (gStar i ⟨0, sampleAlg1Network.numRx_pos⟩)) := by
      rw [Complex.star_def]; ring
    simp only [star_zero, zero_mul, add_zero]
    rw [hmul, Complex.mul_conj, Complex.normSq_eq_norm_sq, hg0, Complex.ofReal_one, mul_one,
      Complex.ofReal_re]
  rw [hden, div_one, hnum, sampleAlg1_theta_norm_sq hES i]
private lemma sampleAlg1_p31TargetMargin_eq (ios : IosAllocation sampleAlg1Network.numIos)
    (hES : ESFeasible ios) (q : ℝ) (i : Fin sampleAlg1Network.numTargets) :
    let gStar := optimalRadarRxVector sampleAlg1Network sampleIosES sampleAlg1Beamformer.toSdr
    p31TargetMargin sampleAlg1Network sampleAlg1Beamformer.toSdr gStar q ios i =
      if (i : ℕ) = 0 then ios.alphaR ⟨0, sampleAlg1Network.numIos_pos⟩
      else ios.alphaT ⟨0, sampleAlg1Network.numIos_pos⟩ := by
  intro gStar
  have hinterf : Complex.re (sensingLiftInterf sampleAlg1Network sampleAlg1Beamformer.toSdr
      gStar i * homogLift (iosThetaForTarget sampleAlg1Network ios i) 1).trace = 0 := by
    rw [re_trace_sensingLiftInterf_mul_homogLift, sameSectorTargets_empty_of_one rfl rfl i,
      Finset.sum_empty]
  have hmargin := p31TargetMargin_eq_sinr_add sampleAlg1Network sampleAlg1Beamformer.toSdr q ios
    (optimalRadarRxVector_ne_zero sampleAlg1Network sampleIosES sampleAlg1Beamformer.toSdr i)
  rw [hinterf, zero_div, zero_mul, add_zero] at hmargin
  rw [hmargin, ← targetSINR_def, sampleAlg1_targetSINR_eq ios hES i]

/-- Exact minimum target SINR `1 / 2` for `(sampleAlg1Network, sampleIosES,
sampleAlg1Beamformer)` at `optimalRadarRxVector`. -/
theorem sampleAlg1_minTargetSINR :
    minTargetSINR sampleAlg1Network sampleIosES sampleAlg1Beamformer
      (optimalRadarRxVector sampleAlg1Network sampleIosES sampleAlg1Beamformer.toSdr) = 1 / 2 := by
  let net := sampleAlg1Network; let ios : IosAllocation net.numIos := sampleIosES
  change minTargetSINR net ios sampleAlg1Beamformer
    (optimalRadarRxVector net ios sampleAlg1Beamformer.toSdr) = 1 / 2
  rw [minTargetSINR_eq_sdr]
  exact le_antisymm ((minTargetSINRSdr_le net ios _ _ ⟨0, net.numTargets_pos⟩).trans_eq (by
    rw [← targetSINR_def, sampleAlg1_targetSINR_eq ios sampleIosES_feasible]; rfl))
    ((le_minTargetSINRSdr_iff net ios _ _).mpr fun i ↦ by
      rw [← targetSINR_def, sampleAlg1_targetSINR_eq ios sampleIosES_feasible]; fin_cases i <;> rfl)

/-- Exact fixed-point step `IsAlg1InnerStep` at `(sampleIosES, sampleAlg1Beamformer, g*)`. -/
theorem sampleAlg1_isAlg1InnerStep :
    let gStar := optimalRadarRxVector sampleAlg1Network sampleIosES sampleAlg1Beamformer.toSdr
    IsAlg1InnerStep sampleAlg1Network sampleIosES sampleIosES sampleAlg1Beamformer
      sampleAlg1Beamformer gStar gStar := by
  intro gStar; let net := sampleAlg1Network; let ios0 : IosAllocation net.numIos := sampleIosES
  have hP0 := (ProblemP0Feasible_iff net ios0 sampleAlg1Beamformer).mp sampleAlg1_problemP0Feasible
  change IsAlg1InnerStep net ios0 ios0 sampleAlg1Beamformer sampleAlg1Beamformer gStar gStar
  rw [IsAlg1InnerStep_def]
  refine ⟨fun i ↦ optimalRadarRxVector_ne_zero net ios0 _ i,
    (ProblemP2Feasible_iff net ios0 sampleAlg1Beamformer).mpr hP0.2, le_rfl,
    p31WmmseFeasible_of_p3Feasible ((ProblemP3Feasible_iff net sampleAlg1Beamformer ios0).mpr
      ⟨hP0.1, hP0.2.2⟩), ?_, rfl⟩
  intro ios hios
  have hES : ESFeasible ios :=
    ((ProblemP31WmmseFeasible_def net sampleAlg1Beamformer _ _ ios).mp hios).1
  set q := minTargetSINR net ios0 sampleAlg1Beamformer gStar
  have hle : p31MinMargin net sampleAlg1Beamformer.toSdr gStar q ios ≤ 1 / 2 := by
    have h0 := p31MinMargin_le net sampleAlg1Beamformer.toSdr gStar q ios ⟨0, net.numTargets_pos⟩
    have h1 := p31MinMargin_le net sampleAlg1Beamformer.toSdr gStar q ios ⟨1, by decide⟩
    rw [sampleAlg1_p31TargetMargin_eq ios hES] at h0 h1
    simp only [↓reduceIte, one_ne_zero] at h0 h1; linarith [hES.alphaR_add_alphaT ⟨0,
      net.numIos_pos⟩]
  exact hle.trans_eq (le_antisymm
    ((p31MinMargin_le net _ gStar q ios0 ⟨0, net.numTargets_pos⟩).trans_eq (by
      rw [sampleAlg1_p31TargetMargin_eq ios0 sampleIosES_feasible]; rfl))
    ((le_p31MinMargin_iff net _ gStar q ios0).mpr fun i ↦ by
      rw [sampleAlg1_p31TargetMargin_eq ios0 sampleIosES_feasible]; fin_cases i <;> rfl)).symm

/-- Non-degenerate Algorithm 1 trajectory witness proving `Monotone`, `BddAbove`, and
`Filter.Tendsto` via `alg1_monotone_and_tendsto`. -/
theorem sample_alg1_monotone_and_tendsto :
    let ios : ℕ → IosAllocation sampleAlg1Network.numIos := fun _ ↦ sampleIosES
    let W : ℕ → TxBeamformer sampleAlg1Network := fun _ ↦ sampleAlg1Beamformer
    let g : ℕ → Fin sampleAlg1Network.numTargets → (Fin sampleAlg1Network.numRx → ℂ) :=
      fun _ ↦ optimalRadarRxVector sampleAlg1Network sampleIosES sampleAlg1Beamformer.toSdr
    ProblemP0Feasible sampleAlg1Network (ios 0) (W 0) ∧
    (∀ m : ℕ, IsAlg1InnerStep sampleAlg1Network (ios m) (ios (m + 1)) (W m) (W (m + 1))
      (g m) (g (m + 1))) ∧
    minTargetSINR sampleAlg1Network (ios 0) (W 0) (g 0) = 1 / 2 ∧
    Monotone (fun m ↦ minTargetSINR sampleAlg1Network (ios m) (W m) (g m)) ∧
    BddAbove (Set.range (fun m ↦ minTargetSINR sampleAlg1Network (ios m) (W m) (g m))) ∧
    ∃ qStar : ℝ, Filter.Tendsto (fun m ↦ minTargetSINR sampleAlg1Network (ios m) (W m) (g m))
      Filter.atTop (𝓝 qStar) := by
  intro ios W g
  exact ⟨sampleAlg1_problemP0Feasible, fun _ ↦ sampleAlg1_isAlg1InnerStep,
    sampleAlg1_minTargetSINR, alg1_monotone_and_tendsto sampleAlg1Network ios W g
      sampleAlg1_problemP0Feasible (fun i ↦ optimalRadarRxVector_norm_sq _ _ _ i)
      (fun _ ↦ sampleAlg1_isAlg1InnerStep)⟩

end

end Papers.arxiv_2307_06605
