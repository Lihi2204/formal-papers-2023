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
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Compiled-Source Discrepancy Counterexamples (Sections II–III.C & Appendices A–B)

Self-contained compiling counterexamples for the compiled-source discrepancies in Sections II–III.C
and Appendices A–B of Zhang et al. (`arXiv:2307.06605v1`, `bare_jrnl.tex:654, 657, 816-821, 834,
1021, 1025, 1052`), built on `Papers.arxiv_2307_06605.ProtocolsAndConvergence` under standard
Lean axioms.

## Source discrepancies

Counterexamples cover `bare_jrnl.tex`:
* `bare_jrnl.tex:654`: `errata_eq654_outer_product_ne_one`.
* `bare_jrnl.tex:657`: `errata_eq657_missing_rcs_sq` (`paperRadarSignalCov`, `errataRcsNetwork`).
* `bare_jrnl.tex:816`: `errata_eq816_y_conjugation` (`paperSensingLiftY`, `errataConjNetwork`,
  `errataConjIos`).
* `bare_jrnl.tex:817-819`: `errata_eq817_transmissive_sector_index` (`paperReflOnlyInterfPower`,
  `errataSectorNetwork`).
* `bare_jrnl.tex:821, 834`: `errata_eq821_missing_noise_term`.
* `bare_jrnl.tex:1021, 1025`: `errata_eq1021_strict_ineq_counterexample`.
* `bare_jrnl.tex:1052`: `errata_eq1052_missing_gjg`.
-/

public section

namespace Papers.arxiv_2307_06605

noncomputable section

open scoped ComplexOrder Matrix

private def signMat {m n : ℕ} (s : ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else s
private def e0 {n : ℕ} : Fin n → ℂ := fun r ↦ if (r : ℕ) = 0 then 1 else 0
private lemma const_vec_two_eq_e0 {m n : ℕ} (hn : n = 2) (g : Fin m → Fin n → ℂ)
    (hg : g = fun _ ↦ hn ▸ ![(1 : ℂ), 0]) : g = fun _ ↦ e0 := by
  subst hn hg; funext _; ext r; fin_cases r <;> simp [e0]
private lemma e0_ne_zero {n : ℕ} (hn : 0 < n) : (e0 (n := n)) ≠ 0 :=
  fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [e0] using congrFun h ⟨0, hn⟩)
private lemma sum_fin_two {n : ℕ} (hn : n = 2) (f : Fin n → ℂ) :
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
private lemma exp_I_mul_pi_div_two :
    Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
private lemma steeringVec_zero_two : steeringVec 0 2 = ![1, 1] := by
  ext m; fin_cases m <;> simp [steeringVec_apply]
private lemma steeringVec_half_two : steeringVec (1 / 2) 2 = ![1, -1] := by
  ext m; fin_cases m
  · simp [steeringVec_apply]
  · change steeringVec (1 / 2) 2 1 = -1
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

/-- Standard balanced 50/50 energy-splitting IOS allocation used in discrepancy witnesses. -/
@[expose] def errataStdIos : IosAllocation 2 := ⟨![1 / 2, 1 / 2], ![1 / 2, 1 / 2], 0, 0⟩
theorem errataStdIos_def : errataStdIos =
    { alphaR := ![1 / 2, 1 / 2], alphaT := ![1 / 2, 1 / 2], betaR := 0, betaT := 0 } := by rfl

/-- Standard 2-antenna, 2-element, 2-user, 2-target ISAC network used in discrepancy witnesses. -/
@[expose] def errataStdNetwork : IsacNetwork :=
  { numTx := 2, numRx := 2, iosHoriz := 2, iosVert := 1, usersRefl := 1, usersTrans := 1,
    targetsRefl := 1, targetsTrans := 1, numTx_pos := by decide, numRx_pos := by decide,
    iosHoriz_pos := by decide, iosVert_pos := by decide, users_pos := by decide,
    targets_pos := by decide, rxUsers := fun _ ↦ 2, streams := fun _ ↦ 1,
    streams_pos := fun _ ↦ by decide, streams_le_tx := fun _ ↦ by decide,
    streams_le_rx := fun _ ↦ by decide, rcsCoeff := fun _ ↦ 1, userNoiseVar := fun _ ↦ 1,
    userNoiseVar_pos := fun _ ↦ by norm_num, targetNoiseVar := fun _ ↦ 1,
    targetNoiseVar_pos := fun _ ↦ by norm_num, maxPower := 4, maxPower_pos := by norm_num,
    rateThreshold := Real.log 2 / 2, hRB := ricianChannel (1 / 2) 1 1 2 1 (Matrix.vecMulVec
      (upaSteerVec 0 0 2 1) (star (steeringVec 0 2))) (Matrix.vecMulVec (upaSteerVec (1 / 2)
      0 2 1) (star (steeringVec (1 / 2) 2))), hUR := fun k ↦ if (k : ℕ) = 0 then ricianChannel
      8 1 1 2 1 (Matrix.vecMulVec (steeringVec 0 2) (star (upaSteerVec 0 0 2 1))) 0 else
      ricianChannel 8 1 1 2 1 (Matrix.vecMulVec (steeringVec (1 / 2) 2) (star (upaSteerVec
      (1 / 2) 0 2 1))) 0, targetResp := fun i ↦ if (i : ℕ) = 0 then targetRespMatrix 0 0 0 2 2
      1 else targetRespMatrix (1 / 2) (1 / 2) 0 2 2 1 }
theorem errataStdNetwork_def : errataStdNetwork =
    { numTx := 2, numRx := 2, iosHoriz := 2, iosVert := 1, usersRefl := 1, usersTrans := 1,
      targetsRefl := 1, targetsTrans := 1, numTx_pos := by decide, numRx_pos := by decide,
      iosHoriz_pos := by decide, iosVert_pos := by decide, users_pos := by decide,
      targets_pos := by decide, rxUsers := fun _ ↦ 2, streams := fun _ ↦ 1,
      streams_pos := fun _ ↦ by decide, streams_le_tx := fun _ ↦ by decide,
      streams_le_rx := fun _ ↦ by decide, rcsCoeff := fun _ ↦ 1, userNoiseVar := fun _ ↦ 1,
      userNoiseVar_pos := fun _ ↦ by norm_num, targetNoiseVar := fun _ ↦ 1,
      targetNoiseVar_pos := fun _ ↦ by norm_num, maxPower := 4, maxPower_pos := by norm_num,
      rateThreshold := Real.log 2 / 2, hRB := ricianChannel (1 / 2) 1 1 2 1 (Matrix.vecMulVec
        (upaSteerVec 0 0 2 1) (star (steeringVec 0 2))) (Matrix.vecMulVec (upaSteerVec (1 / 2)
        0 2 1) (star (steeringVec (1 / 2) 2))), hUR := fun k ↦ if (k : ℕ) = 0 then ricianChannel
        8 1 1 2 1 (Matrix.vecMulVec (steeringVec 0 2) (star (upaSteerVec 0 0 2 1))) 0 else
        ricianChannel 8 1 1 2 1 (Matrix.vecMulVec (steeringVec (1 / 2) 2) (star (upaSteerVec
        (1 / 2) 0 2 1))) 0, targetResp := fun i ↦ if (i : ℕ) = 0 then targetRespMatrix 0 0 0 2 2
        1 else targetRespMatrix (1 / 2) (1 / 2) 0 2 2 1 } := by rfl

/-- Standard orthogonal active transmit beamformer on `errataStdNetwork`. -/
@[expose] def errataStdTx : TxBeamformer errataStdNetwork where
  comm := fun k ↦ if (k : ℕ) = 0 then Matrix.of fun r _ ↦ (1 / 2 : ℂ) * steeringVec 0 2 r
    else Matrix.of fun r _ ↦ (1 / 2 : ℂ) * steeringVec (1 / 2) 2 r
  sensing := fun t ↦ if (t : ℕ) = 0 then ![1 / 2, 0] else ![0, 1 / 2]
theorem errataStdTx_def : errataStdTx =
    { comm := fun k ↦ if (k : ℕ) = 0 then Matrix.of fun r _ ↦ (1 / 2 : ℂ) * steeringVec 0 2 r
        else Matrix.of fun r _ ↦ (1 / 2 : ℂ) * steeringVec (1 / 2) 2 r,
      sensing := fun t ↦ if (t : ℕ) = 0 then ![1 / 2, 0] else ![0, 1 / 2] } := by rfl

private lemma es_pt {a b br : ℝ} (hab : a + b = 1) (hbr1 : br < 2 * Real.pi)
    (ha0 : 0 ≤ a := by norm_num) (ha1 : a ≤ 1 := by norm_num) (hb0 : 0 ≤ b := by norm_num)
    (hb1 : b ≤ 1 := by norm_num) (hbr0 : 0 ≤ br := by norm_num) : 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧
    b ≤ 1 ∧ a + b = 1 ∧ 0 ≤ br ∧ br < 2 * Real.pi ∧ 0 ≤ (0 : ℝ) ∧ (0 : ℝ) < 2 * Real.pi :=
  ⟨ha0, ha1, hb0, hb1, hab, hbr0, hbr1, le_rfl, Real.two_pi_pos⟩

private lemma iosMatrix_of_es {N : ℕ} (hN : N = 2) (ios : IosAllocation N)
    (h : ios = hN ▸ errataStdIos) (s : AreaSide) : iosMatrix ios s =
    ((Real.sqrt (1 / 2) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  subst hN h; cases s <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [errataStdIos_def, thetaR_apply, thetaT_apply]

private lemma rician_std_hRB_entry (a b : Fin 2) :
    ricianChannel (1 / 2) 1 1 2 1 (Matrix.vecMulVec (upaSteerVec 0 0 2 1) (star (steeringVec 0 2)))
      (Matrix.vecMulVec (upaSteerVec (1 / 2) 0 2 1) (star (steeringVec (1 / 2) 2))) a b =
      signMat 0 a b := by
  change _ = if (a : ℕ) = (b : ℕ) then 1 else 0
  rw [ricianChannel_def, show Real.sqrt ((1 / 2 : ℝ) * (1 / 1) ^ (-(2 : ℝ))) = Real.sqrt (1 / 2)
    by norm_num, show Real.sqrt ((1 : ℝ) / (1 + 1)) = Real.sqrt (1 / 2) by norm_num, smul_add,
    smul_smul, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num),
    upaSteerVec_two_one 0 _ steeringVec_zero_two, upaSteerVec_two_one (1 / 2) _
    steeringVec_half_two, steeringVec_zero_two, steeringVec_half_two, vecMulVec_two, vecMulVec_two]
  fin_cases a <;> fin_cases b <;> simp <;> norm_num

private lemma rician_std_hUR_entry (k a b : Fin 2) :
    (if (k : ℕ) = 0 then ricianChannel 8 1 1 2 1 (Matrix.vecMulVec (steeringVec 0 2)
      (star (upaSteerVec 0 0 2 1))) 0 else ricianChannel 8 1 1 2 1 (Matrix.vecMulVec
      (steeringVec (1 / 2) 2) (star (upaSteerVec (1 / 2) 0 2 1))) 0) a b =
      (2 : ℂ) * signMat (if (k : ℕ) = 0 then 1 else -1) a b := by
  fin_cases k
  · simp only [↓reduceIte]
    rw [ricianChannel_zero_nlos (c := 2) (by norm_num) (by norm_num) (by norm_num),
      upaSteerVec_two_one 0 _ steeringVec_zero_two, steeringVec_zero_two, vecMulVec_two]
    fin_cases a <;> fin_cases b <;> simp [signMat]
  · simp only [one_ne_zero, ↓reduceIte]
    rw [ricianChannel_zero_nlos (c := 2) (by norm_num) (by norm_num) (by norm_num),
      upaSteerVec_two_one (1 / 2) _ steeringVec_half_two, steeringVec_half_two, vecMulVec_two]
    fin_cases a <;> fin_cases b <;> simp [signMat]

private lemma sample_sqrt_two_sq :
    ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma inv_sqrt_two_mul_two :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * 2 = ((Real.sqrt 2 : ℝ) : ℂ) := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp; rw [sq, sample_sqrt_two_sq]

private lemma commChannel_of_sample {net : IsacNetwork} (hIos : net.numIos = 2)
    (hTx : net.numTx = 2) (hU : net.numUsers = 2)
    (hRB : ∀ (a : Fin net.numIos) (b : Fin net.numTx), net.hRB a b = signMat 0 a b)
    (ios : IosAllocation net.numIos) (hios : ios = hIos ▸ errataStdIos)
    (k : Fin net.numUsers) (hrx : net.rxUsers k = 2)
    (hUR : ∀ (a : Fin (net.rxUsers k)) (b : Fin net.numIos),
      net.hUR k a b = (2 : ℂ) * signMat (if (k : ℕ) = 0 then 1 else -1) a b) :
    commChannel net ios k =
      ((Real.sqrt 2 : ℝ) : ℂ) • signMat (if (k : ℕ) = 0 then 1 else -1) := by
  rw [commChannel_def, iosMatrix_of_es hIos ios hios, Matrix.mul_smul, Matrix.mul_one]
  ext a b; rw [Matrix.mul_apply, sum_fin_two hIos, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, hUR, hUR, hRB, hRB, signMat, signMat]
  rcases fin_two_val hrx a with ha | ha <;> rcases fin_two_val hTx b with hb | hb <;>
    rcases fin_two_val hU k with hk | hk <;>
    simp [ha, hb, hk, signMat, inv_sqrt_two_mul_two]

private lemma comm_mat_entry (k a : Fin 2) (s : Fin 1) :
    (if (k : ℕ) = 0 then Matrix.of fun (r : Fin 2) (_ : Fin 1) ↦ (1 / 2 : ℂ) * steeringVec 0 2 r
     else Matrix.of fun (r : Fin 2) (_ : Fin 1) ↦ (1 / 2 : ℂ) * steeringVec (1 / 2) 2 r) a s =
      if (k : ℕ) = 0 then (1 / 2 : ℂ) else if (a : ℕ) = 0 then 1 / 2 else -(1 / 2) := by
  fin_cases s
  fin_cases k
  · simp only [↓reduceIte, Matrix.of_apply, steeringVec_zero_two]
    fin_cases a <;> simp
  · simp only [one_ne_zero, ↓reduceIte, Matrix.of_apply, steeringVec_half_two]
    fin_cases a <;> simp

private lemma sensing_vec_entry (t a : Fin 2) :
    (if (t : ℕ) = 0 then ![(1 / 2 : ℂ), 0] else ![0, 1 / 2]) a =
      if (a : ℕ) = (t : ℕ) then (1 / 2 : ℂ) else 0 := by
  fin_cases t <;> fin_cases a <;> simp

private lemma tx_commCov_of {net : IsacNetwork} (hU : net.numUsers = 2) (hTx : net.numTx = 2)
    (hS : ∀ k, net.streams k = 1) (tx : TxBeamformer net)
    (hcomm : ∀ k a s, tx.comm k a s =
      if (k : ℕ) = 0 then (1 / 2 : ℂ) else if (a : ℕ) = 0 then 1 / 2 else -(1 / 2))
    (k : Fin net.numUsers) :
    tx.toSdr.commCov k = (1 / 4 : ℂ) • signMat (if (k : ℕ) = 0 then 1 else -1) := by
  rw [TxBeamformer.toSdr_commCov]; ext a b; rw [Matrix.mul_apply, sum_fin_one (hS k),
    Matrix.conjTranspose_apply, hcomm, hcomm, Matrix.smul_apply, smul_eq_mul, signMat]
  rcases fin_two_val hU k with hk | hk <;> rcases fin_two_val hTx a with ha | ha <;>
    rcases fin_two_val hTx b with hb | hb <;> simp [hk, ha, hb] <;> norm_num

private lemma tx_sensingCov_of {net : IsacNetwork} (tx : TxBeamformer net)
    (hsens : ∀ t a, tx.sensing t a = if (a : ℕ) = (t : ℕ) then (1 / 2 : ℂ) else 0)
    (t : Fin net.numTx) :
    tx.toSdr.sensingCov t = Matrix.of fun (a b : Fin net.numTx) ↦
      if (a : ℕ) = (t : ℕ) ∧ (b : ℕ) = (t : ℕ) then (1 / 4 : ℂ) else 0 := by
  rw [TxBeamformer.toSdr_sensingCov]; ext a b
  rw [Matrix.vecMulVec_apply, Pi.star_apply, hsens, hsens]
  by_cases ha : (a : ℕ) = (t : ℕ) <;> by_cases hb : (b : ℕ) = (t : ℕ) <;> simp [ha, hb]
  norm_num

private lemma sdr_totalCov_of_sample {net : IsacNetwork} (hTx : net.numTx = 2)
    (hU : net.numUsers = 2) (W : SdrTxBeamformer net) (hc : ∀ k : Fin net.numUsers,
      W.commCov k = (1 / 4 : ℂ) • signMat (if (k : ℕ) = 0 then 1 else -1))
    (hs : ∀ t : Fin net.numTx, W.sensingCov t = Matrix.of fun (a b : Fin net.numTx) ↦
      if (a : ℕ) = (t : ℕ) ∧ (b : ℕ) = (t : ℕ) then (1 / 4 : ℂ) else 0) :
    W.totalCov = (3 / 4 : ℂ) • (1 : Matrix (Fin net.numTx) (Fin net.numTx) ℂ) := by
  rw [SdrTxBeamformer.totalCov_def]; ext a b; rw [Matrix.add_apply, Matrix.sum_apply,
    Matrix.sum_apply, sum_fin_two hU, sum_fin_two hTx, hc, hc, hs, hs]
  rcases fin_two_val hTx a with ha | ha <;> rcases fin_two_val hTx b with hb | hb <;>
    simp [ha, hb, signMat, Matrix.one_apply, Fin.ext_iff] <;> norm_num

private lemma tx_totalCov_of_sample {net : IsacNetwork} (hTx : net.numTx = 2)
    (hU : net.numUsers = 2) (hS : ∀ k, net.streams k = 1) (tx : TxBeamformer net)
    (hc : ∀ (k : Fin net.numUsers) (a : Fin net.numTx) (s : Fin (net.streams k)),
      tx.comm k a s =
        (if (k : ℕ) = 0 then Matrix.of fun (r : Fin 2) (_ : Fin 1) ↦
            (1 / 2 : ℂ) * steeringVec 0 2 r
         else Matrix.of fun (r : Fin 2) (_ : Fin 1) ↦
            (1 / 2 : ℂ) * steeringVec (1 / 2) 2 r)
          (⟨a, hTx ▸ a.isLt⟩ : Fin 2) (⟨s, hS k ▸ s.isLt⟩ : Fin 1))
    (hs : ∀ (t a : Fin net.numTx), tx.sensing t a =
      (if (t : ℕ) = 0 then ![(1 / 2 : ℂ), 0] else ![0, 1 / 2]) (⟨a, hTx ▸ a.isLt⟩ : Fin 2)) :
    tx.toSdr.totalCov = (3 / 4 : ℂ) • (1 : Matrix (Fin net.numTx) (Fin net.numTx) ℂ) :=
  sdr_totalCov_of_sample hTx hU tx.toSdr
    (tx_commCov_of hU hTx hS tx fun k a s ↦
      (hc k a s).trans (comm_mat_entry ⟨k, hU ▸ k.isLt⟩ ⟨a, hTx ▸ a.isLt⟩ ⟨s, hS k ▸ s.isLt⟩))
    (tx_sensingCov_of tx fun t a ↦
      (hs t a).trans (sensing_vec_entry ⟨t, hTx ▸ t.isLt⟩ ⟨a, hTx ▸ a.isLt⟩))

private lemma signMat_mul_signMat {m k n : ℕ} (hm : m = 2) (hk : k = 2) (hn : n = 2)
    (s t : ℂ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) : (signMat (m := m) (n := k) s) *
    (signMat (m := k) (n := n) t) = if s = t then (2 : ℂ) • signMat s else 0 := by
  subst hm hk hn; ext a b; rw [Matrix.mul_apply, Fin.sum_univ_two]
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    fin_cases a <;> fin_cases b <;> simp [signMat] <;> norm_num

private lemma signMat_conjTranspose {m n : ℕ} {s : ℂ} (hs : s = 1 ∨ s = -1) :
    (signMat (m := m) (n := n) s)ᴴ = signMat s := by
  ext a b; rcases hs with rfl | rfl <;> simp [signMat, eq_comm]; split_ifs <;> simp

private lemma signMat_quad_diag {m n : ℕ} (hm : m = 2) (hn : n = 2) (a : ℝ) (b : ℂ) (s : ℂ)
    (hs : s = 1 ∨ s = -1) : (((a : ℂ) • signMat (m := m) (n := n) s) * (b • (1 : Matrix (Fin n)
      (Fin n) ℂ)) * ((a : ℂ) • signMat (m := m) (n := n) s)ᴴ) =
      ((2 : ℂ) * (a : ℂ) * (a : ℂ) * b) • signMat s := by
  subst hm hn; rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, Matrix.mul_smul, Matrix.smul_mul,
    signMat_conjTranspose hs, signMat_mul_signMat rfl rfl rfl s s hs hs,
    ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, smul_smul, smul_smul, smul_smul]; congr 1; ring

/-! ### Compiled-Source Discrepancies -/

/-- Counterexample to `g_i g_i^H = 1` when `2 ≤ n`: `rank (g gᴴ) ≤ 1 < n = rank 1`. -/
theorem errata_eq654_outer_product_ne_one {n : ℕ} (hn : 2 ≤ n) (g : Fin n → ℂ) :
    Matrix.vecMulVec g (star g) ≠ (1 : Matrix (Fin n) (Fin n) ℂ) := by
  intro h; have hr1 := Matrix.rank_vecMulVec_le g (star g)
  have hr2 : (1 : Matrix (Fin n) (Fin n) ℂ).rank = n := by
    simpa only [Fintype.card_fin] using (Matrix.rank_one (n := Fin n) (R := ℂ))
  rw [h, hr2] at hr1; omega

/-- Target echo covariance matrix `S_i W_tot S_i^H` omitting the squared RCS factor `α_i^2`. -/
def paperRadarSignalCov (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (i : Fin net.numTargets) :
    Matrix (Fin net.numRx) (Fin net.numRx) ℂ :=
  sensingChannel net ios i * W.totalCov * (sensingChannel net ios i)ᴴ
theorem paperRadarSignalCov_def (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (i : Fin net.numTargets) : paperRadarSignalCov net ios W i =
    sensingChannel net ios i * W.totalCov * (sensingChannel net ios i)ᴴ := by rfl

/-- Sample network with target RCS coefficient `α_i = 2`. -/
@[expose] def errataRcsNetwork : IsacNetwork :=
  { numTx := 2, numRx := 2, iosHoriz := 2, iosVert := 1, usersRefl := 1, usersTrans := 1,
    targetsRefl := 1, targetsTrans := 1, numTx_pos := by decide, numRx_pos := by decide,
    iosHoriz_pos := by decide, iosVert_pos := by decide, users_pos := by decide,
    targets_pos := by decide, rxUsers := fun _ ↦ 2, streams := fun _ ↦ 1,
    streams_pos := fun _ ↦ by decide, streams_le_tx := fun _ ↦ by decide,
    streams_le_rx := fun _ ↦ by decide, rcsCoeff := fun _ ↦ 2, userNoiseVar := fun _ ↦ 1,
    userNoiseVar_pos := fun _ ↦ by norm_num, targetNoiseVar := fun _ ↦ 1,
    targetNoiseVar_pos := fun _ ↦ by norm_num, maxPower := 4, maxPower_pos := by norm_num,
    rateThreshold := Real.log 2 / 2, hRB := ricianChannel (1 / 2) 1 1 2 1 (Matrix.vecMulVec
      (upaSteerVec 0 0 2 1) (star (steeringVec 0 2))) (Matrix.vecMulVec (upaSteerVec (1 / 2)
      0 2 1) (star (steeringVec (1 / 2) 2))), hUR := fun k ↦ if (k : ℕ) = 0 then ricianChannel
      8 1 1 2 1 (Matrix.vecMulVec (steeringVec 0 2) (star (upaSteerVec 0 0 2 1))) 0 else
      ricianChannel 8 1 1 2 1 (Matrix.vecMulVec (steeringVec (1 / 2) 2) (star (upaSteerVec
      (1 / 2) 0 2 1))) 0, targetResp := fun i ↦ if (i : ℕ) = 0 then targetRespMatrix 0 0 0 2 2
      1 else targetRespMatrix (1 / 2) (1 / 2) 0 2 2 1 }
theorem errataRcsNetwork_def : errataRcsNetwork =
    { numTx := 2, numRx := 2, iosHoriz := 2, iosVert := 1, usersRefl := 1, usersTrans := 1,
      targetsRefl := 1, targetsTrans := 1, numTx_pos := by decide, numRx_pos := by decide,
      iosHoriz_pos := by decide, iosVert_pos := by decide, users_pos := by decide,
      targets_pos := by decide, rxUsers := fun _ ↦ 2, streams := fun _ ↦ 1,
      streams_pos := fun _ ↦ by decide, streams_le_tx := fun _ ↦ by decide,
      streams_le_rx := fun _ ↦ by decide, rcsCoeff := fun _ ↦ 2, userNoiseVar := fun _ ↦ 1,
      userNoiseVar_pos := fun _ ↦ by norm_num, targetNoiseVar := fun _ ↦ 1,
      targetNoiseVar_pos := fun _ ↦ by norm_num, maxPower := 4, maxPower_pos := by norm_num,
      rateThreshold := Real.log 2 / 2, hRB := ricianChannel (1 / 2) 1 1 2 1 (Matrix.vecMulVec
        (upaSteerVec 0 0 2 1) (star (steeringVec 0 2))) (Matrix.vecMulVec (upaSteerVec (1 / 2)
        0 2 1) (star (steeringVec (1 / 2) 2))), hUR := fun k ↦ if (k : ℕ) = 0 then ricianChannel
        8 1 1 2 1 (Matrix.vecMulVec (steeringVec 0 2) (star (upaSteerVec 0 0 2 1))) 0 else
        ricianChannel 8 1 1 2 1 (Matrix.vecMulVec (steeringVec (1 / 2) 2) (star (upaSteerVec
        (1 / 2) 0 2 1))) 0, targetResp := fun i ↦ if (i : ℕ) = 0 then targetRespMatrix 0 0 0 2 2
        1 else targetRespMatrix (1 / 2) (1 / 2) 0 2 2 1 } := by rfl

private lemma targetResp0_fin2 (x y : Fin 2) : targetRespMatrix 0 0 0 2 2 1 x y = 1 := by
  rw [targetRespMatrix_apply, steeringVec_zero_two, upaSteerVec_two_one 0 _ steeringVec_zero_two]
  fin_cases x <;> fin_cases y <;> simp
private lemma quad_signMat_one {m n : ℕ} (hm : m = 2) (hn : n = 2) (a : ℝ) (b : ℂ) :
    Complex.re (star (e0 (n := m)) ⬝ᵥ ((((a : ℂ) • signMat (m := m) (n := n) 1) * (b • (1 :
      Matrix (Fin n) (Fin n) ℂ)) * ((a : ℂ) • signMat (m := m) (n := n) 1)ᴴ) *ᵥ e0)) =
      Complex.re ((2 : ℂ) * (a : ℂ) * (a : ℂ) * b) := by
  subst hm hn; rw [signMat_quad_diag rfl rfl a b 1 (Or.inl rfl), Matrix.smul_mulVec,
    dotProduct_smul, show star (e0 (n := 2)) ⬝ᵥ (signMat (m := 2) (n := 2) 1 *ᵥ (e0 (n := 2))) =
    1 by simp [e0, signMat, dotProduct, Matrix.mulVec], smul_eq_mul, mul_one]
private lemma quad_tr0_sample {net : IsacNetwork} (hIos : net.numIos = 2) (hTx : net.numTx = 2)
    (hRx : net.numRx = 2) (ios : IosAllocation net.numIos) (hios : ios = hIos ▸ errataStdIos)
    (W : SdrTxBeamformer net) (hcov : W.totalCov = (3 / 4 : ℂ) • 1) (o : Fin net.numTargets)
    (hResp : ∀ (a : Fin net.numRx) (b : Fin net.numIos), net.targetResp o a b = 1)
    (hRB : ∀ (a : Fin net.numIos) (b : Fin net.numTx), net.hRB a b = signMat 0 a b) :
    Complex.re (star (e0 (n := net.numRx)) ⬝ᵥ ((sensingChannel net ios o * W.totalCov *
      (sensingChannel net ios o)ᴴ) *ᵥ e0)) = 3 / 4 := by
  have hS : sensingChannel net ios o = ((Real.sqrt (1 / 2) : ℝ) : ℂ) • signMat 1 := by
    rw [sensingChannel_def, iosMatrix_of_es hIos ios hios, Matrix.mul_smul, Matrix.mul_one]
    ext a b; rw [Matrix.mul_apply, sum_fin_two hIos, Matrix.smul_apply, smul_eq_mul,
      Matrix.smul_apply, smul_eq_mul, hResp, hResp, hRB, hRB, signMat, signMat]
    rcases fin_two_val hTx b with hb | hb <;> simp [hb]
  rw [hS, hcov, quad_signMat_one hRx hTx, mul_assoc (2 : ℂ), ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num)]; norm_num
private lemma quad_one_e0 {n : ℕ} (hn : n = 2) : Complex.re (star (e0 (n := n)) ⬝ᵥ
    ((1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ e0)) = 1 := by subst hn; simp [e0, dotProduct, Matrix.mulVec]
private lemma sameSectorTargets_empty_of_one {net : IsacNetwork} (hR : net.targetsRefl = 1)
    (hT : net.targetsTrans = 1) (i : Fin net.numTargets) : net.sameSectorTargets i = ∅ := by
  ext o; simp only [IsacNetwork.mem_sameSectorTargets, IsacNetwork.targetSide_def,
    Finset.notMem_empty, iff_false, not_and]; intro _ hside
  have ho : (o : ℕ) < net.targetsRefl + net.targetsTrans := o.isLt
  have hi : (i : ℕ) < net.targetsRefl + net.targetsTrans := i.isLt
  rw [hR] at hside; by_cases h1 : (o : ℕ) < 1 <;> by_cases h2 : (i : ℕ) < 1 <;>
    simp_all [Fin.ext_iff]; omega
private lemma sum_norm_sq_e0 {n : ℕ} (hn : n = 2) :
    ∑ r : Fin n, ‖(e0 : Fin n → ℂ) r‖ ^ 2 = 1 := by
  subst hn; simp [e0, Fin.sum_univ_two]

/-- Counterexample showing that omitting `α_i^2` in `Q_i` causes the generalized Rayleigh
quotient `(Q_i, T_i)` to differ from `targetSINRSdr` when `α_i = 2`. -/
theorem errata_eq657_missing_rcs_sq :
    let g : Fin errataRcsNetwork.numTargets → (Fin errataRcsNetwork.numRx → ℂ) :=
      fun _ ↦ ![(1 : ℂ), 0]
    let tx : TxBeamformer errataRcsNetwork :=
      { comm := fun k ↦ if (k : ℕ) = 0 then Matrix.of fun r _ ↦ (1 / 2 : ℂ) * steeringVec 0 2 r
          else Matrix.of fun r _ ↦ (1 / 2 : ℂ) * steeringVec (1 / 2) 2 r
        sensing := fun t ↦ if (t : ℕ) = 0 then ![1 / 2, 0] else ![0, 1 / 2] }
    let W : SdrTxBeamformer errataRcsNetwork := tx.toSdr
    let ios : IosAllocation errataRcsNetwork.numIos := ⟨![1 / 2, 1 / 2], ![1 / 2, 1 / 2], 0, 0⟩
    let i0 : Fin errataRcsNetwork.numTargets := ⟨0, errataRcsNetwork.numTargets_pos⟩
    generalizedRayleigh (paperRadarSignalCov errataRcsNetwork ios W i0)
        (radarInterfNoiseCov errataRcsNetwork ios W i0) (g i0) ≠
      targetSINRSdr errataRcsNetwork ios W g i0 := by
  intro g tx W ios i0; let net := errataRcsNetwork
  have hg := const_vec_two_eq_e0 (rfl : net.numRx = 2) g rfl
  change generalizedRayleigh (paperRadarSignalCov net ios W i0) (radarInterfNoiseCov net ios W i0)
    (g i0) ≠ targetSINRSdr net ios W g i0; clear_value g; rw [hg]
  have hcov := tx_totalCov_of_sample rfl rfl (fun _ ↦ rfl) tx (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hios : ios = errataStdIos := rfl
  have hquad : Complex.re (star (e0 (n := net.numRx)) ⬝ᵥ ((paperRadarSignalCov net ios W i0) *ᵥ
      e0)) = 3 / 4 := by
    rw [paperRadarSignalCov_def]; exact quad_tr0_sample rfl rfl rfl ios hios W hcov i0
      (fun a b ↦ targetResp0_fin2 ⟨a, a.isLt⟩ ⟨b, b.isLt⟩)
      (fun a b ↦ rician_std_hRB_entry ⟨a, a.isLt⟩ ⟨b, b.isLt⟩)
  have hT : Complex.re (star (e0 (n := net.numRx)) ⬝ᵥ ((radarInterfNoiseCov net ios W i0) *ᵥ
      e0)) = 1 := by
    rw [radarInterfNoiseCov_def, sameSectorTargets_empty_of_one rfl rfl i0, Finset.sum_empty,
      zero_add]; change Complex.re (star _ ⬝ᵥ (((1 : ℝ) • 1) *ᵥ e0)) = 1
    rw [one_smul]; exact quad_one_e0 rfl
  rw [generalizedRayleigh_def, hquad, hT, div_one, targetSINRSdr_eq_generalizedRayleigh,
    generalizedRayleigh_def, radarSignalCov_def, Matrix.smul_mulVec, dotProduct_smul,
    Complex.real_smul, Complex.re_ofReal_mul, ← paperRadarSignalCov_def, hquad, hT, div_one]
  change (3 / 4 : ℝ) ≠ (2 : ℝ) ^ 2 * (3 / 4); norm_num

/-- Unconjugated and untransposed lifting matrix `Y_{i,i}^{paper}` from the source text. -/
def paperSensingLiftY (net : IsacNetwork) (W : SdrTxBeamformer net)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (i : Fin net.numTargets) :
    Matrix (Fin net.numIos) (Fin net.numIos) ℂ :=
  let v := (net.targetResp i)ᴴ *ᵥ g i; let P := net.hRB * W.totalCov * net.hRBᴴ
  (net.rcsCoeff i ^ 2 : ℂ) • (Matrix.diagonal (star v) * P * Matrix.diagonal v)
theorem paperSensingLiftY_def (net : IsacNetwork) (W : SdrTxBeamformer net)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (i : Fin net.numTargets) :
    paperSensingLiftY net W g i = (net.rcsCoeff i ^ 2 : ℂ) • (Matrix.diagonal
      (star ((net.targetResp i)ᴴ *ᵥ g i)) * (net.hRB * W.totalCov * net.hRBᴴ) *
      Matrix.diagonal ((net.targetResp i)ᴴ *ᵥ g i)) := by rfl

/-- Sample network with rank-1 off-diagonal `H_RB` and complex-phased target response for
testing the conjugation and transpose order in `Y_{i,i}`. -/
@[expose] def errataConjNetwork : IsacNetwork :=
  { numTx := 2, numRx := 2, iosHoriz := 2, iosVert := 1, usersRefl := 1, usersTrans := 1,
    targetsRefl := 1, targetsTrans := 1, numTx_pos := by decide, numRx_pos := by decide,
    iosHoriz_pos := by decide, iosVert_pos := by decide, users_pos := by decide,
    targets_pos := by decide, rxUsers := fun _ ↦ 2, streams := fun _ ↦ 1,
    streams_pos := fun _ ↦ by decide, streams_le_tx := fun _ ↦ by decide,
    streams_le_rx := fun _ ↦ by decide, rcsCoeff := fun _ ↦ 1, userNoiseVar := fun _ ↦ 1,
    userNoiseVar_pos := fun _ ↦ by norm_num, targetNoiseVar := fun _ ↦ 1,
    targetNoiseVar_pos := fun _ ↦ by norm_num, maxPower := 4, maxPower_pos := by norm_num,
    rateThreshold := Real.log 2 / 2, hRB := ricianChannel 2 1 1 2 1 (Matrix.vecMulVec
      (upaSteerVec 0 0 2 1) (star (steeringVec 0 2))) 0, hUR := fun k ↦ if (k : ℕ) = 0 then
      ricianChannel 8 1 1 2 1 (Matrix.vecMulVec (steeringVec 0 2) (star (upaSteerVec 0 0 2 1))) 0
      else ricianChannel 8 1 1 2 1 (Matrix.vecMulVec (steeringVec (1 / 2) 2) (star (upaSteerVec
      (1 / 2) 0 2 1))) 0, targetResp := fun _ ↦ targetRespMatrix 0 (3 / 4) 0 2 2 1 }
theorem errataConjNetwork_def : errataConjNetwork =
    { numTx := 2, numRx := 2, iosHoriz := 2, iosVert := 1, usersRefl := 1, usersTrans := 1,
      targetsRefl := 1, targetsTrans := 1, numTx_pos := by decide, numRx_pos := by decide,
      iosHoriz_pos := by decide, iosVert_pos := by decide, users_pos := by decide,
      targets_pos := by decide, rxUsers := fun _ ↦ 2, streams := fun _ ↦ 1,
      streams_pos := fun _ ↦ by decide, streams_le_tx := fun _ ↦ by decide,
      streams_le_rx := fun _ ↦ by decide, rcsCoeff := fun _ ↦ 1, userNoiseVar := fun _ ↦ 1,
      userNoiseVar_pos := fun _ ↦ by norm_num, targetNoiseVar := fun _ ↦ 1,
      targetNoiseVar_pos := fun _ ↦ by norm_num, maxPower := 4, maxPower_pos := by norm_num,
      rateThreshold := Real.log 2 / 2, hRB := ricianChannel 2 1 1 2 1 (Matrix.vecMulVec
        (upaSteerVec 0 0 2 1) (star (steeringVec 0 2))) 0, hUR := fun k ↦ if (k : ℕ) = 0 then
        ricianChannel 8 1 1 2 1 (Matrix.vecMulVec (steeringVec 0 2) (star (upaSteerVec 0 0 2 1))) 0
        else ricianChannel 8 1 1 2 1 (Matrix.vecMulVec (steeringVec (1 / 2) 2) (star (upaSteerVec
        (1 / 2) 0 2 1))) 0, targetResp := fun _ ↦ targetRespMatrix 0 (3 / 4) 0 2 2 1 } := by rfl

/-- Reflective IOS allocation with complex phase shift `π / 2` on element `1`. -/
def errataConjIos : IosAllocation 2 := ⟨![1, 1], ![0, 0], ![0, Real.pi / 2], 0⟩
theorem errataConjIos_def : errataConjIos =
    { alphaR := ![1, 1], alphaT := ![0, 0], betaR := ![0, Real.pi / 2], betaT := 0 } := by rfl

private lemma errataConj_thetaR_entry {N : ℕ} (hN : N = 2) (ios : IosAllocation N)
    (h : ios = hN ▸ errataConjIos) (n : Fin N) :
    thetaR ios n = if (n : ℕ) = 0 then 1 else Complex.I := by
  subst hN h; fin_cases n <;> [simp [errataConjIos_def, thetaR_apply];
    simpa [errataConjIos_def, thetaR_apply] using exp_I_mul_pi_div_two]
private lemma steeringVec_three_quarters_two : steeringVec (3 / 4) 2 = ![1, -Complex.I] := by
  ext m; fin_cases m <;> simp only [steeringVec_apply, Nat.cast_zero, Nat.cast_one, mul_one]
  · simp
  · rw [show Complex.I * ((2 * Real.pi * (3 / 4 : ℝ) : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I +
      Complex.I * ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring, Complex.exp_add,
      Complex.exp_pi_mul_I, exp_I_mul_pi_div_two]; simp
private lemma errataConj_targetResp_entry (i : Fin errataConjNetwork.numTargets) :
    ∀ (a : Fin errataConjNetwork.numRx) (b : Fin errataConjNetwork.numIos),
      errataConjNetwork.targetResp i a b = if (b : ℕ) = 0 then 1 else -Complex.I := by
  refine mat_cast_eq rfl rfl (errataConjNetwork.targetResp i)
    (fun _ y ↦ if y = 0 then 1 else -Complex.I) fun x y ↦ ?_
  change targetRespMatrix 0 (3 / 4) 0 2 2 1 x y = _; rw [targetRespMatrix_def,
    steeringVec_zero_two, upaSteerVec_two_one (3 / 4) _ steeringVec_three_quarters_two,
    vecMulVec_two]; fin_cases x <;> fin_cases y <;> simp
private lemma errataConj_hRB_eq :
    errataConjNetwork.hRB = signMat (m := errataConjNetwork.numIos) 1 := by
  ext a b; rw [signMat, Matrix.of_apply, ite_self]
  refine mat_cast_eq rfl rfl errataConjNetwork.hRB (fun _ _ ↦ 1) (fun x y ↦ ?_) a b
  change ricianChannel 2 1 1 2 1 (Matrix.vecMulVec (upaSteerVec 0 0 2 1) (star (steeringVec 0 2)))
    0 x y = 1; rw [ricianChannel_zero_nlos (c := 1) (by norm_num) (by norm_num) (by norm_num),
    upaSteerVec_two_one 0 _ steeringVec_zero_two, steeringVec_zero_two, vecMulVec_two]
  fin_cases x <;> fin_cases y <;> simp

/-- Counterexample showing that `paperSensingLiftY` disagrees with `sensingLiftSig` on an
`ESFeasible` allocation with `θ = [1, i]`. -/
theorem errata_eq816_y_conjugation :
    let g : Fin errataConjNetwork.numTargets → (Fin errataConjNetwork.numRx → ℂ) :=
      fun _ ↦ ![(1 : ℂ), 0]
    let tx : TxBeamformer errataConjNetwork :=
      { comm := fun k ↦ if (k : ℕ) = 0 then Matrix.of fun r _ ↦ (1 / 2 : ℂ) * steeringVec 0 2 r
          else Matrix.of fun r _ ↦ (1 / 2 : ℂ) * steeringVec (1 / 2) 2 r
        sensing := fun t ↦ if (t : ℕ) = 0 then ![1 / 2, 0] else ![0, 1 / 2] }
    let W : SdrTxBeamformer errataConjNetwork := tx.toSdr
    let i0 : Fin errataConjNetwork.numTargets := ⟨0, errataConjNetwork.numTargets_pos⟩
    let θ := iosThetaForTarget errataConjNetwork errataConjIos i0
    ESFeasible errataConjIos ∧ Complex.re (paperSensingLiftY errataConjNetwork W g i0 *
        Matrix.vecMulVec θ (star θ)).trace ≠
      Complex.re (sensingLiftSig errataConjNetwork W g i0 * homogLift θ 1).trace := by
  intro g tx W i0 θ; let net := errataConjNetwork
  let ios : IosAllocation net.numIos := errataConjIos
  let θ' := iosThetaForTarget net ios i0; have hg := const_vec_two_eq_e0 (rfl : net.numRx = 2) g rfl
  change ESFeasible errataConjIos ∧ Complex.re (paperSensingLiftY net W g i0 * Matrix.vecMulVec θ'
    (star θ')).trace ≠ Complex.re (sensingLiftSig net W g i0 * homogLift θ' 1).trace
  clear_value g; rw [hg]
  have hES : ESFeasible errataConjIos := by
    rw [ESFeasible_iff]; intro n; fin_cases n <;> simp only [errataConjIos_def, Pi.zero_apply]
    · exact es_pt (by norm_num) Real.two_pi_pos
    · change 0 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1 ∧ 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1 ∧ (1 : ℝ) + 0 = 1 ∧ 0 ≤
        Real.pi / 2 ∧ Real.pi / 2 < 2 * Real.pi ∧ 0 ≤ (0 : ℝ) ∧ (0 : ℝ) < 2 * Real.pi
      exact es_pt (by norm_num) (by linarith [Real.pi_pos]) (hbr0 := by positivity)
  have hside : net.targetSide i0 = .reflective := by
    rw [IsacNetwork.targetSide_def]
    exact ite_eq_left (Nat.zero_lt_one : (i0 : ℕ) < net.targetsRefl)
  have hth (n : Fin net.numIos) :
      iosTheta ios .reflective n = if (n : ℕ) = 0 then 1 else Complex.I := by
    rw [iosTheta_reflective]; exact errataConj_thetaR_entry rfl ios rfl n
  have hθ_entry (n : Fin net.numIos) : θ' n = if (n : ℕ) = 0 then 1 else Complex.I := by
    dsimp only [θ']; rw [iosThetaForTarget_def, hside]; exact hth n
  have hcov := tx_totalCov_of_sample rfl rfl (fun _ ↦ rfl) tx (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hP : net.hRB * W.totalCov * net.hRBᴴ = (3 / 2 : ℂ) • signMat 1 := by
    have h1 := signMat_quad_diag (rfl : net.numIos = 2) (rfl : net.numTx = 2) 1 (3 / 4 : ℂ) 1
      (Or.inl rfl); rw [show (2 : ℂ) * (1 : ℝ) * (1 : ℝ) * (3 / 4 : ℂ) = 3 / 2 by norm_num] at h1
    rw [errataConj_hRB_eq, hcov]; simpa using h1
  have hv (b : Fin net.numIos) :
      ((net.targetResp i0)ᴴ *ᵥ e0) b = if (b : ℕ) = 0 then 1 else Complex.I := by
    dsimp only [net]
    rw [Matrix.mulVec, dotProduct, sum_fin_two (rfl : errataConjNetwork.numRx = 2)]
    simp only [Matrix.conjTranspose_apply, errataConj_targetResp_entry, e0, ↓reduceIte, one_ne_zero,
      mul_one, mul_zero, add_zero]; rcases fin_two_val rfl b with hb | hb <;> simp [hb]
  have hrcs : net.rcsCoeff i0 = 1 := rfl
  have hlhs : Complex.re (paperSensingLiftY net W (fun _ ↦ e0) i0 *
      Matrix.vecMulVec θ' (star θ')).trace = 0 := by
    rw [paperSensingLiftY_def, hP, hrcs]; simp only [Complex.ofReal_one, one_pow, one_smul,
      Matrix.trace, Matrix.diag_apply, sum_fin_two (rfl : net.numIos = 2), Matrix.mul_apply,
      Matrix.vecMulVec_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
      Pi.star_apply, hθ_entry, hv, signMat]; simp
  have hS : sensingChannel net ios i0 = ((2 : ℝ) : ℂ) • signMat 1 := by
    dsimp only [net]; rw [sensingChannel_def, hside, iosMatrix_eq_diagonal_iosTheta,
      errataConj_hRB_eq]; ext a b; simp_rw [Matrix.mul_apply, sum_fin_two
      (rfl : errataConjNetwork.numIos = 2), Matrix.diagonal_apply, hth,
      errataConj_targetResp_entry, signMat]; simp; ring
  refine ⟨hES, ?_⟩; rw [hlhs, re_trace_sensingLiftSig_mul_homogLift net ios W (fun _ ↦ e0) i0 1,
    hS, hcov, hrcs, one_pow, one_mul, quad_signMat_one (rfl : net.numRx = 2) (rfl : net.numTx = 2)
    2 (3 / 4)]; norm_num

/-- Reflective-only interference sum `o ∈ {0, ..., O_R - 1}, o ≠ i` omitting transmissive-sector
targets. -/
def paperReflOnlyInterfPower (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (i : Fin net.numTargets) : ℝ :=
  ∑ o ∈ Finset.univ.filter (fun o : Fin net.numTargets ↦ (o : ℕ) < net.targetsRefl ∧ o ≠ i),
    net.rcsCoeff o ^ 2 * Complex.re (star (g i) ⬝ᵥ
      ((sensingChannel net ios o * W.totalCov * (sensingChannel net ios o)ᴴ) *ᵥ g i))
theorem paperReflOnlyInterfPower_def (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (i : Fin net.numTargets) : paperReflOnlyInterfPower net ios W g i = ∑ o ∈ Finset.univ.filter
      (fun o : Fin net.numTargets ↦ (o : ℕ) < net.targetsRefl ∧ o ≠ i), net.rcsCoeff o ^ 2 *
        Complex.re (star (g i) ⬝ᵥ ((sensingChannel net ios o * W.totalCov *
          (sensingChannel net ios o)ᴴ) *ᵥ g i)) := by rfl

/-- Three-target network (`O_R = 1, O_T = 2`) with distinct reflective and transmissive RCS
coefficients for testing the transmissive-sector interference sum. -/
@[expose] def errataSectorNetwork : IsacNetwork :=
  { numTx := 2, numRx := 2, iosHoriz := 2, iosVert := 1, usersRefl := 1, usersTrans := 1,
    targetsRefl := 1, targetsTrans := 2, numTx_pos := by decide, numRx_pos := by decide,
    iosHoriz_pos := by decide, iosVert_pos := by decide, users_pos := by decide,
    targets_pos := by decide, rxUsers := fun _ ↦ 2, streams := fun _ ↦ 1,
    streams_pos := fun _ ↦ by decide, streams_le_tx := fun _ ↦ by decide,
    streams_le_rx := fun _ ↦ by decide, rcsCoeff := ![1, 2, 2], userNoiseVar := fun _ ↦ 1,
    userNoiseVar_pos := fun _ ↦ by norm_num, targetNoiseVar := fun _ ↦ 1,
    targetNoiseVar_pos := fun _ ↦ by norm_num, maxPower := 4, maxPower_pos := by norm_num,
    rateThreshold := Real.log 2 / 2, hRB := ricianChannel (1 / 2) 1 1 2 1 (Matrix.vecMulVec
      (upaSteerVec 0 0 2 1) (star (steeringVec 0 2))) (Matrix.vecMulVec (upaSteerVec (1 / 2)
      0 2 1) (star (steeringVec (1 / 2) 2))), hUR := fun k ↦ if (k : ℕ) = 0 then ricianChannel
      8 1 1 2 1 (Matrix.vecMulVec (steeringVec 0 2) (star (upaSteerVec 0 0 2 1))) 0 else
      ricianChannel 8 1 1 2 1 (Matrix.vecMulVec (steeringVec (1 / 2) 2) (star (upaSteerVec
      (1 / 2) 0 2 1))) 0, targetResp := fun _ ↦ targetRespMatrix 0 0 0 2 2 1 }
theorem errataSectorNetwork_def : errataSectorNetwork =
    { numTx := 2, numRx := 2, iosHoriz := 2, iosVert := 1, usersRefl := 1, usersTrans := 1,
      targetsRefl := 1, targetsTrans := 2, numTx_pos := by decide, numRx_pos := by decide,
      iosHoriz_pos := by decide, iosVert_pos := by decide, users_pos := by decide,
      targets_pos := by decide, rxUsers := fun _ ↦ 2, streams := fun _ ↦ 1,
      streams_pos := fun _ ↦ by decide, streams_le_tx := fun _ ↦ by decide,
      streams_le_rx := fun _ ↦ by decide, rcsCoeff := ![1, 2, 2], userNoiseVar := fun _ ↦ 1,
      userNoiseVar_pos := fun _ ↦ by norm_num, targetNoiseVar := fun _ ↦ 1,
      targetNoiseVar_pos := fun _ ↦ by norm_num, maxPower := 4, maxPower_pos := by norm_num,
      rateThreshold := Real.log 2 / 2, hRB := ricianChannel (1 / 2) 1 1 2 1 (Matrix.vecMulVec
        (upaSteerVec 0 0 2 1) (star (steeringVec 0 2))) (Matrix.vecMulVec (upaSteerVec (1 / 2)
        0 2 1) (star (steeringVec (1 / 2) 2))), hUR := fun k ↦ if (k : ℕ) = 0 then ricianChannel
        8 1 1 2 1 (Matrix.vecMulVec (steeringVec 0 2) (star (upaSteerVec 0 0 2 1))) 0 else
        ricianChannel 8 1 1 2 1 (Matrix.vecMulVec (steeringVec (1 / 2) 2) (star (upaSteerVec
        (1 / 2) 0 2 1))) 0, targetResp := fun _ ↦ targetRespMatrix 0 0 0 2 2 1 } := by rfl

/-- Counterexample showing that restricting the interference sum to `o < O_R` differs from
`targetInterfPower` on transmissive-sector targets when `O_R = 1, O_T = 2`. -/
theorem errata_eq817_transmissive_sector_index :
    let g : Fin errataSectorNetwork.numTargets → (Fin errataSectorNetwork.numRx → ℂ) :=
      fun _ ↦ ![(1 : ℂ), 0]
    let tx : TxBeamformer errataSectorNetwork :=
      { comm := fun k ↦ if (k : ℕ) = 0 then Matrix.of fun r _ ↦ (1 / 2 : ℂ) * steeringVec 0 2 r
          else Matrix.of fun r _ ↦ (1 / 2 : ℂ) * steeringVec (1 / 2) 2 r
        sensing := fun t ↦ if (t : ℕ) = 0 then ![1 / 2, 0] else ![0, 1 / 2] }
    let W : SdrTxBeamformer errataSectorNetwork := tx.toSdr
    let ios : IosAllocation errataSectorNetwork.numIos := ⟨![1 / 2, 1 / 2], ![1 / 2, 1 / 2], 0, 0⟩
    let i : Fin errataSectorNetwork.numTargets := ⟨1, by decide⟩
    paperReflOnlyInterfPower errataSectorNetwork ios W g i ≠
      targetInterfPower errataSectorNetwork ios W g i := by
  intro g tx W ios i; let net := errataSectorNetwork
  have hg := const_vec_two_eq_e0 (rfl : net.numRx = 2) g rfl
  change paperReflOnlyInterfPower net ios W g i ≠ targetInterfPower net ios W g i
  clear_value g; rw [hg]
  have hcov := tx_totalCov_of_sample rfl rfl (fun _ ↦ rfl) tx (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hios : ios = errataStdIos := rfl
  have hquad_o (o : Fin net.numTargets) : Complex.re (star (e0 (n := net.numRx)) ⬝ᵥ
      ((sensingChannel net ios o * W.totalCov * (sensingChannel net ios o)ᴴ) *ᵥ e0)) = 3 / 4 :=
    quad_tr0_sample rfl rfl rfl ios hios W hcov o (fun a b ↦ targetResp0_fin2 ⟨a, a.isLt⟩
      ⟨b, b.isLt⟩) (fun a b ↦ rician_std_hRB_entry ⟨a, a.isLt⟩ ⟨b, b.isLt⟩)
  have htR : net.targetsRefl = 1 := rfl
  have hfilt : Finset.univ.filter (fun o : Fin net.numTargets ↦ (o : ℕ) < net.targetsRefl ∧ o ≠ i)
      = {⟨0, net.numTargets_pos⟩} := by ext o; fin_cases o <;> simp [htR, i, Fin.ext_iff]
  have hsame : net.sameSectorTargets i = {⟨2, by decide⟩} := by ext o; fin_cases o <;> simp
    [IsacNetwork.mem_sameSectorTargets, IsacNetwork.targetSide_def, htR, i, Fin.ext_iff]
  rw [paperReflOnlyInterfPower_def, hfilt, Finset.sum_singleton, hquad_o, targetInterfPower_def,
    hsame, Finset.sum_singleton, hquad_o]; change ((![1, 2, 2] : Fin 3 → ℝ) 0) ^ 2 * (3 / 4) ≠
    ((![1, 2, 2] : Fin 3 → ℝ) 2) ^ 2 * (3 / 4); norm_num

private lemma sinr_e0_of_sample {net : IsacNetwork} (hIos : net.numIos = 2) (hTx : net.numTx = 2)
    (hRx : net.numRx = 2) (hR : net.targetsRefl = 1) (hT : net.targetsTrans = 1)
    (ios : IosAllocation net.numIos) (hios : ios = hIos ▸ errataStdIos)
    (W : SdrTxBeamformer net) (hcov : W.totalCov = (3 / 4 : ℂ) • 1)
    (i0 : Fin net.numTargets) (hrcs : net.rcsCoeff i0 = 1) (hnv : net.targetNoiseVar i0 = 1)
    (hResp : ∀ (a : Fin net.numRx) (b : Fin net.numIos), net.targetResp i0 a b = 1)
    (hRB : ∀ (a : Fin net.numIos) (b : Fin net.numTx), net.hRB a b = signMat 0 a b) :
    targetSINRSdr net ios W (fun _ ↦ e0) i0 = 3 / 4 := by
  rw [targetSINRSdr_eq_sum, sameSectorTargets_empty_of_one hR hT _, Finset.sum_empty, zero_add,
    quad_tr0_sample hIos hTx hRx ios hios W hcov i0 hResp hRB, hrcs, hnv, sum_norm_sq_e0 hRx]
  norm_num

/-- Counterexample showing that omitting `+ c_i` in the lifted sensing ratio strictly
overestimates `targetSINRSdr` even when same-sector interference is positive (`3 / 3 ≠ 3 / 4` on
`errataSectorNetwork` at target `1`). -/
theorem errata_eq821_missing_noise_term :
    let net := errataSectorNetwork
    let ios : IosAllocation net.numIos := ⟨![1 / 2, 1 / 2], ![1 / 2, 1 / 2], 0, 0⟩
    let tx : TxBeamformer net :=
      { comm := fun k ↦ if (k : ℕ) = 0 then Matrix.of fun r _ ↦ (1 / 2 : ℂ) * steeringVec 0 2 r
          else Matrix.of fun r _ ↦ (1 / 2 : ℂ) * steeringVec (1 / 2) 2 r
        sensing := fun t ↦ if (t : ℕ) = 0 then ![1 / 2, 0] else ![0, 1 / 2] }
    let g : Fin net.numTargets → (Fin net.numRx → ℂ) := fun _ ↦ ![(1 : ℂ), 0]
    let W := tx.toSdr
    let i1 : Fin net.numTargets := ⟨1, by decide⟩
    let Θ := homogLift (iosThetaForTarget net ios i1) 1
    0 < sensingNoiseCoeff net g i1 ∧
      0 < Complex.re (sensingLiftInterf net W g i1 * Θ).trace ∧
      Complex.re (sensingLiftSig net W g i1 * Θ).trace /
          Complex.re (sensingLiftInterf net W g i1 * Θ).trace ≠
        targetSINRSdr net ios W g i1 := by
  intro net ios tx g W i1 Θ
  have hg := const_vec_two_eq_e0 (rfl : net.numRx = 2) g rfl
  change 0 < sensingNoiseCoeff net g i1 ∧
    0 < Complex.re (sensingLiftInterf net W g i1 * Θ).trace ∧
    Complex.re (sensingLiftSig net W g i1 * Θ).trace /
        Complex.re (sensingLiftInterf net W g i1 * Θ).trace ≠
      targetSINRSdr net ios W g i1
  clear_value g; rw [hg]
  have hcov := tx_totalCov_of_sample rfl rfl (fun _ ↦ rfl) tx (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hios : ios = errataStdIos := rfl
  have hquad_o (o : Fin net.numTargets) : Complex.re (star (e0 (n := net.numRx)) ⬝ᵥ
      ((sensingChannel net ios o * W.totalCov * (sensingChannel net ios o)ᴴ) *ᵥ e0)) = 3 / 4 :=
    quad_tr0_sample rfl rfl rfl ios hios W hcov o
      (fun a b ↦ targetResp0_fin2 ⟨a, a.isLt⟩ ⟨b, b.isLt⟩)
      (fun a b ↦ rician_std_hRB_entry ⟨a, a.isLt⟩ ⟨b, b.isLt⟩)
  have htR : net.targetsRefl = 1 := rfl
  have hsame : net.sameSectorTargets i1 = {⟨2, by decide⟩} := by
    ext o; fin_cases o <;> simp [IsacNetwork.mem_sameSectorTargets, IsacNetwork.targetSide_def,
      htR, i1, Fin.ext_iff]
  have hsig : Complex.re (sensingLiftSig net W (fun _ ↦ e0) i1 * Θ).trace = 3 := by
    dsimp only [Θ]
    rw [re_trace_sensingLiftSig_mul_homogLift, hquad_o i1]
    change ((![1, 2, 2] : Fin 3 → ℝ) 1) ^ 2 * (3 / 4) = 3
    norm_num
  have hinterf : Complex.re (sensingLiftInterf net W (fun _ ↦ e0) i1 * Θ).trace = 3 := by
    dsimp only [Θ]
    rw [re_trace_sensingLiftInterf_mul_homogLift, hsame, Finset.sum_singleton, hquad_o]
    change ((![1, 2, 2] : Fin 3 → ℝ) 2) ^ 2 * (3 / 4) = 3
    norm_num
  have hnoise : sensingNoiseCoeff net (fun _ ↦ e0) i1 = 1 := by
    rw [sensingNoiseCoeff_def, sum_norm_sq_e0 (rfl : net.numRx = 2)]
    change (1 : ℝ) * 1 = 1
    norm_num
  have hsinr : targetSINRSdr net ios W (fun _ ↦ e0) i1 = 3 / 4 := by
    rw [targetSINRSdr_eq_trace_homogLift net ios W (fun _ ↦ e0) i1 1]
    change Complex.re (sensingLiftSig net W (fun _ ↦ e0) i1 * Θ).trace /
      (Complex.re (sensingLiftInterf net W (fun _ ↦ e0) i1 * Θ).trace +
        sensingNoiseCoeff net (fun _ ↦ e0) i1) = 3 / 4
    rw [hsig, hinterf, hnoise]; norm_num
  refine ⟨by rw [hnoise]; norm_num, by rw [hinterf]; norm_num, ?_⟩
  rw [hsig, hinterf, hsinr]; norm_num

/-- Single-target (`O_R = 1`) witness for the missing `+ c_i` term: the interference trace vanishes
while `c_0 > 0` and `targetSINRSdr > 0` (making the noise-free denominator zero). -/
theorem errata_eq821_single_target_zero_denom :
    let net := errataStdNetwork
    let ios : IosAllocation net.numIos := errataStdIos
    let tx : TxBeamformer net := errataStdTx
    let g : Fin net.numTargets → (Fin net.numRx → ℂ) := fun _ ↦ ![(1 : ℂ), 0]
    let W := tx.toSdr
    let i0 : Fin net.numTargets := ⟨0, net.numTargets_pos⟩
    let Θ := homogLift (iosThetaForTarget net ios i0) 1
    0 < sensingNoiseCoeff net g i0 ∧
      Complex.re (sensingLiftInterf net W g i0 * Θ).trace = 0 ∧
      0 < targetSINRSdr net ios W g i0 := by
  intro net ios tx g W i0 Θ
  have hg := const_vec_two_eq_e0 (rfl : net.numRx = 2) g rfl
  change 0 < sensingNoiseCoeff net g i0 ∧
    Complex.re (sensingLiftInterf net W g i0 * Θ).trace = 0 ∧
    0 < targetSINRSdr net ios W g i0
  clear_value g; rw [hg]
  have hinterf : Complex.re (sensingLiftInterf net W (fun _ ↦ e0) i0 * Θ).trace = 0 := by
    dsimp only [Θ]
    rw [re_trace_sensingLiftInterf_mul_homogLift, sameSectorTargets_empty_of_one rfl rfl i0,
      Finset.sum_empty]
  have hcov := tx_totalCov_of_sample rfl rfl (fun _ ↦ rfl) tx (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hsinr : targetSINRSdr net ios W (fun _ ↦ e0) i0 = 3 / 4 :=
    sinr_e0_of_sample rfl rfl rfl rfl rfl ios rfl W hcov i0 rfl rfl
      (fun a b ↦ targetResp0_fin2 ⟨a, a.isLt⟩ ⟨b, b.isLt⟩)
      (fun a b ↦ rician_std_hRB_entry ⟨a, a.isLt⟩ ⟨b, b.isLt⟩)
  exact ⟨sensingNoiseCoeff_pos net (e0_ne_zero net.numRx_pos), hinterf, by rw [hsinr]; norm_num⟩

/-- Counterexample refuting strict inequality `q_{m,2.1}^{(i)} > q_{m,2.2}^{(i)}` in Appendix A
when cross-target same-sector interference vanishes (`O_R = 1`). -/
theorem errata_eq1021_strict_ineq_counterexample :
    let net := errataStdNetwork
    let ios : IosAllocation net.numIos := errataStdIos
    let tx : TxBeamformer net := errataStdTx
    let g : Fin net.numTargets → (Fin net.numRx → ℂ) := fun _ ↦ ![(1 : ℂ), 0]
    let W := tx.toSdr
    let i0 : Fin net.numTargets := ⟨0, net.numTargets_pos⟩
    let qPrev : ℝ := 1
    g i0 ≠ 0 ∧ targetSINRSdr net ios W g i0 < qPrev ∧
      p22TargetMargin net ios W g qPrev i0 =
        targetSINRSdr net ios W g i0 := by
  intro net ios tx g W i0 qPrev
  have hg_eq := const_vec_two_eq_e0 (rfl : net.numRx = 2) g rfl
  change g i0 ≠ 0 ∧ targetSINRSdr net ios W g i0 < qPrev ∧ p22TargetMargin net ios W g qPrev i0 =
    targetSINRSdr net ios W g i0; clear_value g; rw [hg_eq]
  have hg : (e0 (n := net.numRx)) ≠ 0 := e0_ne_zero net.numRx_pos
  have hinterf : targetInterfPower net ios W (fun _ ↦ e0) i0 = 0 := by
    rw [targetInterfPower_def, sameSectorTargets_empty_of_one rfl rfl i0, Finset.sum_empty]
  have hcov := tx_totalCov_of_sample rfl rfl (fun _ ↦ rfl) tx (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hsinr : targetSINRSdr net ios W (fun _ ↦ e0) i0 = 3 / 4 :=
    sinr_e0_of_sample rfl rfl rfl rfl rfl ios rfl W hcov i0 rfl rfl
      (fun a b ↦ targetResp0_fin2 ⟨a, a.isLt⟩ ⟨b, b.isLt⟩)
      (fun a b ↦ rician_std_hRB_entry ⟨a, a.isLt⟩ ⟨b, b.isLt⟩)
  refine ⟨hg, by rw [hsinr]; norm_num, ?_⟩
  rw [p22TargetMargin_eq_targetSINR_add net ios W qPrev hg, hinterf, zero_div, zero_mul, add_zero]

/-- Counterexample showing that omitting `+ G_k J_k G_k^H` in `E_k` strictly underestimates
`mseMatrix` at the optimal MMSE equalizer `G_0^*`. -/
theorem errata_eq1052_missing_gjg :
    let net := errataStdNetwork
    let ios : IosAllocation net.numIos := errataStdIos
    let tx : TxBeamformer net := errataStdTx
    let k0 : Fin net.numUsers := ⟨0, net.numUsers_pos⟩
    let G := optMmseEqualizer net ios tx k0
    let H := commChannel net ios k0
    let W0 := tx.comm k0
    (1 - G * H * W0) * (1 - G * H * W0)ᴴ ≠ mseMatrix net ios tx k0 G := by
  intro net ios tx k0 G H W0 h
  let J := interferenceNoiseCov net ios tx.toSdr k0
  change (1 - G * H * W0) * (1 - G * H * W0)ᴴ = mseMatrix net ios tx k0 G at h
  rw [mseMatrix_def] at h; have hGJG : G * J * Gᴴ = 0 := add_left_cancel (by simpa only
    [H, W0, J, add_zero] using h.symm); have hJ := interferenceNoiseCov_posDef net ios tx.toSdr k0
  let s0 : Fin (net.streams k0) := ⟨0, net.streams_pos k0⟩
  let v : Fin (net.rxUsers k0) → ℂ := fun r ↦ Gᴴ r s0
  have hv_quad : star v ⬝ᵥ (J *ᵥ v) = 0 := by
    rw [show star v ⬝ᵥ (J *ᵥ v) = (G * J * Gᴴ) s0 s0 by
      simp only [v, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Pi.star_apply, star_star, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring, hGJG]; rfl
  have hv0 : v = 0 := Classical.byContradiction fun hne ↦ (hJ.dotProduct_mulVec_pos hne).ne' hv_quad
  have hG0 : G = 0 := by
    ext a r; have ha0 : (a : ℕ) = 0 := by have hlt := a.isLt; change (a : ℕ) < 1 at hlt; omega
    simpa [v, Matrix.conjTranspose_apply, show a = s0 from Fin.ext ha0] using
      congrArg (starRingEnd ℂ) (congrFun hv0 r)
  let S := totalRxCov net ios tx.toSdr k0
  have hGS : G * S = W0ᴴ * Hᴴ := by
    dsimp only [G]; rw [optMmseEqualizer_def]; exact Matrix.nonsing_inv_mul_cancel_right S _
      ((Matrix.isUnit_iff_isUnit_det S).mp (totalRxCov_posDef _ _ _ _).isUnit)
  rw [hG0, Matrix.zero_mul] at hGS
  have h00 := congrArg (fun M : Matrix (Fin (net.streams k0)) (Fin (net.rxUsers k0)) ℂ ↦
    M s0 ⟨0, net.rxUsers_pos k0⟩) hGS
  simp only [Matrix.zero_apply] at h00
  have hc : starRingEnd ℂ ((Real.sqrt 2 : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  have hcomm := commChannel_of_sample (net := net) rfl rfl rfl
    (fun a b ↦ rician_std_hRB_entry ⟨a, a.isLt⟩ ⟨b, b.isLt⟩) ios rfl k0 rfl
    (fun a b ↦ rician_std_hUR_entry ⟨k0, k0.isLt⟩ ⟨a, a.isLt⟩ ⟨b, b.isLt⟩)
  have htx_comm (a : Fin net.numTx) :
      tx.comm k0 a s0 = (1 / 2 : ℂ) := by
    change (1 / 2 : ℂ) * steeringVec 0 2 ⟨a, a.isLt⟩ = 1 / 2
    rw [steeringVec_apply]; simp
  have hW0H0 : (W0ᴴ * Hᴴ) s0 ⟨0, net.rxUsers_pos k0⟩ = ((Real.sqrt 2 : ℝ) : ℂ) := by
    dsimp only [H, W0]; rw [Matrix.mul_apply, sum_fin_two (rfl : net.numTx = 2),
      hcomm, show (k0 : ℕ) = 0 from rfl]
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, signMat,
      Matrix.of_apply, ↓reduceIte, htx_comm, Complex.star_def, hc, ite_self, map_one, map_div₀,
      map_ofNat, mul_one]
    ring
  rw [hW0H0] at h00; have hsq : Real.sqrt 2 = 0 := by exact_mod_cast h00.symm
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

end

end Papers.arxiv_2307_06605
