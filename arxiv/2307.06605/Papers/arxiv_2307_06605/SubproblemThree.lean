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

public import Papers.arxiv_2307_06605.HomogSdrLifting

/-!
# Sub-Problem 3: Problems (P3) & (P3.1) and Appendix A Step (2)

Formalization of Section III.C.4 ("Problems (P3) and (P3.1) SDR Formulation",
`bare_jrnl.tex:758-768, 835-844`) and Appendix A Step (2) (`bare_jrnl.tex:1034-1036`) of Zhang et
al., *Intelligent Omni Surfaces assisted Integrated Multi Target Sensing and Multi User MIMO
Communications* (`arXiv:2307.06605v1`), building on `WmmseRate` and `HomogSdrLifting` under
standard Lean axioms.

## Main declarations

* **Problems (P3) & (P3.1) feasibility**: `ProblemP3Feasible`, `ProblemP3Feasible_def`,
  `ProblemP3Feasible_iff`, `ProblemP31WmmseFeasible`, `ProblemP31WmmseFeasible_def`,
  `ProblemP31SdpFeasible`, `ProblemP31SdpFeasible_def`, `problemP31WmmseFeasible_to_sdp`,
  `problemP3Feasible_of_problemP31WmmseFeasible`.
* **Dinkelbach margins & SDR constraint equivalence**: `p31TargetMargin`, `p31TargetMargin_def`,
  `problemP31Sdp_targetMargin_eq`, `p31MinMargin`, `p31MinMargin_def`, `p31MinMargin_le`,
  `le_p31MinMargin_iff`.
* **Appendix A Step (2) monotonicity**: `p31TargetMargin_eq_sinr_add`,
  `le_p31TargetMargin_iff_le_targetSINRSdr`, `le_p31MinMargin_iff_le_minTargetSINRSdr`,
  `prop1_step2_ios_monotone`, `prop1_step2_ios_monotone_wmmse`.

## Source correspondence

Corresponds to `bare_jrnl.tex:758-768`, `835-844`, and `1034-1036`:
* Eqs. (761)-(766): `ProblemP3Feasible`.
* Eqs. (837)-(842): `ProblemP31WmmseFeasible`, `ProblemP31SdpFeasible`,
  `problemP31WmmseFeasible_to_sdp`, `problemP3Feasible_of_problemP31WmmseFeasible`,
  `p31TargetMargin`, `p31MinMargin`, `problemP31Sdp_targetMargin_eq`.
* Appendix A Step (2) (lines 1034-1036): `p31TargetMargin_eq_sinr_add`,
  `le_p31TargetMargin_iff_le_targetSINRSdr`, `le_p31MinMargin_iff_le_minTargetSINRSdr`,
  `prop1_step2_ios_monotone`, `prop1_step2_ios_monotone_wmmse`.

## Source discrepancies

* `bare_jrnl.tex:838` writes `E[A_{1,k}]` in the WMMSE trace constraint of Problem (P3.1), whereas
  `wmmseQuadMatrix` is deterministic given `(W, V_k, G_k)` (`WmmseRate` and `HomogSdrLifting`);
  `ProblemP31WmmseFeasible` and `ProblemP31SdpFeasible` use `wmmseQuadMatrix` directly.
* `bare_jrnl.tex:839` builds on `A_{2,i}`, `A_{3,i}`, and `c_i` from Section III.C.3, where
  `bare_jrnl.tex:815-821, 834` had conjugation, sector-index, and missing `+ c_i` discrepancies
  repaired in `HomogSdrLifting`; `p31TargetMargin` and `problemP31Sdp_targetMargin_eq` use the
  repaired `sensingLiftSig`, `sensingLiftInterf`, and `sensingNoiseCoeff`.
-/

public section

namespace Papers.arxiv_2307_06605

noncomputable section

open scoped ComplexOrder Matrix

private lemma posSemidef_re_trace_mul_nonneg {d : ℕ} {V Q : Matrix (Fin d) (Fin d) ℂ}
    (hV : V.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ Complex.re (V * Q).trace := by
  let U := (hV.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hspec : V = U * Matrix.diagonal (RCLike.ofReal ∘ hV.isHermitian.eigenvalues) * Uᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hV.isHermitian.spectral_theorem
  have htr : (V * Q).trace =
      (Matrix.diagonal (RCLike.ofReal ∘ hV.isHermitian.eigenvalues) * (Uᴴ * Q * U)).trace := by
    conv_lhs => rw [hspec]
    simp only [Matrix.mul_assoc]; rw [Matrix.trace_mul_comm U]; simp only [Matrix.mul_assoc]
  rw [htr, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.diagonal_mul, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal, Complex.re_sum, Complex.re_ofReal_mul]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hV.eigenvalues_nonneg i) ?_
  have hM : (Uᴴ * Q * U).PosSemidef := hQ.conjTranspose_mul_mul_same U
  have hdiag : (star (Pi.single i (1 : ℂ)) ⬝ᵥ ((Uᴴ * Q * U) *ᵥ Pi.single i (1 : ℂ))) =
      (Uᴴ * Q * U) i i := by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  simpa [RCLike.re_eq_complex_re, hdiag] using hM.re_dotProduct_nonneg (Pi.single i 1)

/-! ### 4. Problems (P3) & (P3.1) and Appendix A Step (2) Monotonicity -/

/-- Feasibility predicate for Problem (P3) (Eq. 761-766). -/
def ProblemP3Feasible (net : IsacNetwork) (W : TxBeamformer net)
    (ios : IosAllocation net.numIos) : Prop :=
  ESFeasible ios ∧ ∀ k : Fin net.numUsers, net.rateThreshold ≤ achievableRate net ios W k

theorem ProblemP3Feasible_def (net : IsacNetwork) (W : TxBeamformer net)
    (ios : IosAllocation net.numIos) :
    ProblemP3Feasible net W ios =
      (ESFeasible ios ∧
        ∀ k : Fin net.numUsers, net.rateThreshold ≤ achievableRate net ios W k) := by rfl

@[simp, grind =]
theorem ProblemP3Feasible_iff (net : IsacNetwork) (W : TxBeamformer net)
    (ios : IosAllocation net.numIos) :
    ProblemP3Feasible net W ios ↔
      ESFeasible ios ∧
        ∀ k : Fin net.numUsers, net.rateThreshold ≤ achievableRate net ios W k := by exact Iff.rfl

/-- Fixed-`(V, G)` WMMSE feasibility constraint of Problem (P3.1) for IOS allocation `ios`
(Eq. 838 & Eq. 841). -/
def ProblemP31WmmseFeasible (net : IsacNetwork) (W : TxBeamformer net)
    (V : (k : Fin net.numUsers) → Matrix (Fin (net.streams k)) (Fin (net.streams k)) ℂ)
    (G : (k : Fin net.numUsers) → Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ)
    (ios : IosAllocation net.numIos) : Prop :=
  ESFeasible ios ∧
    ∀ k : Fin net.numUsers,
      Complex.re (V k + (net.userNoiseVar k : ℝ) • (V k * G k * (G k)ᴴ)).trace +
          Complex.re (wmmseQuadMatrix net W k (V k) (G k) *
            homogLift (iosThetaForUser net ios k) 1).trace -
          Real.log (Complex.re (V k).det) ≤
        (net.streams k : ℝ) - net.rateThreshold

theorem ProblemP31WmmseFeasible_def (net : IsacNetwork) (W : TxBeamformer net)
    (V : (k : Fin net.numUsers) → Matrix (Fin (net.streams k)) (Fin (net.streams k)) ℂ)
    (G : (k : Fin net.numUsers) → Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ)
    (ios : IosAllocation net.numIos) :
    ProblemP31WmmseFeasible net W V G ios =
      (ESFeasible ios ∧
        ∀ k : Fin net.numUsers,
          Complex.re (V k + (net.userNoiseVar k : ℝ) • (V k * G k * (G k)ᴴ)).trace +
              Complex.re (wmmseQuadMatrix net W k (V k) (G k) *
                homogLift (iosThetaForUser net ios k) 1).trace -
              Real.log (Complex.re (V k).det) ≤
            (net.streams k : ℝ) - net.rateThreshold) := by rfl

/-- Relaxed SDR feasibility predicate for Problem (P3.1) over lifted PSD matrices
`Θ̃_R, Θ̃_T` (`Θ̃ : AreaSide → Matrix (Fin (N+1)) (Fin (N+1)) ℂ`, Eqs. 838, 840, 841). -/
def ProblemP31SdpFeasible (net : IsacNetwork) (W : TxBeamformer net)
    (V : (k : Fin net.numUsers) → Matrix (Fin (net.streams k)) (Fin (net.streams k)) ℂ)
    (G : (k : Fin net.numUsers) → Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ)
    (ThetaLift : AreaSide → Matrix (Fin (net.numIos + 1)) (Fin (net.numIos + 1)) ℂ) : Prop :=
  (∀ s, (ThetaLift s).PosSemidef) ∧
    (∀ s, ThetaLift s ⟨net.numIos, Nat.lt_succ_self net.numIos⟩
      ⟨net.numIos, Nat.lt_succ_self net.numIos⟩ = 1) ∧
    (∀ n : Fin net.numIos,
      0 ≤ Complex.re (ThetaLift .reflective n.castSucc n.castSucc) ∧
      0 ≤ Complex.re (ThetaLift .transmissive n.castSucc n.castSucc) ∧
      Complex.re (ThetaLift .reflective n.castSucc n.castSucc) +
        Complex.re (ThetaLift .transmissive n.castSucc n.castSucc) = 1) ∧
    ∀ k : Fin net.numUsers,
      Complex.re (V k + (net.userNoiseVar k : ℝ) • (V k * G k * (G k)ᴴ)).trace +
          Complex.re (wmmseQuadMatrix net W k (V k) (G k) *
            ThetaLift (net.userSide k)).trace -
          Real.log (Complex.re (V k).det) ≤
        (net.streams k : ℝ) - net.rateThreshold

theorem ProblemP31SdpFeasible_def (net : IsacNetwork) (W : TxBeamformer net)
    (V : (k : Fin net.numUsers) → Matrix (Fin (net.streams k)) (Fin (net.streams k)) ℂ)
    (G : (k : Fin net.numUsers) → Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ)
    (ThetaLift : AreaSide → Matrix (Fin (net.numIos + 1)) (Fin (net.numIos + 1)) ℂ) :
    ProblemP31SdpFeasible net W V G ThetaLift =
      ((∀ s, (ThetaLift s).PosSemidef) ∧
        (∀ s, ThetaLift s ⟨net.numIos, Nat.lt_succ_self net.numIos⟩
          ⟨net.numIos, Nat.lt_succ_self net.numIos⟩ = 1) ∧
        (∀ n : Fin net.numIos,
          0 ≤ Complex.re (ThetaLift .reflective n.castSucc n.castSucc) ∧
          0 ≤ Complex.re (ThetaLift .transmissive n.castSucc n.castSucc) ∧
          Complex.re (ThetaLift .reflective n.castSucc n.castSucc) +
            Complex.re (ThetaLift .transmissive n.castSucc n.castSucc) = 1) ∧
        ∀ k : Fin net.numUsers,
          Complex.re (V k + (net.userNoiseVar k : ℝ) • (V k * G k * (G k)ᴴ)).trace +
              Complex.re (wmmseQuadMatrix net W k (V k) (G k) *
                ThetaLift (net.userSide k)).trace -
              Real.log (Complex.re (V k).det) ≤
            (net.streams k : ℝ) - net.rateThreshold) := by rfl

/-- Every `ProblemP31WmmseFeasible` IOS allocation lifts to a feasible solution of the relaxed SDP
`ProblemP31SdpFeasible` via `s ↦ homogLift (iosTheta ios s) 1`. -/
theorem problemP31WmmseFeasible_to_sdp (net : IsacNetwork) (W : TxBeamformer net)
    {V : (k : Fin net.numUsers) → Matrix (Fin (net.streams k)) (Fin (net.streams k)) ℂ}
    {G : (k : Fin net.numUsers) → Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ}
    {ios : IosAllocation net.numIos} (h : ProblemP31WmmseFeasible net W V G ios) :
    ProblemP31SdpFeasible net W V G (fun s ↦ homogLift (iosTheta ios s) 1) := by
  refine ⟨fun s ↦ homogLift_posSemidef _ 1, fun s ↦ homogLift_last_last _ (by simp),
    fun n ↦ ?_, fun k ↦ by simpa only [iosThetaForUser_def] using h.2 k⟩
  dsimp only
  rw [iosTheta_reflective, iosTheta_transmissive, homogLift_diag_castSucc,
    homogLift_diag_castSucc, Complex.ofReal_re, Complex.ofReal_re,
    normSq_thetaR ios (h.1.alphaR_nonneg n), normSq_thetaT ios (h.1.alphaT_nonneg n)]
  exact ⟨h.1.alphaR_nonneg n, h.1.alphaT_nonneg n, h.1.alphaR_add_alphaT n⟩

/-- Any `ProblemP31WmmseFeasible` IOS allocation with `V_k ≻ 0` satisfies the original rate
constraints of Problem (P3). -/
theorem problemP3Feasible_of_problemP31WmmseFeasible (net : IsacNetwork) (W : TxBeamformer net)
    {V : (k : Fin net.numUsers) → Matrix (Fin (net.streams k)) (Fin (net.streams k)) ℂ}
    {G : (k : Fin net.numUsers) → Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ}
    (hV : ∀ k, (V k).PosDef) {ios : IosAllocation net.numIos}
    (h : ProblemP31WmmseFeasible net W V G ios) :
    ProblemP3Feasible net W ios := by
  refine ⟨h.1, fun k ↦ ?_⟩
  have hge := wmmseRateObj_ge_sub_rate net ios W k (hV k) (G k)
  rw [wmmseRateObj_eq_trace_homogLift_one] at hge
  have hk := h.2 k
  linarith

/-- Normalized Dinkelbach margin `q_{m,3.1}^{(i)}` of target `i` in Problem (P3.1) (Eq. 839):
`(Re tr((A_{2,i} - q A_{3,i}) Θ̃_i)) / c_i`. -/
def p31TargetMargin (net : IsacNetwork) (W : SdrTxBeamformer net)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (q : ℝ)
    (ios : IosAllocation net.numIos) (i : Fin net.numTargets) : ℝ :=
  Complex.re ((sensingLiftSig net W g i - (q : ℂ) • sensingLiftInterf net W g i) *
      homogLift (iosThetaForTarget net ios i) 1).trace /
    sensingNoiseCoeff net g i

theorem p31TargetMargin_def (net : IsacNetwork) (W : SdrTxBeamformer net)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (q : ℝ)
    (ios : IosAllocation net.numIos) (i : Fin net.numTargets) :
    p31TargetMargin net W g q ios i =
      Complex.re ((sensingLiftSig net W g i - (q : ℂ) • sensingLiftInterf net W g i) *
          homogLift (iosThetaForTarget net ios i) 1).trace /
        sensingNoiseCoeff net g i := by rfl

/-- Exact equivalence between the lifted SDP constraint Eq. (839) at rank-1
`homogLift (iosTheta ios (net.targetSide i)) 1` and `q ≤ p31TargetMargin`. -/
theorem problemP31Sdp_targetMargin_eq (net : IsacNetwork) (W : SdrTxBeamformer net)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (qPrev q : ℝ)
    (ios : IosAllocation net.numIos) {i : Fin net.numTargets} (hg : g i ≠ 0) :
    q * sensingNoiseCoeff net g i ≤
      Complex.re ((sensingLiftSig net W g i - (qPrev : ℂ) • sensingLiftInterf net W g i) *
        homogLift (iosTheta ios (net.targetSide i)) 1).trace ↔
      q ≤ p31TargetMargin net W g qPrev ios i := by
  rw [p31TargetMargin_def, iosThetaForTarget_def, le_div_iff₀ (sensingNoiseCoeff_pos net hg)]

/-- Worst-case Dinkelbach margin `min_i q_{m,3.1}^{(i)}` across all radar targets (Eq. 837). -/
def p31MinMargin (net : IsacNetwork) (W : SdrTxBeamformer net)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (q : ℝ)
    (ios : IosAllocation net.numIos) : ℝ :=
  Finset.univ.inf' ⟨⟨0, net.targets_pos⟩, Finset.mem_univ _⟩ (p31TargetMargin net W g q ios)

theorem p31MinMargin_def (net : IsacNetwork) (W : SdrTxBeamformer net)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (q : ℝ)
    (ios : IosAllocation net.numIos) :
    p31MinMargin net W g q ios =
      Finset.univ.inf' ⟨⟨0, net.targets_pos⟩, Finset.mem_univ _⟩
        (p31TargetMargin net W g q ios) := by rfl

theorem p31MinMargin_le (net : IsacNetwork) (W : SdrTxBeamformer net)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (q : ℝ)
    (ios : IosAllocation net.numIos) (i : Fin net.numTargets) :
    p31MinMargin net W g q ios ≤ p31TargetMargin net W g q ios i :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem le_p31MinMargin_iff (net : IsacNetwork) (W : SdrTxBeamformer net)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (q : ℝ)
    (ios : IosAllocation net.numIos) {r : ℝ} :
    r ≤ p31MinMargin net W g q ios ↔
      ∀ i : Fin net.numTargets, r ≤ p31TargetMargin net W g q ios i :=
  ⟨fun h i ↦ le_trans h (p31MinMargin_le net W g q ios i),
   fun h ↦ Finset.le_inf' _ _ fun i _ ↦ h i⟩

/-- Exact Dinkelbach algebraic identity for `(P3.1)` (Appendix A Step 2, Eq. 1018 analogue):
`q_{m,3.1}^{(i)} = SINR_i + (Re tr(A_{3,i} Θ̃_i) / c_i) * (SINR_i - q)`. -/
theorem p31TargetMargin_eq_sinr_add (net : IsacNetwork) (W : SdrTxBeamformer net)
    {g : Fin net.numTargets → (Fin net.numRx → ℂ)} (q : ℝ)
    (ios : IosAllocation net.numIos) {i : Fin net.numTargets} (hg : g i ≠ 0) :
    p31TargetMargin net W g q ios i =
      targetSINRSdr net ios W g i +
        (Complex.re (sensingLiftInterf net W g i *
            homogLift (iosThetaForTarget net ios i) 1).trace / sensingNoiseCoeff net g i) *
          (targetSINRSdr net ios W g i - q) := by
  set Θi := homogLift (iosThetaForTarget net ios i) 1
  set num := Complex.re (sensingLiftSig net W g i * Θi).trace
  set interf := Complex.re (sensingLiftInterf net W g i * Θi).trace
  set c := sensingNoiseCoeff net g i
  have hc_pos : 0 < c := sensingNoiseCoeff_pos net hg
  have hinterf_nn : 0 ≤ interf :=
    posSemidef_re_trace_mul_nonneg (sensingLiftInterf_posSemidef net W g i)
      (homogLift_posSemidef (iosThetaForTarget net ios i) 1)
  have hden_pos : 0 < interf + c := add_pos_of_nonneg_of_pos hinterf_nn hc_pos
  have hsinr : targetSINRSdr net ios W g i = num / (interf + c) :=
    targetSINRSdr_eq_trace_homogLift net ios W g i 1
  have hmargin : p31TargetMargin net W g q ios i = (num - q * interf) / c := by
    rw [p31TargetMargin_def, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub,
      Matrix.trace_smul, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul]
  rw [hmargin, hsinr]
  field_simp [hc_pos.ne', hden_pos.ne']
  ring

/-- Sign/threshold equivalence on a single target: `q ≤ q_{m,3.1}^{(i)} ↔ q ≤ SINR_i`. -/
theorem le_p31TargetMargin_iff_le_targetSINRSdr (net : IsacNetwork) (W : SdrTxBeamformer net)
    {g : Fin net.numTargets → (Fin net.numRx → ℂ)} (q : ℝ)
    (ios : IosAllocation net.numIos) {i : Fin net.numTargets} (hg : g i ≠ 0) :
    q ≤ p31TargetMargin net W g q ios i ↔ q ≤ targetSINRSdr net ios W g i := by
  set fac := Complex.re (sensingLiftInterf net W g i *
    homogLift (iosThetaForTarget net ios i) 1).trace / sensingNoiseCoeff net g i
  have hfac_pos : 0 < 1 + fac := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg
    (posSemidef_re_trace_mul_nonneg (sensingLiftInterf_posSemidef net W g i)
      (homogLift_posSemidef _ 1)) (sensingNoiseCoeff_pos net hg).le)
  rw [p31TargetMargin_eq_sinr_add net W q ios hg]
  constructor <;> intro h
  · linarith [nonneg_of_mul_nonneg_right (by linarith :
      0 ≤ (1 + fac) * (targetSINRSdr net ios W g i - q)) hfac_pos]
  · have : 0 ≤ (1 + fac) * (targetSINRSdr net ios W g i - q) :=
      mul_nonneg hfac_pos.le (sub_nonneg.mpr h)
    linarith

/-- Min-SINR threshold equivalence for `(P3.1)`:
`q ≤ p31MinMargin net W g q ios ↔ q ≤ min_i SINR_i`. -/
theorem le_p31MinMargin_iff_le_minTargetSINRSdr (net : IsacNetwork) (W : SdrTxBeamformer net)
    {g : Fin net.numTargets → (Fin net.numRx → ℂ)} (hg : ∀ i, g i ≠ 0)
    (q : ℝ) (ios : IosAllocation net.numIos) :
    q ≤ p31MinMargin net W g q ios ↔ q ≤ minTargetSINRSdr net ios W g := by
  rw [le_p31MinMargin_iff, le_minTargetSINRSdr_iff]
  exact forall_congr' fun i ↦ le_p31TargetMargin_iff_le_targetSINRSdr net W q ios (hg i)

/-- **Appendix A Step (2)** (`bare_jrnl.tex:1034-1036`): maximizing the `(P3.1)` Dinkelbach margin
at reference `q_{m,2.1} = minTargetSINRSdr net ios₀ W g` over any feasible set `S` containing
`ios₀` gives `q_{m,2.1} ≤ q_{m,3.1}` (both for the `(P3.1)` margin and the achieved min SINR). -/
theorem prop1_step2_ios_monotone (net : IsacNetwork) (W : SdrTxBeamformer net)
    {g : Fin net.numTargets → (Fin net.numRx → ℂ)} (hg : ∀ i, g i ≠ 0)
    {S : Set (IosAllocation net.numIos)} {ios₀ ios₁ : IosAllocation net.numIos}
    (h0 : ios₀ ∈ S)
    (hmax : IsMaxOn (p31MinMargin net W g (minTargetSINRSdr net ios₀ W g)) S ios₁) :
    minTargetSINRSdr net ios₀ W g ≤ minTargetSINRSdr net ios₁ W g ∧
      minTargetSINRSdr net ios₀ W g ≤
        p31MinMargin net W g (minTargetSINRSdr net ios₀ W g) ios₁ := by
  set q21 := minTargetSINRSdr net ios₀ W g
  have h0_margin : q21 ≤ p31MinMargin net W g q21 ios₀ :=
    (le_p31MinMargin_iff_le_minTargetSINRSdr net W hg q21 ios₀).mpr le_rfl
  have h1_margin : q21 ≤ p31MinMargin net W g q21 ios₁ := h0_margin.trans (hmax h0)
  exact ⟨(le_p31MinMargin_iff_le_minTargetSINRSdr net W hg q21 ios₁).mp h1_margin, h1_margin⟩

private lemma problemP31WmmseFeasible_at_opt (net : IsacNetwork) (W : TxBeamformer net)
    {ios₀ : IosAllocation net.numIos} (hP3₀ : ProblemP3Feasible net W ios₀) :
    ProblemP31WmmseFeasible net W
      (fun k ↦ (mseMatrix net ios₀ W k (optMmseEqualizer net ios₀ W k))⁻¹)
      (fun k ↦ optMmseEqualizer net ios₀ W k) ios₀ := by
  refine ⟨hP3₀.1, fun k ↦ ?_⟩
  rw [← wmmseRateObj_eq_trace_homogLift_one]
  exact (prop3_rate_ge_iff_wmmse_at_opt net ios₀ W k).mp (hP3₀.2 k)

/-- **Section III.C / Appendix A Step (2) WMMSE-coupled monotonicity**: fixing `(V_k^*, G_k^*)` at
a `(P3)`-feasible `ios₀`, `ios₀` is feasible for the `(P3.1)` WMMSE constraint, and any maximizer
`ios₁` of `p31MinMargin` over `ProblemP31WmmseFeasible` remains `(P3)`-feasible and satisfies
`minTargetSINR net ios₀ W g ≤ minTargetSINR net ios₁ W g`. -/
theorem prop1_step2_ios_monotone_wmmse (net : IsacNetwork) (W : TxBeamformer net)
    {g : Fin net.numTargets → (Fin net.numRx → ℂ)} (hg : ∀ i, g i ≠ 0)
    {ios₀ ios₁ : IosAllocation net.numIos} (hP3₀ : ProblemP3Feasible net W ios₀)
    (hmax : IsMaxOn
      (p31MinMargin net W.toSdr g (minTargetSINR net ios₀ W g))
      { ios | ProblemP31WmmseFeasible net W
        (fun k ↦ (mseMatrix net ios₀ W k (optMmseEqualizer net ios₀ W k))⁻¹)
        (fun k ↦ optMmseEqualizer net ios₀ W k) ios }
      ios₁)
    (hP31₁ : ProblemP31WmmseFeasible net W
      (fun k ↦ (mseMatrix net ios₀ W k (optMmseEqualizer net ios₀ W k))⁻¹)
      (fun k ↦ optMmseEqualizer net ios₀ W k) ios₁) :
    ProblemP3Feasible net W ios₁ ∧
      minTargetSINR net ios₀ W g ≤ minTargetSINR net ios₁ W g := by
  simp only [minTargetSINR_eq_sdr] at hmax ⊢
  have hV : ∀ k, ((mseMatrix net ios₀ W k (optMmseEqualizer net ios₀ W k))⁻¹).PosDef :=
    fun k ↦ (mseMatrix_optMmseEqualizer_posDef net ios₀ W k).inv
  have h0_mem := problemP31WmmseFeasible_at_opt net W hP3₀
  exact ⟨problemP3Feasible_of_problemP31WmmseFeasible net W hV hP31₁,
    (prop1_step2_ios_monotone net W.toSdr hg h0_mem hmax).1⟩

end

end Papers.arxiv_2307_06605
