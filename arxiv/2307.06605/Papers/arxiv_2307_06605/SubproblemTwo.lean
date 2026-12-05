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

public import Papers.arxiv_2307_06605.SdrBeamforming
public import PaperLib.Optimization.NonlinearProgramming.Dinkelbach

/-!
# Sub-Problem 2: Dinkelbach Max-Min SINR, Log-Det SCA, and Rank Penalty

Formalization of Section III-B.2–4 (`bare_jrnl.tex:707-754`) and Appendix A Step (1)
(`bare_jrnl.tex:992-1033`) of Zhang et al., *Intelligent Omni Surfaces assisted Integrated Multi
Target Sensing and Multi User MIMO Communications* (`arXiv:2307.06605v1`), building on
`Papers.arxiv_2307_06605.SdrBeamforming` under standard Lean axioms.

## Main declarations

* **Dinkelbach max-min SINR, Problem (P2.2), and Proposition 1**: `targetSignalPower`,
  `targetInterfPower`, `targetNoisePower`, `targetNoisePower_eq_re_trace`,
  `re_trace_tildeS_mul_totalCov_eq`, `p22_trace_margin_eq`, `p22TargetMargin`, `p22MinMargin`,
  `p22TargetMargin_mul_targetNoisePower_eq_dinkelbachObj`, `sub_nonneg_p22TargetMargin_iff`,
  `ProblemP22Feasible`, `ProblemP22Feasible_iff`, `ProblemP22Feasible_iff_trace`,
  `le_targetSINRSdr_iff_dinkelbachObj_nonpos`, `p22TargetMargin_eq_targetSINR_add`,
  `p22MinMargin_self_eq`, `prop1_subproblem2_monotone`,
  `prop1_subproblem2_monotone_of_isMaxOn`, `prop1_of_p22_isMaxOn`.
* **Log-det SCA upper bound**: `interfLogDetUpperBound`, `interfLogDetUpperBound_eq_sub_trace`,
  `logDet_interf_le_taylor_ub`, `achievableRateSdr_ge_of_sca`.
* **Proposition 2 (eigenvalue-rank characterization)**: `smallestEigenvectors`,
  `smallestEigenvectors_conjTranspose_mul_self`, `smallestEigenvectors_conjTranspose_mul_mul`,
  `prop2_eigenvalue_le_iff_posSemidef`, `prop2_rank_le_iff_neg_posSemidef`,
  `commCov_rank_le_of_p23_zero`.

## Source correspondence

Corresponds to `bare_jrnl.tex:707-754` and `992-1033`:
* Eqs. (707)-(717), (995)-(1032): `targetNoisePower_eq_re_trace`, `p22_trace_margin_eq`,
  `p22TargetMargin`, `p22MinMargin`, `ProblemP22Feasible`, `ProblemP22Feasible_iff`,
  `ProblemP22Feasible_iff_trace`, `p22TargetMargin_mul_targetNoisePower_eq_dinkelbachObj`,
  `sub_nonneg_p22TargetMargin_iff`, `p22TargetMargin_eq_targetSINR_add`,
  `p22MinMargin_self_eq`, `prop1_subproblem2_monotone`, `prop1_of_p22_isMaxOn`.
* Eqs. (723)-(735): `interfLogDetUpperBound`, `logDet_interf_le_taylor_ub`,
  `achievableRateSdr_ge_of_sca`.
* Lines 737-753: `smallestEigenvectors`, `smallestEigenvectors_conjTranspose_mul_self`,
  `smallestEigenvectors_conjTranspose_mul_mul`, `prop2_eigenvalue_le_iff_posSemidef`,
  `prop2_rank_le_iff_neg_posSemidef`, `commCov_rank_le_of_p23_zero`.

## Source discrepancies

* `bare_jrnl.tex:712` repeats `(\ref{p2.1}c)` instead of `(\ref{p2.1}f)` (`rank(M̃_t) = 1`) in
  listing the constraints of Problem (P2.2); `ProblemP22Feasible` retains all constraints of
  Problem (P2.1) via `ProblemP21Feasible`.
* `bare_jrnl.tex:1021,1025` asserts strict inequalities `q_{m,2.1}^{(i)} > q_{m,2.2}^{(i)}` and
  Step (c) `>` in Eq. (1025), which fail when cross-target interference vanishes (for instance when
  only one target lies in a sector). `prop1_subproblem2_monotone` repairs Step (c) to `≥` and
  proves weak monotonicity unconditionally when `∀ i, g i ≠ 0`.
-/

public section

namespace Papers.arxiv_2307_06605

noncomputable section

open scoped ComplexOrder Matrix

/-! ### 2. Dinkelbach Max-Min SINR and Proposition 1 -/

/-- Target `i` useful echo power `α_i^2 Re(g_iᴴ S_i W̃ S_iᴴ g_i)` (Eq. 1008 / 1012). -/
def targetSignalPower (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (i : Fin net.numTargets) : ℝ :=
  net.rcsCoeff i ^ 2 * Complex.re (star (g i) ⬝ᵥ
    ((sensingChannel net ios i * W.totalCov * (sensingChannel net ios i)ᴴ) *ᵥ g i))

theorem targetSignalPower_def (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (i : Fin net.numTargets) :
    targetSignalPower net ios W g i = net.rcsCoeff i ^ 2 * Complex.re (star (g i) ⬝ᵥ
      ((sensingChannel net ios i * W.totalCov * (sensingChannel net ios i)ᴴ) *ᵥ g i)) := by
  rfl

/-- Target `i` same-sector clutter interference power
`∑_{o ∈ sameSectorTargets i} α_o^2 Re(g_iᴴ S_o W̃ S_oᴴ g_i)` (Eq. 1008 / 1012). -/
def targetInterfPower (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (i : Fin net.numTargets) : ℝ :=
  ∑ o ∈ net.sameSectorTargets i, net.rcsCoeff o ^ 2 * Complex.re (star (g i) ⬝ᵥ
    ((sensingChannel net ios o * W.totalCov * (sensingChannel net ios o)ᴴ) *ᵥ g i))

theorem targetInterfPower_def (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (i : Fin net.numTargets) :
    targetInterfPower net ios W g i = ∑ o ∈ net.sameSectorTargets i,
      net.rcsCoeff o ^ 2 * Complex.re (star (g i) ⬝ᵥ
        ((sensingChannel net ios o * W.totalCov * (sensingChannel net ios o)ᴴ) *ᵥ g i)) := by
  rfl

/-- Target `i` radar receiver noise term `c_i = σ_i^2 ∑_r ‖g_{i,r}‖^2` (Eq. 707 / 1012). -/
def targetNoisePower (net : IsacNetwork) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (i : Fin net.numTargets) : ℝ :=
  net.targetNoiseVar i * ∑ r : Fin net.numRx, ‖g i r‖ ^ 2

theorem targetNoisePower_def (net : IsacNetwork) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (i : Fin net.numTargets) :
    targetNoisePower net g i = net.targetNoiseVar i * ∑ r : Fin net.numRx, ‖g i r‖ ^ 2 := by
  rfl

theorem targetSignalPower_nonneg (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (i : Fin net.numTargets) : 0 ≤ targetSignalPower net ios W g i := by
  refine mul_nonneg (sq_nonneg _) ?_
  have hpsd := W.totalCov_posSemidef.mul_mul_conjTranspose_same (sensingChannel net ios i)
  simpa [RCLike.re_eq_complex_re] using hpsd.re_dotProduct_nonneg (g i)

theorem targetInterfPower_nonneg (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (i : Fin net.numTargets) : 0 ≤ targetInterfPower net ios W g i := by
  refine Finset.sum_nonneg fun o _ ↦ mul_nonneg (sq_nonneg _) ?_
  have hpsd := W.totalCov_posSemidef.mul_mul_conjTranspose_same (sensingChannel net ios o)
  simpa [RCLike.re_eq_complex_re] using hpsd.re_dotProduct_nonneg (g i)

theorem targetNoisePower_nonneg (net : IsacNetwork)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (i : Fin net.numTargets) :
    0 ≤ targetNoisePower net g i :=
  mul_nonneg (net.targetNoiseVar_pos i).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem targetNoisePower_pos (net : IsacNetwork)
    {g : Fin net.numTargets → (Fin net.numRx → ℂ)} {i : Fin net.numTargets} (hg : g i ≠ 0) :
    0 < targetNoisePower net g i := by
  obtain ⟨r0, hr0⟩ := Function.ne_iff.mp hg
  exact mul_pos (net.targetNoiseVar_pos i) (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨r0, Finset.mem_univ r0, sq_pos_of_pos (norm_pos_iff.mpr hr0)⟩)

private lemma trace_vecMulVec_mul {n : ℕ} (v : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.vecMulVec v (star v) * M).trace = star v ⬝ᵥ (M *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, dotProduct, Matrix.mulVec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Trace form of target `i` radar receiver noise term `c_i = σ_i^2 Re tr(g_i g_i^H I_{N_r})`
(Eq. 707). -/
theorem targetNoisePower_eq_re_trace (net : IsacNetwork)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (i : Fin net.numTargets) :
    targetNoisePower net g i =
      net.targetNoiseVar i * Complex.re ((Matrix.vecMulVec (g i) (star (g i)) * 1).trace) := by
  rw [targetNoisePower_def, trace_vecMulVec_mul, Matrix.one_mulVec]
  congr 1
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Cyclic trace equivalence between `α_o^2 Re(g_iᴴ S_o W̃ S_oᴴ g_i)` and the matrix trace
`Re tr(α_o^2 S_oᴴ g_i g_iᴴ S_o W̃)` used in Eqs. (702), (711), and (1012). -/
theorem re_trace_tildeS_mul_totalCov_eq (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (i o : Fin net.numTargets) :
    Complex.re (((net.rcsCoeff o ^ 2 : ℝ) •
        ((sensingChannel net ios o)ᴴ * Matrix.vecMulVec (g i) (star (g i)) *
          sensingChannel net ios o) * W.totalCov).trace) =
      net.rcsCoeff o ^ 2 * Complex.re (star (g i) ⬝ᵥ
        ((sensingChannel net ios o * W.totalCov * (sensingChannel net ios o)ᴴ) *ᵥ g i)) := by
  have hcyc :
      (((sensingChannel net ios o)ᴴ * Matrix.vecMulVec (g i) (star (g i)) *
          sensingChannel net ios o) * W.totalCov).trace =
        (Matrix.vecMulVec (g i) (star (g i)) *
          (sensingChannel net ios o * W.totalCov * (sensingChannel net ios o)ᴴ)).trace := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, hcyc,
    trace_vecMulVec_mul]

/-- Matrix-trace identity for the Dinkelbach margin in Problems (P2.1) and (P2.2)
(Eqs. 702, 711, 1012):
`Re tr((S̃_{i,i} - qPrev ∑_o S̃_{i,o}) W_tot) = targetSignalPower - qPrev * targetInterfPower`. -/
theorem p22_trace_margin_eq (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (qPrev : ℝ) (i : Fin net.numTargets) :
    let tildeS : Fin net.numTargets → Matrix (Fin net.numTx) (Fin net.numTx) ℂ :=
      fun t ↦ (net.rcsCoeff t ^ 2 : ℝ) •
        ((sensingChannel net ios t)ᴴ * Matrix.vecMulVec (g i) (star (g i)) *
          sensingChannel net ios t)
    Complex.re (((tildeS i - qPrev • ∑ o ∈ net.sameSectorTargets i, tildeS o) *
        W.totalCov).trace) =
      targetSignalPower net ios W g i - qPrev * targetInterfPower net ios W g i := by
  intro tildeS
  have hsig : Complex.re (tildeS i * W.totalCov).trace = targetSignalPower net ios W g i := by
    rw [targetSignalPower_def]
    exact re_trace_tildeS_mul_totalCov_eq net ios W g i i
  have hinterf : ∑ o ∈ net.sameSectorTargets i, Complex.re (tildeS o * W.totalCov).trace =
      targetInterfPower net ios W g i := by
    rw [targetInterfPower_def]
    exact Finset.sum_congr rfl fun o _ ↦ re_trace_tildeS_mul_totalCov_eq net ios W g i o
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, hsig]
  congr 1
  rw [Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum,
    Complex.real_smul, Complex.re_ofReal_mul, Complex.re_sum, hinterf]

/-- Dinkelbach target margin `q_{m,2.2}^{(i)}` for target `i` (Eq. 1012). -/
def p22TargetMargin (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (qPrev : ℝ) (i : Fin net.numTargets) : ℝ :=
  (targetSignalPower net ios W g i - qPrev * targetInterfPower net ios W g i) /
    targetNoisePower net g i

theorem p22TargetMargin_def (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (qPrev : ℝ) (i : Fin net.numTargets) :
    p22TargetMargin net ios W g qPrev i =
      (net.rcsCoeff i ^ 2 * Complex.re (star (g i) ⬝ᵥ
          ((sensingChannel net ios i * W.totalCov * (sensingChannel net ios i)ᴴ) *ᵥ g i)) -
        qPrev * (∑ o ∈ net.sameSectorTargets i, net.rcsCoeff o ^ 2 * Complex.re (star (g i) ⬝ᵥ
          ((sensingChannel net ios o * W.totalCov * (sensingChannel net ios o)ᴴ) *ᵥ g i)))) /
      (net.targetNoiseVar i * ∑ r : Fin net.numRx, ‖g i r‖ ^ 2) := by rfl

/-- Minimum Dinkelbach target margin `q_{m,2.2} = min_i q_{m,2.2}^{(i)}` across all targets. -/
def p22MinMargin (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (qPrev : ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, net.targets_pos⟩, Finset.mem_univ _⟩ (p22TargetMargin net ios W g qPrev)

theorem p22MinMargin_def (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (qPrev : ℝ) :
    p22MinMargin net ios W g qPrev = Finset.univ.inf'
      ⟨⟨0, net.targets_pos⟩, Finset.mem_univ _⟩ (p22TargetMargin net ios W g qPrev) := by rfl

theorem p22MinMargin_le (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (qPrev : ℝ) (i : Fin net.numTargets) :
    p22MinMargin net ios W g qPrev ≤ p22TargetMargin net ios W g qPrev i :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem le_p22MinMargin_iff (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (qPrev q : ℝ) :
    q ≤ p22MinMargin net ios W g qPrev ↔
      ∀ i : Fin net.numTargets, q ≤ p22TargetMargin net ios W g qPrev i :=
  ⟨fun h i ↦ h.trans (p22MinMargin_le net ios W g qPrev i), fun h ↦
    Finset.le_inf' ⟨⟨0, net.targets_pos⟩, Finset.mem_univ _⟩
      (p22TargetMargin net ios W g qPrev) fun i _ ↦ h i⟩

/-- Exact link between `p22TargetMargin * c_i` and `Optimization.dinkelbachObj` (applied to
`(-num, interf)` at parameter `-qPrev`). -/
theorem p22TargetMargin_mul_targetNoisePower_eq_dinkelbachObj (net : IsacNetwork)
    (ios : IosAllocation net.numIos) (W : SdrTxBeamformer net)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (qPrev : ℝ) (i : Fin net.numTargets) :
    p22TargetMargin net ios W g qPrev i * targetNoisePower net g i =
      -Optimization.dinkelbachObj (fun W' ↦ -targetSignalPower net ios W' g i)
        (fun W' ↦ targetInterfPower net ios W' g i) (-qPrev) W := by
  by_cases hg : g i = 0
  · simp [p22TargetMargin, targetSignalPower, targetInterfPower, targetNoisePower, hg]
  · rw [p22TargetMargin, div_mul_cancel₀ _ (targetNoisePower_pos net hg).ne',
      Optimization.dinkelbachObj_apply]
    ring

/-- Epigraph equivalence matching constraint (711) of Problem (P2.2):
`0 ≤ p22TargetMargin ... - q ↔ q * c_i ≤ num - qPrev * interf` when `g i ≠ 0`. -/
theorem sub_nonneg_p22TargetMargin_iff (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) {g : Fin net.numTargets → (Fin net.numRx → ℂ)}
    (qPrev q : ℝ) {i : Fin net.numTargets} (hg : g i ≠ 0) :
    0 ≤ p22TargetMargin net ios W g qPrev i - q ↔
      q * targetNoisePower net g i ≤
        targetSignalPower net ios W g i - qPrev * targetInterfPower net ios W g i := by
  rw [sub_nonneg, p22TargetMargin, le_div_iff₀ (targetNoisePower_pos net hg)]

/-- Feasibility predicate for the Dinkelbach SDR Problem (P2.2) (Eqs. 708-714). -/
def ProblemP22Feasible (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (qPrev q : ℝ) : Prop :=
  ProblemP21Feasible net ios W ∧
    ∀ i : Fin net.numTargets, q * targetNoisePower net g i ≤
      targetSignalPower net ios W g i - qPrev * targetInterfPower net ios W g i

theorem ProblemP22Feasible_def (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (qPrev q : ℝ) :
    ProblemP22Feasible net ios W g qPrev q = (ProblemP21Feasible net ios W ∧
      ∀ i : Fin net.numTargets, q * targetNoisePower net g i ≤
        targetSignalPower net ios W g i - qPrev * targetInterfPower net ios W g i) := by
  rfl

theorem ProblemP22Feasible_iff (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) {g : Fin net.numTargets → (Fin net.numRx → ℂ)}
    (hg : ∀ i, g i ≠ 0) (qPrev q : ℝ) :
    ProblemP22Feasible net ios W g qPrev q ↔
      ProblemP21Feasible net ios W ∧ q ≤ p22MinMargin net ios W g qPrev := by
  rw [ProblemP22Feasible_def, le_p22MinMargin_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [← sub_nonneg_p22TargetMargin_iff net ios W qPrev q (hg i), sub_nonneg]

/-- Trace-form characterization of Problem (P2.2) feasibility (`bare_jrnl.tex:708-714`),
expressing constraint (711) via `p22_trace_margin_eq` and `targetNoisePower_eq_re_trace`. -/
theorem ProblemP22Feasible_iff_trace (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (qPrev q : ℝ) :
    ProblemP22Feasible net ios W g qPrev q ↔
      ProblemP21Feasible net ios W ∧
        ∀ i : Fin net.numTargets,
          let tildeS : Fin net.numTargets → Matrix (Fin net.numTx) (Fin net.numTx) ℂ :=
            fun t ↦ (net.rcsCoeff t ^ 2 : ℝ) •
              ((sensingChannel net ios t)ᴴ * Matrix.vecMulVec (g i) (star (g i)) *
                sensingChannel net ios t)
          q * (net.targetNoiseVar i *
              Complex.re ((Matrix.vecMulVec (g i) (star (g i)) * 1).trace)) ≤
            Complex.re (((tildeS i - qPrev • ∑ o ∈ net.sameSectorTargets i, tildeS o) *
              W.totalCov).trace) := by
  rw [ProblemP22Feasible_def]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [targetNoisePower_eq_re_trace net g i, ← p22_trace_margin_eq net ios W g qPrev i]

/-- Epigraph equivalence matching constraint (702) of Problem (P2.1):
`q ≤ targetSINRSdr net ios W g i ↔ q * c_i ≤ num - q * interf` when `g i ≠ 0`. -/
theorem le_targetSINRSdr_iff_margin (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) {g : Fin net.numTargets → (Fin net.numRx → ℂ)}
    (q : ℝ) {i : Fin net.numTargets} (hg : g i ≠ 0) :
    q ≤ targetSINRSdr net ios W g i ↔
      q * targetNoisePower net g i ≤
        targetSignalPower net ios W g i - q * targetInterfPower net ios W g i := by
  have hden : 0 < targetInterfPower net ios W g i + targetNoisePower net g i :=
    add_pos_of_nonneg_of_pos (targetInterfPower_nonneg net ios W g i) (targetNoisePower_pos net hg)
  rw [targetSINRSdr_eq_sum]
  change q ≤ targetSignalPower net ios W g i /
      (targetInterfPower net ios W g i + targetNoisePower net g i) ↔ _
  rw [le_div_iff₀ hden, mul_add, le_sub_iff_add_le']

/-- Dinkelbach feasibility equivalence for target `i` SINR: `q ≤ targetSINRSdr net ios W g i` iff
`Optimization.dinkelbachObj (-num) (interf + c_i) (-q) W ≤ 0`. -/
theorem le_targetSINRSdr_iff_dinkelbachObj_nonpos (net : IsacNetwork)
    (ios : IosAllocation net.numIos) (W : SdrTxBeamformer net)
    {g : Fin net.numTargets → (Fin net.numRx → ℂ)} (q : ℝ) {i : Fin net.numTargets}
    (hg : g i ≠ 0) :
    q ≤ targetSINRSdr net ios W g i ↔
      Optimization.dinkelbachObj (fun W' ↦ -targetSignalPower net ios W' g i)
        (fun W' ↦ targetInterfPower net ios W' g i + targetNoisePower net g i) (-q) W ≤ 0 := by
  have hden : 0 < targetInterfPower net ios W g i + targetNoisePower net g i :=
    add_pos_of_nonneg_of_pos (targetInterfPower_nonneg net ios W g i) (targetNoisePower_pos net hg)
  have hopt := Optimization.dinkelbachObj_nonpos_iff
    (f := fun W' ↦ -targetSignalPower net ios W' g i)
    (g := fun W' ↦ targetInterfPower net ios W' g i + targetNoisePower net g i) (r := -q) hden
  rw [hopt, targetSINRSdr_eq_sum]
  change q ≤ targetSignalPower net ios W g i /
      (targetInterfPower net ios W g i + targetNoisePower net g i) ↔ _
  rw [neg_div, neg_le_neg_iff]

/-- Appendix A key identity (Eqs. 1017-1018): for `g i ≠ 0`,
`q_{m,2.2}^{(i)} = SINR_i + (interf_i / c_i) * (SINR_i - q_{m,1})`, with `0 ≤ interf_i / c_i`. -/
theorem p22TargetMargin_eq_targetSINR_add (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) {g : Fin net.numTargets → (Fin net.numRx → ℂ)}
    (qPrev : ℝ) {i : Fin net.numTargets} (hg : g i ≠ 0) :
    p22TargetMargin net ios W g qPrev i =
      targetSINRSdr net ios W g i +
        (targetInterfPower net ios W g i / targetNoisePower net g i) *
          (targetSINRSdr net ios W g i - qPrev) := by
  have hc : 0 < targetNoisePower net g i := targetNoisePower_pos net hg
  have hden : 0 < targetInterfPower net ios W g i + targetNoisePower net g i :=
    add_pos_of_nonneg_of_pos (targetInterfPower_nonneg net ios W g i) hc
  have hsinr : targetSINRSdr net ios W g i = targetSignalPower net ios W g i /
      (targetInterfPower net ios W g i + targetNoisePower net g i) :=
    targetSINRSdr_eq_sum net ios W g i
  rw [p22TargetMargin, hsinr]
  field_simp [hc.ne', hden.ne']
  ring

theorem targetInterfPower_div_targetNoisePower_nonneg (net : IsacNetwork)
    (ios : IosAllocation net.numIos) (W : SdrTxBeamformer net)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (i : Fin net.numTargets) :
    0 ≤ targetInterfPower net ios W g i / targetNoisePower net g i :=
  div_nonneg (targetInterfPower_nonneg net ios W g i) (targetNoisePower_nonneg net g i)

/-- Appendix A fixed-point identity (Eq. 999): when `qPrev = minTargetSINRSdr net ios WPrev g` and
every radar receive vector is nonzero, `p22MinMargin net ios WPrev g qPrev = qPrev`. -/
theorem p22MinMargin_self_eq (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (WPrev : SdrTxBeamformer net) {g : Fin net.numTargets → (Fin net.numRx → ℂ)}
    (hg : ∀ i, g i ≠ 0) {qPrev : ℝ} (hq : qPrev = minTargetSINRSdr net ios WPrev g) :
    p22MinMargin net ios WPrev g qPrev = qPrev := by
  have hge : qPrev ≤ p22MinMargin net ios WPrev g qPrev := by
    rw [le_p22MinMargin_iff]
    intro i
    rw [p22TargetMargin_eq_targetSINR_add net ios WPrev qPrev (hg i)]
    have hsinr_ge : qPrev ≤ targetSINRSdr net ios WPrev g i :=
      hq ▸ minTargetSINRSdr_le net ios WPrev g i
    have hcorr_nn : 0 ≤ (targetInterfPower net ios WPrev g i / targetNoisePower net g i) *
        (targetSINRSdr net ios WPrev g i - qPrev) :=
      mul_nonneg (targetInterfPower_div_targetNoisePower_nonneg net ios WPrev g i)
        (sub_nonneg.mpr hsinr_ge)
    linarith
  obtain ⟨i0, hi0⟩ := exists_argmin_targetSINRSdr net ios WPrev g
  have hle : p22MinMargin net ios WPrev g qPrev ≤ qPrev := by
    refine (p22MinMargin_le net ios WPrev g qPrev i0).trans_eq ?_
    rw [p22TargetMargin_eq_targetSINR_add net ios WPrev qPrev (hg i0), hi0, ← hq, sub_self,
      mul_zero, add_zero]
  exact le_antisymm hle hge

/-- **Proposition 1** (Appendix A Step (1), `bare_jrnl.tex:717,995-1032`, repaired with `≥` in
Step (c)): if `qPrev = minTargetSINRSdr net ios WPrev g` and `WNext` does not decrease
`p22MinMargin ... qPrev` relative to `WPrev`, then `qPrev ≤ minTargetSINRSdr net ios WNext g`. -/
theorem prop1_subproblem2_monotone (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (WPrev WNext : SdrTxBeamformer net) {g : Fin net.numTargets → (Fin net.numRx → ℂ)}
    (hg : ∀ i, g i ≠ 0) {qPrev : ℝ} (hq : qPrev = minTargetSINRSdr net ios WPrev g)
    (hopt : p22MinMargin net ios WPrev g qPrev ≤ p22MinMargin net ios WNext g qPrev) :
    qPrev ≤ minTargetSINRSdr net ios WNext g := by
  by_contra hlt
  push Not at hlt
  obtain ⟨i', hi'⟩ := exists_argmin_targetSINRSdr net ios WNext g
  have hsinr_lt : targetSINRSdr net ios WNext g i' < qPrev := hi'.symm ▸ hlt
  have hmargin_le :
      p22TargetMargin net ios WNext g qPrev i' ≤ targetSINRSdr net ios WNext g i' := by
    rw [p22TargetMargin_eq_targetSINR_add net ios WNext qPrev (hg i')]
    have hcorr_np : (targetInterfPower net ios WNext g i' / targetNoisePower net g i') *
        (targetSINRSdr net ios WNext g i' - qPrev) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (targetInterfPower_div_targetNoisePower_nonneg net ios WNext g i')
        (sub_nonpos.mpr hsinr_lt.le)
    linarith
  have hmin_lt : p22MinMargin net ios WNext g qPrev < qPrev :=
    ((p22MinMargin_le net ios WNext g qPrev i').trans hmargin_le).trans_lt hsinr_lt
  rw [p22MinMargin_self_eq net ios WPrev hg hq] at hopt
  linarith

/-- **Proposition 1** optimality wrapper: whenever `WNext` maximizes `p22MinMargin ... qPrev`
over any feasible set `K` containing `WPrev`, `qPrev ≤ minTargetSINRSdr net ios WNext g`. -/
theorem prop1_subproblem2_monotone_of_isMaxOn (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (K : Set (SdrTxBeamformer net)) (WPrev WNext : SdrTxBeamformer net)
    {g : Fin net.numTargets → (Fin net.numRx → ℂ)} (hg : ∀ i, g i ≠ 0)
    {qPrev : ℝ} (hq : qPrev = minTargetSINRSdr net ios WPrev g) (hPrev : WPrev ∈ K)
    (hNext : IsMaxOn (fun W ↦ p22MinMargin net ios W g qPrev) K WNext) :
    qPrev ≤ minTargetSINRSdr net ios WNext g :=
  prop1_subproblem2_monotone net ios WPrev WNext hg hq (hNext hPrev)

/-- **Proposition 1** directly for Problem (P2.2) maximizers (`bare_jrnl.tex:717`): if `WPrev` is
feasible for (P2.1) and `(WNext, qNext)` is a feasible maximizer of `q` in Problem (P2.2) around
`qPrev = minTargetSINRSdr net ios WPrev g`, then `qPrev ≤ minTargetSINRSdr net ios WNext g`. -/
theorem prop1_of_p22_isMaxOn (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (WPrev WNext : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (hg : ∀ i, g i ≠ 0) (hPrev : ProblemP21Feasible net ios WPrev) (qNext : ℝ)
    (hNext : ProblemP22Feasible net ios WNext g (minTargetSINRSdr net ios WPrev g) qNext)
    (hmax : IsMaxOn (fun p : SdrTxBeamformer net × ℝ ↦ p.2)
      { p | ProblemP22Feasible net ios p.1 g (minTargetSINRSdr net ios WPrev g) p.2 }
      (WNext, qNext)) :
    minTargetSINRSdr net ios WPrev g ≤ minTargetSINRSdr net ios WNext g := by
  set qPrev := minTargetSINRSdr net ios WPrev g
  have hPrev22 : ProblemP22Feasible net ios WPrev g qPrev qPrev :=
    (ProblemP22Feasible_iff net ios WPrev hg qPrev qPrev).mpr
      ⟨hPrev, (p22MinMargin_self_eq net ios WPrev hg rfl).ge⟩
  have hq : qPrev ≤ qNext := isMaxOn_iff.mp hmax (WPrev, qPrev) hPrev22
  have hNext_le : qNext ≤ p22MinMargin net ios WNext g qPrev :=
    ((ProblemP22Feasible_iff net ios WNext hg qPrev qNext).mp hNext).2
  have hopt : p22MinMargin net ios WPrev g qPrev ≤ p22MinMargin net ios WNext g qPrev := by
    rw [p22MinMargin_self_eq net ios WPrev hg rfl]
    exact hq.trans hNext_le
  exact prop1_subproblem2_monotone net ios WPrev WNext hg rfl hopt

/-! ### 3. Log-Det SCA Upper Bound -/

/-- First-order Taylor upper bound `(log det J_k^{(m)})^{ub}` on `log det J_k` about reference SDR
beamformer `WRef` (Eqs. 728-730). -/
def interfLogDetUpperBound (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (WRef W : SdrTxBeamformer net) (k : Fin net.numUsers) : ℝ :=
  let JRef := interferenceNoiseCov net ios WRef k
  let J := interferenceNoiseCov net ios W k
  Real.log (Complex.re JRef.det) + Complex.re (JRef⁻¹ * (J - JRef)).trace

theorem interfLogDetUpperBound_def (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (WRef W : SdrTxBeamformer net) (k : Fin net.numUsers) :
    interfLogDetUpperBound net ios WRef W k =
      Real.log (Complex.re (interferenceNoiseCov net ios WRef k).det) +
        Complex.re ((interferenceNoiseCov net ios WRef k)⁻¹ *
          (interferenceNoiseCov net ios W k - interferenceNoiseCov net ios WRef k)).trace := by
  rfl

@[simp, grind =]
theorem interfLogDetUpperBound_self (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (WRef : SdrTxBeamformer net) (k : Fin net.numUsers) :
    interfLogDetUpperBound net ios WRef WRef k =
      Real.log (Complex.re (interferenceNoiseCov net ios WRef k).det) := by
  simp [interfLogDetUpperBound_def]

/-- Expanded trace-difference form of `interfLogDetUpperBound` matching Eqs. (728)-(730). -/
theorem interfLogDetUpperBound_eq_sub_trace (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (WRef W : SdrTxBeamformer net) (k : Fin net.numUsers) :
    interfLogDetUpperBound net ios WRef W k =
      Real.log (Complex.re (interferenceNoiseCov net ios WRef k).det) +
        Complex.re ((interferenceNoiseCov net ios WRef k)⁻¹ *
          ((∑ l ∈ Finset.univ.erase k,
              commChannel net ios k * W.commCov l * (commChannel net ios k)ᴴ) +
            ∑ t : Fin net.numTx,
              commChannel net ios k * W.sensingCov t * (commChannel net ios k)ᴴ)).trace -
        Complex.re ((interferenceNoiseCov net ios WRef k)⁻¹ *
          ((∑ l ∈ Finset.univ.erase k,
              commChannel net ios k * WRef.commCov l * (commChannel net ios k)ᴴ) +
            ∑ t : Fin net.numTx,
              commChannel net ios k * WRef.sensingCov t * (commChannel net ios k)ᴴ)).trace := by
  let H := commChannel net ios k
  let JRef := interferenceNoiseCov net ios WRef k
  let A := (∑ l ∈ Finset.univ.erase k, H * W.commCov l * Hᴴ) +
    ∑ t : Fin net.numTx, H * W.sensingCov t * Hᴴ
  let B := (∑ l ∈ Finset.univ.erase k, H * WRef.commCov l * Hᴴ) +
    ∑ t : Fin net.numTx, H * WRef.sensingCov t * Hᴴ
  have hdiff : interferenceNoiseCov net ios W k - interferenceNoiseCov net ios WRef k = A - B := by
    rw [interferenceNoiseCov_def, interferenceNoiseCov_def]
    simp only [A, B, H, add_assoc]
    exact add_sub_add_left_eq_sub _ _ _
  rw [interfLogDetUpperBound_def, hdiff]
  change Real.log (Complex.re JRef.det) + Complex.re (JRef⁻¹ * (A - B)).trace =
    Real.log (Complex.re JRef.det) + Complex.re (JRef⁻¹ * A).trace -
      Complex.re (JRef⁻¹ * B).trace
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  ring

/-- Global concave first-order upper bound `log det J_k ≤ (log det J_k^{(m)})^{ub}` (Eq. 728),
proved from nonnegativity of the Bregman log-determinant divergence. -/
theorem logDet_interf_le_taylor_ub (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (WRef W : SdrTxBeamformer net) (k : Fin net.numUsers) :
    Real.log (Complex.re (interferenceNoiseCov net ios W k).det) ≤
      interfLogDetUpperBound net ios WRef W k := by
  let J := interferenceNoiseCov net ios W k
  let JRef := interferenceNoiseCov net ios WRef k
  have hJ : J.PosDef := interferenceNoiseCov_posDef net ios W k
  have hJRef : JRef.PosDef := interferenceNoiseCov_posDef net ios WRef k
  have hnonneg : 0 ≤ Matrix.logDetDiv J JRef := hJ.logDetDiv_nonneg hJRef
  have hbreg := hJ.logDetDiv_eq_bregman_inner hJRef
  have hgrad : (-JRef⁻¹)ᴴ * (J - JRef) = -(JRef⁻¹ * (J - JRef)) := by
    rw [Matrix.conjTranspose_neg, hJRef.inv.isHermitian.eq, Matrix.neg_mul]
  have htr : RCLike.re ((-JRef⁻¹)ᴴ * (J - JRef)).trace =
      -Complex.re (JRef⁻¹ * (J - JRef)).trace := by
    rw [hgrad, Matrix.trace_neg, map_neg, RCLike.re_eq_complex_re]
  rw [htr] at hbreg
  simp only [RCLike.re_eq_complex_re] at hbreg
  rw [interfLogDetUpperBound_def]
  change Real.log (Complex.re J.det) ≤
    Real.log (Complex.re JRef.det) + Complex.re (JRef⁻¹ * (J - JRef)).trace
  linarith

/-- Convexified SCA rate constraint implies true SDR rate threshold satisfaction (Eq. 735). -/
theorem achievableRateSdr_ge_of_sca (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (WRef W : SdrTxBeamformer net) (k : Fin net.numUsers)
    (hsca : net.rateThreshold ≤
      Real.log (Complex.re (totalRxCov net ios W k).det) -
        interfLogDetUpperBound net ios WRef W k) :
    net.rateThreshold ≤ achievableRateSdr net ios W k := by
  rw [achievableRateSdr_def]
  linarith [logDet_interf_le_taylor_ub net ios WRef W k]

/-! ### 4. Proposition 2: Eigenvalue-Rank Characterization -/

/-- Matrix `V ∈ ℂ^{n × (n - r)}` whose columns are orthonormal eigenvectors corresponding to the
`n - r` smallest eigenvalues of the Hermitian matrix `X`, ordered as `eigenvaluesInc 0 .. n-r-1`. -/
def smallestEigenvectors {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsHermitian)
    (r : ℕ) (hr : r ≤ n) : Matrix (Fin n) (Fin (n - r)) ℂ :=
  Matrix.of fun a j ↦ (hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) a
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
      (⟨j.1, by rw [Fintype.card_fin]; have := Nat.sub_add_cancel hr; omega⟩ :
        Fin (Fintype.card (Fin n))).rev)

theorem smallestEigenvectors_def {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsHermitian)
    (r : ℕ) (hr : r ≤ n) :
    smallestEigenvectors hX r hr = Matrix.of fun a j ↦
      (hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) a
        ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
          (⟨j.1, by rw [Fintype.card_fin]; have := Nat.sub_add_cancel hr; omega⟩ :
            Fin (Fintype.card (Fin n))).rev) := by rfl

@[simp, grind =]
theorem smallestEigenvectors_apply {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsHermitian)
    (r : ℕ) (hr : r ≤ n) (a : Fin n) (j : Fin (n - r)) :
    smallestEigenvectors hX r hr a j = (hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) a
      ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
        (⟨j.1, by rw [Fintype.card_fin]; have := Nat.sub_add_cancel hr; omega⟩ :
          Fin (Fintype.card (Fin n))).rev) := by rfl

private lemma idxMap_injective {n r : ℕ} (hr : r ≤ n) :
    Function.Injective fun j : Fin (n - r) ↦
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
        (⟨j.1, by rw [Fintype.card_fin]; have := Nat.sub_add_cancel hr; omega⟩ :
          Fin (Fintype.card (Fin n))).rev := by
  intro j₁ j₂ hj
  have hrev := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).injective hj
  rw [Fin.rev_inj, Fin.ext_iff] at hrev
  exact Fin.ext hrev

/-- The columns of `smallestEigenvectors` are orthonormal: `Vᴴ * V = 1`. -/
theorem smallestEigenvectors_conjTranspose_mul_self {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X.IsHermitian) (r : ℕ) (hr : r ≤ n) :
    (smallestEigenvectors hX r hr)ᴴ * smallestEigenvectors hX r hr = 1 := by
  let idx : Fin (n - r) → Fin n := fun j ↦
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
      (⟨j.1, by rw [Fintype.card_fin]; have := Nat.sub_add_cancel hr; omega⟩ :
        Fin (Fintype.card (Fin n))).rev
  let U : Matrix (Fin n) (Fin n) ℂ := hX.eigenvectorUnitary
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hX.eigenvectorUnitary
  ext j₁ j₂
  have hsum :
      ((smallestEigenvectors hX r hr)ᴴ * smallestEigenvectors hX r hr) j₁ j₂ =
        (Uᴴ * U) (idx j₁) (idx j₂) := by
    simp only [Matrix.mul_apply, smallestEigenvectors_apply, Matrix.conjTranspose_apply, U, idx]
  rw [hsum, hUU, Matrix.one_apply, Matrix.one_apply]
  by_cases hj : j₁ = j₂
  · subst hj; simp
  · have hne : idx j₁ ≠ idx j₂ := fun heq ↦ hj (idxMap_injective hr heq)
    simp [hj, hne]

/-- Compressing `X` by `smallestEigenvectors` yields the diagonal matrix of the `n - r` smallest
eigenvalues `eigenvaluesInc 0 .. n - r - 1`. -/
theorem smallestEigenvectors_conjTranspose_mul_mul {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X.IsHermitian) (r : ℕ) (hr : r ≤ n) :
    (smallestEigenvectors hX r hr)ᴴ * X * smallestEigenvectors hX r hr =
      Matrix.diagonal (fun j : Fin (n - r) ↦
        (hX.eigenvaluesInc ⟨j.1, by simp only [Fintype.card_fin]; omega⟩ : ℂ)) := by
  let idx : Fin (n - r) → Fin n := fun j ↦
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
      (⟨j.1, by rw [Fintype.card_fin]; have := Nat.sub_add_cancel hr; omega⟩ :
        Fin (Fintype.card (Fin n))).rev
  let U : Matrix (Fin n) (Fin n) ℂ := hX.eigenvectorUnitary
  have hdiag : Uᴴ * X * U = Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues) := by
    have hd := hX.conjStarAlgAut_star_eigenvectorUnitary
    rwa [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at hd
  ext j₁ j₂
  have hentry :
      ((smallestEigenvectors hX r hr)ᴴ * X * smallestEigenvectors hX r hr) j₁ j₂ =
        (Uᴴ * X * U) (idx j₁) (idx j₂) := by
    simp only [Matrix.mul_apply, smallestEigenvectors_apply, Matrix.conjTranspose_apply,
      U, idx, Finset.sum_mul]
  rw [hentry, hdiag, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [↓reduceIte, Function.comp_apply]
    have heig : hX.eigenvalues (idx j₁) =
        hX.eigenvaluesInc ⟨j₁.1, by simp only [Fintype.card_fin]; omega⟩ := by
      dsimp only [idx]
      rw [hX.eigenvalues_apply_equivOfCardEq, Matrix.IsHermitian.eigenvaluesInc_def]
    rw [heig]; simp
  · have hne : idx j₁ ≠ idx j₂ := fun heq ↦ hj (idxMap_injective hr heq)
    simp [hj, hne]

/-- **Proposition 2** (`bare_jrnl.tex:739-742`): for any Hermitian `X ∈ ℂ^{n × n}`, `r < n`,
threshold `e : ℝ`, and eigenvector matrix `V ∈ ℂ^{n × (n - r)}` satisfying
`Vᴴ * X * V = diag(λ₀↑(X), ..., λ_{n-r-1}↑(X))`, the `(r + 1)`-th largest eigenvalue
`λ_{n - r - 1}↑(X)` satisfies `λ_{n - r - 1}↑(X) ≤ e` iff `e I_{n-r} - Vᴴ X V ≽ 0`. -/
theorem prop2_eigenvalue_le_iff_posSemidef {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X.IsHermitian) {r : ℕ} (hr : r < n) (e : ℝ)
    {V : Matrix (Fin n) (Fin (n - r)) ℂ}
    (hV : Vᴴ * X * V = Matrix.diagonal (fun j : Fin (n - r) ↦
      (hX.eigenvaluesInc ⟨j.1, by simp only [Fintype.card_fin]; omega⟩ : ℂ))) :
    hX.eigenvaluesInc ⟨n - r - 1, by simp only [Fintype.card_fin]; omega⟩ ≤ e ↔
      ((e : ℂ) • (1 : Matrix (Fin (n - r)) (Fin (n - r)) ℂ) - Vᴴ * X * V).PosSemidef := by
  have hmat :
      (e : ℂ) • (1 : Matrix (Fin (n - r)) (Fin (n - r)) ℂ) - Vᴴ * X * V =
        Matrix.diagonal (fun j : Fin (n - r) ↦
          ((e - hX.eigenvaluesInc ⟨j.1, by simp only [Fintype.card_fin]; omega⟩ : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hV, Complex.ofReal_sub]
    · simp [hV, hij]
  rw [hmat, Matrix.posSemidef_diagonal_iff]
  simp only [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im, and_true, sub_nonneg]
  exact ⟨fun h j ↦ (hX.eigenvaluesInc_mono (by simp only [Fin.le_def]; omega)).trans h,
    fun h ↦ h ⟨n - r - 1, by omega⟩⟩

/-- **Proposition 2 rank corollary** (Eq. 744): for `X ≽ 0` and `r ≤ n`,
`X.rank ≤ r ↔ -(Vᴴ * X * V) ≽ 0` where `V = smallestEigenvectors hX.isHermitian r hr`. -/
theorem prop2_rank_le_iff_neg_posSemidef {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X.PosSemidef) {r : ℕ} (hr : r ≤ n) :
    X.rank ≤ r ↔
      (-((smallestEigenvectors hX.isHermitian r hr)ᴴ * X *
        smallestEigenvectors hX.isHermitian r hr)).PosSemidef := by
  rcases eq_or_lt_of_le hr with hr_eq | hr_lt
  · have hsub : n - r = 0 := by omega
    have hzero : -((smallestEigenvectors hX.isHermitian r hr)ᴴ * X *
        smallestEigenvectors hX.isHermitian r hr) = 0 := by
      ext i; exact Fin.elim0 (hsub ▸ i)
    rw [hzero]
    exact iff_of_true (hr_eq ▸ Matrix.rank_le_width X) Matrix.PosSemidef.zero
  · have hiff := prop2_eigenvalue_le_iff_posSemidef hX.isHermitian hr_lt 0
      (smallestEigenvectors_conjTranspose_mul_mul hX.isHermitian r hr)
    simp only [Complex.ofReal_zero, zero_smul, zero_sub] at hiff
    rw [← hiff, hX.rank_le_iff_eigenvalues₀_eq_zero r]
    have hrev :
        (⟨n - r - 1, by simp only [Fintype.card_fin]; omega⟩ :
            Fin (Fintype.card (Fin n))).rev =
          ⟨r, by simp only [Fintype.card_fin]; exact hr_lt⟩ := by
      ext; simp only [Fin.val_rev, Fintype.card_fin]; omega
    rw [Matrix.IsHermitian.eigenvaluesInc_def, hrev]
    refine ⟨fun h ↦ (h ⟨r, by simp only [Fintype.card_fin]; exact hr_lt⟩ le_rfl).le,
      fun hle i hi ↦ ?_⟩
    have hanti := hX.isHermitian.eigenvalues₀_antitone (a := ⟨r, by
      simp only [Fintype.card_fin]; exact hr_lt⟩) (b := i) (by simp only [Fin.le_def]; exact hi)
    exact le_antisymm (hanti.trans hle) (hX.eigenvalues₀_nonneg i)

/-- Exact Problem (P2.3) rank recovery at `e_k = 0`: when constraint (748) holds with `e_k = 0`
at the `smallestEigenvectors` of `W.commCov k`, the SDR rank constraint `(W.commCov k).rank ≤ D_k`
is satisfied. -/
theorem commCov_rank_le_of_p23_zero {net : IsacNetwork} (W : SdrTxBeamformer net)
    (k : Fin net.numUsers)
    (hpsd : (-((smallestEigenvectors (W.commCov_psd k).isHermitian
      (net.streams k) (net.streams_le_tx k))ᴴ * W.commCov k *
      smallestEigenvectors (W.commCov_psd k).isHermitian
        (net.streams k) (net.streams_le_tx k))).PosSemidef) :
    (W.commCov k).rank ≤ net.streams k :=
  (prop2_rank_le_iff_neg_posSemidef (W.commCov_psd k) (net.streams_le_tx k)).mpr hpsd

end

end Papers.arxiv_2307_06605
