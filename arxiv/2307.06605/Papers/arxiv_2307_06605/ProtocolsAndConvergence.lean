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

public import Papers.arxiv_2307_06605.AlgorithmConvergence

/-!
# Mode Switching and Time Switching Protocols for IOS-ISAC

Formalization of Section III.E Mode Switching (MS) (`bare_jrnl.tex:864-879`) and Section III.F
Time Switching (TS) WMMSE and DC formulation (`bare_jrnl.tex:880-910`, via `mul_eq_dc_sq_sub`)
of Zhang et al., *Intelligent Omni Surfaces assisted Integrated Multi Target Sensing and Multi User
MIMO Communications* (`arXiv:2307.06605v1`), building on
`Papers.arxiv_2307_06605.AlgorithmConvergence` under standard Lean axioms.

## Main declarations

* **Mode Switching (MS)**: `msFeasible_card_partition`, `msBinaryGap`, `msBinaryGap_def`,
  `msBinaryGap_nonpos_of_mem_Icc`, `msBinaryGap_eq_zero_iff_of_mem_Icc`, `msTaylorLower`,
  `msTaylorLower_def`, `msTaylorLower_le_msBinaryGap`, `msTaylorLower_self_eq_msBinaryGap`,
  `msTaylorLower_nonpos_of_mem_Icc`, `msPenaltySum`, `msPenaltySum_def`, `p4ObjRepaired`,
  `p4ObjRepaired_def`, `p4ObjPaper`, `p4ObjPaper_def`, `ProblemP4Feasible`,
  `ProblemP4Feasible_def`, `p4ObjRepaired_le_q`, `p4ObjRepaired_eq_q_iff`,
  `p4ObjRepaired_at_ms`, `ms_p4_monotone`, `p4ObjPaper_ge_q`, `p4ObjPaper_strict_gt_witness`.
* **Time Switching (TS)**: `TimeSwitchSchedule.toIosAllocation`, `ThetaR_toIosAllocation`,
  `ThetaT_toIosAllocation`, `tsTimeWeightUser`, `tsTimeWeightUser_nonneg`, `tsTimeWeightTarget`,
  `tsAchievableRate`, `tsTargetSINRSdr`, `tsTargetSINRSdr_eq_div`, `tsTargetSINR`,
  `tsMinTargetSINRSdr`, `tsMinTargetSINR`, `tsMinTargetSINR_eq_sdr`,
  `le_tsMinTargetSINRSdr_iff`, `tsWmmseConstraintRepaired`, `tsWmmseConstraintPaper`,
  `ts_wmmse_soundness`, `prop3_ts_rate_ge_iff_wmmse`, `tsDcLowerBound`, `tsDcLowerBoundPaper`,
  `mul_eq_dc_sq_sub`, `mul_sub_tsDcLowerBound`, `tsDcLowerBound_le_mul`, `tsDcLowerBound_self`,
  `ProblemP5Feasible`, `ts_sinr_ge_of_repaired_dc`, `ts_p5_monotone`, `ts_p5_monotone_of_isMaxOn`.
* **Source discrepancy counterexamples**: `tsDcLowerBoundPaper_unsound`,
  `tsWmmseConstraintPaper_unsound`, `tsPaperEq894_unsound`.

## Source correspondence

Corresponds to `bare_jrnl.tex`:
* Eq. (551): `msFeasible_card_partition`.
* Section III.E (`864-879`): `msBinaryGap`, `msTaylorLower`, `msTaylorLower_self_eq_msBinaryGap`,
  `p4ObjRepaired`, `ProblemP4Feasible`, `p4ObjRepaired_eq_q_iff`, `ms_p4_monotone`,
  `p4ObjPaper_ge_q`, `p4ObjPaper_strict_gt_witness`.
* Section III.F (`880-910`): `TimeSwitchSchedule.toIosAllocation`, `tsAchievableRate`,
  `tsTargetSINR`, `tsWmmseConstraintRepaired`, `prop3_ts_rate_ge_iff_wmmse`, `tsDcLowerBound`,
  `mul_eq_dc_sq_sub`, `tsDcLowerBound_le_mul`, `ProblemP5Feasible`, `ts_sinr_ge_of_repaired_dc`,
  `ts_p5_monotone`.

## Source discrepancies

* `bare_jrnl.tex:876`: subtracts `∑ (γ_{n,R} + γ_{n,T}) ≤ 0` when maximizing Problem (P4)
  (`p4ObjPaper_ge_q`, `p4ObjPaper_strict_gt_witness`), rewarding non-binary allocations;
  `p4ObjRepaired` adds the penalty term so `p4ObjRepaired ≤ q` with equality iff `MSFeasible`
  at the reference point (`p4ObjRepaired_eq_q_iff`, `ms_p4_monotone`).
* `bare_jrnl.tex:893`: scales only `-log det(V_k)` by `λ_{S_K(k)}`
  (`tsWmmseConstraintPaper_unsound`); `tsWmmseConstraintRepaired` scales the full WMMSE objective.
* `bare_jrnl.tex:894`: factors `λ_{S_O(i)}` outside `A_{2,i} - q_{m,2.1} A_{3,i}` contrary to
  Eq. (887) (`tsPaperEq894_unsound`); `ProblemP5Feasible` applies `λ_{S_O(i)}` only to `A_{2,i}`.
* `bare_jrnl.tex:904`: uses `aRef` inside `-(aRef - b)^2 / 4` (`tsDcLowerBoundPaper_unsound`);
  `tsDcLowerBound` uses `-(a - b)^2 / 4`.
-/

public section
namespace Papers.arxiv_2307_06605
noncomputable section

open PaperLib
open scoped ComplexOrder Matrix

/-! ### 1. Section III.E: Mode Switching (MS) Protocol and Problem (P4) -/

/-- Mode-switching element partition `N_R + N_T = N` (`bare_jrnl.tex:551`): for any
`MSFeasible` allocation, the reflective (`α_{n,R} = 1`) and transmissive (`α_{n,T} = 1`)
index sets partition all `N` IOS elements. -/
theorem msFeasible_card_partition {N : ℕ} {ios : IosAllocation N} (hMS : MSFeasible ios) :
    (Finset.univ.filter fun n : Fin N ↦ ios.alphaR n = 1).card +
      (Finset.univ.filter fun n : Fin N ↦ ios.alphaT n = 1).card = N := by
  have hES := ((MSFeasible_iff ios).mp hMS).1
  have hbin := ((MSFeasible_iff ios).mp hMS).2
  have heq : (Finset.univ.filter fun n : Fin N ↦ ios.alphaT n = 1) =
      (Finset.univ.filter fun n : Fin N ↦ ¬ ios.alphaR n = 1) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hsum := hES.alphaR_add_alphaT n
    rcases (hbin n).1 with hR | hR <;> rcases (hbin n).2 with hT | hT
    · linarith
    · exact ⟨fun _ h' ↦ by linarith, fun _ ↦ hT⟩
    · exact ⟨fun h ↦ by linarith, fun h ↦ absurd hR h⟩
    · linarith
  rw [heq, Finset.card_filter_add_card_filter_not, Finset.card_fin]

/-- Binary penalty function `a^2 - a` enforcing `a ∈ {0, 1}` (Eq. 867). -/
def msBinaryGap (a : ℝ) : ℝ := a ^ 2 - a
theorem msBinaryGap_def (a : ℝ) : msBinaryGap a = a ^ 2 - a := by rfl

/-- On `[0, 1]`, `msBinaryGap a = a^2 - a` is nonpositive. -/
theorem msBinaryGap_nonpos_of_mem_Icc {a : ℝ} (ha : a ∈ Set.Icc 0 1) : msBinaryGap a ≤ 0 := by
  rw [msBinaryGap_def, show a ^ 2 - a = a * (a - 1) by ring]
  exact mul_nonpos_of_nonneg_of_nonpos ha.1 (sub_nonpos.mpr ha.2)

/-- Roots of `msBinaryGap a = 0` are precisely `{0, 1}`. -/
theorem msBinaryGap_eq_zero_iff_of_mem_Icc (a : ℝ) : msBinaryGap a = 0 ↔ a = 0 ∨ a = 1 := by
  rw [msBinaryGap_def, show a ^ 2 - a = a * (a - 1) by ring, mul_eq_zero, sub_eq_zero]

/-- First-order Taylor lower bound `(2 a_ref - 1) a - a_ref^2` on `a^2 - a` (Eqs. 871–872). -/
def msTaylorLower (aRef a : ℝ) : ℝ := (2 * aRef - 1) * a - aRef ^ 2
theorem msTaylorLower_def (aRef a : ℝ) :
    msTaylorLower aRef a = (2 * aRef - 1) * a - aRef ^ 2 := by rfl

/-- Exact quadratic remainder and global lower-bound property for `msTaylorLower`. -/
theorem msTaylorLower_le_msBinaryGap (aRef a : ℝ) :
    msBinaryGap a - msTaylorLower aRef a = (a - aRef) ^ 2 ∧
      msTaylorLower aRef a ≤ msBinaryGap a :=
  ⟨by rw [msBinaryGap_def, msTaylorLower_def]; ring,
    by linarith [sq_nonneg (a - aRef), show msBinaryGap a - msTaylorLower aRef a = (a - aRef) ^ 2
      from by rw [msBinaryGap_def, msTaylorLower_def]; ring]⟩

/-- First-order Taylor surrogate `msTaylorLower` agrees with `msBinaryGap` at the reference
point (`bare_jrnl.tex:871-872`). -/
theorem msTaylorLower_self_eq_msBinaryGap (a : ℝ) :
    msTaylorLower a a = msBinaryGap a := by
  rw [msTaylorLower_def, msBinaryGap_def]; ring

/-- On `[0, 1]`, `msTaylorLower aRef a ≤ 0`, vanishing iff `a = aRef ∈ {0, 1}`. -/
theorem msTaylorLower_nonpos_of_mem_Icc (aRef : ℝ) {a : ℝ} (ha : a ∈ Set.Icc 0 1) :
    msTaylorLower aRef a ≤ 0 ∧ (msTaylorLower aRef a = 0 ↔ a = aRef ∧ (a = 0 ∨ a = 1)) := by
  obtain ⟨hdiff, hle⟩ := msTaylorLower_le_msBinaryGap aRef a
  refine ⟨hle.trans (msBinaryGap_nonpos_of_mem_Icc ha), ⟨fun hz ↦ ?_, fun ⟨rfl, h01⟩ ↦ ?_⟩⟩
  · have hsq0 : (a - aRef) ^ 2 ≤ 0 := by linarith [msBinaryGap_nonpos_of_mem_Icc ha]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))),
      (msBinaryGap_eq_zero_iff_of_mem_Icc a).mp (by linarith)⟩
  · have hgap0 := (msBinaryGap_eq_zero_iff_of_mem_Icc a).mpr h01; linarith

/-- Sum of MS Taylor penalty surrogates `∑_n (γ_{n,R} + γ_{n,T})` (Eq. 876). -/
def msPenaltySum {N : ℕ} (iosRef ios : IosAllocation N) : ℝ :=
  ∑ n : Fin N, (msTaylorLower (iosRef.alphaR n) (ios.alphaR n) +
    msTaylorLower (iosRef.alphaT n) (ios.alphaT n))
theorem msPenaltySum_def {N : ℕ} (iosRef ios : IosAllocation N) : msPenaltySum iosRef ios =
    ∑ n : Fin N, (msTaylorLower (iosRef.alphaR n) (ios.alphaR n) +
      msTaylorLower (iosRef.alphaT n) (ios.alphaT n)) := by rfl

/-- Repaired Problem (P4) maximization objective `q + penalty * msPenaltySum`. -/
def p4ObjRepaired {N : ℕ} (q penalty : ℝ) (iosRef ios : IosAllocation N) : ℝ :=
  q + penalty * msPenaltySum iosRef ios
theorem p4ObjRepaired_def {N : ℕ} (q penalty : ℝ) (iosRef ios : IosAllocation N) :
    p4ObjRepaired q penalty iosRef ios = q + penalty * msPenaltySum iosRef ios := by rfl

/-- Verbatim Problem (P4) objective printed in Eq. (876): `q - penalty * msPenaltySum`. -/
def p4ObjPaper {N : ℕ} (q penalty : ℝ) (iosRef ios : IosAllocation N) : ℝ :=
  q - penalty * msPenaltySum iosRef ios
theorem p4ObjPaper_def {N : ℕ} (q penalty : ℝ) (iosRef ios : IosAllocation N) :
    p4ObjPaper q penalty iosRef ios = q - penalty * msPenaltySum iosRef ios := by rfl

/-- Feasible region of Problem (P4) (`bare_jrnl.tex:877`). -/
def ProblemP4Feasible (net : IsacNetwork) (W : TxBeamformer net)
    (V : (k : Fin net.numUsers) → Matrix (Fin (net.streams k)) (Fin (net.streams k)) ℂ)
    (G : (k : Fin net.numUsers) → Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (qPrev q : ℝ)
    (ios : IosAllocation net.numIos) : Prop :=
  ProblemP31WmmseFeasible net W V G ios ∧
    ∀ i : Fin net.numTargets, q * sensingNoiseCoeff net g i ≤
      Complex.re ((sensingLiftSig net W.toSdr g i -
        (qPrev : ℂ) • sensingLiftInterf net W.toSdr g i) *
        homogLift (iosThetaForTarget net ios i) 1).trace

theorem ProblemP4Feasible_def (net : IsacNetwork) (W : TxBeamformer net)
    (V : (k : Fin net.numUsers) → Matrix (Fin (net.streams k)) (Fin (net.streams k)) ℂ)
    (G : (k : Fin net.numUsers) → Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (qPrev q : ℝ)
    (ios : IosAllocation net.numIos) :
    ProblemP4Feasible net W V G g qPrev q ios = (ProblemP31WmmseFeasible net W V G ios ∧
      ∀ i : Fin net.numTargets, q * sensingNoiseCoeff net g i ≤
        Complex.re ((sensingLiftSig net W.toSdr g i -
          (qPrev : ℂ) • sensingLiftInterf net W.toSdr g i) *
          homogLift (iosThetaForTarget net ios i) 1).trace) := by rfl

private lemma msPenaltySum_nonpos {N : ℕ} {ios : IosAllocation N} (hES : ESFeasible ios)
    (iosRef : IosAllocation N) : msPenaltySum iosRef ios ≤ 0 :=
  Finset.sum_nonpos fun n _ ↦ add_nonpos
    (msTaylorLower_nonpos_of_mem_Icc _ ⟨hES.alphaR_nonneg n, hES.alphaR_le_one n⟩).1
    (msTaylorLower_nonpos_of_mem_Icc _ ⟨hES.alphaT_nonneg n, hES.alphaT_le_one n⟩).1

/-- Upper bound `p4ObjRepaired ≤ q` for every ES-feasible allocation under nonnegative penalty. -/
theorem p4ObjRepaired_le_q {N : ℕ} (q penalty : ℝ) {iosRef ios : IosAllocation N}
    (hES : ESFeasible ios) (hp : 0 ≤ penalty) : p4ObjRepaired q penalty iosRef ios ≤ q := by
  rw [p4ObjRepaired_def]
  linarith [mul_nonpos_of_nonneg_of_nonpos hp (msPenaltySum_nonpos hES iosRef)]

/-- Exact penalty attainment: under `0 < penalty`, `p4ObjRepaired = q` iff `ios` is
`MSFeasible` and agrees with `iosRef` in both amplitudes. -/
theorem p4ObjRepaired_eq_q_iff {N : ℕ} (q penalty : ℝ) {iosRef ios : IosAllocation N}
    (hES : ESFeasible ios) (hp : 0 < penalty) :
    p4ObjRepaired q penalty iosRef ios = q ↔
      MSFeasible ios ∧ ios.alphaR = iosRef.alphaR ∧ ios.alphaT = iosRef.alphaT := by
  let hR (n : Fin N) := msTaylorLower_nonpos_of_mem_Icc (iosRef.alphaR n)
    ⟨hES.alphaR_nonneg n, hES.alphaR_le_one n⟩
  let hT (n : Fin N) := msTaylorLower_nonpos_of_mem_Icc (iosRef.alphaT n)
    ⟨hES.alphaT_nonneg n, hES.alphaT_le_one n⟩
  rw [p4ObjRepaired_def, add_eq_left, mul_eq_zero]; simp only [hp.ne', false_or, msPenaltySum_def]
  rw [Finset.sum_eq_zero_iff_of_nonpos fun n _ ↦ add_nonpos (hR n).1 (hT n).1]
  refine ⟨fun hsum ↦ ?_, fun ⟨hMS, hRa, hTa⟩ n _ ↦ ?_⟩
  · have hall (n : Fin N) :
        (ios.alphaR n = iosRef.alphaR n ∧ (ios.alphaR n = 0 ∨ ios.alphaR n = 1)) ∧
        (ios.alphaT n = iosRef.alphaT n ∧ (ios.alphaT n = 0 ∨ ios.alphaT n = 1)) := by
      have hn := hsum n (Finset.mem_univ n)
      exact ⟨(hR n).2.mp (le_antisymm (hR n).1 (by linarith [(hT n).1])),
        (hT n).2.mp (le_antisymm (hT n).1 (by linarith [(hR n).1]))⟩
    exact ⟨(MSFeasible_iff ios).mpr ⟨hES, fun n ↦ ⟨(hall n).1.2, (hall n).2.2⟩⟩,
      funext fun n ↦ (hall n).1.1, funext fun n ↦ (hall n).2.1⟩
  · have hbin := ((MSFeasible_iff ios).mp hMS).2 n
    linarith [(hR n).2.mpr ⟨congrFun hRa n, hbin.1⟩, (hT n).2.mpr ⟨congrFun hTa n, hbin.2⟩]

/-- At an `MSFeasible` fixed point `iosRef = ios`, `p4ObjRepaired` equals `q`. -/
theorem p4ObjRepaired_at_ms {N : ℕ} (q penalty : ℝ) {ios : IosAllocation N}
    (hMS : MSFeasible ios) : p4ObjRepaired q penalty ios ios = q := by
  have hES := ((MSFeasible_iff ios).mp hMS).1; have hbin := ((MSFeasible_iff ios).mp hMS).2
  rw [p4ObjRepaired_def, msPenaltySum_def, Finset.sum_eq_zero fun n _ ↦ ?_, mul_zero, add_zero]
  have hR := (msTaylorLower_nonpos_of_mem_Icc (ios.alphaR n)
    ⟨hES.alphaR_nonneg n, hES.alphaR_le_one n⟩).2.mpr ⟨rfl, (hbin n).1⟩
  have hT := (msTaylorLower_nonpos_of_mem_Icc (ios.alphaT n)
    ⟨hES.alphaT_nonneg n, hES.alphaT_le_one n⟩).2.mpr ⟨rfl, (hbin n).2⟩
  linarith

/-- Full-step Mode Switching Problem (P4) monotonicity and feasibility preservation from an
`MSFeasible` iterate (`bare_jrnl.tex:876-878`). -/
theorem ms_p4_monotone (net : IsacNetwork) (W : TxBeamformer net)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (hg : ∀ i, g i ≠ 0)
    (iosPrev iosNext : IosAllocation net.numIos) (hMSPrev : MSFeasible iosPrev)
    (hP3Prev : ProblemP3Feasible net W iosPrev) {penalty qNext : ℝ} (hp : 0 ≤ penalty)
    (hP4Next : ProblemP4Feasible net W
      (fun k ↦ (mseMatrix net iosPrev W k (optMmseEqualizer net iosPrev W k))⁻¹)
      (fun k ↦ optMmseEqualizer net iosPrev W k)
      g (minTargetSINR net iosPrev W g) qNext iosNext)
    (hobj : p4ObjRepaired (minTargetSINR net iosPrev W g) penalty iosPrev iosPrev ≤
      p4ObjRepaired qNext penalty iosPrev iosNext) :
    ProblemP4Feasible net W
      (fun k ↦ (mseMatrix net iosPrev W k (optMmseEqualizer net iosPrev W k))⁻¹)
      (fun k ↦ optMmseEqualizer net iosPrev W k)
      g (minTargetSINR net iosPrev W g) (minTargetSINR net iosPrev W g) iosPrev ∧
    ProblemP3Feasible net W iosNext ∧
    minTargetSINR net iosPrev W g ≤ minTargetSINR net iosNext W g := by
  set qPrev := minTargetSINR net iosPrev W g
  let V := fun k ↦ (mseMatrix net iosPrev W k (optMmseEqualizer net iosPrev W k))⁻¹
  let G := fun k ↦ optMmseEqualizer net iosPrev W k
  have hP3Prev' := (ProblemP3Feasible_iff net W iosPrev).mp hP3Prev
  have hPrev : ProblemP4Feasible net W V G g qPrev qPrev iosPrev := by
    rw [ProblemP4Feasible_def, ProblemP31WmmseFeasible_def]
    refine ⟨⟨hP3Prev'.1, fun k ↦ ?_⟩, fun i ↦ ?_⟩
    · rw [← wmmseRateObj_eq_trace_homogLift_one]
      exact (prop3_rate_ge_iff_wmmse_at_opt net iosPrev W k).mp (hP3Prev'.2 k)
    · rw [← le_div_iff₀ (sensingNoiseCoeff_pos net (hg i)), ← p31TargetMargin_def]
      exact (le_p31MinMargin_iff net W.toSdr g qPrev iosPrev).mp
        ((le_p31MinMargin_iff_le_minTargetSINRSdr net W.toSdr hg qPrev iosPrev).mpr
          (minTargetSINR_eq_sdr net iosPrev W g).le) i
  have hP3Next : ProblemP3Feasible net W iosNext :=
    problemP3Feasible_of_problemP31WmmseFeasible net W
      (fun k ↦ (mseMatrix_optMmseEqualizer_posDef net iosPrev W k).inv) hP4Next.1
  have hESNext : ESFeasible iosNext := ((ProblemP3Feasible_iff net W iosNext).mp hP3Next).1
  have hq : qPrev ≤ qNext := by
    have h1 := p4ObjRepaired_at_ms qPrev penalty hMSPrev
    have h2 := p4ObjRepaired_le_q qNext penalty (iosRef := iosPrev) hESNext hp
    linarith
  have hsinr : qPrev ≤ minTargetSINR net iosNext W g := by
    have hm : qNext ≤ p31MinMargin net W.toSdr g qPrev iosNext :=
      (le_p31MinMargin_iff net W.toSdr g qPrev iosNext).mpr fun i ↦ by
        rw [p31TargetMargin_def, le_div_iff₀ (sensingNoiseCoeff_pos net (hg i))]
        exact hP4Next.2 i
    rw [minTargetSINR_eq_sdr]
    exact (le_p31MinMargin_iff_le_minTargetSINRSdr net W.toSdr hg qPrev iosNext).mp
      (hq.trans hm)
  exact ⟨hPrev, hP3Next, hsinr⟩

/-- Counterexample lemma showing the verbatim sign in Eq. (876) satisfies `q ≤ p4ObjPaper`. -/
theorem p4ObjPaper_ge_q {N : ℕ} (q penalty : ℝ) {iosRef ios : IosAllocation N}
    (hES : ESFeasible ios) (hp : 0 ≤ penalty) : q ≤ p4ObjPaper q penalty iosRef ios := by
  rw [p4ObjPaper_def]
  linarith [mul_nonpos_of_nonneg_of_nonpos hp (msPenaltySum_nonpos hES iosRef)]

/-- Concrete witness showing verbatim `p4ObjPaper` (Eq. 876) strictly rewards non-binary
`ESFeasible` allocations above `q`. -/
theorem p4ObjPaper_strict_gt_witness (q : ℝ) :
    ∃ ios : IosAllocation 2, ESFeasible ios ∧ ¬ MSFeasible ios ∧
      q < p4ObjPaper q 1 ios ios := by
  let ios : IosAllocation 2 :=
    { alphaR := fun _ ↦ 1 / 2, alphaT := fun _ ↦ 1 / 2
      betaR := fun _ ↦ 0, betaT := fun _ ↦ 0 }
  have hES : ESFeasible ios := (ESFeasible_iff ios).mpr fun _ ↦
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      le_rfl, mul_pos two_pos Real.pi_pos, le_rfl, mul_pos two_pos Real.pi_pos⟩
  have hNotMS : ¬ MSFeasible ios := fun hMS ↦ by
    have h0 := ((MSFeasible_iff ios).mp hMS).2 ⟨0, Nat.zero_lt_two⟩
    rcases h0.1 with h | h <;> norm_num [ios] at h
  have hgt : q < p4ObjPaper q 1 ios ios := by
    rw [p4ObjPaper_def, msPenaltySum_def, Fin.sum_univ_two]
    simp only [ios, msTaylorLower_def]
    linarith
  exact ⟨ios, hES, hNotMS, hgt⟩

/-! ### 2. Section III.F: Time Switching (TS) Protocol and Problem (P5) -/

/-- Embedded full-amplitude IOS allocation associated with a TS schedule (`α_R = α_T = 1`). -/
def TimeSwitchSchedule.toIosAllocation {N : ℕ} (ts : TimeSwitchSchedule N) : IosAllocation N where
  alphaR := fun _ ↦ 1; alphaT := fun _ ↦ 1; betaR := ts.betaR; betaT := ts.betaT
theorem TimeSwitchSchedule.toIosAllocation_def {N : ℕ} (ts : TimeSwitchSchedule N) :
    ts.toIosAllocation = ⟨fun _ ↦ 1, fun _ ↦ 1, ts.betaR, ts.betaT⟩ := by rfl

@[simp, grind =] theorem TimeSwitchSchedule.toIosAllocation_alphaR {N : ℕ}
    (ts : TimeSwitchSchedule N) : ts.toIosAllocation.alphaR = fun _ ↦ 1 := by rfl
@[simp, grind =] theorem TimeSwitchSchedule.toIosAllocation_alphaT {N : ℕ}
    (ts : TimeSwitchSchedule N) : ts.toIosAllocation.alphaT = fun _ ↦ 1 := by rfl
@[simp, grind =] theorem TimeSwitchSchedule.toIosAllocation_betaR {N : ℕ}
    (ts : TimeSwitchSchedule N) : ts.toIosAllocation.betaR = ts.betaR := by rfl
@[simp, grind =] theorem TimeSwitchSchedule.toIosAllocation_betaT {N : ℕ}
    (ts : TimeSwitchSchedule N) : ts.toIosAllocation.betaT = ts.betaT := by rfl

/-- The reflective phase-shift matrix of `ts.toIosAllocation` equals `tsThetaR ts`. -/
theorem ThetaR_toIosAllocation {N : ℕ} (ts : TimeSwitchSchedule N) :
    ThetaR ts.toIosAllocation = tsThetaR ts := by
  ext i j; rw [ThetaR_apply, tsThetaR_apply, thetaR_apply]; simp

/-- The transmissive phase-shift matrix of `ts.toIosAllocation` equals `tsThetaT ts`. -/
theorem ThetaT_toIosAllocation {N : ℕ} (ts : TimeSwitchSchedule N) :
    ThetaT ts.toIosAllocation = tsThetaT ts := by
  ext i j; rw [ThetaT_apply, tsThetaT_apply, thetaT_apply]; simp

/-- Time-switching duty weight `λ_{S_K(k)}` for communication user `k` (Eq. 883). -/
def tsTimeWeightUser (net : IsacNetwork) {N : ℕ} (ts : TimeSwitchSchedule N)
    (k : Fin net.numUsers) : ℝ :=
  if (k : ℕ) < net.usersRefl then ts.lambdaR else ts.lambdaT
theorem tsTimeWeightUser_def (net : IsacNetwork) {N : ℕ} (ts : TimeSwitchSchedule N)
    (k : Fin net.numUsers) : tsTimeWeightUser net ts k =
      if (k : ℕ) < net.usersRefl then ts.lambdaR else ts.lambdaT := by rfl

/-- Nonnegativity of `tsTimeWeightUser` under `TSFeasible`. -/
theorem tsTimeWeightUser_nonneg (net : IsacNetwork) {N : ℕ} {ts : TimeSwitchSchedule N}
    (hts : TSFeasible ts) (k : Fin net.numUsers) : 0 ≤ tsTimeWeightUser net ts k := by
  rw [TSFeasible_iff] at hts; rw [tsTimeWeightUser_def]
  split_ifs <;> [exact hts.1; exact hts.2.2.1]

/-- Time-switching duty weight `λ_{S_O(i)}` for radar target `i` (Eq. 887). -/
def tsTimeWeightTarget (net : IsacNetwork) {N : ℕ} (ts : TimeSwitchSchedule N)
    (i : Fin net.numTargets) : ℝ :=
  if (i : ℕ) < net.targetsRefl then ts.lambdaR else ts.lambdaT
theorem tsTimeWeightTarget_def (net : IsacNetwork) {N : ℕ} (ts : TimeSwitchSchedule N)
    (i : Fin net.numTargets) : tsTimeWeightTarget net ts i =
      if (i : ℕ) < net.targetsRefl then ts.lambdaR else ts.lambdaT := by rfl

/-- Time-switching achievable user rate `R_k^{TS} = λ_{S_K(k)} R_k` (Eq. 883). -/
def tsAchievableRate (net : IsacNetwork) (ts : TimeSwitchSchedule net.numIos)
    (W : TxBeamformer net) (k : Fin net.numUsers) : ℝ :=
  tsTimeWeightUser net ts k * achievableRate net ts.toIosAllocation W k
theorem tsAchievableRate_def (net : IsacNetwork) (ts : TimeSwitchSchedule net.numIos)
    (W : TxBeamformer net) (k : Fin net.numUsers) : tsAchievableRate net ts W k =
      tsTimeWeightUser net ts k * achievableRate net ts.toIosAllocation W k := by rfl

/-- Time-switching SDR radar echo SINR `SINR_i^{TS}` for target `i` (Eq. 887). -/
def tsTargetSINRSdr (net : IsacNetwork) (ts : TimeSwitchSchedule net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (i : Fin net.numTargets) : ℝ :=
  tsTimeWeightTarget net ts i * targetSINRSdr net ts.toIosAllocation W g i
theorem tsTargetSINRSdr_def (net : IsacNetwork) (ts : TimeSwitchSchedule net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (i : Fin net.numTargets) : tsTargetSINRSdr net ts W g i =
      tsTimeWeightTarget net ts i * targetSINRSdr net ts.toIosAllocation W g i := by rfl

/-- Fractional expansion of `tsTargetSINRSdr` matching Eq. (887): duty cycle `λ_{S_O(i)}`
scales only the echo signal power numerator. -/
theorem tsTargetSINRSdr_eq_div (net : IsacNetwork) (ts : TimeSwitchSchedule net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (i : Fin net.numTargets) :
    tsTargetSINRSdr net ts W g i =
      (tsTimeWeightTarget net ts i * targetSignalPower net ts.toIosAllocation W g i) /
        (targetInterfPower net ts.toIosAllocation W g i + targetNoisePower net g i) := by
  rw [tsTargetSINRSdr_def, targetSINRSdr_eq_sum, ← targetSignalPower_def, ← targetInterfPower_def,
    ← targetNoisePower_def, mul_div_assoc]

/-- Time-switching active-beamformer radar echo SINR `SINR_i^{TS}` (Eq. 887). -/
def tsTargetSINR (net : IsacNetwork) (ts : TimeSwitchSchedule net.numIos)
    (W : TxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (i : Fin net.numTargets) : ℝ := tsTargetSINRSdr net ts W.toSdr g i
theorem tsTargetSINR_def (net : IsacNetwork) (ts : TimeSwitchSchedule net.numIos)
    (W : TxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (i : Fin net.numTargets) :
    tsTargetSINR net ts W g i = tsTargetSINRSdr net ts W.toSdr g i := by rfl

/-- Minimum TS radar echo SINR across all targets for an SDR beamformer. -/
def tsMinTargetSINRSdr (net : IsacNetwork) (ts : TimeSwitchSchedule net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ)) : ℝ :=
  Finset.univ.inf' ⟨⟨0, net.targets_pos⟩, Finset.mem_univ _⟩ (tsTargetSINRSdr net ts W g)
theorem tsMinTargetSINRSdr_def (net : IsacNetwork) (ts : TimeSwitchSchedule net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ)) :
    tsMinTargetSINRSdr net ts W g = Finset.univ.inf' ⟨⟨0, net.targets_pos⟩, Finset.mem_univ _⟩
      (tsTargetSINRSdr net ts W g) := by rfl

/-- Minimum TS radar echo SINR across all targets for an active beamformer. -/
def tsMinTargetSINR (net : IsacNetwork) (ts : TimeSwitchSchedule net.numIos)
    (W : TxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ)) : ℝ :=
  Finset.univ.inf' ⟨⟨0, net.targets_pos⟩, Finset.mem_univ _⟩ (tsTargetSINR net ts W g)
theorem tsMinTargetSINR_def (net : IsacNetwork) (ts : TimeSwitchSchedule net.numIos)
    (W : TxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ)) :
    tsMinTargetSINR net ts W g = Finset.univ.inf' ⟨⟨0, net.targets_pos⟩, Finset.mem_univ _⟩
      (tsTargetSINR net ts W g) := by rfl

/-- Equivalence of active and lifted SDR minimum TS target SINR. -/
theorem tsMinTargetSINR_eq_sdr (net : IsacNetwork) (ts : TimeSwitchSchedule net.numIos)
    (W : TxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ)) :
    tsMinTargetSINR net ts W g = tsMinTargetSINRSdr net ts W.toSdr g := by rfl

/-- Universal targetwise characterization of `q ≤ tsMinTargetSINRSdr`. -/
theorem le_tsMinTargetSINRSdr_iff (net : IsacNetwork) (ts : TimeSwitchSchedule net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ)) {q : ℝ} :
    q ≤ tsMinTargetSINRSdr net ts W g ↔ ∀ i, q ≤ tsTargetSINRSdr net ts W g i := by
  rw [tsMinTargetSINRSdr_def]
  exact ⟨fun h i ↦ h.trans (Finset.inf'_le _ (Finset.mem_univ i)),
    fun h ↦ Finset.le_inf' _ _ fun i _ ↦ h i⟩

/-- Repaired TS WMMSE rate constraint (`bare_jrnl.tex:893` repaired). -/
def tsWmmseConstraintRepaired (net : IsacNetwork) (ts : TimeSwitchSchedule net.numIos)
    (W : TxBeamformer net) (k : Fin net.numUsers)
    (V : Matrix (Fin (net.streams k)) (Fin (net.streams k)) ℂ)
    (G : Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ) : Prop :=
  tsTimeWeightUser net ts k * wmmseRateObj V (mseMatrix net ts.toIosAllocation W k G) ≤
    tsTimeWeightUser net ts k * (net.streams k : ℝ) - net.rateThreshold

theorem tsWmmseConstraintRepaired_def (net : IsacNetwork) (ts : TimeSwitchSchedule net.numIos)
    (W : TxBeamformer net) (k : Fin net.numUsers)
    (V : Matrix (Fin (net.streams k)) (Fin (net.streams k)) ℂ)
    (G : Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ) :
    tsWmmseConstraintRepaired net ts W k V G =
      (tsTimeWeightUser net ts k * wmmseRateObj V (mseMatrix net ts.toIosAllocation W k G) ≤
        tsTimeWeightUser net ts k * (net.streams k : ℝ) - net.rateThreshold) := by rfl

/-- Verbatim TS WMMSE constraint printed in Eq. (893). -/
def tsWmmseConstraintPaper (net : IsacNetwork) (ts : TimeSwitchSchedule net.numIos)
    (W : TxBeamformer net) (k : Fin net.numUsers)
    (V : Matrix (Fin (net.streams k)) (Fin (net.streams k)) ℂ)
    (G : Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ) : Prop :=
  Complex.re (V + (net.userNoiseVar k : ℝ) • (V * G * Gᴴ)).trace +
      Complex.re (wmmseQuadMatrix net W k V G *
        homogLift (iosThetaForUser net ts.toIosAllocation k) 1).trace -
      tsTimeWeightUser net ts k * Real.log (Complex.re V.det) ≤
    (net.streams k : ℝ) - net.rateThreshold

theorem tsWmmseConstraintPaper_def (net : IsacNetwork) (ts : TimeSwitchSchedule net.numIos)
    (W : TxBeamformer net) (k : Fin net.numUsers)
    (V : Matrix (Fin (net.streams k)) (Fin (net.streams k)) ℂ)
    (G : Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ) :
    tsWmmseConstraintPaper net ts W k V G =
      (Complex.re (V + (net.userNoiseVar k : ℝ) • (V * G * Gᴴ)).trace +
          Complex.re (wmmseQuadMatrix net W k V G *
            homogLift (iosThetaForUser net ts.toIosAllocation k) 1).trace -
          tsTimeWeightUser net ts k * Real.log (Complex.re V.det) ≤
        (net.streams k : ℝ) - net.rateThreshold) := by rfl

/-- Sufficiency of the repaired TS WMMSE constraint for `R_th ≤ R_k^{TS}`. -/
theorem ts_wmmse_soundness (net : IsacNetwork) {ts : TimeSwitchSchedule net.numIos}
    (hts : TSFeasible ts) (W : TxBeamformer net) (k : Fin net.numUsers)
    {V : Matrix (Fin (net.streams k)) (Fin (net.streams k)) ℂ} (hV : V.PosDef)
    (G : Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ)
    (hc : tsWmmseConstraintRepaired net ts W k V G) :
    net.rateThreshold ≤ tsAchievableRate net ts W k := by
  rw [tsWmmseConstraintRepaired_def] at hc; rw [tsAchievableRate_def]
  have hge := mul_le_mul_of_nonneg_left
    (wmmseRateObj_ge_sub_rate net ts.toIosAllocation W k hV G) (tsTimeWeightUser_nonneg net hts k)
  linarith

/-- Equivalence between `R_th ≤ R_k^{TS}` and feasibility of the repaired TS WMMSE
constraint over `(V_k ≻ 0, G_k)`. -/
theorem prop3_ts_rate_ge_iff_wmmse (net : IsacNetwork) {ts : TimeSwitchSchedule net.numIos}
    (hts : TSFeasible ts) (W : TxBeamformer net) (k : Fin net.numUsers) :
    net.rateThreshold ≤ tsAchievableRate net ts W k ↔
      ∃ (V : Matrix (Fin (net.streams k)) (Fin (net.streams k)) ℂ)
        (G : Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ),
        V.PosDef ∧ tsWmmseConstraintRepaired net ts W k V G := by
  refine ⟨fun hr ↦ ?_, fun ⟨V, G, hV, hc⟩ ↦ ts_wmmse_soundness net hts W k hV G hc⟩
  let G0 := optMmseEqualizer net ts.toIosAllocation W k
  refine ⟨(mseMatrix net ts.toIosAllocation W k G0)⁻¹, G0,
    (mseMatrix_optMmseEqualizer_posDef net ts.toIosAllocation W k).inv, ?_⟩
  rw [tsWmmseConstraintRepaired_def, wmmseRateObj_at_opt]; rw [tsAchievableRate_def] at hr
  linarith

/-- Repaired DC lower bound on `a * b` around `(aRef, bRef)` (Eqs. 902–907). -/
def tsDcLowerBound (aRef bRef a b : ℝ) : ℝ :=
  (aRef + bRef) ^ 2 / 4 - (a - b) ^ 2 / 4 +
    ((aRef + bRef) / 2) * (b - bRef) + ((aRef + bRef) / 2) * (a - aRef)
theorem tsDcLowerBound_def (aRef bRef a b : ℝ) : tsDcLowerBound aRef bRef a b =
    (aRef + bRef) ^ 2 / 4 - (a - b) ^ 2 / 4 +
      ((aRef + bRef) / 2) * (b - bRef) + ((aRef + bRef) / 2) * (a - aRef) := by rfl

/-- Verbatim DC lower bound printed in Eq. (904) (`aRef` inside `-(aRef - b)^2 / 4`). -/
def tsDcLowerBoundPaper (aRef bRef a b : ℝ) : ℝ :=
  (aRef + bRef) ^ 2 / 4 - (aRef - b) ^ 2 / 4 +
    ((aRef + bRef) / 2) * (b - bRef) + ((aRef + bRef) / 2) * (a - aRef)
theorem tsDcLowerBoundPaper_def (aRef bRef a b : ℝ) : tsDcLowerBoundPaper aRef bRef a b =
    (aRef + bRef) ^ 2 / 4 - (aRef - b) ^ 2 / 4 +
      ((aRef + bRef) / 2) * (b - bRef) + ((aRef + bRef) / 2) * (a - aRef) := by rfl

/-- Difference-of-squares algebraic identity `ab = (a+b)^2/4 - (a-b)^2/4` (Eq. 902). -/
theorem mul_eq_dc_sq_sub (a b : ℝ) : a * b = (a + b) ^ 2 / 4 - (a - b) ^ 2 / 4 := by ring

/-- Exact nonnegative remainder `ab - tsDcLowerBound = ((a+b) - (aRef+bRef))^2 / 4`. -/
theorem mul_sub_tsDcLowerBound (aRef bRef a b : ℝ) :
    a * b - tsDcLowerBound aRef bRef a b = ((a + b) - (aRef + bRef)) ^ 2 / 4 := by
  rw [tsDcLowerBound_def]; ring

/-- Global concavity lower bound `tsDcLowerBound aRef bRef a b ≤ a * b` (Eq. 903). -/
theorem tsDcLowerBound_le_mul (aRef bRef a b : ℝ) : tsDcLowerBound aRef bRef a b ≤ a * b := by
  have h := mul_sub_tsDcLowerBound aRef bRef a b
  linarith [show 0 ≤ ((a + b) - (aRef + bRef)) ^ 2 / 4 by positivity]

@[simp, grind =] theorem tsDcLowerBound_self (aRef bRef : ℝ) :
    tsDcLowerBound aRef bRef aRef bRef = aRef * bRef := by rw [tsDcLowerBound_def]; ring

/-- Repaired feasibility predicate for TS Problem (P5) (`bare_jrnl.tex:890-907`). -/
def ProblemP5Feasible (net : IsacNetwork) (W : TxBeamformer net)
    (V : (k : Fin net.numUsers) → Matrix (Fin (net.streams k)) (Fin (net.streams k)) ℂ)
    (G : (k : Fin net.numUsers) → Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (qPrev q : ℝ)
    (aRef bRef : Fin net.numTargets → ℝ) (ts : TimeSwitchSchedule net.numIos) : Prop :=
  TSFeasible ts ∧
  (∀ k : Fin net.numUsers, tsWmmseConstraintRepaired net ts W k (V k) (G k)) ∧
  ∀ i : Fin net.numTargets, q * sensingNoiseCoeff net g i ≤
    tsDcLowerBound (aRef i) (bRef i) (tsTimeWeightTarget net ts i)
      (Complex.re (sensingLiftSig net W.toSdr g i *
        homogLift (iosThetaForTarget net ts.toIosAllocation i) 1).trace) -
    qPrev * Complex.re (sensingLiftInterf net W.toSdr g i *
      homogLift (iosThetaForTarget net ts.toIosAllocation i) 1).trace

theorem ProblemP5Feasible_def (net : IsacNetwork) (W : TxBeamformer net)
    (V : (k : Fin net.numUsers) → Matrix (Fin (net.streams k)) (Fin (net.streams k)) ℂ)
    (G : (k : Fin net.numUsers) → Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (qPrev q : ℝ)
    (aRef bRef : Fin net.numTargets → ℝ) (ts : TimeSwitchSchedule net.numIos) :
    ProblemP5Feasible net W V G g qPrev q aRef bRef ts = (TSFeasible ts ∧
      (∀ k : Fin net.numUsers, tsWmmseConstraintRepaired net ts W k (V k) (G k)) ∧
      ∀ i : Fin net.numTargets, q * sensingNoiseCoeff net g i ≤
        tsDcLowerBound (aRef i) (bRef i) (tsTimeWeightTarget net ts i)
          (Complex.re (sensingLiftSig net W.toSdr g i *
            homogLift (iosThetaForTarget net ts.toIosAllocation i) 1).trace) -
        qPrev * Complex.re (sensingLiftInterf net W.toSdr g i *
          homogLift (iosThetaForTarget net ts.toIosAllocation i) 1).trace) := by rfl

private lemma re_trace_sensingLiftInterf_nonneg (net : IsacNetwork)
    (ios : IosAllocation net.numIos) (W : SdrTxBeamformer net)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (i : Fin net.numTargets) :
    0 ≤ Complex.re (sensingLiftInterf net W g i *
      homogLift (iosThetaForTarget net ios i) 1).trace := by
  rw [re_trace_sensingLiftInterf_mul_homogLift]
  exact Finset.sum_nonneg fun o _ ↦ mul_nonneg (sq_nonneg _) (by
    simpa [RCLike.re_eq_complex_re] using
      (W.totalCov_posSemidef.mul_mul_conjTranspose_same _).re_dotProduct_nonneg (g i))

/-- Soundness of the repaired TS DC sensing constraint (`q ≤ q'` implies `q ≤ SINR_i^{TS}`). -/
theorem ts_sinr_ge_of_repaired_dc (net : IsacNetwork) (ts : TimeSwitchSchedule net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    {i : Fin net.numTargets} (hg : g i ≠ 0) {q q' aRef bRef : ℝ} (hq : q ≤ q')
    (hdc : q' * sensingNoiseCoeff net g i ≤
      tsDcLowerBound aRef bRef (tsTimeWeightTarget net ts i)
        (Complex.re (sensingLiftSig net W g i *
          homogLift (iosThetaForTarget net ts.toIosAllocation i) 1).trace) -
      q * Complex.re (sensingLiftInterf net W g i *
        homogLift (iosThetaForTarget net ts.toIosAllocation i) 1).trace) :
    q ≤ tsTargetSINRSdr net ts W g i := by
  have hc := sensingNoiseCoeff_pos net hg
  have hinterf := re_trace_sensingLiftInterf_nonneg net ts.toIosAllocation W g i
  have hq' := mul_le_mul_of_nonneg_right hq hc.le
  have hdc' := tsDcLowerBound_le_mul aRef bRef (tsTimeWeightTarget net ts i)
    (Complex.re (sensingLiftSig net W g i *
      homogLift (iosThetaForTarget net ts.toIosAllocation i) 1).trace)
  rw [tsTargetSINRSdr_def, targetSINRSdr_eq_trace_homogLift net ts.toIosAllocation W g i 1,
    ← mul_div_assoc, le_div_iff₀ (add_pos_of_nonneg_of_pos hinterf hc)]
  linarith

/-- Full-step TS Problem (P5) monotonicity and feasibility preservation. -/
theorem ts_p5_monotone (net : IsacNetwork) (W : TxBeamformer net)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (hg : ∀ i, g i ≠ 0)
    (tsPrev tsNext : TimeSwitchSchedule net.numIos) (htsPrev : TSFeasible tsPrev)
    (hRatePrev : ∀ k : Fin net.numUsers, net.rateThreshold ≤ tsAchievableRate net tsPrev W k)
    (q : ℝ) (hq : tsMinTargetSINR net tsPrev W g ≤ q)
    (hP5Next : ProblemP5Feasible net W
      (fun k ↦ (mseMatrix net tsPrev.toIosAllocation W k
        (optMmseEqualizer net tsPrev.toIosAllocation W k))⁻¹)
      (fun k ↦ optMmseEqualizer net tsPrev.toIosAllocation W k)
      g (tsMinTargetSINR net tsPrev W g) q (fun i ↦ tsTimeWeightTarget net tsPrev i)
      (fun i ↦ Complex.re (sensingLiftSig net W.toSdr g i *
        homogLift (iosThetaForTarget net tsPrev.toIosAllocation i) 1).trace) tsNext) :
    ProblemP5Feasible net W
      (fun k ↦ (mseMatrix net tsPrev.toIosAllocation W k
        (optMmseEqualizer net tsPrev.toIosAllocation W k))⁻¹)
      (fun k ↦ optMmseEqualizer net tsPrev.toIosAllocation W k)
      g (tsMinTargetSINR net tsPrev W g) (tsMinTargetSINR net tsPrev W g)
      (fun i ↦ tsTimeWeightTarget net tsPrev i)
      (fun i ↦ Complex.re (sensingLiftSig net W.toSdr g i *
        homogLift (iosThetaForTarget net tsPrev.toIosAllocation i) 1).trace) tsPrev ∧
    (∀ k : Fin net.numUsers, net.rateThreshold ≤ tsAchievableRate net tsNext W k) ∧
    tsMinTargetSINR net tsPrev W g ≤ tsMinTargetSINR net tsNext W g := by
  set qPrev := tsMinTargetSINR net tsPrev W g
  let V := fun k ↦ (mseMatrix net tsPrev.toIosAllocation W k
    (optMmseEqualizer net tsPrev.toIosAllocation W k))⁻¹
  let G := fun k ↦ optMmseEqualizer net tsPrev.toIosAllocation W k
  have hPrev : ProblemP5Feasible net W V G g qPrev qPrev (fun i ↦ tsTimeWeightTarget net tsPrev i)
      (fun i ↦ Complex.re (sensingLiftSig net W.toSdr g i *
        homogLift (iosThetaForTarget net tsPrev.toIosAllocation i) 1).trace) tsPrev := by
    refine ⟨htsPrev, fun k ↦ ?_, fun i ↦ ?_⟩
    · rw [tsWmmseConstraintRepaired_def, wmmseRateObj_at_opt]
      have hk := hRatePrev k; rw [tsAchievableRate_def] at hk; linarith
    · rw [tsDcLowerBound_self]
      have hge := (le_tsMinTargetSINRSdr_iff net tsPrev W.toSdr g).mp
        (by rw [← tsMinTargetSINR_eq_sdr]) i
      rw [tsTargetSINRSdr_def, targetSINRSdr_eq_trace_homogLift net tsPrev.toIosAllocation
        W.toSdr g i 1, ← mul_div_assoc, le_div_iff₀ (add_pos_of_nonneg_of_pos
          (re_trace_sensingLiftInterf_nonneg net tsPrev.toIosAllocation W.toSdr g i)
          (sensingNoiseCoeff_pos net (hg i)))] at hge
      linarith
  rw [ProblemP5Feasible_def] at hP5Next; rcases hP5Next with ⟨htsNext, hWmmseNext, hdcNext⟩
  exact ⟨hPrev, fun k ↦ ts_wmmse_soundness net htsNext W k
    (mseMatrix_optMmseEqualizer_posDef net tsPrev.toIosAllocation W k).inv (G k) (hWmmseNext k),
    by rw [tsMinTargetSINR_eq_sdr, le_tsMinTargetSINRSdr_iff]
       exact fun i ↦ ts_sinr_ge_of_repaired_dc net tsNext W.toSdr g (hg i) hq (hdcNext i)⟩

/-- Optimality wrapper for TS Problem (P5): whenever `(tsNext, qNext)` maximizes `q` over
`ProblemP5Feasible` around `(tsPrev, qPrev)`, `qPrev ≤ qNext` holds automatically, preserving
communication rates and non-decreasing minimum TS radar SINR. -/
theorem ts_p5_monotone_of_isMaxOn (net : IsacNetwork) (W : TxBeamformer net)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (hg : ∀ i, g i ≠ 0)
    (tsPrev tsNext : TimeSwitchSchedule net.numIos) (htsPrev : TSFeasible tsPrev)
    (hRatePrev : ∀ k : Fin net.numUsers, net.rateThreshold ≤ tsAchievableRate net tsPrev W k)
    (qNext : ℝ)
    (hP5Next : ProblemP5Feasible net W
      (fun k ↦ (mseMatrix net tsPrev.toIosAllocation W k
        (optMmseEqualizer net tsPrev.toIosAllocation W k))⁻¹)
      (fun k ↦ optMmseEqualizer net tsPrev.toIosAllocation W k)
      g (tsMinTargetSINR net tsPrev W g) qNext (fun i ↦ tsTimeWeightTarget net tsPrev i)
      (fun i ↦ Complex.re (sensingLiftSig net W.toSdr g i *
        homogLift (iosThetaForTarget net tsPrev.toIosAllocation i) 1).trace) tsNext)
    (hmax : IsMaxOn (fun p : TimeSwitchSchedule net.numIos × ℝ ↦ p.2)
      { p | ProblemP5Feasible net W
        (fun k ↦ (mseMatrix net tsPrev.toIosAllocation W k
          (optMmseEqualizer net tsPrev.toIosAllocation W k))⁻¹)
        (fun k ↦ optMmseEqualizer net tsPrev.toIosAllocation W k)
        g (tsMinTargetSINR net tsPrev W g) p.2 (fun i ↦ tsTimeWeightTarget net tsPrev i)
        (fun i ↦ Complex.re (sensingLiftSig net W.toSdr g i *
          homogLift (iosThetaForTarget net tsPrev.toIosAllocation i) 1).trace) p.1 }
      (tsNext, qNext)) :
    (∀ k : Fin net.numUsers, net.rateThreshold ≤ tsAchievableRate net tsNext W k) ∧
    tsMinTargetSINR net tsPrev W g ≤ tsMinTargetSINR net tsNext W g := by
  set qPrev := tsMinTargetSINR net tsPrev W g
  let V := fun k ↦ (mseMatrix net tsPrev.toIosAllocation W k
    (optMmseEqualizer net tsPrev.toIosAllocation W k))⁻¹
  let G := fun k ↦ optMmseEqualizer net tsPrev.toIosAllocation W k
  let aRef := fun i ↦ tsTimeWeightTarget net tsPrev i
  let bRef := fun i ↦ Complex.re (sensingLiftSig net W.toSdr g i *
    homogLift (iosThetaForTarget net tsPrev.toIosAllocation i) 1).trace
  have hPrev : ProblemP5Feasible net W V G g qPrev qPrev aRef bRef tsPrev := by
    refine ⟨htsPrev, fun k ↦ ?_, fun i ↦ ?_⟩
    · rw [tsWmmseConstraintRepaired_def, wmmseRateObj_at_opt]
      have hk := hRatePrev k; rw [tsAchievableRate_def] at hk; linarith
    · rw [tsDcLowerBound_self]
      have hge := (le_tsMinTargetSINRSdr_iff net tsPrev W.toSdr g).mp
        (by rw [← tsMinTargetSINR_eq_sdr]) i
      rw [tsTargetSINRSdr_def, targetSINRSdr_eq_trace_homogLift net tsPrev.toIosAllocation
        W.toSdr g i 1, ← mul_div_assoc, le_div_iff₀ (add_pos_of_nonneg_of_pos
          (re_trace_sensingLiftInterf_nonneg net tsPrev.toIosAllocation W.toSdr g i)
          (sensingNoiseCoeff_pos net (hg i)))] at hge
      linarith
  have hq : qPrev ≤ qNext := isMaxOn_iff.mp hmax (tsPrev, qPrev) hPrev
  exact (ts_p5_monotone net W g hg tsPrev tsNext htsPrev hRatePrev qNext hq hP5Next).2

/-! ### 3. Source Discrepancy Counterexamples for Section III.F -/

/-- Counterexample showing `tsDcLowerBoundPaper` (Eq. 904) fails `tsDcLowerBoundPaper ≤ a * b`. -/
theorem tsDcLowerBoundPaper_unsound :
    ∃ aRef bRef a b : ℝ, a * b < tsDcLowerBoundPaper aRef bRef a b :=
  ⟨1, 1, 0, 2, by rw [tsDcLowerBoundPaper_def]; norm_num⟩

private noncomputable def errataTsNetwork : IsacNetwork where
  numTx := 1; numRx := 1; iosHoriz := 1; iosVert := 1
  usersRefl := 1; usersTrans := 0; targetsRefl := 2; targetsTrans := 0
  numTx_pos := Nat.zero_lt_one; numRx_pos := Nat.zero_lt_one
  iosHoriz_pos := Nat.zero_lt_one; iosVert_pos := Nat.zero_lt_one
  users_pos := Nat.zero_lt_one; targets_pos := Nat.zero_lt_two
  rxUsers := fun _ ↦ 1; streams := fun _ ↦ 1; streams_pos := fun _ ↦ Nat.zero_lt_one
  streams_le_tx := fun _ ↦ le_rfl; streams_le_rx := fun _ ↦ le_rfl
  hRB := fun _ _ ↦ 1; hUR := fun _ _ _ ↦ 1; targetResp := fun _ _ _ ↦ 1
  rcsCoeff := fun i ↦ if i.1 = 0 then 2 else 1; userNoiseVar := fun _ ↦ 1
  userNoiseVar_pos := fun _ ↦ zero_lt_one; targetNoiseVar := fun _ ↦ 1
  targetNoiseVar_pos := fun _ ↦ zero_lt_one; maxPower := 1; maxPower_pos := zero_lt_one
  rateThreshold := 1 / 4

private lemma sum_fin_one {n : ℕ} {α : Type*} [AddCommMonoid α] (hn : n = 1)
    (f : Fin n → α) : ∑ x : Fin n, f x = f ⟨0, by omega⟩ :=
  Finset.sum_eq_single ⟨0, by omega⟩
    (fun b _ hb ↦ absurd (Fin.ext (by omega)) hb) (fun h ↦ absurd (Finset.mem_univ _) h)

private lemma ts_feasible_const_zero {N : ℕ} {lR lT : ℝ} (hR : 0 ≤ lR) (hT : 0 ≤ lT)
    (hsum : lR + lT = 1) : TSFeasible ⟨lR, lT, (fun _ : Fin N ↦ 0), (fun _ : Fin N ↦ 0)⟩ :=
  (TSFeasible_iff _).mpr ⟨hR, by linarith, hT, by linarith, hsum,
    fun _ ↦ ⟨le_rfl, mul_pos two_pos Real.pi_pos, le_rfl, mul_pos two_pos Real.pi_pos⟩⟩

/-- Counterexample showing Eq. (893) (`tsWmmseConstraintPaper`) does not imply
`R_th ≤ R_k^{TS}`. -/
theorem tsWmmseConstraintPaper_unsound :
    ∃ (net : IsacNetwork) (ts : TimeSwitchSchedule net.numIos) (W : TxBeamformer net)
      (k : Fin net.numUsers)
      (V : Matrix (Fin (net.streams k)) (Fin (net.streams k)) ℂ)
      (G : Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ),
      TSFeasible ts ∧ V.PosDef ∧ tsWmmseConstraintPaper net ts W k V G ∧
        tsAchievableRate net ts W k < net.rateThreshold := by
  let ts : TimeSwitchSchedule errataTsNetwork.numIos := ⟨1 / 4, 3 / 4, fun _ ↦ 0, fun _ ↦ 0⟩
  let W : TxBeamformer errataTsNetwork := ⟨fun _ ↦ 0, fun _ ↦ 0⟩
  let k : Fin errataTsNetwork.numUsers := ⟨0, Nat.zero_lt_one⟩
  let V : Matrix (Fin (errataTsNetwork.streams k)) (Fin (errataTsNetwork.streams k)) ℂ :=
    (1 / 4 : ℝ) • 1
  let G : Matrix (Fin (errataTsNetwork.streams k)) (Fin (errataTsNetwork.rxUsers k)) ℂ := 0
  refine ⟨errataTsNetwork, ts, W, k, V, G, ts_feasible_const_zero (by norm_num) (by norm_num)
    (by norm_num), Matrix.PosDef.one.smul (by norm_num), ?_, ?_⟩
  · have hw := wmmseRateObj_eq_trace_homogLift_one errataTsNetwork ts.toIosAllocation W k V G
    have hmse : mseMatrix errataTsNetwork ts.toIosAllocation W k G = 1 := by
      rw [mseMatrix_def]; simp [G]
    rw [wmmseRateObj_def, hmse, Matrix.mul_one] at hw
    have htr : Complex.re V.trace = 1 / 4 := by
      change Complex.re (((1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).trace) = 1 / 4; simp
    have hVdet : Complex.re V.det = 1 / 4 := by
      change Complex.re (((1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).det) = 1 / 4; simp
    have hlam : tsTimeWeightUser errataTsNetwork ts k = 1 / 4 := by
      rw [tsTimeWeightUser_def, ite_eq_left_iff.mpr (by intro h; exact absurd Nat.zero_lt_one h)]
    have hlog : -Real.log (1 / 4 : ℝ) = 2 * Real.log 2 := by
      rw [one_div, Real.log_inv, neg_neg, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
        Real.log_pow, Nat.cast_ofNat]
    have hlog2 : Real.log 2 < 1 :=
      (Real.log_lt_sub_one_of_pos zero_lt_two (by norm_num)).trans_eq (by norm_num)
    have hst : (errataTsNetwork.streams k : ℝ) = 1 := by change ((1 : ℕ) : ℝ) = 1; norm_num
    have hrth : errataTsNetwork.rateThreshold = 1 / 4 := rfl
    rw [tsWmmseConstraintPaper_def, hVdet, hlam, hst, hrth]; linarith
  · have hr : achievableRate errataTsNetwork ts.toIosAllocation W k = 0 := by
      rw [achievableRate_def, InformationTheory.mimoInstCapacityNats_def]
      have hW0 : W.comm k = 0 := rfl; simp [hW0]
    have hrth : errataTsNetwork.rateThreshold = 1 / 4 := rfl
    rw [tsAchievableRate_def, hr, hrth, mul_zero]; norm_num

/-- Counterexample showing Eq. (894) (`λ_{S_O(i)}` scaling `p31TargetMargin * c_i`) fails
soundness for `tsTargetSINRSdr` when `λ < 1` and same-sector clutter is nonzero. -/
theorem tsPaperEq894_unsound :
    ∃ (net : IsacNetwork) (ts : TimeSwitchSchedule net.numIos) (W : SdrTxBeamformer net)
      (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (i : Fin net.numTargets)
      (q q' aRef bRef : ℝ), 0 ≤ q ∧ q ≤ q' ∧ TSFeasible ts ∧ g i ≠ 0 ∧
      q' * sensingNoiseCoeff net g i ≤
        tsDcLowerBound aRef bRef (tsTimeWeightTarget net ts i)
          (p31TargetMargin net W g q ts.toIosAllocation i * sensingNoiseCoeff net g i) ∧
      tsTargetSINRSdr net ts W g i < q := by
  let ts : TimeSwitchSchedule errataTsNetwork.numIos := ⟨1 / 2, 1 / 2, fun _ ↦ 0, fun _ ↦ 0⟩
  let W0 : TxBeamformer errataTsNetwork := ⟨fun _ _ _ ↦ 1, fun _ _ ↦ 0⟩
  let W := W0.toSdr
  let g : Fin errataTsNetwork.numTargets → (Fin errataTsNetwork.numRx → ℂ) := fun _ _ ↦ 1
  let i : Fin errataTsNetwork.numTargets := ⟨0, Nat.zero_lt_two⟩
  let i1 : Fin errataTsNetwork.numTargets := ⟨1, Nat.one_lt_two⟩
  have hku : errataTsNetwork.numUsers = 1 := rfl; have htx : errataTsNetwork.numTx = 1 := rfl
  have hrx : errataTsNetwork.numRx = 1 := rfl; have hio : errataTsNetwork.numIos = 1 := rfl
  have hst : errataTsNetwork.streams ⟨0, errataTsNetwork.users_pos⟩ = 1 := rfl
  have htot (a b : Fin errataTsNetwork.numTx) : W.totalCov a b = 1 := by
    rw [SdrTxBeamformer.totalCov_def, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply,
      sum_fin_one hku, sum_fin_one htx, TxBeamformer.toSdr_commCov, TxBeamformer.toSdr_sensingCov,
      Matrix.mul_apply, sum_fin_one hst, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply]
    simp [W0]
  have hs (t : Fin errataTsNetwork.numTargets) : errataTsNetwork.targetSide t = .reflective := by
    rw [IsacNetwork.targetSide_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd t.isLt h
  have hS (o : Fin errataTsNetwork.numTargets) (a : Fin errataTsNetwork.numRx)
      (b : Fin errataTsNetwork.numTx) :
      sensingChannel errataTsNetwork ts.toIosAllocation o a b = 1 := by
    have hresp : ∀ m, errataTsNetwork.targetResp o a m = 1 := fun _ ↦ rfl
    have hhRB : ∀ m, errataTsNetwork.hRB m b = 1 := fun _ ↦ rfl
    rw [sensingChannel_def, iosMatrix_eq_diagonal_iosTheta, hs o, iosTheta_reflective,
      Matrix.mul_apply, sum_fin_one hio, Matrix.mul_apply, sum_fin_one hio, Matrix.diagonal_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hresp, hhRB]; simp [thetaR_apply, ts]
  have hquad (o : Fin errataTsNetwork.numTargets) : Complex.re (star (g i) ⬝ᵥ
      ((sensingChannel errataTsNetwork ts.toIosAllocation o * W.totalCov *
        (sensingChannel errataTsNetwork ts.toIosAllocation o)ᴴ) *ᵥ g i)) = 1 := by
    rw [dotProduct, sum_fin_one hrx, Matrix.mulVec, dotProduct, sum_fin_one hrx, Matrix.mul_apply,
      sum_fin_one htx, Matrix.mul_apply, sum_fin_one htx, Matrix.conjTranspose_apply, hS o, htot]
    simp [g]
  have hother : errataTsNetwork.sameSectorTargets i = {i1} := by
    ext o; rw [IsacNetwork.mem_sameSectorTargets, Finset.mem_singleton, hs o, hs i,
      eq_self_iff_true, and_true]; fin_cases o <;> simp [i, i1, Fin.ext_iff]
  have hsig : targetSignalPower errataTsNetwork ts.toIosAllocation W g i = 4 := by
    rw [targetSignalPower_def, hquad i, show errataTsNetwork.rcsCoeff i = 2 from rfl]; norm_num
  have hinterf : targetInterfPower errataTsNetwork ts.toIosAllocation W g i = 1 := by
    rw [targetInterfPower_def, hother, Finset.sum_singleton, hquad i1,
      show errataTsNetwork.rcsCoeff i1 = 1 from rfl]; norm_num
  have hlam : tsTimeWeightTarget errataTsNetwork ts i = 1 / 2 := by
    rw [tsTimeWeightTarget_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd Nat.zero_lt_two h
  have hc : sensingNoiseCoeff errataTsNetwork g i = 1 := by
    rw [sensingNoiseCoeff_def, sum_fin_one hrx,
      show errataTsNetwork.targetNoiseVar i = 1 from rfl]; simp [g]
  have hnoise : targetNoisePower errataTsNetwork g i = 1 := by
    rw [targetNoisePower_def, sum_fin_one hrx,
      show errataTsNetwork.targetNoiseVar i = 1 from rfl]; simp [g]
  refine ⟨errataTsNetwork, ts, W, g, i, 5 / 4, 11 / 8, 1 / 2, 11 / 4, by norm_num, by norm_num,
    ts_feasible_const_zero (by norm_num) (by norm_num) (by norm_num),
    fun h0 ↦ by have := congrFun h0 ⟨0, Nat.zero_lt_one⟩; simp [g] at this, ?_, ?_⟩
  · have hmargin : p31TargetMargin errataTsNetwork W g (5 / 4) ts.toIosAllocation i *
        sensingNoiseCoeff errataTsNetwork g i = 11 / 4 := by
      rw [p31TargetMargin_def, div_mul_cancel₀ _ (by rw [hc]; exact one_ne_zero),
        Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re,
        smul_eq_mul, Complex.re_ofReal_mul, re_trace_sensingLiftSig_mul_homogLift,
        re_trace_sensingLiftInterf_mul_homogLift, ← targetSignalPower_def,
        ← targetInterfPower_def, hsig, hinterf]
      norm_num
    rw [hmargin, hc, hlam, tsDcLowerBound_self]; norm_num
  · rw [tsTargetSINRSdr_eq_div, hlam, hsig, hinterf, hnoise]; norm_num

end
end Papers.arxiv_2307_06605
