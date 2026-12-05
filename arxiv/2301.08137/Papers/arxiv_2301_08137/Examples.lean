module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Meggendorfer, "Correct Approximation
   of Stationary Distributions", arXiv:2301.08137 (v1), https://arxiv.org/abs/2301.08137v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08137.StationaryDecomposition
public import TauCeti.Probability.MarkovChain.Examples.Cycle

/-!
# Illustrative Markov Chain Examples and Counterexamples

This module formalizes the three illustrative Markov chain examples from Section 2
(`2_preliminaries.tex`, lines 122–146 and 176–179), Section 5 (`5_experiments.tex`,
lines 47–84), and Appendix A.1 (`9_appendix.tex`, lines 5–41) of Tobias Meggendorfer,
*Correct Approximation of Stationary Distributions* (`arXiv:2301.08137v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2301_08137.fig1Kernel`, `bsccs_fig1Kernel`, `stationaryDist_fig1Kernel`:
  the 4-state Markov chain of Figure 1 (`fig:steady_state_example`), its BSCCs `{1}` and
  `{2, 3}`, reachability probabilities `1 / 2`, and stationary distribution
  `![0, 1/2, 1/12, 5/12]`.
* `Papers.arxiv_2301_08137.fig2Kernel`, `fig2Stationary`, `stationaryDist_fig2Kernel`:
  the parameterized 4-state unichain of Figure 2 (`fig:power_method_error`), its BSCC/aperiodicity
  proofs, exact stationary distribution for all `0 < e < 1 / 2`, PRISM one-step residual bound
  `≤ e / 3` at `fig2QuasiDist = ![1/3, 1/6, 1/6, 1/3]` with error `> 1 / 10`, and correction of
  the swapped coordinates in `5_experiments.tex`.
* `Papers.arxiv_2301_08137.transMatrix_cycleKernel_two`, `period_cycleKernel_two`,
  `not_exists_tendsto_stepProb_cycleKernel_two`, `stationaryDist_cycleKernel_two`,
  `tendsto_stepProb_lazyKernel_cycleKernel_two`: the 2-state periodic cycle chain of Figure 3
  (`fig:periodic`) and convergence after `α`-lazy damping.

## Source correspondence

* `2_preliminaries.tex` lines 122–146, 176–179 (`fig:steady_state_example`).
* `5_experiments.tex` lines 47–84 (`fig:power_method_error`).
* `9_appendix.tex` lines 5–41 (`fig:periodic`, `app:periodic`).

## Formalization Notes

* In `5_experiments.tex` line 80 (`fig:power_method_error`), the stationary distribution on the
  left-to-right states `(s₁, s₂, s₃, s₄)` is reported as `≈ (1/9, 2/9, 4/9, 2/9)`; the exact
  stationary distribution tends to `(4/9, 2/9, 1/9, 2/9)` as `e → 0⁺`, and similarly the
  quasi-stationary fixed-mass vector with `1/2` on each pair is `(1/3, 1/6, 1/6, 1/3)` rather
  than `(1/6, 1/6, 1/3, 1/3)` (`5_experiments.tex` line 79). Both claims are refuted here under
  standard Lean axioms.
-/

public section

namespace Papers.arxiv_2301_08137

open MeasureTheory ProbabilityTheory Filter Set Topology Matrix
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal

section Helpers

private theorem isClosedSet_of_forall_transProb_eq_zero {S : Type*} [Finite S]
    [MeasurableSpace S] {κ : Kernel S S} [IsFiniteKernel κ]
    {R : Set S} (hR : ∀ x ∈ R, ∀ y ∉ R, transProb κ x y = 0) : κ.IsClosedSet R := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  rw [Kernel.isClosedSet_def]; intro x hx
  have hcompl : Rᶜ = ⋃ y ∈ Finset.univ.filter (fun y ↦ y ∉ R), ({y} : Set S) := by ext y; simp
  rw [hcompl]
  refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun y hy ↦ ?_
  have htp := hR x hx y (Finset.mem_filter.mp hy).2
  rwa [transProb_apply, Measure.real_def, ENNReal.toReal_eq_zero_iff,
    or_iff_left (measure_ne_top _ _)] at htp

private theorem posReaches_of_transProb_pos {S : Type*} [MeasurableSpace S] {κ : Kernel S S}
    {x y : S} (h : 0 < transProb κ x y) : PosReaches κ x y := by
  rw [posReaches_iff]; refine ⟨1, Nat.one_pos, ?_⟩; rw [pow_one]
  by_contra! h0
  have h0' : κ x {y} = 0 := nonpos_iff_eq_zero.mp h0
  rw [transProb_apply, Measure.real_def, h0', ENNReal.toReal_zero] at h; exact lt_irrefl 0 h

private theorem isBSCC_of_isStronglyConnected_closed {S : Type*} [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {κ : Kernel S S} {R : Set S} (hne : R.Nonempty)
    (hconn : ∀ s ∈ R, ∀ s' ∈ R, PosReaches κ s s') (hclosed : κ.IsClosedSet R) : IsBSCC κ R := by
  rw [isBSCC_iff, isSCC_iff, isStronglyConnectedSet_iff]
  refine ⟨⟨⟨hne, hconn⟩, fun C' hC' hsub ↦ Set.Subset.antisymm (fun z hz ↦ ?_) hsub⟩, hclosed⟩
  obtain ⟨x, hx⟩ := hne
  exact hclosed.mem_of_reaches (DiscreteMeasurableSpace.forall_measurableSet R) hx
    ((isStronglyConnectedSet_iff κ C').mp hC' |>.2 x (hsub hx) z hz).reaches

end Helpers

/-! ### 1. Figure 1: Multi-BSCC Example (`fig:steady_state_example`) -/

section Figure1

/-- One-step transition probabilities for Figure 1 (`fig:steady_state_example`), with state
encoding `0 = s`, `1 = p`, `2 = q₁`, `3 = q₂`. -/
noncomputable def fig1Row (s : Fin 4) : Fin 4 → ℝ :=
  match s with
  | 0 => ![0, 1 / 2, 1 / 2, 0]
  | 1 => ![0, 1, 0, 0]
  | 2 => ![0, 0, 1 / 2, 1 / 2]
  | 3 => ![0, 0, 1 / 10, 9 / 10]

theorem fig1Row_def : fig1Row = fun s : Fin 4 ↦
    match s with
    | 0 => ![0, 1 / 2, 1 / 2, 0] | 1 => ![0, 1, 0, 0]
    | 2 => ![0, 0, 1 / 2, 1 / 2] | 3 => ![0, 0, 1 / 10, 9 / 10] := by rfl
@[simp, grind =] theorem fig1Row_zero : fig1Row 0 = ![0, 1 / 2, 1 / 2, 0] := by rfl
@[simp, grind =] theorem fig1Row_one : fig1Row 1 = ![0, 1, 0, 0] := by rfl
@[simp, grind =] theorem fig1Row_two : fig1Row 2 = ![0, 0, 1 / 2, 1 / 2] := by rfl
@[simp, grind =] theorem fig1Row_three : fig1Row 3 = ![0, 0, 1 / 10, 9 / 10] := by rfl

theorem isProbDist_fig1Row (s : Fin 4) : IsProbDist (fig1Row s) := by
  refine ⟨fun s' ↦ ?_, ?_⟩
  · fin_cases s <;> fin_cases s' <;> simp; norm_num
  · fin_cases s <;> simp [Fin.sum_univ_four] <;> norm_num

/-- Transition kernel of the 4-state Markov chain in Figure 1 (`fig:steady_state_example`). -/
noncomputable def fig1Kernel : Kernel (Fin 4) (Fin 4) :=
  Kernel.ofPMF fun s ↦ (isProbDist_fig1Row s).toPMF
theorem fig1Kernel_def :
    fig1Kernel = Kernel.ofPMF fun s ↦ (isProbDist_fig1Row s).toPMF := by rfl
instance instIsMarkovKernelFig1Kernel : IsMarkovKernel fig1Kernel := by
  rw [fig1Kernel_def]; infer_instance
theorem transProb_fig1Kernel (s s' : Fin 4) : transProb fig1Kernel s s' = fig1Row s s' := by
  rw [fig1Kernel_def, transProb_ofPMF, IsProbDist.toReal_toPMF_apply]
@[simp, grind =] theorem fig1Kernel_apply_singleton (s s' : Fin 4) :
    fig1Kernel s {s'} = ENNReal.ofReal (fig1Row s s') := by
  rw [fig1Kernel_def, Kernel.ofPMF_apply_singleton, IsProbDist.toPMF_apply]
@[simp, grind =] theorem fig1Kernel_real_singleton (s s' : Fin 4) :
    (fig1Kernel s).real {s'} = fig1Row s s' := by
  rw [← transProb_apply, transProb_fig1Kernel]

theorem isClosedSet_fig1_p : fig1Kernel.IsClosedSet ({1} : Set (Fin 4)) := by
  refine isClosedSet_of_forall_transProb_eq_zero fun x hx y hy ↦ ?_
  rw [Set.mem_singleton_iff] at hx hy; subst hx; fin_cases y <;> simp_all

theorem isClosedSet_fig1_q : fig1Kernel.IsClosedSet ({2, 3} : Set (Fin 4)) := by
  refine isClosedSet_of_forall_transProb_eq_zero fun x hx y hy ↦ ?_
  fin_cases x <;> fin_cases y <;> simp_all

private theorem isClosedSet_fig1_sink : fig1Kernel.IsClosedSet ({1, 2, 3} : Set (Fin 4)) := by
  refine isClosedSet_of_forall_transProb_eq_zero fun x hx y hy ↦ ?_
  fin_cases x <;> fin_cases y <;> simp_all

private theorem not_posReaches_fig1_zero (x : Fin 4) : ¬ PosReaches fig1Kernel x 0 := by
  rw [posReaches_iff]; rintro ⟨n, hn0, hn⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
  rw [Nat.succ_eq_one_add, Kernel.pow_add_apply_singleton, pow_one, tsum_fintype] at hn
  have hex : ∃ c : Fin 4, 0 < fig1Kernel x {c} ∧ 0 < (fig1Kernel ^ m) c {0} := by
    by_contra! hall
    have hsum : ∑ c : Fin 4, fig1Kernel x {c} * (fig1Kernel ^ m) c {0} = 0 :=
      Finset.sum_eq_zero fun c _ ↦ by
        rcases eq_or_ne (fig1Kernel x {c}) 0 with h1 | h1
        · simp [h1]
        · exact mul_eq_zero_of_right _ (nonpos_iff_eq_zero.mp (hall c (pos_iff_ne_zero.mpr h1)))
    rw [hsum] at hn; exact lt_irrefl 0 hn
  obtain ⟨c, hxc, hc0⟩ := hex
  have hc_sink : c ∈ ({1, 2, 3} : Set (Fin 4)) := by
    have htp : 0 < (fig1Kernel x).real {c} := ENNReal.toReal_pos hxc.ne' (measure_ne_top _ _)
    fin_cases x <;> fin_cases c <;> simp_all
  have hmem0 := isClosedSet_fig1_sink.mem_of_reaches
    (DiscreteMeasurableSpace.forall_measurableSet _) hc_sink
    ((Kernel.reaches_def c 0).mpr ⟨m, hc0⟩)
  simp at hmem0

/-- The singleton `{1}` (state `p`) is a BSCC of `fig1Kernel`. -/
theorem isBSCC_fig1_p : IsBSCC fig1Kernel ({1} : Set (Fin 4)) := by
  refine isBSCC_of_isStronglyConnected_closed ⟨1, rfl⟩ (fun s hs s' hs' ↦ ?_) isClosedSet_fig1_p
  rw [Set.mem_singleton_iff] at hs hs'; subst hs hs'
  exact posReaches_of_transProb_pos (by simp)

/-- The set `{2, 3}` (states `q₁, q₂`) is a BSCC of `fig1Kernel`. -/
theorem isBSCC_fig1_q : IsBSCC fig1Kernel ({2, 3} : Set (Fin 4)) := by
  refine isBSCC_of_isStronglyConnected_closed ⟨2, Or.inl rfl⟩ (fun s hs s' hs' ↦ ?_)
    isClosedSet_fig1_q
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hs hs'
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl
  all_goals
    refine posReaches_of_transProb_pos ?_
    rw [transProb_fig1Kernel]; simp

/-- Exact set of BSCCs of Figure 1: `{{1}, {2, 3}}`. -/
theorem bsccs_fig1Kernel :
    bsccs fig1Kernel = {({1} : Finset (Fin 4)), ({2, 3} : Finset (Fin 4))} := by
  ext R; rw [mem_bsccs_iff]
  constructor
  · intro hR
    obtain ⟨x, hx⟩ := hR.nonempty
    have hfin (T : Finset (Fin 4)) (hT : IsBSCC fig1Kernel (T : Set (Fin 4))) (y : Fin 4)
        (hy : y ∈ T) (hyR : y ∈ R) : R = T := by
      have heq := hR.eq_of_not_disjoint hT (Set.not_disjoint_iff.mpr ⟨y, hyR, hy⟩)
      ext z; simpa using congr_arg (z ∈ ·) heq
    fin_cases x
    · exact absurd (((isStronglyConnectedSet_iff fig1Kernel _).mp
        ((isSCC_iff fig1Kernel _).mp (isBSCC_iff fig1Kernel _ |>.mp hR).1).1).2 0 hx 0 hx)
        (not_posReaches_fig1_zero 0)
    · simp [hfin {1} (by simpa using isBSCC_fig1_p) 1 (by decide) (by simpa using hx)]
    · simp [hfin {2, 3} (by simpa using isBSCC_fig1_q) 2 (by decide) (by simpa using hx)]
    · simp [hfin {2, 3} (by simpa using isBSCC_fig1_q) 3 (by decide) (by simpa using hx)]
  · intro hR
    rcases Finset.mem_insert.mp hR with rfl | hR'
    · simpa using isBSCC_fig1_p
    · rw [Finset.mem_singleton.mp hR']; simpa using isBSCC_fig1_q

/-- Reachability probability from `0` (`s`) to BSCC `{1}` (`{p}`) in Figure 1 is `1 / 2`. -/
theorem reachProb_fig1Kernel_p : reachProb fig1Kernel ({1} : Set (Fin 4)) 0 = 1 / 2 := by
  let f : Fin 4 → ℝ := ![1 / 2, 1, 0, 0]
  have h23 {s : Fin 4} (hs : s ∈ ({2, 3} : Set (Fin 4))) :
      s ∈ cannotReachSet fig1Kernel ({1} : Set (Fin 4)) :=
    (mem_cannotReachSet_iff _ _ _).mpr fun ⟨t, ht, hreach⟩ ↦ by
      have hmem := isClosedSet_fig1_q.mem_of_reaches
        (DiscreteMeasurableSpace.forall_measurableSet _) hs hreach
      rw [Set.mem_singleton_iff.mp ht] at hmem; simp at hmem
  have h0_reach : (0 : Fin 4) ∉ cannotReachSet fig1Kernel ({1} : Set (Fin 4)) :=
    fun h0 ↦ (mem_cannotReachSet_iff _ _ _).mp h0 ⟨1, Set.mem_singleton 1,
      (posReaches_of_transProb_pos (by simp : 0 < transProb fig1Kernel 0 1)).reaches⟩
  have hfix : ∀ s : Fin 4, reachBellmanOp fig1Kernel ({1} : Set (Fin 4)) f s = f s := fun s ↦ by
    rcases (by fin_cases s <;> decide : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl
    · rw [reachBellmanOp_of_notMem _ _ _ (by decide) h0_reach, expectedStep_apply,
        Fin.sum_univ_four]; simp [f]
    · rw [reachBellmanOp_of_mem _ ({1} : Set (Fin 4)) _ (Set.mem_singleton (1 : Fin 4))]; rfl
    · rw [reachBellmanOp_of_mem_cannotReachSet _ _ _ (h23 (Or.inl rfl))]; rfl
    · rw [reachBellmanOp_of_mem_cannotReachSet _ _ _ (h23 (Or.inr rfl))]; rfl
  have heq := (reachProb_is_unique_fixpoint fig1Kernel ({1} : Set (Fin 4)) f).mp hfix
  simpa [f] using congr_fun heq.symm 0

/-- Reachability probability from `0` (`s`) to BSCC `{2, 3}` (`{q₁, q₂}`) in Figure 1 is
`1 / 2`. -/
theorem reachProb_fig1Kernel_q : reachProb fig1Kernel ({2, 3} : Set (Fin 4)) 0 = 1 / 2 := by
  have hsum := sum_bsccs_reachProb_eq_one fig1Kernel 0
  rw [bsccs_fig1Kernel, Finset.sum_pair (by decide)] at hsum
  simp only [Finset.coe_singleton, Finset.coe_insert] at hsum
  linarith [reachProb_fig1Kernel_p]

/-- Unique stationary distribution of BSCC `{1}` (`{p}`) in Figure 1 is `![0, 1, 0, 0]`. -/
theorem bsccStationary_fig1Kernel_p :
    bsccStationary fig1Kernel isBSCC_fig1_p = ![0, 1, 0, 0] := by
  let π₁ : Fin 4 → ℝ := ![0, 1, 0, 0]
  have hprob : IsProbDist π₁ :=
    ⟨fun s ↦ by fin_cases s <;> simp [π₁], by simp [π₁, Fin.sum_univ_four]⟩
  have hstat : IsStationaryMeasure (transMatrix fig1Kernel) π₁ := by
    rw [isStationaryMeasure_iff]; ext s
    fin_cases s <;> simp [π₁, vecMul, dotProduct, Fin.sum_univ_four]
  have hsupp : ∀ s ∉ ({1} : Set (Fin 4)), π₁ s = 0 := fun s hs ↦ by
    fin_cases s <;> simp_all [π₁]
  exact (eq_bsccStationary_of_isProbDist_of_isStationaryMeasure isBSCC_fig1_p hprob hstat
    hsupp).symm

/-- Unique stationary distribution of BSCC `{2, 3}` (`{q₁, q₂}`) in Figure 1 is
`![0, 0, 1 / 6, 5 / 6]`. -/
theorem bsccStationary_fig1Kernel_q :
    bsccStationary fig1Kernel isBSCC_fig1_q = ![0, 0, 1 / 6, 5 / 6] := by
  let π₂ : Fin 4 → ℝ := ![0, 0, 1 / 6, 5 / 6]
  have hprob : IsProbDist π₂ := by
    refine ⟨fun s ↦ ?_, by simp [π₂, Fin.sum_univ_four]; norm_num⟩
    fin_cases s <;> simp [π₂]; norm_num
  have hstat : IsStationaryMeasure (transMatrix fig1Kernel) π₂ := by
    rw [isStationaryMeasure_iff]; ext s
    fin_cases s <;> simp [π₂, vecMul, dotProduct, Fin.sum_univ_four] <;> norm_num
  have hsupp : ∀ s ∉ ({2, 3} : Set (Fin 4)), π₂ s = 0 := fun s hs ↦ by
    fin_cases s <;> simp_all [π₂]
  exact (eq_bsccStationary_of_isProbDist_of_isStationaryMeasure isBSCC_fig1_q hprob hstat
    hsupp).symm

/-- Stationary distribution of Figure 1 starting from `0` (`s`) is
`![0, 1 / 2, 1 / 12, 5 / 12]` (`fig:steady_state_example`). -/
theorem stationaryDist_fig1Kernel :
    stationaryDist fig1Kernel 0 = ![0, 1 / 2, 1 / 12, 5 / 12] := by
  ext s; rw [stationaryDist_eq_sum_bsccs]
  let g (R : Finset (Fin 4)) : ℝ :=
    if R = {1} then reachProb fig1Kernel ({1} : Set (Fin 4)) 0 *
      bsccStationary fig1Kernel isBSCC_fig1_p s
    else if R = {2, 3} then reachProb fig1Kernel ({2, 3} : Set (Fin 4)) 0 *
      bsccStationary fig1Kernel isBSCC_fig1_q s
    else 0
  have hcongr (R : {x : Finset (Fin 4) // x ∈ bsccs fig1Kernel}) :
      reachProb fig1Kernel (R.1 : Set (Fin 4)) 0 *
        bsccStationary fig1Kernel ((mem_bsccs_iff fig1Kernel R.1).mp R.2) s = g R.1 := by
    obtain ⟨R, hR⟩ := R
    rcases Finset.mem_insert.mp (bsccs_fig1Kernel ▸ hR) with rfl | h23
    · simp [g]
    · obtain rfl := Finset.mem_singleton.mp h23
      simp [g, show ({2, 3} : Finset (Fin 4)) ≠ {1} by decide]
  simp_rw [hcongr]
  rw [Finset.sum_attach (bsccs fig1Kernel) g, bsccs_fig1Kernel, Finset.sum_pair (by decide)]
  simp only [g, ite_true, show ({2, 3} : Finset (Fin 4)) ≠ {1} by decide, ite_false,
    reachProb_fig1Kernel_p, reachProb_fig1Kernel_q, bsccStationary_fig1Kernel_p,
    bsccStationary_fig1Kernel_q]
  have hvec : ∀ i : Fin 4, (1 / 2 : ℝ) * ![0, 1, 0, 0] i +
      (1 / 2 : ℝ) * ![0, 0, 1 / 6, 5 / 6] i = ![0, 1 / 2, 1 / 12, 5 / 12] i := by
    intro i; fin_cases i <;> norm_num
  exact hvec s

end Figure1

/-! ### 2. Figure 2: PRISM Power-Method Counterexample (`fig:power_method_error`) -/

section Figure2

/-- One-step transition probabilities for Figure 2 (`fig:power_method_error`), with left-to-right
states `0 = s₁`, `1 = s₂`, `2 = s₃`, `3 = s₄`. -/
noncomputable def fig2Row (e : ℝ) (s : Fin 4) : Fin 4 → ℝ :=
  match s with
  | 0 => ![1 / 2, 1 / 2, 0, 0]
  | 1 => ![1 - e, 0, e, 0]
  | 2 => ![0, 2 * e, 0, 1 - 2 * e]
  | 3 => ![0, 0, 1 / 2, 1 / 2]

theorem fig2Row_def (e : ℝ) : fig2Row e = fun s : Fin 4 ↦
    match s with
    | 0 => ![1 / 2, 1 / 2, 0, 0] | 1 => ![1 - e, 0, e, 0]
    | 2 => ![0, 2 * e, 0, 1 - 2 * e] | 3 => ![0, 0, 1 / 2, 1 / 2] := by rfl
@[simp, grind =] theorem fig2Row_zero (e : ℝ) : fig2Row e 0 = ![1 / 2, 1 / 2, 0, 0] := by rfl
@[simp, grind =] theorem fig2Row_one (e : ℝ) : fig2Row e 1 = ![1 - e, 0, e, 0] := by rfl
@[simp, grind =] theorem fig2Row_two (e : ℝ) : fig2Row e 2 = ![0, 2 * e, 0, 1 - 2 * e] := by rfl
@[simp, grind =] theorem fig2Row_three (e : ℝ) : fig2Row e 3 = ![0, 0, 1 / 2, 1 / 2] := by rfl

theorem isProbDist_fig2Row {e : ℝ} (he₀ : 0 ≤ e) (he₁ : e ≤ 1 / 2) (s : Fin 4) :
    IsProbDist (fig2Row e s) := by
  refine ⟨fun s' ↦ ?_, ?_⟩
  · fin_cases s <;> fin_cases s' <;> simp <;> linarith
  · fin_cases s <;> simp [Fin.sum_univ_four] <;> ring

/-- Transition kernel of the parameterized 4-state unichain in Figure 2
(`fig:power_method_error`). -/
noncomputable def fig2Kernel (e : ℝ) (he₀ : 0 < e) (he₁ : e < 1 / 2) : Kernel (Fin 4) (Fin 4) :=
  Kernel.ofPMF fun s ↦ (isProbDist_fig2Row he₀.le he₁.le s).toPMF
theorem fig2Kernel_def (e : ℝ) (he₀ : 0 < e) (he₁ : e < 1 / 2) : fig2Kernel e he₀ he₁ =
    Kernel.ofPMF fun s ↦ (isProbDist_fig2Row he₀.le he₁.le s).toPMF := by rfl
instance instIsMarkovKernelFig2Kernel (e : ℝ) (he₀ : 0 < e) (he₁ : e < 1 / 2) :
    IsMarkovKernel (fig2Kernel e he₀ he₁) := by rw [fig2Kernel_def]; infer_instance
theorem transProb_fig2Kernel {e : ℝ} (he₀ : 0 < e) (he₁ : e < 1 / 2) (s s' : Fin 4) :
    transProb (fig2Kernel e he₀ he₁) s s' = fig2Row e s s' := by
  rw [fig2Kernel_def, transProb_ofPMF, IsProbDist.toReal_toPMF_apply]
@[simp, grind =] theorem fig2Kernel_apply_singleton {e : ℝ} (he₀ : 0 < e) (he₁ : e < 1 / 2)
    (s s' : Fin 4) : fig2Kernel e he₀ he₁ s {s'} = ENNReal.ofReal (fig2Row e s s') := by
  rw [fig2Kernel_def, Kernel.ofPMF_apply_singleton, IsProbDist.toPMF_apply]
@[simp, grind =] theorem fig2Kernel_real_singleton {e : ℝ} (he₀ : 0 < e) (he₁ : e < 1 / 2)
    (s s' : Fin 4) : (fig2Kernel e he₀ he₁ s).real {s'} = fig2Row e s s' := by
  rw [← transProb_apply, transProb_fig2Kernel]

private theorem posReaches_fig2Kernel {e : ℝ} (he₀ : 0 < e) (he₁ : e < 1 / 2) (s s' : Fin 4) :
    PosReaches (fig2Kernel e he₀ he₁) s s' := by
  let κ := fig2Kernel e he₀ he₁
  have h00 : PosReaches κ 0 0 := posReaches_of_transProb_pos (by simp [κ])
  have h01 : PosReaches κ 0 1 := posReaches_of_transProb_pos (by simp [κ])
  have h12 : PosReaches κ 1 2 := posReaches_of_transProb_pos (by simp [κ, he₀])
  have h23 : PosReaches κ 2 3 := posReaches_of_transProb_pos (by simp [κ]; linarith)
  have h10 : PosReaches κ 1 0 := posReaches_of_transProb_pos (by simp [κ]; linarith)
  have h21 : PosReaches κ 2 1 := posReaches_of_transProb_pos (by simp [κ]; linarith)
  have h32 : PosReaches κ 3 2 := posReaches_of_transProb_pos (by simp [κ])
  have hs0 : PosReaches κ s 0 := by
    fin_cases s; exacts [h00, h10, h21.trans h10, h32.trans (h21.trans h10)]
  have h0s' : PosReaches κ 0 s' := by
    fin_cases s'; exacts [h00, h01, h01.trans h12, h01.trans (h12.trans h23)]
  exact hs0.trans h0s'

/-- The entire state space `Set.univ : Set (Fin 4)` is a BSCC of `fig2Kernel`. -/
theorem isBSCC_fig2Kernel_univ {e : ℝ} (he₀ : 0 < e) (he₁ : e < 1 / 2) :
    IsBSCC (fig2Kernel e he₀ he₁) Set.univ := by
  refine isBSCC_of_isStronglyConnected_closed ⟨0, Set.mem_univ 0⟩
    (fun s _ s' _ ↦ posReaches_fig2Kernel he₀ he₁ s s') ?_
  rw [Kernel.isClosedSet_def]; simp

/-- The sole BSCC of `fig2Kernel` is `Finset.univ`. -/
theorem bsccs_fig2Kernel {e : ℝ} (he₀ : 0 < e) (he₁ : e < 1 / 2) :
    bsccs (fig2Kernel e he₀ he₁) = {Finset.univ} := by
  ext R; rw [mem_bsccs_iff, Finset.mem_singleton]
  refine ⟨fun hR ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hR.nonempty
    have heq := hR.eq_of_not_disjoint (isBSCC_fig2Kernel_univ he₀ he₁)
      (Set.not_disjoint_iff.mpr ⟨x, hx, Set.mem_univ x⟩)
    ext z; simpa using congr_arg (z ∈ ·) heq
  · rintro rfl; simpa using isBSCC_fig2Kernel_univ he₀ he₁

/-- `fig2Kernel` is aperiodic for every `0 < e < 1 / 2`. -/
theorem isAperiodic_fig2Kernel {e : ℝ} (he₀ : 0 < e) (he₁ : e < 1 / 2) :
    (fig2Kernel e he₀ he₁).IsAperiodic := by
  rw [Kernel.isAperiodic_iff]; intro s
  have hp0 : (fig2Kernel e he₀ he₁).period 0 = 1 := Kernel.period_eq_one_of_pos_apply (by simp)
  obtain ⟨a, _, ha⟩ := (posReaches_iff _ _ _).mp (posReaches_fig2Kernel he₀ he₁ s 0)
  obtain ⟨b, _, hb⟩ := (posReaches_iff _ _ _).mp (posReaches_fig2Kernel he₀ he₁ 0 s)
  exact (Kernel.period_eq_period_of_pos ha hb).trans hp0

/-- Exact stationary distribution of Figure 2 (`fig:power_method_error`) as a function of `e`. -/
noncomputable def fig2Stationary (e : ℝ) : Fin 4 → ℝ :=
  ![4 * (1 - e) / (9 - 8 * e), 2 / (9 - 8 * e), 1 / (9 - 8 * e), 2 * (1 - 2 * e) / (9 - 8 * e)]
theorem fig2Stationary_def (e : ℝ) : fig2Stationary e = ![4 * (1 - e) / (9 - 8 * e),
    2 / (9 - 8 * e), 1 / (9 - 8 * e), 2 * (1 - 2 * e) / (9 - 8 * e)] := by rfl
@[simp, grind =] theorem fig2Stationary_zero (e : ℝ) :
    fig2Stationary e 0 = 4 * (1 - e) / (9 - 8 * e) := by rfl
@[simp, grind =] theorem fig2Stationary_one (e : ℝ) :
    fig2Stationary e 1 = 2 / (9 - 8 * e) := by rfl
@[simp, grind =] theorem fig2Stationary_two (e : ℝ) :
    fig2Stationary e 2 = 1 / (9 - 8 * e) := by rfl
@[simp, grind =] theorem fig2Stationary_three (e : ℝ) :
    fig2Stationary e 3 = 2 * (1 - 2 * e) / (9 - 8 * e) := by rfl

theorem isProbDist_fig2Stationary {e : ℝ} (he₀ : 0 < e) (he₁ : e < 1 / 2) :
    IsProbDist (fig2Stationary e) := by
  have hden : 0 < 9 - 8 * e := by linarith
  have hden' : 9 - 8 * e ≠ 0 := hden.ne'
  refine ⟨fun s ↦ ?_, ?_⟩
  · fin_cases s
    exacts [div_nonneg (by linarith) hden.le, div_nonneg (by norm_num) hden.le,
      div_nonneg (by norm_num) hden.le, div_nonneg (by linarith) hden.le]
  · simp only [Fin.sum_univ_four, fig2Stationary_zero, fig2Stationary_one, fig2Stationary_two,
      fig2Stationary_three, div_eq_mul_inv]
    rw [show 4 * (1 - e) * (9 - 8 * e)⁻¹ + 2 * (9 - 8 * e)⁻¹ + 1 * (9 - 8 * e)⁻¹ +
        2 * (1 - 2 * e) * (9 - 8 * e)⁻¹ = (9 - 8 * e) * (9 - 8 * e)⁻¹ by ring,
      mul_inv_cancel₀ hden']

/-- Exact stationary distribution of `fig2Kernel` for every initial state `s₀` and every
`0 < e < 1 / 2`. -/
theorem stationaryDist_fig2Kernel {e : ℝ} (he₀ : 0 < e) (he₁ : e < 1 / 2) (s₀ : Fin 4) :
    stationaryDist (fig2Kernel e he₀ he₁) s₀ = fig2Stationary e := by
  have hstat : IsStationaryMeasure (transMatrix (fig2Kernel e he₀ he₁)) (fig2Stationary e) := by
    rw [isStationaryMeasure_iff]; ext s
    fin_cases s <;> (simp [vecMul, dotProduct, Fin.sum_univ_four, div_eq_mul_inv]; ring)
  rw [bsccStationary_eq_stationaryDist_of_mem (isBSCC_fig2Kernel_univ he₀ he₁) (Set.mem_univ s₀)]
  exact (eq_bsccStationary_of_isProbDist_of_isStationaryMeasure (isBSCC_fig2Kernel_univ he₀ he₁)
    (isProbDist_fig2Stationary he₀ he₁) hstat (fun _ hs ↦ absurd (Set.mem_univ _) hs)).symm

/-- For every `0 < e < 1 / 2`, the `n`-step distributions of `fig2Kernel` converge to
`fig2Stationary e`. -/
theorem tendsto_stepProb_fig2Kernel {e : ℝ} (he₀ : 0 < e) (he₁ : e < 1 / 2) (s₀ s : Fin 4) :
    Tendsto (fun n : ℕ ↦ stepProb (fig2Kernel e he₀ he₁) s₀ n s)
      atTop (𝓝 (fig2Stationary e s)) := by
  have h := tendsto_stepProb_bscc_of_isAperiodic (isAperiodic_fig2Kernel he₀ he₁)
    (isBSCC_fig2Kernel_univ he₀ he₁) (Set.mem_univ s₀) s
  rwa [← bsccStationary_eq_stationaryDist_of_mem (isBSCC_fig2Kernel_univ he₀ he₁)
    (Set.mem_univ s₀), stationaryDist_fig2Kernel he₀ he₁ s₀] at h

/-- Quasi-stationary fixed-mass vector `![1/3, 1/6, 1/6, 1/3]` on `(s₁, s₂, s₃, s₄)` where
PRISM's power-iteration residual criterion terminates prematurely. -/
noncomputable def fig2QuasiDist : Fin 4 → ℝ := ![1 / 3, 1 / 6, 1 / 6, 1 / 3]
theorem fig2QuasiDist_def : fig2QuasiDist = ![1 / 3, 1 / 6, 1 / 6, 1 / 3] := by rfl
@[simp, grind =] theorem fig2QuasiDist_zero : fig2QuasiDist 0 = 1 / 3 := by rfl
@[simp, grind =] theorem fig2QuasiDist_one : fig2QuasiDist 1 = 1 / 6 := by rfl
@[simp, grind =] theorem fig2QuasiDist_two : fig2QuasiDist 2 = 1 / 6 := by rfl
@[simp, grind =] theorem fig2QuasiDist_three : fig2QuasiDist 3 = 1 / 3 := by rfl

/-- PRISM power-iteration residual bound: at `fig2QuasiDist`, one step of `fig2Kernel` changes
every coordinate by at most `e / 3` (hence `≤ 10⁻⁷ / 3` for `e ≤ 10⁻⁷`), yet the error against
`stationaryDist` exceeds `1 / 10`. -/
theorem prism_power_method_residual_and_error {e : ℝ} (he₀ : 0 < e)
    (he_small : e ≤ (10 : ℝ)⁻¹ ^ 7) (s₀ : Fin 4) :
    (∀ i : Fin 4,
      |(fig2QuasiDist ᵥ* transMatrix (fig2Kernel e he₀ (he_small.trans_lt (by norm_num)))) i -
        fig2QuasiDist i| ≤ e / 3) ∧
      |fig2QuasiDist 0 -
        stationaryDist (fig2Kernel e he₀ (he_small.trans_lt (by norm_num))) s₀ 0| > 1 / 10 ∧
      |fig2QuasiDist 3 -
        stationaryDist (fig2Kernel e he₀ (he_small.trans_lt (by norm_num))) s₀ 3| > 1 / 10 := by
  have he₁ : e < 1 / 2 := he_small.trans_lt (by norm_num)
  have hden : 0 < 9 - 8 * e := by linarith
  have hden' : 9 - 8 * e ≠ 0 := hden.ne'
  have hdiff (i : Fin 4) : (fig2QuasiDist ᵥ* transMatrix (fig2Kernel e he₀ he₁)) i -
      fig2QuasiDist i = ![-e / 6, e / 3, e / 6, -e / 3] i := by
    fin_cases i <;> (simp [vecMul, dotProduct, Fin.sum_univ_four]; ring)
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · rw [hdiff i]; fin_cases i
    · change |(-e / 6 : ℝ)| ≤ e / 3; rw [abs_of_nonpos (by linarith)]; linarith
    · change |(e / 3 : ℝ)| ≤ e / 3; rw [abs_of_nonneg (by linarith)]
    · change |(e / 6 : ℝ)| ≤ e / 3; rw [abs_of_nonneg (by linarith)]; linarith
    · change |(-e / 3 : ℝ)| ≤ e / 3; rw [abs_of_nonpos (by linarith)]; linarith
  · rw [stationaryDist_fig2Kernel he₀ he₁ s₀, fig2Stationary_zero, fig2QuasiDist_zero]
    have h1 : 1 / 3 - 4 * (1 - e) / (9 - 8 * e) = -(3 - 4 * e) / (3 * (9 - 8 * e)) := by
      rw [div_sub_div _ _ (by norm_num) hden']; congr 1; ring
    rw [h1, abs_of_neg (div_neg_of_neg_of_pos (by linarith) (by positivity)), neg_div, neg_neg,
      gt_iff_lt, lt_div_iff₀ (by positivity)]
    linarith [show e ≤ 1 / 1000 from he_small.trans (by norm_num)]
  · rw [stationaryDist_fig2Kernel he₀ he₁ s₀, fig2Stationary_three, fig2QuasiDist_three]
    have h1 : 1 / 3 - 2 * (1 - 2 * e) / (9 - 8 * e) = (3 + 4 * e) / (3 * (9 - 8 * e)) := by
      rw [div_sub_div _ _ (by norm_num) hden']; congr 1; ring
    rw [h1, abs_of_pos (div_pos (by linarith) (by positivity)), gt_iff_lt,
      lt_div_iff₀ (by positivity)]
    linarith

/-- Errata 3 (`5_experiments.tex`): for all `0 < e ≤ 10⁻⁷`, the true left-to-right stationary
distribution on `(s₁, s₂, s₃, s₄)` is close to `(4/9, 2/9, 1/9, 2/9)` and differs by more than
`3 / 10` from the paper's stated `(1/9, 2/9, 4/9, 2/9)` at `s₁` and `s₃`. -/
theorem fig2_stationary_errata3 {e : ℝ} (he₀ : 0 < e) (he_small : e ≤ (10 : ℝ)⁻¹ ^ 7)
    (s₀ : Fin 4) :
    |stationaryDist (fig2Kernel e he₀ (he_small.trans_lt (by norm_num))) s₀ 0 - 1 / 9| > 3 / 10 ∧
    |stationaryDist (fig2Kernel e he₀ (he_small.trans_lt (by norm_num))) s₀ 2 - 4 / 9| > 3 / 10 ∧
    |stationaryDist (fig2Kernel e he₀ (he_small.trans_lt (by norm_num))) s₀ 0 - 4 / 9| ≤ e ∧
    |stationaryDist (fig2Kernel e he₀ (he_small.trans_lt (by norm_num))) s₀ 2 - 1 / 9| ≤ e := by
  have he₁ : e < 1 / 2 := he_small.trans_lt (by norm_num)
  have hden : 0 < 9 - 8 * e := by linarith
  have hden' : 9 - 8 * e ≠ 0 := hden.ne'
  have he_lt : e ≤ 1 / 1000 := he_small.trans (by norm_num)
  rw [stationaryDist_fig2Kernel he₀ he₁ s₀]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : 4 * (1 - e) / (9 - 8 * e) - 1 / 9 = (27 - 28 * e) / (9 * (9 - 8 * e)) := by
      rw [div_sub_div _ _ hden' (by norm_num)]; congr 1 <;> ring
    simp only [fig2Stationary_zero]; rw [h1, abs_of_pos (div_pos (by linarith) (by positivity)),
      gt_iff_lt, lt_div_iff₀ (by positivity)]; linarith
  · have h1 : 1 / (9 - 8 * e) - 4 / 9 = -(27 - 32 * e) / (9 * (9 - 8 * e)) := by
      rw [div_sub_div _ _ hden' (by norm_num)]; congr 1 <;> ring
    simp only [fig2Stationary_two]; rw [h1, abs_of_neg (div_neg_of_neg_of_pos (by linarith)
      (by positivity)), neg_div, neg_neg, gt_iff_lt, lt_div_iff₀ (by positivity)]; linarith
  · have h1 : 4 * (1 - e) / (9 - 8 * e) - 4 / 9 = -(4 * e) / (9 * (9 - 8 * e)) := by
      rw [div_sub_div _ _ hden' (by norm_num)]; congr 1 <;> ring
    simp only [fig2Stationary_zero]; rw [h1, abs_of_neg (div_neg_of_neg_of_pos (by linarith)
      (by positivity)), neg_div, neg_neg, div_le_iff₀ (by positivity)]; nlinarith
  · have h1 : 1 / (9 - 8 * e) - 1 / 9 = (8 * e) / (9 * (9 - 8 * e)) := by
      rw [div_sub_div _ _ hden' (by norm_num)]; congr 1 <;> ring
    simp only [fig2Stationary_two]; rw [h1, abs_of_pos (div_pos (by linarith) (by positivity)),
      div_le_iff₀ (by positivity)]; nlinarith

/-- Specialization of `fig2_stationary_errata3` and `prism_power_method_residual_and_error` at
`e = 10⁻⁷`. -/
theorem fig2_errata3_at_ten_neg_seven :
    let e : ℝ := (10 : ℝ)⁻¹ ^ 7
    let he₀ : 0 < e := by norm_num
    let he₁ : e < 1 / 2 := by norm_num
    |stationaryDist (fig2Kernel e he₀ he₁) 0 0 - 1 / 9| > 3 / 10 ∧
    |stationaryDist (fig2Kernel e he₀ he₁) 0 2 - 4 / 9| > 3 / 10 ∧
    (∀ i : Fin 4, |(fig2QuasiDist ᵥ* transMatrix (fig2Kernel e he₀ he₁)) i - fig2QuasiDist i| ≤
      e / 3) ∧
    |fig2QuasiDist 0 - stationaryDist (fig2Kernel e he₀ he₁) 0 0| > 1 / 10 := by
  intro e he₀ he₁
  exact ⟨(fig2_stationary_errata3 he₀ le_rfl 0).1, (fig2_stationary_errata3 he₀ le_rfl 0).2.1,
    (prism_power_method_residual_and_error he₀ le_rfl 0).1,
    (prism_power_method_residual_and_error he₀ le_rfl 0).2.1⟩

/-- The vector `![1/6, 1/6, 1/3, 1/3]` written in `5_experiments.tex` is not quasi-stationary on
`(s₁, s₂, s₃, s₄)`: its one-step residual at `s₁` exceeds `1 / 13` for `e ≤ 10⁻⁷`. -/
theorem fig2_claimed_quasi_not_fixed {e : ℝ} (he₀ : 0 < e) (he_small : e ≤ (10 : ℝ)⁻¹ ^ 7) :
    let v : Fin 4 → ℝ := ![1 / 6, 1 / 6, 1 / 3, 1 / 3]
    |(v ᵥ* transMatrix (fig2Kernel e he₀ (he_small.trans_lt (by norm_num)))) 0 - v 0| >
      1 / 13 := by
  have he₁ : e < 1 / 2 := he_small.trans_lt (by norm_num)
  have he_lt : e ≤ 1 / 1000 := he_small.trans (by norm_num)
  intro v
  have hcalc : (v ᵥ* transMatrix (fig2Kernel e he₀ he₁)) 0 - v 0 = 1 / 12 - e / 6 := by
    simp [v, vecMul, dotProduct, Fin.sum_univ_four]; ring
  rw [hcalc, abs_of_pos (by linarith)]; linarith

end Figure2

/-! ### 3. Figure 3: Periodic Cycle Chain and Lazy Transformation (`fig:periodic`) -/

section Figure3

/-- Entrywise formula for the transition matrix of `cycleKernel 2` (`[[0, 1], [1, 0]]`). -/
theorem transMatrix_cycleKernel_two_apply (i j : Fin 2) :
    transMatrix (cycleKernel 2) i j = if i ≠ j then 1 else 0 := by
  rw [transMatrix_apply, transProb_apply, Measure.real_def, cycleKernel_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  fin_cases i <;> fin_cases j <;> simp

/-- Transition matrix of `cycleKernel 2` as `Matrix.of`. -/
theorem transMatrix_cycleKernel_two :
    transMatrix (cycleKernel 2) = Matrix.of (fun i j : Fin 2 ↦ if i ≠ j then (1 : ℝ) else 0) := by
  ext i j; exact transMatrix_cycleKernel_two_apply i j

theorem transMatrix_cycleKernel_two_sq : transMatrix (cycleKernel 2) ^ 2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]

/-- Even powers of the transition matrix of `cycleKernel 2` equal `1`. -/
theorem transMatrix_cycleKernel_two_pow_even (k : ℕ) :
    transMatrix (cycleKernel 2) ^ (2 * k) = 1 := by
  rw [pow_mul, transMatrix_cycleKernel_two_sq, one_pow]

/-- Odd powers of the transition matrix of `cycleKernel 2` equal `transMatrix (cycleKernel 2)`. -/
theorem transMatrix_cycleKernel_two_pow_odd (k : ℕ) :
    transMatrix (cycleKernel 2) ^ (2 * k + 1) = transMatrix (cycleKernel 2) := by
  rw [pow_succ, transMatrix_cycleKernel_two_pow_even, one_mul]

/-- Every state of `cycleKernel 2` has period `2`. -/
theorem period_cycleKernel_two (s : Fin 2) : (cycleKernel 2).period s = 2 :=
  cycleKernel_period 2 s

/-- `cycleKernel 2` is not aperiodic. -/
theorem not_isAperiodic_cycleKernel_two : ¬ (cycleKernel 2).IsAperiodic :=
  Kernel.not_isAperiodic_cycleKernel_two

/-- At even steps `2 * k`, `cycleKernel 2` starting at `0` is at `0` with probability `1`. -/
theorem stepProb_cycleKernel_two_even (k : ℕ) : stepProb (cycleKernel 2) 0 (2 * k) 0 = 1 := by
  rw [stepProb_apply, ← transMatrix_pow_apply, transMatrix_cycleKernel_two_pow_even,
    Matrix.one_apply_eq]

/-- At odd steps `2 * k + 1`, `cycleKernel 2` starting at `0` is at `0` with probability `0`. -/
theorem stepProb_cycleKernel_two_odd (k : ℕ) : stepProb (cycleKernel 2) 0 (2 * k + 1) 0 = 0 := by
  rw [stepProb_apply, ← transMatrix_pow_apply, transMatrix_cycleKernel_two_pow_odd,
    transMatrix_cycleKernel_two_apply]
  simp

/-- The step distribution `stepProb (cycleKernel 2) 0 n 0` does not converge as `n → ∞`. -/
theorem not_exists_tendsto_stepProb_cycleKernel_two :
    ¬ ∃ l : ℝ, Tendsto (fun n : ℕ ↦ stepProb (cycleKernel 2) 0 n 0) atTop (𝓝 l) := by
  rintro ⟨l, hl⟩
  have hsub1 : Tendsto (fun k : ℕ ↦ stepProb (cycleKernel 2) 0 (2 * k) 0) atTop (𝓝 l) :=
    hl.comp (tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_left k zero_lt_two) tendsto_id)
  have hsub0 : Tendsto (fun k : ℕ ↦ stepProb (cycleKernel 2) 0 (2 * k + 1) 0) atTop (𝓝 l) :=
    hl.comp (tendsto_atTop_mono (fun k ↦ by dsimp; omega) tendsto_id)
  simp_rw [stepProb_cycleKernel_two_even] at hsub1
  simp_rw [stepProb_cycleKernel_two_odd] at hsub0
  linarith [tendsto_nhds_unique hsub1 tendsto_const_nhds,
    tendsto_nhds_unique hsub0 tendsto_const_nhds]

/-- `Set.univ : Set (Fin 2)` is a BSCC of `cycleKernel 2`. -/
theorem isBSCC_cycleKernel_two_univ : IsBSCC (cycleKernel 2) (Set.univ : Set (Fin 2)) := by
  have h01 : PosReaches (cycleKernel 2) 0 1 := by
    rw [posReaches_iff]; refine ⟨1, Nat.one_pos, ?_⟩; rw [pow_one, cycleKernel_apply]; simp
  have h10 : PosReaches (cycleKernel 2) 1 0 := by
    rw [posReaches_iff]; refine ⟨1, Nat.one_pos, ?_⟩; rw [pow_one, cycleKernel_apply]; simp
  refine isBSCC_of_isStronglyConnected_closed ⟨0, Set.mem_univ 0⟩ (fun s _ s' _ ↦ ?_) ?_
  · fin_cases s <;> fin_cases s'
    exacts [h01.trans h10, h01, h10, h10.trans h01]
  · rw [Kernel.isClosedSet_def]; simp

/-- The Cesàro stationary distribution of `cycleKernel 2` from any initial state is
`![1 / 2, 1 / 2]`. -/
theorem stationaryDist_cycleKernel_two (s₀ : Fin 2) :
    stationaryDist (cycleKernel 2) s₀ = ![1 / 2, 1 / 2] := by
  let π : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hprob : IsProbDist π :=
    ⟨fun s ↦ by fin_cases s <;> simp [π], by simp [π, Fin.sum_univ_two]; norm_num⟩
  have hstat : IsStationaryMeasure (transMatrix (cycleKernel 2)) π := by
    rw [isStationaryMeasure_iff]; ext s
    fin_cases s <;> simp [π, vecMul, dotProduct, Fin.sum_univ_two]
  rw [bsccStationary_eq_stationaryDist_of_mem isBSCC_cycleKernel_two_univ (Set.mem_univ s₀)]
  exact (eq_bsccStationary_of_isProbDist_of_isStationaryMeasure isBSCC_cycleKernel_two_univ
    hprob hstat (fun _ hs ↦ absurd (Set.mem_univ _) hs)).symm

/-- For `0 < α < 1`, `(cycleKernel 2).lazyKernel α` is aperiodic. -/
theorem isAperiodic_lazyKernel_cycleKernel_two {α : ℝ} (hα₀ : 0 < α) :
    ((cycleKernel 2).lazyKernel α).IsAperiodic :=
  isAperiodic_lazyKernel (cycleKernel 2) hα₀

/-- For `0 < α < 1`, `(cycleKernel 2).lazyKernel α` has stationary distribution
`![1 / 2, 1 / 2]`. -/
theorem stationaryDist_lazyKernel_cycleKernel_two {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (s₀ : Fin 2) : stationaryDist ((cycleKernel 2).lazyKernel α) s₀ = ![1 / 2, 1 / 2] := by
  rw [stationaryDist_lazyKernel (cycleKernel 2) hα₀ hα₁ s₀, stationaryDist_cycleKernel_two s₀]

/-- For `0 < α < 1`, the `n`-step distributions of `(cycleKernel 2).lazyKernel α` converge to
`1 / 2` at every state `s : Fin 2`. -/
theorem tendsto_stepProb_lazyKernel_cycleKernel_two {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (s₀ s : Fin 2) :
    Tendsto (fun n : ℕ ↦ stepProb ((cycleKernel 2).lazyKernel α) s₀ n s) atTop (𝓝 (1 / 2)) := by
  have hlim := tendsto_stepProb_lazyKernel_bscc (cycleKernel 2) hα₀ hα₁
    isBSCC_cycleKernel_two_univ (Set.mem_univ s₀) s
  have hval : bsccStationary (cycleKernel 2) isBSCC_cycleKernel_two_univ s = 1 / 2 := by
    rw [← bsccStationary_eq_stationaryDist_of_mem isBSCC_cycleKernel_two_univ (Set.mem_univ s₀),
      stationaryDist_cycleKernel_two s₀]
    fin_cases s <;> norm_num
  rwa [hval] at hlim

end Figure3

end Papers.arxiv_2301_08137
