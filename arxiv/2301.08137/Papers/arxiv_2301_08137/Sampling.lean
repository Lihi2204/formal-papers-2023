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

public import Papers.arxiv_2301_08137.CoreHalving

/-!
# Sampling-Based Stationary Distribution Computation

This module formalizes Section 4.2 (`4_sampling.tex`, lines 111–163) and Appendix B.3
(`9_appendix.tex`, lines 209–229) of Tobias Meggendorfer, *Correct Approximation of Stationary
Distributions* (`arXiv:2301.08137v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_08137.exploredUpTo`, `sampledSupport`, `selectIntersected`,
  `samplingCallbacksGen`: exploration set and general Bellman-sampling callback scheme.
* `Papers.arxiv_2301_08137.errata2Kernel`, `samplingCallbacksGated`,
  `samplingGatedRefineReach_not_terminating`: counterexample showing that gating `RefineReach`
  strictly on stopping inside a BSCC (`4_sampling.tex` line 133) fails to terminate under
  `(S.i)`–`(S.iii)`.
* `Papers.arxiv_2301_08137.samplingCallbacks`, `samplingCallbacksApproxBscc`,
  `isSoundFrameworkCallbacks_sampling`: repaired sampling instantiation of Algorithm 3.
* `Papers.arxiv_2301_08137.sampling_correct_and_terminates_printed`,
  `sampling_correct_and_terminates_succ`, `sampling_correct_and_terminates_printed_ae`,
  `sampling_correct_and_terminates_succ_ae`, `sampling_partialCore_witness`: Theorem 5
  (`stm:sampling`) under both printed (`err^{◇R}_n(s)`) and successor-indexed (`err^{◇R}_n(s')`)
  conditions `(S.iii)`, in deterministic and almost-sure forms, plus a partial-core witness.

## Source correspondence & errata

* `4_sampling.tex` lines 111–163 (`stm:sampling`) and `9_appendix.tex` lines 209–229.
  See `README.md#formalization-notes` for `samplingGatedRefineReach_not_terminating` and
  `samplingCallbacks`.
-/

public section

namespace Papers.arxiv_2301_08137

open MeasureTheory ProbabilityTheory Filter Set Topology Matrix
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 1. Exploration Sets, Error Quantities, and Sampling Callbacks -/

section SamplingDefs

/-- Cumulative set of states explored up to step `n` (`4_sampling.tex` line 119). -/
noncomputable def exploredUpTo {S : Type*} (P_seq : ℕ → Finset S) (n : ℕ) : Finset S := by
  classical exact (Finset.range (n + 1)).biUnion P_seq

@[simp] theorem mem_exploredUpTo_iff {S : Type*} (P_seq : ℕ → Finset S) (n : ℕ) (s : S) :
    s ∈ exploredUpTo P_seq n ↔ ∃ k < n + 1, s ∈ P_seq k := by
  classical simp [exploredUpTo]

theorem subset_exploredUpTo {S : Type*} (P_seq : ℕ → Finset S) (n : ℕ) :
    P_seq n ⊆ exploredUpTo P_seq n := by
  classical
  intro s hs
  exact Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), hs⟩

theorem monotone_exploredUpTo {S : Type*} (P_seq : ℕ → Finset S) :
    Monotone (exploredUpTo P_seq) := by
  classical
  intro m n hmn s hs
  obtain ⟨k, hk, hsk⟩ := Finset.mem_biUnion.mp hs
  exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr
    (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.succ_le_succ hmn)), hsk⟩

/-- Total set of states sampled at least once across all iterations (`P = ⋃_n P_n`). -/
noncomputable def sampledSupport {S : Type*} [Fintype S] (P_seq : ℕ → Finset S) : Finset S := by
  classical exact Finset.univ.filter (fun s ↦ ∃ n, s ∈ P_seq n)

@[simp] theorem mem_sampledSupport_iff {S : Type*} [Fintype S] (P_seq : ℕ → Finset S) (s : S) :
    s ∈ sampledSupport P_seq ↔ ∃ n, s ∈ P_seq n := by
  classical simp [sampledSupport]

/-- Subset of BSCCs in `B` intersected by the sampled set `P`. -/
noncomputable def selectIntersected {S : Type*} (B : Finset (Finset S)) (P : Finset S) :
    Finset (Finset S) := by
  classical exact B.filter (fun R ↦ (R ∩ P).Nonempty)

@[simp] theorem mem_selectIntersected_iff {S : Type*} [DecidableEq S]
    (B : Finset (Finset S)) (P R : Finset S) :
    R ∈ selectIntersected B P ↔ R ∈ B ∧ (R ∩ P).Nonempty := by
  unfold selectIntersected
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ ↦ by convert Iff.rfl

/-- Printed error expression in `(S.iii)` (`4_sampling.tex` line 149):
$\max_{R \in \mathcal{B}_n} u^{\Diamond R}_n(s') \cdot \mathsf{err}^R_n +
\max_{R \in \mathcal{B}_n} \mathsf{err}^{\Diamond R}_n(s)$. -/
noncomputable def samplingStepErrorPrinted {S : Type*} (st : FrameworkState S) (s s' : S) : ℝ :=
  if hB : st.exploredBsccs.Nonempty then
    st.exploredBsccs.sup' hB (fun R ↦ st.uReach R s' * bsccDistErr st R) +
      st.exploredBsccs.sup' hB (fun R ↦ reachErr st R s)
  else 0

theorem samplingStepErrorPrinted_of_nonempty {S : Type*} (st : FrameworkState S)
    (hB : st.exploredBsccs.Nonempty) (s s' : S) :
    samplingStepErrorPrinted st s s' =
      st.exploredBsccs.sup' hB (fun R ↦ st.uReach R s' * bsccDistErr st R) +
        st.exploredBsccs.sup' hB (fun R ↦ reachErr st R s) := by
  simp [samplingStepErrorPrinted, hB]

/-- Successor-indexed error expression $E_n(s')$ (`4_sampling.tex` line 149):
$\max_{R \in \mathcal{B}_n} u^{\Diamond R}_n(s') \cdot \mathsf{err}^R_n +
\max_{R \in \mathcal{B}_n} \mathsf{err}^{\Diamond R}_n(s')$. -/
noncomputable def samplingStepErrorSucc {S : Type*} (st : FrameworkState S) (s' : S) : ℝ :=
  if hB : st.exploredBsccs.Nonempty then
    st.exploredBsccs.sup' hB (fun R ↦ st.uReach R s' * bsccDistErr st R) +
      st.exploredBsccs.sup' hB (fun R ↦ reachErr st R s')
  else 0

theorem samplingStepErrorSucc_of_nonempty {S : Type*} (st : FrameworkState S)
    (hB : st.exploredBsccs.Nonempty) (s' : S) :
    samplingStepErrorSucc st s' =
      st.exploredBsccs.sup' hB (fun R ↦ st.uReach R s' * bsccDistErr st R) +
        st.exploredBsccs.sup' hB (fun R ↦ reachErr st R s') := by
  simp [samplingStepErrorSucc, hB]

variable {S : Type*} [MeasurableSpace S] [Fintype S]

/-- General Bellman-sampling callbacks unifying `samplingCallbacksGated` and
`samplingCallbacks`. -/
noncomputable def samplingCallbacksGen (κ : Kernel S S)
    (P_seq : ℕ → Finset S) (updateBsccsFn : ℕ → FrameworkState S → Finset (Finset S))
    (selectDistFn : ℕ → FrameworkState S → Finset (Finset S) → Finset (Finset S))
    (refineDistFn : Finset S → (S → ℝ) × (S → ℝ) → (S → ℝ) × (S → ℝ))
    (selectReachFn : ℕ → FrameworkState S → Finset (Finset S) → Finset (Finset S)) :
    FrameworkCallbacks S := by
  classical
  exact
    { updateBsccs := updateBsccsFn
      selectDistUpdates := selectDistFn
      refineDist := fun _ st R ↦ refineDistFn R (st.lDist R, st.uDist R)
      selectReachUpdates := selectReachFn
      refineReach := fun n st R ↦
        ( fun s ↦ if s ∈ P_seq n then expectedStep κ s (st.lReach R) else st.lReach R s,
          fun s ↦ if s ∈ P_seq n then expectedStep κ s (st.uReach R) else st.uReach R s ) }

@[simp] theorem samplingCallbacksGen_updateBsccs (κ : Kernel S S) (P_seq : ℕ → Finset S)
    (uFn dSel dRef rSel) :
    (samplingCallbacksGen κ P_seq uFn dSel dRef rSel).updateBsccs = uFn := by rfl

@[simp] theorem samplingCallbacksGen_selectDistUpdates (κ : Kernel S S) (P_seq : ℕ → Finset S)
    (uFn dSel dRef rSel) :
    (samplingCallbacksGen κ P_seq uFn dSel dRef rSel).selectDistUpdates = dSel := by rfl

@[simp] theorem samplingCallbacksGen_refineDist (κ : Kernel S S) (P_seq : ℕ → Finset S)
    (uFn dSel dRef rSel) (n : ℕ) (st : FrameworkState S) (R : Finset S) :
    (samplingCallbacksGen κ P_seq uFn dSel dRef rSel).refineDist n st R =
      dRef R (st.lDist R, st.uDist R) := by rfl

@[simp] theorem samplingCallbacksGen_selectReachUpdates (κ : Kernel S S) (P_seq : ℕ → Finset S)
    (uFn dSel dRef rSel) :
    (samplingCallbacksGen κ P_seq uFn dSel dRef rSel).selectReachUpdates = rSel := by rfl

theorem samplingCallbacksGen_refineReach_fst (κ : Kernel S S) (P_seq : ℕ → Finset S)
    (uFn dSel dRef rSel) (n : ℕ) (st : FrameworkState S) (R : Finset S) (s : S)
    [Decidable (s ∈ P_seq n)] :
    ((samplingCallbacksGen κ P_seq uFn dSel dRef rSel).refineReach n st R).1 s =
      if s ∈ P_seq n then expectedStep κ s (st.lReach R) else st.lReach R s := by
  unfold samplingCallbacksGen; dsimp only; congr

theorem samplingCallbacksGen_refineReach_snd (κ : Kernel S S) (P_seq : ℕ → Finset S)
    (uFn dSel dRef rSel) (n : ℕ) (st : FrameworkState S) (R : Finset S) (s : S)
    [Decidable (s ∈ P_seq n)] :
    ((samplingCallbacksGen κ P_seq uFn dSel dRef rSel).refineReach n st R).2 s =
      if s ∈ P_seq n then expectedStep κ s (st.uReach R) else st.uReach R s := by
  unfold samplingCallbacksGen; dsimp only; congr

/-- Option-to-Finset selector for BSCC-gated sampling. -/
def optionSingletonFinset {α : Type*} : Option α → Finset α
  | some x => {x}
  | none => ∅

/-- Literal BSCC-gated sampling callbacks (`4_sampling.tex` lines 122–133), where `RefineReach`
only back-propagates when `enteredBscc n = some R`. -/
noncomputable def samplingCallbacksGated [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ]
    (P_seq : ℕ → Finset S) (enteredBscc : ℕ → Option (Finset S)) : FrameworkCallbacks S :=
  samplingCallbacksGen κ P_seq
    (fun n _ ↦ bsccsInCore κ (exploredUpTo P_seq n))
    (fun n _ _ ↦ optionSingletonFinset (enteredBscc n))
    (fun R lu ↦ approxBsccHalve κ R lu.1 lu.2)
    (fun n _ _ ↦ optionSingletonFinset (enteredBscc n))

/-- Repaired sampling callbacks (`samplingCallbacks`): `SelectDistributionUpdates` selects every
known BSCC intersected by `P_seq n`, and `SelectReachUpdates` updates all known BSCCs `B` on the
sampled states `P_seq n` (`9_appendix.tex` lines 361–363). -/
noncomputable def samplingCallbacks (κ : Kernel S S)
    (P_seq : ℕ → Finset S) (updateBsccsFn : ℕ → FrameworkState S → Finset (Finset S))
    (refineDistFn : Finset S → (S → ℝ) × (S → ℝ) → (S → ℝ) × (S → ℝ)) : FrameworkCallbacks S :=
  samplingCallbacksGen κ P_seq updateBsccsFn
    (fun n _ B ↦ selectIntersected B (P_seq n))
    refineDistFn (fun _ _ B ↦ B)

/-- Concrete Algorithm 1 instantiation of `samplingCallbacks` using `approxBsccHalve`. -/
noncomputable def samplingCallbacksApproxBscc [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (P_seq : ℕ → Finset S) : FrameworkCallbacks S :=
  samplingCallbacks κ P_seq
    (fun n _ ↦ bsccsInCore κ (exploredUpTo P_seq n))
    (fun R lu ↦ approxBsccHalve κ R lu.1 lu.2)

end SamplingDefs

/-! ### 2. Subharmonic/Superharmonic Soundness and Erratum 2 Counterexample -/

section SamplingSoundnessAndErrata2
variable {S : Type*} [MeasurableSpace S] [Fintype S] [DiscreteMeasurableSpace S]

/-- Subharmonic/superharmonic invariant, soundness, and intra-BSCC lower-reachability = 1 for
`samplingCallbacksGen`. -/
theorem samplingCallbacksGen_sub_sup_and_sound (κ : Kernel S S) [IsMarkovKernel κ]
    (P_seq : ℕ → Finset S) (uFn : ℕ → FrameworkState S → Finset (Finset S))
    (dSel : ℕ → FrameworkState S → Finset (Finset S) → Finset (Finset S))
    (dRef : Finset S → (S → ℝ) × (S → ℝ) → (S → ℝ) × (S → ℝ))
    (rSel : ℕ → FrameworkState S → Finset (Finset S) → Finset (Finset S))
    (hB_mono : ∀ n,
      (frameworkRun (samplingCallbacksGen κ P_seq uFn dSel dRef rSel) n).exploredBsccs ⊆
        uFn n (frameworkRun (samplingCallbacksGen κ P_seq uFn dSel dRef rSel) n))
    (hB_sub : ∀ n, uFn n (frameworkRun (samplingCallbacksGen κ P_seq uFn dSel dRef rSel) n) ⊆
      bsccs κ)
    (hrefine : ∀ (R : Finset S) (hR : R ∈ bsccs κ) (l u : S → ℝ),
      (∀ s ∈ R, 0 ≤ l s ∧ l s ≤ bsccStationary κ ((mem_bsccs_iff κ R).mp hR) s ∧
        bsccStationary κ ((mem_bsccs_iff κ R).mp hR) s ≤ u s ∧ u s ≤ 1) →
      ∀ s ∈ R, l s ≤ (dRef R (l, u)).1 s ∧
        (dRef R (l, u)).1 s ≤ bsccStationary κ ((mem_bsccs_iff κ R).mp hR) s ∧
        bsccStationary κ ((mem_bsccs_iff κ R).mp hR) s ≤ (dRef R (l, u)).2 s ∧
        (dRef R (l, u)).2 s ≤ u s) :
    let cb := samplingCallbacksGen κ P_seq uFn dSel dRef rSel
    IsSoundFrameworkCallbacks κ cb ∧
      (∀ n : ℕ, ∀ R ∈ bsccs κ, ∀ s : S,
        (frameworkRun cb n).lReach R s ≤ expectedStep κ s ((frameworkRun cb n).lReach R) ∧
          expectedStep κ s ((frameworkRun cb n).uReach R) ≤ (frameworkRun cb n).uReach R s) ∧
      (∀ n : ℕ, ∀ R ∈ (frameworkRun cb n).exploredBsccs, ∀ s ∈ R,
        (frameworkRun cb n).lReach R s = 1) := by
  classical
  let cb := samplingCallbacksGen κ P_seq uFn dSel dRef rSel
  have hexplore_sub_sup (st : FrameworkState S) (B_next : Finset (Finset S))
      (hst : IsSoundFrameworkState κ st) (hmono : st.exploredBsccs ⊆ B_next)
      (hsub : B_next ⊆ bsccs κ)
      (hsub_sup : ∀ R ∈ bsccs κ, ∀ s : S,
        st.lReach R s ≤ expectedStep κ s (st.lReach R) ∧
          expectedStep κ s (st.uReach R) ≤ st.uReach R s) :
      ∀ R ∈ bsccs κ, ∀ s : S,
        (frameworkExploreStep B_next st).lReach R s ≤
          expectedStep κ s ((frameworkExploreStep B_next st).lReach R) ∧
        expectedStep κ s ((frameworkExploreStep B_next st).uReach R) ≤
          (frameworkExploreStep B_next st).uReach R s := by
    intro R hR s
    have hexp_mono := (frameworkExploreStep_sound κ hst hmono hsub).2 R hR
    refine ⟨?_, ?_⟩
    · rw [frameworkExploreStep_lReach_def]
      split_ifs with hnew
      · have hclosed := ((mem_bsccs_iff κ R).mp hR).isClosedSet
        have hterm (y : S) :
            transProb κ s y * (frameworkExploreStep B_next st).lReach R y = transProb κ s y := by
          rw [frameworkExploreStep_lReach_def]
          by_cases hy : y ∈ R
          · simp [hnew.1, hy]
          · have h0 : κ s {y} = 0 := nonpos_iff_eq_zero.mp
              ((measure_mono (Set.singleton_subset_iff.mpr (Finset.mem_coe.not.mpr hy))).trans_eq
                ((Kernel.isClosedSet_def κ (R : Set S)).mp hclosed s (Finset.mem_coe.mpr hnew.2)))
            simp [transProb_apply, Measure.real_def, h0]
        rw [expectedStep_apply]; simp_rw [hterm]; exact (sum_transProb_eq_one κ s).ge
      · exact (hsub_sup R hR s).1.trans (expectedStep_mono κ s fun y ↦ (hexp_mono y).1)
    · rw [frameworkExploreStep_uReach_def]
      split_ifs with hnew
      · obtain ⟨R', hR'B, hR'not, hne, hsR'⟩ := hnew
        have hR' : R' ∈ bsccs κ := hsub hR'B
        have hclosed := ((mem_bsccs_iff κ R').mp hR').isClosedSet
        have hterm (y : S) :
            transProb κ s y * (frameworkExploreStep B_next st).uReach R y = 0 := by
          rw [frameworkExploreStep_uReach_def]
          by_cases hy : y ∈ R'
          · have hex_y : ∃ R'' ∈ B_next, R'' ∉ st.exploredBsccs ∧ R'' ≠ R ∧ y ∈ R'' :=
              ⟨R', hR'B, hR'not, hne, hy⟩
            simp [hex_y]
          · have h0 : κ s {y} = 0 := nonpos_iff_eq_zero.mp
              ((measure_mono (Set.singleton_subset_iff.mpr (Finset.mem_coe.not.mpr hy))).trans_eq
                ((Kernel.isClosedSet_def κ (R' : Set S)).mp hclosed s (Finset.mem_coe.mpr hsR')))
            simp [transProb_apply, Measure.real_def, h0]
        rw [expectedStep_apply]; simp_rw [hterm]; simp
      · exact (expectedStep_mono κ s fun y ↦ (hexp_mono y).2).trans (hsub_sup R hR s).2
  have hall : ∀ n : ℕ, IsSoundFrameworkState κ (frameworkRun cb n) ∧
      (∀ R ∈ bsccs κ, ∀ s : S,
        (frameworkRun cb n).lReach R s ≤ expectedStep κ s ((frameworkRun cb n).lReach R) ∧
          expectedStep κ s ((frameworkRun cb n).uReach R) ≤ (frameworkRun cb n).uReach R s) ∧
      (∀ R ∈ (frameworkRun cb n).exploredBsccs, ∀ s ∈ R,
        (frameworkRun cb n).lReach R s = 1) := by
    intro n; induction n with
    | zero =>
      rw [frameworkRun_zero]
      refine ⟨isSoundFrameworkState_init κ, fun R _ s ↦ ?_,
        fun _ hmem ↦ absurd (frameworkInit_exploredBsccs S ▸ hmem) (Finset.notMem_empty _)⟩
      rw [show (frameworkInit S).lReach R = fun _ ↦ 0 from funext (frameworkInit_lReach S R),
        show (frameworkInit S).uReach R = fun _ ↦ 1 from funext (frameworkInit_uReach S R)]
      exact ⟨(expectedStep_const κ s 0).ge, (expectedStep_const κ s 1).le⟩
    | succ n ih =>
      let st := frameworkRun cb n
      let st₁ := frameworkExploreStep (cb.updateBsccs n st) st
      let st₂ := frameworkDistStep cb n st₁
      have hss1 := hexplore_sub_sup st (cb.updateBsccs n st) ih.1 (hB_mono n) (hB_sub n) ih.2.1
      have hst1 := (frameworkExploreStep_sound κ ih.1 (hB_mono n) (hB_sub n)).1
      obtain ⟨hst1_B, hst1_r, hst1_d, hst1_un⟩ := (isSoundFrameworkState_iff κ st₁).mp hst1
      have hst2 : IsSoundFrameworkState κ st₂ := by
        rw [isSoundFrameworkState_iff]
        refine ⟨by dsimp only [st₂]; rw [frameworkDistStep_exploredBsccs]; exact hst1_B,
          fun R hR s ↦ by
            dsimp only [st₂]; rw [frameworkDistStep_lReach, frameworkDistStep_uReach]
            exact hst1_r R hR s,
          fun R hR hRB s hs ↦ ?_, fun R hnot s ↦ ?_⟩
        · dsimp only [st₂] at hRB ⊢
          rw [frameworkDistStep_exploredBsccs] at hRB
          rw [frameworkDistStep_lDist_def, frameworkDistStep_uDist_def]
          split_ifs with hsel
          · rw [samplingCallbacksGen_refineDist]
            have hd := hrefine R hR (st₁.lDist R) (st₁.uDist R) (hst1_d R hR hRB) s hs
            have hp := hst1_d R hR hRB s hs
            exact ⟨hp.1.trans hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.trans hp.2.2.2⟩
          · exact hst1_d R hR hRB s hs
        · dsimp only [st₂] at hnot ⊢
          rw [frameworkDistStep_exploredBsccs] at hnot
          rw [frameworkDistStep_lDist_def, frameworkDistStep_uDist_def]
          split_ifs with hsel
          · exact absurd hsel.2 hnot
          · exact hst1_un R hnot s
      obtain ⟨hst2_B, hst2_r, hst2_d, hst2_un⟩ := (isSoundFrameworkState_iff κ st₂).mp hst2
      have hss2 (R : Finset S) (hR : R ∈ bsccs κ) (s : S) :
          st₂.lReach R s ≤ expectedStep κ s (st₂.lReach R) ∧
            expectedStep κ s (st₂.uReach R) ≤ st₂.uReach R s := by
        dsimp only [st₂]; rw [frameworkDistStep_lReach, frameworkDistStep_uReach]
        exact hss1 R hR s
      have hle_next (R : Finset S) (hR : R ∈ bsccs κ) (y : S) :
          st₂.lReach R y ≤ (frameworkReachStep cb n st₂).lReach R y ∧
            (frameworkReachStep cb n st₂).uReach R y ≤ st₂.uReach R y := by
        rw [frameworkReachStep_lReach_def, frameworkReachStep_uReach_def]
        split_ifs with hsel
        · rw [samplingCallbacksGen_refineReach_fst, samplingCallbacksGen_refineReach_snd]
          split_ifs
          · exact ⟨(hss2 R hR y).1, (hss2 R hR y).2⟩
          · exact ⟨le_rfl, le_rfl⟩
        · exact ⟨le_rfl, le_rfl⟩
      have hsound_next : IsSoundFrameworkState κ (frameworkReachStep cb n st₂) := by
        rw [isSoundFrameworkState_iff]
        refine ⟨by rw [frameworkReachStep_exploredBsccs]; exact hst2_B,
          fun R hR s ↦ ?_,
          fun R hR hRB s hs ↦ by
            rw [frameworkReachStep_exploredBsccs] at hRB
            rw [frameworkReachStep_lDist, frameworkReachStep_uDist]
            exact hst2_d R hR hRB s hs,
          fun R hnot s ↦ by
            rw [frameworkReachStep_exploredBsccs] at hnot
            rw [frameworkReachStep_lDist, frameworkReachStep_uDist]
            exact hst2_un R hnot s⟩
        rw [frameworkReachStep_lReach_def, frameworkReachStep_uReach_def]
        split_ifs with hsel
        · rw [samplingCallbacksGen_refineReach_fst, samplingCallbacksGen_refineReach_snd]
          split_ifs with hsP
          · have hclosed := ((mem_bsccs_iff κ R).mp hR).isClosedSet
            have hr_eq := reachProb_eq_expectedStep_of_isClosedSet hclosed s
            exact ⟨(hst2_r R hR s).1.trans (hss2 R hR s).1,
              hr_eq ▸ expectedStep_mono κ s fun y ↦ (hst2_r R hR y).2.1,
              hr_eq ▸ expectedStep_mono κ s fun y ↦ (hst2_r R hR y).2.2.1,
              (hss2 R hR s).2.trans (hst2_r R hR s).2.2.2⟩
          · exact hst2_r R hR s
        · exact hst2_r R hR s
      rw [frameworkRun_succ, frameworkStep_def]
      refine ⟨hsound_next, fun R hR s ↦ ?_, fun R hRB s hs ↦ ?_⟩
      · refine ⟨?_, ?_⟩
        · rw [frameworkReachStep_lReach_def]
          split_ifs with hsel
          · rw [samplingCallbacksGen_refineReach_fst]
            split_ifs
            · exact expectedStep_mono κ s fun y ↦ (hle_next R hR y).1
            · exact (hss2 R hR s).1.trans (expectedStep_mono κ s fun y ↦ (hle_next R hR y).1)
          · exact (hss2 R hR s).1.trans (expectedStep_mono κ s fun y ↦ (hle_next R hR y).1)
        · rw [frameworkReachStep_uReach_def]
          split_ifs with hsel
          · rw [samplingCallbacksGen_refineReach_snd]
            split_ifs
            · exact expectedStep_mono κ s fun y ↦ (hle_next R hR y).2
            · exact (expectedStep_mono κ s fun y ↦ (hle_next R hR y).2).trans (hss2 R hR s).2
          · exact (expectedStep_mono κ s fun y ↦ (hle_next R hR y).2).trans (hss2 R hR s).2
      · rw [frameworkReachStep_exploredBsccs, frameworkDistStep_exploredBsccs,
          frameworkExploreStep_exploredBsccs] at hRB
        have hsn := (isSoundFrameworkState_iff κ _).mp hsound_next
        have hR : R ∈ bsccs κ := hB_sub n hRB
        have h1_st2 : st₂.lReach R s = 1 := by
          dsimp only [st₂]; rw [frameworkDistStep_lReach]
          dsimp only [st₁]; rw [frameworkExploreStep_lReach_def]
          by_cases hold : R ∈ st.exploredBsccs
          · simp only [hold, not_true_eq_false, and_false, false_and, ↓reduceIte]
            exact ih.2.2 R hold s hs
          · change R ∈ cb.updateBsccs n st at hRB
            simp [hRB, hold, hs]
        exact le_antisymm
          ((hsn.2.1 R hR s).2.1.trans (reachProb_le_one κ _ s))
          (h1_st2 ▸ (hle_next R hR s).1)
  refine ⟨(isSoundFrameworkCallbacks_iff κ cb).mpr fun n ↦ ?_,
    fun n R hR s ↦ (hall n).2.1 R hR s,
    fun n R hRB s hs ↦ (hall n).2.2 R hRB s hs⟩
  let st := frameworkRun cb n
  let st₁ := frameworkExploreStep (cb.updateBsccs n st) st
  have hss1 := hexplore_sub_sup st (cb.updateBsccs n st) (hall n).1 (hB_mono n) (hB_sub n)
    (hall n).2.1
  refine ⟨hB_mono n, hB_sub n, fun hst₁ R hR _ hRB s hs ↦ ?_, fun hst₂ R hR _ _ s ↦ ?_⟩
  · have hd1 := ((isSoundFrameworkState_iff κ st₁).mp hst₁).2.2.1 R hR hRB
    rw [samplingCallbacksGen_refineDist]
    exact hrefine R hR (st₁.lDist R) (st₁.uDist R) hd1 s hs
  · have hr2 := ((isSoundFrameworkState_iff κ _).mp hst₂).2.1 R hR
    rw [samplingCallbacksGen_refineReach_fst, samplingCallbacksGen_refineReach_snd,
      frameworkDistStep_lReach, frameworkDistStep_uReach]
    split_ifs with hsP
    · have hclosed := ((mem_bsccs_iff κ R).mp hR).isClosedSet
      have hr_eq := reachProb_eq_expectedStep_of_isClosedSet hclosed s
      exact ⟨(hss1 R hR s).1,
        hr_eq ▸ expectedStep_mono κ s fun y ↦ by
          have := (hr2 y).2.1; rwa [frameworkDistStep_lReach] at this,
        hr_eq ▸ expectedStep_mono κ s fun y ↦ by
          have := (hr2 y).2.2.1; rwa [frameworkDistStep_uReach] at this,
        (hss1 R hR s).2⟩
    · exact ⟨le_rfl,
        by have := (hr2 s).2.1; rwa [frameworkDistStep_lReach] at this,
        by have := (hr2 s).2.2.1; rwa [frameworkDistStep_uReach] at this,
        le_rfl⟩

/-- 3-state Markov transition rows for Erratum 2: `0 → 1` w.p. `1`; `1 → 1` w.p. `1/2` and
`1 → 2` w.p. `1/2`; `2 → 2` w.p. `1`. -/
noncomputable def errata2Row (s t : Fin 3) : ℝ :=
  match s with
  | 0 => ![0, 1, 0] t
  | 1 => ![0, 1 / 2, 1 / 2] t
  | 2 => ![0, 0, 1] t

@[simp] theorem errata2Row_apply (s t : Fin 3) :
    errata2Row s t =
      match s with
      | 0 => ![0, 1, 0] t
      | 1 => ![0, 1 / 2, 1 / 2] t
      | 2 => ![0, 0, 1] t := by rfl

theorem isProbDist_errata2Row (s : Fin 3) : IsProbDist (errata2Row s) := by
  rw [isProbDist_iff]; refine ⟨fun t ↦ ?_, ?_⟩
  · fin_cases s <;> fin_cases t <;> (dsimp [errata2Row]; norm_num)
  · fin_cases s <;> norm_num [Fin.sum_univ_three, errata2Row]

/-- 3-state Markov kernel for Erratum 2 (`Fin 3`). -/
noncomputable def errata2Kernel : Kernel (Fin 3) (Fin 3) :=
  Kernel.ofPMF fun s ↦ (isProbDist_errata2Row s).toPMF

instance instIsMarkovKernelErrata2Kernel : IsMarkovKernel errata2Kernel := by
  unfold errata2Kernel; infer_instance

theorem transProb_errata2Kernel (s t : Fin 3) :
    transProb errata2Kernel s t = errata2Row s t := by
  rw [errata2Kernel, transProb_ofPMF, IsProbDist.toReal_toPMF_apply]

@[simp] theorem errata2Kernel_real_singleton (s t : Fin 3) :
    (errata2Kernel s).real {t} = errata2Row s t := by
  rw [← transProb_apply, transProb_errata2Kernel]

theorem bsccs_errata2Kernel : bsccs errata2Kernel = {({(2 : Fin 3)} : Finset (Fin 3))} := by
  have hcl2 : errata2Kernel.IsClosedSet ({(2 : Fin 3)} : Set (Fin 3)) := by
    have hcl_fin : errata2Kernel.IsClosedSet (({(2 : Fin 3)} : Finset (Fin 3)) : Set (Fin 3)) := by
      refine isClosedSet_of_transProb_zero errata2Kernel (K := {2}) fun x hx y hy ↦ ?_
      rw [Finset.mem_singleton] at hx hy; subst hx
      rw [transProb_errata2Kernel]
      fin_cases y <;> (try contradiction) <;> rfl
    simpa using hcl_fin
  have h2_bscc : IsBSCC errata2Kernel ({(2 : Fin 3)} : Set (Fin 3)) := by
    rw [isBSCC_iff, isSCC_iff, isStronglyConnectedSet_iff]
    refine ⟨⟨⟨⟨2, rfl⟩, fun s hs s' hs' ↦ ?_⟩, fun C' hC' hsub ↦
      Set.Subset.antisymm (fun z hz ↦ ?_) hsub⟩, hcl2⟩
    · rw [Set.mem_singleton_iff] at hs hs'; subst hs hs'
      rw [posReaches_iff]; refine ⟨1, Nat.one_pos, ?_⟩
      rw [pow_one, errata2Kernel, Kernel.ofPMF_apply_singleton, IsProbDist.toPMF_apply,
        errata2Row]; simp
    · exact hcl2.mem_of_reaches (measurableSet_singleton _) rfl
        ((isStronglyConnectedSet_iff _ C').mp hC' |>.2 2 (hsub rfl) z hz).reaches
  ext R; rw [mem_bsccs_iff, Finset.mem_singleton]
  refine ⟨fun hR ↦ ?_, by rintro rfl; simpa using h2_bscc⟩
  have hreach2 (x : Fin 3) : errata2Kernel.Reaches x 2 := by
    have h12 : errata2Kernel.Reaches 1 2 := by
      rw [Kernel.reaches_def]; refine ⟨1, ?_⟩
      rw [pow_one, errata2Kernel, Kernel.ofPMF_apply_singleton, IsProbDist.toPMF_apply, errata2Row]
      simp
    have h01 : errata2Kernel.Reaches 0 1 := by
      rw [Kernel.reaches_def]; refine ⟨1, ?_⟩
      rw [pow_one, errata2Kernel, Kernel.ofPMF_apply_singleton, IsProbDist.toPMF_apply, errata2Row]
      simp
    fin_cases x; exacts [h01.trans h12, h12, Kernel.Reaches.refl 2]
  obtain ⟨x, hx⟩ := hR.nonempty
  have h2R : (2 : Fin 3) ∈ R := Finset.mem_coe.mp
    (hR.isClosedSet.mem_of_reaches (DiscreteMeasurableSpace.forall_measurableSet _) hx (hreach2 x))
  have heq := hR.eq_of_not_disjoint h2_bscc (Set.not_disjoint_iff.mpr ⟨2, h2R, rfl⟩)
  ext z; simpa using congr_arg (z ∈ ·) heq

/-- **Erratum 2 Counterexample**: On `errata2Kernel` with `s₀ = 0` and `ε = 1 / 2`, the sampled
sequence `P_seq n = {1, 2}` (`n < 6`, entering `{2}`) and `P_seq n = {0, 1}` (`n ≥ 6`, stopping on
state repetition `0 → 1 → 1` without entering `{2}`) satisfies `IsSoundFrameworkCallbacks`,
`(S.i)`, `(S.ii)`, and **both** versions of `(S.iii)`, yet `samplingCallbacksGated` never updates
`lReach {2} 0` and has `frameworkLoopGap = 1 > 1 / 2` for all `n : ℕ`. -/
theorem samplingGatedRefineReach_not_terminating :
    let P_seq : ℕ → Finset (Fin 3) := fun n ↦ if n < 6 then {1, 2} else {0, 1}
    let entered : ℕ → Option (Finset (Fin 3)) := fun n ↦ if n < 6 then some {2} else none
    let cb := samplingCallbacksGated errata2Kernel P_seq entered
    let P_all := sampledSupport P_seq
    IsSoundFrameworkCallbacks errata2Kernel cb ∧
    IsEpsCore errata2Kernel 0 ((1 / 2 : ℝ) / 4) P_all ∧
    (∀ N : ℕ, ∃ n ≥ N, (0 : Fin 3) ∈ P_seq n) ∧
    (∀ s : Fin 3, (∀ N : ℕ, ∃ n ≥ N, s ∈ P_seq n) →
      ∀ s' ∈ P_all, 0 < transProb errata2Kernel s s' →
        ((∃ N : ℕ, ∀ n ≥ N,
            (1 / 2 : ℝ) / (4 * (((frameworkRun cb n).exploredBsccs.card : ℝ) + 1)) ≤
              samplingStepErrorPrinted (frameworkRun cb n) s s') ∨
          (∃ N : ℕ, ∀ n ≥ N,
            (1 / 2 : ℝ) / (4 * (((frameworkRun cb n).exploredBsccs.card : ℝ) + 1)) ≤
              samplingStepErrorSucc (frameworkRun cb n) s')) →
        ∀ N : ℕ, ∃ n ≥ N, s' ∈ P_seq n) ∧
    ∀ n : ℕ, frameworkLoopGap (frameworkRun cb n) 0 > 1 / 2 := by
  classical
  intro P_seq entered cb P_all
  have hgen := samplingCallbacksGen_sub_sup_and_sound errata2Kernel P_seq
    (fun n _ ↦ bsccsInCore errata2Kernel (exploredUpTo P_seq n))
    (fun n _ _ ↦ optionSingletonFinset (entered n))
    (fun R lu ↦ approxBsccHalve errata2Kernel R lu.1 lu.2)
    (fun n _ _ ↦ optionSingletonFinset (entered n))
    (fun n ↦ by
      cases n
      · rw [frameworkRun_zero, frameworkInit_exploredBsccs]; exact Finset.empty_subset _
      · rename_i m; intro R hR
        rw [frameworkRun_succ, frameworkStep_exploredBsccs, samplingCallbacksGen_updateBsccs,
          mem_bsccsInCore_iff] at hR
        exact (mem_bsccsInCore_iff _ _ _).mpr
          ⟨hR.1, hR.2.trans (monotone_exploredUpTo P_seq (Nat.le_succ m))⟩)
    (fun _ ↦ bsccsInCore_subset_bsccs _ _)
    (fun R hR l u hlu ↦ (approxBsccHalve_sound_and_halves errata2Kernel hR hlu).1)
  have hcb : IsSoundFrameworkCallbacks errata2Kernel cb := hgen.1
  have hl_in_R : ∀ n : ℕ, ∀ R ∈ (frameworkRun cb n).exploredBsccs, ∀ s ∈ R,
      (frameworkRun cb n).lReach R s = 1 := hgen.2.2
  have hP_univ : P_all = Finset.univ := by
    ext s; simp only [P_all, mem_sampledSupport_iff, Finset.mem_univ, iff_true]
    fin_cases s
    · exact ⟨6, by simp [P_seq]⟩
    · exact ⟨0, by simp [P_seq]⟩
    · exact ⟨0, by simp [P_seq]⟩
  have hcore : IsEpsCore errata2Kernel 0 ((1 / 2 : ℝ) / 4) P_all := by
    rw [isEpsCore_iff, hP_univ, Finset.coe_univ, Set.compl_univ, reachProb_empty]; norm_num
  have h2B : ({(2 : Fin 3)} : Finset (Fin 3)) ∈ bsccs errata2Kernel := by
    rw [bsccs_errata2Kernel]; simp
  have hB_upd (m : ℕ) : cb.updateBsccs m (frameworkRun cb m) = {{2}} := by
    change bsccsInCore errata2Kernel (exploredUpTo P_seq m) = {{2}}
    ext R; rw [mem_bsccsInCore_iff, bsccs_errata2Kernel, Finset.mem_singleton]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    subst h; intro x hx; rw [Finset.mem_singleton.mp hx]
    exact monotone_exploredUpTo P_seq (Nat.zero_le m)
      (subset_exploredUpTo P_seq 0 (by simp [P_seq]))
  have hB_ge1 (n : ℕ) (hn : 1 ≤ n) : (frameworkRun cb n).exploredBsccs = {{2}} := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [frameworkRun_succ, frameworkStep_exploredBsccs]; exact hB_upd m
  have href_fst (k : ℕ) (cur : FrameworkState (Fin 3)) (s : Fin 3) :
      (cb.refineReach k cur {2}).1 s =
        if s ∈ P_seq k then expectedStep errata2Kernel s (cur.lReach {2}) else cur.lReach {2} s :=
    samplingCallbacksGen_refineReach_fst errata2Kernel P_seq _ _ _ _ k cur {2} s
  have href_dist (k : ℕ) (cur : FrameworkState (Fin 3)) :
      cb.refineDist k cur {2} = approxBsccHalve errata2Kernel {2} (cur.lDist {2}) (cur.uDist {2}) :=
    rfl
  have hl0_all (n : ℕ) : (frameworkRun cb n).lReach {2} 0 = 0 := by
    induction n with
    | zero => rw [frameworkRun_zero, frameworkInit_lReach]
    | succ n ih =>
      rw [frameworkRun_succ, frameworkStep_def, frameworkReachStep_lReach_def]
      have hst1_0 : (frameworkDistStep cb n
          (frameworkExploreStep (cb.updateBsccs n (frameworkRun cb n))
            (frameworkRun cb n))).lReach {2} 0 = 0 := by
        rw [frameworkDistStep_lReach, frameworkExploreStep_lReach_def]
        have h0not : (0 : Fin 3) ∉ ({(2 : Fin 3)} : Finset (Fin 3)) := by decide
        simp [h0not, ih]
      split_ifs with hsel
      · have hn6 : n < 6 := by
          by_contra hge
          have hsel1 : {2} ∈ optionSingletonFinset (entered n) := hsel.1
          simp [entered, hge, optionSingletonFinset] at hsel1
        rw [href_fst]
        have h0notP : (0 : Fin 3) ∉ P_seq n := by simp [P_seq, hn6]
        simp [h0notP, hst1_0]
      · exact hst1_0
  have hd_halve (m : ℕ) (hm : m ≤ 6) :
      bsccDistErr (frameworkRun cb m) {2} ≤ (1 / 2 : ℝ) ^ m := by
    induction m with
    | zero =>
      rw [pow_zero, frameworkRun_zero, bsccDistErr_of_nonempty _ ⟨2, Finset.mem_singleton_self 2⟩]
      simp
    | succ m ihm =>
      have ih_prev := ihm (by omega)
      have hm6 : m < 6 := by omega
      set st := frameworkRun cb m
      set st₁ := frameworkExploreStep (cb.updateBsccs m st) st
      have hst_sound := (isSoundFrameworkState_iff errata2Kernel st).mp
        (frameworkRun_sound_and_step_mono errata2Kernel hcb m).1
      have hB1 : st₁.exploredBsccs = {{2}} := by
        dsimp only [st₁]; rw [frameworkExploreStep_exploredBsccs]; exact hB_upd m
      have h2_st1 : ({(2 : Fin 3)} : Finset (Fin 3)) ∈ st₁.exploredBsccs := by rw [hB1]; simp
      have hst1_dist (s : Fin 3) (hs : s ∈ ({2} : Finset (Fin 3))) :
          0 ≤ st₁.lDist {2} s ∧
            st₁.lDist {2} s ≤ bsccStationary errata2Kernel
              ((mem_bsccs_iff errata2Kernel {2}).mp h2B) s ∧
            bsccStationary errata2Kernel ((mem_bsccs_iff errata2Kernel {2}).mp h2B) s ≤
              st₁.uDist {2} s ∧ st₁.uDist {2} s ≤ 1 := by
        dsimp only [st₁]; rw [frameworkExploreStep_lDist, frameworkExploreStep_uDist]
        by_cases hm0 : m = 0
        · subst hm0; dsimp only [st]
          rw [frameworkRun_zero, frameworkInit_lDist, frameworkInit_uDist]
          have hp := isProbDist_bsccStationary errata2Kernel
            ((mem_bsccs_iff errata2Kernel {2}).mp h2B)
          exact ⟨le_rfl, hp.nonneg s, (Finset.single_le_sum (fun y _ ↦ hp.nonneg y)
            (Finset.mem_univ s)).trans_eq hp.sum_eq_one, le_rfl⟩
        · exact hst_sound.2.2.1 {2} h2B
            (by dsimp only [st]; rw [hB_ge1 m (Nat.pos_of_ne_zero hm0)]; simp) s hs
      have hhalve := (approxBsccHalve_sound_and_halves errata2Kernel h2B hst1_dist).2
        ⟨2, Finset.mem_singleton_self 2⟩
      have hsel : {2} ∈ cb.selectDistUpdates m st₁ st₁.exploredBsccs ∧ {2} ∈ st₁.exploredBsccs := by
        refine ⟨?_, h2_st1⟩
        change {2} ∈ optionSingletonFinset (entered m)
        simp [entered, hm6, optionSingletonFinset]
      rw [bsccDistErr_of_nonempty _ ⟨2, Finset.mem_singleton_self 2⟩]
      have heq_fn (s : Fin 3) :
          (frameworkRun cb (m + 1)).uDist {2} s - (frameworkRun cb (m + 1)).lDist {2} s =
            (approxBsccHalve errata2Kernel {2} (st₁.lDist {2}) (st₁.uDist {2})).2 s -
              (approxBsccHalve errata2Kernel {2} (st₁.lDist {2}) (st₁.uDist {2})).1 s := by
        rw [frameworkRun_succ, frameworkStep_def, frameworkReachStep_lDist,
          frameworkReachStep_uDist, frameworkDistStep_lDist_def, frameworkDistStep_uDist_def,
          ite_eq_left_of_eq_true _ _ (eq_true hsel), ite_eq_left_of_eq_true _ _ (eq_true hsel),
          href_dist]
      simp_rw [heq_fn]
      have hst1_err : (({(2 : Fin 3)} : Finset (Fin 3)).sup' ⟨2, Finset.mem_singleton_self 2⟩
          (fun s ↦ st₁.uDist {2} s - st₁.lDist {2} s)) = bsccDistErr st {2} := by
        dsimp only [st₁]; rw [frameworkExploreStep_lDist, frameworkExploreStep_uDist,
          bsccDistErr_of_nonempty st ⟨2, Finset.mem_singleton_self 2⟩]
      rw [hst1_err] at hhalve
      calc (({(2 : Fin 3)} : Finset (Fin 3)).sup' ⟨2, Finset.mem_singleton_self 2⟩ _)
          ≤ (1 / 2) * bsccDistErr st {2} := hhalve
        _ ≤ (1 / 2) * (1 / 2 : ℝ) ^ m := mul_le_mul_of_nonneg_left ih_prev (by norm_num)
        _ = (1 / 2 : ℝ) ^ (m + 1) := by ring
  have hd_6 : bsccDistErr (frameworkRun cb 6) {2} ≤ 1 / 64 :=
    (hd_halve 6 le_rfl).trans_eq (by norm_num)
  have hl1_step (m : ℕ) (hm : m < 6) :
      (frameworkRun cb (m + 1)).lReach {2} 1 =
        (1 / 2) * (frameworkRun cb m).lReach {2} 1 + 1 / 2 := by
    set st := frameworkRun cb m
    set st₂ := frameworkDistStep cb m (frameworkExploreStep (cb.updateBsccs m st) st)
    have h2_st2 : ({(2 : Fin 3)} : Finset (Fin 3)) ∈ st₂.exploredBsccs := by
      dsimp only [st₂]; rw [frameworkDistStep_exploredBsccs, frameworkExploreStep_exploredBsccs,
        hB_upd m]; simp
    have hsel : {2} ∈ cb.selectReachUpdates m st₂ st₂.exploredBsccs ∧ {2} ∈ st₂.exploredBsccs := by
      refine ⟨?_, h2_st2⟩
      change {2} ∈ optionSingletonFinset (entered m)
      simp [entered, hm, optionSingletonFinset]
    have hst2_1 : st₂.lReach {2} 1 = st.lReach {2} 1 := by
      dsimp only [st₂]; rw [frameworkDistStep_lReach, frameworkExploreStep_lReach_def]
      have h1not : (1 : Fin 3) ∉ ({(2 : Fin 3)} : Finset (Fin 3)) := by decide
      simp [h1not]
    have hst2_2 : st₂.lReach {2} 2 = 1 := by
      dsimp only [st₂]; rw [frameworkDistStep_lReach, frameworkExploreStep_lReach_def]
      by_cases hold : ({(2 : Fin 3)} : Finset (Fin 3)) ∈ st.exploredBsccs
      · simp only [hold, not_true_eq_false, and_false, false_and, ↓reduceIte]
        exact hl_in_R m {2} hold 2 (Finset.mem_singleton_self 2)
      · have hB1 : ({(2 : Fin 3)} : Finset (Fin 3)) ∈ cb.updateBsccs m st := by
          dsimp only [st]; rw [hB_upd m]; simp
        simp [hB1, hold]
    rw [frameworkRun_succ, frameworkStep_def, frameworkReachStep_lReach_def,
      ite_eq_left_of_eq_true _ _ (eq_true hsel), href_fst]
    have h1P : (1 : Fin 3) ∈ P_seq m := by simp [P_seq, hm]
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1P), expectedStep_apply, Fin.sum_univ_three, hst2_1,
      hst2_2]
    simp only [transProb_apply, errata2Kernel_real_singleton, errata2Row_apply]
    norm_num
  have hl1_6 : (frameworkRun cb 6).lReach {2} 1 = 63 / 64 := by
    have h0 : (frameworkRun cb 0).lReach {2} 1 = 0 := by
      rw [frameworkRun_zero, frameworkInit_lReach]
    linarith [hl1_step 0 (by omega), hl1_step 1 (by omega), hl1_step 2 (by omega),
      hl1_step 3 (by omega), hl1_step 4 (by omega), hl1_step 5 (by omega)]
  refine ⟨hcb, hcore, fun N ↦ ⟨max N 6, le_max_left _ _, by simp [P_seq]⟩, ?_, fun n ↦ ?_⟩
  · intro s hs_inf s' _ htp hcond
    have hs_01 : s = 0 ∨ s = 1 := by
      by_contra hnot
      have hs2 : s = 2 := by fin_cases s <;> tauto
      subst hs2
      obtain ⟨n, hn6, hmem⟩ := hs_inf 6
      simp [P_seq, show ¬ (n < 6) by omega] at hmem
    rcases hs_01 with rfl | rfl
    · have hs'1 : s' = 1 := by
        rw [transProb_errata2Kernel] at htp
        fin_cases s'
        · dsimp [errata2Row] at htp; linarith
        · rfl
        · dsimp [errata2Row] at htp; linarith
      subst hs'1
      exact fun N ↦ ⟨max N 6, le_max_left _ _, by simp [P_seq]⟩
    · by_cases hs'1 : s' = 1
      · subst hs'1; exact fun N ↦ ⟨max N 6, le_max_left _ _, by simp [P_seq]⟩
      · have hs'2 : s' = 2 := by
          rw [transProb_errata2Kernel] at htp
          fin_cases s'
          · dsimp [errata2Row] at htp; linarith
          · exact absurd rfl hs'1
          · rfl
        subst hs'2; exfalso
        rcases hcond with ⟨N, hN⟩ | ⟨N, hN⟩
        · let m := max N 6
          have hm6 : 6 ≤ m := le_max_right _ _
          have hBm := hB_ge1 m (by omega)
          have hval := hN m (le_max_left _ _)
          have hst_m := (isSoundFrameworkState_iff errata2Kernel _).mp
            (frameworkRun_sound_and_step_mono errata2Kernel hcb m).1
          have hu2_le : (frameworkRun cb m).uReach {2} 2 ≤ 1 := (hst_m.2.1 {2} h2B 2).2.2.2
          have hu1_le : (frameworkRun cb m).uReach {2} 1 ≤ 1 := (hst_m.2.1 {2} h2B 1).2.2.2
          have hl1_ge : 63 / 64 ≤ (frameworkRun cb m).lReach {2} 1 :=
            hl1_6 ▸ ((frameworkRun_mono_of_le errata2Kernel hcb hm6).2.1 {2} h2B 1).1
          have hd_le : bsccDistErr (frameworkRun cb m) {2} ≤ 1 / 64 :=
            (bsccDistErr_antitone_of_le errata2Kernel hcb hm6
              (by rw [hB_ge1 6 (by omega)]; simp)).trans hd_6
          have hd_nn : 0 ≤ bsccDistErr (frameworkRun cb m) {2} :=
            bsccDistErr_nonneg _ fun x hx ↦
              (hst_m.2.2.1 {2} h2B (by rw [hBm]; simp) x hx).2.1.trans
                (hst_m.2.2.1 {2} h2B (by rw [hBm]; simp) x hx).2.2.1
          have hneB : (frameworkRun cb m).exploredBsccs.Nonempty := by rw [hBm]; simp
          rw [samplingStepErrorPrinted_of_nonempty _ hneB] at hval
          simp only [hBm, Finset.card_singleton, Finset.sup'_singleton, reachErr_apply] at hval
          have hmul : (frameworkRun cb m).uReach {2} 2 * bsccDistErr (frameworkRun cb m) {2} ≤
              1 / 64 := (mul_le_of_le_one_left hd_nn hu2_le).trans hd_le
          linarith
        · let m := max N 6
          have hm6 : 6 ≤ m := le_max_right _ _
          have hBm := hB_ge1 m (by omega)
          have hval := hN m (le_max_left _ _)
          have hst_m := (isSoundFrameworkState_iff errata2Kernel _).mp
            (frameworkRun_sound_and_step_mono errata2Kernel hcb m).1
          have hu2_le : (frameworkRun cb m).uReach {2} 2 ≤ 1 := (hst_m.2.1 {2} h2B 2).2.2.2
          have hl2_eq : (frameworkRun cb m).lReach {2} 2 = 1 :=
            hl_in_R m {2} (by rw [hBm]; simp) 2 (Finset.mem_singleton_self 2)
          have hd_le : bsccDistErr (frameworkRun cb m) {2} ≤ 1 / 64 :=
            (bsccDistErr_antitone_of_le errata2Kernel hcb hm6
              (by rw [hB_ge1 6 (by omega)]; simp)).trans hd_6
          have hd_nn : 0 ≤ bsccDistErr (frameworkRun cb m) {2} :=
            bsccDistErr_nonneg _ fun x hx ↦
              (hst_m.2.2.1 {2} h2B (by rw [hBm]; simp) x hx).2.1.trans
                (hst_m.2.2.1 {2} h2B (by rw [hBm]; simp) x hx).2.2.1
          have hneB : (frameworkRun cb m).exploredBsccs.Nonempty := by rw [hBm]; simp
          rw [samplingStepErrorSucc_of_nonempty _ hneB] at hval
          simp only [hBm, Finset.card_singleton, Finset.sup'_singleton, reachErr_apply,
            hl2_eq] at hval
          have hmul : (frameworkRun cb m).uReach {2} 2 * bsccDistErr (frameworkRun cb m) {2} ≤
              1 / 64 := (mul_le_of_le_one_left hd_nn hu2_le).trans hd_le
          linarith
  · by_cases hn0 : n = 0
    · subst hn0; rw [frameworkRun_zero, frameworkLoopGap_def]; simp; norm_num
    · rw [frameworkLoopGap_def, hB_ge1 n (Nat.pos_of_ne_zero hn0), Finset.sum_singleton,
        Finset.sum_singleton, hl0_all n]; norm_num

end SamplingSoundnessAndErrata2

/-! ### 3. Repaired Sampling Soundness and Theorem 5 (`stm:sampling`) -/

section SamplingTheorem5
variable {S : Type*} [MeasurableSpace S] [Fintype S] [DiscreteMeasurableSpace S]

/-- Soundness producer theorem: `samplingCallbacksApproxBscc` satisfies `IsSoundFrameworkCallbacks`
for every Markov chain `κ` and every sampled-set sequence `P_seq`. -/
theorem isSoundFrameworkCallbacks_sampling (κ : Kernel S S) [IsMarkovKernel κ]
    (P_seq : ℕ → Finset S) :
    IsSoundFrameworkCallbacks κ (samplingCallbacksApproxBscc κ P_seq) := by
  refine (samplingCallbacksGen_sub_sup_and_sound κ P_seq
    (fun n _ ↦ bsccsInCore κ (exploredUpTo P_seq n))
    (fun n _ B ↦ selectIntersected B (P_seq n))
    (fun R lu ↦ approxBsccHalve κ R lu.1 lu.2)
    (fun _ _ B ↦ B) (fun n ↦ ?_) (fun _ ↦ bsccsInCore_subset_bsccs _ _)
    (fun R hR l u hlu ↦ (approxBsccHalve_sound_and_halves κ hR hlu).1)).1
  cases n
  · rw [frameworkRun_zero, frameworkInit_exploredBsccs]; exact Finset.empty_subset _
  · rename_i m; intro R hR
    rw [frameworkRun_succ, frameworkStep_exploredBsccs, samplingCallbacksGen_updateBsccs,
      mem_bsccsInCore_iff] at hR
    exact (mem_bsccsInCore_iff _ _ _).mpr
      ⟨hR.1, hR.2.trans (monotone_exploredUpTo P_seq (Nat.le_succ m))⟩

private theorem eq_of_expectedStep_eq_max (κ : Kernel S S) [IsMarkovKernel κ]
    {f : S → ℝ} {M : ℝ} {x : S} (hsum : expectedStep κ x f = M)
    (hle : ∀ y : S, 0 < transProb κ x y → f y ≤ M) {y : S} (hy : 0 < transProb κ x y) :
    f y = M := by
  have hterm_nn (z : S) : 0 ≤ transProb κ x z * (M - f z) := by
    rcases (transProb_nonneg κ x z).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    · exact mul_nonneg hpos.le (sub_nonneg.mpr (hle z hpos))
  have hzero : ∑ z : S, transProb κ x z * (M - f z) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_transProb_eq_one κ x, one_mul,
      ← expectedStep_apply, hsum, sub_self]
  have hy0 : transProb κ x y * (M - f y) = 0 :=
    le_antisymm ((Finset.single_le_sum (fun z _ ↦ hterm_nn z) (Finset.mem_univ y)).trans_eq hzero)
      (hterm_nn y)
  rcases mul_eq_zero.mp hy0 with htp0 | hsub0 <;> linarith

/-- Unified core termination theorem for `samplingCallbacksApproxBscc`, proving Theorem 5 under
weakened joint edge-propagation conditions implied by both printed `(S.iii)` and successor
`(S.iii)`. -/
private theorem sampling_terminates_core (κ : Kernel S S) [IsMarkovKernel κ]
    (P_seq : ℕ → Finset S) (s₀ : S) {ε : ℝ} (hε : 0 < ε)
    (hcore : IsEpsCore κ s₀ (ε / 4) (sampledSupport P_seq))
    (hinit : ∀ N : ℕ, ∃ n ≥ N, s₀ ∈ P_seq n)
    (hprop_dist : ∀ s : S, (∀ N : ℕ, ∃ n ≥ N, s ∈ P_seq n) →
      ∀ s' ∈ sampledSupport P_seq, 0 < transProb κ s s' →
      ∀ R : Finset S,
        (∃ N : ℕ, ∀ n ≥ N,
          let stn := frameworkRun (samplingCallbacksApproxBscc κ P_seq) n
          R ∈ stn.exploredBsccs ∧
            ε / (4 * ((stn.exploredBsccs.card : ℝ) + 1)) ≤
              stn.uReach R s' * bsccDistErr stn R) →
        ∀ N : ℕ, ∃ n ≥ N, s' ∈ P_seq n)
    (hprop_reach : ∀ s : S, (∀ N : ℕ, ∃ n ≥ N, s ∈ P_seq n) →
      ∀ s' ∈ sampledSupport P_seq, 0 < transProb κ s s' →
      ∀ R : Finset S,
        (∃ N : ℕ, ∀ n ≥ N,
          let stn := frameworkRun (samplingCallbacksApproxBscc κ P_seq) n
          R ∈ stn.exploredBsccs ∧
            ε / (4 * ((stn.exploredBsccs.card : ℝ) + 1)) ≤ reachErr stn R s ∧
            ε / (4 * ((stn.exploredBsccs.card : ℝ) + 1)) ≤ reachErr stn R s') →
        ∀ N : ℕ, ∃ n ≥ N, s' ∈ P_seq n) :
    ∃ n : ℕ, frameworkLoopGap (frameworkRun (samplingCallbacksApproxBscc κ P_seq) n) s₀ ≤ ε ∧
      (∀ k < n, frameworkLoopGap (frameworkRun (samplingCallbacksApproxBscc κ P_seq) k) s₀ > ε) ∧
      let res := frameworkOutput (frameworkRun (samplingCallbacksApproxBscc κ P_seq) n) s₀
      ∀ s : S, 0 ≤ res.1 s ∧ res.1 s ≤ stationaryDist κ s₀ s ∧
        stationaryDist κ s₀ s ≤ res.2 s ∧ res.2 s ≤ 1 ∧ res.2 s - res.1 s ≤ ε := by
  classical
  let cb := samplingCallbacksApproxBscc κ P_seq
  let st := frameworkRun cb
  have hgen := samplingCallbacksGen_sub_sup_and_sound κ P_seq
    (fun n _ ↦ bsccsInCore κ (exploredUpTo P_seq n))
    (fun n _ B ↦ selectIntersected B (P_seq n))
    (fun R lu ↦ approxBsccHalve κ R lu.1 lu.2)
    (fun _ _ B ↦ B) (fun n ↦ by
      cases n
      · rw [frameworkRun_zero, frameworkInit_exploredBsccs]; exact Finset.empty_subset _
      · rename_i m; intro R hR
        rw [frameworkRun_succ, frameworkStep_exploredBsccs, samplingCallbacksGen_updateBsccs,
          mem_bsccsInCore_iff] at hR
        exact (mem_bsccsInCore_iff _ _ _).mpr
          ⟨hR.1, hR.2.trans (monotone_exploredUpTo P_seq (Nat.le_succ m))⟩)
    (fun _ ↦ bsccsInCore_subset_bsccs _ _)
    (fun R hR l u hlu ↦ (approxBsccHalve_sound_and_halves κ hR hlu).1)
  have hcb : IsSoundFrameworkCallbacks κ cb := hgen.1
  have hsub_sup : ∀ n : ℕ, ∀ R ∈ bsccs κ, ∀ s : S,
      (st n).lReach R s ≤ expectedStep κ s ((st n).lReach R) ∧
        expectedStep κ s ((st n).uReach R) ≤ (st n).uReach R s := hgen.2.1
  have hl_in_R : ∀ n : ℕ, ∀ R ∈ (st n).exploredBsccs, ∀ s ∈ R, (st n).lReach R s = 1 := hgen.2.2
  have hst_iff (n : ℕ) :=
    (isSoundFrameworkState_iff κ (st n)).mp (frameworkRun_sound_and_step_mono κ hcb n).1
  suffices hex : ∃ n : ℕ, frameworkLoopGap (st n) s₀ ≤ ε by
    let n_stop := Nat.find hex
    exact ⟨n_stop, Nat.find_spec hex, fun k hk ↦ lt_of_not_ge (Nat.find_min hex hk),
      framework_correct κ hcb s₀ (Nat.find_spec hex)⟩
  let P_all : Finset S := sampledSupport P_seq
  let S_inf : Finset S := Finset.univ.filter (fun s ↦ ∀ N : ℕ, ∃ n ≥ N, s ∈ P_seq n)
  have hs₀_inf : s₀ ∈ S_inf := Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, hinit⟩
  have hS_sub_P : S_inf ⊆ P_all := fun x hx ↦
    (mem_sampledSupport_iff P_seq x).mpr (by
      obtain ⟨n, _, hmem⟩ := (Finset.mem_filter.mp hx).2 0; exact ⟨n, hmem⟩)
  -- Stabilization horizon `n₀` for `exploredUpTo`
  have hex_first (x : {y // y ∈ P_all}) : ∃ n : ℕ, x.1 ∈ P_seq n :=
    (mem_sampledSupport_iff P_seq x.1).mp x.2
  choose n_first hn_first using hex_first
  let N_fin : ℕ := P_all.attach.sup n_first
  have hexplored_eq (m : ℕ) (hm : m ≥ N_fin) : exploredUpTo P_seq m = P_all := by
    refine Finset.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp hx
      exact (mem_sampledSupport_iff P_seq x).mpr ⟨k, hxk⟩
    · have hle : n_first ⟨x, hx⟩ ≤ m :=
        (Finset.le_sup (Finset.mem_attach P_all ⟨x, hx⟩)).trans hm
      exact monotone_exploredUpTo P_seq hle (subset_exploredUpTo P_seq _ (hn_first ⟨x, hx⟩))
  let B : Finset (Finset S) := bsccsInCore κ P_all
  have hB_sub : B ⊆ bsccs κ := bsccsInCore_subset_bsccs κ P_all
  let n₀ : ℕ := N_fin + 1
  have hB_upd (m : ℕ) (hm : m ≥ N_fin) : cb.updateBsccs m (st m) = B := by
    dsimp only [cb, samplingCallbacksApproxBscc, samplingCallbacks]
    rw [samplingCallbacksGen_updateBsccs, hexplored_eq m hm]
  have hB_eq (n : ℕ) (hn : n ≥ n₀) : (st n).exploredBsccs = B := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    dsimp only [st]; rw [frameworkRun_succ, frameworkStep_exploredBsccs]
    exact hB_upd m (by omega)
  -- Lower reachability bound stays bounded by `reachProb (coreAbsorbKernel κ P_all)`
  have hl_le_core (n : ℕ) (R : Finset S) (hRB : R ∈ B) (x : S) :
      (st n).lReach R x ≤ reachProb (coreAbsorbKernel κ P_all) (R : Set S) x := by
    obtain ⟨hR, hRP⟩ := (mem_bsccsInCore_iff κ P_all R).mp hRB
    have hcl_core :=
      isClosedSet_coreAbsorbKernel_of_subset κ hRP ((mem_bsccs_iff κ R).mp hR).isClosedSet
    induction n generalizing x with
    | zero =>
      dsimp only [st]; rw [frameworkRun_zero, frameworkInit_lReach]
      exact reachProb_nonneg _ _ x
    | succ m ihm =>
      have hst1_le (y : S) :
          (frameworkDistStep cb m (frameworkExploreStep (cb.updateBsccs m (st m)) (st m))).lReach
            R y ≤ reachProb (coreAbsorbKernel κ P_all) (R : Set S) y := by
        rw [frameworkDistStep_lReach, frameworkExploreStep_lReach_def]
        split_ifs with hnew
        · rw [reachProb_of_mem _ (Finset.mem_coe.mpr hnew.2)]
        · exact ihm y
      dsimp only [st]; rw [frameworkRun_succ, frameworkStep_def, frameworkReachStep_lReach_def]
      split_ifs with hsel
      · dsimp only [cb, samplingCallbacksApproxBscc, samplingCallbacks]
        rw [samplingCallbacksGen_refineReach_fst]
        split_ifs with hxP
        · have hxP_all : x ∈ P_all := (mem_sampledSupport_iff P_seq x).mpr ⟨m, hxP⟩
          rw [reachProb_eq_expectedStep_of_isClosedSet hcl_core x,
            expectedStep_coreAbsorbKernel_of_mem κ hxP_all]
          exact expectedStep_mono κ x hst1_le
        · exact hst1_le x
      · exact hst1_le x
  -- Pointwise monotone limit `l_inf`
  let l_inf (R : Finset S) (x : S) : ℝ := ⨆ n : ℕ, (st n).lReach R x
  have hl_tendsto (R : Finset S) (hRB : R ∈ B) (x : S) :
      Tendsto (fun n ↦ (st n).lReach R x) atTop (𝓝 (l_inf R x)) := by
    have hR : R ∈ bsccs κ := hB_sub hRB
    refine tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n ↦
      ((frameworkRun_sound_and_step_mono κ hcb n).2.2.1 R hR x).1) ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact ((hst_iff n).2.1 R hR x).2.1.trans (reachProb_le_one κ _ x)
  have hl_bounds (R : Finset S) (hRB : R ∈ B) (x : S) :
      0 ≤ l_inf R x ∧ l_inf R x ≤ reachProb (coreAbsorbKernel κ P_all) (R : Set S) x :=
    ⟨ge_of_tendsto' (hl_tendsto R hRB x) fun n ↦ ((hst_iff n).2.1 R (hB_sub hRB) x).1,
     le_of_tendsto' (hl_tendsto R hRB x) fun n ↦ hl_le_core n R hRB x⟩
  have hl_le_lim (R : Finset S) (hRB : R ∈ B) (n : ℕ) (x : S) :
      (st n).lReach R x ≤ l_inf R x :=
    ge_of_tendsto (hl_tendsto R hRB x)
      (eventually_atTop.mpr ⟨n, fun m hm ↦
        ((frameworkRun_mono_of_le κ hcb hm).2.1 R (hB_sub hRB) x).1⟩)
  have hl_eq_one_of_mem (R : Finset S) (hRB : R ∈ B) {x : S} (hx : x ∈ R) :
      l_inf R x = 1 :=
    le_antisymm
      ((hl_bounds R hRB x).2.trans (reachProb_le_one _ _ x))
      ((hl_in_R n₀ R (by rw [hB_eq n₀ le_rfl]; exact hRB) x hx) ▸ hl_le_lim R hRB n₀ x)
  -- Harmonicity of `l_inf R` on `S_inf`
  have hl_harmonic (R : Finset S) (hRB : R ∈ B) {x : S} (hx : x ∈ S_inf) :
      l_inf R x = expectedStep κ x (l_inf R) := by
    have hR : R ∈ bsccs κ := hB_sub hRB
    have hexp_tend : Tendsto (fun n ↦ expectedStep κ x ((st n).lReach R)) atTop
        (𝓝 (expectedStep κ x (l_inf R))) := by
      simp_rw [expectedStep_apply]
      exact tendsto_finsetSum Finset.univ fun y _ ↦ tendsto_const_nhds.mul (hl_tendsto R hRB y)
    refine le_antisymm
      (le_of_tendsto' (hl_tendsto R hRB x) fun n ↦
        (hsub_sup n R hR x).1.trans (expectedStep_mono κ x fun y ↦ hl_le_lim R hRB n y))
      (le_of_tendsto' hexp_tend fun N ↦ ?_)
    obtain ⟨n, hn_ge, hxPn⟩ := (Finset.mem_filter.mp hx).2 (max N n₀)
    have hnN : N ≤ n := (le_max_left _ _).trans hn_ge
    have hn0 : n₀ ≤ n := (le_max_right _ _).trans hn_ge
    have hstep_eq : (st (n + 1)).lReach R x = expectedStep κ x ((st n).lReach R) := by
      let st₂ := frameworkDistStep cb n (frameworkExploreStep (cb.updateBsccs n (st n)) (st n))
      have hB1 : cb.updateBsccs n (st n) = B := hB_upd n (by omega)
      have hB0 : (st n).exploredBsccs = B := hB_eq n hn0
      have hB_st2 : st₂.exploredBsccs = B := by
        dsimp only [st₂]; rw [frameworkDistStep_exploredBsccs, frameworkExploreStep_exploredBsccs]
        exact hB1
      have hsel : R ∈ cb.selectReachUpdates n st₂ st₂.exploredBsccs ∧ R ∈ st₂.exploredBsccs := by
        have hr_eq : cb.selectReachUpdates n st₂ st₂.exploredBsccs = st₂.exploredBsccs := rfl
        rw [hr_eq, hB_st2]; exact ⟨hRB, hRB⟩
      have hst2_eq : st₂.lReach R = (st n).lReach R := by
        ext y; dsimp only [st₂]
        rw [frameworkDistStep_lReach, frameworkExploreStep_lReach_def, hB1, hB0]; simp
      have href_fst : (cb.refineReach n st₂ R).1 x =
          if x ∈ P_seq n then expectedStep κ x (st₂.lReach R) else st₂.lReach R x :=
        samplingCallbacksGen_refineReach_fst κ P_seq
          (fun k _ ↦ bsccsInCore κ (exploredUpTo P_seq k))
          (fun k _ B' ↦ selectIntersected B' (P_seq k))
          (fun R' lu ↦ approxBsccHalve κ R' lu.1 lu.2) (fun _ _ B' ↦ B') n st₂ R x
      dsimp only [st]
      rw [frameworkRun_succ, frameworkStep_def, frameworkReachStep_lReach_def,
        ite_eq_left_of_eq_true _ _ (eq_true hsel), href_fst, hst2_eq,
        ite_eq_left_of_eq_true _ _ (eq_true hxPn)]
    calc expectedStep κ x ((st N).lReach R)
        ≤ expectedStep κ x ((st n).lReach R) :=
          expectedStep_mono κ x fun y ↦ ((frameworkRun_mono_of_le κ hcb hnN).2.1 R hR y).1
      _ = (st (n + 1)).lReach R x := hstep_eq.symm
      _ ≤ l_inf R x := hl_le_lim R hRB (n + 1) x
  -- Distribution error limit `e_inf R`
  let e_inf (R : Finset S) : ℝ := ⨅ m : ℕ, bsccDistErr (st (n₀ + m)) R
  have he_tendsto (R : Finset S) (hRB : R ∈ B) :
      Tendsto (fun n ↦ bsccDistErr (st n) R) atTop (𝓝 (e_inf R)) := by
    refine (tendsto_add_atTop_iff_nat n₀).mp ?_
    simp_rw [Nat.add_comm _ n₀]
    refine tendsto_atTop_ciInf (antitone_nat_of_succ_le fun m ↦
      bsccDistErr_antitone_of_le κ hcb (Nat.le_succ (n₀ + m))
        (by rw [hB_eq (n₀ + m) (Nat.le_add_right n₀ m)]; exact hRB)) ⟨0, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact bsccDistErr_nonneg _ fun y hy ↦
      ((hst_iff (n₀ + m)).2.2.1 R (hB_sub hRB)
        (by rw [hB_eq _ (Nat.le_add_right n₀ m)]; exact hRB) y hy).2.1.trans
      ((hst_iff (n₀ + m)).2.2.1 R (hB_sub hRB)
        (by rw [hB_eq _ (Nat.le_add_right n₀ m)]; exact hRB) y hy).2.2.1
  have he_bounds (R : Finset S) (hRB : R ∈ B) :
      0 ≤ e_inf R ∧ e_inf R ≤ 1 ∧ ∀ n ≥ n₀, e_inf R ≤ bsccDistErr (st n) R := by
    have hlim_ge (n : ℕ) (hn : n ≥ n₀) : e_inf R ≤ bsccDistErr (st n) R :=
      le_of_tendsto (he_tendsto R hRB) (eventually_atTop.mpr ⟨n, fun m hm ↦
        bsccDistErr_antitone_of_le κ hcb hm (by rw [hB_eq n hn]; exact hRB)⟩)
    have herr_le1 : bsccDistErr (st n₀) R ≤ 1 := by
      by_cases hne : R.Nonempty
      · rw [bsccDistErr_of_nonempty _ hne]
        refine Finset.sup'_le hne _ fun y hy ↦ ?_
        have hd := (hst_iff n₀).2.2.1 R (hB_sub hRB) (by rw [hB_eq n₀ le_rfl]; exact hRB) y hy
        linarith [hd.1, hd.2.2.2]
      · rw [bsccDistErr_of_not_nonempty _ hne]; exact zero_le_one
    have hnn : 0 ≤ e_inf R := ge_of_tendsto (he_tendsto R hRB)
      (eventually_atTop.mpr ⟨n₀, fun m hm ↦ bsccDistErr_nonneg _ fun y hy ↦
        ((hst_iff m).2.2.1 R (hB_sub hRB) (by rw [hB_eq m hm]; exact hRB) y hy).2.1.trans
          ((hst_iff m).2.2.1 R (hB_sub hRB) (by rw [hB_eq m hm]; exact hRB) y hy).2.2.1⟩)
    exact ⟨hnn, (hlim_ge n₀ le_rfl).trans herr_le1, hlim_ge⟩
  -- Nonempty `R ∩ S_inf` forces `e_inf R = 0` via error halving
  have he_zero_of_inter (R : Finset S) (hRB : R ∈ B) (hinter : (R ∩ S_inf).Nonempty) :
      e_inf R = 0 := by
    obtain ⟨x, hx_inter⟩ := hinter
    have hxR : x ∈ R := (Finset.mem_inter.mp hx_inter).1
    have hx_inf : x ∈ S_inf := (Finset.mem_inter.mp hx_inter).2
    by_contra hne0
    have he_pos : 0 < e_inf R := lt_of_le_of_ne (he_bounds R hRB).1 (Ne.symm hne0)
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (he_tendsto R hRB) (e_inf R / 2) (half_pos he_pos)
    obtain ⟨n, hn_ge, hxPn⟩ := (Finset.mem_filter.mp hx_inf).2 (max M n₀)
    have hnM : M ≤ n := (le_max_left _ _).trans hn_ge
    have hn0 : n₀ ≤ n := (le_max_right _ _).trans hn_ge
    have hdist_lt : bsccDistErr (st n) R < (3 / 2) * e_inf R := by
      have habs := (abs_lt.mp (by simpa [Real.dist_eq] using hM n hnM)).2
      linarith
    have hR : R ∈ bsccs κ := hB_sub hRB
    let st₁ := frameworkExploreStep (cb.updateBsccs n (st n)) (st n)
    have hB1 : st₁.exploredBsccs = B := by
      dsimp only [st₁]; rw [frameworkExploreStep_exploredBsccs]; exact hB_upd n (by omega)
    have hst1_dist (y : S) (hy : y ∈ R) : 0 ≤ st₁.lDist R y ∧
        st₁.lDist R y ≤ bsccStationary κ ((mem_bsccs_iff κ R).mp hR) y ∧
        bsccStationary κ ((mem_bsccs_iff κ R).mp hR) y ≤ st₁.uDist R y ∧ st₁.uDist R y ≤ 1 := by
      dsimp only [st₁]; rw [frameworkExploreStep_lDist, frameworkExploreStep_uDist]
      exact (hst_iff n).2.2.1 R hR (by rw [hB_eq n hn0]; exact hRB) y hy
    have hhalve := (approxBsccHalve_sound_and_halves κ hR hst1_dist).2 ⟨x, hxR⟩
    have hsel : R ∈ cb.selectDistUpdates n st₁ st₁.exploredBsccs ∧ R ∈ st₁.exploredBsccs := by
      refine ⟨?_, by rw [hB1]; exact hRB⟩
      dsimp only [cb, samplingCallbacksApproxBscc, samplingCallbacks]
      rw [samplingCallbacksGen_selectDistUpdates, hB1, mem_selectIntersected_iff]
      exact ⟨hRB, ⟨x, Finset.mem_inter.mpr ⟨hxR, hxPn⟩⟩⟩
    have hnext_le : bsccDistErr (st (n + 1)) R ≤ (1 / 2) * bsccDistErr (st n) R := by
      rw [bsccDistErr_of_nonempty _ ⟨x, hxR⟩, bsccDistErr_of_nonempty _ ⟨x, hxR⟩]
      have heq_fn (y : S) :
          (st (n + 1)).uDist R y - (st (n + 1)).lDist R y =
            (approxBsccHalve κ R (st₁.lDist R) (st₁.uDist R)).2 y -
              (approxBsccHalve κ R (st₁.lDist R) (st₁.uDist R)).1 y := by
        dsimp only [st]; rw [frameworkRun_succ, frameworkStep_def, frameworkReachStep_lDist,
          frameworkReachStep_uDist, frameworkDistStep_lDist_def, frameworkDistStep_uDist_def,
          ite_eq_left_of_eq_true _ _ (eq_true hsel), ite_eq_left_of_eq_true _ _ (eq_true hsel)]
        rfl
      simp_rw [heq_fn]
      have hst1_eq : (R.sup' ⟨x, hxR⟩ (fun y ↦ st₁.uDist R y - st₁.lDist R y)) =
          R.sup' ⟨x, hxR⟩ (fun y ↦ (st n).uDist R y - (st n).lDist R y) := by
        dsimp only [st₁]; rw [frameworkExploreStep_lDist, frameworkExploreStep_uDist]
      rwa [hst1_eq] at hhalve
    have hge_next : e_inf R ≤ bsccDistErr (st (n + 1)) R :=
      (he_bounds R hRB).2.2 (n + 1) (by omega)
    linarith
  let τ : ℝ := ε / (4 * ((B.card : ℝ) + 1))
  have hden_pos : 0 < 4 * ((B.card : ℝ) + 1) := by positivity
  have hτ_pos : 0 < τ := div_pos hε hden_pos
  -- Claim 1 (Maximum Principle for `l_inf R`): `l_inf R s₀ * e_inf R < τ` for all `R ∈ B`
  have hdist_lt_tau (R : Finset S) (hRB : R ∈ B) : l_inf R s₀ * e_inf R < τ := by
    by_contra! hge
    have he_pos : 0 < e_inf R := by
      by_contra hle0
      have he0 : e_inf R = 0 := le_antisymm (not_lt.mp hle0) (he_bounds R hRB).1
      rw [he0, mul_zero] at hge; linarith
    have hdisj : R ∩ S_inf = ∅ := by
      by_contra hne
      exact he_pos.ne' (he_zero_of_inter R hRB (Finset.nonempty_iff_ne_empty.mpr hne))
    let M_l : ℝ := S_inf.sup' ⟨s₀, hs₀_inf⟩ (l_inf R)
    have hs₀_le_Ml : l_inf R s₀ ≤ M_l := Finset.le_sup' (l_inf R) hs₀_inf
    have htau_le_Ml_e : τ ≤ M_l * e_inf R :=
      hge.trans (mul_le_mul_of_nonneg_right hs₀_le_Ml (he_bounds R hRB).1)
    have hMl_ge_tau : τ ≤ M_l :=
      htau_le_Ml_e.trans (mul_le_of_le_one_right ((hl_bounds R hRB s₀).1.trans hs₀_le_Ml)
        (he_bounds R hRB).2.1)
    let K_l : Finset S := S_inf.filter (fun x ↦ l_inf R x = M_l)
    have hKl_ne : K_l.Nonempty := by
      obtain ⟨x, hx, hxeq⟩ := Finset.exists_mem_eq_sup' ⟨s₀, hs₀_inf⟩ (l_inf R)
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxeq.symm⟩⟩
    have hRP : R ⊆ P_all := ((mem_bsccsInCore_iff κ P_all R).mp hRB).2
    have hKl_closed : κ.IsClosedSet (K_l : Set S) := by
      refine isClosedSet_of_transProb_zero κ (K := K_l) fun x hx y hy_not ↦ ?_
      by_contra htp_ne0
      have htp_pos : 0 < transProb κ x y :=
        lt_of_le_of_ne (transProb_nonneg κ x y) (Ne.symm htp_ne0)
      have hx_inf : x ∈ S_inf := (Finset.mem_filter.mp hx).1
      have hx_eq : l_inf R x = M_l := (Finset.mem_filter.mp hx).2
      have hle_all (z : S) (hz_pos : 0 < transProb κ x z) : l_inf R z ≤ M_l := by
        by_cases hzP : z ∈ P_all
        · by_cases hlt : l_inf R z < M_l
          · exact hlt.le
          · have hge_z : M_l ≤ l_inf R z := not_lt.mp hlt
            have hz_inf_fn : ∀ N : ℕ, ∃ n ≥ N, z ∈ P_seq n := by
              refine hprop_dist x (Finset.mem_filter.mp hx_inf).2 z hzP hz_pos R
                ⟨n₀, fun n hn ↦ ?_⟩
              have hBn : (st n).exploredBsccs = B := hB_eq n hn
              have hu_ge : M_l ≤ (st n).uReach R z :=
                hge_z.trans ((hl_bounds R hRB z).2.trans
                  ((reachProb_coreAbsorbKernel_le_reachProb κ hRP z).trans
                    ((hst_iff n).2.1 R (hB_sub hRB) z).2.2.1))
              dsimp only; rw [hBn]
              exact ⟨hRB, htau_le_Ml_e.trans (mul_le_mul hu_ge ((he_bounds R hRB).2.2 n hn)
                (he_bounds R hRB).1 ((hτ_pos.le.trans hMl_ge_tau).trans hu_ge))⟩
            exact Finset.le_sup' (l_inf R) (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_inf_fn⟩)
        · have hz0 : l_inf R z = 0 := le_antisymm
            ((hl_bounds R hRB z).2.trans_eq
              (reachProb_coreAbsorbKernel_eq_zero_of_notMem κ hRP hzP))
            (hl_bounds R hRB z).1
          linarith
      have hy_eq : l_inf R y = M_l :=
        eq_of_expectedStep_eq_max κ ((hl_harmonic R hRB hx_inf).symm.trans hx_eq) hle_all htp_pos
      have hyP : y ∈ P_all := by
        by_contra hnotP
        have hy0 := reachProb_coreAbsorbKernel_eq_zero_of_notMem κ hRP hnotP
        have := (hl_bounds R hRB y).2
        linarith
      have hy_inf_fn : ∀ N : ℕ, ∃ n ≥ N, y ∈ P_seq n := by
        refine hprop_dist x (Finset.mem_filter.mp hx_inf).2 y hyP htp_pos R ⟨n₀, fun n hn ↦ ?_⟩
        have hBn : (st n).exploredBsccs = B := hB_eq n hn
        have hu_ge : M_l ≤ (st n).uReach R y :=
          hy_eq.symm.le.trans ((hl_bounds R hRB y).2.trans
            ((reachProb_coreAbsorbKernel_le_reachProb κ hRP y).trans
              ((hst_iff n).2.1 R (hB_sub hRB) y).2.2.1))
        dsimp only; rw [hBn]
        exact ⟨hRB, htau_le_Ml_e.trans (mul_le_mul hu_ge ((he_bounds R hRB).2.2 n hn)
          (he_bounds R hRB).1 ((hτ_pos.le.trans hMl_ge_tau).trans hu_ge))⟩
      exact hy_not (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy_inf_fn⟩, hy_eq⟩)
    obtain ⟨R', hR'_bscc, hR'_sub⟩ := exists_bscc_subset_of_isClosedSet κ hKl_ne hKl_closed
    obtain ⟨z, hz⟩ := ((mem_bsccs_iff κ R').mp hR'_bscc).nonempty
    have hzR' : z ∈ R' := Finset.mem_coe.mp hz
    have hzKl : z ∈ K_l := hR'_sub hzR'
    have hz_inf : z ∈ S_inf := (Finset.mem_filter.mp hzKl).1
    have hz_eq : l_inf R z = M_l := (Finset.mem_filter.mp hzKl).2
    have hR'_eq_R : R' = R := by
      by_contra hne
      have hr0 := reachProb_bscc_eq_zero_of_mem_other κ ((mem_bsccs_iff κ R').mp hR'_bscc)
        ((mem_bsccs_iff κ R).mp (hB_sub hRB)) (fun h ↦ hne (Finset.coe_inj.mp h)) hzR'
      have hle0 : l_inf R z ≤ 0 := (hl_bounds R hRB z).2.trans
        ((reachProb_coreAbsorbKernel_le_reachProb κ hRP z).trans_eq hr0)
      linarith
    subst hR'_eq_R
    have hmem : z ∈ R' ∩ S_inf := Finset.mem_inter.mpr ⟨hzR', hz_inf⟩
    rw [hdisj] at hmem; exact Finset.notMem_empty z hmem
  -- Claim 2 (Maximum Principle for `d R`): restricted reachability gap `< τ`
  have hreach_lt_tau (R : Finset S) (hRB : R ∈ B) :
      reachProb (coreAbsorbKernel κ P_all) (R : Set S) s₀ - l_inf R s₀ < τ := by
    have hRP : R ⊆ P_all := ((mem_bsccsInCore_iff κ P_all R).mp hRB).2
    let d (x : S) : ℝ := reachProb (coreAbsorbKernel κ P_all) (R : Set S) x - l_inf R x
    have hd_le_reachErr (x : S) (n : ℕ) : d x ≤ reachErr (st n) R x := by
      have hc_le := reachProb_coreAbsorbKernel_le_reachProb κ hRP x
      have hu_ge := ((hst_iff n).2.1 R (hB_sub hRB) x).2.2.1
      have hl_le := hl_le_lim R hRB n x
      rw [reachErr_apply]; dsimp only [d]; linarith
    have hd_zero_notP {x : S} (hx : x ∉ P_all) : d x = 0 := by
      have hc0 := reachProb_coreAbsorbKernel_eq_zero_of_notMem κ hRP hx
      have hl0 : l_inf R x = 0 := le_antisymm ((hl_bounds R hRB x).2.trans_eq hc0)
        (hl_bounds R hRB x).1
      dsimp only [d]; rw [hc0, hl0, sub_self]
    have hd_zero_B {R' : Finset S} (hR'B : R' ∈ B) {x : S} (hx : x ∈ R') : d x = 0 := by
      by_cases hne : R' = R
      · subst hne; dsimp only [d]
        rw [reachProb_of_mem _ (Finset.mem_coe.mpr hx), hl_eq_one_of_mem R' hR'B hx, sub_self]
      · have hc0 := reachProb_coreAbsorbKernel_eq_zero_of_mem_other_bscc κ (hB_sub hRB)
          (hB_sub hR'B) ((mem_bsccsInCore_iff κ P_all R').mp hR'B).2 hne hx
        have hl0 : l_inf R x = 0 := le_antisymm ((hl_bounds R hRB x).2.trans_eq hc0)
          (hl_bounds R hRB x).1
        dsimp only [d]; rw [hc0, hl0, sub_self]
    by_contra! hge
    let M_d : ℝ := S_inf.sup' ⟨s₀, hs₀_inf⟩ d
    have hMd_ge_tau : τ ≤ M_d := hge.trans (Finset.le_sup' d hs₀_inf)
    let K_d : Finset S := S_inf.filter (fun x ↦ d x = M_d)
    have hKd_ne : K_d.Nonempty := by
      obtain ⟨x, hx, hxeq⟩ := Finset.exists_mem_eq_sup' ⟨s₀, hs₀_inf⟩ d
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxeq.symm⟩⟩
    have hKd_closed : κ.IsClosedSet (K_d : Set S) := by
      refine isClosedSet_of_transProb_zero κ (K := K_d) fun x hx y hy_not ↦ ?_
      by_contra htp_ne0
      have htp_pos : 0 < transProb κ x y :=
        lt_of_le_of_ne (transProb_nonneg κ x y) (Ne.symm htp_ne0)
      have hx_inf : x ∈ S_inf := (Finset.mem_filter.mp hx).1
      have hx_eq : d x = M_d := (Finset.mem_filter.mp hx).2
      have hd_harm : expectedStep κ x d = M_d := by
        have hxP : x ∈ P_all := hS_sub_P hx_inf
        have hcl_core := isClosedSet_coreAbsorbKernel_of_subset κ hRP
          ((mem_bsccs_iff κ R).mp (hB_sub hRB)).isClosedSet
        have hc_step : reachProb (coreAbsorbKernel κ P_all) (R : Set S) x =
            expectedStep κ x (reachProb (coreAbsorbKernel κ P_all) (R : Set S)) := by
          rw [reachProb_eq_expectedStep_of_isClosedSet hcl_core x,
            expectedStep_coreAbsorbKernel_of_mem κ hxP]
        have hl_step := hl_harmonic R hRB hx_inf
        have hexp_sub : expectedStep κ x d =
            expectedStep κ x (reachProb (coreAbsorbKernel κ P_all) (R : Set S)) -
              expectedStep κ x (l_inf R) := by
          simp_rw [expectedStep_apply, d, mul_sub]
          rw [Finset.sum_sub_distrib]
        linarith
      have hle_all (z : S) (hz_pos : 0 < transProb κ x z) : d z ≤ M_d := by
        by_cases hzP : z ∈ P_all
        · by_cases hlt : d z < M_d
          · exact hlt.le
          · have hge_z : M_d ≤ d z := not_lt.mp hlt
            have hz_inf_fn : ∀ N : ℕ, ∃ n ≥ N, z ∈ P_seq n := by
              refine hprop_reach x (Finset.mem_filter.mp hx_inf).2 z hzP hz_pos R
                ⟨n₀, fun n hn ↦ ?_⟩
              dsimp only; rw [hB_eq n hn]
              exact ⟨hRB, hMd_ge_tau.trans (hx_eq ▸ hd_le_reachErr x n),
                hMd_ge_tau.trans (hge_z.trans (hd_le_reachErr z n))⟩
            exact Finset.le_sup' d (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_inf_fn⟩)
        · rw [hd_zero_notP hzP]; linarith
      have hy_eq : d y = M_d := eq_of_expectedStep_eq_max κ hd_harm hle_all htp_pos
      have hyP : y ∈ P_all := by
        by_contra hnotP; have := hd_zero_notP hnotP; linarith
      have hy_inf_fn : ∀ N : ℕ, ∃ n ≥ N, y ∈ P_seq n := by
        refine hprop_reach x (Finset.mem_filter.mp hx_inf).2 y hyP htp_pos R ⟨n₀, fun n hn ↦ ?_⟩
        dsimp only; rw [hB_eq n hn]
        exact ⟨hRB, hMd_ge_tau.trans (hx_eq ▸ hd_le_reachErr x n),
          hMd_ge_tau.trans (hy_eq ▸ hd_le_reachErr y n)⟩
      exact hy_not (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy_inf_fn⟩, hy_eq⟩)
    obtain ⟨R', hR'_bscc, hR'_sub⟩ := exists_bscc_subset_of_isClosedSet κ hKd_ne hKd_closed
    obtain ⟨z, hz⟩ := ((mem_bsccs_iff κ R').mp hR'_bscc).nonempty
    have hzR' : z ∈ R' := Finset.mem_coe.mp hz
    have hzKd : z ∈ K_d := hR'_sub hzR'
    have hR'B : R' ∈ B := (mem_bsccsInCore_iff κ P_all R').mpr
      ⟨hR'_bscc, fun w hw ↦ hS_sub_P (Finset.mem_filter.mp (hR'_sub hw)).1⟩
    have hz0 := hd_zero_B hR'B hzR'
    have hzeq := (Finset.mem_filter.mp hzKd).2
    linarith
  -- Assemble finite stopping horizon `N_all`
  have hex_Nr (R : {x // x ∈ B}) : ∃ Nr ≥ n₀, ∀ n ≥ Nr,
      reachProb (coreAbsorbKernel κ P_all) (R.1 : Set S) s₀ - (st n).lReach R.1 s₀ < τ := by
    let gap := τ - (reachProb (coreAbsorbKernel κ P_all) (R.1 : Set S) s₀ - l_inf R.1 s₀)
    have hgap_pos : 0 < gap := sub_pos.mpr (hreach_lt_tau R.1 R.2)
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (hl_tendsto R.1 R.2 s₀) gap hgap_pos
    refine ⟨max n₀ M, le_max_left _ _, fun n hn ↦ ?_⟩
    have hdist := hM n ((le_max_right _ _).trans hn)
    have hl_close := (abs_lt.mp (by simpa [Real.dist_eq] using hdist)).1
    dsimp [gap] at hl_close; linarith
  have hex_Nd (R : {x // x ∈ B}) : ∃ Nd ≥ n₀, ∀ n ≥ Nd,
      (st n).lReach R.1 s₀ * bsccDistErr (st n) R.1 < τ := by
    let gap := τ - l_inf R.1 s₀ * e_inf R.1
    have hgap_pos : 0 < gap := sub_pos.mpr (hdist_lt_tau R.1 R.2)
    have hmul_tend := (hl_tendsto R.1 R.2 s₀).mul (he_tendsto R.1 R.2)
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hmul_tend gap hgap_pos
    refine ⟨max n₀ M, le_max_left _ _, fun n hn ↦ ?_⟩
    have hdist := hM n ((le_max_right _ _).trans hn)
    have hm_close := (abs_lt.mp (by simpa [Real.dist_eq] using hdist)).2
    dsimp [gap] at hm_close; linarith
  choose Nr hNr using hex_Nr
  choose Nd hNd using hex_Nd
  let N_all := max n₀ (max (B.attach.sup Nr) (B.attach.sup Nd))
  refine ⟨N_all, ?_⟩
  have hN_ge : N_all ≥ n₀ := le_max_left _ _
  rw [frameworkLoopGap_def, hB_eq N_all hN_ge]
  have hcard_tau : (B.card : ℝ) * τ < ε / 4 := by
    dsimp [τ]; rw [mul_div_assoc', div_lt_iff₀ hden_pos]; nlinarith
  have hsum_core := sum_coreAbsorb_reachProb_add_compl_eq_one κ P_all s₀
  have hcore_lt : reachProb κ ((P_all : Set S)ᶜ) s₀ < ε / 4 := (isEpsCore_iff _ _ _ _).mp hcore
  have hpart1 : 1 - ∑ R ∈ B, (st N_all).lReach R s₀ ≤ ε / 2 := by
    have hsub_le : ∑ R ∈ B,
        (reachProb (coreAbsorbKernel κ P_all) (R : Set S) s₀ - (st N_all).lReach R s₀) ≤
          (B.card : ℝ) * τ := by
      rw [← Finset.sum_attach B]
      calc ∑ R ∈ B.attach,
              (reachProb (coreAbsorbKernel κ P_all) (R.1 : Set S) s₀ - (st N_all).lReach R.1 s₀)
          ≤ ∑ _R ∈ B.attach, τ := Finset.sum_le_sum fun R _ ↦
            ((hNr R).2 N_all ((Finset.le_sup (Finset.mem_attach B R)).trans
              ((le_max_left _ _).trans (le_max_right _ _)))).le
        _ = (B.card : ℝ) * τ := by simp [Finset.card_attach, nsmul_eq_mul]
    rw [Finset.sum_sub_distrib] at hsub_le
    linarith
  have hpart2 : ∑ R ∈ B, (st N_all).lReach R s₀ * bsccDistErr (st N_all) R ≤ ε / 4 := by
    rw [← Finset.sum_attach B]
    calc ∑ R ∈ B.attach, (st N_all).lReach R.1 s₀ * bsccDistErr (st N_all) R.1
        ≤ ∑ _R ∈ B.attach, τ := Finset.sum_le_sum fun R _ ↦
          ((hNd R).2 N_all ((Finset.le_sup (Finset.mem_attach B R)).trans
            ((le_max_right _ _).trans (le_max_right _ _)))).le
      _ = (B.card : ℝ) * τ := by simp [Finset.card_attach, nsmul_eq_mul]
      _ ≤ ε / 4 := hcard_tau.le
  linarith

/-- **Theorem 5** (`stm:sampling`, printed `(S.iii)` version with $\mathsf{err}^{\Diamond R}_n(s)$):
Under `IsEpsCore κ s₀ (ε / 4) (sampledSupport P_seq)`, `(S.ii)`, and printed `(S.iii)`, the repaired
sampling algorithm `samplingCallbacksApproxBscc` terminates at a finite step and returns sound
`ε`-precise bounds on `stationaryDist κ s₀`. -/
theorem sampling_correct_and_terminates_printed (κ : Kernel S S) [IsMarkovKernel κ]
    (P_seq : ℕ → Finset S) (s₀ : S) {ε : ℝ} (hε : 0 < ε)
    (hcore : IsEpsCore κ s₀ (ε / 4) (sampledSupport P_seq))
    (hinit : ∀ N : ℕ, ∃ n ≥ N, s₀ ∈ P_seq n)
    (hsucc : ∀ s : S, (∀ N : ℕ, ∃ n ≥ N, s ∈ P_seq n) →
      ∀ s' ∈ sampledSupport P_seq, 0 < transProb κ s s' →
        (∃ N : ℕ, ∀ n ≥ N,
          let stn := frameworkRun (samplingCallbacksApproxBscc κ P_seq) n
          ε / (4 * ((stn.exploredBsccs.card : ℝ) + 1)) ≤
            samplingStepErrorPrinted stn s s') →
        ∀ N : ℕ, ∃ n ≥ N, s' ∈ P_seq n) :
    ∃ n : ℕ, frameworkLoopGap (frameworkRun (samplingCallbacksApproxBscc κ P_seq) n) s₀ ≤ ε ∧
      (∀ k < n, frameworkLoopGap (frameworkRun (samplingCallbacksApproxBscc κ P_seq) k) s₀ > ε) ∧
      let res := frameworkOutput (frameworkRun (samplingCallbacksApproxBscc κ P_seq) n) s₀
      ∀ s : S, 0 ≤ res.1 s ∧ res.1 s ≤ stationaryDist κ s₀ s ∧
        stationaryDist κ s₀ s ≤ res.2 s ∧ res.2 s ≤ 1 ∧ res.2 s - res.1 s ≤ ε := by
  have hcb := isSoundFrameworkCallbacks_sampling κ P_seq
  refine sampling_terminates_core κ P_seq s₀ hε hcore hinit
    (fun s hs s' hs' htp R ⟨N, hN⟩ ↦ hsucc s hs s' hs' htp ⟨N, fun n hn ↦ ?_⟩)
    (fun s hs s' hs' htp R ⟨N, hN⟩ ↦ hsucc s hs s' hs' htp ⟨N, fun n hn ↦ ?_⟩)
  · obtain ⟨hRB, hle⟩ := hN n hn
    have hst_n := (isSoundFrameworkState_iff κ _).mp (frameworkRun_sound_and_step_mono κ hcb n).1
    have hR := hst_n.1 hRB
    let stn := frameworkRun (samplingCallbacksApproxBscc κ P_seq) n
    have h1 := Finset.le_sup' (fun R' ↦ stn.uReach R' s' * bsccDistErr stn R') hRB
    have h2 : 0 ≤ stn.exploredBsccs.sup' ⟨R, hRB⟩ (fun R' ↦ reachErr stn R' s) :=
      (show 0 ≤ reachErr stn R s by
        rw [reachErr_apply]; linarith [(hst_n.2.1 R hR s).2.1, (hst_n.2.1 R hR s).2.2.1]).trans
        (Finset.le_sup' (fun R' ↦ reachErr stn R' s) hRB)
    dsimp only; rw [samplingStepErrorPrinted_of_nonempty _ ⟨R, hRB⟩]
    linarith
  · obtain ⟨hRB, hle, _⟩ := hN n hn
    have hst_n := (isSoundFrameworkState_iff κ _).mp (frameworkRun_sound_and_step_mono κ hcb n).1
    have hR := hst_n.1 hRB
    let stn := frameworkRun (samplingCallbacksApproxBscc κ P_seq) n
    have h1 : 0 ≤ stn.exploredBsccs.sup' ⟨R, hRB⟩
        (fun R' ↦ stn.uReach R' s' * bsccDistErr stn R') :=
      (mul_nonneg ((reachProb_nonneg κ _ s').trans (hst_n.2.1 R hR s').2.2.1)
        (bsccDistErr_nonneg _ fun x hx ↦
          (hst_n.2.2.1 R hR hRB x hx).2.1.trans (hst_n.2.2.1 R hR hRB x hx).2.2.1)).trans
        (Finset.le_sup' (fun R' ↦ stn.uReach R' s' * bsccDistErr stn R') hRB)
    have h2 := Finset.le_sup' (fun R' ↦ reachErr stn R' s) hRB
    dsimp only; rw [samplingStepErrorPrinted_of_nonempty _ ⟨R, hRB⟩]
    linarith

/-- **Theorem 5** (`stm:sampling`, successor `(S.iii)` version with $E_n(s')$):
Under `IsEpsCore κ s₀ (ε / 4) (sampledSupport P_seq)`, `(S.ii)`, and successor-indexed `(S.iii)`,
the repaired sampling algorithm `samplingCallbacksApproxBscc` terminates at a finite step and
returns sound `ε`-precise bounds on `stationaryDist κ s₀`. -/
theorem sampling_correct_and_terminates_succ (κ : Kernel S S) [IsMarkovKernel κ]
    (P_seq : ℕ → Finset S) (s₀ : S) {ε : ℝ} (hε : 0 < ε)
    (hcore : IsEpsCore κ s₀ (ε / 4) (sampledSupport P_seq))
    (hinit : ∀ N : ℕ, ∃ n ≥ N, s₀ ∈ P_seq n)
    (hsucc : ∀ s : S, (∀ N : ℕ, ∃ n ≥ N, s ∈ P_seq n) →
      ∀ s' ∈ sampledSupport P_seq, 0 < transProb κ s s' →
        (∃ N : ℕ, ∀ n ≥ N,
          let stn := frameworkRun (samplingCallbacksApproxBscc κ P_seq) n
          ε / (4 * ((stn.exploredBsccs.card : ℝ) + 1)) ≤
            samplingStepErrorSucc stn s') →
        ∀ N : ℕ, ∃ n ≥ N, s' ∈ P_seq n) :
    ∃ n : ℕ, frameworkLoopGap (frameworkRun (samplingCallbacksApproxBscc κ P_seq) n) s₀ ≤ ε ∧
      (∀ k < n, frameworkLoopGap (frameworkRun (samplingCallbacksApproxBscc κ P_seq) k) s₀ > ε) ∧
      let res := frameworkOutput (frameworkRun (samplingCallbacksApproxBscc κ P_seq) n) s₀
      ∀ s : S, 0 ≤ res.1 s ∧ res.1 s ≤ stationaryDist κ s₀ s ∧
        stationaryDist κ s₀ s ≤ res.2 s ∧ res.2 s ≤ 1 ∧ res.2 s - res.1 s ≤ ε := by
  have hcb := isSoundFrameworkCallbacks_sampling κ P_seq
  refine sampling_terminates_core κ P_seq s₀ hε hcore hinit
    (fun s hs s' hs' htp R ⟨N, hN⟩ ↦ hsucc s hs s' hs' htp ⟨N, fun n hn ↦ ?_⟩)
    (fun s hs s' hs' htp R ⟨N, hN⟩ ↦ hsucc s hs s' hs' htp ⟨N, fun n hn ↦ ?_⟩)
  · obtain ⟨hRB, hle⟩ := hN n hn
    have hst_n := (isSoundFrameworkState_iff κ _).mp (frameworkRun_sound_and_step_mono κ hcb n).1
    have hR := hst_n.1 hRB
    let stn := frameworkRun (samplingCallbacksApproxBscc κ P_seq) n
    have h1 := Finset.le_sup' (fun R' ↦ stn.uReach R' s' * bsccDistErr stn R') hRB
    have h2 : 0 ≤ stn.exploredBsccs.sup' ⟨R, hRB⟩ (fun R' ↦ reachErr stn R' s') :=
      (show 0 ≤ reachErr stn R s' by
        rw [reachErr_apply]; linarith [(hst_n.2.1 R hR s').2.1, (hst_n.2.1 R hR s').2.2.1]).trans
        (Finset.le_sup' (fun R' ↦ reachErr stn R' s') hRB)
    dsimp only; rw [samplingStepErrorSucc_of_nonempty _ ⟨R, hRB⟩]
    linarith
  · obtain ⟨hRB, _, hle⟩ := hN n hn
    have hst_n := (isSoundFrameworkState_iff κ _).mp (frameworkRun_sound_and_step_mono κ hcb n).1
    have hR := hst_n.1 hRB
    let stn := frameworkRun (samplingCallbacksApproxBscc κ P_seq) n
    have h1 : 0 ≤ stn.exploredBsccs.sup' ⟨R, hRB⟩
        (fun R' ↦ stn.uReach R' s' * bsccDistErr stn R') :=
      (mul_nonneg ((reachProb_nonneg κ _ s').trans (hst_n.2.1 R hR s').2.2.1)
        (bsccDistErr_nonneg _ fun x hx ↦
          (hst_n.2.2.1 R hR hRB x hx).2.1.trans (hst_n.2.2.1 R hR hRB x hx).2.2.1)).trans
        (Finset.le_sup' (fun R' ↦ stn.uReach R' s' * bsccDistErr stn R') hRB)
    have h2 := Finset.le_sup' (fun R' ↦ reachErr stn R' s') hRB
    dsimp only; rw [samplingStepErrorSucc_of_nonempty _ ⟨R, hRB⟩]
    linarith

/-- Almost-sure version of Theorem 5 (`stm:sampling`, printed `(S.iii)`). -/
theorem sampling_correct_and_terminates_printed_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (κ : Kernel S S) [IsMarkovKernel κ]
    (P_seq : Ω → ℕ → Finset S) (s₀ : S) {ε : ℝ} (hε : 0 < ε)
    (hcore : ∀ᵐ ω ∂μ, IsEpsCore κ s₀ (ε / 4) (sampledSupport (P_seq ω)))
    (hinit : ∀ᵐ ω ∂μ, ∀ N : ℕ, ∃ n ≥ N, s₀ ∈ P_seq ω n)
    (hsucc : ∀ᵐ ω ∂μ, ∀ s : S, (∀ N : ℕ, ∃ n ≥ N, s ∈ P_seq ω n) →
      ∀ s' ∈ sampledSupport (P_seq ω), 0 < transProb κ s s' →
        (∃ N : ℕ, ∀ n ≥ N,
          let stn := frameworkRun (samplingCallbacksApproxBscc κ (P_seq ω)) n
          ε / (4 * ((stn.exploredBsccs.card : ℝ) + 1)) ≤
            samplingStepErrorPrinted stn s s') →
        ∀ N : ℕ, ∃ n ≥ N, s' ∈ P_seq ω n) :
    ∀ᵐ ω ∂μ, ∃ n : ℕ,
      frameworkLoopGap (frameworkRun (samplingCallbacksApproxBscc κ (P_seq ω)) n) s₀ ≤ ε ∧
      (∀ k < n, frameworkLoopGap
        (frameworkRun (samplingCallbacksApproxBscc κ (P_seq ω)) k) s₀ > ε) ∧
      let res := frameworkOutput (frameworkRun (samplingCallbacksApproxBscc κ (P_seq ω)) n) s₀
      ∀ s : S, 0 ≤ res.1 s ∧ res.1 s ≤ stationaryDist κ s₀ s ∧
        stationaryDist κ s₀ s ≤ res.2 s ∧ res.2 s ≤ 1 ∧ res.2 s - res.1 s ≤ ε := by
  filter_upwards [hcore, hinit, hsucc] with ω hc hi hs
  exact sampling_correct_and_terminates_printed κ (P_seq ω) s₀ hε hc hi hs

/-- Almost-sure version of Theorem 5 (`stm:sampling`, successor `(S.iii)`). -/
theorem sampling_correct_and_terminates_succ_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (κ : Kernel S S) [IsMarkovKernel κ]
    (P_seq : Ω → ℕ → Finset S) (s₀ : S) {ε : ℝ} (hε : 0 < ε)
    (hcore : ∀ᵐ ω ∂μ, IsEpsCore κ s₀ (ε / 4) (sampledSupport (P_seq ω)))
    (hinit : ∀ᵐ ω ∂μ, ∀ N : ℕ, ∃ n ≥ N, s₀ ∈ P_seq ω n)
    (hsucc : ∀ᵐ ω ∂μ, ∀ s : S, (∀ N : ℕ, ∃ n ≥ N, s ∈ P_seq ω n) →
      ∀ s' ∈ sampledSupport (P_seq ω), 0 < transProb κ s s' →
        (∃ N : ℕ, ∀ n ≥ N,
          let stn := frameworkRun (samplingCallbacksApproxBscc κ (P_seq ω)) n
          ε / (4 * ((stn.exploredBsccs.card : ℝ) + 1)) ≤
            samplingStepErrorSucc stn s') →
        ∀ N : ℕ, ∃ n ≥ N, s' ∈ P_seq ω n) :
    ∀ᵐ ω ∂μ, ∃ n : ℕ,
      frameworkLoopGap (frameworkRun (samplingCallbacksApproxBscc κ (P_seq ω)) n) s₀ ≤ ε ∧
      (∀ k < n, frameworkLoopGap
        (frameworkRun (samplingCallbacksApproxBscc κ (P_seq ω)) k) s₀ > ε) ∧
      let res := frameworkOutput (frameworkRun (samplingCallbacksApproxBscc κ (P_seq ω)) n) s₀
      ∀ s : S, 0 ≤ res.1 s ∧ res.1 s ≤ stationaryDist κ s₀ s ∧
        stationaryDist κ s₀ s ≤ res.2 s ∧ res.2 s ≤ 1 ∧ res.2 s - res.1 s ≤ ε := by
  filter_upwards [hcore, hinit, hsucc] with ω hc hi hs
  exact sampling_correct_and_terminates_succ κ (P_seq ω) s₀ hε hc hi hs

/-- Concrete partial-exploration producer witness for Theorem 5: on `errata1Kernel (1 / 32)`,
sampling only `{0, 1} ⊂ Fin 3` leaves BSCC `{2}` completely unexplored (`0 < Pr[◇ P_allᶜ] < ε / 4`),
satisfies all hypotheses of Theorem 5, and terminates with sound `(1 / 2)`-precise stationary
bounds on all `3` states. -/
theorem sampling_partialCore_witness :
    let hp₀ : (0 : ℝ) < 1 / 32 := by norm_num
    let hp₁ : (1 / 32 : ℝ) < 1 := by norm_num
    let κ := errata1Kernel (1 / 32) hp₀ hp₁
    let P_seq : ℕ → Finset (Fin 3) := fun _ ↦ {0, 1}
    let P_all := sampledSupport P_seq
    P_all ≠ Finset.univ ∧
    0 < reachProb κ ((P_all : Set (Fin 3))ᶜ) 0 ∧
    IsEpsCore κ 0 ((1 / 2 : ℝ) / 4) P_all ∧
    ∃ n : ℕ, frameworkLoopGap (frameworkRun (samplingCallbacksApproxBscc κ P_seq) n) 0 ≤ 1 / 2 ∧
      let res := frameworkOutput (frameworkRun (samplingCallbacksApproxBscc κ P_seq) n) 0
      ∀ s : Fin 3, 0 ≤ res.1 s ∧ res.1 s ≤ stationaryDist κ 0 s ∧
        stationaryDist κ 0 s ≤ res.2 s ∧ res.2 s ≤ 1 ∧ res.2 s - res.1 s ≤ 1 / 2 := by
  classical
  intro hp₀ hp₁ κ P_seq P_all
  have hP_eq : P_all = {0, 1} := by
    ext x; fin_cases x <;> simp [P_all, P_seq]
  have hcompl_eq : ((P_all : Set (Fin 3))ᶜ) = {(2 : Fin 3)} := by
    ext x; rw [hP_eq]; fin_cases x <;> simp
  have hr2 : reachProb κ ({(2 : Fin 3)} : Set (Fin 3)) 0 = 1 / 32 := by
    have h2 := isBSCC_errata1Kernel_two hp₀ hp₁
    have hstat22 : stationaryDist κ 2 2 = 1 := by
      rw [congr_fun (bsccStationary_eq_stationaryDist_of_mem h2 (Set.mem_singleton 2)) 2]
      have hp := isProbDist_bsccStationary κ h2
      have hz0 := bsccStationary_eq_zero_of_notMem κ h2 (by simp : (0 : Fin 3) ∉ ({2} : Set _))
      have hz1 := bsccStationary_eq_zero_of_notMem κ h2 (by simp : (1 : Fin 3) ∉ ({2} : Set _))
      have hs := hp.sum_eq_one; rw [Fin.sum_univ_three, hz0, hz1] at hs; linarith
    have hmrt : (κ.meanReturnTime 2)⁻¹.toReal = 1 := by
      have h := stationaryDist_eq_reachProb_mul_inv_meanReturnTime κ 2 2
      rw [hstat22, reachProb_of_mem κ (Set.mem_singleton 2), one_mul] at h; exact h.symm
    have h02 := stationaryDist_eq_reachProb_mul_inv_meanReturnTime κ 0 2
    rw [stationaryDist_errata1Kernel_two hp₀ hp₁, hmrt, mul_one] at h02
    exact h02.symm
  have hcore : IsEpsCore κ 0 ((1 / 2 : ℝ) / 4) P_all := by
    rw [isEpsCore_iff, hcompl_eq, hr2]; norm_num
  have hterm := sampling_correct_and_terminates_printed κ P_seq 0 (ε := 1 / 2) (by norm_num) hcore
    (fun N ↦ ⟨N, le_rfl, by simp [P_seq]⟩)
    (fun _ _ s' hs' _ _ N ↦ by
      rw [show sampledSupport P_seq = {0, 1} from hP_eq] at hs'
      exact ⟨N, le_rfl, hs'⟩)
  obtain ⟨n, hgap, _, hres⟩ := hterm
  refine ⟨fun huniv ↦ ?_, by rw [hcompl_eq, hr2]; norm_num, hcore, n, hgap, hres⟩
  have h2 : (2 : Fin 3) ∈ P_all := huniv ▸ Finset.mem_univ 2
  rw [hP_eq] at h2; simp at h2

end SamplingTheorem5

end Papers.arxiv_2301_08137
