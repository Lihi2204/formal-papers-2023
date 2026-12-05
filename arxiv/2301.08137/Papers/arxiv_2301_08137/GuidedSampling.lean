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

public import Papers.arxiv_2301_08137.Sampling

/-!
# Guided Sampling Heuristics, Unknown-State Bounds, and Complete Instantiation

This module formalizes Appendix C (`9_appendix.tex`, lines 231–376) of
Tobias Meggendorfer, *Correct Approximation of Stationary Distributions* (`arXiv:2301.08137v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_08137.reachesFinset`, `reachProb_compl_reachesFinset_eq_zero`,
  `isEpsCore_reachesFinset`, `naiveSampling_terminates_and_correct`: reachable state core and
  termination of naive transition-following sampling (`9_appendix.tex`, lines 237–244).
* `Papers.arxiv_2301_08137.bsccTargetWeight`, `bsccTargetWeight_nonneg`,
  `reachErr_add_bsccDistErr_eq_zero_iff`, `bsccTargetWeight_eq_zero_iff`: BSCC target selection
  weights and exact zero-error characterizations (`9_appendix.tex`, lines 281–290).
* `Papers.arxiv_2301_08137.unknownErrStep`, `unknownErrRun`,
  `unknownErrRun_bounds_and_antitone`, `reachProb_unexplored_le_unknownErrRun`,
  `isEpsCore_of_unknownErrRun_lt`, `reachesFinset_subset_of_unknownErrRun_eq_zero`,
  `unknownErrRun_eq_zero_not_univ_witness`: the unknown-state bound $\mathsf{err}^{\Diamond ?}_n(s)$
  (`9_appendix.tex`, lines 291–301).
* `Papers.arxiv_2301_08137.reversePathBackprop`,
  `reversePathBackprop_eq_iterated_frameworkSteps`: equivalence between reverse-order path
  backpropagation and consecutive single-state steps of Algorithm 3 (`9_appendix.tex`,
  lines 361–375).
* `Papers.arxiv_2301_08137.Alg4Target`, `alg4GuidanceWeight`, `Alg4State`, `alg4Init`,
  `alg4Step`, `alg4Run`, `alg4Run_sound_and_correct`, `alg4_concrete_witness`: complete concrete
  instantiation (Algorithm 4, `9_appendix.tex`, lines 326–369).

## Source correspondence

* `9_appendix.tex` lines 231–376 (`app:algorithm`: Challenges for Sampling Heuristics, Our Sampling
  Mechanism, and Complete Instantiation / Algorithm 4).
* Formalization note (`9_appendix.tex` line 300): $\mathsf{err}^{\Diamond ?}_n(s_0) = 0$ implies
  that all states and BSCCs reachable from $s_0$ have been discovered
  (`reachesFinset_subset_of_unknownErrRun_eq_zero`), and $P = S$ whenever all states are reachable
  from $s_0$; unreachable states need not lie in $P$ (`unknownErrRun_eq_zero_not_univ_witness`).
-/

public section

namespace Papers.arxiv_2301_08137

open MeasureTheory ProbabilityTheory Filter Set Topology Matrix
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 1. Reachable State Set and Naive Transition-Following Sampling -/

section NaiveSampling
variable {S : Type*} [MeasurableSpace S] [Fintype S] [DiscreteMeasurableSpace S]

/-- Finset of states reachable from `s₀` in Markov chain `κ`. -/
noncomputable def reachesFinset (κ : Kernel S S) (s₀ : S) : Finset S := by
  classical exact Finset.univ.filter (fun s ↦ κ.Reaches s₀ s)

omit [DiscreteMeasurableSpace S] in
@[simp] theorem mem_reachesFinset_iff (κ : Kernel S S) (s₀ s : S) :
    s ∈ reachesFinset κ s₀ ↔ κ.Reaches s₀ s := by
  classical simp [reachesFinset]

omit [DiscreteMeasurableSpace S] in
theorem self_mem_reachesFinset (κ : Kernel S S) (s₀ : S) : s₀ ∈ reachesFinset κ s₀ :=
  (mem_reachesFinset_iff κ s₀ s₀).mpr (Kernel.Reaches.refl s₀)

omit [DiscreteMeasurableSpace S] in
theorem isClosedSet_reachesFinset (κ : Kernel S S) [IsMarkovKernel κ] (s₀ : S) :
    κ.IsClosedSet (reachesFinset κ s₀ : Set S) := by
  refine isClosedSet_of_transProb_zero κ (K := reachesFinset κ s₀) fun x hx y hy ↦ ?_
  by_contra hne0
  have hpos : 0 < transProb κ x y := lt_of_le_of_ne (transProb_nonneg κ x y) (Ne.symm hne0)
  have hmeas_pos : 0 < κ x {y} := by
    by_contra hle0
    have h0 : κ x {y} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle0)
    simp [transProb_apply, Measure.real_def, h0] at hpos
  have hxy : κ.Reaches x y := by rw [Kernel.reaches_def]; exact ⟨1, by rwa [pow_one]⟩
  exact hy ((mem_reachesFinset_iff κ s₀ y).mpr (((mem_reachesFinset_iff κ s₀ x).mp hx).trans hxy))

theorem reachProb_compl_reachesFinset_eq_zero (κ : Kernel S S) [IsMarkovKernel κ] (s₀ : S) :
    reachProb κ ((reachesFinset κ s₀ : Set S)ᶜ) s₀ = 0 := by
  refine (mem_cannotReachSet_iff_reachProb_eq_zero κ _ s₀).mp
    ((mem_cannotReachSet_iff κ _ s₀).mpr fun ⟨t, ht_compl, hreach⟩ ↦ ht_compl ?_)
  exact Finset.mem_coe.mpr ((mem_reachesFinset_iff κ s₀ t).mpr hreach)

theorem isEpsCore_reachesFinset (κ : Kernel S S) [IsMarkovKernel κ] (s₀ : S) {δ : ℝ}
    (hδ : 0 < δ) : IsEpsCore κ s₀ δ (reachesFinset κ s₀) := by
  rw [isEpsCore_iff, reachProb_compl_reachesFinset_eq_zero]; exact hδ

/-- Naive transition-following sampling (`9_appendix.tex`, lines 242–243): any sample sequence
`P_seq` visiting only states reachable from `s₀` and visiting every reachable state infinitely often
satisfies `(S.i)`–`(S.iii)` and terminates with sound `ε`-precise bounds on `stationaryDist`. -/
theorem naiveSampling_terminates_and_correct (κ : Kernel S S) [IsMarkovKernel κ]
    (P_seq : ℕ → Finset S) (s₀ : S) {ε : ℝ} (hε : 0 < ε)
    (hsub : ∀ n : ℕ, P_seq n ⊆ reachesFinset κ s₀)
    (hinf : ∀ s : S, κ.Reaches s₀ s → ∀ N : ℕ, ∃ n ≥ N, s ∈ P_seq n) :
    ∃ n : ℕ, frameworkLoopGap (frameworkRun (samplingCallbacksApproxBscc κ P_seq) n) s₀ ≤ ε ∧
      (∀ k < n, frameworkLoopGap (frameworkRun (samplingCallbacksApproxBscc κ P_seq) k) s₀ > ε) ∧
      let res := frameworkOutput (frameworkRun (samplingCallbacksApproxBscc κ P_seq) n) s₀
      ∀ s : S, 0 ≤ res.1 s ∧ res.1 s ≤ stationaryDist κ s₀ s ∧
        stationaryDist κ s₀ s ≤ res.2 s ∧ res.2 s ≤ 1 ∧ res.2 s - res.1 s ≤ ε := by
  have hP_eq : sampledSupport P_seq = reachesFinset κ s₀ := by
    ext s; simp only [mem_sampledSupport_iff, mem_reachesFinset_iff]
    refine ⟨fun ⟨n, hs⟩ ↦ (mem_reachesFinset_iff κ s₀ s).mp (hsub n hs), fun hr ↦ ?_⟩
    obtain ⟨n, _, hs⟩ := hinf s hr 0
    exact ⟨n, hs⟩
  refine sampling_correct_and_terminates_printed κ P_seq s₀ hε ?_
    (hinf s₀ (Kernel.Reaches.refl s₀)) (fun _ _ s' hs' _ _ ↦ ?_)
  · rw [hP_eq]; exact isEpsCore_reachesFinset κ s₀ (by linarith)
  · rw [hP_eq, mem_reachesFinset_iff] at hs'
    exact hinf s' hs'

end NaiveSampling

/-! ### 2. BSCC Guidance Target Weights (`9_appendix.tex`, lines 281–290) -/

section TargetWeights
variable {S : Type*} [MeasurableSpace S] [Fintype S]

/-- BSCC target-selection weight $\mathsf{err}^{\Diamond R}_n(s_0) + u^{\Diamond R}_n(s_0) \cdot
\mathsf{err}^R_n$ (`9_appendix.tex`, line 286). -/
noncomputable def bsccTargetWeight {S : Type*} (st : FrameworkState S) (s₀ : S)
    (R : Finset S) : ℝ :=
  reachErr st R s₀ + st.uReach R s₀ * bsccDistErr st R

theorem bsccTargetWeight_def {S : Type*} (st : FrameworkState S) (s₀ : S) (R : Finset S) :
    bsccTargetWeight st s₀ R = reachErr st R s₀ + st.uReach R s₀ * bsccDistErr st R := by rfl

theorem bsccTargetWeight_nonneg (κ : Kernel S S) [IsMarkovKernel κ] {st : FrameworkState S}
    (hst : IsSoundFrameworkState κ st) (s₀ : S) {R : Finset S} (hR_exp : R ∈ st.exploredBsccs) :
    0 ≤ bsccTargetWeight st s₀ R := by
  obtain ⟨hsub, hreach, hdist, _⟩ := (isSoundFrameworkState_iff κ st).mp hst
  have hR : R ∈ bsccs κ := hsub hR_exp
  have hr := hreach R hR s₀
  have herr_r : 0 ≤ reachErr st R s₀ := by rw [reachErr_apply]; linarith [hr.2.1, hr.2.2.1]
  have herr_d : 0 ≤ bsccDistErr st R :=
    bsccDistErr_nonneg st fun s hs ↦
      (hdist R hR hR_exp s hs).2.1.trans (hdist R hR hR_exp s hs).2.2.1
  rw [bsccTargetWeight_def]
  exact add_nonneg herr_r (mul_nonneg ((reachProb_nonneg κ _ s₀).trans hr.2.2.1) herr_d)

/-- Exact zero-error characterization (`9_appendix.tex`, line 287):
$\mathsf{err}^{\Diamond R}_n(s_0) + \mathsf{err}^R_n = 0$ iff both the reachability probability
from $s_0$ to $R$ and the stationary distribution of $R$ have been determined with zero error. -/
theorem reachErr_add_bsccDistErr_eq_zero_iff (κ : Kernel S S) [IsMarkovKernel κ]
    {st : FrameworkState S} (hst : IsSoundFrameworkState κ st) (s₀ : S) {R : Finset S}
    (hR_exp : R ∈ st.exploredBsccs) :
    let hR : R ∈ bsccs κ := ((isSoundFrameworkState_iff κ st).mp hst).1 hR_exp
    reachErr st R s₀ + bsccDistErr st R = 0 ↔
      (st.lReach R s₀ = reachProb κ (R : Set S) s₀ ∧
        st.uReach R s₀ = reachProb κ (R : Set S) s₀ ∧
        ∀ s ∈ R, st.lDist R s = bsccStationary κ ((mem_bsccs_iff κ R).mp hR) s ∧
          st.uDist R s = bsccStationary κ ((mem_bsccs_iff κ R).mp hR) s) := by
  intro hR
  obtain ⟨_, hreach, hdist, _⟩ := (isSoundFrameworkState_iff κ st).mp hst
  have hr := hreach R hR s₀
  have hne : R.Nonempty := by
    obtain ⟨x, hx⟩ := ((mem_bsccs_iff κ R).mp hR).nonempty
    exact ⟨x, Finset.mem_coe.mp hx⟩
  have herr_r : 0 ≤ reachErr st R s₀ := by rw [reachErr_apply]; linarith [hr.2.1, hr.2.2.1]
  have herr_d : 0 ≤ bsccDistErr st R :=
    bsccDistErr_nonneg st fun s hs ↦
      (hdist R hR hR_exp s hs).2.1.trans (hdist R hR hR_exp s hs).2.2.1
  refine ⟨fun h0 ↦ ?_, fun ⟨hlr, hur, hdist_eq⟩ ↦ ?_⟩
  · have hr0 : reachErr st R s₀ = 0 := by linarith
    have hd0 : bsccDistErr st R = 0 := by linarith
    rw [reachErr_apply] at hr0
    refine ⟨by linarith [hr.2.1, hr.2.2.1], by linarith [hr.2.1, hr.2.2.1], fun s hs ↦ ?_⟩
    have hle0 : st.uDist R s - st.lDist R s ≤ 0 := (sub_le_bsccDistErr st hs).trans_eq hd0
    have hd := hdist R hR hR_exp s hs
    exact ⟨by linarith [hd.2.1, hd.2.2.1], by linarith [hd.2.1, hd.2.2.1]⟩
  · have hr0 : reachErr st R s₀ = 0 := by rw [reachErr_apply, hlr, hur, sub_self]
    have hd0 : bsccDistErr st R = 0 := by
      refine le_antisymm ?_ herr_d
      rw [bsccDistErr_of_nonempty st hne]
      refine Finset.sup'_le hne _ fun s hs ↦ ?_
      rw [(hdist_eq s hs).1, (hdist_eq s hs).2, sub_self]
    rw [hr0, hd0, add_zero]

/-- Zero-weight characterization for `bsccTargetWeight` (`9_appendix.tex`, lines 286–289):
`bsccTargetWeight st s₀ R = 0` iff `reachProb κ R s₀` is determined exactly and either `R` has zero
reachability from `s₀` or `bsccStationary` on `R` is determined exactly. -/
theorem bsccTargetWeight_eq_zero_iff (κ : Kernel S S) [IsMarkovKernel κ]
    {st : FrameworkState S} (hst : IsSoundFrameworkState κ st) (s₀ : S) {R : Finset S}
    (hR_exp : R ∈ st.exploredBsccs) :
    let hR : R ∈ bsccs κ := ((isSoundFrameworkState_iff κ st).mp hst).1 hR_exp
    bsccTargetWeight st s₀ R = 0 ↔
      (st.lReach R s₀ = reachProb κ (R : Set S) s₀ ∧
        st.uReach R s₀ = reachProb κ (R : Set S) s₀ ∧
        (reachProb κ (R : Set S) s₀ = 0 ∨
          ∀ s ∈ R, st.lDist R s = bsccStationary κ ((mem_bsccs_iff κ R).mp hR) s ∧
            st.uDist R s = bsccStationary κ ((mem_bsccs_iff κ R).mp hR) s)) := by
  intro hR
  obtain ⟨_, hreach, hdist, _⟩ := (isSoundFrameworkState_iff κ st).mp hst
  have hr := hreach R hR s₀
  have hne : R.Nonempty := by
    obtain ⟨x, hx⟩ := ((mem_bsccs_iff κ R).mp hR).nonempty
    exact ⟨x, Finset.mem_coe.mp hx⟩
  have herr_r : 0 ≤ reachErr st R s₀ := by rw [reachErr_apply]; linarith [hr.2.1, hr.2.2.1]
  have herr_d : 0 ≤ bsccDistErr st R :=
    bsccDistErr_nonneg st fun s hs ↦
      (hdist R hR hR_exp s hs).2.1.trans (hdist R hR hR_exp s hs).2.2.1
  have hu_nn : 0 ≤ st.uReach R s₀ := (reachProb_nonneg κ _ s₀).trans hr.2.2.1
  refine ⟨fun h0 ↦ ?_, fun ⟨hlr, hur, hcase⟩ ↦ ?_⟩
  · rw [bsccTargetWeight_def] at h0
    have hmul_nn : 0 ≤ st.uReach R s₀ * bsccDistErr st R := mul_nonneg hu_nn herr_d
    have hr0 : reachErr st R s₀ = 0 := by linarith
    have hmul0 : st.uReach R s₀ * bsccDistErr st R = 0 := by linarith
    rw [reachErr_apply] at hr0
    have hlr_eq : st.lReach R s₀ = reachProb κ (R : Set S) s₀ := by linarith [hr.2.1, hr.2.2.1]
    have hur_eq : st.uReach R s₀ = reachProb κ (R : Set S) s₀ := by linarith [hr.2.1, hr.2.2.1]
    refine ⟨hlr_eq, hur_eq, ?_⟩
    rcases mul_eq_zero.mp hmul0 with hu0 | hd0
    · exact Or.inl (hur_eq.symm.trans hu0)
    · refine Or.inr fun s hs ↦ ?_
      have hle0 : st.uDist R s - st.lDist R s ≤ 0 := (sub_le_bsccDistErr st hs).trans_eq hd0
      have hd := hdist R hR hR_exp s hs
      exact ⟨by linarith [hd.2.1, hd.2.2.1], by linarith [hd.2.1, hd.2.2.1]⟩
  · rw [bsccTargetWeight_def, reachErr_apply, hlr, hur, sub_self, zero_add]
    rcases hcase with hp0 | hdist_eq
    · rw [hp0, zero_mul]
    · have hd0 : bsccDistErr st R = 0 := by
        refine le_antisymm ?_ herr_d
        rw [bsccDistErr_of_nonempty st hne]
        refine Finset.sup'_le hne _ fun s hs ↦ ?_
        rw [(hdist_eq s hs).1, (hdist_eq s hs).2, sub_self]
      rw [hd0, mul_zero]

end TargetWeights

/-! ### 3. Unknown-State Exploration Bound $\mathsf{err}^{\Diamond ?}_n(s)$ -/

section UnknownStateBound
variable {S : Type*} [MeasurableSpace S] [Fintype S] [DiscreteMeasurableSpace S]

/-- One-step update of $\mathsf{err}^{\Diamond ?}_n(s)$ (`9_appendix.tex`, lines 296–297): sets `0`
on states in explored BSCCs `B_exp`, back-propagates `expectedStep κ s err` on sampled states `P`,
and retains `err s` elsewhere. -/
noncomputable def unknownErrStep (κ : Kernel S S) (B_exp : Finset (Finset S)) (P : Finset S)
    (err : S → ℝ) (s : S) : ℝ := by
  classical
  exact if ∃ R ∈ B_exp, s ∈ R then 0 else if s ∈ P then expectedStep κ s err else err s

omit [DiscreteMeasurableSpace S] in
theorem unknownErrStep_def (κ : Kernel S S) (B_exp : Finset (Finset S)) (P : Finset S)
    (err : S → ℝ) (s : S) [Decidable (∃ R ∈ B_exp, s ∈ R)] [Decidable (s ∈ P)] :
    unknownErrStep κ B_exp P err s =
      if ∃ R ∈ B_exp, s ∈ R then 0 else if s ∈ P then expectedStep κ s err else err s := by
  unfold unknownErrStep; congr

/-- Iterated trajectory of $\mathsf{err}^{\Diamond ?}_n$ initialized to `1` everywhere
(`9_appendix.tex`, line 295). -/
noncomputable def unknownErrRun (κ : Kernel S S) (B_seq : ℕ → Finset (Finset S))
    (P_seq : ℕ → Finset S) : ℕ → S → ℝ
  | 0 => fun _ ↦ 1
  | n + 1 => unknownErrStep κ (B_seq n) (P_seq n) (unknownErrRun κ B_seq P_seq n)

omit [DiscreteMeasurableSpace S] in
@[simp] theorem unknownErrRun_zero (κ : Kernel S S) (B_seq : ℕ → Finset (Finset S))
    (P_seq : ℕ → Finset S) (s : S) : unknownErrRun κ B_seq P_seq 0 s = 1 := by rfl

omit [DiscreteMeasurableSpace S] in
@[simp] theorem unknownErrRun_succ (κ : Kernel S S) (B_seq : ℕ → Finset (Finset S))
    (P_seq : ℕ → Finset S) (n : ℕ) :
    unknownErrRun κ B_seq P_seq (n + 1) =
      unknownErrStep κ (B_seq n) (P_seq n) (unknownErrRun κ B_seq P_seq n) := by rfl

/-- Superharmonicity, `[0, 1]` enclosure, and monotonicity (`Antitone`) of `unknownErrRun`. -/
theorem unknownErrRun_bounds_and_antitone (κ : Kernel S S) [IsMarkovKernel κ]
    {B_seq : ℕ → Finset (Finset S)} (hB_sub : ∀ n, B_seq n ⊆ bsccs κ)
    (P_seq : ℕ → Finset S) :
    (∀ n : ℕ, ∀ s : S, 0 ≤ unknownErrRun κ B_seq P_seq n s ∧
      unknownErrRun κ B_seq P_seq n s ≤ 1 ∧
      expectedStep κ s (unknownErrRun κ B_seq P_seq n) ≤ unknownErrRun κ B_seq P_seq n s) ∧
    (∀ s : S, Antitone (fun n ↦ unknownErrRun κ B_seq P_seq n s)) := by
  classical
  have hstep : ∀ n : ℕ,
      (∀ s : S, 0 ≤ unknownErrRun κ B_seq P_seq n s ∧
        unknownErrRun κ B_seq P_seq n s ≤ 1 ∧
        expectedStep κ s (unknownErrRun κ B_seq P_seq n) ≤ unknownErrRun κ B_seq P_seq n s) ∧
      (∀ s : S, unknownErrRun κ B_seq P_seq (n + 1) s ≤ unknownErrRun κ B_seq P_seq n s) := by
    intro n; induction n with
    | zero =>
      refine ⟨fun s ↦ ⟨zero_le_one, le_rfl, (expectedStep_const κ s 1).le⟩, fun s ↦ ?_⟩
      rw [unknownErrRun_succ, unknownErrStep_def]
      split_ifs
      · exact zero_le_one
      · exact (expectedStep_const κ s 1).le
      · exact le_rfl
    | succ m ihm =>
      have hle_m : ∀ y : S, unknownErrRun κ B_seq P_seq (m + 1) y ≤
          unknownErrRun κ B_seq P_seq m y := ihm.2
      have hinv_succ (s : S) : 0 ≤ unknownErrRun κ B_seq P_seq (m + 1) s ∧
          unknownErrRun κ B_seq P_seq (m + 1) s ≤ 1 ∧
          expectedStep κ s (unknownErrRun κ B_seq P_seq (m + 1)) ≤
            unknownErrRun κ B_seq P_seq (m + 1) s := by
        refine ⟨?_, (hle_m s).trans (ihm.1 s).2.1, ?_⟩
        · rw [unknownErrRun_succ, unknownErrStep_def]
          split_ifs
          · exact le_rfl
          · exact (expectedStep_const κ s 0).symm.trans_le
              (expectedStep_mono κ s fun y ↦ (ihm.1 y).1)
          · exact (ihm.1 s).1
        · rw [unknownErrRun_succ, unknownErrStep_def]
          split_ifs with hex hsP
          · obtain ⟨R, hRB, hsR⟩ := hex
            have hclosed := ((mem_bsccs_iff κ R).mp (hB_sub m hRB)).isClosedSet
            have hterm (y : S) : transProb κ s y * unknownErrRun κ B_seq P_seq (m + 1) y = 0 := by
              by_cases hyR : y ∈ R
              · have hex_y : ∃ R' ∈ B_seq m, y ∈ R' := ⟨R, hRB, hyR⟩
                rw [unknownErrRun_succ, unknownErrStep_def]; simp [hex_y]
              · have h0 : κ s {y} = 0 := nonpos_iff_eq_zero.mp
                  ((measure_mono (Set.singleton_subset_iff.mpr
                    (Finset.mem_coe.not.mpr hyR))).trans_eq
                    ((Kernel.isClosedSet_def κ (R : Set S)).mp hclosed s (Finset.mem_coe.mpr hsR)))
                simp [transProb_apply, Measure.real_def, h0]
            rw [expectedStep_apply]
            exact (Finset.sum_eq_zero fun y _ ↦ by rw [← unknownErrRun_succ]; exact hterm y).le
          · exact expectedStep_mono κ s hle_m
          · exact (expectedStep_mono κ s hle_m).trans (ihm.1 s).2.2
      refine ⟨hinv_succ, fun s ↦ ?_⟩
      rw [unknownErrRun_succ κ B_seq P_seq (m + 1), unknownErrStep_def]
      split_ifs
      · exact (hinv_succ s).1
      · exact (hinv_succ s).2.2
      · exact le_rfl
  exact ⟨fun n s ↦ (hstep n).1 s, fun s ↦ antitone_nat_of_succ_le fun n ↦ (hstep n).2 s⟩

/-- Upper-bound theorem for $\mathsf{err}^{\Diamond ?}_n(s)$ (`9_appendix.tex`, lines 294 & 299):
for any finite set `E` containing all states sampled and all BSCCs marked explored before step `n`,
`reachProb κ (Eᶜ) s ≤ unknownErrRun κ B_seq P_seq n s`. -/
theorem reachProb_unexplored_le_unknownErrRun (κ : Kernel S S) [IsMarkovKernel κ]
    (B_seq : ℕ → Finset (Finset S)) (P_seq : ℕ → Finset S) {E : Finset S} {n : ℕ}
    (hP_sub : ∀ k < n, P_seq k ⊆ E)
    (hB_sub : ∀ k < n, ∀ R ∈ B_seq k, R ∈ bsccs κ ∧ R ⊆ E) (s : S) :
    reachProb κ ((E : Set S)ᶜ) s ≤ unknownErrRun κ B_seq P_seq n s := by
  classical
  induction n generalizing s with
  | zero => rw [unknownErrRun_zero]; exact reachProb_le_one κ _ s
  | succ m ihm =>
    have ih_all (y : S) : reachProb κ ((E : Set S)ᶜ) y ≤ unknownErrRun κ B_seq P_seq m y :=
      ihm (fun k hk ↦ hP_sub k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ hB_sub k (Nat.lt_succ_of_lt hk)) y
    rw [unknownErrRun_succ, unknownErrStep_def]
    split_ifs with hex hsP
    · obtain ⟨R, hRB, hsR⟩ := hex
      obtain ⟨hR_bscc, hRE⟩ := hB_sub m (Nat.lt_succ_self m) R hRB
      have h0 : reachProb κ ((E : Set S)ᶜ) s = 0 := by
        refine (mem_cannotReachSet_iff_reachProb_eq_zero κ _ s).mp
          ((mem_cannotReachSet_iff κ _ s).mpr fun ⟨t, ht_compl, hreach⟩ ↦ ht_compl ?_)
        exact Finset.mem_coe.mpr (hRE (Finset.mem_coe.mp
          (((mem_bsccs_iff κ R).mp hR_bscc).isClosedSet.mem_of_reaches
            (DiscreteMeasurableSpace.forall_measurableSet _) (Finset.mem_coe.mpr hsR) hreach)))
      exact h0.le
    · have hsE : s ∉ (E : Set S)ᶜ := fun hc ↦ hc (Finset.mem_coe.mpr
        (hP_sub m (Nat.lt_succ_self m) hsP))
      rw [reachProb_eq_expectedStep_of_notMem κ hsE]
      exact expectedStep_mono κ s ih_all
    · exact ih_all s

/-- Core-stopping certificate (`9_appendix.tex`, line 315): whenever
`unknownErrRun κ B_seq P_seq n s₀ < δ` (with explored BSCCs contained in the explored states),
the explored states already form a `δ`-core from `s₀`. -/
theorem isEpsCore_of_unknownErrRun_lt (κ : Kernel S S) [IsMarkovKernel κ]
    (B_seq : ℕ → Finset (Finset S)) (P_seq : ℕ → Finset S) {E : Finset S} {n : ℕ}
    (hP_sub : ∀ k < n, P_seq k ⊆ E)
    (hB_sub : ∀ k < n, ∀ R ∈ B_seq k, R ∈ bsccs κ ∧ R ⊆ E)
    {s₀ : S} {δ : ℝ} (hlt : unknownErrRun κ B_seq P_seq n s₀ < δ) :
    IsEpsCore κ s₀ δ E :=
  (isEpsCore_iff κ s₀ δ E).mpr
    ((reachProb_unexplored_le_unknownErrRun κ B_seq P_seq hP_sub hB_sub s₀).trans_lt hlt)

/-- Zero-error theorem (`9_appendix.tex`, line 300): if `unknownErrRun κ B_seq P_seq n s₀ = 0`,
then every state reachable from `s₀` has been discovered (`reachesFinset κ s₀ ⊆ E`), every BSCC
reachable from `s₀` is contained in `E`, and `E = Finset.univ` whenever every state is reachable
from `s₀`. -/
theorem reachesFinset_subset_of_unknownErrRun_eq_zero (κ : Kernel S S) [IsMarkovKernel κ]
    (B_seq : ℕ → Finset (Finset S)) (P_seq : ℕ → Finset S) {E : Finset S} {n : ℕ}
    (hP_sub : ∀ k < n, P_seq k ⊆ E)
    (hB_sub : ∀ k < n, ∀ R ∈ B_seq k, R ∈ bsccs κ ∧ R ⊆ E)
    {s₀ : S} (hzero : unknownErrRun κ B_seq P_seq n s₀ = 0) :
    reachesFinset κ s₀ ⊆ E ∧
      (∀ R ∈ bsccs κ, 0 < reachProb κ (R : Set S) s₀ → R ⊆ E) ∧
      ((∀ s : S, κ.Reaches s₀ s) → E = Finset.univ) := by
  classical
  have hzero_closed : ∀ k ≤ n,
      let Z : Finset S := Finset.univ.filter (fun x ↦ unknownErrRun κ B_seq P_seq k x = 0)
      Z ⊆ E ∧ κ.IsClosedSet (Z : Set S) := by
    intro k hk; induction k with
    | zero =>
      have hZ_empty : Finset.univ.filter (fun x : S ↦ unknownErrRun κ B_seq P_seq 0 x = 0) = ∅ := by
        ext x; simp
      dsimp only; rw [hZ_empty]
      exact ⟨Finset.empty_subset E, by rw [Kernel.isClosedSet_def]; simp⟩
    | succ m ihm =>
      have hm_lt : m < n := Nat.lt_of_succ_le hk
      obtain ⟨hZm_sub, hZm_closed⟩ := ihm (Nat.le_of_lt hm_lt)
      have herr_nn : ∀ y : S, 0 ≤ unknownErrRun κ B_seq P_seq m y := by
        have haux : ∀ j ≤ m, ∀ y : S, 0 ≤ unknownErrRun κ B_seq P_seq j y := by
          intro j hj; induction j with
          | zero => intro y; rw [unknownErrRun_zero]; exact zero_le_one
          | succ i ihi =>
            intro y; rw [unknownErrRun_succ, unknownErrStep_def]
            split_ifs
            · exact le_rfl
            · exact (expectedStep_const κ y 0).symm.trans_le
                (expectedStep_mono κ y (ihi (Nat.le_of_succ_le hj)))
            · exact ihi (Nat.le_of_succ_le hj) y
        exact haux m le_rfl
      let Z_next := Finset.univ.filter (fun x ↦ unknownErrRun κ B_seq P_seq (m + 1) x = 0)
      have hZ_mono : Finset.univ.filter (fun x ↦ unknownErrRun κ B_seq P_seq m x = 0) ⊆ Z_next := by
        intro x hx
        have hx0 : unknownErrRun κ B_seq P_seq m x = 0 := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
        rw [unknownErrRun_succ, unknownErrStep_def]
        split_ifs with hex hxP
        · rfl
        · have hx_Zm : x ∈ (Finset.univ.filter
              (fun z ↦ unknownErrRun κ B_seq P_seq m z = 0) : Set S) := Finset.mem_coe.mpr hx
          rw [expectedStep_apply]
          refine Finset.sum_eq_zero fun y _ ↦ ?_
          rcases (transProb_nonneg κ x y).eq_or_lt with htp0 | htp_pos
          · rw [← htp0, zero_mul]
          · have hxy : κ.Reaches x y := by
              rw [Kernel.reaches_def]; refine ⟨1, ?_⟩
              rw [pow_one]; by_contra hle0
              have h0 : κ x {y} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle0)
              simp [transProb_apply, Measure.real_def, h0] at htp_pos
            have hy_Zm := hZm_closed.mem_of_reaches
              (DiscreteMeasurableSpace.forall_measurableSet _) hx_Zm hxy
            rw [(Finset.mem_filter.mp (Finset.mem_coe.mp hy_Zm)).2, mul_zero]
        · exact hx0
      refine ⟨fun x hx ↦ ?_, isClosedSet_of_transProb_zero κ (K := Z_next) fun x hx y hy_not ↦ ?_⟩
      · have hx0 : unknownErrRun κ B_seq P_seq (m + 1) x = 0 := (Finset.mem_filter.mp hx).2
        rw [unknownErrRun_succ, unknownErrStep_def] at hx0
        split_ifs at hx0 with hex hxP
        · obtain ⟨R, hRB, hxR⟩ := hex
          exact (hB_sub m hm_lt R hRB).2 hxR
        · exact hP_sub m hm_lt hxP
        · exact hZm_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx0⟩)
      · by_contra htp_ne0
        have htp_pos : 0 < transProb κ x y :=
          lt_of_le_of_ne (transProb_nonneg κ x y) (Ne.symm htp_ne0)
        have hxy : κ.Reaches x y := by
          rw [Kernel.reaches_def]; refine ⟨1, ?_⟩
          rw [pow_one]; by_contra hle0
          have h0 : κ x {y} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle0)
          simp [transProb_apply, Measure.real_def, h0] at htp_pos
        have hx0 : unknownErrRun κ B_seq P_seq (m + 1) x = 0 := (Finset.mem_filter.mp hx).2
        rw [unknownErrRun_succ, unknownErrStep_def] at hx0
        split_ifs at hx0 with hex hxP
        · obtain ⟨R, hRB, hxR⟩ := hex
          have hclosed := ((mem_bsccs_iff κ R).mp (hB_sub m hm_lt R hRB).1).isClosedSet
          have hyR : y ∈ R := Finset.mem_coe.mp (hclosed.mem_of_reaches
            (DiscreteMeasurableSpace.forall_measurableSet _) (Finset.mem_coe.mpr hxR) hxy)
          have hex_y : ∃ R' ∈ B_seq m, y ∈ R' := ⟨R, hRB, hyR⟩
          apply hy_not; refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩
          rw [unknownErrRun_succ, unknownErrStep_def]; simp [hex_y]
        · rw [expectedStep_apply] at hx0
          have hy_prod0 : transProb κ x y * unknownErrRun κ B_seq P_seq m y = 0 :=
            le_antisymm
              ((Finset.single_le_sum (fun z _ ↦ mul_nonneg (transProb_nonneg κ x z) (herr_nn z))
                (Finset.mem_univ y)).trans_eq hx0)
              (mul_nonneg htp_pos.le (herr_nn y))
          have hy_m0 : unknownErrRun κ B_seq P_seq m y = 0 := by
            rcases mul_eq_zero.mp hy_prod0 with h0 | h0
            · linarith
            · exact h0
          exact hy_not (hZ_mono (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy_m0⟩))
        · have hx_Zm : x ∈ Finset.univ.filter (fun z ↦ unknownErrRun κ B_seq P_seq m z = 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx0⟩
          have hy_Zm := Finset.mem_coe.mp (hZm_closed.mem_of_reaches
            (DiscreteMeasurableSpace.forall_measurableSet _) (Finset.mem_coe.mpr hx_Zm) hxy)
          exact hy_not (hZ_mono hy_Zm)
  obtain ⟨hZn_sub, hZn_closed⟩ := hzero_closed n le_rfl
  have hs₀_Z : s₀ ∈ Finset.univ.filter (fun x ↦ unknownErrRun κ B_seq P_seq n x = 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, hzero⟩
  have hreach_sub : reachesFinset κ s₀ ⊆ E := fun y hy ↦
    hZn_sub (Finset.mem_coe.mp (hZn_closed.mem_of_reaches
      (DiscreteMeasurableSpace.forall_measurableSet _) (Finset.mem_coe.mpr hs₀_Z)
      ((mem_reachesFinset_iff κ s₀ y).mp hy)))
  refine ⟨hreach_sub, fun R hR hpos ↦ ?_, fun hall ↦ ?_⟩
  · have hnot_cant : s₀ ∉ cannotReachSet κ (R : Set S) := fun hc ↦
      hpos.ne' ((mem_cannotReachSet_iff_reachProb_eq_zero κ (R : Set S) s₀).mp hc)
    obtain ⟨t, htR, hst⟩ := not_not.mp ((mem_cannotReachSet_iff κ (R : Set S) s₀).not.mp hnot_cant)
    intro z hzR
    have htz := (((mem_bsccs_iff κ R).mp hR).posReaches htR (Finset.mem_coe.mpr hzR)).reaches
    exact hreach_sub ((mem_reachesFinset_iff κ s₀ z).mpr (hst.trans htz))
  · exact Finset.eq_univ_of_forall fun y ↦ hreach_sub ((mem_reachesFinset_iff κ s₀ y).mpr (hall y))

/-- Disconnected 2-state witness (`9_appendix.tex`, line 300 formalization note): on the identity
Markov chain `Kernel.id` on `Fin 2` starting at `0`, exploring `{0}` achieves `unknownErrRun = 0`
at `s₀ = 0` in `1` step while the unreachable BSCC `{1}` lies outside `exploredUpTo`. -/
theorem unknownErrRun_eq_zero_not_univ_witness :
    let κ : Kernel (Fin 2) (Fin 2) := Kernel.id
    let P_seq : ℕ → Finset (Fin 2) := fun _ ↦ {0}
    let B_seq : ℕ → Finset (Finset (Fin 2)) := fun n ↦ bsccsInCore κ (exploredUpTo P_seq n)
    unknownErrRun κ B_seq P_seq 1 0 = 0 ∧
      exploredUpTo P_seq 1 ≠ Finset.univ ∧
      B_seq 1 ≠ bsccs κ := by
  classical
  intro κ P_seq B_seq
  have hcl (a : Fin 2) : κ.IsClosedSet ({a} : Set (Fin 2)) := by
    rw [Kernel.isClosedSet_def]; intro x hx; rw [Set.mem_singleton_iff.mp hx]
    simp [κ, Kernel.id_apply]
  have hbscc (a : Fin 2) : IsBSCC κ ({a} : Set (Fin 2)) := by
    rw [isBSCC_iff, isSCC_iff, isStronglyConnectedSet_iff]
    refine ⟨⟨⟨⟨a, rfl⟩, fun s hs s' hs' ↦ ?_⟩, fun C' hC' hsub ↦
      Set.Subset.antisymm (fun z hz ↦ ?_) hsub⟩, hcl a⟩
    · rw [Set.mem_singleton_iff] at hs hs'; subst hs hs'
      rw [posReaches_iff]; refine ⟨1, Nat.one_pos, ?_⟩
      rw [pow_one]; simp [κ, Kernel.id_apply]
    · exact (hcl a).mem_of_reaches (measurableSet_singleton a) rfl
        ((isStronglyConnectedSet_iff _ C').mp hC' |>.2 a (hsub rfl) z hz).reaches
  have h0_bscc : ({(0 : Fin 2)} : Finset (Fin 2)) ∈ bsccs κ :=
    (mem_bsccs_iff κ {0}).mpr (by simpa using hbscc 0)
  have h1_bscc : ({(1 : Fin 2)} : Finset (Fin 2)) ∈ bsccs κ :=
    (mem_bsccs_iff κ {1}).mpr (by simpa using hbscc 1)
  have hexp0 : exploredUpTo P_seq 0 = {0} :=
    Finset.Subset.antisymm
      (fun x hx ↦ by obtain ⟨_, _, h⟩ := (mem_exploredUpTo_iff _ _ _).mp hx; exact h)
      (subset_exploredUpTo P_seq 0)
  have hexp1 : exploredUpTo P_seq 1 = {0} :=
    Finset.Subset.antisymm
      (fun x hx ↦ by obtain ⟨_, _, h⟩ := (mem_exploredUpTo_iff _ _ _).mp hx; exact h)
      (fun x hx ↦ monotone_exploredUpTo P_seq (Nat.zero_le 1) (subset_exploredUpTo P_seq 0 hx))
  have h0_B0 : ({(0 : Fin 2)} : Finset (Fin 2)) ∈ B_seq 0 :=
    (mem_bsccsInCore_iff κ (exploredUpTo P_seq 0) {0}).mpr ⟨h0_bscc, by rw [hexp0]⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [unknownErrRun_succ, unknownErrStep_def]
    have hex : ∃ R ∈ B_seq 0, (0 : Fin 2) ∈ R := ⟨{0}, h0_B0, Finset.mem_singleton_self 0⟩
    simp [hex]
  · intro huniv
    have h1 : (1 : Fin 2) ∈ exploredUpTo P_seq 1 := huniv ▸ Finset.mem_univ 1
    rw [hexp1] at h1; simp at h1
  · intro hBeq
    have h1B : ({(1 : Fin 2)} : Finset (Fin 2)) ∈ B_seq 1 := hBeq ▸ h1_bscc
    have hsub : ({(1 : Fin 2)} : Finset (Fin 2)) ⊆ exploredUpTo P_seq 1 :=
      ((mem_bsccsInCore_iff κ (exploredUpTo P_seq 1) {1}).mp h1B).2
    rw [hexp1] at hsub
    have hmem := hsub (Finset.mem_singleton_self 1)
    simp at hmem

end UnknownStateBound

/-! ### 4. Reverse-Order Path Backpropagation and Concrete Algorithm 4 -/

section ReverseBackprop
variable {S : Type*} [MeasurableSpace S] [Fintype S] [DecidableEq S] [DiscreteMeasurableSpace S]

/-- Reverse-order Bellman backpropagation along a sampled path `path` (`9_appendix.tex`,
lines 361–365). -/
noncomputable def reversePathBackprop (κ : Kernel S S) (path : List S)
    (lu : (S → ℝ) × (S → ℝ)) : (S → ℝ) × (S → ℝ) :=
  path.reverse.foldl
    (fun cur s ↦ (Function.update cur.1 s (expectedStep κ s cur.1),
                  Function.update cur.2 s (expectedStep κ s cur.2))) lu

omit [DiscreteMeasurableSpace S] in
theorem reversePathBackprop_def (κ : Kernel S S) (path : List S) (lu : (S → ℝ) × (S → ℝ)) :
    reversePathBackprop κ path lu = path.reverse.foldl
      (fun cur s ↦ (Function.update cur.1 s (expectedStep κ s cur.1),
                    Function.update cur.2 s (expectedStep κ s cur.2))) lu := by rfl

/-- Single-state framework callbacks used in `9_appendix.tex` lines 371–375 to realize reverse-order
backpropagation along `revPath` as `revPath.length` consecutive steps of Algorithm 3. -/
noncomputable def singleStateBackpropCallbacks (κ : Kernel S S) (B : Finset (Finset S))
    (revPath : List S) : FrameworkCallbacks S :=
  { updateBsccs := fun _ _ ↦ B
    selectDistUpdates := fun _ _ _ ↦ ∅
    refineDist := fun _ st R ↦ (st.lDist R, st.uDist R)
    selectReachUpdates := fun _ _ B_cur ↦ B_cur
    refineReach := fun k st R ↦
      match revPath[k]? with
      | some s => (Function.update (st.lReach R) s (expectedStep κ s (st.lReach R)),
                   Function.update (st.uReach R) s (expectedStep κ s (st.uReach R)))
      | none => (st.lReach R, st.uReach R) }

omit [DiscreteMeasurableSpace S] in
/-- Equivalence noted in `9_appendix.tex` lines 371–375: updating reachability bounds along `path`
in reverse order equals executing `path.length` consecutive single-state reachability steps of
Algorithm 3 (`frameworkStep`). -/
theorem reversePathBackprop_eq_iterated_frameworkSteps (κ : Kernel S S) (path : List S)
    (st : FrameworkState S) :
    let rev := path.reverse
    let cb := singleStateBackpropCallbacks κ st.exploredBsccs rev
    let st_final := (List.range rev.length).foldl (fun cur k ↦ frameworkStep cb k cur) st
    st_final.exploredBsccs = st.exploredBsccs ∧
      st_final.lDist = st.lDist ∧
      st_final.uDist = st.uDist ∧
      ∀ R ∈ st.exploredBsccs,
        (st_final.lReach R, st_final.uReach R) =
          reversePathBackprop κ path (st.lReach R, st.uReach R) := by
  intro rev cb
  let fstep (cur : (S → ℝ) × (S → ℝ)) (s : S) : (S → ℝ) × (S → ℝ) :=
    (Function.update cur.1 s (expectedStep κ s cur.1),
     Function.update cur.2 s (expectedStep κ s cur.2))
  have hcb_upd (k : ℕ) (cur : FrameworkState S) : cb.updateBsccs k cur = st.exploredBsccs := rfl
  have hcb_dsel (k : ℕ) (cur : FrameworkState S) (B' : Finset (Finset S)) :
      cb.selectDistUpdates k cur B' = ∅ := rfl
  have hcb_rsel (k : ℕ) (cur : FrameworkState S) (B' : Finset (Finset S)) :
      cb.selectReachUpdates k cur B' = B' := rfl
  have hprefix : ∀ j ≤ rev.length,
      let st_j := (List.range j).foldl (fun cur k ↦ frameworkStep cb k cur) st
      st_j.exploredBsccs = st.exploredBsccs ∧
        st_j.lDist = st.lDist ∧
        st_j.uDist = st.uDist ∧
        ∀ R ∈ st.exploredBsccs,
          (st_j.lReach R, st_j.uReach R) = (rev.take j).foldl fstep (st.lReach R, st.uReach R) := by
    intro j hj; induction j with
    | zero => simp
    | succ m ihm =>
      have hm_lt : m < rev.length := Nat.lt_of_succ_le hj
      obtain ⟨hB_m, hlD_m, huD_m, hR_m⟩ := ihm (Nat.le_of_lt hm_lt)
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st_m := (List.range m).foldl (fun cur k ↦ frameworkStep cb k cur) st
      have hB_next : (frameworkStep cb m st_m).exploredBsccs = st.exploredBsccs := by
        rw [frameworkStep_exploredBsccs, hcb_upd]
      have hlD_next : (frameworkStep cb m st_m).lDist = st.lDist := by
        ext R s
        rw [frameworkStep_def, frameworkReachStep_lDist, frameworkDistStep_lDist_def,
          frameworkExploreStep_exploredBsccs, hcb_upd, hcb_dsel, frameworkExploreStep_lDist]
        simp only [Finset.notMem_empty, false_and, ↓reduceIte]
        exact congr_fun (congr_fun hlD_m R) s
      have huD_next : (frameworkStep cb m st_m).uDist = st.uDist := by
        ext R s
        rw [frameworkStep_def, frameworkReachStep_uDist, frameworkDistStep_uDist_def,
          frameworkExploreStep_exploredBsccs, hcb_upd, hcb_dsel, frameworkExploreStep_uDist]
        simp only [Finset.notMem_empty, false_and, ↓reduceIte]
        exact congr_fun (congr_fun huD_m R) s
      refine ⟨hB_next, hlD_next, huD_next, fun R hRB ↦ ?_⟩
      have htake : rev.take (m + 1) = rev.take m ++ [rev[m]] :=
        List.take_succ_eq_append_getElem hm_lt
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hR_m R hRB]
      have hst2_l : (frameworkDistStep cb m (frameworkExploreStep st.exploredBsccs
          st_m)).lReach R = st_m.lReach R := by
        ext x; rw [frameworkDistStep_lReach, frameworkExploreStep_lReach_def, hB_m]; simp
      have hst2_u : (frameworkDistStep cb m (frameworkExploreStep st.exploredBsccs
          st_m)).uReach R = st_m.uReach R := by
        ext x; rw [frameworkDistStep_uReach, frameworkExploreStep_uReach_def, hB_m]
        split_ifs with hex
        · obtain ⟨_, h1, h2, _⟩ := hex; exact absurd h1 h2
        · rfl
      have hget : rev[m]? = some rev[m] := List.getElem?_eq_getElem hm_lt
      have href_fst (cur : FrameworkState S) (x : S) :
          (cb.refineReach m cur R).1 x =
            Function.update (cur.lReach R) rev[m] (expectedStep κ rev[m] (cur.lReach R)) x := by
        dsimp only [cb, singleStateBackpropCallbacks]; rw [hget]
      have href_snd (cur : FrameworkState S) (x : S) :
          (cb.refineReach m cur R).2 x =
            Function.update (cur.uReach R) rev[m] (expectedStep κ rev[m] (cur.uReach R)) x := by
        dsimp only [cb, singleStateBackpropCallbacks]; rw [hget]
      refine Prod.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_)
      · dsimp only
        rw [frameworkStep_def, frameworkReachStep_lReach_def, frameworkDistStep_exploredBsccs,
          frameworkExploreStep_exploredBsccs, hcb_rsel, hcb_upd,
          ite_eq_left_of_eq_true _ _ (eq_true ⟨hRB, hRB⟩), href_fst, hst2_l]
      · dsimp only
        rw [frameworkStep_def, frameworkReachStep_uReach_def, frameworkDistStep_exploredBsccs,
          frameworkExploreStep_exploredBsccs, hcb_rsel, hcb_upd,
          ite_eq_left_of_eq_true _ _ (eq_true ⟨hRB, hRB⟩), href_snd, hst2_u]
  obtain ⟨hB, hlD, huD, hR⟩ := hprefix rev.length le_rfl
  refine ⟨hB, hlD, huD, fun R hRB ↦ ?_⟩
  rw [hR R hRB, List.take_length, reversePathBackprop_def]

end ReverseBackprop

/-- Guidance target selected in Algorithm 4 (`9_appendix.tex`, lines 334–338). -/
inductive Alg4Target (S : Type*) where
  /-- Explore unknown states (`T = reach unknown`). -/
  | reachUnknown : Alg4Target S
  /-- Steer towards a discovered BSCC `R` (`T = reach R`). -/
  | reachBscc (R : Finset S) : Alg4Target S

/-- Successor guidance weight $\delta(s, s') \cdot g(s')$ in Algorithm 4 (`9_appendix.tex`,
lines 284, 298, and 335–336). -/
noncomputable def alg4GuidanceWeight {S : Type*} [MeasurableSpace S] (κ : Kernel S S)
    (st : FrameworkState S) (unknownErr : S → ℝ) (target : Alg4Target S) (s s' : S) : ℝ :=
  match target with
  | .reachUnknown => transProb κ s s' * unknownErr s'
  | .reachBscc R => transProb κ s s' * st.uReach R s'

/-- Full mutable state of concrete Algorithm 4 (`9_appendix.tex`, lines 332–366). -/
structure Alg4State (S : Type*) where
  /-- Underlying Algorithm 3 framework state (`B`, `lReach`, `uReach`, `lDist`, `uDist`). -/
  fw : FrameworkState S
  /-- Cumulative explored state set `P` (`line 332` & `line 346`). -/
  exploredStates : Finset S
  /-- Unknown-state reachability upper bound $\mathsf{err}^{\Diamond ?}$ (`lines 356 & 364`). -/
  unknownErr : S → ℝ

/-- Initial state of Algorithm 4 (`line 332`): `P = {s₀}`, `fw = frameworkInit S`, and
`unknownErr = 1`. -/
noncomputable def alg4Init {S : Type*} (s₀ : S) : Alg4State S where
  fw := frameworkInit S
  exploredStates := {s₀}
  unknownErr := fun _ ↦ 1

section ConcreteAlgorithm4
variable {S : Type*} [MeasurableSpace S] [Fintype S] [DecidableEq S] [DiscreteMeasurableSpace S]

/-- Post-step reverse-path backpropagation of `lReach`, `uReach`, and `unknownErr` in Algorithm 4
(`9_appendix.tex`, lines 361–365). -/
noncomputable def alg4PostBackprop (κ : Kernel S S) (path : List S) (P' : Finset S)
    (mid : FrameworkState S × (S → ℝ)) : Alg4State S :=
  { fw :=
      { mid.1 with
        lReach := fun R s ↦
          if R ∈ mid.1.exploredBsccs then
            (reversePathBackprop κ path (mid.1.lReach R, mid.1.uReach R)).1 s
          else mid.1.lReach R s
        uReach := fun R s ↦
          if R ∈ mid.1.exploredBsccs then
            (reversePathBackprop κ path (mid.1.lReach R, mid.1.uReach R)).2 s
          else mid.1.uReach R s }
    exploredStates := P'
    unknownErr :=
      path.reverse.foldl
        (fun cur s ↦ Function.update cur s
          (if ∃ R ∈ mid.1.exploredBsccs, s ∈ R then 0 else expectedStep κ s cur))
        mid.2 }

/-- Hit-BSCC branch of Algorithm 4 (`9_appendix.tex`, lines 347–348). -/
noncomputable def alg4MidHit (κ : Kernel S S) [IsMarkovKernel κ]
    (st : Alg4State S) {lastState : S} (hhit : ∃ R ∈ st.fw.exploredBsccs, lastState ∈ R) :
    FrameworkState S × (S → ℝ) :=
  let R_hit := Classical.choose hhit
  let refined := approxBsccHalve κ R_hit (st.fw.lDist R_hit) (st.fw.uDist R_hit)
  ( { st.fw with
      lDist := fun R s ↦ if R = R_hit then refined.1 s else st.fw.lDist R s
      uDist := fun R s ↦ if R = R_hit then refined.2 s else st.fw.uDist R s },
    st.unknownErr )

/-- Explore-BSCC branch of Algorithm 4 (`9_appendix.tex`, lines 350–359). -/
noncomputable def alg4MidExplore (κ : Kernel S S)
    (P' : Finset S) (st : Alg4State S) : FrameworkState S × (S → ℝ) :=
  let B_next := bsccsInCore κ P'
  let expFw := frameworkExploreStep B_next st.fw
  ( { expFw with
      lDist := fun R s ↦
        if (R ∈ B_next ∧ R ∉ st.fw.exploredBsccs) ∧ R.card = 1 ∧ s ∈ R then 1
        else expFw.lDist R s },
    fun s ↦ if ∃ R ∈ B_next, s ∈ R then 0 else st.unknownErr s )

/-- One while-loop body of concrete Algorithm 4 (`9_appendix.tex`, lines 346–365) given the sampled
path `path` (`ρ`) and its terminal state `lastState` (`s`). Includes the single-state BSCC
shortcut `|R| = 1 ⇒ l^R(s) ← 1` (`line 357`) and reverse-order updates (`lines 361–365`). -/
noncomputable def alg4Step (κ : Kernel S S) [IsMarkovKernel κ]
    (path : List S) (lastState : S) (st : Alg4State S) : Alg4State S :=
  let P' : Finset S := st.exploredStates ∪ path.toFinset
  alg4PostBackprop κ path P'
    (if hhit : ∃ R ∈ st.fw.exploredBsccs, lastState ∈ R then
      alg4MidHit κ st hhit
     else
      alg4MidExplore κ P' st)

theorem alg4Step_of_hit (κ : Kernel S S) [IsMarkovKernel κ]
    (path : List S) (lastState : S) (st : Alg4State S)
    (hhit : ∃ R ∈ st.fw.exploredBsccs, lastState ∈ R) :
    alg4Step κ path lastState st =
      alg4PostBackprop κ path (st.exploredStates ∪ path.toFinset) (alg4MidHit κ st hhit) := by
  unfold alg4Step
  exact congr_arg (alg4PostBackprop κ path _) (dite_eq_left_of_eq_true (eq_true hhit))

theorem alg4Step_of_not_hit (κ : Kernel S S) [IsMarkovKernel κ]
    (path : List S) (lastState : S) (st : Alg4State S)
    (hhit : ¬ ∃ R ∈ st.fw.exploredBsccs, lastState ∈ R) :
    alg4Step κ path lastState st =
      alg4PostBackprop κ path (st.exploredStates ∪ path.toFinset)
        (alg4MidExplore κ (st.exploredStates ∪ path.toFinset) st) := by
  unfold alg4Step
  exact congr_arg (alg4PostBackprop κ path _) (dite_eq_right_of_eq_false (eq_false hhit))

/-- Execution trace of concrete Algorithm 4 driven by a sequence of sampled `(path, lastState)`
pairs. -/
noncomputable def alg4Run (κ : Kernel S S) [IsMarkovKernel κ] (s₀ : S)
    (samples : ℕ → List S × S) : ℕ → Alg4State S
  | 0 => alg4Init s₀
  | n + 1 => alg4Step κ (samples n).1 (samples n).2 (alg4Run κ s₀ samples n)

@[simp] theorem alg4Run_zero (κ : Kernel S S) [IsMarkovKernel κ] (s₀ : S)
    (samples : ℕ → List S × S) : alg4Run κ s₀ samples 0 = alg4Init s₀ := by rfl

@[simp] theorem alg4Run_succ (κ : Kernel S S) [IsMarkovKernel κ] (s₀ : S)
    (samples : ℕ → List S × S) (n : ℕ) :
    alg4Run κ s₀ samples (n + 1) =
      alg4Step κ (samples n).1 (samples n).2 (alg4Run κ s₀ samples n) := by rfl

/-- Complete soundness & precision guarantee for concrete Algorithm 4 (`9_appendix.tex`,
lines 326–369): at every iteration `n`, `alg4Run` maintains `IsSoundFrameworkState` together with
`reachProb κ (exploredStatesᶜ) ≤ unknownErr`, and whenever the while-loop stopping condition
`frameworkLoopGap ≤ ε` holds, `frameworkOutput` returns `[0, 1]`-valued `ε`-precise bounds on
`stationaryDist κ s₀`. -/
theorem alg4Run_sound_and_correct (κ : Kernel S S) [IsMarkovKernel κ] (s₀ : S)
    (samples : ℕ → List S × S) (n : ℕ) :
    let st := alg4Run κ s₀ samples n
    IsSoundFrameworkState κ st.fw ∧
    (∀ s : S, 0 ≤ st.unknownErr s ∧
      reachProb κ ((st.exploredStates : Set S)ᶜ) s ≤ st.unknownErr s ∧ st.unknownErr s ≤ 1) ∧
    (∀ {ε : ℝ}, frameworkLoopGap st.fw s₀ ≤ ε →
      let res := frameworkOutput st.fw s₀
      ∀ s : S, 0 ≤ res.1 s ∧ res.1 s ≤ stationaryDist κ s₀ s ∧
        stationaryDist κ s₀ s ≤ res.2 s ∧ res.2 s ≤ 1 ∧ res.2 s - res.1 s ≤ ε) := by
  have hinv : ∀ m : ℕ,
      let st := alg4Run κ s₀ samples m
      IsSoundFrameworkState κ st.fw ∧
      (∀ R ∈ st.fw.exploredBsccs, R ⊆ st.exploredStates) ∧
      (∀ s : S, 0 ≤ st.unknownErr s ∧
        reachProb κ ((st.exploredStates : Set S)ᶜ) s ≤ st.unknownErr s ∧
        st.unknownErr s ≤ 1) := by
    intro m; induction m with
    | zero =>
      dsimp only [alg4Run_zero, alg4Init]
      refine ⟨isSoundFrameworkState_init κ,
        fun _ h ↦ absurd (frameworkInit_exploredBsccs S ▸ h) (Finset.notMem_empty _),
        fun s ↦ ⟨zero_le_one, reachProb_le_one κ _ s, le_rfl⟩⟩
    | succ k ihk =>
      obtain ⟨hfw, hB_in_P, huErr⟩ := ihk
      obtain ⟨hfw_B, hfw_r, hfw_d, hfw_un⟩ := (isSoundFrameworkState_iff κ _).mp hfw
      let cur := alg4Run κ s₀ samples k
      let path := (samples k).1
      let lastS := (samples k).2
      let P' : Finset S := cur.exploredStates ∪ path.toFinset
      have hP_mono : cur.exploredStates ⊆ P' := Finset.subset_union_left
      have hreach_P'_le (y : S) : reachProb κ ((P' : Set S)ᶜ) y ≤
          reachProb κ ((cur.exploredStates : Set S)ᶜ) y := by
        have hsub_c : ((P' : Set S)ᶜ) ⊆ ((cur.exploredStates : Set S)ᶜ) :=
          Set.compl_subset_compl.mpr (Finset.coe_subset.mpr hP_mono)
        have hvi : ∀ j : ℕ, ∀ z : S,
            reachValueIter κ ((P' : Set S)ᶜ) j z ≤
              reachProb κ ((cur.exploredStates : Set S)ᶜ) z := by
          intro j; induction j with
          | zero => intro z; rw [reachValueIter_zero]; exact reachProb_nonneg κ _ z
          | succ i ihi =>
            intro z; rw [reachValueIter_succ]
            by_cases hz : z ∈ ((P' : Set S)ᶜ)
            · rw [reachBellmanOp_of_mem κ _ _ hz, reachProb_of_mem κ (hsub_c hz)]
            · by_cases hc : z ∈ cannotReachSet κ ((P' : Set S)ᶜ)
              · rw [reachBellmanOp_of_mem_cannotReachSet κ _ _ hc]; exact reachProb_nonneg κ _ z
              · rw [reachBellmanOp_of_notMem κ _ _ hz hc]
                by_cases hz2 : z ∈ ((cur.exploredStates : Set S)ᶜ)
                · rw [reachProb_of_mem κ hz2]
                  exact (expectedStep_mono κ z fun w ↦
                    (ihi w).trans (reachProb_le_one κ _ w)).trans_eq (expectedStep_const κ z 1)
                · rw [reachProb_eq_expectedStep_of_notMem κ hz2]
                  exact expectedStep_mono κ z ihi
        exact le_of_tendsto (tendsto_reachValueIter κ ((P' : Set S)ᶜ) y)
          (Eventually.of_forall fun j ↦ hvi j y)
      have hbackprop_sound (R : Finset S) (hR : R ∈ bsccs κ) (lu : (S → ℝ) × (S → ℝ))
          (hlu : ∀ s : S, 0 ≤ lu.1 s ∧ lu.1 s ≤ reachProb κ (R : Set S) s ∧
            reachProb κ (R : Set S) s ≤ lu.2 s ∧ lu.2 s ≤ 1) :
          let res := reversePathBackprop κ path lu
          ∀ s : S, 0 ≤ res.1 s ∧ res.1 s ≤ reachProb κ (R : Set S) s ∧
            reachProb κ (R : Set S) s ≤ res.2 s ∧ res.2 s ≤ 1 := by
        rw [reversePathBackprop_def]
        have hclosed := ((mem_bsccs_iff κ R).mp hR).isClosedSet
        suffices hfold : ∀ (L : List S) (cur_lu : (S → ℝ) × (S → ℝ)),
            (∀ s : S, 0 ≤ cur_lu.1 s ∧ cur_lu.1 s ≤ reachProb κ (R : Set S) s ∧
              reachProb κ (R : Set S) s ≤ cur_lu.2 s ∧ cur_lu.2 s ≤ 1) →
            ∀ s : S,
              let r := L.foldl (fun c x ↦ (Function.update c.1 x (expectedStep κ x c.1),
                Function.update c.2 x (expectedStep κ x c.2))) cur_lu
              0 ≤ r.1 s ∧ r.1 s ≤ reachProb κ (R : Set S) s ∧
                reachProb κ (R : Set S) s ≤ r.2 s ∧ r.2 s ≤ 1 from hfold path.reverse lu hlu
        intro L; induction L with
        | nil => exact fun _ hc s ↦ hc s
        | cons a rest ihr =>
          intro cur_lu hc
          refine ihr _ fun s ↦ ?_
          by_cases hsa : s = a
          · subst hsa; simp only [Function.update_self]
            have hr_eq := reachProb_eq_expectedStep_of_isClosedSet hclosed s
            exact ⟨(expectedStep_const κ s 0).symm.trans_le
                (expectedStep_mono κ s fun y ↦ (hc y).1),
              hr_eq ▸ expectedStep_mono κ s fun y ↦ (hc y).2.1,
              hr_eq ▸ expectedStep_mono κ s fun y ↦ (hc y).2.2.1,
              (expectedStep_mono κ s fun y ↦ (hc y).2.2.2).trans_eq (expectedStep_const κ s 1)⟩
          · simp only [Function.update_of_ne hsa]; exact hc s
      have huErr_fold (B_mid : Finset (Finset S)) (hB_mid_sub : B_mid ⊆ bsccs κ)
          (hB_mid_P' : ∀ R ∈ B_mid, R ⊆ P') (u0 : S → ℝ)
          (hu0 : ∀ s : S, 0 ≤ u0 s ∧ reachProb κ ((P' : Set S)ᶜ) s ≤ u0 s ∧ u0 s ≤ 1) :
          ∀ L : List S, (∀ x ∈ L, x ∈ P') →
            let uf := L.foldl (fun c x ↦ Function.update c x
              (if ∃ R ∈ B_mid, x ∈ R then 0 else expectedStep κ x c)) u0
            ∀ s : S, 0 ≤ uf s ∧ reachProb κ ((P' : Set S)ᶜ) s ≤ uf s ∧ uf s ≤ 1 := by
        intro L; induction L generalizing u0 with
        | nil => exact fun _ s ↦ hu0 s
        | cons a rest ihr =>
          intro hL
          refine ihr _ (fun s ↦ ?_) (fun x hx ↦ hL x (List.mem_cons_of_mem a hx))
          by_cases hsa : s = a
          · subst hsa; simp only [Function.update_self]
            split_ifs with hex
            · obtain ⟨R, hRB, hsR⟩ := hex
              have h0 : reachProb κ ((P' : Set S)ᶜ) s = 0 := by
                refine (mem_cannotReachSet_iff_reachProb_eq_zero κ _ s).mp
                  ((mem_cannotReachSet_iff κ _ s).mpr fun ⟨t, ht_c, hr⟩ ↦ ht_c ?_)
                exact Finset.mem_coe.mpr (hB_mid_P' R hRB (Finset.mem_coe.mp
                  (((mem_bsccs_iff κ R).mp (hB_mid_sub hRB)).isClosedSet.mem_of_reaches
                    (DiscreteMeasurableSpace.forall_measurableSet _)
                    (Finset.mem_coe.mpr hsR) hr)))
              exact ⟨le_rfl, h0.le, zero_le_one⟩
            · have hs_not_c : s ∉ ((P' : Set S)ᶜ) := fun hc ↦
                hc (Finset.mem_coe.mpr (hL s List.mem_cons_self))
              exact ⟨(expectedStep_const κ s 0).symm.trans_le
                  (expectedStep_mono κ s fun y ↦ (hu0 y).1),
                (reachProb_eq_expectedStep_of_notMem κ hs_not_c).trans_le
                  (expectedStep_mono κ s fun y ↦ (hu0 y).2.1),
                (expectedStep_mono κ s fun y ↦ (hu0 y).2.2).trans_eq (expectedStep_const κ s 1)⟩
          · simp only [Function.update_of_ne hsa]; exact hu0 s
      have hpath_in_P' : ∀ x ∈ path.reverse, x ∈ P' := fun x hx ↦
        Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_reverse.mp hx))
      rw [alg4Run_succ]
      change (let st_next := alg4Step κ path lastS cur; _)
      by_cases hhit : ∃ R ∈ cur.fw.exploredBsccs, lastS ∈ R
      · rw [alg4Step_of_hit κ path lastS cur hhit]
        dsimp only [alg4PostBackprop, alg4MidHit]
        let R_hit := Classical.choose hhit
        have hR_hit_exp : R_hit ∈ cur.fw.exploredBsccs := (Classical.choose_spec hhit).1
        have hR_hit : R_hit ∈ bsccs κ := hfw_B hR_hit_exp
        have hhalve := (approxBsccHalve_sound_and_halves κ hR_hit
          (hfw_d R_hit hR_hit hR_hit_exp)).1
        refine ⟨(isSoundFrameworkState_iff κ _).mpr
          ⟨hfw_B, fun R hR s ↦ ?_, fun R hR hRB s hs ↦ ?_, fun R hnot s ↦ ?_⟩,
          fun R hRB ↦ (hB_in_P R hRB).trans hP_mono,
          huErr_fold cur.fw.exploredBsccs hfw_B
            (fun R hRB ↦ (hB_in_P R hRB).trans hP_mono) cur.unknownErr
            (fun s ↦ ⟨(huErr s).1, (hreach_P'_le s).trans (huErr s).2.1, (huErr s).2.2⟩)
            path.reverse hpath_in_P'⟩
        · dsimp only; split_ifs with hRB
          · exact hbackprop_sound R hR _ (hfw_r R hR) s
          · exact hfw_r R hR s
        · dsimp only; split_ifs with hReq
          · cases hReq
            have hp := hfw_d _ hR hRB s hs
            have hh := hhalve s hs
            exact ⟨hp.1.trans hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.trans hp.2.2.2⟩
          · exact hfw_d R hR hRB s hs
        · dsimp only
          have hne : R ≠ R_hit := fun h ↦ hnot (h ▸ hR_hit_exp)
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne),
            ite_eq_right_of_eq_false _ _ (eq_false hne)]
          exact hfw_un R hnot s
      · rw [alg4Step_of_not_hit κ path lastS cur hhit]
        dsimp only [alg4PostBackprop, alg4MidExplore]
        let B_next := bsccsInCore κ P'
        have hB_sub : B_next ⊆ bsccs κ := bsccsInCore_subset_bsccs κ P'
        have hB_mono_step : cur.fw.exploredBsccs ⊆ B_next := fun R hR ↦
          (mem_bsccsInCore_iff κ P' R).mpr ⟨hfw_B hR, (hB_in_P R hR).trans hP_mono⟩
        let expFw := frameworkExploreStep B_next cur.fw
        have hexp_sound := (isSoundFrameworkState_iff κ expFw).mp
          (frameworkExploreStep_sound κ hfw hB_mono_step hB_sub).1
        have hu0_bound (s : S) :
            let u0 := if ∃ R ∈ B_next, s ∈ R then (0 : ℝ) else cur.unknownErr s
            0 ≤ u0 ∧ reachProb κ ((P' : Set S)ᶜ) s ≤ u0 ∧ u0 ≤ 1 := by
          dsimp only; split_ifs with hex
          · obtain ⟨R, hRB, hsR⟩ := hex
            have h0 : reachProb κ ((P' : Set S)ᶜ) s = 0 := by
              refine (mem_cannotReachSet_iff_reachProb_eq_zero κ _ s).mp
                ((mem_cannotReachSet_iff κ _ s).mpr fun ⟨t, ht_c, hr⟩ ↦ ht_c ?_)
              exact Finset.mem_coe.mpr (((mem_bsccsInCore_iff κ P' R).mp hRB).2 (Finset.mem_coe.mp
                (((mem_bsccs_iff κ R).mp (hB_sub hRB)).isClosedSet.mem_of_reaches
                  (DiscreteMeasurableSpace.forall_measurableSet _)
                  (Finset.mem_coe.mpr hsR) hr)))
            exact ⟨le_rfl, h0.le, zero_le_one⟩
          · exact ⟨(huErr s).1, (hreach_P'_le s).trans (huErr s).2.1, (huErr s).2.2⟩
        refine ⟨(isSoundFrameworkState_iff κ _).mpr
          ⟨by dsimp only; rw [frameworkExploreStep_exploredBsccs]; exact hB_sub,
            fun R hR s ↦ ?_, fun R hR hRB s hs ↦ ?_, fun R hnot s ↦ ?_⟩,
          fun R hRB ↦ ?_,
          by
            rw [frameworkExploreStep_exploredBsccs]
            exact huErr_fold B_next hB_sub (fun R hRB ↦ ((mem_bsccsInCore_iff κ P' R).mp hRB).2)
              (fun s ↦ if ∃ R ∈ B_next, s ∈ R then 0 else cur.unknownErr s)
              hu0_bound path.reverse hpath_in_P'⟩
        · dsimp only; split_ifs with hRB
          · exact hbackprop_sound R hR _ (hexp_sound.2.1 R hR) s
          · exact hexp_sound.2.1 R hR s
        · dsimp only at hRB ⊢
          rw [frameworkExploreStep_exploredBsccs] at hRB
          split_ifs with hcard1
          · obtain ⟨⟨_, hR_not_old⟩, hcard_eq, _⟩ := hcard1
            obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hcard_eq
            have hsa : s = a := Finset.mem_singleton.mp (ha_eq ▸ hs)
            have hp := isProbDist_bsccStationary κ ((mem_bsccs_iff κ R).mp hR)
            have hs_stat1 : bsccStationary κ ((mem_bsccs_iff κ R).mp hR) s = 1 := by
              have hsum := hp.sum_eq_one
              have hrest : ∑ x ∈ Finset.univ.erase s,
                  bsccStationary κ ((mem_bsccs_iff κ R).mp hR) x = 0 :=
                Finset.sum_eq_zero fun x hx ↦ bsccStationary_eq_zero_of_notMem κ _ fun hxR ↦
                  (Finset.mem_erase.mp hx).1
                    ((Finset.mem_singleton.mp (ha_eq ▸ Finset.mem_coe.mp hxR)).trans hsa.symm)
              linarith [Finset.add_sum_erase Finset.univ
                (bsccStationary κ ((mem_bsccs_iff κ R).mp hR)) (Finset.mem_univ s)]
            have hu1 : expFw.uDist R s = 1 := by
              dsimp only [expFw]; rw [frameworkExploreStep_uDist]
              exact (hfw_un R hR_not_old s).2
            rw [hs_stat1, hu1]
            exact ⟨zero_le_one, le_rfl, le_rfl, le_rfl⟩
          · exact hexp_sound.2.2.1 R hR (by rw [frameworkExploreStep_exploredBsccs]; exact hRB) s hs
        · dsimp only at hnot ⊢
          rw [frameworkExploreStep_exploredBsccs] at hnot
          have hnot_new : ¬ ((R ∈ B_next ∧ R ∉ cur.fw.exploredBsccs) ∧ R.card = 1 ∧ s ∈ R) :=
            fun h ↦ hnot h.1.1
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_new)]
          exact hexp_sound.2.2.2 R (by rw [frameworkExploreStep_exploredBsccs]; exact hnot) s
        · rw [frameworkExploreStep_exploredBsccs] at hRB
          exact ((mem_bsccsInCore_iff κ P' R).mp hRB).2
  obtain ⟨hfw, _, huErr⟩ := hinv n
  exact ⟨hfw, huErr, fun hgap s ↦ frameworkOutput_sound_of_loopGap_le κ hfw s₀ hgap s⟩

/-- Concrete non-vacuity producer witness for Algorithm 4 on `errata2Kernel` (`Fin 3`): sampling
`([1, 2], 2)` in step `0` (discovering `{2}` with `|R| = 1 ⇒ l^{{2}}(2) = 1`) and `([0, 1], 1)` in
step `1` (stopping on state repetition `1 ∉ B` and backpropagating along `[1, 0]`) achieves
`frameworkLoopGap = 1 / 4 ≤ 1 / 2` and produces sound `(1 / 2)`-precise stationary bounds. -/
theorem alg4_concrete_witness :
    let samples : ℕ → List (Fin 3) × Fin 3 :=
      fun n ↦ if n = 0 then ([1, 2], 2) else ([0, 1], 1)
    let st := alg4Run errata2Kernel 0 samples 2
    IsSoundFrameworkState errata2Kernel st.fw ∧
      frameworkLoopGap st.fw 0 ≤ 1 / 2 ∧
      let res := frameworkOutput st.fw 0
      ∀ s : Fin 3, 0 ≤ res.1 s ∧ res.1 s ≤ stationaryDist errata2Kernel 0 s ∧
        stationaryDist errata2Kernel 0 s ≤ res.2 s ∧ res.2 s ≤ 1 ∧ res.2 s - res.1 s ≤ 1 / 2 := by
  intro samples st
  have hsound2 := alg4Run_sound_and_correct errata2Kernel 0 samples 2
  have hBcore_eq (E : Finset (Fin 3)) (h2E : (2 : Fin 3) ∈ E) :
      bsccsInCore errata2Kernel E = {{2}} := by
    ext R
    rw [mem_bsccsInCore_iff, bsccs_errata2Kernel, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ Finset.singleton_subset_iff.mpr h2E⟩⟩
  let st1 := alg4Run errata2Kernel 0 samples 1
  have h2_P1 : (2 : Fin 3) ∈
      (alg4Init (0 : Fin 3)).exploredStates ∪ ([1, 2] : List (Fin 3)).toFinset := by
    simp [alg4Init]
  have hnot0 : ¬ ∃ R ∈ (alg4Init (0 : Fin 3)).fw.exploredBsccs, (2 : Fin 3) ∈ R := by
    simp [alg4Init]
  have hst1_eq : st1 = alg4PostBackprop errata2Kernel [1, 2]
      ((alg4Init (0 : Fin 3)).exploredStates ∪ ([1, 2] : List (Fin 3)).toFinset)
      (alg4MidExplore errata2Kernel
        ((alg4Init (0 : Fin 3)).exploredStates ∪ ([1, 2] : List (Fin 3)).toFinset)
        (alg4Init 0)) := by
    dsimp only [st1]; rw [alg4Run_succ, alg4Run_zero]
    exact alg4Step_of_not_hit errata2Kernel [1, 2] 2 (alg4Init 0) hnot0
  have hst1_props : st1.fw.exploredBsccs = {{2}} ∧
      st1.fw.lReach {2} 2 = 1 ∧ st1.fw.lReach {2} 1 = 1 / 2 ∧ st1.fw.lReach {2} 0 = 0 ∧
      st1.fw.lDist {2} 2 = 1 ∧ st1.fw.uDist {2} 2 = 1 ∧ (2 : Fin 3) ∈ st1.exploredStates := by
    rw [hst1_eq]
    dsimp only [alg4PostBackprop, alg4MidExplore]
    rw [hBcore_eq _ h2_P1]
    have hexp2 : expectedStep errata2Kernel 2
        ((frameworkExploreStep {{2}} (frameworkInit (Fin 3))).lReach {2}) = 1 := by
      rw [expectedStep_apply, Fin.sum_univ_three]
      simp [frameworkExploreStep_lReach_def]
    have hexp1 : expectedStep errata2Kernel 1
        (Function.update ((frameworkExploreStep {{2}} (frameworkInit (Fin 3))).lReach {2}) 2 1) =
        1 / 2 := by
      rw [expectedStep_apply, Fin.sum_univ_three]
      simp [frameworkExploreStep_lReach_def]
    have hrev_eq : reversePathBackprop errata2Kernel [1, 2]
        ((frameworkExploreStep {{2}} (frameworkInit (Fin 3))).lReach {2},
         (frameworkExploreStep {{2}} (frameworkInit (Fin 3))).uReach {2}) =
        (Function.update
          (Function.update ((frameworkExploreStep {{2}} (frameworkInit (Fin 3))).lReach {2}) 2 1)
          1 (1 / 2),
         (reversePathBackprop errata2Kernel [1, 2]
           ((frameworkExploreStep {{2}} (frameworkInit (Fin 3))).lReach {2},
            (frameworkExploreStep {{2}} (frameworkInit (Fin 3))).uReach {2})).2) := by
      refine Prod.ext ?_ rfl
      rw [reversePathBackprop_def]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.foldl_cons, List.foldl_nil, hexp2, hexp1]
    have hmem_exp1 : ({(2 : Fin 3)} : Finset (Fin 3)) ∈
        (frameworkExploreStep {{2}} (alg4Init (0 : Fin 3)).fw).exploredBsccs := by simp
    refine ⟨by simp [alg4Init], ?_, ?_, ?_, by simp [alg4Init], by simp [alg4Init],
      by simp [alg4Init]⟩
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hmem_exp1)]
      dsimp only [alg4Init]; rw [hrev_eq]; simp
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hmem_exp1)]
      dsimp only [alg4Init]; rw [hrev_eq]; simp
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hmem_exp1)]
      dsimp only [alg4Init]; rw [hrev_eq]; simp [frameworkExploreStep_lReach_def]
  obtain ⟨hB1, hl2_1, hl1_1, hl0_1, hld1, hud1, h2_in_st1⟩ := hst1_props
  have hnot1 : ¬ ∃ R ∈ st1.fw.exploredBsccs, (1 : Fin 3) ∈ R := by rw [hB1]; simp
  have h2_P2 : (2 : Fin 3) ∈ st1.exploredStates ∪ ([0, 1] : List (Fin 3)).toFinset :=
    Finset.mem_union_left _ h2_in_st1
  have hst2_eq : st = alg4PostBackprop errata2Kernel [0, 1]
      (st1.exploredStates ∪ ([0, 1] : List (Fin 3)).toFinset)
      (alg4MidExplore errata2Kernel
        (st1.exploredStates ∪ ([0, 1] : List (Fin 3)).toFinset) st1) := by
    change alg4Step errata2Kernel [0, 1] 1 st1 = _
    exact alg4Step_of_not_hit errata2Kernel [0, 1] 1 st1 hnot1
  have hst2_props : st.fw.exploredBsccs = {{2}} ∧
      st.fw.lReach {2} 0 = 3 / 4 ∧ st.fw.lDist {2} 2 = 1 ∧ st.fw.uDist {2} 2 = 1 := by
    rw [hst2_eq]
    dsimp only [alg4PostBackprop, alg4MidExplore]
    rw [hBcore_eq _ h2_P2]
    have hexp_eq : (frameworkExploreStep {{2}} st1.fw).lReach {2} = st1.fw.lReach {2} := by
      ext x; rw [frameworkExploreStep_lReach_def, hB1]; simp
    have hexp1' : expectedStep errata2Kernel 1 (st1.fw.lReach {2}) = 3 / 4 := by
      rw [expectedStep_apply, Fin.sum_univ_three, hl0_1, hl1_1, hl2_1]
      simp; norm_num
    have hexp0' : expectedStep errata2Kernel 0
        (Function.update (st1.fw.lReach {2}) 1 (3 / 4)) = 3 / 4 := by
      rw [expectedStep_apply, Fin.sum_univ_three]
      simp
    have hmem_exp2 : ({(2 : Fin 3)} : Finset (Fin 3)) ∈
        (frameworkExploreStep {{2}} st1.fw).exploredBsccs := by simp
    refine ⟨by simp, ?_, by simp [hB1, hld1], by simp [hud1]⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hmem_exp2), hexp_eq, reversePathBackprop_def]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.foldl_cons, List.foldl_nil, hexp1', hexp0']
    simp
  obtain ⟨hB2, hl0_2, hld2, hud2⟩ := hst2_props
  have herr0 : bsccDistErr st.fw {2} = 0 := by
    rw [bsccDistErr_of_nonempty _ ⟨2, Finset.mem_singleton_self 2⟩, Finset.sup'_singleton,
      hld2, hud2, sub_self]
  have hgap : frameworkLoopGap st.fw 0 ≤ 1 / 2 := by
    rw [frameworkLoopGap_def, hB2, Finset.sum_singleton, Finset.sum_singleton, hl0_2, herr0]
    norm_num
  exact ⟨hsound2.1, hgap, hsound2.2.2 hgap⟩

end ConcreteAlgorithm4

end Papers.arxiv_2301_08137
