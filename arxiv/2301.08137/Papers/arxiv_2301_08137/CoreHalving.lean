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

public import Papers.arxiv_2301_08137.Framework
public import Papers.arxiv_2301_08137.MeanPayoff

import TauCeti.Probability.MarkovChain.ClosedClass
import TauCeti.Probability.MarkovChain.Reachability

/-!
# $\delta$-Cores, Restricted Reachability, and Intra-BSCC Error Halving

This module provides the $\delta$-core and BSCC error-halving foundations for Section 4.2
(`4_sampling.tex`, lines 111–163) and Appendix B.3 (`9_appendix.tex`, lines 209–229) of Tobias
Meggendorfer, *Correct Approximation of Stationary Distributions* (`arXiv:2301.08137v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_08137.isClosedSet_of_transProb_zero`,
  `exists_bscc_subset_of_isClosedSet`: closed-set criterion and BSCC containment in every
  non-empty closed finite set.
* `Papers.arxiv_2301_08137.IsEpsCore`, `bsccsInCore`, `coreAbsorbKernel`,
  `sum_coreAbsorb_reachProb_add_compl_eq_one`, `sum_bsccs_subset_core_reachProb`: $\delta$-cores
  and the exact restricted-reachability identity on $P \subseteq S$.
* `Papers.arxiv_2301_08137.approxBsccHalve`, `approxBsccHalve_sound_and_halves`: concrete
  Algorithm 1 distribution refinement via the lazy subtype chain, halving `bsccDistErr` on
  arbitrary (possibly periodic) BSCCs.

## Source correspondence

* `4_sampling.tex` lines 126 & 145 (`RefineDistribution` halving and $\delta$-core definition).
* `9_appendix.tex` line 218 (reachability mass of BSCCs inside an $(\varepsilon / 4)$-core).
-/

public section

namespace Papers.arxiv_2301_08137

open MeasureTheory ProbabilityTheory Filter Set Topology Matrix
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 1. Closed-Set BSCC Existence and $\delta$-Cores -/

section CoresAndClosedSets

theorem IsBSCC.isClosedSet {S : Type*} [MeasurableSpace S] {κ : Kernel S S} {R : Set S}
    (hR : IsBSCC κ R) : κ.IsClosedSet R :=
  ((isBSCC_iff κ R).mp hR).2

theorem IsBSCC.posReaches {S : Type*} [MeasurableSpace S] {κ : Kernel S S} {R : Set S}
    (hR : IsBSCC κ R) {s : S} (hs : s ∈ R) {s' : S} (hs' : s' ∈ R) : PosReaches κ s s' :=
  ((isStronglyConnectedSet_iff κ R).mp ((isSCC_iff κ R).mp ((isBSCC_iff κ R).mp hR).1).1).2
    s hs s' hs'

theorem isClosedSet_of_transProb_zero {S : Type*} [MeasurableSpace S] [Finite S]
    (κ : Kernel S S) [IsFiniteKernel κ] {K : Finset S}
    (hK : ∀ x ∈ K, ∀ y ∉ K, transProb κ x y = 0) : κ.IsClosedSet (K : Set S) := by
  classical
  cases nonempty_fintype S
  rw [Kernel.isClosedSet_def]; intro x hx
  have hcompl : (K : Set S)ᶜ = ⋃ y ∈ Finset.univ.filter (fun y ↦ y ∉ K), ({y} : Set S) := by
    ext y; simp
  rw [hcompl]
  refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun y hy ↦ ?_
  have htp := hK x (Finset.mem_coe.mp hx) y (Finset.mem_filter.mp hy).2
  rwa [transProb_apply, Measure.real_def, ENNReal.toReal_eq_zero_iff,
    or_iff_left (measure_ne_top _ _)] at htp

/-- A subset `P : Finset S` is a `δ`-core from initial state `s₀` (`4_sampling.tex` line 145) if
`Pr_{M, s₀}[◇ Pᶜ] < δ`. -/
def IsEpsCore {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]
    (s₀ : S) (δ : ℝ) (P : Finset S) : Prop :=
  reachProb κ ((P : Set S)ᶜ) s₀ < δ

@[simp, grind =] theorem isEpsCore_iff {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (s₀ : S) (δ : ℝ) (P : Finset S) :
    IsEpsCore κ s₀ δ P ↔ reachProb κ ((P : Set S)ᶜ) s₀ < δ := by rfl

variable {S : Type*} [MeasurableSpace S] [Fintype S] [DiscreteMeasurableSpace S]

/-- Finset of BSCCs of `κ` contained in `P`. -/
noncomputable def bsccsInCore (κ : Kernel S S) (P : Finset S) : Finset (Finset S) := by
  classical exact (bsccs κ).filter (· ⊆ P)

omit [DiscreteMeasurableSpace S] in
@[simp] theorem mem_bsccsInCore_iff (κ : Kernel S S) (P R : Finset S) :
    R ∈ bsccsInCore κ P ↔ R ∈ bsccs κ ∧ R ⊆ P := by
  classical simp [bsccsInCore]

omit [DiscreteMeasurableSpace S] in
theorem bsccsInCore_subset_bsccs (κ : Kernel S S) (P : Finset S) :
    bsccsInCore κ P ⊆ bsccs κ := fun _ h ↦ ((mem_bsccsInCore_iff κ P _).mp h).1

/-- Every non-empty closed finite set `K` of a finite Markov chain contains a BSCC `R ⊆ K`. -/
theorem exists_bscc_subset_of_isClosedSet (κ : Kernel S S) [IsMarkovKernel κ] {K : Finset S}
    (hne : K.Nonempty) (hclosed : κ.IsClosedSet (K : Set S)) :
    ∃ R ∈ bsccs κ, R ⊆ K := by
  obtain ⟨x₀, hx₀⟩ := hne
  let μ := markovChainLaw (Measure.dirac x₀) κ
  have hmeas_ev : MeasurableSet {ω : ℕ → S | ∃ R ∈ bsccs κ, ∃ n₀ : ℕ, ∀ n > n₀, ω n ∈ R} := by
    classical
    have heq : {ω : ℕ → S | ∃ R ∈ bsccs κ, ∃ n₀ : ℕ, ∀ n > n₀, ω n ∈ R} =
        ⋃ R ∈ bsccs κ, ⋃ n₀ : ℕ, ⋂ n : ℕ, ⋂ (_ : n > n₀), {ω : ℕ → S | ω n ∈ (R : Set S)} := by
      ext ω; simp
    rw [heq]
    exact MeasurableSet.biUnion (Finset.countable_toSet _) fun R _ ↦
      MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
        (DiscreteMeasurableSpace.forall_measurableSet (R : Set S)).preimage
          (measurable_pi_apply n)
  have hae_ev : ∀ᵐ ω ∂μ, ∃ R ∈ bsccs κ, ∃ n₀ : ℕ, ∀ n > n₀, ω n ∈ R := by
    rw [ae_iff]
    change μ ({ω : ℕ → S | ∃ R ∈ bsccs κ, ∃ n₀ : ℕ, ∀ n > n₀, ω n ∈ R}ᶜ) = 0
    rw [prob_compl_eq_zero_iff hmeas_ev]
    exact mc_bscc_eventually_forever κ x₀
  have hae_all : ∀ᵐ ω ∂μ, (∃ R ∈ bsccs κ, ∃ n₀ : ℕ, ∀ n > n₀, ω n ∈ R) ∧
      ω 0 = x₀ ∧ ∀ m n, m ≤ n → κ.Reaches (ω m) (ω n) := by
    filter_upwards [hae_ev, markovChainLaw_dirac_ae_apply_zero κ x₀,
      κ.ae_forall_reaches (Measure.dirac x₀)] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨ω, ⟨R, hR, n₀, hstay⟩, h0, hreach⟩ := hae_all.exists
  have hmem_R : ω (n₀ + 1) ∈ R := hstay (n₀ + 1) (Nat.lt_succ_self n₀)
  have hmem_K : ω (n₀ + 1) ∈ (K : Set S) :=
    hclosed.mem_of_reaches (DiscreteMeasurableSpace.forall_measurableSet _)
      (h0 ▸ Finset.mem_coe.mpr hx₀) (hreach 0 (n₀ + 1) (Nat.zero_le _))
  refine ⟨R, hR, fun z hz ↦ Finset.mem_coe.mp ?_⟩
  have hR_bscc := (mem_bsccs_iff κ R).mp hR
  exact hclosed.mem_of_reaches (DiscreteMeasurableSpace.forall_measurableSet _) hmem_K
    (hR_bscc.posReaches (Finset.mem_coe.mpr hmem_R) (Finset.mem_coe.mpr hz)).reaches

/-- Transition rows of the absorbed-outside-`P` chain: copies `κ` on `s ∈ P` and makes every
`s ∉ P` absorbing. -/
noncomputable def coreAbsorbRow (κ : Kernel S S) (P : Finset S) (s s' : S) : ℝ := by
  classical exact if s ∈ P then transProb κ s s' else if s' = s then 1 else 0

theorem isProbDist_coreAbsorbRow (κ : Kernel S S) [IsMarkovKernel κ] (P : Finset S) (s : S) :
    IsProbDist (coreAbsorbRow κ P s) := by
  classical
  rw [isProbDist_iff]
  refine ⟨fun s' ↦ ?_, ?_⟩
  · dsimp [coreAbsorbRow]; split_ifs
    exacts [transProb_nonneg κ s s', zero_le_one, le_rfl]
  · dsimp [coreAbsorbRow]; split_ifs
    · exact sum_transProb_eq_one κ s
    · simp

/-- Markov kernel `κ_P` agreeing with `κ` on `P` and absorbing on `S \ P`. -/
noncomputable def coreAbsorbKernel (κ : Kernel S S) [IsMarkovKernel κ] (P : Finset S) :
    Kernel S S :=
  Kernel.ofPMF fun s ↦ (isProbDist_coreAbsorbRow κ P s).toPMF

instance instIsMarkovKernelCoreAbsorbKernel (κ : Kernel S S) [IsMarkovKernel κ] (P : Finset S) :
    IsMarkovKernel (coreAbsorbKernel κ P) := by
  unfold coreAbsorbKernel; infer_instance

theorem transProb_coreAbsorbKernel (κ : Kernel S S) [IsMarkovKernel κ] (P : Finset S) (s s' : S) :
    transProb (coreAbsorbKernel κ P) s s' = coreAbsorbRow κ P s s' := by
  rw [coreAbsorbKernel, transProb_ofPMF, IsProbDist.toReal_toPMF_apply]

theorem expectedStep_coreAbsorbKernel_of_mem (κ : Kernel S S) [IsMarkovKernel κ] {P : Finset S}
    {s : S} (hs : s ∈ P) (f : S → ℝ) :
    expectedStep (coreAbsorbKernel κ P) s f = expectedStep κ s f := by
  classical
  simp only [expectedStep_apply, transProb_coreAbsorbKernel, coreAbsorbRow, hs, ↓reduceIte]

theorem isClosedSet_coreAbsorbKernel_singleton_of_notMem (κ : Kernel S S) [IsMarkovKernel κ]
    {P : Finset S} {s : S} (hs : s ∉ P) :
    (coreAbsorbKernel κ P).IsClosedSet ({s} : Set S) := by
  classical
  have hcl : (coreAbsorbKernel κ P).IsClosedSet (({s} : Finset S) : Set S) := by
    refine isClosedSet_of_transProb_zero (coreAbsorbKernel κ P) (K := {s}) fun x hx y hy ↦ ?_
    rw [Finset.mem_singleton] at hx hy; subst hx
    rw [transProb_coreAbsorbKernel]; dsimp [coreAbsorbRow]
    simp [hs, hy]
  simpa using hcl

theorem reachProb_coreAbsorbKernel_eq_zero_of_notMem (κ : Kernel S S) [IsMarkovKernel κ]
    {P R : Finset S} (hRP : R ⊆ P) {s : S} (hs : s ∉ P) :
    reachProb (coreAbsorbKernel κ P) (R : Set S) s = 0 := by
  refine (mem_cannotReachSet_iff_reachProb_eq_zero (coreAbsorbKernel κ P) (R : Set S) s).mp
    ((mem_cannotReachSet_iff _ _ _).mpr fun ⟨t, htR, hreach⟩ ↦ hs ?_)
  have hts : t ∈ ({s} : Set S) := (isClosedSet_coreAbsorbKernel_singleton_of_notMem κ hs
    |>.mem_of_reaches (measurableSet_singleton s) (Set.mem_singleton s) hreach)
  rw [Set.mem_singleton_iff.mp hts] at htR
  exact hRP (Finset.mem_coe.mp htR)

theorem isClosedSet_coreAbsorbKernel_of_subset (κ : Kernel S S) [IsMarkovKernel κ]
    {P R : Finset S} (hRP : R ⊆ P) (hclosed : κ.IsClosedSet (R : Set S)) :
    (coreAbsorbKernel κ P).IsClosedSet (R : Set S) := by
  classical
  refine isClosedSet_of_transProb_zero (coreAbsorbKernel κ P) (K := R) fun x hx y hy ↦ ?_
  rw [transProb_coreAbsorbKernel]; dsimp [coreAbsorbRow]
  simp only [hRP hx, ↓reduceIte]
  have h0 : κ x {y} = 0 := nonpos_iff_eq_zero.mp
    ((measure_mono (Set.singleton_subset_iff.mpr (Finset.mem_coe.not.mpr hy))).trans_eq
      ((Kernel.isClosedSet_def κ (R : Set S)).mp hclosed x (Finset.mem_coe.mpr hx)))
  simp [transProb_apply, Measure.real_def, h0]

theorem reachProb_coreAbsorbKernel_eq_zero_of_mem_other_bscc (κ : Kernel S S) [IsMarkovKernel κ]
    {P R R' : Finset S} (hR : R ∈ bsccs κ) (hR' : R' ∈ bsccs κ) (hR'P : R' ⊆ P) (hne : R' ≠ R)
    {s : S} (hs : s ∈ R') :
    reachProb (coreAbsorbKernel κ P) (R : Set S) s = 0 := by
  have hcl := isClosedSet_coreAbsorbKernel_of_subset κ hR'P
    ((mem_bsccs_iff κ R').mp hR').isClosedSet
  refine (mem_cannotReachSet_iff_reachProb_eq_zero (coreAbsorbKernel κ P) (R : Set S) s).mp
    ((mem_cannotReachSet_iff _ _ _).mpr fun ⟨t, htR, hreach⟩ ↦ ?_)
  have htR' := hcl.mem_of_reaches (DiscreteMeasurableSpace.forall_measurableSet _)
    (Finset.mem_coe.mpr hs) hreach
  exact Set.disjoint_left.mp (bsccs_pairwiseDisjoint κ hR' hR hne) htR' htR

theorem reachProb_coreAbsorbKernel_le_reachProb (κ : Kernel S S) [IsMarkovKernel κ]
    {P R : Finset S} (hRP : R ⊆ P) (s : S) :
    reachProb (coreAbsorbKernel κ P) (R : Set S) s ≤ reachProb κ (R : Set S) s := by
  have hiter (k : ℕ) : ∀ x : S,
      reachValueIter (coreAbsorbKernel κ P) (R : Set S) k x ≤ reachProb κ (R : Set S) x := by
    induction k with
    | zero => intro x; rw [reachValueIter_zero]; exact reachProb_nonneg κ (R : Set S) x
    | succ k ih =>
      intro x; rw [reachValueIter_succ]
      by_cases hxR : x ∈ (R : Set S)
      · rw [reachBellmanOp_of_mem _ _ _ hxR, reachProb_of_mem κ hxR]
      · by_cases hx0 : x ∈ cannotReachSet (coreAbsorbKernel κ P) (R : Set S)
        · rw [reachBellmanOp_of_mem_cannotReachSet _ _ _ hx0]; exact reachProb_nonneg κ _ x
        · rw [reachBellmanOp_of_notMem _ _ _ hxR hx0]
          have hxP : x ∈ P := by
            by_contra hnotP
            exact hx0 ((mem_cannotReachSet_iff_reachProb_eq_zero _ _ _).mpr
              (reachProb_coreAbsorbKernel_eq_zero_of_notMem κ hRP hnotP))
          rw [expectedStep_coreAbsorbKernel_of_mem κ hxP,
            reachProb_eq_expectedStep_of_notMem κ hxR]
          exact expectedStep_mono κ x ih
  exact le_of_tendsto (tendsto_reachValueIter (coreAbsorbKernel κ P) (R : Set S) s)
    (Eventually.of_forall fun k ↦ hiter k s)

/-- Exact decomposition of paths starting at `s`: the sum of probabilities of reaching BSCCs
`R ⊆ P` without leaving `P`, plus the probability of ever leaving `P`, equals `1`. -/
theorem sum_coreAbsorb_reachProb_add_compl_eq_one (κ : Kernel S S) [IsMarkovKernel κ]
    (P : Finset S) (s : S) :
    (∑ R ∈ bsccsInCore κ P, reachProb (coreAbsorbKernel κ P) (R : Set S) s) +
      reachProb κ ((P : Set S)ᶜ) s = 1 := by
  classical
  let B := bsccsInCore κ P
  let T_all : Set S := ((P : Set S)ᶜ) ∪ ⋃ R ∈ B, (R : Set S)
  have hnot_cant (x : S) : x ∉ cannotReachSet κ T_all := by
    intro hx0
    have hsum := sum_bsccs_reachProb_eq_one κ x
    have hex : ∃ R' ∈ bsccs κ, 0 < reachProb κ (R' : Set S) x := by
      by_contra! hle
      have hz : ∑ R' ∈ bsccs κ, reachProb κ (R' : Set S) x = 0 :=
        Finset.sum_eq_zero fun R' hR' ↦ le_antisymm (hle R' hR') (reachProb_nonneg κ _ x)
      linarith
    obtain ⟨R', hR', hpos⟩ := hex
    have hx_not0 : x ∉ cannotReachSet κ (R' : Set S) := fun h0 ↦
      hpos.ne' ((mem_cannotReachSet_iff_reachProb_eq_zero κ (R' : Set S) x).mp h0)
    obtain ⟨t, htR', hreach⟩ :=
      not_not.mp ((mem_cannotReachSet_iff κ (R' : Set S) x).not.mp hx_not0)
    by_cases hsub : R' ⊆ P
    · exact (mem_cannotReachSet_iff κ T_all x).mp hx0
        ⟨t, Or.inr (Set.mem_biUnion ((mem_bsccsInCore_iff κ P R').mpr ⟨hR', hsub⟩) htR'), hreach⟩
    · obtain ⟨z, hzR', hzP⟩ := Finset.not_subset.mp hsub
      have htz := (((mem_bsccs_iff κ R').mp hR').posReaches htR' (Finset.mem_coe.mpr hzR')).reaches
      exact (mem_cannotReachSet_iff κ T_all x).mp hx0
        ⟨z, Or.inl (Finset.mem_coe.not.mpr hzP), hreach.trans htz⟩
  have hT_one : reachProb κ T_all = fun _ ↦ 1 := by
    symm; refine (reachProb_is_unique_fixpoint κ T_all (fun _ ↦ 1)).mp fun x ↦ ?_
    by_cases hx : x ∈ T_all
    · exact reachBellmanOp_of_mem κ T_all _ hx
    · rw [reachBellmanOp_of_notMem κ T_all _ hx (hnot_cant x), expectedStep_const κ x 1]
  let g (x : S) : ℝ :=
    (∑ R ∈ B, reachProb (coreAbsorbKernel κ P) (R : Set S) x) + reachProb κ ((P : Set S)ᶜ) x
  suffices hg : g = reachProb κ T_all from congr_fun (hg.trans hT_one) s
  refine (reachProb_is_unique_fixpoint κ T_all g).mp fun x ↦ ?_
  by_cases hx : x ∈ T_all
  · rw [reachBellmanOp_of_mem κ T_all _ hx]
    rcases hx with hx_compl | hx_B
    · have hx_notP : x ∉ P := Finset.mem_coe.not.mp hx_compl
      have h0 : ∑ R ∈ B, reachProb (coreAbsorbKernel κ P) (R : Set S) x = 0 :=
        Finset.sum_eq_zero fun R hRB ↦
          reachProb_coreAbsorbKernel_eq_zero_of_notMem κ
            ((mem_bsccsInCore_iff κ P R).mp hRB).2 hx_notP
      dsimp [g]; rw [h0, reachProb_of_mem κ hx_compl, zero_add]
    · obtain ⟨R₀, hR₀B, hxR₀⟩ := Set.mem_iUnion₂.mp hx_B
      obtain ⟨hR₀, hR₀P⟩ := (mem_bsccsInCore_iff κ P R₀).mp hR₀B
      have hc0 : reachProb κ ((P : Set S)ᶜ) x = 0 := by
        refine (mem_cannotReachSet_iff_reachProb_eq_zero κ _ x).mp
          ((mem_cannotReachSet_iff κ _ x).mpr fun ⟨t, ht_compl, hreach⟩ ↦ ht_compl ?_)
        exact Finset.mem_coe.mpr (hR₀P (Finset.mem_coe.mp
          (((mem_bsccs_iff κ R₀).mp hR₀).isClosedSet.mem_of_reaches
            (DiscreteMeasurableSpace.forall_measurableSet _) hxR₀ hreach)))
      have hsum1 : ∑ R ∈ B, reachProb (coreAbsorbKernel κ P) (R : Set S) x = 1 := by
        rw [Finset.sum_eq_single R₀ (fun R hRB hne ↦ ?_) (fun hnot ↦ absurd hR₀B hnot)]
        · exact reachProb_of_mem (coreAbsorbKernel κ P) hxR₀
        · exact reachProb_coreAbsorbKernel_eq_zero_of_mem_other_bscc κ
            ((mem_bsccsInCore_iff κ P R).mp hRB).1 hR₀ hR₀P (Ne.symm hne) (Finset.mem_coe.mp hxR₀)
      dsimp [g]; rw [hsum1, hc0, add_zero]
  · rw [reachBellmanOp_of_notMem κ T_all _ hx (hnot_cant x)]
    have hx_not_compl : x ∉ (P : Set S)ᶜ := fun h ↦ hx (Or.inl h)
    have hxP : x ∈ P := by by_contra h; exact hx_not_compl (Finset.mem_coe.not.mpr h)
    have hx_not_R (R : Finset S) (hRB : R ∈ B) : x ∉ (R : Set S) := fun h ↦
      hx (Or.inr (Set.mem_biUnion hRB h))
    have hexp_split : expectedStep κ x g =
        (∑ R ∈ B, expectedStep κ x (reachProb (coreAbsorbKernel κ P) (R : Set S))) +
          expectedStep κ x (reachProb κ ((P : Set S)ᶜ)) := by
      simp only [g, expectedStep_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hexp_split]
    dsimp [g]
    rw [← reachProb_eq_expectedStep_of_notMem κ hx_not_compl]
    congr 1
    refine Finset.sum_congr rfl fun R hRB ↦ ?_
    rw [← expectedStep_coreAbsorbKernel_of_mem κ hxP,
      ← reachProb_eq_expectedStep_of_notMem (coreAbsorbKernel κ P) (hx_not_R R hRB)]

/-- Key core lemma (`9_appendix.tex` line 218): if `P` is an `(ε / 4)`-core from `s₀`, then the
BSCCs contained in `P` have total reachability probability strictly exceeding `1 - ε / 4`. -/
theorem sum_bsccs_subset_core_reachProb (κ : Kernel S S) [IsMarkovKernel κ] {s₀ : S} {ε : ℝ}
    {P : Finset S} (hcore : IsEpsCore κ s₀ (ε / 4) P) :
    1 - ε / 4 < ∑ R ∈ bsccsInCore κ P, reachProb κ (R : Set S) s₀ := by
  have h1 := sum_coreAbsorb_reachProb_add_compl_eq_one κ P s₀
  have hle : ∑ R ∈ bsccsInCore κ P, reachProb (coreAbsorbKernel κ P) (R : Set S) s₀ ≤
      ∑ R ∈ bsccsInCore κ P, reachProb κ (R : Set S) s₀ :=
    Finset.sum_le_sum fun R hRB ↦
      reachProb_coreAbsorbKernel_le_reachProb κ ((mem_bsccsInCore_iff κ P R).mp hRB).2 s₀
  rw [isEpsCore_iff] at hcore
  linarith

end CoresAndClosedSets

/-! ### 2. Concrete Intra-BSCC Error Halving via Algorithm 1 (`approxBsccHalve`) -/

section ConcreteRefineDist
variable {S : Type*} [MeasurableSpace S] [Fintype S] [DiscreteMeasurableSpace S]

omit [Fintype S] in
theorem isBSCC_subtype_univ [Finite S] {κ : Kernel S S} [IsMarkovKernel κ] {R : Set S}
    (hR : IsBSCC κ R) :
    let hmeas := DiscreteMeasurableSpace.forall_measurableSet R
    let _ : IsMarkovKernel (κ.subtype hmeas) :=
      isMarkovKernel_subtype_of_isClosedSet hR.isClosedSet
    IsBSCC (κ.subtype hmeas) (Set.univ : Set R) := by
  let hmeas := DiscreteMeasurableSpace.forall_measurableSet R
  let _ : IsMarkovKernel (κ.subtype hmeas) :=
    isMarkovKernel_subtype_of_isClosedSet hR.isClosedSet
  rw [isBSCC_iff_communicatingClass_and_isClosedSet]
  let x₀ : R := ⟨hR.nonempty.some, hR.nonempty.some_mem⟩
  refine ⟨⟨x₀, Set.Subset.antisymm (fun y _ ↦ ?_) (Set.subset_univ _)⟩,
    by rw [Kernel.isClosedSet_def]; simp⟩
  rw [Kernel.mem_communicatingClass_iff, Kernel.communicates_subtype_iff hmeas hR.isClosedSet,
    Kernel.communicates_def]
  exact ⟨(hR.posReaches x₀.2 y.2).reaches, (hR.posReaches y.2 x₀.2).reaches⟩

/-- Concrete intra-BSCC refinement (`4_sampling.tex` line 126): applies Algorithm 1 (`approxBscc`)
on the `(1/2)`-lazy restricted BSCC chain until the maximum width over `R` is halved. -/
noncomputable def approxBsccHalve (κ : Kernel S S) [IsMarkovKernel κ] (R : Finset S)
    (lDist uDist : S → ℝ) : (S → ℝ) × (S → ℝ) := by
  classical
  by_cases hR : R ∈ bsccs κ
  · have hBSCC : IsBSCC κ (R : Set S) := (mem_bsccs_iff κ R).mp hR
    have hne : R.Nonempty := by
      obtain ⟨x, hx⟩ := hBSCC.nonempty; exact ⟨x, Finset.mem_coe.mp hx⟩
    let err : ℝ := R.sup' hne (fun s ↦ uDist s - lDist s)
    by_cases herr : 0 < err
    · let hmeas := DiscreteMeasurableSpace.forall_measurableSet (R : Set S)
      let _ : IsMarkovKernel (κ.subtype hmeas) :=
        isMarkovKernel_subtype_of_isClosedSet hBSCC.isClosedSet
      let κ_lazy := (κ.subtype hmeas).lazyKernel (1 / 2)
      let _ : IsMarkovKernel κ_lazy :=
        Kernel.isMarkovKernel_lazyKernel (by norm_num) (by norm_num)
      let _ : Nonempty (R : Set S) := hBSCC.nonempty.to_subtype
      have hAp : κ_lazy.IsAperiodic := isAperiodic_lazyKernel _ (by norm_num)
      have hBSCC_lazy : IsBSCC κ_lazy (Set.univ : Set (R : Set S)) :=
        (isBSCC_lazyKernel_iff (κ.subtype hmeas) (by norm_num) (by norm_num) Set.univ).mpr
          (isBSCC_subtype_univ hBSCC)
      let order : List (R : Set S) := R.attach.toList
      have horder : ∀ x : (R : Set S), x ∈ order := fun x ↦
        Finset.mem_toList.mpr (Finset.mem_attach R ⟨x.1, Finset.mem_coe.mp x.2⟩)
      have hex := approxBscc_eps_termination_and_precision κ_lazy hAp hBSCC_lazy
        (fun _ _ ↦ 0) true horder (half_pos herr)
      let steps := Classical.choose hex
      let res := approxBscc κ_lazy (fun _ _ ↦ 0) steps true order
      exact
        ( fun s ↦ if hs : s ∈ R then max (lDist s) (res.1 ⟨s, hs⟩) else lDist s,
          fun s ↦ if hs : s ∈ R then min (uDist s) (res.2 ⟨s, hs⟩) else uDist s )
    · exact (lDist, uDist)
  · exact (lDist, uDist)

theorem approxBsccHalve_sound_and_halves (κ : Kernel S S) [IsMarkovKernel κ]
    {R : Finset S} (hR : R ∈ bsccs κ) {lDist uDist : S → ℝ}
    (hsound : ∀ s ∈ R, 0 ≤ lDist s ∧
      lDist s ≤ bsccStationary κ ((mem_bsccs_iff κ R).mp hR) s ∧
      bsccStationary κ ((mem_bsccs_iff κ R).mp hR) s ≤ uDist s ∧ uDist s ≤ 1) :
    let res := approxBsccHalve κ R lDist uDist
    (∀ s ∈ R, lDist s ≤ res.1 s ∧
      res.1 s ≤ bsccStationary κ ((mem_bsccs_iff κ R).mp hR) s ∧
      bsccStationary κ ((mem_bsccs_iff κ R).mp hR) s ≤ res.2 s ∧
      res.2 s ≤ uDist s) ∧
    ∀ hne : R.Nonempty,
      R.sup' hne (fun s ↦ res.2 s - res.1 s) ≤
        (1 / 2) * R.sup' hne (fun s ↦ uDist s - lDist s) := by
  classical
  have hBSCC : IsBSCC κ (R : Set S) := (mem_bsccs_iff κ R).mp hR
  have hne : R.Nonempty := by
    obtain ⟨x, hx⟩ := hBSCC.nonempty; exact ⟨x, Finset.mem_coe.mp hx⟩
  let err : ℝ := R.sup' hne (fun s ↦ uDist s - lDist s)
  by_cases herr : 0 < err
  · let hmeas := DiscreteMeasurableSpace.forall_measurableSet (R : Set S)
    let _ : IsMarkovKernel (κ.subtype hmeas) :=
      isMarkovKernel_subtype_of_isClosedSet hBSCC.isClosedSet
    let κ_lazy := (κ.subtype hmeas).lazyKernel (1 / 2)
    let _ : IsMarkovKernel κ_lazy :=
      Kernel.isMarkovKernel_lazyKernel (by norm_num) (by norm_num)
    let _ : Nonempty (R : Set S) := hBSCC.nonempty.to_subtype
    have hAp : κ_lazy.IsAperiodic := isAperiodic_lazyKernel _ (by norm_num)
    have hBSCC_sub : IsBSCC (κ.subtype hmeas) (Set.univ : Set (R : Set S)) :=
      isBSCC_subtype_univ hBSCC
    have hBSCC_lazy : IsBSCC κ_lazy (Set.univ : Set (R : Set S)) :=
      (isBSCC_lazyKernel_iff (κ.subtype hmeas) (by norm_num) (by norm_num) Set.univ).mpr hBSCC_sub
    have hstat_eq (y : (R : Set S)) :
        bsccStationary κ_lazy hBSCC_lazy y = bsccStationary κ hBSCC y.1 := by
      rw [bsccStationary_lazyKernel (κ.subtype hmeas) (by norm_num) (by norm_num) hBSCC_sub,
        ← bsccStationary_eq_stationaryDist_of_mem hBSCC_sub (Set.mem_univ y),
        stationaryDist_subtype hmeas hBSCC.isClosedSet y y,
        bsccStationary_eq_stationaryDist_of_mem hBSCC y.2]
    let order : List (R : Set S) := R.attach.toList
    have horder : ∀ x : (R : Set S), x ∈ order := fun x ↦
      Finset.mem_toList.mpr (Finset.mem_attach R ⟨x.1, Finset.mem_coe.mp x.2⟩)
    have hex := approxBscc_eps_termination_and_precision κ_lazy hAp hBSCC_lazy
      (fun _ _ ↦ 0) true horder (half_pos herr)
    have hspec := (Classical.choose_spec hex).2
    have hunfold : approxBsccHalve κ R lDist uDist =
        ( fun s ↦ if hs : s ∈ R then max (lDist s)
            ((approxBscc κ_lazy (fun _ _ ↦ 0) (Classical.choose hex) true order).1 ⟨s, hs⟩)
          else lDist s,
          fun s ↦ if hs : s ∈ R then min (uDist s)
            ((approxBscc κ_lazy (fun _ _ ↦ 0) (Classical.choose hex) true order).2 ⟨s, hs⟩)
          else uDist s ) := by
      unfold approxBsccHalve
      simp only [hR, ↓reduceDIte, err, herr]
      rfl
    rw [hunfold]
    refine ⟨fun s hs ↦ ?_, fun hne' ↦ Finset.sup'_le hne' _ fun s hs ↦ ?_⟩
    · simp only [hs, ↓reduceDIte]
      have hy := hspec ⟨s, hs⟩
      rw [hstat_eq ⟨s, hs⟩] at hy
      exact ⟨le_max_left _ _, max_le (hsound s hs).2.1 hy.2.1,
        le_min (hsound s hs).2.2.1 hy.2.2.1, min_le_left _ _⟩
    · simp only [hs, ↓reduceDIte]
      have hy := (hspec ⟨s, hs⟩).2.2.2.2
      have hl : (approxBscc κ_lazy (fun _ _ ↦ 0) (Classical.choose hex) true order).1 ⟨s, hs⟩ ≤
          max (lDist s) ((approxBscc κ_lazy (fun _ _ ↦ 0) (Classical.choose hex) true order).1
            ⟨s, hs⟩) := le_max_right _ _
      have hu : min (uDist s) ((approxBscc κ_lazy (fun _ _ ↦ 0) (Classical.choose hex) true
          order).2 ⟨s, hs⟩) ≤ (approxBscc κ_lazy (fun _ _ ↦ 0) (Classical.choose hex) true
            order).2 ⟨s, hs⟩ := min_le_right _ _
      change _ ≤ (1 / 2) * err
      linarith
  · have herr_eq0 : err = 0 := le_antisymm (not_lt.mp herr)
      (by
        obtain ⟨s, hs⟩ := hne
        exact (sub_nonneg.mpr ((hsound s hs).2.1.trans (hsound s hs).2.2.1)).trans
          (Finset.le_sup' (fun x ↦ uDist x - lDist x) hs))
    have hunfold : approxBsccHalve κ R lDist uDist = (lDist, uDist) := by
      unfold approxBsccHalve; simp [hR, err, herr]
    rw [hunfold]
    refine ⟨fun s hs ↦ ⟨le_rfl, (hsound s hs).2.1, (hsound s hs).2.2.1, le_rfl⟩, fun hne' ↦ ?_⟩
    have heq : R.sup' hne' (fun s ↦ uDist s - lDist s) = err := rfl
    rw [heq, herr_eq0]; norm_num

end ConcreteRefineDist

end Papers.arxiv_2301_08137
