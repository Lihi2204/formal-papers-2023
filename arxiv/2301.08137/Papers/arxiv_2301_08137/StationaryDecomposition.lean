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

public import Papers.arxiv_2301_08137.Reachability
public import TauCeti.Probability.MarkovChain.Period
public import TauCeti.Probability.MarkovChain.Recurrence
public import PaperLib.Probability.MarkovChain.LazyKernel

import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.MarkovChain.ClosedClass
import TauCeti.Probability.MarkovChain.Occupation
import TauCeti.Probability.MarkovChain.Reachability
import TauCeti.Probability.MarkovChain.Visits
import PaperLib.Probability.MarkovChain.Unichain

/-!
# BSCCs, Stationary Distribution Decomposition, and Lazy Transformation

This module formalizes strongly connected components, bottom strongly connected components (BSCCs),
almost-sure BSCC absorption, the Cesàro stationary distribution, its convex decomposition across
BSCCs, and the aperiodic lazy-chain transformation from Section 2 (`2_preliminaries.tex`,
lines 92–187) and Appendix A.1 (`9_appendix.tex`, lines 1–43) of Tobias Meggendorfer, *Correct
Approximation of Stationary Distributions* (`arXiv:2301.08137v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_08137.PosReaches`, `IsStronglyConnectedSet`, `IsSCC`, `IsBSCC`, `bsccs`:
  strongly connected components and bottom strongly connected components.
* `Papers.arxiv_2301_08137.mc_bscc_eventually_forever`, `mc_bscc_reach_singleton_eq_one`,
  `sum_bsccs_reachProb_eq_one`: almost-sure BSCC absorption and intra-BSCC recurrence.
* `Papers.arxiv_2301_08137.stationaryDist`, `bsccStationary`, `stationaryDist_eq_sum_bsccs`:
  Cesàro stationary distribution, unique BSCC stationary distribution, and BSCC decomposition.
* `Papers.arxiv_2301_08137.stationaryDist_lazyKernel`, `tendsto_stepProb_lazyKernel_bscc`:
  invariance of BSCCs, reachability, and stationary distributions under the lazy transformation.

## Source correspondence

* `2_preliminaries.tex` lines 92–187 (`stm:mc_bscc_properties`, `def:stationary`,
  `eq:steady_state_decomposition`).
* `9_appendix.tex` lines 1–43 (`app:periodic`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_08137

open MeasureTheory ProbabilityTheory Filter Set Topology Matrix
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 4. Strongly Connected Components, BSCCs, and Absorption (Lemma 1) -/

section BSCC
variable {S : Type*} [MeasurableSpace S]

/-- Non-empty finite-path reachability (`n > 0` transitions) under `κ`. -/
def PosReaches (κ : Kernel S S) (s s' : S) : Prop := ∃ n : ℕ, 0 < n ∧ 0 < (κ ^ n) s {s'}
theorem posReaches_def (κ : Kernel S S) (s s' : S) :
    PosReaches κ s s' = ∃ n : ℕ, 0 < n ∧ 0 < (κ ^ n) s {s'} := by rfl
@[simp, grind =] theorem posReaches_iff (κ : Kernel S S) (s s' : S) :
    PosReaches κ s s' ↔ ∃ n : ℕ, 0 < n ∧ 0 < (κ ^ n) s {s'} := by rfl
theorem PosReaches.reaches {κ : Kernel S S} {s s' : S} (h : PosReaches κ s s') :
    κ.Reaches s s' := let ⟨n, _, hn⟩ := h; (Kernel.reaches_def s s').mpr ⟨n, hn⟩

theorem PosReaches.trans [Countable S] [DiscreteMeasurableSpace S] {κ : Kernel S S} {x y z : S}
    (hxy : PosReaches κ x y) (hyz : PosReaches κ y z) : PosReaches κ x z := by
  obtain ⟨⟨m, hm0, hm⟩, ⟨n, hn0, hn⟩⟩ := hxy, hyz
  refine ⟨m + n, Nat.add_pos_left hm0 n, ?_⟩; rw [Kernel.pow_add_apply_singleton]
  exact lt_of_lt_of_le (ENNReal.mul_pos hm.ne' hn.ne')
    (le_tsum (fun c ↦ (κ ^ m) x {c} * (κ ^ n) c {z}) y)

/-- A non-empty set `C` is strongly connected if every pair in `C` is connected by a non-empty
finite path. -/
def IsStronglyConnectedSet (κ : Kernel S S) (C : Set S) : Prop :=
  C.Nonempty ∧ ∀ s ∈ C, ∀ s' ∈ C, PosReaches κ s s'
theorem isStronglyConnectedSet_def (κ : Kernel S S) (C : Set S) :
    IsStronglyConnectedSet κ C = (C.Nonempty ∧ ∀ s ∈ C, ∀ s' ∈ C, PosReaches κ s s') := by rfl
@[simp, grind =] theorem isStronglyConnectedSet_iff (κ : Kernel S S) (C : Set S) :
    IsStronglyConnectedSet κ C ↔ C.Nonempty ∧ ∀ s ∈ C, ∀ s' ∈ C, PosReaches κ s s' := by rfl

/-- Inclusion-maximal strongly connected component (SCC). -/
def IsSCC (κ : Kernel S S) (C : Set S) : Prop :=
  IsStronglyConnectedSet κ C ∧ ∀ C', IsStronglyConnectedSet κ C' → C ⊆ C' → C' = C
theorem isSCC_def (κ : Kernel S S) (C : Set S) : IsSCC κ C =
    (IsStronglyConnectedSet κ C ∧ ∀ C', IsStronglyConnectedSet κ C' → C ⊆ C' → C' = C) := by rfl
@[simp, grind =] theorem isSCC_iff (κ : Kernel S S) (C : Set S) : IsSCC κ C ↔
    IsStronglyConnectedSet κ C ∧ ∀ C', IsStronglyConnectedSet κ C' → C ⊆ C' → C' = C := by rfl

/-- Bottom strongly connected component (BSCC): a closed SCC. -/
def IsBSCC (κ : Kernel S S) (R : Set S) : Prop := IsSCC κ R ∧ κ.IsClosedSet R
theorem isBSCC_def (κ : Kernel S S) (R : Set S) :
    IsBSCC κ R = (IsSCC κ R ∧ κ.IsClosedSet R) := by rfl
@[simp, grind =] theorem isBSCC_iff (κ : Kernel S S) (R : Set S) :
    IsBSCC κ R ↔ IsSCC κ R ∧ κ.IsClosedSet R := by rfl
theorem IsBSCC.nonempty {κ : Kernel S S} {R : Set S} (hR : IsBSCC κ R) : R.Nonempty := hR.1.1.1

private theorem posReaches_of_reaches_of_ne [DiscreteMeasurableSpace S] {κ : Kernel S S} {x y : S}
    (hreach : κ.Reaches x y) (hne : x ≠ y) : PosReaches κ x y := by
  obtain ⟨n, hn⟩ := (Kernel.reaches_def x y).mp hreach
  refine ⟨n, Nat.pos_of_ne_zero fun hn0 ↦ ?_, hn⟩
  rw [hn0, pow_zero, Kernel.one_def, Kernel.id_apply,
    Measure.dirac_apply' x (measurableSet_singleton y),
    Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne)] at hn
  exact lt_irrefl 0 hn

theorem isBSCC_iff_communicatingClass_and_isClosedSet [Countable S] [DiscreteMeasurableSpace S]
    {κ : Kernel S S} [IsMarkovKernel κ] {R : Set S} :
    IsBSCC κ R ↔ (∃ x : S, R = κ.communicatingClass x) ∧ κ.IsClosedSet R := by
  constructor
  · rintro ⟨⟨⟨⟨x, hx⟩, hpos⟩, _⟩, hclosed⟩
    refine ⟨⟨x, Set.Subset.antisymm (fun y hy ↦ ?_) (fun y hy ↦ ?_)⟩, hclosed⟩
    · exact (Kernel.mem_communicatingClass_iff x y).mpr
        ((Kernel.communicates_def x y).mpr ⟨(hpos x hx y hy).reaches, (hpos y hy x hx).reaches⟩)
    · exact hclosed.mem_of_reaches (DiscreteMeasurableSpace.forall_measurableSet R) hx
        ((Kernel.communicates_def x y).mp ((Kernel.mem_communicatingClass_iff x y).mp hy)).1
  · rintro ⟨⟨x, rfl⟩, hclosed⟩
    refine ⟨⟨⟨⟨x, (Kernel.mem_communicatingClass_iff x x).mpr (Kernel.Communicates.refl x)⟩, ?_⟩,
      fun C' hC' hsub ↦ Set.Subset.antisymm (fun z hz ↦ ?_) hsub⟩, hclosed⟩
    · intro s hs s' hs'
      have hcomm := ((Kernel.mem_communicatingClass_iff x s).mp hs).symm.trans
        ((Kernel.mem_communicatingClass_iff x s').mp hs')
      by_cases hne : s ≠ s'
      · exact posReaches_of_reaches_of_ne ((Kernel.communicates_def s s').mp hcomm).1 hne
      · push Not at hne; subst hne
        by_cases hex : ∃ y ∈ κ.communicatingClass x, s ≠ y
        · obtain ⟨y, hy, hsy⟩ := hex
          have hcy := (Kernel.communicates_def s y).mp
            (((Kernel.mem_communicatingClass_iff x s).mp hs).symm.trans
              ((Kernel.mem_communicatingClass_iff x y).mp hy))
          exact (posReaches_of_reaches_of_ne hcy.1 hsy).trans
            (posReaches_of_reaches_of_ne hcy.2 hsy.symm)
        · push Not at hex
          have hsing : κ.communicatingClass x = {s} :=
            Set.Subset.antisymm (fun y hy ↦ (hex y hy).symm) (Set.singleton_subset_iff.mpr hs)
          have h1 : κ s {s} = 1 := hsing ▸ (Kernel.isClosedSet_iff_forall_apply_eq_one
            (DiscreteMeasurableSpace.forall_measurableSet _)).mp hclosed s hs
          exact ⟨1, Nat.one_pos, by rw [pow_one, h1]; exact zero_lt_one⟩
    · have hxC' := hsub ((Kernel.mem_communicatingClass_iff x x).mpr (Kernel.Communicates.refl x))
      exact (Kernel.mem_communicatingClass_iff x z).mpr ((Kernel.communicates_def x z).mpr
        ⟨(hC'.2 x hxC' z hz).reaches, (hC'.2 z hz x hxC').reaches⟩)

theorem IsBSCC.eq_of_not_disjoint [Countable S] [DiscreteMeasurableSpace S]
    {κ : Kernel S S} [IsMarkovKernel κ] {R₁ R₂ : Set S}
    (hR₁ : IsBSCC κ R₁) (hR₂ : IsBSCC κ R₂) (hnd : ¬ Disjoint R₁ R₂) : R₁ = R₂ := by
  obtain ⟨z, hz₁, hz₂⟩ := Set.not_disjoint_iff.mp hnd
  obtain ⟨⟨x₁, rfl⟩, _⟩ := isBSCC_iff_communicatingClass_and_isClosedSet.mp hR₁
  obtain ⟨⟨x₂, rfl⟩, _⟩ := isBSCC_iff_communicatingClass_and_isClosedSet.mp hR₂
  ext w; simp only [Kernel.mem_communicatingClass_iff] at hz₁ hz₂ ⊢
  exact ⟨fun hw ↦ hz₂.trans (hz₁.symm.trans hw), fun hw ↦ hz₁.trans (hz₂.symm.trans hw)⟩

theorem reachProb_bscc_eq_one_of_mem [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {R : Set S} (_hR : IsBSCC κ R) {s : S} (hs : s ∈ R) :
    reachProb κ R s = 1 := reachProb_of_mem κ hs

theorem reachProb_bscc_eq_zero_of_mem_other [Countable S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {R₁ R₂ : Set S}
    (hR₁ : IsBSCC κ R₁) (hR₂ : IsBSCC κ R₂) (hne : R₁ ≠ R₂) {s : S} (hs : s ∈ R₁) :
    reachProb κ R₂ s = 0 := by
  refine (mem_cannotReachSet_iff_reachProb_eq_zero κ R₂ s).mp
    ((mem_cannotReachSet_iff κ R₂ s).mpr fun ⟨t, ht₂, hreach⟩ ↦ hne ?_)
  exact hR₁.eq_of_not_disjoint hR₂ (Set.not_disjoint_iff.mpr
    ⟨t, hR₁.2.mem_of_reaches (DiscreteMeasurableSpace.forall_measurableSet R₁) hs hreach, ht₂⟩)

/-- Finite collection $\mathrm{BSCC}(\mathsf{M})$ of bottom strongly connected components. -/
noncomputable def bsccs [Fintype S] (κ : Kernel S S) : Finset (Finset S) := by
  classical exact Finset.univ.filter fun R : Finset S ↦ IsBSCC κ (R : Set S)
theorem bsccs_def [Fintype S] (κ : Kernel S S)
    [DecidablePred fun R : Finset S ↦ IsBSCC κ (R : Set S)] :
    bsccs κ = Finset.univ.filter (fun R : Finset S ↦ IsBSCC κ (R : Set S)) := by
  unfold bsccs; congr
@[simp, grind =] theorem mem_bsccs_iff [Fintype S] (κ : Kernel S S) (R : Finset S) :
    R ∈ bsccs κ ↔ IsBSCC κ (R : Set S) := by classical rw [bsccs_def, Finset.mem_filter]; simp

theorem bsccs_pairwiseDisjoint [Fintype S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] :
    (bsccs κ : Set (Finset S)).PairwiseDisjoint (fun R : Finset S ↦ (R : Set S)) :=
  fun R₁ hR₁ R₂ hR₂ hne ↦ by_contra fun hnd ↦ hne (Finset.coe_inj.mp
    (((mem_bsccs_iff κ R₁).mp hR₁).eq_of_not_disjoint ((mem_bsccs_iff κ R₂).mp hR₂) hnd))

/-- **Lemma 1(i)** (`stm:mc_bscc_properties`): Almost surely, every infinite path eventually
forever remains in a single BSCC. -/
theorem mc_bscc_eventually_forever [Fintype S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (s : S) :
    markovChainLaw (Measure.dirac s) κ
      {ω : ℕ → S | ∃ R ∈ bsccs κ, ∃ n₀ : ℕ, ∀ n > n₀, ω n ∈ R} = 1 := by
  classical
  have hmeas : MeasurableSet {ω : ℕ → S | ∃ R ∈ bsccs κ, ∃ n₀ : ℕ, ∀ n > n₀, ω n ∈ R} := by
    have heq : {ω : ℕ → S | ∃ R ∈ bsccs κ, ∃ n₀ : ℕ, ∀ n > n₀, ω n ∈ R} =
        ⋃ R ∈ bsccs κ, ⋃ n₀ : ℕ, ⋂ n : ℕ, ⋂ (_ : n > n₀), {ω : ℕ → S | ω n ∈ (R : Set S)} := by
      ext ω; simp
    rw [heq]
    exact MeasurableSet.biUnion (Finset.countable_toSet _) fun R _ ↦
      MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
        (DiscreteMeasurableSpace.forall_measurableSet (R : Set S)).preimage
          (measurable_pi_apply n)
  refine (prob_compl_eq_zero_iff hmeas).mp (measure_eq_zero_iff_ae_notMem.mpr ?_)
  filter_upwards [κ.ae_exists_forall_mem_isClosedSet_communicatingClass (Measure.dirac s)]
    with ω ⟨n₀, hclosed, hstay⟩ hnot
  let R : Finset S := (κ.communicatingClass (ω n₀)).toFinset
  have hR_coe : (R : Set S) = κ.communicatingClass (ω n₀) := Set.coe_toFinset _
  exact hnot ⟨R, (mem_bsccs_iff κ R).mpr
    (isBSCC_iff_communicatingClass_and_isClosedSet.mpr ⟨⟨ω n₀, hR_coe⟩, hR_coe ▸ hclosed⟩),
    n₀, fun n hn ↦ Set.mem_toFinset.mpr (hstay n hn.le)⟩

theorem IsBSCC.isRecurrent [Finite S] [DiscreteMeasurableSpace S]
    {κ : Kernel S S} [IsMarkovKernel κ] {R : Set S} (hR : IsBSCC κ R) {s : S} (hs : s ∈ R) :
    κ.IsRecurrent s := by
  obtain ⟨⟨x, rfl⟩, hclosed⟩ := isBSCC_iff_communicatingClass_and_isClosedSet.mp hR
  let hmeas := κ.measurableSet_communicatingClass x
  let _ : IsMarkovKernel (κ.subtype hmeas) := isMarkovKernel_subtype_of_isClosedSet hclosed
  have _ : Kernel.IsIrreducible Measure.count (κ.subtype hmeas) :=
    κ.isIrreducible_subtype_communicatingClass x
  exact (κ.isRecurrent_subtype_iff hmeas ⟨s, hs⟩).mp
    (Kernel.isRecurrent_of_finite (κ := κ.subtype hmeas) ⟨s, hs⟩)

/-- **Lemma 1(ii)** (`stm:mc_bscc_properties`): Inside any BSCC `R`, starting from `s ∈ R`, every
state `s' ∈ R` is reached with probability `1`. -/
theorem mc_bscc_reach_singleton_eq_one [Finite S] [DiscreteMeasurableSpace S]
    {κ : Kernel S S} [IsMarkovKernel κ] {R : Set S}
    (hR : IsBSCC κ R) {s s' : S} (hs : s ∈ R) (hs' : s' ∈ R) :
    markovChainLaw (Measure.dirac s) κ (eventualReachSet {s'}) = 1 := by
  rw [← setOf_hittingAfter_zero_ne_top_eq_eventualReachSet]
  refine (prob_compl_eq_zero_iff (setOf_hittingAfter_zero_ne_top_eq_eventualReachSet {s'} ▸
    measurableSet_eventualReachSet {s'})).mp (measure_eq_zero_iff_ae_notMem.mpr ?_)
  filter_upwards [(hR.isRecurrent hs').ae_hittingAfter_ne_top_of_reaches
    (hR.1.1.2 s' hs' s hs).reaches] with ω hω hnot
  exact hnot hω

theorem reachProb_singleton_of_mem_bscc [Finite S] [DiscreteMeasurableSpace S]
    {κ : Kernel S S} [IsMarkovKernel κ] {R : Set S}
    (hR : IsBSCC κ R) {s s' : S} (hs : s ∈ R) (hs' : s' ∈ R) : reachProb κ {s'} s = 1 := by
  rw [reachProb_eq_markovChainLaw, Measure.real_def, mc_bscc_reach_singleton_eq_one hR hs hs',
    ENNReal.toReal_one]

/-- Inside a BSCC `R`, starting from `s ∈ R`, every state `s' ∈ R` is visited infinitely often
with probability `1`. -/
theorem mc_bscc_infinite_visits [Finite S] [DiscreteMeasurableSpace S]
    {κ : Kernel S S} [IsMarkovKernel κ] {R : Set S}
    (hR : IsBSCC κ R) {s s' : S} (hs : s ∈ R) (hs' : s' ∈ R) :
    markovChainLaw (Measure.dirac s) κ {ω : ℕ → S | {n : ℕ | ω n = s'}.Infinite} = 1 := by
  have hmeas : MeasurableSet {ω : ℕ → S | {n : ℕ | ω n = s'}.Infinite} := by
    have heq : {ω : ℕ → S | {n : ℕ | ω n = s'}.Infinite} =
        ⋂ m : ℕ, ⋃ n : ℕ, ⋃ (_ : m ≤ n), {ω : ℕ → S | ω n = s'} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, exists_prop]
      exact ⟨fun hinf m ↦ let ⟨n, hn, hmn⟩ := hinf.exists_gt m; ⟨n, hmn.le, hn⟩,
        fun h hfin ↦ by
          classical
          let B := hfin.toFinset
          by_cases hB : B.Nonempty
          · obtain ⟨n, hmn, hn⟩ := h (B.max' hB + 1)
            exact absurd (B.le_max' n (hfin.mem_toFinset.mpr hn)) (by omega)
          · obtain ⟨n, _, hn⟩ := h 0; exact hB ⟨n, hfin.mem_toFinset.mpr hn⟩⟩
    rw [heq]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun n ↦
      MeasurableSet.iUnion fun _ ↦ (measurableSet_singleton s').preimage (measurable_pi_apply n)
  refine (prob_compl_eq_zero_iff hmeas).mp (measure_eq_zero_iff_ae_notMem.mpr ?_)
  have hrec := Kernel.isRecurrent_iff.mp (hR.isRecurrent hs')
  filter_upwards [Measure.ae_infinite_setOf_eq_of_hittingAfter_ne_top (Measure.dirac s) κ hrec,
    (hR.isRecurrent hs').ae_hittingAfter_ne_top_of_reaches (hR.1.1.2 s' hs' s hs).reaches]
    with ω hinf hω hnot
  exact hnot (hinf hω)

theorem sum_bsccs_reachProb_eq_one [Fintype S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (s : S) :
    ∑ R ∈ bsccs κ, reachProb κ (R : Set S) s = 1 := by
  classical
  let μ := markovChainLaw (Measure.dirac s) κ
  let B : Finset (Set S) := (bsccs κ).image fun R : Finset S ↦ (R : Set S)
  have haedisj : (B : Set (Set S)).Pairwise (Function.onFun (AEDisjoint μ) eventualReachSet) := by
    intro A₁ hA₁ A₂ hA₂ hne
    obtain ⟨⟨R₁, hR₁, rfl⟩, ⟨R₂, hR₂, rfl⟩⟩ := Finset.mem_image.mp hA₁, Finset.mem_image.mp hA₂
    refine measure_eq_zero_iff_ae_notMem.mpr ?_
    filter_upwards [κ.ae_forall_reaches (Measure.dirac s)] with ω hreach ⟨h₁, h₂⟩
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ :=
      (mem_eventualReachSet_iff _ ω).mp h₁, (mem_eventualReachSet_iff _ ω).mp h₂
    have hdisj := bsccs_pairwiseDisjoint κ hR₁ hR₂
      (fun h ↦ hne (congr_arg (fun R : Finset S ↦ (R : Set S)) h))
    rcases le_total m n with hmn | hnm
    · exact Set.disjoint_left.mp hdisj (((mem_bsccs_iff κ R₁).mp hR₁).2.mem_of_reaches
        (DiscreteMeasurableSpace.forall_measurableSet _) hm (hreach m n hmn)) hn
    · exact Set.disjoint_left.mp hdisj hm (((mem_bsccs_iff κ R₂).mp hR₂).2.mem_of_reaches
        (DiscreteMeasurableSpace.forall_measurableSet _) hn (hreach n m hnm))
  have hunion : μ (⋃ A ∈ B, eventualReachSet A) = 1 := by
    refine le_antisymm prob_le_one ?_; rw [← mc_bscc_eventually_forever κ s]
    exact measure_mono fun ω ⟨R, hR, n₀, hstay⟩ ↦ Set.mem_biUnion (Finset.mem_image_of_mem _ hR)
      ((mem_eventualReachSet_iff _ ω).mpr ⟨n₀ + 1, hstay (n₀ + 1) (Nat.lt_succ_self n₀)⟩)
  have hsum_ennreal : ∑ R ∈ bsccs κ, μ (eventualReachSet (R : Set S)) = 1 := by
    rw [← Finset.sum_image (f := fun A : Set S ↦ μ (eventualReachSet A))
      (fun _ _ _ _ h ↦ Finset.coe_inj.mp h),
      ← measure_biUnion_finset₀ haedisj
        (fun A _ ↦ (measurableSet_eventualReachSet A).nullMeasurableSet), hunion]
  have htoReal := congr_arg ENNReal.toReal hsum_ennreal
  rw [ENNReal.toReal_sum (fun R _ ↦ measure_ne_top μ _), ENNReal.toReal_one] at htoReal
  refine (Finset.sum_congr rfl fun R _ ↦ ?_).trans htoReal
  rw [reachProb_eq_markovChainLaw, Measure.real_def]

end BSCC

/-! ### 5. Stationary Distribution and BSCC Decomposition -/

section Stationary
variable {S : Type*} [MeasurableSpace S]

/-- Stationary distribution $\pi^\infty_{\mathsf{M}, s_0}(s) = \lim_{n \to \infty}
\frac{1}{n} \sum_{i=1}^n \pi^i_{\mathsf{M}, s_0}(s)$ (`def:stationary`). -/
noncomputable def stationaryDist (κ : Kernel S S) (s₀ : S) (s : S) : ℝ :=
  limUnder atTop (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, stepProb κ s₀ (i + 1) s)
theorem stationaryDist_def (κ : Kernel S S) : stationaryDist κ = fun s₀ s ↦
    limUnder atTop (fun n : ℕ ↦
      (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, stepProb κ s₀ (i + 1) s) := by rfl
theorem stationaryDist_apply (κ : Kernel S S) (s₀ : S) (s : S) : stationaryDist κ s₀ s =
    limUnder atTop (fun n : ℕ ↦
      (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, stepProb κ s₀ (i + 1) s) := by rfl

private theorem tendsto_cesaro_stepProb_succ_aux [Countable S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (s₀ s : S) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, stepProb κ s₀ (i + 1) s)
      atTop (𝓝 (reachProb κ {s} s₀ * (κ.meanReturnTime s)⁻¹.toReal)) := by
  have hocc := Measure.tendsto_integral_visitCount_div_markovChainLaw (Measure.dirac s₀) κ s
  have hlim_eq : (markovChainLaw (Measure.dirac s₀) κ).real
      {x | hittingAfter (fun n x ↦ x n) {s} 0 x ≠ ⊤} = reachProb κ {s} s₀ := by
    rw [reachProb_def, Kernel.entranceProb_def, Measure.real_def]
  rw [hlim_eq] at hocc
  refine hocc.congr fun n ↦ ?_
  rw [integral_div, Kernel.integral_visitCount_succ_markovChainLaw_dirac, div_eq_inv_mul, one_div]
  simp_rw [stepProb_apply]

theorem stationaryDist_eq_reachProb_mul_inv_meanReturnTime [Countable S]
    [DiscreteMeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ] (s₀ s : S) :
    stationaryDist κ s₀ s = reachProb κ {s} s₀ * (κ.meanReturnTime s)⁻¹.toReal :=
  (tendsto_cesaro_stepProb_succ_aux κ s₀ s).limUnder_eq

theorem tendsto_cesaro_stepProb_succ_stationaryDist [Countable S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (s₀ s : S) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, stepProb κ s₀ (i + 1) s)
      atTop (𝓝 (stationaryDist κ s₀ s)) := by
  rw [stationaryDist_eq_reachProb_mul_inv_meanReturnTime]
  exact tendsto_cesaro_stepProb_succ_aux κ s₀ s

theorem tendsto_cesaro_stepProb_stationaryDist [Countable S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (s₀ s : S) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, stepProb κ s₀ i s)
      atTop (𝓝 (stationaryDist κ s₀ s)) := by
  have hdiff : Tendsto (fun n : ℕ ↦
      (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, stepProb κ s₀ (i + 1) s -
        (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, stepProb κ s₀ i s) atTop (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (tendsto_const_div_atTop_nhds_zero_nat 1))
    rw [sub_zero, Real.norm_eq_abs]
    by_cases hn : n = 0
    · simp [hn]
    · have htel : (∑ i ∈ Finset.range n, stepProb κ s₀ (i + 1) s) -
          ∑ i ∈ Finset.range n, stepProb κ s₀ i s = stepProb κ s₀ n s - stepProb κ s₀ 0 s := by
        linarith [Finset.sum_range_succ (fun i ↦ stepProb κ s₀ i s) n,
          Finset.sum_range_succ' (fun i ↦ stepProb κ s₀ i s) n]
      rw [← mul_sub, htel, abs_mul, abs_of_nonneg (by positivity), one_div_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      have h0 : 0 ≤ stepProb κ s₀ 0 s ∧ stepProb κ s₀ 0 s ≤ 1 := by
        rw [stepProb_apply, ← transProb_apply]
        exact ⟨transProb_nonneg (κ ^ 0) s₀ s, transProb_le_one (κ ^ 0) s₀ s⟩
      have h1 : 0 ≤ stepProb κ s₀ n s ∧ stepProb κ s₀ n s ≤ 1 := by
        rw [stepProb_apply, ← transProb_apply]
        exact ⟨transProb_nonneg (κ ^ n) s₀ s, transProb_le_one (κ ^ n) s₀ s⟩
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  simpa using (tendsto_cesaro_stepProb_succ_stationaryDist κ s₀ s).sub hdiff

theorem stationaryDist_nonneg [Countable S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (s₀ s : S) : 0 ≤ stationaryDist κ s₀ s := by
  rw [stationaryDist_eq_reachProb_mul_inv_meanReturnTime]
  exact mul_nonneg (reachProb_nonneg κ {s} s₀) ENNReal.toReal_nonneg

theorem isProbDist_stationaryDist [Fintype S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (s₀ : S) : IsProbDist (stationaryDist κ s₀) := by
  refine ⟨stationaryDist_nonneg κ s₀, ?_⟩
  have hsum := tendsto_finsetSum Finset.univ fun s _ ↦
    tendsto_cesaro_stepProb_succ_stationaryDist κ s₀ s
  have hev : (fun n : ℕ ↦
      ∑ s : S, (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, stepProb κ s₀ (i + 1) s) =ᶠ[atTop]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [(isProbDist_stepProb κ s₀ _).sum_eq_one, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, one_div, inv_mul_cancel₀ hpos]
  exact tendsto_nhds_unique hsum (tendsto_const_nhds.congr' hev.symm)

theorem isStationaryMeasure_stationaryDist [Fintype S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (s₀ : S) :
    IsStationaryMeasure (transMatrix κ) (stationaryDist κ s₀) := by
  rw [isStationaryMeasure_iff]; ext s
  let c₀ (n : ℕ) (x : S) : ℝ := (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, stepProb κ s₀ i x
  let c₁ (n : ℕ) (x : S) : ℝ := (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, stepProb κ s₀ (i + 1) x
  have hstep (n : ℕ) : (c₀ n ᵥ* transMatrix κ) s = c₁ n s := by
    simp only [c₀, c₁, vecMul, dotProduct, stepProb_succ_eq_vecMul, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  have hLHS : Tendsto (fun n : ℕ ↦ (c₀ n ᵥ* transMatrix κ) s)
      atTop (𝓝 ((stationaryDist κ s₀ ᵥ* transMatrix κ) s)) := by
    simp only [vecMul, dotProduct]
    exact tendsto_finsetSum Finset.univ fun x _ ↦
      (tendsto_cesaro_stepProb_stationaryDist κ s₀ x).mul tendsto_const_nhds
  rw [funext hstep] at hLHS
  exact tendsto_nhds_unique hLHS (tendsto_cesaro_stepProb_succ_stationaryDist κ s₀ s)

theorem stationaryDist_eq_zero_of_notMem_bsccs [Countable S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (s₀ : S) {s : S}
    (hs : ¬ ∃ R : Set S, IsBSCC κ R ∧ s ∈ R) : stationaryDist κ s₀ s = 0 := by
  have hnot_rec : ¬ κ.IsRecurrent s := fun hrec ↦
    hs ⟨κ.communicatingClass s, isBSCC_iff_communicatingClass_and_isClosedSet.mpr
      ⟨⟨s, rfl⟩, hrec.isClosedSet_communicatingClass⟩,
      (Kernel.mem_communicatingClass_iff s s).mpr (Kernel.Communicates.refl s)⟩
  rw [stationaryDist_eq_reachProb_mul_inv_meanReturnTime,
    (Kernel.isTransient_iff.mpr hnot_rec).meanReturnTime_eq_top, ENNReal.inv_top,
    ENNReal.toReal_zero, mul_zero]

theorem stationaryDist_eq_zero_of_forall_bsccs_notMem [Fintype S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (s₀ : S) {s : S} (hs : ∀ R ∈ bsccs κ, s ∉ R) :
    stationaryDist κ s₀ s = 0 := by
  classical
  exact stationaryDist_eq_zero_of_notMem_bsccs κ s₀ fun ⟨R, hR, hsR⟩ ↦
    hs R.toFinset ((mem_bsccs_iff κ R.toFinset).mpr (by simpa using hR))
      (Set.mem_toFinset.mpr hsR)

theorem stationaryDist_eq_of_mem_bscc [Finite S] [DiscreteMeasurableSpace S]
    {κ : Kernel S S} [IsMarkovKernel κ] {R : Set S}
    (hR : IsBSCC κ R) {s₁ s₂ : S} (hs₁ : s₁ ∈ R) (hs₂ : s₂ ∈ R) :
    stationaryDist κ s₁ = stationaryDist κ s₂ := by
  ext s
  rw [stationaryDist_eq_reachProb_mul_inv_meanReturnTime,
    stationaryDist_eq_reachProb_mul_inv_meanReturnTime]
  by_cases hs : s ∈ R
  · rw [reachProb_singleton_of_mem_bscc hR hs₁ hs, reachProb_singleton_of_mem_bscc hR hs₂ hs]
  · have h0 (x : S) (hx : x ∈ R) : reachProb κ {s} x = 0 :=
      (mem_cannotReachSet_iff_reachProb_eq_zero κ {s} x).mp
        ((mem_cannotReachSet_iff κ {s} x).mpr fun ⟨_, hts, hreach⟩ ↦
          hs (Set.mem_singleton_iff.mp hts ▸
            hR.2.mem_of_reaches (DiscreteMeasurableSpace.forall_measurableSet R) hx hreach))
    rw [h0 s₁ hs₁, h0 s₂ hs₂]

/-- Unique stationary distribution $\pi^\infty_R$ associated with a BSCC `R`. -/
noncomputable def bsccStationary (κ : Kernel S S) {R : Set S} (hR : IsBSCC κ R) : S → ℝ :=
  stationaryDist κ hR.nonempty.some
theorem bsccStationary_def (κ : Kernel S S) {R : Set S} (hR : IsBSCC κ R) :
    bsccStationary κ hR = stationaryDist κ hR.nonempty.some := by rfl
theorem bsccStationary_eq_stationaryDist_of_mem [Finite S] [DiscreteMeasurableSpace S]
    {κ : Kernel S S} [IsMarkovKernel κ] {R : Set S} (hR : IsBSCC κ R) {s₀ : S} (hs : s₀ ∈ R) :
    stationaryDist κ s₀ = bsccStationary κ hR :=
  stationaryDist_eq_of_mem_bscc hR hs hR.nonempty.some_mem
theorem isProbDist_bsccStationary [Fintype S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {R : Set S} (hR : IsBSCC κ R) :
    IsProbDist (bsccStationary κ hR) := isProbDist_stationaryDist κ hR.nonempty.some
theorem isStationaryMeasure_bsccStationary [Fintype S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {R : Set S} (hR : IsBSCC κ R) :
    IsStationaryMeasure (transMatrix κ) (bsccStationary κ hR) :=
  isStationaryMeasure_stationaryDist κ hR.nonempty.some

theorem bsccStationary_eq_zero_of_notMem [Countable S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {R : Set S} (hR : IsBSCC κ R) {s : S} (hs : s ∉ R) :
    bsccStationary κ hR s = 0 := by
  rw [bsccStationary_def, stationaryDist_eq_reachProb_mul_inv_meanReturnTime]
  have h0 : reachProb κ {s} hR.nonempty.some = 0 :=
    (mem_cannotReachSet_iff_reachProb_eq_zero κ {s} _).mp
      ((mem_cannotReachSet_iff κ {s} _).mpr fun ⟨_, hts, hreach⟩ ↦
        hs (Set.mem_singleton_iff.mp hts ▸ hR.2.mem_of_reaches
          (DiscreteMeasurableSpace.forall_measurableSet R) hR.nonempty.some_mem hreach))
  rw [h0, zero_mul]

private theorem isUnichain_subtype_of_isBSCC [Countable S] [DiscreteMeasurableSpace S]
    {κ : Kernel S S} [IsMarkovKernel κ] {R : Set S} (hR : IsBSCC κ R) :
    (κ.subtype (DiscreteMeasurableSpace.forall_measurableSet R)).IsUnichain := by
  let hmeas := DiscreteMeasurableSpace.forall_measurableSet R
  have _ : Nonempty R := hR.nonempty.to_subtype
  obtain ⟨⟨x, hRx⟩, hclosed⟩ := isBSCC_iff_communicatingClass_and_isClosedSet.mp hR
  have _ : Kernel.IsIrreducible Measure.count (κ.subtype hmeas) := by
    rw [Kernel.isIrreducible_subtype_iff hmeas hclosed]; intro a ha b hb
    exact ((Kernel.mem_communicatingClass_iff x a).mp (hRx ▸ ha)).symm.trans
      ((Kernel.mem_communicatingClass_iff x b).mp (hRx ▸ hb))
  exact Kernel.isUnichain_of_isIrreducible (κ.subtype hmeas)

theorem stationaryDist_subtype {κ : Kernel S S} {R : Set S}
    (hR_meas : MeasurableSet R) (hR : κ.IsClosedSet R) (x y : R) :
    stationaryDist (κ.subtype hR_meas) x y = stationaryDist κ x.1 y.1 := by
  simp only [stationaryDist_apply, stepProb_apply, Measure.real_def]
  congr 1; ext n; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Kernel.subtype_pow_apply κ hR_meas hR (i + 1) x {y}, Set.image_singleton]

private theorem bsccStationary_eq_unichain_stationary [Finite S] [DiscreteMeasurableSpace S]
    {κ : Kernel S S} [IsMarkovKernel κ] {R : Set S} (hR : IsBSCC κ R) {s : S} (hs : s ∈ R) :
    let _ : IsMarkovKernel (κ.subtype (DiscreteMeasurableSpace.forall_measurableSet R)) :=
      isMarkovKernel_subtype_of_isClosedSet hR.2
    bsccStationary κ hR s = (isUnichain_subtype_of_isBSCC hR).stationary.real {⟨s, hs⟩} := by
  let hmeas := DiscreteMeasurableSpace.forall_measurableSet R
  let _ : IsMarkovKernel (κ.subtype hmeas) := isMarkovKernel_subtype_of_isClosedSet hR.2
  let hU := isUnichain_subtype_of_isBSCC hR
  let x₀ : R := ⟨hR.nonempty.some, hR.nonempty.some_mem⟩
  let y : R := ⟨s, hs⟩
  rw [bsccStationary_def, ← stationaryDist_subtype hmeas hR.2 x₀ y]
  refine tendsto_nhds_unique (tendsto_cesaro_stepProb_stationaryDist (κ.subtype hmeas) x₀ y) ?_
  refine (hU.tendsto_cesaro_pow_comp_real_singleton (Measure.dirac x₀) y).congr fun n ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Measure.real_def, Measure.dirac_bind (κ.subtype hmeas ^ t).measurable,
    stepProb_apply, Measure.real_def]

theorem bsccStationary_pos_iff [Finite S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {R : Set S} (hR : IsBSCC κ R) (s : S) :
    0 < bsccStationary κ hR s ↔ s ∈ R := by
  refine ⟨fun hpos ↦ by_contra fun hs ↦ by linarith [bsccStationary_eq_zero_of_notMem κ hR hs],
    fun hs ↦ ?_⟩
  let hmeas := DiscreteMeasurableSpace.forall_measurableSet R
  let _ : IsMarkovKernel (κ.subtype hmeas) := isMarkovKernel_subtype_of_isClosedSet hR.2
  let hU := isUnichain_subtype_of_isBSCC hR
  let y : R := ⟨s, hs⟩
  rw [bsccStationary_eq_unichain_stationary hR hs, Measure.real_def]
  have hmem : y ∈ hU.uniqueClosedClass := by
    obtain ⟨z, hz⟩ := hU.exists_uniqueClosedClass_eq_communicatingClass
    rw [hz, Kernel.mem_communicatingClass_iff, Kernel.communicates_subtype_iff hmeas hR.2]
    obtain ⟨⟨w, hRw⟩, _⟩ := isBSCC_iff_communicatingClass_and_isClosedSet.mp hR
    exact ((Kernel.mem_communicatingClass_iff w z.1).mp (hRw ▸ z.2)).symm.trans
      ((Kernel.mem_communicatingClass_iff w y.1).mp (hRw ▸ y.2))
  have _ : IsProbabilityMeasure hU.stationary := hU.isProbabilityMeasure_stationary
  exact ENNReal.toReal_pos ((hU.stationary_apply_singleton_pos_iff y).mpr hmem).ne'
    (measure_ne_top _ _)

theorem eq_bsccStationary_of_isProbDist_of_isStationaryMeasure [Fintype S]
    [DiscreteMeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ] {R : Set S}
    (hR : IsBSCC κ R) {π : S → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure (transMatrix κ) π) (hπ_supp : ∀ s ∉ R, π s = 0) :
    π = bsccStationary κ hR := by
  ext s
  have hinv (i : ℕ) : ∀ y : S, ∑ x : S, π x * stepProb κ x i y = π y := by
    induction i with
    | zero =>
      intro y; classical
      have hite (x : S) : π x * stepProb κ x 0 y = if y = x then π x else 0 := by
        rw [stepProb_zero]; split_ifs <;> ring
      simp only [hite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    | succ i ih =>
      intro y; simp only [stepProb_succ_eq_vecMul, vecMul, dotProduct, transMatrix_apply,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ z : S, ∑ x : S, π x * (stepProb κ x i z * transProb κ z y)
          = ∑ z : S, (∑ x : S, π x * stepProb κ x i z) * transProb κ z y :=
            Finset.sum_congr rfl fun z _ ↦ by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (π ᵥ* transMatrix κ) y := by simp [ih, vecMul, dotProduct]
        _ = π y := congr_fun ((isStationaryMeasure_iff _ _).mp hπ_stat) y
  have hlim : Tendsto (fun n : ℕ ↦ ∑ x : S, π x *
      ((1 / (n : ℝ)) * ∑ i ∈ Finset.range n, stepProb κ x (i + 1) s))
      atTop (𝓝 (∑ x : S, π x * stationaryDist κ x s)) :=
    tendsto_finsetSum Finset.univ fun x _ ↦
      tendsto_const_nhds.mul (tendsto_cesaro_stepProb_succ_stationaryDist κ x s)
  have hev : (fun n : ℕ ↦ ∑ x : S, π x *
      ((1 / (n : ℝ)) * ∑ i ∈ Finset.range n, stepProb κ x (i + 1) s)) =ᶠ[atTop] fun _ ↦ π s := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hswap : (∑ x : S, π x * ((1 / (n : ℝ)) * ∑ i ∈ Finset.range n, stepProb κ x (i + 1) s)) =
        (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ∑ x : S, π x * stepProb κ x (i + 1) s := by
      simp only [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hswap]; simp_rw [hinv _ s, Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_div]
    exact inv_mul_cancel_left₀ hpos (π s)
  have heq := tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hlim
  have hterm (x : S) : π x * stationaryDist κ x s = π x * bsccStationary κ hR s := by
    by_cases hx : x ∈ R
    · rw [bsccStationary_eq_stationaryDist_of_mem hR hx]
    · rw [hπ_supp x hx, zero_mul, zero_mul]
  rw [heq]; simp_rw [hterm, ← Finset.sum_mul, hπ_prob.sum_eq_one, one_mul]

theorem reachProb_singleton_eq_reachProb_bscc [Finite S] [DiscreteMeasurableSpace S]
    {κ : Kernel S S} [IsMarkovKernel κ] {R : Set S} (hR : IsBSCC κ R) {s : S} (hs : s ∈ R)
    (s₀ : S) : reachProb κ {s} s₀ = reachProb κ R s₀ := by
  let _ : Fintype S := Fintype.ofFinite S
  suffices h : reachProb κ R = reachProb κ {s} from (congr_fun h s₀).symm
  refine (reachProb_is_unique_fixpoint κ {s} (reachProb κ R)).mp fun x ↦ ?_
  by_cases hx : x ∈ ({s} : Set S)
  · rw [reachBellmanOp_of_mem κ {s} _ hx, Set.mem_singleton_iff.mp hx, reachProb_of_mem κ hs]
  · by_cases hx0 : x ∈ cannotReachSet κ {s}
    · have hxR0 : x ∈ cannotReachSet κ R := (mem_cannotReachSet_iff κ R x).mpr fun ⟨r, hr, hxr⟩ ↦
        (mem_cannotReachSet_iff κ {s} x).mp hx0 ⟨s, Set.mem_singleton s,
          hxr.trans (hR.1.1.2 r hr s hs).reaches⟩
      rw [reachBellmanOp_of_mem_cannotReachSet κ {s} _ hx0,
        (mem_cannotReachSet_iff_reachProb_eq_zero κ R x).mp hxR0]
    · rw [reachBellmanOp_of_notMem κ {s} _ hx hx0,
        ← reachProb_eq_expectedStep_of_isClosedSet hR.2 x]

/-- **Equation (2)** (`eq:steady_state_decomposition`): Convex decomposition of the stationary
distribution across all BSCCs `R`. -/
theorem stationaryDist_eq_sum_bsccs [Fintype S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (s₀ s : S) :
    stationaryDist κ s₀ s =
      ∑ R ∈ (bsccs κ).attach,
        reachProb κ (R.1 : Set S) s₀ * bsccStationary κ ((mem_bsccs_iff κ R.1).mp R.2) s := by
  classical
  by_cases hex : ∃ R₀ ∈ bsccs κ, s ∈ R₀
  · obtain ⟨R₀, hR₀_mem, hsR₀⟩ := hex
    let hR₀ : IsBSCC κ (R₀ : Set S) := (mem_bsccs_iff κ R₀).mp hR₀_mem
    rw [Finset.sum_eq_single ⟨R₀, hR₀_mem⟩]
    · have hbscc_val : bsccStationary κ hR₀ s = (κ.meanReturnTime s)⁻¹.toReal := by
        rw [bsccStationary_def, stationaryDist_eq_reachProb_mul_inv_meanReturnTime,
          reachProb_singleton_of_mem_bscc hR₀ hR₀.nonempty.some_mem hsR₀, one_mul]
      rw [hbscc_val, ← reachProb_singleton_eq_reachProb_bscc hR₀ hsR₀ s₀,
        ← stationaryDist_eq_reachProb_mul_inv_meanReturnTime]
    · intro R _ hne
      have hs_not : s ∉ (R.1 : Set S) := fun hsR ↦ Set.disjoint_left.mp
        (bsccs_pairwiseDisjoint κ R.2 hR₀_mem (Subtype.coe_ne_coe.mpr hne)) hsR hsR₀
      rw [bsccStationary_eq_zero_of_notMem κ ((mem_bsccs_iff κ R.1).mp R.2) hs_not, mul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_attach _ ⟨R₀, hR₀_mem⟩) hnot
  · push Not at hex
    rw [stationaryDist_eq_zero_of_forall_bsccs_notMem κ s₀ hex]
    exact (Finset.sum_eq_zero fun R _ ↦ by
      rw [bsccStationary_eq_zero_of_notMem κ ((mem_bsccs_iff κ R.1).mp R.2) (hex R.1 R.2),
        mul_zero]).symm

end Stationary

/-! ### 6. Appendix A.1: Periodicity, Lazy Transformation, and Power-Method Convergence -/

section LazyChain
variable {S : Type*} [MeasurableSpace S]

theorem isAperiodic_lazyKernel (κ : Kernel S S) {α : ℝ} (hα₀ : 0 < α) :
    (κ.lazyKernel α).IsAperiodic := Kernel.isAperiodic_lazyKernel κ hα₀

variable [DiscreteMeasurableSpace S]

theorem transMatrix_lazyKernel [DecidableEq S] (κ : Kernel S S) [IsMarkovKernel κ] {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    transMatrix (κ.lazyKernel α) = α • (1 : Matrix S S ℝ) + (1 - α) • transMatrix κ := by
  ext s s'; have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα₁
  rw [transMatrix_apply, transProb_apply, Measure.real_def, Kernel.lazyKernel_apply_singleton]
  split_ifs with hss'
  · subst hss'
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hα₀, ENNReal.toReal_ofReal h1]
    simp [transMatrix_apply, transProb_apply, Measure.real_def]
  · rw [zero_add, ENNReal.toReal_mul, ENNReal.toReal_ofReal h1]
    simp [hss', transMatrix_apply, transProb_apply, Measure.real_def]

theorem expectedStep_lazyKernel [Fintype S] (κ : Kernel S S) [IsMarkovKernel κ] {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (s : S) (f : S → ℝ) :
    expectedStep (κ.lazyKernel α) s f = α * f s + (1 - α) * expectedStep κ s f := by
  classical
  have hrow (s' : S) : transProb (κ.lazyKernel α) s s' =
      (if s = s' then α else 0) + (1 - α) * transProb κ s s' := by
    simpa [Matrix.one_apply] using congr_fun (congr_fun (transMatrix_lazyKernel κ hα₀ hα₁) s) s'
  simp only [expectedStep_apply, hrow, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  exact congr_arg (α * f s + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

theorem isClosedSet_lazyKernel_iff (κ : Kernel S S) {α : ℝ} (hα₁ : α < 1) (R : Set S) :
    (κ.lazyKernel α).IsClosedSet R ↔ κ.IsClosedSet R := by
  simp only [Kernel.isClosedSet_def]
  have h1 : ENNReal.ofReal (1 - α) ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hα₁)).ne'
  refine forall₂_congr fun x hx ↦ ?_
  have hdirac : Measure.dirac x Rᶜ = 0 := by
    rw [Measure.dirac_apply' x (DiscreteMeasurableSpace.forall_measurableSet Rᶜ)]; simp [hx]
  rw [Kernel.lazyKernel_apply_set, hdirac, mul_zero, zero_add, mul_eq_zero, or_iff_right h1]

theorem isBSCC_lazyKernel_iff [Countable S] (κ : Kernel S S) [IsMarkovKernel κ] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (R : Set S) :
    IsBSCC (κ.lazyKernel α) R ↔ IsBSCC κ R := by
  let _ : IsMarkovKernel (κ.lazyKernel α) := Kernel.isMarkovKernel_lazyKernel hα₀.le hα₁.le
  rw [isBSCC_iff_communicatingClass_and_isClosedSet,
    isBSCC_iff_communicatingClass_and_isClosedSet, isClosedSet_lazyKernel_iff κ hα₁ R]
  have hcomm (x : S) : (κ.lazyKernel α).communicatingClass x = κ.communicatingClass x := by
    ext y; simp [Kernel.mem_communicatingClass_iff, Kernel.communicates_lazyKernel_iff κ hα₁]
  simp_rw [hcomm]

theorem bsccs_lazyKernel [Fintype S] (κ : Kernel S S) [IsMarkovKernel κ] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) : bsccs (κ.lazyKernel α) = bsccs κ := by
  ext R; rw [mem_bsccs_iff, mem_bsccs_iff, isBSCC_lazyKernel_iff κ hα₀ hα₁]

theorem reachProb_lazyKernel [Finite S] (κ : Kernel S S) [IsMarkovKernel κ] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (T : Set S) (s₀ : S) :
    @reachProb S _ (κ.lazyKernel α) (Kernel.isMarkovKernel_lazyKernel hα₀.le hα₁.le) T s₀ =
      reachProb κ T s₀ := by
  let _ : Fintype S := Fintype.ofFinite S
  let _ : IsMarkovKernel (κ.lazyKernel α) := Kernel.isMarkovKernel_lazyKernel hα₀.le hα₁.le
  suffices h : reachProb κ T = reachProb (κ.lazyKernel α) T from (congr_fun h s₀).symm
  have hS0 : cannotReachSet (κ.lazyKernel α) T = cannotReachSet κ T := by
    ext s; simp [Kernel.reaches_lazyKernel_iff κ hα₁]
  refine (reachProb_is_unique_fixpoint (κ.lazyKernel α) T (reachProb κ T)).mp fun s ↦ ?_
  by_cases hsT : s ∈ T
  · rw [reachBellmanOp_of_mem (κ.lazyKernel α) T _ hsT, reachProb_of_mem κ hsT]
  · by_cases hs0 : s ∈ cannotReachSet (κ.lazyKernel α) T
    · rw [reachBellmanOp_of_mem_cannotReachSet (κ.lazyKernel α) T _ hs0]
      exact ((mem_cannotReachSet_iff_reachProb_eq_zero κ T s).mp (hS0 ▸ hs0)).symm
    · rw [reachBellmanOp_of_notMem (κ.lazyKernel α) T _ hsT hs0,
        expectedStep_lazyKernel κ hα₀.le hα₁.le, ← reachProb_eq_expectedStep_of_notMem κ hsT]
      ring

theorem bsccStationary_lazyKernel [Finite S] (κ : Kernel S S) [IsMarkovKernel κ] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) {R : Set S} (hR : IsBSCC κ R) :
    bsccStationary (κ.lazyKernel α) ((isBSCC_lazyKernel_iff κ hα₀ hα₁ R).mpr hR) =
      bsccStationary κ hR := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let _ : IsMarkovKernel (κ.lazyKernel α) := Kernel.isMarkovKernel_lazyKernel hα₀.le hα₁.le
  symm
  refine eq_bsccStationary_of_isProbDist_of_isStationaryMeasure
    ((isBSCC_lazyKernel_iff κ hα₀ hα₁ R).mpr hR) (isProbDist_bsccStationary κ hR) ?_
    (fun _ ↦ bsccStationary_eq_zero_of_notMem κ hR)
  rw [isStationaryMeasure_iff, transMatrix_lazyKernel κ hα₀.le hα₁.le,
    Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_one, Matrix.vecMul_smul,
    (isStationaryMeasure_iff _ _).mp (isStationaryMeasure_bsccStationary κ hR)]
  ext s; simp; ring

theorem stationaryDist_lazyKernel [Finite S] (κ : Kernel S S) [IsMarkovKernel κ] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (s₀ : S) :
    stationaryDist (κ.lazyKernel α) s₀ = stationaryDist κ s₀ := by
  let _ : Fintype S := Fintype.ofFinite S
  let _ : IsMarkovKernel (κ.lazyKernel α) := Kernel.isMarkovKernel_lazyKernel hα₀.le hα₁.le
  ext s
  rw [stationaryDist_eq_sum_bsccs (κ.lazyKernel α) s₀ s, stationaryDist_eq_sum_bsccs κ s₀ s]
  refine Finset.sum_bij (fun R _ ↦ ⟨R.1, (bsccs_lazyKernel κ hα₀ hα₁) ▸ R.2⟩)
    (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun R _ ↦ ⟨⟨R.1, (bsccs_lazyKernel κ hα₀ hα₁).symm ▸ R.2⟩, Finset.mem_attach _ _, rfl⟩)
    fun R _ ↦ ?_
  rw [reachProb_lazyKernel κ hα₀ hα₁, bsccStationary_lazyKernel κ hα₀ hα₁]

theorem tendsto_stepProb_bscc_of_isAperiodic [Finite S] {κ : Kernel S S} [IsMarkovKernel κ]
    (hAp : κ.IsAperiodic) {R : Set S} (hR : IsBSCC κ R) {s₀ : S} (hs₀ : s₀ ∈ R) (s : S) :
    Tendsto (fun n : ℕ ↦ stepProb κ s₀ n s) atTop (𝓝 (bsccStationary κ hR s)) := by
  by_cases hs : s ∈ R
  · let hmeas := DiscreteMeasurableSpace.forall_measurableSet R
    let _ : IsMarkovKernel (κ.subtype hmeas) := isMarkovKernel_subtype_of_isClosedSet hR.2
    let hU := isUnichain_subtype_of_isBSCC hR
    have hAp_sub : (κ.subtype hmeas).IsAperiodic := Kernel.isAperiodic_iff.mpr fun x ↦ by
      rw [Kernel.period_subtype hmeas hR.2, Kernel.isAperiodic_iff.mp hAp x.1]
    have _ : IsProbabilityMeasure hU.stationary := hU.isProbabilityMeasure_stationary
    rw [bsccStationary_eq_unichain_stationary hR hs]
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (hU.tendsto_tvDist_pow_comp_of_isAperiodic hAp_sub (Measure.dirac ⟨s₀, hs₀⟩)))
    rw [Real.norm_eq_abs]
    have hstep : stepProb κ s₀ n s =
        ((κ.subtype hmeas ^ n) ∘ₘ Measure.dirac ⟨s₀, hs₀⟩).real {⟨s, hs⟩} := by
      rw [Measure.real_def, Measure.dirac_bind (κ.subtype hmeas ^ n).measurable,
        Kernel.subtype_pow_apply κ hmeas hR.2 n ⟨s₀, hs₀⟩ {⟨s, hs⟩}, Set.image_singleton,
        stepProb_apply, Measure.real_def]
    rw [hstep]; exact abs_measureReal_sub_le_tvDist (measurableSet_singleton _)
  · rw [bsccStationary_eq_zero_of_notMem κ hR hs]
    have hzero (n : ℕ) : stepProb κ s₀ n s = 0 := by
      have h0 : (κ ^ n) s₀ {s} = 0 := nonpos_iff_eq_zero.mp
        ((measure_mono (Set.singleton_subset_iff.mpr hs)).trans_eq
          (κ.pow_apply_compl_eq_zero (DiscreteMeasurableSpace.forall_measurableSet R) hR.2 n hs₀))
      simp [stepProb_apply, Measure.real_def, h0]
    simp_rw [hzero]; exact tendsto_const_nhds

theorem tendsto_stepProb_lazyKernel_bscc [Finite S] (κ : Kernel S S) [IsMarkovKernel κ]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {R : Set S} (hR : IsBSCC κ R) {s₀ : S} (hs₀ : s₀ ∈ R)
    (s : S) :
    Tendsto (fun n : ℕ ↦ stepProb (κ.lazyKernel α) s₀ n s)
      atTop (𝓝 (bsccStationary κ hR s)) := by
  let _ : IsMarkovKernel (κ.lazyKernel α) := Kernel.isMarkovKernel_lazyKernel hα₀.le hα₁.le
  rw [← bsccStationary_lazyKernel κ hα₀ hα₁ hR]
  exact tendsto_stepProb_bscc_of_isAperiodic (κ.isAperiodic_lazyKernel hα₀)
    ((isBSCC_lazyKernel_iff κ hα₀ hα₁ R).mpr hR) hs₀ s

end LazyChain

end Papers.arxiv_2301_08137
