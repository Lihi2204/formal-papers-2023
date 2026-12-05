module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pacôme Perrotin, Sylvain Sené, "Turning
   block-sequential automata networks into smaller parallel networks with isomorphic limit
   dynamics", arXiv:2304.13550, https://arxiv.org/abs/2304.13550. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13550.TangentialCycleSpec

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup

/-!
# Algorithm 3 Tracking Invariant on Tangential Cycles (Section 4.1)

This module defines and proves preservation of `AlgoTCInv`, the structural invariant maintained
throughout all reduction steps of Algorithm 3 on `parallelize F Δ` for a
tangential cycle `tc : TangentialCycle F` under hypotheses (H1)–(H3), supporting the proof of
Theorem 3 in `TangentialCycleReduction.lean`.

## Main definitions

* `AlgoTCInv`: invariant tracking the surviving non-central vertices, central-duplicate
  representatives, and exact local update formulas along an Algorithm 3 reduction sequence.

## Main results

* `target_centralSrc_inj`: under (H3), the `tc.numCycles` in-neighbor targets of every central
  duplicate are pairwise distinct.
* `algoTCInv_central_influences_and_surj`: exact in-neighbor characterization and surjectivity of
  every alive central duplicate under `AlgoTCInv`.
* `algoTCInv_init`, `algoTCInv_step`, `algoTCInv_reach`: initialization and preservation of
  `AlgoTCInv` along arbitrary `AlgoTCRedReach` sequences.
-/

public section

namespace Papers.arxiv_2304_13550

universe u v

/-- Tracking invariant for Algorithm 3 on `parallelize F Δ` under hypotheses (H1)–(H3). -/
@[expose]
def AlgoTCInv {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S)
    (htan : tc.tangentLtCount Δ = tc.tangentLength ∨
      ∀ i : Fin tc.numCycles, Δ.blockIdx (tc.branchFirst i) ≤ Δ.blockIdx tc.tangentEnd)
    (hbij : tc.IsNonCentralBijective) (spec : ContractedSpec tc Δ hbij)
    (a₀ : A) (N : SubNetwork S A) : Prop :=
  ∃ (hsub : survivingNonCentral tc Δ ⊆ N.carrier)
    (_hdup_ex : ∃ r : N.carrier, IsCentralDup tc Δ r.val)
    (rep : { s : S // IsCentralDup tc Δ s } → N.carrier)
    (_hrep_dup : ∀ s, IsCentralDup tc Δ (rep s).val)
    (_hrep_self : ∀ (u : N.carrier) (hu : IsCentralDup tc Δ u.val), rep ⟨u.val, hu⟩ = u),
    let target (s : S) (hs : s ∈ survivingNonCentral tc Δ ∨ IsCentralDup tc Δ s) : N.carrier :=
      @dite _ (IsCentralDup tc Δ s) (Classical.propDecidable _)
        (fun h ↦ rep ⟨s, h⟩) (fun h ↦ ⟨s, hsub (hs.resolve_right h)⟩)
    let cEquiv (s : S) : A ≃ A :=
      @dite _ (IsCentralDup tc Δ s) (Classical.propDecidable _)
        (fun h ↦ (chainEquiv tc Δ hbij (rep ⟨s, h⟩).val).symm.trans (chainEquiv tc Δ hbij s))
        (fun _ ↦ Equiv.refl A)
    (∀ (u : N.carrier) (_hu : IsCentralDup tc Δ u.val) (x : N.carrier → A),
      N.net x u = chainEquiv tc Δ hbij u.val
        (F (fun s ↦ if h : ∃ i : Fin tc.numCycles, s = tc.branchLast i then
          ((cEquiv (centralSrc tc Δ h.choose)).trans (centralEquiv tc Δ hbij h.choose))
            (x (target (centralSrc tc Δ h.choose)
              (centralSrc_mem_surviving_or_dup tc Δ spec h.choose)))
        else a₀) tc.central)) ∧
    (∀ (u : N.carrier) (hu : ¬ IsCentralDup tc Δ u.val) (x : N.carrier → A),
      N.net x u =
        ((cEquiv (backSource tc Δ u.val)).trans (chainEquiv tc Δ hbij u.val))
          (x (target (backSource tc Δ u.val)
            (backSource_mem_surviving_or_dup tc Δ htan hbij hu))))

/-- Under (H3), the `tc.numCycles` target nodes of `centralSrc tc Δ i` are ALWAYS pairwise
distinct regardless of `rep`. -/
theorem target_centralSrc_inj {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F) (Δ : BlockSequentialSchedule S)
    (htan : tc.tangentLtCount Δ = tc.tangentLength ∨
      ∀ i : Fin tc.numCycles, Δ.blockIdx (tc.branchFirst i) ≤ Δ.blockIdx tc.tangentEnd)
    (hbare : ∀ i j : Fin tc.numCycles,
      tc.branchLtCount Δ i = (tc.branches i).length →
      tc.branchLtCount Δ j = (tc.branches j).length → i = j)
    {hbij : tc.IsNonCentralBijective} (spec : ContractedSpec tc Δ hbij)
    {N : SubNetwork S A}
    (hsub : survivingNonCentral tc Δ ⊆ N.carrier)
    (rep : { s : S // IsCentralDup tc Δ s } → N.carrier)
    (hrep_dup : ∀ s, IsCentralDup tc Δ (rep s).val) :
    let target (i : Fin tc.numCycles) : N.carrier :=
      @dite _ (IsCentralDup tc Δ (centralSrc tc Δ i)) (Classical.propDecidable _)
        (fun h ↦ rep ⟨centralSrc tc Δ i, h⟩)
        (fun h ↦ ⟨centralSrc tc Δ i,
          hsub ((centralSrc_mem_surviving_or_dup tc Δ spec i).resolve_right h)⟩)
    Function.Injective target := by
  classical
  intro target i j hij
  dsimp only [target] at hij
  have hbare_iff : ∀ k : Fin tc.numCycles,
      survivingBranch tc Δ k = [] ↔ tc.branchLtCount Δ k = (tc.branches k).length := by
    intro k
    have hlen := length_survivingBranch tc Δ htan k
    have hle := branchLtCount_le_length tc Δ htan k
    constructor
    · intro h; rw [h] at hlen; simp at hlen; omega
    · intro h; rw [← List.length_eq_zero_iff, hlen]; omega
  by_cases hi : survivingBranch tc Δ i = []
  · by_cases hj : survivingBranch tc Δ j = []
    · exact hbare i j ((hbare_iff i).mp hi) ((hbare_iff j).mp hj)
    · exfalso
      have hcj := spec.centralSrc_spec j
      simp only [hj, ↓reduceDIte] at hcj
      have hcj_mem : centralSrc tc Δ j ∈ tc.branches j := by
        rw [hcj]; exact mem_branches_of_mem_survivingBranch tc Δ j (List.getLast_mem hj)
      have hcj_nd : ¬ IsCentralDup tc Δ (centralSrc tc Δ j) := by
        apply spec.not_dup_surviving
        rw [mem_survivingNonCentral_iff]
        exact Or.inr ⟨j, by rw [hcj]; exact List.getLast_mem hj⟩
      simp only [hcj_nd, ↓reduceDIte] at hij
      split_ifs at hij with hdi
      · have hd := hrep_dup ⟨centralSrc tc Δ i, hdi⟩
        rw [hij] at hd
        exact hcj_nd hd
      · have hci := spec.centralSrc_spec i
        simp only [hi, ↓reduceDIte] at hci
        split_ifs at hci with ht
        · exact hdi hci
        · have hci_tan : centralSrc tc Δ i ∈ tc.tangent := by
            rw [hci]; exact mem_tangent_of_mem_survivingTangentTail tc Δ (List.getLast_mem ht)
          have heq_val : centralSrc tc Δ i = centralSrc tc Δ j := congrArg Subtype.val hij
          rw [heq_val] at hci_tan
          exact tc.tangent_disjoint_branch j _ hci_tan hcj_mem
  · by_cases hj : survivingBranch tc Δ j = []
    · exfalso
      have hci := spec.centralSrc_spec i
      simp only [hi, ↓reduceDIte] at hci
      have hci_mem : centralSrc tc Δ i ∈ tc.branches i := by
        rw [hci]; exact mem_branches_of_mem_survivingBranch tc Δ i (List.getLast_mem hi)
      have hci_nd : ¬ IsCentralDup tc Δ (centralSrc tc Δ i) := by
        apply spec.not_dup_surviving
        rw [mem_survivingNonCentral_iff]
        exact Or.inr ⟨i, by rw [hci]; exact List.getLast_mem hi⟩
      simp only [hci_nd, ↓reduceDIte] at hij
      split_ifs at hij with hdj
      · have hd := hrep_dup ⟨centralSrc tc Δ j, hdj⟩
        rw [← hij] at hd
        exact hci_nd hd
      · have hcj := spec.centralSrc_spec j
        simp only [hj, ↓reduceDIte] at hcj
        split_ifs at hcj with ht
        · exact hdj hcj
        · have hcj_tan : centralSrc tc Δ j ∈ tc.tangent := by
            rw [hcj]; exact mem_tangent_of_mem_survivingTangentTail tc Δ (List.getLast_mem ht)
          have heq_val : centralSrc tc Δ i = centralSrc tc Δ j := congrArg Subtype.val hij
          rw [← heq_val] at hcj_tan
          exact tc.tangent_disjoint_branch i _ hcj_tan hci_mem
    · have hci := spec.centralSrc_spec i
      have hcj := spec.centralSrc_spec j
      simp only [hi, ↓reduceDIte] at hci
      simp only [hj, ↓reduceDIte] at hcj
      have hci_nd : ¬ IsCentralDup tc Δ (centralSrc tc Δ i) := by
        apply spec.not_dup_surviving
        rw [mem_survivingNonCentral_iff]
        exact Or.inr ⟨i, by rw [hci]; exact List.getLast_mem hi⟩
      have hcj_nd : ¬ IsCentralDup tc Δ (centralSrc tc Δ j) := by
        apply spec.not_dup_surviving
        rw [mem_survivingNonCentral_iff]
        exact Or.inr ⟨j, by rw [hcj]; exact List.getLast_mem hj⟩
      simp only [hci_nd, hcj_nd, ↓reduceDIte] at hij
      have heq_val : centralSrc tc Δ i = centralSrc tc Δ j := congrArg Subtype.val hij
      have hmi : centralSrc tc Δ i ∈ tc.branches i := by
        rw [hci]; exact mem_branches_of_mem_survivingBranch tc Δ i (List.getLast_mem hi)
      have hmj : centralSrc tc Δ j ∈ tc.branches j := by
        rw [hcj]; exact mem_branches_of_mem_survivingBranch tc Δ j (List.getLast_mem hj)
      by_contra hne
      rw [heq_val] at hmi
      exact tc.branches_pairwise_disjoint i j hne _ hmi hmj

/-- Under `AlgoTCInv`, the in-neighbors of any alive central duplicate `u` are precisely the
`tc.numCycles` distinct target nodes of `centralSrc tc Δ i`, and `N.net · u` is surjective onto
`A` whenever `F · tc.central` is surjective onto `A`. -/
theorem algoTCInv_central_influences_and_surj {S : Type u} {A : Type v}
    [Finite S] [DecidableEq S] {F : AutomataNetwork S A} (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S)
    (htan : tc.tangentLtCount Δ = tc.tangentLength ∨
      ∀ i : Fin tc.numCycles, Δ.blockIdx (tc.branchFirst i) ≤ Δ.blockIdx tc.tangentEnd)
    (hbare : ∀ i j : Fin tc.numCycles,
      tc.branchLtCount Δ i = (tc.branches i).length →
      tc.branchLtCount Δ j = (tc.branches j).length → i = j)
    {hbij : tc.IsNonCentralBijective} (spec : ContractedSpec tc Δ hbij)
    (hsurj : Function.Surjective (fun x : S → A ↦ F x tc.central))
    {a₀ : A} {N : SubNetwork S A}
    (hsub : survivingNonCentral tc Δ ⊆ N.carrier)
    (rep : { s : S // IsCentralDup tc Δ s } → N.carrier)
    (hrep_dup : ∀ s, IsCentralDup tc Δ (rep s).val)
    {u : N.carrier}
    (hu_eq : ∀ x : N.carrier → A,
      N.net x u = chainEquiv tc Δ hbij u.val
        (F (fun s ↦ if h : ∃ i : Fin tc.numCycles, s = tc.branchLast i then
          ((@dite _ (IsCentralDup tc Δ (centralSrc tc Δ h.choose)) (Classical.propDecidable _)
              (fun hd ↦ (chainEquiv tc Δ hbij (rep ⟨centralSrc tc Δ h.choose, hd⟩).val).symm.trans
                (chainEquiv tc Δ hbij (centralSrc tc Δ h.choose)))
              (fun _ ↦ Equiv.refl A)).trans (centralEquiv tc Δ hbij h.choose))
            (x (@dite _ (IsCentralDup tc Δ (centralSrc tc Δ h.choose)) (Classical.propDecidable _)
              (fun hd ↦ rep ⟨centralSrc tc Δ h.choose, hd⟩)
              (fun hd ↦ ⟨centralSrc tc Δ h.choose,
                hsub ((centralSrc_mem_surviving_or_dup tc Δ spec h.choose).resolve_right hd)⟩)))
        else a₀) tc.central)) :
    let target (i : Fin tc.numCycles) : N.carrier :=
      @dite _ (IsCentralDup tc Δ (centralSrc tc Δ i)) (Classical.propDecidable _)
        (fun hd ↦ rep ⟨centralSrc tc Δ i, hd⟩)
        (fun hd ↦ ⟨centralSrc tc Δ i,
          hsub ((centralSrc_mem_surviving_or_dup tc Δ spec i).resolve_right hd)⟩)
    (∀ w : N.carrier, Influences N.net w u ↔ ∃ i : Fin tc.numCycles, w = target i) ∧
    Function.Surjective (fun x : N.carrier → A ↦ N.net x u) := by
  classical
  let target : Fin tc.numCycles → N.carrier := fun i ↦
    if hd : IsCentralDup tc Δ (centralSrc tc Δ i) then rep ⟨centralSrc tc Δ i, hd⟩
    else ⟨centralSrc tc Δ i,
      hsub ((centralSrc_mem_surviving_or_dup tc Δ spec i).resolve_right hd)⟩
  let eqOf : Fin tc.numCycles → (A ≃ A) := fun i ↦
    (if hd : IsCentralDup tc Δ (centralSrc tc Δ i) then
      (chainEquiv tc Δ hbij (rep ⟨centralSrc tc Δ i, hd⟩).val).symm.trans
        (chainEquiv tc Δ hbij (centralSrc tc Δ i))
    else Equiv.refl A).trans (centralEquiv tc Δ hbij i)
  have htinj : Function.Injective target :=
    target_centralSrc_inj tc Δ htan hbare spec hsub rep hrep_dup
  have hu_simp : ∀ x : N.carrier → A,
      N.net x u = chainEquiv tc Δ hbij u.val
        (F (fun s ↦ if h : ∃ i : Fin tc.numCycles, s = tc.branchLast i then
          eqOf h.choose (x (target h.choose)) else a₀) tc.central) :=
    hu_eq
  have hlift : ∀ z : S → A, ∃ x : N.carrier → A,
      (∀ i : Fin tc.numCycles, eqOf i (x (target i)) = z (tc.branchLast i)) ∧
      N.net x u = chainEquiv tc Δ hbij u.val (F z tc.central) := by
    intro z
    let x : N.carrier → A := fun w ↦
      if h : ∃ i : Fin tc.numCycles, w = target i then
        (eqOf h.choose).symm (z (tc.branchLast h.choose))
      else a₀
    have hx : ∀ i : Fin tc.numCycles, eqOf i (x (target i)) = z (tc.branchLast i) := by
      intro i
      have hex : ∃ j : Fin tc.numCycles, target i = target j := ⟨i, rfl⟩
      have hch : hex.choose = i := (htinj hex.choose_spec).symm
      simp [x, hex, hch]
    refine ⟨x, hx, ?_⟩
    rw [hu_simp x]
    congr 1
    apply eq_of_eq_on_influences
    intro s hs
    obtain ⟨i, rfl⟩ := (tc.influences_central_iff s).mp hs
    have hex : ∃ j : Fin tc.numCycles, tc.branchLast i = tc.branchLast j := ⟨i, rfl⟩
    have hch : hex.choose = i := (tc.branchLast_injective hex.choose_spec).symm
    simp only [hex, ↓reduceDIte, hch, hx i]
  constructor
  · intro w
    constructor
    · intro hinf
      rcases influences_iff_exists_diff.mp hinf with ⟨x, x', hdiff, hne⟩
      rw [hu_simp x, hu_simp x'] at hne
      by_contra hnot
      apply hne
      congr 1
      apply eq_of_eq_on_influences
      intro s hs
      obtain ⟨i, rfl⟩ := (tc.influences_central_iff s).mp hs
      have hex : ∃ j : Fin tc.numCycles, tc.branchLast i = tc.branchLast j := ⟨i, rfl⟩
      have hch : hex.choose = i := (tc.branchLast_injective hex.choose_spec).symm
      have hne_w : target i ≠ w := fun h ↦ hnot ⟨i, h.symm⟩
      simp only [hex, ↓reduceDIte, hch, (hdiff (target i)).mpr hne_w]
    · rintro ⟨i, rfl⟩
      have hinfF := tc.branchLast_influences_central i
      rcases influences_iff_exists_diff.mp hinfF with ⟨y, y', hdiff, hne⟩
      obtain ⟨x, hx, hfx⟩ := hlift y
      obtain ⟨x', hx', hfx'⟩ := hlift y'
      let x'' : N.carrier → A := Function.update x (target i) (x' (target i))
      have hfx'' : N.net x'' u = chainEquiv tc Δ hbij u.val (F y' tc.central) := by
        rw [hu_simp x'']
        congr 1
        apply eq_of_eq_on_influences
        intro s hs
        obtain ⟨j, rfl⟩ := (tc.influences_central_iff s).mp hs
        have hex : ∃ k : Fin tc.numCycles, tc.branchLast j = tc.branchLast k := ⟨j, rfl⟩
        have hch : hex.choose = j := (tc.branchLast_injective hex.choose_spec).symm
        simp only [hex, ↓reduceDIte, hch]
        by_cases hji : j = i
        · subst hji
          simp only [x'', Function.update_self, hx' j]
        · have htne : target j ≠ target i := fun h ↦ hji (htinj h)
          have hblne : tc.branchLast j ≠ tc.branchLast i :=
            fun h ↦ hji (tc.branchLast_injective h)
          simp only [x'', Function.update, htne, ↓reduceDIte, hx j,
            (hdiff (tc.branchLast j)).mpr hblne]
      rw [influences_iff_exists_update]
      refine ⟨x, x' (target i), ?_⟩
      change N.net x u ≠ N.net x'' u
      rw [hfx, hfx'']
      exact fun h ↦ hne ((chainEquiv tc Δ hbij u.val).injective h)
  · intro b
    obtain ⟨z, hz⟩ := hsurj ((chainEquiv tc Δ hbij u.val).symm b)
    obtain ⟨x, _, hfx⟩ := hlift z
    refine ⟨x, ?_⟩
    dsimp only at hz ⊢
    rw [hfx, hz, Equiv.apply_symm_apply]

/-- Initial `AlgoTCInv` holds at `SubNetwork.ofFull (parallelize F Δ)` given `spec`. -/
theorem algoTCInv_init {S : Type u} {A : Type v} [Fintype S] [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F) (Δ : BlockSequentialSchedule S)
    (htan : tc.tangentLtCount Δ = tc.tangentLength ∨
      ∀ i : Fin tc.numCycles, Δ.blockIdx (tc.branchFirst i) ≤ Δ.blockIdx tc.tangentEnd)
    {hbij : tc.IsNonCentralBijective} (spec : ContractedSpec tc Δ hbij) (a₀ : A) :
    AlgoTCInv tc Δ htan hbij spec a₀ (SubNetwork.ofFull (parallelize F Δ)) := by
  classical
  refine ⟨fun s _ ↦ Finset.mem_univ s, ⟨⟨tc.central, Finset.mem_univ _⟩, IsCentralDup.central⟩,
    fun s ↦ ⟨s.val, Finset.mem_univ s.val⟩, fun s ↦ s.property, fun _ _ ↦ rfl, ?_, ?_⟩
  · intro u hu x
    change parallelize F Δ (fun s ↦ x ⟨s, Finset.mem_univ s⟩) u.val = _
    rw [parallelize_of_isCentralDup tc Δ hbij hu, parallelize_central tc Δ hbij a₀]
    congr 1
    apply eq_of_eq_on_influences
    intro s hs
    obtain ⟨i, rfl⟩ := (tc.influences_central_iff s).mp hs
    have hex : ∃ j : Fin tc.numCycles, tc.branchLast i = tc.branchLast j := ⟨i, rfl⟩
    have hch : hex.choose = i := (tc.branchLast_injective hex.choose_spec).symm
    simp only [hex, ↓reduceDIte, hch]
    by_cases hd : IsCentralDup tc Δ (centralSrc tc Δ i) <;> simp [hd]
  · intro u hu x
    change parallelize F Δ (fun s ↦ x ⟨s, Finset.mem_univ s⟩) u.val = _
    rw [parallelize_of_not_isCentralDup tc Δ hbij hu]
    by_cases hd : IsCentralDup tc Δ (backSource tc Δ u.val) <;> simp [hd]

/-- Every surviving non-central vertex has an out-neighbor in any state satisfying `AlgoTCInv`,
and at least one central duplicate has an out-neighbor. -/
private theorem algoTCInv_outNeighbors {S : Type u} {A : Type v} [Finite S] [Nontrivial A]
    [DecidableEq S] {F : AutomataNetwork S A} (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S)
    (htan : tc.tangentLtCount Δ = tc.tangentLength ∨
      ∀ i : Fin tc.numCycles, Δ.blockIdx (tc.branchFirst i) ≤ Δ.blockIdx tc.tangentEnd)
    (hbare : ∀ i j : Fin tc.numCycles,
      tc.branchLtCount Δ i = (tc.branches i).length →
      tc.branchLtCount Δ j = (tc.branches j).length → i = j)
    {hbij : tc.IsNonCentralBijective} (spec : ContractedSpec tc Δ hbij)
    (hsurj : Function.Surjective (fun x : S → A ↦ F x tc.central))
    {a₀ : A} {N : SubNetwork S A}
    (hsub : survivingNonCentral tc Δ ⊆ N.carrier)
    (hdup_ex : ∃ r : N.carrier, IsCentralDup tc Δ r.val)
    (rep : { s : S // IsCentralDup tc Δ s } → N.carrier)
    (hrep_dup : ∀ s, IsCentralDup tc Δ (rep s).val)
    (hcent : ∀ (u : N.carrier), IsCentralDup tc Δ u.val → ∀ (x : N.carrier → A),
      N.net x u = chainEquiv tc Δ hbij u.val
        (F (fun s ↦ if h : ∃ i : Fin tc.numCycles, s = tc.branchLast i then
          ((@dite _ (IsCentralDup tc Δ (centralSrc tc Δ h.choose)) (Classical.propDecidable _)
              (fun hd ↦ (chainEquiv tc Δ hbij (rep ⟨centralSrc tc Δ h.choose, hd⟩).val).symm.trans
                (chainEquiv tc Δ hbij (centralSrc tc Δ h.choose)))
              (fun _ ↦ Equiv.refl A)).trans (centralEquiv tc Δ hbij h.choose))
            (x (@dite _ (IsCentralDup tc Δ (centralSrc tc Δ h.choose)) (Classical.propDecidable _)
              (fun hd ↦ rep ⟨centralSrc tc Δ h.choose, hd⟩)
              (fun hd ↦ ⟨centralSrc tc Δ h.choose,
                hsub ((centralSrc_mem_surviving_or_dup tc Δ spec h.choose).resolve_right hd)⟩)))
        else a₀) tc.central))
    (hnoncent : ∀ (u : N.carrier) (hu : ¬ IsCentralDup tc Δ u.val) (x : N.carrier → A),
      N.net x u =
        ((@dite _ (IsCentralDup tc Δ (backSource tc Δ u.val)) (Classical.propDecidable _)
            (fun hd ↦ (chainEquiv tc Δ hbij (rep ⟨backSource tc Δ u.val, hd⟩).val).symm.trans
              (chainEquiv tc Δ hbij (backSource tc Δ u.val)))
            (fun _ ↦ Equiv.refl A)).trans (chainEquiv tc Δ hbij u.val))
          (x (@dite _ (IsCentralDup tc Δ (backSource tc Δ u.val)) (Classical.propDecidable _)
            (fun hd ↦ rep ⟨backSource tc Δ u.val, hd⟩)
            (fun hd ↦ ⟨backSource tc Δ u.val,
              hsub ((backSource_mem_surviving_or_dup tc Δ htan hbij hu).resolve_right hd)⟩)))) :
    (∀ s (hs : s ∈ survivingNonCentral tc Δ), ∃ w : N.carrier, Influences N.net ⟨s, hsub hs⟩ w) ∧
    (∃ r₀ : N.carrier, IsCentralDup tc Δ r₀.val ∧ ∃ w : N.carrier, Influences N.net r₀ w) := by
  classical
  obtain ⟨r_any, hr_any⟩ := hdup_ex
  have hr_inf := (algoTCInv_central_influences_and_surj tc Δ htan hbare spec hsurj hsub rep
    hrep_dup (hcent r_any hr_any)).1
  have hnc_A : ∀ (e : A ≃ A), ∃ a₁ a₂ : A, e a₁ ≠ e a₂ := by
    intro e
    obtain ⟨a₁, a₂, hne⟩ := exists_pair_ne A
    exact ⟨a₁, a₂, fun h ↦ hne (e.injective h)⟩
  have hsurv_inf : ∀ (w : S) (hw : w ∈ survivingNonCentral tc Δ),
      Influences N.net
        (if hd : IsCentralDup tc Δ (backSource tc Δ w) then rep ⟨backSource tc Δ w, hd⟩
        else ⟨backSource tc Δ w,
          hsub ((backSource_mem_surviving_or_dup tc Δ htan hbij
            (spec.not_dup_surviving w hw)).resolve_right hd)⟩)
        ⟨w, hsub hw⟩ := by
    intro w hw
    have hwnd : ¬ IsCentralDup tc Δ w := spec.not_dup_surviving w hw
    rw [influences_iff_dependsOnCoord]
    have hfun : (fun x ↦ N.net x ⟨w, hsub hw⟩) = fun x ↦
        ((if hd : IsCentralDup tc Δ (backSource tc Δ w) then
            (chainEquiv tc Δ hbij (rep ⟨backSource tc Δ w, hd⟩).val).symm.trans
              (chainEquiv tc Δ hbij (backSource tc Δ w))
          else Equiv.refl A).trans (chainEquiv tc Δ hbij w))
          (x (if hd : IsCentralDup tc Δ (backSource tc Δ w) then
            rep ⟨backSource tc Δ w, hd⟩
          else ⟨backSource tc Δ w,
            hsub ((backSource_mem_surviving_or_dup tc Δ htan hbij hwnd).resolve_right hd)⟩)) :=
      funext (hnoncent ⟨w, hsub hw⟩ hwnd)
    rw [hfun]
    exact (dependsOnCoord_comp_eval (hnc_A _) _ _).mpr rfl
  constructor
  · intro s hs
    have hs_nd := spec.not_dup_surviving s hs
    have hs_split := hs
    rw [mem_survivingNonCentral_iff] at hs_split
    rcases hs_split with hst | ⟨i, hsb⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
      by_cases hnext : j + 1 < (survivingTangentTail tc Δ).length
      · have hw : (survivingTangentTail tc Δ)[j + 1]'hnext ∈ survivingNonCentral tc Δ :=
          (mem_survivingNonCentral_iff tc Δ _).mpr (Or.inl (List.getElem_mem hnext))
        have hinf := hsurv_inf _ hw
        have hbs := spec.tangent_succ_src j hnext
        refine ⟨⟨_, hsub hw⟩, ?_⟩
        simpa [hbs, hs_nd] using hinf
      · have ht_ne : survivingTangentTail tc Δ ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hslast : (survivingTangentTail tc Δ)[j]'hj =
            (survivingTangentTail tc Δ).getLast ht_ne := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        have hlast_nd : ¬ IsCentralDup tc Δ ((survivingTangentTail tc Δ).getLast ht_ne) := by
          rw [← hslast]; exact hs_nd
        let i0 : Fin tc.numCycles := ⟨0, tc.numCycles_pos⟩
        by_cases hb0 : survivingBranch tc Δ i0 = []
        · have hcs0 := spec.centralSrc_spec i0
          simp only [hb0, ht_ne, ↓reduceDIte] at hcs0
          refine ⟨r_any, (hr_inf _).mpr ⟨i0, ?_⟩⟩
          simp [hcs0, hslast, hlast_nd]
        · have hb0_pos : 0 < (survivingBranch tc Δ i0).length := List.length_pos_of_ne_nil hb0
          have hw : (survivingBranch tc Δ i0)[0]'hb0_pos ∈ survivingNonCentral tc Δ := by
            rw [mem_survivingNonCentral_iff]
            exact Or.inr ⟨i0, List.getElem_mem hb0_pos⟩
          have hinf := hsurv_inf _ hw
          have hbs := spec.branch_head_src i0 hb0_pos
          simp only [ht_ne, ↓reduceDIte] at hbs
          refine ⟨⟨_, hsub hw⟩, ?_⟩
          simpa [hbs, hslast, hlast_nd] using hinf
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsb
      by_cases hnext : j + 1 < (survivingBranch tc Δ i).length
      · have hw : (survivingBranch tc Δ i)[j + 1]'hnext ∈ survivingNonCentral tc Δ := by
          rw [mem_survivingNonCentral_iff]
          exact Or.inr ⟨i, List.getElem_mem hnext⟩
        have hinf := hsurv_inf _ hw
        have hbs := spec.branch_succ_src i j hnext
        refine ⟨⟨_, hsub hw⟩, ?_⟩
        simpa [hbs, hs_nd] using hinf
      · have hb_ne : survivingBranch tc Δ i ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hslast : (survivingBranch tc Δ i)[j]'hj = (survivingBranch tc Δ i).getLast hb_ne := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        have hlast_nd : ¬ IsCentralDup tc Δ ((survivingBranch tc Δ i).getLast hb_ne) := by
          rw [← hslast]; exact hs_nd
        have hcs := spec.centralSrc_spec i
        simp only [hb_ne, ↓reduceDIte] at hcs
        refine ⟨r_any, (hr_inf _).mpr ⟨i, ?_⟩⟩
        simp [hcs, hslast, hlast_nd]
  · by_cases ht : survivingTangentTail tc Δ = []
    · let i0 : Fin tc.numCycles := ⟨0, tc.numCycles_pos⟩
      by_cases hb0 : survivingBranch tc Δ i0 = []
      · have hcs0 := spec.centralSrc_spec i0
        simp only [hb0, ht, ↓reduceDIte] at hcs0
        refine ⟨rep ⟨centralSrc tc Δ i0, hcs0⟩, hrep_dup _, r_any, (hr_inf _).mpr ⟨i0, ?_⟩⟩
        simp [hcs0]
      · have hb0_pos : 0 < (survivingBranch tc Δ i0).length := List.length_pos_of_ne_nil hb0
        have hw : (survivingBranch tc Δ i0)[0]'hb0_pos ∈ survivingNonCentral tc Δ := by
          rw [mem_survivingNonCentral_iff]
          exact Or.inr ⟨i0, List.getElem_mem hb0_pos⟩
        have hdup := spec.branch_head_src i0 hb0_pos
        simp only [ht, ↓reduceDIte] at hdup
        have hinf := hsurv_inf _ hw
        refine ⟨rep ⟨backSource tc Δ ((survivingBranch tc Δ i0)[0]'hb0_pos), hdup⟩,
          hrep_dup _, ⟨_, hsub hw⟩, ?_⟩
        simpa [hdup] using hinf
    · have ht_pos : 0 < (survivingTangentTail tc Δ).length := List.length_pos_of_ne_nil ht
      have hw : (survivingTangentTail tc Δ)[0]'ht_pos ∈ survivingNonCentral tc Δ :=
        (mem_survivingNonCentral_iff tc Δ _).mpr (Or.inl (List.getElem_mem ht_pos))
      have hdup := spec.tangent_head_src ht_pos
      have hinf := hsurv_inf _ hw
      refine ⟨rep ⟨backSource tc Δ ((survivingTangentTail tc Δ)[0]'ht_pos), hdup⟩,
        hrep_dup _, ⟨_, hsub hw⟩, ?_⟩
      simpa [hdup] using hinf

/-- Every `AlgoTCRedStep` preserves `AlgoTCInv`. -/
theorem algoTCInv_step {S : Type u} {A : Type v} [Finite S] [Finite A] [Nontrivial A]
    [DecidableEq S] {F : AutomataNetwork S A} (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S)
    (htan : tc.tangentLtCount Δ = tc.tangentLength ∨
      ∀ i : Fin tc.numCycles, Δ.blockIdx (tc.branchFirst i) ≤ Δ.blockIdx tc.tangentEnd)
    (hbare : ∀ i j : Fin tc.numCycles,
      tc.branchLtCount Δ i = (tc.branches i).length →
      tc.branchLtCount Δ j = (tc.branches j).length → i = j)
    {hbij : tc.IsNonCentralBijective} (spec : ContractedSpec tc Δ hbij)
    (hsurj : Function.Surjective (fun x : S → A ↦ F x tc.central))
    {a₀ : A} {N₁ N₂ : SubNetwork S A}
    (hinv : AlgoTCInv tc Δ htan hbij spec a₀ N₁) (hstep : AlgoTCRedStep N₁ N₂) :
    AlgoTCInv tc Δ htan hbij spec a₀ N₂ := by
  classical
  rcases hinv with ⟨hsub, hdup_ex, rep, hrep_dup, hrep_self, hcent, hnoncent⟩
  have ⟨hsurv_out, r₀, hr₀_dup, w₀, hr₀_out⟩ :=
    algoTCInv_outNeighbors tc Δ htan hbare spec hsurj hsub hdup_ex rep hrep_dup hcent hnoncent
  have hnc_A : ∀ (e : A ≃ A), ∃ a₁ a₂ : A, e a₁ ≠ e a₂ := by
    intro e
    obtain ⟨a₁, a₂, hne⟩ := exists_pair_ne A
    exact ⟨a₁, a₂, fun h ↦ hne (e.injective h)⟩
  have hnoncent_in1 : ∀ (u : N₁.carrier), ¬ IsCentralDup tc Δ u.val →
      ∃ w : N₁.carrier, ∃ e : A ≃ A, ∀ x, N₁.net x u = e (x w) := by
    intro u hu
    exact ⟨_, _, hnoncent u hu⟩
  cases hstep with
  | delete u b₀ hno =>
    have hu_not_surv : u.val ∉ survivingNonCentral tc Δ := by
      intro hmem
      obtain ⟨w, hw⟩ := hsurv_out u.val hmem
      exact hno w hw
    have hu_ne_r0 : u ≠ r₀ := fun h ↦ hno w₀ (h ▸ hr₀_out)
    have hnot_rep_cs : ∀ (i : Fin tc.numCycles) (hd : IsCentralDup tc Δ (centralSrc tc Δ i)),
        rep ⟨centralSrc tc Δ i, hd⟩ ≠ u := by
      intro i hd heq
      have hinf := (algoTCInv_central_influences_and_surj tc Δ htan hbare spec hsurj hsub rep
        hrep_dup (hcent r₀ hr₀_dup)).1 u
      exact hno r₀ (hinf.mpr ⟨i, by simp [hd, heq]⟩)
    have hnot_rep_bs : ∀ (w : N₁.carrier) (hw : ¬ IsCentralDup tc Δ w.val)
        (hd : IsCentralDup tc Δ (backSource tc Δ w.val)),
        rep ⟨backSource tc Δ w.val, hd⟩ ≠ u := by
      intro w hw hd heq
      have hfn : (fun x ↦ N₁.net x w) = fun x ↦
          (((chainEquiv tc Δ hbij u.val).symm.trans
            (chainEquiv tc Δ hbij (backSource tc Δ w.val))).trans
              (chainEquiv tc Δ hbij w.val)) (x u) := by
        funext x
        have hx := hnoncent w hw x
        simp only [hd, ↓reduceDIte, heq] at hx
        exact hx
      have hinf : Influences N₁.net u w := by
        rw [influences_iff_dependsOnCoord, hfn]
        exact (dependsOnCoord_comp_eval (hnc_A _) u u).mpr rfl
      exact hno w hinf
    have hsub' : survivingNonCentral tc Δ ⊆ (N₁.deleteStep u b₀).carrier := by
      intro s hs
      simp only [SubNetwork.deleteStep_carrier, Finset.mem_erase]
      exact ⟨fun heq ↦ hu_not_surv (heq ▸ hs), hsub hs⟩
    let r₀' : (N₁.deleteStep u b₀).carrier :=
      ⟨r₀.val, Finset.mem_erase.mpr ⟨fun h ↦ hu_ne_r0 (Subtype.ext h.symm), r₀.property⟩⟩
    let rep' : { s : S // IsCentralDup tc Δ s } → (N₁.deleteStep u b₀).carrier := fun s ↦
      if h : (rep s).val = u.val then r₀'
      else ⟨(rep s).val, Finset.mem_erase.mpr ⟨h, (rep s).property⟩⟩
    refine ⟨hsub', ⟨r₀', hr₀_dup⟩, rep', ?_, ?_, ?_, ?_⟩
    · intro s
      dsimp [rep']
      split_ifs
      · exact hr₀_dup
      · exact hrep_dup s
    · intro w hw
      have hwmem : w.val ∈ N₁.carrier := Finset.mem_of_mem_erase w.property
      have hwne : w.val ≠ u.val := (Finset.mem_erase.mp w.property).1
      dsimp [rep']
      have hs := hrep_self ⟨w.val, hwmem⟩ hw
      simp only [hs, hwne, ↓reduceDIte]
    · intro w hw y
      rw [SubNetwork.deleteStep_net]
      rw [hcent ⟨w.val, Finset.mem_of_mem_erase w.property⟩ hw]
      congr 1
      apply eq_of_eq_on_influences
      intro s hs
      obtain ⟨i, rfl⟩ := (tc.influences_central_iff s).mp hs
      have hex : ∃ j : Fin tc.numCycles, tc.branchLast i = tc.branchLast j := ⟨i, rfl⟩
      have hch : hex.choose = i := (tc.branchLast_injective hex.choose_spec).symm
      simp only [hex, ↓reduceDIte, hch]
      by_cases hd : IsCentralDup tc Δ (centralSrc tc Δ i)
      · have hne_u : (rep ⟨centralSrc tc Δ i, hd⟩).val ≠ u.val :=
          fun h ↦ hnot_rep_cs i hd (Subtype.ext h)
        have hr' : rep' ⟨centralSrc tc Δ i, hd⟩ =
            ⟨(rep ⟨centralSrc tc Δ i, hd⟩).val,
              Finset.mem_erase.mpr ⟨hne_u, (rep ⟨centralSrc tc Δ i, hd⟩).property⟩⟩ := by
          simp only [rep', hne_u, ↓reduceDIte]
        simp only [hd, ↓reduceDIte, hne_u, hr', Equiv.trans_apply]
      · have hne_u : centralSrc tc Δ i ≠ u.val :=
          fun h ↦ hu_not_surv (h ▸ (centralSrc_mem_surviving_or_dup tc Δ spec i).resolve_right hd)
        simp only [hd, ↓reduceDIte, hne_u, Equiv.trans_apply]
    · intro w hw y
      rw [SubNetwork.deleteStep_net]
      rw [hnoncent ⟨w.val, Finset.mem_of_mem_erase w.property⟩ hw]
      by_cases hd : IsCentralDup tc Δ (backSource tc Δ w.val)
      · have hne_u : (rep ⟨backSource tc Δ w.val, hd⟩).val ≠ u.val :=
          fun h ↦ hnot_rep_bs ⟨w.val, Finset.mem_of_mem_erase w.property⟩ hw hd (Subtype.ext h)
        have hr' : rep' ⟨backSource tc Δ w.val, hd⟩ =
            ⟨(rep ⟨backSource tc Δ w.val, hd⟩).val,
              Finset.mem_erase.mpr ⟨hne_u, (rep ⟨backSource tc Δ w.val, hd⟩).property⟩⟩ := by
          simp only [rep', hne_u, ↓reduceDIte]
        simp only [hd, ↓reduceDIte, hne_u, hr', Equiv.trans_apply]
      · have hne_u : backSource tc Δ w.val ≠ u.val :=
          fun h ↦ hu_not_surv
            (h ▸ (backSource_mem_surviving_or_dup tc Δ htan hbij hw).resolve_right hd)
        simp only [hd, ↓reduceDIte, hne_u, Equiv.trans_apply]
  | mergeDelete u v g huv heq hmult =>
    have hnot_mult_noncent : ∀ (w : N₁.carrier), ¬ IsCentralDup tc Δ w.val →
        ¬ HasMultipleInNeighbors N₁.net w := by
      intro w hw ⟨z₁, z₂, hz12, h1, h2⟩
      obtain ⟨z, e, hz⟩ := hnoncent_in1 w hw
      have hfn : (fun x ↦ N₁.net x w) = fun x ↦ e (x z) := funext hz
      rw [influences_iff_dependsOnCoord, hfn] at h1 h2
      exact hz12 (((dependsOnCoord_comp_eval (hnc_A e) z₁ z).mp h1).trans
        ((dependsOnCoord_comp_eval (hnc_A e) z₂ z).mp h2).symm)
    have hnot_mixed : ∀ (c w : N₁.carrier), IsCentralDup tc Δ c.val → ¬ IsCentralDup tc Δ w.val →
        HasMultipleInNeighbors N₁.net c →
        (¬ ∃ g' : A → A, ∀ x, N₁.net x c = g' (N₁.net x w)) ∧
        (¬ ∃ g' : A → A, ∀ x, N₁.net x w = g' (N₁.net x c)) := by
      intro c w _ hw ⟨z₁, z₂, hz12, h1, h2⟩
      obtain ⟨z, e, hz⟩ := hnoncent_in1 w hw
      have hfn_w : (fun x ↦ N₁.net x w) = fun x ↦ e (x z) := funext hz
      constructor
      · rintro ⟨g', hg'⟩
        have h1w : Influences N₁.net z₁ w := by
          rcases influences_iff_exists_diff.mp h1 with ⟨x, x', hdiff, hne⟩
          rw [hg' x, hg' x'] at hne
          exact influences_iff_exists_diff.mpr ⟨x, x', hdiff, fun h ↦ hne (congrArg g' h)⟩
        have h2w : Influences N₁.net z₂ w := by
          rcases influences_iff_exists_diff.mp h2 with ⟨x, x', hdiff, hne⟩
          rw [hg' x, hg' x'] at hne
          exact influences_iff_exists_diff.mpr ⟨x, x', hdiff, fun h ↦ hne (congrArg g' h)⟩
        rw [influences_iff_dependsOnCoord, hfn_w] at h1w h2w
        exact hz12 (((dependsOnCoord_comp_eval (hnc_A e) z₁ z).mp h1w).trans
          ((dependsOnCoord_comp_eval (hnc_A e) z₂ z).mp h2w).symm)
      · rintro ⟨g', hg'⟩
        have hg'_surj : Function.Surjective g' := by
          intro b
          let x : N₁.carrier → A := fun _ ↦ e.symm b
          refine ⟨N₁.net x c, ?_⟩
          rw [← hg' x, hz x]; simp [x]
        have hg'_inj : Function.Injective g' := Finite.injective_iff_surjective.mpr hg'_surj
        have h1w : Influences N₁.net z₁ w := by
          rcases influences_iff_exists_diff.mp h1 with ⟨x, x', hdiff, hne⟩
          exact influences_iff_exists_diff.mpr ⟨x, x', hdiff, fun h ↦ by
            rw [hg' x, hg' x'] at h; exact hne (hg'_inj h)⟩
        have h2w : Influences N₁.net z₂ w := by
          rcases influences_iff_exists_diff.mp h2 with ⟨x, x', hdiff, hne⟩
          exact influences_iff_exists_diff.mpr ⟨x, x', hdiff, fun h ↦ by
            rw [hg' x, hg' x'] at h; exact hne (hg'_inj h)⟩
        rw [influences_iff_dependsOnCoord, hfn_w] at h1w h2w
        exact hz12 (((dependsOnCoord_comp_eval (hnc_A e) z₁ z).mp h1w).trans
          ((dependsOnCoord_comp_eval (hnc_A e) z₂ z).mp h2w).symm)
    have hdup_u : IsCentralDup tc Δ u.val := by
      by_contra hndu
      have hmv : HasMultipleInNeighbors N₁.net v := hmult.resolve_left (hnot_mult_noncent u hndu)
      have hdup_v : IsCentralDup tc Δ v.val := by
        by_contra hndv; exact hnot_mult_noncent v hndv hmv
      exact (hnot_mixed v u hdup_v hndu hmv).2 ⟨g, heq⟩
    have hdup_v : IsCentralDup tc Δ v.val := by
      by_contra hndv
      have hmu : HasMultipleInNeighbors N₁.net u := hmult.resolve_right (hnot_mult_noncent v hndv)
      exact (hnot_mixed u v hdup_u hndv hmu).1 ⟨g, heq⟩
    have hv_surj := (algoTCInv_central_influences_and_surj tc Δ htan hbare spec hsurj hsub rep
      hrep_dup (hcent v hdup_v)).2
    have hg_eq : ∀ b : A,
        g b = ((chainEquiv tc Δ hbij v.val).symm.trans (chainEquiv tc Δ hbij u.val)) b := by
      intro b
      obtain ⟨x, hx⟩ := hv_surj b
      dsimp only at hx
      rw [← hx, ← heq x, hcent u hdup_u x, hcent v hdup_v x]
      simp
    have hu_not_surv : u.val ∉ survivingNonCentral tc Δ :=
      fun hmem ↦ spec.not_dup_surviving u.val hmem hdup_u
    have hsub' : survivingNonCentral tc Δ ⊆ (N₁.mergeDeleteStep u v g huv).carrier := by
      intro s hs
      simp only [SubNetwork.mergeDeleteStep_carrier, Finset.mem_erase]
      exact ⟨fun heq ↦ hu_not_surv (heq ▸ hs), hsub hs⟩
    let v' : (N₁.mergeDeleteStep u v g huv).carrier :=
      ⟨v.val, Finset.mem_erase.mpr ⟨fun h ↦ huv (Subtype.ext h.symm), v.property⟩⟩
    let rep' : { s : S // IsCentralDup tc Δ s } → (N₁.mergeDeleteStep u v g huv).carrier :=
      fun s ↦
        if h : (rep s).val = u.val then v'
        else ⟨(rep s).val, Finset.mem_erase.mpr ⟨h, (rep s).property⟩⟩
    have hlift_dup : ∀ (s : { s : S // IsCentralDup tc Δ s })
        (y : (N₁.mergeDeleteStep u v g huv).carrier → A),
        ((chainEquiv tc Δ hbij (rep s).val).symm.trans (chainEquiv tc Δ hbij s.val))
            (SubNetwork.liftMerge u v g huv y (rep s)) =
          ((chainEquiv tc Δ hbij (rep' s).val).symm.trans (chainEquiv tc Δ hbij s.val))
            (y (rep' s)) := by
      intro s y
      by_cases hru : (rep s).val = u.val
      · rw [SubNetwork.liftMerge_self g huv y hru, hg_eq]
        have hr' : rep' s = v' := by simp only [rep', hru, ↓reduceDIte]
        rw [hr']
        change (chainEquiv tc Δ hbij s.val)
            ((chainEquiv tc Δ hbij (rep s).val).symm
              ((chainEquiv tc Δ hbij u.val) ((chainEquiv tc Δ hbij v.val).symm (y v')))) =
          (chainEquiv tc Δ hbij s.val) ((chainEquiv tc Δ hbij v'.val).symm (y v'))
        rw [hru]
        simp [v']
      · rw [SubNetwork.liftMerge_of_ne g huv y hru]
        have hr' : rep' s = ⟨(rep s).val, Finset.mem_erase.mpr ⟨hru, (rep s).property⟩⟩ := by
          simp only [rep', hru, ↓reduceDIte]
        rw [hr']
        rfl
    refine ⟨hsub', ⟨v', hdup_v⟩, rep', ?_, ?_, ?_, ?_⟩
    · intro s
      dsimp [rep']
      split_ifs
      · exact hdup_v
      · exact hrep_dup s
    · intro w hw
      have hwmem : w.val ∈ N₁.carrier := Finset.mem_of_mem_erase w.property
      have hwne : w.val ≠ u.val := (Finset.mem_erase.mp w.property).1
      dsimp [rep']
      have hs := hrep_self ⟨w.val, hwmem⟩ hw
      simp only [hs, hwne, ↓reduceDIte]
    · intro w hw y
      rw [SubNetwork.mergeDeleteStep_net]
      rw [hcent ⟨w.val, Finset.mem_of_mem_erase w.property⟩ hw]
      congr 1
      apply eq_of_eq_on_influences
      intro s hs
      obtain ⟨i, rfl⟩ := (tc.influences_central_iff s).mp hs
      have hex : ∃ j : Fin tc.numCycles, tc.branchLast i = tc.branchLast j := ⟨i, rfl⟩
      have hch : hex.choose = i := (tc.branchLast_injective hex.choose_spec).symm
      simp only [hex, ↓reduceDIte, hch]
      by_cases hd : IsCentralDup tc Δ (centralSrc tc Δ i)
      · simp only [hd, ↓reduceDIte, Equiv.trans_apply]
        exact congrArg (centralEquiv tc Δ hbij i) (hlift_dup ⟨centralSrc tc Δ i, hd⟩ y)
      · have hne_u : centralSrc tc Δ i ≠ u.val :=
          fun h ↦ hu_not_surv (h ▸ (centralSrc_mem_surviving_or_dup tc Δ spec i).resolve_right hd)
        simp only [hd, ↓reduceDIte, Equiv.trans_apply, Equiv.refl_apply]
        congr 1
        exact SubNetwork.liftMerge_of_ne g huv y
          (k := ⟨centralSrc tc Δ i,
            hsub ((centralSrc_mem_surviving_or_dup tc Δ spec i).resolve_right hd)⟩) hne_u
    · intro w hw y
      rw [SubNetwork.mergeDeleteStep_net]
      rw [hnoncent ⟨w.val, Finset.mem_of_mem_erase w.property⟩ hw]
      by_cases hd : IsCentralDup tc Δ (backSource tc Δ w.val)
      · simp only [hd, ↓reduceDIte, Equiv.trans_apply]
        exact congrArg (chainEquiv tc Δ hbij w.val) (hlift_dup ⟨backSource tc Δ w.val, hd⟩ y)
      · have hne_u : backSource tc Δ w.val ≠ u.val :=
          fun h ↦ hu_not_surv
            (h ▸ (backSource_mem_surviving_or_dup tc Δ htan hbij hw).resolve_right hd)
        simp only [hd, ↓reduceDIte, Equiv.trans_apply, Equiv.refl_apply]
        congr 1
        exact SubNetwork.liftMerge_of_ne g huv y
          (k := ⟨backSource tc Δ w.val,
            hsub ((backSource_mem_surviving_or_dup tc Δ htan hbij hw).resolve_right hd)⟩) hne_u

/-- `AlgoTCInv` is preserved along any `AlgoTCRedReach` sequence. -/
theorem algoTCInv_reach {S : Type u} {A : Type v} [Finite S] [Finite A] [Nontrivial A]
    [DecidableEq S] {F : AutomataNetwork S A} (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S)
    (htan : tc.tangentLtCount Δ = tc.tangentLength ∨
      ∀ i : Fin tc.numCycles, Δ.blockIdx (tc.branchFirst i) ≤ Δ.blockIdx tc.tangentEnd)
    (hbare : ∀ i j : Fin tc.numCycles,
      tc.branchLtCount Δ i = (tc.branches i).length →
      tc.branchLtCount Δ j = (tc.branches j).length → i = j)
    {hbij : tc.IsNonCentralBijective} (spec : ContractedSpec tc Δ hbij)
    (hsurj : Function.Surjective (fun x : S → A ↦ F x tc.central))
    {a₀ : A} {N₁ N₂ : SubNetwork S A}
    (hinv : AlgoTCInv tc Δ htan hbij spec a₀ N₁) (hreach : AlgoTCRedReach N₁ N₂) :
    AlgoTCInv tc Δ htan hbij spec a₀ N₂ :=
  algoTCRedReach_induction hinv
    (fun _ hstep ih ↦ algoTCInv_step tc Δ htan hbare spec hsurj ih hstep) hreach

end Papers.arxiv_2304_13550

end
