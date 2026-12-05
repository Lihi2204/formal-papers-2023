module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark de Berg, Andrés López Martínez, Frits
   Spieksma, "Finding Diverse Minimum s-t Cuts", arXiv:2303.07290,
   https://arxiv.org/abs/2303.07290. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07290.HardnessBalanced
public import Papers.arxiv_2303_07290.Lattice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith

/-!
# Section 5.2 (Part 1): NP-Hardness of `2-Fixed 3-DMC` on Bipartite `s`–`t` Graphs (Lemma 5.3)

Self-contained polynomial-time reduction under standard Lean axioms establishing **Lemma 5.3**
(`lemma_5_3_bipartiteTwoFixed3DMC_npHard`, `lemma_5_3_twoFixed3DMC_npHard`), together with the
shared bipartite `s`–`t` cut analysis and unified vertex-cover shifting lemma reused in Theorem 5.4
(`HardnessMinDMC.lean`).

## Main definitions

* `halfUnary`, `hasDiagEdges`: unary halving and diagonal-matching test in polynomial time.
* `bipartiteSTDigraph`, `bipartiteSTEA`, `bipartiteSTEB`, `balancedToTwoFixed3DMC`.

## Main results

* `balanced_cover_of_bipartite_cut_bounds`, `bipartite_cut_of_balanced_cover`: unified shifting
  correspondence between balanced minimum vertex covers and minimum `s`–`t` cuts of a matched
  bipartite `s`–`t` graph.
* `lemma_5_3_bipartiteTwoFixed3DMC_npHard`, `lemma_5_3_twoFixed3DMC_npHard`: **Lemma 5.3**.
-/

public section

namespace Papers.arxiv_2303_07290

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Reusable Polynomial-Time Unary Helpers -/

/-- Exact unary floor-halving `m / 2` computed via
`((List.range m).filter (2 * i + 1 < m)).length`. -/
def halfUnary (m : ℕ) : ℕ :=
  ((List.range m).filter fun i => decide (2 * i + 1 < m)).length

theorem halfUnary_eq (m : ℕ) : halfUnary m = m / 2 := by
  unfold halfUnary
  have hnod : ((List.range m).filter fun i => decide (2 * i + 1 < m)).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnod]
  have heq : ((List.range m).filter fun i => decide (2 * i + 1 < m)).toFinset =
      (List.range (m / 2)).toFinset := by
    ext i
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
    omega
  rw [heq, List.toFinset_card_of_nodup List.nodup_range, List.length_range]

theorem computableInPolyTime_halfUnary :
    ComputableInPolyTime halfUnary encUnary encUnary := by
  have hfilt : ComputableInPolyTime
      (fun m : ℕ => (List.range m).filter fun i => decide (2 * i + 1 < m))
      encUnary (encList encUnary) := by
    refine filterWithInput (encA := encUnary) (by fun_prop) ?_
    have hm : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encUnary) encUnary :=
      by fun_prop
    have hi : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encUnary) encUnary :=
      by fun_prop
    exact unary_lt' (unary_add' (unary_mul' (const 2) hi) (const 1)) hm
  have h := (length_list encUnary).comp hfilt
  convert h using 1
  rfl

/-- Check in polynomial time whether every diagonal pair `(i, i)` for `i < m` belongs to `E0`. -/
def hasDiagEdges (m : ℕ) (E0 : List (ℕ × ℕ)) : Bool :=
  ((List.range m).filter fun i => decide ((i, i) ∈ E0)).length == m

theorem hasDiagEdges_eq_true_iff (m : ℕ) (E0 : List (ℕ × ℕ)) :
    hasDiagEdges m E0 = true ↔ ∀ i < m, (i, i) ∈ E0 := by
  unfold hasDiagEdges
  rw [beq_iff_eq]
  have hle : ((List.range m).filter fun i => decide ((i, i) ∈ E0)).length ≤ (List.range m).length :=
    List.length_filter_le _ _
  rw [List.length_range] at hle
  constructor
  · intro heq i hi
    have hnod : ((List.range m).filter fun i => decide ((i, i) ∈ E0)).Nodup :=
      List.nodup_range.filter _
    have hsub : ((List.range m).filter fun i => decide ((i, i) ∈ E0)).toFinset ⊆
        (List.range m).toFinset := fun x hx =>
      List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hx)).1
    have hfin := Finset.eq_of_subset_of_card_le hsub (by
      rw [List.toFinset_card_of_nodup hnod, List.toFinset_card_of_nodup List.nodup_range,
        List.length_range, heq])
    have hmem : i ∈ ((List.range m).filter fun i => decide ((i, i) ∈ E0)).toFinset := by
      rw [hfin, List.mem_toFinset, List.mem_range]; exact hi
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hmem)).2
  · intro hall
    have hfeq : (List.range m).filter (fun i => decide ((i, i) ∈ E0)) = List.range m :=
      List.filter_eq_self.mpr fun i hi => decide_eq_true (hall i (List.mem_range.mp hi))
    rw [hfeq, List.length_range]

theorem computableInPolyTime_hasDiagEdges :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => hasDiagEdges p.1 p.2)
      (encPair encUnary (encList (encPair encUnary encUnary))) encBool := by
  let encP := encPair encUnary (encList (encPair encUnary encUnary))
  let encZ := encPair encP encUnary
  have hm : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => p.1) encP encUnary := by fun_prop
  have hfilt : ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) => (List.range p.1).filter fun i => decide ((i, i) ∈ p.2))
      encP (encList encUnary) := by
    refine filterWithInput (encA := encUnary) (by fun_prop) ?_
    have hi : ComputableInPolyTime (fun z : (ℕ × List (ℕ × ℕ)) × ℕ => z.2) encZ encUnary := by
      fun_prop
    have hE : ComputableInPolyTime (fun z : (ℕ × List (ℕ × ℕ)) × ℕ => z.1.2)
        encZ (encList (encPair encUnary encUnary)) := by fun_prop
    exact decide_mem (encA := encPair encUnary encUnary) hE (hi.prod hi)
  have h := unary_beq ((length_list encUnary).comp hfilt) hm
  convert h using 1
  rfl

/-! ### Unified Combinatorics of Normalized Bipartite Graphs and Cuts -/

/-- Lift balanced minimum vertex cover existence between `G : BipartiteGraph` (with canonical
diagonal matching) and its normalized `(Fin m, normBipartiteEdges G)` representation. -/
theorem canonicalBalanced_iff_fin {G : BipartiteGraph}
    (hmEq : (distinctList G.leftVerts).length = (distinctList G.rightVerts).length)
    (hdiag : ∀ i < (distinctList G.leftVerts).length, (i, i) ∈ normBipartiteEdges G) :
    G ∈ BalancedMinVCMB ↔
      ∃ (CA0 CB0 : Finset (Fin (distinctList G.leftVerts).length)),
        (∀ i j : Fin (distinctList G.leftVerts).length,
          (i.1, j.1) ∈ normBipartiteEdges G → i ∈ CA0 ∨ j ∈ CB0) ∧
        CA0.card + CB0.card = (distinctList G.leftVerts).length ∧
        CA0.card = CB0.card := by
  classical
  set A := distinctList G.leftVerts
  set B := distinctList G.rightVerts
  set m := A.length
  set E0 := normBipartiteEdges G
  have hnodA : A.Nodup := nodup_distinctList G.leftVerts
  have hnodB : B.Nodup := nodup_distinctList G.rightVerts
  let eA : Fin m ≃ {a // a ∈ G.leftVerts} :=
    (hnodA.getEquiv _).trans (Equiv.subtypeEquivRight fun _ => mem_distinctList)
  let eB : Fin m ≃ {b // b ∈ G.rightVerts} :=
    (finCongr hmEq).trans
      ((hnodB.getEquiv _).trans (Equiv.subtypeEquivRight fun _ => mem_distinctList))
  have hedge_equiv : ∀ (i j : Fin m), (i.1, j.1) ∈ E0 ↔ ((eA i).1, (eB j).1) ∈ G.edges := by
    intro i j
    rw [mem_normBipartiteEdges]
    constructor
    · rintro ⟨_, _, h⟩; exact h
    · intro h; exact ⟨i.2, hmEq ▸ j.2, h⟩
  have hmG : G.HasPerfectMatching := by
    refine ⟨eA.symm.trans eB, fun a => ?_⟩
    have := (hedge_equiv (eA.symm a) (eA.symm a)).mp (hdiag (eA.symm a).1 (eA.symm a).2)
    simpa using this
  rw [mem_BalancedMinVCMB]
  simp only [hmG, true_and]
  constructor
  · rintro ⟨CA, CB, hmin, hbal⟩
    obtain ⟨hcov, hsum⟩ := (BipartiteGraph.isMinVertexCover_iff_of_matching hmG).mp hmin
    rw [← length_distinctList G.leftVerts] at hsum
    let CA0 : Finset (Fin m) := Finset.univ.filter fun i => (eA i).1 ∈ CA
    let CB0 : Finset (Fin m) := Finset.univ.filter fun j => (eB j).1 ∈ CB
    have hCA0 : CA0.card = CA.card := by
      refine Finset.card_bij (fun i _ => (eA i).1)
        (fun i hi => (Finset.mem_filter.mp hi).2)
        (fun i₁ _ i₂ _ h => eA.injective (Subtype.ext h)) fun v hv =>
          ⟨eA.symm ⟨v, List.mem_toFinset.mp (hcov.1 hv)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hv⟩, by simp⟩
    have hCB0 : CB0.card = CB.card := by
      refine Finset.card_bij (fun j _ => (eB j).1)
        (fun j hj => (Finset.mem_filter.mp hj).2)
        (fun j₁ _ j₂ _ h => eB.injective (Subtype.ext h)) fun v hv =>
          ⟨eB.symm ⟨v, List.mem_toFinset.mp (hcov.2.1 hv)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hv⟩, by simp⟩
    refine ⟨CA0, CB0, fun i j hij => ?_, by dsimp only [m, A]; omega, by omega⟩
    rcases hcov.2.2 _ (eA i).2 _ (eB j).2 ((hedge_equiv i j).mp hij) with h1 | h2
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  · rintro ⟨CA0, CB0, hcov0, hsum, hbal⟩
    let CA : Finset ℕ := CA0.image fun i => (eA i).1
    let CB : Finset ℕ := CB0.image fun j => (eB j).1
    have hCA : CA.card = CA0.card :=
      Finset.card_image_of_injective _ fun i₁ i₂ h => eA.injective (Subtype.ext h)
    have hCB : CB.card = CB0.card :=
      Finset.card_image_of_injective _ fun j₁ j₂ h => eB.injective (Subtype.ext h)
    refine ⟨CA, CB, (BipartiteGraph.isMinVertexCover_iff_of_matching hmG).mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩,
      by omega⟩
    · intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact List.mem_toFinset.mpr (eA i).2
    · intro v hv
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      exact List.mem_toFinset.mpr (eB j).2
    · intro u hu v hv huv
      rcases hcov0 _ _ ((hedge_equiv (eA.symm ⟨u, hu⟩) (eB.symm ⟨v, hv⟩)).mpr
          (by simpa using huv)) with h1 | h2
      · exact Or.inl (Finset.mem_image.mpr ⟨eA.symm ⟨u, hu⟩, h1, by simp⟩)
      · exact Or.inr (Finset.mem_image.mpr ⟨eB.symm ⟨v, hv⟩, h2, by simp⟩)
    · rw [← length_distinctList G.leftVerts]; dsimp only [m, A] at hsum; omega

/-- **Unified Shifting Lemma** (shared by Lemma 5.3 and Theorem 5.4): given a diagonal-matched
bipartite edge relation `E0` on `Fin (2 * h)` and a cut bipartition `(SA, SB)` of `A` and `B`
whose cut size `|A \ SA| + |SB| + |{(i, j) ∈ E0 | i ∈ SA ∧ j ∉ SB}|` equals `2 * h`, if
`|A \ SA| ≤ h` and `|SB| ≤ h`, then `(Fin (2 * h), E0)` admits a balanced minimum vertex cover
`(|CA| = |CB| = h)`. -/
theorem balanced_cover_of_bipartite_cut_bounds {h : ℕ} {E0 : List (ℕ × ℕ)}
    (hdiag : ∀ i < 2 * h, (i, i) ∈ E0)
    (SA SB : Finset (Fin (2 * h)))
    (hcard : (Finset.univ \ SA).card + SB.card +
      ((Finset.univ : Finset (Fin (2 * h) × Fin (2 * h))).filter
        fun p => (p.1.1, p.2.1) ∈ E0 ∧ p.1 ∈ SA ∧ p.2 ∉ SB).card = 2 * h)
    (hA_le : (Finset.univ \ SA).card ≤ h) (hB_le : SB.card ≤ h) :
    ∃ (CA CB : Finset (Fin (2 * h))),
      (∀ i j : Fin (2 * h), (i.1, j.1) ∈ E0 → i ∈ CA ∨ j ∈ CB) ∧
      CA.card + CB.card = 2 * h ∧ CA.card = CB.card := by
  classical
  let CA_cut : Finset (Fin (2 * h)) := Finset.univ \ SA
  let Cross : Finset (Fin (2 * h) × Fin (2 * h)) :=
    Finset.univ.filter fun p => (p.1.1, p.2.1) ∈ E0 ∧ p.1 ∈ SA ∧ p.2 ∉ SB
  let I_mid : Finset (Fin (2 * h)) := Finset.univ.filter fun i => i ∈ SA ∧ i ∉ SB
  -- Diagonal image of `I_mid` sits inside `Cross`.
  have hdiag_sub : I_mid.image (fun i => (i, i)) ⊆ Cross := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hiA, hiB⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiag i.1 i.2, hiA, hiB⟩
  have hmid_le : I_mid.card ≤ Cross.card := by
    have := Finset.card_le_card hdiag_sub
    rwa [Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1] at this
  -- Every `i : Fin (2 * h)` lies in `CA_cut ∪ SB ∪ I_mid`.
  have hcover_univ : (Finset.univ : Finset (Fin (2 * h))) ⊆ (CA_cut ∪ SB) ∪ I_mid := by
    intro i _
    by_cases hA : i ∈ SA
    · by_cases hB : i ∈ SB
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hB)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA, hB⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hA⟩))
  have huniv_le : 2 * h ≤ CA_cut.card + SB.card + I_mid.card := by
    have h1 := Finset.card_le_card hcover_univ
    rw [Finset.card_univ, Fintype.card_fin] at h1
    exact h1.trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hcard' : CA_cut.card + SB.card + Cross.card = 2 * h := hcard
  have hA_le' : CA_cut.card ≤ h := hA_le
  have hmid_eq : I_mid.card = Cross.card := by omega
  have hCross_eq : Cross = I_mid.image (fun i => (i, i)) := by
    apply (Finset.eq_of_subset_of_card_le hdiag_sub _).symm
    rw [Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1, hmid_eq]
  have hsum_eq : CA_cut.card + SB.card + I_mid.card = 2 * h := by omega
  -- `CA_cut` and `I_mid` are disjoint, and `SB` and `I_mid` are disjoint.
  have hdisj_AI : Disjoint CA_cut I_mid := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mp h2).2.1
  have hdisj_BI : Disjoint SB I_mid := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact (Finset.mem_filter.mp h2).2.2 h1
  -- Shift `h - CA_cut.card` elements of `I_mid` to `CA`, and the rest to `CB`.
  obtain ⟨MA, hMA_sub, hMA_card⟩ :=
    Finset.exists_subset_card_eq (s := I_mid) (n := h - CA_cut.card) (by omega)
  let CA : Finset (Fin (2 * h)) := CA_cut ∪ MA
  let CB : Finset (Fin (2 * h)) := SB ∪ (I_mid \ MA)
  have hCA_card : CA.card = h := by
    rw [Finset.card_union_of_disjoint (hdisj_AI.mono_right hMA_sub), hMA_card]
    omega
  have hCB_card : CB.card = h := by
    rw [Finset.card_union_of_disjoint (hdisj_BI.mono_right Finset.sdiff_subset),
      Finset.card_sdiff_of_subset hMA_sub, hMA_card]
    omega
  refine ⟨CA, CB, fun i j hij => ?_, by omega, by omega⟩
  by_cases hiA : i ∈ SA
  · by_cases hjB : j ∈ SB
    · exact Or.inr (Finset.mem_union_left _ hjB)
    · have hp : (i, j) ∈ Cross :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hiA, hjB⟩
      rw [hCross_eq, Finset.mem_image] at hp
      obtain ⟨k, hk, heq⟩ := hp
      have hik : k = i := (Prod.mk.inj heq).1
      have hjk : k = j := (Prod.mk.inj heq).2
      have hkI : i ∈ I_mid := hik ▸ hk
      have hji : j = i := hjk.symm.trans hik
      rw [hji]
      by_cases hkM : i ∈ MA
      · exact Or.inl (Finset.mem_union_right _ hkM)
      · exact Or.inr (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hkI, hkM⟩))
  · exact Or.inl (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiA⟩))

/-- Lower bound on any bipartite `s`–`t` cut when diagonal matching edges `(i, i) ∈ E0` exist. -/
theorem bipartite_cut_card_ge {m : ℕ} {E0 : List (ℕ × ℕ)} (hdiag : ∀ i < m, (i, i) ∈ E0)
    (SA SB : Finset (Fin m)) :
    m ≤ (Finset.univ \ SA).card + SB.card +
      ((Finset.univ : Finset (Fin m × Fin m)).filter
        fun p => (p.1.1, p.2.1) ∈ E0 ∧ p.1 ∈ SA ∧ p.2 ∉ SB).card := by
  classical
  let CA_cut : Finset (Fin m) := Finset.univ \ SA
  let Cross : Finset (Fin m × Fin m) :=
    Finset.univ.filter fun p => (p.1.1, p.2.1) ∈ E0 ∧ p.1 ∈ SA ∧ p.2 ∉ SB
  let I_mid : Finset (Fin m) := Finset.univ.filter fun i => i ∈ SA ∧ i ∉ SB
  have hdiag_sub : I_mid.image (fun i => (i, i)) ⊆ Cross := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hiA, hiB⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiag i.1 i.2, hiA, hiB⟩
  have hmid_le : I_mid.card ≤ Cross.card := by
    have := Finset.card_le_card hdiag_sub
    rwa [Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1] at this
  have hcover : (Finset.univ : Finset (Fin m)) ⊆ (CA_cut ∪ SB) ∪ I_mid := by
    intro i _
    by_cases hA : i ∈ SA
    · by_cases hB : i ∈ SB
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hB)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA, hB⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hA⟩))
  have h1 := Finset.card_le_card hcover
  rw [Finset.card_univ, Fintype.card_fin] at h1
  have h2 := h1.trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  change m ≤ CA_cut.card + SB.card + Cross.card
  omega

/-! ### Bipartite `s`–`t` Digraph Construction (Lemma 5.3) -/

/-- Source-side arcs `E_A = {(0, 2 + i) | i < m}` of the bipartite `s`–`t` graph. -/
def bipartiteSTEA (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).map fun i => (0, 2 + i)

/-- Sink-side arcs `E_B = {(2 + m + j, 1) | j < m}` of the bipartite `s`–`t` graph. -/
def bipartiteSTEB (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).map fun j => (2 + m + j, 1)

/-- Bipartite `s`–`t` digraph `D(m, E0)` on `2 + 2 * m` vertices (`s = 0`, `t = 1`,
`a_i = 2 + i`, `b_j = 2 + m + j`) for normalized edges `E0`. -/
def bipartiteSTDigraph (m : ℕ) (E0 : List (ℕ × ℕ)) : STDigraph :=
  let middle := E0.map fun e => (2 + e.1, 2 + m + e.2)
  ⟨List.range (2 + 2 * m), bipartiteSTEA m ++ bipartiteSTEB m ++ middle, 0, 1⟩

/-- Vertex membership helper for `bipartiteSTDigraph m E0` (preserves `implicit` transparency). -/
theorem mem_bipartiteSTDigraph_verts {m : ℕ} {E0 : List (ℕ × ℕ)} {x : ℕ}
    (hx : x < 2 + 2 * m) : x ∈ (bipartiteSTDigraph m E0).verts :=
  List.mem_range.mpr hx

/-- Helper: exact arc membership in `bipartiteSTDigraph m E0` when `E0 ⊆ [0, m) × [0, m)`. -/
theorem bipartiteSTDigraph_adj_iff {m : ℕ} {E0 : List (ℕ × ℕ)}
    (hE0 : ∀ e ∈ E0, e.1 < m ∧ e.2 < m) (u v : {x // x ∈ (bipartiteSTDigraph m E0).verts}) :
    (bipartiteSTDigraph m E0).toDigraph.Adj u v ↔
      (u.1 = 0 ∧ 2 ≤ v.1 ∧ v.1 < 2 + m) ∨
      (2 + m ≤ u.1 ∧ u.1 < 2 + 2 * m ∧ v.1 = 1) ∨
      (2 ≤ u.1 ∧ u.1 < 2 + m ∧ 2 + m ≤ v.1 ∧ v.1 < 2 + 2 * m ∧
        (u.1 - 2, v.1 - (2 + m)) ∈ E0) := by
  rw [STDigraph.toDigraph_adj]
  simp only [bipartiteSTDigraph, bipartiteSTEA, bipartiteSTEB, List.mem_append, List.mem_map,
    List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ((⟨i, hi, h1, h2⟩ | ⟨j, hj, h1, h2⟩) | ⟨⟨i, j⟩, he, h1, h2⟩)
    · exact Or.inl ⟨h1.symm, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega, h2.symm⟩)
    · obtain ⟨hi, hj⟩ := hE0 _ he
      refine Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega, ?_⟩)
      have hi_eq : u.1 - 2 = i := by omega
      have hj_eq : v.1 - (2 + m) = j := by omega
      rwa [hi_eq, hj_eq]
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, he⟩)
    · exact Or.inl (Or.inl ⟨v.1 - 2, by omega, h1.symm, by omega⟩)
    · exact Or.inl (Or.inr ⟨u.1 - (2 + m), by omega, by omega, h3.symm⟩)
    · exact Or.inr ⟨(u.1 - 2, v.1 - (2 + m)), he, by omega, by omega⟩

/-- Every `bipartiteSTDigraph m E0` with `m ≥ 1`, `E0 ⊆ [0, m)^2`, and diagonal matching
`(i, i) ∈ E0` is a bipartite `s`–`t` graph (`STDigraph.IsBipartiteST`, `main.tex:1099`). -/
theorem bipartiteSTDigraph_isBipartiteST {m : ℕ} {E0 : List (ℕ × ℕ)} (hm : 0 < m)
    (hE0 : ∀ e ∈ E0, e.1 < m ∧ e.2 < m) (hdiag : ∀ i < m, (i, i) ∈ E0) :
    (bipartiteSTDigraph m E0).IsBipartiteST := by
  set D := bipartiteSTDigraph m E0
  have hs : D.s ∈ D.verts := List.mem_range.mpr (by dsimp [D, bipartiteSTDigraph]; omega)
  have ht : D.t ∈ D.verts := List.mem_range.mpr (by dsimp [D, bipartiteSTDigraph]; omega)
  let s' : {v // v ∈ D.verts} := ⟨D.s, hs⟩
  let t' : {v // v ∈ D.verts} := ⟨D.t, ht⟩
  have hlen4 : ∀ p : List {v // v ∈ D.verts}, D.toDigraph.IsDipath s' t' p → p.length = 4 := by
    intro p ⟨_, hhead, hlast, hchain⟩
    match p with
    | [] => simp at hhead
    | [v0] =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      have : (0 : ℕ) = 1 := congrArg Subtype.val (hhead.symm.trans hlast)
      omega
    | [v0, v1] =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
      have hadj : D.toDigraph.Adj v0 v1 := (List.isChain_cons_cons.mp hchain).1
      rw [bipartiteSTDigraph_adj_iff hE0] at hadj
      have hv0 : v0.1 = 0 := congrArg Subtype.val hhead
      have hv1 : v1.1 = 1 := congrArg Subtype.val hlast
      omega
    | [v0, v1, v2] =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
      have h01 : D.toDigraph.Adj v0 v1 := (List.isChain_cons_cons.mp hchain).1
      have h12 : D.toDigraph.Adj v1 v2 :=
        (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hchain).2).1
      rw [bipartiteSTDigraph_adj_iff hE0] at h01 h12
      have hv0 : v0.1 = 0 := congrArg Subtype.val hhead
      have hv2 : v2.1 = 1 := congrArg Subtype.val hlast
      omega
    | [v0, v1, v2, v3] => rfl
    | v0 :: v1 :: v2 :: v3 :: v4 :: rest =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      have h01 := (List.isChain_cons_cons.mp hchain).1
      have hc1 := (List.isChain_cons_cons.mp hchain).2
      have h12 := (List.isChain_cons_cons.mp hc1).1
      have hc2 := (List.isChain_cons_cons.mp hc1).2
      have h23 := (List.isChain_cons_cons.mp hc2).1
      have hc3 := (List.isChain_cons_cons.mp hc2).2
      have h34 := (List.isChain_cons_cons.mp hc3).1
      rw [bipartiteSTDigraph_adj_iff hE0] at h01 h12 h23 h34
      have hv0 : v0.1 = 0 := congrArg Subtype.val hhead
      omega
  -- Construct the explicit `m` internally vertex-disjoint matching paths covering all vertices.
  let P0 : Fin m → List {v // v ∈ D.verts} := fun i =>
    [s', ⟨2 + i.1, mem_bipartiteSTDigraph_verts (by omega)⟩,
      ⟨2 + m + i.1, mem_bipartiteSTDigraph_verts (by omega)⟩, t']
  have hP0_path : ∀ i : Fin m, D.toDigraph.IsDipath s' t' (P0 i) := by
    intro i
    refine ⟨?_, rfl, rfl, ?_⟩
    · simp only [P0, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, not_false_eq_true, and_true, not_or]
      refine ⟨⟨fun h => by
          have := congrArg Subtype.val h; dsimp [s', D, bipartiteSTDigraph] at this; omega,
        fun h => by
          have := congrArg Subtype.val h; dsimp [s', D, bipartiteSTDigraph] at this; omega,
        fun h => by
          have := congrArg Subtype.val h; dsimp [s', t', D, bipartiteSTDigraph] at this; omega⟩,
        ⟨fun h => by have := congrArg Subtype.val h; dsimp only at this; omega,
        fun h => by
          have := congrArg Subtype.val h; dsimp [t', D, bipartiteSTDigraph] at this; omega⟩,
        fun h => by
          have := congrArg Subtype.val h; dsimp [t', D, bipartiteSTDigraph] at this; omega⟩
    · refine List.isChain_cons_cons.mpr ⟨?_, List.isChain_cons_cons.mpr ⟨?_,
        List.isChain_cons_cons.mpr ⟨?_, List.isChain_singleton _⟩⟩⟩
      · rw [bipartiteSTDigraph_adj_iff hE0]; left
        exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
      · rw [bipartiteSTDigraph_adj_iff hE0]; right; right
        dsimp only
        refine ⟨by omega, by omega, by omega, by omega, ?_⟩
        simpa [show 2 + i.1 - 2 = i.1 by omega, show 2 + m + i.1 - (2 + m) = i.1 by omega]
          using hdiag i.1 i.2
      · rw [bipartiteSTDigraph_adj_iff hE0]; right; left
        exact ⟨by dsimp only; omega, by dsimp only; omega, rfl⟩
  have hP0_disj : ∀ i j : Fin m, i ≠ j → ∀ v, v ∈ P0 i → v ∈ P0 j → v = s' ∨ v = t' := by
    intro i j hij v hvi hvj
    simp only [P0, List.mem_cons, List.not_mem_nil, or_false] at hvi hvj
    rcases hvi with rfl | h1 | h1 | rfl
    · exact Or.inl rfl
    · rcases hvj with rfl | h2 | h2 | rfl
      · exact Or.inl rfl
      · exfalso; have h := congrArg Subtype.val (h1.symm.trans h2); dsimp only at h
        exact hij (Fin.ext (by omega))
      · exfalso; have h := congrArg Subtype.val (h1.symm.trans h2); dsimp only at h; omega
      · exact Or.inr rfl
    · rcases hvj with rfl | h2 | h2 | rfl
      · exact Or.inl rfl
      · exfalso; have h := congrArg Subtype.val (h1.symm.trans h2); dsimp only at h; omega
      · exfalso; have h := congrArg Subtype.val (h1.symm.trans h2); dsimp only at h
        exact hij (Fin.ext (by omega))
      · exact Or.inr rfl
    · exact Or.inr rfl
  have hP0_cov : ∀ v : {v // v ∈ D.verts}, ∃ i : Fin m, v ∈ P0 i := by
    intro v
    have hv : v.1 < 2 + 2 * m := List.mem_range.mp v.2
    by_cases h0 : v.1 = 0
    · exact ⟨⟨0, hm⟩, List.mem_cons.mpr (Or.inl (Subtype.ext h0))⟩
    · by_cases h1 : v.1 = 1
      · have hvt : v = t' := Subtype.ext h1
        exact ⟨⟨0, hm⟩, by rw [hvt]; simp [P0]⟩
      · by_cases hA : v.1 < 2 + m
        · refine ⟨⟨v.1 - 2, by omega⟩, ?_⟩
          simp only [P0, List.mem_cons, Subtype.ext_iff]; right; left; omega
        · refine ⟨⟨v.1 - (2 + m), by omega⟩, ?_⟩
          simp only [P0, List.mem_cons, Subtype.ext_iff]; right; right; left; omega
  refine ⟨hs, ht, by change (0 : ℕ) ≠ 1; omega, hlen4, ⟨m, P0, hP0_path, hP0_disj, hP0_cov⟩, ?_⟩
  -- Every maximum internally vertex-disjoint family `P` of size `k` satisfies `k ≥ m`, hence covers
  -- all `2 * m` internal vertices (`2` distinct internal vertices per path!).
  intro k P hP hP_disj hmax v
  classical
  have hmk : m ≤ k := hmax m P0 hP0_path hP0_disj
  by_cases hvst : v = s' ∨ v = t'
  · rcases hvst with rfl | rfl
    · exact ⟨⟨0, by omega⟩, List.mem_of_head? (hP ⟨0, by omega⟩).2.1⟩
    · exact ⟨⟨0, by omega⟩, List.mem_of_getLast? (hP ⟨0, by omega⟩).2.2.1⟩
  · push Not at hvst
    let intVerts : Finset {v // v ∈ D.verts} := Finset.univ.filter fun u => u ≠ s' ∧ u ≠ t'
    let covInt : Fin k → Finset {v // v ∈ D.verts} := fun i =>
      intVerts.filter fun u => u ∈ P i
    have hcard_int : intVerts.card = 2 * m := by
      have hsub : ({s', t'} : Finset {v // v ∈ D.verts}) ⊆ Finset.univ := Finset.subset_univ _
      have heq : intVerts = Finset.univ \ {s', t'} := by
        ext u; simp [intVerts]
      rw [heq, Finset.card_sdiff_of_subset hsub, Finset.card_pair (by
        intro h; have := congrArg Subtype.val h; dsimp [s', t', D, bipartiteSTDigraph] at this
        omega), Finset.card_univ]
      have hcardV : Fintype.card {v // v ∈ D.verts} = 2 + 2 * m := by
        have e : {v // v ∈ D.verts} ≃ {v // v ∈ D.verts.toFinset} :=
          Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm
        rw [Fintype.card_congr e, Fintype.card_coe, show D.verts = List.range (2 + 2 * m) from rfl,
          List.toFinset_card_of_nodup List.nodup_range, List.length_range]
      omega
    have hcov_card : ∀ i : Fin k, (covInt i).card = 2 := by
      intro i
      have hlen := hlen4 (P i) (hP i)
      obtain ⟨hnd, hhd, hlt, _⟩ := hP i
      match hp : P i with
      | [v0, v1, v2, v3] =>
        rw [hp] at hnd hhd hlt
        simp only [List.head?_cons, Option.some.injEq] at hhd
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlt
        subst hhd; subst hlt
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
        have heq : covInt i = {v1, v2} := by
          ext u
          simp only [covInt, intVerts, hp, Finset.mem_filter, Finset.mem_univ, true_and,
            List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨h1, h2⟩, rfl | rfl | rfl | rfl⟩
            · exact absurd rfl h1
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd rfl h2
          · rintro (rfl | rfl)
            · exact ⟨⟨Ne.symm hnd.1.1, hnd.2.1.2⟩, Or.inr (Or.inl rfl)⟩
            · exact ⟨⟨Ne.symm hnd.1.2.1, hnd.2.2.1⟩, Or.inr (Or.inr (Or.inl rfl))⟩
        rw [heq, Finset.card_pair hnd.2.1.1]
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [hp] at hlen
    have hdisj_cov : Pairwise fun i j : Fin k => Disjoint (covInt i) (covInt j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro u hui huj
      have hu1 := (Finset.mem_filter.mp hui)
      have hu2 := (Finset.mem_filter.mp huj)
      have hst := hP_disj i j hij u hu1.2 hu2.2
      have := (Finset.mem_filter.mp hu1.1).2
      tauto
    have hbiU_sub : Finset.univ.biUnion covInt ⊆ intVerts := by
      intro u hu
      obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp hu
      exact (Finset.mem_filter.mp hui).1
    have hbiU_card : (Finset.univ.biUnion covInt).card = 2 * k := by
      rw [Finset.card_biUnion fun i _ j _ hij => hdisj_cov hij]
      simp [hcov_card, mul_comm]
    have hbiU_eq : Finset.univ.biUnion covInt = intVerts :=
      Finset.eq_of_subset_of_card_le hbiU_sub (by omega)
    have hv_in : v ∈ Finset.univ.biUnion covInt := by
      rw [hbiU_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvst.1, hvst.2⟩
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv_in
    exact ⟨i, (Finset.mem_filter.mp hvi).2⟩

/-- Characterization of `outArcs S` cardinality on `bipartiteSTDigraph m E0`. -/
theorem bipartiteSTDigraph_outArcs_card {m : ℕ} {E0 : List (ℕ × ℕ)}
    (hE0 : ∀ e ∈ E0, e.1 < m ∧ e.2 < m)
    {S : Finset {v // v ∈ (bipartiteSTDigraph m E0).verts}}
    (hs : ⟨0, mem_bipartiteSTDigraph_verts (by omega)⟩ ∈ S)
    (ht : ⟨1, mem_bipartiteSTDigraph_verts (by omega)⟩ ∉ S) :
    let D := bipartiteSTDigraph m E0
    let SA : Finset (Fin m) := Finset.univ.filter fun i =>
      ⟨2 + i.1, mem_bipartiteSTDigraph_verts (by omega)⟩ ∈ S
    let SB : Finset (Fin m) := Finset.univ.filter fun j =>
      ⟨2 + m + j.1, mem_bipartiteSTDigraph_verts (by omega)⟩ ∈ S
    (D.toDigraph.outArcs S).card =
      (Finset.univ \ SA).card + SB.card +
      ((Finset.univ : Finset (Fin m × Fin m)).filter
        fun p => (p.1.1, p.2.1) ∈ E0 ∧ p.1 ∈ SA ∧ p.2 ∉ SB).card ∧
    (D.liftArcList (bipartiteSTEA m) ∩ D.toDigraph.outArcs S).card = (Finset.univ \ SA).card ∧
    (D.liftArcList (bipartiteSTEB m) ∩ D.toDigraph.outArcs S).card = SB.card := by
  classical
  dsimp only
  let D := bipartiteSTDigraph m E0
  let s' : {v // v ∈ D.verts} := ⟨0, mem_bipartiteSTDigraph_verts (by omega)⟩
  let t' : {v // v ∈ D.verts} := ⟨1, mem_bipartiteSTDigraph_verts (by omega)⟩
  let SA : Finset (Fin m) := Finset.univ.filter fun i =>
    ⟨2 + i.1, mem_bipartiteSTDigraph_verts (by omega)⟩ ∈ S
  let SB : Finset (Fin m) := Finset.univ.filter fun j =>
    ⟨2 + m + j.1, mem_bipartiteSTDigraph_verts (by omega)⟩ ∈ S
  let Cross : Finset (Fin m × Fin m) :=
    Finset.univ.filter fun p => (p.1.1, p.2.1) ∈ E0 ∧ p.1 ∈ SA ∧ p.2 ∉ SB
  let EA_out := (D.toDigraph.outArcs S).filter fun e => e.1.1 = 0
  let EB_out := (D.toDigraph.outArcs S).filter fun e => e.2.1 = 1
  let Mid_out := (D.toDigraph.outArcs S).filter fun e => 2 ≤ e.1.1 ∧ e.1.1 < 2 + m
  have hEA_eq : EA_out = D.liftArcList (bipartiteSTEA m) ∩ D.toDigraph.outArcs S := by
    ext ⟨u, v⟩
    simp only [EA_out, Finset.mem_filter, Finset.mem_inter, STDigraph.mem_liftArcList,
      Digraph.mem_outArcs, bipartiteSTEA, List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hu, hv, hadj⟩, hu0⟩
      have hadj' := (bipartiteSTDigraph_adj_iff hE0 u v).mp hadj
      refine ⟨⟨v.1 - 2, ?_, hu0.symm, ?_⟩, hu, hv, hadj⟩ <;> omega
    · rintro ⟨⟨i, _, h1, _⟩, h⟩
      exact ⟨h, h1.symm⟩
  have hEB_eq : EB_out = D.liftArcList (bipartiteSTEB m) ∩ D.toDigraph.outArcs S := by
    ext ⟨u, v⟩
    simp only [EB_out, Finset.mem_filter, Finset.mem_inter, STDigraph.mem_liftArcList,
      Digraph.mem_outArcs, bipartiteSTEB, List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hu, hv, hadj⟩, hv1⟩
      have hadj' := (bipartiteSTDigraph_adj_iff hE0 u v).mp hadj
      refine ⟨⟨u.1 - (2 + m), ?_, ?_, hv1.symm⟩, hu, hv, hadj⟩ <;> omega
    · rintro ⟨⟨j, _, _, h2⟩, h⟩
      exact ⟨h, h2.symm⟩
  have hEA_card : EA_out.card = (Finset.univ \ SA).card := by
    refine Finset.card_bij (fun e _ => ⟨e.2.1 - 2, by
        have := (Digraph.mem_outArcs.mp (Finset.mem_filter.mp ‹_›).1).2.2
        have h0 := (Finset.mem_filter.mp ‹_›).2
        rw [bipartiteSTDigraph_adj_iff hE0] at this; omega⟩) ?_ ?_ ?_
    · intro ⟨u, v⟩ he
      obtain ⟨hout, hu0⟩ := Finset.mem_filter.mp he
      obtain ⟨_, hv, hadj⟩ := Digraph.mem_outArcs.mp hout
      dsimp only at hu0 hadj
      rw [bipartiteSTDigraph_adj_iff hE0] at hadj
      simp only [SA, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and]
      intro hmem
      have hveq : (⟨2 + (v.1 - 2), mem_bipartiteSTDigraph_verts (by omega)⟩ :
          {x // x ∈ D.verts}) = v := Subtype.ext (by dsimp only; omega)
      exact hv (hveq ▸ hmem)
    · intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
      have hu1 : u₁.1 = 0 := (Finset.mem_filter.mp h1).2
      have hu2 : u₂.1 = 0 := (Finset.mem_filter.mp h2).2
      have ha1 := (Digraph.mem_outArcs.mp (Finset.mem_filter.mp h1).1).2.2
      have ha2 := (Digraph.mem_outArcs.mp (Finset.mem_filter.mp h2).1).2.2
      dsimp only at ha1 ha2
      rw [bipartiteSTDigraph_adj_iff hE0] at ha1 ha2
      have hv : v₁.1 - 2 = v₂.1 - 2 := congrArg Fin.val heq
      exact Prod.ext (Subtype.ext (by dsimp only; omega)) (Subtype.ext (by dsimp only; omega))
    · intro i hi
      simp only [SA, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and] at hi
      let v' : {x // x ∈ D.verts} := ⟨2 + i.1, mem_bipartiteSTDigraph_verts (by omega)⟩
      refine ⟨(s', v'), Finset.mem_filter.mpr ⟨Digraph.mem_outArcs.mpr ⟨hs, hi, ?_⟩, rfl⟩,
        Fin.ext (by dsimp [v']; omega)⟩
      rw [bipartiteSTDigraph_adj_iff hE0]; left
      exact ⟨rfl, by dsimp [v']; omega, by dsimp [v']; omega⟩
  have hEB_card : EB_out.card = SB.card := by
    refine Finset.card_bij (fun e _ => ⟨e.1.1 - (2 + m), by
        have := (Digraph.mem_outArcs.mp (Finset.mem_filter.mp ‹_›).1).2.2
        have h1 := (Finset.mem_filter.mp ‹_›).2
        rw [bipartiteSTDigraph_adj_iff hE0] at this; omega⟩) ?_ ?_ ?_
    · intro ⟨u, v⟩ he
      obtain ⟨hout, hv1⟩ := Finset.mem_filter.mp he
      obtain ⟨hu, _, hadj⟩ := Digraph.mem_outArcs.mp hout
      dsimp only at hv1 hadj
      rw [bipartiteSTDigraph_adj_iff hE0] at hadj
      simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and]
      have hueq : (⟨2 + m + (u.1 - (2 + m)), mem_bipartiteSTDigraph_verts (by omega)⟩ :
          {x // x ∈ D.verts}) = u := Subtype.ext (by dsimp only; omega)
      rwa [hueq]
    · intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
      have hv1 : v₁.1 = 1 := (Finset.mem_filter.mp h1).2
      have hv2 : v₂.1 = 1 := (Finset.mem_filter.mp h2).2
      have ha1 := (Digraph.mem_outArcs.mp (Finset.mem_filter.mp h1).1).2.2
      have ha2 := (Digraph.mem_outArcs.mp (Finset.mem_filter.mp h2).1).2.2
      dsimp only at ha1 ha2
      rw [bipartiteSTDigraph_adj_iff hE0] at ha1 ha2
      have hu : u₁.1 - (2 + m) = u₂.1 - (2 + m) := congrArg Fin.val heq
      exact Prod.ext (Subtype.ext (by dsimp only; omega)) (Subtype.ext (by dsimp only; omega))
    · intro j hj
      simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      let u' : {x // x ∈ D.verts} := ⟨2 + m + j.1, mem_bipartiteSTDigraph_verts (by omega)⟩
      refine ⟨(u', t'), Finset.mem_filter.mpr ⟨Digraph.mem_outArcs.mpr ⟨hj, ht, ?_⟩, rfl⟩,
        Fin.ext (by dsimp [u']; omega)⟩
      rw [bipartiteSTDigraph_adj_iff hE0]; right; left
      exact ⟨by dsimp [u']; omega, by dsimp [u']; omega, rfl⟩
  have hMid_card : Mid_out.card = Cross.card := by
    refine Finset.card_bij (fun e _ => (⟨e.1.1 - 2, by
        have := (Finset.mem_filter.mp ‹_›).2; omega⟩,
      ⟨e.2.1 - (2 + m), by
        have ha := (Digraph.mem_outArcs.mp (Finset.mem_filter.mp ‹_›).1).2.2
        have h2 := (Finset.mem_filter.mp ‹_›).2
        rw [bipartiteSTDigraph_adj_iff hE0] at ha; omega⟩)) ?_ ?_ ?_
    · intro ⟨u, v⟩ he
      obtain ⟨hout, hu2, hum⟩ := Finset.mem_filter.mp he
      obtain ⟨huS, hvS, hadj⟩ := Digraph.mem_outArcs.mp hout
      dsimp only at hu2 hum hadj
      rw [bipartiteSTDigraph_adj_iff hE0] at hadj
      rcases hadj with h | h | ⟨_, _, hv1, hv2, he0⟩
      · omega
      · omega
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, he0, ?_, ?_⟩
        · simp only [SA, Finset.mem_filter, Finset.mem_univ, true_and]
          have hueq : (⟨2 + (u.1 - 2), mem_bipartiteSTDigraph_verts (by omega)⟩ :
              {x // x ∈ D.verts}) = u := Subtype.ext (by dsimp only; omega)
          rwa [hueq]
        · simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and]
          intro hmem
          have hveq : (⟨2 + m + (v.1 - (2 + m)), mem_bipartiteSTDigraph_verts (by omega)⟩ :
              {x // x ∈ D.verts}) = v := Subtype.ext (by dsimp only; omega)
          exact hvS (hveq ▸ hmem)
    · intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
      have hu1 : 2 ≤ u₁.1 ∧ u₁.1 < 2 + m := (Finset.mem_filter.mp h1).2
      have hu2 : 2 ≤ u₂.1 ∧ u₂.1 < 2 + m := (Finset.mem_filter.mp h2).2
      have ha1 := (Digraph.mem_outArcs.mp (Finset.mem_filter.mp h1).1).2.2
      have ha2 := (Digraph.mem_outArcs.mp (Finset.mem_filter.mp h2).1).2.2
      dsimp only at ha1 ha2
      rw [bipartiteSTDigraph_adj_iff hE0] at ha1 ha2
      have hpu : u₁.1 - 2 = u₂.1 - 2 := congrArg (fun p : Fin m × Fin m => p.1.1) heq
      have hpv : v₁.1 - (2 + m) = v₂.1 - (2 + m) := congrArg (fun p : Fin m × Fin m => p.2.1) heq
      exact Prod.ext (Subtype.ext (by dsimp only; omega)) (Subtype.ext (by dsimp only; omega))
    · intro ⟨i, j⟩ hp
      obtain ⟨he0, hiS, hjS⟩ := (Finset.mem_filter.mp hp).2
      simp only [SA, SB, Finset.mem_filter, Finset.mem_univ, true_and] at hiS hjS
      let u' : {x // x ∈ D.verts} := ⟨2 + i.1, mem_bipartiteSTDigraph_verts (by omega)⟩
      let v' : {x // x ∈ D.verts} := ⟨2 + m + j.1, mem_bipartiteSTDigraph_verts (by omega)⟩
      refine ⟨(u', v'), Finset.mem_filter.mpr ⟨Digraph.mem_outArcs.mpr ⟨hiS, hjS, ?_⟩,
          by dsimp [u']; omega, by dsimp [u']; omega⟩,
        Prod.ext (Fin.ext (by dsimp [u']; omega)) (Fin.ext (by dsimp [v']; omega))⟩
      rw [bipartiteSTDigraph_adj_iff hE0]; right; right
      refine ⟨by dsimp [u']; omega, by dsimp [u']; omega,
        by dsimp [v']; omega, by dsimp [v']; omega, ?_⟩
      simpa [u', v', show 2 + i.1 - 2 = i.1 by omega,
        show 2 + m + j.1 - (2 + m) = j.1 by omega] using he0
  have hpart : D.toDigraph.outArcs S = (EA_out ∪ EB_out) ∪ Mid_out := by
    ext ⟨u, v⟩
    simp only [EA_out, EB_out, Mid_out, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hout
      have hadj := (Digraph.mem_outArcs.mp hout).2.2
      rw [bipartiteSTDigraph_adj_iff hE0] at hadj
      rcases hadj with ⟨h1, _, _⟩ | ⟨_, _, h3⟩ | ⟨h1, h2, _, _, _⟩
      · exact Or.inl (Or.inl ⟨hout, h1⟩)
      · exact Or.inl (Or.inr ⟨hout, h3⟩)
      · exact Or.inr ⟨hout, h1, h2⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd1 : Disjoint EA_out EB_out := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have ha := (Digraph.mem_outArcs.mp (Finset.mem_filter.mp h1).1).2.2
    have hu := (Finset.mem_filter.mp h1).2
    have hv := (Finset.mem_filter.mp h2).2
    rw [bipartiteSTDigraph_adj_iff hE0] at ha; omega
  have hd2 : Disjoint (EA_out ∪ EB_out) Mid_out := by
    rw [Finset.disjoint_left]; intro e h12 h3
    have hu3 := (Finset.mem_filter.mp h3).2
    have ha := (Digraph.mem_outArcs.mp (Finset.mem_filter.mp h3).1).2.2
    rw [bipartiteSTDigraph_adj_iff hE0] at ha
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have := (Finset.mem_filter.mp h1).2; omega
    · have := (Finset.mem_filter.mp h2).2; omega
  refine ⟨?_, by rw [← hEA_eq, hEA_card], by rw [← hEB_eq, hEB_card]⟩
  rw [hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    hEA_card, hEB_card, hMid_card]

/-- Build the `TwoFixed3DMCInstance` of Lemma 5.3 for even `m = 2 * h ≥ 2` and normalized edges
`E0`. -/
def buildTwoFixed (m h : ℕ) (E0 : List (ℕ × ℕ)) : TwoFixed3DMCInstance :=
  ⟨bipartiteSTDigraph m E0, bipartiteSTEA m, bipartiteSTEB m, h⟩

/-- Exact mathematical equivalence of Lemma 5.3 on `buildTwoFixed (2 * h) h E0` (`h ≥ 1`) for any
diagonal-matched normalized edge list `E0`. -/
theorem buildTwoFixed_mem_iff {h : ℕ} {E0 : List (ℕ × ℕ)} (hh : 0 < h)
    (hE0 : ∀ e ∈ E0, e.1 < 2 * h ∧ e.2 < 2 * h) (hdiag : ∀ i < 2 * h, (i, i) ∈ E0) :
    buildTwoFixed (2 * h) h E0 ∈ BipartiteTwoFixed3DMC ↔
      ∃ (CA CB : Finset (Fin (2 * h))),
        (∀ i j : Fin (2 * h), (i.1, j.1) ∈ E0 → i ∈ CA ∨ j ∈ CB) ∧
        CA.card + CB.card = 2 * h ∧ CA.card = CB.card := by
  classical
  set m := 2 * h
  set D := bipartiteSTDigraph m E0
  have hm : 0 < m := by omega
  have hbip : D.IsBipartiteST := bipartiteSTDigraph_isBipartiteST hm hE0 hdiag
  have hs : D.s ∈ D.verts := List.mem_range.mpr (by dsimp [D, bipartiteSTDigraph]; omega)
  have ht : D.t ∈ D.verts := List.mem_range.mpr (by dsimp [D, bipartiteSTDigraph]; omega)
  let s' : {v // v ∈ D.verts} := ⟨D.s, hs⟩
  let t' : {v // v ∈ D.verts} := ⟨D.t, ht⟩
  -- `minCutSize D.toDigraph s' t' = m`, achieved by `E_A = outArcs {s'}` and
  -- `E_B = outArcs (univ \ {t'})`.
  have hEA_out : D.liftArcList (bipartiteSTEA m) = D.toDigraph.outArcs {s'} := by
    ext ⟨u, v⟩
    simp only [STDigraph.mem_liftArcList, Digraph.mem_outArcs, Finset.mem_singleton,
      bipartiteSTEA, List.mem_map, List.mem_range, Prod.mk.injEq, Subtype.ext_iff]
    rw [bipartiteSTDigraph_adj_iff hE0]
    constructor
    · rintro ⟨i, hi, hu, hv⟩
      exact ⟨hu.symm, by dsimp [s', D, bipartiteSTDigraph]; omega,
        Or.inl ⟨hu.symm, by omega, by omega⟩⟩
    · rintro ⟨hu, _, hadj⟩
      dsimp [s', D, bipartiteSTDigraph] at hu
      rcases hadj with ⟨_, h1, h2⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _, _⟩
      · exact ⟨v.1 - 2, by omega, hu.symm, by omega⟩
      · omega
      · omega
  have hEB_out : D.liftArcList (bipartiteSTEB m) = D.toDigraph.outArcs (Finset.univ \ {t'}) := by
    ext ⟨u, v⟩
    simp only [STDigraph.mem_liftArcList, Digraph.mem_outArcs, Finset.mem_sdiff, Finset.mem_univ,
      Finset.mem_singleton, true_and, not_not, bipartiteSTEB, List.mem_map, List.mem_range,
      Prod.mk.injEq, Subtype.ext_iff]
    rw [bipartiteSTDigraph_adj_iff hE0]
    constructor
    · rintro ⟨j, hj, hu, hv⟩
      exact ⟨by dsimp [t', D, bipartiteSTDigraph]; omega, hv.symm,
        Or.inr (Or.inl ⟨by omega, by omega, hv.symm⟩)⟩
    · rintro ⟨_, hv, hadj⟩
      dsimp [t', D, bipartiteSTDigraph] at hv
      rcases hadj with ⟨_, _, _⟩ | ⟨h1, h2, _⟩ | ⟨_, _, _, _, _⟩
      · omega
      · exact ⟨u.1 - (2 + m), by omega, by omega, hv.symm⟩
      · omega
  have hcut_lb : ∀ Y, IsSTCut D.toDigraph s' t' Y → m ≤ Y.card := by
    intro Y hY
    have hsub := outArcs_reachSet_subset D.toDigraph s' Y
    have hsR : s' ∈ reachSet D.toDigraph Y s' := self_mem_reachSet _ _ _
    have htR : t' ∉ reachSet D.toDigraph Y s' := not_mem_reachSet_of_isSTCut hY
    have hcard := (bipartiteSTDigraph_outArcs_card hE0 hsR htR).1
    exact ((bipartite_cut_card_ge hdiag _ _).trans_eq hcard.symm).trans (Finset.card_le_card hsub)
  have hts_ne : t' ≠ s' := by
    intro h; have := congrArg Subtype.val h; dsimp [s', t', D, bipartiteSTDigraph] at this; omega
  have hEA_card : (D.toDigraph.outArcs {s'}).card = m := by
    have hs1 : s' ∈ ({s'} : Finset {v // v ∈ D.verts}) := Finset.mem_singleton_self _
    have ht1 : t' ∉ ({s'} : Finset {v // v ∈ D.verts}) := by
      rw [Finset.mem_singleton]; exact hts_ne
    have hcard := (bipartiteSTDigraph_outArcs_card hE0 hs1 ht1).1
    have hSA : (Finset.univ.filter fun i : Fin m =>
        (⟨2 + i.1, mem_bipartiteSTDigraph_verts (by omega)⟩ :
          {v // v ∈ D.verts}) ∈ ({s'} : Finset {v // v ∈ D.verts})) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h; rw [Finset.mem_singleton] at h
      have := congrArg Subtype.val h; dsimp [s', D, bipartiteSTDigraph] at this; omega
    have hSB : (Finset.univ.filter fun j : Fin m =>
        (⟨2 + m + j.1, mem_bipartiteSTDigraph_verts (by omega)⟩ :
          {v // v ∈ D.verts}) ∈ ({s'} : Finset {v // v ∈ D.verts})) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h; rw [Finset.mem_singleton] at h
      have := congrArg Subtype.val h; dsimp [s', D, bipartiteSTDigraph] at this; omega
    rw [hcard, hSA, hSB]; simp
  have hEB_card : (D.toDigraph.outArcs (Finset.univ \ {t'})).card = m := by
    have hs1 : s' ∈ Finset.univ \ ({t'} : Finset {v // v ∈ D.verts}) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [Finset.mem_singleton]; exact hts_ne.symm⟩
    have ht1 : t' ∉ Finset.univ \ ({t'} : Finset {v // v ∈ D.verts}) := by simp
    have hcard := (bipartiteSTDigraph_outArcs_card hE0 hs1 ht1).1
    have hSA : (Finset.univ.filter fun i : Fin m =>
        (⟨2 + i.1, mem_bipartiteSTDigraph_verts (by omega)⟩ :
          {v // v ∈ D.verts}) ∈ Finset.univ \ ({t'} : Finset {v // v ∈ D.verts})) =
        Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ?_⟩
      rw [Finset.mem_singleton] at h
      have := congrArg Subtype.val h; dsimp [t', D, bipartiteSTDigraph] at this; omega
    have hSB : (Finset.univ.filter fun j : Fin m =>
        (⟨2 + m + j.1, mem_bipartiteSTDigraph_verts (by omega)⟩ :
          {v // v ∈ D.verts}) ∈ Finset.univ \ ({t'} : Finset {v // v ∈ D.verts})) =
        Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ?_⟩
      rw [Finset.mem_singleton] at h
      have := congrArg Subtype.val h; dsimp [t', D, bipartiteSTDigraph] at this; omega
    rw [hcard, hSA, hSB]; simp
  have hEA_min : IsMinSTCut D.toDigraph s' t' (D.liftArcList (bipartiteSTEA m)) := by
    rw [hEA_out, isMinSTCut_iff]
    exact ⟨isSTCut_outArcs _ (Finset.mem_singleton_self _)
        (by rw [Finset.mem_singleton]; exact hts_ne),
      fun Y hY => hEA_card.le.trans (hcut_lb Y hY)⟩
  have hEB_min : IsMinSTCut D.toDigraph s' t' (D.liftArcList (bipartiteSTEB m)) := by
    rw [hEB_out, isMinSTCut_iff]
    exact ⟨isSTCut_outArcs _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [Finset.mem_singleton]; exact hts_ne.symm⟩)
        (by simp),
      fun Y hY => hEB_card.le.trans (hcut_lb Y hY)⟩
  have hlam : minCutSize D.toDigraph s' t' = m :=
    hEA_min.card_eq_minCutSize.symm.trans (by rw [hEA_out, hEA_card])
  dsimp only [buildTwoFixed]
  rw [mem_BipartiteTwoFixed3DMC, mem_TwoFixed3DMC]
  dsimp only
  constructor
  · rintro ⟨_, _, hs', ht', _, _, _, C, hC_min, hmax⟩
    have hC_eq : D.toDigraph.outArcs (reachSet D.toDigraph C s') = C := outArcs_reachSet_eq hC_min
    have hsR : s' ∈ reachSet D.toDigraph C s' := self_mem_reachSet _ _ _
    have htR : t' ∉ reachSet D.toDigraph C s' := not_mem_reachSet_of_isSTCut hC_min.isSTCut
    obtain ⟨hC_card, hEA_int, hEB_int⟩ := bipartiteSTDigraph_outArcs_card hE0 hsR htR
    have hCard_m : (D.toDigraph.outArcs (reachSet D.toDigraph C s')).card = 2 * h := by
      rw [hC_eq, hC_min.card_eq_minCutSize, hlam]
    rw [hC_eq] at hEA_int hEB_int
    have hA_le : (Finset.univ \ (Finset.univ.filter fun i : Fin m =>
        (⟨2 + i.1, mem_bipartiteSTDigraph_verts (by omega)⟩ :
          {v // v ∈ D.verts}) ∈ reachSet D.toDigraph C s')).card ≤ h := by
      have := le_trans (le_max_left _ _) hmax; omega
    have hB_le : (Finset.univ.filter fun j : Fin m =>
        (⟨2 + m + j.1, mem_bipartiteSTDigraph_verts (by omega)⟩ :
          {v // v ∈ D.verts}) ∈ reachSet D.toDigraph C s').card ≤ h := by
      have := le_trans (le_max_right _ _) hmax; omega
    exact balanced_cover_of_bipartite_cut_bounds hdiag _ _ (hC_card.symm.trans hCard_m) hA_le hB_le
  · rintro ⟨CA, CB, hcov, hsum, hbal⟩
    refine ⟨hbip, hh, hs, ht, by change (0 : ℕ) ≠ 1; omega, hEA_min, hEB_min, ?_⟩
    -- Vertex set `S = {s'} ∪ {a_i | i ∉ CA} ∪ {b_j | j ∈ CB}`.
    let S : Finset {v // v ∈ D.verts} :=
      {s'} ∪ ((Finset.univ \ CA).image fun i : Fin m =>
        ⟨2 + i.1, mem_bipartiteSTDigraph_verts (by omega)⟩) ∪
      (CB.image fun j : Fin m =>
        ⟨2 + m + j.1, mem_bipartiteSTDigraph_verts (by omega)⟩)
    have hsS : s' ∈ S :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
    have htS : t' ∉ S := by
      simp only [S, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Subtype.ext_iff]
      rintro ((h | ⟨i, _, h⟩) | ⟨j, _, h⟩) <;> (dsimp [s', t', D, bipartiteSTDigraph] at h; omega)
    have hSA_eq : (Finset.univ.filter fun i : Fin m =>
        (⟨2 + i.1, mem_bipartiteSTDigraph_verts (by omega)⟩ :
          {v // v ∈ D.verts}) ∈ S) = Finset.univ \ CA := by
      ext i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_image, Subtype.ext_iff, Finset.mem_sdiff]
      constructor
      · rintro ((h | ⟨i', hi', h⟩) | ⟨j', _, h⟩)
        · dsimp [s', D, bipartiteSTDigraph] at h; omega
        · have : i' = i := Fin.ext (by omega); exact this ▸ hi'
        · omega
      · intro hi; exact Or.inl (Or.inr ⟨i, hi, rfl⟩)
    have hSB_eq : (Finset.univ.filter fun j : Fin m =>
        (⟨2 + m + j.1, mem_bipartiteSTDigraph_verts (by omega)⟩ :
          {v // v ∈ D.verts}) ∈ S) = CB := by
      ext j
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_image, Subtype.ext_iff]
      constructor
      · rintro ((h | ⟨i', _, h⟩) | ⟨j', hj', h⟩)
        · dsimp [s', D, bipartiteSTDigraph] at h; omega
        · have := i'.2; omega
        · have : j' = j := Fin.ext (by omega); exact this ▸ hj'
      · intro hj; exact Or.inr ⟨j, hj, rfl⟩
    obtain ⟨hScard, hEA_int, hEB_int⟩ := bipartiteSTDigraph_outArcs_card hE0 hsS htS
    rw [hSA_eq, hSB_eq] at hScard
    rw [hSA_eq] at hEA_int
    rw [hSB_eq] at hEB_int
    have hcompl : Finset.univ \ (Finset.univ \ CA) = CA := by ext x; simp
    rw [hcompl] at hScard hEA_int
    have hCross0 : ((Finset.univ : Finset (Fin m × Fin m)).filter
        fun p => (p.1.1, p.2.1) ∈ E0 ∧ p.1 ∈ Finset.univ \ CA ∧ p.2 ∉ CB) = ∅ := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.notMem_empty, iff_false, not_and]
      intro hij hi hj
      exact (hcov i j hij).elim hi hj
    rw [hCross0, Finset.card_empty, add_zero, hsum] at hScard
    refine ⟨D.toDigraph.outArcs S, isMinSTCut_iff.mpr ⟨isSTCut_outArcs _ hsS htS,
        fun Y hY => hScard.le.trans (hcut_lb Y hY)⟩, ?_⟩
    rw [hEA_int, hEB_int]; omega

/-! ### Polynomial-Time Reduction and NP-Hardness (Lemma 5.3) -/

/-- Fixed YES instance of `BipartiteTwoFixed3DMC` (`2` isolated matching edges, `ℓ = 1`). -/
private def yesBipTwoFixed : TwoFixed3DMCInstance :=
  buildTwoFixed 2 1 [(0, 0), (1, 1)]

/-- Fixed NO instance of `BipartiteTwoFixed3DMC` (`K_{2, 2}`, `ℓ = 1`). -/
private def noBipTwoFixed : TwoFixed3DMCInstance :=
  buildTwoFixed 2 1 [(0, 0), (0, 1), (1, 0), (1, 1)]

private theorem yesBipTwoFixed_mem : yesBipTwoFixed ∈ BipartiteTwoFixed3DMC := by
  change buildTwoFixed (2 * 1) 1 [(0, 0), (1, 1)] ∈ BipartiteTwoFixed3DMC
  rw [buildTwoFixed_mem_iff (by decide) (by decide) (by decide)]
  refine ⟨{0}, {1}, fun i j hij => ?_, by decide, by decide⟩
  fin_cases i <;> fin_cases j <;> simp_all

private theorem noBipTwoFixed_not_mem : noBipTwoFixed ∉ BipartiteTwoFixed3DMC := by
  change buildTwoFixed (2 * 1) 1 [(0, 0), (0, 1), (1, 0), (1, 1)] ∉ BipartiteTwoFixed3DMC
  rw [buildTwoFixed_mem_iff (by decide) (by decide) (by decide)]
  rintro ⟨CA, CB, hcov, hsum, hbal⟩
  have hCA1 : CA.card = 1 := by omega
  have hCB1 : CB.card = 1 := by omega
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hCA1
  obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hCB1
  fin_cases a <;> fin_cases b
  · have := hcov 1 1 (by decide); simp at this
  · have := hcov 1 0 (by decide); simp at this
  · have := hcov 0 1 (by decide); simp at this
  · have := hcov 0 0 (by decide); simp at this

private theorem noBipTwoFixed_isBipartiteST : noBipTwoFixed.digraph.IsBipartiteST :=
  bipartiteSTDigraph_isBipartiteST (by decide) (by decide) (by decide)

/-- Polynomial-time reduction from `CanonicalMatchedBalancedMinVCMB` to `BipartiteTwoFixed3DMC`
(and `TwoFixed3DMC`), establishing Lemma 5.3 (`main.tex:1101`). -/
def balancedToTwoFixed3DMC (G : BipartiteGraph) : TwoFixed3DMCInstance :=
  let mA := (distinctList G.leftVerts).length
  let mB := (distinctList G.rightVerts).length
  let E0 := normBipartiteEdges G
  let h := halfUnary mA
  if mA != mB then noBipTwoFixed
  else if !hasDiagEdges mA E0 then noBipTwoFixed
  else if 2 * h != mA then noBipTwoFixed
  else if mA == 0 then yesBipTwoFixed
  else buildTwoFixed mA h E0

theorem balancedToTwoFixed3DMC_isBipartiteST (G : BipartiteGraph) :
    (balancedToTwoFixed3DMC G).digraph.IsBipartiteST := by
  unfold balancedToTwoFixed3DMC
  dsimp only
  split_ifs with h1 h2 h3 h4
  · exact noBipTwoFixed_isBipartiteST
  · exact noBipTwoFixed_isBipartiteST
  · exact noBipTwoFixed_isBipartiteST
  · exact yesBipTwoFixed_mem.1
  · have hdiag : ∀ i < (distinctList G.leftVerts).length, (i, i) ∈ normBipartiteEdges G := by
      simp only [Bool.not_eq_true'] at h2
      have h2' : hasDiagEdges (distinctList G.leftVerts).length (normBipartiteEdges G) = true := by
        cases h : hasDiagEdges (distinctList G.leftVerts).length (normBipartiteEdges G) <;>
          simp_all
      exact (hasDiagEdges_eq_true_iff _ _).mp h2'
    have hAB : (distinctList G.leftVerts).length = (distinctList G.rightVerts).length := by
      simpa using h1
    have hE0 : ∀ e ∈ normBipartiteEdges G,
        e.1 < (distinctList G.leftVerts).length ∧ e.2 < (distinctList G.leftVerts).length := by
      intro e he; obtain ⟨hL, hR, _⟩ := mem_normBipartiteEdges.mp he; exact ⟨hL, hAB ▸ hR⟩
    have hmPos : 0 < (distinctList G.leftVerts).length := by
      simp only [beq_iff_eq] at h4; omega
    exact bipartiteSTDigraph_isBipartiteST hmPos hE0 hdiag

theorem balancedToTwoFixed3DMC_mem_iff (G : BipartiteGraph) :
    G ∈ CanonicalMatchedBalancedMinVCMB ↔ balancedToTwoFixed3DMC G ∈ BipartiteTwoFixed3DMC := by
  unfold balancedToTwoFixed3DMC
  dsimp only
  set mA := (distinctList G.leftVerts).length
  set mB := (distinctList G.rightVerts).length
  set E0 := normBipartiteEdges G
  set h := halfUnary mA
  have hh_eq : h = mA / 2 := halfUnary_eq mA
  by_cases hAB : mA ≠ mB
  · have hne : (mA != mB) = true := bne_iff_ne.mpr hAB
    simp only [hne, ↓reduceIte, noBipTwoFixed_not_mem, iff_false]
    rintro ⟨heq, _⟩; exact hAB heq
  · push Not at hAB
    simp only [hAB, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hdiag : ∀ i < mB, (i, i) ∈ E0
    · have hdT : hasDiagEdges mB E0 = true := (hasDiagEdges_eq_true_iff mB E0).mpr hdiag
      simp only [hdT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases heven : 2 * h ≠ mB
      · have hne : (2 * h != mB) = true := bne_iff_ne.mpr heven
        simp only [hne, ↓reduceIte, noBipTwoFixed_not_mem, iff_false]
        rintro ⟨_, _, hmG, CA, CB, hmin, hbal⟩
        obtain ⟨_, hcard⟩ := (BipartiteGraph.isMinVertexCover_iff_of_matching hmG).mp hmin
        rw [← length_distinctList G.leftVerts] at hcard
        have hmA_def : mA = (distinctList G.leftVerts).length := rfl
        omega
      · push Not at heven
        simp only [heven, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hm0 : mB = 0
        · simp only [hm0, beq_self_eq_true, ↓reduceIte, yesBipTwoFixed_mem, iff_true]
          refine ⟨hAB, fun i hi => hdiag i (hAB ▸ hi), ?_⟩
          rw [canonicalBalanced_iff_fin hAB (fun i hi => hdiag i (hAB ▸ hi))]
          exact ⟨∅, ∅, fun i => absurd i.2 (by omega), by change 0 + 0 = mA; omega, rfl⟩
        · simp only [beq_eq_false_iff_ne.mpr hm0, Bool.false_eq_true, ↓reduceIte]
          have hh_pos : 0 < h := by omega
          have hmA_eq : mA = 2 * h := by omega
          have hE0_lt : ∀ e ∈ E0, e.1 < 2 * h ∧ e.2 < 2 * h := by
            intro e he; obtain ⟨h1, h2, _⟩ := mem_normBipartiteEdges.mp he
            have hmA_def : mA = (distinctList G.leftVerts).length := rfl
            have hmB_def : mB = (distinctList G.rightVerts).length := rfl
            omega
          have hdiag2 : ∀ i < 2 * h, (i, i) ∈ E0 := fun i hi => hdiag i (by omega)
          rw [show mB = 2 * h from heven.symm, buildTwoFixed_mem_iff hh_pos hE0_lt hdiag2,
            mem_CanonicalMatchedBalancedMinVCMB]
          have hdiagA : ∀ i < (distinctList G.leftVerts).length,
              (i, i) ∈ normBipartiteEdges G := fun i hi => hdiag i (hAB ▸ hi)
          rw [canonicalBalanced_iff_fin hAB hdiagA]
          have heq_len : (distinctList G.leftVerts).length = 2 * h := hmA_eq
          refine ⟨fun ⟨_, _, CA, CB, hcov, hsum, hbal⟩ => ?_, fun ⟨CA, CB, hcov, hsum, hbal⟩ => ?_⟩
          · let e := finCongr heq_len
            refine ⟨CA.map e.toEmbedding, CB.map e.toEmbedding, fun i j hij => ?_, ?_, ?_⟩
            · rcases hcov (e.symm i) (e.symm j) (by simpa [e] using hij) with h1 | h2
              · exact Or.inl (Finset.mem_map.mpr ⟨e.symm i, h1, by simp⟩)
              · exact Or.inr (Finset.mem_map.mpr ⟨e.symm j, h2, by simp⟩)
            · rw [Finset.card_map, Finset.card_map, hsum, heq_len]
            · rw [Finset.card_map, Finset.card_map, hbal]
          · refine ⟨hAB, hdiagA, ?_⟩
            let e := finCongr heq_len.symm
            refine ⟨CA.map e.toEmbedding, CB.map e.toEmbedding, fun i j hij => ?_, ?_, ?_⟩
            · rcases hcov (e.symm i) (e.symm j) (by simpa [e] using hij) with h1 | h2
              · exact Or.inl (Finset.mem_map.mpr ⟨e.symm i, h1, by simp⟩)
              · exact Or.inr (Finset.mem_map.mpr ⟨e.symm j, h2, by simp⟩)
            · rw [Finset.card_map, Finset.card_map, hsum, heq_len]
            · rw [Finset.card_map, Finset.card_map, hbal]
    · have hdF : hasDiagEdges mB E0 = false := by
        cases hc : hasDiagEdges mB E0 with
        | false => rfl
        | true => exact absurd ((hasDiagEdges_eq_true_iff mB E0).mp hc) hdiag
      simp only [hdF, Bool.not_false, ↓reduceIte, noBipTwoFixed_not_mem, iff_false]
      rintro ⟨_, hd, _⟩
      exact hdiag fun i hi => hd i (by change i < mA; omega)

private theorem computableInPolyTime_bipartiteSTEA :
    ComputableInPolyTime bipartiteSTEA encUnary (encList (encPair encNat encNat)) := by
  have hi : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encUnary) encUnary := by
    fun_prop
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ => (0, 2 + p.2))
      (encPair encUnary encUnary) (encPair encNat encNat) := by
    have h := (const (encOut := encNat) (0 : ℕ)).prod
      (unary_to_binary.comp (unary_add' (const 2) hi))
    convert h using 1; rfl
  have h := mapWithInput (encA := encUnary) (encB := encPair encNat encNat)
    (f := fun _ i => (0, 2 + i))
    (by fun_prop : ComputableInPolyTime List.range encUnary (encList encUnary)) hstep
  convert h using 1
  rfl

private theorem computableInPolyTime_bipartiteSTEB :
    ComputableInPolyTime bipartiteSTEB encUnary (encList (encPair encNat encNat)) := by
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encUnary) encUnary := by
    fun_prop
  have hj : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encUnary) encUnary := by
    fun_prop
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ => (2 + p.1 + p.2, 1))
      (encPair encUnary encUnary) (encPair encNat encNat) := by
    have h := (unary_to_binary.comp (unary_add' (unary_add' (const 2) hm) hj)).prod
      (const (encOut := encNat) (1 : ℕ))
    convert h using 1; rfl
  have h := mapWithInput (encA := encUnary) (encB := encPair encNat encNat)
    (f := fun m j => (2 + m + j, 1))
    (by fun_prop : ComputableInPolyTime List.range encUnary (encList encUnary)) hstep
  convert h using 1
  rfl

private theorem computableInPolyTime_bipartiteSTMid :
    ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) => p.2.map fun e => (2 + e.1, 2 + p.1 + e.2))
      (encPair encUnary (encList (encPair encUnary encUnary)))
      (encList (encPair encNat encNat)) := by
  let encP := encPair encUnary (encList (encPair encUnary encUnary))
  let encZ := encPair encP (encPair encUnary encUnary)
  have hm : ComputableInPolyTime (fun z : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => z.1.1)
      encZ encUnary := by fun_prop
  have he1 : ComputableInPolyTime (fun z : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => z.2.1)
      encZ encUnary := by fun_prop
  have he2 : ComputableInPolyTime (fun z : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => z.2.2)
      encZ encUnary := by fun_prop
  have hstep : ComputableInPolyTime
      (fun z : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => (2 + z.2.1, 2 + z.1.1 + z.2.2))
      encZ (encPair encNat encNat) := by
    have h := (unary_to_binary.comp (unary_add' (const 2) he1)).prod
      (unary_to_binary.comp (unary_add' (unary_add' (const 2) hm) he2))
    convert h using 1; rfl
  have h := mapWithInput (encA := encPair encUnary encUnary) (encB := encPair encNat encNat)
    (f := fun p e => (2 + e.1, 2 + p.1 + e.2))
    (by fun_prop : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => p.2) encP _) hstep
  convert h using 1

private theorem computableInPolyTime_buildTwoFixed :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => buildTwoFixed p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList (encPair encUnary encUnary)))
      encTwoFixed3DMCInstance := by
  let encP := encPair (encPair encUnary encUnary) (encList (encPair encUnary encUnary))
  have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => p.1.1) encP encUnary := by
    fun_prop
  have hh : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => p.1.2) encP encUnary := by
    fun_prop
  have hE : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => p.2)
      encP (encList (encPair encUnary encUnary)) := by fun_prop
  have hverts := computableInPolyTime_rangeNat.comp (unary_add' (const 2) (unary_mul' (const 2) hm))
  have hEA := computableInPolyTime_bipartiteSTEA.comp hm
  have hEB := computableInPolyTime_bipartiteSTEB.comp hm
  have hMid := computableInPolyTime_bipartiteSTMid.comp (hm.prod hE)
  have harcs := (listAppend (encPair encNat encNat)).comp
    (((listAppend (encPair encNat encNat)).comp (hEA.prod hEB)).prod hMid)
  have hD := encSTDigraph_mk_polyTime hverts harcs (const (0 : ℕ)) (const (1 : ℕ))
  have h := encTwoFixed3DMCInstance_mk_polyTime hD hEA hEB (unary_to_binary.comp hh)
  convert h using 1
  funext p
  simp only [buildTwoFixed, bipartiteSTDigraph, Function.comp_def]

private def twoFixedPost (p : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ)) : TwoFixed3DMCInstance :=
  if p.1.1.1 != p.1.1.2 then noBipTwoFixed
  else if !hasDiagEdges p.1.1.1 p.2 then noBipTwoFixed
  else if 2 * p.1.2 != p.1.1.1 then noBipTwoFixed
  else if p.1.1.1 == 0 then yesBipTwoFixed
  else buildTwoFixed p.1.1.1 p.1.2 p.2

private theorem computableInPolyTime_twoFixedPost :
    ComputableInPolyTime twoFixedPost
      (encPair (encPair (encPair encUnary encUnary) encUnary)
        (encList (encPair encUnary encUnary)))
      encTwoFixed3DMCInstance := by
  let encP := encPair (encPair (encPair encUnary encUnary) encUnary)
    (encList (encPair encUnary encUnary))
  have hmA : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ) => p.1.1.1)
      encP encUnary := by fun_prop
  have hmB : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ) => p.1.1.2)
      encP encUnary := by fun_prop
  have hh : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ) => p.1.2)
      encP encUnary := by fun_prop
  have hE : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ) => p.2)
      encP (encList (encPair encUnary encUnary)) := by fun_prop
  have hne1 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ) => p.1.1.1 != p.1.1.2)
      encP encBool := by
    have h := bool_not.comp (unary_beq hmA hmB)
    convert h using 1; funext p; simp [_root_.bne]
  have hndiag : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ) => !hasDiagEdges p.1.1.1 p.2) encP encBool :=
    bool_not.comp (computableInPolyTime_hasDiagEdges.comp (hmA.prod hE))
  have hne2 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ) => 2 * p.1.2 != p.1.1.1)
      encP encBool := by
    have h := bool_not.comp (unary_beq (unary_mul' (const 2) hh) hmA)
    convert h using 1; funext p; simp [_root_.bne]
  have hbuild := computableInPolyTime_buildTwoFixed.comp ((hmA.prod hh).prod hE)
  have h := ite hne1 (const noBipTwoFixed)
    (ite hndiag (const noBipTwoFixed)
      (ite hne2 (const noBipTwoFixed)
        (ite (unary_beq hmA (const 0)) (const yesBipTwoFixed) hbuild)))
  convert h using 1
  funext p
  simp only [twoFixedPost, Function.comp_def]

theorem computableInPolyTime_balancedToTwoFixed3DMC :
    ComputableInPolyTime balancedToTwoFixed3DMC encBipartiteGraph encTwoFixed3DMCInstance := by
  have hmA : ComputableInPolyTime (fun G : BipartiteGraph => (distinctList G.leftVerts).length)
      encBipartiteGraph encUnary :=
    (length_list encNat).comp (computableInPolyTime_distinctList.comp (by fun_prop))
  have hmB : ComputableInPolyTime (fun G : BipartiteGraph => (distinctList G.rightVerts).length)
      encBipartiteGraph encUnary :=
    (length_list encNat).comp (computableInPolyTime_distinctList.comp (by fun_prop))
  have hh := computableInPolyTime_halfUnary.comp hmA
  have hE := computableInPolyTime_normBipartiteEdges
  have h := computableInPolyTime_twoFixedPost.comp (((hmA.prod hmB).prod hh).prod hE)
  convert h using 1
  funext G
  simp only [balancedToTwoFixed3DMC, twoFixedPost, Function.comp_def]

/-- `CanonicalMatchedBalancedMinVCMB` reduces in polynomial time to `BipartiteTwoFixed3DMC`
(Lemma 5.3). -/
theorem polyTimeReducible_canonicalBalanced_bipartiteTwoFixed3DMC :
    PolyTimeReducible encBipartiteGraph encTwoFixed3DMCInstance
      CanonicalMatchedBalancedMinVCMB BipartiteTwoFixed3DMC :=
  ⟨balancedToTwoFixed3DMC, computableInPolyTime_balancedToTwoFixed3DMC,
    balancedToTwoFixed3DMC_mem_iff⟩

/-- **Lemma 5.3** (`main.tex:1101`): `2-Fixed 3-DMC` is NP-hard even on bipartite `s`–`t` graphs. -/
theorem lemma_5_3_bipartiteTwoFixed3DMC_npHard :
    NPHard encTwoFixed3DMCInstance BipartiteTwoFixed3DMC :=
  canonicalMatchedBalancedMinVCMB_npHard.trans
    polyTimeReducible_canonicalBalanced_bipartiteTwoFixed3DMC

/-- **Lemma 5.3 (general digraphs)** (`main.tex:1101`): `2-Fixed 3-DMC` is NP-hard. -/
theorem lemma_5_3_twoFixed3DMC_npHard :
    NPHard encTwoFixed3DMCInstance TwoFixed3DMC := by
  refine canonicalMatchedBalancedMinVCMB_npHard.trans
    ⟨balancedToTwoFixed3DMC, computableInPolyTime_balancedToTwoFixed3DMC, fun G => ?_⟩
  rw [balancedToTwoFixed3DMC_mem_iff G]
  exact ⟨fun h => h.2, fun h => ⟨balancedToTwoFixed3DMC_isBipartiteST G, h⟩⟩

end Papers.arxiv_2303_07290
