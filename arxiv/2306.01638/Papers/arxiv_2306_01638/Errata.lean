module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christine W. Bang, Vanessa Didelez, "Do we
   become wiser with time? On causal equivalence with tiered background knowledge",
   arXiv:2306.01638 (v1), https://arxiv.org/abs/2306.01638. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01638.Meek1Initial

/-!
# Counterexamples for Theorem 2 and Corollary 4 (`arXiv:2306.01638v1`)

Constructs connected chordal CPDAG counterexamples satisfying all standing assumptions of
`arXiv:2306.01638v1` (Assumptions 1–2, Definition 2, Definition 3, compatibility, and distinctness)
that refute the literal sufficiency ("if") direction of Theorem 2 and
Corollary 4, verified under standard Lean axioms.

## Main declarations

- **Theorem 2 counterexample (`Fin 4`)**: `errataDag4`, `errataDag4_alt`, `errataCpdag4`,
  `tau4_1`, `tau4_2`, `errata4_joint_witness`, `theorem_2_sufficiency_counterexample`,
  `theorem2_standing_hypotheses_nonvacuous`, `theorem2_sufficiency_false`
- **Corollary 4 (`(i) ∧ (ii) ∧ (iv)`) counterexample (`Fin 5`)**: `errataDag5a`,
  `errataDag5a_alt`, `errataCpdag5a`, `tau5a_1`, `tau5a_2`, `errata5a_joint_witness`,
  `corollary_4_case_iv_counterexample`, `corollary4_literal_false_iv`
- **Corollary 4 (`(i) ∧ (ii) ∧ (iii)`) counterexample (`Fin 5`)**: `errataDag5b`,
  `errataDag5b_alt`, `errataCpdag5b`, `tau5b_1`, `tau5b_2`, `errata5b_joint_witness`,
  `corollary_4_case_iii_counterexample`, `corollary4_literal_false_iii`

## Source correspondence

Compiled source `main.tex` (`arXiv:2306.01638v1`):
- Section 4.1, Theorem 2 (`\label{mainthm}`, lines 363–370; proof lines 1057–1062)
- Section 4.2, Corollary 4 (`\label{corollary:informative}`, lines 418–429; proof lines 1066–1074)
- See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2306_01638

section Helpers

private lemma toSimpleGraphInclusive_adj_iff {V : Type*} (D : Digraph V) (u v : V) :
    D.toSimpleGraphInclusive.Adj u v ↔ u ≠ v ∧ (D.Adj u v ∨ D.Adj v u) := by
  simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]

private lemma isAcyclic_of_lt {V : Type*} {D : Digraph V} (f : V → ℕ)
    (hf : ∀ u v : V, D.Adj u v → f u < f v) : D.IsAcyclic := by
  have htr : ∀ {u v : V}, Relation.TransGen D.Adj u v → f u < f v := by
    intro u v h; induction h with
    | single hadj => exact hf _ _ hadj
    | tail _ hadj ih => exact lt_trans ih (hf _ _ hadj)
  rw [Digraph.isAcyclic_iff]; exact fun v hvv ↦ Nat.lt_irrefl (f v) (htr hvv)

private lemma essentialGraph_eq_ofSimpleGraph_of_no_immorality {V : Type*} [Finite V]
    {D : Digraph V} (hD : D.IsAcyclic) (himm : ∀ a b c : V, ¬ D.IsImmorality a b c) :
    D.essentialGraph = MixedGraph.ofSimpleGraph D.toSimpleGraphInclusive := by
  have hpat_noarc : ∀ u v : V, ¬ D.patternGraph.arc u v := fun u v h ↦ by
    obtain ⟨_, w, hw⟩ := (hD.patternGraph_arc_iff u v).mp h; exact himm u v w hw
  have hpat_eq : D.patternGraph = MixedGraph.ofSimpleGraph D.toSimpleGraphInclusive := by
    ext u v
    · simp only [Digraph.patternGraph_digon_adj, MixedGraph.ofSimpleGraph_digon,
        toSimpleGraphInclusive_adj_iff, hpat_noarc, not_false_eq_true, and_true]
    · simp only [MixedGraph.ofSimpleGraph_arc, iff_false]; exact hpat_noarc u v
  have h13 : D.patternGraph.IsMeek13Closed := by
    rw [hpat_eq, MixedGraph.isMeek13Closed_iff, MixedGraph.isMeek1Closed_iff,
      MixedGraph.isMeek2Closed_iff, MixedGraph.isMeek3Closed_iff]
    refine ⟨fun _ _ h ↦ ?_, fun _ _ h ↦ ?_, fun _ _ h ↦ ?_⟩
    · obtain ⟨_, _, ha, _⟩ := MixedGraph.meekRule1_iff.mp h; simp at ha
    · obtain ⟨_, _, ha, _⟩ := MixedGraph.meekRule2_iff.mp h; simp at ha
    · obtain ⟨_, _, _, _, _, _, _, ha, _⟩ := MixedGraph.meekRule3_iff.mp h; simp at ha
  exact (hD.eq_essentialGraph_of_meek13Reach_patternGraph
    (MixedGraph.meek13Reach_iff.mpr .refl) h13).symm.trans hpat_eq

private lemma represents_ofSimpleGraph_of_no_immorality {V : Type*} {S : SimpleGraph V}
    {D' : Digraph V} (hD' : D'.IsAcyclic) (hsk : D'.toSimpleGraphInclusive = S)
    (himm : ∀ a b c : V, ¬ D'.IsImmorality a b c) :
    (MixedGraph.ofSimpleGraph S).Represents D' := by
  rw [MixedGraph.represents_iff]
  refine ⟨hD', ?_, fun _ _ h ↦ by simp at h, fun u w v hw ↦ False.elim (himm u w v hw)⟩
  simpa using hsk

private lemma isNormalizedTiered_three {V : Type*} [Fintype V] {τ : TieredOrdering V}
    (hcard : 3 ≤ Fintype.card V) (hb : ∀ v : V, 1 ≤ τ v ∧ τ v ≤ 3)
    (v₁ v₂ v₃ : V) (h1 : τ v₁ = 1) (h2 : τ v₂ = 2) (h3 : τ v₃ = 3) :
    IsNormalizedTiered τ 3 := by
  rw [isNormalizedTiered_iff]; refine ⟨hcard, hb, fun t ht1 ht3 ↦ ?_⟩
  rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl
  exacts [⟨v₁, h1⟩, ⟨v₂, h2⟩, ⟨v₃, h3⟩]

private lemma isSimplePath_three {V : Type*} {S : SimpleGraph V} {a b c : V}
    (hab : S.Adj a b) (hbc : S.Adj b c) (hac : a ≠ c) :
    IsSimplePath (MixedGraph.ofSimpleGraph S) [a, b, c] := by
  rw [isSimplePath_iff]; refine ⟨by simp, by simp [hab.ne, hac, hbc.ne], fun i hi ↦ ?_⟩
  simp only [List.length_cons, List.length_nil] at hi
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [hab, hbc]

private lemma two_infix_of_getElem {V : Type*} {π : List V} {a b : V}
    (h : 1 < π.length) (h0 : π[0]'(by omega) = a) (h1 : π[1]'h = b) :
    [a, b].IsInfix π := by
  rcases π with _ | ⟨x, _ | ⟨y, rest⟩⟩ <;> simp at h
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
  subst h0 h1; exact ⟨[], rest, by simp⟩

private lemma getElem_eq_of_eq {V : Type*} {π : List V} {k₁ k₂ : ℕ}
    (hk₁ : k₁ < π.length) (hk₂ : k₂ < π.length) (h : k₁ = k₂) :
    π[k₁]'hk₁ = π[k₂]'hk₂ := by subst h; rfl

private lemma isSimplePath_reverse {V : Type*} {G : MixedGraph V} {π : List V}
    (h : IsSimplePath G π) : IsSimplePath G π.reverse := by
  rw [isSimplePath_iff] at h ⊢; rcases h with ⟨hne, hnodup, hadj⟩
  refine ⟨by simpa using hne, List.nodup_reverse.mpr hnodup, fun i hi ↦ ?_⟩
  simp only [List.length_reverse] at hi; rw [List.getElem_reverse, List.getElem_reverse]
  convert (hadj (π.length - 2 - i) (by omega)).symm using 1 <;>
    exact getElem_eq_of_eq _ _ (by omega)

private lemma isUnshieldedPath_reverse {V : Type*} {G : MixedGraph V} {π : List V}
    (h : IsUnshieldedPath G π) : IsUnshieldedPath G π.reverse := by
  rw [isUnshieldedPath_iff] at h ⊢
  refine ⟨isSimplePath_reverse h.1, fun i hi hadj ↦ ?_⟩
  simp only [List.length_reverse] at hi; rw [List.getElem_reverse, List.getElem_reverse] at hadj
  apply h.2 (π.length - 3 - i) (by omega)
  convert hadj.symm using 1 <;> exact getElem_eq_of_eq _ _ (by omega)

private lemma isEarliestPath_reverse {V : Type*} {G : MixedGraph V} {τ : TieredOrdering V}
    {π : List V} (h : IsEarliestPath G τ π) : IsEarliestPath G τ π.reverse := by
  rw [isEarliestPath_iff] at h ⊢
  refine ⟨isSimplePath_reverse h.1, fun ⟨π₁, sub, hsp, hearl, hlen, hsub1, hsub2⟩ ↦ ?_⟩
  obtain ⟨v, hv1, hv2⟩ := isEarlierPath_iff.mp hearl
  refine h.2 ⟨π₁.reverse, sub.reverse, isSimplePath_reverse hsp,
    isEarlierPath_iff.mpr ⟨v, List.mem_reverse.mpr hv1, fun w hw ↦ hv2 w (List.mem_reverse.mpr hw)⟩,
    by simpa using hlen, List.reverse_infix.mpr hsub1, by simpa using List.reverse_infix.mpr hsub2⟩

private lemma isUnshielded_earliest_not_infix_pair {V : Type*} {S : SimpleGraph V}
    {τ : TieredOrdering V} {v₀ v₁ v₂ v₃ : V} (h01 : S.Adj v₀ v₁) (h12 : S.Adj v₁ v₂)
    (h02 : S.Adj v₀ v₂) (hN1 : ∀ x : V, S.Adj v₁ x → x ≠ v₂ → S.Adj x v₂)
    (hN2 : ∀ x : V, S.Adj v₂ x → x ≠ v₁ → x ≠ v₃ → S.Adj x v₁)
    (hN3 : ∀ x : V, S.Adj v₃ x → x = v₂)
    (ht1 : τ v₀ < τ v₁) (ht2 : τ v₀ < τ v₂) (ht3 : τ v₀ < τ v₃)
    {π : List V} (hU : IsUnshieldedPath (MixedGraph.ofSimpleGraph S) π)
    (hE : IsEarliestPath (MixedGraph.ofSimpleGraph S) τ π)
    (i : ℕ) (hi : i + 1 < π.length) :
    ¬ ((π[i]'(by omega) = v₁ ∧ π[i + 1]'hi = v₂) ∨
      (π[i]'(by omega) = v₂ ∧ π[i + 1]'hi = v₁)) := by
  have h12_mem : ∀ {π' : List V}, IsUnshieldedPath (MixedGraph.ofSimpleGraph S) π' →
      IsEarliestPath (MixedGraph.ofSimpleGraph S) τ π' →
      ∀ j : ℕ, ∀ hj : j + 1 < π'.length,
      π'[j]'(by omega) = v₁ → π'[j + 1]'hj = v₂ → False := by
    intro π' hU' hE' j hj hj1 hj2
    rw [isUnshieldedPath_iff, isSimplePath_iff] at hU'; rcases hU' with ⟨⟨_, hnodup, hadj⟩, hunsh⟩
    have hj0 : j = 0 := by
      by_contra hne
      have hpre := hadj (j - 1) (by omega)
      simp only [MixedGraph.underlyingGraph_ofSimpleGraph,
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hne), hj1] at hpre
      have hs := hN1 _ hpre.symm (hj2 ▸ hnodup.getElem_inj_iff.ne.mpr (by omega))
      apply hunsh (j - 1) (by omega); simp only [MixedGraph.underlyingGraph_ofSimpleGraph]
      rw [getElem_eq_of_eq (k₁ := j - 1 + 2) (k₂ := j + 1) (by omega) hj (by omega), hj2]; exact hs
    subst hj0
    have hmem : ∀ w ∈ π', w = v₁ ∨ w = v₂ ∨ w = v₃ := by
      intro w hw; rw [List.mem_iff_getElem] at hw; obtain ⟨k, hk, rfl⟩ := hw
      have step : ∀ (m : ℕ) (hm : m < π'.length), m = 2 → π'[m]'hm = v₃ := by
        intro m hm hm2; subst hm2
        have h12' := hadj 1 hm; simp only [MixedGraph.underlyingGraph_ofSimpleGraph, hj2] at h12'
        have hno02 := hunsh 0 hm; simp only [MixedGraph.underlyingGraph_ofSimpleGraph, hj1] at hno02
        by_contra hne3
        exact hno02 (hN2 _ h12' (hj1 ▸ hnodup.getElem_inj_iff.ne.mpr (by omega)) hne3).symm
      have hk_le : k ≤ 2 := by
        by_contra hgt
        have h34 := hadj 2 (by omega)
        simp only [MixedGraph.underlyingGraph_ofSimpleGraph, step 2 (by omega) rfl] at h34
        exact (hnodup.getElem_inj_iff.ne.mpr (by decide : (3 : ℕ) ≠ 1)) (hj2 ▸ hN3 _ h34)
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      exacts [.inl hj1, .inr (.inl hj2), .inr (.inr (step 2 hk rfl))]
    refine (isEarliestPath_iff.mp hE').2 ⟨[v₀, v₁, v₂], [v₁, v₂],
      isSimplePath_three h01 h12 h02.ne,
      isEarlierPath_iff.mpr ⟨v₀, by simp, fun w hw ↦ ?_⟩, by simp, ⟨[v₀], [], by simp⟩,
      two_infix_of_getElem hj hj1 hj2⟩
    rcases hmem w hw with rfl | rfl | rfl <;> assumption
  rintro (⟨h1, h2⟩ | ⟨h2, h1⟩)
  · exact h12_mem hU hE i hi h1 h2
  · have hr1 : π.reverse[π.length - 2 - i]'(by simp; omega) = v₁ := by
      rw [List.getElem_reverse]; exact (getElem_eq_of_eq _ hi (by omega)).trans h1
    have hr2 : π.reverse[π.length - 2 - i + 1]'(by simp; omega) = v₂ := by
      rw [List.getElem_reverse]; exact (getElem_eq_of_eq _ (by omega) (by omega)).trans h2
    exact h12_mem (isUnshieldedPath_reverse hU) (isEarliestPath_reverse hE)
      (π.length - 2 - i) (by simp; omega) hr1 hr2

private lemma earliestUnshielded_crossTier_mono {V : Type*} {C : MixedGraph V} {S : SimpleGraph V}
    (τ₁ τ₂ : TieredOrdering V) (hC : C.digon = S)
    (v₀ v₁ v₂ v₃ : V) (h01 : S.Adj v₀ v₁) (h12 : S.Adj v₁ v₂) (h02 : S.Adj v₀ v₂)
    (hN1 : ∀ x : V, S.Adj v₁ x → x ≠ v₂ → S.Adj x v₂)
    (hN2 : ∀ x : V, S.Adj v₂ x → x ≠ v₁ → x ≠ v₃ → S.Adj x v₁)
    (hN3 : ∀ x : V, S.Adj v₃ x → x = v₂)
    (ht1 : τ₂ v₀ < τ₂ v₁) (ht2 : τ₂ v₀ < τ₂ v₂) (ht3 : τ₂ v₀ < τ₂ v₃)
    (hmono : ∀ u v : V, S.Adj u v →
      ¬ ((u = v₁ ∧ v = v₂) ∨ (u = v₂ ∧ v = v₁)) → τ₂ u < τ₂ v → τ₁ u < τ₁ v)
    {π : List V} (hU : IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π)
    (hE : IsEarliestPath (MixedGraph.ofSimpleGraph C.digon) τ₂ π)
    (i : ℕ) (hi : i + 1 < π.length) :
    (IsCrossTierEdge (tieredUndirected C τ₂) τ₂ (π[i]'(by omega)) (π[i + 1]'hi) →
      IsCrossTierEdge (tieredUndirected C τ₁) τ₁ (π[i]'(by omega)) (π[i + 1]'hi)) ∧
    (IsCrossTierEdge (tieredUndirected C τ₂) τ₂ (π[i + 1]'hi) (π[i]'(by omega)) →
      IsCrossTierEdge (tieredUndirected C τ₁) τ₁ (π[i + 1]'hi) (π[i]'(by omega))) := by
  rw [hC] at hU hE
  have hnot := isUnshielded_earliest_not_infix_pair h01 h12 h02 hN1 hN2 hN3 ht1 ht2 ht3 hU hE i hi
  have hadj := (isSimplePath_iff.mp (isUnshieldedPath_iff.mp hU).1).2.2 i hi
  rw [MixedGraph.underlyingGraph_ofSimpleGraph] at hadj
  simp only [isCrossTierEdge_iff, tieredUndirected_arc, hC]
  refine ⟨fun ⟨⟨hs, hlt⟩, _⟩ ↦ ?_, fun ⟨⟨hs, hlt⟩, _⟩ ↦ ?_⟩
  · have hm := hmono _ _ hadj hnot hlt; exact ⟨⟨hs, hm⟩, hm⟩
  · have hnot' : ¬ ((π[i + 1]'hi = v₁ ∧ π[i]'(by omega) = v₂) ∨
        (π[i + 1]'hi = v₂ ∧ π[i]'(by omega) = v₁)) := by
      rintro (⟨a, b⟩ | ⟨a, b⟩) <;> exact hnot (by tauto)
    have hm := hmono _ _ hadj.symm hnot' hlt; exact ⟨⟨hs, hm⟩, hm⟩

private lemma isMeek1InitialCrossTier_of_no_unshielded_pred {V : Type*} {S : SimpleGraph V}
    {τ : TieredOrdering V} {v₁ v₂ : V} (h12 : S.Adj v₁ v₂) (hlt : τ v₁ < τ v₂)
    (hN1 : ∀ x : V, S.Adj v₁ x → x ≠ v₂ → S.Adj x v₂) :
    IsMeek1InitialCrossTier (MixedGraph.ofSimpleGraph S) τ v₁ v₂ := by
  rw [isMeek1InitialCrossTier_iff]; refine ⟨by simpa using h12, hlt, ?_⟩
  rintro ⟨π, hU, hlen, _, _, h2, h1⟩
  rw [isUnshieldedPath_iff, isSimplePath_iff] at hU; rcases hU with ⟨⟨_, hnodup, hadj⟩, hunsh⟩
  have hpre := hadj (π.length - 3) (by omega)
  simp only [MixedGraph.underlyingGraph_ofSimpleGraph, MixedGraph.ofSimpleGraph_digon] at hpre
  rw [getElem_eq_of_eq (k₁ := π.length - 3 + 1) (k₂ := π.length - 2) (by omega) (by omega)
    (by omega), h2] at hpre
  have hs := hN1 _ hpre.symm (h1 ▸ hnodup.getElem_inj_iff.ne.mpr (by omega))
  apply hunsh (π.length - 3) (by omega)
  simp only [MixedGraph.underlyingGraph_ofSimpleGraph, MixedGraph.ofSimpleGraph_digon]
  rw [getElem_eq_of_eq (k₁ := π.length - 3 + 2) (k₂ := π.length - 1) (by omega) (by omega)
    (by omega), h1]; exact hs

private lemma isFullyShieldedEdge_iff_forall {V : Type*} {G : MixedGraph V} {u v : V} :
    IsFullyShieldedEdge G u v ↔ G.underlyingGraph.Adj u v ∧
      ∀ w : V, (G.underlyingGraph.Adj u w ∧ w ≠ v) ↔ (G.underlyingGraph.Adj v w ∧ w ≠ u) := by
  simp only [isFullyShieldedEdge_iff, Set.ext_iff, Set.mem_sdiff, SimpleGraph.mem_neighborSet,
    Set.mem_singleton_iff]

private lemma connected_fin5_of_star {S : SimpleGraph (Fin 5)}
    (h01 : S.Adj 0 1) (h02 : S.Adj 0 2) (h23 : S.Adj 2 3) (h04 : S.Adj 0 4) : S.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hr : ∀ x : Fin 5, S.Reachable 0 x := fun x ↦ by
    fin_cases x
    exacts [.refl 0, h01.reachable, h02.reachable, h02.reachable.trans h23.reachable, h04.reachable]
  exact (hr u).symm.trans (hr v)

private lemma counterexample_core {V : Type*} {D D' : Digraph V}
    (τ₁ τ₂ : TieredOrdering V) (hD : D.IsAcyclic) (hCPDAG : D.essentialGraph.IsCPDAG)
    (hC : D.essentialGraph = MixedGraph.ofSimpleGraph D.toSimpleGraphInclusive)
    (hrep_alt : D.essentialGraph.Represents D')
    (henc1 : DigraphEncodes D (tieredKnowledge τ₁))
    (henc2 : DigraphEncodes D (tieredKnowledge τ₂))
    (henc_alt : DigraphEncodes D' (tieredKnowledge τ₁))
    (v₁ v₂ : V) (hlt12 : τ₂ v₁ < τ₂ v₂) (h12 : D.Adj v₁ v₂) (hnot12 : ¬ D'.Adj v₁ v₂)
    (hN1 : ∀ x : V, D.toSimpleGraphInclusive.Adj v₁ x → x ≠ v₂ →
      D.toSimpleGraphInclusive.Adj x v₂) :
    IsConsistentKnowledge D.essentialGraph (tieredKnowledge τ₁) ∧
    IsConsistentKnowledge D.essentialGraph (tieredKnowledge τ₂) ∧
    (essentialMPDAG D.essentialGraph (tieredKnowledge τ₂)).arc v₁ v₂ ∧
    ¬ (essentialMPDAG D.essentialGraph (tieredKnowledge τ₁)).arc v₁ v₂ ∧
    ¬ IsMoreInformative D.essentialGraph (tieredKnowledge τ₁) (tieredKnowledge τ₂) ∧
    IsMeek1InitialCrossTier D.essentialGraph τ₂ v₁ v₂ := by
  have hrep : D.essentialGraph.Represents D := hD.essentialGraph_represents_self
  have hcon1 : ConsistentWith D.essentialGraph (tieredKnowledge τ₁) :=
    consistentWith_iff.mpr ⟨D, hrep, henc1⟩
  have hcon2 : ConsistentWith D.essentialGraph (tieredKnowledge τ₂) :=
    consistentWith_iff.mpr ⟨D, hrep, henc2⟩
  have hS12 : D.toSimpleGraphInclusive.Adj v₁ v₂ := by
    rw [toSimpleGraphInclusive_adj_iff]
    exact ⟨by rintro rfl; exact hD.not_transGen_self v₁ (.single h12), .inl h12⟩
  have hadj12 : D.essentialGraph.underlyingGraph.Adj v₁ v₂ := by
    rw [hC, MixedGraph.underlyingGraph_ofSimpleGraph]; exact hS12
  have harc2 : (essentialMPDAG D.essentialGraph (tieredKnowledge τ₂)).arc v₁ v₂ := by
    rw [essentialMPDAG_arc]; refine ⟨hadj12, hcon2, fun G hrepG hencG ↦ ?_⟩
    rcases (toSimpleGraphInclusive_adj_iff G v₁ v₂).mp
        (hrepG.toSimpleGraphInclusive_eq ▸ hadj12) with ⟨_, huv | hvu⟩
    · exact huv
    · exact absurd ((digraphEncodes_tieredKnowledge_iff G τ₂).mp hencG hvu) (not_le_of_gt hlt12)
  have hnarc1 : ¬ (essentialMPDAG D.essentialGraph (tieredKnowledge τ₁)).arc v₁ v₂ := fun ha ↦
    hnot12 ((essentialMPDAG_arc D.essentialGraph (tieredKnowledge τ₁) v₁ v₂).mp ha |>.2.2
      D' hrep_alt henc_alt)
  have hnmore : ¬ IsMoreInformative D.essentialGraph (tieredKnowledge τ₁) (tieredKnowledge τ₂) :=
    fun h ↦ hnarc1 ((isContainedIn_iff.mp (isMoreInformative_iff.mp h)).2 v₁ v₂ harc2)
  have hm1 : IsMeek1InitialCrossTier D.essentialGraph τ₂ v₁ v₂ := by
    rw [hC]; exact isMeek1InitialCrossTier_of_no_unshielded_pred hS12 hlt12 hN1
  exact ⟨isConsistentKnowledge_iff.mpr ⟨hCPDAG, hcon1⟩,
    isConsistentKnowledge_iff.mpr ⟨hCPDAG, hcon2⟩, harc2, hnarc1, hnmore, hm1⟩

end Helpers

section Theorem2Counterexample

/-- Underlying 4-vertex DAG on `Fin 4` (`W=0, A=1, B=2, C=3`) with arcs
`0 → 1`, `0 → 2`, `1 → 2`, `2 → 3`. -/
def errataDag4 : Digraph (Fin 4) :=
  ⟨fun u v ↦ ([(0, 1), (0, 2), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)).elem (u, v) = true⟩

private lemma errataDag4_elem (u v : Fin 4) :
    errataDag4.Adj u v ↔
      ([(0, 1), (0, 2), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)).elem (u, v) = true := by
  with_unfolding_all exact Iff.rfl

/-- Adjacency characterization of `errataDag4`. -/
@[simp] theorem errataDag4_adj (u v : Fin 4) :
    errataDag4.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) := by
  rw [errataDag4_elem]; simp [Prod.ext_iff]

/-- Markov-equivalent alternative DAG flipping `1 ↔ 2`: `0 → 2`, `0 → 1`, `2 → 1`, `2 → 3`. -/
def errataDag4_alt : Digraph (Fin 4) :=
  ⟨fun u v ↦ ([(0, 2), (0, 1), (2, 1), (2, 3)] : List (Fin 4 × Fin 4)).elem (u, v) = true⟩

private lemma errataDag4_alt_elem (u v : Fin 4) :
    errataDag4_alt.Adj u v ↔
      ([(0, 2), (0, 1), (2, 1), (2, 3)] : List (Fin 4 × Fin 4)).elem (u, v) = true := by
  with_unfolding_all exact Iff.rfl

/-- Adjacency characterization of `errataDag4_alt`. -/
@[simp] theorem errataDag4_alt_adj (u v : Fin 4) :
    errataDag4_alt.Adj u v ↔
      (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) := by
  rw [errataDag4_alt_elem]; simp [Prod.ext_iff]

/-- CPDAG of `errataDag4` (connected chordal graph with zero v-structures). -/
def errataCpdag4 : MixedGraph (Fin 4) := errataDag4.essentialGraph

/-- Definitional unfolding of `errataCpdag4`. -/
lemma errataCpdag4_def : errataCpdag4 = errataDag4.essentialGraph := by with_unfolding_all rfl

/-- First tiered ordering on `Fin 4`: `τ₁ = (1, 2, 2, 2)` (`T = 2`). -/
def tau4_1 : TieredOrdering (Fin 4) := ![1, 2, 2, 2]

/-- Pointwise evaluation of `tau4_1`. -/
@[simp] theorem tau4_1_apply (v : Fin 4) : tau4_1 v = ![1, 2, 2, 2] v := by with_unfolding_all rfl

/-- Second tiered ordering on `Fin 4`: `τ₂ = (1, 2, 3, 3)` (`T = 3`). -/
def tau4_2 : TieredOrdering (Fin 4) := ![1, 2, 3, 3]

/-- Pointwise evaluation of `tau4_2`. -/
@[simp] theorem tau4_2_apply (v : Fin 4) : tau4_2 v = ![1, 2, 3, 3] v := by with_unfolding_all rfl

/-- `errataDag4` is acyclic. -/
theorem isAcyclic_errataDag4 : errataDag4.IsAcyclic :=
  isAcyclic_of_lt Fin.val fun u v h ↦ by rw [errataDag4_elem] at h; revert u v h; decide

/-- `errataDag4_alt` is acyclic. -/
theorem isAcyclic_errataDag4_alt : errataDag4_alt.IsAcyclic :=
  isAcyclic_of_lt ![0, 2, 1, 3] fun u v h ↦ by rw [errataDag4_alt_elem] at h; revert u v h; decide

/-- `errataDag4` has no immoralities. -/
theorem errataDag4_no_immorality (a b c : Fin 4) : ¬ errataDag4.IsImmorality a b c := by
  intro h; rw [Digraph.isImmorality_iff] at h; simp only [errataDag4_elem] at h
  revert a b c h; decide

/-- `errataCpdag4` is completely undirected (`MixedGraph.ofSimpleGraph ...`). -/
theorem errataCpdag4_eq_ofSimpleGraph :
    errataCpdag4 = MixedGraph.ofSimpleGraph errataDag4.toSimpleGraphInclusive := by
  rw [errataCpdag4_def]
  exact essentialGraph_eq_ofSimpleGraph_of_no_immorality isAcyclic_errataDag4
    errataDag4_no_immorality

/-- `errataCpdag4` is a CPDAG. -/
theorem isCPDAG_errataCpdag4 : errataCpdag4.IsCPDAG := by
  rw [errataCpdag4_def]; exact isAcyclic_errataDag4.isCPDAG_essentialGraph

/-- `errataCpdag4.digon` is connected. -/
theorem connected_errataCpdag4_digon : errataCpdag4.digon.Connected := by
  rw [errataCpdag4_eq_ofSimpleGraph, MixedGraph.ofSimpleGraph_digon]; refine ⟨fun u v ↦ ?_⟩
  have h01 : errataDag4.toSimpleGraphInclusive.Adj 0 1 := by
    rw [toSimpleGraphInclusive_adj_iff, errataDag4_elem, errataDag4_elem]; decide
  have h02 : errataDag4.toSimpleGraphInclusive.Adj 0 2 := by
    rw [toSimpleGraphInclusive_adj_iff, errataDag4_elem, errataDag4_elem]; decide
  have h23 : errataDag4.toSimpleGraphInclusive.Adj 2 3 := by
    rw [toSimpleGraphInclusive_adj_iff, errataDag4_elem, errataDag4_elem]; decide
  have hr : ∀ x : Fin 4, errataDag4.toSimpleGraphInclusive.Reachable 0 x := fun x ↦ by
    fin_cases x; exacts [.refl 0, h01.reachable, h02.reachable, h02.reachable.trans h23.reachable]
  exact (hr u).symm.trans (hr v)

/-- `errataCpdag4` represents `errataDag4_alt`. -/
theorem errataCpdag4_represents_alt : errataCpdag4.Represents errataDag4_alt := by
  rw [errataCpdag4_eq_ofSimpleGraph]
  refine represents_ofSimpleGraph_of_no_immorality isAcyclic_errataDag4_alt ?_ fun a b c h ↦ ?_
  · ext u v; simp only [toSimpleGraphInclusive_adj_iff, errataDag4_alt_elem, errataDag4_elem]
    revert u v; decide
  · rw [Digraph.isImmorality_iff] at h; simp only [errataDag4_alt_elem] at h; revert a b c h; decide

private lemma star0_earliest_iff {τ : TieredOrdering (Fin 4)}
    (h0 : τ 0 = 1) (hpos : ∀ x : Fin 4, x ≠ 0 → 1 < τ x) {π : List (Fin 4)} :
    IsEarliestPath (MixedGraph.ofSimpleGraph errataDag4.toSimpleGraphInclusive) τ π ↔
      IsSimplePath (MixedGraph.ofSimpleGraph errataDag4.toSimpleGraphInclusive) π ∧
        (2 ≤ π.length → 0 ∈ π) := by
  constructor
  · intro hE; rw [isEarliestPath_iff] at hE; refine ⟨hE.1, fun hlen ↦ ?_⟩; by_contra h0mem
    have h01 := (isSimplePath_iff.mp hE.1).2.2 0 hlen
    simp only [Nat.zero_add, MixedGraph.underlyingGraph_ofSimpleGraph,
      toSimpleGraphInclusive_adj_iff, errataDag4_adj] at h01
    have hne0a : π[0]'(by omega) ≠ 0 := fun h ↦ h0mem (h ▸ List.getElem_mem (by omega))
    have hne0b : π[1]'hlen ≠ 0 := fun h ↦ h0mem (h ▸ List.getElem_mem hlen)
    have hadj : ∀ a b : Fin 4,
        (a = 0 ∧ b = 1 ∨ a = 0 ∧ b = 2 ∨ a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 3) →
          errataDag4.toSimpleGraphInclusive.Adj a b := fun a b h ↦ by
      simp only [toSimpleGraphInclusive_adj_iff, errataDag4_adj]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have hp : ∀ w ∈ π, τ 0 < τ w := fun w hw ↦ h0 ▸ hpos w (fun h ↦ h0mem (h ▸ hw))
    rcases h01 with ⟨_, (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) |
        (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
    · exact absurd h1 hne0a
    · exact absurd h1 hne0a
    · exact hE.2 ⟨[0, 1, 2], [1, 2], isSimplePath_three (hadj 0 1 (by simp)) (hadj 1 2 (by simp))
        (by decide), isEarlierPath_iff.mpr ⟨0, by simp, hp⟩, by simp, ⟨[0], [], by simp⟩,
        two_infix_of_getElem hlen h1 h2⟩
    · exact hE.2 ⟨[0, 2, 3], [2, 3], isSimplePath_three (hadj 0 2 (by simp)) (hadj 2 3 (by simp))
        (by decide), isEarlierPath_iff.mpr ⟨0, by simp, hp⟩, by simp, ⟨[0], [], by simp⟩,
        two_infix_of_getElem hlen h1 h2⟩
    · exact absurd h1 hne0b
    · exact absurd h1 hne0b
    · exact hE.2 ⟨[2, 1, 0], [2, 1], isSimplePath_three (hadj 1 2 (by simp)).symm
        (hadj 0 1 (by simp)).symm (by decide), isEarlierPath_iff.mpr ⟨0, by simp, hp⟩, by simp,
        ⟨[], [0], by simp⟩, two_infix_of_getElem hlen h2 h1⟩
    · exact hE.2 ⟨[3, 2, 0], [3, 2], isSimplePath_three (hadj 2 3 (by simp)).symm
        (hadj 0 2 (by simp)).symm (by decide), isEarlierPath_iff.mpr ⟨0, by simp, hp⟩, by simp,
        ⟨[], [0], by simp⟩, two_infix_of_getElem hlen h2 h1⟩
  · rintro ⟨hsp, himp⟩; rw [isEarliestPath_iff]
    refine ⟨hsp, fun ⟨_, _, _, hpe, hlen, _, hsub⟩ ↦ ?_⟩
    obtain ⟨v, _, hv⟩ := isEarlierPath_iff.mp hpe
    have h0mem := himp (hlen.trans hsub.length_le)
    rcases eq_or_ne v 0 with rfl | hne
    · exact Nat.lt_irrefl _ (hv 0 h0mem)
    · exact Nat.not_lt_of_ge (h0 ▸ (hpos v hne).le) (hv 0 h0mem)

private lemma dag4_crossTier_mono (τ₁ τ₂ : TieredOrdering (Fin 4))
    (ht0 : τ₂ 0 < τ₂ 1 ∧ τ₂ 0 < τ₂ 2 ∧ τ₂ 0 < τ₂ 3)
    (hmono : ∀ u v : Fin 4, errataDag4.toSimpleGraphInclusive.Adj u v →
      ¬ ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)) → τ₂ u < τ₂ v → τ₁ u < τ₁ v)
    {π : List (Fin 4)} (hU : IsUnshieldedPath (MixedGraph.ofSimpleGraph errataCpdag4.digon) π)
    (hE : IsEarliestPath (MixedGraph.ofSimpleGraph errataCpdag4.digon) τ₂ π)
    (i : ℕ) (hi : i + 1 < π.length) :
    ((tieredUndirected errataCpdag4 τ₂).arc (π[i]'(by omega)) (π[i + 1]'hi) →
      (tieredUndirected errataCpdag4 τ₁).arc (π[i]'(by omega)) (π[i + 1]'hi)) ∧
    ((tieredUndirected errataCpdag4 τ₂).arc (π[i + 1]'hi) (π[i]'(by omega)) →
      (tieredUndirected errataCpdag4 τ₁).arc (π[i + 1]'hi) (π[i]'(by omega))) := by
  have hS : errataCpdag4.digon = errataDag4.toSimpleGraphInclusive := by
    rw [errataCpdag4_eq_ofSimpleGraph, MixedGraph.ofSimpleGraph_digon]
  have hm := earliestUnshielded_crossTier_mono τ₁ τ₂ hS 0 1 2 3
    (by simp [toSimpleGraphInclusive_adj_iff]) (by simp [toSimpleGraphInclusive_adj_iff])
    (by simp [toSimpleGraphInclusive_adj_iff])
    (fun x ↦ by simp only [toSimpleGraphInclusive_adj_iff, errataDag4_elem]; revert x; decide)
    (fun x ↦ by simp only [toSimpleGraphInclusive_adj_iff, errataDag4_elem]; revert x; decide)
    (fun x ↦ by simp only [toSimpleGraphInclusive_adj_iff, errataDag4_elem]; revert x; decide)
    ht0.1 ht0.2.1 ht0.2.2 hmono hU hE i hi
  simp only [isCrossTierEdge_iff] at hm
  exact ⟨fun h ↦ (hm.1 ⟨h, (tieredUndirected_arc _ _ _ _).mp h |>.2⟩).1,
    fun h ↦ (hm.2 ⟨h, (tieredUndirected_arc _ _ _ _).mp h |>.2⟩).1⟩

/-- Complete Theorem 2 sufficiency counterexample on `Fin 4`: all standing
hypotheses (`IsCPDAG`, distinctness, normalization, compatibility, refinement, joint consistency),
both graphical conditions (i) and (ii) hold, yet `essentialMPDAG` differs at `1 → 2`. -/
theorem theorem_2_sufficiency_counterexample :
    errataCpdag4.IsCPDAG ∧ errataCpdag4.digon.Connected ∧ errataCpdag4.digon.IsChordal ∧
    tau4_1 ≠ tau4_2 ∧ IsNormalizedTiered tau4_1 2 ∧ IsNormalizedTiered tau4_2 3 ∧
    IsCompatibleTiered tau4_1 tau4_2 ∧ IsFinerTiered tau4_2 tau4_1 ∧
    IsConsistentKnowledge errataCpdag4 (tieredKnowledge tau4_1) ∧
    IsConsistentKnowledge errataCpdag4 (tieredKnowledge tau4_2) ∧
    (∀ π : List (Fin 4),
      (IsEarliestPath (MixedGraph.ofSimpleGraph errataCpdag4.digon) tau4_1 π ↔
        IsEarliestPath (MixedGraph.ofSimpleGraph errataCpdag4.digon) tau4_2 π) ∧
      (IsUnshieldedPath (MixedGraph.ofSimpleGraph errataCpdag4.digon) π →
        IsEarliestPath (MixedGraph.ofSimpleGraph errataCpdag4.digon) tau4_1 π →
        ∀ (i : ℕ) (hi : i + 1 < π.length),
          ((tieredUndirected errataCpdag4 tau4_1).arc (π[i]'(by omega)) (π[i + 1]'hi) ↔
            (tieredUndirected errataCpdag4 tau4_2).arc (π[i]'(by omega)) (π[i + 1]'hi)) ∧
          ((tieredUndirected errataCpdag4 tau4_1).arc (π[i + 1]'hi) (π[i]'(by omega)) ↔
            (tieredUndirected errataCpdag4 tau4_2).arc (π[i + 1]'hi) (π[i]'(by omega))))) ∧
    (∀ u v : Fin 4, IsFullyShieldedEdge errataCpdag4 u v →
      (IsCrossTierEdge (tieredUndirected errataCpdag4 tau4_1) tau4_1 u v ↔
        IsCrossTierEdge (tieredUndirected errataCpdag4 tau4_2) tau4_2 u v) ∧
      ((tieredUndirected errataCpdag4 tau4_1).arc u v ↔
        (tieredUndirected errataCpdag4 tau4_2).arc u v)) ∧
    ((essentialMPDAG errataCpdag4 (tieredKnowledge tau4_2)).arc 1 2 ∧
      ¬ (essentialMPDAG errataCpdag4 (tieredKnowledge tau4_1)).arc 1 2 ∧
      essentialMPDAG errataCpdag4 (tieredKnowledge tau4_1) ≠
        essentialMPDAG errataCpdag4 (tieredKnowledge tau4_2)) ∧
    IsMeek1InitialCrossTier errataCpdag4 tau4_2 1 2 := by
  have hS : errataCpdag4.digon = errataDag4.toSimpleGraphInclusive := by
    rw [errataCpdag4_eq_ofSimpleGraph, MixedGraph.ofSimpleGraph_digon]
  have hearl : ∀ π : List (Fin 4),
      IsEarliestPath (MixedGraph.ofSimpleGraph errataCpdag4.digon) tau4_1 π ↔
        IsEarliestPath (MixedGraph.ofSimpleGraph errataCpdag4.digon) tau4_2 π := fun π ↦ by
    rw [hS]
    exact (star0_earliest_iff (by simp) (by simp only [tau4_1_apply]; decide)).trans
      (star0_earliest_iff (by simp) (by simp only [tau4_2_apply]; decide)).symm
  have hcore := counterexample_core tau4_1 tau4_2 isAcyclic_errataDag4 isCPDAG_errataCpdag4
    (errataCpdag4_def ▸ errataCpdag4_eq_ofSimpleGraph)
    (errataCpdag4_def ▸ errataCpdag4_represents_alt)
    (by rw [digraphEncodes_tieredKnowledge_iff]; simp only [errataDag4_elem, tau4_1_apply]; decide)
    (by rw [digraphEncodes_tieredKnowledge_iff]; simp only [errataDag4_elem, tau4_2_apply]; decide)
    (by rw [digraphEncodes_tieredKnowledge_iff]
        simp only [errataDag4_alt_elem, tau4_1_apply]; decide)
    1 2 (by simp) (by simp) (by simp)
    (fun x ↦ by simp only [toSimpleGraphInclusive_adj_iff, errataDag4_elem]; revert x; decide)
  rw [← errataCpdag4_def] at hcore
  refine ⟨isCPDAG_errataCpdag4, connected_errataCpdag4_digon, isCPDAG_errataCpdag4.isChordal_digon,
    fun h ↦ by
      have := congrFun h 2; simp only [tau4_1_apply, tau4_2_apply] at this; revert this; decide,
    ?_, isNormalizedTiered_three (by decide) (by simp only [tau4_2_apply]; decide) 0 1 2
      (by simp) (by simp) (by simp),
    by rw [isCompatibleTiered_iff]; simp only [tau4_1_apply, tau4_2_apply]; decide,
    by rw [isFinerTiered_iff]; simp only [tau4_1_apply, tau4_2_apply]; decide,
    hcore.1, hcore.2.1, fun π ↦ ⟨hearl π, fun hU hE i hi ↦ ?_⟩, fun u v ↦ ?_,
    ⟨hcore.2.2.1, hcore.2.2.2.1, fun h ↦ hcore.2.2.2.1 (h ▸ hcore.2.2.1)⟩, hcore.2.2.2.2.2⟩
  · rw [isNormalizedTiered_iff]; simp only [tau4_1_apply]
    refine ⟨by decide, by decide, fun t ht1 ht2 ↦ ?_⟩
    rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl; exacts [⟨0, by decide⟩, ⟨1, by decide⟩]
  · have hm₁ := dag4_crossTier_mono tau4_2 tau4_1 (by simp) (fun u v hadj hnot hlt ↦ by
      simp only [toSimpleGraphInclusive_adj_iff, errataDag4_elem, tau4_1_apply, tau4_2_apply]
        at hadj hlt ⊢
      revert u v hadj hnot hlt; decide) hU hE i hi
    have hm₂ := dag4_crossTier_mono tau4_1 tau4_2 (by simp) (fun u v hadj hnot hlt ↦ by
      simp only [toSimpleGraphInclusive_adj_iff, errataDag4_elem, tau4_1_apply, tau4_2_apply]
        at hadj hlt ⊢
      revert u v hadj hnot hlt; decide) hU ((hearl π).mp hE) i hi
    exact ⟨⟨hm₁.1, hm₂.1⟩, ⟨hm₁.2, hm₂.2⟩⟩
  · rw [isFullyShieldedEdge_iff_forall, errataCpdag4_eq_ofSimpleGraph,
      MixedGraph.underlyingGraph_ofSimpleGraph]
    simp only [isCrossTierEdge_iff, tieredUndirected_arc, MixedGraph.ofSimpleGraph_digon,
      toSimpleGraphInclusive_adj_iff, errataDag4_elem, tau4_1_apply, tau4_2_apply]
    revert u v; decide

end Theorem2Counterexample

section Corollary4CaseIVCounterexample

/-- Underlying 5-vertex DAG on `Fin 5` (`K_4` on `{0, 1, 2, 4}` plus pendant `2 → 3`). -/
def errataDag5a : Digraph (Fin 5) :=
  ⟨fun u v ↦ ([(0, 4), (0, 1), (4, 1), (0, 2), (4, 2), (1, 2), (2, 3)] :
    List (Fin 5 × Fin 5)).elem (u, v) = true⟩

private lemma errataDag5a_elem (u v : Fin 5) :
    errataDag5a.Adj u v ↔ ([(0, 4), (0, 1), (4, 1), (0, 2), (4, 2), (1, 2), (2, 3)] :
      List (Fin 5 × Fin 5)).elem (u, v) = true := by
  with_unfolding_all exact Iff.rfl

/-- Adjacency characterization of `errataDag5a`. -/
@[simp] theorem errataDag5a_adj (u v : Fin 5) :
    errataDag5a.Adj u v ↔ (u = 0 ∧ v = 4) ∨ (u = 0 ∧ v = 1) ∨ (u = 4 ∧ v = 1) ∨
      (u = 0 ∧ v = 2) ∨ (u = 4 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) := by
  rw [errataDag5a_elem]; simp [Prod.ext_iff]

/-- Markov-equivalent alternative DAG flipping `1 ↔ 2` on `errataDag5a`. -/
def errataDag5a_alt : Digraph (Fin 5) :=
  ⟨fun u v ↦ ([(0, 4), (0, 2), (4, 2), (0, 1), (4, 1), (2, 1), (2, 3)] :
    List (Fin 5 × Fin 5)).elem (u, v) = true⟩

private lemma errataDag5a_alt_elem (u v : Fin 5) :
    errataDag5a_alt.Adj u v ↔ ([(0, 4), (0, 2), (4, 2), (0, 1), (4, 1), (2, 1), (2, 3)] :
      List (Fin 5 × Fin 5)).elem (u, v) = true := by
  with_unfolding_all exact Iff.rfl

/-- Adjacency characterization of `errataDag5a_alt`. -/
@[simp] theorem errataDag5a_alt_adj (u v : Fin 5) :
    errataDag5a_alt.Adj u v ↔ (u = 0 ∧ v = 4) ∨ (u = 0 ∧ v = 2) ∨ (u = 4 ∧ v = 2) ∨
      (u = 0 ∧ v = 1) ∨ (u = 4 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) := by
  rw [errataDag5a_alt_elem]; simp [Prod.ext_iff]

/-- CPDAG of `errataDag5a`. -/
def errataCpdag5a : MixedGraph (Fin 5) := errataDag5a.essentialGraph

/-- Definitional unfolding of `errataCpdag5a`. -/
lemma errataCpdag5a_def : errataCpdag5a = errataDag5a.essentialGraph := by with_unfolding_all rfl

/-- First tiered ordering on `Fin 5` for case `(iv)`: `τ₁ = (1, 3, 3, 3, 2)`. -/
def tau5a_1 : TieredOrdering (Fin 5) := ![1, 3, 3, 3, 2]

/-- Pointwise evaluation of `tau5a_1`. -/
@[simp] theorem tau5a_1_apply (v : Fin 5) : tau5a_1 v = ![1, 3, 3, 3, 2] v := by
  with_unfolding_all rfl

/-- Second tiered ordering on `Fin 5` for case `(iv)`: `τ₂ = (1, 2, 3, 3, 1)`. -/
def tau5a_2 : TieredOrdering (Fin 5) := ![1, 2, 3, 3, 1]

/-- Pointwise evaluation of `tau5a_2`. -/
@[simp] theorem tau5a_2_apply (v : Fin 5) : tau5a_2 v = ![1, 2, 3, 3, 1] v := by
  with_unfolding_all rfl

/-- `errataDag5a` is acyclic. -/
theorem isAcyclic_errataDag5a : errataDag5a.IsAcyclic :=
  isAcyclic_of_lt ![0, 2, 3, 4, 1] fun u v h ↦ by rw [errataDag5a_elem] at h; revert u v h; decide

/-- `errataDag5a_alt` is acyclic. -/
theorem isAcyclic_errataDag5a_alt : errataDag5a_alt.IsAcyclic :=
  isAcyclic_of_lt ![0, 3, 2, 4, 1] fun u v h ↦ by
    rw [errataDag5a_alt_elem] at h; revert u v h; decide

/-- `errataDag5a` has no immoralities. -/
theorem errataDag5a_no_immorality (a b c : Fin 5) : ¬ errataDag5a.IsImmorality a b c := by
  intro h; rw [Digraph.isImmorality_iff] at h; simp only [errataDag5a_elem] at h
  revert a b c h; decide

/-- `errataCpdag5a` is completely undirected (`MixedGraph.ofSimpleGraph ...`). -/
theorem errataCpdag5a_eq_ofSimpleGraph :
    errataCpdag5a = MixedGraph.ofSimpleGraph errataDag5a.toSimpleGraphInclusive := by
  rw [errataCpdag5a_def]
  exact essentialGraph_eq_ofSimpleGraph_of_no_immorality isAcyclic_errataDag5a
    errataDag5a_no_immorality

/-- `errataCpdag5a` is a CPDAG. -/
theorem isCPDAG_errataCpdag5a : errataCpdag5a.IsCPDAG := by
  rw [errataCpdag5a_def]; exact isAcyclic_errataDag5a.isCPDAG_essentialGraph

/-- `errataCpdag5a.digon` is connected. -/
theorem connected_errataCpdag5a_digon : errataCpdag5a.digon.Connected := by
  rw [errataCpdag5a_eq_ofSimpleGraph, MixedGraph.ofSimpleGraph_digon]
  exact connected_fin5_of_star (by simp [toSimpleGraphInclusive_adj_iff])
    (by simp [toSimpleGraphInclusive_adj_iff]) (by simp [toSimpleGraphInclusive_adj_iff])
    (by simp [toSimpleGraphInclusive_adj_iff])

/-- `errataCpdag5a` represents `errataDag5a_alt`. -/
theorem errataCpdag5a_represents_alt : errataCpdag5a.Represents errataDag5a_alt := by
  rw [errataCpdag5a_eq_ofSimpleGraph]
  refine represents_ofSimpleGraph_of_no_immorality isAcyclic_errataDag5a_alt ?_ fun a b c h ↦ ?_
  · ext u v; simp only [toSimpleGraphInclusive_adj_iff, errataDag5a_alt_elem, errataDag5a_elem]
    revert u v; decide
  · rw [Digraph.isImmorality_iff] at h; simp only [errataDag5a_alt_elem] at h
    revert a b c h; decide

/-- Exact classification of fully shielded edges in `errataCpdag5a`. -/
theorem errataCpdag5a_fullyShielded_iff (u v : Fin 5) :
    IsFullyShieldedEdge errataCpdag5a u v ↔
      (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
        (u = 4 ∧ v = 1) ∨ (u = 1 ∧ v = 4) := by
  rw [isFullyShieldedEdge_iff_forall, errataCpdag5a_eq_ofSimpleGraph,
    MixedGraph.underlyingGraph_ofSimpleGraph]
  simp only [toSimpleGraphInclusive_adj_iff, errataDag5a_elem]; revert u v; decide

/-- Complete Corollary 4 (`(i) ∧ (ii) ∧ (iv)`) counterexample on `Fin 5`: all standing hypotheses
and conditions `(i)`, `(ii)`, and `(iv)` (`3` vs `2` fully shielded cross-tier edges, with
additional edge `0 → 4`) hold, yet `¬ IsMoreInformative errataCpdag5a ...`. -/
theorem corollary_4_case_iv_counterexample :
    errataCpdag5a.IsCPDAG ∧ errataCpdag5a.digon.Connected ∧ errataCpdag5a.digon.IsChordal ∧
    tau5a_1 ≠ tau5a_2 ∧ IsNormalizedTiered tau5a_1 3 ∧ IsNormalizedTiered tau5a_2 3 ∧
    IsCompatibleTiered tau5a_1 tau5a_2 ∧
    IsConsistentKnowledge errataCpdag5a (tieredKnowledge tau5a_1) ∧
    IsConsistentKnowledge errataCpdag5a (tieredKnowledge tau5a_2) ∧
    (∀ π : List (Fin 5),
      IsUnshieldedPath (MixedGraph.ofSimpleGraph errataCpdag5a.digon) π →
      IsEarliestPath (MixedGraph.ofSimpleGraph errataCpdag5a.digon) tau5a_2 π →
      ∀ (i : ℕ) (hi : i + 1 < π.length),
        (IsCrossTierEdge (tieredUndirected errataCpdag5a tau5a_2) tau5a_2
            (π[i]'(by omega)) (π[i + 1]'hi) →
          IsCrossTierEdge (tieredUndirected errataCpdag5a tau5a_1) tau5a_1
            (π[i]'(by omega)) (π[i + 1]'hi)) ∧
        (IsCrossTierEdge (tieredUndirected errataCpdag5a tau5a_2) tau5a_2
            (π[i + 1]'hi) (π[i]'(by omega)) →
          IsCrossTierEdge (tieredUndirected errataCpdag5a tau5a_1) tau5a_1
            (π[i + 1]'hi) (π[i]'(by omega)))) ∧
    (∀ u v : Fin 5, IsFullyShieldedEdge errataCpdag5a u v →
      IsCrossTierEdge (tieredUndirected errataCpdag5a tau5a_2) tau5a_2 u v →
      IsCrossTierEdge (tieredUndirected errataCpdag5a tau5a_1) tau5a_1 u v) ∧
    (IsFullyShieldedEdge errataCpdag5a 0 4 ∧
      IsCrossTierEdge (tieredUndirected errataCpdag5a tau5a_1) tau5a_1 0 4 ∧
      ¬ IsCrossTierEdge (tieredUndirected errataCpdag5a tau5a_2) tau5a_2 0 4 ∧
      Set.ncard {p : Fin 5 × Fin 5 | IsFullyShieldedEdge errataCpdag5a p.1 p.2 ∧
        IsCrossTierEdge (tieredUndirected errataCpdag5a tau5a_2) tau5a_2 p.1 p.2} = 2 ∧
      Set.ncard {p : Fin 5 × Fin 5 | IsFullyShieldedEdge errataCpdag5a p.1 p.2 ∧
        IsCrossTierEdge (tieredUndirected errataCpdag5a tau5a_1) tau5a_1 p.1 p.2} = 3) ∧
    ((essentialMPDAG errataCpdag5a (tieredKnowledge tau5a_2)).arc 1 2 ∧
      ¬ (essentialMPDAG errataCpdag5a (tieredKnowledge tau5a_1)).arc 1 2 ∧
      ¬ IsMoreInformative errataCpdag5a (tieredKnowledge tau5a_1) (tieredKnowledge tau5a_2)) ∧
    IsMeek1InitialCrossTier errataCpdag5a tau5a_2 1 2 := by
  have hS : errataCpdag5a.digon = errataDag5a.toSimpleGraphInclusive := by
    rw [errataCpdag5a_eq_ofSimpleGraph, MixedGraph.ofSimpleGraph_digon]
  have hset2 : {p : Fin 5 × Fin 5 | IsFullyShieldedEdge errataCpdag5a p.1 p.2 ∧
      IsCrossTierEdge (tieredUndirected errataCpdag5a tau5a_2) tau5a_2 p.1 p.2} =
      ({(0, 1), (4, 1)} : Set (Fin 5 × Fin 5)) := by
    ext ⟨u, v⟩
    simp only [Set.mem_ofPred_eq, errataCpdag5a_fullyShielded_iff, isCrossTierEdge_iff,
      tieredUndirected_arc, hS, toSimpleGraphInclusive_adj_iff, errataDag5a_elem, tau5a_2_apply,
      Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    revert u v; decide
  have hset1 : {p : Fin 5 × Fin 5 | IsFullyShieldedEdge errataCpdag5a p.1 p.2 ∧
      IsCrossTierEdge (tieredUndirected errataCpdag5a tau5a_1) tau5a_1 p.1 p.2} =
      ({(0, 1), (4, 1), (0, 4)} : Set (Fin 5 × Fin 5)) := by
    ext ⟨u, v⟩
    simp only [Set.mem_ofPred_eq, errataCpdag5a_fullyShielded_iff, isCrossTierEdge_iff,
      tieredUndirected_arc, hS, toSimpleGraphInclusive_adj_iff, errataDag5a_elem, tau5a_1_apply,
      Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    revert u v; decide
  have hcore := counterexample_core tau5a_1 tau5a_2 isAcyclic_errataDag5a isCPDAG_errataCpdag5a
    (errataCpdag5a_def ▸ errataCpdag5a_eq_ofSimpleGraph)
    (errataCpdag5a_def ▸ errataCpdag5a_represents_alt)
    (by rw [digraphEncodes_tieredKnowledge_iff]
        simp only [errataDag5a_elem, tau5a_1_apply]; decide)
    (by rw [digraphEncodes_tieredKnowledge_iff]
        simp only [errataDag5a_elem, tau5a_2_apply]; decide)
    (by rw [digraphEncodes_tieredKnowledge_iff]
        simp only [errataDag5a_alt_elem, tau5a_1_apply]; decide)
    1 2 (by simp) (by simp) (by simp)
    (fun x ↦ by simp only [toSimpleGraphInclusive_adj_iff, errataDag5a_elem]; revert x; decide)
  rw [← errataCpdag5a_def] at hcore
  refine ⟨isCPDAG_errataCpdag5a, connected_errataCpdag5a_digon,
    isCPDAG_errataCpdag5a.isChordal_digon,
    fun h ↦ by
      have := congrFun h 1; simp only [tau5a_1_apply, tau5a_2_apply] at this; revert this; decide,
    isNormalizedTiered_three (by decide) (by simp only [tau5a_1_apply]; decide) 0 4 1
      (by simp) (by simp) (by simp),
    isNormalizedTiered_three (by decide) (by simp only [tau5a_2_apply]; decide) 0 1 2
      (by simp) (by simp) (by simp),
    by rw [isCompatibleTiered_iff]; simp only [tau5a_1_apply, tau5a_2_apply]; decide,
    hcore.1, hcore.2.1, fun π hU hE i hi ↦ ?_, fun u v ↦ ?_,
    ⟨(errataCpdag5a_fullyShielded_iff 0 4).mpr (.inl ⟨rfl, rfl⟩),
      by simp [isCrossTierEdge_iff, tieredUndirected_arc, hS, toSimpleGraphInclusive_adj_iff],
      by simp [isCrossTierEdge_iff, tieredUndirected_arc, hS],
      by rw [hset2, Set.ncard_pair (by decide)],
      by rw [hset1, Set.ncard_insert_of_notMem (by simp) (by simp), Set.ncard_pair (by decide)]⟩,
    ⟨hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2.1⟩, hcore.2.2.2.2.2⟩
  · exact earliestUnshielded_crossTier_mono tau5a_1 tau5a_2 hS 0 1 2 3
      (by simp [toSimpleGraphInclusive_adj_iff]) (by simp [toSimpleGraphInclusive_adj_iff])
      (by simp [toSimpleGraphInclusive_adj_iff])
      (fun x ↦ by simp only [toSimpleGraphInclusive_adj_iff, errataDag5a_elem]; revert x; decide)
      (fun x ↦ by simp only [toSimpleGraphInclusive_adj_iff, errataDag5a_elem]; revert x; decide)
      (fun x ↦ by simp only [toSimpleGraphInclusive_adj_iff, errataDag5a_elem]; revert x; decide)
      (by simp) (by simp) (by simp)
      (fun u v hadj hnot hlt ↦ by
        simp only [toSimpleGraphInclusive_adj_iff, errataDag5a_elem, tau5a_1_apply, tau5a_2_apply]
          at hadj hlt ⊢
        revert u v hadj hnot hlt; decide)
      hU hE i hi
  · simp only [errataCpdag5a_fullyShielded_iff, isCrossTierEdge_iff, tieredUndirected_arc, hS,
      toSimpleGraphInclusive_adj_iff, errataDag5a_elem, tau5a_1_apply, tau5a_2_apply]
    revert u v; decide

end Corollary4CaseIVCounterexample

section Corollary4CaseIIICounterexample

/-- Underlying 5-vertex DAG on `Fin 5` with arcs `4 → 0`, `0 → 1`, `0 → 2`, `1 → 2`, `2 → 3`. -/
def errataDag5b : Digraph (Fin 5) :=
  ⟨fun u v ↦ ([(4, 0), (0, 1), (0, 2), (1, 2), (2, 3)] : List (Fin 5 × Fin 5)).elem (u, v) =
    true⟩

private lemma errataDag5b_elem (u v : Fin 5) :
    errataDag5b.Adj u v ↔
      ([(4, 0), (0, 1), (0, 2), (1, 2), (2, 3)] : List (Fin 5 × Fin 5)).elem (u, v) = true := by
  with_unfolding_all exact Iff.rfl

/-- Adjacency characterization of `errataDag5b`. -/
@[simp] theorem errataDag5b_adj (u v : Fin 5) :
    errataDag5b.Adj u v ↔ (u = 4 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) := by
  rw [errataDag5b_elem]; simp [Prod.ext_iff]

/-- Markov-equivalent alternative DAG flipping `1 ↔ 2` on `errataDag5b`. -/
def errataDag5b_alt : Digraph (Fin 5) :=
  ⟨fun u v ↦ ([(4, 0), (0, 2), (0, 1), (2, 1), (2, 3)] : List (Fin 5 × Fin 5)).elem (u, v) =
    true⟩

private lemma errataDag5b_alt_elem (u v : Fin 5) :
    errataDag5b_alt.Adj u v ↔
      ([(4, 0), (0, 2), (0, 1), (2, 1), (2, 3)] : List (Fin 5 × Fin 5)).elem (u, v) = true := by
  with_unfolding_all exact Iff.rfl

/-- Adjacency characterization of `errataDag5b_alt`. -/
@[simp] theorem errataDag5b_alt_adj (u v : Fin 5) :
    errataDag5b_alt.Adj u v ↔ (u = 4 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 1) ∨
      (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) := by
  rw [errataDag5b_alt_elem]; simp [Prod.ext_iff]

/-- CPDAG of `errataDag5b`. -/
def errataCpdag5b : MixedGraph (Fin 5) := errataDag5b.essentialGraph

/-- Definitional unfolding of `errataCpdag5b`. -/
lemma errataCpdag5b_def : errataCpdag5b = errataDag5b.essentialGraph := by with_unfolding_all rfl

/-- First tiered ordering on `Fin 5` for case `(iii)`: `τ₁ = (2, 3, 3, 3, 1)`. -/
def tau5b_1 : TieredOrdering (Fin 5) := ![2, 3, 3, 3, 1]

/-- Pointwise evaluation of `tau5b_1`. -/
@[simp] theorem tau5b_1_apply (v : Fin 5) : tau5b_1 v = ![2, 3, 3, 3, 1] v := by
  with_unfolding_all rfl

/-- Second tiered ordering on `Fin 5` for case `(iii)`: `τ₂ = (1, 2, 3, 3, 1)`. -/
def tau5b_2 : TieredOrdering (Fin 5) := ![1, 2, 3, 3, 1]

/-- Pointwise evaluation of `tau5b_2`. -/
@[simp] theorem tau5b_2_apply (v : Fin 5) : tau5b_2 v = ![1, 2, 3, 3, 1] v := by
  with_unfolding_all rfl

/-- `errataDag5b` is acyclic. -/
theorem isAcyclic_errataDag5b : errataDag5b.IsAcyclic :=
  isAcyclic_of_lt ![1, 2, 3, 4, 0] fun u v h ↦ by rw [errataDag5b_elem] at h; revert u v h; decide

/-- `errataDag5b_alt` is acyclic. -/
theorem isAcyclic_errataDag5b_alt : errataDag5b_alt.IsAcyclic :=
  isAcyclic_of_lt ![1, 3, 2, 4, 0] fun u v h ↦ by
    rw [errataDag5b_alt_elem] at h; revert u v h; decide

/-- `errataDag5b` has no immoralities. -/
theorem errataDag5b_no_immorality (a b c : Fin 5) : ¬ errataDag5b.IsImmorality a b c := by
  intro h; rw [Digraph.isImmorality_iff] at h; simp only [errataDag5b_elem] at h
  revert a b c h; decide

/-- `errataCpdag5b` is completely undirected (`MixedGraph.ofSimpleGraph ...`). -/
theorem errataCpdag5b_eq_ofSimpleGraph :
    errataCpdag5b = MixedGraph.ofSimpleGraph errataDag5b.toSimpleGraphInclusive := by
  rw [errataCpdag5b_def]
  exact essentialGraph_eq_ofSimpleGraph_of_no_immorality isAcyclic_errataDag5b
    errataDag5b_no_immorality

/-- `errataCpdag5b` is a CPDAG. -/
theorem isCPDAG_errataCpdag5b : errataCpdag5b.IsCPDAG := by
  rw [errataCpdag5b_def]; exact isAcyclic_errataDag5b.isCPDAG_essentialGraph

/-- `errataCpdag5b.digon` is connected. -/
theorem connected_errataCpdag5b_digon : errataCpdag5b.digon.Connected := by
  rw [errataCpdag5b_eq_ofSimpleGraph, MixedGraph.ofSimpleGraph_digon]
  exact connected_fin5_of_star (by simp [toSimpleGraphInclusive_adj_iff])
    (by simp [toSimpleGraphInclusive_adj_iff]) (by simp [toSimpleGraphInclusive_adj_iff])
    (by simp [toSimpleGraphInclusive_adj_iff])

/-- `errataCpdag5b` represents `errataDag5b_alt`. -/
theorem errataCpdag5b_represents_alt : errataCpdag5b.Represents errataDag5b_alt := by
  rw [errataCpdag5b_eq_ofSimpleGraph]
  refine represents_ofSimpleGraph_of_no_immorality isAcyclic_errataDag5b_alt ?_ fun a b c h ↦ ?_
  · ext u v; simp only [toSimpleGraphInclusive_adj_iff, errataDag5b_alt_elem, errataDag5b_elem]
    revert u v; decide
  · rw [Digraph.isImmorality_iff] at h; simp only [errataDag5b_alt_elem] at h
    revert a b c h; decide

/-- `errataCpdag5b` has zero fully shielded edges. -/
theorem errataCpdag5b_no_fullyShielded (u v : Fin 5) :
    ¬ IsFullyShieldedEdge errataCpdag5b u v := by
  rw [isFullyShieldedEdge_iff_forall, errataCpdag5b_eq_ofSimpleGraph,
    MixedGraph.underlyingGraph_ofSimpleGraph]
  simp only [toSimpleGraphInclusive_adj_iff, errataDag5b_elem]; revert u v; decide

/-- Complete Corollary 4 (`(i) ∧ (ii) ∧ (iii)`) counterexample on `Fin 5`: all standing hypotheses,
`(i)`, `(ii)` (vacuously), and `(iii)` (via earliest unshielded path `[4, 0, 2, 3]` with first
cross-tier edge `4 → 0`) hold, yet `¬ IsMoreInformative errataCpdag5b ...`. -/
theorem corollary_4_case_iii_counterexample :
    errataCpdag5b.IsCPDAG ∧ errataCpdag5b.digon.Connected ∧ errataCpdag5b.digon.IsChordal ∧
    tau5b_1 ≠ tau5b_2 ∧ IsNormalizedTiered tau5b_1 3 ∧ IsNormalizedTiered tau5b_2 3 ∧
    IsCompatibleTiered tau5b_1 tau5b_2 ∧
    IsConsistentKnowledge errataCpdag5b (tieredKnowledge tau5b_1) ∧
    IsConsistentKnowledge errataCpdag5b (tieredKnowledge tau5b_2) ∧
    (∀ π : List (Fin 5),
      IsUnshieldedPath (MixedGraph.ofSimpleGraph errataCpdag5b.digon) π →
      IsEarliestPath (MixedGraph.ofSimpleGraph errataCpdag5b.digon) tau5b_2 π →
      ∀ (i : ℕ) (hi : i + 1 < π.length),
        (IsCrossTierEdge (tieredUndirected errataCpdag5b tau5b_2) tau5b_2
            (π[i]'(by omega)) (π[i + 1]'hi) →
          IsCrossTierEdge (tieredUndirected errataCpdag5b tau5b_1) tau5b_1
            (π[i]'(by omega)) (π[i + 1]'hi)) ∧
        (IsCrossTierEdge (tieredUndirected errataCpdag5b tau5b_2) tau5b_2
            (π[i + 1]'hi) (π[i]'(by omega)) →
          IsCrossTierEdge (tieredUndirected errataCpdag5b tau5b_1) tau5b_1
            (π[i + 1]'hi) (π[i]'(by omega)))) ∧
    (∀ u v : Fin 5, IsFullyShieldedEdge errataCpdag5b u v →
      IsCrossTierEdge (tieredUndirected errataCpdag5b tau5b_2) tau5b_2 u v →
      IsCrossTierEdge (tieredUndirected errataCpdag5b tau5b_1) tau5b_1 u v) ∧
    (IsUnshieldedPath (MixedGraph.ofSimpleGraph errataCpdag5b.digon) ([4, 0, 2, 3] : List (Fin 5)) ∧
      IsEarliestPath (MixedGraph.ofSimpleGraph errataCpdag5b.digon) tau5b_1
        ([4, 0, 2, 3] : List (Fin 5)) ∧
      (∀ w ∈ ([4, 0, 2, 3] : List (Fin 5)), tau5b_1 4 ≤ tau5b_1 w) ∧
      IsCrossTierEdge (tieredUndirected errataCpdag5b tau5b_1) tau5b_1 4 0 ∧
      ¬ IsCrossTierEdge (tieredUndirected errataCpdag5b tau5b_2) tau5b_2 4 0 ∧
      ¬ IsCrossTierEdge (tieredUndirected errataCpdag5b tau5b_2) tau5b_2 0 4) ∧
    ((essentialMPDAG errataCpdag5b (tieredKnowledge tau5b_2)).arc 1 2 ∧
      ¬ (essentialMPDAG errataCpdag5b (tieredKnowledge tau5b_1)).arc 1 2 ∧
      ¬ IsMoreInformative errataCpdag5b (tieredKnowledge tau5b_1) (tieredKnowledge tau5b_2)) ∧
    IsMeek1InitialCrossTier errataCpdag5b tau5b_2 1 2 := by
  have hS : errataCpdag5b.digon = errataDag5b.toSimpleGraphInclusive := by
    rw [errataCpdag5b_eq_ofSimpleGraph, MixedGraph.ofSimpleGraph_digon]
  have hsp4023 : IsSimplePath (MixedGraph.ofSimpleGraph errataCpdag5b.digon) [4, 0, 2, 3] := by
    rw [hS, isSimplePath_iff]; refine ⟨by simp, by decide, fun i hi ↦ ?_⟩
    simp only [List.length_cons, List.length_nil] at hi
    simp only [MixedGraph.underlyingGraph_ofSimpleGraph, toSimpleGraphInclusive_adj_iff,
      errataDag5b_adj]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp
  have hu4023 : IsUnshieldedPath (MixedGraph.ofSimpleGraph errataCpdag5b.digon) [4, 0, 2, 3] := by
    rw [isUnshieldedPath_iff]; refine ⟨hsp4023, fun i hi ↦ ?_⟩
    simp only [List.length_cons, List.length_nil] at hi; rw [hS]
    simp only [MixedGraph.underlyingGraph_ofSimpleGraph, toSimpleGraphInclusive_adj_iff,
      errataDag5b_adj]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
  have he4023 : IsEarliestPath (MixedGraph.ofSimpleGraph errataCpdag5b.digon) tau5b_1
      [4, 0, 2, 3] := by
    rw [isEarliestPath_iff]; refine ⟨hsp4023, fun ⟨_, _, _, hpe, _⟩ ↦ ?_⟩
    obtain ⟨v, _, hv⟩ := isEarlierPath_iff.mp hpe
    have hmin : ∀ x : Fin 5, tau5b_1 4 ≤ tau5b_1 x := by simp only [tau5b_1_apply]; decide
    exact Nat.not_lt_of_ge (hmin v) (hv 4 (by simp))
  have hcore := counterexample_core tau5b_1 tau5b_2 isAcyclic_errataDag5b isCPDAG_errataCpdag5b
    (errataCpdag5b_def ▸ errataCpdag5b_eq_ofSimpleGraph)
    (errataCpdag5b_def ▸ errataCpdag5b_represents_alt)
    (by rw [digraphEncodes_tieredKnowledge_iff]
        simp only [errataDag5b_elem, tau5b_1_apply]; decide)
    (by rw [digraphEncodes_tieredKnowledge_iff]
        simp only [errataDag5b_elem, tau5b_2_apply]; decide)
    (by rw [digraphEncodes_tieredKnowledge_iff]
        simp only [errataDag5b_alt_elem, tau5b_1_apply]; decide)
    1 2 (by simp) (by simp) (by simp)
    (fun x ↦ by simp only [toSimpleGraphInclusive_adj_iff, errataDag5b_elem]; revert x; decide)
  rw [← errataCpdag5b_def] at hcore
  refine ⟨isCPDAG_errataCpdag5b, connected_errataCpdag5b_digon,
    isCPDAG_errataCpdag5b.isChordal_digon,
    fun h ↦ by
      have := congrFun h 0; simp only [tau5b_1_apply, tau5b_2_apply] at this; revert this; decide,
    isNormalizedTiered_three (by decide) (by simp only [tau5b_1_apply]; decide) 4 0 1
      (by simp) (by simp) (by simp),
    isNormalizedTiered_three (by decide) (by simp only [tau5b_2_apply]; decide) 0 1 2
      (by simp) (by simp) (by simp),
    by rw [isCompatibleTiered_iff]; simp only [tau5b_1_apply, tau5b_2_apply]; decide,
    hcore.1, hcore.2.1, fun π hU hE i hi ↦ ?_,
    fun u v hfs _ ↦ False.elim (errataCpdag5b_no_fullyShielded u v hfs),
    ⟨hu4023, he4023, by simp only [tau5b_1_apply]; decide,
      by simp [isCrossTierEdge_iff, tieredUndirected_arc, hS, toSimpleGraphInclusive_adj_iff],
      by simp [isCrossTierEdge_iff, tieredUndirected_arc, hS],
      by simp [isCrossTierEdge_iff, tieredUndirected_arc, hS]⟩,
    ⟨hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2.1⟩, hcore.2.2.2.2.2⟩
  exact earliestUnshielded_crossTier_mono tau5b_1 tau5b_2 hS 0 1 2 3
    (by simp [toSimpleGraphInclusive_adj_iff]) (by simp [toSimpleGraphInclusive_adj_iff])
    (by simp [toSimpleGraphInclusive_adj_iff])
    (fun x ↦ by simp only [toSimpleGraphInclusive_adj_iff, errataDag5b_elem]; revert x; decide)
    (fun x ↦ by simp only [toSimpleGraphInclusive_adj_iff, errataDag5b_elem]; revert x; decide)
    (fun x ↦ by simp only [toSimpleGraphInclusive_adj_iff, errataDag5b_elem]; revert x; decide)
    (by simp) (by simp) (by simp)
    (fun u v hadj hnot hlt ↦ by
      simp only [toSimpleGraphInclusive_adj_iff, errataDag5b_elem, tau5b_1_apply, tau5b_2_apply]
        at hadj hlt ⊢
      revert u v hadj hnot hlt; decide)
    hU hE i hi

end Corollary4CaseIIICounterexample

end Papers.arxiv_2306_01638
