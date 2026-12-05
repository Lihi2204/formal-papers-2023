module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Richard Guo, Qingyuan Zhao, "Confounder
   selection via iterative graph expansion", arXiv:2309.06053, https://arxiv.org/abs/2309.06053,
   DOI: https://doi.org/10.1214/25-aos2577. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06053.Defs

/-!
# Equivalence of Ancestrally Unblocked Paths and Unblocked Simple Walks

This module formalizes Section 4.1 (`Figure 3`, unblocked walk vs. simple walk equivalence,
`Lemma 2`, and `Remark 4`) together with the complete proof in Appendix B.2 of `arXiv:2309.06053`
(*Confounder selection via iterative graph expansion* by F. Richard Guo and Qingyuan Zhao) on
`Statistics.DirectedMixedGraph V` under standard Lean axioms.

## Main declarations

- Concrete illustrative graphs and counterexamples (`Figure 3` and `Remark 4`):
  `fig3G1`, `fig3G2`, `fig3ColliderPathG1`, `fig3ColliderPathG2`, `fig3DetourWalkG1`,
  `fig3ConfADMG`, `rem3DAG`, `rem3NonSimpleWalk`, and their separation/blocking properties.
- Equivalence between existence of unblocked walks and existence of unblocked endpoint-simple walks:
  `IsWalkUnblocked.of_isSubwalk`, `nonempty_unblockedWalks_iff_nonempty_unblockedSimpleWalks`,
  `unblockedWalks_empty_iff_unblockedSimpleWalks_empty`.
- Walk–path equivalences (`Lemma 2`, `Appendix B.2`):
  `lemma2_directed_iff`, `lemma2_confArc_iff`, `lemma2_confPath_iff`, `lemma2_mConn_iff`, and their
  connection-relation counterparts `hasDirectedConn_iff_nonempty_unblockedSimpleDirectedWalks`,
  `hasConfArcConn_iff_nonempty_unblockedSimpleConfArcWalks`,
  `hasConfPathConn_iff_nonempty_unblockedSimpleConfWalks`, and
  `hasMConn_iff_nonempty_unblockedSimpleWalks`.
-/

public section

namespace Papers.arxiv_2309_06053

open Statistics Statistics.DirectedMixedGraph Relation Set

/-! ### Section 4.1 illustrative ADMGs (`Figure 3` and `Remark 4`) -/

section IllustrativeGraphs

/-- Four-vertex DAG $A \to D \leftarrow B$ with $D \to C$ on `Fin 4`
(`0 = A, 1 = B, 2 = C, 3 = D`). -/
def fig3G1 : DirectedMixedGraph (Fin 4) where
  directed := ⟨fun u v ↦ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 2)⟩
  bidirected := ⊥

@[simp, grind =] theorem fig3G1_directed_adj (u v : Fin 4) :
    fig3G1.directed.Adj u v ↔ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := by rfl

@[simp, grind =] theorem fig3G1_bidirected : fig3G1.bidirected = ⊥ := by rfl

/-- Four-vertex DAG $A \to D \leftarrow B$ with isolated vertex $C$ on `Fin 4`
(`0 = A, 1 = B, 2 = C, 3 = D`). -/
def fig3G2 : DirectedMixedGraph (Fin 4) where
  directed := ⟨fun u v ↦ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 3)⟩
  bidirected := ⊥

@[simp, grind =] theorem fig3G2_directed_adj (u v : Fin 4) :
    fig3G2.directed.Adj u v ↔ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 3) := by rfl

@[simp, grind =] theorem fig3G2_bidirected : fig3G2.bidirected = ⊥ := by rfl

private def fig3Rank : Fin 4 → ℕ
  | 0 => 0
  | 1 => 0
  | 3 => 1
  | 2 => 2

/-- `fig3G1` is an ADMG. -/
theorem isADMG_fig3G1 : fig3G1.IsADMG := by
  rw [isADMG_iff_forall_not_transGen]
  intro v hv
  have hlt : ∀ {a b : Fin 4}, TransGen fig3G1.directed.Adj a b → fig3Rank a < fig3Rank b := by
    intro a b ht
    induction ht with
    | single hadj =>
      rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    | tail _ hadj ih =>
      rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ih.trans (by decide)
  exact Nat.lt_irrefl _ (hlt hv)

/-- `fig3G2` is an ADMG. -/
theorem isADMG_fig3G2 : fig3G2.IsADMG := by
  rw [isADMG_iff_forall_not_transGen]
  intro v hv
  have hlt : ∀ {a b : Fin 4}, TransGen fig3G2.directed.Adj a b → fig3Rank a < fig3Rank b := by
    intro a b ht
    induction ht with
    | single hadj => rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    | tail _ hadj ih => rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ih.trans (by decide)
  exact Nat.lt_irrefl _ (hlt hv)

/-- The collider path $A \to D \leftarrow B$ (`0 → 3 ← 1`) in `fig3G1`. -/
def fig3ColliderPathG1 : fig3G1.Walk 0 1 :=
  .cons (.fwd ((fig3G1_directed_adj 0 3).mpr (Or.inl ⟨rfl, rfl⟩)))
    (.single (.bwd ((fig3G1_directed_adj 1 3).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))

/-- The collider path $A \to D \leftarrow B$ (`0 → 3 ← 1`) in `fig3G2`. -/
def fig3ColliderPathG2 : fig3G2.Walk 0 1 :=
  .cons (.fwd ((fig3G2_directed_adj 0 3).mpr (Or.inl ⟨rfl, rfl⟩)))
    (.single (.bwd ((fig3G2_directed_adj 1 3).mpr (Or.inr ⟨rfl, rfl⟩))))

/-- The four-step detour walk $A \to D \to C \leftarrow D \leftarrow B$ (`0 → 3 → 2 ← 3 ← 1`) in
`fig3G1`. -/
def fig3DetourWalkG1 : fig3G1.Walk 0 1 :=
  .cons (.fwd ((fig3G1_directed_adj 0 3).mpr (Or.inl ⟨rfl, rfl⟩)))
    (.cons (.fwd ((fig3G1_directed_adj 3 2).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
      (.cons (.bwd ((fig3G1_directed_adj 3 2).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
        (.single (.bwd ((fig3G1_directed_adj 1 3).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))

/-- Relative nature of ancestral blocking versus non-ancestral walk blocking on `fig3G1` and
`fig3G2`: $A \to D \leftarrow B$ is ancestrally unblocked given `{C}` in `fig3G1` and ancestrally
blocked given `{C}` in `fig3G2`, yet non-ancestrally walk-blocked given `{C}` in both graphs,
whereas $A \to D \to C \leftarrow D \leftarrow B$ is an unblocked simple walk given `{C}` in
`fig3G1`. -/
theorem fig3_blocking_comparison :
    fig3ColliderPathG1 ∈ unblockedAllPaths fig3G1 0 1 {2} ∧
      fig3ColliderPathG2 ∈ allPaths fig3G2 0 1 ∧
      ¬ fig3ColliderPathG2.IsAncestrallyUnblocked {2} ∧
      IsWalkBlocked fig3ColliderPathG1 {2} ∧
      IsWalkBlocked fig3ColliderPathG2 {2} ∧
      fig3DetourWalkG1 ∈ unblockedSimpleWalks fig3G1 0 1 {2} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_unblockedAllPaths_iff, mem_allPaths_iff, Walk.isAncestrallyUnblocked_iff]
    refine ⟨⟨by simp [fig3ColliderPathG1], by rw [Walk.isPath_iff]; simp [fig3ColliderPathG1]⟩,
      by simp [fig3ColliderPathG1], fun z hz ↦ ?_⟩
    simp only [fig3ColliderPathG1, Walk.colliders_cons_cons, Walk.colliders_cons_nil,
      Step.hasTermHead_fwd, Step.hasInitHead_bwd, Bool.and_self, ↓reduceIte,
      List.mem_singleton] at hz
    subst hz
    exact mem_ancestorSet_iff_reflTransGen.mpr ⟨2, rfl, .single (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  · rw [mem_allPaths_iff]
    exact ⟨by simp [fig3ColliderPathG2], by rw [Walk.isPath_iff]; simp [fig3ColliderPathG2]⟩
  · rw [Walk.isAncestrallyUnblocked_iff]
    rintro ⟨_, hcol⟩
    have h3 : (3 : Fin 4) ∈ fig3G2.ancestorSet {2} :=
      hcol 3 (by simp [fig3ColliderPathG2])
    obtain ⟨c, hc, hrel⟩ := mem_ancestorSet_iff_reflTransGen.mp h3
    rw [mem_singleton_iff] at hc
    subst hc
    cases hrel with
    | tail _ hadj =>
      rcases (fig3G2_directed_adj _ 2).mp hadj with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
  · rw [isWalkBlocked_iff]
    exact Or.inr ⟨3, by simp [fig3ColliderPathG1], by decide⟩
  · rw [isWalkBlocked_iff]
    exact Or.inr ⟨3, by simp [fig3ColliderPathG2], by decide⟩
  · rw [mem_unblockedSimpleWalks_iff, mem_unblockedWalks_iff, isWalkUnblocked_iff,
      isSimpleWalk_iff]
    refine ⟨⟨by simp [fig3DetourWalkG1], fun z hz ↦ ?_, fun z hz ↦ ?_⟩,
      by simp [fig3DetourWalkG1], by decide, ?_, ?_⟩
    · simp only [fig3DetourWalkG1, Walk.nonColliders_cons_cons,
        Walk.nonColliders_cons_nil, Step.hasTermHead_fwd, Step.hasInitHead_fwd,
        Step.hasInitHead_bwd, Step.hasTermHead_bwd, Bool.and_false, Bool.and_self,
        Bool.false_and, ↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      rcases hz with rfl | rfl <;> decide
    · simpa [fig3DetourWalkG1] using hz
    · simp [fig3DetourWalkG1]
    · simp [fig3DetourWalkG1]

/-- Four-vertex ADMG $A \leftrightarrow D \leftrightarrow B$ with $D \to C$ on `Fin 4`
(`0 = A, 1 = B, 2 = C, 3 = D`), witnessing that `unblockedConfoundingPaths` need not be a subset of
`unblockedConfWalks`. -/
def fig3ConfADMG : DirectedMixedGraph (Fin 4) where
  directed := ⟨fun u v ↦ u = 3 ∧ v = 2⟩
  bidirected :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)
      symm := ⟨fun _ _ h ↦ by tauto⟩
      loopless := ⟨fun v h ↦ by
        rcases h with ⟨rfl, h'⟩ | ⟨h', rfl⟩ | ⟨rfl, h'⟩ | ⟨h', rfl⟩ <;>
          exact absurd h' (by decide)⟩ }

@[simp, grind =] theorem fig3ConfADMG_directed_adj (u v : Fin 4) :
    fig3ConfADMG.directed.Adj u v ↔ u = 3 ∧ v = 2 := by rfl

@[simp, grind =] theorem fig3ConfADMG_bidirected_adj (u v : Fin 4) :
    fig3ConfADMG.bidirected.Adj u v ↔
      (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) := by rfl

/-- `fig3ConfADMG` is an ADMG in which `unblockedConfoundingPaths fig3ConfADMG 0 1 {2}` is not
contained in `unblockedConfWalks fig3ConfADMG 0 1 {2}`. -/
theorem fig3ConfADMG_not_subset_unblockedConfWalks :
    fig3ConfADMG.IsADMG ∧
      ¬ (unblockedConfoundingPaths fig3ConfADMG 0 1 {2} ⊆
        unblockedConfWalks fig3ConfADMG 0 1 {2}) := by
  refine ⟨?_, ?_⟩
  · rw [isADMG_iff_forall_not_transGen]
    intro v hv
    have hlt : ∀ {a b : Fin 4}, TransGen fig3ConfADMG.directed.Adj a b → b < a := by
      intro a b ht
      induction ht with
      | single hadj => rcases hadj with ⟨rfl, rfl⟩; decide
      | tail _ hadj ih => rcases hadj with ⟨rfl, rfl⟩; exact Nat.lt_trans (by decide) ih
    exact Nat.lt_irrefl _ (hlt hv)
  · intro hsub
    let s₁ : fig3ConfADMG.Step 0 3 :=
      .bidir ((fig3ConfADMG_bidirected_adj 0 3).mpr (Or.inl ⟨rfl, rfl⟩))
    let s₂ : fig3ConfADMG.Step 3 1 :=
      .bidir ((fig3ConfADMG_bidirected_adj 3 1).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    let p : fig3ConfADMG.Walk 0 1 := .cons s₁ (.single s₂)
    have hp : p ∈ unblockedConfoundingPaths fig3ConfADMG 0 1 {2} := by
      rw [mem_unblockedConfoundingPaths_iff, mem_confoundingPaths_iff,
        Walk.isAncestrallyUnblocked_iff]
      refine ⟨⟨by simp [p], by rw [Walk.isPath_iff]; simp [p], by simp [p, s₁],
        by simp [p, s₂]⟩, by simp [p, s₁, s₂], fun z hz ↦ ?_⟩
      have hz3 : z = 3 := by simpa [p, s₁, s₂] using hz
      subst hz3
      exact mem_ancestorSet_iff_reflTransGen.mpr ⟨2, rfl, .single ⟨rfl, rfl⟩⟩
    have hp_walk : p ∈ unblockedConfWalks fig3ConfADMG 0 1 {2} := hsub hp
    rw [mem_unblockedConfWalks_iff, mem_unblockedWalks_iff, isWalkUnblocked_iff] at hp_walk
    have hw := hp_walk.1.2.2 3 (by simp [p, s₁, s₂])
    exact absurd hw (by decide)

/-- Three-vertex chain DAG $C \to A \to B$ on `Fin 3` (`0 = A, 1 = B, 2 = C`). -/
def rem3DAG : DirectedMixedGraph (Fin 3) where
  directed := ⟨fun u v ↦ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 1)⟩
  bidirected := ⊥

@[simp, grind =] theorem rem3DAG_directed_adj (u v : Fin 3) :
    rem3DAG.directed.Adj u v ↔ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 1) := by rfl

@[simp, grind =] theorem rem3DAG_bidirected : rem3DAG.bidirected = ⊥ := by rfl

private def rem3Rank : Fin 3 → ℕ
  | 2 => 0
  | 0 => 1
  | 1 => 2

/-- `rem3DAG` is an ADMG. -/
theorem isADMG_rem3DAG : rem3DAG.IsADMG := by
  rw [isADMG_iff_forall_not_transGen]
  intro v hv
  have hlt : ∀ {a b : Fin 3}, TransGen rem3DAG.directed.Adj a b → rem3Rank a < rem3Rank b := by
    intro a b ht
    induction ht with
    | single hadj => rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    | tail _ hadj ih => rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ih.trans (by decide)
  exact Nat.lt_irrefl _ (hlt hv)

/-- The non-simple unblocked walk $A \leftarrow C \to A \to B$ (`0 ← 2 → 0 → 1`) in `rem3DAG`. -/
def rem3NonSimpleWalk : rem3DAG.Walk 0 1 :=
  .cons (.bwd ((rem3DAG_directed_adj 2 0).mpr (Or.inl ⟨rfl, rfl⟩)))
    (.cons (.fwd ((rem3DAG_directed_adj 2 0).mpr (Or.inl ⟨rfl, rfl⟩)))
      (.single (.fwd ((rem3DAG_directed_adj 0 1).mpr (Or.inr ⟨rfl, rfl⟩)))))

/-- On `rem3DAG` ($C \to A \to B$), `rem3NonSimpleWalk` ($A \leftarrow C \to A \to B$) is an
unblocked confounding walk given `∅` (`hasInitHead = true`, `hasTermHead = true`) that is not
endpoint-simple, whereas no path from `A` to `B` in `rem3DAG` starts with an arrowhead into `A`
(`hasInitHead = true`). -/
theorem rem3_nonSimpleWalk_no_matching_path :
    rem3NonSimpleWalk ∈ unblockedConfWalks rem3DAG 0 1 ∅ ∧
      ¬ IsSimpleWalk rem3NonSimpleWalk ∧
      (∀ p : rem3DAG.Walk 0 1, p.IsPath → p.hasInitHead = false) ∧
      unblockedConfoundingPaths rem3DAG 0 1 ∅ = ∅ := by
  have hpath_init : ∀ p : rem3DAG.Walk 0 1, p.IsPath → p.hasInitHead = false := by
    intro p hp
    cases p with
    | cons s₁ q =>
      cases s₁ with
      | fwd _ => simp
      | bidir h => exact False.elim h
      | bwd h₁ =>
        rcases (rem3DAG_directed_adj _ 0).mp h₁ with ⟨rfl, _⟩ | ⟨_, h⟩
        · cases q with
          | cons s₂ r =>
            have hk0 : ∀ {k : Fin 3}, rem3DAG.Step 2 k → k = 0 := by
              intro k hs
              cases hs with
              | fwd h₂ =>
                rcases (rem3DAG_directed_adj 2 k).mp h₂ with ⟨_, rfl⟩ | ⟨h, _⟩
                · rfl
                · exact absurd h (by decide)
              | bwd h₂ =>
                rcases (rem3DAG_directed_adj k 2).mp h₂ with ⟨_, h⟩ | ⟨_, h⟩ <;>
                  exact absurd h (by decide)
              | bidir h₂ => exact False.elim h₂
            obtain rfl := hk0 s₂
            rw [Walk.isPath_iff, Walk.support_cons, Walk.support_cons, List.nodup_cons] at hp
            exact False.elim (hp.1 (List.mem_cons_of_mem 2 r.start_mem_support))
        · exact absurd h (by decide)
  refine ⟨?_, ?_, hpath_init, ?_⟩
  · rw [mem_unblockedConfWalks_iff, mem_unblockedWalks_iff, isWalkUnblocked_iff]
    exact ⟨⟨by simp [rem3NonSimpleWalk], by simp, by simp [rem3NonSimpleWalk]⟩,
      by simp [rem3NonSimpleWalk], by simp [rem3NonSimpleWalk]⟩
  · rw [isSimpleWalk_iff]
    rintro ⟨_, _, h0, _⟩
    exact h0 (by simp [rem3NonSimpleWalk])
  · ext p
    simp only [mem_unblockedConfoundingPaths_iff, mem_confoundingPaths_iff, mem_empty_iff_false,
      iff_false, not_and]
    intro ⟨_, hp, hinit, _⟩ _
    rw [hpath_init p hp] at hinit
    exact Bool.noConfusion hinit

end IllustrativeGraphs

/-! ### Subwalk closure and equivalence of unblocked walks with unblocked simple walks -/

section WalkSimpleEquivalence
variable {V : Type*}

/-- Every contiguous subwalk of a non-ancestrally unblocked walk is non-ancestrally unblocked. -/
theorem IsWalkUnblocked.of_isSubwalk {G : DirectedMixedGraph V} {x y A B : V} {q : G.Walk x y}
    {w : G.Walk A B} {C : Set V} (hsub : q.IsSubwalk w) (hw : IsWalkUnblocked w C) :
    IsWalkUnblocked q C := by
  rw [isWalkUnblocked_iff] at hw ⊢
  exact ⟨fun z hz ↦ hw.1 z (hsub.nonColliders_subset hz),
    fun z hz ↦ hw.2 z (hsub.colliders_subset hz)⟩

/-- Every `unblockedSimpleWalks` element belongs to `unblockedWalks`. -/
theorem unblockedSimpleWalks_subset_unblockedWalks (G : DirectedMixedGraph V) (A B : V)
    (C : Set V) : unblockedSimpleWalks G A B C ⊆ unblockedWalks G A B C := by
  intro w hw
  exact (mem_unblockedSimpleWalks_iff.mp hw).1

/-- Between distinct vertices `A ≠ B`, there exists an unblocked walk given `C` if and only if
there exists an unblocked endpoint-simple walk given `C`. -/
theorem nonempty_unblockedWalks_iff_nonempty_unblockedSimpleWalks {G : DirectedMixedGraph V}
    {A B : V} {C : Set V} (hne : A ≠ B) :
    (unblockedWalks G A B C).Nonempty ↔ (unblockedSimpleWalks G A B C).Nonempty := by
  classical
  refine ⟨fun ⟨w, hw_mem⟩ ↦ ?_,
    fun h ↦ h.mono (unblockedSimpleWalks_subset_unblockedWalks G A B C)⟩
  obtain ⟨hl, hw⟩ := mem_unblockedWalks_iff.mp hw_mem
  have hstep1 : ∃ w₁ : G.Walk A B, 0 < w₁.length ∧ IsWalkUnblocked w₁ C ∧
      A ∉ w₁.interiorSupport := by
    by_cases hA : A ∈ w.interiorSupport
    · obtain ⟨u₁, u₂, _, hu₂, rfl, hA_not⟩ := Walk.exists_last_interior_split hA
      exact ⟨u₂, hu₂, hw.of_isSubwalk (Walk.isSubwalk_append_right u₁ u₂), hA_not⟩
    · exact ⟨w, hl, hw, hA⟩
  obtain ⟨w₁, hl₁, hw₁, hA₁⟩ := hstep1
  by_cases hB : B ∈ w₁.interiorSupport
  · obtain ⟨v₁, v₂, hv₁, _, rfl, hB_not⟩ := Walk.exists_first_interior_split hB
    have hsub : v₁.IsSubwalk (v₁.append v₂) := Walk.isSubwalk_append_left v₁ v₂
    refine ⟨v₁, mem_unblockedSimpleWalks_iff.mpr ⟨mem_unblockedWalks_iff.mpr
      ⟨hv₁, hw₁.of_isSubwalk hsub⟩, isSimpleWalk_iff.mpr ⟨hv₁, hne,
      fun hA ↦ hA₁ (hsub.interiorSupport_subset hA), hB_not⟩⟩⟩
  · exact ⟨w₁, mem_unblockedSimpleWalks_iff.mpr ⟨mem_unblockedWalks_iff.mpr ⟨hl₁, hw₁⟩,
      isSimpleWalk_iff.mpr ⟨hl₁, hne, hA₁, hB⟩⟩⟩

/-- Between distinct vertices `A ≠ B`, the set of unblocked walks given `C` is empty if and only if
the set of unblocked endpoint-simple walks given `C` is empty. -/
theorem unblockedWalks_empty_iff_unblockedSimpleWalks_empty {G : DirectedMixedGraph V} {A B : V}
    {C : Set V} (hne : A ≠ B) :
    unblockedWalks G A B C = ∅ ↔ unblockedSimpleWalks G A B C = ∅ := by
  rw [← not_nonempty_iff_eq_empty, ← not_nonempty_iff_eq_empty,
    nonempty_unblockedWalks_iff_nonempty_unblockedSimpleWalks hne]

end WalkSimpleEquivalence

/-! ### Walk–path equivalences (`Lemma 2` and `Appendix B.2` proof) -/

section WalkPathEquivalence
variable {V : Type*}

/-! #### Endpoint-mark and directed-detour helpers (`⇒` direction of `Appendix B.2`) -/

private lemma directed_init_and_term {G : DirectedMixedGraph V} {u v : V} {p : G.Walk u v}
    (hl : 0 < p.length) (hp : p.IsDirected) :
    p.hasInitHead = false ∧ p.hasTermHead = true := by
  induction p with
  | nil => simp at hl
  | cons s q ih =>
    obtain ⟨hs, hq⟩ := Walk.isDirected_cons.mp hp
    refine ⟨by rw [Walk.hasInitHead_cons]; exact hs.hasInitHead, ?_⟩
    cases q with
    | nil => rw [Walk.hasTermHead_cons_nil]; exact hs.hasTermHead
    | cons s₂ r => rw [Walk.hasTermHead_cons_cons]; exact (ih (by simp) hq).2

private lemma reverseDirected_init_and_term {G : DirectedMixedGraph V} {u v : V} {p : G.Walk u v}
    (hl : 0 < p.length) (hp : p.IsReverseDirected) :
    p.hasInitHead = true ∧ p.hasTermHead = false := by
  have hrev := directed_init_and_term (by simpa using hl) (Walk.isDirected_reverse_iff.mpr hp)
  rw [Walk.hasInitHead_reverse, Walk.hasTermHead_reverse] at hrev
  exact ⟨hrev.2, hrev.1⟩

private lemma isReverseDirected_append_iff {G : DirectedMixedGraph V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w} :
    (p.append q).IsReverseDirected ↔ p.IsReverseDirected ∧ q.IsReverseDirected := by
  rw [← Walk.isDirected_reverse_iff, Walk.reverse_append, Walk.isDirected_append_iff,
    Walk.isDirected_reverse_iff, Walk.isDirected_reverse_iff, and_comm]

private lemma transGen_of_isReverseDirected_mem_support {G : DirectedMixedGraph V} {u v x : V}
    {p : G.Walk u v} (hp : p.IsReverseDirected) (hx : x ∈ p.support) (hne : x ≠ u) :
    TransGen G.directed.Adj x u := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hx
    exact absurd hx hne
  | @cons _ m _ s q ih =>
    obtain ⟨hs, hq⟩ := Walk.isReverseDirected_cons.mp hp
    rw [Walk.support_cons] at hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact absurd rfl hne
    · by_cases hxm : x = m
      · subst hxm; exact .single hs.adj
      · exact (ih hq hx' hxm).tail hs.adj

private noncomputable def colliderDetour {G : DirectedMixedGraph V} (C : Set V) (m : V) :
    G.Walk m m := by
  classical
  exact if hm : m ∈ G.ancestorSet C ∧ m ∉ C then
    let h := Walk.exists_isDirected_avoiding_of_mem_ancestorSet hm.1
    let γ := (Classical.choose_spec h).2.choose
    γ.append γ.reverse
  else
    .nil

private lemma colliderDetour_eq_nil_of_mem {G : DirectedMixedGraph V} {C : Set V} {m : V}
    (hm : m ∈ C) : colliderDetour (G := G) C m = .nil := by
  classical
  simp [colliderDetour, hm]

private lemma colliderDetour_eq_nil_of_not {G : DirectedMixedGraph V} {C : Set V} {m : V}
    (hm : ¬ (m ∈ G.ancestorSet C ∧ m ∉ C)) : colliderDetour (G := G) C m = .nil := by
  classical
  simp only [colliderDetour, dite_eq_right_iff]
  intro h
  exact absurd h hm

private lemma colliderDetour_spec {G : DirectedMixedGraph V} {C : Set V} {m : V}
    (hm_anc : m ∈ G.ancestorSet C) (hm_not : m ∉ C) :
    ∃ (c : V) (γ : G.Walk m c),
      c ∈ C ∧ 0 < γ.length ∧ γ.IsDirected ∧ (∀ x ∈ γ.interiorSupport, x ∉ C) ∧
      colliderDetour C m = γ.append γ.reverse := by
  classical
  have hm : m ∈ G.ancestorSet C ∧ m ∉ C := ⟨hm_anc, hm_not⟩
  let h := Walk.exists_isDirected_avoiding_of_mem_ancestorSet hm.1
  let c := Classical.choose h
  have hc_spec := Classical.choose_spec h
  let γ := hc_spec.2.choose
  have hγ_spec := hc_spec.2.choose_spec
  have hγ_pos : 0 < γ.length := Nat.pos_of_ne_zero fun h0 ↦ hm_not (hγ_spec.2.2.mpr h0)
  refine ⟨c, γ, hc_spec.1, hγ_pos, hγ_spec.1, hγ_spec.2.1, ?_⟩
  simp [colliderDetour, hm, γ]

private lemma colliderDetour_unblocked {G : DirectedMixedGraph V} {C : Set V} {m : V}
    (hm_anc : m ∈ G.ancestorSet C) (hm_not : m ∉ C) :
    0 < (colliderDetour (G := G) C m).length ∧
      (colliderDetour (G := G) C m).hasInitHead = false ∧
      (colliderDetour (G := G) C m).hasTermHead = false ∧
      IsWalkUnblocked (colliderDetour (G := G) C m) C := by
  obtain ⟨c, γ, hc, hγ_pos, hγ_dir, hγ_avoid, hδ_eq⟩ := colliderDetour_spec hm_anc hm_not
  have hγ_heads := directed_init_and_term hγ_pos hγ_dir
  have hrev_pos : 0 < γ.reverse.length := by simpa using hγ_pos
  have hγ_cf := hγ_dir.isColliderFree
  rw [hδ_eq]
  refine ⟨by simp; omega, ?_, ?_, ?_⟩
  · rw [Walk.hasInitHead_append_of_length_pos _ hγ_pos]; exact hγ_heads.1
  · rw [Walk.hasTermHead_append_of_length_pos _ hrev_pos, Walk.hasTermHead_reverse]
    exact hγ_heads.1
  · rw [isWalkUnblocked_iff, Walk.nonColliders_append hγ_pos hrev_pos,
      Walk.colliders_append hγ_pos hrev_pos, Walk.hasInitHead_reverse, hγ_heads.2, Bool.and_self,
      Walk.isColliderFree_iff.mp hγ_cf, Walk.colliders_reverse, Walk.isColliderFree_iff.mp hγ_cf,
      hγ_cf.nonColliders_eq_interiorSupport, Walk.nonColliders_reverse,
      hγ_cf.nonColliders_eq_interiorSupport]
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · simp only [↓reduceIte, List.append_nil, List.mem_append, List.mem_reverse] at hz
      exact hz.elim (hγ_avoid z) (hγ_avoid z)
    · simp only [↓reduceIte, List.nil_append, List.reverse_nil, List.append_nil,
        List.mem_singleton] at hz
      exact hz ▸ hc

private lemma colliderDetour_first_split {G : DirectedMixedGraph V} {C : Set V} {m v : V}
    (hv : v ∈ (colliderDetour (G := G) C m).interiorSupport) :
    ∃ (d₁ : G.Walk m v) (d₂ : G.Walk v m),
      0 < d₁.length ∧ 0 < d₂.length ∧ colliderDetour C m = d₁.append d₂ ∧
      v ∉ d₁.interiorSupport ∧ d₁.IsDirected := by
  classical
  by_cases hm : m ∈ G.ancestorSet C ∧ m ∉ C
  · obtain ⟨c, γ, _, hγ_pos, hγ_dir, _, hδ_eq⟩ := colliderDetour_spec hm.1 hm.2
    have hrev_pos : 0 < γ.reverse.length := by simpa using hγ_pos
    rw [hδ_eq] at hv ⊢
    rw [Walk.interiorSupport_append hγ_pos hrev_pos, List.mem_append, List.mem_cons,
      Walk.interiorSupport_reverse, List.mem_reverse] at hv
    by_cases hvγ : v ∈ γ.interiorSupport
    · obtain ⟨g₁, g₂, hg₁, hg₂, hγ_eq, hv_not⟩ := Walk.exists_first_interior_split hvγ
      have hg₁_dir : g₁.IsDirected := (Walk.isDirected_append_iff.mp (hγ_eq ▸ hγ_dir)).1
      refine ⟨g₁, g₂.append γ.reverse, hg₁, by simp; omega, ?_, hv_not, hg₁_dir⟩
      rw [hγ_eq, Walk.append_assoc]
    · have hvc : v = c := by
        rcases hv with h1 | h2 | h3
        · exact absurd h1 hvγ
        · exact h2
        · exact absurd h3 hvγ
      subst hvc
      exact ⟨γ, γ.reverse, hγ_pos, hrev_pos, rfl, hvγ, hγ_dir⟩
  · rw [colliderDetour_eq_nil_of_not hm] at hv
    simp at hv

private lemma colliderDetour_last_split {G : DirectedMixedGraph V} {C : Set V} {m v : V}
    (hv : v ∈ (colliderDetour (G := G) C m).interiorSupport) :
    ∃ (d₁ : G.Walk m v) (d₂ : G.Walk v m),
      0 < d₁.length ∧ 0 < d₂.length ∧ colliderDetour C m = d₁.append d₂ ∧
      v ∉ d₂.interiorSupport ∧ d₂.IsReverseDirected := by
  classical
  by_cases hm : m ∈ G.ancestorSet C ∧ m ∉ C
  · obtain ⟨c, γ, _, hγ_pos, hγ_dir, _, hδ_eq⟩ := colliderDetour_spec hm.1 hm.2
    have hrev_pos : 0 < γ.reverse.length := by simpa using hγ_pos
    have hrev_dir : γ.reverse.IsReverseDirected := Walk.isReverseDirected_reverse_iff.mpr hγ_dir
    rw [hδ_eq] at hv ⊢
    rw [Walk.interiorSupport_append hγ_pos hrev_pos, List.mem_append, List.mem_cons] at hv
    by_cases hv_rev : v ∈ γ.reverse.interiorSupport
    · obtain ⟨r₁, r₂, hr₁, hr₂, hrev_eq, hv_not⟩ := Walk.exists_last_interior_split hv_rev
      rw [hrev_eq] at hrev_dir ⊢
      obtain ⟨_, hr₂_dir⟩ := isReverseDirected_append_iff.mp hrev_dir
      exact ⟨γ.append r₁, r₂, by simp; omega, hr₂, (Walk.append_assoc _ _ _).symm, hv_not, hr₂_dir⟩
    · have hvγ : v ∉ γ.interiorSupport := by
        simpa [Walk.interiorSupport_reverse] using hv_rev
      have hvc : v = c := by
        rcases hv with h1 | h2 | h3
        · exact absurd h1 hvγ
        · exact h2
        · exact absurd h3 hv_rev
      subst hvc
      exact ⟨γ, γ.reverse, hγ_pos, hrev_pos, rfl, hv_rev, hrev_dir⟩
  · rw [colliderDetour_eq_nil_of_not hm] at hv
    simp at hv

private noncomputable def expandColliders {G : DirectedMixedGraph V} (C : Set V) :
    ∀ {u v : V}, G.Walk u v → G.Walk u v
  | _, _, .nil => .nil
  | _, _, .cons s .nil => .cons s .nil
  | _, _, .cons (v := m) s₁ (.cons s₂ r) =>
    let q := expandColliders C (.cons s₂ r)
    if s₁.hasTermHead && s₂.hasInitHead then
      (Walk.cons s₁ (colliderDetour C m)).append q
    else
      .cons s₁ q

private lemma expandColliders_length_pos {G : DirectedMixedGraph V} {C : Set V} {u v : V}
    {p : G.Walk u v} (hp : 0 < p.length) : 0 < (expandColliders C p).length := by
  induction p with
  | nil => simp at hp
  | cons s₁ q ih =>
    cases q with
    | nil => simp [expandColliders]
    | cons s₂ r =>
      simp only [expandColliders]
      split_ifs <;> simp

private lemma expandColliders_hasInitHead {G : DirectedMixedGraph V} {C : Set V} {u v : V}
    (p : G.Walk u v) : (expandColliders C p).hasInitHead = p.hasInitHead := by
  cases p with
  | nil => rfl
  | cons s₁ q =>
    cases q with
    | nil => rfl
    | cons s₂ r =>
      simp only [expandColliders]
      split_ifs <;> simp

private lemma expandColliders_hasTermHead {G : DirectedMixedGraph V} {C : Set V} {u v : V}
    (p : G.Walk u v) : (expandColliders C p).hasTermHead = p.hasTermHead := by
  induction p with
  | nil => rfl
  | cons s₁ q ih =>
    cases q with
    | nil => rfl
    | cons s₂ r =>
      have hq_pos : 0 < (expandColliders C (.cons s₂ r)).length :=
        expandColliders_length_pos (by simp)
      simp only [expandColliders]
      split_ifs
      · rw [Walk.hasTermHead_append_of_length_pos _ hq_pos, ih, Walk.hasTermHead_cons_cons]
      · rw [Walk.hasTermHead_cons_of_length_pos _ hq_pos, ih, Walk.hasTermHead_cons_cons]

private lemma expandColliders_isWalkUnblocked {G : DirectedMixedGraph V} {C : Set V} {u v : V}
    {p : G.Walk u v} (hp : p.IsAncestrallyUnblocked C) :
    IsWalkUnblocked (expandColliders C p) C := by
  induction p with
  | nil => exact isWalkUnblocked_iff.mpr ⟨by simp [expandColliders], by simp [expandColliders]⟩
  | @cons _ m _ s₁ q ih =>
    cases q with
    | nil => exact isWalkUnblocked_iff.mpr ⟨by simp [expandColliders], by simp [expandColliders]⟩
    | cons s₂ r =>
      let tail := Walk.cons s₂ r
      have hsub : tail.IsSubwalk (.cons s₁ tail) :=
        Walk.isSubwalk_iff.mpr ⟨.single s₁, .nil, by simp [tail]⟩
      have hq_unb := isWalkUnblocked_iff.mp (ih (hsub.isAncestrallyUnblocked hp))
      have hp' := Walk.isAncestrallyUnblocked_iff.mp hp
      have hq_pos : 0 < (expandColliders C tail).length :=
        expandColliders_length_pos (by simp [tail])
      have hq_init : (expandColliders C tail).hasInitHead = s₂.hasInitHead := by
        simpa [tail] using expandColliders_hasInitHead (C := C) tail
      simp only [expandColliders]
      cases hcol : s₁.hasTermHead && s₂.hasInitHead
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hm_not : m ∉ C :=
          hp'.1 m (by simp [Walk.nonColliders_cons_cons, hcol])
        have hcons_eq : Walk.cons s₁ (expandColliders C tail) =
            (Walk.single s₁).append (expandColliders C tail) := by simp
        rw [hcons_eq, isWalkUnblocked_iff, Walk.nonColliders_append (by simp) hq_pos,
          Walk.colliders_append (by simp) hq_pos, Walk.hasTermHead_cons_nil, hq_init, hcol]
        refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, Walk.nonColliders_cons_nil, List.nil_append,
            List.singleton_append, List.mem_cons] at hz
          exact hz.elim (fun hzm ↦ hzm ▸ hm_not) (hq_unb.1 z)
        · simp only [Bool.false_eq_true, ↓reduceIte, Walk.colliders_cons_nil,
            List.nil_append] at hz
          exact hq_unb.2 z hz
      · simp only [↓reduceIte]
        have hm_anc : m ∈ G.ancestorSet C :=
          hp'.2 m (by simp [Walk.colliders_cons_cons, hcol])
        by_cases hmC : m ∈ C
        · rw [colliderDetour_eq_nil_of_mem hmC]
          have hcons_eq : (Walk.cons s₁ .nil).append (expandColliders C tail) =
              (Walk.single s₁).append (expandColliders C tail) := by rfl
          rw [hcons_eq, isWalkUnblocked_iff, Walk.nonColliders_append (by simp) hq_pos,
            Walk.colliders_append (by simp) hq_pos, Walk.hasTermHead_cons_nil, hq_init, hcol]
          refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
          · simp only [↓reduceIte, Walk.nonColliders_cons_nil, List.nil_append] at hz
            exact hq_unb.1 z hz
          · simp only [↓reduceIte, Walk.colliders_cons_nil, List.nil_append,
              List.singleton_append, List.mem_cons] at hz
            exact hz.elim (fun hzm ↦ hzm ▸ hmC) (hq_unb.2 z)
        · obtain ⟨hδ_pos, hδ_init, hδ_term, hδ_unb₀⟩ := colliderDetour_unblocked hm_anc hmC
          have hδ_unb := isWalkUnblocked_iff.mp hδ_unb₀
          let left := Walk.cons s₁ (colliderDetour C m)
          have hleft_eq : left = (Walk.single s₁).append (colliderDetour C m) := by simp [left]
          have hleft_pos : 0 < left.length := by simp [left]
          have hleft_term : left.hasTermHead = false := by
            rw [hleft_eq, Walk.hasTermHead_append_of_length_pos _ hδ_pos]; exact hδ_term
          have hleft_unb : (∀ z ∈ left.nonColliders, z ∉ C) ∧ (∀ z ∈ left.colliders, z ∈ C) := by
            rw [hleft_eq, Walk.nonColliders_append (by simp) hδ_pos,
              Walk.colliders_append (by simp) hδ_pos, Walk.hasTermHead_cons_nil, hδ_init,
              Bool.and_false]
            refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
            · simp only [Bool.false_eq_true, ↓reduceIte, Walk.nonColliders_cons_nil,
                List.nil_append, List.singleton_append, List.mem_cons] at hz
              exact hz.elim (fun hzm ↦ hzm ▸ hmC) (hδ_unb.1 z)
            · simp only [Bool.false_eq_true, ↓reduceIte, Walk.colliders_cons_nil,
                List.nil_append] at hz
              exact hδ_unb.2 z hz
          rw [isWalkUnblocked_iff, Walk.nonColliders_append hleft_pos hq_pos,
            Walk.colliders_append hleft_pos hq_pos, hleft_term, Bool.false_and]
          refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
          · simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.singleton_append,
              List.mem_append, List.mem_cons] at hz
            rcases hz with hz | rfl | hz
            · exact hleft_unb.1 z hz
            · exact hmC
            · exact hq_unb.1 z hz
          · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, List.mem_append] at hz
            exact hz.elim (hleft_unb.2 z) (hq_unb.2 z)

private lemma expandColliders_first_end_split {G : DirectedMixedGraph V} {C : Set V} {B u v : V}
    {p : G.Walk u v} (hB_not : B ∉ p.interiorSupport)
    (hB_mem : B ∈ (expandColliders C p).interiorSupport) :
    ∃ (l₁ : G.Walk u B) (l₂ : G.Walk B v),
      0 < l₁.length ∧ 0 < l₂.length ∧ expandColliders C p = l₁.append l₂ ∧
      B ∉ l₁.interiorSupport ∧ l₁.hasTermHead = true := by
  classical
  induction p with
  | nil => simp [expandColliders] at hB_mem
  | @cons _ m _ s₁ q ih =>
    cases q with
    | nil => simp [expandColliders] at hB_mem
    | cons s₂ r =>
      let tail := Walk.cons s₂ r
      rw [Walk.interiorSupport_cons_cons, List.mem_cons, not_or] at hB_not
      obtain ⟨hBm, hB_tail⟩ := hB_not
      have hq_pos : 0 < (expandColliders C tail).length :=
        expandColliders_length_pos (by simp [tail])
      simp only [expandColliders] at hB_mem ⊢
      split_ifs at hB_mem ⊢ with hcol
      · let left := Walk.cons s₁ (colliderDetour C m)
        have hleft_pos : 0 < left.length := by simp [left]
        rw [Walk.interiorSupport_append hleft_pos hq_pos, List.mem_append, List.mem_cons] at hB_mem
        by_cases hB_left : B ∈ left.interiorSupport
        · have hB_det : B ∈ (colliderDetour (G := G) C m).interiorSupport := by
            cases hδ : colliderDetour (G := G) C m with
            | nil => simp [left, hδ] at hB_left
            | cons t₁ t₂ =>
              simp only [left, hδ, Walk.interiorSupport_cons_cons, List.mem_cons] at hB_left
              exact hB_left.resolve_left hBm
          obtain ⟨d₁, d₂, hd₁, _, hδ_eq, hB_d₁, hd₁_dir⟩ := colliderDetour_first_split hB_det
          refine ⟨.cons s₁ d₁, d₂.append (expandColliders C tail), by simp, by simp; omega, ?_, ?_,
            ?_⟩
          · simp [tail, hδ_eq, Walk.append_assoc]
          · rw [Walk.interiorSupport_cons_of_length_pos s₁ hd₁, List.mem_cons, not_or]
            exact ⟨hBm, hB_d₁⟩
          · rw [Walk.hasTermHead_cons_of_length_pos s₁ hd₁]
            exact (directed_init_and_term hd₁ hd₁_dir).2
        · have hB_q : B ∈ (expandColliders C tail).interiorSupport := by
            rcases hB_mem with h1 | h2 | h3
            · exact absurd h1 hB_left
            · exact absurd h2 hBm
            · exact h3
          obtain ⟨l₁, l₂, hl₁, hl₂, hq_eq, hB_l₁, hl₁_term⟩ := ih hB_tail hB_q
          refine ⟨left.append l₁, l₂, by simp [left], hl₂, ?_, ?_, ?_⟩
          · rw [hq_eq, Walk.append_assoc]
          · rw [Walk.interiorSupport_append hleft_pos hl₁, List.mem_append, List.mem_cons, not_or,
              not_or]
            exact ⟨hB_left, hBm, hB_l₁⟩
          · rw [Walk.hasTermHead_append_of_length_pos _ hl₁]; exact hl₁_term
      · rw [Walk.interiorSupport_cons_of_length_pos s₁ hq_pos, List.mem_cons] at hB_mem
        obtain ⟨l₁, l₂, hl₁, hl₂, hq_eq, hB_l₁, hl₁_term⟩ := ih hB_tail (hB_mem.resolve_left hBm)
        refine ⟨.cons s₁ l₁, l₂, by simp, hl₂, by simp [hq_eq], ?_, ?_⟩
        · rw [Walk.interiorSupport_cons_of_length_pos s₁ hl₁, List.mem_cons, not_or]
          exact ⟨hBm, hB_l₁⟩
        · rw [Walk.hasTermHead_cons_of_length_pos s₁ hl₁]; exact hl₁_term

private lemma expandColliders_last_start_split {G : DirectedMixedGraph V} {C : Set V}
    {A u v : V} {p : G.Walk u v} (hA_not : A ∉ p.interiorSupport)
    (hA_mem : A ∈ (expandColliders C p).interiorSupport) :
    ∃ (m : V) (w₁ : G.Walk u A) (r₂ : G.Walk A m) (p_tail : G.Walk m v),
      0 < w₁.length ∧ 0 < r₂.length ∧ 0 < p_tail.length ∧
      r₂.IsReverseDirected ∧ p_tail.IsSubwalk p ∧
      p_tail.hasTermHead = p.hasTermHead ∧
      expandColliders C p = w₁.append (r₂.append (expandColliders C p_tail)) ∧
      A ∉ (r₂.append (expandColliders C p_tail)).interiorSupport := by
  classical
  induction p with
  | nil => simp [expandColliders] at hA_mem
  | @cons _ m₀ _ s₁ q ih =>
    cases q with
    | nil => simp [expandColliders] at hA_mem
    | cons s₂ r =>
      let tail := Walk.cons s₂ r
      rw [Walk.interiorSupport_cons_cons, List.mem_cons, not_or] at hA_not
      obtain ⟨hAm₀, hA_tail⟩ := hA_not
      have hq_pos : 0 < (expandColliders C tail).length :=
        expandColliders_length_pos (by simp [tail])
      by_cases hA_q : A ∈ (expandColliders C tail).interiorSupport
      · obtain ⟨m, w₁, r₂, p_tail, _, hr₂, hpt, hr₂_rev, hpt_sub, hpt_term, hq_eq, hA_rest⟩ :=
          ih hA_tail hA_q
        have hpt_sub' : p_tail.IsSubwalk (.cons s₁ tail) :=
          hpt_sub.trans (Walk.isSubwalk_iff.mpr ⟨.single s₁, .nil, by simp [tail]⟩)
        have hpt_term' : p_tail.hasTermHead = (Walk.cons s₁ tail).hasTermHead := by
          rw [Walk.hasTermHead_cons_cons]; exact hpt_term
        simp only [expandColliders]
        split_ifs
        · refine ⟨m, (Walk.cons s₁ (colliderDetour C m₀)).append w₁, r₂, p_tail, by simp, hr₂, hpt,
            hr₂_rev, hpt_sub', hpt_term', ?_, hA_rest⟩
          rw [hq_eq, Walk.append_assoc]
        · exact ⟨m, .cons s₁ w₁, r₂, p_tail, by simp, hr₂, hpt, hr₂_rev, hpt_sub', hpt_term',
            by simp [hq_eq], hA_rest⟩
      · simp only [expandColliders] at hA_mem ⊢
        split_ifs at hA_mem ⊢ with hcol
        · let left := Walk.cons s₁ (colliderDetour C m₀)
          have hleft_pos : 0 < left.length := by simp [left]
          rw [Walk.interiorSupport_append hleft_pos hq_pos, List.mem_append,
            List.mem_cons] at hA_mem
          have hA_left : A ∈ left.interiorSupport := by
            rcases hA_mem with h1 | h2 | h3
            · exact h1
            · exact absurd h2 hAm₀
            · exact absurd h3 hA_q
          have hA_det : A ∈ (colliderDetour (G := G) C m₀).interiorSupport := by
            cases hδ : colliderDetour (G := G) C m₀ with
            | nil => simp [left, hδ] at hA_left
            | cons t₁ t₂ =>
              simp only [left, hδ, Walk.interiorSupport_cons_cons, List.mem_cons] at hA_left
              exact hA_left.resolve_left hAm₀
          obtain ⟨d₁, r₂, _, hr₂, hδ_eq, hA_r₂, hr₂_rev⟩ := colliderDetour_last_split hA_det
          refine ⟨m₀, .cons s₁ d₁, r₂, tail, by simp, hr₂, by simp [tail], hr₂_rev,
            Walk.isSubwalk_iff.mpr ⟨.single s₁, .nil, by simp [tail]⟩, by simp [tail], ?_, ?_⟩
          · simp [tail, hδ_eq, Walk.append_assoc]
          · rw [Walk.interiorSupport_append hr₂ hq_pos, List.mem_append, List.mem_cons, not_or,
              not_or]
            exact ⟨hA_r₂, hAm₀, hA_q⟩
        · rw [Walk.interiorSupport_cons_of_length_pos s₁ hq_pos, List.mem_cons] at hA_mem
          exact absurd (hA_mem.resolve_left hAm₀) hA_q

private lemma confPath_to_simpleConfWalk_of_not_transGen {G : DirectedMixedGraph V} {A B : V}
    {C : Set V} (hnoBA : ¬ TransGen G.directed.Adj B A)
    (h : (unblockedConfoundingPaths G A B C).Nonempty) :
    (unblockedSimpleConfWalks G A B C).Nonempty := by
  classical
  obtain ⟨τ, hτ_mem⟩ := h
  rw [mem_unblockedConfoundingPaths_iff, mem_confoundingPaths_iff] at hτ_mem
  obtain ⟨⟨hl, hp, hinit, hterm⟩, hu⟩ := hτ_mem
  obtain ⟨_, hne, hA_not, hB_not⟩ := isSimpleWalk_iff.mp (IsSimpleWalk.of_isPath hl hp)
  let π₀ := expandColliders C τ
  have hπ₀_pos : 0 < π₀.length := expandColliders_length_pos hl
  have hπ₀_unb : IsWalkUnblocked π₀ C := expandColliders_isWalkUnblocked hu
  have hπ₀_init : π₀.hasInitHead = true := by rw [expandColliders_hasInitHead]; exact hinit
  have hπ₀_term : π₀.hasTermHead = true := by rw [expandColliders_hasTermHead]; exact hterm
  have mk_mem : ∀ (w : G.Walk A B), 0 < w.length → IsWalkUnblocked w C →
      w.hasInitHead = true → w.hasTermHead = true →
      A ∉ w.interiorSupport → B ∉ w.interiorSupport →
      w ∈ unblockedSimpleConfWalks G A B C := by
    intro w hw_pos hw_unb hw_init hw_term hAw hBw
    rw [mem_unblockedSimpleConfWalks_iff, mem_unblockedConfWalks_iff, mem_unblockedWalks_iff,
      isSimpleWalk_iff]
    exact ⟨⟨⟨hw_pos, hw_unb⟩, hw_init, hw_term⟩, hw_pos, hne, hAw, hBw⟩
  by_cases hA_mem : A ∈ π₀.interiorSupport
  · obtain ⟨m, w₁, r₂, p_tail, _, hr₂, hpt, hr₂_rev, hpt_sub, hpt_term, hπ₀_eq, hA_π₁⟩ :=
      expandColliders_last_start_split hA_not hA_mem
    let q := expandColliders C p_tail
    have hq_pos : 0 < q.length := expandColliders_length_pos hpt
    let π₁ := r₂.append q
    have hπ₁_sub : π₁.IsSubwalk π₀ :=
      Walk.isSubwalk_iff.mpr ⟨w₁, .nil, by simp [π₀, π₁, q, hπ₀_eq]⟩
    have hπ₁_unb : IsWalkUnblocked π₁ C := hπ₀_unb.of_isSubwalk hπ₁_sub
    have hr₂_init : r₂.hasInitHead = true := (reverseDirected_init_and_term hr₂ hr₂_rev).1
    have hB_not_r₂ : B ∉ r₂.support := fun hB ↦
      hnoBA (transGen_of_isReverseDirected_mem_support hr₂_rev hB hne.symm)
    have hB_not_r₂_int : B ∉ r₂.interiorSupport :=
      fun hB ↦ hB_not_r₂ (r₂.interiorSupport_subset_support hB)
    have hBm : B ≠ m := fun hBm ↦ hB_not_r₂ (hBm ▸ r₂.end_mem_support)
    by_cases hB_π₁ : B ∈ π₁.interiorSupport
    · have hB_q : B ∈ q.interiorSupport := by
        rw [Walk.interiorSupport_append hr₂ hq_pos, List.mem_append, List.mem_cons] at hB_π₁
        rcases hB_π₁ with h1 | h2 | h3
        · exact absurd h1 hB_not_r₂_int
        · exact absurd h2 hBm
        · exact h3
      have hB_pt : B ∉ p_tail.interiorSupport :=
        fun hB ↦ hB_not (hpt_sub.interiorSupport_subset hB)
      obtain ⟨l₁, l₂, hl₁, _, hq_eq, hB_l₁, hl₁_term⟩ :=
        expandColliders_first_end_split hB_pt hB_q
      let π₂ := r₂.append l₁
      have hπ₂_sub : π₂.IsSubwalk π₁ :=
        Walk.isSubwalk_iff.mpr ⟨.nil, l₂, by simp [π₁, π₂, q, hq_eq, Walk.append_assoc]⟩
      refine ⟨π₂, mk_mem π₂ (by simp [π₂]; omega) (hπ₁_unb.of_isSubwalk hπ₂_sub) ?_ ?_
        (fun hA ↦ hA_π₁ (hπ₂_sub.interiorSupport_subset hA)) ?_⟩
      · rw [Walk.hasInitHead_append_of_length_pos _ hr₂]; exact hr₂_init
      · rw [Walk.hasTermHead_append_of_length_pos _ hl₁]; exact hl₁_term
      · rw [Walk.interiorSupport_append hr₂ hl₁, List.mem_append, List.mem_cons, not_or, not_or]
        exact ⟨hB_not_r₂_int, hBm, hB_l₁⟩
    · refine ⟨π₁, mk_mem π₁ (by simp [π₁]; omega) hπ₁_unb ?_ ?_ hA_π₁ hB_π₁⟩
      · rw [Walk.hasInitHead_append_of_length_pos _ hr₂]; exact hr₂_init
      · rw [Walk.hasTermHead_append_of_length_pos _ hq_pos, expandColliders_hasTermHead, hpt_term]
        exact hterm
  · by_cases hB_mem : B ∈ π₀.interiorSupport
    · obtain ⟨l₁, l₂, hl₁, _, hπ₀_eq, hB_l₁, hl₁_term⟩ :=
        expandColliders_first_end_split hB_not hB_mem
      have hl₁_sub : l₁.IsSubwalk π₀ := Walk.isSubwalk_iff.mpr ⟨.nil, l₂, by simp [π₀, hπ₀_eq]⟩
      refine ⟨l₁, mk_mem l₁ hl₁ (hπ₀_unb.of_isSubwalk hl₁_sub) ?_ hl₁_term
        (fun hA ↦ hA_mem (hl₁_sub.interiorSupport_subset hA)) hB_l₁⟩
      have hinit_eq : (l₁.append l₂).hasInitHead = true := hπ₀_eq ▸ hπ₀_init
      rwa [Walk.hasInitHead_append_of_length_pos _ hl₁] at hinit_eq
    · exact ⟨π₀, mk_mem π₀ hπ₀_pos hπ₀_unb hπ₀_init hπ₀_term hA_mem hB_mem⟩

/-! #### First-to-last deduplication helpers (`⇐` direction of `Appendix B.2`) -/

private lemma initHead_or_collider_of_not_isDirected {G : DirectedMixedGraph V} {u v : V}
    {p : G.Walk u v} (hp : ¬ p.IsDirected) :
    p.hasInitHead = true ∨ ∃ m ∈ p.colliders, ReflTransGen G.directed.Adj u m := by
  induction p with
  | nil => exact (hp Walk.isDirected_nil).elim
  | @cons _ m _ s₁ q ih =>
    by_cases hs₁ : s₁.IsFwd
    · have hnq : ¬ q.IsDirected := fun hq ↦ hp (Walk.isDirected_cons.mpr ⟨hs₁, hq⟩)
      cases q with
      | nil => exact (hnq Walk.isDirected_nil).elim
      | cons s₂ r =>
        rcases ih hnq with hinit | ⟨c, hc, hmc⟩
        · rw [Walk.hasInitHead_cons] at hinit
          refine .inr ⟨m, ?_, .single hs₁.adj⟩
          rw [Walk.colliders_cons_cons, hs₁.hasTermHead, hinit]; simp
        · refine .inr ⟨c, ?_, .head hs₁.adj hmc⟩
          rw [Walk.colliders_cons_cons]; split_ifs <;> simp [hc]
    · left
      rw [Walk.hasInitHead_cons]
      cases hinit : s₁.hasInitHead
      · exact (hs₁ (Step.hasInitHead_eq_false_iff.mp hinit)).elim
      · rfl

private def SatisfiesP1P2 {G : DirectedMixedGraph V} (C : Set V) {A B : V}
    (w : G.Walk A B) : Prop :=
  IsSimpleWalk w ∧ (∀ v ∈ w.colliders, v ∉ w.nonColliders) ∧ w.IsAncestrallyUnblocked C

private lemma satisfiesP1P2_of_mem_unblockedSimpleWalks {G : DirectedMixedGraph V} {A B : V}
    {C : Set V} {w : G.Walk A B} (hw : w ∈ unblockedSimpleWalks G A B C) :
    SatisfiesP1P2 C w := by
  rw [mem_unblockedSimpleWalks_iff, mem_unblockedWalks_iff] at hw
  obtain ⟨⟨_, hunb⟩, hsimple⟩ := hw
  have hunb' := isWalkUnblocked_iff.mp hunb
  exact ⟨hsimple, fun v hv_col hv_nc ↦ hunb'.1 v hv_nc (hunb'.2 v hv_col),
    hunb.isAncestrallyUnblocked⟩

private lemma exists_first_last_split_of_not_isPath {G : DirectedMixedGraph V} {A B : V}
    {w : G.Walk A B} (hs : IsSimpleWalk w) (hnp : ¬ w.IsPath) :
    ∃ (D : V) (w₁ : G.Walk A D) (loop : G.Walk D D) (w₂ : G.Walk D B),
      0 < w₁.length ∧ 0 < loop.length ∧ 0 < w₂.length ∧
      w = w₁.append (loop.append w₂) ∧ D ∉ w₁.interiorSupport ∧ D ∉ w₂.interiorSupport := by
  classical
  obtain ⟨hl, hne, hA_not, hB_not⟩ := isSimpleWalk_iff.mp hs
  have hnot_nd : ¬ w.interiorSupport.Nodup := by
    intro hnd
    apply hnp
    rw [Walk.isPath_iff, Walk.support_eq_cons_interiorSupport_concat hl, List.nodup_cons]
    refine ⟨?_, List.nodup_append.mpr ⟨hnd, List.nodup_singleton B, fun x hx y hy hxy ↦ ?_⟩⟩
    · simp [hA_not, hne]
    · rw [List.mem_singleton] at hy
      subst hy; subst hxy
      exact hB_not hx
  have hex_count : ∃ D : V, 1 < w.interiorSupport.count D := by
    by_contra! hle
    exact hnot_nd (List.nodup_iff_count_le_one.mpr hle)
  obtain ⟨D, hD_cnt⟩ := hex_count
  have hD_mem : D ∈ w.interiorSupport := List.count_pos_iff.mp (by omega)
  obtain ⟨w₁, rest, hw₁, hrest, hw_eq, hD_w₁⟩ := Walk.exists_first_interior_split hD_mem
  have hD_rest : D ∈ rest.interiorSupport := by
    rw [hw_eq, Walk.interiorSupport_append hw₁ hrest, List.count_append, List.count_cons_self,
      List.count_eq_zero.mpr hD_w₁] at hD_cnt
    exact List.count_pos_iff.mp (by omega)
  obtain ⟨loop, w₂, hloop, hw₂, hrest_eq, hD_w₂⟩ := Walk.exists_last_interior_split hD_rest
  exact ⟨D, w₁, loop, w₂, hw₁, hloop, hw₂, by rw [hw_eq, hrest_eq], hD_w₁, hD_w₂⟩

private lemma dedup_preserves_satisfiesP1P2 {G : DirectedMixedGraph V} (hG : G.IsADMG) {C : Set V}
    {A B D : V} {w₁ : G.Walk A D} {loop : G.Walk D D} {w₂ : G.Walk D B}
    (hw₁ : 0 < w₁.length) (hloop : 0 < loop.length) (hw₂ : 0 < w₂.length)
    (hD_w₁ : D ∉ w₁.interiorSupport) (hD_w₂ : D ∉ w₂.interiorSupport)
    (hP : SatisfiesP1P2 C (w₁.append (loop.append w₂))) :
    SatisfiesP1P2 C (w₁.append w₂) ∧
      ((w₁.append (loop.append w₂)).IsColliderFree → (w₁.append w₂).IsColliderFree) := by
  classical
  let w := w₁.append (loop.append w₂)
  let w' := w₁.append w₂
  obtain ⟨hs_w, hP1, hP2₀⟩ := hP
  obtain ⟨_, hne, hA_w, hB_w⟩ := isSimpleWalk_iff.mp hs_w
  have hP2 := Walk.isAncestrallyUnblocked_iff.mp hP2₀
  have hrest_pos : 0 < (loop.append w₂).length := by simp; omega
  have hw_sub_int : w'.interiorSupport ⊆ w.interiorSupport := by
    intro x hx
    rw [Walk.interiorSupport_append hw₁ hw₂, List.mem_append, List.mem_cons] at hx
    rw [Walk.interiorSupport_append hw₁ hrest_pos, List.mem_append, List.mem_cons]
    rcases hx with hx | rfl | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (loop.interiorSupport_subset_append_right w₂ hx))
  have hsimple' : IsSimpleWalk w' := isSimpleWalk_iff.mpr
    ⟨by simp [w']; omega, hne, fun hA ↦ hA_w (hw_sub_int hA), fun hB ↦ hB_w (hw_sub_int hB)⟩
  have hsub₁ : w₁.IsSubwalk w := Walk.isSubwalk_append_left w₁ (loop.append w₂)
  have hsub₂ : w₂.IsSubwalk w := Walk.isSubwalk_iff.mpr ⟨w₁.append loop, .nil,
    by simp [w, Walk.append_assoc]⟩
  have hsub_loop : loop.IsSubwalk w := Walk.isSubwalk_iff.mpr ⟨w₁, w₂, rfl⟩
  have hD_cnt : w'.interiorSupport.count D = 1 := by
    rw [Walk.interiorSupport_append hw₁ hw₂, List.count_append, List.count_cons_self,
      List.count_eq_zero.mpr hD_w₁, List.count_eq_zero.mpr hD_w₂]
  have hP1' : ∀ v ∈ w'.colliders, v ∉ w'.nonColliders := by
    intro v hv_col hv_nc
    by_cases hvD : v = D
    · subst hvD
      have hperm := w'.perm_colliders_append_nonColliders.count_eq (a := v)
      rw [List.count_append, hD_cnt] at hperm
      have hc1 : 0 < w'.colliders.count v := List.count_pos_iff.mpr hv_col
      have hc2 : 0 < w'.nonColliders.count v := List.count_pos_iff.mpr hv_nc
      omega
    · have hv_col_w : v ∈ w.colliders := by
        rw [Walk.colliders_append hw₁ hw₂] at hv_col
        simp only [List.append_assoc, List.mem_append] at hv_col
        rcases hv_col with h1 | hmid | h2
        · exact hsub₁.colliders_subset h1
        · split_ifs at hmid <;> simp [hvD] at hmid
        · exact hsub₂.colliders_subset h2
      have hv_nc_w : v ∈ w.nonColliders := by
        rw [Walk.nonColliders_append hw₁ hw₂] at hv_nc
        simp only [List.append_assoc, List.mem_append] at hv_nc
        rcases hv_nc with h1 | hmid | h2
        · exact hsub₁.nonColliders_subset h1
        · split_ifs at hmid <;> simp [hvD] at hmid
        · exact hsub₂.nonColliders_subset h2
      exact hP1 v hv_col_w hv_nc_w
  have hu₁ := Walk.isAncestrallyUnblocked_iff.mp (hsub₁.isAncestrallyUnblocked hP2₀)
  have hu₂ := Walk.isAncestrallyUnblocked_iff.mp (hsub₂.isAncestrallyUnblocked hP2₀)
  have hno_new_col_of_cf : w.IsColliderFree → (w₁.hasTermHead && w₂.hasInitHead) = false := by
    intro hcf
    cases hcol : w₁.hasTermHead && w₂.hasInitHead
    · rfl
    · obtain ⟨ht₁, _⟩ := Bool.and_eq_true_iff.mp hcol
      have hnd : ¬ loop.IsDirected :=
        fun hd ↦ isADMG_iff_forall_not_transGen.mp hG D (hd.transGen hloop)
      rcases initHead_or_collider_of_not_isDirected hnd with hl_init | ⟨m, hm, _⟩
      · have hmem : D ∈ w.colliders := by
          rw [Walk.colliders_append hw₁ hrest_pos,
            Walk.hasInitHead_append_of_length_pos w₂ hloop, ht₁, hl_init]
          simp
        rw [Walk.isColliderFree_iff] at hcf
        simp [hcf] at hmem
      · have hmem : m ∈ w.colliders := hsub_loop.colliders_subset hm
        rw [Walk.isColliderFree_iff] at hcf
        simp [hcf] at hmem
  have hP2' : w'.IsAncestrallyUnblocked C := by
    rw [Walk.isAncestrallyUnblocked_iff, Walk.nonColliders_append hw₁ hw₂,
      Walk.colliders_append hw₁ hw₂]
    cases hcol : w₁.hasTermHead && w₂.hasInitHead
    · refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.singleton_append,
          List.mem_append, List.mem_cons] at hz
        rcases hz with hz | rfl | hz
        · exact hu₁.1 z hz
        · rcases Bool.and_eq_false_iff.mp hcol with h1 | h2
          · have hmem : z ∈ w.nonColliders := by
              rw [Walk.nonColliders_append hw₁ hrest_pos, h1]; simp
            exact hP2.1 z hmem
          · have hw_assoc : w = (w₁.append loop).append w₂ := (Walk.append_assoc _ _ _).symm
            have hmem : z ∈ w.nonColliders := by
              rw [hw_assoc, Walk.nonColliders_append (by simp; omega) hw₂, h2]; simp
            exact hP2.1 z hmem
        · exact hu₂.1 z hz
      · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, List.mem_append] at hz
        exact hz.elim (hu₁.2 z) (hu₂.2 z)
    · obtain ⟨ht₁, _⟩ := Bool.and_eq_true_iff.mp hcol
      refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · simp only [↓reduceIte, List.append_nil, List.mem_append] at hz
        exact hz.elim (hu₁.1 z) (hu₂.1 z)
      · simp only [↓reduceIte, List.append_assoc, List.singleton_append, List.mem_append,
          List.mem_cons] at hz
        rcases hz with hz | rfl | hz
        · exact hu₁.2 z hz
        · by_cases hD_col : z ∈ w.colliders
          · exact hP2.2 z hD_col
          · have hnd : ¬ loop.IsDirected :=
              fun hd ↦ isADMG_iff_forall_not_transGen.mp hG z (hd.transGen hloop)
            rcases initHead_or_collider_of_not_isDirected hnd with hl_init | ⟨m, hm, hzm⟩
            · have hmem : z ∈ w.colliders := by
                rw [Walk.colliders_append hw₁ hrest_pos,
                  Walk.hasInitHead_append_of_length_pos w₂ hloop, ht₁, hl_init]
                simp
              exact (hD_col hmem).elim
            · have hmC : m ∈ G.ancestorSet C := hP2.2 m (hsub_loop.colliders_subset hm)
              rw [← G.ancestorSet_idem C]
              exact mem_ancestorSet_iff_reflTransGen.mpr ⟨m, hmC, hzm⟩
        · exact hu₂.2 z hz
  refine ⟨⟨hsimple', hP1', hP2'⟩, fun hcf ↦ ?_⟩
  rw [Walk.isColliderFree_iff, Walk.colliders_append hw₁ hw₂, hno_new_col_of_cf hcf]
  have hc1 : w₁.colliders = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun x hx ↦ by
      have := hsub₁.colliders_subset hx; rw [Walk.isColliderFree_iff.mp hcf] at this; simp at this
  have hc2 : w₂.colliders = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun x hx ↦ by
      have := hsub₂.colliders_subset hx; rw [Walk.isColliderFree_iff.mp hcf] at this; simp at this
  simp [hc1, hc2]

private lemma exists_path_of_satisfiesP1P2 {G : DirectedMixedGraph V} (hG : G.IsADMG) {C : Set V}
    {A B : V} {w : G.Walk A B} (hP : SatisfiesP1P2 C w) :
    ∃ p : G.Walk A B,
      0 < p.length ∧ p.IsPath ∧ p.IsAncestrallyUnblocked C ∧
      p.hasInitHead = w.hasInitHead ∧ p.hasTermHead = w.hasTermHead ∧
      (w.IsColliderFree → p.IsColliderFree) := by
  suffices ∀ (n : ℕ) (u : G.Walk A B), u.length ≤ n → SatisfiesP1P2 C u →
      ∃ p : G.Walk A B,
        0 < p.length ∧ p.IsPath ∧ p.IsAncestrallyUnblocked C ∧
        p.hasInitHead = u.hasInitHead ∧ p.hasTermHead = u.hasTermHead ∧
        (u.IsColliderFree → p.IsColliderFree) from this w.length w le_rfl hP
  intro n
  induction n with
  | zero =>
    intro u hlen hu
    have := (isSimpleWalk_iff.mp hu.1).1
    omega
  | succ n ih =>
    intro u hlen hu
    classical
    by_cases hpath : u.IsPath
    · exact ⟨u, (isSimpleWalk_iff.mp hu.1).1, hpath, hu.2.2, rfl, rfl, id⟩
    · obtain ⟨D, w₁, loop, w₂, hw₁, hloop, hw₂, rfl, hD_w₁, hD_w₂⟩ :=
        exists_first_last_split_of_not_isPath hu.1 hpath
      obtain ⟨hu', hcf'⟩ := dedup_preserves_satisfiesP1P2 hG hw₁ hloop hw₂ hD_w₁ hD_w₂ hu
      have hlen' : (w₁.append w₂).length ≤ n := by
        simp only [Walk.length_append] at hlen ⊢
        omega
      obtain ⟨p, hp_pos, hp_path, hp_unb, hp_init, hp_term, hp_cf⟩ := ih (w₁.append w₂) hlen' hu'
      refine ⟨p, hp_pos, hp_path, hp_unb, ?_, ?_, fun hcf ↦ hp_cf (hcf' hcf)⟩
      · rw [hp_init, Walk.hasInitHead_append_of_length_pos _ hw₁,
          Walk.hasInitHead_append_of_length_pos _ hw₁]
      · rw [hp_term, Walk.hasTermHead_append_of_length_pos _ hw₂,
          Walk.hasTermHead_append_of_length_pos _ (by simp; omega),
          Walk.hasTermHead_append_of_length_pos _ hw₂]

/-! #### Main walk–path equivalence theorems -/

/-- In an ADMG `G`, there exists an ancestrally unblocked directed path from `A` to `B` given `C`
if and only if there exists an unblocked endpoint-simple directed walk from `A` to `B` given
`C`. -/
theorem lemma2_directed_iff {G : DirectedMixedGraph V} (hG : G.IsADMG) {A B : V} {C : Set V} :
    (unblockedDirectedPaths G A B C).Nonempty ↔
      (unblockedSimpleDirectedWalks G A B C).Nonempty := by
  refine ⟨fun h ↦ h.mono (unblockedDirectedPaths_subset_unblockedSimpleDirectedWalks G A B C),
    fun ⟨w, hw⟩ ↦ ?_⟩
  rw [mem_unblockedSimpleDirectedWalks_iff, mem_unblockedDirectedWalks_iff,
    mem_unblockedWalks_iff] at hw
  obtain ⟨⟨⟨hl, hunb⟩, hdir⟩, _⟩ := hw
  exact ⟨w, mem_unblockedDirectedPaths_iff.mpr
    ⟨mem_directedPaths_iff.mpr ⟨hl, hG.isPath_of_isDirected hdir, hdir⟩,
      hunb.isAncestrallyUnblocked⟩⟩

/-- In an ADMG `G`, there exists an ancestrally unblocked confounding arc between `A` and `B` given
`C` if and only if there exists an unblocked endpoint-simple collider-free confounding walk between
`A` and `B` given `C`. -/
theorem lemma2_confArc_iff {G : DirectedMixedGraph V} (hG : G.IsADMG) {A B : V} {C : Set V} :
    (unblockedConfoundingArcs G A B C).Nonempty ↔
      (unblockedSimpleConfArcWalks G A B C).Nonempty := by
  refine ⟨fun h ↦ h.mono (unblockedConfoundingArcs_subset_unblockedSimpleConfArcWalks G A B C),
    fun ⟨w, hw⟩ ↦ ?_⟩
  rw [mem_unblockedSimpleConfArcWalks_iff, mem_unblockedConfArcWalks_iff,
    mem_unblockedConfWalks_iff] at hw
  obtain ⟨⟨⟨hw_unb, hinit, hterm⟩, hcf⟩, hsimple⟩ := hw
  have hw_sw : w ∈ unblockedSimpleWalks G A B C :=
    mem_unblockedSimpleWalks_iff.mpr ⟨hw_unb, hsimple⟩
  obtain ⟨p, hp_pos, hp_path, hp_unb, hp_init, hp_term, hp_cf⟩ :=
    exists_path_of_satisfiesP1P2 hG (satisfiesP1P2_of_mem_unblockedSimpleWalks hw_sw)
  exact ⟨p, mem_unblockedConfoundingArcs_iff.mpr
    ⟨mem_confoundingArcs_iff.mpr ⟨hp_pos, hp_path, hp_init.trans hinit, hp_term.trans hterm,
      hp_cf hcf⟩, hp_unb⟩⟩

/-- In an ADMG `G`, there exists an ancestrally unblocked confounding path between `A` and `B`
given `C` if and only if there exists an unblocked endpoint-simple confounding walk between `A` and
`B` given `C`. -/
theorem lemma2_confPath_iff {G : DirectedMixedGraph V} (hG : G.IsADMG) {A B : V} {C : Set V} :
    (unblockedConfoundingPaths G A B C).Nonempty ↔
      (unblockedSimpleConfWalks G A B C).Nonempty := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
  · by_cases hBA : TransGen G.directed.Adj B A
    · have hnoAB : ¬ TransGen G.directed.Adj A B := fun hAB ↦
        isADMG_iff_forall_not_transGen.mp hG A (hAB.trans hBA)
      have hrev : (unblockedConfoundingPaths G B A C).Nonempty :=
        nonempty_unblockedConfoundingPaths_comm.mp h
      obtain ⟨w, hw_rev⟩ := confPath_to_simpleConfWalk_of_not_transGen hnoAB hrev
      rw [mem_unblockedSimpleConfWalks_iff, mem_unblockedConfWalks_iff,
        mem_unblockedWalks_iff] at hw_rev
      obtain ⟨⟨⟨hl, hunb⟩, hi, ht⟩, hsimple⟩ := hw_rev
      refine ⟨w.reverse, mem_unblockedSimpleConfWalks_iff.mpr ⟨mem_unblockedConfWalks_iff.mpr
        ⟨mem_unblockedWalks_iff.mpr ⟨by simpa using hl, isWalkUnblocked_reverse_iff.mpr hunb⟩,
          by simpa using ht, by simpa using hi⟩, hsimple.reverse⟩⟩
    · exact confPath_to_simpleConfWalk_of_not_transGen hBA h
  · rw [mem_unblockedSimpleConfWalks_iff, mem_unblockedConfWalks_iff] at hw
    obtain ⟨⟨hw_unb, hinit, hterm⟩, hsimple⟩ := hw
    have hw_sw : w ∈ unblockedSimpleWalks G A B C :=
      mem_unblockedSimpleWalks_iff.mpr ⟨hw_unb, hsimple⟩
    obtain ⟨p, hp_pos, hp_path, hp_unb, hp_init, hp_term, _⟩ :=
      exists_path_of_satisfiesP1P2 hG (satisfiesP1P2_of_mem_unblockedSimpleWalks hw_sw)
    exact ⟨p, mem_unblockedConfoundingPaths_iff.mpr
      ⟨mem_confoundingPaths_iff.mpr ⟨hp_pos, hp_path, hp_init.trans hinit, hp_term.trans hterm⟩,
        hp_unb⟩⟩

/-- In an ADMG `G`, there exists an ancestrally unblocked path between `A` and `B` given `C` if and
only if there exists an unblocked endpoint-simple walk between `A` and `B` given `C`. -/
theorem lemma2_mConn_iff {G : DirectedMixedGraph V} (hG : G.IsADMG) {A B : V} {C : Set V} :
    (unblockedAllPaths G A B C).Nonempty ↔
      (unblockedSimpleWalks G A B C).Nonempty := by
  refine ⟨fun ⟨τ, hτ⟩ ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
  · rw [mem_unblockedAllPaths_iff, mem_allPaths_iff] at hτ
    obtain ⟨⟨hl, hp⟩, hu⟩ := hτ
    have hne : A ≠ B := hp.ne_of_length_pos hl
    exact (nonempty_unblockedWalks_iff_nonempty_unblockedSimpleWalks hne).mp
      ⟨expandColliders C τ, mem_unblockedWalks_iff.mpr
        ⟨expandColliders_length_pos hl, expandColliders_isWalkUnblocked hu⟩⟩
  · obtain ⟨p, hp_pos, hp_path, hp_unb, _, _, _⟩ :=
      exists_path_of_satisfiesP1P2 hG (satisfiesP1P2_of_mem_unblockedSimpleWalks hw)
    exact ⟨p, mem_unblockedAllPaths_iff.mpr ⟨mem_allPaths_iff.mpr ⟨hp_pos, hp_path⟩, hp_unb⟩⟩

/-- Connection-relation reformulation of directed path/simple-walk equivalence on an ADMG. -/
theorem hasDirectedConn_iff_nonempty_unblockedSimpleDirectedWalks {G : DirectedMixedGraph V}
    (hG : G.IsADMG) {A B : V} {C : Set V} :
    HasDirectedConn G A B C ↔ (unblockedSimpleDirectedWalks G A B C).Nonempty := by
  rw [hasDirectedConn_iff]
  exact lemma2_directed_iff hG

/-- Connection-relation reformulation of confounding-arc/simple-walk equivalence on an ADMG. -/
theorem hasConfArcConn_iff_nonempty_unblockedSimpleConfArcWalks {G : DirectedMixedGraph V}
    (hG : G.IsADMG) {A B : V} {C : Set V} :
    HasConfArcConn G A B C ↔ (unblockedSimpleConfArcWalks G A B C).Nonempty := by
  rw [hasConfArcConn_iff]
  exact lemma2_confArc_iff hG

/-- Connection-relation reformulation of confounding-path/simple-walk equivalence on an ADMG. -/
theorem hasConfPathConn_iff_nonempty_unblockedSimpleConfWalks {G : DirectedMixedGraph V}
    (hG : G.IsADMG) {A B : V} {C : Set V} :
    HasConfPathConn G A B C ↔ (unblockedSimpleConfWalks G A B C).Nonempty := by
  rw [hasConfPathConn_iff]
  exact lemma2_confPath_iff hG

/-- Connection-relation reformulation of $m$-connection/simple-walk equivalence on an ADMG. -/
theorem hasMConn_iff_nonempty_unblockedSimpleWalks {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {A B : V} {C : Set V} :
    HasMConn G A B C ↔ (unblockedSimpleWalks G A B C).Nonempty := by
  rw [hasMConn_iff]
  exact lemma2_mConn_iff hG

/-- Between distinct vertices `A ≠ B` in an ADMG `G`, `HasMConn G A B C` holds if and only if
`unblockedWalks G A B C` is nonempty. -/
theorem hasMConn_iff_nonempty_unblockedWalks {G : DirectedMixedGraph V} (hG : G.IsADMG) {A B : V}
    {C : Set V} (hne : A ≠ B) :
    HasMConn G A B C ↔ (unblockedWalks G A B C).Nonempty :=
  (hasMConn_iff_nonempty_unblockedSimpleWalks hG).trans
    (nonempty_unblockedWalks_iff_nonempty_unblockedSimpleWalks hne).symm

end WalkPathEquivalence

end Papers.arxiv_2309_06053
