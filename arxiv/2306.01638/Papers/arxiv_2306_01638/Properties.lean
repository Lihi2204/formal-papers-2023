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

public import Papers.arxiv_2306_01638.PathDefs

/-!
# Properties of Tiered MPDAGs (`arXiv:2306.01638v1`, Section 3 & Supplement D.1–D.3)

Formalizes the structural properties of tiered MPDAGs from Bang and Didelez, *Do we become wiser
with time? On causal equivalence with tiered background knowledge* (`arXiv:2306.01638v1`),
under standard Lean axioms:

- **Chordality and unshielded paths**: `unshielded_chordless_of_isChordal`.
- **Consistency and unshielded-path Meek-1 propagation**:
  `applyTiered_represents_of_digraphEncodes`, `consistentWith_applyTiered`,
  `meek1Reach_represents_of_digraphEncodes`,
  `digraphEncodes_tieredKnowledge_of_represents_applyTiered`, and
  `meek1Reach_arc_iff_isForcedByTieredPath`.
- **Theorem 1**:
  `not_hasPartiallyDirectedCycle_of_meek1Closure_applyTiered`.
- **Corollary 1**: `isChainGraph_of_meek1Closure_applyTiered` and
  `isChordal_digon_of_meek1Closure_applyTiered`.
- **Lemma 1**: `meek1Closure_eq_essentialMPDAG`,
  `isMeekClosed_of_meek1Closure_applyTiered`, `isMeekClosureOf_applyTiered_eq_essentialMPDAG`,
  `exists_tieredMPDAG`, and direct corollaries on `essentialMPDAG C (tieredKnowledge τ)`.
- **Section 3.1**: `exists_reversible_ancestor_of_undirected_path`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2306.01638v1`):
- Section 3: Lemma 1, Theorem 1, Corollary 1, Section 3.1
- Supplement Sections D.1–D.3: Proofs of Lemma 1, Theorem 1, and Corollary 1

## Formalization Notes

See `README.md#formalization-notes`. None affecting Section 3 or Supplement D.1–D.3.
-/

public section

open Function Relation

namespace Papers.arxiv_2306_01638

section ChordalPaths
variable {V : Type*}

private lemma not_isChordal_of_cycle_map {H : SimpleGraph V} (m : ℕ) (hm : 4 ≤ m) (y : ℕ → V)
    (hinj : ∀ i j : ℕ, i < j → j < m → y i ≠ y j)
    (hstep : ∀ i : ℕ, i + 1 < m → H.Adj (y i) (y (i + 1)))
    (hwrap : H.Adj (y (m - 1)) (y 0))
    (hnochord : ∀ i j : ℕ, i + 2 ≤ j → j < m → ¬ (i = 0 ∧ j = m - 1) → ¬ H.Adj (y i) (y j)) :
    ¬ H.IsChordal := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
  have hkey : ∀ a b : Fin (k + 4), a.val < b.val →
      (H.Adj (y a.val) (y b.val) ↔ (SimpleGraph.cycleGraph (k + 4)).Adj a b) := by
    intro a b hab
    by_cases hb1 : b.val = a.val + 1
    · have hcg : (SimpleGraph.cycleGraph (k + 4)).Adj a b := by
        rw [SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add, sub_eq_iff_eq_add]
        refine .inr (Fin.ext ?_)
        rw [Fin.val_add, show (1 : Fin (k + 4)).val = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        omega
      exact ⟨fun _ ↦ hcg, fun _ ↦ hb1 ▸ hstep a.val (by omega)⟩
    · by_cases ha0 : a.val = 0 ∧ b.val = k + 3
      · have hcg : (SimpleGraph.cycleGraph (k + 4)).Adj a b := by
          rw [SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add, sub_eq_iff_eq_add]
          refine .inl (Fin.ext ?_)
          rw [Fin.val_add, show (1 : Fin (k + 4)).val = 1 from rfl, ha0.1, ha0.2,
            show 1 + (k + 3) = k + 4 by omega, Nat.mod_self]
        exact ⟨fun _ ↦ hcg, fun _ ↦ by rw [ha0.1, ha0.2]; simpa using hwrap.symm⟩
      · refine iff_of_false (hnochord a.val b.val (by omega) b.isLt (by simpa using ha0))
          fun hcg ↦ ?_
        rw [SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add, sub_eq_iff_eq_add] at hcg
        rcases hcg with h1 | h2
        · have h1v := congrArg Fin.val h1
          rw [Fin.val_add, show (1 : Fin (k + 4)).val = 1 from rfl] at h1v
          rcases lt_or_ge (1 + b.val) (k + 4) with hlt | hge
          · rw [Nat.mod_eq_of_lt hlt] at h1v; omega
          · have hbk : b.val = k + 3 := by omega
            rw [hbk, show 1 + (k + 3) = k + 4 by omega, Nat.mod_self] at h1v
            exact ha0 ⟨h1v, hbk⟩
        · have h2v := congrArg Fin.val h2
          rw [Fin.val_add, show (1 : Fin (k + 4)).val = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)] at h2v
          exact hb1 (by omega)
  let f : SimpleGraph.cycleGraph (k + 4) ↪g H :=
    ⟨⟨fun i ↦ y i.val, fun a b heq ↦ by
        rcases Nat.lt_trichotomy a.val b.val with hlt | heq' | hgt
        · exact (hinj a.val b.val hlt b.isLt heq).elim
        · exact Fin.ext heq'
        · exact (hinj b.val a.val hgt a.isLt heq.symm).elim⟩,
      fun {a b} ↦ by
        change H.Adj (y a.val) (y b.val) ↔ (SimpleGraph.cycleGraph (k + 4)).Adj a b
        rcases Nat.lt_trichotomy a.val b.val with hlt | heq | hgt
        · exact hkey a b hlt
        · have : a = b := Fin.ext heq
          subst this
          exact iff_of_false (H.loopless.irrefl _)
            ((SimpleGraph.cycleGraph (k + 4)).loopless.irrefl _)
        · rw [SimpleGraph.adj_comm, (SimpleGraph.cycleGraph (k + 4)).adj_comm]
          exact hkey b a hgt⟩
  exact fun hH ↦ (SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hH
    (k + 4) hm).false f

/-- In a chordal simple graph `H`, every unshielded simple path `π` is chordless: no two
non-consecutive vertices along `π` (`i + 2 ≤ j`) are adjacent in `H`. -/
theorem unshielded_chordless_of_isChordal {H : SimpleGraph V} (hH : H.IsChordal) {π : List V}
    (hπ : IsUnshieldedPath (MixedGraph.ofSimpleGraph H) π) :
    ∀ i j : ℕ, (hij : i + 2 ≤ j) → (hj : j < π.length) → ¬ H.Adj (π[i]'(by omega)) (π[j]'hj) := by
  rw [isUnshieldedPath_iff, isSimplePath_iff] at hπ
  rcases hπ with ⟨⟨_, hnodup, hstep⟩, hunsh⟩
  simp only [MixedGraph.underlyingGraph_ofSimpleGraph] at hstep hunsh
  suffices key : ∀ d : ℕ, 2 ≤ d → ∀ i j : ℕ, j - i = d → (hij : i + 2 ≤ j) →
      (hj : j < π.length) → ¬ H.Adj (π[i]'(by omega)) (π[j]'hj) from
    fun i j hij hj ↦ key (j - i) (by omega) i j rfl hij hj
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd2 i j hd_eq hij hj hadj_ij
    rcases eq_or_lt_of_le hd2 with rfl | hd3
    · have hj_eq : j = i + 2 := by omega
      subst hj_eq; exact hunsh i hj hadj_ij
    · refine not_isChordal_of_cycle_map (d + 1) (by omega)
        (fun k ↦ π[min (i + k) (π.length - 1)]'(by omega)) ?_ ?_ ?_ ?_ hH
      · intro a b hab hbm heq
        have ha : min (i + a) (π.length - 1) = i + a := Nat.min_eq_left (by omega)
        have hb : min (i + b) (π.length - 1) = i + b := Nat.min_eq_left (by omega)
        simp only [ha, hb] at heq
        have := hnodup.getElem_inj_iff.mp heq; omega
      · intro a ha
        have h1 : min (i + a) (π.length - 1) = i + a := Nat.min_eq_left (by omega)
        have h2 : min (i + (a + 1)) (π.length - 1) = i + a + 1 := Nat.min_eq_left (by omega)
        simp only [h1, h2]; exact hstep (i + a) (by omega)
      · have h1 : min (i + (d + 1 - 1)) (π.length - 1) = j := by
          rw [Nat.min_eq_left (by omega)]; omega
        have h2 : min (i + 0) (π.length - 1) = i := by rw [Nat.add_zero, Nat.min_eq_left (by omega)]
        simpa only [h1, h2] using hadj_ij.symm
      · intro a b hab hbm hne
        have h1 : min (i + a) (π.length - 1) = i + a := Nat.min_eq_left (by omega)
        have h2 : min (i + b) (π.length - 1) = i + b := Nat.min_eq_left (by omega)
        simp only [h1, h2]
        exact ih ((i + b) - (i + a)) (by omega) (by omega) (i + a) (i + b) rfl
          (by omega) (by omega)

end ChordalPaths

section TieredMeek1
variable {V : Type*}

private lemma toSimpleGraphInclusive_adj_iff {D : Digraph V} {u v : V} :
    D.toSimpleGraphInclusive.Adj u v ↔ u ≠ v ∧ (D.Adj u v ∨ D.Adj v u) :=
  SimpleGraph.fromRel_adj _ _ _

private lemma isImmorality_of_not_underlying {G : MixedGraph V} {D : Digraph V}
    (hsk : D.toSimpleGraphInclusive = G.underlyingGraph) {u w v : V} (hne : u ≠ v)
    (huw : D.Adj u w) (hvw : D.Adj v w) (hnuv : ¬ G.underlyingGraph.Adj u v) :
    D.IsImmorality u w v := by
  have hsk' : ¬ D.toSimpleGraphInclusive.Adj u v := hsk.symm ▸ hnuv
  rw [toSimpleGraphInclusive_adj_iff] at hsk'
  exact ⟨hne, huw, hvw, fun h1 ↦ hsk' ⟨hne, .inl h1⟩, fun h2 ↦ hsk' ⟨hne, .inr h2⟩⟩

private lemma not_underlying_of_digon_reachable {C : MixedGraph V} (hC : C.IsChainGraph)
    {u v : V} (hreach : C.digon.Reachable u v) (hnd : ¬ C.digon.Adj u v) :
    ¬ C.underlyingGraph.Adj u v := by
  rw [C.underlyingGraph_adj]
  rintro (hd | ha | ha)
  exacts [hnd hd, hC.not_arc_of_digon_reachable hreach ha,
    hC.not_arc_of_digon_reachable hreach.symm ha]

/-- Applying `applyTiered G τ` preserves every consistent DAG extension `D` of `G` that
encodes `tieredKnowledge τ`. -/
theorem applyTiered_represents_of_digraphEncodes {G : MixedGraph V} {D : Digraph V}
    {τ : TieredOrdering V} (hrep : G.Represents D)
    (henc : DigraphEncodes D (tieredKnowledge τ)) :
    (applyTiered G τ).Represents D := by
  rw [MixedGraph.represents_iff] at hrep ⊢
  refine ⟨hrep.1, hrep.2.1.trans (applyTiered_underlyingGraph G τ).symm, fun u v ha ↦ ?_,
    fun u w v himm ↦ ?_⟩
  · rw [applyTiered_arc] at ha
    rcases ha with hGa | ⟨hd, hlt⟩
    · exact hrep.2.2.1 u v hGa
    · have hsk : D.toSimpleGraphInclusive.Adj u v :=
        hrep.2.1.symm ▸ G.adj_underlyingGraph_of_digon hd
      rcases (toSimpleGraphInclusive_adj_iff.mp hsk).2 with huv | hvu
      · exact huv
      · exact absurd ((digraphEncodes_tieredKnowledge_iff D τ).mp henc hvu) (not_le_of_gt hlt)
  · have hvs := hrep.2.2.2 u w v himm
    rw [MixedGraph.isVStructure_iff] at hvs ⊢
    refine ⟨hvs.1, (applyTiered_arc G τ u w).mpr (.inl hvs.2.1),
      (applyTiered_arc G τ v w).mpr (.inl hvs.2.2.1), ?_⟩
    rw [applyTiered_underlyingGraph]; exact hvs.2.2.2

/-- If `G` is consistent with `tieredKnowledge τ`, so is `applyTiered G τ`. -/
theorem consistentWith_applyTiered {G : MixedGraph V} {τ : TieredOrdering V}
    (hc : ConsistentWith G (tieredKnowledge τ)) :
    ConsistentWith (applyTiered G τ) (tieredKnowledge τ) := by
  obtain ⟨D, hrep, henc⟩ := consistentWith_iff.mp hc
  exact consistentWith_iff.mpr ⟨D, applyTiered_represents_of_digraphEncodes hrep henc, henc⟩

/-- Any graph `G` reachable from `applyTiered C τ` by Meek's Rule 1 represents every DAG `D`
represented by `C` that encodes `tieredKnowledge τ`. -/
theorem meek1Reach_represents_of_digraphEncodes {C G : MixedGraph V} {D : Digraph V}
    {τ : TieredOrdering V} (hrep : C.Represents D)
    (henc : DigraphEncodes D (tieredKnowledge τ)) (hreach : (applyTiered C τ).Meek1Reach G) :
    G.Represents D :=
  hreach.meekReach.represents (applyTiered_represents_of_digraphEncodes hrep henc)

/-- Every consistent DAG extension `D` of a graph `G` reachable from `applyTiered C τ` by Meek's
Rule 1 necessarily encodes `tieredKnowledge τ`. -/
theorem digraphEncodes_tieredKnowledge_of_represents_applyTiered {C G : MixedGraph V}
    {D : Digraph V} {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ))
    (hreach : (applyTiered C τ).Meek1Reach G) (hrep : G.Represents D) :
    DigraphEncodes D (tieredKnowledge τ) := by
  rw [digraphEncodes_tieredKnowledge_iff]
  intro u v huv
  obtain ⟨D₀, hrep₀, henc₀⟩ := consistentWith_iff.mp hc
  have hund_G : G.underlyingGraph.Adj u v := by
    rw [← hrep.toSimpleGraphInclusive_eq, toSimpleGraphInclusive_adj_iff]
    exact ⟨hrep.isAcyclic.isLoopless.ne_of_adj huv, .inl huv⟩
  have hund_C : C.underlyingGraph.Adj u v := by
    rwa [← applyTiered_underlyingGraph C τ, ← hreach.meekReach.underlyingGraph_eq]
  rcases (C.underlyingGraph_adj u v).mp hund_C with hd | ha | ha
  · by_contra hlt
    have hG_vu : G.arc v u :=
      hreach.meekReach.arc_le ((applyTiered_arc C τ v u).mpr (.inr ⟨hd.symm, lt_of_not_ge hlt⟩))
    exact hrep.isAcyclic.not_transGen_self u (.head huv (.single (hrep.adj_of_arc hG_vu)))
  · exact (digraphEncodes_tieredKnowledge_iff D₀ τ).mp henc₀ (hrep₀.adj_of_arc ha)
  · have hG_vu : G.arc v u :=
      hreach.meekReach.arc_le ((applyTiered_arc C τ v u).mpr (.inl ha))
    exact (hrep.isAcyclic.not_transGen_self u
      (.head huv (.single (hrep.adj_of_arc hG_vu)))).elim

private lemma digon_reachable_of_list_digon {H : SimpleGraph V} {π : List V}
    (hstep : ∀ i : ℕ, ∀ hi : i + 1 < π.length, H.Adj (π[i]'(by omega)) (π[i + 1]'hi))
    {i j : ℕ} (hi : i < π.length) (hj : j < π.length) :
    H.Reachable (π[i]'hi) (π[j]'hj) := by
  suffices key : ∀ d a : ℕ, (ha : a < π.length) → (had : a + d < π.length) →
      H.Reachable (π[a]'ha) (π[a + d]'had) by
    rcases le_total i j with hij | hji
    · simpa only [show i + (j - i) = j by omega] using key (j - i) i hi (by omega)
    · simpa only [show j + (i - j) = i by omega] using (key (i - j) j hj (by omega)).symm
  intro d; induction d with
  | zero => intro a ha _; exact .refl _
  | succ d ih =>
    intro a ha had
    exact (ih a ha (by omega)).trans (hstep (a + d) (by omega)).reachable

private lemma digraph_adj_along_forced_path [Finite V] {C : MixedGraph V} (hC : C.IsCPDAG)
    {D : Digraph V} (hrep : C.Represents D) {τ : TieredOrdering V}
    (henc : DigraphEncodes D (tieredKnowledge τ)) {π : List V}
    (hπ : IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π)
    (h01 : ∀ h : 1 < π.length, τ (π[0]'(by omega)) < τ (π[1]'h)) :
    ∀ i : ℕ, ∀ hi : i + 1 < π.length, D.Adj (π[i]'(by omega)) (π[i + 1]'hi) := by
  rw [isUnshieldedPath_iff, isSimplePath_iff] at hπ
  rcases hπ with ⟨⟨_, hnodup, hstep⟩, hunsh⟩
  simp only [MixedGraph.underlyingGraph_ofSimpleGraph] at hstep hunsh
  intro i hi
  induction i with
  | zero =>
    rcases hrep.adj_or_adj_of_digon (hstep 0 hi) with h | h
    · exact h
    · exact absurd ((digraphEncodes_tieredKnowledge_iff D τ).mp henc h) (not_le_of_gt (h01 hi))
  | succ k ih =>
    rcases hrep.adj_or_adj_of_digon (hstep (k + 1) hi) with h | h
    · exact h
    · have hne : π[k]'(by omega) ≠ π[k + 2]'hi := fun heq ↦ by
        have := hnodup.getElem_inj_iff.mp heq; omega
      have hn_und := not_underlying_of_digon_reachable hC.isChainGraph
        ((hstep k (by omega)).reachable.trans (hstep (k + 1) hi).reachable) (hunsh k hi)
      have himm := isImmorality_of_not_underlying hrep.toSimpleGraphInclusive_eq hne
        (ih (by omega)) h hn_und
      exact (C.disjoint_digon_arc (hstep k (by omega))
        (hrep.isVStructure_of_isImmorality himm).arc_left).elim

private lemma digraph_transGen_of_adj_chain {D : Digraph V} {π : List V}
    (hadj : ∀ i : ℕ, ∀ hi : i + 1 < π.length, D.Adj (π[i]'(by omega)) (π[i + 1]'hi))
    {i j : ℕ} (hij : i < j) (hj : j < π.length) :
    TransGen D.Adj (π[i]'(by omega)) (π[j]'hj) := by
  suffices key : ∀ d : ℕ, 1 ≤ d → ∀ a : ℕ, (ha : a + d < π.length) →
      TransGen D.Adj (π[a]'(by omega)) (π[a + d]'ha) by
    simpa only [show i + (j - i) = j by omega] using key (j - i) (by omega) i (by omega)
  intro d hd; induction d with
  | zero => omega
  | succ d ih =>
    intro a ha
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hd) with rfl | hd1
    · exact .single (hadj a ha)
    · exact (ih (by omega) a (by omega)).tail (hadj (a + d) ha)

private lemma arc_imp_of_meek1Reach_applyTiered [Finite V] {C : MixedGraph V} (hC : C.IsCPDAG)
    {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ)) {G : MixedGraph V}
    (hreach : (applyTiered C τ).Meek1Reach G) :
    ∀ ⦃u v : V⦄, G.arc u v → C.arc u v ∨ IsForcedByTieredPath C τ u v := by
  rw [MixedGraph.meek1Reach_iff] at hreach
  induction hreach with
  | refl =>
    intro u v ha
    rw [applyTiered_arc] at ha
    rcases ha with hCa | ⟨hd, hlt⟩
    · exact .inl hCa
    · refine .inr (isForcedByTieredPath_iff.mpr
        ⟨[u, v], ?_, by simp, ⟨by simp, hlt⟩, ⟨by simp, rfl, rfl⟩⟩)
      rw [isUnshieldedPath_iff, isSimplePath_iff]
      refine ⟨⟨by simp, List.nodup_cons.mpr ⟨by simp [hd.ne], List.nodup_singleton v⟩,
          fun i hi ↦ ?_⟩, fun i hi ↦ by simp at hi⟩
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simpa using hd
  | @tail G' G'' hreach' hstep ih =>
    have hreach'_mk : (applyTiered C τ).Meek1Reach G' := (MixedGraph.meek1Reach_iff).mpr hreach'
    intro u v ha
    rcases (MixedGraph.meek1Step_iff).mp hstep with ⟨b, c, hr1, rfl⟩
    rw [MixedGraph.orientArc_arc] at ha
    rcases ha with ha | ⟨hbc_dig, rfl, rfl⟩
    · exact ih ha
    · obtain ⟨_, a, hab_G', hn_ac_G'⟩ := (MixedGraph.meekRule1_iff).mp hr1
      have hG'_und : G'.underlyingGraph = C.underlyingGraph :=
        hreach'_mk.meekReach.underlyingGraph_eq.trans (applyTiered_underlyingGraph C τ)
      have hbc_C : C.digon.Adj u v :=
        ((applyTiered_digon_adj C τ u v).mp (hreach'_mk.meekReach.digon_le hbc_dig)).1
      have hn_ac_C : ¬ C.underlyingGraph.Adj a v := hG'_und ▸ hn_ac_G'
      rcases ih hab_G' with hCau | hforced
      · exact ((MixedGraph.isMeek1Closed_iff).mp hC.isMeek1Closed u v
          ((MixedGraph.meekRule1_iff).mpr ⟨hbc_C, a, hCau, hn_ac_C⟩)).elim
      · obtain ⟨π, hπ, h2, ⟨_, h01⟩, ⟨_, ha_eq, hb_eq⟩⟩ := isForcedByTieredPath_iff.mp hforced
        obtain ⟨D₀, hrep₀, henc₀⟩ := consistentWith_iff.mp hc
        have hG'_rep : G'.Represents D₀ :=
          meek1Reach_represents_of_digraphEncodes hrep₀ henc₀ hreach'_mk
        have hne_av : a ≠ v := fun heq ↦ G'.disjoint_digon_arc_symm hbc_dig (heq ▸ hab_G')
        have hD₀_uv : D₀.Adj u v := by
          rcases hrep₀.adj_or_adj_of_digon hbc_C with h | h
          · exact h
          · have himm := isImmorality_of_not_underlying hrep₀.toSimpleGraphInclusive_eq hne_av
              (hG'_rep.adj_of_arc hab_G') h hn_ac_C
            exact (C.disjoint_digon_arc_symm hbc_C
              (hrep₀.isVStructure_of_isImmorality himm).arc_right).elim
        have hv_notMem : v ∉ π := by
          intro hvmem
          obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp hvmem
          have hne_ku : k ≠ π.length - 1 := fun heq ↦
            hbc_C.ne (hb_eq.symm.trans (heq ▸ hkv))
          have hD₀_chain := digraph_adj_along_forced_path hC hrep₀ henc₀ hπ (fun _ ↦ h01)
          have hk_lt : k < π.length - 1 := Nat.lt_of_le_of_ne (Nat.le_pred_of_lt hk) hne_ku
          have htr : TransGen D₀.Adj v u := by
            have := digraph_transGen_of_adj_chain hD₀_chain hk_lt (by omega)
            rwa [hkv, hb_eq] at this
          exact hrep₀.isAcyclic.not_transGen_self v (htr.tail hD₀_uv)
        have hπ_parts := isUnshieldedPath_iff.mp hπ
        have hsimp_parts := isSimplePath_iff.mp hπ_parts.1
        refine .inr (isForcedByTieredPath_iff.mpr
          ⟨π ++ [v], ?_, by simp; omega, ⟨by simp; omega, ?_⟩, ⟨by simp; omega, ?_⟩⟩)
        · rw [isUnshieldedPath_iff, isSimplePath_iff]
          refine ⟨⟨by simp, List.nodup_append.mpr ⟨hsimp_parts.2.1, List.nodup_singleton v, ?_⟩,
              fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩
          · intro x hx y hy; rw [List.mem_singleton.mp hy]; exact fun heq ↦ hv_notMem (heq ▸ hx)
          · simp only [List.length_append, List.length_singleton] at hi
            simp only [MixedGraph.underlyingGraph_ofSimpleGraph]
            rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi_lt | hi_eq
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hi_lt]
              simpa [MixedGraph.underlyingGraph_ofSimpleGraph] using hsimp_parts.2.2 i hi_lt
            · have hi_last : i = π.length - 1 := by omega
              subst hi_last
              rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              simpa [hb_eq] using hbc_C
          · simp only [List.length_append, List.length_singleton] at hi
            simp only [MixedGraph.underlyingGraph_ofSimpleGraph]
            rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi_lt | hi_eq
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hi_lt]
              simpa [MixedGraph.underlyingGraph_ofSimpleGraph] using hπ_parts.2 i hi_lt
            · have hi_pen : i = π.length - 2 := by omega
              subst hi_pen
              rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              simpa [ha_eq] using fun h ↦ hn_ac_C (C.adj_underlyingGraph_of_digon h)
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]; exact h01
        · simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          simp [hb_eq]

private lemma arc_along_forced_path [Finite V] {C : MixedGraph V} (hC : C.IsCPDAG)
    {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ)) {G : MixedGraph V}
    (hreach : (applyTiered C τ).Meek1Reach G) (hm1 : G.IsMeek1Closed) {π : List V}
    (hπ : IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π)
    (h01 : ∀ h : 1 < π.length, τ (π[0]'(by omega)) < τ (π[1]'h)) :
    ∀ i : ℕ, ∀ hi : i + 1 < π.length, G.arc (π[i]'(by omega)) (π[i + 1]'hi) := by
  have hπ_parts := isUnshieldedPath_iff.mp hπ
  have hsimp_parts := isSimplePath_iff.mp hπ_parts.1
  have hG_und : G.underlyingGraph = C.underlyingGraph :=
    hreach.meekReach.underlyingGraph_eq.trans (applyTiered_underlyingGraph C τ)
  obtain ⟨D₀, hrep₀, henc₀⟩ := consistentWith_iff.mp hc
  have hG_rep : G.Represents D₀ := meek1Reach_represents_of_digraphEncodes hrep₀ henc₀ hreach
  have hD₀_chain := digraph_adj_along_forced_path hC hrep₀ henc₀ hπ h01
  intro i hi
  induction i with
  | zero =>
    have hd01 : C.digon.Adj (π[0]'(by omega)) (π[1]'hi) := by
      simpa [MixedGraph.underlyingGraph_ofSimpleGraph] using hsimp_parts.2.2 0 hi
    exact hreach.meekReach.arc_le ((applyTiered_arc C τ _ _).mpr (.inr ⟨hd01, h01 hi⟩))
  | succ k ih =>
    have hcdig : C.digon.Adj (π[k + 1]'(by omega)) (π[k + 2]'hi) := by
      simpa [MixedGraph.underlyingGraph_ofSimpleGraph] using hsimp_parts.2.2 (k + 1) hi
    rcases (G.underlyingGraph_adj _ _).mp
        (hG_und.symm ▸ C.adj_underlyingGraph_of_digon hcdig) with hd | ha | ha
    · have hcdig_k : C.digon.Adj (π[k]'(by omega)) (π[k + 1]'(by omega)) := by
        simpa [MixedGraph.underlyingGraph_ofSimpleGraph] using hsimp_parts.2.2 k (by omega)
      have hn_dig : ¬ C.digon.Adj (π[k]'(by omega)) (π[k + 2]'hi) := by
        simpa [MixedGraph.underlyingGraph_ofSimpleGraph] using hπ_parts.2 k hi
      have hn_und_C := not_underlying_of_digon_reachable hC.isChainGraph
        (hcdig_k.reachable.trans hcdig.reachable) hn_dig
      exact ((MixedGraph.isMeek1Closed_iff).mp hm1 (π[k + 1]'(by omega)) (π[k + 2]'hi)
        ((MixedGraph.meekRule1_iff).mpr
          ⟨hd, π[k]'(by omega), ih (by omega), hG_und.symm ▸ hn_und_C⟩)).elim
    · exact ha
    · exact (hrep₀.isAcyclic.not_transGen_self (π[k + 1]'(by omega))
        (.head (hD₀_chain (k + 1) hi) (.single (hG_rep.adj_of_arc ha)))).elim

/-- An arc `u → v` is oriented in the Meek-1 closure `G` of `applyTiered C τ` if and only if
either `C.arc u v` already held or `u → v` is forced along an unshielded undirected path starting
with a cross-tier edge. -/
theorem meek1Reach_arc_iff_isForcedByTieredPath [Finite V] {C : MixedGraph V} (hC : C.IsCPDAG)
    {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ)) {G : MixedGraph V}
    (hreach : (applyTiered C τ).Meek1Reach G) (hm1 : G.IsMeek1Closed) (u v : V) :
    G.arc u v ↔ C.arc u v ∨ IsForcedByTieredPath C τ u v := by
  refine ⟨fun ha ↦ arc_imp_of_meek1Reach_applyTiered hC hc hreach ha, ?_⟩
  rintro (hCuv | hf)
  · exact hreach.meekReach.arc_le ((applyTiered_arc C τ u v).mpr (.inl hCuv))
  · obtain ⟨π, hπ, h2, ⟨_, h01⟩, ⟨_, hu, hv⟩⟩ := isForcedByTieredPath_iff.mp hf
    have hstep := arc_along_forced_path hC hc hreach hm1 hπ (fun _ ↦ h01) (π.length - 2)
      (by omega)
    simpa only [hu, show π.length - 2 + 1 = π.length - 1 by omega, hv] using hstep

end TieredMeek1

section TheoremOneAndCorollaryOne
variable {V : Type*}

private def HasPDCycleLen (G : MixedGraph V) (n : ℕ) : Prop :=
  ∃ x : ℕ → V, G.arc (x n) (x 0) ∧ ∀ i < n, G.toDigraph.Adj (x i) (x (i + 1))

private lemma hasPDCycleLen_of_hasPartiallyDirectedCycle {G : MixedGraph V}
    (h : G.HasPartiallyDirectedCycle) : ∃ n : ℕ, HasPDCycleLen G n := by
  obtain ⟨u, v, huv, hvu⟩ := (MixedGraph.hasPartiallyDirectedCycle_iff).mp h
  suffices key : ∀ {a b : V}, ReflTransGen G.toDigraph.Adj a b →
      ∃ (n : ℕ) (x : ℕ → V), x 0 = a ∧ x n = b ∧ ∀ i < n, G.toDigraph.Adj (x i) (x (i + 1)) by
    obtain ⟨n, x, hx0, hxn, hsteps⟩ := key hvu
    exact ⟨n, x, by simpa [hx0, hxn] using huv, hsteps⟩
  intro a b hwalk
  induction hwalk using ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ ↦ b, rfl, rfl, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
  | @head p q hpq _ ih =>
    obtain ⟨n, x, hx0, hxn, hsteps⟩ := ih
    refine ⟨n + 1, fun i ↦ match i with | 0 => p | k + 1 => x k, rfl, hxn, fun i hi ↦ ?_⟩
    cases i with
    | zero => simpa [hx0] using hpq
    | succ k => exact hsteps k (Nat.succ_lt_succ_iff.mp hi)

/-- **Theorem 1 (`\label{theorem:cycles}`, Supplement Section D.2)**: the Meek-1 closure `G` of
`applyTiered C τ` contains no partially directed cycles. -/
theorem not_hasPartiallyDirectedCycle_of_meek1Closure_applyTiered [Finite V] {C : MixedGraph V}
    (hC : C.IsCPDAG) {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ))
    {G : MixedGraph V} (hreach : (applyTiered C τ).Meek1Reach G) (hm1 : G.IsMeek1Closed) :
    ¬ G.HasPartiallyDirectedCycle := by
  classical
  intro hpd
  have hex : ∃ m, HasPDCycleLen G m := hasPDCycleLen_of_hasPartiallyDirectedCycle hpd
  obtain ⟨n, ⟨x, harc, hsteps⟩, hmin⟩ :
      ∃ n, HasPDCycleLen G n ∧ ∀ m < n, ¬ HasPDCycleLen G m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun _ hm ↦ Nat.find_min hex hm⟩
  obtain ⟨D₀, hrep₀, henc₀⟩ := consistentWith_iff.mp hc
  have hG_rep : G.Represents D₀ := meek1Reach_represents_of_digraphEncodes hrep₀ henc₀ hreach
  have hG_und : G.underlyingGraph = C.underlyingGraph :=
    hreach.meekReach.underlyingGraph_eq.trans (applyTiered_underlyingGraph C τ)
  have hn_ge2 : 2 ≤ n := by
    rcases Nat.lt_trichotomy n 1 with h0 | rfl | hgt
    · obtain rfl : n = 0 := Nat.lt_one_iff.mp h0; exact (G.arc_irrefl _ harc).elim
    · rcases (G.toDigraph_adj _ _).mp (hsteps 0 (by omega)) with hd | ha
      exacts [(G.disjoint_digon_arc_symm hd harc).elim, (G.arc_asymm ha harc).elim]
    · exact hgt
  have hx_inj : ∀ a b : ℕ, a < b → b ≤ n → x a ≠ x b := by
    intro a b hab hbn hxeq
    by_cases ha0 : a = 0
    · subst ha0
      by_cases hbn' : b = n
      · subst hbn'; exact G.arc_irrefl _ (hxeq ▸ harc)
      · refine hmin (n - b) (by omega) ⟨fun i ↦ x (b + i), ?_, fun i hi ↦ ?_⟩
        · simpa [show b + (n - b) = n by omega, ← hxeq] using harc
        · simpa [Nat.add_assoc] using hsteps (b + i) (by omega)
    · let m := n - (b - a)
      refine hmin m (by omega) ⟨fun i ↦ if i ≤ a then x i else x (i + (b - a)), ?_, fun i hi ↦ ?_⟩
      · dsimp only; split_ifs <;> try omega
        · have : m = a := by omega
          rw [this, hxeq]; simpa [show b = n by omega] using harc
        · rw [show m + (b - a) = n by omega]; exact harc
      · dsimp only; split_ifs <;> try omega
        · exact hsteps i (by omega)
        · rw [show i = a by omega, show a + 1 + (b - a) = b + 1 by omega, hxeq]
          exact hsteps b (by omega)
        · rw [show i + 1 + (b - a) = (i + (b - a)) + 1 by omega]
          exact hsteps (i + (b - a)) (by omega)
  have hx_nochord : ∀ a b : ℕ, a + 2 ≤ b → b ≤ n → ¬ (a = 0 ∧ b = n) →
      ¬ G.underlyingGraph.Adj (x a) (x b) := by
    intro a b hab hbn _ hadj
    have hshort : ∀ (h : G.toDigraph.Adj (x a) (x b)), False := fun hadj_to ↦ by
      let m := n - (b - a) + 1
      refine hmin m (by omega)
        ⟨fun i ↦ if i ≤ a then x i else x (i + (b - a) - 1), ?_, fun i hi ↦ ?_⟩
      · dsimp only; split_ifs <;> try omega
        rw [show m + (b - a) - 1 = n by omega]; exact harc
      · dsimp only; split_ifs <;> try omega
        · exact hsteps i (by omega)
        · rw [show i = a by omega, show a + 1 + (b - a) - 1 = b by omega]; exact hadj_to
        · rw [show i + 1 + (b - a) - 1 = (i + (b - a) - 1) + 1 by omega]
          exact hsteps (i + (b - a) - 1) (by omega)
    rcases (G.underlyingGraph_adj _ _).mp hadj with hd | ha | ha
    · exact hshort ((G.toDigraph_adj _ _).mpr (.inl hd))
    · exact hshort ((G.toDigraph_adj _ _).mpr (.inr ha))
    · refine hmin (b - a) (by omega) ⟨fun i ↦ x (a + i), ?_, fun i hi ↦ ?_⟩
      · simpa [show a + (b - a) = b by omega, Nat.add_zero] using ha
      · simpa [Nat.add_assoc] using hsteps (a + i) (by omega)
  have hC_to_step : ∀ i < n, C.toDigraph.Adj (x i) (x (i + 1)) := by
    intro i hi
    have hund : C.underlyingGraph.Adj (x i) (x (i + 1)) := by
      rw [← hG_und]
      rcases (G.toDigraph_adj _ _).mp (hsteps i hi) with hd | ha
      exacts [G.adj_underlyingGraph_of_digon hd, G.adj_underlyingGraph_of_arc ha]
    rcases (C.underlyingGraph_adj _ _).mp hund with hd | ha | ha
    · exact (C.toDigraph_adj _ _).mpr (.inl hd)
    · exact (C.toDigraph_adj _ _).mpr (.inr ha)
    · have hG_rev : G.arc (x (i + 1)) (x i) :=
        hreach.meekReach.arc_le ((applyTiered_arc C τ _ _).mpr (.inl ha))
      rcases (G.toDigraph_adj _ _).mp (hsteps i hi) with hd | ha'
      exacts [(G.disjoint_digon_arc_symm hd hG_rev).elim, (G.arc_asymm ha' hG_rev).elim]
  have hC_to_n0 : C.toDigraph.Adj (x n) (x 0) := by
    rcases (C.underlyingGraph_adj _ _).mp (hG_und ▸ G.adj_underlyingGraph_of_arc harc) with
      hd | ha | ha
    · exact (C.toDigraph_adj _ _).mpr (.inl hd)
    · exact (C.toDigraph_adj _ _).mpr (.inr ha)
    · exact (G.arc_asymm harc
        (hreach.meekReach.arc_le ((applyTiered_arc C τ _ _).mpr (.inl ha)))).elim
  have hC_refl_le : ∀ a b : ℕ, a ≤ b → b ≤ n → ReflTransGen C.toDigraph.Adj (x a) (x b) := by
    intro a b hab hbn
    suffices key : ∀ d : ℕ, a + d ≤ n → ReflTransGen C.toDigraph.Adj (x a) (x (a + d)) by
      simpa only [show a + (b - a) = b by omega] using key (b - a) (by omega)
    intro d hd; induction d with
    | zero => exact .refl
    | succ d ih => exact (ih (by omega)).tail (hC_to_step (a + d) (by omega))
  have hC_dig_step : ∀ i < n, C.digon.Adj (x i) (x (i + 1)) := fun i hi ↦ by
    rcases (C.toDigraph_adj _ _).mp (hC_to_step i hi) with hd | ha
    · exact hd
    · exact (hC.isChainGraph.not_hasPartiallyDirectedCycle
        ((MixedGraph.hasPartiallyDirectedCycle_iff).mpr ⟨x i, x (i + 1), ha,
          ((hC_refl_le (i + 1) n (by omega) le_rfl).tail hC_to_n0).trans
            (hC_refl_le 0 i (Nat.zero_le i) (by omega))⟩)).elim
  have hC_dig_n0 : C.digon.Adj (x n) (x 0) := by
    rcases (C.toDigraph_adj _ _).mp hC_to_n0 with hd | ha
    · exact hd
    · exact (hC.isChainGraph.not_hasPartiallyDirectedCycle
        ((MixedGraph.hasPartiallyDirectedCycle_iff).mpr
          ⟨x n, x 0, ha, hC_refl_le 0 n (Nat.zero_le n) le_rfl⟩)).elim
  have htau_step : ∀ {u v : V}, G.toDigraph.Adj u v → τ u ≤ τ v := fun huv ↦ by
    rcases (G.toDigraph_adj _ _).mp huv with hd | ha
    · exact ((applyTiered_digon_adj C τ _ _).mp (hreach.meekReach.digon_le hd)).2.le
    · exact (digraphEncodes_tieredKnowledge_iff D₀ τ).mp henc₀ (hG_rep.adj_of_arc ha)
  have htau_le : ∀ a b : ℕ, a ≤ b → b ≤ n → τ (x a) ≤ τ (x b) := by
    intro a b hab hbn
    suffices key : ∀ d : ℕ, a + d ≤ n → τ (x a) ≤ τ (x (a + d)) by
      simpa only [show a + (b - a) = b by omega] using key (b - a) (by omega)
    intro d hd; induction d with
    | zero => exact le_rfl
    | succ d ih => exact (ih (by omega)).trans (htau_step (hsteps (a + d) (by omega)))
  have htau_eq : ∀ i ≤ n, τ (x i) = τ (x 0) := fun i hi ↦ le_antisymm
    ((htau_le i n hi le_rfl).trans
      ((digraphEncodes_tieredKnowledge_iff D₀ τ).mp henc₀ (hG_rep.adj_of_arc harc)))
    (htau_le 0 i (Nat.zero_le i) hi)
  rcases eq_or_lt_of_le hn_ge2 with hn2 | hn_ge3
  · subst hn2
    let a := x 2; let b := x 0; let c := x 1
    have hc_ab : C.digon.Adj a b := hC_dig_n0
    have hc_bc : C.digon.Adj b c := hC_dig_step 0 (by omega)
    have hc_ca : C.digon.Adj c a := hC_dig_step 1 (by omega)
    have htau_ac : τ a = τ c := (htau_eq 2 le_rfl).trans (htau_eq 1 (by omega)).symm
    have hforced : IsForcedByTieredPath C τ a b :=
      ((meek1Reach_arc_iff_isForcedByTieredPath hC hc hreach hm1 a b).mp harc).resolve_left
        (C.disjoint_digon_arc hc_ab)
    obtain ⟨π, hπ, _, ⟨_, h01⟩, ⟨_, ha_eq, hb_eq⟩⟩ := isForcedByTieredPath_iff.mp hforced
    have hsimp_parts := isSimplePath_iff.mp (isUnshieldedPath_iff.mp hπ).1
    have h3 : 3 ≤ π.length := by
      by_contra hlt
      have hlen2 : π.length = 2 := by omega
      have h0a : π[0]'(by omega) = a := by simpa [hlen2] using ha_eq
      have h1b : π[1]'(by omega) = b := by simpa [hlen2] using hb_eq
      rw [h0a, h1b, htau_eq 2 le_rfl] at h01
      exact lt_irrefl _ h01
    have hG_path := arc_along_forced_path hC hc hreach hm1 hπ (fun _ ↦ h01)
    have hC_nochord := unshielded_chordless_of_isChordal hC.isChordal_digon hπ
    have hG_nob : ∀ j : ℕ, (hj : j ≤ π.length - 3) →
        ¬ G.underlyingGraph.Adj (π[j]'(by omega)) b := by
      intro j hj
      have hstep_dig : ∀ t : ℕ, ∀ ht : t + 1 < π.length,
          C.digon.Adj (π[t]'(by omega)) (π[t + 1]'ht) := fun t ht ↦ by
        simpa [MixedGraph.underlyingGraph_ofSimpleGraph] using hsimp_parts.2.2 t ht
      rw [hG_und]
      have hreach_dig : C.digon.Reachable (π[j]'(by omega)) b := by
        simpa [hb_eq] using digon_reachable_of_list_digon hstep_dig
          (show j < π.length by omega) (show π.length - 1 < π.length by omega)
      exact not_underlying_of_digon_reachable hC.isChainGraph hreach_dig
        (by simpa [hb_eq] using hC_nochord j (π.length - 1) (by omega) (by omega))
    have hdown : ∀ k ≤ π.length - 2,
        C.digon.Adj (π[π.length - 2 - k]'(by omega)) c ∧
          ¬ G.arc (π[π.length - 2 - k]'(by omega)) c := by
      intro k hk
      induction k with
      | zero =>
        simp only [Nat.sub_zero, ha_eq]
        refine ⟨hc_ca.symm, fun hac ↦ ?_⟩
        rcases (G.toDigraph_adj _ _).mp (hsteps 1 (by omega)) with hd | ha
        exacts [G.disjoint_digon_arc_symm hd hac, G.arc_asymm ha hac]
      | succ k ih =>
        obtain ⟨hc_j1, hna_j1⟩ := ih (by omega)
        let j : ℕ := π.length - 2 - (k + 1)
        have hj1 : j + 1 = π.length - 2 - k := by omega
        change C.digon.Adj (π[j]'(by omega)) c ∧ ¬ G.arc (π[j]'(by omega)) c
        simp only [← hj1] at hc_j1 hna_j1
        have hG_und_jc : G.underlyingGraph.Adj (π[j]'(by omega)) c := by
          by_contra hn_jc
          rcases (G.underlyingGraph_adj _ _).mp
              (hG_und.symm ▸ C.adj_underlyingGraph_of_digon hc_j1) with hd | ha | ha
          · exact (MixedGraph.isMeek1Closed_iff).mp hm1 (π[j + 1]'(by omega)) c
              ((MixedGraph.meekRule1_iff).mpr ⟨hd, π[j]'(by omega), hG_path j (by omega), hn_jc⟩)
          · exact hna_j1 ha
          · have hne_jc : π[j]'(by omega) ≠ c := fun heq ↦
              hG_nob j (by omega) (heq ▸ hG_und.symm ▸ C.adj_underlyingGraph_of_digon hc_bc.symm)
            have himm := isImmorality_of_not_underlying hG_rep.toSimpleGraphInclusive_eq hne_jc
              (hG_rep.adj_of_arc (hG_path j (by omega))) (hG_rep.adj_of_arc ha) hn_jc
            exact C.disjoint_digon_arc_symm hc_j1
              (hrep₀.isVStructure_of_isImmorality himm).arc_right
        have hc_jc : C.digon.Adj (π[j]'(by omega)) c := by
          have hC_j : C.digon.Adj (π[j]'(by omega)) (π[j + 1]'(by omega)) := by
            simpa [MixedGraph.underlyingGraph_ofSimpleGraph] using hsimp_parts.2.2 j (by omega)
          have hreach_jc := hC_j.reachable.trans hc_j1.reachable
          rcases (C.underlyingGraph_adj _ _).mp (hG_und ▸ hG_und_jc) with hd | ha | ha
          exacts [hd, (hC.isChainGraph.not_arc_of_digon_reachable hreach_jc ha).elim,
            (hC.isChainGraph.not_arc_of_digon_reachable hreach_jc.symm ha).elim]
        refine ⟨hc_jc, fun hG_jc ↦ ?_⟩
        rcases (G.toDigraph_adj _ _).mp (hsteps 0 (by omega)) with hd_bc | ha_bc
        · exact (MixedGraph.isMeek1Closed_iff).mp hm1 c b
            ((MixedGraph.meekRule1_iff).mpr
              ⟨hd_bc.symm, π[j]'(by omega), hG_jc, hG_nob j (by omega)⟩)
        · have hne_jb : π[j]'(by omega) ≠ b := fun heq ↦ by
            have := hsimp_parts.2.1.getElem_inj_iff.mp (heq.trans hb_eq.symm); omega
          have himm := isImmorality_of_not_underlying hG_rep.toSimpleGraphInclusive_eq hne_jb
            (hG_rep.adj_of_arc hG_jc) (hG_rep.adj_of_arc ha_bc) (hG_nob j (by omega))
          exact C.disjoint_digon_arc hc_bc (hrep₀.isVStructure_of_isImmorality himm).arc_right
    obtain ⟨hc_0c, hna_0c⟩ := hdown (π.length - 2) le_rfl
    simp only [Nat.sub_self] at hc_0c hna_0c
    have htau_1a : τ (π[1]'(by omega)) ≤ τ a := by
      suffices key : ∀ d : ℕ, (hd : 1 + d ≤ π.length - 2) →
          τ (π[1]'(by omega)) ≤ τ (π[1 + d]'(by omega)) by
        simpa only [show 1 + (π.length - 2 - 1) = π.length - 2 by omega, ha_eq] using
          key (π.length - 2 - 1) (by omega)
      intro d hd; induction d with
      | zero => exact le_rfl
      | succ d ih =>
        exact (ih (by omega)).trans ((digraphEncodes_tieredKnowledge_iff D₀ τ).mp henc₀
          (hG_rep.adj_of_arc (hG_path (1 + d) (by omega))))
    exact hna_0c (hreach.meekReach.arc_le
      ((applyTiered_arc C τ _ _).mpr (.inr ⟨hc_0c, lt_of_lt_of_le h01 (htau_1a.trans htau_ac.le)⟩)))
  · exact not_isChordal_of_cycle_map (n + 1) (by omega) x
      (fun i j hij hjn ↦ hx_inj i j hij (by omega))
      (fun i hi ↦ hC_dig_step i (by omega)) (by simpa using hC_dig_n0)
      (fun i j hij hjn hne hc' ↦ hx_nochord i j hij (by omega) (by simpa using hne)
        (hG_und ▸ C.adj_underlyingGraph_of_digon hc')) hC.isChordal_digon

/-- **Corollary 1 (`\label{corollary:chain}`, part 1)**: the Meek-1 closure `G` of
`applyTiered C τ` is a chain graph. -/
theorem isChainGraph_of_meek1Closure_applyTiered [Finite V] {C : MixedGraph V} (hC : C.IsCPDAG)
    {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ)) {G : MixedGraph V}
    (hreach : (applyTiered C τ).Meek1Reach G) (hm1 : G.IsMeek1Closed) :
    G.IsChainGraph :=
  MixedGraph.isChainGraph_of_not_hasPartiallyDirectedCycle
    (not_hasPartiallyDirectedCycle_of_meek1Closure_applyTiered hC hc hreach hm1)

/-- **Corollary 1 (`\label{corollary:chain}`, part 2)**: the undirected subgraph `G.digon` of
the Meek-1 closure `G` of `applyTiered C τ` is chordal. -/
theorem isChordal_digon_of_meek1Closure_applyTiered [Finite V] {C : MixedGraph V}
    (hC : C.IsCPDAG) {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ))
    {G : MixedGraph V} (hreach : (applyTiered C τ).Meek1Reach G) (hm1 : G.IsMeek1Closed) :
    G.digon.IsChordal := by
  obtain ⟨D₀, hrep₀, henc₀⟩ := consistentWith_iff.mp hc
  have hG_rep : G.Represents D₀ := meek1Reach_represents_of_digraphEncodes hrep₀ henc₀ hreach
  have hchain := isChainGraph_of_meek1Closure_applyTiered hC hc hreach hm1
  exact hchain.digon_isChordal_of_forall_isImmorality hrep₀.isAcyclic
    hG_rep.toSimpleGraphInclusive_eq fun a b c hi ↦
      ⟨(hG_rep.isVStructure_of_isImmorality hi).arc_left,
        (hG_rep.isVStructure_of_isImmorality hi).arc_right⟩

end TheoremOneAndCorollaryOne

section MainLemma
variable {V : Type*}

private lemma essentialMPDAG_represents_of_represents {C : MixedGraph V} {K : BackgroundKnowledge V}
    {D : Digraph V} (hrep : C.Represents D) (henc : DigraphEncodes D K) :
    (essentialMPDAG C K).Represents D := by
  have hc : ConsistentWith C K := consistentWith_iff.mpr ⟨D, hrep, henc⟩
  rw [MixedGraph.represents_iff]
  refine ⟨hrep.isAcyclic,
    hrep.toSimpleGraphInclusive_eq.trans (essentialMPDAG_underlyingGraph C K).symm,
    fun u v ha ↦ ((essentialMPDAG_arc C K u v).mp ha).2.2 D hrep henc,
    fun u w v himm ↦ ?_⟩
  have hvs := hrep.isVStructure_of_isImmorality himm
  rw [MixedGraph.isVStructure_iff] at hvs ⊢
  refine ⟨hvs.1,
    (essentialMPDAG_arc C K u w).mpr
      ⟨C.adj_underlyingGraph_of_arc hvs.2.1, hc, fun _ h' _ ↦ h'.adj_of_arc hvs.2.1⟩,
    (essentialMPDAG_arc C K v w).mpr
      ⟨C.adj_underlyingGraph_of_arc hvs.2.2.1, hc, fun _ h' _ ↦ h'.adj_of_arc hvs.2.2.1⟩,
    ?_⟩
  rw [essentialMPDAG_underlyingGraph]; exact hvs.2.2.2

private lemma essentialMPDAG_isMeekClosed (C : MixedGraph V) (K : BackgroundKnowledge V) :
    (essentialMPDAG C K).IsMeekClosed := by
  let E := essentialMPDAG C K
  rw [MixedGraph.isMeekClosed_iff, MixedGraph.isMeek1Closed_iff, MixedGraph.isMeek2Closed_iff,
    MixedGraph.isMeek3Closed_iff, MixedGraph.isMeek4Closed_iff]
  refine ⟨fun b c hr ↦ ?_, fun a c hr ↦ ?_, fun a d hr ↦ ?_, fun c d hr ↦ ?_⟩
  · obtain ⟨hdig, a, hab, _⟩ := (MixedGraph.meekRule1_iff).mp hr
    exact E.disjoint_digon_arc hdig ((essentialMPDAG_arc C K b c).mpr
      ⟨essentialMPDAG_underlyingGraph C K ▸ E.adj_underlyingGraph_of_digon hdig,
        ((essentialMPDAG_arc C K a b).mp hab).2.1, fun D hrep henc ↦
          (essentialMPDAG_represents_of_represents hrep henc).adj_of_meekRule1 hr⟩)
  · obtain ⟨hdig, b, hab, _⟩ := (MixedGraph.meekRule2_iff).mp hr
    exact E.disjoint_digon_arc hdig ((essentialMPDAG_arc C K a c).mpr
      ⟨essentialMPDAG_underlyingGraph C K ▸ E.adj_underlyingGraph_of_digon hdig,
        ((essentialMPDAG_arc C K a b).mp hab).2.1, fun D hrep henc ↦
          (essentialMPDAG_represents_of_represents hrep henc).adj_of_meekRule2 hr⟩)
  · obtain ⟨hdig, b, _, _, _, _, _, hbd, _⟩ := (MixedGraph.meekRule3_iff).mp hr
    exact E.disjoint_digon_arc hdig ((essentialMPDAG_arc C K a d).mpr
      ⟨essentialMPDAG_underlyingGraph C K ▸ E.adj_underlyingGraph_of_digon hdig,
        ((essentialMPDAG_arc C K b d).mp hbd).2.1, fun D hrep henc ↦
          (essentialMPDAG_represents_of_represents hrep henc).adj_of_meekRule3 hr⟩)
  · obtain ⟨hdig, a, b, _, hab, _, _, _⟩ := (MixedGraph.meekRule4_iff).mp hr
    exact E.disjoint_digon_arc hdig ((essentialMPDAG_arc C K c d).mpr
      ⟨essentialMPDAG_underlyingGraph C K ▸ E.adj_underlyingGraph_of_digon hdig,
        ((essentialMPDAG_arc C K a b).mp hab).2.1, fun D hrep henc ↦
          (essentialMPDAG_represents_of_represents hrep henc).adj_of_meekRule4 hr⟩)

private lemma eq_essentialMPDAG_of_arc_iff {C G : MixedGraph V} {K : BackgroundKnowledge V}
    (hG_und : G.underlyingGraph = C.underlyingGraph)
    (harc : ∀ u v : V, G.arc u v ↔ (essentialMPDAG C K).arc u v) :
    G = essentialMPDAG C K := by
  ext u v
  · rw [essentialMPDAG_digon_adj]
    have hund : G.underlyingGraph.Adj u v ↔ C.underlyingGraph.Adj u v := by rw [hG_und]
    constructor
    · intro hd
      exact ⟨hund.mp (G.adj_underlyingGraph_of_digon hd),
        (harc u v).not.mp (G.not_digon_of_arc · hd),
        (harc v u).not.mp (G.not_digon_of_arc_symm · hd)⟩
    · rintro ⟨hc_adj, hna1, hna2⟩
      rcases (G.underlyingGraph_adj u v).mp (hund.mpr hc_adj) with hd | ha | ha
      exacts [hd, (hna1 ((harc u v).mp ha)).elim, (hna2 ((harc v u).mp ha)).elim]
  · exact harc u v

private lemma represents_of_represents_sub {C G : MixedGraph V} {D D₀ : Digraph V}
    (hG_und : G.underlyingGraph = C.underlyingGraph)
    (hC_le : ∀ u v : V, C.arc u v → G.arc u v) (hC₀ : C.Represents D₀)
    (hG₀ : G.Represents D₀) (hrep : G.Represents D) : C.Represents D := by
  rw [MixedGraph.represents_iff]
  refine ⟨hrep.isAcyclic, hrep.toSimpleGraphInclusive_eq.trans hG_und,
    fun u v ha ↦ hrep.adj_of_arc (hC_le u v ha), fun u w v himm ↦ ?_⟩
  have hvs := hrep.isVStructure_of_isImmorality himm
  exact hC₀.isVStructure_of_isImmorality (isImmorality_of_not_underlying
    hG₀.toSimpleGraphInclusive_eq hvs.ne (hG₀.adj_of_arc hvs.arc_left)
    (hG₀.adj_of_arc hvs.arc_right) hvs.not_adj)

/-- **Lemma 1 (`\label{mainlemma}`, Supplement Section D.1)**: any Meek-1 closure `G` of
`applyTiered C τ` coincides with the semantic tiered MPDAG `essentialMPDAG C (tieredKnowledge τ)`.
-/
theorem meek1Closure_eq_essentialMPDAG [Finite V] {C : MixedGraph V} (hC : C.IsCPDAG)
    {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ)) {G : MixedGraph V}
    (hcl : IsMeek1ClosureOf (applyTiered C τ) G) :
    G = essentialMPDAG C (tieredKnowledge τ) := by
  obtain ⟨hreach, hm1⟩ := isMeek1ClosureOf_iff.mp hcl
  have hchain := isChainGraph_of_meek1Closure_applyTiered hC hc hreach hm1
  have hchord := isChordal_digon_of_meek1Closure_applyTiered hC hc hreach hm1
  have hG_und : G.underlyingGraph = C.underlyingGraph :=
    hreach.meekReach.underlyingGraph_eq.trans (applyTiered_underlyingGraph C τ)
  obtain ⟨D₀, hrep₀, henc₀⟩ := consistentWith_iff.mp hc
  have hG_rep₀ : G.Represents D₀ := meek1Reach_represents_of_digraphEncodes hrep₀ henc₀ hreach
  have hrep_iff : ∀ D : Digraph V,
      G.Represents D ↔ C.Represents D ∧ DigraphEncodes D (tieredKnowledge τ) := by
    intro D
    refine ⟨fun hrep ↦ ⟨represents_of_represents_sub hG_und
        (fun u v ha ↦ hreach.meekReach.arc_le ((applyTiered_arc C τ u v).mpr (.inl ha)))
        hrep₀ hG_rep₀ hrep,
      digraphEncodes_tieredKnowledge_of_represents_applyTiered hc hreach hrep⟩,
      fun ⟨hC_rep, henc⟩ ↦ meek1Reach_represents_of_digraphEncodes hC_rep henc hreach⟩
  refine eq_essentialMPDAG_of_arc_iff hG_und fun u v ↦ ?_
  rw [essentialMPDAG_arc]
  constructor
  · intro ha
    exact ⟨hG_und ▸ G.adj_underlyingGraph_of_arc ha, hc,
      fun D hC_rep henc ↦ ((hrep_iff D).mpr ⟨hC_rep, henc⟩).adj_of_arc ha⟩
  · rintro ⟨hund, _, hall⟩
    rcases (G.underlyingGraph_adj u v).mp (hG_und.symm ▸ hund) with hd | ha | hrev
    · obtain ⟨D, hrep, hDvu⟩ :=
        hchain.exists_dagExtension_adj_of_isChordal_isMeek1Closed hchord hm1 hd.symm
      obtain ⟨hC_rep, henc⟩ := (hrep_iff D).mp hrep
      exact (hrep.isAcyclic.not_transGen_self u (.head (hall D hC_rep henc) (.single hDvu))).elim
    · exact ha
    · exact (hrep₀.isAcyclic.not_transGen_self u
        (.head (hall D₀ hrep₀ henc₀) (.single (hG_rep₀.adj_of_arc hrev)))).elim

/-- Any Meek-1 closure `G` of `applyTiered C τ` is closed under all four of Meek's rules. -/
theorem isMeekClosed_of_meek1Closure_applyTiered [Finite V] {C : MixedGraph V} (hC : C.IsCPDAG)
    {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ)) {G : MixedGraph V}
    (hcl : IsMeek1ClosureOf (applyTiered C τ) G) :
    G.IsMeekClosed := by
  rw [meek1Closure_eq_essentialMPDAG hC hc hcl]
  exact essentialMPDAG_isMeekClosed C (tieredKnowledge τ)

/-- Any full Meek 1–4 closure `G` of `applyKnowledge C (tieredKnowledge τ)` also equals
`essentialMPDAG C (tieredKnowledge τ)`. -/
theorem isMeekClosureOf_applyTiered_eq_essentialMPDAG [Finite V] {C : MixedGraph V}
    (hC : C.IsCPDAG) {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ))
    {G : MixedGraph V} (hcl : IsMeekClosureOf (applyKnowledge C (tieredKnowledge τ)) G) :
    G = essentialMPDAG C (tieredKnowledge τ) := by
  obtain ⟨hreach, hm⟩ := isMeekClosureOf_iff.mp hcl
  rw [← applyTiered_def] at hreach
  obtain ⟨E₁, hreach₁, hm1₁⟩ := MixedGraph.exists_meek1Reach_isMeek1Closed (applyTiered C τ)
  rw [meek1Closure_eq_essentialMPDAG hC hc (isMeek1ClosureOf_iff.mpr ⟨hreach₁, hm1₁⟩)] at hreach₁
  have hG_und : G.underlyingGraph = C.underlyingGraph :=
    hreach.underlyingGraph_eq.trans (applyTiered_underlyingGraph C τ)
  obtain ⟨D₀, hrep₀, henc₀⟩ := consistentWith_iff.mp hc
  have hG_rep₀ : G.Represents D₀ :=
    hreach.represents (applyTiered_represents_of_digraphEncodes hrep₀ henc₀)
  have hE_le_G : ∀ ⦃u v : V⦄, (essentialMPDAG C (tieredKnowledge τ)).arc u v → G.arc u v := by
    have hstep_inv : ∀ ⦃G' : MixedGraph V⦄, (applyTiered C τ).Meek1Reach G' →
        ∀ ⦃u v : V⦄, G'.arc u v → G.arc u v := by
      intro G' hreach'
      rw [MixedGraph.meek1Reach_iff] at hreach'
      induction hreach' with
      | refl => exact fun _ _ ha ↦ hreach.arc_le ha
      | @tail G' G'' hreach' hstep ih =>
        have hreach'_mk : (applyTiered C τ).Meek1Reach G' := (MixedGraph.meek1Reach_iff).mpr hreach'
        intro u v ha
        rcases (MixedGraph.meek1Step_iff).mp hstep with ⟨b, c, hr1, rfl⟩
        rw [MixedGraph.orientArc_arc] at ha
        rcases ha with ha | ⟨_, rfl, rfl⟩
        · exact ih ha
        · obtain ⟨hbc, a, hab, hnac⟩ := (MixedGraph.meekRule1_iff).mp hr1
          have hG'_und : G'.underlyingGraph = G.underlyingGraph :=
            (hreach'_mk.meekReach.underlyingGraph_eq.trans
              (applyTiered_underlyingGraph C τ)).trans hG_und.symm
          rcases (G.underlyingGraph_adj u v).mp
              (hG'_und ▸ G'.adj_underlyingGraph_of_digon hbc) with hd | ha | hcb
          · exact ((MixedGraph.isMeek1Closed_iff).mp hm.meek1 u v
              ((MixedGraph.meekRule1_iff).mpr ⟨hd, a, ih hab, hG'_und ▸ hnac⟩)).elim
          · exact ha
          · have hD₀_uv := (meek1Reach_represents_of_digraphEncodes hrep₀ henc₀
              hreach'_mk).adj_of_meekRule1 hr1
            exact (hrep₀.isAcyclic.not_transGen_self u
              (.head hD₀_uv (.single (hG_rep₀.adj_of_arc hcb)))).elim
    exact fun u v ha ↦ hstep_inv hreach₁ ha
  refine eq_essentialMPDAG_of_arc_iff hG_und fun u v ↦ ⟨fun ha ↦ ?_, fun ha ↦ hE_le_G ha⟩
  rw [essentialMPDAG_arc]
  exact ⟨hG_und ▸ G.adj_underlyingGraph_of_arc ha, hc, fun D hC_rep henc ↦
    (hreach.represents (applyTiered_represents_of_digraphEncodes hC_rep henc)).adj_of_arc ha⟩

/-- For any finite CPDAG `C` and consistent tiered ordering `τ`, `essentialMPDAG C
(tieredKnowledge τ)` is both the Meek-1 closure of `applyTiered C τ` and the full Meek 1–4
closure of `applyKnowledge C (tieredKnowledge τ)`. -/
theorem exists_tieredMPDAG [Finite V] (C : MixedGraph V) (hC : C.IsCPDAG)
    (τ : TieredOrdering V) (hc : ConsistentWith C (tieredKnowledge τ)) :
    IsMeek1ClosureOf (applyTiered C τ) (essentialMPDAG C (tieredKnowledge τ)) ∧
      IsMeekClosureOf (applyKnowledge C (tieredKnowledge τ))
        (essentialMPDAG C (tieredKnowledge τ)) := by
  obtain ⟨G, hreach, hm1⟩ := MixedGraph.exists_meek1Reach_isMeek1Closed (applyTiered C τ)
  have hcl1 : IsMeek1ClosureOf (applyTiered C τ) G := isMeek1ClosureOf_iff.mpr ⟨hreach, hm1⟩
  have hEq := meek1Closure_eq_essentialMPDAG hC hc hcl1
  have hm := isMeekClosed_of_meek1Closure_applyTiered hC hc hcl1
  subst hEq
  refine ⟨hcl1, isMeekClosureOf_iff.mpr ⟨?_, hm⟩⟩
  rw [← applyTiered_def]; exact hreach.meekReach

/-- The semantic tiered MPDAG `essentialMPDAG C (tieredKnowledge τ)` is closed under Meek's
Rule 1. -/
theorem essentialMPDAG_tiered_isMeek1Closed [Finite V] {C : MixedGraph V} (hC : C.IsCPDAG)
    {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ)) :
    (essentialMPDAG C (tieredKnowledge τ)).IsMeek1Closed :=
  (isMeek1ClosureOf_iff.mp (exists_tieredMPDAG C hC τ hc).1).2

/-- The semantic tiered MPDAG `essentialMPDAG C (tieredKnowledge τ)` is closed under all four of
Meek's orientation rules. -/
theorem essentialMPDAG_tiered_isMeekClosed [Finite V] {C : MixedGraph V} (hC : C.IsCPDAG)
    {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ)) :
    (essentialMPDAG C (tieredKnowledge τ)).IsMeekClosed :=
  (isMeekClosureOf_iff.mp (exists_tieredMPDAG C hC τ hc).2).2

/-- The semantic tiered MPDAG `essentialMPDAG C (tieredKnowledge τ)` has no partially directed
cycles. -/
theorem essentialMPDAG_tiered_not_hasPartiallyDirectedCycle [Finite V] {C : MixedGraph V}
    (hC : C.IsCPDAG) {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ)) :
    ¬ (essentialMPDAG C (tieredKnowledge τ)).HasPartiallyDirectedCycle :=
  let h := isMeek1ClosureOf_iff.mp (exists_tieredMPDAG C hC τ hc).1
  not_hasPartiallyDirectedCycle_of_meek1Closure_applyTiered hC hc h.1 h.2

/-- The semantic tiered MPDAG `essentialMPDAG C (tieredKnowledge τ)` is a chain graph. -/
theorem essentialMPDAG_tiered_isChainGraph [Finite V] {C : MixedGraph V} (hC : C.IsCPDAG)
    {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ)) :
    (essentialMPDAG C (tieredKnowledge τ)).IsChainGraph :=
  let h := isMeek1ClosureOf_iff.mp (exists_tieredMPDAG C hC τ hc).1
  isChainGraph_of_meek1Closure_applyTiered hC hc h.1 h.2

/-- The undirected subgraph `(essentialMPDAG C (tieredKnowledge τ)).digon` is chordal. -/
theorem essentialMPDAG_tiered_isChordal_digon [Finite V] {C : MixedGraph V} (hC : C.IsCPDAG)
    {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ)) :
    (essentialMPDAG C (tieredKnowledge τ)).digon.IsChordal :=
  let h := isMeek1ClosureOf_iff.mp (exists_tieredMPDAG C hC τ hc).1
  isChordal_digon_of_meek1Closure_applyTiered hC hc h.1 h.2

/-- Oriented arcs in `essentialMPDAG C (tieredKnowledge τ)` are exactly the arcs already in `C`
together with edges forced along an unshielded undirected path starting with a cross-tier edge.
-/
theorem essentialMPDAG_tiered_arc_iff_isForcedByTieredPath [Finite V] {C : MixedGraph V}
    (hC : C.IsCPDAG) {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ))
    (u v : V) :
    (essentialMPDAG C (tieredKnowledge τ)).arc u v ↔ C.arc u v ∨ IsForcedByTieredPath C τ u v :=
  let h := isMeek1ClosureOf_iff.mp (exists_tieredMPDAG C hC τ hc).1
  meek1Reach_arc_iff_isForcedByTieredPath hC hc h.1 h.2 u v

/-- A digraph `D` is represented by `essentialMPDAG C (tieredKnowledge τ)` if and only if it is
represented by `C` and encodes `tieredKnowledge τ`. -/
theorem essentialMPDAG_tiered_represents_iff [Finite V] {C : MixedGraph V} (hC : C.IsCPDAG)
    {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ)) {D : Digraph V} :
    (essentialMPDAG C (tieredKnowledge τ)).Represents D ↔
      C.Represents D ∧ DigraphEncodes D (tieredKnowledge τ) := by
  constructor
  · intro hrep
    have hreach := (isMeek1ClosureOf_iff.mp (exists_tieredMPDAG C hC τ hc).1).1
    obtain ⟨D₀, hrep₀, henc₀⟩ := consistentWith_iff.mp hc
    exact ⟨represents_of_represents_sub (essentialMPDAG_underlyingGraph C (tieredKnowledge τ))
        (fun u v ha ↦ (essentialMPDAG_arc C (tieredKnowledge τ) u v).mpr
          ⟨C.adj_underlyingGraph_of_arc ha, hc, fun _ h' _ ↦ h'.adj_of_arc ha⟩)
        hrep₀ (essentialMPDAG_represents_of_represents hrep₀ henc₀) hrep,
      digraphEncodes_tieredKnowledge_of_represents_applyTiered hc hreach hrep⟩
  · rintro ⟨hC_rep, henc⟩
    exact essentialMPDAG_represents_of_represents hC_rep henc

end MainLemma

section UndirectedPathInterpretation
variable {V : Type*}

private lemma exists_dagExtension_transGen_of_undirectedPath [Finite V] {G : MixedGraph V}
    (hchain : G.IsChainGraph) (hchord : G.digon.IsChordal) (hm1 : G.IsMeek1Closed) {a b : V}
    {π : List V} (hπ : IsUndirectedPath G π) (h2 : 2 ≤ π.length)
    (ha : π.head? = some a) (hb : π.getLast? = some b) :
    ∃ D : Digraph V, G.Represents D ∧ TransGen D.Adj a b := by
  classical
  suffices key : ∀ n : ℕ, ∀ π : List V, π.length = n →
      IsUndirectedPath G π → 2 ≤ π.length → π.head? = some a → π.getLast? = some b →
      ∃ D : Digraph V, G.Represents D ∧ TransGen D.Adj a b from
    key π.length π rfl hπ h2 ha hb
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro π hlen_eq hπ_und h2 ha hb
    rcases isUndirectedPath_iff.mp hπ_und with ⟨hsimp, hdig⟩
    rcases isSimplePath_iff.mp hsimp with ⟨_, hnodup, _⟩
    by_cases hunsh : ∀ i : ℕ, ∀ hi : i + 2 < π.length,
        ¬ G.underlyingGraph.Adj (π[i]'(by omega)) (π[i + 2]'hi)
    · obtain ⟨D, hrep, hin⟩ :=
        hchain.exists_dagExtension_inNeighborSet_eq_of_isChordal_isMeek1Closed
          hchord hm1 a (Set.empty_subset _) (Set.pairwise_empty _)
      have ha0 : π[0]'(by omega) = a := by
        have h0 : π[0]? = some a := by rwa [← List.head?_eq_getElem?]
        rw [List.getElem?_eq_getElem (by omega)] at h0; exact Option.some.inj h0
      have hbl : π[π.length - 1]'(by omega) = b := by
        have hl : π[π.length - 1]? = some b := by rwa [← List.getLast?_eq_getElem?]
        rw [List.getElem?_eq_getElem (by omega)] at hl; exact Option.some.inj hl
      have hD_chain : ∀ i : ℕ, ∀ hi : i + 1 < π.length,
          D.Adj (π[i]'(by omega)) (π[i + 1]'hi) := by
        intro i hi; induction i with
        | zero =>
          rcases hrep.adj_or_adj_of_digon (hdig 0 hi) with h | h
          · exact h
          · have hmem : π[1]'hi ∈ D.inNeighborSet a := ha0 ▸ h
            rw [hin, Set.union_empty] at hmem
            exact (G.disjoint_digon_arc_symm (ha0 ▸ hdig 0 hi) hmem).elim
        | succ k ihk =>
          rcases hrep.adj_or_adj_of_digon (hdig (k + 1) hi) with h | h
          · exact h
          · have hne : π[k]'(by omega) ≠ π[k + 2]'hi := fun heq ↦ by
              have := hnodup.getElem_inj_iff.mp heq; omega
            have himm := isImmorality_of_not_underlying hrep.toSimpleGraphInclusive_eq hne
              (ihk (by omega)) h (hunsh k hi)
            exact (G.disjoint_digon_arc (hdig k (by omega))
              (hrep.isVStructure_of_isImmorality himm).arc_left).elim
      have htr : TransGen D.Adj a b := by
        have := digraph_transGen_of_adj_chain hD_chain (by omega : 0 < π.length - 1) (by omega)
        rwa [ha0, hbl] at this
      exact ⟨D, hrep, htr⟩
    · push Not at hunsh
      obtain ⟨i, hi, hadj⟩ := hunsh
      have hreach_dig := (hdig i (by omega)).reachable.trans (hdig (i + 1) hi).reachable
      rcases (G.underlyingGraph_adj _ _).mp hadj with hd | harc | harc
      · let π' : List V := π.take (i + 1) ++ π.drop (i + 2)
        have ht_len : (π.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
        have hlen' : π'.length = π.length - 1 := by
          dsimp [π']; rw [List.length_append, ht_len, List.length_drop]; omega
        have hsub' : π'.Sublist π := by
          have hsplit := (List.take_append_drop (i + 1) π).symm
          rw [List.drop_eq_getElem_cons (by omega)] at hsplit
          conv_rhs => rw [hsplit]
          exact .append (List.Sublist.refl _) (.cons _ (List.Sublist.refl _))
        have ha' : π'.head? = some a := by
          dsimp [π']
          rw [List.head?_append_of_ne_nil _ (List.ne_nil_of_length_pos (by omega))]
          simp [List.head?_take, ha]
        have hb' : π'.getLast? = some b := by
          have hdrop_ne : π.drop (i + 2) ≠ [] :=
            List.ne_nil_of_length_pos (by rw [List.length_drop]; omega)
          dsimp [π']
          rw [List.getLast?_append_of_ne_nil _ hdrop_ne, List.getLast?_drop]
          simp [show ¬ π.length ≤ i + 2 by omega, hb]
        have hget_l : ∀ m (hm : m < i + 1), π'[m]'(by omega) = π[m]'(by omega) := by
          intro m hm; simp only [π', List.getElem_append_left (by rw [ht_len]; exact hm),
            List.getElem_take]
        have hget_r : ∀ m (hm1 : i + 1 ≤ m) (hm2 : m < π'.length),
            π'[m]'hm2 = π[m + 1]'(by omega) := by
          intro m hm1 hm2
          have h1 : (π.take (i + 1)).length ≤ m := by rw [ht_len]; exact hm1
          simp only [π', List.getElem_append_right h1, ht_len, List.getElem_drop]
          congr 1; omega
        have hdig' : ∀ k : ℕ, ∀ hk : k + 1 < π'.length,
            G.digon.Adj (π'[k]'(by omega)) (π'[k + 1]'hk) := by
          intro k hk
          rcases Nat.lt_trichotomy k i with hlt | rfl | hgt
          · rw [hget_l k (by omega), hget_l (k + 1) (by omega)]; exact hdig k (by omega)
          · rw [hget_l k (by omega), hget_r (k + 1) (by omega) hk]; exact hd
          · rw [hget_r k (by omega) (by omega), hget_r (k + 1) (by omega) hk]
            exact hdig (k + 1) (by omega)
        exact ih π'.length (by omega) π' rfl (isUndirectedPath_iff.mpr ⟨isSimplePath_iff.mpr
          ⟨List.ne_nil_of_length_pos (by omega), hnodup.sublist hsub',
            fun k hk ↦ G.adj_underlyingGraph_of_digon (hdig' k hk)⟩, hdig'⟩) (by omega) ha' hb'
      · exact (hchain.not_arc_of_digon_reachable hreach_dig harc).elim
      · exact (hchain.not_arc_of_digon_reachable hreach_dig.symm harc).elim

/-- **Section 3.1**: if `π` is an undirected path of length `≥ 2` from
`a` to `b` in the tiered MPDAG `essentialMPDAG C (tieredKnowledge τ)`, then there exist DAGs
`D₁, D₂` in the restricted Markov equivalence class such that `a` is an ancestor of `b` in `D₁`
and `b` is an ancestor of `a` in `D₂`. -/
theorem exists_reversible_ancestor_of_undirected_path [Finite V] {C : MixedGraph V}
    (hC : C.IsCPDAG) {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ))
    {π : List V} (hπ : IsUndirectedPath (essentialMPDAG C (tieredKnowledge τ)) π)
    (hlen : 2 ≤ π.length) {a b : V} (ha : π.head? = some a) (hb : π.getLast? = some b) :
    ∃ D₁ D₂ : Digraph V,
      C.Represents D₁ ∧ DigraphEncodes D₁ (tieredKnowledge τ) ∧
      C.Represents D₂ ∧ DigraphEncodes D₂ (tieredKnowledge τ) ∧
      TransGen D₁.Adj a b ∧ TransGen D₂.Adj b a := by
  let G := essentialMPDAG C (tieredKnowledge τ)
  have hchain := essentialMPDAG_tiered_isChainGraph hC hc
  have hchord := essentialMPDAG_tiered_isChordal_digon hC hc
  have hm1 := essentialMPDAG_tiered_isMeek1Closed hC hc
  obtain ⟨D₁, hrep₁, htr₁⟩ :=
    exists_dagExtension_transGen_of_undirectedPath hchain hchord hm1 hπ hlen ha hb
  have hπ_rev : IsUndirectedPath G π.reverse := by
    rcases isUndirectedPath_iff.mp hπ with ⟨hsimp, hdig⟩
    rcases isSimplePath_iff.mp hsimp with ⟨hne, hnodup, _⟩
    rw [isUndirectedPath_iff, isSimplePath_iff]
    have hget_rev : ∀ k (hk : k < π.reverse.length),
        π.reverse[k]'hk = π[π.length - 1 - k]'(by simp only [List.length_reverse] at hk; omega) :=
      fun k hk ↦ List.getElem_reverse hk
    have hdig_rev : ∀ i : ℕ, ∀ hi : i + 1 < π.reverse.length,
        G.digon.Adj (π.reverse[i]'(by omega)) (π.reverse[i + 1]'hi) := by
      intro i hi; simp only [List.length_reverse] at hi
      rw [hget_rev i (by simp only [List.length_reverse]; omega),
        hget_rev (i + 1) (by simp only [List.length_reverse]; omega)]
      simpa only [show π.length - 1 - (i + 1) + 1 = π.length - 1 - i by omega] using
        (hdig (π.length - 1 - (i + 1)) (by omega)).symm
    exact ⟨⟨mt List.reverse_eq_nil_iff.mp hne, List.nodup_reverse.mpr hnodup,
      fun i hi ↦ G.adj_underlyingGraph_of_digon (hdig_rev i hi)⟩, hdig_rev⟩
  obtain ⟨D₂, hrep₂, htr₂⟩ := exists_dagExtension_transGen_of_undirectedPath hchain hchord hm1
    hπ_rev (by simpa using hlen) (by simpa [List.head?_reverse] using hb)
    (by simpa [List.getLast?_reverse] using ha)
  obtain ⟨hC₁, henc₁⟩ := (essentialMPDAG_tiered_represents_iff hC hc).mp hrep₁
  obtain ⟨hC₂, henc₂⟩ := (essentialMPDAG_tiered_represents_iff hC hc).mp hrep₂
  exact ⟨D₁, D₂, hC₁, henc₁, hC₂, henc₂, htr₁, htr₂⟩

end UndirectedPathInterpretation

end Papers.arxiv_2306_01638
