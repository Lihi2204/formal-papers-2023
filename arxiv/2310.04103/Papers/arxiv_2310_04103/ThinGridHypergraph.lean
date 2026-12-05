module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pakanun Dokyeesun, "Maker-Breaker
   domination game on Cartesian products of graphs", arXiv:2310.04103 (v1),
   https://arxiv.org/abs/2310.04103. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.MakerBreaker

/-!
# Hypergraph Transversal Game Engine for Thin Grid Domination

This module develops the auxiliary hypergraph transversal game machinery used to establish
Forcan and Qi's Maker–Breaker domination number formulas on thin grids
$P_2 \mathbin{\square} P_n$ in `ThinGridLowerBounds.lean` and `ThinGrids.lean` for
Pakanun Dokyeesun, *Maker-Breaker domination game on Cartesian products of graphs*
(`arXiv:2310.04103v1`), proved under standard Lean axioms.

Viewing the closed neighborhoods $\{N_G[v] : v \in V(G)\}$ as hyperedges reduces the
Maker–Breaker domination game on $G$ to the Maker–Breaker transversal game in which Dominator
seeks a transversal of $E$ while Staller seeks to claim an entire hyperedge of $E$. Working on
general hyperedge families allows restricting to boundary-truncated sub-hypergraphs for Staller
lower bounds (`hSimulation_pullback`, `hStalTurnWins_force`,
`not_hStalTurnWins_of_double_threat`) and decomposing into vertex-disjoint sub-hypergraphs with
finite pairing-tree certificates for Dominator upper bounds (`hStalTurnWins_of_hyperPairing`,
`hStalTurnWins_combine`, `UStrat`, `checkUStrat_sound`).

## Main declarations

- **Hypergraph transversal game predicates and graph equivalence**:
  - `Papers.«arxiv-2310.04103».hDom`, `Papers.«arxiv-2310.04103».hStal`,
    `Papers.«arxiv-2310.04103».hDomWins`, `Papers.«arxiv-2310.04103».hStalTurnWins`
  - `Papers.«arxiv-2310.04103».hNoSkip`
  - `Papers.«arxiv-2310.04103».graph_hDomWins_iff`,
    `Papers.«arxiv-2310.04103».graph_hStalTurnWins_iff`
- **Pullback, forcing, pairing, and disjoint combination**:
  - `Papers.«arxiv-2310.04103».hSimulation_pullback`
  - `Papers.«arxiv-2310.04103».hStalTurnWins_force`,
    `Papers.«arxiv-2310.04103».not_hStalTurnWins_of_double_threat`
  - `Papers.«arxiv-2310.04103».hStalTurnWins_of_hyperPairing`,
    `Papers.«arxiv-2310.04103».hStalTurnWins_combine`
- **Finite strategy-tree certificates**:
  - `Papers.«arxiv-2310.04103».UStrat`, `Papers.«arxiv-2310.04103».listFinSet`,
    `Papers.«arxiv-2310.04103».edgesFinSet`, `Papers.«arxiv-2310.04103».checkUStrat`,
    `Papers.«arxiv-2310.04103».checkUStrat_sound`

## Source correspondence

- `main.tex`, Section 2, supporting infrastructure for
  Theorem 2.10 (`\label{thm:P2}`).
-/

@[expose] public section

namespace Papers.arxiv_2310_04103

/-- Hypergraph transversal condition: `X` intersects every hyperedge `e ∈ E`. -/
def hDom {α : Type*} (E : Set (Set α)) (X : Set α) : Prop :=
  ∀ e ∈ E, (e ∩ X).Nonempty

/-- Hypergraph Staller winning condition: `Y` contains an entire hyperedge `e ∈ E`. -/
def hStal {α : Type*} (E : Set (Set α)) (Y : Set α) : Prop :=
  ∃ e ∈ E, e ⊆ Y

/-- Dominator-turn `k`-move winning predicate for the hypergraph transversal game on `E` from
played sets `(X, Y)`. -/
def hDomWins {α : Type*} (E : Set (Set α)) : ℕ → Set α → Set α → Prop
  | 0, X, _ => hDom E X
  | k + 1, X, Y => hDom E X ∨ (¬ hStal E Y ∧ ∃ d, d ∉ X ∪ Y ∧
      (hDom E (insert d X) ∨ (¬ hStal E Y ∧ (∃ s, s ∉ insert d X ∪ Y) ∧
        ∀ s, s ∉ insert d X ∪ Y → hDomWins E k (insert d X) (insert s Y))))

/-- Staller-turn `k`-move Dominator winning predicate for the hypergraph transversal game on `E`
from played sets `(X, Y)`. -/
def hStalTurnWins {α : Type*} (E : Set (Set α)) (k : ℕ) (X Y : Set α) : Prop :=
  hDom E X ∨ (¬ hStal E Y ∧ (∃ s, s ∉ X ∪ Y) ∧
    ∀ s, s ∉ X ∪ Y → hDomWins E k X (insert s Y))

lemma hDomWins_succ {α : Type*} (E : Set (Set α)) (k : ℕ) (X Y : Set α) :
    hDomWins E (k + 1) X Y ↔ hDom E X ∨
      (¬ hStal E Y ∧ ∃ d, d ∉ X ∪ Y ∧ hStalTurnWins E k (insert d X) Y) := Iff.rfl

lemma hDom_mono_set {α : Type*} {E : Set (Set α)} {X X' : Set α}
    (h : X ⊆ X') (hX : hDom E X) : hDom E X' :=
  fun e he ↦ let ⟨v, hvE, hvX⟩ := hX e he; ⟨v, hvE, h hvX⟩

lemma hStal_mono_set {α : Type*} {E : Set (Set α)} {Y Y' : Set α}
    (h : Y ⊆ Y') (hY : hStal E Y) : hStal E Y' :=
  let ⟨e, he, hsub⟩ := hY; ⟨e, he, hsub.trans h⟩

private lemma hDom_not_hStal_of_disjoint {α : Type*} {E : Set (Set α)} {X Y : Set α}
    (hXY : Disjoint X Y) (hX : hDom E X) : ¬ hStal E Y := by
  rintro ⟨e, he, hsub⟩
  obtain ⟨v, hvE, hvX⟩ := hX e he
  exact hXY.le_bot ⟨hvX, hsub hvE⟩

private lemma exists_unplayed_of_not_hDom_not_hStal {α : Type*} {E : Set (Set α)} {X Y : Set α}
    (hX : ¬ hDom E X) (hY : ¬ hStal E Y) : ∃ v : α, v ∉ X ∪ Y := by
  simp only [hDom, not_forall, Set.not_nonempty_iff_eq_empty] at hX
  obtain ⟨e, he, hempty⟩ := hX
  have hnotSub : ¬ e ⊆ Y := fun hsub ↦ hY ⟨e, he, hsub⟩
  obtain ⟨v, hvE, hvY⟩ := Set.not_subset.mp hnotSub
  exact ⟨v, fun hmem ↦ hmem.elim (fun hvX ↦ Set.notMem_empty v (hempty ▸ ⟨hvE, hvX⟩)) hvY⟩

private lemma hDomWins_succ_step {α : Type*} {E : Set (Set α)} :
    ∀ {m : ℕ} {X Y : Set α}, hDomWins E m X Y → hDomWins E (m + 1) X Y
  | 0, _, _, h => Or.inl h
  | _ + 1, _, _, Or.inl h => Or.inl h
  | _ + 1, _, _, Or.inr ⟨hY, d, hd, hnext⟩ =>
      Or.inr ⟨hY, d, hd, hnext.imp_right fun ⟨hY', hne, hall⟩ ↦
        ⟨hY', hne, fun s hs ↦ hDomWins_succ_step (hall s hs)⟩⟩

lemma hDomWins_mono_steps {α : Type*} {E : Set (Set α)} {j k : ℕ} {X Y : Set α}
    (hjk : j ≤ k) (h : hDomWins E j X Y) : hDomWins E k X Y := by
  induction hjk with
  | refl => exact h
  | step _ ih => exact hDomWins_succ_step ih

lemma hStalTurnWins_mono_steps {α : Type*} {E : Set (Set α)} {j k : ℕ} {X Y : Set α}
    (hjk : j ≤ k) (h : hStalTurnWins E j X Y) : hStalTurnWins E k X Y :=
  h.imp_right fun ⟨hY, hne, hall⟩ ↦ ⟨hY, hne, fun s hs ↦ hDomWins_mono_steps hjk (hall s hs)⟩

/-- No-Skip and set-monotonicity properties for the hypergraph transversal game on `E`. -/
lemma hNoSkip {α : Type*} (E : Set (Set α)) :
    ∀ k : ℕ, (∀ {X Y : Set α}, hStalTurnWins E k X Y → hDomWins E k X Y) ∧
      (∀ {X X' Y Y' : Set α}, X ⊆ X' → Y' ⊆ Y → hDomWins E k X Y → hDomWins E k X' Y') ∧
      (∀ {X X' Y Y' : Set α}, X ⊆ X' → Y' ⊆ Y →
        hStalTurnWins E k X Y → hStalTurnWins E k X' Y')
  | 0 =>
    ⟨fun h ↦ h.elim id fun ⟨_, ⟨s, hs⟩, hall⟩ ↦ hall s hs,
     fun hX _ h ↦ hDom_mono_set hX h,
     fun hX _ h ↦ Or.inl (hDom_mono_set hX (h.elim id fun ⟨_, ⟨s, hs⟩, hall⟩ ↦ hall s hs))⟩
  | k + 1 => by
    obtain ⟨_, ihD, ihS⟩ := hNoSkip E k
    have hSkip : ∀ {X Y : Set α}, hStalTurnWins E (k + 1) X Y → hDomWins E (k + 1) X Y := by
      rintro X Y (hX | ⟨hY, ⟨s₀, hs₀⟩, hall⟩)
      · exact Or.inl hX
      · rcases hall s₀ hs₀ with hX | ⟨_, d, hd, hnext⟩
        · exact Or.inl hX
        · exact Or.inr ⟨hY, d, fun hm ↦ hd (hm.imp_right (Set.subset_insert s₀ Y ·)),
            ihS Set.Subset.rfl (Set.subset_insert s₀ Y) hnext⟩
    have hMonoD : ∀ {X X' Y Y' : Set α}, X ⊆ X' → Y' ⊆ Y →
        hDomWins E (k + 1) X Y → hDomWins E (k + 1) X' Y' := by
      intro X X' Y Y' hXX' hYY' h
      by_cases hDX' : hDom E X'
      · exact Or.inl hDX'
      · rcases h with hDX | ⟨hSY, d, hd, hnext⟩
        · exact absurd (hDom_mono_set hXX' hDX) hDX'
        · have hSY' : ¬ hStal E Y' := fun hq ↦ hSY (hStal_mono_set hYY' hq)
          by_cases hd' : d ∈ X' ∪ Y'
          · have hdX' : d ∈ X' := hd'.resolve_right fun hdY' ↦ hd (Or.inr (hYY' hdY'))
            rcases ihS (Set.insert_subset hdX' hXX') hYY' hnext with hDX'' | ⟨_, _, hall'⟩
            · exact Or.inl hDX''
            · obtain ⟨d', hd'_u⟩ := exists_unplayed_of_not_hDom_not_hStal hDX' hSY'
              refine Or.inr ⟨hSY', d', hd'_u, ?_⟩
              by_cases hDins : hDom E (insert d' X')
              · exact Or.inl hDins
              · refine Or.inr ⟨hSY', exists_unplayed_of_not_hDom_not_hStal hDins hSY',
                  fun s hs ↦ ihD (Set.subset_insert d' X') Set.Subset.rfl
                    (hall' s fun hm ↦ hs (hm.imp_left (Set.subset_insert d' X' ·)))⟩
          · exact Or.inr ⟨hSY', d, hd', ihS (Set.insert_subset_insert hXX') hYY' hnext⟩
    have hMonoS : ∀ {X X' Y Y' : Set α}, X ⊆ X' → Y' ⊆ Y →
        hStalTurnWins E (k + 1) X Y → hStalTurnWins E (k + 1) X' Y' := by
      intro X X' Y Y' hXX' hYY' h
      by_cases hDX' : hDom E X'
      · exact Or.inl hDX'
      · rcases h with hDX | ⟨hSY, hne, hall⟩
        · exact absurd (hDom_mono_set hXX' hDX) hDX'
        · have hSY' : ¬ hStal E Y' := fun hq ↦ hSY (hStal_mono_set hYY' hq)
          refine Or.inr ⟨hSY', exists_unplayed_of_not_hDom_not_hStal hDX' hSY', fun s hs ↦ ?_⟩
          by_cases hsXY : s ∈ X ∪ Y
          · have hsY : s ∈ Y := hsXY.resolve_left fun hsX ↦ hs (Or.inl (hXX' hsX))
            exact hMonoD hXX' (Set.insert_subset hsY hYY') (hSkip (Or.inr ⟨hSY, hne, hall⟩))
          · exact hMonoD hXX' (Set.insert_subset_insert hYY') (hall s hsXY)
    exact ⟨hSkip, hMonoD, hMonoS⟩

lemma graph_hDom_iff {V : Type*} (G : SimpleGraph V) (X : Set V) :
    hDom (Set.range G.closedNeighborSet) X ↔ G.IsDominatingSet X := by
  rw [SimpleGraph.isDominatingSet_iff_not_isStallerWinningSet_compl]
  simp only [hDom, SimpleGraph.isStallerWinningSet_iff, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, Set.nonempty_iff_ne_empty]
  push Not
  refine forall_congr' fun v ↦ ⟨fun ⟨u, huN, huX⟩ hsub ↦ hsub huN huX, fun hnot ↦ ?_⟩
  obtain ⟨u, huN, huX⟩ := Set.not_subset.mp hnot
  exact ⟨u, huN, Set.notMem_compl_iff.mp huX⟩

lemma graph_hStal_iff {V : Type*} (G : SimpleGraph V) (Y : Set V) :
    hStal (Set.range G.closedNeighborSet) Y ↔ G.IsStallerWinningSet Y := by
  simp [hStal, SimpleGraph.isStallerWinningSet_iff]

/-- Equivalence between `hDomWins` on closed-neighborhood hyperedges and
`SimpleGraph.DominatorWinsIn`. -/
lemma graph_hDomWins_iff {V : Type*} (G : SimpleGraph V) :
    ∀ k X Y, hDomWins (Set.range G.closedNeighborSet) k X Y ↔ G.DominatorWinsIn k X Y
  | 0, X, _ => graph_hDom_iff G X
  | k + 1, X, Y =>
    or_congr (graph_hDom_iff G X) <| and_congr (not_congr (graph_hStal_iff G Y)) <|
      exists_congr fun d ↦ and_congr Iff.rfl <| or_congr (graph_hDom_iff G _) <|
        and_congr (not_congr (graph_hStal_iff G Y)) <| and_congr Iff.rfl <|
          forall_congr' fun s ↦ imp_congr_right fun _ ↦
            graph_hDomWins_iff G k (insert d X) (insert s Y)

/-- Equivalence between `hStalTurnWins` on closed-neighborhood hyperedges and
`SimpleGraph.StallerTurnDomWinsIn`. -/
lemma graph_hStalTurnWins_iff {V : Type*} (G : SimpleGraph V) (k : ℕ) (X Y : Set V) :
    hStalTurnWins (Set.range G.closedNeighborSet) k X Y ↔ G.StallerTurnDomWinsIn k X Y :=
  or_congr (graph_hDom_iff G X) <| and_congr (not_congr (graph_hStal_iff G Y)) <|
    and_congr Iff.rfl <| forall_congr' fun s ↦ imp_congr_right fun _ ↦
      graph_hDomWins_iff G k X (insert s Y)

/-- Pullback / simulation lemma for lower bounds: if `f : α' → α` is injective and every unhit
hyperedge of `E'` covers the residual of some unhit hyperedge of `E` via `f`, then any Dominator
winning strategy in `E` pulls back to one in `E'`. -/
theorem hSimulation_pullback {α' α : Type*} {E' : Set (Set α')} {E : Set (Set α)}
    (f : α' → α) (hf : Function.Injective f) :
    ∀ k : ℕ, (∀ {X' Y' : Set α'} {X Y : Set α}, Disjoint X' Y' → Disjoint X Y →
        (∀ u', u' ∉ X' ∪ Y' → f u' ∉ X ∪ Y) →
        (∀ e' ∈ E', Disjoint e' X' → ∃ e ∈ E, Disjoint e X ∧ e \ Y ⊆ f '' (e' \ Y')) →
        hDomWins E k X Y → hDomWins E' k X' Y') ∧
      (∀ {X' Y' : Set α'} {X Y : Set α}, Disjoint X' Y' → Disjoint X Y →
        (∀ u', u' ∉ X' ∪ Y' → f u' ∉ X ∪ Y) →
        (∀ e' ∈ E', Disjoint e' X' → ∃ e ∈ E, Disjoint e X ∧ e \ Y ⊆ f '' (e' \ Y')) →
        hStalTurnWins E k X Y → hStalTurnWins E' k X' Y') := by
  have hDom_trans : ∀ {X' : Set α'} {X : Set α},
      (∀ e' ∈ E', Disjoint e' X' → ∃ e ∈ E, Disjoint e X) → hDom E X → hDom E' X' := by
    intro X' X hEdge hDX e' he'
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hempty
    obtain ⟨e, he, hdisj⟩ := hEdge e' he' hempty
    exact hdisj.le_bot (hDX e he).some_mem
  have hStal_trans : ∀ {X' Y' : Set α'} {X Y : Set α}, Disjoint X' Y' →
      (∀ e' ∈ E', Disjoint e' X' → ∃ e ∈ E, Disjoint e X ∧ e \ Y ⊆ f '' (e' \ Y')) →
      hStal E' Y' → hStal E Y := by
    rintro X' Y' X Y hXY' hEdge ⟨e', he', hsub'⟩
    have hdisj' : Disjoint e' X' := Set.disjoint_of_subset_left hsub' hXY'.symm
    obtain ⟨e, he, _, hsub⟩ := hEdge e' he' hdisj'
    have hempty' : e' \ Y' = ∅ := Set.sdiff_eq_empty.mpr hsub'
    rw [hempty', Set.image_empty, Set.sdiff_subset_iff, Set.union_empty] at hsub
    exact ⟨e, he, hsub⟩
  have proveS : ∀ {k : ℕ},
      (∀ {X' Y' : Set α'} {X Y : Set α}, Disjoint X' Y' → Disjoint X Y →
        (∀ u', u' ∉ X' ∪ Y' → f u' ∉ X ∪ Y) →
        (∀ e' ∈ E', Disjoint e' X' → ∃ e ∈ E, Disjoint e X ∧ e \ Y ⊆ f '' (e' \ Y')) →
        hDomWins E k X Y → hDomWins E' k X' Y') →
      ∀ {X' Y' : Set α'} {X Y : Set α}, Disjoint X' Y' → Disjoint X Y →
        (∀ u', u' ∉ X' ∪ Y' → f u' ∉ X ∪ Y) →
        (∀ e' ∈ E', Disjoint e' X' → ∃ e ∈ E, Disjoint e X ∧ e \ Y ⊆ f '' (e' \ Y')) →
        hStalTurnWins E k X Y → hStalTurnWins E' k X' Y' := by
    intro k ihD X' Y' X Y hXY' hXY hUnp hEdge hS
    by_cases hDX' : hDom E' X'
    · exact Or.inl hDX'
    · rcases hS with hDX | ⟨hSY, _, hall⟩
      · exact Or.inl (hDom_trans
          (fun e' he' hd ↦ let ⟨e, he, hdE, _⟩ := hEdge e' he' hd; ⟨e, he, hdE⟩) hDX)
      · have hSY' : ¬ hStal E' Y' := mt (hStal_trans hXY' hEdge) hSY
        refine Or.inr ⟨hSY', exists_unplayed_of_not_hDom_not_hStal hDX' hSY', fun s' hs' ↦ ?_⟩
        have hfs' : f s' ∉ X ∪ Y := hUnp s' hs'
        refine ihD (Set.disjoint_insert_right.mpr ⟨fun h ↦ hs' (Or.inl h), hXY'⟩)
          (Set.disjoint_insert_right.mpr ⟨fun h ↦ hfs' (Or.inl h), hXY⟩)
          (fun u' hu' hm ↦ ?_) (fun e' he' hd' ↦ ?_) (hall (f s') hfs')
        · rcases hm with huX | heq | huY
          · exact hUnp u' (fun h ↦ hu' (h.imp_right (Set.subset_insert s' Y' ·))) (Or.inl huX)
          · exact hu' (Or.inr (Set.mem_insert_iff.mpr (Or.inl (hf heq))))
          · exact hUnp u' (fun h ↦ hu' (h.imp_right (Set.subset_insert s' Y' ·))) (Or.inr huY)
        · obtain ⟨e, he, hdE, hsub⟩ := hEdge e' he' hd'
          refine ⟨e, he, hdE, fun z hz ↦ ?_⟩
          simp only [Set.mem_sdiff, Set.mem_insert_iff, not_or] at hz
          obtain ⟨z', ⟨hz'E, hz'Y⟩, rfl⟩ := hsub ⟨hz.1, hz.2.2⟩
          exact ⟨z', ⟨hz'E, fun hm ↦ hm.elim (fun hzs ↦ hz.2.1 (congrArg f hzs)) hz'Y⟩, rfl⟩
  intro k
  induction k with
  | zero =>
    have hD0 : ∀ {X' Y' : Set α'} {X Y : Set α}, Disjoint X' Y' → Disjoint X Y →
        (∀ u', u' ∉ X' ∪ Y' → f u' ∉ X ∪ Y) →
        (∀ e' ∈ E', Disjoint e' X' → ∃ e ∈ E, Disjoint e X ∧ e \ Y ⊆ f '' (e' \ Y')) →
        hDomWins E 0 X Y → hDomWins E' 0 X' Y' :=
      fun _ _ _ hEdge h ↦ hDom_trans
        (fun e' he' hd ↦ let ⟨e, he, hdE, _⟩ := hEdge e' he' hd; ⟨e, he, hdE⟩) h
    exact ⟨hD0, proveS hD0⟩
  | succ k ih =>
    have hDk : ∀ {X' Y' : Set α'} {X Y : Set α}, Disjoint X' Y' → Disjoint X Y →
        (∀ u', u' ∉ X' ∪ Y' → f u' ∉ X ∪ Y) →
        (∀ e' ∈ E', Disjoint e' X' → ∃ e ∈ E, Disjoint e X ∧ e \ Y ⊆ f '' (e' \ Y')) →
        hDomWins E (k + 1) X Y → hDomWins E' (k + 1) X' Y' := by
      intro X' Y' X Y hXY' hXY hUnp hEdge hD
      by_cases hDX' : hDom E' X'
      · exact Or.inl hDX'
      · rcases hD with hDX | ⟨hSY, d, hd, hnext⟩
        · exact Or.inl (hDom_trans
            (fun e' he' hdis ↦ let ⟨e, he, hdE, _⟩ := hEdge e' he' hdis; ⟨e, he, hdE⟩) hDX)
        · have hSY' : ¬ hStal E' Y' := mt (hStal_trans hXY' hEdge) hSY
          have hXY_d : Disjoint (insert d X) Y :=
            Set.disjoint_insert_left.mpr ⟨fun hm ↦ hd (Or.inr hm), hXY⟩
          by_cases hex : ∃ d', d' ∉ X' ∪ Y' ∧ f d' = d
          · obtain ⟨d', hd', rfl⟩ := hex
            refine Or.inr ⟨hSY', d', hd', ih.2
              (Set.disjoint_insert_left.mpr ⟨fun hm ↦ hd' (Or.inr hm), hXY'⟩) hXY_d
              (fun u' hu' hm ↦ ?_) (fun e' he' hd_e' ↦ ?_) hnext⟩
            · rcases hm with (heq | huX) | huY
              · exact hu' (Or.inl (Set.mem_insert_iff.mpr (Or.inl (hf heq))))
              · exact hUnp u' (fun h ↦ hu' (h.imp_left (Set.subset_insert d' X' ·))) (Or.inl huX)
              · exact hUnp u' (fun h ↦ hu' (h.imp_left (Set.subset_insert d' X' ·))) (Or.inr huY)
            · have hd'_not : d' ∉ e' := fun hm ↦ Set.disjoint_left.mp hd_e' hm (Set.mem_insert _ _)
              obtain ⟨e, he, hdE, hsub⟩ := hEdge e' he'
                (Set.disjoint_of_subset_right (Set.subset_insert d' X') hd_e')
              refine ⟨e, he, Set.disjoint_insert_right.mpr ⟨fun hfd ↦ ?_, hdE⟩, hsub⟩
              obtain ⟨z', ⟨hz'E, _⟩, heq⟩ := hsub ⟨hfd, fun hm ↦ hd (Or.inr hm)⟩
              exact hd'_not (hf heq ▸ hz'E)
          · push Not at hex
            have hS' : hStalTurnWins E' k X' Y' := ih.2 hXY' hXY_d
              (fun u' hu' hm ↦ hm.elim
                (fun hm' ↦ hm'.elim (hex u' hu') fun hx ↦ hUnp u' hu' (Or.inl hx))
                (fun hy ↦ hUnp u' hu' (Or.inr hy)))
              (fun e' he' hd_e' ↦ by
                obtain ⟨e, he, hdE, hsub⟩ := hEdge e' he' hd_e'
                refine ⟨e, he, Set.disjoint_insert_right.mpr ⟨fun hde ↦ ?_, hdE⟩, hsub⟩
                obtain ⟨z', ⟨hz'E, hz'Y⟩, heq⟩ := hsub ⟨hde, fun hm ↦ hd (Or.inr hm)⟩
                exact hex z' (fun hm ↦ hm.elim (Set.disjoint_left.mp hd_e' hz'E) hz'Y) heq)
              hnext
            exact hDomWins_mono_steps (Nat.le_succ k) ((hNoSkip E' k).1 hS')
    exact ⟨hDk, proveS hDk⟩

/-- One-step Staller forcing lemma: if an unhit hyperedge `e₀ ∈ E` has residual `{s, df}` of
size `2`, then Staller playing `s` forces Dominator to reply `df`, reducing `k + 1` to `k`. -/
lemma hStalTurnWins_force {α : Type*} {E : Set (Set α)} {k : ℕ} {X Y : Set α}
    {e₀ : Set α} (he₀ : e₀ ∈ E) (hdisj : Disjoint e₀ X)
    {s df : α} (hs : s ∉ X ∪ Y) (hdf : df ∉ X ∪ Y) (hne : s ≠ df)
    (hres : e₀ \ Y = {s, df}) (hwin : hStalTurnWins E (k + 1) X Y) :
    hStalTurnWins E k (insert df X) (insert s Y) := by
  have hnotDom : ¬ hDom E X := fun hD ↦ hdisj.le_bot (hD e₀ he₀).some_mem
  rcases hwin with hDX | ⟨_, _, hall⟩
  · exact absurd hDX hnotDom
  · have hD1 := hall s hs
    rcases hD1 with hDX | ⟨_, d, hd, hnext⟩
    · exact absurd hDX hnotDom
    · by_cases heq : d = df
      · exact heq ▸ hnext
      · exfalso
        have hdf_un : df ∉ insert d X ∪ insert s Y := by
          rintro ((rfl | hx) | rfl | hy)
          · exact heq rfl
          · exact hdf (Or.inl hx)
          · exact hne rfl
          · exact hdf (Or.inr hy)
        have hdisj_d : Disjoint e₀ (insert d X) := by
          refine Set.disjoint_insert_right.mpr ⟨fun hde₀ ↦ ?_, hdisj⟩
          have hdY : d ∉ Y := fun hm ↦ hd (Or.inr (Set.mem_insert_of_mem s hm))
          have hmem : d ∈ ({s, df} : Set α) := hres ▸ ⟨hde₀, hdY⟩
          rcases hmem with rfl | rfl
          · exact hd (Or.inr (Set.mem_insert d Y))
          · exact heq rfl
        have hnotDom_d : ¬ hDom E (insert d X) := fun hD ↦ hdisj_d.le_bot (hD e₀ he₀).some_mem
        rcases hnext with hDX' | ⟨_, _, hall'⟩
        · exact hnotDom_d hDX'
        · have hD2 := hall' df hdf_un
          have hStal_win : hStal E (insert df (insert s Y)) := by
            refine ⟨e₀, he₀, fun z hz ↦ ?_⟩
            by_cases hzY : z ∈ Y
            · exact Set.mem_insert_of_mem df (Set.mem_insert_of_mem s hzY)
            · have hmem : z ∈ ({s, df} : Set α) := hres ▸ ⟨hz, hzY⟩
              rcases hmem with rfl | rfl
              · exact Set.mem_insert_of_mem df (Set.mem_insert z Y)
              · exact Set.mem_insert z _
          cases k with
          | zero => exact hnotDom_d hD2
          | succ _ => exact hD2.elim hnotDom_d fun ⟨hnoS, _⟩ ↦ hnoS hStal_win

/-- Double-threat outright-win lemma for Staller: if two unhit hyperedges `e₁, e₂ ∈ E` have
residuals `{s, u₁}` and `{s, u₂}` with `u₁ ≠ u₂`, then Staller playing `s` wins outright against
any move budget `k`. -/
lemma not_hStalTurnWins_of_double_threat {α : Type*} {E : Set (Set α)} (k : ℕ)
    {X Y : Set α} {e₁ e₂ : Set α} (he₁ : e₁ ∈ E) (he₂ : e₂ ∈ E)
    (hd₁ : Disjoint e₁ X) (hd₂ : Disjoint e₂ X)
    {s u₁ u₂ : α} (hs : s ∉ X ∪ Y) (hu₁ : u₁ ∉ X ∪ Y) (hu₂ : u₂ ∉ X ∪ Y)
    (hsu₁ : s ≠ u₁) (hsu₂ : s ≠ u₂) (hu₁₂ : u₁ ≠ u₂)
    (hr₁ : e₁ \ Y = {s, u₁}) (hr₂ : e₂ \ Y = {s, u₂}) :
    ¬ hStalTurnWins E k X Y := by
  have hnotDom : ¬ hDom E X := fun hD ↦ hd₁.le_bot (hD e₁ he₁).some_mem
  rintro (hDX | ⟨_, _, hall⟩)
  · exact hnotDom hDX
  · have hD1 := hall s hs
    cases k with
    | zero => exact hnotDom hD1
    | succ k' =>
      rcases hD1 with hDX | ⟨_, d, hd, hnext⟩
      · exact hnotDom hDX
      · have kill : ∀ {e : Set α} {u : α}, e ∈ E → Disjoint e X → u ∉ X ∪ Y → s ≠ u → d ≠ u →
            e \ Y = {s, u} → False := by
          intro e u he hde hu hsu hdu hres
          have hu_un : u ∉ insert d X ∪ insert s Y := by
            rintro ((rfl | hx) | rfl | hy)
            · exact hdu rfl
            · exact hu (Or.inl hx)
            · exact hsu rfl
            · exact hu (Or.inr hy)
          have hde' : Disjoint e (insert d X) := by
            refine Set.disjoint_insert_right.mpr ⟨fun hm ↦ ?_, hde⟩
            have hdY : d ∉ Y := fun hy ↦ hd (Or.inr (Set.mem_insert_of_mem s hy))
            rcases (hres ▸ ⟨hm, hdY⟩ : d ∈ ({s, u} : Set α)) with rfl | rfl
            · exact hd (Or.inr (Set.mem_insert d Y))
            · exact hdu rfl
          have hnotDom' : ¬ hDom E (insert d X) := fun hD ↦ hde'.le_bot (hD e he).some_mem
          rcases hnext with hDX' | ⟨_, _, hall'⟩
          · exact hnotDom' hDX'
          · have hD2 := hall' u hu_un
            have hSwin : hStal E (insert u (insert s Y)) := ⟨e, he, fun z hz ↦ by
              by_cases hzY : z ∈ Y
              · exact Set.mem_insert_of_mem u (Set.mem_insert_of_mem s hzY)
              · rcases (hres ▸ ⟨hz, hzY⟩ : z ∈ ({s, u} : Set α)) with rfl | rfl
                · exact Set.mem_insert_of_mem u (Set.mem_insert z Y)
                · exact Set.mem_insert z _⟩
            cases k' with
            | zero => exact hnotDom' hD2
            | succ _ => exact hD2.elim hnotDom' fun ⟨hnoS, _⟩ ↦ hnoS hSwin
        by_cases hdu₁ : d = u₁
        · exact kill he₂ hd₂ hu₂ hsu₂ (hdu₁ ▸ hu₁₂) hr₂
        · exact kill he₁ hd₁ hu₁ hsu₁ hdu₁ hr₁

private lemma flatMap_sublist {β γ : Type*} (f : β → List γ) {l₁ l₂ : List β}
    (h : l₁.Sublist l₂) : (l₁.flatMap f).Sublist (l₂.flatMap f) := by
  induction h with
  | slnil => exact .slnil
  | cons _ _ ih => exact ih.trans (List.sublist_append_right _ _)
  | cons_cons _ _ ih => exact (List.Sublist.refl _).append ih

private lemma nodup_pairs_props {α : Type*} {ps : List (α × α)}
    (h : (ps.flatMap fun p ↦ [p.1, p.2]).Nodup) :
    ps.Nodup ∧ (∀ p ∈ ps, p.1 ≠ p.2) ∧
      (∀ p ∈ ps, ∀ q ∈ ps, p ≠ q →
        p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) := by
  induction ps with
  | nil => simp
  | cons p₀ tl ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at h
    push Not at h
    obtain ⟨⟨hp12, hp1_tl⟩, hp2_tl, htl_nd⟩ := h
    obtain ⟨htl_nodup, htl_ne, htl_disj⟩ := ih htl_nd
    have hp₀_not_tl : p₀ ∉ tl := fun hm ↦ (hp1_tl p₀ hm).1 rfl
    refine ⟨List.nodup_cons.mpr ⟨hp₀_not_tl, htl_nodup⟩, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hp12
      · exact htl_ne p hp
    · intro p hp q hq hpq
      rcases List.mem_cons.mp hp with rfl | hp
      · rcases List.mem_cons.mp hq with heq | hq
        · exact absurd heq.symm hpq
        · exact ⟨(hp1_tl q hq).1, (hp1_tl q hq).2, (hp2_tl q hq).1, (hp2_tl q hq).2⟩
      · rcases List.mem_cons.mp hq with heq | hq
        · exact heq ▸ ⟨(hp1_tl p hp).1.symm, (hp2_tl p hp).1.symm,
            (hp1_tl p hp).2.symm, (hp2_tl p hp).2.symm⟩
        · exact htl_disj p hp q hq hpq

/-- Hypergraph pairing strategy (Hefetz et al.): if `ps` is a list of pairwise-disjoint unplayed
vertex pairs such that every hyperedge not yet hit by `X` contains both endpoints of some pair in
`ps`, then Dominator wins on Staller's turn within `ps.length` moves. -/
lemma hStalTurnWins_of_hyperPairing {α : Type*} {E : Set (Set α)} :
    ∀ (m : ℕ) (ps : List (α × α)) {X Y : Set α}, ps.length = m → Disjoint X Y →
      (ps.flatMap fun p ↦ [p.1, p.2]).Nodup →
      (∀ p ∈ ps, p.1 ∉ X ∪ Y ∧ p.2 ∉ X ∪ Y) →
      (∀ e ∈ E, (e ∩ X).Nonempty ∨ ∃ p ∈ ps, p.1 ∈ e ∧ p.2 ∈ e) →
      hStalTurnWins E m X Y := by
  classical
  intro m
  induction m with
  | zero =>
    intro ps X Y hlen _ _ _ hCov
    have hnil : ps = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    exact Or.inl fun e he ↦ (hCov e he).resolve_right (by simp)
  | succ k ih =>
    intro ps X Y hlen hXY hNodup hUnp hCov
    by_cases hDX : hDom E X
    · exact Or.inl hDX
    · obtain ⟨hp₀_nodup, hpair_ne, hpair_disj⟩ := nodup_pairs_props hNodup
      have hSY : ¬ hStal E Y := by
        rintro ⟨e, he, hsub⟩
        rcases hCov e he with ⟨x, hxE, hxX⟩ | ⟨p, hp, hp1, _⟩
        · exact hXY.le_bot ⟨hxX, hsub hxE⟩
        · exact (hUnp p hp).1 (Or.inr (hsub hp1))
      refine Or.inr ⟨hSY, exists_unplayed_of_not_hDom_not_hStal hDX hSY, fun s hs ↦ ?_⟩
      have hSY_s : ¬ hStal E (insert s Y) := by
        rintro ⟨e, he, hsub⟩
        rcases hCov e he with ⟨x, hxE, hxX⟩ | ⟨p, hp, hp1, hp2⟩
        · rcases hsub hxE with rfl | hxY
          · exact hs (Or.inl hxX)
          · exact hXY.le_bot ⟨hxX, hxY⟩
        · have h1 : p.1 = s := (hsub hp1).resolve_right fun hy ↦ (hUnp p hp).1 (Or.inr hy)
          have h2 : p.2 = s := (hsub hp2).resolve_right fun hy ↦ (hUnp p hp).2 (Or.inr hy)
          exact hpair_ne p hp (h1.trans h2.symm)
      have hex : ∃ p₀ ∈ ps, ∃ d w : α, (p₀ = (d, w) ∨ p₀ = (w, d)) ∧ d ≠ s ∧
          (∀ q ∈ ps, q ≠ p₀ → q.1 ≠ s ∧ q.2 ≠ s) := by
        by_cases hhit : ∃ p₀ ∈ ps, p₀.1 = s ∨ p₀.2 = s
        · obtain ⟨p₀, hp₀, hside⟩ := hhit
          have hall_q : ∀ q ∈ ps, q ≠ p₀ → q.1 ≠ s ∧ q.2 ≠ s := by
            intro q hq hqp
            obtain ⟨h1, h2, h3, h4⟩ := hpair_disj q hq p₀ hp₀ hqp
            rcases hside with rfl | rfl
            · exact ⟨h1, h3⟩
            · exact ⟨h2, h4⟩
          rcases hside with rfl | rfl
          · exact ⟨p₀, hp₀, p₀.2, p₀.1, Or.inr rfl, (hpair_ne p₀ hp₀).symm, hall_q⟩
          · exact ⟨p₀, hp₀, p₀.1, p₀.2, Or.inl rfl, hpair_ne p₀ hp₀, hall_q⟩
        · push Not at hhit
          cases ps with
          | nil => simp at hlen
          | cons p₀ tl =>
            have hp₀ : p₀ ∈ p₀ :: tl := List.mem_cons_self
            exact ⟨p₀, hp₀, p₀.1, p₀.2, Or.inl rfl, (hhit p₀ hp₀).1,
              fun q hq _ ↦ hhit q hq⟩
      obtain ⟨p₀, hp₀, d, _, hp₀_eq, hds, hall_q⟩ := hex
      have hd_mem : d = p₀.1 ∨ d = p₀.2 := by
        rcases hp₀_eq with h | h <;> [exact Or.inl (congrArg Prod.fst h).symm;
          exact Or.inr (congrArg Prod.snd h).symm]
      have hd_un : d ∉ X ∪ insert s Y := by
        rintro (hdX | rfl | hdY)
        · exact hd_mem.elim (fun h ↦ (hUnp p₀ hp₀).1 (Or.inl (h ▸ hdX)))
            (fun h ↦ (hUnp p₀ hp₀).2 (Or.inl (h ▸ hdX)))
        · exact hds rfl
        · exact hd_mem.elim (fun h ↦ (hUnp p₀ hp₀).1 (Or.inr (h ▸ hdY)))
            (fun h ↦ (hUnp p₀ hp₀).2 (Or.inr (h ▸ hdY)))
      let ps' := ps.erase p₀
      have hlen' : ps'.length = k := by
        rw [List.length_erase_of_mem hp₀, hlen]; omega
      have hsub_ps : ps'.Sublist ps := List.erase_sublist
      have hNodup' : (ps'.flatMap fun p ↦ [p.1, p.2]).Nodup :=
        hNodup.sublist (flatMap_sublist _ hsub_ps)
      have hnot_p₀ : ∀ q ∈ ps', q ≠ p₀ := fun q hq heq ↦
        ((List.Nodup.mem_erase_iff hp₀_nodup).mp hq).1 heq
      refine Or.inr ⟨hSY_s, d, hd_un, ih ps' hlen'
        (Set.disjoint_insert_left.mpr ⟨fun hm ↦ hd_un (Or.inr hm),
          Set.disjoint_insert_right.mpr ⟨fun hm ↦ hs (Or.inl hm), hXY⟩⟩)
        hNodup' (fun q hq ↦ ?_) (fun e he ↦ ?_)⟩
      · have hq_ps := hsub_ps.subset hq
        have hq_ne := hnot_p₀ q hq
        obtain ⟨hqs1, hqs2⟩ := hall_q q hq_ps hq_ne
        obtain ⟨hd1, hd2, hd3, hd4⟩ := hpair_disj q hq_ps p₀ hp₀ hq_ne
        have hqd1 : q.1 ≠ d := hd_mem.elim (fun h ↦ h ▸ hd1) (fun h ↦ h ▸ hd2)
        have hqd2 : q.2 ≠ d := hd_mem.elim (fun h ↦ h ▸ hd3) (fun h ↦ h ▸ hd4)
        refine ⟨?_, ?_⟩
        · rintro ((rfl | hx) | rfl | hy)
          · exact hqd1 rfl
          · exact (hUnp q hq_ps).1 (Or.inl hx)
          · exact hqs1 rfl
          · exact (hUnp q hq_ps).1 (Or.inr hy)
        · rintro ((rfl | hx) | rfl | hy)
          · exact hqd2 rfl
          · exact (hUnp q hq_ps).2 (Or.inl hx)
          · exact hqs2 rfl
          · exact (hUnp q hq_ps).2 (Or.inr hy)
      · rcases hCov e he with ⟨x, hxE, hxX⟩ | ⟨q, hq, hq1, hq2⟩
        · exact Or.inl ⟨x, hxE, Set.mem_insert_of_mem d hxX⟩
        · by_cases hqp : q = p₀
          · subst hqp
            exact Or.inl ⟨d, hd_mem.elim (fun h ↦ h ▸ hq1) (fun h ↦ h ▸ hq2),
              Set.mem_insert d X⟩
          · exact Or.inr ⟨q, (List.Nodup.mem_erase_iff hp₀_nodup).mpr ⟨hqp, hq⟩, hq1, hq2⟩

/-- Symmetric step helper for `hStalTurnWins_combine` when Staller plays in the left component. -/
private lemma hCombine_step_left {α₁ α₂ α : Type*} {E₁ : Set (Set α₁)} {E₂ : Set (Set α₂)}
    {E : Set (Set α)} {f₁ : α₁ → α} {f₂ : α₂ → α} (hf₁ : Function.Injective f₁)
    (hf₂ : Function.Injective f₂) (hDisj : Disjoint (Set.range f₁) (Set.range f₂))
    {N k₁ k₂ : ℕ} {X₁ Y₁ : Set α₁} {X₂ Y₂ : Set α₂} {X Y : Set α} {s₁ : α₁}
    (ih : ∀ m < N, ∀ {a b : ℕ} {A₁ B₁ : Set α₁} {A₂ B₂ : Set α₂} {A B : Set α},
      a + b = m → Disjoint A₁ B₁ → Disjoint A₂ B₂ → Disjoint A B →
      (∀ v, v ∉ A ∪ B → (∃ u₁, u₁ ∉ A₁ ∪ B₁ ∧ f₁ u₁ = v) ∨
        (∃ u₂, u₂ ∉ A₂ ∪ B₂ ∧ f₂ u₂ = v)) →
      (∀ u₁, u₁ ∉ A₁ ∪ B₁ → f₁ u₁ ∉ A ∪ B) →
      (∀ u₂, u₂ ∉ A₂ ∪ B₂ → f₂ u₂ ∉ A ∪ B) →
      (∀ e ∈ E, Disjoint e A →
        (∃ e₁ ∈ E₁, Disjoint e₁ A₁ ∧ f₁ '' (e₁ \ B₁) ⊆ e \ B) ∨
        (∃ e₂ ∈ E₂, Disjoint e₂ A₂ ∧ f₂ '' (e₂ \ B₂) ⊆ e \ B)) →
      hStalTurnWins E₁ a A₁ B₁ → hStalTurnWins E₂ b A₂ B₂ → hStalTurnWins E m A B)
    (hN : k₁ + k₂ = N) (hnotDX : ¬ hDom E X)
    (hXY₁ : Disjoint X₁ Y₁) (hXY₂ : Disjoint X₂ Y₂) (hXY : Disjoint X Y)
    (hPart : ∀ v, v ∉ X ∪ Y → (∃ u₁, u₁ ∉ X₁ ∪ Y₁ ∧ f₁ u₁ = v) ∨
      (∃ u₂, u₂ ∉ X₂ ∪ Y₂ ∧ f₂ u₂ = v))
    (hUnp₁ : ∀ u₁, u₁ ∉ X₁ ∪ Y₁ → f₁ u₁ ∉ X ∪ Y)
    (hUnp₂ : ∀ u₂, u₂ ∉ X₂ ∪ Y₂ → f₂ u₂ ∉ X ∪ Y)
    (hCov : ∀ e ∈ E, Disjoint e X →
      (∃ e₁ ∈ E₁, Disjoint e₁ X₁ ∧ f₁ '' (e₁ \ Y₁) ⊆ e \ Y) ∨
      (∃ e₂ ∈ E₂, Disjoint e₂ X₂ ∧ f₂ '' (e₂ \ Y₂) ⊆ e \ Y))
    (hs₁ : s₁ ∉ X₁ ∪ Y₁) (hW₁ : hStalTurnWins E₁ k₁ X₁ Y₁) (hW₂ : hStalTurnWins E₂ k₂ X₂ Y₂) :
    hDomWins E N X (insert (f₁ s₁) Y) := by
  have hfs₁ : f₁ s₁ ∉ X ∪ Y := hUnp₁ s₁ hs₁
  have hXY_s : Disjoint X (insert (f₁ s₁) Y) :=
    Set.disjoint_insert_right.mpr ⟨fun hm ↦ hfs₁ (Or.inl hm), hXY⟩
  have hXY₁_s : Disjoint X₁ (insert s₁ Y₁) :=
    Set.disjoint_insert_right.mpr ⟨fun hm ↦ hs₁ (Or.inl hm), hXY₁⟩
  have hnoS₂ : ¬ hStal E₂ Y₂ :=
    hW₂.elim (hDom_not_hStal_of_disjoint hXY₂) And.left
  have hCov_s : ∀ e ∈ E, Disjoint e X →
      (∃ e₁ ∈ E₁, Disjoint e₁ X₁ ∧ f₁ '' (e₁ \ insert s₁ Y₁) ⊆ e \ insert (f₁ s₁) Y) ∨
      (∃ e₂ ∈ E₂, Disjoint e₂ X₂ ∧ f₂ '' (e₂ \ Y₂) ⊆ e \ insert (f₁ s₁) Y) := by
    intro e he hdE
    rcases hCov e he hdE with ⟨e₁, he₁, hd₁, hsub₁⟩ | ⟨e₂, he₂, hd₂, hsub₂⟩
    · refine Or.inl ⟨e₁, he₁, hd₁, ?_⟩
      rintro z ⟨u₁, ⟨hu₁E, hu₁Y⟩, rfl⟩
      simp only [Set.mem_insert_iff, not_or] at hu₁Y
      have hz := hsub₁ ⟨u₁, ⟨hu₁E, hu₁Y.2⟩, rfl⟩
      exact ⟨hz.1, fun hm ↦ hm.elim (fun heq ↦ hu₁Y.1 (hf₁ heq)) hz.2⟩
    · refine Or.inr ⟨e₂, he₂, hd₂, ?_⟩
      rintro z ⟨u₂, hu₂, rfl⟩
      have hz := hsub₂ ⟨u₂, hu₂, rfl⟩
      refine ⟨hz.1, fun hm ↦ hm.elim (fun heq ↦ ?_) hz.2⟩
      exact Set.disjoint_left.mp hDisj ⟨s₁, rfl⟩ ⟨u₂, heq⟩
  have checknoS : ¬ hStal E₁ (insert s₁ Y₁) → ¬ hStal E (insert (f₁ s₁) Y) := by
    intro hnoS₁ ⟨e, he, hsub⟩
    have hdE : Disjoint e X := Set.disjoint_of_subset_left hsub hXY_s.symm
    have hemp : e \ insert (f₁ s₁) Y = ∅ := Set.sdiff_eq_empty.mpr hsub
    rcases hCov_s e he hdE with ⟨e₁, he₁, _, hsub₁⟩ | ⟨e₂, he₂, _, hsub₂⟩
    · rw [hemp, Set.subset_empty_iff, Set.image_eq_empty, Set.sdiff_eq_empty] at hsub₁
      exact hnoS₁ ⟨e₁, he₁, hsub₁⟩
    · rw [hemp, Set.subset_empty_iff, Set.image_eq_empty, Set.sdiff_eq_empty] at hsub₂
      exact hnoS₂ ⟨e₂, he₂, hsub₂⟩
  by_cases hDX₁ : hDom E₁ X₁
  · have hnotDX₂ : ¬ hDom E₂ X₂ := by
      intro hDX₂; apply hnotDX; intro e he
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hemp
      rcases hCov e he hemp with ⟨e₁, he₁, hd₁, _⟩ | ⟨e₂, he₂, hd₂, _⟩
      · exact hd₁.le_bot (hDX₁ e₁ he₁).some_mem
      · exact hd₂.le_bot (hDX₂ e₂ he₂).some_mem
    have hD₂ := (hNoSkip E₂ k₂).1 hW₂
    cases k₂ with
    | zero => exact absurd hD₂ hnotDX₂
    | succ k₂' =>
      rcases hD₂ with hx₂ | ⟨_, d₂, hd₂, hnext₂⟩
      · exact absurd hx₂ hnotDX₂
      · have hSY_s := checknoS (hDom_not_hStal_of_disjoint hXY₁_s hDX₁)
        have hfd₂_ne_s : f₂ d₂ ≠ f₁ s₁ := fun heq ↦
          Set.disjoint_left.mp hDisj ⟨s₁, rfl⟩ ⟨d₂, heq⟩
        have hfd₂_un : f₂ d₂ ∉ X ∪ insert (f₁ s₁) Y := by
          rintro (hx | heq | hy)
          · exact hUnp₂ d₂ hd₂ (Or.inl hx)
          · exact hfd₂_ne_s heq
          · exact hUnp₂ d₂ hd₂ (Or.inr hy)
        rw [show N = (k₁ + k₂') + 1 by omega]
        refine Or.inr ⟨hSY_s, f₂ d₂, hfd₂_un, ih (k₁ + k₂') (by omega) rfl hXY₁_s
          (Set.disjoint_insert_left.mpr ⟨fun hm ↦ hd₂ (Or.inr hm), hXY₂⟩)
          (Set.disjoint_insert_left.mpr ⟨fun hm ↦ hfd₂_un (Or.inr hm), hXY_s⟩)
          (fun v hv ↦ ?_) (fun u₁ hu₁ hm ↦ ?_) (fun u₂ hu₂ hm ↦ ?_)
          (fun e he hdE ↦ ?_) (Or.inl hDX₁) hnext₂⟩
        · have hv_old : v ∉ X ∪ Y := fun hm ↦ hv (hm.imp (Set.mem_insert_of_mem _)
            (Set.mem_insert_of_mem _))
          rcases hPart v hv_old with ⟨u₁, hu₁, rfl⟩ | ⟨u₂, hu₂, rfl⟩
          · exact Or.inl ⟨u₁, fun hm ↦ hm.elim (fun hx ↦ hu₁ (Or.inl hx))
              (fun hy ↦ hy.elim (fun heq ↦ hv (Or.inr (Set.mem_insert_iff.mpr
                (Or.inl (congrArg f₁ heq))))) (fun hy' ↦ hu₁ (Or.inr hy'))), rfl⟩
          · exact Or.inr ⟨u₂, fun hm ↦ hm.elim (fun hx ↦ hx.elim
              (fun heq ↦ hv (Or.inl (Set.mem_insert_iff.mpr (Or.inl (congrArg f₂ heq)))))
              (fun hx' ↦ hu₂ (Or.inl hx'))) (fun hy ↦ hu₂ (Or.inr hy)), rfl⟩
        · rcases hm with (heq | hx) | heq | hy
          · exact Set.disjoint_left.mp hDisj ⟨u₁, rfl⟩ ⟨d₂, heq.symm⟩
          · exact hUnp₁ u₁ (fun h ↦ hu₁ (h.imp_right (Set.mem_insert_of_mem _))) (Or.inl hx)
          · exact hu₁ (Or.inr (Set.mem_insert_iff.mpr (Or.inl (hf₁ heq))))
          · exact hUnp₁ u₁ (fun h ↦ hu₁ (h.imp_right (Set.mem_insert_of_mem _))) (Or.inr hy)
        · rcases hm with (heq | hx) | heq | hy
          · exact hu₂ (Or.inl (Set.mem_insert_iff.mpr (Or.inl (hf₂ heq))))
          · exact hUnp₂ u₂ (fun h ↦ hu₂ (h.imp_left (Set.mem_insert_of_mem _))) (Or.inl hx)
          · exact Set.disjoint_left.mp hDisj ⟨s₁, rfl⟩ ⟨u₂, heq⟩
          · exact hUnp₂ u₂ (fun h ↦ hu₂ (h.imp_left (Set.mem_insert_of_mem _))) (Or.inr hy)
        · have hdE_old := Set.disjoint_of_subset_right (Set.subset_insert _ _) hdE
          have hnot_e : f₂ d₂ ∉ e := fun hm ↦ Set.disjoint_left.mp hdE hm (Set.mem_insert _ _)
          rcases hCov_s e he hdE_old with ⟨e₁, he₁, hd₁, hsub₁⟩ | ⟨e₂, he₂, hd₂_e, hsub₂⟩
          · exact Or.inl ⟨e₁, he₁, hd₁, hsub₁⟩
          · refine Or.inr ⟨e₂, he₂, Set.disjoint_insert_right.mpr ⟨fun hm ↦ ?_, hd₂_e⟩, hsub₂⟩
            exact hnot_e (hsub₂ ⟨d₂, ⟨hm, fun hy ↦ hd₂ (Or.inr hy)⟩, rfl⟩).1
  · rcases hW₁ with hx₁ | ⟨_, _, hall₁⟩
    · exact absurd hx₁ hDX₁
    · have hD₁ := hall₁ s₁ hs₁
      cases k₁ with
      | zero => exact absurd hD₁ hDX₁
      | succ k₁' =>
        rcases hD₁ with hx₁ | ⟨hnoS₁, d₁, hd₁, hnext₁⟩
        · exact absurd hx₁ hDX₁
        · have hSY_s := checknoS hnoS₁
          have hfd₁_un : f₁ d₁ ∉ X ∪ insert (f₁ s₁) Y := by
            rintro (hx | heq | hy)
            · exact hUnp₁ d₁ (fun hm ↦ hd₁ (hm.imp_right (Set.mem_insert_of_mem _))) (Or.inl hx)
            · exact hd₁ (Or.inr (Set.mem_insert_iff.mpr (Or.inl (hf₁ heq))))
            · exact hUnp₁ d₁ (fun hm ↦ hd₁ (hm.imp_right (Set.mem_insert_of_mem _))) (Or.inr hy)
          rw [show N = (k₁' + k₂) + 1 by omega]
          refine Or.inr ⟨hSY_s, f₁ d₁, hfd₁_un, ih (k₁' + k₂) (by omega) rfl
            (Set.disjoint_insert_left.mpr ⟨fun hm ↦ hd₁ (Or.inr hm), hXY₁_s⟩) hXY₂
            (Set.disjoint_insert_left.mpr ⟨fun hm ↦ hfd₁_un (Or.inr hm), hXY_s⟩)
            (fun v hv ↦ ?_) (fun u₁ hu₁ hm ↦ ?_) (fun u₂ hu₂ hm ↦ ?_)
            (fun e he hdE ↦ ?_) hnext₁ hW₂⟩
          · have hv_old : v ∉ X ∪ Y := fun hm ↦ hv (hm.imp (Set.mem_insert_of_mem _)
              (Set.mem_insert_of_mem _))
            rcases hPart v hv_old with ⟨u₁, hu₁, rfl⟩ | ⟨u₂, hu₂, rfl⟩
            · exact Or.inl ⟨u₁, fun hm ↦ hm.elim (fun hx ↦ hx.elim
                (fun heq ↦ hv (Or.inl (Set.mem_insert_iff.mpr (Or.inl (congrArg f₁ heq)))))
                (fun hx' ↦ hu₁ (Or.inl hx')))
                (fun hy ↦ hy.elim (fun heq ↦ hv (Or.inr (Set.mem_insert_iff.mpr
                  (Or.inl (congrArg f₁ heq))))) (fun hy' ↦ hu₁ (Or.inr hy'))), rfl⟩
            · exact Or.inr ⟨u₂, hu₂, rfl⟩
          · rcases hm with (heq | hx) | heq | hy
            · exact hu₁ (Or.inl (Set.mem_insert_iff.mpr (Or.inl (hf₁ heq))))
            · exact hUnp₁ u₁ (fun h ↦ hu₁ (h.imp (Set.mem_insert_of_mem _)
                (Set.mem_insert_of_mem _))) (Or.inl hx)
            · exact hu₁ (Or.inr (Set.mem_insert_iff.mpr (Or.inl (hf₁ heq))))
            · exact hUnp₁ u₁ (fun h ↦ hu₁ (h.imp (Set.mem_insert_of_mem _)
                (Set.mem_insert_of_mem _))) (Or.inr hy)
          · rcases hm with (heq | hx) | heq | hy
            · exact Set.disjoint_left.mp hDisj ⟨d₁, rfl⟩ ⟨u₂, heq⟩
            · exact hUnp₂ u₂ hu₂ (Or.inl hx)
            · exact Set.disjoint_left.mp hDisj ⟨s₁, rfl⟩ ⟨u₂, heq⟩
            · exact hUnp₂ u₂ hu₂ (Or.inr hy)
          · have hdE_old := Set.disjoint_of_subset_right (Set.subset_insert _ _) hdE
            have hnot_e : f₁ d₁ ∉ e := fun hm ↦ Set.disjoint_left.mp hdE hm (Set.mem_insert _ _)
            rcases hCov_s e he hdE_old with ⟨e₁, he₁, hd₁_e, hsub₁⟩ | ⟨e₂, he₂, hd₂_e, hsub₂⟩
            · refine Or.inl ⟨e₁, he₁, Set.disjoint_insert_right.mpr ⟨fun hm ↦ ?_, hd₁_e⟩, hsub₁⟩
              exact hnot_e (hsub₁ ⟨d₁, ⟨hm, fun hy ↦ hd₁ (Or.inr hy)⟩, rfl⟩).1
            · exact Or.inr ⟨e₂, he₂, hd₂_e, hsub₂⟩

/-- Disjoint-range hypergraph S-turn combination theorem: combines winning Staller-turn strategies
on two vertex-disjoint sub-hypergraphs into a `k₁ + k₂`-move strategy on `E`. -/
theorem hStalTurnWins_combine {α₁ α₂ α : Type*} {E₁ : Set (Set α₁)} {E₂ : Set (Set α₂)}
    {E : Set (Set α)} (f₁ : α₁ → α) (f₂ : α₂ → α)
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (hDisj : Disjoint (Set.range f₁) (Set.range f₂)) (N : ℕ) :
    ∀ {k₁ k₂ : ℕ} {X₁ Y₁ : Set α₁} {X₂ Y₂ : Set α₂} {X Y : Set α},
      k₁ + k₂ = N → Disjoint X₁ Y₁ → Disjoint X₂ Y₂ → Disjoint X Y →
      (∀ v, v ∉ X ∪ Y → (∃ u₁, u₁ ∉ X₁ ∪ Y₁ ∧ f₁ u₁ = v) ∨
        (∃ u₂, u₂ ∉ X₂ ∪ Y₂ ∧ f₂ u₂ = v)) →
      (∀ u₁, u₁ ∉ X₁ ∪ Y₁ → f₁ u₁ ∉ X ∪ Y) →
      (∀ u₂, u₂ ∉ X₂ ∪ Y₂ → f₂ u₂ ∉ X ∪ Y) →
      (∀ e ∈ E, Disjoint e X →
        (∃ e₁ ∈ E₁, Disjoint e₁ X₁ ∧ f₁ '' (e₁ \ Y₁) ⊆ e \ Y) ∨
        (∃ e₂ ∈ E₂, Disjoint e₂ X₂ ∧ f₂ '' (e₂ \ Y₂) ⊆ e \ Y)) →
      hStalTurnWins E₁ k₁ X₁ Y₁ → hStalTurnWins E₂ k₂ X₂ Y₂ → hStalTurnWins E N X Y := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro k₁ k₂ X₁ Y₁ X₂ Y₂ X Y hN hXY₁ hXY₂ hXY hPart hUnp₁ hUnp₂ hCov hW₁ hW₂
    by_cases hDX : hDom E X
    · exact Or.inl hDX
    · have hnoS₁ : ¬ hStal E₁ Y₁ := hW₁.elim (hDom_not_hStal_of_disjoint hXY₁) And.left
      have hnoS₂ : ¬ hStal E₂ Y₂ := hW₂.elim (hDom_not_hStal_of_disjoint hXY₂) And.left
      have hSY : ¬ hStal E Y := by
        rintro ⟨e, he, hsub⟩
        have hdE : Disjoint e X := Set.disjoint_of_subset_left hsub hXY.symm
        have hemp : e \ Y = ∅ := Set.sdiff_eq_empty.mpr hsub
        rcases hCov e he hdE with ⟨e₁, he₁, _, hsub₁⟩ | ⟨e₂, he₂, _, hsub₂⟩
        · rw [hemp, Set.subset_empty_iff, Set.image_eq_empty, Set.sdiff_eq_empty] at hsub₁
          exact hnoS₁ ⟨e₁, he₁, hsub₁⟩
        · rw [hemp, Set.subset_empty_iff, Set.image_eq_empty, Set.sdiff_eq_empty] at hsub₂
          exact hnoS₂ ⟨e₂, he₂, hsub₂⟩
      refine Or.inr ⟨hSY, exists_unplayed_of_not_hDom_not_hStal hDX hSY, fun s hs ↦ ?_⟩
      rcases hPart s hs with ⟨s₁, hs₁, rfl⟩ | ⟨s₂, hs₂, rfl⟩
      · exact hCombine_step_left hf₁ hf₂ hDisj ih hN hDX hXY₁ hXY₂ hXY hPart hUnp₁ hUnp₂ hCov
          hs₁ hW₁ hW₂
      · exact hCombine_step_left hf₂ hf₁ hDisj.symm
          (fun m hm {a b} {A₂ B₂ A₁ B₁ A B} hab hd₂ hd₁ hdAB hp hu₂ hu₁ hc hw₂ hw₁ ↦
            ih m hm (by omega : b + a = m) hd₁ hd₂ hdAB
              (fun v hv ↦ (hp v hv).symm) hu₁ hu₂
              (fun e he hde ↦ (hc e he hde).symm) hw₁ hw₂)
          (by omega : k₂ + k₁ = N) hDX hXY₂ hXY₁ hXY
          (fun v hv ↦ (hPart v hv).symm) hUnp₂ hUnp₁
          (fun e he hde ↦ (hCov e he hde).symm) hs₂ hW₂ hW₁

/-- Finite strategy-tree representation for Dominator upper bounds on `Fin nv`, terminating in
explicit hypergraph pairings. -/
inductive UStrat : Type where
  | pair (ps : List (ℕ × ℕ))
  | wait (bs : List (ℕ × UStrat))
  | dMove (d : ℕ) (next : UStrat)

/-- Set of vertices in `Fin nv` whose underlying natural-number indices appear in `L`. -/
def listFinSet (nv : ℕ) (L : List ℕ) : Set (Fin nv) :=
  {u : Fin nv | u.val ∈ L}

/-- Hyperedge family on `Fin nv` represented by a list of index lists. -/
def edgesFinSet (nv : ℕ) (edges : List (List ℕ)) : Set (Set (Fin nv)) :=
  {e | ∃ l ∈ edges, e = listFinSet nv l}

/-- Structural duplicate-freeness test on natural-number lists for fast kernel `decide`. -/
def nodupNat : List ℕ → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupNat xs

private lemma nodup_of_nodupNat : ∀ {l : List ℕ}, nodupNat l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupNat, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, nodup_of_nodupNat h.2⟩

/-- Boolean checker verifying that `ps` is a pairwise-disjoint unplayed hypergraph pairing
covering every unhit hyperedge in `edges`. -/
def checkPairBool (nv : ℕ) (edges : List (List ℕ)) (ps : List (ℕ × ℕ))
    (XL YL : List ℕ) : Bool :=
  nodupNat (ps.flatMap fun p ↦ [p.1, p.2]) &&
    ps.all (fun p ↦ decide (p.1 < nv ∧ p.2 < nv) &&
      !XL.contains p.1 && !YL.contains p.1 && !XL.contains p.2 && !YL.contains p.2) &&
    edges.all (fun e ↦ e.any (fun v ↦ decide (v < nv) && XL.contains v) ||
      ps.any (fun p ↦ e.contains p.1 && e.contains p.2))

/-- Boolean checker verifying that Staller has not claimed any hyperedge in `edges`. -/
def checkNoStalBool (nv : ℕ) (edges : List (List ℕ)) (YL : List ℕ) : Bool :=
  edges.all fun e ↦ (List.range nv).any fun v ↦ e.contains v && !YL.contains v

/-- Single Staller-turn step of `checkUStrat` parameterized by the Dominator-turn checker. -/
def checkSBody (nv : ℕ) (edges : List (List ℕ)) (k : ℕ)
    (chkD : UStrat → List ℕ → List ℕ → Bool) :
    UStrat → List ℕ → List ℕ → Bool
  | .pair ps, XL, YL => decide (ps.length ≤ k) && checkPairBool nv edges ps XL YL
  | .wait bs, XL, YL =>
      checkNoStalBool nv edges YL &&
      (List.range nv).all (fun s ↦ XL.contains s || YL.contains s ||
        (bs.map Prod.fst).contains s) &&
      bs.all (fun b ↦ decide (b.1 < nv) && !XL.contains b.1 && !YL.contains b.1 &&
        chkD b.2 XL (b.1 :: YL))
  | _, _, _ => false

/-- Single Dominator-turn step of `checkUStrat` parameterized by the Staller-turn checker. -/
def checkDBody (nv : ℕ) (edges : List (List ℕ))
    (chkS : UStrat → List ℕ → List ℕ → Bool) :
    UStrat → List ℕ → List ℕ → Bool
  | .dMove d next, XL, YL =>
      decide (d < nv) && !XL.contains d && !YL.contains d &&
      checkNoStalBool nv edges YL &&
      chkS next (d :: XL) YL
  | _, _, _ => false

/-- Structurally recursive Staller-turn certificate checker indexed by remaining move budget `k`. -/
def checkUStratS (nv : ℕ) (edges : List (List ℕ)) :
    ℕ → UStrat → List ℕ → List ℕ → Bool
  | 0 => checkSBody nv edges 0 (fun _ _ _ ↦ false)
  | k + 1 => checkSBody nv edges (k + 1) (checkDBody nv edges (checkUStratS nv edges k))

/-- Decidable certificate checker for `UStrat` strategy trees on `Fin nv`. -/
def checkUStrat (nv : ℕ) (edges : List (List ℕ)) (st : UStrat) (isDom : Bool) (k : ℕ)
    (XL YL : List ℕ) : Bool :=
  if isDom then
    match k with
    | 0 => false
    | k' + 1 => checkDBody nv edges (checkUStratS nv edges k') st XL YL
  else checkUStratS nv edges k st XL YL

/-- Membership in `listFinSet nv L` reduces to membership of the underlying index in `L`. -/
@[simp] lemma mem_listFinSet {nv : ℕ} {L : List ℕ} {u : Fin nv} :
    u ∈ listFinSet nv L ↔ u.val ∈ L :=
  Iff.rfl

/-- The empty index list represents the empty vertex set in `Fin nv`. -/
@[simp] lemma listFinSet_nil (nv : ℕ) : listFinSet nv [] = ∅ := by
  ext; simp

/-- Consing a valid index `d < nv` onto `L` inserts `⟨d, hd⟩` into `listFinSet nv L`. -/
lemma listFinSet_cons {nv : ℕ} {d : ℕ} (hd : d < nv) (L : List ℕ) :
    listFinSet nv (d :: L) = insert ⟨d, hd⟩ (listFinSet nv L) := by
  ext u; simp [Fin.ext_iff]

private lemma not_hStal_of_checkNoStalBool {nv : ℕ} {edges : List (List ℕ)} {YL : List ℕ}
    (h : checkNoStalBool nv edges YL = true) :
    ¬ hStal (edgesFinSet nv edges) (listFinSet nv YL) := by
  simp only [checkNoStalBool, List.all_eq_true, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq,
    decide_eq_false_iff_not] at h
  rintro ⟨_, ⟨l, hl, rfl⟩, hsub⟩
  obtain ⟨v, hvnv, hvl, hvY⟩ := h l hl
  exact hvY (hsub (show (⟨v, hvnv⟩ : Fin nv) ∈ listFinSet nv l from hvl))

private lemma checkDBody_sound {nv : ℕ} {edges : List (List ℕ)} {k : ℕ}
    {chkS : UStrat → List ℕ → List ℕ → Bool}
    (ihS : ∀ st XL YL, Disjoint (listFinSet nv XL) (listFinSet nv YL) →
      chkS st XL YL = true →
      hStalTurnWins (edgesFinSet nv edges) k (listFinSet nv XL) (listFinSet nv YL)) :
    ∀ st XL YL, Disjoint (listFinSet nv XL) (listFinSet nv YL) →
      checkDBody nv edges chkS st XL YL = true →
      hDomWins (edgesFinSet nv edges) (k + 1) (listFinSet nv XL) (listFinSet nv YL)
  | .pair _, _, _, _, hchk => by simp [checkDBody] at hchk
  | .wait _, _, _, _, hchk => by simp [checkDBody] at hchk
  | .dMove d next, XL, YL, hXY, hchk => by
    simp only [checkDBody, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_true_eq, decide_eq_false_iff_not] at hchk
    obtain ⟨⟨⟨⟨hd_lt, hdX⟩, hdY⟩, hnoS_b⟩, hnext_b⟩ := hchk
    have hnoS := not_hStal_of_checkNoStalBool hnoS_b
    let dFin : Fin nv := ⟨d, hd_lt⟩
    have hd_un : dFin ∉ listFinSet nv XL ∪ listFinSet nv YL :=
      fun hm ↦ hm.elim hdX hdY
    have hdisj_d : Disjoint (listFinSet nv (d :: XL)) (listFinSet nv YL) := by
      rw [listFinSet_cons hd_lt]
      exact Set.disjoint_insert_left.mpr ⟨hdY, hXY⟩
    have hS := ihS next (d :: XL) YL hdisj_d hnext_b
    rw [listFinSet_cons hd_lt] at hS
    exact Or.inr ⟨hnoS, dFin, hd_un, hS⟩

private lemma checkSBody_sound {nv : ℕ} {edges : List (List ℕ)} {k : ℕ}
    {chkD : UStrat → List ℕ → List ℕ → Bool}
    (ihD : ∀ st XL YL, Disjoint (listFinSet nv XL) (listFinSet nv YL) →
      chkD st XL YL = true →
      hDomWins (edgesFinSet nv edges) k (listFinSet nv XL) (listFinSet nv YL)) :
    ∀ st XL YL, Disjoint (listFinSet nv XL) (listFinSet nv YL) →
      checkSBody nv edges k chkD st XL YL = true →
      hStalTurnWins (edgesFinSet nv edges) k (listFinSet nv XL) (listFinSet nv YL)
  | .dMove _ _, _, _, _, hchk => by simp [checkSBody] at hchk
  | .pair ps, XL, YL, hXY, hchk => by
    simp only [checkSBody, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hlen, hpair⟩ := hchk
    simp only [checkPairBool, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq,
      decide_eq_false_iff_not] at hpair
    obtain ⟨⟨hNodup_b, hps_valid⟩, hedge_cov⟩ := hpair
    have hNodup_nat := nodup_of_nodupNat hNodup_b
    let toFinPair : {p : ℕ × ℕ // p ∈ ps} → Fin nv × Fin nv := fun ⟨p, hp⟩ ↦
      let hb := (hps_valid p hp).1.1.1.1
      (⟨p.1, hb.1⟩, ⟨p.2, hb.2⟩)
    let psFin : List (Fin nv × Fin nv) := ps.attach.map toFinPair
    have hmap_val : (psFin.flatMap fun p ↦ [p.1, p.2]).map Fin.val =
        ps.flatMap (fun p ↦ [p.1, p.2]) := by
      have hatt := congrArg (List.flatMap fun p : ℕ × ℕ ↦ [p.1, p.2])
        (List.attach_map_subtype_val ps)
      simpa [psFin, toFinPair, List.flatMap_map, List.map_flatMap] using hatt
    have hNodupFin : (psFin.flatMap fun p ↦ [p.1, p.2]).Nodup :=
      List.Nodup.of_map Fin.val (hmap_val ▸ hNodup_nat)
    have hSt := hStalTurnWins_of_hyperPairing (E := edgesFinSet nv edges) psFin.length psFin
      rfl hXY hNodupFin (fun q hq ↦ ?_) (fun e he ↦ ?_)
    · exact hStalTurnWins_mono_steps (by simpa [psFin] using hlen) hSt
    · obtain ⟨⟨p, hp⟩, _, rfl⟩ := List.mem_map.mp hq
      have hv := hps_valid p hp
      exact ⟨fun hm ↦ hm.elim hv.1.1.1.2 hv.1.1.2, fun hm ↦ hm.elim hv.1.2 hv.2⟩
    · obtain ⟨l, hl, rfl⟩ := he
      rcases hedge_cov l hl with ⟨v, hvl, hvnv, hvX⟩ | ⟨p, hp, hp1, hp2⟩
      · exact Or.inl ⟨⟨v, hvnv⟩, hvl, hvX⟩
      · exact Or.inr ⟨toFinPair ⟨p, hp⟩,
          List.mem_map.mpr ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩, hp1, hp2⟩
  | .wait bs, XL, YL, hXY, hchk => by
    by_cases hDX : hDom (edgesFinSet nv edges) (listFinSet nv XL)
    · exact Or.inl hDX
    · simp only [checkSBody, Bool.and_eq_true, List.all_eq_true,
        List.mem_range, Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_true_eq, decide_eq_false_iff_not] at hchk
      obtain ⟨⟨hnoS_b, hcov_s⟩, hbs_ok⟩ := hchk
      have hnoS := not_hStal_of_checkNoStalBool hnoS_b
      refine Or.inr ⟨hnoS, exists_unplayed_of_not_hDom_not_hStal hDX hnoS, fun s hs ↦ ?_⟩
      have hsX : s.val ∉ XL := fun hm ↦ hs (Or.inl hm)
      have hsY : s.val ∉ YL := fun hm ↦ hs (Or.inr hm)
      have hmem_fst : s.val ∈ bs.map Prod.fst :=
        ((hcov_s s.val s.isLt).resolve_left (not_or.mpr ⟨hsX, hsY⟩))
      obtain ⟨b, hb_mem, hb_eq⟩ := List.mem_map.mp hmem_fst
      have hb_ok := hbs_ok b hb_mem
      have hdisj_b : Disjoint (listFinSet nv XL) (listFinSet nv (b.1 :: YL)) := by
        rw [listFinSet_cons hb_ok.1.1.1]
        exact Set.disjoint_insert_right.mpr ⟨hb_ok.1.1.2, hXY⟩
      have hD := ihD b.2 XL (b.1 :: YL) hdisj_b hb_ok.2
      rw [listFinSet_cons hb_ok.1.1.1] at hD
      have hs_eq : (⟨b.1, hb_ok.1.1.1⟩ : Fin nv) = s := Fin.ext hb_eq
      exact hs_eq ▸ hD

private lemma checkUStratS_sound {nv : ℕ} {edges : List (List ℕ)} :
    ∀ (k : ℕ) (st : UStrat) (XL YL : List ℕ),
      Disjoint (listFinSet nv XL) (listFinSet nv YL) →
      checkUStratS nv edges k st XL YL = true →
      hStalTurnWins (edgesFinSet nv edges) k (listFinSet nv XL) (listFinSet nv YL)
  | 0 => checkSBody_sound fun _ _ _ _ h ↦ Bool.noConfusion h
  | k + 1 => checkSBody_sound (checkDBody_sound (checkUStratS_sound k))

/-- Soundness of `checkUStrat`: a verified `UStrat` certificate yields a winning Dominator
strategy (`hDomWins` when `isDom = true`, `hStalTurnWins` when `isDom = false`) within `k` moves. -/
theorem checkUStrat_sound {nv : ℕ} {edges : List (List ℕ)}
    (st : UStrat) (isDom : Bool) (k : ℕ) (XL YL : List ℕ)
    (hXY : Disjoint (listFinSet nv XL) (listFinSet nv YL))
    (hchk : checkUStrat nv edges st isDom k XL YL = true) :
    (if isDom then hDomWins (edgesFinSet nv edges) k (listFinSet nv XL) (listFinSet nv YL)
     else hStalTurnWins (edgesFinSet nv edges) k (listFinSet nv XL) (listFinSet nv YL)) := by
  cases isDom with
  | false => exact checkUStratS_sound k st XL YL hXY hchk
  | true =>
    cases k with
    | zero => simp [checkUStrat] at hchk
    | succ k' => exact checkDBody_sound (checkUStratS_sound k') st XL YL hXY hchk

end Papers.arxiv_2310_04103
