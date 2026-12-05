module

/- Source paper attribution (adapted work):
Authors: António Girão, Kevin Hendrey, Freddie Illingworth, Florian Lehner, Lukas Michel,
Michael Savery, Raphael Steiner.
Title: Chromatic number is not tournament-local.
Source: arXiv:2305.15585v2 (arXiv20231204.tex), https://arxiv.org/abs/2305.15585v2,
DOI https://doi.org/10.1016/j.jctb.2024.04.005.
Copyright © 2023–2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode;
see Section 5 for disclaimer of warranties).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: no endorsement by the authors or licensor is implied. -/

public import PaperLib.Combinatorics.Digraph.TournamentDomination
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

/-!
# Tournament-Local Graph Degeneracy: Hypercube Forest Neighborhoods and Two-Vertex Forcing

This module formalizes the degeneracy results (Section 1, `\label{Prop:1}` and
`\label{thm:avg_deg_2vtxs}`, and Section 3) of Girão, Hendrey, Illingworth,
Lehner, Michel, Savery, and Steiner's *Chromatic number is not tournament-local*
(`arXiv:2305.15585v2`, `arXiv20231204.tex`):

1. **Hypercube forest-neighborhood tournament**:
   `Papers.arxiv_2305_15585.hypercubeForestTournament` recursively constructs a tournament on
   `Fin k → Bool` such that both closed out-neighborhoods and closed in-neighborhoods induce
   forests in `SimpleGraph.hypercubeGraph k`, yielding `k`-regular finite graphs of degeneracy `k`
   whose tournament out-neighborhoods are all forests.
2. **Two-vertex high-degeneracy out-neighborhood theorem**:
   `Papers.arxiv_2305_15585.exists_pair_degeneracy_induce_outImage_ge` proves on an arbitrary
   vertex type `V` (without finiteness or decidability assumptions) that for `1 ≤ k`,
   `12 * k ≤ G.degeneracy`, and `T.IsTournament`, some pair `x, y : V` satisfies
   `k - 1 ≤ (G.induce (T.outImage {x, y})).degeneracy`.
3. **Intended-domain witnesses**: concrete witnesses on `SimpleGraph.hypercubeGraph 3`
   (`Papers.arxiv_2305_15585.hypercubeForestTournament_three_witness`) and
   `⊤ : SimpleGraph (Fin 25)` at `k = 2`
   (`Papers.arxiv_2305_15585.exists_fin_twenty_five_pair_degeneracy_witness`).

## Main declarations

- `Papers.arxiv_2305_15585.hypercubeForestTournament`,
  `Papers.arxiv_2305_15585.hypercubeForestTournament_zero`,
  `Papers.arxiv_2305_15585.hypercubeForestTournament_succ_adj`,
  `Papers.arxiv_2305_15585.hypercubeForestTournament_succ_adj_cons_same`,
  `Papers.arxiv_2305_15585.hypercubeForestTournament_succ_adj_cons_false_true`,
  `Papers.arxiv_2305_15585.hypercubeForestTournament_succ_adj_cons_true_false`,
  `Papers.arxiv_2305_15585.isTournament_hypercubeForestTournament`
- `Papers.arxiv_2305_15585.isAcyclic_induce_closedNeighborhood_hypercubeForestTournament`,
  `Papers.arxiv_2305_15585.isAcyclic_induce_closedOutNeighborhood_hypercubeForestTournament`,
  `Papers.arxiv_2305_15585.isAcyclic_induce_closedInNeighborhood_hypercubeForestTournament`,
  `Papers.arxiv_2305_15585.isAcyclic_induce_outNeighborSet_hypercubeForestTournament`,
  `Papers.arxiv_2305_15585.isAcyclic_induce_inNeighborSet_hypercubeForestTournament`,
  `Papers.arxiv_2305_15585.degeneracy_induce_outNeighborSet_hypercubeForestTournament_le_one`,
  `Papers.arxiv_2305_15585.degeneracy_hypercubeGraph`,
  `Papers.arxiv_2305_15585.exists_regular_and_tournament_forall_outNeighborSet_isAcyclic`,
  `Papers.arxiv_2305_15585.exists_ncard_regular_and_tournament_forall_outNeighborSet_isAcyclic`
- `Papers.arxiv_2305_15585.exists_pair_degeneracy_induce_outImage_ge`,
  `Papers.arxiv_2305_15585.exists_pair_degeneracy_induce_outNeighborSet_union_ge`,
  `Papers.arxiv_2305_15585.hypercubeForestTournament_three_witness`,
  `Papers.arxiv_2305_15585.exists_fin_twenty_five_pair_degeneracy_witness`

## Source correspondence

Corresponds to `arXiv20231204.tex`, Section 1 (lines 139–150) and
Section 3 (`\label{sec:degen}`, lines 217–239):

- `\label{Prop:1}` and Section 3 proof (lines 141–143 and 221–227):
  `Papers.arxiv_2305_15585.hypercubeForestTournament`,
  `Papers.arxiv_2305_15585.isTournament_hypercubeForestTournament`,
  `Papers.arxiv_2305_15585.isAcyclic_induce_closedNeighborhood_hypercubeForestTournament`,
  `Papers.arxiv_2305_15585.isAcyclic_induce_outNeighborSet_hypercubeForestTournament`,
  `Papers.arxiv_2305_15585.degeneracy_hypercubeGraph`,
  `Papers.arxiv_2305_15585.exists_regular_and_tournament_forall_outNeighborSet_isAcyclic`,
  `Papers.arxiv_2305_15585.exists_ncard_regular_and_tournament_forall_outNeighborSet_isAcyclic`.
- `\label{thm:avg_deg_2vtxs}` and Section 3 proof (lines 147–149 and 231–238):
  `Papers.arxiv_2305_15585.exists_pair_degeneracy_induce_outImage_ge`,
  `Papers.arxiv_2305_15585.exists_pair_degeneracy_induce_outNeighborSet_union_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_15585

open Finset Digraph SimpleGraph

/-! ### 1. Hypercube Forest-Neighborhood Tournament -/

/-- Recursive tournament on the `k`-dimensional hypercube vertex set `Fin k → Bool` in which both
closed out-neighborhoods and closed in-neighborhoods induce forests in `SimpleGraph.hypercubeGraph`:
at `k + 1`, arcs within each coordinate-`0` fiber follow `hypercubeForestTournament k`, while
cross-fiber arcs orient `(u, v)` from `false` to `true` when `Fin.tail v` lies in the closed
in-neighborhood of `Fin.tail u`, and from `true` to `false` otherwise. -/
@[expose] def hypercubeForestTournament : ∀ k : ℕ, Digraph (Fin k → Bool)
  | 0 => ⊥
  | k + 1 =>
    let T := hypercubeForestTournament k
    { Adj u v :=
        match u 0, v 0 with
        | false, false => T.Adj (Fin.tail u) (Fin.tail v)
        | true, true => T.Adj (Fin.tail u) (Fin.tail v)
        | false, true => Fin.tail v ∈ T.closedInNeighborhood (Fin.tail u)
        | true, false => T.Adj (Fin.tail v) (Fin.tail u) }

/-- Definitional base equation for `hypercubeForestTournament` at `k = 0`. -/
theorem hypercubeForestTournament_zero_def : hypercubeForestTournament 0 = ⊥ := rfl

/-- Definitional step equation for `hypercubeForestTournament` at `k + 1`. -/
theorem hypercubeForestTournament_succ_def (k : ℕ) :
    hypercubeForestTournament (k + 1) =
      let T := hypercubeForestTournament k
      { Adj u v :=
          match u 0, v 0 with
          | false, false => T.Adj (Fin.tail u) (Fin.tail v)
          | true, true => T.Adj (Fin.tail u) (Fin.tail v)
          | false, true => Fin.tail v ∈ T.closedInNeighborhood (Fin.tail u)
          | true, false => T.Adj (Fin.tail v) (Fin.tail u) } := rfl

@[simp, grind =]
theorem hypercubeForestTournament_zero : hypercubeForestTournament 0 = ⊥ := rfl

/-- Coordinatewise adjacency characterization of `hypercubeForestTournament (k + 1)`. -/
theorem hypercubeForestTournament_succ_adj {k : ℕ} (u v : Fin (k + 1) → Bool) :
    (hypercubeForestTournament (k + 1)).Adj u v ↔
      (u 0 = v 0 ∧ (hypercubeForestTournament k).Adj (Fin.tail u) (Fin.tail v)) ∨
        (u 0 = false ∧ v 0 = true ∧
          Fin.tail v ∈ (hypercubeForestTournament k).closedInNeighborhood (Fin.tail u)) ∨
        (u 0 = true ∧ v 0 = false ∧
          (hypercubeForestTournament k).Adj (Fin.tail v) (Fin.tail u)) := by
  rw [hypercubeForestTournament_succ_def]
  change (match u 0, v 0 with
    | false, false => (hypercubeForestTournament k).Adj (Fin.tail u) (Fin.tail v)
    | true, true => (hypercubeForestTournament k).Adj (Fin.tail u) (Fin.tail v)
    | false, true => Fin.tail v ∈ (hypercubeForestTournament k).closedInNeighborhood (Fin.tail u)
    | true, false => (hypercubeForestTournament k).Adj (Fin.tail v) (Fin.tail u)) ↔ _
  cases u 0 <;> cases v 0 <;> simp

@[simp, grind =]
theorem hypercubeForestTournament_succ_adj_cons_same {k : ℕ} (b : Bool) (u v : Fin k → Bool) :
    (hypercubeForestTournament (k + 1)).Adj (Fin.cons b u) (Fin.cons b v) ↔
      (hypercubeForestTournament k).Adj u v := by
  rw [hypercubeForestTournament_succ_adj]; cases b <;> simp

@[simp, grind =]
theorem hypercubeForestTournament_succ_adj_cons_false_true {k : ℕ} (u v : Fin k → Bool) :
    (hypercubeForestTournament (k + 1)).Adj (Fin.cons false u) (Fin.cons true v) ↔
      v ∈ (hypercubeForestTournament k).closedInNeighborhood u := by
  rw [hypercubeForestTournament_succ_adj]; simp

@[simp, grind =]
theorem hypercubeForestTournament_succ_adj_cons_true_false {k : ℕ} (u v : Fin k → Bool) :
    (hypercubeForestTournament (k + 1)).Adj (Fin.cons true u) (Fin.cons false v) ↔
      (hypercubeForestTournament k).Adj v u := by
  rw [hypercubeForestTournament_succ_adj]; simp

/-- For every dimension `k : ℕ`, `hypercubeForestTournament k` is a tournament on
`Fin k → Bool`. -/
theorem isTournament_hypercubeForestTournament (k : ℕ) :
    (hypercubeForestTournament k).IsTournament := by
  induction k with
  | zero =>
    rw [isTournament_iff_isLoopless_and_forall_ne, hypercubeForestTournament_zero]
    exact ⟨isLoopless_bot, fun u v hne ↦ (hne (Subsingleton.elim u v)).elim⟩
  | succ k ih =>
    rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
    refine ⟨fun v ↦ ?_, fun u v hne ↦ ?_⟩
    · rw [← Fin.cons_self_tail v, hypercubeForestTournament_succ_adj_cons_same]
      exact ih.isLoopless.not_adj_self (Fin.tail v)
    · rw [← Fin.cons_self_tail u, ← Fin.cons_self_tail v]
      cases hu : u 0 <;> cases hv : v 0
      · rw [hypercubeForestTournament_succ_adj_cons_same,
          hypercubeForestTournament_succ_adj_cons_same]
        refine ih.adj_iff_not_adj fun htail ↦ hne ?_
        rw [← Fin.cons_self_tail u, ← Fin.cons_self_tail v, hu, hv, htail]
      · rw [hypercubeForestTournament_succ_adj_cons_false_true,
          hypercubeForestTournament_succ_adj_cons_true_false, mem_closedInNeighborhood_iff]
        by_cases htail : Fin.tail v = Fin.tail u
        · rw [htail]; exact ⟨fun _ ↦ ih.isLoopless.not_adj_self _, fun _ ↦ .inl rfl⟩
        · exact ⟨fun h ↦ h.elim (fun heq ↦ (htail heq).elim) ih.isOriented.not_adj_symm,
            fun hn ↦ .inr ((ih.adj_iff_not_adj htail).mpr hn)⟩
      · rw [hypercubeForestTournament_succ_adj_cons_true_false,
          hypercubeForestTournament_succ_adj_cons_false_true, mem_closedInNeighborhood_iff]
        by_cases htail : Fin.tail u = Fin.tail v
        · rw [htail]
          exact ⟨fun hadj ↦ (ih.isLoopless.not_adj_self _ hadj).elim,
            fun hn ↦ (hn (.inl rfl)).elim⟩
        · exact ⟨fun hadj hn ↦ hn.elim htail (ih.isOriented.not_adj_symm hadj),
            fun hn ↦ (ih.adj_iff_not_adj (Ne.symm htail)).mpr fun hadj ↦ hn (.inr hadj)⟩
      · rw [hypercubeForestTournament_succ_adj_cons_same,
          hypercubeForestTournament_succ_adj_cons_same]
        refine ih.adj_iff_not_adj fun htail ↦ hne ?_
        rw [← Fin.cons_self_tail u, ← Fin.cons_self_tail v, hu, hv, htail]

section BridgeForest

/-- Bridge-forest gluing principle: if `P` and `Q` partition `W`, both `G.induce P` and `G.induce Q`
are acyclic, and at most one unordered edge of `G` crosses between `P` and `Q`, then `G` is
acyclic. -/
private lemma isAcyclic_of_partition_of_bridge {W : Type*} {G : SimpleGraph W}
    {P Q : Set W} (hdisj : Disjoint P Q) (huniv : P ∪ Q = Set.univ)
    (hP : (G.induce P).IsAcyclic) (hQ : (G.induce Q).IsAcyclic)
    (hbridge : ∀ ⦃u₁ v₁ u₂ v₂ : W⦄, u₁ ∈ P → v₁ ∈ Q → G.Adj u₁ v₁ →
      u₂ ∈ P → v₂ ∈ Q → G.Adj u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂) :
    G.IsAcyclic := by
  let F : SimpleGraph W :=
    { Adj := fun x y ↦ G.Adj x y ∧ ((x ∈ P ∧ y ∈ P) ∨ (x ∈ Q ∧ y ∈ Q))
      symm := ⟨fun _ _ ⟨hadj, hmem⟩ ↦
        ⟨hadj.symm, hmem.elim (fun h ↦ .inl ⟨h.2, h.1⟩) (fun h ↦ .inr ⟨h.2, h.1⟩)⟩⟩
      loopless := ⟨fun _ ⟨hadj, _⟩ ↦ hadj.ne rfl⟩ }
  have hFG : F ≤ G := fun _ _ h ↦ h.1
  have hmemPQ : ∀ x : W, x ∈ P ∨ x ∈ Q := fun x ↦ (Set.mem_union x P Q).mp (huniv ▸ Set.mem_univ x)
  have hwalk_stay : ∀ {R S : Set W}, Disjoint R S →
      (∀ ⦃a b : W⦄, F.Adj a b → (a ∈ R ∧ b ∈ R) ∨ (a ∈ S ∧ b ∈ S)) →
      ∀ {x y : W} (w : F.Walk x y), x ∈ R → ∀ z ∈ w.support, z ∈ R := by
    intro R S hRS hF x y w hx
    induction w with
    | nil =>
      intro z hz
      simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
      exact hz ▸ hx
    | cons hadj w' ih =>
      have hb := (hF hadj).elim (fun h ↦ h.2) (fun h ↦ (Set.disjoint_left.mp hRS hx h.1).elim)
      intro z hz
      simp only [Walk.support_cons, List.mem_cons] at hz
      exact hz.elim (fun hza ↦ hza ▸ hx) (ih hb z)
  have hno_cycle : ∀ {R : Set W}, (G.induce R).IsAcyclic →
      ∀ {v : W} (cG : G.Walk v v), cG.IsCycle → (∀ z ∈ cG.support, z ∈ R) → False := by
    intro R hR v cG hcG hwR
    refine hR (cG.induce R hwR)
      ((Walk.isCycle_map_iff_of_injective (f := (Embedding.induce R).toHom)
        Subtype.val_injective).mp ?_)
    rwa [Walk.map_induce]
  have hF_acyc : F.IsAcyclic := by
    intro v c hc
    let cG : G.Walk v v := c.mapLe hFG
    have hsupp : ∀ z ∈ cG.support, z ∈ c.support := fun z hz ↦ by simpa [cG] using hz
    rcases hmemPQ v with hvP | hvQ
    · exact hno_cycle hP cG (hc.mapLe hFG)
        fun z hz ↦ hwalk_stay hdisj (fun _ _ h ↦ h.2) c hvP z (hsupp z hz)
    · exact hno_cycle hQ cG (hc.mapLe hFG)
        fun z hz ↦ hwalk_stay hdisj.symm (fun _ _ h ↦ h.2.symm) c hvQ z (hsupp z hz)
  by_cases hcross : ∃ u₀ v₀ : W, u₀ ∈ P ∧ v₀ ∈ Q ∧ G.Adj u₀ v₀
  · obtain ⟨u₀, v₀, hu₀, hv₀, hadj₀⟩ := hcross
    have hnreach : ¬ F.Reachable u₀ v₀ := fun ⟨w⟩ ↦ Set.disjoint_left.mp hdisj
      (hwalk_stay hdisj (fun _ _ h ↦ h.2) w hu₀ v₀ w.end_mem_support) hv₀
    refine (hF_acyc.sup_edge_of_not_reachable hnreach).anti fun x y hxy ↦ ?_
    rcases hmemPQ x with hxP | hxQ <;> rcases hmemPQ y with hyP | hyQ
    · exact .inl ⟨hxy, .inl ⟨hxP, hyP⟩⟩
    · obtain ⟨rfl, rfl⟩ := hbridge hxP hyQ hxy hu₀ hv₀ hadj₀
      exact .inr ((edge_adj x y x y).mpr ⟨.inl ⟨rfl, rfl⟩, hxy.ne⟩)
    · obtain ⟨rfl, rfl⟩ := hbridge hyP hxQ hxy.symm hu₀ hv₀ hadj₀
      exact .inr ((edge_adj y x x y).mpr ⟨.inr ⟨rfl, rfl⟩, hxy.ne⟩)
    · exact .inl ⟨hxy, .inr ⟨hxQ, hyQ⟩⟩
  · refine hF_acyc.anti fun x y hxy ↦ ?_
    rcases hmemPQ x with hxP | hxQ <;> rcases hmemPQ y with hyP | hyQ
    · exact ⟨hxy, .inl ⟨hxP, hyP⟩⟩
    · exact (hcross ⟨x, y, hxP, hyQ, hxy⟩).elim
    · exact (hcross ⟨y, x, hyP, hxQ, hxy.symm⟩).elim
    · exact ⟨hxy, .inr ⟨hxQ, hyQ⟩⟩

/-- Coordinate-`0` fiber acyclicity transfer from `hypercubeGraph k` to `hypercubeGraph (k + 1)`. -/
private lemma isAcyclic_induce_fiber_hypercubeGraph_succ {k : ℕ} (b : Bool)
    {S : Set (Fin (k + 1) → Bool)} {C : Set (Fin k → Bool)}
    (hSC : ∀ w : S, w.1 0 = b → Fin.tail w.1 ∈ C)
    (hC : ((hypercubeGraph k).induce C).IsAcyclic) :
    (((hypercubeGraph (k + 1)).induce S).induce {w : S | w.1 0 = b}).IsAcyclic := by
  let R : Set S := {w : S | w.1 0 = b}
  let φ : ((hypercubeGraph (k + 1)).induce S).induce R →g (hypercubeGraph k).induce C :=
    { toFun := fun z ↦ ⟨Fin.tail z.1.1, hSC z.1 z.2⟩
      map_rel' := by
        intro z₁ z₂ hadj
        change (hypercubeGraph k).Adj (Fin.tail z₁.1.1) (Fin.tail z₂.1.1)
        obtain ⟨i, hne, heq⟩ := hypercubeGraph_adj.mp (show (hypercubeGraph _).Adj _ _ from hadj)
        refine Fin.cases (fun hi0 ↦ (hi0 (z₁.2.trans z₂.2.symm)).elim)
          (fun i' hne' heq' ↦ hypercubeGraph_adj.mpr
            ⟨i', hne', fun j' hj' ↦ heq' j'.succ ((Fin.succ_injective k).ne hj')⟩) i hne heq }
  have hφ_inj : Function.Injective φ := fun z₁ z₂ hEq ↦ by
    have htail : Fin.tail z₁.1.1 = Fin.tail z₂.1.1 := congrArg Subtype.val hEq
    refine Subtype.ext (Subtype.ext ?_)
    rw [← Fin.cons_self_tail z₁.1.1, ← Fin.cons_self_tail z₂.1.1, z₁.2, z₂.2, htail]
  exact hC.comap φ hφ_inj

/-- Inductive slice-gluing lemma for `hypercubeGraph (k + 1)`: if the `false` and `true`
coordinate-`0` slices of `S` project into acyclic sets `A, B ⊆ Fin k → Bool` whose intersection
`A ∩ B` is a subsingleton, then `(hypercubeGraph (k + 1)).induce S` is acyclic. -/
private lemma isAcyclic_induce_hypercubeGraph_succ_of_slices {k : ℕ}
    {A B : Set (Fin k → Bool)} {S : Set (Fin (k + 1) → Bool)}
    (hS_false : ∀ u : Fin (k + 1) → Bool, u ∈ S → u 0 = false → Fin.tail u ∈ A)
    (hS_true : ∀ u : Fin (k + 1) → Bool, u ∈ S → u 0 = true → Fin.tail u ∈ B)
    (hAB : (A ∩ B).Subsingleton)
    (hA : ((hypercubeGraph k).induce A).IsAcyclic)
    (hB : ((hypercubeGraph k).induce B).IsAcyclic) :
    ((hypercubeGraph (k + 1)).induce S).IsAcyclic := by
  let P : Set S := {w : S | w.1 0 = false}
  let Q : Set S := {w : S | w.1 0 = true}
  have hdisj : Disjoint P Q := Set.disjoint_left.mpr fun _ hwP hwQ ↦
    Bool.false_ne_true (hwP.symm.trans hwQ)
  have huniv : P ∪ Q = Set.univ := by
    ext w; simp only [P, Q, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    cases w.1 0 <;> simp
  have htail_bridge : ∀ {u v : S}, u ∈ P → v ∈ Q →
      ((hypercubeGraph (k + 1)).induce S).Adj u v →
        Fin.tail u.1 = Fin.tail v.1 ∧ Fin.tail u.1 ∈ A ∩ B := by
    intro u v huP hvQ hadj
    obtain ⟨i, _, heq⟩ := hypercubeGraph_adj.mp (induce_adj.mp hadj)
    have hi0 : i = 0 := by_contra fun hne0 ↦
      Bool.false_ne_true (huP.symm.trans ((heq 0 (Ne.symm hne0)).trans hvQ))
    have htail : Fin.tail u.1 = Fin.tail v.1 :=
      funext fun j ↦ heq j.succ (hi0 ▸ Fin.succ_ne_zero j)
    exact ⟨htail, hS_false u.1 u.2 huP, htail ▸ hS_true v.1 v.2 hvQ⟩
  refine isAcyclic_of_partition_of_bridge hdisj huniv
    (isAcyclic_induce_fiber_hypercubeGraph_succ false (fun w hw ↦ hS_false w.1 w.2 hw) hA)
    (isAcyclic_induce_fiber_hypercubeGraph_succ true (fun w hw ↦ hS_true w.1 w.2 hw) hB) ?_
  intro u₁ v₁ u₂ v₂ hu₁ hv₁ hadj₁ hu₂ hv₂ hadj₂
  obtain ⟨ht₁, hmem₁⟩ := htail_bridge hu₁ hv₁ hadj₁
  obtain ⟨ht₂, hmem₂⟩ := htail_bridge hu₂ hv₂ hadj₂
  have htail_eq : Fin.tail u₁.1 = Fin.tail u₂.1 := hAB hmem₁ hmem₂
  refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [← Fin.cons_self_tail u₁.1, ← Fin.cons_self_tail u₂.1, hu₁, hu₂, htail_eq]
  · rw [← Fin.cons_self_tail v₁.1, ← Fin.cons_self_tail v₂.1, hv₁, hv₂, ← ht₁, htail_eq, ht₂]

end BridgeForest

section HypercubeForestNeighborhoods

/-- Both the closed out-neighborhood and the closed in-neighborhood of every vertex `v` in
`hypercubeForestTournament k` induce forests in `SimpleGraph.hypercubeGraph k`. -/
theorem isAcyclic_induce_closedNeighborhood_hypercubeForestTournament (k : ℕ)
    (v : Fin k → Bool) :
    ((hypercubeGraph k).induce
        ((hypercubeForestTournament k).closedOutNeighborhood v)).IsAcyclic ∧
      ((hypercubeGraph k).induce
        ((hypercubeForestTournament k).closedInNeighborhood v)).IsAcyclic := by
  induction k with
  | zero => exact ⟨IsAcyclic.of_subsingleton, IsAcyclic.of_subsingleton⟩
  | succ k ih =>
    set T := hypercubeForestTournament k
    have hT : T.IsTournament := isTournament_hypercubeForestTournament k
    let x := Fin.tail v
    obtain ⟨ih_out, ih_in⟩ := ih x
    have hsub_oi : (T.closedOutNeighborhood x ∩ T.closedInNeighborhood x).Subsingleton := by
      rw [hT.inter_closedOutNeighborhood_closedInNeighborhood x]; exact Set.subsingleton_singleton
    have hsub_io : (T.closedInNeighborhood x ∩ T.closedOutNeighborhood x).Subsingleton :=
      Set.inter_comm _ _ ▸ hsub_oi
    rw [← Fin.cons_self_tail v]; change _ ∧ _
    cases hv0 : v 0
    · refine ⟨isAcyclic_induce_hypercubeGraph_succ_of_slices ?_ ?_ hsub_oi ih_out ih_in,
        isAcyclic_induce_hypercubeGraph_succ_of_slices ?_ ?_ hsub_io ih_in ih_out⟩
      · intro u hu hu0
        rw [Digraph.mem_closedOutNeighborhood_iff, ← Fin.cons_self_tail u, hu0] at hu
        exact hu.elim (fun heq ↦ .inl (by simpa using congrArg Fin.tail heq))
          fun hadj ↦ .inr ((hypercubeForestTournament_succ_adj_cons_same false x _).mp hadj)
      · intro u hu hu0
        rw [Digraph.mem_closedOutNeighborhood_iff, ← Fin.cons_self_tail u, hu0] at hu
        exact hu.elim (fun heq ↦ by cases congrFun heq 0)
          ((hypercubeForestTournament_succ_adj_cons_false_true x _).mp ·)
      · intro u hu hu0
        rw [Digraph.mem_closedInNeighborhood_iff, ← Fin.cons_self_tail u, hu0] at hu
        exact hu.elim (fun heq ↦ .inl (by simpa using congrArg Fin.tail heq))
          fun hadj ↦ .inr ((hypercubeForestTournament_succ_adj_cons_same false _ x).mp hadj)
      · intro u hu hu0
        rw [Digraph.mem_closedInNeighborhood_iff, ← Fin.cons_self_tail u, hu0] at hu
        exact hu.elim (fun heq ↦ by cases congrFun heq 0)
          fun hadj ↦ .inr ((hypercubeForestTournament_succ_adj_cons_true_false _ x).mp hadj)
    · refine ⟨isAcyclic_induce_hypercubeGraph_succ_of_slices ?_ ?_ hsub_io ih_in ih_out,
        isAcyclic_induce_hypercubeGraph_succ_of_slices ?_ ?_ hsub_oi ih_out ih_in⟩
      · intro u hu hu0
        rw [Digraph.mem_closedOutNeighborhood_iff, ← Fin.cons_self_tail u, hu0] at hu
        exact hu.elim (fun heq ↦ by cases congrFun heq 0)
          fun hadj ↦ .inr ((hypercubeForestTournament_succ_adj_cons_true_false x _).mp hadj)
      · intro u hu hu0
        rw [Digraph.mem_closedOutNeighborhood_iff, ← Fin.cons_self_tail u, hu0] at hu
        exact hu.elim (fun heq ↦ .inl (by simpa using congrArg Fin.tail heq))
          fun hadj ↦ .inr ((hypercubeForestTournament_succ_adj_cons_same true x _).mp hadj)
      · intro u hu hu0
        rw [Digraph.mem_closedInNeighborhood_iff, ← Fin.cons_self_tail u, hu0] at hu
        refine hu.elim (fun heq ↦ by cases congrFun heq 0) fun hadj ↦ ?_
        have hmem := (hypercubeForestTournament_succ_adj_cons_false_true _ x).mp hadj
        exact (Digraph.mem_closedInNeighborhood_iff.mp hmem).elim (fun h ↦ .inl h.symm) .inr
      · intro u hu hu0
        rw [Digraph.mem_closedInNeighborhood_iff, ← Fin.cons_self_tail u, hu0] at hu
        exact hu.elim (fun heq ↦ .inl (by simpa using congrArg Fin.tail heq))
          fun hadj ↦ .inr ((hypercubeForestTournament_succ_adj_cons_same true _ x).mp hadj)

/-- Every closed out-neighborhood in `hypercubeForestTournament k` induces a forest in
`SimpleGraph.hypercubeGraph k`. -/
theorem isAcyclic_induce_closedOutNeighborhood_hypercubeForestTournament (k : ℕ)
    (v : Fin k → Bool) : ((hypercubeGraph k).induce
      ((hypercubeForestTournament k).closedOutNeighborhood v)).IsAcyclic :=
  (isAcyclic_induce_closedNeighborhood_hypercubeForestTournament k v).1

/-- Every closed in-neighborhood in `hypercubeForestTournament k` induces a forest in
`SimpleGraph.hypercubeGraph k`. -/
theorem isAcyclic_induce_closedInNeighborhood_hypercubeForestTournament (k : ℕ)
    (v : Fin k → Bool) : ((hypercubeGraph k).induce
      ((hypercubeForestTournament k).closedInNeighborhood v)).IsAcyclic :=
  (isAcyclic_induce_closedNeighborhood_hypercubeForestTournament k v).2

/-- Every open out-neighborhood in `hypercubeForestTournament k` induces a forest in
`SimpleGraph.hypercubeGraph k`. -/
theorem isAcyclic_induce_outNeighborSet_hypercubeForestTournament (k : ℕ) (v : Fin k → Bool) :
    ((hypercubeGraph k).induce
      ((hypercubeForestTournament k).outNeighborSet v)).IsAcyclic :=
  (isAcyclic_induce_closedOutNeighborhood_hypercubeForestTournament k v).embedding
    ((hypercubeGraph k).induceHomOfLE fun _ hw ↦ Digraph.mem_closedOutNeighborhood_of_adj hw)

/-- Every open in-neighborhood in `hypercubeForestTournament k` induces a forest in
`SimpleGraph.hypercubeGraph k`. -/
theorem isAcyclic_induce_inNeighborSet_hypercubeForestTournament (k : ℕ) (v : Fin k → Bool) :
    ((hypercubeGraph k).induce ((hypercubeForestTournament k).inNeighborSet v)).IsAcyclic :=
  (isAcyclic_induce_closedInNeighborhood_hypercubeForestTournament k v).embedding
    ((hypercubeGraph k).induceHomOfLE fun _ hw ↦ Digraph.mem_closedInNeighborhood_of_adj hw)

/-- Every open out-neighborhood in `hypercubeForestTournament k` induces a subgraph of
`SimpleGraph.hypercubeGraph k` of degeneracy at most `1`. -/
theorem degeneracy_induce_outNeighborSet_hypercubeForestTournament_le_one (k : ℕ)
    (v : Fin k → Bool) : ((hypercubeGraph k).induce
      ((hypercubeForestTournament k).outNeighborSet v)).degeneracy ≤ 1 :=
  (isAcyclic_induce_outNeighborSet_hypercubeForestTournament k v).degeneracy_le_one

/-- The `k`-dimensional hypercube graph `SimpleGraph.hypercubeGraph k` has degeneracy `k`. -/
theorem degeneracy_hypercubeGraph (k : ℕ) : (hypercubeGraph k).degeneracy = k :=
  le_antisymm ((degeneracy_le_maxDegree (hypercubeGraph k)).trans_eq (maxDegree_hypercubeGraph k))
    ((minDegree_hypercubeGraph k).symm.trans_le (minDegree_le_degeneracy (hypercubeGraph k)))

/-- Transport `(hypercubeGraph k, hypercubeForestTournament k)` to `Fin (2 ^ k)`. -/
private lemma exists_fin_pow_two_regular_and_tournament (k : ℕ) :
    ∃ (G : SimpleGraph (Fin (2 ^ k))) (_ : DecidableRel G.Adj) (T : Digraph (Fin (2 ^ k))),
      G.IsRegularOfDegree k ∧ (∀ v : Fin (2 ^ k), (G.neighborSet v).ncard = k) ∧
        T.IsTournament ∧ ∀ v : Fin (2 ^ k), (G.induce (T.outNeighborSet v)).IsAcyclic := by
  have hcard : Fintype.card (Fin k → Bool) = 2 ^ k := by simp [Fintype.card_pi]
  let e : Fin (2 ^ k) ≃ (Fin k → Bool) := (Fintype.equivFinOfCardEq hcard).symm
  let G : SimpleGraph (Fin (2 ^ k)) := (hypercubeGraph k).comap e
  let hdec : DecidableRel G.Adj := fun u v ↦
    inferInstanceAs (Decidable ((hypercubeGraph k).Adj (e u) (e v)))
  let isoG : G ≃g hypercubeGraph k := ⟨e, Iff.rfl⟩
  let T : Digraph (Fin (2 ^ k)) := ⟨fun u v ↦ (hypercubeForestTournament k).Adj (e u) (e v)⟩
  let isoT : T.Iso (hypercubeForestTournament k) := ⟨e, Iff.rfl⟩
  have hreg : G.IsRegularOfDegree k := fun v ↦
    (isoG.degree_eq v).symm.trans (degree_hypercubeGraph (e v))
  have hncard : ∀ v : Fin (2 ^ k), (G.neighborSet v).ncard = k := fun v ↦
    (G.ncard_neighborSet v).trans (hreg v)
  have hT : T.IsTournament :=
    isoT.isTournament_iff.mpr (isTournament_hypercubeForestTournament k)
  refine ⟨G, hdec, T, hreg, hncard, hT, fun v ↦ ?_⟩
  let isoInd : G.induce (T.outNeighborSet v) ≃g
      (hypercubeGraph k).induce ((hypercubeForestTournament k).outNeighborSet (e v)) :=
    { toFun := fun x ↦ ⟨e x.1, x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        change (hypercubeForestTournament k).Adj (e v) (e (e.symm y.1))
        rw [e.apply_symm_apply]; exact y.2⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_rel_iff' := Iff.rfl }
  exact isoInd.isAcyclic_iff.mpr (isAcyclic_induce_outNeighborSet_hypercubeForestTournament k (e v))

/-- For every positive integer `k`, there exist a nonempty finite vertex set `Fin N` (`1 ≤ N`),
a `k`-regular simple graph `G` on `Fin N`, and a tournament `T` on `Fin N` such that
`G.induce (T.outNeighborSet v)` is a forest for every vertex `v`. -/
theorem exists_regular_and_tournament_forall_outNeighborSet_isAcyclic {k : ℕ} (hk : 1 ≤ k) :
    ∃ N ≥ 1, ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj) (T : Digraph (Fin N)),
      G.IsRegularOfDegree k ∧ T.IsTournament ∧
        ∀ v : Fin N, (G.induce (T.outNeighborSet v)).IsAcyclic := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨G, hdec, T, hreg, -, hT, hacyc⟩ := exists_fin_pow_two_regular_and_tournament (m + 1)
  exact ⟨2 ^ (m + 1), Nat.one_le_two_pow, G, hdec, T, hreg, hT, hacyc⟩

/-- Decidability-free `Set.ncard` formulation: for every positive integer `k`, there exist a
nonempty finite vertex set `Fin N` (`1 ≤ N`), a simple graph `G` on `Fin N` in which every vertex
has `k` neighbors, and a tournament `T` on `Fin N` such that `G.induce (T.outNeighborSet v)` is a
forest for every vertex `v`. -/
theorem exists_ncard_regular_and_tournament_forall_outNeighborSet_isAcyclic {k : ℕ} (hk : 1 ≤ k) :
    ∃ N ≥ 1, ∃ (G : SimpleGraph (Fin N)) (T : Digraph (Fin N)),
      (∀ v : Fin N, (G.neighborSet v).ncard = k) ∧ T.IsTournament ∧
        ∀ v : Fin N, (G.induce (T.outNeighborSet v)).IsAcyclic := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨G, -, T, -, hncard, hT, hacyc⟩ := exists_fin_pow_two_regular_and_tournament (m + 1)
  exact ⟨2 ^ (m + 1), Nat.one_le_two_pow, G, T, hncard, hT, hacyc⟩

end HypercubeForestNeighborhoods

/-! ### 2. Two-Vertex High-Degeneracy Out-Neighborhood Theorem -/

section TwoVertexDegeneracy

/-- Max-cut bipartition of a finite nonempty vertex set with minimum internal degree at least
`2 * m` (`1 ≤ m`): there exist disjoint subsets `A, B : Finset V` with `B.card ≤ A.card`,
`m ≤ A.card`, `m ≤ B.card`, and minimum cross-cut degree at least `m` from `A` into `B`. -/
private lemma exists_bipartite_finsets_min_cut_degree {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {m : ℕ} (hm : 1 ≤ m)
    (hS_ne : S.Nonempty) (hdeg : ∀ v ∈ S, 2 * m ≤ #(S.filter fun w ↦ G.Adj v w)) :
    ∃ A B : Finset V, Disjoint A B ∧ B.card ≤ A.card ∧ m ≤ A.card ∧ m ≤ B.card ∧
      ∀ a ∈ A, m ≤ #(B.filter fun b ↦ G.Adj a b) := by
  classical
  let cut : Finset V → ℕ := fun X ↦ ∑ x ∈ X, #((S \ X).filter fun y ↦ G.Adj x y)
  have hcut_symm : ∀ X : Finset V, X ⊆ S → cut (S \ X) = cut X := fun X hXS ↦ by
    dsimp only [cut]
    rw [Finset.sdiff_sdiff_eq_self hXS]
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hxy : G.Adj x y
    · simp [hxy, hxy.symm]
    · simp [hxy, mt Adj.symm hxy]
  have hmax_side : ∀ X : Finset V, X ⊆ S → (∀ Y ∈ S.powerset, cut Y ≤ cut X) →
      ∀ v ∈ X, m ≤ #((S \ X).filter fun w ↦ G.Adj v w) := by
    intro X hXS hmax v hvX
    have hvS : v ∈ S := hXS hvX
    have hle_cut : cut (X.erase v) ≤ cut X :=
      hmax (X.erase v) (Finset.mem_powerset.mpr ((Finset.erase_subset v X).trans hXS))
    have hsdiff_erase : S \ X.erase v = insert v (S \ X) := by
      ext u; by_cases huv : u = v <;> simp [huv, hvS, hvX]
    have hv_not_sdiff : v ∉ S \ X := fun h ↦ (Finset.mem_sdiff.mp h).2 hvX
    have hcutX : cut X = #((S \ X).filter fun w ↦ G.Adj v w) +
        ∑ x ∈ X.erase v, #((S \ X).filter fun y ↦ G.Adj x y) :=
      (Finset.add_sum_erase X (fun x ↦ #((S \ X).filter fun y ↦ G.Adj x y)) hvX).symm
    have hcut_erase : cut (X.erase v) = #(X.filter fun w ↦ G.Adj v w) +
        ∑ x ∈ X.erase v, #((S \ X).filter fun y ↦ G.Adj x y) := by
      dsimp only [cut]; rw [hsdiff_erase]
      have hterm : ∀ x ∈ X.erase v,
          #((insert v (S \ X)).filter fun y ↦ G.Adj x y) =
            (if G.Adj v x then 1 else 0) + #((S \ X).filter fun y ↦ G.Adj x y) := fun x _ ↦ by
        by_cases hadj : G.Adj v x
        · rw [Finset.filter_insert, ite_eq_left hadj.symm, ite_eq_left hadj,
            Finset.card_insert_of_notMem (fun hm ↦ hv_not_sdiff (Finset.mem_filter.mp hm).1),
            add_comm]
        · rw [Finset.filter_insert, ite_eq_right (mt Adj.symm hadj), ite_eq_right hadj, zero_add]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]; congr 1
      rw [← Finset.card_filter]; congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hwX⟩, hadj⟩ ↦ ⟨hwX, hadj⟩, fun ⟨hwX, hadj⟩ ↦ ⟨⟨hadj.ne', hwX⟩, hadj⟩⟩
    have hsplit : #(X.filter fun w ↦ G.Adj v w) + #((S \ X).filter fun w ↦ G.Adj v w) =
        #(S.filter fun w ↦ G.Adj v w) := by
      rw [← Finset.card_union_of_disjoint
        (disjoint_sdiff_self_right.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        ← Finset.filter_union, Finset.union_sdiff_of_subset hXS]
    have hdeg_v := hdeg v hvS; omega
  obtain ⟨A, hA_pow, hA_max⟩ := Finset.exists_max_image S.powerset cut S.powerset_nonempty
  have hAS : A ⊆ S := Finset.mem_powerset.mp hA_pow
  let B : Finset V := S \ A
  have hdisj : Disjoint A B := disjoint_sdiff_self_right
  have hB_max : ∀ Y ∈ S.powerset, cut Y ≤ cut B := fun Y hY ↦
    (hA_max Y hY).trans_eq (hcut_symm A hAS).symm
  have hsideA : ∀ a ∈ A, m ≤ #(B.filter fun b ↦ G.Adj a b) := hmax_side A hAS hA_max
  have hsdiffB : S \ B = A := Finset.sdiff_sdiff_eq_self hAS
  have hsideB : ∀ b ∈ B, m ≤ #(A.filter fun a ↦ G.Adj b a) := fun b hb ↦ by
    rw [← hsdiffB]; exact hmax_side B Finset.sdiff_subset hB_max b hb
  obtain ⟨u₀, hu₀S⟩ := hS_ne
  have hu₀AB : u₀ ∈ A ∪ B := by rwa [Finset.union_sdiff_of_subset hAS]
  have hmAB : m ≤ A.card ∧ m ≤ B.card := by
    rcases Finset.mem_union.mp hu₀AB with hu₀A | hu₀B
    · have hmB : m ≤ B.card := (hsideA u₀ hu₀A).trans (Finset.card_filter_le _ _)
      obtain ⟨v₀, hv₀B⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      exact ⟨(hsideB v₀ hv₀B).trans (Finset.card_filter_le _ _), hmB⟩
    · have hmA : m ≤ A.card := (hsideB u₀ hu₀B).trans (Finset.card_filter_le _ _)
      obtain ⟨v₀, hv₀A⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      exact ⟨hmA, (hsideA v₀ hv₀A).trans (Finset.card_filter_le _ _)⟩
  by_cases hcard : B.card ≤ A.card
  · exact ⟨A, B, hdisj, hcard, hmAB.1, hmAB.2, hsideA⟩
  · exact ⟨B, A, hdisj.symm, le_of_not_ge hcard, hmAB.2, hmAB.1, hsideB⟩

/-- Fisher–Ryan expectation step on the bipartite cut between `A'` and `B`: there exists `y ∈ B`
such that `B' = {b ∈ B | b = y ∨ T.Adj y b}` captures at least `k * (#A' + #B')` cross-edges. -/
private lemma exists_closedOut_bipartite_edges_ge {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {T : Digraph V} [DecidableRel T.Adj]
    (hT : T.IsTournament) {A' B : Finset V} {k : ℕ}
    (hB_ne : B.Nonempty) (hcard_le : B.card ≤ 2 * A'.card)
    (hdegA' : ∀ a ∈ A', 6 * k ≤ #(B.filter fun b ↦ G.Adj a b)) :
    ∃ y ∈ B,
      k * (A'.card + (B.filter fun b ↦ b = y ∨ T.Adj y b).card) ≤
        ∑ a ∈ A', #((B.filter fun b ↦ b = y ∨ T.Adj y b).filter fun b ↦ G.Adj a b) := by
  have _ : Nonempty ↥(B : Set V) := hB_ne.coe_sort
  obtain ⟨w, hw_nonneg, hw_sum, hw_in⟩ :=
    (hT.induce (B : Set V)).exists_prob_closedInNeighborhood_ge_half
  let B' : ↥(B : Set V) → Finset V := fun y ↦ B.filter fun b ↦ b = y.1 ∨ T.Adj y.1 b
  let eCount : ↥(B : Set V) → ℕ := fun y ↦ ∑ a ∈ A', #((B' y).filter fun b ↦ G.Adj a b)
  have hexp_ge : 3 * (k : ℝ) * (A'.card : ℝ) ≤ ∑ y : ↥(B : Set V), w y * (eCount y : ℝ) := by
    have heCount_eq : ∀ y : ↥(B : Set V), w y * (eCount y : ℝ) =
        ∑ a ∈ A', ∑ b ∈ B.filter (fun b ↦ G.Adj a b),
          w y * (if b = y.1 ∨ T.Adj y.1 b then (1 : ℝ) else 0) := fun y ↦ by
      have hcard_eq : ∀ a ∈ A', (#((B' y).filter fun b ↦ G.Adj a b) : ℝ) =
          ∑ b ∈ B.filter (fun b ↦ G.Adj a b),
            (if b = y.1 ∨ T.Adj y.1 b then (1 : ℝ) else 0) := fun a _ ↦ by
        have hfilt : (B' y).filter (fun b ↦ G.Adj a b) =
            (B.filter fun b ↦ G.Adj a b).filter fun b ↦ b = y.1 ∨ T.Adj y.1 b := by
          ext b; simp only [B', Finset.mem_filter, and_assoc]; exact and_congr_right' and_comm
        rw [hfilt, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
      dsimp only [eCount]
      rw [Nat.cast_sum, Finset.sum_congr rfl hcard_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum ..
    simp_rw [heCount_eq]; rw [Finset.sum_comm]
    have ha_ge : ∀ a ∈ A', 3 * (k : ℝ) ≤
        ∑ b ∈ B.filter (fun b ↦ G.Adj a b), ∑ y : ↥(B : Set V),
          w y * (if b = y.1 ∨ T.Adj y.1 b then (1 : ℝ) else 0) := fun a ha ↦ by
      have hb_ge : ∀ b ∈ B.filter (fun b ↦ G.Adj a b), (1 / 2 : ℝ) ≤
          ∑ y : ↥(B : Set V), w y * (if b = y.1 ∨ T.Adj y.1 b then (1 : ℝ) else 0) := fun b hb ↦ by
        let u : ↥(B : Set V) := ⟨b, (Finset.mem_filter.mp hb).1⟩
        refine (hw_in u).trans_eq (Finset.sum_congr rfl fun y _ ↦ ?_)
        by_cases hy : y ∈ (T.induce (B : Set V)).closedInNeighborhood u
        · have hcond : b = y.1 ∨ T.Adj y.1 b :=
            (Digraph.mem_closedInNeighborhood_iff.mp hy).elim
              (fun heq ↦ .inl (congrArg Subtype.val heq).symm)
              fun hadj ↦ .inr (Digraph.induce_adj.mp hadj)
          rw [Set.indicator_of_mem hy, ite_eq_left hcond, mul_one]
        · have hnot : ¬ (b = y.1 ∨ T.Adj y.1 b) := fun h ↦ hy <|
            h.elim (fun heq ↦ .inl (Subtype.ext heq.symm))
              fun hadj ↦ .inr (Digraph.induce_adj.mpr hadj)
          rw [Set.indicator_of_notMem hy, ite_eq_right hnot, mul_zero]
      have hcard_b : 6 * (k : ℝ) ≤ (#(B.filter fun b ↦ G.Adj a b) : ℝ) := by
        exact_mod_cast hdegA' a ha
      calc
        3 * (k : ℝ) = (6 * (k : ℝ)) * (1 / 2) := by ring
        _ ≤ (#(B.filter fun b ↦ G.Adj a b) : ℝ) * (1 / 2) :=
            mul_le_mul_of_nonneg_right hcard_b (by positivity)
        _ = ∑ _b ∈ B.filter (fun b ↦ G.Adj a b), (1 / 2 : ℝ) := by simp
        _ ≤ ∑ b ∈ B.filter (fun b ↦ G.Adj a b), ∑ y : ↥(B : Set V),
              w y * (if b = y.1 ∨ T.Adj y.1 b then (1 : ℝ) else 0) := Finset.sum_le_sum hb_ge
    calc
      3 * (k : ℝ) * (A'.card : ℝ) = ∑ _a ∈ A', (3 * (k : ℝ)) := by simp [mul_comm]
      _ ≤ ∑ a ∈ A', ∑ b ∈ B.filter (fun b ↦ G.Adj a b), ∑ y : ↥(B : Set V),
            w y * (if b = y.1 ∨ T.Adj y.1 b then (1 : ℝ) else 0) := Finset.sum_le_sum ha_ge
      _ = ∑ a ∈ A', ∑ y : ↥(B : Set V), ∑ b ∈ B.filter (fun b ↦ G.Adj a b),
            w y * (if b = y.1 ∨ T.Adj y.1 b then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have htarget_le :
      ∑ y : ↥(B : Set V), w y * ((k : ℝ) * ((A'.card : ℝ) + ((B' y).card : ℝ))) ≤
        3 * (k : ℝ) * (A'.card : ℝ) := by
    have hsum_le :
        ∑ y : ↥(B : Set V), w y * ((k : ℝ) * ((A'.card : ℝ) + ((B' y).card : ℝ))) ≤
          ∑ y : ↥(B : Set V), w y * ((k : ℝ) * ((A'.card : ℝ) + (B.card : ℝ))) :=
      Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (add_le_add_right (Nat.cast_le.mpr (Finset.card_filter_le _ _)) _) (Nat.cast_nonneg k))
        (hw_nonneg y)
    have hcard_real : (B.card : ℝ) ≤ 2 * (A'.card : ℝ) := by exact_mod_cast hcard_le
    have hAB_le : (A'.card : ℝ) + (B.card : ℝ) ≤ 3 * (A'.card : ℝ) := by linarith
    have hkB : (k : ℝ) * ((A'.card : ℝ) + (B.card : ℝ)) ≤ 3 * (k : ℝ) * (A'.card : ℝ) :=
      (mul_le_mul_of_nonneg_left hAB_le (Nat.cast_nonneg k)).trans_eq (by ring)
    exact hsum_le.trans ((Finset.sum_mul ..).symm.trans_le (by rw [hw_sum, one_mul]; exact hkB))
  by_contra hall
  push Not at hall
  have hstrict_each : ∀ y : ↥(B : Set V),
      w y * (eCount y : ℝ) + w y ≤
        w y * ((k : ℝ) * ((A'.card : ℝ) + ((B' y).card : ℝ))) := fun y ↦ by
    have hnat : eCount y + 1 ≤ k * (A'.card + (B' y).card) := hall y.1 y.2
    have hreal : (eCount y : ℝ) + 1 ≤ (k : ℝ) * ((A'.card : ℝ) + ((B' y).card : ℝ)) := by
      exact_mod_cast hnat
    linarith [mul_le_mul_of_nonneg_left hreal (hw_nonneg y)]
  have hsum_strict := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦ hstrict_each y
  rw [Finset.sum_add_distrib, hw_sum] at hsum_strict
  linarith

/-- Disjoint bipartite cross-edges in `A'' ×ˢ B''` inject into
`#(G.induce (A'' ∪ B'')).edgeFinset`. -/
private lemma sum_bipartite_filter_le_card_edgeFinset_induce {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A'' B'' : Finset V} (hdisj : Disjoint A'' B'') :
    (∑ a ∈ A'', #(B''.filter fun b ↦ G.Adj a b)) ≤
      #(G.induce ((A'' ∪ B'' : Finset V) : Set V)).edgeFinset := by
  let P : Finset (V × V) := (A'' ×ˢ B'').filter fun p ↦ G.Adj p.1 p.2
  have hP_card : P.card = ∑ a ∈ A'', #(B''.filter fun b ↦ G.Adj a b) := by
    rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
  let f : {p // p ∈ P} → Sym2 ↥((A'' ∪ B'' : Finset V) : Set V) := fun q ↦
    s(⟨q.1.1, Finset.mem_union_left B'' (Finset.mem_product.mp (Finset.mem_filter.mp q.2).1).1⟩,
      ⟨q.1.2, Finset.mem_union_right A'' (Finset.mem_product.mp (Finset.mem_filter.mp q.2).1).2⟩)
  have hf_mem : ∀ q ∈ P.attach, f q ∈ (G.induce ((A'' ∪ B'' : Finset V) : Set V)).edgeFinset :=
    fun q _ ↦ mem_edgeFinset.mpr (induce_adj.mpr (Finset.mem_filter.mp q.2).2)
  have hf_inj : Set.InjOn f (P.attach : Set {p // p ∈ P}) := fun q₁ _ q₂ _ heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h12, _⟩
    · exact Subtype.ext (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))
    · have hval : q₁.1.1 = q₂.1.2 := congrArg Subtype.val h12
      exact (Finset.disjoint_left.mp hdisj
        (Finset.mem_product.mp (Finset.mem_filter.mp q₁.2).1).1
        (hval ▸ (Finset.mem_product.mp (Finset.mem_filter.mp q₂.2).1).2)).elim
  rw [← hP_card, ← Finset.card_attach]
  exact Finset.card_le_card_of_injOn f hf_mem hf_inj

/-- For every positive integer `k`, every simple graph `G : SimpleGraph V` on an arbitrary vertex
type `V` with `12 * k ≤ G.degeneracy`, and every tournament `T : Digraph V`, there exist two
vertices `x, y : V` whose joint out-neighborhood `T.outImage {x, y}` induces a subgraph of `G` with
degeneracy at least `k - 1`. -/
theorem exists_pair_degeneracy_induce_outImage_ge {V : Type*} {G : SimpleGraph V}
    {T : Digraph V} {k : ℕ} (hk : 1 ≤ k) (hdeg : 12 * k ≤ G.degeneracy)
    (hT : T.IsTournament) :
    ∃ x y : V, k - 1 ≤ (G.induce (T.outImage {x, y})).degeneracy := by
  classical
  have hdeg_pos : 0 < G.degeneracy := by omega
  have hset_ne : {d : ℕ | G.IsSubgraphDegenerate d}.Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [G.degeneracy_def, hempty, Nat.sInf_empty] at hdeg_pos; omega
  obtain ⟨d₀, hd₀⟩ := hset_ne
  have hnot_deg : ¬ G.IsSubgraphDegenerate (12 * k - 1) :=
    fun hsub ↦ by have := hsub.degeneracy_le; omega
  rw [isSubgraphDegenerate_iff] at hnot_deg; push Not at hnot_deg
  obtain ⟨S₀, hS₀_fin, hS₀_ne, hS₀_deg⟩ := hnot_deg
  by_cases hk1 : k = 1
  · obtain ⟨x, -⟩ := hS₀_ne; exact ⟨x, x, by simp [hk1]⟩
  have hk2 : 2 ≤ k := by omega
  let S : Finset V := hS₀_fin.toFinset
  have hS_deg : ∀ v ∈ S, 2 * (6 * k) ≤ #(S.filter fun w ↦ G.Adj v w) := fun v hv ↦ by
    have hlt := hS₀_deg v (hS₀_fin.mem_toFinset.mp hv)
    have hnc : #(S.filter fun w ↦ G.Adj v w) = {w ∈ S₀ | G.Adj v w}.ncard := by
      rw [← Set.ncard_coe_finset]; congr 1; ext w; simp [S]
    omega
  obtain ⟨A, B, hdisj, hBA_card, hA_ge, hB_ge, hsideA⟩ :=
    exists_bipartite_finsets_min_cut_degree (by omega) (by simpa [S] using hS₀_ne) hS_deg
  have _ : Nonempty ↥(A : Set V) := (Finset.card_pos.mp (by omega : 0 < A.card)).coe_sort
  obtain ⟨x₀, hx₀⟩ := (hT.induce (A : Set V)).exists_two_mul_ncard_closedOutNeighborhood_ge
  let x : V := x₀.1
  let A' : Finset V := A.filter fun a ↦ a = x ∨ T.Adj x a
  have hxA' : x ∈ A' := Finset.mem_filter.mpr ⟨x₀.2, .inl rfl⟩
  have hA'_sub : A' ⊆ A := Finset.filter_subset _ A
  have hA_le_two_A' : A.card ≤ 2 * A'.card := by
    have himg : (A' : Set V) = Subtype.val '' (T.induce (A : Set V)).closedOutNeighborhood x₀ := by
      ext a; simp only [A', Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe, Set.mem_image,
        Digraph.mem_closedOutNeighborhood_iff, Subtype.exists, Digraph.induce_adj]
      exact ⟨fun ⟨ha, h⟩ ↦ ⟨a, ha, h.elim (fun heq ↦ .inl (Subtype.ext heq)) .inr, rfl⟩,
        fun ⟨_, ha, h, rfl⟩ ↦ ⟨ha, h.elim (fun heq ↦ .inl (congrArg Subtype.val heq)) .inr⟩⟩
    have hnc : ((T.induce (A : Set V)).closedOutNeighborhood x₀).ncard = A'.card := by
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective, ← himg, Set.ncard_coe_finset]
    simpa [Fintype.card_coe, hnc] using hx₀
  obtain ⟨y, hyB, hy_edges⟩ := exists_closedOut_bipartite_edges_ge hT
    (Finset.card_pos.mp (by omega)) (hBA_card.trans hA_le_two_A') fun a ha ↦ hsideA a (hA'_sub ha)
  let B' : Finset V := B.filter fun b ↦ b = y ∨ T.Adj y b
  have hyB' : y ∈ B' := Finset.mem_filter.mpr ⟨hyB, .inl rfl⟩
  have hB'_edges : k * (A'.card + B'.card) ≤ ∑ a ∈ A', #(B'.filter fun b ↦ G.Adj a b) := hy_edges
  let A'' : Finset V := A'.erase x; let B'' : Finset V := B'.erase y; let U₀ : Finset V := A'' ∪ B''
  have hdisj_U : Disjoint A'' B'' := hdisj.mono ((Finset.erase_subset x A').trans hA'_sub)
    ((Finset.erase_subset y B').trans (Finset.filter_subset _ B))
  have hcard_A'' : A''.card = A'.card - 1 := Finset.card_erase_of_mem hxA'
  have hcard_B'' : B''.card = B'.card - 1 := Finset.card_erase_of_mem hyB'
  have hcard_U₀ : U₀.card = A''.card + B''.card := Finset.card_union_of_disjoint hdisj_U
  have hB'_pos : 1 ≤ B'.card := Finset.one_le_card.mpr ⟨y, hyB'⟩
  have hdrop : ∑ a ∈ A', #(B'.filter fun b ↦ G.Adj a b) ≤
      B'.card + (A''.card + ∑ a ∈ A'', #(B''.filter fun b ↦ G.Adj a b)) := by
    rw [← Finset.add_sum_erase A' (fun a ↦ #(B'.filter fun b ↦ G.Adj a b)) hxA']
    refine add_le_add (Finset.card_filter_le _ _) ?_
    have hstep : ∀ a ∈ A'',
        #(B'.filter fun b ↦ G.Adj a b) ≤ 1 + #(B''.filter fun b ↦ G.Adj a b) := fun a _ ↦ by
      have hsub : B'.filter (fun b ↦ G.Adj a b) ⊆ insert y (B''.filter fun b ↦ G.Adj a b) :=
        fun b hb ↦ by
          obtain ⟨hbB', hadj⟩ := Finset.mem_filter.mp hb
          by_cases hby : b = y
          · subst hby; exact Finset.mem_insert_self b _
          · exact Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hby, hbB'⟩, hadj⟩)
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le y _).trans_eq (add_comm _ _))
    exact (Finset.sum_le_sum hstep).trans_eq (by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one])
  have hmul_split : (k - 2) * (A'.card + B'.card) + 2 * (A'.card + B'.card) =
      k * (A'.card + B'.card) := by rw [← Nat.add_mul, show k - 2 + 2 = k by omega]
  have hmul_mono : (k - 2) * (U₀.card - 1) ≤ (k - 2) * (A'.card + B'.card) :=
    Nat.mul_le_mul_left (k - 2) (by omega)
  have hbip : (∑ a ∈ A'', #(B''.filter fun b ↦ G.Adj a b)) ≤ #(G.induce (U₀ : Set V)).edgeFinset :=
    sum_bipartite_filter_le_card_edgeFinset_induce (G := G) hdisj_U
  have hedge_strict : (k - 2) * (U₀.card - 1) < #(G.induce (U₀ : Set V)).edgeFinset := by omega
  have hU₀_sub : (U₀ : Set V) ⊆ T.outImage {x, y} := fun u hu ↦ by
    rcases Finset.mem_union.mp hu with huA'' | huB''
    · obtain ⟨hux, huA'⟩ := Finset.mem_erase.mp huA''
      exact ⟨x, Set.mem_insert x {y}, (Finset.mem_filter.mp huA').2.resolve_left hux⟩
    · obtain ⟨huy, huB'⟩ := Finset.mem_erase.mp huB''
      exact ⟨y, Set.mem_insert_of_mem x (Set.mem_singleton y),
        (Finset.mem_filter.mp huB').2.resolve_left huy⟩
  refine ⟨x, y, ?_⟩
  rw [degeneracy_def]
  refine le_csInf ⟨d₀, hd₀.induce (T.outImage {x, y})⟩ fun d hd ↦ ?_
  by_contra hd_lt
  have hU₀_deg : (G.induce (U₀ : Set V)).IsSubgraphDegenerate (k - 2) :=
    (hd.mono (by omega : d ≤ k - 2)).of_embedding (G.induceHomOfLE hU₀_sub)
  have hedge_le := hU₀_deg.isDegenerate.card_edgeFinset_le_mul_sub_one
  have hcard_coe : Fintype.card ↥(U₀ : Set V) = U₀.card := Fintype.card_coe U₀
  rw [hcard_coe] at hedge_le; omega

/-- Union-of-out-neighborhoods form: for every positive integer `k`, every simple graph
`G : SimpleGraph V` with `12 * k ≤ G.degeneracy`, and every tournament `T : Digraph V`, there exist
two vertices `x, y : V` such that `G.induce (T.outNeighborSet x ∪ T.outNeighborSet y)` has
degeneracy at least `k - 1`. -/
theorem exists_pair_degeneracy_induce_outNeighborSet_union_ge {V : Type*} {G : SimpleGraph V}
    {T : Digraph V} {k : ℕ} (hk : 1 ≤ k) (hdeg : 12 * k ≤ G.degeneracy)
    (hT : T.IsTournament) :
    ∃ x y : V, k - 1 ≤ (G.induce (T.outNeighborSet x ∪ T.outNeighborSet y)).degeneracy := by
  obtain ⟨x, y, hxy⟩ := exists_pair_degeneracy_induce_outImage_ge hk hdeg hT
  have hout : T.outImage ({x, y} : Set V) = T.outNeighborSet x ∪ T.outNeighborSet y := by
    rw [Set.insert_eq, T.outImage_union, T.outImage_singleton, T.outImage_singleton]
  exact ⟨x, y, hout ▸ hxy⟩

end TwoVertexDegeneracy

/-! ### 3. Concrete Intended-Domain Witnesses -/

section Witnesses

/-- Concrete non-degenerate witness on the `3`-dimensional hypercube (`8` vertices):
`SimpleGraph.hypercubeGraph 3` is `3`-regular of degeneracy `3` (hence contains cycles), while
`Papers.arxiv_2305_15585.hypercubeForestTournament 3` is a tournament on `Fin 3 → Bool` in which
every closed out-neighborhood and every closed in-neighborhood induces an acyclic forest of
degeneracy at most `1`. -/
theorem hypercubeForestTournament_three_witness :
    (hypercubeGraph 3).IsRegularOfDegree 3 ∧
      (hypercubeGraph 3).degeneracy = 3 ∧
      ¬ (hypercubeGraph 3).IsAcyclic ∧
      (hypercubeForestTournament 3).IsTournament ∧
      ∀ v : Fin 3 → Bool,
        ((hypercubeGraph 3).induce
          ((hypercubeForestTournament 3).closedOutNeighborhood v)).IsAcyclic ∧
        ((hypercubeGraph 3).induce
          ((hypercubeForestTournament 3).closedInNeighborhood v)).IsAcyclic ∧
        ((hypercubeGraph 3).induce
          ((hypercubeForestTournament 3).outNeighborSet v)).degeneracy ≤ 1 := by
  have hdeg : (hypercubeGraph 3).degeneracy = 3 := degeneracy_hypercubeGraph 3
  have hnot_acyc : ¬ (hypercubeGraph 3).IsAcyclic := by
    rw [← degeneracy_le_one_iff_isAcyclic, hdeg]; omega
  refine ⟨isRegularOfDegree_hypercubeGraph 3, hdeg, hnot_acyc,
    isTournament_hypercubeForestTournament 3, fun v ↦ ?_⟩
  obtain ⟨hout, hin⟩ := isAcyclic_induce_closedNeighborhood_hypercubeForestTournament 3 v
  exact ⟨hout, hin, degeneracy_induce_outNeighborSet_hypercubeForestTournament_le_one 3 v⟩

/-- Concrete non-degenerate intended-domain witness for
`exists_pair_degeneracy_induce_outImage_ge` on `Fin 25` (`k = 2`): the complete graph
`⊤ : SimpleGraph (Fin 25)` has degeneracy `24 = 12 * 2`, `Digraph.ofLinearOrder` is a tournament on
`Fin 25`, and for *every* tournament `T` on `Fin 25` there exist two vertices `x, y : Fin 25` whose
joint out-neighborhood induces a subgraph of positive degeneracy (`1 ≤ ...`). -/
theorem exists_fin_twenty_five_pair_degeneracy_witness :
    (⊤ : SimpleGraph (Fin 25)).degeneracy = 24 ∧
      12 * 2 ≤ (⊤ : SimpleGraph (Fin 25)).degeneracy ∧
      (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin 25))).IsTournament ∧
      ∀ T : Digraph (Fin 25), T.IsTournament →
        ∃ x y : Fin 25,
          1 ≤ ((⊤ : SimpleGraph (Fin 25)).induce (T.outImage {x, y})).degeneracy := by
  have hdeg : (⊤ : SimpleGraph (Fin 25)).degeneracy = 24 := by
    rw [degeneracy_top_of_finite, Nat.card_fin]
  refine ⟨hdeg, by omega, Digraph.isTournament_ofLinearOrder _, fun T hT ↦ ?_⟩
  simpa using exists_pair_degeneracy_induce_outImage_ge (G := (⊤ : SimpleGraph (Fin 25)))
    (k := 2) (by omega) (by omega) hT

end Witnesses

end Papers.arxiv_2305_15585
