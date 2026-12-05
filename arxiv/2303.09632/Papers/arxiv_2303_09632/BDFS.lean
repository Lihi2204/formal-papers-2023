module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loïc Crombez, Guilherme D. da Fonseca,
   Florian Fontan, Yan Gerard, Aldo Gonzalez-Lorenzo, Pascal Lafourcade, Luc Libralesso,
   Benjamin Momège, Jack Spalding-Jamieson, Brandon Zhang, Da Wei Zheng, "Conflict Optimization
   for Binary CSP Applied to Minimum Partition into Plane Subgraphs and Graph Coloring",
   arXiv:2303.09632, https://arxiv.org/abs/2303.09632. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2303_09632.GraphColoringOpt

import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Nodup

/-!
# Bounded Depth-First Search (BDFS) Local Recoloring

Formalizes Section 5 Option (e) (`main.tex:372-379`) of `arXiv:2303.09632`: the Bounded
Depth-First Search (BDFS) local recoloring routine with adjacency bound $a_{\max}$ and search
depth $d$.

## Main definitions

* `Papers.arxiv_2303_09632.ListChain`: sequential relational chaining over a list of targets.
* `Papers.arxiv_2303_09632.BDFSRecolors`: order-independent specification of depth-$d$,
  adjacency-bound-$a_{\max}$ BDFS recoloring of a vertex $v$ while keeping a locked ancestor set
  unchanged.
* `Papers.arxiv_2303_09632.bdfsSearch`: executable, structurally terminating BDFS search
  parameterized by a deterministic vertex scan list `verts`.

## Main results

* `Papers.arxiv_2303_09632.bdfsRecolors_spec`: every BDFS recoloring removes $v$ from the
  conflict set $S$ without pushing any other vertex into $S$ (`P'.conflictFinset =
  P.conflictFinset.erase v`), preserves all locked vertices, and only modifies vertices within
  graph walk distance $\le d$ of $v$.
* `Papers.arxiv_2303_09632.bdfsRecolors_card_conflictFinset`: BDFS strictly reduces $|S|$
  by `1`.
* `Papers.arxiv_2303_09632.bdfsRecolors_changed_edist_le`: every vertex whose color changes
  satisfies `G.edist v w ≤ d`.
* `Papers.arxiv_2303_09632.bdfsRecolors_mono_depth` and `bdfsRecolors_mono_aMax`: monotonicity
  in depth $d$ and adjacency bound $a_{\max}$.
* `Papers.arxiv_2303_09632.bdfsSearch_sound`: soundness of the executable `bdfsSearch` against
  `BDFSRecolors`.
* `Papers.arxiv_2303_09632.bdfs_pathFive_witness`: concrete `P₅` witness where depths `0` and
  `1` fail (`none`), whereas depth `2` (`aMax = 1`) succeeds and produces a complete valid
  `2`-coloring.
-/

public section

namespace Papers.arxiv_2303_09632

universe u

section BDFSSpec

/-- Sequential chaining of a step relation `R : σ → β → σ → Prop` over a list of elements. -/
inductive ListChain {σ β : Type*} (R : σ → β → σ → Prop) : σ → List β → σ → Prop
  /-- Empty list leaves the state unchanged. -/
  | nil (s : σ) : ListChain R s [] s
  /-- One step followed by the remaining list. -/
  | cons {s₀ s₁ s₂ : σ} {b : β} {bs : List β}
      (hstep : R s₀ b s₁) (hrest : ListChain R s₁ bs s₂) : ListChain R s₀ (b :: bs) s₂

/-- Monotonicity of `ListChain` under implication of step relations. -/
theorem ListChain.imp {σ β : Type*} {R₁ R₂ : σ → β → σ → Prop}
    (himp : ∀ s b s', R₁ s b s' → R₂ s b s') {s s' : σ} {bs : List β}
    (h : ListChain R₁ s bs s') : ListChain R₂ s bs s' := by
  induction h with
  | nil s => exact ListChain.nil s
  | cons hstep _ ih => exact ListChain.cons (himp _ _ _ hstep) ih

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- **Order-independent specification of Bounded Depth-First Search (BDFS)** (`main.tex:372-379`):
with adjacency bound `aMax` and depth `d`, `BDFSRecolors G aMax d locked P v P'` holds when:
- there exists a color class `c` with no neighbor of `v` and `P' = P.insertVertex v c` (valid at
  any depth `d ≥ 0`), or
- `d = d' + 1` and there exists a color class `c` with at most `aMax` neighbors of `v`, none in
  `locked`, such that placing `v` in color `c`, locking `v`, and sequentially recoloring all
  displaced neighbors at depth `d'` yields `P'`. -/
def BDFSRecolors {k : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (aMax : ℕ) :
    (d : ℕ) → Finset V → PartialColoring G (Fin k) → V → PartialColoring G (Fin k) → Prop
  | 0, _, P, v, P' =>
      ∃ c : Fin k, P.adjInColorClass v c = ∅ ∧ P' = P.insertVertex v c
  | d + 1, locked, P, v, P' =>
      (∃ c : Fin k, P.adjInColorClass v c = ∅ ∧ P' = P.insertVertex v c) ∨
      (∃ c : Fin k, (P.adjInColorClass v c).card ≤ aMax ∧
        Disjoint (P.adjInColorClass v c) locked ∧
        ∃ us : List V, us.Nodup ∧ (∀ u : V, u ∈ us ↔ u ∈ P.adjInColorClass v c) ∧
          ListChain (fun Q u Q' ↦ BDFSRecolors G aMax d (insert v locked) Q u Q')
            (P.insertVertex v c) us P')

/-- Depth-`0` BDFS succeeds iff there is a color class containing no neighbor of `v`. -/
theorem bdfsRecolors_zero_iff {k : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (aMax : ℕ)
    (locked : Finset V) (P : PartialColoring G (Fin k)) (v : V)
    (P' : PartialColoring G (Fin k)) :
    BDFSRecolors G aMax 0 locked P v P' ↔
      ∃ c : Fin k, P.adjInColorClass v c = ∅ ∧ P' = P.insertVertex v c :=
  Iff.rfl

/-- BDFS reachability is monotone in the search depth `d`. -/
theorem bdfsRecolors_mono_depth {k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] {aMax : ℕ} :
    ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ →
      ∀ {locked : Finset V} {P : PartialColoring G (Fin k)} {v : V}
        {P' : PartialColoring G (Fin k)},
        BDFSRecolors G aMax d₁ locked P v P' → BDFSRecolors G aMax d₂ locked P v P'
  | 0, 0, _, _, _, _, _, h => h
  | 0, d₂ + 1, _, _, _, _, _, h => Or.inl h
  | d₁ + 1, 0, hle, _, _, _, _, _ => absurd hle (by omega)
  | d₁ + 1, d₂ + 1, hle, _, _, _, _, h => by
      rcases h with hdirect | ⟨c, hcard, hdisj, us, hnodup, hmem, hchain⟩
      · exact Or.inl hdirect
      · refine Or.inr ⟨c, hcard, hdisj, us, hnodup, hmem, ?_⟩
        exact hchain.imp fun Q u Q' hrec ↦
          bdfsRecolors_mono_depth (Nat.le_of_succ_le_succ hle) hrec

/-- BDFS reachability is monotone in the adjacency bound `aMax`. -/
theorem bdfsRecolors_mono_aMax {k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {a₁ a₂ : ℕ} (hle : a₁ ≤ a₂) :
    ∀ {d : ℕ} {locked : Finset V} {P : PartialColoring G (Fin k)} {v : V}
      {P' : PartialColoring G (Fin k)},
      BDFSRecolors G a₁ d locked P v P' → BDFSRecolors G a₂ d locked P v P'
  | 0, _, _, _, _, h => h
  | d + 1, _, _, _, _, h => by
      rcases h with hdirect | ⟨c, hcard, hdisj, us, hnodup, hmem, hchain⟩
      · exact Or.inl hdirect
      · refine Or.inr ⟨c, hcard.trans hle, hdisj, us, hnodup, hmem, ?_⟩
        exact hchain.imp fun Q u Q' hrec ↦ bdfsRecolors_mono_aMax hle hrec

/-- Helper invariant for direct conflict-free insertion. -/
private lemma bdfs_direct_spec {k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {locked : Finset V} {P : PartialColoring G (Fin k)} {v : V} {c : Fin k}
    (hvnotlocked : v ∉ locked) (hfree : P.adjInColorClass v c = ∅) :
    (P.insertVertex v c).conflictFinset = P.conflictFinset.erase v ∧
    (∀ w ∈ locked, (P.insertVertex v c).color w = P.color w) ∧
    (∀ w : V, (P.insertVertex v c).color w ≠ P.color w → ∃ p : G.Walk v w, p.length ≤ 0) := by
  have hnoAdj : ∀ u : V, ¬ (G.Adj u v ∧ P.color u = some c) := by
    intro u ⟨hadj, hcol⟩
    have hmem : u ∈ P.adjInColorClass v c := (P.mem_adjInColorClass_iff v c u).mpr ⟨hcol, hadj⟩
    rw [hfree] at hmem
    exact Finset.notMem_empty u hmem
  refine ⟨?_, ?_, ?_⟩
  · rw [P.conflictFinset_insertVertex v c, hfree, Finset.union_empty]
  · intro w hw
    have hwv : w ≠ v := fun heq ↦ hvnotlocked (heq ▸ hw)
    rw [P.insertVertex_of_ne hwv c]
    simp [hnoAdj w]
  · intro w hne
    by_cases hwv : w = v
    · subst hwv
      exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
    · rw [P.insertVertex_of_ne hwv c] at hne
      simp [hnoAdj w] at hne

/-- Helper invariant for sequential chaining of BDFS steps across a duplicate-free list `us`. -/
private lemma bdfs_chain_spec {k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] {aMax d : ℕ}
    {locked₁ : Finset V}
    (ih : ∀ {locked : Finset V} {P : PartialColoring G (Fin k)} {v : V}
        {P' : PartialColoring G (Fin k)},
        BDFSRecolors G aMax d locked P v P' → P.color v = none → v ∉ locked →
        P'.conflictFinset = P.conflictFinset.erase v ∧
        (∀ w ∈ locked, P'.color w = P.color w) ∧
        (∀ w : V, P'.color w ≠ P.color w → ∃ p : G.Walk v w, p.length ≤ d))
    {us : List V} {Q Q' : PartialColoring G (Fin k)}
    (hchain : ListChain (fun A u B ↦ BDFSRecolors G aMax d locked₁ A u B) Q us Q')
    (hnodup : us.Nodup)
    (huncol : ∀ u ∈ us, u ∈ Q.conflictFinset)
    (hunlock : ∀ u ∈ us, u ∉ locked₁) :
    Q'.conflictFinset = Q.conflictFinset \ us.toFinset ∧
    (∀ w ∈ locked₁, Q'.color w = Q.color w) ∧
    (∀ w : V, Q'.color w ≠ Q.color w → ∃ u ∈ us, ∃ p : G.Walk u w, p.length ≤ d) := by
  induction hchain with
  | nil s =>
    exact ⟨by simp, fun _ _ ↦ rfl, fun _ hne ↦ (hne rfl).elim⟩
  | @cons Q₀ Q₁ Q₂ u rest hstep hrest ih_rest =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hunotrest, hnodup_rest⟩
    have hu_uncol : Q₀.color u = none :=
      (Q₀.mem_conflictFinset u).mp (huncol u (List.mem_cons_self))
    have hu_unlock : u ∉ locked₁ := hunlock u (List.mem_cons_self)
    obtain ⟨hconf₁, hlock₁, hwalk₁⟩ := ih hstep hu_uncol hu_unlock
    have hrest_uncol : ∀ x ∈ rest, x ∈ Q₁.conflictFinset := by
      intro x hx
      rw [hconf₁, Finset.mem_erase]
      exact ⟨fun heq ↦ hunotrest (heq ▸ hx), huncol x (List.mem_cons_of_mem u hx)⟩
    have hrest_unlock : ∀ x ∈ rest, x ∉ locked₁ :=
      fun x hx ↦ hunlock x (List.mem_cons_of_mem u hx)
    obtain ⟨hconf₂, hlock₂, hwalk₂⟩ := ih_rest hnodup_rest hrest_uncol hrest_unlock
    refine ⟨?_, ?_, ?_⟩
    · rw [hconf₂, hconf₁]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase, List.mem_toFinset, List.mem_cons, not_or]
      tauto
    · intro w hw
      exact (hlock₂ w hw).trans (hlock₁ w hw)
    · intro w hne
      by_cases hmid : Q₁.color w = Q₀.color w
      · have hne₂ : Q₂.color w ≠ Q₁.color w := fun h ↦ hne (h.trans hmid)
        obtain ⟨u', hu', p, hp⟩ := hwalk₂ w hne₂
        exact ⟨u', List.mem_cons_of_mem u hu', p, hp⟩
      · obtain ⟨p, hp⟩ := hwalk₁ w hmid
        exact ⟨u, List.mem_cons_self, p, hp⟩

/-- **Main BDFS Soundness and Bounded-Distance Theorem** (`main.tex:372-379`):
whenever `BDFSRecolors G aMax d locked P v P'` holds for an uncolored unlocked vertex `v`:
1. `P'.conflictFinset = P.conflictFinset.erase v` (`v` is colored, every previously colored
   vertex stays colored, and zero vertices enter `S`),
2. every locked vertex preserves its color, and
3. every vertex whose color changes lies within walk distance `≤ d` of `v`. -/
theorem bdfsRecolors_spec {k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] {aMax : ℕ} :
    ∀ {d : ℕ} {locked : Finset V} {P : PartialColoring G (Fin k)} {v : V}
      {P' : PartialColoring G (Fin k)},
      BDFSRecolors G aMax d locked P v P' → P.color v = none → v ∉ locked →
      P'.conflictFinset = P.conflictFinset.erase v ∧
      (∀ w ∈ locked, P'.color w = P.color w) ∧
      (∀ w : V, P'.color w ≠ P.color w → ∃ p : G.Walk v w, p.length ≤ d)
  | 0, locked, P, v, P', h, _, hvnotlocked => by
      rcases h with ⟨c, hfree, rfl⟩
      exact bdfs_direct_spec hvnotlocked hfree
  | d + 1, locked, P, v, P', h, _, hvnotlocked => by
      rcases h with ⟨c, hfree, rfl⟩ | ⟨c, _, hdisj, us, hnodup, hmem, hchain⟩
      · obtain ⟨hconf, hlock, hwalk⟩ := bdfs_direct_spec hvnotlocked hfree
        exact ⟨hconf, hlock, fun w hw ↦
          let ⟨p, hp⟩ := hwalk w hw
          ⟨p, hp.trans (Nat.zero_le _)⟩⟩
      · let P₁ := P.insertVertex v c
        have hP₁conf : P₁.conflictFinset = P.conflictFinset.erase v ∪ P.adjInColorClass v c :=
          P.conflictFinset_insertVertex v c
        have hdisj_conf : Disjoint (P.conflictFinset.erase v) (P.adjInColorClass v c) := by
          rw [Finset.disjoint_left]
          intro u hu₁ hu₂
          have hnone : P.color u = none := (P.mem_conflictFinset u).mp (Finset.mem_erase.mp hu₁).2
          have hsome : P.color u = some c := ((P.mem_adjInColorClass_iff v c u).mp hu₂).1
          rw [hnone] at hsome
          cases hsome
        have huncol : ∀ u ∈ us, u ∈ P₁.conflictFinset := by
          intro u hu
          rw [hP₁conf]
          exact Finset.mem_union_right _ ((hmem u).mp hu)
        have hunlock : ∀ u ∈ us, u ∉ insert v locked := by
          intro u hu hlock
          have hu_adj : u ∈ P.adjInColorClass v c := (hmem u).mp hu
          rcases Finset.mem_insert.mp hlock with rfl | hw
          · exact G.loopless.irrefl u ((P.mem_adjInColorClass_iff u c u).mp hu_adj).2
          · exact Finset.disjoint_left.mp hdisj hu_adj hw
        obtain ⟨hconf, hlock, hwalk⟩ :=
          bdfs_chain_spec (fun hrec hnone hnl ↦ bdfsRecolors_spec hrec hnone hnl)
            hchain hnodup huncol hunlock
        have htoFinset : us.toFinset = P.adjInColorClass v c := by
          ext u
          simp only [List.mem_toFinset]
          exact hmem u
        refine ⟨?_, ?_, ?_⟩
        · rw [hconf, htoFinset, hP₁conf, Finset.union_sdiff_cancel_right hdisj_conf]
        · intro w hw
          have hw_in : w ∈ insert v locked := Finset.mem_insert_of_mem hw
          have hwv : w ≠ v := fun heq ↦ hvnotlocked (heq ▸ hw)
          have hwnotadj : w ∉ P.adjInColorClass v c :=
            fun hadj ↦ Finset.disjoint_left.mp hdisj hadj hw
          rw [hlock w hw_in]
          rw [P.insertVertex_of_ne hwv c]
          split_ifs with hc
          · exact (hwnotadj ((P.mem_adjInColorClass_iff v c w).mpr ⟨hc.2, hc.1⟩)).elim
          · rfl
        · intro w hne
          by_cases hmid : P'.color w = P₁.color w
          · have hne₁ : P₁.color w ≠ P.color w := hmid ▸ hne
            by_cases hwv : w = v
            · subst hwv
              exact ⟨SimpleGraph.Walk.nil, Nat.zero_le _⟩
            · dsimp [P₁] at hne₁
              rw [P.insertVertex_of_ne hwv c] at hne₁
              split_ifs at hne₁ with hc
              · exact ⟨SimpleGraph.Walk.cons hc.1.symm SimpleGraph.Walk.nil, by
                  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]; omega⟩
              · exact (hne₁ rfl).elim
          · obtain ⟨u, hu, p, hp⟩ := hwalk w hmid
            have hadj : G.Adj v u := ((P.mem_adjInColorClass_iff v c u).mp ((hmem u).mp hu)).2.symm
            exact ⟨SimpleGraph.Walk.cons hadj p, by simp only [SimpleGraph.Walk.length_cons]; omega⟩

/-- **Strict conflict-set progress**: a successful BDFS recoloring strictly decreases `|S|` by `1`
without inserting any vertex into `S` (`main.tex:237,374`). -/
theorem bdfsRecolors_card_conflictFinset {k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {aMax d : ℕ} {locked : Finset V} {P P' : PartialColoring G (Fin k)} {v : V}
    (h : BDFSRecolors G aMax d locked P v P') (hv : P.color v = none) (hnl : v ∉ locked) :
    P'.conflictFinset.card + 1 = P.conflictFinset.card := by
  rw [(bdfsRecolors_spec h hv hnl).1]
  exact Finset.card_erase_add_one ((P.mem_conflictFinset v).mpr hv)

/-- **Bounded graph-distance modification**: every vertex whose color changes during a depth-`d`
BDFS recoloring of `v` has extended graph distance at most `d` from `v` (`main.tex:375`). -/
theorem bdfsRecolors_changed_edist_le {k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {aMax d : ℕ} {locked : Finset V} {P P' : PartialColoring G (Fin k)} {v : V}
    (h : BDFSRecolors G aMax d locked P v P') (hv : P.color v = none) (hnl : v ∉ locked)
    {w : V} (hchg : P'.color w ≠ P.color w) :
    G.edist v w ≤ d := by
  obtain ⟨p, hp⟩ := (bdfsRecolors_spec h hv hnl).2.2 w hchg
  exact (SimpleGraph.edist_le p).trans (by exact_mod_cast hp)

end BDFSSpec

section ExecutableBDFS

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Sequential option fold helper for executable BDFS neighbor recoloring. -/
private def foldOption {σ β : Type*} (f : σ → β → Option σ) (s : σ) : List β → Option σ
  | [] => some s
  | b :: bs => match f s b with
    | none => none
    | some s' => foldOption f s' bs

private lemma foldOption_sound {σ β : Type*} {f : σ → β → Option σ} {R : σ → β → σ → Prop}
    (hf : ∀ s b s', f s b = some s' → R s b s') :
    ∀ {s s' : σ} {bs : List β}, foldOption f s bs = some s' → ListChain R s bs s'
  | s, _, [], h => by
      simp only [foldOption, Option.some.injEq] at h
      subst h
      exact ListChain.nil s
  | s, s', b :: bs, h => by
      simp only [foldOption] at h
      cases hfb : f s b with
      | none => rw [hfb] at h; cases h
      | some s₁ =>
        rw [hfb] at h
        exact ListChain.cons (hf s b s₁ hfb) (foldOption_sound hf h)

/-- **Executable BDFS local recoloring algorithm** (`main.tex:377`), structurally recursive on
depth `d`, parameterized by a deterministic vertex scan list `verts : List V`, adjacency bound
`aMax`, and locked ancestor finset `locked`. -/
def bdfsSearch {k : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (verts : List V)
    (aMax : ℕ) : (d : ℕ) → Finset V → PartialColoring G (Fin k) → V →
    Option (PartialColoring G (Fin k))
  | 0, _, P, v =>
      (List.finRange k).findSome? fun c ↦
        if P.adjInColorClass v c = ∅ then some (P.insertVertex v c) else none
  | d + 1, locked, P, v =>
      match (List.finRange k).findSome? fun c ↦
          if P.adjInColorClass v c = ∅ then some (P.insertVertex v c) else none with
      | some P' => some P'
      | none =>
          (List.finRange k).findSome? fun c ↦
            if (P.adjInColorClass v c).card ≤ aMax ∧ Disjoint (P.adjInColorClass v c) locked then
              let us := verts.filter fun u ↦ decide (u ∈ P.adjInColorClass v c)
              foldOption (fun Q u ↦ bdfsSearch G verts aMax d (insert v locked) Q u)
                (P.insertVertex v c) us
            else
              none

/-- **Soundness of executable `bdfsSearch`**: whenever `verts` enumerates `V` without duplicates,
every `some P'` returned by `bdfsSearch` satisfies `BDFSRecolors` (and hence all conflict-set,
locking, and distance invariants of `bdfsRecolors_spec`). -/
theorem bdfsSearch_sound {k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] {verts : List V}
    (hnodup : verts.Nodup) (hcomplete : ∀ u : V, u ∈ verts) {aMax : ℕ} :
    ∀ {d : ℕ} {locked : Finset V} {P P' : PartialColoring G (Fin k)} {v : V},
      bdfsSearch G verts aMax d locked P v = some P' → BDFSRecolors G aMax d locked P v P'
  | 0, _, P, P', v, h => by
      simp only [bdfsSearch, List.findSome?_eq_some_iff] at h
      rcases h with ⟨_, c, _, _, hite, _⟩
      split_ifs at hite with hfree
      exact ⟨c, hfree, (Option.some.inj hite).symm⟩
  | d + 1, locked, P, P', v, h => by
      simp only [bdfsSearch] at h
      cases hdir : (List.finRange k).findSome? (fun c ↦
          if P.adjInColorClass v c = ∅ then some (P.insertVertex v c) else none) with
      | some P₀ =>
        rw [hdir] at h
        have hEq : P₀ = P' := Option.some.inj h
        subst hEq
        rw [List.findSome?_eq_some_iff] at hdir
        rcases hdir with ⟨_, c, _, _, hite, _⟩
        split_ifs at hite with hfree
        exact Or.inl ⟨c, hfree, (Option.some.inj hite).symm⟩
      | none =>
        rw [hdir, List.findSome?_eq_some_iff] at h
        rcases h with ⟨_, c, _, _, hite, _⟩
        split_ifs at hite with hcond
        refine Or.inr ⟨c, hcond.1, hcond.2,
          verts.filter (fun u ↦ decide (u ∈ P.adjInColorClass v c)),
          hnodup.filter _, ?_, ?_⟩
        · intro u
          simp [List.mem_filter, hcomplete u]
        · exact foldOption_sound
            (f := fun Q u ↦ bdfsSearch G verts aMax d (insert v locked) Q u)
            (fun _ _ _ hrec ↦ bdfsSearch_sound hnodup hcomplete hrec) hite

end ExecutableBDFS

section ConcreteWitness

/-- Partial `2`-coloring of `P₅` (`0 - 1 - 2 - 3 - 4`) with `0 ↦ 1, 1 ↦ 0, 2 ↦ none, 3 ↦ 1,
4 ↦ 0`: vertex `2` has neighbors of both colors `0` and `1` whose own neighbors block depth-`1`
recoloring, requiring depth-`2` BDFS. -/
def pathFivePartialColoring : PartialColoring (SimpleGraph.pathGraph 5) (Fin 2) where
  color := ![some 1, some 0, none, some 1, some 0]
  valid u v c := by
    fin_cases u <;> fin_cases v <;> fin_cases c <;> decide

private lemma pathFive_adjInColorClass_2_0 :
    pathFivePartialColoring.adjInColorClass 2 0 = {1} := by
  ext u
  rw [PartialColoring.mem_adjInColorClass_iff, Finset.mem_singleton]
  fin_cases u <;> decide

private lemma pathFive_adjInColorClass_2_1 :
    pathFivePartialColoring.adjInColorClass 2 1 = {3} := by
  ext u
  rw [PartialColoring.mem_adjInColorClass_iff, Finset.mem_singleton]
  fin_cases u <;> decide

private lemma pathFive_insert_2_0_adjInColorClass_1_1 :
    (pathFivePartialColoring.insertVertex 2 0).adjInColorClass 1 1 = {0} := by
  ext u
  rw [PartialColoring.mem_adjInColorClass_iff, Finset.mem_singleton]
  fin_cases u
  · simp [PartialColoring.insertVertex_of_ne, pathFivePartialColoring, SimpleGraph.pathGraph_adj]
  · simp [PartialColoring.insertVertex_of_ne, pathFivePartialColoring, SimpleGraph.pathGraph_adj]
  · simp [PartialColoring.insertVertex_self]
  · simp [PartialColoring.insertVertex_of_ne, pathFivePartialColoring, SimpleGraph.pathGraph_adj]
  · simp [PartialColoring.insertVertex_of_ne, pathFivePartialColoring, SimpleGraph.pathGraph_adj]

private lemma pathFive_insert_2_0_adjInColorClass_1_0 :
    (pathFivePartialColoring.insertVertex 2 0).adjInColorClass 1 0 = {2} := by
  ext u
  rw [PartialColoring.mem_adjInColorClass_iff, Finset.mem_singleton]
  fin_cases u
  · simp [PartialColoring.insertVertex_of_ne, pathFivePartialColoring, SimpleGraph.pathGraph_adj]
  · simp [PartialColoring.insertVertex_of_ne, pathFivePartialColoring, SimpleGraph.pathGraph_adj]
  · simp [PartialColoring.insertVertex_self, SimpleGraph.pathGraph_adj]
  · simp [PartialColoring.insertVertex_of_ne, pathFivePartialColoring, SimpleGraph.pathGraph_adj]
  · simp [PartialColoring.insertVertex_of_ne, pathFivePartialColoring, SimpleGraph.pathGraph_adj]

private lemma pathFive_insert_2_1_adjInColorClass_3_0 :
    (pathFivePartialColoring.insertVertex 2 1).adjInColorClass 3 0 = {4} := by
  ext u
  rw [PartialColoring.mem_adjInColorClass_iff, Finset.mem_singleton]
  fin_cases u
  · simp [PartialColoring.insertVertex_of_ne, pathFivePartialColoring, SimpleGraph.pathGraph_adj]
  · simp [PartialColoring.insertVertex_of_ne, pathFivePartialColoring, SimpleGraph.pathGraph_adj]
  · simp [PartialColoring.insertVertex_self]
  · simp [PartialColoring.insertVertex_of_ne, pathFivePartialColoring, SimpleGraph.pathGraph_adj]
  · simp [PartialColoring.insertVertex_of_ne, pathFivePartialColoring, SimpleGraph.pathGraph_adj]

private lemma pathFive_insert_2_1_adjInColorClass_3_1 :
    (pathFivePartialColoring.insertVertex 2 1).adjInColorClass 3 1 = {2} := by
  ext u
  rw [PartialColoring.mem_adjInColorClass_iff, Finset.mem_singleton]
  fin_cases u
  · simp [PartialColoring.insertVertex_of_ne, pathFivePartialColoring, SimpleGraph.pathGraph_adj]
  · simp [PartialColoring.insertVertex_of_ne, pathFivePartialColoring, SimpleGraph.pathGraph_adj]
  · simp [PartialColoring.insertVertex_self, SimpleGraph.pathGraph_adj]
  · simp [PartialColoring.insertVertex_of_ne, pathFivePartialColoring, SimpleGraph.pathGraph_adj]
  · simp [PartialColoring.insertVertex_of_ne, pathFivePartialColoring, SimpleGraph.pathGraph_adj]

private lemma pathFive_step2_adjInColorClass_0_0 :
    ((pathFivePartialColoring.insertVertex 2 0).insertVertex 1 1).adjInColorClass 0 0 = ∅ := by
  ext u
  rw [PartialColoring.mem_adjInColorClass_iff]
  simp only [Finset.notMem_empty, iff_false, not_and]
  fin_cases u
  · simp
  · simp [PartialColoring.insertVertex_self]
  · simp [SimpleGraph.pathGraph_adj]
  · simp [SimpleGraph.pathGraph_adj]
  · simp [SimpleGraph.pathGraph_adj]

private lemma fin2_cases (c : Fin 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> simp

private lemma pathFive_not_depth0 :
    ¬ ∃ P', BDFSRecolors (SimpleGraph.pathGraph 5) 1 0 ∅ pathFivePartialColoring 2 P' := by
  rintro ⟨P', c, hfree, _⟩
  rcases fin2_cases c with rfl | rfl
  · rw [pathFive_adjInColorClass_2_0] at hfree
    exact Finset.singleton_ne_empty 1 hfree
  · rw [pathFive_adjInColorClass_2_1] at hfree
    exact Finset.singleton_ne_empty 3 hfree

private lemma pathFive_not_depth1 :
    ¬ ∃ P', BDFSRecolors (SimpleGraph.pathGraph 5) 1 1 ∅ pathFivePartialColoring 2 P' := by
  rintro ⟨P', hdir | ⟨c, _, _, us, hnodup, hmem, hchain⟩⟩
  · exact pathFive_not_depth0 ⟨P', hdir⟩
  · rcases fin2_cases c with rfl | rfl
    · have hus : us = [1] := by
        cases us with
        | nil =>
          have h1 := (hmem 1).mpr
            (by rw [pathFive_adjInColorClass_2_0]; exact Finset.mem_singleton_self 1)
          simp at h1
        | cons a rest =>
          have ha : a = 1 := by
            have := (hmem a).mp List.mem_cons_self
            rwa [pathFive_adjInColorClass_2_0, Finset.mem_singleton] at this
          subst ha
          cases rest with
          | nil => rfl
          | cons b _ =>
            have hb : b = 1 := by
              have := (hmem b).mp (List.mem_cons_of_mem 1 List.mem_cons_self)
              rwa [pathFive_adjInColorClass_2_0, Finset.mem_singleton] at this
            subst hb
            exact absurd (List.nodup_cons.mp hnodup).1 (by simp)
      subst hus
      cases hchain with
      | cons hstep _ =>
        rcases hstep with ⟨c', hfree, _⟩
        rcases fin2_cases c' with rfl | rfl
        · rw [pathFive_insert_2_0_adjInColorClass_1_0] at hfree
          exact Finset.singleton_ne_empty 2 hfree
        · rw [pathFive_insert_2_0_adjInColorClass_1_1] at hfree
          exact Finset.singleton_ne_empty 0 hfree
    · have hus : us = [3] := by
        cases us with
        | nil =>
          have h3 := (hmem 3).mpr
            (by rw [pathFive_adjInColorClass_2_1]; exact Finset.mem_singleton_self 3)
          simp at h3
        | cons a rest =>
          have ha : a = 3 := by
            have := (hmem a).mp List.mem_cons_self
            rwa [pathFive_adjInColorClass_2_1, Finset.mem_singleton] at this
          subst ha
          cases rest with
          | nil => rfl
          | cons b _ =>
            have hb : b = 3 := by
              have := (hmem b).mp (List.mem_cons_of_mem 3 List.mem_cons_self)
              rwa [pathFive_adjInColorClass_2_1, Finset.mem_singleton] at this
            subst hb
            exact absurd (List.nodup_cons.mp hnodup).1 (by simp)
      subst hus
      cases hchain with
      | cons hstep _ =>
        rcases hstep with ⟨c', hfree, _⟩
        rcases fin2_cases c' with rfl | rfl
        · rw [pathFive_insert_2_1_adjInColorClass_3_0] at hfree
          exact Finset.singleton_ne_empty 4 hfree
        · rw [pathFive_insert_2_1_adjInColorClass_3_1] at hfree
          exact Finset.singleton_ne_empty 2 hfree

/-- **Concrete multi-depth BDFS witness on `P₅`**:
- at depth `0` and depth `1` (`aMax = 1`), no BDFS recoloring exists (so `bdfsSearch` returns
  `none`),
- at depth `2` (`aMax = 1`), a BDFS recoloring exists (shifting `2 ↦ 0`, `1 ↦ 1`, `0 ↦ 0`) with
  empty conflict set, producing a complete valid `2`-coloring of `P₅`. -/
theorem bdfs_pathFive_witness :
    bdfsSearch (SimpleGraph.pathGraph 5) (List.finRange 5) 1 0 ∅ pathFivePartialColoring 2 = none ∧
    bdfsSearch (SimpleGraph.pathGraph 5) (List.finRange 5) 1 1 ∅ pathFivePartialColoring 2 = none ∧
    ∃ P' : PartialColoring (SimpleGraph.pathGraph 5) (Fin 2),
      BDFSRecolors (SimpleGraph.pathGraph 5) 1 2 ∅ pathFivePartialColoring 2 P' ∧
      P'.conflictSet = ∅ ∧
      ∃ C : (SimpleGraph.pathGraph 5).Coloring (Fin 2), ∀ v : Fin 5, P'.color v = some (C v) := by
  have hd0 : bdfsSearch (SimpleGraph.pathGraph 5) (List.finRange 5) 1 0 ∅
      pathFivePartialColoring 2 = none := by
    cases h : bdfsSearch (SimpleGraph.pathGraph 5) (List.finRange 5) 1 0 ∅
        pathFivePartialColoring 2 with
    | none => rfl
    | some P' =>
      exact (pathFive_not_depth0
        ⟨P', bdfsSearch_sound (List.nodup_finRange 5) List.mem_finRange h⟩).elim
  have hd1 : bdfsSearch (SimpleGraph.pathGraph 5) (List.finRange 5) 1 1 ∅
      pathFivePartialColoring 2 = none := by
    cases h : bdfsSearch (SimpleGraph.pathGraph 5) (List.finRange 5) 1 1 ∅
        pathFivePartialColoring 2 with
    | none => rfl
    | some P' =>
      exact (pathFive_not_depth1
        ⟨P', bdfsSearch_sound (List.nodup_finRange 5) List.mem_finRange h⟩).elim
  let P₁ := pathFivePartialColoring.insertVertex 2 0
  let P₂ := P₁.insertVertex 1 1
  let P₃ := P₂.insertVertex 0 0
  have hstep0 : BDFSRecolors (SimpleGraph.pathGraph 5) 1 0 (insert 1 (insert 2 ∅)) P₂ 0 P₃ :=
    ⟨0, pathFive_step2_adjInColorClass_0_0, rfl⟩
  have hstep1 : BDFSRecolors (SimpleGraph.pathGraph 5) 1 1 (insert 2 ∅) P₁ 1 P₃ := by
    refine Or.inr ⟨1, ?_, ?_, [0], List.nodup_singleton 0, ?_,
      ListChain.cons hstep0 (ListChain.nil P₃)⟩
    · rw [pathFive_insert_2_0_adjInColorClass_1_1]; simp
    · rw [pathFive_insert_2_0_adjInColorClass_1_1]; decide
    · intro u; rw [pathFive_insert_2_0_adjInColorClass_1_1]; simp
  have hstep2 : BDFSRecolors (SimpleGraph.pathGraph 5) 1 2 ∅ pathFivePartialColoring 2 P₃ := by
    refine Or.inr ⟨0, ?_, Finset.disjoint_empty_right _, [1], List.nodup_singleton 1, ?_,
      ListChain.cons hstep1 (ListChain.nil P₃)⟩
    · rw [pathFive_adjInColorClass_2_0]; simp
    · intro u; rw [pathFive_adjInColorClass_2_0]; simp
  have hspec := bdfsRecolors_spec hstep2 (by decide) (Finset.notMem_empty 2)
  have hconf_empty_fin : P₃.conflictFinset = ∅ := by
    rw [hspec.1]
    ext u
    simp only [Finset.mem_erase, PartialColoring.mem_conflictFinset, Finset.notMem_empty,
      iff_false]
    fin_cases u <;> decide
  have hconf_empty : P₃.conflictSet = ∅ := by
    rw [← P₃.coe_conflictFinset, hconf_empty_fin, Finset.coe_empty]
  refine ⟨hd0, hd1, P₃, hstep2, hconf_empty, P₃.toColoring hconf_empty, fun v ↦ ?_⟩
  exact (P₃.some_toColoring hconf_empty v).symm

end ConcreteWitness

end Papers.arxiv_2303_09632
