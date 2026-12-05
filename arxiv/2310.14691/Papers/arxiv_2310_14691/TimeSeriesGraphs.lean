module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles K. Assaad, Emilie Devijver, Eric
   Gaussier, Gregor Gössler, Anouar Meynaoui, "Identifiability of total effects from
   abstractions of time series causal graphs", arXiv:2310.14691,
   https://arxiv.org/abs/2310.14691. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Causal.DSeparation
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle

/-!
# Preliminaries for Causal Time Series Graphs (FTCGs, ESCGs, and SCGs)

Formalizes the causal graph preliminaries of Assaad, Devijver, Gaussier, Gössler, and Meynaoui
(`arXiv:2310.14691`, UAI 2024 camera-ready source `Identification_Summary_UAI24_Camera_Ready.tex`)
on `PaperLib.Statistics.Causal.DSeparation` and
`PaperLib.Combinatorics.Digraph.DirectedPathCycle` under standard Lean axioms.

## Main declarations

- Graph notions: `parSet`, `ancSet`, `descSet`, `IsBidirected`, `IsDirectedCycleThrough`,
  `HasCycleThrough`, `HasCycleGtThrough`, `HasCycleThroughNonPair`, `IsVertexPath`,
  `IsBackdoorPath`, `IsSigmaBlockedEmpty`, `IsSigmaActiveEmpty`.
- Time series causal graphs: `FTCG`, `derivedESCG`, `derivedESCG_isAcyclic`,
  `IsCandidateFTCGOfESCG`, `derivedSCG`, `derivedSCGOfESCG`, `derivedSCGOfESCG_derivedESCG`,
  `IsCandidateFTCGOfSCG`, `FTCG.descendant_proj`, `FTCG.ancestor_proj`.
- Non-vacuity witness: `exampleTwoSeriesFTCG`, `exampleTwoSeriesFTCG_properties`.

## Source correspondence

- `\label{sec:notions}` (`Identification_Summary_UAI24_Camera_Ready.tex:144-241`): graph notions
  and time-series causal graph abstractions.
- Full-time causal graph and Assumptions `\label{ass:cs}`, `\label{ass:Consistency_Time}`
  (`188-206`): `FTCG`.
- Extended summary causal graph `\label{Ext_Summary_G}` (`212-221`): `derivedESCG`,
  `derivedESCG_isAcyclic`, `IsCandidateFTCGOfESCG`.
- Summary causal graph `\label{Summary_G}` (`224-232`): `derivedSCG`, `derivedSCGOfESCG`,
  `derivedSCGOfESCG_derivedESCG`, `IsCandidateFTCGOfSCG`.

## Formalization Notes

None.
-/

public section

open Relation

namespace Papers.arxiv_2310_14691

/-! ### Section 1: Graph Notions on Directed Graphs -/

section GraphNotions
variable {V : Type*}

/-- The parent set $\mathrm{Par}(x, G)$ of `x` in `G`. -/
def parSet (G : Digraph V) (x : V) : Set V := G.inNeighborSet x
/-- Definitional unfolding of `parSet`. -/
theorem parSet_def (G : Digraph V) (x : V) : parSet G x = G.inNeighborSet x := by rfl
/-- Membership characterization for `parSet`. -/
@[simp, grind =] theorem mem_parSet_iff {G : Digraph V} {x u : V} :
    u ∈ parSet G x ↔ G.Adj u x := .rfl

/-- The ancestor set $\mathrm{Anc}(x, G)$ of `x` in `G` (including `x`). -/
def ancSet (G : Digraph V) (x : V) : Set V := G.ancestorSet {x}
/-- Definitional unfolding of `ancSet`. -/
theorem ancSet_def (G : Digraph V) (x : V) : ancSet G x = G.ancestorSet {x} := by rfl
/-- Membership characterization for `ancSet`. -/
@[simp, grind =] theorem mem_ancSet_iff {G : Digraph V} {x u : V} :
    u ∈ ancSet G x ↔ ReflTransGen G.Adj u x := by simp [ancSet]

/-- The descendant set $\mathrm{Desc}(x, G)$ of `x` in `G` (including `x`). -/
def descSet (G : Digraph V) (x : V) : Set V := G.descendantSet {x}
/-- Definitional unfolding of `descSet`. -/
theorem descSet_def (G : Digraph V) (x : V) : descSet G x = G.descendantSet {x} := by rfl
/-- Membership characterization for `descSet`. -/
@[simp, grind =] theorem mem_descSet_iff {G : Digraph V} {x w : V} :
    w ∈ descSet G x ↔ ReflTransGen G.Adj x w := by simp [descSet]

/-- Distinct `x` and `y` form a bidirected edge $x \rightleftarrows y$ in `G`. -/
def IsBidirected (G : Digraph V) (x y : V) : Prop := x ≠ y ∧ G.Adj x y ∧ G.Adj y x
/-- Definitional unfolding of `IsBidirected`. -/
theorem isBidirected_def (G : Digraph V) (x y : V) :
    IsBidirected G x y = (x ≠ y ∧ G.Adj x y ∧ G.Adj y x) := by rfl
/-- Characterization of `IsBidirected`. -/
@[simp, grind =] theorem isBidirected_iff {G : Digraph V} {x y : V} :
    IsBidirected G x y ↔ x ≠ y ∧ G.Adj x y ∧ G.Adj y x := .rfl

/-- A list `c` is a directed cycle through `x` in `G` ($\mathrm{Cycles}(x, G)$). -/
def IsDirectedCycleThrough (G : Digraph V) (x : V) (c : List V) : Prop :=
  G.IsDirectedCycle c ∧ x ∈ c
/-- Definitional unfolding of `IsDirectedCycleThrough`. -/
theorem isDirectedCycleThrough_def (G : Digraph V) (x : V) (c : List V) :
    IsDirectedCycleThrough G x c = (G.IsDirectedCycle c ∧ x ∈ c) := by rfl
/-- Characterization of `IsDirectedCycleThrough`. -/
@[simp, grind =] theorem isDirectedCycleThrough_iff {G : Digraph V} {x : V} {c : List V} :
    IsDirectedCycleThrough G x c ↔ G.IsDirectedCycle c ∧ x ∈ c := .rfl
/-- A singleton `[x]` is a directed cycle through `x` iff `G.Adj x x`. -/
theorem isDirectedCycleThrough_singleton_iff {G : Digraph V} {x : V} :
    IsDirectedCycleThrough G x [x] ↔ G.Adj x x := by
  simp [isDirectedCycleThrough_iff, Digraph.isDirectedCycle_iff]

/-- Existence of a directed cycle through `x` in `G` ($\mathrm{Cycles}(x, G) \neq \emptyset$). -/
def HasCycleThrough (G : Digraph V) (x : V) : Prop := ∃ c, IsDirectedCycleThrough G x c
/-- Definitional unfolding of `HasCycleThrough`. -/
theorem hasCycleThrough_def (G : Digraph V) (x : V) :
    HasCycleThrough G x = ∃ c, IsDirectedCycleThrough G x c := by rfl
/-- Characterization of `HasCycleThrough`. -/
@[simp, grind =] theorem hasCycleThrough_iff {G : Digraph V} {x : V} :
    HasCycleThrough G x ↔ ∃ c, IsDirectedCycleThrough G x c := .rfl

/-- Existence of a directed cycle through `x` of length $\ge 2$ ($\mathrm{Cycles}^>(x, G) \neq
\emptyset$). -/
def HasCycleGtThrough (G : Digraph V) (x : V) : Prop :=
  ∃ c, IsDirectedCycleThrough G x c ∧ 2 ≤ c.length
/-- Definitional unfolding of `HasCycleGtThrough`. -/
theorem hasCycleGtThrough_def (G : Digraph V) (x : V) :
    HasCycleGtThrough G x = ∃ c, IsDirectedCycleThrough G x c ∧ 2 ≤ c.length := by rfl
/-- Characterization of `HasCycleGtThrough`. -/
@[simp, grind =] theorem hasCycleGtThrough_iff {G : Digraph V} {x : V} :
    HasCycleGtThrough G x ↔ ∃ c, IsDirectedCycleThrough G x c ∧ 2 ≤ c.length := .rfl

private lemma reflTransGen_getLast_of_isChain {G : Digraph V} :
    ∀ {L : List V} (hL : L ≠ []), L.IsChain G.Adj →
      ReflTransGen G.Adj (L.head hL) (L.getLast hL)
  | [], hL, _ => (hL rfl).elim
  | [_], _, _ => .refl
  | _ :: b :: t, _, hch => .head (List.isChain_cons_cons.mp hch).1
    (reflTransGen_getLast_of_isChain (List.cons_ne_nil b t) (List.isChain_cons_cons.mp hch).2)

private lemma exists_isDirectedPathFromTo_of_reflTransGen {G : Digraph V} {a b : V}
    (h : ReflTransGen G.Adj a b) : ∃ P : List V, G.IsDirectedPathFromTo P a b := by
  classical
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨[b], G.isDirectedPath_singleton b, rfl, rfl⟩
  | @head u c huc _ ih =>
    obtain ⟨P, hP⟩ := ih
    by_cases hu : u ∈ P
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      refine ⟨P.drop i, hP.1.drop hi, by rw [List.drop_eq_getElem_cons hi]; rfl, ?_⟩
      rw [← List.getLast?_append_of_ne_nil (P.take i) (by simp; omega),
        List.take_append_drop]; exact hP.2.2
    · refine ⟨u :: P, ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨hu, hP.1.nodup⟩, ?_⟩, rfl,
        by rw [List.getLast?_cons_of_ne_nil hP.1.ne_nil]; exact hP.2.2⟩
      rcases P with _ | ⟨p₀, ps⟩; · exact (hP.1.ne_nil rfl).elim
      have hp₀ : p₀ = c := (by simpa using hP.2.1); subst p₀
      exact List.isChain_cons_cons.mpr ⟨huc, hP.1.isChain⟩

private lemma exists_split_first_mem {α : Type*} (S : α → Prop) :
    ∀ (L : List α), (∃ z ∈ L, S z) →
      ∃ L₁ z L₂, L = L₁ ++ z :: L₂ ∧ (∀ u ∈ L₁, ¬ S u) ∧ S z
  | [], ⟨_, hm, _⟩ => (List.not_mem_nil hm).elim
  | a :: t, ⟨z, hz, hSz⟩ => by
    classical
    by_cases ha : S a
    · exact ⟨[], a, t, rfl, fun _ hm ↦ (List.not_mem_nil hm).elim, ha⟩
    · obtain ⟨L₁, z', L₂, rfl, hL₁, hSz'⟩ := exists_split_first_mem S t
        ⟨z, (List.mem_cons.mp hz).resolve_left (fun hza ↦ ha (hza ▸ hSz)), hSz⟩
      exact ⟨a :: L₁, z', L₂, rfl,
        fun u hu ↦ (List.mem_cons.mp hu).elim (fun hua ↦ hua ▸ ha) (hL₁ u), hSz'⟩

private lemma head_rotate_getElem {c : List V} {i : ℕ} (hi : i < c.length)
    (hne : c.rotate i ≠ []) : (c.rotate i).head hne = c[i] := by
  have heq : (c.rotate i).head? = some c[i] := by
    rw [List.rotate_eq_drop_append_take hi.le, List.drop_eq_getElem_cons hi]; rfl
  rw [List.head?_eq_some_head hne] at heq; exact Option.some.inj heq

/-- A vertex `x` lies on a directed cycle in `G` iff `TransGen G.Adj x x`. -/
theorem hasCycleThrough_iff_transGen {G : Digraph V} {x : V} :
    HasCycleThrough G x ↔ TransGen G.Adj x x := by
  constructor
  · rintro ⟨c, hc, hxc⟩; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxc
    have hc' := hc.rotate i; have hhead := head_rotate_getElem hi hc'.ne_nil
    have hreach := reflTransGen_getLast_of_isChain hc'.ne_nil hc'.isChain
    have hclose := hc'.adj_getLast_head; rw [hhead] at hreach hclose
    exact TransGen.tail' hreach hclose
  · intro hxx; obtain ⟨w, hxw, hwx⟩ := TransGen.head'_iff.mp hxx
    obtain ⟨P, hP⟩ := exists_isDirectedPathFromTo_of_reflTransGen hwx
    refine ⟨P, ⟨hP.1.ne_nil, hP.1.nodup, hP.1.isChain, ?_⟩, List.mem_of_getLast? hP.2.2⟩
    rw [show P.getLast hP.1.ne_nil = x by
        simpa [List.getLast?_eq_some_getLast hP.1.ne_nil] using hP.2.2,
      show P.head hP.1.ne_nil = w by simpa [List.head?_eq_some_head hP.1.ne_nil] using hP.2.1]
    exact hxw

/-- A vertex `x` lies on a directed cycle of length at least `2` in `G` iff there exists another
vertex `w ≠ x` mutually reachable with `x` via positive-length directed walks. -/
theorem hasCycleGtThrough_iff_exists_ne_transGen {G : Digraph V} {x : V} :
    HasCycleGtThrough G x ↔ ∃ w, w ≠ x ∧ TransGen G.Adj x w ∧ TransGen G.Adj w x := by
  constructor
  · rintro ⟨c, ⟨hc, hxc⟩, hlen⟩; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxc
    have hc' := hc.rotate i; have hhead := head_rotate_getElem hi hc'.ne_nil
    rcases hce : c.rotate i with _ | ⟨a, _ | ⟨b, t⟩⟩
    · exact (hc'.ne_nil hce).elim
    · simp [← List.length_rotate (l := c) (n := i), hce] at hlen
    · have ha : a = c[i] := by rw [← hhead]; simp [hce]
      subst ha; have hbt_ne : b :: t ≠ [] := List.cons_ne_nil b t
      have hne : (b :: t).getLast hbt_ne ≠ c[i] := fun heq ↦
        (List.nodup_cons.mp (hce ▸ hc'.nodup)).1 (heq ▸ List.getLast_mem hbt_ne)
      obtain ⟨hab, hbt⟩ := List.isChain_cons_cons.mp (hce ▸ hc'.isChain)
      have hclose := hc'.adj_getLast_head
      simp only [hce, List.getLast_cons hbt_ne, List.head_cons] at hclose
      refine ⟨_, hne, TransGen.head' hab (reflTransGen_getLast_of_isChain hbt_ne hbt), ?_⟩
      exact .single hclose
  · rintro ⟨w, hne, hxw, hwx⟩
    obtain ⟨P, hP⟩ := exists_isDirectedPathFromTo_of_reflTransGen hxw.to_reflTransGen
    obtain ⟨Q, hQ⟩ := exists_isDirectedPathFromTo_of_reflTransGen hwx.to_reflTransGen
    rcases P with _ | ⟨p₀, Pt⟩; · exact (hP.1.ne_nil rfl).elim
    have hp₀ : p₀ = x := (by simpa using hP.2.1); subst p₀
    have hQl : Q.getLast hQ.1.ne_nil = x := by
      simpa [List.getLast?_eq_some_getLast hQ.1.ne_nil] using hQ.2.2
    have hQsplit : Q.dropLast ++ [x] = Q := hQl ▸ List.dropLast_append_getLast hQ.1.ne_nil
    have hwM : w ∈ Q.dropLast := by
      have hwQ := List.mem_of_head? hQ.2.1; rw [← hQsplit] at hwQ; simpa [hne] using hwQ
    obtain ⟨L₁, z, L₂, hPt, hL₁, hzM⟩ := exists_split_first_mem (· ∈ Q.dropLast) Pt
      ⟨w, (List.mem_cons.mp (List.mem_of_getLast? hP.2.2)).resolve_left hne, hwM⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hzM
    let Pseg := (x :: L₁) ++ [Q.dropLast[i]]
    have hPseg : G.IsDirectedPathFromTo Pseg x Q.dropLast[i] :=
      ⟨(by simp [Pseg, hPt, List.take_succ_cons, List.take_append] :
          Pseg = (x :: Pt).take (L₁.length + 2)) ▸ hP.1.take (Nat.le_add_left 1 _),
        rfl, List.getLast?_concat⟩
    let M := Q.dropLast.drop i
    have hMcons : M = Q.dropLast[i] :: Q.dropLast.drop (i + 1) := List.drop_eq_getElem_cons hi
    have hMne : M ≠ [] := hMcons ▸ List.cons_ne_nil _ _
    have hiQ : i < Q.length := by have := List.length_dropLast (xs := Q); omega
    have hdrop_eq : Q.drop i = M ++ [x] := by
      have := List.drop_append_of_le_length hi.le (l₂ := [x]); rwa [hQsplit] at this
    have hM : G.IsDirectedPathFromTo M Q.dropLast[i] (M.getLast hMne) :=
      ⟨(by simp [hdrop_eq] : (Q.drop i).take M.length = M) ▸
        (hQ.1.drop hiQ).take (List.length_pos_iff.mpr hMne), by rw [hMcons]; rfl,
        List.getLast?_eq_some_getLast hMne⟩
    have hMx : x ∉ M := by
      have hnd := hQ.1.nodup; rw [← hQsplit] at hnd
      exact fun hx ↦ (List.nodup_append.mp hnd).2.2 x (List.mem_of_mem_drop hx) x
        (List.mem_singleton_self x) rfl
    have hdisj : List.Disjoint Pseg M.tail := by
      intro u huP huM
      simp only [Pseg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at huP
      rcases huP with (rfl | huL₁) | rfl
      · exact hMx (List.mem_of_mem_tail huM)
      · exact hL₁ u huL₁ (List.mem_of_mem_drop (List.mem_of_mem_tail huM))
      · have hMnd := hM.1.nodup; rw [hMcons] at hMnd huM; exact (List.nodup_cons.mp hMnd).1 huM
    have hC := hPseg.append_tail hM hdisj
    refine ⟨Pseg ++ M.tail, ⟨⟨hC.1.ne_nil, hC.1.nodup, hC.1.isChain, ?_⟩,
      List.mem_of_head? hC.2.1⟩, by simp [Pseg]; omega⟩
    rw [show (Pseg ++ M.tail).getLast hC.1.ne_nil = M.getLast hMne by
        simpa [List.getLast?_eq_some_getLast hC.1.ne_nil] using hC.2.2,
      show (Pseg ++ M.tail).head hC.1.ne_nil = x by
        simpa [List.head?_eq_some_head hC.1.ne_nil] using hC.2.1]
    exact (List.isChain_append.mp (hdrop_eq ▸ (hQ.1.drop hiQ).isChain)).2.2 _
      (List.getLast?_eq_some_getLast hMne) _ rfl

/-- Existence of a directed cycle through `y` other than the two-cycle `x ⇄ y`
($\mathrm{Cycles}(y, G) \setminus \{x \rightleftarrows y\} \neq \emptyset$). -/
def HasCycleThroughNonPair (G : Digraph V) (x y : V) : Prop :=
  ∃ c, IsDirectedCycleThrough G y c ∧ c ≠ [y, x] ∧ c ≠ [x, y]
/-- Definitional unfolding of `HasCycleThroughNonPair`. -/
theorem hasCycleThroughNonPair_def (G : Digraph V) (x y : V) :
    HasCycleThroughNonPair G x y =
      ∃ c, IsDirectedCycleThrough G y c ∧ c ≠ [y, x] ∧ c ≠ [x, y] := by rfl
/-- Characterization of `HasCycleThroughNonPair`. -/
@[simp, grind =] theorem hasCycleThroughNonPair_iff {G : Digraph V} {x y : V} :
    HasCycleThroughNonPair G x y ↔
      ∃ c, IsDirectedCycleThrough G y c ∧ c ≠ [y, x] ∧ c ≠ [x, y] := .rfl

/-- A directed cycle `c` through `y` differs from `[y, x]` and `[x, y]` iff `c = [y]` or `c`
contains a vertex distinct from both `x` and `y`. -/
theorem isDirectedCycleThrough_pair_iff {G : Digraph V} {x y : V} {c : List V}
    (hc : IsDirectedCycleThrough G y c) :
    (c ≠ [y, x] ∧ c ≠ [x, y]) ↔ c = [y] ∨ ∃ w ∈ c, w ≠ x ∧ w ≠ y := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, t⟩⟩⟩
    · exact (hc.1.ne_nil rfl).elim
    · exact .inl (by rw [(List.mem_singleton.mp hc.2).symm])
    · have hab : a ≠ b := by simpa [List.nodup_cons] using hc.1.nodup
      rcases List.mem_pair.mp hc.2 with rfl | rfl
      exacts [.inr ⟨b, by simp, fun hbx ↦ h1 (by simp [hbx]), hab.symm⟩,
        .inr ⟨a, by simp, fun hax ↦ h2 (by simp [hax]), hab⟩]
    · refine .inr ?_; by_contra h; push Not at h
      have hnd := hc.1.nodup; simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
      rcases hnd with ⟨⟨hab, had, -⟩, ⟨hbd, -⟩, -⟩
      rcases or_iff_not_imp_left.mpr (h a (by simp)) with rfl | rfl <;>
        rcases or_iff_not_imp_left.mpr (h b (by simp)) with hbx | hby <;>
        rcases or_iff_not_imp_left.mpr (h d (by simp)) with hdx | hdy <;> simp_all
  · rintro (rfl | ⟨w, hw, hwx, hwy⟩)
    exacts [⟨by simp, by simp⟩,
      ⟨by rintro rfl; simp [hwx, hwy] at hw, by rintro rfl; simp [hwx, hwy] at hw⟩]

/-- `HasCycleThroughNonPair G x y` holds iff `y` has a self-loop or belongs to a directed cycle
containing some vertex distinct from both `x` and `y`. -/
theorem hasCycleThroughNonPair_iff_adj_self_or_exists_ne {G : Digraph V} {x y : V} :
    HasCycleThroughNonPair G x y ↔
      G.Adj y y ∨ ∃ c, IsDirectedCycleThrough G y c ∧ ∃ w ∈ c, w ≠ x ∧ w ≠ y := by
  constructor
  · rintro ⟨c, hc, h1, h2⟩
    rcases (isDirectedCycleThrough_pair_iff hc).mp ⟨h1, h2⟩ with rfl | hne
    exacts [.inl (isDirectedCycleThrough_singleton_iff.mp hc), .inr ⟨c, hc, hne⟩]
  · rintro (hyy | ⟨c, hc, hne⟩)
    exacts [⟨[y], isDirectedCycleThrough_singleton_iff.mpr hyy, by simp, by simp⟩,
      ⟨c, hc, (isDirectedCycleThrough_pair_iff hc).mpr (.inr hne)⟩]

/-- A simple undirected vertex-sequence path in `G` from `x` to `y`. -/
def IsVertexPath (G : Digraph V) (x y : V) (l : List V) : Prop :=
  l.Nodup ∧ l.head? = some x ∧ l.getLast? = some y ∧ l.IsChain (fun u v ↦ G.Adj u v ∨ G.Adj v u)
/-- Definitional unfolding of `IsVertexPath`. -/
theorem isVertexPath_def (G : Digraph V) (x y : V) (l : List V) :
    IsVertexPath G x y l = (l.Nodup ∧ l.head? = some x ∧ l.getLast? = some y ∧
      l.IsChain (fun u v ↦ G.Adj u v ∨ G.Adj v u)) := by rfl
/-- Characterization of `IsVertexPath`. -/
@[simp, grind =] theorem isVertexPath_iff {G : Digraph V} {x y : V} {l : List V} :
    IsVertexPath G x y l ↔ l.Nodup ∧ l.head? = some x ∧ l.getLast? = some y ∧
      l.IsChain (fun u v ↦ G.Adj u v ∨ G.Adj v u) := .rfl

/-- A backdoor path from `x` to `y` in `G` starts with an incoming arc `x ← u` (or `x ⇄ u`). -/
def IsBackdoorPath (G : Digraph V) (x y : V) (l : List V) : Prop :=
  IsVertexPath G x y l ∧ ∃ u l', l = x :: u :: l' ∧ G.Adj u x
/-- Definitional unfolding of `IsBackdoorPath`. -/
theorem isBackdoorPath_def (G : Digraph V) (x y : V) (l : List V) :
    IsBackdoorPath G x y l = (IsVertexPath G x y l ∧ ∃ u l', l = x :: u :: l' ∧ G.Adj u x) := by
  rfl
/-- Characterization of `IsBackdoorPath`. -/
@[simp, grind =] theorem isBackdoorPath_iff {G : Digraph V} {x y : V} {l : List V} :
    IsBackdoorPath G x y l ↔ IsVertexPath G x y l ∧ ∃ u l', l = x :: u :: l' ∧ G.Adj u x := .rfl

/-- A path `l` is $\sigma$-blocked by $\emptyset$ in `G` iff it contains an unbidirected collider
triple $l_i \rightarrow l_{i+1} \leftarrow l_{i+2}$. -/
def IsSigmaBlockedEmpty (G : Digraph V) (l : List V) : Prop :=
  ∃ (i : ℕ) (h : i + 2 < l.length),
    G.Adj l[i] l[i + 1] ∧ ¬ G.Adj l[i + 1] l[i] ∧
      G.Adj l[i + 2] l[i + 1] ∧ ¬ G.Adj l[i + 1] l[i + 2]
/-- Definitional unfolding of `IsSigmaBlockedEmpty`. -/
theorem isSigmaBlockedEmpty_def (G : Digraph V) (l : List V) :
    IsSigmaBlockedEmpty G l = ∃ (i : ℕ) (h : i + 2 < l.length),
      G.Adj l[i] l[i + 1] ∧ ¬ G.Adj l[i + 1] l[i] ∧
        G.Adj l[i + 2] l[i + 1] ∧ ¬ G.Adj l[i + 1] l[i + 2] := by rfl
/-- Characterization of `IsSigmaBlockedEmpty`. -/
@[simp, grind =] theorem isSigmaBlockedEmpty_iff {G : Digraph V} {l : List V} :
    IsSigmaBlockedEmpty G l ↔ ∃ (i : ℕ) (h : i + 2 < l.length),
      G.Adj l[i] l[i + 1] ∧ ¬ G.Adj l[i + 1] l[i] ∧
        G.Adj l[i + 2] l[i + 1] ∧ ¬ G.Adj l[i + 1] l[i + 2] := .rfl
/-- No path of length at most `2` is $\sigma$-blocked by $\emptyset$. -/
theorem not_isSigmaBlockedEmpty_of_length_le_two {G : Digraph V} {l : List V}
    (hlen : l.length ≤ 2) : ¬ IsSigmaBlockedEmpty G l := by rintro ⟨i, h, -⟩; omega

/-- A path `l` is $\sigma$-active given $\emptyset$ in `G` iff it is not $\sigma$-blocked by
$\emptyset$. -/
def IsSigmaActiveEmpty (G : Digraph V) (l : List V) : Prop := ¬ IsSigmaBlockedEmpty G l
/-- Definitional unfolding of `IsSigmaActiveEmpty`. -/
theorem isSigmaActiveEmpty_def (G : Digraph V) (l : List V) :
    IsSigmaActiveEmpty G l = ¬ IsSigmaBlockedEmpty G l := by rfl
/-- Characterization of `IsSigmaActiveEmpty`. -/
@[simp, grind =] theorem isSigmaActiveEmpty_iff {G : Digraph V} {l : List V} :
    IsSigmaActiveEmpty G l ↔ ¬ IsSigmaBlockedEmpty G l := .rfl

/-- `[x, y]` is a $\sigma$-active backdoor path given $\emptyset$ iff `x ≠ y` and `G.Adj y x`. -/
theorem isSigmaActiveEmpty_pair {G : Digraph V} {x y : V} :
    (IsBackdoorPath G x y [x, y] ∧ IsSigmaActiveEmpty G [x, y]) ↔ x ≠ y ∧ G.Adj y x := by
  constructor
  · rintro ⟨⟨hvp, u, l', heq, hux⟩, -⟩; cases heq; exact ⟨by simpa using hvp.1, hux⟩
  · rintro ⟨hxy, hyx⟩
    refine ⟨⟨⟨by simp [hxy], rfl, rfl, ?_⟩, y, [], rfl, hyx⟩,
      not_isSigmaBlockedEmpty_of_length_le_two (by simp)⟩
    exact List.isChain_cons_cons.mpr ⟨.inr hyx, List.isChain_singleton y⟩

end GraphNotions

/-! ### Section 2: Full-Time Causal Graphs, ESCGs, and SCGs -/

section TimeSeriesCausalGraphs
variable {V : Type*}

/-- A **full-time causal graph (FTCG)** over `V` with maximal lag `maxLag`, satisfying acyclicity,
temporal priority, lag bound, and time-shift consistency. -/
@[ext] structure FTCG (V : Type*) where
  /-- Underlying directed graph on temporal vertices `V × ℤ`. -/
  graph : Digraph (V × ℤ)
  /-- Maximal temporal lag $\gamma_{\max}$. -/
  maxLag : ℕ
  /-- Directed acyclicity of `graph`. -/
  acyclic : graph.IsAcyclic
  /-- Temporal priority: every causal arc points weakly forward in time. -/
  temporal_priority : ∀ ⦃u v : V⦄ ⦃t₁ t₂ : ℤ⦄, graph.Adj (u, t₁) (v, t₂) → t₁ ≤ t₂
  /-- Bounded lag: no causal arc spans more than `maxLag` time steps. -/
  lag_le : ∀ ⦃u v : V⦄ ⦃t₁ t₂ : ℤ⦄, graph.Adj (u, t₁) (v, t₂) → t₂ - t₁ ≤ (maxLag : ℤ)
  /-- Consistency throughout time: adjacency is invariant under uniform integer time shifts. -/
  time_consistent :
    ∀ ⦃u v : V⦄ ⦃t₁ t₂ δ : ℤ⦄, graph.Adj (u, t₁) (v, t₂) ↔ graph.Adj (u, t₁ + δ) (v, t₂ + δ)

/-- Time-shift invariance at lag `γ`: `(u, t - γ) → (v, t)` iff `(u, -γ) → (v, 0)`. -/
theorem FTCG.adj_iff_shift (G : FTCG V) (u v : V) (t γ : ℤ) :
    G.graph.Adj (u, t - γ) (v, t) ↔ G.graph.Adj (u, -γ) (v, 0) := by
  simpa [sub_eq_add_neg, add_assoc] using
    G.time_consistent (u := u) (v := v) (t₁ := t - γ) (t₂ := t) (δ := -t)

/-- Positive-integer lag extraction from any arc in an `FTCG`. -/
theorem FTCG.exists_lag_of_adj (G : FTCG V) {u v : V} {t₁ t₂ : ℤ}
    (h : G.graph.Adj (u, t₁) (v, t₂)) :
    ∃ ℓ : ℕ, ℓ ≤ G.maxLag ∧ t₂ - t₁ = (ℓ : ℤ) ∧ G.graph.Adj (u, -(ℓ : ℤ)) (v, 0) := by
  have hle := G.temporal_priority h; have hlag := G.lag_le h
  refine ⟨(t₂ - t₁).toNat, by omega, by omega, ?_⟩
  have hshift := (G.time_consistent (t₁ := t₁) (t₂ := t₂) (δ := -t₂)).mp h
  rwa [show t₁ + -t₂ = -((t₂ - t₁).toNat : ℤ) by omega, add_neg_cancel] at hshift

/-- Temporal monotonicity along reflexive-transitive directed walks in an `FTCG`. -/
theorem FTCG.reachable_temporal (G : FTCG V) {u v : V} {t₁ t₂ : ℤ}
    (h : ReflTransGen G.graph.Adj (u, t₁) (v, t₂)) : t₁ ≤ t₂ := by
  suffices ∀ {a b : V × ℤ}, ReflTransGen G.graph.Adj a b → a.2 ≤ b.2 from this h
  intro a b hab; induction hab with
  | refl => exact le_rfl | @tail _ c _ hbc ih => exact ih.trans (G.temporal_priority hbc)

/-- Every instantaneous arc `(u, t) → (v, t)` in an `FTCG` connects distinct series `u ≠ v`. -/
theorem FTCG.instantaneous_ne (G : FTCG V) {u v : V} {t : ℤ} (h : G.graph.Adj (u, t) (v, t)) :
    u ≠ v := by rintro rfl; exact G.acyclic.isLoopless.not_adj_self (u, t) h

/-- The **extended summary causal graph (ESCG)** of `G` on `V × Bool` (`false` = $t^-$, `true` =
$t$). -/
def derivedESCG (G : FTCG V) : Digraph (V × Bool) where
  Adj a b := (a.2 = true ∧ b.2 = true ∧ G.graph.Adj (a.1, 0) (b.1, 0)) ∨
    (a.2 = false ∧ b.2 = true ∧
      ∃ ℓ : ℕ, 0 < ℓ ∧ ℓ ≤ G.maxLag ∧ G.graph.Adj (a.1, -(ℓ : ℤ)) (b.1, 0))
/-- Definitional unfolding of `derivedESCG`. -/
theorem derivedESCG_def (G : FTCG V) :
    derivedESCG G = ⟨fun a b ↦ (a.2 = true ∧ b.2 = true ∧ G.graph.Adj (a.1, 0) (b.1, 0)) ∨
      (a.2 = false ∧ b.2 = true ∧
        ∃ ℓ : ℕ, 0 < ℓ ∧ ℓ ≤ G.maxLag ∧ G.graph.Adj (a.1, -(ℓ : ℤ)) (b.1, 0))⟩ := by rfl
/-- Adjacency characterization for `derivedESCG`. -/
@[simp, grind =] theorem derivedESCG_adj (G : FTCG V) (a b : V × Bool) :
    (derivedESCG G).Adj a b ↔ (a.2 = true ∧ b.2 = true ∧ G.graph.Adj (a.1, 0) (b.1, 0)) ∨
      (a.2 = false ∧ b.2 = true ∧
        ∃ ℓ : ℕ, 0 < ℓ ∧ ℓ ≤ G.maxLag ∧ G.graph.Adj (a.1, -(ℓ : ℤ)) (b.1, 0)) := .rfl
/-- Present-to-present arcs in `derivedESCG G` coincide with instantaneous arcs at time `0`. -/
theorem derivedESCG_adj_true_true (G : FTCG V) (u v : V) :
    (derivedESCG G).Adj (u, true) (v, true) ↔ G.graph.Adj (u, 0) (v, 0) := by simp
/-- Past-to-present arcs in `derivedESCG G` witness a positive lag `0 < ℓ ≤ G.maxLag`. -/
theorem derivedESCG_adj_false_true (G : FTCG V) (u v : V) :
    (derivedESCG G).Adj (u, false) (v, true) ↔
      ∃ ℓ : ℕ, 0 < ℓ ∧ ℓ ≤ G.maxLag ∧ G.graph.Adj (u, -(ℓ : ℤ)) (v, 0) := by simp

private lemma transGen_derivedESCG_true {G : FTCG V} {a b : V × Bool}
    (h : TransGen (derivedESCG G).Adj a b) (ha : a.2 = true) :
    b.2 = true ∧ TransGen G.graph.Adj (a.1, 0) (b.1, 0) := by
  induction h with
  | @single c hstep =>
    rcases (derivedESCG_adj G a c).mp hstep with ⟨_, hc, hadj⟩ | ⟨haf, _⟩
    exacts [⟨hc, .single hadj⟩, by simp [ha] at haf]
  | @tail c d _ hcd ih =>
    rcases (derivedESCG_adj G c d).mp hcd with ⟨_, hd, hadj⟩ | ⟨hcf, _⟩
    exacts [⟨hd, ih.2.tail hadj⟩, by simp [ih.1] at hcf]

/-- The extended summary causal graph `derivedESCG G` of any `FTCG` is acyclic. -/
theorem derivedESCG_isAcyclic (G : FTCG V) : (derivedESCG G).IsAcyclic := by
  intro a haa; obtain ⟨c, _, hca⟩ := TransGen.tail'_iff.mp haa
  have ha_true : a.2 = true := by
    rcases (derivedESCG_adj G c a).mp hca with ⟨_, ha, _⟩ | ⟨_, ha, _⟩ <;> exact ha
  exact G.acyclic (a.1, 0) (transGen_derivedESCG_true haa ha_true).2

/-- Candidate-FTCG relation for an extended summary causal graph `Ge` with maximal lag `γmax`. -/
def IsCandidateFTCGOfESCG (Ge : Digraph (V × Bool)) (γmax : ℕ) (Gf : FTCG V) : Prop :=
  Gf.maxLag = γmax ∧ derivedESCG Gf = Ge
/-- Definitional unfolding of `IsCandidateFTCGOfESCG`. -/
theorem isCandidateFTCGOfESCG_def (Ge : Digraph (V × Bool)) (γmax : ℕ) (Gf : FTCG V) :
    IsCandidateFTCGOfESCG Ge γmax Gf = (Gf.maxLag = γmax ∧ derivedESCG Gf = Ge) := by rfl
/-- Characterization of `IsCandidateFTCGOfESCG`. -/
@[simp, grind =] theorem isCandidateFTCGOfESCG_iff {Ge : Digraph (V × Bool)} {γmax : ℕ}
    {Gf : FTCG V} :
    IsCandidateFTCGOfESCG Ge γmax Gf ↔ Gf.maxLag = γmax ∧ derivedESCG Gf = Ge := .rfl

/-- The **summary causal graph (SCG)** associated to an FTCG `G`. -/
def derivedSCG (G : FTCG V) : Digraph V where
  Adj u v := ∃ ℓ : ℕ, ℓ ≤ G.maxLag ∧ G.graph.Adj (u, -(ℓ : ℤ)) (v, 0)
/-- Definitional unfolding of `derivedSCG`. -/
theorem derivedSCG_def (G : FTCG V) : derivedSCG G =
    ⟨fun u v ↦ ∃ ℓ : ℕ, ℓ ≤ G.maxLag ∧ G.graph.Adj (u, -(ℓ : ℤ)) (v, 0)⟩ := by rfl
/-- Adjacency characterization for `derivedSCG`. -/
@[simp, grind =] theorem derivedSCG_adj (G : FTCG V) (u v : V) :
    (derivedSCG G).Adj u v ↔
      ∃ ℓ : ℕ, ℓ ≤ G.maxLag ∧ G.graph.Adj (u, -(ℓ : ℤ)) (v, 0) := .rfl

/-- The summary causal graph induced from an extended summary causal graph `Ge`. -/
def derivedSCGOfESCG (Ge : Digraph (V × Bool)) : Digraph V where
  Adj u v := Ge.Adj (u, true) (v, true) ∨ Ge.Adj (u, false) (v, true)
/-- Definitional unfolding of `derivedSCGOfESCG`. -/
theorem derivedSCGOfESCG_def (Ge : Digraph (V × Bool)) : derivedSCGOfESCG Ge =
    ⟨fun u v ↦ Ge.Adj (u, true) (v, true) ∨ Ge.Adj (u, false) (v, true)⟩ := by rfl
/-- Adjacency characterization for `derivedSCGOfESCG`. -/
@[simp, grind =] theorem derivedSCGOfESCG_adj (Ge : Digraph (V × Bool)) (u v : V) :
    (derivedSCGOfESCG Ge).Adj u v ↔
      Ge.Adj (u, true) (v, true) ∨ Ge.Adj (u, false) (v, true) := .rfl

/-- Compatibility between ESCG and SCG derivations: `derivedSCGOfESCG (derivedESCG G)` equals
`derivedSCG G`. -/
theorem derivedSCGOfESCG_derivedESCG (G : FTCG V) :
    derivedSCGOfESCG (derivedESCG G) = derivedSCG G := by
  ext u v; simp only [derivedSCGOfESCG_adj, derivedESCG_adj_true_true,
    derivedESCG_adj_false_true, derivedSCG_adj]
  constructor
  · rintro (h0 | ⟨ℓ, _, hle, hℓ⟩)
    exacts [⟨0, Nat.zero_le _, by simpa using h0⟩, ⟨ℓ, hle, hℓ⟩]
  · rintro ⟨ℓ, hle, hℓ⟩; rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
    exacts [.inl (by simpa using hℓ), .inr ⟨ℓ, hpos, hle, hℓ⟩]

/-- Candidate-FTCG relation for a summary causal graph `Gs` with maximal lag `γmax`. -/
def IsCandidateFTCGOfSCG (Gs : Digraph V) (γmax : ℕ) (Gf : FTCG V) : Prop :=
  Gf.maxLag = γmax ∧ derivedSCG Gf = Gs
/-- Definitional unfolding of `IsCandidateFTCGOfSCG`. -/
theorem isCandidateFTCGOfSCG_def (Gs : Digraph V) (γmax : ℕ) (Gf : FTCG V) :
    IsCandidateFTCGOfSCG Gs γmax Gf = (Gf.maxLag = γmax ∧ derivedSCG Gf = Gs) := by rfl
/-- Characterization of `IsCandidateFTCGOfSCG`. -/
@[simp, grind =] theorem isCandidateFTCGOfSCG_iff {Gs : Digraph V} {γmax : ℕ} {Gf : FTCG V} :
    IsCandidateFTCGOfSCG Gs γmax Gf ↔ Gf.maxLag = γmax ∧ derivedSCG Gf = Gs := .rfl

/-- Reachability projection to descendants in `derivedSCG G`. -/
theorem FTCG.descendant_proj (G : FTCG V) {u v : V} {t₁ t₂ : ℤ}
    (h : ReflTransGen G.graph.Adj (u, t₁) (v, t₂)) : ReflTransGen (derivedSCG G).Adj u v := by
  suffices ∀ {a b : V × ℤ}, ReflTransGen G.graph.Adj a b →
      ReflTransGen (derivedSCG G).Adj a.1 b.1 from this h
  intro a b hab; induction hab with | refl => exact .refl | @tail _ c _ hbc ih =>
    obtain ⟨ℓ, hle, _, hadj⟩ := G.exists_lag_of_adj hbc; exact ih.tail ⟨ℓ, hle, hadj⟩

/-- Reachability projection to ancestors: if `(u, t₁)` reaches `(v, t₂)` in `G.graph`, then `u`
belongs to `(derivedSCG G).ancestorSet {v}`. -/
theorem FTCG.ancestor_proj (G : FTCG V) {u v : V} {t₁ t₂ : ℤ}
    (h : ReflTransGen G.graph.Adj (u, t₁) (v, t₂)) : u ∈ (derivedSCG G).ancestorSet {v} :=
  Digraph.mem_ancestorSet_iff.mpr ⟨v, rfl, G.descendant_proj h⟩

end TimeSeriesCausalGraphs

/-! ### Section 3: Non-Vacuity Witness -/

section Witness

/-- A concrete `FTCG (Fin 2)` with `maxLag = 1`, instantaneous arc `(0, t) → (1, t)`, and lagged
arc `(1, t) → (0, t + 1)`. -/
def exampleTwoSeriesFTCG : FTCG (Fin 2) where
  graph := ⟨fun a b ↦ (a.1 = 0 ∧ b.1 = 1 ∧ a.2 = b.2) ∨ (a.1 = 1 ∧ b.1 = 0 ∧ b.2 = a.2 + 1)⟩
  maxLag := 1
  acyclic := fun v hv ↦ by
    suffices htr : ∀ {a b : Fin 2 × ℤ},
        TransGen (fun x y : Fin 2 × ℤ ↦ (x.1 = 0 ∧ y.1 = 1 ∧ x.2 = y.2) ∨
          (x.1 = 1 ∧ y.1 = 0 ∧ y.2 = x.2 + 1)) a b →
        2 * a.2 + (a.1 : ℤ) < 2 * b.2 + (b.1 : ℤ) from lt_irrefl _ (htr hv)
    intro a b hab; induction hab with
    | single h => rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> simp [h1, h2] <;> omega
    | tail _ h ih =>
      refine ih.trans ?_; rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> simp [h1, h2] <;> omega
  temporal_priority := by rintro u v t₁ t₂ (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> omega
  lag_le := by rintro u v t₁ t₂ (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> omega
  time_consistent := by
    intro u v t₁ t₂ δ; constructor <;> rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;>
      first | exact .inl ⟨h1, h2, by omega⟩ | exact .inr ⟨h1, h2, by omega⟩

/-- Adjacency characterization for `exampleTwoSeriesFTCG`. -/
@[simp] theorem exampleTwoSeriesFTCG_adj (a b : Fin 2 × ℤ) :
    exampleTwoSeriesFTCG.graph.Adj a b ↔
      (a.1 = 0 ∧ b.1 = 1 ∧ a.2 = b.2) ∨ (a.1 = 1 ∧ b.1 = 0 ∧ b.2 = a.2 + 1) := by rfl

/-- Maximal lag of `exampleTwoSeriesFTCG` is `1`. -/
@[simp] theorem exampleTwoSeriesFTCG_maxLag : exampleTwoSeriesFTCG.maxLag = 1 := by rfl

/-- Non-vacuity properties of `exampleTwoSeriesFTCG`: acyclic ESCG and bidirected cyclic SCG. -/
theorem exampleTwoSeriesFTCG_properties :
    (derivedESCG exampleTwoSeriesFTCG).IsAcyclic ∧
      IsBidirected (derivedSCG exampleTwoSeriesFTCG) 0 1 ∧
      HasCycleGtThrough (derivedSCG exampleTwoSeriesFTCG) 0 := by
  have h01 : (derivedSCG exampleTwoSeriesFTCG).Adj 0 1 := ⟨0, Nat.zero_le 1, .inl ⟨rfl, rfl, rfl⟩⟩
  have h10 : (derivedSCG exampleTwoSeriesFTCG).Adj 1 0 := ⟨1, le_rfl, .inr ⟨rfl, rfl, by simp⟩⟩
  exact ⟨derivedESCG_isAcyclic exampleTwoSeriesFTCG, ⟨by decide, h01, h10⟩,
    ⟨[0, 1], ⟨⟨by decide, by decide, List.isChain_cons_cons.mpr ⟨h01, List.isChain_singleton 1⟩,
      h10⟩, List.mem_cons_self⟩, le_rfl⟩⟩

end Witness

end Papers.arxiv_2310_14691
