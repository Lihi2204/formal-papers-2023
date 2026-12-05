module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Munemasa, Yuuho Tanaka, "Convex
   subgraphs and spanning trees of the square cycles", arXiv:2302.09283 (v1),
   https://arxiv.org/abs/2302.09283. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LewisHomotopy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2302_09283.TailDecomposition

/-!
# Lewis Triangle Homotopy on Strip Graphs, Trees, and Square Cycles

Under standard Lean axioms, this module formalizes the Lewis triangle-homotopy subgroup
$\pi(G, v_0, 3)$ (`SimpleGraph.lewisSubgroup`) invariants and obstructions needed in Section 4 of
Akihiro Munemasa and Yuuho Tanaka, *Convex subgraphs and spanning trees of the square cycles*
(`arXiv:2302.09283v1`):

- Triviality of $\pi(G, v_0) / \pi(G, v_0, 3)$ (`G.lewisSubgroup v₀ 3 = ⊤`) for every tree
  (`Papers.arxiv_2302_09283.lewisSubgroup_three_eq_top_of_isTree`), every nonempty strip graph
  $S_k$ (`Papers.arxiv_2302_09283.lewisSubgroup_three_stripGraph`), and every strip graph with
  tails $S_{n, k, j}$ (`Papers.arxiv_2302_09283.lewisSubgroup_three_stripGraphWithTails`).
- Preservation of `G.lewisSubgroup v₀ 3 = ⊤` when completing a triangle $T_i$ that already shares
  at least two edges with $G$
  (`Papers.arxiv_2302_09283.lewisSubgroup_three_sup_squareCycleTriangle_eq_top`).
- Winding-number obstructions showing `lewisSubgroup v₀ 3 ≠ ⊤` for cycle graphs $C_m$ with
  $m \ge 4$ (`Papers.arxiv_2302_09283.lewisSubgroup_three_cycleGraph_ne_top`), the window
  circulant graph $(\mathbb{Z}_n, \mathcal{W}(n))$ when $n \ge 5$ is odd
  (`Papers.arxiv_2302_09283.lewisSubgroup_three_windowCycleGraph_ne_top`), and the square cycle
  $C_n^2$ when $n \ge 7$
  (`Papers.arxiv_2302_09283.lewisSubgroup_three_squareCycleGraph_ne_top`).

## Main declarations

- `Papers.arxiv_2302_09283.lewisSubgroup_three_eq_top_of_isTree`: every tree satisfies
  `G.lewisSubgroup v₀ 3 = ⊤`.
- `Papers.arxiv_2302_09283.lewisSubgroup_three_stripGraph`: every nonempty strip graph $S_k$
  ($k \ge 1$) satisfies `(stripGraph k).lewisSubgroup v₀ 3 = ⊤`.
- `Papers.arxiv_2302_09283.lewisSubgroup_three_stripGraphWithTails`: every strip graph with
  tails $S_{n, k, j}$ ($n \ge 5$, $0 \le k \le \lceil (n - 2) / 2 \rceil$) satisfies
  `(stripGraphWithTails n k j).lewisSubgroup v₀ 3 = ⊤`.
- `Papers.arxiv_2302_09283.lewisSubgroup_three_sup_squareCycleTriangle_eq_top`: adjoining a
  square-cycle triangle $T_i$ sharing at least two edges with a connected graph $G$ preserves
  `lewisSubgroup v₀ 3 = ⊤`.
- `Papers.arxiv_2302_09283.lewisSubgroup_three_cycleGraph_ne_top`: for $m \ge 4$,
  `(cycleGraph m).lewisSubgroup v₀ 3 ≠ ⊤`.
- `Papers.arxiv_2302_09283.lewisSubgroup_three_windowCycleGraph_ne_top`: for odd $n \ge 5$,
  `(windowCycleGraph n).lewisSubgroup v₀ 3 ≠ ⊤`.
- `Papers.arxiv_2302_09283.lewisSubgroup_three_squareCycleGraph_ne_top`: for $n \ge 7$,
  `(squareCycleGraph n).lewisSubgroup v₀ 3 ≠ ⊤`.

## Source correspondence

- `arXiv:2302.09283v1`, Section 4 (`\label{sec:4}`, Enumerating spanning trees of the square
  cycles, lines 430–431, 449–457):
  - Triangle generation $\pi(G, v_0) = \pi(G, v_0, 3)$ for trees, strip graphs, and strip graphs
    with tails: `lewisSubgroup_three_eq_top_of_isTree`, `lewisSubgroup_three_stripGraph`,
    `lewisSubgroup_three_stripGraphWithTails`.
  - Preservation of $\pi(G, v_0) = \pi(G, v_0, 3)$ under adding the third edge of $T_i$:
    `lewisSubgroup_three_sup_squareCycleTriangle_eq_top`.
  - Obstruction $\pi(G, v_0) \ne \pi(G, v_0, 3)$ for $C_m$ ($m \ge 4$),
    $(\mathbb{Z}_n, \mathcal{W}(n))$ ($n \ge 5$ odd), and $C_n^2$ ($n \ge 7$):
    `lewisSubgroup_three_cycleGraph_ne_top`, `lewisSubgroup_three_windowCycleGraph_ne_top`,
    `lewisSubgroup_three_squareCycleGraph_ne_top`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_09283

open SimpleGraph

/-! ### 1. Leaf-Attachment Helpers for Relative Simple Connectivity -/

section LeafAttachment

private lemma zmod_natCast_ne_zero_of_Icc {n x : ℕ} (hx₁ : 1 ≤ x) (hx₂ : x < n) :
    (x : ZMod n) ≠ 0 := by
  have hne0 : NeZero n := ⟨by omega⟩
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hx₂, ZMod.val_zero] at hval
  omega

private def finsetInsertEmb {V : Type*} [DecidableEq V] (A : Finset V) (v : V) :
    A ↪ (insert v A : Finset V) where
  toFun x := ⟨x.1, Finset.mem_insert_of_mem x.2⟩
  inj' a b h :=
    Subtype.ext (show a.1 = b.1 from congrArg (fun z : (insert v A : Finset V) ↦ z.1) h)

private lemma eq_leaf_or_mem_finsetInsertEmb {V : Type*} [DecidableEq V] {A : Finset V} {v : V}
    (a : (insert v A : Finset V)) :
    a = ⟨v, Finset.mem_insert_self v A⟩ ∨ ∃ x : A, a = finsetInsertEmb A v x := by
  by_cases ha : a.1 = v
  · exact Or.inl (Subtype.ext ha)
  · exact Or.inr ⟨⟨a.1, Finset.mem_of_mem_insert_of_ne a.2 ha⟩, rfl⟩

private def induceFinsetIso {V : Type*} (G : SimpleGraph V) (A : Finset V) :
    G.induce (A : Set V) ≃g G.comap (fun x : A ↦ x.1) where
  toEquiv := Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe
  map_rel_iff' := Iff.rfl

private lemma isRelSimplyConnected_of_basepoint_paths {V : Type*} {G : SimpleGraph V}
    {C : ∀ {v : V}, G.Walk v v → Prop} (hG : G.Connected) (x : V) (p₀ : ∀ v : V, G.Walk x v)
    (hp₀ : p₀ x = .nil)
    (hstep : ∀ {u z : V} (h : G.Adj u z), ((p₀ u).append (.cons h .nil)).RelHomotopic C (p₀ z)) :
    G.IsRelSimplyConnected C := by
  refine isRelSimplyConnected_of_connected_basepoint G C hG x fun w ↦ ?_
  suffices h : ∀ {u v : V} (q : G.Walk u v), ((p₀ u).append q).RelHomotopic C (p₀ v) by
    simpa [hp₀] using h w
  intro u v q
  induction q with
  | nil => simpa using Walk.RelHomotopic.refl _
  | @cons u z v hadj q' ih =>
    rw [show (p₀ u).append (.cons hadj q') = ((p₀ u).append (.cons hadj .nil)).append q' by
      rw [← Walk.append_assoc, Walk.cons_append, Walk.nil_append]]
    exact ((hstep hadj).append_right q').trans ih

private lemma isRelSimplyConnected_induce_insert_of_unique_adj {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {A : Finset V} {v u : V} (hv : v ∉ A) (hu : u ∈ A)
    (huniq : ∀ w ∈ insert v A, G.Adj w v ↔ w = u)
    (hA : (G.induce (A : Set V)).IsRelSimplyConnected (fun c ↦ c.length ≤ 3)) :
    (G.induce ((insert v A : Finset V) : Set V)).IsRelSimplyConnected (fun c ↦ c.length ≤ 3) := by
  let GA : SimpleGraph A := G.comap (fun x ↦ x.1)
  let GB : SimpleGraph (insert v A : Finset V) := G.comap (fun x ↦ x.1)
  have hGA : GA.IsRelSimplyConnected (fun c ↦ c.length ≤ 3) :=
    hA.of_iso (induceFinsetIso G A) fun _ hc ↦ by rwa [Walk.length_map]
  suffices hGB : GB.IsRelSimplyConnected (fun c ↦ c.length ≤ 3) from
    hGB.of_iso (induceFinsetIso G (insert v A)).symm fun _ hc ↦ by rwa [Walk.length_map]
  let uA : A := ⟨u, hu⟩
  let vB : (insert v A : Finset V) := ⟨v, Finset.mem_insert_self v A⟩
  let hom : GA →g GB := ⟨finsetInsertEmb A v, fun h ↦ h⟩
  have hadj_uv : GB.Adj (finsetInsertEmb A v uA) vB :=
    (huniq u (Finset.mem_insert_of_mem hu)).mpr rfl
  have hGB_conn : GB.Connected := by
    have : Nonempty (insert v A : Finset V) := ⟨vB⟩
    refine ⟨fun a b ↦ ?_⟩
    have hr : ∀ w : (insert v A : Finset V), GB.Reachable (finsetInsertEmb A v uA) w := fun w ↦ by
      rcases eq_leaf_or_mem_finsetInsertEmb w with rfl | ⟨x, rfl⟩
      · exact hadj_uv.reachable
      · obtain ⟨p⟩ := hGA.connected.preconnected uA x
        exact ⟨p.map hom⟩
    exact (hr a).symm.trans (hr b)
  let q₀ : ∀ x : A, GA.Walk uA x := fun x ↦
    if hx : x = uA then hx ▸ .nil else Classical.choice (hGA.connected.preconnected uA x)
  have hq₀_uA : q₀ uA = .nil := by simp [q₀]
  let p₀ : ∀ w : (insert v A : Finset V), GB.Walk (finsetInsertEmb A v uA) w := fun w ↦
    if hw : w.1 = v then
      (Walk.cons hadj_uv .nil).copy rfl (Subtype.ext hw.symm)
    else
      ((q₀ ⟨w.1, Finset.mem_of_mem_insert_of_ne w.2 hw⟩).map hom).copy rfl rfl
  have hp₀_emb : ∀ x : A, p₀ (finsetInsertEmb A v x) = (q₀ x).map hom := fun x ↦ by
    dsimp only [p₀, finsetInsertEmb, Function.Embedding.coeFn_mk]
    split_ifs with hw
    · exact False.elim (hv (hw ▸ x.2))
    · rfl
  have hp₀_vB : p₀ vB = .cons hadj_uv .nil := by simp [p₀, vB]
  have hp₀_base : p₀ (finsetInsertEmb A v uA) = .nil := by rw [hp₀_emb, hq₀_uA]; rfl
  refine isRelSimplyConnected_of_basepoint_paths hGB_conn (finsetInsertEmb A v uA) p₀ hp₀_base ?_
  intro a b hab
  rcases eq_leaf_or_mem_finsetInsertEmb a with rfl | ⟨x, rfl⟩
  · have hb : b = finsetInsertEmb A v uA := Subtype.ext ((huniq b.1 b.2).mp hab.symm)
    subst hb
    rw [hp₀_vB, hp₀_base]
    simpa using Walk.RelHomotopic.cancel_backtrack
      (C := fun c : GB.Walk _ _ ↦ c.length ≤ 3) .nil hadj_uv .nil
  · rcases eq_leaf_or_mem_finsetInsertEmb b with rfl | ⟨y, rfl⟩
    · have hx : finsetInsertEmb A v x = finsetInsertEmb A v uA :=
        Subtype.ext ((huniq x.1 (Finset.mem_insert_of_mem x.2)).mp hab)
      obtain rfl : x = uA := (finsetInsertEmb A v).injective hx
      rw [hp₀_base, hp₀_vB, Walk.nil_append]
      exact .refl _
    · rw [hp₀_emb, hp₀_emb]
      have hxy : GA.Adj x y := hab
      have hhomA := hGA.relHomotopic_of_same_endpoints ((q₀ x).append (.cons hxy .nil)) (q₀ y)
      simpa [Walk.map_append] using hhomA.map (D := fun c ↦ c.length ≤ 3) hom
        (fun _ hc ↦ by rwa [Walk.length_map])

end LeafAttachment

/-! ### 2. Lewis Triangle-Subgroup Triviality for Trees, Strip Graphs, and Triangle Completion -/

section LewisPositive

/-- For every tree `G` and basepoint `v₀`, the third Lewis subgroup `G.lewisSubgroup v₀ 3` equals
the full combinatorial fundamental group `⊤`. -/
theorem lewisSubgroup_three_eq_top_of_isTree {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    (v₀ : V) : G.lewisSubgroup v₀ 3 = ⊤ :=
  (lewisSubgroup_eq_top_iff_isRelSimplyConnected hG.connected v₀ 3).mpr
    (hG.isRelSimplyConnected_false.mono fun _ hc ↦ hc.elim)

private def stripFrameWalk {k : ℕ} (hk : 1 ≤ k) :
    ∀ (d : ℕ) (hd : d + 1 ≤ k),
      (stripGraph k).Walk ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
        ⟨d + 1, Finset.mem_Icc.mpr ⟨by omega, hd⟩⟩
  | 0, _ => .nil
  | d + 1, hd =>
    have hadj : (stripGraph k).Adj ⟨d + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        ⟨d + 2, Finset.mem_Icc.mpr ⟨by omega, hd⟩⟩ := by
      rw [stripGraph_adj, le_abs, abs_le]; dsimp only; omega
    (stripFrameWalk hk d (by omega)).append (.cons hadj .nil)

private lemma stripFrameWalk_copy_eq {k : ℕ} (hk : 1 ≤ k) {d₁ d₂ : ℕ}
    (hd₁ : d₁ + 1 ≤ k) (hd₂ : d₂ + 1 ≤ k) {v : Finset.Icc 1 k} (heq : d₁ = d₂)
    (hv₁ : ⟨d₁ + 1, Finset.mem_Icc.mpr ⟨by omega, hd₁⟩⟩ = v)
    (hv₂ : ⟨d₂ + 1, Finset.mem_Icc.mpr ⟨by omega, hd₂⟩⟩ = v) :
    (stripFrameWalk hk d₁ hd₁).copy rfl hv₁ = (stripFrameWalk hk d₂ hd₂).copy rfl hv₂ := by
  subst heq; subst hv₁; rfl

private lemma copy_rfl_append_cons_nil {V : Type*} {G : SimpleGraph V} {x y y' z z' : V}
    (p : G.Walk x y) (hy : y = y') (hz : z = z') (h : G.Adj y' z') (h₀ : G.Adj y z) :
    (p.copy rfl hy).append (.cons h .nil) = (p.append (.cons h₀ .nil)).copy rfl hz := by
  subst hy; subst hz; rfl

private lemma stripGraph_triangle_shortcut {V : Type*} {G : SimpleGraph V} {x u w z : V}
    (p : G.Walk x u) (h₁ : G.Adj u w) (h₂ : G.Adj w z) (huz : G.Adj u z) :
    (p.append (.cons huz .nil)).RelHomotopic (fun c ↦ c.length ≤ 3)
      ((p.append (.cons h₁ .nil)).append (.cons h₂ .nil)) := by
  let t : G.Walk u u := .cons huz (.cons h₂.symm (.cons h₁.symm .nil))
  have ht : t.length ≤ 3 := by simp [t]
  have h1 : (p.append (.cons huz .nil)).RelHomotopic (fun c ↦ c.length ≤ 3)
      (p.append (t.append (.cons h₁ (.cons h₂ .nil)))) := by
    have hb₁ := Walk.RelHomotopic.cancel_backtrack (C := fun c : G.Walk _ _ ↦ c.length ≤ 3)
      (.cons huz .nil) h₂.symm .nil
    have hb₂ := Walk.RelHomotopic.cancel_backtrack (C := fun c : G.Walk _ _ ↦ c.length ≤ 3)
      (.cons huz (.cons h₂.symm .nil)) h₁.symm (.cons h₂ .nil)
    simpa [t, Walk.append_assoc] using (hb₂.trans hb₁).symm.append_left p
  have h2 := Walk.RelHomotopic.cell (C := fun c : G.Walk _ _ ↦ c.length ≤ 3)
    p ht (.cons h₁ (.cons h₂ .nil))
  rw [← Walk.append_assoc, Walk.cons_append, Walk.nil_append]
  exact h1.trans h2

private lemma isRelSimplyConnected_stripGraph {k : ℕ} (hk : 1 ≤ k) :
    (stripGraph k).IsRelSimplyConnected (fun c ↦ c.length ≤ 3) := by
  let x₀ : Finset.Icc 1 k := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
  let p₀ : ∀ v : Finset.Icc 1 k, (stripGraph k).Walk x₀ v := fun v ↦
    have hv := Finset.mem_Icc.mp v.2
    (stripFrameWalk hk (v.1 - 1) (by omega)).copy rfl (Subtype.ext (by dsimp only; omega))
  have hp₀_x₀ : p₀ x₀ = .nil := rfl
  have hstep1 : ∀ {u z : Finset.Icc 1 k} (h : (stripGraph k).Adj u z), z.1 = u.1 + 1 →
      ((p₀ u).append (.cons h .nil)).RelHomotopic (fun c ↦ c.length ≤ 3) (p₀ z) := by
    intro u z h hzu
    obtain ⟨hu1, huk⟩ := Finset.mem_Icc.mp u.2
    obtain ⟨hz1, hzk⟩ := Finset.mem_Icc.mp z.2
    let d := u.1 - 1
    have hadj_d : (stripGraph k).Adj ⟨d + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        ⟨d + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ := by
      rw [stripGraph_adj, le_abs, abs_le]; dsimp only; omega
    have hlhs : (p₀ u).append (.cons h .nil) =
        (stripFrameWalk hk (d + 1) (by omega)).copy rfl
          (Subtype.ext (by dsimp only [d]; omega)) :=
      copy_rfl_append_cons_nil (stripFrameWalk hk d (by omega))
        (Subtype.ext (by dsimp only [d]; omega)) (Subtype.ext (by dsimp only [d]; omega)) h hadj_d
    have hrhs : (stripFrameWalk hk (d + 1) (by omega)).copy rfl
        (Subtype.ext (by dsimp only [d]; omega)) = p₀ z :=
      stripFrameWalk_copy_eq hk (by omega) (by omega) (by omega)
        (Subtype.ext (by dsimp only [d]; omega)) (Subtype.ext (by dsimp only; omega))
    rw [hlhs, hrhs]
    exact .refl _
  have hstep2 : ∀ {u z : Finset.Icc 1 k} (h : (stripGraph k).Adj u z), z.1 = u.1 + 2 →
      ((p₀ u).append (.cons h .nil)).RelHomotopic (fun c ↦ c.length ≤ 3) (p₀ z) := by
    intro u z h hzu
    obtain ⟨hu1, huk⟩ := Finset.mem_Icc.mp u.2
    obtain ⟨hz1, hzk⟩ := Finset.mem_Icc.mp z.2
    let w : Finset.Icc 1 k := ⟨u.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have h₁ : (stripGraph k).Adj u w := by rw [stripGraph_adj, le_abs, abs_le]; dsimp [w]; omega
    have h₂ : (stripGraph k).Adj w z := by rw [stripGraph_adj, le_abs, abs_le]; dsimp [w]; omega
    have hw_step := hstep1 h₁ rfl
    have hz_step := hstep1 h₂ (by dsimp [w]; omega)
    refine (stripGraph_triangle_shortcut (p₀ u) h₁ h₂ h).trans ?_
    exact (hw_step.append_right (.cons h₂ .nil)).trans hz_step
  refine isRelSimplyConnected_of_basepoint_paths (connected_stripGraph hk) x₀ p₀ hp₀_x₀ ?_
  intro u z h
  have hdiff : z.1 = u.1 + 1 ∨ u.1 = z.1 + 1 ∨ z.1 = u.1 + 2 ∨ u.1 = z.1 + 2 := by
    have := (stripGraph_adj.mp h); rw [le_abs, abs_le] at this; omega
  rcases hdiff with h1 | h1 | h2 | h2
  · exact hstep1 h h1
  · have hrev := (hstep1 h.symm h1).symm.append_right (.cons h .nil)
    exact hrev.trans (by
      rw [← Walk.append_assoc, Walk.cons_append, Walk.nil_append]
      simpa using Walk.RelHomotopic.cancel_backtrack
        (C := fun c : (stripGraph k).Walk _ _ ↦ c.length ≤ 3) (p₀ z) h.symm .nil)
  · exact hstep2 h h2
  · have hrev := (hstep2 h.symm h2).symm.append_right (.cons h .nil)
    exact hrev.trans (by
      rw [← Walk.append_assoc, Walk.cons_append, Walk.nil_append]
      simpa using Walk.RelHomotopic.cancel_backtrack
        (C := fun c : (stripGraph k).Walk _ _ ↦ c.length ≤ 3) (p₀ z) h.symm .nil)

/-- For every integer $k \ge 1$ and basepoint `v₀`, the third Lewis subgroup of the strip graph
`stripGraph k` equals `⊤`. -/
theorem lewisSubgroup_three_stripGraph {k : ℕ} (hk : 1 ≤ k) (v₀ : Finset.Icc 1 k) :
    (stripGraph k).lewisSubgroup v₀ 3 = ⊤ :=
  (lewisSubgroup_eq_top_iff_isRelSimplyConnected_length_le (connected_stripGraph hk) v₀ 3).mpr
    (isRelSimplyConnected_stripGraph hk)

/-- For every integer $n \ge 5$, integer $j$, integer $k$ satisfying
$0 \le k \le \lceil (n - 2) / 2 \rceil$, and basepoint `v₀ : ZMod n`, the third Lewis subgroup of
the strip graph with tails `stripGraphWithTails n k j` equals `⊤`. -/
theorem lewisSubgroup_three_stripGraphWithTails {n : ℕ} (hn : 5 ≤ n)
    (j : ℤ) {k : ℤ} (hk₀ : 0 ≤ k) (hk₁ : k ≤ ⌈((n : ℚ) - 2) / 2⌉) (v₀ : ZMod n) :
    (stripGraphWithTails n k j).lewisSubgroup v₀ 3 = ⊤ := by
  have hconn := connected_stripGraphWithTails hn hk₀ hk₁ j
  rw [lewisSubgroup_eq_top_iff_isRelSimplyConnected_length_le hconn v₀ 3]
  rw [ceil_sub_two_div_two_eq (by omega)] at hk₁
  let k₀ : ℕ := k.toNat
  have hk₀_eq : (k₀ : ℤ) = k := Int.toNat_of_nonneg hk₀
  let m : ℕ := n - 2 * k₀
  have hm₁ : 1 ≤ m := by omega
  have hmn : m + 2 * k₀ = n := by omega
  have hmn_z : (m : ℤ) + 2 * k = n := by omega
  let j₀ : ℤ := (m : ℤ) - 1
  let H := (stripGraphWithTails n k j₀).comap (fun x : ℕ ↦ (x : ZMod n))
  have hstep : ∀ r : ℕ, r ≤ k₀ →
      (H.induce ((tailVerts m n r : Finset ℕ) : Set ℕ)).IsRelSimplyConnected
        (fun c ↦ c.length ≤ 3) := by
    intro r hr
    induction r with
    | zero =>
      rw [tailVerts_zero]
      exact (isRelSimplyConnected_stripGraph hm₁).of_iso
        (induceCoreIsoStripGraph hn hm₁ hk₀ hmn_z).symm fun _ hc ↦ by rwa [Walk.length_map]
    | succ r ih =>
      have hr_lt : r < k₀ := Nat.lt_of_succ_le hr
      have h_even := isRelSimplyConnected_induce_insert_of_unique_adj
        (evenTip_notMem_tailVerts hmn hr_lt) (evenParent_mem_tailVerts hm₁)
        (evenTip_unique_adj hn hm₁ hk₀ hmn_z hmn hr_lt) (ih hr_lt.le)
      rw [tailVerts_succ]
      refine isRelSimplyConnected_induce_insert_of_unique_adj
        (oddTip_notMem_insert_evenTip hmn hr_lt) (oddParent_mem_insert_evenTip hm₁)
        (fun w hw ↦ ?_) h_even
      rw [← tailVerts_succ] at hw
      exact oddTip_unique_adj hn hm₁ hk₀ hmn_z hmn hr_lt w hw
  have hG₀ : (stripGraphWithTails n k j₀).IsRelSimplyConnected (fun c ↦ c.length ≤ 3) := by
    have hfull := hstep k₀ le_rfl
    rw [tailVerts_full hm₁ hmn] at hfull
    exact hfull.of_iso (induceIccIsoStripGraphWithTails hn k j₀)
      fun _ hc ↦ by rwa [Walk.length_map]
  have hshift : stripGraphWithTails n k j₀ ≃g stripGraphWithTails n k j := by
    simpa only [add_sub_cancel] using stripGraphWithTailsTranslateIso n k j₀ (j - j₀)
  exact hG₀.of_iso hshift fun _ hc ↦ by rwa [Walk.length_map]

private lemma ncard_le_one_of_subset_singleton' {α : Type*} {s : Set α} (x : α) (h : s ⊆ {x}) :
    s.ncard ≤ 1 :=
  (Set.ncard_le_ncard h (Set.finite_singleton x)).trans_eq (Set.ncard_singleton x)

/-- If $n \ge 5$, $G$ is a connected graph on `ZMod n` satisfying `G.lewisSubgroup v₀ 3 = ⊤`, and
$G$ contains at least two edges of the triangle $T_i = \mathrm{squareCycleTriangle}\;n\;i$, then
adjoining all edges of $T_i$ to $G$ preserves `lewisSubgroup v₀ 3 = ⊤`. -/
theorem lewisSubgroup_three_sup_squareCycleTriangle_eq_top {n : ℕ} (hn : 5 ≤ n)
    {G : SimpleGraph (ZMod n)} (hG_conn : G.Connected) (i : ℤ)
    (h2 : 2 ≤ ((squareCycleTriangle n i : Set (Sym2 (ZMod n))) ∩ G.edgeSet).ncard)
    {v₀ : ZMod n} (hpi : G.lewisSubgroup v₀ 3 = ⊤) :
    (G ⊔ SimpleGraph.fromEdgeSet (squareCycleTriangle n i : Set (Sym2 (ZMod n)))).lewisSubgroup
      v₀ 3 = ⊤ := by
  let Tset : Set (Sym2 (ZMod n)) := (squareCycleTriangle n i : Set (Sym2 (ZMod n)))
  change 2 ≤ (Tset ∩ G.edgeSet).ncard at h2
  let G' : SimpleGraph (ZMod n) := G ⊔ SimpleGraph.fromEdgeSet Tset
  have hG'_conn : G'.Connected := hG_conn.mono le_sup_left
  have hG_sc : G.IsRelSimplyConnected (fun c ↦ c.length ≤ 3) :=
    (lewisSubgroup_eq_top_iff_isRelSimplyConnected_length_le hG_conn v₀ 3).mp hpi
  rw [lewisSubgroup_eq_top_iff_isRelSimplyConnected_length_le hG'_conn v₀ 3]
  let x₀ : ZMod n := (i : ZMod n)
  let x₁ : ZMod n := ((i + 1 : ℤ) : ZMod n)
  let x₂ : ZMod n := ((i + 2 : ℤ) : ZMod n)
  have he₀_eq : frameEdge n i = s(x₀, x₁) := frameEdge_def n i
  have he₁_eq : frameEdge n (i + 1) = s(x₁, x₂) := by
    rw [frameEdge_def]; dsimp only [x₁, x₂]; congr 1; push_cast; ring
  have he₂_eq : windowEdge n i = s(x₀, x₂) := windowEdge_def n i
  have hne01 : x₀ ≠ x₁ := by
    have hm := frameEdge_mem_edgeSet hn i
    rw [he₀_eq, mem_edgeSet] at hm; exact hm.ne
  have hne12 : x₁ ≠ x₂ := by
    have hm := frameEdge_mem_edgeSet hn (i + 1)
    rw [he₁_eq, mem_edgeSet] at hm; exact hm.ne
  have hne02 : x₀ ≠ x₂ := by
    have hm := windowEdge_mem_edgeSet hn i
    rw [he₂_eq, mem_edgeSet] at hm; exact hm.ne
  have hTset_eq : Tset = {s(x₀, x₁), s(x₁, x₂), s(x₀, x₂)} := by
    ext e
    simp only [Tset, Finset.mem_coe, squareCycleTriangle_def, Finset.mem_insert,
      Finset.mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, he₀_eq, he₁_eq, he₂_eq]
  have hnotsub : ∀ e : Sym2 (ZMod n), ¬(Tset ∩ G.edgeSet ⊆ {e}) := fun e hsub ↦ by
    have := ncard_le_one_of_subset_singleton' e hsub; omega
  have hex_two : ∃ a b c : ZMod n, a ≠ b ∧ G.Adj a c ∧ G.Adj c b ∧
      Tset = {s(a, c), s(c, b), s(a, b)} := by
    by_cases h01 : G.Adj x₀ x₁ <;> by_cases h12 : G.Adj x₁ x₂ <;> by_cases h02 : G.Adj x₀ x₂
    · exact ⟨x₀, x₂, x₁, hne02, h01, h12, hTset_eq⟩
    · exact ⟨x₀, x₂, x₁, hne02, h01, h12, hTset_eq⟩
    · refine ⟨x₁, x₂, x₀, hne12, h01.symm, h02, ?_⟩
      rw [hTset_eq, Sym2.eq_swap (a := x₁) (b := x₀)]
      ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · exfalso; refine hnotsub s(x₀, x₁) fun e ⟨heT, heG⟩ ↦ ?_
      rw [hTset_eq] at heT
      rcases heT with rfl | rfl | rfl <;>
        first | rfl | exact False.elim (h12 (G.mem_edgeSet.mp heG))
              | exact False.elim (h02 (G.mem_edgeSet.mp heG))
    · refine ⟨x₀, x₁, x₂, hne01, h02, h12.symm, ?_⟩
      rw [hTset_eq, Sym2.eq_swap (a := x₂) (b := x₁)]
      ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · exfalso; refine hnotsub s(x₁, x₂) fun e ⟨heT, heG⟩ ↦ ?_
      rw [hTset_eq] at heT
      rcases heT with rfl | rfl | rfl <;>
        first | rfl | exact False.elim (h01 (G.mem_edgeSet.mp heG))
              | exact False.elim (h02 (G.mem_edgeSet.mp heG))
    · exfalso; refine hnotsub s(x₀, x₂) fun e ⟨heT, heG⟩ ↦ ?_
      rw [hTset_eq] at heT
      rcases heT with rfl | rfl | rfl <;>
        first | rfl | exact False.elim (h01 (G.mem_edgeSet.mp heG))
              | exact False.elim (h12 (G.mem_edgeSet.mp heG))
    · exfalso; refine hnotsub s(x₀, x₁) fun e ⟨heT, heG⟩ ↦ ?_
      rw [hTset_eq] at heT
      rcases heT with rfl | rfl | rfl <;>
        first | exact False.elim (h01 (G.mem_edgeSet.mp heG))
              | exact False.elim (h12 (G.mem_edgeSet.mp heG))
              | exact False.elim (h02 (G.mem_edgeSet.mp heG))
  obtain ⟨a, b, c, hab_ne, hac, hcb, hTabc⟩ := hex_two
  let inc : G →g G' := Hom.ofLE le_sup_left
  have hac' : G'.Adj a c := (le_sup_left : G ≤ G') hac
  have hcb' : G'.Adj c b := (le_sup_left : G ≤ G') hcb
  have hab_fr : (SimpleGraph.fromEdgeSet Tset).Adj a b := by
    rw [fromEdgeSet_adj, hTabc]; simp [hab_ne]
  have hab' : G'.Adj a b := (le_sup_right : SimpleGraph.fromEdgeSet Tset ≤ G') hab_fr
  have hdetour : ∀ {u w : ZMod n} (h : G'.Adj u w),
      ∃ r : G.Walk u w,
        (Walk.cons h .nil).RelHomotopic (fun q ↦ q.length ≤ 3) (r.map inc) := by
    intro u w h
    by_cases hG : G.Adj u w
    · exact ⟨.cons hG .nil, .refl _⟩
    · rcases h with hG' | hfr
      · exact False.elim (hG hG')
      · rw [fromEdgeSet_adj, hTabc, Set.mem_insert_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hfr
        rcases hfr.1 with hsac | hscb | hsab
        · exact False.elim (hG (G.mem_edgeSet.mp (hsac ▸ G.mem_edgeSet.mpr hac)))
        · exact False.elim (hG (G.mem_edgeSet.mp (hscb ▸ G.mem_edgeSet.mpr hcb)))
        · rcases Sym2.eq_iff.mp hsab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨.cons hac (.cons hcb .nil), ?_⟩
            simpa using stripGraph_triangle_shortcut (G := G') .nil hac' hcb' hab'
          · refine ⟨.cons hcb.symm (.cons hac.symm .nil), ?_⟩
            simpa using stripGraph_triangle_shortcut (G := G') .nil hcb'.symm hac'.symm hab'.symm
  have hlift : ∀ {u v : ZMod n} (p : G'.Walk u v),
      ∃ r : G.Walk u v, p.RelHomotopic (fun q ↦ q.length ≤ 3) (r.map inc) := by
    intro u v p
    induction p with
    | nil => exact ⟨.nil, .refl .nil⟩
    | @cons u w v h p' ih =>
      obtain ⟨r₁, hr₁⟩ := hdetour h
      obtain ⟨r₂, hr₂⟩ := ih
      refine ⟨r₁.append r₂, ?_⟩
      rw [Walk.map_append, show Walk.cons h p' = (Walk.cons h .nil).append p' by rfl]
      exact hr₁.append hr₂
  refine isRelSimplyConnected_of_connected_basepoint G' _ hG'_conn v₀ fun w ↦ ?_
  obtain ⟨r, hr⟩ := hlift w
  exact hr.trans ((hG_sc.relHomotopic_nil r).map (D := fun q ↦ q.length ≤ 3) inc
    fun _ hc ↦ by rwa [Walk.length_map])

end LewisPositive

/-! ### 3. Winding-Number Obstructions for `windowCycleGraph` and `squareCycleGraph` -/

section LewisObstructions

private lemma eq_zero_of_dvd_of_abs_lt {n : ℕ} {z : ℤ} (hdvd : (n : ℤ) ∣ z) (hlt : |z| < n) :
    z = 0 := by
  obtain ⟨q, rfl⟩ := hdvd
  rw [abs_lt] at hlt
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · nlinarith
  · simp
  · nlinarith

private def walkStepSum {V : Type*} {G : SimpleGraph V} (step : V → V → ℤ) :
    ∀ {u v : V}, G.Walk u v → ℤ
  | _, _, .nil => 0
  | u, _, .cons (v := w) _ p => step u w + walkStepSum step p

private lemma walkStepSum_copy {V : Type*} {G : SimpleGraph V} (step : V → V → ℤ)
    {u v u' v' : V} (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    walkStepSum step (p.copy hu hv) = walkStepSum step p := by
  subst hu; subst hv; rfl

private lemma walkStepSum_append {V : Type*} {G : SimpleGraph V} (step : V → V → ℤ)
    {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkStepSum step (p.append q) = walkStepSum step p + walkStepSum step q := by
  induction p with
  | nil => simp [walkStepSum]
  | cons _ _ ih => simp [walkStepSum, ih, add_assoc]

private lemma abs_walkStepSum_le {V : Type*} {G : SimpleGraph V} {step : V → V → ℤ} {B : ℤ}
    (hB : ∀ a b : V, |step a b| ≤ B) {u v : V} (p : G.Walk u v) :
    |walkStepSum step p| ≤ B * (p.length : ℤ) := by
  induction p with
  | nil => simp [walkStepSum]
  | @cons a b _ _ q ih =>
    have hstep := hB a b
    simp only [walkStepSum, Walk.length_cons, Nat.cast_add, Nat.cast_one]
    exact (abs_add_le _ _).trans (by linarith)

private lemma walkStepSum_eq_of_relHomotopic {V : Type*} {G : SimpleGraph V}
    {C : ∀ {v : V}, G.Walk v v → Prop} {step : V → V → ℤ}
    (hsym : ∀ x y : V, step y x = -step x y)
    (hcell : ∀ {x : V} (c : G.Walk x x), C c → walkStepSum step c = 0)
    {u v : V} {w₁ w₂ : G.Walk u v} (h : w₁.RelHomotopic C w₂) :
    walkStepSum step w₁ = walkStepSum step w₂ := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | @cancel_backtrack x y p _ q =>
    simp only [walkStepSum_append, walkStepSum]; rw [hsym x y]; ring
  | @cell _ p c hc q => simp [walkStepSum_append, hcell c hc]

private def zmodStepWalk {n : ℕ} {G : SimpleGraph (ZMod n)} (d : ZMod n)
    (hd : ∀ x : ZMod n, G.Adj x (x + d)) : ∀ (u : ZMod n) (k : ℕ), G.Walk u (u + k • d)
  | _, 0 => Walk.nil.copy rfl (by simp)
  | u, k + 1 =>
    (Walk.cons (hd u) (zmodStepWalk d hd (u + d) k)).copy rfl
      (by rw [add_nsmul, one_nsmul]; ring)

private lemma walkStepSum_zmodStepWalk {n : ℕ} {G : SimpleGraph (ZMod n)}
    {step : ZMod n → ZMod n → ℤ} {d : ZMod n} (hd : ∀ x : ZMod n, G.Adj x (x + d))
    (hstep : ∀ u : ZMod n, step u (u + d) = 1) (u : ZMod n) (k : ℕ) :
    walkStepSum step (zmodStepWalk d hd u k) = k := by
  induction k generalizing u with
  | zero => simp [zmodStepWalk, walkStepSum_copy, walkStepSum]
  | succ k ih =>
    rw [zmodStepWalk, walkStepSum_copy, walkStepSum, hstep u, ih (u + d)]
    push_cast; ring

private def winStep (n : ℕ) (u v : ZMod n) : ℤ :=
  if v - u = 2 then 1 else if u - v = 2 then -1 else 0

private lemma winStep_symm {n : ℕ} (hn : 5 ≤ n) (u v : ZMod n) :
    winStep n v u = -winStep n u v := by
  have h4 : (4 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_Icc (n := n) (x := 4) (by omega) (by omega)
  dsimp only [winStep]
  split_ifs with h1 h2 h3
  · exact False.elim (h4 (by linear_combination -h1 - h2))
  · rfl
  · rfl
  · simp

private lemma two_mul_cast_winWinding {n : ℕ} {u v : ZMod n}
    (p : (windowCycleGraph n).Walk u v) :
    2 * (walkStepSum (winStep n) p : ZMod n) = v - u := by
  induction p with
  | nil => simp [walkStepSum]
  | @cons a b c hadj q ih =>
    have hstep : 2 * (winStep n a b : ZMod n) = b - a := by
      dsimp only [winStep]
      split_ifs with h1 h2
      · simp [h1]
      · push_cast; linear_combination h2
      · rcases (windowCycleGraph_adj.mp hadj).2 with ha | hb
        · exact False.elim (h2 ha)
        · exact False.elim (h1 hb)
    simp only [walkStepSum, Int.cast_add, mul_add, hstep, ih]
    ring

/-- For every odd integer $n \ge 5$ and basepoint `v₀ : ZMod n`, the third Lewis subgroup of the
window circulant graph `windowCycleGraph n` is a proper subgroup (`≠ ⊤`). -/
theorem lewisSubgroup_three_windowCycleGraph_ne_top {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n)
    (v₀ : ZMod n) : (windowCycleGraph n).lewisSubgroup v₀ 3 ≠ ⊤ := by
  have hconn := (connected_windowCycleGraph_iff_odd hn).mpr hodd
  rw [ne_eq, lewisSubgroup_eq_top_iff_isRelSimplyConnected_length_le hconn v₀ 3]
  intro hsc
  have h2ne : (2 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_Icc (n := n) (x := 2) (by omega) (by omega)
  have hd : ∀ x : ZMod n, (windowCycleGraph n).Adj x (x + 2) := fun x ↦ by
    rw [windowCycleGraph_adj]
    exact ⟨fun heq ↦ h2ne (by linear_combination -heq), Or.inr (by ring)⟩
  let loop : (windowCycleGraph n).Walk v₀ v₀ :=
    (zmodStepWalk 2 hd v₀ n).copy rfl (by simp [nsmul_eq_mul])
  have hcell : ∀ {x : ZMod n} (c : (windowCycleGraph n).Walk x x),
      c.length ≤ 3 → walkStepSum (winStep n) c = 0 := by
    intro x c hc
    have hmod : ((2 * walkStepSum (winStep n) c : ℤ) : ZMod n) = 0 := by
      push_cast; rw [two_mul_cast_winWinding, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hmod
    obtain ⟨m, rfl⟩ := hodd
    have hcop : IsCoprime ((2 * m + 1 : ℕ) : ℤ) 2 := ⟨1, -(m : ℤ), by push_cast; ring⟩
    have hdvd : ((2 * m + 1 : ℕ) : ℤ) ∣ walkStepSum (winStep (2 * m + 1)) c :=
      hcop.dvd_of_dvd_mul_left hmod
    have hlt : |walkStepSum (winStep (2 * m + 1)) c| < ((2 * m + 1 : ℕ) : ℤ) := by
      have := abs_walkStepSum_le (step := winStep (2 * m + 1)) (B := 1)
        (fun a b ↦ by dsimp only [winStep]; split_ifs <;> norm_num) c
      omega
    exact eq_zero_of_dvd_of_abs_lt hdvd hlt
  have heq := walkStepSum_eq_of_relHomotopic (fun x y ↦ winStep_symm hn x y) hcell
    (hsc.relHomotopic_nil loop)
  rw [walkStepSum_copy, walkStepSum_zmodStepWalk hd (fun u ↦ by simp [winStep]),
    show walkStepSum (winStep n) .nil = 0 from rfl] at heq
  omega

private def sqStep (n : ℕ) (u v : ZMod n) : ℤ :=
  if v - u = 1 then 1
  else if v - u = 2 then 2
  else if u - v = 1 then -1
  else if u - v = 2 then -2
  else 0

private lemma sqStep_symm {n : ℕ} (hn : 5 ≤ n) (u v : ZMod n) :
    sqStep n v u = -sqStep n u v := by
  have h2 : (2 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_Icc (n := n) (x := 2) (by omega) (by omega)
  have h3 : (3 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_Icc (n := n) (x := 3) (by omega) (by omega)
  have h4 : (4 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_Icc (n := n) (x := 4) (by omega) (by omega)
  by_cases hp1 : v - u = 1
  · have hm1 : ¬(u - v = 1) := fun h ↦ h2 (by linear_combination -hp1 - h)
    have hm2 : ¬(u - v = 2) := fun h ↦ h3 (by linear_combination -hp1 - h)
    simp only [sqStep, eq_false hm1, eq_false hm2, eq_true hp1, ↓reduceIte]
  · by_cases hp2 : v - u = 2
    · have hm1 : ¬(u - v = 1) := fun h ↦ h3 (by linear_combination -hp2 - h)
      have hm2 : ¬(u - v = 2) := fun h ↦ h4 (by linear_combination -hp2 - h)
      simp only [sqStep, eq_false hm1, eq_false hm2, eq_false hp1, eq_true hp2, ↓reduceIte]
    · by_cases hm1 : u - v = 1
      · simp only [sqStep, eq_true hm1, eq_false hp1, eq_false hp2, ↓reduceIte]
        norm_num
      · by_cases hm2 : u - v = 2
        · simp only [sqStep, eq_false hm1, eq_true hm2, eq_false hp1, eq_false hp2, ↓reduceIte]
          norm_num
        · simp only [sqStep, eq_false hm1, eq_false hm2, eq_false hp1, eq_false hp2, ↓reduceIte]
          norm_num

private lemma cast_sqWinding_eq {n : ℕ} {u v : ZMod n} (p : (squareCycleGraph n).Walk u v) :
    (walkStepSum (sqStep n) p : ZMod n) = v - u := by
  induction p with
  | nil => simp [walkStepSum]
  | @cons a b _ hadj q ih =>
    have hstep : (sqStep n a b : ZMod n) = b - a := by
      dsimp only [sqStep]
      split_ifs with c1 c2 c3 c4
      · push_cast; exact c1.symm
      · push_cast; exact c2.symm
      · push_cast; linear_combination c3
      · push_cast; linear_combination c4
      · rcases (squareCycleGraph_adj.mp hadj).2 with h | h | h | h <;> tauto
    simp only [walkStepSum, Int.cast_add, hstep, ih]
    ring

/-- For every integer $n \ge 7$ and basepoint `v₀ : ZMod n`, the third Lewis subgroup of the square
cycle `squareCycleGraph n` is a proper subgroup (`≠ ⊤`). -/
theorem lewisSubgroup_three_squareCycleGraph_ne_top {n : ℕ} (hn : 7 ≤ n) (v₀ : ZMod n) :
    (squareCycleGraph n).lewisSubgroup v₀ 3 ≠ ⊤ := by
  have hconn := connected_squareCycleGraph (by omega : 5 ≤ n)
  rw [ne_eq, lewisSubgroup_eq_top_iff_isRelSimplyConnected_length_le hconn v₀ 3]
  intro hsc
  have h1ne : (1 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_Icc (n := n) (x := 1) (by omega) (by omega)
  have hd : ∀ x : ZMod n, (squareCycleGraph n).Adj x (x + 1) := fun x ↦ by
    rw [squareCycleGraph_adj]
    exact ⟨fun heq ↦ h1ne (by linear_combination -heq), Or.inr (Or.inr (Or.inl (by ring)))⟩
  let loop : (squareCycleGraph n).Walk v₀ v₀ :=
    (zmodStepWalk 1 hd v₀ n).copy rfl (by simp [nsmul_eq_mul])
  have hcell : ∀ {x : ZMod n} (c : (squareCycleGraph n).Walk x x),
      c.length ≤ 3 → walkStepSum (sqStep n) c = 0 := by
    intro x c hc
    have hmod : (walkStepSum (sqStep n) c : ZMod n) = 0 := by rw [cast_sqWinding_eq, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hmod
    have hlt : |walkStepSum (sqStep n) c| < (n : ℤ) := by
      have := abs_walkStepSum_le (step := sqStep n) (B := 2)
        (fun a b ↦ by dsimp only [sqStep]; split_ifs <;> norm_num) c
      omega
    exact eq_zero_of_dvd_of_abs_lt hmod hlt
  have heq := walkStepSum_eq_of_relHomotopic (fun x y ↦ sqStep_symm (by omega : 5 ≤ n) x y) hcell
    (hsc.relHomotopic_nil loop)
  rw [walkStepSum_copy, walkStepSum_zmodStepWalk hd (fun u ↦ by simp [sqStep]),
    show walkStepSum (sqStep n) .nil = 0 from rfl] at heq
  omega

private def cycStep (m : ℕ) (u v : Fin (m + 4)) : ℤ :=
  if (v.val : ℤ) - u.val = 1 ∨ (v.val : ℤ) - u.val = -((m : ℤ) + 3) then 1
  else if (u.val : ℤ) - v.val = 1 ∨ (u.val : ℤ) - v.val = -((m : ℤ) + 3) then -1
  else 0

private lemma cycStep_symm (m : ℕ) (u v : Fin (m + 4)) :
    cycStep m v u = -cycStep m u v := by
  dsimp only [cycStep]
  split_ifs with h1 h2 h3
  · omega
  · rfl
  · rfl
  · simp

private lemma adj_cycleGraph_val_cases {m : ℕ} {a b : Fin (m + 4)}
    (hadj : (cycleGraph (m + 4)).Adj a b) :
    ((b.val : ℤ) - a.val = 1 ∨ (b.val : ℤ) - a.val = -((m : ℤ) + 3)) ∨
      ((a.val : ℤ) - b.val = 1 ∨ (a.val : ℤ) - b.val = -((m : ℤ) + 3)) := by
  rw [cycleGraph_adj'] at hadj
  rcases hadj with h | h
  · right
    by_cases hba : b ≤ a
    · rw [Fin.sub_val_of_le hba] at h
      have : b.val ≤ a.val := hba
      left; omega
    · have hab : a < b := lt_of_not_ge hba
      rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hab)] at h
      have hlt : a.val < b.val := hab
      have hbu : b.val < m + 4 := b.isLt
      right; omega
  · left
    by_cases hab : a ≤ b
    · rw [Fin.sub_val_of_le hab] at h
      have : a.val ≤ b.val := hab
      left; omega
    · have hba : b < a := lt_of_not_ge hab
      rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hba)] at h
      have hlt : b.val < a.val := hba
      have hau : a.val < m + 4 := a.isLt
      right; omega

private lemma cast_cycWinding_eq (m : ℕ) {u v : Fin (m + 4)}
    (p : (cycleGraph (m + 4)).Walk u v) :
    (walkStepSum (cycStep m) p : ZMod (m + 4)) =
      (v.val : ZMod (m + 4)) - (u.val : ZMod (m + 4)) := by
  induction p with
  | nil => simp [walkStepSum]
  | @cons a b _ hadj q ih =>
    have hmod_eq : (m : ZMod (m + 4)) + 3 = -1 := by
      have h0 : ((m + 4 : ℕ) : ZMod (m + 4)) = 0 := ZMod.natCast_self (m + 4)
      push_cast at h0
      linear_combination h0
    have hstep : (cycStep m a b : ZMod (m + 4)) =
        (b.val : ZMod (m + 4)) - (a.val : ZMod (m + 4)) := by
      dsimp only [cycStep]
      split_ifs with h1 h2
      · rcases h1 with h1 | h1
        · have hb : (b.val : ℤ) = a.val + 1 := by omega
          have hcast := congrArg (fun z : ℤ ↦ (z : ZMod (m + 4))) hb
          push_cast at hcast; rw [hcast]; ring
        · have hb : (b.val : ℤ) = a.val - ((m : ℤ) + 3) := by omega
          have hcast := congrArg (fun z : ℤ ↦ (z : ZMod (m + 4))) hb
          push_cast at hcast ⊢
          rw [hcast, show (a.val : ZMod (m + 4)) - ((m : ZMod (m + 4)) + 3) =
            (a.val : ZMod (m + 4)) - (-1) by rw [hmod_eq]]
          ring
      · rcases h2 with h2 | h2
        · have ha : (a.val : ℤ) = b.val + 1 := by omega
          have hcast := congrArg (fun z : ℤ ↦ (z : ZMod (m + 4))) ha
          push_cast at hcast ⊢; rw [hcast]; ring
        · have ha : (a.val : ℤ) = b.val - ((m : ℤ) + 3) := by omega
          have hcast := congrArg (fun z : ℤ ↦ (z : ZMod (m + 4))) ha
          push_cast at hcast ⊢
          rw [hcast, show (b.val : ZMod (m + 4)) - ((m : ZMod (m + 4)) + 3) =
            (b.val : ZMod (m + 4)) - (-1) by rw [hmod_eq]]
          ring
      · exact (adj_cycleGraph_val_cases hadj).elim (False.elim ∘ h1) (False.elim ∘ h2)
    simp only [walkStepSum, Int.cast_add, hstep, ih]
    ring

private def finMod (m k : ℕ) : Fin (m + 4) := ⟨k % (m + 4), Nat.mod_lt _ (by omega)⟩

private lemma finMod_step_val (m k : ℕ) :
    ((finMod m (k + 1)).val : ℤ) - (finMod m k).val = 1 ∨
      ((finMod m (k + 1)).val : ℤ) - (finMod m k).val = -((m : ℤ) + 3) := by
  dsimp only [finMod]
  have hlt := Nat.mod_lt k (show 0 < m + 4 by omega)
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h1 | h2
  · have hmod : (k + 1) % (m + 4) = k % (m + 4) + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m + 4), Nat.mod_eq_of_lt (by omega)]
    left; omega
  · have hmod : (k + 1) % (m + 4) = 0 := by
      have hk := Nat.div_add_mod k (m + 4)
      rw [h2] at hk
      rw [show k + 1 = (m + 4) * (k / (m + 4) + 1) by rw [mul_add, mul_one]; omega,
        Nat.mul_mod_right]
    right; omega

private lemma adj_finMod_succ (m k : ℕ) :
    (cycleGraph (m + 4)).Adj (finMod m k) (finMod m (k + 1)) := by
  rw [cycleGraph_adj']
  right
  rcases finMod_step_val m k with h | h
  · have hle : finMod m k ≤ finMod m (k + 1) := by change (finMod m k).val ≤ _; omega
    rw [Fin.sub_val_of_le hle]; omega
  · have hlt : finMod m (k + 1) < finMod m k := by change (finMod m (k + 1)).val < _; omega
    rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)]
    have h1 := (finMod m k).isLt
    have h2 := (finMod m (k + 1)).isLt
    omega

private def finModWalk (m : ℕ) : ∀ k : ℕ, (cycleGraph (m + 4)).Walk (finMod m 0) (finMod m k)
  | 0 => .nil
  | k + 1 => (finModWalk m k).append (.cons (adj_finMod_succ m k) .nil)

private lemma walkStepSum_finModWalk (m k : ℕ) :
    walkStepSum (cycStep m) (finModWalk m k) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep : cycStep m (finMod m k) (finMod m (k + 1)) = 1 := by
      dsimp only [cycStep]
      split_ifs with h h2
      · rfl
      · exact False.elim (h (finMod_step_val m k))
      · exact False.elim (h (finMod_step_val m k))
    rw [finModWalk, walkStepSum_append, ih, walkStepSum, walkStepSum, hstep]
    push_cast; ring

/-- For every integer $m \ge 4$ and basepoint `v₀ : Fin m`, the third Lewis subgroup of the cycle
graph `cycleGraph m` is a proper subgroup (`≠ ⊤`). -/
theorem lewisSubgroup_three_cycleGraph_ne_top {m : ℕ} (hm : 4 ≤ m) (v₀ : Fin m) :
    (cycleGraph m).lewisSubgroup v₀ 3 ≠ ⊤ := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 4 := ⟨m - 4, by omega⟩
  have hconn : (cycleGraph (k + 4)).Connected := connected_cycleGraph_add_one (n := k + 3)
  rw [ne_eq, lewisSubgroup_eq_top_iff_isRelSimplyConnected_length_le hconn v₀ 3]
  intro hsc
  let loop : (cycleGraph (k + 4)).Walk (finMod k 0) (finMod k 0) :=
    (finModWalk k (k + 4)).copy rfl (Fin.ext (by simp [finMod]))
  have hcell : ∀ {x : Fin (k + 4)} (c : (cycleGraph (k + 4)).Walk x x),
      c.length ≤ 3 → walkStepSum (cycStep k) c = 0 := by
    intro x c hc
    have hmod : (walkStepSum (cycStep k) c : ZMod (k + 4)) = 0 := by
      rw [cast_cycWinding_eq, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hmod
    have hlt : |walkStepSum (cycStep k) c| < ((k + 4 : ℕ) : ℤ) := by
      have := abs_walkStepSum_le (step := cycStep k) (B := 1)
        (fun a b ↦ by dsimp only [cycStep]; split_ifs <;> norm_num) c
      omega
    exact eq_zero_of_dvd_of_abs_lt hmod hlt
  have heq := walkStepSum_eq_of_relHomotopic (cycStep_symm k) hcell (hsc.relHomotopic_nil loop)
  rw [walkStepSum_copy, walkStepSum_finModWalk, show walkStepSum (cycStep k) .nil = 0 from rfl]
    at heq
  omega

end LewisObstructions

end Papers.arxiv_2302_09283

end
