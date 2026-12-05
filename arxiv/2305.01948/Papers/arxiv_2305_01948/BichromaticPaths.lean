module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nevil Anto, Manu Basavaraju, Suresh
   Manjanath Hegde, Shashanka Kulamarva, "Upper bounds on the acyclic chromatic index of
   degenerate graphs", arXiv:2305.01948v1 (2023), https://arxiv.org/abs/2305.01948, DOI:
   https://doi.org/10.1016/j.disc.2024.113898. Original paper copyright (c) 2023-2024 the
   author(s) (2023 arXiv preprint; 2024 Discrete Mathematics publication), licensed under CC BY
   4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2305_01948.PartialColoring

/-!
# Maximal Bichromatic Paths and Critical Paths

This module formalizes alternating bichromatic walks, maximal bichromatic paths, critical paths,
and uniqueness of maximal bichromatic paths through a given vertex under an acyclic edge coloring,
all under standard Lean axioms:

- Alternating bichromatic walks (`WalkAltColors`), maximal bichromatic paths
  (`IsMaxBichromaticPath`), and directed maximal bichromatic paths (`IsMaxDirectedBichPath`).
- Endpoint, walk, and edge-set uniqueness for maximal bichromatic paths containing a given vertex
  under an acyclic edge coloring (`IsMaxBichromaticPath.endpoints_eq_of_mem`,
  `IsMaxBichromaticPath.eq_or_eq_reverse_of_mem`,
  `IsMaxBichromaticPath.edges_toFinset_eq_of_mem`,
  `IsMaxDirectedBichPath.eq_endpoint_of_start`), together with a concrete counterexample on
  `cycleGraph 4` (`exists_distinct_maxBichromaticPaths_cycleGraph_four`) showing that mere
  properness does not suffice.
- Critical paths (`IsCriticalPath`, `HasCriticalPath`), symmetry (`HasCriticalPath.symm`),
  equivalence with bichromatic reachability (`hasCriticalPath_iff_reachable`), first-step tail
  color extraction (`HasCriticalPath.mem_tailColors_of_ne_color`,
  `HasCriticalPath.mem_tailColors`), and endpoint uniqueness.

## Main declarations

- `Papers.arxiv_2305_01948.WalkAltColors`, `Papers.arxiv_2305_01948.IsMaxBichromaticPath`,
  `Papers.arxiv_2305_01948.IsMaxDirectedBichPath`.
- `Papers.arxiv_2305_01948.IsCriticalPath`, `Papers.arxiv_2305_01948.HasCriticalPath`,
  `Papers.arxiv_2305_01948.hasCriticalPath_iff_reachable`,
  `Papers.arxiv_2305_01948.HasCriticalPath.mem_tailColors_of_ne_color`,
  `Papers.arxiv_2305_01948.HasCriticalPath.mem_tailColors`.
- `Papers.arxiv_2305_01948.IsMaxBichromaticPath.endpoints_eq_of_mem`,
  `Papers.arxiv_2305_01948.IsMaxBichromaticPath.eq_or_eq_reverse_of_mem`,
  `Papers.arxiv_2305_01948.IsMaxBichromaticPath.edges_toFinset_eq_of_mem`,
  `Papers.arxiv_2305_01948.IsMaxDirectedBichPath.eq_endpoint_of_start`.
- `Papers.arxiv_2305_01948.exists_distinct_maxBichromaticPaths_cycleGraph_four`.

## Source correspondence

Corresponds to `Degenerate.tex` (`arXiv:2305.01948v1`), Section 2:
- Definition 2 (lines 80–82, `(α, β)`-maximal and `(α, β, u, v)`-maximal bichromatic paths):
  `IsMaxBichromaticPath`, `IsMaxDirectedBichPath`.
- Lemma 1 (lines 86–88): `IsMaxBichromaticPath.endpoints_eq_of_mem`,
  `IsMaxBichromaticPath.eq_or_eq_reverse_of_mem`,
  `IsMaxBichromaticPath.edges_toFinset_eq_of_mem`,
  `IsMaxDirectedBichPath.eq_endpoint_of_start`.
- Definition 3 (lines 90–92, `(α, β, uv)`-critical path): `IsCriticalPath`, `HasCriticalPath`.

## Formalization notes

Lemma 1 (lines 86–88) is written with the wording "proper coloring $f$ of $G$",
whereas the preceding sentence (line 84) notes that the lemma follows from the definition of an
acyclic edge coloring (and line 70 notes that "coloring" stands for acyclic edge coloring when
clear from context). On `cycleGraph 4` with a proper `2`-edge-coloring, two distinct maximal
bichromatic paths share vertex `0` with different endpoints and edge sets
(`exists_distinct_maxBichromaticPaths_cycleGraph_four`); replacing properness by
`IsAcyclicEdgeColoring` yields full uniqueness and matches every invocation in Sections 3 and 4.
-/

public section

namespace Papers.arxiv_2305_01948

open SimpleGraph
open scoped Finset

section BichromaticPaths

variable {V α : Type*} {H : SimpleGraph V}

/-- Inductive predicate asserting that a walk `p : H.Walk u v` alternates colors `a, b, a, b, ...`
under `f`, starting with color `a` at `u`. -/
def WalkAltColors (f : H.EdgeLabeling α) : α → α → ∀ {u v : V}, H.Walk u v → Prop
  | _, _, _, _, .nil => True
  | a, b, _, _, .cons h q => f.get _ _ h = a ∧ WalkAltColors f b a q

@[simp]
theorem walkAltColors_nil (f : H.EdgeLabeling α) (a b : α) (u : V) :
    WalkAltColors f a b (Walk.nil : H.Walk u u) := by
  trivial

@[simp]
theorem walkAltColors_cons {f : H.EdgeLabeling α} {a b : α} {u v w : V}
    (h : H.Adj u v) (q : H.Walk v w) :
    WalkAltColors f a b (.cons h q) ↔ f.get _ _ h = a ∧ WalkAltColors f b a q := by
  rfl

/-- Every edge along an `(a, b)`-alternating walk is colored `a` or `b`. -/
theorem walkAltColors_edgeList {f : H.EdgeLabeling α} :
    ∀ {a b : α} {u v : V} {p : H.Walk u v},
      WalkAltColors f a b p → ∀ e ∈ p.edgeList, f e = a ∨ f e = b
  | _, _, _, _, .nil, _, e, he => by simp at he
  | a, b, _, _, .cons h q, halt, e, he => by
    obtain ⟨hhead, htail⟩ := (walkAltColors_cons h q).mp halt
    simp only [Walk.edgeList_cons, List.mem_cons] at he
    rcases he with rfl | hmem
    · exact Or.inl hhead
    · exact (walkAltColors_edgeList htail e hmem).symm

/-- Transfers an `(a, b)`-alternating walk in `H` into a walk in `f.labelGraph a ⊔ f.labelGraph b`.
-/
def toBichromaticWalk {f : H.EdgeLabeling α} :
    ∀ {a b : α} {u v : V} (p : H.Walk u v),
      WalkAltColors f a b p → (f.labelGraph a ⊔ f.labelGraph b).Walk u v
  | _, _, _, _, .nil, _ => .nil
  | a, b, _, _, .cons h q, halt =>
    let hhead := ((walkAltColors_cons h q).mp halt).1
    let htail := ((walkAltColors_cons h q).mp halt).2
    .cons (Or.inl ((EdgeLabeling.labelGraph_adj _ _).mpr ⟨h, hhead⟩))
      ((toBichromaticWalk q htail).mapLe
        (le_of_eq (sup_comm (f.labelGraph b) (f.labelGraph a))))

/-- A non-nil simple path `p : H.Walk u v` is an `(a, b)`-maximal bichromatic path if its edges
alternate between `a` and `b` and neither endpoint can be extended to another vertex in
`f.labelGraph a ⊔ f.labelGraph b` outside `p.support`. -/
def IsMaxBichromaticPath (f : H.EdgeLabeling α) (a b : α) {u v : V} (p : H.Walk u v) : Prop :=
  p.IsPath ∧ ¬ p.Nil ∧ (WalkAltColors f a b p ∨ WalkAltColors f b a p) ∧
    (∀ w, (f.labelGraph a ⊔ f.labelGraph b).Adj u w → w ∈ p.support) ∧
    (∀ w, (f.labelGraph a ⊔ f.labelGraph b).Adj v w → w ∈ p.support)

/-- Definitional expansion of `IsMaxBichromaticPath`. -/
theorem isMaxBichromaticPath_def (f : H.EdgeLabeling α) (a b : α) {u v : V} (p : H.Walk u v) :
    IsMaxBichromaticPath f a b p =
      (p.IsPath ∧ ¬ p.Nil ∧ (WalkAltColors f a b p ∨ WalkAltColors f b a p) ∧
        (∀ w, (f.labelGraph a ⊔ f.labelGraph b).Adj u w → w ∈ p.support) ∧
        (∀ w, (f.labelGraph a ⊔ f.labelGraph b).Adj v w → w ∈ p.support)) := by
  rfl

/-- Logical characterization of `IsMaxBichromaticPath`. -/
@[grind =]
theorem isMaxBichromaticPath_iff {f : H.EdgeLabeling α} {a b : α} {u v : V} {p : H.Walk u v} :
    IsMaxBichromaticPath f a b p ↔
      p.IsPath ∧ ¬ p.Nil ∧ (WalkAltColors f a b p ∨ WalkAltColors f b a p) ∧
        (∀ w, (f.labelGraph a ⊔ f.labelGraph b).Adj u w → w ∈ p.support) ∧
        (∀ w, (f.labelGraph a ⊔ f.labelGraph b).Adj v w → w ∈ p.support) := by
  rfl

/-- An `(a, b, u, v)`-maximal bichromatic path starts at `u` with color `a` and ends at `v`. -/
def IsMaxDirectedBichPath (f : H.EdgeLabeling α) (a b : α) {u v : V} (p : H.Walk u v) : Prop :=
  p.IsPath ∧ ¬ p.Nil ∧ WalkAltColors f a b p ∧
    (∀ w, (f.labelGraph a ⊔ f.labelGraph b).Adj u w → w ∈ p.support) ∧
    (∀ w, (f.labelGraph a ⊔ f.labelGraph b).Adj v w → w ∈ p.support)

/-- Definitional expansion of `IsMaxDirectedBichPath`. -/
theorem isMaxDirectedBichPath_def (f : H.EdgeLabeling α) (a b : α) {u v : V} (p : H.Walk u v) :
    IsMaxDirectedBichPath f a b p =
      (p.IsPath ∧ ¬ p.Nil ∧ WalkAltColors f a b p ∧
        (∀ w, (f.labelGraph a ⊔ f.labelGraph b).Adj u w → w ∈ p.support) ∧
        (∀ w, (f.labelGraph a ⊔ f.labelGraph b).Adj v w → w ∈ p.support)) := by
  rfl

/-- Logical characterization of `IsMaxDirectedBichPath`. -/
@[grind =]
theorem isMaxDirectedBichPath_iff {f : H.EdgeLabeling α} {a b : α} {u v : V} {p : H.Walk u v} :
    IsMaxDirectedBichPath f a b p ↔
      p.IsPath ∧ ¬ p.Nil ∧ WalkAltColors f a b p ∧
        (∀ w, (f.labelGraph a ⊔ f.labelGraph b).Adj u w → w ∈ p.support) ∧
        (∀ w, (f.labelGraph a ⊔ f.labelGraph b).Adj v w → w ∈ p.support) := by
  rfl

/-- An `(a, b, uv)`-critical path is an `(a, b, u, v)`-maximal bichromatic path that ends at `v`
with an edge colored `a` (so its reversal starts at `v` with color `a`). -/
def IsCriticalPath (f : H.EdgeLabeling α) (a b : α) {u v : V} (p : H.Walk u v) : Prop :=
  IsMaxDirectedBichPath f a b p ∧ WalkAltColors f a b p.reverse

/-- Definitional expansion of `IsCriticalPath`. -/
theorem isCriticalPath_def (f : H.EdgeLabeling α) (a b : α) {u v : V} (p : H.Walk u v) :
    IsCriticalPath f a b p = (IsMaxDirectedBichPath f a b p ∧ WalkAltColors f a b p.reverse) := by
  rfl

/-- Logical characterization of `IsCriticalPath`. -/
@[grind =]
theorem isCriticalPath_iff {f : H.EdgeLabeling α} {a b : α} {u v : V} {p : H.Walk u v} :
    IsCriticalPath f a b p ↔ IsMaxDirectedBichPath f a b p ∧ WalkAltColors f a b p.reverse := by
  rfl

/-- Existence of an `(a, b, uv)`-critical path with respect to `f`. -/
def HasCriticalPath (f : H.EdgeLabeling α) (a b : α) (u v : V) : Prop :=
  ∃ p : H.Walk u v, IsCriticalPath f a b p

/-- Definitional expansion of `HasCriticalPath`. -/
theorem hasCriticalPath_def (f : H.EdgeLabeling α) (a b : α) (u v : V) :
    HasCriticalPath f a b u v = ∃ p : H.Walk u v, IsCriticalPath f a b p := by
  rfl

/-- Logical characterization of `HasCriticalPath`. -/
@[grind =]
theorem hasCriticalPath_iff {f : H.EdgeLabeling α} {a b : α} {u v : V} :
    HasCriticalPath f a b u v ↔ ∃ p : H.Walk u v, IsCriticalPath f a b p := by
  rfl

/-- Reversing an `(a, b, uv)`-critical path yields an `(a, b, vu)`-critical path. -/
theorem IsCriticalPath.reverse {f : H.EdgeLabeling α} {a b : α} {u v : V} {p : H.Walk u v}
    (hp : IsCriticalPath f a b p) : IsCriticalPath f a b p.reverse := by
  rw [isCriticalPath_iff, isMaxDirectedBichPath_iff] at hp ⊢
  obtain ⟨⟨hpath, hnil, halt, hleft, hright⟩, hrev⟩ := hp
  have huv : u ≠ v := by
    rintro rfl
    cases p with
    | nil => exact hnil .nil
    | cons _ q => exact (List.nodup_cons.mp hpath.support_nodup).1 q.end_mem_support
  refine ⟨⟨hpath.reverse, Walk.not_nil_of_ne huv.symm, hrev, ?_, ?_⟩, ?_⟩
  · intro w hw
    rw [Walk.support_reverse, List.mem_reverse]
    exact hright w hw
  · intro w hw
    rw [Walk.support_reverse, List.mem_reverse]
    exact hleft w hw
  · rwa [Walk.reverse_reverse]

/-- Symmetry of `HasCriticalPath` in its endpoint pair `(u, v)`. -/
theorem HasCriticalPath.symm {f : H.EdgeLabeling α} {a b : α} {u v : V}
    (h : HasCriticalPath f a b u v) : HasCriticalPath f a b v u := by
  rw [hasCriticalPath_iff] at h ⊢
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, hp.reverse⟩

private lemma isPath_loop_nil {G : SimpleGraph V} {u : V} {p : G.Walk u u} (hp : p.IsPath) :
    p.Nil := by
  cases p with
  | nil => exact .nil
  | cons _ q => exact ((List.nodup_cons.mp hp.support_nodup).1 q.end_mem_support).elim

private lemma ne_of_isPath_not_nil {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    (hnil : ¬ p.Nil) : u ≠ v := by
  rintro rfl
  exact hnil (isPath_loop_nil hp)

/-- In a proper edge coloring `f`, every vertex `z` has degree at most `2` in any two-color
subgraph `f.labelGraph a ⊔ f.labelGraph b`. -/
theorem bichromatic_deg_le_two {f : H.EdgeLabeling α} (hf : H.IsProperEdgeColoring f)
    (a b : α) (z w₁ w₂ w₃ : V)
    (h₁ : (f.labelGraph a ⊔ f.labelGraph b).Adj z w₁)
    (h₂ : (f.labelGraph a ⊔ f.labelGraph b).Adj z w₂)
    (h₃ : (f.labelGraph a ⊔ f.labelGraph b).Adj z w₃) : w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃ := by
  simp only [sup_adj, EdgeLabeling.labelGraph_adj] at h₁ h₂ h₃
  rcases h₁ with ⟨h₁, c₁⟩ | ⟨h₁, c₁⟩ <;> rcases h₂ with ⟨h₂, c₂⟩ | ⟨h₂, c₂⟩ <;>
    rcases h₃ with ⟨h₃, c₃⟩ | ⟨h₃, c₃⟩ <;>
    first
    | exact Or.inl (get_injOn_neighborFinset hf h₁ h₂ (c₁.trans c₂.symm))
    | exact Or.inr (Or.inl (get_injOn_neighborFinset hf h₁ h₃ (c₁.trans c₃.symm)))
    | exact Or.inr (Or.inr (get_injOn_neighborFinset hf h₂ h₃ (c₂.trans c₃.symm)))

private lemma eq_of_isPath_of_deg_le_two_aux {B : SimpleGraph V}
    (hdeg2 : ∀ z w₁ w₂ w₃, B.Adj z w₁ → B.Adj z w₂ → B.Adj z w₃ → w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃)
    {a b : V}
    (ha : ∀ w₁ w₂, B.Adj a w₁ → B.Adj a w₂ → w₁ = w₂)
    (hb : ∀ w₁ w₂, B.Adj b w₁ → B.Adj b w₂ → w₁ = w₂) :
    ∀ {u r : V} (p : B.Walk u a) (q : B.Walk u b),
      p.IsPath → q.IsPath → B.Adj u r → r ∉ p.support → r ∉ q.support → a = b
  | _, _, .nil, .nil, _, _, _, _, _ => rfl
  | u, r, .nil, .cons (v := v) h₂ q', _, _, hr, _, hrq => by
    have hvr : v = r := ha v r h₂ hr
    refine False.elim (hrq ?_)
    rw [Walk.support_cons]
    exact List.mem_cons_of_mem u (hvr ▸ q'.start_mem_support)
  | u, r, .cons (v := v) h₁ p', .nil, _, _, hr, hrp, _ => by
    have hvr : v = r := hb v r h₁ hr
    refine False.elim (hrp ?_)
    rw [Walk.support_cons]
    exact List.mem_cons_of_mem u (hvr ▸ p'.start_mem_support)
  | u, r, .cons (v := v₁) h₁ p', .cons (v := v₂) h₂ q', hp, hq, hr, hrp, hrq => by
    have hv₁r : r ≠ v₁ := fun h ↦ hrp <| by
      rw [Walk.support_cons]
      exact List.mem_cons_of_mem u (h ▸ p'.start_mem_support)
    have hv₂r : r ≠ v₂ := fun h ↦ hrq <| by
      rw [Walk.support_cons]
      exact List.mem_cons_of_mem u (h ▸ q'.start_mem_support)
    have hv : v₁ = v₂ := by
      rcases hdeg2 u r v₁ v₂ hr h₁ h₂ with h | h | h
      · exact False.elim (hv₁r h)
      · exact False.elim (hv₂r h)
      · exact h
    subst hv
    exact eq_of_isPath_of_deg_le_two_aux hdeg2 ha hb p' q' hp.of_cons hq.of_cons h₁.symm
      (List.nodup_cons.mp hp.support_nodup).1 (List.nodup_cons.mp hq.support_nodup).1

/-- In a graph of maximum degree at most `2`, three pairwise distinct vertices of degree at most
`1` cannot lie in the same connected component. -/
theorem not_reachable_both_of_deg_le_two {B : SimpleGraph V}
    (hdeg2 : ∀ z w₁ w₂ w₃, B.Adj z w₁ → B.Adj z w₂ → B.Adj z w₃ → w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃)
    {x a b : V} (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b)
    (hx : ∀ w₁ w₂, B.Adj x w₁ → B.Adj x w₂ → w₁ = w₂)
    (ha : ∀ w₁ w₂, B.Adj a w₁ → B.Adj a w₂ → w₁ = w₂)
    (hb : ∀ w₁ w₂, B.Adj b w₁ → B.Adj b w₂ → w₁ = w₂) :
    ¬ B.Reachable x a ∨ ¬ B.Reachable x b := by
  by_contra h
  push Not at h
  obtain ⟨p, hp⟩ := h.1.exists_isPath
  obtain ⟨q, hq⟩ := h.2.exists_isPath
  cases p with
  | nil => exact hxa rfl
  | cons h₁ p' =>
    cases q with
    | nil => exact hxb rfl
    | cons h₂ q' =>
      have hv := hx _ _ h₁ h₂
      subst hv
      exact hab (eq_of_isPath_of_deg_le_two_aux hdeg2 ha hb p' q' hp.of_cons hq.of_cons h₁.symm
        (List.nodup_cons.mp hp.support_nodup).1 (List.nodup_cons.mp hq.support_nodup).1)

/-- In a proper edge coloring `f`, if color `b` is absent at `v`, then `v` has degree at most `1`
in `f.labelGraph a ⊔ f.labelGraph b`. -/
theorem deg_le_one_in_bichromatic_of_not_mem [Fintype V] [DecidableRel H.Adj]
    [DecidableEq α] {f : H.EdgeLabeling α} (hf : H.IsProperEdgeColoring f)
    {a b : α} {v : V} (hb : b ∉ incidentColors f v) :
    ∀ w₁ w₂, (f.labelGraph a ⊔ f.labelGraph b).Adj v w₁ →
      (f.labelGraph a ⊔ f.labelGraph b).Adj v w₂ → w₁ = w₂ := by
  intro w₁ w₂ h₁ h₂
  simp only [sup_adj, EdgeLabeling.labelGraph_adj] at h₁ h₂
  rcases h₁ with ⟨h₁, c₁⟩ | ⟨h₁, c₁⟩ <;> rcases h₂ with ⟨h₂, c₂⟩ | ⟨h₂, c₂⟩
  · exact get_injOn_neighborFinset hf h₁ h₂ (c₁.trans c₂.symm)
  · exact False.elim (hb (mem_incidentColors.mpr ⟨w₂, h₂, c₂⟩))
  · exact False.elim (hb (mem_incidentColors.mpr ⟨w₁, h₁, c₁⟩))
  · exact False.elim (hb (mem_incidentColors.mpr ⟨w₁, h₁, c₁⟩))

private lemma walk_mapLe_trans {G₁ G₂ G₃ : SimpleGraph V} (h₁₂ : G₁ ≤ G₂) (h₂₃ : G₂ ≤ G₃)
    {u v : V} (p : G₁.Walk u v) : (p.mapLe h₁₂).mapLe h₂₃ = p.mapLe (h₁₂.trans h₂₃) := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Support of `toBichromaticWalk p hp` agrees with `p.support`. -/
theorem toBichromaticWalk_support {f : H.EdgeLabeling α} :
    ∀ {a b : α} {u v : V} (p : H.Walk u v) (hp : WalkAltColors f a b p),
      (toBichromaticWalk p hp).support = p.support
  | _, _, _, _, .nil, _ => rfl
  | a, b, _, _, .cons h q, halt => by
    simp [toBichromaticWalk,
      toBichromaticWalk_support q ((walkAltColors_cons h q).mp halt).2]

/-- Edge list of `toBichromaticWalk p hp` agrees with `p.edges`. -/
theorem toBichromaticWalk_edges {f : H.EdgeLabeling α} :
    ∀ {a b : α} {u v : V} (p : H.Walk u v) (hp : WalkAltColors f a b p),
      (toBichromaticWalk p hp).edges = p.edges
  | _, _, _, _, .nil, _ => rfl
  | a, b, _, _, .cons h q, halt => by
    simp [toBichromaticWalk,
      toBichromaticWalk_edges q ((walkAltColors_cons h q).mp halt).2]

private lemma mapLe_toBichromaticWalk {f : H.EdgeLabeling α} :
    ∀ {a b : α} {u v : V} (p : H.Walk u v) (hp : WalkAltColors f a b p)
      (hle : f.labelGraph a ⊔ f.labelGraph b ≤ H),
      (toBichromaticWalk p hp).mapLe hle = p
  | _, _, _, _, .nil, _, _ => rfl
  | a, b, _, _, .cons h q, halt, hle => by
    change Walk.cons _ (((toBichromaticWalk q _).mapLe _).mapLe hle) = Walk.cons h q
    congr 1
    rw [walk_mapLe_trans]
    exact mapLe_toBichromaticWalk q ((walkAltColors_cons h q).mp halt).2 _

/-- `toBichromaticWalk` preserves `Walk.IsPath`. -/
theorem toBichromaticWalk_isPath {f : H.EdgeLabeling α} {a b : α} {u v : V}
    {p : H.Walk u v} (hp : p.IsPath) (halt : WalkAltColors f a b p) :
    (toBichromaticWalk p halt).IsPath := by
  rw [Walk.isPath_def, toBichromaticWalk_support p halt]
  exact hp.support_nodup

private lemma altColors_of_isPath_bichromatic [Fintype V] [DecidableRel H.Adj] [DecidableEq α]
    {f : H.EdgeLabeling α} (hf : H.IsProperEdgeColoring f) :
    ∀ (n : ℕ) {c₁ c₂ : α} {x y : V} (r : (f.labelGraph c₁ ⊔ f.labelGraph c₂).Walk x y),
      r.length = n → r.IsPath →
      (c₂ ∉ incidentColors f x ∨
        ∃ p : V, ∃ hp : H.Adj p x, f.get p x hp = c₂ ∧ p ∉ r.support) →
      WalkAltColors f c₁ c₂ (r.mapLe (sup_le f.labelGraph_le f.labelGraph_le))
  | 0, _, _, _, _, .nil, _, _, _ => by simp
  | 0, _, _, _, _, .cons _ _, hlen, _, _ => by simp at hlen
  | _ + 1, _, _, _, _, .nil, hlen, _, _ => by simp at hlen
  | n + 1, c₁, c₂, x, y, .cons (v := z) hxz r', hlen, hr, hprev => by
    have hxz_col : f.get x z (sup_le f.labelGraph_le f.labelGraph_le hxz) = c₁ := by
      rcases hxz with hc₁ | hc₂
      · exact ((EdgeLabeling.labelGraph_adj x z).mp hc₁).2
      · obtain ⟨hadj, hcol⟩ := (EdgeLabeling.labelGraph_adj x z).mp hc₂
        rcases hprev with hnone | ⟨p, hp, hpcol, hpnot⟩
        · exact (hnone (mem_incidentColors.mpr ⟨z, hadj, hcol⟩)).elim
        · have hzp : z = p := get_injOn_neighborFinset hf hadj hp.symm
            (hcol.trans ((f.get_comm x p hp).symm.trans hpcol).symm)
          exact (hpnot (by
            rw [Walk.support_cons, ← hzp]
            exact List.mem_cons_of_mem x r'.start_mem_support)).elim
    refine (walkAltColors_cons _ _).mpr ⟨hxz_col, ?_⟩
    let rSwap : (f.labelGraph c₂ ⊔ f.labelGraph c₁).Walk z y :=
      r'.mapLe (le_of_eq (sup_comm (f.labelGraph c₁) (f.labelGraph c₂)))
    have hrSwap_len : rSwap.length = n := by
      simp only [rSwap, Walk.length_mapLe]
      simpa [Walk.length_cons] using hlen
    have hrSwap_path : rSwap.IsPath := hr.of_cons.mapLe _
    have hx_not_supp : x ∉ rSwap.support := by
      rw [Walk.support_mapLe_eq_support]
      exact (List.nodup_cons.mp hr.support_nodup).1
    have hih := altColors_of_isPath_bichromatic hf n rSwap hrSwap_len hrSwap_path
      (Or.inr ⟨x, sup_le f.labelGraph_le f.labelGraph_le hxz, hxz_col, hx_not_supp⟩)
    rwa [walk_mapLe_trans] at hih

/-- Under a proper partial edge coloring `f`, if `u ≠ v` and color `b` is absent at both `u` and
`v`, then an `(a, b, uv)`-critical path exists iff `u` and `v` lie in the same connected component
of `f.labelGraph a ⊔ f.labelGraph b`. -/
theorem hasCriticalPath_iff_reachable [Fintype V] [DecidableRel H.Adj] [DecidableEq α]
    {f : H.EdgeLabeling α} (hf : H.IsProperEdgeColoring f) {a b : α} {u v : V}
    (huv_ne : u ≠ v) (hbu : b ∉ incidentColors f u) (hbv : b ∉ incidentColors f v) :
    HasCriticalPath f a b u v ↔ (f.labelGraph a ⊔ f.labelGraph b).Reachable u v := by
  simp only [hasCriticalPath_iff, isCriticalPath_iff, isMaxDirectedBichPath_iff]
  constructor
  · rintro ⟨p, ⟨_, _, halt, _, _⟩, _⟩
    exact ⟨toBichromaticWalk p halt⟩
  · intro hreach
    obtain ⟨q, hq⟩ := hreach.exists_isPath
    let hle : f.labelGraph a ⊔ f.labelGraph b ≤ H := sup_le f.labelGraph_le f.labelGraph_le
    let p := q.mapLe hle
    have hp : p.IsPath := hq.mapLe hle
    have hpnil : ¬ p.Nil := Walk.not_nil_of_ne huv_ne
    have halt : WalkAltColors f a b p :=
      altColors_of_isPath_bichromatic hf q.length q rfl hq (Or.inl hbu)
    have hrev : p.reverse = q.reverse.mapLe hle := Walk.reverse_mapLe hle q
    have halt_rev : WalkAltColors f a b p.reverse := by
      rw [hrev]
      exact altColors_of_isPath_bichromatic hf q.reverse.length q.reverse rfl hq.reverse
        (Or.inl hbv)
    have hmax_left : ∀ w, (f.labelGraph a ⊔ f.labelGraph b).Adj u w → w ∈ p.support := by
      intro w hadj
      cases q with
      | nil => exact (huv_ne rfl).elim
      | @cons _ z _ hqz q' =>
        have hcol_z : f.get u z (hle hqz) = a := ((walkAltColors_cons _ _).mp halt).1
        rcases hadj with ha | hb
        · obtain ⟨hux, hcol_w⟩ := (EdgeLabeling.labelGraph_adj u w).mp ha
          have hwz : w = z :=
            get_injOn_neighborFinset hf hux (hle hqz) (hcol_w.trans hcol_z.symm)
          rw [hwz, Walk.support_mapLe_eq_support, Walk.support_cons]
          exact List.mem_cons_of_mem u q'.start_mem_support
        · obtain ⟨hux, hcol_w⟩ := (EdgeLabeling.labelGraph_adj u w).mp hb
          exact (hbu (mem_incidentColors.mpr ⟨w, hux, hcol_w⟩)).elim
    have hmax_right : ∀ w, (f.labelGraph a ⊔ f.labelGraph b).Adj v w → w ∈ p.support := by
      intro w hadj
      have hrev_nil : ¬ q.reverse.Nil := Walk.not_nil_of_ne huv_ne.symm
      rw [← List.mem_reverse, ← p.support_reverse, hrev]
      rw [hrev] at halt_rev
      cases hqr : q.reverse with
      | nil => exact (hrev_nil (by simp [hqr])).elim
      | @cons _ z _ hqz q' =>
        rw [hqr] at halt_rev
        have hcol_z : f.get v z (hle hqz) = a := ((walkAltColors_cons _ _).mp halt_rev).1
        rcases hadj with ha | hb
        · obtain ⟨hvx, hcol_w⟩ := (EdgeLabeling.labelGraph_adj v w).mp ha
          have hwz : w = z :=
            get_injOn_neighborFinset hf hvx (hle hqz) (hcol_w.trans hcol_z.symm)
          rw [hwz, Walk.support_mapLe_eq_support, Walk.support_cons]
          exact List.mem_cons_of_mem v q'.start_mem_support
        · obtain ⟨hvx, hcol_w⟩ := (EdgeLabeling.labelGraph_adj v w).mp hb
          exact (hbv (mem_incidentColors.mpr ⟨w, hvx, hcol_w⟩)).elim
    exact ⟨p, ⟨hp, hpnil, halt, hmax_left, hmax_right⟩, halt_rev⟩

/-- An `(a, b, uv)`-critical path witnesses reachability in `f.labelGraph a ⊔ f.labelGraph b`. -/
theorem HasCriticalPath.reachable {f : H.EdgeLabeling α} {a b : α} {u v : V}
    (hcrit : HasCriticalPath f a b u v) : (f.labelGraph a ⊔ f.labelGraph b).Reachable u v := by
  obtain ⟨p, hp⟩ := hasCriticalPath_iff.mp hcrit
  obtain ⟨⟨_, _, halt, _, _⟩, _⟩ := isCriticalPath_iff.mp hp
  exact ⟨toBichromaticWalk p halt⟩

/-- Endpoints of an `(a, b, uv)`-critical path are distinct. -/
theorem HasCriticalPath.ne {f : H.EdgeLabeling α} {a b : α} {u v : V}
    (hcrit : HasCriticalPath f a b u v) : u ≠ v := by
  obtain ⟨p, hp⟩ := hasCriticalPath_iff.mp hcrit
  obtain ⟨⟨hpath, hpnil, _, _, _⟩, _⟩ := isCriticalPath_iff.mp hp
  exact ne_of_isPath_not_nil hpath hpnil

/-- If an `(a, b, uv)`-critical path exists under a proper coloring `f` and `s(u, v)` is not
already colored `a` in `f`, then there is a neighbor `u'` of `u` joined by an `a`-colored edge
such that `b ∈ tailColors f u u'`. -/
theorem HasCriticalPath.mem_tailColors_of_ne_color [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [DecidableEq α] {f : H.EdgeLabeling α} (hf : H.IsProperEdgeColoring f)
    {a b : α} {u v : V} (huv_col : ∀ h : H.Adj u v, f.get u v h ≠ a)
    (hcrit : HasCriticalPath f a b u v) :
    ∃ u' : V, ∃ h : H.Adj u u', f.get u u' h = a ∧ b ∈ tailColors f u u' := by
  obtain ⟨p, hp_crit⟩ := hasCriticalPath_iff.mp hcrit
  obtain ⟨⟨hp, hpnil, halt, _, _⟩, halt_rev⟩ := isCriticalPath_iff.mp hp_crit
  cases p with
  | nil => exact (hpnil .nil).elim
  | @cons _ u' _ hu' q =>
    obtain ⟨hcol_u, hq_alt⟩ := (walkAltColors_cons hu' q).mp halt
    cases q with
    | nil => exact (huv_col hu' hcol_u).elim
    | @cons _ u'' _ hu'' r =>
      cases r with
      | nil =>
        have hne : u ≠ v := by
          have hnd := hp.support_nodup
          simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, not_or] at hnd
          exact hnd.1.2
        have hrev : (Walk.cons hu' (Walk.cons hu'' Walk.nil)).reverse =
            Walk.cons hu''.symm (Walk.cons hu'.symm Walk.nil) := by simp [Walk.reverse_cons]
        rw [hrev] at halt_rev
        have hba : f.get v u' hu''.symm = a := ((walkAltColors_cons _ _).mp halt_rev).1
        have heq_uv : u = v := get_injOn_neighborFinset hf hu'.symm hu''
          ((f.get_comm u u' hu'.symm).trans
            (hcol_u.trans (hba.symm.trans (f.get_comm u' v hu''.symm))))
        exact (hne heq_uv).elim
      | @cons _ _ _ _ _ =>
        have hcol_u' : f.get u' u'' hu'' = b := ((walkAltColors_cons _ _).mp hq_alt).1
        have hu''_ne : u'' ≠ u := by
          have hnd := ((Walk.cons_isPath_iff _ _).mp hp).2
          intro heq
          subst heq
          exact hnd (by simp [Walk.support_cons])
        exact ⟨u', hu', hcol_u, mem_tailColors.mpr ⟨u'', hu'', hu''_ne, hcol_u'⟩⟩

/-- If `¬ H.Adj u v` and an `(a, b, uv)`-critical path exists under a proper coloring `f`, then
there is a neighbor `u'` of `u` joined by an `a`-colored edge such that `b ∈ tailColors f u u'`. -/
theorem HasCriticalPath.mem_tailColors [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    [DecidableEq α] {f : H.EdgeLabeling α} (hf : H.IsProperEdgeColoring f) {a b : α} {u v : V}
    (huv_not : ¬ H.Adj u v) (hcrit : HasCriticalPath f a b u v) :
    ∃ u' : V, ∃ h : H.Adj u u', f.get u u' h = a ∧ b ∈ tailColors f u u' :=
  hcrit.mem_tailColors_of_ne_color hf (fun h ↦ (huv_not h).elim)

private lemma maxBichromaticPath_toWalk {f : H.EdgeLabeling α} {a b : α} {u v : V}
    {p : H.Walk u v} (hp : IsMaxBichromaticPath f a b p) :
    ∃ q : (f.labelGraph a ⊔ f.labelGraph b).Walk u v,
      q.IsPath ∧ q.support = p.support ∧ q.edges = p.edges ∧
      q.mapLe (sup_le f.labelGraph_le f.labelGraph_le) = p := by
  obtain ⟨hpath, _, halt_or, _, _⟩ := isMaxBichromaticPath_iff.mp hp
  rcases halt_or with h | h
  · exact ⟨toBichromaticWalk p h, toBichromaticWalk_isPath hpath h,
      toBichromaticWalk_support p h, toBichromaticWalk_edges p h,
      mapLe_toBichromaticWalk p h _⟩
  · let q := (toBichromaticWalk p h).mapLe (le_of_eq (sup_comm (f.labelGraph b) (f.labelGraph a)))
    refine ⟨q, (toBichromaticWalk_isPath hpath h).mapLe _,
      by simp [q, toBichromaticWalk_support], by simp [q, toBichromaticWalk_edges], ?_⟩
    dsimp only [q]
    rw [walk_mapLe_trans]
    exact mapLe_toBichromaticWalk p h _

/-- Every left endpoint of a maximal bichromatic path has degree at most `1` in
`f.labelGraph a ⊔ f.labelGraph b` when `f` is acyclic. -/
theorem IsMaxBichromaticPath.deg_le_one_left {f : H.EdgeLabeling α}
    (hf : H.IsAcyclicEdgeColoring f) {a b : α} {u v : V} {p : H.Walk u v}
    (hp : IsMaxBichromaticPath f a b p) :
    ∀ w₁ w₂, (f.labelGraph a ⊔ f.labelGraph b).Adj u w₁ →
      (f.labelGraph a ⊔ f.labelGraph b).Adj u w₂ → w₁ = w₂ := by
  obtain ⟨q, hq, hsupp, _, _⟩ := maxBichromaticPath_toWalk hp
  obtain ⟨_, _, _, hmax_l, _⟩ := isMaxBichromaticPath_iff.mp hp
  intro w₁ w₂ h₁ h₂
  have hw₁ : w₁ ∈ q.support := hsupp ▸ hmax_l w₁ h₁
  have hw₂ : w₂ ∈ q.support := hsupp ▸ hmax_l w₂ h₂
  exact ((hf.isAcyclic_sup a b).eq_snd_of_adj_start hq h₁ hw₁).trans
    ((hf.isAcyclic_sup a b).eq_snd_of_adj_start hq h₂ hw₂).symm

/-- Every right endpoint of a maximal bichromatic path has degree at most `1` in
`f.labelGraph a ⊔ f.labelGraph b` when `f` is acyclic. -/
theorem IsMaxBichromaticPath.deg_le_one_right {f : H.EdgeLabeling α}
    (hf : H.IsAcyclicEdgeColoring f) {a b : α} {u v : V} {p : H.Walk u v}
    (hp : IsMaxBichromaticPath f a b p) :
    ∀ w₁ w₂, (f.labelGraph a ⊔ f.labelGraph b).Adj v w₁ →
      (f.labelGraph a ⊔ f.labelGraph b).Adj v w₂ → w₁ = w₂ := by
  obtain ⟨q, hq, hsupp, _, _⟩ := maxBichromaticPath_toWalk hp
  obtain ⟨_, _, _, _, hmax_r⟩ := isMaxBichromaticPath_iff.mp hp
  intro w₁ w₂ h₁ h₂
  have hw₁ : w₁ ∈ q.support := hsupp ▸ hmax_r w₁ h₁
  have hw₂ : w₂ ∈ q.support := hsupp ▸ hmax_r w₂ h₂
  exact ((hf.isAcyclic_sup a b).eq_penultimate_of_adj_end hq h₁ hw₁).trans
    ((hf.isAcyclic_sup a b).eq_penultimate_of_adj_end hq h₂ hw₂).symm

/-- Endpoint uniqueness: any two `(a, b)`-maximal bichromatic paths sharing a vertex `z` in an
acyclic edge coloring have the same endpoint set. -/
theorem IsMaxBichromaticPath.endpoints_eq_of_mem {f : H.EdgeLabeling α}
    (hf : H.IsAcyclicEdgeColoring f) {a b : α} {u₁ v₁ u₂ v₂ z : V}
    {p₁ : H.Walk u₁ v₁} {p₂ : H.Walk u₂ v₂}
    (hp₁ : IsMaxBichromaticPath f a b p₁) (hp₂ : IsMaxBichromaticPath f a b p₂)
    (hz₁ : z ∈ p₁.support) (hz₂ : z ∈ p₂.support) :
    (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  classical
  obtain ⟨q₁, _, hs₁, _, _⟩ := maxBichromaticPath_toWalk hp₁
  obtain ⟨q₂, _, hs₂, _, _⟩ := maxBichromaticPath_toWalk hp₂
  obtain ⟨hp₁_path, hp₁_nil, _, _, _⟩ := isMaxBichromaticPath_iff.mp hp₁
  obtain ⟨hp₂_path, hp₂_nil, _, _, _⟩ := isMaxBichromaticPath_iff.mp hp₂
  have hne₁ : u₁ ≠ v₁ := ne_of_isPath_not_nil hp₁_path hp₁_nil
  have hne₂ : u₂ ≠ v₂ := ne_of_isPath_not_nil hp₂_path hp₂_nil
  have hz₁' : z ∈ q₁.support := hs₁ ▸ hz₁
  have hz₂' : z ∈ q₂.support := hs₂ ▸ hz₂
  have hr_u₂_u₁ : (f.labelGraph a ⊔ f.labelGraph b).Reachable u₂ u₁ :=
    ⟨(q₂.takeUntil z hz₂').append (q₁.takeUntil z hz₁').reverse⟩
  have hr_u₂_v₁ : (f.labelGraph a ⊔ f.labelGraph b).Reachable u₂ v₁ :=
    ⟨(q₂.takeUntil z hz₂').append (q₁.dropUntil z hz₁')⟩
  have hr_v₂_u₁ : (f.labelGraph a ⊔ f.labelGraph b).Reachable v₂ u₁ :=
    ⟨(q₂.dropUntil z hz₂').reverse.append (q₁.takeUntil z hz₁').reverse⟩
  have hr_v₂_v₁ : (f.labelGraph a ⊔ f.labelGraph b).Reachable v₂ v₁ :=
    ⟨(q₂.dropUntil z hz₂').reverse.append (q₁.dropUntil z hz₁')⟩
  have hu₂ : u₂ = u₁ ∨ u₂ = v₁ := by
    by_contra hnot
    push Not at hnot
    rcases not_reachable_both_of_deg_le_two (bichromatic_deg_le_two hf.isProperEdgeColoring a b)
        hnot.1 hnot.2 hne₁ (hp₂.deg_le_one_left hf) (hp₁.deg_le_one_left hf)
        (hp₁.deg_le_one_right hf) with h | h
    · exact h hr_u₂_u₁
    · exact h hr_u₂_v₁
  have hv₂ : v₂ = u₁ ∨ v₂ = v₁ := by
    by_contra hnot
    push Not at hnot
    rcases not_reachable_both_of_deg_le_two (bichromatic_deg_le_two hf.isProperEdgeColoring a b)
        hnot.1 hnot.2 hne₁ (hp₂.deg_le_one_right hf) (hp₁.deg_le_one_left hf)
        (hp₁.deg_le_one_right hf) with h | h
    · exact h hr_v₂_u₁
    · exact h hr_v₂_v₁
  rcases hu₂ with rfl | rfl <;> rcases hv₂ with h | h
  · exact (hne₂ h.symm).elim
  · exact Or.inl ⟨rfl, h.symm⟩
  · exact Or.inr ⟨h.symm, rfl⟩
  · exact (hne₂ h.symm).elim

/-- Walk uniqueness up to reversal: any two `(a, b)`-maximal bichromatic paths sharing a vertex `z`
in an acyclic edge coloring coincide either directly or after reversing `p₂`. -/
theorem IsMaxBichromaticPath.eq_or_eq_reverse_of_mem {f : H.EdgeLabeling α}
    (hf : H.IsAcyclicEdgeColoring f) {a b : α} {u₁ v₁ u₂ v₂ z : V}
    {p₁ : H.Walk u₁ v₁} {p₂ : H.Walk u₂ v₂}
    (hp₁ : IsMaxBichromaticPath f a b p₁) (hp₂ : IsMaxBichromaticPath f a b p₂)
    (hz₁ : z ∈ p₁.support) (hz₂ : z ∈ p₂.support) :
    (∃ (hu : u₂ = u₁) (hv : v₂ = v₁), p₁ = p₂.copy hu hv) ∨
      (∃ (hu : v₂ = u₁) (hv : u₂ = v₁), p₁ = p₂.reverse.copy hu hv) := by
  obtain ⟨q₁, hq₁, _, _, hm₁⟩ := maxBichromaticPath_toWalk hp₁
  obtain ⟨q₂, hq₂, _, _, hm₂⟩ := maxBichromaticPath_toWalk hp₂
  rcases hp₁.endpoints_eq_of_mem hf hp₂ hz₁ hz₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    refine ⟨rfl, rfl, ?_⟩
    have hq : q₁ = q₂ := Subtype.mk.inj ((hf.isAcyclic_sup a b).subsingleton_path u₁ v₁
      |>.elim ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩)
    rw [← hm₁, ← hm₂, hq]
    rfl
  · right
    refine ⟨rfl, rfl, ?_⟩
    have hq : q₁ = q₂.reverse := Subtype.mk.inj ((hf.isAcyclic_sup a b).subsingleton_path u₁ v₁
      |>.elim ⟨q₁, hq₁⟩ ⟨q₂.reverse, hq₂.reverse⟩)
    rw [← hm₁, ← hm₂, hq, Walk.reverse_mapLe]
    rfl

/-- Edge-set uniqueness: any two `(a, b)`-maximal bichromatic paths sharing a vertex `z` in an
acyclic edge coloring have the same edge finset. -/
theorem IsMaxBichromaticPath.edges_toFinset_eq_of_mem [DecidableEq V] {f : H.EdgeLabeling α}
    (hf : H.IsAcyclicEdgeColoring f) {a b : α} {u₁ v₁ u₂ v₂ z : V}
    {p₁ : H.Walk u₁ v₁} {p₂ : H.Walk u₂ v₂}
    (hp₁ : IsMaxBichromaticPath f a b p₁) (hp₂ : IsMaxBichromaticPath f a b p₂)
    (hz₁ : z ∈ p₁.support) (hz₂ : z ∈ p₂.support) :
    p₁.edges.toFinset = p₂.edges.toFinset := by
  rcases hp₁.eq_or_eq_reverse_of_mem hf hp₂ hz₁ hz₂ with ⟨rfl, rfl, hp⟩ | ⟨rfl, rfl, hp⟩
  · simpa using congrArg List.toFinset (congrArg Walk.edges hp)
  · ext e
    simp [hp, Walk.edges_reverse]

/-- Coercion from `IsMaxDirectedBichPath` to `IsMaxBichromaticPath`. -/
theorem IsMaxDirectedBichPath.isMaxBichromaticPath {f : H.EdgeLabeling α} {a b : α} {u v : V}
    {p : H.Walk u v} (hp : IsMaxDirectedBichPath f a b p) :
    IsMaxBichromaticPath f a b p := by
  obtain ⟨h1, h2, h3, h4⟩ := isMaxDirectedBichPath_iff.mp hp
  exact isMaxBichromaticPath_iff.mpr ⟨h1, h2, Or.inl h3, h4⟩

/-- Coercion from `IsCriticalPath` to `IsMaxBichromaticPath`. -/
theorem IsCriticalPath.isMaxBichromaticPath {f : H.EdgeLabeling α} {a b : α} {u v : V}
    {p : H.Walk u v} (hp : IsCriticalPath f a b p) :
    IsMaxBichromaticPath f a b p := by
  exact (isCriticalPath_iff.mp hp).1.isMaxBichromaticPath

/-- Directed endpoint uniqueness: any two directed `(a, b)`-maximal bichromatic paths starting at
the same vertex `u` under an acyclic edge coloring end at the same vertex. -/
theorem IsMaxDirectedBichPath.eq_endpoint_of_start {f : H.EdgeLabeling α}
    (hf : H.IsAcyclicEdgeColoring f) {a b : α} {u v₁ v₂ : V}
    {p₁ : H.Walk u v₁} {p₂ : H.Walk u v₂}
    (hp₁ : IsMaxDirectedBichPath f a b p₁) (hp₂ : IsMaxDirectedBichPath f a b p₂) :
    v₁ = v₂ := by
  obtain ⟨hpath₁, hnil₁, _, _, _⟩ := isMaxDirectedBichPath_iff.mp hp₁
  rcases hp₁.isMaxBichromaticPath.endpoints_eq_of_mem hf hp₂.isMaxBichromaticPath
      p₁.start_mem_support p₂.start_mem_support with ⟨_, hv⟩ | ⟨_, hvu⟩
  · exact hv
  · exact (ne_of_isPath_not_nil hpath₁ hnil₁ hvu.symm).elim

/-- Two `(a, b, _ v)`-critical paths sharing right endpoint `v` under an acyclic edge coloring
must share left endpoint. -/
theorem HasCriticalPath.eq_left_of_eq_right {f : H.EdgeLabeling α}
    (hf : H.IsAcyclicEdgeColoring f) {a b : α} {u₁ u₂ v : V}
    (h₁ : HasCriticalPath f a b u₁ v) (h₂ : HasCriticalPath f a b u₂ v) : u₁ = u₂ := by
  obtain ⟨p₁, hp₁⟩ := hasCriticalPath_iff.mp h₁
  obtain ⟨p₂, hp₂⟩ := hasCriticalPath_iff.mp h₂
  obtain ⟨hdir₁, _⟩ := isCriticalPath_iff.mp hp₁
  obtain ⟨hpath₁, hnil₁, _, _, _⟩ := isMaxDirectedBichPath_iff.mp hdir₁
  rcases hp₁.isMaxBichromaticPath.endpoints_eq_of_mem hf hp₂.isMaxBichromaticPath
      p₁.end_mem_support p₂.end_mem_support with ⟨hu, _⟩ | ⟨huv, _⟩
  · exact hu
  · exact (ne_of_isPath_not_nil hpath₁ hnil₁ huv).elim

/-- Two `(a, b, u _)`-critical paths sharing left endpoint `u` under an acyclic edge coloring
must share right endpoint. -/
theorem HasCriticalPath.eq_right_of_eq_left {f : H.EdgeLabeling α}
    (hf : H.IsAcyclicEdgeColoring f) {a b : α} {u v₁ v₂ : V}
    (h₁ : HasCriticalPath f a b u v₁) (h₂ : HasCriticalPath f a b u v₂) : v₁ = v₂ := by
  obtain ⟨_, hp₁⟩ := hasCriticalPath_iff.mp h₁
  obtain ⟨_, hp₂⟩ := hasCriticalPath_iff.mp h₂
  exact (isCriticalPath_iff.mp hp₁).1.eq_endpoint_of_start hf (isCriticalPath_iff.mp hp₂).1

/-- If an `(a, b, uv)`-critical path and an `(a, b, vw)`-critical path coexist under an acyclic
edge coloring, then `u = w`. -/
theorem HasCriticalPath.eq_of_end_eq_start {f : H.EdgeLabeling α}
    (hf : H.IsAcyclicEdgeColoring f) {a b : α} {u v w : V}
    (h₁ : HasCriticalPath f a b u v) (h₂ : HasCriticalPath f a b v w) : u = w :=
  h₁.symm.eq_right_of_eq_left hf h₂

end BichromaticPaths

section ProperColoringCounterexample

/-- Proper `2`-edge-coloring of `cycleGraph 4` assigning `0` to `{0, 1}` and `{2, 3}`, and `1` to
`{1, 2}` and `{3, 0}`. -/
def properCycleGraphFourColoring : (cycleGraph 4).EdgeLabeling (Fin 2) :=
  EdgeLabeling.mk
    (fun u v _ ↦ if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
      then 0 else 1)
    (fun u v _ ↦ by fin_cases u <;> fin_cases v <;> decide)

/-- Counterexample on `cycleGraph 4` showing that under a proper (non-acyclic) edge coloring, two
distinct `(0, 1)`-maximal bichromatic paths can share vertex `0` while having distinct endpoints
and distinct edge finsets. -/
theorem exists_distinct_maxBichromaticPaths_cycleGraph_four :
    (cycleGraph 4).IsProperEdgeColoring properCycleGraphFourColoring ∧
      ∃ (p₁ : (cycleGraph 4).Walk 0 3) (p₂ : (cycleGraph 4).Walk 0 1),
        IsMaxBichromaticPath properCycleGraphFourColoring 0 1 p₁ ∧
        IsMaxBichromaticPath properCycleGraphFourColoring 0 1 p₂ ∧
        (0 : Fin 4) ∈ p₁.support ∧ (0 : Fin 4) ∈ p₂.support ∧
        p₁.edges.toFinset ≠ p₂.edges.toFinset := by
  have hprop : (cycleGraph 4).IsProperEdgeColoring properCycleGraphFourColoring := by
    rw [isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ hcol
    fin_cases v <;> fin_cases w₁ <;> fin_cases w₂ <;>
      first
      | exact absurd h₁ (by decide)
      | exact absurd h₂ (by decide)
      | exact rfl
      | (exfalso; simp_all [properCycleGraphFourColoring, EdgeLabeling.mk])
  let p₁ : (cycleGraph 4).Walk 0 3 :=
    Walk.cons (by decide : (cycleGraph 4).Adj 0 1)
      (Walk.cons (by decide : (cycleGraph 4).Adj 1 2)
        (Walk.cons (by decide : (cycleGraph 4).Adj 2 3) Walk.nil))
  let p₂ : (cycleGraph 4).Walk 0 1 :=
    Walk.cons (by decide : (cycleGraph 4).Adj 0 3)
      (Walk.cons (by decide : (cycleGraph 4).Adj 3 2)
        (Walk.cons (by decide : (cycleGraph 4).Adj 2 1) Walk.nil))
  refine ⟨hprop, p₁, p₂, ?_, ?_, by simp [p₁], by simp [p₂], by decide⟩
  · rw [isMaxBichromaticPath_iff]
    refine ⟨{ edges_nodup := by decide, support_nodup := by decide }, by simp [p₁],
      Or.inl ?_, ?_, ?_⟩
    · simp [p₁, EdgeLabeling.get, properCycleGraphFourColoring, EdgeLabeling.mk]
    · intro w _; fin_cases w <;> simp [p₁]
    · intro w _; fin_cases w <;> simp [p₁]
  · rw [isMaxBichromaticPath_iff]
    refine ⟨{ edges_nodup := by decide, support_nodup := by decide }, by simp [p₂],
      Or.inr ?_, ?_, ?_⟩
    · simp [p₂, EdgeLabeling.get, properCycleGraphFourColoring, EdgeLabeling.mk]
    · intro w _; fin_cases w <;> simp [p₂]
    · intro w _; fin_cases w <;> simp [p₂]

end ProperColoringCounterexample

end Papers.arxiv_2305_01948
