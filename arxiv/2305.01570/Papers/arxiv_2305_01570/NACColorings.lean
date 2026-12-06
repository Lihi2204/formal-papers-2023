module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Grasegger, Jan Legerský, "Flexibility
   and rigidity of frameworks consisting of triangles and parallelograms", arXiv:2305.01570v2,
   https://arxiv.org/abs/2305.01570, DOI: https://doi.org/10.1016/j.comgeo.2023.102055. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2305_01570.Defs
public import Papers.arxiv_2305_01570.FlexImpliesAP
public import Papers.arxiv_2305_01570.MainTheorem

import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.List.Rotate

/-!
# NAC-Colorings, Cartesian NAC-Colorings, and Cartesian Products

This file formalizes Subsection 1.2 (*Relation to NAC-colorings*) of Grasegger and Legerský's
*Flexibility and rigidity of frameworks consisting of triangles and parallelograms*
(`arXiv:2305.01570v2`), together with a direct self-contained proof of the Klavžar–Peterin
Cartesian-product characterization under standard Lean axioms:

* `EdgeColor`, `colorSubgraph`, `IsNACColoring`, and `IsCartesianNACColoring`: NAC-colorings
  and Cartesian NAC-colorings on arbitrary simple graphs.
* `IsInducedCycle`, `cycleColorChanges`, and `lem_cartNACIffCondA`: equivalence between Cartesian
  NAC-colorings and the induced-cycle color-change condition (Condition A).
* `lem_monochromaticAPclassIffCartesian`: in a walk-independent connected framework, a surjective
  red/blue edge coloring is a Cartesian NAC-coloring iff every angle-preserving class is
  monochromatic.
* `colorQuotientGraph`, `exists_cartesianNAC_iff_isNontrivialSubgraphOfBoxProd`, and
  `exists_cartesianNAC_iff_isNontrivialSubgraphOfBoxProd_two`: a connected graph admits a
  Cartesian NAC-coloring iff it is a non-trivial subgraph of a Cartesian product of $\ell \ge 2$
  graphs (equivalently, of $2$ graphs).
* `cor_FlexIffCartNAC`, `cor_CartNAC_iff_boxProd_and_APclasses`, `cor_CartNAC_implies_flex`, and
  `cor_InfFlexIffCartNAC`: equivalences relating flexibility, infinitesimal flexibility,
  angle-preserving classes, Cartesian NAC-colorings, and non-trivial subgraphs of Cartesian
  products.
-/

public section

namespace Papers.arxiv_2305_01570

universe u

/-! ### Definitions: NAC-Colorings and Cartesian NAC-Colorings -/

section NACDefinitions

/-- The two colors used in NAC-colorings (red and blue). -/
inductive EdgeColor : Type
  | red : EdgeColor
  | blue : EdgeColor
  deriving DecidableEq

/-- Swap `.red` and `.blue`. -/
def EdgeColor.flip : EdgeColor → EdgeColor
  | .red => .blue
  | .blue => .red

@[simp] theorem EdgeColor.flip_red : EdgeColor.red.flip = .blue := by rfl
@[simp] theorem EdgeColor.flip_blue : EdgeColor.blue.flip = .red := by rfl
@[simp] theorem EdgeColor.flip_flip (c : EdgeColor) : c.flip.flip = c := by cases c <;> rfl
theorem EdgeColor.flip_ne (c : EdgeColor) : c.flip ≠ c := by cases c <;> decide
theorem EdgeColor.ne_iff_eq_flip {c₁ c₂ : EdgeColor} : c₁ ≠ c₂ ↔ c₁ = c₂.flip := by
  cases c₁ <;> cases c₂ <;> decide
theorem EdgeColor.eq_or_eq (c : EdgeColor) : c = .red ∨ c = .blue := by cases c <;> simp
theorem EdgeColor.eq_or_eq_flip (c c₀ : EdgeColor) : c = c₀ ∨ c = c₀.flip := by
  cases c <;> cases c₀ <;> simp

variable {V : Type*}

/-- The monochromatic subgraph $G_c^\delta$ of all edges of $G$ colored $c$ by $\delta$. -/
def colorSubgraph (G : SimpleGraph V) (δ : G.edgeSet → EdgeColor) (c : EdgeColor) :
    SimpleGraph V where
  Adj u v := ∃ h : G.Adj u v, δ ⟨s(u, v), G.mem_edgeSet.mpr h⟩ = c
  symm := ⟨by
    rintro u v ⟨h, hc⟩
    exact ⟨h.symm, (congrArg δ (Subtype.ext Sym2.eq_swap)).trans hc⟩⟩
  loopless := ⟨fun u ⟨h, _⟩ ↦ G.loopless.irrefl u h⟩

theorem colorSubgraph_adj (G : SimpleGraph V) (δ : G.edgeSet → EdgeColor) (c : EdgeColor)
    {u v : V} :
    (colorSubgraph G δ c).Adj u v ↔ ∃ h : G.Adj u v, δ ⟨s(u, v), G.mem_edgeSet.mpr h⟩ = c := by
  rfl

theorem colorSubgraph_le (G : SimpleGraph V) (δ : G.edgeSet → EdgeColor) (c : EdgeColor) :
    colorSubgraph G δ c ≤ G := fun _ _ h ↦ h.1

/-- The list of edge colors traversed along a walk `W` in `G`. -/
def walkEdgeColors (G : SimpleGraph V) (δ : G.edgeSet → EdgeColor) :
    ∀ {u v : V}, G.Walk u v → List EdgeColor
  | _, _, .nil => []
  | _, _, .cons h W => δ ⟨s(_, _), G.mem_edgeSet.mpr h⟩ :: walkEdgeColors G δ W

@[simp] theorem walkEdgeColors_nil (G : SimpleGraph V) (δ : G.edgeSet → EdgeColor) (u : V) :
    walkEdgeColors G δ (SimpleGraph.Walk.nil : G.Walk u u) = [] := by rfl

@[simp] theorem walkEdgeColors_cons (G : SimpleGraph V) (δ : G.edgeSet → EdgeColor)
    {u v w : V} (h : G.Adj u v) (W : G.Walk v w) :
    walkEdgeColors G δ (SimpleGraph.Walk.cons h W) =
      δ ⟨s(u, v), G.mem_edgeSet.mpr h⟩ :: walkEdgeColors G δ W := by rfl

@[simp] theorem walkEdgeColors_append (G : SimpleGraph V) (δ : G.edgeSet → EdgeColor)
    {u v w : V} (W₁ : G.Walk u v) (W₂ : G.Walk v w) :
    walkEdgeColors G δ (W₁.append W₂) = walkEdgeColors G δ W₁ ++ walkEdgeColors G δ W₂ := by
  induction W₁ with | nil => rfl | cons _ _ ih => simp [ih]

@[simp] theorem walkEdgeColors_length (G : SimpleGraph V) (δ : G.edgeSet → EdgeColor)
    {u v : V} (W : G.Walk u v) : (walkEdgeColors G δ W).length = W.length := by
  induction W with | nil => rfl | cons _ _ ih => simp [ih]

private noncomputable def edgeColorExt (G : SimpleGraph V) (δ : G.edgeSet → EdgeColor)
    (e : Sym2 V) : EdgeColor :=
  @dite _ (e ∈ G.edgeSet) (Classical.propDecidable _) (fun h ↦ δ ⟨e, h⟩) (fun _ ↦ .red)

private theorem walkEdgeColors_eq_map_edges (G : SimpleGraph V) (δ : G.edgeSet → EdgeColor)
    {u v : V} (W : G.Walk u v) : walkEdgeColors G δ W = W.edges.map (edgeColorExt G δ) := by
  induction W with
  | nil => rfl
  | cons h _ ih =>
    simp only [walkEdgeColors_cons, SimpleGraph.Walk.edges_cons, List.map_cons, ih]
    congr 1; simp only [edgeColorExt, G.mem_edgeSet.mpr h, ↓reduceDIte]

@[simp] theorem walkEdgeColors_reverse (G : SimpleGraph V) (δ : G.edgeSet → EdgeColor)
    {u v : V} (W : G.Walk u v) :
    walkEdgeColors G δ W.reverse = (walkEdgeColors G δ W).reverse := by
  rw [walkEdgeColors_eq_map_edges, SimpleGraph.Walk.edges_reverse, List.map_reverse,
    ← walkEdgeColors_eq_map_edges]

theorem walkEdgeColors_concat (G : SimpleGraph V) (δ : G.edgeSet → EdgeColor)
    {u v w : V} (W : G.Walk u v) (h : G.Adj v w) :
    walkEdgeColors G δ (W.concat h) =
      walkEdgeColors G δ W ++ [δ ⟨s(v, w), G.mem_edgeSet.mpr h⟩] := by
  rw [SimpleGraph.Walk.concat_eq_append, walkEdgeColors_append, walkEdgeColors_cons,
    walkEdgeColors_nil]

/-- A walk is monochromatic under $\delta$ if all of its edges share a single color. -/
def IsMonochromaticWalk (G : SimpleGraph V) (δ : G.edgeSet → EdgeColor)
    {u v : V} (W : G.Walk u v) : Prop :=
  ∃ c : EdgeColor, ∀ x ∈ walkEdgeColors G δ W, x = c

theorem isMonochromaticWalk_def (G : SimpleGraph V) (δ : G.edgeSet → EdgeColor)
    {u v : V} (W : G.Walk u v) :
    IsMonochromaticWalk G δ W = (∃ c : EdgeColor, ∀ x ∈ walkEdgeColors G δ W, x = c) := by rfl

/-- A surjective red/blue edge coloring $\delta : E_G \to \{\mathrm{red}, \mathrm{blue}\}$ is a
NAC-coloring if every cycle in $G$ is either monochromatic or contains at least two red edges and
at least two blue edges. -/
def IsNACColoring (G : SimpleGraph V) (δ : G.edgeSet → EdgeColor) : Prop :=
  Function.Surjective δ ∧
    ∀ (u : V) (C : G.Walk u u), C.IsCycle →
      IsMonochromaticWalk G δ C ∨
        (2 ≤ (walkEdgeColors G δ C).count .red ∧ 2 ≤ (walkEdgeColors G δ C).count .blue)

theorem isNACColoring_def (G : SimpleGraph V) (δ : G.edgeSet → EdgeColor) :
    IsNACColoring G δ =
      (Function.Surjective δ ∧
        ∀ (u : V) (C : G.Walk u u), C.IsCycle →
          IsMonochromaticWalk G δ C ∨
            (2 ≤ (walkEdgeColors G δ C).count .red ∧ 2 ≤ (walkEdgeColors G δ C).count .blue)) := by
  rfl

/-- A NAC-coloring $\delta$ of $G$ is Cartesian if no two distinct vertices are simultaneously
reachable in $G_{\mathrm{red}}^\delta$ and in $G_{\mathrm{blue}}^\delta$. -/
def IsCartesianNACColoring (G : SimpleGraph V) (δ : G.edgeSet → EdgeColor) : Prop :=
  IsNACColoring G δ ∧
    ∀ u v : V, u ≠ v →
      ¬((colorSubgraph G δ .red).Reachable u v ∧ (colorSubgraph G δ .blue).Reachable u v)

theorem isCartesianNACColoring_def (G : SimpleGraph V) (δ : G.edgeSet → EdgeColor) :
    IsCartesianNACColoring G δ =
      (IsNACColoring G δ ∧
        ∀ u v : V, u ≠ v →
          ¬((colorSubgraph G δ .red).Reachable u v ∧
            (colorSubgraph G δ .blue).Reachable u v)) := by rfl

private def liftWalkColorSubgraph {G : SimpleGraph V} {δ : G.edgeSet → EdgeColor}
    {c : EdgeColor} :
    ∀ {u v : V} (W : G.Walk u v), (∀ x ∈ walkEdgeColors G δ W, x = c) →
      (colorSubgraph G δ c).Walk u v
  | _, _, .nil, _ => .nil
  | _, _, .cons h W, hc =>
    .cons ⟨h, hc _ (by simp)⟩ (liftWalkColorSubgraph W fun x hx ↦ hc x (List.mem_cons_of_mem _ hx))

private theorem reachable_colorSubgraph_of_walk {G : SimpleGraph V} {δ : G.edgeSet → EdgeColor}
    {c : EdgeColor} {u v : V} (W : G.Walk u v) (hc : ∀ x ∈ walkEdgeColors G δ W, x = c) :
    (colorSubgraph G δ c).Reachable u v := ⟨liftWalkColorSubgraph W hc⟩

private theorem walkEdgeColors_map_colorSubgraph {G : SimpleGraph V} {δ : G.edgeSet → EdgeColor}
    {c : EdgeColor} {u v : V} (W : (colorSubgraph G δ c).Walk u v) :
    ∀ x ∈ walkEdgeColors G δ (W.map (SimpleGraph.Hom.ofLE (colorSubgraph_le G δ c))), x = c := by
  induction W with
  | nil => simp
  | cons h _ ih =>
    intro x hx; simp only [SimpleGraph.Walk.map_cons, walkEdgeColors_cons, List.mem_cons] at hx
    exact hx.elim (fun h' ↦ h' ▸ h.2) (ih x)

end NACDefinitions

/-! ### Induced Cycles, Color Changes, and Condition A -/

section InducedCyclesAndColorChanges

variable {V : Type*}

/-- Number of consecutive adjacent color transitions along a finite list of edge colors. -/
def listLinearChanges : List EdgeColor → ℕ
  | [] => 0
  | [_] => 0
  | c₁ :: c₂ :: cs => (if c₁ ≠ c₂ then 1 else 0) + listLinearChanges (c₂ :: cs)

/-- Number of cyclic color changes around a list of edge colors (including wrap-around from the
last entry back to the first). -/
def listCyclicChanges : List EdgeColor → ℕ
  | [] => 0
  | c :: cs => listLinearChanges (c :: cs ++ [c])

/-- Number of color changes encountered while traversing a cycle `C`, including wrap-around between
the last edge and the first edge. -/
def cycleColorChanges (G : SimpleGraph V) (δ : G.edgeSet → EdgeColor)
    {u : V} (C : G.Walk u u) : ℕ :=
  listCyclicChanges (walkEdgeColors G δ C)

theorem cycleColorChanges_def (G : SimpleGraph V) (δ : G.edgeSet → EdgeColor)
    {u : V} (C : G.Walk u u) :
    cycleColorChanges G δ C = listCyclicChanges (walkEdgeColors G δ C) := by rfl

/-- An induced cycle in `G`: a cycle `C` having no chords (every edge of `G` between two vertices
of `C` already lies in `C`). -/
def IsInducedCycle (G : SimpleGraph V) {u : V} (C : G.Walk u u) : Prop :=
  C.IsCycle ∧ ∀ x ∈ C.support, ∀ y ∈ C.support, G.Adj x y → s(x, y) ∈ C.edges

theorem isInducedCycle_def (G : SimpleGraph V) {u : V} (C : G.Walk u u) :
    IsInducedCycle G C =
      (C.IsCycle ∧ ∀ x ∈ C.support, ∀ y ∈ C.support, G.Adj x y → s(x, y) ∈ C.edges) := by rfl

/-! #### Elementary List Helpers for Cyclic Color Changes -/

private theorem listLinearChanges_append_two (xs : List EdgeColor) (a b : EdgeColor) :
    listLinearChanges (xs ++ [a, b]) =
      listLinearChanges (xs ++ [a]) + (if a ≠ b then 1 else 0) := by
  induction xs with
  | nil => simp [listLinearChanges]
  | cons x xs ih => cases xs with
    | nil =>
      change (if x ≠ a then 1 else 0) + ((if a ≠ b then 1 else 0) + 0) =
        ((if x ≠ a then 1 else 0) + 0) + (if a ≠ b then 1 else 0); omega
    | cons y ys =>
      change (if x ≠ y then 1 else 0) + listLinearChanges ((y :: ys) ++ [a, b]) =
        (if x ≠ y then 1 else 0) + listLinearChanges ((y :: ys) ++ [a]) + (if a ≠ b then 1 else 0)
      rw [ih]; omega

private theorem listCyclicChanges_rotate_one (a : EdgeColor) (bs : List EdgeColor) :
    listCyclicChanges (a :: bs) = listCyclicChanges (bs ++ [a]) := by
  cases bs with
  | nil => rfl
  | cons b cs =>
    change (if a ≠ b then 1 else 0) + listLinearChanges ((b :: cs) ++ [a]) =
      listLinearChanges ((b :: cs) ++ [a] ++ [b])
    rw [show (b :: cs) ++ [a] ++ [b] = (b :: cs) ++ [a, b] by simp [List.append_assoc],
      listLinearChanges_append_two]
    cases a <;> cases b <;> simp <;> omega

private theorem listCyclicChanges_rotate (L : List EdgeColor) (n : ℕ) :
    listCyclicChanges (L.rotate n) = listCyclicChanges L := by
  induction n generalizing L with
  | zero => simp
  | succ n ih =>
    rw [show L.rotate (n + 1) = (L.rotate 1).rotate n by rw [List.rotate_rotate, Nat.add_comm], ih]
    cases L with
    | nil => simp
    | cons a bs => simp only [List.rotate_cons_succ, List.rotate_zero]
                   exact (listCyclicChanges_rotate_one a bs).symm

private theorem listLinearChanges_mod_two (c₁ c₂ : EdgeColor) (cs : List EdgeColor) :
    listLinearChanges (c₁ :: cs ++ [c₂]) % 2 = if c₁ ≠ c₂ then 1 else 0 := by
  induction cs generalizing c₁ with
  | nil =>
    change ((if c₁ ≠ c₂ then 1 else 0) + 0) % 2 = if c₁ ≠ c₂ then 1 else 0
    cases c₁ <;> cases c₂ <;> decide
  | cons c cs ih =>
    change ((if c₁ ≠ c then 1 else 0) + listLinearChanges (c :: cs ++ [c₂])) % 2 =
      if c₁ ≠ c₂ then 1 else 0
    rw [Nat.add_mod, ih c]; cases c₁ <;> cases c <;> cases c₂ <;> decide

private theorem listCyclicChanges_mod_two (L : List EdgeColor) :
    listCyclicChanges L % 2 = 0 := by
  cases L with | nil => rfl | cons c cs => rw [listCyclicChanges, listLinearChanges_mod_two]; simp

private theorem listLinearChanges_le_two_mul_count (c : EdgeColor) :
    ∀ L : List EdgeColor,
      listLinearChanges L ≤
        2 * L.count c - (if L.head? = some c then 1 else 0) -
          (if L.getLast? = some c then 1 else 0)
  | [] => by simp [listLinearChanges]
  | [x] => by
    simp only [listLinearChanges, List.count_singleton, List.head?_cons, List.getLast?_singleton]
    cases x <;> cases c <;> decide
  | x :: y :: rest => by
    have ih := listLinearChanges_le_two_mul_count c (y :: rest)
    have hlast : (x :: y :: rest).getLast? = (y :: rest).getLast? := by
      simp [List.getLast?_cons_cons]
    have hcount : (x :: y :: rest).count c = (if x = c then 1 else 0) + (y :: rest).count c := by
      simp only [List.count_cons, beq_iff_eq]; split_ifs <;> omega
    have hyc : y = c → 1 ≤ (y :: rest).count c := fun h ↦
      List.count_pos_iff.mpr (h ▸ List.mem_cons_self)
    set k := (y :: rest).count c
    set b := if (y :: rest).getLast? = some c then 1 else 0
    have hpos : b ≤ 2 * k := by
      simp only [b]; split_ifs with hl
      · have := List.count_pos_iff.mpr (List.mem_of_getLast? hl); omega
      · omega
    have hb : b ≤ 1 := by simp only [b]; split_ifs <;> omega
    change (if x ≠ y then 1 else 0) + listLinearChanges (y :: rest) ≤
      2 * (x :: y :: rest).count c - (if some x = some c then 1 else 0) -
        (if (x :: y :: rest).getLast? = some c then 1 else 0)
    rw [hlast, hcount]
    change (if x ≠ y then 1 else 0) + listLinearChanges (y :: rest) ≤
      2 * ((if x = c then 1 else 0) + k) - (if some x = some c then 1 else 0) - b
    change listLinearChanges (y :: rest) ≤ 2 * k - (if some y = some c then 1 else 0) - b at ih
    cases x <;> cases y <;> cases c <;> simp only [Option.some.injEq, ne_eq, reduceCtorEq,
      not_false_eq_true, not_true_eq_false, ↓reduceIte] at ih ⊢ <;>
      first | omega | (have := hyc rfl; omega)

private theorem listCyclicChanges_le_two_mul_count (L : List EdgeColor) (c : EdgeColor) :
    listCyclicChanges L ≤ 2 * L.count c := by
  cases L with
  | nil => simp [listCyclicChanges]
  | cons a cs =>
    have h := listLinearChanges_le_two_mul_count c ((a :: cs) ++ [a])
    have hlast : ((a :: cs) ++ [a]).getLast? = some a := by
      rw [List.getLast?_append_of_ne_nil _ (by simp)]; rfl
    have hcnt : ((a :: cs) ++ [a]).count c = (a :: cs).count c + (if a = c then 1 else 0) := by
      rw [List.count_append, List.count_singleton]; cases a <;> cases c <;> simp
    rw [show ((a :: cs) ++ [a]).head? = some a from rfl, hlast, hcnt] at h
    change listLinearChanges ((a :: cs) ++ [a]) ≤ 2 * (a :: cs).count c
    cases a <;> cases c <;> simp at h ⊢ <;> omega

private theorem listLinearChanges_replicate (m : ℕ) (c : EdgeColor) :
    listLinearChanges (List.replicate m c) = 0 := by
  induction m with | zero => rfl | succ m ih => cases m with
  | zero => rfl
  | succ m =>
    change (if c ≠ c then 1 else 0) + listLinearChanges (List.replicate (m + 1) c) = 0
    simpa using ih

private theorem listLinearChanges_replicate_append {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {c₁ c₂ : EdgeColor} (hne : c₁ ≠ c₂) :
    listLinearChanges (List.replicate m c₁ ++ List.replicate n c₂) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hm hn; induction m with
  | zero =>
    change (if c₁ ≠ c₂ then 1 else 0) + listLinearChanges (List.replicate (n + 1) c₂) = 1
    rw [listLinearChanges_replicate]; simp [hne]
  | succ m ih =>
    change (if c₁ ≠ c₁ then 1 else 0) +
      listLinearChanges (List.replicate (m + 1) c₁ ++ List.replicate (n + 1) c₂) = 1
    simpa using ih

private theorem listCyclicChanges_replicate_append {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {c₁ c₂ : EdgeColor} (hne : c₁ ≠ c₂) :
    listCyclicChanges (List.replicate m c₁ ++ List.replicate n c₂) = 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [List.replicate_succ, List.cons_append, listCyclicChanges]
  have h2 : c₁ :: (List.replicate m c₁ ++ List.replicate (n + 1) c₂) ++ [c₁] =
      (List.replicate (m + 1) c₁ ++ List.replicate n c₂) ++ [c₂, c₁] := by
    rw [List.replicate_succ' (n := n) (a := c₂), List.replicate_succ (n := m) (a := c₁)]
    simp [List.append_assoc]
  rw [h2, listLinearChanges_append_two,
    show (List.replicate (m + 1) c₁ ++ List.replicate n c₂) ++ [c₂] =
      List.replicate (m + 1) c₁ ++ List.replicate (n + 1) c₂ by
        rw [List.append_assoc, ← List.replicate_succ'],
    listLinearChanges_replicate_append (Nat.succ_pos m) (Nat.succ_pos n) hne]
  simp [hne.symm]

private theorem list_eq_replicate_of_linearChanges_zero :
    ∀ {c : EdgeColor} {cs : List EdgeColor},
      listLinearChanges (c :: cs) = 0 → c :: cs = List.replicate (cs.length + 1) c
  | _, [], _ => rfl
  | c, c' :: cs, h => by
    have hcc' : c = c' := by by_contra hne; simp [listLinearChanges, hne] at h
    subst hcc'
    have h' : listLinearChanges (c :: cs) = 0 := by simpa [listLinearChanges] using h
    simpa [List.replicate_succ] using list_eq_replicate_of_linearChanges_zero h'

private theorem list_eq_replicate_append_of_linearChanges_le_one :
    ∀ {c₁ c₂ : EdgeColor} {cs : List EdgeColor},
      c₁ ≠ c₂ → (c₁ :: cs).getLast? = some c₂ → listLinearChanges (c₁ :: cs) ≤ 1 →
      ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ c₁ :: cs = List.replicate m c₁ ++ List.replicate n c₂
  | _, _, [], hne, hlast, _ => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast; exact (hne hlast).elim
  | c₁, c₂, x :: xs, hne, hlast, hle => by
    have hlast' : (x :: xs).getLast? = some c₂ := by simpa using hlast
    by_cases hx : c₁ = x
    · subst hx
      rcases list_eq_replicate_append_of_linearChanges_le_one hne hlast'
          (by simpa [listLinearChanges] using hle) with ⟨m, n, hm, hn, heq⟩
      exact ⟨m + 1, n, by omega, hn, by rw [List.replicate_succ, List.cons_append, heq]⟩
    · have hxc₂ : x = c₂ := by cases c₁ <;> cases c₂ <;> cases x <;> simp_all
      subst hxc₂
      have hzero : listLinearChanges (x :: xs) = 0 := by
        simp only [listLinearChanges, ne_eq, hne, not_false_eq_true, ↓reduceIte] at hle; omega
      exact ⟨1, xs.length + 1, le_rfl, by omega, by
        rw [List.replicate_one, List.cons_append, List.nil_append,
          list_eq_replicate_of_linearChanges_zero hzero]⟩

private theorem exists_rotate_red_blue {L : List EdgeColor}
    (hred : .red ∈ L) (hblue : .blue ∈ L) :
    ∃ k < L.length, ∃ rest : List EdgeColor,
      L.rotate k = .red :: rest ∧ (L.rotate k).getLast? = some .blue := by
  have hpos : 0 < L.length := List.length_pos_of_ne_nil (by rintro rfl; simp at hred)
  have hex : ∃ i : Fin L.length,
      L[i.1] = .blue ∧ L[(i.1 + 1) % L.length]'(Nat.mod_lt _ hpos) = .red := by
    by_contra hall; push Not at hall
    rcases List.getElem_of_mem hblue with ⟨j, hj, hjb⟩
    have hstep : ∀ m : ℕ, L[(j + m) % L.length]'(Nat.mod_lt _ hpos) = .blue := by
      intro m; induction m with
      | zero => simpa [Nat.mod_eq_of_lt hj] using hjb
      | succ m ih =>
        have hnotred := hall ⟨(j + m) % L.length, Nat.mod_lt _ hpos⟩ ih
        have hmod : ((j + m) % L.length + 1) % L.length = (j + (m + 1)) % L.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        exact (EdgeColor.eq_or_eq _).resolve_left (by simpa [hmod] using hnotred)
    rcases List.getElem_of_mem hred with ⟨r, hr, hrr⟩
    have hEq := hstep (L.length - j + r)
    simp only [show (j + (L.length - j + r)) % L.length = r by
      rw [show j + (L.length - j + r) = L.length + r by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt hr]] at hEq
    exact EdgeColor.noConfusion (hrr.symm.trans hEq)
  rcases hex with ⟨⟨i, hi⟩, hbi, hri⟩
  let k := (i + 1) % L.length
  have hk : k < L.length := Nat.mod_lt _ hpos
  have hlen_rot : (L.rotate k).length = L.length := List.length_rotate L k
  rcases List.exists_cons_of_ne_nil (l := L.rotate k)
      (by intro h0; rw [h0] at hlen_rot; simp at hlen_rot; omega) with ⟨hd, rest, hcons⟩
  have h0' : (L.rotate k)[0]? = some hd := by rw [hcons]; rfl
  have h0 : (L.rotate k)[0]? = some L[k] := by
    rw [List.getElem?_eq_getElem (by omega), List.getElem_rotate]; simp [Nat.mod_eq_of_lt hk]
  have hhd : hd = .red := Option.some.inj (h0'.symm.trans (h0.trans (congrArg some hri)))
  subst hhd
  refine ⟨k, hk, rest, hcons, ?_⟩
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), List.getElem_rotate]
  congr 1
  have hmod_last : (L.length - 1 + k) % L.length = i := by
    have h1 : (L.length - 1 + (i + 1) % L.length) % L.length =
        (L.length - 1 + (i + 1)) % L.length := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1, show L.length - 1 + (i + 1) = L.length + i by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt hi]
  simpa [hlen_rot, hmod_last] using hbi

/-! #### Walk Decomposition and Cycle Chord Helpers -/

private theorem walk_support_eq_cons {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support = u :: p.support.tail := by
  cases p <;> rfl

private theorem walk_mem_support_tail_iff {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) {z : V} :
    z ∈ p.support.tail ↔ z ∈ p.support ∧ z ≠ u := by
  have hnod := hp.support_nodup
  rw [walk_support_eq_cons p, List.nodup_cons] at hnod
  constructor
  · intro hz; exact ⟨List.mem_of_mem_tail hz, fun h ↦ hnod.1 (h ▸ hz)⟩
  · rintro ⟨hz, hne⟩
    rw [walk_support_eq_cons p, List.mem_cons] at hz
    exact hz.resolve_left hne

private theorem walk_length_pos_of_not_nil {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (h : ¬p.Nil) : 1 ≤ p.length := by
  have : p.length ≠ 0 := fun h0 ↦ h (SimpleGraph.Walk.length_eq_zero_iff.mp h0)
  omega

private theorem list_disjoint_of_nodup_append {α : Type*} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).Nodup) : l₁.Disjoint l₂ :=
  fun z hz1 hz2 ↦ (List.nodup_append.mp h).2.2 z hz1 z hz2 rfl

private theorem walkSplitAt {G : SimpleGraph V} :
    ∀ {u v : V} (W : G.Walk u v) (k : ℕ), k ≤ W.length →
      ∃ (w : V) (p : G.Walk u w) (q : G.Walk w v), W = p.append q ∧ p.length = k
  | u, _, W, 0, _ => ⟨u, .nil, W, rfl, rfl⟩
  | _, _, .cons h W, k + 1, hk => by
    rcases walkSplitAt W k (Nat.le_of_succ_le_succ hk) with ⟨w, p, q, heq, hlen⟩
    exact ⟨w, .cons h p, q, by simp [heq], by simp [hlen]⟩

private theorem isCycle_append_comm {G : SimpleGraph V} {u w : V}
    {p : G.Walk u w} {q : G.Walk w u} (hc : (p.append q).IsCycle) :
    (q.append p).IsCycle := by
  rw [SimpleGraph.Walk.isCycle_def] at hc ⊢
  have hrot_e : (q.append p).edges ~r (p.append q).edges := by
    rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_append]; exact List.isRotated_append
  have hrot_s : (q.append p).support.tail ~r (p.append q).support.tail := by
    rw [SimpleGraph.Walk.tail_support_append, SimpleGraph.Walk.tail_support_append]
    exact List.isRotated_append
  refine ⟨⟨hrot_e.nodup_iff.mpr hc.1.edges_nodup⟩, fun hnil ↦ ?_, hrot_s.nodup_iff.mpr hc.2.2⟩
  have hlen : (p.append q).length = 0 := by
    have h1 := SimpleGraph.Walk.length_append q p
    rw [hnil, SimpleGraph.Walk.length_nil] at h1
    rw [SimpleGraph.Walk.length_append]; omega
  cases h : p.append q with
  | nil => exact hc.2.1 h
  | cons _ _ => simp [h] at hlen

private theorem isCycle_append_two_color {G : SimpleGraph V} {δ : G.edgeSet → EdgeColor}
    {c₁ c₂ : EdgeColor} (hcne : c₁ ≠ c₂) {a b : V}
    {p : G.Walk a b} {q : G.Walk b a}
    (hp : p.IsPath) (hq : q.IsPath) (hpnil : ¬p.Nil) (hqnil : ¬q.Nil)
    (hpc : ∀ x ∈ walkEdgeColors G δ p, x = c₁)
    (hqc : ∀ x ∈ walkEdgeColors G δ q, x = c₂)
    (hdisj : p.support.tail.Disjoint q.support.tail) :
    (p.append q).IsCycle ∧ ¬IsMonochromaticWalk G δ (p.append q) ∧
      cycleColorChanges G δ (p.append q) = 2 := by
  have hplen := walk_length_pos_of_not_nil hpnil
  have hqlen := walk_length_pos_of_not_nil hqnil
  have hedge_disj : p.edges.Disjoint q.edges := fun e hep heq ↦
    hcne ((hpc _ (by rw [walkEdgeColors_eq_map_edges]; exact List.mem_map_of_mem hep)).symm.trans
      (hqc _ (by rw [walkEdgeColors_eq_map_edges]; exact List.mem_map_of_mem heq)))
  have hcyc : (p.append q).IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨(SimpleGraph.Walk.isTrail_append p q).mpr ⟨hp.isTrail, hq.isTrail, hedge_disj⟩, ?_, ?_⟩
    · intro hnil
      have h0 : (p.append q).length = 0 := by rw [hnil]; rfl
      rw [SimpleGraph.Walk.length_append] at h0; omega
    · rw [SimpleGraph.Walk.tail_support_append, List.nodup_append]
      exact ⟨hp.support_nodup.tail, hq.support_nodup.tail, fun x hx y hy hxy ↦
        hdisj hx (hxy ▸ hy)⟩
  have hrep_p : walkEdgeColors G δ p = List.replicate p.length c₁ :=
    List.eq_replicate_iff.mpr ⟨walkEdgeColors_length G δ p, hpc⟩
  have hrep_q : walkEdgeColors G δ q = List.replicate q.length c₂ :=
    List.eq_replicate_iff.mpr ⟨walkEdgeColors_length G δ q, hqc⟩
  refine ⟨hcyc, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have hc1 := hc c₁ (by
      rw [walkEdgeColors_append, hrep_p]
      exact List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩))
    have hc2 := hc c₂ (by
      rw [walkEdgeColors_append, hrep_q]
      exact List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩))
    exact hcne (hc1.trans hc2.symm)
  · rw [cycleColorChanges_def, walkEdgeColors_append, hrep_p, hrep_q]
    exact listCyclicChanges_replicate_append hplen hqlen hcne

private theorem split_two_change_cycle {G : SimpleGraph V} {δ : G.edgeSet → EdgeColor}
    {u : V} {C : G.Walk u u} (hC : C.IsCycle)
    (hnonmono : ¬IsMonochromaticWalk G δ C) (hchg : cycleColorChanges G δ C < 3) :
    ∃ (a b : V) (P_r : G.Walk a b) (P_b : G.Walk b a),
      (P_r.append P_b).IsCycle ∧ (P_r.append P_b).length = C.length ∧
      (∀ x, x ∈ (P_r.append P_b).support ↔ x ∈ C.support) ∧
      (∀ e, e ∈ (P_r.append P_b).edges ↔ e ∈ C.edges) ∧
      ¬P_r.Nil ∧ ¬P_b.Nil ∧
      (∀ x ∈ walkEdgeColors G δ P_r, x = .red) ∧
      (∀ x ∈ walkEdgeColors G δ P_b, x = .blue) := by
  have hred : .red ∈ walkEdgeColors G δ C := by
    by_contra hnr
    exact hnonmono ⟨.blue, fun x hx ↦ (EdgeColor.eq_or_eq x).resolve_left (fun h ↦ hnr (h ▸ hx))⟩
  have hblue : .blue ∈ walkEdgeColors G δ C := by
    by_contra hnb
    exact hnonmono ⟨.red, fun x hx ↦ (EdgeColor.eq_or_eq x).resolve_right (fun h ↦ hnb (h ▸ hx))⟩
  rcases exists_rotate_red_blue hred hblue with ⟨k, hk, rest, hrot_eq, hlast⟩
  have hk_le : k ≤ C.length := by rw [walkEdgeColors_length] at hk; omega
  rcases walkSplitAt C k hk_le with ⟨a, p₁, p₂, hCeq, hp₁len⟩
  let C_rot : G.Walk a a := p₂.append p₁
  have hC_rot_colors : walkEdgeColors G δ C_rot = (walkEdgeColors G δ C).rotate k := by
    have hcols : walkEdgeColors G δ C = walkEdgeColors G δ p₁ ++ walkEdgeColors G δ p₂ := by
      rw [hCeq, walkEdgeColors_append]
    rw [List.rotate_eq_drop_append_take (by rw [walkEdgeColors_length]; exact hk_le), hcols,
      List.drop_left' (by rw [walkEdgeColors_length, hp₁len]),
      List.take_left' (by rw [walkEdgeColors_length, hp₁len]), walkEdgeColors_append]
  rw [hrot_eq] at hlast
  have hC_rot_chg : listCyclicChanges (.red :: rest) < 3 := by
    rw [← hrot_eq, listCyclicChanges_rotate]; exact hchg
  have hlin_le : listLinearChanges (.red :: rest) ≤ 1 := by
    let init := (.red :: rest).dropLast
    let last := (.red :: rest).getLast (List.cons_ne_nil .red rest)
    have hinit : (.red :: rest) = init ++ [last] :=
      (List.dropLast_append_getLast (List.cons_ne_nil .red rest)).symm
    have hlast_eq : last = .blue := by
      have h1 := hlast
      rw [hinit, List.getLast?_append_of_ne_nil _ (by simp)] at h1; simpa using h1
    rw [listCyclicChanges] at hC_rot_chg
    have h2 : (.red :: rest) ++ [.red] = init ++ [.blue, .red] := by
      rw [hinit, hlast_eq]; simp [List.append_assoc]
    rw [h2, listLinearChanges_append_two] at hC_rot_chg
    rw [hinit, hlast_eq]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte] at hC_rot_chg; omega
  rcases list_eq_replicate_append_of_linearChanges_le_one (by decide) hlast hlin_le with
    ⟨m, n, hm, hn, hrep⟩
  have hm_le : m ≤ C_rot.length := by
    have := congrArg List.length (hC_rot_colors.trans (hrot_eq.trans hrep))
    simp only [walkEdgeColors_length, List.length_append, List.length_replicate] at this; omega
  rcases walkSplitAt C_rot m hm_le with ⟨b, P_r, P_b, hrot_split, hPr_len⟩
  have hPr_cols : walkEdgeColors G δ P_r = List.replicate m .red := by
    have h1 := congrArg (List.take m) (hC_rot_colors.trans (hrot_eq.trans hrep))
    rwa [hrot_split, walkEdgeColors_append,
      List.take_left' (by rw [walkEdgeColors_length, hPr_len]), List.take_left' (by simp)] at h1
  have hPb_cols : walkEdgeColors G δ P_b = List.replicate n .blue := by
    have h1 := congrArg (List.drop m) (hC_rot_colors.trans (hrot_eq.trans hrep))
    rwa [hrot_split, walkEdgeColors_append,
      List.drop_left' (by rw [walkEdgeColors_length, hPr_len]), List.drop_left' (by simp)] at h1
  have hPb_len : P_b.length = n := by
    have := congrArg List.length hPb_cols; simpa [walkEdgeColors_length] using this
  refine ⟨a, b, P_r, P_b, hrot_split ▸ isCycle_append_comm (hCeq ▸ hC), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hrot_split, hCeq, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append,
      Nat.add_comm]
  · intro x; rw [← hrot_split, hCeq]
    simp only [C_rot, SimpleGraph.Walk.mem_support_append_iff, or_comm]
  · intro e
    rw [← hrot_split, hCeq, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_append]
    simp only [List.mem_append, or_comm]
  · intro h0; have := SimpleGraph.Walk.length_eq_zero_iff.mpr h0; omega
  · intro h0; have := SimpleGraph.Walk.length_eq_zero_iff.mpr h0; omega
  · intro x hx; rw [hPr_cols] at hx; exact (List.mem_replicate.mp hx).2
  · intro x hx; rw [hPb_cols] at hx; exact (List.mem_replicate.mp hx).2

/-- A chord between two vertices on the same monochromatic side `P₁` yields a strictly shorter
2-change cycle. -/
private theorem chord_same_side_shorter_cycle {G : SimpleGraph V} {δ : G.edgeSet → EdgeColor}
    {c₁ c₂ : EdgeColor} (hcne : c₁ ≠ c₂) {a b : V}
    {P₁ : G.Walk a b} {P₂ : G.Walk b a}
    (hcyc : (P₁.append P₂).IsCycle) (hP₁nil : ¬P₁.Nil) (hP₂nil : ¬P₂.Nil)
    (hP₁c : ∀ x ∈ walkEdgeColors G δ P₁, x = c₁)
    (hP₂c : ∀ x ∈ walkEdgeColors G δ P₂, x = c₂)
    {x y : V} (hx : x ∈ P₁.support) (hy : y ∈ P₁.support)
    (hxy : G.Adj x y) (hnot : s(x, y) ∉ (P₁.append P₂).edges) :
    ∃ (w : V) (C' : G.Walk w w),
      C'.IsCycle ∧ ¬IsMonochromaticWalk G δ C' ∧ cycleColorChanges G δ C' < 3 ∧
        C'.length < (P₁.append P₂).length := by
  have hP₁ : P₁.IsPath := hcyc.isPath_of_append_left hP₂nil
  have hP₂ : P₂.IsPath := hcyc.isPath_of_append_right hP₁nil
  have hdisj : P₁.support.tail.Disjoint P₂.support.tail :=
    list_disjoint_of_nodup_append (SimpleGraph.Walk.tail_support_append P₁ P₂ ▸ hcyc.support_nodup)
  have hsplit : ∃ (x' y' : V) (hx'y' : G.Adj x' y')
      (Q₁ : G.Walk a x') (Q₂ : G.Walk x' y') (Q₃ : G.Walk y' b),
      s(x', y') = s(x, y) ∧ P₁ = Q₁.append (Q₂.append Q₃) := by
    rcases hP₁.mem_support_iff_exists_append.mp hx with ⟨A, B, hA, hB, hAB⟩
    rcases (SimpleGraph.Walk.mem_support_append_iff A B).mp (hAB ▸ hy) with hyA | hyB
    · rcases hA.mem_support_iff_exists_append.mp hyA with ⟨Q₁, Q₂, _, _, hQ⟩
      exact ⟨y, x, hxy.symm, Q₁, Q₂, B, Sym2.eq_swap, by
        rw [hAB, hQ, SimpleGraph.Walk.append_assoc]⟩
    · rcases hB.mem_support_iff_exists_append.mp hyB with ⟨Q₂, Q₃, _, _, hQ⟩
      exact ⟨x, y, hxy, A, Q₂, Q₃, rfl, by rw [hAB, hQ]⟩
  rcases hsplit with ⟨x', y', hx'y', Q₁, Q₂, Q₃, hsym, hP₁eq⟩
  have hnot' : s(x', y') ∉ (P₁.append P₂).edges := hsym ▸ hnot
  have hQ₁c : ∀ z ∈ walkEdgeColors G δ Q₁, z = c₁ := fun z hz ↦
    hP₁c z (by rw [hP₁eq, walkEdgeColors_append]; exact List.mem_append_left _ hz)
  have hQ₂c : ∀ z ∈ walkEdgeColors G δ Q₂, z = c₁ := fun z hz ↦
    hP₁c z (by
      rw [hP₁eq, walkEdgeColors_append, walkEdgeColors_append]
      exact List.mem_append_right _ (List.mem_append_left _ hz))
  have hQ₃c : ∀ z ∈ walkEdgeColors G δ Q₃, z = c₁ := fun z hz ↦
    hP₁c z (by
      rw [hP₁eq, walkEdgeColors_append, walkEdgeColors_append]
      exact List.mem_append_right _ (List.mem_append_right _ hz))
  have hQ₂_ge2 : 2 ≤ Q₂.length := by
    by_contra hlt; push Not at hlt
    cases Q₂ with
    | nil => exact G.ne_of_adj hx'y' rfl
    | cons _ Q₂' =>
      cases Q₂' with
      | nil =>
        apply hnot'
        rw [SimpleGraph.Walk.edges_append, hP₁eq, SimpleGraph.Walk.edges_append,
          SimpleGraph.Walk.edges_append]; simp
      | cons _ _ => simp only [SimpleGraph.Walk.length_cons] at hlt; omega
  have hQ₁_path : Q₁.IsPath := (hP₁eq ▸ hP₁).of_append_left
  have hQ₂₃_path : (Q₂.append Q₃).IsPath := (hP₁eq ▸ hP₁).of_append_right
  have hQ₂_path : Q₂.IsPath := hQ₂₃_path.of_append_left
  have hQ₃_path : Q₃.IsPath := hQ₂₃_path.of_append_right
  rcases EdgeColor.eq_or_eq_flip (δ ⟨s(x', y'), G.mem_edgeSet.mpr hx'y'⟩) c₁ with hcol | hcol
  · let P₁' : G.Walk a b := Q₁.append (.cons hx'y' Q₃)
    have hQ₁_Q₃_disj : Q₁.support.Disjoint Q₃.support := fun z hz1 hz3 ↦ by
      have hpa := (SimpleGraph.Walk.isPath_append Q₁ (Q₂.append Q₃)).mp (hP₁eq ▸ hP₁)
      refine hpa.2.2 hz1 ?_
      rw [SimpleGraph.Walk.tail_support_append, List.mem_append]
      by_cases hzy' : z = y'
      · exact Or.inl ((walk_mem_support_tail_iff hQ₂_path).mpr
          ⟨hzy' ▸ Q₂.end_mem_support, hzy' ▸ (G.ne_of_adj hx'y').symm⟩)
      · exact Or.inr ((walk_mem_support_tail_iff hQ₃_path).mpr ⟨hz3, hzy'⟩)
    have hP₁'_path : P₁'.IsPath :=
      (SimpleGraph.Walk.isPath_append Q₁ (.cons hx'y' Q₃)).mpr
        ⟨hQ₁_path, by simpa using hQ₃_path, by simpa using hQ₁_Q₃_disj⟩
    have hP₁'_nil : ¬P₁'.Nil := fun h0 ↦ by
      have h := SimpleGraph.Walk.length_eq_zero_iff.mpr h0
      simp only [P₁', SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons] at h; omega
    have hP₁'_c : ∀ z ∈ walkEdgeColors G δ P₁', z = c₁ := fun z hz ↦ by
      simp only [P₁', walkEdgeColors_append, walkEdgeColors_cons, List.mem_append,
        List.mem_cons] at hz
      rcases hz with hz | rfl | hz
      · exact hQ₁c z hz
      · exact hcol
      · exact hQ₃c z hz
    have hP₁'_disj : P₁'.support.tail.Disjoint P₂.support.tail := fun z hz1 hz2 ↦ by
      rcases (walk_mem_support_tail_iff hP₁'_path).mp hz1 with ⟨hz_mem, hza⟩
      have hz_P₁ : z ∈ P₁.support := by
        simp only [P₁', SimpleGraph.Walk.mem_support_append_iff,
          SimpleGraph.Walk.support_cons, List.mem_cons] at hz_mem
        rw [hP₁eq, SimpleGraph.Walk.mem_support_append_iff,
          SimpleGraph.Walk.mem_support_append_iff]
        rcases hz_mem with h | rfl | h
        · exact Or.inl h
        · exact Or.inl Q₁.end_mem_support
        · exact Or.inr (Or.inr h)
      exact hdisj ((walk_mem_support_tail_iff hP₁).mpr ⟨hz_P₁, hza⟩) hz2
    rcases isCycle_append_two_color hcne hP₁'_path hP₂ hP₁'_nil hP₂nil hP₁'_c hP₂c hP₁'_disj
      with ⟨hcyc', hnm', hchg'⟩
    refine ⟨a, P₁'.append P₂, hcyc', hnm', by omega, ?_⟩
    simp only [P₁', hP₁eq, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]; omega
  · have hcol2 : δ ⟨s(y', x'), G.mem_edgeSet.mpr hx'y'.symm⟩ = c₂ := by
      have heq : (⟨s(y', x'), G.mem_edgeSet.mpr hx'y'.symm⟩ : G.edgeSet) =
          ⟨s(x', y'), G.mem_edgeSet.mpr hx'y'⟩ := Subtype.ext Sym2.eq_swap
      rw [heq, hcol]; exact (EdgeColor.ne_iff_eq_flip.mp hcne.symm).symm
    let e_yx : G.Walk y' x' := hx'y'.symm.toWalk
    have hQ₂_nil : ¬Q₂.Nil := fun h0 ↦ by
      have := SimpleGraph.Walk.length_eq_zero_iff.mpr h0; omega
    have he_nil : ¬e_yx.Nil := fun h ↦ by
      have := SimpleGraph.Walk.length_eq_zero_iff.mpr h
      simp only [e_yx, SimpleGraph.Adj.toWalk, SimpleGraph.Walk.length_cons] at this; omega
    have he_c : ∀ z ∈ walkEdgeColors G δ e_yx, z = c₂ := fun z hz ↦ by
      simp only [e_yx, SimpleGraph.Adj.toWalk, walkEdgeColors_cons, walkEdgeColors_nil,
        List.mem_singleton] at hz
      exact hz ▸ hcol2
    have hQ₂_disj : Q₂.support.tail.Disjoint e_yx.support.tail := fun z hz1 hz2 ↦ by
      simp only [e_yx, SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_nil, List.tail_cons, List.mem_singleton] at hz2
      exact ((walk_mem_support_tail_iff hQ₂_path).mp hz1).2 hz2
    rcases isCycle_append_two_color hcne hQ₂_path hx'y'.symm.isPath_toWalk hQ₂_nil he_nil hQ₂c
        he_c hQ₂_disj with ⟨hcyc', hnm', hchg'⟩
    refine ⟨x', Q₂.append e_yx, hcyc', hnm', ?_, ?_⟩
    · change cycleColorChanges G δ (Q₂.append hx'y'.symm.toWalk) < 3; omega
    · have hP₂len_pos := walk_length_pos_of_not_nil hP₂nil
      have hlt : Q₂.length + 1 < Q₁.length + (Q₂.length + Q₃.length) + P₂.length := by
        by_contra hge; push Not at hge
        have hQ₁0 : Q₁.length = 0 := by omega
        have hQ₃0 : Q₃.length = 0 := by omega
        have hP₂1 : P₂.length = 1 := by omega
        cases Q₁ with | cons _ _ => simp at hQ₁0 | nil =>
        cases Q₃ with | cons _ _ => simp at hQ₃0 | nil =>
        cases P₂ with | nil => simp at hP₂1 | cons _ W =>
        cases W with | cons _ _ => simp at hP₂1 | nil =>
        apply hnot'; rw [SimpleGraph.Walk.edges_append]
        exact List.mem_append_right _ (by simp [Sym2.eq_swap])
      simpa [e_yx, hP₁eq, SimpleGraph.Walk.length_append] using hlt

/-- A chord of color `c₁` from a strict interior vertex of `P₁` to a strict interior vertex of
`P₂` produces a strictly shorter 2-change cycle. -/
private theorem chord_cross_side_shorter_cycle {G : SimpleGraph V} {δ : G.edgeSet → EdgeColor}
    {c₁ c₂ : EdgeColor} (hcne : c₁ ≠ c₂) {a b : V}
    {P₁ : G.Walk a b} {P₂ : G.Walk b a}
    (hcyc : (P₁.append P₂).IsCycle) (hP₁nil : ¬P₁.Nil) (hP₂nil : ¬P₂.Nil)
    (hP₁c : ∀ x ∈ walkEdgeColors G δ P₁, x = c₁)
    (hP₂c : ∀ x ∈ walkEdgeColors G δ P₂, x = c₂)
    {x' y' : V} (hx'y' : G.Adj x' y')
    (hcol : δ ⟨s(x', y'), G.mem_edgeSet.mpr hx'y'⟩ = c₁)
    (hx'1 : x' ∈ P₁.support) (hx'b : x' ≠ b)
    (hy'2 : y' ∈ P₂.support) (hy'a : y' ≠ a) (hy'b : y' ≠ b) :
    ∃ (w : V) (C' : G.Walk w w),
      C'.IsCycle ∧ ¬IsMonochromaticWalk G δ C' ∧ cycleColorChanges G δ C' < 3 ∧
        C'.length < (P₁.append P₂).length := by
  have hP₁ : P₁.IsPath := hcyc.isPath_of_append_left hP₂nil
  have hP₂ : P₂.IsPath := hcyc.isPath_of_append_right hP₁nil
  have hdisj : P₁.support.tail.Disjoint P₂.support.tail :=
    list_disjoint_of_nodup_append (SimpleGraph.Walk.tail_support_append P₁ P₂ ▸ hcyc.support_nodup)
  rcases hP₁.mem_support_iff_exists_append.mp hx'1 with ⟨P1a, P1b, hP1a, _, hP1eq⟩
  rcases hP₂.mem_support_iff_exists_append.mp hy'2 with ⟨P2a, P2b, _, hP2b, hP2eq⟩
  have hP1b_pos : 1 ≤ P1b.length := by
    cases P1b with | nil => exact (hx'b rfl).elim | cons _ _ => simp
  have hP2a_pos : 1 ≤ P2a.length := by
    cases P2a with | nil => exact (hy'b rfl).elim | cons _ _ => simp
  have hP2b_nil : ¬P2b.Nil := by
    cases P2b with | nil => exact (hy'a rfl).elim | cons _ _ => simp
  have hy'_not_P1 : y' ∉ P₁.support := fun hyr ↦
    hdisj ((walk_mem_support_tail_iff hP₁).mpr ⟨hyr, hy'a⟩)
      ((walk_mem_support_tail_iff hP₂).mpr ⟨hy'2, hy'b⟩)
  let Q₁ : G.Walk a y' := P1a.concat hx'y'
  have hQ₁_path : Q₁.IsPath := hP1a.concat (fun h ↦ hy'_not_P1 (by
    rw [hP1eq, SimpleGraph.Walk.mem_support_append_iff]; exact Or.inl h)) hx'y'
  have hQ₁_nil : ¬Q₁.Nil := fun h0 ↦ by
    have := SimpleGraph.Walk.length_eq_zero_iff.mpr h0
    simp only [Q₁, SimpleGraph.Walk.length_concat] at this; omega
  have hQ₁c : ∀ z ∈ walkEdgeColors G δ Q₁, z = c₁ := fun z hz ↦ by
    rw [walkEdgeColors_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    · exact hP₁c z (by rw [hP1eq, walkEdgeColors_append]; exact List.mem_append_left _ hz)
    · exact hcol
  have hP2bc : ∀ z ∈ walkEdgeColors G δ P2b, z = c₂ := fun z hz ↦
    hP₂c z (by rw [hP2eq, walkEdgeColors_append]; exact List.mem_append_right _ hz)
  have hQ_disj : Q₁.support.tail.Disjoint P2b.support.tail := fun z hz1 hz2 ↦ by
    rw [show Q₁ = P1a.append (.cons hx'y' .nil) from SimpleGraph.Walk.concat_eq_append P1a hx'y',
      SimpleGraph.Walk.tail_support_append, List.mem_append] at hz1
    rcases hz1 with hz1 | hz1
    · exact hdisj
        (by rw [hP1eq, SimpleGraph.Walk.tail_support_append]; exact List.mem_append_left _ hz1)
        (by rw [hP2eq, SimpleGraph.Walk.tail_support_append]; exact List.mem_append_right _ hz2)
    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.mem_singleton] at hz1
      exact ((walk_mem_support_tail_iff hP2b).mp hz2).2 hz1
  rcases isCycle_append_two_color hcne hQ₁_path hP2b hQ₁_nil hP2b_nil hQ₁c hP2bc hQ_disj
    with ⟨hcyc', hnm', hchg'⟩
  refine ⟨a, Q₁.append P2b, hcyc', hnm', by omega, ?_⟩
  simp only [Q₁, hP1eq, hP2eq, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_concat]
  omega

private theorem shorter_two_change_cycle_of_not_induced {G : SimpleGraph V}
    {δ : G.edgeSet → EdgeColor} {u : V} {C : G.Walk u u}
    (hC : C.IsCycle) (hnm : ¬IsMonochromaticWalk G δ C)
    (hchg : cycleColorChanges G δ C < 3) (hnotind : ¬IsInducedCycle G C) :
    ∃ (w : V) (C' : G.Walk w w),
      C'.IsCycle ∧ ¬IsMonochromaticWalk G δ C' ∧ cycleColorChanges G δ C' < 3 ∧
        C'.length < C.length := by
  rcases split_two_change_cycle hC hnm hchg with
    ⟨a, b, P_r, P_b, hcyc, hlen, hsupp, hedges, hPrnil, hPbnil, hPrc, hPbc⟩
  have hchord : ∃ x ∈ (P_r.append P_b).support, ∃ y ∈ (P_r.append P_b).support,
      G.Adj x y ∧ s(x, y) ∉ (P_r.append P_b).edges := by
    by_contra hall; push Not at hall
    exact hnotind ⟨hC, fun x hx y hy hxy ↦
      (hedges _).mp (hall x ((hsupp x).mpr hx) y ((hsupp y).mpr hy) hxy)⟩
  rcases hchord with ⟨x, hx, y, hy, hxy, hnot⟩
  rw [← hlen]
  by_cases hboth_r : x ∈ P_r.support ∧ y ∈ P_r.support
  · exact chord_same_side_shorter_cycle (by decide) hcyc hPrnil hPbnil hPrc hPbc
      hboth_r.1 hboth_r.2 hxy hnot
  · by_cases hboth_b : x ∈ P_b.support ∧ y ∈ P_b.support
    · have hnot_sw : s(x, y) ∉ (P_b.append P_r).edges := fun hmem ↦
        hnot (by rw [SimpleGraph.Walk.edges_append, List.mem_append] at hmem ⊢; exact hmem.symm)
      rcases chord_same_side_shorter_cycle (by decide) (isCycle_append_comm hcyc) hPbnil hPrnil
          hPbc hPrc hboth_b.1 hboth_b.2 hxy hnot_sw with ⟨w, C', h1, h2, h3, h4⟩
      exact ⟨w, C', h1, h2, h3, by
        rwa [SimpleGraph.Walk.length_append, Nat.add_comm, ← SimpleGraph.Walk.length_append] at h4⟩
    · have hinter : ∃ (x' y' : V) (hx'y' : G.Adj x' y'),
          x' ∈ P_r.support ∧ x' ≠ a ∧ x' ≠ b ∧ y' ∈ P_b.support ∧ y' ≠ a ∧ y' ≠ b := by
        rw [SimpleGraph.Walk.mem_support_append_iff] at hx hy
        rcases hx with hxr | hxb <;> rcases hy with hyr | hyb
        · exact (hboth_r ⟨hxr, hyr⟩).elim
        · exact ⟨x, y, hxy, hxr, fun h ↦ hboth_b ⟨h ▸ P_b.end_mem_support, hyb⟩,
            fun h ↦ hboth_b ⟨h ▸ P_b.start_mem_support, hyb⟩, hyb,
            fun h ↦ hboth_r ⟨hxr, h ▸ P_r.start_mem_support⟩,
            fun h ↦ hboth_r ⟨hxr, h ▸ P_r.end_mem_support⟩⟩
        · exact ⟨y, x, hxy.symm, hyr, fun h ↦ hboth_b ⟨hxb, h ▸ P_b.end_mem_support⟩,
            fun h ↦ hboth_b ⟨hxb, h ▸ P_b.start_mem_support⟩, hxb,
            fun h ↦ hboth_r ⟨h ▸ P_r.start_mem_support, hyr⟩,
            fun h ↦ hboth_r ⟨h ▸ P_r.end_mem_support, hyr⟩⟩
        · exact (hboth_b ⟨hxb, hyb⟩).elim
      rcases hinter with ⟨x', y', hx'y', hx'r, hx'a, hx'b, hy'b, hy'a, hy'b_ne⟩
      rcases EdgeColor.eq_or_eq (δ ⟨s(x', y'), G.mem_edgeSet.mpr hx'y'⟩) with hcol | hcol
      · exact chord_cross_side_shorter_cycle (by decide) hcyc hPrnil hPbnil hPrc hPbc
          hx'y' hcol hx'r hx'b hy'b hy'a hy'b_ne
      · have hcol' : δ ⟨s(y', x'), G.mem_edgeSet.mpr hx'y'.symm⟩ = .blue := by
          have heq : (⟨s(y', x'), G.mem_edgeSet.mpr hx'y'.symm⟩ : G.edgeSet) =
              ⟨s(x', y'), G.mem_edgeSet.mpr hx'y'⟩ := Subtype.ext Sym2.eq_swap
          rwa [heq]
        rcases chord_cross_side_shorter_cycle (by decide) (isCycle_append_comm hcyc) hPbnil hPrnil
            hPbc hPrc hx'y'.symm hcol' hy'b hy'a hx'r hx'b hx'a with ⟨w, C', h1, h2, h3, h4⟩
        exact ⟨w, C', h1, h2, h3, by
          rwa [SimpleGraph.Walk.length_append, Nat.add_comm,
            ← SimpleGraph.Walk.length_append] at h4⟩

private theorem exists_two_change_cycle_aux {G : SimpleGraph V} {δ : G.edgeSet → EdgeColor}
    {u v : V} {P_b : G.Walk u v} (hPb : P_b.IsPath)
    (hPbc : ∀ x ∈ walkEdgeColors G δ P_b, x = .blue) :
    ∀ {w : V} (P_pre : G.Walk u w) (P_suf : G.Walk w v),
      (P_pre.append P_suf).IsPath → ¬P_pre.Nil →
      (∀ x ∈ walkEdgeColors G δ P_pre, x = .red) →
      (∀ x ∈ walkEdgeColors G δ P_suf, x = .red) →
      (∀ z ∈ P_pre.support.dropLast, z ∈ P_b.support → z = u) →
      ∃ (x : V) (C : G.Walk x x),
        C.IsCycle ∧ ¬IsMonochromaticWalk G δ C ∧ cycleColorChanges G δ C = 2
  | w, P_pre, P_suf, hpath, hprenil, hprec, hsufc, hinv => by
    by_cases hw : w ∈ P_b.support
    · rcases hPb.mem_support_iff_exists_append.mp hw with ⟨B₁, _, hB₁, _, hBeq⟩
      have hPre_path : P_pre.IsPath := hpath.of_append_left
      have huw : u ≠ w := fun h ↦ by
        subst h; exact hprenil (SimpleGraph.Walk.isPath_iff_nil.mp hPre_path)
      have hB₁_nil : ¬B₁.Nil := fun h0 ↦ huw (hB₁.nil_iff_eq.mp h0)
      have hB₁c : ∀ x ∈ walkEdgeColors G δ B₁.reverse, x = .blue := fun x hx ↦ by
        rw [walkEdgeColors_reverse, List.mem_reverse] at hx
        exact hPbc x (by rw [hBeq, walkEdgeColors_append]; exact List.mem_append_left _ hx)
      have hdisj : P_pre.support.tail.Disjoint B₁.reverse.support.tail := fun z hz1 hz2 ↦ by
        have hzw : z ≠ w := ((walk_mem_support_tail_iff hB₁.reverse).mp hz2).2
        have hz_dl : z ∈ P_pre.support.dropLast := by
          have hmem := List.mem_of_mem_tail hz1
          have hlast : P_pre.support = P_pre.support.dropLast ++ [w] := by
            rw [← List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil P_pre)]
            simp [SimpleGraph.Walk.getLast_support]
          rw [hlast, List.mem_append, List.mem_singleton] at hmem
          exact hmem.resolve_right hzw
        have hz_Pb : z ∈ P_b.support := by
          have hmem := List.mem_of_mem_tail hz2
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem
          rw [hBeq, SimpleGraph.Walk.mem_support_append_iff]; exact Or.inl hmem
        exact ((walk_mem_support_tail_iff hPre_path).mp hz1).2 (hinv z hz_dl hz_Pb)
      rcases isCycle_append_two_color (by decide) hPre_path hB₁.reverse hprenil
          (by simpa using hB₁_nil) hprec hB₁c hdisj with ⟨hcyc, hnm, hchg⟩
      exact ⟨u, P_pre.append B₁.reverse, hcyc, hnm, hchg⟩
    · cases P_suf with
      | nil => exact (hw P_b.end_mem_support).elim
      | @cons _ w' _ hww' P_suf' =>
        refine exists_two_change_cycle_aux hPb hPbc (P_pre.concat hww') P_suf'
          (by rwa [SimpleGraph.Walk.concat_append])
          (fun h0 ↦ by
            have := SimpleGraph.Walk.length_eq_zero_iff.mpr h0
            simp only [SimpleGraph.Walk.length_concat] at this; omega)
          (fun x hx ↦ by
            rw [walkEdgeColors_concat, List.mem_append, List.mem_singleton] at hx
            exact hx.elim (hprec x) (fun h ↦ h ▸ hsufc _ (by simp)))
          (fun x hx ↦ hsufc x (List.mem_cons_of_mem _ hx)) (fun z hz hzPb ↦ ?_)
        rw [SimpleGraph.Walk.support_concat, List.dropLast_concat] at hz
        have hlast : P_pre.support = P_pre.support.dropLast ++ [w] := by
          rw [← List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil P_pre)]
          simp [SimpleGraph.Walk.getLast_support]
        rw [hlast, List.mem_append, List.mem_singleton] at hz
        exact hz.elim (fun h ↦ hinv z h hzPb) (fun h ↦ (hw (h ▸ hzPb)).elim)

private theorem exists_two_change_cycle_of_red_blue_reachable {G : SimpleGraph V}
    {δ : G.edgeSet → EdgeColor} {u v : V} (huv : u ≠ v)
    (hred : (colorSubgraph G δ .red).Reachable u v)
    (hblue : (colorSubgraph G δ .blue).Reachable u v) :
    ∃ (x : V) (C : G.Walk x x),
      C.IsCycle ∧ ¬IsMonochromaticWalk G δ C ∧ cycleColorChanges G δ C = 2 := by
  classical
  have htoPath_col : ∀ {c : EdgeColor} (W : (colorSubgraph G δ c).Walk u v),
      ∀ x ∈ walkEdgeColors G δ (W.map (SimpleGraph.Hom.ofLE (colorSubgraph_le G δ c))).toPath.1,
        x = c := fun W x hx ↦ by
    rw [walkEdgeColors_eq_map_edges] at hx
    rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
    exact walkEdgeColors_map_colorSubgraph W _ (by
      rw [walkEdgeColors_eq_map_edges]
      exact List.mem_map_of_mem (SimpleGraph.Walk.edges_bypass_subset_edges _ he))
  obtain ⟨Wr⟩ := hred; obtain ⟨Wb⟩ := hblue
  have hPrc := htoPath_col Wr; have hPbc := htoPath_col Wb
  set Pr := (Wr.map (SimpleGraph.Hom.ofLE (colorSubgraph_le G δ .red))).toPath
  set Pb := (Wb.map (SimpleGraph.Hom.ofLE (colorSubgraph_le G δ .blue))).toPath
  rcases Pr with ⟨Pr_w, hPr_p⟩
  cases Pr_w with
  | nil => exact (huv rfl).elim
  | @cons _ w _ huw Pr_suf =>
    let P_pre : G.Walk u w := .cons huw .nil
    exact exists_two_change_cycle_aux Pb.2 hPbc P_pre Pr_suf hPr_p (by simp [P_pre])
      (fun x hx ↦ by
        simp only [P_pre, walkEdgeColors_cons, walkEdgeColors_nil, List.mem_singleton] at hx
        exact hx ▸ hPrc _ (by simp))
      (fun x hx ↦ hPrc x (List.mem_cons_of_mem _ hx))
      (fun z hz _ ↦ by
        simp only [P_pre, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
          List.mem_singleton] at hz
        exact hz)

/-- A surjective edge coloring $\delta$ of $G$ by red and blue is a Cartesian NAC-coloring if
and only if for every induced non-monochromatic cycle $C$ in $G$, the colors change at least
three times along $C$. (This holds for every simple graph $G$, and in particular for every
connected graph.) -/
theorem lem_cartNACIffCondA {G : SimpleGraph V} {δ : G.edgeSet → EdgeColor}
    (hsurj : Function.Surjective δ) :
    IsCartesianNACColoring G δ ↔
      ∀ (u : V) (C : G.Walk u u), IsInducedCycle G C → ¬IsMonochromaticWalk G δ C →
        3 ≤ cycleColorChanges G δ C := by
  constructor
  · intro hcart u C hind hnm
    by_contra hlt; push Not at hlt
    rcases split_two_change_cycle hind.1 hnm hlt with
      ⟨a, b, P_r, P_b, hcyc, _, _, _, hPrnil, hPbnil, hPrc, hPbc⟩
    have hab : a ≠ b := fun h ↦ by
      subst h; exact hPrnil (SimpleGraph.Walk.isPath_iff_nil.mp (hcyc.isPath_of_append_left hPbnil))
    exact hcart.2 a b hab
      ⟨reachable_colorSubgraph_of_walk P_r hPrc, (reachable_colorSubgraph_of_walk P_b hPbc).symm⟩
  · intro hcond
    have hall : ∀ (n : ℕ) (u : V) (C : G.Walk u u), C.length = n → C.IsCycle →
        ¬IsMonochromaticWalk G δ C → 3 ≤ cycleColorChanges G δ C := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro u C hlen hC hnm
        by_contra hlt; push Not at hlt
        have hnotind : ¬IsInducedCycle G C := fun hind ↦ by have := hcond u C hind hnm; omega
        rcases shorter_two_change_cycle_of_not_induced hC hnm hlt hnotind with
          ⟨w, C', hC', hnm', hchg', hlen'⟩
        have := ih C'.length (hlen ▸ hlen') w C' rfl hC' hnm'; omega
    rw [isCartesianNACColoring_def, isNACColoring_def]
    refine ⟨⟨hsurj, fun u C hC ↦ ?_⟩, fun u v huv ⟨hred, hblue⟩ ↦ ?_⟩
    · by_cases hmono : IsMonochromaticWalk G δ C
      · exact Or.inl hmono
      · right
        have h3 := hall C.length u C rfl hC hmono
        have heven := listCyclicChanges_mod_two (walkEdgeColors G δ C)
        have hrc := listCyclicChanges_le_two_mul_count (walkEdgeColors G δ C) .red
        have hbc := listCyclicChanges_le_two_mul_count (walkEdgeColors G δ C) .blue
        rw [cycleColorChanges_def] at h3
        exact ⟨by omega, by omega⟩
    · rcases exists_two_change_cycle_of_red_blue_reachable huv hred hblue with
        ⟨x, C, hC, hnm, hchg⟩
      have := hall C.length x C rfl hC hnm; omega

end InducedCyclesAndColorChanges

/-! ### Lemma 1.13: Monochromatic AP-Classes Characterize Cartesian NAC-Colorings -/

section MonochromaticAPClasses

variable {V : Type*}

private theorem not_count_eq_one_of_isNAC {G : SimpleGraph V} {δ : G.edgeSet → EdgeColor}
    (hnac : IsNACColoring G δ) {u : V} {C : G.Walk u u} (hC : C.IsCycle)
    {c : EdgeColor} (h1 : (walkEdgeColors G δ C).count c = 1)
    (h2 : c.flip ∈ walkEdgeColors G δ C) : False := by
  rcases hnac.2 u C hC with ⟨c₀, hc₀⟩ | ⟨hr, hb⟩
  · have hmem : c ∈ walkEdgeColors G δ C := List.count_pos_iff.mp (by omega)
    exact EdgeColor.flip_ne c ((hc₀ _ h2).trans (hc₀ _ hmem).symm)
  · cases c <;> omega

private theorem triRel_eq_color_of_isNAC {G : SimpleGraph V} {δ : G.edgeSet → EdgeColor}
    (hnac : IsNACColoring G δ) {e₁ e₂ : G.edgeSet} (htri : TriRel G e₁ e₂) :
    δ e₁ = δ e₂ := by
  rw [triRel_def] at htri
  rcases htri with ⟨u, v, w, h3, h1, h2⟩
  rw [isThreeCycle_def] at h3
  let C : G.Walk u u := .cons h3.1 (.cons h3.2.1 (.cons h3.2.2 .nil))
  have hC : C.IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.cons_isPath_iff]
      exact ⟨⟨SimpleGraph.Walk.IsPath.nil, by simp [G.ne_of_adj h3.2.2]⟩,
        by simp [G.ne_of_adj h3.2.1, (G.ne_of_adj h3.1).symm]⟩
    · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false, not_or]
      refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
      · rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩
        · exact G.ne_of_adj h3.1 ha
        · exact G.ne_of_adj h3.2.2 ha.symm
      · rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact G.ne_of_adj h3.2.2 ha.symm
        · exact G.ne_of_adj h3.2.1 hb
  have hmono : IsMonochromaticWalk G δ C := by
    rcases hnac.2 u C hC with h | ⟨hr, hb⟩
    · exact h
    · have hsum : ∀ L : List EdgeColor, L.count .red + L.count .blue = L.length := by
        intro L; induction L with
        | nil => rfl
        | cons a _ ih =>
          cases a <;> simp only [List.count_cons, List.length_cons, beq_self_eq_true, beq_iff_eq,
            reduceCtorEq, ↓reduceIte] <;> omega
      have hlen := hsum (walkEdgeColors G δ C)
      have hlenC : C.length = 3 := rfl
      rw [walkEdgeColors_length, hlenC] at hlen; omega
  rcases hmono with ⟨c, hc⟩
  have he : ∀ e : G.edgeSet, (e.1 = s(u, v) ∨ e.1 = s(v, w) ∨ e.1 = s(w, u)) → δ e = c := by
    intro e h; rcases h with h | h | h
    · rw [show e = ⟨s(u, v), G.mem_edgeSet.mpr h3.1⟩ from Subtype.ext h]; exact hc _ (by simp [C])
    · rw [show e = ⟨s(v, w), G.mem_edgeSet.mpr h3.2.1⟩ from Subtype.ext h]; exact hc _ (by simp [C])
    · rw [show e = ⟨s(w, u), G.mem_edgeSet.mpr h3.2.2⟩ from Subtype.ext h]; exact hc _ (by simp [C])
  exact (he e₁ h1).trans (he e₂ h2).symm

private theorem parRel_eq_color_of_isCartesianNAC {G : SimpleGraph V} {δ : G.edgeSet → EdgeColor}
    (hcart : IsCartesianNACColoring G δ) {e₁ e₂ : G.edgeSet} (hpar : ParRel G e₁ e₂) :
    δ e₁ = δ e₂ := by
  rw [parRel_def] at hpar
  rcases hpar with ⟨u, v, w, z, h4, he₁, he₂⟩
  rw [isFourCycle_def] at h4
  rcases h4 with ⟨huw, hvz, huv, hvw, hwz, hzu⟩
  let C : G.Walk u u := .cons huv (.cons hvw (.cons hwz (.cons hzu .nil)))
  have hC : C.IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.cons_isPath_iff,
        SimpleGraph.Walk.cons_isPath_iff]
      exact ⟨⟨⟨SimpleGraph.Walk.IsPath.nil, by simp [G.ne_of_adj hzu]⟩,
        by simp [G.ne_of_adj hwz, huw.symm]⟩,
        by simp [G.ne_of_adj hvw, hvz, (G.ne_of_adj huv).symm]⟩
    · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false, not_or]
      refine ⟨fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_⟩
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact G.ne_of_adj huv h1
        · exact huw h1
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact huw h1
        · exact G.ne_of_adj hvw h2
      · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact G.ne_of_adj huv h2.symm
        · exact hvz h2
  let c₁ := δ ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
  let c₂ := δ ⟨s(v, w), G.mem_edgeSet.mpr hvw⟩
  let c₃ := δ ⟨s(w, z), G.mem_edgeSet.mpr hwz⟩
  let c₄ := δ ⟨s(z, u), G.mem_edgeSet.mpr hzu⟩
  have h13 : c₁ = c₃ := by
    by_contra hne
    have hcols : walkEdgeColors G δ C = [c₁, c₂, c₃, c₄] := rfl
    have hadj : ∀ {a b : V} (hab : G.Adj a b) (c : EdgeColor),
        δ ⟨s(a, b), G.mem_edgeSet.mpr hab⟩ = c → (colorSubgraph G δ c).Adj a b :=
      fun hab _ hc ↦ ⟨hab, hc⟩
    cases hc₁ : c₁ <;> cases hc₂ : c₂ <;> cases hc₃ : c₃ <;> cases hc₄ : c₄
    all_goals try exact hne (hc₁.trans hc₃.symm)
    · exact not_count_eq_one_of_isNAC hcart.1 hC (c := .blue)
        (by rw [hcols, hc₁, hc₂, hc₃, hc₄]; rfl) (by rw [hcols, hc₁]; simp)
    · exact hcart.2 u w huw
        ⟨(hadj huv .red hc₁).reachable.trans (hadj hvw .red hc₂).reachable,
         (hadj hzu .blue hc₄).symm.reachable.trans (hadj hwz .blue hc₃).symm.reachable⟩
    · exact hcart.2 v z hvz
        ⟨(hadj huv .red hc₁).symm.reachable.trans (hadj hzu .red hc₄).symm.reachable,
         (hadj hvw .blue hc₂).reachable.trans (hadj hwz .blue hc₃).reachable⟩
    · exact not_count_eq_one_of_isNAC hcart.1 hC (c := .red)
        (by rw [hcols, hc₁, hc₂, hc₃, hc₄]; rfl) (by rw [hcols, hc₃]; simp)
    · exact not_count_eq_one_of_isNAC hcart.1 hC (c := .blue)
        (by rw [hcols, hc₁, hc₂, hc₃, hc₄]; rfl) (by rw [hcols, hc₃]; simp)
    · exact hcart.2 v z hvz
        ⟨(hadj hvw .red hc₂).reachable.trans (hadj hwz .red hc₃).reachable,
         (hadj huv .blue hc₁).symm.reachable.trans (hadj hzu .blue hc₄).symm.reachable⟩
    · exact hcart.2 u w huw
        ⟨(hadj hzu .red hc₄).symm.reachable.trans (hadj hwz .red hc₃).symm.reachable,
         (hadj huv .blue hc₁).reachable.trans (hadj hvw .blue hc₂).reachable⟩
    · exact not_count_eq_one_of_isNAC hcart.1 hC (c := .red)
        (by rw [hcols, hc₁, hc₂, hc₃, hc₄]; rfl) (by rw [hcols, hc₁]; simp)
  exact (congrArg δ (Subtype.ext he₁)).trans (h13.trans (congrArg δ (Subtype.ext he₂)).symm)

private theorem exists_cons_of_mem_walkEdgeColors {G : SimpleGraph V} {δ : G.edgeSet → EdgeColor}
    {u : V} (C : G.Walk u u) {c : EdgeColor} (hc : c ∈ walkEdgeColors G δ C) :
    ∃ (a b : V) (hab : G.Adj a b) (W : G.Walk b a),
      δ ⟨s(a, b), G.mem_edgeSet.mpr hab⟩ = c ∧
      (walkEdgeColors G δ C).count c = 1 + (walkEdgeColors G δ W).count c := by
  rcases List.getElem_of_mem hc with ⟨k, hk, hget⟩
  have hk_le : k ≤ C.length := by rw [walkEdgeColors_length] at hk; omega
  rcases walkSplitAt C k hk_le with ⟨a, p, q, hCeq, hplen⟩
  have hq_cols : walkEdgeColors G δ q = (walkEdgeColors G δ C).drop k := by
    rw [hCeq, walkEdgeColors_append, List.drop_left' (by rw [walkEdgeColors_length, hplen])]
  cases q with
  | nil =>
    have : ((walkEdgeColors G δ C).drop k).length = 0 := by rw [← hq_cols]; rfl
    simp only [List.length_drop] at this; omega
  | @cons _ b _ hab q' =>
    have hcol : δ ⟨s(a, b), G.mem_edgeSet.mpr hab⟩ = c := by
      have h0 : (walkEdgeColors G δ (SimpleGraph.Walk.cons hab q'))[0]'(by simp) =
          ((walkEdgeColors G δ C).drop k)[0]'(by simpa using hk) := by simp [hq_cols]
      simpa [List.getElem_drop, hget] using h0
    refine ⟨a, b, hab, q'.append p, hcol, ?_⟩
    have hperm : List.Perm (walkEdgeColors G δ C)
        (walkEdgeColors G δ (SimpleGraph.Walk.cons hab (q'.append p))) := by
      rw [hCeq, walkEdgeColors_append, walkEdgeColors_cons, walkEdgeColors_cons,
        walkEdgeColors_append, ← List.cons_append]
      exact List.perm_append_comm
    rw [hperm.count_eq, walkEdgeColors_cons, List.count_cons, hcol, beq_self_eq_true]
    simp only [↓reduceIte]; omega

private theorem reachable_deleteEdges_of_walk_disjoint {G : SimpleGraph V} {r : APClass G}
    {b a : V} (W : G.Walk b a) (hdisj : ∀ e ∈ W.edges, e ∉ apClassEdges G r) :
    (G.deleteEdges (apClassEdges G r)).Reachable b a := by
  induction W with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hxy _ ih =>
    exact (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, hdisj _ (by simp)⟩).reachable.trans
      (ih fun e he ↦ hdisj e (List.mem_cons_of_mem _ he))

/-- For a walk-independent connected framework $(G, \rho)$ and a surjective edge coloring
$\delta : E_G \to \{\mathrm{red}, \mathrm{blue}\}$, $\delta$ is a Cartesian NAC-coloring if
and only if every angle-preserving class of $G$ is monochromatic. -/
theorem lem_monochromaticAPclassIffCartesian {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hwi : IsWalkIndependent G ρ)
    {δ : G.edgeSet → EdgeColor} (hsurj : Function.Surjective δ) :
    IsCartesianNACColoring G δ ↔ ∀ e₁ e₂ : G.edgeSet, APRel G e₁ e₂ → δ e₁ = δ e₂ := by
  constructor
  · intro hcart e₁ e₂ hap
    exact APRel.le_of_equiv (R := fun a b : G.edgeSet ↦ δ a = δ b)
      ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
      (fun _ _ ht ↦ triRel_eq_color_of_isNAC hcart.1 ht)
      (fun _ _ hp ↦ parRel_eq_color_of_isCartesianNAC hcart hp) hap
  · intro hmono
    rw [isCartesianNACColoring_def, isNACColoring_def]
    refine ⟨⟨hsurj, fun u C _ ↦ ?_⟩, fun u v huv ⟨hred, hblue⟩ ↦ ?_⟩
    · have hcount_ge2 : ∀ c : EdgeColor, c ∈ walkEdgeColors G δ C →
          2 ≤ (walkEdgeColors G δ C).count c := by
        intro c hc
        rcases exists_cons_of_mem_walkEdgeColors C hc with ⟨a, b, hab, W, hcol, hcnt⟩
        have hex : ∃ e ∈ W.edges, e ∈ apClassEdges G (apClassOfAdj G hab) := by
          by_contra hall; push Not at hall
          exact lem_APclassSeparatesEndpoints hwi hab
            (reachable_deleteEdges_of_walk_disjoint W hall).symm
        rcases hex with ⟨e, heW, heClass⟩
        rw [apClassEdges_def] at heClass; rcases heClass with ⟨heG, hcls⟩
        have hde : δ ⟨e, heG⟩ = c :=
          (hmono _ _ (apClassOf_eq_iff.mp (hcls.trans (apClassOfAdj_def G hab)))).trans hcol
        have hcW : c ∈ walkEdgeColors G δ W := by
          rw [walkEdgeColors_eq_map_edges]
          exact (show edgeColorExt G δ e = c by simp [edgeColorExt, heG, hde]) ▸
            List.mem_map_of_mem heW
        have := List.count_pos_iff.mpr hcW; omega
      by_cases hr : .red ∈ walkEdgeColors G δ C
      · by_cases hb : .blue ∈ walkEdgeColors G δ C
        · exact Or.inr ⟨hcount_ge2 .red hr, hcount_ge2 .blue hb⟩
        · exact Or.inl ⟨.red, fun x hx ↦ (EdgeColor.eq_or_eq x).resolve_right fun h ↦ hb (h ▸ hx)⟩
      · exact Or.inl ⟨.blue, fun x hx ↦ (EdgeColor.eq_or_eq x).resolve_left fun h ↦ hr (h ▸ hx)⟩
    · rcases lem_APclassesAreEdgeCuts hconn hwi huv with ⟨r, hnotreach⟩
      obtain ⟨e₀, he₀⟩ := apClassOf_surjective G r
      have hle_flip : colorSubgraph G δ (δ e₀).flip ≤ G.deleteEdges (apClassEdges G r) := by
        intro x y hxy
        refine SimpleGraph.deleteEdges_adj.mpr ⟨hxy.1, fun hmem ↦ ?_⟩
        rcases mem_apClassEdges_iff.mp hmem with ⟨hG, hcls⟩
        have heq := hmono _ _ (apClassOf_eq_iff.mp ((apClassOfAdj_def G hG ▸ hcls).trans he₀.symm))
        exact EdgeColor.flip_ne (δ e₀) (hxy.2.symm.trans heq)
      have hreach_flip : (colorSubgraph G δ (δ e₀).flip).Reachable u v := by
        cases h : δ e₀
        · simpa [EdgeColor.flip_red] using hblue
        · simpa [EdgeColor.flip_blue] using hred
      exact hnotreach (hreach_flip.mono hle_flip)

/-- A walk-independent connected framework admits a Cartesian NAC-coloring if and only if it has
at least two angle-preserving classes. -/
theorem exists_cartesianNAC_iff_nontrivial_APClass {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hwi : IsWalkIndependent G ρ) :
    (∃ δ : G.edgeSet → EdgeColor, IsCartesianNACColoring G δ) ↔ Nontrivial (APClass G) := by
  constructor
  · rintro ⟨δ, hcart⟩
    obtain ⟨e₁, he₁⟩ := hcart.1.1 .red; obtain ⟨e₂, he₂⟩ := hcart.1.1 .blue
    have hmono := (lem_monochromaticAPclassIffCartesian hconn hwi hcart.1.1).mp hcart
    refine ⟨⟨apClassOf G e₁, apClassOf G e₂, fun heq ↦ ?_⟩⟩
    have h12 := hmono e₁ e₂ (apClassOf_eq_iff.mp heq)
    rw [he₁, he₂] at h12; exact EdgeColor.noConfusion h12
  · rintro ⟨⟨r₀, r₁, hrne⟩⟩
    let δ : G.edgeSet → EdgeColor :=
      fun e ↦ @ite _ (apClassOf G e = r₀) (Classical.propDecidable _) .red .blue
    have hsurj : Function.Surjective δ := by
      intro c; cases c
      · obtain ⟨e₀, he₀⟩ := apClassOf_surjective G r₀; exact ⟨e₀, by simp [δ, he₀]⟩
      · obtain ⟨e₁, he₁⟩ := apClassOf_surjective G r₁; exact ⟨e₁, by simp [δ, he₁, hrne.symm]⟩
    refine ⟨δ, (lem_monochromaticAPclassIffCartesian hconn hwi hsurj).mpr fun e₁ e₂ hap ↦ ?_⟩
    have heq : apClassOf G e₁ = apClassOf G e₂ := apClassOf_eq_iff.mpr hap
    dsimp only [δ]; by_cases h : apClassOf G e₁ = r₀ <;> simp [h, ← heq]

end MonochromaticAPClasses

/-! ### Klavžar–Peterin Cartesian Product Equivalence -/

section KlavzarPeterinEquivalence

/-- The quotient graph on connected components of `colorSubgraph G δ c`, where two distinct
components are adjacent iff linked by an edge of the opposite color `c.flip`. -/
def colorQuotientGraph {V : Type u} (G : SimpleGraph V) (δ : G.edgeSet → EdgeColor)
    (c : EdgeColor) : SimpleGraph (colorSubgraph G δ c).ConnectedComponent where
  Adj C₁ C₂ :=
    C₁ ≠ C₂ ∧ ∃ u v : V, (colorSubgraph G δ c.flip).Adj u v ∧
      (colorSubgraph G δ c).connectedComponentMk u = C₁ ∧
      (colorSubgraph G δ c).connectedComponentMk v = C₂
  symm := ⟨by rintro C₁ C₂ ⟨hne, u, v, huv, hu, hv⟩; exact ⟨hne.symm, v, u, huv.symm, hv, hu⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem colorQuotientGraph_adj {V : Type u} (G : SimpleGraph V) (δ : G.edgeSet → EdgeColor)
    (c : EdgeColor) {C₁ C₂ : (colorSubgraph G δ c).ConnectedComponent} :
    (colorQuotientGraph G δ c).Adj C₁ C₂ ↔
      C₁ ≠ C₂ ∧ ∃ u v : V, (colorSubgraph G δ c.flip).Adj u v ∧
        (colorSubgraph G δ c).connectedComponentMk u = C₁ ∧
        (colorSubgraph G δ c).connectedComponentMk v = C₂ := by rfl

/-- Every graph with a Cartesian NAC-coloring embeds as a non-trivial subgraph of the Cartesian
product of two quotient graphs. -/
theorem isNontrivialSubgraphOfBoxProd_two_of_cartesianNAC {V : Type u} {G : SimpleGraph V}
    {δ : G.edgeSet → EdgeColor} (hcart : IsCartesianNACColoring G δ) :
    IsNontrivialSubgraphOfBoxProd G 2 := by
  let coordColor : Fin 2 → EdgeColor := fun i ↦ if i = 0 then .blue else .red
  let W : Fin 2 → Type u := fun i ↦ (colorSubgraph G δ (coordColor i)).ConnectedComponent
  let Q : ∀ i : Fin 2, SimpleGraph (W i) := fun i ↦ colorQuotientGraph G δ (coordColor i)
  have hsep : ∀ {u v : V} (c : EdgeColor), (colorSubgraph G δ c.flip).Adj u v →
      (colorSubgraph G δ c).connectedComponentMk u ≠
        (colorSubgraph G δ c).connectedComponentMk v := fun c huv hEq ↦ by
    have hreach_c := SimpleGraph.ConnectedComponent.eq.mp hEq
    cases c
    · exact hcart.2 _ _ (G.ne_of_adj huv.1) ⟨hreach_c, huv.reachable⟩
    · exact hcart.2 _ _ (G.ne_of_adj huv.1) ⟨huv.reachable, hreach_c⟩
  let h : G →g GraphCartesianProduct Q :=
    { toFun := fun v i ↦ (colorSubgraph G δ (coordColor i)).connectedComponentMk v
      map_rel' := fun {u v} huv ↦ by
        rw [graphCartesianProduct_adj]
        cases hcol : δ ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
        · have hadj_r : (colorSubgraph G δ .red).Adj u v := ⟨huv, hcol⟩
          refine ⟨0, ⟨hsep .blue hadj_r, u, v, hadj_r, rfl, rfl⟩, fun i hi ↦ ?_⟩
          have hi1 : i = 1 := by fin_cases i <;> simp_all
          exact hi1 ▸ SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj_r
        · have hadj_b : (colorSubgraph G δ .blue).Adj u v := ⟨huv, hcol⟩
          refine ⟨1, ⟨hsep .red hadj_b, u, v, hadj_b, rfl, rfl⟩, fun i hi ↦ ?_⟩
          have hi0 : i = 0 := by fin_cases i <;> simp_all
          exact hi0 ▸ SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj_b }
  rw [isNontrivialSubgraphOfBoxProd_def]
  refine ⟨W, Q, h, fun u v hEq ↦ ?_, fun i ↦ ?_⟩
  · by_contra huv
    exact hcart.2 u v huv
      ⟨SimpleGraph.ConnectedComponent.eq.mp (congrFun hEq 1),
       SimpleGraph.ConnectedComponent.eq.mp (congrFun hEq 0)⟩
  · obtain ⟨⟨e_val, he⟩, hcol⟩ := hcart.1.1 (coordColor i).flip
    induction e_val using Sym2.ind with
    | _ u v => exact ⟨u, v, hsep (coordColor i) ⟨G.mem_edgeSet.mp he, hcol⟩⟩

private noncomputable def boxProdColoring {V : Type u} {G : SimpleGraph V} {ℓ : ℕ}
    {W : Fin ℓ → Type u} {Q : ∀ i : Fin ℓ, SimpleGraph (W i)}
    (h : G →g GraphCartesianProduct Q) (i₀ : Fin ℓ) (e : G.edgeSet) : EdgeColor :=
  Sym2.lift ⟨fun u v ↦ @ite _ (h u i₀ = h v i₀) (Classical.propDecidable _) .blue .red,
    fun u v ↦ by
      dsimp only; by_cases heq : h u i₀ = h v i₀
      · simp [heq]
      · have heq' : h v i₀ ≠ h u i₀ := fun h' ↦ heq h'.symm; simp [heq, heq']⟩ e.1

private theorem boxProdColoring_mk_eq_blue {V : Type u} {G : SimpleGraph V} {ℓ : ℕ}
    {W : Fin ℓ → Type u} {Q : ∀ i : Fin ℓ, SimpleGraph (W i)}
    (h : G →g GraphCartesianProduct Q) (i₀ : Fin ℓ) {u v : V} (huv : G.Adj u v) :
    boxProdColoring h i₀ ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ = .blue ↔ h u i₀ = h v i₀ := by
  simp only [boxProdColoring, Sym2.lift_mk]; by_cases heq : h u i₀ = h v i₀ <;> simp [heq]

private theorem boxProdColoring_mk_eq_red {V : Type u} {G : SimpleGraph V} {ℓ : ℕ}
    {W : Fin ℓ → Type u} {Q : ∀ i : Fin ℓ, SimpleGraph (W i)}
    (h : G →g GraphCartesianProduct Q) (i₀ : Fin ℓ) {u v : V} (huv : G.Adj u v) :
    boxProdColoring h i₀ ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ = .red ↔ h u i₀ ≠ h v i₀ := by
  simp only [boxProdColoring, Sym2.lift_mk]; by_cases heq : h u i₀ = h v i₀ <;> simp [heq]

/-- Every connected non-trivial subgraph of a Cartesian product of $\ell \ge 2$ graphs admits a
Cartesian NAC-coloring. -/
theorem exists_cartesianNAC_of_isNontrivialSubgraphOfBoxProd {V : Type u} {G : SimpleGraph V}
    (hconn : G.Connected) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hbox : IsNontrivialSubgraphOfBoxProd G ℓ) :
    ∃ δ : G.edgeSet → EdgeColor, IsCartesianNACColoring G δ := by
  rw [isNontrivialSubgraphOfBoxProd_def] at hbox
  rcases hbox with ⟨W, Q, h, hinj, hnt⟩
  let i₀ : Fin ℓ := ⟨0, by omega⟩
  let i₁ : Fin ℓ := ⟨1, by omega⟩
  have hi₀₁ : i₁ ≠ i₀ := fun heq ↦ Nat.one_ne_zero (congrArg Fin.val heq)
  let δ := boxProdColoring h i₀
  have hblue_const : ∀ {a b : V} (P : G.Walk a b),
      (∀ x ∈ walkEdgeColors G δ P, x = .blue) → h a i₀ = h b i₀ := by
    intro a b P hc; induction P with
    | nil => rfl
    | cons hadj _ ih =>
      have h0 : boxProdColoring h i₀ ⟨s(_, _), G.mem_edgeSet.mpr hadj⟩ = .blue :=
        hc (δ ⟨s(_, _), G.mem_edgeSet.mpr hadj⟩) (by simp)
      exact ((boxProdColoring_mk_eq_blue h i₀ hadj).mp h0).trans
        (ih (fun x hx ↦ hc x (List.mem_cons_of_mem _ hx)))
  have hred_const : ∀ {a b : V} (P : G.Walk a b),
      (∀ x ∈ walkEdgeColors G δ P, x = .red) → ∀ i : Fin ℓ, i ≠ i₀ → h a i = h b i := by
    intro a b P hc i hi; induction P with
    | nil => rfl
    | cons hadj _ ih =>
      have h0 : boxProdColoring h i₀ ⟨s(_, _), G.mem_edgeSet.mpr hadj⟩ = .red :=
        hc (δ ⟨s(_, _), G.mem_edgeSet.mpr hadj⟩) (by simp)
      have hne := (boxProdColoring_mk_eq_red h i₀ hadj).mp h0
      rcases (graphCartesianProduct_adj Q).mp (h.map_rel hadj) with ⟨j, _, hrest⟩
      have hji₀ : j = i₀ := by by_contra hjne; exact hne (hrest i₀ (Ne.symm hjne))
      exact (hrest i (hji₀.symm ▸ hi)).trans (ih (fun x hx ↦ hc x (List.mem_cons_of_mem _ hx)))
  have hex_edge : ∀ {u v : V} (P : G.Walk u v) (c : EdgeColor),
      c ∈ walkEdgeColors G δ P → ∃ e : G.edgeSet, δ e = c := by
    intro u v P c hmem
    rw [walkEdgeColors_eq_map_edges] at hmem
    rcases List.mem_map.mp hmem with ⟨e, heP, hce⟩
    have heG := P.edges_subset_edgeSet heP
    exact ⟨⟨e, heG⟩, by simpa [edgeColorExt, heG] using hce⟩
  have hsurj : Function.Surjective δ := by
    intro c; cases c
    · rcases hnt i₀ with ⟨u, v, huv⟩; obtain ⟨P⟩ := hconn u v
      exact hex_edge P .red (by
        by_contra hnr; exact huv (hblue_const P fun x hx ↦
          (EdgeColor.eq_or_eq x).resolve_left fun hr ↦ hnr (hr ▸ hx)))
    · rcases hnt i₁ with ⟨u, v, huv⟩; obtain ⟨P⟩ := hconn u v
      exact hex_edge P .blue (by
        by_contra hnb; exact huv (hred_const P (fun x hx ↦
          (EdgeColor.eq_or_eq x).resolve_right fun hb ↦ hnb (hb ▸ hx)) i₁ hi₀₁))
  refine ⟨δ, ?_⟩
  rw [isCartesianNACColoring_def, isNACColoring_def]
  refine ⟨⟨hsurj, fun u C _ ↦ ?_⟩, fun u v huv ⟨hred, hblue⟩ ↦ ?_⟩
  · have hcount_ge2 : ∀ c : EdgeColor, c ∈ walkEdgeColors G δ C →
        2 ≤ (walkEdgeColors G δ C).count c := by
      intro c hc
      rcases exists_cons_of_mem_walkEdgeColors C hc with ⟨a, b, hab, P, hcol, hcnt⟩
      have hcP : c ∈ walkEdgeColors G δ P := by
        cases c
        · by_contra hnr
          exact (boxProdColoring_mk_eq_red h i₀ hab).mp hcol (hblue_const P fun x hx ↦
            (EdgeColor.eq_or_eq x).resolve_left fun hr ↦ hnr (hr ▸ hx)).symm
        · by_contra hnb
          have heq0 := (boxProdColoring_mk_eq_blue h i₀ hab).mp hcol
          have hex_j : ∃ j : Fin ℓ, j ≠ i₀ ∧ h a j ≠ h b j := by
            by_contra hall; push Not at hall
            exact G.ne_of_adj hab (hinj (funext fun j ↦
              if hj : j = i₀ then hj ▸ heq0 else hall j hj))
          rcases hex_j with ⟨j, hji₀, hnej⟩
          exact hnej (hred_const P (fun x hx ↦
            (EdgeColor.eq_or_eq x).resolve_right fun hb ↦ hnb (hb ▸ hx)) j hji₀).symm
      have := List.count_pos_iff.mpr hcP; omega
    by_cases hr : .red ∈ walkEdgeColors G δ C
    · by_cases hb : .blue ∈ walkEdgeColors G δ C
      · exact Or.inr ⟨hcount_ge2 .red hr, hcount_ge2 .blue hb⟩
      · exact Or.inl ⟨.red, fun x hx ↦ (EdgeColor.eq_or_eq x).resolve_right fun h ↦ hb (h ▸ hx)⟩
    · exact Or.inl ⟨.blue, fun x hx ↦ (EdgeColor.eq_or_eq x).resolve_left fun h ↦ hr (h ▸ hx)⟩
  · obtain ⟨Wr⟩ := hred; obtain ⟨Wb⟩ := hblue
    have heq_b := hblue_const (Wb.map (SimpleGraph.Hom.ofLE (colorSubgraph_le G δ .blue)))
      (walkEdgeColors_map_colorSubgraph Wb)
    have heq_r := hred_const (Wr.map (SimpleGraph.Hom.ofLE (colorSubgraph_le G δ .red)))
      (walkEdgeColors_map_colorSubgraph Wr)
    exact huv (hinj (funext fun i ↦ if hi : i = i₀ then hi ▸ heq_b else heq_r i hi))

/-- **Klavžar–Peterin equivalence**: A connected graph admits a Cartesian NAC-coloring if and only
if it is a non-trivial subgraph of a Cartesian product of $\ell \ge 2$ graphs. -/
theorem exists_cartesianNAC_iff_isNontrivialSubgraphOfBoxProd {V : Type u}
    {G : SimpleGraph V} (hconn : G.Connected) :
    (∃ δ : G.edgeSet → EdgeColor, IsCartesianNACColoring G δ) ↔
      ∃ ℓ : ℕ, 2 ≤ ℓ ∧ IsNontrivialSubgraphOfBoxProd G ℓ :=
  ⟨fun ⟨_, hcart⟩ ↦ ⟨2, le_rfl, isNontrivialSubgraphOfBoxProd_two_of_cartesianNAC hcart⟩,
   fun ⟨_, hℓ, hbox⟩ ↦ exists_cartesianNAC_of_isNontrivialSubgraphOfBoxProd hconn hℓ hbox⟩

/-- Sharp 2-factor form of the Klavžar–Peterin equivalence: a connected graph admits a Cartesian
NAC-coloring if and only if it is a non-trivial subgraph of a Cartesian product of two graphs. -/
theorem exists_cartesianNAC_iff_isNontrivialSubgraphOfBoxProd_two {V : Type u}
    {G : SimpleGraph V} (hconn : G.Connected) :
    (∃ δ : G.edgeSet → EdgeColor, IsCartesianNACColoring G δ) ↔
      IsNontrivialSubgraphOfBoxProd G 2 :=
  ⟨fun ⟨_, hcart⟩ ↦ isNontrivialSubgraphOfBoxProd_two_of_cartesianNAC hcart,
   fun hbox ↦ exists_cartesianNAC_of_isNontrivialSubgraphOfBoxProd hconn le_rfl hbox⟩

end KlavzarPeterinEquivalence

/-! ### Corollary 1.14: Flexibility, Cartesian NAC-Colorings, and Cartesian Products -/

section CorollaryFlexIffCartNAC

variable {V : Type u}

/-- For any walk-independent connected framework $(G, \rho)$ (finite or infinite), having at least
two angle-preserving classes, admitting a Cartesian NAC-coloring, and being a non-trivial subgraph
of a Cartesian product of $\ell \ge 2$ graphs are all equivalent. -/
theorem cor_CartNAC_iff_boxProd_and_APclasses {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hwi : IsWalkIndependent G ρ) :
    List.TFAE [
      Nontrivial (APClass G),
      ∃ δ : G.edgeSet → EdgeColor, IsCartesianNACColoring G δ,
      ∃ ℓ : ℕ, 2 ≤ ℓ ∧ IsNontrivialSubgraphOfBoxProd G ℓ
    ] := by
  tfae_have 1 ↔ 2 := (exists_cartesianNAC_iff_nontrivial_APClass hconn hwi).symm
  tfae_have 2 ↔ 3 := exists_cartesianNAC_iff_isNontrivialSubgraphOfBoxProd hconn
  tfae_finish

/-- Unconditional implication for arbitrary (finite or infinite) walk-independent connected
frameworks: existence of a Cartesian NAC-coloring implies continuous flexibility. -/
theorem cor_CartNAC_implies_flex {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hwi : IsWalkIndependent G ρ)
    (hcart : ∃ δ : G.edgeSet → EdgeColor, IsCartesianNACColoring G δ) :
    IsFlexible G ρ :=
  prop_twoAPclassesImplyFlex hconn hwi
    ((exists_cartesianNAC_iff_nontrivial_APClass hconn hwi).mp hcart)

/-- Infinitesimal characterization (valid for arbitrary finite or infinite connected graphs whose
3-cycles form non-degenerate triangles): infinitesimal flexibility, Cartesian NAC-colorings,
non-trivial Cartesian-product embeddings, and having at least two angle-preserving classes are all
equivalent. -/
theorem cor_InfFlexIffCartNAC {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hwi : IsWalkIndependent G ρ)
    (htri : ∀ u v w : V, IsThreeCycle G u v w → IsNonDegenerateTriangle ρ u v w) :
    List.TFAE [
      IsInfinitesimallyFlexible G ρ,
      ∃ δ : G.edgeSet → EdgeColor, IsCartesianNACColoring G δ,
      ∃ ℓ : ℕ, 2 ≤ ℓ ∧ IsNontrivialSubgraphOfBoxProd G ℓ,
      Nontrivial (APClass G)
    ] := by
  tfae_have 1 ↔ 4 := thm_main_infFlex_iff hconn hwi htri
  tfae_have 2 ↔ 4 := exists_cartesianNAC_iff_nontrivial_APClass hconn hwi
  tfae_have 2 ↔ 3 := exists_cartesianNAC_iff_isNontrivialSubgraphOfBoxProd hconn
  tfae_finish

/-- For a walk-independent finite connected framework $(G, \rho)$, the following are equivalent:
1. $(G, \rho)$ is continuously flexible,
2. $G$ admits a Cartesian NAC-coloring,
3. $G$ is a non-trivial subgraph of the Cartesian product of $\ell \ge 2$ graphs,
4. $G$ has at least two angle-preserving classes. -/
theorem cor_FlexIffCartNAC [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hwi : IsWalkIndependent G ρ) :
    List.TFAE [
      IsFlexible G ρ,
      ∃ δ : G.edgeSet → EdgeColor, IsCartesianNACColoring G δ,
      ∃ ℓ : ℕ, 2 ≤ ℓ ∧ IsNontrivialSubgraphOfBoxProd G ℓ,
      Nontrivial (APClass G)
    ] := by
  tfae_have 1 ↔ 4 := thm_main_flex_iff hconn hwi
  tfae_have 2 ↔ 4 := exists_cartesianNAC_iff_nontrivial_APClass hconn hwi
  tfae_have 2 ↔ 3 := exists_cartesianNAC_iff_isNontrivialSubgraphOfBoxProd hconn
  tfae_finish

end CorollaryFlexIffCartNAC

attribute [nolint defsWithUnderscore] instDecidableEqEdgeColor EdgeColor.flip colorSubgraph
  walkEdgeColors IsMonochromaticWalk IsNACColoring IsCartesianNACColoring listLinearChanges
  listCyclicChanges cycleColorChanges IsInducedCycle colorQuotientGraph

end Papers.arxiv_2305_01570
