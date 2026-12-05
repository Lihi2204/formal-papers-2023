module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Carmon, Amir Yehudayoff, "Dual
   Systolic Graphs", arXiv:2304.05456, https://arxiv.org/abs/2304.05456. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import Papers.arxiv_2304_05456.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Pseudo-Cubes, Dual Systolic Graphs, and Weak Variants

Structural predicates from Daniel Carmon and Amir Yehudayoff,
"Dual systolic graphs" (`arXiv:2304.05456`), extending `Papers.arxiv_2304_05456.Defs`:

- Pseudo-cubes (`IsPseudoCube`) and `χ(E_v) = [d]` characterization (`isPseudoCube_iff_range_eq`).
- Dual systolic graphs (`IsDualSystolic`).
- Component-restriction colorings `restrictColoringLast` on `deleteColor χ (Fin.last d)`,
  uniqueness of monochromatic neighbors (`existsUnique_color_neighbor`), regularity preservation
  (`isRegularOfDegree_toSimpleGraph_deleteColor`), and properness preservation.
- Weak pseudo-cubes (`IsWeakPseudoCube`), weak color-independence equivalence
  `isWeakPseudoCube_iff_weakColorIndep`, weakly dual systolic graphs (`IsWeaklyDualSystolic`),
  and graph-isomorphism transport lemmas (`IsWeakPseudoCube.iso`, `IsWeaklyDualSystolic.iso`).

## Main declarations

- `Papers.arxiv_2304_05456.IsPseudoCube`, `Papers.arxiv_2304_05456.IsDualSystolic`
- `Papers.arxiv_2304_05456.restrictColoringLast`,
  `Papers.arxiv_2304_05456.existsUnique_color_neighbor`,
  `Papers.arxiv_2304_05456.isRegularOfDegree_toSimpleGraph_deleteColor`
- `Papers.arxiv_2304_05456.IsWeakPseudoCube`,
  `Papers.arxiv_2304_05456.isWeakPseudoCube_iff_weakColorIndep`
- `Papers.arxiv_2304_05456.IsWeaklyDualSystolic`,
  `Papers.arxiv_2304_05456.IsWeakPseudoCube.iso`,
  `Papers.arxiv_2304_05456.IsWeaklyDualSystolic.iso`

## Source correspondence

- `main.tex:180-193`: `IsPseudoCube`, `isPseudoCube_iff_range_eq`.
- `main.tex:668-679`: `IsDualSystolic`.
- `main.tex:845-860`: `IsWeakPseudoCube` (following the explicitly stated inductive definition in
  `main.tex:858-859` and `main.tex:1072-1074`).
- `main.tex:874-883`: `IsWeaklyDualSystolic`.

## Formalization Notes

None. (In `main.tex:854-859`, the explicit sentence "This definition is inductive; for $d=1$, a
weak pseudo-cube is a perfect matching" specifies that the component condition in $G_{-d}$
recurses on $(d-1)$-dimensional weak pseudo-cubes, matching `main.tex:879-882` and the proof of
`thm:weakIso`.)
-/

universe u v

public section

open Finset SimpleGraph

namespace Papers.arxiv_2304_05456

section PseudoCubeAndSystolic

private lemma isRegularOfDegree_iff_of_locallyFinite {V : Type*} (G : SimpleGraph V)
    (inst₁ inst₂ : G.LocallyFinite) (d : ℕ) :
    @SimpleGraph.IsRegularOfDegree V G inst₁ d ↔
      @SimpleGraph.IsRegularOfDegree V G inst₂ d := by
  have h : inst₁ = inst₂ := Subsingleton.elim inst₁ inst₂
  subst h
  rfl

/-- A finite simple graph `G` with edge `d`-coloring `χ : G.EdgeLabeling (Fin d)` is a
`d`-dimensional *pseudo-cube* (`main.tex:180-193`) if it is `d`-regular, `χ` is a proper
edge coloring, and contracting edges of color `≠ i` creates no self-loop for each `i : Fin d`. -/
def IsPseudoCube {V : Type*} [Finite V] (G : SimpleGraph V) (d : ℕ)
    (χ : G.EdgeLabeling (Fin d)) : Prop :=
  (let _ : G.LocallyFinite := fun _ ↦ Fintype.ofFinite _; G.IsRegularOfDegree d) ∧
    G.IsProperEdgeColoring χ ∧ ∀ i : Fin d, (contractExceptColor χ i).Loopless

/-- Definitional expansion of `IsPseudoCube`. -/
theorem isPseudoCube_def {V : Type*} [Finite V] (G : SimpleGraph V) [inst : G.LocallyFinite]
    (d : ℕ) (χ : G.EdgeLabeling (Fin d)) :
    IsPseudoCube G d χ ↔
      G.IsRegularOfDegree d ∧ G.IsProperEdgeColoring χ ∧
        ∀ i : Fin d, (contractExceptColor χ i).Loopless := by
  rw [IsPseudoCube.eq_1,
    isRegularOfDegree_iff_of_locallyFinite G (fun _ ↦ Fintype.ofFinite _) inst d]

/-- `IsPseudoCube` restated with $\chi(E_v) = [d]$ at every vertex `v` (`main.tex:185-188`). -/
theorem isPseudoCube_iff_range_eq {V : Type*} [Finite V] (G : SimpleGraph V) [G.LocallyFinite]
    (d : ℕ) (χ : G.EdgeLabeling (Fin d)) :
    IsPseudoCube G d χ ↔
      G.IsRegularOfDegree d ∧
      (∀ v : V, Set.range (fun e : G.incidenceSet v ↦ χ ⟨e.1, G.incidenceSet_subset v e.2⟩) =
        Set.univ) ∧
      ∀ i : Fin d, (contractExceptColor χ i).Loopless := by
  rw [isPseudoCube_def]
  refine and_congr_right fun hreg ↦ and_congr_left fun _ ↦ ?_
  rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj]
  constructor
  · intro hprop v
    classical
    let _ : Fintype (G.incidenceSet v) := Fintype.ofFinite (G.incidenceSet v)
    have hbij : Function.Bijective
        (fun e : G.incidenceSet v ↦ χ ⟨e.1, G.incidenceSet_subset v e.2⟩) := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, G.ncard_incidenceSet,
          hreg.degree_eq v, Fintype.card_fin]⟩
      rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hcol
      obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.mp he₁.2
      obtain ⟨w₂, hw₂⟩ := Sym2.mem_iff_exists.mp he₂.2
      have hadj₁ : G.Adj v w₁ := by
        have h' := he₁.1
        rw [hw₁] at h'
        exact h'
      have hadj₂ : G.Adj v w₂ := by
        have h' := he₂.1
        rw [hw₂] at h'
        exact h'
      have hget : χ.get v w₁ hadj₁ = χ.get v w₂ hadj₂ := by
        have hs₁ : (⟨e₁, G.incidenceSet_subset v he₁⟩ : G.edgeSet) = ⟨s(v, w₁), hadj₁⟩ :=
          Subtype.ext hw₁
        have hs₂ : (⟨e₂, G.incidenceSet_subset v he₂⟩ : G.edgeSet) = ⟨s(v, w₂), hadj₂⟩ :=
          Subtype.ext hw₂
        change χ ⟨s(v, w₁), hadj₁⟩ = χ ⟨s(v, w₂), hadj₂⟩
        rw [← hs₁, ← hs₂]
        exact hcol
      have hw : w₁ = w₂ := hprop v w₁ w₂ hadj₁ hadj₂ hget
      exact Subtype.ext (hw₁.trans (hw ▸ hw₂.symm))
    exact hbij.surjective.range_eq
  · intro hsurj v w₁ w₂ h₁ h₂ hcol
    classical
    let _ : Fintype (G.incidenceSet v) := Fintype.ofFinite (G.incidenceSet v)
    have hbij : Function.Bijective
        (fun e : G.incidenceSet v ↦ χ ⟨e.1, G.incidenceSet_subset v e.2⟩) := by
      rw [Fintype.bijective_iff_surjective_and_card]
      exact ⟨Set.range_eq_univ.mp (hsurj v), by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, G.ncard_incidenceSet,
          hreg.degree_eq v, Fintype.card_fin]⟩
    have he₁ : s(v, w₁) ∈ G.incidenceSet v := ⟨h₁, Sym2.mem_mk_left v w₁⟩
    have he₂ : s(v, w₂) ∈ G.incidenceSet v := ⟨h₂, Sym2.mem_mk_left v w₂⟩
    have hinj := hbij.injective (a₁ := ⟨s(v, w₁), he₁⟩) (a₂ := ⟨s(v, w₂), he₂⟩) hcol
    have hsym := congrArg Subtype.val hinj
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨_, hw⟩ | ⟨_, hw⟩
    · exact hw
    · exact False.elim (h₁.ne' hw)

/-- A `d`-dimensional pseudo-cube `(G, χ)` is *dual systolic* (`main.tex:668-673`) if for every
color `i : Fin d`, contracting all edges of color `≠ i` produces a simple graph. -/
def IsDualSystolic {V : Type*} [Finite V] (G : SimpleGraph V) (d : ℕ)
    (χ : G.EdgeLabeling (Fin d)) : Prop :=
  IsPseudoCube G d χ ∧ ∀ i : Fin d, (contractExceptColor χ i).Simple

/-- Definitional expansion of `IsDualSystolic`. -/
theorem isDualSystolic_def {V : Type*} [Finite V] (G : SimpleGraph V) (d : ℕ)
    (χ : G.EdgeLabeling (Fin d)) :
    IsDualSystolic G d χ ↔
      IsPseudoCube G d χ ∧ ∀ i : Fin d, (contractExceptColor χ i).Simple := by
  rw [IsDualSystolic.eq_1]

/-- Restricted edge coloring on a connected component `C` of `deleteColor χ (Fin.last d)` using
the remaining `d` colors `Fin d`. -/
def restrictColoringLast {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (χ : G.EdgeLabeling (Fin (d + 1)))
    (C : (deleteColor χ (Fin.last d)).ConnectedComponent) :
    C.toSimpleGraph.EdgeLabeling (Fin d) :=
  SimpleGraph.EdgeLabeling.mk
    (fun u v h ↦ ⟨(χ.get u.1 v.1 (deleteColor_le χ (Fin.last d) h)).val, by
      have h' : (deleteColor χ (Fin.last d)).Adj u.1 v.1 := h
      obtain ⟨hadj, hne⟩ := deleteColor_adj.mp h'
      have hlt := (χ.get u.1 v.1 hadj).isLt
      have hval : (χ.get u.1 v.1 hadj).val ≠ d := fun hv ↦ hne (Fin.ext hv)
      omega⟩)
    (fun u v h ↦ Fin.ext <| by
      change (χ.get v.1 u.1 (deleteColor_le χ (Fin.last d) h.symm)).val =
        (χ.get u.1 v.1 (deleteColor_le χ (Fin.last d) h)).val
      exact congrArg Fin.val
        (SimpleGraph.EdgeLabeling.get_comm u.1 v.1 (deleteColor_le χ (Fin.last d) h.symm)))

/-- Value of `restrictColoringLast` on an edge `u ~ v` in `C.toSimpleGraph`. -/
@[simp, grind =]
theorem restrictColoringLast_get {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (χ : G.EdgeLabeling (Fin (d + 1)))
    (C : (deleteColor χ (Fin.last d)).ConnectedComponent)
    (u v : C) (h : C.toSimpleGraph.Adj u v) :
    ((restrictColoringLast χ C).get u v h).castSucc =
      χ.get u.1 v.1 (deleteColor_le χ (Fin.last d) h) := by
  rw [restrictColoringLast.eq_1, SimpleGraph.EdgeLabeling.get_mk]
  exact Fin.ext rfl

/-- In a `d`-regular properly `d`-edge-colored graph, every vertex has a unique
neighbor of color `i`. -/
theorem existsUnique_color_neighbor {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) {χ : G.EdgeLabeling (Fin d)}
    (hprop : G.IsProperEdgeColoring χ) (v : V) (i : Fin d) :
    ∃! w : V, ∃ h : G.Adj v w, χ.get v w h = i := by
  classical
  let _ : Fintype (G.incidenceSet v) := Fintype.ofFinite (G.incidenceSet v)
  have hbij : Function.Bijective
      (fun e : G.incidenceSet v ↦ χ ⟨e.1, G.incidenceSet_subset v e.2⟩) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, G.ncard_incidenceSet,
        hreg.degree_eq v, Fintype.card_fin]⟩
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hcol
    obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.mp he₁.2
    obtain ⟨w₂, hw₂⟩ := Sym2.mem_iff_exists.mp he₂.2
    have hadj₁ : G.Adj v w₁ := by
      have h' := he₁.1
      rw [hw₁] at h'
      exact h'
    have hadj₂ : G.Adj v w₂ := by
      have h' := he₂.1
      rw [hw₂] at h'
      exact h'
    have hget : χ.get v w₁ hadj₁ = χ.get v w₂ hadj₂ := by
      have hs₁ : (⟨e₁, G.incidenceSet_subset v he₁⟩ : G.edgeSet) = ⟨s(v, w₁), hadj₁⟩ :=
        Subtype.ext hw₁
      have hs₂ : (⟨e₂, G.incidenceSet_subset v he₂⟩ : G.edgeSet) = ⟨s(v, w₂), hadj₂⟩ :=
        Subtype.ext hw₂
      change χ ⟨s(v, w₁), hadj₁⟩ = χ ⟨s(v, w₂), hadj₂⟩
      rw [← hs₁, ← hs₂]
      exact hcol
    have hw : w₁ = w₂ :=
      (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hprop) v w₁ w₂ hadj₁ hadj₂ hget
    exact Subtype.ext (hw₁.trans (hw ▸ hw₂.symm))
  obtain ⟨⟨e, he⟩, he_col⟩ := hbij.surjective i
  obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp he.2
  have hadj : G.Adj v w := by
    have h' := he.1
    rw [hw] at h'
    exact h'
  have hs : (⟨e, G.incidenceSet_subset v he⟩ : G.edgeSet) = ⟨s(v, w), hadj⟩ := Subtype.ext hw
  refine ⟨w, ⟨hadj, ?_⟩, fun w' ⟨hadj', hcol'⟩ ↦ ?_⟩
  · change χ ⟨s(v, w), hadj⟩ = i
    rw [← hs]
    exact he_col
  · refine (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hprop) v w' w hadj' hadj ?_
    change χ.get v w' hadj' = χ.get v w hadj
    rw [hcol']
    change i = χ ⟨s(v, w), hadj⟩
    rw [← hs]
    exact he_col.symm

/-- Each connected component `C` of `deleteColor χ (Fin.last d)` in a `(d + 1)`-regular properly
`(d + 1)`-colored graph is `d`-regular. -/
theorem isRegularOfDegree_toSimpleGraph_deleteColor {V : Type*} [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree (d + 1))
    {χ : G.EdgeLabeling (Fin (d + 1))} (hprop : G.IsProperEdgeColoring χ)
    (C : (deleteColor χ (Fin.last d)).ConnectedComponent)
    [C.toSimpleGraph.LocallyFinite] :
    C.toSimpleGraph.IsRegularOfDegree d := by
  intro ⟨u, hu⟩
  obtain ⟨w₀, ⟨hw₀_adj, hw₀_col⟩, _⟩ := existsUnique_color_neighbor hreg hprop u (Fin.last d)
  have hdeg_u : (G.neighborSet u).ncard = d + 1 := by
    rw [G.ncard_neighborSet, hreg.degree_eq u]
  have hsub_del : (deleteColor χ (Fin.last d)).neighborSet u = G.neighborSet u \ {w₀} := by
    ext x
    simp only [SimpleGraph.mem_neighborSet, Set.mem_sdiff, Set.mem_singleton_iff, deleteColor_adj]
    constructor
    · rintro ⟨hadj, hne⟩
      refine ⟨hadj, fun hxw ↦ hne ?_⟩
      subst hxw; exact hw₀_col
    · rintro ⟨hadj, hne⟩
      refine ⟨hadj, fun hcol ↦ hne ?_⟩
      exact (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hprop) u x w₀ hadj hw₀_adj
        (hcol.trans hw₀_col.symm)
  have hncard_del : ((deleteColor χ (Fin.last d)).neighborSet u).ncard = d := by
    have hw₀_mem : w₀ ∈ G.neighborSet u := (G.mem_neighborSet u w₀).mpr hw₀_adj
    have hdiff := Set.ncard_sdiff_singleton_add_one hw₀_mem (Set.toFinite (G.neighborSet u))
    rw [hdeg_u, ← hsub_del] at hdiff
    omega
  rw [← C.toSimpleGraph.ncard_neighborSet]
  have heq_card : (C.toSimpleGraph.neighborSet ⟨u, hu⟩).ncard =
      ((deleteColor χ (Fin.last d)).neighborSet u).ncard := by
    refine Set.ncard_congr (fun x _ ↦ x.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro x hx
      rw [SimpleGraph.mem_neighborSet] at hx ⊢
      exact hx
    · intro x hx
      rw [SimpleGraph.mem_neighborSet] at hx
      have hxC : x ∈ C := C.mem_supp_of_adj_mem_supp hu hx
      exact ⟨⟨x, hxC⟩, (SimpleGraph.mem_neighborSet _ _ _).mpr hx, rfl⟩
  rw [heq_card, hncard_del]

/-- The restricted coloring `restrictColoringLast χ C` on a component of `deleteColor` is proper
whenever `χ` is proper. -/
theorem isProperEdgeColoring_restrictColoringLast {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {χ : G.EdgeLabeling (Fin (d + 1))} (hprop : G.IsProperEdgeColoring χ)
    (C : (deleteColor χ (Fin.last d)).ConnectedComponent) :
    C.toSimpleGraph.IsProperEdgeColoring (restrictColoringLast χ C) := by
  rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj]
  intro v w₁ w₂ h₁ h₂ hcol
  have hcol_get : (restrictColoringLast χ C).get v w₁ h₁ =
      (restrictColoringLast χ C).get v w₂ h₂ := hcol
  have hcol' : χ.get v.1 w₁.1 (deleteColor_le χ (Fin.last d) h₁) =
      χ.get v.1 w₂.1 (deleteColor_le χ (Fin.last d) h₂) := by
    rw [← restrictColoringLast_get χ C v w₁ h₁, ← restrictColoringLast_get χ C v w₂ h₂, hcol_get]
  exact Subtype.ext
    ((SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hprop) v.1 w₁.1 w₂.1
      (deleteColor_le χ (Fin.last d) h₁) (deleteColor_le χ (Fin.last d) h₂) hcol')

/-- A `d`-dimensional *weak pseudo-cube* (`main.tex:845-860`), defined inductively for `d ≥ 1`:
for `d = 1`, `G` is a `1`-regular properly colored graph (a perfect matching); for `d + 2`, `G` is
`(d + 2)`-regular, properly colored, `(contractExceptColor χ (Fin.last (d + 1))).Loopless`, and
every connected component of `deleteColor χ (Fin.last (d + 1))` is a `(d + 1)`-dimensional weak
pseudo-cube. -/
def IsWeakPseudoCube :
    ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (d : ℕ), G.EdgeLabeling (Fin d) → Prop
  | _, _, _, 0, _ => False
  | _, _, G, 1, χ =>
    (let _ : G.LocallyFinite := fun _ ↦ Fintype.ofFinite _; G.IsRegularOfDegree 1) ∧
      G.IsProperEdgeColoring χ
  | _, _, G, d + 2, χ =>
    (let _ : G.LocallyFinite := fun _ ↦ Fintype.ofFinite _; G.IsRegularOfDegree (d + 2)) ∧
      G.IsProperEdgeColoring χ ∧
      (contractExceptColor χ (Fin.last (d + 1))).Loopless ∧
      ∀ C : (deleteColor χ (Fin.last (d + 1))).ConnectedComponent,
        IsWeakPseudoCube C.toSimpleGraph (d + 1) (restrictColoringLast χ C)

@[simp]
theorem isWeakPseudoCube_zero {V : Type u} [Finite V] (G : SimpleGraph V)
    (χ : G.EdgeLabeling (Fin 0)) :
    IsWeakPseudoCube G 0 χ ↔ False := by
  rw [IsWeakPseudoCube.eq_1]

@[simp]
theorem isWeakPseudoCube_one {V : Type u} [Finite V] (G : SimpleGraph V) [inst : G.LocallyFinite]
    (χ : G.EdgeLabeling (Fin 1)) :
    IsWeakPseudoCube G 1 χ ↔ G.IsRegularOfDegree 1 ∧ G.IsProperEdgeColoring χ := by
  rw [IsWeakPseudoCube.eq_2,
    isRegularOfDegree_iff_of_locallyFinite G (fun _ ↦ Fintype.ofFinite _) inst 1]

theorem isWeakPseudoCube_succ_succ {V : Type u} [Finite V] (G : SimpleGraph V)
    [inst : G.LocallyFinite] (d : ℕ) (χ : G.EdgeLabeling (Fin (d + 2))) :
    IsWeakPseudoCube G (d + 2) χ ↔
      G.IsRegularOfDegree (d + 2) ∧ G.IsProperEdgeColoring χ ∧
        (contractExceptColor χ (Fin.last (d + 1))).Loopless ∧
        ∀ C : (deleteColor χ (Fin.last (d + 1))).ConnectedComponent,
          IsWeakPseudoCube C.toSimpleGraph (d + 1) (restrictColoringLast χ C) := by
  rw [IsWeakPseudoCube.eq_3,
    isRegularOfDegree_iff_of_locallyFinite G (fun _ ↦ Fintype.ofFinite _) inst (d + 2)]

/-- Equivalence of `IsWeakPseudoCube G d χ` (`1 ≤ d`) with weak color independence: for every
color `i : Fin d`, no edge of color `i` connects vertices reachable in `prefixColorSubgraph χ i`
(matching `main.tex:855-857` and `main.tex:1072-1074`). -/
theorem isWeakPseudoCube_iff_weakColorIndep :
    ∀ {d : ℕ} {V : Type u} [Finite V] (G : SimpleGraph V) [G.LocallyFinite]
      (χ : G.EdgeLabeling (Fin d)),
      IsWeakPseudoCube G d χ ↔
        1 ≤ d ∧ G.IsRegularOfDegree d ∧ G.IsProperEdgeColoring χ ∧
        ∀ (i : Fin d) ⦃u v : V⦄ (h : G.Adj u v), χ.get u v h = i →
          ¬ (prefixColorSubgraph χ i).Reachable u v
  | 0, V, _, G, _, χ => by
    simp [isWeakPseudoCube_zero]
  | 1, V, _, G, _, χ => by
    rw [isWeakPseudoCube_one]
    constructor
    · rintro ⟨hreg, hprop⟩
      refine ⟨le_rfl, hreg, hprop, fun i u v h _ hr ↦ ?_⟩
      have hi : i = 0 := Subsingleton.elim i _
      subst hi
      rw [prefixColorSubgraph_zero, SimpleGraph.reachable_bot] at hr
      exact h.ne hr
    · rintro ⟨_, hreg, hprop, _⟩
      exact ⟨hreg, hprop⟩
  | d + 2, V, _, G, _, χ => by
    rw [isWeakPseudoCube_succ_succ]
    have hcomp_iff : ∀ (C : (deleteColor χ (Fin.last (d + 1))).ConnectedComponent)
        (i : Fin (d + 1)) (u v : C) (h : C.toSimpleGraph.Adj u v),
        (restrictColoringLast χ C).get u v h = i →
        ((prefixColorSubgraph (restrictColoringLast χ C) i).Reachable u v ↔
          (prefixColorSubgraph χ i.castSucc).Reachable u.1 v.1) := by
      intro C i u v _ _
      constructor
      · rintro ⟨w⟩
        let f : prefixColorSubgraph (restrictColoringLast χ C) i →g
            prefixColorSubgraph χ i.castSucc :=
          { toFun := Subtype.val
            map_rel' := by
              intro x y hxy
              obtain ⟨hxy_adj, hcol⟩ := prefixColorSubgraph_adj.mp hxy
              refine prefixColorSubgraph_adj.mpr
                ⟨deleteColor_le χ (Fin.last (d + 1)) hxy_adj, ?_⟩
              rw [← restrictColoringLast_get χ C x y hxy_adj]
              exact Fin.castSucc_lt_castSucc_iff.mpr hcol }
        exact ⟨w.map f⟩
      · rintro ⟨w⟩
        have hlift : ∀ {a b : V} (w₀ : (prefixColorSubgraph χ i.castSucc).Walk a b),
            (ha : a ∈ C) → (hb : b ∈ C) →
            (prefixColorSubgraph (restrictColoringLast χ C) i).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
          intro a b w₀ ha hb
          induction w₀ with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x y z hxy w' ih' =>
            have hxy' : G.Adj x y := prefixColorSubgraph_le χ i.castSucc hxy
            have hcol_xy : χ.get x y hxy' < i.castSucc := (prefixColorSubgraph_adj.mp hxy).2
            have hxy_del : (deleteColor χ (Fin.last (d + 1))).Adj x y :=
              deleteColor_adj.mpr ⟨hxy', (hcol_xy.trans (Fin.castSucc_lt_last i)).ne⟩
            have hyC : y ∈ C := C.mem_supp_of_adj_mem_supp ha hxy_del
            have hxy_comp : C.toSimpleGraph.Adj ⟨x, ha⟩ ⟨y, hyC⟩ := hxy_del
            have hstep : (prefixColorSubgraph (restrictColoringLast χ C) i).Adj
                ⟨x, ha⟩ ⟨y, hyC⟩ := by
              refine prefixColorSubgraph_adj.mpr ⟨hxy_comp, ?_⟩
              rw [← Fin.castSucc_lt_castSucc_iff, restrictColoringLast_get]
              exact hcol_xy
            exact (SimpleGraph.Adj.reachable hstep).trans (ih' hyC hb)
        exact hlift w u.2 v.2
    constructor
    · rintro ⟨hreg, hprop, hloop, hcomps⟩
      refine ⟨by omega, hreg, hprop, fun i u v h hcol ↦ ?_⟩
      cases i using Fin.lastCases with
      | last =>
        rw [prefixColorSubgraph_last]
        exact (loopless_contractExceptColor_iff_not_reachable χ (Fin.last (d + 1))).mp
          hloop h hcol
      | cast j =>
        intro hr
        have hdel : (deleteColor χ (Fin.last (d + 1))).Adj u v :=
          deleteColor_adj.mpr ⟨h, (hcol ▸ Fin.castSucc_lt_last j).ne⟩
        let C := (deleteColor χ (Fin.last (d + 1))).connectedComponentMk u
        have huC : u ∈ C := rfl
        have hvC : v ∈ C := C.mem_supp_of_adj_mem_supp huC hdel
        let _ : C.toSimpleGraph.LocallyFinite := fun _ ↦ Fintype.ofFinite _
        have hih := (isWeakPseudoCube_iff_weakColorIndep C.toSimpleGraph
          (restrictColoringLast χ C)).mp (hcomps C)
        let hdelC : C.toSimpleGraph.Adj ⟨u, huC⟩ ⟨v, hvC⟩ := hdel
        have hcol_rest : (restrictColoringLast χ C).get ⟨u, huC⟩ ⟨v, hvC⟩ hdelC = j := by
          apply Fin.castSucc_injective
          rw [restrictColoringLast_get]
          exact hcol
        have hr' := (hcomp_iff C j ⟨u, huC⟩ ⟨v, hvC⟩ hdelC hcol_rest).mpr hr
        exact hih.2.2.2 j hdelC hcol_rest hr'
    · rintro ⟨_, hreg, hprop, hweak⟩
      refine ⟨hreg, hprop, ?_, fun C ↦ ?_⟩
      · rw [loopless_contractExceptColor_iff_not_reachable]
        intro u v h hcol
        simpa [prefixColorSubgraph_last] using hweak (Fin.last (d + 1)) h hcol
      · let _ : C.toSimpleGraph.LocallyFinite := fun _ ↦ Fintype.ofFinite _
        rw [isWeakPseudoCube_iff_weakColorIndep]
        refine ⟨by omega, isRegularOfDegree_toSimpleGraph_deleteColor hreg hprop C,
          isProperEdgeColoring_restrictColoringLast hprop C, fun j u v h hcol hr ↦ ?_⟩
        have hcol_g : χ.get u.1 v.1 (deleteColor_le χ (Fin.last (d + 1)) h) = j.castSucc := by
          rw [← restrictColoringLast_get χ C u v h, hcol]
        exact hweak j.castSucc (deleteColor_le χ (Fin.last (d + 1)) h) hcol_g
          ((hcomp_iff C j u v h hcol).mp hr)

/-- A `d`-dimensional weak pseudo-cube `(G, χ)` is *weakly dual systolic* (`main.tex:874-883`) if
for `d = 1` it is a `1`-dimensional weak pseudo-cube, and for `d + 2` contracting all colors
`≠ Fin.last (d + 1)` produces a simple graph and every connected component of
`deleteColor χ (Fin.last (d + 1))` is `(d + 1)`-dimensional weakly dual systolic. -/
def IsWeaklyDualSystolic :
    ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (d : ℕ), G.EdgeLabeling (Fin d) → Prop
  | _, _, _, 0, _ => False
  | _, _, G, 1, χ => IsWeakPseudoCube G 1 χ
  | _, _, G, d + 2, χ =>
    IsWeakPseudoCube G (d + 2) χ ∧
      (contractExceptColor χ (Fin.last (d + 1))).Simple ∧
      ∀ C : (deleteColor χ (Fin.last (d + 1))).ConnectedComponent,
        IsWeaklyDualSystolic C.toSimpleGraph (d + 1) (restrictColoringLast χ C)

@[simp]
theorem isWeaklyDualSystolic_zero {V : Type u} [Finite V] (G : SimpleGraph V)
    (χ : G.EdgeLabeling (Fin 0)) :
    IsWeaklyDualSystolic G 0 χ ↔ False := by
  rw [IsWeaklyDualSystolic.eq_1]

@[simp]
theorem isWeaklyDualSystolic_one {V : Type u} [Finite V] (G : SimpleGraph V)
    (χ : G.EdgeLabeling (Fin 1)) :
    IsWeaklyDualSystolic G 1 χ ↔ IsWeakPseudoCube G 1 χ := by
  rw [IsWeaklyDualSystolic.eq_2]

theorem isWeaklyDualSystolic_succ_succ {V : Type u} [Finite V] (G : SimpleGraph V) (d : ℕ)
    (χ : G.EdgeLabeling (Fin (d + 2))) :
    IsWeaklyDualSystolic G (d + 2) χ ↔
      IsWeakPseudoCube G (d + 2) χ ∧
        (contractExceptColor χ (Fin.last (d + 1))).Simple ∧
        ∀ C : (deleteColor χ (Fin.last (d + 1))).ConnectedComponent,
          IsWeaklyDualSystolic C.toSimpleGraph (d + 1) (restrictColoringLast χ C) := by
  rw [IsWeaklyDualSystolic.eq_3]

/-- Extracting `IsWeakPseudoCube` from `IsWeaklyDualSystolic`. -/
theorem IsWeaklyDualSystolic.isWeakPseudoCube {V : Type u} [Finite V] {G : SimpleGraph V}
    {d : ℕ} {χ : G.EdgeLabeling (Fin d)} (h : IsWeaklyDualSystolic G d χ) :
    IsWeakPseudoCube G d χ := by
  cases d with
  | zero =>
    rw [isWeaklyDualSystolic_zero] at h
    exact False.elim h
  | succ n =>
    cases n with
    | zero =>
      rw [isWeaklyDualSystolic_one] at h
      exact h
    | succ m =>
      rw [isWeaklyDualSystolic_succ_succ] at h
      exact h.1

/-- Transporting `IsWeakPseudoCube` along a graph isomorphism `φ : G ≃g H`. -/
theorem IsWeakPseudoCube.iso {V : Type u} {W : Type v} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ} {χ : H.EdgeLabeling (Fin d)}
    (φ : G ≃g H) (hH : IsWeakPseudoCube H d χ) :
    IsWeakPseudoCube G d (χ.pullback φ.toHom) := by
  let _ : G.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  let _ : H.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  rw [isWeakPseudoCube_iff_weakColorIndep] at hH ⊢
  rcases hH with ⟨hd, hreg, hprop, hweak⟩
  refine ⟨hd, fun u ↦ ?_, hprop.pullback_of_injective φ.toHom φ.injective,
    fun i u v hadj hcol hr ↦ ?_⟩
  · rw [← φ.degree_eq u]; exact hreg (φ u)
  · have hcol' : χ.get (φ u) (φ v) (φ.map_rel_iff.mpr hadj) = i := by
      simpa using hcol
    refine hweak i (φ.map_rel_iff.mpr hadj) hcol' ?_
    obtain ⟨w⟩ := hr
    refine ⟨w.map ⟨φ, fun {x y} hxy ↦ ?_⟩⟩
    obtain ⟨hxy_adj, hxy_col⟩ := prefixColorSubgraph_adj.mp hxy
    exact prefixColorSubgraph_adj.mpr ⟨φ.map_rel_iff.mpr hxy_adj, by simpa using hxy_col⟩

/-- Transporting `IsWeaklyDualSystolic` along a graph isomorphism `φ : G ≃g H`. -/
theorem IsWeaklyDualSystolic.iso :
    ∀ {d : ℕ} {V : Type u} {W : Type v} [Finite V] [Finite W]
      {G : SimpleGraph V} {H : SimpleGraph W} {χ : H.EdgeLabeling (Fin d)},
      (φ : G ≃g H) → IsWeaklyDualSystolic H d χ →
      IsWeaklyDualSystolic G d (χ.pullback φ.toHom)
  | 0, V, W, _, _, G, H, χ, φ, hH => by
    rw [isWeaklyDualSystolic_zero] at hH
    exact False.elim hH
  | 1, V, W, _, _, G, H, χ, φ, hH => by
    rw [isWeaklyDualSystolic_one] at hH ⊢
    exact hH.iso φ
  | d + 2, V, W, _, _, G, H, χ, φ, hH => by
    rw [isWeaklyDualSystolic_succ_succ] at hH ⊢
    rcases hH with ⟨hwp, hsimp, hcomps⟩
    let hdel_iso : deleteColor (χ.pullback φ.toHom) (Fin.last (d + 1)) ≃g
        deleteColor χ (Fin.last (d + 1)) :=
      { toEquiv := φ.toEquiv
        map_rel_iff' := by
          intro x y
          simp only [deleteColor_adj, RelIso.coe_fn_toEquiv]
          exact ⟨fun ⟨hxy, hc⟩ ↦ ⟨φ.map_rel_iff.mp hxy, by simpa using hc⟩,
            fun ⟨hxy, hc⟩ ↦ ⟨φ.map_rel_iff.mpr hxy, by simpa using hc⟩⟩ }
    have hdel_coe : ∀ z : V, hdel_iso z = φ z := fun _ ↦ rfl
    refine ⟨hwp.iso φ, ?_, fun C ↦ ?_⟩
    · rw [simple_contractExceptColor_iff] at hsimp ⊢
      have hcc_inj : ∀ x y : V,
          (deleteColor (χ.pullback φ.toHom) (Fin.last (d + 1))).connectedComponentMk x =
            (deleteColor (χ.pullback φ.toHom) (Fin.last (d + 1))).connectedComponentMk y ↔
          (deleteColor χ (Fin.last (d + 1))).connectedComponentMk (φ x) =
            (deleteColor χ (Fin.last (d + 1))).connectedComponentMk (φ y) := by
        intro x y
        simp_rw [SimpleGraph.ConnectedComponent.eq, ← hdel_coe x, ← hdel_coe y]
        exact (hdel_iso.reachable_iff (u := x) (v := y)).symm
      refine ⟨?_, fun u₁ v₁ u₂ v₂ h₁ h₂ hc₁ hc₂ hu hv ↦ ?_⟩
      · rw [loopless_contractExceptColor_iff]
        intro u v h hcol heq
        have hcol' : χ.get (φ u) (φ v) (φ.map_rel_iff.mpr h) = Fin.last (d + 1) := by
          simpa using hcol
        exact (loopless_contractExceptColor_iff χ (Fin.last (d + 1))).mp hsimp.1
          (φ.map_rel_iff.mpr h) hcol' ((hcc_inj u v).mp heq)
      · have hsym := hsimp.2 (φ.map_rel_iff.mpr h₁) (φ.map_rel_iff.mpr h₂)
          (by simpa using hc₁) (by simpa using hc₂)
          ((hcc_inj u₁ u₂).mp hu) ((hcc_inj v₁ v₂).mp hv)
        rw [Sym2.eq_iff] at hsym ⊢
        rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨φ.injective h1, φ.injective h2⟩
        · exact Or.inr ⟨φ.injective h1, φ.injective h2⟩
    · let C' : (deleteColor χ (Fin.last (d + 1))).ConnectedComponent :=
        hdel_iso.connectedComponentEquiv C
      let ψ : C.toSimpleGraph ≃g C'.toSimpleGraph :=
        { toEquiv := SimpleGraph.ConnectedComponent.isoEquivSupp hdel_iso C
          map_rel_iff' := fun {_ _} ↦ hdel_iso.map_rel_iff }
      have hcol_eq : (restrictColoringLast χ C').pullback ψ.toHom =
          restrictColoringLast (χ.pullback φ.toHom) C := by
        apply SimpleGraph.EdgeLabeling.ext_get
        intro x y hxy
        have hget_pb : ((restrictColoringLast χ C').pullback ψ.toHom).get x y hxy =
            (restrictColoringLast χ C').get (ψ x) (ψ y) (ψ.map_rel_iff.mpr hxy) := rfl
        rw [hget_pb]
        apply Fin.castSucc_injective
        rw [restrictColoringLast_get, restrictColoringLast_get]
        have hpb : (χ.pullback φ.toHom).get x.1 y.1 (deleteColor_le _ _ hxy) =
            χ ⟨s(φ x.1, φ y.1), φ.map_rel_iff.mpr (deleteColor_le _ _ hxy)⟩ := rfl
        rw [SimpleGraph.EdgeLabeling.get_eq, hpb]
        congr 1
      rw [← hcol_eq]
      exact IsWeaklyDualSystolic.iso ψ (hcomps C')

end PseudoCubeAndSystolic

end Papers.arxiv_2304_05456
