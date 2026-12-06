module

/- Source paper attribution (adapted work):
   Adapted from: Clinton T. Conley, Jan Grebík, and Oleg Pikhurko,
   "Local version of Vizing's theorem for multi-graphs", arXiv:2306.04173v2,
   https://arxiv.org/abs/2306.04173 (J. Graph Theory, https://doi.org/10.1002/jgt.23155).
   Copyright (c) 2023-2024 Clinton T. Conley, Jan Grebík, and Oleg Pikhurko,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2306_04173.Defs

import PaperLib.Combinatorics.Graph.Bipartite
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Instances.Discrete

/-!
# Vertex Multiplicity, Partial Local Edge Colourings, and Potential

Basic API for vertex maximum multiplicity $\pi(x)$, total and partial proper local edge
colourings, coloured degrees $d_\phi(z)$, missing and safe colour sets $\overline{\phi}(x)$ and
$\widetilde{\phi}(x)$, and the potential function $\Phi(\phi)$ from Sections 1 and 2 of
Clinton T. Conley, Jan Grebík, and Oleg Pikhurko, *"Local version of Vizing's theorem for
multi-graphs"* (`arXiv:2306.04173v2`).

## Main declarations

- `edgeMultiplicity_le_maxMultiplicityAt`, `maxMultiplicityAt_le_iff`,
  `maxMultiplicityAt_le_degree`, `maxMultiplicityAt_le_maxMultiplicity`,
  `maxMultiplicityAt_eq_one_of_simple`, `degree_eq_sum_edgeMultiplicity_erase`: local vertex
  multiplicity $\pi(x)$ bounds, simple-graph cases, and degree-multiplicity decomposition.
- `isLocalEdgeColoring_iff_exists_inc`, `isLocalEdgeColoring_iff_of_simple`: total local proper
  edge colouring characterizations (`eq:main`).
- `IsColorMissing.update_none`, `IsProperPartialColoring.update_none`,
  `IsProperPartialColoring.update_some`, `IsProperPartialColoring.toEdgeColoring`,
  `isLocalPartialColoring_iff_isLink`, `IsLocalPartialColoring.update_some_of_isLink`,
  `IsProperLocalKColoring.update_some`, `IsProperLocalKColoring.toEdgeColoring`: partial proper
  local `[k]`-colouring update lemmas and totalization (`eq:Locality`).
- `coloredDegree_add_one_le_degree_of_none`, `coe_mem_missingColors_iff`,
  `coe_mem_safeColors_iff`, `min_le_card_safeColors_add_coloredDegree`,
  `safeColors_nonempty_of_none`, `summable_card_safeColors`,
  `potential_lt_of_card_safeColors_lt`, `potential_add_eq_of_eq_off_pair`,
  `potential_update_some_lt`: pigeonhole lower bounds on safe colours and potential monotonicity.

## Source correspondence

- `eq:main`, `eq:Locality` (Sec. 1, lines 105–108; Sec. 2, lines 144–150):
  `isLocalEdgeColoring_iff_exists_inc`, `isLocalEdgeColoring_iff_of_simple`,
  `isLocalPartialColoring_iff_isLink`, `IsProperLocalKColoring.update_some`,
  `IsProperLocalKColoring.isLocalEdgeColoring_toEdgeColoring`.
- Sec. 2, lines 136–140: `edgeMultiplicity_le_maxMultiplicityAt`, `maxMultiplicityAt_le_iff`,
  `maxMultiplicityAt_le_degree`, `degree_eq_sum_edgeMultiplicity_erase`.
- Sec. 2, lines 168–180 & Sec. 3, line 220: `coloredDegree_add_one_le_degree_of_none`,
  `coe_mem_missingColors_iff`, `coe_mem_safeColors_iff`,
  `min_le_card_safeColors_add_coloredDegree`, `safeColors_nonempty_of_none`,
  `summable_card_safeColors`, `potential_lt_of_card_safeColors_lt`,
  `potential_add_eq_of_eq_off_pair`, `potential_update_some_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_04173

open Finset Set
open scoped Graph

/-! ### 1. Vertex Maximum Multiplicity and Degree Decomposition -/

section MaxMultiplicityAt

variable {α β : Type*} {G : Graph α β}

private theorem bddAbove_edgeMult [Finite E(G)] (x : α) :
    BddAbove ((G.edgeMultiplicity x) '' (V(G) \ {x})) :=
  ⟨G.incidenceCount x, by rintro _ ⟨y, -, rfl⟩; exact G.edgeMultiplicity_le_incidenceCount_left x y⟩

/-- For `y ∈ V(G)` with `y ≠ x`, `G.edgeMultiplicity x y ≤ maxMultiplicityAt G x`. -/
theorem edgeMultiplicity_le_maxMultiplicityAt [Finite E(G)] {x y : α} (hy : y ∈ V(G))
    (hyx : y ≠ x) : G.edgeMultiplicity x y ≤ maxMultiplicityAt G x := by
  rw [maxMultiplicityAt_def]
  exact le_csSup (bddAbove_edgeMult x) ⟨y, ⟨hy, hyx⟩, rfl⟩

/-- Upper-bound characterization of `maxMultiplicityAt G x` when `E(G)` is finite. -/
theorem maxMultiplicityAt_le_iff [Finite E(G)] {x : α} {m : ℕ} :
    maxMultiplicityAt G x ≤ m ↔ ∀ y ∈ V(G), y ≠ x → G.edgeMultiplicity x y ≤ m :=
  ⟨fun hm y hy hyx ↦ (edgeMultiplicity_le_maxMultiplicityAt hy hyx).trans hm,
    fun h ↦ by
      rw [maxMultiplicityAt_def]
      exact csSup_le' (by rintro _ ⟨y, ⟨hy, hyx⟩, rfl⟩; exact h y hy hyx)⟩

/-- In a loopless finite-edge multigraph, `maxMultiplicityAt G x ≤ G.degree x`. -/
theorem maxMultiplicityAt_le_degree [G.Loopless] [Finite E(G)] (x : α) :
    maxMultiplicityAt G x ≤ G.degree x :=
  (G.degree_eq_incidenceCount x) ▸
    maxMultiplicityAt_le_iff.mpr fun y _ _ ↦ G.edgeMultiplicity_le_incidenceCount_left x y

/-- On a finite-vertex multigraph, `maxMultiplicityAt G x ≤ G.maxMultiplicity`. -/
theorem maxMultiplicityAt_le_maxMultiplicity [Finite V(G)] (x : α) :
    maxMultiplicityAt G x ≤ G.maxMultiplicity := by
  rw [maxMultiplicityAt_def]
  exact csSup_le' (by rintro _ ⟨y, -, rfl⟩; exact G.edgeMultiplicity_le_maxMultiplicity x y)

/-- A vertex with empty incidence set has `maxMultiplicityAt` equal to `0`. -/
theorem maxMultiplicityAt_eq_zero_of_incidenceSet_eq_empty {x : α} (h : G.incidenceSet x = ∅) :
    maxMultiplicityAt G x = 0 := by
  rw [maxMultiplicityAt_def]
  exact Nat.eq_zero_of_le_zero <| csSup_le' <| by
    rintro _ ⟨y, -, rfl⟩
    rw [G.edgeMultiplicity_def,
      eq_empty_of_subset (G.linkEdgeSet_subset_incidenceSet_left x y) h, Set.ncard_empty]

/-- An ambient vertex outside `V(G)` has `maxMultiplicityAt` equal to `0`. -/
theorem maxMultiplicityAt_eq_zero_of_notMem {x : α} (hx : x ∉ V(G)) :
    maxMultiplicityAt G x = 0 :=
  maxMultiplicityAt_eq_zero_of_incidenceSet_eq_empty (G.incidenceSet_eq_empty_of_notMem hx)

/-- If `G.Inc e x` in a loopless finite-edge multigraph, then `1 ≤ maxMultiplicityAt G x`. -/
theorem one_le_maxMultiplicityAt_of_inc [G.Loopless] [Finite E(G)] {e : β} {x : α}
    (h : G.Inc e x) : 1 ≤ maxMultiplicityAt G x :=
  let ⟨y, hxy⟩ := h
  ((Set.ncard_pos (G.finite_linkEdgeSet (Set.toFinite E(G)) x y)).mpr
    ⟨e, (G.mem_linkEdgeSet_iff x y e).mpr hxy⟩).trans_le
    (G.edgeMultiplicity_def x y ▸ edgeMultiplicity_le_maxMultiplicityAt hxy.right_mem hxy.ne.symm)

/-- If `G.Inc e x` in a loopless finite-edge multigraph,
`2 ≤ G.degree x + maxMultiplicityAt G x`. -/
theorem two_le_degree_add_maxMultiplicityAt_of_inc [G.Loopless] [Finite E(G)] {e : β} {x : α}
    (h : G.Inc e x) : 2 ≤ G.degree x + maxMultiplicityAt G x := by
  have := one_le_maxMultiplicityAt_of_inc h
  have := maxMultiplicityAt_le_degree (G := G) x
  omega

/-- In a simple multigraph, `maxMultiplicityAt G x ≤ 1`. -/
theorem maxMultiplicityAt_le_one_of_simple [G.Simple] (x : α) : maxMultiplicityAt G x ≤ 1 := by
  rw [maxMultiplicityAt_def]
  exact csSup_le' (by rintro _ ⟨y, -, rfl⟩; exact G.edgeMultiplicity_le_one x y)

/-- In a simple multigraph, any `x` incident to an edge `e` has `maxMultiplicityAt G x = 1`. -/
theorem maxMultiplicityAt_eq_one_of_simple [G.Simple] {e : β} {x : α} (h : G.Inc e x) :
    maxMultiplicityAt G x = 1 := by
  apply le_antisymm (maxMultiplicityAt_le_one_of_simple x)
  obtain ⟨y, hxy⟩ := h
  have hmult : G.edgeMultiplicity x y = 1 := by
    rw [G.edgeMultiplicity_def, show G.linkEdgeSet x y = {e} by
      ext f
      exact ⟨fun hf ↦ ((G.mem_linkEdgeSet_iff x y f).mp hf).eq hxy,
        fun hf ↦ (G.mem_linkEdgeSet_iff x y f).mpr (hf ▸ hxy)⟩, Set.ncard_singleton]
  rw [maxMultiplicityAt_def]
  exact hmult ▸ le_csSup ⟨1, by rintro _ ⟨z, -, rfl⟩; exact G.edgeMultiplicity_le_one x z⟩
    ⟨y, ⟨hxy.right_mem, hxy.ne.symm⟩, rfl⟩

/-- If `H.Adj x y` in `H : SimpleGraph α`,
`maxMultiplicityAt (Graph.ofSimpleGraph H) x = 1`. -/
theorem maxMultiplicityAt_ofSimpleGraph_of_adj {H : SimpleGraph α} {x y : α} (hadj : H.Adj x y) :
    maxMultiplicityAt (Graph.ofSimpleGraph H) x = 1 :=
  maxMultiplicityAt_eq_one_of_simple (e := s(x, y))
    (show (Graph.ofSimpleGraph H).Inc s(x, y) x by simp [hadj])

private theorem ncard_biUnion_finset_eq_sum {ι γ : Type*} (s : Finset ι) (f : ι → Set γ)
    (hdisj : (s : Set ι).PairwiseDisjoint f) (hfin : ∀ i ∈ s, (f i).Finite) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hd : Disjoint (f a) (⋃ i ∈ s, f i) := Set.disjoint_iUnion₂_right.mpr fun i hi ↦
      hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ ha (h ▸ hi))
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Set.ncard_union_eq hd
      (hfin a (Finset.mem_insert_self a s)) (s.finite_toSet.biUnion fun i hi ↦
        hfin i (Finset.mem_insert_of_mem hi)),
      ih (hdisj.subset (by simp)) fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)]

/-- In a finite loopless multigraph, `G.degree x.1` equals the sum of `G.edgeMultiplicity x.1 y.1`
over `y ∈ Finset.univ.erase x`. -/
theorem degree_eq_sum_edgeMultiplicity_erase [G.Loopless] [Fintype V(G)] [Finite E(G)]
    [DecidableEq V(G)] (x : V(G)) :
    G.degree x.1 = ∑ y ∈ Finset.univ.erase x, G.edgeMultiplicity x.1 y.1 := by
  rw [G.degree_eq_incidenceCount, G.incidenceCount_def, show G.incidenceSet x.1 =
      ⋃ y ∈ Finset.univ.erase x, G.linkEdgeSet x.1 y.1 from by
    ext e
    simp only [Graph.mem_incidenceSet, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ,
      and_true, Graph.mem_linkEdgeSet_iff]
    exact ⟨fun ⟨z, hxz⟩ ↦ ⟨⟨z, hxz.right_mem⟩, fun h ↦ hxz.ne.symm (congrArg Subtype.val h), hxz⟩,
      fun ⟨_, _, hxy⟩ ↦ hxy.inc_left⟩,
    ncard_biUnion_finset_eq_sum _ _ (fun _ _ _ _ hne ↦
      G.disjoint_linkEdgeSet_of_ne_right x.1 fun h ↦ hne (Subtype.ext h))
      fun y _ ↦ G.finite_linkEdgeSet (Set.toFinite E(G)) x.1 y.1]
  exact Finset.sum_congr rfl fun y _ ↦ (G.edgeMultiplicity_def x.1 y.1).symm

end MaxMultiplicityAt

/-! ### 2. Total and Partial Proper Local Edge Colourings -/

section LocalEdgeColoring

variable {α β : Type*} {G : Graph α β}

/-- Endpoint-existential characterization of `IsLocalEdgeColoring`. -/
theorem isLocalEdgeColoring_iff_exists_inc {G : Graph α β} {ϕ : G.EdgeColoring ℕ+} :
    IsLocalEdgeColoring G ϕ ↔
      ∀ e : E(G), ∃ x : α, G.Inc e.1 x ∧ (ϕ e : ℕ) ≤ G.degree x + maxMultiplicityAt G x :=
  ⟨fun h e ↦ let ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.2
    (le_max_iff.mp (h hxy)).elim (fun hx ↦ ⟨x, hxy.inc_left, hx⟩) (fun hy ↦ ⟨y, hxy.inc_right, hy⟩),
   fun h e _ _ hxy ↦ let ⟨_, hinc, hle⟩ := h e
    (hinc.eq_or_eq_of_isLink hxy).elim (fun hzx ↦ hzx ▸ hle.trans (le_max_left _ _))
      fun hzy ↦ hzy ▸ hle.trans (le_max_right _ _)⟩

/-- On a simple multigraph, `IsLocalEdgeColoring G ϕ` reduces to
`(ϕ e : ℕ) ≤ max (G.degree x) (G.degree y) + 1`. -/
theorem isLocalEdgeColoring_iff_of_simple [G.Simple] {ϕ : G.EdgeColoring ℕ+} :
    IsLocalEdgeColoring G ϕ ↔
      ∀ ⦃e : E(G)⦄ ⦃x y : α⦄, G.IsLink e.1 x y → (ϕ e : ℕ) ≤ max (G.degree x) (G.degree y) + 1 := by
  rw [isLocalEdgeColoring_iff]
  refine forall₃_congr fun e x y ↦ imp_congr_right fun hxy ↦ ?_
  rw [maxMultiplicityAt_eq_one_of_simple hxy.inc_left,
    maxMultiplicityAt_eq_one_of_simple hxy.inc_right]
  omega

end LocalEdgeColoring

section PartialColoring

variable {α β : Type*} {G : Graph α β}

/-- Uncolouring an edge `e₀` preserves `IsColorMissing G ϕ x c`. -/
theorem IsColorMissing.update_none [DecidableEq E(G)] {ϕ : E(G) → Option ℕ+} {x : α} {c : ℕ+}
    (h : IsColorMissing G ϕ x c) (e₀ : E(G)) :
    IsColorMissing G (Function.update ϕ e₀ none) x c := fun e he hcol ↦
  if he0 : e = e₀ then by simp [he0] at hcol else h he (by simpa [he0] using hcol)

/-- Uncolouring an edge `e₀` preserves `IsProperPartialColoring G ϕ`. -/
theorem IsProperPartialColoring.update_none [DecidableEq E(G)] {ϕ : E(G) → Option ℕ+}
    (h : IsProperPartialColoring G ϕ) (e₀ : E(G)) :
    IsProperPartialColoring G (Function.update ϕ e₀ none) := fun e₁ e₂ _ _ h₁ h₂ hc₁ hc₂ ↦ by
  by_cases he₁ : e₁ = e₀; · simp [he₁] at hc₁
  by_cases he₂ : e₂ = e₀; · simp [he₂] at hc₂
  exact h h₁ h₂ (by simpa [he₁] using hc₁) (by simpa [he₂] using hc₂)

/-- Assigning a colour `c` missing at both endpoints of `e₀` preserves `IsProperPartialColoring`. -/
theorem IsProperPartialColoring.update_some [DecidableEq E(G)] {ϕ : E(G) → Option ℕ+}
    (h : IsProperPartialColoring G ϕ) {e₀ : E(G)} {x y : α} {c : ℕ+}
    (hlink : G.IsLink e₀.1 x y) (hx : IsColorMissing G ϕ x c) (hy : IsColorMissing G ϕ y c) :
    IsProperPartialColoring G (Function.update ϕ e₀ (some c)) :=
  fun e₁ e₂ _ _ h₁ h₂ hc₁ hc₂ ↦ by
    by_cases he₁ : e₁ = e₀ <;> by_cases he₂ : e₂ = e₀
    · exact he₁.trans he₂.symm
    · rw [he₁, Function.update_self] at hc₁; rw [Function.update_of_ne he₂] at hc₂
      exact ((he₁ ▸ h₁).eq_or_eq_of_isLink hlink).elim
        (fun hzx ↦ absurd (Option.some.inj hc₁ ▸ hc₂) (hx (hzx ▸ h₂)))
        (fun hzy ↦ absurd (Option.some.inj hc₁ ▸ hc₂) (hy (hzy ▸ h₂)))
    · rw [Function.update_of_ne he₁] at hc₁; rw [he₂, Function.update_self] at hc₂
      exact ((he₂ ▸ h₂).eq_or_eq_of_isLink hlink).elim
        (fun hzx ↦ absurd (Option.some.inj hc₂ ▸ hc₁) (hx (hzx ▸ h₁)))
        (fun hzy ↦ absurd (Option.some.inj hc₂ ▸ hc₁) (hy (hzy ▸ h₁)))
    · exact h h₁ h₂ (by simpa [he₁] using hc₁) (by simpa [he₂] using hc₂)

/-- Convert a total proper partial colouring `ϕ` (`∀ e, (ϕ e).isSome`) to `G.EdgeColoring ℕ+`. -/
@[expose, nolint defsWithUnderscore]
def IsProperPartialColoring.toEdgeColoring {ϕ : E(G) → Option ℕ+}
    (hproper : IsProperPartialColoring G ϕ) (htotal : ∀ e : E(G), (ϕ e).isSome) :
    G.EdgeColoring ℕ+ :=
  Graph.EdgeColoring.mk (fun e ↦ (ϕ e).get (htotal e)) fun e₁ e₂ _ hne h₁ h₂ heq ↦
    hne (hproper h₁ h₂ (Option.some_get (htotal e₁)).symm
      (heq ▸ (Option.some_get (htotal e₂)).symm))

/-- Evaluation of `IsProperPartialColoring.toEdgeColoring` on an edge `e`. -/
@[simp, grind =]
theorem IsProperPartialColoring.toEdgeColoring_apply {ϕ : E(G) → Option ℕ+}
    (hproper : IsProperPartialColoring G ϕ) (htotal : ∀ e : E(G), (ϕ e).isSome) (e : E(G)) :
    hproper.toEdgeColoring htotal e = (ϕ e).get (htotal e) := by
  simp [IsProperPartialColoring.toEdgeColoring]

/-- Link-maximum characterization of `IsLocalPartialColoring`. -/
theorem isLocalPartialColoring_iff_isLink {G : Graph α β} {ϕ : E(G) → Option ℕ+} :
    IsLocalPartialColoring G ϕ ↔
      ∀ ⦃e : E(G)⦄ ⦃x y : α⦄ ⦃c : ℕ+⦄, G.IsLink e.1 x y → ϕ e = some c →
        (c : ℕ) ≤ max (G.degree x + maxMultiplicityAt G x) (G.degree y + maxMultiplicityAt G y) :=
  ⟨fun h _ _ _ _ hxy hc ↦ let ⟨_, hinc, hle⟩ := h hc
    (hinc.eq_or_eq_of_isLink hxy).elim (fun hzx ↦ hzx ▸ hle.trans (le_max_left _ _))
      fun hzy ↦ hzy ▸ hle.trans (le_max_right _ _),
   fun h e _ hc ↦ let ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.2
    (le_max_iff.mp (h hxy hc)).elim (fun hx ↦ ⟨x, hxy.inc_left, hx⟩)
      fun hy ↦ ⟨y, hxy.inc_right, hy⟩⟩

/-- Colouring a link `G.IsLink e₀.1 x y` within the endpoint locality bound preserves
`IsLocalPartialColoring`. -/
theorem IsLocalPartialColoring.update_some_of_isLink [DecidableEq E(G)] {ϕ : E(G) → Option ℕ+}
    (h : IsLocalPartialColoring G ϕ) {e₀ : E(G)} {x y : α} {c : ℕ+} (hxy : G.IsLink e₀.1 x y)
    (hle : (c : ℕ) ≤
      max (G.degree x + maxMultiplicityAt G x) (G.degree y + maxMultiplicityAt G y)) :
    IsLocalPartialColoring G (Function.update ϕ e₀ (some c)) := fun e _ hd ↦ by
  by_cases he : e = e₀
  · rw [he, Function.update_self] at hd; obtain rfl := Option.some.inj hd
    exact (le_max_iff.mp hle).elim (fun hx ↦ ⟨x, he ▸ hxy.inc_left, hx⟩)
      fun hy ↦ ⟨y, he ▸ hxy.inc_right, hy⟩
  · exact h (by simpa [he] using hd)

/-- Extract `IsProperPartialColoring` from `IsProperLocalKColoring`. -/
theorem IsProperLocalKColoring.proper {k : ℕ} {ϕ : E(G) → Option ℕ+}
    (h : IsProperLocalKColoring G k ϕ) : IsProperPartialColoring G ϕ := h.1

/-- Extract `IsLocalPartialColoring` from `IsProperLocalKColoring`. -/
theorem IsProperLocalKColoring.isLocal {k : ℕ} {ϕ : E(G) → Option ℕ+}
    (h : IsProperLocalKColoring G k ϕ) : IsLocalPartialColoring G ϕ := h.2.1

/-- Every colour assigned by `h : IsProperLocalKColoring G k ϕ` is at most `k`. -/
theorem IsProperLocalKColoring.le_of_eq_some {k : ℕ} {ϕ : E(G) → Option ℕ+}
    (h : IsProperLocalKColoring G k ϕ) {e : E(G)} {c : ℕ+} (hc : ϕ e = some c) :
    (c : ℕ) ≤ k := h.2.2 hc

/-- Extending `ϕ` on `G.IsLink e₀.1 x y` by `c` missing at `x, y` preserves
`IsProperLocalKColoring`. -/
theorem IsProperLocalKColoring.update_some [DecidableEq E(G)] {k : ℕ} {ϕ : E(G) → Option ℕ+}
    (h : IsProperLocalKColoring G k ϕ) {e₀ : E(G)} {x y : α} {c : ℕ+}
    (hlink : G.IsLink e₀.1 x y) (hx : IsColorMissing G ϕ x c) (hy : IsColorMissing G ϕ y c)
    (hloc : (c : ℕ) ≤
      max (G.degree x + maxMultiplicityAt G x) (G.degree y + maxMultiplicityAt G y))
    (hk : (c : ℕ) ≤ k) :
    IsProperLocalKColoring G k (Function.update ϕ e₀ (some c)) :=
  ⟨h.proper.update_some hlink hx hy, h.isLocal.update_some_of_isLink hlink hloc, fun e _ hd ↦ by
    by_cases he : e = e₀; · rw [he, Function.update_self] at hd; exact (Option.some.inj hd) ▸ hk
    exact h.le_of_eq_some (by simpa [he] using hd)⟩

/-- Convert a total `IsProperLocalKColoring` (`∀ e, (ϕ e).isSome`) to `G.EdgeColoring ℕ+`. -/
@[expose, nolint defsWithUnderscore]
def IsProperLocalKColoring.toEdgeColoring {k : ℕ} {ϕ : E(G) → Option ℕ+}
    (h : IsProperLocalKColoring G k ϕ) (htotal : ∀ e : E(G), (ϕ e).isSome) :
    G.EdgeColoring ℕ+ :=
  h.proper.toEdgeColoring htotal

/-- The total edge colouring `h.toEdgeColoring htotal` is local. -/
theorem IsProperLocalKColoring.isLocalEdgeColoring_toEdgeColoring {k : ℕ} {ϕ : E(G) → Option ℕ+}
    (h : IsProperLocalKColoring G k ϕ) (htotal : ∀ e : E(G), (ϕ e).isSome) :
    IsLocalEdgeColoring G (h.toEdgeColoring htotal) :=
  isLocalEdgeColoring_iff_exists_inc.mpr fun e ↦ h.isLocal <| Eq.symm <| by
    change some (h.proper.toEdgeColoring htotal e) = ϕ e
    rw [IsProperPartialColoring.toEdgeColoring_apply]; exact Option.some_get (htotal e)

/-- Every edge value of `h.toEdgeColoring htotal` is at most `k`. -/
theorem IsProperLocalKColoring.coe_toEdgeColoring_le {k : ℕ} {ϕ : E(G) → Option ℕ+}
    (h : IsProperLocalKColoring G k ϕ) (htotal : ∀ e : E(G), (ϕ e).isSome) (e : E(G)) :
    (h.toEdgeColoring htotal e : ℕ) ≤ k := h.le_of_eq_some <| Eq.symm <| by
  change some (h.proper.toEdgeColoring htotal e) = ϕ e
  rw [IsProperPartialColoring.toEdgeColoring_apply]; exact Option.some_get (htotal e)

end PartialColoring

/-! ### 3. Coloured Degree, Missing/Safe Colours, and Potential -/

section SafeColorsAndPotential

variable {α β : Type*} {G : Graph α β}

private theorem ncard_inc_eq_incidenceCount (G : Graph α β) (z : α) :
    {e : E(G) | G.Inc e.1 z}.ncard = G.incidenceCount z := by
  rw [G.incidenceCount_def, show G.incidenceSet z = Subtype.val '' {e : E(G) | G.Inc e.1 z} from by
    ext b; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Graph.mem_incidenceSet]
    exact ⟨fun h ↦ ⟨b, h.edge_mem, h, rfl⟩, fun ⟨_, _, h, rfl⟩ ↦ h⟩,
    Set.ncard_image_of_injective _ Subtype.val_injective]

/-- If an uncoloured edge `e` is incident to `z`, then `coloredDegree G ϕ z + 1 ≤ G.degree z`. -/
theorem coloredDegree_add_one_le_degree_of_none [Finite E(G)] {ϕ : E(G) → Option ℕ+} {e : E(G)}
    {z : α} (hinc : G.Inc e.1 z) (hnone : ϕ e = none) :
    coloredDegree G ϕ z + 1 ≤ G.degree z := by
  have hnotMem : e ∉ {f : E(G) | (ϕ f).isSome ∧ G.Inc f.1 z} := by simp [hnone]
  rw [coloredDegree_def, G.degree_eq_incidenceCount_add_ncard_loopSet_of_finite,
    ← Set.ncard_insert_of_notMem hnotMem (Set.toFinite _), ← ncard_inc_eq_incidenceCount G z]
  exact (Set.ncard_le_ncard (fun _ hf ↦ (Set.mem_insert_iff.mp hf).elim (fun h ↦ h ▸ hinc)
    And.right) (Set.toFinite _)).trans (Nat.le_add_right _ _)

/-- Bridge between `c : ℕ+` membership in `missingColors G k ϕ x` and `IsColorMissing G ϕ x c`. -/
theorem coe_mem_missingColors_iff {G : Graph α β} {k : ℕ} {ϕ : E(G) → Option ℕ+} {x : α}
    {c : ℕ+} : (c : ℕ) ∈ missingColors G k ϕ x ↔ (c : ℕ) ≤ k ∧ IsColorMissing G ϕ x c := by
  rw [mem_missingColors_iff, isColorMissing_iff]
  exact ⟨fun ⟨_, hk, h⟩ ↦ ⟨hk, fun e he hce ↦ h he hce rfl⟩,
    fun ⟨hk, h⟩ ↦ ⟨c.pos, hk, fun e a he ha hca ↦ h he (Subtype.ext hca ▸ ha)⟩⟩

/-- Bridge between `c : ℕ+` membership in `safeColors G k ϕ x` and `IsColorMissing G ϕ x c`. -/
theorem coe_mem_safeColors_iff {G : Graph α β} {k : ℕ} {ϕ : E(G) → Option ℕ+} {x : α} {c : ℕ+} :
    (c : ℕ) ∈ safeColors G k ϕ x ↔
      (c : ℕ) ≤ k ∧ (c : ℕ) ≤ G.degree x + maxMultiplicityAt G x ∧ IsColorMissing G ϕ x c := by
  rw [safeColors_def, Finset.mem_inter, Finset.mem_Icc, coe_mem_missingColors_iff]
  exact ⟨fun ⟨⟨hk, hm⟩, _, hd⟩ ↦ ⟨hk, hd, hm⟩, fun ⟨hk, hd, hm⟩ ↦ ⟨⟨hk, hm⟩, c.pos, hd⟩⟩

/-- Safe-colour congruence when two colourings share the same missing colours at `x`. -/
theorem safeColors_congr {k : ℕ} {ϕ ϕ' : E(G) → Option ℕ+} {x : α}
    (h : ∀ c : ℕ+, IsColorMissing G ϕ' x c ↔ IsColorMissing G ϕ x c) :
    safeColors G k ϕ' x = safeColors G k ϕ x := by
  ext n; by_cases hn : 1 ≤ n
  · let c : ℕ+ := ⟨n, hn⟩
    change (c : ℕ) ∈ safeColors G k ϕ' x ↔ (c : ℕ) ∈ safeColors G k ϕ x
    rw [coe_mem_safeColors_iff, coe_mem_safeColors_iff, h c]
  · simp [mem_safeColors_iff, hn]

/-- Any vertex `x` with empty incidence set has `safeColors G k ϕ x = ∅`. -/
theorem safeColors_eq_empty_of_incidenceSet_eq_empty {k : ℕ} {ϕ : E(G) → Option ℕ+} {x : α}
    (h : G.incidenceSet x = ∅) : safeColors G k ϕ x = ∅ := by
  have hdeg : G.degree x = 0 := by
    rw [G.degree_def, (G.eDegree_eq_zero_iff x).mpr h, ENat.toNat_zero]
  have hmult := maxMultiplicityAt_eq_zero_of_incidenceSet_eq_empty h
  ext c; simp only [mem_safeColors_iff, hdeg, hmult, add_zero, Finset.notMem_empty, iff_false]
  intro ⟨h1, _, hc0, _⟩; omega

/-- **Pigeonhole lower bound on safe colours**:
`min k (G.degree z + maxMultiplicityAt G z) ≤ (safeColors G k ϕ z).card + coloredDegree G ϕ z`. -/
theorem min_le_card_safeColors_add_coloredDegree [Finite E(G)] (k : ℕ) (ϕ : E(G) → Option ℕ+)
    (z : α) : min k (G.degree z + maxMultiplicityAt G z) ≤
      (safeColors G k ϕ z).card + coloredDegree G ϕ z := by
  classical
  have hFin := Fintype.ofFinite E(G)
  let M := min k (G.degree z + maxMultiplicityAt G z)
  let S : Finset E(G) := Finset.univ.filter fun e : E(G) ↦ (ϕ e).isSome ∧ G.Inc e.1 z
  have hScard : S.card = coloredDegree G ϕ z := by
    rw [coloredDegree_def, ← Set.ncard_coe_finset]; congr 1; ext e; simp [S]
  let img : Finset ℕ := S.biUnion fun e ↦ match ϕ e with | none => ∅ | some a => {(a : ℕ)}
  have himg_le : img.card ≤ S.card := Finset.card_biUnion_le.trans <| by
    have hsum : ∑ e ∈ S, (match ϕ e with | none => (∅ : Finset ℕ) | some a => {(a : ℕ)}).card ≤
        ∑ _e ∈ S, 1 := Finset.sum_le_sum fun e _ ↦ by cases ϕ e <;> simp
    simpa using hsum
  have hsub : Finset.Icc 1 M ⊆ safeColors G k ϕ z ∪ img := fun c hc ↦ by
    rw [Finset.mem_Icc] at hc
    by_cases hs : c ∈ safeColors G k ϕ z; · exact Finset.mem_union_left _ hs
    refine Finset.mem_union_right _ ?_; rw [mem_safeColors_iff] at hs; push Not at hs
    obtain ⟨e, a, hinc, hcol, rfl⟩ :=
      hs hc.1 (hc.2.trans (min_le_left _ _)) (hc.2.trans (min_le_right _ _))
    exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr
      ⟨Finset.mem_univ e, ⟨by simp [hcol], hinc⟩⟩, by rw [hcol]; simp⟩
  calc M = (Finset.Icc 1 M).card := by rw [Nat.card_Icc]; omega
    _ ≤ (safeColors G k ϕ z ∪ img).card := Finset.card_le_card hsub
    _ ≤ (safeColors G k ϕ z).card + img.card := Finset.card_union_le _ _
    _ ≤ (safeColors G k ϕ z).card + coloredDegree G ϕ z :=
      hScard ▸ Nat.add_le_add_left himg_le _

/-- If `G.degree z ≤ k` and an uncoloured edge `e` is incident to `z`, then
`(safeColors G k ϕ z).Nonempty`. -/
theorem safeColors_nonempty_of_none [Finite E(G)] {k : ℕ} {ϕ : E(G) → Option ℕ+} {e : E(G)}
    {z : α} (hdeg : G.degree z ≤ k) (hinc : G.Inc e.1 z) (hnone : ϕ e = none) :
    (safeColors G k ϕ z).Nonempty := by
  have := coloredDegree_add_one_le_degree_of_none hinc hnone
  have := min_le_card_safeColors_add_coloredDegree k ϕ z
  exact Finset.card_pos.mp (by omega)

private noncomputable def incidentVertexFinset (G : Graph α β) [Finite E(G)] : Finset V(G) := by
  classical
  have hFin := Fintype.ofFinite E(G)
  exact Finset.univ.biUnion fun e : E(G) ↦ let h := G.exists_isLink_of_mem_edgeSet e.2
    {⟨h.choose, h.choose_spec.choose_spec.left_mem⟩,
      ⟨h.choose_spec.choose, h.choose_spec.choose_spec.right_mem⟩}

private theorem card_safeColors_zero_outside [Finite E(G)] {k : ℕ} {ϕ : E(G) → Option ℕ+}
    {x : V(G)} (hx : x ∉ incidentVertexFinset G) : (safeColors G k ϕ x.1).card = 0 := by
  classical
  rw [Finset.card_eq_zero]; apply safeColors_eq_empty_of_incidenceSet_eq_empty
  ext b; simp only [Graph.mem_incidenceSet, mem_empty_iff_false, iff_false]; intro hinc; apply hx
  unfold incidentVertexFinset; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨⟨b, hinc.edge_mem⟩, ?_⟩; rw [Finset.mem_insert, Finset.mem_singleton]
  exact (hinc.eq_or_eq_of_isLink
    (G.exists_isLink_of_mem_edgeSet hinc.edge_mem).choose_spec.choose_spec).imp
    Subtype.ext Subtype.ext

/-- Under `[Finite E(G)]`, `fun x : V(G) ↦ (safeColors G k ϕ x.1).card` is summable. -/
theorem summable_card_safeColors [Finite E(G)] (k : ℕ) (ϕ : E(G) → Option ℕ+) :
    Summable (fun x : V(G) ↦ (safeColors G k ϕ x.1).card) :=
  summable_of_ne_finset_zero fun _ hx ↦ card_safeColors_zero_outside hx

private theorem potential_eq_sum_of_subset [Finite E(G)] (k : ℕ) (ϕ : E(G) → Option ℕ+)
    {s : Finset V(G)} (hs : incidentVertexFinset G ⊆ s) :
    potential G k ϕ = ∑ x ∈ s, (safeColors G k ϕ x.1).card := by
  rw [potential_def]
  exact tsum_eq_sum fun _ hx ↦ card_safeColors_zero_outside fun h ↦ hx (hs h)

/-- If safe-colour counts never increase and strictly decrease at `y ∈ V(G)`, then
`potential G k ϕ' < potential G k ϕ`. -/
theorem potential_lt_of_card_safeColors_lt [Finite E(G)] {k : ℕ} {ϕ ϕ' : E(G) → Option ℕ+}
    (hle : ∀ x ∈ V(G), (safeColors G k ϕ' x).card ≤ (safeColors G k ϕ x).card)
    {y : α} (hy : y ∈ V(G)) (hlt : (safeColors G k ϕ' y).card < (safeColors G k ϕ y).card) :
    potential G k ϕ' < potential G k ϕ := by
  classical
  rw [potential_eq_sum_of_subset k ϕ' (Finset.subset_insert ⟨y, hy⟩ _),
    potential_eq_sum_of_subset k ϕ (Finset.subset_insert ⟨y, hy⟩ _)]
  exact Finset.sum_lt_sum (fun x _ ↦ hle x.1 x.2) ⟨⟨y, hy⟩, Finset.mem_insert_self _ _, hlt⟩

/-- Two-vertex potential difference identity when safe-colour counts agree outside `{y, z}` for
distinct `y, z ∈ V(G)`. -/
theorem potential_add_eq_of_eq_off_pair [Finite E(G)] {k : ℕ} {ϕ ϕ' : E(G) → Option ℕ+}
    {y z : α} (hy : y ∈ V(G)) (hz : z ∈ V(G)) (hyz : y ≠ z)
    (hoff : ∀ w ∈ V(G), w ≠ y → w ≠ z →
      (safeColors G k ϕ' w).card = (safeColors G k ϕ w).card) :
    potential G k ϕ' + (safeColors G k ϕ y).card + (safeColors G k ϕ z).card =
      potential G k ϕ + (safeColors G k ϕ' y).card + (safeColors G k ϕ' z).card := by
  classical
  let vy : V(G) := ⟨y, hy⟩
  let vz : V(G) := ⟨z, hz⟩
  let s := insert vy (insert vz (incidentVertexFinset G))
  have hs : incidentVertexFinset G ⊆ s :=
    (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have hz_mem : vz ∈ s.erase vy := Finset.mem_erase.mpr ⟨fun h ↦ hyz (congrArg Subtype.val h).symm,
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  rw [potential_eq_sum_of_subset k ϕ' hs, potential_eq_sum_of_subset k ϕ hs,
    ← Finset.add_sum_erase s _ (Finset.mem_insert_self _ _),
    ← Finset.add_sum_erase (s.erase vy) _ hz_mem,
    ← Finset.add_sum_erase s (fun x : V(G) ↦ (safeColors G k ϕ x.1).card)
      (Finset.mem_insert_self _ _),
    ← Finset.add_sum_erase (s.erase vy) (fun x : V(G) ↦ (safeColors G k ϕ x.1).card) hz_mem]
  have heq : ∑ x ∈ (s.erase vy).erase vz, (safeColors G k ϕ' x.1).card =
      ∑ x ∈ (s.erase vy).erase vz, (safeColors G k ϕ x.1).card :=
    Finset.sum_congr rfl fun x hx ↦ hoff x.1 x.2
      (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Subtype.ext h))
      (fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h))
  have hvy : vy.1 = y := rfl
  have hvz : vz.1 = z := rfl
  rw [hvy, hvz] at *
  omega

/-- Colouring an uncoloured edge `e` with `some c` while preserving `IsProperLocalKColoring G k`
strictly decreases `potential G k`. -/
theorem potential_update_some_lt [Finite E(G)] [DecidableEq E(G)] {k : ℕ}
    {ϕ : E(G) → Option ℕ+} {e : E(G)} {c : ℕ+} (hnone : ϕ e = none)
    (h' : IsProperLocalKColoring G k (Function.update ϕ e (some c))) :
    potential G k (Function.update ϕ e (some c)) < potential G k ϕ := by
  let ϕ' := Function.update ϕ e (some c)
  have hsub : ∀ v : α, safeColors G k ϕ' v ⊆ safeColors G k ϕ v := fun v n hn ↦ by
    obtain ⟨h1, hk, hloc, hmiss⟩ := mem_safeColors_iff.mp hn
    exact mem_safeColors_iff.mpr ⟨h1, hk, hloc, fun f a hf hfa ↦ hmiss hf
      (by simpa [ϕ', show f ≠ e from fun h ↦ by simp [h, hnone] at hfa] using hfa)⟩
  have hce : ϕ' e = some c := Function.update_self e (some c) ϕ
  obtain ⟨x, hinc, hloc⟩ := h'.isLocal hce
  have hc_in : (c : ℕ) ∈ safeColors G k ϕ x := coe_mem_safeColors_iff.mpr
    ⟨h'.le_of_eq_some hce, hloc, fun f hf hfc ↦
      have hfe : f ≠ e := fun h ↦ by simp [h, hnone] at hfc
      hfe (h'.proper hf hinc (by simpa [ϕ', hfe] using hfc) hce)⟩
  exact potential_lt_of_card_safeColors_lt (fun v _ ↦ Finset.card_le_card (hsub v))
    hinc.vertex_mem (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub x, fun heq ↦ (coe_mem_safeColors_iff.mp (heq ▸ hc_in)).2.2 hinc hce⟩))

end SafeColorsAndPotential

end Papers.arxiv_2306_04173
