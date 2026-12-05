module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teresa I. Hoekstra-Mendoza, Miguel E.
   Licona-Velázquez, Rocío Rojas-Monroy, "The kernel-subdivision number of a digraph",
   arXiv:2312.16651 (v1), https://arxiv.org/abs/2312.16651. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_16651.CycleBounds
public import Papers.arxiv_2312_16651.HColored

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# Kernels by Monochromatic Paths for Directed Cycles and Coloring Predicates

This module formalizes the coloring predicates and the directed-cycle $Kmp$ characterization from
Section 3 (lines 1194–1218) of `arXiv:2312.16651v1` (*The kernel-subdivision number of a
digraph*, by Teresa I. Hoekstra-Mendoza, Miguel E. Licona-Velázquez, and Rocío Rojas-Monroy), proved
under standard Lean axioms:

1. **Coloring predicates and induced colored subdigraphs** (`HColoredDigraph.induce`,
   `IsHeterochromatic`, `IsProperlyColored`, `IsProperlyColoredOn`,
   `hReach_monochromatic_congr`, `isHKernel_monochromatic_congr`): heterochromaticity (all arcs
   have pairwise distinct colors), proper arc colorings (consecutive arcs have distinct colors),
   cycle-restricted proper colorings, and isomorphism invariance of monochromatic $H$-kernels.
2. **Directed cycles** (`hasHKernel_monochromatic_directedCycle_iff`,
   `hasHKernel_monochromatic_directedCycle_of_not_isProperlyColored`,
   `exists_counterexample_literal_thm_cn`): a colored directed cycle $C_n$ admits a kernel by
   monochromatic paths ($Kmp$) if and only if $n$ is even or $C_n$ is not properly colored; a
   properly colored non-heterochromatic $C_5$ refutes the literal non-heterochromatic claim.

## Source correspondence

- Section 3, introductory definitions (line 1195): `IsHeterochromatic`, `IsProperlyColored`,
  `IsProperlyColoredOn`, `HColoredDigraph.induce`.
- Section 3, Theorem `cn` (lines 1197–1218): `hasHKernel_monochromatic_directedCycle_iff`,
  `hasHKernel_monochromatic_directedCycle_of_not_isProperlyColored`,
  `exists_counterexample_literal_thm_cn`.

## Formalization notes

1. Theorem `cn` (lines 1197–1199): non-heterochromaticity is insufficient; the sharp condition is
   `Even n ∨ ¬ IsProperlyColored Dc`, witnessed on $C_5$ with arc colors `(0, 1, 0, 1, 2)`.
-/

public section

namespace Papers.arxiv_2312_16651

open Finset Function Relation

/-! ### Section 1: Induced Colored Digraphs and Coloring Predicates -/

section ColoringDefinitions
variable {V C : Type*}

/-- The induced $H$-colored subdigraph of `Dc` on a vertex subset `S : Set V`. -/
def HColoredDigraph.induce (Dc : HColoredDigraph V C) (S : Set V) : HColoredDigraph S C where
  digraph := Dc.digraph.induce S
  color u v := Dc.color u.1 v.1

/-- Definitional unfolding of `HColoredDigraph.induce`. -/
theorem HColoredDigraph.induce_def (Dc : HColoredDigraph V C) (S : Set V) :
    Dc.induce S = ⟨Dc.digraph.induce S, fun u v ↦ Dc.color u.1 v.1⟩ := by rfl

/-- Underlying digraph of `Dc.induce S`. -/
@[simp]
theorem HColoredDigraph.induce_digraph (Dc : HColoredDigraph V C) (S : Set V) :
    (Dc.induce S).digraph = Dc.digraph.induce S := by rfl

/-- Arc coloring of `Dc.induce S`. -/
@[simp]
theorem HColoredDigraph.induce_color (Dc : HColoredDigraph V C) (S : Set V) (u v : S) :
    (Dc.induce S).color u v = Dc.color u.1 v.1 := by rfl

/-- An $H$-colored digraph `Dc` is **heterochromatic** if no two distinct arcs share a color. -/
def IsHeterochromatic (Dc : HColoredDigraph V C) : Prop :=
  ∀ u₁ v₁ u₂ v₂ : V, Dc.digraph.Adj u₁ v₁ → Dc.digraph.Adj u₂ v₂ →
    Dc.color u₁ v₁ = Dc.color u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂

/-- Definitional unfolding of `IsHeterochromatic`. -/
theorem isHeterochromatic_def (Dc : HColoredDigraph V C) :
    IsHeterochromatic Dc =
      (∀ u₁ v₁ u₂ v₂ : V, Dc.digraph.Adj u₁ v₁ → Dc.digraph.Adj u₂ v₂ →
        Dc.color u₁ v₁ = Dc.color u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂) := by rfl

/-- Characterization of `IsHeterochromatic`. -/
@[simp, grind =]
theorem isHeterochromatic_iff {Dc : HColoredDigraph V C} :
    IsHeterochromatic Dc ↔
      ∀ u₁ v₁ u₂ v₂ : V, Dc.digraph.Adj u₁ v₁ → Dc.digraph.Adj u₂ v₂ →
        Dc.color u₁ v₁ = Dc.color u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂ := by rfl

/-- An $H$-colored digraph `Dc` is **properly colored** if no two consecutive arcs `(u, v)` and
`(v, w)` receive the same color. -/
def IsProperlyColored (Dc : HColoredDigraph V C) : Prop :=
  ∀ u v w : V, Dc.digraph.Adj u v → Dc.digraph.Adj v w → Dc.color u v ≠ Dc.color v w

/-- Definitional unfolding of `IsProperlyColored`. -/
theorem isProperlyColored_def (Dc : HColoredDigraph V C) :
    IsProperlyColored Dc =
      (∀ u v w : V, Dc.digraph.Adj u v → Dc.digraph.Adj v w → Dc.color u v ≠ Dc.color v w) := by
  rfl

/-- Characterization of `IsProperlyColored`. -/
@[simp, grind =]
theorem isProperlyColored_iff {Dc : HColoredDigraph V C} :
    IsProperlyColored Dc ↔
      ∀ u v w : V, Dc.digraph.Adj u v → Dc.digraph.Adj v w → Dc.color u v ≠ Dc.color v w := by
  rfl

/-- Any properly colored digraph is loopless, as a loop `(v, v)` yields two consecutive arcs of
the same color. -/
theorem IsProperlyColored.isLoopless {Dc : HColoredDigraph V C} (h : IsProperlyColored Dc) :
    Dc.digraph.IsLoopless :=
  fun v hv ↦ (isProperlyColored_iff.mp h) v v v hv hv rfl

/-- Every loopless heterochromatic digraph is properly colored. -/
theorem IsHeterochromatic.isProperlyColored {Dc : HColoredDigraph V C}
    (hhet : IsHeterochromatic Dc) (hloop : Dc.digraph.IsLoopless) :
    IsProperlyColored Dc := by
  refine isProperlyColored_iff.mpr fun u v w huv hvw heq ↦ ?_
  obtain ⟨huv_eq, _⟩ := (isHeterochromatic_iff.mp hhet) u v v w huv hvw heq
  exact hloop u (huv_eq ▸ huv)

/-- A vertex list `Cyc` is **properly colored along the cycle** in `Dc` if no two consecutive
cyclic arcs along `Cyc` share a color. -/
def IsProperlyColoredOn (Dc : HColoredDigraph V C) (Cyc : List V) : Prop :=
  ∀ (i : ℕ) (hi : i < Cyc.length),
    Dc.color (Cyc[i]'hi) (Cyc[(i + 1) % Cyc.length]'(Nat.mod_lt _ (by omega))) ≠
      Dc.color (Cyc[(i + 1) % Cyc.length]'(Nat.mod_lt _ (by omega)))
        (Cyc[(i + 2) % Cyc.length]'(Nat.mod_lt _ (by omega)))

/-- Definitional unfolding of `IsProperlyColoredOn`. -/
theorem isProperlyColoredOn_def (Dc : HColoredDigraph V C) (Cyc : List V) :
    IsProperlyColoredOn Dc Cyc =
      (∀ (i : ℕ) (hi : i < Cyc.length),
        Dc.color (Cyc[i]'hi) (Cyc[(i + 1) % Cyc.length]'(Nat.mod_lt _ (by omega))) ≠
          Dc.color (Cyc[(i + 1) % Cyc.length]'(Nat.mod_lt _ (by omega)))
            (Cyc[(i + 2) % Cyc.length]'(Nat.mod_lt _ (by omega)))) := by rfl

/-- Characterization of `IsProperlyColoredOn`. -/
@[simp, grind =]
theorem isProperlyColoredOn_iff {Dc : HColoredDigraph V C} {Cyc : List V} :
    IsProperlyColoredOn Dc Cyc ↔
      ∀ (i : ℕ) (hi : i < Cyc.length),
        Dc.color (Cyc[i]'hi) (Cyc[(i + 1) % Cyc.length]'(Nat.mod_lt _ (by omega))) ≠
          Dc.color (Cyc[(i + 1) % Cyc.length]'(Nat.mod_lt _ (by omega)))
            (Cyc[(i + 2) % Cyc.length]'(Nat.mod_lt _ (by omega))) := by rfl

/-- Cyclic rotation preserves `IsProperlyColoredOn`. -/
theorem IsProperlyColoredOn.of_isRotated {Dc : HColoredDigraph V C} {L₁ L₂ : List V}
    (hrot : L₁ ~r L₂) (h : IsProperlyColoredOn Dc L₁) : IsProperlyColoredOn Dc L₂ := by
  obtain ⟨r, _, rfl⟩ := List.isRotated_iff_mod.mp hrot
  refine isProperlyColoredOn_iff.mpr fun i hi ↦ ?_
  have hlen : (L₁.rotate r).length = L₁.length := List.length_rotate L₁ r
  have hpos : 0 < L₁.length := by omega
  have h0 : (i + r) % L₁.length < L₁.length := Nat.mod_lt _ hpos
  have he1 : ((i + 1) % (L₁.rotate r).length + r) % L₁.length =
      ((i + r) % L₁.length + 1) % L₁.length := by
    simp only [hlen, Nat.mod_add_mod]; congr 1; omega
  have he2 : ((i + 2) % (L₁.rotate r).length + r) % L₁.length =
      ((i + r) % L₁.length + 2) % L₁.length := by
    simp only [hlen, Nat.mod_add_mod]; congr 1; omega
  have ha := (isProperlyColoredOn_iff.mp h) ((i + r) % L₁.length) h0
  simpa only [List.getElem_rotate, he1, he2] using ha

/-- A chordless directed cycle `L` in `Dc.digraph` has a properly colored induced subdigraph
if and only if `IsProperlyColoredOn Dc L` holds. -/
theorem isProperlyColored_induce_iff_isProperlyColoredOn {Dc : HColoredDigraph V C} {L : List V}
    (hL : IsChordlessDirectedCycle Dc.digraph L) :
    IsProperlyColored (Dc.induce {v : V | v ∈ L}) ↔ IsProperlyColoredOn Dc L := by
  obtain ⟨hdc, hchord⟩ := isChordlessDirectedCycle_iff.mp hL
  have hcycadj : ∀ ⦃u v : V⦄, (u, v) ∈ cycleArcSet L → Dc.digraph.Adj u v := by
    intro u v hmem
    obtain ⟨j, hj, hu, hv⟩ := mem_cycleArcSet_iff_getElem.mp hmem
    by_cases hj1 : j + 1 < L.length
    · have hmod : (j + 1) % L.length = j + 1 := Nat.mod_eq_of_lt hj1
      have hadj := List.isChain_iff_getElem.mp hdc.isChain j hj1
      simpa only [← hu, ← hv, hmod] using hadj
    · have hgl : L.getLast hdc.ne_nil = L[j] := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      have h0 : (j + 1) % L.length = 0 := by
        rw [show j + 1 = L.length by omega, Nat.mod_self]
      simpa [← hu, ← hv, h0, hgl, List.head_eq_getElem_zero] using hdc.adj_getLast_head
  constructor
  · intro hprop
    refine isProperlyColoredOn_iff.mpr fun i hi ↦ ?_
    have hpos : 0 < L.length := by omega
    let u : ↥{v : V | v ∈ L} := ⟨L[i]'hi, List.getElem_mem hi⟩
    let v : ↥{v : V | v ∈ L} :=
      ⟨L[(i + 1) % L.length]'(Nat.mod_lt _ hpos), List.getElem_mem _⟩
    let w : ↥{v : V | v ∈ L} :=
      ⟨L[(i + 2) % L.length]'(Nat.mod_lt _ hpos), List.getElem_mem _⟩
    have huv : (Dc.induce {v : V | v ∈ L}).digraph.Adj u v := by
      rw [HColoredDigraph.induce_digraph, Digraph.induce_adj]
      exact hcycadj (mem_cycleArcSet_iff_getElem.mpr ⟨i, hi, rfl, rfl⟩)
    have hvw : (Dc.induce {v : V | v ∈ L}).digraph.Adj v w := by
      rw [HColoredDigraph.induce_digraph, Digraph.induce_adj]
      have h1 : (i + 1) % L.length < L.length := Nat.mod_lt _ hpos
      have h2 : ((i + 1) % L.length + 1) % L.length = (i + 2) % L.length := by
        rw [Nat.mod_add_mod, Nat.add_assoc]
      exact hcycadj (mem_cycleArcSet_iff_getElem.mpr
        ⟨(i + 1) % L.length, h1, rfl, by dsimp [w]; simp only [h2]⟩)
    exact (isProperlyColored_iff.mp hprop) u v w huv hvw
  · intro hon
    refine isProperlyColored_iff.mpr fun u v w huv hvw ↦ ?_
    rw [HColoredDigraph.induce_digraph, Digraph.induce_adj] at huv hvw
    obtain ⟨i, hi, hu_eq, hv_eq⟩ := mem_cycleArcSet_iff_getElem.mp (hchord u.2 v.2 huv)
    obtain ⟨j, hj, hjv, hw_eq⟩ := mem_cycleArcSet_iff_getElem.mp (hchord v.2 w.2 hvw)
    have hij : j = (i + 1) % L.length :=
      (List.Nodup.getElem_inj_iff hdc.nodup).mp (hjv.trans hv_eq.symm)
    subst hij
    have h2 : ((i + 1) % L.length + 1) % L.length = (i + 2) % L.length := by
      rw [Nat.mod_add_mod, Nat.add_assoc]
    have hcon := (isProperlyColoredOn_iff.mp hon) i hi
    simpa only [HColoredDigraph.induce_color, ← hu_eq, ← hv_eq, ← hw_eq, h2] using hcon

/-- In any properly colored digraph `Dc`, monochromatic reachability coincides with single-arc
adjacency. -/
theorem hReach_monochromatic_iff_adj_of_isProperlyColored {Dc : HColoredDigraph V C}
    (hprop : IsProperlyColored Dc) (u v : V) :
    HReach (monochromaticColorDigraph C) Dc u v ↔ Dc.digraph.Adj u v := by
  refine ⟨fun hreach ↦ ?_, HReach.of_adj _⟩
  obtain ⟨W, hw⟩ := hReach_iff.mp hreach
  obtain ⟨hwk, hhead, hlast⟩ := isHWalkFromTo_iff.mp hw
  obtain ⟨hlen, hch, hcol⟩ := isHWalk_iff.mp hwk
  rcases W with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp only [Option.some.injEq, List.head?_cons, List.getLast?_cons_cons,
      List.getLast?_singleton] at hhead hlast
    subst hhead hlast
    exact (List.isChain_cons_cons.mp hch).1
  · have hxy : Dc.digraph.Adj x y := (List.isChain_cons_cons.mp hch).1
    have hyz : Dc.digraph.Adj y z := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).1
    have hceq : Dc.color x y = Dc.color y z :=
      (isHColorChain_cons_cons_cons _ Dc.color x y z rest |>.mp hcol).1
    exact ((isProperlyColored_iff.mp hprop) x y z hxy hyz hceq).elim

/-- In any properly colored digraph, existence of a $Kmp$ coincides with existence of an ordinary
kernel. -/
theorem hasHKernel_monochromatic_iff_hasKernel_of_isProperlyColored
    {Dc : HColoredDigraph V C} (hprop : IsProperlyColored Dc) :
    HasHKernel (monochromaticColorDigraph C) Dc ↔ HasKernel Dc.digraph := by
  have hloop := hprop.isLoopless
  simp only [hasHKernel_iff, hasKernel_iff]
  refine exists_congr fun K ↦ ?_
  simp only [isHKernel_iff, isHIndependent_iff, isHAbsorbent_iff,
    hReach_monochromatic_iff_adj_of_isProperlyColored hprop,
    Digraph.isKernelSet_iff_sdiff, Digraph.isIndepSet_iff]
  exact and_congr
    ⟨fun h _ hu _ hv hadj ↦ h hu hv (hloop.ne_of_adj hadj) hadj,
     fun h _ _ hu hv _ hadj ↦ h hu hv hadj⟩ .rfl

/-- Monochromatic reachability is invariant under color-preserving digraph isomorphisms. -/
theorem hReach_monochromatic_congr {W : Type*}
    {D₁ : HColoredDigraph V C} {D₂ : HColoredDigraph W C}
    (e : D₁.digraph.Iso D₂.digraph)
    (hcol : ∀ u v : V, D₁.digraph.Adj u v → D₂.color (e u) (e v) = D₁.color u v)
    {u v : V} :
    HReach (monochromaticColorDigraph C) D₂ (e u) (e v) ↔
      HReach (monochromaticColorDigraph C) D₁ u v := by
  simp only [hReach_monochromatic_iff]
  constructor
  · rintro ⟨c, htr⟩
    refine ⟨c, ?_⟩
    have hmap : ∀ {x y : W},
        TransGen (fun p q ↦ D₂.digraph.Adj p q ∧ D₂.color p q = c) x y →
        TransGen (fun p q ↦ D₁.digraph.Adj p q ∧ D₁.color p q = c) (e.symm x) (e.symm y) := by
      intro x y h
      induction h with
      | @single y hxy =>
        have hadj : D₁.digraph.Adj (e.symm x) (e.symm y) := by
          simpa using e.symm.map_rel_iff.mpr hxy.1
        have hc0 := hcol (e.symm x) (e.symm y) hadj
        rw [e.apply_symm_apply, e.apply_symm_apply] at hc0
        exact .single ⟨hadj, hc0.symm.trans hxy.2⟩
      | @tail y z _ hyz ih =>
        have hadj : D₁.digraph.Adj (e.symm y) (e.symm z) := by
          simpa using e.symm.map_rel_iff.mpr hyz.1
        have hc0 := hcol (e.symm y) (e.symm z) hadj
        rw [e.apply_symm_apply, e.apply_symm_apply] at hc0
        exact ih.tail ⟨hadj, hc0.symm.trans hyz.2⟩
    simpa [e.symm_apply_apply] using hmap htr
  · rintro ⟨c, htr⟩
    refine ⟨c, ?_⟩
    induction htr with
    | @single y hxy =>
      exact .single ⟨e.map_rel_iff.mpr hxy.1, (hcol _ _ hxy.1).trans hxy.2⟩
    | @tail y z _ hyz ih =>
      exact ih.tail ⟨e.map_rel_iff.mpr hyz.1, (hcol _ _ hyz.1).trans hyz.2⟩

/-- Kernels by monochromatic paths are preserved under color-preserving digraph isomorphisms. -/
theorem isHKernel_monochromatic_congr {W : Type*}
    {D₁ : HColoredDigraph V C} {D₂ : HColoredDigraph W C}
    (e : D₁.digraph.Iso D₂.digraph)
    (hcol : ∀ u v : V, D₁.digraph.Adj u v → D₂.color (e u) (e v) = D₁.color u v)
    {K : Set V} :
    IsHKernel (monochromaticColorDigraph C) D₂ (e '' K) ↔
      IsHKernel (monochromaticColorDigraph C) D₁ K := by
  simp only [isHKernel_iff, isHIndependent_iff, isHAbsorbent_iff]
  constructor
  · rintro ⟨hind, habs⟩
    refine ⟨fun u v hu hv hne hr ↦ hind ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ (e.injective.ne hne)
      ((hReach_monochromatic_congr e hcol).mpr hr), fun u hu ↦ ?_⟩
    have hu' : e u ∉ e '' K := by rintro ⟨x, hx, hxe⟩; exact hu (e.injective hxe ▸ hx)
    obtain ⟨w, ⟨v, hv, rfl⟩, hr⟩ := habs hu'
    exact ⟨v, hv, (hReach_monochromatic_congr e hcol).mp hr⟩
  · rintro ⟨hind, habs⟩
    refine ⟨?_, ?_⟩
    · rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ hne hr
      exact hind hu hv (fun h ↦ hne (congrArg e h)) ((hReach_monochromatic_congr e hcol).mp hr)
    · intro w hw
      have hw' : e.symm w ∉ K := fun h ↦ hw ⟨e.symm w, h, e.apply_symm_apply w⟩
      obtain ⟨v, hv, hr⟩ := habs hw'
      refine ⟨e v, ⟨v, hv, rfl⟩, ?_⟩
      simpa [e.apply_symm_apply] using (hReach_monochromatic_congr e hcol).mpr hr

end ColoringDefinitions

/-! ### Section 2: Monochromatic Kernels in Directed Cycles -/

section MonochromaticDirectedCycles

private lemma directedCycle_induce_compl_isAcyclic {n : ℕ} (hn : 0 < n) (v₀ : Fin n) :
    ((Digraph.directedCycle n).induce ({v₀}ᶜ : Set (Fin n))).IsAcyclic := by
  let nxt : Fin n → Fin n := fun i ↦ ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩
  let base : Fin n := nxt v₀
  let idx : Fin n → ℕ := fun i ↦ (i.val + (n - base.val)) % n
  have hlt : ∀ u v : ↥({v₀}ᶜ : Set (Fin n)),
      ((Digraph.directedCycle n).induce ({v₀}ᶜ : Set (Fin n))).Adj u v → idx u.1 < idx v.1 := by
    intro u v hadj
    rw [Digraph.induce_adj, Digraph.directedCycle_adj] at hadj
    have hv : v.1 = nxt u.1 := Fin.ext hadj.symm
    have huv0 : u.1 ≠ v₀ := u.2
    have hv_ne_base : v.1 ≠ base := by
      intro hvb
      have hnxt : nxt u.1 = nxt v₀ := hv.symm.trans hvb
      have hval : (u.1.val + 1) % n = (v₀.val + 1) % n := congrArg Fin.val hnxt
      apply huv0
      apply Fin.ext
      rcases eq_or_lt_of_le (show u.1.val + 1 ≤ n from u.1.isLt) with hu1 | hu1 <;>
        rcases eq_or_lt_of_le (show v₀.val + 1 ≤ n from v₀.isLt) with hv1 | hv1
      · omega
      · rw [hu1, Nat.mod_self, Nat.mod_eq_of_lt hv1] at hval; omega
      · rw [hv1, Nat.mod_self, Nat.mod_eq_of_lt hu1] at hval; omega
      · rw [Nat.mod_eq_of_lt hu1, Nat.mod_eq_of_lt hv1] at hval; omega
    have hidx_v : idx v.1 = (idx u.1 + 1) % n := by
      dsimp [idx]
      rw [hv]
      dsimp [nxt]
      rw [Nat.mod_add_mod]
      symm
      rw [Nat.mod_add_mod]
      congr 1
      omega
    have hidx_lt : idx u.1 < n := Nat.mod_lt _ hn
    have hidx_v_ne : idx v.1 ≠ 0 := by
      intro hz
      apply hv_ne_base
      apply Fin.ext
      dsimp [idx] at hz
      have hbase_lt : base.val < n := base.isLt
      have hv_lt : v.1.val < n := v.1.isLt
      by_cases hlt_vb : v.1.val < base.val
      · rw [Nat.mod_eq_of_lt (by omega)] at hz; omega
      · have hsplit : v.1.val + (n - base.val) = (v.1.val - base.val) + n := by omega
        rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hz
        omega
    rw [hidx_v] at hidx_v_ne ⊢
    by_cases hwrap : idx u.1 + 1 = n
    · rw [hwrap, Nat.mod_self] at hidx_v_ne
      exact (hidx_v_ne rfl).elim
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  intro x hxx
  have htr : ∀ {a b : ↥({v₀}ᶜ : Set (Fin n))},
      TransGen ((Digraph.directedCycle n).induce ({v₀}ᶜ : Set (Fin n))).Adj a b →
      idx a.1 < idx b.1 := by
    intro a b h
    induction h with
    | single hadj => exact hlt _ _ hadj
    | tail _ hadj ih => exact ih.trans (hlt _ _ hadj)
  exact lt_irrefl _ (htr hxx)

/-- **Sharp characterization of $Kmp$ on directed cycles**: for any coloring of
`Digraph.directedCycle n`, a kernel by monochromatic paths exists if and only if either `n` is
even or the coloring is not proper (some two consecutive cycle arcs share a color). -/
theorem hasHKernel_monochromatic_directedCycle_iff {C : Type*} {n : ℕ}
    (Dc : HColoredDigraph (Fin n) C) (hD : Dc.digraph = Digraph.directedCycle n) :
    HasHKernel (monochromaticColorDigraph C) Dc ↔ Even n ∨ ¬ IsProperlyColored Dc := by
  rcases Dc with ⟨D, col⟩
  dsimp at hD
  subst hD
  set Dc : HColoredDigraph (Fin n) C := ⟨Digraph.directedCycle n, col⟩
  by_cases hprop : IsProperlyColored Dc
  · simp only [hprop, not_true_eq_false, or_false]
    exact (hasHKernel_monochromatic_iff_hasKernel_of_isProperlyColored hprop).trans
      (hasKernel_directedCycle_iff n)
  · simp only [hprop, not_false_eq_true, or_true, iff_true]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · exact hasHKernel_iff.mpr ⟨∅, isHKernel_iff.mpr
        ⟨isHIndependent_iff.mpr fun u ↦ Fin.elim0 u,
         isHAbsorbent_iff.mpr fun u ↦ Fin.elim0 u⟩⟩
    · let nxt (i : Fin n) : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ hn0⟩
      let prv (i : Fin n) : Fin n := ⟨(i.val + (n - 1)) % n, Nat.mod_lt _ hn0⟩
      have hpn : ∀ i : Fin n, prv (nxt i) = i := fun i ↦ Fin.ext (by
        dsimp [prv, nxt]
        rw [Nat.mod_add_mod, show i.val + 1 + (n - 1) = i.val + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
      have hnp : ∀ i : Fin n, nxt (prv i) = i := fun i ↦ Fin.ext (by
        dsimp [prv, nxt]
        rw [Nat.mod_add_mod, show i.val + (n - 1) + 1 = i.val + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
      have hadj_nxt : ∀ i : Fin n, Dc.digraph.Adj i (nxt i) :=
        fun i ↦ (Digraph.directedCycle_adj i (nxt i)).mpr rfl
      have hnxt_eq : ∀ i j : Fin n, Dc.digraph.Adj i j → j = nxt i :=
        fun i j hadj ↦ Fin.ext ((Digraph.directedCycle_adj i j).mp hadj).symm
      have hprv_eq : ∀ i j : Fin n, Dc.digraph.Adj i j → i = prv j := fun i j hadj ↦ by
        rw [hnxt_eq i j hadj, hpn i]
      let f : Fin n → C := fun i ↦ col i (nxt i)
      by_cases hconst : ∃ c₀ : C, ∀ i : Fin n, f i = c₀
      · obtain ⟨c₀, hc₀⟩ := hconst
        let z₀ : Fin n := ⟨0, hn0⟩
        refine hasHKernel_iff.mpr ⟨{z₀}, isHKernel_iff.mpr
          ⟨isHIndependent_iff.mpr fun u v hu hv hne _ ↦ hne (hu.trans hv.symm),
           isHAbsorbent_iff.mpr fun u hu ↦ ?_⟩⟩
        have hstep : ∀ d : ℕ, 1 ≤ d →
            ∀ x : Fin n, HReach (monochromaticColorDigraph C) Dc x ((nxt^[d]) x) := by
          intro d hd x
          refine hReach_monochromatic_iff.mpr ⟨c₀, ?_⟩
          induction d generalizing x with
          | zero => omega
          | succ d ih =>
            rcases Nat.eq_zero_or_pos d with rfl | hd0
            · exact .single ⟨hadj_nxt x, hc₀ x⟩
            · exact .head ⟨hadj_nxt x, hc₀ x⟩ (ih hd0 (nxt x))
        have hpow : ∀ k : ℕ, ∀ x : Fin n,
            (nxt^[k]) x = ⟨(x.val + k) % n, Nat.mod_lt _ hn0⟩ := by
          intro k x
          induction k generalizing x with
          | zero => exact Fin.ext (by simp [Nat.mod_eq_of_lt x.isLt])
          | succ k ih =>
            rw [Function.iterate_succ_apply', ih x]
            exact Fin.ext (by dsimp [nxt]; rw [Nat.mod_add_mod]; congr 1)
        have hne_z₀ : u ≠ z₀ := hu
        have hu_val : 0 < u.val := Nat.pos_of_ne_zero fun hz ↦ hne_z₀ (Fin.ext hz)
        let d : ℕ := n - u.val
        have hd_pos : 1 ≤ d := by omega
        have htarget : (nxt^[d]) u = z₀ := by
          rw [hpow d u]
          exact Fin.ext (by dsimp [d, z₀]; rw [Nat.add_sub_cancel' (le_of_lt u.isLt), Nat.mod_self])
        exact ⟨z₀, rfl, htarget ▸ hstep d hd_pos u⟩
      · have hex_eq : ∃ x : Fin n, f x = f (nxt x) := by
          rw [isProperlyColored_iff] at hprop
          push Not at hprop
          obtain ⟨u, v, w, huv, hvw, heq⟩ := hprop
          have hv : v = nxt u := hnxt_eq u v huv
          have hw : w = nxt v := hnxt_eq v w hvw
          subst hv hw
          exact ⟨u, heq⟩
        obtain ⟨x, hx⟩ := hex_eq
        have hnot_all : ∃ m : ℕ, f ((prv^[m]) x) ≠ f x := by
          by_contra hall
          push Not at hall
          refine hconst ⟨f x, fun i ↦ ?_⟩
          have hpow_prv : ∀ k : ℕ, (prv^[k]) x =
              ⟨(x.val + k * (n - 1)) % n, Nat.mod_lt _ hn0⟩ := by
            intro k
            induction k with
            | zero => exact Fin.ext (by simp [Nat.mod_eq_of_lt x.isLt])
            | succ k ih =>
              rw [Function.iterate_succ_apply', ih]
              exact Fin.ext (by
                dsimp [prv]
                rw [Nat.mod_add_mod, show x.val + k * (n - 1) + (n - 1) =
                  x.val + (k + 1) * (n - 1) by ring])
          let k : ℕ := x.val + n - i.val
          have hk_eq : (prv^[k]) x = i := by
            rw [hpow_prv k]
            apply Fin.ext
            dsimp
            have hk_mod : (x.val + k * (n - 1)) % n = i.val % n := by
              have hk_pos : 1 ≤ k := by dsimp [k]; omega
              have hk_def : x.val + n = i.val + k := by dsimp [k]; omega
              have hkn : k * (n - 1) + k = k * n := by
                calc k * (n - 1) + k = k * ((n - 1) + 1) := by ring
                  _ = k * n := by rw [Nat.sub_add_cancel hn0]
              have hkn1 : (k - 1) * n + n = k * n := by
                calc (k - 1) * n + n = ((k - 1) + 1) * n := by ring
                  _ = k * n := by rw [Nat.sub_add_cancel hk_pos]
              have h3 : x.val + k * (n - 1) = i.val + (k - 1) * n := by omega
              rw [h3, Nat.add_mul_mod_self_right]
            rw [hk_mod, Nat.mod_eq_of_lt i.isLt]
          rw [← hk_eq]
          exact hall k
        classical
        let m : ℕ := Nat.find hnot_all
        have hm_spec : f ((prv^[m]) x) ≠ f x := Nat.find_spec hnot_all
        have hm_pos : 0 < m := by
          rcases Nat.eq_zero_or_pos m with hm0 | hmpos
          · exfalso; apply hm_spec; simp [hm0]
          · exact hmpos
        let v₀ : Fin n := (prv^[m - 1]) x
        have hv₀_eq : f v₀ = f x :=
          of_not_not (Nat.find_min hnot_all (Nat.sub_lt hm_pos Nat.one_pos))
        have hprv_v₀ : f (prv v₀) ≠ f v₀ := by
          have h1 : prv v₀ = (prv^[m]) x := by
            dsimp [v₀]
            rw [← Function.iterate_succ_apply' prv (m - 1) x, Nat.succ_eq_add_one,
              Nat.sub_add_cancel hm_pos]
          rw [h1, hv₀_eq]
          exact hm_spec
        have hnxt_v₀ : f v₀ = f (nxt v₀) := by
          rcases Nat.eq_or_lt_of_le hm_pos with hm1 | hm2
          · have hv₀x : v₀ = x := by dsimp [v₀]; rw [← hm1]; rfl
            rw [hv₀x, hx]
          · have h1 : nxt v₀ = (prv^[m - 2]) x := by
              dsimp [v₀]
              have hsub : m - 1 = (m - 2) + 1 := by omega
              rw [hsub, Function.iterate_succ_apply', hnp]
            have h2 : f ((prv^[m - 2]) x) = f x :=
              of_not_not (Nat.find_min hnot_all (by omega))
            rw [hv₀_eq, h1, h2]
        have hn2 : 2 ≤ n := by
          by_contra hlt
          have hn1 : n = 1 := by omega
          subst hn1
          exact hprv_v₀ (congrArg f (Subsingleton.elim _ _))
        have hnxt_ne : nxt v₀ ≠ v₀ := by
          intro h
          have hv1 := congrArg Fin.val h
          dsimp [nxt] at hv1
          rcases eq_or_lt_of_le (show v₀.val + 1 ≤ n from v₀.isLt) with hv' | hv'
          · rw [hv', Nat.mod_self] at hv1; omega
          · rw [Nat.mod_eq_of_lt hv'] at hv1; omega
        have hnxt2_ne : nxt (nxt v₀) ≠ v₀ := by
          intro h
          have h1 : prv (nxt (nxt v₀)) = prv v₀ := congrArg prv h
          rw [hpn] at h1
          exact hprv_v₀ ((congrArg f h1.symm).trans hnxt_v₀.symm)
        let S : Set (Fin n) := {v₀}ᶜ
        let Dc' : HColoredDigraph S C := Dc.induce S
        have hacyc : Dc'.digraph.IsAcyclic := by
          rw [HColoredDigraph.induce_digraph]
          exact directedCycle_induce_compl_isAcyclic hn0 v₀
        obtain ⟨K', hK'⟩ := hasHKernel_iff.mp (HasHKernel.of_isAcyclic_monochromatic hacyc)
        obtain ⟨hK'_ind, hK'_abs⟩ := isHKernel_iff.mp hK'
        let K : Set (Fin n) := Subtype.val '' K'
        have hreach_induce : ∀ {a b : ↥S},
            HReach (monochromaticColorDigraph C) Dc a.1 b.1 ↔
              HReach (monochromaticColorDigraph C) Dc' a b := by
          intro a b
          simp only [hReach_monochromatic_iff]
          refine ⟨fun ⟨c, htr⟩ ↦ ⟨c, ?_⟩, fun ⟨c, htr⟩ ↦ ⟨c, ?_⟩⟩
          · have hlift : ∀ {p q : Fin n},
                TransGen (fun u v ↦ Dc.digraph.Adj u v ∧ Dc.color u v = c) p q →
                ∀ hp : p ∈ S, ∀ hq : q ∈ S,
                TransGen (fun u v ↦ Dc'.digraph.Adj u v ∧ Dc'.color u v = c) ⟨p, hp⟩ ⟨q, hq⟩ := by
              intro p q h
              induction h with
              | @single y hpy =>
                intro hp hy
                exact .single ⟨Digraph.induce_adj.mpr hpy.1, hpy.2⟩
              | @tail y z hpy hyz ih =>
                intro hp hz
                by_cases hy : y ∈ S
                · exact (ih hp hy).tail ⟨Digraph.induce_adj.mpr hyz.1, hyz.2⟩
                · exfalso
                  have hy_eq : y = v₀ := of_not_not hy
                  subst hy_eq
                  obtain ⟨w, _, hwy⟩ := TransGen.tail'_iff.mp hpy
                  have hw_eq : w = prv v₀ := hprv_eq w v₀ hwy.1
                  have hz_eq : z = nxt v₀ := hnxt_eq v₀ z hyz.1
                  have hc1 : f (prv v₀) = c := by
                    dsimp [f]; rw [hnp, ← hw_eq]; exact hwy.2
                  have hc2 : f v₀ = c := by
                    dsimp [f]; rw [← hz_eq]; exact hyz.2
                  exact hprv_v₀ (hc1.trans hc2.symm)
            exact hlift htr a.2 b.2
          · have hdrop : ∀ {p q : ↥S},
                TransGen (fun u v ↦ Dc'.digraph.Adj u v ∧ Dc'.color u v = c) p q →
                TransGen (fun u v ↦ Dc.digraph.Adj u v ∧ Dc.color u v = c) p.1 q.1 := by
              intro p q h
              induction h with
              | @single y hpy => exact .single ⟨Digraph.induce_adj.mp hpy.1, hpy.2⟩
              | @tail y z _ hyz ih => exact ih.tail ⟨Digraph.induce_adj.mp hyz.1, hyz.2⟩
            exact hdrop htr
        refine hasHKernel_iff.mpr ⟨K, isHKernel_iff.mpr
          ⟨isHIndependent_iff.mpr ?_, isHAbsorbent_iff.mpr ?_⟩⟩
        · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hne hr
          exact (isHIndependent_iff.mp hK'_ind) ha hb (fun h ↦ hne (congrArg Subtype.val h))
            (hreach_induce.mp hr)
        · intro u hu
          by_cases huS : u ∈ S
          · have huK' : (⟨u, huS⟩ : ↥S) ∉ K' := fun h ↦ hu ⟨⟨u, huS⟩, h, rfl⟩
            obtain ⟨b, hb, hr⟩ := (isHAbsorbent_iff.mp hK'_abs) huK'
            exact ⟨b.1, ⟨b, hb, rfl⟩, hreach_induce.mpr hr⟩
          · have hu_eq : u = v₀ := of_not_not huS
            subst hu_eq
            let u₁ : ↥S := ⟨nxt v₀, hnxt_ne⟩
            by_cases hu₁K : u₁.1 ∈ K
            · exact ⟨u₁.1, hu₁K, HReach.of_adj _ (hadj_nxt v₀)⟩
            · have hu₁K' : u₁ ∉ K' := fun h ↦ hu₁K ⟨u₁, h, rfl⟩
              obtain ⟨b, hb, hr⟩ := (isHAbsorbent_iff.mp hK'_abs) hu₁K'
              obtain ⟨c, htr⟩ := hReach_monochromatic_iff.mp (hreach_induce.mpr hr)
              have hc : c = f (nxt v₀) := by
                obtain ⟨w, hw, _⟩ := TransGen.head'_iff.mp htr
                have hw_eq : w = nxt (nxt v₀) := hnxt_eq u₁.1 w hw.1
                subst hw_eq
                exact hw.2.symm
              have hstep : Dc.digraph.Adj v₀ u₁.1 ∧ Dc.color v₀ u₁.1 = c :=
                ⟨hadj_nxt v₀, (hnxt_v₀.trans hc.symm)⟩
              exact ⟨b.1, ⟨b, hb, rfl⟩, hReach_monochromatic_iff.mpr ⟨c, .head hstep htr⟩⟩

/-- **Corollary of Theorem `cn`**: every colored directed cycle that is not properly colored
admits a kernel by monochromatic paths ($Kmp$). -/
theorem hasHKernel_monochromatic_directedCycle_of_not_isProperlyColored {C : Type*} {n : ℕ}
    (Dc : HColoredDigraph (Fin n) C) (hD : Dc.digraph = Digraph.directedCycle n)
    (hnot : ¬ IsProperlyColored Dc) :
    HasHKernel (monochromaticColorDigraph C) Dc :=
  (hasHKernel_monochromatic_directedCycle_iff Dc hD).mpr (Or.inr hnot)

/-- **Counterexample to the literal statement of Theorem `cn`**: the directed $5$-cycle $C_5$
with arc colors `(0, 1, 0, 1, 2) : Fin 3` is not heterochromatic, yet is properly colored and of
odd length, and therefore admits no $H$-kernel by monochromatic paths. -/
theorem exists_counterexample_literal_thm_cn :
    ∃ Dc : HColoredDigraph (Fin 5) (Fin 3),
      Dc.digraph = Digraph.directedCycle 5 ∧
      ¬ IsHeterochromatic Dc ∧
      IsProperlyColored Dc ∧
      ¬ HasHKernel (monochromaticColorDigraph (Fin 3)) Dc := by
  let col5 : Fin 5 → Fin 3 := fun i ↦
    match i with
    | 0 => 0
    | 1 => 1
    | 2 => 0
    | 3 => 1
    | 4 => 2
  let Dc : HColoredDigraph (Fin 5) (Fin 3) :=
    { digraph := Digraph.directedCycle 5
      color := fun u _ ↦ col5 u }
  refine ⟨Dc, rfl, ?_, ?_, ?_⟩
  · intro hhet
    have h01 : Dc.digraph.Adj 0 1 := (Digraph.directedCycle_adj 0 1).mpr rfl
    have h23 : Dc.digraph.Adj 2 3 := (Digraph.directedCycle_adj 2 3).mpr rfl
    have h02 := ((isHeterochromatic_iff.mp hhet) 0 1 2 3 h01 h23 rfl).1
    exact absurd h02 (by decide)
  · refine isProperlyColored_iff.mpr fun u v w huv hvw ↦ ?_
    change (Digraph.directedCycle 5).Adj u v at huv
    change (Digraph.directedCycle 5).Adj v w at hvw
    rw [Digraph.directedCycle_adj] at huv hvw
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all [Dc, col5]
  · rw [hasHKernel_monochromatic_directedCycle_iff Dc rfl]
    push Not
    refine ⟨by decide, isProperlyColored_iff.mpr fun u v w huv hvw ↦ ?_⟩
    change (Digraph.directedCycle 5).Adj u v at huv
    change (Digraph.directedCycle 5).Adj v w at hvw
    rw [Digraph.directedCycle_adj] at huv hvw
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all [Dc, col5]

/-- Standing-hypothesis non-vacuity witness for finite loopless non-heterochromatic directed
cycles. -/
theorem nonempty_nonheterochromatic_directedCycle_witness :
    ∃ (n : ℕ) (C : Type) (Dc : HColoredDigraph (Fin n) C),
      Finite C ∧ Nonempty (Fin n) ∧ Finite (Fin n) ∧ Dc.digraph.IsLoopless ∧
      Dc.digraph = Digraph.directedCycle n ∧ ¬ IsHeterochromatic Dc := by
  obtain ⟨Dc, hD, hnot, _, _⟩ := exists_counterexample_literal_thm_cn
  refine ⟨5, Fin 3, Dc, inferInstance, inferInstance, inferInstance, ?_, hD, hnot⟩
  intro v hv
  rw [hD, Digraph.directedCycle_adj] at hv
  revert v hv
  decide

/-- Refutation of the literal statement of Theorem 3.1 (`main.tex:1197–1199`): a finite
loopless non-heterochromatic directed cycle need not admit a kernel by monochromatic paths. -/
theorem not_forall_directedCycle_hasHKernel_of_not_isHeterochromatic :
    ¬ ∀ (n : ℕ) (C : Type) [Finite C] (Dc : HColoredDigraph (Fin n) C),
      Nonempty (Fin n) → Dc.digraph.IsLoopless → Dc.digraph = Digraph.directedCycle n →
      ¬ IsHeterochromatic Dc → HasHKernel (monochromaticColorDigraph C) Dc := by
  intro hall
  obtain ⟨Dc, hD, hnot, _, hno⟩ := exists_counterexample_literal_thm_cn
  have hloop : Dc.digraph.IsLoopless := by
    intro v hv
    rw [hD, Digraph.directedCycle_adj] at hv
    revert v hv
    decide
  exact hno (hall 5 (Fin 3) Dc inferInstance hloop hD hnot)

end MonochromaticDirectedCycles

end Papers.arxiv_2312_16651
