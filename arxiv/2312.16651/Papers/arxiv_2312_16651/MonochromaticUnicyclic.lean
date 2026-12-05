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

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Papers.arxiv_2312_16651.MonochromaticCycles

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# Kernels by Monochromatic Paths for Digraphs with a Unique Directed Cycle

This module formalizes the sharp characterization of kernels by monochromatic paths ($Kmp$) for
finite colored digraphs having a unique directed cycle, together with two
counterexamples to the literal unicyclic claim, from Section 3 (lines 1220–1222) of
`arXiv:2312.16651v1` (*The kernel-subdivision number of a digraph*, by Teresa I.
Hoekstra-Mendoza, Miguel E. Licona-Velázquez, and Rocío Rojas-Monroy), proved under standard Lean
axioms:

1. **Sharp repaired Corollary `uniciclo`** (`hasHKernel_monochromatic_of_unique_directedCycle`,
   `hasHKernel_monochromatic_of_unique_directedCycle_of_outDegree_eq_one`): if a finite colored
   digraph `Dc` has a unique directed cycle `L` up to cyclic rotation, no arc of `Dc` leaves `L`,
   and either `L.length` is even or `L` is not properly colored along the cycle, then `Dc` admits a
   $Kmp$.
2. **Literal-statement counterexamples**
   (`exists_counterexample_literal_uniciclo_outDegree_ne_one`,
   `exists_counterexample_literal_uniciclo_even_nonhetero`): when an arc leaves the unique cycle,
   $Kmp$ can fail even when the cycle has out-degree $\ne 1$, is even, or is non-heterochromatic.

## Source correspondence

- Section 3, Corollary `uniciclo` (lines 1220–1222):
  `hasHKernel_monochromatic_of_unique_directedCycle`,
  `hasHKernel_monochromatic_of_unique_directedCycle_of_outDegree_eq_one`,
  `exists_counterexample_literal_uniciclo_outDegree_ne_one`,
  `exists_counterexample_literal_uniciclo_even_nonhetero`.

## Formalization notes

1. Corollary `uniciclo` (lines 1220–1222): when an arc leaves the unique cycle, $Kmp$ can fail
   even when the cycle has out-degree $\ne 1$, is even, or is non-heterochromatic, witnessed on a
   5-vertex unicyclic digraph (`outDegree 0 = 2`) and a 7-vertex unicyclic digraph (`C_6` with
   repeated color `0` and `(1, 6)`).
-/

public section

namespace Papers.arxiv_2312_16651

open Finset Function Relation

/-! ### Digraphs with a Unique Directed Cycle (`uniciclo`) -/

section UniqueDirectedCycle

private lemma exists_isDirectedCycle_mem_of_transGen_self {V : Type*} {D : Digraph V} {z : V}
    (hzz : TransGen D.Adj z z) : ∃ C : List V, D.IsDirectedCycle C ∧ z ∈ C := by
  let IsCW : List V → Prop := fun P ↦
    ∃ hne : P ≠ [], P.head hne = z ∧ P.IsChain D.Adj ∧ D.Adj (P.getLast hne) z
  have hne_set : {k : ℕ | ∃ P : List V, IsCW P ∧ P.length = k}.Nonempty := by
    have hchain : ∀ {a b : V}, ReflTransGen D.Adj a b →
        ∃ P : List V, ∃ hP : P ≠ [], P.head hP = a ∧ P.getLast hP = b ∧ P.IsChain D.Adj := by
      intro a b hrt
      induction hrt using ReflTransGen.head_induction_on with
      | refl => exact ⟨[b], List.cons_ne_nil _ _, rfl, rfl, List.isChain_singleton b⟩
      | @head x y hxy _ ih =>
        obtain ⟨P, hP, hhd, hgl, hch⟩ := ih
        exact ⟨x :: P, List.cons_ne_nil _ _, rfl, by rw [List.getLast_cons hP, hgl],
          List.isChain_cons.mpr ⟨fun w hw ↦ by
            rw [List.head?_eq_some_head hP] at hw
            exact (Option.some.inj hw ▸ hhd) ▸ hxy, hch⟩⟩
    obtain ⟨w, hzw, hwz⟩ := TransGen.tail'_iff.mp hzz
    obtain ⟨P, hP, hhd, hgl, hch⟩ := hchain hzw
    exact ⟨P.length, P, ⟨hP, hhd, hch, by simpa [hgl] using hwz⟩, rfl⟩
  obtain ⟨C, hCW, hmin_eq⟩ := Nat.sInf_mem hne_set
  have hmin : ∀ P : List V, IsCW P → C.length ≤ P.length :=
    fun P hP ↦ hmin_eq ▸ Nat.sInf_le ⟨P, hP, rfl⟩
  obtain ⟨hne, hhead, hch, hlast⟩ := hCW
  have hshort : ∀ {i j : ℕ} (hi : i < C.length) (hj : j < C.length),
      i < j → C[i] = C[j] → False := fun {i j} hi hj hlt hij ↦ by
    let P : List V := C.take i ++ C.drop j
    have hdrop_ne : C.drop j ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
    have hP_ne : P ≠ [] := List.append_ne_nil_of_right_ne_nil (C.take i) hdrop_ne
    have hdrop_last : (C.drop j).getLast hdrop_ne = C.getLast hne := List.getLast_drop hdrop_ne
    have hP_last : P.getLast hP_ne = C.getLast hne := by
      dsimp [P]; rw [List.getLast_append_of_ne_nil _ hdrop_ne, hdrop_last]
    have hP_head : P.head hP_ne = z := by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · have hhd_congr : ∀ {l₁ l₂ : List V} (h1 : l₁ ≠ []) (h2 : l₂ ≠ []),
            l₁ = l₂ → l₁.head h1 = l₂.head h2 := by
          rintro l₁ l₂ h1 h2 rfl; rfl
        rw [hhd_congr hP_ne hdrop_ne (by simp [P]), List.head_eq_getElem]
        simp only [List.getElem_drop, Nat.add_zero]
        rw [← hij, ← List.head_eq_getElem hne, hhead]
      · have htake_ne : C.take i ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
        dsimp [P]
        rw [List.head_append_of_ne_nil htake_ne, List.head_eq_getElem, List.getElem_take,
          ← List.head_eq_getElem hne, hhead]
    have hP_ch : P.IsChain D.Adj := by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · dsimp [P]; exact hch.drop j
      · dsimp [P]
        rw [List.isChain_append]
        refine ⟨hch.take i, hch.drop j, fun x hx y hy ↦ ?_⟩
        have htake_ne : C.take i ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
        rw [List.getLast?_eq_some_getLast htake_ne, Option.mem_def, Option.some.injEq] at hx
        rw [List.head?_eq_some_head hdrop_ne, Option.mem_def, Option.some.injEq] at hy
        have hx' : x = C[i - 1]'(by omega) := by
          rw [← hx, List.getLast_eq_getElem, List.getElem_take]
          congr 1; simp [Nat.min_eq_left (le_of_lt hi)]
        have hy' : y = C[j]'hj := by
          rw [← hy, List.head_eq_getElem, List.getElem_drop]; simp
        rw [hx', hy', ← hij]
        have := List.isChain_iff_getElem.mp hch (i - 1) (by omega)
        simpa [Nat.sub_add_cancel hi0] using this
    have hP_len : P.length < C.length := by
      simp [P, List.length_take, List.length_drop]; omega
    have hle := hmin P ⟨hP_ne, hP_head, hP_ch, hP_last ▸ hlast⟩
    omega
  have hnd : C.Nodup := List.nodup_iff_injective_getElem.mpr fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦
    Fin.ext (le_antisymm (not_lt.mp fun h ↦ hshort hj hi h hij.symm)
      (not_lt.mp fun h ↦ hshort hi hj h hij))
  exact ⟨C, ⟨hne, hnd, hch, hhead.symm ▸ hlast⟩, hhead ▸ List.head_mem hne⟩

private lemma transGen_adj_of_hReach {V C : Type*} {Dc : HColoredDigraph V C} {u v : V}
    (hr : HReach (monochromaticColorDigraph C) Dc u v) : TransGen Dc.digraph.Adj u v := by
  obtain ⟨c, htr⟩ := hReach_monochromatic_iff.mp hr
  clear hr
  induction htr with
  | single h => exact .single h.1
  | tail _ h ih => exact ih.tail h.1

private lemma isChordlessDirectedCycle_of_unique_directedCycle {V : Type*} {D : Digraph V}
    {L : List V} (hL : D.IsDirectedCycle L)
    (huniq : ∀ L' : List V, D.IsDirectedCycle L' → L' ~r L) :
    IsChordlessDirectedCycle D L := by
  refine isChordlessDirectedCycle_iff.mpr ⟨hL, fun u v hu hv hadj ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
  let L₁ : List V := L.rotate i
  have hL₁ : D.IsDirectedCycle L₁ := hL.rotate i
  have hL₁_len : L₁.length = L.length := List.length_rotate L i
  have h0 : 0 < L₁.length := hL₁.isDirectedPath.length_pos
  have hL₁0 : L₁[0]'h0 = L[i]'hi := by simp [L₁, Nat.mod_eq_of_lt hi]
  obtain ⟨k, hk, hv_eq⟩ := List.mem_iff_getElem.mp (List.mem_rotate.mpr hv : v ∈ L₁)
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · have hk_zero : k = 0 := by omega
    subst hk_zero
    have huv : L[i]'hi = v := hL₁0.symm.trans hv_eq
    rw [← huv] at hadj
    have hcyc1 : D.IsDirectedCycle [L[i]'hi] :=
      ⟨List.cons_ne_nil _ _, List.nodup_singleton _, List.isChain_singleton _, hadj⟩
    have hrot1 : [L[i]'hi] ~r L := huniq _ hcyc1
    have hlen1 : L.length = 1 := by simpa using hrot1.perm.length_eq.symm
    have hi0 : i = 0 := by omega
    subst hi0
    rw [← huv]
    exact mem_cycleArcSet_iff_getElem.mpr ⟨0, hi, rfl, by simp [hlen1]⟩
  · rw [← cycleArcSet_rotate L i]
    exact mem_cycleArcSet_iff_getElem.mpr ⟨0, h0, hL₁0, by simpa [Nat.mod_eq_of_lt hk] using hv_eq⟩
  · exfalso
    let Sfx : List V := L₁.drop k
    have hSfx_ne : Sfx ≠ [] := List.ne_nil_of_length_pos (by simp [Sfx]; omega)
    let L' : List V := (L[i]'hi) :: Sfx
    have hL'_ne : L' ≠ [] := List.cons_ne_nil _ _
    have hL'_nd : L'.Nodup := by
      refine List.nodup_cons.mpr ⟨?_, hL₁.nodup.sublist (List.drop_sublist k L₁)⟩
      intro hmem
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmem
      simp only [Sfx, List.getElem_drop, List.length_drop] at hj hj_eq
      have hjk : k + j < L₁.length := by omega
      have h0eq : L₁[0]'h0 = L₁[k + j]'hjk := hL₁0.trans hj_eq.symm
      have := (List.Nodup.getElem_inj_iff hL₁.nodup).mp h0eq
      omega
    have hL'_ch : L'.IsChain D.Adj := by
      refine List.isChain_cons.mpr ⟨fun y hy ↦ ?_, hL₁.isChain.drop k⟩
      rw [List.head?_eq_some_head hSfx_ne, Option.mem_def, Option.some.injEq] at hy
      have hy' : y = v := by
        rw [← hy, List.head_eq_getElem]
        dsimp [Sfx]
        simp only [List.getElem_drop, Nat.add_zero]
        exact hv_eq
      exact hy' ▸ hadj
    have hL'_last : D.Adj (L'.getLast hL'_ne) (L'.head hL'_ne) := by
      rw [show L'.getLast hL'_ne = L₁.getLast hL₁.ne_nil from by
        dsimp [L']; rw [List.getLast_cons hSfx_ne, List.getLast_drop hSfx_ne]]
      rw [show L'.head hL'_ne = L₁.head hL₁.ne_nil from by
        rw [List.head_eq_getElem, List.head_eq_getElem]; dsimp [L']; rw [hL₁0]]
      exact hL₁.adj_getLast_head
    have hL'_cyc : D.IsDirectedCycle L' := ⟨hL'_ne, hL'_nd, hL'_ch, hL'_last⟩
    have hrot' : L' ~r L := huniq L' hL'_cyc
    have hlen' : L'.length = L.length := hrot'.perm.length_eq
    have hk_lt : k < L.length := hL₁_len ▸ hk
    have hlen_calc : L'.length = 1 + (L.length - k) := by
      simp [L', Sfx, hL₁_len]; omega
    omega

/-- **Sharp repaired Corollary `uniciclo`**: if a finite colored digraph `Dc` contains a unique
directed cycle `L` up to cyclic rotation, no arc of `Dc` leaves `L`, and either `L.length` is
even or `L` is not properly colored along the cycle, then `Dc` admits a kernel by monochromatic
paths ($Kmp$). -/
theorem hasHKernel_monochromatic_of_unique_directedCycle {V C : Type*} [Finite V]
    {Dc : HColoredDigraph V C} {L : List V}
    (hL : Dc.digraph.IsDirectedCycle L)
    (huniq : ∀ L' : List V, Dc.digraph.IsDirectedCycle L' → L' ~r L)
    (hout : ∀ v ∈ L, ∀ w : V, Dc.digraph.Adj v w → w ∈ L)
    (hcond : Even L.length ∨ ¬ IsProperlyColoredOn Dc L) :
    HasHKernel (monochromaticColorDigraph C) Dc := by
  classical
  have hchord : IsChordlessDirectedCycle Dc.digraph L :=
    isChordlessDirectedCycle_of_unique_directedCycle hL huniq
  let S : Set V := {v : V | v ∈ L}
  let e : Fin L.length ≃ ↥S :=
    { toFun := fun i ↦ ⟨L[i.val]'i.isLt, List.getElem_mem i.isLt⟩
      invFun := fun x ↦ ⟨L.idxOf x.1, List.idxOf_lt_length_iff.mpr x.2⟩
      left_inv := fun i ↦ Fin.ext (hL.nodup.idxOf_getElem i.val i.isLt)
      right_inv := fun x ↦ Subtype.ext (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr x.2)) }
  let he_iso : (Digraph.directedCycle L.length).Iso (Dc.digraph.induce S) :=
    { toEquiv := e
      map_rel_iff' := fun {i j} ↦ by
        rw [Digraph.induce_adj, Digraph.directedCycle_adj]
        constructor
        · intro hadj
          have hmem := (isChordlessDirectedCycle_iff.mp hchord).2
            (List.getElem_mem i.isLt) (List.getElem_mem j.isLt) hadj
          obtain ⟨k, hk, hk0, hk1⟩ := mem_cycleArcSet_iff_getElem.mp hmem
          have hki : k = i.val := (List.Nodup.getElem_inj_iff hL.nodup).mp hk0
          subst hki
          exact (List.Nodup.getElem_inj_iff hL.nodup).mp hk1
        · intro hij
          have hmem : (L[i.val]'i.isLt, L[j.val]'j.isLt) ∈ cycleArcSet L :=
            mem_cycleArcSet_iff_getElem.mpr ⟨i.val, i.isLt, rfl, by simp [hij]⟩
          obtain ⟨k, hk, hu, hv⟩ := mem_cycleArcSet_iff_getElem.mp hmem
          change Dc.digraph.Adj L[i.val] L[j.val]
          by_cases hk1 : k + 1 < L.length
          · have hmod : (k + 1) % L.length = k + 1 := Nat.mod_eq_of_lt hk1
            have hadj := List.isChain_iff_getElem.mp hL.isChain k hk1
            simpa only [← hu, ← hv, hmod] using hadj
          · have hgl : L.getLast hL.ne_nil = L[k] := by
              rw [List.getLast_eq_getElem]; congr 1; omega
            have h0 : (k + 1) % L.length = 0 := by
              rw [show k + 1 = L.length by omega, Nat.mod_self]
            simpa [← hu, ← hv, h0, hgl, List.head_eq_getElem_zero] using hL.adj_getLast_head }
  let DcL' : HColoredDigraph (Fin L.length) C :=
    { digraph := Digraph.directedCycle L.length
      color := fun i j ↦ Dc.color (e i).1 (e j).1 }
  have hcond' : Even L.length ∨ ¬ IsProperlyColored DcL' := by
    refine hcond.imp id fun hnot hprop ↦ hnot ?_
    rw [← isProperlyColored_induce_iff_isProperlyColoredOn hchord]
    refine isProperlyColored_iff.mpr fun u v w huv hvw ↦ ?_
    rw [HColoredDigraph.induce_digraph] at huv hvw
    have huv' := he_iso.symm.map_rel_iff.mpr huv
    have hvw' := he_iso.symm.map_rel_iff.mpr hvw
    have hneq := (isProperlyColored_iff.mp hprop) (he_iso.symm u) (he_iso.symm v)
      (he_iso.symm w) huv' hvw'
    simp only [HColoredDigraph.induce_color]
    dsimp [DcL', he_iso] at hneq ⊢
    simpa [e.apply_symm_apply] using hneq
  obtain ⟨K', hK'⟩ := hasHKernel_iff.mp
    ((hasHKernel_monochromatic_directedCycle_iff DcL' rfl).mpr hcond')
  let he_iso' : DcL'.digraph.Iso (Dc.induce S).digraph :=
    { toEquiv := e
      map_rel_iff' := fun {i j} ↦ by
        rw [HColoredDigraph.induce_digraph]
        exact he_iso.map_rel_iff }
  have hK_S : IsHKernel (monochromaticColorDigraph C) (Dc.induce S) (e '' K') :=
    (isHKernel_monochromatic_congr (D₁ := DcL') (D₂ := Dc.induce S) he_iso'
      fun i j _ ↦ by rw [HColoredDigraph.induce_color]; rfl).mpr hK'
  obtain ⟨hKS_ind, hKS_abs⟩ := isHKernel_iff.mp hK_S
  let K_L : Set V := Subtype.val '' (e '' K')
  have hKL_sub : K_L ⊆ S := by rintro v ⟨x, _, rfl⟩; exact x.2
  have hstay_S : ∀ {u v : V}, u ∈ S →
      HReach (monochromaticColorDigraph C) Dc u v → v ∈ S := by
    intro u v hu hr
    obtain ⟨c, htr⟩ := hReach_monochromatic_iff.mp hr
    clear hr
    induction htr with
    | @single y hxy => exact hout u hu y hxy.1
    | @tail y z _ hyz ih => exact hout y ih z hyz.1
  have hreach_S : ∀ {u v : ↥S},
      HReach (monochromaticColorDigraph C) Dc u.1 v.1 ↔
        HReach (monochromaticColorDigraph C) (Dc.induce S) u v := by
    intro u v
    simp only [hReach_monochromatic_iff]
    constructor
    · rintro ⟨c, htr⟩
      refine ⟨c, ?_⟩
      have hlift : ∀ {p q : V},
          TransGen (fun x y ↦ Dc.digraph.Adj x y ∧ Dc.color x y = c) p q →
          ∀ hp : p ∈ S, ∀ hq : q ∈ S,
          TransGen (fun x y ↦ (Dc.induce S).digraph.Adj x y ∧ (Dc.induce S).color x y = c)
            ⟨p, hp⟩ ⟨q, hq⟩ := by
        intro p q h
        induction h with
        | @single y hpy =>
          intro hp hy
          exact .single ⟨by rw [HColoredDigraph.induce_digraph, Digraph.induce_adj]; exact hpy.1,
            by rw [HColoredDigraph.induce_color]; exact hpy.2⟩
        | @tail y z hpy hyz ih =>
          intro hp hz
          have hy : y ∈ S := hstay_S hp (hReach_monochromatic_iff.mpr ⟨c, hpy⟩)
          exact (ih hp hy).tail
            ⟨by rw [HColoredDigraph.induce_digraph, Digraph.induce_adj]; exact hyz.1,
             by rw [HColoredDigraph.induce_color]; exact hyz.2⟩
      exact hlift htr u.2 v.2
    · rintro ⟨c, htr⟩
      refine ⟨c, ?_⟩
      induction htr with
      | @single y hxy =>
        rw [HColoredDigraph.induce_digraph, Digraph.induce_adj, HColoredDigraph.induce_color]
          at hxy
        exact .single ⟨hxy.1, hxy.2⟩
      | @tail y z _ hyz ih =>
        rw [HColoredDigraph.induce_digraph, Digraph.induce_adj, HColoredDigraph.induce_color]
          at hyz
        exact ih.tail ⟨hyz.1, hyz.2⟩
  let X : Set V := {u : V | u ∈ L ∨ ∃ w ∈ K_L, HReach (monochromaticColorDigraph C) Dc u w}
  let R₀ : Digraph ↥Xᶜ := ⟨fun x y ↦ HReach (monochromaticColorDigraph C) Dc x.1 y.1⟩
  have hR₀_acyc : R₀.IsAcyclic := by
    intro x₀ hxx
    have hsub : ∀ {a b : ↥Xᶜ}, R₀.Adj a b → TransGen Dc.digraph.Adj a.1 b.1 :=
      fun hab ↦ transGen_adj_of_hReach hab
    have htr_sub : ∀ {a b : ↥Xᶜ}, TransGen R₀.Adj a b → TransGen Dc.digraph.Adj a.1 b.1 := by
      intro a b h
      induction h with
      | single hab => exact hsub hab
      | tail _ hbc ih => exact ih.trans (hsub hbc)
    obtain ⟨C', hC', hx₀C'⟩ := exists_isDirectedCycle_mem_of_transGen_self (htr_sub hxx)
    have hmemL : x₀.1 ∈ L := (huniq C' hC').mem_iff.mp hx₀C'
    exact x₀.2 (Or.inl hmemL)
  obtain ⟨K₀, hK₀⟩ := hasKernel_iff.mp (HasKernel.of_isAcyclic hR₀_acyc)
  obtain ⟨hK₀_ind, hK₀_abs⟩ := R₀.isKernelSet_iff_sdiff.mp hK₀
  let K : Set V := K_L ∪ Subtype.val '' K₀
  refine hasHKernel_iff.mpr ⟨K, isHKernel_iff.mpr
    ⟨isHIndependent_iff.mpr ?_, isHAbsorbent_iff.mpr ?_⟩⟩
  · rintro u v (⟨a, ha, rfl⟩ | ⟨x, hx, rfl⟩) (⟨b, hb, rfl⟩ | ⟨y, hy, rfl⟩) hne hr
    · exact (isHIndependent_iff.mp hKS_ind) ha hb (fun h ↦ hne (congrArg Subtype.val h))
        (hreach_S.mp hr)
    · exact y.2 (Or.inl (hstay_S a.2 hr))
    · exact x.2 (Or.inr ⟨b.1, ⟨b, hb, rfl⟩, hr⟩)
    · exact (R₀.isIndepSet_iff.mp hK₀_ind) hx hy hr
  · intro u hu
    by_cases huL : u ∈ L
    · have hu_mem : (⟨u, huL⟩ : ↥S) ∉ e '' K' := fun h ↦ hu (Or.inl ⟨⟨u, huL⟩, h, rfl⟩)
      obtain ⟨b, hb, hr⟩ := (isHAbsorbent_iff.mp hKS_abs) hu_mem
      exact ⟨b.1, Or.inl ⟨b, hb, rfl⟩, hreach_S.mpr hr⟩
    · by_cases huX : u ∈ X
      · rcases huX with huL' | ⟨w, hw, hr⟩
        · exact (huL huL').elim
        · exact ⟨w, Or.inl hw, hr⟩
      · have huK₀ : (⟨u, huX⟩ : ↥Xᶜ) ∉ K₀ := fun h ↦ hu (Or.inr ⟨⟨u, huX⟩, h, rfl⟩)
        obtain ⟨y, hy, hr⟩ := hK₀_abs ⟨u, huX⟩ huK₀
        exact ⟨y.1, Or.inr ⟨y, hy, rfl⟩, hr⟩

/-- Out-degree version of `hasHKernel_monochromatic_of_unique_directedCycle`: if `Dc` has a
unique directed cycle `L` up to rotation, every vertex of `L` has `outDegree v = 1`, and either
`L.length` is even or `L` is not properly colored, then `Dc` admits a $Kmp$. -/
theorem hasHKernel_monochromatic_of_unique_directedCycle_of_outDegree_eq_one
    {V C : Type*} [Fintype V] {Dc : HColoredDigraph V C} {L : List V}
    (hL : Dc.digraph.IsDirectedCycle L)
    (huniq : ∀ L' : List V, Dc.digraph.IsDirectedCycle L' → L' ~r L)
    (houtDeg : ∀ v ∈ L, Dc.digraph.outDegree v = 1)
    (hcond : Even L.length ∨ ¬ IsProperlyColoredOn Dc L) :
    HasHKernel (monochromaticColorDigraph C) Dc := by
  refine hasHKernel_monochromatic_of_unique_directedCycle hL huniq (fun v hv w hvw ↦ ?_) hcond
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  have hpos : 0 < L.length := by omega
  let nxt_v : V := L[(i + 1) % L.length]'(Nat.mod_lt _ hpos)
  have hadj_nxt : Dc.digraph.Adj (L[i]'hi) nxt_v := by
    by_cases hi1 : i + 1 < L.length
    · have hmod : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt hi1
      have hadj := List.isChain_iff_getElem.mp hL.isChain i hi1
      simpa only [nxt_v, hmod] using hadj
    · have hgl : L.getLast hL.ne_nil = L[i] := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      have h0 : (i + 1) % L.length = 0 := by
        rw [show i + 1 = L.length by omega, Nat.mod_self]
      simpa [nxt_v, h0, hgl, List.head_eq_getElem_zero] using hL.adj_getLast_head
  have hdeg := houtDeg (L[i]'hi) (List.getElem_mem hi)
  rw [Digraph.outDegree_eq_ncard] at hdeg
  obtain ⟨u, hu_eq⟩ := Set.ncard_eq_one.mp hdeg
  have h1 : nxt_v ∈ ({u} : Set V) := hu_eq ▸ hadj_nxt
  have h2 : w ∈ ({u} : Set V) := hu_eq ▸ hvw
  have hweq : w = nxt_v := h2.trans h1.symm
  exact hweq ▸ List.getElem_mem _

/-- **Counterexample 1 to the literal statement of Corollary `uniciclo`**: on `Fin 5` with arcs
`0 → 1 → 2 → 0, 0 → 3 → 4` and 5 distinct colors, `[0, 1, 2]` is the unique directed cycle (odd
and heterochromatic) and vertex `0` has `outDegree 0 = 2 ≠ 1`, yet no $Kmp$ exists. -/
theorem exists_counterexample_literal_uniciclo_outDegree_ne_one :
    ∃ Dc : HColoredDigraph (Fin 5) (Fin 5),
      Dc.digraph.IsLoopless ∧
      Dc.digraph.IsOriented ∧
      Dc.digraph.toSimpleGraphInclusive.Connected ∧
      (Dc.digraph.toSimpleGraphInclusive.deleteEdges {s((0 : Fin 5), 1)}).IsTree ∧
      Dc.digraph.IsDirectedCycle [0, 1, 2] ∧
      (∀ L' : List (Fin 5), Dc.digraph.IsDirectedCycle L' → L' ~r [0, 1, 2]) ∧
      IsHeterochromatic Dc ∧
      Odd ([0, 1, 2] : List (Fin 5)).length ∧
      Dc.digraph.outDegree 0 = 2 ∧
      ¬ HasHKernel (monochromaticColorDigraph (Fin 5)) Dc := by
  let arcs : Finset (Fin 5 × Fin 5) := {(0, 1), (1, 2), (2, 0), (0, 3), (3, 4)}
  let D : Digraph (Fin 5) := ⟨fun u v ↦ (u, v) ∈ arcs⟩
  let col : Fin 5 → Fin 5 → Fin 5 := fun u v ↦
    if (u, v) = (0, 1) then 0
    else if (u, v) = (1, 2) then 1
    else if (u, v) = (2, 0) then 2
    else if (u, v) = (0, 3) then 3
    else 4
  let Dc : HColoredDigraph (Fin 5) (Fin 5) := ⟨D, col⟩
  have hcyc : D.IsDirectedCycle [0, 1, 2] :=
    ⟨List.cons_ne_nil _ _, by decide, by simp [List.isChain_cons_cons, D, arcs],
      by dsimp [D, arcs]; decide⟩
  have hno4 : ∀ w : Fin 5, ¬ D.Adj 4 w := by dsimp [D, arcs]; decide
  have h3to4 : ∀ w : Fin 5, D.Adj 3 w → w = 4 := by dsimp [D, arcs]; decide
  have h012 : ∀ a b : Fin 5, D.Adj a b → a ≠ 3 → a ≠ 4 → b ≠ 3 → b ≠ 4 →
      (a, b) ∈ cycleArcSet [0, 1, 2] := by
    intro a b; rw [mem_cycleArcSet_iff]; dsimp [D, arcs]; decide +revert
  have hstep012 : ∀ a b : Fin 5, (a, b) ∈ cycleArcSet [0, 1, 2] →
      b = if a = 0 then 1 else if a = 1 then 2 else 0 := by
    intro a b hab; rw [mem_cycleArcSet_iff] at hab; decide +revert
  have hcyc012_mem : ∀ a b : Fin 5, (a, b) ∈ cycleArcSet [0, 1, 2] →
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0) := by
    intro a b hab; rw [mem_cycleArcSet_iff] at hab; decide +revert
  have huniq : ∀ L' : List (Fin 5), D.IsDirectedCycle L' → L' ~r [0, 1, 2] := by
    intro L' hL'
    have hsucc_mem : ∀ u ∈ L', ∃ v ∈ L', D.Adj u v := by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
      have hpos : 0 < L'.length := by omega
      let v := L'[(i + 1) % L'.length]'(Nat.mod_lt _ hpos)
      refine ⟨v, List.getElem_mem _, ?_⟩
      by_cases hi1 : i + 1 < L'.length
      · have hmod : (i + 1) % L'.length = i + 1 := Nat.mod_eq_of_lt hi1
        have hadj := List.isChain_iff_getElem.mp hL'.isChain i hi1
        simpa only [v, hmod] using hadj
      · have hgl : L'.getLast hL'.ne_nil = L'[i] := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        have h0 : (i + 1) % L'.length = 0 := by
          rw [show i + 1 = L'.length by omega, Nat.mod_self]
        simpa [v, h0, hgl, List.head_eq_getElem_zero] using hL'.adj_getLast_head
    have hnot4 : (4 : Fin 5) ∉ L' := fun h4 ↦ by
      obtain ⟨w, _, hw⟩ := hsucc_mem 4 h4; exact hno4 w hw
    have hnot3 : (3 : Fin 5) ∉ L' := fun h3 ↦ by
      obtain ⟨w, hwL', hw⟩ := hsucc_mem 3 h3
      exact hnot4 ((h3to4 w hw) ▸ hwL')
    have harc_sub : cycleArcSet L' ⊆ cycleArcSet [0, 1, 2] := by
      rintro ⟨u, v⟩ huv
      obtain ⟨i, hi, hu_eq, hv_eq⟩ := mem_cycleArcSet_iff_getElem.mp huv
      have hi1_lt : (i + 1) % L'.length < L'.length := Nat.mod_lt _ (by omega)
      have hu : L'[i] ∈ L' := List.getElem_mem hi
      have hv : L'[(i + 1) % L'.length]'hi1_lt ∈ L' := List.getElem_mem hi1_lt
      have hadj : D.Adj (L'[i]'hi) (L'[(i + 1) % L'.length]'hi1_lt) := by
        by_cases hi1 : i + 1 < L'.length
        · have hmod : (i + 1) % L'.length = i + 1 := Nat.mod_eq_of_lt hi1
          have hadj' := List.isChain_iff_getElem.mp hL'.isChain i hi1
          simpa only [hmod] using hadj'
        · have hgl : L'.getLast hL'.ne_nil = L'[i] := by
            rw [List.getLast_eq_getElem]; congr 1; omega
          have h0 : (i + 1) % L'.length = 0 := by
            rw [show i + 1 = L'.length by omega, Nat.mod_self]
          simpa [h0, hgl, List.head_eq_getElem_zero] using hL'.adj_getLast_head
      rw [← hu_eq, ← hv_eq]
      exact h012 _ _ hadj (fun h ↦ hnot3 (h ▸ hu)) (fun h ↦ hnot4 (h ▸ hu))
        (fun h ↦ hnot3 (h ▸ hv)) (fun h ↦ hnot4 (h ▸ hv))
    have hsub_arc : cycleArcSet [0, 1, 2] ⊆ cycleArcSet L' := by
      have hmem_step : ∀ u ∈ L',
          (if u = 0 then (1 : Fin 5) else if u = 1 then 2 else 0) ∈ L' ∧
            (u, if u = 0 then (1 : Fin 5) else if u = 1 then 2 else 0) ∈ cycleArcSet L' := by
        intro u hu
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
        have hpos : 0 < L'.length := by omega
        let w := L'[(i + 1) % L'.length]'(Nat.mod_lt _ hpos)
        have hmem_w : (L'[i], w) ∈ cycleArcSet L' :=
          mem_cycleArcSet_iff_getElem.mpr ⟨i, hi, rfl, rfl⟩
        have hw_eq : w = if L'[i] = 0 then 1 else if L'[i] = 1 then 2 else 0 :=
          hstep012 _ _ (harc_sub hmem_w)
        exact ⟨hw_eq ▸ List.getElem_mem _, hw_eq ▸ hmem_w⟩
      obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil L' hL'.ne_nil
      have hu₀_cases : u₀ = 0 ∨ u₀ = 1 ∨ u₀ = 2 := by
        have h3 : u₀ ≠ 3 := fun h ↦ hnot3 (h ▸ hu₀)
        have h4 : u₀ ≠ 4 := fun h ↦ hnot4 (h ▸ hu₀)
        fin_cases u₀
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact (h3 rfl).elim
        · exact (h4 rfl).elim
      have h0mem : (0 : Fin 5) ∈ L' := by
        rcases hu₀_cases with rfl | rfl | rfl
        · exact hu₀
        · have h1 : (2 : Fin 5) ∈ L' := (hmem_step 1 hu₀).1
          exact (hmem_step 2 h1).1
        · exact (hmem_step 2 hu₀).1
      have h1mem : (1 : Fin 5) ∈ L' := (hmem_step 0 h0mem).1
      have h2mem : (2 : Fin 5) ∈ L' := by simpa using (hmem_step 1 h1mem).1
      rintro ⟨a, b⟩ hab
      rcases hcyc012_mem a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hmem_step 0 h0mem).2
      · simpa using (hmem_step 1 h1mem).2
      · simpa using (hmem_step 2 h2mem).2
    exact (cycleArcSet_eq_iff_isRotated hL'.ne_nil hL'.nodup (by decide)).mp
      (Set.Subset.antisymm harc_sub hsub_arc)
  have hhet : IsHeterochromatic Dc := by
    have hdec : ∀ a ∈ arcs, ∀ b ∈ arcs, col a.1 a.2 = col b.1 b.2 → a.1 = b.1 ∧ a.2 = b.2 := by
      decide
    exact isHeterochromatic_iff.mpr fun u₁ v₁ u₂ v₂ h₁ h₂ hc ↦ hdec (u₁, v₁) h₁ (u₂, v₂) h₂ hc
  have hloop : D.IsLoopless := Digraph.isLoopless_iff.mpr fun v hv ↦ by
    dsimp [D, arcs] at hv; revert v hv; decide
  have hprop : IsProperlyColored Dc := hhet.isProperlyColored hloop
  have hdeg : D.outDegree 0 = 2 := by
    rw [Digraph.outDegree_eq_card_filter]; dsimp [D, arcs]; decide
  have hori : D.IsOriented := by
    intro u v huv hvu
    dsimp [D, arcs] at huv hvu
    revert u v huv hvu
    decide
  let T : SimpleGraph (Fin 5) := D.toSimpleGraphInclusive.deleteEdges {s((0 : Fin 5), 1)}
  have hT_adj : ∀ u v : Fin 5, u ≠ v → (D.Adj u v ∨ D.Adj v u) →
      s(u, v) ≠ s((0 : Fin 5), 1) → T.Adj u v :=
    fun u v hne huv hs ↦ SimpleGraph.deleteEdges_adj.mpr ⟨⟨hne, huv⟩, hs⟩
  have hT_conn : T.Connected := by
    have h02 : T.Adj 0 2 :=
      hT_adj 0 2 (by decide) (Or.inr (by dsimp [D, arcs]; decide)) (by decide)
    have h21 : T.Adj 2 1 :=
      hT_adj 2 1 (by decide) (Or.inr (by dsimp [D, arcs]; decide)) (by decide)
    have h03 : T.Adj 0 3 :=
      hT_adj 0 3 (by decide) (Or.inl (by dsimp [D, arcs]; decide)) (by decide)
    have h34 : T.Adj 3 4 :=
      hT_adj 3 4 (by decide) (Or.inl (by dsimp [D, arcs]; decide)) (by decide)
    have hr : ∀ u : Fin 5, T.Reachable 0 u := fun u ↦ by
      fin_cases u
      · exact SimpleGraph.Reachable.refl 0
      · exact h02.reachable.trans h21.reachable
      · exact h02.reachable
      · exact h03.reachable
      · exact h03.reachable.trans h34.reachable
    exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩
  have hT_tree : T.IsTree := by
    let _ : DecidableRel D.Adj := fun u v ↦ by dsimp [D]; infer_instance
    let _ : DecidableRel T.Adj := fun u v ↦ by
      dsimp [T, Digraph.toSimpleGraphInclusive]
      infer_instance
    refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hT_conn, ?_⟩
    have hcard : Nat.card ↥T.edgeSet = T.edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hfe : T.edgeFinset.card = 4 := by decide
    rw [hcard, hfe, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hconn : D.toSimpleGraphInclusive.Connected :=
    ⟨fun u v ↦ (hT_conn.preconnected u v).mono (SimpleGraph.deleteEdges_le _)⟩
  have h4nadj : ∀ v : Fin 5, ¬ D.Adj 4 v := hno4
  have h1eq2 : ∀ w : Fin 5, D.Adj 1 w → w = 2 := by dsimp [D, arcs]; decide
  have h0eq13 : ∀ w : Fin 5, D.Adj 0 w → w = 1 ∨ w = 3 := by dsimp [D, arcs]; decide
  have h2eq0 : ∀ z : Fin 5, D.Adj 2 z → z = 0 := by dsimp [D, arcs]; decide
  refine ⟨Dc, hloop, hori, hconn, hT_tree, hcyc, huniq, hhet, ⟨1, rfl⟩, hdeg, fun hHK ↦ ?_⟩
  obtain ⟨K, hK⟩ := hasHKernel_iff.mp hHK
  obtain ⟨hind, habs⟩ := isHKernel_iff.mp hK
  have hr_iff : ∀ u v : Fin 5,
      HReach (monochromaticColorDigraph (Fin 5)) Dc u v ↔ D.Adj u v :=
    hReach_monochromatic_iff_adj_of_isProperlyColored hprop
  have h4K : (4 : Fin 5) ∈ K := by
    by_contra h4
    obtain ⟨v, _, hr⟩ := (isHAbsorbent_iff.mp habs) h4
    exact h4nadj v ((hr_iff _ _).mp hr)
  have h3K : (3 : Fin 5) ∉ K := fun h3 ↦
    (isHIndependent_iff.mp hind) h3 h4K (by decide)
      ((hr_iff 3 4).mpr (by dsimp [D, arcs]; decide))
  by_cases h0K : (0 : Fin 5) ∈ K
  · have h2K : (2 : Fin 5) ∉ K := fun h2 ↦
      (isHIndependent_iff.mp hind) h2 h0K (by decide)
        ((hr_iff 2 0).mpr (by dsimp [D, arcs]; decide))
    have h1K : (1 : Fin 5) ∉ K := fun h1 ↦
      (isHIndependent_iff.mp hind) h0K h1 (by decide)
        ((hr_iff 0 1).mpr (by dsimp [D, arcs]; decide))
    obtain ⟨w, hwK, hr⟩ := (isHAbsorbent_iff.mp habs) h1K
    exact h2K ((h1eq2 w ((hr_iff _ _).mp hr)) ▸ hwK)
  · obtain ⟨w, hwK, hr⟩ := (isHAbsorbent_iff.mp habs) h0K
    have h1K : (1 : Fin 5) ∈ K :=
      (h0eq13 w ((hr_iff _ _).mp hr)).elim (· ▸ hwK) fun h3 ↦ (h3K (h3 ▸ hwK)).elim
    have h2K : (2 : Fin 5) ∉ K := fun h2 ↦
      (isHIndependent_iff.mp hind) h1K h2 (by decide)
        ((hr_iff 1 2).mpr (by dsimp [D, arcs]; decide))
    obtain ⟨z, hzK, hrz⟩ := (isHAbsorbent_iff.mp habs) h2K
    exact h0K ((h2eq0 z ((hr_iff _ _).mp hrz)) ▸ hzK)

/-- **Counterexample 2 to the literal statement of Corollary `uniciclo`**: on `Fin 7` with arcs
`0→1→2→3→4→5→0` and `(1, 6)`, and colors `c(0,1)=c(1,2)=0`, `c(2,3)=1`, `c(3,4)=2`, `c(4,5)=3`,
`c(5,0)=4`, `c(1,6)=5 : Fin 6`, the unique directed cycle `[0, 1, 2, 3, 4, 5]` is **even** (`6`),
**not heterochromatic**, and vertex `1` has `outDegree 1 = 2 ≠ 1`, yet no $Kmp$ exists. -/
theorem exists_counterexample_literal_uniciclo_even_nonhetero :
    ∃ Dc : HColoredDigraph (Fin 7) (Fin 6),
      Dc.digraph.IsLoopless ∧
      Dc.digraph.IsOriented ∧
      Dc.digraph.toSimpleGraphInclusive.Connected ∧
      (Dc.digraph.toSimpleGraphInclusive.deleteEdges {s((0 : Fin 7), 1)}).IsTree ∧
      Dc.digraph.IsDirectedCycle [0, 1, 2, 3, 4, 5] ∧
      (∀ L' : List (Fin 7), Dc.digraph.IsDirectedCycle L' → L' ~r [0, 1, 2, 3, 4, 5]) ∧
      Even ([0, 1, 2, 3, 4, 5] : List (Fin 7)).length ∧
      ¬ IsHeterochromatic Dc ∧
      Dc.digraph.outDegree 1 = 2 ∧
      ¬ HasHKernel (monochromaticColorDigraph (Fin 6)) Dc := by
  let arcs : Finset (Fin 7 × Fin 7) :=
    {(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (1, 6)}
  let D : Digraph (Fin 7) := ⟨fun u v ↦ (u, v) ∈ arcs⟩
  let col : Fin 7 → Fin 7 → Fin 6 := fun u v ↦
    if (u, v) = (0, 1) then 0
    else if (u, v) = (1, 2) then 0
    else if (u, v) = (2, 3) then 1
    else if (u, v) = (3, 4) then 2
    else if (u, v) = (4, 5) then 3
    else if (u, v) = (5, 0) then 4
    else 5
  let Dc : HColoredDigraph (Fin 7) (Fin 6) := ⟨D, col⟩
  have hcyc : D.IsDirectedCycle [0, 1, 2, 3, 4, 5] :=
    ⟨List.cons_ne_nil _ _, by decide, by simp [List.isChain_cons_cons, D, arcs],
      by dsimp [D, arcs]; decide⟩
  have hno6 : ∀ w : Fin 7, ¬ D.Adj 6 w := by dsimp [D, arcs]; decide
  have h05 : ∀ a b : Fin 7, D.Adj a b → a ≠ 6 → b ≠ 6 →
      (a, b) ∈ cycleArcSet [0, 1, 2, 3, 4, 5] := by
    intro a b; rw [mem_cycleArcSet_iff]; dsimp [D, arcs]; decide +revert
  let nxt6 : Fin 7 → Fin 7 := fun u ↦
    if u = 0 then 1 else if u = 1 then 2 else if u = 2 then 3
    else if u = 3 then 4 else if u = 4 then 5 else 0
  have hstep05 : ∀ a b : Fin 7, (a, b) ∈ cycleArcSet [0, 1, 2, 3, 4, 5] → b = nxt6 a := by
    intro a b hab; rw [mem_cycleArcSet_iff] at hab; decide +revert
  have hcyc05_mem : ∀ a b : Fin 7, (a, b) ∈ cycleArcSet [0, 1, 2, 3, 4, 5] →
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
      (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 0) := by
    intro a b hab; rw [mem_cycleArcSet_iff] at hab; decide +revert
  have huniq : ∀ L' : List (Fin 7), D.IsDirectedCycle L' → L' ~r [0, 1, 2, 3, 4, 5] := by
    intro L' hL'
    have hsucc_mem : ∀ u ∈ L', ∃ v ∈ L', D.Adj u v := by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
      have hpos : 0 < L'.length := by omega
      let v := L'[(i + 1) % L'.length]'(Nat.mod_lt _ hpos)
      refine ⟨v, List.getElem_mem _, ?_⟩
      by_cases hi1 : i + 1 < L'.length
      · have hmod : (i + 1) % L'.length = i + 1 := Nat.mod_eq_of_lt hi1
        have hadj := List.isChain_iff_getElem.mp hL'.isChain i hi1
        simpa only [v, hmod] using hadj
      · have hgl : L'.getLast hL'.ne_nil = L'[i] := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        have h0 : (i + 1) % L'.length = 0 := by
          rw [show i + 1 = L'.length by omega, Nat.mod_self]
        simpa [v, h0, hgl, List.head_eq_getElem_zero] using hL'.adj_getLast_head
    have hnot6 : (6 : Fin 7) ∉ L' := fun h6 ↦ by
      obtain ⟨w, _, hw⟩ := hsucc_mem 6 h6; exact hno6 w hw
    have harc_sub : cycleArcSet L' ⊆ cycleArcSet [0, 1, 2, 3, 4, 5] := by
      rintro ⟨u, v⟩ huv
      obtain ⟨i, hi, hu_eq, hv_eq⟩ := mem_cycleArcSet_iff_getElem.mp huv
      have hi1_lt : (i + 1) % L'.length < L'.length := Nat.mod_lt _ (by omega)
      have hu : L'[i] ∈ L' := List.getElem_mem hi
      have hv : L'[(i + 1) % L'.length]'hi1_lt ∈ L' := List.getElem_mem hi1_lt
      have hadj : D.Adj (L'[i]'hi) (L'[(i + 1) % L'.length]'hi1_lt) := by
        by_cases hi1 : i + 1 < L'.length
        · have hmod : (i + 1) % L'.length = i + 1 := Nat.mod_eq_of_lt hi1
          have hadj' := List.isChain_iff_getElem.mp hL'.isChain i hi1
          simpa only [hmod] using hadj'
        · have hgl : L'.getLast hL'.ne_nil = L'[i] := by
            rw [List.getLast_eq_getElem]; congr 1; omega
          have h0 : (i + 1) % L'.length = 0 := by
            rw [show i + 1 = L'.length by omega, Nat.mod_self]
          simpa [h0, hgl, List.head_eq_getElem_zero] using hL'.adj_getLast_head
      rw [← hu_eq, ← hv_eq]
      exact h05 _ _ hadj (fun h ↦ hnot6 (h ▸ hu)) (fun h ↦ hnot6 (h ▸ hv))
    have hmem_step : ∀ u ∈ L', nxt6 u ∈ L' ∧ (u, nxt6 u) ∈ cycleArcSet L' := by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
      have hpos : 0 < L'.length := by omega
      let w := L'[(i + 1) % L'.length]'(Nat.mod_lt _ hpos)
      have hmem_w : (L'[i], w) ∈ cycleArcSet L' :=
        mem_cycleArcSet_iff_getElem.mpr ⟨i, hi, rfl, rfl⟩
      have hw_eq : w = nxt6 L'[i] := hstep05 _ _ (harc_sub hmem_w)
      exact ⟨hw_eq ▸ List.getElem_mem _, hw_eq ▸ hmem_w⟩
    have hsub_arc : cycleArcSet [0, 1, 2, 3, 4, 5] ⊆ cycleArcSet L' := by
      obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil L' hL'.ne_nil
      have hiter : ∀ k : ℕ, (nxt6^[k]) u₀ ∈ L' := by
        intro k
        induction k with
        | zero => exact hu₀
        | succ k ih => rw [Function.iterate_succ_apply']; exact (hmem_step _ ih).1
      have h0mem : (0 : Fin 7) ∈ L' := by
        have h6 : u₀ ≠ 6 := fun h ↦ hnot6 (h ▸ hu₀)
        fin_cases u₀
        · exact hu₀
        · exact hiter 5
        · exact hiter 4
        · exact hiter 3
        · exact hiter 2
        · exact hiter 1
        · exact (h6 rfl).elim
      have h1mem : (1 : Fin 7) ∈ L' := (hmem_step 0 h0mem).1
      have h2mem : (2 : Fin 7) ∈ L' := (hmem_step 1 h1mem).1
      have h3mem : (3 : Fin 7) ∈ L' := (hmem_step 2 h2mem).1
      have h4mem : (4 : Fin 7) ∈ L' := (hmem_step 3 h3mem).1
      have h5mem : (5 : Fin 7) ∈ L' := (hmem_step 4 h4mem).1
      rintro ⟨a, b⟩ hab
      rcases hcyc05_mem a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hmem_step 0 h0mem).2
      · simpa [nxt6] using (hmem_step 1 h1mem).2
      · simpa [nxt6] using (hmem_step 2 h2mem).2
      · simpa [nxt6] using (hmem_step 3 h3mem).2
      · simpa [nxt6] using (hmem_step 4 h4mem).2
      · simpa [nxt6] using (hmem_step 5 h5mem).2
    exact (cycleArcSet_eq_iff_isRotated hL'.ne_nil hL'.nodup (by decide)).mp
      (Set.Subset.antisymm harc_sub hsub_arc)
  have hnothet : ¬ IsHeterochromatic Dc := by
    intro hhet
    have h01 : D.Adj 0 1 := by dsimp [D, arcs]; decide
    have h12 : D.Adj 1 2 := by dsimp [D, arcs]; decide
    have h01' := ((isHeterochromatic_iff.mp hhet) 0 1 1 2 h01 h12 rfl).1
    exact absurd h01' (by decide)
  have hdeg : D.outDegree 1 = 2 := by
    rw [Digraph.outDegree_eq_card_filter]; dsimp [D, arcs]; decide
  have hin2 : ∀ w : Fin 7, D.Adj w 2 → w = 1 := by dsimp [D, arcs]; decide
  have hout4 : ∀ w : Fin 7, D.Adj 4 w → w = 5 := by dsimp [D, arcs]; decide
  have hout2 : ∀ w : Fin 7, D.Adj 2 w → w = 3 := by dsimp [D, arcs]; decide
  have hout0 : ∀ w : Fin 7, D.Adj 0 w → w = 1 := by dsimp [D, arcs]; decide
  have hout5 : ∀ w : Fin 7, D.Adj 5 w → w = 0 := by dsimp [D, arcs]; decide
  have hout3 : ∀ w : Fin 7, D.Adj 3 w → w = 4 := by dsimp [D, arcs]; decide
  have hloop : D.IsLoopless := Digraph.isLoopless_iff.mpr fun v hv ↦ by
    dsimp [D, arcs] at hv; revert v hv; decide
  have hori : D.IsOriented := by
    intro u v huv hvu
    dsimp [D, arcs] at huv hvu
    revert u v huv hvu
    decide
  let T : SimpleGraph (Fin 7) := D.toSimpleGraphInclusive.deleteEdges {s((0 : Fin 7), 1)}
  have hT_adj : ∀ u v : Fin 7, u ≠ v → (D.Adj u v ∨ D.Adj v u) →
      s(u, v) ≠ s((0 : Fin 7), 1) → T.Adj u v :=
    fun u v hne huv hs ↦ SimpleGraph.deleteEdges_adj.mpr ⟨⟨hne, huv⟩, hs⟩
  have hT_conn : T.Connected := by
    have h05 : T.Adj 0 5 :=
      hT_adj 0 5 (by decide) (Or.inr (by dsimp [D, arcs]; decide)) (by decide)
    have h54 : T.Adj 5 4 :=
      hT_adj 5 4 (by decide) (Or.inr (by dsimp [D, arcs]; decide)) (by decide)
    have h43 : T.Adj 4 3 :=
      hT_adj 4 3 (by decide) (Or.inr (by dsimp [D, arcs]; decide)) (by decide)
    have h32 : T.Adj 3 2 :=
      hT_adj 3 2 (by decide) (Or.inr (by dsimp [D, arcs]; decide)) (by decide)
    have h21 : T.Adj 2 1 :=
      hT_adj 2 1 (by decide) (Or.inr (by dsimp [D, arcs]; decide)) (by decide)
    have h16 : T.Adj 1 6 :=
      hT_adj 1 6 (by decide) (Or.inl (by dsimp [D, arcs]; decide)) (by decide)
    have hr : ∀ u : Fin 7, T.Reachable 0 u := fun u ↦ by
      fin_cases u
      · exact SimpleGraph.Reachable.refl 0
      · exact h05.reachable.trans (h54.reachable.trans
          (h43.reachable.trans (h32.reachable.trans h21.reachable)))
      · exact h05.reachable.trans (h54.reachable.trans (h43.reachable.trans h32.reachable))
      · exact h05.reachable.trans (h54.reachable.trans h43.reachable)
      · exact h05.reachable.trans h54.reachable
      · exact h05.reachable
      · exact h05.reachable.trans (h54.reachable.trans
          (h43.reachable.trans (h32.reachable.trans (h21.reachable.trans h16.reachable))))
    exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩
  have hT_tree : T.IsTree := by
    let _ : DecidableRel D.Adj := fun u v ↦ by dsimp [D]; infer_instance
    let _ : DecidableRel T.Adj := fun u v ↦ by
      dsimp [T, Digraph.toSimpleGraphInclusive]
      infer_instance
    refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hT_conn, ?_⟩
    have hcard : Nat.card ↥T.edgeSet = T.edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hfe : T.edgeFinset.card = 6 := by decide
    rw [hcard, hfe, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hconn : D.toSimpleGraphInclusive.Connected :=
    ⟨fun u v ↦ (hT_conn.preconnected u v).mono (SimpleGraph.deleteEdges_le _)⟩
  refine ⟨Dc, hloop, hori, hconn, hT_tree, hcyc, huniq, ⟨3, rfl⟩, hnothet, hdeg, fun hHK ↦ ?_⟩
  obtain ⟨K, hK⟩ := hasHKernel_iff.mp hHK
  obtain ⟨hind, habs⟩ := isHKernel_iff.mp hK
  have hr_iff : ∀ u v : Fin 7,
      HReach (monochromaticColorDigraph (Fin 6)) Dc u v ↔ D.Adj u v ∨ (u = 0 ∧ v = 2) := by
    intro u v
    constructor
    · intro hr
      obtain ⟨c, htr⟩ := hReach_monochromatic_iff.mp hr
      clear hr
      induction htr with
      | @single y hxy => exact Or.inl hxy.1
      | @tail y z hxy hyz ih =>
        rcases ih with huy | ⟨rfl, rfl⟩
        · obtain ⟨w, huw, hwy⟩ := TransGen.tail'_iff.mp hxy
          rcases h2step c w y z hwy.1 hwy.2 hyz.1 hyz.2 with ⟨rfl, rfl, rfl⟩
          have hu0 : u = 0 := by
            cases huw with
            | refl => rfl
            | tail _ hprev =>
              exfalso
              rcases h2step c _ 0 1 hprev.1 hprev.2 hwy.1 hwy.2 with ⟨_, h01, _⟩
              exact absurd h01 (by decide)
          exact Or.inr ⟨hu0, rfl⟩
        · exfalso
          have h12 : D.Adj 1 2 := by dsimp [D, arcs]; decide
          have hc0 : col 1 2 = c := by
            rcases TransGen.tail'_iff.mp hxy with ⟨w', _, hw2⟩
            have hw1 : w' = 1 := hin2 w' hw2.1
            subst hw1; exact hw2.2
          rcases h2step c 1 2 z h12 hc0 hyz.1 hyz.2 with ⟨h10, _, _⟩
          exact absurd h10 (by decide)
    · rintro (huv | ⟨rfl, rfl⟩)
      · exact HReach.of_adj _ huv
      · exact hReach_monochromatic_iff.mpr ⟨0, .tail (b := (1 : Fin 7))
          (.single ⟨by decide, rfl⟩) ⟨by decide, rfl⟩⟩
  have h6K : (6 : Fin 7) ∈ K := by
    by_contra h6
    obtain ⟨v, _, hr⟩ := (isHAbsorbent_iff.mp habs) h6
    rw [hr_iff] at hr
    rcases hr with hadj | ⟨h60, _⟩
    · exact hno6 v hadj
    · exact absurd h60 (by decide)
  have h1K : (1 : Fin 7) ∉ K := fun h1 ↦
    (isHIndependent_iff.mp hind) h1 h6K (by decide)
      ((hr_iff 1 6).mpr (Or.inl (by dsimp [D, arcs]; decide)))
  by_cases h0K : (0 : Fin 7) ∈ K
  · have h5K : (5 : Fin 7) ∉ K := fun h5 ↦
      (isHIndependent_iff.mp hind) h5 h0K (by decide)
        ((hr_iff 5 0).mpr (Or.inl (by dsimp [D, arcs]; decide)))
    have h2K : (2 : Fin 7) ∉ K := fun h2 ↦
      (isHIndependent_iff.mp hind) h0K h2 (by decide) ((hr_iff 0 2).mpr (Or.inr ⟨rfl, rfl⟩))
    have h4K : (4 : Fin 7) ∈ K := by
      by_contra h4
      obtain ⟨w, hwK, hr⟩ := (isHAbsorbent_iff.mp habs) h4
      rw [hr_iff] at hr
      rcases hr with hadj | ⟨h40, _⟩
      · exact h5K ((hout4 w hadj) ▸ hwK)
      · exact absurd h40 (by decide)
    have h3K : (3 : Fin 7) ∉ K := fun h3 ↦
      (isHIndependent_iff.mp hind) h3 h4K (by decide)
        ((hr_iff 3 4).mpr (Or.inl (by dsimp [D, arcs]; decide)))
    obtain ⟨w, hwK, hr⟩ := (isHAbsorbent_iff.mp habs) h2K
    rw [hr_iff] at hr
    rcases hr with hadj | ⟨h20, _⟩
    · exact h3K ((hout2 w hadj) ▸ hwK)
    · exact absurd h20 (by decide)
  · have h2K : (2 : Fin 7) ∈ K := by
      obtain ⟨w, hwK, hr⟩ := (isHAbsorbent_iff.mp habs) h0K
      rw [hr_iff] at hr
      rcases hr with hadj | ⟨_, hw2⟩
      · exact (h1K ((hout0 w hadj) ▸ hwK)).elim
      · exact hw2 ▸ hwK
    have h5K : (5 : Fin 7) ∈ K := by
      by_contra h5
      obtain ⟨w, hwK, hr⟩ := (isHAbsorbent_iff.mp habs) h5
      rw [hr_iff] at hr
      rcases hr with hadj | ⟨h50, _⟩
      · exact h0K ((hout5 w hadj) ▸ hwK)
      · exact absurd h50 (by decide)
    have h4K : (4 : Fin 7) ∉ K := fun h4 ↦
      (isHIndependent_iff.mp hind) h4 h5K (by decide)
        ((hr_iff 4 5).mpr (Or.inl (by dsimp [D, arcs]; decide)))
    have h3K : (3 : Fin 7) ∈ K := by
      by_contra h3
      obtain ⟨w, hwK, hr⟩ := (isHAbsorbent_iff.mp habs) h3
      rw [hr_iff] at hr
      rcases hr with hadj | ⟨h30, _⟩
      · exact h4K ((hout3 w hadj) ▸ hwK)
      · exact absurd h30 (by decide)
    exact (isHIndependent_iff.mp hind) h2K h3K (by decide)
      ((hr_iff 2 3).mpr (Or.inl (by dsimp [D, arcs]; decide)))
where
  h2step (c : Fin 6) (x y w : Fin 7)
      (h1 : (⟨fun u v ↦ (u, v) ∈ ({(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0),
        (1, 6)} : Finset (Fin 7 × Fin 7))⟩ : Digraph (Fin 7)).Adj x y)
      (hc1 : (if (x, y) = (0, 1) then (0 : Fin 6) else if (x, y) = (1, 2) then 0 else
        if (x, y) = (2, 3) then 1 else if (x, y) = (3, 4) then 2 else
        if (x, y) = (4, 5) then 3 else if (x, y) = (5, 0) then 4 else 5) = c)
      (h2 : (⟨fun u v ↦ (u, v) ∈ ({(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0),
        (1, 6)} : Finset (Fin 7 × Fin 7))⟩ : Digraph (Fin 7)).Adj y w)
      (hc2 : (if (y, w) = (0, 1) then (0 : Fin 6) else if (y, w) = (1, 2) then 0 else
        if (y, w) = (2, 3) then 1 else if (y, w) = (3, 4) then 2 else
        if (y, w) = (4, 5) then 3 else if (y, w) = (5, 0) then 4 else 5) = c) :
      x = 0 ∧ y = 1 ∧ w = 2 := by
    change (x, y) ∈ ({(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (1, 6)} :
      Finset (Fin 7 × Fin 7)) at h1
    change (y, w) ∈ ({(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (1, 6)} :
      Finset (Fin 7 × Fin 7)) at h2
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
    decide +revert

/-- Standing-hypothesis non-vacuity witness for finite loopless connected oriented unicyclic
colored digraphs. -/
theorem nonempty_unique_directedCycle_witness :
    ∃ (V C : Type) (Dc : HColoredDigraph V C) (L : List V),
      Finite V ∧ Nonempty V ∧ Finite C ∧ Dc.digraph.IsLoopless ∧
      Dc.digraph.IsOriented ∧ Dc.digraph.toSimpleGraphInclusive.Connected ∧
      (∃ a b : V, Dc.digraph.Adj a b ∧ (a, b) ∈ cycleArcSet L ∧
        (Dc.digraph.toSimpleGraphInclusive.deleteEdges {s(a, b)}).IsTree) ∧
      Dc.digraph.IsDirectedCycle L ∧
      (∀ L' : List V, Dc.digraph.IsDirectedCycle L' → L' ~r L) := by
  obtain ⟨Dc, hloop, hori, hconn, htree, hcyc, huniq, _, _, _, _⟩ :=
    exists_counterexample_literal_uniciclo_outDegree_ne_one
  have h01 : Dc.digraph.Adj 0 1 := (List.isChain_cons_cons.mp hcyc.isChain).1
  exact ⟨Fin 5, Fin 5, Dc, [0, 1, 2], inferInstance, inferInstance, inferInstance, hloop, hori,
    hconn, ⟨0, 1, h01, mem_cycleArcSet_iff.mpr (by decide), htree⟩, hcyc, huniq⟩

/-- Case-2 refutation of the literal Corollary `uniciclo` (`main.tex:1220–1222`) when a vertex on
the unique directed cycle has `outDegree ≠ 1`. -/
theorem not_forall_uniciclo_of_outDegree_ne_one :
    ¬ ∀ (V C : Type) [Fintype V] [Finite C] [Nonempty V] (Dc : HColoredDigraph V C)
        (L : List V), Dc.digraph.IsLoopless → Dc.digraph.IsOriented →
        Dc.digraph.toSimpleGraphInclusive.Connected →
        (∃ a b : V, Dc.digraph.Adj a b ∧ (a, b) ∈ cycleArcSet L ∧
          (Dc.digraph.toSimpleGraphInclusive.deleteEdges {s(a, b)}).IsTree) →
        Dc.digraph.IsDirectedCycle L →
        (∀ L' : List V, Dc.digraph.IsDirectedCycle L' → L' ~r L) →
        (¬ ∀ v ∈ L, Dc.digraph.outDegree v = 1) →
        HasHKernel (monochromaticColorDigraph C) Dc := by
  intro hall
  obtain ⟨Dc, hloop, hori, hconn, htree, hcyc, huniq, _, _, _, hno⟩ :=
    exists_counterexample_literal_uniciclo_outDegree_ne_one
  have h01 : Dc.digraph.Adj 0 1 := (List.isChain_cons_cons.mp hcyc.isChain).1
  exact hno (hall (Fin 5) (Fin 5) Dc [0, 1, 2] hloop hori hconn
    ⟨0, 1, h01, mem_cycleArcSet_iff.mpr (by decide), htree⟩ hcyc huniq
    fun hall1 ↦ by have := hall1 0 (by simp); omega)

/-- Case-2 refutation of the literal Corollary `uniciclo` (`main.tex:1220–1222`) even when the
unique cycle is **even**, **non-heterochromatic**, and has a vertex of `outDegree ≠ 1`. -/
theorem not_forall_uniciclo_of_even_nonhetero :
    ¬ ∀ (V C : Type) [Fintype V] [Finite C] [Nonempty V] (Dc : HColoredDigraph V C)
        (L : List V), Dc.digraph.IsLoopless → Dc.digraph.IsOriented →
        Dc.digraph.toSimpleGraphInclusive.Connected →
        (∃ a b : V, Dc.digraph.Adj a b ∧ (a, b) ∈ cycleArcSet L ∧
          (Dc.digraph.toSimpleGraphInclusive.deleteEdges {s(a, b)}).IsTree) →
        Dc.digraph.IsDirectedCycle L →
        (∀ L' : List V, Dc.digraph.IsDirectedCycle L' → L' ~r L) →
        Even L.length → ¬ IsHeterochromatic Dc → (¬ ∀ v ∈ L, Dc.digraph.outDegree v = 1) →
        HasHKernel (monochromaticColorDigraph C) Dc := by
  intro hall
  obtain ⟨Dc, hloop, hori, hconn, htree, hcyc, huniq, hev, hnothet, _, hno⟩ :=
    exists_counterexample_literal_uniciclo_even_nonhetero
  have h01 : Dc.digraph.Adj 0 1 := (List.isChain_cons_cons.mp hcyc.isChain).1
  exact hno (hall (Fin 7) (Fin 6) Dc [0, 1, 2, 3, 4, 5] hloop hori hconn
    ⟨0, 1, h01, mem_cycleArcSet_iff.mpr (by decide), htree⟩ hcyc huniq hev hnothet
    fun hall1 ↦ by have := hall1 1 (by simp); omega)

end UniqueDirectedCycle

end Papers.arxiv_2312_16651
