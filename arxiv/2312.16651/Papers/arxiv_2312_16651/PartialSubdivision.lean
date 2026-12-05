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

public import Papers.arxiv_2312_16651.PartialSubdivisionWalks

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# $H$-Kernels in Partial $H$-Subdivisions, Bounds on $\kappa^H(D)$, and Repaired Step Lemma

This module formalizes the main $H$-kernel existence, uniqueness, and $\kappa^H(D)$ upper-bound
theorems from Section 2 of `arXiv:2312.16651v1` (*The kernel-subdivision number of a digraph*, by
Teresa I. Hoekstra-Mendoza, Miguel E. Licona-Velázquez, and Rocío Rojas-Monroy), together with the
repaired asymmetric-step lemma, all proved under standard Lean axioms. Boundary counterexamples
for the literal statements live in `PartialSubdivisionCounterexamples`.

## Main declarations

- `Papers.arxiv_2312_16651.PartialHSubdivision.hasKernel_partialAuxDigraph`,
  `Papers.arxiv_2312_16651.PartialHSubdivision.hasHKernel`,
  `Papers.arxiv_2312_16651.PartialHSubdivision.isAcyclic`,
  `Papers.arxiv_2312_16651.PartialHSubdivision.existsUnique_isHKernel`,
  `Papers.arxiv_2312_16651.PartialHSubdivision.admitsHKernelSubdivision_of_hasHKernel`,
  `Papers.arxiv_2312_16651.PartialHSubdivision.hKernelSubdivisionNumber_le_arcCount`,
  `Papers.arxiv_2312_16651.PartialHSubdivision.ehKernelSubdivisionNumber_le_arcEncard`
- `Papers.arxiv_2312_16651.FullHSubdivision.hasHKernel`,
  `Papers.arxiv_2312_16651.hKernelSubdivisionNumber_le_arcCount_of_exists_adj`,
  `Papers.arxiv_2312_16651.ehKernelSubdivisionNumber_le_arcEncard_of_exists_adj`
- `Papers.arxiv_2312_16651.PartialHSubdivision.exists_repaired_step_of_asym_seq`
- `Papers.arxiv_2312_16651.transGen_of_isHWalkFromTo`,
  `Papers.arxiv_2312_16651.hasHKernel_congr_equiv`,
  `Papers.arxiv_2312_16651.exists_prefix_first_of_isHWalkFromTo`

## Source correspondence

- `\label{Hsubdivision}` (lines 816–818, 1191): `FullHSubdivision.hasHKernel`.
- `\label{HRRsub}` (lines 820–822): `hKernelSubdivisionNumber_le_arcCount_of_exists_adj`,
  `ehKernelSubdivisionNumber_le_arcEncard_of_exists_adj`.
- `\label{5}` (lines 910–1014): `PartialHSubdivision.exists_repaired_step_of_asym_seq`.
- `\label{8}` (lines 1076–1094): `PartialHSubdivision.hasKernel_partialAuxDigraph`.
- `\label{9}` (lines 1098–1147): `PartialHSubdivision.hasHKernel`.
- `\label{obsnociclos}` (lines 1158–1160) and `\label{10}` (lines 1151–1185):
  `PartialHSubdivision.isAcyclic`, `PartialHSubdivision.existsUnique_isHKernel`.
- Unlabelled bound (lines 1187–1189): `PartialHSubdivision.hKernelSubdivisionNumber_le_arcCount`,
  `PartialHSubdivision.ehKernelSubdivisionNumber_le_arcEncard`.

## Formalization notes

See `PartialSubdivisionCounterexamples` for the three literal-statement counterexamples; the
repaired statements here are `FullHSubdivision.hasHKernel`,
`hKernelSubdivisionNumber_le_arcCount_of_exists_adj`,
`ehKernelSubdivisionNumber_le_arcEncard_of_exists_adj`, and
`PartialHSubdivision.exists_repaired_step_of_asym_seq`.
-/

public section

namespace Papers.arxiv_2312_16651

open Finset Function Relation

/-! ### Kernels in $D_R$, $H$-Kernels in $R_H^G(D)$, Uniqueness, and $\kappa^H$ Bounds -/

section MainKernelTheorems
variable {V C : Type*}

/-- **Existence of a kernel in the auxiliary digraph $D_R$**: if `Dc.digraph` has no infinite
outward path and every vertex of $R_H^G(D)$ has finite outgoing color set of cardinality at most
`k`, then `partialAuxDigraph R` admits a kernel. -/
theorem PartialHSubdivision.hasKernel_partialAuxDigraph {H : Digraph C}
    {Dc : HColoredDigraph V C} (R : PartialHSubdivision H Dc) {k : ℕ}
    (hno : ¬ HasInfiniteOutwardPath Dc.digraph)
    (hout : ∀ v : R.Vertex,
      (outColorSet R.toHColoredDigraph v).Finite ∧ (outColorSet R.toHColoredDigraph v).ncard ≤ k) :
    HasKernel (partialAuxDigraph R) := by
  refine hasKernel_of_quasiTrans_of_noAsymRay
    (fun a ha ↦ (partialAuxDigraph_adj R a a |>.mp ha).1 rfl)
    (fun a₁ a₂ a₃ hne h₁₂ h₂₃ ↦ partialAuxDigraph_adj R a₁ a₃ |>.mpr
      ⟨hne, R.hReach_trans_inr (partialAuxDigraph_adj R a₁ a₂ |>.mp h₁₂).2
        (partialAuxDigraph_adj R a₂ a₃ |>.mp h₂₃).2⟩) fun ⟨a, ha_inj, hasym⟩ ↦ ?_
  exact R.not_hasInfiniteOutwardPath hno (R.hasInfiniteOutwardPath_of_asym_seq hout ha_inj
    (fun i ↦ (partialAuxDigraph_adj R (a i) (a (i + 1)) |>.mp (hasym i).1).2)
    fun i hr ↦ (hasym i).2 (partialAuxDigraph_adj R (a (i + 1)) (a i) |>.mpr
      ⟨ha_inj.ne (Nat.succ_ne_self i), hr⟩))

/-- **Existence of an $H$-kernel by walks in $R_H^G(D)$**: if `Dc.digraph` has no infinite outward
path and every vertex of $R_H^G(D)$ has finite outgoing color set of cardinality at most `k`, then
$R_H^G(D)$ admits an $H$-kernel by walks. -/
theorem PartialHSubdivision.hasHKernel {H : Digraph C} {Dc : HColoredDigraph V C}
    (R : PartialHSubdivision H Dc) {k : ℕ} (hno : ¬ HasInfiniteOutwardPath Dc.digraph)
    (hout : ∀ v : R.Vertex,
      (outColorSet R.toHColoredDigraph v).Finite ∧ (outColorSet R.toHColoredDigraph v).ncard ≤ k) :
    HasHKernel H R.toHColoredDigraph := by
  obtain ⟨N₁, hN₁⟩ := hasKernel_iff.mp (R.hasKernel_partialAuxDigraph hno hout)
  obtain ⟨hN₁_ind, hN₁_abs⟩ := (partialAuxDigraph R).isKernelSet_iff_sdiff.mp hN₁
  let B : Set V := {w : V | ∀ y : R.Vertex, ¬ R.toHColoredDigraph.digraph.Adj (.inl w) y}
  let N₂ : Set ↥R.subdigraph.arcSet :=
    {a : ↥R.subdigraph.arcSet | a ∈ N₁ ∧ ∃ w ∈ B, HReach H R.toHColoredDigraph (.inr a) (.inl w)}
  let N : Set R.Vertex := (Sum.inl '' B) ∪ (Sum.inr '' (N₁ \ N₂))
  have hB_no_reach : ∀ w ∈ B, ∀ y : R.Vertex, ¬ HReach H R.toHColoredDigraph (.inl w) y := by
    intro w hw y hr; obtain ⟨W, hW⟩ := hReach_iff.mp hr
    obtain ⟨d, _, heq, _⟩ := exists_second_tail_of_isHWalkFromTo hW
    have hch := (isHWalk_iff.mp (isHWalkFromTo_iff.mp hW).1).2.1
    rw [heq] at hch; exact hw d (List.isChain_cons_cons.mp hch).1
  refine hasHKernel_iff.mpr ⟨N, isHKernel_iff.mpr
    ⟨isHIndependent_iff.mpr ?_, isHAbsorbent_iff.mpr ?_⟩⟩
  · rintro _ _ (⟨w₁, hw₁, rfl⟩ | ⟨a₁, ha₁, rfl⟩) (⟨w₂, hw₂, rfl⟩ | ⟨a₂, ha₂, rfl⟩) hne hr
    · exact hB_no_reach w₁ hw₁ (.inl w₂) hr
    · exact hB_no_reach w₁ hw₁ (.inr a₂) hr
    · exact ha₁.2 ⟨ha₁.1, w₂, hw₂, hr⟩
    · exact (partialAuxDigraph R).isIndepSet_iff.mp hN₁_ind ha₁.1 ha₂.1
        (partialAuxDigraph_adj R a₁ a₂ |>.mpr ⟨fun h ↦ hne (congrArg Sum.inr h), hr⟩)
  · have habs_inr : ∀ a : ↥R.subdigraph.arcSet, Sum.inr a ∉ N →
        ∃ y ∈ N, HReach H R.toHColoredDigraph (.inr a) y := fun a haN ↦ by
      by_cases haN₁ : a ∈ N₁
      · obtain ⟨_, w, hwB, haw⟩ : a ∈ N₂ := of_not_not fun h ↦ haN (Or.inr ⟨a, ⟨haN₁, h⟩, rfl⟩)
        exact ⟨.inl w, Or.inl ⟨w, hwB, rfl⟩, haw⟩
      · obtain ⟨a', ha'N₁, hadj⟩ := hN₁_abs a haN₁
        have haa' := (partialAuxDigraph_adj R a a' |>.mp hadj).2
        by_cases ha'N₂ : a' ∈ N₂
        · obtain ⟨_, w, hwB, ha'w⟩ := ha'N₂
          exact ⟨.inl w, Or.inl ⟨w, hwB, rfl⟩, R.hReach_trans_inr haa' ha'w⟩
        · exact ⟨.inr a', Or.inr ⟨a', ⟨ha'N₁, ha'N₂⟩, rfl⟩, haa'⟩
    rintro (u | a) huN
    · have huB : ¬ ∀ y : R.Vertex, ¬ R.toHColoredDigraph.digraph.Adj (.inl u) y :=
        fun h ↦ huN (Or.inl ⟨u, h, rfl⟩)
      push Not at huB
      obtain ⟨z, huz⟩ : ∃ z : ↥R.subdigraph.arcSet,
          R.toHColoredDigraph.digraph.Adj (.inl u) (.inr z) := by
        obtain ⟨v | e, hadj⟩ := huB
        · have huv : Dc.digraph.Adj u v := (R.adj_inl_inl u v |>.mp hadj).1
          have hnot_zero : ¬ ∀ w : V, ¬ R.subdigraph.Adj u w :=
            fun h0 ↦ (R.outDegree_zero_iff u |>.mp h0) v huv
          push Not at hnot_zero; obtain ⟨w, huw⟩ := hnot_zero
          exact ⟨⟨(u, w), huw⟩, R.adj_inl_inr u ⟨(u, w), huw⟩ |>.mpr rfl⟩
        · exact ⟨e, hadj⟩
      by_cases hzN : Sum.inr z ∈ N
      · exact ⟨.inr z, hzN, HReach.of_adj H huz⟩
      · obtain ⟨y, hyN, hzy⟩ := habs_inr z hzN
        exact ⟨y, hyN, R.hReach_trans_inr (HReach.of_adj H huz) hzy⟩
    · exact habs_inr a huN

/-- **Acyclicity preservation under partial subdivision**: if `Dc.digraph` is acyclic, then
$R_H^G(D)$ is acyclic. -/
theorem PartialHSubdivision.isAcyclic {H : Digraph C} {Dc : HColoredDigraph V C}
    (R : PartialHSubdivision H Dc) (hacyc : Dc.digraph.IsAcyclic) :
    R.toHColoredDigraph.digraph.IsAcyclic := by
  let proj : R.Vertex → V := fun x ↦ match x with | .inl u => u | .inr e => e.1.2
  have hstep_rt : ∀ {x y : R.Vertex}, R.toHColoredDigraph.digraph.Adj x y →
      ReflTransGen Dc.digraph.Adj (proj x) (proj y) := by
    rintro (u | e) (v | f) hadj
    · exact .single (R.adj_inl_inl u v |>.mp hadj).1
    · rw [R.adj_inl_inr u f |>.mp hadj]; exact .single (R.subdigraph_le f.2)
    · have hve := R.adj_inr_inl e v |>.mp hadj; subst hve; exact .refl
    · exact (R.adj_inr_inr e f hadj).elim
  have hrt : ∀ {x y : R.Vertex}, ReflTransGen R.toHColoredDigraph.digraph.Adj x y →
      ReflTransGen Dc.digraph.Adj (proj x) (proj y) := fun h ↦ by
    induction h with | refl => exact .refl | tail _ hadj ih => exact ih.trans (hstep_rt hadj)
  have hstep_inl : ∀ {u : V} {y : R.Vertex}, R.toHColoredDigraph.digraph.Adj (.inl u) y →
      Dc.digraph.Adj u (proj y) := by
    rintro u (v | f) hadj
    · exact (R.adj_inl_inl u v |>.mp hadj).1
    · rw [R.adj_inl_inr u f |>.mp hadj]; exact R.subdigraph_le f.2
  rintro (u | e) hxx
  · obtain ⟨y, huy, hyu⟩ := TransGen.head'_iff.mp hxx
    exact hacyc u (TransGen.head' (hstep_inl huy) (hrt hyu))
  · obtain ⟨v | f, hey, hye⟩ := TransGen.head'_iff.mp hxx
    · have hve := R.adj_inr_inl e v |>.mp hey; subst hve
      rcases reflTransGen_iff_eq_or_transGen.mp hye with heq | htr
      · nomatch heq
      · obtain ⟨z, hvz, hze⟩ := TransGen.head'_iff.mp htr
        exact hacyc e.1.2 (TransGen.head' (hstep_inl hvz) (hrt hze))
    · exact R.adj_inr_inr e f hey

/-- Every $H$-walk from `u` to `v` induces a non-empty directed walk (`Relation.TransGen`) from `u`
to `v` in `Dc.digraph`. -/
theorem transGen_of_isHWalkFromTo {W : Type*} {H : Digraph C} {Dc : HColoredDigraph W C}
    {L : List W} {u v : W} (hL : IsHWalkFromTo H Dc L u v) : TransGen Dc.digraph.Adj u v := by
  obtain ⟨hw, hhead, hlast⟩ := isHWalkFromTo_iff.mp hL
  obtain ⟨hlen, hch, -⟩ := isHWalk_iff.mp hw; clear hL hw
  induction L generalizing u with
  | nil => simp at hlen
  | cons x tl ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    rcases tl with _ | ⟨y, _ | ⟨z, rest⟩⟩
    · simp at hlen
    · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
      exact hlast ▸ .single (List.isChain_cons_cons.mp hch).1
    · exact .head (List.isChain_cons_cons.mp hch).1
        (ih rfl (by simpa using hlast) (by simp) (List.isChain_cons_cons.mp hch).2)

/-- **Uniqueness of the $H$-kernel in an acyclic partial subdivision**: if `Dc.digraph` is acyclic
and has no infinite outward path, and every vertex of $R_H^G(D)$ has finite outgoing color set of
cardinality at most `k`, then $R_H^G(D)$ admits a unique $H$-kernel by walks. -/
theorem PartialHSubdivision.existsUnique_isHKernel {H : Digraph C} {Dc : HColoredDigraph V C}
    (R : PartialHSubdivision H Dc) {k : ℕ} (hacyc : Dc.digraph.IsAcyclic)
    (hno : ¬ HasInfiniteOutwardPath Dc.digraph)
    (hout : ∀ v : R.Vertex,
      (outColorSet R.toHColoredDigraph v).Finite ∧ (outColorSet R.toHColoredDigraph v).ncard ≤ k) :
    ∃! N : Set R.Vertex, IsHKernel H R.toHColoredDigraph N := by
  obtain ⟨N₀, hN₀⟩ := hasHKernel_iff.mp (R.hasHKernel hno hout)
  refine ⟨N₀, hN₀, fun M hM ↦ ?_⟩
  have hR_acyc : R.toHColoredDigraph.digraph.IsAcyclic := R.isAcyclic hacyc
  have hsub : ∀ {A B : Set R.Vertex},
      IsHKernel H R.toHColoredDigraph A → IsHKernel H R.toHColoredDigraph B → A ⊆ B := by
    intro A B hA hB u₀ hu₀A; by_contra hu₀B
    obtain ⟨hA_ind, hA_abs⟩ := isHKernel_iff.mp hA; obtain ⟨hB_ind, hB_abs⟩ := isHKernel_iff.mp hB
    let S : Set R.Vertex := (A \ B) ∪ (B \ A)
    have hstep_S : ∀ x : ↥S, ∃ y : ↥S, TransGen R.toHColoredDigraph.digraph.Adj x.1 y.1 := by
      rintro ⟨x, hxAB | hxBA⟩
      · obtain ⟨y, hyB, hxy⟩ := isHAbsorbent_iff.mp hB_abs hxAB.2
        obtain ⟨W, hW⟩ := hReach_iff.mp hxy
        exact ⟨⟨y, Or.inr ⟨hyB, fun hyA ↦ isHIndependent_iff.mp hA_ind hxAB.1 hyA
          (fun heq ↦ hxAB.2 (heq ▸ hyB)) hxy⟩⟩, transGen_of_isHWalkFromTo hW⟩
      · obtain ⟨y, hyA, hxy⟩ := isHAbsorbent_iff.mp hA_abs hxBA.2
        obtain ⟨W, hW⟩ := hReach_iff.mp hxy
        exact ⟨⟨y, Or.inl ⟨hyA, fun hyB ↦ isHIndependent_iff.mp hB_ind hxBA.1 hyB
          (fun heq ↦ hxBA.2 (heq ▸ hyA)) hxy⟩⟩, transGen_of_isHWalkFromTo hW⟩
    let D' := R.toHColoredDigraph.digraph
    have hex_adj : ∀ z : R.Vertex, (∃ s : ↥S, ReflTransGen D'.Adj z s.1) →
        ∃ w : R.Vertex, D'.Adj z w ∧ ∃ s : ↥S, ReflTransGen D'.Adj w s.1 := by
      rintro z ⟨s, hzs⟩
      rcases reflTransGen_iff_eq_or_transGen.mp hzs with rfl | htr
      · obtain ⟨s', hss'⟩ := hstep_S s; obtain ⟨w, hzw, hws'⟩ := TransGen.head'_iff.mp hss'
        exact ⟨w, hzw, s', hws'⟩
      · obtain ⟨w, hzw, hws⟩ := TransGen.head'_iff.mp htr; exact ⟨w, hzw, s, hws⟩
    let T := {z : R.Vertex // ∃ s : ↥S, ReflTransGen D'.Adj z s.1}
    choose nextV hnext_adj hnext_rt using fun t : T ↦ hex_adj t.1 t.2
    let seqT : ℕ → T :=
      fun n ↦ Nat.rec ⟨u₀, ⟨u₀, Or.inl ⟨hu₀A, hu₀B⟩⟩, .refl⟩ (fun _ t ↦ ⟨nextV t, hnext_rt t⟩) n
    let f : ℕ → R.Vertex := fun n ↦ (seqT n).1
    have hf_adj : ∀ n : ℕ, D'.Adj (f n) (f (n + 1)) := fun n ↦ hnext_adj (seqT n)
    have hf_tr : ∀ {m n : ℕ}, m < n → TransGen D'.Adj (f m) (f n) := fun {m _} hlt ↦ by
      induction hlt with
      | refl => exact .single (hf_adj m)
      | @step k _ ih => exact ih.tail (hf_adj k)
    refine R.not_hasInfiniteOutwardPath hno
      (hasInfiniteOutwardPath_iff.mpr ⟨f, fun m n heq ↦ ?_, hf_adj⟩)
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact (hR_acyc.ne_of_transGen (hf_tr hlt) heq).elim
    · rfl
    · exact (hR_acyc.ne_of_transGen (hf_tr hgt) heq.symm).elim
  exact Set.Subset.antisymm (hsub hM hN₀) (hsub hN₀ hM)

private lemma hReach_map {W₁ W₂ : Type*} {H : Digraph C}
    {G₁ : HColoredDigraph W₁ C} {G₂ : HColoredDigraph W₂ C} (f : W₁ → W₂)
    (hf_adj : ∀ x y : W₁, G₁.digraph.Adj x y → G₂.digraph.Adj (f x) (f y))
    (hf_col : ∀ x y : W₁, G₁.digraph.Adj x y → G₁.color x y = G₂.color (f x) (f y))
    {u v : W₁} (hr : HReach H G₁ u v) : HReach H G₂ (f u) (f v) := by
  obtain ⟨L, hL⟩ := hReach_iff.mp hr; obtain ⟨hw, hhd, hlt⟩ := isHWalkFromTo_iff.mp hL
  obtain ⟨hlen, hch, hc⟩ := isHWalk_iff.mp hw
  have hmap : ∀ M : List W₁, M.IsChain G₁.digraph.Adj → IsHColorChain H G₁.color M →
      (M.map f).IsChain G₂.digraph.Adj ∧ IsHColorChain H G₂.color (M.map f) := by
    intro M; induction M with
    | nil => intro _ _; exact ⟨List.isChain_nil, isHColorChain_nil H _⟩
    | cons x tl ih =>
      rcases tl with _ | ⟨y, _ | ⟨z, rest⟩⟩
      · intro _ _; exact ⟨List.isChain_singleton _, isHColorChain_singleton H _ _⟩
      · exact fun h1 _ ↦ ⟨List.isChain_cons_cons.mpr ⟨hf_adj x y (List.isChain_cons_cons.mp h1).1,
          List.isChain_singleton _⟩, isHColorChain_pair H _ _ _⟩
      · intro h1 h2
        have hxy := (List.isChain_cons_cons.mp h1).1
        have hyz := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp h1).2).1
        obtain ⟨hc1, hc2⟩ := isHColorChain_cons_cons_cons H G₁.color x y z rest |>.mp h2
        obtain ⟨ih1, ih2⟩ := ih (List.isChain_cons_cons.mp h1).2 hc2
        exact ⟨List.isChain_cons_cons.mpr ⟨hf_adj x y hxy, ih1⟩,
          isHColorChain_cons_cons_cons H G₂.color (f x) (f y) (f z) (rest.map f) |>.mpr
            ⟨by rwa [← hf_col x y hxy, ← hf_col y z hyz], ih2⟩⟩
  obtain ⟨hm_ch, hm_col⟩ := hmap L hch hc
  refine hReach_iff.mpr ⟨L.map f, isHWalkFromTo_iff.mpr ⟨isHWalk_iff.mpr ⟨by simp [hlen],
    hm_ch, hm_col⟩, by simp [hhd], ?_⟩⟩
  rw [List.getLast?_map, hlt]; rfl

/-- Existence of an $H$-kernel by walks is preserved under color-preserving digraph
isomorphisms `e : W₁ ≃ W₂`. -/
theorem hasHKernel_congr_equiv {W₁ W₂ : Type*} {H : Digraph C}
    {Dc₁ : HColoredDigraph W₁ C} {Dc₂ : HColoredDigraph W₂ C} (e : W₁ ≃ W₂)
    (hadj : ∀ x y : W₁, Dc₁.digraph.Adj x y ↔ Dc₂.digraph.Adj (e x) (e y))
    (hcol : ∀ x y : W₁, Dc₁.digraph.Adj x y → Dc₁.color x y = Dc₂.color (e x) (e y)) :
    HasHKernel H Dc₁ ↔ HasHKernel H Dc₂ := by
  have hr_iff : ∀ u v : W₁, HReach H Dc₁ u v ↔ HReach H Dc₂ (e u) (e v) := fun u v ↦ by
    refine ⟨hReach_map e (fun x y ↦ (hadj x y).mp) hcol, fun h ↦ ?_⟩
    have hinv := hReach_map (G₁ := Dc₂) (G₂ := Dc₁) e.symm
      (fun x y hxy ↦ (hadj (e.symm x) (e.symm y)).mpr (by simpa using hxy))
      (fun x y hxy ↦ by
        have h1 := hcol (e.symm x) (e.symm y)
          ((hadj (e.symm x) (e.symm y)).mpr (by simpa using hxy))
        simpa using h1.symm) h
    simpa using hinv
  simp only [hasHKernel_iff, isHKernel_iff, isHIndependent_iff, isHAbsorbent_iff]
  refine ⟨fun ⟨N, hind, habs⟩ ↦ ⟨e '' N, ?_, ?_⟩, fun ⟨N, hind, habs⟩ ↦ ⟨e.symm '' N, ?_, ?_⟩⟩
  · rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ hne hr
    exact hind hu hv (fun h ↦ hne (congrArg e h)) ((hr_iff u v).mpr hr)
  · intro w hw; obtain ⟨v, hv, hr⟩ := habs fun h ↦ hw ⟨e.symm w, h, e.apply_symm_apply w⟩
    exact ⟨e v, ⟨v, hv, rfl⟩, by simpa using (hr_iff (e.symm w) v).mp hr⟩
  · rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ hne hr
    exact hind hu hv (fun h ↦ hne (congrArg e.symm h)) (by simpa using (hr_iff _ _).mp hr)
  · intro u hu; obtain ⟨w, hw, hr⟩ := habs fun h ↦ hu ⟨e u, h, e.symm_apply_apply u⟩
    exact ⟨e.symm w, ⟨w, hw, rfl⟩, (hr_iff u (e.symm w)).mpr (by simpa using hr)⟩

/-- Every partial $H$-subdivision `R : PartialHSubdivision H Dc` having an $H$-kernel witnesses
`AdmitsHKernelSubdivision H Dc R.subdigraph.arcSet`. -/
theorem PartialHSubdivision.admitsHKernelSubdivision_of_hasHKernel {H : Digraph C}
    {Dc : HColoredDigraph V C} (R : PartialHSubdivision H Dc)
    (hK : HasHKernel H R.toHColoredDigraph) :
    AdmitsHKernelSubdivision H Dc R.subdigraph.arcSet := by
  let eArc : ↥R.subdigraph.arcSet ≃ ↥(R.subdigraph.arcSet ∩ Dc.digraph.arcSet) :=
    ⟨fun a ↦ ⟨a.1, ⟨a.2, R.subdigraph_le a.2⟩⟩, fun a ↦ ⟨a.1, a.2.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [admitsHKernelSubdivision_def]
  refine ⟨fun a ↦ R.firstColor (eArc.symm a), fun a ↦ R.secondColor (eArc.symm a),
    fun a ↦ R.adj_color (eArc.symm a),
    (hasHKernel_congr_equiv (Equiv.sumCongr (Equiv.refl V) eArc) ?_ ?_).mp hK⟩
  · rintro (u | a) (v | b) <;> simp [eArc, Digraph.mem_arcSet_iff]
  · rintro (u | a) (v | b) hadj
    · exact R.color_inl_inl u v
    · exact R.color_inl_inr u b
    · exact R.color_inr_inl a v
    · exact (R.adj_inr_inr a b hadj).elim

/-- **Upper bound on $\kappa^H(D)$ via a partial $H$-subdivision**: on any finite vertex type
`[Fintype V]`, for every partial $H$-subdivision `R : PartialHSubdivision H Dc`,
$0 \le \kappa^H(D) \le |A(G)|$. -/
theorem PartialHSubdivision.hKernelSubdivisionNumber_le_arcCount [Fintype V]
    {H : Digraph C} {Dc : HColoredDigraph V C} (R : PartialHSubdivision H Dc) :
    0 ≤ hKernelSubdivisionNumber H Dc ∧ hKernelSubdivisionNumber H Dc ≤ R.subdigraph.arcCount := by
  classical
  refine ⟨Nat.zero_le _, ?_⟩
  have hfin_arc : R.subdigraph.arcSet.Finite := Set.toFinite _
  have _ : Finite ↥R.subdigraph.arcSet := hfin_arc.to_subtype
  let _ : Fintype R.Vertex := Fintype.ofFinite R.Vertex
  have hout : ∀ v : R.Vertex, (outColorSet R.toHColoredDigraph v).Finite ∧
      (outColorSet R.toHColoredDigraph v).ncard ≤ Fintype.card R.Vertex := fun v ↦ by
    let fn : R.Vertex → C := fun w ↦ R.toHColoredDigraph.color v w
    have hsub : outColorSet R.toHColoredDigraph v ⊆ fn '' Set.univ := fun b hb ↦ by
      obtain ⟨w, _, hcol⟩ := mem_outColorSet_iff.mp hb; exact ⟨w, Set.mem_univ w, hcol⟩
    have hfin_img : (fn '' Set.univ).Finite := (Set.toFinite Set.univ).image fn
    exact ⟨hfin_img.subset hsub, (Set.ncard_le_ncard hsub hfin_img).trans
      ((Set.ncard_image_le (Set.toFinite Set.univ)).trans_eq
        (Set.ncard_univ R.Vertex |>.trans Nat.card_eq_fintype_card))⟩
  have hadm := R.admitsHKernelSubdivision_of_hasHKernel
    (R.hasHKernel (not_hasInfiniteOutwardPath_of_finite Dc.digraph) hout)
  let Λ : Finset (V × V) := hfin_arc.toFinset
  have hset : (Λ : Set (V × V)) = R.subdigraph.arcSet := hfin_arc.coe_toFinset
  have hle := hKernelSubdivisionNumber_le_card
    (fun e he ↦ R.subdigraph_le (hfin_arc.mem_toFinset.mp he)) (hset.symm ▸ hadm)
  have hcard : Λ.card = R.subdigraph.arcCount := by
    rw [Digraph.arcCount_def, ← Set.ncard_coe_finset Λ, hset]
  exact hle.trans_eq hcard

/-- **Upper bound on $\kappa^H(D)$ in `ℕ∞` via a partial $H$-subdivision (possibly infinite)**:
if `Dc.digraph` has no infinite outward path and every vertex of $R_H^G(D)$ has finite outgoing
color set of cardinality at most `k`, then $0 \le \kappa^H(D) \le |A(G)|$ in `ℕ∞`. -/
theorem PartialHSubdivision.ehKernelSubdivisionNumber_le_arcEncard
    {H : Digraph C} {Dc : HColoredDigraph V C} (R : PartialHSubdivision H Dc) {k : ℕ}
    (hno : ¬ HasInfiniteOutwardPath Dc.digraph)
    (hout : ∀ v : R.Vertex,
      (outColorSet R.toHColoredDigraph v).Finite ∧ (outColorSet R.toHColoredDigraph v).ncard ≤ k) :
    0 ≤ ehKernelSubdivisionNumber H Dc ∧
      ehKernelSubdivisionNumber H Dc ≤ R.subdigraph.arcSet.encard :=
  ⟨bot_le, ehKernelSubdivisionNumber_le_encard (fun _ h ↦ R.subdigraph_le h)
    (R.admitsHKernelSubdivision_of_hasHKernel (R.hasHKernel hno hout))⟩

/-- **Repaired full $H$-subdivision $H$-kernel theorem**: if `Dc.digraph` has no infinite outward
path and every vertex of the full $H$-subdivision $S_H(D)$ has finite outgoing color set of
cardinality at most `k`, then $S_H(D)$ admits an $H$-kernel by walks. -/
theorem FullHSubdivision.hasHKernel {H : Digraph C} {Dc : HColoredDigraph V C}
    (S : FullHSubdivision H Dc) {k : ℕ} (hno : ¬ HasInfiniteOutwardPath Dc.digraph)
    (hout : ∀ v : V ⊕ ↥Dc.digraph.arcSet,
      (outColorSet S.toHColoredDigraph v).Finite ∧
      (outColorSet S.toHColoredDigraph v).ncard ≤ k) :
    HasHKernel H S.toHColoredDigraph :=
  S.toPartialHSubdivision.hasHKernel hno hout

private lemma fullHSubdivision_const_outColorSet_le {H : Digraph C} (Dc : HColoredDigraph V C)
    {c₁ c₂ : C} (hc : H.Adj c₁ c₂) :
    let S : FullHSubdivision H Dc := ⟨fun _ ↦ c₁, fun _ ↦ c₂, fun _ ↦ hc⟩
    ∀ v : S.toPartialHSubdivision.Vertex,
      (outColorSet S.toPartialHSubdivision.toHColoredDigraph v).Finite ∧
      (outColorSet S.toPartialHSubdivision.toHColoredDigraph v).ncard ≤ 2 := by
  intro S v
  let R := S.toPartialHSubdivision
  have hsub : outColorSet R.toHColoredDigraph v ⊆ ({c₁, c₂} : Set C) := fun b hb ↦ by
    obtain ⟨w, hadj, rfl⟩ := mem_outColorSet_iff.mp hb
    rcases v with u | e <;> rcases w with z | f
    · exact ((R.adj_inl_inl u z |>.mp hadj).2 (R.adj_inl_inl u z |>.mp hadj).1).elim
    · rw [R.color_inl_inr]; exact Set.mem_insert c₁ {c₂}
    · rw [R.color_inr_inl]; exact Set.mem_insert_of_mem c₁ rfl
    · exact (R.adj_inr_inr e f hadj).elim
  have hfin2 : ({c₁, c₂} : Set C).Finite := Set.toFinite _
  exact ⟨hfin2.subset hsub, (Set.ncard_le_ncard hsub hfin2).trans
    ((Set.ncard_insert_le c₁ {c₂}).trans (by simp))⟩

/-- **Repaired general upper bound on $\kappa^H(D)$**: on any finite vertex type `[Fintype V]`, if
`H` has at least one arc `(c₁, c₂)`, then `Dc.digraph.arcSet` admits an $H$-subdivision with an
$H$-kernel, and $0 \le \kappa^H(D) \le |A(D)|$. -/
theorem hKernelSubdivisionNumber_le_arcCount_of_exists_adj [Fintype V]
    {H : Digraph C} (Dc : HColoredDigraph V C) (hH : ∃ c₁ c₂ : C, H.Adj c₁ c₂) :
    AdmitsHKernelSubdivision H Dc Dc.digraph.arcSet ∧
      0 ≤ hKernelSubdivisionNumber H Dc ∧ hKernelSubdivisionNumber H Dc ≤ Dc.digraph.arcCount := by
  obtain ⟨c₁, c₂, hc⟩ := hH
  let S : FullHSubdivision H Dc := ⟨fun _ ↦ c₁, fun _ ↦ c₂, fun _ ↦ hc⟩
  let R := S.toPartialHSubdivision
  have hout := fullHSubdivision_const_outColorSet_le Dc hc
  exact ⟨R.admitsHKernelSubdivision_of_hasHKernel
    (R.hasHKernel (not_hasInfiniteOutwardPath_of_finite Dc.digraph) hout),
    R.hKernelSubdivisionNumber_le_arcCount⟩

/-- **Repaired general upper bound on $\kappa^H(D)$ in `ℕ∞` (possibly infinite digraphs)**: if
`Dc.digraph` has no infinite outward path and `H` has at least one arc `(c₁, c₂)`, then
`Dc.digraph.arcSet` admits an $H$-subdivision with an $H$-kernel, and
$0 \le \kappa^H(D) \le |A(D)|$ in `ℕ∞`. -/
theorem ehKernelSubdivisionNumber_le_arcEncard_of_exists_adj
    {H : Digraph C} (Dc : HColoredDigraph V C)
    (hno : ¬ HasInfiniteOutwardPath Dc.digraph)
    (hH : ∃ c₁ c₂ : C, H.Adj c₁ c₂) :
    AdmitsHKernelSubdivision H Dc Dc.digraph.arcSet ∧
      0 ≤ ehKernelSubdivisionNumber H Dc ∧
      ehKernelSubdivisionNumber H Dc ≤ Dc.digraph.arcSet.encard := by
  obtain ⟨c₁, c₂, hc⟩ := hH
  let S : FullHSubdivision H Dc := ⟨fun _ ↦ c₁, fun _ ↦ c₂, fun _ ↦ hc⟩
  let R := S.toPartialHSubdivision
  have hout := fullHSubdivision_const_outColorSet_le Dc hc
  exact ⟨R.admitsHKernelSubdivision_of_hasHKernel (R.hasHKernel hno hout),
    R.ehKernelSubdivisionNumber_le_arcEncard hno hout⟩

end MainKernelTheorems

/-! ### Repaired Asymmetric-Sequence Step Lemma -/

section RepairedAsymmetricStep
variable {V C : Type*}

/-- Given an $H$-walk `L` from `u` to `v` with `¬ Q u` and some vertex of `L` satisfying `Q`,
`L` splits at its first vertex `y` satisfying `Q`, with prefix walk `pref ++ [y]` avoiding `Q`. -/
theorem exists_prefix_first_of_isHWalkFromTo {W : Type*} {H : Digraph C}
    {Dc : HColoredDigraph W C} {L : List W} {u v : W} (hL : IsHWalkFromTo H Dc L u v)
    {Q : W → Prop} (hQu : ¬ Q u) (hex : ∃ z ∈ L, Q z) :
    ∃ (y : W) (pref suff : List W), L = pref ++ y :: suff ∧ Q y ∧
      IsHWalkFromTo H Dc (pref ++ [y]) u y ∧ ∀ z ∈ pref, ¬ Q z := by
  classical
  induction L generalizing u with
  | nil => obtain ⟨_, hz, _⟩ := hex; simp at hz
  | cons x tail ih =>
    obtain ⟨hw, hhd, hlt⟩ := isHWalkFromTo_iff.mp hL
    simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
    obtain ⟨hlen, hch, hcol⟩ := isHWalk_iff.mp hw
    rcases tail with _ | ⟨z, rest⟩
    · simp at hlen
    · have hxz := (List.isChain_cons_cons.mp hch).1
      by_cases hQz : Q z
      · exact ⟨z, [x], rest, rfl, hQz, isHWalkFromTo_pair H hxz,
          fun w hw ↦ (List.mem_singleton.mp hw) ▸ hQu⟩
      · rcases rest with _ | ⟨w, tl⟩
        · obtain ⟨q, hq_mem, hQq⟩ := hex
          exact (List.mem_cons.mp hq_mem).elim (fun h ↦ (hQu (h ▸ hQq)).elim)
            fun h ↦ (hQz ((List.mem_singleton.mp h) ▸ hQq)).elim
        · obtain ⟨hc_xzw, hcol_sub⟩ := isHColorChain_cons_cons_cons H Dc.color x z w tl |>.mp hcol
          obtain ⟨q, hq_mem, hQq⟩ := hex
          obtain ⟨y, pref', suff', heq, hQy, hw', hno'⟩ := ih
            (isHWalkFromTo_iff.mpr ⟨isHWalk_iff.mpr ⟨by simp, (List.isChain_cons_cons.mp hch).2,
              hcol_sub⟩, rfl, by simpa using hlt⟩) hQz
            ⟨q, (List.mem_cons.mp hq_mem).resolve_left fun h ↦ hQu (h ▸ hQq), hQq⟩
          refine ⟨y, x :: pref', suff', by simp [heq], hQy, ?_,
            fun q' hq' ↦ (List.mem_cons.mp hq').elim (fun h ↦ h ▸ hQu) (hno' q')⟩
          obtain ⟨hw'_wk, hw'_hd, hw'_lt⟩ := isHWalkFromTo_iff.mp hw'
          obtain ⟨_, hw'_ch, hw'_col⟩ := isHWalk_iff.mp hw'_wk
          rcases pref' with _ | ⟨a₁, r'⟩
          · injection heq with hzy; exact (hQz (hzy ▸ hQy)).elim
          · simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hw'_hd
            subst hw'_hd
            injection heq with _ h2
            exact isHWalkFromTo_iff.mpr ⟨isHWalk_iff.mpr ⟨by simp, List.isChain_cons_cons.mpr
              ⟨hxz, hw'_ch⟩, isHColorChain_cons_cons_iff H Dc.color x a₁ (r' ++ [y]) |>.mpr
                ⟨by rcases r' <;> injection h2 with hw_eq <;>
                      subst hw_eq <;> simpa using hc_xzw,
                  hw'_col⟩⟩, rfl, by simpa using hw'_lt⟩

private lemma exists_suffix_of_isHWalkFromTo {W : Type*} {H : Digraph C}
    {Dc : HColoredDigraph W C} {L : List W} {u v y : W}
    (hL : IsHWalkFromTo H Dc L u v) (hy : y ∈ L) (hyv : y ≠ v) :
    ∃ (pref L₂ : List W), L = pref ++ L₂ ∧ IsHWalkFromTo H Dc L₂ y v := by
  induction L generalizing u with
  | nil => simp at hy
  | cons x tail ih =>
    obtain ⟨hw, hhd, hlt⟩ := isHWalkFromTo_iff.mp hL
    simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
    by_cases hxy : x = y
    · exact ⟨[], x :: tail, rfl, hxy ▸ hL⟩
    · obtain ⟨hlen, hch, hcol⟩ := isHWalk_iff.mp hw
      rcases tail with _ | ⟨z, _ | ⟨w, tl⟩⟩
      · simp at hlen
      · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlt
        subst hlt
        exact (hyv (List.mem_singleton.mp ((List.mem_cons.mp hy).resolve_left (Ne.symm hxy)))).elim
      · obtain ⟨_, hcol_sub⟩ := isHColorChain_cons_cons_cons H Dc.color x z w tl |>.mp hcol
        obtain ⟨pref', L₂, heq, hL₂⟩ := ih
          (isHWalkFromTo_iff.mpr ⟨isHWalk_iff.mpr ⟨by simp, (List.isChain_cons_cons.mp hch).2,
            hcol_sub⟩, rfl, by simpa using hlt⟩)
          ((List.mem_cons.mp hy).resolve_left (Ne.symm hxy))
        exact ⟨x :: pref', L₂, by simp [heq], hL₂⟩

private lemma exists_nodup_path_of_chain {W : Type*} {r : W → W → Prop} {M : List W} {s t : W}
    (hch : M.IsChain r) (hhd : M.head? = some s) (hlt : M.getLast? = some t) (hne : s ≠ t) :
    ∃ P : List W, P.Nodup ∧ 2 ≤ P.length ∧ P.IsChain r ∧
      P.head? = some s ∧ P.getLast? = some t ∧ ∀ z ∈ P, z ∈ M := by
  classical
  have hdrop : ∀ (a₀ : W) (L : List W), a₀ ≠ t → L.Nodup → L.IsChain r →
      L.getLast? = some t → a₀ ∈ L →
      ∃ Q : List W, Q.Nodup ∧ 2 ≤ Q.length ∧ Q.IsChain r ∧
        Q.head? = some a₀ ∧ Q.getLast? = some t ∧ ∀ z ∈ Q, z ∈ L := by
    intro a₀ L ha₀t; induction L with
    | nil => intro _ _ _ hs; simp at hs
    | cons a tl ih =>
      intro hnd hchL hltL hsL
      by_cases has : a = a₀
      · subst has; rcases tl with _ | ⟨b, rest⟩
        · simp only [List.getLast?_singleton, Option.some.injEq] at hltL; exact (ha₀t hltL).elim
        · exact ⟨a :: b :: rest, hnd, by simp, hchL, rfl, hltL, fun _ h ↦ h⟩
      · have hstl : a₀ ∈ tl := (List.mem_cons.mp hsL).resolve_left (Ne.symm has)
        rcases tl with _ | ⟨b, rest⟩
        · simp at hstl
        · obtain ⟨Q, hQ1, hQ2, hQ3, hQ4, hQ5, hQ6⟩ := ih (List.nodup_cons.mp hnd).2
            (List.isChain_cons_cons.mp hchL).2 (by simpa using hltL) hstl
          exact ⟨Q, hQ1, hQ2, hQ3, hQ4, hQ5, fun z hz ↦ List.mem_cons_of_mem a (hQ6 z hz)⟩
  induction M generalizing s with
  | nil => simp at hhd
  | cons x tl ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
    rcases tl with _ | ⟨y, rest⟩
    · simp only [List.getLast?_singleton, Option.some.injEq] at hlt; exact (hne hlt).elim
    · have hxy := (List.isChain_cons_cons.mp hch).1
      by_cases hyt : y = t
      · subst hyt
        exact ⟨[x, y], List.nodup_cons.mpr ⟨by simpa using hne, List.nodup_singleton y⟩,
          by simp, List.isChain_cons_cons.mpr ⟨hxy, List.isChain_singleton y⟩, rfl, rfl,
          fun _ hz ↦ by simp only [List.mem_cons] at hz ⊢; tauto⟩
      · rcases rest with _ | ⟨z, rest'⟩
        · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlt
          exact (hyt hlt).elim
        · obtain ⟨P', hnd', _, hch', hhd', hlt', hsub'⟩ :=
            ih (List.isChain_cons_cons.mp hch).2 rfl (by simpa using hlt) hyt
          by_cases hxP : x ∈ P'
          · obtain ⟨Q, hQ1, hQ2, hQ3, hQ4, hQ5, hQ6⟩ := hdrop x P' hne hnd' hch' hlt' hxP
            exact ⟨Q, hQ1, hQ2, hQ3, hQ4, hQ5,
              fun w hw ↦ List.mem_cons_of_mem x (hsub' w (hQ6 w hw))⟩
          · rcases P' with _ | ⟨p₀, ptl⟩
            · simp at hhd'
            · simp only [List.head?_cons, Option.some.injEq] at hhd'; subst hhd'
              exact ⟨x :: p₀ :: ptl, List.nodup_cons.mpr ⟨hxP, hnd'⟩, by simp,
                List.isChain_cons_cons.mpr ⟨hxy, hch'⟩, rfl, by simpa using hlt',
                fun w hw ↦ (List.mem_cons.mp hw).elim (fun h ↦ by simp [h])
                  fun h ↦ List.mem_cons_of_mem x (hsub' w h)⟩

/-- **Repaired asymmetric-sequence step lemma**: given an injective sequence
`a : ℕ → ↥R.subdigraph.arcSet` of subdivided arcs in $R_H^G(D)$ (with outgoing color sets of size
at most `k`), $H$-walks `W i` from `a i` to `a (i + 1)`, and no backward $H$-reachability, there
exist the first vertex `y ∈ W 0` reappearing in `⋃_{j ≥ 1} W j`, its last-visit index `lam ≥ 1`, a
suffix $H$-walk `W_hat` of `W lam` from `y` to `.inr (a (lam + 1))` whose first subdivided-arc
vertex is `.inr x`, a simple directed path `P` from `.inr (a 0)` to `.inr x`, a shifted injective
sequence `b` (`b 0 = x`, `b (m + 1) = a (lam + m + 2)`), and $H$-walks `W' m` satisfying all
repaired properties (including `¬ HReach (.inr (a (lam + 2))) (.inr x)` and disjointness of `P`
from `W'` whenever `y = .inr x`). -/
theorem PartialHSubdivision.exists_repaired_step_of_asym_seq {H : Digraph C}
    {Dc : HColoredDigraph V C} (R : PartialHSubdivision H Dc) {k : ℕ}
    (hout : ∀ v : R.Vertex,
      (outColorSet R.toHColoredDigraph v).Finite ∧ (outColorSet R.toHColoredDigraph v).ncard ≤ k)
    {a : ℕ → ↥R.subdigraph.arcSet} (ha_inj : Function.Injective a) {W : ℕ → List R.Vertex}
    (hW : ∀ i : ℕ, IsHWalkFromTo H R.toHColoredDigraph (W i) (.inr (a i)) (.inr (a (i + 1))))
    (hno_back : ∀ i : ℕ, ¬ HReach H R.toHColoredDigraph (.inr (a (i + 1))) (.inr (a i))) :
    ∃ (y : R.Vertex) (P W_hat : List R.Vertex) (lam : ℕ) (x : ↥R.subdigraph.arcSet)
      (b : ℕ → ↥R.subdigraph.arcSet) (W' : ℕ → List R.Vertex),
      1 ≤ lam ∧ y ∈ W 0 ∧ y ∈ W lam ∧ (∀ j : ℕ, lam < j → y ∉ W j) ∧
      (.inr x : R.Vertex) ∈ W lam ∧
      IsHWalkFromTo H R.toHColoredDigraph W_hat y (.inr (a (lam + 1))) ∧ (∀ z ∈ W_hat, z ∈ W lam) ∧
      (∃ pref suff : List R.Vertex, W_hat = pref ++ .inr x :: suff ∧
        ∀ z ∈ pref, ∀ e : ↥R.subdigraph.arcSet, z ≠ .inr e) ∧
      P.Nodup ∧ 2 ≤ P.length ∧ P.IsChain R.toHColoredDigraph.digraph.Adj ∧
      P.head? = some (.inr (a 0)) ∧ P.getLast? = some (.inr x) ∧
      ¬ HReach H R.toHColoredDigraph (.inr (a (lam + 2))) (.inr x) ∧
      HReach H R.toHColoredDigraph (.inr x) (.inr (a (lam + 2))) ∧
      (∀ n : ℕ, 2 ≤ n → (.inr x : R.Vertex) ∉ W (lam + n)) ∧
      b 0 = x ∧ (∀ m : ℕ, b (m + 1) = a (lam + m + 2)) ∧ Function.Injective b ∧
      (∀ m : ℕ, IsHWalkFromTo H R.toHColoredDigraph (W' m) (.inr (b m)) (.inr (b (m + 1))) ∧
        ¬ HReach H R.toHColoredDigraph (.inr (b (m + 1))) (.inr (b m))) ∧
      (y = .inr x → (∀ z : R.Vertex, (z ∈ P ∧ z ∈ W' 0) ↔ z = .inr x) ∧
        ∀ m : ℕ, 1 ≤ m → ∀ z ∈ P, z ∉ W' m) := by
  classical
  have hhead_mem : ∀ i : ℕ, (.inr (a i) : R.Vertex) ∈ W i := fun i ↦
    List.mem_of_head? (isHWalkFromTo_iff.mp (hW i)).2.1
  have hlast_mem : ∀ i : ℕ, (.inr (a (i + 1)) : R.Vertex) ∈ W i := fun i ↦
    List.mem_of_getLast? (isHWalkFromTo_iff.mp (hW i)).2.2
  have hreach_step : ∀ i : ℕ, HReach H R.toHColoredDigraph (.inr (a i)) (.inr (a (i + 1))) :=
    fun i ↦ hReach_iff.mpr ⟨W i, hW i⟩
  have hreach_range : ∀ {s t : ℕ}, s < t →
      HReach H R.toHColoredDigraph (.inr (a s)) (.inr (a t)) := fun {s _} hst ↦ by
    induction hst with
    | refl => exact hreach_step s
    | @step k _ ih => exact R.hReach_trans_inr ih (hreach_step k)
  have ha0_not_mem : ∀ j : ℕ, 1 ≤ j → (.inr (a 0) : R.Vertex) ∉ W j := fun j hj hmem ↦ by
    obtain ⟨_, _, _, _, rfl, hw_ja0, _⟩ := exists_prefix_first_of_isHWalkFromTo (hW j)
      (Q := fun z ↦ z = .inr (a 0)) (fun h ↦ (by omega : j ≠ 0) (ha_inj (Sum.inr.inj h)))
      ⟨.inr (a 0), hmem, rfl⟩
    rcases eq_or_lt_of_le hj with rfl | hgt
    · exact hno_back 0 (hReach_iff.mpr ⟨_, hw_ja0⟩)
    · exact hno_back 0 (R.hReach_trans_inr (hreach_range hgt) (hReach_iff.mpr ⟨_, hw_ja0⟩))
  let Q_later : R.Vertex → Prop := fun z ↦ ∃ j : ℕ, 1 ≤ j ∧ z ∈ W j
  have hQa0 : ¬ Q_later (.inr (a 0)) := fun ⟨j, hj, hm⟩ ↦ ha0_not_mem j hj hm
  obtain ⟨y, pref₀, suff₀, heq₀, ⟨j₁, hj₁, hy_j₁⟩, hw_0y, hpref₀_no⟩ :=
    exists_prefix_first_of_isHWalkFromTo (hW 0) hQa0
      ⟨.inr (a 1), hlast_mem 0, 1, le_rfl, hhead_mem 1⟩
  have hbdd_y : BddAbove {j : ℕ | y ∈ W j} :=
    (R.finite_walk_mem_of_asym_seq hout ha_inj hW hno_back y).bddAbove
  let lam : ℕ := sSup {j : ℕ | y ∈ W j}
  have hy_Wlam : y ∈ W lam := Nat.sSup_mem ⟨j₁, hy_j₁⟩ hbdd_y
  have hlam_ge : 1 ≤ lam := hj₁.trans (le_csSup hbdd_y hy_j₁)
  have hy_gt : ∀ j : ℕ, lam < j → y ∉ W j := fun j hj hm ↦ not_lt_of_ge (le_csSup hbdd_y hm) hj
  obtain ⟨pref_lam, W_hat, heq_lam, hw_hat⟩ := exists_suffix_of_isHWalkFromTo (hW lam) hy_Wlam
    (fun h ↦ hy_gt (lam + 1) (Nat.lt_succ_self lam) (h ▸ hhead_mem (lam + 1)))
  have hW_hat_sub : ∀ z ∈ W_hat, z ∈ W lam := fun z hz ↦ by
    rw [heq_lam]; exact List.mem_append_right _ hz
  let isInr : R.Vertex → Prop := fun z ↦ ∃ e : ↥R.subdigraph.arcSet, z = .inr e
  have hstep_x : ∃ (x : ↥R.subdigraph.arcSet) (pref_x suff_x P : List R.Vertex),
      W_hat = pref_x ++ .inr x :: suff_x ∧
      (∀ z ∈ pref_x, ∀ e : ↥R.subdigraph.arcSet, z ≠ .inr e) ∧
      P.Nodup ∧ 2 ≤ P.length ∧ P.IsChain R.toHColoredDigraph.digraph.Adj ∧
      P.head? = some (.inr (a 0)) ∧ P.getLast? = some (.inr x) ∧
      (y = .inr x → ∀ z ∈ P, z ≠ .inr x → ¬ Q_later z) := by
    by_cases hy_inr : isInr y
    · obtain ⟨x, rfl⟩ := hy_inr
      obtain ⟨d, tl_hat, heq_hat, _⟩ := exists_second_tail_of_isHWalkFromTo hw_hat
      obtain ⟨h0y_wk, h0y_hd, h0y_lt⟩ := isHWalkFromTo_iff.mp hw_0y
      obtain ⟨P, hP1, hP2, hP3, hP4, hP5, hP6⟩ := exists_nodup_path_of_chain
        (isHWalk_iff.mp h0y_wk).2.1 h0y_hd h0y_lt (fun h ↦ hQa0 (h ▸ ⟨j₁, hj₁, hy_j₁⟩))
      refine ⟨x, [], d :: tl_hat, P, heq_hat, fun _ hz ↦ by simp at hz,
        hP1, hP2, hP3, hP4, hP5, fun _ z hz hzx ↦ ?_⟩
      exact (List.mem_append.mp (hP6 z hz)).elim (hpref₀_no z)
        fun hzy ↦ (hzx (List.mem_singleton.mp hzy)).elim
    · obtain ⟨_, pref_x, suff_x, heq_x, ⟨x, rfl⟩, hw_yx, hpref_x_no⟩ :=
        exists_prefix_first_of_isHWalkFromTo hw_hat hy_inr
          ⟨.inr (a (lam + 1)), List.mem_of_getLast? (isHWalkFromTo_iff.mp hw_hat).2.2,
            a (lam + 1), rfl⟩
      have ha0_ne_x : (.inr (a 0) : R.Vertex) ≠ .inr x :=
        fun h ↦ ha0_not_mem lam hlam_ge (h ▸ hW_hat_sub (.inr x) (by rw [heq_x]; simp))
      obtain ⟨init₀, p₀, heq_0y, hhd_0y, _⟩ := exists_init_penult_of_isHWalkFromTo hw_0y
      obtain ⟨d_x, rest_x, heq_yx, hlt_yx⟩ := exists_second_tail_of_isHWalkFromTo hw_yx
      have hch₀ := (isHWalk_iff.mp (heq_0y ▸ (isHWalkFromTo_iff.mp hw_0y).1)).2.1
      have hch₁ := (isHWalk_iff.mp (heq_yx ▸ (isHWalkFromTo_iff.mp hw_yx).1)).2.1
      have hch_cat :
          (init₀ ++ p₀ :: y :: d_x :: rest_x).IsChain R.toHColoredDigraph.digraph.Adj := by
        clear heq_0y hhd_0y
        induction init₀ with
        | nil => exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp hch₀).1, hch₁⟩
        | cons m ms ih =>
          rcases ms with _ | ⟨_, _⟩ <;> exact List.isChain_cons_cons.mpr
            ⟨(List.isChain_cons_cons.mp hch₀).1, ih (List.isChain_cons_cons.mp hch₀).2⟩
      have hhd_cat : (init₀ ++ p₀ :: y :: d_x :: rest_x).head? = some (.inr (a 0)) := by
        rcases init₀ with _ | ⟨_, _⟩ <;> simpa using hhd_0y
      have hlt_cat : (init₀ ++ p₀ :: y :: d_x :: rest_x).getLast? = some (.inr x) := by
        rw [getLast?_append_cons init₀ p₀ (y :: d_x :: rest_x)]; exact hlt_yx
      obtain ⟨P, hP1, hP2, hP3, hP4, hP5, _⟩ :=
        exists_nodup_path_of_chain hch_cat hhd_cat hlt_cat ha0_ne_x
      exact ⟨x, pref_x, suff_x, P, heq_x, fun z hz e he ↦ hpref_x_no z hz ⟨e, he⟩,
        hP1, hP2, hP3, hP4, hP5, fun hyx ↦ (hy_inr ⟨x, hyx⟩).elim⟩
  obtain ⟨x, pref_x, suff_x, P, heq_hat_x, hfirst_x, hP_nd, hP_len, hP_ch, hP_hd, hP_lt, hP_c1⟩ :=
    hstep_x
  have hx_hat : (.inr x : R.Vertex) ∈ W_hat := by rw [heq_hat_x]; simp
  have hW'0_ex : ∃ W'_0 : List R.Vertex,
      IsHWalkFromTo H R.toHColoredDigraph W'_0 (.inr x) (.inr (a (lam + 2))) ∧
      (∀ z ∈ W'_0, z ∈ W lam ∨ z ∈ W (lam + 1)) ∧
      (x ≠ a (lam + 1) → HReach H R.toHColoredDigraph (.inr x) (.inr (a (lam + 1)))) := by
    by_cases hxa : x = a (lam + 1)
    · exact ⟨W (lam + 1), hxa ▸ hW (lam + 1), fun _ hz ↦ Or.inr hz, fun h ↦ (h hxa).elim⟩
    · obtain ⟨_, W_xa, heq_xa, hw_xa⟩ :=
        exists_suffix_of_isHWalkFromTo hw_hat hx_hat (fun h ↦ hxa (Sum.inr.inj h))
      obtain ⟨hw_app, hmem_app⟩ := R.isHWalkFromTo_append_tail_of_inr hw_xa (hW (lam + 1))
      refine ⟨W_xa ++ (W (lam + 1)).tail, hw_app, fun z hz ↦ ?_,
        fun _ ↦ hReach_iff.mpr ⟨W_xa, hw_xa⟩⟩
      exact ((hmem_app z).mp hz).imp_left fun h ↦
        hW_hat_sub z (by rw [heq_xa]; exact List.mem_append_right _ h)
  obtain ⟨W'_0, hw'_0, hW'_0_sub, hreach_xa1⟩ := hW'0_ex
  have hitem6 : HReach H R.toHColoredDigraph (.inr x) (.inr (a (lam + 2))) :=
    hReach_iff.mpr ⟨W'_0, hw'_0⟩
  have hitem5 : ¬ HReach H R.toHColoredDigraph (.inr (a (lam + 2))) (.inr x) := fun hr ↦ by
    by_cases hxa : x = a (lam + 1)
    · exact hno_back (lam + 1) (hxa ▸ hr)
    · exact hno_back (lam + 1) (R.hReach_trans_inr hr (hreach_xa1 hxa))
  have hitem7 : ∀ n : ℕ, 2 ≤ n → (.inr x : R.Vertex) ∉ W (lam + n) := fun n hn hmem ↦ by
    by_cases hxeq : x = a (lam + n)
    · rcases eq_or_lt_of_le hn with rfl | hgt
      · exact hitem5 (by rw [hxeq] at hitem6; exact hxeq ▸ hitem6)
      · exact hitem5 (hxeq ▸ hreach_range (by omega : lam + 2 < lam + n))
    · obtain ⟨_, _, _, _, rfl, hw_nx, _⟩ := exists_prefix_first_of_isHWalkFromTo (hW (lam + n))
        (Q := fun z ↦ z = .inr x) (fun h ↦ hxeq (Sum.inr.inj h.symm)) ⟨.inr x, hmem, rfl⟩
      rcases eq_or_lt_of_le hn with rfl | hgt
      · exact hitem5 (hReach_iff.mpr ⟨_, hw_nx⟩)
      · exact hitem5 (R.hReach_trans_inr (hreach_range (by omega : lam + 2 < lam + n))
          (hReach_iff.mpr ⟨_, hw_nx⟩))
  let b : ℕ → ↥R.subdigraph.arcSet := fun m ↦ match m with | 0 => x | m + 1 => a (lam + m + 2)
  let W' : ℕ → List R.Vertex := fun m ↦ match m with | 0 => W'_0 | m + 1 => W (lam + m + 2)
  have hb_inj : Function.Injective b := by
    rintro (_ | m₁) (_ | m₂) heq
    · rfl
    · dsimp [b] at heq; subst heq
      exact (hitem7 (m₂ + 2) (by omega)
        (by simpa [Nat.add_assoc] using hhead_mem (lam + m₂ + 2))).elim
    · dsimp [b] at heq; subst heq
      exact (hitem7 (m₁ + 2) (by omega)
        (by simpa [Nat.add_assoc] using hhead_mem (lam + m₁ + 2))).elim
    · have := ha_inj heq; omega
  have hb_step : ∀ m : ℕ,
      IsHWalkFromTo H R.toHColoredDigraph (W' m) (.inr (b m)) (.inr (b (m + 1))) ∧
      ¬ HReach H R.toHColoredDigraph (.inr (b (m + 1))) (.inr (b m)) := by
    rintro (_ | m)
    · exact ⟨hw'_0, hitem5⟩
    · exact ⟨by simpa [b, W', Nat.add_assoc] using hW (lam + m + 2),
        by simpa [b, Nat.add_assoc] using hno_back (lam + m + 2)⟩
  refine ⟨y, P, W_hat, lam, x, b, W', hlam_ge, by rw [heq₀]; simp, hy_Wlam, hy_gt,
    hW_hat_sub (.inr x) hx_hat, hw_hat, hW_hat_sub, ⟨pref_x, suff_x, heq_hat_x, hfirst_x⟩,
    hP_nd, hP_len, hP_ch, hP_hd, hP_lt, hitem5, hitem6, hitem7, rfl, fun _ ↦ rfl, hb_inj, hb_step,
    fun hyx ↦ ⟨fun z ↦ ⟨fun ⟨hzP, hzW⟩ ↦ ?_, fun hzx ↦ ⟨hzx ▸ List.mem_of_getLast? hP_lt,
      hzx ▸ List.mem_of_head? (isHWalkFromTo_iff.mp hw'_0).2.1⟩⟩, fun m hm z hzP hzWm ↦ ?_⟩⟩
  · by_contra hzx
    exact (hW'_0_sub z hzW).elim (fun h ↦ hP_c1 hyx z hzP hzx ⟨lam, hlam_ge, h⟩)
      fun h ↦ hP_c1 hyx z hzP hzx ⟨lam + 1, by omega, h⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    by_cases hzx : z = .inr x
    · exact hitem7 (k + 2) (by omega) (by simpa [W', Nat.add_assoc] using hzx ▸ hzWm)
    · exact hP_c1 hyx z hzP hzx ⟨lam + k + 2, by omega, hzWm⟩

end RepairedAsymmetricStep

end Papers.arxiv_2312_16651
