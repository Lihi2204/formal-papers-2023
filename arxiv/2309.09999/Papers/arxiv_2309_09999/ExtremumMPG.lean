module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shu-Chung Liu, "A renewal approach to prove the Four Color Theorem unplugged, Part II: R/G/B
Kempe chains in an extremum non-4-colorable MPG", arXiv:2309.09999 (v1),
https://arxiv.org/abs/2309.09999. Original paper copyright (c) 2023 Shu-Chung Liu, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2309_09999.EdgeDeletion

import PaperLib.Combinatorics.StructuralDecomposition.CombinatorialWagner
import PaperLib.Combinatorics.StructuralDecomposition.WagnerPlanarMap
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Papers.arxiv_2309_09999.Exactness
import Papers.arxiv_2309_09999.CycleSeparation

/-!
# Extremum Non-4-Colorable MPG Structure (`RGB1-thm:nontrivial3`, `RGB1-thm:eMPG4`, `RGB1-thm:V5`)

Establishes the structural properties of an extremum non-`4`-colorable maximal planar graph
(`IsExtremumNon4ColorableMPG`, denoted $e\mathcal{MPGN}4$ in `arXiv:2309.09999v1`):

1. **Absence of separating triangles (`RGB1-thm:nontrivial3`)**: every `3`-cycle `a-b-c-a` in `EP`
   bounds a triangular face of `EP` (`no_separating_triangle_of_ep`), immediately implying that the
   opposite vertices `N` and `S` of any $e$-diamond in `EP` are non-adjacent
   (`not_adj_ediamond_opposite_of_ep`, Theorem `thm:EPNScolorable`(a)).
2. **`4`-colorability of $EP - \{v\}$ and $EP - \{e\}$ (`RGB1-thm:eMPG4`(b))**: deleting any vertex
   `v` or any edge `e = ab` from `EP` leaves a `4`-colorable graph
   (`colorable_four_deleteVertex_of_ep`, `colorable_four_deleteEdge_of_ep`), and edge contraction
   yields a `4`-coloring of `EP - {e}` with `C a = C b` (`exists_coloring_eq_on_deleteEdge_of_ep`).
3. **Minimum degree `5`, `6 ≤ |V|`, and `≥ 12` degree-`5` vertices (`RGB1-thm:V5`,
   `RGB2_nolineno.tex:118`)**: Kempe switching on a hypothetical degree-`4` vertex contradicts
   `not_disjoint_alternating_face_quad`, giving `5 ≤ G.degree v` for all `v`
   (`five_le_degree_of_ep`), `6 ≤ Nat.card V` (`six_le_card_of_ep`),
   `12 ≤ #{v | G.degree v = 5}` (`twelve_le_card_deg_five_of_ep`), and `12 ≤ Nat.card V`
   (`twelve_le_card_of_ep`).

## Main declarations

* `Papers.«arxiv-2309.09999».no_separating_triangle_of_ep`,
  `Papers.«arxiv-2309.09999».not_adj_ediamond_opposite_of_ep`
* `Papers.«arxiv-2309.09999».colorable_four_deleteVertex_of_ep`,
  `Papers.«arxiv-2309.09999».isVertexConnected_two_contractEdge_of_three`,
  `Papers.«arxiv-2309.09999».exists_coloring_eq_on_deleteEdge_of_ep`,
  `Papers.«arxiv-2309.09999».colorable_four_deleteEdge_of_ep`
* `Papers.«arxiv-2309.09999».five_le_degree_of_ep`, `Papers.«arxiv-2309.09999».six_le_card_of_ep`,
  `Papers.«arxiv-2309.09999».twelve_le_card_deg_five_of_ep`,
  `Papers.«arxiv-2309.09999».twelve_le_card_of_ep`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2309_09999

open Equiv Equiv.Perm SimpleGraph

/-! ### 1. Separating-Triangle Absence in $EP$ (`RGB1-thm:nontrivial3`) -/

section NoSeparatingTriangle

variable {V : Type*}

private lemma isVertexConnected_two_of_three [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) : G.IsVertexConnected 2 := by
  let _ := Fintype.ofFinite V
  obtain ⟨h4, hpair⟩ := (isVertexConnected_three_iff_pair G).mp h3
  rw [isVertexConnected_two_iff_card]
  refine ⟨by omega, fun v ↦ ?_⟩
  have hv := hpair v v
  have heq : ({v, v} : Set V) = {v} := Set.pair_eq_singleton v
  rwa [heq] at hv

/-- Gluing lemma for `4`-colorings across a `3`-clique cut `{a, b, c}`: if `V₁ ∪ V₂ = univ`,
`V₁ ∩ V₂ = {a, b, c}` where `a, b, c` are pairwise adjacent in `G`, every edge of `G` lies inside
`V₁` or `V₂`, and both `G.induce V₁` and `G.induce V₂` are `4`-colorable, then `G` is
`4`-colorable! -/
private lemma colorable_four_of_triangle_cut {G : SimpleGraph V} {V₁ V₂ : Set V} {a b c : V}
    (hunion : V₁ ∪ V₂ = Set.univ) (hinter : V₁ ∩ V₂ = {a, b, c})
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hadj_sub : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ V₂ ∧ y ∈ V₂))
    (hc₁ : (G.induce V₁).Colorable 4) (hc₂ : (G.induce V₂).Colorable 4) :
    G.Colorable 4 := by
  classical
  obtain ⟨C₁⟩ := hc₁
  obtain ⟨C₂⟩ := hc₂
  have ha₁ : a ∈ V₁ := (Set.ext_iff.mp hinter a).mpr (Or.inl rfl) |>.1
  have hb₁ : b ∈ V₁ := (Set.ext_iff.mp hinter b).mpr (Or.inr (Or.inl rfl)) |>.1
  have hc₁' : c ∈ V₁ := (Set.ext_iff.mp hinter c).mpr (Or.inr (Or.inr rfl)) |>.1
  have ha₂ : a ∈ V₂ := (Set.ext_iff.mp hinter a).mpr (Or.inl rfl) |>.2
  have hb₂ : b ∈ V₂ := (Set.ext_iff.mp hinter b).mpr (Or.inr (Or.inl rfl)) |>.2
  have hc₂' : c ∈ V₂ := (Set.ext_iff.mp hinter c).mpr (Or.inr (Or.inr rfl)) |>.2
  let s₁ : Finset (Fin 4) := {C₁ ⟨a, ha₁⟩, C₁ ⟨b, hb₁⟩, C₁ ⟨c, hc₁'⟩}
  let s₂ : Finset (Fin 4) := {C₂ ⟨a, ha₂⟩, C₂ ⟨b, hb₂⟩, C₂ ⟨c, hc₂'⟩}
  have h1_ab : C₁ ⟨a, ha₁⟩ ≠ C₁ ⟨b, hb₁⟩ := C₁.valid hab
  have h1_bc : C₁ ⟨b, hb₁⟩ ≠ C₁ ⟨c, hc₁'⟩ := C₁.valid hbc
  have h1_ca : C₁ ⟨c, hc₁'⟩ ≠ C₁ ⟨a, ha₁⟩ := C₁.valid hca
  have h2_ab : C₂ ⟨a, ha₂⟩ ≠ C₂ ⟨b, hb₂⟩ := C₂.valid hab
  have h2_bc : C₂ ⟨b, hb₂⟩ ≠ C₂ ⟨c, hc₂'⟩ := C₂.valid hbc
  have h2_ca : C₂ ⟨c, hc₂'⟩ ≠ C₂ ⟨a, ha₂⟩ := C₂.valid hca
  have hs₁_card : (Finset.univ \ s₁).card = 1 := by
    have hcard3 : s₁.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using h1_bc
      · simp [h1_ab, h1_ca.symm]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard3]
  have hs₂_card : (Finset.univ \ s₂).card = 1 := by
    have hcard3 : s₂.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using h2_bc
      · simp [h2_ab, h2_ca.symm]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard3]
  obtain ⟨d₁, hd₁⟩ := Finset.card_eq_one.mp hs₁_card
  obtain ⟨d₂, hd₂⟩ := Finset.card_eq_one.mp hs₂_card
  have hd₁_not : d₁ ∉ s₁ := by
    have hm : d₁ ∈ Finset.univ \ s₁ := hd₁ ▸ Finset.mem_singleton_self d₁
    exact (Finset.mem_sdiff.mp hm).2
  have hd₂_not : d₂ ∉ s₂ := by
    have hm : d₂ ∈ Finset.univ \ s₂ := hd₂ ▸ Finset.mem_singleton_self d₂
    exact (Finset.mem_sdiff.mp hm).2
  let f : Fin 4 → Fin 4 := fun k ↦
    if k = C₂ ⟨a, ha₂⟩ then C₁ ⟨a, ha₁⟩
    else if k = C₂ ⟨b, hb₂⟩ then C₁ ⟨b, hb₁⟩
    else if k = C₂ ⟨c, hc₂'⟩ then C₁ ⟨c, hc₁'⟩
    else d₁
  have hf_a : f (C₂ ⟨a, ha₂⟩) = C₁ ⟨a, ha₁⟩ := by simp [f]
  have hf_b : f (C₂ ⟨b, hb₂⟩) = C₁ ⟨b, hb₁⟩ := by simp [f, h2_ab.symm]
  have hf_c : f (C₂ ⟨c, hc₂'⟩) = C₁ ⟨c, hc₁'⟩ := by simp [f, h2_ca, h2_bc.symm]
  have hf_d₂ : f d₂ = d₁ := by
    have hna : d₂ ≠ C₂ ⟨a, ha₂⟩ := fun h ↦ hd₂_not (by simp [s₂, h])
    have hnb : d₂ ≠ C₂ ⟨b, hb₂⟩ := fun h ↦ hd₂_not (by simp [s₂, h])
    have hnc : d₂ ≠ C₂ ⟨c, hc₂'⟩ := fun h ↦ hd₂_not (by simp [s₂, h])
    simp [f, hna, hnb, hnc]
  have hf_surj : Function.Surjective f := by
    intro y
    by_cases hy : y ∈ s₁
    · simp only [s₁, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨C₂ ⟨a, ha₂⟩, hf_a⟩
      · exact ⟨C₂ ⟨b, hb₂⟩, hf_b⟩
      · exact ⟨C₂ ⟨c, hc₂'⟩, hf_c⟩
    · have hy_mem : y ∈ Finset.univ \ s₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
      rw [hd₁, Finset.mem_singleton] at hy_mem
      exact ⟨d₂, hf_d₂.trans hy_mem.symm⟩
  have hf_inj : Function.Injective f := Finite.injective_iff_surjective.mpr hf_surj
  have hmem_V₂ : ∀ x : V, x ∉ V₁ → x ∈ V₂ := fun x hx₁ ↦ by
    have hx := (Set.ext_iff.mp hunion x).mpr trivial
    exact hx.resolve_left hx₁
  let color : V → Fin 4 := fun x ↦
    if hx : x ∈ V₁ then C₁ ⟨x, hx⟩ else f (C₂ ⟨x, hmem_V₂ x hx⟩)
  have hcolor_V₁ : ∀ (x : V) (hx : x ∈ V₁), color x = C₁ ⟨x, hx⟩ := fun x hx ↦ by
    simp only [color, hx, ↓reduceDIte]
  have hcolor_V₂ : ∀ (x : V) (hx : x ∈ V₂), color x = f (C₂ ⟨x, hx⟩) := by
    intro x hx₂
    by_cases hx₁ : x ∈ V₁
    · rw [hcolor_V₁ x hx₁]
      have hx_inter : x ∈ V₁ ∩ V₂ := ⟨hx₁, hx₂⟩
      rw [hinter] at hx_inter
      rcases hx_inter with rfl | rfl | rfl
      · exact hf_a.symm
      · exact hf_b.symm
      · exact hf_c.symm
    · simp only [color, hx₁, ↓reduceDIte]
  refine ⟨Coloring.mk color fun {x y} hxy ↦ ?_⟩
  rcases hadj_sub hxy with ⟨hx₁, hy₁⟩ | ⟨hx₂, hy₂⟩
  · rw [hcolor_V₁ x hx₁, hcolor_V₁ y hy₁]
    exact C₁.valid (show (G.induce V₁).Adj ⟨x, hx₁⟩ ⟨y, hy₁⟩ from hxy)
  · rw [hcolor_V₂ x hx₂, hcolor_V₂ y hy₂]
    exact fun heq ↦
      C₂.valid (show (G.induce V₂).Adj ⟨x, hx₂⟩ ⟨y, hy₂⟩ from hxy) (hf_inj heq)

/-- **Absence of Separating Triangles in $EP$ (`RGB1-thm:nontrivial3`)**: every `3`-cycle `a-b-c-a`
in an extremum non-`4`-colorable MPG `EP` bounds a face of `EP` (either `M.facePerm d_ab` has head
`c` or `M.facePerm d_ba` has head `c`). -/
theorem no_separating_triangle_of_ep [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    (M.facePerm ⟨(a, b), hab⟩).snd = c ∨ (M.facePerm ⟨(b, a), hab.symm⟩).snd = c := by
  let _ := Fintype.ofFinite V
  let _ : Finite G.Dart := M.finite_dart
  let _ := Fintype.ofFinite G.Dart
  classical
  by_contra hnot_face
  push Not at hnot_face
  obtain ⟨hne_N, hne_S⟩ := hnot_face
  have hM := hEP.isMPG
  have h2 := hM.2.1
  have hcard5 := five_le_card_of_isExtremumNon4ColorableMPG hEP
  let cT : Sym2 V → ZMod 2 := fun e ↦
    if e = s(a, b) ∨ e = s(b, c) ∨ e = s(c, a) then 1 else 0
  have hab_ne_bc : s(a, b) ≠ s(b, c) := fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2'⟩ | ⟨h1, _⟩
    · exact hab.ne h1
    · exact hca.ne' h1
  have hbc_ne_ca : s(b, c) ≠ s(c, a) := fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hbc.ne h1
    · exact hab.ne' h1
  have hca_ne_ab : s(c, a) ≠ s(a, b) := fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hca.ne h1
    · exact hbc.ne' h1
  have hcT_eq_sum : ∀ e : Sym2 V, cT e =
      (if e = s(a, b) then (1 : ZMod 2) else 0) +
      (if e = s(b, c) then 1 else 0) +
      (if e = s(c, a) then 1 else 0) := by
    intro e
    dsimp only [cT]
    by_cases h1 : e = s(a, b)
    · subst h1; simp [hab_ne_bc, hca_ne_ab.symm]
    · by_cases h2' : e = s(b, c)
      · subst h2'; simp [h1, hbc_ne_ca]
      · by_cases h3' : e = s(c, a)
        · subst h3'; simp [h1, h2']
        · simp [h1, h2', h3']
  have hsingle_vert : ∀ {u w : V} (_ : G.Adj u w) (v : V),
      (∑ d ∈ Finset.univ.filter (fun x : G.Dart ↦ x.fst = v),
        (if s(d.fst, d.snd) = s(u, w) then (1 : ZMod 2) else 0)) =
      (if v = u then 1 else 0) + (if v = w then 1 else 0) := by
    intro u w huw v
    have hne_uw : u ≠ w := huw.ne
    by_cases hvu : v = u
    · subst hvu
      have hfilter : (Finset.univ.filter (fun x : G.Dart ↦ x.fst = v)).filter
          (fun d : G.Dart ↦ s(d.fst, d.snd) = s(v, w)) = {⟨(v, w), huw⟩} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hf, hs⟩
          rcases Sym2.eq_iff.mp hs with ⟨_, hs2⟩ | ⟨hs1, _⟩
          · exact Dart.ext _ _ (Prod.ext hf hs2)
          · exact (hne_uw (hf.symm.trans hs1)).elim
        · rintro rfl; exact ⟨rfl, rfl⟩
      rw [← Finset.sum_filter, hfilter, Finset.sum_singleton]
      simp [hne_uw]
    · by_cases hvw : v = w
      · subst hvw
        have hfilter : (Finset.univ.filter (fun x : G.Dart ↦ x.fst = v)).filter
            (fun d : G.Dart ↦ s(d.fst, d.snd) = s(u, v)) = {⟨(v, u), huw.symm⟩} := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hf, hs⟩
            rcases Sym2.eq_iff.mp hs with ⟨hs1, _⟩ | ⟨_, hs2⟩
            · exact (hvu (hf.symm.trans hs1)).elim
            · exact Dart.ext _ _ (Prod.ext hf hs2)
          · rintro rfl; exact ⟨rfl, Sym2.eq_swap⟩
        rw [← Finset.sum_filter, hfilter, Finset.sum_singleton]
        simp [hvu]
      · rw [Finset.sum_eq_zero]
        · simp [hvu, hvw]
        · intro d hd
          rw [Finset.mem_filter] at hd
          have hnot : s(d.fst, d.snd) ≠ s(u, w) := fun hs ↦ by
            rcases Sym2.eq_iff.mp hs with ⟨hs1, _⟩ | ⟨hs1, _⟩
            · exact hvu (hd.2.symm.trans hs1)
            · exact hvw (hd.2.symm.trans hs1)
          simp only [hnot, ↓reduceIte]
  have zmod2_or : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z ↦ by
    match z with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr rfl
  have hcT_vert_cl : ∀ v : V,
      (∑ d ∈ Finset.univ.filter (fun x : G.Dart ↦ x.fst = v), cT s(d.fst, d.snd)) = 0 := by
    intro v
    simp_rw [hcT_eq_sum]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      hsingle_vert hab v, hsingle_vert hbc v, hsingle_vert hca v]
    by_cases hva : v = a
    · subst hva; simp [hab.ne, hca.ne', CharTwo.add_self_eq_zero]
    · by_cases hvb : v = b
      · subst hvb; simp [hva, hbc.ne, CharTwo.add_self_eq_zero]
      · by_cases hvc : v = c
        · subst hvc; simp [hva, hvb, CharTwo.add_self_eq_zero]
        · simp [hva, hvb, hvc]
  have hcT_vert : ∀ v : V,
      let _ := Fintype.ofFinite V
      let _ : Finite G.Dart := M.finite_dart
      let _ : Fintype G.Dart := Fintype.ofFinite _
      ∀ _ : DecidableEq V,
      (∑ d ∈ Finset.univ.filter (fun x : G.Dart ↦ x.fst = v), cT s(d.fst, d.snd)) = 0 := by
    intro v _ _ fd decV
    rw [← hcT_vert_cl v]
    congr 1
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  let d_ab : G.Dart := ⟨(a, b), hab⟩
  obtain ⟨R, hR_diff, _, _⟩ := cycle_face_bipartition h2 M cT hcT_vert
    ⟨d_ab, by simp [cT, d_ab]⟩
  let Tset : Set V := {a, b, c}
  let V₁ : Set V :=
    Tset ∪ {x : V | x ∉ Tset ∧ ∃ d : G.Dart, d.fst = x ∧ R (Quotient.mk _ d) = 0}
  let V₂ : Set V :=
    Tset ∪ {x : V | x ∉ Tset ∧ ∃ d : G.Dart, d.fst = x ∧ R (Quotient.mk _ d) = 1}
  have hR_const_outside : ∀ {x : V}, x ∉ Tset → ∀ d₁ d₂ : G.Dart,
      d₁.fst = x → d₂.fst = x → R (Quotient.mk _ d₁) = R (Quotient.mk _ d₂) := by
    intro x hx d₁ d₂ hd₁ hd₂
    have hstep : ∀ d : G.Dart, d.fst = x → R (Quotient.mk _ (M.rot d)) = R (Quotient.mk _ d) := by
      intro d hd
      have hnot_mem : ¬ (s(d.fst, d.snd) = s(a, b) ∨
          s(d.fst, d.snd) = s(b, c) ∨ s(d.fst, d.snd) = s(c, a)) := by
        rintro (heq | heq | heq)
        · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hx (by simp [Tset, ← hd, h1])
        · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hx (by simp [Tset, ← hd, h1])
        · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hx (by simp [Tset, ← hd, h1])
      have hnot_cT : cT s(d.fst, d.snd) ≠ 1 := by
        dsimp only [cT]
        simp only [hnot_mem, ↓reduceIte]
        decide
      have hsame_R : R (Quotient.mk _ d.symm) = R (Quotient.mk _ d) := by
        by_contra hne
        exact hnot_cT ((hR_diff d).mpr hne)
      have hface_rot : Quotient.mk (SameCycle.setoid M.facePerm) (M.rot d) =
          Quotient.mk (SameCycle.setoid M.facePerm) d.symm :=
        Quotient.sound (SameCycle.symm ⟨1, by rw [zpow_one, M.facePerm_apply, Dart.symm_symm]⟩)
      rw [hface_rot, hsame_R]
    obtain ⟨n, hn⟩ := (M.sameCycle_of_fst_eq d₁ d₂ (hd₁.trans hd₂.symm)).exists_nat_pow_eq
    rw [← hn]
    clear hn d₂ hd₂
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, hstep ((M.rot ^ n) d₁) ((rot_pow_fst M d₁ n).trans hd₁), ih]
  have hunion : V₁ ∪ V₂ = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_cases hxT : x ∈ Tset
    · exact Or.inl (Or.inl hxT)
    · obtain ⟨y, _, hxy⟩ := h2.exists_adj_compl_of_two x x
      let dx : G.Dart := ⟨(x, y), hxy⟩
      rcases zmod2_or (R (Quotient.mk _ dx)) with h0 | h1
      · exact Or.inl (Or.inr ⟨hxT, dx, rfl, h0⟩)
      · exact Or.inr (Or.inr ⟨hxT, dx, rfl, h1⟩)
  have hinter : V₁ ∩ V₂ = {a, b, c} := by
    ext x
    simp only [V₁, V₂, Set.mem_inter_iff]
    constructor
    · rintro ⟨hx1 | ⟨hxnot, d₁, hd₁, hR1⟩, hx2 | ⟨_, d₂, hd₂, hR2⟩⟩
      · exact hx1
      · exact hx1
      · exact hx2
      · have heq := hR_const_outside hxnot d₁ d₂ hd₁ hd₂
        rw [hR1, hR2] at heq
        exact absurd heq (by decide)
    · intro hxT
      exact ⟨Or.inl hxT, Or.inl hxT⟩
  have hadj_sub : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ V₂ ∧ y ∈ V₂) := by
    intro x y hxy
    by_cases hxT : x ∈ Tset <;> by_cases hyT : y ∈ Tset
    · exact Or.inl ⟨Or.inl hxT, Or.inl hyT⟩
    · let dy : G.Dart := ⟨(y, x), hxy.symm⟩
      rcases zmod2_or (R (Quotient.mk _ dy)) with h0 | h1
      · exact Or.inl ⟨Or.inl hxT, Or.inr ⟨hyT, dy, rfl, h0⟩⟩
      · exact Or.inr ⟨Or.inl hxT, Or.inr ⟨hyT, dy, rfl, h1⟩⟩
    · let dx : G.Dart := ⟨(x, y), hxy⟩
      rcases zmod2_or (R (Quotient.mk _ dx)) with h0 | h1
      · exact Or.inl ⟨Or.inr ⟨hxT, dx, rfl, h0⟩, Or.inl hyT⟩
      · exact Or.inr ⟨Or.inr ⟨hxT, dx, rfl, h1⟩, Or.inl hyT⟩
    · let dx : G.Dart := ⟨(x, y), hxy⟩
      have hnot_mem : ¬ (s(x, y) = s(a, b) ∨ s(x, y) = s(b, c) ∨ s(x, y) = s(c, a)) := by
        rintro (heq | heq | heq) <;>
          (rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hxT (by simp [Tset, h1]))
      have hnot_cT : cT s(dx.fst, dx.snd) ≠ 1 := by
        dsimp only [cT, dx]
        simp only [hnot_mem, ↓reduceIte]
        decide
      have hsame_R : R (Quotient.mk _ dx.symm) = R (Quotient.mk _ dx) := by
        by_contra hne
        exact hnot_cT ((hR_diff dx).mpr hne)
      rcases zmod2_or (R (Quotient.mk _ dx)) with h0 | h1
      · exact Or.inl ⟨Or.inr ⟨hxT, dx, rfl, h0⟩, Or.inr ⟨hyT, dx.symm, rfl, hsame_R.trans h0⟩⟩
      · exact Or.inr ⟨Or.inr ⟨hxT, dx, rfl, h1⟩, Or.inr ⟨hyT, dx.symm, rfl, hsame_R.trans h1⟩⟩
  let N := (M.facePerm d_ab).snd
  let S := (M.facePerm d_ab.symm).snd
  have hN_not_T : N ∉ Tset := by
    simp only [Tset, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨?_, ?_, hne_N⟩
    · intro hNa
      have htri : (M.facePerm ^ 3) d_ab = d_ab := by
        have h := facePerm_pow_minimalPeriod M d_ab; rwa [hM.2.2 d_ab] at h
      have hfp2 : ((M.facePerm ^ 2) d_ab).fst = a := by
        rw [pow_two, Perm.mul_apply, M.facePerm_fst]; exact hNa
      have hfp3 : ((M.facePerm ^ 2) d_ab).snd = a := by
        rw [← M.facePerm_fst, ← Perm.mul_apply, ← pow_succ', htri]
      exact ((M.facePerm ^ 2) d_ab).fst_ne_snd (hfp2.trans hfp3.symm)
    · intro hNb
      have hfst : (M.facePerm d_ab).fst = b := M.facePerm_fst d_ab
      exact (M.facePerm d_ab).fst_ne_snd (hfst.trans hNb.symm)
  have hS_not_T : S ∉ Tset := by
    simp only [Tset, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨?_, ?_, hne_S⟩
    · intro hSa
      have hfst : (M.facePerm d_ab.symm).fst = a := M.facePerm_fst d_ab.symm
      exact (M.facePerm d_ab.symm).fst_ne_snd (hfst.trans hSa.symm)
    · intro hSb
      have htri : (M.facePerm ^ 3) d_ab.symm = d_ab.symm := by
        have h := facePerm_pow_minimalPeriod M d_ab.symm; rwa [hM.2.2 d_ab.symm] at h
      have hfp2 : ((M.facePerm ^ 2) d_ab.symm).fst = b := by
        rw [pow_two, Perm.mul_apply, M.facePerm_fst]; exact hSb
      have hfp3 : ((M.facePerm ^ 2) d_ab.symm).snd = b := by
        rw [← M.facePerm_fst, ← Perm.mul_apply, ← pow_succ', htri]; rfl
      exact ((M.facePerm ^ 2) d_ab.symm).fst_ne_snd (hfp2.trans hfp3.symm)
  let d_N := (M.facePerm ^ 2) d_ab
  let d_S := (M.facePerm ^ 2) d_ab.symm
  have hd_N_fst : d_N.fst = N := by
    dsimp only [d_N]; rw [pow_two, Perm.mul_apply, M.facePerm_fst]
  have hd_S_fst : d_S.fst = S := by
    dsimp only [d_S]; rw [pow_two, Perm.mul_apply, M.facePerm_fst]
  have hR_N_eq : R (Quotient.mk _ d_N) = R (Quotient.mk _ d_ab) :=
    congrArg R (Quotient.sound
      (SameCycle.symm ⟨2, by rw [show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]⟩))
  have hR_S_eq : R (Quotient.mk _ d_S) = R (Quotient.mk _ d_ab.symm) :=
    congrArg R (Quotient.sound
      (SameCycle.symm ⟨2, by rw [show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]⟩))
  have hR_ne : R (Quotient.mk _ d_ab.symm) ≠ R (Quotient.mk _ d_ab) :=
    (hR_diff d_ab).mp (by simp [cT, d_ab])
  have hex_strict : (∃ u₁ ∈ V₁, u₁ ∉ V₂) ∧ (∃ u₂ ∈ V₂, u₂ ∉ V₁) := by
    rcases zmod2_or (R (Quotient.mk _ d_ab)) with h0 | h1
    · have hS1 : R (Quotient.mk _ d_ab.symm) = 1 := by
        rcases zmod2_or (R (Quotient.mk _ d_ab.symm)) with hs0 | hs1
        · exact (hR_ne (hs0.trans h0.symm)).elim
        · exact hs1
      refine ⟨⟨N, Or.inr ⟨hN_not_T, d_N, hd_N_fst, hR_N_eq.trans h0⟩, fun hN2 ↦ ?_⟩,
              ⟨S, Or.inr ⟨hS_not_T, d_S, hd_S_fst, hR_S_eq.trans hS1⟩, fun hS1' ↦ ?_⟩⟩
      · have hmem : N ∈ V₁ ∩ V₂ := ⟨Or.inr ⟨hN_not_T, d_N, hd_N_fst, hR_N_eq.trans h0⟩, hN2⟩
        rw [hinter] at hmem; exact hN_not_T hmem
      · have hmem : S ∈ V₁ ∩ V₂ := ⟨hS1', Or.inr ⟨hS_not_T, d_S, hd_S_fst, hR_S_eq.trans hS1⟩⟩
        rw [hinter] at hmem; exact hS_not_T hmem
    · have hS0 : R (Quotient.mk _ d_ab.symm) = 0 := by
        rcases zmod2_or (R (Quotient.mk _ d_ab.symm)) with hs0 | hs1
        · exact hs0
        · exact (hR_ne (hs1.trans h1.symm)).elim
      refine ⟨⟨S, Or.inr ⟨hS_not_T, d_S, hd_S_fst, hR_S_eq.trans hS0⟩, fun hS2 ↦ ?_⟩,
              ⟨N, Or.inr ⟨hN_not_T, d_N, hd_N_fst, hR_N_eq.trans h1⟩, fun hN1 ↦ ?_⟩⟩
      · have hmem : S ∈ V₁ ∩ V₂ := ⟨Or.inr ⟨hS_not_T, d_S, hd_S_fst, hR_S_eq.trans hS0⟩, hS2⟩
        rw [hinter] at hmem; exact hS_not_T hmem
      · have hmem : N ∈ V₁ ∩ V₂ := ⟨hN1, Or.inr ⟨hN_not_T, d_N, hd_N_fst, hR_N_eq.trans h1⟩⟩
        rw [hinter] at hmem; exact hN_not_T hmem
  obtain ⟨⟨u₁, hu₁_1, hu₁_not2⟩, ⟨u₂, hu₂_2, hu₂_not1⟩⟩ := hex_strict
  have hlt₁ : Nat.card V₁ < Nat.card V := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact Finset.card_lt_univ_of_notMem (x := u₂) (by simp [hu₂_not1])
  have hlt₂ : Nat.card V₂ < Nat.card V := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact Finset.card_lt_univ_of_notMem (x := u₁) (by simp [hu₁_not2])
  have h3_G : G.IsVertexConnected 3 := isVertexConnected_three_of_isMPG hM (by omega)
  have hinduce_three : ∀ (S : Set V) (u : V), Tset ⊆ S → u ∈ S → u ∉ Tset →
      (∀ ⦃x y : V⦄, G.Adj x y → x ∉ S → y ∈ S → y ∈ Tset) →
      (G.induce S).IsVertexConnected 3 := by
    intro S u hTS huS hu_notT hbdy
    rw [isVertexConnected_three_iff_pair]
    have hcard4 : 4 ≤ Fintype.card S := by
      let F4 : Finset V := {a, b, c, u}
      have hF4_card : F4.card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · exact fun h ↦ hu_notT (by simp [Tset, Finset.mem_singleton.mp h])
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hbc.ne, fun h ↦ hu_notT (by simp [Tset, h.symm])⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hab.ne, hca.ne', fun h ↦ hu_notT (by simp [Tset, h.symm])⟩
      have hsub : F4 ⊆ Finset.univ.filter (· ∈ S) := by
        intro x hx
        simp only [F4, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
          Finset.mem_univ, true_and] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · exact hTS (Or.inl rfl)
        · exact hTS (Or.inr (Or.inl rfl))
        · exact hTS (Or.inr (Or.inr rfl))
        · exact huS
      rw [Fintype.card_subtype]
      exact hF4_card ▸ Finset.card_le_card hsub
    refine ⟨hcard4, fun p q ↦ ?_⟩
    have hconn_G := ((isVertexConnected_three_iff_pair G).mp h3_G).2 p.1 q.1
    have ht₀_ex : ∃ t₀ ∈ Tset, t₀ ≠ p.1 ∧ t₀ ≠ q.1 := by
      let FT : Finset V := {a, b, c}
      have hFT_card : FT.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simpa using hbc.ne
        · simp [hab.ne, hca.ne']
      have hsub_le : (FT.filter (fun z ↦ z = p.1 ∨ z = q.1)).card ≤ 2 := by
        have hsub : FT.filter (fun z ↦ z = p.1 ∨ z = q.1) ⊆ {p.1, q.1} := by
          intro z hz
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          exact hz.2
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le p.1 {q.1})
      have hpos : 0 < (FT.filter (fun z ↦ ¬ (z = p.1 ∨ z = q.1))).card := by
        have hpart := Finset.card_filter_add_card_filter_not
          (s := FT) (p := fun z ↦ z = p.1 ∨ z = q.1)
        omega
      obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp hpos
      simp only [FT, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, not_or] at ht₀
      exact ⟨t₀, ht₀.1, ht₀.2⟩
    obtain ⟨t₀, ht₀T, ht₀p, ht₀q⟩ := ht₀_ex
    let t₀S : ({p, q}ᶜ : Set S) := ⟨⟨t₀, hTS ht₀T⟩, by
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h ↦ ht₀p (congrArg Subtype.val h), fun h ↦ ht₀q (congrArg Subtype.val h)⟩⟩
    have hT_reach : ∀ (z : ({p, q}ᶜ : Set S)), z.1.1 ∈ Tset →
        ((G.induce S).induce ({p, q}ᶜ : Set S)).Reachable z t₀S := by
      intro z hzT
      by_cases hzt : z.1.1 = t₀
      · have heq : z = t₀S := Subtype.ext (Subtype.ext hzt)
        rw [heq]
      · have hadj_zt : G.Adj z.1.1 t₀ := by
          rcases hzT with hz | hz | hz <;> rcases ht₀T with ht | ht | ht <;>
            first | exact (hzt (hz.trans ht.symm)).elim
                  | (rw [hz, ht]; exact hab)
                  | (rw [hz, ht]; exact hab.symm)
                  | (rw [hz, ht]; exact hbc)
                  | (rw [hz, ht]; exact hbc.symm)
                  | (rw [hz, ht]; exact hca)
                  | (rw [hz, ht]; exact hca.symm)
        exact Adj.reachable
          (show ((G.induce S).induce ({p, q}ᶜ : Set S)).Adj z t₀S from hadj_zt)
    have hto_t₀ : ∀ x : ({p, q}ᶜ : Set S),
        ((G.induce S).induce ({p, q}ᶜ : Set S)).Reachable x t₀S := by
      intro x
      have hx_pq : x.1.1 ∈ ({p.1, q.1}ᶜ : Set V) := by
        have hx2 := x.2
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx2 ⊢
        exact ⟨fun h ↦ hx2.1 (Subtype.ext h), fun h ↦ hx2.2 (Subtype.ext h)⟩
      have ht₀_pq : t₀ ∈ ({p.1, q.1}ᶜ : Set V) := by simp [ht₀p, ht₀q]
      obtain ⟨wlk⟩ := hconn_G.preconnected ⟨x.1.1, hx_pq⟩ ⟨t₀, ht₀_pq⟩
      suffices hwalk : ∀ {r s : ({p.1, q.1}ᶜ : Set V)},
          (G.induce ({p.1, q.1}ᶜ : Set V)).Walk r s →
          ∀ (hrS : r.1 ∈ S), s.1 = t₀ →
          ((G.induce S).induce ({p, q}ᶜ : Set S)).Reachable
            ⟨⟨r.1, hrS⟩, by
              have h := r.2
              simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
                at h ⊢
              exact ⟨fun e ↦ h.1 (congrArg Subtype.val e), fun e ↦ h.2 (congrArg Subtype.val e)⟩⟩
            t₀S from by
        have hres := hwalk wlk x.1.2 rfl
        convert hres
      intro r s wr
      induction wr with
      | @nil u_nil =>
        intro hrS hs
        apply hT_reach
        change u_nil.1 ∈ Tset
        rwa [hs]
      | @cons r₁ r₂ _ h12 wr' ih =>
        intro hr₁S hs
        by_cases hr₁T : r₁.1 ∈ Tset
        · exact hT_reach _ hr₁T
        · have hr₂S : r₂.1 ∈ S := by
            by_contra hr₂_notS
            exact hr₁T (hbdy h12.symm hr₂_notS hr₁S)
          let r₁_sub : ({p, q}ᶜ : Set S) := ⟨⟨r₁.1, hr₁S⟩, by
            have h := r₁.2
            simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
              at h ⊢
            exact ⟨fun e ↦ h.1 (congrArg Subtype.val e), fun e ↦ h.2 (congrArg Subtype.val e)⟩⟩
          let r₂_sub : ({p, q}ᶜ : Set S) := ⟨⟨r₂.1, hr₂S⟩, by
            have h := r₂.2
            simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
              at h ⊢
            exact ⟨fun e ↦ h.1 (congrArg Subtype.val e), fun e ↦ h.2 (congrArg Subtype.val e)⟩⟩
          have hadj_sub' : ((G.induce S).induce ({p, q}ᶜ : Set S)).Adj r₁_sub r₂_sub := h12
          exact hadj_sub'.reachable.trans (ih hr₂S hs)
    rw [connected_iff]
    exact ⟨fun x y ↦ (hto_t₀ x).trans (hto_t₀ y).symm, ⟨t₀S⟩⟩
  have h3_V₁ : (G.induce V₁).IsVertexConnected 3 :=
    hinduce_three V₁ u₁ (fun _ hx ↦ Or.inl hx) hu₁_1
      (fun hT ↦ hu₁_not2 (Or.inl hT))
      (fun x y hxy hxnot hy1 ↦ by
        rcases hadj_sub hxy with ⟨hx1, _⟩ | ⟨_, hy2⟩
        · exact (hxnot hx1).elim
        · have hm : y ∈ V₁ ∩ V₂ := ⟨hy1, hy2⟩; rwa [hinter] at hm)
  have h3_V₂ : (G.induce V₂).IsVertexConnected 3 :=
    hinduce_three V₂ u₂ (fun _ hx ↦ Or.inl hx) hu₂_2
      (fun hT ↦ hu₂_not1 (Or.inl hT))
      (fun x y hxy hxnot hy2 ↦ by
        rcases hadj_sub hxy with ⟨_, hy1⟩ | ⟨hx2, _⟩
        · have hm : y ∈ V₁ ∩ V₂ := ⟨hy1, hy2⟩; rwa [hinter] at hm
        · exact (hxnot hx2).elim)
  have hmapG : G.IsMapPlanar := isMapPlanar M (h2.connected (by decide)) ⟨d_ab⟩
  have hW_V₁ : (G.induce V₁).IsWagnerPlanar :=
    (hmapG.of_isMinor (G.isMinor_induce V₁)).isWagnerPlanar
  have hW_V₂ : (G.induce V₂).IsWagnerPlanar :=
    (hmapG.of_isMinor (G.isMinor_induce V₂)).isWagnerPlanar
  have h2_V₁ := isVertexConnected_two_of_three h3_V₁
  have h2_V₂ := isVertexConnected_two_of_three h3_V₂
  obtain ⟨rot₁⟩ := hW_V₁.hasPlanarRotation_of_isVertexConnected_two h2_V₁
  obtain ⟨rot₂⟩ := hW_V₂.hasPlanarRotation_of_isVertexConnected_two h2_V₂
  have hc₁ : (G.induce V₁).Colorable 4 :=
    hEP.colorable_four_of_planarMap_lt h2_V₁ (ofPlanarRotation rot₁) hlt₁
  have hc₂ : (G.induce V₂).Colorable 4 :=
    hEP.colorable_four_of_planarMap_lt h2_V₂ (ofPlanarRotation rot₂) hlt₂
  exact hEP.not_colorable_four
    (colorable_four_of_triangle_cut hunion hinter hab hbc hca hadj_sub hc₁ hc₂)

/-- **Theorem `thm:EPNScolorable`(a) (`RGB2_nolineno.tex:519`)**: for any edge `e = ab` (dart `d₀`)
of an extremum non-`4`-colorable MPG `EP`, the two opposite vertices `N = (M.facePerm d₀).snd` and
`S = (M.facePerm d₀.symm).snd` of the $e$-diamond are **not adjacent** in `EP`. -/
theorem not_adj_ediamond_opposite_of_ep [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart) :
    ¬ G.Adj (M.facePerm d₀).snd (M.facePerm d₀.symm).snd := by
  intro hNS
  have hM := hEP.isMPG
  have h2 := hM.2.1
  let a := d₀.fst
  let b := d₀.snd
  let N := (M.facePerm d₀).snd
  let S := (M.facePerm d₀.symm).snd
  have htri_d₀ : (M.facePerm ^ 3) d₀ = d₀ := by
    have h := facePerm_pow_minimalPeriod M d₀; rwa [hM.2.2 d₀] at h
  have htri_symm : (M.facePerm ^ 3) d₀.symm = d₀.symm := by
    have h := facePerm_pow_minimalPeriod M d₀.symm; rwa [hM.2.2 d₀.symm] at h
  have hNa : G.Adj N a := by
    have hfst : ((M.facePerm ^ 2) d₀).fst = N := by rw [pow_two, Perm.mul_apply, M.facePerm_fst]
    have hsnd : ((M.facePerm ^ 2) d₀).snd = a := by
      rw [← M.facePerm_fst, ← Perm.mul_apply, ← pow_succ', htri_d₀]
    rw [← hfst, ← hsnd]; exact ((M.facePerm ^ 2) d₀).adj
  have haS : G.Adj a S := by
    have hfst : (M.facePerm d₀.symm).fst = a := M.facePerm_fst d₀.symm
    rw [← hfst]; exact (M.facePerm d₀.symm).adj
  have hSb : G.Adj S b := by
    have hfst : ((M.facePerm ^ 2) d₀.symm).fst = S := by
      rw [pow_two, Perm.mul_apply, M.facePerm_fst]
    have hsnd : ((M.facePerm ^ 2) d₀.symm).snd = b := by
      rw [← M.facePerm_fst, ← Perm.mul_apply, ← pow_succ', htri_symm]; rfl
    rw [← hfst, ← hsnd]; exact ((M.facePerm ^ 2) d₀.symm).adj
  have hbN : G.Adj b N := by
    have hfst : (M.facePerm d₀).fst = b := M.facePerm_fst d₀
    rw [← hfst]; exact (M.facePerm d₀).adj
  let _ : Finite G.Dart := M.finite_dart
  let d_aS : G.Dart := ⟨(a, S), haS⟩
  let d_aN : G.Dart := ⟨(a, N), hNa.symm⟩
  let d_bN : G.Dart := ⟨(b, N), hbN⟩
  let d_bS : G.Dart := ⟨(b, S), hSb.symm⟩
  have hd_aS_eq : M.facePerm d₀.symm = d_aS := by
    apply Dart.ext; exact Prod.ext (M.facePerm_fst d₀.symm) rfl
  have hd_bN_eq : M.facePerm d₀ = d_bN := by
    apply Dart.ext; exact Prod.ext (M.facePerm_fst d₀) rfl
  have hd_Na_eq : (M.facePerm ^ 2) d₀ = d_aN.symm := by
    apply Dart.ext
    refine Prod.ext (by rw [pow_two, Perm.mul_apply, M.facePerm_fst]; rfl) ?_
    rw [← M.facePerm_fst, ← Perm.mul_apply, ← pow_succ', htri_d₀]; rfl
  have hd_Sb_eq : (M.facePerm ^ 2) d₀.symm = d_bS.symm := by
    apply Dart.ext
    refine Prod.ext (by rw [pow_two, Perm.mul_apply, M.facePerm_fst]; rfl) ?_
    rw [← M.facePerm_fst, ← Perm.mul_apply, ← pow_succ', htri_symm]; rfl
  have hrot_aS : M.rot d_aS = d_aN := by
    rcases no_separating_triangle_of_ep hEP haS hNS.symm hNa with h1 | h2'
    · have h1' : ((M.facePerm ^ 2) d₀.symm).snd = N := by
        rw [pow_two, Perm.mul_apply, hd_aS_eq]
        exact h1
      rw [hd_Sb_eq] at h1'
      exact (hbN.ne h1').elim
    · have hrot : (M.rot d_aS).snd = N := by
        have heq : M.facePerm ⟨(S, a), haS.symm⟩ = M.rot d_aS := by
          rw [M.facePerm_apply]; rfl
        rwa [heq] at h2'
      exact Dart.ext _ _ (Prod.ext (M.rot_fst d_aS) hrot)
  have hrot_bN : M.rot d_bN = d_bS := by
    rcases no_separating_triangle_of_ep hEP hbN hNS hSb with h1 | h2'
    · have h1' : ((M.facePerm ^ 2) d₀).snd = S := by
        rw [pow_two, Perm.mul_apply, hd_bN_eq]
        exact h1
      rw [hd_Na_eq] at h1'
      exact (haS.ne h1').elim
    · have hrot : (M.rot d_bN).snd = S := by
        have heq : M.facePerm ⟨(N, b), hbN.symm⟩ = M.rot d_bN := by
          rw [M.facePerm_apply]; rfl
        rwa [heq] at h2'
      exact Dart.ext _ _ (Prod.ext (M.rot_fst d_bN) hrot)
  have hrot_d0 : M.rot d₀ = d_aS := by rw [← hd_aS_eq, M.facePerm_apply, Dart.symm_symm]
  have hrot_aN : M.rot d_aN = d₀ := by
    have h : M.facePerm ((M.facePerm ^ 2) d₀) = d₀ := by
      rw [← Perm.mul_apply, ← pow_succ', htri_d₀]
    rw [hd_Na_eq, M.facePerm_apply, Dart.symm_symm] at h
    exact h
  have hrot_d0s : M.rot d₀.symm = d_bN := by rw [← hd_bN_eq, M.facePerm_apply]
  have hrot_bS : M.rot d_bS = d₀.symm := by
    have h : M.facePerm ((M.facePerm ^ 2) d₀.symm) = d₀.symm := by
      rw [← Perm.mul_apply, ← pow_succ', htri_symm]
    rw [hd_Sb_eq, M.facePerm_apply, Dart.symm_symm] at h
    exact h
  have hnbr_a : ∀ z : V, G.Adj a z → z = b ∨ z = S ∨ z = N := by
    intro z haz
    obtain ⟨n, hn⟩ := (M.sameCycle_of_fst_eq d₀ ⟨(a, z), haz⟩ rfl).exists_nat_pow_eq
    have h3 : (M.rot ^ 3) d₀ = d₀ := by
      rw [show 3 = 2 + 1 by rfl, pow_succ', pow_two, Perm.mul_apply, Perm.mul_apply,
        hrot_d0, hrot_aS, hrot_aN]
    have hmod : ∀ q r : ℕ, (M.rot ^ (3 * q + r)) d₀ = (M.rot ^ r) d₀ := by
      intro q r
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show 3 * (q + 1) + r = (3 * q + r) + 3 by ring, pow_add, Perm.mul_apply, h3, ih]
    have hdiv := hmod (n / 3) (n % 3)
    rw [Nat.div_add_mod, hn] at hdiv
    have hrem : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hrem with h0 | h1 | h2'
    · rw [h0, pow_zero, Perm.one_apply] at hdiv
      exact Or.inl (congrArg (fun x : G.Dart ↦ x.snd) hdiv)
    · rw [h1, pow_one, hrot_d0] at hdiv
      exact Or.inr (Or.inl (congrArg (fun x : G.Dart ↦ x.snd) hdiv))
    · rw [h2', pow_two, Perm.mul_apply, hrot_d0, hrot_aS] at hdiv
      exact Or.inr (Or.inr (congrArg (fun x : G.Dart ↦ x.snd) hdiv))
  have hnbr_b : ∀ z : V, G.Adj b z → z = a ∨ z = N ∨ z = S := by
    intro z hbz
    obtain ⟨n, hn⟩ := (M.sameCycle_of_fst_eq d₀.symm ⟨(b, z), hbz⟩ rfl).exists_nat_pow_eq
    have h3 : (M.rot ^ 3) d₀.symm = d₀.symm := by
      rw [show 3 = 2 + 1 by rfl, pow_succ', pow_two, Perm.mul_apply, Perm.mul_apply,
        hrot_d0s, hrot_bN, hrot_bS]
    have hmod : ∀ q r : ℕ, (M.rot ^ (3 * q + r)) d₀.symm = (M.rot ^ r) d₀.symm := by
      intro q r
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show 3 * (q + 1) + r = (3 * q + r) + 3 by ring, pow_add, Perm.mul_apply, h3, ih]
    have hdiv := hmod (n / 3) (n % 3)
    rw [Nat.div_add_mod, hn] at hdiv
    have hrem : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hrem with h0 | h1 | h2'
    · rw [h0, pow_zero, Perm.one_apply] at hdiv
      exact Or.inl (congrArg (fun x : G.Dart ↦ x.snd) hdiv)
    · rw [h1, pow_one, hrot_d0s] at hdiv
      exact Or.inr (Or.inl (congrArg (fun x : G.Dart ↦ x.snd) hdiv))
    · rw [h2', pow_two, Perm.mul_apply, hrot_d0s, hrot_bN] at hdiv
      exact Or.inr (Or.inr (congrArg (fun x : G.Dart ↦ x.snd) hdiv))
  let _ := Fintype.ofFinite V
  classical
  have hcard5 := five_le_card_of_isExtremumNon4ColorableMPG hEP
  have h3_G := isVertexConnected_three_of_isMPG hM (by omega)
  have hF4_le : ({a, b, N, S} : Finset V).card ≤ 4 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)
  have hex_w : ∃ w : V, w ∉ ({a, b, N, S} : Finset V) := by
    by_contra hall
    push Not at hall
    have huniv : (Finset.univ : Finset V) ⊆ {a, b, N, S} := fun x _ ↦ hall x
    have hle := Finset.card_le_card huniv
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at hle
    omega
  obtain ⟨w, hw⟩ := hex_w
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  obtain ⟨hwa, hwb, hwN, hwS⟩ := hw
  have hconn_NS := ((isVertexConnected_three_iff_pair G).mp h3_G).2 N S
  have ha_NS : a ∈ ({N, S}ᶜ : Set V) := by simp [hNa.ne', haS.ne]
  have hw_NS : w ∈ ({N, S}ᶜ : Set V) := by simp [hwN, hwS]
  obtain ⟨p⟩ := hconn_NS.preconnected ⟨a, ha_NS⟩ ⟨w, hw_NS⟩
  have hstay : ∀ {r s : ({N, S}ᶜ : Set V)}, (G.induce ({N, S}ᶜ : Set V)).Walk r s →
      (r.1 = a ∨ r.1 = b) → (s.1 = a ∨ s.1 = b) := by
    intro r s q
    induction q with
    | nil => exact id
    | @cons r₁ r₂ _ h12 _ ih =>
      intro hr₁
      apply ih
      have hr₂_NS := r₂.2
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hr₂_NS
      rcases hr₁ with h1 | h1
      · rcases hnbr_a r₂.1 (h1 ▸ h12) with h | h | h
        · exact Or.inr h
        · exact (hr₂_NS.2 h).elim
        · exact (hr₂_NS.1 h).elim
      · rcases hnbr_b r₂.1 (h1 ▸ h12) with h | h | h
        · exact Or.inl h
        · exact (hr₂_NS.1 h).elim
        · exact (hr₂_NS.2 h).elim
  rcases hstay p (Or.inl rfl) with hwa' | hwb'
  · exact hwa hwa'
  · exact hwb hwb'

end NoSeparatingTriangle

/-! ### 3. `4`-Colorability of $EP - \{v\}$ and $EP - \{e\}$ (`RGB1-thm:eMPG4`(b)) -/

section SubgraphColorability

variable {V : Type*}

/-- **`4`-Colorability of $EP - \{v\}$ (`RGB1-thm:eMPG4`(b))**: deleting any vertex `v` from an
extremum non-`4`-colorable MPG `EP` leaves a `4`-colorable graph. -/
theorem colorable_four_deleteVertex_of_ep [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (v : V) :
    (G.induce ({v}ᶜ : Set V)).Colorable 4 := by
  let _ := Fintype.ofFinite V
  classical
  have hM := hEP.isMPG
  have hcard5 := five_le_card_of_isExtremumNon4ColorableMPG hEP
  have h3 := isVertexConnected_three_of_isMPG hM (by omega)
  have h2_del := h3.induce_compl_singleton_of_three v
  have hlt : Nat.card ({v}ᶜ : Set V) < Nat.card V := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact Finset.card_lt_univ_of_notMem (x := v) (by simp)
  exact hEP.colorable_four_of_planarMap_lt h2_del (M.deleteVertex hM.2.1 v) hlt

/-- Contracting an edge `s(a, b)` of a finite `3`-vertex-connected graph on `≥ 5` vertices yields a
`2`-vertex-connected graph. -/
theorem isVertexConnected_two_contractEdge_of_three [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (hcard5 : 5 ≤ Nat.card V) {a b : V} (hab : G.Adj a b) :
    (G.contractEdge s(a, b)).IsVertexConnected 2 := by
  let _ := Fintype.ofFinite V
  let H := G.contractEdge s(a, b)
  let _ := Fintype.ofFinite (Quotient (edgeSetoid s(a, b)))
  classical
  have hcardH : Fintype.card (Quotient (edgeSetoid s(a, b))) + 1 = Fintype.card V :=
    hab.card_quotient_edgeSetoid_add_one
  have hcardV : 5 ≤ Fintype.card V := by rwa [← Nat.card_eq_fintype_card]
  rw [isVertexConnected_two_iff_card]
  refine ⟨by omega, fun q ↦ ?_⟩
  by_cases hqa : q = contractProj s(a, b) a
  · have hconn_ab := ((isVertexConnected_three_iff_pair G).mp h3).2 a b
    have hne_ab : ∀ x : ({a, b}ᶜ : Set V), contractProj s(a, b) x.1 ≠ q := by
      intro x hx
      rw [hqa, contractProj_eq_iff] at hx
      rcases hx with h | heq
      · exact x.2 (Or.inl h)
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact x.2 (Or.inl h1)
        · exact x.2 (Or.inr h1)
    have hwalk : ∀ {r s : ({a, b}ᶜ : Set V)}, (G.induce ({a, b}ᶜ : Set V)).Walk r s →
        (H.induce ({q}ᶜ : Set _)).Reachable
          ⟨contractProj s(a, b) r.1, hne_ab r⟩ ⟨contractProj s(a, b) s.1, hne_ab s⟩ := by
      intro r s p
      induction p with
      | nil => exact .refl _
      | @cons r₁ r₂ _ h12 _ ih =>
        have hne_proj : contractProj s(a, b) r₁.1 ≠ contractProj s(a, b) r₂.1 := by
          intro heq
          rw [contractProj_eq_iff] at heq
          rcases heq with h | h
          · exact h12.ne (Subtype.ext h)
          · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact r₁.2 (Or.inl h1)
            · exact r₁.2 (Or.inr h1)
        have hadjH : (H.induce ({q}ᶜ : Set _)).Adj
            ⟨contractProj s(a, b) r₁.1, hne_ab r₁⟩ ⟨contractProj s(a, b) r₂.1, hne_ab r₂⟩ :=
          (G.contractEdge_adj_iff).mpr ⟨hne_proj, r₁.1, r₂.1, h12, rfl, rfl⟩
        exact hadjH.reachable.trans ih
    obtain ⟨u₀⟩ := hconn_ab.nonempty
    rw [connected_iff]
    refine ⟨fun c₁ c₂ ↦ ?_, ⟨⟨contractProj s(a, b) u₀.1, hne_ab u₀⟩⟩⟩
    obtain ⟨x₁, hx₁⟩ := Quotient.exists_rep c₁.1
    obtain ⟨x₂, hx₂⟩ := Quotient.exists_rep c₂.1
    have hx₁_ab : x₁ ∈ ({a, b}ᶜ : Set V) := by
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨fun h ↦ c₁.2 ?_, fun h ↦ c₁.2 ?_⟩
      · change c₁.1 = q; rw [← hx₁, h, hqa]; rfl
      · change c₁.1 = q; rw [← hx₁, h, hqa]
        exact (contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap))
    have hx₂_ab : x₂ ∈ ({a, b}ᶜ : Set V) := by
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨fun h ↦ c₂.2 ?_, fun h ↦ c₂.2 ?_⟩
      · change c₂.1 = q; rw [← hx₂, h, hqa]; rfl
      · change c₂.1 = q; rw [← hx₂, h, hqa]
        exact (contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap))
    obtain ⟨p⟩ := hconn_ab.preconnected ⟨x₁, hx₁_ab⟩ ⟨x₂, hx₂_ab⟩
    have hr := hwalk p
    have hc₁_eq : (⟨contractProj s(a, b) x₁, hne_ab ⟨x₁, hx₁_ab⟩⟩ : ({q}ᶜ : Set _)) = c₁ :=
      Subtype.ext hx₁
    have hc₂_eq : (⟨contractProj s(a, b) x₂, hne_ab ⟨x₂, hx₂_ab⟩⟩ : ({q}ᶜ : Set _)) = c₂ :=
      Subtype.ext hx₂
    rwa [hc₁_eq, hc₂_eq] at hr
  · obtain ⟨w, hw⟩ := Quotient.exists_rep q
    have hw_ab : w ≠ a ∧ w ≠ b := by
      refine ⟨fun h ↦ hqa ?_, fun h ↦ hqa ?_⟩
      · rw [← hw, h]; rfl
      · rw [← hw, h]; exact (contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap))
    have hconn_w := ((isVertexConnected_two_iff_card G).mp
      (isVertexConnected_two_of_three h3)).2 w
    have hne_w : ∀ x : ({w}ᶜ : Set V), contractProj s(a, b) x.1 ≠ q := by
      intro x hx
      rw [← hw] at hx
      change contractProj s(a, b) x.1 = contractProj s(a, b) w at hx
      rw [contractProj_eq_iff] at hx
      rcases hx with h | h
      · exact x.2 h
      · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hw_ab.2 h2
        · exact hw_ab.1 h2
    have hwalk : ∀ {r s : ({w}ᶜ : Set V)}, (G.induce ({w}ᶜ : Set V)).Walk r s →
        (H.induce ({q}ᶜ : Set _)).Reachable
          ⟨contractProj s(a, b) r.1, hne_w r⟩ ⟨contractProj s(a, b) s.1, hne_w s⟩ := by
      intro r s p
      induction p with
      | nil => exact .refl _
      | @cons r₁ r₂ _ h12 _ ih =>
        by_cases heq : contractProj s(a, b) r₁.1 = contractProj s(a, b) r₂.1
        · have hsub : (⟨contractProj s(a, b) r₁.1, hne_w r₁⟩ : ({q}ᶜ : Set _)) =
              ⟨contractProj s(a, b) r₂.1, hne_w r₂⟩ := Subtype.ext heq
          rwa [hsub]
        · have hadjH : (H.induce ({q}ᶜ : Set _)).Adj
              ⟨contractProj s(a, b) r₁.1, hne_w r₁⟩ ⟨contractProj s(a, b) r₂.1, hne_w r₂⟩ :=
            (G.contractEdge_adj_iff).mpr ⟨heq, r₁.1, r₂.1, h12, rfl, rfl⟩
          exact hadjH.reachable.trans ih
    obtain ⟨u₀⟩ := hconn_w.nonempty
    rw [connected_iff]
    refine ⟨fun c₁ c₂ ↦ ?_, ⟨⟨contractProj s(a, b) u₀.1, hne_w u₀⟩⟩⟩
    obtain ⟨x₁, hx₁⟩ := Quotient.exists_rep c₁.1
    obtain ⟨x₂, hx₂⟩ := Quotient.exists_rep c₂.1
    have hx₁_w : x₁ ∈ ({w}ᶜ : Set V) := fun h ↦ c₁.2 (by change c₁.1 = q; rw [← hx₁, h, hw])
    have hx₂_w : x₂ ∈ ({w}ᶜ : Set V) := fun h ↦ c₂.2 (by change c₂.1 = q; rw [← hx₂, h, hw])
    obtain ⟨p⟩ := hconn_w.preconnected ⟨x₁, hx₁_w⟩ ⟨x₂, hx₂_w⟩
    have hr := hwalk p
    have hc₁_eq : (⟨contractProj s(a, b) x₁, hne_w ⟨x₁, hx₁_w⟩⟩ : ({q}ᶜ : Set _)) = c₁ :=
      Subtype.ext hx₁
    have hc₂_eq : (⟨contractProj s(a, b) x₂, hne_w ⟨x₂, hx₂_w⟩⟩ : ({q}ᶜ : Set _)) = c₂ :=
      Subtype.ext hx₂
    rwa [hc₁_eq, hc₂_eq] at hr

/-- **Existence of a Same-Endpoint-Color `4`-Coloring on $EP - \{e\}$ (`RGB1-thm:eMPG4`(b) and
Type A existence)**: for any edge `e = ab` of an extremum non-`4`-colorable MPG `EP`, the
edge-deleted graph `G.deleteEdges {s(a, b)}` admits a `4`-coloring `C` with `C a = C b` (obtained
by contracting `e = ab` into an MPG on `|V| - 1` vertices). -/
theorem exists_coloring_eq_on_deleteEdge_of_ep [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) {a b : V} (hab : G.Adj a b) :
    ∃ C : (G.deleteEdges {s(a, b)}).Coloring (Fin 4), C a = C b := by
  let _ := Fintype.ofFinite V
  have hM := hEP.isMPG
  have h2 := hM.2.1
  have hcard5 := five_le_card_of_isExtremumNon4ColorableMPG hEP
  have h3 := isVertexConnected_three_of_isMPG hM (by omega)
  let H := G.contractEdge s(a, b)
  have h2_H : H.IsVertexConnected 2 := isVertexConnected_two_contractEdge_of_three h3 hcard5 hab
  have hmap_G : G.IsMapPlanar := isMapPlanar M (h2.connected (by decide)) ⟨⟨(a, b), hab⟩⟩
  have hW_H : H.IsWagnerPlanar := (hmap_G.of_isMinor hab.isMinor_contractEdge).isWagnerPlanar
  obtain ⟨rotH⟩ := hW_H.hasPlanarRotation_of_isVertexConnected_two h2_H
  have hlt : Nat.card (Quotient (edgeSetoid s(a, b))) < Nat.card V := by
    have hadd := hab.natCard_quotient_edgeSetoid_add_one
    omega
  obtain ⟨CH⟩ := hEP.colorable_four_of_planarMap_lt h2_H (ofPlanarRotation rotH) hlt
  refine ⟨Coloring.mk (fun x ↦ CH (contractProj s(a, b) x)) fun {u v} huv ↦ ?_, ?_⟩
  · rw [deleteEdges_adj, Set.mem_singleton_iff] at huv
    have hne : contractProj s(a, b) u ≠ contractProj s(a, b) v := by
      intro heq
      rw [contractProj_eq_iff] at heq
      rcases heq with rfl | h
      · exact huv.1.ne rfl
      · exact huv.2 h
    exact CH.valid ((G.contractEdge_adj_iff).mpr ⟨hne, u, v, huv.1, rfl, rfl⟩)
  · exact congrArg CH (contractProj_eq_iff.mpr (Or.inr rfl))

/-- **`4`-Colorability of $EP - \{e\}$ (`RGB1-thm:eMPG4`(b))**: deleting any edge `e = ab` from an
extremum non-`4`-colorable MPG `EP` leaves a `4`-colorable graph. -/
theorem colorable_four_deleteEdge_of_ep [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) {a b : V} (hab : G.Adj a b) :
    (G.deleteEdges {s(a, b)}).Colorable 4 :=
  let ⟨C, _⟩ := exists_coloring_eq_on_deleteEdge_of_ep hEP hab
  ⟨C⟩

end SubgraphColorability

/-! ### 4. Minimum Degree `5`, `6 ≤ |V|`, and `≥ 12` Degree-`5` Vertices in $EP$ -/

section MinDegreeFive

variable {V : Type*}

/-- Kempe `2`-color switching on a connected component of the `c₁`-`c₂` subgraph of a `4`-coloring
produces a valid `4`-coloring agreeing outside that component and swapping `c₁` and `c₂` inside. -/
private lemma kempe_switch_coloring {G : SimpleGraph V} (C : G.Coloring (Fin 4))
    (c₁ c₂ : Fin 4) (v₀ : V) :
    let sub : SimpleGraph V :=
      (G.induce {x : V | C x = c₁ ∨ C x = c₂}).map (Function.Embedding.subtype _)
    ∃ C_new : G.Coloring (Fin 4),
      ∀ x, (sub.Reachable v₀ x → C_new x = Equiv.swap c₁ c₂ (C x)) ∧
           (¬ sub.Reachable v₀ x → C_new x = C x) := by
  classical
  intro sub
  have hsub_adj : ∀ {x y : V}, sub.Adj x y ↔
      G.Adj x y ∧ (C x = c₁ ∨ C x = c₂) ∧ (C y = c₁ ∨ C y = c₂) := by
    intro x y
    constructor
    · rintro ⟨_, ⟨a, ha⟩, ⟨b, hb⟩, hab, rfl, rfl⟩
      exact ⟨hab, ha, hb⟩
    · rintro ⟨hab, ha, hb⟩
      exact ⟨hab.ne, ⟨x, ha⟩, ⟨y, hb⟩, hab, rfl, rfl⟩
  let C' : V → Fin 4 := fun x ↦
    if sub.Reachable v₀ x then Equiv.swap c₁ c₂ (C x) else C x
  refine ⟨Coloring.mk C' fun {x y} hxy ↦ ?_,
    fun x ↦ ⟨fun h ↦ by change C' x = _; simp only [C', h, ↓reduceIte],
             fun h ↦ by change C' x = _; simp only [C', h, ↓reduceIte]⟩⟩
  dsimp only [C']
  by_cases hx : sub.Reachable v₀ x <;> by_cases hy : sub.Reachable v₀ y
  · simp only [hx, hy, ↓reduceIte]
    exact fun h ↦ C.valid hxy ((Equiv.swap c₁ c₂).injective h)
  · simp only [hx, hy, ↓reduceIte]
    intro heq
    by_cases hx12 : C x = c₁ ∨ C x = c₂
    · have hy12 : C y = c₁ ∨ C y = c₂ := by
        rw [← heq]
        rcases hx12 with h | h
        · rw [h, Equiv.swap_apply_left]; exact Or.inr rfl
        · rw [h, Equiv.swap_apply_right]; exact Or.inl rfl
      exact hy (hx.trans ((hsub_adj.mpr ⟨hxy, hx12, hy12⟩).reachable))
    · push Not at hx12
      rw [Equiv.swap_apply_of_ne_of_ne hx12.1 hx12.2] at heq
      exact C.valid hxy heq
  · simp only [hx, hy, ↓reduceIte]
    intro heq
    by_cases hy12 : C y = c₁ ∨ C y = c₂
    · have hx12 : C x = c₁ ∨ C x = c₂ := by
        rw [heq]
        rcases hy12 with h | h
        · rw [h, Equiv.swap_apply_left]; exact Or.inr rfl
        · rw [h, Equiv.swap_apply_right]; exact Or.inl rfl
      exact hx (hy.trans ((hsub_adj.mpr ⟨hxy.symm, hy12, hx12⟩).reachable))
    · push Not at hy12
      rw [Equiv.swap_apply_of_ne_of_ne hy12.1 hy12.2] at heq
      exact C.valid hxy heq
  · simp only [hx, hy, ↓reduceIte]
    exact C.valid hxy

/-- In a `2`-connected planar map, the minimal period of `M.rot` at a dart `d` equals
`G.degree d.fst`. -/
private lemma minimalPeriod_rot_eq_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (M : PlanarMap G) (d : G.Dart) :
    Function.minimalPeriod M.rot d = G.degree d.fst := by
  let _ : Finite G.Dart := M.finite_dart
  let _ := Fintype.ofFinite G.Dart
  classical
  let m := Function.minimalPeriod M.rot d
  let S : Finset G.Dart := Finset.univ.filter (fun x : G.Dart ↦ x.fst = d.fst)
  have hS_card : S.card = G.degree d.fst := by
    rw [← G.card_neighborSet_eq_degree, ← Fintype.card_congr (G.dartFstEquivNeighborSet d.fst),
      Fintype.card_subtype]
  let g : Fin m → G.Dart := fun i ↦ (M.rot ^ i.1) d
  have hg_inj : Function.Injective g := fun i j hij ↦ Fin.ext <| by
    have hij' : (⇑M.rot)^[i.1] d = (⇑M.rot)^[j.1] d := by
      simpa only [g, Perm.coe_pow] using hij
    exact Function.iterate_injOn_Iio_minimalPeriod i.2 j.2 hij'
  have himg : Finset.univ.image g = S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, S, Finset.mem_filter]
    constructor
    · rintro ⟨i, rfl⟩; exact rot_pow_fst M d i.1
    · intro hfst
      have hsc : M.rot.SameCycle d x := M.sameCycle_of_fst_eq d x hfst.symm
      obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
      have hpos : 0 < m :=
        Function.minimalPeriod_pos_of_mem_periodicPts (M.rot.injective.mem_periodicPts d)
      refine ⟨⟨n % m, Nat.mod_lt n hpos⟩, ?_⟩
      have hmod : (⇑M.rot)^[n % m] d = (⇑M.rot)^[n] d :=
        Function.iterate_mod_minimalPeriod_eq (f := M.rot) (x := d) (n := n)
      change (M.rot ^ (n % m)) d = x
      rw [Perm.coe_pow, hmod, ← Perm.coe_pow, hn]
  rw [← hS_card, ← himg, Finset.card_image_of_injective _ hg_inj, Finset.card_fin]

/-- **Minimum Degree `5` in $EP$ (`RGB1-thm:V5`)**: every vertex of an extremum non-`4`-colorable
MPG `EP` has degree at least `5`. -/
theorem five_le_degree_of_ep [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (v₀ : V) :
    5 ≤ G.degree v₀ := by
  classical
  have hM := hEP.isMPG
  have h2 := hM.2.1
  have hcard5 := five_le_card_of_isExtremumNon4ColorableMPG hEP
  have hcard4 : 4 ≤ Fintype.card V := by rw [← Nat.card_eq_fintype_card]; omega
  have hdeg3 : 3 ≤ G.degree v₀ := three_le_degree_of_isMPG hM hcard4 v₀
  by_contra hlt5
  obtain ⟨Cdel⟩ := colorable_four_deleteVertex_of_ep hEP v₀
  have hno_free : ∀ k : Fin 4, ∃ u : ({v₀}ᶜ : Set V), G.Adj v₀ u.1 ∧ Cdel u = k := by
    intro k
    by_contra hfree
    push Not at hfree
    apply hEP.not_colorable_four
    refine ⟨Coloring.mk (fun x ↦ if hx : x = v₀ then k else Cdel ⟨x, hx⟩) fun {x y} hxy ↦ ?_⟩
    by_cases hx : x = v₀
    · subst hx
      have hy : y ≠ x := hxy.ne'
      simp only [↓reduceDIte, hy]
      exact (hfree ⟨y, hy⟩ hxy).symm
    · by_cases hy : y = v₀
      · subst hy
        simp only [hx, ↓reduceDIte]
        exact hfree ⟨x, hx⟩ hxy.symm
      · simp only [hx, hy, ↓reduceDIte]
        exact Cdel.valid hxy
  have hdeg4 : G.degree v₀ = 4 := by
    by_contra hne4
    have hdeg3' : G.degree v₀ = 3 := by omega
    let Nfin : Finset ({v₀}ᶜ : Set V) :=
      Finset.univ.filter (fun u : ({v₀}ᶜ : Set V) ↦ G.Adj v₀ u.1)
    have hN_card : Nfin.card = 3 := by
      have himg : Nfin.image Subtype.val = G.neighborFinset v₀ := by
        ext x
        simp only [Nfin, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_neighborFinset, Subtype.exists]
        exact ⟨fun ⟨a, _, ha, heq⟩ ↦ heq ▸ ha, fun hx ↦ ⟨x, hx.ne', hx, rfl⟩⟩
      rw [← Finset.card_image_of_injective Nfin Subtype.val_injective, himg,
        G.card_neighborFinset_eq_degree, hdeg3']
    have hsurj : (Nfin.image Cdel).card = 4 := by
      have huniv : Nfin.image Cdel = Finset.univ := by
        ext k
        simp only [Finset.mem_image, Finset.mem_univ, iff_true, Nfin, Finset.mem_filter, true_and]
        exact hno_free k
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    have hle := Finset.card_image_le (f := Cdel) (s := Nfin)
    omega
  have hpos : 0 < (G.neighborFinset v₀).card := by rw [G.card_neighborFinset_eq_degree]; omega
  obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp hpos
  let e₀ : G.Dart := ⟨(v₀, u₁), (mem_neighborFinset G v₀ u₁).mp hu₁⟩
  have hper4 : Function.minimalPeriod M.rot e₀ = 4 := by
    rw [minimalPeriod_rot_eq_degree M e₀]; exact hdeg4
  let H := G.induce ({v₀}ᶜ : Set V)
  have h3 := isVertexConnected_three_of_isMPG hM (by rw [Nat.card_eq_fintype_card]; omega)
  have h2_H : H.IsVertexConnected 2 := h3.induce_compl_singleton_of_three v₀
  let Mdel := M.deleteVertex h2 v₀
  let rotInv_fst : ∀ i : ℕ, ((M.rot⁻¹ ^ i) e₀).fst = v₀ := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', Perm.mul_apply]
      have h := M.rot_fst (M.rot⁻¹ ((M.rot⁻¹ ^ i) e₀))
      have h' : (M.rot (M.rot⁻¹ ((M.rot⁻¹ ^ i) e₀))).fst = ((M.rot⁻¹ ^ i) e₀).fst := by
        simp only [Perm.inv_def, Equiv.apply_symm_apply]
      rw [h'] at h
      exact h.symm.trans ih
  let f : ℕ → H.Dart := fun i ↦
    let hdisj := M.facePerm_disjoint_of_fst_eq h2 (e := (M.rot⁻¹ ^ i) e₀) (rotInv_fst i)
    dartLiftCompl v₀ (M.facePerm ((M.rot⁻¹ ^ i) e₀)) hdisj.1 hdisj.2
  have hf_fst : ∀ i : ℕ, (f i).fst.1 = ((M.rot⁻¹ ^ i) e₀).snd := fun i ↦ M.facePerm_fst _
  have hf_step : ∀ i : ℕ, Mdel.facePerm (f i) = f (i + 1) := by
    intro i
    apply dartInclCompl_injective v₀
    have htri : (M.facePerm ^ 3) ((M.rot⁻¹ ^ i) e₀) = (M.rot⁻¹ ^ i) e₀ := by
      have h := facePerm_pow_minimalPeriod M ((M.rot⁻¹ ^ i) e₀)
      rwa [hM.2.2 _] at h
    have hfp2 : M.facePerm (M.facePerm ((M.rot⁻¹ ^ i) e₀)) =
        (M.rot⁻¹ ((M.rot⁻¹ ^ i) e₀)).symm := by
      apply M.facePerm.injective
      have h1 : M.facePerm (M.facePerm (M.facePerm ((M.rot⁻¹ ^ i) e₀))) = (M.rot⁻¹ ^ i) e₀ := by
        simpa [show 3 = 2 + 1 by rfl, pow_succ', pow_two, Perm.mul_apply] using htri
      rw [h1, M.facePerm_apply, Dart.symm_symm]
      simp only [Perm.inv_def, Equiv.apply_symm_apply]
    have hsnd : (M.facePerm (dartInclCompl v₀ (f i))).snd = v₀ := by
      change (M.facePerm (M.facePerm ((M.rot⁻¹ ^ i) e₀))).snd = v₀
      rw [hfp2]
      change (M.rot⁻¹ ((M.rot⁻¹ ^ i) e₀)).fst = v₀
      rw [← Perm.mul_apply, ← pow_succ']
      exact rotInv_fst (i + 1)
    rw [M.deleteVertex_facePerm_of_snd_eq h2 hsnd]
    change M.facePerm (M.facePerm (M.facePerm ((M.rot⁻¹ ^ i) e₀))).symm =
      M.facePerm ((M.rot⁻¹ ^ (i + 1)) e₀)
    rw [hfp2, Dart.symm_symm, pow_succ', Perm.mul_apply]
  have hf_pow : ∀ i : ℕ, (Mdel.facePerm ^ i) (f 0) = f i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Perm.mul_apply, ih, hf_step i]
  let ρinv : Perm G.Dart := M.rot⁻¹
  have hmin_inv : Function.minimalPeriod ρinv e₀ = 4 := by
    have hinv : ∀ n, Function.IsPeriodicPt ρinv n e₀ ↔ Function.IsPeriodicPt M.rot n e₀ := by
      intro n
      simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]
      constructor
      · intro h
        have h' := congrArg (M.rot ^ n) h
        dsimp only [ρinv] at h'
        rw [← Perm.mul_apply, inv_pow, mul_inv_cancel, Perm.one_apply] at h'
        exact h'.symm
      · intro h
        have h' := congrArg (ρinv ^ n) h
        dsimp only [ρinv] at h' ⊢
        rw [← Perm.mul_apply, inv_pow, inv_mul_cancel, Perm.one_apply] at h'
        exact h'.symm
    rw [← hper4]
    exact Function.minimalPeriod_eq_minimalPeriod_iff.mpr hinv
  have hf_inj : ∀ i j : ℕ, i < 4 → j < 4 → (f i).fst = (f j).fst → i = j := by
    intro i j hi hj heq
    have hsnd : ((ρinv ^ i) e₀).snd = ((ρinv ^ j) e₀).snd := by
      have := congrArg Subtype.val heq
      rwa [hf_fst i, hf_fst j] at this
    have hdart : (ρinv ^ i) e₀ = (ρinv ^ j) e₀ :=
      Dart.ext _ _ (Prod.ext ((rotInv_fst i).trans (rotInv_fst j).symm) hsnd)
    exact Function.iterate_injOn_Iio_minimalPeriod (f := ρinv) (x := e₀)
      (hmin_inv ▸ hi) (hmin_inv ▸ hj) (by simpa only [Perm.coe_pow] using hdart)
  let v : Fin 4 → ({v₀}ᶜ : Set V) := fun i ↦ (f i.1).fst
  have hv_adj : ∀ i : Fin 4, G.Adj v₀ (v i).1 := fun i ↦ by
    change G.Adj v₀ (f i.1).fst.1
    rw [hf_fst i.1, ← rotInv_fst i.1]
    exact ((M.rot⁻¹ ^ i.1) e₀).adj
  have hv_inj : Function.Injective v := fun i j hij ↦ Fin.ext (hf_inj i.1 j.1 i.2 j.2 hij)
  have hnbr_mem : ∀ u : ({v₀}ᶜ : Set V), G.Adj v₀ u.1 → ∃ i : Fin 4, v i = u := by
    intro u hu
    let Nfin : Finset ({v₀}ᶜ : Set V) :=
      Finset.univ.filter (fun w : ({v₀}ᶜ : Set V) ↦ G.Adj v₀ w.1)
    have hN_card : Nfin.card = 4 := by
      have himg : Nfin.image Subtype.val = G.neighborFinset v₀ := by
        ext x
        simp only [Nfin, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_neighborFinset, Subtype.exists]
        exact ⟨fun ⟨a, _, ha, heq⟩ ↦ heq ▸ ha, fun hx ↦ ⟨x, hx.ne', hx, rfl⟩⟩
      rw [← Finset.card_image_of_injective Nfin Subtype.val_injective, himg,
        G.card_neighborFinset_eq_degree, hdeg4]
    have hsub : Finset.univ.image v ⊆ Nfin := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_adj i⟩
    have heq : Finset.univ.image v = Nfin :=
      Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_image_of_injective _ hv_inj, Finset.card_fin, hN_card])
    have hu_img : u ∈ Finset.univ.image v := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
    rcases Finset.mem_image.mp hu_img with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  have hCv_surj : Function.Surjective (fun i : Fin 4 ↦ Cdel (v i)) := by
    intro k
    obtain ⟨u, hu_adj, hu_col⟩ := hno_free k
    obtain ⟨i, rfl⟩ := hnbr_mem u hu_adj
    exact ⟨i, hu_col⟩
  have hCv_inj : Function.Injective (fun i : Fin 4 ↦ Cdel (v i)) :=
    Finite.injective_iff_surjective.mpr hCv_surj
  have hex_kempe : ∀ (i j : Fin 4), i ≠ j →
      ∃ P : H.Walk (v i) (v j), ∀ x ∈ P.support, Cdel x = Cdel (v i) ∨ Cdel x = Cdel (v j) := by
    intro i j hij
    let c₁ := Cdel (v i)
    let c₂ := Cdel (v j)
    let sub : SimpleGraph ({v₀}ᶜ : Set V) :=
      (H.induce {x : ({v₀}ᶜ : Set V) | Cdel x = c₁ ∨ Cdel x = c₂}).map
        (Function.Embedding.subtype _)
    by_cases hreach : sub.Reachable (v i) (v j)
    · obtain ⟨p⟩ := hreach
      let hom : sub →g H :=
        ⟨id, fun {x y} hxy ↦ by
          rcases hxy with ⟨_, a, b, hab, rfl, rfl⟩
          exact hab⟩
      refine ⟨p.map hom, fun x hx ↦ ?_⟩
      have hx' : x ∈ p.support := by
        rw [Walk.support_map, List.mem_map] at hx
        rcases hx with ⟨y, hy, rfl⟩
        exact hy
      have hsupp : ∀ {r s : ({v₀}ᶜ : Set V)} (q : sub.Walk r s),
          (Cdel r = c₁ ∨ Cdel r = c₂) → ∀ z ∈ q.support, Cdel z = c₁ ∨ Cdel z = c₂ := by
        intro r s q
        induction q with
        | nil => intro hr z hz; simpa [List.mem_singleton.mp hz] using hr
        | @cons r₁ r₂ _ h12 _ ih =>
          intro hr₁ z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hr₁
          · rcases h12 with ⟨_, _, b, _, _, hb⟩
            have hr₂ : Cdel r₂ = c₁ ∨ Cdel r₂ = c₂ := hb ▸ b.2
            exact ih hr₂ z hz'
      exact hsupp p (Or.inl rfl) x hx'
    · exfalso
      obtain ⟨Cnew, hCnew⟩ := kempe_switch_coloring Cdel c₁ c₂ (v i)
      have hfree : ∀ u : ({v₀}ᶜ : Set V), G.Adj v₀ u.1 → Cnew u ≠ c₁ := by
        intro u hu
        obtain ⟨k, rfl⟩ := hnbr_mem u hu
        by_cases hmem : sub.Reachable (v i) (v k)
        · rw [(hCnew (v k)).1 hmem]
          by_cases hki : k = i
          · subst hki; rw [Equiv.swap_apply_left]; exact fun h ↦ hij (hCv_inj h).symm
          · by_cases hkj : k = j
            · subst hkj; exact (hreach hmem).elim
            · have hne1 : Cdel (v k) ≠ c₁ := fun h ↦ hki (hCv_inj h)
              have hne2 : Cdel (v k) ≠ c₂ := fun h ↦ hkj (hCv_inj h)
              rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]; exact hne1
        · rw [(hCnew (v k)).2 hmem]
          have hki : k ≠ i := fun h ↦ hmem (h ▸ .refl _)
          exact fun h ↦ hki (hCv_inj h)
      apply hEP.not_colorable_four
      refine ⟨Coloring.mk (fun x ↦ if hx : x = v₀ then c₁ else Cnew ⟨x, hx⟩) fun {x y} hxy ↦ ?_⟩
      by_cases hx : x = v₀
      · subst hx
        have hy : y ≠ x := hxy.ne'
        simp only [↓reduceDIte, hy]
        exact (hfree ⟨y, hy⟩ hxy).symm
      · by_cases hy : y = v₀
        · subst hy
          simp only [hx, ↓reduceDIte]
          exact hfree ⟨x, hx⟩ hxy.symm
        · simp only [hx, hy, ↓reduceDIte]
          exact Cnew.valid hxy
  obtain ⟨P, hP⟩ := hex_kempe 0 2 (by decide)
  obtain ⟨Q, hQ⟩ := hex_kempe 1 3 (by decide)
  have hper_f0 : Function.minimalPeriod Mdel.facePerm (f 0) = 4 := by
    have hpow4 : (Mdel.facePerm ^ 4) (f 0) = f 0 := by
      rw [hf_pow 4]
      apply dartInclCompl_injective v₀
      change M.facePerm ((ρinv ^ 4) e₀) = M.facePerm ((ρinv ^ 0) e₀)
      have h4 : (ρinv ^ 4) e₀ = e₀ := by
        have h := Function.iterate_minimalPeriod (f := ρinv) (x := e₀)
        rw [hmin_inv] at h
        simpa only [Perm.coe_pow] using h
      rw [h4, pow_zero, Perm.one_apply]
    have hper4' : Function.IsPeriodicPt Mdel.facePerm 4 (f 0) := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]
      exact hpow4
    have hle4 := hper4'.minimalPeriod_le (by decide)
    have hge3 := three_le_minimalPeriod_facePerm h2_H Mdel (f 0)
    have hne3 : Function.minimalPeriod Mdel.facePerm (f 0) ≠ 3 := fun h3p ↦ by
      have hfix := facePerm_pow_minimalPeriod Mdel (f 0)
      rw [h3p, hf_pow 3] at hfix
      have h03 := hf_inj 3 0 (by decide) (by decide) (congrArg (fun x : H.Dart ↦ x.fst) hfix)
      omega
    omega
  have hp0 : v 0 = ((Mdel.facePerm ^ 0) (f 0)).fst := by rw [hf_pow 0]; rfl
  have hp2 : v 2 = ((Mdel.facePerm ^ 2) (f 0)).fst := by rw [hf_pow 2]; rfl
  have hq1 : v 1 = ((Mdel.facePerm ^ 1) (f 0)).fst := by rw [hf_pow 1]; rfl
  have hq3 : v 3 = ((Mdel.facePerm ^ 3) (f 0)).fst := by rw [hf_pow 3]; rfl
  let hp_cast : H.Walk ((Mdel.facePerm ^ 0) (f 0)).fst ((Mdel.facePerm ^ 2) (f 0)).fst :=
    P.copy hp0 hp2
  let hq_cast : H.Walk ((Mdel.facePerm ^ 1) (f 0)).fst ((Mdel.facePerm ^ 3) (f 0)).fst :=
    Q.copy hq1 hq3
  have hdisj_PQ : Disjoint (Set.range fun x : {w // w ∈ hp_cast.support} ↦ x.1)
      (Set.range fun y : {w // w ∈ hq_cast.support} ↦ y.1) := by
    rw [Set.disjoint_left]
    intro x hx_p hx_q
    rcases hx_p with ⟨⟨u, hxP⟩, hu_eq⟩
    rcases hx_q with ⟨⟨w, hxQ⟩, hw_eq⟩
    have hxP' : x ∈ P.support := by rw [← hu_eq]; rwa [Walk.support_copy] at hxP
    have hxQ' : x ∈ Q.support := by rw [← hw_eq]; rwa [Walk.support_copy] at hxQ
    rcases hP x hxP' with h1 | h1 <;> rcases hQ x hxQ' with h2' | h2'
    · exact absurd (hCv_inj (h1.symm.trans h2')) (by decide)
    · exact absurd (hCv_inj (h1.symm.trans h2')) (by decide)
    · exact absurd (hCv_inj (h1.symm.trans h2')) (by decide)
    · exact absurd (hCv_inj (h1.symm.trans h2')) (by decide)
  exact not_disjoint_alternating_face_quad h2_H Mdel (f 0) (k₀ := 0) (k₁ := 1) (k₂ := 2) (k₃ := 3)
    (by decide) (by decide) (by decide) (by rw [hper_f0]; decide) hp_cast hq_cast hdisj_PQ

/-- Every extremum non-`4`-colorable MPG has at least `6` vertices (in fact at least `12`!). -/
theorem six_le_card_of_ep [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) : 6 ≤ Nat.card V := by
  let _ := Fintype.ofFinite V
  classical
  have hcard5 := five_le_card_of_isExtremumNon4ColorableMPG hEP
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by rw [← Nat.card_eq_fintype_card]; omega)
  obtain ⟨v₀⟩ := hne
  have hdeg5 : 5 ≤ G.degree v₀ := five_le_degree_of_ep hEP v₀
  have hlt : G.degree v₀ < Fintype.card V := G.degree_lt_card_verts v₀
  rw [Nat.card_eq_fintype_card]
  omega

/-- **At Least `12` Degree-`5` Vertices in $EP$ (`RGB2_nolineno.tex:118`)**: in any extremum
non-`4`-colorable MPG `EP`, Euler's formula `∑ v, deg(v) = 6|V| - 12` together with
`∀ v, 5 ≤ deg(v)` forces at least `12` vertices of degree `5` (and hence `12 ≤ |V|`). -/
theorem twelve_le_card_deg_five_of_ep [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) :
    12 ≤ (Finset.univ.filter (fun v : V ↦ G.degree v = 5)).card := by
  have hsum_deg : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hE : G.edgeFinset.card = 3 * Fintype.card V - 6 := by
    have h := hEP.isMPG.ncard_edgeSet_eq
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at h
    exact h
  have hcard6 : 6 ≤ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card]; exact six_le_card_of_ep hEP
  let D5 := Finset.univ.filter (fun v : V ↦ G.degree v = 5)
  let D6 := Finset.univ.filter (fun v : V ↦ ¬ G.degree v = 5)
  have hpart_sum : (∑ v ∈ D5, G.degree v) + (∑ v ∈ D6, G.degree v) = ∑ v : V, G.degree v :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : V ↦ G.degree v = 5)
      (fun v : V ↦ G.degree v)
  have hpart_card : D5.card + D6.card = Fintype.card V := by
    simpa [D5, D6] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (p := fun v : V ↦ G.degree v = 5)
  have hD5_sum : ∑ v ∈ D5, G.degree v = 5 * D5.card := by
    calc ∑ v ∈ D5, G.degree v = ∑ _ ∈ D5, 5 :=
          Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
      _ = 5 * D5.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hD6_sum : 6 * D6.card ≤ ∑ v ∈ D6, G.degree v := by
    calc 6 * D6.card = ∑ _ ∈ D6, 6 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ D6, G.degree v := Finset.sum_le_sum fun v hv ↦ by
          have h5 := five_le_degree_of_ep hEP v
          have hne5 := (Finset.mem_filter.mp hv).2
          omega
  change 12 ≤ D5.card
  omega

/-- Every extremum non-`4`-colorable MPG has at least `12` vertices. -/
theorem twelve_le_card_of_ep [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) : 12 ≤ Nat.card V := by
  let _ := Fintype.ofFinite V
  classical
  have h12 := twelve_le_card_deg_five_of_ep hEP
  have hle : (Finset.univ.filter (fun v : V ↦ G.degree v = 5)).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  rw [Nat.card_eq_fintype_card]
  omega

end MinDegreeFive

end Papers.arxiv_2309_09999
