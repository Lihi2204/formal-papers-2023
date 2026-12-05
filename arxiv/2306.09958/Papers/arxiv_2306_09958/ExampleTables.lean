module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Miroslav Kolařík, Helmut
   Länger, "Special filters in bounded lattices", arXiv:2306.09958,
   https://arxiv.org/abs/2306.09958. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09958.Annihilator
public import Papers.arxiv_2306_09958.LatticeExamples

/-!
# Concrete Lattice Tables, Non-Pseudocomplementability, and Closed Filters

This module verifies all concrete maximal-annihilator, double-annihilator, polar, dense-element,
sharp-element, non-pseudocomplementability, and closed-filter computations for the six finite
non-distributive bounded lattices `Fig1`–`Fig6` of Chajda–Kolařík–Länger (`arXiv:2306.09958`,
`main.tex`).

## Main declarations

- `HasPseudocomplements`, `ComplPseudocomplementedLattice.hasPseudocomplements`:
  bounded-lattice pseudocomplementability predicate, bridge from
  `ComplPseudocomplementedLattice`, and proofs
  `not_hasPseudocomplements_fig1`–`not_hasPseudocomplements_fig5` (contrasted with
  `hasPseudocomplements_fig6`).
- `elemAnn_fig1`–`elemAnn_fig6`, `elemDoubleAnn_fig1`–`elemDoubleAnn_fig6`,
  `elemPolarBar_fig1`–`elemPolarBar_fig6`, `denseSet_fig1`–`denseSet_fig6`,
  `sharpSet_fig1`–`sharpSet_fig6`: complete table characterizations across `Fig1`–`Fig6`.
- `example_2_1_i`–`example_2_1_iv`: failure of pseudocomplement laws and preservation of `≤_1` /
  `=_1` relations on `Fig1`.
- `remark_2_5`, `fig2_polarBar_cond`, `isDFilter_principal_fig2_a`, `polarBar_fig2_ab`,
  `isDFilter_polarBarFilter_fig2_ab`, `polarD_fig2_ab`: non-sublattice sharp set and `D`-filter
  verification on `Fig2`.
- `polarBar_principal_eq_polarD_principal_fig5`, `elemPolarBar_eq_elemPolarD_fig5`,
  `inter_principal_subset_denseSet_fig5_iff`, `principal_subset_polarBar_principal_fig5_iff`,
  `example_3_7`: polar and intersection equivalences on `Fig5`.
- `isClosedSet_principal_fig1_iff`–`isClosedSet_principal_fig6_iff` and
  `isClosedSet_filter_fig1_iff`–`isClosedSet_filter_fig6_iff`: full classification of closed
  filters on `Fig1`–`Fig6`.

## Source correspondence

From `main.tex` (`arXiv:2306.09958`):

- Example 2.1 (`Fig1`, lines 146–209): `not_hasPseudocomplements_fig1`, `elemAnn_fig1`,
  `elemDoubleAnn_fig1`, `elemPolarBar_fig1`, `denseSet_fig1`, `sharpSet_fig1`,
  `example_2_1_i`–`example_2_1_iv`.
- Remark 2.5 (lines 289–291): `remark_2_5`.
- Example 2.8 (`Fig2`, lines 321–376): `not_hasPseudocomplements_fig2`, `elemAnn_fig2`,
  `elemDoubleAnn_fig2`, `elemPolarBar_fig2`, `denseSet_fig2`, `sharpSet_fig2`,
  `fig2_polarBar_cond`, `isDFilter_principal_fig2_a`, `polarBar_fig2_ab`,
  `isDFilter_polarBarFilter_fig2_ab`, `polarD_fig2_ab`.
- Example 3.4(ii) (`Fig3`, lines 431–486): `not_hasPseudocomplements_fig3`, `elemAnn_fig3`,
  `elemDoubleAnn_fig3`, `elemPolarBar_fig3`, `denseSet_fig3`, `sharpSet_fig3`.
- Theorem 3.5 (`Fig4`, lines 494–554): `not_hasPseudocomplements_fig4`, `elemAnn_fig4`,
  `elemDoubleAnn_fig4`, `elemPolarBar_fig4`, `denseSet_fig4`, `sharpSet_fig4`.
- Example 3.7 (`\label{exam2b}`, `Fig5`, lines 595–642): `not_hasPseudocomplements_fig5`,
  `elemAnn_fig5`, `elemDoubleAnn_fig5`, `elemPolarBar_fig5`, `denseSet_fig5`, `sharpSet_fig5`,
  `polarBar_principal_eq_polarD_principal_fig5`, `elemPolarBar_eq_elemPolarD_fig5`, `example_3_7`.
- Example 5.2 (`Fig6`, lines 797–830): `elemAnn_fig6`, `elemDoubleAnn_fig6`,
  `elemPolarBar_fig6`, `denseSet_fig6`, `sharpSet_fig6`, `hasPseudocomplements_fig6`.
- Example 5.4 (closed-filter table, lines 840–854): `isClosedSet_principal_fig1_iff`–
  `isClosedSet_principal_fig5_iff` and `isClosedSet_filter_fig1_iff`–`isClosedSet_filter_fig5_iff`.

## Formalization Notes

Two groups of table discrepancies in `main.tex` (`arXiv:2306.09958`)
are verified and proved directly on `Fig1` and `Fig5`:

1. **Example 2.1 (`Fig1`, `main.tex` lines 195–202)**:
   - Because `Fig1.a ≤ Fig1.e` and `Fig1.a ≤ Fig1.c`, we have `Fig1.e ⊓ Fig1.c = Fig1.a ≠ ⊥`,
     so `elemAnn Fig1.e = {.b}` (`elemAnn_fig1_e`, contrasting with `c` on line 195; witness
     `elemAnn_fig1_e_ne_singleton_c`), `elemDoubleAnn Fig1.e = {.e, .g}` (`elemDoubleAnn_fig1_e`,
     contrasting with `g` on line 197; witness `elemDoubleAnn_fig1_e_ne_singleton_g`), and
     consequently `elemPolarBar Fig1.e = {.a, .b, .c, .d, .e, .f, .g, .one}`
     (`elemPolarBar_fig1_e`; witness `elemPolarBar_fig1_e_ne`), as well as
     `elemPolarBar Fig1.d = elemPolarBar Fig1.g = {.a, .b, .c, .e, .f, .one}`
     (`elemPolarBar_fig1_d`, `elemPolarBar_fig1_g`; witnesses `elemPolarBar_fig1_d_ne` and
     `elemPolarBar_fig1_g_ne`, since `e ∈ elemDoubleAnn Fig1.e` satisfies `e ⊔ g = 1`, contrasting
     with `abcf1` on line 199).
   - On line 197 under `x = 1`, `1^{00}` is printed as `F_0` instead of `1`
     (`elemDoubleAnn_fig1_one` and witness `elemDoubleAnn_fig1_one_ne_principal_zero`).
   - On line 202, `S` is printed as `{0, b, c, g, 1}` omitting `a`, whereas line 197 already lists
     `a^{00} = a` (`sharpSet_fig1`, `a_mem_sharpSet_fig1`, and witness `sharpSet_fig1_ne`).
2. **Example 5.4 (closed-filter table, `main.tex` lines 844 and 852)**:
   - On line 844 (`Fig1`, printed `F_0, F_d, F_f, F_1`), the closed filters are `{F_0, F_d, F_1}`
     (`isClosedSet_filter_fig1_iff`); `F_f` is not closed because
     `polarBar (polarBar F_f) = {.e, .f, .one} ≠ F_f` (`not_isClosedSet_principal_fig1_f`,
     `polarBar_polarBar_principal_fig1_f`).
   - On line 852 (`Fig5`, printed `F_0, F_b, F_c, F_d, F_1`), the closed filters are
     `{F_0, F_a, F_b, F_c, F_1}` (`isClosedSet_filter_fig5_iff`); `F_a` is closed
     (`isClosedSet_principal_fig5_a`, matching line 739), while `F_d` is not closed because
     `polarBar (polarBar F_d) = {.a, .d, .one} = F_a ≠ F_d` (`not_isClosedSet_principal_fig5_d`,
     `polarBar_polarBar_principal_fig5_d`).
-/

@[expose] public section

namespace Papers.arxiv_2306_09958

open PaperLib

/-! ### Private Finite Lattice Table Reflection Helpers -/

section ComputationalHelpers

private def maxBool {L : Type*} [LE L] [DecidableLE L]
    (elems : List L) (p : L → Bool) (x : L) : Bool :=
  p x && elems.all fun y ↦ !(p y && decide (x ≤ y)) || decide (y ≤ x)

private def elemAnnBool {L : Type*} [Lattice L] [OrderBot L] [DecidableEq L] [DecidableLE L]
    (elems : List L) (z x : L) : Bool :=
  maxBool elems (fun y ↦ decide (y ⊓ z = ⊥)) x

private def listAnnBool {L : Type*} [Lattice L] [OrderBot L] [DecidableEq L]
    (ann : List L) (x : L) : Bool :=
  ann.all fun y ↦ decide (x ⊓ y = ⊥)

private def elemDoubleAnnBool {L : Type*} [Lattice L] [OrderBot L] [DecidableEq L] [DecidableLE L]
    (elems ann : List L) (x : L) : Bool :=
  maxBool elems (listAnnBool ann) x

private def elemPolarBarBool {L : Type*} [Lattice L] [OrderTop L] [DecidableEq L]
    (dAnnX dAnnZ : List L) : Bool :=
  dAnnX.any fun u ↦ dAnnZ.any fun v ↦ decide (u ⊔ v = ⊤)

private def polarBarList {L : Type*} [DecidableEq L]
    (elems : List L) (polarFn : L → List L) (pA : L → Bool) : List L :=
  elems.filter fun x ↦ elems.all fun y ↦ !pA y || (polarFn y).contains x

private lemma maximal_iff_maxBool {L : Type*} [LE L] [DecidableLE L]
    (elems : List L) (hc : ∀ x, x ∈ elems) {P : L → Prop} {p : L → Bool}
    (hp : ∀ x, P x ↔ p x = true) (x : L) :
    Maximal P x ↔ maxBool elems p x = true := by
  simp only [maxBool, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  refine ⟨fun ⟨hxP, hxMax⟩ ↦ ⟨(hp x).mp hxP, fun y _ ↦ ?_⟩, fun ⟨hpx, hmax⟩ ↦ ⟨(hp x).mpr hpx, ?_⟩⟩
  · by_cases hy : (p y && decide (x ≤ y)) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hy
      exact Or.inr (hxMax ((hp y).mpr hy.1) hy.2)
    · exact Or.inl (Bool.eq_false_iff.mpr hy)
  · intro y hyP hxy
    rcases hmax y (hc y) with hfalse | hle
    · have hyb : (p y && decide (x ≤ y)) = true := by
        simp [(hp y).mp hyP, hxy]
      exact absurd (hyb.symm.trans hfalse) (by decide)
    · exact hle

private lemma mem_elemAnn_iff_bool {L : Type*} [Lattice L] [OrderBot L]
    [DecidableEq L] [DecidableLE L] (elems : List L) (hc : ∀ x, x ∈ elems) (z x : L) :
    x ∈ elemAnn z ↔ elemAnnBool elems z x = true := by
  rw [mem_elemAnn_iff]
  refine maximal_iff_maxBool elems hc (fun y ↦ ?_) x
  rw [mem_annihilator_iff, decide_eq_true_eq]
  simp only [Set.mem_singleton_iff, forall_eq]

private lemma elemAnn_eq_memList {L : Type*} [Lattice L] [OrderBot L]
    [DecidableEq L] [DecidableLE L] (elems : List L) (hc : ∀ x, x ∈ elems) (annFn : L → List L)
    (hcheck : elems.all (fun z ↦ elems.all fun x ↦
      elemAnnBool elems z x == (annFn z).contains x) = true) (z : L) :
    elemAnn z = {x : L | x ∈ annFn z} := by
  ext x
  have hz := List.all_eq_true.mp hcheck z (hc z)
  have hx := List.all_eq_true.mp hz x (hc x)
  simp only [beq_iff_eq, List.contains_eq_mem] at hx
  rw [mem_elemAnn_iff_bool elems hc, hx]
  exact decide_eq_true_iff

private lemma mem_elemDoubleAnn_iff_bool {L : Type*} [Lattice L] [OrderBot L]
    [DecidableEq L] [DecidableLE L] (elems : List L) (hc : ∀ x, x ∈ elems)
    {annFn : L → List L} (hAnn : ∀ z, elemAnn z = {x : L | x ∈ annFn z}) (z x : L) :
    x ∈ elemDoubleAnn z ↔ elemDoubleAnnBool elems (annFn z) x = true := by
  rw [← maxAnn_elemAnn, mem_maxAnn_iff]
  refine maximal_iff_maxBool elems hc (fun y ↦ ?_) x
  rw [mem_annihilator_iff, hAnn z]
  simp only [listAnnBool, List.all_eq_true, decide_eq_true_eq]
  rfl

private lemma elemDoubleAnn_eq_memList {L : Type*} [Lattice L] [OrderBot L]
    [DecidableEq L] [DecidableLE L] (elems : List L) (hc : ∀ x, x ∈ elems)
    {annFn : L → List L} (hAnn : ∀ z, elemAnn z = {x : L | x ∈ annFn z}) (dAnnFn : L → List L)
    (hcheck : elems.all (fun z ↦ elems.all fun x ↦
      elemDoubleAnnBool elems (annFn z) x == (dAnnFn z).contains x) = true) (z : L) :
    elemDoubleAnn z = {x : L | x ∈ dAnnFn z} := by
  ext x
  have hz := List.all_eq_true.mp hcheck z (hc z)
  have hx := List.all_eq_true.mp hz x (hc x)
  simp only [beq_iff_eq, List.contains_eq_mem] at hx
  rw [mem_elemDoubleAnn_iff_bool elems hc hAnn, hx]
  exact decide_eq_true_iff

private lemma mem_elemPolarBar_iff_bool {L : Type*} [Lattice L] [BoundedOrder L] [DecidableEq L]
    {dAnnFn : L → List L} (hDAnn : ∀ z, elemDoubleAnn z = {x : L | x ∈ dAnnFn z}) (z x : L) :
    x ∈ elemPolarBar z ↔ elemPolarBarBool (dAnnFn x) (dAnnFn z) = true := by
  rw [mem_elemPolarBar_iff, mem_setSup_iff, hDAnn x, hDAnn z]
  simp only [elemPolarBarBool, List.any_eq_true, decide_eq_true_eq]
  rfl

private lemma elemPolarBar_eq_memList {L : Type*} [Lattice L] [BoundedOrder L] [DecidableEq L]
    (elems : List L) (hc : ∀ x, x ∈ elems) {dAnnFn : L → List L}
    (hDAnn : ∀ z, elemDoubleAnn z = {x : L | x ∈ dAnnFn z}) (polarFn : L → List L)
    (hcheck : elems.all (fun z ↦ elems.all fun x ↦
      elemPolarBarBool (dAnnFn x) (dAnnFn z) == (polarFn z).contains x) = true) (z : L) :
    elemPolarBar z = {x : L | x ∈ polarFn z} := by
  ext x
  have hz := List.all_eq_true.mp hcheck z (hc z)
  have hx := List.all_eq_true.mp hz x (hc x)
  simp only [beq_iff_eq, List.contains_eq_mem] at hx
  rw [mem_elemPolarBar_iff_bool hDAnn, hx]
  exact decide_eq_true_iff

private lemma list_mem_eq_singleton_iff_bool {L : Type*} [DecidableEq L]
    (elems : List L) (hc : ∀ x, x ∈ elems) (l : List L) (y : L) :
    ({x : L | x ∈ l} : Set L) = {y} ↔
      elems.all (fun x ↦ l.contains x == decide (x = y)) = true := by
  rw [List.all_eq_true, Set.ext_iff]
  simp only [beq_iff_eq, List.contains_eq_mem, decide_eq_decide, Set.mem_singleton_iff]
  exact ⟨fun h x _ ↦ h x, fun h x ↦ h x (hc x)⟩

private lemma denseSet_eq_list {L : Type*} [Lattice L] [OrderBot L] [DecidableEq L]
    (elems : List L) (hc : ∀ x, x ∈ elems) {annFn : L → List L}
    (hAnn : ∀ z, elemAnn z = {x : L | x ∈ annFn z}) (expected : List L)
    (hcheck : elems.all (fun z ↦
      (elems.all fun x ↦ (annFn z).contains x == decide (x = ⊥)) ==
        expected.contains z) = true) :
    denseSet L = {z : L | z ∈ expected} := by
  ext z
  have hz := congrArg (· = true) (beq_iff_eq.mp (List.all_eq_true.mp hcheck z (hc z)))
  simp only [List.contains_eq_mem, decide_eq_true_eq] at hz
  rw [mem_denseSet_iff, isDenseElem_iff, hAnn z,
    list_mem_eq_singleton_iff_bool elems hc (annFn z) ⊥]
  exact eq_iff_iff.mp hz

private lemma sharpSet_eq_list {L : Type*} [Lattice L] [OrderBot L] [DecidableEq L]
    (elems : List L) (hc : ∀ x, x ∈ elems) {dAnnFn : L → List L}
    (hDAnn : ∀ z, elemDoubleAnn z = {x : L | x ∈ dAnnFn z}) (expected : List L)
    (hcheck : elems.all (fun z ↦
      (elems.all fun x ↦ (dAnnFn z).contains x == decide (x = z)) ==
        expected.contains z) = true) :
    sharpSet L = {z : L | z ∈ expected} := by
  ext z
  have hz := congrArg (· = true) (beq_iff_eq.mp (List.all_eq_true.mp hcheck z (hc z)))
  simp only [List.contains_eq_mem, decide_eq_true_eq] at hz
  rw [mem_sharpSet_iff, isSharpElem_iff, hDAnn z,
    list_mem_eq_singleton_iff_bool elems hc (dAnnFn z) z]
  exact eq_iff_iff.mp hz

private lemma set_eq_principal_of_memList {L : Type*} [Lattice L] [DecidableEq L] [DecidableLE L]
    (elems : List L) (hc : ∀ x, x ∈ elems) {S : Set L} {l : List L}
    (hS : S = {x : L | x ∈ l}) (z : L)
    (hcheck : elems.all (fun x ↦ l.contains x == decide (z ≤ x)) = true) :
    S = (Order.PFilter.principal z : Set L) := by
  rw [hS]
  ext x
  have hx := List.all_eq_true.mp hcheck x (hc x)
  simp only [beq_iff_eq, List.contains_eq_mem, decide_eq_decide] at hx
  rw [SetLike.mem_coe, Order.PFilter.mem_principal, ← hx]
  rfl

private lemma set_eq_univ_of_memList {L : Type*} [DecidableEq L]
    (elems : List L) (hc : ∀ x, x ∈ elems) {S : Set L} {l : List L}
    (hS : S = {x : L | x ∈ l}) (hcheck : elems.all (fun x ↦ l.contains x) = true) :
    S = Set.univ := by
  rw [hS]
  ext x
  have hx := List.all_eq_true.mp hcheck x (hc x)
  simp only [List.contains_eq_mem, decide_eq_true_eq] at hx
  exact iff_of_true hx trivial

private lemma mem_polarBar_iff_polarBarList {L : Type*} [Lattice L] [BoundedOrder L] [DecidableEq L]
    (elems : List L) (hc : ∀ x, x ∈ elems) {polarFn : L → List L}
    (hPolar : ∀ z, elemPolarBar z = {x : L | x ∈ polarFn z})
    {A : Set L} {pA : L → Bool} (hA : ∀ x, x ∈ A ↔ pA x = true) (x : L) :
    x ∈ polarBar A ↔ x ∈ polarBarList elems polarFn pA := by
  simp only [polarBarList, List.mem_filter, hc x, true_and, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq]
  rw [mem_polarBar_iff]
  refine ⟨fun h y _ ↦ ?_, fun h y hy ↦ ?_⟩
  · by_cases hyA : pA y = true
    · right
      have hx : x ∈ elemPolarBar y := mem_elemPolarBar_iff.mpr (h y ((hA y).mpr hyA))
      rwa [hPolar y] at hx
    · exact Or.inl (Bool.eq_false_iff.mpr hyA)
  · obtain hfalse | hmem := h y (hc y)
    · exact absurd ((hA y).mp hy) (by simp [hfalse])
    · rw [← mem_elemPolarBar_iff, hPolar y]
      exact hmem

private lemma isClosedSet_principal_iff_of_table {L : Type*} [Lattice L] [BoundedOrder L]
    [DecidableEq L] [DecidableLE L] (elems : List L) (hc : ∀ x, x ∈ elems)
    {polarFn : L → List L} (hPolar : ∀ z, elemPolarBar z = {x : L | x ∈ polarFn z})
    (pClosed : L → Bool)
    (hcheck : elems.all (fun z ↦
      let p1 := polarBarList elems polarFn (fun y ↦ decide (z ≤ y))
      let p2 := polarBarList elems polarFn (fun y ↦ p1.contains y)
      (elems.all fun x ↦ p2.contains x == decide (z ≤ x)) == pClosed z) = true) (z : L) :
    IsClosedSet (Order.PFilter.principal z : Set L) ↔ pClosed z = true := by
  have h1 : ∀ y, y ∈ (Order.PFilter.principal z : Set L) ↔ decide (z ≤ y) = true := by
    intro y
    rw [SetLike.mem_coe, Order.PFilter.mem_principal, decide_eq_true_eq]
  have h2 : ∀ y, y ∈ polarBar (Order.PFilter.principal z : Set L) ↔
      (polarBarList elems polarFn (fun w ↦ decide (z ≤ w))).contains y = true := by
    intro y
    rw [mem_polarBar_iff_polarBarList elems hc hPolar h1 y, List.contains_eq_mem, decide_eq_true_eq]
  have h3 : ∀ x, x ∈ polarBar (polarBar (Order.PFilter.principal z : Set L)) ↔
      x ∈ polarBarList elems polarFn
        (fun y ↦ (polarBarList elems polarFn (fun w ↦ decide (z ≤ w))).contains y) :=
    fun x ↦ mem_polarBar_iff_polarBarList elems hc hPolar h2 x
  have hz := congrArg (· = true) (beq_iff_eq.mp (List.all_eq_true.mp hcheck z (hc z)))
  simp only [List.all_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_decide] at hz
  rw [isClosedSet_iff, Set.ext_iff, ← hz]
  refine ⟨fun h x _ ↦ ?_, fun h x ↦ ?_⟩
  · have hx := h x
    rwa [h3 x, SetLike.mem_coe, Order.PFilter.mem_principal] at hx
  · rw [h3 x, SetLike.mem_coe, Order.PFilter.mem_principal]
    exact h x (hc x)

private lemma mem_principal_memList {L : Type*} [Lattice L] [DecidableLE L]
    (z x : L) : x ∈ (Order.PFilter.principal z : Set L) ↔ decide (z ≤ x) = true := by
  rw [SetLike.mem_coe, Order.PFilter.mem_principal, decide_eq_true_eq]

private lemma isClosedSet_filter_iff_principal {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {p : L → Prop} (hp : ∀ x : L, IsClosedSet (Order.PFilter.principal x : Set L) ↔ p x)
    (F : Order.PFilter L) :
    IsClosedSet (F : Set L) ↔ ∃ x : L, F = Order.PFilter.principal x ∧ p x := by
  refine ⟨fun hF ↦ ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := isPrincipal_of_finite F
    exact ⟨x, rfl, (hp x).mp hF⟩
  · rintro ⟨x, rfl, hx⟩
    exact (hp x).mpr hx

end ComputationalHelpers

/-! ### Non-Pseudocomplementability Predicate and Finite Counterexamples -/

section NonPseudocomplementability

/-- A bounded-below lattice `L` has pseudocomplements if every element `x : L` admits a greatest
element in its annihilator `annihilator {x}`. -/
def HasPseudocomplements (L : Type*) [Lattice L] [OrderBot L] : Prop :=
  ∀ x : L, ∃ z : L, IsGreatest (annihilator {x}) z

lemma hasPseudocomplements_def (L : Type*) [Lattice L] [OrderBot L] :
    HasPseudocomplements L = ∀ x : L, ∃ z : L, IsGreatest (annihilator {x}) z :=
  rfl

@[simp, grind =]
lemma hasPseudocomplements_iff {L : Type*} [Lattice L] [OrderBot L] :
    HasPseudocomplements L ↔ ∀ x : L, ∃ z : L, IsGreatest (annihilator {x}) z :=
  Iff.rfl

/-- Every `ComplPseudocomplementedLattice` satisfies `HasPseudocomplements`, witnessed by
`z = xᶜ`. -/
lemma ComplPseudocomplementedLattice.hasPseudocomplements (L : Type*)
    [ComplPseudocomplementedLattice L] : HasPseudocomplements L := by
  intro x
  refine ⟨xᶜ, ?_, fun y hy ↦ ?_⟩
  · intro y hy
    rw [Set.mem_singleton_iff.mp hy, ComplPseudocomplementedLattice.compl_inf_eq_bot]
  · exact ComplPseudocomplementedLattice.inf_eq_bot_iff.mp ((inf_comm x y).trans (hy x rfl))

private lemma not_hasPseudocomplements_of_ne_mem_elemAnn {L : Type*} [Lattice L] [OrderBot L]
    {z u v : L} (hu : u ∈ elemAnn z) (hv : v ∈ elemAnn z) (hne : u ≠ v) :
    ¬ HasPseudocomplements L := by
  intro h
  obtain ⟨w, hw, hmax⟩ := h z
  exact hne ((hu.eq_of_le hw (hmax hu.prop)).trans (hv.eq_of_le hw (hmax hv.prop)).symm)

end NonPseudocomplementability

/-! ### 1. Example 2.1 on `Fig1` and Table Errata -/

section Fig1Tables

private lemma fig1_complete (x : Fig1) : x ∈ Fig1.elems := by
  cases x <;> decide

private def fig1Ann : Fig1 → List Fig1
  | .zero => [.one] | .a => [.f, .g] | .b => [.e, .g] | .c => [.g]
  | .d => [.c] | .e => [.b] | .f => [.a] | .g => [.c] | .one => [.zero]

private def fig1DAnn : Fig1 → List Fig1
  | .zero => [.zero] | .a => [.a] | .b => [.b] | .c => [.c] | .d => [.g]
  | .e => [.e, .g] | .f => [.f, .g] | .g => [.g] | .one => [.one]

private def fig1Polar : Fig1 → List Fig1
  | .zero => [.one]
  | .a | .b | .c => [.d, .e, .f, .g, .one]
  | .d | .g => [.a, .b, .c, .e, .f, .one]
  | .e | .f => [.a, .b, .c, .d, .e, .f, .g, .one]
  | .one => [.zero, .a, .b, .c, .d, .e, .f, .g, .one]

private lemma elemAnn_fig1_mem (z : Fig1) : elemAnn z = {x : Fig1 | x ∈ fig1Ann z} :=
  elemAnn_eq_memList Fig1.elems fig1_complete fig1Ann (by decide) z

private lemma elemDoubleAnn_fig1_mem (z : Fig1) :
    elemDoubleAnn z = {x : Fig1 | x ∈ fig1DAnn z} :=
  elemDoubleAnn_eq_memList Fig1.elems fig1_complete elemAnn_fig1_mem fig1DAnn (by decide) z

private lemma elemPolarBar_fig1_mem (z : Fig1) :
    elemPolarBar z = {x : Fig1 | x ∈ fig1Polar z} :=
  elemPolarBar_eq_memList Fig1.elems fig1_complete elemDoubleAnn_fig1_mem fig1Polar (by decide) z

/-- Exact maximal annihilator table `x^0` for `Fig1`. -/
theorem elemAnn_fig1 (x : Fig1) : elemAnn x =
    match x with
    | .zero => {.one} | .a => {.f, .g} | .b => {.e, .g} | .c => {.g}
    | .d => {.c} | .e => {.b} | .f => {.a} | .g => {.c} | .one => {.zero} := by
  rw [elemAnn_fig1_mem]; cases x <;> ext y <;> simp [fig1Ann]

/-- Source-table correction on `Fig1`: `e^0 = {b}` because `a ≤ e` and `a ≤ c` give `e ⊓ c = a`. -/
theorem elemAnn_fig1_e : elemAnn Fig1.e = {.b} := elemAnn_fig1 .e

/-- Witness that `elemAnn Fig1.e ≠ {Fig1.c}`. -/
theorem elemAnn_fig1_e_ne_singleton_c : elemAnn Fig1.e ≠ {.c} := by
  rw [elemAnn_fig1_e]
  intro h
  have hb : Fig1.b ∈ ({Fig1.c} : Set Fig1) := h ▸ Set.mem_singleton Fig1.b
  simp at hb

/-- Exact double maximal annihilator table `x^{00}` for `Fig1`. -/
theorem elemDoubleAnn_fig1 (x : Fig1) : elemDoubleAnn x =
    match x with
    | .zero => {.zero} | .a => {.a} | .b => {.b} | .c => {.c} | .d => {.g}
    | .e => {.e, .g} | .f => {.f, .g} | .g => {.g} | .one => {.one} := by
  rw [elemDoubleAnn_fig1_mem]; cases x <;> ext y <;> simp [fig1DAnn]

/-- Source-table correction on `Fig1`: `e^{00} = {e, g}`. -/
theorem elemDoubleAnn_fig1_e : elemDoubleAnn Fig1.e = {.e, .g} := elemDoubleAnn_fig1 .e

/-- Witness that `elemDoubleAnn Fig1.e ≠ {Fig1.g}`. -/
theorem elemDoubleAnn_fig1_e_ne_singleton_g : elemDoubleAnn Fig1.e ≠ {.g} := by
  rw [elemDoubleAnn_fig1_e]
  intro h
  have he : Fig1.e ∈ ({Fig1.g} : Set Fig1) := h ▸ Set.mem_insert Fig1.e {.g}
  simp at he

/-- In `Fig1`, `elemDoubleAnn Fig1.one = {Fig1.one}`. -/
theorem elemDoubleAnn_fig1_one : elemDoubleAnn Fig1.one = {.one} := elemDoubleAnn_fig1 .one

/-- Witness that `elemDoubleAnn Fig1.one ≠ F_0` in `Fig1`. -/
theorem elemDoubleAnn_fig1_one_ne_principal_zero :
    elemDoubleAnn Fig1.one ≠ (Order.PFilter.principal Fig1.zero : Set Fig1) := by
  rw [elemDoubleAnn_fig1_one]
  intro h
  have hzero : Fig1.zero ∈ ({Fig1.one} : Set Fig1) :=
    h ▸ Order.PFilter.mem_principal.mpr bot_le
  simp at hzero

/-- Exact element polar table `\overline{x}` for `Fig1`. -/
theorem elemPolarBar_fig1 (x : Fig1) : elemPolarBar x =
    match x with
    | .zero => (Order.PFilter.principal Fig1.one : Set Fig1)
    | .a | .b | .c => (Order.PFilter.principal Fig1.d : Set Fig1)
    | .d | .g => {.a, .b, .c, .e, .f, .one}
    | .e | .f => {.a, .b, .c, .d, .e, .f, .g, .one}
    | .one => Set.univ := by
  cases x
  · exact set_eq_principal_of_memList Fig1.elems fig1_complete (elemPolarBar_fig1_mem .zero) .one
      (by decide)
  · exact set_eq_principal_of_memList Fig1.elems fig1_complete (elemPolarBar_fig1_mem .a) .d
      (by decide)
  · exact set_eq_principal_of_memList Fig1.elems fig1_complete (elemPolarBar_fig1_mem .b) .d
      (by decide)
  · exact set_eq_principal_of_memList Fig1.elems fig1_complete (elemPolarBar_fig1_mem .c) .d
      (by decide)
  · rw [elemPolarBar_fig1_mem]; ext y; simp [fig1Polar]
  · rw [elemPolarBar_fig1_mem]; ext y; simp [fig1Polar]
  · rw [elemPolarBar_fig1_mem]; ext y; simp [fig1Polar]
  · rw [elemPolarBar_fig1_mem]; ext y; simp [fig1Polar]
  · exact set_eq_univ_of_memList Fig1.elems fig1_complete (elemPolarBar_fig1_mem .one) (by decide)

/-- Source-table correction on `Fig1`: `e ∈ elemPolarBar Fig1.d` because `e ∈ e^{00}` and
`e ⊔ g = 1`. -/
theorem elemPolarBar_fig1_d : elemPolarBar Fig1.d = {.a, .b, .c, .e, .f, .one} :=
  elemPolarBar_fig1 .d

/-- Witness that `elemPolarBar Fig1.d ≠ {a, b, c, f, 1}`. -/
theorem elemPolarBar_fig1_d_ne : elemPolarBar Fig1.d ≠ {.a, .b, .c, .f, .one} := by
  rw [elemPolarBar_fig1_d]
  intro h
  have he : Fig1.e ∈ ({Fig1.a, Fig1.b, Fig1.c, Fig1.f, Fig1.one} : Set Fig1) := h ▸ (by simp)
  simp at he

/-- Source-table correction on `Fig1`: `elemPolarBar Fig1.e` contains all nonzero elements. -/
theorem elemPolarBar_fig1_e : elemPolarBar Fig1.e = {.a, .b, .c, .d, .e, .f, .g, .one} :=
  elemPolarBar_fig1 .e

/-- Witness that `elemPolarBar Fig1.e ≠ {a, b, c, f, 1}`. -/
theorem elemPolarBar_fig1_e_ne : elemPolarBar Fig1.e ≠ {.a, .b, .c, .f, .one} := by
  rw [elemPolarBar_fig1_e]
  intro h
  have hd : Fig1.d ∈ ({Fig1.a, Fig1.b, Fig1.c, Fig1.f, Fig1.one} : Set Fig1) := h ▸ (by simp)
  simp at hd

/-- Source-table correction on `Fig1`: `e ∈ elemPolarBar Fig1.g`. -/
theorem elemPolarBar_fig1_g : elemPolarBar Fig1.g = {.a, .b, .c, .e, .f, .one} :=
  elemPolarBar_fig1 .g

/-- Witness that `elemPolarBar Fig1.g ≠ {a, b, c, f, 1}`. -/
theorem elemPolarBar_fig1_g_ne : elemPolarBar Fig1.g ≠ {.a, .b, .c, .f, .one} := by
  rw [elemPolarBar_fig1_g]
  intro h
  have he : Fig1.e ∈ ({Fig1.a, Fig1.b, Fig1.c, Fig1.f, Fig1.one} : Set Fig1) := h ▸ (by simp)
  simp at he

/-- In `Fig1`, the dense set equals `{1}`. -/
theorem denseSet_fig1_eq : denseSet Fig1 = {.one} := by
  rw [denseSet_eq_list Fig1.elems fig1_complete elemAnn_fig1_mem [.one] (by decide)]
  ext x; simp

/-- In `Fig1`, the dense set equals `F_1`. -/
theorem denseSet_fig1 : denseSet Fig1 = (Order.PFilter.principal Fig1.one : Set Fig1) := by
  rw [denseSet_fig1_eq]
  exact set_eq_principal_of_memList Fig1.elems fig1_complete (l := [.one]) (by ext x; simp) .one
    (by decide)

/-- Source-table correction on `Fig1`: `Fig1.a` is sharp, so `sharpSet Fig1` has six elements. -/
theorem sharpSet_fig1 : sharpSet Fig1 = {.zero, .a, .b, .c, .g, .one} := by
  rw [sharpSet_eq_list Fig1.elems fig1_complete elemDoubleAnn_fig1_mem
    [.zero, .a, .b, .c, .g, .one] (by decide)]
  ext x; simp

/-- Witness that `Fig1.a` belongs to `sharpSet Fig1`. -/
theorem a_mem_sharpSet_fig1 : Fig1.a ∈ sharpSet Fig1 := by
  rw [sharpSet_fig1]; simp

/-- Witness that `sharpSet Fig1 ≠ {0, b, c, g, 1}`. -/
theorem sharpSet_fig1_ne : sharpSet Fig1 ≠ {.zero, .b, .c, .g, .one} := by
  intro h
  have ha : Fig1.a ∈ ({Fig1.zero, Fig1.b, Fig1.c, Fig1.g, Fig1.one} : Set Fig1) :=
    h ▸ a_mem_sharpSet_fig1
  simp at ha

/-- `Fig1` is not pseudocomplemented, witnessed by `elemAnn Fig1.a = {.f, .g}`. -/
theorem not_hasPseudocomplements_fig1 : ¬ HasPseudocomplements Fig1 :=
  not_hasPseudocomplements_of_ne_mem_elemAnn (z := Fig1.a) (u := Fig1.f) (v := Fig1.g)
    (by rw [elemAnn_fig1 .a]; simp) (by rw [elemAnn_fig1 .a]; simp) (fun h ↦ nomatch h)

/-- Counterexample to antitonicity `≤` and preservation of `≤_1` on `Fig1`: `a ≤ c`,
`¬ (c^0 ≤ a^0)`, yet `c^0 ≤_1 a^0`. -/
theorem example_2_1_i :
    Fig1.a ≤ Fig1.c ∧ ¬ SetLe (elemAnn Fig1.c) (elemAnn Fig1.a) ∧
      SetLeOne (elemAnn Fig1.c) (elemAnn Fig1.a) := by
  rw [elemAnn_fig1 .c, elemAnn_fig1 .a, setLe_iff, setLeOne_iff]
  refine ⟨by decide, fun h ↦ ?_, fun x hx ↦ ?_⟩
  · have hgf : Fig1.g ≤ Fig1.f := h .g rfl .f (Set.mem_insert Fig1.f {Fig1.g})
    exact absurd hgf (by decide)
  · rw [Set.mem_singleton_iff.mp hx]
    exact ⟨.g, Set.mem_insert_of_mem Fig1.f rfl, le_rfl⟩

/-- Failure of `{f} ≤ f^{00}` and validity of `{f} ≤_1 f^{00}` on `Fig1`. -/
theorem example_2_1_ii :
    ¬ SetLe {Fig1.f} (elemDoubleAnn Fig1.f) ∧ SetLeOne {Fig1.f} (elemDoubleAnn Fig1.f) := by
  rw [elemDoubleAnn_fig1 .f, setLe_iff, setLeOne_iff]
  refine ⟨fun h ↦ ?_, fun x hx ↦ ?_⟩
  · have hfg : Fig1.f ≤ Fig1.g := h .f rfl .g (Set.mem_insert_of_mem Fig1.f rfl)
    exact absurd hfg (by decide)
  · rw [Set.mem_singleton_iff.mp hx]
    exact ⟨.f, Set.mem_insert Fig1.f {Fig1.g}, le_rfl⟩

/-- Failure of `(a ⊔ b)^0 = a^0 ∧ b^0` and validity of `(a ⊔ b)^0 ≤_1 a^0 ∧ b^0` on `Fig1`. -/
theorem example_2_1_iii :
    elemAnn (Fig1.a ⊔ Fig1.b) = {.g} ∧ setInf (elemAnn Fig1.a) (elemAnn Fig1.b) = {.d, .g} ∧
      elemAnn (Fig1.a ⊔ Fig1.b) ≠ setInf (elemAnn Fig1.a) (elemAnn Fig1.b) ∧
      SetLeOne (elemAnn (Fig1.a ⊔ Fig1.b)) (setInf (elemAnn Fig1.a) (elemAnn Fig1.b)) := by
  have hab : Fig1.a ⊔ Fig1.b = Fig1.c := by decide
  rw [hab, elemAnn_fig1 .c, elemAnn_fig1 .a, elemAnn_fig1 .b]
  dsimp only
  have hinf : setInf ({Fig1.f, Fig1.g} : Set Fig1) {Fig1.e, Fig1.g} = {.d, .g} := by
    ext x
    rw [mem_setInf_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, rfl | rfl, v, rfl | rfl, rfl⟩ <;> decide
    · rintro (rfl | rfl)
      · exact ⟨.f, Or.inl rfl, .e, Or.inl rfl, by decide⟩
      · exact ⟨.g, Or.inr rfl, .g, Or.inr rfl, by decide⟩
  rw [hinf, setLeOne_iff]
  refine ⟨rfl, rfl, fun h ↦ ?_, fun x hx ↦ ?_⟩
  · have hd : Fig1.d ∈ ({Fig1.g} : Set Fig1) := by rw [h]; simp
    simp at hd
  · rw [Set.mem_singleton_iff.mp hx]
    exact ⟨.g, Set.mem_insert_of_mem Fig1.d rfl, le_rfl⟩

/-- Failure of `(d ⊓ f)^{00} = d^{00} ∧ f^{00}` and validity of `(d ⊓ f)^{00} =_1 d^{00} ∧ f^{00}`
on `Fig1`. -/
theorem example_2_1_iv :
    elemDoubleAnn (Fig1.d ⊓ Fig1.f) = {.g} ∧
      setInf (elemDoubleAnn Fig1.d) (elemDoubleAnn Fig1.f) = {.d, .g} ∧
      elemDoubleAnn (Fig1.d ⊓ Fig1.f) ≠ setInf (elemDoubleAnn Fig1.d) (elemDoubleAnn Fig1.f) ∧
      SetEqOne (elemDoubleAnn (Fig1.d ⊓ Fig1.f))
        (setInf (elemDoubleAnn Fig1.d) (elemDoubleAnn Fig1.f)) := by
  have hdf : Fig1.d ⊓ Fig1.f = Fig1.d := by decide
  rw [hdf, elemDoubleAnn_fig1 .d, elemDoubleAnn_fig1 .f]
  dsimp only
  have hinf : setInf ({Fig1.g} : Set Fig1) {Fig1.f, Fig1.g} = {.d, .g} := by
    ext x
    rw [mem_setInf_iff]
    simp only [Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨u, rfl, v, rfl | rfl, rfl⟩ <;> decide
    · rintro (rfl | rfl)
      · exact ⟨.g, rfl, .f, Or.inl rfl, by decide⟩
      · exact ⟨.g, rfl, .g, Or.inr rfl, by decide⟩
  rw [hinf, setEqOne_iff, setLeOne_iff, setLeOne_iff]
  refine ⟨rfl, rfl, fun h ↦ ?_, ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
  · have hd : Fig1.d ∈ ({Fig1.g} : Set Fig1) := by rw [h]; simp
    simp at hd
  · rw [Set.mem_singleton_iff.mp hx]
    exact ⟨.g, Set.mem_insert_of_mem Fig1.d rfl, le_rfl⟩
  · rcases hx with rfl | rfl
    · exact ⟨.g, rfl, by decide⟩
    · exact ⟨.g, rfl, le_rfl⟩

end Fig1Tables

/-! ### 2. Remark 2.5 and Example 2.8 on `Fig2` -/

section Fig2Tables

private lemma fig2_complete (x : Fig2) : x ∈ Fig2.elems := by
  cases x <;> decide

private def fig2Ann : Fig2 → List Fig2
  | .zero => [.one] | .a => [.b, .c, .d] | .b => [.a, .c, .d]
  | .c => [.a, .b, .d] | .d => [.a, .b, .c] | .e | .f | .g | .one => [.zero]

private def fig2DAnn : Fig2 → List Fig2
  | .zero => [.zero] | .a => [.a] | .b => [.b] | .c => [.c] | .d => [.d]
  | .e | .f | .g | .one => [.one]

private def fig2Polar : Fig2 → List Fig2
  | .zero | .a | .b | .c | .d => [.e, .f, .g, .one]
  | .e | .f | .g | .one => [.zero, .a, .b, .c, .d, .e, .f, .g, .one]

private lemma elemAnn_fig2_mem (z : Fig2) : elemAnn z = {x : Fig2 | x ∈ fig2Ann z} :=
  elemAnn_eq_memList Fig2.elems fig2_complete fig2Ann (by decide) z

private lemma elemDoubleAnn_fig2_mem (z : Fig2) :
    elemDoubleAnn z = {x : Fig2 | x ∈ fig2DAnn z} :=
  elemDoubleAnn_eq_memList Fig2.elems fig2_complete elemAnn_fig2_mem fig2DAnn (by decide) z

private lemma elemPolarBar_fig2_mem (z : Fig2) :
    elemPolarBar z = {x : Fig2 | x ∈ fig2Polar z} :=
  elemPolarBar_eq_memList Fig2.elems fig2_complete elemDoubleAnn_fig2_mem fig2Polar (by decide) z

/-- Exact maximal annihilator table `x^0` for `Fig2`. -/
theorem elemAnn_fig2 (x : Fig2) : elemAnn x =
    match x with
    | .zero => {.one} | .a => {.b, .c, .d} | .b => {.a, .c, .d}
    | .c => {.a, .b, .d} | .d => {.a, .b, .c} | .e | .f | .g | .one => {.zero} := by
  rw [elemAnn_fig2_mem]; cases x <;> ext y <;> simp [fig2Ann]

/-- Exact double maximal annihilator table `x^{00}` for `Fig2`. -/
theorem elemDoubleAnn_fig2 (x : Fig2) : elemDoubleAnn x =
    match x with
    | .zero => {.zero} | .a => {.a} | .b => {.b} | .c => {.c} | .d => {.d}
    | .e | .f | .g | .one => {.one} := by
  rw [elemDoubleAnn_fig2_mem]; cases x <;> ext y <;> simp [fig2DAnn]

/-- Exact element polar table `\overline{x}` for `Fig2`. -/
theorem elemPolarBar_fig2 (x : Fig2) : elemPolarBar x =
    match x with
    | .zero | .a | .b | .c | .d => (Order.PFilter.principal Fig2.e : Set Fig2)
    | .e | .f | .g | .one => Set.univ := by
  cases x
  · exact set_eq_principal_of_memList Fig2.elems fig2_complete (elemPolarBar_fig2_mem .zero) .e
      (by decide)
  · exact set_eq_principal_of_memList Fig2.elems fig2_complete (elemPolarBar_fig2_mem .a) .e
      (by decide)
  · exact set_eq_principal_of_memList Fig2.elems fig2_complete (elemPolarBar_fig2_mem .b) .e
      (by decide)
  · exact set_eq_principal_of_memList Fig2.elems fig2_complete (elemPolarBar_fig2_mem .c) .e
      (by decide)
  · exact set_eq_principal_of_memList Fig2.elems fig2_complete (elemPolarBar_fig2_mem .d) .e
      (by decide)
  · exact set_eq_univ_of_memList Fig2.elems fig2_complete (elemPolarBar_fig2_mem .e) (by decide)
  · exact set_eq_univ_of_memList Fig2.elems fig2_complete (elemPolarBar_fig2_mem .f) (by decide)
  · exact set_eq_univ_of_memList Fig2.elems fig2_complete (elemPolarBar_fig2_mem .g) (by decide)
  · exact set_eq_univ_of_memList Fig2.elems fig2_complete (elemPolarBar_fig2_mem .one) (by decide)

/-- In `Fig2`, the dense set equals `{e, f, g, 1}`. -/
theorem denseSet_fig2_eq : denseSet Fig2 = {.e, .f, .g, .one} := by
  rw [denseSet_eq_list Fig2.elems fig2_complete elemAnn_fig2_mem [.e, .f, .g, .one] (by decide)]
  ext x; simp

/-- In `Fig2`, the dense set equals `F_e`. -/
theorem denseSet_fig2 : denseSet Fig2 = (Order.PFilter.principal Fig2.e : Set Fig2) := by
  rw [denseSet_fig2_eq]
  exact set_eq_principal_of_memList Fig2.elems fig2_complete (l := [.e, .f, .g, .one])
    (by ext x; simp) .e (by decide)

/-- In `Fig2`, the sharp elements are `{0, a, b, c, d, 1}`. -/
theorem sharpSet_fig2 : sharpSet Fig2 = {.zero, .a, .b, .c, .d, .one} := by
  rw [sharpSet_eq_list Fig2.elems fig2_complete elemDoubleAnn_fig2_mem
    [.zero, .a, .b, .c, .d, .one] (by decide)]
  ext x; simp

/-- `Fig2` is not pseudocomplemented, witnessed by `elemAnn Fig2.a = {.b, .c, .d}`. -/
theorem not_hasPseudocomplements_fig2 : ¬ HasPseudocomplements Fig2 :=
  not_hasPseudocomplements_of_ne_mem_elemAnn (z := Fig2.a) (u := Fig2.b) (v := Fig2.c)
    (by rw [elemAnn_fig2 .a]; simp) (by rw [elemAnn_fig2 .a]; simp) (fun h ↦ nomatch h)

/-- `sharpSet Fig2` is closed under meets (`a ⊓ b = 0 ∈ S`) but not under joins
(`a ⊔ b = e ∉ S`). -/
theorem remark_2_5 :
    Fig2.a ∈ sharpSet Fig2 ∧ Fig2.b ∈ sharpSet Fig2 ∧
      Fig2.a ⊓ Fig2.b ∈ sharpSet Fig2 ∧ Fig2.a ⊔ Fig2.b ∉ sharpSet Fig2 := by
  rw [sharpSet_fig2]
  have hinf : Fig2.a ⊓ Fig2.b = Fig2.zero := by decide
  have hsup : Fig2.a ⊔ Fig2.b = Fig2.e := by decide
  rw [hinf, hsup]
  simp

/-- `Fig2` satisfies the sufficient `polarBar`-filter hypothesis for every subset `A : Set Fig2`. -/
theorem fig2_polarBar_cond (A : Set Fig2) :
    ∀ x ∈ polarBar A, ∀ y ∈ polarBar A,
      (∀ z ∈ A, (⊤ : Fig2) ∈ setInf (setSup (elemDoubleAnn x) (elemDoubleAnn z))
        (setSup (elemDoubleAnn y) (elemDoubleAnn z))) →
      ∀ z ∈ A, (⊤ : Fig2) ∈ setSup (setInf (elemDoubleAnn x) (elemDoubleAnn y))
        (elemDoubleAnn z) := by
  have hall : Fig2.elems.all (fun z ↦ Fig2.elems.all fun x ↦ Fig2.elems.all fun y ↦
      !(fig2Polar z).contains x || !(fig2Polar z).contains y ||
        (fig2DAnn x).any fun u ↦ (fig2DAnn y).any fun v ↦ (fig2DAnn z).any fun w ↦
          decide ((u ⊓ v) ⊔ w = ⊤)) = true := by decide
  intro x hx y hy _ z hz
  have hxz : x ∈ elemPolarBar z := mem_elemPolarBar_iff.mpr (hx z hz)
  have hyz : y ∈ elemPolarBar z := mem_elemPolarBar_iff.mpr (hy z hz)
  rw [elemPolarBar_fig2_mem] at hxz hyz
  have hcheck := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hall z
    (fig2_complete z)) x (fig2_complete x)) y (fig2_complete y)
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, List.any_eq_true,
    decide_eq_true_eq] at hcheck
  rcases hcheck with (hxbad | hybad) | ⟨u, hu, v, hv, w, hw, huvw⟩
  · exact absurd ((decide_eq_true hxz).symm.trans hxbad) (by decide)
  · exact absurd ((decide_eq_true hyz).symm.trans hybad) (by decide)
  · rw [mem_setSup_iff]
    refine ⟨u ⊓ v, ?_, w, ?_, huvw⟩
    · rw [mem_setInf_iff, elemDoubleAnn_fig2_mem x, elemDoubleAnn_fig2_mem y]
      exact ⟨u, hu, v, hv, rfl⟩
    · rw [elemDoubleAnn_fig2_mem z]
      exact hw

/-- In `Fig2`, the principal filter `F_a` is a `D`-filter. -/
theorem isDFilter_principal_fig2_a : IsDFilter (Order.PFilter.principal Fig2.a) := by
  rw [isDFilter_iff, denseSet_fig2]
  intro x hx
  rw [SetLike.mem_coe, Order.PFilter.mem_principal] at hx ⊢
  exact (by decide : Fig2.a ≤ Fig2.e).trans hx

/-- In `Fig2`, `\overline{\{a, b\}} = F_e`. -/
theorem polarBar_fig2_ab :
    polarBar ({Fig2.a, Fig2.b} : Set Fig2) = (Order.PFilter.principal Fig2.e : Set Fig2) := by
  ext x
  rw [mem_polarBar_iff, SetLike.mem_coe, Order.PFilter.mem_principal]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    ← mem_elemPolarBar_iff, elemPolarBar_fig2 .a, elemPolarBar_fig2 .b, SetLike.mem_coe,
    Order.PFilter.mem_principal, and_self]

/-- In `Fig2`, `polarBarFilter` on `{a, b}` is a `D`-filter. -/
theorem isDFilter_polarBarFilter_fig2_ab :
    IsDFilter (polarBarFilter (fig2_polarBar_cond {Fig2.a, Fig2.b})) :=
  isDFilter_polarBarFilter _

/-- In `Fig2`, the `D`-filter `polarBarFilter` on `{a, b}` equals `F_e`. -/
theorem polarBarFilter_fig2_ab_eq :
    polarBarFilter (fig2_polarBar_cond {Fig2.a, Fig2.b}) =
      Order.PFilter.principal Fig2.e :=
  SetLike.ext' ((coe_polarBarFilter _).trans polarBar_fig2_ab)

/-- In `Fig2`, `{a, b}^D = {c, d, e, f, g, 1}`. -/
theorem polarD_fig2_ab :
    polarD ({Fig2.a, Fig2.b} : Set Fig2) = {.c, .d, .e, .f, .g, .one} := by
  ext x
  rw [mem_polarD_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    denseSet_fig2_eq]
  cases x <;> decide

end Fig2Tables

/-! ### 3. Tables of `Fig3` and `Fig4` -/

section Fig3AndFig4Tables

private lemma fig3_complete (x : Fig3) : x ∈ Fig3.elems := by
  cases x <;> decide

private def fig3Ann : Fig3 → List Fig3
  | .zero => [.one] | .a | .e => [.b, .c, .g] | .b => [.c, .e, .g]
  | .c => [.b, .e, .g] | .d | .g => [.b, .c, .e] | .f | .one => [.zero]

private def fig3DAnn : Fig3 → List Fig3
  | .zero => [.zero] | .a | .e => [.e] | .b => [.b]
  | .c => [.c] | .d | .g => [.g] | .f | .one => [.one]

private def fig3Polar : Fig3 → List Fig3
  | .zero => [.f, .one]
  | .a | .e => [.b, .c, .d, .f, .g, .one]
  | .b | .c => [.a, .d, .e, .f, .g, .one]
  | .d | .g => [.a, .b, .c, .e, .f, .one]
  | .f | .one => [.zero, .a, .b, .c, .d, .e, .f, .g, .one]

private lemma elemAnn_fig3_mem (z : Fig3) : elemAnn z = {x : Fig3 | x ∈ fig3Ann z} :=
  elemAnn_eq_memList Fig3.elems fig3_complete fig3Ann (by decide) z

private lemma elemDoubleAnn_fig3_mem (z : Fig3) :
    elemDoubleAnn z = {x : Fig3 | x ∈ fig3DAnn z} :=
  elemDoubleAnn_eq_memList Fig3.elems fig3_complete elemAnn_fig3_mem fig3DAnn (by decide) z

private lemma elemPolarBar_fig3_mem (z : Fig3) :
    elemPolarBar z = {x : Fig3 | x ∈ fig3Polar z} :=
  elemPolarBar_eq_memList Fig3.elems fig3_complete elemDoubleAnn_fig3_mem fig3Polar (by decide) z

/-- Exact maximal annihilator table `x^0` for `Fig3`. -/
theorem elemAnn_fig3 (x : Fig3) : elemAnn x =
    match x with
    | .zero => {.one} | .a | .e => {.b, .c, .g} | .b => {.c, .e, .g}
    | .c => {.b, .e, .g} | .d | .g => {.b, .c, .e} | .f | .one => {.zero} := by
  rw [elemAnn_fig3_mem]; cases x <;> ext y <;> simp [fig3Ann]

/-- Exact double maximal annihilator table `x^{00}` for `Fig3`. -/
theorem elemDoubleAnn_fig3 (x : Fig3) : elemDoubleAnn x =
    match x with
    | .zero => {.zero} | .a | .e => {.e} | .b => {.b}
    | .c => {.c} | .d | .g => {.g} | .f | .one => {.one} := by
  rw [elemDoubleAnn_fig3_mem]; cases x <;> ext y <;> simp [fig3DAnn]

/-- Exact element polar table `\overline{x}` for `Fig3`. -/
theorem elemPolarBar_fig3 (x : Fig3) : elemPolarBar x =
    match x with
    | .zero => (Order.PFilter.principal Fig3.f : Set Fig3)
    | .a | .e => {.b, .c, .d, .f, .g, .one}
    | .b | .c => {.a, .d, .e, .f, .g, .one}
    | .d | .g => {.a, .b, .c, .e, .f, .one}
    | .f | .one => Set.univ := by
  cases x
  · exact set_eq_principal_of_memList Fig3.elems fig3_complete (elemPolarBar_fig3_mem .zero) .f
      (by decide)
  · rw [elemPolarBar_fig3_mem]; ext y; simp [fig3Polar]
  · rw [elemPolarBar_fig3_mem]; ext y; simp [fig3Polar]
  · rw [elemPolarBar_fig3_mem]; ext y; simp [fig3Polar]
  · rw [elemPolarBar_fig3_mem]; ext y; simp [fig3Polar]
  · rw [elemPolarBar_fig3_mem]; ext y; simp [fig3Polar]
  · exact set_eq_univ_of_memList Fig3.elems fig3_complete (elemPolarBar_fig3_mem .f) (by decide)
  · rw [elemPolarBar_fig3_mem]; ext y; simp [fig3Polar]
  · exact set_eq_univ_of_memList Fig3.elems fig3_complete (elemPolarBar_fig3_mem .one) (by decide)

/-- In `Fig3`, the dense set equals `{f, 1}`. -/
theorem denseSet_fig3_eq : denseSet Fig3 = {.f, .one} := by
  rw [denseSet_eq_list Fig3.elems fig3_complete elemAnn_fig3_mem [.f, .one] (by decide)]
  ext x; simp

/-- In `Fig3`, the dense set equals `F_f`. -/
theorem denseSet_fig3 : denseSet Fig3 = (Order.PFilter.principal Fig3.f : Set Fig3) := by
  rw [denseSet_fig3_eq]
  exact set_eq_principal_of_memList Fig3.elems fig3_complete (l := [.f, .one])
    (by ext x; simp) .f (by decide)

/-- In `Fig3`, the sharp elements are `{0, b, c, e, g, 1}`. -/
theorem sharpSet_fig3 : sharpSet Fig3 = {.zero, .b, .c, .e, .g, .one} := by
  rw [sharpSet_eq_list Fig3.elems fig3_complete elemDoubleAnn_fig3_mem
    [.zero, .b, .c, .e, .g, .one] (by decide)]
  ext x; simp

/-- `Fig3` is not pseudocomplemented, witnessed by `elemAnn Fig3.a = {.b, .c, .g}`. -/
theorem not_hasPseudocomplements_fig3 : ¬ HasPseudocomplements Fig3 :=
  not_hasPseudocomplements_of_ne_mem_elemAnn (z := Fig3.a) (u := Fig3.b) (v := Fig3.c)
    (by rw [elemAnn_fig3 .a]; simp) (by rw [elemAnn_fig3 .a]; simp) (fun h ↦ nomatch h)

private lemma fig4_complete (x : Fig4) : x ∈ Fig4.elems := by
  cases x <;> decide

private def fig4Ann : Fig4 → List Fig4
  | .zero => [.one] | .a | .d => [.j] | .b => [.d, .g]
  | .c | .g => [.h] | .e | .h => [.g] | .f | .j => [.d] | .i | .one => [.zero]

private def fig4DAnn : Fig4 → List Fig4
  | .zero => [.zero] | .a | .d => [.d] | .b => [.b]
  | .c | .g => [.g] | .e | .h => [.h] | .f | .j => [.j] | .i | .one => [.one]

private def fig4Polar : Fig4 → List Fig4
  | .zero | .b => [.i, .one]
  | .a | .d | .e | .h => [.c, .f, .g, .i, .j, .one]
  | .c | .f | .g | .j => [.a, .d, .e, .h, .i, .one]
  | .i | .one => [.zero, .a, .b, .c, .d, .e, .f, .g, .h, .i, .j, .one]

private lemma elemAnn_fig4_mem (z : Fig4) : elemAnn z = {x : Fig4 | x ∈ fig4Ann z} :=
  elemAnn_eq_memList Fig4.elems fig4_complete fig4Ann (by decide) z

private lemma elemDoubleAnn_fig4_mem (z : Fig4) :
    elemDoubleAnn z = {x : Fig4 | x ∈ fig4DAnn z} :=
  elemDoubleAnn_eq_memList Fig4.elems fig4_complete elemAnn_fig4_mem fig4DAnn (by decide) z

private lemma elemPolarBar_fig4_mem (z : Fig4) :
    elemPolarBar z = {x : Fig4 | x ∈ fig4Polar z} :=
  elemPolarBar_eq_memList Fig4.elems fig4_complete elemDoubleAnn_fig4_mem fig4Polar (by decide) z

/-- Exact maximal annihilator table `x^0` for `Fig4`. -/
theorem elemAnn_fig4 (x : Fig4) : elemAnn x =
    match x with
    | .zero => {.one} | .a | .d => {.j} | .b => {.d, .g}
    | .c | .g => {.h} | .e | .h => {.g} | .f | .j => {.d} | .i | .one => {.zero} := by
  rw [elemAnn_fig4_mem]; cases x <;> ext y <;> simp [fig4Ann]

/-- Exact double maximal annihilator table `x^{00}` for `Fig4`. -/
theorem elemDoubleAnn_fig4 (x : Fig4) : elemDoubleAnn x =
    match x with
    | .zero => {.zero} | .a | .d => {.d} | .b => {.b}
    | .c | .g => {.g} | .e | .h => {.h} | .f | .j => {.j} | .i | .one => {.one} := by
  rw [elemDoubleAnn_fig4_mem]; cases x <;> ext y <;> simp [fig4DAnn]

/-- Exact element polar table `\overline{x}` for `Fig4`. -/
theorem elemPolarBar_fig4 (x : Fig4) : elemPolarBar x =
    match x with
    | .zero | .b => (Order.PFilter.principal Fig4.i : Set Fig4)
    | .a | .d | .e | .h => (Order.PFilter.principal Fig4.c : Set Fig4)
    | .c | .f | .g | .j => (Order.PFilter.principal Fig4.a : Set Fig4)
    | .i | .one => Set.univ := by
  cases x
  · exact set_eq_principal_of_memList Fig4.elems fig4_complete (elemPolarBar_fig4_mem .zero) .i
      (by decide)
  · exact set_eq_principal_of_memList Fig4.elems fig4_complete (elemPolarBar_fig4_mem .a) .c
      (by decide)
  · exact set_eq_principal_of_memList Fig4.elems fig4_complete (elemPolarBar_fig4_mem .b) .i
      (by decide)
  · exact set_eq_principal_of_memList Fig4.elems fig4_complete (elemPolarBar_fig4_mem .c) .a
      (by decide)
  · exact set_eq_principal_of_memList Fig4.elems fig4_complete (elemPolarBar_fig4_mem .d) .c
      (by decide)
  · exact set_eq_principal_of_memList Fig4.elems fig4_complete (elemPolarBar_fig4_mem .e) .c
      (by decide)
  · exact set_eq_principal_of_memList Fig4.elems fig4_complete (elemPolarBar_fig4_mem .f) .a
      (by decide)
  · exact set_eq_principal_of_memList Fig4.elems fig4_complete (elemPolarBar_fig4_mem .g) .a
      (by decide)
  · exact set_eq_principal_of_memList Fig4.elems fig4_complete (elemPolarBar_fig4_mem .h) .c
      (by decide)
  · exact set_eq_univ_of_memList Fig4.elems fig4_complete (elemPolarBar_fig4_mem .i) (by decide)
  · exact set_eq_principal_of_memList Fig4.elems fig4_complete (elemPolarBar_fig4_mem .j) .a
      (by decide)
  · exact set_eq_univ_of_memList Fig4.elems fig4_complete (elemPolarBar_fig4_mem .one) (by decide)

/-- In `Fig4`, the dense set equals `{i, 1}`. -/
theorem denseSet_fig4_eq : denseSet Fig4 = {.i, .one} := by
  rw [denseSet_eq_list Fig4.elems fig4_complete elemAnn_fig4_mem [.i, .one] (by decide)]
  ext x; simp

/-- In `Fig4`, the dense set equals `F_i`. -/
theorem denseSet_fig4 : denseSet Fig4 = (Order.PFilter.principal Fig4.i : Set Fig4) := by
  rw [denseSet_fig4_eq]
  exact set_eq_principal_of_memList Fig4.elems fig4_complete (l := [.i, .one])
    (by ext x; simp) .i (by decide)

/-- In `Fig4`, the sharp elements are `{0, b, d, g, h, j, 1}`. -/
theorem sharpSet_fig4 : sharpSet Fig4 = {.zero, .b, .d, .g, .h, .j, .one} := by
  rw [sharpSet_eq_list Fig4.elems fig4_complete elemDoubleAnn_fig4_mem
    [.zero, .b, .d, .g, .h, .j, .one] (by decide)]
  ext x; simp

/-- `Fig4` is not pseudocomplemented, witnessed by `elemAnn Fig4.b = {.d, .g}`. -/
theorem not_hasPseudocomplements_fig4 : ¬ HasPseudocomplements Fig4 :=
  not_hasPseudocomplements_of_ne_mem_elemAnn (z := Fig4.b) (u := Fig4.d) (v := Fig4.g)
    (by rw [elemAnn_fig4 .b]; simp) (by rw [elemAnn_fig4 .b]; simp) (fun h ↦ nomatch h)

end Fig3AndFig4Tables

/-! ### 4. Tables of `Fig5` and `Fig6`, and Polar Equivalences on `Fig5` -/

section Fig5AndFig6Tables

private lemma fig5_complete (x : Fig5) : x ∈ Fig5.elems := by
  cases x <;> decide

private def fig5Ann : Fig5 → List Fig5
  | .zero => [.one] | .a | .d => [.b, .c] | .b => [.c, .d] | .c => [.b, .d] | .one => [.zero]

private def fig5DAnn : Fig5 → List Fig5
  | .zero => [.zero] | .a | .d => [.d] | .b => [.b] | .c => [.c] | .one => [.one]

private def fig5Polar : Fig5 → List Fig5
  | .zero => [.one] | .a | .d => [.b, .c, .one]
  | .b => [.a, .c, .d, .one] | .c => [.a, .b, .d, .one]
  | .one => [.zero, .a, .b, .c, .d, .one]

private lemma elemAnn_fig5_mem (z : Fig5) : elemAnn z = {x : Fig5 | x ∈ fig5Ann z} :=
  elemAnn_eq_memList Fig5.elems fig5_complete fig5Ann (by decide) z

private lemma elemDoubleAnn_fig5_mem (z : Fig5) :
    elemDoubleAnn z = {x : Fig5 | x ∈ fig5DAnn z} :=
  elemDoubleAnn_eq_memList Fig5.elems fig5_complete elemAnn_fig5_mem fig5DAnn (by decide) z

private lemma elemPolarBar_fig5_mem (z : Fig5) :
    elemPolarBar z = {x : Fig5 | x ∈ fig5Polar z} :=
  elemPolarBar_eq_memList Fig5.elems fig5_complete elemDoubleAnn_fig5_mem fig5Polar (by decide) z

/-- Exact maximal annihilator table `x^0` for `Fig5`. -/
theorem elemAnn_fig5 (x : Fig5) : elemAnn x =
    match x with
    | .zero => {.one} | .a | .d => {.b, .c} | .b => {.c, .d}
    | .c => {.b, .d} | .one => {.zero} := by
  rw [elemAnn_fig5_mem]; cases x <;> ext y <;> simp [fig5Ann]

/-- Exact double maximal annihilator table `x^{00}` for `Fig5`. -/
theorem elemDoubleAnn_fig5 (x : Fig5) : elemDoubleAnn x =
    match x with
    | .zero => {.zero} | .a | .d => {.d} | .b => {.b}
    | .c => {.c} | .one => {.one} := by
  rw [elemDoubleAnn_fig5_mem]; cases x <;> ext y <;> simp [fig5DAnn]

/-- Exact element polar table `\overline{x}` for `Fig5`. -/
theorem elemPolarBar_fig5 (x : Fig5) : elemPolarBar x =
    match x with
    | .zero => (Order.PFilter.principal Fig5.one : Set Fig5)
    | .a | .d => {.b, .c, .one} | .b => {.a, .c, .d, .one}
    | .c => {.a, .b, .d, .one} | .one => Set.univ := by
  cases x
  · exact set_eq_principal_of_memList Fig5.elems fig5_complete (elemPolarBar_fig5_mem .zero) .one
      (by decide)
  · rw [elemPolarBar_fig5_mem]; ext y; simp [fig5Polar]
  · rw [elemPolarBar_fig5_mem]; ext y; simp [fig5Polar]
  · rw [elemPolarBar_fig5_mem]; ext y; simp [fig5Polar]
  · rw [elemPolarBar_fig5_mem]; ext y; simp [fig5Polar]
  · exact set_eq_univ_of_memList Fig5.elems fig5_complete (elemPolarBar_fig5_mem .one) (by decide)

/-- In `Fig5`, the dense set equals `{1}`. -/
theorem denseSet_fig5_eq : denseSet Fig5 = {.one} := by
  rw [denseSet_eq_list Fig5.elems fig5_complete elemAnn_fig5_mem [.one] (by decide)]
  ext x; simp

/-- In `Fig5`, the dense set equals `F_1`. -/
theorem denseSet_fig5 : denseSet Fig5 = (Order.PFilter.principal Fig5.one : Set Fig5) := by
  rw [denseSet_fig5_eq]
  exact set_eq_principal_of_memList Fig5.elems fig5_complete (l := [.one]) (by ext x; simp) .one
    (by decide)

/-- In `Fig5`, the sharp elements are `{0, b, c, d, 1}`. -/
theorem sharpSet_fig5 : sharpSet Fig5 = {.zero, .b, .c, .d, .one} := by
  rw [sharpSet_eq_list Fig5.elems fig5_complete elemDoubleAnn_fig5_mem
    [.zero, .b, .c, .d, .one] (by decide)]
  ext x; simp

/-- `Fig5` is not pseudocomplemented, witnessed by `elemAnn Fig5.a = {.b, .c}`. -/
theorem not_hasPseudocomplements_fig5 : ¬ HasPseudocomplements Fig5 :=
  not_hasPseudocomplements_of_ne_mem_elemAnn (z := Fig5.a) (u := Fig5.b) (v := Fig5.c)
    (by rw [elemAnn_fig5 .a]; simp) (by rw [elemAnn_fig5 .a]; simp) (fun h ↦ nomatch h)

/-- In `Fig5`, `\overline{x} = x^D` for all `x : Fig5`. -/
theorem elemPolarBar_eq_elemPolarD_fig5 (x : Fig5) : elemPolarBar x = elemPolarD x := by
  ext y
  rw [elemPolarBar_fig5_mem x, mem_elemPolarD_iff, denseSet_fig5_eq]
  simp only [Set.mem_singleton_iff]
  have hall : Fig5.elems.all (fun u ↦ Fig5.elems.all fun v ↦
      (fig5Polar u).contains v == decide (v ⊔ u = .one)) = true := by decide
  have hb := List.all_eq_true.mp (List.all_eq_true.mp hall x (fig5_complete x)) y (fig5_complete y)
  simp only [beq_iff_eq, List.contains_eq_mem, decide_eq_decide] at hb
  exact hb

/-- In `Fig5`, `\overline{F_x} = F_x^D` for every `x : Fig5`. -/
theorem polarBar_principal_eq_polarD_principal_fig5 (x : Fig5) :
    polarBar (Order.PFilter.principal x : Set Fig5) =
      polarD (Order.PFilter.principal x : Set Fig5) := by
  rw [polarBar_principal_eq_elemPolarBar, polarD_principal_eq_elemPolarD,
    elemPolarBar_eq_elemPolarD_fig5]

private lemma pair_eq_ad_fig5_iff (x y : Fig5) :
    ({x, y} : Set Fig5) = {.a, .d} ↔ (x = .a ∧ y = .d) ∨ (x = .d ∧ y = .a) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have ha : Fig5.a ∈ ({x, y} : Set Fig5) := h ▸ Set.mem_insert Fig5.a {Fig5.d}
    have hd : Fig5.d ∈ ({x, y} : Set Fig5) := h ▸ Set.mem_insert_of_mem Fig5.a rfl
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hd
    rcases ha with hax | hay <;> rcases hd with hdx | hdy
    · exact absurd (hax.trans hdx.symm) (by decide)
    · exact Or.inl ⟨hax.symm, hdy.symm⟩
    · exact Or.inr ⟨hdx.symm, hay.symm⟩
    · exact absurd (hay.trans hdy.symm) (by decide)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Set.pair_comm Fig5.d Fig5.a

private lemma sup_eq_one_fig5_iff (x y : Fig5) :
    x ⊔ y = .one ↔ (x = .one ∨ y = .one) ∨
      (x ∈ ({.a, .b, .c, .d} : Set Fig5) ∧ y ∈ ({.a, .b, .c, .d} : Set Fig5) ∧
        x ≠ y ∧ ({x, y} : Set Fig5) ≠ {.a, .d}) := by
  simp only [ne_eq, pair_eq_ad_fig5_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases x <;> cases y <;> decide

private lemma inter_principal_subset_denseSet_fig5_iff_sup (x y : Fig5) :
    (Order.PFilter.principal x : Set Fig5) ∩ (Order.PFilter.principal y : Set Fig5) ⊆
      denseSet Fig5 ↔ x ⊔ y = .one := by
  rw [denseSet_fig5_eq]
  refine ⟨fun h ↦ ?_, fun h z hz ↦ ?_⟩
  · have hxy : x ⊔ y ∈ (Order.PFilter.principal x : Set Fig5) ∩
        (Order.PFilter.principal y : Set Fig5) :=
      ⟨Order.PFilter.mem_principal.mpr le_sup_left, Order.PFilter.mem_principal.mpr le_sup_right⟩
    exact Set.mem_singleton_iff.mp (h hxy)
  · rcases hz with ⟨hx, hy⟩
    rw [SetLike.mem_coe, Order.PFilter.mem_principal] at hx hy
    exact Set.mem_singleton_iff.mpr (top_unique (by rw [Fig5.top_eq, ← h]; exact sup_le hx hy))

private lemma principal_subset_polarBar_principal_fig5_iff_sup (x y : Fig5) :
    (Order.PFilter.principal x : Set Fig5) ⊆ polarBar (Order.PFilter.principal y : Set Fig5) ↔
      x ⊔ y = .one := by
  rw [polarBar_principal_eq_polarD_principal_fig5, polarD_principal_eq_elemPolarD]
  refine ⟨fun h ↦ ?_, fun h z hz ↦ ?_⟩
  · have hx : x ∈ elemPolarD y := h (Order.PFilter.mem_principal.mpr le_rfl)
    rw [mem_elemPolarD_iff, denseSet_fig5_eq] at hx
    exact Set.mem_singleton_iff.mp hx
  · rw [mem_elemPolarD_iff, denseSet_fig5_eq, Set.mem_singleton_iff]
    rw [SetLike.mem_coe, Order.PFilter.mem_principal] at hz
    exact top_unique (by rw [Fig5.top_eq, ← h]; exact sup_le_sup_right hz y)

/-- Explicit characterization of `F_x ∩ F_y ⊆ D` in `Fig5`. -/
theorem inter_principal_subset_denseSet_fig5_iff (x y : Fig5) :
    (Order.PFilter.principal x : Set Fig5) ∩ (Order.PFilter.principal y : Set Fig5) ⊆
        denseSet Fig5 ↔
      (x = .one ∨ y = .one) ∨
        (x ∈ ({.a, .b, .c, .d} : Set Fig5) ∧ y ∈ ({.a, .b, .c, .d} : Set Fig5) ∧
          x ≠ y ∧ ({x, y} : Set Fig5) ≠ {.a, .d}) :=
  (inter_principal_subset_denseSet_fig5_iff_sup x y).trans (sup_eq_one_fig5_iff x y)

/-- Explicit characterization of `F_x ⊆ \overline{F_y}` in `Fig5`. -/
theorem principal_subset_polarBar_principal_fig5_iff (x y : Fig5) :
    (Order.PFilter.principal x : Set Fig5) ⊆ polarBar (Order.PFilter.principal y : Set Fig5) ↔
      (x = .one ∨ y = .one) ∨
        (x ∈ ({.a, .b, .c, .d} : Set Fig5) ∧ y ∈ ({.a, .b, .c, .d} : Set Fig5) ∧
          x ≠ y ∧ ({x, y} : Set Fig5) ≠ {.a, .d}) :=
  (principal_subset_polarBar_principal_fig5_iff_sup x y).trans (sup_eq_one_fig5_iff x y)

/-- Explicit polar and filter-intersection equivalence on `Fig5`. -/
theorem example_3_7 (x y : Fig5) :
    ((Order.PFilter.principal x : Set Fig5) ∩ (Order.PFilter.principal y : Set Fig5) ⊆
        denseSet Fig5 ↔
      (x = .one ∨ y = .one) ∨
        (x ∈ ({.a, .b, .c, .d} : Set Fig5) ∧ y ∈ ({.a, .b, .c, .d} : Set Fig5) ∧
          x ≠ y ∧ ({x, y} : Set Fig5) ≠ {.a, .d})) ∧
    ((Order.PFilter.principal x : Set Fig5) ⊆ polarBar (Order.PFilter.principal y : Set Fig5) ↔
      (x = .one ∨ y = .one) ∨
        (x ∈ ({.a, .b, .c, .d} : Set Fig5) ∧ y ∈ ({.a, .b, .c, .d} : Set Fig5) ∧
          x ≠ y ∧ ({x, y} : Set Fig5) ≠ {.a, .d})) :=
  ⟨inter_principal_subset_denseSet_fig5_iff x y, principal_subset_polarBar_principal_fig5_iff x y⟩

private lemma fig6_complete (x : Fig6) : x ∈ Fig6.elems := by
  cases x <;> decide

private def fig6Ann : Fig6 → List Fig6
  | .zero => [.one] | .a | .b | .c | .d | .one => [.zero]

private def fig6DAnn : Fig6 → List Fig6
  | .zero => [.zero] | .a | .b | .c | .d | .one => [.one]

private def fig6Polar : Fig6 → List Fig6
  | .zero => [.a, .b, .c, .d, .one]
  | .a | .b | .c | .d | .one => [.zero, .a, .b, .c, .d, .one]

private lemma elemAnn_fig6_mem (z : Fig6) : elemAnn z = {x : Fig6 | x ∈ fig6Ann z} :=
  elemAnn_eq_memList Fig6.elems fig6_complete fig6Ann (by decide) z

private lemma elemDoubleAnn_fig6_mem (z : Fig6) :
    elemDoubleAnn z = {x : Fig6 | x ∈ fig6DAnn z} :=
  elemDoubleAnn_eq_memList Fig6.elems fig6_complete elemAnn_fig6_mem fig6DAnn (by decide) z

private lemma elemPolarBar_fig6_mem (z : Fig6) :
    elemPolarBar z = {x : Fig6 | x ∈ fig6Polar z} :=
  elemPolarBar_eq_memList Fig6.elems fig6_complete elemDoubleAnn_fig6_mem fig6Polar (by decide) z

/-- Exact maximal annihilator table `x^0` for `Fig6`. -/
theorem elemAnn_fig6 (x : Fig6) : elemAnn x =
    match x with | .zero => {.one} | .a | .b | .c | .d | .one => {.zero} := by
  rw [elemAnn_fig6_mem]; cases x <;> ext y <;> simp [fig6Ann]

/-- Exact double maximal annihilator table `x^{00}` for `Fig6`. -/
theorem elemDoubleAnn_fig6 (x : Fig6) : elemDoubleAnn x =
    match x with | .zero => {.zero} | .a | .b | .c | .d | .one => {.one} := by
  rw [elemDoubleAnn_fig6_mem]; cases x <;> ext y <;> simp [fig6DAnn]

/-- Exact element polar table `\overline{x}` for `Fig6`. -/
theorem elemPolarBar_fig6 (x : Fig6) : elemPolarBar x =
    match x with
    | .zero => (Order.PFilter.principal Fig6.a : Set Fig6)
    | .a | .b | .c | .d | .one => Set.univ := by
  cases x
  · exact set_eq_principal_of_memList Fig6.elems fig6_complete (elemPolarBar_fig6_mem .zero) .a
      (by decide)
  · exact set_eq_univ_of_memList Fig6.elems fig6_complete (elemPolarBar_fig6_mem .a) (by decide)
  · exact set_eq_univ_of_memList Fig6.elems fig6_complete (elemPolarBar_fig6_mem .b) (by decide)
  · exact set_eq_univ_of_memList Fig6.elems fig6_complete (elemPolarBar_fig6_mem .c) (by decide)
  · exact set_eq_univ_of_memList Fig6.elems fig6_complete (elemPolarBar_fig6_mem .d) (by decide)
  · exact set_eq_univ_of_memList Fig6.elems fig6_complete (elemPolarBar_fig6_mem .one) (by decide)

/-- In `Fig6`, the dense set equals `{a, b, c, d, 1}`. -/
theorem denseSet_fig6_eq : denseSet Fig6 = {.a, .b, .c, .d, .one} := by
  rw [denseSet_eq_list Fig6.elems fig6_complete elemAnn_fig6_mem [.a, .b, .c, .d, .one] (by decide)]
  ext x; simp

/-- In `Fig6`, the dense set equals `F_a`. -/
theorem denseSet_fig6 : denseSet Fig6 = (Order.PFilter.principal Fig6.a : Set Fig6) := by
  rw [denseSet_fig6_eq]
  exact set_eq_principal_of_memList Fig6.elems fig6_complete (l := [.a, .b, .c, .d, .one])
    (by ext x; simp) .a (by decide)

/-- In `Fig6`, the sharp elements are `{0, 1}`. -/
theorem sharpSet_fig6 : sharpSet Fig6 = {.zero, .one} := by
  rw [sharpSet_eq_list Fig6.elems fig6_complete elemDoubleAnn_fig6_mem [.zero, .one] (by decide)]
  ext x; simp

/-- `Fig6` is pseudocomplemented (`zeroᶜ = one`, and `xᶜ = zero` for `x ≠ zero`). -/
theorem hasPseudocomplements_fig6 : HasPseudocomplements Fig6 := by
  intro x
  cases x
  · refine ⟨.one, fun y hy ↦ ?_, fun _ _ ↦ le_top⟩
    rw [Set.mem_singleton_iff.mp hy]; decide
  all_goals
    refine ⟨.zero, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · rw [Set.mem_singleton_iff.mp hy]; decide
    · have h := hy _ rfl
      cases y <;> first | exact le_rfl | exact absurd h (by decide)

end Fig5AndFig6Tables

/-! ### 5. Closed Filters on `Fig1`–`Fig6` (Example 5.4 and Errata) -/

section ClosedFilters

/-- In `Fig1`, a principal filter `F_x` is closed if and only if `x ∈ {0, d, 1}`. -/
theorem isClosedSet_principal_fig1_iff (x : Fig1) :
    IsClosedSet (Order.PFilter.principal x : Set Fig1) ↔ x = .zero ∨ x = .d ∨ x = .one := by
  simpa using isClosedSet_principal_iff_of_table Fig1.elems fig1_complete elemPolarBar_fig1_mem
    (fun y ↦ decide (y = .zero ∨ y = .d ∨ y = .one)) (by decide) x

/-- In `Fig1`, the closed filters are exactly `F_0`, `F_d`, and `F_1`. -/
theorem isClosedSet_filter_fig1_iff (F : Order.PFilter Fig1) :
    IsClosedSet (F : Set Fig1) ↔
      F = Order.PFilter.principal .zero ∨ F = Order.PFilter.principal .d ∨
        F = Order.PFilter.principal .one := by
  rw [isClosedSet_filter_iff_principal isClosedSet_principal_fig1_iff]
  exact ⟨by rintro ⟨x, rfl, rfl | rfl | rfl⟩ <;> simp,
    by rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl, by simp⟩⟩

/-- Source-table correction on `Fig1`: `F_f` is not closed, since `\overline{\overline{F_f}}`
equals `{e, f, 1} ≠ {f, 1}`. -/
theorem not_isClosedSet_principal_fig1_f :
    ¬ IsClosedSet (Order.PFilter.principal Fig1.f : Set Fig1) := by
  rw [isClosedSet_principal_fig1_iff]
  decide

/-- In `Fig1`, `\overline{\overline{F_f}} = {e, f, 1}`. -/
theorem polarBar_polarBar_principal_fig1_f :
    polarBar (polarBar (Order.PFilter.principal Fig1.f : Set Fig1)) = {.e, .f, .one} := by
  ext x
  have h1 : ∀ y, y ∈ (Order.PFilter.principal Fig1.f : Set Fig1) ↔ decide (Fig1.f ≤ y) = true :=
    mem_principal_memList Fig1.f
  have h2 : ∀ y, y ∈ polarBar (Order.PFilter.principal Fig1.f : Set Fig1) ↔
      (polarBarList Fig1.elems fig1Polar (fun z ↦ decide (Fig1.f ≤ z))).contains y = true :=
    fun y ↦ by
      rw [mem_polarBar_iff_polarBarList Fig1.elems fig1_complete elemPolarBar_fig1_mem h1 y,
        List.contains_eq_mem, decide_eq_true_eq]
  rw [mem_polarBar_iff_polarBarList Fig1.elems fig1_complete elemPolarBar_fig1_mem h2 x]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  cases x <;> decide

/-- In `Fig2`, a principal filter `F_x` is closed if and only if `x ∈ {0, e}`. -/
theorem isClosedSet_principal_fig2_iff (x : Fig2) :
    IsClosedSet (Order.PFilter.principal x : Set Fig2) ↔ x = .zero ∨ x = .e := by
  simpa using isClosedSet_principal_iff_of_table Fig2.elems fig2_complete elemPolarBar_fig2_mem
    (fun y ↦ decide (y = .zero ∨ y = .e)) (by decide) x

/-- In `Fig2`, the closed filters are exactly `F_0` and `F_e`. -/
theorem isClosedSet_filter_fig2_iff (F : Order.PFilter Fig2) :
    IsClosedSet (F : Set Fig2) ↔
      F = Order.PFilter.principal .zero ∨ F = Order.PFilter.principal .e := by
  rw [isClosedSet_filter_iff_principal isClosedSet_principal_fig2_iff]
  exact ⟨by rintro ⟨x, rfl, rfl | rfl⟩ <;> simp,
    by rintro (rfl | rfl) <;> exact ⟨_, rfl, by simp⟩⟩

/-- In `Fig3`, a principal filter `F_x` is closed if and only if `x ∈ {0, a, d, f}`. -/
theorem isClosedSet_principal_fig3_iff (x : Fig3) :
    IsClosedSet (Order.PFilter.principal x : Set Fig3) ↔
      x = .zero ∨ x = .a ∨ x = .d ∨ x = .f := by
  simpa using isClosedSet_principal_iff_of_table Fig3.elems fig3_complete elemPolarBar_fig3_mem
    (fun y ↦ decide (y = .zero ∨ y = .a ∨ y = .d ∨ y = .f)) (by decide) x

/-- In `Fig3`, the closed filters are exactly `F_0`, `F_a`, `F_d`, and `F_f`. -/
theorem isClosedSet_filter_fig3_iff (F : Order.PFilter Fig3) :
    IsClosedSet (F : Set Fig3) ↔
      F = Order.PFilter.principal .zero ∨ F = Order.PFilter.principal .a ∨
        F = Order.PFilter.principal .d ∨ F = Order.PFilter.principal .f := by
  rw [isClosedSet_filter_iff_principal isClosedSet_principal_fig3_iff]
  exact ⟨by rintro ⟨x, rfl, rfl | rfl | rfl | rfl⟩ <;> simp,
    by rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl, by simp⟩⟩

/-- In `Fig4`, a principal filter `F_x` is closed if and only if `x ∈ {0, a, c, i}`. -/
theorem isClosedSet_principal_fig4_iff (x : Fig4) :
    IsClosedSet (Order.PFilter.principal x : Set Fig4) ↔
      x = .zero ∨ x = .a ∨ x = .c ∨ x = .i := by
  simpa using isClosedSet_principal_iff_of_table Fig4.elems fig4_complete elemPolarBar_fig4_mem
    (fun y ↦ decide (y = .zero ∨ y = .a ∨ y = .c ∨ y = .i)) (by decide) x

/-- In `Fig4`, the closed filters are exactly `F_0`, `F_a`, `F_c`, and `F_i`. -/
theorem isClosedSet_filter_fig4_iff (F : Order.PFilter Fig4) :
    IsClosedSet (F : Set Fig4) ↔
      F = Order.PFilter.principal .zero ∨ F = Order.PFilter.principal .a ∨
        F = Order.PFilter.principal .c ∨ F = Order.PFilter.principal .i := by
  rw [isClosedSet_filter_iff_principal isClosedSet_principal_fig4_iff]
  exact ⟨by rintro ⟨x, rfl, rfl | rfl | rfl | rfl⟩ <;> simp,
    by rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl, by simp⟩⟩

/-- In `Fig5`, a principal filter `F_x` is closed if and only if `x ∈ {0, a, b, c, 1}`. -/
theorem isClosedSet_principal_fig5_iff (x : Fig5) :
    IsClosedSet (Order.PFilter.principal x : Set Fig5) ↔
      x = .zero ∨ x = .a ∨ x = .b ∨ x = .c ∨ x = .one := by
  simpa using isClosedSet_principal_iff_of_table Fig5.elems fig5_complete elemPolarBar_fig5_mem
    (fun y ↦ decide (y = .zero ∨ y = .a ∨ y = .b ∨ y = .c ∨ y = .one)) (by decide) x

/-- In `Fig5`, the closed filters are exactly `F_0`, `F_a`, `F_b`, `F_c`, and `F_1`. -/
theorem isClosedSet_filter_fig5_iff (F : Order.PFilter Fig5) :
    IsClosedSet (F : Set Fig5) ↔
      F = Order.PFilter.principal .zero ∨ F = Order.PFilter.principal .a ∨
        F = Order.PFilter.principal .b ∨ F = Order.PFilter.principal .c ∨
        F = Order.PFilter.principal .one := by
  rw [isClosedSet_filter_iff_principal isClosedSet_principal_fig5_iff]
  exact ⟨by rintro ⟨x, rfl, rfl | rfl | rfl | rfl | rfl⟩ <;> simp,
    by rintro (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl, by simp⟩⟩

/-- In `Fig5`, the principal filter `F_a` is closed. -/
theorem isClosedSet_principal_fig5_a :
    IsClosedSet (Order.PFilter.principal Fig5.a : Set Fig5) :=
  (isClosedSet_principal_fig5_iff .a).mpr (Or.inr (Or.inl rfl))

/-- Witness that `F_d` is not closed in `Fig5`. -/
theorem not_isClosedSet_principal_fig5_d :
    ¬ IsClosedSet (Order.PFilter.principal Fig5.d : Set Fig5) := by
  rw [isClosedSet_principal_fig5_iff]
  decide

/-- In `Fig5`, `\overline{\overline{F_d}} = F_a`. -/
theorem polarBar_polarBar_principal_fig5_d :
    polarBar (polarBar (Order.PFilter.principal Fig5.d : Set Fig5)) =
      (Order.PFilter.principal Fig5.a : Set Fig5) := by
  ext x
  have h1 : ∀ y, y ∈ (Order.PFilter.principal Fig5.d : Set Fig5) ↔ decide (Fig5.d ≤ y) = true :=
    mem_principal_memList Fig5.d
  have h2 : ∀ y, y ∈ polarBar (Order.PFilter.principal Fig5.d : Set Fig5) ↔
      (polarBarList Fig5.elems fig5Polar (fun z ↦ decide (Fig5.d ≤ z))).contains y = true :=
    fun y ↦ by
      rw [mem_polarBar_iff_polarBarList Fig5.elems fig5_complete elemPolarBar_fig5_mem h1 y,
        List.contains_eq_mem, decide_eq_true_eq]
  rw [mem_polarBar_iff_polarBarList Fig5.elems fig5_complete elemPolarBar_fig5_mem h2 x,
    SetLike.mem_coe, Order.PFilter.mem_principal]
  cases x <;> decide

/-- In `Fig6`, a principal filter `F_x` is closed if and only if `x ∈ {0, a}`. -/
theorem isClosedSet_principal_fig6_iff (x : Fig6) :
    IsClosedSet (Order.PFilter.principal x : Set Fig6) ↔ x = .zero ∨ x = .a := by
  simpa using isClosedSet_principal_iff_of_table Fig6.elems fig6_complete elemPolarBar_fig6_mem
    (fun y ↦ decide (y = .zero ∨ y = .a)) (by decide) x

/-- In `Fig6`, the closed filters are exactly `F_0` and `F_a`. -/
theorem isClosedSet_filter_fig6_iff (F : Order.PFilter Fig6) :
    IsClosedSet (F : Set Fig6) ↔
      F = Order.PFilter.principal .zero ∨ F = Order.PFilter.principal .a := by
  rw [isClosedSet_filter_iff_principal isClosedSet_principal_fig6_iff]
  exact ⟨by rintro ⟨x, rfl, rfl | rfl⟩ <;> simp,
    by rintro (rfl | rfl) <;> exact ⟨_, rfl, by simp⟩⟩

end ClosedFilters

end Papers.arxiv_2306_09958
