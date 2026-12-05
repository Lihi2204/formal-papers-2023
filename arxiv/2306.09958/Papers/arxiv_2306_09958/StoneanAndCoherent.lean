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

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2306_09958.Annihilator
public import Papers.arxiv_2306_09958.LatticeExamples

/-!
# Stonean Lattices, D-Stonean Lattices, and Coherent and Closed Filters

This module formalizes Sections 3 and 4 of Ivan Chajda, Miroslav Kolařík, and Helmut Länger,
"Special filters in bounded lattices" (`arXiv:2306.09958`). It introduces Stonean and `D`-Stonean
bounded lattices via maximal annihilators, connects them to Balbes–Horn Stone pseudocomplemented
lattices, establishes the mutual independence of the defining conditions on explicit finite
non-distributive lattices (`Fig1`, `Fig2`, `Fig3`, `Fig4`, `Fig5`), proves equivalent filter and
polar characterizations of `D`-Stonean lattices under the Ascending Chain Condition
(`[WellFoundedGT L]`), develops the coherence operator `c(F)` and coherent filters (including
closure under meets in distributive ACC lattices and sufficient conditions for `c(F)` to be a
`D`-filter), and formalizes closed filters together with their complete lattice and closure hull,
proved in Lean with standard axioms.

## Main declarations

- `IsStonean`, `HasDensePolarEquiv`, `IsDStonean`: Stonean and `D`-Stonean bounded lattices and
  their characterizations in terms of `elemAnn`, `elemPolarBar`, and `elemPolarD`.
- `isStonean_of_pseudocomplemented`, `hasDensePolarEquiv_of_pseudocomplemented`,
  `isDStonean_of_balbesHorn`, `instIsDStoneanOfBooleanAlgebra`: bridge from Balbes–Horn Stone
  pseudocomplemented lattices and Boolean algebras.
- `polarBar_elemPolarBar_eq_polarBar_elemAnn`, `isStonean_iff_forall_polarBar_elemPolarBar_subset`,
  `setSup_singleton_elemAnn_subset_denseSet`, `sup_mem_denseSet_of_mem_elemAnn`: polar properties of
  Stonean and `D`-Stonean lattices.
- `instIsStoneanFig1`, `not_hasDensePolarEquiv_fig1`, `hasDensePolarEquiv_fig4`,
  `not_isStonean_fig4`, `instIsDStoneanFig5`, `independence_isStonean_hasDensePolarEquiv`:
  independence of the two conditions and realization of all four truth combinations.
- `tfae_hasDensePolarEquiv`, `isDStonean_tfae_of_isStonean`: four-way equivalence relating the
  `D`-polar condition to filter polars `\overline F = F^D` and `F ∩ G ⊆ D ↔ F ⊆ \overline G`.
- `coherentOp`, `IsCoherentFilter`, `subset_coherentOp_of_forall_union_eq_univ`,
  `coherentOp_inf_closed_of_isDistribLattice`, `coherentOpFilter`, `isDFilter_coherentOpFilter`,
  `setInf_elemPolarBar_subset_iff`, `coherentOp_subset_of_isDStonean`,
  `isCoherentFilter_of_isDStonean`: coherence operator `c(F)` and coherent filters.
- `IsClosedFilter`, `denseSet_subset_polarBar`, `polarBar_eq_univ_iff_subset_denseSet`,
  `IsClosedFilter.isDFilter`, `isClosedFilter_sInf`, `closedFilterHull`,
  `closedFilterClosureOperator`, `instCompleteLatticeClosedFilter`: closed filters and their
  complete lattice with least element `denseFilter L` under ACC.

## Source correspondence

From `main.tex` (`arXiv:2306.09958`), Sections 3 and 4:

- Balbes–Horn Stone lattices (lines 380–383): `isStonean_of_pseudocomplemented`,
  `hasDensePolarEquiv_of_pseudocomplemented`, `isDStonean_of_balbesHorn`,
  `instIsDStoneanOfBooleanAlgebra`.
- Definition 3.1 (`\label{def1}`, lines 386–398): `IsStonean`, `HasDensePolarEquiv`, `IsDStonean`,
  `isStonean_iff_forall_elemAnn_subset_elemPolarBar`,
  `hasDensePolarEquiv_iff_forall_elemPolarBar_eq_elemPolarD`,
  `isDStonean_iff_elemAnn_subset_and_elemPolarBar_eq`.
- Proposition 3.2 (lines 401–415): `polarBar_elemPolarBar_eq_polarBar_elemAnn`,
  `isStonean_iff_forall_polarBar_elemPolarBar_subset`.
- Lemma 3.3 (lines 419–425): `setSup_singleton_elemAnn_subset_denseSet`,
  `sup_mem_denseSet_of_mem_elemAnn`.
- Example 3.4 (lines 427–487): `not_isStonean_fig2`, `not_hasDensePolarEquiv_fig2`,
  `not_isStonean_fig3`, `not_hasDensePolarEquiv_fig3`.
- Theorem 3.5 (lines 489–554): `instIsStoneanFig1`, `not_hasDensePolarEquiv_fig1`,
  `hasDensePolarEquiv_fig4`, `not_isStonean_fig4`, `independence_isStonean_hasDensePolarEquiv`.
- Theorem 3.6 (`\label{thm9}`, lines 558–591): `setSup_coe_pfilter_eq_inter`,
  `tfae_hasDensePolarEquiv`, `isDStonean_tfae_of_isStonean`.
- Example 3.7 (`\label{exam2b}`, lines 595–642): `instIsDStoneanFig5`,
  `fig5_inter_subset_denseSet_iff`.
- Definition 4.1 and monotonicity (lines 646–656): `coherentOp`, `IsCoherentFilter`,
  `coherentOp_mono`, `coherentOp_inf_subset`.
- Example 4.2 (lines 658–668): `isCoherentFilter_principal_e_fig2`,
  `not_isCoherentFilter_principal_a_fig2`, `isCoherentFilter_principal_a_fig3`,
  `not_isCoherentFilter_principal_b_fig3`.
- Lemma 4.3 (`\label{lem2}`, lines 670–680): `subset_coherentOp_of_forall_union_eq_univ`,
  `subset_coherentOp_of_subset_denseSet`, `coherentOp_inf_closed_of_isDistribLattice`.
- Proposition 4.4 (`\label{prop3}`, lines 682–708): `isPFilter_coherentOp_of_inf_mem`,
  `coherentOpFilter`, `isDFilter_coherentOpFilter`, `setInf_elemPolarBar_subset_iff`,
  `inf_mem_coherentOp_of_forall_setInf_elemPolarBar_subset`,
  `isDFilter_coherentOpFilter_of_forall_setInf_elemPolarBar_subset` (clarifying the printed slip
  "D-filter of F" in item (i) to "D-filter of L", and generalizing (i) and (iii) from proper
  filters to arbitrary filters), plus `fig2_proper_pfilter_elemPolarBar_inf_subset`.
- Theorem 4.5 (`\label{th1}`, lines 712–722): `coherentOp_subset_of_isDStonean`.
- Example 4.6 (lines 726–728): `coherentOp_principal_a_subset_fig2`.
- Corollary 4.7 (lines 732–734): `isCoherentFilter_of_isDStonean`.
- Closed filters and Examples 4.8, 4.10 (lines 736–740, 759–761): `IsClosedFilter`,
  `isClosedFilter_principal_a_fig5`, `isCoherentFilter_principal_a_fig5`,
  `isClosedFilter_principal_e_fig2`, `not_isClosedFilter_principal_f_fig2`,
  `not_isCoherentFilter_principal_f_fig2`.
- Corollary 4.9 (lines 742–757): `denseSet_subset_polarBar`,
  `polarBar_eq_univ_iff_subset_denseSet`, `IsClosedFilter.isDFilter`.
- Remark 4.11 (lines 763–765): `isClosedFilter_sInf`, `closedFilterHull`,
  `closedFilterClosureOperator`, `instCompleteLatticeClosedFilter`,
  `isClosedFilter_denseFilter`, `bot_closedFilter_eq_denseFilter`.

## Formalization Notes

In the proof of Theorem 3.5 (`main.tex` line 494 of `arXiv:2306.09958`), the paper asserts that
the lattice `Fig1` fails condition (2) on the pair `(e, g)` because
`1 ∉ g = g ∨ g = e^{00} ∨ g^{00}`, carrying forward a miscomputed row in Example 2.1's table
(`main.tex` lines 195–197) where `e^0 = c` and `e^{00} = g` were listed. In `Fig1`,
`c ⊓ e = a ≠ 0` and `b ⊓ e = 0`, so in fact `e^0 = {b}` and `e^{00} = b^0 = {e, g}`
(`elemAnn_e_fig1`, `elemDoubleAnn_e_fig1`), giving `1 = e ⊔ g ∈ e^{00} ∨ g^{00}`
(`top_mem_setSup_elemDoubleAnn_e_g_fig1`). The theorem's conclusion
for `Fig1` remains true via the pair `(a, d)`, since `a ⊔ d = e ∉ denseSet Fig1` whereas
`1 = a ⊔ g ∈ a^{00} ∨ d^{00}` (`not_hasDensePolarEquiv_fig1`).
-/

@[expose] public section

namespace Papers.arxiv_2306_09958

open PaperLib

/-! ### Stonean and D-Stonean Lattices -/

section StoneanDefinitions

/-- A bounded lattice `L` is Stonean if `⊤ ∈ x^{00} ∨ y^{00}` for every `x : L` and every
`y ∈ elemAnn x`. -/
class IsStonean (L : Type*) [Lattice L] [BoundedOrder L] : Prop where
  /-- For every `x : L` and `y ∈ elemAnn x`, the join set `x^{00} ∨ y^{00}` contains `⊤`. -/
  top_mem_setSup_of_mem_elemAnn :
    ∀ x : L, ∀ y ∈ elemAnn x, (⊤ : L) ∈ setSup (elemDoubleAnn x) (elemDoubleAnn y)

lemma isStonean_iff {L : Type*} [Lattice L] [BoundedOrder L] :
    IsStonean L ↔
      ∀ x : L, ∀ y ∈ elemAnn x, (⊤ : L) ∈ setSup (elemDoubleAnn x) (elemDoubleAnn y) :=
  ⟨fun h ↦ h.top_mem_setSup_of_mem_elemAnn, fun h ↦ ⟨h⟩⟩

/-- The `D`-polar equivalence property on a bounded lattice `L`: for all `x, y : L`,
`x ⊔ y ∈ denseSet L ↔ ⊤ ∈ x^{00} ∨ y^{00}`. -/
def HasDensePolarEquiv (L : Type*) [Lattice L] [BoundedOrder L] : Prop :=
  ∀ x y : L, x ⊔ y ∈ denseSet L ↔ (⊤ : L) ∈ setSup (elemDoubleAnn x) (elemDoubleAnn y)

lemma hasDensePolarEquiv_def {L : Type*} [Lattice L] [BoundedOrder L] :
    HasDensePolarEquiv L =
      (∀ x y : L, x ⊔ y ∈ denseSet L ↔ (⊤ : L) ∈ setSup (elemDoubleAnn x) (elemDoubleAnn y)) :=
  rfl

lemma hasDensePolarEquiv_iff {L : Type*} [Lattice L] [BoundedOrder L] :
    HasDensePolarEquiv L ↔
      ∀ x y : L, x ⊔ y ∈ denseSet L ↔ (⊤ : L) ∈ setSup (elemDoubleAnn x) (elemDoubleAnn y) :=
  Iff.rfl

/-- A bounded lattice `L` is `D`-Stonean if it is Stonean and satisfies `HasDensePolarEquiv L`. -/
class IsDStonean (L : Type*) [Lattice L] [BoundedOrder L] : Prop extends IsStonean L where
  /-- For all `x, y : L`, `x ⊔ y ∈ denseSet L` holds iff `⊤ ∈ x^{00} ∨ y^{00}`. -/
  sup_mem_denseSet_iff :
    ∀ x y : L, x ⊔ y ∈ denseSet L ↔ (⊤ : L) ∈ setSup (elemDoubleAnn x) (elemDoubleAnn y)

variable {L : Type*} [Lattice L] [BoundedOrder L]

lemma IsDStonean.hasDensePolarEquiv [IsDStonean L] : HasDensePolarEquiv L :=
  IsDStonean.sup_mem_denseSet_iff

lemma isDStonean_iff : IsDStonean L ↔ IsStonean L ∧ HasDensePolarEquiv L :=
  ⟨fun h ↦ ⟨h.toIsStonean, h.sup_mem_denseSet_iff⟩,
    fun ⟨h1, h2⟩ ↦ { toIsStonean := h1, sup_mem_denseSet_iff := h2 }⟩

/-- A bounded lattice `L` is Stonean if and only if `a^0 ⊆ \overline a` for all `a : L`. -/
lemma isStonean_iff_forall_elemAnn_subset_elemPolarBar :
    IsStonean L ↔ ∀ x : L, elemAnn x ⊆ elemPolarBar x := by
  rw [isStonean_iff]
  refine ⟨fun h x y hy ↦ ?_, fun h x y hy ↦ ?_⟩
  · rw [mem_elemPolarBar_iff, setSup_comm]
    exact h x y hy
  · rw [setSup_comm]
    exact mem_elemPolarBar_iff.mp (h x hy)

/-- A bounded lattice `L` satisfies `HasDensePolarEquiv L` if and only if `\overline x = x^D`
for every `x : L`. -/
lemma hasDensePolarEquiv_iff_forall_elemPolarBar_eq_elemPolarD :
    HasDensePolarEquiv L ↔ ∀ x : L, elemPolarBar x = elemPolarD x := by
  rw [hasDensePolarEquiv_iff]
  refine ⟨fun h x ↦ Set.ext fun y ↦ ?_, fun h x y ↦ ?_⟩
  · rw [mem_elemPolarBar_iff, mem_elemPolarD_iff]
    exact (h y x).symm
  · have hy : y ∈ elemPolarBar x ↔ y ∈ elemPolarD x := by rw [h x]
    rw [mem_elemPolarBar_iff, mem_elemPolarD_iff, setSup_comm, sup_comm] at hy
    exact hy.symm

/-- A bounded lattice `L` is `D`-Stonean if and only if `x^0 ⊆ \overline x = x^D` for all `x`. -/
lemma isDStonean_iff_elemAnn_subset_and_elemPolarBar_eq :
    IsDStonean L ↔ ∀ x : L, elemAnn x ⊆ elemPolarBar x ∧ elemPolarBar x = elemPolarD x := by
  rw [isDStonean_iff, isStonean_iff_forall_elemAnn_subset_elemPolarBar,
    hasDensePolarEquiv_iff_forall_elemPolarBar_eq_elemPolarD, forall_and]

end StoneanDefinitions

section BalbesHornBridge

/-- Any bounded pseudocomplemented lattice satisfying `xᶜ ⊔ xᶜᶜ = ⊤` for all `x` is Stonean. -/
theorem isStonean_of_pseudocomplemented {L : Type*} [ComplPseudocomplementedLattice L]
    [OrderTop L] (h : ∀ x : L, xᶜ ⊔ xᶜᶜ = ⊤) :
    @IsStonean L _ { ‹OrderTop L›, ‹ComplPseudocomplementedLattice L›.toOrderBot with } := by
  let bo : BoundedOrder L :=
    { ‹OrderTop L›, ‹ComplPseudocomplementedLattice L›.toOrderBot with }
  refine @IsStonean.mk L _ bo fun x y hy ↦ ?_
  change y ∈ elemAnn x at hy
  rw [elemAnn_eq_singleton_compl, Set.mem_singleton_iff] at hy
  subst hy
  change (⊤ : L) ∈ setSup (elemDoubleAnn x) (elemDoubleAnn xᶜ)
  rw [elemDoubleAnn_eq_singleton_compl_compl, elemDoubleAnn_eq_singleton_compl_compl,
    ComplPseudocomplementedLattice.compl_compl_compl, setSup_singleton_singleton,
    Set.mem_singleton_iff, sup_comm]
  exact (h x).symm

/-- Any bounded pseudocomplemented lattice satisfying the second De Morgan identity
`xᶜ ⊔ yᶜ = (x ⊓ y)ᶜ` satisfies `HasDensePolarEquiv L`. -/
theorem hasDensePolarEquiv_of_pseudocomplemented {L : Type*} [ComplPseudocomplementedLattice L]
    [OrderTop L] (h : ∀ x y : L, xᶜ ⊔ yᶜ = (x ⊓ y)ᶜ) :
    @HasDensePolarEquiv L _
      { ‹OrderTop L›, ‹ComplPseudocomplementedLattice L›.toOrderBot with } := by
  intro x y
  change x ⊔ y ∈ denseSet L ↔ (⊤ : L) ∈ setSup (elemDoubleAnn x) (elemDoubleAnn y)
  rw [mem_denseSet_iff, isDenseElem_iff, elemAnn_eq_singleton_compl,
    Set.singleton_eq_singleton_iff, elemDoubleAnn_eq_singleton_compl_compl,
    elemDoubleAnn_eq_singleton_compl_compl, setSup_singleton_singleton, Set.mem_singleton_iff,
    ComplPseudocomplementedLattice.compl_sup_eq,
    ← ComplPseudocomplementedLattice.compl_eq_top_iff, ← h xᶜ yᶜ, eq_comm]

/-- Every Balbes–Horn Stone lattice (`xᶜ ⊔ xᶜᶜ = ⊤` and `xᶜ ⊔ yᶜ = (x ⊓ y)ᶜ`) is `D`-Stonean. -/
theorem isDStonean_of_balbesHorn {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]
    (h1 : ∀ x : L, xᶜ ⊔ xᶜᶜ = ⊤) (h2 : ∀ x y : L, xᶜ ⊔ yᶜ = (x ⊓ y)ᶜ) :
    @IsDStonean L _ { ‹OrderTop L›, ‹ComplPseudocomplementedLattice L›.toOrderBot with } :=
  let bo : BoundedOrder L :=
    { ‹OrderTop L›, ‹ComplPseudocomplementedLattice L›.toOrderBot with }
  @IsDStonean.mk L _ bo (isStonean_of_pseudocomplemented h1)
    (fun x y ↦ hasDensePolarEquiv_of_pseudocomplemented h2 x y)

/-- Every Boolean algebra is a `D`-Stonean bounded lattice. -/
instance instIsDStoneanOfBooleanAlgebra {L : Type*} [BooleanAlgebra L] : IsDStonean L := by
  let p := BooleanAlgebra.toComplPseudocomplementedLattice (L := L)
  exact @isDStonean_of_balbesHorn L p _ (fun x ↦ by rw [compl_compl, sup_comm, sup_compl_eq_top])
    (fun _ _ ↦ compl_inf.symm)

end BalbesHornBridge

section StoneanPolarProperties

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- In a Stonean ACC lattice, `a^0 ≤_2 \overline a` forces
`\overline{\overline a} = \overline{a^0}`. -/
theorem polarBar_elemPolarBar_eq_polarBar_elemAnn [WellFoundedGT L] [IsStonean L] {a : L}
    (h : SetLeTwo (elemAnn a) (elemPolarBar a)) :
    polarBar (elemPolarBar a) = polarBar (elemAnn a) := by
  have hsub : elemAnn a ⊆ elemPolarBar a :=
    isStonean_iff_forall_elemAnn_subset_elemPolarBar.mp ‹IsStonean L› a
  refine Set.Subset.antisymm (polarBar_anti hsub) fun b hb ↦ ?_
  rw [mem_polarBar_iff] at hb ⊢
  intro c hc
  obtain ⟨d, hd, hdc⟩ := h c hc
  obtain ⟨u, hu, v, hv, huv⟩ := hb d hd
  obtain ⟨w, hw, hvw⟩ := elemDoubleAnn_setLeOne_elemDoubleAnn_of_le hdc v hv
  exact ⟨u, hu, w, hw, top_unique (huv.symm.trans_le (sup_le_sup_left hvw u))⟩

/-- A bounded lattice `L` is Stonean if and only if `\overline{\overline x} ⊆ \overline{x^0}`
for every `x : L`. -/
theorem isStonean_iff_forall_polarBar_elemPolarBar_subset :
    IsStonean L ↔ ∀ x : L, polarBar (elemPolarBar x) ⊆ polarBar (elemAnn x) := by
  rw [isStonean_iff_forall_elemAnn_subset_elemPolarBar]
  refine forall_congr' fun x ↦ ⟨fun h ↦ polarBar_anti h, fun h ↦ ?_⟩
  rw [elemPolarBar_def] at h ⊢
  have hx : ({x} : Set L) ⊆ polarBar (polarBar ({x} : Set L)) := subset_polarBar_polarBar {x}
  exact subset_polarBar_iff.mp (hx.trans h)

/-- In a `D`-Stonean lattice, `a ⊔ b` is dense for every `b ∈ elemAnn a`. -/
lemma sup_mem_denseSet_of_mem_elemAnn [IsDStonean L] {a b : L} (hb : b ∈ elemAnn a) :
    a ⊔ b ∈ denseSet L :=
  (IsDStonean.sup_mem_denseSet_iff a b).mpr (IsStonean.top_mem_setSup_of_mem_elemAnn a b hb)

/-- In a `D`-Stonean lattice, `{a} ∨ a^0 ⊆ D`. -/
theorem setSup_singleton_elemAnn_subset_denseSet [IsDStonean L] (a : L) :
    setSup ({a} : Set L) (elemAnn a) ⊆ denseSet L := by
  rintro _ ⟨u, hu, b, hb, rfl⟩
  rw [Set.mem_singleton_iff.mp hu]
  exact sup_mem_denseSet_of_mem_elemAnn hb

end StoneanPolarProperties

/-! ### Finite Lattice Decision Helpers, Counterexamples, and Independence -/

section FiniteEvaluators

private def elemAnnList {L : Type*} [Lattice L] [BoundedOrder L]
    [DecidableEq L] [DecidableLE L] (elems : List L) (a : L) : List L :=
  elems.filter fun x ↦
    decide (x ⊓ a = ⊥) && elems.all fun y ↦ !decide (y ⊓ a = ⊥) || !decide (x ≤ y) || decide (y ≤ x)

private lemma mem_elemAnn_iff_mem_elemAnnList {L : Type*} [Lattice L] [BoundedOrder L]
    [DecidableEq L] [DecidableLE L] {elems : List L} (hcomp : ∀ x : L, x ∈ elems) (a x : L) :
    x ∈ elemAnn a ↔ x ∈ elemAnnList elems a := by
  rw [elemAnnList, List.mem_filter, Bool.and_eq_true, List.all_eq_true]
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  rw [mem_elemAnn_iff, maximal_iff]
  refine ⟨fun ⟨hxa, hmax⟩ ↦ ⟨hcomp x, ?_, fun y _ ↦ ?_⟩,
    fun ⟨_, hxa, hmax⟩ ↦ ⟨?_, fun y hy hxy ↦ ?_⟩⟩
  · exact hxa a rfl
  · by_cases hya : y ⊓ a = ⊥
    · by_cases hxy : x ≤ y
      · exact Or.inr ((hmax (fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz]; exact hya) hxy).ge)
      · exact Or.inl (Or.inr hxy)
    · exact Or.inl (Or.inl hya)
  · intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact hxa
  · have hya : y ⊓ a = ⊥ := hy a rfl
    rcases hmax y (hcomp y) with (hnot | hnot) | hyx
    · exact (hnot hya).elim
    · exact (hnot hxy).elim
    · exact hxy.antisymm hyx

private def elemDoubleAnnList {L : Type*} [Lattice L] [BoundedOrder L]
    [DecidableEq L] [DecidableLE L] (elems : List L) (a : L) : List L :=
  let ann := elemAnnList elems a
  elems.filter fun x ↦
    ann.all (fun y ↦ decide (x ⊓ y = ⊥)) &&
      elems.all fun z ↦
        !(ann.all fun y ↦ decide (z ⊓ y = ⊥)) || !decide (x ≤ z) || decide (z ≤ x)

private lemma mem_elemDoubleAnn_iff_mem_elemDoubleAnnList {L : Type*} [Lattice L] [BoundedOrder L]
    [DecidableEq L] [DecidableLE L] {elems : List L} (hcomp : ∀ x : L, x ∈ elems) (a x : L) :
    x ∈ elemDoubleAnn a ↔ x ∈ elemDoubleAnnList elems a := by
  rw [elemDoubleAnnList, List.mem_filter, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  rw [elemDoubleAnn_def, mem_maxAnn_iff, maximal_iff]
  have hann : ∀ w : L, (w ∈ annihilator (elemAnn a)) ↔
      ∀ y ∈ elemAnnList elems a, w ⊓ y = ⊥ := by
    intro w
    rw [mem_annihilator_iff]
    refine ⟨fun h y hy ↦ h y ((mem_elemAnn_iff_mem_elemAnnList hcomp a y).mpr hy),
      fun h y hy ↦ h y ((mem_elemAnn_iff_mem_elemAnnList hcomp a y).mp hy)⟩
  refine ⟨fun ⟨hxa, hmax⟩ ↦ ⟨hcomp x, (hann x).mp hxa, fun z _ ↦ ?_⟩,
    fun ⟨_, hxa, hmax⟩ ↦ ⟨(hann x).mpr hxa, fun z hz hxz ↦ ?_⟩⟩
  · by_cases hza : (elemAnnList elems a).all (fun y ↦ decide (z ⊓ y = ⊥)) = true
    · by_cases hxz : x ≤ z
      · have hza' : ∀ y ∈ elemAnnList elems a, z ⊓ y = ⊥ := fun y hy ↦
          decide_eq_true_eq.mp (List.all_eq_true.mp hza y hy)
        exact Or.inr ((hmax ((hann z).mpr hza') hxz).ge)
      · exact Or.inl (Or.inr hxz)
    · exact Or.inl (Or.inl (Bool.eq_false_iff.mpr hza))
  · rcases hmax z (hcomp z) with (hnot | hnot) | hzx
    · refine (Bool.eq_false_iff.mp hnot ?_).elim
      exact List.all_eq_true.mpr fun y hy ↦ decide_eq_true_eq.mpr ((hann z).mp hz y hy)
    · exact (hnot hxz).elim
    · exact hxz.antisymm hzx

private def denseBool {L : Type*} [Lattice L] [BoundedOrder L]
    [DecidableEq L] (elems : List L) (a : L) : Bool :=
  elems.all fun x ↦ decide (x ⊓ a = ⊥) == decide (x = ⊥)

private lemma mem_denseSet_iff_denseBool {L : Type*} [Lattice L] [BoundedOrder L]
    [DecidableEq L] {elems : List L} (hcomp : ∀ x : L, x ∈ elems) (a : L) :
    a ∈ denseSet L ↔ denseBool elems a = true := by
  rw [denseBool, List.all_eq_true, mem_denseSet_iff, isDenseElem_iff_annihilator_eq_bot,
    Set.ext_iff]
  simp only [beq_iff_eq, mem_annihilator_iff, Set.mem_singleton_iff]
  refine ⟨fun h x _ ↦ decide_eq_decide.mpr (by simpa only [forall_eq] using h x),
    fun h x ↦ by simpa only [forall_eq] using decide_eq_decide.mp (h x (hcomp x))⟩

private def isStoneanBool {L : Type*} [Lattice L] [BoundedOrder L]
    [DecidableEq L] [DecidableLE L] (elems : List L) (dAnn : L → List L) : Bool :=
  elems.all fun x ↦
    (elemAnnList elems x).all fun y ↦
      (dAnn x).any fun u ↦ (dAnn y).any fun v ↦ decide (u ⊔ v = ⊤)

private lemma isStonean_of_isStoneanBool {L : Type*} [Lattice L] [BoundedOrder L]
    [DecidableEq L] [DecidableLE L] {elems : List L} (hcomp : ∀ x : L, x ∈ elems)
    {dAnn : L → List L} (hd : ∀ x u : L, u ∈ elemDoubleAnn x ↔ u ∈ dAnn x)
    (h : isStoneanBool elems dAnn = true) : IsStonean L := by
  rw [isStonean_iff]
  intro x y hy
  rw [isStoneanBool, List.all_eq_true] at h
  have hx :=
    List.all_eq_true.mp (h x (hcomp x)) y ((mem_elemAnn_iff_mem_elemAnnList hcomp x y).mp hy)
  obtain ⟨u, hu, hv⟩ := List.any_eq_true.mp hx
  obtain ⟨v, hv, huv⟩ := List.any_eq_true.mp hv
  exact ⟨u, (hd x u).mpr hu, v, (hd y v).mpr hv, decide_eq_true_eq.mp huv⟩

private def hasDensePolarEquivBool {L : Type*} [Lattice L] [BoundedOrder L]
    [DecidableEq L] (elems : List L) (dAnn : L → List L) : Bool :=
  elems.all fun x ↦ elems.all fun y ↦
    denseBool elems (x ⊔ y) ==
      (dAnn x).any fun u ↦ (dAnn y).any fun v ↦ decide (u ⊔ v = ⊤)

private lemma hasDensePolarEquiv_of_bool {L : Type*} [Lattice L] [BoundedOrder L]
    [DecidableEq L] {elems : List L} (hcomp : ∀ x : L, x ∈ elems)
    {dAnn : L → List L} (hd : ∀ x u : L, u ∈ elemDoubleAnn x ↔ u ∈ dAnn x)
    (h : hasDensePolarEquivBool elems dAnn = true) : HasDensePolarEquiv L := by
  rw [hasDensePolarEquiv_iff]
  intro x y
  rw [hasDensePolarEquivBool, List.all_eq_true] at h
  have hxy := List.all_eq_true.mp (h x (hcomp x)) y (hcomp y)
  rw [beq_iff_eq] at hxy
  rw [mem_denseSet_iff_denseBool hcomp (x ⊔ y), hxy, List.any_eq_true]
  refine ⟨fun ⟨u, hu, huv⟩ ↦ ?_, fun ⟨u, hu, v, hv, huv⟩ ↦ ?_⟩
  · obtain ⟨v, hv, heq⟩ := List.any_eq_true.mp huv
    exact ⟨u, (hd x u).mpr hu, v, (hd y v).mpr hv, decide_eq_true_eq.mp heq⟩
  · exact ⟨u, (hd x u).mp hu, List.any_eq_true.mpr ⟨v, (hd y v).mp hv, decide_eq_true_eq.mpr huv⟩⟩

private def elemPolarBarList {L : Type*} [Lattice L] [BoundedOrder L]
    [DecidableEq L] (elems : List L) (dAnn : L → List L) (a : L) : List L :=
  elems.filter fun x ↦ (dAnn x).any fun u ↦ (dAnn a).any fun v ↦ decide (u ⊔ v = ⊤)

private lemma mem_elemPolarBar_iff_mem_elemPolarBarList {L : Type*} [Lattice L] [BoundedOrder L]
    [DecidableEq L] {elems : List L} (hcomp : ∀ x : L, x ∈ elems)
    {dAnn : L → List L} (hd : ∀ x u : L, u ∈ elemDoubleAnn x ↔ u ∈ dAnn x) (a x : L) :
    x ∈ elemPolarBar a ↔ x ∈ elemPolarBarList elems dAnn a := by
  rw [elemPolarBarList, List.mem_filter, mem_elemPolarBar_iff, mem_setSup_iff]
  simp only [List.any_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨u, hu, v, hv, huv⟩ ↦ ⟨hcomp x, u, (hd x u).mp hu, v, (hd a v).mp hv, huv⟩,
    fun ⟨_, u, hu, v, hv, huv⟩ ↦ ⟨u, (hd x u).mpr hu, v, (hd a v).mpr hv, huv⟩⟩

private def polarBarList {L : Type*} [Lattice L] [BoundedOrder L]
    [DecidableEq L] (elems : List L) (dAnn : L → List L) (A : List L) : List L :=
  elems.filter fun x ↦ A.all fun y ↦
    (dAnn x).any fun u ↦ (dAnn y).any fun v ↦ decide (u ⊔ v = ⊤)

private lemma mem_polarBar_iff_mem_polarBarList {L : Type*} [Lattice L] [BoundedOrder L]
    [DecidableEq L] {elems : List L} (hcomp : ∀ x : L, x ∈ elems)
    {dAnn : L → List L} (hd : ∀ x u : L, u ∈ elemDoubleAnn x ↔ u ∈ dAnn x)
    (A : List L) (x : L) :
    x ∈ polarBar {y : L | y ∈ A} ↔ x ∈ polarBarList elems dAnn A := by
  rw [polarBarList, List.mem_filter, mem_polarBar_iff, List.all_eq_true]
  simp only [Set.mem_ofPred_eq, mem_setSup_iff, List.any_eq_true, decide_eq_true_eq]
  refine ⟨fun h ↦ ⟨hcomp x, fun y hy ↦ ?_⟩, fun ⟨_, h⟩ y hy ↦ ?_⟩
  · obtain ⟨u, hu, v, hv, huv⟩ := h y hy
    exact ⟨u, (hd x u).mp hu, v, (hd y v).mp hv, huv⟩
  · obtain ⟨u, hu, v, hv, huv⟩ := h y hy
    exact ⟨u, (hd x u).mpr hu, v, (hd y v).mpr hv, huv⟩

end FiniteEvaluators

section ExamplesAndIndependence

private lemma fig1_complete (x : Fig1) : x ∈ Fig1.elems := by cases x <;> decide
private lemma fig2_complete (x : Fig2) : x ∈ Fig2.elems := by cases x <;> decide
private lemma fig3_complete (x : Fig3) : x ∈ Fig3.elems := by cases x <;> decide
private lemma fig4_complete (x : Fig4) : x ∈ Fig4.elems := by cases x <;> decide
private lemma fig5_complete (x : Fig5) : x ∈ Fig5.elems := by cases x <;> decide

private def fig1DAnn : Fig1 → List Fig1
  | .zero => [.zero]
  | .a => [.a]
  | .b => [.b]
  | .c => [.c]
  | .d => [.g]
  | .e => [.e, .g]
  | .f => [.f, .g]
  | .g => [.g]
  | .one => [.one]

private lemma mem_elemDoubleAnn_fig1_iff (x u : Fig1) :
    u ∈ elemDoubleAnn x ↔ u ∈ fig1DAnn x := by
  rw [mem_elemDoubleAnn_iff_mem_elemDoubleAnnList fig1_complete]
  cases x <;> cases u <;> decide

/-- In `Fig1`, `elemAnn Fig1.e = {Fig1.b}` (not `{Fig1.c}`). -/
theorem elemAnn_e_fig1 : elemAnn (Fig1.e) = {Fig1.b} := by
  ext y
  rw [mem_elemAnn_iff_mem_elemAnnList fig1_complete, Set.mem_singleton_iff]
  cases y <;> decide

/-- In `Fig1`, `elemDoubleAnn Fig1.e = {Fig1.e, Fig1.g}`. -/
theorem elemDoubleAnn_e_fig1 : elemDoubleAnn (Fig1.e) = {Fig1.e, Fig1.g} := by
  ext y
  rw [mem_elemDoubleAnn_fig1_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases y <;> decide

/-- In `Fig1`, `(⊤ : Fig1) ∈ elemDoubleAnn Fig1.e ∨ elemDoubleAnn Fig1.g` (via `e ⊔ g = one`). -/
theorem top_mem_setSup_elemDoubleAnn_e_g_fig1 :
    (⊤ : Fig1) ∈ setSup (elemDoubleAnn Fig1.e) (elemDoubleAnn Fig1.g) := by
  refine ⟨.e, ?_, .g, ?_, by decide⟩
  · rw [mem_elemDoubleAnn_fig1_iff]; decide
  · rw [mem_elemDoubleAnn_fig1_iff]; decide

/-- `Fig1` is a Stonean bounded lattice. -/
instance instIsStoneanFig1 : IsStonean Fig1 :=
  isStonean_of_isStoneanBool fig1_complete mem_elemDoubleAnn_fig1_iff (by decide)

/-- `Fig1` does not satisfy `HasDensePolarEquiv`, witnessed by `(Fig1.a, Fig1.d)`. -/
theorem not_hasDensePolarEquiv_fig1 : ¬ HasDensePolarEquiv Fig1 := by
  intro h
  have hmem : (⊤ : Fig1) ∈ setSup (elemDoubleAnn Fig1.a) (elemDoubleAnn Fig1.d) :=
    ⟨.a, (mem_elemDoubleAnn_fig1_iff .a .a).mpr (by decide),
      .g, (mem_elemDoubleAnn_fig1_iff .d .g).mpr (by decide), by decide⟩
  have hd : Fig1.a ⊔ Fig1.d ∈ denseSet Fig1 := (h .a .d).mpr hmem
  rw [mem_denseSet_iff_denseBool fig1_complete] at hd
  exact absurd hd (by decide)

/-- `Fig1` is Stonean but not `D`-Stonean. -/
theorem not_isDStonean_fig1 : ¬ IsDStonean Fig1 :=
  fun h ↦ not_hasDensePolarEquiv_fig1 h.hasDensePolarEquiv

/-- `Fig2` is not Stonean, witnessed by `Fig2.b ∈ elemAnn Fig2.a`. -/
theorem not_isStonean_fig2 : ¬ IsStonean Fig2 := by
  intro h
  have hb : Fig2.b ∈ elemAnn Fig2.a :=
    (mem_elemAnn_iff_mem_elemAnnList fig2_complete .a .b).mpr (by decide)
  have htop := h.top_mem_setSup_of_mem_elemAnn .a .b hb
  rw [mem_setSup_iff] at htop
  obtain ⟨u, hu, v, hv, huv⟩ := htop
  rw [mem_elemDoubleAnn_iff_mem_elemDoubleAnnList fig2_complete] at hu hv
  revert hu hv huv
  cases u <;> cases v <;> decide

/-- `Fig2` does not satisfy `HasDensePolarEquiv`, witnessed by `(Fig2.a, Fig2.b)`. -/
theorem not_hasDensePolarEquiv_fig2 : ¬ HasDensePolarEquiv Fig2 := by
  intro h
  have hd : Fig2.a ⊔ Fig2.b ∈ denseSet Fig2 :=
    (mem_denseSet_iff_denseBool fig2_complete (.a ⊔ .b)).mpr (by decide)
  obtain ⟨u, hu, v, hv, huv⟩ := (h .a .b).mp hd
  rw [mem_elemDoubleAnn_iff_mem_elemDoubleAnnList fig2_complete] at hu hv
  revert hu hv huv
  cases u <;> cases v <;> decide

/-- `Fig3` is not Stonean, witnessed by `Fig3.c ∈ elemAnn Fig3.b`. -/
theorem not_isStonean_fig3 : ¬ IsStonean Fig3 := by
  intro h
  have hc : Fig3.c ∈ elemAnn Fig3.b :=
    (mem_elemAnn_iff_mem_elemAnnList fig3_complete .b .c).mpr (by decide)
  have htop := h.top_mem_setSup_of_mem_elemAnn .b .c hc
  rw [mem_setSup_iff] at htop
  obtain ⟨u, hu, v, hv, huv⟩ := htop
  rw [mem_elemDoubleAnn_iff_mem_elemDoubleAnnList fig3_complete] at hu hv
  revert hu hv huv
  cases u <;> cases v <;> decide

/-- `Fig3` does not satisfy `HasDensePolarEquiv`, witnessed by `(Fig3.b, Fig3.c)`. -/
theorem not_hasDensePolarEquiv_fig3 : ¬ HasDensePolarEquiv Fig3 := by
  intro h
  have hd : Fig3.b ⊔ Fig3.c ∈ denseSet Fig3 :=
    (mem_denseSet_iff_denseBool fig3_complete (.b ⊔ .c)).mpr (by decide)
  obtain ⟨u, hu, v, hv, huv⟩ := (h .b .c).mp hd
  rw [mem_elemDoubleAnn_iff_mem_elemDoubleAnnList fig3_complete] at hu hv
  revert hu hv huv
  cases u <;> cases v <;> decide

private def fig4DAnn : Fig4 → List Fig4
  | .zero => [.zero]
  | .a => [.d]
  | .b => [.b]
  | .c => [.g]
  | .d => [.d]
  | .e => [.h]
  | .f => [.j]
  | .g => [.g]
  | .h => [.h]
  | .i => [.one]
  | .j => [.j]
  | .one => [.one]

private lemma mem_elemDoubleAnn_fig4_iff (x u : Fig4) :
    u ∈ elemDoubleAnn x ↔ u ∈ fig4DAnn x := by
  rw [mem_elemDoubleAnn_iff_mem_elemDoubleAnnList fig4_complete]
  cases x <;> cases u <;> decide

/-- `Fig4` satisfies `HasDensePolarEquiv`. -/
theorem hasDensePolarEquiv_fig4 : HasDensePolarEquiv Fig4 :=
  hasDensePolarEquiv_of_bool fig4_complete mem_elemDoubleAnn_fig4_iff (by decide)

/-- `Fig4` is not Stonean, witnessed by `Fig4.d ∈ elemAnn Fig4.b`. -/
theorem not_isStonean_fig4 : ¬ IsStonean Fig4 := by
  intro h
  have hd : Fig4.d ∈ elemAnn Fig4.b :=
    (mem_elemAnn_iff_mem_elemAnnList fig4_complete .b .d).mpr (by decide)
  obtain ⟨u, hu, v, hv, huv⟩ := h.top_mem_setSup_of_mem_elemAnn .b .d hd
  rw [mem_elemDoubleAnn_fig4_iff] at hu hv
  revert hu hv huv
  cases u <;> cases v <;> decide

/-- `Fig4` is not `D`-Stonean. -/
theorem not_isDStonean_fig4 : ¬ IsDStonean Fig4 :=
  fun h ↦ not_isStonean_fig4 h.toIsStonean

private def fig5DAnn : Fig5 → List Fig5
  | .zero => [.zero]
  | .a => [.d]
  | .b => [.b]
  | .c => [.c]
  | .d => [.d]
  | .one => [.one]

private lemma mem_elemDoubleAnn_fig5_iff (x u : Fig5) :
    u ∈ elemDoubleAnn x ↔ u ∈ fig5DAnn x := by
  rw [mem_elemDoubleAnn_iff_mem_elemDoubleAnnList fig5_complete]
  cases x <;> cases u <;> decide

/-- `Fig5` satisfies `HasDensePolarEquiv`. -/
theorem hasDensePolarEquiv_fig5 : HasDensePolarEquiv Fig5 :=
  hasDensePolarEquiv_of_bool fig5_complete mem_elemDoubleAnn_fig5_iff (by decide)

/-- `Fig5` is a `D`-Stonean bounded lattice. -/
instance instIsDStoneanFig5 : IsDStonean Fig5 :=
  isDStonean_iff.mpr
    ⟨isStonean_of_isStoneanBool fig5_complete mem_elemDoubleAnn_fig5_iff (by decide),
      hasDensePolarEquiv_fig5⟩

/-- The two defining conditions `IsStonean` and `HasDensePolarEquiv` are mutually independent on
bounded lattices satisfying ACC. -/
theorem independence_isStonean_hasDensePolarEquiv :
    (∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (_ : WellFoundedGT L),
      IsStonean L ∧ ¬ HasDensePolarEquiv L) ∧
    (∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (_ : WellFoundedGT L),
      ¬ IsStonean L ∧ HasDensePolarEquiv L) :=
  ⟨⟨Fig1, inferInstance, inferInstance, inferInstance, instIsStoneanFig1,
      not_hasDensePolarEquiv_fig1⟩,
   ⟨Fig4, inferInstance, inferInstance, inferInstance, not_isStonean_fig4,
      hasDensePolarEquiv_fig4⟩⟩

/-- All four truth-value combinations of `(IsStonean, HasDensePolarEquiv)` are realized by finite
non-distributive bounded lattices (`Fig5`, `Fig1`, `Fig4`, and `Fig2`). -/
theorem four_combinations_isStonean_hasDensePolarEquiv :
    (∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (_ : WellFoundedGT L),
      IsStonean L ∧ HasDensePolarEquiv L) ∧
    (∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (_ : WellFoundedGT L),
      IsStonean L ∧ ¬ HasDensePolarEquiv L) ∧
    (∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (_ : WellFoundedGT L),
      ¬ IsStonean L ∧ HasDensePolarEquiv L) ∧
    (∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (_ : WellFoundedGT L),
      ¬ IsStonean L ∧ ¬ HasDensePolarEquiv L) :=
  ⟨⟨Fig5, inferInstance, inferInstance, inferInstance, inferInstance, hasDensePolarEquiv_fig5⟩,
   ⟨Fig1, inferInstance, inferInstance, inferInstance, instIsStoneanFig1,
      not_hasDensePolarEquiv_fig1⟩,
   ⟨Fig4, inferInstance, inferInstance, inferInstance, not_isStonean_fig4,
      hasDensePolarEquiv_fig4⟩,
   ⟨Fig2, inferInstance, inferInstance, inferInstance, not_isStonean_fig2,
      not_hasDensePolarEquiv_fig2⟩⟩

end ExamplesAndIndependence

/-! ### Filter Characterizations of D-Stonean Lattices -/

section FilterCharacterizations

variable {L : Type*} [Lattice L] [BoundedOrder L]

omit [BoundedOrder L] in
/-- For two filters `F` and `G` of a lattice `L`, their pointwise join `setSup F G` coincides
with their intersection `F ∩ G`. -/
lemma setSup_coe_pfilter_eq_inter (F G : Order.PFilter L) :
    setSup (F : Set L) (G : Set L) = (F : Set L) ∩ (G : Set L) := by
  ext a
  rw [mem_setSup_iff, Set.mem_inter_iff]
  refine ⟨?_, fun ⟨haF, haG⟩ ↦ ⟨a, haF, a, haG, sup_idem a⟩⟩
  rintro ⟨b, hb, c, hc, rfl⟩
  exact ⟨F.mem_of_le le_sup_left hb, G.mem_of_le le_sup_right hc⟩

private lemma principal_subset_polarBar_principal_iff [WellFoundedGT L] (x y : L) :
    (Order.PFilter.principal x : Set L) ⊆ polarBar (Order.PFilter.principal y : Set L) ↔
      x ∈ elemPolarBar y := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← polarBar_principal_eq_elemPolarBar]
    exact h (Order.PFilter.mem_principal.mpr le_rfl)
  · rw [← Set.singleton_subset_iff, ← polarBar_principal_eq_elemPolarBar y,
      subset_polarBar_iff, polarBar_singleton, ← polarBar_principal_eq_elemPolarBar x] at h
    exact subset_polarBar_iff.mp h

/-- Four-way equivalence on any bounded ACC lattice relating `HasDensePolarEquiv L` to filter
and element polars. -/
theorem tfae_hasDensePolarEquiv [WellFoundedGT L] :
    List.TFAE
      [ HasDensePolarEquiv L,
        ∀ F : Order.PFilter L, polarBar (F : Set L) = polarD (F : Set L),
        ∀ x : L, elemPolarBar x = elemPolarD x,
        ∀ F G : Order.PFilter L,
          (F : Set L) ∩ (G : Set L) ⊆ denseSet L ↔ (F : Set L) ⊆ polarBar (G : Set L) ] := by
  tfae_have 1 → 2 := by
    intro h F
    ext x
    rw [mem_polarBar_iff, mem_polarD_iff]
    refine forall₂_congr fun y _ ↦ (h x y).symm
  tfae_have 2 → 3 := by
    intro h x
    rw [← polarBar_principal_eq_elemPolarBar, ← polarD_principal_eq_elemPolarD, h]
  tfae_have 3 → 4 := by
    intro h F G
    rw [← setSup_coe_pfilter_eq_inter]
    calc
      setSup (F : Set L) (G : Set L) ⊆ denseSet L
          ↔ ∀ x ∈ F, ∀ y ∈ G, x ⊔ y ∈ denseSet L := by
            refine ⟨fun hsub x hx y hy ↦ hsub (sup_mem_setSup hx hy), ?_⟩
            rintro hall _ ⟨x, hx, y, hy, rfl⟩
            exact hall x hx y hy
      _ ↔ ∀ x ∈ F, ∀ y ∈ G, y ∈ elemPolarD x := by
            refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
            rw [mem_elemPolarD_iff, sup_comm]
      _ ↔ ∀ x ∈ F, ∀ y ∈ G, y ∈ elemPolarBar x := by
            refine forall₂_congr fun x _ ↦ ?_
            rw [h x]
      _ ↔ ∀ x ∈ F, ∀ y ∈ G, (⊤ : L) ∈ setSup (elemDoubleAnn x) (elemDoubleAnn y) := by
            refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
            rw [mem_elemPolarBar_iff, setSup_comm]
      _ ↔ (F : Set L) ⊆ polarBar (G : Set L) := by
            rw [Set.subset_def]
            refine forall₂_congr fun x _ ↦ ?_
            rw [mem_polarBar_iff]
            simp only [SetLike.mem_coe]
  tfae_have 4 → 1 := by
    intro h
    rw [hasDensePolarEquiv_iff]
    intro x y
    have hxy : x ⊔ y ∈ denseSet L ↔
        (Order.PFilter.principal (x ⊔ y) : Set L) ⊆ denseSet L := by
      refine ⟨fun hd z hz ↦ ?_, fun hsub ↦ hsub (Order.PFilter.mem_principal.mpr le_rfl)⟩
      rw [SetLike.mem_coe, Order.PFilter.mem_principal] at hz
      exact IsDenseElem.mono hz hd
    have hinter : (Order.PFilter.principal (x ⊔ y) : Set L) =
        (Order.PFilter.principal x : Set L) ∩ (Order.PFilter.principal y : Set L) := by
      ext z
      simp [Order.PFilter.mem_principal, sup_le_iff]
    rw [hxy, hinter, h (Order.PFilter.principal x) (Order.PFilter.principal y),
      principal_subset_polarBar_principal_iff, mem_elemPolarBar_iff]
  tfae_finish

lemma hasDensePolarEquiv_iff_forall_polarBar_pfilter_eq_polarD [WellFoundedGT L] :
    HasDensePolarEquiv L ↔ ∀ F : Order.PFilter L, polarBar (F : Set L) = polarD (F : Set L) :=
  (tfae_hasDensePolarEquiv (L := L)).out 1 2

lemma hasDensePolarEquiv_iff_forall_inter_subset_denseSet_iff_subset_polarBar [WellFoundedGT L] :
    HasDensePolarEquiv L ↔
      ∀ F G : Order.PFilter L,
        (F : Set L) ∩ (G : Set L) ⊆ denseSet L ↔ (F : Set L) ⊆ polarBar (G : Set L) :=
  (tfae_hasDensePolarEquiv (L := L)).out 1 4

/-- Characterization of `D`-Stonean lattices among Stonean ACC lattices via filter and element
polars. -/
theorem isDStonean_tfae_of_isStonean [WellFoundedGT L] [IsStonean L] :
    List.TFAE
      [ IsDStonean L,
        ∀ F : Order.PFilter L, polarBar (F : Set L) = polarD (F : Set L),
        ∀ x : L, elemPolarBar x = elemPolarD x,
        ∀ F G : Order.PFilter L,
          (F : Set L) ∩ (G : Set L) ⊆ denseSet L ↔ (F : Set L) ⊆ polarBar (G : Set L) ] := by
  have h0 : IsDStonean L ↔ HasDensePolarEquiv L := by
    rw [isDStonean_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨‹IsStonean L›, h⟩⟩
  have h1 :
      List.TFAE
        [ HasDensePolarEquiv L,
          ∀ F : Order.PFilter L, polarBar (F : Set L) = polarD (F : Set L),
          ∀ x : L, elemPolarBar x = elemPolarD x,
          ∀ F G : Order.PFilter L,
            (F : Set L) ∩ (G : Set L) ⊆ denseSet L ↔ (F : Set L) ⊆ polarBar (G : Set L) ] :=
    tfae_hasDensePolarEquiv
  tfae_have 1 ↔ 2 := h0.trans (h1.out 1 2)
  tfae_have 1 ↔ 3 := h0.trans (h1.out 1 3)
  tfae_have 1 ↔ 4 := h0.trans (h1.out 1 4)
  tfae_have 2 ↔ 3 := h1.out 2 3
  tfae_have 2 ↔ 4 := h1.out 2 4
  tfae_have 3 ↔ 4 := h1.out 3 4
  tfae_finish

lemma isDStonean_iff_forall_polarBar_pfilter_eq_polarD [WellFoundedGT L] [IsStonean L] :
    IsDStonean L ↔ ∀ F : Order.PFilter L, polarBar (F : Set L) = polarD (F : Set L) :=
  (isDStonean_tfae_of_isStonean (L := L)).out 1 2

lemma isDStonean_iff_forall_elemPolarBar_eq_elemPolarD [WellFoundedGT L] [IsStonean L] :
    IsDStonean L ↔ ∀ x : L, elemPolarBar x = elemPolarD x :=
  (isDStonean_tfae_of_isStonean (L := L)).out 1 3

lemma isDStonean_iff_forall_inter_subset_denseSet_iff_subset_polarBar
    [WellFoundedGT L] [IsStonean L] :
    IsDStonean L ↔
      ∀ F G : Order.PFilter L,
        (F : Set L) ∩ (G : Set L) ⊆ denseSet L ↔ (F : Set L) ⊆ polarBar (G : Set L) :=
  (isDStonean_tfae_of_isStonean (L := L)).out 1 4

/-- Explicit principal-filter characterization in `Fig5` illustrating the filter-polar
equivalence. -/
theorem fig5_inter_subset_denseSet_iff (x y : Fig5) :
    ((Order.PFilter.principal x : Set Fig5) ∩ (Order.PFilter.principal y : Set Fig5) ⊆
        denseSet Fig5) ↔
      (x = .one ∨ y = .one ∨
        ((x = .a ∨ x = .b ∨ x = .c ∨ x = .d) ∧ (y = .a ∨ y = .b ∨ y = .c ∨ y = .d) ∧
          x ≠ y ∧ ¬ (x = .a ∧ y = .d) ∧ ¬ (x = .d ∧ y = .a))) := by
  have hd : ∀ z : Fig5, z ∈ denseSet Fig5 ↔ z = .one := by
    intro z
    rw [mem_denseSet_iff_denseBool fig5_complete]
    cases z <;> decide
  have hsup : ((Order.PFilter.principal x : Set Fig5) ∩ (Order.PFilter.principal y : Set Fig5) ⊆
      denseSet Fig5) ↔ x ⊔ y = .one := by
    refine ⟨fun h ↦ (hd (x ⊔ y)).mp (h ⟨Order.PFilter.mem_principal.mpr le_sup_left,
      Order.PFilter.mem_principal.mpr le_sup_right⟩), fun h z ⟨hzx, hzy⟩ ↦ (hd z).mpr ?_⟩
    rw [SetLike.mem_coe, Order.PFilter.mem_principal] at hzx hzy
    exact top_unique (le_trans (le_of_eq h.symm) (sup_le hzx hzy))
  rw [hsup]
  cases x <;> cases y <;> decide

end FilterCharacterizations

/-! ### Coherent Filters -/

section CoherentFilters

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- The coherence operator `c(F) = {x ∈ L | \overline x ∧ F = L}` on filters of `L`. -/
def coherentOp (F : Order.PFilter L) : Set L :=
  {x : L | setInf (elemPolarBar x) (F : Set L) = Set.univ}

lemma coherentOp_def (F : Order.PFilter L) :
    coherentOp F = {x : L | setInf (elemPolarBar x) (F : Set L) = Set.univ} :=
  rfl

@[simp, grind =]
lemma mem_coherentOp_iff {F : Order.PFilter L} {x : L} :
    x ∈ coherentOp F ↔ setInf (elemPolarBar x) (F : Set L) = Set.univ :=
  Iff.rfl

/-- A filter `F` is coherent if `coherentOp F = (F : Set L)`. -/
def IsCoherentFilter (F : Order.PFilter L) : Prop :=
  coherentOp F = (F : Set L)

lemma isCoherentFilter_def (F : Order.PFilter L) :
    IsCoherentFilter F = (coherentOp F = (F : Set L)) :=
  rfl

@[simp, grind =]
lemma isCoherentFilter_iff {F : Order.PFilter L} :
    IsCoherentFilter F ↔ coherentOp F = (F : Set L) :=
  Iff.rfl

/-- Monotonicity of `coherentOp`: `F ≤ G` implies `coherentOp F ⊆ coherentOp G`. -/
lemma coherentOp_mono {F G : Order.PFilter L} (h : F ≤ G) :
    coherentOp F ⊆ coherentOp G := by
  intro x hx
  rw [mem_coherentOp_iff] at hx ⊢
  exact Set.Subset.antisymm (Set.subset_univ _)
    (hx ▸ setInf_subset_setInf Set.Subset.rfl h)

/-- Meet submultiplicativity of `coherentOp`: `c(F ⊓ G) ⊆ c(F) ∩ c(G)`. -/
lemma coherentOp_inf_subset (F G : Order.PFilter L) :
    coherentOp (F ⊓ G) ⊆ coherentOp F ∩ coherentOp G :=
  Set.subset_inter (coherentOp_mono inf_le_left) (coherentOp_mono inf_le_right)

lemma elemPolarBar_eq_univ_of_mem_denseSet [WellFoundedGT L] {a : L} (ha : a ∈ denseSet L) :
    elemPolarBar a = Set.univ := by
  ext x
  simp only [mem_elemPolarBar_iff, Set.mem_univ, iff_true]
  obtain ⟨u, hu⟩ := elemDoubleAnn_nonempty x
  exact ⟨u, hu, ⊤, mem_denseSet_iff_elemDoubleAnn_eq_top.mp ha ▸ rfl, sup_top_eq u⟩

lemma top_mem_coherentOp [WellFoundedGT L] (F : Order.PFilter L) :
    (⊤ : L) ∈ coherentOp F := by
  rw [mem_coherentOp_iff, elemPolarBar_top]
  refine Set.Subset.antisymm (Set.subset_univ _) fun z _ ↦ ?_
  exact ⟨z, trivial, ⊤, Order.PFilter.top_mem, inf_top_eq z⟩

/-- If `\overline x ∪ F = L` for every `x ∈ F`, then `F ⊆ c(F)`. -/
theorem subset_coherentOp_of_forall_union_eq_univ [WellFoundedGT L] (F : Order.PFilter L)
    (h : ∀ x ∈ F, elemPolarBar x ∪ (F : Set L) = Set.univ) :
    (F : Set L) ⊆ coherentOp F := by
  intro a ha
  rw [mem_coherentOp_iff, Set.eq_univ_iff_forall]
  intro b
  have h1a : (⊤ : L) ∈ elemPolarBar a := by
    have htop : a ∈ elemPolarBar (⊤ : L) := by rw [elemPolarBar_top]; trivial
    rw [mem_elemPolarBar_iff, setSup_comm] at htop
    exact mem_elemPolarBar_iff.mpr htop
  rcases Set.eq_univ_iff_forall.mp (h a ha) b with hb | hb
  · exact ⟨b, hb, ⊤, Order.PFilter.top_mem, inf_top_eq b⟩
  · exact ⟨⊤, h1a, b, hb, top_inf_eq b⟩

/-- Every filter contained in `denseSet L` satisfies `F ⊆ c(F)`. -/
theorem subset_coherentOp_of_subset_denseSet [WellFoundedGT L] {F : Order.PFilter L}
    (h : (F : Set L) ⊆ denseSet L) : (F : Set L) ⊆ coherentOp F :=
  subset_coherentOp_of_forall_union_eq_univ F fun x hx ↦ by
    rw [elemPolarBar_eq_univ_of_mem_denseSet (h hx), Set.univ_union]

private lemma mem_elemAnn_distrib_iff [IsDistribLattice L] {a m : L}
    (hm : m ∈ elemAnn a) (u : L) : u ⊓ a = ⊥ ↔ u ≤ m := by
  refine ⟨fun hua ↦ ?_, fun hum ↦ le_bot_iff.mp ((inf_le_inf_right a hum).trans_eq
    (inf_comm m a ▸ inf_eq_bot_of_mem_elemAnn hm))⟩
  have hmu : m ⊔ u ∈ annihilator ({a} : Set L) := by
    intro z hz
    rw [Set.mem_singleton_iff.mp hz, (@inf_sup_right L IsDistribLattice.toDistribLattice m u a),
      (inf_comm m a).trans (inf_eq_bot_of_mem_elemAnn hm), hua, bot_sup_eq]
  exact le_sup_right.trans (hm.2 hmu le_sup_left)

/-- In a bounded distributive lattice with ACC, `coherentOp F` is closed under binary meets. -/
theorem coherentOp_inf_closed_of_isDistribLattice [WellFoundedGT L] [IsDistribLattice L]
    (F : Order.PFilter L) {x y : L} (hx : x ∈ coherentOp F) (hy : y ∈ coherentOp F) :
    x ⊓ y ∈ coherentOp F := by
  classical
  let p : ComplPseudocomplementedLattice L :=
    { toLattice := ‹Lattice L›
      toOrderBot := BoundedOrder.toOrderBot
      compl a := (elemAnn_nonempty a).some
      inf_eq_bot_iff_le_compl a u := by
        rw [inf_comm]
        exact mem_elemAnn_distrib_iff (elemAnn_nonempty a).some_mem u }
  have hchar : ∀ a b : L, b ∈ elemPolarBar a ↔ p.compl (p.compl b) ⊔ p.compl (p.compl a) = ⊤ := by
    intro a b
    have hda : elemDoubleAnn a = {p.compl (p.compl a)} :=
      @elemDoubleAnn_eq_singleton_compl_compl L p a
    have hdb : elemDoubleAnn b = {p.compl (p.compl b)} :=
      @elemDoubleAnn_eq_singleton_compl_compl L p b
    rw [mem_elemPolarBar_iff, hda, hdb, setSup_singleton_singleton, Set.mem_singleton_iff, eq_comm]
  rw [mem_coherentOp_iff] at hx hy ⊢
  refine Set.Subset.antisymm (Set.subset_univ _) fun z _ ↦ ?_
  have hzx : z ∈ setInf (elemPolarBar x) (F : Set L) := hx ▸ Set.mem_univ z
  obtain ⟨u, hu, f, hf, rfl⟩ := hzx
  have huy : u ∈ setInf (elemPolarBar y) (F : Set L) := hy ▸ Set.mem_univ u
  obtain ⟨v, hv, g, hg, rfl⟩ := huy
  have huv : v ⊓ g ≤ v := inf_le_left
  have hucc : p.compl (p.compl (v ⊓ g)) ≤ p.compl (p.compl v) :=
    @ComplPseudocomplementedLattice.compl_compl_mono L p _ _ huv
  have hvx : p.compl (p.compl v) ⊔ p.compl (p.compl x) = ⊤ := by
    have hux : p.compl (p.compl (v ⊓ g)) ⊔ p.compl (p.compl x) = ⊤ := (hchar x (v ⊓ g)).mp hu
    exact top_unique (hux.symm.trans_le (sup_le_sup_right hucc _))
  have hvy : p.compl (p.compl v) ⊔ p.compl (p.compl y) = ⊤ := (hchar y v).mp hv
  have hvxy : v ∈ elemPolarBar (x ⊓ y) := by
    rw [hchar (x ⊓ y) v, @ComplPseudocomplementedLattice.compl_inf_compl_compl L p x y,
      @sup_inf_left L IsDistribLattice.toDistribLattice, hvx, hvy, top_inf_eq]
  exact ⟨v, hvxy, g ⊓ f, F.inf_mem hg hf, (inf_assoc v g f).symm⟩

/-- If `coherentOp F` is closed under binary meets, then `coherentOp F` is a filter of `L`. -/
lemma isPFilter_coherentOp_of_inf_mem [WellFoundedGT L] (F : Order.PFilter L)
    (hinf : ∀ x ∈ coherentOp F, ∀ y ∈ coherentOp F, x ⊓ y ∈ coherentOp F) :
    Order.IsPFilter (coherentOp F) := by
  refine Order.IsPFilter.of_def ⟨⊤, top_mem_coherentOp F⟩
    (fun a ha b hb ↦ ⟨a ⊓ b, hinf a ha b hb, inf_le_left, inf_le_right⟩)
    (fun {a b} hab ha ↦ ?_)
  rw [mem_coherentOp_iff] at ha ⊢
  refine Set.Subset.antisymm (Set.subset_univ _) (ha ▸ setInf_subset_setInf (fun x hx ↦ ?_)
    Set.Subset.rfl)
  rw [mem_elemPolarBar_iff] at hx ⊢
  obtain ⟨u, hu, v, hv, huv⟩ := hx
  obtain ⟨w, hw, hvw⟩ := elemDoubleAnn_setLeOne_elemDoubleAnn_of_le hab v hv
  exact ⟨u, hu, w, hw, top_unique (huv.symm.trans_le (sup_le_sup_left hvw u))⟩

/-- The filter formed by `coherentOp F` when `coherentOp F` is closed under binary meets. -/
def coherentOpFilter [WellFoundedGT L] (F : Order.PFilter L)
    (hinf : ∀ x ∈ coherentOp F, ∀ y ∈ coherentOp F, x ⊓ y ∈ coherentOp F) :
    Order.PFilter L :=
  (isPFilter_coherentOp_of_inf_mem F hinf).toPFilter

@[simp, norm_cast]
lemma coe_coherentOpFilter [WellFoundedGT L] (F : Order.PFilter L)
    (hinf : ∀ x ∈ coherentOp F, ∀ y ∈ coherentOp F, x ⊓ y ∈ coherentOp F) :
    (coherentOpFilter F hinf : Set L) = coherentOp F := by
  ext x; rfl

lemma mem_coherentOpFilter_iff [WellFoundedGT L] (F : Order.PFilter L)
    (hinf : ∀ x ∈ coherentOp F, ∀ y ∈ coherentOp F, x ⊓ y ∈ coherentOp F) {x : L} :
    x ∈ coherentOpFilter F hinf ↔ x ∈ coherentOp F := by
  rw [← SetLike.mem_coe, coe_coherentOpFilter]

/-- When `coherentOp F` is closed under binary meets, `coherentOpFilter F hinf` is a `D`-filter. -/
theorem isDFilter_coherentOpFilter [WellFoundedGT L] (F : Order.PFilter L)
    (hinf : ∀ x ∈ coherentOp F, ∀ y ∈ coherentOp F, x ⊓ y ∈ coherentOp F) :
    IsDFilter (coherentOpFilter F hinf) := by
  rw [isDFilter_iff, coe_coherentOpFilter]
  intro a ha
  rw [mem_coherentOp_iff, elemPolarBar_eq_univ_of_mem_denseSet ha]
  exact Set.Subset.antisymm (Set.subset_univ _) fun z _ ↦
    ⟨z, trivial, ⊤, Order.PFilter.top_mem, inf_top_eq z⟩

/-- Characterization of `\overline a ∧ \overline b ⊆ \overline{a ⊓ b}` via double
annihilators. -/
theorem setInf_elemPolarBar_subset_iff (a b : L) :
    setInf (elemPolarBar a) (elemPolarBar b) ⊆ elemPolarBar (a ⊓ b) ↔
      ∀ x y : L,
        (⊤ : L) ∈ setInf (setSup (elemDoubleAnn x) (elemDoubleAnn a))
          (setSup (elemDoubleAnn y) (elemDoubleAnn b)) →
        (⊤ : L) ∈ setSup (elemDoubleAnn (x ⊓ y)) (elemDoubleAnn (a ⊓ b)) := by
  refine ⟨fun h x y htop ↦ ?_, fun h z hz ↦ ?_⟩
  · obtain ⟨u, hu, v, hv, huv⟩ := htop
    have hu_top : u = ⊤ := top_unique (huv ▸ inf_le_left)
    have hv_top : v = ⊤ := top_unique (huv ▸ inf_le_right)
    have hx : x ∈ elemPolarBar a := mem_elemPolarBar_iff.mpr (hu_top ▸ hu)
    have hy : y ∈ elemPolarBar b := mem_elemPolarBar_iff.mpr (hv_top ▸ hv)
    exact mem_elemPolarBar_iff.mp (h (inf_mem_setInf hx hy))
  · obtain ⟨x, hx, y, hy, rfl⟩ := hz
    rw [mem_elemPolarBar_iff] at hx hy ⊢
    exact h x y ⟨⊤, hx, ⊤, hy, inf_idem ⊤⟩

/-- If `\overline x ∧ \overline y ⊆ \overline{x ⊓ y}` for all `x, y ∈ c(F)`, then `c(F)` is
closed under binary meets. -/
theorem inf_mem_coherentOp_of_forall_setInf_elemPolarBar_subset (F : Order.PFilter L)
    (h : ∀ x ∈ coherentOp F, ∀ y ∈ coherentOp F,
      setInf (elemPolarBar x) (elemPolarBar y) ⊆ elemPolarBar (x ⊓ y))
    {x y : L} (hx : x ∈ coherentOp F) (hy : y ∈ coherentOp F) :
    x ⊓ y ∈ coherentOp F := by
  rw [mem_coherentOp_iff] at hx hy ⊢
  refine Set.Subset.antisymm (Set.subset_univ _) fun z _ ↦ ?_
  have hzx : z ∈ setInf (elemPolarBar x) (F : Set L) := hx ▸ Set.mem_univ z
  have hzy : z ∈ setInf (elemPolarBar y) (F : Set L) := hy ▸ Set.mem_univ z
  obtain ⟨u, hu, f, hf, huf⟩ := hzx
  obtain ⟨v, hv, g, hg, hvg⟩ := hzy
  dsimp only at huf hvg
  refine ⟨u ⊓ v, h x hx y hy (inf_mem_setInf hu hv), f ⊓ g, F.inf_mem hf hg, ?_⟩
  dsimp only
  have hassoc : (u ⊓ v) ⊓ (f ⊓ g) = (u ⊓ f) ⊓ (v ⊓ g) := by ac_rfl
  rw [hassoc, huf, hvg, inf_idem]

lemma isPFilter_coherentOp_of_forall_setInf_elemPolarBar_subset [WellFoundedGT L]
    (F : Order.PFilter L)
    (h : ∀ x ∈ coherentOp F, ∀ y ∈ coherentOp F,
      setInf (elemPolarBar x) (elemPolarBar y) ⊆ elemPolarBar (x ⊓ y)) :
    Order.IsPFilter (coherentOp F) :=
  isPFilter_coherentOp_of_inf_mem F fun _ hx _ hy ↦
    inf_mem_coherentOp_of_forall_setInf_elemPolarBar_subset F h hx hy

/-- If `\overline x ∧ \overline y ⊆ \overline{x ⊓ y}` for all `x, y ∈ c(F)`, then `c(F)` forms
a `D`-filter of `L`. -/
theorem isDFilter_coherentOpFilter_of_forall_setInf_elemPolarBar_subset [WellFoundedGT L]
    (F : Order.PFilter L)
    (h : ∀ x ∈ coherentOp F, ∀ y ∈ coherentOp F,
      setInf (elemPolarBar x) (elemPolarBar y) ⊆ elemPolarBar (x ⊓ y)) :
    IsDFilter (coherentOpFilter F fun _ hx _ hy ↦
      inf_mem_coherentOp_of_forall_setInf_elemPolarBar_subset F h hx hy) :=
  isDFilter_coherentOpFilter F _

/-- In a `D`-Stonean lattice, every `D`-filter `F` satisfies `c(F) ⊆ F`. -/
theorem coherentOp_subset_of_isDStonean [IsDStonean L] {F : Order.PFilter L} (hF : IsDFilter F) :
    coherentOp F ⊆ (F : Set L) := by
  intro a ha
  rw [mem_coherentOp_iff] at ha
  have ha_mem : a ∈ setInf (elemPolarBar a) (F : Set L) := ha ▸ Set.mem_univ a
  obtain ⟨b, hb, c, hc, hbc⟩ := ha_mem
  have hbD : b ∈ elemPolarD a := by
    rwa [← hasDensePolarEquiv_iff_forall_elemPolarBar_eq_elemPolarD.mp
      IsDStonean.hasDensePolarEquiv a]
  rw [mem_elemPolarD_iff] at hbD
  have hba : b ⊔ a = b := sup_eq_left.mpr (hbc ▸ inf_le_left)
  have hbF : b ∈ F := hF (hba ▸ hbD)
  exact hbc ▸ F.inf_mem hbF hc

/-- In a `D`-Stonean ACC lattice, a `D`-filter `F` satisfying `\overline x ∪ F = L` for all
`x ∈ F` is coherent. -/
theorem isCoherentFilter_of_isDStonean [WellFoundedGT L] [IsDStonean L] {F : Order.PFilter L}
    (hF : IsDFilter F) (hunion : ∀ x ∈ F, elemPolarBar x ∪ (F : Set L) = Set.univ) :
    IsCoherentFilter F :=
  Set.Subset.antisymm (coherentOp_subset_of_isDStonean hF)
    (subset_coherentOp_of_forall_union_eq_univ F hunion)

end CoherentFilters

/-! ### Closed Filters, Complete Lattice Structure, and Finite Examples -/

section ClosedFilters

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- A filter `F` of `L` is closed if its underlying set satisfies `IsClosedSet (F : Set L)`. -/
def IsClosedFilter (F : Order.PFilter L) : Prop :=
  IsClosedSet (F : Set L)

lemma isClosedFilter_def (F : Order.PFilter L) :
    IsClosedFilter F = IsClosedSet (F : Set L) :=
  rfl

@[simp, grind =]
lemma isClosedFilter_iff {F : Order.PFilter L} :
    IsClosedFilter F ↔ polarBar (polarBar (F : Set L)) = (F : Set L) :=
  Iff.rfl

lemma subset_polarBar_polarBar_filter (F : Order.PFilter L) :
    (F : Set L) ⊆ polarBar (polarBar (F : Set L)) :=
  subset_polarBar_polarBar (F : Set L)

/-- Every polar `\overline A` contains `denseSet L`. -/
theorem denseSet_subset_polarBar [WellFoundedGT L] (A : Set L) :
    denseSet L ⊆ polarBar A :=
  subset_polarBar_iff.mp (polarBar_denseSet (L := L) ▸ Set.subset_univ A)

/-- `\overline A = L` if and only if `A ⊆ denseSet L`. -/
theorem polarBar_eq_univ_iff_subset_denseSet [WellFoundedGT L] {A : Set L} :
    polarBar A = Set.univ ↔ A ⊆ denseSet L := by
  rw [← Set.univ_subset_iff, subset_polarBar_iff, polarBar_univ]

/-- Every closed filter of a bounded ACC lattice is a `D`-filter. -/
theorem IsClosedFilter.isDFilter [WellFoundedGT L] {F : Order.PFilter L}
    (hF : IsClosedFilter F) : IsDFilter F := by
  rw [isDFilter_iff, ← isClosedFilter_iff.mp hF]
  exact denseSet_subset_polarBar (polarBar (F : Set L))

/-- Arbitrary meets (intersections) of closed filters are closed filters. -/
theorem isClosedFilter_sInf (S : Set (Order.PFilter L))
    (hS : ∀ F ∈ S, IsClosedFilter F) : IsClosedFilter (sInf S) := by
  rw [isClosedFilter_def]
  have hcoe : ((sInf S : Order.PFilter L) : Set L) = ⋂₀ ((SetLike.coe : Order.PFilter L → Set L) ''
      S) := by
    ext x
    simp only [SetLike.mem_coe, Order.PFilter.mem_sInf, Set.mem_sInter, Set.mem_image,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  rw [hcoe]
  refine isClosedSet_sInter ?_
  rintro _ ⟨F, hF, rfl⟩
  exact hS F hF

lemma isClosedFilter_top : IsClosedFilter (⊤ : Order.PFilter L) :=
  isClosedSet_univ

lemma isClosedFilter_inf {F G : Order.PFilter L} (hF : IsClosedFilter F)
    (hG : IsClosedFilter G) : IsClosedFilter (F ⊓ G) := by
  have hinf := isClosedFilter_sInf {F, G} (by rintro H (rfl | rfl) <;> assumption)
  rwa [sInf_pair] at hinf

/-- The smallest closed filter of `L` containing a given filter `F`. -/
def closedFilterHull (F : Order.PFilter L) : Order.PFilter L :=
  sInf {G : Order.PFilter L | IsClosedFilter G ∧ F ≤ G}

lemma isClosedFilter_closedFilterHull (F : Order.PFilter L) :
    IsClosedFilter (closedFilterHull F) :=
  isClosedFilter_sInf _ fun _ h ↦ h.1

lemma le_closedFilterHull (F : Order.PFilter L) : F ≤ closedFilterHull F :=
  le_sInf fun _ h ↦ h.2

lemma closedFilterHull_le_iff {F G : Order.PFilter L} (hG : IsClosedFilter G) :
    closedFilterHull F ≤ G ↔ F ≤ G :=
  ⟨fun h ↦ (le_closedFilterHull F).trans h, fun h ↦ sInf_le ⟨hG, h⟩⟩

/-- Closure operator `F ↦ closedFilterHull F` on `Order.PFilter L`. -/
def closedFilterClosureOperator : ClosureOperator (Order.PFilter L) :=
  ClosureOperator.ofPred closedFilterHull IsClosedFilter le_closedFilterHull
    isClosedFilter_closedFilterHull fun _ _ hxy hy ↦ (closedFilterHull_le_iff hy).mpr hxy

/-- The closed filters of `L` form a complete lattice with respect to inclusion. -/
instance instCompleteLatticeClosedFilter :
    CompleteLattice {F : Order.PFilter L // IsClosedFilter F} where
  sup F G := ⟨closedFilterHull (F.1 ⊔ G.1), isClosedFilter_closedFilterHull _⟩
  le_sup_left F G := le_sup_left.trans (le_closedFilterHull (F.1 ⊔ G.1))
  le_sup_right F G := le_sup_right.trans (le_closedFilterHull (F.1 ⊔ G.1))
  sup_le F G H hFH hGH := (closedFilterHull_le_iff H.2).mpr
    (sup_le (a := F.1) (b := G.1) (c := H.1) hFH hGH)
  inf F G := ⟨F.1 ⊓ G.1, isClosedFilter_inf F.2 G.2⟩
  inf_le_left F G := inf_le_left (a := F.1) (b := G.1)
  inf_le_right F G := inf_le_right (a := F.1) (b := G.1)
  le_inf F G H hFG hFH := _root_.le_inf (a := G.1) (b := H.1) (c := F.1) hFG hFH
  top := ⟨⊤, isClosedFilter_top⟩
  le_top F := le_top (a := F.1)
  bot := ⟨closedFilterHull ⊥, isClosedFilter_closedFilterHull _⟩
  bot_le F := (closedFilterHull_le_iff F.2).mpr bot_le
  sSup S := ⟨closedFilterHull (sSup (Subtype.val '' S)), isClosedFilter_closedFilterHull _⟩
  isLUB_sSup S := ⟨fun F hF ↦ (le_sSup (Set.mem_image_of_mem Subtype.val hF)).trans
      (le_closedFilterHull _),
    fun F hF ↦ (closedFilterHull_le_iff F.2).mpr (sSup_le <| by
      rintro _ ⟨G, hG, rfl⟩; exact hF hG)⟩
  sInf S := ⟨sInf (Subtype.val '' S), isClosedFilter_sInf _ <| by
    rintro _ ⟨F, _, rfl⟩; exact F.2⟩
  isGLB_sInf S := ⟨fun F hF ↦ sInf_le (Set.mem_image_of_mem Subtype.val hF), fun F hF ↦ by
    change F.1 ≤ sInf (Subtype.val '' S)
    refine le_sInf ?_
    rintro _ ⟨G, hG, rfl⟩
    exact hF hG⟩

/-- In a bounded ACC lattice, `denseFilter L` is a closed filter. -/
lemma isClosedFilter_denseFilter [WellFoundedGT L] : IsClosedFilter (denseFilter L) := by
  rw [isClosedFilter_def, coe_denseFilter]
  exact isClosedSet_denseSet

lemma closedFilterHull_bot [WellFoundedGT L] :
    closedFilterHull (⊥ : Order.PFilter L) = denseFilter L :=
  le_antisymm ((closedFilterHull_le_iff isClosedFilter_denseFilter).mpr bot_le)
    (isDFilter_iff_denseFilter_le.mp (isClosedFilter_closedFilterHull _).isDFilter)

/-- The bottom element of the complete lattice of closed filters is `denseFilter L`. -/
lemma bot_closedFilter_eq_denseFilter [WellFoundedGT L] :
    ((⊥ : {F : Order.PFilter L // IsClosedFilter F}).1 : Order.PFilter L) = denseFilter L :=
  closedFilterHull_bot

end ClosedFilters

section CoherentAndClosedExamples

private def fig2DAnn : Fig2 → List Fig2
  | .zero => [.zero]
  | .a => [.a]
  | .b => [.b]
  | .c => [.c]
  | .d => [.d]
  | .e => [.one]
  | .f => [.one]
  | .g => [.one]
  | .one => [.one]

private lemma mem_elemDoubleAnn_fig2_iff (x u : Fig2) :
    u ∈ elemDoubleAnn x ↔ u ∈ fig2DAnn x := by
  rw [mem_elemDoubleAnn_iff_mem_elemDoubleAnnList fig2_complete]
  cases x <;> cases u <;> decide

private def fig3DAnn : Fig3 → List Fig3
  | .zero => [.zero]
  | .a => [.e]
  | .b => [.b]
  | .c => [.c]
  | .d => [.g]
  | .e => [.e]
  | .f => [.one]
  | .g => [.g]
  | .one => [.one]

private lemma mem_elemDoubleAnn_fig3_iff (x u : Fig3) :
    u ∈ elemDoubleAnn x ↔ u ∈ fig3DAnn x := by
  rw [mem_elemDoubleAnn_iff_mem_elemDoubleAnnList fig3_complete]
  cases x <;> cases u <;> decide

private lemma mem_coherentOp_principal_iff_all {L : Type*} [Lattice L] [BoundedOrder L]
    [DecidableEq L] [DecidableLE L] {elems : List L} (hcomp : ∀ x : L, x ∈ elems)
    {dAnn : L → List L} (hd : ∀ x u : L, u ∈ elemDoubleAnn x ↔ u ∈ dAnn x) (p x : L) :
    x ∈ coherentOp (Order.PFilter.principal p) ↔
      elems.all (fun z ↦ (elemPolarBarList elems dAnn x).any fun u ↦
        (elems.filter fun f ↦ decide (p ≤ f)).any fun f ↦ decide (u ⊓ f = z)) = true := by
  rw [mem_coherentOp_iff, Set.eq_univ_iff_forall, List.all_eq_true]
  refine ⟨fun h z _ ↦ ?_, fun h z ↦ ?_⟩
  · obtain ⟨u, hu, f, hf, huf⟩ := (mem_setInf_iff).mp (h z)
    rw [mem_elemPolarBar_iff_mem_elemPolarBarList hcomp hd] at hu
    rw [SetLike.mem_coe, Order.PFilter.mem_principal] at hf
    exact List.any_eq_true.mpr ⟨u, hu, List.any_eq_true.mpr
      ⟨f, List.mem_filter.mpr ⟨hcomp f, decide_eq_true_eq.mpr hf⟩, decide_eq_true_eq.mpr huf⟩⟩
  · obtain ⟨u, hu, hf⟩ := List.any_eq_true.mp (h z (hcomp z))
    obtain ⟨f, hf, huf⟩ := List.any_eq_true.mp hf
    rw [List.mem_filter, decide_eq_true_eq] at hf
    exact (mem_setInf_iff).mpr ⟨u, (mem_elemPolarBar_iff_mem_elemPolarBarList hcomp hd x u).mpr hu,
      f, Order.PFilter.mem_principal.mpr hf.2, decide_eq_true_eq.mp huf⟩

/-- In `Fig2`, the principal filter `F_e` is coherent. -/
theorem isCoherentFilter_principal_e_fig2 :
    IsCoherentFilter (Order.PFilter.principal (Fig2.e)) := by
  rw [isCoherentFilter_iff]
  ext x
  rw [mem_coherentOp_principal_iff_all fig2_complete mem_elemDoubleAnn_fig2_iff, SetLike.mem_coe,
    Order.PFilter.mem_principal]
  cases x <;> decide

/-- In `Fig2`, `c(F_a) = F_e ⊆ F_a`, so `F_a` is not coherent despite satisfying `c(F_a) ⊆ F_a`. -/
theorem coherentOp_principal_a_subset_fig2 :
    coherentOp (Order.PFilter.principal (Fig2.a)) ⊆
      (Order.PFilter.principal (Fig2.a) : Set Fig2) := by
  intro x hx
  rw [mem_coherentOp_principal_iff_all fig2_complete mem_elemDoubleAnn_fig2_iff] at hx
  rw [SetLike.mem_coe, Order.PFilter.mem_principal]
  revert hx
  cases x <;> decide

/-- In `Fig2`, the principal filter `F_a` is not coherent. -/
theorem not_isCoherentFilter_principal_a_fig2 :
    ¬ IsCoherentFilter (Order.PFilter.principal (Fig2.a)) := by
  intro h
  have ha : Fig2.a ∈ coherentOp (Order.PFilter.principal (Fig2.a)) := by
    rw [isCoherentFilter_iff.mp h, SetLike.mem_coe, Order.PFilter.mem_principal]
  rw [mem_coherentOp_principal_iff_all fig2_complete mem_elemDoubleAnn_fig2_iff] at ha
  exact absurd ha (by decide)

/-- In `Fig3`, the principal filter `F_a` is coherent. -/
theorem isCoherentFilter_principal_a_fig3 :
    IsCoherentFilter (Order.PFilter.principal (Fig3.a)) := by
  rw [isCoherentFilter_iff]
  ext x
  rw [mem_coherentOp_principal_iff_all fig3_complete mem_elemDoubleAnn_fig3_iff, SetLike.mem_coe,
    Order.PFilter.mem_principal]
  cases x <;> decide

/-- In `Fig3`, the principal filter `F_b` is not coherent. -/
theorem not_isCoherentFilter_principal_b_fig3 :
    ¬ IsCoherentFilter (Order.PFilter.principal (Fig3.b)) := by
  intro h
  have hb : Fig3.b ∈ coherentOp (Order.PFilter.principal (Fig3.b)) := by
    rw [isCoherentFilter_iff.mp h, SetLike.mem_coe, Order.PFilter.mem_principal]
  rw [mem_coherentOp_principal_iff_all fig3_complete mem_elemDoubleAnn_fig3_iff] at hb
  exact absurd hb (by decide)

/-- Every proper filter `F` of `Fig2` satisfies `\overline x ∧ \overline y ⊆ \overline{x ⊓ y}`
for all `x, y ∈ c(F)`. -/
theorem fig2_proper_pfilter_elemPolarBar_inf_subset (F : Order.PFilter Fig2) (hF : F.IsProper) :
    ∀ x ∈ coherentOp F, ∀ y ∈ coherentOp F,
      setInf (elemPolarBar x) (elemPolarBar y) ⊆ elemPolarBar (x ⊓ y) := by
  have hzero : Fig2.zero ∉ F := by
    rw [Order.PFilter.isProper_iff_bot_notMem] at hF
    exact hF
  have hFe : ∀ x ∈ coherentOp F, Fig2.e ≤ x := by
    intro x hx
    obtain ⟨f₀, hf₀⟩ := isPrincipal_of_finite F
    have hne : f₀ ≠ .zero := by
      intro hz
      apply hzero
      rw [hf₀, hz, Order.PFilter.mem_principal]
    have hx' : x ∈ coherentOp (Order.PFilter.principal f₀) := hf₀ ▸ hx
    rw [mem_coherentOp_principal_iff_all fig2_complete mem_elemDoubleAnn_fig2_iff] at hx'
    revert hne hx'
    cases f₀ <;> cases x <;> decide
  intro x hx y hy z hz
  have hxe := hFe x hx
  have hye := hFe y hy
  have hxye : Fig2.e ≤ x ⊓ y := le_inf hxe hye
  have he : x ⊓ y = .e ∨ x ⊓ y = .f ∨ x ⊓ y = .g ∨ x ⊓ y = .one := by
    revert hxye
    cases x ⊓ y <;> decide
  rw [mem_elemPolarBar_iff_mem_elemPolarBarList fig2_complete mem_elemDoubleAnn_fig2_iff]
  rcases he with h | h | h | h <;> rw [h] <;> cases z <;> decide

/-- In `Fig5`, the principal filter `F_a` is both closed and coherent. -/
theorem isClosedFilter_principal_a_fig5 :
    IsClosedFilter (Order.PFilter.principal (Fig5.a)) := by
  rw [isClosedFilter_iff]
  have h1 : polarBar (Order.PFilter.principal (Fig5.a) : Set Fig5) =
      {y : Fig5 | y ∈ ([.b, .c, .one] : List Fig5)} := by
    rw [polarBar_principal_eq_elemPolarBar]
    ext y
    rw [mem_elemPolarBar_iff_mem_elemPolarBarList fig5_complete mem_elemDoubleAnn_fig5_iff]
    cases y <;> decide
  rw [h1]
  ext z
  rw [mem_polarBar_iff_mem_polarBarList fig5_complete mem_elemDoubleAnn_fig5_iff, SetLike.mem_coe,
    Order.PFilter.mem_principal]
  cases z <;> decide

/-- In `Fig5`, the principal filter `F_a` is coherent. -/
theorem isCoherentFilter_principal_a_fig5 :
    IsCoherentFilter (Order.PFilter.principal (Fig5.a)) := by
  rw [isCoherentFilter_iff]
  ext x
  rw [mem_coherentOp_principal_iff_all fig5_complete mem_elemDoubleAnn_fig5_iff, SetLike.mem_coe,
    Order.PFilter.mem_principal]
  cases x <;> decide

/-- In `Fig2`, the principal filter `F_e` is closed. -/
theorem isClosedFilter_principal_e_fig2 :
    IsClosedFilter (Order.PFilter.principal (Fig2.e)) := by
  rw [isClosedFilter_iff]
  have h1 : polarBar (Order.PFilter.principal (Fig2.e) : Set Fig2) =
      {y : Fig2 | y ∈ Fig2.elems} := by
    rw [polarBar_principal_eq_elemPolarBar]
    ext y
    rw [mem_elemPolarBar_iff_mem_elemPolarBarList fig2_complete mem_elemDoubleAnn_fig2_iff]
    cases y <;> decide
  rw [h1]
  ext z
  rw [mem_polarBar_iff_mem_polarBarList fig2_complete mem_elemDoubleAnn_fig2_iff, SetLike.mem_coe,
    Order.PFilter.mem_principal]
  cases z <;> decide

/-- In `Fig2`, the principal filter `F_f` is not closed. -/
theorem not_isClosedFilter_principal_f_fig2 :
    ¬ IsClosedFilter (Order.PFilter.principal (Fig2.f)) := by
  intro h
  rw [isClosedFilter_iff] at h
  have h1 : polarBar (Order.PFilter.principal (Fig2.f) : Set Fig2) =
      {y : Fig2 | y ∈ Fig2.elems} := by
    rw [polarBar_principal_eq_elemPolarBar]
    ext y
    rw [mem_elemPolarBar_iff_mem_elemPolarBarList fig2_complete mem_elemDoubleAnn_fig2_iff]
    cases y <;> decide
  rw [h1] at h
  have he : Fig2.e ∈ polarBar {y : Fig2 | y ∈ Fig2.elems} := by
    rw [mem_polarBar_iff_mem_polarBarList fig2_complete mem_elemDoubleAnn_fig2_iff]
    decide
  rw [h, SetLike.mem_coe, Order.PFilter.mem_principal] at he
  exact absurd he (by decide)

/-- In `Fig2`, the principal filter `F_f` is not coherent. -/
theorem not_isCoherentFilter_principal_f_fig2 :
    ¬ IsCoherentFilter (Order.PFilter.principal (Fig2.f)) := by
  intro h
  have he : Fig2.e ∈ coherentOp (Order.PFilter.principal (Fig2.f)) := by
    rw [mem_coherentOp_principal_iff_all fig2_complete mem_elemDoubleAnn_fig2_iff]
    decide
  rw [isCoherentFilter_iff.mp h, SetLike.mem_coe, Order.PFilter.mem_principal] at he
  exact absurd he (by decide)

end CoherentAndClosedExamples

end Papers.arxiv_2306_09958
