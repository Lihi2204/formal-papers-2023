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
public import Papers.arxiv_2306_09958.ExampleTables
public import Papers.arxiv_2306_09958.LatticeExamples
public import Papers.arxiv_2306_09958.StoneanAndCoherent

/-!
# Maximal, Prime, and Median Filters in Bounded Lattices

This module completes the formalization of Example 4.2 and formalizes all of Section 5 of Ivan
Chajda, Miroslav Kolařík, and Helmut Länger, "Special filters in bounded lattices"
(`arXiv:2306.09958`, `main.tex`), proved in Lean with standard
axioms.

## Main declarations

- `coherentOp_principal_fig2`, `isCoherentFilter_fig2_iff`, `isCoherentFilter_principal_f_fig3`,
  `mem_principal_b_and_notMem_coherentOp_fig3`: complete coherence table and coherent-filter
  classification on `Fig2` and remaining coherence verification on `Fig3` from Example 4.2.
- `IsMaximalFilter`, `IsPrimeFilter`, `isMaximalFilter_iff_dual_isMaximal`,
  `isMaximalFilter_iff_isCoatom`, `isPrime_iff_isProper_and_isPrimeFilter`,
  `IsMaximalFilter.isPrime`, `isMaximalFilter_principal_a_fig5`,
  `not_isPrimeFilter_principal_a_fig5`: maximal and prime filters, bridges to
  `Order.Ideal.IsMaximal` and `Order.PFilter.IsPrime`, Szász's theorem on distributive lattices,
  and the non-distributive `Fig5` counterexample.
- `isMaximalFilter_iff_forall_notMem_elemAnn_inter_nonempty`, `IsMaximalFilter.isDFilter`,
  `isPrimeFilter_of_isMaximalFilter`, `isPrime_of_isMaximalFilter`,
  `fig6_principal_a_th3_cond`, `isPrimeFilter_principal_a_fig6`: maximal-filter annihilator
  characterization, `D`-filter consequence, sufficient primality criterion, and the `Fig6`
  non-distributive example.
- `IsMedianFilter`, `isMedianFilter_principal_a_fig3`, `isClosedFilter_principal_a_fig3`,
  `isPrimeFilter_principal_a_fig4`, `isMedianFilter_principal_a_fig4`,
  `isClosedFilter_principal_a_fig4`, `isCoherentFilter_principal_a_fig4`: median filters and
  concrete classifications on `Fig3` and `Fig4`.
- `elemPolarBar_subset_of_isPrimeFilter_of_isDFilter`,
  `polarBar_elemPolarBar_subset_of_isMedianFilter_of_isPrimeFilter`,
  `not_thm_5_5_ii_without_prime`, `thm_5_5_ii_witness_fig4`,
  `not_elemAnn_subset_of_mem`, `mem_iff_not_elemAnn_subset_of_isDStonean`: properties of prime and
  median filters, `Fig3` counterexample to the unguarded second statement and repaired prime
  version witnessed on `Fig4`, and `D`-Stonean element membership criterion.
- `isMedianFilter_of_isCoherentFilter`, `isMedianFilter_of_not_polarBar_subset`,
  `isMedianFilter_of_eq_polarBar_compl`: sufficient criteria for a maximal filter to be median.
- `mem_of_elemPolarBar_eq_of_isDStonean`, `exists_notMem_sup_mem_denseSet_of_sup_mem`,
  `instIsDStoneanFig6`, `isDStonean_prod`, `isDStonean_fig5_prod_bool`,
  `isMedianFilter_principal_fig5_prod_bool`: properties of median prime filters in `D`-Stonean
  lattices and joint non-vacuity witnesses on `Fig6` and non-distributive non-pseudocomplemented
  `Fig5 × Bool`.

## Source correspondence

From `main.tex` (`arXiv:2306.09958`):

- Example 4.2 (lines 658–668): `coherentOp_principal_fig2`, `isCoherentFilter_fig2_iff`,
  `isCoherentFilter_principal_f_fig3`, `mem_principal_b_and_notMem_coherentOp_fig3`.
- Section 5 opening (lines 769–776): `IsMaximalFilter`, `IsPrimeFilter`,
  `isMaximalFilter_iff_dual_isMaximal`, `isMaximalFilter_iff_isCoatom`,
  `isPrimeFilter_of_isPrime`, `isPrime_iff_isProper_and_isPrimeFilter`,
  `IsMaximalFilter.isPrime`, `IsMaximalFilter.isPrimeFilter`,
  `isMaximalFilter_principal_a_fig5`, `not_isPrimeFilter_principal_a_fig5`,
  `not_isPrime_principal_a_fig5`.
- Theorem 5.1 (`\label{th3}`, lines 777–793):
  - (i): `isMaximalFilter_iff_forall_notMem_elemAnn_inter_nonempty`,
  - (ii): `IsMaximalFilter.isDFilter`,
  - (iii): `isPrimeFilter_of_isMaximalFilter`, `isPrime_of_isMaximalFilter`.
- Remark and Example 5.2 (`Fig6`, lines 795–830): `sup_inf_eq_bot_of_isDistribLattice`,
  `isMaximalFilter_principal_a_fig6`, `fig6_principal_a_th3_cond`,
  `isPrimeFilter_principal_a_fig6`, `isPrime_principal_a_fig6`.
- Definition 5.3 (lines 834–836): `IsMedianFilter`,
  `isMedianFilter_iff_forall_exists_notMem_mem_elemPolarBar`.
- Example 5.4 (lines 838–855): `isMedianFilter_principal_a_fig3`,
  `isClosedFilter_principal_a_fig3`, `polarBar_principal_a_fig3`,
  `isPrimeFilter_principal_a_fig4`, `isPrime_principal_a_fig4`, `isMedianFilter_principal_a_fig4`,
  `isClosedFilter_principal_a_fig4`, `isCoherentFilter_principal_a_fig4`,
  `polarBar_principal_a_fig4` (the full closed-filter table for `Fig1`–`Fig5` is in
  `ExampleTables`).
- Theorem 5.5 (lines 859–877):
  - (i): `elemPolarBar_subset_of_isPrimeFilter_of_isDFilter` (generalized to not require
    `F.IsProper`, with `elemPolarBar_subset_of_isPrime_of_isDFilter` assuming `F.IsPrime`),
  - (ii) (repaired with `IsPrimeFilter F` + counterexample without primality + `Fig4` witness):
    `polarBar_elemPolarBar_subset_of_isMedianFilter_of_isPrimeFilter`,
    `not_thm_5_5_ii_without_prime`, `thm_5_5_ii_witness_fig4`,
  - (iii): `not_elemAnn_subset_of_mem`,
  - (iv): `mem_iff_not_elemAnn_subset_of_isDStonean`.
- Theorem 5.6 (lines 881–897, generalized by omitting the unused ACC hypothesis
  `[WellFoundedGT L]`):
  - (i): `isMedianFilter_of_isCoherentFilter`,
  - (ii): `isMedianFilter_of_not_polarBar_subset`,
  - (iii): `isMedianFilter_of_eq_polarBar_compl`.
- Proposition 5.7 (lines 901–915, generalized by omitting the unused ACC hypothesis):
  - (i): `mem_of_elemPolarBar_eq_of_isDStonean`,
  - (ii): `exists_notMem_sup_mem_denseSet_of_sup_mem`, `exists_notMem_or_dense_of_sup_mem`,
  - Joint non-vacuity witnesses: `instIsDStoneanFig6`, `isMedianFilter_principal_a_fig6`,
    `isDFilter_principal_a_fig6`, and `Fig5 × Bool` (`isDStonean_fig5_prod_bool`,
    `not_isDistribLattice_fig5_prod_bool`, `not_hasPseudocomplements_fig5_prod_bool`,
    `isMedianFilter_principal_fig5_prod_bool`, `isPrimeFilter_principal_fig5_prod_bool`,
    `isDFilter_principal_fig5_prod_bool`).

## Formalization Notes

In Theorem 5.5(ii) (`main.tex` lines 863, 873 of `arXiv:2306.09958`), the statement assumes only
that `F` is a median `D`-filter, omitting primality, whereas the proof applies Theorem 5.5(i)
which requires `F` to be prime. Without assuming `F` is prime, item (ii) fails on `Fig3`:
`(x^{00} ∨ y^{00}) ≤_1 (x ⊔ y)^{00}` holds for all `x, y : Fig3`
(`fig3_setLeOne_setSup_elemDoubleAnn`), `F_b` is a proper median `D`-filter containing `b`
(`isMedianFilter_principal_b_fig3`, `isDFilter_principal_b_fig3`), yet
`c ∈ \overline{\overline{b}}` and `c ∉ F_b` (`not_polarBar_elemPolarBar_subset_principal_b_fig3`,
`not_thm_5_5_ii_without_prime`). Adding `IsPrimeFilter F` repairs item (ii)
(`polarBar_elemPolarBar_subset_of_isMedianFilter_of_isPrimeFilter`), with all hypotheses jointly
satisfied by `F_a` on `Fig4` (`thm_5_5_ii_witness_fig4`).
-/

@[expose] public section

namespace Papers.arxiv_2306_09958

open PaperLib

/-! ### Private Finite Verification Helpers -/

section PrivateHelpers

private lemma fig2_complete (x : Fig2) : x ∈ Fig2.elems := by cases x <;> decide
private lemma fig3_complete (x : Fig3) : x ∈ Fig3.elems := by cases x <;> decide
private lemma fig4_complete (x : Fig4) : x ∈ Fig4.elems := by cases x <;> decide
private lemma fig5_complete (x : Fig5) : x ∈ Fig5.elems := by cases x <;> decide
private lemma fig6_complete (x : Fig6) : x ∈ Fig6.elems := by cases x <;> decide

private def fig2PolarList : Fig2 → List Fig2
  | .zero | .a | .b | .c | .d => [.e, .f, .g, .one]
  | .e | .f | .g | .one => [.zero, .a, .b, .c, .d, .e, .f, .g, .one]

private lemma mem_elemPolarBar_fig2_iff (x y : Fig2) :
    y ∈ elemPolarBar x ↔ y ∈ fig2PolarList x := by
  rw [elemPolarBar_fig2 x]
  cases x <;> simp only [SetLike.mem_coe, Order.PFilter.mem_principal, Set.mem_univ, fig2PolarList]
  all_goals cases y <;> decide

private def fig3PolarList : Fig3 → List Fig3
  | .zero => [.f, .one]
  | .a | .e => [.b, .c, .d, .f, .g, .one]
  | .b | .c => [.a, .d, .e, .f, .g, .one]
  | .d | .g => [.a, .b, .c, .e, .f, .one]
  | .f | .one => [.zero, .a, .b, .c, .d, .e, .f, .g, .one]

private lemma mem_elemPolarBar_fig3_iff (x y : Fig3) :
    y ∈ elemPolarBar x ↔ y ∈ fig3PolarList x := by
  rw [elemPolarBar_fig3 x]
  cases x <;>
    simp only [SetLike.mem_coe, Order.PFilter.mem_principal, Set.mem_univ,
      Set.mem_insert_iff, Set.mem_singleton_iff, fig3PolarList]
  all_goals cases y <;> decide

private def fig4PolarList : Fig4 → List Fig4
  | .zero | .b => [.i, .one]
  | .a | .d | .e | .h => [.c, .f, .g, .i, .j, .one]
  | .c | .f | .g | .j => [.a, .d, .e, .h, .i, .one]
  | .i | .one => [.zero, .a, .b, .c, .d, .e, .f, .g, .h, .i, .j, .one]

private lemma mem_elemPolarBar_fig4_iff (x y : Fig4) :
    y ∈ elemPolarBar x ↔ y ∈ fig4PolarList x := by
  rw [elemPolarBar_fig4 x]
  cases x <;> simp only [SetLike.mem_coe, Order.PFilter.mem_principal, Set.mem_univ, fig4PolarList]
  all_goals cases y <;> decide

private def fig3DAnnList : Fig3 → List Fig3
  | .zero => [.zero] | .a | .e => [.e] | .b => [.b]
  | .c => [.c] | .d | .g => [.g] | .f | .one => [.one]

private def fig4DAnnList : Fig4 → List Fig4
  | .zero => [.zero] | .a | .d => [.d] | .b => [.b]
  | .c | .g => [.g] | .e | .h => [.h] | .f | .j => [.j] | .i | .one => [.one]

private lemma mem_coherentOp_principal_iff_lists {L : Type*} [Lattice L] [BoundedOrder L]
    [DecidableEq L] [DecidableLE L] (elems : List L) (hc : ∀ z : L, z ∈ elems)
    (polarFn : L → List L) (hPolar : ∀ x y : L, y ∈ elemPolarBar x ↔ y ∈ polarFn x) (p x : L) :
    x ∈ coherentOp (Order.PFilter.principal p) ↔
      elems.all (fun z ↦ (polarFn x).any fun u ↦
        (elems.filter fun f ↦ decide (p ≤ f)).any fun f ↦ decide (u ⊓ f = z)) = true := by
  rw [mem_coherentOp_iff, Set.eq_univ_iff_forall, List.all_eq_true]
  refine ⟨fun h z _ ↦ ?_, fun h z ↦ ?_⟩
  · obtain ⟨u, hu, f, hf, huf⟩ := mem_setInf_iff.mp (h z)
    rw [hPolar x u] at hu
    rw [SetLike.mem_coe, Order.PFilter.mem_principal] at hf
    exact List.any_eq_true.mpr ⟨u, hu, List.any_eq_true.mpr
      ⟨f, List.mem_filter.mpr ⟨hc f, decide_eq_true_eq.mpr hf⟩, decide_eq_true_eq.mpr huf⟩⟩
  · obtain ⟨u, hu, hf⟩ := List.any_eq_true.mp (h z (hc z))
    obtain ⟨f, hf, huf⟩ := List.any_eq_true.mp hf
    rw [List.mem_filter, decide_eq_true_eq] at hf
    exact mem_setInf_iff.mpr ⟨u, (hPolar x u).mpr hu, f,
      Order.PFilter.mem_principal.mpr hf.2, decide_eq_true_eq.mp huf⟩

private lemma mem_polarBar_iff_lists {L : Type*} [Lattice L] [BoundedOrder L]
    [DecidableEq L] (elems : List L) (hc : ∀ z : L, z ∈ elems)
    (polarFn : L → List L) (hPolar : ∀ x y : L, y ∈ elemPolarBar x ↔ y ∈ polarFn x)
    {A : Set L} (pA : L → Bool) (hA : ∀ y : L, y ∈ A ↔ pA y = true) (x : L) :
    x ∈ polarBar A ↔ elems.all (fun y ↦ !pA y || (polarFn y).contains x) = true := by
  rw [mem_polarBar_iff, List.all_eq_true]
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq]
  refine ⟨fun h y _ ↦ ?_, fun h y hy ↦ ?_⟩
  · by_cases hyA : pA y = true
    · exact Or.inr ((hPolar y x).mp (mem_elemPolarBar_iff.mpr (h y ((hA y).mpr hyA))))
    · exact Or.inl (Bool.eq_false_iff.mpr hyA)
  · rcases h y (hc y) with hfalse | hmem
    · exact absurd ((hA y).mp hy) (by simp [hfalse])
    · exact mem_elemPolarBar_iff.mp ((hPolar y x).mpr hmem)

private lemma setLeOne_setSup_elemDoubleAnn_iff_lists {L : Type*} [Lattice L] [OrderBot L]
    [DecidableLE L] (elems : List L) (hc : ∀ z : L, z ∈ elems)
    (dAnnFn : L → List L) (hD : ∀ x u : L, u ∈ elemDoubleAnn x ↔ u ∈ dAnnFn x) :
    (∀ x y : L, SetLeOne (setSup (elemDoubleAnn x) (elemDoubleAnn y)) (elemDoubleAnn (x ⊔ y))) ↔
      elems.all (fun x ↦ elems.all fun y ↦
        (dAnnFn x).all fun u ↦ (dAnnFn y).all fun v ↦
          (dAnnFn (x ⊔ y)).any fun w ↦ decide (u ⊔ v ≤ w)) = true := by
  simp only [setLeOne_iff, mem_setSup_iff, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq]
  constructor
  · intro h x _ y _ u hu v hv
    obtain ⟨w, hw, hle⟩ := h x y (u ⊔ v) ⟨u, (hD x u).mpr hu, v, (hD y v).mpr hv, rfl⟩
    exact ⟨w, (hD (x ⊔ y) w).mp hw, hle⟩
  · rintro h x y z ⟨u, hu, v, hv, rfl⟩
    obtain ⟨w, hw, hle⟩ := h x (hc x) y (hc y) u ((hD x u).mp hu) v ((hD y v).mp hv)
    exact ⟨w, (hD (x ⊔ y) w).mpr hw, hle⟩

end PrivateHelpers

/-! ### Completion of Example 4.2 on `Fig2` and `Fig3` -/

section Example42Completion

/-- Complete coherence operator table `c(F_x)` for every principal filter on `Fig2`:
`c(F_0) = F_0`, while `c(F_x) = F_e` for all `x ≠ 0`. -/
theorem coherentOp_principal_fig2 (x : Fig2) :
    coherentOp (Order.PFilter.principal x) =
      match x with
      | .zero => (Order.PFilter.principal Fig2.zero : Set Fig2)
      | _ => (Order.PFilter.principal Fig2.e : Set Fig2) := by
  ext y
  rw [mem_coherentOp_principal_iff_lists Fig2.elems fig2_complete fig2PolarList
    mem_elemPolarBar_fig2_iff]
  cases x <;>
    simp only [SetLike.mem_coe, Order.PFilter.mem_principal] <;>
    cases y <;> decide

/-- `F_0` and `F_e` are the only coherent filters on `Fig2`. -/
theorem isCoherentFilter_fig2_iff (F : Order.PFilter Fig2) :
    IsCoherentFilter F ↔
      F = Order.PFilter.principal .zero ∨ F = Order.PFilter.principal .e := by
  refine ⟨fun hF ↦ ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := isPrincipal_of_finite F
    have hcoh := coherentOp_principal_fig2 x
    rw [isCoherentFilter_iff.mp hF] at hcoh
    cases x with
    | zero => exact Or.inl rfl
    | e => exact Or.inr rfl
    | _ =>
      have he : Order.PFilter.principal Fig2.e = Order.PFilter.principal _ :=
        SetLike.ext' hcoh.symm
      exact absurd (Order.PFilter.principal_injective he) (by decide)
  · rintro (rfl | rfl)
    · rw [isCoherentFilter_iff, coherentOp_principal_fig2 .zero]
    · exact isCoherentFilter_principal_e_fig2

/-- In `Fig3`, the principal filter `F_f` is coherent. -/
theorem isCoherentFilter_principal_f_fig3 :
    IsCoherentFilter (Order.PFilter.principal Fig3.f) := by
  rw [isCoherentFilter_iff]
  ext x
  rw [mem_coherentOp_principal_iff_lists Fig3.elems fig3_complete fig3PolarList
    mem_elemPolarBar_fig3_iff, SetLike.mem_coe, Order.PFilter.mem_principal]
  cases x <;> decide

/-- Explicit witness that `Fig3.b ∈ F_b \ c(F_b)` in `Fig3`. -/
theorem mem_principal_b_and_notMem_coherentOp_fig3 :
    Fig3.b ∈ (Order.PFilter.principal Fig3.b : Set Fig3) ∧
      Fig3.b ∉ coherentOp (Order.PFilter.principal Fig3.b) := by
  refine ⟨Order.PFilter.mem_principal.mpr le_rfl, fun hb ↦ ?_⟩
  rw [mem_coherentOp_principal_iff_lists Fig3.elems fig3_complete fig3PolarList
    mem_elemPolarBar_fig3_iff] at hb
  exact absurd hb (by decide)

end Example42Completion

/-! ### Maximal and Prime Filters, Duality, and Szász's Theorem -/

section MaximalAndPrime

/-- A filter `F` is maximal if it is proper and admits no strictly larger proper filter. -/
def IsMaximalFilter {L : Type*} [Preorder L] (F : Order.PFilter L) : Prop :=
  F.IsProper ∧ ∀ ⦃G : Order.PFilter L⦄, F < G → ¬ G.IsProper

lemma isMaximalFilter_def {L : Type*} [Preorder L] (F : Order.PFilter L) :
    IsMaximalFilter F = (F.IsProper ∧ ∀ ⦃G : Order.PFilter L⦄, F < G → ¬ G.IsProper) :=
  rfl

@[simp, grind =]
lemma isMaximalFilter_iff {L : Type*} [Preorder L] {F : Order.PFilter L} :
    IsMaximalFilter F ↔ F.IsProper ∧ ∀ ⦃G : Order.PFilter L⦄, F < G → ¬ G.IsProper :=
  Iff.rfl

lemma IsMaximalFilter.isProper {L : Type*} [Preorder L] {F : Order.PFilter L}
    (h : IsMaximalFilter F) : F.IsProper :=
  h.1

/-- A filter `F` is maximal if and only if its dual ideal is maximal. -/
lemma isMaximalFilter_iff_dual_isMaximal {L : Type*} [Preorder L] {F : Order.PFilter L} :
    IsMaximalFilter F ↔ F.dual.IsMaximal := by
  rw [isMaximalFilter_iff, Order.Ideal.isMaximal_iff, Order.PFilter.isProper_dual_iff]
  refine and_congr_right fun _ ↦ ⟨fun h J hlt ↦ ?_, fun h G hlt hG ↦ ?_⟩
  · have hlt' : F < Order.Ideal.dualPFilterOrderIso L J := hlt
    have hnot : ¬ J.IsProper := by
      change ¬ (Order.Ideal.dualPFilterOrderIso L J).dual.IsProper
      rw [Order.PFilter.isProper_dual_iff]
      exact h hlt'
    exact not_not.mp (mt (Order.Ideal.isProper_iff J).mpr hnot)
  · have hlt' : F.dual < G.dual := (Order.Ideal.dualPFilterOrderIso L).symm.strictMono hlt
    exact (Order.PFilter.isProper_dual_iff.mpr hG).ne_univ (h hlt')

/-- In a lower-bounded preorder, maximal filters coincide with coatoms in `Order.PFilter L`. -/
lemma isMaximalFilter_iff_isCoatom {L : Type*} [Preorder L] [OrderBot L] {F : Order.PFilter L} :
    IsMaximalFilter F ↔ IsCoatom F := by
  change (F.IsProper ∧ ∀ ⦃G : Order.PFilter L⦄, F < G → ¬ G.IsProper) ↔
    F ≠ ⊤ ∧ ∀ G : Order.PFilter L, F < G → G = ⊤
  rw [Order.PFilter.isProper_iff_ne_top]
  refine and_congr_right fun _ ↦ forall₂_congr fun G _ ↦ ?_
  rw [Order.PFilter.isProper_iff_ne_top, not_ne_iff]

lemma IsMaximalFilter.ne_top {L : Type*} [Preorder L] [OrderBot L] {F : Order.PFilter L}
    (h : IsMaximalFilter F) : F ≠ ⊤ :=
  (isMaximalFilter_iff_isCoatom.mp h).1

lemma IsMaximalFilter.eq_top_of_lt {L : Type*} [Preorder L] [OrderBot L] {F : Order.PFilter L}
    (h : IsMaximalFilter F) {G : Order.PFilter L} (hFG : F < G) : G = ⊤ :=
  (isMaximalFilter_iff_isCoatom.mp h).2 G hFG

lemma IsMaximalFilter.bot_notMem {L : Type*} [Preorder L] [OrderBot L] {F : Order.PFilter L}
    (h : IsMaximalFilter F) : (⊥ : L) ∉ F :=
  Order.PFilter.isProper_iff_bot_notMem.mp h.isProper

/-- A filter `F` on a join-semilattice is prime if `x ⊔ y ∈ F` implies `x ∈ F ∨ y ∈ F`. -/
def IsPrimeFilter {L : Type*} [SemilatticeSup L] (F : Order.PFilter L) : Prop :=
  ∀ x y : L, x ⊔ y ∈ F → x ∈ F ∨ y ∈ F

lemma isPrimeFilter_def {L : Type*} [SemilatticeSup L] (F : Order.PFilter L) :
    IsPrimeFilter F = (∀ x y : L, x ⊔ y ∈ F → x ∈ F ∨ y ∈ F) :=
  rfl

@[simp, grind =]
lemma isPrimeFilter_iff {L : Type*} [SemilatticeSup L] {F : Order.PFilter L} :
    IsPrimeFilter F ↔ ∀ x y : L, x ⊔ y ∈ F → x ∈ F ∨ y ∈ F :=
  Iff.rfl

/-- Every `Order.PFilter.IsPrime` filter on a lattice satisfies `IsPrimeFilter`. -/
lemma isPrimeFilter_of_isPrime {L : Type*} [Lattice L] {F : Order.PFilter L}
    (h : F.IsPrime) : IsPrimeFilter F := by
  have hid := ((Order.PFilter.isPrime_iff F).mp h).Directed
  intro x y hxy
  by_contra! hnot
  obtain ⟨z, hz, hxz, hyz⟩ := hid x hnot.1 y hnot.2
  exact hz (F.mem_of_le (sup_le hxz hyz) hxy)

/-- Equivalence between `Order.PFilter.IsPrime` and properness together with `IsPrimeFilter`. -/
lemma isPrime_iff_isProper_and_isPrimeFilter {L : Type*} [Lattice L] {F : Order.PFilter L} :
    F.IsPrime ↔ F.IsProper ∧ IsPrimeFilter F := by
  refine ⟨fun h ↦ ⟨h.isProper, isPrimeFilter_of_isPrime h⟩, fun ⟨hprop, hprime⟩ ↦ ?_⟩
  rw [Order.PFilter.isPrime_iff, Order.isIdeal_iff]
  refine ⟨fun _ _ hxy hx hy ↦ hx (F.mem_of_le hxy hy), Set.nonempty_compl.mpr hprop, ?_⟩
  intro x hx y hy
  exact ⟨x ⊔ y, fun hxy ↦ (hprime x y hxy).elim hx hy, le_sup_left, le_sup_right⟩

lemma isPrimeFilter_iff_isPrime {L : Type*} [Lattice L] {F : Order.PFilter L} (hF : F.IsProper) :
    IsPrimeFilter F ↔ F.IsPrime := by
  rw [isPrime_iff_isProper_and_isPrimeFilter]
  exact ⟨fun h ↦ ⟨hF, h⟩, fun h ↦ h.2⟩

/-- Szász's theorem: every maximal filter of a distributive lattice is prime in the sense of
`Order.PFilter.IsPrime`. -/
theorem IsMaximalFilter.isPrime {L : Type*} [Lattice L] [IsDistribLattice L]
    {F : Order.PFilter L} (hmax : IsMaximalFilter F) : F.IsPrime := by
  let _ : DistribLattice L := IsDistribLattice.toDistribLattice
  have hdualMax : F.dual.IsMaximal := isMaximalFilter_iff_dual_isMaximal.mp hmax
  have hdualPrime : F.dual.IsPrime := Order.Ideal.IsMaximal.isPrime
  exact (Order.PFilter.isPrime_iff F).mpr hdualPrime.compl_filter

/-- Szász's theorem in `IsPrimeFilter` form: every maximal filter of a distributive lattice is
prime. -/
theorem IsMaximalFilter.isPrimeFilter {L : Type*} [Lattice L] [IsDistribLattice L]
    {F : Order.PFilter L} (hmax : IsMaximalFilter F) : IsPrimeFilter F :=
  isPrimeFilter_of_isPrime hmax.isPrime

private lemma isMaximalFilter_principal_of_inf_eq_bot {L : Type*} [Lattice L] [OrderBot L]
    {p : L} (hp : p ≠ ⊥) (hinf : ∀ x : L, ¬ p ≤ x → x ⊓ p = ⊥) :
    IsMaximalFilter (Order.PFilter.principal p) := by
  refine ⟨Order.PFilter.isProper_iff_bot_notMem.mpr ?_, fun G hFG ↦ ?_⟩
  · simpa [Order.PFilter.mem_principal] using hp
  · obtain ⟨x, hxG, hxF⟩ := Set.exists_of_ssubset hFG
    rw [SetLike.mem_coe, Order.PFilter.mem_principal] at hxF
    have hpG : p ∈ G := hFG.le (Order.PFilter.mem_principal.mpr le_rfl)
    have hbot : (⊥ : L) ∈ G := hinf x hxF ▸ G.inf_mem hxG hpG
    exact Order.PFilter.isProper_iff_bot_notMem.not.mpr (not_not.mpr hbot)

/-- In the non-distributive lattice `Fig5`, `F_a` is maximal. -/
theorem isMaximalFilter_principal_a_fig5 :
    IsMaximalFilter (Order.PFilter.principal Fig5.a) :=
  isMaximalFilter_principal_of_inf_eq_bot (by decide) fun x ↦ by cases x <;> decide

/-- In the non-distributive lattice `Fig5`, the maximal filter `F_a` is not prime since
`b ⊔ c = 1 ∈ F_a` while `b, c ∉ F_a`. -/
theorem not_isPrimeFilter_principal_a_fig5 :
    ¬ IsPrimeFilter (Order.PFilter.principal Fig5.a) := by
  intro h
  have hbc : Fig5.b ⊔ Fig5.c ∈ Order.PFilter.principal Fig5.a := by
    rw [Order.PFilter.mem_principal]
    decide
  rcases h .b .c hbc with hb | hc <;>
    exact absurd (Order.PFilter.mem_principal.mp (by assumption)) (by decide)

/-- In `Fig5`, `F_a` is not prime in the sense of `Order.PFilter.IsPrime`. -/
theorem not_isPrime_principal_a_fig5 :
    ¬ (Order.PFilter.principal Fig5.a).IsPrime :=
  fun h ↦ not_isPrimeFilter_principal_a_fig5 (isPrimeFilter_of_isPrime h)

end MaximalAndPrime

/-! ### Annihilator Characterization of Maximal Filters and Primality Criterion -/

section Theorem51AndExample52

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- A proper filter `F` of a bounded ACC lattice is maximal if and only if `x^0 ∩ F` is nonempty
for every `x ∉ F`. -/
theorem isMaximalFilter_iff_forall_notMem_elemAnn_inter_nonempty [WellFoundedGT L]
    {F : Order.PFilter L} (hF : F.IsProper) :
    IsMaximalFilter F ↔ ∀ x ∉ F, (elemAnn x ∩ (F : Set L)).Nonempty := by
  refine ⟨fun hmax a ha ↦ ?_, fun h ↦ ⟨hF, fun H hFH hH ↦ ?_⟩⟩
  · let G : Order.PFilter L :=
      (Order.IsPFilter.of_def (P := L) (F := {x : L | ∃ f ∈ F, f ⊓ a ≤ x})
        ⟨⊤, ⟨⊤, Order.PFilter.top_mem, le_top⟩⟩
        (fun x ⟨f₁, hf₁, hx⟩ y ⟨f₂, hf₂, hy⟩ ↦
          ⟨x ⊓ y, ⟨f₁ ⊓ f₂, F.inf_mem hf₁ hf₂,
            le_inf ((inf_le_inf_right a inf_le_left).trans hx)
              ((inf_le_inf_right a inf_le_right).trans hy)⟩,
            inf_le_left, inf_le_right⟩)
        (fun {_ _} hxy ⟨f, hf, hfx⟩ ↦ ⟨f, hf, hfx.trans hxy⟩)).toPFilter
    have hFG : F ≤ G := fun f hf ↦ ⟨f, hf, inf_le_left⟩
    have haG : a ∈ G := ⟨⊤, Order.PFilter.top_mem, inf_le_right⟩
    have hlt : F < G := lt_of_le_of_ne hFG fun heq ↦ ha (heq ▸ haG)
    have hnotG : ¬ G.IsProper := hmax.2 hlt
    have hbotG : (⊥ : L) ∈ G := Order.PFilter.isProper_iff_bot_notMem.not_left.mp hnotG
    obtain ⟨g, hgF, hga⟩ := hbotG
    have hga_ann : g ∈ annihilator ({a} : Set L) := fun y hy ↦ by
      rw [Set.mem_singleton_iff.mp hy]
      exact le_bot_iff.mp hga
    obtain ⟨b, hb, hgb⟩ := exists_le_mem_maxAnn hga_ann
    exact ⟨b, hb, F.mem_of_le hgb hgF⟩
  · obtain ⟨c, hcH, hcF⟩ := Set.exists_of_ssubset hFH
    obtain ⟨d, hdann, hdF⟩ := h c hcF
    have hbot : (⊥ : L) ∈ H :=
      (inf_eq_bot_of_mem_elemAnn hdann) ▸ H.inf_mem hcH (hFH.le hdF)
    exact (Order.PFilter.isProper_iff_bot_notMem.mp hH) hbot

/-- Every maximal filter of a bounded ACC lattice is a `D`-filter. -/
theorem IsMaximalFilter.isDFilter [WellFoundedGT L] {F : Order.PFilter L}
    (hmax : IsMaximalFilter F) : IsDFilter F := by
  intro a ha
  by_contra haF
  obtain ⟨d, hdann, hdF⟩ :=
    (isMaximalFilter_iff_forall_notMem_elemAnn_inter_nonempty hmax.isProper).mp hmax a haF
  rw [mem_denseSet_iff.mp ha, Set.mem_singleton_iff] at hdann
  exact hmax.bot_notMem (hdann ▸ hdF)

/-- If `F` is maximal and `(x ⊔ y) ⊓ z = ⊥` for all `x, y ∉ F` and `z ∈ F` satisfying
`x ⊓ z = ⊥` and `y ⊓ z = ⊥`, then `F` is prime (`IsPrimeFilter F`). -/
theorem isPrimeFilter_of_isMaximalFilter [WellFoundedGT L] {F : Order.PFilter L}
    (hmax : IsMaximalFilter F)
    (hcond : ∀ x ∉ F, ∀ y ∉ F, ∀ z ∈ F, x ⊓ z = ⊥ → y ⊓ z = ⊥ → (x ⊔ y) ⊓ z = ⊥) :
    IsPrimeFilter F := by
  intro a b hab
  by_contra! hnot
  have hchar := (isMaximalFilter_iff_forall_notMem_elemAnn_inter_nonempty hmax.isProper).mp hmax
  obtain ⟨f, hfann, hfF⟩ := hchar a hnot.1
  obtain ⟨g, hgann, hgF⟩ := hchar b hnot.2
  have hfgF : f ⊓ g ∈ F := F.inf_mem hfF hgF
  have haf : a ⊓ (f ⊓ g) = ⊥ := by
    rw [← inf_assoc, inf_eq_bot_of_mem_elemAnn hfann, bot_inf_eq]
  have hbg : b ⊓ (f ⊓ g) = ⊥ := by
    rw [inf_comm f g, ← inf_assoc, inf_eq_bot_of_mem_elemAnn hgann, bot_inf_eq]
  have hzero : (a ⊔ b) ⊓ (f ⊓ g) = ⊥ := hcond a hnot.1 b hnot.2 (f ⊓ g) hfgF haf hbg
  exact hmax.bot_notMem (hzero ▸ F.inf_mem hab hfgF)

/-- Primality (`Order.PFilter.IsPrime`) form of the maximal-filter primality criterion. -/
theorem isPrime_of_isMaximalFilter [WellFoundedGT L] {F : Order.PFilter L}
    (hmax : IsMaximalFilter F)
    (hcond : ∀ x ∉ F, ∀ y ∉ F, ∀ z ∈ F, x ⊓ z = ⊥ → y ⊓ z = ⊥ → (x ⊔ y) ⊓ z = ⊥) :
    F.IsPrime :=
  (isPrimeFilter_iff_isPrime hmax.isProper).mp (isPrimeFilter_of_isMaximalFilter hmax hcond)

/-- On any lower-bounded distributive lattice, `(x ⊔ y) ⊓ z = ⊥` whenever `x ⊓ z = ⊥` and
`y ⊓ z = ⊥`. -/
lemma sup_inf_eq_bot_of_isDistribLattice {M : Type*} [Lattice M] [OrderBot M] [IsDistribLattice M]
    {x y z : M} (hx : x ⊓ z = ⊥) (hy : y ⊓ z = ⊥) : (x ⊔ y) ⊓ z = ⊥ := by
  rw [IsDistribLattice.inf_sup_right, hx, hy, bot_sup_eq]

/-- In `Fig6`, `F_a` is maximal. -/
theorem isMaximalFilter_principal_a_fig6 :
    IsMaximalFilter (Order.PFilter.principal Fig6.a) :=
  isMaximalFilter_principal_of_inf_eq_bot (by decide) fun x ↦ by cases x <;> decide

/-- In the non-distributive lattice `Fig6`, `F_a` satisfies the primality hypothesis
`(x ⊔ y) ⊓ z = ⊥` for `x, y ∉ F_a` and `z ∈ F_a`. -/
theorem fig6_principal_a_th3_cond :
    ∀ x ∉ Order.PFilter.principal Fig6.a, ∀ y ∉ Order.PFilter.principal Fig6.a,
      ∀ z ∈ Order.PFilter.principal Fig6.a, x ⊓ z = ⊥ → y ⊓ z = ⊥ → (x ⊔ y) ⊓ z = ⊥ := by
  intro x hx y hy z _ _ _
  rw [Order.PFilter.mem_principal] at hx hy
  have hx0 : x = .zero := by revert hx; cases x <;> decide
  have hy0 : y = .zero := by revert hy; cases y <;> decide
  subst hx0; subst hy0
  cases z <;> decide

/-- In `Fig6`, `F_a` is prime (`IsPrimeFilter` and `Order.PFilter.IsPrime`). -/
theorem isPrimeFilter_principal_a_fig6 :
    IsPrimeFilter (Order.PFilter.principal Fig6.a) :=
  isPrimeFilter_of_isMaximalFilter isMaximalFilter_principal_a_fig6 fig6_principal_a_th3_cond

/-- In `Fig6`, `F_a` is prime (`Order.PFilter.IsPrime`). -/
theorem isPrime_principal_a_fig6 : (Order.PFilter.principal Fig6.a).IsPrime :=
  (isPrimeFilter_iff_isPrime isMaximalFilter_principal_a_fig6.isProper).mp
    isPrimeFilter_principal_a_fig6

end Theorem51AndExample52

/-! ### Median Filters and Concrete Classifications -/

section MedianFilters

/-- A filter `F` is median if it is maximal and for every `x ∈ F` there exists `y ∉ F` with
`⊤ ∈ x^{00} ∨ y^{00}`. -/
def IsMedianFilter {L : Type*} [Lattice L] [BoundedOrder L] (F : Order.PFilter L) : Prop :=
  IsMaximalFilter F ∧
    ∀ x ∈ F, ∃ y ∉ F, (⊤ : L) ∈ setSup (elemDoubleAnn x) (elemDoubleAnn y)

lemma isMedianFilter_def {L : Type*} [Lattice L] [BoundedOrder L] (F : Order.PFilter L) :
    IsMedianFilter F =
      (IsMaximalFilter F ∧
        ∀ x ∈ F, ∃ y ∉ F, (⊤ : L) ∈ setSup (elemDoubleAnn x) (elemDoubleAnn y)) :=
  rfl

@[simp, grind =]
lemma isMedianFilter_iff {L : Type*} [Lattice L] [BoundedOrder L] {F : Order.PFilter L} :
    IsMedianFilter F ↔
      IsMaximalFilter F ∧
        ∀ x ∈ F, ∃ y ∉ F, (⊤ : L) ∈ setSup (elemDoubleAnn x) (elemDoubleAnn y) :=
  Iff.rfl

lemma IsMedianFilter.isMaximalFilter {L : Type*} [Lattice L] [BoundedOrder L]
    {F : Order.PFilter L} (h : IsMedianFilter F) : IsMaximalFilter F :=
  h.1

lemma IsMedianFilter.isProper {L : Type*} [Lattice L] [BoundedOrder L]
    {F : Order.PFilter L} (h : IsMedianFilter F) : F.IsProper :=
  h.1.isProper

/-- A filter `F` is median if and only if it is maximal and every `x ∈ F` has a witness `y ∉ F`
with `y ∈ elemPolarBar x`. -/
lemma isMedianFilter_iff_forall_exists_notMem_mem_elemPolarBar {L : Type*} [Lattice L]
    [BoundedOrder L] {F : Order.PFilter L} :
    IsMedianFilter F ↔ IsMaximalFilter F ∧ ∀ x ∈ F, ∃ y ∉ F, y ∈ elemPolarBar x := by
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ exists_congr fun y ↦ ?_
  rw [mem_elemPolarBar_iff, setSup_comm]

/-- In `Fig3`, `F_a` is a median filter (`b ∉ F_a` witnesses `1 ∈ x^{00} ∨ b^{00}`). -/
theorem isMedianFilter_principal_a_fig3 :
    IsMedianFilter (Order.PFilter.principal Fig3.a) := by
  refine ⟨isMaximalFilter_principal_of_inf_eq_bot (by decide) fun x ↦ by cases x <;> decide,
    fun x hx ↦ ⟨.b, fun hb ↦ absurd (Order.PFilter.mem_principal.mp hb) (by decide), ?_⟩⟩
  rw [Order.PFilter.mem_principal] at hx
  have hx' : x = .a ∨ x = .e ∨ x = .f ∨ x = .one := by revert hx; cases x <;> decide
  rw [mem_setSup_iff, elemDoubleAnn_fig3 x, elemDoubleAnn_fig3 .b]
  rcases hx' with rfl | rfl | rfl | rfl
  · exact ⟨.e, rfl, .b, rfl, by decide⟩
  · exact ⟨.e, rfl, .b, rfl, by decide⟩
  · exact ⟨.one, rfl, .b, rfl, by decide⟩
  · exact ⟨.one, rfl, .b, rfl, by decide⟩

/-- In `Fig3`, the polar of `F_a` is `{b, c, d, f, g, one}`. -/
theorem polarBar_principal_a_fig3 :
    polarBar (Order.PFilter.principal Fig3.a : Set Fig3) = {.b, .c, .d, .f, .g, .one} := by
  ext y
  rw [mem_polarBar_iff_lists Fig3.elems fig3_complete fig3PolarList mem_elemPolarBar_fig3_iff
    (fun z ↦ decide (Fig3.a ≤ z)) (fun z ↦ by
      rw [SetLike.mem_coe, Order.PFilter.mem_principal, decide_eq_true_eq])]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  cases y <;> decide

/-- In `Fig3`, `F_a` is a closed filter. -/
theorem isClosedFilter_principal_a_fig3 :
    IsClosedFilter (Order.PFilter.principal Fig3.a) :=
  (isClosedSet_principal_fig3_iff .a).mpr (Or.inr (Or.inl rfl))

/-- In `Fig4`, `F_a` is prime (`IsPrimeFilter`). -/
theorem isPrimeFilter_principal_a_fig4 :
    IsPrimeFilter (Order.PFilter.principal Fig4.a) := by
  intro x y hxy
  simp only [Order.PFilter.mem_principal] at hxy ⊢
  revert hxy
  cases x <;> cases y <;> decide

/-- In `Fig4`, `F_a` is prime (`Order.PFilter.IsPrime`). -/
theorem isPrime_principal_a_fig4 : (Order.PFilter.principal Fig4.a).IsPrime :=
  (isPrimeFilter_iff_isPrime
    (Order.PFilter.isProper_iff_bot_notMem.mpr fun h ↦
      absurd (Order.PFilter.mem_principal.mp h) (by decide))).mp
    isPrimeFilter_principal_a_fig4

/-- In `Fig4`, `F_a` is a median filter (`c ∉ F_a` witnesses `1 ∈ x^{00} ∨ c^{00}`). -/
theorem isMedianFilter_principal_a_fig4 :
    IsMedianFilter (Order.PFilter.principal Fig4.a) := by
  refine ⟨isMaximalFilter_principal_of_inf_eq_bot (by decide) fun x ↦ by cases x <;> decide,
    fun x hx ↦ ⟨.c, fun hc ↦ absurd (Order.PFilter.mem_principal.mp hc) (by decide), ?_⟩⟩
  rw [Order.PFilter.mem_principal] at hx
  have hx' : x = .a ∨ x = .d ∨ x = .e ∨ x = .h ∨ x = .i ∨ x = .one := by
    revert hx; cases x <;> decide
  rw [mem_setSup_iff, elemDoubleAnn_fig4 x, elemDoubleAnn_fig4 .c]
  rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.d, rfl, .g, rfl, by decide⟩
  · exact ⟨.d, rfl, .g, rfl, by decide⟩
  · exact ⟨.h, rfl, .g, rfl, by decide⟩
  · exact ⟨.h, rfl, .g, rfl, by decide⟩
  · exact ⟨.one, rfl, .g, rfl, by decide⟩
  · exact ⟨.one, rfl, .g, rfl, by decide⟩

/-- In `Fig4`, the polar of `F_a` equals `F_c`. -/
theorem polarBar_principal_a_fig4 :
    polarBar (Order.PFilter.principal Fig4.a : Set Fig4) =
      (Order.PFilter.principal Fig4.c : Set Fig4) := by
  rw [polarBar_principal_eq_elemPolarBar, elemPolarBar_fig4 .a]

/-- In `Fig4`, `F_a` is a closed filter. -/
theorem isClosedFilter_principal_a_fig4 :
    IsClosedFilter (Order.PFilter.principal Fig4.a) :=
  (isClosedSet_principal_fig4_iff .a).mpr (Or.inr (Or.inl rfl))

/-- In `Fig4`, `F_a` is a coherent filter. -/
theorem isCoherentFilter_principal_a_fig4 :
    IsCoherentFilter (Order.PFilter.principal Fig4.a) := by
  rw [isCoherentFilter_iff]
  ext x
  rw [mem_coherentOp_principal_iff_lists Fig4.elems fig4_complete fig4PolarList
    mem_elemPolarBar_fig4_iff, SetLike.mem_coe, Order.PFilter.mem_principal]
  cases x <;> decide

end MedianFilters

/-! ### Theorem 5.5, Erratum Counterexample, Theorem 5.6, and Proposition 5.7 -/

section Theorems55To57

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- Under `x^{00} ∨ y^{00} ≤_1 (x ⊔ y)^{00}` on a bounded ACC lattice, if `F` is a prime
`D`-filter and `a ∉ F`, then `\overline{a} ⊆ F`. -/
theorem elemPolarBar_subset_of_isPrimeFilter_of_isDFilter [WellFoundedGT L]
    (hjoin : ∀ x y : L,
      SetLeOne (setSup (elemDoubleAnn x) (elemDoubleAnn y)) (elemDoubleAnn (x ⊔ y)))
    {F : Order.PFilter L} (hp : IsPrimeFilter F) (hD : IsDFilter F) {a : L} (ha : a ∉ F) :
    elemPolarBar a ⊆ (F : Set L) := by
  intro b hb
  rw [mem_elemPolarBar_iff, setSup_comm] at hb
  obtain ⟨w, hw, htop⟩ := hjoin a b ⊤ hb
  have hw_top : w = ⊤ := top_unique htop
  subst hw_top
  have hda : elemDoubleAnn (a ⊔ b) = {(⊤ : L)} := by
    ext z
    refine ⟨fun hz ↦ Set.mem_singleton_iff.mpr
      ((isAntichain_elemDoubleAnn (a ⊔ b)).eq hz hw le_top),
      fun hz ↦ Set.mem_singleton_iff.mp hz ▸ hw⟩
  have hd : a ⊔ b ∈ denseSet L := mem_denseSet_iff_elemDoubleAnn_eq_top.mpr hda
  exact (hp a b (hD hd)).resolve_left ha

/-- `Order.PFilter.IsPrime` version of `elemPolarBar_subset_of_isPrimeFilter_of_isDFilter`. -/
theorem elemPolarBar_subset_of_isPrime_of_isDFilter [WellFoundedGT L]
    (hjoin : ∀ x y : L,
      SetLeOne (setSup (elemDoubleAnn x) (elemDoubleAnn y)) (elemDoubleAnn (x ⊔ y)))
    {F : Order.PFilter L} (hp : F.IsPrime) (hD : IsDFilter F) {a : L} (ha : a ∉ F) :
    elemPolarBar a ⊆ (F : Set L) :=
  elemPolarBar_subset_of_isPrimeFilter_of_isDFilter hjoin (isPrimeFilter_of_isPrime hp) hD ha

/-- Under `x^{00} ∨ y^{00} ≤_1 (x ⊔ y)^{00}` on a bounded ACC lattice, if `F` is a median
prime `D`-filter and `a ∈ F`, then `\overline{\overline{a}} ⊆ F`. -/
theorem polarBar_elemPolarBar_subset_of_isMedianFilter_of_isPrimeFilter [WellFoundedGT L]
    (hjoin : ∀ x y : L,
      SetLeOne (setSup (elemDoubleAnn x) (elemDoubleAnn y)) (elemDoubleAnn (x ⊔ y)))
    {F : Order.PFilter L} (hmed : IsMedianFilter F) (hp : IsPrimeFilter F) (hD : IsDFilter F)
    {a : L} (ha : a ∈ F) :
    polarBar (elemPolarBar a) ⊆ (F : Set L) := by
  intro b hb
  obtain ⟨c, hcF, hac⟩ := hmed.2 a ha
  have hcb : b ∈ elemPolarBar c := by
    have hca : c ∈ elemPolarBar a :=
      mem_elemPolarBar_iff.mpr (setSup_comm (elemDoubleAnn a) _ ▸ hac)
    have hbc := mem_polarBar_iff.mp hb c hca
    exact mem_elemPolarBar_iff.mpr hbc
  exact elemPolarBar_subset_of_isPrimeFilter_of_isDFilter hjoin hp hD hcF hcb

/-- `Fig3` satisfies `x^{00} ∨ y^{00} ≤_1 (x ⊔ y)^{00}` for all `x, y : Fig3`. -/
theorem fig3_setLeOne_setSup_elemDoubleAnn :
    ∀ x y : Fig3, SetLeOne (setSup (elemDoubleAnn x) (elemDoubleAnn y)) (elemDoubleAnn (x ⊔ y)) :=
  (setLeOne_setSup_elemDoubleAnn_iff_lists Fig3.elems fig3_complete fig3DAnnList
    (fun x u ↦ by rw [elemDoubleAnn_fig3 x]; cases x <;> cases u <;> decide)).mpr (by decide)

/-- In `Fig3`, `F_b` is a median filter. -/
theorem isMedianFilter_principal_b_fig3 :
    IsMedianFilter (Order.PFilter.principal Fig3.b) := by
  refine ⟨isMaximalFilter_principal_of_inf_eq_bot (by decide) fun x ↦ by cases x <;> decide,
    fun x hx ↦ ⟨.e, fun he ↦ absurd (Order.PFilter.mem_principal.mp he) (by decide), ?_⟩⟩
  rw [Order.PFilter.mem_principal] at hx
  have hx' : x = .b ∨ x = .f ∨ x = .one := by revert hx; cases x <;> decide
  rw [mem_setSup_iff, elemDoubleAnn_fig3 x, elemDoubleAnn_fig3 .e]
  rcases hx' with rfl | rfl | rfl
  · exact ⟨.b, rfl, .e, rfl, by decide⟩
  · exact ⟨.one, rfl, .e, rfl, by decide⟩
  · exact ⟨.one, rfl, .e, rfl, by decide⟩

/-- In `Fig3`, `F_b` is a `D`-filter. -/
theorem isDFilter_principal_b_fig3 : IsDFilter (Order.PFilter.principal Fig3.b) := by
  rw [isDFilter_iff, denseSet_fig3]
  intro x hx
  rw [SetLike.mem_coe, Order.PFilter.mem_principal] at hx ⊢
  exact (by decide : Fig3.b ≤ Fig3.f).trans hx

/-- Counterexample witness on `Fig3`: `Fig3.c ∈ \overline{\overline{Fig3.b}} \ F_b`. -/
theorem not_polarBar_elemPolarBar_subset_principal_b_fig3 :
    Fig3.c ∈ polarBar (elemPolarBar Fig3.b) ∧
      Fig3.c ∉ (Order.PFilter.principal Fig3.b : Set Fig3) := by
  refine ⟨?_, fun hc ↦ absurd (Order.PFilter.mem_principal.mp hc) (by decide)⟩
  rw [mem_polarBar_iff_lists Fig3.elems fig3_complete fig3PolarList mem_elemPolarBar_fig3_iff
    (fun y ↦ (fig3PolarList .b).contains y) (fun y ↦ by
      rw [mem_elemPolarBar_fig3_iff, List.contains_eq_mem, decide_eq_true_eq])]
  decide

/-- Disproof showing that a proper median `D`-filter under `x^{00} ∨ y^{00} ≤_1 (x ⊔ y)^{00}`
need not satisfy `\overline{\overline{a}} ⊆ F` for `a ∈ F` without primality, witnessed by
`F_b` on `Fig3`. -/
theorem not_thm_5_5_ii_without_prime :
    ¬ ∀ (M : Type) (_ : Lattice M) (_ : BoundedOrder M) (_ : WellFoundedGT M)
        (F : Order.PFilter M),
        (∀ x y : M,
          SetLeOne (setSup (elemDoubleAnn x) (elemDoubleAnn y)) (elemDoubleAnn (x ⊔ y))) →
        F.IsProper → IsMedianFilter F → IsDFilter F →
        ∀ a ∈ F, polarBar (elemPolarBar a) ⊆ (F : Set M) := by
  intro h
  have hsub := h Fig3 inferInstance inferInstance inferInstance (Order.PFilter.principal Fig3.b)
    fig3_setLeOne_setSup_elemDoubleAnn isMedianFilter_principal_b_fig3.isProper
    isMedianFilter_principal_b_fig3 isDFilter_principal_b_fig3
    Fig3.b (Order.PFilter.mem_principal.mpr le_rfl)
  exact not_polarBar_elemPolarBar_subset_principal_b_fig3.2
    (hsub not_polarBar_elemPolarBar_subset_principal_b_fig3.1)

/-- `Fig4` satisfies `x^{00} ∨ y^{00} ≤_1 (x ⊔ y)^{00}` for all `x, y : Fig4`. -/
theorem fig4_setLeOne_setSup_elemDoubleAnn :
    ∀ x y : Fig4, SetLeOne (setSup (elemDoubleAnn x) (elemDoubleAnn y)) (elemDoubleAnn (x ⊔ y)) :=
  (setLeOne_setSup_elemDoubleAnn_iff_lists Fig4.elems fig4_complete fig4DAnnList
    (fun x u ↦ by rw [elemDoubleAnn_fig4 x]; cases x <;> cases u <;> decide)).mpr (by decide)

/-- In `Fig4`, `F_a` is a `D`-filter. -/
theorem isDFilter_principal_a_fig4 : IsDFilter (Order.PFilter.principal Fig4.a) := by
  rw [isDFilter_iff, denseSet_fig4]
  intro x hx
  rw [SetLike.mem_coe, Order.PFilter.mem_principal] at hx ⊢
  exact (by decide : Fig4.a ≤ Fig4.i).trans hx

/-- Joint non-vacuity witness on `Fig4`: `F_a` is simultaneously a median, prime `D`-filter on
a bounded ACC lattice satisfying `x^{00} ∨ y^{00} ≤_1 (x ⊔ y)^{00}`, and satisfies
`\overline{\overline{x}} ⊆ F_a` for all `x ∈ F_a`. -/
theorem thm_5_5_ii_witness_fig4 :
    (∀ x y : Fig4,
      SetLeOne (setSup (elemDoubleAnn x) (elemDoubleAnn y)) (elemDoubleAnn (x ⊔ y))) ∧
      IsMedianFilter (Order.PFilter.principal Fig4.a) ∧
      IsPrimeFilter (Order.PFilter.principal Fig4.a) ∧
      IsDFilter (Order.PFilter.principal Fig4.a) ∧
      ∀ x ∈ Order.PFilter.principal Fig4.a,
        polarBar (elemPolarBar x) ⊆ (Order.PFilter.principal Fig4.a : Set Fig4) :=
  ⟨fig4_setLeOne_setSup_elemDoubleAnn, isMedianFilter_principal_a_fig4,
    isPrimeFilter_principal_a_fig4, isDFilter_principal_a_fig4,
    fun _ hx ↦ polarBar_elemPolarBar_subset_of_isMedianFilter_of_isPrimeFilter
      fig4_setLeOne_setSup_elemDoubleAnn isMedianFilter_principal_a_fig4
      isPrimeFilter_principal_a_fig4 isDFilter_principal_a_fig4 hx⟩

/-- If `F` is a proper filter of a bounded ACC lattice and `a ∈ F`, then `a^0 ⊈ F`. -/
theorem not_elemAnn_subset_of_mem [WellFoundedGT L] {F : Order.PFilter L} (hF : F.IsProper)
    {a : L} (ha : a ∈ F) : ¬ elemAnn a ⊆ (F : Set L) := by
  intro hsub
  obtain ⟨b, hb⟩ := elemAnn_nonempty a
  have hbot : (⊥ : L) ∈ F := (inf_eq_bot_of_mem_elemAnn hb) ▸ F.inf_mem ha (hsub hb)
  exact (Order.PFilter.isProper_iff_bot_notMem.mp hF) hbot

/-- In a `D`-Stonean ACC lattice, for any proper prime `D`-filter `F` and `a : L`,
`a ∈ F` if and only if `a^0 ⊈ F`. -/
theorem mem_iff_not_elemAnn_subset_of_isDStonean [WellFoundedGT L] [IsDStonean L]
    {F : Order.PFilter L} (hF : F.IsProper) (hp : IsPrimeFilter F) (hD : IsDFilter F) (a : L) :
    a ∈ F ↔ ¬ elemAnn a ⊆ (F : Set L) := by
  refine ⟨fun ha ↦ not_elemAnn_subset_of_mem hF ha, fun hnot ↦ ?_⟩
  obtain ⟨b, hbann, hbF⟩ := Set.not_subset.mp hnot
  have hsup : a ⊔ b ∈ F := hD (sup_mem_denseSet_of_mem_elemAnn hbann)
  exact (hp a b hsup).resolve_right hbF

/-- Every maximal coherent filter of a bounded lattice is median. -/
theorem isMedianFilter_of_isCoherentFilter {F : Order.PFilter L} (hmax : IsMaximalFilter F)
    (hcoh : IsCoherentFilter F) : IsMedianFilter F := by
  refine ⟨hmax, fun a ha ↦ ?_⟩
  have hmem : a ∈ coherentOp F := (isCoherentFilter_iff.mp hcoh).symm ▸ ha
  rw [mem_coherentOp_iff] at hmem
  have hbot : (⊥ : L) ∈ setInf (elemPolarBar a) (F : Set L) := hmem ▸ Set.mem_univ ⊥
  obtain ⟨b, hb, c, hc, hbc⟩ := mem_setInf_iff.mp hbot
  have hbF : b ∉ F := fun hbin ↦ hmax.bot_notMem (hbc ▸ F.inf_mem hbin hc)
  rw [mem_elemPolarBar_iff, setSup_comm] at hb
  exact ⟨b, hbF, hb⟩

/-- If `F` is maximal and `\overline{F} ⊈ F`, then `F` is median. -/
theorem isMedianFilter_of_not_polarBar_subset {F : Order.PFilter L} (hmax : IsMaximalFilter F)
    (hnot : ¬ polarBar (F : Set L) ⊆ (F : Set L)) : IsMedianFilter F := by
  refine ⟨hmax, fun a ha ↦ ?_⟩
  obtain ⟨b, hbpol, hbF⟩ := Set.not_subset.mp hnot
  have hba := mem_polarBar_iff.mp hbpol a ha
  rw [setSup_comm] at hba
  exact ⟨b, hbF, hba⟩

/-- If `F` is maximal and `F = \overline{L \ F}`, then `F` is median. -/
theorem isMedianFilter_of_eq_polarBar_compl {F : Order.PFilter L} (hmax : IsMaximalFilter F)
    (heq : (F : Set L) = polarBar (F : Set L)ᶜ) : IsMedianFilter F := by
  refine ⟨hmax, fun a ha ↦ ?_⟩
  obtain ⟨x, hxF⟩ := Set.nonempty_compl.mpr hmax.isProper
  have ha' : a ∈ polarBar (F : Set L)ᶜ := heq ▸ ha
  exact ⟨x, hxF, mem_polarBar_iff.mp ha' x hxF⟩

/-- In a `D`-Stonean lattice, if `F` is a median prime `D`-filter, `a ∈ F`,
and `\overline{a} = \overline{b}`, then `b ∈ F`. -/
theorem mem_of_elemPolarBar_eq_of_isDStonean [IsDStonean L] {F : Order.PFilter L}
    (hmed : IsMedianFilter F) (hp : IsPrimeFilter F) (hD : IsDFilter F) {a b : L}
    (ha : a ∈ F) (heq : elemPolarBar a = elemPolarBar b) : b ∈ F := by
  obtain ⟨c, hcF, hac⟩ := hmed.2 a ha
  have hca : c ∈ elemPolarBar a := mem_elemPolarBar_iff.mpr (setSup_comm (elemDoubleAnn a) _ ▸ hac)
  have hcb : c ∈ elemPolarBar b := heq ▸ hca
  rw [mem_elemPolarBar_iff, setSup_comm] at hcb
  have hbc : b ⊔ c ∈ denseSet L := (IsDStonean.sup_mem_denseSet_iff b c).mpr hcb
  exact (hp b c (hD hbc)).resolve_right hcF

/-- In a `D`-Stonean lattice, if `F` is a median prime filter and
`a ⊔ b ∈ F`, then there exists `c ∉ F` with `{a ⊔ c, b ⊔ c} ∩ D` nonempty. -/
theorem exists_notMem_sup_mem_denseSet_of_sup_mem [IsDStonean L] {F : Order.PFilter L}
    (hmed : IsMedianFilter F) (hp : IsPrimeFilter F) {a b : L} (hab : a ⊔ b ∈ F) :
    ∃ c ∉ F, ({a ⊔ c, b ⊔ c} ∩ denseSet L).Nonempty := by
  rcases hp a b hab with ha | hb
  · obtain ⟨c, hcF, hac⟩ := hmed.2 a ha
    exact ⟨c, hcF, a ⊔ c, Or.inl rfl, (IsDStonean.sup_mem_denseSet_iff a c).mpr hac⟩
  · obtain ⟨c, hcF, hbc⟩ := hmed.2 b hb
    exact ⟨c, hcF, b ⊔ c, Or.inr rfl, (IsDStonean.sup_mem_denseSet_iff b c).mpr hbc⟩

/-- In a `D`-Stonean lattice, if `F` is a median prime filter and `a ⊔ b ∈ F`, then there exists
`c ∉ F` such that `a ⊔ c ∈ denseSet L ∨ b ⊔ c ∈ denseSet L`. -/
theorem exists_notMem_or_dense_of_sup_mem [IsDStonean L] {F : Order.PFilter L}
    (hmed : IsMedianFilter F) (hp : IsPrimeFilter F) {a b : L} (hab : a ⊔ b ∈ F) :
    ∃ c ∉ F, a ⊔ c ∈ denseSet L ∨ b ⊔ c ∈ denseSet L := by
  obtain ⟨c, hcF, z, (rfl | rfl), hz⟩ := exists_notMem_sup_mem_denseSet_of_sup_mem hmed hp hab
  · exact ⟨c, hcF, Or.inl hz⟩
  · exact ⟨c, hcF, Or.inr hz⟩

end Theorems55To57

/-! ### Joint Non-Vacuity Witnesses (`Fig6` and `Fig5 × Bool`) -/

section NonVacuityWitnesses

/-- `Fig6` is a non-distributive `D`-Stonean bounded lattice. -/
instance instIsDStoneanFig6 : IsDStonean Fig6 where
  top_mem_setSup_of_mem_elemAnn x y hy := by
    rw [mem_setSup_iff, elemDoubleAnn_fig6 x, elemDoubleAnn_fig6 y]
    rw [elemAnn_fig6 x] at hy
    cases x <;>
      · simp only [Set.mem_singleton_iff] at hy
        subst hy
        first
        | exact ⟨.zero, rfl, .one, rfl, by decide⟩
        | exact ⟨.one, rfl, .zero, rfl, by decide⟩
  sup_mem_denseSet_iff x y := by
    rw [denseSet_fig6_eq, mem_setSup_iff, elemDoubleAnn_fig6 x, elemDoubleAnn_fig6 y]
    cases x <;> cases y
    · refine ⟨fun h ↦ absurd h (by decide), fun ⟨_, h1, _, h2, h3⟩ ↦ ?_⟩
      rw [h1, h2] at h3
      exact absurd h3 (by decide)
    all_goals exact ⟨fun _ ↦ ⟨_, rfl, _, rfl, by decide⟩, fun _ ↦ by decide⟩

/-- In `Fig6`, `F_a` is a `D`-filter (in fact `F_a = denseSet Fig6`). -/
theorem isDFilter_principal_a_fig6 : IsDFilter (Order.PFilter.principal Fig6.a) := by
  rw [isDFilter_iff, denseSet_fig6]

/-- In `Fig6`, `F_a` is a median filter (`0 ∉ F_a` witnesses `1 ∈ x^{00} ∨ 0^{00}`). -/
theorem isMedianFilter_principal_a_fig6 :
    IsMedianFilter (Order.PFilter.principal Fig6.a) := by
  refine ⟨isMaximalFilter_principal_a_fig6, fun x hx ↦
    ⟨.zero, fun h0 ↦ absurd (Order.PFilter.mem_principal.mp h0) (by decide), ?_⟩⟩
  rw [Order.PFilter.mem_principal] at hx
  rw [mem_setSup_iff, elemDoubleAnn_fig6 x, elemDoubleAnn_fig6 .zero]
  cases x
  · exact absurd hx (by decide)
  all_goals exact ⟨.one, rfl, .zero, rfl, by decide⟩

section ProductDStonean

variable {L M : Type*} [Lattice L] [OrderBot L] [Lattice M] [OrderBot M]

omit [OrderBot L] [OrderBot M] in
private lemma maximal_prod_iff {P : L → Prop} {Q : M → Prop} (p : L × M) :
    Maximal (fun q : L × M ↦ P q.1 ∧ Q q.2) p ↔ Maximal P p.1 ∧ Maximal Q p.2 := by
  refine ⟨fun h ↦ ⟨⟨h.1.1, fun x hx hpx ↦ ?_⟩, ⟨h.1.2, fun y hy hpy ↦ ?_⟩⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨⟨h₁.1, h₂.1⟩, fun q hq hpq ↦ ⟨h₁.2 hq.1 hpq.1, h₂.2 hq.2 hpq.2⟩⟩⟩
  · exact (h.2 (⟨hx, h.1.2⟩ : (fun q : L × M ↦ P q.1 ∧ Q q.2) (x, p.2)) ⟨hpx, le_rfl⟩).1
  · exact (h.2 (⟨h.1.1, hy⟩ : (fun q : L × M ↦ P q.1 ∧ Q q.2) (p.1, y)) ⟨le_rfl, hpy⟩).2

/-- On a product of lower-bounded lattices, `maxAnn (A ×ˢ B) = maxAnn A ×ˢ maxAnn B` for nonempty
`A` and `B`. -/
lemma maxAnn_prod {A : Set L} {B : Set M} (hA : A.Nonempty) (hB : B.Nonempty) :
    maxAnn (A ×ˢ B) = maxAnn A ×ˢ maxAnn B := by
  have hann : ∀ q : L × M, q ∈ annihilator (A ×ˢ B) ↔
      q.1 ∈ annihilator A ∧ q.2 ∈ annihilator B := by
    intro q
    refine ⟨fun h ↦ ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩, fun ⟨h₁, h₂⟩ z ⟨hz₁, hz₂⟩ ↦ ?_⟩
    · obtain ⟨y, hy⟩ := hB
      exact (Prod.mk.inj (h (x, y) ⟨hx, hy⟩)).1
    · obtain ⟨x, hx⟩ := hA
      exact (Prod.mk.inj (h (x, y) ⟨hx, hy⟩)).2
    · exact Prod.ext (h₁ z.1 hz₁) (h₂ z.2 hz₂)
  ext p
  simp only [mem_maxAnn_iff, Set.mem_prod]
  have heq : (fun q : L × M ↦ q ∈ annihilator (A ×ˢ B)) =
      fun q : L × M ↦ q.1 ∈ annihilator A ∧ q.2 ∈ annihilator B :=
    funext fun q ↦ propext (hann q)
  rw [heq]
  exact maximal_prod_iff p

/-- On a product of lower-bounded lattices, `elemAnn (a, b) = elemAnn a ×ˢ elemAnn b`. -/
lemma elemAnn_prod (a : L) (b : M) :
    elemAnn (a, b) = elemAnn a ×ˢ elemAnn b := by
  rw [elemAnn_def, ← Set.singleton_prod_singleton,
    maxAnn_prod (Set.singleton_nonempty a) (Set.singleton_nonempty b)]
  rfl

/-- On a product of lower-bounded ACC lattices, `elemDoubleAnn (a, b) = a^{00} ×ˢ b^{00}`. -/
lemma elemDoubleAnn_prod [WellFoundedGT L] [WellFoundedGT M] (a : L) (b : M) :
    elemDoubleAnn (a, b) = elemDoubleAnn a ×ˢ elemDoubleAnn b := by
  rw [elemDoubleAnn_def, elemAnn_prod,
    maxAnn_prod (elemAnn_nonempty a) (elemAnn_nonempty b)]
  rfl

/-- An element `(a, b) : L × M` is dense if and only if both `a` and `b` are dense. -/
lemma isDenseElem_prod_iff (a : L) (b : M) :
    IsDenseElem (a, b) ↔ IsDenseElem a ∧ IsDenseElem b := by
  rw [isDenseElem_iff_annihilator_eq_bot, isDenseElem_iff_annihilator_eq_bot,
    isDenseElem_iff_annihilator_eq_bot]
  have hann : ∀ q : L × M, q ∈ annihilator ({(a, b)} : Set (L × M)) ↔
      q.1 ∈ annihilator {a} ∧ q.2 ∈ annihilator {b} := by
    intro q
    simp only [mem_annihilator_iff, Set.mem_singleton_iff, forall_eq]
    exact Prod.ext_iff
  refine ⟨fun h ↦ ⟨Set.Subset.antisymm (fun x hx ↦ ?_) (by simp),
      Set.Subset.antisymm (fun y hy ↦ ?_) (by simp)⟩, fun ⟨ha, hb⟩ ↦ ?_⟩
  · have hmem : (x, (⊥ : M)) ∈ annihilator ({(a, b)} : Set (L × M)) :=
      (hann (x, ⊥)).mpr ⟨hx, bot_mem_annihilator {b}⟩
    rw [h, Set.mem_singleton_iff, Prod.ext_iff] at hmem
    exact Set.mem_singleton_iff.mpr hmem.1
  · have hmem : ((⊥ : L), y) ∈ annihilator ({(a, b)} : Set (L × M)) :=
      (hann (⊥, y)).mpr ⟨bot_mem_annihilator {a}, hy⟩
    rw [h, Set.mem_singleton_iff, Prod.ext_iff] at hmem
    exact Set.mem_singleton_iff.mpr hmem.2
  · ext q
    rw [hann q, ha, hb, Set.mem_singleton_iff, Set.mem_singleton_iff, Set.mem_singleton_iff,
      Prod.ext_iff]
    rfl

end ProductDStonean

section ProductBoundedDStonean

variable {L M : Type*} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]

omit [BoundedOrder L] [BoundedOrder M] in
/-- Pointwise join on `L × M` commutes with Cartesian products of subsets. -/
lemma setSup_prod (A₁ A₂ : Set L) (B₁ B₂ : Set M) :
    setSup (A₁ ×ˢ B₁) (A₂ ×ˢ B₂) = setSup A₁ A₂ ×ˢ setSup B₁ B₂ := by
  ext ⟨u, v⟩
  simp only [mem_setSup_iff, Set.mem_prod, Prod.exists, Prod.mk_sup_mk, Prod.ext_iff]
  constructor
  · rintro ⟨x₁, y₁, ⟨hx₁, hy₁⟩, x₂, y₂, ⟨hx₂, hy₂⟩, hu, hv⟩
    exact ⟨⟨x₁, hx₁, x₂, hx₂, hu⟩, ⟨y₁, hy₁, y₂, hy₂, hv⟩⟩
  · rintro ⟨⟨x₁, hx₁, x₂, hx₂, hu⟩, ⟨y₁, hy₁, y₂, hy₂, hv⟩⟩
    exact ⟨x₁, y₁, ⟨hx₁, hy₁⟩, x₂, y₂, ⟨hx₂, hy₂⟩, hu, hv⟩

/-- The product of two Stonean ACC bounded lattices is Stonean. -/
theorem isStonean_prod [WellFoundedGT L] [WellFoundedGT M] [IsStonean L] [IsStonean M] :
    IsStonean (L × M) where
  top_mem_setSup_of_mem_elemAnn x y hy := by
    rw [elemAnn_prod, Set.mem_prod] at hy
    rw [elemDoubleAnn_prod, elemDoubleAnn_prod, setSup_prod, Set.mem_prod,
      Prod.fst_top, Prod.snd_top]
    exact ⟨IsStonean.top_mem_setSup_of_mem_elemAnn x.1 y.1 hy.1,
      IsStonean.top_mem_setSup_of_mem_elemAnn x.2 y.2 hy.2⟩

/-- The product of two ACC bounded lattices satisfying `HasDensePolarEquiv` also satisfies it. -/
theorem hasDensePolarEquiv_prod [WellFoundedGT L] [WellFoundedGT M]
    (hL : HasDensePolarEquiv L) (hM : HasDensePolarEquiv M) :
    HasDensePolarEquiv (L × M) := by
  intro x y
  change (x.1 ⊔ y.1, x.2 ⊔ y.2) ∈ denseSet (L × M) ↔ _
  rw [mem_denseSet_iff, isDenseElem_prod_iff, elemDoubleAnn_prod, elemDoubleAnn_prod,
    setSup_prod, Set.mem_prod, Prod.fst_top, Prod.snd_top]
  exact and_congr (hL x.1 y.1) (hM x.2 y.2)

/-- The product of two `D`-Stonean ACC bounded lattices is `D`-Stonean. -/
theorem isDStonean_prod [WellFoundedGT L] [WellFoundedGT M] [IsDStonean L] [IsDStonean M] :
    IsDStonean (L × M) where
  __ := isStonean_prod (L := L) (M := M)
  sup_mem_denseSet_iff :=
    hasDensePolarEquiv_prod (L := L) (M := M)
      IsDStonean.hasDensePolarEquiv IsDStonean.hasDensePolarEquiv

end ProductBoundedDStonean

/-- `Fig5 × Bool` is a non-distributive, non-pseudocomplemented, `D`-Stonean finite lattice. -/
instance isDStonean_fig5_prod_bool : IsDStonean (Fig5 × Bool) :=
  isDStonean_prod

/-- `Fig5 × Bool` is not distributive, witnessed by `(b, true)`, `(a, true)`, `(c, true)`. -/
theorem not_isDistribLattice_fig5_prod_bool : ¬ IsDistribLattice (Fig5 × Bool) := by
  intro h
  have h1 := @IsDistribLattice.inf_sup_left (Fig5 × Bool) _ h
    (Fig5.b, true) (Fig5.a, true) (Fig5.c, true)
  have hfst := congrArg Prod.fst h1
  exact absurd hfst (by decide)

/-- `Fig5 × Bool` is not pseudocomplemented, witnessed by `(Fig5.a, true)`. -/
theorem not_hasPseudocomplements_fig5_prod_bool : ¬ HasPseudocomplements (Fig5 × Bool) := by
  intro h
  obtain ⟨w, hw, hmax⟩ := h (Fig5.a, true)
  have hb : (Fig5.b, false) ∈ annihilator ({(Fig5.a, true)} : Set (Fig5 × Bool)) := by
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact Prod.ext (by decide) (by decide)
  have hc : (Fig5.c, false) ∈ annihilator ({(Fig5.a, true)} : Set (Fig5 × Bool)) := by
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact Prod.ext (by decide) (by decide)
  have hwb := (hmax hb).1
  have hwc := (hmax hc).1
  have hw_ann : w.1 ⊓ Fig5.a = Fig5.zero := (Prod.mk.inj (hw (Fig5.a, true) rfl)).1
  have hb_le : Fig5.b ≤ w.1 := hwb
  have hc_le : Fig5.c ≤ w.1 := hwc
  have hw_one : w.1 = Fig5.one := by
    revert hb_le hc_le
    cases w.1 <;> decide
  rw [hw_one] at hw_ann
  exact absurd hw_ann (by decide)

/-- The principal filter `F = {(x, true) | x : Fig5}` on `Fig5 × Bool` is maximal, jointly
contributing to a median prime `D`-filter witness on a non-distributive, non-pseudocomplemented
`D`-Stonean lattice. -/
theorem isMaximalFilter_principal_fig5_prod_bool :
    IsMaximalFilter (Order.PFilter.principal (Fig5.zero, true)) :=
  isMaximalFilter_principal_of_inf_eq_bot (by decide) fun p hp ↦ by
    rcases p with ⟨x, _ | _⟩
    · exact Prod.ext (by cases x <;> decide) rfl
    · exact absurd (Prod.mk_le_mk.mpr ⟨bot_le, le_rfl⟩) hp

/-- The principal filter `F = {(x, true) | x : Fig5}` on `Fig5 × Bool` is prime. -/
theorem isPrimeFilter_principal_fig5_prod_bool :
    IsPrimeFilter (Order.PFilter.principal (Fig5.zero, true)) := by
  rintro ⟨x₁, b₁⟩ ⟨x₂, b₂⟩ h
  simp only [Order.PFilter.mem_principal, Prod.mk_sup_mk, Prod.mk_le_mk] at h ⊢
  cases b₁ <;> cases b₂
  · exact absurd h.2 (by decide)
  · exact Or.inr ⟨bot_le, le_rfl⟩
  · exact Or.inl ⟨bot_le, le_rfl⟩
  · exact Or.inl ⟨bot_le, le_rfl⟩

/-- The principal filter `F = {(x, true) | x : Fig5}` on `Fig5 × Bool` is a `D`-filter. -/
theorem isDFilter_principal_fig5_prod_bool :
    IsDFilter (Order.PFilter.principal (Fig5.zero, true)) := by
  rintro ⟨x, b⟩ hx
  rw [mem_denseSet_iff, isDenseElem_prod_iff] at hx
  have hx1 : x = .one := by
    have hmem : x ∈ denseSet Fig5 := hx.1
    rw [denseSet_fig5_eq, Set.mem_singleton_iff] at hmem
    exact hmem
  have hb : b = true := by
    cases b
    · have hmem : (true : Bool) ∈ annihilator ({false} : Set Bool) := fun z hz ↦ by
        rw [Set.mem_singleton_iff.mp hz]
        decide
      rw [isDenseElem_iff_annihilator_eq_bot.mp hx.2, Set.mem_singleton_iff] at hmem
      exact absurd hmem (by decide)
    · rfl
  rw [SetLike.mem_coe, Order.PFilter.mem_principal, hx1, hb]
  exact Prod.mk_le_mk.mpr ⟨bot_le, le_rfl⟩

/-- The principal filter `F = {(x, true) | x : Fig5}` on `Fig5 × Bool` is median. -/
theorem isMedianFilter_principal_fig5_prod_bool :
    IsMedianFilter (Order.PFilter.principal (Fig5.zero, true)) := by
  refine ⟨isMaximalFilter_principal_fig5_prod_bool, fun ⟨x, b⟩ hx ↦
    ⟨(.one, false), fun hmem ↦ ?_, ?_⟩⟩
  · rw [Order.PFilter.mem_principal, Prod.mk_le_mk] at hmem
    exact absurd hmem.2 (by decide)
  · rw [Order.PFilter.mem_principal, Prod.mk_le_mk] at hx
    have hb : b = true := Bool.eq_true_of_true_le hx.2
    subst hb
    obtain ⟨u, hu⟩ := elemDoubleAnn_nonempty x
    rw [elemDoubleAnn_prod, elemDoubleAnn_prod, setSup_prod, Set.mem_prod,
      Prod.fst_top, Prod.snd_top]
    refine ⟨⟨u, hu, Fig5.one, elemDoubleAnn_fig5 .one ▸ Set.mem_singleton Fig5.one, sup_top_eq u⟩,
      ⟨true, ?_, false, ?_, by decide⟩⟩
    · change (⊤ : Bool) ∈ elemDoubleAnn (⊤ : Bool); rw [elemDoubleAnn_top]; rfl
    · change (⊥ : Bool) ∈ elemDoubleAnn (⊥ : Bool); rw [elemDoubleAnn_bot]; rfl

end NonVacuityWitnesses

end Papers.arxiv_2306_09958
