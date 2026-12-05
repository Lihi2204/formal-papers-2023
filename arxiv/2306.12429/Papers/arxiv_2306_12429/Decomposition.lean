module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "On semi-Peano algebras",
   arXiv:2306.12429 (v1), https://arxiv.org/abs/2306.12429. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Relation
public import Mathlib.SetTheory.Cardinal.Basic
public import Papers.arxiv_2306_12429.CyclicPresentations

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Coproduct Decomposition and Classification of Finitely Presented Unary Semi-Peano Algebras

This module formalizes coproduct closure of unary semi-Peano algebras, orbit connectivity
relations, minimal generating sets, rank invariance, cyclic summand decomposition, weight
reduction of cyclic finite presentations to single-word presentations `PeanoQuotient F ω`, and the
complete classification of finitely presented unary semi-Peano algebras up to factor permutation
and word conjugacy, following Carles Cardó's *"On semi-Peano algebras"* (`arXiv:2306.12429v1`),
proved in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_12429.instIsSemiPeanoBinaryCoprod`,
  `Papers.arxiv_2306_12429.instIsSemiPeanoSigmaCoprod`: closure of unary semi-Peano algebras
  under binary (`⊕`) and arbitrary indexed (`Σ`) free products.
- `Papers.arxiv_2306_12429.UnaryOrbitRel`,
  `Papers.arxiv_2306_12429.unaryOrbitRel_equivalence_of_subsingleton`,
  `Papers.arxiv_2306_12429.eqvGen_unaryOrbitRel_iff_exists_common_root`: direct word-orbit
  relation on unary algebras, equivalence on mono-unary semi-Peano algebras, and characterization
  of its equivalence closure on arbitrary unary semi-Peano algebras via common word ancestors.
- `Papers.arxiv_2306_12429.IsGeneratingSet`,
  `Papers.arxiv_2306_12429.IsMinimalGeneratingSet`,
  `Papers.arxiv_2306_12429.cyclicSubalgebra`,
  `Papers.arxiv_2306_12429.disjoint_cyclicSubalgebra_of_ne`,
  `Papers.arxiv_2306_12429.pairwiseDisjoint_cyclicSubalgebra`,
  `Papers.arxiv_2306_12429.minimalGenCoprodEquiv`: decomposition of a unary semi-Peano algebra
  with a minimal generating set `A` as the coproduct of pairwise disjoint cyclic subalgebras
  `Σ a : A, cyclicSubalgebra a.1`.
- `Papers.arxiv_2306_12429.isCoprodIrreducible_iff_isCyclic_of_minimalGeneratingSet`,
  `Papers.arxiv_2306_12429.minimalGeneratingSetEquiv`,
  `Papers.arxiv_2306_12429.minimalGeneratingSet_cardinal_eq`,
  `Papers.arxiv_2306_12429.HasUnarySPRank`,
  `Papers.arxiv_2306_12429.unarySPRank`: equivalence of coproduct irreducibility and cyclicity
  in the presence of a minimal (or finite) generating set, equinumerosity of minimal generating
  sets, and well-definedness of rank.
- `Papers.arxiv_2306_12429.spConGen_smul_var_singleton_eq`,
  `Papers.arxiv_2306_12429.exists_peanoQuotient_iso_of_cyclic_finitelyPresented`: single-pair
  congruence normalization and reduction of every cyclic finitely presented unary semi-Peano
  algebra to `PeanoQuotient F ω` for some word `ω : FreeMonoid F`.
- `Papers.arxiv_2306_12429.PeanoCoprod`,
  `Papers.arxiv_2306_12429.exists_peanoCoprod_iso`,
  `Papers.arxiv_2306_12429.exists_rank_and_peanoCoprod_iso`,
  `Papers.arxiv_2306_12429.peanoCoprod_iso_iff`,
  `Papers.arxiv_2306_12429.finitelyPresented_unary_semiPeano_classification`: existence and
  uniqueness (up to permutation of factors and word conjugation) of the decomposition of finitely
  presented unary semi-Peano algebras into finite coproducts of `PeanoQuotient F (ω i)`.

## Source correspondence

- Specification file: `SEMIPEANO.tex` (`arXiv:2306.12429v1`).
- Section 2, free products and orbit relation:
  `instIsSemiPeanoBinaryCoprod`, `instIsSemiPeanoSigmaCoprod`, `UnaryOrbitRel`,
  `unaryOrbitRel_equivalence_of_subsingleton`, `eqvGen_unaryOrbitRel_iff_exists_common_root`.
- Section 3, `\label{Proposition1}` and rank corollaries:
  `IsGeneratingSet`, `IsMinimalGeneratingSet`, `cyclicSubalgebra`,
  `disjoint_cyclicSubalgebra_of_ne`, `pairwiseDisjoint_cyclicSubalgebra`, `minimalGenCoprodEquiv`,
  `isCoprodIrreducible_iff_isCyclic_of_minimalGeneratingSet`, `minimalGeneratingSetEquiv`,
  `minimalGeneratingSet_cardinal_eq`, `HasUnarySPRank`, `unarySPRank`.
- Section 3, `\label{Lemma2}`: `spConGen_smul_var_singleton_eq`,
  `exists_peanoQuotient_iso_of_cyclic_finitelyPresented`.
- Section 3, `\label{FirstDecomp}`: `PeanoCoprod`, `exists_peanoCoprod_iso`,
  `exists_rank_and_peanoCoprod_iso`, `peanoCoprod_iso_iff`,
  `finitelyPresented_unary_semiPeano_classification`.

## Formalization Notes

- Section 2 (line 215): the direct word-orbit relation `∃ φ, φ(x) = y ∨ φ(y) = x` is an
  equivalence relation on mono-unary semi-Peano algebras
  (`unaryOrbitRel_equivalence_of_subsingleton`), whereas on multi-unary semi-Peano algebras its
  equivalence closure coincides with the common-root relation `∃ w φ ψ, φ(w) = x ∧ ψ(w) = y`
  (`eqvGen_unaryOrbitRel_iff_exists_common_root`).
- Section 2 (line 215) and Section 3 (line 256): equivalence between coproduct irreducibility and
  cyclicity requires nonemptiness and existence of a minimal (or finite) generating set
  (`isCoprodIrreducible_iff_isCyclic_of_minimalGeneratingSet`), as infinite shift algebras such as
  `(ℤ; succ)` lack minimal generating sets.
-/

public section

open FirstOrder FirstOrder.Language

namespace Papers.arxiv_2306_12429

universe u v w w'

/-! ### Coproduct Semi-Peano Closure and Connected-Component Orbit Relation -/

section CoprodAndOrbit

private theorem unary_arity_eq_one {F : Type u} {n : ℕ} (f : (unaryLanguage F).Functions n) :
    n = 1 := by
  rcases n with _ | _ | n
  · exact PEmpty.elim f
  · rfl
  · exact PEmpty.elim f

/-- Binary free products `U ⊕ V` of unary semi-Peano algebras are semi-Peano. -/
instance instIsSemiPeanoBinaryCoprod {F : Type u} {U : Type w} {V : Type w'}
    [(unaryLanguage F).Structure U] [(unaryLanguage F).Structure V]
    [IsSemiPeano (unaryLanguage F) U] [IsSemiPeano (unaryLanguage F) V] :
    IsSemiPeano (unaryLanguage F) (U ⊕ V) where
  inj_pair {n m} f g x y h := by
    obtain rfl := unary_arity_eq_one f
    obtain rfl := unary_arity_eq_one g
    change F at f g
    rw [funMap_unaryLanguage_eq f x, funMap_unaryLanguage_eq g y] at h
    rcases hx : x 0 with u₁ | v₁ <;> rcases hy : y 0 with u₂ | v₂
    · rw [hx, hy, unaryOp_inl, unaryOp_inl, Sum.inl.injEq, unaryOp_eq_unaryOp_iff] at h
      rcases h with ⟨rfl, hu⟩
      refine ⟨rfl, congrArg (Sigma.mk 1) (funext fun i ↦ ?_)⟩
      rw [Fin.eq_zero i, hx, hy, hu]
    · rw [hx, hy, unaryOp_inl, unaryOp_inr] at h; cases h
    · rw [hx, hy, unaryOp_inr, unaryOp_inl] at h; cases h
    · rw [hx, hy, unaryOp_inr, unaryOp_inr, Sum.inr.injEq, unaryOp_eq_unaryOp_iff] at h
      rcases h with ⟨rfl, hv⟩
      refine ⟨rfl, congrArg (Sigma.mk 1) (funext fun i ↦ ?_)⟩
      rw [Fin.eq_zero i, hx, hy, hv]

/-- Indexed free products `Σ j, U j` of unary semi-Peano algebras are semi-Peano. -/
instance instIsSemiPeanoSigmaCoprod {F : Type u} {J : Type w'} {U : J → Type w}
    [∀ j, (unaryLanguage F).Structure (U j)] [∀ j, IsSemiPeano (unaryLanguage F) (U j)] :
    IsSemiPeano (unaryLanguage F) (Σ j, U j) where
  inj_pair {n m} f g x y h := by
    obtain rfl := unary_arity_eq_one f
    obtain rfl := unary_arity_eq_one g
    change F at f g
    rw [funMap_unaryLanguage_eq f x, funMap_unaryLanguage_eq g y] at h
    rcases hx : x 0 with ⟨j₁, u₁⟩
    rcases hy : y 0 with ⟨j₂, u₂⟩
    rw [hx, hy, unaryOp_sigmaMk, unaryOp_sigmaMk] at h
    have hj : j₁ = j₂ := congrArg Sigma.fst h
    subst hj
    obtain ⟨rfl, hu⟩ := unaryOp_eq_unaryOp_iff.mp (eq_of_heq (Sigma.mk.inj h).2)
    refine ⟨rfl, congrArg (Sigma.mk 1) (funext fun i ↦ ?_)⟩
    rw [Fin.eq_zero i, hx, hy, hu]

/-- Direct word-orbit relation on a unary algebra: `x` and `y` are related when `φ • x = y` or
`φ • y = x` for some word `φ : FreeMonoid F`. -/
def UnaryOrbitRel {F : Type u} {U : Type w} [(unaryLanguage F).Structure U] (x y : U) : Prop :=
  ∃ φ : FreeMonoid F, φ • x = y ∨ φ • y = x

/-- Definitional unfolding of `UnaryOrbitRel`. -/
theorem unaryOrbitRel_def {F : Type u} {U : Type w} [(unaryLanguage F).Structure U] (x y : U) :
    UnaryOrbitRel (F := F) x y = (∃ φ : FreeMonoid F, φ • x = y ∨ φ • y = x) := by rfl

/-- Characterization of `UnaryOrbitRel x y` via a word mapping one element to the other. -/
@[simp, grind =]
theorem unaryOrbitRel_iff {F : Type u} {U : Type w} [(unaryLanguage F).Structure U] {x y : U} :
    UnaryOrbitRel (F := F) x y ↔ ∃ φ : FreeMonoid F, φ • x = y ∨ φ • y = x := by rfl

/-- `UnaryOrbitRel` is reflexive on any unary algebra. -/
@[refl]
theorem unaryOrbitRel_refl {F : Type u} {U : Type w} [(unaryLanguage F).Structure U] (x : U) :
    UnaryOrbitRel (F := F) x x :=
  unaryOrbitRel_iff.mpr ⟨1, Or.inl (one_smul_unary x)⟩

/-- `UnaryOrbitRel` is symmetric on any unary algebra. -/
@[symm]
theorem unaryOrbitRel_symm {F : Type u} {U : Type w} [(unaryLanguage F).Structure U] {x y : U}
    (h : UnaryOrbitRel (F := F) x y) : UnaryOrbitRel (F := F) y x :=
  let ⟨φ, hφ⟩ := unaryOrbitRel_iff.mp h
  unaryOrbitRel_iff.mpr ⟨φ, hφ.symm⟩

private theorem exists_mul_of_subsingleton_le {F : Type u} [Subsingleton F]
    {φ ψ : FreeMonoid F} (hlen : φ.toList.length ≤ ψ.toList.length) :
    ∃ χ : FreeMonoid F, ψ = χ * φ := by
  induction φ using FreeMonoid.inductionOn' generalizing ψ with
  | one => exact ⟨ψ, (mul_one ψ).symm⟩
  | of_mul f φ' ih =>
    induction ψ using FreeMonoid.inductionOn' with
    | one => simp at hlen
    | of_mul g ψ' _ =>
      cases Subsingleton.elim g f
      obtain ⟨χ, hχ⟩ := ih (by simpa using hlen)
      have hcomm : ∀ w : FreeMonoid F, FreeMonoid.of f * w = w * FreeMonoid.of f := fun w ↦ by
        induction w using FreeMonoid.inductionOn' with
        | one => simp
        | of_mul h w' ihw => rw [Subsingleton.elim h f, mul_assoc, ihw, ← mul_assoc]
      exact ⟨χ, by rw [hχ, ← mul_assoc, hcomm χ, mul_assoc]⟩

/-- Over a mono-unary signature (`[Subsingleton F]`), `UnaryOrbitRel` is an equivalence relation
on every unary semi-Peano algebra. -/
theorem unaryOrbitRel_equivalence_of_subsingleton {F : Type u} [Subsingleton F] {U : Type w}
    [(unaryLanguage F).Structure U] [IsSemiPeano (unaryLanguage F) U] :
    Equivalence (UnaryOrbitRel (F := F) (U := U)) where
  refl := unaryOrbitRel_refl
  symm := unaryOrbitRel_symm
  trans {x y z} hxy hyz := by
    rw [unaryOrbitRel_iff] at hxy hyz ⊢
    rcases hxy with ⟨φ, hφ | hφ⟩ <;> rcases hyz with ⟨ψ, hψ | hψ⟩
    · exact ⟨ψ * φ, Or.inl (by rw [mul_smul_unary, hφ, hψ])⟩
    · rcases le_total φ.toList.length ψ.toList.length with hle | hle
      · exact ⟨wordPrefixDiv φ ψ, Or.inr (prefix_of_smul_eq (hφ.trans hψ.symm) hle).2.symm⟩
      · exact ⟨wordPrefixDiv ψ φ, Or.inl (prefix_of_smul_eq (hψ.trans hφ.symm) hle).2.symm⟩
    · rcases le_total φ.toList.length ψ.toList.length with hle | hle
      · obtain ⟨χ, rfl⟩ := exists_mul_of_subsingleton_le hle
        exact ⟨χ, Or.inl (by rw [← hψ, mul_smul_unary, hφ])⟩
      · obtain ⟨χ, rfl⟩ := exists_mul_of_subsingleton_le hle
        exact ⟨χ, Or.inr (by rw [← hφ, mul_smul_unary, hψ])⟩
    · exact ⟨φ * ψ, Or.inr (by rw [mul_smul_unary, hψ, hφ])⟩

/-- On any unary semi-Peano algebra, two elements lie in the same `UnaryOrbitRel`-connected
component (`Relation.EqvGen UnaryOrbitRel x y`) if and only if they share a common word ancestor
`w` (`φ • w = x` and `ψ • w = y`). -/
theorem eqvGen_unaryOrbitRel_iff_exists_common_root {F : Type u} {U : Type w}
    [(unaryLanguage F).Structure U] [IsSemiPeano (unaryLanguage F) U] {x y : U} :
    Relation.EqvGen (UnaryOrbitRel (F := F) (U := U)) x y ↔
      ∃ (w : U) (φ ψ : FreeMonoid F), φ • w = x ∧ ψ • w = y := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | rel a b hab =>
      rcases unaryOrbitRel_iff.mp hab with ⟨φ, hφ | hφ⟩
      · exact ⟨a, 1, φ, one_smul_unary a, hφ⟩
      · exact ⟨b, φ, 1, hφ, one_smul_unary b⟩
    | refl a => exact ⟨a, 1, 1, one_smul_unary a, one_smul_unary a⟩
    | symm _ _ _ ih =>
      rcases ih with ⟨w, φ, ψ, h₁, h₂⟩
      exact ⟨w, ψ, φ, h₂, h₁⟩
    | trans _ _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨w₁, φ₁, ψ₁, hx, hy₁⟩
      rcases ih₂ with ⟨w₂, φ₂, ψ₂, hy₂, hz⟩
      have hEq : ψ₁ • w₁ = φ₂ • w₂ := hy₁.trans hy₂.symm
      rcases le_total ψ₁.toList.length φ₂.toList.length with hle | hle
      · obtain ⟨_, hw₁⟩ := prefix_of_smul_eq hEq hle
        exact ⟨w₂, φ₁ * wordPrefixDiv ψ₁ φ₂, ψ₂, by rw [mul_smul_unary, ← hw₁, hx], hz⟩
      · obtain ⟨_, hw₂⟩ := prefix_of_smul_eq hEq.symm hle
        exact ⟨w₁, φ₁, ψ₂ * wordPrefixDiv φ₂ ψ₁, hx, by rw [mul_smul_unary, ← hw₂, hz]⟩
  · rintro ⟨w, φ, ψ, rfl, rfl⟩
    exact Relation.EqvGen.trans _ w _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (unaryOrbitRel_iff.mpr ⟨φ, Or.inl rfl⟩)))
      (Relation.EqvGen.rel _ _ (unaryOrbitRel_iff.mpr ⟨ψ, Or.inl rfl⟩))

end CoprodAndOrbit

/-! ### Minimal Generating Sets, Cyclic Summand Decomposition, and Rank -/

section MinimalGeneratingSets

/-- A subset `A` of an `L`-structure `U` is a generating set when `Substructure.closure L A = ⊤`. -/
def IsGeneratingSet (L : Language.{u, v}) {U : Type w} [L.Structure U] (A : Set U) : Prop :=
  Substructure.closure L A = ⊤

/-- Definitional unfolding of `IsGeneratingSet`. -/
theorem isGeneratingSet_def (L : Language.{u, v}) {U : Type w} [L.Structure U] (A : Set U) :
    IsGeneratingSet L A = (Substructure.closure L A = ⊤) := by rfl

/-- Characterization of `IsGeneratingSet L A` as `Substructure.closure L A = ⊤`. -/
@[simp, grind =]
theorem isGeneratingSet_iff {L : Language.{u, v}} {U : Type w} [L.Structure U] {A : Set U} :
    IsGeneratingSet L A ↔ Substructure.closure L A = ⊤ := by rfl

/-- A subset `A` of an `L`-structure `U` is a minimal generating set when it generates `U` and no
proper subset of `A` generates `U`. -/
def IsMinimalGeneratingSet (L : Language.{u, v}) {U : Type w} [L.Structure U] (A : Set U) :
    Prop :=
  IsGeneratingSet L A ∧ ∀ B : Set U, B ⊆ A → IsGeneratingSet L B → B = A

/-- Definitional unfolding of `IsMinimalGeneratingSet`. -/
theorem isMinimalGeneratingSet_def (L : Language.{u, v}) {U : Type w} [L.Structure U]
    (A : Set U) :
    IsMinimalGeneratingSet L A =
      (IsGeneratingSet L A ∧ ∀ B : Set U, B ⊆ A → IsGeneratingSet L B → B = A) := by rfl

/-- Characterization of `IsMinimalGeneratingSet L A` by generation and subset minimality. -/
@[simp, grind =]
theorem isMinimalGeneratingSet_iff {L : Language.{u, v}} {U : Type w} [L.Structure U]
    {A : Set U} :
    IsMinimalGeneratingSet L A ↔
      IsGeneratingSet L A ∧ ∀ B : Set U, B ⊆ A → IsGeneratingSet L B → B = A := by rfl

/-- `A` is a minimal generating set if and only if `A` generates `U` and no element `a ∈ A` lies
in the substructure generated by `A \ {a}`. -/
theorem isMinimalGeneratingSet_iff_notMem_closure_diff {L : Language.{u, v}} {U : Type w}
    [L.Structure U] {A : Set U} :
    IsMinimalGeneratingSet L A ↔
      IsGeneratingSet L A ∧ ∀ a ∈ A, a ∉ Substructure.closure L (A \ {a}) := by
  rw [isMinimalGeneratingSet_iff]
  refine ⟨fun ⟨hgen, hmin⟩ ↦ ⟨hgen, fun a ha hmem ↦ ?_⟩, fun ⟨hgen, hno⟩ ↦ ⟨hgen, ?_⟩⟩
  · have hsub : A ⊆ (Substructure.closure L (A \ {a}) : Set U) := fun x hx ↦ by
      by_cases hxa : x = a
      · exact hxa ▸ hmem
      · exact Substructure.subset_closure ⟨hx, hxa⟩
    have htop : IsGeneratingSet L (A \ {a}) := by
      rw [isGeneratingSet_iff, ← top_le_iff, ← isGeneratingSet_iff.mp hgen,
        Substructure.closure_le]
      exact hsub
    have hEq : A \ {a} = A := hmin (A \ {a}) Set.sdiff_subset htop
    exact (hEq.symm ▸ ha).2 rfl
  · intro B hBA hB
    by_contra hne
    obtain ⟨a, haA, haB⟩ := Set.exists_of_ssubset (ssubset_of_subset_of_ne hBA hne)
    have hle : Substructure.closure L B ≤ Substructure.closure L (A \ {a}) :=
      Substructure.closure_mono fun x hx ↦ ⟨hBA hx, fun hxa ↦ haB (hxa ▸ hx)⟩
    rw [isGeneratingSet_iff.mp hB] at hle
    exact hno a haA (hle (Substructure.mem_top a))

/-- Every finite generating set of an `L`-structure contains a finite minimal generating set. -/
theorem exists_minimalGeneratingSet_subset_of_finite {L : Language.{u, v}} {U : Type w}
    [L.Structure U] {A : Set U} (hfin : A.Finite) (hgen : IsGeneratingSet L A) :
    ∃ B : Set U, B ⊆ A ∧ B.Finite ∧ IsMinimalGeneratingSet L B := by
  classical
  suffices ∀ (n : ℕ) (S : Finset U), S.card = n → IsGeneratingSet L (S : Set U) →
      ∃ T : Finset U, T ⊆ S ∧ IsMinimalGeneratingSet L (T : Set U) by
    obtain ⟨T, hTS, hTmin⟩ := this hfin.toFinset.card hfin.toFinset rfl (by simpa using hgen)
    exact ⟨T, fun x hx ↦ hfin.mem_toFinset.mp (hTS hx), T.finite_toSet, hTmin⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hSgen
    by_cases hmin : IsMinimalGeneratingSet L (S : Set U)
    · exact ⟨S, Finset.Subset.refl S, hmin⟩
    · rw [isMinimalGeneratingSet_iff_notMem_closure_diff] at hmin
      push Not at hmin
      obtain ⟨a, haS, hmem⟩ := hmin hSgen
      have hdiff_coe : ((S.erase a : Finset U) : Set U) = (S : Set U) \ {a} :=
        Finset.coe_erase a S
      have hgen' : IsGeneratingSet L (S.erase a : Set U) := by
        rw [isGeneratingSet_iff, ← top_le_iff, ← isGeneratingSet_iff.mp hSgen,
          Substructure.closure_le]
        intro x hx
        by_cases hxa : x = a
        · rw [hxa, hdiff_coe]; exact hmem
        · rw [hdiff_coe]; exact Substructure.subset_closure ⟨hx, hxa⟩
      have hlt : (S.erase a).card < n :=
        hcard ▸ Finset.card_erase_lt_of_mem (Finset.mem_coe.mp haS)
      obtain ⟨T, hTS, hTmin⟩ := ih (S.erase a).card hlt (S.erase a) rfl hgen'
      exact ⟨T, hTS.trans (Finset.erase_subset a S), hTmin⟩

/-- The cyclic subalgebra `⟨a⟩` generated by an element `a` of a unary algebra `U`. -/
def cyclicSubalgebra {F : Type u} {U : Type w} [(unaryLanguage F).Structure U] (a : U) :
    (unaryLanguage F).Substructure U :=
  Substructure.closure (unaryLanguage F) {a}

/-- Definitional unfolding of `cyclicSubalgebra`. -/
theorem cyclicSubalgebra_def {F : Type u} {U : Type w} [(unaryLanguage F).Structure U] (a : U) :
    cyclicSubalgebra (F := F) a = Substructure.closure (unaryLanguage F) {a} := by rfl

/-- Membership in `cyclicSubalgebra a` is equivalent to lying in the `FreeMonoid F`-orbit of `a`. -/
@[simp, grind =]
theorem mem_cyclicSubalgebra_iff {F : Type u} {U : Type w} [(unaryLanguage F).Structure U]
    {a x : U} :
    x ∈ cyclicSubalgebra (F := F) a ↔ ∃ φ : FreeMonoid F, φ • a = x := by
  rw [cyclicSubalgebra_def, mem_closure_singleton_unary_iff]

/-- Every element `a` belongs to its own cyclic subalgebra `cyclicSubalgebra a`. -/
theorem self_mem_cyclicSubalgebra {F : Type u} {U : Type w} [(unaryLanguage F).Structure U]
    (a : U) : a ∈ cyclicSubalgebra (F := F) a :=
  mem_cyclicSubalgebra_iff.mpr ⟨1, one_smul_unary a⟩

/-- Every cyclic subalgebra `cyclicSubalgebra a` is a cyclic unary algebra. -/
theorem isCyclicUnary_cyclicSubalgebra {F : Type u} {U : Type w}
    [(unaryLanguage F).Structure U] (a : U) :
    IsCyclicUnary (F := F) (cyclicSubalgebra (F := F) a) := by
  rw [isCyclicUnary_iff_exists_smul]
  refine ⟨⟨a, self_mem_cyclicSubalgebra a⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := mem_cyclicSubalgebra_iff.mp hx
  refine ⟨φ, Subtype.ext ?_⟩
  change (cyclicSubalgebra (F := F) a).subtype.toHom
    (φ • ⟨a, self_mem_cyclicSubalgebra a⟩) = x
  rw [hom_map_smul]
  exact hφ

/-- In any unary algebra, the substructure generated by `A` equals the union of the cyclic
subalgebras `cyclicSubalgebra a` for `a ∈ A`. -/
theorem closure_eq_biUnion_cyclicSubalgebra {F : Type u} {U : Type w}
    [(unaryLanguage F).Structure U] (A : Set U) :
    (Substructure.closure (unaryLanguage F) A : Set U) =
      ⋃ a ∈ A, (cyclicSubalgebra (F := F) a : Set U) := by
  ext x
  simp only [SetLike.mem_coe, mem_closure_unary_iff, Set.mem_iUnion, mem_cyclicSubalgebra_iff,
    exists_prop]

/-- If `A` generates a unary algebra `U`, then the cyclic subalgebras `cyclicSubalgebra a.1` for
`a : A` cover `U`. -/
theorem iUnion_cyclicSubalgebra_eq_univ {F : Type u} {U : Type w}
    [(unaryLanguage F).Structure U] {A : Set U} (hA : IsGeneratingSet (unaryLanguage F) A) :
    (⋃ a : A, (cyclicSubalgebra (F := F) a.1 : Set U)) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_univ, iff_true, Subtype.exists]
  have hx : x ∈ Substructure.closure (unaryLanguage F) A := by
    rw [isGeneratingSet_iff.mp hA]; exact Substructure.mem_top x
  obtain ⟨a, ha, φ, hφ⟩ := (mem_closure_unary_iff A x).mp hx
  exact ⟨a, ha, mem_cyclicSubalgebra_iff.mpr ⟨φ, hφ⟩⟩

/-- Distinct elements of a minimal generating set of a unary semi-Peano algebra generate disjoint
cyclic subalgebras. -/
theorem disjoint_cyclicSubalgebra_of_ne {F : Type u} {U : Type w}
    [(unaryLanguage F).Structure U] [IsSemiPeano (unaryLanguage F) U]
    {A : Set U} (hA : IsMinimalGeneratingSet (unaryLanguage F) A)
    {a b : U} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    Disjoint (cyclicSubalgebra (F := F) a : Set U) (cyclicSubalgebra (F := F) b : Set U) := by
  rw [Set.disjoint_left]
  intro x hxa hxb
  obtain ⟨φ, rfl⟩ := mem_cyclicSubalgebra_iff.mp hxa
  obtain ⟨ψ, hψ⟩ := mem_cyclicSubalgebra_iff.mp hxb
  obtain ⟨_, hno⟩ := isMinimalGeneratingSet_iff_notMem_closure_diff.mp hA
  rcases le_total φ.toList.length ψ.toList.length with hle | hle
  · obtain ⟨_, ha_eq⟩ := prefix_of_smul_eq hψ.symm hle
    exact hno a ha ((mem_closure_unary_iff (A \ {a}) a).mpr
      ⟨b, ⟨hb, hab.symm⟩, wordPrefixDiv φ ψ, ha_eq.symm⟩)
  · obtain ⟨_, hb_eq⟩ := prefix_of_smul_eq hψ hle
    exact hno b hb ((mem_closure_unary_iff (A \ {b}) b).mpr
      ⟨a, ⟨ha, hab⟩, wordPrefixDiv ψ φ, hb_eq.symm⟩)

/-- For any minimal generating set `A` of a unary semi-Peano algebra `U`, the family of cyclic
subalgebras `a ↦ (cyclicSubalgebra a : Set U)` is pairwise disjoint on `A`. -/
theorem pairwiseDisjoint_cyclicSubalgebra {F : Type u} {U : Type w}
    [(unaryLanguage F).Structure U] [IsSemiPeano (unaryLanguage F) U]
    {A : Set U} (hA : IsMinimalGeneratingSet (unaryLanguage F) A) :
    A.PairwiseDisjoint fun a ↦ (cyclicSubalgebra (F := F) a : Set U) :=
  fun _ ha _ hb hab ↦ disjoint_cyclicSubalgebra_of_ne hA ha hb hab

/-- Given a minimal generating set `A` of a unary semi-Peano algebra `U`, every element of `U`
belongs to `cyclicSubalgebra a.1` for a unique generator `a : A`. -/
theorem existsUnique_mem_cyclicSubalgebra {F : Type u} {U : Type w}
    [(unaryLanguage F).Structure U] [IsSemiPeano (unaryLanguage F) U]
    {A : Set U} (hA : IsMinimalGeneratingSet (unaryLanguage F) A) (u : U) :
    ∃! a : A, u ∈ cyclicSubalgebra (F := F) a.1 := by
  have hu : u ∈ ⋃ a : A, (cyclicSubalgebra (F := F) a.1 : Set U) := by
    rw [iUnion_cyclicSubalgebra_eq_univ (isMinimalGeneratingSet_iff.mp hA).1]; trivial
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hu
  refine ⟨a, ha, fun b hb ↦ Subtype.ext ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (disjoint_cyclicSubalgebra_of_ne hA b.2 a.2 hne) hb ha

/-- Canonical coproduct homomorphism `(Σ a : A, cyclicSubalgebra a.1) →[unaryLanguage F] U`
sending `⟨a, x⟩` to `x.1`. -/
def minimalGenCoprodHom {F : Type u} {U : Type w} [(unaryLanguage F).Structure U] (A : Set U) :
    (Σ a : A, cyclicSubalgebra (F := F) a.1) →[unaryLanguage F] U :=
  sigmaCoprodLift fun a ↦ (cyclicSubalgebra (F := F) a.1).subtype.toHom

/-- Definitional unfolding of `minimalGenCoprodHom`. -/
theorem minimalGenCoprodHom_def {F : Type u} {U : Type w} [(unaryLanguage F).Structure U]
    (A : Set U) :
    minimalGenCoprodHom (F := F) A =
      sigmaCoprodLift fun a ↦ (cyclicSubalgebra (F := F) a.1).subtype.toHom := by rfl

/-- Evaluating `minimalGenCoprodHom A` on `⟨a, x⟩` returns `x.1`. -/
@[simp, grind =]
theorem minimalGenCoprodHom_apply {F : Type u} {U : Type w} [(unaryLanguage F).Structure U]
    (A : Set U) (a : A) (x : cyclicSubalgebra (F := F) a.1) :
    minimalGenCoprodHom (F := F) A ⟨a, x⟩ = x.1 := by rfl

/-- Canonical coproduct decomposition isomorphism
`(Σ a : A, cyclicSubalgebra a.1) ≃[unaryLanguage F] U` for a unary semi-Peano algebra `U` with
minimal generating set `A`. -/
noncomputable def minimalGenCoprodEquiv {F : Type u} {U : Type w}
    [(unaryLanguage F).Structure U] [IsSemiPeano (unaryLanguage F) U]
    {A : Set U} (hA : IsMinimalGeneratingSet (unaryLanguage F) A) :
    (Σ a : A, cyclicSubalgebra (F := F) a.1) ≃[unaryLanguage F] U :=
  let Φ := minimalGenCoprodHom (F := F) A
  let inv : U → Σ a : A, cyclicSubalgebra (F := F) a.1 := fun u ↦
    ⟨(existsUnique_mem_cyclicSubalgebra hA u).choose,
      ⟨u, (existsUnique_mem_cyclicSubalgebra hA u).choose_spec.1⟩⟩
  have hleft : Function.LeftInverse inv Φ := fun ⟨a, ⟨u, hu⟩⟩ ↦ by
    have ha : (existsUnique_mem_cyclicSubalgebra hA u).choose = a :=
      ((existsUnique_mem_cyclicSubalgebra hA u).choose_spec.2 a hu).symm
    refine Sigma.ext ha ?_
    cases ha; rfl
  { toFun := Φ
    invFun := inv
    left_inv := hleft
    right_inv := fun _ ↦ rfl
    map_fun' := Φ.map_fun
    map_rel' := fun r _ ↦ PEmpty.elim r }

/-- Underlying homomorphism of `minimalGenCoprodEquiv hA`. -/
theorem minimalGenCoprodEquiv_toHom {F : Type u} {U : Type w}
    [(unaryLanguage F).Structure U] [IsSemiPeano (unaryLanguage F) U]
    {A : Set U} (hA : IsMinimalGeneratingSet (unaryLanguage F) A) :
    (minimalGenCoprodEquiv hA).toHom = minimalGenCoprodHom (F := F) A := by rfl

/-- Evaluating `minimalGenCoprodEquiv hA` on `⟨a, x⟩` returns `x.1`. -/
@[simp, grind =]
theorem minimalGenCoprodEquiv_apply {F : Type u} {U : Type w}
    [(unaryLanguage F).Structure U] [IsSemiPeano (unaryLanguage F) U]
    {A : Set U} (hA : IsMinimalGeneratingSet (unaryLanguage F) A)
    (a : A) (x : cyclicSubalgebra (F := F) a.1) :
    minimalGenCoprodEquiv hA ⟨a, x⟩ = x.1 := by rfl

private noncomputable def splitSigmaEquiv {F : Type u} {U : Type w}
    [(unaryLanguage F).Structure U] {A : Set U} (a₀ : A) :
    (Σ a : A, cyclicSubalgebra (F := F) a.1) ≃[unaryLanguage F]
      cyclicSubalgebra (F := F) a₀.1 ⊕
        (Σ a : {x : U // x ∈ A ∧ x ≠ a₀.1}, cyclicSubalgebra (F := F) a.1) := by
  classical
  let toF : (Σ a : A, cyclicSubalgebra (F := F) a.1) →
      cyclicSubalgebra (F := F) a₀.1 ⊕
        (Σ a : {x : U // x ∈ A ∧ x ≠ a₀.1}, cyclicSubalgebra (F := F) a.1) := fun ⟨a, x⟩ ↦
    if h : a.1 = a₀.1 then Sum.inl (h ▸ x) else Sum.inr ⟨⟨a.1, a.2, h⟩, x⟩
  let invF : cyclicSubalgebra (F := F) a₀.1 ⊕
      (Σ a : {x : U // x ∈ A ∧ x ≠ a₀.1}, cyclicSubalgebra (F := F) a.1) →
      (Σ a : A, cyclicSubalgebra (F := F) a.1)
    | Sum.inl x => ⟨a₀, x⟩
    | Sum.inr ⟨a, x⟩ => ⟨⟨a.1, a.2.1⟩, x⟩
  have hleft : Function.LeftInverse invF toF := fun ⟨⟨a, ha⟩, x⟩ ↦ by
    dsimp only [toF]
    split_ifs with h
    · cases a₀ with | mk a₀val ha₀ => dsimp only at h; subst h; rfl
    · rfl
  have hright : Function.RightInverse invF toF := fun p ↦ by
    rcases p with x | ⟨⟨a, ha, hne⟩, x⟩ <;> simp [toF, invF, *]
  have hmap : ∀ {n : ℕ} (f : (unaryLanguage F).Functions n)
      (v : Fin n → Σ a : A, cyclicSubalgebra (F := F) a.1),
      toF (Structure.funMap f v) = Structure.funMap f (toF ∘ v) := by
    intro n f v
    obtain rfl := unary_arity_eq_one f
    change F at f
    rw [funMap_unaryLanguage_eq f v, funMap_unaryLanguage_eq f (toF ∘ v), Function.comp_apply]
    rcases v 0 with ⟨⟨a, ha⟩, x⟩
    simp only [unaryOp_sigmaMk, toF]
    split_ifs with h
    · cases a₀ with | mk a₀val ha₀ => dsimp only at h; subst h; rfl
    · rfl
  exact
    { toFun := toF
      invFun := invF
      left_inv := hleft
      right_inv := hright
      map_fun' := hmap
      map_rel' := fun r _ ↦ PEmpty.elim r }

/-- A nonempty unary semi-Peano algebra admitting a minimal generating set is coproduct-irreducible
if and only if it is cyclic. -/
theorem isCoprodIrreducible_iff_isCyclic_of_minimalGeneratingSet {F : Type u} {U : Type w}
    [(unaryLanguage F).Structure U] [IsSemiPeano (unaryLanguage F) U] [Nonempty U]
    (hmin : ∃ A : Set U, IsMinimalGeneratingSet (unaryLanguage F) A) :
    IsCoprodIrreducible (F := F) U ↔ IsCyclicUnary (F := F) U := by
  refine ⟨fun hirr ↦ ?_, isCoprodIrreducible_of_isCyclic⟩
  obtain ⟨A, hA⟩ := hmin
  obtain ⟨u₀⟩ := ‹Nonempty U›
  obtain ⟨a₀, _⟩ := existsUnique_mem_cyclicSubalgebra hA u₀
  have heq := (splitSigmaEquiv a₀).comp (minimalGenCoprodEquiv hA).symm
  rw [isCoprodIrreducible_def] at hirr
  rcases hirr _ _ ⟨heq⟩ with hemp₁ | hemp₂
  · exact False.elim (hemp₁.false ⟨a₀.1, self_mem_cyclicSubalgebra a₀.1⟩)
  · have hA_eq : A = {a₀.1} := by
      ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ hx.symm ▸ a₀.2⟩
      by_contra hne
      exact hemp₂.false ⟨⟨x, hx, hne⟩, ⟨x, self_mem_cyclicSubalgebra x⟩⟩
    rw [isCyclicUnary_def]
    exact ⟨a₀.1, hA_eq ▸ isGeneratingSet_iff.mp (isMinimalGeneratingSet_iff.mp hA).1⟩

/-- A nonempty finitely generated unary semi-Peano algebra is coproduct-irreducible if and only if
it is cyclic. -/
theorem isCoprodIrreducible_iff_isCyclic_of_fg {F : Type u} {U : Type w}
    [(unaryLanguage F).Structure U] [IsSemiPeano (unaryLanguage F) U] [Nonempty U]
    (hfg : ∃ A : Set U, A.Finite ∧ IsGeneratingSet (unaryLanguage F) A) :
    IsCoprodIrreducible (F := F) U ↔ IsCyclicUnary (F := F) U := by
  obtain ⟨A, hfin, hgen⟩ := hfg
  obtain ⟨B, _, _, hBmin⟩ := exists_minimalGeneratingSet_subset_of_finite hfin hgen
  exact isCoprodIrreducible_iff_isCyclic_of_minimalGeneratingSet ⟨B, hBmin⟩

private theorem minimalGen_match_left_inv {F : Type u} {U : Type w}
    [(unaryLanguage F).Structure U] [IsSemiPeano (unaryLanguage F) U]
    {A B : Set U} (hA : IsMinimalGeneratingSet (unaryLanguage F) A)
    (hB : IsMinimalGeneratingSet (unaryLanguage F) B) (a : A) :
    (existsUnique_mem_cyclicSubalgebra hA
      ((existsUnique_mem_cyclicSubalgebra hB a.1).choose).1).choose = a := by
  set b : B := (existsUnique_mem_cyclicSubalgebra hB a.1).choose
  obtain ⟨φ, hφ⟩ := mem_cyclicSubalgebra_iff.mp
    (existsUnique_mem_cyclicSubalgebra hB a.1).choose_spec.1
  set a' : A := (existsUnique_mem_cyclicSubalgebra hA b.1).choose
  obtain ⟨ψ, hψ⟩ := mem_cyclicSubalgebra_iff.mp
    (existsUnique_mem_cyclicSubalgebra hA b.1).choose_spec.1
  have haa' : a.1 ∈ cyclicSubalgebra (F := F) a'.1 :=
    mem_cyclicSubalgebra_iff.mpr ⟨φ * ψ, by rw [mul_smul_unary, hψ, hφ]⟩
  exact (existsUnique_mem_cyclicSubalgebra hA a.1).unique haa' (self_mem_cyclicSubalgebra a.1)

/-- Canonical bijection between any two minimal generating sets `A` and `B` of a unary semi-Peano
algebra `U`, matching `a ∈ A` and `b ∈ B` when they generate the same cyclic component. -/
noncomputable def minimalGeneratingSetEquiv {F : Type u} {U : Type w}
    [(unaryLanguage F).Structure U] [IsSemiPeano (unaryLanguage F) U]
    {A B : Set U} (hA : IsMinimalGeneratingSet (unaryLanguage F) A)
    (hB : IsMinimalGeneratingSet (unaryLanguage F) B) :
    A ≃ B where
  toFun a := (existsUnique_mem_cyclicSubalgebra hB a.1).choose
  invFun b := (existsUnique_mem_cyclicSubalgebra hA b.1).choose
  left_inv := minimalGen_match_left_inv hA hB
  right_inv := minimalGen_match_left_inv hB hA

/-- Any two minimal generating sets of a unary semi-Peano algebra have the same cardinality. -/
theorem minimalGeneratingSet_cardinal_eq {F : Type u} {U : Type w}
    [(unaryLanguage F).Structure U] [IsSemiPeano (unaryLanguage F) U]
    {A B : Set U} (hA : IsMinimalGeneratingSet (unaryLanguage F) A)
    (hB : IsMinimalGeneratingSet (unaryLanguage F) B) :
    Cardinal.mk A = Cardinal.mk B :=
  Cardinal.mk_congr (minimalGeneratingSetEquiv hA hB)

/-- Any two minimal generating sets of a unary semi-Peano algebra have the same natural
cardinality `Set.ncard`. -/
theorem minimalGeneratingSet_ncard_eq {F : Type u} {U : Type w}
    [(unaryLanguage F).Structure U] [IsSemiPeano (unaryLanguage F) U]
    {A B : Set U} (hA : IsMinimalGeneratingSet (unaryLanguage F) A)
    (hB : IsMinimalGeneratingSet (unaryLanguage F) B) :
    A.ncard = B.ncard := by
  have he : (Set.univ : Set A) ≃ (Set.univ : Set B) :=
    (Equiv.Set.univ A).trans ((minimalGeneratingSetEquiv hA hB).trans (Equiv.Set.univ B).symm)
  rw [← Set.ncard_coe A, ← Set.ncard_coe B, Set.ncard_congr' he]

/-- The cardinal rank of a unary semi-Peano algebra admitting a minimal generating set. -/
noncomputable def unarySPRank {F : Type u} {U : Type w} [(unaryLanguage F).Structure U]
    (h : ∃ A : Set U, IsMinimalGeneratingSet (unaryLanguage F) A) : Cardinal.{w} :=
  Cardinal.mk h.choose

/-- Definitional unfolding of `unarySPRank`. -/
theorem unarySPRank_def {F : Type u} {U : Type w} [(unaryLanguage F).Structure U]
    (h : ∃ A : Set U, IsMinimalGeneratingSet (unaryLanguage F) A) :
    unarySPRank h = Cardinal.mk h.choose := by rfl

/-- `unarySPRank h` equals the cardinal of every minimal generating set of `U`. -/
theorem unarySPRank_eq_cardinal_mk {F : Type u} {U : Type w}
    [(unaryLanguage F).Structure U] [IsSemiPeano (unaryLanguage F) U]
    (h : ∃ A : Set U, IsMinimalGeneratingSet (unaryLanguage F) A)
    {A : Set U} (hA : IsMinimalGeneratingSet (unaryLanguage F) A) :
    unarySPRank h = Cardinal.mk A := by
  rw [unarySPRank_def]
  exact minimalGeneratingSet_cardinal_eq h.choose_spec hA

/-- A unary algebra `U` has finite semi-Peano rank `n : ℕ` when it possesses a minimal generating
set of cardinality `n`. -/
def HasUnarySPRank (F : Type u) (U : Type w) [(unaryLanguage F).Structure U] (n : ℕ) : Prop :=
  ∃ A : Set U, IsMinimalGeneratingSet (unaryLanguage F) A ∧ Nonempty (A ≃ Fin n)

/-- Definitional unfolding of `HasUnarySPRank`. -/
theorem hasUnarySPRank_def (F : Type u) (U : Type w) [(unaryLanguage F).Structure U] (n : ℕ) :
    HasUnarySPRank F U n =
      (∃ A : Set U, IsMinimalGeneratingSet (unaryLanguage F) A ∧ Nonempty (A ≃ Fin n)) := by rfl

/-- Characterization of `HasUnarySPRank F U n` via an equivalence `A ≃ Fin n`. -/
@[simp, grind =]
theorem hasUnarySPRank_iff {F : Type u} {U : Type w} [(unaryLanguage F).Structure U] {n : ℕ} :
    HasUnarySPRank F U n ↔
      ∃ A : Set U, IsMinimalGeneratingSet (unaryLanguage F) A ∧ Nonempty (A ≃ Fin n) := by rfl

/-- Characterization of `HasUnarySPRank F U n` in terms of `Set.Finite` and `Set.ncard`. -/
theorem hasUnarySPRank_iff_ncard {F : Type u} {U : Type w} [(unaryLanguage F).Structure U]
    {n : ℕ} :
    HasUnarySPRank F U n ↔
      ∃ A : Set U, A.Finite ∧ IsMinimalGeneratingSet (unaryLanguage F) A ∧ A.ncard = n := by
  rw [hasUnarySPRank_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨A, hA, ⟨e⟩⟩
    have hfin : A.Finite := Set.finite_coe_iff.mp (Finite.of_equiv (Fin n) e.symm)
    have he : (Set.univ : Set A) ≃ (Set.univ : Set (Fin n)) :=
      (Equiv.Set.univ A).trans (e.trans (Equiv.Set.univ (Fin n)).symm)
    have hcard : A.ncard = n := by
      rw [← Set.ncard_coe A, Set.ncard_congr' he, Set.ncard_univ, Nat.card_fin]
    exact ⟨A, hfin, hA, hcard⟩
  · rintro ⟨A, hfin, hA, hcard⟩
    have : Finite A := hfin.to_subtype
    have hnat : Nat.card A = Nat.card (Fin n) := by
      rw [Nat.card_fin, ← Set.ncard_univ, Set.ncard_coe, hcard]
    exact ⟨A, hA, Finite.card_eq.mp hnat⟩

/-- Characterization of `HasUnarySPRank F U n` via `Cardinal.mk A = n`. -/
theorem hasUnarySPRank_iff_cardinal_mk {F : Type u} {U : Type w} [(unaryLanguage F).Structure U]
    {n : ℕ} :
    HasUnarySPRank F U n ↔
      ∃ A : Set U, IsMinimalGeneratingSet (unaryLanguage F) A ∧ Cardinal.mk A = n := by
  rw [hasUnarySPRank_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨A, hA, ⟨e⟩⟩
    have he' : A ≃ ULift.{w} (Fin n) := e.trans Equiv.ulift.symm
    refine ⟨A, hA, ?_⟩
    rw [Cardinal.mk_congr he', Cardinal.mk_uLift, Cardinal.mk_fintype, Fintype.card_fin]
    simp
  · rintro ⟨A, hA, hcard⟩
    have hcard' : Cardinal.mk A = Cardinal.mk (ULift.{w} (Fin n)) := by
      rw [hcard, Cardinal.mk_uLift, Cardinal.mk_fintype, Fintype.card_fin]; simp
    obtain ⟨e⟩ := Cardinal.eq.mp hcard'
    exact ⟨A, hA, ⟨e.trans Equiv.ulift⟩⟩

/-- Finite semi-Peano rank is unique on any unary semi-Peano algebra. -/
theorem HasUnarySPRank.unique {F : Type u} {U : Type w} [(unaryLanguage F).Structure U]
    [IsSemiPeano (unaryLanguage F) U] {n m : ℕ}
    (hn : HasUnarySPRank F U n) (hm : HasUnarySPRank F U m) : n = m := by
  obtain ⟨A, hA, ⟨eA⟩⟩ := hasUnarySPRank_iff.mp hn
  obtain ⟨B, hB, ⟨eB⟩⟩ := hasUnarySPRank_iff.mp hm
  exact Fin.equiv_iff_eq.mp ⟨eA.symm.trans ((minimalGeneratingSetEquiv hA hB).trans eB)⟩

end MinimalGeneratingSets

/-! ### Weight Reduction of Cyclic Finite Presentations -/

section CyclicWeightReduction

/-- Every finitely presented semi-Peano `L`-structure is semi-Peano. -/
theorem isSemiPeano_of_isFinitelyPresentedSP {L : Language.{u, v}} {U : Type w} [L.Structure U]
    (hfp : IsFinitelyPresentedSP L U) : IsSemiPeano L U := by
  obtain ⟨m, R, hc, hb, ⟨e⟩⟩ := (isFinitelyPresentedSP_iff_spConGen L U).mp hfp
  let Rset : Set (L.Term (Fin m) × L.Term (Fin m)) := R
  have hq : IsSemiPeano L (spConGen (L := L) Rset).Quotient :=
    (isSemiPeano_quotient_iff _).mpr ⟨hc, hb⟩
  exact @IsSemiPeano.of_equiv L U _ _ _ hq e

/-- Finite semi-Peano presentation transfers across `L`-isomorphisms. -/
theorem IsFinitelyPresentedSP.of_equiv {L : Language.{u, v}} {U : Type w} {V : Type w'}
    [L.Structure U] [L.Structure V] (hfp : IsFinitelyPresentedSP L U) (e : U ≃[L] V) :
    IsFinitelyPresentedSP L V := by
  rw [isFinitelyPresentedSP_iff_spConGen] at hfp ⊢
  obtain ⟨n, R, hc, hb, ⟨e₀⟩⟩ := hfp
  exact ⟨n, R, hc, hb, ⟨e₀.comp e.symm⟩⟩

private def congruenceQuotientEquivOfEq {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {θ₁ θ₂ : L.Congruence M} (h : θ₁ = θ₂) :
    θ₁.Quotient ≃[L] θ₂.Quotient := by
  subst h
  exact FirstOrder.Language.Equiv.refl L θ₁.Quotient

private theorem congruence_smul_closed_iff {F : Type u} {U : Type w}
    [(unaryLanguage F).Structure U] {η : (unaryLanguage F).Congruence U}
    (hc : IsClosedCongruence η) (φ : FreeMonoid F) {x y : U} :
    η (φ • x) (φ • y) ↔ η x y := by
  induction φ using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul f ψ ih =>
    rw [mul_smul_unary, mul_smul_unary, of_smul_unary, of_smul_unary, unaryOp_def, unaryOp_def]
    refine ⟨fun h ↦ ih.mp (isClosedCongruence_iff.mp hc (n := 1) f h 0),
      fun h ↦ η.fun_equiv (L := unaryLanguage F) (n := 1) f (fun _ ↦ ih.mpr h)⟩

/-- On the one-variable unary term algebra, the least closed and balanced congruence generated by
`{(φ • Term.var (), (φ * χ) • Term.var ())}` coincides with `peanoCong χ`. -/
theorem spConGen_smul_var_singleton_eq {F : Type u} (φ χ : FreeMonoid F) :
    spConGen (L := unaryLanguage F) {(φ • Term.var (), (φ * χ) • Term.var ())} = peanoCong χ := by
  let S : Set ((unaryLanguage F).Term Unit × (unaryLanguage F).Term Unit) :=
    {(φ • Term.var (), (φ * χ) • Term.var ())}
  have hp : ∀ p ∈ S, peanoCong χ p.1 p.2 := by
    intro p hp; rw [Set.mem_singleton_iff] at hp; subst hp
    rw [mul_smul_unary, congruence_smul_closed_iff (isClosedCongruence_peanoCong F χ),
      peanoCong_def]
    exact le_spConGen_of_mem (p := (Term.var (), χ • Term.var ())) (mem_peanoRel_iff.mpr rfl)
  refine le_antisymm
    (spConGen_le (isClosedCongruence_peanoCong F χ) (isBalancedCongruence_peanoCong F χ) hp) ?_
  set η := spConGen (L := unaryLanguage F) S
  have hηc : IsClosedCongruence η := isClosedCongruence_spConGen _
  have hηb : IsBalancedCongruence η :=
    isBalancedCongruence_spConGen
      ⟨peanoCong χ, isClosedCongruence_peanoCong F χ, isBalancedCongruence_peanoCong F χ, hp⟩
  rw [peanoCong_def]
  refine spConGen_le hηc hηb fun p hp ↦ ?_
  rw [mem_peanoRel_iff] at hp; subst hp
  apply (congruence_smul_closed_iff hηc φ).mp
  rw [← mul_smul_unary]
  exact le_spConGen_singleton _ _

private theorem term_eq_smul_var {F : Type u} {X : Type v} (t : (unaryLanguage F).Term X) :
    t = (termEquivWordProd F X t).1 • Term.var (termEquivWordProd F X t).2 := by
  have h := (termEquivWordProd F X).symm_apply_apply t
  rw [termEquivWordProd_symm_apply] at h
  exact h.symm

private theorem term_unit_smul_var {F : Type u} (t : (unaryLanguage F).Term Unit) :
    t = (termEquivWordProd F Unit t).1 • Term.var () := by
  have h := term_eq_smul_var t
  rcases h2 : (termEquivWordProd F Unit t).2 with ⟨⟩
  rw [h2] at h
  exact h

private def wordRelSet {F : Type u} (S : Finset (FreeMonoid F)) :
    Set ((unaryLanguage F).Term Unit × (unaryLanguage F).Term Unit) :=
  (fun ω : FreeMonoid F ↦ (Term.var (), ω • Term.var ())) '' (S : Set (FreeMonoid F))

private def wordSetWeight {F : Type u} (S : Finset (FreeMonoid F)) : ℕ :=
  ∑ φ ∈ S, φ.toList.length

private theorem exists_oneGen_presentation_sigma_factor {F : Type u} {J : Type w'}
    {U : J → Type w} [∀ j, (unaryLanguage F).Structure (U j)]
    [∀ j, IsSemiPeano (unaryLanguage F) (U j)]
    (hcyc : ∀ j, IsCyclicUnary (F := F) (U j))
    (hfp : IsFinitelyPresentedSP (unaryLanguage F) (Σ j, U j)) (k : J) :
    ∃ R_k : Finset ((unaryLanguage F).Term Unit × (unaryLanguage F).Term Unit),
      IsClosedCongruence
        (spConGen (L := unaryLanguage F)
          (R_k : Set ((unaryLanguage F).Term Unit × (unaryLanguage F).Term Unit))) ∧
      IsBalancedCongruence
        (spConGen (L := unaryLanguage F)
          (R_k : Set ((unaryLanguage F).Term Unit × (unaryLanguage F).Term Unit))) ∧
      Nonempty (U k ≃[unaryLanguage F]
        (spConGen (L := unaryLanguage F)
          (R_k : Set ((unaryLanguage F).Term Unit × (unaryLanguage F).Term Unit))).Quotient) := by
  classical
  obtain ⟨m, R, hc, hb, ⟨e⟩⟩ :=
    (isFinitelyPresentedSP_iff_spConGen (unaryLanguage F) (Σ j, U j)).mp hfp
  set θ := spConGen (L := unaryLanguage F)
    (R : Set ((unaryLanguage F).Term (Fin m) × (unaryLanguage F).Term (Fin m)))
  let π : (unaryLanguage F).Term (Fin m) →[unaryLanguage F] Σ j, U j := e.symm.toHom.comp θ.quotMk
  have hπ_surj : Function.Surjective π := e.symm.surjective.comp θ.quotMk_surjective
  have hπ_ker : Congruence.ker π = θ := by
    ext s₁ s₂; rw [Congruence.ker_rel]
    change e.symm (θ.quotMk s₁) = e.symm (θ.quotMk s₂) ↔ θ s₁ s₂
    rw [e.symm.injective.eq_iff, Congruence.quotMk_eq_iff]
  choose a ha using fun l : J ↦ isCyclicUnary_iff_exists_smul.mp (hcyc l)
  let idx : Fin m → J := fun i ↦ (π (Term.var i)).1
  choose β hβ using fun i : Fin m ↦ ha (idx i) (π (Term.var i)).2
  have hπ_var : ∀ i : Fin m, π (Term.var i) = ⟨idx i, β i • a (idx i)⟩ := fun i ↦ by rw [hβ i]
  let projTerm : (unaryLanguage F).Term (Fin m) → (unaryLanguage F).Term Unit := fun t ↦
    ((termEquivWordProd F (Fin m) t).1 * β (termEquivWordProd F (Fin m) t).2) • Term.var ()
  have hproj_smul : ∀ (φ : FreeMonoid F) (t : (unaryLanguage F).Term (Fin m)),
      projTerm (φ • t) = φ • projTerm t := fun φ t ↦ by
    dsimp only [projTerm]; rw [termEquivWordProd_smul, mul_assoc, mul_smul_unary]
  let ψ : ∀ l : J, (unaryLanguage F).Term Unit →[unaryLanguage F] U l :=
    fun l ↦ Term.evalHom fun _ ↦ a l
  have hψ_surj : ∀ l : J, Function.Surjective (ψ l) := fun l x ↦ by
    obtain ⟨φ, rfl⟩ := ha l x
    exact ⟨φ • Term.var (), by rw [hom_map_smul]; exact congrArg (φ • ·) (Term.evalHom_var _ ())⟩
  have hπ_eq : ∀ t : (unaryLanguage F).Term (Fin m),
      π t = ⟨idx (termEquivWordProd F (Fin m) t).2,
        ψ (idx (termEquivWordProd F (Fin m) t).2) (projTerm t)⟩ := fun t ↦ by
    conv_lhs => rw [term_eq_smul_var t]
    rw [hom_map_smul, hπ_var, smul_sigmaMk, ← mul_smul_unary]
    dsimp only [projTerm, ψ]
    rw [hom_map_smul, Term.evalHom_var]
  obtain ⟨t_k, ht_k⟩ := hπ_surj ⟨k, a k⟩
  have htk_fst := congrArg Sigma.fst ((hπ_eq t_k).symm.trans ht_k)
  dsimp only at htk_fst
  let R_k : Finset ((unaryLanguage F).Term Unit × (unaryLanguage F).Term Unit) :=
    (R.filter fun p ↦ (π p.1).1 = k).image (fun p ↦ (projTerm p.1, projTerm p.2)) ∪
      {(Term.var (), projTerm t_k)}
  let RkSet : Set ((unaryLanguage F).Term Unit × (unaryLanguage F).Term Unit) := R_k
  obtain ⟨hker_kc, hker_kb⟩ := (isSemiPeano_of_surjective_iff (hψ_surj k)).mp inferInstance
  have hRk_ker : ∀ q ∈ RkSet, Congruence.ker (ψ k) q.1 q.2 := by
    intro q hq
    simp only [RkSet, R_k, Finset.coe_union, Finset.coe_image, Finset.coe_filter,
      Finset.coe_singleton, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq,
      Set.mem_singleton_iff] at hq
    rcases hq with ⟨p, ⟨hpR, hp1k⟩, rfl⟩ | rfl
    · rw [Congruence.ker_rel]
      have hπp : π p.1 = π p.2 := by rw [← Congruence.ker_rel, hπ_ker]; exact le_spConGen_of_mem hpR
      have hi1 : idx (termEquivWordProd F (Fin m) p.1).2 = k := by rw [← hp1k, hπ_eq p.1]
      have hi2 : idx (termEquivWordProd F (Fin m) p.2).2 = k := by rw [← hp1k, hπp, hπ_eq p.2]
      have heq12 := (hπ_eq p.1).symm.trans (hπp.trans (hπ_eq p.2))
      revert heq12; rw [hi1, hi2]; exact fun h ↦ eq_of_heq (Sigma.mk.inj h).2
    · rw [Congruence.ker_rel]
      have hv0 : ψ k (Term.var ()) = a k := Term.evalHom_var _ ()
      rw [hv0]
      have heqk := (hπ_eq t_k).symm.trans ht_k
      revert heqk; rw [htk_fst]; exact fun h ↦ (eq_of_heq (Sigma.mk.inj h).2).symm
  set η_k := spConGen (L := unaryLanguage F) RkSet
  have hη_kc : IsClosedCongruence η_k := isClosedCongruence_spConGen _
  have hη_kb : IsBalancedCongruence η_k :=
    isBalancedCongruence_spConGen ⟨Congruence.ker (ψ k), hker_kc, hker_kb, hRk_ker⟩
  have hEq : η_k = Congruence.ker (ψ k) := by
    refine le_antisymm (spConGen_le hker_kc hker_kb hRk_ker) fun u v huv ↦ ?_
    let η : J → (unaryLanguage F).Congruence ((unaryLanguage F).Term Unit) := fun l ↦
      if l = k then η_k else Congruence.ker (ψ l)
    have hη_sp : ∀ l : J, IsSemiPeano (unaryLanguage F) (η l).Quotient := fun l ↦ by
      rw [isSemiPeano_quotient_iff]; dsimp only [η]; split_ifs with hl
      · exact ⟨hη_kc, hη_kb⟩
      · exact (isSemiPeano_of_surjective_iff (hψ_surj l)).mp inferInstance
    let W := Σ l : J, (η l).Quotient
    let Ψ : (unaryLanguage F).Term (Fin m) →[unaryLanguage F] W :=
      Term.evalHom fun i ↦ ⟨idx i, (η (idx i)).quotMk (β i • Term.var ())⟩
    have hΨ_eq : ∀ t : (unaryLanguage F).Term (Fin m),
        Ψ t = ⟨idx (termEquivWordProd F (Fin m) t).2,
          (η (idx (termEquivWordProd F (Fin m) t).2)).quotMk (projTerm t)⟩ := fun t ↦ by
      conv_lhs => rw [term_eq_smul_var t]
      rw [hom_map_smul]
      have hvar : Ψ (Term.var (termEquivWordProd F (Fin m) t).2) =
          ⟨idx (termEquivWordProd F (Fin m) t).2,
            (η (idx (termEquivWordProd F (Fin m) t).2)).quotMk
              (β (termEquivWordProd F (Fin m) t).2 • Term.var ())⟩ :=
        Term.evalHom_var _ _
      rw [hvar, smul_sigmaMk, ← hom_map_smul, ← mul_smul_unary]
    have hΨ_R : ∀ p ∈ R, Congruence.ker Ψ p.1 p.2 := fun p hpR ↦ by
      rw [Congruence.ker_rel, hΨ_eq p.1, hΨ_eq p.2]
      have hπp : π p.1 = π p.2 := by rw [← Congruence.ker_rel, hπ_ker]; exact le_spConGen_of_mem hpR
      have heq12 := (hπ_eq p.1).symm.trans (hπp.trans (hπ_eq p.2))
      have hl := congrArg Sigma.fst heq12
      dsimp only at hl
      rw [hl]
      refine congrArg (Sigma.mk _) (Congruence.quotMk_eq_iff.mpr ?_)
      dsimp only [η]; split_ifs with hlk
      · have hp1k : (π p.1).1 = k := by rw [hπ_eq p.1]; exact hl.trans hlk
        exact le_spConGen_of_mem (p := (projTerm p.1, projTerm p.2)) (by
          simp only [RkSet, R_k, Finset.coe_union, Finset.coe_image, Finset.coe_filter,
            Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
          exact Or.inl ⟨p, ⟨hpR, hp1k⟩, rfl⟩)
      · rw [Congruence.ker_rel]
        revert heq12; rw [hl]; exact fun h ↦ eq_of_heq (Sigma.mk.inj h).2
    have hW_sp : IsSemiPeano (unaryLanguage F) W := instIsSemiPeanoSigmaCoprod
    have hkerΨ_c : IsClosedCongruence (Congruence.ker Ψ) :=
      isClosedCongruence_comap Ψ
        (isClosedCongruence_bot fun f ↦ @IsSemiPeano.funMap_injective _ W _ hW_sp _ f)
    have hkerΨ_b : IsBalancedCongruence (Congruence.ker Ψ) :=
      isBalancedCongruence_comap Ψ (isBalancedCongruence_bot fun f g _ _ h ↦
        (@IsSemiPeano.inj_pair _ W _ hW_sp _ _ f g _ _ h).1)
    have hθ_le : θ ≤ Congruence.ker Ψ := spConGen_le hkerΨ_c hkerΨ_b fun p hp ↦ hΨ_R p hp
    set φ₁ := (termEquivWordProd F Unit u).1
    set φ₂ := (termEquivWordProd F Unit v).1
    have hu_eq : u = φ₁ • Term.var () := term_unit_smul_var u
    have hv_eq : v = φ₂ • Term.var () := term_unit_smul_var v
    have hπ_uv : π (φ₁ • t_k) = π (φ₂ • t_k) := by
      rw [hom_map_smul, hom_map_smul, ht_k, smul_sigmaMk, smul_sigmaMk]
      refine congrArg (Sigma.mk k) ?_
      have huv' : ψ k u = ψ k v := (Congruence.ker_rel (ψ k)).mp huv
      rw [hu_eq, hv_eq, hom_map_smul, hom_map_smul] at huv'
      simpa [ψ, Term.evalHom_var] using huv'
    have hΨ_uv : Ψ (φ₁ • t_k) = Ψ (φ₂ • t_k) :=
      (Congruence.ker_rel Ψ).mp (hθ_le ((hπ_ker ▸ Congruence.ker_rel π).mpr hπ_uv))
    have hidx1 : idx (termEquivWordProd F (Fin m) (φ₁ • t_k)).2 = k := by
      rw [termEquivWordProd_smul, htk_fst]
    have hidx2 : idx (termEquivWordProd F (Fin m) (φ₂ • t_k)).2 = k := by
      rw [termEquivWordProd_smul, htk_fst]
    rw [hΨ_eq (φ₁ • t_k), hΨ_eq (φ₂ • t_k), hproj_smul, hproj_smul] at hΨ_uv
    revert hΨ_uv; rw [hidx1, hidx2]; intro hΨ_uv
    have hquot_eq : (η k).quotMk (φ₁ • projTerm t_k) = (η k).quotMk (φ₂ • projTerm t_k) :=
      eq_of_heq (Sigma.mk.inj hΨ_uv).2
    have hηk_eq : η k = η_k := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hmid : η_k (φ₁ • projTerm t_k) (φ₂ • projTerm t_k) :=
      hηk_eq ▸ Congruence.quotMk_eq_iff.mp hquot_eq
    have hbase : η_k (Term.var ()) (projTerm t_k) :=
      le_spConGen_of_mem (p := (Term.var (), projTerm t_k)) (by simp [RkSet, R_k])
    rw [hu_eq, hv_eq]
    exact η_k.trans ((congruence_smul_closed_iff hη_kc φ₁).mpr hbase)
      (η_k.trans hmid (η_k.symm ((congruence_smul_closed_iff hη_kc φ₂).mpr hbase)))
  exact ⟨R_k, hη_kc, hη_kb,
    ⟨(congruenceQuotientEquivOfEq hEq.symm).comp
      (Congruence.quotientKerEquivOfSurjective (ψ k) (hψ_surj k)).symm⟩⟩

private theorem reduce_word_finset_step {F : Type u}
    {θ : (unaryLanguage F).Congruence ((unaryLanguage F).Term Unit)}
    (hc : IsClosedCongruence θ) (hb : IsBalancedCongruence θ)
    {S : Finset (FreeMonoid F)} (h1 : (1 : FreeMonoid F) ∉ S)
    (hS : spConGen (L := unaryLanguage F) (wordRelSet S) = θ)
    {φ ψ : FreeMonoid F} (hφS : φ ∈ S) (hψS : ψ ∈ S)
    (hlt : φ.toList.length < ψ.toList.length) :
    ∃ S' : Finset (FreeMonoid F),
      (1 : FreeMonoid F) ∉ S' ∧
      spConGen (L := unaryLanguage F) (wordRelSet S') = θ ∧
      wordSetWeight S' < wordSetWeight S := by
  classical
  have : IsSemiPeano (unaryLanguage F) θ.Quotient := (isSemiPeano_quotient_iff θ).mpr ⟨hc, hb⟩
  have hθφ : θ (Term.var ()) (φ • Term.var ()) := by
    rw [← hS]; exact le_spConGen_of_mem (p := (Term.var (), φ • Term.var ())) ⟨φ, hφS, rfl⟩
  have hθψ : θ (Term.var ()) (ψ • Term.var ()) := by
    rw [← hS]; exact le_spConGen_of_mem (p := (Term.var (), ψ • Term.var ())) ⟨ψ, hψS, rfl⟩
  have hqEq : φ • θ.quotMk (Term.var ()) = ψ • θ.quotMk (Term.var ()) := by
    rw [← hom_map_smul, ← hom_map_smul, Congruence.quotMk_eq_iff]
    exact θ.trans (θ.symm hθφ) hθψ
  obtain ⟨hpref, _⟩ := prefix_of_smul_eq hqEq hlt.le
  set χ := wordPrefixDiv φ ψ
  have hψ_mul : φ * χ = ψ := mul_wordPrefixDiv hpref
  have hχ_len : χ.toList.length = ψ.toList.length - φ.toList.length := length_wordPrefixDiv hpref
  have hχ_ne : χ ≠ 1 := fun hχ1 ↦ by
    have h0 : χ.toList.length = 0 := by rw [hχ1]; rfl
    omega
  have hφ_pos : 0 < φ.toList.length := List.length_pos_of_ne_nil fun hnil ↦ by
    have hφ1 : φ = 1 := FreeMonoid.ext hnil
    exact h1 (hφ1 ▸ hφS)
  let S' : Finset (FreeMonoid F) := insert χ (S.erase ψ)
  have h1' : (1 : FreeMonoid F) ∉ S' := by
    simp only [S', Finset.mem_insert, Finset.mem_erase, not_or, not_and]
    exact ⟨Ne.symm hχ_ne, fun _ h1S ↦ h1 h1S⟩
  have hθχ : θ (Term.var ()) (χ • Term.var ()) := by
    apply (congruence_smul_closed_iff hc φ).mp
    rw [← mul_smul_unary, hψ_mul]; exact θ.trans (θ.symm hθφ) hθψ
  have hS'_rel : ∀ q ∈ wordRelSet S', θ q.1 q.2 := by
    rintro _ ⟨w, hw, rfl⟩
    simp only [S', Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hw
    rcases hw with rfl | ⟨_, hwS⟩
    · exact hθχ
    · rw [← hS]; exact le_spConGen_of_mem (p := (Term.var (), w • Term.var ())) ⟨w, hwS, rfl⟩
  have hS'_eq : spConGen (L := unaryLanguage F) (wordRelSet S') = θ := by
    refine le_antisymm (spConGen_le hc hb hS'_rel) ?_
    rw [← hS]
    set η' := spConGen (L := unaryLanguage F) (wordRelSet S')
    have hη'c : IsClosedCongruence η' := isClosedCongruence_spConGen _
    have hη'b : IsBalancedCongruence η' := isBalancedCongruence_spConGen ⟨θ, hc, hb, hS'_rel⟩
    refine spConGen_le hη'c hη'b ?_
    rintro _ ⟨w, hwS, rfl⟩
    by_cases hwψ : w = ψ
    · subst hwψ
      have hφ_ne_ψ : φ ≠ w := fun hEq ↦ (hEq ▸ hlt).false
      have hη'φ : η' (Term.var ()) (φ • Term.var ()) :=
        le_spConGen_of_mem (p := (Term.var (), φ • Term.var ()))
          ⟨φ, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨hφ_ne_ψ, hφS⟩)), rfl⟩
      have hη'χ : η' (Term.var ()) (χ • Term.var ()) :=
        le_spConGen_of_mem (p := (Term.var (), χ • Term.var ()))
          ⟨χ, Finset.mem_coe.mpr (Finset.mem_insert_self χ _), rfl⟩
      have hη'mul : η' (φ • Term.var ()) (w • Term.var ()) := by
        rw [← hψ_mul, mul_smul_unary]; exact (congruence_smul_closed_iff hη'c φ).mpr hη'χ
      exact η'.trans hη'φ hη'mul
    · exact le_spConGen_of_mem (p := (Term.var (), w • Term.var ()))
        ⟨w, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hwψ, hwS⟩)), rfl⟩
  have hweight : wordSetWeight S' < wordSetWeight S := by
    have herase := Finset.sum_erase_add S (fun w ↦ w.toList.length) hψS
    change wordSetWeight (S.erase ψ) + ψ.toList.length = wordSetWeight S at herase
    by_cases hχ_mem : χ ∈ S.erase ψ
    · rw [show S' = S.erase ψ from Finset.insert_eq_of_mem hχ_mem]; omega
    · have hins : wordSetWeight S' = χ.toList.length + wordSetWeight (S.erase ψ) :=
        Finset.sum_insert hχ_mem
      omega
  exact ⟨S', h1', hS'_eq, hweight⟩

private theorem exists_peanoCong_of_oneGen_spConGen {F : Type u}
    (R₁ : Finset ((unaryLanguage F).Term Unit × (unaryLanguage F).Term Unit))
    (hc : IsClosedCongruence
      (spConGen (L := unaryLanguage F)
        (R₁ : Set ((unaryLanguage F).Term Unit × (unaryLanguage F).Term Unit))))
    (hb : IsBalancedCongruence
      (spConGen (L := unaryLanguage F)
        (R₁ : Set ((unaryLanguage F).Term Unit × (unaryLanguage F).Term Unit)))) :
    ∃ ω : FreeMonoid F,
      spConGen (L := unaryLanguage F)
        (R₁ : Set ((unaryLanguage F).Term Unit × (unaryLanguage F).Term Unit)) = peanoCong ω := by
  classical
  set θ := spConGen (L := unaryLanguage F)
    (R₁ : Set ((unaryLanguage F).Term Unit × (unaryLanguage F).Term Unit))
  have : IsSemiPeano (unaryLanguage F) θ.Quotient := (isSemiPeano_quotient_iff θ).mpr ⟨hc, hb⟩
  let normWord : (unaryLanguage F).Term Unit × (unaryLanguage F).Term Unit → FreeMonoid F :=
    fun p ↦
      let φ := (termEquivWordProd F Unit p.1).1
      let ψ := (termEquivWordProd F Unit p.2).1
      if φ.toList.length ≤ ψ.toList.length then wordPrefixDiv φ ψ else wordPrefixDiv ψ φ
  let S₀ : Finset (FreeMonoid F) := (R₁.image normWord).erase 1
  have h1_S₀ : (1 : FreeMonoid F) ∉ S₀ := Finset.notMem_erase 1 _
  have hnorm_rel : ∀ p ∈ R₁, θ (Term.var ()) (normWord p • Term.var ()) ∧
      ∀ η : (unaryLanguage F).Congruence ((unaryLanguage F).Term Unit),
        IsClosedCongruence η → η (Term.var ()) (normWord p • Term.var ()) → η p.1 p.2 := by
    intro p hp
    set φ := (termEquivWordProd F Unit p.1).1
    set ψ := (termEquivWordProd F Unit p.2).1
    have hp1 : p.1 = φ • Term.var () := term_unit_smul_var p.1
    have hp2 : p.2 = ψ • Term.var () := term_unit_smul_var p.2
    have hθp : θ (φ • Term.var ()) (ψ • Term.var ()) := by
      rw [← hp1, ← hp2]; exact le_spConGen_of_mem (Finset.mem_coe.mpr hp)
    have hqEq : φ • θ.quotMk (Term.var ()) = ψ • θ.quotMk (Term.var ()) := by
      rw [← hom_map_smul, ← hom_map_smul, Congruence.quotMk_eq_iff]; exact hθp
    by_cases hle : φ.toList.length ≤ ψ.toList.length
    · have hnw : normWord p = wordPrefixDiv φ ψ := ite_eq_left_iff.mpr fun h ↦ absurd hle h
      obtain ⟨hpref, _⟩ := prefix_of_smul_eq hqEq hle
      have hmul : φ * normWord p = ψ := hnw ▸ mul_wordPrefixDiv hpref
      refine ⟨(congruence_smul_closed_iff hc φ).mp (by rw [← mul_smul_unary, hmul]; exact hθp),
        fun η hηc hη ↦ ?_⟩
      rw [hp1, hp2, ← hmul, mul_smul_unary]
      exact (congruence_smul_closed_iff hηc φ).mpr hη
    · have hnw : normWord p = wordPrefixDiv ψ φ := ite_eq_right_iff.mpr fun h ↦ absurd h hle
      obtain ⟨hpref, _⟩ := prefix_of_smul_eq hqEq.symm (le_of_not_ge hle)
      have hmul : ψ * normWord p = φ := hnw ▸ mul_wordPrefixDiv hpref
      refine ⟨(congruence_smul_closed_iff hc ψ).mp
          (by rw [← mul_smul_unary, hmul]; exact θ.symm hθp),
        fun η hηc hη ↦ ?_⟩
      rw [hp1, hp2, ← hmul, mul_smul_unary]
      exact η.symm ((congruence_smul_closed_iff hηc ψ).mpr hη)
  have hS₀_le : ∀ q ∈ wordRelSet S₀, θ q.1 q.2 := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase (Finset.mem_coe.mp hw))
    exact (hnorm_rel p hp).1
  have hS₀_eq : spConGen (L := unaryLanguage F) (wordRelSet S₀) = θ := by
    refine le_antisymm (spConGen_le hc hb hS₀_le) ?_
    set η := spConGen (L := unaryLanguage F) (wordRelSet S₀)
    have hηc : IsClosedCongruence η := isClosedCongruence_spConGen _
    have hηb : IsBalancedCongruence η := isBalancedCongruence_spConGen ⟨θ, hc, hb, hS₀_le⟩
    refine spConGen_le hηc hηb fun p hp ↦ (hnorm_rel p (Finset.mem_coe.mp hp)).2 η hηc ?_
    by_cases hnw1 : normWord p = 1
    · rw [hnw1, one_smul_unary]; exact η.refl _
    · exact le_spConGen_of_mem (p := (Term.var (), normWord p • Term.var ()))
        ⟨normWord p, Finset.mem_coe.mpr (Finset.mem_erase.mpr
          ⟨hnw1, Finset.mem_image_of_mem normWord (Finset.mem_coe.mp hp)⟩), rfl⟩
  suffices ∀ (W : ℕ) (S : Finset (FreeMonoid F)),
      wordSetWeight S = W → (1 : FreeMonoid F) ∉ S →
      spConGen (L := unaryLanguage F) (wordRelSet S) = θ →
      ∃ ω : FreeMonoid F, θ = peanoCong ω from
    this (wordSetWeight S₀) S₀ rfl h1_S₀ hS₀_eq
  intro W
  induction W using Nat.strong_induction_on with
  | ind W ih =>
    intro S hW h1S hSeq
    rcases le_or_gt S.card 1 with hcard | hcard
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1c
      · rw [Finset.card_eq_zero.mp h0] at hSeq
        have hrel_emp : wordRelSet (∅ : Finset (FreeMonoid F)) = ∅ := by simp [wordRelSet]
        rw [hrel_emp, spConGen_empty_term] at hSeq
        exact ⟨1, hSeq.symm.trans (peanoCong_one_eq_bot F).symm⟩
      · obtain ⟨ω, rfl⟩ := Finset.card_eq_one.mp h1c
        have hrel_sing : wordRelSet {ω} = peanoRel ω := by ext p; simp [wordRelSet]
        rw [hrel_sing, ← peanoCong_def] at hSeq
        exact ⟨ω, hSeq.symm⟩
    · obtain ⟨φ, hφS, ψ, hψS, hne⟩ := Finset.one_lt_card.mp hcard
      have hlen_ne : φ.toList.length ≠ ψ.toList.length := fun hlen ↦ by
        have hθφ : θ (Term.var ()) (φ • Term.var ()) := by
          rw [← hSeq]
          exact le_spConGen_of_mem (p := (Term.var (), φ • Term.var ())) ⟨φ, hφS, rfl⟩
        have hθψ : θ (Term.var ()) (ψ • Term.var ()) := by
          rw [← hSeq]
          exact le_spConGen_of_mem (p := (Term.var (), ψ • Term.var ())) ⟨ψ, hψS, rfl⟩
        have hqEq : φ • θ.quotMk (Term.var ()) = ψ • θ.quotMk (Term.var ()) := by
          rw [← hom_map_smul, ← hom_map_smul, Congruence.quotMk_eq_iff]
          exact θ.trans (θ.symm hθφ) hθψ
        exact hne (smul_eq_smul_of_length_eq hqEq hlen).1
      rcases lt_or_gt_of_ne hlen_ne with hlt | hgt
      · obtain ⟨S', h1S', hS'eq, hltW⟩ := reduce_word_finset_step hc hb h1S hSeq hφS hψS hlt
        exact ih (wordSetWeight S') (hW ▸ hltW) S' rfl h1S' hS'eq
      · obtain ⟨S', h1S', hS'eq, hltW⟩ := reduce_word_finset_step hc hb h1S hSeq hψS hφS hgt
        exact ih (wordSetWeight S') (hW ▸ hltW) S' rfl h1S' hS'eq

private def unitSigmaEquiv {F : Type u} (U : Type w) [(unaryLanguage F).Structure U] :
    U ≃[unaryLanguage F] (Σ _ : Unit, U) where
  toFun u := ⟨(), u⟩
  invFun p := p.2
  left_inv _ := rfl
  right_inv := fun ⟨⟨⟩, _⟩ ↦ rfl
  map_fun' {n} f v := by
    rcases n with _ | _ | n
    · exact PEmpty.elim f
    · rw [funMap_unaryLanguage_eq (F := F) (U := U) f v,
        funMap_unaryLanguage_eq (F := F) (U := Σ _ : Unit, U) f]
      rfl
    · exact PEmpty.elim f
  map_rel' r _ := PEmpty.elim r

/-- Every cyclic and finitely presented unary semi-Peano algebra is isomorphic to
`PeanoQuotient F ω` for some word `ω : FreeMonoid F`. -/
theorem exists_peanoQuotient_iso_of_cyclic_finitelyPresented
    {F : Type u} {U : Type w} [(unaryLanguage F).Structure U]
    [IsSemiPeano (unaryLanguage F) U]
    (hcyc : IsCyclicUnary (F := F) U)
    (hfp : IsFinitelyPresentedSP (unaryLanguage F) U) :
    ∃ ω : FreeMonoid F, Nonempty (U ≃[unaryLanguage F] PeanoQuotient F ω) := by
  have hfp_sig : IsFinitelyPresentedSP (unaryLanguage F) (Σ _ : Unit, U) :=
    hfp.of_equiv (unitSigmaEquiv U)
  obtain ⟨R₁, hc, hb, ⟨e⟩⟩ :=
    exists_oneGen_presentation_sigma_factor (U := fun _ : Unit ↦ U) (fun _ ↦ hcyc) hfp_sig ()
  obtain ⟨ω, hω⟩ := exists_peanoCong_of_oneGen_spConGen R₁ hc hb
  exact ⟨ω, ⟨(congruenceQuotientEquivOfEq hω).comp e⟩⟩

end CyclicWeightReduction

/-! ### Classification of Finitely Presented Unary Semi-Peano Algebras -/

section Classification

/-- Every finitely presented unary semi-Peano algebra possesses a finite generating set. -/
theorem exists_finite_generatingSet_of_isFinitelyPresentedSP {F : Type u} {U : Type w}
    [(unaryLanguage F).Structure U] (hfp : IsFinitelyPresentedSP (unaryLanguage F) U) :
    ∃ A : Set U, A.Finite ∧ IsGeneratingSet (unaryLanguage F) A := by
  obtain ⟨m, R, _, _, ⟨e⟩⟩ := (isFinitelyPresentedSP_iff_spConGen (unaryLanguage F) U).mp hfp
  set θ := spConGen (L := unaryLanguage F)
    (R : Set ((unaryLanguage F).Term (Fin m) × (unaryLanguage F).Term (Fin m)))
  let g : Fin m → U := fun i ↦ e.symm (θ.quotMk (Term.var i))
  refine ⟨Set.range g, Set.finite_range g, ?_⟩
  rw [isGeneratingSet_iff]
  ext u
  simp only [Substructure.mem_top, iff_true, mem_closure_unary_iff]
  obtain ⟨t, ht⟩ := θ.quotMk_surjective (e u)
  have ht_eq : t = (termEquivWordProd F (Fin m) t).1 •
      Term.var (termEquivWordProd F (Fin m) t).2 := term_eq_smul_var t
  refine ⟨g (termEquivWordProd F (Fin m) t).2, ⟨(termEquivWordProd F (Fin m) t).2, rfl⟩,
    (termEquivWordProd F (Fin m) t).1, ?_⟩
  change (termEquivWordProd F (Fin m) t).1 •
    e.symm.toHom (θ.quotMk (Term.var (termEquivWordProd F (Fin m) t).2)) = u
  rw [← hom_map_smul, ← hom_map_smul, ← ht_eq, ht]
  exact e.symm_apply_apply u

/-- Every finitely presented unary semi-Peano algebra has a well-defined finite semi-Peano rank. -/
theorem exists_hasUnarySPRank_of_isFinitelyPresentedSP {F : Type u} {U : Type w}
    [(unaryLanguage F).Structure U] (hfp : IsFinitelyPresentedSP (unaryLanguage F) U) :
    ∃ n : ℕ, HasUnarySPRank F U n := by
  obtain ⟨A, hfin, hgen⟩ := exists_finite_generatingSet_of_isFinitelyPresentedSP hfp
  obtain ⟨B, _, hBfin, hBmin⟩ := exists_minimalGeneratingSet_subset_of_finite hfin hgen
  exact ⟨B.ncard, hasUnarySPRank_iff_ncard.mpr ⟨B, hBfin, hBmin, rfl⟩⟩

/-- Finite `n`-fold coproduct `Σ i : Fin n, PeanoQuotient F (ω i)` of cyclic unary semi-Peano
presentations. -/
abbrev PeanoCoprod (F : Type u) {n : ℕ} (ω : Fin n → FreeMonoid F) : Type u :=
  Σ i : Fin n, PeanoQuotient F (ω i)

/-- Definitional unfolding of `PeanoCoprod`. -/
theorem peanoCoprod_def (F : Type u) {n : ℕ} (ω : Fin n → FreeMonoid F) :
    PeanoCoprod F ω = (Σ i : Fin n, PeanoQuotient F (ω i)) := by rfl

private def finTwoCoprodToSum {F : Type u} (ω : Fin 2 → FreeMonoid F) :
    PeanoCoprod F ω → PeanoQuotient F (ω 0) ⊕ PeanoQuotient F (ω 1)
  | ⟨⟨0, _⟩, x⟩ => Sum.inl x
  | ⟨⟨1, _⟩, y⟩ => Sum.inr y
  | ⟨⟨_ + 2, hi⟩, _⟩ => absurd hi (by omega)

/-- Canonical isomorphism identifying a two-factor `PeanoCoprod F ω` with the binary coproduct
`PeanoQuotient F (ω 0) ⊕ PeanoQuotient F (ω 1)`. -/
def peanoCoprodTwoEquivSum (F : Type u) (ω : Fin 2 → FreeMonoid F) :
    PeanoCoprod F ω ≃[unaryLanguage F] PeanoQuotient F (ω 0) ⊕ PeanoQuotient F (ω 1) where
  toFun := finTwoCoprodToSum ω
  invFun
    | Sum.inl x => ⟨0, x⟩
    | Sum.inr y => ⟨1, y⟩
  left_inv := fun ⟨⟨i, hi⟩, _⟩ ↦ by rcases i with _ | _ | _ <;> first | rfl | omega
  right_inv := fun p ↦ by rcases p with x | y <;> rfl
  map_fun' {k} f v := by
    obtain rfl := unary_arity_eq_one f
    change F at f
    rw [funMap_unaryLanguage_eq (U := PeanoCoprod F ω) f v,
      funMap_unaryLanguage_eq (U := PeanoQuotient F (ω 0) ⊕ PeanoQuotient F (ω 1)) f,
      Function.comp_apply]
    rcases v 0 with ⟨⟨_ | _ | _, hi⟩, x⟩
    · simp [finTwoCoprodToSum]
    · simp [finTwoCoprodToSum]
    · omega
  map_rel' r _ := PEmpty.elim r

/-- Every `PeanoCoprod F ω` on `Fin n` has semi-Peano rank `n`. -/
theorem hasUnarySPRank_peanoCoprod (F : Type u) {n : ℕ} (ω : Fin n → FreeMonoid F) :
    HasUnarySPRank F (PeanoCoprod F ω) n := by
  rw [hasUnarySPRank_iff]
  let g : Fin n → PeanoCoprod F ω := fun i ↦ ⟨i, peanoGen F (ω i)⟩
  have hg_inj : Function.Injective g := fun _ _ h ↦ congrArg Sigma.fst h
  let A : Set (PeanoCoprod F ω) := Set.range g
  have hgen : IsGeneratingSet (unaryLanguage F) A := by
    rw [isGeneratingSet_iff]
    ext ⟨i, x⟩
    simp only [Substructure.mem_top, iff_true, mem_closure_unary_iff]
    obtain ⟨φ, rfl⟩ := exists_smul_peanoGen x
    exact ⟨g i, ⟨i, rfl⟩, φ,
      smul_sigmaMk (U := fun k ↦ PeanoQuotient F (ω k)) φ i (peanoGen F (ω i))⟩
  have hmin : IsMinimalGeneratingSet (unaryLanguage F) A := by
    rw [isMinimalGeneratingSet_iff_notMem_closure_diff]
    refine ⟨hgen, ?_⟩
    rintro _ ⟨i, rfl⟩ hmem
    obtain ⟨_, ⟨⟨j, rfl⟩, hne⟩, φ, hφ⟩ := (mem_closure_unary_iff _ (g i)).mp hmem
    have hij : j = i := congrArg Sigma.fst
      ((smul_sigmaMk (U := fun k ↦ PeanoQuotient F (ω k)) φ j (peanoGen F (ω j))).symm.trans hφ)
    exact hne (congrArg g hij)
  exact ⟨A, hmin, ⟨(Equiv.ofInjective g hg_inj).symm⟩⟩

/-- Every `PeanoCoprod F ω` on `Fin n` is a finitely presented unary semi-Peano algebra. -/
theorem isFinitelyPresentedSP_peanoCoprod (F : Type u) {n : ℕ} (ω : Fin n → FreeMonoid F) :
    IsFinitelyPresentedSP (unaryLanguage F) (PeanoCoprod F ω) := by
  classical
  rw [isFinitelyPresentedSP_iff_spConGen]
  let R : Finset ((unaryLanguage F).Term (Fin n) × (unaryLanguage F).Term (Fin n)) :=
    Finset.univ.image fun i : Fin n ↦ (Term.var i, ω i • Term.var i)
  let Rset : Set ((unaryLanguage F).Term (Fin n) × (unaryLanguage F).Term (Fin n)) := R
  let Ψ : (unaryLanguage F).Term (Fin n) →[unaryLanguage F] PeanoCoprod F ω :=
    Term.evalHom fun i ↦ ⟨i, peanoGen F (ω i)⟩
  have hΨ_surj : Function.Surjective Ψ := fun ⟨i, x⟩ ↦ by
    obtain ⟨φ, rfl⟩ := exists_smul_peanoGen x
    refine ⟨φ • Term.var i, ?_⟩
    rw [hom_map_smul, Term.evalHom_var, smul_sigmaMk]
  obtain ⟨hc, hb⟩ := (isSemiPeano_of_surjective_iff hΨ_surj).mp inferInstance
  have hR_ker : ∀ p ∈ Rset, Congruence.ker Ψ p.1 p.2 := by
    intro p hp
    simp only [Rset, R, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hp
    obtain ⟨i, rfl⟩ := hp
    rw [Congruence.ker_rel, hom_map_smul, Term.evalHom_var, smul_sigmaMk, peanoQuotient_rel]
  have hEq : spConGen (L := unaryLanguage F) Rset = Congruence.ker Ψ := by
    refine le_antisymm (spConGen_le hc hb hR_ker) fun s₁ s₂ hs ↦ ?_
    set η := spConGen (L := unaryLanguage F) Rset
    have hηc : IsClosedCongruence η := isClosedCongruence_spConGen _
    have hηb : IsBalancedCongruence η :=
      isBalancedCongruence_spConGen ⟨Congruence.ker Ψ, hc, hb, hR_ker⟩
    set p₁ := termEquivWordProd F (Fin n) s₁
    set p₂ := termEquivWordProd F (Fin n) s₂
    have hs₁ : s₁ = p₁.1 • Term.var p₁.2 := term_eq_smul_var s₁
    have hs₂ : s₂ = p₂.1 • Term.var p₂.2 := term_eq_smul_var s₂
    have hΨ12 : Ψ s₁ = Ψ s₂ := (Congruence.ker_rel Ψ).mp hs
    rw [hs₁, hs₂, hom_map_smul, hom_map_smul, Term.evalHom_var, Term.evalHom_var,
      smul_sigmaMk, smul_sigmaMk] at hΨ12
    have hij : p₁.2 = p₂.2 := congrArg Sigma.fst hΨ12
    set i := p₁.2
    have hfib : p₁.1 • peanoGen F (ω i) = p₂.1 • peanoGen F (ω i) := by
      revert hΨ12
      change (⟨i, p₁.1 • peanoGen F (ω i)⟩ : PeanoCoprod F ω) =
        ⟨p₂.2, p₂.1 • peanoGen F (ω p₂.2)⟩ → _
      rw [← hij]
      exact fun h ↦ eq_of_heq (Sigma.mk.inj h).2
    have hpcong : peanoCong (ω i) (p₁.1 • Term.var ()) (p₂.1 • Term.var ()) := by
      rw [← peanoQuotMk_eq_iff, peanoQuotMk_smul, peanoQuotMk_smul, peanoQuotMk_var]; exact hfib
    let ι_i : (unaryLanguage F).Term Unit →[unaryLanguage F] (unaryLanguage F).Term (Fin n) :=
      Term.evalHom fun _ ↦ Term.var i
    have hpeano_le : peanoCong (ω i) ≤ η.comap ι_i := by
      rw [peanoCong_def]
      refine spConGen_le (isClosedCongruence_comap ι_i hηc) (isBalancedCongruence_comap ι_i hηb) ?_
      intro q hq; rw [mem_peanoRel_iff] at hq; subst hq
      rw [Congruence.comap_rel, hom_map_smul, Term.evalHom_var]
      exact le_spConGen_of_mem (p := (Term.var i, ω i • Term.var i)) (by simp [Rset, R])
    have hcomap := hpeano_le hpcong
    rw [Congruence.comap_rel, hom_map_smul, hom_map_smul, Term.evalHom_var] at hcomap
    rw [hs₁, hs₂, ← hij]; exact hcomap
  exact ⟨n, R, hEq ▸ hc, hEq ▸ hb,
    ⟨(congruenceQuotientEquivOfEq hEq.symm).comp
      (Congruence.quotientKerEquivOfSurjective Ψ hΨ_surj).symm⟩⟩

private def sigmaReindexEquiv {F : Type u} {J : Type w} {K : Type w'}
    (e : J ≃ K) (V : K → Type*) [∀ k, (unaryLanguage F).Structure (V k)] :
    (Σ j : J, V (e j)) ≃[unaryLanguage F] (Σ k : K, V k) where
  toFun p := ⟨e p.1, p.2⟩
  invFun q := ⟨e.symm q.1, (e.apply_symm_apply q.1).symm ▸ q.2⟩
  left_inv := fun ⟨j, _⟩ ↦ Sigma.ext (e.symm_apply_apply j) (by simp)
  right_inv := fun ⟨k, _⟩ ↦ Sigma.ext (e.apply_symm_apply k) (by simp)
  map_fun' {n} f v := by
    obtain rfl := unary_arity_eq_one f
    change F at f
    rw [funMap_unaryLanguage_eq (U := Σ j : J, V (e j)) f v,
      funMap_unaryLanguage_eq (U := Σ k : K, V k) f, Function.comp_apply]
    rcases v 0 with ⟨j, x⟩
    rfl
  map_rel' r _ := PEmpty.elim r

private def sigmaCongrRightEquiv {F : Type u} {J : Type*} {U : J → Type*} {V : J → Type*}
    [∀ j, (unaryLanguage F).Structure (U j)] [∀ j, (unaryLanguage F).Structure (V j)]
    (e : ∀ j, U j ≃[unaryLanguage F] V j) :
    (Σ j : J, U j) ≃[unaryLanguage F] (Σ j : J, V j) where
  toFun p := ⟨p.1, e p.1 p.2⟩
  invFun q := ⟨q.1, (e q.1).symm q.2⟩
  left_inv := fun ⟨j, x⟩ ↦ Sigma.ext rfl (heq_of_eq ((e j).symm_apply_apply x))
  right_inv := fun ⟨j, y⟩ ↦ Sigma.ext rfl (heq_of_eq ((e j).apply_symm_apply y))
  map_fun' {n} f v := by
    obtain rfl := unary_arity_eq_one f
    change F at f
    rw [funMap_unaryLanguage_eq (U := Σ j : J, U j) f v,
      funMap_unaryLanguage_eq (U := Σ j : J, V j) f, Function.comp_apply]
    rcases v 0 with ⟨j, x⟩
    simp only [unaryOp_sigmaMk]
    exact congrArg (Sigma.mk j) (hom_map_unaryOp (e j).toHom f x)
  map_rel' r _ := PEmpty.elim r

/-- Every finitely presented unary semi-Peano algebra of rank `n` is isomorphic to a finite
coproduct `PeanoCoprod F ω = Σ i : Fin n, PeanoQuotient F (ω i)` for `n` words
`ω : Fin n → FreeMonoid F`. -/
theorem exists_peanoCoprod_iso {F : Type u} {U : Type w} [(unaryLanguage F).Structure U]
    (hfp : IsFinitelyPresentedSP (unaryLanguage F) U)
    {n : ℕ} (hrank : HasUnarySPRank F U n) :
    ∃ ω : Fin n → FreeMonoid F, Nonempty (U ≃[unaryLanguage F] PeanoCoprod F ω) := by
  have : IsSemiPeano (unaryLanguage F) U := isSemiPeano_of_isFinitelyPresentedSP hfp
  obtain ⟨A, hA, ⟨eA⟩⟩ := hasUnarySPRank_iff.mp hrank
  let V : Fin n → Type w := fun i ↦ cyclicSubalgebra (F := F) (eA.symm i).1
  have hU_equiv : U ≃[unaryLanguage F] Σ i : Fin n, V i :=
    (sigmaReindexEquiv eA.symm fun a : A ↦ cyclicSubalgebra (F := F) a.1).symm.comp
      (minimalGenCoprodEquiv hA).symm
  have hfp_sigma : IsFinitelyPresentedSP (unaryLanguage F) (Σ i : Fin n, V i) :=
    hfp.of_equiv hU_equiv
  have hcyc_V : ∀ i : Fin n, IsCyclicUnary (F := F) (V i) :=
    fun i ↦ isCyclicUnary_cyclicSubalgebra (eA.symm i).1
  have hex : ∀ i : Fin n,
      ∃ ω_i : FreeMonoid F, Nonempty (V i ≃[unaryLanguage F] PeanoQuotient F ω_i) := fun i ↦ by
    obtain ⟨R_i, hc_i, hb_i, ⟨e_i⟩⟩ := exists_oneGen_presentation_sigma_factor hcyc_V hfp_sigma i
    obtain ⟨ω_i, hω_i⟩ := exists_peanoCong_of_oneGen_spConGen R_i hc_i hb_i
    exact ⟨ω_i, ⟨(congruenceQuotientEquivOfEq hω_i).comp e_i⟩⟩
  choose ω hω using hex
  exact ⟨ω, ⟨(sigmaCongrRightEquiv fun i ↦ (hω i).some).comp hU_equiv⟩⟩

/-- Every finitely presented unary semi-Peano algebra has a finite rank `n` and is isomorphic to
`PeanoCoprod F ω` for some `ω : Fin n → FreeMonoid F`. -/
theorem exists_rank_and_peanoCoprod_iso {F : Type u} {U : Type w} [(unaryLanguage F).Structure U]
    (hfp : IsFinitelyPresentedSP (unaryLanguage F) U) :
    ∃ (n : ℕ) (ω : Fin n → FreeMonoid F),
      HasUnarySPRank F U n ∧ Nonempty (U ≃[unaryLanguage F] PeanoCoprod F ω) := by
  obtain ⟨n, hrank⟩ := exists_hasUnarySPRank_of_isFinitelyPresentedSP hfp
  obtain ⟨ω, hω⟩ := exists_peanoCoprod_iso hfp hrank
  exact ⟨n, ω, hrank, hω⟩

private theorem peanoCoprod_hom_fst {F : Type u} {n m : ℕ}
    {ω : Fin n → FreeMonoid F} {ω' : Fin m → FreeMonoid F}
    (Ψ : PeanoCoprod F ω →[unaryLanguage F] PeanoCoprod F ω')
    (i : Fin n) (x : PeanoQuotient F (ω i)) :
    (Ψ ⟨i, x⟩).1 = (Ψ ⟨i, peanoGen F (ω i)⟩).1 := by
  obtain ⟨φ, rfl⟩ := exists_smul_peanoGen x
  have h1 : (⟨i, φ • peanoGen F (ω i)⟩ : PeanoCoprod F ω) = φ • ⟨i, peanoGen F (ω i)⟩ :=
    (smul_sigmaMk (U := fun k ↦ PeanoQuotient F (ω k)) φ i (peanoGen F (ω i))).symm
  rw [h1, hom_map_smul]
  rcases h0 : Ψ ⟨i, peanoGen F (ω i)⟩ with ⟨j, b⟩
  rw [smul_sigmaMk (U := fun k ↦ PeanoQuotient F (ω' k))]

private def peanoCoprodFiberHom {F : Type u} {n m : ℕ}
    {ω : Fin n → FreeMonoid F} {ω' : Fin m → FreeMonoid F}
    (Ψ : PeanoCoprod F ω →[unaryLanguage F] PeanoCoprod F ω')
    (i : Fin n) (j : Fin m) (b : PeanoQuotient F (ω' j))
    (hb : Ψ ⟨i, peanoGen F (ω i)⟩ = ⟨j, b⟩) :
    { ψ : PeanoQuotient F (ω i) →[unaryLanguage F] PeanoQuotient F (ω' j) //
      ∀ x, Ψ ⟨i, x⟩ = ⟨j, ψ x⟩ } := by
  have hfix : ω i • b = b := by
    have h : (⟨j, ω i • b⟩ : PeanoCoprod F ω') = ⟨j, b⟩ := by
      rw [← smul_sigmaMk (U := fun k ↦ PeanoQuotient F (ω' k)), ← hb, ← hom_map_smul Ψ,
        smul_sigmaMk (U := fun k ↦ PeanoQuotient F (ω k)), peanoQuotient_rel]
    exact eq_of_heq (Sigma.mk.inj h).2
  let ψ := peanoQuotientLift b hfix
  have hcomp : Ψ.comp (sigmaCoprodInHom _ i) = (sigmaCoprodInHom _ j).comp ψ :=
    peanoQuotient_hom_ext (by
      change Ψ ⟨i, peanoGen F (ω i)⟩ = ⟨j, ψ (peanoGen F (ω i))⟩
      rw [peanoQuotientLift_peanoGen]; exact hb)
  exact ⟨ψ, fun x ↦ DFunLike.congr_fun hcomp x⟩

/-- Two finite coproducts `PeanoCoprod F ω` and `PeanoCoprod F ω'` are isomorphic if and only if
there is a bijection `σ : Fin n ≃ Fin m` between their index sets such that `ω i` and `ω' (σ i)`
are conjugate words for every `i : Fin n`. -/
theorem peanoCoprod_iso_iff {F : Type u} {n m : ℕ}
    {ω : Fin n → FreeMonoid F} {ω' : Fin m → FreeMonoid F} :
    Nonempty (PeanoCoprod F ω ≃[unaryLanguage F] PeanoCoprod F ω') ↔
      ∃ σ : Fin n ≃ Fin m, ∀ i : Fin n, WordConjugate (ω i) (ω' (σ i)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨Φ⟩
    let σFun : Fin n → Fin m := fun i ↦ (Φ.toHom ⟨i, peanoGen F (ω i)⟩).1
    let τFun : Fin m → Fin n := fun j ↦ (Φ.symm.toHom ⟨j, peanoGen F (ω' j)⟩).1
    have hleft_idx : Function.LeftInverse τFun σFun := fun i ↦ by
      have h := peanoCoprod_hom_fst Φ.symm.toHom (σFun i) (Φ.toHom ⟨i, peanoGen F (ω i)⟩).2
      have heta : (⟨σFun i, (Φ.toHom ⟨i, peanoGen F (ω i)⟩).2⟩ : PeanoCoprod F ω') =
          Φ ⟨i, peanoGen F (ω i)⟩ := Sigma.eta _
      change (Φ.symm _).1 = τFun (σFun i) at h
      rw [heta, Φ.symm_apply_apply] at h; exact h.symm
    have hright_idx : Function.RightInverse τFun σFun := fun j ↦ by
      have h := peanoCoprod_hom_fst Φ.toHom (τFun j) (Φ.symm.toHom ⟨j, peanoGen F (ω' j)⟩).2
      have heta : (⟨τFun j, (Φ.symm.toHom ⟨j, peanoGen F (ω' j)⟩).2⟩ : PeanoCoprod F ω) =
          Φ.symm ⟨j, peanoGen F (ω' j)⟩ := Sigma.eta _
      change (Φ _).1 = σFun (τFun j) at h
      rw [heta, Φ.apply_symm_apply] at h; exact h.symm
    let σ : Fin n ≃ Fin m := ⟨σFun, τFun, hleft_idx, hright_idx⟩
    refine ⟨σ, fun i ↦ peanoQuotient_iso_iff_wordConjugate.mp ?_⟩
    obtain ⟨ψ_i, hψ_spec⟩ := peanoCoprodFiberHom Φ.toHom i (σ i)
      (Φ.toHom ⟨i, peanoGen F (ω i)⟩).2 (Sigma.eta _).symm
    let a_raw : PeanoQuotient F (ω (τFun (σ i))) :=
      (Φ.symm.toHom ⟨σ i, peanoGen F (ω' (σ i))⟩).2
    let a_i : PeanoQuotient F (ω i) := hleft_idx i ▸ a_raw
    have ha_eta : Φ.symm.toHom ⟨σ i, peanoGen F (ω' (σ i))⟩ = ⟨i, a_i⟩ := by
      have h0 : Φ.symm.toHom ⟨σ i, peanoGen F (ω' (σ i))⟩ = ⟨τFun (σ i), a_raw⟩ :=
        (Sigma.eta _).symm
      rw [h0]; refine Sigma.ext (hleft_idx i) ?_; simp [a_i]
    obtain ⟨χ_i, hχ_spec⟩ := peanoCoprodFiberHom Φ.symm.toHom (σ i) i a_i ha_eta
    refine ⟨{
      toFun := ψ_i
      invFun := χ_i
      left_inv := fun x ↦ by
        have h : (⟨i, χ_i (ψ_i x)⟩ : PeanoCoprod F ω) = ⟨i, x⟩ := by
          rw [← hχ_spec, ← hψ_spec]; exact Φ.symm_apply_apply ⟨i, x⟩
        exact eq_of_heq (Sigma.mk.inj h).2
      right_inv := fun y ↦ by
        have h : (⟨σ i, ψ_i (χ_i y)⟩ : PeanoCoprod F ω') = ⟨σ i, y⟩ := by
          rw [← hψ_spec, ← hχ_spec]; exact Φ.apply_symm_apply ⟨σ i, y⟩
        exact eq_of_heq (Sigma.mk.inj h).2
      map_fun' := ψ_i.map_fun
      map_rel' := fun r _ ↦ PEmpty.elim r }⟩
  · rintro ⟨σ, hconj⟩
    let e : ∀ i : Fin n, PeanoQuotient F (ω i) ≃[unaryLanguage F] PeanoQuotient F (ω' (σ i)) :=
      fun i ↦ (peanoQuotient_iso_iff_wordConjugate.mpr (hconj i)).some
    exact ⟨(sigmaReindexEquiv σ fun j ↦ PeanoQuotient F (ω' j)).comp (sigmaCongrRightEquiv e)⟩

/-- Complete classification theorem for finitely presented unary semi-Peano algebras of rank `n`:
`U` is isomorphic to `PeanoCoprod F ω` for `n` words `ω : Fin n → FreeMonoid F`, and any two such
presentations of `U` agree up to a permutation of factors and conjugation of the defining words. -/
theorem finitelyPresented_unary_semiPeano_classification
    {F : Type u} {U : Type w} [(unaryLanguage F).Structure U]
    (hfp : IsFinitelyPresentedSP (unaryLanguage F) U)
    {n : ℕ} (hrank : HasUnarySPRank F U n) :
    (∃ ω : Fin n → FreeMonoid F, Nonempty (U ≃[unaryLanguage F] PeanoCoprod F ω)) ∧
      ∀ {m : ℕ} (ω : Fin n → FreeMonoid F) (ω' : Fin m → FreeMonoid F),
        Nonempty (U ≃[unaryLanguage F] PeanoCoprod F ω) →
        Nonempty (U ≃[unaryLanguage F] PeanoCoprod F ω') →
        ∃ σ : Fin n ≃ Fin m, ∀ i : Fin n, WordConjugate (ω i) (ω' (σ i)) :=
  ⟨exists_peanoCoprod_iso hfp hrank, fun _ _ ⟨e₁⟩ ⟨e₂⟩ ↦
    peanoCoprod_iso_iff.mp ⟨e₂.comp e₁.symm⟩⟩

end Classification

end Papers.arxiv_2306_12429
