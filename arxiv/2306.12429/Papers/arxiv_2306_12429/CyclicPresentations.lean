module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "On semi-Peano algebras",
   arXiv:2306.12429 (v1), https://arxiv.org/abs/2306.12429. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12429.Basic
public import Papers.arxiv_2306_12429.UnaryAndCongruences

import Mathlib.Tactic.Linarith

/-!
# Congruential Characterizations and Cyclic Unary Semi-Peano Presentations

This module formalizes the congruence characterization of semi-Peano homomorphic images and
quotients, the freeness of term algebras in the class of semi-Peano algebras, the prefix
cancellation law for word actions on unary semi-Peano algebras, the cyclic unary semi-Peano
algebras `PeanoQuotient F ω`, their stabilizer and fixed-point word structure, and the
classification of isomorphisms `PeanoQuotient F ω ≃[unaryLanguage F] PeanoQuotient F ω'` by word
conjugacy in `FreeMonoid F`, following Carles Cardó's *"On semi-Peano algebras"*
(`arXiv:2306.12429v1`), proved in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_12429.isSemiPeano_quotient_iff`,
  `Papers.arxiv_2306_12429.isSemiPeano_of_surjective_iff`,
  `Papers.arxiv_2306_12429.isSemiPeano_range_iff`,
  `Papers.arxiv_2306_12429.term_free_for_semiPeano`,
  `Papers.arxiv_2306_12429.equiv_term_of_spFree`,
  `Papers.arxiv_2306_12429.exists_quotient_equiv_of_isSemiPeano`: congruence characterization of
  semi-Peano quotients and homomorphic images, universal mapping property and characterization of
  `SP`-free structures as absolutely free term algebras, and quotient representations of
  semi-Peano structures.
- `Papers.arxiv_2306_12429.prefix_of_smul_eq`,
  `Papers.arxiv_2306_12429.smul_eq_smul_iff_of_le`,
  `Papers.arxiv_2306_12429.smul_eq_smul_of_length_eq`: prefix division law for equal word
  orbit elements in a unary semi-Peano algebra.
- `Papers.arxiv_2306_12429.peanoRel`, `Papers.arxiv_2306_12429.peanoCong`,
  `Papers.arxiv_2306_12429.PeanoQuotient`, `Papers.arxiv_2306_12429.peanoQuotMk`,
  `Papers.arxiv_2306_12429.peanoGen`, `Papers.arxiv_2306_12429.peanoCong_smul_var_iff`,
  `Papers.arxiv_2306_12429.peanoQuotientOneEquivTerm`,
  `Papers.arxiv_2306_12429.peanoQuotientLift`: cyclic unary semi-Peano presentation
  `PeanoQuotient F ω`, explicit word-power characterization of `peanoCong ω`, identification of
  `PeanoQuotient F 1` with the free unary term algebra, semi-Peano and finite-presentation
  properties, and universal lifting property.
- `Papers.arxiv_2306_12429.smul_peanoGen_eq_self`,
  `Papers.arxiv_2306_12429.smul_peanoGen_eq_smul`,
  `Papers.arxiv_2306_12429.wordConjugate_pow_of_smul_eq_self`: word-power stabilizers and
  conjugacy of fixed-point words in `PeanoQuotient F ω`.
- `Papers.arxiv_2306_12429.peanoQuotientEquivOfMul`,
  `Papers.arxiv_2306_12429.peanoQuotient_iso_iff_wordConjugate`,
  `Papers.arxiv_2306_12429.peanoQuotient_nonunique_presentation`,
  `Papers.arxiv_2306_12429.peanoQuotient_iso_iff_eq_of_subsingleton`: characterization of
  isomorphic cyclic presentations via word conjugacy, non-uniqueness for multi-unary signatures,
  and uniqueness in the mono-unary case.

## Source correspondence

- Specification file: `SEMIPEANO.tex` (`arXiv:2306.12429v1`).
- Section 2, `\label{LemaEquiClosed}` and `SP`-free representations:
  `isSemiPeano_quotient_iff`, `isSemiPeano_of_surjective_iff`, `isSemiPeano_range_iff`,
  `term_free_for_semiPeano`, `equiv_term_of_spFree`, `exists_quotient_equiv_of_isSemiPeano`.
- Section 3, `\label{LemaPrevi}`: `prefix_of_smul_eq`, `smul_eq_smul_iff_of_le`,
  `smul_eq_smul_of_length_eq`.
- Section 3, cyclic presentations `\Peano/\omega`: `peanoRel`, `peanoCong`, `PeanoQuotient`,
  `peanoQuotMk`, `peanoGen`, `peanoCong_smul_var_iff`, `peanoCong_one_eq_bot`,
  `peanoQuotientOneEquivTerm`, `instIsSemiPeanoPeanoQuotient`, `isCyclicUnary_peanoQuotient`,
  `isFinitelyPresentedSP_peanoQuotient`, `peanoQuotientLift`.
- Section 3, `\label{LemaLlarg2}`:
  `smul_peanoGen_eq_self`, `smul_peanoGen_eq_smul`, `wordConjugate_pow_of_smul_eq_self`.
- Section 3, `\label{Proposition2}` and non-uniqueness remark:
  `peanoQuotientEquivOfMul`, `peanoQuotient_iso_iff_wordConjugate`,
  `peanoQuotient_nonunique_presentation`, `peanoQuotient_iso_iff_eq_of_subsingleton`.

## Formalization Notes

None.
-/

public section

open FirstOrder FirstOrder.Language

namespace Papers.arxiv_2306_12429

universe u v w w'

/-! ### Semi-Peano Quotients, Homomorphic Images, and Free Representations -/

section QuotientsAndFree

/-- The quotient `θ.Quotient` of an `L`-structure `U` by a congruence `θ` is semi-Peano if and
only if `θ` is closed and balanced. -/
theorem isSemiPeano_quotient_iff {L : Language.{u, v}} {U : Type w} [L.Structure U]
    (θ : L.Congruence U) :
    IsSemiPeano L θ.Quotient ↔ IsClosedCongruence θ ∧ IsBalancedCongruence θ := by
  refine ⟨fun hSP ↦ ⟨isClosedCongruence_iff.mpr ?_, isBalancedCongruence_iff.mpr ?_⟩, ?_⟩
  · intro n f x y hxy i
    have hEq : Structure.funMap f (fun j ↦ θ.toQuotient (x j)) =
        Structure.funMap f (fun j ↦ θ.toQuotient (y j)) := by
      rw [Congruence.funMap_toQuotient, Congruence.funMap_toQuotient]
      exact Congruence.toQuotient_eq_iff.mpr hxy
    exact Congruence.toQuotient_eq_iff.mp
      (congrFun (@IsSemiPeano.arg_eq L θ.Quotient _ hSP n f f _ _ hEq) i)
  · intro n m f g x y hxy
    have hEq : Structure.funMap f (fun j ↦ θ.toQuotient (x j)) =
        Structure.funMap g (fun j ↦ θ.toQuotient (y j)) := by
      rw [Congruence.funMap_toQuotient, Congruence.funMap_toQuotient]
      exact Congruence.toQuotient_eq_iff.mpr hxy
    exact (@IsSemiPeano.inj_pair L θ.Quotient _ hSP n m f g _ _ hEq).1
  · rintro ⟨hclosed, hbal⟩
    refine ⟨fun {n m} f g qx qy hEq ↦ ?_⟩
    induction qx using Congruence.induction_on_fin with | h x
    induction qy using Congruence.induction_on_fin with | h y
    rw [Congruence.funMap_toQuotient, Congruence.funMap_toQuotient,
      Congruence.toQuotient_eq_iff] at hEq
    cases isBalancedCongruence_iff.mp hbal f g hEq
    have hcoord := isClosedCongruence_iff.mp hclosed f hEq
    exact ⟨rfl, congrArg (Sigma.mk n)
      (funext fun i ↦ Congruence.toQuotient_eq_iff.mpr (hcoord i))⟩

/-- For a surjective `L`-homomorphism `Φ : U →[L] V`, `V` is semi-Peano if and only if
`Congruence.ker Φ` is closed and balanced. -/
theorem isSemiPeano_of_surjective_iff {L : Language.{u, v}} {U : Type w} {V : Type w'}
    [L.Structure U] [L.Structure V] {Φ : U →[L] V} (hΦ : Function.Surjective Φ) :
    IsSemiPeano L V ↔
      IsClosedCongruence (Congruence.ker Φ) ∧ IsBalancedCongruence (Congruence.ker Φ) := by
  refine ⟨fun hSP ↦ ⟨isClosedCongruence_iff.mpr ?_, isBalancedCongruence_iff.mpr ?_⟩, ?_⟩
  · intro n f x y hxy i
    rw [Congruence.ker_rel, Φ.map_fun, Φ.map_fun] at hxy
    exact (Congruence.ker_rel Φ).mpr (congrFun (@IsSemiPeano.arg_eq L V _ hSP n f f _ _ hxy) i)
  · intro n m f g x y hxy
    rw [Congruence.ker_rel, Φ.map_fun, Φ.map_fun] at hxy
    exact (@IsSemiPeano.inj_pair L V _ hSP n m f g _ _ hxy).1
  · rintro ⟨hclosed, hbal⟩
    refine ⟨fun {n m} f g vx vy hEq ↦ ?_⟩
    let x : Fin n → U := fun i ↦ (hΦ (vx i)).choose
    have hx : Φ ∘ x = vx := funext fun i ↦ (hΦ (vx i)).choose_spec
    let y : Fin m → U := fun j ↦ (hΦ (vy j)).choose
    have hy : Φ ∘ y = vy := funext fun j ↦ (hΦ (vy j)).choose_spec
    have hker : Congruence.ker Φ (Structure.funMap f x) (Structure.funMap g y) := by
      rw [Congruence.ker_rel, Φ.map_fun, Φ.map_fun, hx, hy, hEq]
    cases isBalancedCongruence_iff.mp hbal f g hker
    have hcoord := isClosedCongruence_iff.mp hclosed f hker
    refine ⟨rfl, congrArg (Sigma.mk n) (funext fun i ↦ ?_)⟩
    rw [← congrFun hx i, ← congrFun hy i]
    exact (Congruence.ker_rel Φ).mp (hcoord i)

/-- For any `L`-homomorphism `Φ : U →[L] V`, the homomorphic image `Φ.range` is a semi-Peano
structure if and only if `Congruence.ker Φ` is closed and balanced. -/
theorem isSemiPeano_range_iff {L : Language.{u, v}} {U : Type w} {V : Type w'}
    [L.Structure U] [L.Structure V] (Φ : U →[L] V) :
    IsSemiPeano L Φ.range ↔
      IsClosedCongruence (Congruence.ker Φ) ∧ IsBalancedCongruence (Congruence.ker Φ) := by
  let ψ : U →[L] Φ.range := Φ.codRestrict Φ.range Φ.mem_range_self
  have hsurj : Function.Surjective ψ := fun ⟨_, u, hu⟩ ↦ ⟨u, Subtype.ext hu⟩
  have hker : Congruence.ker ψ = Congruence.ker Φ := by
    ext x y
    simp [ψ, Subtype.ext_iff]
  rw [isSemiPeano_of_surjective_iff hsurj, hker]

/-- Universal mapping property of the absolutely free term structure `L.Term X` (which is itself a
Peano and hence semi-Peano structure): every valuation `v : X → M` extends uniquely to an
`L`-homomorphism `L.Term X →[L] M`. -/
theorem term_free_for_semiPeano (L : Language.{u, v}) (X : Type w)
    {M : Type w'} [L.Structure M] (v : X → M) :
    ∃! φ : L.Term X →[L] M, (φ : L.Term X → M) ∘ Term.var = v :=
  Term.existsUnique_hom v

/-- Any semi-Peano `L`-structure over an algebraic signature satisfying the universal mapping
property with respect to all semi-Peano `L`-structures on generators `ι : X → A` is isomorphic to
the absolutely free term algebra `L.Term X`, and is therefore a Peano algebra. -/
theorem equiv_term_of_spFree {L : Language.{u, v}} [L.IsAlgebraic] {X : Type w}
    {A : Type (max u w)} [L.Structure A] [IsSemiPeano L A] (ι : X → A)
    (hfree : ∀ (M : Type (max u w)) [L.Structure M] [IsSemiPeano L M] (v : X → M),
      ∃! φ : A →[L] M, (φ : A → M) ∘ ι = v) :
    Nonempty (A ≃[L] L.Term X) ∧ IsPeano L A := by
  obtain ⟨φ, hφ, _⟩ := hfree (L.Term X) Term.var
  let ψ : L.Term X →[L] A := Term.evalHom ι
  have hright : Function.RightInverse ψ φ := fun t ↦ by
    have hcomp : φ.comp ψ = Hom.id L (L.Term X) :=
      Term.hom_ext fun x ↦ by simpa [ψ] using congrFun hφ x
    exact DFunLike.congr_fun hcomp t
  have hleft : Function.LeftInverse ψ φ := fun a ↦ by
    obtain ⟨_, _, huniq⟩ := hfree A ι
    have hcomp : ψ.comp φ = Hom.id L A := by
      have h1 : ψ.comp φ = _ := huniq (ψ.comp φ) <| funext fun x ↦ by
        have hφx : φ (ι x) = Term.var x := congrFun hφ x
        change ψ (φ (ι x)) = ι x
        rw [hφx]
        exact Term.evalHom_var ι x
      have h2 : Hom.id L A = _ := huniq (Hom.id L A) rfl
      exact h1.trans h2.symm
    exact DFunLike.congr_fun hcomp a
  let e : A ≃[L] L.Term X :=
    { toFun := φ
      invFun := ψ
      left_inv := hleft
      right_inv := hright
      map_fun' := φ.map_fun
      map_rel' := fun r _ ↦ isEmptyElim r }
  exact ⟨⟨e⟩, IsPeano.of_equiv e.symm⟩

/-- Every semi-Peano structure `A` over an algebraic signature `L` generated by a subset `S` is
isomorphic to the quotient of `L.Term S` by a closed and balanced congruence. -/
theorem exists_quotient_equiv_of_isSemiPeano {L : Language.{u, v}} [L.IsAlgebraic]
    {A : Type w} [L.Structure A] [IsSemiPeano L A] {S : Set A}
    (hS : Substructure.closure L S = ⊤) :
    ∃ θ : L.Congruence (L.Term S),
      IsClosedCongruence θ ∧ IsBalancedCongruence θ ∧ Nonempty (A ≃[L] θ.Quotient) := by
  let Φ : L.Term S →[L] A := Term.evalHom Subtype.val
  have hsurj : Function.Surjective Φ := fun a ↦
    Substructure.mem_closure_iff_exists_term.mp (hS.symm ▸ Substructure.mem_top a)
  let e : (Congruence.ker Φ).Quotient ≃[L] A := Congruence.quotientKerEquivOfSurjective Φ hsurj
  obtain ⟨hc, hb⟩ := (isSemiPeano_quotient_iff (Congruence.ker Φ)).mp (IsSemiPeano.of_equiv e)
  exact ⟨Congruence.ker Φ, hc, hb, ⟨e.symm⟩⟩

end QuotientsAndFree

/-! ### Prefix Cancellation Law in Unary Semi-Peano Algebras -/

section PrefixCancellation

private theorem unaryOp_inj_pair {F : Type u} {U : Type w} [(unaryLanguage F).Structure U]
    [IsSemiPeano (unaryLanguage F) U] {f g : F} {x y : U}
    (h : unaryOp f x = unaryOp g y) : f = g ∧ x = y := by
  rw [unaryOp_def, unaryOp_def] at h
  exact ⟨IsSemiPeano.fun_eq (L := unaryLanguage F) (n := 1) h,
    congrFun (IsSemiPeano.arg_eq (L := unaryLanguage F) (n := 1) h) 0⟩

/-- In a unary semi-Peano algebra, equal unary operation values come from the same operation
symbol and argument. -/
@[simp, grind =]
theorem unaryOp_eq_unaryOp_iff {F : Type u} {U : Type w} [(unaryLanguage F).Structure U]
    [IsSemiPeano (unaryLanguage F) U] {f g : F} {x y : U} :
    unaryOp f x = unaryOp g y ↔ f = g ∧ x = y :=
  ⟨unaryOp_inj_pair, fun ⟨hf, hx⟩ ↦ by rw [hf, hx]⟩

/-- Prefix cancellation in a unary semi-Peano algebra: if `φ • x = ψ • y` and the length of `φ`
does not exceed the length of `ψ`, then `φ` is a prefix of `ψ` and `x = wordPrefixDiv φ ψ • y`. -/
theorem prefix_of_smul_eq {F : Type u} {U : Type w} [(unaryLanguage F).Structure U]
    [IsSemiPeano (unaryLanguage F) U] {φ ψ : FreeMonoid F} {x y : U}
    (hEq : φ • x = ψ • y) (hlen : φ.toList.length ≤ ψ.toList.length) :
    IsWordPrefix φ ψ ∧ x = wordPrefixDiv φ ψ • y := by
  induction φ using FreeMonoid.inductionOn' generalizing ψ with
  | one =>
    rw [one_smul_unary] at hEq
    exact ⟨(isWordPrefix_def 1 ψ).mpr ⟨ψ, one_mul ψ⟩, by rw [wordPrefixDiv_one, hEq]⟩
  | of_mul f φ' ih =>
    induction ψ using FreeMonoid.inductionOn' with
    | one =>
      simp at hlen
    | of_mul g ψ' _ =>
      rw [mul_smul_unary, mul_smul_unary, of_smul_unary, of_smul_unary] at hEq
      obtain ⟨rfl, hEq'⟩ := unaryOp_inj_pair hEq
      have hlen' : φ'.toList.length ≤ ψ'.toList.length := by
        simpa using hlen
      obtain ⟨hpref', hx'⟩ := ih hEq' hlen'
      rw [isWordPrefix_def] at hpref'
      obtain ⟨χ, rfl⟩ := hpref'
      refine ⟨by rw [isWordPrefix_def]; exact ⟨χ, (mul_assoc (FreeMonoid.of f) φ' χ).symm⟩, ?_⟩
      rw [← mul_assoc (FreeMonoid.of f) φ' χ, wordPrefixDiv_mul_left]
      rwa [wordPrefixDiv_mul_left] at hx'

/-- Characterization of `φ • x = ψ • y` in a unary semi-Peano algebra when
`φ.toList.length ≤ ψ.toList.length`. -/
theorem smul_eq_smul_iff_of_le {F : Type u} {U : Type w} [(unaryLanguage F).Structure U]
    [IsSemiPeano (unaryLanguage F) U] {φ ψ : FreeMonoid F} {x y : U}
    (hlen : φ.toList.length ≤ ψ.toList.length) :
    φ • x = ψ • y ↔ IsWordPrefix φ ψ ∧ x = wordPrefixDiv φ ψ • y := by
  refine ⟨fun h ↦ prefix_of_smul_eq h hlen, ?_⟩
  rintro ⟨hpref, rfl⟩
  rw [← mul_smul_unary, mul_wordPrefixDiv hpref]

/-- In a unary semi-Peano algebra, if `φ • x = ψ • y` for words `φ` and `ψ` of equal length, then
`φ = ψ` and `x = y`. -/
theorem smul_eq_smul_of_length_eq {F : Type u} {U : Type w} [(unaryLanguage F).Structure U]
    [IsSemiPeano (unaryLanguage F) U] {φ ψ : FreeMonoid F} {x y : U}
    (hEq : φ • x = ψ • y) (hlen : φ.toList.length = ψ.toList.length) :
    φ = ψ ∧ x = y := by
  obtain ⟨hpref, hx⟩ := prefix_of_smul_eq hEq hlen.le
  rw [isWordPrefix_def] at hpref
  obtain ⟨χ, rfl⟩ := hpref
  have hχlen : χ.toList.length = 0 := by
    simpa using hlen
  have hχ : χ = 1 := FreeMonoid.ext (List.eq_nil_of_length_eq_zero hχlen)
  subst hχ
  simpa using hx

/-- Left action by any word `φ : FreeMonoid F` on a unary semi-Peano algebra is injective. -/
@[simp, grind =]
theorem smul_left_cancel_iff {F : Type u} {U : Type w} [(unaryLanguage F).Structure U]
    [IsSemiPeano (unaryLanguage F) U] {φ : FreeMonoid F} {x y : U} :
    φ • x = φ • y ↔ x = y :=
  ⟨fun h ↦ (smul_eq_smul_of_length_eq h rfl).2, fun h ↦ by rw [h]⟩

end PrefixCancellation

/-! ### Cyclic Presentation `PeanoQuotient` and Word-Power Characterization -/

section PeanoQuotient

/-- Single-pair generating relation `{(Term.var (), ω • Term.var ())}` on the one-variable unary
term algebra `(unaryLanguage F).Term Unit`. -/
def peanoRel {F : Type u} (ω : FreeMonoid F) :
    Set ((unaryLanguage F).Term Unit × (unaryLanguage F).Term Unit) :=
  {(Term.var (), ω • Term.var ())}

/-- Definitional unfolding of `peanoRel`. -/
theorem peanoRel_def {F : Type u} (ω : FreeMonoid F) :
    peanoRel ω = {(Term.var (), ω • Term.var ())} := by rfl

/-- Membership in `peanoRel ω` holds iff the pair equals `(Term.var (), ω • Term.var ())`. -/
@[simp, grind =]
theorem mem_peanoRel_iff {F : Type u} {ω : FreeMonoid F}
    {p : (unaryLanguage F).Term Unit × (unaryLanguage F).Term Unit} :
    p ∈ peanoRel ω ↔ p = (Term.var (), ω • Term.var ()) := by
  rw [peanoRel_def, Set.mem_singleton_iff]

/-- Least closed and balanced congruence on `(unaryLanguage F).Term Unit` containing
`peanoRel ω`. -/
def peanoCong {F : Type u} (ω : FreeMonoid F) :
    (unaryLanguage F).Congruence ((unaryLanguage F).Term Unit) :=
  spConGen (peanoRel ω)

/-- Definitional unfolding of `peanoCong`. -/
theorem peanoCong_def {F : Type u} (ω : FreeMonoid F) :
    peanoCong ω = spConGen (peanoRel ω) := by rfl

/-- The cyclic unary algebra `PeanoQuotient F ω`, defined as the quotient of
`(unaryLanguage F).Term Unit` by `peanoCong ω`. -/
@[expose]
def PeanoQuotient (F : Type u) (ω : FreeMonoid F) : Type u := (peanoCong ω).Quotient

/-- Definitional unfolding of `PeanoQuotient`. -/
theorem peanoQuotient_def (F : Type u) (ω : FreeMonoid F) :
    PeanoQuotient F ω = (peanoCong ω).Quotient := rfl

/-- Quotient `(unaryLanguage F)`-structure on `PeanoQuotient F ω`. -/
instance instStructurePeanoQuotient (F : Type u) (ω : FreeMonoid F) :
    (unaryLanguage F).Structure (PeanoQuotient F ω) :=
  inferInstanceAs <| (unaryLanguage F).Structure (peanoCong ω).Quotient

/-- Canonical surjective quotient homomorphism onto `PeanoQuotient F ω`. -/
def peanoQuotMk (F : Type u) (ω : FreeMonoid F) :
    (unaryLanguage F).Term Unit →[unaryLanguage F] PeanoQuotient F ω :=
  (peanoCong ω).quotMk

/-- Definitional unfolding of `peanoQuotMk`. -/
theorem peanoQuotMk_def (F : Type u) (ω : FreeMonoid F) :
    peanoQuotMk F ω = (peanoCong ω).quotMk := by rfl

/-- The canonical quotient homomorphism `peanoQuotMk F ω` is surjective. -/
theorem peanoQuotMk_surjective (F : Type u) (ω : FreeMonoid F) :
    Function.Surjective (peanoQuotMk F ω) :=
  (peanoCong ω).quotMk_surjective

/-- Two unary terms map to equal elements of `PeanoQuotient F ω` iff related by `peanoCong ω`. -/
@[simp, grind =]
theorem peanoQuotMk_eq_iff {F : Type u} {ω : FreeMonoid F}
    {t₁ t₂ : (unaryLanguage F).Term Unit} :
    peanoQuotMk F ω t₁ = peanoQuotMk F ω t₂ ↔ peanoCong ω t₁ t₂ := by
  rw [peanoQuotMk_def]; exact (peanoCong ω).quotMk_eq_iff

/-- The canonical generator of `PeanoQuotient F ω`, given by the class of `Term.var ()`. -/
def peanoGen (F : Type u) (ω : FreeMonoid F) : PeanoQuotient F ω :=
  peanoQuotMk F ω (Term.var ())

/-- Definitional unfolding of `peanoGen`. -/
theorem peanoGen_def (F : Type u) (ω : FreeMonoid F) :
    peanoGen F ω = peanoQuotMk F ω (Term.var ()) := by rfl

/-- Evaluating `peanoQuotMk F ω` at `Term.var ()` yields `peanoGen F ω`. -/
@[simp, grind =]
theorem peanoQuotMk_var (F : Type u) (ω : FreeMonoid F) :
    peanoQuotMk F ω (Term.var ()) = peanoGen F ω := by rfl

/-- `peanoQuotMk F ω` commutes with the left action of `FreeMonoid F`. -/
@[simp, grind =]
theorem peanoQuotMk_smul {F : Type u} {ω : FreeMonoid F}
    (φ : FreeMonoid F) (t : (unaryLanguage F).Term Unit) :
    peanoQuotMk F ω (φ • t) = φ • peanoQuotMk F ω t :=
  hom_map_smul (peanoQuotMk F ω) φ t

private theorem term_unit_eq_smul_var {F : Type u} (t : (unaryLanguage F).Term Unit) :
    t = (termEquivWordProd F Unit t).1 • Term.var () := by
  have h := (termEquivWordProd F Unit).symm_apply_apply t
  rw [termEquivWordProd_symm_apply] at h
  rcases h2 : (termEquivWordProd F Unit t).2 with ⟨⟩
  rw [h2] at h; exact h.symm

/-- Every element of `PeanoQuotient F ω` is of the form `φ • peanoGen F ω` for some word `φ`. -/
theorem exists_smul_peanoGen {F : Type u} {ω : FreeMonoid F} (x : PeanoQuotient F ω) :
    ∃ φ : FreeMonoid F, φ • peanoGen F ω = x := by
  obtain ⟨t, rfl⟩ := peanoQuotMk_surjective F ω x
  exact ⟨(termEquivWordProd F Unit t).1, by
    rw [← peanoQuotMk_var, ← peanoQuotMk_smul, ← term_unit_eq_smul_var t]⟩

/-- Every element of `PeanoQuotient F ω` can be written as `φ • peanoGen F ω`. -/
theorem peanoQuotient_eq_smul_peanoGen {F : Type u} {ω : FreeMonoid F} (x : PeanoQuotient F ω) :
    ∃ φ : FreeMonoid F, x = φ • peanoGen F ω :=
  let ⟨φ, hφ⟩ := exists_smul_peanoGen x; ⟨φ, hφ.symm⟩

/-- Induction principle on `PeanoQuotient F ω` along word actions on `peanoGen F ω`. -/
theorem peanoQuotient_induction {F : Type u} {ω : FreeMonoid F}
    {P : PeanoQuotient F ω → Prop} (x : PeanoQuotient F ω)
    (h : ∀ φ : FreeMonoid F, P (φ • peanoGen F ω)) : P x :=
  let ⟨φ, hφ⟩ := exists_smul_peanoGen x; hφ ▸ h φ

/-- Defining relation `ω • peanoGen F ω = peanoGen F ω` in `PeanoQuotient F ω`. -/
@[simp, grind =]
theorem peanoQuotient_rel (F : Type u) (ω : FreeMonoid F) :
    ω • peanoGen F ω = peanoGen F ω := by
  rw [← peanoQuotMk_var, ← peanoQuotMk_smul, peanoQuotMk_eq_iff, peanoCong_def]
  exact (spConGen (peanoRel ω)).symm
    (le_spConGen_of_mem (p := (Term.var (), ω • Term.var ())) (mem_peanoRel_iff.mpr rfl))

/-- Powers `ω ^ n` fix the canonical generator `peanoGen F ω`. -/
@[simp, grind =]
theorem pow_smul_peanoGen (F : Type u) (ω : FreeMonoid F) (n : ℕ) :
    (ω ^ n) • peanoGen F ω = peanoGen F ω := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul_unary, ih, peanoQuotient_rel]

/-- The cyclic substructure generated by `{peanoGen F ω}` is the whole of `PeanoQuotient F ω`. -/
theorem peanoGen_closure_eq_top (F : Type u) (ω : FreeMonoid F) :
    Substructure.closure (unaryLanguage F) {peanoGen F ω} = ⊤ := by
  ext x; simp only [Substructure.mem_top, iff_true, mem_closure_singleton_unary_iff]
  exact exists_smul_peanoGen x

private def peanoWordRel {F : Type u} (ω : FreeMonoid F)
    (t₁ t₂ : (unaryLanguage F).Term Unit) : Prop :=
  ∃ n m : ℕ, (termEquivWordProd F Unit t₁).1 * ω ^ n = (termEquivWordProd F Unit t₂).1 * ω ^ m

private theorem peanoWordRel_equivalence {F : Type u} (ω : FreeMonoid F) :
    Equivalence (peanoWordRel ω) where
  refl _ := ⟨0, 0, rfl⟩
  symm := fun ⟨n, m, h⟩ ↦ ⟨m, n, h.symm⟩
  trans := by
    rintro t₁ t₂ t₃ ⟨n₁, m₁, h₁⟩ ⟨n₂, m₂, h₂⟩
    refine ⟨n₁ + n₂, m₂ + m₁, ?_⟩
    calc
      (termEquivWordProd F Unit t₁).1 * ω ^ (n₁ + n₂)
        = ((termEquivWordProd F Unit t₁).1 * ω ^ n₁) * ω ^ n₂ := by rw [pow_add, mul_assoc]
      _ = (termEquivWordProd F Unit t₂).1 * (ω ^ m₁ * ω ^ n₂) := by rw [h₁, mul_assoc]
      _ = ((termEquivWordProd F Unit t₂).1 * ω ^ n₂) * ω ^ m₁ := by
            rw [← pow_add, Nat.add_comm m₁ n₂, pow_add, mul_assoc]
      _ = (termEquivWordProd F Unit t₃).1 * ω ^ (m₂ + m₁) := by rw [h₂, mul_assoc, ← pow_add]

private def peanoWordCong {F : Type u} (ω : FreeMonoid F) :
    (unaryLanguage F).Congruence ((unaryLanguage F).Term Unit) where
  toSetoid := ⟨peanoWordRel ω, peanoWordRel_equivalence ω⟩
  fun_equiv' := by
    intro k f x y hxy
    rcases k with _ | _ | k
    · exact PEmpty.elim f
    · obtain ⟨n, m, hnm⟩ := hxy 0
      let g : F := f
      refine ⟨n, m, ?_⟩
      change (termEquivWordProd F Unit (Term.func (l := 1) f x)).1 * ω ^ n =
        (termEquivWordProd F Unit (Term.func (l := 1) f y)).1 * ω ^ m
      rw [termEquivWordProd_func_one F g x, termEquivWordProd_func_one F g y,
        mul_assoc, mul_assoc, hnm]
    · exact PEmpty.elim f

private theorem isClosedCongruence_peanoWordCong {F : Type u} (ω : FreeMonoid F) :
    IsClosedCongruence (peanoWordCong ω) := by
  rw [isClosedCongruence_iff]
  intro k f x y hxy i
  rcases k with _ | _ | k
  · exact PEmpty.elim f
  · rw [Fin.eq_zero i]
    obtain ⟨n, m, hnm⟩ := hxy
    let g : F := f
    change (termEquivWordProd F Unit (Term.func (l := 1) f x)).1 * ω ^ n =
      (termEquivWordProd F Unit (Term.func (l := 1) f y)).1 * ω ^ m at hnm
    rw [termEquivWordProd_func_one F g x, termEquivWordProd_func_one F g y,
      mul_assoc, mul_assoc] at hnm
    exact ⟨n, m, mul_left_cancel hnm⟩
  · exact PEmpty.elim f

private theorem isBalancedCongruence_peanoWordCong {F : Type u} (ω : FreeMonoid F) :
    IsBalancedCongruence (peanoWordCong ω) := by
  rw [isBalancedCongruence_iff]
  intro k₁ k₂ f g x y hxy
  rcases k₁ with _ | _ | k₁
  · exact PEmpty.elim f
  · rcases k₂ with _ | _ | k₂
    · exact PEmpty.elim g
    · obtain ⟨n, m, hnm⟩ := hxy
      let f' : F := f; let g' : F := g
      change (termEquivWordProd F Unit (Term.func (l := 1) f x)).1 * ω ^ n =
        (termEquivWordProd F Unit (Term.func (l := 1) g y)).1 * ω ^ m at hnm
      rw [termEquivWordProd_func_one F f' x, termEquivWordProd_func_one F g' y,
        mul_assoc, mul_assoc] at hnm
      have hlist := congrArg FreeMonoid.toList hnm
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append] at hlist
      exact congrArg (Sigma.mk 1) (List.cons.inj hlist).1
    · exact PEmpty.elim g
  · exact PEmpty.elim f

private theorem congruence_smul_unary {F : Type u} {U : Type w} [(unaryLanguage F).Structure U]
    (η : (unaryLanguage F).Congruence U) (φ : FreeMonoid F) {x y : U} (h : η x y) :
    η (φ • x) (φ • y) := by
  induction φ using FreeMonoid.inductionOn' with
  | one => simpa using h
  | of_mul f ψ ih =>
    rw [mul_smul_unary, mul_smul_unary, of_smul_unary, of_smul_unary, unaryOp_def, unaryOp_def]
    exact η.fun_equiv (L := unaryLanguage F) (n := 1) f (fun _ ↦ ih)

private theorem peanoCong_eq_peanoWordCong {F : Type u} (ω : FreeMonoid F) :
    peanoCong ω = peanoWordCong ω := by
  apply le_antisymm
  · rw [peanoCong_def]
    refine spConGen_le (isClosedCongruence_peanoWordCong ω)
      (isBalancedCongruence_peanoWordCong ω) fun p hp ↦ ?_
    rw [mem_peanoRel_iff] at hp; subst hp; exact ⟨1, 0, by simp⟩
  · intro t₁ t₂ ⟨n, m, hnm⟩
    have hbase : peanoCong ω (Term.var ()) (ω • Term.var ()) := by
      rw [peanoCong_def]
      exact le_spConGen_of_mem (p := (Term.var (), ω • Term.var ())) (mem_peanoRel_iff.mpr rfl)
    have hpow : ∀ k : ℕ, peanoCong ω (Term.var ()) ((ω ^ k) • Term.var ()) := fun k ↦ by
      induction k with
      | zero => simp [(peanoCong ω).refl]
      | succ k ih =>
        rw [pow_succ, mul_smul_unary]
        exact (peanoCong ω).trans ih (congruence_smul_unary (peanoCong ω) (ω ^ k) hbase)
    set φ := (termEquivWordProd F Unit t₁).1
    set ψ := (termEquivWordProd F Unit t₂).1
    rw [term_unit_eq_smul_var t₁, term_unit_eq_smul_var t₂]
    have hφ : peanoCong ω (φ • Term.var ()) ((φ * ω ^ n) • Term.var ()) := by
      rw [mul_smul_unary]; exact congruence_smul_unary (peanoCong ω) φ (hpow n)
    have hψ : peanoCong ω (ψ • Term.var ()) ((ψ * ω ^ m) • Term.var ()) := by
      rw [mul_smul_unary]; exact congruence_smul_unary (peanoCong ω) ψ (hpow m)
    rw [hnm] at hφ
    exact (peanoCong ω).trans hφ ((peanoCong ω).symm hψ)

/-- Explicit word-power characterization of `peanoCong ω`: two unary terms `φ • Term.var ()` and
`ψ • Term.var ()` are related by `peanoCong ω` if and only if `φ * ω ^ n = ψ * ω ^ m` for some
natural numbers `n` and `m`. -/
theorem peanoCong_smul_var_iff {F : Type u} {ω φ ψ : FreeMonoid F} :
    peanoCong ω (φ • Term.var ()) (ψ • Term.var ()) ↔
      ∃ n m : ℕ, φ * ω ^ n = ψ * ω ^ m := by
  rw [peanoCong_eq_peanoWordCong]
  change peanoWordRel ω (φ • Term.var ()) (ψ • Term.var ()) ↔ _
  simp [peanoWordRel]

/-- The congruence `peanoCong ω` is closed. -/
theorem isClosedCongruence_peanoCong (F : Type u) (ω : FreeMonoid F) :
    IsClosedCongruence (peanoCong (F := F) ω) :=
  peanoCong_eq_peanoWordCong ω ▸ isClosedCongruence_peanoWordCong ω

/-- The congruence `peanoCong ω` is balanced. -/
theorem isBalancedCongruence_peanoCong (F : Type u) (ω : FreeMonoid F) :
    IsBalancedCongruence (peanoCong (F := F) ω) :=
  peanoCong_eq_peanoWordCong ω ▸ isBalancedCongruence_peanoWordCong ω

/-- Every cyclic presentation `PeanoQuotient F ω` is a unary semi-Peano algebra. -/
instance instIsSemiPeanoPeanoQuotient (F : Type u) (ω : FreeMonoid F) :
    IsSemiPeano (unaryLanguage F) (PeanoQuotient F ω) :=
  (isSemiPeano_quotient_iff (peanoCong ω)).mpr
    ⟨isClosedCongruence_peanoCong F ω, isBalancedCongruence_peanoCong F ω⟩

/-- Every `PeanoQuotient F ω` is a cyclic unary algebra generated by `peanoGen F ω`. -/
theorem isCyclicUnary_peanoQuotient (F : Type u) (ω : FreeMonoid F) :
    IsCyclicUnary (F := F) (PeanoQuotient F ω) := by
  rw [isCyclicUnary_def]; exact ⟨peanoGen F ω, peanoGen_closure_eq_top F ω⟩

private def termFinOneEquivUnit (F : Type u) :
    (unaryLanguage F).Term (Fin 1) ≃[unaryLanguage F] (unaryLanguage F).Term Unit :=
  let φ : (unaryLanguage F).Term (Fin 1) →[unaryLanguage F] (unaryLanguage F).Term Unit :=
    Term.substHom fun _ ↦ Term.var ()
  let ψ : (unaryLanguage F).Term Unit →[unaryLanguage F] (unaryLanguage F).Term (Fin 1) :=
    Term.substHom fun _ ↦ Term.var 0
  have hleft : Function.LeftInverse ψ φ := fun t ↦ by
    have hcomp : ψ.comp φ = Hom.id (unaryLanguage F) _ :=
      Term.hom_ext fun i ↦ by rw [Fin.eq_zero i]; rfl
    exact DFunLike.congr_fun hcomp t
  have hright : Function.RightInverse ψ φ := fun t ↦ by
    have hcomp : φ.comp ψ = Hom.id (unaryLanguage F) _ := Term.hom_ext fun ⟨⟩ ↦ rfl
    exact DFunLike.congr_fun hcomp t
  { toFun := φ, invFun := ψ, left_inv := hleft, right_inv := hright,
    map_fun' := φ.map_fun, map_rel' := fun r _ ↦ PEmpty.elim r }

/-- Every `PeanoQuotient F ω` is a finitely presented semi-Peano algebra. -/
theorem isFinitelyPresentedSP_peanoQuotient (F : Type u) (ω : FreeMonoid F) :
    IsFinitelyPresentedSP (unaryLanguage F) (PeanoQuotient F ω) := by
  rw [isFinitelyPresentedSP_iff_spConGen]
  let e := termFinOneEquivUnit F
  let R : Finset ((unaryLanguage F).Term (Fin 1) × (unaryLanguage F).Term (Fin 1)) :=
    {(Term.var 0, ω • Term.var 0)}
  let Rset : Set ((unaryLanguage F).Term (Fin 1) × (unaryLanguage F).Term (Fin 1)) := R
  let θ₁ : (unaryLanguage F).Congruence ((unaryLanguage F).Term (Fin 1)) :=
    (peanoCong ω).comap e.toHom
  have hθ₁c : IsClosedCongruence θ₁ :=
    isClosedCongruence_comap e.toHom (isClosedCongruence_peanoCong F ω)
  have hθ₁b : IsBalancedCongruence θ₁ :=
    isBalancedCongruence_comap e.toHom (isBalancedCongruence_peanoCong F ω)
  have hR : ∀ p ∈ Rset, θ₁ p.1 p.2 := by
    intro p hp; simp only [Rset, R, Finset.coe_singleton, Set.mem_singleton_iff] at hp; subst hp
    rw [Congruence.comap_rel, hom_map_smul]
    have he0 : e.toHom (Term.var 0) = Term.var () := rfl
    rw [he0, peanoCong_def]
    exact le_spConGen_of_mem (p := (Term.var (), ω • Term.var ())) (mem_peanoRel_iff.mpr rfl)
  have hEq : spConGen (L := unaryLanguage F) Rset = θ₁ := by
    refine le_antisymm (spConGen_le hθ₁c hθ₁b hR) fun s₁ s₂ hs ↦ ?_
    let η := (spConGen (L := unaryLanguage F) Rset).comap e.symm.toHom
    have hηc : IsClosedCongruence η :=
      isClosedCongruence_comap e.symm.toHom (isClosedCongruence_spConGen Rset)
    have hηb : IsBalancedCongruence η :=
      isBalancedCongruence_comap e.symm.toHom
        (isBalancedCongruence_spConGen ⟨θ₁, hθ₁c, hθ₁b, hR⟩)
    have hηR : ∀ p ∈ peanoRel ω, η p.1 p.2 := by
      intro p hp; rw [mem_peanoRel_iff] at hp; subst hp
      rw [Congruence.comap_rel, hom_map_smul]
      exact le_spConGen_of_mem (p := (Term.var 0, ω • Term.var 0)) (by simp [Rset, R])
    have hle : peanoCong ω ≤ η := by rw [peanoCong_def]; exact spConGen_le hηc hηb hηR
    have hs' : η (e.toHom s₁) (e.toHom s₂) := hle hs
    rw [Congruence.comap_rel] at hs'
    have h1 : e.symm.toHom (e.toHom s₁) = s₁ := e.symm_apply_apply s₁
    have h2 : e.symm.toHom (e.toHom s₂) = s₂ := e.symm_apply_apply s₂
    rwa [h1, h2] at hs'
  refine ⟨1, R, hEq ▸ hθ₁c, hEq ▸ hθ₁b, ?_⟩
  let Φ := (peanoQuotMk F ω).comp e.toHom
  have hker : Congruence.ker Φ = θ₁ := by ext s₁ s₂; simp [Φ, θ₁, peanoQuotMk_eq_iff]
  exact ⟨(hEq.trans hker.symm) ▸
    (Congruence.quotientKerEquivOfSurjective Φ
      ((peanoQuotMk_surjective F ω).comp e.surjective)).symm⟩

/-- For any element `v : V` fixed by `ω` in any `unaryLanguage F`-structure `V`, `peanoCong ω` is
contained in the kernel of `Term.evalHom (fun _ ↦ v)`. -/
theorem peanoCong_le_ker_evalHom {F : Type u} {ω : FreeMonoid F} {V : Type w}
    [(unaryLanguage F).Structure V] (v : V) (hv : ω • v = v) :
    peanoCong ω ≤ Congruence.ker (Term.evalHom fun _ : Unit ↦ v) := by
  intro t₁ t₂ h
  have hpow : ∀ k : ℕ, (ω ^ k) • v = v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_smul_unary, ih, hv]
  rw [term_unit_eq_smul_var t₁, term_unit_eq_smul_var t₂] at h ⊢
  obtain ⟨n, m, hnm⟩ := peanoCong_smul_var_iff.mp h
  rw [Congruence.ker_rel, hom_map_smul, hom_map_smul, Term.evalHom_var]
  calc
    (termEquivWordProd F Unit t₁).1 • v
      = ((termEquivWordProd F Unit t₁).1 * ω ^ n) • v := by rw [mul_smul_unary, hpow n]
    _ = ((termEquivWordProd F Unit t₂).1 * ω ^ m) • v := by rw [hnm]
    _ = (termEquivWordProd F Unit t₂).1 • v := by rw [mul_smul_unary, hpow m]

/-- Universal mapping homomorphism out of `PeanoQuotient F ω`: any element `v : V` satisfying
`ω • v = v` in any `unaryLanguage F`-structure `V` induces a homomorphism sending
`peanoGen F ω` to `v`. -/
def peanoQuotientLift {F : Type u} {ω : FreeMonoid F} {V : Type w}
    [(unaryLanguage F).Structure V] (v : V) (hv : ω • v = v) :
    PeanoQuotient F ω →[unaryLanguage F] V :=
  (peanoCong ω).lift (Term.evalHom fun _ ↦ v) (peanoCong_le_ker_evalHom v hv)

/-- Definitional unfolding of `peanoQuotientLift`. -/
theorem peanoQuotientLift_def {F : Type u} {ω : FreeMonoid F} {V : Type w}
    [(unaryLanguage F).Structure V] (v : V) (hv : ω • v = v) :
    peanoQuotientLift v hv =
      (peanoCong ω).lift (Term.evalHom fun _ ↦ v) (peanoCong_le_ker_evalHom v hv) := by rfl

/-- `peanoQuotientLift v hv` sends the canonical generator `peanoGen F ω` to `v`. -/
@[simp, grind =]
theorem peanoQuotientLift_peanoGen {F : Type u} {ω : FreeMonoid F} {V : Type w}
    [(unaryLanguage F).Structure V] (v : V) (hv : ω • v = v) :
    peanoQuotientLift v hv (peanoGen F ω) = v := by rfl

/-- Evaluating `peanoQuotientLift v hv` on `peanoQuotMk F ω t` realizes `t` at `v`. -/
@[simp, grind =]
theorem peanoQuotientLift_peanoQuotMk {F : Type u} {ω : FreeMonoid F} {V : Type w}
    [(unaryLanguage F).Structure V] (v : V) (hv : ω • v = v)
    (t : (unaryLanguage F).Term Unit) :
    peanoQuotientLift v hv (peanoQuotMk F ω t) = t.realize (fun _ ↦ v) := by rfl

/-- `peanoQuotientLift v hv` commutes with the left action of `FreeMonoid F`. -/
theorem peanoQuotientLift_smul {F : Type u} {ω : FreeMonoid F} {V : Type w}
    [(unaryLanguage F).Structure V] (v : V) (hv : ω • v = v)
    (φ : FreeMonoid F) (x : PeanoQuotient F ω) :
    peanoQuotientLift v hv (φ • x) = φ • peanoQuotientLift v hv x :=
  hom_map_smul (peanoQuotientLift v hv) φ x

/-- Two `unaryLanguage F`-homomorphisms out of `PeanoQuotient F ω` are equal if they agree on
`peanoGen F ω`. -/
theorem peanoQuotient_hom_ext {F : Type u} {ω : FreeMonoid F} {V : Type w}
    [(unaryLanguage F).Structure V] {Φ Ψ : PeanoQuotient F ω →[unaryLanguage F] V}
    (h : Φ (peanoGen F ω) = Ψ (peanoGen F ω)) : Φ = Ψ := by
  ext x; obtain ⟨φ, rfl⟩ := exists_smul_peanoGen x; rw [hom_map_smul, hom_map_smul, h]

/-- Universal property of `PeanoQuotient F ω`: for every `v : V` with `ω • v = v`, there exists a
unique `unaryLanguage F`-homomorphism `PeanoQuotient F ω →[unaryLanguage F] V` sending
`peanoGen F ω` to `v`. -/
theorem peanoQuotient_existsUnique_hom {F : Type u} {ω : FreeMonoid F} {V : Type w}
    [(unaryLanguage F).Structure V] (v : V) (hv : ω • v = v) :
    ∃! Φ : PeanoQuotient F ω →[unaryLanguage F] V, Φ (peanoGen F ω) = v :=
  ⟨peanoQuotientLift v hv, peanoQuotientLift_peanoGen v hv,
    fun _ hΦ ↦ peanoQuotient_hom_ext (hΦ.trans (peanoQuotientLift_peanoGen v hv).symm)⟩

/-- At the empty word `ω = 1`, `peanoCong 1` is the equality congruence `⊥`. -/
@[simp, grind =]
theorem peanoCong_one_eq_bot (F : Type u) : peanoCong (F := F) 1 = ⊥ := by
  ext t₁ t₂
  rw [term_unit_eq_smul_var t₁, term_unit_eq_smul_var t₂, peanoCong_smul_var_iff,
    Congruence.bot_rel]
  refine ⟨fun ⟨_, _, hnm⟩ ↦ ?_, fun h ↦ ⟨0, 0, by simp [(smul_var_injective h).1]⟩⟩
  simp only [one_pow, mul_one] at hnm; rw [hnm]

/-- Canonical isomorphism between `PeanoQuotient F 1` and the absolutely free one-generator unary
term algebra `(unaryLanguage F).Term Unit`. -/
def peanoQuotientOneEquivTerm (F : Type u) :
    PeanoQuotient F 1 ≃[unaryLanguage F] (unaryLanguage F).Term Unit :=
  let Φ : PeanoQuotient F 1 →[unaryLanguage F] (unaryLanguage F).Term Unit :=
    peanoQuotientLift (Term.var ()) (one_smul_unary _)
  let Ψ : (unaryLanguage F).Term Unit →[unaryLanguage F] PeanoQuotient F 1 := peanoQuotMk F 1
  have hleft : Function.LeftInverse Ψ Φ := fun x ↦ by
    have hcomp : Ψ.comp Φ = Hom.id (unaryLanguage F) _ :=
      peanoQuotient_hom_ext (by simp [Φ, Ψ])
    exact DFunLike.congr_fun hcomp x
  have hright : Function.RightInverse Ψ Φ := fun t ↦ by
    have hcomp : Φ.comp Ψ = Hom.id (unaryLanguage F) _ :=
      Term.hom_ext fun ⟨⟩ ↦ by simp [Φ, Ψ]
    exact DFunLike.congr_fun hcomp t
  { toFun := Φ, invFun := Ψ, left_inv := hleft, right_inv := hright,
    map_fun' := Φ.map_fun, map_rel' := fun r _ ↦ PEmpty.elim r }

/-- `peanoQuotientOneEquivTerm F` sends `peanoGen F 1` to `Term.var ()`. -/
@[simp, grind =]
theorem peanoQuotientOneEquivTerm_peanoGen (F : Type u) :
    peanoQuotientOneEquivTerm F (peanoGen F 1) = Term.var () := by rfl

/-- The inverse of `peanoQuotientOneEquivTerm F` is `peanoQuotMk F 1`. -/
@[simp, grind =]
theorem peanoQuotientOneEquivTerm_symm_apply (F : Type u) (t : (unaryLanguage F).Term Unit) :
    (peanoQuotientOneEquivTerm F).symm t = peanoQuotMk F 1 t := by rfl

/-- `PeanoQuotient F 1` is a Peano algebra. -/
instance instIsPeanoPeanoQuotientOne (F : Type u) :
    IsPeano (unaryLanguage F) (PeanoQuotient F 1) :=
  IsPeano.of_equiv (peanoQuotientOneEquivTerm F).symm

end PeanoQuotient

/-! ### Stabilizer and Fixed-Point Words in `PeanoQuotient F ω` -/

section StabilizerLemmas

private theorem toList_length_pow {F : Type u} (ω : FreeMonoid F) (n : ℕ) :
    (ω ^ n).toList.length = n * ω.toList.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', FreeMonoid.toList_mul, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

/-- In `PeanoQuotient F ω`, if `φ • peanoGen F ω = peanoGen F ω`, then `φ = ω ^ n` for some
`n : ℕ`. -/
theorem smul_peanoGen_eq_self {F : Type u} {ω φ : FreeMonoid F}
    (h : φ • peanoGen F ω = peanoGen F ω) : ∃ n : ℕ, φ = ω ^ n := by
  have hrel : peanoCong ω (φ • Term.var ()) ((1 : FreeMonoid F) • Term.var ()) := by
    rw [← peanoQuotMk_eq_iff, peanoQuotMk_smul, one_smul_unary, peanoQuotMk_var]; exact h
  obtain ⟨n, m, hnm⟩ := peanoCong_smul_var_iff.mp hrel
  rw [one_mul] at hnm
  rcases le_or_gt n m with hle | hgt
  · have hsplit : ω ^ m = ω ^ (m - n) * ω ^ n := by rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hsplit] at hnm
    exact ⟨m - n, mul_right_cancel hnm⟩
  · have hlen := congrArg (fun w ↦ w.toList.length) hnm
    simp only [FreeMonoid.toList_mul, List.length_append, toList_length_pow] at hlen
    have hω : ω = 1 := FreeMonoid.ext (List.eq_nil_of_length_eq_zero (by nlinarith))
    subst hω; exact ⟨0, by simpa using hnm⟩

/-- In `PeanoQuotient F ω`, if `φ • peanoGen F ω = ψ • peanoGen F ω` with
`φ.toList.length ≤ ψ.toList.length`, then `ψ = φ * ω ^ n` for some `n : ℕ`. -/
theorem smul_peanoGen_eq_smul {F : Type u} {ω φ ψ : FreeMonoid F}
    (h : φ • peanoGen F ω = ψ • peanoGen F ω) (hlen : φ.toList.length ≤ ψ.toList.length) :
    ∃ n : ℕ, ψ = φ * ω ^ n := by
  obtain ⟨hpref, hdiv⟩ := prefix_of_smul_eq h hlen
  obtain ⟨n, hn⟩ := smul_peanoGen_eq_self hdiv.symm
  exact ⟨n, by rw [← mul_wordPrefixDiv hpref, hn]⟩

/-- Characterization of `φ • peanoGen F ω = ψ • peanoGen F ω` when
`φ.toList.length ≤ ψ.toList.length`. -/
theorem smul_peanoGen_eq_smul_iff_of_le {F : Type u} {ω φ ψ : FreeMonoid F}
    (hlen : φ.toList.length ≤ ψ.toList.length) :
    φ • peanoGen F ω = ψ • peanoGen F ω ↔ ∃ n : ℕ, ψ = φ * ω ^ n := by
  refine ⟨fun h ↦ smul_peanoGen_eq_smul h hlen, ?_⟩
  rintro ⟨n, rfl⟩; rw [mul_smul_unary, pow_smul_peanoGen]

/-- If `φ • b = b` for some element `b : PeanoQuotient F ω` and word `φ : FreeMonoid F`, then `φ`
is conjugate to `ω ^ n` for some `n : ℕ`. -/
theorem wordConjugate_pow_of_smul_eq_self {F : Type u} {ω φ : FreeMonoid F}
    {b : PeanoQuotient F ω} (h : φ • b = b) : ∃ n : ℕ, WordConjugate φ (ω ^ n) := by
  obtain ⟨α, rfl⟩ := exists_smul_peanoGen b
  have hEq : α • peanoGen F ω = (φ * α) • peanoGen F ω := by rw [mul_smul_unary, h]
  obtain ⟨n, hn⟩ := smul_peanoGen_eq_smul hEq (by simp)
  exact ⟨n, by rw [wordConjugate_def]; exact ⟨α, hn⟩⟩

end StabilizerLemmas

/-! ### Isomorphism Classification of Cyclic Presentations by Word Conjugacy -/

section IsomorphismClassification

private theorem wordConjugate_length_eq {F : Type u} {ω ω' : FreeMonoid F}
    (h : WordConjugate ω ω') : ω.toList.length = ω'.toList.length := by
  rw [wordConjugate_def] at h; obtain ⟨φ, hφ⟩ := h
  have hlen := congrArg (fun w ↦ w.toList.length) hφ
  simp only [FreeMonoid.toList_mul, List.length_append] at hlen; omega

/-- The shifted generator `β • peanoGen F (α * β)` is fixed by the conjugate word `β * α`. -/
theorem mul_smul_peanoGen_right {F : Type u} (β α : FreeMonoid F) :
    (β * α) • (β • peanoGen F (α * β)) = β • peanoGen F (α * β) := by
  rw [← mul_smul_unary, mul_assoc, mul_smul_unary, peanoQuotient_rel]

/-- Explicit `unaryLanguage F`-isomorphism `PeanoQuotient F (β * α) ≃[unaryLanguage F]
PeanoQuotient F (α * β)` sending `φ • peanoGen F (β * α)` to `(φ * β) • peanoGen F (α * β)`. -/
def peanoQuotientEquivOfMul {F : Type u} (β α : FreeMonoid F) :
    PeanoQuotient F (β * α) ≃[unaryLanguage F] PeanoQuotient F (α * β) :=
  let Φ : PeanoQuotient F (β * α) →[unaryLanguage F] PeanoQuotient F (α * β) :=
    peanoQuotientLift (β • peanoGen F (α * β)) (mul_smul_peanoGen_right β α)
  let Ψ : PeanoQuotient F (α * β) →[unaryLanguage F] PeanoQuotient F (β * α) :=
    peanoQuotientLift (α • peanoGen F (β * α)) (mul_smul_peanoGen_right α β)
  have hleft : Function.LeftInverse Ψ Φ := fun x ↦ by
    have hcomp : Ψ.comp Φ = Hom.id (unaryLanguage F) _ := peanoQuotient_hom_ext <| by
      change Ψ (Φ (peanoGen F (β * α))) = peanoGen F (β * α)
      rw [peanoQuotientLift_peanoGen, hom_map_smul, peanoQuotientLift_peanoGen,
        ← mul_smul_unary, peanoQuotient_rel]
    exact DFunLike.congr_fun hcomp x
  have hright : Function.RightInverse Ψ Φ := fun y ↦ by
    have hcomp : Φ.comp Ψ = Hom.id (unaryLanguage F) _ := peanoQuotient_hom_ext <| by
      change Φ (Ψ (peanoGen F (α * β))) = peanoGen F (α * β)
      rw [peanoQuotientLift_peanoGen, hom_map_smul, peanoQuotientLift_peanoGen,
        ← mul_smul_unary, peanoQuotient_rel]
    exact DFunLike.congr_fun hcomp y
  { toFun := Φ, invFun := Ψ, left_inv := hleft, right_inv := hright,
    map_fun' := Φ.map_fun, map_rel' := fun r _ ↦ PEmpty.elim r }

/-- Definitional unfolding of the underlying homomorphism of `peanoQuotientEquivOfMul`. -/
theorem peanoQuotientEquivOfMul_toHom {F : Type u} (β α : FreeMonoid F) :
    (peanoQuotientEquivOfMul β α).toHom =
      peanoQuotientLift (β • peanoGen F (α * β)) (mul_smul_peanoGen_right β α) := by rfl

/-- `peanoQuotientEquivOfMul β α` maps `peanoGen F (β * α)` to `β • peanoGen F (α * β)`. -/
@[simp, grind =]
theorem peanoQuotientEquivOfMul_peanoGen {F : Type u} (β α : FreeMonoid F) :
    peanoQuotientEquivOfMul β α (peanoGen F (β * α)) = β • peanoGen F (α * β) := by rfl

/-- `peanoQuotientEquivOfMul β α` maps `φ • peanoGen F (β * α)` to
`(φ * β) • peanoGen F (α * β)`. -/
theorem peanoQuotientEquivOfMul_smul_peanoGen {F : Type u} (β α φ : FreeMonoid F) :
    peanoQuotientEquivOfMul β α (φ • peanoGen F (β * α)) = (φ * β) • peanoGen F (α * β) := by
  change (peanoQuotientEquivOfMul β α).toHom (φ • peanoGen F (β * α)) = _
  rw [hom_map_smul, mul_smul_unary]; rfl

/-- The inverse of `peanoQuotientEquivOfMul β α` is `peanoQuotientEquivOfMul α β`. -/
@[simp, grind =]
theorem peanoQuotientEquivOfMul_symm {F : Type u} (β α : FreeMonoid F) :
    (peanoQuotientEquivOfMul β α).symm = peanoQuotientEquivOfMul α β := by ext x; rfl

/-- Two cyclic unary semi-Peano presentations `PeanoQuotient F ω` and `PeanoQuotient F ω'` are
isomorphic if and only if the defining words `ω` and `ω'` are conjugate in `FreeMonoid F`. -/
theorem peanoQuotient_iso_iff_wordConjugate {F : Type u} {ω ω' : FreeMonoid F} :
    Nonempty (PeanoQuotient F ω ≃[unaryLanguage F] PeanoQuotient F ω') ↔ WordConjugate ω ω' := by
  refine ⟨?_, fun hconj ↦ ?_⟩
  · rintro ⟨Φ⟩
    have hb : ω • Φ.toHom (peanoGen F ω) = Φ.toHom (peanoGen F ω) := by
      rw [← hom_map_smul, peanoQuotient_rel]
    obtain ⟨n, hn⟩ := wordConjugate_pow_of_smul_eq_self hb
    have ha : ω' • Φ.symm.toHom (peanoGen F ω') = Φ.symm.toHom (peanoGen F ω') := by
      rw [← hom_map_smul, peanoQuotient_rel]
    obtain ⟨m, hm⟩ := wordConjugate_pow_of_smul_eq_self ha
    have hlen₁ : ω.toList.length = n * ω'.toList.length := by
      rw [wordConjugate_length_eq hn, toList_length_pow]
    have hlen₂ : ω'.toList.length = m * ω.toList.length := by
      rw [wordConjugate_length_eq hm, toList_length_pow]
    by_cases hω' : ω' = 1
    · subst hω'; simp only [FreeMonoid.toList_one, List.length_nil, mul_zero] at hlen₁
      have hω : ω = 1 := FreeMonoid.ext (List.eq_nil_of_length_eq_zero hlen₁)
      subst hω; exact wordConjugate_refl 1
    · have hpos : 0 < ω'.toList.length :=
        List.length_pos_of_ne_nil fun hnil ↦ hω' (FreeMonoid.ext hnil)
      have hn1 : n = 1 := Nat.eq_one_of_mul_eq_one_left (m := m) (by nlinarith)
      subst hn1; simpa using hn
  · obtain ⟨β, α, rfl, rfl⟩ := wordConjugate_iff_exists_mul.mp hconj
    exact ⟨peanoQuotientEquivOfMul β α⟩

/-- Over a multi-unary signature with at least two operations (`Bool`), distinct words can present
isomorphic cyclic unary semi-Peano algebras. -/
theorem peanoQuotient_nonunique_presentation :
    FreeMonoid.of false * FreeMonoid.of true ≠ FreeMonoid.of true * FreeMonoid.of false ∧
    Nonempty (PeanoQuotient Bool (FreeMonoid.of false * FreeMonoid.of true) ≃[unaryLanguage Bool]
      PeanoQuotient Bool (FreeMonoid.of true * FreeMonoid.of false)) := by
  refine ⟨fun h ↦ ?_, ⟨peanoQuotientEquivOfMul (FreeMonoid.of false) (FreeMonoid.of true)⟩⟩
  have hlist := congrArg FreeMonoid.toList h; simp at hlist

private theorem freeMonoid_comm_of_subsingleton {F : Type u} [Subsingleton F]
    (α β : FreeMonoid F) : α * β = β * α := by
  induction α using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul f α' ih =>
    have hob : ∀ w : FreeMonoid F, FreeMonoid.of f * w = w * FreeMonoid.of f := fun w ↦ by
      induction w using FreeMonoid.inductionOn' with
      | one => simp
      | of_mul g w' ihw => rw [Subsingleton.elim g f, mul_assoc, ihw, ← mul_assoc]
    rw [mul_assoc, ih, ← mul_assoc, hob β, mul_assoc]

/-- Over a mono-unary signature (`[Subsingleton F]`), cyclic presentations `PeanoQuotient F ω` and
`PeanoQuotient F ω'` are isomorphic if and only if `ω = ω'`. -/
theorem peanoQuotient_iso_iff_eq_of_subsingleton {F : Type u} [Subsingleton F]
    {ω ω' : FreeMonoid F} :
    Nonempty (PeanoQuotient F ω ≃[unaryLanguage F] PeanoQuotient F ω') ↔ ω = ω' := by
  rw [peanoQuotient_iso_iff_wordConjugate, wordConjugate_iff_exists_mul]
  refine ⟨fun ⟨α, β, h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ freeMonoid_comm_of_subsingleton α β,
    fun h ↦ ⟨ω, 1, by simp, by simp [h]⟩⟩

end IsomorphismClassification

end Papers.arxiv_2306_12429
