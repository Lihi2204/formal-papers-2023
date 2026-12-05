module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guram Samsonadze, Dali Zangurashvili,
   "Descent in the dual category of ternary rings", arXiv:2308.04747 (v1),
   https://arxiv.org/abs/2308.04747. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2308_04747.TernaryRingCore
public import Papers.arxiv_2308_04747.VarietyRewriting
public import Papers.arxiv_2308_04747.TernaryRewriting.Basic

import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Convergent Rewriting, Amalgamation, and `0`-Ideal Determinacy for Ternary Rings

This module formalizes the rewriting-theoretic and universal-algebraic results for the variety of
ternary rings from Section 3 (together with the Section 2 literal amalgamated-rewriting witness on
$\mathbb{F}_2[X] *_{\mathbb{F}_2} \mathbb{F}_2[Y]$) of Guram Samsonadze and Dali Zangurashvili,
*Descent in the dual category of ternary rings* (`arXiv:2308.04747v1`), in Lean with standard
axioms:

1. Oriented term rewriting systems `ternSigmaTrs` (six defining rules) and `ternSigmaPrimeTrs`
   (ten completed rules), equivalence of their induced equational varieties with
   `ternaryRingVariety`, non-joinability of the four critical overlaps of `ternSigmaTrs`, and
   verification of Samsonadze–Zangurashvili conditions `(*)`, `(**)`, and `(***)` together with
   termination of `TrsStep ternSigmaPrimeTrs`.
2. Local and global confluence of `TrsStep ternSigmaPrimeTrs` over `ℕ` and over arbitrary variable
   types via exhaustive critical-pair analysis and Newman's Lemma.
3. Existence and uniqueness of `AmalgStep ternSigmaPrimeTrs`-normal forms in amalgamated free
   products of ternary rings, alongside concrete $\mathbb{F}_2[X] *_{\mathbb{F}_2}
   \mathbb{F}_2[Y]$ witnesses showing that the unnormalized literal relation `LitAmalgStep`
   admits distinct normal forms representing the same amalgamated free product element and that
   `Relation.ReflTransGen` is non-symmetric for both `LitAmalgStep` and `AmalgStep`.
4. Indexed and binary strong amalgamation for `ternaryRingVariety`, equivalence of Gumm–Ursini
   `0`-ideals with nonempty Chajda–Halaš `τ`-closed subsets, `0`-ideal determinacy of
   `ternaryRingVariety`, and the categorical equivalence
   `TernRingCat.{u} ≌ VarietyAlg ternaryRingVariety.{u}` transporting pushouts, equalizers,
   regularity of monomorphisms, and binary strong amalgamation of pushouts to `TernRingCat.{u}`.

## Main declarations

- `Papers.«arxiv-2308.04747».ternSigmaTrs`, `Papers.«arxiv-2308.04747».ternSigmaPrimeTrs`,
  `Papers.«arxiv-2308.04747».trsVariety_ternSigmaTrs`,
  `Papers.«arxiv-2308.04747».trsVariety_ternSigmaPrimeTrs`:
  six-rule and ten-rule oriented rewriting presentations of `ternaryRingVariety`.
- `Papers.«arxiv-2308.04747».not_joinable_ternSigmaTrs_zeroRquot`,
  `Papers.«arxiv-2308.04747».not_joinable_ternSigmaTrs_rquotZero`,
  `Papers.«arxiv-2308.04747».not_joinable_ternSigmaTrs_oneRquotSelf`,
  `Papers.«arxiv-2308.04747».not_joinable_ternSigmaTrs_rquotOneSelf`,
  `Papers.«arxiv-2308.04747».not_isConfluent_trsStep_ternSigmaTrs`:
  the four non-joinable critical pairs of `ternSigmaTrs`.
- `Papers.«arxiv-2308.04747».satisfiesCondStar_ternSigmaPrimeTrs`,
  `Papers.«arxiv-2308.04747».satisfiesCondDoubleStar_ternaryRingVariety`,
  `Papers.«arxiv-2308.04747».satisfiesCondDoubleStar_trsVariety_ternSigmaPrimeTrs`,
  `Papers.«arxiv-2308.04747».satisfiesCondTripleStar_ternSigmaPrimeTrs`,
  `Papers.«arxiv-2308.04747».isTerminating_trsStep_ternSigmaPrimeTrs`.
- `Papers.«arxiv-2308.04747».isLocallyConfluent_trsStep_ternSigmaPrimeTrs_nat`,
  `Papers.«arxiv-2308.04747».isConfluent_trsStep_ternSigmaPrimeTrs_nat`,
  `Papers.«arxiv-2308.04747».isConfluent_trsStep_ternSigmaPrimeTrs`:
  confluence of `(ternLang, ternSigmaPrimeTrs)`.
- `Papers.«arxiv-2308.04747».existsUnique_ternaryAmalgNormalForm`,
  `Papers.«arxiv-2308.04747».ternaryAmalgNormalForm`,
  `Papers.«arxiv-2308.04747».ternaryAmalgNormalForm_spec`,
  `Papers.«arxiv-2308.04747».f2PolyEmbed`,
  `Papers.«arxiv-2308.04747».isNormalForm_litAmalgStep_f2PolyTermOne`,
  `Papers.«arxiv-2308.04747».isNormalForm_litAmalgStep_f2PolyTermTwo`,
  `Papers.«arxiv-2308.04747».amalgTermEval_f2PolyTermOne_eq_two`,
  `Papers.«arxiv-2308.04747».not_isConfluent_litAmalgStep_f2PolyEmbed`,
  `Papers.«arxiv-2308.04747».not_symmetric_reflTransGen_litAmalgStep_f2PolyEmbed`,
  `Papers.«arxiv-2308.04747».not_symmetric_reflTransGen_amalgStep_f2PolyEmbed`:
  unique normal forms for `AmalgStep` and concrete `(C1)` non-confluence and `ReflTransGen`
  non-symmetry witnesses on $\mathbb{F}_2[X] *_{\mathbb{F}_2} \mathbb{F}_2[Y]$.
- `Papers.«arxiv-2308.04747».hasStrongAmalgamation_ternaryRingVariety`,
  `Papers.«arxiv-2308.04747».hasBinaryStrongAmalgamation_ternaryRingVariety`,
  `Papers.«arxiv-2308.04747».isZeroIdeal_ternaryRingVariety_iff`,
  `Papers.«arxiv-2308.04747».isZeroIdeal_ternaryRingVariety_iff_of_nonempty`,
  `Papers.«arxiv-2308.04747».isZeroIdealDetermined_ternaryRingVariety`,
  `Papers.«arxiv-2308.04747».ternRingCatEquivVarietyAlg`,
  `Papers.«arxiv-2308.04747».instHasPushoutsTernRingCat`,
  `Papers.«arxiv-2308.04747».instHasEqualizersTernRingCat`,
  `Papers.«arxiv-2308.04747».pushout_strongAmalgamation_ternRingCat`.

## Source correspondence

- `main.tex`, lines 143–155 (Section 2 amalgamated reduction and
  Theorem 2.1): `f2PolyEmbed`, `f2PolyTermOne`, `f2PolyTermTwo`,
  `isNormalForm_litAmalgStep_f2PolyTermOne`, `isNormalForm_litAmalgStep_f2PolyTermTwo`,
  `amalgTermEval_f2PolyTermOne_eq_two`, `not_isConfluent_litAmalgStep_f2PolyEmbed`,
  `not_symmetric_reflTransGen_litAmalgStep_f2PolyEmbed`,
  `not_symmetric_reflTransGen_amalgStep_f2PolyEmbed`.
- `main.tex`, lines 202–224 (equations (3.1)–(3.4), conditions
  `(*)`–`(***)`, and Lemma 3.1): `ternSigmaTrs`, `ternSigmaPrimeTrs`,
  `not_joinable_ternSigmaTrs_zeroRquot`, `not_joinable_ternSigmaTrs_rquotZero`,
  `not_joinable_ternSigmaTrs_oneRquotSelf`, `not_joinable_ternSigmaTrs_rquotOneSelf`,
  `satisfiesCondStar_ternSigmaPrimeTrs`, `satisfiesCondDoubleStar_ternaryRingVariety`,
  `satisfiesCondTripleStar_ternSigmaPrimeTrs`, `isConfluent_trsStep_ternSigmaPrimeTrs_nat`,
  `isConfluent_trsStep_ternSigmaPrimeTrs`.
- `main.tex`, lines 225–231 (Theorems 3.2 and 3.3):
  `existsUnique_ternaryAmalgNormalForm`, `ternaryAmalgNormalForm`, `ternaryAmalgNormalForm_spec`,
  `hasStrongAmalgamation_ternaryRingVariety`, `hasBinaryStrongAmalgamation_ternaryRingVariety`,
  `ternRingCatEquivVarietyAlg`, `pushout_strongAmalgamation_ternRingCat`.
- `main.tex`, lines 232–255 (Theorems 3.4 and 3.5 and iterative
  `0`-ideal closure (3.5)): `isZeroIdeal_ternaryRingVariety_iff`,
  `isZeroIdeal_ternaryRingVariety_iff_of_nonempty`, `isZeroIdealDetermined_ternaryRingVariety`,
  `isZeroIdeal_iUnion_tauIter`.
-/

@[expose] public section

namespace Papers.arxiv_2308_04747

open CategoryTheory CategoryTheory.Limits FirstOrder FirstOrder.Language

universe u

/-! ### Unique Amalgamated Normal Forms and the `𝔽₂[X] *_{𝔽₂} 𝔽₂[Y]` Counterexample -/

section AmalgamatedNormalFormsAndCounterexample

/-- Every element `α : amalgFreeProd m` of an amalgamated free product of injective morphisms in
`VarietyAlg (trsVariety ternSigmaPrimeTrs)` over a nonempty index type `I` admits a unique
`AmalgStep ternSigmaPrimeTrs m`-normal form representing `α`. -/
theorem existsUnique_ternaryAmalgNormalForm {I : Type*} [Small.{u} I] [Nonempty I]
    {B : VarietyAlg (trsVariety.{0, u} ternSigmaPrimeTrs)}
    {A : I → VarietyAlg (trsVariety.{0, u} ternSigmaPrimeTrs)}
    {m : ∀ i, B ⟶ A i} (hm : ∀ i, Function.Injective (m i)) (α : amalgFreeProd m) :
    ∃! τ : ternLang.Term (AmalgUnion m),
      Relation.IsNormalForm (AmalgStep ternSigmaPrimeTrs m) τ ∧ amalgTermEval m τ = α :=
  existsUnique_amalgNormalForm hm isConfluent_trsStep_ternSigmaPrimeTrs_nat
    satisfiesCondStar_ternSigmaPrimeTrs satisfiesCondDoubleStar_trsVariety_ternSigmaPrimeTrs
    satisfiesCondTripleStar_ternSigmaPrimeTrs α

/-- Canonical `AmalgStep ternSigmaPrimeTrs m`-normal form representative of `α : amalgFreeProd m`
in `VarietyAlg (trsVariety ternSigmaPrimeTrs)`. -/
noncomputable def ternaryAmalgNormalForm {I : Type*} [Small.{u} I] [Nonempty I]
    {B : VarietyAlg (trsVariety.{0, u} ternSigmaPrimeTrs)}
    {A : I → VarietyAlg (trsVariety.{0, u} ternSigmaPrimeTrs)}
    {m : ∀ i, B ⟶ A i} (hm : ∀ i, Function.Injective (m i)) (α : amalgFreeProd m) :
    ternLang.Term (AmalgUnion m) :=
  amalgNormalForm hm isConfluent_trsStep_ternSigmaPrimeTrs_nat
    satisfiesCondStar_ternSigmaPrimeTrs satisfiesCondDoubleStar_trsVariety_ternSigmaPrimeTrs
    satisfiesCondTripleStar_ternSigmaPrimeTrs α

/-- Definitional expansion of `ternaryAmalgNormalForm`. -/
theorem ternaryAmalgNormalForm_def {I : Type*} [Small.{u} I] [Nonempty I]
    {B : VarietyAlg (trsVariety.{0, u} ternSigmaPrimeTrs)}
    {A : I → VarietyAlg (trsVariety.{0, u} ternSigmaPrimeTrs)}
    {m : ∀ i, B ⟶ A i} (hm : ∀ i, Function.Injective (m i)) (α : amalgFreeProd m) :
    ternaryAmalgNormalForm hm α =
      amalgNormalForm hm isConfluent_trsStep_ternSigmaPrimeTrs_nat
        satisfiesCondStar_ternSigmaPrimeTrs satisfiesCondDoubleStar_trsVariety_ternSigmaPrimeTrs
        satisfiesCondTripleStar_ternSigmaPrimeTrs α := rfl

/-- `ternaryAmalgNormalForm hm α` is in `AmalgStep ternSigmaPrimeTrs m`-normal form and evaluates
under `amalgTermEval m` to `α`. -/
theorem ternaryAmalgNormalForm_spec {I : Type*} [Small.{u} I] [Nonempty I]
    {B : VarietyAlg (trsVariety.{0, u} ternSigmaPrimeTrs)}
    {A : I → VarietyAlg (trsVariety.{0, u} ternSigmaPrimeTrs)}
    {m : ∀ i, B ⟶ A i} (hm : ∀ i, Function.Injective (m i)) (α : amalgFreeProd m) :
    Relation.IsNormalForm (AmalgStep ternSigmaPrimeTrs m) (ternaryAmalgNormalForm hm α) ∧
      amalgTermEval m (ternaryAmalgNormalForm hm α) = α :=
  amalgNormalForm_spec hm isConfluent_trsStep_ternSigmaPrimeTrs_nat
    satisfiesCondStar_ternSigmaPrimeTrs satisfiesCondDoubleStar_trsVariety_ternSigmaPrimeTrs
    satisfiesCondTripleStar_ternSigmaPrimeTrs α

/-- Bundle any associative unital ring `R` equipped with `TernaryRing.ofRing R` as an object of
`VarietyAlg (trsVariety ternSigmaPrimeTrs)`. -/
def ofRingPrimeVarietyAlg (R : Type u) [Ring R] :
    VarietyAlg (trsVariety.{0, u} ternSigmaPrimeTrs) :=
  let instTR : TernaryRing R := TernaryRing.ofRing R
  let instStr : ternLang.Structure R := @TernaryRing.toStructure R instTR
  ⟨@Bundled.mk ternLang.Structure R instStr, by
    rw [trsVariety_ternSigmaPrimeTrs]
    exact mem_ternaryRingVariety_iff.mpr ⟨instTR, rfl⟩⟩

/-- Definitional expansion of `ofRingPrimeVarietyAlg`. -/
theorem ofRingPrimeVarietyAlg_def (R : Type u) [Ring R] :
    (ofRingPrimeVarietyAlg R : Type u) = R := rfl

/-- Morphism `ofRingPrimeVarietyAlg R ⟶ ofRingPrimeVarietyAlg S` induced by a ring homomorphism
`f : R →+* S`. -/
def ofRingHomPrimeVarietyAlg {R S : Type u} [Ring R] [Ring S] (f : R →+* S) :
    ofRingPrimeVarietyAlg R ⟶ ofRingPrimeVarietyAlg S :=
  @ternaryRingHomEquivLangHom R S (TernaryRing.ofRing R) (TernaryRing.ofRing S)
    (TernaryRingHom.ofRingHom f)

/-- Pointwise evaluation of `ofRingHomPrimeVarietyAlg`. -/
@[simp, grind =]
theorem ofRingHomPrimeVarietyAlg_apply {R S : Type u} [Ring R] [Ring S] (f : R →+* S) (x : R) :
    ofRingHomPrimeVarietyAlg f x = f x := rfl

/-- Base algebra `ZMod 2` in `VarietyAlg (trsVariety ternSigmaPrimeTrs)` for the literal `(C1)`
amalgamated-rewriting witness. -/
def f2VarietyAlg : VarietyAlg (trsVariety.{0, 0} ternSigmaPrimeTrs) :=
  ofRingPrimeVarietyAlg (ZMod 2)

/-- Definitional expansion of `f2VarietyAlg`. -/
theorem f2VarietyAlg_def : f2VarietyAlg = ofRingPrimeVarietyAlg (ZMod 2) := rfl

/-- Two-factor family `Bool → VarietyAlg (trsVariety ternSigmaPrimeTrs)` with both factors equal to
`Polynomial (ZMod 2)`. -/
noncomputable def f2PolyFam : Bool → VarietyAlg (trsVariety.{0, 0} ternSigmaPrimeTrs) :=
  fun _ ↦ ofRingPrimeVarietyAlg (Polynomial (ZMod 2))

/-- Definitional expansion of `f2PolyFam`. -/
theorem f2PolyFam_def (b : Bool) :
    f2PolyFam b = ofRingPrimeVarietyAlg (Polynomial (ZMod 2)) := rfl

/-- Constant-polynomial embeddings `ZMod 2 ⟶ Polynomial (ZMod 2)` forming a binary amalgamation
span in `VarietyAlg (trsVariety ternSigmaPrimeTrs)`. -/
noncomputable def f2PolyEmbed (b : Bool) : f2VarietyAlg ⟶ f2PolyFam b :=
  ofRingHomPrimeVarietyAlg Polynomial.C

/-- Definitional expansion of `f2PolyEmbed`. -/
theorem f2PolyEmbed_def (b : Bool) :
    f2PolyEmbed b = ofRingHomPrimeVarietyAlg Polynomial.C := rfl

/-- Pointwise evaluation of `f2PolyEmbed`. -/
@[simp, grind =]
theorem f2PolyEmbed_apply (b : Bool) (c : ZMod 2) :
    f2PolyEmbed b c = (Polynomial.C c : Polynomial (ZMod 2)) := rfl

/-- Both legs of `f2PolyEmbed` are injective. -/
theorem f2PolyEmbed_injective (b : Bool) : Function.Injective (f2PolyEmbed b) := by
  intro x y h
  exact Polynomial.C_injective (R := ZMod 2) h

/-- Both legs of `f2PolyEmbed` are proper (non-surjective) embeddings of nontrivial ternary
rings. -/
theorem f2PolyEmbed_nontrivial_and_not_surjective (b : Bool) :
    Nontrivial f2VarietyAlg ∧ Nontrivial (f2PolyFam b) ∧ ¬ Function.Surjective (f2PolyEmbed b) := by
  refine ⟨inferInstanceAs (Nontrivial (ZMod 2)),
    inferInstanceAs (Nontrivial (Polynomial (ZMod 2))), fun hsurj ↦ ?_⟩
  obtain ⟨c, hc⟩ := hsurj (Polynomial.X : Polynomial (ZMod 2))
  let c₀ : ZMod 2 := c
  change (Polynomial.C c₀ : Polynomial (ZMod 2)) = Polynomial.X at hc
  have h1 := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff 1) hc
  rw [Polynomial.coeff_C_of_ne_zero one_ne_zero, Polynomial.coeff_X_one] at h1
  exact zero_ne_one h1

/-- Common source term `τ₀ = t(0, X, Y)` in `ternLang.Term (AmalgUnion f2PolyEmbed)`. -/
noncomputable def f2PolyTermZero : ternLang.Term (AmalgUnion f2PolyEmbed) :=
  ternOpTerm ternZeroTerm
    (.var (amalgIn f2PolyEmbed false (Polynomial.X : Polynomial (ZMod 2))))
    (.var (amalgIn f2PolyEmbed true (Polynomial.X : Polynomial (ZMod 2))))

/-- Definitional expansion of `f2PolyTermZero`. -/
theorem f2PolyTermZero_def :
    f2PolyTermZero =
      ternOpTerm ternZeroTerm
        (.var (amalgIn f2PolyEmbed false (Polynomial.X : Polynomial (ZMod 2))))
        (.var (amalgIn f2PolyEmbed true (Polynomial.X : Polynomial (ZMod 2)))) := rfl

/-- First divergent reduct `τ₁ = t(0_B, X, Y)` in `ternLang.Term (AmalgUnion f2PolyEmbed)`. -/
noncomputable def f2PolyTermOne : ternLang.Term (AmalgUnion f2PolyEmbed) :=
  ternOpTerm (.var (amalgInB f2PolyEmbed (0 : ZMod 2)))
    (.var (amalgIn f2PolyEmbed false (Polynomial.X : Polynomial (ZMod 2))))
    (.var (amalgIn f2PolyEmbed true (Polynomial.X : Polynomial (ZMod 2))))

/-- Definitional expansion of `f2PolyTermOne`. -/
theorem f2PolyTermOne_def :
    f2PolyTermOne =
      ternOpTerm (.var (amalgInB f2PolyEmbed (0 : ZMod 2)))
        (.var (amalgIn f2PolyEmbed false (Polynomial.X : Polynomial (ZMod 2))))
        (.var (amalgIn f2PolyEmbed true (Polynomial.X : Polynomial (ZMod 2)))) := rfl

/-- Second divergent reduct `τ₂ = Y` in `ternLang.Term (AmalgUnion f2PolyEmbed)`. -/
noncomputable def f2PolyTermTwo : ternLang.Term (AmalgUnion f2PolyEmbed) :=
  .var (amalgIn f2PolyEmbed true (Polynomial.X : Polynomial (ZMod 2)))

/-- Definitional expansion of `f2PolyTermTwo`. -/
theorem f2PolyTermTwo_def :
    f2PolyTermTwo = .var (amalgIn f2PolyEmbed true (Polynomial.X : Polynomial (ZMod 2))) := rfl

/-- `f2PolyTermOne` and `f2PolyTermTwo` are syntactically distinct terms. -/
theorem f2PolyTermOne_ne_f2PolyTermTwo : f2PolyTermOne ≠ f2PolyTermTwo := by
  intro h; simp [f2PolyTermOne, f2PolyTermTwo] at h

private theorem isNormalForm_litAmalgStep_var (x : AmalgUnion f2PolyEmbed) :
    Relation.IsNormalForm (LitAmalgStep ternSigmaPrimeTrs f2PolyEmbed) (.var x) := by
  intro u hu
  generalize heq : (Term.var x : ternLang.Term (AmalgUnion f2PolyEmbed)) = t₀ at hu
  cases hu with
  | @trsRoot l r hlr σ =>
    have hsz1 : termSize (l.subst σ) = 1 := by rw [← heq]; rfl
    have hsz2 := (two_le_termSize_lhs_of_satisfiesCondStar
      satisfiesCondStar_ternSigmaPrimeTrs hlr).trans (termSize_le_termSize_subst σ l)
    omega
  | opEval _ _ _ => cases heq
  | cong _ _ _ _ => cases heq

/-- `f2PolyTermTwo` (`Y`) is in normal form with respect to `LitAmalgStep`. -/
theorem isNormalForm_litAmalgStep_f2PolyTermTwo :
    Relation.IsNormalForm (LitAmalgStep ternSigmaPrimeTrs f2PolyEmbed) f2PolyTermTwo :=
  isNormalForm_litAmalgStep_var _

/-- `f2PolyTermOne` (`t(0_B, X, Y)`) is also in normal form with respect to the paper's literal
relation `LitAmalgStep`: no `(C)` rule matches `.var 0_B`, and `X`, `Y` lie in distinct factors
outside `ZMod 2`, blocking `(C1)`. -/
theorem isNormalForm_litAmalgStep_f2PolyTermOne :
    Relation.IsNormalForm (LitAmalgStep ternSigmaPrimeTrs f2PolyEmbed) f2PolyTermOne := by
  intro u hu
  generalize heq : f2PolyTermOne = t₀ at hu
  cases hu with
  | @trsRoot l r hlr σ =>
    exact not_subst_eq_ternOpTerm_var_of_mem_ternSigmaPrimeTrs hlr σ heq.symm
  | opEval f b a =>
    rw [f2PolyTermOne_def, ternOpTerm_eq_func_iff] at heq
    rcases heq with ⟨rfl, -, hts⟩
    have hf : (![.var (amalgInB f2PolyEmbed (0 : ZMod 2)),
        .var (amalgIn f2PolyEmbed false (Polynomial.X : Polynomial (ZMod 2))),
        .var (amalgIn f2PolyEmbed true (Polynomial.X : Polynomial (ZMod 2)))] :
          Fin 3 → ternLang.Term (AmalgUnion f2PolyEmbed)) =
        fun k ↦ .var (amalgIn f2PolyEmbed b (a k)) := eq_of_heq hts
    cases b
    · have h2 : amalgIn f2PolyEmbed true (Polynomial.X : Polynomial (ZMod 2)) =
          amalgIn f2PolyEmbed false (a 2) := Term.var.inj (congrFun hf 2)
      obtain ⟨c, hc, _⟩ := (amalgIn_eq_amalgIn_iff_of_ne f2PolyEmbed_injective
        Bool.false_ne_true.symm).mp h2
      let c₀ : ZMod 2 := c
      change (Polynomial.C c₀ : Polynomial (ZMod 2)) = Polynomial.X at hc
      have hcoeff := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff 1) hc
      rw [Polynomial.coeff_C_of_ne_zero one_ne_zero, Polynomial.coeff_X_one] at hcoeff
      exact zero_ne_one hcoeff
    · have h1 : amalgIn f2PolyEmbed false (Polynomial.X : Polynomial (ZMod 2)) =
          amalgIn f2PolyEmbed true (a 1) := Term.var.inj (congrFun hf 1)
      obtain ⟨c, hc, _⟩ := (amalgIn_eq_amalgIn_iff_of_ne f2PolyEmbed_injective
        Bool.false_ne_true).mp h1
      let c₀ : ZMod 2 := c
      change (Polynomial.C c₀ : Polynomial (ZMod 2)) = Polynomial.X at hc
      have hcoeff := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff 1) hc
      rw [Polynomial.coeff_C_of_ne_zero one_ne_zero, Polynomial.coeff_X_one] at hcoeff
      exact zero_ne_one hcoeff
  | cong f ts k hs =>
    rw [f2PolyTermOne_def, ternOpTerm_eq_func_iff] at heq
    rcases heq with ⟨rfl, -, hts⟩
    obtain rfl : (![.var (amalgInB f2PolyEmbed (0 : ZMod 2)),
      .var (amalgIn f2PolyEmbed false (Polynomial.X : Polynomial (ZMod 2))),
      .var (amalgIn f2PolyEmbed true (Polynomial.X : Polynomial (ZMod 2)))] :
        Fin 3 → ternLang.Term (AmalgUnion f2PolyEmbed)) = ts := eq_of_heq hts
    fin_cases k <;> exact isNormalForm_litAmalgStep_var _ _ hs

/-- One-step `LitAmalgStep` reduction `τ₀ = t(0, X, Y) ⇝ τ₁ = t(0_B, X, Y)` via `0`-ary `(C1)`. -/
theorem litAmalgStep_f2PolyTermZero_one :
    LitAmalgStep ternSigmaPrimeTrs f2PolyEmbed f2PolyTermZero f2PolyTermOne := by
  have hc := litAmalgStep_const (R := ternSigmaPrimeTrs) f2PolyEmbed false (0 : ternLang.Constants)
  rw [const_zero_term_eq] at hc
  have hc0 : ((0 : ternLang.Constants) : f2VarietyAlg) = (0 : ZMod 2) := rfl
  rw [hc0] at hc
  let ts : Fin 3 → ternLang.Term (AmalgUnion f2PolyEmbed) :=
    ![ternZeroTerm, .var (amalgIn f2PolyEmbed false Polynomial.X),
      .var (amalgIn f2PolyEmbed true Polynomial.X)]
  have hupd : Function.update ts 0 (.var (amalgInB f2PolyEmbed (0 : ZMod 2))) =
      ![.var (amalgInB f2PolyEmbed (0 : ZMod 2)),
        .var (amalgIn f2PolyEmbed false Polynomial.X),
        .var (amalgIn f2PolyEmbed true Polynomial.X)] := by
    ext i; fin_cases i <;> rfl
  simpa only [f2PolyTermZero, f2PolyTermOne, ternOpTerm_def, ts, hupd] using
    LitAmalgStep.cong TernFunc.tern ts 0 hc

/-- One-step `LitAmalgStep` reduction `τ₀ = t(0, X, Y) ⇝ τ₂ = Y` via `(C)`. -/
theorem litAmalgStep_f2PolyTermZero_two :
    LitAmalgStep ternSigmaPrimeTrs f2PolyEmbed f2PolyTermZero f2PolyTermTwo := by
  let σ : ℕ → ternLang.Term (AmalgUnion f2PolyEmbed) := fun
    | 0 => .var (amalgIn f2PolyEmbed false Polynomial.X)
    | _ => .var (amalgIn f2PolyEmbed true Polynomial.X)
  simpa [f2PolyTermZero, f2PolyTermTwo, σ, Term.subst] using
    LitAmalgStep.trsRoot zeroTern_mem_ternSigmaPrimeTrs σ

/-- Multi-step `LitAmalgStep` reductions from `f2PolyTermZero` to both `f2PolyTermOne` and
`f2PolyTermTwo`. -/
theorem reflTransGen_litAmalgStep_f2PolyTermZero :
    Relation.ReflTransGen (LitAmalgStep ternSigmaPrimeTrs f2PolyEmbed)
      f2PolyTermZero f2PolyTermOne ∧
    Relation.ReflTransGen (LitAmalgStep ternSigmaPrimeTrs f2PolyEmbed)
      f2PolyTermZero f2PolyTermTwo :=
  ⟨.single litAmalgStep_f2PolyTermZero_one, .single litAmalgStep_f2PolyTermZero_two⟩

/-- `f2PolyTermOne` and `f2PolyTermTwo` evaluate under `amalgTermEval f2PolyEmbed` to the exact
same element of the amalgamated free product $\mathbb{F}_2[X] *_{\mathbb{F}_2} \mathbb{F}_2[Y]$. -/
theorem amalgTermEval_f2PolyTermOne_eq_two :
    amalgTermEval f2PolyEmbed f2PolyTermOne = amalgTermEval f2PolyEmbed f2PolyTermTwo := by
  have hnt : Nontrivial f2VarietyAlg := inferInstanceAs (Nontrivial (ZMod 2))
  have hν : Function.Injective (fun c : ternLang.Constants ↦ (c : f2VarietyAlg)) :=
    satisfiesCondDoubleStar_trsVariety_ternSigmaPrimeTrs ⟨0⟩ f2VarietyAlg.toBundled
      f2VarietyAlg.mem hnt
  have hc0 : AmalgStep ternSigmaPrimeTrs f2PolyEmbed
      (.var (amalgInB f2PolyEmbed (0 : ZMod 2))) ternZeroTerm := by
    have hraw := AmalgStep.constNorm (R := ternSigmaPrimeTrs) (m := f2PolyEmbed) hν
      (0 : ternLang.Constants)
    rw [const_zero_term_eq] at hraw
    exact hraw
  let ts : Fin 3 → ternLang.Term (AmalgUnion f2PolyEmbed) :=
    ![.var (amalgInB f2PolyEmbed (0 : ZMod 2)),
      .var (amalgIn f2PolyEmbed false Polynomial.X),
      .var (amalgIn f2PolyEmbed true Polynomial.X)]
  have hupd : Function.update ts 0 ternZeroTerm =
      ![ternZeroTerm, .var (amalgIn f2PolyEmbed false Polynomial.X),
        .var (amalgIn f2PolyEmbed true Polynomial.X)] := by
    ext i; fin_cases i <;> rfl
  have hstep₁ : AmalgStep ternSigmaPrimeTrs f2PolyEmbed f2PolyTermOne f2PolyTermZero := by
    simpa only [f2PolyTermOne, f2PolyTermZero, ternOpTerm_def, ts, hupd] using
      AmalgStep.cong TernFunc.tern ts 0 hc0
  have hstep₂ : AmalgStep ternSigmaPrimeTrs f2PolyEmbed f2PolyTermZero f2PolyTermTwo :=
    amalgStep_of_trsStep (trsStep_ternSigmaPrimeTrs_zeroTern _ _)
  exact (amalgTermEval_eq_of_amalgStep hstep₁).trans (amalgTermEval_eq_of_amalgStep hstep₂)

/-- The paper's literal amalgamated reduction relation `LitAmalgStep ternSigmaPrimeTrs f2PolyEmbed`
is not confluent on $\mathbb{F}_2[X] *_{\mathbb{F}_2} \mathbb{F}_2[Y]$. -/
theorem not_isConfluent_litAmalgStep_f2PolyEmbed :
    ¬ Relation.IsConfluent (LitAmalgStep ternSigmaPrimeTrs f2PolyEmbed) := by
  intro hconf
  have hj := hconf.isLocallyConfluent _ _ _
    litAmalgStep_f2PolyTermZero_one litAmalgStep_f2PolyTermZero_two
  exact f2PolyTermOne_ne_f2PolyTermTwo
    (Relation.eq_of_joinable_of_isNormalForm hj
      isNormalForm_litAmalgStep_f2PolyTermOne isNormalForm_litAmalgStep_f2PolyTermTwo)

/-- The reflexive-transitive closure of the literal amalgamated reduction relation
`LitAmalgStep ternSigmaPrimeTrs f2PolyEmbed` on $\mathbb{F}_2[X] *_{\mathbb{F}_2} \mathbb{F}_2[Y]$
is not symmetric. -/
theorem not_symmetric_reflTransGen_litAmalgStep_f2PolyEmbed :
    ¬ Std.Symm (Relation.ReflTransGen (LitAmalgStep ternSigmaPrimeTrs f2PolyEmbed)) := by
  intro ⟨hsym⟩
  rcases Relation.ReflTransGen.cases_head
      (hsym _ _ (.single litAmalgStep_f2PolyTermZero_two)) with heq | ⟨u, hstep, _⟩
  · rw [f2PolyTermTwo_def, f2PolyTermZero_def, ternOpTerm_def] at heq
    cases heq
  · exact isNormalForm_litAmalgStep_f2PolyTermTwo u hstep

/-- The reflexive-transitive closure of the normalized amalgamated reduction relation
`AmalgStep ternSigmaPrimeTrs f2PolyEmbed` on $\mathbb{F}_2[X] *_{\mathbb{F}_2} \mathbb{F}_2[Y]$
is not symmetric. -/
theorem not_symmetric_reflTransGen_amalgStep_f2PolyEmbed :
    ¬ Std.Symm (Relation.ReflTransGen (AmalgStep ternSigmaPrimeTrs f2PolyEmbed)) :=
  not_symmetric_reflTransGen_of_isTerminating
    (isTerminating_amalgStep satisfiesCondStar_ternSigmaPrimeTrs)
    ⟨f2PolyTermZero, f2PolyTermTwo,
      amalgStep_of_trsStep (trsStep_ternSigmaPrimeTrs_zeroTern _ _)⟩

end AmalgamatedNormalFormsAndCounterexample

/-! ### Strong Amalgamation, `0`-Ideals, `0`-Ideal Determinacy, and Categorical Equivalence -/

section StrongAmalgamationAndZeroIdeals

private theorem hasStrongAmalgamation_of_eq {L : FirstOrder.Language.{0, 0}}
    {K₁ K₂ : Set (Bundled.{u} L.Structure)}
    (hK : K₁ = K₂) (hSA : HasStrongAmalgamation K₁) : HasStrongAmalgamation K₂ :=
  hK ▸ hSA

/-- Indexed strong amalgamation property for `ternaryRingVariety`. -/
theorem hasStrongAmalgamation_ternaryRingVariety :
    HasStrongAmalgamation ternaryRingVariety.{u} :=
  hasStrongAmalgamation_of_eq trsVariety_ternSigmaPrimeTrs
    (hasStrongAmalgamation_trsVariety isConfluent_trsStep_ternSigmaPrimeTrs_nat
      satisfiesCondStar_ternSigmaPrimeTrs satisfiesCondDoubleStar_trsVariety_ternSigmaPrimeTrs
      satisfiesCondTripleStar_ternSigmaPrimeTrs)

/-- Binary strong amalgamation property for `ternaryRingVariety`. -/
theorem hasBinaryStrongAmalgamation_ternaryRingVariety :
    HasBinaryStrongAmalgamation ternaryRingVariety.{u} :=
  hasStrongAmalgamation_iff_binary.mp hasStrongAmalgamation_ternaryRingVariety

/-- `tau1Term` is a Gumm–Ursini `0`-ideal term in `ternaryRingVariety`. -/
theorem isZeroIdealTerm_tau1Term :
    IsZeroIdealTerm ternaryRingVariety.{u} (0 : ternLang.Constants) tau1Term := by
  intro A hA x
  obtain ⟨inst, hstr⟩ := mem_ternaryRingVariety_iff.mp hA
  change @Term.realize ternLang A.α A.str _
    (Sum.elim x fun _ ↦ @Language.Structure.funMap ternLang A.α A.str 0 TernFunc.zero default)
    tau1Term = @Language.Structure.funMap ternLang A.α A.str 0 TernFunc.zero default
  rw [← hstr]
  let _ : TernaryRing A.α := inst
  change tau1Term.realize (Sum.elim x fun _ ↦ (0 : A.α)) = (0 : A.α)
  simp

/-- `tau2Term` is a Gumm–Ursini `0`-ideal term in `ternaryRingVariety`. -/
theorem isZeroIdealTerm_tau2Term :
    IsZeroIdealTerm ternaryRingVariety.{u} (0 : ternLang.Constants) tau2Term := by
  intro A hA x
  obtain ⟨inst, hstr⟩ := mem_ternaryRingVariety_iff.mp hA
  change @Term.realize ternLang A.α A.str _
    (Sum.elim x fun _ ↦ @Language.Structure.funMap ternLang A.α A.str 0 TernFunc.zero default)
    tau2Term = @Language.Structure.funMap ternLang A.α A.str 0 TernFunc.zero default
  rw [← hstr]
  let _ : TernaryRing A.α := inst
  change tau2Term.realize (Sum.elim x fun _ ↦ (0 : A.α)) = (0 : A.α)
  simp

/-- `tau3Term` is a Gumm–Ursini `0`-ideal term in `ternaryRingVariety`. -/
theorem isZeroIdealTerm_tau3Term :
    IsZeroIdealTerm ternaryRingVariety.{u} (0 : ternLang.Constants) tau3Term := by
  intro A hA x
  obtain ⟨inst, hstr⟩ := mem_ternaryRingVariety_iff.mp hA
  change @Term.realize ternLang A.α A.str _
    (Sum.elim x fun _ ↦ @Language.Structure.funMap ternLang A.α A.str 0 TernFunc.zero default)
    tau3Term = @Language.Structure.funMap ternLang A.α A.str 0 TernFunc.zero default
  rw [← hstr]
  let _ : TernaryRing A.α := inst
  change tau3Term.realize (Sum.elim x fun _ ↦ (0 : A.α)) = (0 : A.α)
  simp

/-- Complete characterization of Gumm–Ursini `0`-ideals on `[TernaryRing R]`: a subset `I : Set R`
is a `0`-ideal of `ternaryRingVariety` if and only if `I` is nonempty and `IsTauClosed I`. -/
theorem isZeroIdeal_ternaryRingVariety_iff {R : Type u} [TernaryRing R] (I : Set R) :
    IsZeroIdeal ternaryRingVariety.{u} (0 : ternLang.Constants) I ↔
      I.Nonempty ∧ IsTauClosed I := by
  refine ⟨fun hI ↦ ?_, fun ⟨hI_ne, hI⟩ ↦ ?_⟩
  · have h0 : (0 : R) ∈ I := zero_mem_of_isZeroIdeal hI
    refine ⟨⟨0, h0⟩, fun a₁ a₂ a₃ h₁ h₂ h₃ hh₁ hh₂ hh₃ ↦ ⟨?_, ?_, ?_⟩⟩
    · simpa [realize_tau1Term] using
        hI tau1Term isZeroIdealTerm_tau1Term ![a₁] ![h₁] fun k ↦ by fin_cases k; exact hh₁
    · simpa [realize_tau2Term] using
        hI tau2Term isZeroIdealTerm_tau2Term ![a₁, a₂, a₃] ![h₁] fun k ↦ by fin_cases k; exact hh₁
    · simpa [realize_tau3Term] using
        hI tau3Term isZeroIdealTerm_tau3Term ![a₁, a₂, a₃] ![h₁, h₂, h₃]
          fun k ↦ by fin_cases k <;> assumption
  · let A : VarietyAlg ternaryRingVariety.{u} :=
      VarietyAlg.of R (mem_ternaryRingVariety_iff.mpr ⟨‹TernaryRing R›, rfl⟩)
    let θ : ternLang.Congruence R := congruenceOfTauClosed hI_ne hI
    have hzc : zeroClass (0 : ternLang.Constants) θ = I :=
      ternZeroClass_congruenceOfTauClosed hI_ne hI
    rw [← hzc]
    exact isZeroIdeal_zeroClass ternaryRingVariety.{u} (0 : ternLang.Constants) A θ

/-- Chajda–Halaš `0`-ideal characterization for nonempty subsets: a nonempty subset `I` of a
ternary ring `R` is a Gumm–Ursini `0`-ideal if and only if `IsTauClosed I`. -/
theorem isZeroIdeal_ternaryRingVariety_iff_of_nonempty {R : Type u} [TernaryRing R] {I : Set R}
    (hI : I.Nonempty) :
    IsZeroIdeal ternaryRingVariety.{u} (0 : ternLang.Constants) I ↔ IsTauClosed I := by
  rw [isZeroIdeal_ternaryRingVariety_iff]
  exact and_iff_right hI

/-- For any nonempty subset `Y` of a ternary ring `S`, the iterative closure `⋃ n, tauIter Y n` is
a Gumm–Ursini `0`-ideal in `ternaryRingVariety`. -/
theorem isZeroIdeal_iUnion_tauIter {S : Type u} [TernaryRing S] {Y : Set S} (hY : Y.Nonempty) :
    IsZeroIdeal ternaryRingVariety.{u} (0 : ternLang.Constants) (⋃ n : ℕ, tauIter Y n) :=
  (isZeroIdeal_ternaryRingVariety_iff _).mpr
    ⟨iUnion_tauIter_nonempty hY, isTauClosed_iUnion_tauIter Y⟩

/-- Minimality of `⋃ n, tauIter Y n` among Gumm–Ursini `0`-ideals containing `Y`. -/
theorem iUnion_tauIter_subset_of_isZeroIdeal {S : Type u} [TernaryRing S] {Y Z : Set S}
    (hYZ : Y ⊆ Z) (hZ : IsZeroIdeal ternaryRingVariety.{u} (0 : ternLang.Constants) Z) :
    (⋃ n : ℕ, tauIter Y n) ⊆ Z :=
  iUnion_tauIter_subset_of_isTauClosed hYZ ((isZeroIdeal_ternaryRingVariety_iff Z).mp hZ).2

/-- Explicit `TernaryRing` structure extracted computably from an object
`A : VarietyAlg ternaryRingVariety.{u}` (kept as an explicit `def` rather than a global `instance`
to avoid `ternLang.Structure` diamonds with `VarietyAlg.instStructure`). -/
@[instance_reducible]
def varietyAlgToTernaryRing (A : VarietyAlg ternaryRingVariety.{u}) : TernaryRing A where
  zero := Language.Structure.funMap (L := ternLang) TernFunc.zero Fin.elim0
  one := Language.Structure.funMap (L := ternLang) TernFunc.one Fin.elim0
  tern a b c := Language.Structure.funMap (L := ternLang) TernFunc.tern ![a, b, c]
  rquot a b c := Language.Structure.funMap (L := ternLang) TernFunc.rquot ![a, b, c]
  zero_tern x y := by
    obtain ⟨inst, hstr⟩ := mem_ternaryRingVariety_iff.mp A.mem
    change @Language.Structure.funMap ternLang A A.toBundled.str 3 TernFunc.tern
      ![@Language.Structure.funMap ternLang A A.toBundled.str 0 TernFunc.zero Fin.elim0, x, y] = y
    rw [← hstr]
    exact @TernaryRing.zero_tern A inst x y
  tern_zero x y := by
    obtain ⟨inst, hstr⟩ := mem_ternaryRingVariety_iff.mp A.mem
    change @Language.Structure.funMap ternLang A A.toBundled.str 3 TernFunc.tern
      ![x, @Language.Structure.funMap ternLang A A.toBundled.str 0 TernFunc.zero Fin.elim0, y] = y
    rw [← hstr]
    exact @TernaryRing.tern_zero A inst x y
  one_tern_zero x := by
    obtain ⟨inst, hstr⟩ := mem_ternaryRingVariety_iff.mp A.mem
    change @Language.Structure.funMap ternLang A A.toBundled.str 3 TernFunc.tern
      ![@Language.Structure.funMap ternLang A A.toBundled.str 0 TernFunc.one Fin.elim0, x,
        @Language.Structure.funMap ternLang A A.toBundled.str 0 TernFunc.zero Fin.elim0] = x
    rw [← hstr]
    exact @TernaryRing.one_tern_zero A inst x
  tern_one_zero x := by
    obtain ⟨inst, hstr⟩ := mem_ternaryRingVariety_iff.mp A.mem
    change @Language.Structure.funMap ternLang A A.toBundled.str 3 TernFunc.tern
      ![x, @Language.Structure.funMap ternLang A A.toBundled.str 0 TernFunc.one Fin.elim0,
        @Language.Structure.funMap ternLang A A.toBundled.str 0 TernFunc.zero Fin.elim0] = x
    rw [← hstr]
    exact @TernaryRing.tern_one_zero A inst x
  rquot_tern x y z := by
    obtain ⟨inst, hstr⟩ := mem_ternaryRingVariety_iff.mp A.mem
    let txz := @Language.Structure.funMap ternLang A A.toBundled.str 3 TernFunc.tern ![x, y, z]
    change @Language.Structure.funMap ternLang A A.toBundled.str 3 TernFunc.rquot ![x, y, txz] = z
    dsimp only [txz]
    rw [← hstr]
    exact @TernaryRing.rquot_tern A inst x y z
  tern_rquot x y z := by
    obtain ⟨inst, hstr⟩ := mem_ternaryRingVariety_iff.mp A.mem
    let qxz := @Language.Structure.funMap ternLang A A.toBundled.str 3 TernFunc.rquot ![x, y, z]
    change @Language.Structure.funMap ternLang A A.toBundled.str 3 TernFunc.tern ![x, y, qxz] = z
    dsimp only [qxz]
    rw [← hstr]
    exact @TernaryRing.tern_rquot A inst x y z

/-- `varietyAlgToTernaryRing A` induces the exact `ternLang.Structure` carried by `A`. -/
theorem toStructure_varietyAlgToTernaryRing (A : VarietyAlg ternaryRingVariety.{u}) :
    @TernaryRing.toStructure A (varietyAlgToTernaryRing A) = A.toBundled.str := by
  apply Language.Structure.ext
  · funext n f v
    cases f
    · change @Language.Structure.funMap ternLang A A.toBundled.str 0 .zero Fin.elim0 =
        @Language.Structure.funMap ternLang A A.toBundled.str 0 .zero v
      exact congrArg _ (Subsingleton.elim _ _)
    · change @Language.Structure.funMap ternLang A A.toBundled.str 0 .one Fin.elim0 =
        @Language.Structure.funMap ternLang A A.toBundled.str 0 .one v
      exact congrArg _ (Subsingleton.elim _ _)
    · change @Language.Structure.funMap ternLang A A.toBundled.str 3 .tern ![v 0, v 1, v 2] =
        @Language.Structure.funMap ternLang A A.toBundled.str 3 .tern v
      exact congrArg _ (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)
    · change @Language.Structure.funMap ternLang A A.toBundled.str 3 .rquot ![v 0, v 1, v 2] =
        @Language.Structure.funMap ternLang A A.toBundled.str 3 .rquot v
      exact congrArg _ (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)
  · funext _ r; exact r.elim

/-- Characterization of Gumm–Ursini `0`-ideals directly on `A : VarietyAlg ternaryRingVariety.{u}`
in terms of `IsTauClosed`. -/
theorem isZeroIdeal_varietyAlg_ternaryRingVariety_iff (A : VarietyAlg ternaryRingVariety.{u})
    (I : Set A) :
    IsZeroIdeal ternaryRingVariety.{u} (0 : ternLang.Constants) I ↔
      I.Nonempty ∧ @IsTauClosed A (varietyAlgToTernaryRing A) I := by
  change @IsZeroIdeal ternLang ternaryRingVariety.{u} 0 A A.toBundled.str I ↔ _
  rw [← toStructure_varietyAlgToTernaryRing A]
  exact @isZeroIdeal_ternaryRingVariety_iff A (varietyAlgToTernaryRing A) I

/-- The variety of ternary rings is `0`-ideal-determined in the sense of Gumm and Ursini. -/
theorem isZeroIdealDetermined_ternaryRingVariety :
    IsZeroIdealDetermined ternaryRingVariety.{u} (0 : ternLang.Constants) := by
  intro A
  change (∀ θ₁ θ₂ : @Language.Congruence ternLang A A.toBundled.str,
      @zeroClass ternLang 0 A A.toBundled.str θ₁ =
        @zeroClass ternLang 0 A A.toBundled.str θ₂ → θ₁ = θ₂) ∧
    ∀ J : Set A, @IsZeroIdeal ternLang ternaryRingVariety.{u} 0 A A.toBundled.str J →
      ∃ θ : @Language.Congruence ternLang A A.toBundled.str,
        @zeroClass ternLang 0 A A.toBundled.str θ = J
  rw [← toStructure_varietyAlgToTernaryRing A]
  let inst : TernaryRing A := varietyAlgToTernaryRing A
  refine ⟨fun θ₁ θ₂ hθ ↦ @congruence_ext_ternZeroClass A inst θ₁ θ₂ hθ, fun J hJ ↦ ?_⟩
  obtain ⟨hJ_ne, hJ_tau⟩ := (@isZeroIdeal_ternaryRingVariety_iff A inst J).mp hJ
  exact ⟨@congruenceOfTauClosed A inst J hJ_ne hJ_tau,
    @ternZeroClass_congruenceOfTauClosed A inst J hJ_ne hJ_tau⟩

end StrongAmalgamationAndZeroIdeals

/-! ### Equivalence `TernRingCat.{u} ≌ VarietyAlg ternaryRingVariety.{u}` and Categorical Limits -/

section CategoricalEquivalence

/-- Functor `TernRingCat.{u} ⥤ VarietyAlg ternaryRingVariety.{u}` viewing every Chajda–Halaš
ternary ring as a model in `ternaryRingVariety`. -/
def ternRingCatToVarietyAlg : TernRingCat.{u} ⥤ VarietyAlg ternaryRingVariety.{u} where
  obj R := VarietyAlg.of (R : Type u) (by exact mem_ternaryRingVariety_iff.mpr ⟨R.str, rfl⟩)
  map {R S} f := ternaryRingHomEquivLangHom R S f.hom
  map_id _ := by exact Language.Hom.ext fun _ ↦ rfl
  map_comp _ _ := by exact Language.Hom.ext fun _ ↦ rfl

/-- Definitional expansion of `ternRingCatToVarietyAlg` on carriers. -/
theorem ternRingCatToVarietyAlg_obj_coe (R : TernRingCat.{u}) :
    (ternRingCatToVarietyAlg.obj R : Type u) = R := rfl

/-- Pointwise evaluation of `ternRingCatToVarietyAlg.map`. -/
@[simp, grind =]
theorem ternRingCatToVarietyAlg_map_apply {R S : TernRingCat.{u}} (f : R ⟶ S) (x : R) :
    ternRingCatToVarietyAlg.map f x = f x := rfl

/-- Inverse functor `VarietyAlg ternaryRingVariety.{u} ⥤ TernRingCat.{u}` equipping every model in
`ternaryRingVariety` with `varietyAlgToTernaryRing`. -/
def varietyAlgToTernRingCat : VarietyAlg ternaryRingVariety.{u} ⥤ TernRingCat.{u} where
  obj A := @TernRingCat.of A (varietyAlgToTernaryRing A)
  map {A B} g :=
    @TernRingCat.ofHom A B (varietyAlgToTernaryRing A) (varietyAlgToTernaryRing B)
      (@TernaryRingHom.mk A B (varietyAlgToTernaryRing A) (varietyAlgToTernaryRing B) g
        (by
          exact (g.map_fun TernFunc.zero Fin.elim0).trans
            (congrArg (Language.Structure.funMap (L := ternLang) TernFunc.zero)
              (Subsingleton.elim _ _)))
        (by
          exact (g.map_fun TernFunc.one Fin.elim0).trans
            (congrArg (Language.Structure.funMap (L := ternLang) TernFunc.one)
              (Subsingleton.elim _ _)))
        (fun a b c ↦ by
          exact (g.map_fun TernFunc.tern ![a, b, c]).trans
            (congrArg (Language.Structure.funMap (L := ternLang) TernFunc.tern)
              (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)))
        (fun a b c ↦ by
          exact (g.map_fun TernFunc.rquot ![a, b, c]).trans
            (congrArg (Language.Structure.funMap (L := ternLang) TernFunc.rquot)
              (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl))))
  map_id A := by
    apply TernRingCat.hom_ext
    exact @TernaryRingHom.ext A A (varietyAlgToTernaryRing A) (varietyAlgToTernaryRing A) _ _ rfl
  map_comp {A B C} _ _ := by
    apply TernRingCat.hom_ext
    exact @TernaryRingHom.ext A C (varietyAlgToTernaryRing A) (varietyAlgToTernaryRing C) _ _ rfl

/-- Definitional expansion of `varietyAlgToTernRingCat` on carriers. -/
theorem varietyAlgToTernRingCat_obj_coe (A : VarietyAlg ternaryRingVariety.{u}) :
    (varietyAlgToTernRingCat.obj A : Type u) = A := rfl

/-- Pointwise evaluation of `varietyAlgToTernRingCat.map`. -/
@[simp, grind =]
theorem varietyAlgToTernRingCat_map_apply {A B : VarietyAlg ternaryRingVariety.{u}} (g : A ⟶ B)
    (x : A) : varietyAlgToTernRingCat.map g x = g x := rfl

/-- Component isomorphism `R ≅ varietyAlgToTernRingCat.obj (ternRingCatToVarietyAlg.obj R)` for the
unit of `ternRingCatEquivVarietyAlg`. -/
def ternRingUnitIsoApp (R : TernRingCat.{u}) :
    R ≅ varietyAlgToTernRingCat.obj (ternRingCatToVarietyAlg.obj R) where
  hom := @TernRingCat.ofHom R R R.str (varietyAlgToTernaryRing (ternRingCatToVarietyAlg.obj R))
    (@TernaryRingHom.mk R R R.str (varietyAlgToTernaryRing (ternRingCatToVarietyAlg.obj R)) id
      (by rfl) (by rfl) (fun _ _ _ ↦ by rfl) (fun _ _ _ ↦ by rfl))
  inv := @TernRingCat.ofHom R R (varietyAlgToTernaryRing (ternRingCatToVarietyAlg.obj R)) R.str
    (@TernaryRingHom.mk R R (varietyAlgToTernaryRing (ternRingCatToVarietyAlg.obj R)) R.str id
      (by rfl) (by rfl) (fun _ _ _ ↦ by rfl) (fun _ _ _ ↦ by rfl))
  hom_inv_id := by apply TernRingCat.hom_ext; ext; rfl
  inv_hom_id := by apply TernRingCat.hom_ext; ext; rfl

/-- Component isomorphism `ternRingCatToVarietyAlg.obj (varietyAlgToTernRingCat.obj A) ≅ A` for the
counit of `ternRingCatEquivVarietyAlg`. -/
def ternRingCounitIsoApp (A : VarietyAlg ternaryRingVariety.{u}) :
    ternRingCatToVarietyAlg.obj (varietyAlgToTernRingCat.obj A) ≅ A where
  hom :=
    { toFun := id
      map_fun' := fun {n} fn v ↦ by
        cases fn
        · change @Language.Structure.funMap ternLang A A.toBundled.str 0 .zero Fin.elim0 =
            @Language.Structure.funMap ternLang A A.toBundled.str 0 .zero (id ∘ v)
          exact congrArg _ (Subsingleton.elim _ _)
        · change @Language.Structure.funMap ternLang A A.toBundled.str 0 .one Fin.elim0 =
            @Language.Structure.funMap ternLang A A.toBundled.str 0 .one (id ∘ v)
          exact congrArg _ (Subsingleton.elim _ _)
        · change @Language.Structure.funMap ternLang A A.toBundled.str 3 .tern ![v 0, v 1, v 2] =
            @Language.Structure.funMap ternLang A A.toBundled.str 3 .tern (id ∘ v)
          exact congrArg _ (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)
        · change @Language.Structure.funMap ternLang A A.toBundled.str 3 .rquot ![v 0, v 1, v 2] =
            @Language.Structure.funMap ternLang A A.toBundled.str 3 .rquot (id ∘ v)
          exact congrArg _ (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)
      map_rel' := fun {_} r _ _ ↦ r.elim }
  inv :=
    { toFun := id
      map_fun' := fun {n} fn v ↦ by
        cases fn
        · change @Language.Structure.funMap ternLang A A.toBundled.str 0 .zero v =
            @Language.Structure.funMap ternLang A A.toBundled.str 0 .zero Fin.elim0
          exact congrArg _ (Subsingleton.elim _ _)
        · change @Language.Structure.funMap ternLang A A.toBundled.str 0 .one v =
            @Language.Structure.funMap ternLang A A.toBundled.str 0 .one Fin.elim0
          exact congrArg _ (Subsingleton.elim _ _)
        · change @Language.Structure.funMap ternLang A A.toBundled.str 3 .tern v =
            @Language.Structure.funMap ternLang A A.toBundled.str 3 .tern ![v 0, v 1, v 2]
          exact congrArg _ (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)
        · change @Language.Structure.funMap ternLang A A.toBundled.str 3 .rquot v =
            @Language.Structure.funMap ternLang A A.toBundled.str 3 .rquot ![v 0, v 1, v 2]
          exact congrArg _ (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)
      map_rel' := fun {_} r _ _ ↦ r.elim }
  hom_inv_id := by exact Language.Hom.ext fun _ ↦ rfl
  inv_hom_id := by exact Language.Hom.ext fun _ ↦ rfl

/-- Explicit categorical equivalence `TernRingCat.{u} ≌ VarietyAlg ternaryRingVariety.{u}` whose
unit and counit act as the identity map on underlying carriers. -/
def ternRingCatEquivVarietyAlg : TernRingCat.{u} ≌ VarietyAlg ternaryRingVariety.{u} where
  functor := ternRingCatToVarietyAlg.{u}
  inverse := varietyAlgToTernRingCat.{u}
  unitIso := NatIso.ofComponents ternRingUnitIsoApp fun _ ↦ by
    apply TernRingCat.hom_ext; ext; rfl
  counitIso := NatIso.ofComponents ternRingCounitIsoApp fun _ ↦ by
    exact Language.Hom.ext fun _ ↦ rfl
  functor_unitIso_comp _ := by exact Language.Hom.ext fun _ ↦ rfl

/-- `ternRingCatToVarietyAlg` is an equivalence of categories. -/
instance instIsEquivalenceTernRingCatToVarietyAlg :
    ternRingCatToVarietyAlg.{u}.IsEquivalence :=
  ternRingCatEquivVarietyAlg.isEquivalence_functor

/-- `varietyAlgToTernRingCat` is an equivalence of categories. -/
instance instIsEquivalenceVarietyAlgToTernRingCat :
    varietyAlgToTernRingCat.{u}.IsEquivalence :=
  ternRingCatEquivVarietyAlg.isEquivalence_inverse

/-- `TernRingCat.{u}` has all pushouts, transferred across `ternRingCatEquivVarietyAlg`. -/
instance instHasPushoutsTernRingCat : HasPushouts TernRingCat.{u} :=
  Adjunction.hasColimitsOfShape_of_equivalence ternRingCatToVarietyAlg.{u}

/-- `TernRingCat.{u}` has all equalizers, transferred across `ternRingCatEquivVarietyAlg`. -/
instance instHasEqualizersTernRingCat : HasEqualizers TernRingCat.{u} :=
  Adjunction.hasLimitsOfShape_of_equivalence ternRingCatToVarietyAlg.{u}

/-- Binary strong amalgamation witness in `TernRingCat.{u}` for any pair of injective ternary ring
morphisms `m₁ : B ⟶ A₁`, `m₂ : B ⟶ A₂`. -/
theorem exists_strongAmalgam_ternRingCat {B A₁ A₂ : TernRingCat.{u}}
    (m₁ : B ⟶ A₁) (m₂ : B ⟶ A₂) (hm₁ : Function.Injective m₁.hom)
    (hm₂ : Function.Injective m₂.hom) :
    ∃ (D : TernRingCat.{u}) (n₁ : A₁ ⟶ D) (n₂ : A₂ ⟶ D),
      Function.Injective n₁.hom ∧ Function.Injective n₂.hom ∧ m₁ ≫ n₁ = m₂ ≫ n₂ ∧
      ∀ (a₁ : A₁) (a₂ : A₂), n₁ a₁ = n₂ a₂ → ∃ b : B, m₁ b = a₁ ∧ m₂ b = a₂ := by
  obtain ⟨D, n₁, n₂, hn₁, hn₂, hcomm, hdisj⟩ :=
    hasBinaryStrongAmalgamation_ternaryRingVariety
      (ternRingCatToVarietyAlg.map m₁) (ternRingCatToVarietyAlg.map m₂) hm₁ hm₂
  refine ⟨varietyAlgToTernRingCat.obj D,
    (ternRingUnitIsoApp A₁).hom ≫ varietyAlgToTernRingCat.map n₁,
    (ternRingUnitIsoApp A₂).hom ≫ varietyAlgToTernRingCat.map n₂,
    fun x y h ↦ hn₁ h, fun x y h ↦ hn₂ h, ?_, fun a₁ a₂ h ↦ hdisj a₁ a₂ h⟩
  apply TernRingCat.hom_ext; ext b
  exact DFunLike.congr_fun hcomm b

/-- Strong amalgamation property for categorical pushouts of monomorphisms in `TernRingCat.{u}`:
both pushout coprojections `pushout.inl m₁ m₂` and `pushout.inr m₁ m₂` are monomorphisms with
injective underlying maps, and their images intersect exclusively along the image of `B`. -/
theorem pushout_strongAmalgamation_ternRingCat {B A₁ A₂ : TernRingCat.{u}}
    (m₁ : B ⟶ A₁) (m₂ : B ⟶ A₂) [Mono m₁] [Mono m₂] :
    Mono (pushout.inl m₁ m₂) ∧ Mono (pushout.inr m₁ m₂) ∧
    Function.Injective (pushout.inl m₁ m₂).hom ∧ Function.Injective (pushout.inr m₁ m₂).hom ∧
    ∀ (a₁ : A₁) (a₂ : A₂),
      pushout.inl m₁ m₂ a₁ = pushout.inr m₁ m₂ a₂ → ∃ b : B, m₁ b = a₁ ∧ m₂ b = a₂ := by
  have hm₁ : Function.Injective m₁.hom := (TernRingCat.mono_iff_injective m₁).mp inferInstance
  have hm₂ : Function.Injective m₂.hom := (TernRingCat.mono_iff_injective m₂).mp inferInstance
  obtain ⟨D, n₁, n₂, hn₁, hn₂, hcomm, hdisj⟩ := exists_strongAmalgam_ternRingCat m₁ m₂ hm₁ hm₂
  let desc : pushout m₁ m₂ ⟶ D := pushout.desc n₁ n₂ hcomm
  have hinl_comp : pushout.inl m₁ m₂ ≫ desc = n₁ := pushout.inl_desc n₁ n₂ hcomm
  have hinr_comp : pushout.inr m₁ m₂ ≫ desc = n₂ := pushout.inr_desc n₁ n₂ hcomm
  have hinl : Function.Injective (pushout.inl m₁ m₂).hom := fun x y hxy ↦ hn₁ <| by
    have h := congrArg desc hxy
    simpa [← ConcreteCategory.comp_apply, hinl_comp] using h
  have hinr : Function.Injective (pushout.inr m₁ m₂).hom := fun x y hxy ↦ hn₂ <| by
    have h := congrArg desc hxy
    simpa [← ConcreteCategory.comp_apply, hinr_comp] using h
  refine ⟨(TernRingCat.mono_iff_injective _).mpr hinl,
    (TernRingCat.mono_iff_injective _).mpr hinr, hinl, hinr, fun a₁ a₂ heq ↦ hdisj a₁ a₂ ?_⟩
  have h := congrArg desc heq
  simpa [← ConcreteCategory.comp_apply, hinl_comp, hinr_comp] using h

/-- Every monomorphism in `TernRingCat.{u}` is a regular monomorphism. -/
theorem isRegularMono_of_mono_ternRingCat {B A : TernRingCat.{u}} (f : B ⟶ A) [Mono f] :
    IsRegularMono f := by
  have hf : Function.Injective f.hom := (TernRingCat.mono_iff_injective f).mp inferInstance
  have hreg : IsRegularMono (ternRingCatToVarietyAlg.map f) :=
    isRegularMono_of_injective_of_hasBinaryStrongAmalgamation
      hasBinaryStrongAmalgamation_ternaryRingVariety _ hf
  let reg := hreg.getStruct
  let Z := reg.Z
  let l := reg.left
  let r := reg.right
  have hw := reg.w
  let hlim := reg.isLimit
  let l' : A ⟶ varietyAlgToTernRingCat.obj Z :=
    (ternRingUnitIsoApp A).hom ≫ varietyAlgToTernRingCat.map l
  let r' : A ⟶ varietyAlgToTernRingCat.obj Z :=
    (ternRingUnitIsoApp A).hom ≫ varietyAlgToTernRingCat.map r
  have hw' : f ≫ l' = f ≫ r' := by
    apply TernRingCat.hom_ext; ext b
    exact DFunLike.congr_fun hw b
  have hs (s : Fork l' r') :
      ternRingCatToVarietyAlg.map s.ι ≫ l = ternRingCatToVarietyAlg.map s.ι ≫ r :=
    Language.Hom.ext fun w ↦ congrArg (fun k ↦ k w) s.condition
  have hlim' : IsLimit (Fork.ofι f hw') :=
    Fork.IsLimit.mk _
      (fun s ↦
        (ternRingUnitIsoApp s.pt).hom ≫
          varietyAlgToTernRingCat.map
            (hlim.lift (Fork.ofι (ternRingCatToVarietyAlg.map s.ι) (hs s))) ≫
          (ternRingUnitIsoApp B).inv)
      (fun s ↦ by
        apply TernRingCat.hom_ext; ext w
        exact DFunLike.congr_fun
          (hlim.fac (Fork.ofι (ternRingCatToVarietyAlg.map s.ι) (hs s)) .zero) w)
      (fun s m hm ↦ by
        apply TernRingCat.hom_ext; ext w
        refine hf ?_
        have h1 : f (m w) = s.ι w := congrArg (fun k ↦ k w) hm
        have h2 : f (hlim.lift (Fork.ofι (ternRingCatToVarietyAlg.map s.ι) (hs s)) w) = s.ι w :=
          DFunLike.congr_fun
            (hlim.fac (Fork.ofι (ternRingCatToVarietyAlg.map s.ι) (hs s)) .zero) w
        exact h1.trans h2.symm)
  exact ⟨⟨{ Z := varietyAlgToTernRingCat.obj Z
            left := l'
            right := r'
            w := hw'
            isLimit := hlim' }⟩⟩

/-- In `TernRingCat.{u}`, regular monomorphisms coincide with monomorphisms. -/
theorem isRegularMono_iff_mono_ternRingCat {B A : TernRingCat.{u}} (f : B ⟶ A) :
    IsRegularMono f ↔ Mono f :=
  ⟨fun h ↦ h.getStruct.mono, fun _ ↦ isRegularMono_of_mono_ternRingCat f⟩

end CategoricalEquivalence

end Papers.arxiv_2308_04747
