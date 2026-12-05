module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Polstra, "Primary Decompositions of
   Regular Sequences", arXiv:2301.02285v1, https://arxiv.org/abs/2301.02285v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Injective
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.Algebra.Module.Injective.Envelope.Basic
public import TauCeti.Algebra.Module.Injective.Envelope.Existence
public import TauCeti.RingTheory.Ideal.ArtinRees

import Mathlib.Algebra.Ring.Regular
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FinCases

/-!
# Artin–Rees Specialization and Sharp's Lemma for Injective Hulls

This module formalizes the opening Artin–Rees specialization (`Main.tex:134`) and Lemma 2.1
(, `Main.tex:136-192`) of Thomas Polstra, *Primary Decompositions of
Regular Sequences* (`arXiv:2301.02285v1`):

1. **Principal-ideal Artin–Rees specialization (`Main.tex:134`)**: Over any commutative Noetherian
   ring `R`, for any element `x : R` and ideal `P : Ideal R`, there exists `C : ℕ` such that for all
   `h : ℕ`,
   `(Ideal.span {x}) ⊓ P ^ (h + C) = (Ideal.span {x} ⊓ P ^ C) * P ^ h` and
   `(Ideal.span {x}) ⊓ P ^ (h + C) ≤ Ideal.span {x} * P ^ h`.
   This bound is monotone in `C`, so a single uniform constant `C ≥ 1` simultaneously serves any
   finite family of elements and ideals.
2. **Annihilator and quotient homological chain (`Main.tex:146-180`)**:
   - Under `Ideal.span {x} ⊓ P ^ (h + C) ≤ Ideal.span {x} * P ^ h`, there is a canonical
     surjective `R`-linear projection
     `R ⧸ (Ideal.span {x} ⊓ P ^ (h + C)) →ₗ[R] R ⧸ (Ideal.span {x} * P ^ h)` and a corresponding
     inclusion of submodule annihilators `(0 :_E x P^h) ≤ (0 :_E ((x) ⊓ P^(h+C)))`.
   - The diagonal quotient embedding
     `R ⧸ (Ideal.span {x} ⊓ P ^ (h + C)) →ₗ[R] (R ⧸ Ideal.span {x}) × (R ⧸ P ^ (h + C))` is
     injective, and for any injective `R`-module `E`, induces a decomposition of any `R`-linear map
     `λ : R →ₗ[R] E` annihilated by `Ideal.span {x} ⊓ P ^ (h + C)` as `λ = λ' + ψ` with
     `x • λ' = 0` and `P ^ (h + C)` annihilating `ψ`.
3. **Sharp's Lemma (, `Main.tex:136-192`)**:
   - **Repaired theorem (`sharps_lemma_of_isSMulRegular`, `sharps_lemma_of_isInjectiveEnvelope`)**:
     When `x : R` is a regular element (`IsSMulRegular R x`, i.e., multiplication by `x` on `R` is
     injective, as required by the commutative diagram at `Main.tex:181-190`), every `R`-linear map
     `φ : R →ₗ[R] E` into an injective `R`-module `E` (in particular, `E = E_R(R/P)` for
     `P ∈ Spec(R)`) annihilated by `P ^ h` factors as `φ = x • ψ` for an `R`-linear map
     `ψ : R →ₗ[R] E` annihilated by `P ^ (h + C)`.
   - **Literal-statement counterexample and disproof (`not_sharps_lemma_literal`)**:
     The literal statement in `Main.tex:136-143` assumes only that `x ∈ R` is a non-unit
     (`¬ IsUnit x`). Over the commutative Noetherian ring `R = ZMod 4`, the nonzero non-unit
     `x = 2` inside the prime ideal `P = Ideal.span {2}` satisfies
     `Ideal.span {x} ⊓ P ^ (h + 1) ≤ Ideal.span {x} * P ^ h` for all `h : ℕ`, and for the injective
     hull `E = E_R(R ⧸ P)` there is an `R`-linear map `φ : R →ₗ[R] E` with `P ^ 2 • φ = 0` for which
     no `ψ : R →ₗ[R] E` satisfies `φ = x • ψ`.

## Main declarations

* `Papers.arxiv_2301_02285.IdealAnnihilatesMap`: predicate `P^{h} φ = 0` on `φ : M →ₗ[R] E`.
* `Papers.arxiv_2301_02285.moduleAnnihilator`: submodule `(0 :_E I)` of elements of `E`
  annihilated by `I : Ideal R`.
* `Papers.arxiv_2301_02285.exists_artinRees_span_singleton`: Artin–Rees specialization
  `(x) ⊓ P^(h+C) = ((x) ⊓ P^C) P^h ≤ x P^h` (`Main.tex:134`).
* `Papers.arxiv_2301_02285.quotArtinReesProj`,
  `Papers.arxiv_2301_02285.moduleAnnihilator_le_of_artinRees`: surjection and annihilator
  inclusion (`Main.tex:149-157`).
* `Papers.arxiv_2301_02285.quotInfEmbedProd`,
  `Papers.arxiv_2301_02285.quotInfEmbedProd_injective`,
  `Papers.arxiv_2301_02285.moduleAnnihilator_sup_eq_of_injective`: diagonal inclusion and
  annihilator sum decomposition (`Main.tex:161-179`).
* `Papers.arxiv_2301_02285.sharps_lemma_of_isSMulRegular`,
  `Papers.arxiv_2301_02285.sharps_lemma_of_isInjectiveEnvelope`: repaired Lemma 2.1
  (, `Main.tex:136-192`).
* `Papers.arxiv_2301_02285.not_sharps_lemma_literal`,
  `Papers.arxiv_2301_02285.sharps_lemma_hypotheses_nonvacuous`: disproof of the literal non-unit
  formulation of Lemma 2.1 and joint non-vacuity witness.

## Source correspondence

* `Main.tex` (`arXiv:2301.02285v1`):
  - Opening Artin–Rees observation (`Main.tex:134`): `exists_artinRees_span_singleton`,
    `artinRees_span_singleton_mono`.
  - Lemma 2.1 (, `Main.tex:136-143`, proof `Main.tex:146-192`):
    `quotArtinReesProj`, `moduleAnnihilator_le_of_artinRees`, `quotInfEmbedProd`,
    `quotInfEmbedProd_injective`, `moduleAnnihilator_sup_eq_of_injective`,
    `sharps_lemma_of_isSMulRegular`, `sharps_lemma_of_isInjectiveEnvelope`,
    `not_sharps_lemma_literal`, `sharps_lemma_hypotheses_nonvacuous`.

## Formalization Notes

* Lemma 2.1 (, `Main.tex:136-143`) states the hypothesis on `x ∈ R`
  as "`x ∈ R` a non-unit", whereas its proof at `Main.tex:181-190` uses the injectivity of `E` to
  extend `φ : R → E` along scalar multiplication `· x : R → R`, which requires `x` to be a regular
  element (`IsSMulRegular R x`, i.e., a nonzerodivisor on `R`). When `x` is a non-unit zerodivisor,
  the literal statement fails (`not_sharps_lemma_literal`, counterexample over `R = ZMod 4` with
  `x = 2`, `P = Ideal.span {2}`, `C = 1`, `h = 2`). Replacing "`x ∈ R` a non-unit" with "`x ∈ R` a
  regular element" (`IsSMulRegular R x`) yields `sharps_lemma_of_isSMulRegular` and
  `sharps_lemma_of_isInjectiveEnvelope`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2301_02285

open Ideal Submodule

universe u v

/-! ### Ideal Annihilation of Linear Maps and Module Annihilators `(0 :_E I)` -/

section Annihilators

variable {R : Type u} [CommRing R]
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {E : Type v} [AddCommGroup E] [Module R E]

/-- An ideal `I : Ideal R` annihilates an `R`-linear map `φ : M →ₗ[R] E` (written `I φ = 0` in
`Main.tex:138`) when `a • φ = 0` for all `a ∈ I`. -/
def IdealAnnihilatesMap (I : Ideal R) (φ : M →ₗ[R] E) : Prop :=
  ∀ a ∈ I, a • φ = 0

/-- Definitional expansion of `IdealAnnihilatesMap`. -/
theorem idealAnnihilatesMap_def (I : Ideal R) (φ : M →ₗ[R] E) :
    IdealAnnihilatesMap I φ = (∀ a ∈ I, a • φ = 0) := by
  unfold IdealAnnihilatesMap
  rfl

@[simp]
theorem idealAnnihilatesMap_iff {I : Ideal R} {φ : M →ₗ[R] E} :
    IdealAnnihilatesMap I φ ↔ ∀ a ∈ I, a • φ = 0 := by
  unfold IdealAnnihilatesMap
  rfl

/-- Pointwise characterization of `IdealAnnihilatesMap I φ`: every `a ∈ I` annihilates every value
`φ m`. -/
theorem idealAnnihilatesMap_iff_forall_apply {I : Ideal R} {φ : M →ₗ[R] E} :
    IdealAnnihilatesMap I φ ↔ ∀ a ∈ I, ∀ m : M, a • φ m = 0 := by
  simp only [idealAnnihilatesMap_iff, LinearMap.ext_iff, LinearMap.smul_apply, LinearMap.zero_apply]

/-- For an `R`-linear map `φ : R →ₗ[R] E` out of the ring `R`, `I` annihilates `φ` if and only if
`I ≤ LinearMap.ker φ`. -/
theorem idealAnnihilatesMap_ring_iff_le_ker {I : Ideal R} {φ : R →ₗ[R] E} :
    IdealAnnihilatesMap I φ ↔ I ≤ LinearMap.ker φ := by
  rw [idealAnnihilatesMap_iff_forall_apply]
  refine ⟨fun h a ha ↦ ?_, fun h a ha r ↦ ?_⟩
  · rw [LinearMap.mem_ker, ← mul_one a, ← smul_eq_mul, map_smul]
    exact h a ha 1
  · rw [← map_smul, smul_eq_mul, mul_comm, ← smul_eq_mul, map_smul]
    have ha0 : φ a = 0 := h ha
    rw [ha0, smul_zero]

/-- For `φ : R →ₗ[R] E`, `I` annihilates `φ` if and only if `a • φ 1 = 0` for all `a ∈ I`. -/
theorem idealAnnihilatesMap_ring_iff_smul_one {I : Ideal R} {φ : R →ₗ[R] E} :
    IdealAnnihilatesMap I φ ↔ ∀ a ∈ I, a • φ 1 = 0 := by
  rw [idealAnnihilatesMap_ring_iff_le_ker]
  refine ⟨fun h a ha ↦ ?_, fun h a ha ↦ ?_⟩
  · rw [← map_smul, smul_eq_mul, mul_one]
    exact h ha
  · rw [LinearMap.mem_ker, ← mul_one a, ← smul_eq_mul, map_smul]
    exact h a ha

/-- Antitonicity of `IdealAnnihilatesMap` in the ideal argument: if `I ≤ J` and `J` annihilates
`φ`, then `I` annihilates `φ`. -/
theorem IdealAnnihilatesMap.mono_left {I J : Ideal R} {φ : M →ₗ[R] E}
    (hIJ : I ≤ J) (hJ : IdealAnnihilatesMap J φ) : IdealAnnihilatesMap I φ := by
  rw [idealAnnihilatesMap_iff] at hJ ⊢
  exact fun a ha ↦ hJ a (hIJ ha)

variable (E) in
/-- The submodule `(0 :_E I)` of elements of `E` annihilated by every element of `I : Ideal R`
(`Main.tex:157`). -/
def moduleAnnihilator (I : Ideal R) : Submodule R E where
  carrier := {e : E | ∀ a ∈ I, a • e = 0}
  add_mem' {x y} hx hy a ha := by rw [smul_add, hx a ha, hy a ha, add_zero]
  zero_mem' a _ := smul_zero a
  smul_mem' r x hx a ha := by rw [smul_comm, hx a ha, smul_zero]

/-- Definitional expansion of membership in `moduleAnnihilator E I`. -/
@[simp]
theorem mem_moduleAnnihilator_iff {I : Ideal R} {e : E} :
    e ∈ moduleAnnihilator E I ↔ ∀ a ∈ I, a • e = 0 := by
  unfold moduleAnnihilator
  rfl

/-- For `φ : R →ₗ[R] E`, `IdealAnnihilatesMap I φ` holds if and only if
`φ 1 ∈ moduleAnnihilator E I`. -/
theorem idealAnnihilatesMap_ring_iff_apply_one_mem {I : Ideal R} {φ : R →ₗ[R] E} :
    IdealAnnihilatesMap I φ ↔ φ 1 ∈ moduleAnnihilator E I := by
  rw [idealAnnihilatesMap_ring_iff_smul_one, mem_moduleAnnihilator_iff]

/-- `moduleAnnihilator E I` is contravariant (antitone) in the ideal `I`. -/
theorem moduleAnnihilator_anti {I J : Ideal R} (hIJ : I ≤ J) :
    moduleAnnihilator E J ≤ moduleAnnihilator E I := by
  intro e he
  rw [mem_moduleAnnihilator_iff] at he ⊢
  exact fun a ha ↦ he a (hIJ ha)

variable (E) in
/-- Canonical `R`-linear equivalence `Hom_R(R ⧸ I, E) ≃ₗ[R] (0 :_E I)` (`Main.tex:169, 173, 177`)
sending `f : (R ⧸ I) →ₗ[R] E` to `f (Ideal.Quotient.mk I 1)`. -/
def homQuotEquivModuleAnnihilator (I : Ideal R) :
    ((R ⧸ I) →ₗ[R] E) ≃ₗ[R] moduleAnnihilator E I where
  toFun f := ⟨f (Ideal.Quotient.mk I 1), mem_moduleAnnihilator_iff.mpr fun a ha ↦ by
    rw [← map_smul]
    change f (Ideal.Quotient.mk I (a * 1)) = 0
    rw [mul_one, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]⟩
  invFun e := Submodule.liftQ I (LinearMap.toSpanSingleton R E e.1) (fun a ha ↦ by
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    exact (mem_moduleAnnihilator_iff.mp e.2) a ha)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    apply Submodule.linearMap_qext
    apply LinearMap.ext_ring
    simp [LinearMap.toSpanSingleton_apply]
  right_inv e := by
    ext
    change (LinearMap.toSpanSingleton R E e.1) 1 = e.1
    simp [LinearMap.toSpanSingleton_apply]

@[simp]
theorem coe_homQuotEquivModuleAnnihilator_apply (I : Ideal R) (f : (R ⧸ I) →ₗ[R] E) :
    ((homQuotEquivModuleAnnihilator E I f) : E) = f (Ideal.Quotient.mk I 1) := by
  unfold homQuotEquivModuleAnnihilator
  rfl

end Annihilators

/-! ### Principal-Ideal Artin–Rees Specialization (`Main.tex:134`) -/

section ArtinRees

variable {R : Type u} [CommRing R]

/-- **Artin–Rees specialization for principal ideals (`Main.tex:134`).** Over any commutative
Noetherian ring `R`, for any `x : R` and `P : Ideal R`, there exists `C : ℕ` such that for all
`h : ℕ`, `(Ideal.span {x}) ⊓ P ^ (h + C) = (Ideal.span {x} ⊓ P ^ C) * P ^ h` and
`(Ideal.span {x}) ⊓ P ^ (h + C) ≤ Ideal.span {x} * P ^ h`. -/
theorem exists_artinRees_span_singleton [IsNoetherianRing R] (x : R) (P : Ideal R) :
    ∃ C : ℕ, ∀ h : ℕ,
      Ideal.span {x} ⊓ P ^ (h + C) = (Ideal.span {x} ⊓ P ^ C) * P ^ h ∧
      Ideal.span {x} ⊓ P ^ (h + C) ≤ Ideal.span {x} * P ^ h := by
  have htop : (⊤ : Ideal R).FG := IsNoetherian.noetherian ⊤
  obtain ⟨C, hC⟩ := Ideal.exists_pow_add_smul_inf_eq_pow_smul P htop (Ideal.span {x})
  refine ⟨C, fun h ↦ ?_⟩
  have h1 : Ideal.span {x} ⊓ P ^ (h + C) = (Ideal.span {x} ⊓ P ^ C) * P ^ h := by
    have hC' := hC h
    simp only [smul_eq_mul, Ideal.mul_top] at hC'
    rw [inf_comm, hC', inf_comm (P ^ C), mul_comm (P ^ h)]
  refine ⟨h1, h1.le.trans (Ideal.mul_mono_left inf_le_left)⟩

/-- Monotonicity of the principal Artin–Rees inclusion `(x) ⊓ P^(h+C) ≤ x P^h` in the constant `C`:
if `C` satisfies the inclusion for all `h : ℕ` and `C ≤ C'`, then `C'` also satisfies it for all
`h : ℕ`. -/
theorem artinRees_span_singleton_mono {x : R} {P : Ideal R} {C C' : ℕ}
    (hC : ∀ h : ℕ, Ideal.span {x} ⊓ P ^ (h + C) ≤ Ideal.span {x} * P ^ h)
    (hle : C ≤ C') (h : ℕ) :
    Ideal.span {x} ⊓ P ^ (h + C') ≤ Ideal.span {x} * P ^ h := by
  have hpow : P ^ (h + C') ≤ P ^ (h + C) := Ideal.pow_le_pow_right (Nat.add_le_add_left hle h)
  exact (inf_le_inf_left (Ideal.span {x}) hpow).trans (hC h)

end ArtinRees

/-! ### Homological & Annihilator Chain and Sharp's Lemma (`Main.tex:136-192`) -/

section SharpsLemma

variable {R : Type u} [CommRing R]
variable {E : Type v} [AddCommGroup E] [Module R E]

/-- Canonical surjective `R`-linear projection
`R ⧸ (Ideal.span {x} ⊓ P ^ (h + C)) →ₗ[R] R ⧸ (Ideal.span {x} * P ^ h)` when
`Ideal.span {x} ⊓ P ^ (h + C) ≤ Ideal.span {x} * P ^ h` (`Main.tex:149`). -/
def quotArtinReesProj {x : R} {P : Ideal R} {h C : ℕ}
    (hAR : Ideal.span {x} ⊓ P ^ (h + C) ≤ Ideal.span {x} * P ^ h) :
    (R ⧸ (Ideal.span {x} ⊓ P ^ (h + C))) →ₗ[R] R ⧸ (Ideal.span {x} * P ^ h) :=
  Submodule.factor hAR

/-- The natural projection `quotArtinReesProj` in `Main.tex:149` is surjective. -/
theorem quotArtinReesProj_surjective {x : R} {P : Ideal R} {h C : ℕ}
    (hAR : Ideal.span {x} ⊓ P ^ (h + C) ≤ Ideal.span {x} * P ^ h) :
    Function.Surjective (quotArtinReesProj hAR) :=
  Submodule.factor_surjective hAR

variable (E) in
/-- Inclusion of submodule annihilators `(0 :_E x P^h) ≤ (0 :_E ((x) ⊓ P^(h+C)))`
(`Main.tex:157`). -/
theorem moduleAnnihilator_le_of_artinRees
    {x : R} {P : Ideal R} {h C : ℕ}
    (hAR : Ideal.span {x} ⊓ P ^ (h + C) ≤ Ideal.span {x} * P ^ h) :
    moduleAnnihilator E (Ideal.span {x} * P ^ h) ≤
      moduleAnnihilator E (Ideal.span {x} ⊓ P ^ (h + C)) :=
  moduleAnnihilator_anti hAR

/-- The natural `R`-linear diagonal map
`R ⧸ (I ⊓ J) →ₗ[R] (R ⧸ I) × (R ⧸ J)` (`Main.tex:161` with `I = (x)` and `J = P^(h+C)`). -/
def quotInfEmbedProd (I J : Ideal R) :
    (R ⧸ (I ⊓ J)) →ₗ[R] (R ⧸ I) × (R ⧸ J) :=
  Submodule.liftQ (I ⊓ J) (I.mkQ.prod J.mkQ) (by
    rw [LinearMap.ker_prod, Submodule.ker_mkQ, Submodule.ker_mkQ])

@[simp]
theorem quotInfEmbedProd_mk (I J : Ideal R) (r : R) :
    quotInfEmbedProd I J (Ideal.Quotient.mk (I ⊓ J) r) =
      (Ideal.Quotient.mk I r, Ideal.Quotient.mk J r) := by
  unfold quotInfEmbedProd
  rfl

/-- The diagonal map `quotInfEmbedProd I J : R ⧸ (I ⊓ J) →ₗ[R] (R ⧸ I) × (R ⧸ J)` is injective
(`Main.tex:161`). -/
theorem quotInfEmbedProd_injective (I J : Ideal R) :
    Function.Injective (quotInfEmbedProd I J) := by
  unfold quotInfEmbedProd
  rw [← LinearMap.ker_eq_bot]
  exact Submodule.ker_liftQ_eq_bot (I ⊓ J) (I.mkQ.prod J.mkQ)
    (by rw [LinearMap.ker_prod, Submodule.ker_mkQ, Submodule.ker_mkQ])
    (by rw [LinearMap.ker_prod, Submodule.ker_mkQ, Submodule.ker_mkQ])

/-- For any injective `R`-module `E`, `(0 :_E I) ⊔ (0 :_E J) = (0 :_E (I ⊓ J))` (`Main.tex:165`),
expressing the surjection `(0 :_E (x)) + (0 :_E P^(h+C)) ↠ (0 :_E ((x) ⊓ P^(h+C)))`. -/
theorem moduleAnnihilator_sup_eq_of_injective [Small.{v} R] [Module.Injective R E] (I J : Ideal R) :
    moduleAnnihilator E I ⊔ moduleAnnihilator E J = moduleAnnihilator E (I ⊓ J) := by
  refine le_antisymm (sup_le (moduleAnnihilator_anti inf_le_left)
    (moduleAnnihilator_anti inf_le_right)) (fun e he ↦ ?_)
  let g : (R ⧸ (I ⊓ J)) →ₗ[R] E := (homQuotEquivModuleAnnihilator E (I ⊓ J)).symm ⟨e, he⟩
  obtain ⟨H, hH⟩ := Module.Injective.extension_property R E (R ⧸ (I ⊓ J)) ((R ⧸ I) × (R ⧸ J))
    (quotInfEmbedProd I J) (quotInfEmbedProd_injective I J) g
  let fI : (R ⧸ I) →ₗ[R] E := H.comp (LinearMap.inl R (R ⧸ I) (R ⧸ J))
  let fJ : (R ⧸ J) →ₗ[R] E := H.comp (LinearMap.inr R (R ⧸ I) (R ⧸ J))
  have heI : fI (Ideal.Quotient.mk I 1) ∈ moduleAnnihilator E I :=
    (homQuotEquivModuleAnnihilator E I fI).2
  have heJ : fJ (Ideal.Quotient.mk J 1) ∈ moduleAnnihilator E J :=
    (homQuotEquivModuleAnnihilator E J fJ).2
  have hsum : fI (Ideal.Quotient.mk I 1) + fJ (Ideal.Quotient.mk J 1) = e := by
    have h1 := LinearMap.congr_fun hH (Ideal.Quotient.mk (I ⊓ J) 1)
    have hdecomp : quotInfEmbedProd I J (Ideal.Quotient.mk (I ⊓ J) 1) =
        LinearMap.inl R (R ⧸ I) (R ⧸ J) (Ideal.Quotient.mk I 1) +
        LinearMap.inr R (R ⧸ I) (R ⧸ J) (Ideal.Quotient.mk J 1) := by
      rw [quotInfEmbedProd_mk]
      ext <;> simp
    have hg1 : g (Ideal.Quotient.mk (I ⊓ J) 1) = e :=
      congrArg Subtype.val ((homQuotEquivModuleAnnihilator E (I ⊓ J)).apply_symm_apply ⟨e, he⟩)
    have hadd : fI (Ideal.Quotient.mk I 1) + fJ (Ideal.Quotient.mk J 1) =
        H (LinearMap.inl R (R ⧸ I) (R ⧸ J) (Ideal.Quotient.mk I 1) +
          LinearMap.inr R (R ⧸ I) (R ⧸ J) (Ideal.Quotient.mk J 1)) :=
      (H.map_add _ _).symm
    rw [hadd, ← hdecomp]
    exact h1.trans hg1
  rw [← hsum]
  exact Submodule.add_mem_sup heI heJ

/-- Decomposition of an `R`-linear map `λ : R →ₗ[R] E` annihilated by `Ideal.span {x} * P ^ h`
into `λ = λ' + ψ` with `x • λ' = 0` and `P ^ (h + C)` annihilating `ψ` (`Main.tex:167-180`). -/
theorem exists_linearMap_add_decomposition_of_artinRees [Small.{v} R] [Module.Injective R E]
    {x : R} {P : Ideal R} {h C : ℕ}
    (hAR : Ideal.span {x} ⊓ P ^ (h + C) ≤ Ideal.span {x} * P ^ h)
    (lam : R →ₗ[R] E) (hlam : IdealAnnihilatesMap (Ideal.span {x} * P ^ h) lam) :
    ∃ lam' psi : R →ₗ[R] E,
      lam = lam' + psi ∧ x • lam' = 0 ∧ IdealAnnihilatesMap (P ^ (h + C)) psi := by
  have hmem : lam 1 ∈ moduleAnnihilator E (Ideal.span {x} ⊓ P ^ (h + C)) :=
    moduleAnnihilator_le_of_artinRees E hAR
      (idealAnnihilatesMap_ring_iff_apply_one_mem.mp hlam)
  rw [← moduleAnnihilator_sup_eq_of_injective (Ideal.span {x}) (P ^ (h + C)),
    Submodule.mem_sup] at hmem
  obtain ⟨e₁, he₁, e₂, he₂, heq⟩ := hmem
  refine ⟨LinearMap.toSpanSingleton R E e₁, LinearMap.toSpanSingleton R E e₂, ?_, ?_, ?_⟩
  · apply LinearMap.ext_ring
    simp [LinearMap.toSpanSingleton_apply, heq]
  · apply LinearMap.ext_ring
    simp only [LinearMap.smul_apply, LinearMap.toSpanSingleton_apply, one_smul,
      LinearMap.zero_apply]
    exact (mem_moduleAnnihilator_iff.mp he₁) x (Ideal.mem_span_singleton_self x)
  · rw [idealAnnihilatesMap_ring_iff_apply_one_mem]
    simpa [LinearMap.toSpanSingleton_apply] using he₂

/-- **Sharp's Lemma for regular elements (, `Main.tex:136-192`).**
Let `R` be a commutative ring, `E` an injective `R`-module, `x : R` a regular element
(`IsSMulRegular R x`), `P : Ideal R`, and `C : ℕ` such that
`Ideal.span {x} ⊓ P ^ (h + C) ≤ Ideal.span {x} * P ^ h` for all `h : ℕ`. If `φ : R →ₗ[R] E` is an
`R`-linear map with `IdealAnnihilatesMap (P ^ h) φ`, then there exists an `R`-linear map
`ψ : R →ₗ[R] E` such that `φ = x • ψ` and `IdealAnnihilatesMap (P ^ (h + C)) ψ`. -/
theorem sharps_lemma_of_isSMulRegular [Small.{v} R] [Module.Injective R E]
    {x : R} (hx : IsSMulRegular R x) (P : Ideal R) {C : ℕ}
    (hC : ∀ h : ℕ, Ideal.span {x} ⊓ P ^ (h + C) ≤ Ideal.span {x} * P ^ h)
    {h : ℕ} (φ : R →ₗ[R] E) (hφ : IdealAnnihilatesMap (P ^ h) φ) :
    ∃ ψ : R →ₗ[R] E, φ = x • ψ ∧ IdealAnnihilatesMap (P ^ (h + C)) ψ := by
  -- Extend `φ : R →ₗ[R] E` along injective `lsmul R R x : R →ₗ[R] R` (`Main.tex:181-190`).
  obtain ⟨lam, hlam⟩ := Module.Injective.extension_property R E R R
    (LinearMap.lsmul R R x) hx φ
  have hφ_eq : φ = x • lam := by
    apply LinearMap.ext
    intro r
    have hr := LinearMap.congr_fun hlam r
    simp only [LinearMap.comp_apply, LinearMap.lsmul_apply, smul_eq_mul] at hr
    rw [← hr, ← smul_eq_mul, map_smul, LinearMap.smul_apply]
  -- Since `P^h φ = 0` and `φ = x • lam`, we have `(x) * P^h` annihilates `lam` (`Main.tex:191`).
  have hlam_ann : IdealAnnihilatesMap (Ideal.span {x} * P ^ h) lam := by
    rw [idealAnnihilatesMap_ring_iff_le_ker, Ideal.mul_le]
    intro a ha b hb
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨r, rfl⟩ := ha
    rw [LinearMap.mem_ker, mul_comm x r, mul_assoc, ← smul_eq_mul, map_smul,
      ← smul_eq_mul, map_smul]
    have hxlam : x • lam b = φ b := by
      rw [hφ_eq, LinearMap.smul_apply]
    have hφb : φ b = 0 := idealAnnihilatesMap_ring_iff_le_ker.mp hφ hb
    rw [hxlam, hφb, smul_zero]
  -- Decompose `lam = lam' + ψ` with `x • lam' = 0` and `P^(h+C)` annihilating `ψ`.
  obtain ⟨lam', ψ, hdecomp, hlam', hψ⟩ :=
    exists_linearMap_add_decomposition_of_artinRees (hC h) lam hlam_ann
  refine ⟨ψ, ?_, hψ⟩
  rw [hφ_eq, hdecomp, smul_add, hlam', zero_add]

/-- **Sharp's Lemma specialized to injective hulls `E = E_R(R/P)` (,
`Main.tex:136-143`).** Over a commutative ring `R` (in particular, a commutative Noetherian ring
where `exists_artinRees_span_singleton` supplies `C`), if `x : R` is a regular element
(`IsSMulRegular R x`), `P : Ideal R` is an ideal (in particular, `P ∈ Spec(R)`),
`ι : (R ⧸ P) →ₗ[R] E` is an injective hull of `R ⧸ P`, and
`Ideal.span {x} ⊓ P ^ (h + C) ≤ Ideal.span {x} * P ^ h` for all `h : ℕ`, then any `φ : R →ₗ[R] E`
annihilated by `P ^ h` factors as `φ = x • ψ` for some `ψ : R →ₗ[R] E` annihilated by
`P ^ (h + C)`. -/
theorem sharps_lemma_of_isInjectiveEnvelope [Small.{v} R]
    {x : R} (hx : IsSMulRegular R x)
    (P : Ideal R) {ι : (R ⧸ P) →ₗ[R] E} (hE : TauCeti.IsInjectiveEnvelope ι)
    {C : ℕ} (hC : ∀ h : ℕ, Ideal.span {x} ⊓ P ^ (h + C) ≤ Ideal.span {x} * P ^ h)
    {h : ℕ} (φ : R →ₗ[R] E) (hφ : IdealAnnihilatesMap (P ^ h) φ) :
    ∃ ψ : R →ₗ[R] E, φ = x • ψ ∧ IdealAnnihilatesMap (P ^ (h + C)) ψ := by
  have : Module.Injective R E := hE.moduleInjective
  exact sharps_lemma_of_isSMulRegular hx P hC φ hφ

end SharpsLemma

/-! ### Counterexample to the Literal "Non-Unit" Statement of Lemma 2.1 (`Main.tex:136-143`) -/

section Counterexample

/-- In `ZMod 4`, membership in `Ideal.span {2}` holds iff the element is `0` or `2`. -/
private theorem mem_span_two_zmod4_iff (x : ZMod 4) :
    x ∈ Ideal.span {(2 : ZMod 4)} ↔ x = 0 ∨ x = 2 := by
  rw [Ideal.mem_span_singleton]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst hk
    fin_cases k <;> decide
  · rcases h with rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩

/-- In `ZMod 4`, the principal ideal `Ideal.span {2}` is prime. -/
private theorem isPrime_span_two_zmod4 : (Ideal.span {(2 : ZMod 4)}).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨?_, fun {a b} hab ↦ ?_⟩
  · intro htop
    have h1 : (1 : ZMod 4) ∈ Ideal.span {(2 : ZMod 4)} := htop.symm ▸ Submodule.mem_top
    rw [mem_span_two_zmod4_iff] at h1
    rcases h1 with h1 | h1 <;> revert h1 <;> decide
  · rw [mem_span_two_zmod4_iff] at hab ⊢
    rw [mem_span_two_zmod4_iff]
    revert a b hab
    decide

/-- Canonical embedding `(ZMod 4 ⧸ Ideal.span {2}) →ₗ[ZMod 4] ZMod 4` sending `1` to `2`. -/
private def zmod4SocleEmbed :
    (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}) →ₗ[ZMod 4] ZMod 4 :=
  Submodule.liftQ (Ideal.span {(2 : ZMod 4)})
    (LinearMap.lsmul (ZMod 4) (ZMod 4) (2 : ZMod 4)) (by
      intro x hx
      rw [Ideal.mem_span_singleton] at hx
      obtain ⟨k, rfl⟩ := hx
      rw [LinearMap.mem_ker, LinearMap.lsmul_apply, smul_eq_mul]
      revert k
      decide)

/-- `zmod4SocleEmbed` is injective. -/
private theorem zmod4SocleEmbed_injective : Function.Injective zmod4SocleEmbed := by
  unfold zmod4SocleEmbed
  rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, eq_bot_iff]
  intro x hx
  rw [Submodule.mem_map] at hx
  obtain ⟨r, hr, rfl⟩ := hx
  rw [LinearMap.mem_ker, LinearMap.lsmul_apply, smul_eq_mul] at hr
  rw [Submodule.mem_bot]
  change Ideal.Quotient.mk (Ideal.span {(2 : ZMod 4)}) r = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_two_zmod4_iff]
  revert r hr
  decide

/-- **Disproof of the literal "non-unit" formulation of Lemma 2.1 (,
`Main.tex:136-143`).** It is not true that for every commutative Noetherian ring `R`, every nonzero
non-unit `x ∈ R`, every prime ideal `P ∈ Spec(R)` with `x ∈ P`, every injective hull
`ι : (R ⧸ P) →ₗ[R] E`, every `C ≥ 1` satisfying `(x) ⊓ P^(h+C) ≤ x P^h` for all `h : ℕ`, every
`h ≥ 1`, and every `φ : R →ₗ[R] E` with `P^h φ = 0`, there exists `ψ : R →ₗ[R] E` such that
`φ = x • ψ` and `P^(h+C) ψ = 0`. -/
theorem not_sharps_lemma_literal :
    ¬ (∀ (R : Type) [CommRing R] [IsNoetherianRing R] (x : R),
        x ≠ 0 → ¬ IsUnit x →
        ∀ (P : Ideal R) [P.IsPrime], x ∈ P →
        ∀ (E : Type) [AddCommGroup E] [Module R E] (ι : (R ⧸ P) →ₗ[R] E),
          TauCeti.IsInjectiveEnvelope ι →
          ∀ (C : ℕ), 1 ≤ C →
            (∀ h : ℕ, Ideal.span {x} ⊓ P ^ (h + C) ≤ Ideal.span {x} * P ^ h) →
            ∀ (h : ℕ), 1 ≤ h →
              ∀ (φ : R →ₗ[R] E), IdealAnnihilatesMap (P ^ h) φ →
                ∃ ψ : R →ₗ[R] E, φ = x • ψ ∧ IdealAnnihilatesMap (P ^ (h + C)) ψ) := by
  intro H
  let P : Ideal (ZMod 4) := Ideal.span {(2 : ZMod 4)}
  have hP : P.IsPrime := isPrime_span_two_zmod4
  obtain ⟨E, hEadd, hEmod, ι, hι⟩ := TauCeti.exists_isInjectiveEnvelope (ZMod 4) (ZMod 4 ⧸ P)
  have hEinj : Module.Injective (ZMod 4) E := hι.moduleInjective
  obtain ⟨φ, hφ_ext⟩ := Module.Injective.extension_property (ZMod 4) E (ZMod 4 ⧸ P) (ZMod 4)
    zmod4SocleEmbed zmod4SocleEmbed_injective ι
  have hx0 : (2 : ZMod 4) ≠ 0 := by decide
  have hxu : ¬ IsUnit (2 : ZMod 4) := by
    rw [isUnit_iff_exists_inv]
    rintro ⟨b, hb⟩
    revert b hb
    decide
  have hAR : ∀ h : ℕ,
      Ideal.span {(2 : ZMod 4)} ⊓ P ^ (h + 1) ≤ Ideal.span {(2 : ZMod 4)} * P ^ h := by
    intro h
    change P ⊓ P ^ (h + 1) ≤ P * P ^ h
    rw [pow_succ']
    exact inf_le_right
  have hφ : IdealAnnihilatesMap (P ^ 2) φ := by
    rw [idealAnnihilatesMap_ring_iff_smul_one, sq, Ideal.span_singleton_mul_span_singleton]
    intro a ha
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨k, rfl⟩ := ha
    have h0 : ((2 : ZMod 4) * 2 * k : ZMod 4) = 0 := by
      revert k
      decide
    rw [h0, zero_smul]
  obtain ⟨ψ, hψ, _⟩ := H (ZMod 4) (2 : ZMod 4) hx0 hxu P (Ideal.mem_span_singleton_self 2)
    E ι hι 1 le_rfl hAR 2 (by decide) φ hφ
  have hφ2 : φ (2 : ZMod 4) = ι (Ideal.Quotient.mk P 1) := by
    have := LinearMap.congr_fun hφ_ext (Ideal.Quotient.mk P 1)
    exact this
  have hφ2_zero : φ (2 : ZMod 4) = 0 := by
    rw [hψ, LinearMap.smul_apply]
    have h2 : (2 : ZMod 4) = (2 : ZMod 4) • (1 : ZMod 4) := by decide
    rw [h2, map_smul, smul_smul]
    have h22 : ((2 : ZMod 4) • (1 : ZMod 4) * 2 : ZMod 4) = 0 := by decide
    rw [h22, zero_smul]
  have hmk1_zero : Ideal.Quotient.mk P (1 : ZMod 4) = 0 :=
    hι.injective (by rw [← hφ2, hφ2_zero, map_zero])
  have h1_mem : (1 : ZMod 4) ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp hmk1_zero
  exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr h1_mem)

/-- **Joint non-vacuity of the hypotheses of Sharp's Lemma (,
`Main.tex:136-143`).** On the commutative Noetherian ring `R = ℤ` with `x = 2`, prime ideal
`P = Ideal.span {2}`, and `C = 1`, all standing and local hypotheses of both the literal and
repaired Lemma 2.1 are jointly satisfied for `h = 1`. -/
theorem sharps_lemma_hypotheses_nonvacuous :
    ∃ (R : Type) (_ : CommRing R) (_ : IsNoetherianRing R) (x : R) (P : Ideal R) (_ : P.IsPrime)
      (E : Type) (_ : AddCommGroup E) (_ : Module R E) (ι : (R ⧸ P) →ₗ[R] E)
      (C h : ℕ) (φ : R →ₗ[R] E),
      IsSMulRegular R x ∧ x ≠ 0 ∧ ¬ IsUnit x ∧ x ∈ P ∧
      TauCeti.IsInjectiveEnvelope ι ∧ 1 ≤ C ∧ 1 ≤ h ∧
      (∀ k : ℕ, Ideal.span {x} ⊓ P ^ (k + C) ≤ Ideal.span {x} * P ^ k) ∧
      IdealAnnihilatesMap (P ^ h) φ ∧ φ ≠ 0 := by
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hP : P.IsPrime := (Ideal.span_singleton_prime (by decide)).mpr Int.prime_two
  obtain ⟨E, hEadd, hEmod, ι, hι⟩ := TauCeti.exists_isInjectiveEnvelope ℤ (ℤ ⧸ P)
  let φ : ℤ →ₗ[ℤ] E := ι.comp (Submodule.mkQ P)
  have hx_reg : IsSMulRegular ℤ (2 : ℤ) :=
    fun a b hab ↦ mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hab
  have hx_unit : ¬ IsUnit (2 : ℤ) := by
    rw [isUnit_iff_exists_inv]
    rintro ⟨b, hb⟩
    omega
  refine ⟨ℤ, inferInstance, inferInstance, 2, P, hP, E, hEadd, hEmod, ι,
    1, 1, φ, hx_reg, by decide, hx_unit,
    Ideal.mem_span_singleton_self 2, hι, le_rfl, le_rfl, ?_, ?_, ?_⟩
  · intro k
    change P ⊓ P ^ (k + 1) ≤ P * P ^ k
    rw [pow_succ']
    exact inf_le_right
  · rw [pow_one, idealAnnihilatesMap_ring_iff_le_ker]
    intro a ha
    rw [LinearMap.mem_ker]
    change ι (Ideal.Quotient.mk P a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  · intro h0
    have h1 : φ 1 = 0 := by rw [h0]; rfl
    have hmk : Ideal.Quotient.mk P (1 : ℤ) = 0 :=
      hι.injective (by simpa [φ] using h1)
    have hmem : (1 : ℤ) ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp hmk
    exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr hmem)

end Counterexample

end Papers.arxiv_2301_02285
