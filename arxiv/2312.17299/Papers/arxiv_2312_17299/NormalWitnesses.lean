module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volodymur Bavula, "The minimal primes of
   localizations of rings", arXiv:2312.17299 (arXiv:2312.17299v1),
   https://arxiv.org/abs/2312.17299v1, DOI: https://doi.org/10.1016/j.jpaa.2024.107776. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2312_17299.NormalElements
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Rat.Defs
import PaperLib.RingTheory.TwoSidedIdeal.Isomorphism
import Mathlib.RingTheory.MatrixAlgebra

/-!
# Specializations and Non-Vacuity Witnesses for Normal-Element Localizations (`arXiv:2312.17299v1`)

Set-equality statements and one-sided Noetherian quotient specializations for Theorem 1.7(4)
(, `main.tex:1574-1589`), together with unconditional non-degenerate
joint-hypothesis witnesses on concrete noncommutative rings for Theorems 1.6 and 1.7 and Lemma 4.2
(, `main.tex:2665`), under standard Lean axioms.

## Main declarations

`minimalPrimes_univLoc_eq_range`, `normalMinEquivMinimalPrimesUnivOfQuotientLeftNoetherian`,
`minimalPrimes_univLoc_eq_range_of_quotientLeftNoetherian`,
`normalMinEquivMinimalPrimesUnivOfQuotientRightNoetherian`,
`minimalPrimes_univLoc_eq_range_of_quotientRightNoetherian`, `minimalPrimes_leftDenom_eq_range`,
`witness_thm_1_6_and_1_7`, `witness_lemma_4_2`.

## Source correspondence (`main.tex`)

*  (`main.tex:1574-1589`): `minimalPrimes_univLoc_eq_range`,
  `normalMinEquivMinimalPrimesUnivOfQuotientLeftNoetherian`,
  `minimalPrimes_univLoc_eq_range_of_quotientLeftNoetherian`,
  `normalMinEquivMinimalPrimesUnivOfQuotientRightNoetherian`,
  `minimalPrimes_univLoc_eq_range_of_quotientRightNoetherian`, `witness_thm_1_6_and_1_7`.
*  (`main.tex:2665`): `minimalPrimes_leftDenom_eq_range`, `witness_lemma_4_2`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2312_17299

open OreLocalization

/-! ### 1. Set-Equality and One-Sided Noetherian Quotient Specializations -/

section TheoremA2Oct23Specializations
variable {R : Type*} [Ring R] {S : Submonoid R}

/-- Set description $\min(R\langle S^{-1}\rangle) = \{\text{extAssMinUniv}(\mathfrak{p}) \mid
\mathfrak{p} \in \min(\mathfrak{a})\}$ when $\min(\mathfrak{a})$ is finite and
$\mathfrak{n}_{\bar{R}}$ is nilpotent. -/
theorem minimalPrimes_univLoc_eq_range (hS : IsTwoSidedOreSet S)
    (hnorm : ∀ s ∈ S, Ring.IsNormalElement s)
    (ha : (twoSidedAssocIdeal hS).minimalPrimes.Finite)
    (hnil : IsNilpotent (⊥ : TwoSidedIdeal (assQuotient hS)).primeRadical) :
    (⊥ : TwoSidedIdeal (Ring.UniversalLocalization R (S : Set R))).minimalPrimes =
      Set.range (extAssMinUniv hS hnorm ha) := by
  ext Q
  refine ⟨fun hQ ↦ ⟨(normalMinEquivMinimalPrimesUniv hS hnorm ha hnil).symm ⟨Q, hQ⟩, ?_⟩,
    fun ⟨P, hPQ⟩ ↦ ?_⟩
  · rw [← coe_normalMinEquivMinimalPrimesUniv_apply hS hnorm ha hnil, Equiv.apply_symm_apply]
  · rw [← hPQ, ← coe_normalMinEquivMinimalPrimesUniv_apply hS hnorm ha hnil]
    exact (normalMinEquivMinimalPrimesUniv hS hnorm ha hnil P).2

/-- Bijection $\min(\mathfrak{a}) \simeq \min(R\langle S^{-1}\rangle)$ when the quotient ring
$\bar{R} = R / \mathfrak{a}$ is left Noetherian. -/
noncomputable def normalMinEquivMinimalPrimesUnivOfQuotientLeftNoetherian
    (h0 : (0 : R) ∉ S)
    (hgen : ∃ T : Set R, (∀ z ∈ T, Ring.IsNormalElement z) ∧ S = Submonoid.closure T)
    [IsNoetherianRing (assQuotient (isTwoSidedOreSet_of_generatedByNormal h0 hgen))] :
    (twoSidedAssocIdeal (isTwoSidedOreSet_of_generatedByNormal h0 hgen)).minimalPrimes ≃
      (⊥ : TwoSidedIdeal (Ring.UniversalLocalization R (S : Set R))).minimalPrimes :=
  let hS := isTwoSidedOreSet_of_generatedByNormal h0 hgen
  have hpr : IsPrimeRich (assQuotient hS) := isPrimeRich_of_isNoetherianRing
  normalMinEquivMinimalPrimesUniv hS (exists_closure_isNormalElement_iff.mp hgen)
    ((TwoSidedIdeal.minimalPrimes_finite_iff_quotient _).mpr hpr.minimalPrimes_bot_finite)
    hpr.isNilpotent_primeRadical_bot

@[simp, grind =]
theorem coe_normalMinEquivMinimalPrimesUnivOfQuotientLeftNoetherian_apply
    (h0 : (0 : R) ∉ S)
    (hgen : ∃ T : Set R, (∀ z ∈ T, Ring.IsNormalElement z) ∧ S = Submonoid.closure T)
    [IsNoetherianRing (assQuotient (isTwoSidedOreSet_of_generatedByNormal h0 hgen))]
    (P : (twoSidedAssocIdeal (isTwoSidedOreSet_of_generatedByNormal h0 hgen)).minimalPrimes) :
    (normalMinEquivMinimalPrimesUnivOfQuotientLeftNoetherian h0 hgen P :
        TwoSidedIdeal (Ring.UniversalLocalization R (S : Set R))) =
      extAssMinUniv (isTwoSidedOreSet_of_generatedByNormal h0 hgen)
        (exists_closure_isNormalElement_iff.mp hgen)
        ((TwoSidedIdeal.minimalPrimes_finite_iff_quotient _).mpr
          isPrimeRich_of_isNoetherianRing.minimalPrimes_bot_finite) P := by
  unfold normalMinEquivMinimalPrimesUnivOfQuotientLeftNoetherian
  exact coe_normalMinEquivMinimalPrimesUniv_apply _ _ _ _ P

/-- Set description $\min(R\langle S^{-1}\rangle) = \mathrm{range}(\mathrm{extAssMinUniv})$
when the quotient ring $\bar{R} = R / \mathfrak{a}$ is left Noetherian. -/
theorem minimalPrimes_univLoc_eq_range_of_quotientLeftNoetherian
    (h0 : (0 : R) ∉ S)
    (hgen : ∃ T : Set R, (∀ z ∈ T, Ring.IsNormalElement z) ∧ S = Submonoid.closure T)
    [IsNoetherianRing (assQuotient (isTwoSidedOreSet_of_generatedByNormal h0 hgen))] :
    (⊥ : TwoSidedIdeal (Ring.UniversalLocalization R (S : Set R))).minimalPrimes =
      Set.range (extAssMinUniv (isTwoSidedOreSet_of_generatedByNormal h0 hgen)
        (exists_closure_isNormalElement_iff.mp hgen)
        ((TwoSidedIdeal.minimalPrimes_finite_iff_quotient _).mpr
          isPrimeRich_of_isNoetherianRing.minimalPrimes_bot_finite)) :=
  minimalPrimes_univLoc_eq_range _ _ _
    isPrimeRich_of_isNoetherianRing.isNilpotent_primeRadical_bot

/-- Bijection $\min(\mathfrak{a}) \simeq \min(R\langle S^{-1}\rangle)$ when the quotient ring
$\bar{R} = R / \mathfrak{a}$ is right Noetherian. -/
noncomputable def normalMinEquivMinimalPrimesUnivOfQuotientRightNoetherian
    (h0 : (0 : R) ∉ S)
    (hgen : ∃ T : Set R, (∀ z ∈ T, Ring.IsNormalElement z) ∧ S = Submonoid.closure T)
    [IsNoetherianRing (assQuotient (isTwoSidedOreSet_of_generatedByNormal h0 hgen))ᵐᵒᵖ] :
    (twoSidedAssocIdeal (isTwoSidedOreSet_of_generatedByNormal h0 hgen)).minimalPrimes ≃
      (⊥ : TwoSidedIdeal (Ring.UniversalLocalization R (S : Set R))).minimalPrimes :=
  let hS := isTwoSidedOreSet_of_generatedByNormal h0 hgen
  have hpr : IsPrimeRich (assQuotient hS) := isPrimeRich_of_isRightNoetherianRing
  normalMinEquivMinimalPrimesUniv hS (exists_closure_isNormalElement_iff.mp hgen)
    ((TwoSidedIdeal.minimalPrimes_finite_iff_quotient _).mpr hpr.minimalPrimes_bot_finite)
    hpr.isNilpotent_primeRadical_bot

@[simp, grind =]
theorem coe_normalMinEquivMinimalPrimesUnivOfQuotientRightNoetherian_apply
    (h0 : (0 : R) ∉ S)
    (hgen : ∃ T : Set R, (∀ z ∈ T, Ring.IsNormalElement z) ∧ S = Submonoid.closure T)
    [IsNoetherianRing (assQuotient (isTwoSidedOreSet_of_generatedByNormal h0 hgen))ᵐᵒᵖ]
    (P : (twoSidedAssocIdeal (isTwoSidedOreSet_of_generatedByNormal h0 hgen)).minimalPrimes) :
    (normalMinEquivMinimalPrimesUnivOfQuotientRightNoetherian h0 hgen P :
        TwoSidedIdeal (Ring.UniversalLocalization R (S : Set R))) =
      extAssMinUniv (isTwoSidedOreSet_of_generatedByNormal h0 hgen)
        (exists_closure_isNormalElement_iff.mp hgen)
        ((TwoSidedIdeal.minimalPrimes_finite_iff_quotient _).mpr
          isPrimeRich_of_isRightNoetherianRing.minimalPrimes_bot_finite) P := by
  unfold normalMinEquivMinimalPrimesUnivOfQuotientRightNoetherian
  exact coe_normalMinEquivMinimalPrimesUniv_apply _ _ _ _ P

/-- Set description $\min(R\langle S^{-1}\rangle) = \mathrm{range}(\mathrm{extAssMinUniv})$
when the quotient ring $\bar{R} = R / \mathfrak{a}$ is right Noetherian. -/
theorem minimalPrimes_univLoc_eq_range_of_quotientRightNoetherian
    (h0 : (0 : R) ∉ S)
    (hgen : ∃ T : Set R, (∀ z ∈ T, Ring.IsNormalElement z) ∧ S = Submonoid.closure T)
    [IsNoetherianRing (assQuotient (isTwoSidedOreSet_of_generatedByNormal h0 hgen))ᵐᵒᵖ] :
    (⊥ : TwoSidedIdeal (Ring.UniversalLocalization R (S : Set R))).minimalPrimes =
      Set.range (extAssMinUniv (isTwoSidedOreSet_of_generatedByNormal h0 hgen)
        (exists_closure_isNormalElement_iff.mp hgen)
        ((TwoSidedIdeal.minimalPrimes_finite_iff_quotient _).mpr
          isPrimeRich_of_isRightNoetherianRing.minimalPrimes_bot_finite)) :=
  minimalPrimes_univLoc_eq_range _ _ _
    isPrimeRich_of_isRightNoetherianRing.isNilpotent_primeRadical_bot

/-- Set description $\min(S'^{-1} R) = \{\text{leftDenomExtMin}(\mathfrak{p}) \mid
\mathfrak{p} \in \min(\mathfrak{a})\}$ for a left denominator set $S'$ left-dominated by normal
elements when $\min(\mathfrak{a})$ is finite and $\mathfrak{n}_{R/\mathfrak{a}}$ is nilpotent
((2), `main.tex:2665`). -/
theorem minimalPrimes_leftDenom_eq_range {S' : Submonoid R} (hS' : IsLeftDenominatorSet S')
    (hdom : ∀ s ∈ S', ∃ t ∈ S', Ring.IsNormalElement (t * s))
    (ha : (leftAssocIdeal hS'.satisfiesLeftOre).minimalPrimes.Finite)
    (hnil : IsNilpotent
      (⊥ : TwoSidedIdeal (R ⧸ leftAssocIdeal hS'.satisfiesLeftOre)).primeRadical) :
    (⊥ : TwoSidedIdeal (@OreLocalization R _ S' hS'.oreSet R _)).minimalPrimes =
      Set.range (leftDenomExtMin hS' hdom ha) := by
  ext Q
  refine ⟨fun hQ ↦ ⟨(leftDenomMinEquivMinimalPrimes hS' hdom ha hnil).symm ⟨Q, hQ⟩, ?_⟩,
    fun ⟨P, hPQ⟩ ↦ ?_⟩
  · rw [← coe_leftDenomMinEquivMinimalPrimes_apply hS' hdom ha hnil, Equiv.apply_symm_apply]
  · rw [← hPQ, ← coe_leftDenomMinEquivMinimalPrimes_apply hS' hdom ha hnil]
    exact (leftDenomMinEquivMinimalPrimes hS' hdom ha hnil P).2

end TheoremA2Oct23Specializations

/-! ### 2. Concrete Noncommutative Model and Joint-Hypothesis Witnesses -/

section ConcreteWitnesses

private abbrev BaseRing := ZMod 3 × Matrix (Fin 2) (Fin 2) (ZMod 4)

private def mod2Hom : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
private def mod3Hom : ZMod 6 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)

private lemma mod2Hom_surjective : Function.Surjective mod2Hom := ZMod.ringHom_surjective mod2Hom
private lemma mod3Hom_surjective : Function.Surjective mod3Hom := ZMod.ringHom_surjective mod3Hom

private def baseProj1 : BaseRing →+* ZMod 3 := RingHom.fst _ _
private def baseProj2 : BaseRing →+* Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  (mod2Hom.mapMatrix).comp (RingHom.snd _ _)

private def baseQ1 : TwoSidedIdeal BaseRing := TwoSidedIdeal.ker baseProj1
private def baseQ2 : TwoSidedIdeal BaseRing := TwoSidedIdeal.ker baseProj2

private lemma one_notMem_of_isPrime {A : Type*} [Ring A] {I : TwoSidedIdeal A} (hI : I.IsPrime) :
    (1 : A) ∉ I := fun h1 ↦
  hI.ne_top (eq_top_iff.mpr fun y _ ↦ by simpa using I.mul_mem_left y 1 h1)

private lemma isPrime_ker_of_surjective {A B : Type*} [Ring A] [Ring B] (f : A →+* B)
    (hf : Function.Surjective f) (hbot : (⊥ : TwoSidedIdeal B).IsPrime) :
    (TwoSidedIdeal.ker f).IsPrime := by
  have h1 := (TwoSidedIdeal.comap_isPrime_iff_of_surjective f hf).mpr hbot
  convert h1 using 1
  ext x; simp [TwoSidedIdeal.mem_ker]

private lemma bot_isPrime_zmod3 : (⊥ : TwoSidedIdeal (ZMod 3)).IsPrime :=
  TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem.mpr
    ⟨by intro h; have : (1 : ZMod 3) ∈ (⊥ : TwoSidedIdeal (ZMod 3)) := h ▸ trivial
        exact absurd ((TwoSidedIdeal.mem_bot _).mp this) (by decide),
      fun a b hab ↦ by
        have h1 := (TwoSidedIdeal.mem_bot _).mp (hab 1)
        simp only [TwoSidedIdeal.mem_bot]
        fin_cases a <;> fin_cases b <;> (try exact absurd h1 (by decide)) <;>
          (dsimp only; first | left; rfl | right; rfl)⟩

private lemma bot_isPrime_zmod2 : (⊥ : TwoSidedIdeal (ZMod 2)).IsPrime :=
  TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem.mpr
    ⟨by intro h; have : (1 : ZMod 2) ∈ (⊥ : TwoSidedIdeal (ZMod 2)) := h ▸ trivial
        exact absurd ((TwoSidedIdeal.mem_bot _).mp this) (by decide),
      fun a b hab ↦ by
        have h1 := (TwoSidedIdeal.mem_bot _).mp (hab 1)
        simp only [TwoSidedIdeal.mem_bot]
        fin_cases a <;> fin_cases b <;> (try exact absurd h1 (by decide)) <;>
          (dsimp only; first | left; rfl | right; rfl)⟩

private lemma baseProj2_surjective : Function.Surjective baseProj2 := fun M ↦
  ⟨(0, fun i j ↦ (mod2Hom_surjective (M i j)).choose), by
    ext i j; exact (mod2Hom_surjective (M i j)).choose_spec⟩

private lemma bot_isPrime_matrix_zmod2 :
    (⊥ : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) (ZMod 2))).IsPrime := by
  have hm := TwoSidedIdeal.matrix_isPrime_iff (n := Fin 2).mpr bot_isPrime_zmod2
  have heq : (⊥ : TwoSidedIdeal (ZMod 2)).matrix (Fin 2) = ⊥ := by
    ext M; rw [TwoSidedIdeal.mem_matrix, TwoSidedIdeal.mem_bot]
    simp only [TwoSidedIdeal.mem_bot]
    exact ⟨fun h ↦ by ext i j; exact h i j, fun h i j ↦ by simp [h]⟩
  rwa [heq] at hm

private lemma baseQ1_isPrime : baseQ1.IsPrime :=
  isPrime_ker_of_surjective baseProj1 Prod.fst_surjective bot_isPrime_zmod3

private lemma baseQ2_isPrime : baseQ2.IsPrime :=
  isPrime_ker_of_surjective baseProj2 baseProj2_surjective bot_isPrime_matrix_zmod2

private lemma zmod4_prime_eq_ker (I : TwoSidedIdeal (ZMod 4)) (hI : I.IsPrime) :
    I = TwoSidedIdeal.ker mod2Hom := by
  have h1not := one_notMem_of_isPrime hI
  have h2mem : (2 : ZMod 4) ∈ I :=
    ((TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem.mp hI).2 2 2 fun r ↦ by
      have : (2 : ZMod 4) * r * 2 = 0 := by fin_cases r <;> decide
      rw [this]; exact I.zero_mem).elim id id
  ext x; rw [TwoSidedIdeal.mem_ker]
  fin_cases x
  · exact ⟨fun _ ↦ by decide, fun _ ↦ I.zero_mem⟩
  · exact ⟨fun h ↦ False.elim (h1not h), fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ h2mem⟩
  · have h3not : (3 : ZMod 4) ∉ I := fun h3 ↦ h1not (by
      have : (1 : ZMod 4) = -(3 : ZMod 4) := by decide
      rw [this]; exact I.neg_mem h3)
    exact ⟨fun h ↦ False.elim (h3not h), fun h ↦ absurd h (by decide)⟩

private def inrBaseHom : Matrix (Fin 2) (Fin 2) (ZMod 4) →ₙ+* BaseRing where
  toFun M := (0, M)
  map_zero' := rfl
  map_add' _ _ := Prod.ext (add_zero 0).symm rfl
  map_mul' _ _ := Prod.ext (mul_zero 0).symm rfl

private lemma baseRing_isPrime_iff (P : TwoSidedIdeal BaseRing) :
    P.IsPrime ↔ P = baseQ1 ∨ P = baseQ2 := by
  refine ⟨fun hP ↦ ?_, fun h ↦ h.elim (· ▸ baseQ1_isPrime) (· ▸ baseQ2_isPrime)⟩
  have h1not := one_notMem_of_isPrime hP
  have hsplit : ((1 : ZMod 3), (0 : Matrix (Fin 2) (Fin 2) (ZMod 4))) ∈ P ∨
      ((0 : ZMod 3), (1 : Matrix (Fin 2) (Fin 2) (ZMod 4))) ∈ P :=
    (TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem.mp hP).2 (1, 0) (0, 1) fun r ↦ by
      have hz : ((1 : ZMod 3), (0 : Matrix (Fin 2) (Fin 2) (ZMod 4))) * r * (0, 1) = 0 := by
        ext <;> simp
      rw [hz]; exact P.zero_mem
  rcases hsplit with h10 | h01
  · right
    let Q : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) (ZMod 4)) := P.comap inrBaseHom
    have hPiff : ∀ x : BaseRing, x ∈ P ↔ x.2 ∈ Q := fun ⟨a, M⟩ ↦ by
      have ha0 : (a, (0 : Matrix (Fin 2) (Fin 2) (ZMod 4))) ∈ P := by
        have : (a, (0 : Matrix (Fin 2) (Fin 2) (ZMod 4))) = (a, 0) * (1, 0) := by ext <;> simp
        rw [this]; exact P.mul_mem_left _ _ h10
      rw [TwoSidedIdeal.mem_comap]; change (a, M) ∈ P ↔ ((0 : ZMod 3), M) ∈ P
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have : ((0 : ZMod 3), M) = (a, M) - (a, 0) := by ext <;> simp
        rw [this]; exact P.sub_mem h ha0
      · have : (a, M) = (a, (0 : Matrix (Fin 2) (Fin 2) (ZMod 4))) + (0, M) := by ext <;> simp
        rw [this]; exact P.add_mem ha0 h
    have hQp : Q.IsPrime := TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem.mpr
      ⟨fun htop ↦ h1not (by
          have h01 : ((0 : ZMod 3), (1 : Matrix (Fin 2) (Fin 2) (ZMod 4))) ∈ P :=
            (hPiff (0, 1)).mpr (htop ▸ trivial)
          have : (1 : BaseRing) = (1, 0) + (0, 1) := by ext <;> simp
          rw [this]; exact P.add_mem h10 h01),
        fun A B hAB ↦ by
          have := (TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem.mp hP).2 (0, A) (0, B) fun r ↦ by
            have h := hAB r.2
            rw [TwoSidedIdeal.mem_comap] at h
            exact h
          exact this.imp (fun h ↦ h) (fun h ↦ h)⟩
    let I := (TwoSidedIdeal.PrimeSpectrum.homeomorphMatrix (ZMod 4) (Fin 2)).symm ⟨Q, hQp⟩
    have hQI : Q = I.asTwoSidedIdeal.matrix (Fin 2) := by
      have h := congrArg TwoSidedIdeal.PrimeSpectrum.asTwoSidedIdeal
        ((TwoSidedIdeal.PrimeSpectrum.homeomorphMatrix (ZMod 4) (Fin 2)).apply_symm_apply ⟨Q, hQp⟩)
      rw [TwoSidedIdeal.PrimeSpectrum.homeomorphMatrix_apply_asTwoSidedIdeal] at h
      exact h.symm
    have hIker := zmod4_prime_eq_ker I.asTwoSidedIdeal I.isPrime
    ext x
    rw [hPiff x, hQI, hIker, TwoSidedIdeal.mem_matrix, baseQ2, TwoSidedIdeal.mem_ker]
    simp only [TwoSidedIdeal.mem_ker, baseProj2, RingHom.comp_apply, RingHom.coe_snd,
      RingHom.mapMatrix_apply]
    exact ⟨fun h ↦ by ext i j; exact h i j, fun h i j ↦ congrFun (congrFun h i) j⟩
  · left
    have h10not : ((1 : ZMod 3), (0 : Matrix (Fin 2) (Fin 2) (ZMod 4))) ∉ P := fun h10 ↦ h1not (by
      have : (1 : BaseRing) = (1, 0) + (0, 1) := by ext <;> simp
      rw [this]; exact P.add_mem h10 h01)
    ext x; rw [baseQ1, TwoSidedIdeal.mem_ker, baseProj1, RingHom.coe_fst]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · by_contra hne
      have hx0 : (x.1, (0 : Matrix (Fin 2) (Fin 2) (ZMod 4))) ∈ P := by
        have : (x.1, (0 : Matrix (Fin 2) (Fin 2) (ZMod 4))) = x * (1, 0) := by ext <;> simp
        rw [this]; exact P.mul_mem_right _ _ hx
      have hinv : ∃ y : ZMod 3, y * x.1 = 1 := by
        generalize x.1 = u at hne ⊢
        fin_cases u
        · exact False.elim (hne rfl)
        · exact ⟨1, by decide⟩
        · exact ⟨2, by decide⟩
      obtain ⟨y, hy⟩ := hinv
      refine h10not ?_
      have : ((1 : ZMod 3), (0 : Matrix (Fin 2) (Fin 2) (ZMod 4))) = (y, 0) * (x.1, 0) := by
        ext
        · exact hy.symm
        · simp
      rw [this]; exact P.mul_mem_left _ _ hx0
    · have : x = (0, x.2) * ((0 : ZMod 3), (1 : Matrix (Fin 2) (Fin 2) (ZMod 4))) := by
        ext <;> simp [hx]
      rw [this]; exact P.mul_mem_left _ _ h01

private lemma baseQ1_ne_baseQ2 : baseQ1 ≠ baseQ2 := fun h ↦ by
  have h10 : ((1 : ZMod 3), (0 : Matrix (Fin 2) (Fin 2) (ZMod 4))) ∈ baseQ2 := by
    rw [baseQ2, TwoSidedIdeal.mem_ker]; simp [baseProj2]
  rw [← h, baseQ1, TwoSidedIdeal.mem_ker] at h10
  exact absurd h10 (by decide)

private lemma baseRing_minimalPrimes_bot :
    (⊥ : TwoSidedIdeal BaseRing).minimalPrimes = {baseQ1, baseQ2} := by
  have hnot12 : ¬ baseQ1 ≤ baseQ2 := fun h ↦ by
    have h01' := h (show ((0 : ZMod 3), (1 : Matrix (Fin 2) (Fin 2) (ZMod 4))) ∈ baseQ1 by
      rw [baseQ1, TwoSidedIdeal.mem_ker]; rfl)
    rw [baseQ2, TwoSidedIdeal.mem_ker] at h01'
    have := congrFun (congrFun h01' 0) 0
    simp [baseProj2, mod2Hom] at this
  have hnot21 : ¬ baseQ2 ≤ baseQ1 := fun h ↦ by
    have h10' := h (show ((1 : ZMod 3), (0 : Matrix (Fin 2) (Fin 2) (ZMod 4))) ∈ baseQ2 by
      rw [baseQ2, TwoSidedIdeal.mem_ker]; simp [baseProj2])
    rw [baseQ1, TwoSidedIdeal.mem_ker] at h10'
    exact absurd h10' (by decide)
  ext P
  rw [TwoSidedIdeal.mem_minimalPrimes_bot_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hP, _⟩ ↦ (baseRing_isPrime_iff P).mp hP, fun h ↦ ?_⟩
  rcases h with rfl | rfl
  · exact ⟨baseQ1_isPrime, fun Q hQp hle ↦
      ((baseRing_isPrime_iff Q).mp hQp).elim id fun hQ ↦ False.elim (hnot21 (hQ ▸ hle))⟩
  · exact ⟨baseQ2_isPrime, fun Q hQp hle ↦
      ((baseRing_isPrime_iff Q).mp hQp).elim (fun hQ ↦ False.elim (hnot12 (hQ ▸ hle))) id⟩

private lemma baseRing_minimalPrimes_bot_ncard :
    (⊥ : TwoSidedIdeal BaseRing).minimalPrimes.ncard = 2 := by
  rw [baseRing_minimalPrimes_bot, Set.ncard_pair baseQ1_ne_baseQ2]

private lemma baseRing_primeRadical_bot_ne_bot :
    (⊥ : TwoSidedIdeal BaseRing).primeRadical ≠ ⊥ := by
  intro hbot
  have hz : ((0 : ZMod 3), (2 : Matrix (Fin 2) (Fin 2) (ZMod 4))) ∈
      (⊥ : TwoSidedIdeal BaseRing).primeRadical := by
    rw [TwoSidedIdeal.mem_primeRadical_iff]
    intro P hP _
    rcases (baseRing_isPrime_iff P).mp hP with rfl | rfl
    · rw [baseQ1, TwoSidedIdeal.mem_ker]; rfl
    · rw [baseQ2, TwoSidedIdeal.mem_ker]
      ext i j; fin_cases i <;> fin_cases j <;> decide
  rw [hbot, TwoSidedIdeal.mem_bot] at hz
  exact absurd (congrFun (congrFun (congrArg Prod.snd hz) 0) 0) (by decide)

private lemma baseRing_primeRadical_mul_eq_zero {a b : BaseRing}
    (ha : a ∈ (⊥ : TwoSidedIdeal BaseRing).primeRadical)
    (hb : b ∈ (⊥ : TwoSidedIdeal BaseRing).primeRadical) : a * b = 0 := by
  have ha1 := TwoSidedIdeal.primeRadical_le_of_isPrime baseQ1_isPrime bot_le ha
  have ha2 := TwoSidedIdeal.primeRadical_le_of_isPrime baseQ2_isPrime bot_le ha
  have hb2 := TwoSidedIdeal.primeRadical_le_of_isPrime baseQ2_isPrime bot_le hb
  rw [baseQ1, TwoSidedIdeal.mem_ker] at ha1
  rw [baseQ2, TwoSidedIdeal.mem_ker] at ha2 hb2
  ext i j
  · simp only [Prod.fst_mul, Prod.fst_zero]
    have : a.1 = 0 := ha1; simp [this]
  · change ∑ k : Fin 2, a.2 i k * b.2 k j = 0
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hak : mod2Hom (a.2 i k) = 0 := congrFun (congrFun ha2 i) k
    have hbk : mod2Hom (b.2 k j) = 0 := congrFun (congrFun hb2 k) j
    have ha' : a.2 i k = 0 ∨ a.2 i k = 2 := by
      generalize a.2 i k = u at hak ⊢
      fin_cases u <;> (try exact absurd hak (by decide)) <;>
        (dsimp only; first | left; rfl | right; rfl)
    have hb' : b.2 k j = 0 ∨ b.2 k j = 2 := by
      generalize b.2 k j = v at hbk ⊢
      fin_cases v <;> (try exact absurd hbk (by decide)) <;>
        (dsimp only; first | left; rfl | right; rfl)
    rcases ha' with h | h <;> rcases hb' with h' | h' <;> rw [h, h'] <;> decide

private lemma primeRadical_bot_ne_bot_of_ringEquiv {A : Type*} [Ring A] (e : A ≃+* BaseRing) :
    (⊥ : TwoSidedIdeal A).primeRadical ≠ ⊥ := by
  intro hA
  apply baseRing_primeRadical_bot_ne_bot
  ext b
  rw [TwoSidedIdeal.mem_primeRadical_iff, TwoSidedIdeal.mem_bot]
  refine ⟨fun hb ↦ ?_, fun hb P _ _ ↦ hb ▸ P.zero_mem⟩
  have ha : e.symm b ∈ (⊥ : TwoSidedIdeal A).primeRadical := by
    rw [TwoSidedIdeal.mem_primeRadical_iff]
    intro P hP _
    have hm := hb (P.map e) ((TwoSidedIdeal.isPrime_map_ringEquiv_iff e).mpr hP) bot_le
    rwa [TwoSidedIdeal.map_ringEquiv_eq_comap_symm, TwoSidedIdeal.mem_comap] at hm
  rw [hA, TwoSidedIdeal.mem_bot] at ha
  exact e.symm.injective (by simpa using ha)

private lemma primeRadical_bot_isNilpotent_of_ringEquiv {A : Type*} [Ring A] (e : A ≃+* BaseRing) :
    IsNilpotent (⊥ : TwoSidedIdeal A).primeRadical := by
  refine ⟨2, ?_⟩
  rw [TwoSidedIdeal.zero_eq_bot, sq, eq_bot_iff]
  refine TwoSidedIdeal.mul_le.mpr fun a ha b hb ↦ ?_
  have memB : ∀ x ∈ (⊥ : TwoSidedIdeal A).primeRadical,
      e x ∈ (⊥ : TwoSidedIdeal BaseRing).primeRadical := fun x hx ↦ by
    rw [TwoSidedIdeal.mem_primeRadical_iff] at hx ⊢
    intro Q hQp _
    have hm := hx (Q.map e.symm) ((TwoSidedIdeal.isPrime_map_ringEquiv_iff e.symm).mpr hQp) bot_le
    rw [TwoSidedIdeal.map_ringEquiv_eq_comap_symm, RingEquiv.symm_symm,
      TwoSidedIdeal.mem_comap] at hm
    exact hm
  rw [TwoSidedIdeal.mem_bot]
  exact e.injective (by
    rw [map_mul, map_zero]
    exact baseRing_primeRadical_mul_eq_zero (memB a ha) (memB b hb))

private lemma zmod6_pow_two_mul_eq_zero_iff (x : ZMod 6) :
    (∃ k : ℕ, (2 : ZMod 6) ^ k * x = 0) ↔ mod3Hom x = 0 := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hx ↦ ⟨1, ?_⟩⟩
  · have h := congrArg mod3Hom hk
    rw [map_mul, map_pow, map_zero] at h
    have h2 : mod3Hom 2 = (2 : ZMod 3) := rfl
    rw [h2] at h
    have hu2 : IsUnit (2 : ZMod 3) := ⟨⟨2, 2, by decide, by decide⟩, rfl⟩
    exact (hu2.pow k).mul_right_eq_zero.mp h
  · rw [pow_one]
    fin_cases x <;> (try exact absurd hx (by decide)) <;> decide

private lemma prod_pow_mk {A B : Type*} [Monoid A] [Monoid B] (a : A) (b : B) (k : ℕ) :
    ((a, b) : A × B) ^ k = (a ^ k, b ^ k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih]; rfl

private noncomputable def oreEquivSelfOfUnits {A : Type*} [Ring A] {T : Submonoid A} [OreSet T]
    (hu : ∀ s : T, IsUnit s.1) : A[T⁻¹] ≃+* A :=
  let toFun : A[T⁻¹] →+* A :=
    OreLocalization.universalHom (RingHom.id A)
      { toFun := fun s ↦ (hu s).unit
        map_one' := Units.ext rfl
        map_mul' := fun _ _ ↦ Units.ext rfl }
      fun s ↦ (hu s).unit_spec.symm
  have hcomp : ∀ a : A, toFun (OreLocalization.numeratorRingHom a) = a :=
    fun _ ↦ OreLocalization.universalHom_commutes (RingHom.id A) _ _
  { toFun := toFun
    invFun := OreLocalization.numeratorRingHom
    left_inv := fun w ↦ by
      induction w using OreLocalization.ind with | _ a s =>
      have hs1 : (OreLocalization.numeratorRingHom (S := T) s.1 : A[T⁻¹]) * ((1 : A) /ₒ s) = 1 := by
        rw [OreLocalization.numeratorRingHom_apply]
        simpa using OreLocalization.mul_inv s 1
      have hdiv : ((1 : A) /ₒ s) * OreLocalization.numeratorRingHom a = a /ₒ s := by
        rw [OreLocalization.numeratorRingHom_apply, OreLocalization.one_div_mul, one_mul]
      have hmul : OreLocalization.numeratorRingHom (S := T) s.1 * (a /ₒ s) =
          OreLocalization.numeratorRingHom a := by
        rw [← hdiv, ← mul_assoc, hs1, one_mul]
      have hmulA : s.1 * toFun (a /ₒ s) = a := by
        have h := congrArg toFun hmul
        rw [map_mul, hcomp, hcomp] at h
        exact h
      have hunit : IsUnit (OreLocalization.numeratorRingHom (S := T) s.1) := by
        simpa only [OreLocalization.numeratorRingHom_apply, OreLocalization.numeratorHom_apply]
          using OreLocalization.numerator_isUnit s
      exact hunit.mul_left_cancel (by rw [← map_mul, hmulA, hmul])
    right_inv := hcomp
    map_mul' := toFun.map_mul
    map_add' := toFun.map_add }

/-- Unconditional, non-degenerate joint-hypothesis witness for Theorems 1.6 and 1.7 on the
noncommutative ring
$R_1 = \mathbb{Z}/6\mathbb{Z} \times M_2(\mathbb{Z}/4\mathbb{Z})$ with normal submonoid
$S_1 = \langle (2, I_2) \rangle$, where $0 \notin S_1$, $0 \neq \mathfrak{a} \neq R_1$,
$R_1/\mathfrak{a} \cong \mathbb{Z}/3\mathbb{Z} \times M_2(\mathbb{Z}/4\mathbb{Z})$ has non-zero
nilpotent prime radical and two minimal primes, and both `bavula_twoSidedOre_theorem` and
`minimalPrimes_univLoc_eq_range` apply. -/
theorem witness_thm_1_6_and_1_7 :
    let R₁ := ZMod 6 × Matrix (Fin 2) (Fin 2) (ZMod 4)
    let S₁ : Submonoid R₁ := Submonoid.powers ((2 : ZMod 6), (1 : Matrix (Fin 2) (Fin 2) (ZMod 4)))
    ∃ (h0 : (0 : R₁) ∉ S₁) (hnorm : ∀ s ∈ S₁, Ring.IsNormalElement s),
      let hS := isTwoSidedOreSet_of_forall_isNormalElement h0 hnorm
      ∃ (ha : (twoSidedAssocIdeal hS).minimalPrimes.Finite),
        (¬ ∀ a b : R₁, a * b = b * a) ∧
        twoSidedAssocIdeal hS ≠ ⊥ ∧
        twoSidedAssocIdeal hS ≠ ⊤ ∧
        (⊥ : TwoSidedIdeal (assQuotient hS)).primeRadical ≠ ⊥ ∧
        IsNilpotent (⊥ : TwoSidedIdeal (assQuotient hS)).primeRadical ∧
        2 ≤ (twoSidedAssocIdeal hS).minimalPrimes.ncard ∧
        (twoSidedAssocIdeal hS ≠ ⊤ ∧
          IsDenominatorSet
            (S₁.map (TwoSidedIdeal.Quotient.mkRingHom (twoSidedAssocIdeal hS))) ∧
          IsLeftDenominatorSetWithAss
            (S₁.map (TwoSidedIdeal.Quotient.mkRingHom (twoSidedAssocIdeal hS))) ⊥ ∧
          Ring.UniversalLocalization.assIdeal R₁ (S₁ : Set R₁) = twoSidedAssocIdeal hS ∧
          Ring.IsLocalizable S₁ ∧
          IsTwoSidedLocalizableSet S₁) ∧
        (⊥ : TwoSidedIdeal (Ring.UniversalLocalization R₁ (S₁ : Set R₁))).minimalPrimes =
          Set.range (extAssMinUniv hS hnorm ha) := by
  intro R₁ S₁
  have h0 : (0 : R₁) ∉ S₁ := by
    rintro ⟨k, hk⟩
    dsimp only at hk
    rw [prod_pow_mk, one_pow] at hk
    have h2 : (1 : Matrix (Fin 2) (Fin 2) (ZMod 4)) = 0 := congrArg Prod.snd hk
    exact absurd (congrFun (congrFun h2 0) 0) (by decide)
  have hnorm : ∀ s ∈ S₁, Ring.IsNormalElement s := by
    rintro s ⟨k, rfl⟩
    rw [Ring.isNormalElement_iff]
    have hcomm : ∀ r : R₁, ((2 : ZMod 6), (1 : Matrix (Fin 2) (Fin 2) (ZMod 4))) ^ k * r =
        r * ((2 : ZMod 6), (1 : Matrix (Fin 2) (Fin 2) (ZMod 4))) ^ k := fun ⟨x, M⟩ ↦ by
      rw [prod_pow_mk, one_pow]
      exact Prod.ext (mul_comm _ x) ((one_mul M).trans (mul_one M).symm)
    exact ⟨fun r ↦ ⟨r, hcomm r⟩, fun r ↦ ⟨r, (hcomm r).symm⟩⟩
  let hS := isTwoSidedOreSet_of_forall_isNormalElement h0 hnorm
  let φ₁ : R₁ →+* BaseRing := RingHom.prodMap mod3Hom (RingHom.id _)
  have hφ₁_surj : Function.Surjective φ₁ := fun ⟨a, M⟩ ↦
    let ⟨x, hx⟩ := mod3Hom_surjective a; ⟨(x, M), Prod.ext hx rfl⟩
  have hker₁ : twoSidedAssocIdeal hS = TwoSidedIdeal.ker φ₁.toNonUnitalRingHom := by
    ext ⟨x, M⟩
    rw [mem_twoSidedAssocIdeal_iff, TwoSidedIdeal.mem_ker]
    change (∃ s ∈ S₁, ∃ t ∈ S₁, s * (x, M) * t = 0) ↔ (mod3Hom x, M) = 0
    rw [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, ← zmod6_pow_two_mul_eq_zero_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨k, rfl⟩, _, ⟨l, rfl⟩, hkl⟩
      dsimp only at hkl
      rw [prod_pow_mk, prod_pow_mk, one_pow, one_pow] at hkl
      have hf : (2 : ZMod 6) ^ k * x * (2 : ZMod 6) ^ l = 0 := congrArg Prod.fst hkl
      have hs : (1 : Matrix (Fin 2) (Fin 2) (ZMod 4)) * M * 1 = 0 := congrArg Prod.snd hkl
      refine ⟨⟨k + l, ?_⟩, by simpa using hs⟩
      rw [pow_add, mul_assoc, mul_comm ((2 : ZMod 6) ^ l) x, ← mul_assoc]
      exact hf
    · rintro ⟨⟨k, hk⟩, rfl⟩
      refine ⟨_, ⟨k, rfl⟩, 1, S₁.one_mem, ?_⟩
      dsimp only
      rw [prod_pow_mk, one_pow]
      exact Prod.ext (by change (2 : ZMod 6) ^ k * x * 1 = 0; rw [mul_one]; exact hk)
        (by change (1 : Matrix (Fin 2) (Fin 2) (ZMod 4)) * 0 * 1 = 0; simp)
  let eQuot : assQuotient hS ≃+* BaseRing :=
    (TwoSidedIdeal.quotEquivOfEq hker₁).trans
      (TwoSidedIdeal.quotientKerEquivOfSurjective φ₁.toNonUnitalRingHom hφ₁_surj)
  have hfin_bot : (⊥ : TwoSidedIdeal (assQuotient hS)).minimalPrimes.Finite := by
    have hfinB : (⊥ : TwoSidedIdeal BaseRing).minimalPrimes.Finite := by
      rw [baseRing_minimalPrimes_bot]; exact Set.toFinite _
    simp only [← Set.finite_coe_iff] at hfinB ⊢
    exact (Equiv.finite_iff eQuot.minimalPrimesBotEquiv).mpr hfinB
  have ha : (twoSidedAssocIdeal hS).minimalPrimes.Finite :=
    (TwoSidedIdeal.minimalPrimes_finite_iff_quotient _).mpr hfin_bot
  have hnil : IsNilpotent (⊥ : TwoSidedIdeal (assQuotient hS)).primeRadical :=
    primeRadical_bot_isNilpotent_of_ringEquiv eQuot
  have hnc : (twoSidedAssocIdeal hS).minimalPrimes.ncard = 2 := by
    calc (twoSidedAssocIdeal hS).minimalPrimes.ncard
      _ = (⊥ : TwoSidedIdeal (assQuotient hS)).minimalPrimes.ncard :=
          TwoSidedIdeal.ncard_minimalPrimes_eq_quotient _
      _ = (⊥ : TwoSidedIdeal BaseRing).minimalPrimes.ncard :=
          Set.ncard_congr (fun P hP ↦ (eQuot.minimalPrimesBotEquiv ⟨P, hP⟩).1)
            (fun P hP ↦ (eQuot.minimalPrimesBotEquiv ⟨P, hP⟩).2)
            (fun P₁ P₂ h₁ h₂ heq ↦ congrArg Subtype.val
              (eQuot.minimalPrimesBotEquiv.injective (Subtype.ext heq)))
            (fun Q hQ ↦ ⟨(eQuot.minimalPrimesBotEquiv.symm ⟨Q, hQ⟩).1,
              (eQuot.minimalPrimesBotEquiv.symm ⟨Q, hQ⟩).2,
              congrArg Subtype.val (eQuot.minimalPrimesBotEquiv.apply_symm_apply ⟨Q, hQ⟩)⟩)
      _ = 2 := baseRing_minimalPrimes_bot_ncard
  have hnoncomm : ¬ ∀ a b : R₁, a * b = b * a := fun hc ↦ by
    let A : Matrix (Fin 2) (Fin 2) (ZMod 4) := Matrix.single 0 0 1
    let B : Matrix (Fin 2) (Fin 2) (ZMod 4) := Matrix.single 0 1 1
    have h01 : (A * B) 0 1 = (B * A) 0 1 :=
      congrFun (congrFun (congrArg Prod.snd (hc (0, A) (0, B))) 0) 1
    exact absurd h01 (by decide)
  have hne_bot : twoSidedAssocIdeal hS ≠ ⊥ := by
    intro hbot
    have h3 : ((3 : ZMod 6), (0 : Matrix (Fin 2) (Fin 2) (ZMod 4))) ∈ twoSidedAssocIdeal hS := by
      rw [hker₁, TwoSidedIdeal.mem_ker]
      exact Prod.ext (by decide) rfl
    rw [hbot, TwoSidedIdeal.mem_bot] at h3
    exact absurd (congrArg Prod.fst h3) (by decide)
  have hbav := bavula_twoSidedOre_theorem hS
  refine ⟨h0, hnorm, ha, hnoncomm, hne_bot, hbav.1,
    primeRadical_bot_ne_bot_of_ringEquiv eQuot, hnil,
    by omega, ⟨hbav.1, hbav.2.1, hbav.2.2.1, hbav.2.2.2.1, hbav.2.2.2.2.1, hbav.2.2.2.2.2.1⟩,
    minimalPrimes_univLoc_eq_range hS hnorm ha hnil⟩

/-- Unconditional, non-degenerate joint-hypothesis witness for Lemma 4.2 on the
noncommutative ring
$R_2 = (\mathbb{Z}/6\mathbb{Z} \times M_2(\mathbb{Z}/4\mathbb{Z})) \times M_2(\mathbb{Q})$ with a
non-normal left denominator set $S_2$ left-dominated by normal elements, showing
$S_2 \neq \mathrm{normalSubmonoid}(S_2)$, $0 \neq \mathrm{ass}_l(S_2) \neq R_2$, non-zero nilpotent
prime radical of $R_2 / \mathrm{ass}_l(S_2)$, and the minimal-prime set equality
$\min(S_2^{-1} R_2) = \mathrm{range}(\mathrm{leftDenomExtMin})$. -/
theorem witness_lemma_4_2 :
    let R₂ := (ZMod 6 × Matrix (Fin 2) (Fin 2) (ZMod 4)) × Matrix (Fin 2) (Fin 2) ℚ
    let e₀₀ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 0 1
    let S₂ : Submonoid R₂ :=
      { carrier := {x : R₂ | ∃ k : ℕ,
          x.1 = ((2 : ZMod 6) ^ k, (1 : Matrix (Fin 2) (Fin 2) (ZMod 4))) ∧
          (x.2 = 1 ∨ x.2 = e₀₀ ∨ x.2 = 0)}
        one_mem' := ⟨0, Prod.ext (pow_zero _).symm rfl, Or.inl rfl⟩
        mul_mem' := by
          rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨k, ha1, ha2⟩ ⟨l, hb1, hb2⟩
          dsimp only at ha1 ha2 hb1 hb2
          refine ⟨k + l, ?_, ?_⟩
          · change a1 * b1 = _; rw [ha1, hb1]; exact Prod.ext (pow_add _ k l).symm (mul_one 1)
          · change a2 * b2 = 1 ∨ a2 * b2 = e₀₀ ∨ a2 * b2 = 0
            have he00 : e₀₀ * e₀₀ = e₀₀ := by
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [e₀₀, Matrix.mul_apply, Matrix.single]
            rcases ha2 with rfl | rfl | rfl <;> rcases hb2 with rfl | rfl | rfl <;>
              simp [he00] }
    ∃ (hS₂ : IsLeftDenominatorSet S₂)
      (hdom : ∀ s ∈ S₂, ∃ t ∈ S₂, Ring.IsNormalElement (t * s))
      (ha : (leftAssocIdeal hS₂.satisfiesLeftOre).minimalPrimes.Finite),
      S₂ ≠ normalSubmonoid S₂ ∧
      leftAssocIdeal hS₂.satisfiesLeftOre ≠ ⊥ ∧
      leftAssocIdeal hS₂.satisfiesLeftOre ≠ ⊤ ∧
      (⊥ : TwoSidedIdeal (R₂ ⧸ leftAssocIdeal hS₂.satisfiesLeftOre)).primeRadical ≠ ⊥ ∧
      IsNilpotent (⊥ : TwoSidedIdeal (R₂ ⧸ leftAssocIdeal hS₂.satisfiesLeftOre)).primeRadical ∧
      (⊥ : TwoSidedIdeal (@OreLocalization R₂ _ S₂ hS₂.oreSet R₂ _)).minimalPrimes =
        Set.range (leftDenomExtMin hS₂ hdom ha) := by
  intro R₂ e₀₀ S₂
  have hmem_zero : ∀ k : ℕ, (((2 : ZMod 6) ^ k, (1 : Matrix (Fin 2) (Fin 2) (ZMod 4))),
      (0 : Matrix (Fin 2) (Fin 2) ℚ)) ∈ S₂ :=
    fun k ↦ ⟨k, rfl, Or.inr (Or.inr rfl)⟩
  have hS₂ : IsLeftDenominatorSet S₂ := by
    refine ⟨?_, satisfiesLeftOre_iff.mpr fun ⟨⟨rx, rM⟩, rN⟩ ⟨⟨s1, s2⟩, hs⟩ ↦ ?_,
      fun ⟨⟨rx, rM⟩, rN⟩ ⟨⟨⟨s1, s2⟩, hs⟩, hrs⟩ ↦ ?_⟩
    · rintro ⟨k, hk1, _⟩
      have h2 : (1 : Matrix (Fin 2) (Fin 2) (ZMod 4)) = 0 := (congrArg Prod.snd hk1).symm
      exact absurd (congrFun (congrFun h2 0) 0) (by decide)
    · rcases hs with ⟨k, hs1, _⟩; dsimp only at hs1
      refine ⟨((rx, rM), 0), ⟨(((2 : ZMod 6) ^ k, 1), 0), hmem_zero k⟩, ?_⟩
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · change (2 : ZMod 6) ^ k * rx = rx * s1.1; rw [hs1]; exact mul_comm _ rx
      · change (1 : Matrix (Fin 2) (Fin 2) (ZMod 4)) * rM = rM * s1.2; rw [hs1]; simp
      · change (0 : Matrix (Fin 2) (Fin 2) ℚ) * rN = 0 * s2; simp
    · rcases hs with ⟨k, hs1, _⟩; dsimp only at hs1
      refine ⟨⟨(((2 : ZMod 6) ^ k, 1), 0), hmem_zero k⟩, ?_⟩
      have hf : rx * (2 : ZMod 6) ^ k = 0 := by
        have h : rx * s1.1 = 0 := congrArg (fun z : R₂ ↦ z.1.1) hrs
        rwa [hs1] at h
      have hs' : rM = 0 := by
        have h : rM * s1.2 = 0 := congrArg (fun z : R₂ ↦ z.1.2) hrs
        rw [hs1] at h; simpa using h
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · change (2 : ZMod 6) ^ k * rx = 0; rw [mul_comm]; exact hf
      · change (1 : Matrix (Fin 2) (Fin 2) (ZMod 4)) * rM = 0; simp [hs']
      · change (0 : Matrix (Fin 2) (Fin 2) ℚ) * rN = 0; simp
  have hdom : ∀ s ∈ S₂, ∃ t ∈ S₂, Ring.IsNormalElement (t * s) := by
    rintro ⟨s1, s2⟩ ⟨k, hs1, _⟩; dsimp only at hs1
    refine ⟨(((1 : ZMod 6), 1), 0), hmem_zero 0, ?_⟩
    rw [Ring.isNormalElement_iff]
    have hcomm : ∀ r : R₂, ((((1 : ZMod 6), 1), 0) * (s1, s2)) * r =
        r * ((((1 : ZMod 6), 1), 0) * (s1, s2)) := fun ⟨⟨rx, rM⟩, rN⟩ ↦
      Prod.ext (Prod.ext (by change 1 * s1.1 * rx = rx * (1 * s1.1); rw [hs1]; simp [mul_comm])
        (by change (1 : Matrix (Fin 2) (Fin 2) (ZMod 4)) * s1.2 * rM = rM * (1 * s1.2)
            rw [hs1]; simp))
        (by change (0 : Matrix (Fin 2) (Fin 2) ℚ) * s2 * rN = rN * (0 * s2); simp)
    exact ⟨fun r ↦ ⟨r, hcomm r⟩, fun r ↦ ⟨r, (hcomm r).symm⟩⟩
  have hne_norm : S₂ ≠ normalSubmonoid S₂ := fun heq ↦ by
    let x : R₂ := (((1 : ZMod 6), 1), e₀₀)
    have hxS : x ∈ S₂ := ⟨0, Prod.ext (pow_zero _).symm rfl, Or.inr (Or.inl rfl)⟩
    have hxN := isNormalElement_of_mem_normalSubmonoid (heq ▸ hxS)
    obtain ⟨b, hb⟩ := (Ring.isNormalElement_iff.mp hxN).1 (((0, 0), Matrix.single 0 1 1) : R₂)
    have h01 : (e₀₀ * Matrix.single (0 : Fin 2) 1 (1 : ℚ)) 0 1 = (b.2 * e₀₀) 0 1 :=
      congrFun (congrFun (congrArg Prod.snd hb) 0) 1
    simp [e₀₀, Matrix.mul_apply, Matrix.single] at h01
  let φ₂ : R₂ →+* BaseRing := (RingHom.prodMap mod3Hom (RingHom.id _)).comp (RingHom.fst _ _)
  have hφ₂_surj : Function.Surjective φ₂ := fun ⟨a, M⟩ ↦
    let ⟨x, hx⟩ := mod3Hom_surjective a; ⟨((x, M), 0), Prod.ext hx rfl⟩
  have hker₂ : leftAssocIdeal hS₂.satisfiesLeftOre = TwoSidedIdeal.ker φ₂.toNonUnitalRingHom := by
    ext ⟨⟨x, M⟩, N⟩
    rw [mem_leftAssocIdeal_iff, mem_leftTorsionSet_iff_exists_mem, TwoSidedIdeal.mem_ker]
    change (∃ s ∈ S₂, s * ((x, M), N) = 0) ↔ (mod3Hom x, M) = 0
    rw [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, ← zmod6_pow_two_mul_eq_zero_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨s1, s2⟩, ⟨k, hs1, _⟩, hsr⟩; dsimp only at hs1
      have hf : (2 : ZMod 6) ^ k * x = 0 := by
        have h : s1.1 * x = 0 := congrArg (fun z : R₂ ↦ z.1.1) hsr
        rwa [hs1] at h
      have hs' : M = 0 := by
        have h : s1.2 * M = 0 := congrArg (fun z : R₂ ↦ z.1.2) hsr
        rw [hs1] at h; simpa using h
      exact ⟨⟨k, hf⟩, hs'⟩
    · rintro ⟨⟨k, hk⟩, rfl⟩
      refine ⟨(((2 : ZMod 6) ^ k, 1), 0), hmem_zero k,
        Prod.ext (Prod.ext ?_ ?_) ?_⟩
      · exact hk
      · exact one_mul 0
      · exact zero_mul N
  let eQuot₂ : (R₂ ⧸ leftAssocIdeal hS₂.satisfiesLeftOre) ≃+* BaseRing :=
    (TwoSidedIdeal.quotEquivOfEq hker₂).trans
      (TwoSidedIdeal.quotientKerEquivOfSurjective φ₂.toNonUnitalRingHom hφ₂_surj)
  have hfin_bot₂ :
      (⊥ : TwoSidedIdeal (R₂ ⧸ leftAssocIdeal hS₂.satisfiesLeftOre)).minimalPrimes.Finite := by
    have hfinB : (⊥ : TwoSidedIdeal BaseRing).minimalPrimes.Finite := by
      rw [baseRing_minimalPrimes_bot]; exact Set.toFinite _
    simp only [← Set.finite_coe_iff] at hfinB ⊢
    exact (Equiv.finite_iff eQuot₂.minimalPrimesBotEquiv).mpr hfinB
  have ha : (leftAssocIdeal hS₂.satisfiesLeftOre).minimalPrimes.Finite :=
    (TwoSidedIdeal.minimalPrimes_finite_iff_quotient _).mpr hfin_bot₂
  have hnil :
      IsNilpotent (⊥ : TwoSidedIdeal (R₂ ⧸ leftAssocIdeal hS₂.satisfiesLeftOre)).primeRadical :=
    primeRadical_bot_isNilpotent_of_ringEquiv eQuot₂
  have hne_bot : leftAssocIdeal hS₂.satisfiesLeftOre ≠ ⊥ := fun hbot ↦ by
    have h01 : (((0 : ZMod 6), (0 : Matrix (Fin 2) (Fin 2) (ZMod 4))),
        (1 : Matrix (Fin 2) (Fin 2) ℚ)) ∈ leftAssocIdeal hS₂.satisfiesLeftOre := by
      rw [hker₂, TwoSidedIdeal.mem_ker]; exact Prod.ext rfl rfl
    rw [hbot, TwoSidedIdeal.mem_bot] at h01
    exact absurd (congrFun (congrFun (congrArg Prod.snd h01) 0) 0) (by decide)
  have hne_top : leftAssocIdeal hS₂.satisfiesLeftOre ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : R₂) ∈ leftAssocIdeal hS₂.satisfiesLeftOre := htop ▸ trivial
    rw [hker₂, TwoSidedIdeal.mem_ker] at h1
    exact absurd (congrArg Prod.fst h1) (by decide)
  have hLocEquivBase : @OreLocalization R₂ _ S₂ hS₂.oreSet R₂ _ ≃+* BaseRing := by
    let hN := normalSubmonoid_isTwoSidedOreSet hS₂
    have heqAss := normalSubmonoid_twoSidedAssIdeal_eq hS₂ hdom
    let eAss : assQuotient hN ≃+* BaseRing := (TwoSidedIdeal.quotEquivOfEq heqAss).trans eQuot₂
    let _ := hN.map_quotient_isDenominatorSet.1.oreSet
    have hu : ∀ s : assQuotSubmonoid hN, IsUnit s.1 := by
      rintro ⟨_, hs⟩
      rcases Submonoid.mem_map.mp hs with ⟨r, hr, rfl⟩
      rcases normalSubmonoid_le S₂ hr with ⟨k, hr1, _⟩
      have hev : eAss (TwoSidedIdeal.Quotient.mkRingHom (twoSidedAssocIdeal hN) r) =
          ((2 : ZMod 3) ^ k, (1 : Matrix (Fin 2) (Fin 2) (ZMod 4))) := by
        rw [TwoSidedIdeal.Quotient.coe_mkRingHom]
        dsimp only [eAss, eQuot₂]
        rw [RingEquiv.trans_apply, TwoSidedIdeal.quotEquivOfEq_mk, RingEquiv.trans_apply,
          TwoSidedIdeal.quotEquivOfEq_mk, TwoSidedIdeal.quotientKerEquivOfSurjective_mk]
        change (mod3Hom r.1.1, r.1.2) = _
        rw [hr1]; exact Prod.ext (by rw [map_pow]; rfl) rfl
      have hu2 : IsUnit (2 : ZMod 3) := ⟨⟨2, 2, by decide, by decide⟩, rfl⟩
      have huBase : IsUnit (eAss (TwoSidedIdeal.Quotient.mkRingHom (twoSidedAssocIdeal hN) r)) := by
        rw [hev]; exact Prod.isUnit_iff.mpr ⟨hu2.pow k, isUnit_one⟩
      have hback := huBase.map eAss.symm.toRingHom
      rwa [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, eAss.symm_apply_apply] at hback
    exact (leftDenomEquivAssQuotOreLoc hS₂ hdom).trans ((oreEquivSelfOfUnits hu).trans eAss)
  have hrange : (⊥ : TwoSidedIdeal (@OreLocalization R₂ _ S₂ hS₂.oreSet R₂ _)).minimalPrimes =
      Set.range (leftDenomExtMin hS₂ hdom ha) := by
    have hall_min : ∀ Q : TwoSidedIdeal (@OreLocalization R₂ _ S₂ hS₂.oreSet R₂ _),
        Q.IsPrime →
          Q ∈ (⊥ : TwoSidedIdeal (@OreLocalization R₂ _ S₂ hS₂.oreSet R₂ _)).minimalPrimes := by
      intro Q hQp
      have hQm : Q.map hLocEquivBase ∈ (⊥ : TwoSidedIdeal BaseRing).minimalPrimes := by
        rw [baseRing_minimalPrimes_bot]
        exact (baseRing_isPrime_iff _).mp
          ((TwoSidedIdeal.isPrime_map_ringEquiv_iff hLocEquivBase).mpr hQp)
      have hback := (hLocEquivBase.minimalPrimesBotEquiv.symm ⟨Q.map hLocEquivBase, hQm⟩).2
      rw [RingEquiv.minimalPrimesBotEquiv_symm_apply, TwoSidedIdeal.map_ringEquiv_symm_map] at hback
      exact hback
    have hsub : Set.range (leftDenomExtMin hS₂ hdom ha) ⊆
        (⊥ : TwoSidedIdeal (@OreLocalization R₂ _ S₂ hS₂.oreSet R₂ _)).minimalPrimes := by
      rintro _ ⟨P, rfl⟩
      have hP : (leftDenomMinToSpec hS₂ hdom ha P).asTwoSidedIdeal.IsPrime :=
        (leftDenomMinToSpec hS₂ hdom ha P).isPrime
      rw [leftDenomMinToSpec_asTwoSidedIdeal] at hP
      exact hall_min _ hP
    have hinj : Function.Injective (leftDenomExtMin hS₂ hdom ha) := fun P₁ P₂ h12 ↦
      (leftDenomMinToSpec_injective_and_primeRadical_le hS₂ hdom ha).1
        (TwoSidedIdeal.PrimeSpectrum.ext (by simpa [leftDenomMinToSpec_asTwoSidedIdeal] using h12))
    have hfin_loc :
        (⊥ : TwoSidedIdeal (@OreLocalization R₂ _ S₂ hS₂.oreSet R₂ _)).minimalPrimes.Finite := by
      have hfinB : (⊥ : TwoSidedIdeal BaseRing).minimalPrimes.Finite := by
        rw [baseRing_minimalPrimes_bot]; exact Set.toFinite _
      simp only [← Set.finite_coe_iff] at hfinB ⊢
      exact (Equiv.finite_iff hLocEquivBase.minimalPrimesBotEquiv).mpr hfinB
    have hcard_eq : (Set.range (leftDenomExtMin hS₂ hdom ha)).ncard =
        (⊥ : TwoSidedIdeal (@OreLocalization R₂ _ S₂ hS₂.oreSet R₂ _)).minimalPrimes.ncard := by
      have : Finite ↥(leftAssocIdeal hS₂.satisfiesLeftOre).minimalPrimes := ha.to_subtype
      rw [Set.ncard_range_of_injective hinj, Set.ncard_def]
      exact Nat.card_congr (leftDenomMinEquivMinimalPrimes hS₂ hdom ha hnil)
    exact (Set.eq_of_subset_of_ncard_le hsub hcard_eq.ge hfin_loc).symm
  refine ⟨hS₂, hdom, ha, hne_norm, hne_bot, hne_top,
    primeRadical_bot_ne_bot_of_ringEquiv eQuot₂, hnil, hrange⟩

end ConcreteWitnesses

end Papers.arxiv_2312_17299
