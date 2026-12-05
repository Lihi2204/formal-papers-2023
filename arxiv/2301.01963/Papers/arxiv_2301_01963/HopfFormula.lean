module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pradeep K. Rai, "Bogomolov multiplier of
   Lie algebras", arXiv:2301.01963, https://arxiv.org/abs/2301.01963, DOI:
   https://doi.org/10.1016/j.laa.2023.04.024. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01963.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Hopf-Type Formula for the Bogomolov Multiplier (`arXiv:2301.01963`, Sections 1–2)

This module formalizes all theorems, lemmas, and corollaries of Sections 1 and 2 of Pradeep K. Rai,
*Bogomolov multiplier of Lie Algebras* (`main.tex`):

* **Theorem `\ref{thm6}`** (`Papers.arxiv_2301_01963.batten_five_term_exact`): Batten's
  five-term exact sequence for a central ideal `H ≤ Z(L)`.
* **Lemma `\ref{lem0}`** (`Papers.arxiv_2301_01963.centralTransgression_mem_bogomolov_iff`):
  `Tra(λ) ∈ B₀(L ⧸ H)` iff `λ ∈ Hom_T(H, Ω)` where `T = ⟨K(L) ∩ H⟩` (without assuming finite
  dimensionality).
* **Theorem `\ref{thm7}`** (`Papers.arxiv_2301_01963.bogomolov_five_term_exact`): exactness of
  `0 → Hom(L ⧸ H, Ω) → Hom(L, Ω) → Hom_T(H, Ω) → B₀(L ⧸ H) → B₀(L)` (without assuming finite
  dimensionality).
* **Theorem `\ref{thm8}`** (`Papers.arxiv_2301_01963.bogomolovTra_bijective_of_cover`):
  bijectivity of `tra : Hom_T(A, Ω) → B₀(L)` for any stem cover `(L*, A)` of a finite-dimensional
  Lie algebra `L`.
* **Corollary (`main.tex:301-309`)**
  (`Papers.arxiv_2301_01963.bogomolovCohomologyEquivCoverQuot`):
  `B₀(L) ≃ₗ[Ω] A ⧸ ⟨K(L*) ∩ A⟩` for any stem cover `(L*, A)`.
* **Theorem `\ref{thm9}` (`Papers.arxiv_2301_01963.bogomolovTraRangeEquivDualQuot`,
  `Papers.arxiv_2301_01963.bogomolovTraRangeEquivQuot`)**: unconditional dual characterization
  `Dual Ω ((L' ∩ H) ⧸ T) ≃ₗ[Ω] range tra`, and the repaired isomorphism
  `(L' ∩ H) ⧸ T ≃ₗ[Ω] range tra` (and `≃ₗ[Ω] B₀(L ⧸ H)` when `tra` is surjective) under the
  repaired finite-dimensionality hypothesis `[FiniteDimensional Ω ((L' ∩ H) ⧸ T)]`
  (see `README.md#formalization-notes` and `Papers/arxiv_2301_01963/Errata.lean`).
* **Theorem `\ref{cor}`** (`Papers.arxiv_2301_01963.bogomolovCohomologyEquivHopfQuotient`):
  Hopf-type formula `B₀(L) ≃ₗ[Ω] (F' ∩ R) ⧸ ⟨K(F) ∩ R⟩` for any finite-dimensional Lie algebra `L`
  with surjective free presentation `L ≃ F ⧸ R`.
* **Corollary `\ref{cor1}`**
  (`Papers.arxiv_2301_01963.bogomolovMultiplierEquivBogomolovCohomology`):
  `B(L) ≃ₗ[Ω] B₀(L)` for every finite-dimensional Lie algebra `L`.

## Source correspondence

* `main.tex`:
  `\ref{cor}` (lines 183–185, proof at line 347), `\ref{cor1}` (lines 188–190),
  `\ref{thm6}` (lines 240–246), `\ref{lem0}` (lines 250–260), `\ref{thm7}` (lines 262–279),
  `\ref{thm8}` (lines 283–291), unlabelled `Corollary` (lines 301–313),
  `\ref{thm9}` (lines 315–342).

## Formalization Notes

* Theorem `\ref{thm9}` (`main.tex:315-323`) omits finite-dimensionality of `(L' ∩ H) ⧸ T`;
  see `README.md#formalization-notes` and `Papers/arxiv_2301_01963/Errata.lean`.
-/

public section

namespace Papers.arxiv_2301_01963

open LieAlgebra LieModule.Cohomology

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Five-Term Sequence and Bogomolov Transgression (`\ref{thm6}`, `\ref{lem0}`, `\ref{thm7}`) -/

section FiveTermBogomolov

/-- Batten's five-term exact sequence: for a central ideal `H ≤ Z(L)` and an abelian trivial
`L`-module `A` over a field `Ω`, the inflation-restriction-transgression sequence is exact. -/
theorem batten_five_term_exact {Ω L : Type*} [Field Ω] [LieRing L] [LieAlgebra Ω L]
    (H : LieIdeal Ω L) (hH : H ≤ center Ω L)
    (A : Type*) [LieRing A] [LieAlgebra Ω A] [IsLieAbelian A] :
    Function.Injective (LieHom.centralInf H A) ∧
      LinearMap.range (LieHom.centralInf H A) = LinearMap.ker (LieHom.centralRes H A) ∧
      LinearMap.range (LieHom.centralRes H A) = LinearMap.ker (centralTransgression H hH A) ∧
      LinearMap.range (centralTransgression H hH A) = LinearMap.ker (centralInf H A) :=
  ⟨LieHom.centralInf_injective H A,
    LieHom.range_centralInf_eq_ker_centralRes H A,
    LieHom.range_centralRes_eq_ker_centralTransgression H hH A,
    range_centralTransgression_eq_ker_centralInf H hH A⟩

variable {Ω L : Type*} [Field Ω] [LieRing L] [LieAlgebra Ω L]

/-- For a central ideal `H ≤ center Ω L` (without assuming finite dimensionality),
`centralTransgression H hH Ω lam ∈ bogomolovCohomology Ω (L ⧸ H)` if and only if
`lam ∈ homVanishingOn (bracketSpanSubmodule Ω L H.toSubmodule) H Ω`. -/
theorem centralTransgression_mem_bogomolov_iff (H : LieIdeal Ω L) (hH : H ≤ center Ω L)
    (lam : H →ₗ⁅Ω⁆ Ω) :
    centralTransgression H hH Ω lam ∈ bogomolovCohomology Ω (L ⧸ H) ↔
      lam ∈ homVanishingOn (bracketSpanSubmodule Ω L H.toSubmodule) H Ω := by
  let _ : LieRing Ω := LieRing.ofAssociativeRing
  let _ : IsLieAbelian Ω := Ring.instIsLieAbelian
  obtain ⟨s, hs⟩ := Module.projective_lifting_property H.mkQ.toLinearMap LinearMap.id
    H.surjective_mkQ
  have hs' : Function.LeftInverse H.mkQ s := fun x ↦ LinearMap.congr_fun hs x
  rw [centralTransgression_eq_of_section H hH s hs' Ω, centralTransgressionOfSection_apply,
    mem_bogomolovCohomology_mk_iff, mem_homVanishingOn_iff]
  constructor
  · intro hvan h hhT
    have hh_span : (h : L) ∈ bracketSpanSubmodule Ω L H.toSubmodule := hhT
    rw [bracketSpanSubmodule_def] at hh_span
    have hgen : ∀ z (hz : z ∈ Submodule.span Ω (commutatorSet L ∩ H.toSubmodule)),
        ∀ (hzH : z ∈ H), lam ⟨z, hzH⟩ = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem _ hmem =>
        rcases hmem with ⟨hlK, hlH⟩
        rw [LieAlgebra.mem_commutatorSet_iff] at hlK
        obtain ⟨l₁, l₂, rfl⟩ := hlK
        intro hlH'
        have hbrQ : ⁅H.mkQ l₁, H.mkQ l₂⁆ = 0 := by
          rw [← LieHom.map_lie H.mkQ, (LieIdeal.mkQ_eq_zero H).mpr hlH']
        have hcoc := hvan (H.mkQ l₁) (H.mkQ l₂) hbrQ
        have hcoc' := congrArg (TrivialLieModule.equiv Ω (L ⧸ H) Ω) hcoc
        have hsub0 : (⟨⁅s (H.mkQ l₁), s (H.mkQ l₂)⁆ - s ⁅H.mkQ l₁, H.mkQ l₂⁆,
            section_bracket_sub_mem H hs' (H.mkQ l₁) (H.mkQ l₂)⟩ : H) =
            ⟨⁅s (H.mkQ l₁), s (H.mkQ l₂)⁆, by
              rw [← LieIdeal.mkQ_eq_zero, H.mkQ.map_lie, hs', hs', hbrQ]⟩ :=
          Subtype.ext (by dsimp only; rw [hbrQ, map_zero, sub_zero])
        rw [centralTransgressionCocycle_apply, map_zero, hsub0] at hcoc'
        have hmem1 : l₁ - s (H.mkQ l₁) ∈ H := by
          rw [← LieIdeal.mkQ_eq_zero, map_sub, hs', sub_self]
        have hmem2 : l₂ - s (H.mkQ l₂) ∈ H := by
          rw [← LieIdeal.mkQ_eq_zero, map_sub, hs', sub_self]
        have hbr : ⁅l₁, l₂⁆ = ⁅s (H.mkQ l₁), s (H.mkQ l₂)⁆ := by
          have hc1 : ⁅l₁ - s (H.mkQ l₁), l₂⁆ = 0 := by
            rw [← lie_skew, (LieModule.mem_maxTrivSubmodule Ω L L _).mp (hH hmem1) l₂, neg_zero]
          have hc2 : ⁅s (H.mkQ l₁), l₂ - s (H.mkQ l₂)⁆ = 0 :=
            (LieModule.mem_maxTrivSubmodule Ω L L _).mp (hH hmem2) _
          rw [sub_lie, sub_eq_zero] at hc1
          rw [lie_sub, sub_eq_zero] at hc2
          exact hc1.trans hc2
        have heq : lam ⟨⁅l₁, l₂⁆, hlH'⟩ =
            lam ⟨⁅s (H.mkQ l₁), s (H.mkQ l₂)⁆, by rw [← hbr]; exact hlH'⟩ :=
          congrArg lam (Subtype.ext hbr)
        exact heq.trans hcoc'
      | zero =>
        intro hz0
        rw [show (⟨0, hz0⟩ : H) = 0 from rfl, map_zero]
      | add a b ha_mem hb_mem ha hb =>
        intro hab
        have haH : a ∈ H := bracketSpanSubmodule_le_self H.toSubmodule
          (by rw [bracketSpanSubmodule_def]; exact ha_mem)
        have hbH : b ∈ H := bracketSpanSubmodule_le_self H.toSubmodule
          (by rw [bracketSpanSubmodule_def]; exact hb_mem)
        have hadd : (⟨a + b, hab⟩ : H) = ⟨a, haH⟩ + ⟨b, hbH⟩ := Subtype.ext rfl
        rw [hadd, map_add, ha haH, hb hbH, add_zero]
      | smul r a ha_mem ha =>
        intro hra
        have haH : a ∈ H := bracketSpanSubmodule_le_self H.toSubmodule
          (by rw [bracketSpanSubmodule_def]; exact ha_mem)
        have hsmul : (⟨r • a, hra⟩ : H) = r • ⟨a, haH⟩ := Subtype.ext rfl
        rw [hsmul, map_smul, ha haH, smul_zero]
    exact hgen h.1 hh_span h.2
  · intro hvan x y hxy
    apply (TrivialLieModule.equiv Ω (L ⧸ H) Ω).injective
    have hsub : (⟨⁅s x, s y⁆ - s ⁅x, y⁆, section_bracket_sub_mem H hs' x y⟩ : H) =
        ⟨⁅s x, s y⁆, by rw [← LieIdeal.mkQ_eq_zero, H.mkQ.map_lie, hs', hs', hxy]⟩ :=
      Subtype.ext (by dsimp only; rw [hxy, map_zero, sub_zero])
    rw [centralTransgressionCocycle_apply, map_zero, hsub]
    exact hvan ⟨⁅s x, s y⁆, by
      rw [← LieIdeal.mkQ_eq_zero, H.mkQ.map_lie, hs', hs', hxy]⟩
      (bracket_mem_bracketSpanSubmodule (by
        change ⁅s x, s y⁆ ∈ H
        rw [← LieIdeal.mkQ_eq_zero, H.mkQ.map_lie, hs', hs', hxy]))

/-- Restriction map `Res : Hom(L, Ω) →ₗ[Ω] Hom_T(H, Ω)` where `T = ⟨K(L) ∩ H⟩`. -/
def bogomolovRes (H : LieIdeal Ω L) :
    (L →ₗ⁅Ω⁆ Ω) →ₗ[Ω] homVanishingOn (bracketSpanSubmodule Ω L H.toSubmodule) H Ω :=
  (LieHom.centralRes H Ω).codRestrict _ fun f ↦ by
    rw [mem_homVanishingOn_iff]
    intro h hhT
    have hhD : (h : L) ∈ derivedSeries Ω L 1 :=
      (bracketSpanSubmodule_le_derived_inf H hhT).1
    rw [LieHom.centralRes_apply]
    exact LieAlgebra.derivedSeries_one_le_ker f hhD

@[simp, grind =]
theorem coe_bogomolovRes_apply (H : LieIdeal Ω L) (f : L →ₗ⁅Ω⁆ Ω) :
    (bogomolovRes H f : H →ₗ⁅Ω⁆ Ω) = LieHom.centralRes H Ω f := by rfl

/-- Restricted transgression map `tra : Hom_T(H, Ω) →ₗ[Ω] B₀(L ⧸ H)` where `T = ⟨K(L) ∩ H⟩`. -/
noncomputable def bogomolovTra (H : LieIdeal Ω L) (hH : H ≤ center Ω L) :
    homVanishingOn (bracketSpanSubmodule Ω L H.toSubmodule) H Ω →ₗ[Ω]
      bogomolovCohomology Ω (L ⧸ H) :=
  ((centralTransgression H hH Ω).comp (homVanishingOn _ H Ω).subtype).codRestrict
    (bogomolovCohomology Ω (L ⧸ H)) fun lam ↦
      (centralTransgression_mem_bogomolov_iff H hH lam.1).mpr lam.2

@[simp, grind =]
theorem coe_bogomolovTra_apply (H : LieIdeal Ω L) (hH : H ≤ center Ω L)
    (lam : homVanishingOn (bracketSpanSubmodule Ω L H.toSubmodule) H Ω) :
    (bogomolovTra H hH lam : secondCohomology Ω (L ⧸ H) (TrivialLieModule Ω (L ⧸ H) Ω)) =
      centralTransgression H hH Ω lam.1 := by rfl

private theorem range_centralInf_eq_ker_bogomolovRes (H : LieIdeal Ω L) :
    LinearMap.range (LieHom.centralInf H Ω) = LinearMap.ker (bogomolovRes H) := by
  ext f
  rw [LinearMap.mem_range, LinearMap.mem_ker, Subtype.ext_iff, coe_bogomolovRes_apply]
  change (∃ α, LieHom.centralInf H Ω α = f) ↔ LieHom.centralRes H Ω f = 0
  rw [← LinearMap.mem_range, ← LinearMap.mem_ker, LieHom.range_centralInf_eq_ker_centralRes,
    LinearMap.mem_ker]

private theorem range_bogomolovRes_eq_ker_bogomolovTra (H : LieIdeal Ω L) (hH : H ≤ center Ω L) :
    LinearMap.range (bogomolovRes H) = LinearMap.ker (bogomolovTra H hH) := by
  ext lam
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨f, hf⟩
    apply Subtype.ext
    have hres : LieHom.centralRes H Ω f = lam.1 := by
      simpa [coe_bogomolovRes_apply] using congrArg Subtype.val hf
    rw [coe_bogomolovTra_apply, ← hres, Submodule.coe_zero]
    exact LinearMap.mem_ker.mp
      ((LieHom.range_centralRes_eq_ker_centralTransgression H hH Ω).le
        (LinearMap.mem_range_self _ f))
  · intro hlam
    have hker : lam.1 ∈ LinearMap.ker (centralTransgression H hH Ω) := by
      rw [LinearMap.mem_ker]
      simpa [coe_bogomolovTra_apply] using congrArg Subtype.val hlam
    have hmem := (LieHom.range_centralRes_eq_ker_centralTransgression H hH Ω).ge hker
    rw [LinearMap.mem_range] at hmem
    rcases hmem with ⟨f, hf⟩
    exact ⟨f, Subtype.ext (by rw [coe_bogomolovRes_apply, hf])⟩

private theorem range_bogomolovTra_eq_ker_bogomolovInf (H : LieIdeal Ω L) (hH : H ≤ center Ω L) :
    LinearMap.range (bogomolovTra H hH) = LinearMap.ker (bogomolovInf H) := by
  ext q
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨lam, hlam⟩
    apply Subtype.ext
    have htra : centralTransgression H hH Ω lam.1 = q.1 := by
      simpa [coe_bogomolovTra_apply] using congrArg Subtype.val hlam
    rw [coe_bogomolovInf_apply, ← htra, Submodule.coe_zero]
    exact LinearMap.mem_ker.mp
      ((range_centralTransgression_eq_ker_centralInf H hH Ω).le
        (LinearMap.mem_range_self _ lam.1))
  · intro hq
    have hker : q.1 ∈ LinearMap.ker (centralInf H Ω) := by
      rw [LinearMap.mem_ker]
      simpa [coe_bogomolovInf_apply] using congrArg Subtype.val hq
    have hmem := (range_centralTransgression_eq_ker_centralInf H hH Ω).ge hker
    rw [LinearMap.mem_range] at hmem
    rcases hmem with ⟨lam, hlam⟩
    have hq_mem : centralTransgression H hH Ω lam ∈ bogomolovCohomology Ω (L ⧸ H) := by
      rw [hlam]
      exact q.2
    have hlam_mem : lam ∈ homVanishingOn (bracketSpanSubmodule Ω L H.toSubmodule) H Ω :=
      (centralTransgression_mem_bogomolov_iff H hH lam).mp hq_mem
    exact ⟨⟨lam, hlam_mem⟩, Subtype.ext (by rw [coe_bogomolovTra_apply, hlam])⟩

/-- For any central ideal `H ≤ center Ω L` (without assuming finite dimensionality), the
restricted five-term sequence
`0 → Hom(L ⧸ H, Ω) → Hom(L, Ω) → Hom_T(H, Ω) → B₀(L ⧸ H) → B₀(L)` is exact. -/
theorem bogomolov_five_term_exact (H : LieIdeal Ω L) (hH : H ≤ center Ω L) :
    Function.Injective (LieHom.centralInf H Ω) ∧
      LinearMap.range (LieHom.centralInf H Ω) = LinearMap.ker (bogomolovRes H) ∧
      LinearMap.range (bogomolovRes H) = LinearMap.ker (bogomolovTra H hH) ∧
      LinearMap.range (bogomolovTra H hH) = LinearMap.ker (bogomolovInf H) :=
  ⟨LieHom.centralInf_injective H Ω,
    range_centralInf_eq_ker_bogomolovRes H,
    range_bogomolovRes_eq_ker_bogomolovTra H hH,
    range_bogomolovTra_eq_ker_bogomolovInf H hH⟩

end FiveTermBogomolov

/-! ### Stem Covers and Transgression Range Formulas -/

section StemCoverAndThm9

variable {Ω L : Type*} [Field Ω] [LieRing L] [LieAlgebra Ω L]

/-- For a finite-dimensional Lie algebra `L` over `Ω` and a stem cover `(L*, A)` satisfying
`A ≤ center Ω L* ⊓ derivedSeries Ω L* 1`, `A ≃ₗ[Ω] H²(L, Ω)`, and `L* ⧸ A ≃ₗ⁅Ω⁆ L`, the
transgression map `tra : Hom_T(A, Ω) →ₗ[Ω] B₀(L)` is bijective. -/
theorem bogomolovTra_bijective_of_cover [FiniteDimensional Ω L]
    {LStar : Type*} [LieRing LStar] [LieAlgebra Ω LStar] (A : LieIdeal Ω LStar)
    (hAZ : A ≤ center Ω LStar) (hAD : A ≤ derivedSeries Ω LStar 1)
    (hIso : Nonempty (A ≃ₗ[Ω] secondCohomology Ω L (TrivialLieModule Ω L Ω)))
    (e : (LStar ⧸ A) ≃ₗ⁅Ω⁆ L) :
    Function.Bijective ((bogomolovCohomologyCongr e).toLinearMap.comp (bogomolovTra A hAZ)) := by
  have _ : FiniteDimensional Ω (TrivialLieModule Ω L Ω) :=
    Module.Finite.equiv (TrivialLieModule.equiv Ω L Ω).symm
  have hbij := centralTransgression_bijective_of_stemCover A hAZ hAD hIso e
  have htra_bij : Function.Bijective (bogomolovTra A hAZ) := by
    refine ⟨fun x₁ x₂ hx ↦ Subtype.ext (hbij.1 (congrArg Subtype.val hx)), fun y ↦ ?_⟩
    obtain ⟨lam, hlam⟩ := hbij.2 y.1
    have hmem := (centralTransgression_mem_bogomolov_iff A hAZ lam).mp (hlam ▸ y.2)
    exact ⟨⟨lam, hmem⟩, Subtype.ext hlam⟩
  exact (bogomolovCohomologyCongr e).bijective.comp htra_bij

/-- Under the stem-cover hypotheses `A ≤ center Ω L* ⊓ derivedSeries Ω L* 1`,
`A ≃ₗ[Ω] H²(L, Ω)`, and `L* ⧸ A ≃ₗ⁅Ω⁆ L`, `B₀(L) ≃ₗ[Ω] A ⧸ ⟨K(L*) ∩ A⟩`. -/
noncomputable def bogomolovCohomologyEquivCoverQuot [FiniteDimensional Ω L]
    {LStar : Type*} [LieRing LStar] [LieAlgebra Ω LStar] (A : LieIdeal Ω LStar)
    (hAZ : A ≤ center Ω LStar) (hAD : A ≤ derivedSeries Ω LStar 1)
    (hIso : Nonempty (A ≃ₗ[Ω] secondCohomology Ω L (TrivialLieModule Ω L Ω)))
    (e : (LStar ⧸ A) ≃ₗ⁅Ω⁆ L) :
    bogomolovCohomology Ω L ≃ₗ[Ω]
      (↥A ⧸ (bracketSpanSubmodule Ω LStar A.toSubmodule).comap A.toSubmodule.subtype) := by
  let _ : IsLieAbelian A := LieAlgebra.abelian_of_le_center Ω LStar A hAZ
  have _ : FiniteDimensional Ω (TrivialLieModule Ω L Ω) :=
    Module.Finite.equiv (TrivialLieModule.equiv Ω L Ω).symm
  have _ : FiniteDimensional Ω A := hIso.elim fun iso ↦ Module.Finite.equiv iso.symm
  have _ : FiniteDimensional Ω
      (↥A ⧸ (bracketSpanSubmodule Ω LStar A.toSubmodule).comap A.toSubmodule.subtype) :=
    Module.Finite.quotient Ω _
  let eTra : homVanishingOn (bracketSpanSubmodule Ω LStar A.toSubmodule) A Ω ≃ₗ[Ω]
      bogomolovCohomology Ω L :=
    LinearEquiv.ofBijective _ (bogomolovTra_bijective_of_cover A hAZ hAD hIso e)
  let eDual := homVanishingOnEquivDualQuot (bracketSpanSubmodule Ω LStar A.toSubmodule) A
  let b := Module.Free.chooseBasis Ω
    (↥A ⧸ (bracketSpanSubmodule Ω LStar A.toSubmodule).comap A.toSubmodule.subtype)
  exact eTra.symm.trans (eDual.trans b.toDualEquiv.symm)

/-- **Unconditional dual transgression-range formula**: for any Lie algebra `L` over `Ω` and
central ideal `H ≤ center Ω L` (without assuming finite dimensionality),
`Module.Dual Ω ((L' ∩ H) ⧸ ⟨K(L) ∩ H⟩) ≃ₗ[Ω] LinearMap.range (bogomolovTra H hH)`. -/
noncomputable def bogomolovTraRangeEquivDualQuot (H : LieIdeal Ω L) (hH : H ≤ center Ω L) :
    Module.Dual Ω
        (↥(derivedSeries Ω L 1 ⊓ H) ⧸
          (bracketSpanSubmodule Ω L H.toSubmodule).comap
            (derivedSeries Ω L 1 ⊓ H).toSubmodule.subtype) ≃ₗ[Ω]
      LinearMap.range (bogomolovTra H hH) := by
  let _ : LieRing Ω := LieRing.ofAssociativeRing
  let _ : IsLieAbelian Ω := Ring.instIsLieAbelian
  let _ : IsLieAbelian H := LieAlgebra.abelian_of_le_center Ω L H hH
  let _ : IsLieAbelian (derivedSeries Ω L 1 ⊓ H : LieIdeal Ω L) :=
    LieAlgebra.abelian_of_le_center Ω L _ (inf_le_right.trans hH)
  let T := bracketSpanSubmodule Ω L H.toSubmodule
  let I := derivedSeries Ω L 1 ⊓ H
  let inclI : I →ₗ⁅Ω⁆ H := LieIdeal.inclusion inf_le_right
  let res1 : homVanishingOn T H Ω →ₗ[Ω] homVanishingOn T I Ω :=
    { toFun := fun lam ↦
        ⟨lam.1.comp inclI, (mem_homVanishingOn_iff _).mpr fun ⟨x, hx⟩ hxT ↦
          (mem_homVanishingOn_iff lam.1).mp lam.2 ⟨x, hx.2⟩ hxT⟩
      map_add' := fun _ _ ↦ Subtype.ext (by ext; rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext; rfl) }
  have hres1_surj : Function.Surjective res1 := by
    rintro ⟨μ, hμ⟩
    let W : Submodule Ω H := I.toSubmodule.comap H.toSubmodule.subtype
    let μW : W →ₗ[Ω] Ω :=
      { toFun := fun x ↦ μ ⟨x.1.1, x.2⟩
        map_add' := fun x y ↦ map_add μ ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩
        map_smul' := fun r x ↦ map_smul μ r ⟨x.1.1, x.2⟩ }
    obtain ⟨C, hC⟩ := W.exists_isCompl
    let ψLin : H →ₗ[Ω] Ω := μW.comp (W.projectionOnto C hC)
    let ψ : H →ₗ⁅Ω⁆ Ω := { ψLin with map_lie' := by simp [trivial_lie_zero] }
    have hψ_mem : ψ ∈ homVanishingOn T H Ω := by
      rw [mem_homVanishingOn_iff]
      intro h hhT
      have hhW : h ∈ W := bracketSpanSubmodule_le_derived_inf H hhT
      have hproj : W.projectionOnto C hC h = ⟨h, hhW⟩ :=
        Submodule.projectionOnto_apply_left hC ⟨h, hhW⟩
      change μW (W.projectionOnto C hC h) = 0
      rw [hproj]
      exact (mem_homVanishingOn_iff μ).mp hμ ⟨h.1, hhW⟩ hhT
    refine ⟨⟨ψ, hψ_mem⟩, Subtype.ext (LieHom.ext fun x ↦ ?_)⟩
    have hxW : (⟨x.1, x.2.2⟩ : H) ∈ W := x.2
    have hproj : W.projectionOnto C hC ⟨x.1, x.2.2⟩ = ⟨⟨x.1, x.2.2⟩, hxW⟩ :=
      Submodule.projectionOnto_apply_left hC ⟨⟨x.1, x.2.2⟩, hxW⟩
    change μW (W.projectionOnto C hC ⟨x.1, x.2.2⟩) = μ x
    rw [hproj]
    rfl
  have hker_eq : LinearMap.ker res1 = LinearMap.ker (bogomolovTra H hH) := by
    rw [← (bogomolov_five_term_exact H hH).2.2.1]
    ext lam
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    have hres_iff : res1 lam = 0 ↔
        ∀ x (hx : x ∈ derivedSeries Ω L 1 ⊓ H), lam.1 ⟨x, hx.2⟩ = 0 := by
      constructor
      · intro h0 x hx
        exact DFunLike.congr_fun (congrArg Subtype.val h0) ⟨x, hx⟩
      · intro hvan
        apply Subtype.ext
        ext ⟨x, hx⟩
        exact hvan x hx
    rw [hres_iff, ← LieHom.mem_range_centralRes_iff H Ω lam.1, LinearMap.mem_range]
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨f, Subtype.ext (by rw [coe_bogomolovRes_apply, hf])⟩
    · rintro ⟨f, hf⟩
      exact ⟨f, by rw [← coe_bogomolovRes_apply, hf]⟩
  let e1 : homVanishingOn T I Ω ≃ₗ[Ω]
      (homVanishingOn T H Ω ⧸ LinearMap.ker (bogomolovTra H hH)) :=
    (res1.quotKerEquivOfSurjective hres1_surj).symm.trans
      (Submodule.quotEquivOfEq _ _ hker_eq)
  let e2 : (homVanishingOn T H Ω ⧸ LinearMap.ker (bogomolovTra H hH)) ≃ₗ[Ω]
      LinearMap.range (bogomolovTra H hH) :=
    (bogomolovTra H hH).quotKerEquivRange
  let eDual : homVanishingOn T I Ω ≃ₗ[Ω]
      Module.Dual Ω (↥I ⧸ T.comap I.toSubmodule.subtype) :=
    homVanishingOnEquivDualQuot T I
  exact eDual.symm.trans (e1.trans e2)

/-- **Surjective specialization of `bogomolovTraRangeEquivDualQuot`**: when `tra` is
surjective (without assuming finite dimensionality), `Dual Ω ((L' ∩ H) ⧸ ⟨K(L) ∩ H⟩) ≃ₗ[Ω]
B₀(L ⧸ H)`. -/
noncomputable def bogomolovCohomologyEquivDualQuotOfSurjective (H : LieIdeal Ω L)
    (hH : H ≤ center Ω L) (hsurj : Function.Surjective (bogomolovTra H hH)) :
    Module.Dual Ω
        (↥(derivedSeries Ω L 1 ⊓ H) ⧸
          (bracketSpanSubmodule Ω L H.toSubmodule).comap
            (derivedSeries Ω L 1 ⊓ H).toSubmodule.subtype) ≃ₗ[Ω]
      bogomolovCohomology Ω (L ⧸ H) :=
  (bogomolovTraRangeEquivDualQuot H hH).trans
    (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hsurj))

/-- Under the finite-dimensionality hypothesis `[FiniteDimensional Ω ((L' ∩ H) ⧸ ⟨K(L) ∩ H⟩)]`
(see `README.md#formalization-notes` and `Errata.lean` for the counterexample when omitted),
`(L' ∩ H) ⧸ ⟨K(L) ∩ H⟩ ≃ₗ[Ω] LinearMap.range (bogomolovTra H hH)`. -/
noncomputable def bogomolovTraRangeEquivQuot (H : LieIdeal Ω L) (hH : H ≤ center Ω L)
    [FiniteDimensional Ω
      (↥(derivedSeries Ω L 1 ⊓ H) ⧸
        (bracketSpanSubmodule Ω L H.toSubmodule).comap
          (derivedSeries Ω L 1 ⊓ H).toSubmodule.subtype)] :
    (↥(derivedSeries Ω L 1 ⊓ H) ⧸
        (bracketSpanSubmodule Ω L H.toSubmodule).comap
          (derivedSeries Ω L 1 ⊓ H).toSubmodule.subtype) ≃ₗ[Ω]
      LinearMap.range (bogomolovTra H hH) :=
  let b := Module.Free.chooseBasis Ω
    (↥(derivedSeries Ω L 1 ⊓ H) ⧸
      (bracketSpanSubmodule Ω L H.toSubmodule).comap
        (derivedSeries Ω L 1 ⊓ H).toSubmodule.subtype)
  b.toDualEquiv.trans (bogomolovTraRangeEquivDualQuot H hH)

/-- Under `[FiniteDimensional Ω ((L' ∩ H) ⧸ ⟨K(L) ∩ H⟩)]`, if `bogomolovTra H hH` is
surjective then `(L' ∩ H) ⧸ ⟨K(L) ∩ H⟩ ≃ₗ[Ω] B₀(L ⧸ H)`. -/
noncomputable def bogomolovCohomologyEquivQuotOfSurjective (H : LieIdeal Ω L)
    (hH : H ≤ center Ω L)
    [FiniteDimensional Ω
      (↥(derivedSeries Ω L 1 ⊓ H) ⧸
        (bracketSpanSubmodule Ω L H.toSubmodule).comap
          (derivedSeries Ω L 1 ⊓ H).toSubmodule.subtype)]
    (hsurj : Function.Surjective (bogomolovTra H hH)) :
    (↥(derivedSeries Ω L 1 ⊓ H) ⧸
        (bracketSpanSubmodule Ω L H.toSubmodule).comap
          (derivedSeries Ω L 1 ⊓ H).toSubmodule.subtype) ≃ₗ[Ω]
      bogomolovCohomology Ω (L ⧸ H) :=
  (bogomolovTraRangeEquivQuot H hH).trans
    (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hsurj))

end StemCoverAndThm9

/-! ### Hopf-Type Formula for `B₀(L)` and Equivalence `B(L) ≃ B₀(L)` -/

section HopfTheorem

variable {Ω L : Type*} [Field Ω] [LieRing L] [LieAlgebra Ω L]

/-- **Hopf-type formula for `B₀(L)`**: for any finite-dimensional Lie algebra `L` over `Ω` with
surjective free presentation `π : FreeLieAlgebra Ω X →ₗ⁅Ω⁆ L` (`R = π.ker`),
`B₀(L) ≃ₗ[Ω] (F' ∩ R) ⧸ ⟨K(F) ∩ R⟩`. -/
noncomputable def bogomolovCohomologyEquivHopfQuotient [FiniteDimensional Ω L] {X : Type*}
    (π : FreeLieAlgebra Ω X →ₗ⁅Ω⁆ L) (hπ : Function.Surjective π) :
    bogomolovCohomology Ω L ≃ₗ[Ω] BogomolovHopfQuotient π :=
  (bogomolovCohomologyEquivBogomolovMultiplier Ω L).trans
    (ExteriorSquare.bogomolovMultiplierEquivHopfQuotient π hπ)

/-- For any finite-dimensional Lie algebra `L` over a field `Ω`, the homological Bogomolov
multiplier `B(L)` is isomorphic to `B₀(L)`. -/
noncomputable def bogomolovMultiplierEquivBogomolovCohomology [FiniteDimensional Ω L] :
    ExteriorSquare.BogomolovMultiplier Ω L ≃ₗ[Ω] bogomolovCohomology Ω L :=
  (bogomolovCohomologyEquivBogomolovMultiplier Ω L).symm

end HopfTheorem

end Papers.arxiv_2301_01963
