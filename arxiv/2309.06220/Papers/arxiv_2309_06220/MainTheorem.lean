module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Fisher, Mengzhen Liu, "Minimisation of
   2-coverings of genus 2 Jacobians", arXiv:2309.06220, https://arxiv.org/abs/2309.06220, DOI:
   https://doi.org/10.1007/s00229-024-01602-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.PrimeFin
public import Papers.arxiv_2309_06220.CaseSixCounterexample
public import Papers.arxiv_2309_06220.CasesSevenToEight

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Main Theorems: Correctness of the Minimisation Algorithm and Global Applications

Unconditional completeness and soundness of Algorithm 2.4 (`\label{main_alg}`) within at most `4`
iterations across all 8 minimal weight cases (`mainAlgAccepts_iff_isMinimisable`), minimality
characterizations and local descent (`isMinimalModel_iff_integral_not_mainAlgAccepts`), finiteness
of bad primes over `ℚ` by factoring (`goodReductionBadPrimes`, `modelBadPrimes`), global
`SL_4(ℤ) → SL_4(ℤ/pℤ)` coordinate lifts preserving valuations at all primes
(`exists_sl_int_lift_preserves_all_primes`), and joint non-vacuity checks over `ℚ`, proved under
standard Lean axioms from Tom Fisher and Mengzhen Liu, *Minimisation of 2-coverings of genus 2
Jacobians* (`arXiv:2309.06220v1`, Sections 1, 2, 3, and 5), in
`namespace Papers.«arxiv-2309.06220»`.

## Main declarations

* `cases_mainAlgIter`, `mainAlgAccepts_of_isMinimisable`, `mainAlgAccepts_iff_isMinimisable`
* `isMinimisable_iff_exists_strictlySmaller_model`,
  `exists_strictlySmaller_model_of_mainAlgAccepts`, `isMinimalModel_iff_integral_not_isMinimisable`,
  `isMinimalModel_iff_integral_not_mainAlgAccepts`, `exists_kEquiv_minimalModel_not_mainAlgAccepts`
* `valK_ratLoc_nonneg_of_not_dvd_den`, `valK_ratLoc_eq_zero_of_not_dvd`,
  `goodReductionBadPrimes`, `valK_ratLoc_goodReduction_outside`,
  `modelBadPrimes`, `isMinimalModel_ratLoc_outside_modelBadPrimes`,
  `exists_sl_int_lift_preserves_all_primes`
* `mainAlgAccepts_ex5Init1`, `mainAlgAccepts_ex5Init2`, `mainAlgAccepts_ex5Init3`,
  `case6CounterH_accepted`, `joint_nonvacuity_rational_and_algorithm`

## Source correspondence

`main.tex` (`arXiv:2309.06220v1`):
- Section 2 (lines 266–400, Algorithm 2.4 `\label{main_alg}`): `mainAlgAccepts_iff_isMinimisable`,
  `isMinimalModel_iff_integral_not_mainAlgAccepts`, `goodReductionBadPrimes`,
  `modelBadPrimes`, `isMinimalModel_ratLoc_outside_modelBadPrimes`.
- Section 3 (lines 421–427): `exists_sl_int_lift_preserves_all_primes`.
- Section 5 (`\label{sec:proof}`, lines 677–981): `cases_mainAlgIter`, `mainAlgAccepts_ex5Init1`,
  `mainAlgAccepts_ex5Init2`, `mainAlgAccepts_ex5Init3`, `case6CounterH_accepted`.

## Formalization notes

In `arXiv:2309.06220v1`, Section 5, Case 6 (lines 872–875), the intermediate `(1, 2, 1)`
block-diagonal sub-claim fails at `p = 3` (`case6CounterH_blockDiag121_not_dvd_pi_sq`);
`case6_mainAlgIter` proves Case 6 directly without it, so the full main equivalence
`mainAlgAccepts_iff_isMinimisable` holds unconditionally. See `## Formalization Notes` in
`Papers/arxiv-2309.06220/README.md`.
-/

public section

namespace Papers.arxiv_2309_06220

open scoped Matrix Polynomial Papers.arxiv_2309_06220

/-! ### 1. Completeness and Correctness of Algorithm 2.4 -/

section MainCorrectness

/-- Combined completeness theorem across all 8 canonical cases: any minimal form satisfying
`CaseTableHyp 𝒪 c H` and `NotEarlierCase 𝒪 c H` is accepted by `MainAlgIter` within
`(caseColumn c : ℕ)` iterations. -/
theorem cases_mainAlgIter {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : Irreducible π)
    (c : Fin 8) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (hH : CaseTableHyp 𝒪 (K := K) c H) (hnot : NotEarlierCase 𝒪 (K := K) c H) :
    MainAlgIter 𝒪 (K := K) π hπ (caseColumn c : ℕ) H := by
  by_cases hc6 : c < 6
  · exact casesOneToSix_mainAlgIter π hπ hc6 H hH hnot
  · have h67 : c = 6 ∨ c = 7 := by fin_cases c <;> simp at hc6 ⊢
    rcases h67 with rfl | rfl
    · exact case7_mainAlgIter 𝒪 π hπ H hH hnot
    · exact case8_mainAlgIter 𝒪 π hπ H hH hnot

/-- Completeness of Algorithm 2.4: every minimisable integral quadratic form `H` over `𝒪` is
accepted by `MainAlgAccepts 𝒪 π hπ H` (`MainAlgIter 𝒪 π hπ 4 H`). -/
theorem mainAlgAccepts_of_isMinimisable (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (hmin : IsMinimisable 𝒪 (K := K) H) :
    MainAlgAccepts 𝒪 (K := K) π hπ H := by
  obtain ⟨P, hP⟩ := (isMinimisable_iff_exists_gl 𝒪 H).mp hmin
  obtain ⟨c₀, U₀, hc₀ | hc₀⟩ := exists_caseTable_of_shrinks 𝒪 K hπ H ⟨P, hP⟩
  · let H₀ := quadGLOAct H U₀
    have hH₀ : CaseTableHyp 𝒪 (K := K) c₀ H₀ := by
      dsimp only [H₀]
      rw [caseTableHyp_def, quadGLOAct_def]
      exact hc₀
    obtain ⟨c, H₁, _, htab, hnot, hequiv⟩ := exists_minimal_caseTableHyp 𝒪 π hπ hH₀
    have hcol : (caseColumn c : ℕ) ≤ 4 := caseColumn_le_four c
    have hm := mainAlgIter_mono 𝒪 π hπ hcol H₁ (cases_mainAlgIter π hπ c H₁ htab hnot)
    rw [mainAlgAccepts_def, ← mainAlgIter_quadGLOAct_iff 𝒪 π hπ 4 H U₀]
    exact (hequiv 4).mpr hm
  · let H₀ := dualQuad (quadGLOAct H U₀)
    have hH₀ : CaseTableHyp 𝒪 (K := K) c₀ H₀ := by
      dsimp only [H₀]
      rw [caseTableHyp_def, quadGLOAct_def]
      exact hc₀
    obtain ⟨c, H₁, _, htab, hnot, hequiv⟩ := exists_minimal_caseTableHyp 𝒪 π hπ hH₀
    have hcol : (caseColumn c : ℕ) ≤ 4 := caseColumn_le_four c
    have hm := mainAlgIter_mono 𝒪 π hπ hcol H₁ (cases_mainAlgIter π hπ c H₁ htab hnot)
    rw [mainAlgAccepts_def, ← mainAlgIter_quadGLOAct_iff 𝒪 π hπ 4 H U₀,
      ← mainAlgIter_dualQuad_iff 𝒪 π hπ 4 (quadGLOAct H U₀)]
    exact (hequiv 4).mpr hm

/-- **Main Correctness Theorem (Algorithm 2.4)**: over any discrete valuation ring `𝒪` with
fraction field `K` and uniformizer `π`, Algorithm 2.4 accepts an integral quadratic form `H`
within `4` iterations if and only if `H` is minimisable over `K`. -/
theorem mainAlgAccepts_iff_isMinimisable (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    MainAlgAccepts 𝒪 (K := K) π hπ H ↔ IsMinimisable 𝒪 (K := K) H :=
  ⟨mainAlgAccepts_sound 𝒪 π hπ H, mainAlgAccepts_of_isMinimisable 𝒪 π hπ H⟩

end MainCorrectness

/-! ### 2. Minimality Characterization and Local Descent -/

section MinimalityAndDescent

/-- Given an integral model `(lam, H)` over `𝒪` with integral lift `H₀`, `H₀` is minimisable
over `K` if and only if `(lam, H)` is `K`-equivalent to an integral model `(lam', H')` with
strictly smaller valuation `valK 𝒪 lam'.1 < valK 𝒪 lam.1`. -/
theorem isMinimisable_iff_exists_strictlySmaller_model (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {f : Polynomial K} {lam : Kˣ} {H : QuadraticForm K (Fin 6 → K)}
    (hm : IsIntegralModel 𝒪 f lam H) {H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪)}
    (hH₀ : mapQuad (algebraMap 𝒪 K) H₀ = H) :
    IsMinimisable 𝒪 (K := K) H₀ ↔
      ∃ (lam' : Kˣ) (H' : QuadraticForm K (Fin 6 → K)),
        KEquiv (lam, H) (lam', H') ∧ IsIntegralModel 𝒪 f lam' H' ∧
          valK 𝒪 lam'.1 < valK 𝒪 lam.1 := by
  constructor
  · intro h
    rw [isMinimisable_def] at h
    rcases h with ⟨P, hP⟩
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
    have hpi_ne : algebraMap 𝒪 K π ≠ 0 :=
      (map_ne_zero_iff (algebraMap 𝒪 K) (IsFractionRing.injective 𝒪 K)).mpr hπ.ne_zero
    let c : Kˣ := Units.mk0 (algebraMap 𝒪 K π)⁻¹ (inv_ne_zero hpi_ne)
    let lam' : Kˣ := c * lam
    let H' : QuadraticForm K (Fin 6 → K) := c.1 • quadPGLAct H P
    have heq : KEquiv (lam, H) (lam', H') :=
      (kEquiv_def _ _).mpr ⟨(c, P), by simp [modelAct_def, lam', H']⟩
    have hm' : IsModel f lam' H' := heq.isModel ((isIntegralModel_iff _ _ _ _).mp hm).1
    have hval_c : valK 𝒪 c.1 = (-1 : WithTop ℤ) := by
      simp [c, valK_inv, valK_algebraMap_pi 𝒪 hπ]
    have hpos : 0 < valQuad 𝒪 (quadPGLAct H P) := hH₀ ▸ hP
    rw [valQuad_pos_iff] at hpos
    have hH' : 0 ≤ valQuad 𝒪 H' := by
      rw [valQuad_nonneg_iff]
      intro i j
      rw [show H' = c.1 • quadPGLAct H P from rfl, coeffUpper_smul, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, valK_mul, hval_c]
      have hij := hpos i j
      cases hv : valK 𝒪 (coeffUpper (quadPGLAct H P) i j) with
      | top => simp
      | coe a =>
          rw [hv, ← WithTop.coe_one, WithTop.coe_le_coe] at hij
          rw [← WithTop.coe_one, ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add,
            ← WithTop.coe_zero, WithTop.coe_le_coe]
          omega
    have hlt : valK 𝒪 lam'.1 < valK 𝒪 lam.1 := by
      cases hv : valK 𝒪 lam.1 with
      | top => exact False.elim (((valK_ne_top_iff 𝒪).mpr lam.ne_zero) hv)
      | coe vl =>
          change valK 𝒪 (c.1 * lam.1) < (vl : WithTop ℤ)
          rw [valK_mul, hval_c, hv, ← WithTop.coe_one,
            ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add, WithTop.coe_lt_coe]
          omega
    exact ⟨lam', H', heq, (isIntegralModel_iff _ _ _ _).mpr ⟨hm', hH'⟩, hlt⟩
  · rintro ⟨lam', H', heq, hint', hlt⟩
    rcases (kEquiv_def _ _).mp heq with ⟨⟨c, P⟩, hact⟩
    rw [modelAct_def] at hact
    have hlam' : c * lam = lam' := congrArg Prod.fst hact
    have hH' : c.1 • quadPGLAct H P = H' := congrArg Prod.snd hact
    have hvc : valK 𝒪 c.1 < 0 := by
      cases hc : valK 𝒪 c.1 with
      | top => exact False.elim (((valK_ne_top_iff 𝒪).mpr c.ne_zero) hc)
      | coe vc =>
          cases hl : valK 𝒪 lam.1 with
          | top => exact False.elim (((valK_ne_top_iff 𝒪).mpr lam.ne_zero) hl)
          | coe vl =>
              rw [← hlam', Units.val_mul, valK_mul, hc, hl, ← WithTop.coe_add,
                WithTop.coe_lt_coe] at hlt
              rw [← WithTop.coe_zero, WithTop.coe_lt_coe]
              omega
    have hcinv : (1 : WithTop ℤ) ≤ valK 𝒪 (c⁻¹).1 := by
      rw [Units.val_inv_eq_inv_val, valK_inv]
      cases hc : valK 𝒪 c.1 with
      | top => exact False.elim (((valK_ne_top_iff 𝒪).mpr c.ne_zero) hc)
      | coe vc =>
          rw [hc, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hvc
          rw [← WithTop.coe_one, ← WithTop.LinearOrderedAddCommGroup.coe_neg, WithTop.coe_le_coe]
          omega
    refine (isMinimisable_def 𝒪 H₀).mpr ⟨P, ?_⟩
    rw [hH₀, valQuad_pos_iff]
    intro i j
    have hquad_eq : quadPGLAct H P = (c⁻¹).1 • H' := by
      rw [← hH', smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    rw [hquad_eq, coeffUpper_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, valK_mul]
    have hij := (valQuad_nonneg_iff 𝒪 H').mp ((isIntegralModel_iff _ _ _ _).mp hint').2 i j
    cases h1 : valK 𝒪 (c⁻¹).1 with
    | top => simp
    | coe a =>
        cases h2 : valK 𝒪 (coeffUpper H' i j) with
        | top => simp
        | coe b =>
            rw [h1, ← WithTop.coe_one, WithTop.coe_le_coe] at hcinv
            rw [h2, ← WithTop.coe_zero, WithTop.coe_le_coe] at hij
            rw [← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_le_coe]
            omega

/-- Descent step for Algorithm 2.4: if `(lam, H)` is an integral model over `𝒪` whose lift
`H₀` is accepted by `MainAlgAccepts 𝒪 π hπ H₀`, there exists a `K`-equivalent integral model
`(lam', H')` with strictly smaller `valK 𝒪 lam'.1`. -/
theorem exists_strictlySmaller_model_of_mainAlgAccepts (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) {f : Polynomial K} {lam : Kˣ}
    {H : QuadraticForm K (Fin 6 → K)} (hm : IsIntegralModel 𝒪 f lam H)
    {H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH₀ : mapQuad (algebraMap 𝒪 K) H₀ = H)
    (hacc : MainAlgAccepts 𝒪 (K := K) π hπ H₀) :
    ∃ (lam' : Kˣ) (H' : QuadraticForm K (Fin 6 → K)),
      KEquiv (lam, H) (lam', H') ∧ IsIntegralModel 𝒪 f lam' H' ∧
        valK 𝒪 lam'.1 < valK 𝒪 lam.1 :=
  (isMinimisable_iff_exists_strictlySmaller_model 𝒪 hm hH₀).mp
    (mainAlgAccepts_sound 𝒪 π hπ H₀ hacc)

/-- Minimality criterion via `IsMinimisable`: `(lam, H)` is minimal over `𝒪` if and only if it is
integral and its integral lift `H₀` is not minimisable over `K`. -/
theorem isMinimalModel_iff_integral_not_isMinimisable (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {f : Polynomial K} {lam : Kˣ} {H : QuadraticForm K (Fin 6 → K)}
    {H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH₀ : mapQuad (algebraMap 𝒪 K) H₀ = H) :
    IsMinimalModel 𝒪 f lam H ↔
      IsIntegralModel 𝒪 f lam H ∧ ¬ IsMinimisable 𝒪 (K := K) H₀ := by
  constructor
  · intro h
    rw [isMinimalModel_iff] at h
    rcases h with ⟨hint, hmin⟩
    refine ⟨hint, fun hminim ↦ ?_⟩
    obtain ⟨lam', H', heq, hint', hlt⟩ :=
      (isMinimisable_iff_exists_strictlySmaller_model 𝒪 hint hH₀).mp hminim
    exact absurd hlt (not_lt_of_ge (hmin lam' H' heq hint'))
  · rintro ⟨hint, hnminim⟩
    rw [isMinimalModel_iff]
    refine ⟨hint, fun lam' H' heq hint' ↦ by_contra fun hnot ↦ hnminim ?_⟩
    exact (isMinimisable_iff_exists_strictlySmaller_model 𝒪 hint hH₀).mpr
      ⟨lam', H', heq, hint', lt_of_not_ge hnot⟩

/-- Minimality criterion via Algorithm 2.4: `(lam, H)` is minimal over `𝒪` if and only if it is
integral and `MainAlgAccepts 𝒪 π hπ H₀` returns `False`. -/
theorem isMinimalModel_iff_integral_not_mainAlgAccepts (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) {f : Polynomial K} {lam : Kˣ}
    {H : QuadraticForm K (Fin 6 → K)} {H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪)}
    (hH₀ : mapQuad (algebraMap 𝒪 K) H₀ = H) :
    IsMinimalModel 𝒪 f lam H ↔
      IsIntegralModel 𝒪 f lam H ∧ ¬ MainAlgAccepts 𝒪 (K := K) π hπ H₀ := by
  rw [isMinimalModel_iff_integral_not_isMinimisable 𝒪 hH₀, mainAlgAccepts_iff_isMinimisable]

/-- Every model `(lam, H)` of a separable degree-`6` polynomial is `K`-equivalent to a minimal
integral model `(lam', H')` with lift `H'₀` rejected by Algorithm 2.4. -/
theorem exists_kEquiv_minimalModel_not_mainAlgAccepts (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) {f : Polynomial K} {lam : Kˣ}
    {H : QuadraticForm K (Fin 6 → K)} (hm : IsModel f lam H) (hsep : f.Separable) :
    ∃ (lam' : Kˣ) (H' : QuadraticForm K (Fin 6 → K)) (H'₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪)),
      KEquiv (lam, H) (lam', H') ∧ IsMinimalModel 𝒪 f lam' H' ∧
        mapQuad (algebraMap 𝒪 K) H'₀ = H' ∧ ¬ MainAlgAccepts 𝒪 (K := K) π hπ H'₀ := by
  obtain ⟨lam', H', heq, hmin⟩ := exists_kEquiv_minimalModel 𝒪 hm hsep
  have hint' : IsIntegralModel 𝒪 f lam' H' := ((isMinimalModel_iff _ _ _ _).mp hmin).1
  obtain ⟨H'₀, hH'₀⟩ :=
    (exists_integral_lift_of_valQuad_nonneg 𝒪).mp ((isIntegralModel_iff _ _ _ _).mp hint').2
  have hnacc := ((isMinimalModel_iff_integral_not_mainAlgAccepts 𝒪 π hπ hH'₀).mp hmin).2
  exact ⟨lam', H', H'₀, heq, hmin, hH'₀, hnacc⟩

end MinimalityAndDescent

/-! ### 3. Global `ℚ` Finite Bad Primes and `SL_4(ℤ)` Lifting -/

section GlobalQApplications

private theorem isUnit_int_ratLoc_of_not_dvd (p : ℕ) [Fact p.Prime] {n : ℤ}
    (hndvd : ¬ ((p : ℤ) ∣ n)) :
    IsUnit (algebraMap ℤ (RatLoc p) n) := by
  have hnot : n ∉ Ideal.span {(p : ℤ)} := by
    rwa [Ideal.mem_span_singleton]
  exact IsLocalization.map_units (RatLoc p) (⟨n, hnot⟩ : (Ideal.span {(p : ℤ)}).primeCompl)

private theorem isUnit_natCast_ratLoc_of_not_dvd (p : ℕ) [Fact p.Prime] {m : ℕ}
    (hndvd : ¬ p ∣ m) :
    IsUnit (algebraMap ℤ (RatLoc p) (m : ℤ)) :=
  isUnit_int_ratLoc_of_not_dvd p fun hdvd ↦ hndvd (Int.ofNat_dvd.mp hdvd)

/-- Any rational number whose denominator is not divisible by prime `p` has nonnegative valuation
at `RatLoc p`. -/
theorem valK_ratLoc_nonneg_of_not_dvd_den (p : ℕ) [Fact p.Prime] {q : ℚ} (hq : ¬ p ∣ q.den) :
    0 ≤ valK (RatLoc p) q := by
  obtain ⟨u, hu⟩ := isUnit_natCast_ratLoc_of_not_dvd p hq
  have hu_rat : algebraMap (RatLoc p) ℚ (u : RatLoc p) = (q.den : ℚ) := by
    rw [hu, ← IsScalarTower.algebraMap_apply ℤ (RatLoc p) ℚ]
    simp
  have hu_inv : algebraMap (RatLoc p) ℚ ((u⁻¹ : (RatLoc p)ˣ) : RatLoc p) = (q.den : ℚ)⁻¹ := by
    rw [← hu_rat]
    exact eq_inv_of_mul_eq_one_left <| by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have hlift : algebraMap (RatLoc p) ℚ (algebraMap ℤ (RatLoc p) q.num * (u⁻¹ : (RatLoc p)ˣ)) =
      q := by
    rw [map_mul, ← IsScalarTower.algebraMap_apply ℤ (RatLoc p) ℚ, hu_inv]
    simp only [eq_intCast]
    rw [← div_eq_mul_inv, Rat.num_div_den]
  rw [← hlift]
  exact valK_algebraMap_nonneg (RatLoc p) _

/-- Any nonzero rational number whose numerator and denominator are not divisible by prime `p`
has valuation `0` at `RatLoc p`. -/
theorem valK_ratLoc_eq_zero_of_not_dvd (p : ℕ) [Fact p.Prime] {q : ℚ}
    (hnum : ¬ p ∣ q.num.natAbs) (hden : ¬ p ∣ q.den) :
    valK (RatLoc p) q = 0 := by
  have hnum_int : ¬ ((p : ℤ) ∣ q.num) := fun hdvd ↦ hnum (Int.natCast_dvd.mp hdvd)
  obtain ⟨u₁, hu₁⟩ := isUnit_int_ratLoc_of_not_dvd p hnum_int
  obtain ⟨u₂, hu₂⟩ := isUnit_natCast_ratLoc_of_not_dvd p hden
  have h1 : algebraMap (RatLoc p) ℚ (u₁ : RatLoc p) = (q.num : ℚ) := by
    rw [hu₁, ← IsScalarTower.algebraMap_apply ℤ (RatLoc p) ℚ]
    simp
  have h2 : algebraMap (RatLoc p) ℚ ((u₂⁻¹ : (RatLoc p)ˣ) : RatLoc p) = (q.den : ℚ)⁻¹ := by
    have hu₂_rat : algebraMap (RatLoc p) ℚ (u₂ : RatLoc p) = (q.den : ℚ) := by
      rw [hu₂, ← IsScalarTower.algebraMap_apply ℤ (RatLoc p) ℚ]
      simp
    rw [← hu₂_rat]
    exact eq_inv_of_mul_eq_one_left <| by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have hlift : algebraMap (RatLoc p) ℚ ((u₁ * u₂⁻¹ : (RatLoc p)ˣ) : RatLoc p) = q := by
    rw [Units.val_mul, map_mul, h1, h2, ← div_eq_mul_inv, Rat.num_div_den]
  rw [← hlift]
  exact valK_algebraMap_unit (RatLoc p) (u₁ * u₂⁻¹)

/-- Finite set of primes dividing the numerators or denominators of `f.coeff 6` or `f.discr`. -/
noncomputable def goodReductionBadPrimes (f : ℚ[X]) : Finset ℕ :=
  (f.coeff 6).num.natAbs.primeFactors ∪ (f.coeff 6).den.primeFactors ∪
    f.discr.num.natAbs.primeFactors ∪ f.discr.den.primeFactors

/-- Definitional unfolding of `goodReductionBadPrimes`. -/
theorem goodReductionBadPrimes_def (f : ℚ[X]) :
    goodReductionBadPrimes f =
      (f.coeff 6).num.natAbs.primeFactors ∪ (f.coeff 6).den.primeFactors ∪
        f.discr.num.natAbs.primeFactors ∪ f.discr.den.primeFactors := by rfl

/-- Outside the finite prime-factor set `goodReductionBadPrimes f`, both `f.coeff 6` and
`f.discr` have valuation `0` at `RatLoc p`, so every `RatLoc p`-integral model `(lam, H)` of
`y^2 = f(x)` automatically satisfies `0 ≤ valK (RatLoc p) lam.1`. -/
theorem valK_ratLoc_goodReduction_outside {f : ℚ[X]} (hf6 : f.coeff 6 ≠ 0) (hdiscr : f.discr ≠ 0)
    (p : ℕ) [Fact p.Prime] (hp : p ∉ goodReductionBadPrimes f) :
    valK (RatLoc p) (f.coeff 6) = 0 ∧ valK (RatLoc p) f.discr = 0 ∧
      ∀ (lam : ℚˣ) (H : QuadraticForm ℚ (Fin 6 → ℚ)),
        IsIntegralModel (RatLoc p) f lam H → 0 ≤ valK (RatLoc p) lam.1 := by
  have hp_prime : p.Prime := Fact.out
  rw [goodReductionBadPrimes_def] at hp
  have h1 : p ∉ (f.coeff 6).num.natAbs.primeFactors := fun h ↦ hp (by simp [h])
  have h2 : p ∉ (f.coeff 6).den.primeFactors := fun h ↦ hp (by simp [h])
  have h3 : p ∉ f.discr.num.natAbs.primeFactors := fun h ↦ hp (by simp [h])
  have h4 : p ∉ f.discr.den.primeFactors := fun h ↦ hp (by simp [h])
  have hnum6 : ¬ p ∣ (f.coeff 6).num.natAbs := fun hd ↦
    h1 (hp_prime.mem_primeFactors hd (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hf6)))
  have hden6 : ¬ p ∣ (f.coeff 6).den := fun hd ↦
    h2 (hp_prime.mem_primeFactors hd (f.coeff 6).den_nz)
  have hnumD : ¬ p ∣ f.discr.num.natAbs := fun hd ↦
    h3 (hp_prime.mem_primeFactors hd (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hdiscr)))
  have hdenD : ¬ p ∣ f.discr.den := fun hd ↦
    h4 (hp_prime.mem_primeFactors hd f.discr.den_nz)
  have hv6 := valK_ratLoc_eq_zero_of_not_dvd p hnum6 hden6
  have hvD := valK_ratLoc_eq_zero_of_not_dvd p hnumD hdenD
  exact ⟨hv6, hvD, fun lam H hm ↦ valK_lam_nonneg_of_good_reduction (RatLoc p) hm hv6 hvD⟩

/-- Finite set of candidate bad primes for a rational model `(lam, H)` of `y^2 = f(x)`, obtained
by factoring `f.coeff 6`, `f.discr`, `lam`, and the coefficients of `H`. -/
noncomputable def modelBadPrimes (f : ℚ[X]) (lam : ℚˣ) (H : QuadraticForm ℚ (Fin 6 → ℚ)) :
    Finset ℕ :=
  goodReductionBadPrimes f ∪ lam.1.num.natAbs.primeFactors ∪ lam.1.den.primeFactors ∪
    (Finset.univ.biUnion fun ij : Fin 6 × Fin 6 ↦ (coeffUpper H ij.1 ij.2).den.primeFactors)

/-- Definitional unfolding of `modelBadPrimes`. -/
theorem modelBadPrimes_def (f : ℚ[X]) (lam : ℚˣ) (H : QuadraticForm ℚ (Fin 6 → ℚ)) :
    modelBadPrimes f lam H =
      goodReductionBadPrimes f ∪ lam.1.num.natAbs.primeFactors ∪ lam.1.den.primeFactors ∪
        (Finset.univ.biUnion fun ij : Fin 6 × Fin 6 ↦
          (coeffUpper H ij.1 ij.2).den.primeFactors) := by
  rfl

/-- **Automatic Global Minimality**: for any rational model `(lam, H)` of a smooth genus-`2`
curve `y^2 = f(x)` (`f.Separable`), `(lam, H)` is automatically minimal at `RatLoc p` (and its
integral lift is neither minimisable nor accepted by Algorithm 2.4) for every prime `p` outside the
finite prime-factor set `modelBadPrimes f lam H`. -/
theorem isMinimalModel_ratLoc_outside_modelBadPrimes {f : ℚ[X]} {lam : ℚˣ}
    {H : QuadraticForm ℚ (Fin 6 → ℚ)} (hm : IsModel f lam H) (hsep : f.Separable)
    (p : ℕ) [Fact p.Prime] (hp : p ∉ modelBadPrimes f lam H) :
    IsMinimalModel (RatLoc p) f lam H ∧
      ∃ H₀ : QuadraticForm (RatLoc p) (Fin 6 → RatLoc p),
        mapQuad (algebraMap (RatLoc p) ℚ) H₀ = H ∧
        ¬ IsMinimisable (RatLoc p) (K := ℚ) H₀ ∧
        ¬ MainAlgAccepts (RatLoc p) (K := ℚ) (piLoc p) (irreducible_piLoc p) H₀ := by
  have hp_prime : p.Prime := Fact.out
  have hf_ne : f ≠ 0 := by
    intro h0
    have := hm.natDegree_eq_six
    rw [h0, Polynomial.natDegree_zero] at this
    omega
  have hdiscr : f.discr ≠ 0 := (Polynomial.discr_ne_zero_iff hf_ne).mpr hsep
  rw [modelBadPrimes_def] at hp
  have hgood : p ∉ goodReductionBadPrimes f := fun h ↦ hp (by simp [h])
  have hlam1 : p ∉ lam.1.num.natAbs.primeFactors := fun h ↦ hp (by simp [h])
  have hlam2 : p ∉ lam.1.den.primeFactors := fun h ↦ hp (by simp [h])
  have hHden (i j : Fin 6) : p ∉ (coeffUpper H i j).den.primeFactors := fun h ↦ by
    apply hp
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, Prod.exists, true_and]
    exact Or.inr ⟨i, j, h⟩
  obtain ⟨_, _, hnonneg_lam⟩ :=
    valK_ratLoc_goodReduction_outside ((isModel_iff f lam H).mp hm).1 hdiscr p hgood
  have hval_lam : valK (RatLoc p) lam.1 = 0 :=
    valK_ratLoc_eq_zero_of_not_dvd p
      (fun hd ↦ hlam1 (hp_prime.mem_primeFactors hd (Int.natAbs_ne_zero.mpr
        (Rat.num_ne_zero.mpr lam.ne_zero))))
      (fun hd ↦ hlam2 (hp_prime.mem_primeFactors hd lam.1.den_nz))
  have hint : IsIntegralModel (RatLoc p) f lam H := by
    rw [isIntegralModel_iff]
    refine ⟨hm, (valQuad_nonneg_iff (RatLoc p) H).mpr fun i j ↦ ?_⟩
    exact valK_ratLoc_nonneg_of_not_dvd_den p
      fun hd ↦ hHden i j (hp_prime.mem_primeFactors hd (coeffUpper H i j).den_nz)
  have hmin : IsMinimalModel (RatLoc p) f lam H := by
    rw [isMinimalModel_iff]
    refine ⟨hint, fun lam' H' _ hint' ↦ ?_⟩
    rw [hval_lam]
    exact hnonneg_lam lam' H' hint'
  obtain ⟨H₀, hH₀⟩ :=
    (exists_integral_lift_of_valQuad_nonneg (RatLoc p)).mp ((isIntegralModel_iff _ _ _ _).mp hint).2
  have hnacc := ((isMinimalModel_iff_integral_not_mainAlgAccepts (RatLoc p) (piLoc p)
    (irreducible_piLoc p) hH₀).mp hmin).2
  have hnminim := ((isMinimalModel_iff_integral_not_isMinimisable (RatLoc p) hH₀).mp hmin).2
  exact ⟨hmin, H₀, hH₀, hnminim, hnacc⟩

/-- **Section 3 Global `SL_4(ℤ)` Lifting**: for any prime `p` and modular matrix
`Ubar : SL_4(ℤ/pℤ)`, there exists a global integer lift `U : SL_4(ℤ)` reducing mod `p` to `Ubar`
whose `ℚ`-action preserves `IsModel f lam`, yields a `ℚ`-equivalent model, and preserves
`valQuad (RatLoc q)`, `IsIntegralModel (RatLoc q)`, and `IsMinimalModel (RatLoc q)` at every
prime `q`. -/
theorem exists_sl_int_lift_preserves_all_primes (p : ℕ) [Fact p.Prime]
    (Ubar : Matrix.SpecialLinearGroup (Fin 4) (ZMod p)) :
    ∃ U : Matrix.SpecialLinearGroup (Fin 4) ℤ,
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) U = Ubar ∧
      (∀ (f : ℚ[X]) (lam : ℚˣ) (H : QuadraticForm ℚ (Fin 6 → ℚ)),
        let P_Q : Matrix.ProjGenLinGroup (Fin 4) ℚ :=
          Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ) U.toGL)
        (IsModel f lam (quadPGLAct H P_Q) ↔ IsModel f lam H) ∧
        KEquiv (lam, H) (lam, quadPGLAct H P_Q)) ∧
      (∀ (q : ℕ) [Fact q.Prime] (H : QuadraticForm ℚ (Fin 6 → ℚ)),
        let P_Q : Matrix.ProjGenLinGroup (Fin 4) ℚ :=
          Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ) U.toGL)
        valQuad (RatLoc q) (quadPGLAct H P_Q) = valQuad (RatLoc q) H) ∧
      (∀ (q : ℕ) [Fact q.Prime] (f : ℚ[X]) (lam : ℚˣ) (H : QuadraticForm ℚ (Fin 6 → ℚ)),
        let P_Q : Matrix.ProjGenLinGroup (Fin 4) ℚ :=
          Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ) U.toGL)
        (IsIntegralModel (RatLoc q) f lam (quadPGLAct H P_Q) ↔
          IsIntegralModel (RatLoc q) f lam H) ∧
        (IsMinimalModel (RatLoc q) f lam (quadPGLAct H P_Q) ↔
          IsMinimalModel (RatLoc q) f lam H)) := by
  obtain ⟨U, hU⟩ := sl_map_zmod_surjective p (Fact.out : p.Prime).pos Ubar
  refine ⟨U, hU, ?_, ?_, ?_⟩
  · intro f lam H P_Q
    have heq : KEquiv (lam, H) (lam, quadPGLAct H P_Q) :=
      (kEquiv_def _ _).mpr ⟨(1, P_Q), by simp [modelAct_def]⟩
    exact ⟨(kEquiv_isModel_iff heq).symm, heq⟩
  · intro q _ H P_Q
    let U_q : GL (Fin 4) (RatLoc q) :=
      Matrix.GeneralLinearGroup.map (algebraMap ℤ (RatLoc q)) U.toGL
    have hmap : Matrix.GeneralLinearGroup.map (algebraMap (RatLoc q) ℚ) U_q =
        Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ) U.toGL := by
      apply Units.ext; ext i j
      change algebraMap (RatLoc q) ℚ (algebraMap ℤ (RatLoc q) (U.1 i j)) = (U.1 i j : ℚ)
      rw [← IsScalarTower.algebraMap_apply ℤ (RatLoc q) ℚ]
      simp
    have hval := valQuad_glO_act (RatLoc q) U_q H
    dsimp only [P_Q]
    rwa [quadPGLAct_mk, ← hmap]
  · intro q _ f lam H P_Q
    have heq : KEquiv (lam, H) (lam, quadPGLAct H P_Q) :=
      (kEquiv_def _ _).mpr ⟨(1, P_Q), by simp [modelAct_def]⟩
    let U_q : GL (Fin 4) (RatLoc q) :=
      Matrix.GeneralLinearGroup.map (algebraMap ℤ (RatLoc q)) U.toGL
    have hmap : Matrix.GeneralLinearGroup.map (algebraMap (RatLoc q) ℚ) U_q =
        Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ) U.toGL := by
      apply Units.ext; ext i j
      change algebraMap (RatLoc q) ℚ (algebraMap ℤ (RatLoc q) (U.1 i j)) = (U.1 i j : ℚ)
      rw [← IsScalarTower.algebraMap_apply ℤ (RatLoc q) ℚ]
      simp
    have hval : valQuad (RatLoc q) (quadPGLAct H P_Q) = valQuad (RatLoc q) H := by
      have hv := valQuad_glO_act (RatLoc q) U_q H
      dsimp only [P_Q]
      rwa [quadPGLAct_mk, ← hmap]
    have hint : IsIntegralModel (RatLoc q) f lam (quadPGLAct H P_Q) ↔
        IsIntegralModel (RatLoc q) f lam H := by
      simp only [isIntegralModel_iff, hval]
      exact and_congr_left fun _ ↦ (kEquiv_isModel_iff heq).symm
    refine ⟨hint, ?_⟩
    simp only [isMinimalModel_iff, hint]
    refine and_congr_right fun _ ↦ ⟨fun h lam' H' heq' hint' ↦ ?_, fun h lam' H' heq' hint' ↦ ?_⟩
    · exact h lam' H' (heq.symm.trans heq') hint'
    · exact h lam' H' (heq.trans heq') hint'

end GlobalQApplications

/-! ### 4. Joint Non-Vacuity and Concrete Rational Witnesses -/

section NonVacuity

private theorem isMinimisable_of_isAdmissible {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} {hπ : π ≠ 0} {w : Fin 4 → ℤ} {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)}
    (hadm : IsAdmissible 𝒪 K π hπ w H) :
    IsMinimisable 𝒪 (K := K) H := by
  rw [isAdmissible_def] at hadm
  rcases hadm with ⟨U, hU⟩
  refine (isMinimisable_def 𝒪 H).mpr
    ⟨Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U *
      diagPi 𝒪 π hπ w), ?_⟩
  simpa only [quadPGLAct_mk] using hU

/-- First Section 5 Case 7 (`rank = 3`) witness `ex5Init1 p` is minimisable and accepted by
Algorithm 2.4 at every prime `p`. -/
theorem mainAlgAccepts_ex5Init1 (p : ℕ) [Fact p.Prime] :
    IsMinimisable (RatLoc p) (K := ℚ) (ex5Init1 p) ∧
      MainAlgAccepts (RatLoc p) (K := ℚ) (piLoc p) (irreducible_piLoc p) (ex5Init1 p) := by
  have hmin : IsMinimisable (RatLoc p) (K := ℚ) (ex5Init1 p) :=
    isMinimisable_of_isAdmissible (ex5Init1_case7_and_rank3 p).2.1
  exact ⟨hmin, mainAlgAccepts_of_isMinimisable (RatLoc p) (piLoc p) (irreducible_piLoc p)
    (ex5Init1 p) hmin⟩

/-- Second Section 5 Case 7 (`rank = 4`) witness `ex5Init2 p` is minimisable and accepted by
Algorithm 2.4 at every prime `p`. -/
theorem mainAlgAccepts_ex5Init2 (p : ℕ) [Fact p.Prime] :
    IsMinimisable (RatLoc p) (K := ℚ) (ex5Init2 p) ∧
      MainAlgAccepts (RatLoc p) (K := ℚ) (piLoc p) (irreducible_piLoc p) (ex5Init2 p) := by
  have hmin : IsMinimisable (RatLoc p) (K := ℚ) (ex5Init2 p) :=
    isMinimisable_of_isAdmissible (ex5Init2_case7_and_rank4 p).2.1
  exact ⟨hmin, mainAlgAccepts_of_isMinimisable (RatLoc p) (piLoc p) (irreducible_piLoc p)
    (ex5Init2 p) hmin⟩

/-- Section 5 Case 8 (`rank = 5`) witness `ex5Init3 p` is minimisable and accepted by Algorithm 2.4
at every prime `p`. -/
theorem mainAlgAccepts_ex5Init3 (p : ℕ) [Fact p.Prime] :
    IsMinimisable (RatLoc p) (K := ℚ) (ex5Init3 p) ∧
      MainAlgAccepts (RatLoc p) (K := ℚ) (piLoc p) (irreducible_piLoc p) (ex5Init3 p) := by
  have hmin : IsMinimisable (RatLoc p) (K := ℚ) (ex5Init3 p) :=
    isMinimisable_of_isAdmissible (ex5Init3_case8_and_rank5 p).2.1
  exact ⟨hmin, mainAlgAccepts_of_isMinimisable (RatLoc p) (piLoc p) (irreducible_piLoc p)
    (ex5Init3 p) hmin⟩

/-- Case 6 counterexample `case6CounterH` over `ℤ_{(3)}` is a `RatLoc 3`-integral model of
`y^2 = case6CounterPoly(x)` accepted by Algorithm 2.4 (`MainAlgAccepts` holds), even though
every `(1, 2, 1)` block-diagonal element of `GL_4(ℤ_{(3)})` fails to make `π₃^2 ∣ H'_{15}`. -/
theorem case6CounterH_accepted :
    IsIntegralModel (RatLoc 3) case6CounterPoly 1
        (mapQuad (algebraMap (RatLoc 3) ℚ) case6CounterH) ∧
      IsMinimisable (RatLoc 3) (K := ℚ) case6CounterH ∧
      MainAlgAccepts (RatLoc 3) (K := ℚ) (piLoc 3) (irreducible_piLoc 3) case6CounterH ∧
      (∀ P : GL (Fin 4) (RatLoc 3), IsBlockDiag121 P.1 →
        ¬ (piLoc 3 ^ 2 ∣ coeffUpper
          (((P.det⁻¹ : (RatLoc 3)ˣ) : RatLoc 3) •
            case6CounterH.comp (wedge2 P.1).mulVecLin) 0 4)) := by
  have hint : IsIntegralModel (RatLoc 3) case6CounterPoly 1
      (mapQuad (algebraMap (RatLoc 3) ℚ) case6CounterH) :=
    (isIntegralModel_iff _ _ _ _).mpr ⟨isModel_case6CounterH,
      (exists_integral_lift_of_valQuad_nonneg (RatLoc 3)).mpr ⟨case6CounterH, rfl⟩⟩
  have hmin : IsMinimisable (RatLoc 3) (K := ℚ) case6CounterH :=
    isMinimisable_of_isAdmissible case6CounterH_caseTable_and_rank.2.1
  exact ⟨hint, hmin,
    mainAlgAccepts_of_isMinimisable (RatLoc 3) (piLoc 3) (irreducible_piLoc 3) case6CounterH hmin,
    fun P hP ↦ (case6CounterH_blockDiag121_not_dvd_pi_sq P hP).2⟩

/-- Joint non-vacuity check tying together Example 1.3 (`kEquiv_ex1`), the Section 5 4-iteration
acceptances, the Case 6 `(1, 2, 1)` counterexample acceptance, and an explicit non-minimisable
minimal rational model `witness_rat_isModel` at `p = 7` (`7 ∉ modelBadPrimes`). -/
theorem joint_nonvacuity_rational_and_algorithm :
    (ex1Poly.natDegree = 6 ∧ ex1Poly.Separable ∧ KEquiv (ex1Lam1, ex1H1) (ex1Lam2, ex1H2) ∧
      IsModel ex1Poly ex1Lam1 ex1H1 ∧ IsModel ex1Poly ex1Lam2 ex1H2) ∧
    (have : Fact (Nat.Prime 5) := ⟨by decide⟩;
      MainAlgAccepts (RatLoc 5) (K := ℚ) (piLoc 5) (irreducible_piLoc 5) (ex5Init1 5) ∧
      MainAlgAccepts (RatLoc 5) (K := ℚ) (piLoc 5) (irreducible_piLoc 5) (ex5Init2 5) ∧
      MainAlgAccepts (RatLoc 5) (K := ℚ) (piLoc 5) (irreducible_piLoc 5) (ex5Init3 5)) ∧
    MainAlgAccepts (RatLoc 3) (K := ℚ) (piLoc 3) (irreducible_piLoc 3) case6CounterH ∧
    let f : ℚ[X] := (Polynomial.X ^ 2 - 1) * (Polynomial.X ^ 2 - 4) * (Polynomial.X ^ 2 - 9)
    let H : QuadraticForm ℚ (Fin 6 → ℚ) :=
      quadOfUpper (Matrix.diagonal ![1 / 4, 1, 9 / 4, 1, 1, 1])
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    7 ∉ modelBadPrimes f 1 H ∧ IsMinimalModel (RatLoc 7) f 1 H ∧
      ∃ H₀ : QuadraticForm (RatLoc 7) (Fin 6 → RatLoc 7),
        mapQuad (algebraMap (RatLoc 7) ℚ) H₀ = H ∧
        ¬ IsMinimisable (RatLoc 7) (K := ℚ) H₀ ∧
        ¬ MainAlgAccepts (RatLoc 7) (K := ℚ) (piLoc 7) (irreducible_piLoc 7) H₀ := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨hw_deg, hw_sep, hw_mod⟩ := witness_rat_isModel
  let f : ℚ[X] := (Polynomial.X ^ 2 - 1) * (Polynomial.X ^ 2 - 4) * (Polynomial.X ^ 2 - 9)
  let H : QuadraticForm ℚ (Fin 6 → ℚ) :=
    quadOfUpper (Matrix.diagonal ![1 / 4, 1, 9 / 4, 1, 1, 1])
  have hf_eq : f = ∏ i : Fin 6, (Polynomial.X - Polynomial.C (![-3, -2, -1, 1, 2, 3] i)) := by
    dsimp [f]
    rw [Fin.prod_univ_six]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_neg, map_one,
      map_ofNat]
    ring
  let dInt : ℤ :=
    ∏ i : Fin 6, ∏ j ∈ Finset.Ioi i,
      ((![-3, -2, -1, 1, 2, 3] : Fin 6 → ℤ) i - ![-3, -2, -1, 1, 2, 3] j) ^ 2
  have hd_val : f.discr = (dInt : ℚ) := by
    rw [hf_eq, Polynomial.discr_prod_X_sub_C]
    simp only [dInt, Int.cast_prod, Int.cast_pow, Int.cast_sub]
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    fin_cases i <;> fin_cases j <;> simp
  have hd_not : ¬ 7 ∣ dInt.natAbs := by decide
  have hf6 : f.coeff 6 = 1 := by
    have hmon : f.Monic :=
      hf_eq ▸ Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
    rw [← hw_deg, ← Polynomial.leadingCoeff, hmon.leadingCoeff]
  have hnot_bad : 7 ∉ modelBadPrimes f 1 H := by
    rw [modelBadPrimes_def, goodReductionBadPrimes_def]
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, Prod.exists, true_and,
      hf6, hd_val, Units.val_one, Rat.num_one, Rat.den_one, Rat.num_intCast, Rat.den_intCast,
      Int.natAbs_one, Nat.primeFactors_one, Finset.notMem_empty, false_or, or_false]
    rintro (h | ⟨i, j, hij⟩)
    · exact hd_not (Nat.dvd_of_mem_primeFactors h)
    · have hsymm : ∀ a b : Fin 6, Matrix.diagonal (![1 / 4, 1, 9 / 4, 1, 1, 1] : Fin 6 → ℚ) b a =
          Matrix.diagonal ![1 / 4, 1, 9 / 4, 1, 1, 1] a b := fun a b ↦ by
        by_cases hab : a = b <;> simp [hab, eq_comm]
      have hc : coeffUpper H i j = Matrix.diagonal ![1 / 4, 1, 9 / 4, 1, 1, 1] i j := by
        dsimp only [H]
        rw [coeffUpper_quadOfUpper hsymm]
      rw [hc] at hij
      have hdvd : 7 ∣ (Matrix.diagonal (![1 / 4, 1, 9 / 4, 1, 1, 1] : Fin 6 → ℚ) i j).den :=
        Nat.dvd_of_mem_primeFactors hij
      fin_cases i <;> fin_cases j <;> simp at hdvd ; norm_num at hdvd
  obtain ⟨hmin7, hrest7⟩ := isMinimalModel_ratLoc_outside_modelBadPrimes hw_mod hw_sep 7 hnot_bad
  exact ⟨⟨ex1Poly_natDegree, ex1Poly_separable, kEquiv_ex1, isModel_ex1H1, isModel_ex1H2⟩,
    ⟨(mainAlgAccepts_ex5Init1 5).2, (mainAlgAccepts_ex5Init2 5).2,
      (mainAlgAccepts_ex5Init3 5).2⟩,
    case6CounterH_accepted.2.2.1,
    hnot_bad, hmin7, hrest7⟩

end NonVacuity

end Papers.arxiv_2309_06220
