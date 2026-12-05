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

public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Papers.arxiv_2309_06220.CoordinateChange
public import Papers.arxiv_2309_06220.ExampleOne
public import Papers.arxiv_2309_06220.Valuation

import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Localization.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Prime Localizations `ℤ_{(p)}` and Section 5 Four-Iteration Chains

Discrete valuation infrastructure for `ℤ_{(p)}` (`RatLoc p`, `piLoc p`) and complete verification
of the three Section 5 four-iteration minimisation chains (including alternative first-iteration
branches for the two Case 7 chains) from Tom Fisher and Mengzhen Liu, *Minimisation of 2-coverings
of genus 2 Jacobians* (`arXiv:2309.06220v1`, Section 5), proved under standard Lean axioms in
`namespace Papers.«arxiv-2309.06220»`.

## Main declarations

* **Prime localizations `ℤ_{(p)}`**: `RatLoc`, `piLoc`, `algebraMap_piLoc_rat`, `piLoc_ne_zero`,
  `span_piLoc_eq_maximalIdeal`, `irreducible_piLoc`, `residue_piLoc`, `valK_ratLoc_natCast_prime`,
  `valK_ratLoc_natCast_prime_pow`.
* **Shared chain helpers**: `quadPGLAct_diagPi_apply`, `mapQuad_proj_of_le`, `valQuad_eq_helper`,
  `rankQuad_of_kerQuad_spanFin6`, `not_all_caseTable_le_of_entry`.
* **Four-iteration chains**: `ex5Init1`, `ex5Init2`, `ex5Init3`, `ex5Weights12`, `ex5Weights3`,
  `ex5Weights1Alt`, `ex5Weights2Alt`, `ex5Chain1`, `ex5Chain2`, `ex5Chain3`, `ex5Chain1Alt`,
  `ex5Chain2Alt`, step transition theorems, `valQuad` tracks, and initial case/rank theorems.

## Source correspondence

`main.tex` (`arXiv:2309.06220v1`), Section 5, Example (lines
932–981). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2309_06220

open scoped Matrix Polynomial

/-! ### 1. Prime Localizations `ℤ_{(p)}` (`RatLoc`, `piLoc`) -/

section RatLocInfra

/-- The ideal `(p)` in `ℤ` is prime for every prime natural number `p`. -/
scoped instance instIsPrimeSpanNatPrime (p : ℕ) [Fact p.Prime] :
    (Ideal.span {(p : ℤ)}).IsPrime :=
  Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp Fact.out)

/-- Localization `ℤ_{(p)}` of `ℤ` at the prime ideal `(p)`. -/
abbrev RatLoc (p : ℕ) [Fact p.Prime] : Type :=
  Localization.AtPrime (Ideal.span {(p : ℤ)})

/-- `RatLoc p` is a discrete valuation ring. -/
scoped instance instIsDiscreteValuationRingRatLoc (p : ℕ) [Fact p.Prime] :
    IsDiscreteValuationRing (RatLoc p) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (A := ℤ)
    (fun hbot ↦ (Fact.out : p.Prime).ne_zero
      (Int.ofNat_eq_zero.mp (Ideal.span_singleton_eq_bot.mp hbot)))
    (RatLoc p)

/-- Canonical `RatLoc p`-algebra structure on `ℚ`. -/
noncomputable scoped instance instAlgebraRatLocRat (p : ℕ) [Fact p.Prime] :
    Algebra (RatLoc p) ℚ :=
  IsLocalization.localizationAlgebraOfSubmonoidLe (RatLoc p) ℚ
    (Ideal.span {(p : ℤ)}).primeCompl (nonZeroDivisors ℤ)
    (Ideal.primeCompl_le_nonZeroDivisors _)

/-- Scalar tower `ℤ → RatLoc p → ℚ`. -/
scoped instance instIsScalarTowerIntRatLocRat (p : ℕ) [Fact p.Prime] :
    @IsScalarTower ℤ (RatLoc p) ℚ
      Algebra.toSMul (instAlgebraRatLocRat p).toSMul Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq fun n ↦ by simp

/-- `ℚ` is a fraction field of `RatLoc p`. -/
scoped instance instIsFractionRingRatLocRat (p : ℕ) [Fact p.Prime] :
    IsFractionRing (RatLoc p) ℚ :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    (R := ℤ) (M := (Ideal.span {(p : ℤ)}).primeCompl) (RatLoc p) ℚ

/-- Uniformizer `p` in `RatLoc p`. -/
noncomputable def piLoc (p : ℕ) [Fact p.Prime] : RatLoc p :=
  algebraMap ℤ (RatLoc p) p

/-- Definitional unfolding of `piLoc`. -/
theorem piLoc_def (p : ℕ) [Fact p.Prime] : piLoc p = algebraMap ℤ (RatLoc p) p := by rfl

/-- Image of `piLoc p` in `ℚ` equals `(p : ℚ)`. -/
@[simp] theorem algebraMap_piLoc_rat (p : ℕ) [Fact p.Prime] :
    algebraMap (RatLoc p) ℚ (piLoc p) = (p : ℚ) := by
  rw [piLoc_def, ← IsScalarTower.algebraMap_apply ℤ (RatLoc p) ℚ]
  simp

/-- `piLoc p` is nonzero in `RatLoc p`. -/
theorem piLoc_ne_zero (p : ℕ) [Fact p.Prime] : piLoc p ≠ 0 := by
  intro h0
  have hq : (p : ℚ) = 0 := by rw [← algebraMap_piLoc_rat p, h0, map_zero]
  exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero hq

/-- `piLoc p` generates the maximal ideal of `RatLoc p`. -/
theorem span_piLoc_eq_maximalIdeal (p : ℕ) [Fact p.Prime] :
    Ideal.span {piLoc p} = IsLocalRing.maximalIdeal (RatLoc p) := by
  have hmap := @Localization.AtPrime.map_eq_maximalIdeal ℤ _ (Ideal.span {(p : ℤ)}) _
  rw [Ideal.map_span, Set.image_singleton] at hmap
  simpa [piLoc_def] using hmap

/-- `piLoc p` is an irreducible uniformizer in `RatLoc p`. -/
theorem irreducible_piLoc (p : ℕ) [Fact p.Prime] : Irreducible (piLoc p) := by
  have hprime_ideal : (Ideal.span {piLoc p}).IsPrime := by
    rw [span_piLoc_eq_maximalIdeal p]
    exact Ideal.IsMaximal.isPrime inferInstance
  exact ((Ideal.span_singleton_prime (piLoc_ne_zero p)).mp hprime_ideal).irreducible

/-- `piLoc p` maps to `0` in the residue field of `RatLoc p`. -/
@[simp] theorem residue_piLoc (p : ℕ) [Fact p.Prime] :
    IsLocalRing.residue (RatLoc p) (piLoc p) = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, ← span_piLoc_eq_maximalIdeal p]
  exact Ideal.subset_span rfl

/-- Valuation of `(p : ℚ)` with respect to `RatLoc p` is `1`. -/
@[simp] theorem valK_ratLoc_natCast_prime (p : ℕ) [Fact p.Prime] :
    valK (RatLoc p) (p : ℚ) = 1 := by
  rw [← algebraMap_piLoc_rat p, valK_algebraMap_pi (RatLoc p) (irreducible_piLoc p)]

/-- Valuation of `(p : ℚ) ^ n` with respect to `RatLoc p` is `(n : WithTop ℤ)`. -/
@[simp] theorem valK_ratLoc_natCast_prime_pow (p : ℕ) [Fact p.Prime] (n : ℕ) :
    valK (RatLoc p) ((p : ℚ) ^ n) = (n : WithTop ℤ) := by
  rw [valK_pow, valK_ratLoc_natCast_prime, ← WithTop.coe_one, ← WithTop.coe_nsmul,
    nsmul_eq_mul, mul_one, WithTop.coe_natCast]

end RatLocInfra

/-! ### 2. Shared Helpers for Local Quadratic Forms and Case Tables -/

section SharedHelpers

/-- Pointwise evaluation of `quadPGLAct H (mk (diagPi ... w))` over `ℚ`. -/
theorem quadPGLAct_diagPi_apply (p : ℕ) [Fact p.Prime] (w : Fin 4 → ℤ)
    (H : QuadraticForm ℚ (Fin 6 → ℚ)) (z : Fin 6 → ℚ) :
    quadPGLAct H
      (Matrix.ProjGenLinGroup.mk (diagPi (RatLoc p) (piLoc p) (piLoc_ne_zero p) w)) z =
      ((p : ℚ) ^ (w 0 + w 1 + w 2 + w 3))⁻¹ *
        H (fun i ↦ (p : ℚ) ^ (w (pairIdx i).1 + w (pairIdx i).2) * z i) := by
  rw [quadPGLAct_mk, smul_apply, QuadraticMap.comp_apply, Matrix.mulVecLin_apply, smul_eq_mul,
    det_diagPi, wedge2_diagPi, algebraMap_piLoc_rat, Fin.sum_univ_four]
  congr 2
  ext i
  simp [Matrix.mulVec_diagonal, pairWeight_def]

/-- Base change preserves `QuadraticMap.proj a b` for `a ≤ b`. -/
theorem mapQuad_proj_of_le {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {a b : Fin 6} (hab : a ≤ b) :
    mapQuad φ (QuadraticMap.proj (R := R) (n := Fin 6) a b) =
      QuadraticMap.proj (R := S) (n := Fin 6) a b := by
  rw [quad_ext_iff_coeffUpper_eq]
  ext i j
  rw [coeffUpper_mapQuad, coeffUpper_proj_of_le hab, coeffUpper_proj_of_le hab]
  split_ifs <;> simp

/-- Shared exact valuation lemma for concrete quadratic forms over `RatLoc p`. -/
theorem valQuad_eq_helper (p : ℕ) [Fact p.Prime] {H : QuadraticForm ℚ (Fin 6 → ℚ)}
    (m : ℤ) (i₀ j₀ : Fin 6)
    (hge : ∀ i j : Fin 6, (m : WithTop ℤ) ≤ valK (RatLoc p) (coeffUpper H i j))
    (heq : valK (RatLoc p) (coeffUpper H i₀ j₀) = (m : WithTop ℤ)) :
    valQuad (RatLoc p) H = (m : WithTop ℤ) :=
  le_antisymm
    (by rw [valQuad_def, ← heq]; exact Finset.inf_le (Finset.mem_univ (i₀, j₀)))
    ((valQuad_ge_iff (RatLoc p) H _).mpr hge)

/-- Computes `rankQuad Q` from coordinate characterization of `kerQuad Q = spanFin6 s`. -/
theorem rankQuad_of_kerQuad_spanFin6 {k : Type*} [Field k]
    {Q : QuadraticForm k (Fin 6 → k)} (s : Finset (Fin 6))
    (h1 : ∀ z, Q z = 0 → (∀ j : Fin 6, QuadraticMap.polar Q z (Pi.single j 1) = 0) →
      ∀ i : Fin 6, i ∉ s → z i = 0)
    (h2 : ∀ z, (∀ i : Fin 6, i ∉ s → z i = 0) →
      Q z = 0 ∧ ∀ w, QuadraticMap.polar Q z w = 0) :
    rankQuad Q = 6 - s.card := by
  have hker : kerQuad Q = spanFin6 s := by
    ext z
    rw [mem_kerQuad_iff, mem_spanFin6_iff]
    refine ⟨fun ⟨hz, hp⟩ ↦ h1 z hz fun j ↦ ?_, fun hs ↦ ?_⟩
    · rw [← QuadraticMap.polarBilin_apply_apply, hp]; rfl
    · exact ⟨(h2 z hs).1, LinearMap.ext fun w ↦ (h2 z hs).2 w⟩
  rw [rankQuad_def, hker, finrank_spanFin6]

/-- Helper refuting `∀ i j, caseTable c i j ≤ valK ...` via one violating entry `(i₀, j₀)`. -/
theorem not_all_caseTable_le_of_entry {p : ℕ} [Fact p.Prime]
    {H : QuadraticForm (RatLoc p) (Fin 6 → RatLoc p)} (c : Fin 8) (i₀ j₀ : Fin 6)
    (hlt : valK (RatLoc p) (algebraMap (RatLoc p) ℚ (coeffUpper H i₀ j₀)) <
      (caseTable c i₀ j₀ : WithTop ℤ)) :
    ¬ ∀ i j : Fin 6, (caseTable c i j : WithTop ℤ) ≤
      valK (RatLoc p) (algebraMap (RatLoc p) ℚ (coeffUpper H i j)) :=
  fun hall ↦ not_le_of_gt hlt (hall i₀ j₀)

end SharedHelpers

/-! ### 3. Section 5 Four-Iteration Examples Over `ℚ` at Any Prime `p` -/

section FourIterationChains

/-- Initial integral quadratic form `p^5 z_{12}^2 + z_{13} z_{34} + p z_{23}^2 + p z_{14}^2 +
z_{24}^2` over `RatLoc p` (Case 7, residue rank `3`). -/
noncomputable def ex5Init1 (p : ℕ) [Fact p.Prime] : QuadraticForm (RatLoc p) (Fin 6 → RatLoc p) :=
  (piLoc p ^ 5) • QuadraticMap.proj 0 0 + QuadraticMap.proj 1 5 +
    piLoc p • QuadraticMap.proj 2 2 + piLoc p • QuadraticMap.proj 3 3 + QuadraticMap.proj 4 4

/-- Definitional unfolding of `ex5Init1`. -/
theorem ex5Init1_def (p : ℕ) [Fact p.Prime] :
    ex5Init1 p =
      (piLoc p ^ 5) • QuadraticMap.proj 0 0 + QuadraticMap.proj 1 5 +
        piLoc p • QuadraticMap.proj 2 2 + piLoc p • QuadraticMap.proj 3 3 +
        QuadraticMap.proj 4 4 := by rfl

/-- Pointwise evaluation of `ex5Init1`. -/
@[simp] theorem ex5Init1_apply (p : ℕ) [Fact p.Prime] (z : Fin 6 → RatLoc p) :
    ex5Init1 p z =
      piLoc p ^ 5 * z 0 ^ 2 + z 1 * z 5 + piLoc p * z 2 ^ 2 + piLoc p * z 3 ^ 2 + z 4 ^ 2 := by
  rw [ex5Init1_def]
  simp only [add_apply, smul_apply, QuadraticMap.proj_apply, smul_eq_mul]
  ring

/-- Initial integral quadratic form `p^5 z_{12}^2 + z_{13} z_{34} + p z_{23}^2 + z_{14} z_{24}`
over `RatLoc p` (Case 7, residue rank `4`). -/
noncomputable def ex5Init2 (p : ℕ) [Fact p.Prime] : QuadraticForm (RatLoc p) (Fin 6 → RatLoc p) :=
  (piLoc p ^ 5) • QuadraticMap.proj 0 0 + QuadraticMap.proj 1 5 +
    piLoc p • QuadraticMap.proj 2 2 + QuadraticMap.proj 3 4

/-- Definitional unfolding of `ex5Init2`. -/
theorem ex5Init2_def (p : ℕ) [Fact p.Prime] :
    ex5Init2 p =
      (piLoc p ^ 5) • QuadraticMap.proj 0 0 + QuadraticMap.proj 1 5 +
        piLoc p • QuadraticMap.proj 2 2 + QuadraticMap.proj 3 4 := by rfl

/-- Pointwise evaluation of `ex5Init2`. -/
@[simp] theorem ex5Init2_apply (p : ℕ) [Fact p.Prime] (z : Fin 6 → RatLoc p) :
    ex5Init2 p z =
      piLoc p ^ 5 * z 0 ^ 2 + z 1 * z 5 + piLoc p * z 2 ^ 2 + z 3 * z 4 := by
  rw [ex5Init2_def]
  simp only [add_apply, smul_apply, QuadraticMap.proj_apply, smul_eq_mul]
  ring

/-- Initial integral quadratic form `p^6 z_{12}^2 + z_{13} z_{34} + z_{23} z_{24} + z_{14}^2`
over `RatLoc p` (Case 8, residue rank `5`). -/
noncomputable def ex5Init3 (p : ℕ) [Fact p.Prime] : QuadraticForm (RatLoc p) (Fin 6 → RatLoc p) :=
  (piLoc p ^ 6) • QuadraticMap.proj 0 0 + QuadraticMap.proj 1 5 +
    QuadraticMap.proj 2 4 + QuadraticMap.proj 3 3

/-- Definitional unfolding of `ex5Init3`. -/
theorem ex5Init3_def (p : ℕ) [Fact p.Prime] :
    ex5Init3 p =
      (piLoc p ^ 6) • QuadraticMap.proj 0 0 + QuadraticMap.proj 1 5 +
        QuadraticMap.proj 2 4 + QuadraticMap.proj 3 3 := by rfl

/-- Pointwise evaluation of `ex5Init3`. -/
@[simp] theorem ex5Init3_apply (p : ℕ) [Fact p.Prime] (z : Fin 6 → RatLoc p) :
    ex5Init3 p z =
      piLoc p ^ 6 * z 0 ^ 2 + z 1 * z 5 + z 2 * z 4 + z 3 ^ 2 := by
  rw [ex5Init3_def]
  simp only [add_apply, smul_apply, QuadraticMap.proj_apply, smul_eq_mul]
  ring

/-- Weight sequence `(0,0,0,1), (0,0,1,0), (0,1,0,1), (0,0,1,1)` for Chains 1 and 2. -/
def ex5Weights12 : Fin 4 → (Fin 4 → ℤ) :=
  ![ ![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 1], ![0, 0, 1, 1] ]

/-- Definitional equation for `ex5Weights12`. -/
theorem ex5Weights12_def :
    ex5Weights12 = ![ ![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 1], ![0, 0, 1, 1] ] := by rfl

@[simp] theorem ex5Weights12_zero : ex5Weights12 0 = ![0, 0, 0, 1] := by rfl
@[simp] theorem ex5Weights12_one : ex5Weights12 1 = ![0, 0, 1, 0] := by rfl
@[simp] theorem ex5Weights12_two : ex5Weights12 2 = ![0, 1, 0, 1] := by rfl
@[simp] theorem ex5Weights12_three : ex5Weights12 3 = ![0, 0, 1, 1] := by rfl

/-- Weight sequence `(0,0,1,1), (0,0,0,1), (0,1,0,1), (0,0,1,1)` for Chain 3. -/
def ex5Weights3 : Fin 4 → (Fin 4 → ℤ) :=
  ![ ![0, 0, 1, 1], ![0, 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 1] ]

/-- Definitional equation for `ex5Weights3`. -/
theorem ex5Weights3_def :
    ex5Weights3 = ![ ![0, 0, 1, 1], ![0, 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 1] ] := by rfl

@[simp] theorem ex5Weights3_zero : ex5Weights3 0 = ![0, 0, 1, 1] := by rfl
@[simp] theorem ex5Weights3_one : ex5Weights3 1 = ![0, 0, 0, 1] := by rfl
@[simp] theorem ex5Weights3_two : ex5Weights3 2 = ![0, 1, 0, 1] := by rfl
@[simp] theorem ex5Weights3_three : ex5Weights3 3 = ![0, 0, 1, 1] := by rfl

/-- Alternative weight sequence `(0,1,1,1), (1,0,1,1), (0,1,0,1), (0,0,1,1)` starting with
Operation 3 `(0,1,1,1)` on the first iteration. -/
def ex5Weights1Alt : Fin 4 → (Fin 4 → ℤ) :=
  ![ ![0, 1, 1, 1], ![1, 0, 1, 1], ![0, 1, 0, 1], ![0, 0, 1, 1] ]

/-- Definitional equation for `ex5Weights1Alt`. -/
theorem ex5Weights1Alt_def :
    ex5Weights1Alt = ![ ![0, 1, 1, 1], ![1, 0, 1, 1], ![0, 1, 0, 1], ![0, 0, 1, 1] ] := by rfl

@[simp] theorem ex5Weights1Alt_zero : ex5Weights1Alt 0 = ![0, 1, 1, 1] := by rfl
@[simp] theorem ex5Weights1Alt_one : ex5Weights1Alt 1 = ![1, 0, 1, 1] := by rfl
@[simp] theorem ex5Weights1Alt_two : ex5Weights1Alt 2 = ![0, 1, 0, 1] := by rfl
@[simp] theorem ex5Weights1Alt_three : ex5Weights1Alt 3 = ![0, 0, 1, 1] := by rfl

/-- Alternative Step-5 weight sequence `(1,0,1,1), (0,1,1,1), (0,1,0,1), (0,0,1,1)` for Chain 2. -/
def ex5Weights2Alt : Fin 4 → (Fin 4 → ℤ) :=
  ![ ![1, 0, 1, 1], ![0, 1, 1, 1], ![0, 1, 0, 1], ![0, 0, 1, 1] ]

/-- Definitional equation for `ex5Weights2Alt`. -/
theorem ex5Weights2Alt_def :
    ex5Weights2Alt = ![ ![1, 0, 1, 1], ![0, 1, 1, 1], ![0, 1, 0, 1], ![0, 0, 1, 1] ] := by rfl

@[simp] theorem ex5Weights2Alt_zero : ex5Weights2Alt 0 = ![1, 0, 1, 1] := by rfl
@[simp] theorem ex5Weights2Alt_one : ex5Weights2Alt 1 = ![0, 1, 1, 1] := by rfl
@[simp] theorem ex5Weights2Alt_two : ex5Weights2Alt 2 = ![0, 1, 0, 1] := by rfl
@[simp] theorem ex5Weights2Alt_three : ex5Weights2Alt 3 = ![0, 0, 1, 1] := by rfl

/-- First 4-iteration chain from Section 5 (Case 7, residue rank `3`). -/
def ex5Chain1 (p : ℕ) : Fin 5 → QuadraticForm ℚ (Fin 6 → ℚ)
  | 0 => (p : ℚ) ^ 5 • QuadraticMap.proj 0 0 + QuadraticMap.proj 1 5 +
      (p : ℚ) • QuadraticMap.proj 2 2 + (p : ℚ) • QuadraticMap.proj 3 3 + QuadraticMap.proj 4 4
  | 1 => (p : ℚ) ^ 4 • QuadraticMap.proj 0 0 + QuadraticMap.proj 1 5 +
      QuadraticMap.proj 2 2 + (p : ℚ) ^ 2 • QuadraticMap.proj 3 3 + (p : ℚ) • QuadraticMap.proj 4 4
  | 2 => (p : ℚ) ^ 3 • QuadraticMap.proj 0 0 + (p : ℚ) • QuadraticMap.proj 1 5 +
      (p : ℚ) • QuadraticMap.proj 2 2 + (p : ℚ) • QuadraticMap.proj 3 3 + QuadraticMap.proj 4 4
  | 3 => (p : ℚ) ^ 3 • QuadraticMap.proj 0 0 + QuadraticMap.proj 1 5 +
      (p : ℚ) • QuadraticMap.proj 2 2 + (p : ℚ) • QuadraticMap.proj 3 3 +
      (p : ℚ) ^ 2 • QuadraticMap.proj 4 4
  | 4 => (p : ℚ) • QuadraticMap.proj 0 0 + (p : ℚ) • QuadraticMap.proj 1 5 +
      (p : ℚ) • QuadraticMap.proj 2 2 + (p : ℚ) • QuadraticMap.proj 3 3 +
      (p : ℚ) ^ 2 • QuadraticMap.proj 4 4

/-- Definitional unfolding of `ex5Chain1`. -/
theorem ex5Chain1_def (p : ℕ) (s : Fin 5) :
    ex5Chain1 p s = match s with
      | 0 => (p : ℚ) ^ 5 • QuadraticMap.proj 0 0 + QuadraticMap.proj 1 5 +
          (p : ℚ) • QuadraticMap.proj 2 2 + (p : ℚ) • QuadraticMap.proj 3 3 +
          QuadraticMap.proj 4 4
      | 1 => (p : ℚ) ^ 4 • QuadraticMap.proj 0 0 + QuadraticMap.proj 1 5 +
          QuadraticMap.proj 2 2 + (p : ℚ) ^ 2 • QuadraticMap.proj 3 3 +
          (p : ℚ) • QuadraticMap.proj 4 4
      | 2 => (p : ℚ) ^ 3 • QuadraticMap.proj 0 0 + (p : ℚ) • QuadraticMap.proj 1 5 +
          (p : ℚ) • QuadraticMap.proj 2 2 + (p : ℚ) • QuadraticMap.proj 3 3 +
          QuadraticMap.proj 4 4
      | 3 => (p : ℚ) ^ 3 • QuadraticMap.proj 0 0 + QuadraticMap.proj 1 5 +
          (p : ℚ) • QuadraticMap.proj 2 2 + (p : ℚ) • QuadraticMap.proj 3 3 +
          (p : ℚ) ^ 2 • QuadraticMap.proj 4 4
      | 4 => (p : ℚ) • QuadraticMap.proj 0 0 + (p : ℚ) • QuadraticMap.proj 1 5 +
          (p : ℚ) • QuadraticMap.proj 2 2 + (p : ℚ) • QuadraticMap.proj 3 3 +
          (p : ℚ) ^ 2 • QuadraticMap.proj 4 4 := by
  fin_cases s <;> rfl

/-- Pointwise evaluation of `ex5Chain1`. -/
@[simp] theorem ex5Chain1_apply (p : ℕ) (s : Fin 5) (z : Fin 6 → ℚ) :
    ex5Chain1 p s z = match s with
      | 0 => (p : ℚ) ^ 5 * z 0 ^ 2 + z 1 * z 5 + (p : ℚ) * z 2 ^ 2 + (p : ℚ) * z 3 ^ 2 + z 4 ^ 2
      | 1 => (p : ℚ) ^ 4 * z 0 ^ 2 + z 1 * z 5 + z 2 ^ 2 + (p : ℚ) ^ 2 * z 3 ^ 2 +
          (p : ℚ) * z 4 ^ 2
      | 2 => (p : ℚ) ^ 3 * z 0 ^ 2 + (p : ℚ) * z 1 * z 5 + (p : ℚ) * z 2 ^ 2 +
          (p : ℚ) * z 3 ^ 2 + z 4 ^ 2
      | 3 => (p : ℚ) ^ 3 * z 0 ^ 2 + z 1 * z 5 + (p : ℚ) * z 2 ^ 2 + (p : ℚ) * z 3 ^ 2 +
          (p : ℚ) ^ 2 * z 4 ^ 2
      | 4 => (p : ℚ) * (z 0 ^ 2 + z 1 * z 5 + z 2 ^ 2 + z 3 ^ 2 + (p : ℚ) * z 4 ^ 2) := by
  fin_cases s <;>
    · rw [ex5Chain1_def]
      simp only [add_apply, smul_apply, QuadraticMap.proj_apply, smul_eq_mul]
      ring

/-- Second 4-iteration chain from Section 5 (Case 7, residue rank `4`). -/
def ex5Chain2 (p : ℕ) : Fin 5 → QuadraticForm ℚ (Fin 6 → ℚ)
  | 0 => (p : ℚ) ^ 5 • QuadraticMap.proj 0 0 + QuadraticMap.proj 1 5 +
      (p : ℚ) • QuadraticMap.proj 2 2 + QuadraticMap.proj 3 4
  | 1 => (p : ℚ) ^ 4 • QuadraticMap.proj 0 0 + QuadraticMap.proj 1 5 +
      QuadraticMap.proj 2 2 + (p : ℚ) • QuadraticMap.proj 3 4
  | 2 => (p : ℚ) ^ 3 • QuadraticMap.proj 0 0 + (p : ℚ) • QuadraticMap.proj 1 5 +
      (p : ℚ) • QuadraticMap.proj 2 2 + QuadraticMap.proj 3 4
  | 3 => (p : ℚ) ^ 3 • QuadraticMap.proj 0 0 + QuadraticMap.proj 1 5 +
      (p : ℚ) • QuadraticMap.proj 2 2 + (p : ℚ) • QuadraticMap.proj 3 4
  | 4 => (p : ℚ) • QuadraticMap.proj 0 0 + (p : ℚ) • QuadraticMap.proj 1 5 +
      (p : ℚ) • QuadraticMap.proj 2 2 + (p : ℚ) • QuadraticMap.proj 3 4

/-- Definitional unfolding of `ex5Chain2`. -/
theorem ex5Chain2_def (p : ℕ) (s : Fin 5) :
    ex5Chain2 p s = match s with
      | 0 => (p : ℚ) ^ 5 • QuadraticMap.proj 0 0 + QuadraticMap.proj 1 5 +
          (p : ℚ) • QuadraticMap.proj 2 2 + QuadraticMap.proj 3 4
      | 1 => (p : ℚ) ^ 4 • QuadraticMap.proj 0 0 + QuadraticMap.proj 1 5 +
          QuadraticMap.proj 2 2 + (p : ℚ) • QuadraticMap.proj 3 4
      | 2 => (p : ℚ) ^ 3 • QuadraticMap.proj 0 0 + (p : ℚ) • QuadraticMap.proj 1 5 +
          (p : ℚ) • QuadraticMap.proj 2 2 + QuadraticMap.proj 3 4
      | 3 => (p : ℚ) ^ 3 • QuadraticMap.proj 0 0 + QuadraticMap.proj 1 5 +
          (p : ℚ) • QuadraticMap.proj 2 2 + (p : ℚ) • QuadraticMap.proj 3 4
      | 4 => (p : ℚ) • QuadraticMap.proj 0 0 + (p : ℚ) • QuadraticMap.proj 1 5 +
          (p : ℚ) • QuadraticMap.proj 2 2 + (p : ℚ) • QuadraticMap.proj 3 4 := by
  fin_cases s <;> rfl

/-- Pointwise evaluation of `ex5Chain2`. -/
@[simp] theorem ex5Chain2_apply (p : ℕ) (s : Fin 5) (z : Fin 6 → ℚ) :
    ex5Chain2 p s z = match s with
      | 0 => (p : ℚ) ^ 5 * z 0 ^ 2 + z 1 * z 5 + (p : ℚ) * z 2 ^ 2 + z 3 * z 4
      | 1 => (p : ℚ) ^ 4 * z 0 ^ 2 + z 1 * z 5 + z 2 ^ 2 + (p : ℚ) * z 3 * z 4
      | 2 => (p : ℚ) ^ 3 * z 0 ^ 2 + (p : ℚ) * z 1 * z 5 + (p : ℚ) * z 2 ^ 2 + z 3 * z 4
      | 3 => (p : ℚ) ^ 3 * z 0 ^ 2 + z 1 * z 5 + (p : ℚ) * z 2 ^ 2 + (p : ℚ) * z 3 * z 4
      | 4 => (p : ℚ) * (z 0 ^ 2 + z 1 * z 5 + z 2 ^ 2 + z 3 * z 4) := by
  fin_cases s <;>
    · rw [ex5Chain2_def]
      simp only [add_apply, smul_apply, QuadraticMap.proj_apply, smul_eq_mul]
      ring

/-- Third 4-iteration chain from Section 5 (Case 8, residue rank `5`). -/
def ex5Chain3 (p : ℕ) : Fin 5 → QuadraticForm ℚ (Fin 6 → ℚ)
  | 0 => (p : ℚ) ^ 6 • QuadraticMap.proj 0 0 + QuadraticMap.proj 1 5 +
      QuadraticMap.proj 2 4 + QuadraticMap.proj 3 3
  | 1 => (p : ℚ) ^ 4 • QuadraticMap.proj 0 0 + (p : ℚ) • QuadraticMap.proj 1 5 +
      QuadraticMap.proj 2 4 + QuadraticMap.proj 3 3
  | 2 => (p : ℚ) ^ 3 • QuadraticMap.proj 0 0 + (p : ℚ) • QuadraticMap.proj 1 5 +
      QuadraticMap.proj 2 4 + (p : ℚ) • QuadraticMap.proj 3 3
  | 3 => (p : ℚ) ^ 3 • QuadraticMap.proj 0 0 + QuadraticMap.proj 1 5 +
      (p : ℚ) • QuadraticMap.proj 2 4 + (p : ℚ) • QuadraticMap.proj 3 3
  | 4 => (p : ℚ) • QuadraticMap.proj 0 0 + (p : ℚ) • QuadraticMap.proj 1 5 +
      (p : ℚ) • QuadraticMap.proj 2 4 + (p : ℚ) • QuadraticMap.proj 3 3

/-- Definitional unfolding of `ex5Chain3`. -/
theorem ex5Chain3_def (p : ℕ) (s : Fin 5) :
    ex5Chain3 p s = match s with
      | 0 => (p : ℚ) ^ 6 • QuadraticMap.proj 0 0 + QuadraticMap.proj 1 5 +
          QuadraticMap.proj 2 4 + QuadraticMap.proj 3 3
      | 1 => (p : ℚ) ^ 4 • QuadraticMap.proj 0 0 + (p : ℚ) • QuadraticMap.proj 1 5 +
          QuadraticMap.proj 2 4 + QuadraticMap.proj 3 3
      | 2 => (p : ℚ) ^ 3 • QuadraticMap.proj 0 0 + (p : ℚ) • QuadraticMap.proj 1 5 +
          QuadraticMap.proj 2 4 + (p : ℚ) • QuadraticMap.proj 3 3
      | 3 => (p : ℚ) ^ 3 • QuadraticMap.proj 0 0 + QuadraticMap.proj 1 5 +
          (p : ℚ) • QuadraticMap.proj 2 4 + (p : ℚ) • QuadraticMap.proj 3 3
      | 4 => (p : ℚ) • QuadraticMap.proj 0 0 + (p : ℚ) • QuadraticMap.proj 1 5 +
          (p : ℚ) • QuadraticMap.proj 2 4 + (p : ℚ) • QuadraticMap.proj 3 3 := by
  fin_cases s <;> rfl

/-- Pointwise evaluation of `ex5Chain3`. -/
@[simp] theorem ex5Chain3_apply (p : ℕ) (s : Fin 5) (z : Fin 6 → ℚ) :
    ex5Chain3 p s z = match s with
      | 0 => (p : ℚ) ^ 6 * z 0 ^ 2 + z 1 * z 5 + z 2 * z 4 + z 3 ^ 2
      | 1 => (p : ℚ) ^ 4 * z 0 ^ 2 + (p : ℚ) * z 1 * z 5 + z 2 * z 4 + z 3 ^ 2
      | 2 => (p : ℚ) ^ 3 * z 0 ^ 2 + (p : ℚ) * z 1 * z 5 + z 2 * z 4 + (p : ℚ) * z 3 ^ 2
      | 3 => (p : ℚ) ^ 3 * z 0 ^ 2 + z 1 * z 5 + (p : ℚ) * z 2 * z 4 + (p : ℚ) * z 3 ^ 2
      | 4 => (p : ℚ) * (z 0 ^ 2 + z 1 * z 5 + z 2 * z 4 + z 3 ^ 2) := by
  fin_cases s <;>
    · rw [ex5Chain3_def]
      simp only [add_apply, smul_apply, QuadraticMap.proj_apply, smul_eq_mul]
      ring

/-- Alternative 4-iteration chain for Chain 1 using `(0,1,1,1)` on the first iteration. -/
def ex5Chain1Alt (p : ℕ) : Fin 5 → QuadraticForm ℚ (Fin 6 → ℚ)
  | 0 => ex5Chain1 p 0
  | 1 => (p : ℚ) ^ 4 • QuadraticMap.proj 0 0 + QuadraticMap.proj 1 5 +
      (p : ℚ) ^ 2 • QuadraticMap.proj 2 2 + QuadraticMap.proj 3 3 + (p : ℚ) • QuadraticMap.proj 4 4
  | 2 => ex5Chain1 p 2
  | 3 => ex5Chain1 p 3
  | 4 => ex5Chain1 p 4

/-- Definitional unfolding of `ex5Chain1Alt`. -/
theorem ex5Chain1Alt_def (p : ℕ) (s : Fin 5) :
    ex5Chain1Alt p s = match s with
      | 0 => ex5Chain1 p 0
      | 1 => (p : ℚ) ^ 4 • QuadraticMap.proj 0 0 + QuadraticMap.proj 1 5 +
          (p : ℚ) ^ 2 • QuadraticMap.proj 2 2 + QuadraticMap.proj 3 3 +
          (p : ℚ) • QuadraticMap.proj 4 4
      | 2 => ex5Chain1 p 2
      | 3 => ex5Chain1 p 3
      | 4 => ex5Chain1 p 4 := by
  fin_cases s <;> rfl

/-- Pointwise evaluation of `ex5Chain1Alt`. -/
@[simp] theorem ex5Chain1Alt_apply (p : ℕ) (s : Fin 5) (z : Fin 6 → ℚ) :
    ex5Chain1Alt p s z = match s with
      | 0 => ex5Chain1 p 0 z
      | 1 => (p : ℚ) ^ 4 * z 0 ^ 2 + z 1 * z 5 + (p : ℚ) ^ 2 * z 2 ^ 2 + z 3 ^ 2 +
          (p : ℚ) * z 4 ^ 2
      | 2 => ex5Chain1 p 2 z
      | 3 => ex5Chain1 p 3 z
      | 4 => ex5Chain1 p 4 z := by
  fin_cases s
  · rfl
  · rw [ex5Chain1Alt_def]
    simp only [add_apply, smul_apply, QuadraticMap.proj_apply, smul_eq_mul]
    ring
  · rfl
  · rfl
  · rfl

/-- Alternative Step-5 weight sequence chain for Chain 2 using `(1,0,1,1)` first. -/
def ex5Chain2Alt (p : ℕ) : Fin 5 → QuadraticForm ℚ (Fin 6 → ℚ)
  | 0 => ex5Chain2 p 0
  | 1 => (p : ℚ) ^ 4 • QuadraticMap.proj 0 0 + (p : ℚ) • QuadraticMap.proj 1 5 +
      QuadraticMap.proj 2 2 + QuadraticMap.proj 3 4
  | 2 => ex5Chain2 p 2
  | 3 => ex5Chain2 p 3
  | 4 => ex5Chain2 p 4

/-- Definitional unfolding of `ex5Chain2Alt`. -/
theorem ex5Chain2Alt_def (p : ℕ) (s : Fin 5) :
    ex5Chain2Alt p s = match s with
      | 0 => ex5Chain2 p 0
      | 1 => (p : ℚ) ^ 4 • QuadraticMap.proj 0 0 + (p : ℚ) • QuadraticMap.proj 1 5 +
          QuadraticMap.proj 2 2 + QuadraticMap.proj 3 4
      | 2 => ex5Chain2 p 2
      | 3 => ex5Chain2 p 3
      | 4 => ex5Chain2 p 4 := by
  fin_cases s <;> rfl

/-- Pointwise evaluation of `ex5Chain2Alt`. -/
@[simp] theorem ex5Chain2Alt_apply (p : ℕ) (s : Fin 5) (z : Fin 6 → ℚ) :
    ex5Chain2Alt p s z = match s with
      | 0 => ex5Chain2 p 0 z
      | 1 => (p : ℚ) ^ 4 * z 0 ^ 2 + (p : ℚ) * z 1 * z 5 + z 2 ^ 2 + z 3 * z 4
      | 2 => ex5Chain2 p 2 z
      | 3 => ex5Chain2 p 3 z
      | 4 => ex5Chain2 p 4 z := by
  fin_cases s
  · rfl
  · rw [ex5Chain2Alt_def]
    simp only [add_apply, smul_apply, QuadraticMap.proj_apply, smul_eq_mul]
    ring
  · rfl
  · rfl
  · rfl

/-- Base change of `ex5Init1 p` to `ℚ` equals `ex5Chain1 p 0`. -/
@[simp] theorem mapQuad_ex5Init1 (p : ℕ) [Fact p.Prime] :
    mapQuad (algebraMap (RatLoc p) ℚ) (ex5Init1 p) = ex5Chain1 p 0 := by
  rw [ex5Init1_def, ex5Chain1_def]
  simp [mapQuad_proj_of_le]

/-- Base change of `ex5Init2 p` to `ℚ` equals `ex5Chain2 p 0`. -/
@[simp] theorem mapQuad_ex5Init2 (p : ℕ) [Fact p.Prime] :
    mapQuad (algebraMap (RatLoc p) ℚ) (ex5Init2 p) = ex5Chain2 p 0 := by
  rw [ex5Init2_def, ex5Chain2_def]
  simp [mapQuad_proj_of_le]

/-- Base change of `ex5Init3 p` to `ℚ` equals `ex5Chain3 p 0`. -/
@[simp] theorem mapQuad_ex5Init3 (p : ℕ) [Fact p.Prime] :
    mapQuad (algebraMap (RatLoc p) ℚ) (ex5Init3 p) = ex5Chain3 p 0 := by
  rw [ex5Init3_def, ex5Chain3_def]
  simp [mapQuad_proj_of_le]

/-- Arrow transitions along all `4` steps of `ex5Chain1`. -/
theorem ex5Chain1_step (p : ℕ) [Fact p.Prime] (s : Fin 4) :
    quadPGLAct (ex5Chain1 p s.castSucc)
      (Matrix.ProjGenLinGroup.mk (diagPi (RatLoc p) (piLoc p) (piLoc_ne_zero p)
        (ex5Weights12 s))) = ex5Chain1 p s.succ := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  fin_cases s <;>
    · ext z
      rw [quadPGLAct_diagPi_apply]
      simp [ex5Weights12_def]
      field_simp [hp]

/-- Arrow transitions along all `4` steps of `ex5Chain2`. -/
theorem ex5Chain2_step (p : ℕ) [Fact p.Prime] (s : Fin 4) :
    quadPGLAct (ex5Chain2 p s.castSucc)
      (Matrix.ProjGenLinGroup.mk (diagPi (RatLoc p) (piLoc p) (piLoc_ne_zero p)
        (ex5Weights12 s))) = ex5Chain2 p s.succ := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  fin_cases s <;>
    · ext z
      rw [quadPGLAct_diagPi_apply]
      simp [ex5Weights12_def]
      field_simp [hp]

/-- Arrow transitions along all `4` steps of `ex5Chain3`. -/
theorem ex5Chain3_step (p : ℕ) [Fact p.Prime] (s : Fin 4) :
    quadPGLAct (ex5Chain3 p s.castSucc)
      (Matrix.ProjGenLinGroup.mk (diagPi (RatLoc p) (piLoc p) (piLoc_ne_zero p)
        (ex5Weights3 s))) = ex5Chain3 p s.succ := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  fin_cases s <;>
    · ext z
      rw [quadPGLAct_diagPi_apply]
      simp [ex5Weights3_def]
      field_simp [hp]

/-- Arrow transitions along all `4` steps of `ex5Chain1Alt`. -/
theorem ex5Chain1Alt_step (p : ℕ) [Fact p.Prime] (s : Fin 4) :
    quadPGLAct (ex5Chain1Alt p s.castSucc)
      (Matrix.ProjGenLinGroup.mk (diagPi (RatLoc p) (piLoc p) (piLoc_ne_zero p)
        (ex5Weights1Alt s))) = ex5Chain1Alt p s.succ := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  fin_cases s <;>
    · ext z
      rw [quadPGLAct_diagPi_apply]
      simp [ex5Weights1Alt_def]
      field_simp [hp]

/-- Arrow transitions along all `4` steps of `ex5Chain2Alt`. -/
theorem ex5Chain2Alt_step (p : ℕ) [Fact p.Prime] (s : Fin 4) :
    quadPGLAct (ex5Chain2Alt p s.castSucc)
      (Matrix.ProjGenLinGroup.mk (diagPi (RatLoc p) (piLoc p) (piLoc_ne_zero p)
        (ex5Weights2Alt s))) = ex5Chain2Alt p s.succ := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  fin_cases s <;>
    · ext z
      rw [quadPGLAct_diagPi_apply]
      simp [ex5Weights2Alt_def]
      field_simp [hp]

private lemma coeffUpper_chain1 (a00 a15 a22 a33 a44 : ℚ) (i j : Fin 6) :
    coeffUpper (a00 • QuadraticMap.proj 0 0 + a15 • QuadraticMap.proj 1 5 +
      a22 • QuadraticMap.proj 2 2 + a33 • QuadraticMap.proj 3 3 +
      a44 • QuadraticMap.proj 4 4 : QuadraticForm ℚ (Fin 6 → ℚ)) i j =
      if i = 0 ∧ j = 0 then a00
      else if (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1) then a15
      else if i = 2 ∧ j = 2 then a22
      else if i = 3 ∧ j = 3 then a33
      else if i = 4 ∧ j = 4 then a44
      else 0 := by
  simp only [coeffUpper_add, coeffUpper_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    coeffUpper_proj_of_le (by decide : (0 : Fin 6) ≤ 0),
    coeffUpper_proj_of_le (by decide : (1 : Fin 6) ≤ 5),
    coeffUpper_proj_of_le (by decide : (2 : Fin 6) ≤ 2),
    coeffUpper_proj_of_le (by decide : (3 : Fin 6) ≤ 3),
    coeffUpper_proj_of_le (by decide : (4 : Fin 6) ≤ 4)]
  fin_cases i <;> fin_cases j <;> simp

private lemma coeffUpper_chain2 (a00 a15 a22 a34 : ℚ) (i j : Fin 6) :
    coeffUpper (a00 • QuadraticMap.proj 0 0 + a15 • QuadraticMap.proj 1 5 +
      a22 • QuadraticMap.proj 2 2 + a34 • QuadraticMap.proj 3 4 :
      QuadraticForm ℚ (Fin 6 → ℚ)) i j =
      if i = 0 ∧ j = 0 then a00
      else if (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1) then a15
      else if i = 2 ∧ j = 2 then a22
      else if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then a34
      else 0 := by
  simp only [coeffUpper_add, coeffUpper_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    coeffUpper_proj_of_le (by decide : (0 : Fin 6) ≤ 0),
    coeffUpper_proj_of_le (by decide : (1 : Fin 6) ≤ 5),
    coeffUpper_proj_of_le (by decide : (2 : Fin 6) ≤ 2),
    coeffUpper_proj_of_le (by decide : (3 : Fin 6) ≤ 4)]
  fin_cases i <;> fin_cases j <;> simp

private lemma coeffUpper_chain3 (a00 a15 a24 a33 : ℚ) (i j : Fin 6) :
    coeffUpper (a00 • QuadraticMap.proj 0 0 + a15 • QuadraticMap.proj 1 5 +
      a24 • QuadraticMap.proj 2 4 + a33 • QuadraticMap.proj 3 3 :
      QuadraticForm ℚ (Fin 6 → ℚ)) i j =
      if i = 0 ∧ j = 0 then a00
      else if (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1) then a15
      else if (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) then a24
      else if i = 3 ∧ j = 3 then a33
      else 0 := by
  simp only [coeffUpper_add, coeffUpper_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    coeffUpper_proj_of_le (by decide : (0 : Fin 6) ≤ 0),
    coeffUpper_proj_of_le (by decide : (1 : Fin 6) ≤ 5),
    coeffUpper_proj_of_le (by decide : (2 : Fin 6) ≤ 4),
    coeffUpper_proj_of_le (by decide : (3 : Fin 6) ≤ 3)]
  fin_cases i <;> fin_cases j <;> simp

/-- `valQuad` equals `0` at iterations `0, 1, 2, 3` of `ex5Chain1` and `1` at iteration `4`. -/
theorem ex5Chain1_valQuad (p : ℕ) [Fact p.Prime] :
    (∀ s : Fin 4, valQuad (RatLoc p) (ex5Chain1 p s.castSucc) = 0) ∧
      valQuad (RatLoc p) (ex5Chain1 p 4) = 1 := by
  have hc := coeffUpper_chain1
  refine ⟨fun s ↦ ?_, ?_⟩
  · fin_cases s
    · exact valQuad_eq_helper p 0 1 5
        (fun i j ↦ by
          change _ ≤ valK (RatLoc p) (coeffUpper (ex5Chain1 p 0) i j)
          rw [ex5Chain1_def, ← one_smul ℚ (QuadraticMap.proj 1 5),
            ← one_smul ℚ (QuadraticMap.proj 4 4), hc]
          fin_cases i <;> fin_cases j <;> simp)
        (by
          change valK (RatLoc p) (coeffUpper (ex5Chain1 p 0) 1 5) = _
          rw [ex5Chain1_def, ← one_smul ℚ (QuadraticMap.proj 1 5),
            ← one_smul ℚ (QuadraticMap.proj 4 4), hc]; simp)
    · exact valQuad_eq_helper p 0 1 5
        (fun i j ↦ by
          change _ ≤ valK (RatLoc p) (coeffUpper (ex5Chain1 p 1) i j)
          rw [ex5Chain1_def, ← one_smul ℚ (QuadraticMap.proj 1 5),
            ← one_smul ℚ (QuadraticMap.proj 2 2), hc]
          fin_cases i <;> fin_cases j <;> simp)
        (by
          change valK (RatLoc p) (coeffUpper (ex5Chain1 p 1) 1 5) = _
          rw [ex5Chain1_def, ← one_smul ℚ (QuadraticMap.proj 1 5),
            ← one_smul ℚ (QuadraticMap.proj 2 2), hc]; simp)
    · exact valQuad_eq_helper p 0 4 4
        (fun i j ↦ by
          change _ ≤ valK (RatLoc p) (coeffUpper (ex5Chain1 p 2) i j)
          rw [ex5Chain1_def, ← one_smul ℚ (QuadraticMap.proj 4 4), hc]
          fin_cases i <;> fin_cases j <;> simp)
        (by
          change valK (RatLoc p) (coeffUpper (ex5Chain1 p 2) 4 4) = _
          rw [ex5Chain1_def, ← one_smul ℚ (QuadraticMap.proj 4 4), hc]; simp)
    · exact valQuad_eq_helper p 0 1 5
        (fun i j ↦ by
          change _ ≤ valK (RatLoc p) (coeffUpper (ex5Chain1 p 3) i j)
          rw [ex5Chain1_def, ← one_smul ℚ (QuadraticMap.proj 1 5), hc]
          fin_cases i <;> fin_cases j <;> simp)
        (by
          change valK (RatLoc p) (coeffUpper (ex5Chain1 p 3) 1 5) = _
          rw [ex5Chain1_def, ← one_smul ℚ (QuadraticMap.proj 1 5), hc]; simp)
  · exact valQuad_eq_helper p 1 0 0
      (fun i j ↦ by rw [ex5Chain1_def, hc]; fin_cases i <;> fin_cases j <;> simp)
      (by rw [ex5Chain1_def, hc]; simp)

/-- `valQuad` equals `0` at iterations `0, 1, 2, 3` of `ex5Chain2` and `1` at iteration `4`. -/
theorem ex5Chain2_valQuad (p : ℕ) [Fact p.Prime] :
    (∀ s : Fin 4, valQuad (RatLoc p) (ex5Chain2 p s.castSucc) = 0) ∧
      valQuad (RatLoc p) (ex5Chain2 p 4) = 1 := by
  refine ⟨fun s ↦ ?_, ?_⟩
  · fin_cases s
    · exact valQuad_eq_helper p 0 1 5
        (fun i j ↦ by
          change _ ≤ valK (RatLoc p) (coeffUpper (ex5Chain2 p 0) i j)
          rw [ex5Chain2_def, ← one_smul ℚ (QuadraticMap.proj 1 5),
            ← one_smul ℚ (QuadraticMap.proj 3 4), coeffUpper_chain2]
          fin_cases i <;> fin_cases j <;> simp)
        (by
          change valK (RatLoc p) (coeffUpper (ex5Chain2 p 0) 1 5) = _
          rw [ex5Chain2_def, ← one_smul ℚ (QuadraticMap.proj 1 5),
            ← one_smul ℚ (QuadraticMap.proj 3 4), coeffUpper_chain2]; simp)
    · exact valQuad_eq_helper p 0 1 5
        (fun i j ↦ by
          change _ ≤ valK (RatLoc p) (coeffUpper (ex5Chain2 p 1) i j)
          rw [ex5Chain2_def, ← one_smul ℚ (QuadraticMap.proj 1 5),
            ← one_smul ℚ (QuadraticMap.proj 2 2), coeffUpper_chain2]
          fin_cases i <;> fin_cases j <;> simp)
        (by
          change valK (RatLoc p) (coeffUpper (ex5Chain2 p 1) 1 5) = _
          rw [ex5Chain2_def, ← one_smul ℚ (QuadraticMap.proj 1 5),
            ← one_smul ℚ (QuadraticMap.proj 2 2), coeffUpper_chain2]; simp)
    · exact valQuad_eq_helper p 0 3 4
        (fun i j ↦ by
          change _ ≤ valK (RatLoc p) (coeffUpper (ex5Chain2 p 2) i j)
          rw [ex5Chain2_def, ← one_smul ℚ (QuadraticMap.proj 3 4), coeffUpper_chain2]
          fin_cases i <;> fin_cases j <;> simp)
        (by
          change valK (RatLoc p) (coeffUpper (ex5Chain2 p 2) 3 4) = _
          rw [ex5Chain2_def, ← one_smul ℚ (QuadraticMap.proj 3 4), coeffUpper_chain2]; simp)
    · exact valQuad_eq_helper p 0 1 5
        (fun i j ↦ by
          change _ ≤ valK (RatLoc p) (coeffUpper (ex5Chain2 p 3) i j)
          rw [ex5Chain2_def, ← one_smul ℚ (QuadraticMap.proj 1 5), coeffUpper_chain2]
          fin_cases i <;> fin_cases j <;> simp)
        (by
          change valK (RatLoc p) (coeffUpper (ex5Chain2 p 3) 1 5) = _
          rw [ex5Chain2_def, ← one_smul ℚ (QuadraticMap.proj 1 5), coeffUpper_chain2]; simp)
  · exact valQuad_eq_helper p 1 0 0
      (fun i j ↦ by rw [ex5Chain2_def, coeffUpper_chain2]; fin_cases i <;> fin_cases j <;> simp)
      (by rw [ex5Chain2_def, coeffUpper_chain2]; simp)

/-- `valQuad` equals `0` at iterations `0, 1, 2, 3` of `ex5Chain3` and `1` at iteration `4`. -/
theorem ex5Chain3_valQuad (p : ℕ) [Fact p.Prime] :
    (∀ s : Fin 4, valQuad (RatLoc p) (ex5Chain3 p s.castSucc) = 0) ∧
      valQuad (RatLoc p) (ex5Chain3 p 4) = 1 := by
  refine ⟨fun s ↦ ?_, ?_⟩
  · fin_cases s
    · exact valQuad_eq_helper p 0 1 5
        (fun i j ↦ by
          change _ ≤ valK (RatLoc p) (coeffUpper (ex5Chain3 p 0) i j)
          rw [ex5Chain3_def, ← one_smul ℚ (QuadraticMap.proj 1 5),
            ← one_smul ℚ (QuadraticMap.proj 2 4), ← one_smul ℚ (QuadraticMap.proj 3 3),
            coeffUpper_chain3]
          fin_cases i <;> fin_cases j <;> simp)
        (by
          change valK (RatLoc p) (coeffUpper (ex5Chain3 p 0) 1 5) = _
          rw [ex5Chain3_def, ← one_smul ℚ (QuadraticMap.proj 1 5),
            ← one_smul ℚ (QuadraticMap.proj 2 4), ← one_smul ℚ (QuadraticMap.proj 3 3),
            coeffUpper_chain3]; simp)
    · exact valQuad_eq_helper p 0 2 4
        (fun i j ↦ by
          change _ ≤ valK (RatLoc p) (coeffUpper (ex5Chain3 p 1) i j)
          rw [ex5Chain3_def, ← one_smul ℚ (QuadraticMap.proj 2 4),
            ← one_smul ℚ (QuadraticMap.proj 3 3), coeffUpper_chain3]
          fin_cases i <;> fin_cases j <;> simp)
        (by
          change valK (RatLoc p) (coeffUpper (ex5Chain3 p 1) 2 4) = _
          rw [ex5Chain3_def, ← one_smul ℚ (QuadraticMap.proj 2 4),
            ← one_smul ℚ (QuadraticMap.proj 3 3), coeffUpper_chain3]; simp)
    · exact valQuad_eq_helper p 0 2 4
        (fun i j ↦ by
          change _ ≤ valK (RatLoc p) (coeffUpper (ex5Chain3 p 2) i j)
          rw [ex5Chain3_def, ← one_smul ℚ (QuadraticMap.proj 2 4), coeffUpper_chain3]
          fin_cases i <;> fin_cases j <;> simp)
        (by
          change valK (RatLoc p) (coeffUpper (ex5Chain3 p 2) 2 4) = _
          rw [ex5Chain3_def, ← one_smul ℚ (QuadraticMap.proj 2 4), coeffUpper_chain3]; simp)
    · exact valQuad_eq_helper p 0 1 5
        (fun i j ↦ by
          change _ ≤ valK (RatLoc p) (coeffUpper (ex5Chain3 p 3) i j)
          rw [ex5Chain3_def, ← one_smul ℚ (QuadraticMap.proj 1 5), coeffUpper_chain3]
          fin_cases i <;> fin_cases j <;> simp)
        (by
          change valK (RatLoc p) (coeffUpper (ex5Chain3 p 3) 1 5) = _
          rw [ex5Chain3_def, ← one_smul ℚ (QuadraticMap.proj 1 5), coeffUpper_chain3]; simp)
  · exact valQuad_eq_helper p 1 0 0
      (fun i j ↦ by rw [ex5Chain3_def, coeffUpper_chain3]; fin_cases i <;> fin_cases j <;> simp)
      (by rw [ex5Chain3_def, coeffUpper_chain3]; simp)

/-- `valQuad` equals `0` at iterations `0, 1, 2, 3` of `ex5Chain1Alt` and `1` at iteration `4`. -/
theorem ex5Chain1Alt_valQuad (p : ℕ) [Fact p.Prime] :
    (∀ s : Fin 4, valQuad (RatLoc p) (ex5Chain1Alt p s.castSucc) = 0) ∧
      valQuad (RatLoc p) (ex5Chain1Alt p 4) = 1 := by
  refine ⟨fun s ↦ ?_, (ex5Chain1_valQuad p).2⟩
  fin_cases s
  · exact (ex5Chain1_valQuad p).1 0
  · exact valQuad_eq_helper p 0 1 5
      (fun i j ↦ by
        change _ ≤ valK (RatLoc p) (coeffUpper (ex5Chain1Alt p 1) i j)
        rw [ex5Chain1Alt_def, ← one_smul ℚ (QuadraticMap.proj 1 5),
          ← one_smul ℚ (QuadraticMap.proj 3 3), coeffUpper_chain1]
        fin_cases i <;> fin_cases j <;> simp)
      (by
        change valK (RatLoc p) (coeffUpper (ex5Chain1Alt p 1) 1 5) = _
        rw [ex5Chain1Alt_def, ← one_smul ℚ (QuadraticMap.proj 1 5),
          ← one_smul ℚ (QuadraticMap.proj 3 3), coeffUpper_chain1]; simp)
  · exact (ex5Chain1_valQuad p).1 2
  · exact (ex5Chain1_valQuad p).1 3

/-- `valQuad` equals `0` at iterations `0, 1, 2, 3` of `ex5Chain2Alt` and `1` at iteration `4`. -/
theorem ex5Chain2Alt_valQuad (p : ℕ) [Fact p.Prime] :
    (∀ s : Fin 4, valQuad (RatLoc p) (ex5Chain2Alt p s.castSucc) = 0) ∧
      valQuad (RatLoc p) (ex5Chain2Alt p 4) = 1 := by
  refine ⟨fun s ↦ ?_, (ex5Chain2_valQuad p).2⟩
  fin_cases s
  · exact (ex5Chain2_valQuad p).1 0
  · exact valQuad_eq_helper p 0 2 2
      (fun i j ↦ by
        change _ ≤ valK (RatLoc p) (coeffUpper (ex5Chain2Alt p 1) i j)
        rw [ex5Chain2Alt_def, ← one_smul ℚ (QuadraticMap.proj 2 2),
          ← one_smul ℚ (QuadraticMap.proj 3 4), coeffUpper_chain2]
        fin_cases i <;> fin_cases j <;> simp)
      (by
        change valK (RatLoc p) (coeffUpper (ex5Chain2Alt p 1) 2 2) = _
        rw [ex5Chain2Alt_def, ← one_smul ℚ (QuadraticMap.proj 2 2),
          ← one_smul ℚ (QuadraticMap.proj 3 4), coeffUpper_chain2]; simp)
  · exact (ex5Chain2_valQuad p).1 2
  · exact (ex5Chain2_valQuad p).1 3

/-- `ex5Init1 p` satisfies Case 7 (`caseTable 6`, admissible for `caseWeights8 6`), fails all
earlier `caseTable c` (`c < 6`), and has residue rank `3`. -/
theorem ex5Init1_case7_and_rank3 (p : ℕ) [Fact p.Prime] :
    (∀ i j : Fin 6, (caseTable 6 i j : WithTop ℤ) ≤
      valK (RatLoc p) (algebraMap (RatLoc p) ℚ (coeffUpper (ex5Init1 p) i j))) ∧
    IsAdmissible (RatLoc p) ℚ (piLoc p) (piLoc_ne_zero p) (caseWeights8 6) (ex5Init1 p) ∧
    (∀ c : Fin 8, c < 6 → ¬ ∀ i j : Fin 6, (caseTable c i j : WithTop ℤ) ≤
      valK (RatLoc p) (algebraMap (RatLoc p) ℚ (coeffUpper (ex5Init1 p) i j))) ∧
    rankQuad (mapQuad (IsLocalRing.residue (RatLoc p)) (ex5Init1 p)) = 3 := by
  have hcoeffQ (i j : Fin 6) :
      algebraMap (RatLoc p) ℚ (coeffUpper (ex5Init1 p) i j) =
        coeffUpper (ex5Chain1 p 0) i j := by
    rw [← coeffUpper_mapQuad, mapQuad_ex5Init1]
  have hc0 := coeffUpper_chain1 ((p : ℚ) ^ 5) 1 (p : ℚ) (p : ℚ) 1
  have h0_eq : ex5Chain1 p 0 =
      (p : ℚ) ^ 5 • QuadraticMap.proj 0 0 + (1 : ℚ) • QuadraticMap.proj 1 5 +
        (p : ℚ) • QuadraticMap.proj 2 2 + (p : ℚ) • QuadraticMap.proj 3 3 +
        (1 : ℚ) • QuadraticMap.proj 4 4 := by
    simp [ex5Chain1_def]
  have htab : ∀ i j : Fin 6, (caseTable 6 i j : WithTop ℤ) ≤
      valK (RatLoc p) (algebraMap (RatLoc p) ℚ (coeffUpper (ex5Init1 p) i j)) := by
    intro i j; rw [hcoeffQ, h0_eq, hc0]; fin_cases i <;> fin_cases j <;> simp [caseTable]
  have hadm : IsAdmissible (RatLoc p) ℚ (piLoc p) (piLoc_ne_zero p) (caseWeights8 6)
      (ex5Init1 p) := (isAdmissible_def _ _ _ _ _ _).mpr ⟨1, by
    simpa [weightBound_caseWeights8] using
      (valQuad_diagPi_pos_iff_weightBound (RatLoc p) ℚ (irreducible_piLoc p)
        (ex5Init1 p) (caseWeights8 6)).mpr fun i j ↦ by
        simpa [weightBound_caseWeights8] using htab i j⟩
  have hnot : ∀ c : Fin 8, c < 6 → ¬ ∀ i j : Fin 6, (caseTable c i j : WithTop ℤ) ≤
      valK (RatLoc p) (algebraMap (RatLoc p) ℚ (coeffUpper (ex5Init1 p) i j)) := by
    intro c hc
    have hent (i₀ j₀ : Fin 6)
        (hlt : valK (RatLoc p) (coeffUpper (ex5Chain1 p 0) i₀ j₀) <
          (caseTable c i₀ j₀ : WithTop ℤ)) :=
      not_all_caseTable_le_of_entry c i₀ j₀ (by rwa [hcoeffQ])
    fin_cases c
    · exact hent 4 4 (by rw [h0_eq, hc0]; simp [caseTable])
    · exact hent 1 5 (by rw [h0_eq, hc0]; simp [caseTable])
    · exact hent 4 4 (by rw [h0_eq, hc0]; simp [caseTable])
    · exact hent 1 5 (by rw [h0_eq, hc0]; simp [caseTable])
    · exact hent 2 2 (by rw [h0_eq, hc0]; simp [caseTable])
    · exact hent 1 5 (by rw [h0_eq, hc0]; simp [caseTable])
    · simp at hc
    · simp at hc
  refine ⟨htab, hadm, hnot, ?_⟩
  let Qbar := mapQuad (IsLocalRing.residue (RatLoc p)) (ex5Init1 p)
  have hQ (z) : Qbar z = z 1 * z 5 + z 4 ^ 2 := by
    dsimp [Qbar]; rw [ex5Init1_def]; simp [mapQuad_proj_of_le]; ring
  have hpol (z w) : QuadraticMap.polar Qbar z w =
      z 1 * w 5 + z 5 * w 1 + 2 * z 4 * w 4 := by
    simp only [QuadraticMap.polar, hQ, Pi.add_apply]; ring
  change rankQuad Qbar = 3
  rw [rankQuad_of_kerQuad_spanFin6 ({0, 2, 3} : Finset (Fin 6))]
  · decide
  · intro z hz hp i hi
    have h1 := hp 1; have h5 := hp 5; rw [hpol] at h1 h5
    simp only [Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
      add_zero, zero_add] at h1 h5
    have hz4 : z 4 = 0 :=
      sq_eq_zero_iff.mp (by rw [hQ, h5, h1, mul_zero, zero_add] at hz; exact hz)
    fin_cases i <;> simp_all
  · intro z hs
    have hz1 := hs 1 (by decide); have hz4 := hs 4 (by decide); have hz5 := hs 5 (by decide)
    exact ⟨by simp [hQ, hz1, hz4, hz5], fun w ↦ by simp [hpol, hz1, hz4, hz5]⟩

/-- `ex5Init2 p` satisfies Case 7 (`caseTable 6`, admissible for `caseWeights8 6`), fails all
earlier `caseTable c` (`c < 6`), and has residue rank `4`. -/
theorem ex5Init2_case7_and_rank4 (p : ℕ) [Fact p.Prime] :
    (∀ i j : Fin 6, (caseTable 6 i j : WithTop ℤ) ≤
      valK (RatLoc p) (algebraMap (RatLoc p) ℚ (coeffUpper (ex5Init2 p) i j))) ∧
    IsAdmissible (RatLoc p) ℚ (piLoc p) (piLoc_ne_zero p) (caseWeights8 6) (ex5Init2 p) ∧
    (∀ c : Fin 8, c < 6 → ¬ ∀ i j : Fin 6, (caseTable c i j : WithTop ℤ) ≤
      valK (RatLoc p) (algebraMap (RatLoc p) ℚ (coeffUpper (ex5Init2 p) i j))) ∧
    rankQuad (mapQuad (IsLocalRing.residue (RatLoc p)) (ex5Init2 p)) = 4 := by
  have hcoeffQ (i j : Fin 6) :
      algebraMap (RatLoc p) ℚ (coeffUpper (ex5Init2 p) i j) =
        coeffUpper (ex5Chain2 p 0) i j := by
    rw [← coeffUpper_mapQuad, mapQuad_ex5Init2]
  have hc0 := coeffUpper_chain2 ((p : ℚ) ^ 5) 1 (p : ℚ) 1
  have h0_eq : ex5Chain2 p 0 =
      (p : ℚ) ^ 5 • QuadraticMap.proj 0 0 + (1 : ℚ) • QuadraticMap.proj 1 5 +
        (p : ℚ) • QuadraticMap.proj 2 2 + (1 : ℚ) • QuadraticMap.proj 3 4 := by
    simp [ex5Chain2_def]
  have htab : ∀ i j : Fin 6, (caseTable 6 i j : WithTop ℤ) ≤
      valK (RatLoc p) (algebraMap (RatLoc p) ℚ (coeffUpper (ex5Init2 p) i j)) := by
    intro i j; rw [hcoeffQ, h0_eq, hc0]; fin_cases i <;> fin_cases j <;> simp [caseTable]
  have hadm : IsAdmissible (RatLoc p) ℚ (piLoc p) (piLoc_ne_zero p) (caseWeights8 6)
      (ex5Init2 p) := (isAdmissible_def _ _ _ _ _ _).mpr ⟨1, by
    simpa [weightBound_caseWeights8] using
      (valQuad_diagPi_pos_iff_weightBound (RatLoc p) ℚ (irreducible_piLoc p)
        (ex5Init2 p) (caseWeights8 6)).mpr fun i j ↦ by
        simpa [weightBound_caseWeights8] using htab i j⟩
  have hnot : ∀ c : Fin 8, c < 6 → ¬ ∀ i j : Fin 6, (caseTable c i j : WithTop ℤ) ≤
      valK (RatLoc p) (algebraMap (RatLoc p) ℚ (coeffUpper (ex5Init2 p) i j)) := by
    intro c hc
    have hent (i₀ j₀ : Fin 6)
        (hlt : valK (RatLoc p) (coeffUpper (ex5Chain2 p 0) i₀ j₀) <
          (caseTable c i₀ j₀ : WithTop ℤ)) :=
      not_all_caseTable_le_of_entry c i₀ j₀ (by rwa [hcoeffQ])
    fin_cases c
    · exact hent 3 4 (by rw [h0_eq, hc0]; simp [caseTable])
    · exact hent 1 5 (by rw [h0_eq, hc0]; simp [caseTable])
    · exact hent 3 4 (by rw [h0_eq, hc0]; simp [caseTable])
    · exact hent 1 5 (by rw [h0_eq, hc0]; simp [caseTable])
    · exact hent 2 2 (by rw [h0_eq, hc0]; simp [caseTable])
    · exact hent 1 5 (by rw [h0_eq, hc0]; simp [caseTable])
    · simp at hc
    · simp at hc
  refine ⟨htab, hadm, hnot, ?_⟩
  let Qbar := mapQuad (IsLocalRing.residue (RatLoc p)) (ex5Init2 p)
  have hQ (z) : Qbar z = z 1 * z 5 + z 3 * z 4 := by
    dsimp [Qbar]; rw [ex5Init2_def]; simp [mapQuad_proj_of_le]
  have hpol (z w) : QuadraticMap.polar Qbar z w =
      z 1 * w 5 + z 5 * w 1 + z 3 * w 4 + z 4 * w 3 := by
    simp only [QuadraticMap.polar, hQ, Pi.add_apply]; ring
  change rankQuad Qbar = 4
  rw [rankQuad_of_kerQuad_spanFin6 ({0, 2} : Finset (Fin 6))]
  · decide
  · intro z _ hp i hi
    have h1 := hp 1; have h3 := hp 3; have h4 := hp 4; have h5 := hp 5
    rw [hpol] at h1 h3 h4 h5
    simp only [Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
      add_zero, zero_add] at h1 h3 h4 h5
    fin_cases i <;> simp_all
  · intro z hs
    have hz1 := hs 1 (by decide); have hz3 := hs 3 (by decide)
    have hz4 := hs 4 (by decide); have hz5 := hs 5 (by decide)
    exact ⟨by simp [hQ, hz1, hz3, hz4, hz5], fun w ↦ by simp [hpol, hz1, hz3, hz4, hz5]⟩

/-- `ex5Init3 p` satisfies Case 8 (`caseTable 7`, admissible for `caseWeights8 7`), fails all
earlier `caseTable c` (`c < 7`), and has residue rank `5`. -/
theorem ex5Init3_case8_and_rank5 (p : ℕ) [Fact p.Prime] :
    (∀ i j : Fin 6, (caseTable 7 i j : WithTop ℤ) ≤
      valK (RatLoc p) (algebraMap (RatLoc p) ℚ (coeffUpper (ex5Init3 p) i j))) ∧
    IsAdmissible (RatLoc p) ℚ (piLoc p) (piLoc_ne_zero p) (caseWeights8 7) (ex5Init3 p) ∧
    (∀ c : Fin 8, c < 7 → ¬ ∀ i j : Fin 6, (caseTable c i j : WithTop ℤ) ≤
      valK (RatLoc p) (algebraMap (RatLoc p) ℚ (coeffUpper (ex5Init3 p) i j))) ∧
    rankQuad (mapQuad (IsLocalRing.residue (RatLoc p)) (ex5Init3 p)) = 5 := by
  have hcoeffQ (i j : Fin 6) :
      algebraMap (RatLoc p) ℚ (coeffUpper (ex5Init3 p) i j) =
        coeffUpper (ex5Chain3 p 0) i j := by
    rw [← coeffUpper_mapQuad, mapQuad_ex5Init3]
  have hc0 := coeffUpper_chain3 ((p : ℚ) ^ 6) 1 1 1
  have h0_eq : ex5Chain3 p 0 =
      (p : ℚ) ^ 6 • QuadraticMap.proj 0 0 + (1 : ℚ) • QuadraticMap.proj 1 5 +
        (1 : ℚ) • QuadraticMap.proj 2 4 + (1 : ℚ) • QuadraticMap.proj 3 3 := by
    simp [ex5Chain3_def]
  have htab : ∀ i j : Fin 6, (caseTable 7 i j : WithTop ℤ) ≤
      valK (RatLoc p) (algebraMap (RatLoc p) ℚ (coeffUpper (ex5Init3 p) i j)) := by
    intro i j; rw [hcoeffQ, h0_eq, hc0]; fin_cases i <;> fin_cases j <;> simp [caseTable]
  have hadm : IsAdmissible (RatLoc p) ℚ (piLoc p) (piLoc_ne_zero p) (caseWeights8 7)
      (ex5Init3 p) := (isAdmissible_def _ _ _ _ _ _).mpr ⟨1, by
    simpa [weightBound_caseWeights8] using
      (valQuad_diagPi_pos_iff_weightBound (RatLoc p) ℚ (irreducible_piLoc p)
        (ex5Init3 p) (caseWeights8 7)).mpr fun i j ↦ by
        simpa [weightBound_caseWeights8] using htab i j⟩
  have hnot : ∀ c : Fin 8, c < 7 → ¬ ∀ i j : Fin 6, (caseTable c i j : WithTop ℤ) ≤
      valK (RatLoc p) (algebraMap (RatLoc p) ℚ (coeffUpper (ex5Init3 p) i j)) := by
    intro c hc
    have hent (i₀ j₀ : Fin 6)
        (hlt : valK (RatLoc p) (coeffUpper (ex5Chain3 p 0) i₀ j₀) <
          (caseTable c i₀ j₀ : WithTop ℤ)) :=
      not_all_caseTable_le_of_entry c i₀ j₀ (by rwa [hcoeffQ])
    fin_cases c
    · exact hent 3 3 (by rw [h0_eq, hc0]; simp [caseTable])
    · exact hent 1 5 (by rw [h0_eq, hc0]; simp [caseTable])
    · exact hent 3 3 (by rw [h0_eq, hc0]; simp [caseTable])
    · exact hent 3 3 (by rw [h0_eq, hc0]; simp [caseTable])
    · exact hent 2 4 (by rw [h0_eq, hc0]; simp [caseTable])
    · exact hent 1 5 (by rw [h0_eq, hc0]; simp [caseTable])
    · exact hent 3 3 (by rw [h0_eq, hc0]; simp [caseTable])
    · simp at hc
  refine ⟨htab, hadm, hnot, ?_⟩
  let Qbar := mapQuad (IsLocalRing.residue (RatLoc p)) (ex5Init3 p)
  have hQ (z) : Qbar z = z 1 * z 5 + z 2 * z 4 + z 3 ^ 2 := by
    dsimp [Qbar]; rw [ex5Init3_def]; simp [mapQuad_proj_of_le]; ring
  have hpol (z w) : QuadraticMap.polar Qbar z w =
      z 1 * w 5 + z 5 * w 1 + z 2 * w 4 + z 4 * w 2 + 2 * z 3 * w 3 := by
    simp only [QuadraticMap.polar, hQ, Pi.add_apply]; ring
  change rankQuad Qbar = 5
  rw [rankQuad_of_kerQuad_spanFin6 ({0} : Finset (Fin 6))]
  · decide
  · intro z hz hp i hi
    have h1 := hp 1; have h2 := hp 2; have h4 := hp 4; have h5 := hp 5
    rw [hpol] at h1 h2 h4 h5
    simp only [Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
      add_zero, zero_add] at h1 h2 h4 h5
    have hz3 : z 3 = 0 :=
      sq_eq_zero_iff.mp (by simpa [hQ, h5, h4] using hz)
    fin_cases i <;> simp_all
  · intro z hs
    have hz1 := hs 1 (by decide); have hz2 := hs 2 (by decide); have hz3 := hs 3 (by decide)
    have hz4 := hs 4 (by decide); have hz5 := hs 5 (by decide)
    exact ⟨by simp [hQ, hz1, hz2, hz3, hz4, hz5], fun w ↦ by simp [hpol, hz1, hz2, hz3, hz4, hz5]⟩

end FourIterationChains

end Papers.arxiv_2309_06220
