/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuya Inoue, Yusuke Nakamura, "Ehrhart
   theory on periodic graphs II: Stratified Ehrhart ring theory", arXiv:2310.19569,
   https://arxiv.org/abs/2310.19569, DOI: https://doi.org/10.5802/alco.445. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.QuasiPolynomial
public import Mathlib.Analysis.Complex.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Quantitative Quasi-Polynomial Thresholds, Integer-Domain Bridges, and BFS Truncation

Develops quantitative quasi-polynomial threshold predicates (`IsQuasiPolynomialFrom`), bridges to
integer-domain complex quasi-polynomials (`IsIntQuasiPolynomialOfPeriod`,
`IsOfIntQuasiPolynomialType`, `IsIntQuasiPolynomialFrom`, `intExtend`), quantitative cyclotomic
denominator threshold theorems (`exists_quasiPolynomial_of_one_sub_X_pow_mul_mk_eq_coe`,
`exists_quasiPolynomial_of_one_sub_X_mul_one_sub_X_pow_mul_mk_eq_coe`), and the breadth-first
search truncation formula (`eq_sum_monomial_coeff_of_one_sub_X_pow_mul_mk_eq_coe`).

## Main declarations

- `IsQuasiPolynomialFrom`, `IsIntQuasiPolynomialOfPeriod`, `IsOfIntQuasiPolynomialType`,
  `IsIntQuasiPolynomialFrom`, `intExtend`
- `exists_quasiPolynomial_of_one_sub_X_pow_mul_mk_eq_coe`,
  `isQuasiPolynomialFrom_of_one_sub_X_pow_mul_mk_eq_coe`,
  `exists_quasiPolynomial_of_one_sub_X_mul_one_sub_X_pow_mul_mk_eq_coe`,
  `isQuasiPolynomialFrom_of_one_sub_X_mul_one_sub_X_pow_mul_mk_eq_coe`
- `eq_sum_monomial_coeff_of_one_sub_X_pow_mul_mk_eq_coe`

## Source correspondence

- `bound_v12.tex` Introduction (lines 156–168): cyclotomic-denominator generating series and
  breadth-first search truncation formula.
- `bound_v12.tex` Section 3.3 `\label{defi:qp}`(1)–(2) (lines 590–614).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_19569

open scoped BigOperators
open Finset Polynomial

/-! ### Quantitative Quasi-Polynomial Thresholds and Integer-Domain Complex Bridges -/

/-- A sequence `g : ℕ → R` is a *quasi-polynomial of period `T` from threshold `m`* if `0 < T` and
there exist constituent polynomials `P : Fin T → R[X]` agreeing with `g` on all `d ≥ m`. -/
def IsQuasiPolynomialFrom (R : Type*) [Semiring R] (T m : ℕ) (g : ℕ → R) : Prop :=
  ∃ hT : 0 < T, ∃ P : Fin T → R[X], ∀ d : ℕ, m ≤ d → g d = (P ⟨d % T, Nat.mod_lt d hT⟩).eval (d : R)
theorem isQuasiPolynomialFrom_def (R : Type*) [Semiring R] (T m : ℕ) (g : ℕ → R) :
    IsQuasiPolynomialFrom R T m g ↔ ∃ hT : 0 < T, ∃ P : Fin T → R[X],
      ∀ d : ℕ, m ≤ d → g d = (P ⟨d % T, Nat.mod_lt d hT⟩).eval (d : R) := Iff.rfl
theorem intModToNat_lt {N : ℕ} (hN : 0 < N) (n : ℤ) : (n % (N : ℤ)).toNat < N :=
  (Int.toNat_lt (Int.emod_nonneg n (Nat.cast_ne_zero.mpr hN.ne'))).mpr
    (Int.emod_lt_of_pos n (Nat.cast_pos.mpr hN))
/-- An integer-indexed `f : ℤ → ℂ` is a *quasi-polynomial of quasi-period `N`* (`0 < N`). -/
def IsIntQuasiPolynomialOfPeriod (N : ℕ) (f : ℤ → ℂ) : Prop :=
  ∃ hN : 0 < N, ∃ Q : Fin N → ℂ[X],
    ∀ n : ℤ, f n = (Q ⟨(n % (N : ℤ)).toNat, intModToNat_lt hN n⟩).eval (n : ℂ)
theorem isIntQuasiPolynomialOfPeriod_def (N : ℕ) (f : ℤ → ℂ) :
    IsIntQuasiPolynomialOfPeriod N f ↔ ∃ hN : 0 < N, ∃ Q : Fin N → ℂ[X],
      ∀ n : ℤ, f n = (Q ⟨(n % (N : ℤ)).toNat, intModToNat_lt hN n⟩).eval (n : ℂ) := Iff.rfl
/-- A function `g : ℤ → ℂ` is *of quasi-polynomial type* if it agrees on `n > M` with one. -/
def IsOfIntQuasiPolynomialType (g : ℤ → ℂ) : Prop :=
  ∃ (M N : ℕ) (f : ℤ → ℂ), IsIntQuasiPolynomialOfPeriod N f ∧ ∀ n : ℤ, (M : ℤ) < n → g n = f n
theorem isOfIntQuasiPolynomialType_def (g : ℤ → ℂ) :
    IsOfIntQuasiPolynomialType g ↔ ∃ (M N : ℕ) (f : ℤ → ℂ),
      IsIntQuasiPolynomialOfPeriod N f ∧ ∀ n : ℤ, (M : ℤ) < n → g n = f n := Iff.rfl
/-- A function `g : ℤ → ℂ` is a *quasi-polynomial of quasi-period `N` on `n ≥ m`*. -/
def IsIntQuasiPolynomialFrom (N : ℕ) (m : ℤ) (g : ℤ → ℂ) : Prop :=
  ∃ f : ℤ → ℂ, IsIntQuasiPolynomialOfPeriod N f ∧ ∀ n : ℤ, m ≤ n → g n = f n
theorem isIntQuasiPolynomialFrom_def (N : ℕ) (m : ℤ) (g : ℤ → ℂ) : IsIntQuasiPolynomialFrom N m g ↔
      ∃ f : ℤ → ℂ, IsIntQuasiPolynomialOfPeriod N f ∧ ∀ n : ℤ, m ≤ n → g n = f n := Iff.rfl
/-- Zero-extension `ℤ → ℂ` of `g : ℕ → ℂ` (`n ↦ g n.toNat` for `0 ≤ n`, `0` for `n < 0`). -/
def intExtend (g : ℕ → ℂ) : ℤ → ℂ := fun n ↦ if 0 ≤ n then g n.toNat else 0
theorem intExtend_def (g : ℕ → ℂ) (n : ℤ) : intExtend g n = if 0 ≤ n then g n.toNat else 0 := rfl
@[simp] theorem intExtend_natCast (g : ℕ → ℂ) (d : ℕ) : intExtend g (d : ℤ) = g d := by
  simp [intExtend]
section QuasiPolynomialSemiring
variable (R : Type*) [Semiring R] (T : ℕ) (g : ℕ → R)
/-- `EventuallyIsQuasiPolynomialOfPeriod R T g` holds iff `IsQuasiPolynomialFrom R T m g` holds. -/
theorem eventuallyIsQuasiPolynomialOfPeriod_iff_exists_isQuasiPolynomialFrom :
    EventuallyIsQuasiPolynomialOfPeriod R T g ↔ ∃ m : ℕ, IsQuasiPolynomialFrom R T m g :=
  ⟨fun h ↦ let ⟨hT, m, P, hP⟩ := (eventuallyIsQuasiPolynomialOfPeriod_def R).mp h; ⟨m, hT, P, hP⟩,
   fun ⟨_, hT, P, hP⟩ ↦ (eventuallyIsQuasiPolynomialOfPeriod_def R).mpr ⟨hT, _, P, hP⟩⟩
@[simp] theorem isQuasiPolynomialFrom_zero_iff :
    IsQuasiPolynomialFrom R T 0 g ↔ IsQuasiPolynomialOfPeriod R T g := by
  rw [isQuasiPolynomialFrom_def, isQuasiPolynomialOfPeriod_def]; simp
end QuasiPolynomialSemiring
section QuasiPolynomialDotAPI
variable {R : Type*} [Semiring R] {T m m₁ m₂ : ℕ} {g : ℕ → R}
theorem IsQuasiPolynomialFrom.pos (hg : IsQuasiPolynomialFrom R T m g) : 0 < T := hg.1
/-- `IsQuasiPolynomialFrom R T m g` implies `EventuallyIsQuasiPolynomialOfPeriod R T g`. -/
theorem IsQuasiPolynomialFrom.eventuallyIsQuasiPolynomialOfPeriod
    (hg : IsQuasiPolynomialFrom R T m g) : EventuallyIsQuasiPolynomialOfPeriod R T g :=
  let ⟨hT, P, hP⟩ := hg; (eventuallyIsQuasiPolynomialOfPeriod_def R).mpr ⟨hT, m, P, hP⟩
theorem IsQuasiPolynomialFrom.mono (hm : m₁ ≤ m₂) (hg : IsQuasiPolynomialFrom R T m₁ g) :
    IsQuasiPolynomialFrom R T m₂ g := let ⟨hT, P, hP⟩ := hg; ⟨hT, P, fun d hd ↦ hP d (hm.trans hd)⟩
theorem IsQuasiPolynomialFrom.map {S : Type*} [Semiring S] (φ : R →+* S)
    (hg : IsQuasiPolynomialFrom R T m g) : IsQuasiPolynomialFrom S T m (fun d ↦ φ (g d)) := by
  obtain ⟨hT, P, hP⟩ := hg; refine ⟨hT, fun r ↦ (P r).map φ, fun d hd ↦ ?_⟩
  dsimp only; rw [hP d hd, eval_map, ← map_natCast φ d]
  have h := Polynomial.hom_eval₂ (P ⟨d % T, Nat.mod_lt d hT⟩) (RingHom.id R) φ (d : R)
  rwa [RingHom.comp_id] at h
end QuasiPolynomialDotAPI
section QuasiPolynomialBridges
private lemma int_emod_toNat_natCast (N d : ℕ) : (((d : ℤ) % (N : ℤ)).toNat) = d % N := by
  rw [← Int.natCast_emod, Int.toNat_natCast]
/-- Explicit polynomial characterization of `IsIntQuasiPolynomialFrom`. -/
theorem isIntQuasiPolynomialFrom_iff_exists_poly (N : ℕ) (m : ℤ) (g : ℤ → ℂ) :
    IsIntQuasiPolynomialFrom N m g ↔ ∃ hN : 0 < N, ∃ Q : Fin N → ℂ[X], ∀ n : ℤ, m ≤ n →
      g n = (Q ⟨(n % (N : ℤ)).toNat, intModToNat_lt hN n⟩).eval (n : ℂ) :=
  ⟨fun ⟨_, ⟨hN, Q, hQ⟩, hgf⟩ ↦ ⟨hN, Q, fun n hn ↦ (hgf n hn).trans (hQ n)⟩,
   fun ⟨hN, Q, hQ⟩ ↦ ⟨fun n ↦ (Q ⟨(n % (N : ℤ)).toNat, intModToNat_lt hN n⟩).eval (n : ℂ),
     ⟨hN, Q, fun _ ↦ rfl⟩, hQ⟩⟩
/-- Any `IsIntQuasiPolynomialFrom N m g` implies `IsOfIntQuasiPolynomialType g`. -/
theorem IsIntQuasiPolynomialFrom.isOfIntQuasiPolynomialType {N : ℕ} {m : ℤ} {g : ℤ → ℂ}
    (hg : IsIntQuasiPolynomialFrom N m g) : IsOfIntQuasiPolynomialType g :=
  let ⟨f, hf, hgf⟩ := hg; ⟨m.toNat, N, f, hf, fun n hn ↦ hgf n ((Int.self_le_toNat m).trans hn.le)⟩
/-- Restricting `IsIntQuasiPolynomialFrom N (m : ℤ) g` to `ℕ` yields `IsQuasiPolynomialFrom ℂ`. -/
theorem IsIntQuasiPolynomialFrom.toNat {N m : ℕ} {g : ℤ → ℂ}
    (hg : IsIntQuasiPolynomialFrom N (m : ℤ) g) :
    IsQuasiPolynomialFrom ℂ N m (fun d : ℕ ↦ g (d : ℤ)) := by
  obtain ⟨hN, Q, hQ⟩ := (isIntQuasiPolynomialFrom_iff_exists_poly N (m : ℤ) g).mp hg
  refine ⟨hN, Q, fun d hd ↦ ?_⟩; dsimp only; rw [hQ (d : ℤ) (Int.ofNat_le.mpr hd), Int.cast_natCast]
  exact congrArg (fun r ↦ (Q r).eval (d : ℂ)) (Fin.ext (int_emod_toNat_natCast N d))
/-- Restricting `IsOfIntQuasiPolynomialType g` to `ℕ` gives `EventuallyIsQuasiPolynomial ℂ`. -/
theorem IsOfIntQuasiPolynomialType.eventuallyIsQuasiPolynomial {g : ℤ → ℂ}
    (hg : IsOfIntQuasiPolynomialType g) : EventuallyIsQuasiPolynomial ℂ (fun d : ℕ ↦ g (d : ℤ)) :=
  let ⟨M, N, f, hf, hgf⟩ := hg
  have h : IsIntQuasiPolynomialFrom N ((M + 1 : ℕ) : ℤ) g :=
    ⟨f, hf, fun n hn ↦ hgf n (by push_cast at hn; omega)⟩
  ⟨N, h.toNat.eventuallyIsQuasiPolynomialOfPeriod⟩
private lemma exists_rat_retraction_of_complex : ∃ φ : ℂ →ₗ[ℚ] ℚ, ∀ q : ℚ, φ (q : ℂ) = q := by
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective)
  exact ⟨φ, fun q ↦ congrArg (fun f : ℚ →ₗ[ℚ] ℚ ↦ f q) hφ⟩
private lemma eval_sum_eq {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (x : R) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih => rw [sum_insert has, eval_add, ih, sum_insert has]
private lemma project_complex_poly_rat (φ : ℂ →ₗ[ℚ] ℚ) (p : ℂ[X]) :
    ∃ pQ : ℚ[X], ∀ d : ℕ, pQ.eval (d : ℚ) = φ (p.eval (d : ℂ)) := by
  refine ⟨∑ j ∈ range (p.natDegree + 1), C (φ (p.coeff j)) * X ^ j, fun d ↦ ?_⟩
  rw [eval_sum_eq, p.eval_eq_sum_range, map_sum]; refine sum_congr rfl fun j _ ↦ ?_
  rw [eval_mul, eval_C, eval_pow, eval_X,
    show (d : ℂ) ^ j = (((d : ℚ) ^ j : ℚ) : ℂ) by push_cast; rfl,
    mul_comm (p.coeff j), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
/-- A rational sequence `g : ℕ → ℚ` satisfies `IsQuasiPolynomialFrom` over `ℂ` iff over `ℚ`. -/
theorem isQuasiPolynomialFrom_complex_iff (T m : ℕ) (g : ℕ → ℚ) :
    IsQuasiPolynomialFrom ℂ T m (fun d ↦ (g d : ℂ)) ↔ IsQuasiPolynomialFrom ℚ T m g := by
  refine ⟨fun ⟨hT, Q, hQ⟩ ↦ ?_, fun hg ↦ by simpa using hg.map (algebraMap ℚ ℂ)⟩
  obtain ⟨φ, hφ⟩ := exists_rat_retraction_of_complex
  choose P hP using fun r : Fin T ↦ project_complex_poly_rat φ (Q r)
  exact ⟨hT, P, fun d hd ↦ by rw [hP ⟨d % T, Nat.mod_lt d hT⟩ d, ← hQ d hd, hφ (g d)]⟩
/-- `g : ℕ → ℚ` satisfies `EventuallyIsQuasiPolynomialOfPeriod` over `ℂ` iff over `ℚ`. -/
theorem eventuallyIsQuasiPolynomialOfPeriod_complex_iff (T : ℕ) (g : ℕ → ℚ) :
    EventuallyIsQuasiPolynomialOfPeriod ℂ T (fun d ↦ (g d : ℂ)) ↔
      EventuallyIsQuasiPolynomialOfPeriod ℚ T g := by
  rw [eventuallyIsQuasiPolynomialOfPeriod_iff_exists_isQuasiPolynomialFrom,
    eventuallyIsQuasiPolynomialOfPeriod_iff_exists_isQuasiPolynomialFrom]
  exact exists_congr fun m ↦ isQuasiPolynomialFrom_complex_iff T m g
/-- A rational sequence `g : ℕ → ℚ` is eventually quasi-polynomial over `ℂ` iff over `ℚ`. -/
theorem eventuallyIsQuasiPolynomial_complex_iff (g : ℕ → ℚ) :
    EventuallyIsQuasiPolynomial ℂ (fun d ↦ (g d : ℂ)) ↔ EventuallyIsQuasiPolynomial ℚ g :=
  (eventuallyIsQuasiPolynomial_def ℂ).trans <|
    (exists_congr fun T ↦ eventuallyIsQuasiPolynomialOfPeriod_complex_iff T g).trans
      (eventuallyIsQuasiPolynomial_def ℚ).symm
/-- `intExtend` of `g : ℕ → ℚ` satisfies `IsIntQuasiPolynomialFrom` iff `IsQuasiPolynomialFrom`. -/
theorem isIntQuasiPolynomialFrom_intExtend_iff (T m : ℕ) (g : ℕ → ℚ) :
    IsIntQuasiPolynomialFrom T (m : ℤ) (intExtend fun d ↦ (g d : ℂ)) ↔
      IsQuasiPolynomialFrom ℚ T m g := by
  rw [← isQuasiPolynomialFrom_complex_iff T m g]
  refine ⟨fun hg ↦ by simpa [intExtend_natCast] using hg.toNat, fun ⟨hT, Q, hQ⟩ ↦ ?_⟩
  rw [isIntQuasiPolynomialFrom_iff_exists_poly]; refine ⟨hT, Q, fun n hn ↦ ?_⟩
  have hn0 : 0 ≤ n := le_trans (Int.natCast_nonneg m) hn
  have hnat : n = (n.toNat : ℤ) := (Int.toNat_of_nonneg hn0).symm
  have hval : (g n.toNat : ℂ) = (Q ⟨n.toNat % T, Nat.mod_lt _ hT⟩).eval (n.toNat : ℂ) :=
    hQ n.toNat (Int.ofNat_le.mp (hnat ▸ hn))
  rw [intExtend_def]; split_ifs; rw [hval]; conv_rhs => rw [hnat, Int.cast_natCast]
  exact congrArg (fun r ↦ (Q r).eval (n.toNat : ℂ)) (Fin.ext <| by
    dsimp only; exact (int_emod_toNat_natCast T n.toNat).symm)
/-- `intExtend` of `g : ℕ → ℚ` has integer quasi-polynomial type iff eventually quasi-polynomial. -/
theorem isOfIntQuasiPolynomialType_intExtend_iff (g : ℕ → ℚ) :
    IsOfIntQuasiPolynomialType (intExtend fun d ↦ (g d : ℂ)) ↔
      EventuallyIsQuasiPolynomial ℚ g := by
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · rw [← eventuallyIsQuasiPolynomial_complex_iff]
    simpa [intExtend_natCast] using hg.eventuallyIsQuasiPolynomial
  · obtain ⟨T, hT⟩ := (eventuallyIsQuasiPolynomial_def ℚ).mp hg
    obtain ⟨m, hm⟩ :=
      (eventuallyIsQuasiPolynomialOfPeriod_iff_exists_isQuasiPolynomialFrom ℚ T g).mp hT
    exact ((isIntQuasiPolynomialFrom_intExtend_iff T m g).mpr hm).isOfIntQuasiPolynomialType
end QuasiPolynomialBridges

/-! ### Cyclotomic-Denominator Quasi-Polynomial Thresholds and BFS Truncation Formula -/

section CyclotomicThreshold
private lemma exists_poly_antideriv_deg {K : Type*} [Field K] [CharZero K] :
    ∀ d : ℕ, ∀ S : K[X], S.degree < (d : WithBot ℕ) →
      ∃ R : K[X], R.degree < ((d + 1 : ℕ) : WithBot ℕ) ∧ R.comp (Polynomial.X + 1) - R = S := by
  intro d; induction d with
  | zero =>
    intro S hS; refine ⟨0, WithBot.bot_lt_coe _, ?_⟩
    have hS0 : S = 0 := by
      by_contra hne; rw [degree_eq_natDegree hne] at hS
      exact Nat.not_lt_zero _ (WithBot.coe_lt_coe.mp hS)
    simp [hS0]
  | succ d ih =>
    intro S hS; by_cases hlt : S.degree < (d : WithBot ℕ)
    · obtain ⟨R, hRdeg, hR⟩ := ih S hlt
      exact ⟨R, hRdeg.trans (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)), hR⟩
    · have hne : S ≠ 0 := fun h0 ↦ hlt (by simp [h0])
      have hdeg : S.natDegree = d := by
        rw [degree_eq_natDegree hne] at hS hlt
        exact le_antisymm (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hS))
          (not_lt.mp fun h ↦ hlt (WithBot.coe_lt_coe.mpr h))
      set c := S.coeff d
      have hpoch : (descPochhammer K (d + 1)).comp (Polynomial.X + 1) - descPochhammer K (d + 1) =
          Polynomial.C ((d + 1 : ℕ) : K) * descPochhammer K d := by
        conv_lhs => arg 1; rw [descPochhammer_succ_left, mul_comp, X_comp, comp_assoc, sub_comp,
          X_comp, one_comp, add_sub_cancel_right, comp_X]
        rw [descPochhammer_succ_right, C_eq_natCast]; push_cast; ring
      let P₀ : K[X] := Polynomial.C (c / ((d + 1 : ℕ) : K)) * descPochhammer K (d + 1)
      have hP₀ : P₀.comp (Polynomial.X + 1) - P₀ = Polynomial.C c * descPochhammer K d := by
        rw [mul_comp, C_comp, ← mul_sub, hpoch, ← mul_assoc, ← C_mul,
          div_mul_cancel₀ c (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d))]
      have hmon : (descPochhammer K d).Monic := monic_descPochhammer K d
      have hc0 : c ≠ 0 := by change S.coeff d ≠ 0; rw [← hdeg]; exact leadingCoeff_ne_zero.mpr hne
      have hsub_deg : (S - Polynomial.C c * descPochhammer K d).degree < (d : WithBot ℕ) := by
        have hlt' := degree_sub_lt_left (q := Polynomial.C c * descPochhammer K d)
          (by rw [degree_eq_natDegree hne, hdeg, degree_C_mul hc0,
            degree_eq_natDegree hmon.ne_zero, descPochhammer_natDegree]) hne
          (by rw [leadingCoeff_mul, leadingCoeff_C, hmon.leadingCoeff, mul_one, leadingCoeff, hdeg])
        rwa [degree_eq_natDegree hne, hdeg] at hlt'
      obtain ⟨R', hR'deg, hR'⟩ := ih (S - Polynomial.C c * descPochhammer K d) hsub_deg
      have hP₀_deg : P₀.degree < ((d + 1 + 1 : ℕ) : WithBot ℕ) :=
        degree_le_natDegree.trans_lt <| WithBot.coe_lt_coe.mpr <| Nat.lt_succ_of_le <|
          (natDegree_C_mul_le _ _).trans_eq (descPochhammer_natDegree K (d + 1))
      exact ⟨P₀ + R', (degree_add_le P₀ R').trans_lt
        (max_lt hP₀_deg (hR'deg.trans (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self (d + 1))))),
        by rw [add_comp, add_sub_add_comm, hP₀, hR']; ring⟩
private lemma degree_comp_le_one_lt {R : Type*} [CommRing R] {p q : R[X]} {d : ℕ}
    (hp : p.degree < (d : WithBot ℕ)) (hq : q.natDegree ≤ 1) :
    (p.comp q).degree < (d : WithBot ℕ) := by
  by_cases hp0 : p = 0
  · simp [hp0]
  · have hle : (p.comp q).natDegree ≤ p.natDegree :=
      natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hq).trans_eq (Nat.mul_one _))
    rw [degree_eq_natDegree hp0] at hp
    exact degree_le_natDegree.trans_lt (lt_of_le_of_lt (WithBot.coe_le_coe.mpr hle) hp)
private lemma sum_range_eval_eq_antideriv {K : Type*} [Field K] {S R : K[X]}
    (hR : R.comp (Polynomial.X + 1) - R = S) (q : ℕ) :
    ∑ j ∈ range (q + 1), S.eval (j : K) = R.eval ((q + 1 : ℕ) : K) - R.eval 0 := by
  induction q with
  | zero => simpa [eval_sub, eval_comp, eval_add, eval_X, eval_one] using
      (congrArg (Polynomial.eval (0 : K)) hR).symm
  | succ q ih =>
    have hq1 := congrArg (Polynomial.eval ((q + 1 : ℕ) : K)) hR
    simp only [eval_sub, eval_comp, eval_add, eval_X, eval_one] at hq1
    have hcast : ((q + 1 : ℕ) : K) + 1 = ((q + 1 + 1 : ℕ) : K) := by push_cast; ring
    rw [hcast] at hq1; rw [sum_range_succ, ih, ← hq1]; ring
private lemma telescoping_step_sum (a : ℕ → ℤ) {N r : ℕ} (hr : r < N) (q : ℕ) :
    (∑ j ∈ range (q + 1), (a (r + j * N) - if N ≤ r + j * N then a (r + j * N - N) else 0)) =
      a (r + q * N) := by
  induction q with
  | zero => simp [Nat.not_le_of_lt hr]
  | succ q ih =>
    have hle : N ≤ r + (q + 1) * N := by rw [Nat.succ_mul]; omega
    have hsub : r + (q + 1) * N - N = r + q * N := by rw [Nat.succ_mul]; omega
    rw [sum_range_succ, ih]; split_ifs; rw [hsub]; ring
/-- **Quantitative cyclotomic-denominator quasi-polynomial threshold theorem**: if an integer
sequence `a : ℕ → ℤ` satisfies `(1 - X ^ N) ^ m * PowerSeries.mk a = (Q : PowerSeries ℤ)` with `0 <
N` and `Q.coeff k = 0` for all `k` with `β + m * N < k`, then there exist constituent polynomials
`P : Fin N → ℚ[X]` of degree `< m` such that `(a d : ℚ) = (P (d % N)).eval (d : ℚ)` for every `d :
ℕ` satisfying `β < d`. -/
theorem exists_quasiPolynomial_of_one_sub_X_pow_mul_mk_eq_coe {a : ℕ → ℤ} {N m : ℕ} (hN : 0 < N)
    {Q : ℤ[X]} (hEq : (1 - (PowerSeries.X : PowerSeries ℤ) ^ N) ^ m * PowerSeries.mk a =
      (Q : PowerSeries ℤ))
    {β : ℝ} (hQ : ∀ k : ℕ, β + (m * N : ℝ) < (k : ℝ) → Q.coeff k = 0) :
    ∃ P : Fin N → ℚ[X], (∀ r : Fin N, (P r).degree < (m : WithBot ℕ)) ∧
      ∀ d : ℕ, β < (d : ℝ) → (a d : ℚ) = (P ⟨d % N, Nat.mod_lt d hN⟩).eval (d : ℚ) := by
  induction m generalizing a β with
  | zero =>
    refine ⟨fun _ ↦ 0, fun _ ↦ WithBot.bot_lt_coe 0, fun d hd ↦ ?_⟩
    have hcoeff := congrArg (PowerSeries.coeff d) hEq
    simp only [pow_zero, one_mul, PowerSeries.coeff_mk, Polynomial.coeff_coe] at hcoeff
    rw [hcoeff, hQ d (by simpa using hd), Int.cast_zero, eval_zero]
  | succ m ih =>
    let b : ℕ → ℤ := fun k ↦ a k - if N ≤ k then a (k - N) else 0
    have hb_mk : (1 - (PowerSeries.X : PowerSeries ℤ) ^ N) * PowerSeries.mk a =
        PowerSeries.mk b := by ext k; simp [b, sub_mul, PowerSeries.coeff_X_pow_mul']
    have hEq_b : (1 - (PowerSeries.X : PowerSeries ℤ) ^ N) ^ m * PowerSeries.mk b =
        (Q : PowerSeries ℤ) := by rw [← hb_mk, ← mul_assoc, ← pow_succ]; exact hEq
    obtain ⟨Pb, hPb_deg, hPb_eval⟩ := ih hEq_b (β := β + (N : ℝ)) fun k hk ↦
      hQ k (by push_cast at hk ⊢; linarith)
    let S : Fin N → ℚ[X] := fun r ↦
      (Pb r).comp (Polynomial.C (r.val : ℚ) + Polynomial.C (N : ℚ) * Polynomial.X)
    have hS_deg : ∀ r : Fin N, (S r).degree < (m : WithBot ℕ) := fun r ↦
      degree_comp_le_one_lt (hPb_deg r) <|
        (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    choose R hR using fun r : Fin N ↦ exists_poly_antideriv_deg m (S r) (hS_deg r)
    let Δ : Fin N → ℕ → ℚ := fun r j ↦ (b (r.val + j * N) : ℚ) - (S r).eval (j : ℚ)
    set J₀ : ℕ := ⌊max (β + (N : ℝ)) 0⌋₊ + 1
    have hΔ_zero : ∀ (r : Fin N) (j : ℕ), β + (N : ℝ) < ((r.val + j * N : ℕ) : ℝ) → Δ r j = 0 := by
      intro r j hj
      have hmod : (⟨(r.val + j * N) % N, Nat.mod_lt _ hN⟩ : Fin N) = r := Fin.ext <| by
        dsimp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
      have hb_eq := hPb_eval (r.val + j * N) hj; rw [hmod] at hb_eq
      dsimp only [Δ, S]; rw [hb_eq, eval_comp, eval_add, eval_C, eval_mul, eval_C, eval_X,
        sub_eq_zero]
      congr 1; push_cast; ring
    have hΔ_vanish_ge : ∀ (r : Fin N) (j : ℕ), J₀ ≤ j → Δ r j = 0 := fun r j hj ↦ by
      apply hΔ_zero r j; have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hj_gt : β + (N : ℝ) < (J₀ : ℝ) := by
        have h1 := Nat.lt_floor_add_one (max (β + (N : ℝ)) 0)
        have h2 : β + (N : ℝ) ≤ max (β + (N : ℝ)) 0 := le_max_left _ _; push_cast [J₀]; linarith
      have hj_le : (J₀ : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
      have hprod : (j : ℝ) ≤ (j : ℝ) * (N : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg j) hN1
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) r.val]
    let C_err : Fin N → ℚ := fun r ↦ ∑ j ∈ range J₀, Δ r j
    let L_poly : Fin N → ℚ[X] := fun r ↦
      Polynomial.C ((N : ℚ)⁻¹) * (Polynomial.X - Polynomial.C (r.val : ℚ)) + 1
    let P : Fin N → ℚ[X] := fun r ↦ (R r).comp (L_poly r) + Polynomial.C (C_err r - (R r).eval 0)
    refine ⟨P, fun r ↦ (degree_add_le _ _).trans_lt <| max_lt
      (degree_comp_le_one_lt (hR r).1 <| (natDegree_add_le _ _).trans <| max_le
        ((natDegree_C_mul_le _ _).trans <| (natDegree_sub_le _ _).trans <| by simp) (by simp))
      (degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (Nat.succ_pos m))), fun d hd ↦ ?_⟩
    set r : Fin N := ⟨d % N, Nat.mod_lt d hN⟩; set q : ℕ := d / N
    have hd_eq : d = r.val + q * N := by
      have hdiv := Nat.div_add_mod d N; dsimp only [r, q]; linarith [mul_comm N (d / N)]
    have ha_sum : (a d : ℚ) = ∑ j ∈ range (q + 1), (b (r.val + j * N) : ℚ) := by
      rw [hd_eq, ← telescoping_step_sum a r.isLt q]; simp [b]
    have hb_split : ∑ j ∈ range (q + 1), (b (r.val + j * N) : ℚ) =
        (∑ j ∈ range (q + 1), (S r).eval (j : ℚ)) + ∑ j ∈ range (q + 1), Δ r j := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun j _ ↦ by dsimp only [Δ]; ring
    have hΔ_sum_eq : ∑ j ∈ range (q + 1), Δ r j = C_err r := by
      dsimp only [C_err]
      by_cases hle : q + 1 ≤ J₀
      · refine sum_subset (range_mono hle) fun j _ hnot ↦ hΔ_zero r j ?_
        have hj_ge : q + 1 ≤ j := not_lt.mp (by simpa using hnot)
        have h1R : ((r.val + (q + 1) * N : ℕ) : ℝ) ≤ ((r.val + j * N : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.add_le_add_left (Nat.mul_le_mul_right N hj_ge) r.val)
        have hdR : ((r.val + (q + 1) * N : ℕ) : ℝ) = (d : ℝ) + (N : ℝ) := by
          rw [hd_eq]; push_cast; ring
        linarith
      · refine (sum_subset (range_mono (Nat.le_of_not_le hle)) fun j _ hnot ↦ ?_).symm
        exact hΔ_vanish_ge r j (not_lt.mp (by simpa using hnot))
    have hL_eval : (L_poly r).eval (d : ℚ) = ((q + 1 : ℕ) : ℚ) := by
      have hdQ : (d : ℚ) = (r.val : ℚ) + (q : ℚ) * (N : ℚ) := by exact_mod_cast hd_eq
      simp only [L_poly, eval_add, eval_mul, eval_C, eval_sub, eval_X, eval_one, hdQ]
      field_simp [Nat.cast_ne_zero.mpr hN.ne']; push_cast; ring
    rw [ha_sum, hb_split, sum_range_eval_eq_antideriv (hR r).2 q, hΔ_sum_eq]
    simp only [P, eval_add, eval_comp, eval_C, hL_eval]; ring
section CyclotomicCorollaries
variable {a : ℕ → ℤ} {N m n γ : ℕ} {Q : ℤ[X]} {β : ℝ}
/-- Complex specialization of the cyclotomic-denominator quasi-polynomial threshold theorem. -/
theorem exists_complex_quasiPolynomial_of_one_sub_X_pow_mul_mk_eq_coe (hN : 0 < N)
    (hEq : (1 - (PowerSeries.X : PowerSeries ℤ) ^ N) ^ m * PowerSeries.mk a = (Q : PowerSeries ℤ))
    (hQ : ∀ k : ℕ, β + (m * N : ℝ) < (k : ℝ) → Q.coeff k = 0) :
    ∃ P : Fin N → ℂ[X], (∀ r : Fin N, (P r).degree < (m : WithBot ℕ)) ∧
      ∀ d : ℕ, β < (d : ℝ) → (a d : ℂ) = (P ⟨d % N, Nat.mod_lt d hN⟩).eval (d : ℂ) := by
  obtain ⟨P, hdeg, hP⟩ := exists_quasiPolynomial_of_one_sub_X_pow_mul_mk_eq_coe hN hEq hQ
  refine ⟨fun r ↦ (P r).map (algebraMap ℚ ℂ), fun r ↦ degree_map_le.trans_lt (hdeg r),
    fun d hd ↦ ?_⟩
  have hPd := congrArg (algebraMap ℚ ℂ) (hP d hd); rw [eq_ratCast, Rat.cast_intCast] at hPd
  rw [hPd, eval_map, ← map_natCast (algebraMap ℚ ℂ) d]
  have h :=
    Polynomial.hom_eval₂ (P ⟨d % N, Nat.mod_lt d hN⟩) (RingHom.id ℚ) (algebraMap ℚ ℂ) (d : ℚ)
  rwa [RingHom.comp_id] at h
/-- Under `exists_quasiPolynomial_of_one_sub_X_pow_mul_mk_eq_coe`, `d ↦ (a d : ℚ)` satisfies
`IsQuasiPolynomialFrom ℚ N (⌊β⌋₊ + 1)`. -/
theorem isQuasiPolynomialFrom_of_one_sub_X_pow_mul_mk_eq_coe (hN : 0 < N)
    (hEq : (1 - (PowerSeries.X : PowerSeries ℤ) ^ N) ^ m * PowerSeries.mk a = (Q : PowerSeries ℤ))
    (hQ : ∀ k : ℕ, β + (m * N : ℝ) < (k : ℝ) → Q.coeff k = 0) :
    IsQuasiPolynomialFrom ℚ N (⌊β⌋₊ + 1) (fun d ↦ (a d : ℚ)) := by
  obtain ⟨P, _, hP⟩ := exists_quasiPolynomial_of_one_sub_X_pow_mul_mk_eq_coe hN hEq hQ
  refine ⟨hN, P, fun d hd ↦ hP d ?_⟩; have h1 := Nat.lt_floor_add_one β
  have h2 : ((⌊β⌋₊ + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd; push_cast at h2; linarith
/-- When `β < 0`, `exists_quasiPolynomial_of_one_sub_X_pow_mul_mk_eq_coe` yields
`IsQuasiPolynomialOfPeriod ℚ N` on all `d : ℕ`. -/
theorem isQuasiPolynomialOfPeriod_of_one_sub_X_pow_mul_mk_eq_coe_of_neg (hN : 0 < N)
    (hEq : (1 - (PowerSeries.X : PowerSeries ℤ) ^ N) ^ m * PowerSeries.mk a = (Q : PowerSeries ℤ))
    (hβ : β < 0) (hQ : ∀ k : ℕ, β + (m * N : ℝ) < (k : ℝ) → Q.coeff k = 0) :
    IsQuasiPolynomialOfPeriod ℚ N (fun d ↦ (a d : ℚ)) := by
  obtain ⟨P, _, hP⟩ := exists_quasiPolynomial_of_one_sub_X_pow_mul_mk_eq_coe hN hEq hQ
  exact ⟨hN, P, fun d ↦ hP d (lt_of_lt_of_le hβ (Nat.cast_nonneg d))⟩
private lemma one_sub_X_mul_geom_sum_int (N : ℕ) :
    (1 - Polynomial.X : ℤ[X]) * (∑ j ∈ range N, Polynomial.X ^ j) = 1 - Polynomial.X ^ N := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring
/-- **Cumulative `(1 - X) * (1 - X ^ N) ^ n` quasi-polynomial threshold corollary**: if `(1 - X) *
(1 - X ^ N) ^ n * PowerSeries.mk a = (Q : PowerSeries ℤ)` with `0 < N` and `Q.coeff k = 0` for all
`k > β + n * N`, then `(a d : ℚ)` agrees on `β - 1 < d` with a quasi-polynomial of period `N` and
constituent polynomial degrees `< n + 1`. -/
theorem exists_quasiPolynomial_of_one_sub_X_mul_one_sub_X_pow_mul_mk_eq_coe (hN : 0 < N)
    (hEq : (1 - (PowerSeries.X : PowerSeries ℤ)) *
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ N) ^ n * PowerSeries.mk a = (Q : PowerSeries ℤ))
    (hQ : ∀ k : ℕ, β + (n * N : ℝ) < (k : ℝ) → Q.coeff k = 0) :
    ∃ P : Fin N → ℚ[X], (∀ r : Fin N, (P r).degree < ((n + 1 : ℕ) : WithBot ℕ)) ∧
      ∀ d : ℕ, β - 1 < (d : ℝ) → (a d : ℚ) = (P ⟨d % N, Nat.mod_lt d hN⟩).eval (d : ℚ) := by
  let geom : ℤ[X] := ∑ j ∈ range N, Polynomial.X ^ j
  have hgeom_coeff : ∀ j : ℕ, N ≤ j → geom.coeff j = 0 := fun j hj ↦ by
    dsimp only [geom]; rw [finsetSum_coeff]; refine Finset.sum_eq_zero fun b hb ↦ ?_
    rw [Polynomial.coeff_X_pow]
    exact ite_eq_right_iff.mpr fun hjb ↦ absurd (hjb ▸ Finset.mem_range.mp hb) (not_lt_of_ge hj)
  have hmul_ps : (1 - (PowerSeries.X : PowerSeries ℤ) ^ N) ^ (n + 1) * PowerSeries.mk a =
      ((geom * Q : ℤ[X]) : PowerSeries ℤ) := by
    have h1N : ((geom : PowerSeries ℤ) * (1 - PowerSeries.X)) = 1 - PowerSeries.X ^ N := by
      simpa [geom, mul_comm] using
        congrArg (fun p : ℤ[X] ↦ (p : PowerSeries ℤ)) (one_sub_X_mul_geom_sum_int N)
    calc (1 - (PowerSeries.X : PowerSeries ℤ) ^ N) ^ (n + 1) * PowerSeries.mk a
        = ((geom : PowerSeries ℤ) * (1 - PowerSeries.X)) *
            (1 - PowerSeries.X ^ N) ^ n * PowerSeries.mk a := by rw [h1N, pow_succ']
      _ = (geom : PowerSeries ℤ) *
            ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ N) ^ n * PowerSeries.mk a) := by ring
      _ = ((geom * Q : ℤ[X]) : PowerSeries ℤ) := by rw [hEq, Polynomial.coe_mul]
  refine exists_quasiPolynomial_of_one_sub_X_pow_mul_mk_eq_coe hN hmul_ps fun k hk ↦ ?_
  rw [Polynomial.coeff_mul]; refine Finset.sum_eq_zero fun uv huv ↦ ?_
  have huv_eq : uv.1 + uv.2 = k := Finset.mem_antidiagonal.mp huv
  by_cases huv1 : N ≤ uv.1
  · rw [hgeom_coeff uv.1 huv1, zero_mul]
  · have huv1_R : (uv.1 : ℝ) ≤ (N : ℝ) - 1 := by
      have h1 : (uv.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (Nat.lt_of_not_ge huv1)
      linarith
    have huv2_gt : β + (n * N : ℝ) < (uv.2 : ℝ) := by
      have hkR : (uv.1 : ℝ) + (uv.2 : ℝ) = (k : ℝ) := by exact_mod_cast huv_eq
      push_cast at hk; linarith
    rw [hQ uv.2 huv2_gt, mul_zero]
/-- Under `exists_quasiPolynomial_of_one_sub_X_mul_one_sub_X_pow_mul_mk_eq_coe`, `d ↦ (a d : ℚ)`
satisfies `IsQuasiPolynomialFrom ℚ N ⌊β⌋₊`. -/
theorem isQuasiPolynomialFrom_of_one_sub_X_mul_one_sub_X_pow_mul_mk_eq_coe (hN : 0 < N)
    (hEq : (1 - (PowerSeries.X : PowerSeries ℤ)) *
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ N) ^ n * PowerSeries.mk a = (Q : PowerSeries ℤ))
    (hQ : ∀ k : ℕ, β + (n * N : ℝ) < (k : ℝ) → Q.coeff k = 0) :
    IsQuasiPolynomialFrom ℚ N ⌊β⌋₊ (fun d ↦ (a d : ℚ)) := by
  obtain ⟨P, _, hP⟩ :=
    exists_quasiPolynomial_of_one_sub_X_mul_one_sub_X_pow_mul_mk_eq_coe hN hEq hQ
  refine ⟨hN, P, fun d hd ↦ hP d ?_⟩; have h1 := Nat.lt_floor_add_one β
  have h2 : (⌊β⌋₊ : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd; linarith
/-- **Breadth-first search (BFS) truncation formula**: if `(1 - X ^ N) ^ n * PowerSeries.mk a = (Q
: PowerSeries ℤ)` and `Q.coeff k = 0` for all `k > γ`, then `Q` equals the degree-`≤ γ` truncation
of `(1 - X ^ N) ^ n * ∑_{i=0}^γ a_i X^i`. -/
theorem eq_sum_monomial_coeff_of_one_sub_X_pow_mul_mk_eq_coe
    (hEq : (1 - (PowerSeries.X : PowerSeries ℤ) ^ N) ^ n * PowerSeries.mk a = (Q : PowerSeries ℤ))
    (hQ : ∀ k : ℕ, γ < k → Q.coeff k = 0) : Q = ∑ k ∈ range (γ + 1), Polynomial.monomial k
      (PowerSeries.coeff k ((1 - (PowerSeries.X : PowerSeries ℤ) ^ N) ^ n *
        ((∑ i ∈ range (γ + 1), Polynomial.monomial i (a i) : ℤ[X]) : PowerSeries ℤ))) := by
  have htrunc_a : PowerSeries.trunc (γ + 1) (PowerSeries.mk a) =
      ∑ i ∈ range (γ + 1), Polynomial.monomial i (a i) := by
    rw [PowerSeries.trunc_apply, Nat.Ico_zero_eq_range]
    exact sum_congr rfl fun i _ ↦ by rw [PowerSeries.coeff_mk]
  have htrunc_Q : PowerSeries.trunc (γ + 1) (Q : PowerSeries ℤ) = Q := by
    ext k; rw [PowerSeries.coeff_trunc, Polynomial.coeff_coe]; split_ifs with hlt
    · rfl
    · exact (hQ k (by omega)).symm
  rw [← htrunc_Q, ← hEq, ← PowerSeries.trunc_mul_trunc, htrunc_a, PowerSeries.trunc_apply,
    Nat.Ico_zero_eq_range]
end CyclotomicCorollaries
end CyclotomicThreshold

end Papers.arxiv_2310_19569
