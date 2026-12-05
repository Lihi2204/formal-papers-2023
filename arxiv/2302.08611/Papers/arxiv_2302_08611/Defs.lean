module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yossef Musleh, Éric Schost, "Computing the
   Characteristic Polynomial of Endomorphisms of a finite Drinfeld Module using Crystalline
   Cohomology", arXiv:2302.08611, https://arxiv.org/abs/2302.08611. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import TauCeti.Algebra.OreExtension.Basic
public import TauCeti.Algebra.OreExtension.SkewPolynomial

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Adjoin.Field
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Finite Drinfeld Modules, Skew Polynomials, and Frobenius Twists

This module formalizes the foundational objects of Sections 2.1 and 2.2 of Musleh and Schost,
*Computing the Characteristic Polynomial of Endomorphisms of a finite Drinfeld Module using
Crystalline Cohomology* (`arXiv:2302.08611`, `main.tex:252-341`).

## Main definitions

* `Papers.arxiv_2302_08611.frobZPow`: integer powers `c ↦ c^{[t]}` of the `q`-Frobenius on a
  finite extension `L / F`.
* `Papers.arxiv_2302_08611.polyFrob`, `Papers.arxiv_2302_08611.matFrob`: coefficient-wise
  and entry-wise Frobenius twists on `L[X]` and matrices over `L[X]`.
* `Papers.arxiv_2302_08611.SkewRing`: the skew polynomial ring `L{τ}` with `τ c = c^q τ`,
  realized as `TauCeti.OreExtension (FiniteField.frobeniusAlgHom F L) 0` and bridged to Mathlib's
  `SkewPolynomial L`.
* `Papers.arxiv_2302_08611.DrinfeldModule`: a rank-`r` Drinfeld `F[X]`-module over `(L, γ)`
  (Definition 1, `main.tex:300-307`).
* `Papers.arxiv_2302_08611.DrinfeldEnd`, `Papers.arxiv_2302_08611.frobEnd`: the endomorphism
  ring `End_L(φ)` and its Frobenius endomorphism `τ^n`.
* `Papers.arxiv_2302_08611.frakp`, `Papers.arxiv_2302_08611.IsPrimeField`: the monic
  irreducible generator `𝔭` of `ker γ` and the prime-field condition `deg 𝔭 = [L : F]`.
* `Papers.arxiv_2302_08611.skewRightDiv`, `Papers.arxiv_2302_08611.skewRightMod`: right
  Euclidean division in `L{τ}`.

## Main results

* `Papers.arxiv_2302_08611.skewRightDivMod_spec` and `skewRightDivMod_unique`: existence and
  uniqueness of right Euclidean division in `L{τ}`.
* `Papers.arxiv_2302_08611.mem_drinfeldEnd_iff`: `u ∈ End_L(φ)` iff `u φ_a = φ_a u` for all
  `a ∈ F[X]`.
* `Papers.arxiv_2302_08611.frakp_natDegree_dvd_finrank`: `m = deg 𝔭` divides `n = [L : F]`.
-/

public section

noncomputable section

open Polynomial TauCeti

namespace Papers.arxiv_2302_08611

section Frobenius

variable (F L : Type*) [Field F] [Fintype F] [Field L] [Algebra F L]

/-- The `q`-power Frobenius `F`-algebra automorphism `c ↦ c ^ q` on a finite extension `L / F`,
where `q = Fintype.card F`. -/
def frobEquiv [FiniteDimensional F L] : L ≃ₐ[F] L :=
  FiniteField.frobeniusAlgEquivOfAlgebraic F L

/-- Integer powers `c ↦ c^{[t]}` of the `q`-Frobenius automorphism on `L / F` (`main.tex:859`). -/
def frobZPow [FiniteDimensional F L] (t : ℤ) : L ≃ₐ[F] L :=
  frobEquiv F L ^ t

variable {F L}

@[simp]
theorem frobEquiv_apply [FiniteDimensional F L] (c : L) :
    frobEquiv F L c = c ^ Fintype.card F :=
  congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic F L) c

@[simp]
theorem frobEquiv_toAlgHom [FiniteDimensional F L] :
    (frobEquiv F L : L →ₐ[F] L) = FiniteField.frobeniusAlgHom F L := by
  ext c
  simp

@[simp]
theorem frobZPow_zero [FiniteDimensional F L] :
    frobZPow F L 0 = AlgEquiv.refl :=
  zpow_zero _

@[simp]
theorem frobZPow_one [FiniteDimensional F L] :
    frobZPow F L 1 = frobEquiv F L :=
  zpow_one _

theorem frobZPow_add [FiniteDimensional F L] (s t : ℤ) :
    frobZPow F L (s + t) = frobZPow F L s * frobZPow F L t :=
  zpow_add _ s t

theorem frobZPow_add_apply [FiniteDimensional F L] (s t : ℤ) (c : L) :
    frobZPow F L (s + t) c = frobZPow F L s (frobZPow F L t c) := by
  rw [frobZPow_add]; rfl

theorem frobZPow_natCast [FiniteDimensional F L] (t : ℕ) :
    frobZPow F L (t : ℤ) = frobEquiv F L ^ t :=
  zpow_natCast _ t

theorem frobZPow_natCast_apply [FiniteDimensional F L] (t : ℕ) (c : L) :
    frobZPow F L (t : ℤ) c = c ^ (Fintype.card F ^ t) := by
  rw [frobZPow_natCast]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', AlgEquiv.mul_apply, frobEquiv_apply, ih, ← pow_mul, pow_succ]

theorem frobZPow_iterate_apply [FiniteDimensional F L] (t : ℕ) (c : L) :
    (FiniteField.frobeniusAlgHom F L : L → L)^[t] c = frobZPow F L (t : ℤ) c := by
  rw [frobZPow_natCast_apply]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    change (c ^ Fintype.card F ^ t) ^ Fintype.card F = _
    rw [← pow_mul, ← pow_succ]

theorem frobZPow_finrank [FiniteDimensional F L] :
    frobZPow F L (Module.finrank F L : ℤ) = AlgEquiv.refl := by
  have : Finite L := Module.finite_of_finite F
  rw [frobZPow_natCast, ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (K := F) (L := L)]
  exact pow_orderOf_eq_one _

theorem frobZPow_finrank_apply [FiniteDimensional F L] (c : L) :
    frobZPow F L (Module.finrank F L : ℤ) c = c := by
  rw [frobZPow_finrank]; rfl

theorem frobZPow_neg_apply_self [FiniteDimensional F L] (t : ℤ) (c : L) :
    frobZPow F L t (frobZPow F L (-t) c) = c := by
  rw [← frobZPow_add_apply, add_neg_cancel, frobZPow_zero]; rfl

theorem frobZPow_self_apply_neg [FiniteDimensional F L] (t : ℤ) (c : L) :
    frobZPow F L (-t) (frobZPow F L t c) = c := by
  rw [← frobZPow_add_apply, neg_add_cancel, frobZPow_zero]; rfl

theorem frobZPow_eq_self_iff [FiniteDimensional F L] (c : L) :
    frobZPow F L 1 c = c ↔ c ∈ Set.range (algebraMap F L) := by
  rw [frobZPow_one, frobEquiv_apply]
  exact TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap c

variable (F L)

/-- Coefficient-wise application of the `t`-th power of Frobenius to `L[X]` (`main.tex:862`). -/
def polyFrob [FiniteDimensional F L] (t : ℤ) : L[X] ≃ₐ[F] L[X] :=
  Polynomial.mapAlgEquiv (frobZPow F L t)

/-- Entry-wise application of the `t`-th power of Frobenius to matrices over `L[X]`
(`main.tex:865`). -/
def matFrob [FiniteDimensional F L] {ι κ : Type*} (t : ℤ) (M : Matrix ι κ L[X]) :
    Matrix ι κ L[X] :=
  M.map (polyFrob F L t)

variable {F L}

@[simp]
theorem coeff_polyFrob [FiniteDimensional F L] (t : ℤ) (f : L[X]) (k : ℕ) :
    (polyFrob F L t f).coeff k = frobZPow F L t (f.coeff k) := by
  simp [polyFrob]

@[simp]
theorem polyFrob_C [FiniteDimensional F L] (t : ℤ) (c : L) :
    polyFrob F L t (Polynomial.C c) = Polynomial.C (frobZPow F L t c) := by
  simp [polyFrob]

@[simp]
theorem polyFrob_X [FiniteDimensional F L] (t : ℤ) :
    polyFrob F L t Polynomial.X = Polynomial.X := by
  simp [polyFrob]

@[simp]
theorem polyFrob_zero_int [FiniteDimensional F L] (f : L[X]) :
    polyFrob F L 0 f = f := by
  ext k; simp

theorem polyFrob_add_int [FiniteDimensional F L] (s t : ℤ) (f : L[X]) :
    polyFrob F L (s + t) f = polyFrob F L s (polyFrob F L t f) := by
  ext k; simp [frobZPow_add_apply]

@[simp]
theorem natDegree_polyFrob [FiniteDimensional F L] (t : ℤ) (f : L[X]) :
    (polyFrob F L t f).natDegree = f.natDegree := by
  simp [polyFrob]

theorem polyFrob_monic [FiniteDimensional F L] (t : ℤ) {f : L[X]} (hf : f.Monic) :
    (polyFrob F L t f).Monic := by
  simp [polyFrob, hf.map]

@[simp]
theorem matFrob_apply [FiniteDimensional F L] {ι κ : Type*} (t : ℤ) (M : Matrix ι κ L[X])
    (i : ι) (j : κ) : matFrob F L t M i j = polyFrob F L t (M i j) := by
  rfl

@[simp]
theorem matFrob_zero_int [FiniteDimensional F L] {ι κ : Type*} (M : Matrix ι κ L[X]) :
    matFrob F L 0 M = M := by
  ext i j; simp

theorem matFrob_add_int [FiniteDimensional F L] {ι κ : Type*} (s t : ℤ) (M : Matrix ι κ L[X]) :
    matFrob F L (s + t) M = matFrob F L s (matFrob F L t M) := by
  ext i j; simp [polyFrob_add_int]

theorem matFrob_mul [FiniteDimensional F L] {ι κ ν : Type*} [Fintype κ] (t : ℤ)
    (M : Matrix ι κ L[X]) (N : Matrix κ ν L[X]) :
    matFrob F L t (M * N) = matFrob F L t M * matFrob F L t N := by
  ext i j
  simp only [matFrob_apply, Matrix.mul_apply, map_sum, map_mul]

theorem matFrob_one [FiniteDimensional F L] {ι : Type*} [DecidableEq ι] (t : ℤ) :
    matFrob F L t (1 : Matrix ι ι L[X]) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

end Frobenius

section SkewPolynomialRing

variable (F L : Type*) [Field F] [Fintype F] [Field L] [Algebra F L]

/-- The skew polynomial ring `L{τ}` with multiplication determined by `τ c = c^q τ`,
realized via `TauCeti.OreExtension` with the `q`-Frobenius twist and zero derivation
(`main.tex:291-298`). -/
abbrev SkewRing :=
  OreExtension (FiniteField.frobeniusAlgHom F L) 0

/-- Canonical `F`-algebra equivalence identifying `SkewRing F L` with Mathlib's `SkewPolynomial L`
under the `q`-Frobenius `MulSemiringAction`. -/
def skewRingEquivSkewPolynomial :
    let _instAct := (FiniteField.frobeniusAlgHom F L : L →+* L).powersMulSemiringAction
    have _instComm := AlgHom.smulCommClass_powersMulSemiringAction (FiniteField.frobeniusAlgHom F L)
    SkewRing F L ≃ₐ[F] SkewPolynomial L :=
  let _instAct := (FiniteField.frobeniusAlgHom F L : L →+* L).powersMulSemiringAction
  have _instComm := AlgHom.smulCommClass_powersMulSemiringAction (FiniteField.frobeniusAlgHom F L)
  OreExtension.skewPolynomialAlgEquiv (fun a => by simp)

variable {F L}

/-- The skew indeterminate `τ ∈ L{τ}`. -/
abbrev tau : SkewRing F L := OreExtension.X

theorem frobeniusAlgHom_injective : Function.Injective (FiniteField.frobeniusAlgHom F L) :=
  (FiniteField.frobeniusAlgHom F L).toRingHom.injective

/-- The skew commutation relation `τ * C c = C (c ^ q) * τ`. -/
@[simp]
theorem tau_mul_C (c : L) :
    (tau : SkewRing F L) * OreExtension.C c =
      OreExtension.C (c ^ Fintype.card F) * tau := by
  have h := OreExtension.X_mul_C (σ := FiniteField.frobeniusAlgHom F L) (δ := 0) c
  simpa [FiniteField.coe_frobeniusAlgHom] using h

/-- Iterated skew commutation `τ ^ k * C c = C (c ^ (q ^ k)) * τ ^ k`. -/
theorem tau_pow_mul_C (k : ℕ) (c : L) :
    (tau : SkewRing F L) ^ k * OreExtension.C c =
      OreExtension.C (c ^ (Fintype.card F ^ k)) * tau ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (tau : SkewRing F L) ^ (k + 1) * OreExtension.C c
          = tau * (tau ^ k * OreExtension.C c) := by rw [pow_succ', mul_assoc]
      _ = tau * (OreExtension.C (c ^ Fintype.card F ^ k) * tau ^ k) := by rw [ih]
      _ = (tau * OreExtension.C (c ^ Fintype.card F ^ k)) * tau ^ k := by rw [mul_assoc]
      _ = OreExtension.C ((c ^ Fintype.card F ^ k) ^ Fintype.card F) * (tau * tau ^ k) := by
            rw [tau_mul_C, mul_assoc]
      _ = OreExtension.C (c ^ Fintype.card F ^ (k + 1)) * tau ^ (k + 1) := by
            rw [← pow_mul, ← pow_succ, ← pow_succ']

theorem tau_pow_mul_C_frob [FiniteDimensional F L] (k : ℕ) (c : L) :
    (tau : SkewRing F L) ^ k * OreExtension.C c =
      OreExtension.C (frobZPow F L (k : ℤ) c) * tau ^ k := by
  rw [tau_pow_mul_C, frobZPow_natCast_apply]

theorem coeff_tau_pow_mul [FiniteDimensional F L] (k : ℕ) (p : SkewRing F L) (j : ℕ) :
    (tau ^ k * p).coeff (k + j) = frobZPow F L (k : ℤ) (p.coeff j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, Nat.succ_add, OreExtension.coeff_X_mul_succ,
      SigmaDerivation.coe_zero, Pi.zero_apply, add_zero, ih]
    change (frobZPow F L (k : ℤ) (p.coeff j)) ^ Fintype.card F = _
    rw [← frobEquiv_apply, ← frobZPow_one, ← frobZPow_add_apply, Nat.cast_succ, add_comm]

theorem coeff_tau_pow_mul_of_lt (k : ℕ) (p : SkewRing F L) {j : ℕ} (hj : j < k) :
    (tau ^ k * p).coeff j = 0 := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    cases j with
    | zero =>
      rw [OreExtension.coeff_X_mul_zero]
      simp
    | succ j =>
      rw [OreExtension.coeff_X_mul_succ, SigmaDerivation.coe_zero, Pi.zero_apply, add_zero,
        ih (by omega), map_zero]

/-- The degree in `τ` of a skew polynomial in `L{τ}`, with `skewNatDegree 0 = 0`. -/
def skewNatDegree (p : SkewRing F L) : ℕ :=
  p.toFinsupp.support.sup id

/-- The leading coefficient of a skew polynomial in `L{τ}`. -/
def skewLeadingCoeff (p : SkewRing F L) : L :=
  p.coeff (skewNatDegree p)

theorem skewLeadingCoeff_eq (p : SkewRing F L) :
    skewLeadingCoeff p = p.coeff (skewNatDegree p) := by
  rfl

@[simp]
theorem skewNatDegree_zero : skewNatDegree (0 : SkewRing F L) = 0 := by
  simp [skewNatDegree]

theorem skewNatDegree_le_iff {p : SkewRing F L} {n : ℕ} :
    skewNatDegree p ≤ n ↔ ∀ i, n < i → p.coeff i = 0 := by
  simp only [skewNatDegree, Finset.sup_le_iff, id_eq, Finsupp.mem_support_iff,
    ← OreExtension.coeff_def]
  exact ⟨fun h i hi => by_contra fun hn => (not_le_of_gt hi) (h i hn),
    fun h i hi => le_of_not_gt fun hn => hi (h i hn)⟩

theorem coeff_eq_zero_of_skewNatDegree_lt {p : SkewRing F L} {n : ℕ}
    (h : skewNatDegree p < n) : p.coeff n = 0 :=
  skewNatDegree_le_iff.mp le_rfl n h

theorem le_skewNatDegree_of_ne_zero {p : SkewRing F L} {n : ℕ} (h : p.coeff n ≠ 0) :
    n ≤ skewNatDegree p :=
  le_of_not_gt fun hn => h (coeff_eq_zero_of_skewNatDegree_lt hn)

theorem skewNatDegree_monomial_le (n : ℕ) (a : L) :
    skewNatDegree (OreExtension.monomial n a : SkewRing F L) ≤ n :=
  skewNatDegree_le_iff.mpr fun i hi => by simp [OreExtension.coeff_monomial, ne_of_lt hi]

@[simp]
theorem skewNatDegree_monomial (n : ℕ) {a : L} (ha : a ≠ 0) :
    skewNatDegree (OreExtension.monomial n a : SkewRing F L) = n :=
  (skewNatDegree_monomial_le n a).antisymm
    (le_skewNatDegree_of_ne_zero (by simpa using ha))

@[simp]
theorem skewNatDegree_C (a : L) : skewNatDegree (OreExtension.C a : SkewRing F L) = 0 :=
  Nat.eq_zero_of_le_zero (by simpa only [OreExtension.monomial_zero_left] using
    skewNatDegree_monomial_le (F := F) (L := L) 0 a)

@[simp]
theorem skewNatDegree_one : skewNatDegree (1 : SkewRing F L) = 0 := by
  simpa using skewNatDegree_C (F := F) (L := L) (1 : L)

@[simp]
theorem skewLeadingCoeff_eq_zero {p : SkewRing F L} :
    skewLeadingCoeff p = 0 ↔ p = 0 := by
  constructor
  · intro h
    by_contra hp
    have hs : p.toFinsupp.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun hz =>
      hp (OreExtension.toFinsupp_injective (by simpa using hz))
    have hm : p.coeff (skewNatDegree p) ≠ 0 := by
      simpa [skewNatDegree, OreExtension.coeff_def] using Finset.sup_mem_of_nonempty (f := id) hs
    exact hm h
  · rintro rfl
    simp [skewLeadingCoeff]

theorem skewNatDegree_add_le (p q : SkewRing F L) :
    skewNatDegree (p + q) ≤ max (skewNatDegree p) (skewNatDegree q) :=
  skewNatDegree_le_iff.mpr fun n hn => by
    simp [coeff_eq_zero_of_skewNatDegree_lt (lt_of_le_of_lt (le_max_left _ _) hn),
      coeff_eq_zero_of_skewNatDegree_lt (lt_of_le_of_lt (le_max_right _ _) hn)]

theorem skewNatDegree_neg (p : SkewRing F L) :
    skewNatDegree (-p) = skewNatDegree p := by
  refine le_antisymm ?_ ?_
  · exact skewNatDegree_le_iff.mpr fun k hk => by
      rw [OreExtension.coeff_neg, coeff_eq_zero_of_skewNatDegree_lt hk, neg_zero]
  · exact skewNatDegree_le_iff.mpr fun k hk => by
      have h := coeff_eq_zero_of_skewNatDegree_lt (p := -p) hk
      rwa [OreExtension.coeff_neg, neg_eq_zero] at h

theorem skewNatDegree_tau_mul_le (p : SkewRing F L) :
    skewNatDegree (tau * p) ≤ skewNatDegree p + 1 := by
  refine skewNatDegree_le_iff.mpr fun n hn => ?_
  cases n with
  | zero => omega
  | succ n =>
    rw [OreExtension.coeff_X_mul_succ, SigmaDerivation.coe_zero, Pi.zero_apply, add_zero,
      coeff_eq_zero_of_skewNatDegree_lt (by omega), map_zero]

theorem skewNatDegree_tau_pow_mul_le (p : SkewRing F L) (m : ℕ) :
    skewNatDegree (tau ^ m * p) ≤ m + skewNatDegree p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc]
    exact (skewNatDegree_tau_mul_le _).trans (by omega)

theorem coeff_tau_pow_mul_add (p : SkewRing F L) (m n : ℕ) :
    (tau ^ m * p).coeff (m + n) = (FiniteField.frobeniusAlgHom F L : L → L)^[m] (p.coeff n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, Nat.succ_add, OreExtension.coeff_X_mul_succ,
      SigmaDerivation.coe_zero, Pi.zero_apply, add_zero, ih, Function.iterate_succ_apply']

theorem skewNatDegree_mul_le (p q : SkewRing F L) :
    skewNatDegree (p * q) ≤ skewNatDegree p + skewNatDegree q := by
  refine skewNatDegree_le_iff.mpr fun n hn => ?_
  rw [← OreExtension.sum_monomial_eq p, Finset.sum_mul, OreExtension.finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' : i ≤ skewNatDegree p := by
    refine le_skewNatDegree_of_ne_zero ?_
    simpa only [OreExtension.coeff_def] using Finsupp.mem_support_iff.mp hi
  have hlt : skewNatDegree (tau ^ i * q) < n :=
    lt_of_le_of_lt (skewNatDegree_tau_pow_mul_le q i) (by omega)
  rw [← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, OreExtension.coeff_C_mul,
    coeff_eq_zero_of_skewNatDegree_lt hlt, mul_zero]

theorem coeff_mul_add_eq_of_skewNatDegree_le {p q : SkewRing F L} {m n : ℕ} :
    (p * q).coeff (m + n) = p.coeff m * (FiniteField.frobeniusAlgHom F L : L → L)^[m] (q.coeff n)
      + ∑ i ∈ p.toFinsupp.support.erase m,
          p.coeff i * (tau ^ i * q).coeff (m + n) := by
  conv_lhs => rw [← OreExtension.sum_monomial_eq p, Finset.sum_mul, OreExtension.finsetSum_coeff]
  by_cases hm : m ∈ p.toFinsupp.support
  · rw [← Finset.add_sum_erase _ _ hm]
    congr 1
    · rw [← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, OreExtension.coeff_C_mul,
        coeff_tau_pow_mul_add]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, OreExtension.coeff_C_mul]
  · have hm0 : p.coeff m = 0 := by
      simpa only [OreExtension.coeff_def] using Finsupp.notMem_support_iff.mp hm
    rw [hm0, zero_mul, zero_add, Finset.erase_eq_of_notMem hm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, OreExtension.coeff_C_mul]

theorem coeff_mul_add_of_skewNatDegree_le {p q : SkewRing F L} {m n : ℕ}
    (hp : skewNatDegree p ≤ m) (hq : skewNatDegree q ≤ n) :
    (p * q).coeff (m + n) =
      p.coeff m * (FiniteField.frobeniusAlgHom F L : L → L)^[m] (q.coeff n) := by
  rw [coeff_mul_add_eq_of_skewNatDegree_le]
  suffices h : ∑ i ∈ p.toFinsupp.support.erase m, p.coeff i * (tau ^ i * q).coeff (m + n) = 0 by
    rw [h, add_zero]
  refine Finset.sum_eq_zero fun i hi => ?_
  have him : i ≠ m := (Finset.mem_erase.mp hi).1
  have hi' : i ≤ m := (le_skewNatDegree_of_ne_zero (by
    simpa only [OreExtension.coeff_def] using
      Finsupp.mem_support_iff.mp (Finset.mem_erase.mp hi).2)).trans hp
  have hlt : skewNatDegree (tau ^ i * q) < m + n :=
    lt_of_le_of_lt (skewNatDegree_tau_pow_mul_le q i) (by omega)
  rw [coeff_eq_zero_of_skewNatDegree_lt hlt, mul_zero]

theorem skew_natDegree_mul {p q : SkewRing F L} (hp : p ≠ 0) (hq : q ≠ 0) :
    skewNatDegree (p * q) = skewNatDegree p + skewNatDegree q := by
  refine (skewNatDegree_mul_le p q).antisymm (le_skewNatDegree_of_ne_zero ?_)
  rw [coeff_mul_add_of_skewNatDegree_le le_rfl le_rfl]
  have hp' : p.coeff (skewNatDegree p) ≠ 0 := skewLeadingCoeff_eq_zero.not.mpr hp
  have hq' : q.coeff (skewNatDegree q) ≠ 0 := skewLeadingCoeff_eq_zero.not.mpr hq
  refine mul_ne_zero hp' fun hz => hq' ?_
  exact (frobeniusAlgHom_injective (F := F) (L := L)).iterate (skewNatDegree p)
    (hz.trans (Function.iterate_fixed (map_zero _) _).symm)

/-- `L{τ}` has no zero divisors because `L` is a field and the `q`-Frobenius is injective. -/
instance instNoZeroDivisorsSkewRing : NoZeroDivisors (SkewRing F L) where
  eq_zero_or_eq_zero_of_mul_eq_zero {p q} h := by
    by_contra hne
    push Not at hne
    have htop := coeff_mul_add_of_skewNatDegree_le (p := p) (q := q) le_rfl le_rfl
    rw [h, OreExtension.coeff_zero] at htop
    have hp : p.coeff (skewNatDegree p) ≠ 0 := skewLeadingCoeff_eq_zero.not.mpr hne.1
    have hq : q.coeff (skewNatDegree q) ≠ 0 := skewLeadingCoeff_eq_zero.not.mpr hne.2
    have hfq : (FiniteField.frobeniusAlgHom F L : L → L)^[skewNatDegree p]
        (q.coeff (skewNatDegree q)) ≠ 0 := fun hz => hq <|
      (frobeniusAlgHom_injective (F := F) (L := L)).iterate (skewNatDegree p)
        (hz.trans (Function.iterate_fixed (map_zero _) _).symm)
    exact mul_ne_zero hp hfq htop.symm

instance instNontrivialSkewRing : Nontrivial (SkewRing F L) :=
  ⟨⟨0, 1, fun h => by
    have h0 := congrArg (fun p : SkewRing F L => p.coeff 0) h
    rw [OreExtension.coeff_zero, ← OreExtension.C_one, OreExtension.coeff_C] at h0
    simp at h0⟩⟩

theorem skew_natDegree_pow {p : SkewRing F L} (hp : p ≠ 0) (k : ℕ) :
    skewNatDegree (p ^ k) = k * skewNatDegree p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, skew_natDegree_mul (pow_ne_zero k hp) hp, ih, Nat.succ_mul]

/-- The central Frobenius element `τ^n` commutes with every element of `L{τ}`. -/
theorem tau_pow_finrank_comm [FiniteDimensional F L] (p : SkewRing F L) :
    (tau : SkewRing F L) ^ Module.finrank F L * p = p * tau ^ Module.finrank F L := by
  induction p using OreExtension.induction_on_mul with
  | C a =>
    rw [tau_pow_mul_C_frob, frobZPow_finrank_apply]
  | X =>
    rw [← pow_succ', ← pow_succ]
  | add p q ihp ihq =>
    rw [mul_add, add_mul, ihp, ihq]
  | mul p q ihp ihq =>
    rw [← mul_assoc, ihp, mul_assoc, ihq, ← mul_assoc]

/-- Left-factoring `τ` from an element of `L{τ} τ` (`main.tex:1014-1015`):
if `p.coeff 0 = 0`, then `p = τ * leftFactorTau p`. -/
def leftFactorTau [FiniteDimensional F L] (p : SkewRing F L) : SkewRing F L :=
  ∑ i ∈ p.toFinsupp.support,
    if i = 0 then 0 else OreExtension.monomial (i - 1) (frobZPow F L (-1) (p.coeff i))

theorem coeff_leftFactorTau [FiniteDimensional F L] (p : SkewRing F L) (k : ℕ) :
    (leftFactorTau p).coeff k = frobZPow F L (-1) (p.coeff (k + 1)) := by
  rw [leftFactorTau, OreExtension.finsetSum_coeff]
  by_cases hmem : k + 1 ∈ p.toFinsupp.support
  · rw [Finset.sum_eq_single (k + 1)]
    · simp
    · intro i _ hik
      by_cases hi0 : i = 0
      · simp [hi0]
      · simp only [hi0, ↓reduceIte, OreExtension.coeff_monomial]
        have hne : i - 1 ≠ k := by omega
        simp [hne]
    · intro h; exact absurd hmem h
  · have hzero : p.coeff (k + 1) = 0 := by
      simpa only [OreExtension.coeff_def] using Finsupp.notMem_support_iff.mp hmem
    rw [hzero, map_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    by_cases hi0 : i = 0
    · simp [hi0]
    · simp only [hi0, ↓reduceIte, OreExtension.coeff_monomial]
      have hne : i - 1 ≠ k := by
        intro heq
        apply hmem
        have : i = k + 1 := by omega
        rwa [← this]
      simp [hne]

theorem tau_mul_leftFactorTau [FiniteDimensional F L] {p : SkewRing F L}
    (hp : p.coeff 0 = 0) :
    tau * leftFactorTau p = p := by
  ext k
  cases k with
  | zero =>
    rw [OreExtension.coeff_X_mul_zero, SigmaDerivation.coe_zero, Pi.zero_apply, hp]
  | succ k =>
    rw [OreExtension.coeff_X_mul_succ, SigmaDerivation.coe_zero, Pi.zero_apply, add_zero,
      coeff_leftFactorTau]
    change frobZPow F L 1 (frobZPow F L (-1) (p.coeff (k + 1))) = p.coeff (k + 1)
    exact frobZPow_neg_apply_self 1 (p.coeff (k + 1))

theorem natDegree_leftFactorTau_le [FiniteDimensional F L] (p : SkewRing F L) :
    skewNatDegree (leftFactorTau p) ≤ skewNatDegree p - 1 := by
  refine skewNatDegree_le_iff.mpr fun k hk => ?_
  rw [coeff_leftFactorTau, coeff_eq_zero_of_skewNatDegree_lt (by omega), map_zero]

/-! ### Right Euclidean Division in `L{τ}` -/

private def skewRightDivModAux (b : SkewRing F L) :
    ℕ → SkewRing F L → SkewRing F L × SkewRing F L
  | 0, a =>
    let _instDec := Classical.decEq (SkewRing F L)
    if a = 0 ∨ skewNatDegree a < skewNatDegree b then (0, a)
    else
      let c : L := skewLeadingCoeff a *
        ((FiniteField.frobeniusAlgHom F L : L → L)^[0] (skewLeadingCoeff b))⁻¹
      (OreExtension.C c, a - OreExtension.C c * b)
  | fuel + 1, a =>
    let _instDec := Classical.decEq (SkewRing F L)
    if a = 0 ∨ skewNatDegree a < skewNatDegree b then (0, a)
    else
      let d := skewNatDegree a - skewNatDegree b
      let c : L := skewLeadingCoeff a *
        ((FiniteField.frobeniusAlgHom F L : L → L)^[d] (skewLeadingCoeff b))⁻¹
      let term := OreExtension.monomial d c
      let res := skewRightDivModAux b fuel (a - term * b)
      (term + res.1, res.2)

private theorem skewRightDivModAux_spec {b : SkewRing F L} (hb : b ≠ 0) :
    ∀ (fuel : ℕ) (a : SkewRing F L), skewNatDegree a ≤ fuel →
      a = (skewRightDivModAux b fuel a).1 * b + (skewRightDivModAux b fuel a).2 ∧
        ((skewRightDivModAux b fuel a).2 = 0 ∨
          skewNatDegree (skewRightDivModAux b fuel a).2 < skewNatDegree b) := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro a ha
    unfold skewRightDivModAux
    split_ifs with h
    · exact ⟨by simp, h⟩
    · push Not at h
      have hbd : skewNatDegree b = 0 := by omega
      have had : skewNatDegree a = 0 := by omega
      have hb0 : skewLeadingCoeff b ≠ 0 := skewLeadingCoeff_eq_zero.not.mpr hb
      have hsub : a - OreExtension.C (skewLeadingCoeff a * (skewLeadingCoeff b)⁻¹) * b = 0 := by
        ext k
        cases k with
        | zero =>
          simp only [OreExtension.coeff_sub, OreExtension.coeff_C_mul, OreExtension.coeff_zero]
          have ha0 : a.coeff 0 = skewLeadingCoeff a := by rw [skewLeadingCoeff, had]
          have hb0' : b.coeff 0 = skewLeadingCoeff b := by rw [skewLeadingCoeff, hbd]
          rw [ha0, hb0', mul_assoc, inv_mul_cancel₀ hb0, mul_one, sub_self]
        | succ k =>
          simp only [OreExtension.coeff_sub, OreExtension.coeff_C_mul, OreExtension.coeff_zero]
          rw [coeff_eq_zero_of_skewNatDegree_lt (by omega),
            coeff_eq_zero_of_skewNatDegree_lt (by omega), mul_zero, sub_zero]
      refine ⟨?_, Or.inl (by simpa using hsub)⟩
      rw [add_sub_cancel]
  | succ fuel ih =>
    intro a ha
    unfold skewRightDivModAux
    split_ifs with h
    · exact ⟨by simp, h⟩
    · push Not at h
      set d := skewNatDegree a - skewNatDegree b with hd
      have hd_add : d + skewNatDegree b = skewNatDegree a := Nat.sub_add_cancel h.2
      have hblc : skewLeadingCoeff b ≠ 0 := skewLeadingCoeff_eq_zero.not.mpr hb
      have hfb : (FiniteField.frobeniusAlgHom F L : L → L)^[d] (skewLeadingCoeff b) ≠ 0 := by
        intro hz
        exact hblc ((frobeniusAlgHom_injective (F := F) (L := L)).iterate d
          (hz.trans (Function.iterate_fixed (map_zero _) _).symm))
      set c : L := skewLeadingCoeff a *
        ((FiniteField.frobeniusAlgHom F L : L → L)^[d] (skewLeadingCoeff b))⁻¹
      set term : SkewRing F L := OreExtension.monomial d c
      have hterm_deg : skewNatDegree (term * b) ≤ skewNatDegree a := by
        calc skewNatDegree (term * b)
            ≤ skewNatDegree term + skewNatDegree b := skewNatDegree_mul_le _ _
          _ ≤ d + skewNatDegree b := Nat.add_le_add_right (skewNatDegree_monomial_le d c) _
          _ = skewNatDegree a := hd_add
      have htop : (term * b).coeff (skewNatDegree a) = skewLeadingCoeff a := by
        rw [← hd_add, coeff_mul_add_of_skewNatDegree_le (skewNatDegree_monomial_le d c) le_rfl]
        simp only [OreExtension.coeff_monomial, ↓reduceIte, c]
        change skewLeadingCoeff a *
          ((FiniteField.frobeniusAlgHom F L : L → L)^[d] (skewLeadingCoeff b))⁻¹ *
          (FiniteField.frobeniusAlgHom F L : L → L)^[d] (skewLeadingCoeff b) = skewLeadingCoeff a
        rw [mul_assoc, inv_mul_cancel₀ hfb, mul_one]
      have hdeg_lt : skewNatDegree (a - term * b) ≤ fuel := by
        refine skewNatDegree_le_iff.mpr fun k hk => ?_
        rw [OreExtension.coeff_sub]
        by_cases hkeq : k = skewNatDegree a
        · subst hkeq
          rw [htop, skewLeadingCoeff, sub_self]
        · have hgt : skewNatDegree a < k := by omega
          rw [coeff_eq_zero_of_skewNatDegree_lt hgt,
            coeff_eq_zero_of_skewNatDegree_lt (lt_of_le_of_lt hterm_deg hgt), sub_self]
      obtain ⟨heq, hrem⟩ := ih (a - term * b) hdeg_lt
      refine ⟨?_, hrem⟩
      change a = (term + (skewRightDivModAux b fuel (a - term * b)).1) * b +
        (skewRightDivModAux b fuel (a - term * b)).2
      rw [add_mul, add_assoc, ← heq, add_sub_cancel]

/-- Right Euclidean quotient of `a` by `b` in `L{τ}` (`main.tex:1000`). -/
def skewRightDiv (a b : SkewRing F L) : SkewRing F L :=
  (skewRightDivModAux b (skewNatDegree a) a).1

/-- Right Euclidean remainder of `a` by `b` in `L{τ}` (`main.tex:1000`). -/
def skewRightMod (a b : SkewRing F L) : SkewRing F L :=
  (skewRightDivModAux b (skewNatDegree a) a).2

/-- Specification of right Euclidean division in `L{τ}`: `a = q * b + r` with `r = 0` or
`skewNatDegree r < skewNatDegree b`. -/
theorem skewRightDivMod_spec (a : SkewRing F L) {b : SkewRing F L} (hb : b ≠ 0) :
    a = skewRightDiv a b * b + skewRightMod a b ∧
      (skewRightMod a b = 0 ∨ skewNatDegree (skewRightMod a b) < skewNatDegree b) :=
  skewRightDivModAux_spec hb (skewNatDegree a) a le_rfl

/-- Uniqueness of right Euclidean quotient and remainder in `L{τ}`. -/
theorem skewRightDivMod_unique {a b q₁ r₁ q₂ r₂ : SkewRing F L} (hb : b ≠ 0)
    (h₁ : a = q₁ * b + r₁) (hr₁ : r₁ = 0 ∨ skewNatDegree r₁ < skewNatDegree b)
    (h₂ : a = q₂ * b + r₂) (hr₂ : r₂ = 0 ∨ skewNatDegree r₂ < skewNatDegree b) :
    q₁ = q₂ ∧ r₁ = r₂ := by
  have hdiff : (q₁ - q₂) * b = r₂ - r₁ := by
    rw [sub_mul, eq_sub_iff_add_eq]
    calc q₁ * b - q₂ * b + r₁ = (q₁ * b + r₁) - q₂ * b := by abel
      _ = (q₂ * b + r₂) - q₂ * b := by rw [← h₁, h₂]
      _ = r₂ := by abel
  have hq : q₁ - q₂ = 0 := by
    by_contra hne
    have hlhs : skewNatDegree ((q₁ - q₂) * b) = skewNatDegree (q₁ - q₂) + skewNatDegree b :=
      skew_natDegree_mul hne hb
    have hrhs_le : skewNatDegree (r₂ - r₁) ≤ max (skewNatDegree r₂) (skewNatDegree r₁) := by
      rw [sub_eq_add_neg]
      simpa only [skewNatDegree_neg] using skewNatDegree_add_le r₂ (-r₁)
    rw [hdiff] at hlhs
    have hlt : max (skewNatDegree r₂) (skewNatDegree r₁) < skewNatDegree b := by
      rcases hr₁ with rfl | hr₁ <;> rcases hr₂ with rfl | hr₂
      · exfalso
        rw [sub_self] at hdiff
        exact mul_ne_zero hne hb hdiff
      · simp [hr₂]
      · simp [hr₁]
      · exact max_lt hr₂ hr₁
    omega
  have hqeq : q₁ = q₂ := sub_eq_zero.mp hq
  subst hqeq
  rw [sub_self, zero_mul] at hdiff
  exact ⟨rfl, (sub_eq_zero.mp hdiff.symm).symm⟩

end SkewPolynomialRing

section CharacteristicIdeal

variable (F L : Type*) [Field F] [Field L] [Algebra F L]

/-- The monic irreducible generator `𝔭 ∈ F[X]` of `ker γ` (`main.tex:279-280`). -/
def frakp (γ : F[X] →ₐ[F] L) : F[X] :=
  minpoly F (γ Polynomial.X)

/-- The prime-field condition `deg 𝔭 = [L : F]` (`main.tex:314-315`). -/
def IsPrimeField (γ : F[X] →ₐ[F] L) : Prop :=
  (frakp F L γ).natDegree = Module.finrank F L

theorem isPrimeField_iff (γ : F[X] →ₐ[F] L) :
    IsPrimeField F L γ ↔ (frakp F L γ).natDegree = Module.finrank F L := by
  rfl

variable {F L}

theorem frakp_monic [FiniteDimensional F L] (γ : F[X] →ₐ[F] L) :
    (frakp F L γ).Monic :=
  minpoly.monic (Algebra.IsIntegral.isIntegral (γ Polynomial.X))

theorem frakp_irreducible [FiniteDimensional F L] (γ : F[X] →ₐ[F] L) :
    Irreducible (frakp F L γ) :=
  minpoly.irreducible (Algebra.IsIntegral.isIntegral (γ Polynomial.X))

theorem frakp_ne_zero [FiniteDimensional F L] (γ : F[X] →ₐ[F] L) :
    frakp F L γ ≠ 0 :=
  (frakp_monic γ).ne_zero

theorem frakp_natDegree_pos [FiniteDimensional F L] (γ : F[X] →ₐ[F] L) :
    0 < (frakp F L γ).natDegree :=
  minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (γ Polynomial.X))

theorem gamma_eq_aeval (γ : F[X] →ₐ[F] L) :
    γ = Polynomial.aeval (γ Polynomial.X) :=
  Polynomial.algHom_ext (by simp)

theorem ker_gamma_eq_span_frakp (γ : F[X] →ₐ[F] L) :
    RingHom.ker γ.toRingHom = Ideal.span {frakp F L γ} := by
  rw [frakp]
  conv_lhs => rw [gamma_eq_aeval γ]
  exact minpoly.ker_aeval_eq_span_minpoly (A := F) (x := γ Polynomial.X)

theorem frakp_aeval_zero (γ : F[X] →ₐ[F] L) :
    γ (frakp F L γ) = 0 := by
  have h := congrArg (fun f : F[X] →ₐ[F] L => f (minpoly F (γ Polynomial.X))) (gamma_eq_aeval γ)
  rw [frakp, h]
  exact minpoly.aeval F (γ Polynomial.X)

/-- `m = deg 𝔭` divides `n = [L : F]` (`main.tex:282`). -/
theorem frakp_natDegree_dvd_finrank [FiniteDimensional F L] (γ : F[X] →ₐ[F] L) :
    (frakp F L γ).natDegree ∣ Module.finrank F L := by
  have hint : IsIntegral F (γ Polynomial.X) := Algebra.IsIntegral.isIntegral _
  have hdim : Module.finrank F (IntermediateField.adjoin F {γ Polynomial.X}) =
      (frakp F L γ).natDegree :=
    IntermediateField.adjoin.finrank hint
  rw [← hdim]
  exact ⟨Module.finrank (IntermediateField.adjoin F {γ Polynomial.X}) L,
    (Module.finrank_mul_finrank F (IntermediateField.adjoin F {γ Polynomial.X}) L).symm⟩

end CharacteristicIdeal

section DrinfeldModuleDef

/-- **Definition 1** (`main.tex:300-307`): A Drinfeld `F[X]`-module of rank `r ≥ 1` over `(L, γ)`
is an `F`-algebra homomorphism `φ : F[X] →ₐ[F] L{τ}` such that
`φ_x = γ_x + Δ_1 τ + ⋯ + Δ_r τ^r` with `Δ_r ≠ 0`. -/
@[ext]
structure DrinfeldModule (F L : Type*) [Field F] [Fintype F] [Field L] [Algebra F L]
    (γ : F[X] →ₐ[F] L) (r : ℕ) where
  /-- The defining `F`-algebra homomorphism `φ : F[X] → L{τ}`. -/
  toAlgHom : F[X] →ₐ[F] SkewRing F L
  /-- The rank `r` is strictly positive. -/
  rank_pos : 0 < r
  /-- Constant coefficient of `φ_x` equals `γ_x`. -/
  coeff_zero_X : (toAlgHom Polynomial.X).coeff 0 = γ Polynomial.X
  /-- The skew degree of `φ_x` equals the rank `r`. -/
  natDegree_X : skewNatDegree (toAlgHom Polynomial.X) = r

namespace DrinfeldModule

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]
variable {γ : F[X] →ₐ[F] L} {r : ℕ}

/-- The `i`-th defining coefficient `Δ_i ∈ L` of `φ_x`, with `Δ_0 = γ_x` (`main.tex:304, 880`). -/
def coeff (φ : DrinfeldModule F L γ r) (i : ℕ) : L :=
  (φ.toAlgHom Polynomial.X).coeff i

/-- The image `φ_x ∈ L{τ}` of the polynomial indeterminate `x`. -/
def phiX (φ : DrinfeldModule F L γ r) : SkewRing F L :=
  φ.toAlgHom Polynomial.X

theorem phiX_eq (φ : DrinfeldModule F L γ r) : φ.phiX = φ.toAlgHom Polynomial.X := by
  rfl

@[simp]
theorem coeff_zero (φ : DrinfeldModule F L γ r) : φ.coeff 0 = γ Polynomial.X :=
  φ.coeff_zero_X

theorem phiX_natDegree (φ : DrinfeldModule F L γ r) : skewNatDegree φ.phiX = r :=
  φ.natDegree_X

theorem phiX_ne_zero (φ : DrinfeldModule F L γ r) : φ.phiX ≠ 0 := by
  intro h
  have hd := φ.phiX_natDegree
  rw [h, skewNatDegree_zero] at hd
  exact φ.rank_pos.ne hd

theorem leadingCoeff_ne_zero (φ : DrinfeldModule F L γ r) : φ.coeff r ≠ 0 := by
  have h : skewLeadingCoeff φ.phiX ≠ 0 := skewLeadingCoeff_eq_zero.not.mpr φ.phiX_ne_zero
  rw [skewLeadingCoeff, φ.phiX_natDegree] at h
  exact h

theorem coeff_eq_zero_of_gt (φ : DrinfeldModule F L γ r) {i : ℕ} (hi : r < i) :
    φ.coeff i = 0 :=
  coeff_eq_zero_of_skewNatDegree_lt (by rw [φ.natDegree_X]; exact hi)

theorem phiX_eq_sum (φ : DrinfeldModule F L γ r) :
    φ.phiX = ∑ i ∈ Finset.range (r + 1), OreExtension.monomial i (φ.coeff i) := by
  ext k
  rw [OreExtension.finsetSum_coeff]
  by_cases hk : k ≤ r
  · rw [Finset.sum_eq_single k]
    · simp [coeff, phiX]
    · intro i _ hik
      rw [OreExtension.coeff_monomial, ite_eq_right_iff]
      intro h
      exact absurd h hik
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [coeff_eq_zero_of_skewNatDegree_lt (by rw [φ.phiX_natDegree]; omega)]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    have hir : i < r + 1 := Finset.mem_range.mp hi
    rw [OreExtension.coeff_monomial, ite_eq_right_iff]
    intro h
    omega

/-- Construct a rank-`r` Drinfeld module from coefficients `Δ_1, …, Δ_r ∈ L` with `Δ_r ≠ 0`. -/
def ofCoeffs (γ : F[X] →ₐ[F] L) {r : ℕ} (hr : 0 < r) (Δ : Fin r → L)
    (hΔ : Δ ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ ≠ 0) :
    DrinfeldModule F L γ r where
  toAlgHom := Polynomial.aeval
    (OreExtension.C (γ Polynomial.X) +
      ∑ i : Fin r, OreExtension.monomial (i.1 + 1) (Δ i))
  rank_pos := hr
  coeff_zero_X := by
    rw [Polynomial.aeval_X, OreExtension.coeff_add, OreExtension.coeff_C,
      OreExtension.finsetSum_coeff]
    simp [OreExtension.coeff_monomial]
  natDegree_X := by
    rw [Polynomial.aeval_X]
    set p : SkewRing F L := OreExtension.C (γ Polynomial.X) +
      ∑ i : Fin r, OreExtension.monomial (i.1 + 1) (Δ i)
    refine le_antisymm ?_ ?_
    · refine skewNatDegree_le_iff.mpr fun k hk => ?_
      simp only [p, OreExtension.coeff_add, OreExtension.coeff_C, show k ≠ 0 by omega, ↓reduceIte,
        zero_add, OreExtension.finsetSum_coeff]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [OreExtension.coeff_monomial, ite_eq_right_iff]
      intro h
      have hi : i.1 < r := i.2
      omega
    · refine le_skewNatDegree_of_ne_zero ?_
      simp only [p, OreExtension.coeff_add, OreExtension.coeff_C, show r ≠ 0 by omega, ↓reduceIte,
        zero_add, OreExtension.finsetSum_coeff]
      rw [Finset.sum_eq_single ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩]
      · simp only [OreExtension.coeff_monomial, Nat.sub_add_cancel hr, ↓reduceIte]
        exact hΔ
      · intro i _ hi
        rw [OreExtension.coeff_monomial, ite_eq_right_iff]
        intro h
        exact absurd (Fin.ext (show i.1 = r - 1 by omega)) hi
      · intro h; exact absurd (Finset.mem_univ _) h

theorem ofCoeffs_phiX (γ : F[X] →ₐ[F] L) {r : ℕ} (hr : 0 < r) (Δ : Fin r → L)
    (hΔ : Δ ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ ≠ 0) :
    (ofCoeffs γ hr Δ hΔ).phiX =
      OreExtension.C (γ Polynomial.X) +
        ∑ i : Fin r, OreExtension.monomial (i.1 + 1) (Δ i) := by
  simp [ofCoeffs, phiX]

theorem ofCoeffs_coeff_succ (γ : F[X] →ₐ[F] L) {r : ℕ} (hr : 0 < r) (Δ : Fin r → L)
    (hΔ : Δ ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ ≠ 0) (j : Fin r) :
    (ofCoeffs γ hr Δ hΔ).coeff (j.1 + 1) = Δ j := by
  change (ofCoeffs γ hr Δ hΔ).phiX.coeff (j.1 + 1) = Δ j
  rw [ofCoeffs_phiX, OreExtension.coeff_add, OreExtension.coeff_C,
    ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero _)), zero_add,
    OreExtension.finsetSum_coeff, Finset.sum_eq_single j]
  · simp [OreExtension.coeff_monomial]
  · intro i _ hij
    rw [OreExtension.coeff_monomial, ite_eq_right_iff]
    intro h
    exact absurd (Fin.ext (Nat.succ.inj h)) hij
  · intro h; exact absurd (Finset.mem_univ _) h

theorem toAlgHom_coeff_top_ne_zero (φ : DrinfeldModule F L γ r) {p : F[X]} (hp : p ≠ 0) :
    (φ.toAlgHom p).coeff (p.natDegree * r) ≠ 0 := by
  have hmap : φ.toAlgHom p =
      ∑ i ∈ Finset.range (p.natDegree + 1),
        OreExtension.C (algebraMap F L (p.coeff i)) * φ.phiX ^ i := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, ← Polynomial.algebraMap_eq,
      AlgHom.commutes, OreExtension.algebraMap_apply, phiX]
  rw [hmap, OreExtension.finsetSum_coeff, Finset.sum_eq_single p.natDegree]
  · rw [OreExtension.coeff_C_mul]
    have hlc_p : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    have hpow_ne : φ.phiX ^ p.natDegree ≠ 0 := pow_ne_zero _ φ.phiX_ne_zero
    have hpow_deg : skewNatDegree (φ.phiX ^ p.natDegree) = p.natDegree * r := by
      rw [skew_natDegree_pow φ.phiX_ne_zero, φ.phiX_natDegree]
    have hlc_pow : (φ.phiX ^ p.natDegree).coeff (p.natDegree * r) ≠ 0 := by
      rw [← hpow_deg]
      exact skewLeadingCoeff_eq_zero.not.mpr hpow_ne
    exact mul_ne_zero (by simpa using hlc_p) hlc_pow
  · intro i hi hne_i
    have hilt : i < p.natDegree := lt_of_le_of_ne
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne_i
    rw [OreExtension.coeff_C_mul]
    have hpow : skewNatDegree (φ.phiX ^ i) = i * r := by
      rw [skew_natDegree_pow φ.phiX_ne_zero, φ.phiX_natDegree]
    have hlt : i * r < p.natDegree * r := Nat.mul_lt_mul_of_pos_right hilt φ.rank_pos
    rw [coeff_eq_zero_of_skewNatDegree_lt (by rw [hpow]; exact hlt), mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

theorem toAlgHom_injective (φ : DrinfeldModule F L γ r) :
    Function.Injective φ.toAlgHom := by
  intro a b hab
  rw [← sub_eq_zero]
  by_contra hne
  have hsub : φ.toAlgHom (a - b) = 0 := by rw [map_sub, hab, sub_self]
  have hlc := φ.toAlgHom_coeff_top_ne_zero hne
  rw [hsub, OreExtension.coeff_zero] at hlc
  exact hlc rfl

end DrinfeldModule

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

/-- The endomorphism ring `End_L(φ)` of a Drinfeld module `φ`, defined as the centralizer of
`φ_x` in `L{τ}` (`main.tex:334-340`). -/
def DrinfeldEnd {γ : F[X] →ₐ[F] L} {r : ℕ} (φ : DrinfeldModule F L γ r) :
    Subalgebra F (SkewRing F L) :=
  Subalgebra.centralizer F {φ.phiX}

theorem mem_drinfeldEnd_iff_comm_phiX {γ : F[X] →ₐ[F] L} {r : ℕ}
    (φ : DrinfeldModule F L γ r) (u : SkewRing F L) :
    u ∈ DrinfeldEnd φ ↔ u * φ.phiX = φ.phiX * u := by
  simp only [DrinfeldEnd, Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  exact eq_comm

/-- An element `u ∈ L{τ}` lies in `End_L(φ)` if and only if `u φ_a = φ_a u` for all `a ∈ F[X]`
(`main.tex:336-338`). -/
theorem mem_drinfeldEnd_iff {γ : F[X] →ₐ[F] L} {r : ℕ}
    (φ : DrinfeldModule F L γ r) (u : SkewRing F L) :
    u ∈ DrinfeldEnd φ ↔ ∀ a : F[X], u * φ.toAlgHom a = φ.toAlgHom a * u := by
  rw [mem_drinfeldEnd_iff_comm_phiX]
  refine ⟨fun h a => ?_, fun h => h Polynomial.X⟩
  induction a using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, mul_add, add_mul, ihp, ihq]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, ← Polynomial.algebraMap_eq,
      AlgHom.commutes]
    have hpow : u * φ.phiX ^ k = φ.phiX ^ k * u := Commute.pow_right h k
    have hc : u * algebraMap F (SkewRing F L) c = algebraMap F (SkewRing F L) c * u :=
      (Algebra.commutes c u).symm
    calc u * (algebraMap F (SkewRing F L) c * φ.phiX ^ k)
        = (u * algebraMap F (SkewRing F L) c) * φ.phiX ^ k := by rw [mul_assoc]
      _ = algebraMap F (SkewRing F L) c * (u * φ.phiX ^ k) := by rw [hc, mul_assoc]
      _ = algebraMap F (SkewRing F L) c * φ.phiX ^ k * u := by rw [hpow, ← mul_assoc]

/-- The Frobenius endomorphism `τ^n ∈ End_L(φ)` (`main.tex:339-340`). -/
def frobEnd [FiniteDimensional F L] {γ : F[X] →ₐ[F] L} {r : ℕ}
    (φ : DrinfeldModule F L γ r) : DrinfeldEnd φ :=
  ⟨tau ^ Module.finrank F L,
    (mem_drinfeldEnd_iff_comm_phiX φ _).mpr (tau_pow_finrank_comm φ.phiX)⟩

@[simp]
theorem frobEnd_val [FiniteDimensional F L] {γ : F[X] →ₐ[F] L} {r : ℕ}
    (φ : DrinfeldModule F L γ r) :
    (frobEnd φ : SkewRing F L) = tau ^ Module.finrank F L := by
  rfl

end DrinfeldModuleDef

end Papers.arxiv_2302_08611
