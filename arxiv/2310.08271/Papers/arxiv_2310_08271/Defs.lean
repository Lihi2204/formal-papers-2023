module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leilei Yu, Yunghsiang S. Han, Jiasheng
   Yuan, Zhongpei Zhang, "Variant Codes Based on A Special Polynomial Ring and Their Fast
   Computations", arXiv:2310.08271 (v1), https://arxiv.org/abs/2310.08271v1, DOI:
   https://doi.org/10.1109/TCOMM.2024.3383849. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Popcount
public import PaperLib.InformationTheory.Coding.ArrayCode
public import PaperLib.InformationTheory.QuantumCode.CirculantLifting
public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.Combinatorics.Colex
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import TauCeti.RingTheory.AdjoinRoot.Basic

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Data.Nat.BitIndices

/-!
# Polynomial Quotient Rings, Truncated Circulants, and Variant Binary Array Codes

This module formalizes the algebraic carriers, truncated circulant mappings, classical binary array
codes, and variant binary array code families of Yu, Han, Yuan, and Zhang (`arXiv:2310.08271v1`,
Sections II–III and the Vandermonde evaluation sequences of Section V).

## Main declarations

* `Papers.arxiv_2310_08271.allOneStepPoly`, `Papers.arxiv_2310_08271.BasePolyRing`,
  `Papers.arxiv_2310_08271.modBaseRingHom`, `Papers.arxiv_2310_08271.mulShiftLift`:
  the step-geometric polynomial $f_{p,\tau}(x) = \sum_{k=0}^{p-1} x^{k\tau} \in \mathbb{F}_2[x]$,
  the quotient ring $\mathbb{R}_{p,\tau} = \mathbb{F}_2[x]/\langle f_{p,\tau}(x)\rangle$, and
  canonical homomorphisms connecting $\mathbb{R}_{p,\tau}$ with `TauCeti.BinaryCyclicRing (p * τ)`.
* `Papers.arxiv_2310_08271.auxToPoly`, `Papers.arxiv_2310_08271.basePolyRingEquivFin`:
  canonical degree-bounded polynomial representative in $\mathbb{F}_2[x]$ of elements of
  `TauCeti.BinaryCyclicRing m` and coordinate isomorphism
  `BasePolyRing p τ ≃ₗ[ZMod 2] (Fin ((p - 1) * τ) → ZMod 2)`.
* `Papers.arxiv_2310_08271.truncCirculant`, `Papers.arxiv_2310_08271.blockTruncCirculant`:
  the truncated circulant map $\mathcal{A}_{i,j}$ and block mapping $\mathcal{T}_{\ell_0,\ell_1,m}$.
* `Papers.arxiv_2310_08271.ringCheckedCode`, `Papers.arxiv_2310_08271.IsMDSRingCode`,
  `Papers.arxiv_2310_08271.ringCodeToArrayCode`,
  `Papers.arxiv_2310_08271.isMDSRingCode_ringCheckedCode_iff_isUnit_det`:
  parity-check codes over $\mathbb{R}_{p,\tau}$, their binary array realizations, and the exact
  equivalence between the MDS property and invertibility of all $r \times r$ minors.
* `Papers.arxiv_2310_08271.brCode`, `Papers.arxiv_2310_08271.ipCode`,
  `Papers.arxiv_2310_08271.shortenedIPCode`, `Papers.arxiv_2310_08271.genRDPCode`:
  classical Blaum–Roth, Independent-Parity, shortened IP, and generalized RDP binary array codes.
* `Papers.arxiv_2310_08271.etbrCode`, `Papers.arxiv_2310_08271.esipCode`,
  `Papers.arxiv_2310_08271.vetbrCode`, `Papers.arxiv_2310_08271.vesipCode`:
  extended codes over $\mathbb{R}_{p,\tau}$ and their binary variant array codes V-ETBR and V-ESIP.
* `Papers.arxiv_2310_08271.binarySubsetPoly`, `Papers.arxiv_2310_08271.vandermondeAuxMatrix`,
  `Papers.arxiv_2310_08271.vandermondeETBRMatrix`,
  `Papers.arxiv_2310_08271.vandermondeESIP4Matrix`:
  subset-sum evaluation polynomials and Vandermonde parity-check matrices over $\mathbb{R}$.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2310.08271v1`):
  `\label{eq:11}`,
  `\label{def:2}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_08271

open Finset Polynomial
open scoped Matrix

/-! ### Step-geometric polynomials and binary polynomial quotient rings -/

/-- The step-geometric polynomial $f_{p,\tau}(x) = \sum_{k=0}^{p-1} x^{k\tau} \in \mathbb{F}_2[x]$
defining the quotient ring $\mathbb{R}_{p,\tau}$. -/
noncomputable def allOneStepPoly (p τ : ℕ) : (ZMod 2)[X] :=
  ∑ k ∈ Finset.range p, X ^ (k * τ)

/-- Defining formula for `allOneStepPoly`. -/
theorem allOneStepPoly_def (p τ : ℕ) :
    allOneStepPoly p τ = ∑ k ∈ Finset.range p, X ^ (k * τ) := by rfl

@[simp]
theorem allOneStepPoly_zero_left (τ : ℕ) : allOneStepPoly 0 τ = 0 := by
  simp [allOneStepPoly_def]

@[simp]
theorem allOneStepPoly_one_left (τ : ℕ) : allOneStepPoly 1 τ = 1 := by
  simp [allOneStepPoly_def]

/-- Recurrence $f_{p+1,\tau}(x) = f_{p,\tau}(x) + x^{p\tau}$. -/
theorem allOneStepPoly_succ (p τ : ℕ) :
    allOneStepPoly (p + 1) τ = allOneStepPoly p τ + X ^ (p * τ) := by
  rw [allOneStepPoly_def, Finset.sum_range_succ, ← allOneStepPoly_def]

/-- Factorization identity $(x^\tau + 1) f_{p,\tau}(x) = x^{p\tau} + 1$ over $\mathbb{F}_2[x]$. -/
theorem mul_allOneStepPoly (p τ : ℕ) :
    (X ^ τ + 1 : (ZMod 2)[X]) * allOneStepPoly p τ = X ^ (p * τ) + 1 := by
  induction p with
  | zero =>
    simp [CharTwo.add_self_eq_zero]
  | succ p ih =>
    rw [allOneStepPoly_succ, mul_add, ih]
    have hpow : (X ^ τ + 1 : (ZMod 2)[X]) * X ^ (p * τ) = X ^ ((p + 1) * τ) + X ^ (p * τ) := by
      rw [add_mul, one_mul, ← pow_add, add_comm τ (p * τ), Nat.succ_mul]
    rw [hpow]
    calc
      (X ^ (p * τ) + 1 : (ZMod 2)[X]) + (X ^ ((p + 1) * τ) + X ^ (p * τ))
          = X ^ ((p + 1) * τ) + 1 + (X ^ (p * τ) + X ^ (p * τ)) := by ring
      _ = X ^ ((p + 1) * τ) + 1 := by rw [CharTwo.add_self_eq_zero, add_zero]

/-- Frobenius identity $f_{p, 2^s}(x) = f_{p, 1}(x)^{2^s}$ over $\mathbb{F}_2[x]$. -/
theorem allOneStepPoly_two_pow (p s : ℕ) :
    allOneStepPoly p (2 ^ s) = allOneStepPoly p 1 ^ (2 ^ s) := by
  induction p with
  | zero =>
    rw [allOneStepPoly_zero_left, allOneStepPoly_zero_left, zero_pow ( Nat.pos_iff_ne_zero.mp
      (Nat.two_pow_pos s))]
  | succ p ih =>
    rw [allOneStepPoly_succ, allOneStepPoly_succ, add_pow_char_pow _ _ 2, ih, mul_one, ← pow_mul]

/-- Degree of $f_{p,\tau}(x)$ for $p \ge 1$ and $\tau \ge 1$. -/
theorem degree_allOneStepPoly {p τ : ℕ} (hp : 0 < p) (hτ : 0 < τ) :
    (allOneStepPoly p τ).degree = (((p - 1) * τ : ℕ) : WithBot ℕ) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  simp only [Nat.succ_sub_one]
  induction q with
  | zero =>
    simp [allOneStepPoly_one_left]
  | succ q ih =>
    rw [allOneStepPoly_succ]
    have hlt : (allOneStepPoly (q + 1) τ).degree < (X ^ ((q + 1) * τ) : (ZMod 2)[X]).degree := by
      rw [ih (Nat.succ_pos q), degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self q) hτ)
    rw [degree_add_eq_right_of_degree_lt hlt, degree_X_pow]

/-- Natural degree of $f_{p,\tau}(x)$ for $p \ge 1$. -/
@[simp]
theorem natDegree_allOneStepPoly {p τ : ℕ} (hp : 0 < p) :
    (allOneStepPoly p τ).natDegree = (p - 1) * τ := by
  rcases Nat.eq_zero_or_pos τ with rfl | hτ
  · simp only [mul_zero]
    rw [allOneStepPoly_def]
    simp only [mul_zero, pow_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact natDegree_natCast p
  · exact natDegree_eq_of_degree_eq_some (degree_allOneStepPoly hp hτ)

/-- For $p \ge 1$ and $\tau \ge 1$, $f_{p,\tau}(x)$ is monic. -/
theorem monic_allOneStepPoly {p τ : ℕ} (hp : 0 < p) (hτ : 0 < τ) :
    (allOneStepPoly p τ).Monic := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  induction q with
  | zero =>
    simp [allOneStepPoly_one_left]
  | succ q _ =>
    rw [allOneStepPoly_succ, add_comm]
    refine (monic_X_pow ((q + 1) * τ)).add_of_left ?_
    rw [degree_allOneStepPoly (Nat.succ_pos q) hτ, degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self q) hτ)

/-- For $p \ge 1$ and $\tau \ge 1$, $f_{p,\tau}(x) \ne 0$. -/
theorem allOneStepPoly_ne_zero {p τ : ℕ} (hp : 0 < p) (hτ : 0 < τ) :
    allOneStepPoly p τ ≠ 0 :=
  (monic_allOneStepPoly hp hτ).ne_zero

/-- Evaluation of $f_{p,\tau}(x)$ at $0$ is $1$ when $p \ge 1$ and $\tau \ge 1$. -/
theorem eval_zero_allOneStepPoly {p τ : ℕ} (hp : 0 < p) (hτ : 0 < τ) :
    (allOneStepPoly p τ).eval 0 = 1 := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  induction q with
  | zero =>
    simp [allOneStepPoly_one_left]
  | succ q ih =>
    rw [allOneStepPoly_succ, eval_add, ih (Nat.succ_pos q), eval_pow, eval_X,
      zero_pow (Nat.mul_ne_zero (Nat.succ_ne_zero _) hτ.ne'), add_zero]

/-- Evaluation of $f_{p,\tau}(x)$ at $1$ equals $(p : \mathbb{F}_2)$. -/
theorem eval_one_allOneStepPoly (p τ : ℕ) :
    (allOneStepPoly p τ).eval 1 = (p : ZMod 2) := by
  induction p with
  | zero =>
    simp
  | succ p ih =>
    rw [allOneStepPoly_succ, eval_add, ih, eval_pow, eval_X, one_pow, Nat.cast_add, Nat.cast_one]

/-- When $p$ is odd, $x^\tau + 1$ and $f_{p,\tau}(x)$ are coprime in $\mathbb{F}_2[x]$. -/
theorem isCoprime_X_pow_add_one_allOneStepPoly {p : ℕ} (hp : Odd p) (τ : ℕ) :
    IsCoprime (X ^ τ + 1 : (ZMod 2)[X]) (allOneStepPoly p τ) := by
  have hdvd : (X ^ τ + 1 : (ZMod 2)[X]) ∣ allOneStepPoly p τ - (p : (ZMod 2)[X]) := by
    have h1 : (-1 : (ZMod 2)[X]) = 1 := CharTwo.neg_eq _
    have hsub : (X ^ τ + 1 : (ZMod 2)[X]) = X ^ τ - 1 := by rw [sub_eq_add_neg, h1]
    rw [hsub, allOneStepPoly_def]
    have hsum : (∑ k ∈ Finset.range p, X ^ (k * τ) : (ZMod 2)[X]) - (p : (ZMod 2)[X]) =
        ∑ k ∈ Finset.range p, ((X ^ τ) ^ k - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← pow_mul, mul_comm]
    rw [hsum]
    refine Finset.dvd_sum fun k _ ↦ ?_
    simpa using sub_dvd_pow_sub_pow (X ^ τ : (ZMod 2)[X]) 1 k
  obtain ⟨m, rfl⟩ := hp
  have hp1 : (((2 * m + 1 : ℕ) : (ZMod 2)[X])) = 1 := by
    push_cast
    have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero (ZMod 2)[X] 2
    rw [h2, zero_mul, zero_add]
  rw [hp1] at hdvd
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨-q, 1, ?_⟩
  linear_combination hq

/-- In `(ZMod 2)[X]`, the only unit is `1`. -/
theorem isUnit_poly_zmod_two_iff {f : (ZMod 2)[X]} : IsUnit f ↔ f = 1 := by
  rw [Polynomial.isUnit_iff]
  constructor
  · rintro ⟨c, hc, hcf⟩
    have hc1 : c = 1 := by
      fin_cases c
      · exact absurd hc not_isUnit_zero
      · rfl
    rw [← hcf, hc1, map_one]
  · rintro rfl
    exact ⟨1, isUnit_one, map_one _⟩

/-- Associated polynomials over `ZMod 2` are equal. -/
theorem associated_poly_zmod_two_iff {f g : (ZMod 2)[X]} : Associated f g ↔ f = g := by
  constructor
  · rintro ⟨u, rfl⟩
    have hu : (u : (ZMod 2)[X]) = 1 := isUnit_poly_zmod_two_iff.mp u.isUnit
    rw [hu, mul_one]
  · rintro rfl
    exact Associated.refl f

/-- Every polynomial over `ZMod 2` is normalized. -/
theorem normalize_poly_zmod_two (f : (ZMod 2)[X]) : normalize f = f :=
  associated_poly_zmod_two_iff.mp (normalize_associated f)

/-- Two polynomials over `ZMod 2` are coprime if and only if their `gcd` equals `1`. -/
theorem isCoprime_iff_gcd_eq_one_zmod_two {f g : (ZMod 2)[X]} :
    IsCoprime f g ↔ gcd f g = 1 := by
  rw [← EuclideanDomain.gcd_isUnit_iff, isUnit_poly_zmod_two_iff]
  have hassoc : Associated (EuclideanDomain.gcd f g) (gcd f g) :=
    associated_of_dvd_dvd
      (dvd_gcd (EuclideanDomain.gcd_dvd_left f g) (EuclideanDomain.gcd_dvd_right f g))
      (EuclideanDomain.dvd_gcd (gcd_dvd_left f g) (gcd_dvd_right f g))
  rw [associated_poly_zmod_two_iff.mp hassoc]

/-- Characterization of `gcd f g = d` in `(ZMod 2)[X]` by mutual divisibility. -/
theorem gcd_eq_iff_dvd_zmod_two {f g d : (ZMod 2)[X]} :
    gcd f g = d ↔ d ∣ f ∧ d ∣ g ∧ ∀ e : (ZMod 2)[X], e ∣ f → e ∣ g → e ∣ d := by
  constructor
  · rintro rfl
    exact ⟨gcd_dvd_left f g, gcd_dvd_right f g, fun _ ↦ dvd_gcd⟩
  · rintro ⟨hdf, hdg, hmax⟩
    exact associated_poly_zmod_two_iff.mp
      (associated_of_dvd_dvd (hmax _ (gcd_dvd_left f g) (gcd_dvd_right f g)) (dvd_gcd hdf hdg))

/-- When $p$ is odd, $\gcd(x^\tau + 1, f_{p,\tau}(x)) = 1$ in $\mathbb{F}_2[x]$. -/
theorem gcd_X_pow_add_one_allOneStepPoly {p : ℕ} (hp : Odd p) (τ : ℕ) :
    gcd (X ^ τ + 1 : (ZMod 2)[X]) (allOneStepPoly p τ) = 1 :=
  isCoprime_iff_gcd_eq_one_zmod_two.mp (isCoprime_X_pow_add_one_allOneStepPoly hp τ)

/-- The base polynomial quotient ring
$\mathbb{R}_{p,\tau} = \mathbb{F}_2[x]/\langle f_{p,\tau}(x)\rangle$. -/
abbrev BasePolyRing (p τ : ℕ) : Type :=
  (ZMod 2)[X] ⧸ Ideal.span ({allOneStepPoly p τ} : Set (ZMod 2)[X])

/-- Canonical `ZMod 2`-algebra quotient map `(ZMod 2)[X] →ₐ[ZMod 2] BasePolyRing p τ`. -/
noncomputable def basePolyMk (p τ : ℕ) : (ZMod 2)[X] →ₐ[ZMod 2] BasePolyRing p τ :=
  Ideal.Quotient.mkₐ (ZMod 2) (Ideal.span ({allOneStepPoly p τ} : Set (ZMod 2)[X]))

/-- Defining equation for `basePolyMk`. -/
theorem basePolyMk_def (p τ : ℕ) :
    basePolyMk p τ =
      Ideal.Quotient.mkₐ (ZMod 2) (Ideal.span ({allOneStepPoly p τ} : Set (ZMod 2)[X])) := by
  rfl

/-- The canonical generator $x \bmod f_{p,\tau}(x)$ of `BasePolyRing p τ`. -/
noncomputable def basePolyGen (p τ : ℕ) : BasePolyRing p τ :=
  basePolyMk p τ X

/-- Defining equation for `basePolyGen`. -/
theorem basePolyGen_def (p τ : ℕ) : basePolyGen p τ = basePolyMk p τ X := by rfl

@[simp]
theorem basePolyRing_add_self {p τ : ℕ} (z : BasePolyRing p τ) : z + z = 0 := by
  rw [← two_smul ℕ z, ← Nat.cast_smul_eq_nsmul (ZMod 2) 2 z]
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := rfl
  rw [h2, zero_smul]

@[simp]
theorem basePolyRing_neg_eq {p τ : ℕ} (z : BasePolyRing p τ) : -z = z := by
  rw [neg_eq_iff_add_eq_zero, basePolyRing_add_self]

theorem ideal_span_X_pow_le_allOneStepPoly (p τ : ℕ) :
    Ideal.span ({X ^ (p * τ) + 1} : Set (ZMod 2)[X]) ≤
      Ideal.span ({allOneStepPoly p τ} : Set (ZMod 2)[X]) := by
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
  exact ⟨X ^ τ + 1, by rw [← mul_allOneStepPoly p τ, mul_comm]⟩

/-- Canonical quotient reduction algebra homomorphism
$\pi_{p,\tau} : \mathbb{R} = \mathbb{F}_2[x]/\langle x^{p\tau}+1\rangle \to \mathbb{R}_{p,\tau}$. -/
noncomputable def modBaseRingHom (p τ : ℕ) :
    TauCeti.BinaryCyclicRing (p * τ) →ₐ[ZMod 2] BasePolyRing p τ where
  toRingHom := Ideal.Quotient.factor (ideal_span_X_pow_le_allOneStepPoly p τ)
  commutes' _ := rfl

/-- Defining ring homomorphism underlying `modBaseRingHom`. -/
theorem modBaseRingHom_toRingHom (p τ : ℕ) :
    (modBaseRingHom p τ).toRingHom =
      Ideal.Quotient.factor (ideal_span_X_pow_le_allOneStepPoly p τ) := by rfl

@[simp]
theorem modBaseRingHom_mk (p τ : ℕ) (f : (ZMod 2)[X]) :
    modBaseRingHom p τ
        (Ideal.Quotient.mk (Ideal.span ({X ^ (p * τ) + 1} : Set (ZMod 2)[X])) f) =
      basePolyMk p τ f := by rfl

@[simp]
theorem modBaseRingHom_gen (p τ : ℕ) :
    modBaseRingHom p τ (TauCeti.binaryCyclicGen (p * τ)) = basePolyGen p τ := by rfl

@[simp]
theorem basePolyGen_pow_mul (p τ : ℕ) : basePolyGen p τ ^ (p * τ) = 1 := by
  rw [← modBaseRingHom_gen, ← map_pow, TauCeti.binaryCyclicGen_pow_self, map_one]

/-- Canonical `ZMod 2`-linear lifting map $\mathbb{R}_{p,\tau} \to \mathbb{R}$ multiplying any
representative polynomial by $x^\tau + 1$. -/
noncomputable def mulShiftLift (p τ : ℕ) :
    BasePolyRing p τ →ₗ[ZMod 2] TauCeti.BinaryCyclicRing (p * τ) :=
  Submodule.liftQ
    ((Ideal.span ({allOneStepPoly p τ} : Set (ZMod 2)[X])).restrictScalars (ZMod 2))
    ((Ideal.Quotient.mkₐ (ZMod 2)
        (Ideal.span ({X ^ (p * τ) + 1} : Set (ZMod 2)[X]))).toLinearMap.comp
      (LinearMap.mulLeft (ZMod 2) (X ^ τ + 1 : (ZMod 2)[X])))
    (fun f hf ↦ by
      change f ∈ Ideal.span ({allOneStepPoly p τ} : Set (ZMod 2)[X]) at hf
      rw [Ideal.mem_span_singleton] at hf
      obtain ⟨q, rfl⟩ := hf
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply]
      change Ideal.Quotient.mk (Ideal.span ({X ^ (p * τ) + 1} : Set (ZMod 2)[X]))
          ((X ^ τ + 1) * (allOneStepPoly p τ * q)) = 0
      rw [← mul_assoc, mul_allOneStepPoly, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨q, rfl⟩)

@[simp]
theorem mulShiftLift_mk (p τ : ℕ) (g : (ZMod 2)[X]) :
    mulShiftLift p τ (basePolyMk p τ g) =
      Ideal.Quotient.mk (Ideal.span ({X ^ (p * τ) + 1} : Set (ZMod 2)[X]))
        ((X ^ τ + 1) * g) := by rfl

@[simp]
theorem modBaseRingHom_mulShiftLift (p τ : ℕ) (z : BasePolyRing p τ) :
    modBaseRingHom p τ (mulShiftLift p τ z) = basePolyMk p τ (X ^ τ + 1) * z := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
  change modBaseRingHom p τ (mulShiftLift p τ (basePolyMk p τ g)) =
    basePolyMk p τ (X ^ τ + 1) * basePolyMk p τ g
  rw [mulShiftLift_mk, modBaseRingHom_mk, map_mul]

/-- An element `basePolyMk p τ g` is a unit in `BasePolyRing p τ` if and only if `g` is coprime to
$f_{p,\tau}(x)$ in $\mathbb{F}_2[x]$. -/
theorem isUnit_basePolyMk_iff_isCoprime (p τ : ℕ) (g : (ZMod 2)[X]) :
    IsUnit (basePolyMk p τ g) ↔ IsCoprime g (allOneStepPoly p τ) := by
  constructor
  · intro hu
    obtain ⟨u, hu_eq⟩ := isUnit_iff_exists_inv.mp hu
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    have hmem : g * a - 1 ∈ Ideal.span ({allOneStepPoly p τ} : Set (ZMod 2)[X]) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one]
      change basePolyMk p τ g * Ideal.Quotient.mk _ a - 1 = 0
      rw [hu_eq, sub_self]
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨b, hb⟩ := hmem
    refine ⟨a, -b, ?_⟩
    linear_combination hb
  · rintro ⟨a, b, hab⟩
    refine isUnit_iff_exists_inv.mpr ⟨basePolyMk p τ a, ?_⟩
    have hmk : basePolyMk p τ (allOneStepPoly p τ) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span rfl)
    calc
      basePolyMk p τ g * basePolyMk p τ a
          = basePolyMk p τ (a * g + b * allOneStepPoly p τ) -
              basePolyMk p τ b * basePolyMk p τ (allOneStepPoly p τ) := by
            simp only [map_add, map_mul]
            ring
      _ = 1 := by rw [hab, map_one, hmk, mul_zero, sub_zero]

/-- `basePolyMk p τ g` is a unit in `BasePolyRing p τ` if and only if
$\gcd(g, f_{p,\tau}(x)) = 1$. -/
theorem isUnit_basePolyMk_iff_gcd_eq_one (p τ : ℕ) (g : (ZMod 2)[X]) :
    IsUnit (basePolyMk p τ g) ↔ gcd g (allOneStepPoly p τ) = 1 := by
  rw [isUnit_basePolyMk_iff_isCoprime, isCoprime_iff_gcd_eq_one_zmod_two]

/-! ### Canonical degree-bounded lifts from `BinaryCyclicRing m` and `BasePolyRing` coordinates -/

/-- Canonical `ZMod 2`-linear embedding lifting an element $a \in \mathbb{R} =
\mathbb{F}_2[x]/\langle x^m + 1\rangle$ to its unique representative polynomial of degree $< m$ in
$\mathbb{F}_2[x]$. -/
noncomputable def auxToPoly (m : ℕ) [NeZero m] :
    TauCeti.BinaryCyclicRing m →ₗ[ZMod 2] (ZMod 2)[X] where
  toFun a := ∑ i : Fin m, monomial (i : ℕ) (TauCeti.binaryCyclicRingEquivFin m a i)
  map_add' a b := by
    simp only [map_add, Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
      smul_monomial]

/-- Explicit sum formula for `auxToPoly`. -/
theorem auxToPoly_apply (m : ℕ) [NeZero m] (a : TauCeti.BinaryCyclicRing m) :
    auxToPoly m a = ∑ i : Fin m, monomial (i : ℕ) (TauCeti.binaryCyclicRingEquivFin m a i) := by
  rfl

@[simp]
theorem coeff_auxToPoly_of_lt (m : ℕ) [NeZero m] (a : TauCeti.BinaryCyclicRing m) {k : ℕ}
    (hk : k < m) :
    (auxToPoly m a).coeff k = TauCeti.binaryCyclicRingEquivFin m a ⟨k, hk⟩ := by
  rw [auxToPoly_apply, ← Polynomial.lcoeff_apply (R := ZMod 2), map_sum]
  simp only [Polynomial.lcoeff_apply, coeff_monomial]
  rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin m)]
  · simp
  · intro i _ hi
    have hne : (i : ℕ) ≠ k := fun h ↦ hi (Fin.ext h)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ (⟨k, hk⟩ : Fin m)) hmem

@[simp]
theorem coeff_auxToPoly_of_ge (m : ℕ) [NeZero m] (a : TauCeti.BinaryCyclicRing m) {k : ℕ}
    (hk : m ≤ k) :
    (auxToPoly m a).coeff k = 0 := by
  rw [auxToPoly_apply, ← Polynomial.lcoeff_apply (R := ZMod 2), map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hne : (i : ℕ) ≠ k := ne_of_lt (lt_of_lt_of_le i.2 hk)
  simp [Polynomial.lcoeff_apply, coeff_monomial, hne]

theorem degree_auxToPoly_lt (m : ℕ) [NeZero m] (a : TauCeti.BinaryCyclicRing m) :
    (auxToPoly m a).degree < (m : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro k hk
  exact coeff_auxToPoly_of_ge m a hk

theorem natDegree_auxToPoly_lt (m : ℕ) [NeZero m] (a : TauCeti.BinaryCyclicRing m) :
    (auxToPoly m a).natDegree < m := by
  by_cases ha : auxToPoly m a = 0
  · rw [ha, natDegree_zero]
    exact NeZero.pos m
  · exact (natDegree_lt_iff_degree_lt ha).mpr (degree_auxToPoly_lt m a)

/-- `auxToPoly m` is injective. -/
theorem auxToPoly_injective (m : ℕ) [NeZero m] : Function.Injective (auxToPoly m) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  apply (TauCeti.binaryCyclicRingEquivFin m).injective
  ext i
  have hc := coeff_auxToPoly_of_lt m a i.2
  rw [ha, coeff_zero] at hc
  rw [← hc, map_zero, Pi.zero_apply]

@[simp]
theorem auxToPoly_eq_zero_iff (m : ℕ) [NeZero m] {a : TauCeti.BinaryCyclicRing m} :
    auxToPoly m a = 0 ↔ a = 0 :=
  ⟨fun h ↦ auxToPoly_injective m (h.trans (map_zero _).symm), fun h ↦ by rw [h, map_zero]⟩

@[simp]
theorem mk_auxToPoly (m : ℕ) [NeZero m] (a : TauCeti.BinaryCyclicRing m) :
    Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) (auxToPoly m a) = a := by
  conv_rhs => rw [TauCeti.eq_sum_binaryCyclicRingEquivFin a]
  rw [auxToPoly_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change Ideal.Quotient.mkₐ (ZMod 2) _ (monomial (i : ℕ) _) = _
  rw [← smul_X_eq_monomial, map_smul, map_pow]
  rfl

/-- Uniqueness of `auxToPoly`: any polynomial of degree `< m` is recovered from its quotient class
in `BinaryCyclicRing m`. -/
theorem auxToPoly_mk_of_degree_lt (m : ℕ) [NeZero m] {f : (ZMod 2)[X]}
    (hf : f.degree < (m : WithBot ℕ)) :
    auxToPoly m (Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) f) = f := by
  set a := Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) f
  have hmem : auxToPoly m a - f ∈ Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X]) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, mk_auxToPoly, sub_self]
  rw [Ideal.mem_span_singleton] at hmem
  obtain ⟨q, hq⟩ := hmem
  by_cases hq0 : q = 0
  · rw [hq0, mul_zero, sub_eq_zero] at hq
    exact hq
  · exfalso
    have hdeg1 : (auxToPoly m a - f).degree < (m : WithBot ℕ) :=
      lt_of_le_of_lt (degree_sub_le _ _) (max_lt (degree_auxToPoly_lt m a) hf)
    have hdegX : (X ^ m + 1 : (ZMod 2)[X]).degree = (m : WithBot ℕ) := by
      rw [degree_add_eq_left_of_degree_lt]
      · exact degree_X_pow m
      · rw [degree_one, degree_X_pow]
        exact Nat.cast_pos.mpr (NeZero.pos m)
    rw [hq, degree_mul, hdegX, degree_eq_natDegree hq0, ← Nat.cast_add] at hdeg1
    have hlt : m + q.natDegree < m := WithBot.coe_lt_coe.mp hdeg1
    omega

@[simp]
theorem auxToPoly_one (m : ℕ) (hm : 1 < m) :
    have : NeZero m := ⟨by omega⟩
    auxToPoly m 1 = 1 := by
  let _ : NeZero m := ⟨by omega⟩
  change auxToPoly m (Ideal.Quotient.mk _ 1) = 1
  refine auxToPoly_mk_of_degree_lt m ?_
  rw [degree_one]
  exact Nat.cast_pos.mpr (by omega)

@[simp]
theorem modBaseRingHom_eq_mk_auxToPoly (p τ : ℕ) [NeZero (p * τ)]
    (a : TauCeti.BinaryCyclicRing (p * τ)) :
    modBaseRingHom p τ a = basePolyMk p τ (auxToPoly (p * τ) a) := by
  conv_lhs => rw [← mk_auxToPoly (p * τ) a]
  rfl

/-- Canonical `ZMod 2`-linear equivalence identifying `BasePolyRing p τ` with coordinate vectors
`Fin ((p - 1) * τ) → ZMod 2` for $p \ge 1$ and $\tau \ge 1$. -/
noncomputable def basePolyRingEquivFin {p τ : ℕ} (hp : 0 < p) (hτ : 0 < τ) :
    BasePolyRing p τ ≃ₗ[ZMod 2] (Fin ((p - 1) * τ) → ZMod 2) :=
  let hmon := monic_allOneStepPoly hp hτ
  let pb := AdjoinRoot.powerBasis' hmon
  have hdim : pb.dim = (p - 1) * τ := by
    rw [AdjoinRoot.powerBasis'_dim, natDegree_allOneStepPoly hp]
  (Polynomial.quotientSpanEquivAdjoinRoot (allOneStepPoly p τ)).trans
    (pb.basis.equivFun.trans (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hdim.symm)))

/-- Defining equivalence underlying `basePolyRingEquivFin`. -/
theorem basePolyRingEquivFin_def {p τ : ℕ} (hp : 0 < p) (hτ : 0 < τ) :
    basePolyRingEquivFin hp hτ =
      (Polynomial.quotientSpanEquivAdjoinRoot (allOneStepPoly p τ)).trans
        ((AdjoinRoot.powerBasis' (monic_allOneStepPoly hp hτ)).basis.equivFun.trans
          (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
            (finCongr (by rw [AdjoinRoot.powerBasis'_dim, natDegree_allOneStepPoly hp])))) := by
  rfl

/-- For $p \ge 1$ and $\tau \ge 1$, `BasePolyRing p τ` is finite. -/
theorem finite_basePolyRing {p τ : ℕ} (hp : 0 < p) (hτ : 0 < τ) :
    Finite (BasePolyRing p τ) :=
  Finite.of_equiv _ (basePolyRingEquivFin hp hτ).symm.toEquiv

/-! ### Truncated circulants $\mathcal{A}_{i,j}$ and block map $\mathcal{T}_{\ell_0,\ell_1,m}$ -/

/-- The truncated circulant `ZMod 2`-linear map
$\mathcal{A}_{i,j} : \mathbb{R} \to \mathbb{F}_2^{(m-i)\times (m-j)}$ obtained by deleting the last
$i$ rows and last $j$ columns of the $m \times m$ circulant matrix `TauCeti.circLift m a`. -/
noncomputable def truncCirculant (m i j : ℕ) :
    TauCeti.BinaryCyclicRing m →ₗ[ZMod 2] Matrix (Fin (m - i)) (Fin (m - j)) (ZMod 2) where
  toFun a := Matrix.of fun r c ↦
    TauCeti.circLift m a ⟨r.1, lt_of_lt_of_le r.2 (Nat.sub_le m i)⟩
      ⟨c.1, lt_of_lt_of_le c.2 (Nat.sub_le m j)⟩
  map_add' a b := by
    ext r c
    simp [map_add]
  map_smul' k a := by
    ext r c
    simp [map_smul]

/-- Entrywise evaluation of `truncCirculant` via `TauCeti.circLift`. -/
@[simp, grind =]
theorem truncCirculant_apply (m i j : ℕ) (a : TauCeti.BinaryCyclicRing m)
    (r : Fin (m - i)) (c : Fin (m - j)) :
    truncCirculant m i j a r c =
      TauCeti.circLift m a ⟨r.1, lt_of_lt_of_le r.2 (Nat.sub_le m i)⟩
        ⟨c.1, lt_of_lt_of_le c.2 (Nat.sub_le m j)⟩ := by rfl

/-- At $(i, j) = (0, 0)$, `truncCirculant m 0 0` coincides with the algebra homomorphism
`TauCeti.circLift m`. -/
theorem truncCirculant_zero_zero (m : ℕ) (a : TauCeti.BinaryCyclicRing m) :
    truncCirculant m 0 0 a = TauCeti.circLift m a := by
  ext r c
  rfl

/-- $\mathcal{A}_{0,0}$ is injective on $\mathbb{R}$ (`m ≠ 0`), hence an isomorphism onto its
image of $m \times m$ binary circulant matrices. -/
theorem truncCirculant_zero_zero_injective (m : ℕ) [NeZero m] :
    Function.Injective (truncCirculant m 0 0) := by
  intro a b h
  rw [truncCirculant_zero_zero, truncCirculant_zero_zero] at h
  exact TauCeti.circLift_injective m h

/-- $\mathcal{A}_{0,0}$ preserves multiplication:
$\mathcal{A}_{0,0}(a \cdot b) = \mathcal{A}_{0,0}(a) \cdot \mathcal{A}_{0,0}(b)$. -/
theorem truncCirculant_zero_zero_mul (m : ℕ) (a b : TauCeti.BinaryCyclicRing m) :
    truncCirculant m 0 0 (a * b) = truncCirculant m 0 0 a * truncCirculant m 0 0 b := by
  simp only [truncCirculant_zero_zero, map_mul]

/-- Left row-truncation compatibility:
$\mathcal{A}_{i, 0}(a \cdot b) = \mathcal{A}_{i, 0}(a) \cdot \mathcal{A}_{0, 0}(b)$. -/
theorem truncCirculant_left_mul (m i : ℕ) (a b : TauCeti.BinaryCyclicRing m) :
    truncCirculant m i 0 (a * b) = truncCirculant m i 0 a * truncCirculant m 0 0 b := by
  ext r c
  simp only [truncCirculant_apply, map_mul, Matrix.mul_apply]
  rfl

/-- Diagonal truncation of `1` gives the $(m - i) \times (m - i)$ identity matrix:
$\mathcal{A}_{i,i}(1) = I_{m-i}$. -/
@[simp]
theorem truncCirculant_diag_one (m i : ℕ) :
    truncCirculant m i i 1 = (1 : Matrix (Fin (m - i)) (Fin (m - i)) (ZMod 2)) := by
  ext r c
  simp [truncCirculant_apply, Matrix.one_apply, Fin.ext_iff]

/-- Explicit modular-index entry formula for $\mathcal{A}_{i,j}(a)$: the
$(r, c)$-entry equals coefficient $(m + c - r) \bmod m$ of $a$. -/
theorem truncCirculant_apply_coeff (m i j : ℕ) [NeZero m]
    (a : TauCeti.BinaryCyclicRing m) (r : Fin (m - i)) (c : Fin (m - j)) :
    truncCirculant m i j a r c =
      TauCeti.binaryCyclicRingEquivFin m a
        ⟨(m + c.1 - r.1) % m, Nat.mod_lt _ (NeZero.pos m)⟩ := by
  rw [truncCirculant_apply]
  conv_lhs => rw [TauCeti.eq_sum_binaryCyclicRingEquivFin a, TauCeti.circLift_sum_fin]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, TauCeti.circPermMatrix_apply]
  set s₀ : Fin m := ⟨(m + c.1 - r.1) % m, Nat.mod_lt _ (NeZero.pos m)⟩
  have hrc : r.1 < m := lt_of_lt_of_le r.2 (Nat.sub_le m i)
  have hcc : c.1 < m := lt_of_lt_of_le c.2 (Nat.sub_le m j)
  rw [Finset.sum_eq_single s₀]
  · have hmod : c.1 % m = (r.1 + s₀.1) % m := by
      dsimp only [s₀]
      rw [Nat.add_mod_mod, show r.1 + (m + c.1 - r.1) = m + c.1 by omega, Nat.add_mod_left]
    simp [hmod]
  · intro s _ hs
    have hne : c.1 % m ≠ (r.1 + s.1) % m := by
      intro heq
      apply hs
      ext
      dsimp only [s₀]
      rw [Nat.mod_eq_of_lt hcc] at heq
      by_cases hlt : r.1 + s.1 < m
      · rw [Nat.mod_eq_of_lt hlt] at heq
        have hval : m + c.1 - r.1 = m + s.1 := by omega
        rw [hval, Nat.add_mod_left, Nat.mod_eq_of_lt s.2]
      · have hsub_lt : r.1 + s.1 - m < m := by omega
        have heq_mod : (r.1 + s.1) % m = r.1 + s.1 - m := by
          conv_lhs => rw [show r.1 + s.1 = m + (r.1 + s.1 - m) by omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt hsub_lt]
        rw [heq_mod] at heq
        have hval : m + c.1 - r.1 = s.1 := by omega
        rw [hval, Nat.mod_eq_of_lt s.2]
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ s₀) hmem

/-- The block truncated circulant `ZMod 2`-linear map
$\mathcal{T}_{\ell_0,\ell_1,m} : M_{\ell_0 \times \ell_1}(\mathbb{R}) \to
M_{\ell_0(m-\tau) \times \ell_1(m-\tau)}(\mathbb{F}_2)$. -/
noncomputable def blockTruncCirculant (ℓ₀ ℓ₁ m τ : ℕ) :
    Matrix (Fin ℓ₀) (Fin ℓ₁) (TauCeti.BinaryCyclicRing m) →ₗ[ZMod 2]
      Matrix (Fin ℓ₀ × Fin (m - τ)) (Fin ℓ₁ × Fin (m - τ)) (ZMod 2) where
  toFun B := Matrix.of fun p q ↦ truncCirculant m τ τ (B p.1 q.1) p.2 q.2
  map_add' A B := by
    ext p q
    simp [map_add]
  map_smul' c B := by
    ext p q
    simp [map_smul]

/-- Entrywise evaluation of `blockTruncCirculant`. -/
@[simp, grind =]
theorem blockTruncCirculant_apply (ℓ₀ ℓ₁ m τ : ℕ)
    (B : Matrix (Fin ℓ₀) (Fin ℓ₁) (TauCeti.BinaryCyclicRing m))
    (p : Fin ℓ₀ × Fin (m - τ)) (q : Fin ℓ₁ × Fin (m - τ)) :
    blockTruncCirculant ℓ₀ ℓ₁ m τ B p q = truncCirculant m τ τ (B p.1 q.1) p.2 q.2 := by rfl

@[simp]
theorem blockTruncCirculant_one (ℓ m τ : ℕ) :
    blockTruncCirculant ℓ ℓ m τ (1 : Matrix (Fin ℓ) (Fin ℓ) (TauCeti.BinaryCyclicRing m)) = 1 := by
  ext ⟨i, u⟩ ⟨j, v⟩
  by_cases hij : i = j
  · subst hij
    simp [Matrix.one_apply, Fin.ext_iff]
  · simp [hij]

/-- Block-submatrix compatibility for `blockTruncCirculant`. -/
theorem blockTruncCirculant_submatrix {ℓ₀ ℓ₁ ℓ₀' ℓ₁' m τ : ℕ}
    (B : Matrix (Fin ℓ₀) (Fin ℓ₁) (TauCeti.BinaryCyclicRing m))
    (f : Fin ℓ₀' → Fin ℓ₀) (g : Fin ℓ₁' → Fin ℓ₁) :
    blockTruncCirculant ℓ₀' ℓ₁' m τ (B.submatrix f g) =
      (blockTruncCirculant ℓ₀ ℓ₁ m τ B).submatrix (Prod.map f id) (Prod.map g id) := by
  ext ⟨i, u⟩ ⟨j, v⟩
  simp [blockTruncCirculant_apply]

/-! ### Codes over $\mathbb{R}_{p,\tau}$, MDS characterizations, and binary array realizations -/

/-- Linear code over $\mathbb{R}_{p,\tau}$ defined as the right kernel of a parity-check matrix
$H \in M_{r \times N}(\mathbb{R}_{p,\tau})$. -/
noncomputable def ringCheckedCode {p τ r N : ℕ}
    (H : Matrix (Fin r) (Fin N) (BasePolyRing p τ)) :
    Submodule (BasePolyRing p τ) (Fin N → BasePolyRing p τ) :=
  LinearMap.ker H.mulVecLin

/-- Defining formula for `ringCheckedCode`. -/
theorem ringCheckedCode_def {p τ r N : ℕ}
    (H : Matrix (Fin r) (Fin N) (BasePolyRing p τ)) :
    ringCheckedCode H = LinearMap.ker H.mulVecLin := by rfl

/-- Membership in `ringCheckedCode H` holds iff `H *ᵥ c = 0`. -/
@[simp, grind =]
theorem mem_ringCheckedCode_iff {p τ r N : ℕ}
    {H : Matrix (Fin r) (Fin N) (BasePolyRing p τ)} {c : Fin N → BasePolyRing p τ} :
    c ∈ ringCheckedCode H ↔ H *ᵥ c = 0 := by rfl

/-- A submodule code $C \le (ν \to R)$ over a commutative semiring $R$ is an $(n, k)$ **MDS code**
if $k \le |ν|$ and restriction to every $k$-subset $s \subseteq ν$ is bijective onto $s \to R$. -/
def IsMDSRingCode {R ν : Type*} [CommSemiring R] [Fintype ν]
    (C : Submodule R (ν → R)) (k : ℕ) : Prop :=
  k ≤ Fintype.card ν ∧
    ∀ s : Set ν, s.ncard = k → Function.Bijective (fun c : C ↦ fun i : s ↦ c.1 i)

/-- Defining conjunction for `IsMDSRingCode`. -/
theorem isMDSRingCode_def {R ν : Type*} [CommSemiring R] [Fintype ν]
    (C : Submodule R (ν → R)) (k : ℕ) :
    IsMDSRingCode C k ↔
      k ≤ Fintype.card ν ∧
        ∀ s : Set ν, s.ncard = k → Function.Bijective (fun c : C ↦ fun i : s ↦ c.1 i) := by rfl

/-- Canonical `ZMod 2`-linear isomorphism between coordinate words `Fin N → BasePolyRing p τ` and
binary arrays `Fin N → Fin ((p - 1) * τ) → ZMod 2`. -/
noncomputable def ringWordToArrayEquiv {p τ : ℕ} (hp : 0 < p) (hτ : 0 < τ) (N : ℕ) :
    (Fin N → BasePolyRing p τ) ≃ₗ[ZMod 2] (Fin N → Fin ((p - 1) * τ) → ZMod 2) :=
  LinearEquiv.piCongrRight fun _ ↦ basePolyRingEquivFin hp hτ

@[simp, grind =]
theorem ringWordToArrayEquiv_apply {p τ : ℕ} (hp : 0 < p) (hτ : 0 < τ) (N : ℕ)
    (c : Fin N → BasePolyRing p τ) (j : Fin N) :
    ringWordToArrayEquiv hp hτ N c j = basePolyRingEquivFin hp hτ (c j) := by rfl

@[simp, grind =]
theorem ringWordToArrayEquiv_symm_apply {p τ : ℕ} (hp : 0 < p) (hτ : 0 < τ) (N : ℕ)
    (y : Fin N → Fin ((p - 1) * τ) → ZMod 2) (j : Fin N) :
    (ringWordToArrayEquiv hp hτ N).symm y j = (basePolyRingEquivFin hp hτ).symm (y j) := by rfl

/-- Binary linear array code in `TauCeti.LinearArrayCode (ZMod 2) (Fin N) (Fin ((p - 1) * τ))`
realizing a code $C$ over $\mathbb{R}_{p,\tau}$. -/
noncomputable def ringCodeToArrayCode {p τ N : ℕ} (hp : 0 < p) (hτ : 0 < τ)
    (C : Submodule (BasePolyRing p τ) (Fin N → BasePolyRing p τ)) :
    TauCeti.LinearArrayCode (ZMod 2) (Fin N) (Fin ((p - 1) * τ)) :=
  (C.restrictScalars (ZMod 2)).map (ringWordToArrayEquiv hp hτ N).toLinearMap

/-- Defining formula for `ringCodeToArrayCode`. -/
theorem ringCodeToArrayCode_def {p τ N : ℕ} (hp : 0 < p) (hτ : 0 < τ)
    (C : Submodule (BasePolyRing p τ) (Fin N → BasePolyRing p τ)) :
    ringCodeToArrayCode hp hτ C =
      (C.restrictScalars (ZMod 2)).map (ringWordToArrayEquiv hp hτ N).toLinearMap := by rfl

@[simp, grind =]
theorem mem_ringCodeToArrayCode_iff {p τ N : ℕ} (hp : 0 < p) (hτ : 0 < τ)
    {C : Submodule (BasePolyRing p τ) (Fin N → BasePolyRing p τ)}
    {y : Fin N → Fin ((p - 1) * τ) → ZMod 2} :
    y ∈ ringCodeToArrayCode hp hτ C ↔ (ringWordToArrayEquiv hp hτ N).symm y ∈ C := by
  rw [ringCodeToArrayCode, Submodule.mem_map_equiv]
  rfl

/-- Exact equivalence between `IsMDSRingCode` over $\mathbb{R}_{p,\tau}$ and
`TauCeti.IsMDSArrayCode` of its binary array realization. -/
@[simp]
theorem isMDSArrayCode_ringCodeToArrayCode_iff {p τ N : ℕ} (hp : 0 < p) (hτ : 0 < τ)
    (C : Submodule (BasePolyRing p τ) (Fin N → BasePolyRing p τ)) (k : ℕ) :
    TauCeti.IsMDSArrayCode (ringCodeToArrayCode hp hτ C) k ↔ IsMDSRingCode C k := by
  rw [TauCeti.isMDSArrayCode_def, isMDSRingCode_def]
  refine and_congr_right fun _ ↦ forall_congr' fun s ↦ imp_congr_right fun _ ↦ ?_
  let eC : C ≃ ringCodeToArrayCode hp hτ C :=
    { toFun := fun c ↦ ⟨ringWordToArrayEquiv hp hτ N c.1,
        (mem_ringCodeToArrayCode_iff hp hτ).mpr (by simp [c.2])⟩
      invFun := fun y ↦ ⟨(ringWordToArrayEquiv hp hτ N).symm y.1,
        (mem_ringCodeToArrayCode_iff hp hτ).mp y.2⟩
      left_inv := fun c ↦ Subtype.ext (LinearEquiv.symm_apply_apply _ c.1)
      right_inv := fun y ↦ Subtype.ext (LinearEquiv.apply_symm_apply _ y.1) }
  let eS : (s → BasePolyRing p τ) ≃ (s → Fin ((p - 1) * τ) → ZMod 2) :=
    Equiv.piCongrRight fun _ ↦ (basePolyRingEquivFin hp hτ).toEquiv
  have hcomp :
      (fun y : ringCodeToArrayCode hp hτ C ↦ fun i : s ↦ y.1 i.1) ∘ eC =
        eS ∘ (fun c : C ↦ fun i : s ↦ c.1 i.1) := by
    ext c i b
    rfl
  constructor
  · intro hbij
    have h1 : Function.Bijective (eS ∘ fun c : C ↦ fun i : s ↦ c.1 i.1) := by
      rw [← hcomp]
      exact hbij.comp eC.bijective
    exact (Equiv.comp_bijective _ eS).mp h1
  · intro hbij
    have h1 : Function.Bijective
        ((fun y : ringCodeToArrayCode hp hτ C ↦ fun i : s ↦ y.1 i.1) ∘ eC) := by
      rw [hcomp]
      exact eS.bijective.comp hbij
    exact (Equiv.bijective_comp eC _).mp h1

/-- Over any finite commutative ring $R$, the code `LinearMap.ker H.mulVecLin` of a parity-check
matrix $H \in M_{r \times N}(R)$ ($r \le N$) is an $(N, N - r)$ MDS code if and only if every
$r \times r$ column submatrix of $H$ has unit determinant. -/
theorem isMDSRingCode_ker_iff_isUnit_det {R : Type*} [CommRing R] [Finite R] {r N : ℕ}
    (hrN : r ≤ N) (H : Matrix (Fin r) (Fin N) R) :
    IsMDSRingCode (LinearMap.ker H.mulVecLin) (N - r) ↔
      ∀ f : Fin r ↪ Fin N, IsUnit (H.submatrix id f).det := by
  classical
  rw [isMDSRingCode_def, Fintype.card_fin]
  constructor
  · rintro ⟨-, hbij⟩ f
    let S : Set (Fin N) := (Set.range f)ᶜ
    have hrange_card : (Set.range f).ncard = r := by
      rw [Set.ncard_range_of_injective f.injective, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hS_card : S.ncard = N - r := by
      have hsum := Set.ncard_add_ncard_compl (Set.range f)
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, hrange_card] at hsum
      dsimp only [S]
      omega
    have hinj_rest := (hbij S hS_card).1
    let M : Matrix (Fin r) (Fin r) R := H.submatrix id f
    have hinj_M : Function.Injective M.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      let c : Fin N → R := fun j ↦
        if hj : j ∈ Set.range f then v (Classical.choose hj) else 0
      have hcf : ∀ i : Fin r, c (f i) = v i := by
        intro i
        have hi : f i ∈ Set.range f := ⟨i, rfl⟩
        have hchoose : Classical.choose hi = i := f.injective (Classical.choose_spec hi)
        change (if hj : f i ∈ Set.range f then v (Classical.choose hj) else 0) = v i
        rw [dite_eq_left_of_eq_true (eq_true hi), hchoose]
      have hc_not : ∀ {j : Fin N}, j ∉ Set.range f → c j = 0 := by
        intro j hjr
        change (if hj : j ∈ Set.range f then v (Classical.choose hj) else 0) = 0
        exact dite_eq_right_of_eq_false (eq_false hjr)
      have hc_ker : c ∈ LinearMap.ker H.mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        ext row
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        have hsupp : ∀ j ∈ (Finset.univ : Finset (Fin N)),
            j ∉ Finset.univ.map f → H row j * c j = 0 := by
          intro j _ hj
          have hjr : j ∉ Set.range f := by simpa using hj
          rw [hc_not hjr, mul_zero]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f)) hsupp, Finset.sum_map]
        simpa [M, Matrix.mulVec, dotProduct, hcf] using congrFun hv row
      have hc0 : (⟨c, hc_ker⟩ : LinearMap.ker H.mulVecLin) = 0 := by
        apply hinj_rest
        ext ⟨j, hjS⟩
        exact hc_not hjS
      ext i
      rw [← hcf i]
      exact congrFun (congrArg Subtype.val hc0) (f i)
    have hbij_M : Function.Bijective M.mulVecLin := Finite.injective_iff_bijective.mp hinj_M
    let eM : (Fin r → R) ≃ₗ[R] (Fin r → R) := LinearEquiv.ofBijective M.mulVecLin hbij_M
    let B : Matrix (Fin r) (Fin r) R := Matrix.of fun i j ↦ eM.symm (Pi.single j 1) i
    have hMB : M * B = 1 := by
      ext row col
      have hcol : (M *ᵥ eM.symm (Pi.single col 1)) row = (Pi.single col (1 : R) : Fin r → R) row :=
        congrFun (eM.apply_symm_apply (Pi.single col 1)) row
      simpa [B, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
        eq_comm] using hcol
    exact (Matrix.isUnit_iff_isUnit_det M).mp (isUnit_iff_exists_inv.mpr ⟨B, hMB⟩)
  · intro hdet
    refine ⟨Nat.sub_le N r, fun s hs ↦ ?_⟩
    have hsc_card : sᶜ.ncard = r := by
      have hsum := Set.ncard_add_ncard_compl s
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, hs] at hsum
      omega
    have hsc_fin : @Fintype.card (↑sᶜ) (Fintype.ofFinite (↑sᶜ)) = r := by
      rwa [@Set.fintypeCard_eq_ncard _ sᶜ (Fintype.ofFinite (↑sᶜ))]
    let esc : Fin r ≃ ↑sᶜ :=
      (@Fintype.equivFinOfCardEq (↑sᶜ) (Fintype.ofFinite (↑sᶜ)) r hsc_fin).symm
    let f : Fin r ↪ Fin N := esc.toEmbedding.trans (Function.Embedding.subtype _)
    let M : Matrix (Fin r) (Fin r) R := H.submatrix id f
    have hM_unit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (hdet f)
    let uM : (Matrix (Fin r) (Fin r) R)ˣ := hM_unit.unit
    let Minv : Matrix (Fin r) (Fin r) R := ↑uM⁻¹
    have hMM : M * Minv = 1 := uM.mul_inv
    have hMinvM : Minv * M = 1 := uM.inv_mul
    let _ : Fintype s := Fintype.ofFinite s
    have hpart : ∀ c : Fin N → R,
        H *ᵥ c = M *ᵥ (fun i ↦ c (f i)) +
          (H.submatrix id (Subtype.val : s → Fin N)) *ᵥ (fun j : s ↦ c j.1) := by
      intro c
      ext row
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, M, Matrix.submatrix_apply, id_eq]
      let hs_fin : Finset (Fin N) := s.toFinset
      let hsc_finset : Finset (Fin N) := sᶜ.toFinset
      have hdisj : Disjoint hsc_finset hs_fin := by
        rw [Finset.disjoint_left]
        simp [hs_fin, hsc_finset]
      have hunion : hsc_finset ∪ hs_fin = Finset.univ := by
        ext x
        simp [hs_fin, hsc_finset]
      rw [← hunion, Finset.sum_union hdisj]
      congr 1
      · have hmap : Finset.univ.map f = hsc_finset := by
          ext x
          simp only [Finset.mem_map, Finset.mem_univ, true_and, hsc_finset, Set.mem_toFinset, f,
            Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
            Function.Embedding.coe_subtype]
          exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (esc i).2, fun hx ↦ ⟨esc.symm ⟨x, hx⟩, by simp⟩⟩
        rw [← hmap, Finset.sum_map]
      · rw [← Finset.sum_coe_sort hs_fin]
        let es : hs_fin ≃ s :=
          { toFun := fun x ↦ ⟨x.1, Set.mem_toFinset.mp x.2⟩
            invFun := fun y ↦ ⟨y.1, Set.mem_toFinset.mpr y.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        exact Fintype.sum_equiv es _ _ fun _ ↦ rfl
    constructor
    · intro c₁ c₂ heq
      apply Subtype.ext
      have hdiff : (c₁.1 - c₂.1) ∈ LinearMap.ker H.mulVecLin := sub_mem c₁.2 c₂.2
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hpart] at hdiff
      have hs0 : (fun j : s ↦ (c₁.1 - c₂.1) j.1) = 0 := by
        ext j
        simpa [Pi.sub_apply, sub_eq_zero] using congrFun heq j
      rw [hs0, Matrix.mulVec_zero, add_zero] at hdiff
      have hf0 : (fun i : Fin r ↦ (c₁.1 - c₂.1) (f i)) = 0 := by
        calc
          (fun i : Fin r ↦ (c₁.1 - c₂.1) (f i))
              = (Minv * M) *ᵥ (fun i ↦ (c₁.1 - c₂.1) (f i)) := by rw [hMinvM, Matrix.one_mulVec]
          _ = Minv *ᵥ (M *ᵥ (fun i ↦ (c₁.1 - c₂.1) (f i))) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hdiff, Matrix.mulVec_zero]
      ext j
      by_cases hjs : j ∈ s
      · exact congrFun heq ⟨j, hjs⟩
      · have hjsc : j ∈ sᶜ := hjs
        let i : Fin r := esc.symm ⟨j, hjsc⟩
        have hfi : f i = j := by simp [f, i]
        have hi0 := congrFun hf0 i
        rw [hfi, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hi0
        exact hi0
    · intro u
      let w : Fin r → R := - (Minv *ᵥ ((H.submatrix id (Subtype.val : s → Fin N)) *ᵥ u))
      let c : Fin N → R := fun j ↦
        if hjs : j ∈ s then u ⟨j, hjs⟩ else w (esc.symm ⟨j, hjs⟩)
      have hcs : ∀ j : s, c j.1 = u j := fun j ↦ dite_eq_left_of_eq_true (eq_true j.2)
      have hcf : (fun i : Fin r ↦ c (f i)) = w := by
        ext i
        have hnot : f i ∉ s := (esc i).2
        change (if hjs : f i ∈ s then u ⟨f i, hjs⟩ else w (esc.symm ⟨f i, hjs⟩)) = w i
        rw [dite_eq_right_of_eq_false (eq_false hnot)]
        have heq_sub : (⟨f i, hnot⟩ : ↑sᶜ) = esc i := rfl
        rw [heq_sub, Equiv.symm_apply_apply]
      have hc_ker : c ∈ LinearMap.ker H.mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hpart, hcf,
          show (fun j : s ↦ c j.1) = u from funext hcs]
        dsimp only [w]
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec, neg_add_cancel]
      exact ⟨⟨c, hc_ker⟩, funext hcs⟩

/-- Specialization of `isMDSRingCode_ker_iff_isUnit_det` to `ringCheckedCode H` over
$\mathbb{R}_{p,\tau}$ ($p \ge 1, \tau \ge 1, r \le N$). -/
theorem isMDSRingCode_ringCheckedCode_iff_isUnit_det {p τ r N : ℕ}
    (hp : 0 < p) (hτ : 0 < τ) (hrN : r ≤ N)
    (H : Matrix (Fin r) (Fin N) (BasePolyRing p τ)) :
    IsMDSRingCode (ringCheckedCode H) (N - r) ↔
      ∀ f : Fin r ↪ Fin N, IsUnit (H.submatrix id f).det := by
  have _ : Finite (BasePolyRing p τ) := finite_basePolyRing hp hτ
  exact isMDSRingCode_ker_iff_isUnit_det hrN H

/-! ### Classical array codes (Section II.A–C): BR, IP, shortened IP, and generalized RDP -/

/-- The Vandermonde parity-check matrix $H_{BR} \in M_{r \times p}(\mathbb{R}_{p,1})$ of the
Blaum–Roth code, with $(i, j)$-entry $x^{i j}$. -/
noncomputable def brParityMatrix (p r : ℕ) : Matrix (Fin r) (Fin p) (BasePolyRing p 1) :=
  Matrix.of fun i j ↦ basePolyGen p 1 ^ (i.1 * j.1)

@[simp, grind =]
theorem brParityMatrix_apply (p r : ℕ) (i : Fin r) (j : Fin p) :
    brParityMatrix p r i j = basePolyGen p 1 ^ (i.1 * j.1) := by rfl

/-- The Blaum–Roth binary array code $\mathrm{BR}(p, r)$ as a
`TauCeti.LinearArrayCode` of $(p - 1) \times p$ binary arrays. -/
noncomputable def brCode (p r : ℕ) (hp : 0 < p) :
    TauCeti.LinearArrayCode (ZMod 2) (Fin p) (Fin (p - 1)) :=
  have h1 : (p - 1) * 1 = p - 1 := mul_one _
  (ringCodeToArrayCode hp Nat.one_pos (ringCheckedCode (brParityMatrix p r))).map
    (TauCeti.arrayEquiv (ZMod 2) (Equiv.refl (Fin p)) (finCongr h1.symm)).toLinearMap

/-- Defining formula for `brCode`. -/
theorem brCode_def (p r : ℕ) (hp : 0 < p) :
    brCode p r hp =
      (ringCodeToArrayCode hp Nat.one_pos (ringCheckedCode (brParityMatrix p r))).map
        (TauCeti.arrayEquiv (ZMod 2) (Equiv.refl (Fin p))
          (finCongr (mul_one (p - 1)).symm)).toLinearMap := by rfl

/-- The $r \times (r - 1)$ matrix $\widehat{I}_r$ obtained by deleting the first column of the
$r \times r$ identity matrix over a ring $R$. -/
def tailIdentity (R : Type*) [Zero R] [One R] (r : ℕ) : Matrix (Fin r) (Fin (r - 1)) R :=
  Matrix.of fun i k ↦ if i.1 = k.1 + 1 then 1 else 0

@[simp, grind =]
theorem tailIdentity_apply (R : Type*) [Zero R] [One R] (r : ℕ) (i : Fin r) (k : Fin (r - 1)) :
    tailIdentity R r i k = if i.1 = k.1 + 1 then 1 else 0 := by rfl

/-- The Independent-Parity matrix
$H_{IP} = (H_{BR} \mid I_r) \in M_{r \times (p+r)}(\mathbb{R}_{p,1})$. -/
noncomputable def ipParityMatrix (p r : ℕ) : Matrix (Fin r) (Fin (p + r)) (BasePolyRing p 1) :=
  Matrix.of fun i j ↦
    if hj : j.1 < p then brParityMatrix p r i ⟨j.1, hj⟩
    else if i.1 = j.1 - p then 1 else 0

@[simp, grind =]
theorem ipParityMatrix_apply_left (p r : ℕ) (i : Fin r) {j : Fin (p + r)} (hj : j.1 < p) :
    ipParityMatrix p r i j = brParityMatrix p r i ⟨j.1, hj⟩ := by
  simp [ipParityMatrix, hj]

@[simp, grind =]
theorem ipParityMatrix_apply_right (p r : ℕ) (i : Fin r) {j : Fin (p + r)} (hj : ¬ j.1 < p) :
    ipParityMatrix p r i j = if i.1 = j.1 - p then 1 else 0 := by
  simp [ipParityMatrix, hj]

/-- The Independent-Parity binary array code $\mathrm{IP}(p + r, r)$. -/
noncomputable def ipCode (p r : ℕ) (hp : 0 < p) :
    TauCeti.LinearArrayCode (ZMod 2) (Fin (p + r)) (Fin (p - 1)) :=
  have h1 : (p - 1) * 1 = p - 1 := mul_one _
  (ringCodeToArrayCode hp Nat.one_pos (ringCheckedCode (ipParityMatrix p r))).map
    (TauCeti.arrayEquiv (ZMod 2) (Equiv.refl (Fin (p + r))) (finCongr h1.symm)).toLinearMap

/-- Defining formula for `ipCode`. -/
theorem ipCode_def (p r : ℕ) (hp : 0 < p) :
    ipCode p r hp =
      (ringCodeToArrayCode hp Nat.one_pos (ringCheckedCode (ipParityMatrix p r))).map
        (TauCeti.arrayEquiv (ZMod 2) (Equiv.refl (Fin (p + r)))
          (finCongr (mul_one (p - 1)).symm)).toLinearMap := by rfl

/-- Horizontal concatenation $[H \mid \widehat{I}_r] \in M_{r \times (n + r - 1)}(R)$ appending
`tailIdentity R r` to an $r \times n$ matrix $H$. -/
def appendTailIdentity {R : Type*} [Zero R] [One R] {r n : ℕ} (H : Matrix (Fin r) (Fin n) R) :
    Matrix (Fin r) (Fin (n + r - 1)) R :=
  Matrix.of fun i j ↦
    if hj : j.1 < n then H i ⟨j.1, hj⟩
    else if i.1 = (j.1 - n) + 1 then 1 else 0

@[simp, grind =]
theorem appendTailIdentity_apply_left {R : Type*} [Zero R] [One R] {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) R) (i : Fin r) {j : Fin (n + r - 1)} (hj : j.1 < n) :
    appendTailIdentity H i j = H i ⟨j.1, hj⟩ := by
  simp [appendTailIdentity, hj]

@[simp, grind =]
theorem appendTailIdentity_apply_right {R : Type*} [Zero R] [One R] {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) R) (i : Fin r) {j : Fin (n + r - 1)} (hj : ¬ j.1 < n) :
    appendTailIdentity H i j = if i.1 = (j.1 - n) + 1 then 1 else 0 := by
  simp [appendTailIdentity, hj]

/-- The shortened IP parity-check matrix $H_{SIP} = [H_{BR} \mid \widehat{I}_r]$ over
$\mathbb{R}_{p,1}$. -/
noncomputable def shortenedIPParityMatrix (p r : ℕ) :
    Matrix (Fin r) (Fin (p + r - 1)) (BasePolyRing p 1) :=
  appendTailIdentity (brParityMatrix p r)

/-- Defining formula for `shortenedIPParityMatrix`. -/
theorem shortenedIPParityMatrix_def (p r : ℕ) :
    shortenedIPParityMatrix p r = appendTailIdentity (brParityMatrix p r) := by rfl

/-- The shortened IP binary array code $\mathrm{SIP}(p + r - 1, r)$. -/
noncomputable def shortenedIPCode (p r : ℕ) (hp : 0 < p) :
    TauCeti.LinearArrayCode (ZMod 2) (Fin (p + r - 1)) (Fin (p - 1)) :=
  have h1 : (p - 1) * 1 = p - 1 := mul_one _
  (ringCodeToArrayCode hp Nat.one_pos (ringCheckedCode (shortenedIPParityMatrix p r))).map
    (TauCeti.arrayEquiv (ZMod 2) (Equiv.refl (Fin (p + r - 1))) (finCongr h1.symm)).toLinearMap

/-- Defining formula for `shortenedIPCode`. -/
theorem shortenedIPCode_def (p r : ℕ) (hp : 0 < p) :
    shortenedIPCode p r hp =
      (ringCodeToArrayCode hp Nat.one_pos
          (ringCheckedCode (shortenedIPParityMatrix p r))).map
        (TauCeti.arrayEquiv (ZMod 2) (Equiv.refl (Fin (p + r - 1)))
          (finCongr (mul_one (p - 1)).symm)).toLinearMap := by rfl

/-- Imaginary-row zero-padded bit lookup $\tilde{x}_{u, \ell}$ on a $(p - 1)$-row column
$c_\ell \in \mathbb{F}_2^{p-1}$ (`main_arxiv.tex:310`): returns $c_\ell(u)$ for $u < p - 1$ and $0$
at $u = p - 1$. -/
def zeroPadRowBit {p : ℕ} (col : Fin (p - 1) → ZMod 2) (u : ℕ) : ZMod 2 :=
  if hu : u < p - 1 then col ⟨u, hu⟩ else 0

@[simp, grind =]
theorem zeroPadRowBit_of_lt {p : ℕ} (col : Fin (p - 1) → ZMod 2) {u : ℕ} (hu : u < p - 1) :
    zeroPadRowBit col u = col ⟨u, hu⟩ := by
  simp [zeroPadRowBit, hu]

@[simp, grind =]
theorem zeroPadRowBit_of_ge {p : ℕ} (col : Fin (p - 1) → ZMod 2) {u : ℕ} (hu : p - 1 ≤ u) :
    zeroPadRowBit col u = 0 := by
  have hnot : ¬ u < p - 1 := not_lt.mpr hu
  simp [zeroPadRowBit, hnot]

/-- The generalized RDP binary array code $\mathrm{RDP}(p + r - 1, r)$ (`\label{sec:2.a}`,
lines 306–310), defined directly by its horizontal and diagonal XOR encoding equations over
$\mathbb{F}_2$ with imaginary $p$-th zero row ($p \ge 1, r \ge 1$). -/
def genRDPCode (p r : ℕ) (hp : 0 < p) (hr : 0 < r) :
    TauCeti.LinearArrayCode (ZMod 2) (Fin (p + r - 1)) (Fin (p - 1)) where
  carrier := { x |
    (∀ i : Fin (p - 1),
      x ⟨p - 1, by omega⟩ i = ∑ j : Fin (p - 1), x ⟨j.1, by omega⟩ i) ∧
    (∀ (j : Fin (r - 1)) (i : Fin (p - 1)),
      x ⟨p + j.1, by omega⟩ i =
        ∑ ℓ : Fin p,
          zeroPadRowBit (x ⟨ℓ.1, by omega⟩)
            ((p + i.1 - ((j.1 + 1) * ℓ.1) % p) % p)) }
  add_mem' := by
    intro a b ha hb
    refine ⟨fun i ↦ ?_, fun j i ↦ ?_⟩
    · simp only [Pi.add_apply, ha.1 i, hb.1 i, Finset.sum_add_distrib]
    · simp only [Pi.add_apply, ha.2 j i, hb.2 j i, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      dsimp only [zeroPadRowBit]
      split_ifs <;> simp
  zero_mem' := by
    refine ⟨fun i ↦ by simp, fun j i ↦ ?_⟩
    simp [zeroPadRowBit]
  smul_mem' := by
    intro c a ha
    refine ⟨fun i ↦ ?_, fun j i ↦ ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ha.1 i, Finset.mul_sum]
    · simp only [Pi.smul_apply, smul_eq_mul, ha.2 j i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      dsimp only [zeroPadRowBit]
      split_ifs <;> simp

@[simp, grind =]
theorem mem_genRDPCode_iff {p r : ℕ} (hp : 0 < p) (hr : 0 < r)
    {x : Fin (p + r - 1) → Fin (p - 1) → ZMod 2} :
    x ∈ genRDPCode p r hp hr ↔
      (∀ i : Fin (p - 1),
        x ⟨p - 1, by omega⟩ i = ∑ j : Fin (p - 1), x ⟨j.1, by omega⟩ i) ∧
      (∀ (j : Fin (r - 1)) (i : Fin (p - 1)),
        x ⟨p + j.1, by omega⟩ i =
          ∑ ℓ : Fin p,
            zeroPadRowBit (x ⟨ℓ.1, by omega⟩)
              ((p + i.1 - ((j.1 + 1) * ℓ.1) % p) % p)) := by rfl

/-! ### Section III (Definitions 1–4): ETBR, ESIP, V-ETBR, and V-ESIP codes -/

/-- **ETBR$(n, r, m = p\tau, H)$**: the extended Blaum–Roth code over
$\mathbb{R}_{p,\tau}$ checked by $H \bmod f_{p,\tau}(x)$. -/
noncomputable def etbrCode (p τ r n : ℕ)
    (H : Matrix (Fin r) (Fin n) (TauCeti.BinaryCyclicRing (p * τ))) :
    Submodule (BasePolyRing p τ) (Fin n → BasePolyRing p τ) :=
  ringCheckedCode (H.map (modBaseRingHom p τ))

/-- Defining equation for `etbrCode`. -/
theorem etbrCode_def (p τ r n : ℕ)
    (H : Matrix (Fin r) (Fin n) (TauCeti.BinaryCyclicRing (p * τ))) :
    etbrCode p τ r n H = ringCheckedCode (H.map (modBaseRingHom p τ)) := by rfl

/-- The extended shortened-IP parity-check matrix $H' = [H \mid \widehat{I}_r]$ over
$\mathbb{R} = \mathbb{F}_2[x]/\langle x^m + 1\rangle$. -/
noncomputable def esipMatrix {m r n : ℕ}
    (H : Matrix (Fin r) (Fin n) (TauCeti.BinaryCyclicRing m)) :
    Matrix (Fin r) (Fin (n + r - 1)) (TauCeti.BinaryCyclicRing m) :=
  appendTailIdentity H

/-- Defining equation for `esipMatrix`. -/
theorem esipMatrix_def {m r n : ℕ} (H : Matrix (Fin r) (Fin n) (TauCeti.BinaryCyclicRing m)) :
    esipMatrix H = appendTailIdentity H := by rfl

@[simp]
theorem map_modBaseRingHom_esipMatrix (p τ r n : ℕ)
    (H : Matrix (Fin r) (Fin n) (TauCeti.BinaryCyclicRing (p * τ))) :
    (esipMatrix H).map (modBaseRingHom p τ) =
      appendTailIdentity (H.map (modBaseRingHom p τ)) := by
  ext i j
  rw [esipMatrix_def]
  by_cases hj : j.1 < n
  · simp [hj]
  · simp [hj]

/-- **ESIP$(n, r, m = p\tau, H')$**: the extended shortened-IP code over
$\mathbb{R}_{p,\tau}$ checked by $H' = [H \mid \widehat{I}_r] \bmod f_{p,\tau}(x)$. -/
noncomputable def esipCode (p τ r n : ℕ)
    (H : Matrix (Fin r) (Fin n) (TauCeti.BinaryCyclicRing (p * τ))) :
    Submodule (BasePolyRing p τ) (Fin (n + r - 1) → BasePolyRing p τ) :=
  ringCheckedCode ((esipMatrix H).map (modBaseRingHom p τ))

/-- Defining equation for `esipCode`. -/
theorem esipCode_def (p τ r n : ℕ)
    (H : Matrix (Fin r) (Fin n) (TauCeti.BinaryCyclicRing (p * τ))) :
    esipCode p τ r n H = ringCheckedCode ((esipMatrix H).map (modBaseRingHom p τ)) := by rfl

/-- **V-ETBR$(n, r, m = p\tau, H)$**: the variant binary array code of
$(m - \tau) \times n$ binary arrays checked by $\mathcal{T}_{r, n, m}(H)$. -/
noncomputable def vetbrCode (m τ r n : ℕ)
    (H : Matrix (Fin r) (Fin n) (TauCeti.BinaryCyclicRing m)) :
    TauCeti.LinearArrayCode (ZMod 2) (Fin n) (Fin (m - τ)) :=
  TauCeti.arrayCheckedBy (blockTruncCirculant r n m τ H)

/-- Defining equation for `vetbrCode`. -/
theorem vetbrCode_def (m τ r n : ℕ)
    (H : Matrix (Fin r) (Fin n) (TauCeti.BinaryCyclicRing m)) :
    vetbrCode m τ r n H = TauCeti.arrayCheckedBy (blockTruncCirculant r n m τ H) := by rfl

/-- **V-ESIP$(n, r, m = p\tau, H')$**: the variant binary array code of
$(m - \tau) \times (n + r - 1)$ binary arrays checked by $\mathcal{T}_{r, n + r - 1, m}(H')$. -/
noncomputable def vesipCode (m τ r n : ℕ)
    (H : Matrix (Fin r) (Fin n) (TauCeti.BinaryCyclicRing m)) :
    TauCeti.LinearArrayCode (ZMod 2) (Fin (n + r - 1)) (Fin (m - τ)) :=
  TauCeti.arrayCheckedBy (blockTruncCirculant r (n + r - 1) m τ (esipMatrix H))

/-- Defining equation for `vesipCode`. -/
theorem vesipCode_def (m τ r n : ℕ)
    (H : Matrix (Fin r) (Fin n) (TauCeti.BinaryCyclicRing m)) :
    vesipCode m τ r n H =
      TauCeti.arrayCheckedBy (blockTruncCirculant r (n + r - 1) m τ (esipMatrix H)) := by rfl

/-- `arrayCheckedBy (blockTruncCirculant r N m τ B)` is an `(N, N - r)` binary MDS array code
(`r ≤ N`) if and only if for every $r$-column embedding `f : Fin r ↪ Fin N`, the square matrix
`blockTruncCirculant r r m τ (B.submatrix id f)` has injective `mulVecLin`. -/
theorem isMDSArrayCode_blockTruncCirculant_iff {m τ r N : ℕ} (hrN : r ≤ N)
    (B : Matrix (Fin r) (Fin N) (TauCeti.BinaryCyclicRing m)) :
    TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockTruncCirculant r N m τ B)) (N - r) ↔
      ∀ f : Fin r ↪ Fin N,
        Function.Injective (blockTruncCirculant r r m τ (B.submatrix id f)).mulVecLin := by
  have hk : N - r ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    exact Nat.sub_le N r
  have hρ : Fintype.card (Fin r × Fin (m - τ)) =
      (Fintype.card (Fin N) - (N - r)) * Fintype.card (Fin (m - τ)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      Nat.sub_sub_self hrN]
  rw [TauCeti.isMDSArrayCode_iff_arrayCheckedBy_submatrix_injective _ (N - r) hk hρ]
  constructor
  · intro hinj f
    let Fset : Finset (Fin N) := Finset.univ.map f
    have hFcard : Fset.card = Fintype.card (Fin N) - (N - r) := by
      rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
        Nat.sub_sub_self hrN]
    have hsub := hinj Fset hFcard
    have hmem_f : ∀ i : Fin r, f i ∈ Fset := fun i ↦
      Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    let ef : Fin r ≃ Fset :=
      { toFun := fun i ↦ ⟨f i, hmem_f i⟩
        invFun := fun x ↦ Classical.choose (Finset.mem_map.mp x.2)
        left_inv := fun i ↦ f.injective
          (Classical.choose_spec (Finset.mem_map.mp (hmem_f i))).2
        right_inv := fun x ↦ Subtype.ext
          (Classical.choose_spec (Finset.mem_map.mp x.2)).2 }
    let eCol : (Fin r × Fin (m - τ)) ≃ (Fset × Fin (m - τ)) := ef.prodCongr (Equiv.refl _)
    have hmul_eq : ∀ z : Fin r × Fin (m - τ) → ZMod 2,
        ((blockTruncCirculant r N m τ B).submatrix id
            (fun p : Fset × Fin (m - τ) ↦ (p.1.1, p.2))) *ᵥ (z ∘ eCol.symm) =
          (blockTruncCirculant r r m τ (B.submatrix id f)) *ᵥ z := by
      intro z
      rw [blockTruncCirculant_submatrix]
      ext row
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
      symm
      refine Fintype.sum_equiv eCol _ _ fun q ↦ ?_
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rfl
    intro x y hxy
    have h1 := hsub ((hmul_eq x).trans (hxy.trans (hmul_eq y).symm))
    ext q
    simpa using congrFun h1 (eCol q)
  · intro hinj Fset hFcard
    have hcard_eq : Fset.card = r := by
      rw [Fintype.card_fin, Nat.sub_sub_self hrN] at hFcard
      exact hFcard
    let ef : Fin r ≃ Fset := (Fintype.equivFinOfCardEq (by simp [hcard_eq])).symm
    let f : Fin r ↪ Fin N := ef.toEmbedding.trans (Function.Embedding.subtype _)
    let eCol : (Fin r × Fin (m - τ)) ≃ (Fset × Fin (m - τ)) := ef.prodCongr (Equiv.refl _)
    have hmul_eq : ∀ z : Fset × Fin (m - τ) → ZMod 2,
        (blockTruncCirculant r r m τ (B.submatrix id f)) *ᵥ (z ∘ eCol) =
          ((blockTruncCirculant r N m τ B).submatrix id
            (fun p : Fset × Fin (m - τ) ↦ (p.1.1, p.2))) *ᵥ z := by
      intro z
      rw [blockTruncCirculant_submatrix]
      ext row
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
      refine Fintype.sum_equiv eCol _ _ fun q ↦ ?_
      simp [eCol, f]
    intro x y hxy
    have h1 := hinj f ((hmul_eq x).trans (hxy.trans (hmul_eq y).symm))
    ext q
    simpa using congrFun h1 (eCol.symm q)

/-! ### Subset-sum evaluation polynomials and Vandermonde matrices over $\mathbb{R}$ -/

/-- The binary subset-sum polynomial $h'_k(x) = \sum_{t \in \mathrm{bitIndices}(k)} x^t \in
\mathbb{F}_2[x]$. -/
noncomputable def binarySubsetPoly (k : ℕ) : (ZMod 2)[X] :=
  ∑ t ∈ Finset.equivBitIndices k, X ^ t

/-- Defining formula for `binarySubsetPoly`. -/
theorem binarySubsetPoly_def (k : ℕ) :
    binarySubsetPoly k = ∑ t ∈ Finset.equivBitIndices k, X ^ t := by rfl

@[simp]
theorem binarySubsetPoly_zero : binarySubsetPoly 0 = 0 := by
  simp [binarySubsetPoly_def]

@[simp]
theorem binarySubsetPoly_two_pow (j : ℕ) : binarySubsetPoly (2 ^ j) = X ^ j := by
  have hset : Finset.equivBitIndices (2 ^ j) = {j} := by
    apply Finset.equivBitIndices.symm.injective
    simp [Finset.equivBitIndices_symm_apply]
  simp [binarySubsetPoly_def, hset]

/-- Recursive characterization $h'_{i + 2^j} = h'_i + x^j$ for $0 \le i < 2^j$
(`main_arxiv.tex:926, 955`). -/
theorem binarySubsetPoly_add_two_pow {i j : ℕ} (hi : i < 2 ^ j) :
    binarySubsetPoly (i + 2 ^ j) = binarySubsetPoly i + X ^ j := by
  have hland : i &&& 2 ^ j = 0 := by
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_land, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases htj : j = t
    · subst htj
      simp [Nat.testBit_eq_false_of_lt hi]
    · simp [htj]
  have hlor : i + 2 ^ j = i ||| 2 ^ j := Nat.add_eq_lor_iff.mpr hland
  have hdisj : Disjoint (Finset.equivBitIndices i) (Finset.equivBitIndices (2 ^ j)) :=
    Nat.disjoint_equivBitIndices_iff.mpr hland
  have hset2 : Finset.equivBitIndices (2 ^ j) = {j} := by
    apply Finset.equivBitIndices.symm.injective
    simp [Finset.equivBitIndices_symm_apply]
  rw [binarySubsetPoly_def, hlor, Finset.equivBitIndices_lor, Finset.sum_union hdisj,
    ← binarySubsetPoly_def, hset2, Finset.sum_singleton]

/-- Coefficient of $x^t$ in `binarySubsetPoly k` equals `1` if bit `t` of `k` is set and `0`
otherwise. -/
theorem coeff_binarySubsetPoly (k t : ℕ) :
    (binarySubsetPoly k).coeff t = if k.testBit t then 1 else 0 := by
  have hmem : ∀ s : ℕ, s ∈ Finset.equivBitIndices k ↔ k.testBit s = true := by
    intro s
    conv_rhs =>
      rw [← Equiv.symm_apply_apply Finset.equivBitIndices k,
        Finset.equivBitIndices_symm_apply, Nat.testBit_sum_two_pow]
    simp
  rw [binarySubsetPoly_def, ← Polynomial.lcoeff_apply (R := ZMod 2), map_sum]
  simp only [Polynomial.lcoeff_apply, coeff_X_pow]
  by_cases ht : k.testBit t = true
  · simp only [ht, ↓reduceIte]
    rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hst
      simp [Ne.symm hst]
    · intro hnot
      exact absurd ((hmem t).mpr ht) hnot
  · have hsum0 : (∑ s ∈ Finset.equivBitIndices k,
        if t = s then (1 : ZMod 2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hst : t ≠ s := fun h ↦ ht (h ▸ (hmem s).mp hs)
      simp [hst]
    rw [hsum0]
    simp [ht]

/-- `binarySubsetPoly` is injective on `ℕ`. -/
theorem binarySubsetPoly_injective : Function.Injective binarySubsetPoly := by
  intro a b hab
  apply Nat.eq_of_testBit_eq
  intro t
  have hc := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff t) hab
  rw [coeff_binarySubsetPoly, coeff_binarySubsetPoly] at hc
  cases ha : a.testBit t <;> cases hb : b.testBit t <;> simp [ha, hb] at hc ⊢

/-- For $k < 2^{n_0}$, every bit index of $k$ is $< n_0$, so $\deg(h'_k) < n_0$. -/
theorem degree_binarySubsetPoly_lt {k n₀ : ℕ} (hk : k < 2 ^ n₀) :
    (binarySubsetPoly k).degree < (n₀ : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro t ht
  rw [coeff_binarySubsetPoly]
  have hfalse : k.testBit t = false :=
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hk (Nat.pow_le_pow_right (by omega) ht))
  simp [hfalse]

/-- Rectangular Vandermonde matrix $H \in M_{r \times n}(\mathbb{R})$ with $(i, j)$-entry
$h_j^i$ (`main_arxiv.tex:915-919`). -/
noncomputable def vandermondeAuxMatrix {m : ℕ} (r n : ℕ)
    (h : Fin n → TauCeti.BinaryCyclicRing m) :
    Matrix (Fin r) (Fin n) (TauCeti.BinaryCyclicRing m) :=
  Matrix.of fun i j ↦ h j ^ i.1

@[simp, grind =]
theorem vandermondeAuxMatrix_apply {m : ℕ} (r n : ℕ) (h : Fin n → TauCeti.BinaryCyclicRing m)
    (i : Fin r) (j : Fin n) :
    vandermondeAuxMatrix r n h i j = h j ^ i.1 := by rfl

/-- Evaluation nodes $h_j = (1 + x^\tau) h'_j \in \mathbb{R}$ for Construction 2. -/
noncomputable def vandermondeETBRNode (m τ : ℕ) (j : ℕ) : TauCeti.BinaryCyclicRing m :=
  Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X]))
    ((1 + X ^ τ) * binarySubsetPoly j)

/-- Defining formula for `vandermondeETBRNode`. -/
theorem vandermondeETBRNode_def (m τ j : ℕ) :
    vandermondeETBRNode m τ j =
      Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X]))
        ((1 + X ^ τ) * binarySubsetPoly j) := by rfl

/-- The Vandermonde parity-check matrix $H \in M_{r \times 2^{n_0}}(\mathbb{R})$ of Construction
2. -/
noncomputable def vandermondeETBRMatrix (m τ r n₀ : ℕ) :
    Matrix (Fin r) (Fin (2 ^ n₀)) (TauCeti.BinaryCyclicRing m) :=
  vandermondeAuxMatrix r (2 ^ n₀) fun j ↦ vandermondeETBRNode m τ j.1

/-- Defining formula for `vandermondeETBRMatrix`. -/
theorem vandermondeETBRMatrix_def (m τ r n₀ : ℕ) :
    vandermondeETBRMatrix m τ r n₀ =
      vandermondeAuxMatrix r (2 ^ n₀) fun j ↦ vandermondeETBRNode m τ j.1 := by rfl

@[simp, grind =]
theorem vandermondeETBRMatrix_apply (m τ r n₀ : ℕ) (i : Fin r) (j : Fin (2 ^ n₀)) :
    vandermondeETBRMatrix m τ r n₀ i j = vandermondeETBRNode m τ j.1 ^ i.1 := by rfl

/-- Evaluation nodes $h_j \in \mathbb{R}$ for Construction 3:
$h_j = (h'_j + x^w)(1 + x^\tau)$ for $0 \le j < 2^{n_1}$ and $h_{2^{n_1}} = 0$. -/
noncomputable def vandermondeESIP4Node (m τ n₁ w : ℕ) (j : Fin (2 ^ n₁ + 1)) :
    TauCeti.BinaryCyclicRing m :=
  if j.1 < 2 ^ n₁ then
    Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X]))
      ((binarySubsetPoly j.1 + X ^ w) * (1 + X ^ τ))
  else 0

@[simp, grind =]
theorem vandermondeESIP4Node_of_lt (m τ n₁ w : ℕ) {j : Fin (2 ^ n₁ + 1)} (hj : j.1 < 2 ^ n₁) :
    vandermondeESIP4Node m τ n₁ w j =
      Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X]))
        ((binarySubsetPoly j.1 + X ^ w) * (1 + X ^ τ)) := by
  simp [vandermondeESIP4Node, hj]

@[simp, grind =]
theorem vandermondeESIP4Node_of_ge (m τ n₁ w : ℕ) {j : Fin (2 ^ n₁ + 1)} (hj : ¬ j.1 < 2 ^ n₁) :
    vandermondeESIP4Node m τ n₁ w j = 0 := by
  simp [vandermondeESIP4Node, hj]

/-- The Vandermonde matrix $H \in M_{4 \times (2^{n_1} + 1)}(\mathbb{R})$ of Construction 3. -/
noncomputable def vandermondeESIP4Matrix (m τ n₁ w : ℕ) :
    Matrix (Fin 4) (Fin (2 ^ n₁ + 1)) (TauCeti.BinaryCyclicRing m) :=
  vandermondeAuxMatrix 4 (2 ^ n₁ + 1) (vandermondeESIP4Node m τ n₁ w)

/-- Defining formula for `vandermondeESIP4Matrix`. -/
theorem vandermondeESIP4Matrix_def (m τ n₁ w : ℕ) :
    vandermondeESIP4Matrix m τ n₁ w =
      vandermondeAuxMatrix 4 (2 ^ n₁ + 1) (vandermondeESIP4Node m τ n₁ w) := by rfl

@[simp, grind =]
theorem vandermondeESIP4Matrix_apply (m τ n₁ w : ℕ) (i : Fin 4) (j : Fin (2 ^ n₁ + 1)) :
    vandermondeESIP4Matrix m τ n₁ w i j = vandermondeESIP4Node m τ n₁ w j ^ i.1 := by rfl

end Papers.arxiv_2310_08271
