module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James H. Davenport, Matthew England, Scott
   McCallum, Ali K. Uncu, "Iterated Resultants and Rational Functions in Real Quantifier
   Elimination", arXiv:2312.16210 (v1), https://arxiv.org/abs/2312.16210, DOI:
   https://doi.org/10.1007/s11786-025-00606-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Factorisation of Iterated Univariate Resultants

Formalization of Section 3 and the Section 7.1 real-root factor note
of Davenport, England, McCallum, and Uncu (`arXiv:2312.16210v1`). For `f, g, h ∈ ℤ[x, y, z]`, we
compute the iterated Sylvester resultants under `z ≻ y ≻ x` (Subsection 3.1) and `x ≻ y ≻ z`
(Subsection 3.2), prove their factorisations, plex Gröbner-basis ideal and elimination-ideal
identities, complex genuine/spurious root-locus characterizations, and real-root decomposition.

## Main declarations

* `Papers.arxiv_2312_16210.sec3PolyF`, `sec3PolyG`, `sec3PolyH`: benchmark system in `ℤ[x,y,z]`.
* `Papers.arxiv_2312_16210.toUnivariateAt`, `mvUnivariateResultant`, `iteratedResultant3`:
  variable extraction and univariate/iterated Sylvester resultants.
* `Papers.arxiv_2312_16210.iteratedRes_zy_fg_fh_eq`, `iteratedRes_zy_fg_gh_eq`,
  `iteratedRes_zy_fh_gh_eq`, `genuineFactorX_dvd_and_rat_dvd`: Equations (3.1)–(3.3).
* `Papers.arxiv_2312_16210.span_sec3_eq_plex_zyx`, `comap_X0_span_sec3_eq`: Equation (3.4).
* `Papers.arxiv_2312_16210.genuineRootSet_eq`, `spuriousRootSet_fg_fh_eq`:
  Equations (3.5)–(3.6).
* `Papers.arxiv_2312_16210.aeval_real_X_sq_add_X_add_one_pos`,
  `exists_distinct_real_roots_X_sq_add_X_sub_one`, `genuineRealRootSet_eq`:
  Section 7.1 real roots.
* `Papers.arxiv_2312_16210.iteratedRes_xy_fg_fh_eq`, `iteratedRes_xy_fg_gh_eq`,
  `iteratedRes_xy_hg_fh_eq`, `span_sec3_eq_plex_xyz`, `xyzOrdering_rootSet_eq`: Subsection 3.2.

## Source correspondence

* `arXiv:2312.16210v1`, Section 3.1 (`\label{eq:2}`–`\label{eq:root2}`), Section 3.2, Section 7.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_16210

open MvPolynomial

/-! ### Benchmark polynomial system in `ℤ[x, y, z]` -/

/-- First benchmark polynomial `f = y^2 + z^2 + x + z - 1` in `ℤ[x, y, z]` (`0=x, 1=y, 2=z`). -/
noncomputable def sec3PolyF : MvPolynomial (Fin 3) ℤ := X 1 ^ 2 + X 2 ^ 2 + X 0 + X 2 - 1

/-- Second benchmark polynomial `g = -x^2 + y^2 + z^2 - 1` in `ℤ[x, y, z]` (`0=x, 1=y, 2=z`). -/
noncomputable def sec3PolyG : MvPolynomial (Fin 3) ℤ := -X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - 1

/-- Third benchmark polynomial `h = x^2 + y + z` in `ℤ[x, y, z]` (`0 = x, 1 = y, 2 = z`). -/
noncomputable def sec3PolyH : MvPolynomial (Fin 3) ℤ := X 0 ^ 2 + X 1 + X 2

theorem sec3PolyF_def : sec3PolyF = X 1 ^ 2 + X 2 ^ 2 + X 0 + X 2 - 1 := by rfl
theorem sec3PolyG_def : sec3PolyG = -X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - 1 := by rfl
theorem sec3PolyH_def : sec3PolyH = X 0 ^ 2 + X 1 + X 2 := by rfl

@[simp] theorem eval_sec3PolyF (v : Fin 3 → ℤ) :
    eval v sec3PolyF = v 1 ^ 2 + v 2 ^ 2 + v 0 + v 2 - 1 := by simp [sec3PolyF]
@[simp] theorem eval_sec3PolyG (v : Fin 3 → ℤ) :
    eval v sec3PolyG = -v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - 1 := by simp [sec3PolyG]
@[simp] theorem eval_sec3PolyH (v : Fin 3 → ℤ) :
    eval v sec3PolyH = v 0 ^ 2 + v 1 + v 2 := by simp [sec3PolyH]
@[simp] theorem aeval_sec3PolyF {A : Type*} [CommRing A] (v : Fin 3 → A) :
    aeval v sec3PolyF = v 1 ^ 2 + v 2 ^ 2 + v 0 + v 2 - 1 := by simp [sec3PolyF]
@[simp] theorem aeval_sec3PolyG {A : Type*} [CommRing A] (v : Fin 3 → A) :
    aeval v sec3PolyG = -v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - 1 := by simp [sec3PolyG]
@[simp] theorem aeval_sec3PolyH {A : Type*} [CommRing A] (v : Fin 3 → A) :
    aeval v sec3PolyH = v 0 ^ 2 + v 1 + v 2 := by simp [sec3PolyH]

/-! ### Univariate variable extraction and Sylvester resultants -/

/-- Canonical `R`-algebra isomorphism viewing `MvPolynomial (Fin (n + 1)) R` as a univariate
polynomial ring in variable `i : Fin (n + 1)` over `MvPolynomial (Fin n) R`. -/
noncomputable def toUnivariateAt {R : Type*} [CommRing R] {n : ℕ} (i : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) R ≃ₐ[R] Polynomial (MvPolynomial (Fin n) R) :=
  (renameEquiv R (finSuccEquiv' i)).trans (optionEquivLeft R (Fin n))

@[simp] theorem toUnivariateAt_C {R : Type*} [CommRing R] {n : ℕ} (i : Fin (n + 1)) (r : R) :
    toUnivariateAt i (C r) = Polynomial.C (C r) := by simp [toUnivariateAt]
@[simp] theorem toUnivariateAt_X_self {R : Type*} [CommRing R] {n : ℕ} (i : Fin (n + 1)) :
    toUnivariateAt (R := R) i (X i) = Polynomial.X := by simp [toUnivariateAt]
@[simp] theorem toUnivariateAt_X_below {R : Type*} [CommRing R] {n : ℕ} {i : Fin (n + 1)}
    {m : Fin n} (h : m.castSucc < i) :
    toUnivariateAt (R := R) i (X m.castSucc) = Polynomial.C (X m) := by
  simp [toUnivariateAt, finSuccEquiv'_below h]
@[simp] theorem toUnivariateAt_X_above {R : Type*} [CommRing R] {n : ℕ} {i : Fin (n + 1)}
    {m : Fin n} (h : i ≤ m.castSucc) :
    toUnivariateAt (R := R) i (X m.succ) = Polynomial.C (X m) := by
  simp [toUnivariateAt, finSuccEquiv'_above h]

/-- Canonical `R`-algebra isomorphism identifying `MvPolynomial (Fin 1) R` with `Polynomial R`. -/
noncomputable def mvFin1Equiv {R : Type*} [CommRing R] :
    MvPolynomial (Fin 1) R ≃ₐ[R] Polynomial R :=
  (renameEquiv R (finSuccEquiv 0)).trans
    ((optionEquivLeft R (Fin 0)).trans (Polynomial.mapAlgEquiv (isEmptyAlgEquiv R (Fin 0))))

@[simp] theorem mvFin1Equiv_C {R : Type*} [CommRing R] (r : R) :
    mvFin1Equiv (C r) = Polynomial.C r := by simp [mvFin1Equiv, Polynomial.mapAlgEquiv]
@[simp] theorem mvFin1Equiv_X_zero {R : Type*} [CommRing R] :
    mvFin1Equiv (X 0 : MvPolynomial (Fin 1) R) = Polynomial.X := by
  simp [mvFin1Equiv, Polynomial.mapAlgEquiv]

/-- Univariate Sylvester resultant eliminating variable `i : Fin (n + 1)` from `p` and `q`. -/
noncomputable def mvUnivariateResultant {R : Type*} [CommRing R] {n : ℕ} (i : Fin (n + 1))
    (p q : MvPolynomial (Fin (n + 1)) R) : MvPolynomial (Fin n) R :=
  Polynomial.resultant (toUnivariateAt i p) (toUnivariateAt i q)

theorem mvUnivariateResultant_def {R : Type*} [CommRing R] {n : ℕ} (i : Fin (n + 1))
    (p q : MvPolynomial (Fin (n + 1)) R) : mvUnivariateResultant i p q =
      Polynomial.resultant (toUnivariateAt i p) (toUnivariateAt i q) := by rfl

/-- Iterated univariate resultant eliminating `i : Fin 3` from `(p₁, q₁)` and `(p₂, q₂)`, followed
by `j : Fin 2`, as a univariate polynomial in the remaining variable. -/
noncomputable def iteratedResultant3 {R : Type*} [CommRing R] (i : Fin 3) (j : Fin 2)
    (p₁ q₁ p₂ q₂ : MvPolynomial (Fin 3) R) : Polynomial R :=
  mvFin1Equiv (mvUnivariateResultant j
    (mvUnivariateResultant i p₁ q₁) (mvUnivariateResultant i p₂ q₂))

theorem iteratedResultant3_def {R : Type*} [CommRing R] (i : Fin 3) (j : Fin 2)
    (p₁ q₁ p₂ q₂ : MvPolynomial (Fin 3) R) : iteratedResultant3 i j p₁ q₁ p₂ q₂ =
      mvFin1Equiv (mvUnivariateResultant j
        (mvUnivariateResultant i p₁ q₁) (mvUnivariateResultant i p₂ q₂)) := by rfl

/-! ### Internal degree, ideal, and resultant helpers -/

private lemma natDegree_linear_le {R : Type*} [CommRing R] (b c : R) :
    (Polynomial.C b * Polynomial.X + Polynomial.C c).natDegree ≤ 1 :=
  le_trans (Polynomial.natDegree_add_le _ _)
    (max_le (by simpa using Polynomial.natDegree_C_mul_X_pow_le b 1) (by simp))

private lemma natDegree_quad_le {R : Type*} [CommRing R] (a b c : R) :
    (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
      Polynomial.C c).natDegree ≤ 2 := by
  rw [add_assoc]
  exact le_trans (Polynomial.natDegree_add_le _ _)
    (max_le (Polynomial.natDegree_C_mul_X_pow_le a 2)
      (le_trans (natDegree_linear_le b c) (by omega)))

private lemma natDegree_quad_of_ne_zero {R : Type*} [CommRing R] {a b c : R}
    (ha : a ≠ 0) : (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
      Polynomial.C c).natDegree = 2 := by
  have h1 := natDegree_linear_le b c; have h2 := Polynomial.natDegree_C_mul_X_pow 2 a ha
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> omega

private lemma coeff_quad_two {R : Type*} [CommRing R] (a b c : R) :
    (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
      Polynomial.C c).coeff 2 = a := by
  have hlt : (Polynomial.C b * Polynomial.X + Polynomial.C c).natDegree < 2 :=
    lt_of_le_of_lt (natDegree_linear_le b c) (by omega)
  rw [add_assoc, Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt hlt]; simp

private lemma natDegree_quartic_of_ne_zero {R : Type*} [CommRing R]
    {a₄ a₃ a₂ a₁ a₀ : R} (ha : a₄ ≠ 0) :
    (Polynomial.C a₄ * Polynomial.X ^ 4 + Polynomial.C a₃ * Polynomial.X ^ 3 +
      Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X +
      Polynomial.C a₀).natDegree = 4 := by
  have hlow : (Polynomial.C a₃ * Polynomial.X ^ 3 + (Polynomial.C a₂ * Polynomial.X ^ 2 +
      (Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀))).natDegree ≤ 3 :=
    le_trans (Polynomial.natDegree_add_le _ _) (max_le (Polynomial.natDegree_C_mul_X_pow_le a₃ 3)
      (by rw [← add_assoc]; exact le_trans (natDegree_quad_le a₂ a₁ a₀) (by omega)))
  have htop := Polynomial.natDegree_C_mul_X_pow 4 a₄ ha
  rw [show Polynomial.C a₄ * Polynomial.X ^ 4 + Polynomial.C a₃ * Polynomial.X ^ 3 +
      Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀ =
      Polynomial.C a₄ * Polynomial.X ^ 4 + (Polynomial.C a₃ * Polynomial.X ^ 3 +
        (Polynomial.C a₂ * Polynomial.X ^ 2 + (Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀)))
      by ring, Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> omega

private lemma mem_span3_of_eq {R : Type*} [CommRing R] {p a b c : R} (u v w : R)
    (h : p = u * a + v * b + w * c) : p ∈ (Ideal.span ({a, b, c} : Set R) : Set R) := by
  rw [SetLike.mem_coe, h]
  exact add_mem (add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

private lemma resultant_X_add_C_left_quad {R : Type*} [CommRing R] [Nontrivial R]
    {r a b c : R} (ha : a ≠ 0) :
    (Polynomial.X + Polynomial.C r).resultant
      (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) =
      a * r ^ 2 - b * r + c := by
  have hgd := natDegree_quad_of_ne_zero (b := b) (c := c) ha
  rw [Polynomial.resultant.eq_def, Polynomial.natDegree_X_add_C r, hgd,
    ← Polynomial.resultant.eq_def, Polynomial.resultant_X_add_C_left (hg := le_of_eq hgd)]
  simp; ring

private lemma resultant_quad_X_add_C_right {R : Type*} [CommRing R] [Nontrivial R]
    {a b c r : R} (ha : a ≠ 0) :
    (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
      Polynomial.C c).resultant (Polynomial.X + Polynomial.C r) = a * r ^ 2 - b * r + c := by
  have hfd := natDegree_quad_of_ne_zero (b := b) (c := c) ha
  rw [Polynomial.resultant.eq_def, hfd, Polynomial.natDegree_X_add_C r,
    ← Polynomial.resultant.eq_def, Polynomial.resultant_X_add_C_right (hf := le_of_eq hfd)]
  simp; ring

private lemma resultant_X_sq_add_C_quad {R : Type*} [CommRing R] [IsDomain R]
    {c₁ a₂ b₂ c₂ : R} (ha₂ : a₂ ≠ 0) (hb₂ : b₂ ≠ 0) :
    (Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X +
      Polynomial.C c₁).resultant
      (Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C b₂ * Polynomial.X + Polynomial.C c₂) =
      (c₂ - a₂ * c₁) ^ 2 + b₂ ^ 2 * c₁ := by
  set P := Polynomial.C (1 : R) * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X +
    Polynomial.C c₁
  set Q := Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C b₂ * Polynomial.X + Polynomial.C c₂
  set L := Polynomial.C b₂ * Polynomial.X + Polynomial.C (c₂ - a₂ * c₁)
  have hPdeg : P.natDegree = 2 := natDegree_quad_of_ne_zero one_ne_zero
  have hQdeg : Q.natDegree = 2 := natDegree_quad_of_ne_zero ha₂
  have hLdeg : L.natDegree ≤ 1 := natDegree_linear_le b₂ (c₂ - a₂ * c₁)
  have h21 : P.resultant L 2 2 = P.resultant L 2 1 := by
    simpa [P, coeff_quad_two] using
      Polynomial.resultant_add_right_deg (f := P) (g := L) (m := 2) (n := 1) 1 hLdeg
  rw [Polynomial.resultant.eq_def, hPdeg, hQdeg, ← Polynomial.resultant.eq_def,
    show Q = L + P * Polynomial.C a₂ by simp [P, Q, L]; ring,
    Polynomial.resultant_add_mul_right (hp := by simp) (hf := le_of_eq hPdeg), h21]
  have h1 : (Polynomial.C (b₂ ^ 2) * P).resultant L 2 1 = b₂ ^ 2 * P.resultant L 2 1 := by
    simpa using Polynomial.resultant_C_mul_left (f := P) (g := L) (m := 2) (n := 1) (b₂ ^ 2)
  have h2 : (Polynomial.C (b₂ ^ 2) * P).resultant L 2 1 =
      b₂ ^ 2 * ((c₂ - a₂ * c₁) ^ 2 + b₂ ^ 2 * c₁) := by
    rw [show Polynomial.C (b₂ ^ 2) * P = Polynomial.C ((c₂ - a₂ * c₁) ^ 2 + b₂ ^ 2 * c₁) +
        L * (Polynomial.C b₂ * Polynomial.X + Polynomial.C (-(c₂ - a₂ * c₁))) by
      simp [P, L]; ring,
      Polynomial.resultant_add_mul_left (hk := by
        have := natDegree_linear_le b₂ (-(c₂ - a₂ * c₁)); omega) (hg := hLdeg),
      Polynomial.resultant_C_left, show L.coeff 1 = b₂ by simp [L]]
    ring
  exact mul_left_cancel₀ (pow_ne_zero 2 hb₂) (h1.symm.trans h2)

private lemma map_mvFin1Equiv_resultant (j : Fin 2) (p q : MvPolynomial (Fin 2) ℤ) :
    mvFin1Equiv (mvUnivariateResultant j p q) =
      Polynomial.resultant
        ((toUnivariateAt j p).map (mvFin1Equiv (R := ℤ)).toRingEquiv.toRingHom)
        ((toUnivariateAt j q).map (mvFin1Equiv (R := ℤ)).toRingEquiv.toRingHom) := by
  let φ : MvPolynomial (Fin 1) ℤ →+* Polynomial ℤ := (mvFin1Equiv (R := ℤ)).toRingEquiv.toRingHom
  have hmap := Polynomial.resultant_map_map (toUnivariateAt j p) (toUnivariateAt j q)
    (toUnivariateAt j p).natDegree (toUnivariateAt j q).natDegree φ
  rw [mvUnivariateResultant]; change φ _ = _
  rw [← hmap, Polynomial.resultant.eq_def (f := (toUnivariateAt j p).map φ),
    Polynomial.natDegree_map_eq_of_injective mvFin1Equiv.injective,
    Polynomial.natDegree_map_eq_of_injective mvFin1Equiv.injective, ← Polynomial.resultant.eq_def]

@[local simp] private lemma toUniv2_X0 :
    toUnivariateAt (R := ℤ) (2 : Fin 3) (X 0) = Polynomial.C (X 0) :=
  toUnivariateAt_X_below (m := 0) (by decide)
@[local simp] private lemma toUniv2_X1 :
    toUnivariateAt (R := ℤ) (2 : Fin 3) (X 1) = Polynomial.C (X 1) :=
  toUnivariateAt_X_below (m := 1) (by decide)
@[local simp] private lemma toUniv1_X0 :
    toUnivariateAt (R := ℤ) (1 : Fin 2) (X 0) = Polynomial.C (X 0) :=
  toUnivariateAt_X_below (m := 0) (by decide)
@[local simp] private lemma toUniv0_X1 :
    toUnivariateAt (R := ℤ) (0 : Fin 3) (X 1) = Polynomial.C (X 0) :=
  toUnivariateAt_X_above (i := 0) (m := 0) (by decide)
@[local simp] private lemma toUniv0_X2 :
    toUnivariateAt (R := ℤ) (0 : Fin 3) (X 2) = Polynomial.C (X 1) :=
  toUnivariateAt_X_above (i := 0) (m := 1) (by decide)
@[local simp] private lemma toUniv0_fin2_X1 :
    toUnivariateAt (R := ℤ) (0 : Fin 2) (X 1) = Polynomial.C (X 0) :=
  toUnivariateAt_X_above (i := 0) (m := 0) (by decide)
@[local simp] private lemma map_zy_X0 :
    (mvFin1Equiv (R := ℤ)).toRingEquiv.toRingHom (X 0) = Polynomial.X := mvFin1Equiv_X_zero

/-! ### Subsection 3.1: Ordering `z ≻ y ≻ x` -/

/-- Genuine resultant factor `(x^2 + x + 1)(x^2 + x - 1)` in `ℤ[x]`. -/
noncomputable def genuineFactorX : Polynomial ℤ :=
  (Polynomial.X ^ 2 + Polynomial.X + 1) * (Polynomial.X ^ 2 + Polynomial.X - 1)

/-- Spurious factor `x (5 x^3 + 6 x^2 - 3 x - 2)` of `res_y(res_z(f,g), res_z(f,h))` in `ℤ[x]`. -/
noncomputable def spuriousFactorFG_FH : Polynomial ℤ :=
  Polynomial.X * (5 * Polynomial.X ^ 3 + 6 * Polynomial.X ^ 2 - 3 * Polynomial.X - 2)

/-- Spurious factor `5 x^4 + 6 x^3 + x^2 - 1` of `res_y(res_z(f,g), res_z(g,h))` in `ℤ[x]`. -/
noncomputable def spuriousFactorFG_GH : Polynomial ℤ :=
  5 * Polynomial.X ^ 4 + 6 * Polynomial.X ^ 3 + Polynomial.X ^ 2 - 1

theorem genuineFactorX_def : genuineFactorX =
    (Polynomial.X ^ 2 + Polynomial.X + 1) * (Polynomial.X ^ 2 + Polynomial.X - 1) := by rfl
theorem spuriousFactorFG_FH_def : spuriousFactorFG_FH =
    Polynomial.X * (5 * Polynomial.X ^ 3 + 6 * Polynomial.X ^ 2 - 3 * Polynomial.X - 2) := by rfl
theorem spuriousFactorFG_GH_def : spuriousFactorFG_GH =
    5 * Polynomial.X ^ 4 + 6 * Polynomial.X ^ 3 + Polynomial.X ^ 2 - 1 := by rfl

/-- Iterated resultant `res_y(res_z(f, g), res_z(f, h))` under `z ≻ y ≻ x`. -/
noncomputable def iteratedRes_zy_fg_fh : Polynomial ℤ :=
  iteratedResultant3 2 1 sec3PolyF sec3PolyG sec3PolyF sec3PolyH

/-- Iterated resultant `res_y(res_z(f, g), res_z(g, h))` under `z ≻ y ≻ x`. -/
noncomputable def iteratedRes_zy_fg_gh : Polynomial ℤ :=
  iteratedResultant3 2 1 sec3PolyF sec3PolyG sec3PolyG sec3PolyH

/-- Iterated resultant `res_y(res_z(f, h), res_z(g, h))` under `z ≻ y ≻ x`. -/
noncomputable def iteratedRes_zy_fh_gh : Polynomial ℤ :=
  iteratedResultant3 2 1 sec3PolyF sec3PolyH sec3PolyG sec3PolyH

private lemma toUnivariateAt2_sec3PolyF : toUnivariateAt (2 : Fin 3) sec3PolyF =
    Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C 1 * Polynomial.X +
      Polynomial.C (X 1 ^ 2 + X 0 - 1) := by simp [sec3PolyF]; ring

private lemma toUnivariateAt2_sec3PolyG : toUnivariateAt (2 : Fin 3) sec3PolyG =
    Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X +
      Polynomial.C (-X 0 ^ 2 + X 1 ^ 2 - 1) := by simp [sec3PolyG]; ring

private lemma toUnivariateAt2_sec3PolyH :
    toUnivariateAt (2 : Fin 3) sec3PolyH = Polynomial.X + Polynomial.C (X 0 ^ 2 + X 1) := by
  simp [sec3PolyH]; ring

private lemma resZ_fg_eq :
    mvUnivariateResultant 2 sec3PolyF sec3PolyG = X 1 ^ 2 + (X 0 ^ 4 + 2 * X 0 ^ 3 - 1) := by
  rw [mvUnivariateResultant, toUnivariateAt2_sec3PolyF, toUnivariateAt2_sec3PolyG]
  set fz := Polynomial.C (1 : MvPolynomial (Fin 2) ℤ) * Polynomial.X ^ 2 +
    Polynomial.C 1 * Polynomial.X + Polynomial.C (X 1 ^ 2 + X 0 - 1)
  set gz := Polynomial.C (1 : MvPolynomial (Fin 2) ℤ) * Polynomial.X ^ 2 +
    Polynomial.C 0 * Polynomial.X + Polynomial.C (-X 0 ^ 2 + X 1 ^ 2 - 1)
  have hfd : fz.natDegree = 2 := natDegree_quad_of_ne_zero one_ne_zero
  have hgd : gz.natDegree = 2 := natDegree_quad_of_ne_zero one_ne_zero
  rw [Polynomial.resultant.eq_def, hfd, hgd, ← Polynomial.resultant.eq_def,
    show fz = (Polynomial.X + Polynomial.C (X 0 ^ 2 + X 0)) + gz * 1 by simp [fz, gz]; ring,
    Polynomial.resultant_add_mul_left (hk := by simp) (hg := le_of_eq hgd),
    Polynomial.resultant_succ_left_deg (hf := le_of_eq (Polynomial.natDegree_X_add_C _)),
    Polynomial.resultant_X_add_C_left (hg := le_of_eq hgd), coeff_quad_two]
  simp [gz]; ring

private lemma resZ_fh_eq : mvUnivariateResultant 2 sec3PolyF sec3PolyH =
    2 * X 1 ^ 2 + (2 * X 0 ^ 2 - 1) * X 1 + (X 0 ^ 4 - X 0 ^ 2 + X 0 - 1) := by
  rw [mvUnivariateResultant, toUnivariateAt2_sec3PolyF, toUnivariateAt2_sec3PolyH,
    resultant_quad_X_add_C_right one_ne_zero]; ring

private lemma resZ_gh_eq : mvUnivariateResultant 2 sec3PolyG sec3PolyH =
    2 * X 1 ^ 2 + 2 * X 0 ^ 2 * X 1 + (X 0 ^ 4 - X 0 ^ 2 - 1) := by
  rw [mvUnivariateResultant, toUnivariateAt2_sec3PolyG, toUnivariateAt2_sec3PolyH,
    resultant_quad_X_add_C_right one_ne_zero]; ring

private lemma map_zy_fg :
    (toUnivariateAt 1 (X 1 ^ 2 + (X 0 ^ 4 + 2 * X 0 ^ 3 - 1 : MvPolynomial (Fin 2) ℤ))).map
      (mvFin1Equiv (R := ℤ)).toRingEquiv.toRingHom =
      Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X +
        Polynomial.C (Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 - 1) := by
  simp [map_ofNat]

private lemma map_zy_fh :
    (toUnivariateAt 1 (2 * X 1 ^ 2 + (2 * X 0 ^ 2 - 1) * X 1 +
      (X 0 ^ 4 - X 0 ^ 2 + X 0 - 1 : MvPolynomial (Fin 2) ℤ))).map
      (mvFin1Equiv (R := ℤ)).toRingEquiv.toRingHom =
      Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C (2 * Polynomial.X ^ 2 - 1) * Polynomial.X +
        Polynomial.C (Polynomial.X ^ 4 - Polynomial.X ^ 2 + Polynomial.X - 1) := by
  simp [map_ofNat]

private lemma map_zy_gh :
    (toUnivariateAt 1 (2 * X 1 ^ 2 + 2 * X 0 ^ 2 * X 1 +
      (X 0 ^ 4 - X 0 ^ 2 - 1 : MvPolynomial (Fin 2) ℤ))).map
      (mvFin1Equiv (R := ℤ)).toRingEquiv.toRingHom =
      Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C (2 * Polynomial.X ^ 2) * Polynomial.X +
        Polynomial.C (Polynomial.X ^ 4 - Polynomial.X ^ 2 - 1) := by
  simp [map_ofNat]

/-- **Equation (3.1)**: expanded and factored forms of
`res_y(res_z(f, g), res_z(f, h))` under `z ≻ y ≻ x`. -/
theorem iteratedRes_zy_fg_fh_eq :
    iteratedRes_zy_fg_fh =
      5 * Polynomial.X ^ 8 + 16 * Polynomial.X ^ 7 + 14 * Polynomial.X ^ 6 -
        2 * Polynomial.X ^ 5 - 12 * Polynomial.X ^ 4 - 8 * Polynomial.X ^ 3 +
        3 * Polynomial.X ^ 2 + 2 * Polynomial.X ∧
    iteratedRes_zy_fg_fh = spuriousFactorFG_FH * genuineFactorX := by
  have hb : (2 * Polynomial.X ^ 2 - 1 : Polynomial ℤ) ≠ 0 := fun h ↦ by
    have := congr_arg (fun p : Polynomial ℤ ↦ p.coeff 0) h; norm_num at this
  have hexp : iteratedRes_zy_fg_fh = 5 * Polynomial.X ^ 8 + 16 * Polynomial.X ^ 7 +
      14 * Polynomial.X ^ 6 - 2 * Polynomial.X ^ 5 - 12 * Polynomial.X ^ 4 -
      8 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 + 2 * Polynomial.X := by
    rw [iteratedRes_zy_fg_fh, iteratedResultant3, map_mvFin1Equiv_resultant, resZ_fg_eq,
      resZ_fh_eq, map_zy_fg, map_zy_fh, resultant_X_sq_add_C_quad (by norm_num) hb]; ring
  exact ⟨hexp, hexp.trans (by rw [spuriousFactorFG_FH, genuineFactorX]; ring)⟩

/-- **Equation (3.2)**: expanded and factored forms of
`res_y(res_z(f, g), res_z(g, h))` under `z ≻ y ≻ x`. -/
theorem iteratedRes_zy_fg_gh_eq :
    iteratedRes_zy_fg_gh =
      5 * Polynomial.X ^ 8 + 16 * Polynomial.X ^ 7 + 18 * Polynomial.X ^ 6 +
        8 * Polynomial.X ^ 5 - 5 * Polynomial.X ^ 4 - 8 * Polynomial.X ^ 3 -
        2 * Polynomial.X ^ 2 + 1 ∧
    iteratedRes_zy_fg_gh = genuineFactorX * spuriousFactorFG_GH := by
  have hb : (2 * Polynomial.X ^ 2 : Polynomial ℤ) ≠ 0 := fun h ↦ by
    have := congr_arg (fun p : Polynomial ℤ ↦ p.coeff 2) h; norm_num at this
  have hexp : iteratedRes_zy_fg_gh = 5 * Polynomial.X ^ 8 + 16 * Polynomial.X ^ 7 +
      18 * Polynomial.X ^ 6 + 8 * Polynomial.X ^ 5 - 5 * Polynomial.X ^ 4 -
      8 * Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 + 1 := by
    rw [iteratedRes_zy_fg_gh, iteratedResultant3, map_mvFin1Equiv_resultant, resZ_fg_eq,
      resZ_gh_eq, map_zy_fg, map_zy_gh, resultant_X_sq_add_C_quad (by norm_num) hb]; ring
  exact ⟨hexp, hexp.trans (by rw [genuineFactorX, spuriousFactorFG_GH]; ring)⟩

/-- **Equation (3.3)**: expanded and factored forms of
`res_y(res_z(f, h), res_z(g, h))` under `z ≻ y ≻ x`. -/
theorem iteratedRes_zy_fh_gh_eq :
    iteratedRes_zy_fh_gh =
      2 * Polynomial.X ^ 4 + 4 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 - 2 ∧
    iteratedRes_zy_fh_gh = 2 * genuineFactorX := by
  have hexp : iteratedRes_zy_fh_gh =
      2 * Polynomial.X ^ 4 + 4 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 - 2 := by
    rw [iteratedRes_zy_fh_gh, iteratedResultant3, map_mvFin1Equiv_resultant, resZ_fh_eq,
      resZ_gh_eq, map_zy_fh, map_zy_gh]
    set P := Polynomial.C (2 : Polynomial ℤ) * Polynomial.X ^ 2 +
      Polynomial.C (2 * Polynomial.X ^ 2 - 1) * Polynomial.X +
      Polynomial.C (Polynomial.X ^ 4 - Polynomial.X ^ 2 + Polynomial.X - 1)
    set Q := Polynomial.C (2 : Polynomial ℤ) * Polynomial.X ^ 2 +
      Polynomial.C (2 * Polynomial.X ^ 2) * Polynomial.X +
      Polynomial.C (Polynomial.X ^ 4 - Polynomial.X ^ 2 - 1)
    have hPd : P.natDegree = 2 := natDegree_quad_of_ne_zero (by norm_num)
    have hQd : Q.natDegree = 2 := natDegree_quad_of_ne_zero (by norm_num)
    have heq : Polynomial.C (-1 : Polynomial ℤ) * (Polynomial.X - Polynomial.C Polynomial.X) =
        Polynomial.C (-1) * Polynomial.X + Polynomial.C Polynomial.X := by simp; ring
    rw [Polynomial.resultant.eq_def, hPd, hQd, ← Polynomial.resultant.eq_def,
      show P = Polynomial.C (-1 : Polynomial ℤ) * (Polynomial.X - Polynomial.C Polynomial.X) +
          Q * 1 by simp [P, Q]; ring,
      Polynomial.resultant_add_mul_left (hk := by simp) (hg := le_of_eq hQd),
      Polynomial.resultant_succ_left_deg (hf := heq ▸ natDegree_linear_le (-1) Polynomial.X),
      Polynomial.resultant_C_mul_left, Polynomial.resultant_X_sub_C_left (hg := le_of_eq hQd),
      coeff_quad_two]
    simp [Q]; ring
  exact ⟨hexp, hexp.trans (by rw [genuineFactorX]; ring)⟩

/-- `genuineFactorX` divides all three iterated resultants over `ℤ[X]`, and up to rational
constants `iteratedRes_zy_fh_gh` divides both `iteratedRes_zy_fg_fh` and `iteratedRes_zy_fg_gh`
in `ℚ[X]`. -/
theorem genuineFactorX_dvd_and_rat_dvd :
    genuineFactorX ∣ iteratedRes_zy_fg_fh ∧
    genuineFactorX ∣ iteratedRes_zy_fg_gh ∧
    genuineFactorX ∣ iteratedRes_zy_fh_gh ∧
    iteratedRes_zy_fh_gh.map (algebraMap ℤ ℚ) ∣ iteratedRes_zy_fg_fh.map (algebraMap ℤ ℚ) ∧
    iteratedRes_zy_fh_gh.map (algebraMap ℤ ℚ) ∣ iteratedRes_zy_fg_gh.map (algebraMap ℤ ℚ) := by
  have hhalf : (Polynomial.C (1 / 2 : ℚ)) * 2 = 1 := by
    rw [← Polynomial.C_ofNat, ← Polynomial.C_mul]; norm_num
  refine ⟨⟨spuriousFactorFG_FH, by rw [iteratedRes_zy_fg_fh_eq.2, mul_comm]⟩,
    ⟨spuriousFactorFG_GH, iteratedRes_zy_fg_gh_eq.2⟩,
    ⟨2, by rw [iteratedRes_zy_fh_gh_eq.2, mul_comm]⟩,
    ⟨Polynomial.C (1 / 2 : ℚ) * spuriousFactorFG_FH.map (algebraMap ℤ ℚ), ?_⟩,
    ⟨Polynomial.C (1 / 2 : ℚ) * spuriousFactorFG_GH.map (algebraMap ℤ ℚ), ?_⟩⟩ <;>
    simp only [iteratedRes_zy_fg_fh_eq.2, iteratedRes_zy_fg_gh_eq.2, iteratedRes_zy_fh_gh_eq.2,
      Polynomial.map_mul, Polynomial.map_ofNat]
  · linear_combination (genuineFactorX.map (algebraMap ℤ ℚ)) *
      (spuriousFactorFG_FH.map (algebraMap ℤ ℚ)) * hhalf.symm
  · linear_combination (genuineFactorX.map (algebraMap ℤ ℚ)) *
      (spuriousFactorFG_GH.map (algebraMap ℤ ℚ)) * hhalf.symm

/-! ### Equation (3.4): Plex Gröbner basis ideal and elimination ideal under `z ≻ y ≻ x` -/

/-- **Equation (3.4)**: In `ℤ[x, y, z]`, the ideal generated by `f, g, h` equals the ideal
generated by the plex Gröbner basis `{(x^2 + x + 1)(x^2 + x - 1), y - x, x^2 + x + z}`. -/
theorem span_sec3_eq_plex_zyx :
    Ideal.span ({sec3PolyF, sec3PolyG, sec3PolyH} : Set (MvPolynomial (Fin 3) ℤ)) =
      Ideal.span {(X 0 ^ 2 + X 0 + 1) * (X 0 ^ 2 + X 0 - 1), X 1 - X 0, X 0 ^ 2 + X 0 + X 2} := by
  set b₁ : MvPolynomial (Fin 3) ℤ := (X 0 ^ 2 + X 0 + 1) * (X 0 ^ 2 + X 0 - 1)
  set b₂ : MvPolynomial (Fin 3) ℤ := X 1 - X 0
  set b₃ : MvPolynomial (Fin 3) ℤ := X 0 ^ 2 + X 0 + X 2
  apply le_antisymm <;> rw [Ideal.span_le, Set.insert_subset_iff, Set.insert_subset_iff,
    Set.singleton_subset_iff]
  · exact ⟨mem_span3_of_eq 1 (X 0 + X 1) (X 2 - X 0 ^ 2 - X 0 + 1)
        (by simp only [sec3PolyF, b₁, b₂, b₃]; ring),
      mem_span3_of_eq 1 (X 0 + X 1) (X 2 - X 0 ^ 2 - X 0)
        (by simp only [sec3PolyG, b₁, b₂, b₃]; ring),
      mem_span3_of_eq 0 1 1 (by simp only [sec3PolyH, b₁, b₂, b₃]; ring)⟩
  · exact ⟨mem_span3_of_eq ((X 0 + X 1) - (X 2 - X 0 ^ 2 - X 0))
        (1 - (X 0 + X 1) + (X 2 - X 0 ^ 2 - X 0)) (-(X 0 + X 1))
        (by simp only [sec3PolyF, sec3PolyG, sec3PolyH, b₁]; ring),
      mem_span3_of_eq (-1) 1 1 (by simp only [sec3PolyF, sec3PolyG, sec3PolyH, b₂]; ring),
      mem_span3_of_eq 1 (-1) 0 (by simp only [sec3PolyF, sec3PolyG, b₃]; ring)⟩

/-- The `x`-elimination ideal `(f, g, h) ∩ ℤ[x]` is generated by `genuineFactorX`. -/
theorem comap_X0_span_sec3_eq :
    Ideal.comap (Polynomial.aeval (X 0 : MvPolynomial (Fin 3) ℤ)).toRingHom
      (Ideal.span {sec3PolyF, sec3PolyG, sec3PolyH}) = Ideal.span {genuineFactorX} := by
  rw [span_sec3_eq_plex_zyx]; apply le_antisymm
  · intro p hp
    let φ : MvPolynomial (Fin 3) ℤ →+* Polynomial ℤ :=
      (aeval ![Polynomial.X, Polynomial.X, -(Polynomial.X ^ 2 + Polynomial.X)]).toRingHom
    have hsub : Ideal.span
        ({(X 0 ^ 2 + X 0 + 1) * (X 0 ^ 2 + X 0 - 1), X 1 - X 0, X 0 ^ 2 + X 0 + X 2} :
          Set (MvPolynomial (Fin 3) ℤ)) ≤ Ideal.comap φ (Ideal.span {genuineFactorX}) := by
      rw [Ideal.span_le, Set.insert_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨?_, ?_, ?_⟩ <;> simp only [SetLike.mem_coe, Ideal.mem_comap]
      · rw [show φ ((X 0 ^ 2 + X 0 + 1) * (X 0 ^ 2 + X 0 - 1)) = genuineFactorX by
          simp [φ, genuineFactorX]]
        exact Ideal.subset_span (Set.mem_singleton _)
      · rw [show φ (X 1 - X 0) = 0 by simp [φ]]; exact Ideal.zero_mem _
      · rw [show φ (X 0 ^ 2 + X 0 + X 2) = 0 by simp [φ]]; exact Ideal.zero_mem _
    have hp' := Ideal.mem_comap.1 (hsub (Ideal.mem_comap.1 hp))
    have hcomp : φ.comp (Polynomial.aeval (X 0 : MvPolynomial (Fin 3) ℤ)).toRingHom =
        RingHom.id (Polynomial ℤ) := Polynomial.ringHom_ext' (by ext; simp) (by simp [φ])
    simpa using (congr_arg (· ∈ Ideal.span {genuineFactorX}) (RingHom.congr_fun hcomp p)).mp hp'
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
      show (Polynomial.aeval (X 0 : MvPolynomial (Fin 3) ℤ)).toRingHom genuineFactorX =
        (X 0 ^ 2 + X 0 + 1) * (X 0 ^ 2 + X 0 - 1) by simp [genuineFactorX]]
    exact Ideal.subset_span (by simp)

/-! ### Equations (3.5) and (3.6): Genuine and spurious complex root loci -/

/-- Simultaneous zero locus of `f, g, h` over any commutative ring `A` via the plex generators. -/
theorem commonZero_sec3_iff {A : Type*} [CommRing A] (x y z : A) :
    aeval ![x, y, z] sec3PolyF = 0 ∧ aeval ![x, y, z] sec3PolyG = 0 ∧
      aeval ![x, y, z] sec3PolyH = 0 ↔
      (x ^ 2 + x + 1) * (x ^ 2 + x - 1) = 0 ∧ y = x ∧ z = -(x ^ 2 + x) := by
  simp only [aeval_sec3PolyF, aeval_sec3PolyG, aeval_sec3PolyH, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨fun ⟨hf, hg, hh⟩ ↦ ⟨?_, by linear_combination -hf + hg + hh,
    by linear_combination hf - hg⟩,
    fun ⟨hx, hy, hz⟩ ↦ by subst hy hz; exact ⟨by linear_combination hx,
      by linear_combination hx, by ring⟩⟩
  linear_combination (x + y - (z - x ^ 2 - x)) * hf +
    (1 - (x + y) + (z - x ^ 2 - x)) * hg - (x + y) * hh

/-- Complex `x`-coordinates extending to a simultaneous zero `(x, y, z) ∈ ℂ³` of `f, g, h`. -/
def genuineComplexRootSet : Set ℂ :=
  {x : ℂ | ∃ y z : ℂ, aeval ![x, y, z] sec3PolyF = 0 ∧
    aeval ![x, y, z] sec3PolyG = 0 ∧ aeval ![x, y, z] sec3PolyH = 0}

theorem genuineComplexRootSet_def :
    genuineComplexRootSet = {x : ℂ | ∃ y z : ℂ, aeval ![x, y, z] sec3PolyF = 0 ∧
      aeval ![x, y, z] sec3PolyG = 0 ∧ aeval ![x, y, z] sec3PolyH = 0} := by rfl

/-- **Equation (3.5)**: The complex roots of `genuineFactorX` are precisely
the `x`-projections of the common complex zeros of `f, g, h`. -/
theorem genuineRootSet_eq :
    {x : ℂ | Polynomial.aeval x genuineFactorX = 0} = genuineComplexRootSet := by
  ext x; simp only [Set.mem_ofPred_eq, genuineComplexRootSet, genuineFactorX, map_mul, map_add,
    map_sub, map_pow, map_one, Polynomial.aeval_X]
  exact ⟨fun hx ↦ ⟨x, -(x ^ 2 + x), (commonZero_sec3_iff x x (-(x ^ 2 + x))).2 ⟨hx, rfl, rfl⟩⟩,
    fun ⟨y, z, hxyz⟩ ↦ ((commonZero_sec3_iff x y z).1 hxyz).1⟩

private lemma two_mul_sq_sub_one_ne_zero_of_spurious {x : ℂ}
    (hx : x * (5 * x ^ 3 + 6 * x ^ 2 - 3 * x - 2) = 0) : 2 * x ^ 2 - 1 ≠ 0 := by
  intro h2; rcases mul_eq_zero.1 hx with rfl | hcub
  · norm_num at h2
  · have hx2 : x = 2 := by linear_combination -2 * hcub + (5 * x + 6) * h2
    rw [hx2] at h2; norm_num at h2

private lemma genuine_ne_zero_of_spurious {x : ℂ}
    (hx : x * (5 * x ^ 3 + 6 * x ^ 2 - 3 * x - 2) = 0) :
    (x ^ 2 + x + 1) * (x ^ 2 + x - 1) ≠ 0 := by
  intro hgen; rcases mul_eq_zero.1 hx with rfl | hcub
  · norm_num at hgen
  · rcases mul_eq_zero.1 hgen with hplus | hminus
    · have hx1 : 3 * x + 1 = 0 := by linear_combination -hcub / 3 + (5 * x + 1) / 3 * hplus
      have hbad : (7 : ℂ) = 0 := by linear_combination 9 * hplus - (3 * x + 2) * hx1
      norm_num at hbad
    · have hx1 : x - 1 = 0 := by linear_combination hcub - (5 * x + 1) * hminus
      have hbad : (1 : ℂ) = 0 := by linear_combination hminus - (x + 2) * hx1
      norm_num at hbad

/-- **Equation (3.6)**: The complex roots of `spuriousFactorFG_FH` equal the
set difference between `{x : ∃ y z₁, f=g=0 ∧ ∃ z₂ ≠ z₁, f=h=0}` and `genuineComplexRootSet`. -/
theorem spuriousRootSet_fg_fh_eq :
    {x : ℂ | Polynomial.aeval x spuriousFactorFG_FH = 0} =
      {x : ℂ | ∃ y : ℂ, ∃ z₁ : ℂ,
        aeval ![x, y, z₁] sec3PolyF = 0 ∧ aeval ![x, y, z₁] sec3PolyG = 0 ∧
        ∃ z₂ : ℂ, z₂ ≠ z₁ ∧ aeval ![x, y, z₂] sec3PolyF = 0 ∧
          aeval ![x, y, z₂] sec3PolyH = 0} \ genuineComplexRootSet := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, spuriousFactorFG_FH, map_mul, map_sub,
    map_add, map_pow, map_ofNat, Polynomial.aeval_X]
  constructor
  · intro hx
    have hngen : x ∉ genuineComplexRootSet := by
      rw [← genuineRootSet_eq]; simpa [genuineFactorX] using genuine_ne_zero_of_spurious hx
    have h2 : 2 * x ^ 2 - 1 ≠ 0 := two_mul_sq_sub_one_ne_zero_of_spurious hx
    let y : ℂ := (x ^ 4 + 4 * x ^ 3 + x ^ 2 - x - 1) / (2 * x ^ 2 - 1)
    have hy_rel : (2 * x ^ 2 - 1) * y = x ^ 4 + 4 * x ^ 3 + x ^ 2 - x - 1 := mul_div_cancel₀ _ h2
    have hRfg : y ^ 2 + x ^ 4 + 2 * x ^ 3 - 1 = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_left (pow_ne_zero 2 h2)
      linear_combination ((2 * x ^ 2 - 1) * y + (x ^ 4 + 4 * x ^ 3 + x ^ 2 - x - 1)) * hy_rel +
        (x ^ 2 + x + 1) * (x ^ 2 + x - 1) * hx
    have hRfh : 2 * y ^ 2 + (2 * x ^ 2 - 1) * y + (x ^ 4 - x ^ 2 + x - 1) = 0 := by
      linear_combination 2 * hRfg + hy_rel
    have hf1 : aeval ![x, y, -(x ^ 2 + x)] sec3PolyF = 0 := by simp; linear_combination hRfg
    have hg1 : aeval ![x, y, -(x ^ 2 + x)] sec3PolyG = 0 := by simp; linear_combination hRfg
    have hf2 : aeval ![x, y, -(x ^ 2 + y)] sec3PolyF = 0 := by simp; linear_combination hRfh
    have hh2 : aeval ![x, y, -(x ^ 2 + y)] sec3PolyH = 0 := by simp
    exact ⟨⟨y, -(x ^ 2 + x), hf1, hg1, -(x ^ 2 + y),
      fun heq ↦ hngen ⟨y, -(x ^ 2 + x), hf1, hg1, heq ▸ hh2⟩, hf2, hh2⟩, hngen⟩
  · rintro ⟨⟨y, z₁, hf1, hg1, z₂, _, hf2, hh2⟩, hngen⟩
    simp only [aeval_sec3PolyF, aeval_sec3PolyG, aeval_sec3PolyH, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at hf1 hg1 hf2 hh2
    have hRfg : y ^ 2 + x ^ 4 + 2 * x ^ 3 - 1 = 0 := by
      linear_combination hg1 - (z₁ - x ^ 2 - x) * (hf1 - hg1)
    have hRfh : 2 * y ^ 2 + (2 * x ^ 2 - 1) * y + (x ^ 4 - x ^ 2 + x - 1) = 0 := by
      linear_combination hf2 - (z₂ - x ^ 2 - y + 1) * hh2
    have hprod : (x * (5 * x ^ 3 + 6 * x ^ 2 - 3 * x - 2)) *
        ((x ^ 2 + x + 1) * (x ^ 2 + x - 1)) = 0 := by
      linear_combination
        (-(2 * x ^ 2 - 1) * y - x ^ 4 - 4 * x ^ 3 - x ^ 2 + x + 1) * (hRfh - 2 * hRfg) +
          (2 * x ^ 2 - 1) ^ 2 * hRfg
    refine (mul_eq_zero.1 hprod).resolve_right fun hgen ↦ hngen ?_
    rw [← genuineRootSet_eq]; simpa [genuineFactorX] using hgen

/-! ### Section 7.1: Real-root decomposition of `genuineFactorX` -/

/-- Section 7.1 note: `x^2 + x + 1` is strictly positive on `ℝ` and hence has no real roots. -/
theorem aeval_real_X_sq_add_X_add_one_pos (x : ℝ) :
    0 < Polynomial.aeval x (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ) := by
  simp only [map_add, map_pow, map_one, Polynomial.aeval_X]; nlinarith [sq_nonneg (x + 1 / 2)]

/-- Section 7.1 note: `x^2 + x - 1` has two distinct real roots `(-1 ± √5) / 2`. -/
theorem exists_distinct_real_roots_X_sq_add_X_sub_one :
    ∃ x₁ x₂ : ℝ, x₁ ≠ x₂ ∧
      Polynomial.aeval x₁ (Polynomial.X ^ 2 + Polynomial.X - 1 : Polynomial ℤ) = 0 ∧
      Polynomial.aeval x₂ (Polynomial.X ^ 2 + Polynomial.X - 1 : Polynomial ℤ) = 0 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine ⟨(-1 + Real.sqrt 5) / 2, (-1 - Real.sqrt 5) / 2,
    by linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 5)], ?_, ?_⟩ <;>
    (simp only [map_sub, map_add, map_pow, map_one, Polynomial.aeval_X];
      linear_combination hsq / 4)

/-- Over `ℝ`, discarding `x^2 + x + 1` from `genuineFactorX` preserves the exact real
`x`-projection of the simultaneous real zero set of `f, g, h`. -/
theorem genuineRealRootSet_eq :
    {x : ℝ | Polynomial.aeval x genuineFactorX = 0} =
      {x : ℝ | Polynomial.aeval x (Polynomial.X ^ 2 + Polynomial.X - 1 : Polynomial ℤ) = 0} ∧
    {x : ℝ | Polynomial.aeval x (Polynomial.X ^ 2 + Polynomial.X - 1 : Polynomial ℤ) = 0} =
      {x : ℝ | ∃ y z : ℝ, aeval ![x, y, z] sec3PolyF = 0 ∧
        aeval ![x, y, z] sec3PolyG = 0 ∧ aeval ![x, y, z] sec3PolyH = 0} := by
  refine ⟨?_, ?_⟩ <;> ext x
  · have hne := ne_of_gt (aeval_real_X_sq_add_X_add_one_pos x)
    simp only [Set.mem_ofPred_eq, genuineFactorX, map_mul, mul_eq_zero, hne, false_or]
  · have hne : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith [sq_nonneg (x + 1 / 2)]
    simp only [Set.mem_ofPred_eq, map_sub, map_add, map_pow, map_one, Polynomial.aeval_X]
    exact ⟨fun hx ↦ ⟨x, -(x ^ 2 + x), (commonZero_sec3_iff x x (-(x ^ 2 + x))).2
      ⟨mul_eq_zero_of_right _ hx, rfl, rfl⟩⟩,
      fun ⟨y, z, hxyz⟩ ↦ (mul_eq_zero.1 ((commonZero_sec3_iff x y z).1 hxyz).1).resolve_left hne⟩

/-! ### Subsection 3.2: Ordering `x ≻ y ≻ z` -/

/-- Iterated resultant `res_y(res_x(f, g), res_x(f, h))` under `x ≻ y ≻ z`. -/
noncomputable def iteratedRes_xy_fg_fh : Polynomial ℤ :=
  iteratedResultant3 0 0 sec3PolyF sec3PolyG sec3PolyF sec3PolyH

/-- Iterated resultant `res_y(res_x(f, g), res_x(g, h))` under `x ≻ y ≻ z`. -/
noncomputable def iteratedRes_xy_fg_gh : Polynomial ℤ :=
  iteratedResultant3 0 0 sec3PolyF sec3PolyG sec3PolyG sec3PolyH

/-- Iterated resultant `res_y(res_x(h, g), res_x(f, h))` under `x ≻ y ≻ z`. -/
noncomputable def iteratedRes_xy_hg_fh : Polynomial ℤ :=
  iteratedResultant3 0 0 sec3PolyH sec3PolyG sec3PolyF sec3PolyH

private lemma toUnivariateAt0_sec3PolyF : toUnivariateAt (0 : Fin 3) sec3PolyF =
    Polynomial.X + Polynomial.C (X 0 ^ 2 + X 1 ^ 2 + X 1 - 1) := by simp [sec3PolyF]; ring

private lemma toUnivariateAt0_sec3PolyG : toUnivariateAt (0 : Fin 3) sec3PolyG =
    Polynomial.C (-1 : MvPolynomial (Fin 2) ℤ) * Polynomial.X ^ 2 +
      Polynomial.C 0 * Polynomial.X + Polynomial.C (X 0 ^ 2 + X 1 ^ 2 - 1) := by
  simp [sec3PolyG]; ring

private lemma toUnivariateAt0_sec3PolyH : toUnivariateAt (0 : Fin 3) sec3PolyH =
    Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X +
      Polynomial.C (X 0 + X 1) := by simp [sec3PolyH]; ring

private lemma resX_fg_eq : mvUnivariateResultant 0 sec3PolyF sec3PolyG =
    -(X 0 ^ 2 + X 1 ^ 2 + X 1 - 1) ^ 2 + (X 0 ^ 2 + X 1 ^ 2 - 1) := by
  rw [mvUnivariateResultant, toUnivariateAt0_sec3PolyF, toUnivariateAt0_sec3PolyG,
    resultant_X_add_C_left_quad (by norm_num)]; ring

private lemma resX_fh_eq : mvUnivariateResultant 0 sec3PolyF sec3PolyH =
    (X 0 ^ 2 + X 1 ^ 2 + X 1 - 1) ^ 2 + X 0 + X 1 := by
  rw [mvUnivariateResultant, toUnivariateAt0_sec3PolyF, toUnivariateAt0_sec3PolyH,
    resultant_X_add_C_left_quad one_ne_zero]; ring

private lemma resX_gh_eq :
    mvUnivariateResultant 0 sec3PolyG sec3PolyH = (X 0 ^ 2 + X 0 + X 1 ^ 2 + X 1 - 1) ^ 2 := by
  rw [mvUnivariateResultant, toUnivariateAt0_sec3PolyG, toUnivariateAt0_sec3PolyH]
  set gx := Polynomial.C (-1 : MvPolynomial (Fin 2) ℤ) * Polynomial.X ^ 2 +
    Polynomial.C 0 * Polynomial.X + Polynomial.C (X 0 ^ 2 + X 1 ^ 2 - 1)
  set hx := Polynomial.C (1 : MvPolynomial (Fin 2) ℤ) * Polynomial.X ^ 2 +
    Polynomial.C 0 * Polynomial.X + Polynomial.C (X 0 + X 1)
  have hgd : gx.natDegree = 2 := natDegree_quad_of_ne_zero (by norm_num)
  have hhd : hx.natDegree = 2 := natDegree_quad_of_ne_zero one_ne_zero
  rw [Polynomial.resultant.eq_def, hgd, hhd, ← Polynomial.resultant.eq_def,
    show gx = Polynomial.C (X 0 ^ 2 + X 0 + X 1 ^ 2 + X 1 - 1) + hx * (-1) by simp [gx, hx]; ring,
    Polynomial.resultant_add_mul_left (hk := by simp) (hg := le_of_eq hhd),
    Polynomial.resultant_C_left, coeff_quad_two]; ring

private lemma resX_hg_eq :
    mvUnivariateResultant 0 sec3PolyH sec3PolyG = (X 0 ^ 2 + X 0 + X 1 ^ 2 + X 1 - 1) ^ 2 := by
  have hdG : (toUnivariateAt 0 sec3PolyG).natDegree = 2 := by
    rw [toUnivariateAt0_sec3PolyG]; exact natDegree_quad_of_ne_zero (by norm_num)
  have hdH : (toUnivariateAt 0 sec3PolyH).natDegree = 2 := by
    rw [toUnivariateAt0_sec3PolyH]; exact natDegree_quad_of_ne_zero one_ne_zero
  rw [mvUnivariateResultant, Polynomial.resultant.eq_def, hdH, hdG,
    ← Polynomial.resultant.eq_def, Polynomial.resultant_comm, ← resX_gh_eq,
    mvUnivariateResultant, Polynomial.resultant.eq_def, hdG, hdH, ← Polynomial.resultant.eq_def]
  ring

private noncomputable def sec3PolyQ : Polynomial (Polynomial ℤ) :=
  Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C 1 * Polynomial.X +
    Polynomial.C (Polynomial.X ^ 2 + Polynomial.X - 1)

private noncomputable def sec3PolySfg : Polynomial (Polynomial ℤ) :=
  Polynomial.C (-1 : Polynomial ℤ) * Polynomial.X ^ 4 + Polynomial.C 0 * Polynomial.X ^ 3 +
    Polynomial.C (-2 * Polynomial.X ^ 2 - 2 * Polynomial.X + 3) * Polynomial.X ^ 2 +
    Polynomial.C 0 * Polynomial.X +
    Polynomial.C (-(Polynomial.X ^ 2 + Polynomial.X - 1) ^ 2 + Polynomial.X ^ 2 - 1)

private noncomputable def sec3PolySfh : Polynomial (Polynomial ℤ) :=
  Polynomial.C (1 : Polynomial ℤ) * Polynomial.X ^ 4 + Polynomial.C 0 * Polynomial.X ^ 3 +
    Polynomial.C (2 * Polynomial.X ^ 2 + 2 * Polynomial.X - 2) * Polynomial.X ^ 2 +
    Polynomial.C 1 * Polynomial.X +
    Polynomial.C ((Polynomial.X ^ 2 + Polynomial.X - 1) ^ 2 + Polynomial.X)

private lemma natDegree_sec3PolyQ : sec3PolyQ.natDegree = 2 :=
  natDegree_quad_of_ne_zero one_ne_zero
private lemma coeff_sec3PolyQ_two : sec3PolyQ.coeff 2 = 1 :=
  coeff_quad_two 1 1 (Polynomial.X ^ 2 + Polynomial.X - 1)
private lemma natDegree_sec3PolySfg : sec3PolySfg.natDegree = 4 :=
  natDegree_quartic_of_ne_zero (by norm_num)
private lemma natDegree_sec3PolySfh : sec3PolySfh.natDegree = 4 :=
  natDegree_quartic_of_ne_zero (by norm_num)

private lemma map_Sfg_eq :
    (toUnivariateAt 0 (-(X 0 ^ 2 + X 1 ^ 2 + X 1 - 1 : MvPolynomial (Fin 2) ℤ) ^ 2 +
      (X 0 ^ 2 + X 1 ^ 2 - 1))).map
      (mvFin1Equiv (R := ℤ)).toRingEquiv.toRingHom = sec3PolySfg := by
  simp [sec3PolySfg, map_ofNat]; ring

private lemma map_Sfh_eq :
    (toUnivariateAt 0 ((X 0 ^ 2 + X 1 ^ 2 + X 1 - 1 : MvPolynomial (Fin 2) ℤ) ^ 2 +
      X 0 + X 1)).map
      (mvFin1Equiv (R := ℤ)).toRingEquiv.toRingHom = sec3PolySfh := by
  simp [sec3PolySfh, map_ofNat]; ring

private lemma map_Q2_eq :
    (toUnivariateAt 0 ((X 0 ^ 2 + X 0 + X 1 ^ 2 + X 1 - 1 : MvPolynomial (Fin 2) ℤ) ^ 2)).map
      (mvFin1Equiv (R := ℤ)).toRingEquiv.toRingHom = sec3PolyQ ^ 2 := by simp [sec3PolyQ]; ring

private lemma resultant_sec3PolySfg_Q :
    sec3PolySfg.resultant sec3PolyQ 4 2 = (Polynomial.X ^ 2 - 1) ^ 2 := by
  rw [show sec3PolySfg = Polynomial.C (Polynomial.X ^ 2 - 1) + sec3PolyQ *
      (Polynomial.C (-1 : Polynomial ℤ) * Polynomial.X ^ 2 + Polynomial.C 1 * Polynomial.X +
        Polynomial.C (-(Polynomial.X ^ 2 + Polynomial.X - 1))) by
      simp [sec3PolySfg, sec3PolyQ, map_ofNat]; ring,
    Polynomial.resultant_add_mul_left (hk := Nat.add_le_add_right (natDegree_quad_le _ _ _) 2)
      (hg := le_of_eq natDegree_sec3PolyQ),
    Polynomial.resultant_C_left, coeff_sec3PolyQ_two]; ring

private lemma resultant_Q_sec3PolySfh :
    sec3PolyQ.resultant sec3PolySfh 2 4 = (Polynomial.X ^ 2 - 1) ^ 2 := by
  rw [show sec3PolySfh = Polynomial.C (-(Polynomial.X ^ 2 - 1)) + sec3PolyQ *
      (Polynomial.C (1 : Polynomial ℤ) * Polynomial.X ^ 2 + Polynomial.C (-1) * Polynomial.X +
        Polynomial.C (Polynomial.X ^ 2 + Polynomial.X)) by
      simp [sec3PolySfh, sec3PolyQ, map_ofNat]; ring,
    Polynomial.resultant_add_mul_right (hp := Nat.add_le_add_right (natDegree_quad_le _ _ _) 2)
      (hf := le_of_eq natDegree_sec3PolyQ),
    Polynomial.resultant_C_right, coeff_sec3PolyQ_two]; ring

/-- **Equation (3.7)**: Under `x ≻ y ≻ z`, `res_y(res_x(f, g), res_x(f, h)) = (z^2 - 1)^2`. -/
theorem iteratedRes_xy_fg_fh_eq : iteratedRes_xy_fg_fh = (Polynomial.X ^ 2 - 1) ^ 2 := by
  rw [iteratedRes_xy_fg_fh, iteratedResultant3, map_mvFin1Equiv_resultant, resX_fg_eq,
    resX_fh_eq, map_Sfg_eq, map_Sfh_eq, Polynomial.resultant.eq_def, natDegree_sec3PolySfg,
    natDegree_sec3PolySfh, ← Polynomial.resultant.eq_def,
    show sec3PolySfh = sec3PolyQ + sec3PolySfg * (-1) by
      simp [sec3PolySfh, sec3PolySfg, sec3PolyQ, map_ofNat]; ring,
    Polynomial.resultant_add_mul_right (hp := by simp) (hf := le_of_eq natDegree_sec3PolySfg)]
  have h42 := Polynomial.resultant_add_right_deg (f := sec3PolySfg) (g := sec3PolyQ)
    (m := 4) (n := 2) 2 (le_of_eq natDegree_sec3PolyQ)
  have hcoeff : sec3PolySfg.coeff 4 = -1 := by
    let low := Polynomial.C (-2 * Polynomial.X ^ 2 - 2 * Polynomial.X + 3 : Polynomial ℤ) *
        Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X +
        Polynomial.C (-(Polynomial.X ^ 2 + Polynomial.X - 1) ^ 2 + Polynomial.X ^ 2 - 1)
    have hlow : low.natDegree < 4 := lt_of_le_of_lt (natDegree_quad_le _ _ _) (by omega)
    rw [show sec3PolySfg = Polynomial.C (-1) * Polynomial.X ^ 4 + low by
      simp [sec3PolySfg, low]; ring,
      Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt hlow]; simp
  change sec3PolySfg.resultant sec3PolyQ 4 (2 + 2) = _
  rw [h42, hcoeff, resultant_sec3PolySfg_Q]; ring

/-- **Equation (3.8)**: Under `x ≻ y ≻ z`, `res_y(res_x(f, g), res_x(g, h)) = (z^2 - 1)^4`. -/
theorem iteratedRes_xy_fg_gh_eq : iteratedRes_xy_fg_gh = (Polynomial.X ^ 2 - 1) ^ 4 := by
  have hQlc : sec3PolyQ.leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff, natDegree_sec3PolyQ, coeff_sec3PolyQ_two]
  rw [iteratedRes_xy_fg_gh, iteratedResultant3, map_mvFin1Equiv_resultant, resX_fg_eq,
    resX_gh_eq, map_Sfg_eq, map_Q2_eq, Polynomial.resultant.eq_def, natDegree_sec3PolySfg,
    ← Polynomial.resultant.eq_def,
    Polynomial.resultant_pow_right (hm := le_of_eq natDegree_sec3PolySfg)
      (hg := by rw [hQlc]; norm_num), natDegree_sec3PolyQ, resultant_sec3PolySfg_Q]; ring

/-- **Equation (3.9)**: Under `x ≻ y ≻ z`, `res_y(res_x(h, g), res_x(f, h)) = (z^2 - 1)^4`. -/
theorem iteratedRes_xy_hg_fh_eq : iteratedRes_xy_hg_fh = (Polynomial.X ^ 2 - 1) ^ 4 := by
  have hQlc : sec3PolyQ.leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff, natDegree_sec3PolyQ, coeff_sec3PolyQ_two]
  rw [iteratedRes_xy_hg_fh, iteratedResultant3, map_mvFin1Equiv_resultant, resX_hg_eq,
    resX_fh_eq, map_Q2_eq, map_Sfh_eq, Polynomial.resultant.eq_def, natDegree_sec3PolySfh,
    ← Polynomial.resultant.eq_def,
    Polynomial.resultant_pow_left (hf := by rw [hQlc]; norm_num)
      (hn := le_of_eq natDegree_sec3PolySfh), natDegree_sec3PolyQ, resultant_Q_sec3PolySfh]; ring

/-- **Equation (3.10)**: In `ℤ[x, y, z]`, the ideal generated by `f, g, h` equals the ideal
generated by the `plex(x, y, z)` Gröbner basis `{z^2 - 1, y^2 + y + z, x - y}`. -/
theorem span_sec3_eq_plex_xyz :
    Ideal.span ({sec3PolyF, sec3PolyG, sec3PolyH} : Set (MvPolynomial (Fin 3) ℤ)) =
      Ideal.span {X 2 ^ 2 - 1, X 1 ^ 2 + X 1 + X 2, X 0 - X 1} := by
  rw [span_sec3_eq_plex_zyx]
  set b₁ : MvPolynomial (Fin 3) ℤ := (X 0 ^ 2 + X 0 + 1) * (X 0 ^ 2 + X 0 - 1)
  set b₂ : MvPolynomial (Fin 3) ℤ := X 1 - X 0
  set b₃ : MvPolynomial (Fin 3) ℤ := X 0 ^ 2 + X 0 + X 2
  set c₁ : MvPolynomial (Fin 3) ℤ := X 2 ^ 2 - 1
  set c₂ : MvPolynomial (Fin 3) ℤ := X 1 ^ 2 + X 1 + X 2
  set c₃ : MvPolynomial (Fin 3) ℤ := X 0 - X 1
  apply le_antisymm <;> rw [Ideal.span_le, Set.insert_subset_iff, Set.insert_subset_iff,
    Set.singleton_subset_iff]
  · exact ⟨mem_span3_of_eq 1 (-(c₂ + (X 0 + X 1 + 1) * c₃ - 2 * X 0 ^ 2 - 2 * X 0))
        (-((c₂ + (X 0 + X 1 + 1) * c₃ - 2 * X 0 ^ 2 - 2 * X 0) * (X 0 + X 1 + 1)))
        (by simp only [b₁, c₁, c₂, c₃]; ring),
      mem_span3_of_eq 0 0 (-1) (by simp only [b₂, c₁, c₂, c₃]; ring),
      mem_span3_of_eq 0 1 (X 0 + X 1 + 1) (by simp only [b₃, c₁, c₂, c₃]; ring)⟩
  · exact ⟨mem_span3_of_eq 1 0 (b₃ - 2 * X 0 ^ 2 - 2 * X 0)
        (by simp only [c₁, b₁, b₂, b₃]; ring),
      mem_span3_of_eq 0 (X 0 + X 1 + 1) 1 (by simp only [c₂, b₁, b₂, b₃]; ring),
      mem_span3_of_eq 0 (-1) 0 (by simp only [c₃, b₁, b₂, b₃]; ring)⟩

/-- Under variable ordering `x ≻ y ≻ z`, the complex root set of `(z^2 - 1)^2` coincides with the
exact `z`-projection of the simultaneous complex zero set of `f, g, h` (zero spurious roots). -/
theorem xyzOrdering_rootSet_eq :
    {z : ℂ | Polynomial.aeval z ((Polynomial.X ^ 2 - 1) ^ 2 : Polynomial ℤ) = 0} =
      {z : ℂ | ∃ x y : ℂ, aeval ![x, y, z] sec3PolyF = 0 ∧
        aeval ![x, y, z] sec3PolyG = 0 ∧ aeval ![x, y, z] sec3PolyH = 0} := by
  ext z; simp only [Set.mem_ofPred_eq, map_pow, map_sub, map_one, Polynomial.aeval_X]
  constructor
  · intro hz2
    have hsplit : (z - 1) * (z + 1) = 0 := by linear_combination sq_eq_zero_iff.1 hz2
    rcases mul_eq_zero.1 hsplit with hz1 | hzm1
    · have hz_eq : z = 1 := sub_eq_zero.1 hz1
      subst hz_eq
      let w : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℝ)) / 2
      have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
      have hI3 : (Complex.I * (Real.sqrt 3 : ℝ)) ^ 2 = -3 := by
        rw [mul_pow, Complex.I_sq, h3]; ring
      have hw : w ^ 2 + w + 1 = 0 := by dsimp [w]; linear_combination hI3 / 4
      exact ⟨w, w, (commonZero_sec3_iff w w 1).2
        ⟨mul_eq_zero_of_left hw _, rfl, eq_neg_iff_add_eq_zero.2 (by rw [add_comm]; exact hw)⟩⟩
    · have hz_eq : z = -1 := eq_neg_of_add_eq_zero_left hzm1
      subst hz_eq
      let w : ℂ := (((-1 + Real.sqrt 5) / 2 : ℝ) : ℂ)
      have h5 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by exact_mod_cast Real.sq_sqrt (by norm_num)
      have hw : w ^ 2 + w - 1 = 0 := by dsimp [w]; push_cast; linear_combination h5 / 4
      exact ⟨w, w, (commonZero_sec3_iff w w (-1)).2
        ⟨mul_eq_zero_of_right _ hw, rfl, by linear_combination hw⟩⟩
  · rintro ⟨x, y, hxyz⟩
    rcases (commonZero_sec3_iff x y z).1 hxyz with ⟨hx, _, hz⟩
    rw [show z ^ 2 - 1 = 0 by rw [hz]; linear_combination hx]; ring

end Papers.arxiv_2312_16210
