module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Misael E. Marriaga, Guillermo Vera de Salas, Marta Latorre, Rubén Muñoz Alcázar, "On classical
orthogonal polynomials and the Cholesky factorization of a class of Hankel matrices",
arXiv:2302.12035 (v1), https://arxiv.org/abs/2302.12035. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment

import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Classical Moment Functionals, Distributional Pearson Equations, and Classical Sequences

This module formalizes the foundational theory of real moment functionals, monic orthogonal
polynomial sequences (MOPS), left polynomial multiplication, distributional derivatives,
distributional Pearson equations, and pre-classical and classical moment sequences.

## Main declarations

* `OrthogonalPolynomial.IsPositiveDefinite`,
  `OrthogonalPolynomial.IsPositiveDefinite.isQuasiDefinite`
* `OrthogonalPolynomial.IsMonicOrthogonalFamily`,
  `OrthogonalPolynomial.IsMonicOrthogonalFamily.unique`,
  `OrthogonalPolynomial.isOrthogonalFamily_span_eq_top`
* `OrthogonalPolynomial.mulLeft`, `OrthogonalPolynomial.distDeriv`,
  `OrthogonalPolynomial.distDeriv_mulLeft`, `OrthogonalPolynomial.distDeriv_iterate_apply`
* `OrthogonalPolynomial.IsPearsonEquation`, `OrthogonalPolynomial.IsClassicalFunctional`,
  `OrthogonalPolynomial.IsPearsonEquation.mulLeft_phi`,
  `OrthogonalPolynomial.IsPearsonEquation.mulLeft_phi_pow`
* `OrthogonalPolynomial.hankelMat`, `OrthogonalPolynomial.hankelForm`,
  `OrthogonalPolynomial.isQuasiDefinite_momentFunctional_iff`
* `OrthogonalPolynomial.SatisfiesMomentRecurrence`, `OrthogonalPolynomial.IsPreClassicalSeq`,
  `OrthogonalPolynomial.IsClassicalSeq`
* `OrthogonalPolynomial.satisfiesMomentRecurrence_iff_pearson`,
  `OrthogonalPolynomial.isPreClassicalSeq_iff_pearson`,
  `OrthogonalPolynomial.isClassicalSeq_iff_isClassicalFunctional_and_nondeg`,
  `OrthogonalPolynomial.zero_seq_satisfies_pearson_not_preClassical`
* `OrthogonalPolynomial.diracSeq`, `OrthogonalPolynomial.isPreClassicalSeq_diracSeq`,
  `OrthogonalPolynomial.not_isClassicalSeq_diracSeq`
* `OrthogonalPolynomial.chebyshevUSeq`,
  `OrthogonalPolynomial.satisfiesMomentRecurrence_chebyshevUSeq`,
  `OrthogonalPolynomial.isClassicalSeq_chebyshevUSeq`

## Source correspondence

* Section 2:
  * Positive definiteness and quasi-definiteness: `IsPositiveDefinite`,
    `IsPositiveDefinite.isQuasiDefinite`.
  * MOPS uniqueness and basis/spanning property: `IsMonicOrthogonalFamily`,
    `IsMonicOrthogonalFamily.unique`, `isOrthogonalFamily_span_eq_top`.
  * Left multiplication, distributional derivative, and product rule: `mulLeft`, `distDeriv`,
    `distDeriv_mulLeft`, `distDeriv_iterate_apply`.
  * Pearson equation `\label{pearson}` and classical moment functionals: `IsPearsonEquation`,
    `IsClassicalFunctional`, `IsPearsonEquation.mulLeft_phi`,
    `IsPearsonEquation.mulLeft_phi_pow`.
* Section 3:
  * Definition `\label{def:classical sequence}` and recurrence `\label{eq:ttr-moments}`:
    `SatisfiesMomentRecurrence`, `IsPreClassicalSeq`.
  * Theorem `\label{th:pearson}`: `satisfiesMomentRecurrence_iff_pearson`,
    `isPreClassicalSeq_iff_pearson`, `isClassicalSeq_iff_isClassicalFunctional_and_nondeg`.
  * Hankel matrices `\label{def:Gn}` and Definition `\label{def:bilinearform}`:
    `hankelMat`, `hankelForm`.
  * Dirac delta example: `diracSeq`, `momentFunctional_diracSeq`, `isPreClassicalSeq_diracSeq`,
    `det_hankelMat_diracSeq_eq_zero`, `not_isClassicalSeq_diracSeq`.
  * Definition `\label{def:classical}`: `IsClassicalSeq`, plus non-vacuity witness
    `chebyshevUSeq` (`isClassicalSeq_chebyshevUSeq`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_12035

open PaperLib Polynomial
open scoped Matrix

namespace OrthogonalPolynomial

/-! ### 1. Moment Functionals, Positive Definiteness, and Monic Orthogonal Families -/

/-- A real moment functional `u : ℝ[X] →ₗ[ℝ] ℝ` is *positive definite* if `u (p ^ 2) > 0` for
every nonzero polynomial `p ∈ ℝ[X]`. -/
def IsPositiveDefinite (u : ℝ[X] →ₗ[ℝ] ℝ) : Prop :=
  ∀ p : ℝ[X], p ≠ 0 → 0 < u (p ^ 2)

theorem isPositiveDefinite_def (u : ℝ[X] →ₗ[ℝ] ℝ) :
    IsPositiveDefinite u = ∀ p : ℝ[X], p ≠ 0 → 0 < u (p ^ 2) := rfl

@[simp, grind =] theorem isPositiveDefinite_iff {u : ℝ[X] →ₗ[ℝ] ℝ} :
    IsPositiveDefinite u ↔ ∀ p : ℝ[X], p ≠ 0 → 0 < u (p ^ 2) := Iff.rfl

/-- Every positive definite moment functional on `ℝ[X]` is quasi-definite: each leading principal
Hankel matrix is positive definite and therefore has nonzero determinant. -/
theorem IsPositiveDefinite.isQuasiDefinite {u : ℝ[X] →ₗ[ℝ] ℝ} (hu : IsPositiveDefinite u) :
    Polynomial.IsQuasiDefinite u := by
  intro n
  have hpd : (Polynomial.hankelMatrix u n).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    · let p : ℝ[X] := ∑ i : Fin n, C (x i) * X ^ (i : ℕ)
      have hp_ne : p ≠ 0 := by
        intro hp0
        apply hx
        ext i
        have hcoeff := congrArg (fun q : ℝ[X] ↦ q.coeff (i : ℕ)) hp0
        have hp_coeff : p.coeff (i : ℕ) =
            ∑ j : Fin n, (C (x j) * X ^ (j : ℕ)).coeff (i : ℕ) := by
          simp [p]
        rw [hp_coeff, Polynomial.coeff_zero] at hcoeff
        simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero] at hcoeff
        have hsum : (∑ j : Fin n, if (i : ℕ) = (j : ℕ) then x j else 0) = x i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji
            simp [Fin.val_ne_of_ne hji.symm]
          · intro hi
            exact (hi (Finset.mem_univ i)).elim
        rw [hsum] at hcoeff
        exact hcoeff
      have hquad : star x ⬝ᵥ (Polynomial.hankelMatrix u n *ᵥ x) = u (p ^ 2) := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Polynomial.hankelMatrix_apply,
          Finset.mul_sum, p, sq, Finset.sum_mul, map_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show C (x j) * X ^ (j : ℕ) * (C (x i) * X ^ (i : ℕ)) =
            (x i * x j) • X ^ ((i : ℕ) + (j : ℕ)) by
          rw [smul_eq_C_mul, C_mul, pow_add]; ring, map_smul, smul_eq_mul, add_comm (i : ℕ) (j : ℕ)]
        ring
      rw [hquad]
      exact hu p hp_ne
  exact (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit |>.ne_zero

/-- A sequence `P : ℕ → ℝ[X]` is a *monic orthogonal polynomial sequence* (MOPS) for a moment
functional `u : ℝ[X] →ₗ[ℝ] ℝ` if it is a formal orthogonal family and every `P n` is monic. -/
def IsMonicOrthogonalFamily (u : ℝ[X] →ₗ[ℝ] ℝ) (P : ℕ → ℝ[X]) : Prop :=
  Polynomial.IsOrthogonalFamily u P ∧ ∀ n, (P n).Monic

theorem isMonicOrthogonalFamily_def (u : ℝ[X] →ₗ[ℝ] ℝ) (P : ℕ → ℝ[X]) :
    IsMonicOrthogonalFamily u P = (Polynomial.IsOrthogonalFamily u P ∧ ∀ n, (P n).Monic) := rfl

@[simp, grind =] theorem isMonicOrthogonalFamily_iff {u : ℝ[X] →ₗ[ℝ] ℝ} {P : ℕ → ℝ[X]} :
    IsMonicOrthogonalFamily u P ↔ Polynomial.IsOrthogonalFamily u P ∧ ∀ n, (P n).Monic := Iff.rfl

/-- Any orthogonal polynomial sequence for a real moment functional spans `ℝ[X]`. -/
theorem isOrthogonalFamily_span_eq_top {u : ℝ[X] →ₗ[ℝ] ℝ} {P : ℕ → ℝ[X]}
    (hP : Polynomial.IsOrthogonalFamily u P) :
    Submodule.span ℝ (Set.range P) = ⊤ := by
  let S : Polynomial.Sequence ℝ :=
    { elems' := P
      degree_eq' := fun i ↦ hP.degree_eq i }
  exact S.span fun i ↦ (hP.leadingCoeff_ne_zero i).isUnit

/-- Any two monic orthogonal polynomial sequences for the same real moment functional coincide. -/
theorem IsMonicOrthogonalFamily.unique {u : ℝ[X] →ₗ[ℝ] ℝ} {P Q : ℕ → ℝ[X]}
    (hP : IsMonicOrthogonalFamily u P) (hQ : IsMonicOrthogonalFamily u Q) : P = Q := by
  funext n
  by_contra hne
  have hsub_ne : P n - Q n ≠ 0 := sub_ne_zero.mpr hne
  have hdeg_lt : (P n - Q n).degree < n := by
    have hdegP : (P n).degree = n := hP.1.degree_eq n
    have hdegQ : (Q n).degree = n := hQ.1.degree_eq n
    have hlead : (P n).leadingCoeff = (Q n).leadingCoeff := by
      rw [(hP.2 n).leadingCoeff, (hQ.2 n).leadingCoeff]
    have hlt := Polynomial.degree_sub_lt_left (hdegP.trans hdegQ.symm) (hP.1.ne_zero n) hlead
    rwa [hdegP] at hlt
  suffices hzero : ∀ r : ℝ[X], r.degree < n → (∀ j < n, u (P j * r) = 0) → r = 0 by
    refine hsub_ne (hzero (P n - Q n) hdeg_lt fun j hj ↦ ?_)
    have hPj_deg : (P j).degree < n := by
      rw [hP.1.degree_eq j]; exact Nat.cast_lt.mpr hj
    rw [mul_sub, map_sub, mul_comm (P j) (P n), hP.1.apply_mul_eq_zero_of_degree_lt hPj_deg,
      mul_comm (P j) (Q n), hQ.1.apply_mul_eq_zero_of_degree_lt hPj_deg, sub_self]
  intro r hr hru
  by_contra hr0
  have hr_nat : r.natDegree < n := (Polynomial.natDegree_lt_iff_degree_lt hr0).mpr hr
  let k := r.natDegree
  have hc_ne : r.leadingCoeff / (P k).leadingCoeff ≠ 0 :=
    div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hr0) (hP.1.leadingCoeff_ne_zero k)
  let q := r - C (r.leadingCoeff / (P k).leadingCoeff) * P k
  have hq_deg : q.degree < k := by
    have hdeg1 : (C (r.leadingCoeff / (P k).leadingCoeff) * P k).degree = k := by
      rw [Polynomial.degree_C_mul hc_ne, hP.1.degree_eq k]
    have hdeg_r : r.degree = k := Polynomial.degree_eq_natDegree hr0
    have hlead_match : r.leadingCoeff =
        (C (r.leadingCoeff / (P k).leadingCoeff) * P k).leadingCoeff := by
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        div_mul_cancel₀ _ (hP.1.leadingCoeff_ne_zero k)]
    have hlt := Polynomial.degree_sub_lt_left (hdeg_r.trans hdeg1.symm) hr0 hlead_match
    rwa [hdeg_r] at hlt
  have hPk_r : u (P k * r) = 0 := hru k hr_nat
  have hlead_eq : r = C (r.leadingCoeff / (P k).leadingCoeff) * P k + q := by
    dsimp [q]; ring
  rw [hlead_eq, mul_add, map_add, hP.1.apply_mul_eq_zero_of_degree_lt hq_deg, add_zero,
    show P k * (C (r.leadingCoeff / (P k).leadingCoeff) * P k) =
      (r.leadingCoeff / (P k).leadingCoeff) • (P k ^ 2) by
      rw [smul_eq_C_mul, sq]; ring,
    map_smul, smul_eq_mul] at hPk_r
  exact mul_ne_zero hc_ne (hP.1.apply_sq_ne_zero k) hPk_r

/-! ### 2. Left Multiplication, Distributional Derivative, and Pearson Equation -/

/-- Left multiplication of a moment functional `u : ℝ[X] →ₗ[ℝ] ℝ` by a polynomial `q ∈ ℝ[X]`,
defined by `(mulLeft q u) p = u (q * p)`. -/
def mulLeft (q : ℝ[X]) (u : ℝ[X] →ₗ[ℝ] ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := u (q * p)
  map_add' p₁ p₂ := by rw [mul_add, map_add]
  map_smul' c p := by rw [mul_smul_comm, map_smul, RingHom.id_apply]

theorem mulLeft_def (q : ℝ[X]) (u : ℝ[X] →ₗ[ℝ] ℝ) :
    mulLeft q u = u.comp (LinearMap.mulLeft ℝ q) :=
  LinearMap.ext fun _ ↦ rfl

@[simp, grind =] theorem mulLeft_apply (q : ℝ[X]) (u : ℝ[X] →ₗ[ℝ] ℝ) (p : ℝ[X]) :
    mulLeft q u p = u (q * p) := rfl

@[simp, grind =] theorem mulLeft_one (u : ℝ[X] →ₗ[ℝ] ℝ) : mulLeft 1 u = u :=
  LinearMap.ext fun p ↦ by simp

@[simp, grind =] theorem mulLeft_zero (u : ℝ[X] →ₗ[ℝ] ℝ) : mulLeft 0 u = 0 :=
  LinearMap.ext fun p ↦ by simp

theorem mulLeft_mul (q₁ q₂ : ℝ[X]) (u : ℝ[X] →ₗ[ℝ] ℝ) :
    mulLeft (q₁ * q₂) u = mulLeft q₁ (mulLeft q₂ u) :=
  LinearMap.ext fun p ↦ by
    simp only [mulLeft_apply]
    exact congrArg u (by ring)

theorem mulLeft_add (q₁ q₂ : ℝ[X]) (u : ℝ[X] →ₗ[ℝ] ℝ) :
    mulLeft (q₁ + q₂) u = mulLeft q₁ u + mulLeft q₂ u :=
  LinearMap.ext fun p ↦ by simp [add_mul]

theorem mulLeft_smul (c : ℝ) (q : ℝ[X]) (u : ℝ[X] →ₗ[ℝ] ℝ) :
    mulLeft (c • q) u = c • mulLeft q u :=
  LinearMap.ext fun p ↦ by simp

/-- The distributional derivative `D u` of a moment functional `u : ℝ[X] →ₗ[ℝ] ℝ`, defined by
`(distDeriv u) p = -u (derivative p)`. -/
def distDeriv (u : ℝ[X] →ₗ[ℝ] ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := -u (Polynomial.derivative p)
  map_add' p₁ p₂ := by rw [Polynomial.derivative_add, map_add, neg_add]
  map_smul' c p := by rw [Polynomial.derivative_smul, map_smul, smul_neg, RingHom.id_apply]

theorem distDeriv_def (u : ℝ[X] →ₗ[ℝ] ℝ) :
    distDeriv u = -(u.comp Polynomial.derivative) :=
  LinearMap.ext fun _ ↦ rfl

@[simp, grind =] theorem distDeriv_apply (u : ℝ[X] →ₗ[ℝ] ℝ) (p : ℝ[X]) :
    distDeriv u p = -u (Polynomial.derivative p) := rfl

@[simp, grind =] theorem distDeriv_add (u v : ℝ[X] →ₗ[ℝ] ℝ) :
    distDeriv (u + v) = distDeriv u + distDeriv v :=
  LinearMap.ext fun p ↦ by
    simp only [distDeriv_apply, LinearMap.add_apply]
    ring

@[simp, grind =] theorem distDeriv_smul (c : ℝ) (u : ℝ[X] →ₗ[ℝ] ℝ) :
    distDeriv (c • u) = c • distDeriv u :=
  LinearMap.ext fun p ↦ by simp

/-- Product rule for the distributional derivative: `D (q u) = q' u + q (D u)`. -/
theorem distDeriv_mulLeft (q : ℝ[X]) (u : ℝ[X] →ₗ[ℝ] ℝ) :
    distDeriv (mulLeft q u) = mulLeft (Polynomial.derivative q) u + mulLeft q (distDeriv u) := by
  refine LinearMap.ext fun p ↦ ?_
  simp only [distDeriv_apply, mulLeft_apply, LinearMap.add_apply]
  have h := congrArg u (Polynomial.derivative_mul (f := q) (g := p))
  rw [map_add] at h
  linarith

/-- Iterated distributional derivative: `(D^[k] u) p = (-1)^k * u (derivative^[k] p)`. -/
theorem distDeriv_iterate_apply (k : ℕ) (u : ℝ[X] →ₗ[ℝ] ℝ) (p : ℝ[X]) :
    (distDeriv^[k] u) p = (-1 : ℝ) ^ k * u (Polynomial.derivative^[k] p) := by
  induction k generalizing u p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', distDeriv_apply, ih, Function.iterate_succ_apply,
      pow_succ']
    ring

/-- A moment functional `u : ℝ[X] →ₗ[ℝ] ℝ` satisfies the distributional *Pearson equation* with
polynomials `φ, ψ ∈ ℝ[X]` if `φ ≠ 0`, `deg φ ≤ 2`, `deg ψ = 1`, and `D (φ u) = ψ u`. -/
def IsPearsonEquation (u : ℝ[X] →ₗ[ℝ] ℝ) (φ ψ : ℝ[X]) : Prop :=
  φ ≠ 0 ∧ φ.natDegree ≤ 2 ∧ ψ.natDegree = 1 ∧ distDeriv (mulLeft φ u) = mulLeft ψ u

theorem isPearsonEquation_def (u : ℝ[X] →ₗ[ℝ] ℝ) (φ ψ : ℝ[X]) :
    IsPearsonEquation u φ ψ =
      (φ ≠ 0 ∧ φ.natDegree ≤ 2 ∧ ψ.natDegree = 1 ∧ distDeriv (mulLeft φ u) = mulLeft ψ u) := rfl

@[simp, grind =] theorem isPearsonEquation_iff {u : ℝ[X] →ₗ[ℝ] ℝ} {φ ψ : ℝ[X]} :
    IsPearsonEquation u φ ψ ↔
      φ ≠ 0 ∧ φ.natDegree ≤ 2 ∧ ψ.natDegree = 1 ∧ distDeriv (mulLeft φ u) = mulLeft ψ u :=
  Iff.rfl

/-- A moment functional `u : ℝ[X] →ₗ[ℝ] ℝ` is *classical* if it is quasi-definite and satisfies
a distributional Pearson equation `D (φ u) = ψ u` with `φ ≠ 0`, `deg φ ≤ 2`, and `deg ψ = 1`. -/
def IsClassicalFunctional (u : ℝ[X] →ₗ[ℝ] ℝ) : Prop :=
  Polynomial.IsQuasiDefinite u ∧ ∃ φ ψ : ℝ[X], IsPearsonEquation u φ ψ

theorem isClassicalFunctional_def (u : ℝ[X] →ₗ[ℝ] ℝ) :
    IsClassicalFunctional u =
      (Polynomial.IsQuasiDefinite u ∧ ∃ φ ψ : ℝ[X], IsPearsonEquation u φ ψ) := rfl

@[simp, grind =] theorem isClassicalFunctional_iff {u : ℝ[X] →ₗ[ℝ] ℝ} :
    IsClassicalFunctional u ↔
      Polynomial.IsQuasiDefinite u ∧ ∃ φ ψ : ℝ[X], IsPearsonEquation u φ ψ := Iff.rfl

/-- If `u` satisfies the Pearson relation `D (φ u) = ψ u`, then `v = φ u` satisfies
`D (φ v) = (ψ + φ') v`. -/
theorem IsPearsonEquation.mulLeft_phi {u : ℝ[X] →ₗ[ℝ] ℝ} {φ ψ : ℝ[X]}
    (h : IsPearsonEquation u φ ψ) :
    distDeriv (mulLeft φ (mulLeft φ u)) = mulLeft (ψ + Polynomial.derivative φ) (mulLeft φ u) := by
  rw [distDeriv_mulLeft, h.2.2.2, mulLeft_add, add_comm]
  refine LinearMap.ext fun p ↦ ?_
  simp only [LinearMap.add_apply, mulLeft_apply]
  congr 1
  exact congrArg u (by ring)

/-- Inductively, if `u` satisfies `D (φ u) = ψ u`, then `v_k = φ^k u` satisfies
`D (φ v_k) = (ψ + k φ') v_k` for every `k : ℕ`. -/
theorem IsPearsonEquation.mulLeft_phi_pow {u : ℝ[X] →ₗ[ℝ] ℝ} {φ ψ : ℝ[X]}
    (h : IsPearsonEquation u φ ψ) (k : ℕ) :
    distDeriv (mulLeft φ (mulLeft (φ ^ k) u)) =
      mulLeft (ψ + (k : ℝ) • Polynomial.derivative φ) (mulLeft (φ ^ k) u) := by
  induction k with
  | zero =>
    simpa [pow_zero, mulLeft_one] using h.2.2.2
  | succ k ih =>
    rw [pow_succ', mulLeft_mul, distDeriv_mulLeft, ih]
    refine LinearMap.ext fun p ↦ ?_
    simp only [LinearMap.add_apply, mulLeft_apply, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    rw [← map_add]
    refine congrArg u ?_
    simp only [smul_eq_C_mul]
    ring

/-! ### 3. Hankel Matrices, Bilinear Forms, and Pre-Classical / Classical Sequences -/

/-- The `(n + 1) × (n + 1)` Hankel matrix `G_n = (μ_{i+j})_{0 ≤ i, j ≤ n}` attached to a real
sequence `μ : ℕ → ℝ`. -/
def hankelMat (μ : ℕ → ℝ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 1)

theorem hankelMat_def (μ : ℕ → ℝ) (n : ℕ) :
    hankelMat μ n = Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 1) := rfl

@[simp, grind =] theorem hankelMat_apply (μ : ℕ → ℝ) (n : ℕ) (i j : Fin (n + 1)) :
    hankelMat μ n i j = μ ((i : ℕ) + (j : ℕ)) := by
  rw [hankelMat_def, Polynomial.hankelMatrix_apply, Polynomial.momentFunctional_X_pow]

/-- Every Hankel matrix `hankelMat μ n` is symmetric. -/
theorem isSymm_hankelMat (μ : ℕ → ℝ) (n : ℕ) : (hankelMat μ n).IsSymm :=
  Polynomial.isSymm_hankelMatrix (Polynomial.momentFunctional μ) (n + 1)

/-- The bilinear form `B_n(u, v) = uᵀ G_n v` on `ℝ^{n+1}` associated with a sequence `μ : ℕ → ℝ`. -/
def hankelForm (μ : ℕ → ℝ) (n : ℕ) (u v : Fin (n + 1) → ℝ) : ℝ :=
  dotProduct u ((hankelMat μ n).mulVec v)

theorem hankelForm_def (μ : ℕ → ℝ) (n : ℕ) (u v : Fin (n + 1) → ℝ) :
    hankelForm μ n u v = dotProduct u ((hankelMat μ n).mulVec v) := rfl

@[simp, grind =] theorem hankelForm_apply (μ : ℕ → ℝ) (n : ℕ) (u v : Fin (n + 1) → ℝ) :
    hankelForm μ n u v = ∑ i : Fin (n + 1), u i * ∑ j : Fin (n + 1), μ ((i : ℕ) + (j : ℕ)) * v j :=
  by simp [hankelForm_def, dotProduct, Matrix.mulVec]

/-- Symmetry of the Hankel bilinear form `hankelForm μ n`. -/
theorem hankelForm_comm (μ : ℕ → ℝ) (n : ℕ) (u v : Fin (n + 1) → ℝ) :
    hankelForm μ n u v = hankelForm μ n v u := by
  rw [hankelForm_apply, hankelForm_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [add_comm (i : ℕ) (j : ℕ)]
  ring

/-- A moment functional `momentFunctional μ` is quasi-definite if and only if every `(n+1)×(n+1)`
Hankel matrix `hankelMat μ n` has nonzero determinant. -/
theorem isQuasiDefinite_momentFunctional_iff (μ : ℕ → ℝ) :
    Polynomial.IsQuasiDefinite (Polynomial.momentFunctional μ) ↔
      ∀ n : ℕ, (hankelMat μ n).det ≠ 0 := by
  rw [Polynomial.isQuasiDefinite_iff]
  constructor
  · intro h n
    exact h (n + 1)
  · intro h n
    cases n with
    | zero => simp
    | succ k => exact h k

/-- A real sequence `μ : ℕ → ℝ` satisfies the second-order moment recurrence with parameters
`a, b, c, d, e : ℝ` if `|a| + |b| + |c| > 0`, `n * a + d ≠ 0` for all `n : ℕ`, and
`(n * a + d) * μ (n + 1) + (n * b + e) * μ n + n * c * μ (n - 1) = 0` for all `n : ℕ` (where
at `n = 0` the last term vanishes, matching the convention `μ_{-1} = 0`). -/
def SatisfiesMomentRecurrence (μ : ℕ → ℝ) (a b c d e : ℝ) : Prop :=
  |a| + |b| + |c| > 0 ∧
    (∀ n : ℕ, (n : ℝ) * a + d ≠ 0) ∧
    ∀ n : ℕ, ((n : ℝ) * a + d) * μ (n + 1) + ((n : ℝ) * b + e) * μ n +
      (n : ℝ) * c * μ (n - 1) = 0

theorem satisfiesMomentRecurrence_def (μ : ℕ → ℝ) (a b c d e : ℝ) :
    SatisfiesMomentRecurrence μ a b c d e =
      (|a| + |b| + |c| > 0 ∧
        (∀ n : ℕ, (n : ℝ) * a + d ≠ 0) ∧
        ∀ n : ℕ, ((n : ℝ) * a + d) * μ (n + 1) + ((n : ℝ) * b + e) * μ n +
          (n : ℝ) * c * μ (n - 1) = 0) := rfl

@[simp, grind =] theorem satisfiesMomentRecurrence_iff {μ : ℕ → ℝ} {a b c d e : ℝ} :
    SatisfiesMomentRecurrence μ a b c d e ↔
      |a| + |b| + |c| > 0 ∧
        (∀ n : ℕ, (n : ℝ) * a + d ≠ 0) ∧
        ∀ n : ℕ, ((n : ℝ) * a + d) * μ (n + 1) + ((n : ℝ) * b + e) * μ n +
          (n : ℝ) * c * μ (n - 1) = 0 := Iff.rfl

/-- In any moment recurrence, evaluating the nondegeneracy condition at `n = 0` gives `d ≠ 0`. -/
theorem SatisfiesMomentRecurrence.d_ne_zero {μ : ℕ → ℝ} {a b c d e : ℝ}
    (h : SatisfiesMomentRecurrence μ a b c d e) : d ≠ 0 := by
  simpa using h.2.1 0

/-- Evaluating the moment recurrence at `n = 0` yields `d * μ 1 + e * μ 0 = 0`. -/
theorem SatisfiesMomentRecurrence.step_zero {μ : ℕ → ℝ} {a b c d e : ℝ}
    (h : SatisfiesMomentRecurrence μ a b c d e) : d * μ 1 + e * μ 0 = 0 := by
  simpa using h.2.2 0

/-- A sequence `μ : ℕ → ℝ` is *pre-classical* if `μ 0 ≠ 0` and it satisfies a second-order moment
recurrence with some real parameters `a, b, c, d, e`. -/
def IsPreClassicalSeq (μ : ℕ → ℝ) : Prop :=
  μ 0 ≠ 0 ∧ ∃ a b c d e : ℝ, SatisfiesMomentRecurrence μ a b c d e

theorem isPreClassicalSeq_def (μ : ℕ → ℝ) :
    IsPreClassicalSeq μ = (μ 0 ≠ 0 ∧ ∃ a b c d e : ℝ, SatisfiesMomentRecurrence μ a b c d e) := rfl

@[simp, grind =] theorem isPreClassicalSeq_iff {μ : ℕ → ℝ} :
    IsPreClassicalSeq μ ↔ μ 0 ≠ 0 ∧ ∃ a b c d e : ℝ, SatisfiesMomentRecurrence μ a b c d e :=
  Iff.rfl

/-- A sequence `μ : ℕ → ℝ` is *classical* if it is pre-classical and every `(n+1) × (n+1)` Hankel
matrix `hankelMat μ n` has nonzero determinant. -/
def IsClassicalSeq (μ : ℕ → ℝ) : Prop :=
  IsPreClassicalSeq μ ∧ ∀ n : ℕ, (hankelMat μ n).det ≠ 0

theorem isClassicalSeq_def (μ : ℕ → ℝ) :
    IsClassicalSeq μ = (IsPreClassicalSeq μ ∧ ∀ n : ℕ, (hankelMat μ n).det ≠ 0) := rfl

@[simp, grind =] theorem isClassicalSeq_iff {μ : ℕ → ℝ} :
    IsClassicalSeq μ ↔ IsPreClassicalSeq μ ∧ ∀ n : ℕ, (hankelMat μ n).det ≠ 0 := Iff.rfl

/-! ### 4. Equivalence Between Moment Recurrences and the Distributional Pearson Equation -/

private theorem eq_quadratic_of_natDegree_le_two {φ : ℝ[X]} (hdeg : φ.natDegree ≤ 2) :
    φ = C (φ.coeff 2) * X ^ 2 + C (φ.coeff 1) * X + C (φ.coeff 0) := by
  have h := Polynomial.as_sum_range_C_mul_X_pow' φ (Nat.lt_succ_of_le hdeg)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [pow_zero, mul_one, pow_one] at h
  linear_combination h

private theorem natDegree_quadratic_le_two (a b c : ℝ) :
    (C a * X ^ 2 + C b * X + C c).natDegree ≤ 2 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_C_mul_X_pow_le a 2
    · have h : (C b * X : ℝ[X]).natDegree ≤ 1 := by
        simpa [pow_one] using Polynomial.natDegree_C_mul_X_pow_le b 1
      exact h.trans (by omega)
  · simp

private theorem quadratic_ne_zero_iff (a b c : ℝ) :
    (C a * X ^ 2 + C b * X + C c : ℝ[X]) ≠ 0 ↔ |a| + |b| + |c| > 0 := by
  constructor
  · intro hne
    by_contra hle
    push Not at hle
    have ha : a = 0 := abs_eq_zero.mp (by linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c])
    have hb : b = 0 := abs_eq_zero.mp (by linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c])
    have hc : c = 0 := abs_eq_zero.mp (by linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c])
    subst ha; subst hb; subst hc
    exact hne (by simp)
  · intro hpos h0
    have h2 := congrArg (fun p : ℝ[X] ↦ p.coeff 2) h0
    have h1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h0
    have h0' := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h0
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h2 h1 h0'
    norm_num at h2 h1 h0'
    rw [h2, h1, h0'] at hpos
    norm_num at hpos

private theorem derivative_quadratic (a b c : ℝ) :
    Polynomial.derivative (C a * X ^ 2 + C b * X + C c) = C (2 * a) * X + C b := by
  rw [Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_C_mul_X_sq,
    Polynomial.derivative_C_mul_X, Polynomial.derivative_C, add_zero, mul_comm a 2]

private theorem derivative_derivative_quadratic (a b c : ℝ) :
    Polynomial.derivative (Polynomial.derivative (C a * X ^ 2 + C b * X + C c)) = C (2 * a) := by
  rw [derivative_quadratic, Polynomial.derivative_add, Polynomial.derivative_C_mul_X,
    Polynomial.derivative_C, add_zero]

private theorem derivative_linear (d e : ℝ) :
    Polynomial.derivative (C d * X + C e) = C d := by
  rw [Polynomial.derivative_add, Polynomial.derivative_C_mul_X, Polynomial.derivative_C, add_zero]

private theorem pearson_eval_X_pow (μ : ℕ → ℝ) (a b c d e : ℝ) (n : ℕ) :
    let φ : ℝ[X] := C a * X ^ 2 + C b * X + C c
    let ψ : ℝ[X] := C d * X + C e
    (distDeriv (mulLeft φ (Polynomial.momentFunctional μ)) -
        mulLeft ψ (Polynomial.momentFunctional μ)) (X ^ n) =
      -(((n : ℝ) * a + d) * μ (n + 1) + ((n : ℝ) * b + e) * μ n + (n : ℝ) * c * μ (n - 1)) := by
  intro φ ψ
  simp only [LinearMap.sub_apply, distDeriv_apply, mulLeft_apply]
  have hmul_deriv :
      φ * Polynomial.derivative (X ^ n) + ψ * X ^ n =
        C ((n : ℝ) * a + d) * X ^ (n + 1) + C ((n : ℝ) * b + e) * X ^ n +
          C ((n : ℝ) * c) * X ^ (n - 1) := by
    cases n with
    | zero =>
      simp only [pow_zero, Polynomial.derivative_one, mul_zero, zero_add, mul_one,
        Nat.cast_zero, zero_mul, Nat.zero_sub, C_0, ψ]
      ring
    | succ k =>
      rw [Polynomial.derivative_X_pow_succ]
      simp only [φ, ψ, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, C_add, C_mul]
      ring
  have hlin :
      Polynomial.momentFunctional μ (φ * Polynomial.derivative (X ^ n)) +
        Polynomial.momentFunctional μ (ψ * X ^ n) =
      ((n : ℝ) * a + d) * μ (n + 1) + ((n : ℝ) * b + e) * μ n + (n : ℝ) * c * μ (n - 1) := by
    rw [← map_add, hmul_deriv, map_add, map_add]
    simp only [← smul_eq_C_mul, map_smul, Polynomial.momentFunctional_X_pow, smul_eq_mul]
  linarith

/-- A sequence `μ : ℕ → ℝ` satisfies a second-order moment recurrence if and only if its moment
functional satisfies a distributional Pearson equation `D (φ u) = ψ u` with nondegeneracy
`(n / 2) • φ'' + ψ' ≠ 0` for all `n : ℕ`. -/
theorem satisfiesMomentRecurrence_iff_pearson (μ : ℕ → ℝ) :
    (∃ a b c d e : ℝ, SatisfiesMomentRecurrence μ a b c d e) ↔
      ∃ φ ψ : ℝ[X], IsPearsonEquation (Polynomial.momentFunctional μ) φ ψ ∧
        ∀ n : ℕ, ((n : ℝ) / 2) • Polynomial.derivative (Polynomial.derivative φ) +
          Polynomial.derivative ψ ≠ 0 := by
  constructor
  · rintro ⟨a, b, c, d, e, hpos, hnd, hrec⟩
    let φ : ℝ[X] := C a * X ^ 2 + C b * X + C c
    let ψ : ℝ[X] := C d * X + C e
    have hd : d ≠ 0 := by simpa using hnd 0
    refine ⟨φ, ψ, ⟨(quadratic_ne_zero_iff a b c).mpr hpos, natDegree_quadratic_le_two a b c,
      Polynomial.natDegree_eq_one.mpr ⟨d, hd, e, rfl⟩, ?_⟩, ?_⟩
    · rw [← sub_eq_zero, Polynomial.linearMap_ext_X_pow]
      intro n
      rw [pearson_eval_X_pow, hrec n, neg_zero, LinearMap.zero_apply]
    · intro n
      rw [derivative_derivative_quadratic, derivative_linear, smul_eq_C_mul, ← C_mul, ← C_add]
      have hne : (n : ℝ) / 2 * (2 * a) + d ≠ 0 := by
        have h := hnd n
        rwa [show (n : ℝ) / 2 * (2 * a) + d = (n : ℝ) * a + d by ring]
      exact C_ne_zero.mpr hne
  · rintro ⟨φ, ψ, ⟨hφ0, hφdeg, hψdeg, hpear⟩, hnd⟩
    have hφeq := eq_quadratic_of_natDegree_le_two hφdeg
    obtain ⟨d, hd, e, hψeq⟩ := Polynomial.natDegree_eq_one.mp hψdeg
    let a := φ.coeff 2
    let b := φ.coeff 1
    let c := φ.coeff 0
    refine ⟨a, b, c, d, e, ?_, ?_, ?_⟩
    · exact (quadratic_ne_zero_iff a b c).mp (hφeq ▸ hφ0)
    · intro n
      have h := hnd n
      rw [hφeq, ← hψeq, derivative_derivative_quadratic, derivative_linear, smul_eq_C_mul,
        ← C_mul, ← C_add] at h
      have h' : (n : ℝ) / 2 * (2 * a) + d ≠ 0 := C_ne_zero.mp h
      rwa [show (n : ℝ) / 2 * (2 * a) + d = (n : ℝ) * a + d by ring] at h'
    · intro n
      have hsub :
          (distDeriv (mulLeft φ (Polynomial.momentFunctional μ)) -
            mulLeft ψ (Polynomial.momentFunctional μ)) (X ^ n) = 0 := by
        rw [hpear, sub_self, LinearMap.zero_apply]
      rw [hφeq, ← hψeq, pearson_eval_X_pow] at hsub
      linarith

/-- Under the standing assumption `μ 0 ≠ 0`, a sequence `μ : ℕ → ℝ` is pre-classical if and only
if its moment functional satisfies a distributional Pearson equation `D (φ u) = ψ u` with
`(n / 2) • φ'' + ψ' ≠ 0` for all `n : ℕ`. -/
theorem isPreClassicalSeq_iff_pearson {μ : ℕ → ℝ} (hμ0 : μ 0 ≠ 0) :
    IsPreClassicalSeq μ ↔
      ∃ φ ψ : ℝ[X], IsPearsonEquation (Polynomial.momentFunctional μ) φ ψ ∧
        ∀ n : ℕ, ((n : ℝ) / 2) • Polynomial.derivative (Polynomial.derivative φ) +
          Polynomial.derivative ψ ≠ 0 := by
  rw [isPreClassicalSeq_iff, and_iff_right hμ0, satisfiesMomentRecurrence_iff_pearson]

/-- A real sequence `μ : ℕ → ℝ` is classical if and only if its moment functional is classical
and satisfies a Pearson equation with the nondegeneracy condition `(n / 2) • φ'' + ψ' ≠ 0`
for all `n : ℕ`. -/
theorem isClassicalSeq_iff_isClassicalFunctional_and_nondeg (μ : ℕ → ℝ) :
    IsClassicalSeq μ ↔
      Polynomial.IsQuasiDefinite (Polynomial.momentFunctional μ) ∧
        ∃ φ ψ : ℝ[X], IsPearsonEquation (Polynomial.momentFunctional μ) φ ψ ∧
          ∀ n : ℕ, ((n : ℝ) / 2) • Polynomial.derivative (Polynomial.derivative φ) +
            Polynomial.derivative ψ ≠ 0 := by
  rw [isClassicalSeq_iff, isPreClassicalSeq_iff, isQuasiDefinite_momentFunctional_iff,
    satisfiesMomentRecurrence_iff_pearson]
  constructor
  · rintro ⟨⟨_, hpear⟩, hdet⟩
    exact ⟨hdet, hpear⟩
  · rintro ⟨hdet, hpear⟩
    have hμ0 : μ 0 ≠ 0 := by
      have h0 := hdet 0
      simpa [Matrix.det_unique] using h0
    exact ⟨⟨hμ0, hpear⟩, hdet⟩

/-- The identically zero sequence satisfies a nondegenerate distributional Pearson equation (e.g.
with `φ = 1` and `ψ = X`), yet is not pre-classical because `μ 0 = 0`. -/
theorem zero_seq_satisfies_pearson_not_preClassical :
    (∃ φ ψ : ℝ[X], IsPearsonEquation (Polynomial.momentFunctional (fun _ ↦ (0 : ℝ))) φ ψ ∧
      ∀ n : ℕ, ((n : ℝ) / 2) • Polynomial.derivative (Polynomial.derivative φ) +
        Polynomial.derivative ψ ≠ 0) ∧
    ¬ IsPreClassicalSeq (fun _ ↦ (0 : ℝ)) := by
  refine ⟨⟨1, X, ⟨one_ne_zero, by simp, Polynomial.natDegree_X, ?_⟩, ?_⟩, fun h ↦ h.1 rfl⟩
  · rw [Polynomial.linearMap_ext_X_pow]
    intro n
    simp [Polynomial.momentFunctional_apply]
  · intro n
    simp

/-! ### 5. Examples: Dirac Delta (Pre-Classical, Not Classical) and Chebyshev U (Classical) -/

/-- The Dirac delta moment sequence `μ_0 = 1`, `μ_n = 0` for `n ≥ 1`. -/
def diracSeq : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 0

theorem diracSeq_def : diracSeq = fun n ↦ if n = 0 then 1 else 0 := rfl

/-- Pointwise evaluation of `diracSeq`. -/
theorem diracSeq_apply (n : ℕ) :
    diracSeq n = if n = 0 then 1 else 0 := rfl

@[simp, grind =] theorem diracSeq_zero : diracSeq 0 = 1 := rfl

@[simp, grind =] theorem diracSeq_succ (n : ℕ) : diracSeq (n + 1) = 0 := rfl

/-- The moment functional attached to `diracSeq` is evaluation at `0`. -/
theorem momentFunctional_diracSeq (p : ℝ[X]) :
    Polynomial.momentFunctional diracSeq p = p.eval 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, Polynomial.eval_add]
  | monomial n c =>
    rw [Polynomial.momentFunctional_monomial, Polynomial.eval_monomial]
    cases n with
    | zero => simp
    | succ k => simp

/-- The Dirac delta sequence is pre-classical (satisfying `x · δ' = -δ`, i.e. `a = 0, b = 1,
c = 0, d = 1, e = 0`). -/
theorem isPreClassicalSeq_diracSeq : IsPreClassicalSeq diracSeq := by
  refine ⟨one_ne_zero, 0, 1, 0, 1, 0, by norm_num, fun n ↦ by norm_num, fun n ↦ ?_⟩
  cases n with
  | zero => simp
  | succ k => simp

/-- For `n ≥ 1`, the `(n + 1) × (n + 1)` Hankel matrix of `diracSeq` has zero determinant. -/
theorem det_hankelMat_diracSeq_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    (hankelMat diracSeq n).det = 0 := by
  refine Matrix.det_eq_zero_of_column_eq_zero ⟨1, by omega⟩ fun i ↦ ?_
  rw [hankelMat_apply, diracSeq_apply]
  have hne : (i : ℕ) + 1 ≠ 0 := Nat.succ_ne_zero _
  exact ite_eq_right hne

/-- The Dirac delta sequence is not classical because its Hankel determinants vanish for `n ≥ 1`. -/
theorem not_isClassicalSeq_diracSeq : ¬ IsClassicalSeq diracSeq := fun h ↦
  h.2 1 (det_hankelMat_diracSeq_eq_zero le_rfl)

/-- Real moment sequence of the second-kind Chebyshev (semicircle) functional lifted from
`Polynomial.chebyshevUFunctional`. -/
def chebyshevUSeq : ℕ → ℝ := fun n ↦ (Polynomial.chebyshevUFunctional (X ^ n) : ℝ)

theorem chebyshevUSeq_def :
    chebyshevUSeq = fun n ↦ (Polynomial.chebyshevUFunctional (X ^ n) : ℝ) := rfl

@[simp, grind =] theorem chebyshevUSeq_apply (n : ℕ) :
    chebyshevUSeq n = (Polynomial.chebyshevUFunctional (X ^ n) : ℝ) := rfl

private def eulerDeriv (f : LaurentSeries ℚ) : LaurentSeries ℚ :=
  HahnSeries.single (1 : ℤ) (1 : ℚ) * LaurentSeries.derivative ℚ f

private theorem eulerDeriv_coeff (f : LaurentSeries ℚ) (k : ℤ) :
    (eulerDeriv f).coeff k = (k : ℚ) * f.coeff k := by
  rw [eulerDeriv, HahnSeries.coeff_single_mul, one_mul, LaurentSeries.derivative_apply,
    LaurentSeries.hasseDeriv_coeff]
  have h1 : k - 1 + (1 : ℕ) = k := by omega
  rw [h1, Ring.choose_one_right, zsmul_eq_mul]

private theorem eulerDeriv_coeff_zero (f : LaurentSeries ℚ) :
    (eulerDeriv f).coeff 0 = 0 := by
  rw [eulerDeriv_coeff]; simp

private theorem eulerDeriv_add (f g : LaurentSeries ℚ) :
    eulerDeriv (f + g) = eulerDeriv f + eulerDeriv g := by
  ext k; simp [eulerDeriv_coeff, mul_add]

private theorem eulerDeriv_sub (f g : LaurentSeries ℚ) :
    eulerDeriv (f - g) = eulerDeriv f - eulerDeriv g := by
  ext k; simp [eulerDeriv_coeff, mul_sub]

private theorem eulerDeriv_smul (c : ℚ) (f : LaurentSeries ℚ) :
    eulerDeriv (c • f) = c • eulerDeriv f := by
  ext k; simp [eulerDeriv_coeff]; ring

private theorem eulerDeriv_mul (f g : LaurentSeries ℚ) :
    eulerDeriv (f * g) = eulerDeriv f * g + f * eulerDeriv g := by
  ext k
  have hsupL : (eulerDeriv f).support ⊆ f.support := fun i hi ↦ by
    rw [HahnSeries.mem_support] at hi ⊢
    rw [eulerDeriv_coeff] at hi
    exact right_ne_zero_of_mul hi
  have hsupR : (eulerDeriv g).support ⊆ g.support := fun i hi ↦ by
    rw [HahnSeries.mem_support] at hi ⊢
    rw [eulerDeriv_coeff] at hi
    exact right_ne_zero_of_mul hi
  rw [HahnSeries.coeff_add, eulerDeriv_coeff, HahnSeries.coeff_mul,
    HahnSeries.coeff_mul_left' f.isPWO_support hsupL,
    HahnSeries.coeff_mul_right' g.isPWO_support hsupR, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hsum : ij.1 + ij.2 = k := (Finset.mem_antidiagonal.mp hij).2.2
  rw [eulerDeriv_coeff, eulerDeriv_coeff, ← hsum]
  push_cast
  ring

private theorem eulerDeriv_pow (f : LaurentSeries ℚ) (n : ℕ) :
    eulerDeriv (f ^ n) = (n : ℚ) • (f ^ (n - 1) * eulerDeriv f) := by
  induction n with
  | zero =>
    ext k
    simp only [pow_zero, Nat.cast_zero, zero_smul, HahnSeries.coeff_zero, eulerDeriv_coeff,
      HahnSeries.coeff_one]
    split_ifs with hk
    · subst hk; simp
    · simp
  | succ k ih =>
    rw [pow_succ, eulerDeriv_mul, ih, Nat.add_sub_cancel]
    cases k with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel, smul_mul_assoc]
      ext i
      simp only [Nat.cast_add, Nat.cast_one, HahnSeries.coeff_add, HahnSeries.coeff_smul,
        smul_eq_mul, pow_succ]
      rw [show f ^ m * eulerDeriv f * f = f ^ m * f * eulerDeriv f by ring]
      ring

private theorem chebyshevU_recurrence_rat (n : ℕ) :
    ((n : ℚ) * (-1) + (-3)) * Polynomial.chebyshevUFunctional (X ^ (n + 1)) +
      ((n : ℚ) * 0 + 0) * Polynomial.chebyshevUFunctional (X ^ n) +
      (n : ℚ) * 1 * Polynomial.chebyshevUFunctional (X ^ (n - 1)) = 0 := by
  let u : LaurentSeries ℚ := HahnSeries.single (1 : ℤ) (1 : ℚ)
  let v : LaurentSeries ℚ := HahnSeries.single (-1 : ℤ) (1 : ℚ)
  let x : LaurentSeries ℚ := (1 / 2 : ℚ) • (u + v)
  let s : LaurentSeries ℚ := u - v
  have huv : u * v = 1 := by
    change HahnSeries.single (1 : ℤ) (1 : ℚ) * HahnSeries.single (-1) 1 = 1
    rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one]
  have hθu : eulerDeriv u = u := by
    ext k; rw [eulerDeriv_coeff]; simp only [u, HahnSeries.coeff_single]
    split_ifs with hk
    · subst hk; simp
    · simp
  have hθv : eulerDeriv v = -v := by
    ext k; rw [eulerDeriv_coeff, HahnSeries.coeff_neg]; simp only [v, HahnSeries.coeff_single]
    split_ifs with hk
    · subst hk; simp
    · simp
  have hθs : eulerDeriv s = (2 : ℚ) • x := by
    dsimp [s, x]
    rw [eulerDeriv_sub, hθu, hθv, sub_neg_eq_add, smul_smul]
    norm_num
  have hθx : eulerDeriv x = (1 / 2 : ℚ) • s := by
    dsimp [s, x]
    rw [eulerDeriv_smul, eulerDeriv_add, hθu, hθv, ← sub_eq_add_neg]
  have hs_sq : s ^ 2 = (4 : ℚ) • (x ^ 2 - 1) := by
    have h1 : (4 : ℚ) • x ^ 2 = (u + v) ^ 2 := by
      dsimp [x]
      rw [_root_.smul_pow, smul_smul]
      norm_num
    have h2 : s ^ 2 + (4 : ℚ) • (1 : LaurentSeries ℚ) = (u + v) ^ 2 := by
      dsimp [s]
      have h4 : (4 : ℚ) • (1 : LaurentSeries ℚ) = 4 * (u * v) := by
        rw [huv, mul_one]
        ext k
        simp only [HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_one,
          show (4 : LaurentSeries ℚ) = HahnSeries.C 4 from rfl, HahnSeries.C_apply,
          HahnSeries.coeff_single]
        split_ifs <;> simp
      rw [h4]
      ring
    rw [smul_sub, h1, ← h2]
    ring
  have hmain : eulerDeriv (s ^ 3 * x ^ n) =
      (2 * (n : ℚ) + 6) • (s ^ 2 * x ^ (n + 1)) - (2 * (n : ℚ)) • (s ^ 2 * x ^ (n - 1)) := by
    rw [eulerDeriv_mul, eulerDeriv_pow s 3, eulerDeriv_pow x n, hθs, hθx]
    cases n with
    | zero =>
      simp only [pow_zero, mul_one, Nat.cast_zero, zero_smul, mul_zero, add_zero, sub_zero]
      rw [mul_smul_comm, smul_smul, show (3 - 1 : ℕ) = 2 by rfl, pow_one]
      norm_num
    | succ k =>
      have h1 : s ^ 3 * ((k + 1 : ℚ) • (x ^ k * ((1 / 2 : ℚ) • s))) =
          ((k + 1 : ℚ) / 2) • (s ^ 2 * (s ^ 2 * x ^ k)) := by
        rw [mul_smul_comm, mul_smul_comm, mul_smul_comm, smul_smul]
        congr 1 <;> ring
      have h2 : (((3 : ℕ) : ℚ) • (s ^ 2 * ((2 : ℚ) • x))) * x ^ (k + 1) =
          (6 : ℚ) • (s ^ 2 * x ^ (k + 2)) := by
        rw [mul_smul_comm, smul_smul, smul_mul_assoc]
        congr 1
        · norm_num
        · ring
      have h3 : s ^ 2 * (s ^ 2 * x ^ k) =
          (4 : ℚ) • (s ^ 2 * x ^ (k + 2) - s ^ 2 * x ^ k) := by
        conv_lhs => rhs; rw [hs_sq]
        rw [smul_mul_assoc, mul_smul_comm]
        congr 1
        ring
      rw [show (3 - 1 : ℕ) = 2 by rfl, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
        h1, h2, h3, smul_smul, smul_sub]
      have hc : (k + 1 : ℚ) / 2 * 4 = 2 * ((k : ℚ) + 1) := by ring
      rw [hc]
      ext i
      simp only [HahnSeries.coeff_add, HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
      ring
  have hzero := eulerDeriv_coeff_zero (s ^ 3 * x ^ n)
  rw [hmain, HahnSeries.coeff_sub, HahnSeries.coeff_smul, HahnSeries.coeff_smul,
    smul_eq_mul, smul_eq_mul] at hzero
  have hval : ∀ m : ℕ, Polynomial.chebyshevUFunctional (X ^ m) =
      -(1 / 2 : ℚ) * (s ^ 2 * x ^ m).coeff 0 := fun m ↦ by
    rw [Polynomial.chebyshevUFunctional_def, map_pow, aeval_X]
  rw [hval (n + 1), hval (n - 1)]
  linear_combination (1 / 4 : ℚ) * hzero

/-- The Chebyshev `U` moment sequence satisfies the moment recurrence with
`a = -1, b = 0, c = 1, d = -3, e = 0`. -/
theorem satisfiesMomentRecurrence_chebyshevUSeq :
    SatisfiesMomentRecurrence chebyshevUSeq (-1) 0 1 (-3) 0 := by
  refine ⟨by norm_num, fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n], fun n ↦ ?_⟩
  have hq := chebyshevU_recurrence_rat n
  have hr : (((((n : ℚ) * (-1) + (-3)) * Polynomial.chebyshevUFunctional (X ^ (n + 1)) +
      ((n : ℚ) * 0 + 0) * Polynomial.chebyshevUFunctional (X ^ n) +
      (n : ℚ) * 1 * Polynomial.chebyshevUFunctional (X ^ (n - 1)) : ℚ) : ℝ)) = 0 := by
    exact_mod_cast hq
  simpa [chebyshevUSeq_apply] using hr

/-- Concrete intended-domain non-vacuity witness: `chebyshevUSeq` is a classical sequence with
nonzero quadratic coefficient `a = -1`. -/
theorem isClassicalSeq_chebyshevUSeq : IsClassicalSeq chebyshevUSeq := by
  have hdet : ∀ n : ℕ, (hankelMat chebyshevUSeq n).det ≠ 0 := by
    intro n
    have hq := Polynomial.isQuasiDefinite_chebyshevUFunctional.det_ne_zero (n + 1)
    have hmat : hankelMat chebyshevUSeq n =
        (Rat.castHom ℝ).mapMatrix
          (Polynomial.hankelMatrix Polynomial.chebyshevUFunctional (n + 1)) := by
      ext i j
      simp [hankelMat_apply, chebyshevUSeq_apply, Polynomial.hankelMatrix_apply]
    rw [hmat, ← (Rat.castHom ℝ).map_det, Rat.coe_castHom]
    exact Rat.cast_ne_zero.mpr hq
  have h0 : chebyshevUSeq 0 ≠ 0 := by
    have h := hdet 0
    simpa [Matrix.det_unique] using h
  exact ⟨⟨h0, -1, 0, 1, -3, 0, satisfiesMomentRecurrence_chebyshevUSeq⟩, hdet⟩

end OrthogonalPolynomial

end Papers.arxiv_2302_12035

end
