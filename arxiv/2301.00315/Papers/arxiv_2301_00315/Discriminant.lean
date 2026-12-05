module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoon Hong, Jing Yang, "Parametric
   "Non-nested" Discriminants for Multiplicities of Univariate Polynomials", arXiv:2301.00315
   (v1), https://arxiv.org/abs/2301.00315, DOI: https://doi.org/10.1007/s11425-023-2143-3.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00315.Partitions
public import Papers.arxiv_2301_00315.DividedDifference

import Mathlib.RingTheory.Polynomial.Basic

/-!
# Multiplicity Discriminants and Root-Determinant Representations

This module formalizes the multiplicity discriminant $D(\boldsymbol{\gamma})$ and its root
representations from Sections 3 and 4.1 of Hong and Yang, *Parametric "Non-nested" Discriminants
for Multiplicities of Univariate Polynomials* (`arXiv:2301.00315v1`), proved in Lean with standard
axioms.

## Main declarations

- `Papers.«arxiv-2301.00315».blockRowCounts`,
  `Papers.«arxiv-2301.00315».discriminantPolySigma`,
  `Papers.«arxiv-2301.00315».multiplicityDiscriminantPolys`: the stacked polynomial system
  $[F^{(0)} X^{\gamma_0 - 1}, \dots, F^{(0)} X^0, \dots, F^{(s)} X^{\gamma_s - 1}, \dots,
  F^{(s)} X^0]^T$ with $\gamma_0 = \gamma_1 - 1$.
- `Papers.«arxiv-2301.00315».multiplicityDiscriminantDet` and
  `Papers.«arxiv-2301.00315».multiplicityDiscriminant`: the determinant polynomial
  $\mathrm{dp}(P)$ and normalized multiplicity discriminant $D(\boldsymbol{\gamma}) = a_n^{-1}
  \mathrm{dp}(P)$.
- `Papers.«arxiv-2301.00315».multiplicityDiscriminant_replicate_one` and
  `Papers.«arxiv-2301.00315».multiplicityDiscriminant_five_11111`: closed-form evaluation
  $D(1, \dots, 1) = \left(\prod_{i=1}^n i^i\right) a_n^{n-1} \ne 0$.
- `Papers.«arxiv-2301.00315».detPoly_augmentedPolys_mul_descVandermondeDet` and
  `Papers.«arxiv-2301.00315».multiplicityDiscriminant_eq_div_descVandermondeDet`: expression of
  $D(\boldsymbol{\gamma})$ as a ratio of determinants in generic roots $\alpha_1, \dots, \alpha_n$.
- `Papers.«arxiv-2301.00315».multiplicityDiscriminant_eq_div_confluent`: expression of
  $D(\boldsymbol{\gamma})$ in terms of distinct roots $r_1, \dots, r_m$ with multiplicities
  $\mu_1, \dots, \mu_m$.

## Source correspondence

Source file: `SCM-2023-0009.tex`

- Definition 3.1 (Determinant polynomial): `coefMatrix`, `detPoly` (from `DividedDifference`).
- Definition 3.2 (Multiplicity discriminant): `blockRowCounts`, `smallest_square_pad_eq`,
  `discriminantPolySigma`, `multiplicityDiscriminantPolys`, `multiplicityDiscriminantDet`,
  `multiplicityDiscriminant`.
- Example 3.3 ($n = 5$): `multiplicityDiscriminant_five_11111`,
  `multiplicityDiscriminant_five_11111_ne_zero`, `sum_blockRowCounts_five`.
- Remark 3.7 ($\overline{\boldsymbol{\mu}_p} = (1, \dots, 1)$):
  `multiplicityDiscriminant_replicate_one`, `multiplicityDiscriminant_replicate_one_ne_zero`.
- Notation 4.1: `descVandermondeMatrix`, `descVandermondeDet` (from `DividedDifference`).
- Lemma 4.2 (`lem:D_mu_in_roots`, Eq. `eqs:dp_in_roots` and `eqs:discr_in_roots`):
  `detPoly_augmentedPolys_mul_descVandermondeDet`, `detPoly_augmentedPolys_eq_div`,
  `detPoly_augmentedPolys_discriminantPolys_eq`,
  `multiplicityDiscriminant_mul_descVandermondeDet`,
  `multiplicityDiscriminant_eq_div_descVandermondeDet`.
- Remark 4.3: polynomiality of $D(\boldsymbol{\gamma})$ in the roots
  (`multiplicityDiscriminant_mul_descVandermondeDet`).
- Lemma 4.4 (`lem:D_mu_in_mroots`, Eq. `eq:div_diff_det`):
  `derivConfluentEvalBlock`, `detPoly_augmentedPolys_mul_confluentFactor`,
  `multiplicityDiscriminant_eq_div_confluent`.
-/

@[expose] public section

open Finset Matrix Polynomial

namespace Papers.arxiv_2301_00315

/-! ### Section 1: Multiplicity Discriminant (Definition 3.2) -/

/-- Block row counts $(\gamma_0, \gamma_1, \dots, \gamma_s)$ for the stacked polynomial system
defining $D(\boldsymbol{\gamma})$, where $\gamma_0 = \gamma_1 - 1$. -/
def blockRowCounts (γ : List ℕ) : Fin (γ.length + 1) → ℕ :=
  Fin.cases (γ.headI - 1) (fun j => γ[j.1])

@[simp]
theorem blockRowCounts_zero (γ : List ℕ) :
    blockRowCounts γ 0 = γ.headI - 1 :=
  rfl

@[simp]
theorem blockRowCounts_succ (γ : List ℕ) (j : Fin γ.length) :
    blockRowCounts γ j.succ = γ[j.1] :=
  rfl

/-- The total number of rows in the stacked polynomial system equals
$(\gamma_1 - 1) + \sum \gamma$. -/
theorem sum_blockRowCounts (γ : List ℕ) :
    (∑ i : Fin (γ.length + 1), blockRowCounts γ i) = (γ.headI - 1) + γ.sum := by
  rw [Fin.sum_univ_succ]
  simp only [blockRowCounts_zero, blockRowCounts_succ, Nat.add_left_cancel_iff]
  rw [← List.sum_ofFn, List.ofFn_getElem]

/-- For $\boldsymbol{\gamma} \in \mathcal{M}(n)$, the stacked matrix has dimension
$n + \gamma_1 - 1$. -/
theorem sum_blockRowCounts_eq_of_isMultiplicityVector {n : ℕ} {γ : List ℕ}
    (hγ : IsMultiplicityVector n γ) :
    (∑ i : Fin (γ.length + 1), blockRowCounts γ i) = n + γ.headI - 1 := by
  rw [sum_blockRowCounts, hγ.sum_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hnil : γ = [] := by
      rcases γ with _ | ⟨a, _⟩
      · rfl
      · have hpos := hγ.pos (by simp : a ∈ a :: _)
        have hsum := hγ.sum_eq
        simp at hsum
        omega
    simp [hnil]
  · have h1 := hγ.headI_pos hn
    omega

/-- Squareness condition of Definition 3.2: when $n > 0$ and
$\boldsymbol{\gamma} \in \mathcal{M}(n)$, the padding count $\gamma_0$ making the number of rows
$\gamma_0 + \sum \gamma$ match the degree bound $(n + \gamma_1 - 2) + 1$ is uniquely
$\gamma_0 = \gamma_1 - 1$. -/
theorem smallest_square_pad_eq {n γ₀ : ℕ} {γ : List ℕ} (hn : 0 < n)
    (hγ : IsMultiplicityVector n γ) (hsq : γ₀ + γ.sum = (n + γ.headI - 2) + 1) :
    γ₀ = γ.headI - 1 := by
  have hsum := hγ.sum_eq
  have hhead := hγ.headI_pos hn
  omega

/-- The polynomial at block index $\langle i, k \rangle$ in the stacked system for
$D(\boldsymbol{\gamma})$, namely $F^{(i)} X^{c_i - 1 - k}$. -/
noncomputable def discriminantPolySigma {R : Type*} [CommRing R] (F : R[X]) (γ : List ℕ)
    (p : Σ i : Fin (γ.length + 1), Fin (blockRowCounts γ i)) : R[X] :=
  (Polynomial.derivative^[p.1.1] F) * X ^ (p.2.rev : ℕ)

@[simp]
theorem discriminantPolySigma_apply {R : Type*} [CommRing R] (F : R[X]) (γ : List ℕ)
    (p : Σ i : Fin (γ.length + 1), Fin (blockRowCounts γ i)) :
    discriminantPolySigma F γ p = (Polynomial.derivative^[p.1.1] F) * X ^ (p.2.rev : ℕ) :=
  rfl

/-- The flattened vector of $N = \sum_{i=0}^s \gamma_i$ univariate polynomials whose coefficient
matrix determinant defines $D(\boldsymbol{\gamma})$. -/
noncomputable def multiplicityDiscriminantPolys {R : Type*} [CommRing R] (F : R[X]) (γ : List ℕ) :
    Fin (∑ i : Fin (γ.length + 1), blockRowCounts γ i) → R[X] :=
  fun idx => discriminantPolySigma F γ ((blockFinEquiv (blockRowCounts γ)).symm idx)

@[simp]
theorem multiplicityDiscriminantPolys_apply {R : Type*} [CommRing R] (F : R[X]) (γ : List ℕ)
    (idx : Fin (∑ i : Fin (γ.length + 1), blockRowCounts γ i)) :
    multiplicityDiscriminantPolys F γ idx =
      discriminantPolySigma F γ ((blockFinEquiv (blockRowCounts γ)).symm idx) :=
  rfl

theorem multiplicityDiscriminantPolys_blockFinEquiv {R : Type*} [CommRing R] (F : R[X])
    (γ : List ℕ) (p : Σ i : Fin (γ.length + 1), Fin (blockRowCounts γ i)) :
    multiplicityDiscriminantPolys F γ (blockFinEquiv (blockRowCounts γ) p) =
      discriminantPolySigma F γ p := by
  simp [multiplicityDiscriminantPolys]

/-- Every polynomial in `discriminantPolySigma F γ` has degree strictly less than the matrix
dimension $n + \gamma_1 - 1$. -/
theorem natDegree_discriminantPolySigma_lt {R : Type*} [CommRing R] {F : R[X]}
    (hF : 0 < F.natDegree) {γ : List ℕ} (hγ : IsMultiplicityVector F.natDegree γ)
    (p : Σ i : Fin (γ.length + 1), Fin (blockRowCounts γ i)) :
    (discriminantPolySigma F γ p).natDegree < ∑ i : Fin (γ.length + 1), blockRowCounts γ i := by
  rw [sum_blockRowCounts_eq_of_isMultiplicityVector hγ]
  have hhead : 1 ≤ γ.headI := hγ.headI_pos hF
  rcases p with ⟨⟨_ | j, hi⟩, k⟩
  · change (F * X ^ (k.rev : ℕ)).natDegree < F.natDegree + γ.headI - 1
    have hk : (k.rev : ℕ) < γ.headI - 1 := by
      simp [blockRowCounts_zero]
    have hxp : (X ^ (k.rev : ℕ) : R[X]).natDegree ≤ (k.rev : ℕ) :=
      Polynomial.natDegree_X_pow_le _
    have hle := natDegree_mul_le (p := F) (q := X ^ (k.rev : ℕ))
    omega
  · change (Polynomial.derivative^[j + 1] F * X ^ (k.rev : ℕ)).natDegree <
      F.natDegree + γ.headI - 1
    have hj : j < γ.length := Nat.lt_of_succ_lt_succ hi
    have hk : (k.rev : ℕ) < γ[j] := by
      have hk0 : (k.rev : ℕ) < blockRowCounts γ (⟨j, hj⟩ : Fin γ.length).succ := k.rev.2
      rwa [blockRowCounts_succ] at hk0
    have hγj : γ[j] ≤ γ.headI := hγ.getElem_le_headI j hj
    have hder : (Polynomial.derivative^[j + 1] F).natDegree ≤ F.natDegree - (j + 1) := by
      induction (j + 1) with
      | zero => simp
      | succ d ih =>
        rw [Function.iterate_succ_apply']
        exact le_trans (Polynomial.natDegree_derivative_le _) (by omega)
    have hxp : (X ^ (k.rev : ℕ) : R[X]).natDegree ≤ (k.rev : ℕ) :=
      Polynomial.natDegree_X_pow_le _
    have hle := natDegree_mul_le (p := Polynomial.derivative^[j + 1] F) (q := X ^ (k.rev : ℕ))
    omega

/-- Every polynomial in `multiplicityDiscriminantPolys F γ` has degree strictly less than the
matrix dimension. -/
theorem natDegree_multiplicityDiscriminantPolys_lt {R : Type*} [CommRing R] {F : R[X]}
    (hF : 0 < F.natDegree) {γ : List ℕ} (hγ : IsMultiplicityVector F.natDegree γ)
    (idx : Fin (∑ i : Fin (γ.length + 1), blockRowCounts γ i)) :
    (multiplicityDiscriminantPolys F γ idx).natDegree <
      ∑ i : Fin (γ.length + 1), blockRowCounts γ i :=
  natDegree_discriminantPolySigma_lt hF hγ _

/-- The unnormalized determinant polynomial $\mathrm{dp}(P) = a_n D(\boldsymbol{\gamma})$
over any commutative ring $R$. -/
noncomputable def multiplicityDiscriminantDet {R : Type*} [CommRing R] (F : R[X])
    (γ : List ℕ) : R :=
  detPoly (multiplicityDiscriminantPolys F γ)

theorem multiplicityDiscriminantDet_def {R : Type*} [CommRing R] (F : R[X]) (γ : List ℕ) :
    multiplicityDiscriminantDet F γ = detPoly (multiplicityDiscriminantPolys F γ) :=
  rfl

/-- The $\boldsymbol{\gamma}$-discriminant $D(\boldsymbol{\gamma})$ of a polynomial $F \in K[X]$
over a field $K$ (Definition 3.2):
$D(\boldsymbol{\gamma}) = a_n^{-1} \mathrm{dp}(P)$. -/
noncomputable def multiplicityDiscriminant {K : Type*} [Field K] (F : K[X]) (γ : List ℕ) : K :=
  F.leadingCoeff⁻¹ * multiplicityDiscriminantDet F γ

theorem multiplicityDiscriminant_def {K : Type*} [Field K] (F : K[X]) (γ : List ℕ) :
    multiplicityDiscriminant F γ = F.leadingCoeff⁻¹ * multiplicityDiscriminantDet F γ :=
  rfl

/-- Multiplying $D(\boldsymbol{\gamma})$ by the nonzero leading coefficient $a_n$ recovers the
determinant polynomial $\mathrm{dp}(P)$. -/
theorem leadingCoeff_mul_multiplicityDiscriminant {K : Type*} [Field K] {F : K[X]} (hF : F ≠ 0)
    (γ : List ℕ) :
    F.leadingCoeff * multiplicityDiscriminant F γ = multiplicityDiscriminantDet F γ := by
  rw [multiplicityDiscriminant_def, mul_inv_cancel_left₀ (leadingCoeff_ne_zero.mpr hF)]

/-! ### Section 2: All-Ones Discriminant (Remark 3.7 and Example 3.3) -/

private lemma coeff_iterate_derivative {R : Type*} [CommRing R] :
    ∀ (k d : ℕ) (F : R[X]),
      (Polynomial.derivative^[k] F).coeff d = (Nat.descFactorial (d + k) k : R) * F.coeff (d + k)
  | 0, d, _ => by simp
  | k + 1, d, F => by
    rw [Function.iterate_succ_apply', Polynomial.coeff_derivative,
      coeff_iterate_derivative k (d + 1) F]
    have hnat : Nat.descFactorial (d + 1 + k) k * (d + 1) =
        Nat.descFactorial (d + (k + 1)) (k + 1) := by
      have h1 : d + 1 + k = d + (k + 1) := by omega
      rw [h1, Nat.descFactorial_succ]
      have h2 : d + (k + 1) - k = d + 1 := by omega
      rw [h2, mul_comm]
    have hcast :
        (Nat.descFactorial (d + 1 + k) k : R) * ((d : R) + 1) =
          (Nat.descFactorial (d + (k + 1)) (k + 1) : R) := by
      have h := congrArg (Nat.cast (R := R)) hnat
      simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using h
    calc
      (Nat.descFactorial (d + 1 + k) k : R) * F.coeff (d + 1 + k) * ((d : R) + 1)
          = ((Nat.descFactorial (d + 1 + k) k : R) * ((d : R) + 1)) * F.coeff (d + 1 + k) := by
            ring
      _ = (Nat.descFactorial (d + (k + 1)) (k + 1) : R) * F.coeff (d + (k + 1)) := by
            have h1 : d + 1 + k = d + (k + 1) := by omega
            rw [hcast, h1]

private lemma prod_range_descFactorial :
    ∀ n : ℕ, ∏ j ∈ Finset.range n, Nat.descFactorial n (j + 1) = ∏ i ∈ Finset.Icc 1 n, i ^ i
  | 0 => by simp
  | n + 1 => by
    rw [Finset.prod_range_succ', Nat.descFactorial_one]
    have hstep :
        (∏ k ∈ Finset.range n, Nat.descFactorial (n + 1) (k + 2)) =
          (n + 1) ^ n * ∏ k ∈ Finset.range n, Nat.descFactorial n (k + 1) := by
      have hterm :
          ∀ k ∈ Finset.range n,
            Nat.descFactorial (n + 1) (k + 2) = (n + 1) * Nat.descFactorial n (k + 1) := by
        intro k _
        rw [Nat.succ_descFactorial_succ]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range]
    rw [hstep, prod_range_descFactorial n,
      Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n))]
    calc
      ((n + 1) ^ n * ∏ i ∈ Finset.Icc 1 n, i ^ i) * (n + 1)
          = (∏ i ∈ Finset.Icc 1 n, i ^ i) * ((n + 1) ^ n * (n + 1)) := by ring
      _ = (∏ i ∈ Finset.Icc 1 n, i ^ i) * (n + 1) ^ (n + 1) := by rw [pow_succ]

private lemma sum_blockRowCounts_replicate_one (n : ℕ) :
    (∑ i : Fin ((List.replicate n 1).length + 1), blockRowCounts (List.replicate n 1) i) = n := by
  rw [sum_blockRowCounts_eq_of_isMultiplicityVector (isMultiplicityVector_replicate_one n)]
  cases n <;> rfl

/-- Closed-form determinant polynomial for $\boldsymbol{\gamma} = (1, \dots, 1)$ over any
commutative ring $R$:
$\mathrm{dp}(P) = \left(\prod_{i=1}^n i^i\right) a_n^n$. -/
theorem multiplicityDiscriminantDet_replicate_one {R : Type*} [CommRing R] {n : ℕ} (hn : 0 < n)
    {F : R[X]} (hdeg : F.natDegree = n) :
    multiplicityDiscriminantDet F (List.replicate n 1) =
      (∏ i ∈ Finset.Icc 1 n, (i ^ i : R)) * F.leadingCoeff ^ n := by
  have val_finCongr_symm : ∀ {a b : ℕ} (h : a = b) (x : Fin b),
      (((finCongr h).symm x : Fin a) : ℕ) = (x : ℕ) := by
    intro a b h x; subst h; rfl
  let γ := List.replicate n 1
  have hsum : (∑ i : Fin (γ.length + 1), blockRowCounts γ i) = n :=
    sum_blockRowCounts_replicate_one n
  let M : Matrix (Fin n) (Fin n) R :=
    (coefMatrix (multiplicityDiscriminantPolys F γ)).reindex (finCongr hsum) (finCongr hsum)
  have hdet_eq : multiplicityDiscriminantDet F γ = M.det := by
    rw [multiplicityDiscriminantDet_def, detPoly_def, Matrix.det_reindex_self]
  have hrow_eq :
      ∀ j : Fin n,
        (finCongr hsum).symm j =
          blockFinEquiv (blockRowCounts γ)
            ⟨(⟨j.1, by simp [γ]⟩ : Fin γ.length).succ,
              ⟨0, by rw [blockRowCounts_succ]; simp [γ]⟩⟩ := by
    intro j
    ext
    have hset :
        Finset.Iio ((⟨j.1, by simp [γ]⟩ : Fin γ.length).succ) =
          insert 0 ((Finset.Iio j).image fun t : Fin n =>
            (⟨t.1, by simp [γ]⟩ : Fin γ.length).succ) := by
      ext x
      simp only [Finset.mem_Iio, Finset.mem_insert, Finset.mem_image, Fin.lt_def]
      constructor
      · intro hx
        rcases x with ⟨_ | k, hk⟩
        · left; rfl
        · right
          have hk_lt : k < j.1 := Nat.lt_of_succ_lt_succ hx
          refine ⟨⟨k, Nat.lt_trans hk_lt j.2⟩, hk_lt, rfl⟩
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · simp
        · change y.1 + 1 < j.1 + 1
          exact Nat.succ_lt_succ hy
    have hsum_iio :
        (∑ t ∈ Finset.Iio ((⟨j.1, by simp [γ]⟩ : Fin γ.length).succ), blockRowCounts γ t) =
          j.1 := by
      rw [hset, Finset.sum_insert (by simp),
        Finset.sum_image (f := blockRowCounts γ)
          (g := fun t : Fin n => (⟨t.1, by simp [γ]⟩ : Fin γ.length).succ)
          (fun a _ b _ h => Fin.ext (Nat.succ.inj (Fin.mk.inj h)))]
      have h0 : blockRowCounts γ 0 = 0 := by
        rw [blockRowCounts_zero]
        cases n <;> rfl
      rw [h0, zero_add]
      have h1 : ∀ t ∈ Finset.Iio j,
          blockRowCounts γ ((⟨t.1, by simp [γ]⟩ : Fin γ.length).succ) = 1 := by
        intro t _
        rw [blockRowCounts_succ]
        simp [γ]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Fin.card_Iio, smul_eq_mul, mul_one]
    rw [val_finCongr_symm, val_blockFinEquiv, hsum_iio]
    simp
  have hM_apply :
      ∀ j k : Fin n, M j k = (Polynomial.derivative^[j.1 + 1] F).coeff (k.rev : ℕ) := by
    intro j k
    change (coefMatrix (multiplicityDiscriminantPolys F γ))
      ((finCongr hsum).symm j) ((finCongr hsum).symm k) = _
    rw [coefMatrix_apply, hrow_eq j, multiplicityDiscriminantPolys_blockFinEquiv,
      discriminantPolySigma_apply]
    have hval_k : (((finCongr hsum).symm k : Fin _) : ℕ) = k.1 :=
      val_finCongr_symm hsum k
    have hrev_eq : (((finCongr hsum).symm k).rev : ℕ) = (k.rev : ℕ) := by
      simp only [Fin.val_rev, hsum, hval_k]
    rw [hrev_eq]
    have h0_rev :
        ((⟨0, by rw [blockRowCounts_succ]; simp [γ]⟩ :
          Fin (blockRowCounts γ (⟨j.1, by simp [γ]⟩ : Fin γ.length).succ)).rev : ℕ) = 0 := by
      simp only [Fin.val_rev, blockRowCounts_succ]
      simp [γ]
    rw [h0_rev, pow_zero, mul_one]
    rfl
  have hM_ut : M.IsUpperTriangular := by
    intro j k hkj
    rw [hM_apply]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hder : (Polynomial.derivative^[j.1 + 1] F).natDegree ≤ F.natDegree - (j.1 + 1) := by
      induction (j.1 + 1) with
      | zero => simp
      | succ d ih =>
        rw [Function.iterate_succ_apply']
        exact le_trans (Polynomial.natDegree_derivative_le (Polynomial.derivative^[d] F)) (by omega)
    have hrev : (k.rev : ℕ) = n - (k.1 + 1) := Fin.val_rev k
    have hlt : k.1 < j.1 := hkj
    omega
  rw [hdet_eq, Matrix.det_of_isUpperTriangular hM_ut]
  have hdiag :
      ∀ j : Fin n, M j j = (Nat.descFactorial n (j.1 + 1) : R) * F.leadingCoeff := by
    intro j
    rw [hM_apply, coeff_iterate_derivative]
    have hadd : (j.rev : ℕ) + (j.1 + 1) = n := by
      have : (j.rev : ℕ) = n - (j.1 + 1) := Fin.val_rev j
      omega
    rw [hadd, ← Polynomial.coeff_natDegree, hdeg]
  have hprod_eq :
      (∏ j : Fin n, M j j) =
        (∏ j : Fin n, (Nat.descFactorial n (j.1 + 1) : R)) *
          ∏ _ : Fin n, F.leadingCoeff := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => hdiag j
  rw [hprod_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  simp only [Fin.prod_univ_eq_prod_range (fun j => (Nat.descFactorial n (j + 1) : R)) n,
    ← Nat.cast_pow, ← Nat.cast_prod, prod_range_descFactorial]

/-- Remark 3.7: for a polynomial $F \in K[X]$ of degree $n \ge 1$ with leading coefficient
$a_n \ne 0$, the all-ones multiplicity discriminant equals
$D(1, \dots, 1) = \left(\prod_{i=1}^n i^i\right) a_n^{n-1}$. -/
theorem multiplicityDiscriminant_replicate_one {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    {F : K[X]} (hdeg : F.natDegree = n) (han : F.leadingCoeff ≠ 0) :
    multiplicityDiscriminant F (List.replicate n 1) =
      (∏ i ∈ Finset.Icc 1 n, (i ^ i : K)) * F.leadingCoeff ^ (n - 1) := by
  rw [multiplicityDiscriminant_def, multiplicityDiscriminantDet_replicate_one hn hdeg]
  rcases n with _ | n
  · omega
  · simp only [Nat.succ_sub_one, pow_succ']
    calc
      F.leadingCoeff⁻¹ * ((∏ i ∈ Finset.Icc 1 (n + 1), (i ^ i : K)) *
          (F.leadingCoeff * F.leadingCoeff ^ n))
          = (F.leadingCoeff⁻¹ * F.leadingCoeff) *
              ((∏ i ∈ Finset.Icc 1 (n + 1), (i ^ i : K)) * F.leadingCoeff ^ n) := by ring
      _ = (∏ i ∈ Finset.Icc 1 (n + 1), (i ^ i : K)) * F.leadingCoeff ^ n := by
            rw [inv_mul_cancel₀ han, one_mul]

/-- Remark 3.7: over a field of characteristic zero, $D(1, \dots, 1) \ne 0$ whenever $n \ge 1$
and $a_n \ne 0$. -/
theorem multiplicityDiscriminant_replicate_one_ne_zero {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 0 < n) {F : K[X]} (hdeg : F.natDegree = n) (han : F.leadingCoeff ≠ 0) :
    multiplicityDiscriminant F (List.replicate n 1) ≠ 0 := by
  rw [multiplicityDiscriminant_replicate_one hn hdeg han]
  refine mul_ne_zero ?_ (pow_ne_zero _ han)
  rw [Finset.prod_ne_zero_iff]
  intro i hi
  have hi_pos : 0 < i := (Finset.mem_Icc.mp hi).1
  exact pow_ne_zero i (Nat.cast_ne_zero.mpr hi_pos.ne')

/-- Example 3.3 ($n = 5$): matrix dimensions of the seven multiplicity discriminants in
$\mathcal{M}(5)$ are $9, 8, 7, 7, 6, 6, 5$. -/
theorem sum_blockRowCounts_five :
    (∑ i, blockRowCounts [5] i) = 9 ∧
    (∑ i, blockRowCounts [4, 1] i) = 8 ∧
    (∑ i, blockRowCounts [3, 2] i) = 7 ∧
    (∑ i, blockRowCounts [3, 1, 1] i) = 7 ∧
    (∑ i, blockRowCounts [2, 2, 1] i) = 6 ∧
    (∑ i, blockRowCounts [2, 1, 1, 1] i) = 6 ∧
    (∑ i, blockRowCounts [1, 1, 1, 1, 1] i) = 5 := by
  decide

/-- Example 3.3 ($n = 5$): explicit evaluation
$D(1, 1, 1, 1, 1) = 5^5 \cdot 4^4 \cdot 3^3 \cdot 2^2 \cdot 1^1 \cdot a_5^4$. -/
theorem multiplicityDiscriminant_five_11111 {K : Type*} [Field K] {F : K[X]}
    (hdeg : F.natDegree = 5) (han : F.leadingCoeff ≠ 0) :
    multiplicityDiscriminant F [1, 1, 1, 1, 1] =
      (5 ^ 5 * 4 ^ 4 * 3 ^ 3 * 2 ^ 2 * 1 ^ 1 : K) * F.leadingCoeff ^ 4 := by
  have hrep : ([1, 1, 1, 1, 1] : List ℕ) = List.replicate 5 1 := rfl
  rw [hrep, multiplicityDiscriminant_replicate_one (by decide) hdeg han]
  norm_num [Finset.prod_Icc_succ_top]

/-- Example 3.3 ($n = 5$): over a field of characteristic zero, $D(1, 1, 1, 1, 1) \ne 0$
whenever $a_5 \ne 0$. -/
theorem multiplicityDiscriminant_five_11111_ne_zero {K : Type*} [Field K] [CharZero K] {F : K[X]}
    (hdeg : F.natDegree = 5) (han : F.leadingCoeff ≠ 0) :
    multiplicityDiscriminant F [1, 1, 1, 1, 1] ≠ 0 := by
  have hrep : ([1, 1, 1, 1, 1] : List ℕ) = List.replicate 5 1 := rfl
  rw [hrep]
  exact multiplicityDiscriminant_replicate_one_ne_zero (by decide) hdeg han

/-! ### Section 3: Root-Determinant Representations (Section 4.1, Lemmas 4.2 and 4.4) -/

/-- The $(2n - 1)$-element polynomial vector
$[F^{(0)} X^{n-2}, \dots, F^{(0)} X^0, G_1, \dots, G_n]^T$
appearing in Equation `(eqs:dp_in_roots)`. -/
noncomputable def augmentedPolys {R : Type*} [CommRing R] {n : ℕ} (F : R[X])
    (G : Fin n → R[X]) : Fin ((n - 1) + n) → R[X] :=
  Fin.append (fun k : Fin (n - 1) => F * X ^ (k.rev : ℕ)) G

@[simp]
theorem augmentedPolys_castAdd {R : Type*} [CommRing R] {n : ℕ} (F : R[X]) (G : Fin n → R[X])
    (k : Fin (n - 1)) :
    augmentedPolys F G (Fin.castAdd n k) = F * X ^ (k.rev : ℕ) :=
  Fin.append_left _ _ k

@[simp]
theorem augmentedPolys_natAdd {R : Type*} [CommRing R] {n : ℕ} (F : R[X]) (G : Fin n → R[X])
    (i : Fin n) :
    augmentedPolys F G (Fin.natAdd (n - 1) i) = G i :=
  Fin.append_right _ _ i

/-- Every polynomial in `augmentedPolys F G` has degree strictly less than
$(n - 1) + n = 2n - 1$. -/
theorem natDegree_augmentedPolys_lt {R : Type*} [CommRing R] {n : ℕ} (hn : 0 < n) {F : R[X]}
    (hF : F.natDegree = n) {G : Fin n → R[X]} (hG : ∀ i, (G i).natDegree ≤ 2 * n - 2)
    (idx : Fin ((n - 1) + n)) :
    (augmentedPolys F G idx).natDegree < (n - 1) + n := by
  refine Fin.addCases (fun k => ?_) (fun i => ?_) idx
  · rw [augmentedPolys_castAdd]
    have hk : (k.rev : ℕ) < n - 1 := k.rev.2
    have hxp : (X ^ (k.rev : ℕ) : R[X]).natDegree ≤ (k.rev : ℕ) :=
      Polynomial.natDegree_X_pow_le _
    have hle := natDegree_mul_le (p := F) (q := X ^ (k.rev : ℕ))
    omega
  · rw [augmentedPolys_natAdd]
    have hi := hG i
    omega

/-- The $N \times N$ confluent derivative evaluation matrix
$(G_i^{(\ell)}(r_j))_{i, \langle j, \ell \rangle}$ indexed via `blockFinEquiv μ`. -/
noncomputable def derivConfluentEvalBlock {R : Type*} [CommRing R] {m : ℕ} {μ : Fin m → ℕ}
    (G : Fin (∑ i : Fin m, μ i) → R[X]) (r : Fin m → R) :
    Matrix (Fin (∑ i : Fin m, μ i)) (Fin (∑ i : Fin m, μ i)) R :=
  (Matrix.of fun i (p : Σ j : Fin m, Fin (μ j)) =>
    (Polynomial.derivative^[p.2.1] (G i)).eval (r p.1)).submatrix id (blockFinEquiv μ).symm

@[simp]
theorem derivConfluentEvalBlock_apply_blockFinEquiv {R : Type*} [CommRing R] {m : ℕ}
    {μ : Fin m → ℕ} (G : Fin (∑ i : Fin m, μ i) → R[X]) (r : Fin m → R)
    (i : Fin (∑ i : Fin m, μ i)) (p : Σ j : Fin m, Fin (μ j)) :
    derivConfluentEvalBlock G r i (blockFinEquiv μ p) =
      (Polynomial.derivative^[p.2.1] (G i)).eval (r p.1) := by
  simp [derivConfluentEvalBlock]

private lemma iterate_derivative_add' {R : Type*} [CommRing R] (k : ℕ) (p q : R[X]) :
    (Polynomial.derivative^[k] (p + q)) =
      (Polynomial.derivative^[k] p) + (Polynomial.derivative^[k] q) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

private lemma iterate_derivative_C_mul' {R : Type*} [CommRing R] (k : ℕ) (c : R) (p : R[X]) :
    (Polynomial.derivative^[k] (Polynomial.C c * p)) =
      Polynomial.C c * (Polynomial.derivative^[k] p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul,
      Function.iterate_succ_apply']

private lemma leibniz_eval_iterate_derivative_mul_eq_zero {R : Type*} [CommRing R] (c : R)
    (Q : R[X]) :
    ∀ (ℓ : ℕ) (P : R[X]),
      (∀ d ≤ ℓ, (Polynomial.derivative^[d] P).eval c = 0) →
      (Polynomial.derivative^[ℓ] (P * Q)).eval c = 0
  | 0, P, hP => by
    have h0 := hP 0 le_rfl; rw [Function.iterate_zero_apply] at h0; simp [h0]
  | ℓ + 1, P, hP => by
    rw [Function.iterate_succ_apply, Polynomial.derivative_mul, iterate_derivative_add',
      Polynomial.eval_add]
    have h1 : (Polynomial.derivative^[ℓ] (Polynomial.derivative P * Q)).eval c = 0 :=
      leibniz_eval_iterate_derivative_mul_eq_zero c Q ℓ (Polynomial.derivative P) fun d hd => by
        rw [← Function.iterate_succ_apply]; exact hP (d + 1) (Nat.succ_le_succ hd)
    have h2 : (Polynomial.derivative^[ℓ] (P * Polynomial.derivative Q)).eval c = 0 :=
      leibniz_eval_iterate_derivative_mul_eq_zero c (Polynomial.derivative Q) ℓ P
        fun d hd => hP d (Nat.le_succ_of_le hd)
    rw [h1, h2, add_zero]

private lemma eval_iterate_derivative_X_sub_C_pow {R : Type*} [CommRing R] (c : R) :
    ∀ (d k : ℕ), d < k → (Polynomial.derivative^[d] ((X - C c) ^ k)).eval c = 0
  | 0, k, hk => by have hk0 : k ≠ 0 := Nat.ne_of_gt hk; simp [hk0]
  | d + 1, 0, hk => by omega
  | d + 1, k + 1, hk => by
    rw [Function.iterate_succ_apply, Polynomial.derivative_pow, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
      Nat.add_sub_cancel, iterate_derivative_C_mul', Polynomial.eval_mul, Polynomial.eval_C,
      eval_iterate_derivative_X_sub_C_pow c d k (Nat.lt_of_succ_lt_succ hk), mul_zero]

private lemma eval_iterate_derivative_prod_X_sub_C_pow_eq_zero {R : Type*} [CommRing R] {m : ℕ}
    (r : Fin m → R) (μ : Fin m → ℕ) (a_n : R) (Q : R[X]) (j : Fin m) {ℓ : ℕ} (hℓ : ℓ < μ j) :
    (Polynomial.derivative^[ℓ]
      ((C a_n * ∏ i : Fin m, (X - C (r i)) ^ (μ i)) * Q)).eval (r j) = 0 := by
  have hfac :
      (C a_n * ∏ i : Fin m, (X - C (r i)) ^ (μ i)) * Q =
        (X - C (r j)) ^ (μ j) *
          (C a_n * (∏ i ∈ Finset.univ.erase j, (X - C (r i)) ^ (μ i)) * Q) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]; ring
  rw [hfac]
  exact leibniz_eval_iterate_derivative_mul_eq_zero (r j) _ ℓ _
    fun d hd => eval_iterate_derivative_X_sub_C_pow (r j) d (μ j) (Nat.lt_of_le_of_lt hd hℓ)

/-- Master confluent determinant identity over any integral domain $R$: for
$F = a_n \prod_{j=1}^m (X - r_j)^{\mu_j}$ with $a_n \ne 0$ and $\sum_{j=1}^m \mu_j = n > 0$,
and any $G_1, \dots, G_n \in R[X]$ of degree $\le 2n - 2$,
$$\mathrm{dp}[F X^{n-2}, \dots, F X^0, G_1, \dots, G_n] \cdot
\left(\prod_{j=1}^m \prod_{\ell=0}^{\mu_j - 1} \ell!\right) \cdot
(-1)^{\sum_j \binom{\mu_j}{2}} \cdot \prod_{i < j} (r_i - r_j)^{\mu_i \mu_j}
= a_n^{n-1} \cdot \det\big(G_i^{(\ell)}(r_j)\big).$$ -/
theorem detPoly_augmentedPolys_mul_confluentFactor {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (hn : 0 < n) {a_n : R} (han : a_n ≠ 0) {m : ℕ} (μ : Fin m → ℕ)
    (hμ_sum : ∑ i : Fin m, μ i = n) (r : Fin m → R) {F : R[X]}
    (hF : F = C a_n * ∏ i : Fin m, (X - C (r i)) ^ (μ i)) {G : Fin n → R[X]}
    (hG : ∀ i, (G i).natDegree ≤ 2 * n - 2) :
    detPoly (augmentedPolys F G) *
      ((∏ i : Fin m, ∏ ℓ : Fin (μ i), (ℓ.1.factorial : R)) *
        ((∏ i : Fin m, (-1 : R) ^ (μ i * (μ i - 1) / 2)) *
          ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (r i - r j) ^ (μ i * μ j))) =
      a_n ^ (n - 1) * (derivConfluentEvalBlock (G ∘ finCongr hμ_sum) r).det := by
  let S := MvPolynomial (Fin (n - 1)) R
  let φ : R →+* S := MvPolynomial.C
  let β : Fin (n - 1) → S := MvPolynomial.X
  let FS : S[X] := F.map φ
  let GS : Fin n → S[X] := fun i => (G i).map φ
  let μ' : Fin ((n - 1) + m) → ℕ := Fin.append (fun _ => 1) μ
  let r' : Fin ((n - 1) + m) → S := Fin.append β (fun j => φ (r j))
  have hμ'_sum : (∑ idx : Fin ((n - 1) + m), μ' idx) = (n - 1) + n := by
    rw [Fin.sum_univ_add]
    simp [μ', hμ_sum]
  have hF_deg : F.natDegree = n := by
    rw [hF, natDegree_C_mul_prod_X_sub_C_pow han, hμ_sum]
  have haug_map :
      (fun idx => (augmentedPolys F G idx).map φ) = augmentedPolys FS GS := by
    ext idx
    refine Fin.addCases (fun k => ?_) (fun i => ?_) idx
    · simp [FS]
    · simp [GS]
  have hFS_eq : FS = C (φ a_n) * ∏ i : Fin m, (X - C (φ (r i))) ^ (μ i) := by
    dsimp only [FS]
    rw [hF, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
    refine congrArg (C (φ a_n) * ·) (Finset.prod_congr rfl fun i _ => ?_)
    simp
  let eCol : Fin ((n - 1) + n) ≃ Fin (∑ idx : Fin ((n - 1) + m), μ' idx) := finCongr hμ'_sum.symm
  have val_finCongr : ∀ {a b : ℕ} (h : a = b) (x : Fin a),
      ((finCongr h x : Fin b) : ℕ) = (x : ℕ) := by
    intro a b h x; subst h; rfl
  let W : Matrix (Fin ((n - 1) + n)) (Fin ((n - 1) + n)) S :=
    (derivConfluentVandermondeMatrix μ' r').reindex eCol.symm eCol.symm
  let M : Matrix (Fin ((n - 1) + n)) (Fin ((n - 1) + n)) S := coefMatrix (augmentedPolys FS GS)
  have hM_det : M.det = φ (detPoly (augmentedPolys F G)) := by
    rw [detPoly_def, RingHom.map_det]
    congr 1
    ext i j
    simp [M, coefMatrix_apply, ← haug_map]
  have hMW_eval :
      M * W =
        (derivConfluentEvalBlock (augmentedPolys FS GS ∘ eCol.symm) r').reindex
          eCol.symm eCol.symm := by
    have hdeg' : ∀ idx, ((augmentedPolys FS GS ∘ eCol.symm) idx).natDegree <
        ∑ j : Fin ((n - 1) + m), μ' j := by
      intro idx
      calc
        ((augmentedPolys FS GS ∘ eCol.symm) idx).natDegree
            ≤ (augmentedPolys F G (eCol.symm idx)).natDegree := by
              simpa [← haug_map] using Polynomial.natDegree_map_le
        _ < (n - 1) + n := natDegree_augmentedPolys_lt hn hF_deg hG (eCol.symm idx)
        _ = ∑ j : Fin ((n - 1) + m), μ' j := hμ'_sum.symm
    have hprod := coefMatrix_mul_derivConfluentVandermondeMatrix μ'
      (augmentedPolys FS GS ∘ eCol.symm) hdeg' r'
    ext a b
    simp only [W, Matrix.mul_apply, Matrix.reindex_apply, Equiv.symm_symm,
      Matrix.submatrix_apply]
    have hsum_eq :
        (∑ c : Fin ((n - 1) + n), M a c *
          derivConfluentVandermondeMatrix μ' r' (eCol c) (eCol b)) =
          ∑ x : Fin (∑ idx : Fin ((n - 1) + m), μ' idx),
            coefMatrix (augmentedPolys FS GS ∘ eCol.symm) (eCol a) x *
              derivConfluentVandermondeMatrix μ' r' x (eCol b) := by
      rw [← Equiv.sum_comp eCol]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hc_val : (eCol c : ℕ) = c.1 := val_finCongr hμ'_sum.symm c
      simp only [M, coefMatrix_apply, Function.comp_apply, Equiv.symm_apply_apply, Fin.val_rev,
        hc_val, hμ'_sum]
    have hprod_ab := congrFun (congrFun hprod (eCol a)) (eCol b)
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq] at hprod_ab
    rw [hsum_eq, hprod_ab]
    rfl
  let splitCol : Fin ((n - 1) + n) ≃ (Fin (n - 1)) ⊕ (Fin n) := finSumFinEquiv.symm
  let P_block : Matrix ((Fin (n - 1)) ⊕ (Fin n)) ((Fin (n - 1)) ⊕ (Fin n)) S :=
    (M * W).reindex splitCol splitCol
  have hP_blocks :
      P_block =
        Matrix.fromBlocks
          (Matrix.of fun k q : Fin (n - 1) => FS.eval (β q) * (β q) ^ (k.rev : ℕ))
          0
          (P_block.toBlocks₂₁)
          ((derivConfluentEvalBlock (GS ∘ finCongr hμ_sum) (fun j => φ (r j))).reindex
            (finCongr hμ_sum) (finCongr hμ_sum)) := by
    have hsum_natAdd : ∀ j : Fin m,
        (∑ t ∈ Finset.Iio (Fin.natAdd (n - 1) j), μ' t) =
          (n - 1) + ∑ t ∈ Finset.Iio j, μ t := by
      intro j
      have hset :
          Finset.Iio (Fin.natAdd (n - 1) j) =
            (Finset.univ : Finset (Fin (n - 1))).image (Fin.castAdd m) ∪
              (Finset.Iio j).image (Fin.natAdd (n - 1)) := by
        ext x
        simp only [Finset.mem_Iio, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and]
        constructor
        · intro hx
          refine Fin.addCases (fun k _ => Or.inl ⟨k, rfl⟩)
            (fun i hx' => Or.inr ⟨i, ?_, rfl⟩) x hx
          simp only [Fin.lt_def, Fin.val_natAdd] at hx'
          simp only [Fin.lt_def]
          omega
        · rintro (⟨k, rfl⟩ | ⟨i, hi, rfl⟩)
          · simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
            omega
          · have hi_lt : i.1 < j.1 := hi
            simp only [Fin.lt_def, Fin.val_natAdd]
            omega
      rw [hset, Finset.sum_union, Finset.sum_image, Finset.sum_image]
      · dsimp only [μ']
        simp
      · intro a _ b _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro a _ b _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · rw [Finset.disjoint_left]
        rintro _ hx hy
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨i, _, h_eq⟩ := Finset.mem_image.mp hy
        have hval := congrArg Fin.val h_eq
        rw [Fin.val_castAdd, Fin.val_natAdd] at hval
        omega
    ext row col
    rcases row with k | i <;> rcases col with q | b
    · simp only [P_block, splitCol, Matrix.reindex_apply, Equiv.symm_symm,
        Matrix.submatrix_apply, finSumFinEquiv_apply_left,
        Matrix.fromBlocks_apply₁₁, Matrix.of_apply, hMW_eval]
      have hidx : eCol (Fin.castAdd n q) =
          blockFinEquiv μ' ⟨Fin.castAdd m q, ⟨0, by simp [μ']⟩⟩ := by
        ext
        have hset : Finset.Iio (Fin.castAdd m q) = (Finset.Iio q).image (Fin.castAdd m) := by
          ext x
          simp only [Finset.mem_Iio, Finset.mem_image]
          constructor
          · intro hx
            have hx' : x.1 < q.1 := hx
            exact ⟨⟨x.1, Nat.lt_trans hx' q.2⟩, hx', Fin.ext rfl⟩
          · rintro ⟨a, ha, rfl⟩
            exact ha
        have hsum_q : (∑ j ∈ Finset.Iio (Fin.castAdd m q), μ' j) = q.1 := by
          rw [hset, Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))]
          dsimp only [μ']
          simp
        dsimp only [eCol]
        rw [val_finCongr, val_blockFinEquiv, hsum_q]
        simp
      rw [hidx, derivConfluentEvalBlock_apply_blockFinEquiv]
      simp [eCol, r']
    · simp only [P_block, splitCol, Matrix.reindex_apply, Equiv.symm_symm,
        Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, hMW_eval]
      obtain ⟨⟨j, ℓ⟩, hb⟩ := (blockFinEquiv μ).surjective ((finCongr hμ_sum).symm b)
      have hidx : eCol (Fin.natAdd (n - 1) b) =
          blockFinEquiv μ' ⟨Fin.natAdd (n - 1) j, ⟨ℓ.1, by simp [μ', ℓ.2]⟩⟩ := by
        ext
        have hb_val : (b : ℕ) = (∑ t ∈ Finset.Iio j, μ t) + ℓ.1 := by
          have := (congrArg Fin.val hb).symm
          simpa [val_blockFinEquiv] using this
        simp only [eCol, finCongr_apply, Fin.val_cast, Fin.val_natAdd, val_blockFinEquiv]
        rw [hb_val, hsum_natAdd]
        omega
      rw [hidx, derivConfluentEvalBlock_apply_blockFinEquiv, Function.comp_apply,
        Equiv.symm_apply_apply, augmentedPolys_castAdd]
      simp only [r', Fin.append_right, hFS_eq]
      rw [eval_iterate_derivative_prod_X_sub_C_pow_eq_zero (fun t => φ (r t)) μ (φ a_n)
        (X ^ (k.rev : ℕ)) j ℓ.2]
    · rfl
    · simp only [P_block, splitCol, Matrix.reindex_apply, Equiv.symm_symm,
        Matrix.submatrix_apply, finSumFinEquiv_apply_right,
        Matrix.fromBlocks_apply₂₂, hMW_eval]
      obtain ⟨⟨j, ℓ⟩, hb⟩ := (blockFinEquiv μ).surjective ((finCongr hμ_sum).symm b)
      have hidx : eCol (Fin.natAdd (n - 1) b) =
          blockFinEquiv μ' ⟨Fin.natAdd (n - 1) j, ⟨ℓ.1, by simp [μ', ℓ.2]⟩⟩ := by
        ext
        have hb_val : (b : ℕ) = (∑ t ∈ Finset.Iio j, μ t) + ℓ.1 := by
          simpa [val_blockFinEquiv] using (congrArg Fin.val hb).symm
        simp only [eCol, finCongr_apply, Fin.val_cast, Fin.val_natAdd, val_blockFinEquiv]
        rw [hb_val, hsum_natAdd]
        omega
      rw [hidx, derivConfluentEvalBlock_apply_blockFinEquiv, ← hb,
        derivConfluentEvalBlock_apply_blockFinEquiv]
      simp [eCol, r']
  have hP_det : P_block.det = (M * W).det := Matrix.det_reindex_self splitCol (M * W)
  rw [hP_blocks, Matrix.det_fromBlocks_zero₁₂, Matrix.det_reindex_self, Matrix.det_mul,
    hM_det] at hP_det
  have hA_det :
      (Matrix.of fun k q : Fin (n - 1) => FS.eval (β q) * (β q) ^ (k.rev : ℕ)).det =
        (∏ q : Fin (n - 1), FS.eval (β q)) * descVandermondeDet β := by
    rw [descVandermondeDet_def]
    exact Matrix.det_mul_row (fun q => FS.eval (β q)) (descVandermondeMatrix β)
  have hB_det :
      (derivConfluentEvalBlock (GS ∘ finCongr hμ_sum) (fun j => φ (r j))).det =
        φ (derivConfluentEvalBlock (G ∘ finCongr hμ_sum) r).det := by
    have hmap_der : ∀ (k : ℕ) (P : R[X]),
        Polynomial.map φ (Polynomial.derivative^[k] P) =
          Polynomial.derivative^[k] (Polynomial.map φ P) := by
      intro k
      induction k with
      | zero => intro P; rfl
      | succ k ih =>
        intro P
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← Polynomial.derivative_map,
          ih]
    rw [RingHom.map_det]
    congr 1
    ext i b
    obtain ⟨⟨j, ℓ⟩, rfl⟩ := (blockFinEquiv μ).surjective b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply,
      derivConfluentEvalBlock_apply_blockFinEquiv, Function.comp_apply, GS, ← hmap_der,
      Polynomial.eval_map_apply]
  have hFS_prod :
      (∏ q : Fin (n - 1), FS.eval (β q)) =
        φ (a_n ^ (n - 1)) * ∏ q : Fin (n - 1), ∏ j : Fin m, (β q - φ (r j)) ^ (μ j) := by
    have hq : ∀ q : Fin (n - 1),
        FS.eval (β q) = φ a_n * ∏ j : Fin m, (β q - φ (r j)) ^ (μ j) := by
      intro q
      rw [hFS_eq]
      simp [Polynomial.eval_prod]
    simp_rw [hq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      map_pow]
  have hW_det :
      W.det =
        φ ((∏ i : Fin m, ∏ ℓ : Fin (μ i), (ℓ.1.factorial : R)) *
          ((∏ i : Fin m, (-1 : R) ^ (μ i * (μ i - 1) / 2)) *
            ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (r i - r j) ^ (μ i * μ j))) *
        (descVandermondeDet β * ∏ q : Fin (n - 1), ∏ j : Fin m, (β q - φ (r j)) ^ (μ j)) := by
    rw [Matrix.det_reindex_self, det_derivConfluentVandermondeMatrix]
    have hfact_split :
        (∏ idx : Fin ((n - 1) + m), ∏ ℓ : Fin (μ' idx), (ℓ.1.factorial : S)) =
          φ (∏ i : Fin m, ∏ ℓ : Fin (μ i), (ℓ.1.factorial : R)) := by
      rw [Fin.prod_univ_add]
      have hleft :
          (∏ k : Fin (n - 1), ∏ ℓ : Fin (μ' (Fin.castAdd m k)), (ℓ.1.factorial : S)) = 1 := by
        refine Finset.prod_eq_one fun k _ => ?_
        have h1 : μ' (Fin.castAdd m k) = 1 := Fin.append_left _ _ k
        have huniv1 : (Finset.univ : Finset (Fin (μ' (Fin.castAdd m k)))) =
            {⟨0, by omega⟩} := by
          ext ⟨x, hx⟩
          simp only [Finset.mem_univ, Finset.mem_singleton, Fin.mk.injEq, true_iff]
          omega
        rw [huniv1, Finset.prod_singleton]
        simp
      rw [hleft, one_mul, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      have h2 : μ' (Fin.natAdd (n - 1) i) = μ i := Fin.append_right _ _ i
      generalize hx : μ' (Fin.natAdd (n - 1) i) = x
      rw [hx] at h2
      subst h2
      rw [map_prod]
      simp
    have hsign_split :
        (∏ idx : Fin ((n - 1) + m), (-1 : S) ^ (μ' idx * (μ' idx - 1) / 2)) =
          φ (∏ i : Fin m, (-1 : R) ^ (μ i * (μ i - 1) / 2)) := by
      rw [Fin.prod_univ_add]
      have hleft :
          (∏ k : Fin (n - 1), (-1 : S) ^ (μ' (Fin.castAdd m k) *
            (μ' (Fin.castAdd m k) - 1) / 2)) = 1 := by
        refine Finset.prod_eq_one fun k _ => ?_
        have h1 : μ' (Fin.castAdd m k) = 1 := Fin.append_left _ _ k
        simp [h1]
      rw [hleft, one_mul, map_prod]
      simp [μ']
    have hIoi : ∀ {N : ℕ} (a : Fin N) (f : Fin N → S),
        ∏ b ∈ Finset.Ioi a, f b = ∏ b : Fin N, if a < b then f b else 1 := by
      intro N a f
      rw [← Finset.prod_filter]
      congr 1
      ext b
      simp
    have hIoiR : ∀ {N : ℕ} (a : Fin N) (f : Fin N → R),
        ∏ b ∈ Finset.Ioi a, f b = ∏ b : Fin N, if a < b then f b else 1 := by
      intro N a f
      rw [← Finset.prod_filter]
      congr 1
      ext b
      simp
    have hvand_split :
        (∏ idx : Fin ((n - 1) + m), ∏ jdx ∈ Finset.Ioi idx,
          (r' idx - r' jdx) ^ (μ' idx * μ' jdx)) =
          descVandermondeDet β *
            (∏ q : Fin (n - 1), ∏ j : Fin m, (β q - φ (r j)) ^ (μ j)) *
            φ (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (r i - r j) ^ (μ i * μ j)) := by
      have hrewrite :
          (∏ idx : Fin ((n - 1) + m), ∏ jdx ∈ Finset.Ioi idx,
            (r' idx - r' jdx) ^ (μ' idx * μ' jdx)) =
            ∏ idx : Fin ((n - 1) + m), ∏ jdx : Fin ((n - 1) + m),
              if idx < jdx then (r' idx - r' jdx) ^ (μ' idx * μ' jdx) else 1 := by
        refine Finset.prod_congr rfl fun idx _ => hIoi idx _
      rw [hrewrite, Fin.prod_univ_add]
      have htop :
          (∏ k : Fin (n - 1), ∏ jdx : Fin ((n - 1) + m),
            if Fin.castAdd m k < jdx then (r' (Fin.castAdd m k) - r' jdx) ^
              (μ' (Fin.castAdd m k) * μ' jdx) else 1) =
            descVandermondeDet β * ∏ q : Fin (n - 1), ∏ j : Fin m, (β q - φ (r j)) ^ (μ j) := by
        simp_rw [Fin.prod_univ_add]
        rw [Finset.prod_mul_distrib]
        congr 1
        · rw [descVandermondeDet_eq_prod]
          have hrewrite2 :
              (∏ k : Fin (n - 1), ∏ q ∈ Finset.Ioi k, (β k - β q)) =
                ∏ k : Fin (n - 1), ∏ q : Fin (n - 1), if k < q then β k - β q else 1 := by
            refine Finset.prod_congr rfl fun k _ => hIoi k _
          rw [hrewrite2]
          refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun q _ => ?_
          have hlt_cc : (Fin.castAdd m k < Fin.castAdd m q) ↔ k < q := by
            change k.1 < q.1 ↔ k.1 < q.1
            exact Iff.rfl
          simp [μ', r', hlt_cc]
        · refine Finset.prod_congr rfl fun q _ => Finset.prod_congr rfl fun j _ => ?_
          have hlt_cn : Fin.castAdd m q < Fin.natAdd (n - 1) j := by
            change q.1 < (n - 1) + j.1
            omega
          simp [μ', r', hlt_cn]
      have hbot :
          (∏ i : Fin m, ∏ jdx : Fin ((n - 1) + m),
            if Fin.natAdd (n - 1) i < jdx then (r' (Fin.natAdd (n - 1) i) - r' jdx) ^
              (μ' (Fin.natAdd (n - 1) i) * μ' jdx) else 1) =
            φ (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (r i - r j) ^ (μ i * μ j)) := by
        have hrewrite3 :
            (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (r i - r j) ^ (μ i * μ j)) =
              ∏ i : Fin m, ∏ j : Fin m, if i < j then (r i - r j) ^ (μ i * μ j) else 1 := by
          refine Finset.prod_congr rfl fun i _ => hIoiR i _
        rw [hrewrite3]
        simp_rw [Fin.prod_univ_add, map_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hleft_one :
            (∏ q : Fin (n - 1), if Fin.natAdd (n - 1) i < Fin.castAdd m q then
              (r' (Fin.natAdd (n - 1) i) - r' (Fin.castAdd m q)) ^
                (μ' (Fin.natAdd (n - 1) i) * μ' (Fin.castAdd m q)) else 1) = 1 := by
          refine Finset.prod_eq_one fun q _ => ite_eq_right fun hlt => ?_
          change (n - 1) + i.1 < q.1 at hlt
          omega
        rw [hleft_one, one_mul]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hlt_nn : (Fin.natAdd (n - 1) i < Fin.natAdd (n - 1) j) ↔ i < j := by
          change (n - 1) + i.1 < (n - 1) + j.1 ↔ i.1 < j.1
          omega
        by_cases hij : i < j <;> simp [μ', r', hlt_nn, hij]
      rw [htop, hbot]
    rw [hfact_split, hsign_split, hvand_split, map_mul, map_mul]
    ring
  let U : S :=
    descVandermondeDet β * ∏ q : Fin (n - 1), ∏ j : Fin m, (β q - φ (r j)) ^ (μ j)
  have hU_ne : U ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · rw [descVandermondeDet_ne_zero_iff]
      exact MvPolynomial.X_injective
    · rw [Finset.prod_ne_zero_iff]
      intro q _
      rw [Finset.prod_ne_zero_iff]
      intro j _
      refine pow_ne_zero _ fun hzero => ?_
      let ev := MvPolynomial.eval (fun i : Fin (n - 1) => if i = q then r j + 1 else 0)
      have hev : ev (β q) - ev (φ (r j)) = 0 := by
        simpa [ev, map_sub] using congrArg ev hzero
      have hevX : ev (β q) = r j + 1 := by
        dsimp only [ev, β]
        rw [MvPolynomial.eval_X]
        simp
      have hevC : ev (φ (r j)) = r j := by
        dsimp only [ev, φ]
        rw [MvPolynomial.eval_C]
      rw [hevX, hevC] at hev
      simp at hev
  rw [hA_det, hFS_prod, hB_det, hW_det] at hP_det
  have hcancel :
      φ (detPoly (augmentedPolys F G)) *
        φ ((∏ i : Fin m, ∏ ℓ : Fin (μ i), (ℓ.1.factorial : R)) *
          ((∏ i : Fin m, (-1 : R) ^ (μ i * (μ i - 1) / 2)) *
            ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (r i - r j) ^ (μ i * μ j))) =
        φ (a_n ^ (n - 1)) * φ (derivConfluentEvalBlock (G ∘ finCongr hμ_sum) r).det := by
    apply mul_right_cancel₀ hU_ne
    calc
      φ (detPoly (augmentedPolys F G)) *
          φ ((∏ i : Fin m, ∏ ℓ : Fin (μ i), (ℓ.1.factorial : R)) *
            ((∏ i : Fin m, (-1 : R) ^ (μ i * (μ i - 1) / 2)) *
              ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (r i - r j) ^ (μ i * μ j))) * U
          = φ (detPoly (augmentedPolys F G)) *
              (φ ((∏ i : Fin m, ∏ ℓ : Fin (μ i), (ℓ.1.factorial : R)) *
                ((∏ i : Fin m, (-1 : R) ^ (μ i * (μ i - 1) / 2)) *
                  ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (r i - r j) ^ (μ i * μ j))) * U) := by
              ring
      _ = (φ (a_n ^ (n - 1)) * ∏ q : Fin (n - 1), ∏ j : Fin m, (β q - φ (r j)) ^ (μ j)) *
            descVandermondeDet β *
            φ (derivConfluentEvalBlock (G ∘ finCongr hμ_sum) r).det := hP_det.symm
      _ = (φ (a_n ^ (n - 1)) * φ (derivConfluentEvalBlock (G ∘ finCongr hμ_sum) r).det) * U := by
            dsimp [U]
            ring
  have hconst := congrArg MvPolynomial.constantCoeff hcancel
  have hC : ∀ x : R, MvPolynomial.constantCoeff (φ x) = x :=
    fun x => MvPolynomial.constantCoeff_C (Fin (n - 1)) x
  have hneg1 : MvPolynomial.constantCoeff (-(1 : S)) = (-1 : R) := by rw [map_neg, map_one]
  simpa only [map_mul, map_pow, map_prod, map_sub, map_natCast, hC, hneg1] using hconst

/-- Equation `(eqs:dp_in_roots)` (polynomial form): for $F = a_n \prod_{j=1}^n (X - \alpha_j)$
with $a_n \ne 0$ and $G_1, \dots, G_n \in R[X]$ of degree $\le 2n - 2$,
$$\mathrm{dp}[F^{(0)} X^{n-2}, \dots, F^{(0)} X^0, G_1, \dots, G_n] \cdot
V(\alpha_1, \dots, \alpha_n) = a_n^{n-1} \det(G_i(\alpha_j)).$$ -/
theorem detPoly_augmentedPolys_mul_descVandermondeDet {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} (hn : 0 < n) {a_n : R} (han : a_n ≠ 0) (α : Fin n → R) {F : R[X]}
    (hF : F = C a_n * ∏ j : Fin n, (X - C (α j))) {G : Fin n → R[X]}
    (hG : ∀ i, (G i).natDegree ≤ 2 * n - 2) :
    detPoly (augmentedPolys F G) * descVandermondeDet α =
      a_n ^ (n - 1) * (Matrix.of fun i j : Fin n => (G i).eval (α j)).det := by
  have hF' : F = C a_n * ∏ j : Fin n, (X - C (α j)) ^ (1 : ℕ) := by simpa using hF
  have hmaster := detPoly_augmentedPolys_mul_confluentFactor hn han (fun _ : Fin n => 1)
    (by simp) α hF' hG
  have hprod_vand :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ ((1 : ℕ) * 1)) = descVandermondeDet α := by
    rw [descVandermondeDet_eq_prod]
    simp
  have hblock_det :
      (derivConfluentEvalBlock (G ∘ finCongr (by simp : ∑ _ : Fin n, 1 = n)) α).det =
        (Matrix.of fun i j : Fin n => (G i).eval (α j)).det := by
    let e : Fin n ≃ Fin (∑ _ : Fin n, (1 : ℕ)) := finCongr (by simp)
    have hmat :
        derivConfluentEvalBlock (G ∘ finCongr (by simp : ∑ _ : Fin n, 1 = n)) α =
          (Matrix.of fun i j : Fin n => (G i).eval (α j)).reindex e e := by
      ext a b
      have hb : b = blockFinEquiv (fun _ : Fin n => 1) ⟨e.symm b, ⟨0, Nat.one_pos⟩⟩ := by
        ext
        simp [e, val_blockFinEquiv]
      have h1 :
          derivConfluentEvalBlock (G ∘ finCongr (by simp : ∑ _ : Fin n, 1 = n)) α a
              (blockFinEquiv (fun _ : Fin n => 1) ⟨e.symm b, ⟨0, Nat.one_pos⟩⟩) =
            (G (e.symm a)).eval (α (e.symm b)) := by
        rw [derivConfluentEvalBlock_apply_blockFinEquiv]
        simp [e]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
      conv_lhs => rw [hb]
      exact h1
    rw [hmat, Matrix.det_reindex_self]
  rw [← hprod_vand, ← hblock_det]
  simpa using hmaster

/-- Equation `(eqs:dp_in_roots)` (quotient form over a field $K$ when $\alpha_1, \dots, \alpha_n$
are pairwise distinct). -/
theorem detPoly_augmentedPolys_eq_div {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) {a_n : K}
    (han : a_n ≠ 0) {α : Fin n → K} (hα : Function.Injective α) {F : K[X]}
    (hF : F = C a_n * ∏ j : Fin n, (X - C (α j))) {G : Fin n → K[X]}
    (hG : ∀ i, (G i).natDegree ≤ 2 * n - 2) :
    detPoly (augmentedPolys F G) =
      a_n ^ (n - 1) * (Matrix.of fun i j : Fin n => (G i).eval (α j)).det /
        descVandermondeDet α := by
  have hv : descVandermondeDet α ≠ 0 := (descVandermondeDet_ne_zero_iff).mpr hα
  rw [eq_div_iff hv]
  exact detPoly_augmentedPolys_mul_descVandermondeDet hn han α hF hG

/-- The $n$-element vector of derivative-monomial polynomials
$[F^{(1)} X^{\gamma_1 - 1}, \dots, F^{(1)} X^0, \dots, F^{(s)} X^{\gamma_s - 1}, \dots,
F^{(s)} X^0]^T$ for $\boldsymbol{\gamma} \in \mathcal{M}(n)$. -/
noncomputable def derivativeBlockPolys {R : Type*} [CommRing R] (F : R[X]) (γ : List ℕ) :
    Fin (∑ j : Fin γ.length, γ[j.1]) → R[X] :=
  fun idx =>
    let p := (blockFinEquiv (fun j : Fin γ.length => γ[j.1])).symm idx
    (Polynomial.derivative^[p.1.1 + 1] F) * X ^ (p.2.rev : ℕ)

@[simp]
theorem derivativeBlockPolys_apply {R : Type*} [CommRing R] (F : R[X]) (γ : List ℕ)
    (idx : Fin (∑ j : Fin γ.length, γ[j.1])) :
    derivativeBlockPolys F γ idx =
      let p := (blockFinEquiv (fun j : Fin γ.length => γ[j.1])).symm idx
      (Polynomial.derivative^[p.1.1 + 1] F) * X ^ (p.2.rev : ℕ) :=
  rfl

theorem natDegree_derivativeBlockPolys_le_headI {R : Type*} [CommRing R] {n : ℕ} (hn : 0 < n)
    {F : R[X]} (hF : F.natDegree = n) {γ : List ℕ} (hγ : IsMultiplicityVector n γ)
    (idx : Fin (∑ j : Fin γ.length, γ[j.1])) :
    (derivativeBlockPolys F γ idx).natDegree ≤ (n - 1) + (γ.headI - 1) := by
  rw [derivativeBlockPolys_apply]
  dsimp only
  set p := (blockFinEquiv (fun j : Fin γ.length => γ[j.1])).symm idx
  have hk : (p.2.rev : ℕ) < γ[p.1.1] := p.2.rev.2
  have hγj : γ[p.1.1] ≤ γ.headI := hγ.getElem_le_headI p.1.1 p.1.2
  have hhead_pos : 1 ≤ γ.headI := hγ.headI_pos hn
  have hder : (Polynomial.derivative^[p.1.1 + 1] F).natDegree ≤ F.natDegree - (p.1.1 + 1) := by
    induction (p.1.1 + 1) with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans (Polynomial.natDegree_derivative_le (Polynomial.derivative^[k] F)) (by omega)
  rw [hF] at hder
  have hxp : (X ^ (p.2.rev : ℕ) : R[X]).natDegree ≤ (p.2.rev : ℕ) :=
    Polynomial.natDegree_X_pow_le _
  have hle := natDegree_mul_le (p := Polynomial.derivative^[p.1.1 + 1] F) (q := X ^ (p.2.rev : ℕ))
  omega

/-- Every polynomial in `derivativeBlockPolys F γ` has degree at most $2n - 2$ when
$\deg F = n > 0$ and $\boldsymbol{\gamma} \in \mathcal{M}(n)$. -/
theorem natDegree_derivativeBlockPolys_le {R : Type*} [CommRing R] {n : ℕ} (hn : 0 < n)
    {F : R[X]} (hF : F.natDegree = n) {γ : List ℕ} (hγ : IsMultiplicityVector n γ)
    (idx : Fin (∑ j : Fin γ.length, γ[j.1])) :
    (derivativeBlockPolys F γ idx).natDegree ≤ 2 * n - 2 := by
  have h1 := natDegree_derivativeBlockPolys_le_headI hn hF hγ idx
  have hhead_le : γ.headI ≤ n := hγ.headI_le
  omega

/-- Step 1 of Lemma 4.2: prepending the $n - \gamma_1$ upper rows
$F^{(0)} X^{n-2}, \dots, F^{(0)} X^{\gamma_1 - 1}$ scales the determinant polynomial by
$a_n^{n - \gamma_1}$:
$\mathrm{dp}[F^{(0)} X^{n-2}, \dots, F^{(0)} X^0, F^{(1)} X^{\gamma_1 - 1}, \dots, F^{(s)} X^0]
= a_n^{n - \gamma_1} \mathrm{dp}(P_{\boldsymbol{\gamma}})$. -/
theorem detPoly_augmentedPolys_discriminantPolys_eq {R : Type*} [CommRing R] {n : ℕ} (hn : 0 < n)
    {F : R[X]} (hF : F.natDegree = n) {γ : List ℕ} (hγ : IsMultiplicityVector n γ) :
    detPoly (augmentedPolys F
      (derivativeBlockPolys F γ ∘
        finCongr (by rw [← List.sum_ofFn, List.ofFn_getElem, hγ.sum_eq] :
          n = ∑ j : Fin γ.length, γ[j.1]))) =
      F.leadingCoeff ^ (n - γ.headI) * multiplicityDiscriminantDet F γ := by
  have val_finCongr_symm : ∀ {a b : ℕ} (h : a = b) (x : Fin b),
      (((finCongr h).symm x : Fin a) : ℕ) = (x : ℕ) := by
    intro a b h x; subst h; rfl
  have hγ_sum : (∑ j : Fin γ.length, γ[j.1]) = n := by
    rw [← List.sum_ofFn, List.ofFn_getElem, hγ.sum_eq]
  have hhead_pos : 1 ≤ γ.headI := hγ.headI_pos hn
  have hhead_le : γ.headI ≤ n := hγ.headI_le
  let d := n - γ.headI
  let m := n + γ.headI - 1
  have hdim_left : (n - 1) + n = d + m := by omega
  have hdim_right : (∑ i : Fin (γ.length + 1), blockRowCounts γ i) = m :=
    sum_blockRowCounts_eq_of_isMultiplicityVector hγ
  let G_aug := augmentedPolys F (derivativeBlockPolys F γ ∘ finCongr hγ_sum.symm)
  let G_disc := multiplicityDiscriminantPolys F γ
  let M_big : Matrix (Fin (d + m)) (Fin (d + m)) R :=
    (coefMatrix G_aug).reindex (finCongr hdim_left) (finCongr hdim_left)
  let M_small : Matrix (Fin m) (Fin m) R :=
    (coefMatrix G_disc).reindex (finCongr hdim_right) (finCongr hdim_right)
  have hdet_big : detPoly G_aug = M_big.det := by
    rw [detPoly_def, Matrix.det_reindex_self]
  have hdet_small : multiplicityDiscriminantDet F γ = M_small.det := by
    rw [multiplicityDiscriminantDet_def, detPoly_def, Matrix.det_reindex_self]
  let splitDM : Fin (d + m) ≃ Fin d ⊕ Fin m := finSumFinEquiv.symm
  let B : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) R := M_big.reindex splitDM splitDM
  have hB_blocks :
      B =
        Matrix.fromBlocks
          (Matrix.of fun i j : Fin d => (F * X ^ ((n - 2) - i.1)).coeff ((2 * n - 2) - j.1))
          (B.toBlocks₁₂)
          0
          M_small := by
    ext row col
    rcases row with i | r <;> rcases col with j | c
    · change (coefMatrix G_aug)
          ((finCongr hdim_left).symm (Fin.castAdd m i))
          ((finCongr hdim_left).symm (Fin.castAdd m j)) =
        (F * X ^ ((n - 2) - i.1)).coeff ((2 * n - 2) - j.1)
      have hi_lt : i.1 < n - γ.headI := i.2
      have hj_lt : j.1 < n - γ.headI := j.2
      have hrow : (finCongr hdim_left).symm (Fin.castAdd m i) =
          Fin.castAdd n ⟨i.1, by omega⟩ := by
        ext
        rw [val_finCongr_symm]
        rfl
      dsimp only [G_aug]
      have hn' : 1 ≤ n := hn
      rw [hrow, coefMatrix_apply, augmentedPolys_castAdd]
      have hrev1 : ((⟨i.1, by omega⟩ : Fin (n - 1)).rev : ℕ) = (n - 2) - i.1 := by
        rw [Fin.val_rev]
        change (n - 1) - (i.1 + 1) = (n - 2) - i.1
        omega
      have hrev2 : (((finCongr hdim_left).symm (Fin.castAdd m j)).rev : ℕ) = (2 * n - 2) - j.1 := by
        rw [Fin.val_rev, val_finCongr_symm, Fin.val_castAdd]
        omega
      rw [hrev1, hrev2]
    · rfl
    · change (coefMatrix G_aug)
          ((finCongr hdim_left).symm (Fin.natAdd d r))
          ((finCongr hdim_left).symm (Fin.castAdd m j)) = 0
      rw [coefMatrix_apply]
      have hn' : 1 ≤ n := hn
      have hj_lt : j.1 < n - γ.headI := j.2
      have hr_lt : r.1 < n + γ.headI - 1 := r.2
      have hcol_rev : (((finCongr hdim_left).symm (Fin.castAdd m j)).rev : ℕ) =
          (2 * n - 2) - j.1 := by
        simp only [Fin.val_rev, val_finCongr_symm, Fin.val_castAdd]
        omega
      rw [hcol_rev]
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hrow_ge : d ≤ ((finCongr hdim_left).symm (Fin.natAdd d r) : ℕ) := by
        simp only [val_finCongr_symm, Fin.val_natAdd]
        omega
      dsimp only [G_aug]
      refine Fin.addCases (fun k hk_ge => ?_) (fun idx _ => ?_)
        ((finCongr hdim_left).symm (Fin.natAdd d r)) hrow_ge
      · rw [augmentedPolys_castAdd]
        have hk_val : d ≤ k.1 := by simpa only [Fin.val_castAdd] using hk_ge
        have hxp : (X ^ ((n - 1) - (k.1 + 1)) : R[X]).natDegree ≤ (n - 1) - (k.1 + 1) :=
          Polynomial.natDegree_X_pow_le _
        have hdeg_le := natDegree_mul_le (p := F) (q := X ^ ((n - 1) - (k.1 + 1)))
        have hrev_k : (k.rev : ℕ) = (n - 1) - (k.1 + 1) := Fin.val_rev k
        rw [hrev_k]
        dsimp only [d] at hk_val
        omega
      · rw [augmentedPolys_natAdd, Function.comp_apply]
        have hdeg_le := natDegree_derivativeBlockPolys_le_headI hn hF hγ (finCongr hγ_sum.symm idx)
        omega
    · change (coefMatrix G_aug)
          ((finCongr hdim_left).symm (Fin.natAdd d r))
          ((finCongr hdim_left).symm (Fin.natAdd d c)) =
        (coefMatrix G_disc) ((finCongr hdim_right).symm r) ((finCongr hdim_right).symm c)
      rw [coefMatrix_apply, coefMatrix_apply]
      have hn' : 1 ≤ n := hn
      have hc_lt : c.1 < n + γ.headI - 1 := c.2
      have hr_lt : r.1 < n + γ.headI - 1 := r.2
      have hcol_rev :
          (((finCongr hdim_left).symm (Fin.natAdd d c)).rev : ℕ) =
            (((finCongr hdim_right).symm c).rev : ℕ) := by
        simp only [Fin.val_rev, val_finCongr_symm, Fin.val_natAdd]
        dsimp only [d]
        omega
      rw [hcol_rev]
      congr 1
      by_cases hr_pad : (r.1 : ℕ) < γ.headI - 1
      · have hleft_row : (finCongr hdim_left).symm (Fin.natAdd d r) =
            Fin.castAdd n ⟨d + r.1, by dsimp only [d]; omega⟩ := by
          ext; rw [val_finCongr_symm]; rfl
        have h0 : blockRowCounts γ 0 = γ.headI - 1 := blockRowCounts_zero γ
        have hright_row : (finCongr hdim_right).symm r =
            blockFinEquiv (blockRowCounts γ) ⟨0, ⟨r.1, h0.symm ▸ hr_pad⟩⟩ := by
          ext; rw [val_finCongr_symm, val_blockFinEquiv]; simp
        dsimp only [G_aug, G_disc]
        rw [hleft_row, hright_row, augmentedPolys_castAdd,
          multiplicityDiscriminantPolys_blockFinEquiv, discriminantPolySigma_apply]
        have hrev1 : ((⟨d + r.1, by dsimp only [d]; omega⟩ : Fin (n - 1)).rev : ℕ) =
            (n - 1) - (d + r.1 + 1) := Fin.val_rev _
        have hrev2 : ((⟨r.1, h0.symm ▸ hr_pad⟩ : Fin (blockRowCounts γ 0)).rev : ℕ) =
            blockRowCounts γ 0 - (r.1 + 1) := Fin.val_rev _
        rw [hrev1, hrev2]
        congr 1
        dsimp only [d]
        have hval0 : ((0 : Fin (γ.length + 1)) : ℕ) = 0 := rfl
        rw [hval0, Function.iterate_zero_apply]
        congr 2; omega
      · let k_sub : ℕ := r.1 - (γ.headI - 1)
        have hk_sub : k_sub < n := by omega
        have hleft_row : (finCongr hdim_left).symm (Fin.natAdd d r) =
            Fin.natAdd (n - 1) ⟨k_sub, hk_sub⟩ := by
          ext
          simp only [val_finCongr_symm, Fin.val_natAdd]
          dsimp only [d, k_sub]
          omega
        obtain ⟨⟨j, ℓ⟩, hblk⟩ :=
          (blockFinEquiv (fun j : Fin γ.length => γ[j.1])).surjective
            (finCongr hγ_sum.symm ⟨k_sub, hk_sub⟩)
        have hk_val : (∑ t ∈ Finset.Iio j, γ[t.1]) + ℓ.1 = k_sub := by
          simpa [val_blockFinEquiv] using congrArg Fin.val hblk
        have hsum_succ :
            (∑ t ∈ Finset.Iio j.succ, blockRowCounts γ t) =
              (γ.headI - 1) + ∑ t ∈ Finset.Iio j, γ[t.1] := by
          have hset : Finset.Iio j.succ = insert 0 ((Finset.Iio j).image Fin.succ) := by
            ext x
            simp only [Finset.mem_Iio, Finset.mem_insert, Finset.mem_image]
            constructor
            · intro hx
              rcases x with ⟨_ | k, hk⟩
              · left; rfl
              · right
                have hk_lt_j : k < j.1 := Nat.lt_of_succ_lt_succ hx
                refine ⟨⟨k, Nat.lt_trans hk_lt_j j.2⟩, hk_lt_j, rfl⟩
            · rintro (rfl | ⟨y, hy, rfl⟩)
              · change (0 : ℕ) < j.1 + 1
                omega
              · have hy_lt : y.1 < j.1 := hy
                change y.1 + 1 < j.1 + 1
                omega
          rw [hset, Finset.sum_insert (by simp),
            Finset.sum_image (fun a _ b _ h => Fin.succ_injective _ h)]
          simp [blockRowCounts_zero, blockRowCounts_succ]
        have hj_succ : blockRowCounts γ j.succ = γ[j.1] := blockRowCounts_succ γ j
        have hright_row : (finCongr hdim_right).symm r =
            blockFinEquiv (blockRowCounts γ) ⟨j.succ, ⟨ℓ.1, hj_succ.symm ▸ ℓ.2⟩⟩ := by
          ext
          simp only [val_finCongr_symm, val_blockFinEquiv, hsum_succ]
          dsimp only [k_sub] at hk_val
          omega
        have hsymm_blk :
            (blockFinEquiv (fun j : Fin γ.length => γ[j.1])).symm
              (finCongr hγ_sum.symm ⟨k_sub, hk_sub⟩) = ⟨j, ℓ⟩ :=
          (blockFinEquiv _).symm_apply_eq.mpr hblk.symm
        dsimp only [G_aug, G_disc]
        rw [hleft_row, hright_row, augmentedPolys_natAdd, Function.comp_apply,
          derivativeBlockPolys_apply, multiplicityDiscriminantPolys_blockFinEquiv,
          discriminantPolySigma_apply]
        dsimp only
        rw [hsymm_blk]
        simp only [Fin.val_succ, Fin.val_rev, hj_succ]
  have htop_ut :
      (Matrix.of fun i j : Fin d =>
        (F * X ^ ((n - 2) - i.1)).coeff ((2 * n - 2) - j.1)).IsUpperTriangular := by
    intro i j hji
    simp only [Matrix.of_apply]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hxp : (X ^ ((n - 2) - i.1) : R[X]).natDegree ≤ (n - 2) - i.1 :=
      Polynomial.natDegree_X_pow_le _
    have hdeg_le := natDegree_mul_le (p := F) (q := X ^ ((n - 2) - i.1))
    have hlt : j.1 < i.1 := hji
    omega
  have htop_det :
      (Matrix.of fun i j : Fin d =>
        (F * X ^ ((n - 2) - i.1)).coeff ((2 * n - 2) - j.1)).det = F.leadingCoeff ^ d := by
    rw [Matrix.det_of_isUpperTriangular htop_ut]
    have hdiag : ∀ i : Fin d,
        (Matrix.of fun a b : Fin d =>
          (F * X ^ ((n - 2) - a.1)).coeff ((2 * n - 2) - b.1)) i i = F.leadingCoeff := by
      intro i
      simp only [Matrix.of_apply, Polynomial.coeff_mul_X_pow']
      have hge : (n - 2) - i.1 ≤ (2 * n - 2) - i.1 := by omega
      simp only [hge, ↓reduceIte]
      have hsub : (2 * n - 2) - i.1 - ((n - 2) - i.1) = n := by omega
      rw [hsub, ← hF, Polynomial.coeff_natDegree]
    simp [hdiag]
  rw [hdet_big, hdet_small, ← Matrix.det_reindex_self splitDM M_big]
  change B.det = F.leadingCoeff ^ d * M_small.det
  rw [hB_blocks, Matrix.det_fromBlocks_zero₂₁, htop_det]

/-- Lemma 4.2 (`lem:D_mu_in_roots`, polynomial identity): for
$F = a_n \prod_{j=1}^n (X - \alpha_j)$ with $a_n \ne 0$ and
$\boldsymbol{\gamma} \in \mathcal{M}(n)$,
$$D(\boldsymbol{\gamma}) \cdot V(\alpha_1, \dots, \alpha_n) =
a_n^{\gamma_1 - 2} \cdot \det\big((F^{(i)} X^k)(\alpha_j)\big).$$ -/
theorem multiplicityDiscriminant_mul_descVandermondeDet {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    {a_n : K} (han : a_n ≠ 0) (α : Fin n → K) {F : K[X]}
    (hF : F = C a_n * ∏ j : Fin n, (X - C (α j))) {γ : List ℕ}
    (hγ : IsMultiplicityVector n γ) :
    multiplicityDiscriminant F γ * descVandermondeDet α =
      a_n ^ ((γ.headI : ℤ) - 2) *
        (Matrix.of fun i j : Fin n =>
          ((derivativeBlockPolys F γ ∘
            finCongr (by rw [← List.sum_ofFn, List.ofFn_getElem, hγ.sum_eq] :
              n = ∑ j : Fin γ.length, γ[j.1])) i).eval (α j)).det := by
  have hF' : F = C a_n * ∏ j : Fin n, (X - C (α j)) ^ (1 : ℕ) := by simpa using hF
  have hF_deg : F.natDegree = n := by
    rw [hF', natDegree_C_mul_prod_X_sub_C_pow han]
    simp
  have hF_lc : F.leadingCoeff = a_n := by
    rw [hF', leadingCoeff_C_mul_prod_X_sub_C_pow]
  have hF_ne : F ≠ 0 := by
    rw [hF']
    exact C_mul_prod_X_sub_C_pow_ne_zero han _ _
  have hγ_sum : (∑ j : Fin γ.length, γ[j.1]) = n := by
    rw [← List.sum_ofFn, List.ofFn_getElem, hγ.sum_eq]
  have hhead_pos : 1 ≤ γ.headI := hγ.headI_pos hn
  have hhead_le : γ.headI ≤ n := hγ.headI_le
  have h1 := detPoly_augmentedPolys_mul_descVandermondeDet hn han α hF
    (fun i => natDegree_derivativeBlockPolys_le hn hF_deg hγ (finCongr hγ_sum.symm i))
  change detPoly (augmentedPolys F (derivativeBlockPolys F γ ∘ finCongr hγ_sum.symm)) *
    descVandermondeDet α =
    a_n ^ (n - 1) *
      (Matrix.of fun i j : Fin n =>
        ((derivativeBlockPolys F γ ∘ finCongr hγ_sum.symm) i).eval (α j)).det at h1
  rw [detPoly_augmentedPolys_discriminantPolys_eq hn hF_deg hγ, hF_lc,
    ← leadingCoeff_mul_multiplicityDiscriminant hF_ne, hF_lc] at h1
  have hpow_left :
      a_n ^ (n - γ.headI) * (a_n * multiplicityDiscriminant F γ) * descVandermondeDet α =
        a_n ^ (n - γ.headI + 1) * (multiplicityDiscriminant F γ * descVandermondeDet α) := by
    rw [pow_succ']
    ring
  have hpow_right :
      a_n ^ (n - 1) *
        (Matrix.of fun i j : Fin n =>
          ((derivativeBlockPolys F γ ∘ finCongr hγ_sum.symm) i).eval (α j)).det =
        a_n ^ (n - γ.headI + 1) *
          (a_n ^ ((γ.headI : ℤ) - 2) *
            (Matrix.of fun i j : Fin n =>
              ((derivativeBlockPolys F γ ∘ finCongr hγ_sum.symm) i).eval (α j)).det) := by
    rw [← mul_assoc]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ han]
    congr 1
    omega
  rw [hpow_left, hpow_right] at h1
  exact mul_left_cancel₀ (pow_ne_zero _ han) h1

/-- Lemma 4.2 (`lem:D_mu_in_roots`, Eq. `eqs:discr_in_roots`): when $\alpha_1, \dots, \alpha_n$
are pairwise distinct,
$$D(\boldsymbol{\gamma}) = \frac{a_n^{\gamma_1 - 2} \cdot \det\big((F^{(i)} X^k)(\alpha_j)\big)}
{V(\alpha_1, \dots, \alpha_n)}.$$ -/
theorem multiplicityDiscriminant_eq_div_descVandermondeDet {K : Type*} [Field K] {n : ℕ}
    (hn : 0 < n) {a_n : K} (han : a_n ≠ 0) {α : Fin n → K} (hα : Function.Injective α)
    {F : K[X]} (hF : F = C a_n * ∏ j : Fin n, (X - C (α j))) {γ : List ℕ}
    (hγ : IsMultiplicityVector n γ) :
    multiplicityDiscriminant F γ =
      a_n ^ ((γ.headI : ℤ) - 2) *
        (Matrix.of fun i j : Fin n =>
          ((derivativeBlockPolys F γ ∘
            finCongr (by rw [← List.sum_ofFn, List.ofFn_getElem, hγ.sum_eq] :
              n = ∑ j : Fin γ.length, γ[j.1])) i).eval (α j)).det /
        descVandermondeDet α := by
  have hv : descVandermondeDet α ≠ 0 := (descVandermondeDet_ne_zero_iff).mpr hα
  rw [eq_div_iff hv]
  exact multiplicityDiscriminant_mul_descVandermondeDet hn han α hF hγ

/-- Lemma 4.4 (`lem:D_mu_in_mroots`, Eq. `eq:div_diff_det`): for a degree-$n$ polynomial
$F = a_n \prod_{j=1}^m (X - r_j)^{\mu_j}$ with $a_n \ne 0$, distinct roots $r_1, \dots, r_m$,
$\sum_{j=1}^m \mu_j = n > 0$, and $\boldsymbol{\gamma} \in \mathcal{M}(n)$,
$$D(\boldsymbol{\gamma}) = \frac{c \cdot \det\big((F^{(i)} X^k)^{(\ell)}(r_j)\big)}
{\prod_{1 \le i < j \le m} (r_i - r_j)^{\mu_i \mu_j}}$$
where $c = (-1)^{\sum_{j=1}^m \binom{\mu_j}{2}}
\left(\prod_{j=1}^m \prod_{\ell=0}^{\mu_j - 1} \ell!\right)^{-1} a_n^{\gamma_1 - 2}$. -/
theorem multiplicityDiscriminant_eq_div_confluent {K : Type*} [Field K] [CharZero K] {n m : ℕ}
    (hn : 0 < n) {a_n : K} (han : a_n ≠ 0) {r : Fin m → K} (hr : Function.Injective r)
    (μ : Fin m → ℕ) (hμ_sum : ∑ j : Fin m, μ j = n) {F : K[X]}
    (hF : F = C a_n * ∏ j : Fin m, (X - C (r j)) ^ (μ j)) {γ : List ℕ}
    (hγ : IsMultiplicityVector n γ) :
    multiplicityDiscriminant F γ =
      ((∏ j : Fin m, (-1 : K) ^ (μ j * (μ j - 1) / 2)) *
        (∏ j : Fin m, ∏ ℓ : Fin (μ j), (ℓ.1.factorial : K))⁻¹ *
        a_n ^ ((γ.headI : ℤ) - 2) *
        (derivConfluentEvalBlock
          ((derivativeBlockPolys F γ ∘
            finCongr (by rw [← List.sum_ofFn, List.ofFn_getElem, hγ.sum_eq] :
              n = ∑ j : Fin γ.length, γ[j.1])) ∘ finCongr hμ_sum)
          r).det) /
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (r i - r j) ^ (μ i * μ j)) := by
  have hF_deg : F.natDegree = n := by
    rw [hF, natDegree_C_mul_prod_X_sub_C_pow han, hμ_sum]
  have hF_lc : F.leadingCoeff = a_n := by
    rw [hF, leadingCoeff_C_mul_prod_X_sub_C_pow]
  have hγ_sum : (∑ j : Fin γ.length, γ[j.1]) = n := by
    rw [← List.sum_ofFn, List.ofFn_getElem, hγ.sum_eq]
  have hhead_pos : 1 ≤ γ.headI := hγ.headI_pos hn
  have hhead_le : γ.headI ≤ n := hγ.headI_le
  have hmaster := detPoly_augmentedPolys_mul_confluentFactor hn han μ hμ_sum r hF
    (fun i => natDegree_derivativeBlockPolys_le hn hF_deg hγ (finCongr hγ_sum.symm i))
  change detPoly (augmentedPolys F (derivativeBlockPolys F γ ∘ finCongr hγ_sum.symm)) * _ = _
    at hmaster
  rw [detPoly_augmentedPolys_discriminantPolys_eq hn hF_deg hγ, hF_lc,
    ← leadingCoeff_mul_multiplicityDiscriminant
      (by rw [hF]; exact C_mul_prod_X_sub_C_pow_ne_zero han _ _),
    hF_lc] at hmaster
  set P_fact : K := ∏ j : Fin m, ∏ ℓ : Fin (μ j), (ℓ.1.factorial : K)
  set P_sign : K := ∏ j : Fin m, (-1 : K) ^ (μ j * (μ j - 1) / 2)
  set P_vand : K := ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (r i - r j) ^ (μ i * μ j)
  set D_eval : K :=
    (derivConfluentEvalBlock
      ((derivativeBlockPolys F γ ∘ finCongr hγ_sum.symm) ∘ finCongr hμ_sum) r).det
  have hfact_ne : P_fact ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun ℓ _ =>
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ.1)
  have hvand_ne : P_vand ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
      pow_ne_zero _ (sub_ne_zero.mpr (hr.ne (ne_of_lt (Finset.mem_Ioi.mp hj))))
  have hsign_ne : P_sign ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  rw [eq_div_iff hvand_ne]
  apply mul_left_cancel₀ (pow_ne_zero (n - γ.headI + 1) han)
  apply mul_left_cancel₀ hfact_ne
  have hlhs :
      P_fact * (a_n ^ (n - γ.headI + 1) * (multiplicityDiscriminant F γ * P_vand)) =
        a_n ^ (n - γ.headI) * (a_n * multiplicityDiscriminant F γ) *
          (P_fact * (P_sign * P_vand)) * P_sign⁻¹ := by
    have hinv : P_sign * P_sign⁻¹ = 1 := mul_inv_cancel₀ hsign_ne
    calc
      P_fact * (a_n ^ (n - γ.headI + 1) * (multiplicityDiscriminant F γ * P_vand))
          = P_fact * (a_n ^ (n - γ.headI + 1) * (multiplicityDiscriminant F γ * P_vand)) *
              (P_sign * P_sign⁻¹) := by rw [hinv, mul_one]
      _ = a_n ^ (n - γ.headI) * (a_n * multiplicityDiscriminant F γ) *
            (P_fact * (P_sign * P_vand)) * P_sign⁻¹ := by rw [pow_succ']; ring
  rw [hlhs, hmaster]
  have hpow_an : a_n ^ (n - 1) = a_n ^ (n - γ.headI + 1) * a_n ^ ((γ.headI : ℤ) - 2) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ han]; congr 1; omega
  rw [hpow_an]
  have hfact_inv : P_fact * P_fact⁻¹ = 1 := mul_inv_cancel₀ hfact_ne
  have hsign_sq : P_sign * P_sign = 1 := by
    dsimp only [P_sign]; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hsign_inv : P_sign⁻¹ = P_sign :=
    mul_left_cancel₀ hsign_ne (by rw [mul_inv_cancel₀ hsign_ne, hsign_sq])
  rw [hsign_inv]
  calc
    a_n ^ (n - γ.headI + 1) * a_n ^ ((γ.headI : ℤ) - 2) * D_eval * P_sign
        = a_n ^ (n - γ.headI + 1) * (P_sign * 1 * a_n ^ ((γ.headI : ℤ) - 2) * D_eval) := by ring
    _ = a_n ^ (n - γ.headI + 1) *
          (P_sign * (P_fact * P_fact⁻¹) * a_n ^ ((γ.headI : ℤ) - 2) * D_eval) := by
          rw [hfact_inv]
    _ = P_fact *
          (a_n ^ (n - γ.headI + 1) * (P_sign * P_fact⁻¹ * a_n ^ ((γ.headI : ℤ) - 2) * D_eval)) := by
          ring

end Papers.arxiv_2301_00315
