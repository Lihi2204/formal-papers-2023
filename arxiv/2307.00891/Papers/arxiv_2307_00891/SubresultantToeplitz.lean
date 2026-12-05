module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wrya K. Kadir, Hsuan-Yin Lin, Eirik Rosnes,
   "Efficient Interpolation-Based Decoding of Reed-Solomon Codes", arXiv:2307.00891 (v1),
   https://arxiv.org/abs/2307.00891. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Polynomial.Subresultant
public import Mathlib.FieldTheory.Finite.Basic
import TauCeti.RingTheory.Polynomial.Subresultant.Euclidean

/-!
# Subresultant Matrices, Euclidean Remainder Sequences, and Toeplitz Minors

This module formalizes the elimination-theoretic foundation of the interpolation-based
Reed-Solomon decoding algorithm from Section II and Section III-B2 through Section III-B3 of
Kadir, Lin, and Rosnes (`arXiv:2307.00891v1`):

1. **Descending Sylvester matrix, resultant, subresultant matrix, and $l$-th subresultant**:
   `sylvesterMat`, `res`, `subresultantMat`, and `sres` specialize the descending-degree
   Sylvester and subresultant minor matrices of `PaperLib.RingTheory.Polynomial.Subresultant`
   to $\mathbf{S}(b, a)$, $\mathrm{res}(b, a)$, $\mathbf{S}_l(b, a)$, and $\mathrm{sres}_l(b, a)$,
   with bridges to `Polynomial.resultant` and `Polynomial.psc`.
2. **Euclidean remainder sequence and degree-appearance criterion**:
   `euclideanRemainderSeq` and `fullEuclideanSeq` model the Euclidean polynomial remainder
   sequence $\rho_{-1} = b, \rho_0 = a, \rho_1, \dots, \rho_s$ over a field, proving that all
   terms are nonzero, consecutive triples satisfy Euclidean division with strictly decreasing
   degrees, the final term is associated to $\gcd(b, a)$, and a polynomial of degree $l$ appears
   in the sequence if and only if $\mathrm{sres}_l(b, a) \neq 0$
   (`exists_mem_euclideanRemainderSeq_natDegree_eq_iff_sres_ne_zero`).
3. **Finite-field GCD and subresultant nonvanishing for $b(X) = X^{q - 1} - 1$**:
   `HasDistinctNonzeroSimpleRoots`, `SatisfiesMainFactorizationCases` (literal three-case
   factorization), and `SatisfiesMainFactorization` (general rootless-$s$ factorization) prove
   that $\gcd(X^{q - 1} - 1, a)$ is associated to $h$, a degree-$v$ polynomial appears in the
   Euclidean remainder sequence of $X^{q - 1} - 1$ and $a$, and
   $\mathrm{sres}_v(X^{q - 1} - 1, a) \neq 0$ (`gcd_X_pow_sub_one_and_sres_ne_zero`,
   `gcd_X_pow_sub_one_and_sres_ne_zero_of_cases`), together with
   `satisfiesMainFactorization_of_card_nonzeroRoots_eq` for any nonzero polynomial with $v$
   distinct nonzero roots in $\mathbb{F}_q$.
4. **Bottom-right Toeplitz submatrix reduction**:
   `subresultantToeplitzSubmatrix` models the $(d - v) \times (d - v)$ bottom-right Toeplitz
   submatrix of $\mathbf{S}_v(X^d - 1, a)$. When $m \le 2v$, the first $m - v$ columns of
   $\mathbf{S}_v(X^d - 1, a)$ form an upper-left identity block above a zero block, so
   $\mathrm{sres}_v(X^d - 1, a) = \det(\mathrm{subresultantToeplitzSubmatrix}(a, d, v))$
   (`sres_X_pow_sub_one_eq_det_subresultantToeplitzSubmatrix`) and this determinant is nonzero
   (`det_subresultantToeplitzSubmatrix_ne_zero`).

## Main declarations

- `Papers.arxiv_2307_00891.sylvesterMat`, `Papers.arxiv_2307_00891.res`,
  `Papers.arxiv_2307_00891.subresultantMat`, `Papers.arxiv_2307_00891.sres`.
- `Papers.arxiv_2307_00891.euclideanRemainderSeq`, `Papers.arxiv_2307_00891.fullEuclideanSeq`,
  `Papers.arxiv_2307_00891.getLast_euclideanRemainderSeq_associated_gcd`,
  `Papers.arxiv_2307_00891.euclidean_division_step_of_euclideanRemainderSeq`,
  `Papers.arxiv_2307_00891.exists_mem_euclideanRemainderSeq_natDegree_eq_iff_sres_ne_zero`.
- `Papers.arxiv_2307_00891.HasDistinctNonzeroSimpleRoots`,
  `Papers.arxiv_2307_00891.SatisfiesMainFactorizationCases`,
  `Papers.arxiv_2307_00891.SatisfiesMainFactorization`,
  `Papers.arxiv_2307_00891.SatisfiesMainFactorizationCases.toSatisfiesMainFactorization`,
  `Papers.arxiv_2307_00891.satisfiesMainFactorization_of_card_nonzeroRoots_eq`,
  `Papers.arxiv_2307_00891.gcd_X_pow_sub_one_and_sres_ne_zero`,
  `Papers.arxiv_2307_00891.gcd_X_pow_sub_one_and_sres_ne_zero_of_cases`.
- `Papers.arxiv_2307_00891.subresultantToeplitzSubmatrix`,
  `Papers.arxiv_2307_00891.sres_X_pow_sub_one_eq_det_subresultantToeplitzSubmatrix`,
  `Papers.arxiv_2307_00891.det_subresultantToeplitzSubmatrix_ne_zero`,
  `Papers.arxiv_2307_00891.det_subresultantToeplitzSubmatrix_ne_zero_of_cases`.

## Source correspondence

- Section II (lines 385–386): `euclideanRemainderSeq`, `fullEuclideanSeq`,
  `getLast_euclideanRemainderSeq_associated_gcd`,
  `euclidean_division_step_of_euclideanRemainderSeq`.
- Section III-B2, Definitions 2 & 3 (lines 540–601): `sylvesterMat`, `res`, `res_eq_resultant`,
  `subresultantMat`, `sres`, `sres_eq_psc`, `sres_zero_eq_res`.
- Section III-B3, Theorem 3 (`\label{thm:Euclidean_rem}`, lines 606–608):
  `exists_mem_euclideanRemainderSeq_natDegree_eq_iff_sres_ne_zero`.
- Section III-B3, Theorem 4 (`\label{Th:main}`, lines 616–640) & Remark 1 (`\label{eq:Sv}`,
  lines 642–702): `HasDistinctNonzeroSimpleRoots`, `SatisfiesMainFactorizationCases`,
  `SatisfiesMainFactorization`, `SatisfiesMainFactorizationCases.toSatisfiesMainFactorization`,
  `satisfiesMainFactorization_of_card_nonzeroRoots_eq`, `gcd_X_pow_sub_one_and_sres_ne_zero`,
  `gcd_X_pow_sub_one_and_sres_ne_zero_of_cases`, `subresultantToeplitzSubmatrix`,
  `sres_X_pow_sub_one_eq_det_subresultantToeplitzSubmatrix`,
  `det_subresultantToeplitzSubmatrix_ne_zero`, `det_subresultantToeplitzSubmatrix_ne_zero_of_cases`.

## Formalization Notes

In Section III-B3, Case (iii) of Theorem 4 (`\label{Th:main}`, lines 622–623) requires the
rootless factor $s \in \mathbb{F}_q[x]$ in $a = h \cdot s \cdot r \cdot x^u$ to be irreducible of
degree at least $2$, and the proof of Lemma 2 (`\label{Lemma:poly_g(v=n-t)}`, lines 837–842)
asserts that any polynomial $\tilde{g}(x)$ whose additional factors are not all linear satisfies
Case (iii). When $\deg(\tilde{g}) - v \ge 4$, the product $s$ of the nonlinear irreducible factors
of $\tilde{g}$ can be reducible while having no roots in $\mathbb{F}_q$. Replacing irreducibility
of $s$ by $\forall x \in \mathbb{F}_q,\; s(x) \neq 0$ (`SatisfiesMainFactorization`) preserves
$\gcd(X^{q - 1} - 1, a) = h$ and $\mathrm{sres}_v(X^{q - 1} - 1, a) \neq 0$ and holds for every
nonzero polynomial $a$ with $v$ distinct nonzero roots in $\mathbb{F}_q$
(`satisfiesMainFactorization_of_card_nonzeroRoots_eq`).
-/

@[expose] public section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2307_00891

/-! ### Part 1: Sylvester Matrix, Resultant, Subresultant Matrix, and $l$-th Subresultant -/

section SylvesterAndSubresultant

/-- The $(d + m) \times (d + m)$ descending-degree Sylvester matrix $\mathbf{S}(b, a)$ of
polynomials $b$ and $a$ with formal degrees $d$ and $m$. The first $m$ columns hold shifted
coefficients of $b$ and the last $d$ columns hold shifted coefficients of $a$ in descending
degree order. -/
def sylvesterMat {R : Type*} [Semiring R] (b a : R[X]) (d m : ℕ) :
    Matrix (Fin (d + m)) (Fin (d + m)) R :=
  Polynomial.descSylvesterMatrix b a d m

/-- Definitional unfolding of `sylvesterMat`. -/
theorem sylvesterMat_def {R : Type*} [Semiring R] (b a : R[X]) (d m : ℕ) :
    sylvesterMat b a d m = Polynomial.descSylvesterMatrix b a d m := rfl

@[simp, grind =]
theorem sylvesterMat_apply {R : Type*} [Semiring R] (b a : R[X]) (d m : ℕ) (r c : Fin (d + m)) :
    sylvesterMat b a d m r c =
      if (c : ℕ) < m then
        if (c : ℕ) ≤ r ∧ (r : ℕ) ≤ (c : ℕ) + d then b.coeff (d + (c : ℕ) - r) else 0
      else
        let c' := (c : ℕ) - m
        if c' ≤ r ∧ (r : ℕ) ≤ c' + m then a.coeff (m + c' - r) else 0 := rfl

/-- The resultant $\mathrm{res}(b, a) = \det \mathbf{S}(b, a)$ of polynomials $b$ and $a$ at formal
degrees $d$ and $m$. -/
def res {R : Type*} [CommRing R] (b a : R[X]) (d m : ℕ) : R := (sylvesterMat b a d m).det

/-- Definitional unfolding of `res`. -/
theorem res_def {R : Type*} [CommRing R] (b a : R[X]) (d m : ℕ) :
    res b a d m = (sylvesterMat b a d m).det := rfl

/-- The determinant of the descending Sylvester matrix $\mathbf{S}(b, a)$ coincides with
`Polynomial.resultant b a d m`. -/
@[simp]
theorem res_eq_resultant {R : Type*} [CommRing R] (b a : R[X]) (d m : ℕ) :
    res b a d m = Polynomial.resultant b a d m :=
  Polynomial.det_descSylvesterMatrix_eq_resultant b a d m

/-- The $(d + m - 2l) \times (d + m - 2l)$ descending-degree subresultant matrix
$\mathbf{S}_l(b, a)$ of polynomials $b$ and $a$ with formal degrees $d$ and $m$. -/
def subresultantMat {R : Type*} [Semiring R] (b a : R[X]) (d m l : ℕ) :
    Matrix (Fin (d + m - 2 * l)) (Fin (d + m - 2 * l)) R :=
  Polynomial.descSubresultantMinorMatrix b a d m l l

/-- Definitional unfolding of `subresultantMat`. -/
theorem subresultantMat_def {R : Type*} [Semiring R] (b a : R[X]) (d m l : ℕ) :
    subresultantMat b a d m l = Polynomial.descSubresultantMinorMatrix b a d m l l := rfl

private theorem descSubresultantRowIndex_self (d m l : ℕ) (r : Fin (d + m - 2 * l)) :
    Polynomial.descSubresultantRowIndex d m l l r = ⟨r.val, by have := r.isLt; omega⟩ := by
  apply Fin.ext; rw [Polynomial.val_descSubresultantRowIndex]; dsimp only
  have := r.isLt; split_ifs <;> omega

@[simp, grind =]
theorem subresultantMat_apply {R : Type*} [Semiring R] (b a : R[X]) (d m l : ℕ)
    (r c : Fin (d + m - 2 * l)) :
    subresultantMat b a d m l r c =
      Polynomial.descSubresultantMatrix b a d m l ⟨r.val, by have := r.isLt; omega⟩ c := by
  rw [subresultantMat_def, Polynomial.descSubresultantMinorMatrix_apply,
    descSubresultantRowIndex_self]

/-- At index $l = 0$, the subresultant matrix $\mathbf{S}_0(b, a)$ is the Sylvester matrix
$\mathbf{S}(b, a)$. -/
@[simp]
theorem subresultantMat_zero {R : Type*} [Semiring R] (b a : R[X]) (d m : ℕ) :
    subresultantMat b a d m 0 = sylvesterMat b a d m :=
  Polynomial.descSubresultantMinorMatrix_zero b a d m

/-- The $l$-th scalar subresultant $\mathrm{sres}_l(b, a) = \det \mathbf{S}_l(b, a)$ of polynomials
$b$ and $a$ at formal degrees $d$ and $m$. -/
def sres {R : Type*} [CommRing R] (b a : R[X]) (d m l : ℕ) : R := (subresultantMat b a d m l).det

/-- Definitional unfolding of `sres`. -/
theorem sres_def {R : Type*} [CommRing R] (b a : R[X]) (d m l : ℕ) :
    sres b a d m l = (subresultantMat b a d m l).det := rfl

/-- For $l \le \min(d, m)$, the $l$-th subresultant $\mathrm{sres}_l(b, a)$ coincides with the
principal subresultant coefficient `Polynomial.psc b a d m l`. -/
theorem sres_eq_psc {R : Type*} [CommRing R] (b a : R[X]) {d m l : ℕ} (hl : l ≤ min d m) :
    sres b a d m l = Polynomial.psc b a d m l :=
  Polynomial.det_descSubresultantMinorMatrix_self_eq_psc b a hl

/-- The $0$-th subresultant $\mathrm{sres}_0(b, a)$ is the resultant $\mathrm{res}(b, a)$. -/
@[simp]
theorem sres_zero_eq_res {R : Type*} [CommRing R] (b a : R[X]) (d m : ℕ) :
    sres b a d m 0 = res b a d m := by
  rw [sres_def, subresultantMat_zero, res_def]

end SylvesterAndSubresultant

/-! ### Part 2: Euclidean Remainder Sequence and Subresultant Degree Criterion -/

section EuclideanRemainderSeq

private theorem natDegree_ne_zero_of_mod_ne_zero {K : Type*} [Field K] {b a : K[X]}
    (ha : a ≠ 0) (hmod : b % a ≠ 0) : a.natDegree ≠ 0 := by
  intro h0
  have hlt : (b % a).degree < a.degree := Polynomial.degree_mod_lt b ha
  have hle : a.degree ≤ 0 := by simpa [h0] using Polynomial.degree_le_natDegree (p := a)
  exact not_lt_of_ge (hle.trans (Polynomial.zero_le_degree_iff.mpr hmod)) hlt

private theorem natDegree_eq_of_associated {R : Type*} [Semiring R] [NoZeroDivisors R]
    [Nontrivial R] {p q : R[X]} (h : Associated p q) : p.natDegree = q.natDegree := by
  rcases h with ⟨u, rfl⟩
  by_cases hp : p = 0
  · simp [hp]
  · rw [Polynomial.natDegree_mul hp u.isUnit.ne_zero,
      Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero]

variable {K : Type*} [Field K] [DecidableEq K]

/-- The Euclidean remainder sequence $(\rho_0, \rho_1, \dots, \rho_s)$ starting from $\rho_0 = a$
for initial polynomials $\rho_{-1} = b$ and $\rho_0 = a$ over a field $K$. When $a = 0$ the list is
empty; when $a \neq 0$, the recursion terminates at the first remainder $\rho_s$ dividing
$\rho_{s - 1}$, i.e., when $\rho_{s - 1} \bmod \rho_s = 0$. -/
noncomputable def euclideanRemainderSeq (b a : K[X]) : List K[X] :=
  if a = 0 then [] else if b % a = 0 then [a] else a :: euclideanRemainderSeq a (b % a)
termination_by a.natDegree
decreasing_by exact Polynomial.natDegree_mod_lt b (natDegree_ne_zero_of_mod_ne_zero ‹_› ‹_›)

/-- Definitional unfolding of `euclideanRemainderSeq`. -/
theorem euclideanRemainderSeq_def (b a : K[X]) :
    euclideanRemainderSeq b a =
      if a = 0 then [] else if b % a = 0 then [a] else a :: euclideanRemainderSeq a (b % a) := by
  rw [euclideanRemainderSeq]

@[simp]
theorem euclideanRemainderSeq_zero_right (b : K[X]) :
    euclideanRemainderSeq b (0 : K[X]) = [] := by
  rw [euclideanRemainderSeq_def, ite_eq_left rfl]

theorem euclideanRemainderSeq_of_mod_eq_zero {b a : K[X]} (ha : a ≠ 0) (hmod : b % a = 0) :
    euclideanRemainderSeq b a = [a] := by
  rw [euclideanRemainderSeq_def, ite_eq_right ha, ite_eq_left hmod]

theorem euclideanRemainderSeq_of_mod_ne_zero {b a : K[X]} (ha : a ≠ 0) (hmod : b % a ≠ 0) :
    euclideanRemainderSeq b a = a :: euclideanRemainderSeq a (b % a) := by
  rw [euclideanRemainderSeq_def, ite_eq_right ha, ite_eq_right hmod]

/-- The full Euclidean sequence $[\rho_{-1}, \rho_0, \rho_1, \dots, \rho_s] = b ::
\mathrm{euclideanRemainderSeq}(b, a)$ including the initial dividend $\rho_{-1} = b$. -/
noncomputable def fullEuclideanSeq (b a : K[X]) : List K[X] := b :: euclideanRemainderSeq b a

/-- Definitional unfolding of `fullEuclideanSeq`. -/
theorem fullEuclideanSeq_def (b a : K[X]) :
    fullEuclideanSeq b a = b :: euclideanRemainderSeq b a := rfl

/-- When $a \neq 0$, the Euclidean remainder sequence of $b$ and $a$ is nonempty. -/
theorem euclideanRemainderSeq_ne_nil {b a : K[X]} (ha : a ≠ 0) :
    euclideanRemainderSeq b a ≠ [] := by
  rw [euclideanRemainderSeq_def, ite_eq_right ha]; split_ifs <;> simp

/-- When $a \neq 0$, `fullEuclideanSeq b a` has length at least $2$. -/
theorem two_le_length_fullEuclideanSeq {b a : K[X]} (ha : a ≠ 0) :
    2 ≤ (fullEuclideanSeq b a).length := by
  have hpos := List.length_pos_of_ne_nil (euclideanRemainderSeq_ne_nil (b := b) ha)
  simp only [fullEuclideanSeq, List.length_cons]; omega

/-- When $a \neq 0$, the head $\rho_0$ of `euclideanRemainderSeq b a` is $a$. -/
@[simp]
theorem head_euclideanRemainderSeq {b a : K[X]} (ha : a ≠ 0) :
    (euclideanRemainderSeq b a).head (euclideanRemainderSeq_ne_nil ha) = a := by
  by_cases hmod : b % a = 0
  · simp [euclideanRemainderSeq_of_mod_eq_zero ha hmod]
  · simp [euclideanRemainderSeq_of_mod_ne_zero ha hmod]

/-- Every polynomial appearing in `euclideanRemainderSeq b a` is nonzero. -/
theorem ne_zero_of_mem_euclideanRemainderSeq {b a : K[X]} :
    ∀ p ∈ euclideanRemainderSeq b a, p ≠ 0 := by
  induction b, a using euclideanRemainderSeq.induct with
  | case1 b => simp
  | case2 b a ha hmod =>
    rw [euclideanRemainderSeq_of_mod_eq_zero ha hmod]
    intro p hp; rcases List.mem_singleton.mp hp with rfl; exact ha
  | case3 b a ha hmod ih =>
    rw [euclideanRemainderSeq_of_mod_ne_zero ha hmod]
    intro p hp; rcases List.mem_cons.mp hp with rfl | hp
    · exact ha
    · exact ih p hp

/-- Every polynomial appearing in `euclideanRemainderSeq b a` has natural degree at most
`a.natDegree`. -/
theorem natDegree_le_of_mem_euclideanRemainderSeq {b a : K[X]} :
    ∀ p ∈ euclideanRemainderSeq b a, p.natDegree ≤ a.natDegree := by
  induction b, a using euclideanRemainderSeq.induct with
  | case1 b => simp
  | case2 b a ha hmod =>
    rw [euclideanRemainderSeq_of_mod_eq_zero ha hmod]
    intro p hp; rcases List.mem_singleton.mp hp with rfl; exact le_rfl
  | case3 b a ha hmod ih =>
    rw [euclideanRemainderSeq_of_mod_ne_zero ha hmod]
    intro p hp; rcases List.mem_cons.mp hp with rfl | hp
    · exact le_rfl
    · exact (ih p hp).trans
        (Polynomial.natDegree_mod_lt b (natDegree_ne_zero_of_mod_ne_zero ha hmod)).le

private theorem associated_gcd_mod_step (b a : K[X]) :
    Associated (EuclideanDomain.gcd a (b % a)) (EuclideanDomain.gcd b a) := by
  refine associated_of_dvd_dvd
    (EuclideanDomain.dvd_gcd ?_ (EuclideanDomain.gcd_dvd_left a (b % a)))
    (EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right b a) ?_)
  · have h := dvd_add (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left a (b % a)) (b / a))
      (EuclideanDomain.gcd_dvd_right a (b % a))
    rwa [EuclideanDomain.div_add_mod] at h
  · have h := dvd_sub (EuclideanDomain.gcd_dvd_left b a)
      (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right b a) (b / a))
    rwa [← EuclideanDomain.mod_eq_sub_mul_div] at h

/-- The final polynomial $\rho_s$ of `euclideanRemainderSeq b a` (for $a \neq 0$) is associated to
`EuclideanDomain.gcd b a`. -/
theorem getLast_euclideanRemainderSeq_associated_gcd {b a : K[X]} (ha : a ≠ 0) :
    Associated ((euclideanRemainderSeq b a).getLast (euclideanRemainderSeq_ne_nil ha))
      (EuclideanDomain.gcd b a) := by
  induction b, a using euclideanRemainderSeq.induct with
  | case1 b => exact absurd rfl ha
  | case2 b a ha hmod =>
    simpa [euclideanRemainderSeq_of_mod_eq_zero ha hmod] using
      associated_of_dvd_dvd (EuclideanDomain.dvd_gcd (EuclideanDomain.mod_eq_zero.mp hmod) dvd_rfl)
        (EuclideanDomain.gcd_dvd_right b a)
  | case3 b a ha hmod ih =>
    have hlast : (euclideanRemainderSeq b a).getLast (euclideanRemainderSeq_ne_nil ha) =
        (euclideanRemainderSeq a (b % a)).getLast (euclideanRemainderSeq_ne_nil hmod) := by
      simp [euclideanRemainderSeq_of_mod_ne_zero ha hmod,
        List.getLast_cons (euclideanRemainderSeq_ne_nil hmod)]
    rw [hlast]; exact (ih hmod).trans (associated_gcd_mod_step b a)

private theorem getElem_fullEuclideanSeq_succ {b a : K[X]} (ha : a ≠ 0) (hmod : b % a ≠ 0)
    (k : ℕ) (hk : k + 1 < (fullEuclideanSeq b a).length) :
    (fullEuclideanSeq b a)[k + 1]'hk =
      (fullEuclideanSeq a (b % a))[k]'(by
        rw [fullEuclideanSeq_def, euclideanRemainderSeq_of_mod_ne_zero ha hmod,
          List.length_cons, ← fullEuclideanSeq_def] at hk; omega) := by
  simp [fullEuclideanSeq_def, euclideanRemainderSeq_of_mod_ne_zero ha hmod]

/-- Every consecutive triple $(\rho_{i - 2}, \rho_{i - 1}, \rho_i)$ in
`P = fullEuclideanSeq b a` (for $a \neq 0$) satisfies the Euclidean division relation
$\rho_i = \rho_{i - 2} \bmod \rho_{i - 1}$,
$\rho_{i - 2} = (\rho_{i - 2} / \rho_{i - 1}) \cdot \rho_{i - 1} + \rho_i$ with
$\deg(\rho_i) < \deg(\rho_{i - 1})$, and the terminal entry $\rho_s$ divides $\rho_{s - 1}$. -/
theorem euclidean_division_step_of_euclideanRemainderSeq {b a : K[X]} (ha : a ≠ 0) :
    (2 ≤ (fullEuclideanSeq b a).length) ∧
    (∀ (i : ℕ) (hi : i + 2 < (fullEuclideanSeq b a).length),
      (fullEuclideanSeq b a)[i + 2]'hi =
        ((fullEuclideanSeq b a)[i]'(by omega)) % ((fullEuclideanSeq b a)[i + 1]'(by omega)) ∧
      (fullEuclideanSeq b a)[i]'(by omega) =
        (((fullEuclideanSeq b a)[i]'(by omega)) / ((fullEuclideanSeq b a)[i + 1]'(by omega))) *
          ((fullEuclideanSeq b a)[i + 1]'(by omega)) + ((fullEuclideanSeq b a)[i + 2]'hi) ∧
      ((fullEuclideanSeq b a)[i + 2]'hi).natDegree <
        ((fullEuclideanSeq b a)[i + 1]'(by omega)).natDegree) ∧
    ((fullEuclideanSeq b a)[(fullEuclideanSeq b a).length - 1]'
        (by have := two_le_length_fullEuclideanSeq (b := b) ha; omega) ∣
      (fullEuclideanSeq b a)[(fullEuclideanSeq b a).length - 2]'
        (by have := two_le_length_fullEuclideanSeq (b := b) ha; omega)) := by
  induction b, a using euclideanRemainderSeq.induct with
  | case1 b => exact absurd rfl ha
  | case2 b a ha hmod =>
    have hfull : fullEuclideanSeq b a = [b, a] := by
      simp [fullEuclideanSeq, euclideanRemainderSeq_of_mod_eq_zero ha hmod]
    refine ⟨by simp [hfull], fun i hi ↦ by simp [hfull] at hi, ?_⟩
    simpa [hfull] using EuclideanDomain.mod_eq_zero.mp hmod
  | case3 b a ha hmod ih =>
    obtain ⟨hlen, hstep, hdvd⟩ := ih hmod
    have hlen_eq : (fullEuclideanSeq b a).length = (fullEuclideanSeq a (b % a)).length + 1 := by
      rw [fullEuclideanSeq_def, euclideanRemainderSeq_of_mod_ne_zero ha hmod,
        List.length_cons, ← fullEuclideanSeq_def]
    refine ⟨by omega, fun i hi ↦ ?_, ?_⟩
    · cases i with
      | zero =>
        have h0 : (fullEuclideanSeq b a)[0]'(by omega) = b := rfl
        have h1 : (fullEuclideanSeq b a)[1]'(by omega) = a := by
          rw [getElem_fullEuclideanSeq_succ ha hmod 0]; rfl
        have h2 : (fullEuclideanSeq b a)[2]'hi = b % a := by
          rw [getElem_fullEuclideanSeq_succ ha hmod 1]
          have hhead := head_euclideanRemainderSeq (b := a) (a := b % a) hmod
          rw [← List.getElem_zero (List.length_pos_of_ne_nil (euclideanRemainderSeq_ne_nil hmod))]
            at hhead
          simpa [fullEuclideanSeq] using hhead
        rw [h0, h1, h2]
        refine ⟨rfl, ?_, Polynomial.natDegree_mod_lt b (natDegree_ne_zero_of_mod_ne_zero ha hmod)⟩
        have hdiv := (EuclideanDomain.div_add_mod b a).symm; linear_combination hdiv
      | succ i =>
        rw [getElem_fullEuclideanSeq_succ ha hmod i (by omega),
          getElem_fullEuclideanSeq_succ ha hmod (i + 1) (by omega),
          getElem_fullEuclideanSeq_succ ha hmod (i + 2) hi]
        exact hstep i (by omega)
    · have hsub1 : (fullEuclideanSeq b a).length - 1 =
          ((fullEuclideanSeq a (b % a)).length - 1) + 1 := by omega
      have hsub2 : (fullEuclideanSeq b a).length - 2 =
          ((fullEuclideanSeq a (b % a)).length - 2) + 1 := by omega
      have e1 : (fullEuclideanSeq b a)[(fullEuclideanSeq b a).length - 1]'(by omega) =
          (fullEuclideanSeq a (b % a))[(fullEuclideanSeq a (b % a)).length - 1]'(by omega) := by
        simp only [hsub1, getElem_fullEuclideanSeq_succ ha hmod]
      have e2 : (fullEuclideanSeq b a)[(fullEuclideanSeq b a).length - 2]'(by omega) =
          (fullEuclideanSeq a (b % a))[(fullEuclideanSeq a (b % a)).length - 2]'(by omega) := by
        simp only [hsub2, getElem_fullEuclideanSeq_succ ha hmod]
      rw [e1, e2]; exact hdvd

/-- Auxiliary degree-appearance criterion with upper bound `hb : b.natDegree ≤ d`: for $a \neq 0$ of
degree $m \le d$ and any $l \le m$, a polynomial of degree $l$ appears in
`euclideanRemainderSeq b a` if and only if $\mathrm{sres}_l(b, a) \neq 0$. -/
theorem exists_mem_euclideanRemainderSeq_natDegree_eq_iff_sres_ne_zero_of_le
    {b a : K[X]} {d m l : ℕ} (hb : b.natDegree ≤ d) (ha0 : a ≠ 0) (ha : a.natDegree = m)
    (hdm : m ≤ d) (hl : l ≤ m) :
    (∃ p ∈ euclideanRemainderSeq b a, p.natDegree = l) ↔ sres b a d m l ≠ 0 := by
  rw [sres_eq_psc b a (le_min (hl.trans hdm) hl)]
  induction m using Nat.strong_induction_on generalizing b a d l with
  | ind m ih =>
    rcases eq_or_lt_of_le hl with rfl | hlt
    · refine ⟨fun _ ↦ ?_, fun _ ↦
        ⟨(euclideanRemainderSeq b a).head (euclideanRemainderSeq_ne_nil ha0),
          List.head_mem _, by rw [head_euclideanRemainderSeq (b := b) ha0, ha]⟩⟩
      rw [Polynomial.psc_right_bound]
      have hlc : a.coeff l ≠ 0 := by
        rw [← ha, Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr ha0
      exact pow_ne_zero _ hlc
    · by_cases hmod : b % a = 0
      · rw [euclideanRemainderSeq_of_mod_eq_zero ha0 hmod]
        have hdvd : a ∣ b := EuclideanDomain.mod_eq_zero.mp hmod
        have hassoc : Associated a (EuclideanDomain.gcd b a) :=
          associated_of_dvd_dvd (EuclideanDomain.dvd_gcd hdvd dvd_rfl)
            (EuclideanDomain.gcd_dvd_right b a)
        have hgcd_deg : (EuclideanDomain.gcd b a).natDegree = m :=
          (natDegree_eq_of_associated hassoc.symm).trans ha
        have hpsc0 : Polynomial.psc b a d m l = 0 :=
          Polynomial.psc_eq_zero_of_lt_natDegree_gcd hb ha.le (by omega)
        simp [hpsc0, ha, hlt.ne']
      · rw [euclideanRemainderSeq_of_mod_ne_zero ha0 hmod]
        have hmem_iff : (∃ p ∈ a :: euclideanRemainderSeq a (b % a), p.natDegree = l) ↔
            (∃ p ∈ euclideanRemainderSeq a (b % a), p.natDegree = l) := by
          refine ⟨fun ⟨p, hp, hdeg⟩ ↦ ?_, fun ⟨p, hp, hdeg⟩ ↦ ⟨p, List.mem_cons_of_mem a hp, hdeg⟩⟩
          rcases List.mem_cons.mp hp with rfl | hp
          · omega
          · exact ⟨p, hp, hdeg⟩
        rw [hmem_iff]
        set r := (b % a).natDegree
        have hrm : r < m :=
          ha ▸ Polynomial.natDegree_mod_lt b (natDegree_ne_zero_of_mod_ne_zero ha0 hmod)
        by_cases hlr : l ≤ r
        · have hstep : Polynomial.psc b a d m l =
              (-1) ^ ((d - l) * (m - l)) * a.leadingCoeff ^ (d - r) *
                Polynomial.psc a (b % a) m r l := by
            simpa [ha] using (Polynomial.psc_eq_sign_mul_leadingCoeff_pow_mul_psc_mod
              (p := b) (q := a) (m := d) (r := r) (j := l)
              hb le_rfl (hrm.le.trans hdm) hlr (by omega))
          have hfac : (-1 : K) ^ ((d - l) * (m - l)) * a.leadingCoeff ^ (d - r) ≠ 0 :=
            mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
              (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr ha0))
          rw [ih r hrm ha.le hmod rfl hrm.le hlr, hstep, mul_ne_zero_iff,
            and_iff_right hfac, ← sres_eq_psc a (b % a) (le_min (hlr.trans hrm.le) hlr)]
        · push Not at hlr
          have hnot : ¬ ∃ p ∈ euclideanRemainderSeq a (b % a), p.natDegree = l := by
            rintro ⟨p, hp, hdeg⟩
            have hple := natDegree_le_of_mem_euclideanRemainderSeq p hp; omega
          have hpsc0 : Polynomial.psc b a d m l = 0 := by
            simpa [ha] using (Polynomial.psc_eq_zero_of_natDegree_mod_lt
              (p := b) (q := a) (m := d) (j := l) hb hlr (by omega) (hl.trans hdm))
          simp [hnot, hpsc0]

/-- For polynomials $b, a \in K[X]$ with $a \neq 0$, $\deg(b) = d$, $\deg(a) = m$, $m \le d$, and
$0 \le l \le m$, a polynomial of degree $l$ appears in `euclideanRemainderSeq b a` if and only if
$\mathrm{sres}_l(b, a) \neq 0$. -/
theorem exists_mem_euclideanRemainderSeq_natDegree_eq_iff_sres_ne_zero
    {b a : K[X]} {d m l : ℕ} (hb : b.natDegree = d) (ha0 : a ≠ 0) (ha : a.natDegree = m)
    (hdm : m ≤ d) (hl : l ≤ m) :
    (∃ p ∈ euclideanRemainderSeq b a, p.natDegree = l) ↔ sres b a d m l ≠ 0 :=
  exists_mem_euclideanRemainderSeq_natDegree_eq_iff_sres_ne_zero_of_le hb.le ha0 ha hdm hl

end EuclideanRemainderSeq

/-! ### Part 3: Finite-Field Factorization and $\mathrm{sres}_v(X^{q - 1} - 1, a) \neq 0$ -/

section MainSubresultantTheorem

private theorem isUnit_of_natDegree_eq_zero {F : Type*} [Field F] {c : F[X]}
    (hc0 : c ≠ 0) (hdeg : c.natDegree = 0) : IsUnit c := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
  exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h0 ↦
    hc0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, h0, map_zero]))

private theorem isCoprime_X_sub_C_of_eval_ne_zero {F : Type*} [Field F] {f : F[X]} {x : F}
    (hfx : f.eval x ≠ 0) : IsCoprime (Polynomial.X - Polynomial.C x) f := by
  set c := f.eval x
  have hc : c ≠ 0 := hfx
  have hdvd : Polynomial.X - Polynomial.C x ∣ f - Polynomial.C c := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub,
      Polynomial.eval_C, sub_self]
  rcases hdvd with ⟨q, hq⟩
  refine ⟨-(Polynomial.C c⁻¹ * q), Polynomial.C c⁻¹, ?_⟩
  have hf : f = (Polynomial.X - Polynomial.C x) * q + Polynomial.C c := eq_add_of_sub_eq hq
  calc -(Polynomial.C c⁻¹ * q) * (Polynomial.X - Polynomial.C x) + Polynomial.C c⁻¹ * f
      = Polynomial.C c⁻¹ * Polynomial.C c := by rw [hf]; ring
    _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]

private theorem exists_rootless_split_of_roots_subset {F : Type*} [Field F] {h z : F[X]}
    (hz0 : z ≠ 0) (hroots : ∀ x : F, z.eval x = 0 → x = 0 ∨ h.eval x = 0) :
    ∃ (s r : F[X]) (u : ℕ), z = s * r * Polynomial.X ^ u ∧
      (∀ x : F, s.eval x ≠ 0) ∧ (∀ p : F[X], Irreducible p → p ∣ r → p ∣ h) := by
  classical
  generalize hn : z.natDegree = n
  induction n using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    by_cases hnoroot : ∀ x : F, z.eval x ≠ 0
    · refine ⟨z, 1, 0, by simp, hnoroot, fun p hp hp1 ↦
        absurd (isUnit_of_dvd_one hp1) hp.not_isUnit⟩
    · push Not at hnoroot
      rcases hnoroot with ⟨x, hx⟩
      rcases Polynomial.dvd_iff_isRoot.mpr hx with ⟨z', hz'⟩
      have hz'0 : z' ≠ 0 := by rintro rfl; exact hz0 (by simp [hz'])
      have hdeg_lt : z'.natDegree < n := by
        have hmul := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero x) hz'0
        rw [← hz', hn, Polynomial.natDegree_X_sub_C] at hmul; omega
      have hroots' : ∀ y : F, z'.eval y = 0 → y = 0 ∨ h.eval y = 0 := fun y hy ↦
        hroots y (by rw [hz', Polynomial.eval_mul, hy, mul_zero])
      obtain ⟨s', r', u', hz'fac, hs', hr'⟩ := ih z'.natDegree hdeg_lt hz'0 hroots' rfl
      rcases hroots x hx with rfl | hhx
      · refine ⟨s', r', u' + 1, by rw [hz', hz'fac, map_zero, sub_zero, pow_succ]; ring, hs', hr'⟩
      · refine ⟨s', (Polynomial.X - Polynomial.C x) * r', u', by rw [hz', hz'fac]; ring, hs', ?_⟩
        intro p hp hpr
        rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp).dvd_or_dvd hpr with
          hpx | hpr'
        · exact hpx.trans (Polynomial.dvd_iff_isRoot.mpr hhx)
        · exact hr' p hp hpr'

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- A polynomial $h \in F[X]$ over a finite field $F$ has $v$ distinct nonzero simple roots in $F$
if $h \neq 0$, $\deg(h) = v$, $h$ has $v$ distinct nonzero roots in $F$, and $h(0) \neq 0$. -/
def HasDistinctNonzeroSimpleRoots (h : F[X]) (v : ℕ) : Prop :=
  h ≠ 0 ∧ h.natDegree = v ∧
    ((Finset.univ.erase (0 : F)).filter (fun x ↦ h.eval x = 0)).card = v ∧ h.coeff 0 ≠ 0

/-- Definitional unfolding of `HasDistinctNonzeroSimpleRoots`. -/
theorem hasDistinctNonzeroSimpleRoots_def (h : F[X]) (v : ℕ) :
    HasDistinctNonzeroSimpleRoots h v =
      (h ≠ 0 ∧ h.natDegree = v ∧
        ((Finset.univ.erase (0 : F)).filter (fun x ↦ h.eval x = 0)).card = v ∧
        h.coeff 0 ≠ 0) := rfl

/-- When $h \neq 0$ has degree $v$ and $v$ distinct nonzero roots in $F$, its constant term
$h_0 = h(0)$ is automatically nonzero. -/
theorem hasDistinctNonzeroSimpleRoots_iff (h : F[X]) (v : ℕ) :
    HasDistinctNonzeroSimpleRoots h v ↔
      h ≠ 0 ∧ h.natDegree = v ∧
        ((Finset.univ.erase (0 : F)).filter (fun x ↦ h.eval x = 0)).card = v := by
  refine ⟨fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨hh0, hdeg, hcard⟩ ↦ ⟨hh0, hdeg, hcard, ?_⟩⟩
  rw [Polynomial.coeff_zero_eq_eval_zero]; intro h0
  set S := (Finset.univ.erase (0 : F)).filter (fun x ↦ h.eval x = 0)
  have h0S : (0 : F) ∉ S := by simp [S]
  have hsub : insert (0 : F) S ⊆ h.roots.toFinset := by
    intro x hx; rw [Multiset.mem_toFinset, Polynomial.mem_roots hh0, Polynomial.IsRoot]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h0
    · exact (Finset.mem_filter.mp hx).2
  have hle : (insert (0 : F) S).card ≤ h.natDegree :=
    (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' h))
  rw [Finset.card_insert_of_notMem h0S, hcard, hdeg] at hle; omega

private theorem X_pow_card_sub_one_sub_one_eq_prod :
    (Polynomial.X ^ (Fintype.card F - 1) - 1 : F[X]) =
      ∏ x ∈ Finset.univ.erase (0 : F), (Polynomial.X - Polynomial.C x) := by
  set b : F[X] := Polynomial.X ^ (Fintype.card F - 1) - 1
  set P : F[X] := ∏ x ∈ Finset.univ.erase (0 : F), (Polynomial.X - Polynomial.C x)
  have hcard : 1 < Fintype.card F := Fintype.one_lt_card
  have hdvd : P ∣ b := by
    refine Finset.prod_dvd_of_coprime
      (fun x _ y _ hxy ↦ Polynomial.pairwise_coprime_X_sub_C Function.injective_id hxy) ?_
    intro x hx
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one,
      FiniteField.pow_card_sub_one_eq_one x (Finset.ne_of_mem_erase hx), sub_self]
  have hb_monic : b.Monic := Polynomial.monic_X_pow_sub_C 1 (by omega)
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun x _ ↦ Polynomial.monic_X_sub_C x)
  have hb_deg : b.natDegree = Fintype.card F - 1 := by
    simpa [b] using Polynomial.natDegree_X_pow_sub_C (n := Fintype.card F - 1) (1 : F)
  have hP_deg : P.natDegree = Fintype.card F - 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun x _ ↦ Polynomial.monic_X_sub_C x)]
    simp [Finset.card_univ]
  rcases hdvd with ⟨c, hc⟩
  have hc0 : c ≠ 0 := by rintro rfl; exact hb_monic.ne_zero (by simp [hc])
  have hc_deg : c.natDegree = 0 := by
    have hdeg := Polynomial.natDegree_mul hP_monic.ne_zero hc0
    rw [← hc, hb_deg, hP_deg] at hdeg; omega
  have hc_monic : c.Monic := by
    have hlc : (P * c).leadingCoeff = 1 := hc ▸ hb_monic.leadingCoeff
    rw [Polynomial.leadingCoeff_mul, hP_monic.leadingCoeff, one_mul] at hlc; exact hlc
  rw [hc, Polynomial.eq_one_of_monic_natDegree_zero hc_monic hc_deg, mul_one]

/-- If `HasDistinctNonzeroSimpleRoots h v` holds, then `normalize h` is the product of `(X - C x)`
over the nonzero roots of `h` in `F`. -/
theorem normalize_eq_prod_of_hasDistinctNonzeroSimpleRoots {h : F[X]} {v : ℕ}
    (hh : HasDistinctNonzeroSimpleRoots h v) :
    normalize h =
      ∏ x ∈ (Finset.univ.erase (0 : F)).filter (fun x ↦ h.eval x = 0),
        (Polynomial.X - Polynomial.C x) := by
  rcases hh with ⟨hh0, hdeg, hcard, _⟩
  set S := (Finset.univ.erase (0 : F)).filter (fun x ↦ h.eval x = 0)
  set P : F[X] := ∏ x ∈ S, (Polynomial.X - Polynomial.C x)
  have hdvd : P ∣ h := by
    refine Finset.prod_dvd_of_coprime
      (fun x _ y _ hxy ↦ Polynomial.pairwise_coprime_X_sub_C Function.injective_id hxy) ?_
    intro x hx; exact Polynomial.dvd_iff_isRoot.mpr (Finset.mem_filter.mp hx).2
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun x _ ↦ Polynomial.monic_X_sub_C x)
  have hP_deg : P.natDegree = v := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun x _ ↦ Polynomial.monic_X_sub_C x)]; simp [hcard]
  rcases hdvd with ⟨c, hc⟩
  have hc0 : c ≠ 0 := by rintro rfl; exact hh0 (by simp [hc])
  have hc_deg : c.natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul hP_monic.ne_zero hc0
    rw [← hc, hdeg, hP_deg] at hmul; omega
  have hassoc : Associated h P :=
    ⟨(isUnit_of_natDegree_eq_zero hc0 hc_deg).unit⁻¹, by simp [hc, mul_assoc]⟩
  rw [normalize_eq_normalize hassoc.dvd hassoc.symm.dvd,
    Polynomial.Monic.normalize_eq_self hP_monic]

/-- If `HasDistinctNonzeroSimpleRoots h v` holds, then $h$ divides $X^{|F| - 1} - 1$ and
$\gcd(X^{|F| - 1} - 1, h)$ is associated to $h$. -/
theorem associated_gcd_X_pow_sub_one_of_hasDistinctNonzeroSimpleRoots {h : F[X]} {v : ℕ}
    (hh : HasDistinctNonzeroSimpleRoots h v) :
    Associated (EuclideanDomain.gcd (Polynomial.X ^ (Fintype.card F - 1) - 1) h) h := by
  have hdvd : h ∣ (Polynomial.X ^ (Fintype.card F - 1) - 1 : F[X]) := by
    refine (normalize_associated h).dvd_iff_dvd_left.mp ?_
    rw [normalize_eq_prod_of_hasDistinctNonzeroSimpleRoots hh, X_pow_card_sub_one_sub_one_eq_prod]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  exact associated_of_dvd_dvd
    (EuclideanDomain.gcd_dvd_right _ h) (EuclideanDomain.dvd_gcd hdvd dvd_rfl)

/-- The literal three-case factorization hypothesis on $a = h \cdot s \cdot r \cdot X^u$ over a
finite field $F$: $h$ has $v$ distinct nonzero simple roots in $F$, $a \neq 0$ has degree $m$ with
$v \le m \le |F| - 1$, and one of the following holds:
- Case (i): $\deg(s) = 0$, $\deg(r) = 0$, and $u \le m - v$;
- Case (ii): $\deg(s) = 0$, $u \le m - v - \deg(r)$, and every irreducible factor of $r$ divides
  $h$;
- Case (iii): $u \le m - v - \deg(r) - \deg(s)$, every irreducible factor of $r$ divides $h$, and
  $s$ is irreducible with $\deg(s) \ge 2$. -/
def SatisfiesMainFactorizationCases (h a : F[X]) (v m : ℕ) : Prop :=
  HasDistinctNonzeroSimpleRoots h v ∧ a ≠ 0 ∧ a.natDegree = m ∧ v ≤ m ∧ m ≤ Fintype.card F - 1 ∧
    ∃ (s r : F[X]) (u : ℕ), a = h * s * r * Polynomial.X ^ u ∧
      ((s.natDegree = 0 ∧ r.natDegree = 0 ∧ u ≤ m - v) ∨
        (s.natDegree = 0 ∧ u ≤ m - v - r.natDegree ∧
          ∀ p : F[X], Irreducible p → p ∣ r → p ∣ h) ∨
        (u ≤ m - v - r.natDegree - s.natDegree ∧
          (∀ p : F[X], Irreducible p → p ∣ r → p ∣ h) ∧ Irreducible s ∧ 2 ≤ s.natDegree))

/-- Definitional unfolding of `SatisfiesMainFactorizationCases`. -/
theorem satisfiesMainFactorizationCases_def (h a : F[X]) (v m : ℕ) :
    SatisfiesMainFactorizationCases h a v m =
      (HasDistinctNonzeroSimpleRoots h v ∧ a ≠ 0 ∧ a.natDegree = m ∧ v ≤ m ∧
        m ≤ Fintype.card F - 1 ∧ ∃ (s r : F[X]) (u : ℕ), a = h * s * r * Polynomial.X ^ u ∧
          ((s.natDegree = 0 ∧ r.natDegree = 0 ∧ u ≤ m - v) ∨
            (s.natDegree = 0 ∧ u ≤ m - v - r.natDegree ∧
              ∀ p : F[X], Irreducible p → p ∣ r → p ∣ h) ∨
            (u ≤ m - v - r.natDegree - s.natDegree ∧
              (∀ p : F[X], Irreducible p → p ∣ r → p ∣ h) ∧
              Irreducible s ∧ 2 ≤ s.natDegree))) := rfl

/-- The general factorization hypothesis on $a = h \cdot s \cdot r \cdot X^u$ over a finite field
$F$: $h$ has $v$ distinct nonzero simple roots in $F$, $a \neq 0$ has degree $m$ with
$v \le m \le |F| - 1$, $u \le m - v - \deg(r) - \deg(s)$, $s$ has no roots in $F$
($\forall x \in F,\; s(x) \neq 0$), and every irreducible factor of $r$ divides $h$. -/
def SatisfiesMainFactorization (h a : F[X]) (v m : ℕ) : Prop :=
  HasDistinctNonzeroSimpleRoots h v ∧ a ≠ 0 ∧ a.natDegree = m ∧ v ≤ m ∧ m ≤ Fintype.card F - 1 ∧
    ∃ (s r : F[X]) (u : ℕ), a = h * s * r * Polynomial.X ^ u ∧
      u ≤ m - v - r.natDegree - s.natDegree ∧ (∀ x : F, s.eval x ≠ 0) ∧
      (∀ p : F[X], Irreducible p → p ∣ r → p ∣ h)

/-- Definitional unfolding of `SatisfiesMainFactorization`. -/
theorem satisfiesMainFactorization_def (h a : F[X]) (v m : ℕ) :
    SatisfiesMainFactorization h a v m =
      (HasDistinctNonzeroSimpleRoots h v ∧ a ≠ 0 ∧ a.natDegree = m ∧ v ≤ m ∧
        m ≤ Fintype.card F - 1 ∧ ∃ (s r : F[X]) (u : ℕ), a = h * s * r * Polynomial.X ^ u ∧
          u ≤ m - v - r.natDegree - s.natDegree ∧ (∀ x : F, s.eval x ≠ 0) ∧
          (∀ p : F[X], Irreducible p → p ∣ r → p ∣ h)) := rfl

/-- Each of the three literal cases in `SatisfiesMainFactorizationCases` implies the general
rootless-$s$ factorization `SatisfiesMainFactorization`. -/
theorem SatisfiesMainFactorizationCases.toSatisfiesMainFactorization {h a : F[X]} {v m : ℕ}
    (hc : SatisfiesMainFactorizationCases h a v m) :
    SatisfiesMainFactorization h a v m := by
  rcases hc with ⟨hh, ha0, ha, hvm, hm, s, r, u, hfac, hcases⟩
  have hs0 : s ≠ 0 := by rintro rfl; exact ha0 (by simp [hfac])
  have hr0 : r ≠ 0 := by rintro rfl; exact ha0 (by simp [hfac])
  refine ⟨hh, ha0, ha, hvm, hm, s, r, u, hfac, ?_⟩
  rcases hcases with ⟨hs_deg, hr_deg, hu⟩ | ⟨hs_deg, hu, hr_div⟩ | ⟨hu, hr_div, hs_irr, hs_deg⟩
  · refine ⟨by omega, ?_, fun p hp hpr ↦
      absurd (isUnit_of_dvd_unit hpr (isUnit_of_natDegree_eq_zero hr0 hr_deg)) hp.not_isUnit⟩
    intro x h0; rw [Polynomial.eq_C_of_natDegree_eq_zero hs_deg, Polynomial.eval_C] at h0
    exact hs0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hs_deg, h0, map_zero])
  · refine ⟨by omega, ?_, hr_div⟩
    intro x h0; rw [Polynomial.eq_C_of_natDegree_eq_zero hs_deg, Polynomial.eval_C] at h0
    exact hs0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hs_deg, h0, map_zero])
  · refine ⟨hu, ?_, hr_div⟩
    intro x hx
    have hassoc : Associated (Polynomial.X - Polynomial.C x) s :=
      (Polynomial.irreducible_X_sub_C x).associated_of_dvd hs_irr
        (Polynomial.dvd_iff_isRoot.mpr hx)
    have hdeg1 : s.natDegree = 1 :=
      (natDegree_eq_of_associated hassoc.symm).trans (Polynomial.natDegree_X_sub_C x)
    omega

/-- Every nonzero polynomial $a \in F[X]$ of degree $m$ with $v \le m \le |F| - 1$ and $v$
distinct nonzero roots in $F$ satisfies `SatisfiesMainFactorization h a v m` with
$h(X) = \prod_{x \in F^{\times},\, a(x) = 0} (X - x)$. -/
theorem satisfiesMainFactorization_of_card_nonzeroRoots_eq {a : F[X]} {v m : ℕ}
    (ha0 : a ≠ 0) (ha : a.natDegree = m) (hvm : v ≤ m) (hm : m ≤ Fintype.card F - 1)
    (hcard : ((Finset.univ.erase (0 : F)).filter (fun x ↦ a.eval x = 0)).card = v) :
    SatisfiesMainFactorization
      (∏ x ∈ (Finset.univ.erase (0 : F)).filter (fun x ↦ a.eval x = 0),
        (Polynomial.X - Polynomial.C x))
      a v m := by
  set S := (Finset.univ.erase (0 : F)).filter (fun x ↦ a.eval x = 0)
  set h : F[X] := ∏ x ∈ S, (Polynomial.X - Polynomial.C x)
  have hh_monic : h.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun x _ ↦ Polynomial.monic_X_sub_C x)
  have hh_deg : h.natDegree = v := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun x _ ↦ Polynomial.monic_X_sub_C x)]; simp [hcard]
  have hS_eq : (Finset.univ.erase (0 : F)).filter (fun x ↦ h.eval x = 0) = S := by
    ext x
    simp only [S, h, Finset.mem_filter, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff, sub_eq_zero]
    exact ⟨fun ⟨hx0, _, ⟨_, hay⟩, rfl⟩ ↦ ⟨hx0, hay⟩, fun ⟨hx0, hax⟩ ↦ ⟨hx0, x, ⟨hx0, hax⟩, rfl⟩⟩
  have hh_roots : HasDistinctNonzeroSimpleRoots h v :=
    (hasDistinctNonzeroSimpleRoots_iff h v).mpr ⟨hh_monic.ne_zero, hh_deg, by rw [hS_eq, hcard]⟩
  have hdvd : h ∣ a := by
    refine Finset.prod_dvd_of_coprime
      (fun x _ y _ hxy ↦ Polynomial.pairwise_coprime_X_sub_C Function.injective_id hxy) ?_
    intro x hx; exact Polynomial.dvd_iff_isRoot.mpr (Finset.mem_filter.mp hx).2
  rcases hdvd with ⟨z, hz⟩
  have hz0 : z ≠ 0 := by rintro rfl; exact ha0 (by simp [hz])
  have hroots : ∀ x : F, z.eval x = 0 → x = 0 ∨ h.eval x = 0 := by
    intro x hzx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · right
      have hax : a.eval x = 0 := by rw [hz, Polynomial.eval_mul, hzx, mul_zero]
      have hxS : x ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩, hax⟩
      rw [← hS_eq] at hxS; exact (Finset.mem_filter.mp hxS).2
  obtain ⟨s, r, u, hzfac, hs_noroot, hr_div⟩ := exists_rootless_split_of_roots_subset hz0 hroots
  have hfac : a = h * s * r * Polynomial.X ^ u := by rw [hz, hzfac]; ring
  have hs0 : s ≠ 0 := by rintro rfl; exact ha0 (by simp [hfac])
  have hr0 : r ≠ 0 := by rintro rfl; exact ha0 (by simp [hfac])
  have hpow0 : (Polynomial.X ^ u : F[X]) ≠ 0 := pow_ne_zero u Polynomial.X_ne_zero
  have hdeg_sum : m = v + s.natDegree + r.natDegree + u := by
    have h1 := Polynomial.natDegree_mul
      (mul_ne_zero (mul_ne_zero hh_monic.ne_zero hs0) hr0) hpow0
    have h2 := Polynomial.natDegree_mul (mul_ne_zero hh_monic.ne_zero hs0) hr0
    have h3 := Polynomial.natDegree_mul hh_monic.ne_zero hs0
    rw [← hfac, ha, h2, h3, hh_deg, Polynomial.natDegree_X_pow] at h1; exact h1
  exact ⟨hh_roots, ha0, ha, hvm, hm, s, r, u, hfac, by omega, hs_noroot, hr_div⟩

/-- Under `SatisfiesMainFactorization h a v m`, $\gcd(X^{|F| - 1} - 1, a)$ is associated to $h$,
a polynomial of degree $v$ appears in `euclideanRemainderSeq (X ^ (Fintype.card F - 1) - 1) a`,
and $\mathrm{sres}_v(X^{|F| - 1} - 1, a) \neq 0$. -/
theorem gcd_X_pow_sub_one_and_sres_ne_zero {h a : F[X]} {v m : ℕ}
    (hfac : SatisfiesMainFactorization h a v m) :
    Associated (EuclideanDomain.gcd (Polynomial.X ^ (Fintype.card F - 1) - 1) a) h ∧
      (∃ p ∈ euclideanRemainderSeq (Polynomial.X ^ (Fintype.card F - 1) - 1) a,
        p.natDegree = v) ∧
      sres (Polynomial.X ^ (Fintype.card F - 1) - 1) a (Fintype.card F - 1) m v ≠ 0 := by
  rcases hfac with ⟨hh, ha0, ha, hvm, hm, s, r, u, ha_eq, _, hs_noroot, hr_div⟩
  set d := Fintype.card F - 1; set b : F[X] := Polynomial.X ^ d - 1
  set S := (Finset.univ.erase (0 : F)).filter (fun x ↦ h.eval x = 0)
  set Sc := (Finset.univ.erase (0 : F)).filter (fun x ↦ ¬ h.eval x = 0)
  have hb_split : b = normalize h * ∏ x ∈ Sc, (Polynomial.X - Polynomial.C x) := by
    rw [normalize_eq_prod_of_hasDistinctNonzeroSimpleRoots hh]; dsimp only [b, d, S, Sc]
    rw [X_pow_card_sub_one_sub_one_eq_prod,
      ← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase (0 : F))
        (fun x : F ↦ h.eval x = 0) (fun x : F ↦ Polynomial.X - Polynomial.C x)]
  have hcop_Sc : IsCoprime (∏ x ∈ Sc, (Polynomial.X - Polynomial.C x)) a := by
    refine IsCoprime.prod_left fun x hx ↦ ?_
    have hx_ne : x ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_filter.mp hx).1
    have hhx : h.eval x ≠ 0 := (Finset.mem_filter.mp hx).2
    have hrx : r.eval x ≠ 0 := fun hr0 ↦ hhx (Polynomial.dvd_iff_isRoot.mp
      (hr_div _ (Polynomial.irreducible_X_sub_C x) (Polynomial.dvd_iff_isRoot.mpr hr0)))
    have hax : a.eval x ≠ 0 := by
      rw [ha_eq]; simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hhx (hs_noroot x)) hrx) (pow_ne_zero u hx_ne)
    exact isCoprime_X_sub_C_of_eval_ne_zero hax
  have hh_dvd_b : h ∣ b := by
    refine (normalize_associated h).dvd_iff_dvd_left.mp ?_; rw [hb_split]; exact dvd_mul_right _ _
  have hh_dvd_a : h ∣ a := ⟨s * r * Polynomial.X ^ u, by rw [ha_eq]; ring⟩
  have hh_dvd_gcd : h ∣ EuclideanDomain.gcd b a := EuclideanDomain.dvd_gcd hh_dvd_b hh_dvd_a
  have hgcd_dvd_h : EuclideanDomain.gcd b a ∣ h := by
    refine (normalize_associated h).dvd_iff_dvd_right.mp ?_
    have hgcd_dvd_b : EuclideanDomain.gcd b a ∣
        (∏ x ∈ Sc, (Polynomial.X - Polynomial.C x)) * normalize h := by
      rw [mul_comm, ← hb_split]; exact EuclideanDomain.gcd_dvd_left b a
    have hcop_gcd : IsCoprime (EuclideanDomain.gcd b a)
        (∏ x ∈ Sc, (Polynomial.X - Polynomial.C x)) := by
      rcases hcop_Sc with ⟨u₁, v₁, huv⟩; rcases EuclideanDomain.gcd_dvd_right b a with ⟨q, hq⟩
      exact ⟨v₁ * q, u₁, by linear_combination huv - v₁ * hq⟩
    exact hcop_gcd.dvd_of_dvd_mul_left hgcd_dvd_b
  have hassoc_gcd : Associated (EuclideanDomain.gcd b a) h :=
    associated_of_dvd_dvd hgcd_dvd_h hh_dvd_gcd
  have hassoc_last : Associated
      ((euclideanRemainderSeq b a).getLast (euclideanRemainderSeq_ne_nil ha0)) h :=
    (getLast_euclideanRemainderSeq_associated_gcd ha0).trans hassoc_gcd
  have hex : ∃ p ∈ euclideanRemainderSeq b a, p.natDegree = v :=
    ⟨(euclideanRemainderSeq b a).getLast (euclideanRemainderSeq_ne_nil ha0),
      List.getLast_mem _, (natDegree_eq_of_associated hassoc_last).trans hh.2.1⟩
  have hb_deg : b.natDegree = d := by
    simpa [b] using Polynomial.natDegree_X_pow_sub_C (n := d) (1 : F)
  have hsres : sres b a d m v ≠ 0 :=
    (exists_mem_euclideanRemainderSeq_natDegree_eq_iff_sres_ne_zero hb_deg ha0 ha hm hvm).mp hex
  exact ⟨hassoc_gcd, hex, hsres⟩

/-- Under the literal three-case hypothesis `SatisfiesMainFactorizationCases h a v m`,
$\gcd(X^{|F| - 1} - 1, a)$ is associated to $h$, a polynomial of degree $v$ appears in
`euclideanRemainderSeq (X ^ (Fintype.card F - 1) - 1) a`, and
$\mathrm{sres}_v(X^{|F| - 1} - 1, a) \neq 0$. -/
theorem gcd_X_pow_sub_one_and_sres_ne_zero_of_cases {h a : F[X]} {v m : ℕ}
    (hc : SatisfiesMainFactorizationCases h a v m) :
    Associated (EuclideanDomain.gcd (Polynomial.X ^ (Fintype.card F - 1) - 1) a) h ∧
      (∃ p ∈ euclideanRemainderSeq (Polynomial.X ^ (Fintype.card F - 1) - 1) a,
        p.natDegree = v) ∧
      sres (Polynomial.X ^ (Fintype.card F - 1) - 1) a (Fintype.card F - 1) m v ≠ 0 :=
  gcd_X_pow_sub_one_and_sres_ne_zero hc.toSatisfiesMainFactorization

end MainSubresultantTheorem

/-! ### Part 4: Bottom-Right Toeplitz Submatrix of $\mathbf{S}_v(X^d - 1, a)$ -/

section SubresultantToeplitz

/-- The $(d - v) \times (d - v)$ bottom-right Toeplitz submatrix of $\mathbf{S}_v(X^d - 1, a)$,
whose $(i, j)$-entry is $a_{v + j - i}$ when $i \le v + j$ and $0$ otherwise, with $a_v$ on the
main diagonal. -/
def subresultantToeplitzSubmatrix {R : Type*} [Semiring R] (a : R[X]) (d v : ℕ) :
    Matrix (Fin (d - v)) (Fin (d - v)) R :=
  Matrix.of fun (i j : Fin (d - v)) ↦
    if (i : ℕ) ≤ v + (j : ℕ) then a.coeff (v + (j : ℕ) - (i : ℕ)) else 0

/-- Definitional unfolding of `subresultantToeplitzSubmatrix`. -/
theorem subresultantToeplitzSubmatrix_def {R : Type*} [Semiring R] (a : R[X]) (d v : ℕ) :
    subresultantToeplitzSubmatrix a d v =
      Matrix.of fun (i j : Fin (d - v)) ↦
        if (i : ℕ) ≤ v + (j : ℕ) then a.coeff (v + (j : ℕ) - (i : ℕ)) else 0 := rfl

@[simp, grind =]
theorem subresultantToeplitzSubmatrix_apply {R : Type*} [Semiring R] (a : R[X]) (d v : ℕ)
    (i j : Fin (d - v)) :
    subresultantToeplitzSubmatrix a d v i j =
      if (i : ℕ) ≤ v + (j : ℕ) then a.coeff (v + (j : ℕ) - (i : ℕ)) else 0 := rfl

private theorem coeff_X_pow_sub_one_of_pos {R : Type*} [Ring R] (d : ℕ) {k : ℕ} (hk : 0 < k) :
    (Polynomial.X ^ d - 1 : R[X]).coeff k = if k = d then 1 else 0 := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, hk0]

/-- Over any commutative ring $R$, when $\deg(a) \le m$, $v \le m \le d$, and $m \le 2v$ (so the
constant term $-1$ of $X^d - 1$ never enters the first $m - v$ columns of
$\mathbf{S}_v(X^d - 1, a)$), the $v$-th subresultant $\mathrm{sres}_v(X^d - 1, a)$ equals the
determinant of the $(d - v) \times (d - v)$ bottom-right Toeplitz submatrix
`subresultantToeplitzSubmatrix a d v`. -/
theorem sres_X_pow_sub_one_eq_det_subresultantToeplitzSubmatrix {R : Type*} [CommRing R]
    (a : R[X]) {d m v : ℕ} (ha : a.natDegree ≤ m) (hvm : v ≤ m) (hmd : m ≤ d)
    (hm2v : m ≤ 2 * v) :
    sres (Polynomial.X ^ d - 1) a d m v = (subresultantToeplitzSubmatrix a d v).det := by
  let e : Fin (m - v) ⊕ Fin (d - v) ≃ Fin (d + m - 2 * v) :=
    finSumFinEquiv.trans (finCongr (by omega : (m - v) + (d - v) = d + m - 2 * v))
  let M := subresultantMat (Polynomial.X ^ d - 1) a d m v
  let B : Matrix (Fin (m - v)) (Fin (d - v)) R :=
    Matrix.of fun (i : Fin (m - v)) (j : Fin (d - v)) ↦ M (e (Sum.inl i)) (e (Sum.inr j))
  have hblocks : M.submatrix e e =
      Matrix.fromBlocks (1 : Matrix (Fin (m - v)) (Fin (m - v)) R) B 0
        (subresultantToeplitzSubmatrix a d v) := by
    ext r c; rcases r with i | i <;> rcases c with j | j
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, M, subresultantMat_apply,
        Polynomial.descSubresultantMatrix_apply, e, Equiv.trans_apply, finCongr_apply,
        Fin.val_cast, finSumFinEquiv_apply_left, Fin.val_castAdd]
      have hj : (j : ℕ) < m - v := j.isLt; have hi : (i : ℕ) < m - v := i.isLt
      rw [ite_eq_left hj]
      by_cases hij : (i : ℕ) = (j : ℕ)
      · rw [ite_eq_left (by omega : (j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) ≤ (j : ℕ) + d),
          coeff_X_pow_sub_one_of_pos d (by omega), ite_eq_left (by omega),
          Fin.ext hij, Matrix.one_apply_eq]
      · have hij_fin : i ≠ j := fun h ↦ hij (congrArg Fin.val h)
        by_cases hcond : (j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) ≤ (j : ℕ) + d
        · rw [ite_eq_left hcond, coeff_X_pow_sub_one_of_pos d (by omega),
            ite_eq_right (by omega), Matrix.one_apply_ne hij_fin]
        · rw [ite_eq_right hcond, Matrix.one_apply_ne hij_fin]
    · rfl
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, M,
        subresultantMat_apply, Polynomial.descSubresultantMatrix_apply, e, Equiv.trans_apply,
        finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Fin.val_castAdd, Fin.val_natAdd]
      have hj : (j : ℕ) < m - v := j.isLt; have hi : (i : ℕ) < d - v := i.isLt
      rw [ite_eq_left hj]
      by_cases hcond : (j : ℕ) ≤ (m - v) + (i : ℕ) ∧ (m - v) + (i : ℕ) ≤ (j : ℕ) + d
      · rw [ite_eq_left hcond, coeff_X_pow_sub_one_of_pos d (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right hcond]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
        subresultantToeplitzSubmatrix_apply, M, subresultantMat_apply,
        Polynomial.descSubresultantMatrix_apply, e, Equiv.trans_apply, finCongr_apply,
        Fin.val_cast, finSumFinEquiv_apply_right, Fin.val_natAdd]
      have hj : (j : ℕ) < d - v := j.isLt; have hi : (i : ℕ) < d - v := i.isLt
      rw [ite_eq_right (by omega : ¬ (m - v) + (j : ℕ) < m - v),
        (by omega : (m - v) + (j : ℕ) - (m - v) = (j : ℕ))]
      by_cases hle : (i : ℕ) ≤ v + (j : ℕ)
      · rw [ite_eq_left hle]
        by_cases hjle : (j : ℕ) ≤ (m - v) + (i : ℕ)
        · rw [ite_eq_left (by omega : (j : ℕ) < d - v ∧ (j : ℕ) ≤ (m - v) + (i : ℕ) ∧
            (m - v) + (i : ℕ) ≤ (j : ℕ) + m)]; congr 1; omega
        · rw [ite_eq_right (by omega : ¬ ((j : ℕ) < d - v ∧ (j : ℕ) ≤ (m - v) + (i : ℕ) ∧
            (m - v) + (i : ℕ) ≤ (j : ℕ) + m))]
          exact (Polynomial.coeff_eq_zero_of_natDegree_lt (ha.trans_lt (by omega))).symm
      · rw [ite_eq_right (by omega : ¬ ((j : ℕ) < d - v ∧ (j : ℕ) ≤ (m - v) + (i : ℕ) ∧
          (m - v) + (i : ℕ) ≤ (j : ℕ) + m)), ite_eq_right hle]
  rw [sres_def, ← Matrix.det_submatrix_equiv_self e M, hblocks, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, one_mul]

/-- Under `SatisfiesMainFactorization h a v m` and $m \le 2v$, the $(|F| - 1 - v) \times
(|F| - 1 - v)$ bottom-right Toeplitz submatrix of $\mathbf{S}_v(X^{|F| - 1} - 1, a)$ is
nonsingular (`det ≠ 0`). -/
theorem det_subresultantToeplitzSubmatrix_ne_zero {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {h a : F[X]} {v m : ℕ} (hfac : SatisfiesMainFactorization h a v m)
    (hm2v : m ≤ 2 * v) :
    (subresultantToeplitzSubmatrix a (Fintype.card F - 1) v).det ≠ 0 := by
  rw [← sres_X_pow_sub_one_eq_det_subresultantToeplitzSubmatrix a hfac.2.2.1.le
    hfac.2.2.2.1 hfac.2.2.2.2.1 hm2v]
  exact (gcd_X_pow_sub_one_and_sres_ne_zero hfac).2.2

/-- Under the literal three-case hypothesis `SatisfiesMainFactorizationCases h a v m` and
$m \le 2v$, the $(|F| - 1 - v) \times (|F| - 1 - v)$ bottom-right Toeplitz submatrix of
$\mathbf{S}_v(X^{|F| - 1} - 1, a)$ is nonsingular (`det ≠ 0`). -/
theorem det_subresultantToeplitzSubmatrix_ne_zero_of_cases {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {h a : F[X]} {v m : ℕ} (hc : SatisfiesMainFactorizationCases h a v m)
    (hm2v : m ≤ 2 * v) :
    (subresultantToeplitzSubmatrix a (Fintype.card F - 1) v).det ≠ 0 :=
  det_subresultantToeplitzSubmatrix_ne_zero hc.toSatisfiesMainFactorization hm2v

end SubresultantToeplitz

end Papers.arxiv_2307_00891
