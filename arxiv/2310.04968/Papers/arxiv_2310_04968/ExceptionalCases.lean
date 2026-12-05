module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki,
   "Multivariate Meixner polynomials as Birth and Death polynomials",
   arXiv:2310.04968 (v1), https://arxiv.org/abs/2310.04968v1. Copyright (c) 2023
   Ryu Sasaki, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 of CC BY 4.0). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2310_04968.MvMeixnerPoly

/-!
# Degree-1 Eigenpolynomial Converse, `n = 2` Coincident Case, and Distinctness Necessity

Lean 4 formalization of the degree-1 eigenpolynomial converse (`\eqref{deg1form}`, `\eqref{1eig}`,
`\eqref{lambdaeq}`), the exceptional $n = 2$ coincident-parameter orthogonal eigenbasis, and
necessity of distinct parameters $\{c_j\}$ for the hypergeometric
polynomial representation from Sections 5.3 and 5.6 of Ryu Sasaki,
*Multivariate Meixner polynomials as Birth and Death polynomials* (`arXiv:2310.04968v1`,
`main.tex`).

## Main declarations

* `Papers.arxiv_2310_04968.mvMeixnerDiffOpPoly_one_add_linear_eq_iff`,
  `Papers.arxiv_2310_04968.mvMeixnerDiffOpPoly_one_add_linear_eq_mulVec_iff`,
  `Papers.arxiv_2310_04968.mvMeixnerDiffOpPoly_one_add_linear_coeff_eq`,
  `Papers.arxiv_2310_04968.eval_meixnerCharPoly_eq_zero_of_one_add_linear_eq`,
  `Papers.arxiv_2310_04968.no_unit_const_deg1_eigenpoly_at_inv`: converse characterization of
  unit-constant degree-1 eigenpolynomials (`\eqref{1eig}`, `\eqref{lambdaeq}`) and impossibility
  at eigenvalues $c_j^{-1}$.
* `Papers.arxiv_2310_04968.coincidentTwoPoly0`,
  `Papers.arxiv_2310_04968.coincidentTwoPoly1`,
  `Papers.arxiv_2310_04968.mvMeixnerDiffOpPoly_coincidentTwoPoly0`,
  `Papers.arxiv_2310_04968.mvMeixnerDiffOpPoly_coincidentTwoPoly1`: explicit $n = 2$
  coincident-parameter eigenpolynomials, together with exact $L^2(W)$
  orthogonality and norm identities.
* `Papers.arxiv_2310_04968.not_exists_isIlievParam_and_deg1_eigenpoly_of_not_injective`,
  `Papers.arxiv_2310_04968.exists_isIlievParam_and_deg1_eigenpoly_iff_injective`,
  `Papers.arxiv_2310_04968.X_sub_X_notMem_span_unit_const_deg1_eigenpoly`: Theorem
  `\label{theo:distinct}` proving necessity and exact equivalence of `Function.Injective c`, and
  non-membership of $X_j - X_k$ in the span of unit-constant degree-1 eigenpolynomials.

## Source correspondence

* Section 5.3 (`main.tex` lines 541–565), `\eqref{deg1form}`, `\eqref{1eig}`, `\eqref{lambdaeq}`:
  `mvMeixnerDiffOpPoly_one_add_linear_eq_iff`,
  `mvMeixnerDiffOpPoly_one_add_linear_eq_mulVec_iff`,
  `mvMeixnerDiffOpPoly_one_add_linear_coeff_eq`,
  `eval_meixnerCharPoly_eq_zero_of_one_add_linear_eq`,
  `no_unit_const_deg1_eigenpoly_at_inv`.
* Section 5.6 (`main.tex` lines 914–937), `\label{sec:n2exc}`: `coincidentTwoPoly0`,
  `coincidentTwoPoly1`, `mvMeixnerDiffOpPoly_coincidentTwoPoly0`,
  `mvMeixnerDiffOpPoly_coincidentTwoPoly1`, and $L^2(W)$ inner product and norm identities.
* Section 5.6 (`main.tex` lines 949–959), `\label{theo:distinct}`:
  `not_exists_isIlievParam_and_deg1_eigenpoly_of_not_injective`,
  `exists_isIlievParam_and_deg1_eigenpoly_iff_injective`,
  `X_sub_X_notMem_span_unit_const_deg1_eigenpoly`.

## Formalization Notes

None for the results formalized here. In `\eqref{1eig}`–`\eqref{chareq}`, the constant polynomial
$P = 1$ (`a = 0`, $\lambda = 0$) satisfies the affine-linear eigenpolynomial equation trivially
without $\lambda = 0$ being a root of $\mathcal{F}(\lambda)$, so
`eval_meixnerCharPoly_eq_zero_of_one_add_linear_eq` explicitly includes `lam ≠ 0` (equivalently
`a ≠ 0`, genuine degree 1). Likewise, `X_sub_X_notMem_span_unit_const_deg1_eigenpoly` records
`c j ≠ 0`.
-/

public section

namespace Papers.arxiv_2310_04968

open Finset Matrix MvPolynomial

/-! ### Degree-1 Eigenpolynomial Characterization -/

section DegreeOneConverse

private lemma finsupp_single_ne_single {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (Finsupp.single i 1 : Fin n →₀ ℕ) ≠ Finsupp.single j 1 := by
  intro h
  have h1 := DFunLike.congr_fun h i
  simp [hij] at h1

private lemma coeff_single_const_add_linear {n : ℕ} {K : Type*} [CommRing K]
    (a₀ : K) (a : Fin n → K) (i : Fin n) :
    (MvPolynomial.C a₀ + ∑ k : Fin n, MvPolynomial.C (a k) * MvPolynomial.X k).coeff
      (Finsupp.single i 1) = a i := by
  classical
  have hne0 : (Finsupp.single i 1 : Fin n →₀ ℕ) ≠ 0 := fun h ↦ by
    have h1 := DFunLike.congr_fun h i; simp at h1
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_of_ne_zero hne0, zero_add,
    coeff_sum]
  rw [Finset.sum_eq_single i]
  · simp [coeff_C_mul]
  · intro k _ hki
    rw [coeff_C_mul, coeff_X, ite_eq_right (finsupp_single_ne_single hki), mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma eq_constantCoeff_add_sum_coeff_single_of_totalDegree_le_one {n : ℕ}
    {K : Type*} [CommRing K] {P : MvPolynomial (Fin n) K} (hP : P.totalDegree ≤ 1) :
    P = MvPolynomial.C (MvPolynomial.constantCoeff P) +
      ∑ i : Fin n, MvPolynomial.C (P.coeff (Finsupp.single i 1)) * MvPolynomial.X i := by
  rcases subsingleton_or_nontrivial K with _ | _
  · exact Subsingleton.elim _ _
  classical
  let Q : MvPolynomial (Fin n) K :=
    MvPolynomial.C (MvPolynomial.constantCoeff P) +
      ∑ i : Fin n, MvPolynomial.C (P.coeff (Finsupp.single i 1)) * MvPolynomial.X i
  have hQ_deg : Q.totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine totalDegree_finsetSum_le fun i _ ↦ (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, totalDegree_X]
  ext s
  have hsum_eq : (s.sum fun _ e ↦ e) = ∑ k : Fin n, s k :=
    Finsupp.sum_fintype s (fun _ e ↦ e) fun _ ↦ rfl
  by_cases hs0 : ∑ k : Fin n, s k = 0
  · have hs : s = 0 := Finsupp.ext fun k ↦
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ k)).trans_eq hs0)
    subst hs; rw [← MvPolynomial.constantCoeff_eq]; simp
  · by_cases hs1 : ∑ k : Fin n, s k = 1
    · have hex : ∃ i : Fin n, s = Finsupp.single i 1 := by
        have hpos : ∃ i : Fin n, s i ≠ 0 := by
          by_contra hall; push Not at hall; exact hs0 (Finset.sum_eq_zero fun i _ ↦ hall i)
        obtain ⟨i, _⟩ := hpos
        have hsi : s i = 1 := by
          have hle : s i ≤ 1 := by
            simpa [hs1] using Finset.single_le_sum (f := fun k ↦ s k)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          omega
        refine ⟨i, Finsupp.ext fun k ↦ ?_⟩
        by_cases hki : k = i
        · subst hki; simp [hsi]
        · have hpair : s i + s k ≤ 1 := by
            simpa [hs1] using Finset.add_le_sum (f := fun m ↦ s m)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ k) (Ne.symm hki)
          have hsk : s k = 0 := by omega
          simp [hki, hsk]
      obtain ⟨i, rfl⟩ := hex
      exact (coeff_single_const_add_linear P.constantCoeff
        (fun k ↦ P.coeff (Finsupp.single k 1)) i).symm
    · have hgt : 1 < s.sum fun _ e ↦ e := by rw [hsum_eq]; omega
      have hP0 : P.coeff s = 0 := by
        by_contra hne; have hle := MvPolynomial.le_totalDegree (mem_support_iff.mpr hne); omega
      have hQ0 : Q.coeff s = 0 := by
        by_contra hne; have hle := MvPolynomial.le_totalDegree (mem_support_iff.mpr hne); omega
      rw [hP0, hQ0]

private lemma mvPolynomial_const_add_linear_eq_iff {n : ℕ} {K : Type*} [CommRing K]
    (u₀ v₀ : K) (u v : Fin n → K) :
    MvPolynomial.C u₀ + ∑ i : Fin n, MvPolynomial.C (u i) * MvPolynomial.X i =
        MvPolynomial.C v₀ + ∑ i : Fin n, MvPolynomial.C (v i) * MvPolynomial.X i ↔
      u₀ = v₀ ∧ ∀ i : Fin n, u i = v i := by
  constructor
  · intro h
    refine ⟨by simpa using congrArg MvPolynomial.constantCoeff h, fun i ↦ ?_⟩
    have hi := congrArg (fun p : MvPolynomial (Fin n) K ↦ p.coeff (Finsupp.single i 1)) h
    rwa [coeff_single_const_add_linear, coeff_single_const_add_linear] at hi
  · rintro ⟨rfl, huv⟩; simp_rw [huv]

private lemma mvMeixnerDiffOpPoly_const_add_linear {n : ℕ} {K : Type*} [Field K]
    (β : K) (c : Fin n → K) (a₀ : K) (a : Fin n → K) :
    mvMeixnerDiffOpPoly β c
        (MvPolynomial.C a₀ + ∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X i) =
      MvPolynomial.C (-(β * ∑ i : Fin n, a i)) +
        ∑ i : Fin n, MvPolynomial.C (-(∑ k : Fin n, a k) + (c i)⁻¹ * a i) * MvPolynomial.X i := by
  rw [map_add, mvMeixnerDiffOpPoly_C, zero_add, map_sum]
  have hterm : ∀ i : Fin n,
      mvMeixnerDiffOpPoly β c (MvPolynomial.C (a i) * MvPolynomial.X i) =
        -(MvPolynomial.C (β * a i)) +
          (MvPolynomial.C ((c i)⁻¹ * a i) * MvPolynomial.X i -
            MvPolynomial.C (a i) * ∑ k : Fin n, MvPolynomial.X k) := fun i ↦ by
    rw [← MvPolynomial.smul_eq_C_mul, map_smul, MvPolynomial.smul_eq_C_mul, mvMeixnerDiffOpPoly_X]
    simp only [map_mul]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hconst : (∑ i : Fin n, MvPolynomial.C (β * a i) : MvPolynomial (Fin n) K) =
      MvPolynomial.C (β * ∑ i : Fin n, a i) := by rw [← map_sum, ← Finset.mul_sum]
  have hcross : (∑ i : Fin n, MvPolynomial.C (a i) * ∑ k : Fin n, MvPolynomial.X k :
      MvPolynomial (Fin n) K) =
      ∑ k : Fin n, MvPolynomial.C (∑ i : Fin n, a i) * MvPolynomial.X k := by
    rw [← Finset.sum_mul, Finset.mul_sum, ← map_sum]
  rw [hconst, hcross, ← Finset.sum_sub_distrib, ← map_neg]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← sub_mul, map_add, map_neg]; ring

/-- General affine-linear eigenpolynomial equation for `mvMeixnerDiffOpPoly β c`
(`\eqref{1eig}`). -/
theorem mvMeixnerDiffOpPoly_const_add_linear_eq_iff {n : ℕ} {K : Type*} [Field K]
    (β : K) (c : Fin n → K) (a₀ : K) (a : Fin n → K) (lam : K) :
    mvMeixnerDiffOpPoly β c
          (MvPolynomial.C a₀ + ∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X i) =
        MvPolynomial.C lam *
          (MvPolynomial.C a₀ + ∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X i) ↔
      -(β * ∑ i : Fin n, a i) = lam * a₀ ∧
        ∀ i : Fin n, -(∑ k : Fin n, a k) + (c i)⁻¹ * a i = lam * a i := by
  rw [mvMeixnerDiffOpPoly_const_add_linear]
  have hrhs : MvPolynomial.C lam *
      (MvPolynomial.C a₀ + ∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X i) =
      MvPolynomial.C (lam * a₀) +
        ∑ i : Fin n, MvPolynomial.C (lam * a i) * MvPolynomial.X i := by
    rw [mul_add, ← map_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, ← map_mul]
  rw [hrhs, mvPolynomial_const_add_linear_eq_iff]

/-- Section 5.3 degree-`1` eigenpolynomial equivalence (`\eqref{deg1form}`, `\eqref{1eig}`):
$P(\mathbf{X}) = 1 + \sum_i a_i X_i$ satisfies $\widetilde{\mathcal{H}} P = \lambda P$ if and
only if $-\beta \sum_i a_i = \lambda$ and $-\sum_k a_k + c_i^{-1} a_i = \lambda a_i$ for all $i$.
-/
theorem mvMeixnerDiffOpPoly_one_add_linear_eq_iff {n : ℕ} {K : Type*} [Field K]
    (β : K) (c a : Fin n → K) (lam : K) :
    mvMeixnerDiffOpPoly β c (1 + ∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X i) =
        MvPolynomial.C lam * (1 + ∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X i) ↔
      -(β * ∑ i : Fin n, a i) = lam ∧
        ∀ i : Fin n, -(∑ k : Fin n, a k) + (c i)⁻¹ * a i = lam * a i := by
  simpa using mvMeixnerDiffOpPoly_const_add_linear_eq_iff β c 1 a lam

/-- Matrix-vector action of `meixnerCharMatrix c` on `a : Fin n → K`:
$(F(\mathbf{c}) a)_i = -\sum_k a_k + c_i^{-1} a_i$. -/
theorem meixnerCharMatrix_mulVec_apply {n : ℕ} {K : Type*} [Field K]
    (c a : Fin n → K) (i : Fin n) :
    (meixnerCharMatrix c).mulVec a i = -(∑ k : Fin n, a k) + (c i)⁻¹ * a i := by
  rw [Matrix.mulVec, dotProduct]
  have hpt : ∀ j : Fin n, meixnerCharMatrix c i j * a j =
      -a j + if i = j then (c i)⁻¹ * a j else 0 := fun j ↦ by
    rw [meixnerCharMatrix_apply]; split_ifs <;> ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_eq_left]

/-- Matrix-vector eigenvalue equivalence for unit-constant degree-`1` eigenpolynomials:
$\widetilde{\mathcal{H}}(1 + \sum_i a_i X_i) = \lambda (1 + \sum_i a_i X_i)$ if and only if
$-\beta \sum_i a_i = \lambda$ and $F(\mathbf{c}) a = \lambda a$. -/
theorem mvMeixnerDiffOpPoly_one_add_linear_eq_mulVec_iff {n : ℕ} {K : Type*} [Field K]
    (β : K) (c a : Fin n → K) (lam : K) :
    mvMeixnerDiffOpPoly β c (1 + ∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X i) =
        MvPolynomial.C lam * (1 + ∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X i) ↔
      -(β * ∑ i : Fin n, a i) = lam ∧ (meixnerCharMatrix c).mulVec a = lam • a := by
  rw [mvMeixnerDiffOpPoly_one_add_linear_eq_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [funext_iff]
  exact forall_congr' fun i ↦ by rw [meixnerCharMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]

/-- Explicit coefficient formula `\eqref{lambdaeq}`: if `β ≠ 0`, `lam ≠ (c i)⁻¹` for all `i`,
and `1 + ∑ i, C (a i) * X i` is an eigenpolynomial of `mvMeixnerDiffOpPoly β c` with eigenvalue
`lam`, then `a i = (1 / β) * (lam / (lam - (c i)⁻¹))` for every `i`. -/
theorem mvMeixnerDiffOpPoly_one_add_linear_coeff_eq {n : ℕ} {K : Type*} [Field K]
    {β : K} (hβ : β ≠ 0) {c a : Fin n → K} {lam : K}
    (hne : ∀ i : Fin n, lam ≠ (c i)⁻¹)
    (heig : mvMeixnerDiffOpPoly β c
        (1 + ∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X i) =
      MvPolynomial.C lam * (1 + ∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X i))
    (i : Fin n) :
    a i = (1 / β) * (lam / (lam - (c i)⁻¹)) := by
  obtain ⟨hsum, hrow⟩ := (mvMeixnerDiffOpPoly_one_add_linear_eq_iff β c a lam).mp heig
  have hsum_div : -(∑ k : Fin n, a k) = lam / β :=
    eq_div_of_mul_eq hβ (by rw [neg_mul, mul_comm]; exact hsum)
  have hi := hrow i
  rw [hsum_div] at hi
  have hdiff : lam - (c i)⁻¹ ≠ 0 := sub_ne_zero.mpr (hne i)
  have ha_eq : a i = (lam / β) / (lam - (c i)⁻¹) :=
    eq_div_of_mul_eq hdiff (by linear_combination -hi)
  rw [ha_eq]
  field_simp [hβ, hdiff]

/-- Characteristic-equation converse (`\eqref{1eig}`, `\eqref{chareq}`): if `β ≠ 0`, `lam ≠ 0`,
`lam ≠ (c i)⁻¹` for all `i`, and `1 + ∑ i, C (a i) * X i` is a degree-1 eigenpolynomial with
eigenvalue `lam`, then `lam` is a root of `meixnerCharPoly c`. -/
theorem eval_meixnerCharPoly_eq_zero_of_one_add_linear_eq {n : ℕ} {K : Type*} [Field K]
    {β : K} (hβ : β ≠ 0) {c a : Fin n → K} {lam : K} (hlam : lam ≠ 0)
    (hne : ∀ i : Fin n, lam ≠ (c i)⁻¹)
    (heig : mvMeixnerDiffOpPoly β c
        (1 + ∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X i) =
      MvPolynomial.C lam * (1 + ∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X i)) :
    (meixnerCharPoly c).eval lam = 0 := by
  obtain ⟨hsum, _⟩ := (mvMeixnerDiffOpPoly_one_add_linear_eq_iff β c a lam).mp heig
  have hcoeff := mvMeixnerDiffOpPoly_one_add_linear_coeff_eq hβ hne heig
  have hsum_coeff : ∑ i : Fin n, a i = (lam / β) * ∑ i : Fin n, 1 / (lam - (c i)⁻¹) := by
    have hpt : ∀ i : Fin n, a i = (lam / β) * (1 / (lam - (c i)⁻¹)) := fun i ↦ by
      rw [hcoeff i]; ring
    simp_rw [hpt, ← Finset.mul_sum]
  have hsum_neg : ∑ i : Fin n, a i = -(lam / β) := by
    rw [← neg_neg (∑ i : Fin n, a i), neg_inj]
    exact eq_div_of_mul_eq hβ (by rw [neg_mul, mul_comm]; exact hsum)
  have hprod : (lam / β) * ∑ i : Fin n, 1 / (lam - (c i)⁻¹) = (lam / β) * (-1) := by
    rw [← hsum_coeff, hsum_neg]; ring
  exact (eval_meixnerCharPoly_eq_zero_iff_sum_inv_eq_neg_one c hne).mpr
    (mul_left_cancel₀ (div_ne_zero hlam hβ) hprod)

/-- Equivalent characteristic-equation converse assuming `a ≠ 0` (genuine degree 1) in place of
`lam ≠ 0`. -/
theorem eval_meixnerCharPoly_eq_zero_of_one_add_linear_eq_ne_zero {n : ℕ} {K : Type*} [Field K]
    {β : K} (hβ : β ≠ 0) {c a : Fin n → K} (ha : a ≠ 0) {lam : K}
    (hne : ∀ i : Fin n, lam ≠ (c i)⁻¹)
    (heig : mvMeixnerDiffOpPoly β c
        (1 + ∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X i) =
      MvPolynomial.C lam * (1 + ∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X i)) :
    (meixnerCharPoly c).eval lam = 0 := by
  have hlam : lam ≠ 0 := fun h0 ↦ ha <| funext fun i ↦ by
    simpa [h0] using mvMeixnerDiffOpPoly_one_add_linear_coeff_eq hβ hne heig i
  exact eval_meixnerCharPoly_eq_zero_of_one_add_linear_eq hβ hlam hne heig

/-- Any degree-`≤ 1` eigenpolynomial of `mvMeixnerDiffOpPoly β c` with eigenvalue `(c j)⁻¹` (where
`c j ≠ 0`) must have vanishing constant term (`main.tex` lines 935–936). -/
theorem constantCoeff_eq_zero_of_totalDegree_le_one_eigenpoly_at_inv {n : ℕ} {K : Type*}
    [Field K] (β : K) {c : Fin n → K} {j : Fin n} (hcj : c j ≠ 0)
    {P : MvPolynomial (Fin n) K} (hdeg : P.totalDegree ≤ 1)
    (heig : mvMeixnerDiffOpPoly β c P = MvPolynomial.C (c j)⁻¹ * P) :
    MvPolynomial.constantCoeff P = 0 := by
  let a₀ : K := MvPolynomial.constantCoeff P
  let a : Fin n → K := fun i ↦ P.coeff (Finsupp.single i 1)
  have hP : P = MvPolynomial.C a₀ + ∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X i :=
    eq_constantCoeff_add_sum_coeff_single_of_totalDegree_le_one hdeg
  rw [hP, mvMeixnerDiffOpPoly_const_add_linear_eq_iff] at heig
  have hsum0 : ∑ k : Fin n, a k = 0 := by linear_combination -heig.2 j
  have hconst : (c j)⁻¹ * a₀ = 0 := by
    have hc := heig.1; rw [hsum0, mul_zero, neg_zero] at hc; exact hc.symm
  exact (mul_eq_zero.mp hconst).resolve_left (inv_ne_zero hcj)

/-- Whenever `c j ≠ 0`, NO polynomial `P` with `P.totalDegree ≤ 1` and
`MvPolynomial.constantCoeff P = 1` satisfies `mvMeixnerDiffOpPoly β c P = C (c j)⁻¹ * P`. -/
theorem no_unit_const_deg1_eigenpoly_at_inv {n : ℕ} {K : Type*} [Field K]
    (β : K) {c : Fin n → K} {j : Fin n} (hcj : c j ≠ 0)
    {P : MvPolynomial (Fin n) K} (hdeg : P.totalDegree ≤ 1)
    (hconst : MvPolynomial.constantCoeff P = 1) :
    mvMeixnerDiffOpPoly β c P ≠ MvPolynomial.C (c j)⁻¹ * P := fun heig ↦ by
  have h0 := constantCoeff_eq_zero_of_totalDegree_le_one_eigenpoly_at_inv β hcj hdeg heig
  rw [hconst] at h0; exact one_ne_zero h0

end DegreeOneConverse

/-! ### Section 5.6: $n = 2$ Coincident Case -/

section TwoDimCoincident

/-- First degree-`1` eigenpolynomial in the $n = 2$ coincident case $c_0 = c_1 = v$:
$1 + \frac{1}{\beta}(1 - (2v)^{-1})(X_0 + X_1)$. -/
@[expose] noncomputable def coincidentTwoPoly0 (β v : ℝ) : MvPolynomial (Fin 2) ℝ :=
  1 + MvPolynomial.C ((1 / β) * (1 - (2 * v)⁻¹)) * (MvPolynomial.X 0 + MvPolynomial.X 1)

/-- Defining formula for `coincidentTwoPoly0`. -/
theorem coincidentTwoPoly0_def (β v : ℝ) :
    coincidentTwoPoly0 β v =
      1 + MvPolynomial.C ((1 / β) * (1 - (2 * v)⁻¹)) * (MvPolynomial.X 0 + MvPolynomial.X 1) :=
  rfl

/-- Evaluation formula for `coincidentTwoPoly0`. -/
@[simp]
theorem eval_coincidentTwoPoly0 (β v : ℝ) (x : Fin 2 → ℝ) :
    MvPolynomial.eval x (coincidentTwoPoly0 β v) =
      1 + (1 / β) * (1 - (2 * v)⁻¹) * (x 0 + x 1) := by
  rw [coincidentTwoPoly0_def]; simp [mul_assoc]

/-- Constant term of `coincidentTwoPoly0` equals `1`. -/
@[simp]
theorem constantCoeff_coincidentTwoPoly0 (β v : ℝ) :
    MvPolynomial.constantCoeff (coincidentTwoPoly0 β v) = 1 := by
  rw [coincidentTwoPoly0_def]; simp

/-- `coincidentTwoPoly0 β v` has total degree at most `1`. -/
theorem totalDegree_coincidentTwoPoly0_le (β v : ℝ) :
    (coincidentTwoPoly0 β v).totalDegree ≤ 1 := by
  rw [coincidentTwoPoly0_def]
  refine (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans ?_))
  rw [totalDegree_C, zero_add]
  exact (totalDegree_add _ _).trans (max_le (totalDegree_X 0).le (totalDegree_X 1).le)

/-- Second (exceptional) degree-`1` eigenpolynomial in the $n = 2$ coincident case
$c_0 = c_1 = v$: $X_0 - X_1$. -/
@[expose] noncomputable def coincidentTwoPoly1 : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 - MvPolynomial.X 1

/-- Defining formula for `coincidentTwoPoly1`. -/
theorem coincidentTwoPoly1_def :
    coincidentTwoPoly1 = MvPolynomial.X (0 : Fin 2) - MvPolynomial.X 1 :=
  rfl

/-- Evaluation formula for `coincidentTwoPoly1`. -/
@[simp]
theorem eval_coincidentTwoPoly1 (x : Fin 2 → ℝ) :
    MvPolynomial.eval x coincidentTwoPoly1 = x 0 - x 1 := by
  rw [coincidentTwoPoly1_def]; simp

/-- Constant term of `coincidentTwoPoly1` vanishes. -/
@[simp]
theorem constantCoeff_coincidentTwoPoly1 :
    MvPolynomial.constantCoeff coincidentTwoPoly1 = 0 := by
  rw [coincidentTwoPoly1_def]; simp

/-- `coincidentTwoPoly1` has total degree at most `1`. -/
theorem totalDegree_coincidentTwoPoly1_le : coincidentTwoPoly1.totalDegree ≤ 1 := by
  rw [coincidentTwoPoly1_def]
  exact (totalDegree_sub _ _).trans (max_le (totalDegree_X 0).le (totalDegree_X 1).le)

/-- Eigenpolynomial equation for `coincidentTwoPoly0 β v` at coincident parameters `![v, v]` with
eigenvalue `-2 + v⁻¹`. -/
theorem mvMeixnerDiffOpPoly_coincidentTwoPoly0 {β : ℝ} (hβ : β ≠ 0) (v : ℝ) :
    mvMeixnerDiffOpPoly β ![v, v] (coincidentTwoPoly0 β v) =
      MvPolynomial.C (-2 + v⁻¹) * coincidentTwoPoly0 β v := by
  have hsum_form : coincidentTwoPoly0 β v =
      1 + ∑ i : Fin 2, MvPolynomial.C ((1 / β) * (1 - (2 * v)⁻¹)) * MvPolynomial.X i := by
    rw [coincidentTwoPoly0_def, Fin.sum_univ_two]; ring
  rw [hsum_form, mvMeixnerDiffOpPoly_one_add_linear_eq_iff]
  have h2v : 2 * (2 * v)⁻¹ = v⁻¹ := by rw [mul_inv]; ring
  constructor
  · rw [Fin.sum_univ_two]
    have h1 : -(β * ((1 / β) * (1 - (2 * v)⁻¹) + (1 / β) * (1 - (2 * v)⁻¹))) =
        -2 + 2 * (2 * v)⁻¹ := by field_simp [hβ]; ring
    rw [h1, h2v]
  · intro i
    have hci : (![v, v] : Fin 2 → ℝ) i = v := by fin_cases i <;> rfl
    rw [Fin.sum_univ_two, hci]
    linear_combination (-(1 / β) * (1 - (2 * v)⁻¹)) * h2v

/-- When `0 < v` and `2 * v < 1`, the non-singular eigenvalue `-2 + v⁻¹` of `coincidentTwoPoly0`
is strictly positive. -/
theorem coincidentTwoPoly0_eigenvalue_pos {v : ℝ} (hv : 0 < v) (hv2 : 2 * v < 1) :
    0 < -2 + v⁻¹ :=
  (roots_meixnerCharPoly_two_eq_of_eq hv hv2).2.1

/-- Eigenpolynomial equation for `coincidentTwoPoly1 = X 0 - X 1` at coincident parameters
`![v, v]` with singular eigenvalue `v⁻¹`. -/
theorem mvMeixnerDiffOpPoly_coincidentTwoPoly1 (β v : ℝ) :
    mvMeixnerDiffOpPoly β ![v, v] coincidentTwoPoly1 =
      MvPolynomial.C v⁻¹ * coincidentTwoPoly1 := by
  rw [coincidentTwoPoly1_def]
  exact mvMeixnerDiffOpPoly_X_sub_X β ![v, v] (j := 0) (k := 1) rfl

private lemma coincidentTwo_nonneg {v : ℝ} (hv : 0 < v) :
    ∀ i : Fin 2, 0 ≤ (![v, v] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> simpa using hv.le

private lemma coincidentTwo_sum_lt_one {v : ℝ} (hv2 : 2 * v < 1) :
    ∑ i : Fin 2, (![v, v] : Fin 2 → ℝ) i < 1 := by simpa [Fin.sum_univ_two, two_mul] using hv2

private lemma coincidentTwo_summable_coord {β v : ℝ} (hβ : 0 < β) (hv : 0 < v) (hv2 : 2 * v < 1)
    (i : Fin 2) :
    Summable (fun x : Fin 2 → ℕ ↦ mvMeixnerWeight β ![v, v] x * (x i : ℝ)) := by
  simpa [MvPolynomial.eval_X] using summable_mvMeixnerWeight_mul_eval hβ
    (coincidentTwo_nonneg hv) (coincidentTwo_sum_lt_one hv2) (MvPolynomial.X i) 1

private lemma coincidentTwo_summable_coord_mul {β v : ℝ} (hβ : 0 < β) (hv : 0 < v)
    (hv2 : 2 * v < 1) (i j : Fin 2) :
    Summable (fun x : Fin 2 → ℕ ↦ mvMeixnerWeight β ![v, v] x * ((x i : ℝ) * (x j : ℝ))) := by
  have hs := summable_mvMeixnerWeight_mul_eval hβ (coincidentTwo_nonneg hv)
    (coincidentTwo_sum_lt_one hv2) (MvPolynomial.X i) (MvPolynomial.X j)
  simpa [MvPolynomial.eval_X, mul_assoc] using hs

private lemma coincidentTwo_tsum_coord {β v : ℝ} (hβ : 0 < β) (hv : 0 < v) (hv2 : 2 * v < 1)
    (i : Fin 2) :
    (∑' x : Fin 2 → ℕ, mvMeixnerWeight β ![v, v] x * (x i : ℝ)) = v * β / (1 - 2 * v) := by
  have hm := tsum_mvMeixnerWeight_mul_coord hβ (coincidentTwo_nonneg hv)
    (coincidentTwo_sum_lt_one hv2) i
  have hsum : ∑ k : Fin 2, (![v, v] : Fin 2 → ℝ) k = 2 * v := by
    simp [Fin.sum_univ_two, two_mul]
  have hci : (![v, v] : Fin 2 → ℝ) i = v := by fin_cases i <;> rfl
  rwa [hsum, hci] at hm

private lemma coincidentTwo_tsum_coord_mul {β v : ℝ} (hβ : 0 < β) (hv : 0 < v) (hv2 : 2 * v < 1)
    (i j : Fin 2) :
    (∑' x : Fin 2 → ℕ, mvMeixnerWeight β ![v, v] x * ((x i : ℝ) * (x j : ℝ))) =
      β * (β + 1) * v ^ 2 / (1 - 2 * v) ^ 2 +
        if i = j then β * v / (1 - 2 * v) else 0 := by
  have hm := tsum_mvMeixnerWeight_mul_coord_mul_coord hβ (coincidentTwo_nonneg hv)
    (coincidentTwo_sum_lt_one hv2) i j
  have hsum : ∑ k : Fin 2, (![v, v] : Fin 2 → ℝ) k = 2 * v := by
    simp [Fin.sum_univ_two, two_mul]
  have hci : (![v, v] : Fin 2 → ℝ) i = v := by fin_cases i <;> rfl
  have hcj : (![v, v] : Fin 2 → ℝ) j = v := by fin_cases j <;> rfl
  rw [hsum, hci, hcj] at hm
  convert hm using 2; ring

private lemma coincidentTwo_tsum_quad {β v : ℝ} (hβ : 0 < β) (hv : 0 < v) (hv2 : 2 * v < 1)
    (a₀ b₀ b₁ c₀₀ c₀₁ c₁₁ : ℝ) :
    (∑' x : Fin 2 → ℕ, mvMeixnerWeight β ![v, v] x *
        (a₀ + b₀ * (x 0 : ℝ) + b₁ * (x 1 : ℝ) + c₀₀ * ((x 0 : ℝ) * (x 0 : ℝ)) +
          c₀₁ * ((x 0 : ℝ) * (x 1 : ℝ)) + c₁₁ * ((x 1 : ℝ) * (x 1 : ℝ)))) =
      a₀ + (b₀ + b₁) * (v * β / (1 - 2 * v)) +
        (c₀₀ + c₀₁ + c₁₁) * (β * (β + 1) * v ^ 2 / (1 - 2 * v) ^ 2) +
        (c₀₀ + c₁₁) * (β * v / (1 - 2 * v)) := by
  have hsp : ∀ x : Fin 2 → ℕ,
      mvMeixnerWeight β ![v, v] x *
          (a₀ + b₀ * (x 0 : ℝ) + b₁ * (x 1 : ℝ) + c₀₀ * ((x 0 : ℝ) * (x 0 : ℝ)) +
            c₀₁ * ((x 0 : ℝ) * (x 1 : ℝ)) + c₁₁ * ((x 1 : ℝ) * (x 1 : ℝ))) =
        a₀ * mvMeixnerWeight β ![v, v] x +
          (b₀ * (mvMeixnerWeight β ![v, v] x * (x 0 : ℝ)) +
            (b₁ * (mvMeixnerWeight β ![v, v] x * (x 1 : ℝ)) +
              (c₀₀ * (mvMeixnerWeight β ![v, v] x * ((x 0 : ℝ) * (x 0 : ℝ))) +
                (c₀₁ * (mvMeixnerWeight β ![v, v] x * ((x 0 : ℝ) * (x 1 : ℝ))) +
                  c₁₁ * (mvMeixnerWeight β ![v, v] x * ((x 1 : ℝ) * (x 1 : ℝ))))))) := fun x ↦ by
    ring
  simp_rw [hsp]
  have hw := (hasSum_mvMeixnerWeight hβ (coincidentTwo_nonneg hv) (coincidentTwo_sum_lt_one hv2))
  have sW := hw.summable.mul_left a₀
  have s0 := (coincidentTwo_summable_coord hβ hv hv2 0).mul_left b₀
  have s1 := (coincidentTwo_summable_coord hβ hv hv2 1).mul_left b₁
  have s00 := (coincidentTwo_summable_coord_mul hβ hv hv2 0 0).mul_left c₀₀
  have s01 := (coincidentTwo_summable_coord_mul hβ hv hv2 0 1).mul_left c₀₁
  have s11 := (coincidentTwo_summable_coord_mul hβ hv hv2 1 1).mul_left c₁₁
  rw [sW.tsum_add (s0.add (s1.add (s00.add (s01.add s11)))),
    s0.tsum_add (s1.add (s00.add (s01.add s11))),
    s1.tsum_add (s00.add (s01.add s11)), s00.tsum_add (s01.add s11), s01.tsum_add s11,
    tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left,
    hw.tsum_eq, coincidentTwo_tsum_coord hβ hv hv2 0, coincidentTwo_tsum_coord hβ hv hv2 1,
    coincidentTwo_tsum_coord_mul hβ hv hv2 0 0, coincidentTwo_tsum_coord_mul hβ hv hv2 0 1,
    coincidentTwo_tsum_coord_mul hβ hv hv2 1 1]
  simp [show (0 : Fin 2) ≠ 1 by decide]; ring

/-- Exact squared $L^2(W)$ norm of the constant polynomial `1` at coincident parameters `![v, v]`
(equals `1`). -/
theorem tsum_mvMeixnerWeight_two_coincident_one_sq {β v : ℝ} (hβ : 0 < β) (hv : 0 < v)
    (hv2 : 2 * v < 1) :
    (∑' x : Fin 2 → ℕ, mvMeixnerWeight β ![v, v] x *
      (MvPolynomial.eval (fun i : Fin 2 ↦ (x i : ℝ)) (1 : MvPolynomial (Fin 2) ℝ)) ^ 2) =
      1 := by
  simpa using (hasSum_mvMeixnerWeight hβ (coincidentTwo_nonneg hv)
    (coincidentTwo_sum_lt_one hv2)).tsum_eq

/-- Strict positivity of the squared $L^2(W)$ norm of `1` at coincident parameters `![v, v]`. -/
theorem tsum_mvMeixnerWeight_two_coincident_one_sq_pos {β v : ℝ} (hβ : 0 < β) (hv : 0 < v)
    (hv2 : 2 * v < 1) :
    0 < ∑' x : Fin 2 → ℕ, mvMeixnerWeight β ![v, v] x *
      (MvPolynomial.eval (fun i : Fin 2 ↦ (x i : ℝ)) (1 : MvPolynomial (Fin 2) ℝ)) ^ 2 := by
  rw [tsum_mvMeixnerWeight_two_coincident_one_sq hβ hv hv2]; exact one_pos

/-- Orthogonality of `coincidentTwoPoly0 β v` to constants under `mvMeixnerWeight β ![v, v]`. -/
theorem tsum_mvMeixnerWeight_mul_coincidentTwoPoly0 {β v : ℝ} (hβ : 0 < β) (hv : 0 < v)
    (hv2 : 2 * v < 1) :
    (∑' x : Fin 2 → ℕ, mvMeixnerWeight β ![v, v] x *
      MvPolynomial.eval (fun i : Fin 2 ↦ (x i : ℝ)) (coincidentTwoPoly0 β v)) = 0 := by
  let α : ℝ := (1 / β) * (1 - (2 * v)⁻¹)
  have heq : (fun x : Fin 2 → ℕ ↦ mvMeixnerWeight β ![v, v] x *
      MvPolynomial.eval (fun i : Fin 2 ↦ (x i : ℝ)) (coincidentTwoPoly0 β v)) =
      fun x ↦ mvMeixnerWeight β ![v, v] x *
        (1 + α * (x 0 : ℝ) + α * (x 1 : ℝ) + 0 * ((x 0 : ℝ) * (x 0 : ℝ)) +
          0 * ((x 0 : ℝ) * (x 1 : ℝ)) + 0 * ((x 1 : ℝ) * (x 1 : ℝ))) := funext fun x ↦ by
    simp only [eval_coincidentTwoPoly0, α]; ring
  rw [heq, coincidentTwo_tsum_quad hβ hv hv2]
  have h12v : 1 - 2 * v ≠ 0 := by linarith
  dsimp only [α]; field_simp [hβ.ne', hv.ne', h12v]; ring

/-- Orthogonality of `coincidentTwoPoly1` to constants under `mvMeixnerWeight β ![v, v]`. -/
theorem tsum_mvMeixnerWeight_mul_coincidentTwoPoly1 {β v : ℝ} (hβ : 0 < β) (hv : 0 < v)
    (hv2 : 2 * v < 1) :
    (∑' x : Fin 2 → ℕ, mvMeixnerWeight β ![v, v] x *
      MvPolynomial.eval (fun i : Fin 2 ↦ (x i : ℝ)) coincidentTwoPoly1) = 0 := by
  have heq : (fun x : Fin 2 → ℕ ↦ mvMeixnerWeight β ![v, v] x *
      MvPolynomial.eval (fun i : Fin 2 ↦ (x i : ℝ)) coincidentTwoPoly1) =
      fun x ↦ mvMeixnerWeight β ![v, v] x *
        (0 + 1 * (x 0 : ℝ) + (-1) * (x 1 : ℝ) + 0 * ((x 0 : ℝ) * (x 0 : ℝ)) +
          0 * ((x 0 : ℝ) * (x 1 : ℝ)) + 0 * ((x 1 : ℝ) * (x 1 : ℝ))) := funext fun x ↦ by
    simp only [eval_coincidentTwoPoly1]; ring
  rw [heq, coincidentTwo_tsum_quad hβ hv hv2]; ring

/-- Mutual orthogonality of `coincidentTwoPoly0 β v` and `coincidentTwoPoly1` under
`mvMeixnerWeight β ![v, v]`. -/
theorem tsum_mvMeixnerWeight_mul_coincidentTwoPoly0_mul_coincidentTwoPoly1 {β v : ℝ} (hβ : 0 < β)
    (hv : 0 < v) (hv2 : 2 * v < 1) :
    (∑' x : Fin 2 → ℕ, mvMeixnerWeight β ![v, v] x *
      MvPolynomial.eval (fun i : Fin 2 ↦ (x i : ℝ)) (coincidentTwoPoly0 β v) *
      MvPolynomial.eval (fun i : Fin 2 ↦ (x i : ℝ)) coincidentTwoPoly1) = 0 := by
  let α : ℝ := (1 / β) * (1 - (2 * v)⁻¹)
  have heq : (fun x : Fin 2 → ℕ ↦ mvMeixnerWeight β ![v, v] x *
      MvPolynomial.eval (fun i : Fin 2 ↦ (x i : ℝ)) (coincidentTwoPoly0 β v) *
      MvPolynomial.eval (fun i : Fin 2 ↦ (x i : ℝ)) coincidentTwoPoly1) =
      fun x ↦ mvMeixnerWeight β ![v, v] x *
        (0 + 1 * (x 0 : ℝ) + (-1) * (x 1 : ℝ) + α * ((x 0 : ℝ) * (x 0 : ℝ)) +
          0 * ((x 0 : ℝ) * (x 1 : ℝ)) + (-α) * ((x 1 : ℝ) * (x 1 : ℝ))) := funext fun x ↦ by
    simp only [eval_coincidentTwoPoly0, eval_coincidentTwoPoly1, α]; ring
  rw [heq, coincidentTwo_tsum_quad hβ hv hv2]; ring

/-- Exact squared $L^2(W)$ norm of `coincidentTwoPoly0 β v` at coincident parameters `![v, v]`:
$\sum_{\mathbf{x} \in \mathbb{N}_0^2} W(\beta, (v, v); \mathbf{x}) P_0(\mathbf{x})^2 =
\frac{1}{2 \beta v}$. -/
theorem tsum_mvMeixnerWeight_mul_coincidentTwoPoly0_sq {β v : ℝ} (hβ : 0 < β) (hv : 0 < v)
    (hv2 : 2 * v < 1) :
    (∑' x : Fin 2 → ℕ, mvMeixnerWeight β ![v, v] x *
      (MvPolynomial.eval (fun i : Fin 2 ↦ (x i : ℝ)) (coincidentTwoPoly0 β v)) ^ 2) =
      1 / (2 * β * v) := by
  let α : ℝ := (1 / β) * (1 - (2 * v)⁻¹)
  have heq : (fun x : Fin 2 → ℕ ↦ mvMeixnerWeight β ![v, v] x *
      (MvPolynomial.eval (fun i : Fin 2 ↦ (x i : ℝ)) (coincidentTwoPoly0 β v)) ^ 2) =
      fun x ↦ mvMeixnerWeight β ![v, v] x *
        (1 + (2 * α) * (x 0 : ℝ) + (2 * α) * (x 1 : ℝ) + α ^ 2 * ((x 0 : ℝ) * (x 0 : ℝ)) +
          (2 * α ^ 2) * ((x 0 : ℝ) * (x 1 : ℝ)) + α ^ 2 * ((x 1 : ℝ) * (x 1 : ℝ))) :=
    funext fun x ↦ by simp only [eval_coincidentTwoPoly0, α]; ring
  rw [heq, coincidentTwo_tsum_quad hβ hv hv2]
  have h12v : 1 - 2 * v ≠ 0 := by linarith
  dsimp only [α]; field_simp [hβ.ne', hv.ne', h12v]; ring

/-- Strict positivity of the squared $L^2(W)$ norm of `coincidentTwoPoly0 β v`. -/
theorem tsum_mvMeixnerWeight_mul_coincidentTwoPoly0_sq_pos {β v : ℝ} (hβ : 0 < β) (hv : 0 < v)
    (hv2 : 2 * v < 1) :
    0 < ∑' x : Fin 2 → ℕ, mvMeixnerWeight β ![v, v] x *
      (MvPolynomial.eval (fun i : Fin 2 ↦ (x i : ℝ)) (coincidentTwoPoly0 β v)) ^ 2 := by
  rw [tsum_mvMeixnerWeight_mul_coincidentTwoPoly0_sq hβ hv hv2]; positivity

/-- Exact squared $L^2(W)$ norm of `coincidentTwoPoly1 = X 0 - X 1` at coincident parameters
`![v, v]`:
$\sum_{\mathbf{x} \in \mathbb{N}_0^2} W(\beta, (v, v); \mathbf{x}) (x_0 - x_1)^2 =
\frac{2 \beta v}{1 - 2v}$. -/
theorem tsum_mvMeixnerWeight_mul_coincidentTwoPoly1_sq {β v : ℝ} (hβ : 0 < β) (hv : 0 < v)
    (hv2 : 2 * v < 1) :
    (∑' x : Fin 2 → ℕ, mvMeixnerWeight β ![v, v] x *
      (MvPolynomial.eval (fun i : Fin 2 ↦ (x i : ℝ)) coincidentTwoPoly1) ^ 2) =
      2 * β * v / (1 - 2 * v) := by
  have heq : (fun x : Fin 2 → ℕ ↦ mvMeixnerWeight β ![v, v] x *
      (MvPolynomial.eval (fun i : Fin 2 ↦ (x i : ℝ)) coincidentTwoPoly1) ^ 2) =
      fun x ↦ mvMeixnerWeight β ![v, v] x *
        (0 + 0 * (x 0 : ℝ) + 0 * (x 1 : ℝ) + 1 * ((x 0 : ℝ) * (x 0 : ℝ)) +
          (-2) * ((x 0 : ℝ) * (x 1 : ℝ)) + 1 * ((x 1 : ℝ) * (x 1 : ℝ))) := funext fun x ↦ by
    simp only [eval_coincidentTwoPoly1]; ring
  rw [heq, coincidentTwo_tsum_quad hβ hv hv2]; ring

/-- Strict positivity of the squared $L^2(W)$ norm of `coincidentTwoPoly1 = X 0 - X 1`. -/
theorem tsum_mvMeixnerWeight_mul_coincidentTwoPoly1_sq_pos {β v : ℝ} (hβ : 0 < β) (hv : 0 < v)
    (hv2 : 2 * v < 1) :
    0 < ∑' x : Fin 2 → ℕ, mvMeixnerWeight β ![v, v] x *
      (MvPolynomial.eval (fun i : Fin 2 ↦ (x i : ℝ)) coincidentTwoPoly1) ^ 2 := by
  rw [tsum_mvMeixnerWeight_mul_coincidentTwoPoly1_sq hβ hv hv2]
  have h12v : 0 < 1 - 2 * v := sub_pos.mpr hv2
  positivity

end TwoDimCoincident

/-! ### Theorem `\label{theo:distinct}`: Necessity of Distinct Parameters -/

section DistinctParameters

/-- Any unit-constant degree-`≤ 1` eigenpolynomial of `mvMeixnerDiffOpPoly β c` must assign equal
coefficients to coordinates `j` and `k` whenever `c j = c k ≠ 0`. -/
theorem coeff_eq_of_unit_const_deg1_eigenpoly_of_eq {n : ℕ} {K : Type*} [Field K]
    (β : K) {c : Fin n → K} {j k : Fin n} (hc_eq : c j = c k) (hcj : c j ≠ 0)
    {P : MvPolynomial (Fin n) K} (hdeg : P.totalDegree ≤ 1)
    (hconst : MvPolynomial.constantCoeff P = 1) {lam : K}
    (heig : mvMeixnerDiffOpPoly β c P = MvPolynomial.C lam * P) :
    P.coeff (Finsupp.single j 1) = P.coeff (Finsupp.single k 1) := by
  let a : Fin n → K := fun i ↦ P.coeff (Finsupp.single i 1)
  have hP : P = 1 + ∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X i := by
    simpa [hconst, a] using eq_constantCoeff_add_sum_coeff_single_of_totalDegree_le_one hdeg
  have hne : lam ≠ (c j)⁻¹ := fun hlam ↦
    no_unit_const_deg1_eigenpoly_at_inv β hcj hdeg hconst (hlam ▸ heig)
  rw [hP, mvMeixnerDiffOpPoly_one_add_linear_eq_iff] at heig
  have hdiff : (lam - (c j)⁻¹) * (a j - a k) = 0 := by
    have hj := heig.2 j; have hk := heig.2 k; rw [← hc_eq] at hk; linear_combination hk - hj
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne))

/-- Theorem `\label{theo:distinct}` (`main.tex` lines 955–959): when `0 < β`, `0 < c i` for all
`i`, `∑ i, c i < 1`, and `c` is not injective (`∃ j ≠ k, c j = c k`), there does NOT exist any
`u : Matrix (Fin n) (Fin n) ℝ` and `lam : Fin n → ℝ` satisfying `IsIlievParam c u` and the
degree-1 eigenpolynomial equations for `mvMeixnerPoly β u (Pi.single r 1)`. -/
theorem not_exists_isIlievParam_and_deg1_eigenpoly_of_not_injective {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {c : Fin n → ℝ} (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (hnot_inj : ¬ Function.Injective c) :
    ¬ ∃ (u : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
      IsIlievParam c u ∧
      ∀ r : Fin n, mvMeixnerDiffOpPoly β c (mvMeixnerPoly β u (Pi.single r 1)) =
        MvPolynomial.C (lam r) * mvMeixnerPoly β u (Pi.single r 1) := by
  have hex : ∃ j k : Fin n, j ≠ k ∧ c j = c k := by
    by_contra hall; push Not at hall
    exact hnot_inj fun j k hjk ↦ by by_contra hne; exact hall j k hne hjk
  obtain ⟨j, k, hjk, hc_eq⟩ := hex
  rintro ⟨u, lam, hu, heig⟩
  have hrow : u j = u k := by
    ext r
    let P := mvMeixnerPoly β u (Pi.single r 1)
    have hdeg : P.totalDegree ≤ 1 := by
      simpa [P] using totalDegree_mvMeixnerPoly_le β u (Pi.single r 1)
    have hconst : MvPolynomial.constantCoeff P = 1 :=
      constantCoeff_mvMeixnerPoly β u (Pi.single r 1)
    have hcoeff_eq := coeff_eq_of_unit_const_deg1_eigenpoly_of_eq β hc_eq (hc_pos j).ne'
      hdeg hconst (heig r)
    have hPr : P = 1 + ∑ i : Fin n, MvPolynomial.C ((1 / β) * u i r) * MvPolynomial.X i := by
      dsimp only [P]; rw [mvMeixnerPoly_single, Finset.mul_sum]
      exact congrArg (1 + ·) (Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, ← map_mul])
    have hcoeff_eval : ∀ i : Fin n, P.coeff (Finsupp.single i 1) = (1 / β) * u i r := fun i ↦ by
      rw [hPr]; simpa using coeff_single_const_add_linear (1 : ℝ) (fun m ↦ (1 / β) * u m r) i
    rw [hcoeff_eval j, hcoeff_eval k] at hcoeff_eq
    exact mul_left_cancel₀ (one_div_ne_zero hβ.ne') hcoeff_eq
  exact (isUnit_det_of_isIlievParam hc_pos hc_sum hu).ne_zero (Matrix.det_zero_of_row_eq hjk hrow)

/-- Exact equivalence characterization for Theorem `\label{theo:distinct}`: under `0 < β`,
`0 < c i`, and `∑ i, c i < 1`, there exist Iliev parameters `u` realizing degree-1
eigenpolynomials `mvMeixnerPoly β u (Pi.single r 1)` if and only if `Function.Injective c`. -/
theorem exists_isIlievParam_and_deg1_eigenpoly_iff_injective {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {c : Fin n → ℝ} (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1) :
    (∃ (u : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
      IsIlievParam c u ∧
      ∀ r : Fin n, mvMeixnerDiffOpPoly β c (mvMeixnerPoly β u (Pi.single r 1)) =
        MvPolynomial.C (lam r) * mvMeixnerPoly β u (Pi.single r 1)) ↔
      Function.Injective c := by
  constructor
  · intro hex; by_contra hnot_inj
    exact not_exists_isIlievParam_and_deg1_eigenpoly_of_not_injective
      hβ hc_pos hc_sum hnot_inj hex
  · intro hc_inj
    refine ⟨canonicalMeixnerParam c, meixnerEigenvalue c,
      isIlievParam_canonicalMeixnerParam hc_pos hc_sum hc_inj, fun r ↦ ?_⟩
    exact mvMeixnerDiffOpPoly_mvMeixnerPoly_single hβ.ne'
      (eval_meixnerCharPoly_meixnerEigenvalue hc_pos hc_sum hc_inj r)
      (fun i ↦ meixnerEigenvalue_ne_inv hc_pos hc_sum hc_inj i r) r
      (fun i ↦ canonicalMeixnerParam_apply c i r)

/-- When `c j = c k ≠ 0` for `j ≠ k`, `X j - X k` is an eigenpolynomial of
`mvMeixnerDiffOpPoly β c` with eigenvalue `(c j)⁻¹`, yet `X j - X k` does NOT lie in the
`ℝ`-linear span of any family of unit-constant degree-1 eigenpolynomials (`\label{theo:distinct}`,
`main.tex` lines 935–959). -/
theorem X_sub_X_notMem_span_unit_const_deg1_eigenpoly {n : ℕ} (β : ℝ) {c : Fin n → ℝ}
    {j k : Fin n} (hjk : j ≠ k) (hc_eq : c j = c k) (hcj : c j ≠ 0) :
    mvMeixnerDiffOpPoly β c (MvPolynomial.X j - MvPolynomial.X k) =
        MvPolynomial.C (c j)⁻¹ * (MvPolynomial.X j - MvPolynomial.X k) ∧
      ∀ S : Set (MvPolynomial (Fin n) ℝ),
        (∀ P ∈ S, P.totalDegree ≤ 1 ∧ MvPolynomial.constantCoeff P = 1 ∧
          ∃ lam : ℝ, mvMeixnerDiffOpPoly β c P = MvPolynomial.C lam * P) →
        MvPolynomial.X j - MvPolynomial.X k ∉ Submodule.span ℝ S := by
  refine ⟨mvMeixnerDiffOpPoly_X_sub_X β c hc_eq, fun S hS hmem ↦ ?_⟩
  let φ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ :=
    MvPolynomial.lcoeff ℝ (Finsupp.single j 1) - MvPolynomial.lcoeff ℝ (Finsupp.single k 1)
  have hS_ker : S ⊆ LinearMap.ker φ := fun P hP ↦ by
    obtain ⟨hdeg, hconst, lam, heig⟩ := hS P hP
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change P.coeff (Finsupp.single j 1) - P.coeff (Finsupp.single k 1) = 0
    rw [coeff_eq_of_unit_const_deg1_eigenpoly_of_eq β hc_eq hcj hdeg hconst heig, sub_self]
  have hφ0 : φ (MvPolynomial.X j - MvPolynomial.X k) = 0 :=
    LinearMap.mem_ker.mp ((Submodule.span_le.mpr hS_ker) hmem)
  have hφ2 : φ (MvPolynomial.X j - MvPolynomial.X k) = 2 := by
    classical
    change ((MvPolynomial.X j - MvPolynomial.X k : MvPolynomial (Fin n) ℝ).coeff
        (Finsupp.single j 1)) -
      ((MvPolynomial.X j - MvPolynomial.X k : MvPolynomial (Fin n) ℝ).coeff
        (Finsupp.single k 1)) = 2
    simp [coeff_X, finsupp_single_ne_single hjk.symm, finsupp_single_ne_single hjk]
    norm_num
  rw [hφ2] at hφ0; norm_num at hφ0

end DistinctParameters

end Papers.arxiv_2310_04968
