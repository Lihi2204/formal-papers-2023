module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Conner, Mateusz Michalek, Michael
   Schindler, Balazs Szendroi, "Polynomial systems admitting a simultaneous solution",
   arXiv:2306.02085, https://arxiv.org/abs/2306.02085, DOI:
   https://doi.org/10.1016/j.jalgebra.2024.12.015. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Groebner.MatrixOrder.WeightRefined
public import Mathlib.Data.Finsupp.MonomialOrder.DegLex
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder

/-!
# Cascading Matrices and Diagonal Leading-Term Monomial Order

This module formalizes the cascading matrices `M_k` associated with `n` univariate polynomials of
degree `d` and constructs the weight-refined monomial order under which the leading term of every
minor of `M_k` is the product of its diagonal entries.

## Main declarations

- Row ordering: `IsLexRowStrictMono`, `isLexRowStrictMono_iff_strictMono_toLex`,
  `IsLexRowStrictMono.injective`, `IsLexRowStrictMono.fst_mono`.
- Cascading matrices and kernel vectors: `cascadingMatrix`, `cascadingMatrix_apply`,
  `cascadingMatrix_apply_of_mem`, `cascadingMatrix_apply_of_lt`, `cascadingMatrix_apply_of_gt`,
  `genericCascadingMatrix`, `genericCascadingMatrix_apply`, `genericCascadingMatrix_apply_of_mem`,
  `genericCascadingMatrix_ne_zero_iff`, `powerVec`, `powerVec_apply`, `powerVec_ne_zero`,
  `cascadingMatrix_mulVec_powerVec_eq_zero`.
- Weight-refined monomial order: `stepWeight`, `one_le_stepWeight`, `stepWeight_lt_of_lt`,
  `stepWeight_lt_of_eq_of_gt`, `stepWeight_lt_of_le_of_lt`, `cascadingWeight`,
  `one_le_cascadingWeight`, `cascadingWeight_eq_add_sum`, `cascadingMonomialOrder`,
  `cascadingMonomialOrder_lt_iff`, `cascadingMonomialOrder_le_iff`,
  `isWeightedDegreeOrder_cascadingMonomialOrder`.
- Diagonal dominance and leading terms of minors: `cascadingWeight_diag_gt_offDiag`,
  `det_submatrix_genericCascadingMatrix_eq_zero_of_diag_eq_zero`,
  `leadingTerm_det_submatrix_genericCascadingMatrix`,
  `det_submatrix_genericCascadingMatrix_ne_zero_iff`,
  `leadingTerm_maximalMinor_genericCascadingMatrix`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.02085`, Section 3,
lines 138–246):
- Definition of the `(k * n) × (d + k)` cascading matrix `M_k` and kernel membership of
  `[x^(d + k - 1), ..., 1]^t` when `x` is a common root (`\label{eq:system}`, lines 140–166):
  `cascadingMatrix`, `genericCascadingMatrix`, `powerVec`,
  `cascadingMatrix_mulVec_powerVec_eq_zero`.
- Proposition 6 (`\label{prop:ltdiag}`, lines 187–234) and remarks (`Remark 7`, `Remark 8`):
  `stepWeight`, `cascadingWeight`, `cascadingMonomialOrder`, `cascadingWeight_diag_gt_offDiag`,
  `det_submatrix_genericCascadingMatrix_eq_zero_of_diag_eq_zero`,
  `leadingTerm_det_submatrix_genericCascadingMatrix`,
  `det_submatrix_genericCascadingMatrix_ne_zero_iff`.
- Corollary 9 (lines 235–246): `leadingTerm_maximalMinor_genericCascadingMatrix`.
-/

@[expose] public section

namespace Papers.arxiv_2306_02085

open MvPolynomial
open scoped Matrix MonomialOrder

/-! ### 1. Lexicographic row order on `Fin k × Fin n` -/

section RowOrder

/-- A sequence of row indices `row : Fin m → Fin k × Fin n` is strictly increasing in the
top-to-bottom lexicographic row order of `M_k` if `s < t` implies either `(row s).1 < (row t).1`
or `(row s).1 = (row t).1` and `(row s).2 < (row t).2`. -/
def IsLexRowStrictMono {m k n : ℕ} (row : Fin m → Fin k × Fin n) : Prop :=
  ∀ ⦃s t : Fin m⦄, s < t →
    (row s).1 < (row t).1 ∨ ((row s).1 = (row t).1 ∧ (row s).2 < (row t).2)

/-- `IsLexRowStrictMono row` holds if and only if `fun s ↦ toLex (row s)` is strictly monotone
into `Fin k ×ₗ Fin n`. -/
@[simp]
theorem isLexRowStrictMono_iff_strictMono_toLex {m k n : ℕ} (row : Fin m → Fin k × Fin n) :
    IsLexRowStrictMono row ↔ StrictMono (fun s ↦ toLex (row s)) := by
  refine ⟨fun h s t hst ↦ ?_, fun h s t hst ↦ ?_⟩
  · simpa [Prod.Lex.toLex_lt_toLex] using h hst
  · simpa [Prod.Lex.toLex_lt_toLex] using h hst

/-- A lexicographically strictly increasing row map is injective. -/
theorem IsLexRowStrictMono.injective {m k n : ℕ} {row : Fin m → Fin k × Fin n}
    (h : IsLexRowStrictMono row) : Function.Injective row :=
  Function.Injective.of_comp ((isLexRowStrictMono_iff_strictMono_toLex row).1 h).injective

/-- A lexicographically strictly increasing row map has monotone block index. -/
theorem IsLexRowStrictMono.fst_mono {m k n : ℕ} {row : Fin m → Fin k × Fin n}
    (h : IsLexRowStrictMono row) : Monotone (fun s ↦ (row s).1) := by
  intro s t hst
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · rcases h hlt with h1 | ⟨h1, _⟩
    · exact h1.le
    · exact h1.le

end RowOrder

/-! ### 2. Cascading matrix `M_k` and common-root kernel vector -/

section CascadingMatrix

/-- The `(k * n) × (d + k)` cascading matrix `M_k` formed from coefficients
`a : Fin n × Fin (d + 1) → R` of `n` univariate polynomials of degree at most `d`, with row block
`r : Fin k` shifted right by `r` columns. -/
def cascadingMatrix (R : Type*) [Semiring R] (k n d : ℕ)
    (a : Fin n × Fin (d + 1) → R) : Matrix (Fin k × Fin n) (Fin (d + k)) R :=
  Matrix.of fun (r, i) c ↦
    if h : r.1 ≤ c.1 ∧ c.1 - r.1 ≤ d then
      a (i, ⟨c.1 - r.1, Nat.lt_succ_of_le h.2⟩)
    else 0

theorem cascadingMatrix_def (R : Type*) [Semiring R] (k n d : ℕ)
    (a : Fin n × Fin (d + 1) → R) :
    cascadingMatrix R k n d a =
      Matrix.of fun (r, i) c ↦
        if h : r.1 ≤ c.1 ∧ c.1 - r.1 ≤ d then
          a (i, ⟨c.1 - r.1, Nat.lt_succ_of_le h.2⟩)
        else 0 :=
  rfl

@[simp]
theorem cascadingMatrix_apply (R : Type*) [Semiring R] (k n d : ℕ)
    (a : Fin n × Fin (d + 1) → R) (r : Fin k) (i : Fin n) (c : Fin (d + k)) :
    cascadingMatrix R k n d a (r, i) c =
      if h : r.1 ≤ c.1 ∧ c.1 - r.1 ≤ d then
        a (i, ⟨c.1 - r.1, Nat.lt_succ_of_le h.2⟩)
      else 0 :=
  rfl

/-- An entry of `cascadingMatrix` inside the shifted band `r ≤ c ≤ r + d`. -/
theorem cascadingMatrix_apply_of_mem {R : Type*} [Semiring R] {k n d : ℕ}
    (a : Fin n × Fin (d + 1) → R) {r : Fin k} (i : Fin n) {c : Fin (d + k)}
    (hr : r.1 ≤ c.1) (hd : c.1 - r.1 ≤ d) :
    cascadingMatrix R k n d a (r, i) c = a (i, ⟨c.1 - r.1, Nat.lt_succ_of_le hd⟩) := by
  simp [hr, hd]

/-- An entry of `cascadingMatrix` strictly left of the shifted band (`c < r`) is zero. -/
theorem cascadingMatrix_apply_of_lt {R : Type*} [Semiring R] {k n d : ℕ}
    (a : Fin n × Fin (d + 1) → R) {r : Fin k} (i : Fin n) {c : Fin (d + k)}
    (hc : c.1 < r.1) :
    cascadingMatrix R k n d a (r, i) c = 0 := by
  simp [not_le.2 hc]

/-- An entry of `cascadingMatrix` strictly right of the shifted band (`d < c - r`) is zero. -/
theorem cascadingMatrix_apply_of_gt {R : Type*} [Semiring R] {k n d : ℕ}
    (a : Fin n × Fin (d + 1) → R) {r : Fin k} (i : Fin n) {c : Fin (d + k)}
    (hd : d < c.1 - r.1) :
    cascadingMatrix R k n d a (r, i) c = 0 := by
  simp [not_le.2 hd]

/-- The generic `(k * n) × (d + k)` cascading matrix `M_k` over the polynomial ring
`MvPolynomial (Fin n × Fin (d + 1)) K`. -/
noncomputable def genericCascadingMatrix (K : Type*) [CommSemiring K] (k n d : ℕ) :
    Matrix (Fin k × Fin n) (Fin (d + k)) (MvPolynomial (Fin n × Fin (d + 1)) K) :=
  cascadingMatrix (MvPolynomial (Fin n × Fin (d + 1)) K) k n d MvPolynomial.X

theorem genericCascadingMatrix_def (K : Type*) [CommSemiring K] (k n d : ℕ) :
    genericCascadingMatrix K k n d =
      cascadingMatrix (MvPolynomial (Fin n × Fin (d + 1)) K) k n d MvPolynomial.X :=
  rfl

@[simp]
theorem genericCascadingMatrix_apply (K : Type*) [CommSemiring K] (k n d : ℕ)
    (r : Fin k) (i : Fin n) (c : Fin (d + k)) :
    genericCascadingMatrix K k n d (r, i) c =
      if h : r.1 ≤ c.1 ∧ c.1 - r.1 ≤ d then
        MvPolynomial.X (i, ⟨c.1 - r.1, Nat.lt_succ_of_le h.2⟩)
      else 0 :=
  rfl

/-- An entry of `genericCascadingMatrix` inside the shifted band `r ≤ c ≤ r + d`. -/
theorem genericCascadingMatrix_apply_of_mem {K : Type*} [CommSemiring K] {k n d : ℕ}
    {r : Fin k} (i : Fin n) {c : Fin (d + k)} (hr : r.1 ≤ c.1) (hd : c.1 - r.1 ≤ d) :
    genericCascadingMatrix K k n d (r, i) c =
      MvPolynomial.X (i, ⟨c.1 - r.1, Nat.lt_succ_of_le hd⟩) :=
  cascadingMatrix_apply_of_mem MvPolynomial.X i hr hd

/-- Over a nontrivial coefficient ring, an entry of `genericCascadingMatrix` is nonzero if and
only if it lies in the shifted band `r ≤ c ≤ r + d`. -/
theorem genericCascadingMatrix_ne_zero_iff {K : Type*} [CommSemiring K] [Nontrivial K]
    {k n d : ℕ} {r : Fin k} {i : Fin n} {c : Fin (d + k)} :
    genericCascadingMatrix K k n d (r, i) c ≠ 0 ↔ r.1 ≤ c.1 ∧ c.1 - r.1 ≤ d := by
  rw [genericCascadingMatrix_apply]
  split_ifs with h
  · exact iff_of_true (MvPolynomial.X_ne_zero _) h
  · exact iff_of_false (not_not.2 rfl) h

/-- The column vector `[x^(m - 1), x^(m - 2), ..., 1]^t` of descending powers of `x`. -/
def powerVec (R : Type*) [Semiring R] (m : ℕ) (x : R) : Fin m → R :=
  fun c ↦ x ^ (m - 1 - c.1)

theorem powerVec_def (R : Type*) [Semiring R] (m : ℕ) (x : R) :
    powerVec R m x = fun c ↦ x ^ (m - 1 - c.1) :=
  rfl

@[simp]
theorem powerVec_apply (R : Type*) [Semiring R] (m : ℕ) (x : R) (c : Fin m) :
    powerVec R m x c = x ^ (m - 1 - c.1) :=
  rfl

/-- For `1 ≤ m` over a nontrivial semiring, `powerVec R m x` is nonzero because its last entry is
`x ^ 0 = 1`. -/
theorem powerVec_ne_zero {R : Type*} [Semiring R] [Nontrivial R] {m : ℕ} (hm : 1 ≤ m) (x : R) :
    powerVec R m x ≠ 0 := by
  intro h
  have hlast := congr_fun h ⟨m - 1, by omega⟩
  simp at hlast

/-- If `x` is a common root of the `n` polynomials `∑ j, a (i, j) * x^(d - j) = 0`, then
`[x^(d + k - 1), ..., 1]^t` lies in the right kernel of `M_k`. -/
theorem cascadingMatrix_mulVec_powerVec_eq_zero {R : Type*} [Semiring R] {k n d : ℕ}
    (a : Fin n × Fin (d + 1) → R) (x : R)
    (hx : ∀ i : Fin n, ∑ j : Fin (d + 1), a (i, j) * x ^ (d - j.1) = 0) :
    cascadingMatrix R k n d a *ᵥ powerVec R (d + k) x = 0 := by
  ext ⟨r, i⟩
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, cascadingMatrix_apply, powerVec_apply]
  have hsum :
      (∑ c : Fin (d + k),
        (if h : r.1 ≤ c.1 ∧ c.1 - r.1 ≤ d then
          a (i, ⟨c.1 - r.1, Nat.lt_succ_of_le h.2⟩)
        else 0) * x ^ (d + k - 1 - c.1)) =
      ∑ j : Fin (d + 1), a (i, j) * x ^ (d + k - 1 - (r.1 + j.1)) := by
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun c : Fin (d + k) ↦ r.1 ≤ c.1 ∧ c.1 - r.1 ≤ d) Finset.univ)
      (fun c _ hc ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        rw [dite_eq_right fun h' ↦ absurd h' hc, zero_mul])]
    refine Finset.sum_bij
      (fun c hc ↦ (⟨c.1 - r.1, Nat.lt_succ_of_le (Finset.mem_filter.1 hc).2.2⟩ : Fin (d + 1)))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro c₁ hc₁ c₂ hc₂ hceq
      have h1 := (Finset.mem_filter.1 hc₁).2.1
      have h2 := (Finset.mem_filter.1 hc₂).2.1
      have hval : c₁.1 - r.1 = c₂.1 - r.1 := congrArg Fin.val hceq
      exact Fin.ext (by omega)
    · intro j _
      have hr_lt : r.1 < k := r.2
      have hj_lt : j.1 < d + 1 := j.2
      let c : Fin (d + k) := ⟨r.1 + j.1, by omega⟩
      refine ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp [c]; omega, by dsimp [c]; omega⟩,
        Fin.ext (by simp [c])⟩
    · intro c hc
      have h := (Finset.mem_filter.1 hc).2
      split_ifs
      dsimp only
      congr 2
      omega
  rw [hsum]
  have hfactor :
      (∑ j : Fin (d + 1), a (i, j) * x ^ (d + k - 1 - (r.1 + j.1))) =
      (∑ j : Fin (d + 1), a (i, j) * x ^ (d - j.1)) * x ^ (k - 1 - r.1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : d + k - 1 - (r.1 + j.1) = (d - j.1) + (k - 1 - r.1) := by omega
    rw [hexp, pow_add, mul_assoc]
  rw [hfactor, hx i, zero_mul]

end CascadingMatrix

/-! ### 3. Step weights, cascading weights, and weight-refined monomial order -/

section WeightOrder

/-- The positive step increment `x_{i, l}` (`l ∈ {1, ..., d}`, `i : Fin n`), strictly increasing in
`l` and strictly decreasing in `i.1`. -/
def stepWeight (n : ℕ) (i : Fin n) (l : ℕ) : ℕ :=
  (l - 1) * n + (n - i.1)

/-- Every step weight is at least `1`. -/
theorem one_le_stepWeight (n : ℕ) (i : Fin n) (l : ℕ) : 1 ≤ stepWeight n i l := by
  rw [stepWeight]
  omega

/-- Strictly larger column step `l₁ < l₂` (with `1 ≤ l₁`) gives strictly larger `stepWeight`,
regardless of row index `i`. -/
theorem stepWeight_lt_of_lt {n : ℕ} {i₁ i₂ : Fin n} {l₁ l₂ : ℕ}
    (hl₁ : 1 ≤ l₁) (hl : l₁ < l₂) :
    stepWeight n i₁ l₁ < stepWeight n i₂ l₂ := by
  rw [stepWeight, stepWeight]
  have h1 : (l₁ - 1) * n + (n - i₁.1) ≤ l₁ * n := by
    have : l₁ * n = (l₁ - 1) * n + n := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    omega
  have h2 : l₁ * n ≤ (l₂ - 1) * n := Nat.mul_le_mul_right n (by omega)
  omega

/-- Within the same column step `l`, smaller row index `i₂.1 < i₁.1` gives strictly larger
`stepWeight`. -/
theorem stepWeight_lt_of_eq_of_gt {n : ℕ} {i₁ i₂ : Fin n} {l : ℕ} (hi : i₂.1 < i₁.1) :
    stepWeight n i₁ l < stepWeight n i₂ l := by
  rw [stepWeight, stepWeight]
  omega

/-- Combined monotonicity of `stepWeight`: if `1 ≤ l₁ ≤ l₂` and either `l₁ < l₂` or
`i₂.1 < i₁.1`, then `stepWeight n i₁ l₁ < stepWeight n i₂ l₂`. -/
theorem stepWeight_lt_of_le_of_lt {n : ℕ} {i₁ i₂ : Fin n} {l₁ l₂ : ℕ}
    (hl₁ : 1 ≤ l₁) (hl : l₁ ≤ l₂) (hne : l₁ < l₂ ∨ i₂.1 < i₁.1) :
    stepWeight n i₁ l₁ < stepWeight n i₂ l₂ := by
  rcases hne with hlt | hgt
  · exact stepWeight_lt_of_lt hl₁ hlt
  · rcases eq_or_lt_of_le hl with rfl | hlt
    · exact stepWeight_lt_of_eq_of_gt hgt
    · exact stepWeight_lt_of_lt hl₁ hlt

/-- Variable weight `w_{i, j} = 1 + ∑_{l = j + 1}^{d} stepWeight n i l` on
`Fin n × Fin (d + 1)`. -/
def cascadingWeight (n d : ℕ) (ij : Fin n × Fin (d + 1)) : ℕ :=
  1 + ∑ l ∈ Finset.Ioc ij.2.1 d, stepWeight n ij.1 l

/-- Every variable weight in `cascadingWeight` is at least `1`. -/
theorem one_le_cascadingWeight (n d : ℕ) (ij : Fin n × Fin (d + 1)) :
    1 ≤ cascadingWeight n d ij :=
  Nat.le_add_right 1 _

/-- Splitting `cascadingWeight` along an intermediate column index `a ≤ b ≤ d`. -/
theorem cascadingWeight_eq_add_sum (n d : ℕ) (i : Fin n) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ d) (ha : a < d + 1) (hb' : b < d + 1) :
    cascadingWeight n d (i, ⟨a, ha⟩) =
      cascadingWeight n d (i, ⟨b, hb'⟩) + ∑ l ∈ Finset.Ioc a b, stepWeight n i l := by
  simp only [cascadingWeight]
  have hunion : Finset.Ioc a b ∪ Finset.Ioc b d = Finset.Ioc a d :=
    Finset.Ioc_union_Ioc_eq_Ioc hab hb
  have hdisj : Disjoint (Finset.Ioc a b) (Finset.Ioc b d) :=
    Finset.disjoint_left.2 fun x hx1 hx2 ↦ by
      simp only [Finset.mem_Ioc] at hx1 hx2
      omega
  rw [← hunion, Finset.sum_union hdisj]
  omega

/-- The weight-refined monomial order on `Fin n × Fin (d + 1)` refining `cascadingWeight n d`
by `degLex` (via lexicographic variable order on `Fin n ×ₗ Fin (d + 1)`). -/
noncomputable def cascadingMonomialOrder (n d : ℕ) : MonomialOrder (Fin n × Fin (d + 1)) :=
  ((MonomialOrder.degLex (σ := Fin n ×ₗ Fin (d + 1))).comapEquiv toLex).weightRefinement
    (cascadingWeight n d)

/-- Strict comparison in `cascadingMonomialOrder n d`. -/
theorem cascadingMonomialOrder_lt_iff (n d : ℕ) {a b : (Fin n × Fin (d + 1)) →₀ ℕ} :
    a ≺[cascadingMonomialOrder n d] b ↔
      Finsupp.weight (cascadingWeight n d) a < Finsupp.weight (cascadingWeight n d) b ∨
        (Finsupp.weight (cascadingWeight n d) a = Finsupp.weight (cascadingWeight n d) b ∧
          a.mapDomain toLex ≺[MonomialOrder.degLex] b.mapDomain toLex) := by
  rw [cascadingMonomialOrder, MonomialOrder.weightRefinement_lt_iff,
    MonomialOrder.comapEquiv_lt_iff]

/-- Weak comparison in `cascadingMonomialOrder n d`. -/
theorem cascadingMonomialOrder_le_iff (n d : ℕ) {a b : (Fin n × Fin (d + 1)) →₀ ℕ} :
    a ≼[cascadingMonomialOrder n d] b ↔
      Finsupp.weight (cascadingWeight n d) a < Finsupp.weight (cascadingWeight n d) b ∨
        (Finsupp.weight (cascadingWeight n d) a = Finsupp.weight (cascadingWeight n d) b ∧
          a.mapDomain toLex ≼[MonomialOrder.degLex] b.mapDomain toLex) := by
  rw [cascadingMonomialOrder, MonomialOrder.weightRefinement_le_iff,
    MonomialOrder.comapEquiv_le_iff]

/-- `cascadingMonomialOrder n d` is a positive-integer weighted degree ordering witnessed by
`cascadingWeight n d`. -/
theorem isWeightedDegreeOrder_cascadingMonomialOrder (n d : ℕ) :
    IsWeightedDegreeOrder (cascadingMonomialOrder n d).toLT := by
  refine ⟨fun ij ↦ (cascadingWeight n d ij : ℤ),
    fun ij ↦ Int.natCast_pos.2 (one_le_cascadingWeight n d ij), fun a b hab ↦ ?_⟩
  have hnat : Finsupp.weight (cascadingWeight n d) a < Finsupp.weight (cascadingWeight n d) b := by
    have hcast (x : (Fin n × Fin (d + 1)) →₀ ℕ) :
        Finsupp.weight (fun ij ↦ (cascadingWeight n d ij : ℤ)) x =
          (Finsupp.weight (cascadingWeight n d) x : ℤ) := by
      simp [Finsupp.weight_apply, Finsupp.sum]
    exact Int.ofNat_lt.1 (by rwa [← hcast a, ← hcast b])
  exact (cascadingMonomialOrder_lt_iff n d).2 (Or.inl hnat)

end WeightOrder

/-! ### 4. Diagonal dominance and leading term of minors (`\label{prop:ltdiag}`) -/

section MinorLeadingTerm

private def inBand {m k n d : ℕ} (row : Fin m → Fin k × Fin n)
    (col : Fin m → Fin (d + k)) (s t : Fin m) : Prop :=
  (row s).1.1 ≤ (col t).1 ∧ (col t).1 - (row s).1.1 ≤ d

private def bandVar {m k n d : ℕ} (row : Fin m → Fin k × Fin n)
    (col : Fin m → Fin (d + k)) {s t : Fin m} (h : inBand row col s t) :
    Fin n × Fin (d + 1) :=
  ((row s).2, ⟨(col t).1 - (row s).1.1, Nat.lt_succ_of_le h.2⟩)

private lemma inBand_swap_left {m k n d : ℕ} {row : Fin m → Fin k × Fin n}
    {col : Fin m → Fin (d + k)} (hrow : IsLexRowStrictMono row) (hcol : StrictMono col)
    {s₁ s₂ t₁ t₂ : Fin m} (hs : s₁ < s₂) (ht : t₁ < t₂)
    (h12 : inBand row col s₁ t₂) (h21 : inBand row col s₂ t₁) :
    inBand row col s₁ t₁ := by
  have hr : (row s₁).1.1 ≤ (row s₂).1.1 := hrow.fst_mono hs.le
  have hc : (col t₁).1 < (col t₂).1 := hcol ht
  exact ⟨le_trans hr h21.1, le_trans (by omega) h12.2⟩

private lemma inBand_swap_right {m k n d : ℕ} {row : Fin m → Fin k × Fin n}
    {col : Fin m → Fin (d + k)} (hrow : IsLexRowStrictMono row) (hcol : StrictMono col)
    {s₁ s₂ t₁ t₂ : Fin m} (hs : s₁ < s₂) (ht : t₁ < t₂)
    (h12 : inBand row col s₁ t₂) (h21 : inBand row col s₂ t₁) :
    inBand row col s₂ t₂ := by
  have hr : (row s₁).1.1 ≤ (row s₂).1.1 := hrow.fst_mono hs.le
  have hc : (col t₁).1 < (col t₂).1 := hcol ht
  exact ⟨le_trans h21.1 hc.le, le_trans (by omega) h12.2⟩

private lemma cascadingWeight_swap_lt {m k n d : ℕ} {row : Fin m → Fin k × Fin n}
    {col : Fin m → Fin (d + k)} (hrow : IsLexRowStrictMono row) (hcol : StrictMono col)
    {s₁ s₂ t₁ t₂ : Fin m} (hs : s₁ < s₂) (ht : t₁ < t₂)
    (h12 : inBand row col s₁ t₂) (h21 : inBand row col s₂ t₁) :
    cascadingWeight n d (bandVar row col h12) + cascadingWeight n d (bandVar row col h21) <
      cascadingWeight n d (bandVar row col (inBand_swap_left hrow hcol hs ht h12 h21)) +
        cascadingWeight n d (bandVar row col (inBand_swap_right hrow hcol hs ht h12 h21)) := by
  have h11 := inBand_swap_left hrow hcol hs ht h12 h21
  have h22 := inBand_swap_right hrow hcol hs ht h12 h21
  have hr_cases : (row s₁).1.1 < (row s₂).1.1 ∨
      ((row s₁).1.1 = (row s₂).1.1 ∧ (row s₁).2.1 < (row s₂).2.1) := by
    rcases hrow hs with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨congrArg Fin.val h1, h2⟩
  have hr : (row s₁).1.1 ≤ (row s₂).1.1 := hrow.fst_mono hs.le
  have hc : (col t₁).1 < (col t₂).1 := hcol ht
  have hw1 : cascadingWeight n d (bandVar row col h11) =
      cascadingWeight n d (bandVar row col h12) +
        ∑ l ∈ Finset.Ioc ((col t₁).1 - (row s₁).1.1) ((col t₂).1 - (row s₁).1.1),
          stepWeight n (row s₁).2 l :=
    cascadingWeight_eq_add_sum n d (row s₁).2 (by omega) h12.2
      (Nat.lt_succ_of_le h11.2) (Nat.lt_succ_of_le h12.2)
  have hw2 : cascadingWeight n d (bandVar row col h21) =
      cascadingWeight n d (bandVar row col h22) +
        ∑ l ∈ Finset.Ioc ((col t₁).1 - (row s₂).1.1) ((col t₂).1 - (row s₂).1.1),
          stepWeight n (row s₂).2 l :=
    cascadingWeight_eq_add_sum n d (row s₂).2 (by omega) h22.2
      (Nat.lt_succ_of_le h21.2) (Nat.lt_succ_of_le h22.2)
  have hshift :
      (∑ l ∈ Finset.Ioc ((col t₁).1 - (row s₁).1.1) ((col t₂).1 - (row s₁).1.1),
        stepWeight n (row s₁).2 l) =
      ∑ u ∈ Finset.Ioc ((col t₁).1 - (row s₂).1.1) ((col t₂).1 - (row s₂).1.1),
        stepWeight n (row s₁).2 (u + ((row s₂).1.1 - (row s₁).1.1)) := by
    symm
    refine Finset.sum_bij (fun u _ ↦ u + ((row s₂).1.1 - (row s₁).1.1)) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_Ioc] at hu ⊢
      have h21_1 := h21.1
      omega
    · intro u₁ _ u₂ _ hu
      exact add_right_cancel hu
    · intro v hv
      simp only [Finset.mem_Ioc] at hv ⊢
      have h21_1 := h21.1
      refine ⟨v - ((row s₂).1.1 - (row s₁).1.1), ⟨by omega, by omega⟩, by omega⟩
    · intro _ _
      rfl
  have hne : (Finset.Ioc ((col t₁).1 - (row s₂).1.1) ((col t₂).1 - (row s₂).1.1)).Nonempty := by
    refine ⟨(col t₁).1 - (row s₂).1.1 + 1, Finset.mem_Ioc.2 ?_⟩
    have h21_1 := h21.1
    omega
  have hsum_lt :
      (∑ u ∈ Finset.Ioc ((col t₁).1 - (row s₂).1.1) ((col t₂).1 - (row s₂).1.1),
        stepWeight n (row s₂).2 u) <
      ∑ u ∈ Finset.Ioc ((col t₁).1 - (row s₂).1.1) ((col t₂).1 - (row s₂).1.1),
        stepWeight n (row s₁).2 (u + ((row s₂).1.1 - (row s₁).1.1)) := by
    refine Finset.sum_lt_sum_of_nonempty hne fun u hu ↦ ?_
    rw [Finset.mem_Ioc] at hu
    have hne_step : u < u + ((row s₂).1.1 - (row s₁).1.1) ∨ (row s₁).2.1 < (row s₂).2.1 := by
      rcases hr_cases with hlt | ⟨_, hgt⟩
      · exact Or.inl (by omega)
      · exact Or.inr hgt
    exact stepWeight_lt_of_le_of_lt (by omega) (by omega) hne_step
  omega

private def invSet {m : ℕ} (σ : Equiv.Perm (Fin m)) : Finset (Fin m × Fin m) :=
  (Finset.univ ×ˢ Finset.univ).filter fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ σ p.2 < σ p.1

private lemma exists_inversion_of_ne_one {m : ℕ} {σ : Equiv.Perm (Fin m)} (hσ : σ ≠ 1) :
    ∃ s₁ s₂ : Fin m, s₁ < s₂ ∧ σ s₂ < σ s₁ := by
  by_contra! hmono
  have hstrict : StrictMono σ :=
    fun a b hab ↦ lt_of_le_of_ne (hmono a b hab) (σ.injective.ne hab.ne)
  apply hσ
  ext x
  have hle1 : ∀ y : Fin m, y ≤ σ y := hstrict.id_le
  have hstrict_symm : StrictMono σ.symm := fun a b hab ↦ by
    by_contra! hba
    exact hab.not_ge (by simpa using hstrict.monotone hba)
  have hle2 : σ x ≤ σ.symm (σ x) := hstrict_symm.id_le (σ x)
  simp only [Equiv.symm_apply_apply] at hle2
  exact le_antisymm hle2 (hle1 x)

private def swapInvMap {m : ℕ} (s₁ s₂ : Fin m) (p : Fin m × Fin m) : Fin m × Fin m :=
  if (p.1 = s₁ ∨ p.1 = s₂) ∧ s₂ < p.2 then (Equiv.swap s₁ s₂ p.1, p.2)
  else if p.1 < s₁ ∧ (p.2 = s₁ ∨ p.2 = s₂) then (p.1, Equiv.swap s₁ s₂ p.2)
  else p

private lemma swapInvMap_of_left {m : ℕ} {s₁ s₂ : Fin m} {p : Fin m × Fin m}
    (h : (p.1 = s₁ ∨ p.1 = s₂) ∧ s₂ < p.2) :
    swapInvMap s₁ s₂ p = (Equiv.swap s₁ s₂ p.1, p.2) := by
  simp [swapInvMap, h]

private lemma swapInvMap_of_right {m : ℕ} {s₁ s₂ : Fin m} {p : Fin m × Fin m}
    (hs : s₁ < s₂) (h : p.1 < s₁ ∧ (p.2 = s₁ ∨ p.2 = s₂)) :
    swapInvMap s₁ s₂ p = (p.1, Equiv.swap s₁ s₂ p.2) := by
  have hnot1 : ¬ ((p.1 = s₁ ∨ p.1 = s₂) ∧ s₂ < p.2) := by
    rintro ⟨hp1 | hp1, _⟩ <;> omega
  simp [swapInvMap, hnot1, h]

private lemma swapInvMap_of_other {m : ℕ} {s₁ s₂ : Fin m} {p : Fin m × Fin m}
    (h1 : ¬ ((p.1 = s₁ ∨ p.1 = s₂) ∧ s₂ < p.2))
    (h2 : ¬ (p.1 < s₁ ∧ (p.2 = s₁ ∨ p.2 = s₂))) :
    swapInvMap s₁ s₂ p = p := by
  simp [swapInvMap, h1, h2]

private lemma swapInvMap_involutive {m : ℕ} {s₁ s₂ : Fin m} (hs : s₁ < s₂) :
    Function.Involutive (swapInvMap s₁ s₂) := by
  intro p
  by_cases h1 : (p.1 = s₁ ∨ p.1 = s₂) ∧ s₂ < p.2
  · rw [swapInvMap_of_left h1]
    have h1' : ((Equiv.swap s₁ s₂ p.1 = s₁ ∨ Equiv.swap s₁ s₂ p.1 = s₂) ∧ s₂ < p.2) := by
      rcases h1 with ⟨hp1 | hp1, hp2⟩
      · exact ⟨Or.inr (by simp [hp1]), hp2⟩
      · exact ⟨Or.inl (by simp [hp1]), hp2⟩
    rw [swapInvMap_of_left h1', Equiv.swap_apply_self]
  · by_cases h2 : p.1 < s₁ ∧ (p.2 = s₁ ∨ p.2 = s₂)
    · rw [swapInvMap_of_right hs h2]
      have h2' : p.1 < s₁ ∧ (Equiv.swap s₁ s₂ p.2 = s₁ ∨ Equiv.swap s₁ s₂ p.2 = s₂) := by
        rcases h2 with ⟨hp1, hp2 | hp2⟩
        · exact ⟨hp1, Or.inr (by simp [hp2])⟩
        · exact ⟨hp1, Or.inl (by simp [hp2])⟩
      rw [swapInvMap_of_right hs h2', Equiv.swap_apply_self]
    · rw [swapInvMap_of_other h1 h2, swapInvMap_of_other h1 h2]

private lemma invSet_mul_swap_card_lt {m : ℕ} {σ : Equiv.Perm (Fin m)} {s₁ s₂ : Fin m}
    (hs : s₁ < s₂) (hinv : σ s₂ < σ s₁) :
    (invSet (σ * Equiv.swap s₁ s₂)).card < (invSet σ).card := by
  let τ := σ * Equiv.swap s₁ s₂
  have hτ_not_inv : ¬ (τ s₂ < τ s₁) := by
    have hτ1 : τ s₁ = σ s₂ := by simp [τ]
    have hτ2 : τ s₂ = σ s₁ := by simp [τ]
    rw [hτ1, hτ2]
    exact not_lt_of_gt hinv
  have hmem : ∀ p ∈ invSet τ, swapInvMap s₁ s₂ p ∈ (invSet σ).erase (s₁, s₂) := by
    intro p hp
    simp only [invSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    have hne_pair : swapInvMap s₁ s₂ p ≠ (s₁, s₂) := by
      intro hpeq
      have h1_not : ¬ (((s₁, s₂).1 = s₁ ∨ (s₁, s₂).1 = s₂) ∧ s₂ < (s₁, s₂).2) := by simp
      have h2_not : ¬ ((s₁, s₂).1 < s₁ ∧ ((s₁, s₂).2 = s₁ ∨ (s₁, s₂).2 = s₂)) := by simp
      have hp_eq : p = (s₁, s₂) := by
        have := congrArg (swapInvMap s₁ s₂) hpeq
        rwa [swapInvMap_involutive hs, swapInvMap_of_other h1_not h2_not] at this
      rw [hp_eq] at hp
      exact hτ_not_inv hp.2
    refine Finset.mem_erase.2 ⟨hne_pair, ?_⟩
    simp only [invSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    by_cases h1 : (p.1 = s₁ ∨ p.1 = s₂) ∧ s₂ < p.2
    · rw [swapInvMap_of_left h1]
      have hτ2 : τ p.2 = σ p.2 := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (by omega : p.2 ≠ s₁) (by omega : p.2 ≠ s₂)]
      rcases h1 with ⟨hp1 | hp1, hp2⟩
      · have hτ1 : τ p.1 = σ s₂ := by simp [τ, hp1]
        rw [hp1, Equiv.swap_apply_left]
        refine ⟨hp2, ?_⟩
        rw [← hτ1, ← hτ2]
        exact hp.2
      · have hτ1 : τ p.1 = σ s₁ := by simp [τ, hp1]
        rw [hp1, Equiv.swap_apply_right]
        refine ⟨lt_trans hs hp2, ?_⟩
        rw [← hτ1, ← hτ2]
        exact hp.2
    · by_cases h2 : p.1 < s₁ ∧ (p.2 = s₁ ∨ p.2 = s₂)
      · rw [swapInvMap_of_right hs h2]
        have hτ1 : τ p.1 = σ p.1 := by
          simp [τ, Equiv.swap_apply_of_ne_of_ne (by omega : p.1 ≠ s₁) (by omega : p.1 ≠ s₂)]
        rcases h2 with ⟨hp1, hp2 | hp2⟩
        · have hτ2 : τ p.2 = σ s₂ := by simp [τ, hp2]
          rw [hp2, Equiv.swap_apply_left]
          refine ⟨lt_trans hp1 hs, ?_⟩
          rw [← hτ1, ← hτ2]
          exact hp.2
        · have hτ2 : τ p.2 = σ s₁ := by simp [τ, hp2]
          rw [hp2, Equiv.swap_apply_right]
          refine ⟨hp1, ?_⟩
          rw [← hτ1, ← hτ2]
          exact hp.2
      · rw [swapInvMap_of_other h1 h2]
        refine ⟨hp.1, ?_⟩
        have hp_ne : p ≠ (s₁, s₂) := by
          rintro rfl
          exact hτ_not_inv hp.2
        by_cases hp1_eq : p.1 = s₁
        · have hp2_lt : p.2 < s₂ := by
            have : ¬ s₂ < p.2 := fun hgt ↦ h1 ⟨Or.inl hp1_eq, hgt⟩
            have : p.2 ≠ s₂ := fun heq ↦ hp_ne (Prod.ext hp1_eq heq)
            omega
          have hτ1 : τ p.1 = σ s₂ := by simp [τ, hp1_eq]
          have hτ2 : τ p.2 = σ p.2 := by
            simp [τ, Equiv.swap_apply_of_ne_of_ne (by omega : p.2 ≠ s₁) (by omega : p.2 ≠ s₂)]
          rw [hp1_eq]
          rw [hτ1, hτ2] at hp
          exact lt_trans hp.2 hinv
        · by_cases hp2_eq : p.2 = s₂
          · have hs1_lt : s₁ < p.1 := by
              have : ¬ p.1 < s₁ := fun hlt ↦ h2 ⟨hlt, Or.inr hp2_eq⟩
              omega
            have hτ1 : τ p.1 = σ p.1 := by
              simp [τ, Equiv.swap_apply_of_ne_of_ne (by omega : p.1 ≠ s₁) (by omega : p.1 ≠ s₂)]
            have hτ2 : τ p.2 = σ s₁ := by simp [τ, hp2_eq]
            rw [hp2_eq]
            rw [hτ1, hτ2] at hp
            exact lt_trans hinv hp.2
          · have hp1_ne2 : p.1 ≠ s₂ := fun h_eq ↦ h1 ⟨Or.inr h_eq, h_eq ▸ hp.1⟩
            have hp2_ne1 : p.2 ≠ s₁ := fun h_eq ↦ h2 ⟨h_eq ▸ hp.1, Or.inl h_eq⟩
            have hτ1 : τ p.1 = σ p.1 := by
              simp [τ, Equiv.swap_apply_of_ne_of_ne hp1_eq hp1_ne2]
            have hτ2 : τ p.2 = σ p.2 := by
              simp [τ, Equiv.swap_apply_of_ne_of_ne hp2_ne1 hp2_eq]
            rw [hτ1, hτ2] at hp
            exact hp.2
  have hs_mem : (s₁, s₂) ∈ invSet σ := by
    simp [invSet, hs, hinv]
  calc
    (invSet τ).card ≤ ((invSet σ).erase (s₁, s₂)).card :=
      Finset.card_le_card_of_injOn (swapInvMap s₁ s₂) hmem
        (fun _ _ _ _ h ↦ (swapInvMap_involutive hs).injective h)
    _ < (invSet σ).card := Finset.card_erase_lt_of_mem hs_mem

private lemma diag_dominance_aux {m k n d : ℕ} {row : Fin m → Fin k × Fin n}
    {col : Fin m → Fin (d + k)} (hrow : IsLexRowStrictMono row) (hcol : StrictMono col) :
    ∀ nInv : ℕ, ∀ σ : Equiv.Perm (Fin m), (invSet σ).card = nInv → σ ≠ 1 →
      (hσ : ∀ s, inBand row col s (σ s)) →
      ∃ hid : ∀ s, inBand row col s s,
        ∑ s : Fin m, cascadingWeight n d (bandVar row col (hσ s)) <
          ∑ s : Fin m, cascadingWeight n d (bandVar row col (hid s)) := by
  intro nInv
  induction nInv using Nat.strong_induction_on with
  | ind nInv ih =>
    intro σ hcard hne hσ
    obtain ⟨s₁, s₂, hs, hinv⟩ := exists_inversion_of_ne_one hne
    let σ' := σ * Equiv.swap s₁ s₂
    have hσ'1 : σ' s₁ = σ s₂ := by simp [σ']
    have hσ'2 : σ' s₂ = σ s₁ := by simp [σ']
    have h12 : inBand row col s₁ (σ s₁) := hσ s₁
    have h21 : inBand row col s₂ (σ s₂) := hσ s₂
    have h11 : inBand row col s₁ (σ' s₁) := by
      rw [hσ'1]
      exact inBand_swap_left hrow hcol hs hinv h12 h21
    have h22 : inBand row col s₂ (σ' s₂) := by
      rw [hσ'2]
      exact inBand_swap_right hrow hcol hs hinv h12 h21
    have hσ' : ∀ s, inBand row col s (σ' s) := by
      intro s
      by_cases hs1 : s = s₁
      · subst hs1; exact h11
      · by_cases hs2 : s = s₂
        · subst hs2; exact h22
        · have hfix : σ' s = σ s := by simp [σ', Equiv.swap_apply_of_ne_of_ne hs1 hs2]
          rw [hfix]
          exact hσ s
    have hpair :
        cascadingWeight n d (bandVar row col (hσ s₁)) +
          cascadingWeight n d (bandVar row col (hσ s₂)) <
        cascadingWeight n d (bandVar row col (hσ' s₁)) +
          cascadingWeight n d (bandVar row col (hσ' s₂)) := by
      have hswap := cascadingWeight_swap_lt hrow hcol hs hinv h12 h21
      have hw1 : bandVar row col (hσ' s₁) =
          bandVar row col (inBand_swap_left hrow hcol hs hinv h12 h21) := by
        simp [bandVar, hσ'1]
      have hw2 : bandVar row col (hσ' s₂) =
          bandVar row col (inBand_swap_right hrow hcol hs hinv h12 h21) := by
        simp [bandVar, hσ'2]
      rwa [hw1, hw2]
    have hsum_step :
        ∑ s : Fin m, cascadingWeight n d (bandVar row col (hσ s)) <
          ∑ s : Fin m, cascadingWeight n d (bandVar row col (hσ' s)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ s₁)]
      have hs2_mem : s₂ ∈ (Finset.univ : Finset (Fin m)).erase s₁ :=
        Finset.mem_erase.2 ⟨hs.ne', Finset.mem_univ s₂⟩
      rw [← Finset.add_sum_erase _ _ hs2_mem, ← Finset.add_sum_erase _ _ hs2_mem]
      have hrest :
          ∑ s ∈ ((Finset.univ : Finset (Fin m)).erase s₁).erase s₂,
            cascadingWeight n d (bandVar row col (hσ s)) =
          ∑ s ∈ ((Finset.univ : Finset (Fin m)).erase s₁).erase s₂,
            cascadingWeight n d (bandVar row col (hσ' s)) := by
        refine Finset.sum_congr rfl fun s hs_mem ↦ ?_
        have hs2 : s ≠ s₂ := (Finset.mem_erase.1 hs_mem).1
        have hs1 : s ≠ s₁ := (Finset.mem_erase.1 (Finset.mem_erase.1 hs_mem).2).1
        have hfix : σ' s = σ s := by simp [σ', Equiv.swap_apply_of_ne_of_ne hs1 hs2]
        simp [bandVar, hfix]
      omega
    rcases eq_or_ne σ' 1 with h1 | hne'
    · have hid : ∀ s, inBand row col s s := fun s ↦ by
        have := hσ' s
        rwa [h1, Equiv.Perm.one_apply] at this
      refine ⟨hid, lt_of_lt_of_eq hsum_step ?_⟩
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [bandVar, h1]
    · have hcard_lt : (invSet σ').card < nInv := hcard ▸ invSet_mul_swap_card_lt hs hinv
      obtain ⟨hid, hgt⟩ := ih (invSet σ').card hcard_lt σ' rfl hne' hσ'
      exact ⟨hid, lt_trans hsum_step hgt⟩

private noncomputable def permMonomial {m k n d : ℕ} (row : Fin m → Fin k × Fin n)
    (col : Fin m → Fin (d + k)) (σ : Equiv.Perm (Fin m))
    (h : ∀ s, inBand row col s (σ s)) : (Fin n × Fin (d + 1)) →₀ ℕ :=
  ∑ s : Fin m, Finsupp.single (bandVar row col (h s)) 1

private lemma prod_genericCascadingMatrix_eq_monomial {K : Type*} [CommSemiring K]
    {m k n d : ℕ} {row : Fin m → Fin k × Fin n} {col : Fin m → Fin (d + k)}
    {σ : Equiv.Perm (Fin m)} (h : ∀ s, inBand row col s (σ s)) :
    (∏ s : Fin m, genericCascadingMatrix K k n d (row s) (col (σ s))) =
      MvPolynomial.monomial (permMonomial row col σ h) (1 : K) := by
  have hprod :
      (∏ s : Fin m, genericCascadingMatrix K k n d (row s) (col (σ s))) =
      ∏ s : Fin m, MvPolynomial.monomial (Finsupp.single (bandVar row col (h s)) 1) (1 : K) :=
    Finset.prod_congr rfl fun s _ ↦
      genericCascadingMatrix_apply_of_mem _ (h s).1 (h s).2
  rw [hprod, permMonomial]
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp
  | insert s S hs ih =>
    rw [Finset.prod_insert hs, Finset.sum_insert hs, ih,
      MvPolynomial.monomial_mul_monomial, one_mul]

private lemma prod_genericCascadingMatrix_diag_eq_monomial {K : Type*} [CommSemiring K]
    {m k n d : ℕ} {row : Fin m → Fin k × Fin n} {col : Fin m → Fin (d + k)}
    (hid : ∀ s, inBand row col s s) :
    (∏ s : Fin m, genericCascadingMatrix K k n d (row s) (col s)) =
      MvPolynomial.monomial (permMonomial row col 1 hid) (1 : K) :=
  prod_genericCascadingMatrix_eq_monomial (K := K) (σ := 1) hid

private lemma prod_genericCascadingMatrix_eq_zero_of_not_inBand {K : Type*} [CommSemiring K]
    {m k n d : ℕ} {row : Fin m → Fin k × Fin n} {col : Fin m → Fin (d + k)}
    {σ : Equiv.Perm (Fin m)} (h : ¬ ∀ s, inBand row col s (σ s)) :
    (∏ s : Fin m, genericCascadingMatrix K k n d (row s) (col (σ s))) = 0 := by
  push Not at h
  obtain ⟨s, hs⟩ := h
  refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
  rw [genericCascadingMatrix_apply]
  exact dite_eq_right fun h' ↦ absurd h' hs

private lemma det_submatrix_eq_sum_perm_col {R α β : Type*} [CommRing R] {m : ℕ}
    (M : Matrix α β R) (row : Fin m → α) (col : Fin m → β) :
    (M.submatrix row col).det =
      ∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ s : Fin m, M (row s) (col (σ s)) := by
  rw [Matrix.det_apply]
  refine Fintype.sum_bijective (Equiv.inv (Equiv.Perm (Fin m)))
    (Equiv.bijective _) _ _ fun σ ↦ ?_
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Matrix.submatrix_apply]
  congr 1
  simpa using Equiv.prod_comp σ (fun s ↦ M (row s) (col (σ⁻¹ s)))

/-- **Diagonal weight dominance.** For any lexicographically strictly increasing row selection
`row`, strictly increasing column selection `col`, and non-identity permutation `σ`, if the
corresponding off-diagonal product of entries in `genericCascadingMatrix` is nonzero, then its
`cascadingWeight` is strictly smaller than that of the diagonal product. -/
theorem cascadingWeight_diag_gt_offDiag {K : Type*} [CommSemiring K] {m k n d : ℕ}
    {row : Fin m → Fin k × Fin n} {col : Fin m → Fin (d + k)}
    (hrow : IsLexRowStrictMono row) (hcol : StrictMono col)
    {σ : Equiv.Perm (Fin m)} (hσ_ne : σ ≠ 1)
    (hprod : (∏ s : Fin m, genericCascadingMatrix K k n d (row s) (col (σ s))) ≠ 0) :
    Finsupp.weight (cascadingWeight n d)
        ((cascadingMonomialOrder n d).degree
          (∏ s : Fin m, genericCascadingMatrix K k n d (row s) (col (σ s)))) <
      Finsupp.weight (cascadingWeight n d)
        ((cascadingMonomialOrder n d).degree
          (∏ s : Fin m, genericCascadingMatrix K k n d (row s) (col s))) := by
  classical
  rcases subsingleton_or_nontrivial K with hsub | hnontriv
  · exact absurd (Subsingleton.elim _ _) hprod
  · have hσ : ∀ s, inBand row col s (σ s) := by
      by_contra hnot
      exact hprod (prod_genericCascadingMatrix_eq_zero_of_not_inBand hnot)
    obtain ⟨hid, hlt⟩ := diag_dominance_aux hrow hcol (invSet σ).card σ rfl hσ_ne hσ
    rw [prod_genericCascadingMatrix_eq_monomial (K := K) hσ,
      prod_genericCascadingMatrix_diag_eq_monomial (K := K) hid,
      MonomialOrder.degree_monomial, MonomialOrder.degree_monomial,
      ite_eq_right fun h ↦ one_ne_zero h, ite_eq_right fun h ↦ one_ne_zero h]
    simpa [permMonomial, map_sum, Finsupp.weight_single] using hlt

/-- If at least one diagonal entry of a submatrix of `genericCascadingMatrix` (with
lexicographically ordered rows and strictly increasing columns) vanishes, then the determinant
of that submatrix is identically zero. -/
theorem det_submatrix_genericCascadingMatrix_eq_zero_of_diag_eq_zero {K : Type*} [CommRing K]
    {m k n d : ℕ} {row : Fin m → Fin k × Fin n} {col : Fin m → Fin (d + k)}
    (hrow : IsLexRowStrictMono row) (hcol : StrictMono col)
    (hzero : ∃ s : Fin m, genericCascadingMatrix K k n d (row s) (col s) = 0) :
    ((genericCascadingMatrix K k n d).submatrix row col).det = 0 := by
  rcases subsingleton_or_nontrivial K with hsub | hnontriv
  · exact Subsingleton.elim _ _
  · have hnot_id : ¬ ∀ s, inBand row col s s := by
      intro hid
      obtain ⟨s, hs⟩ := hzero
      exact (genericCascadingMatrix_ne_zero_iff.2 (hid s)) hs
    rw [det_submatrix_eq_sum_perm_col]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hnot_σ : ¬ ∀ s, inBand row col s (σ s) := by
      intro hσ
      rcases eq_or_ne σ 1 with rfl | hne
      · exact hnot_id hσ
      · obtain ⟨hid, _⟩ := diag_dominance_aux hrow hcol (invSet σ).card σ rfl hne hσ
        exact hnot_id hid
    have hp0 : (∏ s : Fin m, genericCascadingMatrix K k n d (row s) (col (σ s))) = 0 :=
      prod_genericCascadingMatrix_eq_zero_of_not_inBand hnot_σ
    rw [hp0, smul_zero]

/-- **Leading term of any minor of `M_k` (Proposition 6, `\label{prop:ltdiag}`).** Under
`cascadingMonomialOrder n d`, the leading term of the determinant of any `m × m` submatrix of
`genericCascadingMatrix K k n d` with lexicographically strictly increasing rows and strictly
increasing columns equals the product of its diagonal entries. -/
theorem leadingTerm_det_submatrix_genericCascadingMatrix {K : Type*} [CommRing K]
    {m k n d : ℕ} {row : Fin m → Fin k × Fin n} {col : Fin m → Fin (d + k)}
    (hrow : IsLexRowStrictMono row) (hcol : StrictMono col) :
    (cascadingMonomialOrder n d).leadingTerm
        ((genericCascadingMatrix K k n d).submatrix row col).det =
      ∏ s : Fin m, genericCascadingMatrix K k n d (row s) (col s) := by
  classical
  let ord := cascadingMonomialOrder n d
  let diagProd : MvPolynomial (Fin n × Fin (d + 1)) K :=
    ∏ s : Fin m, genericCascadingMatrix K k n d (row s) (col s)
  rcases subsingleton_or_nontrivial K with hsub | hnontriv
  · exact Subsingleton.elim _ _
  · by_cases hid : ∀ s, inBand row col s s
    · have hpid : diagProd = MvPolynomial.monomial (permMonomial row col 1 hid) (1 : K) :=
        prod_genericCascadingMatrix_diag_eq_monomial (K := K) hid
      have hdeg_diag : ord.degree diagProd = permMonomial row col 1 hid := by
        rw [hpid, MonomialOrder.degree_monomial, ite_eq_right fun h ↦ one_ne_zero h]
      have hlt_diag : ord.leadingTerm diagProd = diagProd := by
        rw [hpid, MonomialOrder.leadingTerm, MonomialOrder.degree_monomial,
          ite_eq_right fun h ↦ one_ne_zero h, MonomialOrder.leadingCoeff_monomial]
      let rest : MvPolynomial (Fin n × Fin (d + 1)) K :=
        ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin m)),
          Equiv.Perm.sign σ • ∏ s : Fin m, genericCascadingMatrix K k n d (row s) (col (σ s))
      have hdet_split :
          ((genericCascadingMatrix K k n d).submatrix row col).det = diagProd + rest := by
        rw [det_submatrix_eq_sum_perm_col,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin m)))]
        simp [diagProd, rest]
      change ord.leadingTerm ((genericCascadingMatrix K k n d).submatrix row col).det = diagProd
      rw [hdet_split]
      rcases eq_or_ne rest 0 with hrest0 | hrest_ne
      · rwa [hrest0, add_zero]
      · have hrest_lt : ord.degree rest ≺[ord] ord.degree diagProd := by
          refine (ord.degree_lt_iff ?_).2 fun α hα ↦ ?_
          · rw [hdeg_diag, lt_iff_le_and_ne]
            refine ⟨by simp, fun h0_eq ↦ ?_⟩
            have h0 : permMonomial row col 1 hid = 0 := (ord.toSyn.injective h0_eq).symm
            have hm_pos : 0 < m := by
              by_contra hm0
              have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0
              subst hm_eq
              have hrest0 : rest = 0 := by
                simp only [rest]
                refine Finset.sum_eq_zero fun σ hσ ↦ ?_
                exact absurd (Subsingleton.elim σ 1) (Finset.mem_erase.1 hσ).1
              exact hrest_ne hrest0
            let s0 : Fin m := ⟨0, hm_pos⟩
            have hval := DFunLike.congr_fun h0 (bandVar row col (hid s0))
            simp only [permMonomial, Finset.sum_apply', Finsupp.zero_apply,
              Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies] at hval
            have hval0 := hval s0
            simp at hval0
          · obtain ⟨σ, hσ_mem, hα_smul⟩ :=
              Finset.mem_biUnion.1 (MvPolynomial.support_sum hα)
            have hσ_ne : σ ≠ 1 := (Finset.mem_erase.1 hσ_mem).1
            have hα_prod :
                α ∈ (∏ s : Fin m, genericCascadingMatrix K k n d (row s) (col (σ s))).support :=
              MvPolynomial.support_smul hα_smul
            have hpσ_ne :
                (∏ s : Fin m, genericCascadingMatrix K k n d (row s) (col (σ s))) ≠ 0 :=
              MvPolynomial.support_nonempty.1 ⟨α, hα_prod⟩
            have hσ : ∀ s, inBand row col s (σ s) := by
              by_contra hnot
              exact hpσ_ne (prod_genericCascadingMatrix_eq_zero_of_not_inBand hnot)
            have hpσ := prod_genericCascadingMatrix_eq_monomial (K := K) hσ
            rw [hpσ, MvPolynomial.support_monomial, ite_eq_right fun h ↦ one_ne_zero h,
              Finset.mem_singleton] at hα_prod
            rw [hα_prod, hdeg_diag, cascadingMonomialOrder_lt_iff]
            left
            obtain ⟨hid', hlt⟩ := diag_dominance_aux hrow hcol (invSet σ).card σ rfl hσ_ne hσ
            have hid_eq : hid' = hid := Subsingleton.elim _ _
            subst hid_eq
            simpa [permMonomial, map_sum, Finsupp.weight_single] using hlt
        rw [MonomialOrder.leadingTerm, ord.degree_add_of_lt hrest_lt,
          ord.leadingCoeff_add_of_lt hrest_lt]
        exact hlt_diag
    · have hzero : ∃ s : Fin m, genericCascadingMatrix K k n d (row s) (col s) = 0 := by
        push Not at hid
        obtain ⟨s, hs⟩ := hid
        refine ⟨s, ?_⟩
        rw [genericCascadingMatrix_apply]
        exact dite_eq_right fun h' ↦ absurd h' hs
      have hdet0 := det_submatrix_genericCascadingMatrix_eq_zero_of_diag_eq_zero hrow hcol hzero
      obtain ⟨s, hs⟩ := hzero
      have hdiag0 : diagProd = 0 := Finset.prod_eq_zero (Finset.mem_univ s) hs
      change ord.leadingTerm ((genericCascadingMatrix K k n d).submatrix row col).det = diagProd
      rw [hdet0, hdiag0]
      simp [MonomialOrder.leadingTerm]

/-- Over a nontrivial coefficient ring, a minor of `genericCascadingMatrix` with lexicographically
ordered rows and strictly increasing columns is nonzero if and only if all of its diagonal
entries are nonzero. -/
theorem det_submatrix_genericCascadingMatrix_ne_zero_iff {K : Type*} [CommRing K] [Nontrivial K]
    {m k n d : ℕ} {row : Fin m → Fin k × Fin n} {col : Fin m → Fin (d + k)}
    (hrow : IsLexRowStrictMono row) (hcol : StrictMono col) :
    ((genericCascadingMatrix K k n d).submatrix row col).det ≠ 0 ↔
      ∀ s : Fin m, genericCascadingMatrix K k n d (row s) (col s) ≠ 0 := by
  classical
  refine ⟨fun hdet s hs ↦
      hdet (det_submatrix_genericCascadingMatrix_eq_zero_of_diag_eq_zero hrow hcol ⟨s, hs⟩),
    fun hdiag ↦ ?_⟩
  have hid : ∀ s, inBand row col s s := fun s ↦
    genericCascadingMatrix_ne_zero_iff.1 (hdiag s)
  have hlt := leadingTerm_det_submatrix_genericCascadingMatrix (K := K) hrow hcol
  have hprod_ne : (∏ s : Fin m, genericCascadingMatrix K k n d (row s) (col s)) ≠ 0 := by
    rw [prod_genericCascadingMatrix_diag_eq_monomial (K := K) hid]
    refine MvPolynomial.support_nonempty.1 ⟨permMonomial row col 1 hid, ?_⟩
    rw [MvPolynomial.support_monomial, ite_eq_right fun h ↦ one_ne_zero h]
    exact Finset.mem_singleton_self _
  intro hdet0
  rw [hdet0] at hlt
  simp [MonomialOrder.leadingTerm] at hlt
  exact hprod_ne hlt.symm

/-- **Leading term of any maximal minor of `M_k` (Corollary 9).** Specializing Proposition 6 to
`(d + k) × (d + k)` submatrices (`col = id`), the leading term of the maximal minor indexed by a
lexicographically strictly increasing tuple of rows `row : Fin (d + k) → Fin k × Fin n` is
`∏ s, genericCascadingMatrix K k n d (row s) s`. -/
theorem leadingTerm_maximalMinor_genericCascadingMatrix {K : Type*} [CommRing K]
    {k n d : ℕ} {row : Fin (d + k) → Fin k × Fin n} (hrow : IsLexRowStrictMono row) :
    (cascadingMonomialOrder n d).leadingTerm
        ((genericCascadingMatrix K k n d).submatrix row id).det =
      ∏ s : Fin (d + k), genericCascadingMatrix K k n d (row s) s :=
  leadingTerm_det_submatrix_genericCascadingMatrix hrow strictMono_id

end MinorLeadingTerm

end Papers.arxiv_2306_02085
