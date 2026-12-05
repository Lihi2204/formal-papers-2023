module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruiwen Dong, "Termination of linear loops under commutative updates", arXiv:2302.01003 (v1),
https://arxiv.org/abs/2302.01003v1. Original paper copyright (c) 2023 Ruiwen Dong, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.RingTheory.MvPolynomial.PositiveLaurent
public import Papers.arxiv_2302_01003.Defs

/-!
# Polynomial Semirings and Rational-Coefficient Casts

This module formalizes Section 2.2 of Ruiwen Dong, *Termination of linear loops under commutative
updates* (`arXiv:2302.01003v1`), building on the canonical multivariate polynomial positivity
predicates `MvPolynomial.IsNonnegCoeff`, `MvPolynomial.IsPosCoeff`, and
`MvPolynomial.IsPosCoeffTuple` from `PaperLib.RingTheory.MvPolynomial.PositiveLaurent`:

1. **Non-negative and positive polynomial semirings** $\mathbb{A}^+ =
   \mathbb{R}_{\ge 0}[X_1, \dots, X_k]$ and $\mathbb{A}^{++} = \mathbb{A}^+ \setminus \{0\}$
   (`IsNonnegPoly`, `nonnegPolySubsemiring`, `IsPosPoly`), together with their closure laws and
   coefficient characterizations.
2. **Non-negative and positive polynomial tuples** $(\mathbb{A}^+)^n$,
   $(\mathbb{A}^+)^n \setminus \{0^n\}$, and $(\mathbb{A}^{++})^n$
   (`IsNonnegPolyTuple`, `IsNontrivialNonnegPolyTuple`, `IsPosPolyTuple`).
3. **Rational-to-real polynomial and tuple casts** (`ratToRealPoly`, `ratToRealPolyTuple`,
   `IsRatPoly`, `IsRatPolyTuple`, `evalMatrix_ratToRealPoly`) and rational positivity helpers
   (`isNonnegPolyRat_iff`, `IsNontrivialNonnegPolyTupleRat`,
   `isNontrivialNonnegPolyTuple_ratToRealPolyTuple_iff`).

## Main declarations

* `Papers.arxiv_2302_01003.IsNonnegPoly`, `Papers.arxiv_2302_01003.nonnegPolySubsemiring`,
  `Papers.arxiv_2302_01003.IsPosPoly`, `Papers.arxiv_2302_01003.isPosPoly_iff_exists_pos_coeff`:
  semirings $\mathbb{A}^+$ and $\mathbb{A}^{++}$ reusing `MvPolynomial.IsNonnegCoeff` and
  `MvPolynomial.IsPosCoeff`.
* `Papers.arxiv_2302_01003.IsNonnegPolyTuple`,
  `Papers.arxiv_2302_01003.IsNontrivialNonnegPolyTuple`,
  `Papers.arxiv_2302_01003.IsPosPolyTuple`,
  `Papers.arxiv_2302_01003.isNontrivialNonnegPolyTuple_iff_exists_isPosPoly`:
  non-negative, non-trivial non-negative, and strictly positive polynomial tuples.
* `Papers.arxiv_2302_01003.ratToRealPoly`, `Papers.arxiv_2302_01003.evalMatrix_ratToRealPoly`,
  `Papers.arxiv_2302_01003.ratToRealPolyTuple`, `Papers.arxiv_2302_01003.IsRatPoly`,
  `Papers.arxiv_2302_01003.IsRatPolyTuple`: rational-to-real polynomial casts and closure laws.
* `Papers.arxiv_2302_01003.isNonnegPolyRat_iff`,
  `Papers.arxiv_2302_01003.IsNontrivialNonnegPolyTupleRat`,
  `Papers.arxiv_2302_01003.isNontrivialNonnegPolyTuple_ratToRealPolyTuple_iff`:
  rational polynomial positivity equivalences under `ratToRealPolyTuple`.

## Source correspondence

Read against `main.tex` (`arXiv:2302.01003v1`):
* Section 2.2 (, lines 239–269): `IsNonnegPoly`, `nonnegPolySubsemiring`,
  `IsPosPoly`, `IsNonnegPolyTuple`, `IsNontrivialNonnegPolyTuple`, `IsPosPolyTuple`,
  `ratToRealPoly`, `evalMatrix_ratToRealPoly`, `ratToRealPolyTuple`, `IsRatPoly`,
  `IsRatPolyTuple`, `IsNontrivialNonnegPolyTupleRat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_01003

open Matrix BigOperators

/-! ### Section 1: Non-Negative and Positive Polynomial Semirings -/

/-- A multivariate polynomial $f \in \mathbb{R}[X_1, \dots, X_k]$ lies in $\mathbb{A}^+$ if all its
coefficients are non-negative. -/
abbrev IsNonnegPoly {k : ℕ} (f : MvPolynomial (Fin k) ℝ) : Prop :=
  MvPolynomial.IsNonnegCoeff f

theorem isNonnegPoly_def {k : ℕ} (f : MvPolynomial (Fin k) ℝ) :
    IsNonnegPoly f ↔ ∀ m, 0 ≤ f.coeff m := Iff.rfl

/-- The zero polynomial has non-negative coefficients. -/
theorem IsNonnegPoly.zero {k : ℕ} : IsNonnegPoly (0 : MvPolynomial (Fin k) ℝ) :=
  MvPolynomial.isNonnegCoeff_zero

/-- The constant polynomial $1$ has non-negative coefficients. -/
theorem IsNonnegPoly.one {k : ℕ} : IsNonnegPoly (1 : MvPolynomial (Fin k) ℝ) := by
  intro m
  rw [MvPolynomial.coeff_one]
  split_ifs <;> norm_num

/-- Non-negative polynomials are closed under addition. -/
theorem IsNonnegPoly.add {k : ℕ} {f g : MvPolynomial (Fin k) ℝ}
    (hf : IsNonnegPoly f) (hg : IsNonnegPoly g) :
    IsNonnegPoly (f + g) := by
  intro m
  simp only [AddMonoidAlgebra.coeff_add]
  exact add_nonneg (hf m) (hg m)

/-- Non-negative polynomials are closed under multiplication. -/
theorem IsNonnegPoly.mul {k : ℕ} {f g : MvPolynomial (Fin k) ℝ}
    (hf : IsNonnegPoly f) (hg : IsNonnegPoly g) :
    IsNonnegPoly (f * g) := by
  intro m
  rw [MvPolynomial.coeff_mul]
  exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hf p.1) (hg p.2)

/-- Non-negative polynomials are closed under non-negative scalar multiplication. -/
theorem IsNonnegPoly.smul {k : ℕ} {c : ℝ} (hc : 0 ≤ c) {f : MvPolynomial (Fin k) ℝ}
    (hf : IsNonnegPoly f) :
    IsNonnegPoly (c • f) := by
  intro m
  rw [MvPolynomial.coeff_smul, smul_eq_mul]
  exact mul_nonneg hc (hf m)

/-- A monomial with non-negative coefficient lies in $\mathbb{A}^+$. -/
theorem IsNonnegPoly.monomial {k : ℕ} (m : Fin k →₀ ℕ) {c : ℝ} (hc : 0 ≤ c) :
    IsNonnegPoly (MvPolynomial.monomial m c) :=
  MvPolynomial.isNonnegCoeff_monomial_iff.mpr hc

/-- A constant polynomial with non-negative value lies in $\mathbb{A}^+$. -/
theorem IsNonnegPoly.C {k : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    IsNonnegPoly (MvPolynomial.C c : MvPolynomial (Fin k) ℝ) :=
  MvPolynomial.isNonnegCoeff_C_iff.mpr hc

/-- Each variable $X_j$ lies in $\mathbb{A}^+$. -/
theorem IsNonnegPoly.X {k : ℕ} (j : Fin k) :
    IsNonnegPoly (MvPolynomial.X j : MvPolynomial (Fin k) ℝ) :=
  IsNonnegPoly.monomial (Finsupp.single j 1) zero_le_one

/-- Non-negative polynomials are closed under finite sums. -/
theorem IsNonnegPoly.finset_sum {k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin k) ℝ) (hf : ∀ i ∈ s, IsNonnegPoly (f i)) :
    IsNonnegPoly (∑ i ∈ s, f i) := by
  intro m
  rw [MvPolynomial.coeff_sum]
  exact Finset.sum_nonneg fun i hi ↦ hf i hi m

/-- The sub-semiring $\mathbb{A}^+ = \mathbb{R}_{\ge 0}[X_1, \dots, X_k]$ of multivariate
polynomials with non-negative coefficients. -/
def nonnegPolySubsemiring (k : ℕ) : Subsemiring (MvPolynomial (Fin k) ℝ) :=
  MvPolynomial.nonnegCoeffSubsemiring (Fin k) ℝ

theorem nonnegPolySubsemiring_def (k : ℕ) :
    nonnegPolySubsemiring k = MvPolynomial.nonnegCoeffSubsemiring (Fin k) ℝ := by rfl

@[simp, grind =]
theorem mem_nonnegPolySubsemiring {k : ℕ} {f : MvPolynomial (Fin k) ℝ} :
    f ∈ nonnegPolySubsemiring k ↔ IsNonnegPoly f := Iff.rfl

/-- A multivariate polynomial $f \in \mathbb{R}[X_1, \dots, X_k]$ lies in
$\mathbb{A}^{++} = \mathbb{A}^+ \setminus \{0\}$ if all its coefficients are non-negative and
$f \ne 0$. -/
abbrev IsPosPoly {k : ℕ} (f : MvPolynomial (Fin k) ℝ) : Prop :=
  MvPolynomial.IsPosCoeff f

theorem isPosPoly_def {k : ℕ} (f : MvPolynomial (Fin k) ℝ) :
    IsPosPoly f ↔ IsNonnegPoly f ∧ f ≠ 0 := Iff.rfl

/-- Every polynomial in $\mathbb{A}^{++}$ lies in $\mathbb{A}^+$. -/
theorem IsPosPoly.isNonnegPoly {k : ℕ} {f : MvPolynomial (Fin k) ℝ} (hf : IsPosPoly f) :
    IsNonnegPoly f := hf.1

/-- Every polynomial in $\mathbb{A}^{++}$ is non-zero. -/
theorem IsPosPoly.ne_zero {k : ℕ} {f : MvPolynomial (Fin k) ℝ} (hf : IsPosPoly f) :
    f ≠ 0 := hf.2

/-- A polynomial lies in $\mathbb{A}^{++}$ if and only if its coefficients are non-negative and at
least one coefficient is strictly positive. -/
theorem isPosPoly_iff_exists_pos_coeff {k : ℕ} {f : MvPolynomial (Fin k) ℝ} :
    IsPosPoly f ↔ IsNonnegPoly f ∧ ∃ m, 0 < f.coeff m := by
  rw [isPosPoly_def]
  refine and_congr_right fun hf ↦ ?_
  constructor
  · intro hne
    exact hf.exists_coeff_pos_of_ne_zero hne
  · rintro ⟨m, hm⟩ hzero
    simp only [hzero, AddMonoidAlgebra.coeff_zero] at hm
    exact lt_irrefl 0 hm

/-- A monomial with strictly positive coefficient lies in $\mathbb{A}^{++}$. -/
theorem IsPosPoly.monomial {k : ℕ} (m : Fin k →₀ ℕ) {c : ℝ} (hc : 0 < c) :
    IsPosPoly (MvPolynomial.monomial m c) :=
  MvPolynomial.isPosCoeff_monomial_iff.mpr hc

/-- The constant polynomial $1$ lies in $\mathbb{A}^{++}$. -/
theorem IsPosPoly.one {k : ℕ} : IsPosPoly (1 : MvPolynomial (Fin k) ℝ) :=
  IsPosPoly.monomial 0 zero_lt_one

/-- Each variable $X_j$ lies in $\mathbb{A}^{++}$. -/
theorem IsPosPoly.X {k : ℕ} (j : Fin k) :
    IsPosPoly (MvPolynomial.X j : MvPolynomial (Fin k) ℝ) :=
  IsPosPoly.monomial (Finsupp.single j 1) zero_lt_one

/-- Adding a polynomial in $\mathbb{A}^+$ to a polynomial in $\mathbb{A}^{++}$ yields a polynomial
in $\mathbb{A}^{++}$. -/
theorem IsPosPoly.add_right {k : ℕ} {f g : MvPolynomial (Fin k) ℝ}
    (hf : IsPosPoly f) (hg : IsNonnegPoly g) :
    IsPosPoly (f + g) := by
  rw [isPosPoly_iff_exists_pos_coeff] at hf ⊢
  obtain ⟨hf_nn, m, hm⟩ := hf
  refine ⟨IsNonnegPoly.add hf_nn hg, m, ?_⟩
  simp only [AddMonoidAlgebra.coeff_add]
  exact add_pos_of_pos_of_nonneg hm (hg m)

/-- Adding a polynomial in $\mathbb{A}^{++}$ to a polynomial in $\mathbb{A}^+$ yields a polynomial
in $\mathbb{A}^{++}$. -/
theorem IsPosPoly.add_left {k : ℕ} {f g : MvPolynomial (Fin k) ℝ}
    (hf : IsNonnegPoly f) (hg : IsPosPoly g) :
    IsPosPoly (f + g) := by
  rw [add_comm]
  exact IsPosPoly.add_right hg hf

/-- $\mathbb{A}^{++}$ is closed under addition. -/
theorem IsPosPoly.add {k : ℕ} {f g : MvPolynomial (Fin k) ℝ}
    (hf : IsPosPoly f) (hg : IsPosPoly g) :
    IsPosPoly (f + g) :=
  IsPosPoly.add_right hf hg.1

/-- $\mathbb{A}^{++}$ is closed under multiplication by strictly positive scalars. -/
theorem IsPosPoly.smul {k : ℕ} {c : ℝ} (hc : 0 < c) {f : MvPolynomial (Fin k) ℝ}
    (hf : IsPosPoly f) :
    IsPosPoly (c • f) := by
  rw [isPosPoly_iff_exists_pos_coeff] at hf ⊢
  obtain ⟨hf_nn, m, hm⟩ := hf
  refine ⟨IsNonnegPoly.smul (le_of_lt hc) hf_nn, m, ?_⟩
  rw [MvPolynomial.coeff_smul, smul_eq_mul]
  exact mul_pos hc hm

/-- $\mathbb{A}^{++}$ is closed under multiplication. -/
theorem IsPosPoly.mul {k : ℕ} {f g : MvPolynomial (Fin k) ℝ}
    (hf : IsPosPoly f) (hg : IsPosPoly g) :
    IsPosPoly (f * g) :=
  ⟨IsNonnegPoly.mul hf.1 hg.1, mul_ne_zero hf.2 hg.2⟩

/-! ### Section 2: Non-Negative and Positive Polynomial Tuples -/

/-- An $n$-tuple of polynomials $(f_1, \dots, f_n) \in \mathbb{A}^n$ lies in $(\mathbb{A}^+)^n$
if every component $f_i$ lies in $\mathbb{A}^+$. -/
def IsNonnegPolyTuple {k n : ℕ} (f : Fin n → MvPolynomial (Fin k) ℝ) : Prop :=
  ∀ i, IsNonnegPoly (f i)

theorem isNonnegPolyTuple_def {k n : ℕ} (f : Fin n → MvPolynomial (Fin k) ℝ) :
    IsNonnegPolyTuple f ↔ ∀ i, IsNonnegPoly (f i) := Iff.rfl

/-- Every coordinate of a tuple in $(\mathbb{A}^+)^n$ lies in $\mathbb{A}^+$. -/
theorem IsNonnegPolyTuple.apply {k n : ℕ} {f : Fin n → MvPolynomial (Fin k) ℝ}
    (hf : IsNonnegPolyTuple f) (i : Fin n) :
    IsNonnegPoly (f i) := hf i

/-- The zero tuple lies in $(\mathbb{A}^+)^n$. -/
theorem IsNonnegPolyTuple.zero {k n : ℕ} :
    IsNonnegPolyTuple (0 : Fin n → MvPolynomial (Fin k) ℝ) :=
  fun _ ↦ IsNonnegPoly.zero

/-- $(\mathbb{A}^+)^n$ is closed under addition. -/
theorem IsNonnegPolyTuple.add {k n : ℕ} {f g : Fin n → MvPolynomial (Fin k) ℝ}
    (hf : IsNonnegPolyTuple f) (hg : IsNonnegPolyTuple g) :
    IsNonnegPolyTuple (f + g) :=
  fun i ↦ IsNonnegPoly.add (hf i) (hg i)

/-- $(\mathbb{A}^+)^n$ is closed under multiplication by a polynomial in $\mathbb{A}^+$. -/
theorem IsNonnegPolyTuple.smul_poly {k n : ℕ} {p : MvPolynomial (Fin k) ℝ}
    (hp : IsNonnegPoly p) {f : Fin n → MvPolynomial (Fin k) ℝ} (hf : IsNonnegPolyTuple f) :
    IsNonnegPolyTuple (p • f) :=
  fun i ↦ IsNonnegPoly.mul hp (hf i)

/-- An $n$-tuple of polynomials $(f_1, \dots, f_n) \in \mathbb{A}^n$ lies in
$(\mathbb{A}^+)^n \setminus \{0^n\}$ if every component lies in $\mathbb{A}^+$ and the tuple is
non-zero. -/
def IsNontrivialNonnegPolyTuple {k n : ℕ} (f : Fin n → MvPolynomial (Fin k) ℝ) : Prop :=
  IsNonnegPolyTuple f ∧ f ≠ 0

theorem isNontrivialNonnegPolyTuple_def {k n : ℕ} (f : Fin n → MvPolynomial (Fin k) ℝ) :
    IsNontrivialNonnegPolyTuple f ↔ IsNonnegPolyTuple f ∧ f ≠ 0 := Iff.rfl

/-- A tuple lies in $(\mathbb{A}^+)^n \setminus \{0^n\}$ if and only if every component lies in
$\mathbb{A}^+$ and at least one component lies in $\mathbb{A}^{++}$. -/
theorem isNontrivialNonnegPolyTuple_iff_exists_isPosPoly {k n : ℕ}
    {f : Fin n → MvPolynomial (Fin k) ℝ} :
    IsNontrivialNonnegPolyTuple f ↔ IsNonnegPolyTuple f ∧ ∃ i, IsPosPoly (f i) := by
  rw [isNontrivialNonnegPolyTuple_def]
  refine and_congr_right fun hf ↦ ?_
  constructor
  · intro hne
    have hex : ∃ i, f i ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (funext h)
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, hf i, hi⟩
  · rintro ⟨i, hi⟩ hzero
    exact hi.2 (congr_fun hzero i)

/-- An $n$-tuple of polynomials $(f_1, \dots, f_n) \in \mathbb{A}^n$ lies in $(\mathbb{A}^{++})^n$
if every component $f_i$ lies in $\mathbb{A}^{++}$. -/
abbrev IsPosPolyTuple {k n : ℕ} (f : Fin n → MvPolynomial (Fin k) ℝ) : Prop :=
  MvPolynomial.IsPosCoeffTuple f

theorem isPosPolyTuple_def {k n : ℕ} (f : Fin n → MvPolynomial (Fin k) ℝ) :
    IsPosPolyTuple f ↔ ∀ i, IsPosPoly (f i) := Iff.rfl

/-- Every tuple in $(\mathbb{A}^{++})^n$ lies in $(\mathbb{A}^+)^n$. -/
theorem IsPosPolyTuple.isNonnegPolyTuple {k n : ℕ} {f : Fin n → MvPolynomial (Fin k) ℝ}
    (hf : IsPosPolyTuple f) :
    IsNonnegPolyTuple f :=
  fun i ↦ (hf i).1

/-- For $n > 0$, every tuple in $(\mathbb{A}^{++})^n$ lies in
$(\mathbb{A}^+)^n \setminus \{0^n\}$. -/
theorem IsPosPolyTuple.isNontrivialNonnegPolyTuple {k n : ℕ} (hn : 0 < n)
    {f : Fin n → MvPolynomial (Fin k) ℝ} (hf : IsPosPolyTuple f) :
    IsNontrivialNonnegPolyTuple f := by
  rw [isNontrivialNonnegPolyTuple_iff_exists_isPosPoly]
  exact ⟨IsPosPolyTuple.isNonnegPolyTuple hf, ⟨0, hn⟩, hf ⟨0, hn⟩⟩

/-! ### Section 3: Rational-to-Real Polynomial and Tuple Casts -/

/-- Cast a rational multivariate polynomial in $\mathbb{Q}[X_1, \dots, X_k]$ to a real multivariate
polynomial in $\mathbb{R}[X_1, \dots, X_k]$. -/
noncomputable def ratToRealPoly {k : ℕ} :
    MvPolynomial (Fin k) ℚ →+* MvPolynomial (Fin k) ℝ :=
  MvPolynomial.map (algebraMap ℚ ℝ)

theorem ratToRealPoly_def {k : ℕ} :
    (@ratToRealPoly k : MvPolynomial (Fin k) ℚ →+* MvPolynomial (Fin k) ℝ) =
      MvPolynomial.map (algebraMap ℚ ℝ) := by rfl

@[simp]
theorem ratToRealPoly_C {k : ℕ} (q : ℚ) :
    (ratToRealPoly (MvPolynomial.C q) : MvPolynomial (Fin k) ℝ) = MvPolynomial.C (q : ℝ) := by
  rw [ratToRealPoly_def, MvPolynomial.map_C]
  rfl

@[simp]
theorem ratToRealPoly_X {k : ℕ} (j : Fin k) :
    (ratToRealPoly (MvPolynomial.X j) : MvPolynomial (Fin k) ℝ) = MvPolynomial.X j := by
  rw [ratToRealPoly_def, MvPolynomial.map_X]

@[simp]
theorem ratToRealPoly_monomial {k : ℕ} (m : Fin k →₀ ℕ) (q : ℚ) :
    (ratToRealPoly (MvPolynomial.monomial m q) : MvPolynomial (Fin k) ℝ) =
      MvPolynomial.monomial m (q : ℝ) := by
  rw [ratToRealPoly_def, MvPolynomial.map_monomial]
  rfl

@[simp, grind =]
theorem coeff_ratToRealPoly {k : ℕ} (g : MvPolynomial (Fin k) ℚ) (m : Fin k →₀ ℕ) :
    (ratToRealPoly g).coeff m = (g.coeff m : ℝ) := by
  rw [ratToRealPoly_def, MvPolynomial.coeff_map]
  rfl

/-- The coefficient cast `ratToRealPoly` is injective. -/
theorem ratToRealPoly_injective {k : ℕ} : Function.Injective (@ratToRealPoly k) := by
  rw [ratToRealPoly_def]
  exact MvPolynomial.map_injective (algebraMap ℚ ℝ) Rat.cast_injective

@[simp]
theorem ratToRealPoly_eq_zero {k : ℕ} {g : MvPolynomial (Fin k) ℚ} :
    ratToRealPoly g = 0 ↔ g = 0 :=
  map_eq_zero_iff ratToRealPoly ratToRealPoly_injective

@[simp]
theorem isNonnegPoly_ratToRealPoly_iff {k : ℕ} {g : MvPolynomial (Fin k) ℚ} :
    IsNonnegPoly (ratToRealPoly g) ↔ ∀ m, 0 ≤ g.coeff m := by
  simp [MvPolynomial.isNonnegCoeff_def]

/-- A rational polynomial has non-negative rational coefficients if and only if its cast to
$\mathbb{R}[X_1, \dots, X_k]$ lies in $\mathbb{A}^+$. -/
theorem isNonnegPolyRat_iff {k : ℕ} {g : MvPolynomial (Fin k) ℚ} :
    IsNonnegPoly (ratToRealPoly g) ↔ MvPolynomial.IsNonnegCoeff g := by
  rw [ratToRealPoly_def]
  exact MvPolynomial.isNonnegCoeff_map_rat_real_iff

@[simp]
theorem isPosPoly_ratToRealPoly_iff {k : ℕ} {g : MvPolynomial (Fin k) ℚ} :
    IsPosPoly (ratToRealPoly g) ↔ (∀ m, 0 ≤ g.coeff m) ∧ g ≠ 0 := by
  rw [isPosPoly_def, isNonnegPoly_ratToRealPoly_iff, ne_eq, ne_eq, ratToRealPoly_eq_zero]

/-- A rational polynomial satisfies `MvPolynomial.IsPosCoeff` if and only if its cast to
$\mathbb{R}[X_1, \dots, X_k]$ lies in $\mathbb{A}^{++}$. -/
theorem isPosPolyRat_iff {k : ℕ} {g : MvPolynomial (Fin k) ℚ} :
    IsPosPoly (ratToRealPoly g) ↔ MvPolynomial.IsPosCoeff g := by
  rw [ratToRealPoly_def]
  exact MvPolynomial.isPosCoeff_map_rat_real_iff

/-- Evaluating a rational polynomial cast to $\mathbb{R}[X_1, \dots, X_k]$ on cast rational matrices
equals the cast of the rational matrix evaluation. -/
@[simp]
theorem evalMatrix_ratToRealPoly {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℚ)
    (g : MvPolynomial (Fin k) ℚ) :
    evalMatrix (fun j ↦ ratToRealMat (A j)) (ratToRealPoly g) =
      ratToRealMat (evalMatrix A g) := by
  induction g using MvPolynomial.induction_on' with
  | monomial m q =>
    rw [ratToRealPoly_monomial, evalMatrix_monomial, evalMatrix_monomial, ← ratToRealMat_matrixProd]
    ext i j
    simp only [Matrix.smul_apply, ratToRealMat_apply, smul_eq_mul, Rat.cast_mul]
  | add g₁ g₂ hg₁ hg₂ =>
    rw [map_add, evalMatrix_add, hg₁, hg₂, evalMatrix_add, ratToRealMat_add]

/-- Cast an $n$-tuple of rational multivariate polynomials to an $n$-tuple of real multivariate
polynomials. -/
noncomputable def ratToRealPolyTuple {k n : ℕ}
    (g : Fin n → MvPolynomial (Fin k) ℚ) : Fin n → MvPolynomial (Fin k) ℝ :=
  fun i ↦ ratToRealPoly (g i)

theorem ratToRealPolyTuple_def {k n : ℕ} (g : Fin n → MvPolynomial (Fin k) ℚ) :
    ratToRealPolyTuple g = fun i ↦ ratToRealPoly (g i) := by rfl

@[simp, grind =]
theorem ratToRealPolyTuple_apply {k n : ℕ} (g : Fin n → MvPolynomial (Fin k) ℚ) (i : Fin n) :
    ratToRealPolyTuple g i = ratToRealPoly (g i) := by rfl

@[simp]
theorem ratToRealPolyTuple_zero {k n : ℕ} :
    ratToRealPolyTuple (0 : Fin n → MvPolynomial (Fin k) ℚ) = 0 := by
  funext i; simp

@[simp]
theorem ratToRealPolyTuple_add {k n : ℕ} (g₁ g₂ : Fin n → MvPolynomial (Fin k) ℚ) :
    ratToRealPolyTuple (g₁ + g₂) = ratToRealPolyTuple g₁ + ratToRealPolyTuple g₂ := by
  funext i; simp

@[simp]
theorem ratToRealPolyTuple_neg {k n : ℕ} (g : Fin n → MvPolynomial (Fin k) ℚ) :
    ratToRealPolyTuple (-g) = -ratToRealPolyTuple g := by
  funext i; simp

@[simp]
theorem ratToRealPolyTuple_sub {k n : ℕ} (g₁ g₂ : Fin n → MvPolynomial (Fin k) ℚ) :
    ratToRealPolyTuple (g₁ - g₂) = ratToRealPolyTuple g₁ - ratToRealPolyTuple g₂ := by
  funext i; simp

@[simp]
theorem ratToRealPolyTuple_smul {k n : ℕ} (p : MvPolynomial (Fin k) ℚ)
    (g : Fin n → MvPolynomial (Fin k) ℚ) :
    ratToRealPolyTuple (p • g) = ratToRealPoly p • ratToRealPolyTuple g := by
  funext i; simp

/-- The tuple cast `ratToRealPolyTuple` is injective. -/
theorem ratToRealPolyTuple_injective {k n : ℕ} :
    Function.Injective (@ratToRealPolyTuple k n) := by
  intro g₁ g₂ h
  funext i
  exact ratToRealPoly_injective (congr_fun h i)

@[simp]
theorem ratToRealPolyTuple_eq_zero {k n : ℕ} {g : Fin n → MvPolynomial (Fin k) ℚ} :
    ratToRealPolyTuple g = 0 ↔ g = 0 :=
  ⟨fun h ↦ ratToRealPolyTuple_injective (h.trans ratToRealPolyTuple_zero.symm),
   fun h ↦ h ▸ ratToRealPolyTuple_zero⟩

/-- A rational polynomial tuple $(f_1, \dots, f_n) \in (\mathbb{Q}[X_1, \dots, X_k])^n$ is
non-trivial and non-negative if every component has non-negative rational coefficients and the
tuple is non-zero. -/
def IsNontrivialNonnegPolyTupleRat {k n : ℕ} (f : Fin n → MvPolynomial (Fin k) ℚ) : Prop :=
  (∀ i, MvPolynomial.IsNonnegCoeff (f i)) ∧ f ≠ 0

theorem isNontrivialNonnegPolyTupleRat_def {k n : ℕ} (f : Fin n → MvPolynomial (Fin k) ℚ) :
    IsNontrivialNonnegPolyTupleRat f ↔ (∀ i, MvPolynomial.IsNonnegCoeff (f i)) ∧ f ≠ 0 :=
  Iff.rfl

/-- A rational polynomial tuple casts into $(\mathbb{A}^+)^n$ if and only if every component has
non-negative rational coefficients. -/
@[simp]
theorem isNonnegPolyTuple_ratToRealPolyTuple_iff {k n : ℕ}
    {f : Fin n → MvPolynomial (Fin k) ℚ} :
    IsNonnegPolyTuple (ratToRealPolyTuple f) ↔ ∀ i, MvPolynomial.IsNonnegCoeff (f i) := by
  rw [isNonnegPolyTuple_def]
  exact forall_congr' fun i ↦ by rw [ratToRealPolyTuple_apply, isNonnegPolyRat_iff]

/-- A rational polynomial tuple casts into $(\mathbb{A}^+)^n \setminus \{0^n\}$ if and only if it
satisfies `IsNontrivialNonnegPolyTupleRat`. -/
@[simp]
theorem isNontrivialNonnegPolyTuple_ratToRealPolyTuple_iff {k n : ℕ}
    {f : Fin n → MvPolynomial (Fin k) ℚ} :
    IsNontrivialNonnegPolyTuple (ratToRealPolyTuple f) ↔ IsNontrivialNonnegPolyTupleRat f := by
  rw [isNontrivialNonnegPolyTuple_def, isNontrivialNonnegPolyTupleRat_def,
    isNonnegPolyTuple_ratToRealPolyTuple_iff, ne_eq, ne_eq, ratToRealPolyTuple_eq_zero]

/-- A rational tuple satisfies `IsNontrivialNonnegPolyTupleRat` if and only if every component has
non-negative coefficients and at least one component satisfies `MvPolynomial.IsPosCoeff`. -/
theorem isNontrivialNonnegPolyTupleRat_iff_exists_isPosCoeff {k n : ℕ}
    {f : Fin n → MvPolynomial (Fin k) ℚ} :
    IsNontrivialNonnegPolyTupleRat f ↔
      (∀ i, MvPolynomial.IsNonnegCoeff (f i)) ∧ ∃ i, MvPolynomial.IsPosCoeff (f i) := by
  rw [isNontrivialNonnegPolyTupleRat_def]
  refine and_congr_right fun hf ↦ ?_
  constructor
  · intro hne
    have hex : ∃ i, f i ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (funext h)
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, hf i, hi⟩
  · rintro ⟨i, hi⟩ hzero
    exact hi.2 (congr_fun hzero i)

/-- A rational tuple satisfies `IsNontrivialNonnegPolyTupleRat` if and only if every component has
non-negative coefficients and some coordinate has a strictly positive rational coefficient. -/
theorem isNontrivialNonnegPolyTupleRat_iff_exists_pos_coeff {k n : ℕ}
    {f : Fin n → MvPolynomial (Fin k) ℚ} :
    IsNontrivialNonnegPolyTupleRat f ↔
      (∀ i, MvPolynomial.IsNonnegCoeff (f i)) ∧
        ∃ (i : Fin n) (m : Fin k →₀ ℕ), 0 < (f i).coeff m := by
  rw [isNontrivialNonnegPolyTupleRat_iff_exists_isPosCoeff]
  refine and_congr_right fun hf ↦ ?_
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨m, hm⟩ := hi.1.exists_coeff_pos_of_ne_zero hi.2
    exact ⟨i, m, hm⟩
  · rintro ⟨i, m, hm⟩
    refine ⟨i, hf i, fun hzero ↦ ?_⟩
    simp only [hzero, AddMonoidAlgebra.coeff_zero] at hm
    exact lt_irrefl 0 hm

/-- A real multivariate polynomial $f \in \mathbb{R}[X_1, \dots, X_k]$ has rational coefficients if
it lies in the image of `ratToRealPoly`. -/
def IsRatPoly {k : ℕ} (f : MvPolynomial (Fin k) ℝ) : Prop :=
  ∃ g : MvPolynomial (Fin k) ℚ, ratToRealPoly g = f

theorem isRatPoly_def {k : ℕ} (f : MvPolynomial (Fin k) ℝ) :
    IsRatPoly f ↔ ∃ g : MvPolynomial (Fin k) ℚ, ratToRealPoly g = f := Iff.rfl

/-- Every polynomial cast from $\mathbb{Q}[X_1, \dots, X_k]$ satisfies `IsRatPoly`. -/
theorem isRatPoly_ratToRealPoly {k : ℕ} (g : MvPolynomial (Fin k) ℚ) :
    IsRatPoly (ratToRealPoly g) := ⟨g, rfl⟩

/-- The zero polynomial has rational coefficients. -/
theorem IsRatPoly.zero {k : ℕ} : IsRatPoly (0 : MvPolynomial (Fin k) ℝ) :=
  ⟨0, map_zero ratToRealPoly⟩

/-- The constant polynomial $1$ has rational coefficients. -/
theorem IsRatPoly.one {k : ℕ} : IsRatPoly (1 : MvPolynomial (Fin k) ℝ) :=
  ⟨1, map_one ratToRealPoly⟩

/-- Rational-coefficient polynomials are closed under addition. -/
theorem IsRatPoly.add {k : ℕ} {f₁ f₂ : MvPolynomial (Fin k) ℝ}
    (hf₁ : IsRatPoly f₁) (hf₂ : IsRatPoly f₂) :
    IsRatPoly (f₁ + f₂) := by
  obtain ⟨g₁, rfl⟩ := hf₁
  obtain ⟨g₂, rfl⟩ := hf₂
  exact ⟨g₁ + g₂, map_add ratToRealPoly g₁ g₂⟩

/-- Rational-coefficient polynomials are closed under negation. -/
theorem IsRatPoly.neg {k : ℕ} {f : MvPolynomial (Fin k) ℝ} (hf : IsRatPoly f) :
    IsRatPoly (-f) := by
  obtain ⟨g, rfl⟩ := hf
  exact ⟨-g, map_neg ratToRealPoly g⟩

/-- Rational-coefficient polynomials are closed under subtraction. -/
theorem IsRatPoly.sub {k : ℕ} {f₁ f₂ : MvPolynomial (Fin k) ℝ}
    (hf₁ : IsRatPoly f₁) (hf₂ : IsRatPoly f₂) :
    IsRatPoly (f₁ - f₂) := by
  obtain ⟨g₁, rfl⟩ := hf₁
  obtain ⟨g₂, rfl⟩ := hf₂
  exact ⟨g₁ - g₂, map_sub ratToRealPoly g₁ g₂⟩

/-- Rational-coefficient polynomials are closed under multiplication. -/
theorem IsRatPoly.mul {k : ℕ} {f₁ f₂ : MvPolynomial (Fin k) ℝ}
    (hf₁ : IsRatPoly f₁) (hf₂ : IsRatPoly f₂) :
    IsRatPoly (f₁ * f₂) := by
  obtain ⟨g₁, rfl⟩ := hf₁
  obtain ⟨g₂, rfl⟩ := hf₂
  exact ⟨g₁ * g₂, map_mul ratToRealPoly g₁ g₂⟩

/-- Each variable $X_j$ has rational coefficients. -/
theorem IsRatPoly.X {k : ℕ} (j : Fin k) :
    IsRatPoly (MvPolynomial.X j : MvPolynomial (Fin k) ℝ) :=
  ⟨MvPolynomial.X j, ratToRealPoly_X j⟩

/-- An $n$-tuple of real multivariate polynomials has rational coefficients if it lies in the image
of `ratToRealPolyTuple`. -/
def IsRatPolyTuple {k n : ℕ} (f : Fin n → MvPolynomial (Fin k) ℝ) : Prop :=
  ∃ g : Fin n → MvPolynomial (Fin k) ℚ, ratToRealPolyTuple g = f

theorem isRatPolyTuple_def {k n : ℕ} (f : Fin n → MvPolynomial (Fin k) ℝ) :
    IsRatPolyTuple f ↔ ∃ g : Fin n → MvPolynomial (Fin k) ℚ, ratToRealPolyTuple g = f := Iff.rfl

/-- Every tuple cast from $(\mathbb{Q}[X_1, \dots, X_k])^n$ satisfies `IsRatPolyTuple`. -/
theorem isRatPolyTuple_ratToRealPolyTuple {k n : ℕ} (g : Fin n → MvPolynomial (Fin k) ℚ) :
    IsRatPolyTuple (ratToRealPolyTuple g) := ⟨g, rfl⟩

/-- A polynomial tuple satisfies `IsRatPolyTuple` if and only if each of its components satisfies
`IsRatPoly`. -/
theorem isRatPolyTuple_iff_forall {k n : ℕ} {f : Fin n → MvPolynomial (Fin k) ℝ} :
    IsRatPolyTuple f ↔ ∀ i, IsRatPoly (f i) := by
  constructor
  · rintro ⟨g, rfl⟩ i
    exact ⟨g i, rfl⟩
  · intro hf
    choose g hg using hf
    exact ⟨g, funext hg⟩

/-- The zero polynomial tuple has rational coefficients. -/
theorem IsRatPolyTuple.zero {k n : ℕ} :
    IsRatPolyTuple (0 : Fin n → MvPolynomial (Fin k) ℝ) :=
  ⟨0, ratToRealPolyTuple_zero⟩

/-- Rational-coefficient polynomial tuples are closed under addition. -/
theorem IsRatPolyTuple.add {k n : ℕ} {f₁ f₂ : Fin n → MvPolynomial (Fin k) ℝ}
    (hf₁ : IsRatPolyTuple f₁) (hf₂ : IsRatPolyTuple f₂) :
    IsRatPolyTuple (f₁ + f₂) := by
  obtain ⟨g₁, rfl⟩ := hf₁
  obtain ⟨g₂, rfl⟩ := hf₂
  exact ⟨g₁ + g₂, ratToRealPolyTuple_add g₁ g₂⟩

/-- Rational-coefficient polynomial tuples are closed under negation. -/
theorem IsRatPolyTuple.neg {k n : ℕ} {f : Fin n → MvPolynomial (Fin k) ℝ}
    (hf : IsRatPolyTuple f) :
    IsRatPolyTuple (-f) := by
  obtain ⟨g, rfl⟩ := hf
  exact ⟨-g, ratToRealPolyTuple_neg g⟩

/-- Rational-coefficient polynomial tuples are closed under subtraction. -/
theorem IsRatPolyTuple.sub {k n : ℕ} {f₁ f₂ : Fin n → MvPolynomial (Fin k) ℝ}
    (hf₁ : IsRatPolyTuple f₁) (hf₂ : IsRatPolyTuple f₂) :
    IsRatPolyTuple (f₁ - f₂) := by
  obtain ⟨g₁, rfl⟩ := hf₁
  obtain ⟨g₂, rfl⟩ := hf₂
  exact ⟨g₁ - g₂, ratToRealPolyTuple_sub g₁ g₂⟩

/-- Rational-coefficient polynomial tuples are closed under multiplication by a
rational-coefficient polynomial. -/
theorem IsRatPolyTuple.smul {k n : ℕ} {p : MvPolynomial (Fin k) ℝ} (hp : IsRatPoly p)
    {f : Fin n → MvPolynomial (Fin k) ℝ} (hf : IsRatPolyTuple f) :
    IsRatPolyTuple (p • f) := by
  obtain ⟨q, rfl⟩ := hp
  obtain ⟨g, rfl⟩ := hf
  exact ⟨q • g, ratToRealPolyTuple_smul q g⟩

end Papers.arxiv_2302_01003
