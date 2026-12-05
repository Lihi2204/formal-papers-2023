module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Eddie Nijholt, Bob
   Rink, "Higher order interactions lead to "reluctant" synchrony breaking", arXiv:2311.17186,
   https://arxiv.org/abs/2311.17186, DOI: https://doi.org/10.1098/rspa.2023.0945. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Alternating Polynomials and Half-Symmetric Slice Invariants

Formalization of the algebraic and polynomial machinery underlying reluctant synchrony-breaking
in augmented hypernetworks from Sören von der Gracht, Eddie Nijholt, and Bob Rink,
*Higher order interactions lead to "reluctant" synchrony breaking* (`arXiv:2311.17186v2`).

Given $k + 1$ core node variables $x = (x_0, \dots, x_k)$, the $(k + 1)!$ augmenting hyperedges of
order $k$ are indexed by the symmetric group $S_{k + 1}$, partitioned into even permutations
$S^0_{k + 1}$ (`Hypernetwork.EvenPerm`) and odd permutations $S^1_{k + 1}$ (`Hypernetwork.OddPerm`).
Each permutation $\sigma \in S_{k + 1}$ selects the ordered $k$-tuple of source variables
$x_\sigma = (x_{\sigma(1)}, \dots, x_{\sigma(k)})$ omitting $x_{\sigma(0)}$
(`Hypernetwork.permSlice`, `Hypernetwork.evenSlice`, `Hypernetwork.oddSlice`).

## Main declarations

- **Even and odd permutation carriers**:
  - `Hypernetwork.EvenPerm`, `Hypernetwork.OddPerm`: subtypes of `Equiv.Perm (Fin n)` of sign
    $+1$ and $-1$.
  - `Hypernetwork.oddPermEquiv`: explicit bijection `EvenPerm (k + 1) ≃ OddPerm (k + 1)` for
    $1 \le k$ via left-multiplication by the transposition $(0\; 1)$.
  - `Hypernetwork.two_mul_card_evenPerm`, `Hypernetwork.card_evenPerm_eq_card_oddPerm`,
    `Hypernetwork.card_evenPerm`, `Hypernetwork.card_oddPerm`: cardinality identities
    $2 \cdot \#S^0_{k + 1} = (k + 1)!$ and $\#S^0_{k + 1} = \#S^1_{k + 1}$.
- **Hyperedge input slices and half-symmetric maps**:
  - `Hypernetwork.permSlice`, `Hypernetwork.evenSlice`, `Hypernetwork.oddSlice`: ordered $k$-tuples
    $x_\sigma = (x_{\sigma(1)}, \dots, x_{\sigma(k)})$ over all, even, and odd permutations.
  - `Hypernetwork.IsHalfPermInvariant`, `Hypernetwork.evalOdd`, `Hypernetwork.evalOdd_eq_of_equiv`:
    invariance of $Q$ under all permutations of its $\#S^0_{k + 1}$ inputs and canonical transport
    to $S^1_{k + 1}$-indexed inputs independent of the chosen bijection
    $S^0_{k + 1} \simeq S^1_{k + 1}$.
  - `Hypernetwork.evenSlice_eq_evalOdd_of_eq`: equality $Q(x_{S^0}) = Q(x_{S^1})$ on any vector
    with a repeated coordinate $x_i = x_j$ ($i \ne j$), for arbitrary (not necessarily polynomial)
    half-permutation-invariant maps $Q$.
- **Vandermonde divisibility and half-symmetric polynomial factorization**:
  - `Hypernetwork.vandermondePoly`, `Hypernetwork.eval_vandermondePoly`,
    `Hypernetwork.det_vandermonde_eq_prod`, `Hypernetwork.vandermondePoly_ne_zero`,
    `Hypernetwork.totalDegree_vandermondePoly`: the Vandermonde polynomial
    $\prod_{i > j} (X_i - X_j)$, its evaluation, determinant identity, nonvanishing, and total
    degree $n(n - 1)/2$.
  - `Hypernetwork.exists_eq_mul_vandermondePoly_iff`,
    `Hypernetwork.totalDegree_of_eq_mul_vandermondePoly`,
    `Hypernetwork.exists_eq_mul_vandermondePoly_real_iff`: Cauchy's diagonal-vanishing
    characterization of divisibility by the Vandermonde polynomial over any commutative ring and
    pointwise over $\mathbb{R}$.
  - `Hypernetwork.IsHalfSymmetricPoly`, `Hypernetwork.evalHalfPoly`,
    `Hypernetwork.isHalfPermInvariant_evalHalfPoly_iff`, `Hypernetwork.IsPolynomialSliceMap`,
    `Hypernetwork.diffSubstPoly`: polynomial representation of half-symmetric slice functions.
  - `Hypernetwork.exists_mul_vandermondePoly_of_isHalfSymmetricPoly`,
    `Hypernetwork.totalDegree_add_le_of_diffSubstPoly_eq_mul`,
    `Hypernetwork.totalDegree_le_of_diffSubstPoly_eq_mul`,
    `Hypernetwork.exists_poly_factorization_of_isHalfPermInvariant`: Vandermonde factorization of
    $Q(x_{S^0}) - Q(x_{S^1})$.
- **Staircase polynomial and exact Vandermonde realization**:
  - `Hypernetwork.staircasePoly`, `Hypernetwork.staircaseFun`,
    `Hypernetwork.evalHalfPoly_staircasePoly`, `Hypernetwork.isHalfSymmetricPoly_staircasePoly`,
    `Hypernetwork.isHalfPermInvariant_staircaseFun`,
    `Hypernetwork.isPolynomialSliceMap_staircaseFun`,
    `Hypernetwork.totalDegree_staircasePoly_le`: the staircase polynomial $P_{(k)}$ of degree at
    most $k(k + 1)/2$.
  - `Hypernetwork.diffSubstPoly_staircasePoly`,
    `Hypernetwork.staircaseFun_evenSlice_sub_oddSlice`: exact identity
    $P_{(k)}(x_{S^0}) - P_{(k)}(x_{S^1}) = \prod_{i > j} (x_i - x_j)$.
- **Orbit sums for $k \ge 2$ and Zariski open-density**:
  - `Hypernetwork.factorial_div_two_pos`, `Hypernetwork.sum_evenSlice_apply`,
    `Hypernetwork.sum_oddSlice_apply`,
    `Hypernetwork.exists_const_mul_sum_of_isHomogeneous_one`: uniform fiber size $k!/2$ for fixed
    slot evaluation when $k \ge 2$ and equality of homogeneous degree-$1$ half-symmetric evaluations
    on even and odd slices.
  - `Hypernetwork.isOpen_mvPoly_eval_ne_zero`, `Hypernetwork.dense_mvPoly_eval_ne_zero`: openness
    and density of the nonvanishing locus of a nonzero real multivariate polynomial.

## Source correspondence

- Augmented hyperedge indexing over $S^0_{k + 1}$ and $S^1_{k + 1}$ (Section 3, lines 393–434):
  `Hypernetwork.EvenPerm`, `Hypernetwork.OddPerm`, `Hypernetwork.oddPermEquiv`,
  `Hypernetwork.permSlice`, `Hypernetwork.evenSlice`, `Hypernetwork.oddSlice`,
  `Hypernetwork.evalOdd`, `Hypernetwork.evalOdd_eq_of_equiv`.
- Equation `\label{eq:powersumsym1}`: `Hypernetwork.staircasePoly`, `Hypernetwork.staircaseFun`.
- Lemma `\label{lem:formain1}`:
  `Hypernetwork.exists_mul_vandermondePoly_of_isHalfSymmetricPoly`,
  `Hypernetwork.exists_poly_factorization_of_isHalfPermInvariant`.
- Remark `\label{remk-samecompogivesamy}`:
  `Hypernetwork.evenSlice_eq_evalOdd_of_eq`,
  `Hypernetwork.exists_eq_mul_vandermondePoly_iff`,
  `Hypernetwork.exists_eq_mul_vandermondePoly_real_iff`.
- Lemma `\label{lem:formain2}`:
  `Hypernetwork.diffSubstPoly_staircasePoly`,
  `Hypernetwork.staircaseFun_evenSlice_sub_oddSlice`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_17186.Hypernetwork

/-! ### Even and odd permutation carriers -/

/-- Even permutations of `Fin n`, modeling the alternating subset $S^0_n$ of permutations of
sign $+1$. -/
abbrev EvenPerm (n : ℕ) : Type :=
  {σ : Equiv.Perm (Fin n) // Equiv.Perm.sign σ = 1}

/-- Odd permutations of `Fin n`, modeling the coset $S^1_n$ of permutations of sign $-1$. -/
abbrev OddPerm (n : ℕ) : Type :=
  {σ : Equiv.Perm (Fin n) // Equiv.Perm.sign σ = -1}

/-- Explicit bijection between even and odd permutations of `Fin (k + 1)` for `1 ≤ k`, given by
left-multiplication with the transposition swapping `0` and `1`. -/
def oddPermEquiv {k : ℕ} (hk : 1 ≤ k) : EvenPerm (k + 1) ≃ OddPerm (k + 1) where
  toFun σ :=
    ⟨Equiv.swap (⟨0, by omega⟩ : Fin (k + 1)) ⟨1, by omega⟩ * σ.1, by
      have hne : (⟨0, by omega⟩ : Fin (k + 1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      rw [map_mul, Equiv.Perm.sign_swap hne, σ.2]
      decide⟩
  invFun σ :=
    ⟨Equiv.swap (⟨0, by omega⟩ : Fin (k + 1)) ⟨1, by omega⟩ * σ.1, by
      have hne : (⟨0, by omega⟩ : Fin (k + 1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      rw [map_mul, Equiv.Perm.sign_swap hne, σ.2]
      decide⟩
  left_inv σ := by
    ext1
    simp [← mul_assoc]
  right_inv σ := by
    ext1
    simp [← mul_assoc]

@[simp, grind =]
theorem oddPermEquiv_apply {k : ℕ} (hk : 1 ≤ k) (σ : EvenPerm (k + 1)) :
    (oddPermEquiv hk σ).1 = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ * σ.1 := by
  rfl

@[simp, grind =]
theorem oddPermEquiv_symm_apply {k : ℕ} (hk : 1 ≤ k) (σ : OddPerm (k + 1)) :
    ((oddPermEquiv hk).symm σ).1 = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ * σ.1 := by
  rfl

private theorem card_evenPerm_add_card_oddPerm (n : ℕ) :
    Fintype.card (EvenPerm n) + Fintype.card (OddPerm n) = n.factorial := by
  have heven : Fintype.card (EvenPerm n) =
      (Equiv.Perm.ofSign (α := Fin n) 1).card := by
    rw [Fintype.card_of_subtype (Equiv.Perm.ofSign 1) (fun _ ↦ Equiv.Perm.mem_ofSign)]
  have hodd : Fintype.card (OddPerm n) =
      (Equiv.Perm.ofSign (α := Fin n) (-1)).card := by
    rw [Fintype.card_of_subtype (Equiv.Perm.ofSign (-1)) (fun _ ↦ Equiv.Perm.mem_ofSign)]
  rw [heven, hodd, ← Finset.card_disjUnion _ _ Equiv.Perm.ofSign_disjoint,
    Equiv.Perm.ofSign_disjUnion, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- For `1 ≤ k`, even and odd permutations of `Fin (k + 1)` have equal cardinality. -/
theorem card_evenPerm_eq_card_oddPerm {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (EvenPerm (k + 1)) = Fintype.card (OddPerm (k + 1)) :=
  Fintype.card_congr (oddPermEquiv hk)

/-- For `1 ≤ k`, twice the number of even permutations of `Fin (k + 1)` equals `(k + 1)!`. -/
theorem two_mul_card_evenPerm {k : ℕ} (hk : 1 ≤ k) :
    2 * Fintype.card (EvenPerm (k + 1)) = (k + 1).factorial := by
  have hsum := card_evenPerm_add_card_oddPerm (k + 1)
  have heq := card_evenPerm_eq_card_oddPerm hk
  omega

/-- For `1 ≤ k`, the number of even permutations of `Fin (k + 1)` is `(k + 1)! / 2`. -/
theorem card_evenPerm {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (EvenPerm (k + 1)) = (k + 1).factorial / 2 := by
  have h := two_mul_card_evenPerm hk
  omega

/-- For `1 ≤ k`, the number of odd permutations of `Fin (k + 1)` is `(k + 1)! / 2`. -/
theorem card_oddPerm {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (OddPerm (k + 1)) = (k + 1).factorial / 2 := by
  rw [← card_evenPerm_eq_card_oddPerm hk, card_evenPerm hk]

/-! ### Hyperedge input slices and half-symmetric maps -/

/-- The source-variable slice $x_\sigma = (x_{\sigma(1)}, \dots, x_{\sigma(k)})$ associated to a
state vector `x : Fin (k + 1) → α` and permutation `σ`, omitting `x (σ 0)`. -/
def permSlice {k : ℕ} {α : Type*} (x : Fin (k + 1) → α)
    (σ : Equiv.Perm (Fin (k + 1))) : Fin k → α :=
  fun j ↦ x (σ j.succ)

theorem permSlice_def {k : ℕ} {α : Type*} (x : Fin (k + 1) → α)
    (σ : Equiv.Perm (Fin (k + 1))) :
    permSlice x σ = fun j ↦ x (σ j.succ) := by
  rfl

@[simp, grind =]
theorem permSlice_apply {k : ℕ} {α : Type*} (x : Fin (k + 1) → α)
    (σ : Equiv.Perm (Fin (k + 1))) (j : Fin k) :
    permSlice x σ j = x (σ j.succ) := by
  rfl

/-- The family of source-variable slices $\bigoplus_{\sigma \in S^0_{k+1}} x_\sigma$ indexed by
even permutations. -/
def evenSlice {k : ℕ} {α : Type*} (x : Fin (k + 1) → α) : EvenPerm (k + 1) → Fin k → α :=
  fun σ ↦ permSlice x σ.1

theorem evenSlice_def {k : ℕ} {α : Type*} (x : Fin (k + 1) → α) :
    evenSlice x = fun σ ↦ permSlice x σ.1 := by
  rfl

@[simp, grind =]
theorem evenSlice_apply {k : ℕ} {α : Type*} (x : Fin (k + 1) → α) (σ : EvenPerm (k + 1)) :
    evenSlice x σ = permSlice x σ.1 := by
  rfl

/-- The family of source-variable slices $\bigoplus_{\sigma \in S^1_{k+1}} x_\sigma$ indexed by
odd permutations. -/
def oddSlice {k : ℕ} {α : Type*} (x : Fin (k + 1) → α) : OddPerm (k + 1) → Fin k → α :=
  fun σ ↦ permSlice x σ.1

theorem oddSlice_def {k : ℕ} {α : Type*} (x : Fin (k + 1) → α) :
    oddSlice x = fun σ ↦ permSlice x σ.1 := by
  rfl

@[simp, grind =]
theorem oddSlice_apply {k : ℕ} {α : Type*} (x : Fin (k + 1) → α) (σ : OddPerm (k + 1)) :
    oddSlice x σ = permSlice x σ.1 := by
  rfl

/-- Invariance of a map `Q : (EvenPerm (k + 1) → α) → β` under arbitrary permutations of its
`EvenPerm (k + 1)`-indexed arguments. -/
def IsHalfPermInvariant {k : ℕ} {α β : Type*} (Q : (EvenPerm (k + 1) → α) → β) : Prop :=
  ∀ (π : Equiv.Perm (EvenPerm (k + 1))) (X : EvenPerm (k + 1) → α), Q (X ∘ π) = Q X

theorem isHalfPermInvariant_def {k : ℕ} {α β : Type*} (Q : (EvenPerm (k + 1) → α) → β) :
    IsHalfPermInvariant Q =
      ∀ (π : Equiv.Perm (EvenPerm (k + 1))) (X : EvenPerm (k + 1) → α), Q (X ∘ π) = Q X := by
  rfl

@[simp, grind =]
theorem isHalfPermInvariant_iff {k : ℕ} {α β : Type*} {Q : (EvenPerm (k + 1) → α) → β} :
    IsHalfPermInvariant Q ↔
      ∀ (π : Equiv.Perm (EvenPerm (k + 1))) (X : EvenPerm (k + 1) → α), Q (X ∘ π) = Q X := by
  rfl

/-- Evaluation of a map `Q : (EvenPerm (k + 1) → α) → β` on an `OddPerm (k + 1)`-indexed family via
`oddPermEquiv hk`. When `Q` satisfies `IsHalfPermInvariant Q`, this value is independent of the
chosen bijection `EvenPerm (k + 1) ≃ OddPerm (k + 1)`. -/
def evalOdd {k : ℕ} {α β : Type*} (hk : 1 ≤ k) (Q : (EvenPerm (k + 1) → α) → β)
    (Y : OddPerm (k + 1) → α) : β :=
  Q (Y ∘ oddPermEquiv hk)

theorem evalOdd_def {k : ℕ} {α β : Type*} (hk : 1 ≤ k) (Q : (EvenPerm (k + 1) → α) → β)
    (Y : OddPerm (k + 1) → α) :
    evalOdd hk Q Y = Q (Y ∘ oddPermEquiv hk) := by
  rfl

/-- For any half-permutation-invariant map `Q`, `evalOdd hk Q Y` agrees with `Q (Y ∘ φ)` for every
bijection `φ : EvenPerm (k + 1) ≃ OddPerm (k + 1)`. -/
theorem evalOdd_eq_of_equiv {k : ℕ} {α β : Type*} (hk : 1 ≤ k)
    {Q : (EvenPerm (k + 1) → α) → β} (hQ : IsHalfPermInvariant Q) (Y : OddPerm (k + 1) → α)
    (φ : EvenPerm (k + 1) ≃ OddPerm (k + 1)) :
    evalOdd hk Q Y = Q (Y ∘ φ) := by
  let π : Equiv.Perm (EvenPerm (k + 1)) := (oddPermEquiv hk).trans φ.symm
  have hcomp : (Y ∘ φ) ∘ π = Y ∘ oddPermEquiv hk := by
    ext σ
    simp [π]
  rw [evalOdd_def, ← hcomp, isHalfPermInvariant_iff.mp hQ π (Y ∘ φ)]

private def swapOddPermEquiv {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    EvenPerm n ≃ OddPerm n where
  toFun σ := ⟨Equiv.swap i j * σ.1, by simp [Equiv.Perm.sign_swap hij, σ.2]⟩
  invFun σ := ⟨Equiv.swap i j * σ.1, by simp [Equiv.Perm.sign_swap hij, σ.2]⟩
  left_inv σ := by
    ext1
    simp [← mul_assoc]
  right_inv σ := by
    ext1
    simp [← mul_assoc]

/-- Any half-permutation-invariant map `Q` (not necessarily polynomial) takes the same value on the
even-slice and odd-slice families whenever `x` has two equal coordinates at distinct indices. -/
theorem evenSlice_eq_evalOdd_of_eq {k : ℕ} {α β : Type*} (hk : 1 ≤ k)
    {Q : (EvenPerm (k + 1) → Fin k → α) → β} (hQ : IsHalfPermInvariant Q)
    {x : Fin (k + 1) → α} (hx : ∃ i j : Fin (k + 1), i ≠ j ∧ x i = x j) :
    Q (evenSlice x) = evalOdd hk Q (oddSlice x) := by
  rcases hx with ⟨i, j, hij, hxij⟩
  rw [evalOdd_eq_of_equiv hk hQ (oddSlice x) (swapOddPermEquiv hij)]
  congr 1
  ext σ r
  simp only [evenSlice_apply, permSlice_apply, Function.comp_apply, oddSlice_apply,
    swapOddPermEquiv, Equiv.coe_fn_mk, Equiv.Perm.coe_mul]
  by_cases h1 : σ.1 r.succ = i
  · rw [h1, Equiv.swap_apply_left, hxij]
  · by_cases h2 : σ.1 r.succ = j
    · rw [h2, Equiv.swap_apply_right, hxij]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-! ### Vandermonde polynomial and Cauchy's diagonal-vanishing divisibility -/

/-- The Vandermonde multivariate polynomial $\prod_{i} \prod_{j < i} (X_i - X_j)$ in `n` variables
over `R`. -/
noncomputable def vandermondePoly (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial (Fin n) R :=
  ∏ i : Fin n, ∏ j ∈ Finset.Iio i, (MvPolynomial.X i - MvPolynomial.X j)

theorem vandermondePoly_def (R : Type*) [CommRing R] (n : ℕ) :
    vandermondePoly R n =
      ∏ i : Fin n, ∏ j ∈ Finset.Iio i, (MvPolynomial.X i - MvPolynomial.X j) := by
  rfl

@[simp, grind =]
theorem eval_vandermondePoly {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) :
    MvPolynomial.eval x (vandermondePoly R n) =
      ∏ i : Fin n, ∏ j ∈ Finset.Iio i, (x i - x j) := by
  simp [vandermondePoly_def]

/-- The determinant of the Vandermonde matrix `Matrix.vandermonde x` equals the product
$\prod_{i} \prod_{j < i} (x_i - x_j)$. -/
theorem det_vandermonde_eq_prod {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) :
    Matrix.det (Matrix.vandermonde x) = ∏ i : Fin n, ∏ j ∈ Finset.Iio i, (x i - x j) := by
  rw [Matrix.det_vandermonde]
  have h1 : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i)) =
      ∏ i : Fin n, ∏ j : Fin n, if i < j then x j - x i else 1 := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext j
    simp
  have h2 : (∏ j : Fin n, ∏ i ∈ Finset.Iio j, (x j - x i)) =
      ∏ j : Fin n, ∏ i : Fin n, if i < j then x j - x i else 1 := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext i
    simp
  rw [h1, h2, Finset.prod_comm]

private theorem det_vandermonde_X (R : Type*) [CommRing R] (n : ℕ) :
    Matrix.det (Matrix.vandermonde (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R)) =
      vandermondePoly R n :=
  det_vandermonde_eq_prod _

private theorem coeff_staircase_vandermondePoly (R : Type*) [CommRing R] (n : ℕ) :
    (vandermondePoly R n).coeff (Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ (i : ℕ)) = 1 := by
  classical
  let d₀ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ (i : ℕ)
  change (vandermondePoly R n).coeff d₀ = 1
  rw [← det_vandermonde_X, Matrix.det_apply', MvPolynomial.coeff_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (∏ i : Fin n, (Matrix.vandermonde (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R))
          (σ i) i) =
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ ((σ.symm i : Fin n) : ℕ)) 1 := by
    intro σ
    simp only [Matrix.vandermonde_apply]
    rw [← σ.symm.prod_comp]
    simp only [Equiv.apply_symm_apply]
    have hmon_prod : ∀ s : Finset (Fin n),
        (∏ j ∈ s,
          (MvPolynomial.X j : MvPolynomial (Fin n) R) ^ ((σ.symm j : Fin n) : ℕ)) =
          MvPolynomial.monomial
            (∑ j ∈ s, Finsupp.single j ((σ.symm j : Fin n) : ℕ)) 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s has ih =>
        rw [Finset.prod_insert has, Finset.sum_insert has, ih, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hmon_prod Finset.univ]
    apply congr_arg (fun d ↦ MvPolynomial.monomial d (1 : R))
    ext j
    have hsum_apply :
        (∑ x : Fin n, Finsupp.single x ((σ.symm x : Fin n) : ℕ)) j =
          ∑ x : Fin n, Finsupp.single x ((σ.symm x : Fin n) : ℕ) j := by simp
    rw [hsum_apply, Finsupp.coe_equivFunOnFinite_symm,
      Finset.sum_eq_single j (fun b _ hbj ↦ Finsupp.single_eq_of_ne hbj.symm) (by simp),
      Finsupp.single_eq_same]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · rw [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, hterm 1]
    have hd : (Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ (((1 : Equiv.Perm (Fin n)).symm i :
        Fin n) : ℕ)) = d₀ := rfl
    simp [hd]
  · intro σ _ hσ1
    rw [hterm σ]
    have hne_d :
        (Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ ((σ.symm i : Fin n) : ℕ)) ≠ d₀ := by
      intro heq
      apply hσ1
      ext i
      have hi := congr_fun (congr_arg Finsupp.equivFunOnFinite heq) (σ i)
      simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply, d₀] at hi
      exact hi.symm
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
      simp [hs, hne_d]
  · simp

/-- Over a nontrivial commutative ring, `vandermondePoly R n` is nonzero. -/
theorem vandermondePoly_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    vandermondePoly R n ≠ 0 := by
  intro h
  have hc := coeff_staircase_vandermondePoly R n
  simp [h] at hc

private theorem sum_fin_val (n : ℕ) : ∑ i : Fin n, (i : ℕ) = n * (n - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ m) n]
  exact Finset.sum_range_id n

/-- Over a nontrivial commutative ring, the total degree of `vandermondePoly R n` is
`n * (n - 1) / 2`. -/
@[simp]
theorem totalDegree_vandermondePoly (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    (vandermondePoly R n).totalDegree = n * (n - 1) / 2 := by
  apply le_antisymm
  · rw [vandermondePoly_def]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    have hinner : ∀ i : Fin n,
        (∏ j ∈ Finset.Iio i,
          (MvPolynomial.X i - MvPolynomial.X j :
            MvPolynomial (Fin n) R)).totalDegree ≤ (i : ℕ) := by
      intro i
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      have hfactor : ∀ j ∈ Finset.Iio i,
          (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin n) R).totalDegree ≤ 1 := by
        intro j _
        rw [sub_eq_add_neg]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · simp
        · rw [show (-MvPolynomial.X j : MvPolynomial (Fin n) R) = (-1 : R) • MvPolynomial.X j by
            simp]
          exact (MvPolynomial.totalDegree_smul_le _ _).trans (by simp)
      refine (Finset.sum_le_sum hfactor).trans ?_
      simp
    exact (Finset.sum_le_sum fun i _ ↦ hinner i).trans (sum_fin_val n).le
  · let d₀ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ (i : ℕ)
    have hmem : d₀ ∈ (vandermondePoly R n).support := by
      rw [MvPolynomial.mem_support_iff, coeff_staircase_vandermondePoly]
      exact one_ne_zero
    have hle := MvPolynomial.le_totalDegree hmem
    have hsum : (d₀.sum fun _ e ↦ e) = n * (n - 1) / 2 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      simpa [d₀] using sum_fin_val n
    rwa [hsum] at hle

private theorem isRegular_X_sub_X {R : Type*} [CommRing R] {σ : Type*}
    {u v : σ} (huv : u ≠ v) :
    IsRegular (MvPolynomial.X u - MvPolynomial.X v : MvPolynomial σ R) := by
  classical
  let e : MvPolynomial σ R ≃+* Polynomial (MvPolynomial {x : σ // x ≠ u} R) :=
    ((MvPolynomial.renameEquiv R (Equiv.optionSubtypeNe u).symm).trans
      (MvPolynomial.optionEquivLeft R {x : σ // x ≠ u})).toRingEquiv
  have he : e (MvPolynomial.X u - MvPolynomial.X v) =
      Polynomial.X - Polynomial.C (MvPolynomial.X ⟨v, huv.symm⟩) := by
    simp [e, map_sub, MvPolynomial.renameEquiv_apply, huv.symm]
  have hreg : IsRegular (e (MvPolynomial.X u - MvPolynomial.X v)) := by
    rw [he]
    exact (Polynomial.monic_X_sub_C _).isRegular
  constructor
  · intro a b hab
    apply e.injective
    apply hreg.left
    simpa only [map_mul] using congr_arg e hab
  · intro a b hab
    apply e.injective
    apply hreg.right
    simpa only [map_mul] using congr_arg e hab

private theorem X_sub_X_dvd_of_rename_update_eq_zero {R : Type*} [CommRing R] {σ : Type*}
    [DecidableEq σ] {u v : σ} (huv : u ≠ v) {Q : MvPolynomial σ R}
    (hQ : MvPolynomial.rename (Function.update id u v) Q = 0) :
    (MvPolynomial.X u - MvPolynomial.X v) ∣ Q := by
  let e : MvPolynomial σ R ≃ₐ[R] Polynomial (MvPolynomial {x : σ // x ≠ u} R) :=
    (MvPolynomial.renameEquiv R (Equiv.optionSubtypeNe u).symm).trans
      (MvPolynomial.optionEquivLeft R {x : σ // x ≠ u})
  let a : MvPolynomial {x : σ // x ≠ u} R := MvPolynomial.X ⟨v, huv.symm⟩
  have he_sub : e (MvPolynomial.X u - MvPolynomial.X v) = Polynomial.X - Polynomial.C a := by
    simp [e, a, map_sub, MvPolynomial.renameEquiv_apply, huv.symm]
  suffices hdvd : e (MvPolynomial.X u - MvPolynomial.X v) ∣ e Q by
    rcases hdvd with ⟨B, hB⟩
    exact ⟨e.symm B, e.injective (by simpa [map_mul] using hB)⟩
  rw [he_sub, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
  apply MvPolynomial.rename_injective Subtype.val Subtype.val_injective
  rw [map_zero, ← Polynomial.coe_aeval_eq_eval]
  let φ : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
    (MvPolynomial.rename Subtype.val).comp
      (((Polynomial.aeval a).restrictScalars R).comp e.toAlgHom)
  have hφ : φ = MvPolynomial.rename (Function.update id u v) := by
    apply MvPolynomial.algHom_ext
    intro w
    by_cases hwu : w = u
    · subst hwu
      simp [φ, e, a, MvPolynomial.renameEquiv_apply]
    · simp [φ, e, a, hwu, MvPolynomial.renameEquiv_apply]
  exact (DFunLike.congr_fun hφ Q).trans hQ

/-- Cauchy's diagonal-vanishing criterion over an arbitrary commutative ring: a multivariate
polynomial `P` is divisible by `vandermondePoly R n` if and only if specializing `X i ↦ X j`
annihilates `P` for every pair of distinct indices `i ≠ j`. -/
theorem exists_eq_mul_vandermondePoly_iff {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin n) R) :
    (∃ S : MvPolynomial (Fin n) R, P = S * vandermondePoly R n) ↔
      ∀ i j : Fin n, i ≠ j → MvPolynomial.rename (Function.update id i j) P = 0 := by
  constructor
  · rintro ⟨S, rfl⟩ i j hij
    let f : Fin n → Fin n := Function.update id i j
    have hfi : f i = j := Function.update_self i j id
    have hfj : f j = j := Function.update_of_ne hij.symm j id
    rw [map_mul]
    suffices hv : MvPolynomial.rename f (vandermondePoly R n) = 0 by
      rw [hv, mul_zero]
    rw [vandermondePoly_def, map_prod]
    rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
    · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_Iio.mpr hij_lt) ?_
      simp [hfi, hfj]
    · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_Iio.mpr hji_lt) ?_
      simp [hfi, hfj]
  · intro hvan
    let pairs : Finset (Fin n × Fin n) :=
      (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.2 < p.1
    have hprod_eq : (∏ p ∈ pairs,
        (MvPolynomial.X p.1 - MvPolynomial.X p.2 : MvPolynomial (Fin n) R)) =
        vandermondePoly R n := by
      rw [vandermondePoly_def, Finset.prod_filter, Finset.prod_product]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Finset.prod_filter]
      refine Finset.prod_congr ?_ fun _ _ ↦ rfl
      ext j
      simp
    suffices hdvd : ∀ s : Finset (Fin n × Fin n), (∀ p ∈ s, p.2 < p.1) →
        (∀ p ∈ s, MvPolynomial.rename (Function.update id p.1 p.2) P = 0) →
        (∏ p ∈ s, (MvPolynomial.X p.1 - MvPolynomial.X p.2)) ∣ P by
      have hpairs : (∏ p ∈ pairs, (MvPolynomial.X p.1 - MvPolynomial.X p.2)) ∣ P :=
        hdvd pairs (fun p hp ↦ (Finset.mem_filter.mp hp).2)
          (fun p hp ↦ hvan p.1 p.2 (Finset.mem_filter.mp hp).2.ne')
      rw [hprod_eq] at hpairs
      rcases hpairs with ⟨S, hS⟩
      exact ⟨S, by rw [hS, mul_comm]⟩
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ _
      simp
    | insert a t hat ih =>
      intro hlt hzero
      have ha_lt : a.2 < a.1 := hlt a (Finset.mem_insert_self a t)
      have ht_lt : ∀ p ∈ t, p.2 < p.1 :=
        fun p hp ↦ hlt p (Finset.mem_insert_of_mem hp)
      have ht_zero : ∀ p ∈ t, MvPolynomial.rename (Function.update id p.1 p.2) P = 0 :=
        fun p hp ↦ hzero p (Finset.mem_insert_of_mem hp)
      rcases ih ht_lt ht_zero with ⟨Q, hQ⟩
      let f : Fin n → Fin n := Function.update id a.1 a.2
      have hPa : MvPolynomial.rename f P = 0 := hzero a (Finset.mem_insert_self a t)
      rw [hQ, map_mul, map_prod] at hPa
      have hreg_prod : ∀ u : Finset (Fin n × Fin n),
          (∀ p ∈ u, f p.1 ≠ f p.2) →
          IsRegular (∏ p ∈ u,
            (MvPolynomial.X (f p.1) - MvPolynomial.X (f p.2) : MvPolynomial (Fin n) R)) := by
        intro u
        induction u using Finset.induction_on with
        | empty =>
          intro _
          rw [Finset.prod_empty]
          exact isRegular_one
        | insert p u hpu ihu =>
          intro hne
          rw [Finset.prod_insert hpu]
          exact (isRegular_X_sub_X (hne p (Finset.mem_insert_self p u))).mul
            (ihu fun q hq ↦ hne q (Finset.mem_insert_of_mem hq))
      have ht_fne : ∀ p ∈ t, f p.1 ≠ f p.2 := by
        intro p hp heq
        have hp_lt : p.2 < p.1 := ht_lt p hp
        have hpa : p ≠ a := fun h ↦ hat (h ▸ hp)
        by_cases h1 : p.1 = a.1
        · have h2 : p.2 ≠ a.1 := by omega
          simp only [f, h1, Function.update_self, Function.update_of_ne h2, id_eq] at heq
          exact hpa (Prod.ext h1 heq.symm)
        · by_cases h2 : p.2 = a.1
          · simp only [f, Function.update_of_ne h1, h2, Function.update_self, id_eq] at heq
            omega
          · simp only [f, Function.update_of_ne h1, Function.update_of_ne h2, id_eq] at heq
            omega
      have hQ_zero : MvPolynomial.rename f Q = 0 := by
        have hmul : (∏ p ∈ t, (MvPolynomial.X (f p.1) - MvPolynomial.X (f p.2))) *
            MvPolynomial.rename f Q =
            (∏ p ∈ t, (MvPolynomial.X (f p.1) - MvPolynomial.X (f p.2))) * 0 := by
          rw [mul_zero]
          simpa [map_sub] using hPa
        exact (hreg_prod t ht_fne).left hmul
      rcases X_sub_X_dvd_of_rename_update_eq_zero ha_lt.ne' hQ_zero with ⟨S, hS⟩
      refine ⟨S, ?_⟩
      rw [Finset.prod_insert hat, hQ, hS]
      ring

/-- Over an integral domain, if `P = S * vandermondePoly R n` with `S ≠ 0`, then
`S.totalDegree + n * (n - 1) / 2 = P.totalDegree`. -/
theorem totalDegree_of_eq_mul_vandermondePoly {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {P S : MvPolynomial (Fin n) R} (hP : P = S * vandermondePoly R n) (hS : S ≠ 0) :
    S.totalDegree + n * (n - 1) / 2 = P.totalDegree := by
  rw [hP, MvPolynomial.totalDegree_mul_of_isDomain hS (vandermondePoly_ne_zero R n),
    totalDegree_vandermondePoly]

/-- Over `ℝ`, a multivariate polynomial `P` factors through `vandermondePoly ℝ n` if and only if
`MvPolynomial.eval x P = 0` whenever `x` has two equal coordinates at distinct indices. -/
theorem exists_eq_mul_vandermondePoly_real_iff {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    (∃ S : MvPolynomial (Fin n) ℝ, P = S * vandermondePoly ℝ n) ↔
      ∀ x : Fin n → ℝ, (∃ i j, i ≠ j ∧ x i = x j) → MvPolynomial.eval x P = 0 := by
  rw [exists_eq_mul_vandermondePoly_iff]
  constructor
  · intro h x ⟨i, j, hij, hxij⟩
    have hx_upd : x ∘ Function.update id i j = x := by
      ext u
      by_cases hu : u = i
      · subst hu
        simp [hxij]
      · simp [hu]
    calc
      MvPolynomial.eval x P = MvPolynomial.eval (x ∘ Function.update id i j) P := by rw [hx_upd]
      _ = MvPolynomial.eval x (MvPolynomial.rename (Function.update id i j) P) := by
            rw [MvPolynomial.eval_rename]
      _ = 0 := by rw [h i j hij, map_zero]
  · intro h i j hij
    apply MvPolynomial.funext
    intro y
    rw [MvPolynomial.eval_rename, map_zero]
    refine h (y ∘ Function.update id i j) ⟨i, j, hij, ?_⟩
    simp [hij.symm]

/-! ### Half-symmetric polynomials and Vandermonde factorization -/

/-- A multivariate polynomial in variables `EvenPerm (k + 1) × Fin k` is half-symmetric if it is
invariant under all permutations of the `EvenPerm (k + 1)` index. -/
def IsHalfSymmetricPoly {k : ℕ} {R : Type*} [CommSemiring R]
    (q : MvPolynomial (EvenPerm (k + 1) × Fin k) R) : Prop :=
  ∀ π : Equiv.Perm (EvenPerm (k + 1)), MvPolynomial.rename (Prod.map π id) q = q

theorem isHalfSymmetricPoly_def {k : ℕ} {R : Type*} [CommSemiring R]
    (q : MvPolynomial (EvenPerm (k + 1) × Fin k) R) :
    IsHalfSymmetricPoly q =
      ∀ π : Equiv.Perm (EvenPerm (k + 1)), MvPolynomial.rename (Prod.map π id) q = q := by
  rfl

@[simp, grind =]
theorem isHalfSymmetricPoly_iff {k : ℕ} {R : Type*} [CommSemiring R]
    {q : MvPolynomial (EvenPerm (k + 1) × Fin k) R} :
    IsHalfSymmetricPoly q ↔
      ∀ π : Equiv.Perm (EvenPerm (k + 1)), MvPolynomial.rename (Prod.map π id) q = q := by
  rfl

/-- Evaluation of a polynomial `q : MvPolynomial (EvenPerm (k + 1) × Fin k) R` on a slice family
`X : EvenPerm (k + 1) → Fin k → R`. -/
noncomputable def evalHalfPoly {k : ℕ} {R : Type*} [CommSemiring R]
    (q : MvPolynomial (EvenPerm (k + 1) × Fin k) R)
    (X : EvenPerm (k + 1) → Fin k → R) : R :=
  MvPolynomial.eval (Function.uncurry X) q

theorem evalHalfPoly_def {k : ℕ} {R : Type*} [CommSemiring R]
    (q : MvPolynomial (EvenPerm (k + 1) × Fin k) R)
    (X : EvenPerm (k + 1) → Fin k → R) :
    evalHalfPoly q X = MvPolynomial.eval (Function.uncurry X) q := by
  rfl

@[simp, grind =]
theorem evalHalfPoly_apply {k : ℕ} {R : Type*} [CommSemiring R]
    (q : MvPolynomial (EvenPerm (k + 1) × Fin k) R)
    (X : EvenPerm (k + 1) → Fin k → R) :
    evalHalfPoly q X = MvPolynomial.eval (Function.uncurry X) q := by
  rfl

/-- Evaluation of a half-symmetric polynomial defines a half-permutation-invariant function. -/
theorem IsHalfSymmetricPoly.isHalfPermInvariant {k : ℕ} {R : Type*} [CommSemiring R]
    {q : MvPolynomial (EvenPerm (k + 1) × Fin k) R} (hq : IsHalfSymmetricPoly q) :
    IsHalfPermInvariant (evalHalfPoly q) := by
  intro π X
  have hcomp : Function.uncurry (X ∘ π) = Function.uncurry X ∘ Prod.map π id := by
    ext ⟨σ, r⟩
    rfl
  rw [evalHalfPoly_apply, hcomp, ← MvPolynomial.eval_rename, hq π, evalHalfPoly_apply]

/-- Over `ℝ`, `evalHalfPoly q` is half-permutation-invariant if and only if `q` is a
half-symmetric polynomial. -/
theorem isHalfPermInvariant_evalHalfPoly_iff {k : ℕ}
    (q : MvPolynomial (EvenPerm (k + 1) × Fin k) ℝ) :
    IsHalfPermInvariant (evalHalfPoly q) ↔ IsHalfSymmetricPoly q := by
  refine ⟨fun h π ↦ ?_, fun h ↦ h.isHalfPermInvariant⟩
  apply MvPolynomial.funext
  intro z
  have hz : z ∘ Prod.map π id = Function.uncurry (Function.curry z ∘ π) := by
    ext ⟨σ, r⟩
    rfl
  rw [MvPolynomial.eval_rename, hz, ← evalHalfPoly_apply,
    isHalfPermInvariant_iff.mp h π (Function.curry z), evalHalfPoly_apply]
  rfl

/-- Predicate that `Q : (EvenPerm (k + 1) → Fin k → ℝ) → ℝ` is induced by evaluation of a
multivariate polynomial in `EvenPerm (k + 1) × Fin k` variables. -/
def IsPolynomialSliceMap {k : ℕ} (Q : (EvenPerm (k + 1) → Fin k → ℝ) → ℝ) : Prop :=
  ∃ q : MvPolynomial (EvenPerm (k + 1) × Fin k) ℝ, ∀ X, Q X = evalHalfPoly q X

theorem isPolynomialSliceMap_def {k : ℕ} (Q : (EvenPerm (k + 1) → Fin k → ℝ) → ℝ) :
    IsPolynomialSliceMap Q =
      ∃ q : MvPolynomial (EvenPerm (k + 1) × Fin k) ℝ, ∀ X, Q X = evalHalfPoly q X := by
  rfl

@[simp, grind =]
theorem isPolynomialSliceMap_iff {k : ℕ} {Q : (EvenPerm (k + 1) → Fin k → ℝ) → ℝ} :
    IsPolynomialSliceMap Q ↔
      ∃ q : MvPolynomial (EvenPerm (k + 1) × Fin k) ℝ, ∀ X, Q X = evalHalfPoly q X := by
  rfl

/-- Difference of the even-slice and odd-slice variable substitutions of `q` as a multivariate
polynomial in `Fin (k + 1)`. -/
noncomputable def diffSubstPoly {k : ℕ} {R : Type*} [CommRing R] (hk : 1 ≤ k)
    (q : MvPolynomial (EvenPerm (k + 1) × Fin k) R) : MvPolynomial (Fin (k + 1)) R :=
  MvPolynomial.rename (fun p : EvenPerm (k + 1) × Fin k ↦ p.1.1 p.2.succ) q -
    MvPolynomial.rename
      (fun p : EvenPerm (k + 1) × Fin k ↦ (oddPermEquiv hk p.1).1 p.2.succ) q

theorem diffSubstPoly_def {k : ℕ} {R : Type*} [CommRing R] (hk : 1 ≤ k)
    (q : MvPolynomial (EvenPerm (k + 1) × Fin k) R) :
    diffSubstPoly hk q =
      MvPolynomial.rename (fun p : EvenPerm (k + 1) × Fin k ↦ p.1.1 p.2.succ) q -
        MvPolynomial.rename
          (fun p : EvenPerm (k + 1) × Fin k ↦ (oddPermEquiv hk p.1).1 p.2.succ) q := by
  rfl

@[simp, grind =]
theorem eval_diffSubstPoly {k : ℕ} {R : Type*} [CommRing R] (hk : 1 ≤ k)
    (q : MvPolynomial (EvenPerm (k + 1) × Fin k) R) (x : Fin (k + 1) → R) :
    MvPolynomial.eval x (diffSubstPoly hk q) =
      evalHalfPoly q (evenSlice x) - evalOdd hk (evalHalfPoly q) (oddSlice x) := by
  rw [diffSubstPoly_def, map_sub, MvPolynomial.eval_rename, MvPolynomial.eval_rename,
    evalHalfPoly_apply, evalOdd_def, evalHalfPoly_apply]
  rfl

/-- Substituting even and odd slices cannot increase total degree:
`(diffSubstPoly hk q).totalDegree ≤ q.totalDegree`. -/
theorem totalDegree_diffSubstPoly_le {k : ℕ} {R : Type*} [CommRing R] (hk : 1 ≤ k)
    (q : MvPolynomial (EvenPerm (k + 1) × Fin k) R) :
    (diffSubstPoly hk q).totalDegree ≤ q.totalDegree := by
  rw [diffSubstPoly_def, sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact MvPolynomial.totalDegree_rename_le _ q
  · rw [show (-MvPolynomial.rename
        (fun p : EvenPerm (k + 1) × Fin k ↦ (oddPermEquiv hk p.1).1 p.2.succ) q) =
        (-1 : R) • MvPolynomial.rename
          (fun p : EvenPerm (k + 1) × Fin k ↦ (oddPermEquiv hk p.1).1 p.2.succ) q by simp]
    exact (MvPolynomial.totalDegree_smul_le _ _).trans (MvPolynomial.totalDegree_rename_le _ q)

/-- Over any commutative ring, if `q` is half-symmetric and `1 ≤ k`, then `diffSubstPoly hk q` is
divisible by `vandermondePoly R (k + 1)`. -/
theorem exists_mul_vandermondePoly_of_isHalfSymmetricPoly {k : ℕ} {R : Type*} [CommRing R]
    (hk : 1 ≤ k) {q : MvPolynomial (EvenPerm (k + 1) × Fin k) R} (hq : IsHalfSymmetricPoly q) :
    ∃ S : MvPolynomial (Fin (k + 1)) R, diffSubstPoly hk q = S * vandermondePoly R (k + 1) := by
  rw [exists_eq_mul_vandermondePoly_iff]
  intro i j hij
  let f : Fin (k + 1) → Fin (k + 1) := Function.update id i j
  let π : Equiv.Perm (EvenPerm (k + 1)) := (swapOddPermEquiv hij).trans (oddPermEquiv hk).symm
  rw [diffSubstPoly_def, map_sub, MvPolynomial.rename_rename, MvPolynomial.rename_rename,
    sub_eq_zero]
  conv_rhs => rw [← hq π, MvPolynomial.rename_rename]
  apply congr_arg (MvPolynomial.rename · q)
  funext ⟨σ, r⟩
  have hπ : (oddPermEquiv hk (π σ)).1 r.succ = Equiv.swap i j (σ.1 r.succ) := by
    change ((oddPermEquiv hk ((oddPermEquiv hk).symm (swapOddPermEquiv hij σ))).1) r.succ = _
    rw [Equiv.apply_symm_apply]
    rfl
  simp only [Function.comp_apply, Prod.map_apply, id_eq, hπ]
  by_cases h1 : σ.1 r.succ = i
  · rw [h1, Equiv.swap_apply_left]
    simp [hij.symm]
  · by_cases h2 : σ.1 r.succ = j
    · rw [h2, Equiv.swap_apply_right]
      simp [hij.symm]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Over an integral domain, any nonzero quotient `S` in
`diffSubstPoly hk q = S * vandermondePoly R (k + 1)` satisfies
`S.totalDegree + k * (k + 1) / 2 ≤ q.totalDegree`. -/
theorem totalDegree_add_le_of_diffSubstPoly_eq_mul {k : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (hk : 1 ≤ k) {q : MvPolynomial (EvenPerm (k + 1) × Fin k) R}
    {S : MvPolynomial (Fin (k + 1)) R}
    (hS : diffSubstPoly hk q = S * vandermondePoly R (k + 1)) (hne : S ≠ 0) :
    S.totalDegree + k * (k + 1) / 2 ≤ q.totalDegree := by
  have hdeg := totalDegree_of_eq_mul_vandermondePoly hS hne
  have hnum : (k + 1) * (k + 1 - 1) / 2 = k * (k + 1) / 2 := by
    rw [Nat.add_sub_cancel, mul_comm]
  rw [← hnum, hdeg]
  exact totalDegree_diffSubstPoly_le hk q

/-- Over an integral domain, any quotient `S` in
`diffSubstPoly hk q = S * vandermondePoly R (k + 1)` satisfies `S.totalDegree ≤ q.totalDegree`. -/
theorem totalDegree_le_of_diffSubstPoly_eq_mul {k : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (hk : 1 ≤ k) {q : MvPolynomial (EvenPerm (k + 1) × Fin k) R}
    {S : MvPolynomial (Fin (k + 1)) R}
    (hS : diffSubstPoly hk q = S * vandermondePoly R (k + 1)) :
    S.totalDegree ≤ q.totalDegree := by
  by_cases hne : S = 0
  · simp [hne]
  · exact le_trans (Nat.le_add_right _ _) (totalDegree_add_le_of_diffSubstPoly_eq_mul hk hS hne)

/-- If `Q : (EvenPerm (k + 1) → Fin k → ℝ) → ℝ` is a polynomial map invariant under all
permutations of its `EvenPerm (k + 1)` inputs, then there exists a polynomial
`S : MvPolynomial (Fin (k + 1)) ℝ` such that
$Q(x_{S^0}) - Q(x_{S^1}) = S(x) \prod_{i > j} (x_i - x_j)$ for all $x \in \mathbb{R}^{k + 1}$. -/
theorem exists_poly_factorization_of_isHalfPermInvariant {k : ℕ} (hk : 1 ≤ k)
    {Q : (EvenPerm (k + 1) → Fin k → ℝ) → ℝ} (hpoly : IsPolynomialSliceMap Q)
    (hsym : IsHalfPermInvariant Q) :
    ∃ S : MvPolynomial (Fin (k + 1)) ℝ, ∀ x : Fin (k + 1) → ℝ,
      Q (evenSlice x) - evalOdd hk Q (oddSlice x) =
        MvPolynomial.eval x S * ∏ i : Fin (k + 1), ∏ j ∈ Finset.Iio i, (x i - x j) := by
  rcases hpoly with ⟨q, hq⟩
  have hq_inv : IsHalfPermInvariant (evalHalfPoly q) := by
    intro π X
    rw [← hq, ← hq]
    exact isHalfPermInvariant_iff.mp hsym π X
  have hq_sym : IsHalfSymmetricPoly q :=
    (isHalfPermInvariant_evalHalfPoly_iff q).mp hq_inv
  rcases exists_mul_vandermondePoly_of_isHalfSymmetricPoly hk hq_sym with ⟨S, hS⟩
  refine ⟨S, fun x ↦ ?_⟩
  have heval := congr_arg (MvPolynomial.eval x) hS
  rw [eval_diffSubstPoly, map_mul, eval_vandermondePoly] at heval
  simpa [evalOdd_def, hq] using heval

/-! ### Staircase polynomial $P_{(k)}$ and exact Vandermonde realization -/

/-- The staircase multivariate polynomial
$P_{(k)} = \sum_{\sigma \in S^0_{k + 1}} \prod_{r = 0}^{k - 1} X_{\sigma, r}^{r + 1}$. -/
noncomputable def staircasePoly (R : Type*) [CommSemiring R] (k : ℕ) :
    MvPolynomial (EvenPerm (k + 1) × Fin k) R :=
  ∑ σ : EvenPerm (k + 1), ∏ r : Fin k, MvPolynomial.X (σ, r) ^ (r.1 + 1)

theorem staircasePoly_def (R : Type*) [CommSemiring R] (k : ℕ) :
    staircasePoly R k =
      ∑ σ : EvenPerm (k + 1), ∏ r : Fin k, MvPolynomial.X (σ, r) ^ (r.1 + 1) := by
  rfl

/-- The staircase polynomial function on real slice families,
$P_{(k)}(X) = \sum_{\sigma \in S^0_{k + 1}} \prod_{r = 0}^{k - 1} X_{\sigma, r}^{r + 1}$. -/
def staircaseFun (k : ℕ) (X : EvenPerm (k + 1) → Fin k → ℝ) : ℝ :=
  ∑ σ : EvenPerm (k + 1), ∏ r : Fin k, (X σ r) ^ (r.1 + 1)

theorem staircaseFun_def (k : ℕ) (X : EvenPerm (k + 1) → Fin k → ℝ) :
    staircaseFun k X = ∑ σ : EvenPerm (k + 1), ∏ r : Fin k, (X σ r) ^ (r.1 + 1) := by
  rfl

/-- Evaluating `staircasePoly ℝ k` on `X` yields `staircaseFun k X`. -/
theorem evalHalfPoly_staircasePoly {k : ℕ} (X : EvenPerm (k + 1) → Fin k → ℝ) :
    evalHalfPoly (staircasePoly ℝ k) X = staircaseFun k X := by
  simp [evalHalfPoly_apply, staircasePoly_def, staircaseFun_def]

/-- `staircasePoly R k` is half-symmetric over any commutative semiring `R`. -/
theorem isHalfSymmetricPoly_staircasePoly (R : Type*) [CommSemiring R] (k : ℕ) :
    IsHalfSymmetricPoly (staircasePoly R k) := by
  intro π
  rw [staircasePoly_def, map_sum]
  simp only [map_prod, map_pow, MvPolynomial.rename_X, Prod.map_apply, id_eq]
  exact Equiv.sum_comp π fun σ ↦ ∏ r : Fin k, MvPolynomial.X (σ, r) ^ (r.1 + 1)

/-- `staircaseFun k` is invariant under all permutations of its `EvenPerm (k + 1)` inputs. -/
theorem isHalfPermInvariant_staircaseFun (k : ℕ) : IsHalfPermInvariant (staircaseFun k) := by
  intro π X
  rw [← evalHalfPoly_staircasePoly, ← evalHalfPoly_staircasePoly]
  exact (isHalfSymmetricPoly_staircasePoly ℝ k).isHalfPermInvariant π X

/-- `staircaseFun k` is a polynomial slice map. -/
theorem isPolynomialSliceMap_staircaseFun (k : ℕ) : IsPolynomialSliceMap (staircaseFun k) :=
  ⟨staircasePoly ℝ k, fun X ↦ (evalHalfPoly_staircasePoly X).symm⟩

/-- Over any commutative semiring `R`, the total degree of `staircasePoly R k` is at most
`k * (k + 1) / 2`. -/
theorem totalDegree_staircasePoly_le (R : Type*) [CommSemiring R] (k : ℕ) :
    (staircasePoly R k).totalDegree ≤ k * (k + 1) / 2 := by
  rw [staircasePoly_def]
  refine MvPolynomial.totalDegree_finsetSum_le fun σ _ ↦ ?_
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hpow : ∀ r ∈ (Finset.univ : Finset (Fin k)),
      ((MvPolynomial.X (σ, r) : MvPolynomial (EvenPerm (k + 1) × Fin k) R) ^
        (r.1 + 1)).totalDegree ≤ r.1 + 1 := by
    intro r _
    rw [MvPolynomial.X_pow_eq_monomial]
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_single_index rfl]
    rfl
  refine (Finset.sum_le_sum hpow).trans ?_
  have hsum : (∑ r : Fin k, (r.1 + 1)) = k * (k + 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ i + 1) k]
    have hr := Finset.sum_range_id (k + 1)
    rw [Finset.sum_range_succ' (fun i ↦ i) k] at hr
    simpa [mul_comm] using hr
  exact hsum.le

/-- Over any commutative ring `R` and `1 ≤ k`, substituting even and odd slices into
`staircasePoly R k` recovers `vandermondePoly R (k + 1)`. -/
theorem diffSubstPoly_staircasePoly {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    diffSubstPoly hk (staircasePoly R k) = vandermondePoly R (k + 1) := by
  rw [← det_vandermonde_X, Matrix.det_apply', ← Equiv.Perm.ofSign_disjUnion,
    Finset.sum_disjUnion]
  have hrow : ∀ σ : Equiv.Perm (Fin (k + 1)),
      (∏ i : Fin (k + 1),
        (Matrix.vandermonde
          (MvPolynomial.X : Fin (k + 1) → MvPolynomial (Fin (k + 1)) R)) (σ i) i) =
        ∏ r : Fin k, MvPolynomial.X (σ r.succ) ^ (r.1 + 1) := by
    intro σ
    rw [Fin.prod_univ_succ]
    simp
  have heven : (∑ σ ∈ Equiv.Perm.ofSign 1,
      ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin (k + 1)) R) * ∏ i : Fin (k + 1),
        (Matrix.vandermonde
          (MvPolynomial.X : Fin (k + 1) → MvPolynomial (Fin (k + 1)) R)) (σ i) i) =
      ∑ σ : EvenPerm (k + 1), ∏ r : Fin k, MvPolynomial.X (σ.1 r.succ) ^ (r.1 + 1) := by
    calc
      _ = ∑ σ ∈ Equiv.Perm.ofSign 1, ∏ r : Fin k, MvPolynomial.X (σ r.succ) ^ (r.1 + 1) := by
            refine Finset.sum_congr rfl fun σ hσ ↦ ?_
            rw [Equiv.Perm.mem_ofSign.mp hσ, Units.val_one, Int.cast_one, one_mul, hrow]
      _ = ∑ σ : EvenPerm (k + 1), ∏ r : Fin k, MvPolynomial.X (σ.1 r.succ) ^ (r.1 + 1) :=
            Finset.sum_subtype (Equiv.Perm.ofSign 1) (fun _ ↦ Equiv.Perm.mem_ofSign) _
  have hodd : (∑ σ ∈ Equiv.Perm.ofSign (-1),
      ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin (k + 1)) R) * ∏ i : Fin (k + 1),
        (Matrix.vandermonde
          (MvPolynomial.X : Fin (k + 1) → MvPolynomial (Fin (k + 1)) R)) (σ i) i) =
      - ∑ σ : EvenPerm (k + 1),
          ∏ r : Fin k, MvPolynomial.X ((oddPermEquiv hk σ).1 r.succ) ^ (r.1 + 1) := by
    calc
      _ = - ∑ σ ∈ Equiv.Perm.ofSign (-1), ∏ r : Fin k, MvPolynomial.X (σ r.succ) ^ (r.1 + 1) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun σ hσ ↦ ?_
            rw [Equiv.Perm.mem_ofSign.mp hσ, Units.val_neg, Units.val_one, Int.cast_neg,
              Int.cast_one, neg_one_mul, hrow]
      _ = - ∑ τ : OddPerm (k + 1), ∏ r : Fin k, MvPolynomial.X (τ.1 r.succ) ^ (r.1 + 1) := by
            rw [Finset.sum_subtype (Equiv.Perm.ofSign (-1)) (fun _ ↦ Equiv.Perm.mem_ofSign)]
      _ = - ∑ σ : EvenPerm (k + 1),
            ∏ r : Fin k, MvPolynomial.X ((oddPermEquiv hk σ).1 r.succ) ^ (r.1 + 1) := by
            rw [← Equiv.sum_comp (oddPermEquiv hk)]
  rw [heven, hodd, ← sub_eq_add_neg, diffSubstPoly_def, staircasePoly_def, map_sum, map_sum]
  simp

/-- Evaluating the staircase polynomial $P_{(k)}$ on the even and odd slice families realizes the
Vandermonde product $\prod_{i > j} (x_i - x_j)$ identically on $\mathbb{R}^{k + 1}$. -/
theorem staircaseFun_evenSlice_sub_oddSlice {k : ℕ} (hk : 1 ≤ k) (x : Fin (k + 1) → ℝ) :
    staircaseFun k (evenSlice x) - evalOdd hk (staircaseFun k) (oddSlice x) =
      ∏ i : Fin (k + 1), ∏ j ∈ Finset.Iio i, (x i - x j) := by
  have heval := congr_arg (MvPolynomial.eval x) (diffSubstPoly_staircasePoly (R := ℝ) hk)
  rw [eval_diffSubstPoly, eval_vandermondePoly, evalHalfPoly_staircasePoly, evalOdd_def,
    evalHalfPoly_staircasePoly] at heval
  simpa [evalOdd_def] using heval

/-! ### Orbit sums for $k \ge 2$ and Zariski open-density -/

/-- For `2 ≤ k`, half the factorial `k! / 2` is strictly positive. -/
theorem factorial_div_two_pos {k : ℕ} (hk : 2 ≤ k) : 0 < k.factorial / 2 := by
  have hle : 2 ≤ k.factorial := by
    calc
      2 = (2 : ℕ).factorial := rfl
      _ ≤ k.factorial := Nat.factorial_le hk
  exact Nat.div_pos hle (by omega)

private theorem exists_evenPerm_map_eq {k : ℕ} (hk : 2 ≤ k) (i j : Fin (k + 1)) :
    ∃ γ : Equiv.Perm (Fin (k + 1)), Equiv.Perm.sign γ = 1 ∧ γ i = j := by
  by_cases hij : i = j
  · exact ⟨1, Equiv.Perm.sign_one, hij⟩
  · let e0 : Fin (k + 1) := ⟨0, by omega⟩
    let e1 : Fin (k + 1) := ⟨1, by omega⟩
    let e2 : Fin (k + 1) := ⟨2, by omega⟩
    let m : Fin (k + 1) :=
      if e0 ≠ i ∧ e0 ≠ j then e0 else if e1 ≠ i ∧ e1 ≠ j then e1 else e2
    have hm : m ≠ i ∧ m ≠ j := by
      dsimp only [m, e0, e1, e2]
      split_ifs with h0 h1
      · exact h0
      · exact h1
      · constructor <;> intro heq <;>
          simp only [Fin.ext_iff, ne_eq, not_and_or, Classical.not_not] at h0 h1 heq <;> omega
    refine ⟨Equiv.swap i j * Equiv.swap j m, ?_, ?_⟩
    · rw [map_mul, Equiv.Perm.sign_swap hij, Equiv.Perm.sign_swap hm.2.symm]
      decide
    · simp [Equiv.swap_apply_of_ne_of_ne hij hm.1.symm]

private theorem exists_oddPerm_fix {k : ℕ} (hk : 2 ≤ k) (i : Fin (k + 1)) :
    ∃ τ : Equiv.Perm (Fin (k + 1)), Equiv.Perm.sign τ = -1 ∧ τ i = i := by
  let p : Fin (k + 1) := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  let q : Fin (k + 1) := if i.1 ≤ 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
  have hpq : p ≠ q ∧ i ≠ p ∧ i ≠ q := by
    dsimp only [p, q]
    split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> simp only [ne_eq, Fin.ext_iff] <;> omega
  refine ⟨Equiv.swap p q, Equiv.Perm.sign_swap hpq.1, ?_⟩
  exact Equiv.swap_apply_of_ne_of_ne hpq.2.1 hpq.2.2

private theorem card_evenPerm_fiber {k : ℕ} (hk : 2 ≤ k) (a i : Fin (k + 1)) :
    (Finset.univ.filter fun σ : EvenPerm (k + 1) ↦ σ.1 a = i).card = k.factorial / 2 := by
  have hfib_eq : ∀ j : Fin (k + 1),
      (Finset.univ.filter fun σ : EvenPerm (k + 1) ↦ σ.1 a = j).card =
        (Finset.univ.filter fun σ : EvenPerm (k + 1) ↦ σ.1 a = i).card := by
    intro j
    rcases exists_evenPerm_map_eq hk j i with ⟨γ, hγ_sign, hγ_map⟩
    refine Finset.card_bij (fun σ _ ↦ ⟨γ * σ.1, by simp [hγ_sign, σ.2]⟩) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      simp [hσ, hγ_map]
    · intro σ₁ _ σ₂ _ h
      ext1
      exact mul_left_cancel (congr_arg Subtype.val h)
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      refine ⟨⟨γ⁻¹ * τ.1, by simp [hγ_sign, τ.2]⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.coe_mul,
          Function.comp_apply, hτ]
        exact (Equiv.symm_apply_eq γ).mpr hγ_map.symm
      · ext1
        simp [← mul_assoc]
  have hsum : Fintype.card (EvenPerm (k + 1)) =
      ∑ j : Fin (k + 1), (Finset.univ.filter fun σ : EvenPerm (k + 1) ↦ σ.1 a = j).card := by
    rw [← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := fun σ : EvenPerm (k + 1) ↦ σ.1 a)]
    exact fun _ _ ↦ Finset.mem_univ _
  simp_rw [hfib_eq] at hsum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have htwo := two_mul_card_evenPerm (k := k) (by omega)
  rw [hsum, Nat.factorial_succ] at htwo
  have hc : 2 * (Finset.univ.filter fun σ : EvenPerm (k + 1) ↦ σ.1 a = i).card = k.factorial := by
    have hmul : (k + 1) * (2 * (Finset.univ.filter fun σ : EvenPerm (k + 1) ↦ σ.1 a = i).card) =
        (k + 1) * k.factorial := by
      linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  omega

private theorem card_oddPerm_fiber {k : ℕ} (hk : 2 ≤ k) (a i : Fin (k + 1)) :
    (Finset.univ.filter fun σ : OddPerm (k + 1) ↦ σ.1 a = i).card = k.factorial / 2 := by
  rcases exists_oddPerm_fix hk i with ⟨τ, hτ_sign, hτ_fix⟩
  rw [← card_evenPerm_fiber hk a i]
  refine Finset.card_bij (fun σ _ ↦ ⟨τ⁻¹ * σ.1, by simp [hτ_sign, σ.2]⟩) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, hσ]
    exact (Equiv.symm_apply_eq τ).mpr hτ_fix.symm
  · intro σ₁ _ σ₂ _ h
    ext1
    exact mul_left_cancel (congr_arg Subtype.val h)
  · intro ρ hρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    refine ⟨⟨τ * ρ.1, by simp [hτ_sign, ρ.2]⟩, ?_, ?_⟩
    · simp [hρ, hτ_fix]
    · ext1
      simp [← mul_assoc]

/-- For `2 ≤ k` and any slot `r : Fin k`, summing `f (evenSlice x σ r)` over all even permutations
`σ` visits each coordinate `x i` exactly `k! / 2` times. -/
theorem sum_evenSlice_apply {k : ℕ} (hk : 2 ≤ k) (r : Fin k) (x : Fin (k + 1) → ℝ)
    (f : ℝ → ℝ) :
    ∑ σ : EvenPerm (k + 1), f (evenSlice x σ r) =
      (k.factorial / 2 : ℕ) * ∑ i : Fin (k + 1), f (x i) := by
  simp only [evenSlice_apply, permSlice_apply]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : EvenPerm (k + 1) ↦ σ.1 r.succ)
    (fun _ _ ↦ Finset.mem_univ _)]
  have hfib : ∀ i : Fin (k + 1),
      (∑ σ ∈ Finset.univ.filter (fun σ : EvenPerm (k + 1) ↦ σ.1 r.succ = i), f (x (σ.1 r.succ))) =
        (k.factorial / 2 : ℕ) * f (x i) := by
    intro i
    calc
      _ = ∑ _σ ∈ Finset.univ.filter (fun σ : EvenPerm (k + 1) ↦ σ.1 r.succ = i), f (x i) := by
            refine Finset.sum_congr rfl fun σ hσ ↦ ?_
            rw [(Finset.mem_filter.mp hσ).2]
      _ = (k.factorial / 2 : ℕ) * f (x i) := by
            rw [Finset.sum_const, card_evenPerm_fiber hk r.succ i, nsmul_eq_mul]
  simp_rw [hfib, ← Finset.mul_sum]

/-- For `2 ≤ k` and any slot `r : Fin k`, summing `f (oddSlice x σ r)` over all odd permutations
`σ` visits each coordinate `x i` exactly `k! / 2` times. -/
theorem sum_oddSlice_apply {k : ℕ} (hk : 2 ≤ k) (r : Fin k) (x : Fin (k + 1) → ℝ)
    (f : ℝ → ℝ) :
    ∑ σ : OddPerm (k + 1), f (oddSlice x σ r) =
      (k.factorial / 2 : ℕ) * ∑ i : Fin (k + 1), f (x i) := by
  simp only [oddSlice_apply, permSlice_apply]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : OddPerm (k + 1) ↦ σ.1 r.succ)
    (fun _ _ ↦ Finset.mem_univ _)]
  have hfib : ∀ i : Fin (k + 1),
      (∑ σ ∈ Finset.univ.filter (fun σ : OddPerm (k + 1) ↦ σ.1 r.succ = i), f (x (σ.1 r.succ))) =
        (k.factorial / 2 : ℕ) * f (x i) := by
    intro i
    calc
      _ = ∑ _σ ∈ Finset.univ.filter (fun σ : OddPerm (k + 1) ↦ σ.1 r.succ = i), f (x i) := by
            refine Finset.sum_congr rfl fun σ hσ ↦ ?_
            rw [(Finset.mem_filter.mp hσ).2]
      _ = (k.factorial / 2 : ℕ) * f (x i) := by
            rw [Finset.sum_const, card_oddPerm_fiber hk r.succ i, nsmul_eq_mul]
  simp_rw [hfib, ← Finset.mul_sum]

private theorem finsupp_eq_single_one_of_sum_eq_one {ι : Type*} {d : ι →₀ ℕ}
    (hd : (∑ u ∈ d.support, d u) = 1) :
    ∃ u : ι, d = Finsupp.single u 1 := by
  classical
  have hne : d.support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hd
  rcases hne with ⟨u, hu⟩
  have hdu_pos : 1 ≤ d u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu)
  have hrest : ∑ v ∈ d.support.erase u, d v = 0 := by
    have hsplit := Finset.add_sum_erase d.support d hu
    omega
  have hzero_other : ∀ v ∈ d.support.erase u, d v = 0 :=
    Finset.sum_eq_zero_iff.mp hrest
  have hdu_eq : d u = 1 := by
    have hsplit := Finset.add_sum_erase d.support d hu
    omega
  refine ⟨u, ?_⟩
  ext v
  by_cases hvu : v = u
  · subst hvu
    simp [hdu_eq]
  · simp only [Finsupp.single_apply, Ne.symm hvu, ↓reduceIte]
    by_cases hv_mem : v ∈ d.support
    · exact hzero_other v (Finset.mem_erase.mpr ⟨hvu, hv_mem⟩)
    · exact Finsupp.notMem_support_iff.mp hv_mem

/-- For `2 ≤ k`, every homogeneous degree-`1` half-symmetric polynomial evaluates on both the even
and odd slice families to the same scalar multiple `c * ∑ i, x i` of the coordinate sum. -/
theorem exists_const_mul_sum_of_isHomogeneous_one {k : ℕ} (hk : 2 ≤ k)
    {q : MvPolynomial (EvenPerm (k + 1) × Fin k) ℝ} (hq1 : q.IsHomogeneous 1)
    (hqsym : IsHalfSymmetricPoly q) :
    ∃ c : ℝ, ∀ x : Fin (k + 1) → ℝ,
      evalHalfPoly q (evenSlice x) = c * ∑ i, x i ∧
        evalOdd (by omega) (evalHalfPoly q) (oddSlice x) = c * ∑ i, x i := by
  classical
  have hlin : q = ∑ u : EvenPerm (k + 1) × Fin k,
      MvPolynomial.C (q.coeff (Finsupp.single u 1)) * MvPolynomial.X u := by
    ext d
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    by_cases hd : (∑ u ∈ d.support, d u) = 1
    · rcases finsupp_eq_single_one_of_sum_eq_one hd with ⟨u₀, rfl⟩
      rw [Finset.sum_eq_single u₀]
      · simp
      · intro u _ hu
        have hne : Finsupp.single u 1 ≠ Finsupp.single u₀ 1 := by
          intro heq
          apply hu
          have h1 := congr_arg (fun f : EvenPerm (k + 1) × Fin k →₀ ℕ ↦ f u) heq
          simpa [Finsupp.single_apply, eq_comm] using h1
        simp [hne]
      · simp
    · have hcoeff0 : q.coeff d = 0 := by
        apply hq1.coeff_eq_zero
        rwa [Finsupp.degree_apply]
      rw [hcoeff0, eq_comm]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hne : Finsupp.single u 1 ≠ d := by
        rintro rfl
        simp at hd
      simp [hne]
  let σ₀ : EvenPerm (k + 1) := ⟨1, Equiv.Perm.sign_one⟩
  let a : Fin k → ℝ := fun r ↦ q.coeff (Finsupp.single (σ₀, r) 1)
  have hcoeff_inv : ∀ (σ : EvenPerm (k + 1)) (r : Fin k),
      q.coeff (Finsupp.single (σ, r) 1) = a r := by
    intro σ r
    let π : Equiv.Perm (EvenPerm (k + 1)) := Equiv.swap σ₀ σ
    have hmap : Finsupp.mapDomain (Prod.map π id) (Finsupp.single (σ₀, r) 1) =
        Finsupp.single (σ, r) 1 := by
      simp [π]
    have hinj : Function.Injective (Prod.map π (id : Fin k → Fin k)) :=
      π.injective.prodMap Function.injective_id
    calc
      q.coeff (Finsupp.single (σ, r) 1)
          = (MvPolynomial.rename (Prod.map π id) q).coeff
              (Finsupp.mapDomain (Prod.map π id) (Finsupp.single (σ₀, r) 1)) := by
            rw [hqsym π, hmap]
      _ = a r := MvPolynomial.coeff_rename_mapDomain _ hinj _ _
  refine ⟨(k.factorial / 2 : ℕ) * ∑ r : Fin k, a r, fun x ↦ ?_⟩
  have heval_any : ∀ X : EvenPerm (k + 1) → Fin k → ℝ,
      evalHalfPoly q X = ∑ r : Fin k, a r * ∑ σ : EvenPerm (k + 1), X σ r := by
    intro X
    rw [evalHalfPoly_apply, hlin, map_sum, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [hcoeff_inv σ r]
  constructor
  · rw [heval_any (evenSlice x)]
    have hev : ∀ r : Fin k, ∑ σ : EvenPerm (k + 1), evenSlice x σ r =
        (k.factorial / 2 : ℕ) * ∑ i : Fin (k + 1), x i :=
      fun r ↦ sum_evenSlice_apply hk r x id
    simp_rw [hev, ← mul_assoc, ← Finset.sum_mul]
    ring
  · rw [evalOdd_def, heval_any (oddSlice x ∘ oddPermEquiv (by omega))]
    have hodd : ∀ r : Fin k,
        (∑ σ : EvenPerm (k + 1), (oddSlice x ∘ oddPermEquiv (by omega)) σ r) =
          (k.factorial / 2 : ℕ) * ∑ i : Fin (k + 1), x i := by
      intro r
      calc
        (∑ σ : EvenPerm (k + 1), oddSlice x (oddPermEquiv (by omega) σ) r)
            = ∑ τ : OddPerm (k + 1), oddSlice x τ r :=
              Equiv.sum_comp (oddPermEquiv (by omega)) fun τ ↦ oddSlice x τ r
        _ = (k.factorial / 2 : ℕ) * ∑ i : Fin (k + 1), x i :=
              sum_oddSlice_apply hk r x id
    simp_rw [hodd, ← mul_assoc, ← Finset.sum_mul]
    ring

/-- The nonvanishing locus `{v : ι → ℝ | MvPolynomial.eval v P ≠ 0}` of any real multivariate
polynomial is open in the product topology on `ι → ℝ`. -/
theorem isOpen_mvPoly_eval_ne_zero {ι : Type*} (P : MvPolynomial ι ℝ) :
    IsOpen {v : ι → ℝ | MvPolynomial.eval v P ≠ 0} :=
  isOpen_compl_singleton.preimage (MvPolynomial.continuous_eval P)

/-- If a real multivariate polynomial `P` evaluates to a nonzero value at some point `v₀`, then its
nonvanishing locus `{v : ι → ℝ | MvPolynomial.eval v P ≠ 0}` is dense in `ι → ℝ`. -/
theorem dense_mvPoly_eval_ne_zero {ι : Type*} {P : MvPolynomial ι ℝ}
    (hP : ∃ v₀, MvPolynomial.eval v₀ P ≠ 0) :
    Dense {v : ι → ℝ | MvPolynomial.eval v P ≠ 0} := by
  rcases hP with ⟨v₀, hv₀⟩
  rw [dense_iff_inter_open]
  intro U hU ⟨v, hv⟩
  let γ : ℝ → ι → ℝ := fun t i ↦ v i + t * (v₀ i - v i)
  have hγ_cont : Continuous γ :=
    continuous_pi fun i ↦ continuous_const.add (continuous_id.mul continuous_const)
  have hγ0 : γ 0 = v := by
    ext i
    simp [γ]
  have hγ1 : γ 1 = v₀ := by
    ext i
    simp [γ]
  have hV_open : IsOpen (γ ⁻¹' U) := hU.preimage hγ_cont
  have h0V : (0 : ℝ) ∈ γ ⁻¹' U := by
    simpa [hγ0] using hv
  rcases Metric.isOpen_iff.mp hV_open 0 h0V with ⟨ε, hε, hball⟩
  let g : Polynomial ℝ :=
    MvPolynomial.eval₂ Polynomial.C
      (fun i ↦ Polynomial.C (v i) + Polynomial.X * Polynomial.C (v₀ i - v i)) P
  have hg_eval : ∀ t : ℝ, Polynomial.eval t g = MvPolynomial.eval (γ t) P := by
    intro t
    rw [MvPolynomial.polynomial_eval_eval₂]
    have hcomp : (Polynomial.evalRingHom t).comp (Polynomial.C : ℝ →+* Polynomial ℝ) =
        RingHom.id ℝ := by
      ext r
      simp
    rw [hcomp]
    simp only [MvPolynomial.eval_eq, MvPolynomial.eval₂_id, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    rfl
  have hg_ne : g ≠ 0 := by
    intro hg0
    apply hv₀
    rw [← hγ1, ← hg_eval 1, hg0, Polynomial.eval_zero]
  let seq : ℕ → ℝ := fun n ↦ ε / (n + 2 : ℝ)
  have hseq_ball : ∀ n : ℕ, seq n ∈ Metric.ball (0 : ℝ) ε := by
    intro n
    have hden : (1 : ℝ) < (n + 2 : ℝ) := by
      exact_mod_cast (by omega : 1 < n + 2)
    have hpos : 0 < seq n := div_pos hε (by linarith)
    have hlt : seq n < ε := div_lt_self hε hden
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hpos]
    exact hlt
  have hseq_inj : Function.Injective seq := by
    intro m n hmn
    have hm_pos : (0 : ℝ) < (m + 2 : ℝ) := by exact_mod_cast (by omega : 0 < m + 2)
    have hn_pos : (0 : ℝ) < (n + 2 : ℝ) := by exact_mod_cast (by omega : 0 < n + 2)
    have hdiv : ε / (m + 2 : ℝ) = ε / (n + 2 : ℝ) := hmn
    rw [div_eq_div_iff hm_pos.ne' hn_pos.ne'] at hdiv
    have heq : (m + 2 : ℝ) = (n + 2 : ℝ) := mul_left_cancel₀ hε.ne' hdiv.symm
    exact_mod_cast add_right_cancel heq
  have hex_not_root : ∃ n : ℕ, ¬ Polynomial.IsRoot g (seq n) := by
    by_contra hall
    push Not at hall
    have hinf : (Set.range seq).Infinite := Set.infinite_range_of_injective hseq_inj
    have hroots_inf : {t : ℝ | Polynomial.IsRoot g t}.Infinite := by
      refine hinf.mono ?_
      rintro _ ⟨n, rfl⟩
      exact hall n
    exact hg_ne (Polynomial.eq_zero_of_infinite_isRoot g hroots_inf)
  rcases hex_not_root with ⟨n, hn⟩
  refine ⟨γ (seq n), hball (hseq_ball n), ?_⟩
  rw [Set.mem_ofPred_eq, ← hg_eval (seq n)]
  exact hn

end Papers.arxiv_2311_17186.Hypernetwork
