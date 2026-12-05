module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Poula Tadros, "Fields and strings on non
   commutative q-deformed spaces", arXiv:2301.03108 (v1), https://arxiv.org/abs/2301.03108.
   Original paper copyright (c) 2023 Poula Tadros, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03108.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Papers.arxiv_2301_03108.NoncommutativeSpaces
import TauCeti.QuantumGroups.QuantumPlane.Basic

/-!
# Polynomial Moyal, Nested Commutator, and Polynomial $q$-Star Products

This module formalizes the polynomial Moyal star product, nested $R$-matrix commutator
identities, and the polynomial $q$-deformed Moyal-like star product (non-associativity on the
Hecke $R$-matrix quantum plane) from Poula Tadros, *Fields and strings on non commutative
q-deformed spaces* (`arXiv:2301.03108v1`), verified under standard Lean axioms. Analytic Moyal and
$q$-star products on plane waves and BCH Bernoulli convergence reside in
`Papers.«arxiv-2301.03108».AnalyticStarProducts`.

## Main declarations

* **Polynomial Moyal**: `moyalStarTerm_eq_zero_of_totalDegree_lt`, `moyalStarPoly_eq_sum_range`,
  `moyalStarPoly_add_left`, `moyalStarPoly_add_right`, `moyalStarPoly_smul_left`,
  `moyalStarPoly_smul_right`, `moyalStarPoly_zero_left`, `moyalStarPoly_zero_right`,
  `moyalStarPoly_one_left`, `moyalStarPoly_one_right`, `moyalStarPoly_hbar_zero`,
  `moyalStarPoly_theta_zero`, `moyalStarPoly_X_mul_X`, `moyalStarPoly_X_comm`,
  `moyalStarPoly_assoc`, `MoyalPolyAlgebra`, `canonicalNCToMoyalPoly`,
  `canonicalNCToMoyalPoly_coord`.
* **Nested $R$-matrix commutators**: `nested_comm_identity`, `nested_comm_left_diag`,
  `nested_comm_right_diag`, `rMatrix_nested_comm`, `hecke_nested_comm_ne`,
  `hecke_nested_comm_ne_of_isDomain`, `hecke_nested_comm_left_ne_right`.
* **Polynomial $q$-star**: `qBivector_zero`, `qStarTerm_eq_zero_of_totalDegree_lt`,
  `qStarPoly_eq_sum_range`, `qStarPoly_add_left`, `qStarPoly_add_right`, `qStarPoly_smul_left`,
  `qStarPoly_smul_right`, `qStarPoly_zero_left`, `qStarPoly_zero_right`, `qStarPoly_one_left`,
  `qStarPoly_one_right`, `qStarPoly_zero_tensor`, `qStarPoly_flipRMatrix_one`,
  `qStarPoly_X_mul_X`, `qStarPoly_X_comm`, `qStarPoly_X_comm_of_antisymm`,
  `qStarPoly_hecke_X0_X1_comm`, `qStarPoly_hecke_comm_diff`, `qStarPoly_hecke_nonassoc`.

## Source correspondence

* Section 3.1 (`Moyal product on canonically non commutative spaces`): `moyalStarPoly_assoc`,
  `MoyalPolyAlgebra`, `canonicalNCToMoyalPoly`, `canonicalNCToMoyalPoly_coord` (analytic plane
  waves live in `AnalyticStarProducts`).
* Section 3.2 (`Product of functions on q-deformed space`): `nested_comm_identity`,
  `nested_comm_left_diag`, `nested_comm_right_diag`, `rMatrix_nested_comm`,
  `hecke_nested_comm_ne`, `qStarPoly_X_comm`, `qStarPoly_X_comm_of_antisymm`,
  `qStarPoly_hecke_X0_X1_comm`, `qStarPoly_hecke_comm_diff`, `qStarPoly_hecke_nonassoc` (analytic
  $q$-star and BCH series live in `AnalyticStarProducts`).

## Formalization notes

* Nested commutator (`nested_comm_identity`, `nested_comm_left_diag`, `nested_comm_right_diag`):
  corrects uncontracted dummy indices `c, m`, BCH substitution signs, and the repeated
  `[x^i, [x^i, x^j]]` LHS.
* Truncated $q$-star non-associativity (`qStarPoly_hecke_nonassoc`, `qStarPoly_hecke_comm_diff`):
  omitting higher BCH terms yields a non-associative product on the 2D Hecke quantum plane whose
  commutator differs from the defining $Q$-tensor commutator when $(1 - q^{-1})^2 \ne 0$.
-/

public section

namespace Papers.arxiv_2301_03108

open scoped BigOperators

section PolynomialMoyal

variable {R : Type*} [CommRing R]

private lemma iterPDeriv_zero_apply {D : ℕ} (idx : Fin 0 → Fin D)
    (f : MvPolynomial (Fin D) R) : iterPDeriv 0 idx f = f := by simp [iterPDeriv_zero]

private lemma iterPDeriv_succ_apply {D : ℕ} (n : ℕ) (idx : Fin (n + 1) → Fin D)
    (f : MvPolynomial (Fin D) R) : iterPDeriv (n + 1) idx f =
      MvPolynomial.pderiv (idx 0) (iterPDeriv n (fun r ↦ idx r.succ) f) := by
  rw [iterPDeriv_succ, LinearMap.comp_apply]; rfl

private lemma iterPDeriv_pderiv_comp {D : ℕ} (n : ℕ) (idx : Fin n → Fin D) (k : Fin D)
    (f : MvPolynomial (Fin D) R) :
    MvPolynomial.pderiv k (iterPDeriv n idx f) = iterPDeriv (n + 1) (Fin.cons k idx) f := by
  rw [iterPDeriv_succ_apply, Fin.cons_zero]; congr 1

private lemma iterPDeriv_pderiv_comm {D : ℕ} :
    ∀ (n : ℕ) (idx : Fin n → Fin D) (k : Fin D) (f : MvPolynomial (Fin D) R),
      iterPDeriv n idx (MvPolynomial.pderiv k f) = MvPolynomial.pderiv k (iterPDeriv n idx f)
  | 0, _, _, _ => by simp
  | n + 1, idx, k, f => by
      rw [iterPDeriv_succ_apply, iterPDeriv_succ_apply,
        iterPDeriv_pderiv_comm n (fun r ↦ idx r.succ) k f, MvPolynomial.pderiv_comm]

private lemma iterPDeriv_cast {D : ℕ} {m n : ℕ} (h : m = n) (idx : Fin n → Fin D)
    (f : MvPolynomial (Fin D) R) : iterPDeriv m (idx ∘ Fin.cast h) f = iterPDeriv n idx f := by
  subst h; rfl

private lemma totalDegree_pderiv_le_pred {D : ℕ} (i : Fin D) (f : MvPolynomial (Fin D) R) :
    (MvPolynomial.pderiv i f).totalDegree ≤ f.totalDegree - 1 := by
  refine Finset.sup_le fun m hm ↦ ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hmem : m + Finsupp.single i 1 ∈ f.support :=
    MvPolynomial.mem_support_iff.mpr fun h0 ↦ by simp [h0] at hm
  have hle := MvPolynomial.le_totalDegree hmem
  have hsum : (m + Finsupp.single i 1).sum (fun _ e ↦ e) = m.sum (fun _ e ↦ e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; simp
  omega

private lemma totalDegree_iterPDeriv_le {D : ℕ} :
    ∀ (n : ℕ) (idx : Fin n → Fin D) (f : MvPolynomial (Fin D) R),
      (iterPDeriv n idx f).totalDegree ≤ f.totalDegree - n
  | 0, _, f => by simp
  | n + 1, idx, f => by
      rw [iterPDeriv_succ_apply]
      exact le_trans (totalDegree_pderiv_le_pred _ _)
        (Nat.sub_le_sub_right (totalDegree_iterPDeriv_le n (fun r ↦ idx r.succ) f) 1)

private lemma iterPDeriv_iterPDeriv_eq_zero_of_lt {D : ℕ} {m n : ℕ}
    (idx : Fin m → Fin D) (jdx : Fin n → Fin D) (f : MvPolynomial (Fin D) R)
    (hf : f.totalDegree < m + n) : iterPDeriv m idx (iterPDeriv n jdx f) = 0 := by
  by_cases hn : f.totalDegree < n
  · rw [iterPDeriv_eq_zero_of_totalDegree_lt n jdx f hn, map_zero]
  · exact iterPDeriv_eq_zero_of_totalDegree_lt m idx _
      (Nat.lt_of_le_of_lt (totalDegree_iterPDeriv_le n jdx f) (by omega))

private lemma totalDegree_X_le_one {D : ℕ} (μ : Fin D) :
    (MvPolynomial.X μ : MvPolynomial (Fin D) R).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]; exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)

private lemma pderiv_moyalStarTerm {D : ℕ} [Algebra ℚ R] (hbar : R) (θ : Fin D → Fin D → R)
    (n : ℕ) (k : Fin D) (f g : MvPolynomial (Fin D) R) :
    MvPolynomial.pderiv k (moyalStarTerm D hbar θ n f g) =
      moyalStarTerm D hbar θ n (MvPolynomial.pderiv k f) g +
        moyalStarTerm D hbar θ n f (MvPolynomial.pderiv k g) := by
  simp only [moyalStarTerm_apply, Derivation.map_smul, map_sum, ← smul_add,
    ← Finset.sum_add_distrib]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_)
  rw [MvPolynomial.pderiv_mul, iterPDeriv_pderiv_comm, iterPDeriv_pderiv_comm]

private lemma starPoly_eq_sum_range {D : ℕ}
    (term : ℕ → MvPolynomial (Fin D) R →ₗ[R] MvPolynomial (Fin D) R →ₗ[R] MvPolynomial (Fin D) R)
    (hterm : ∀ n f g, f.totalDegree < n ∨ g.totalDegree < n → term n f g = 0)
    (f g : MvPolynomial (Fin D) R) (N : ℕ) (hN : min f.totalDegree g.totalDegree ≤ N) :
    ∑ n ∈ Finset.range (N + 1), term n f g =
      ∑ n ∈ Finset.range (f.totalDegree + 1), term n f g := by
  have hmin : ∀ M, min f.totalDegree g.totalDegree ≤ M →
      ∑ n ∈ Finset.range (M + 1), term n f g =
        ∑ n ∈ Finset.range (min f.totalDegree g.totalDegree + 1), term n f g := fun M hM ↦ by
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hM))]
    intro n _ hn; refine hterm n f g (min_lt_iff.mp ?_); rw [Finset.mem_range] at hn; omega
  exact (hmin N hN).trans (hmin f.totalDegree (min_le_left _ _)).symm

private lemma starPoly_add_left {D : ℕ}
    (term : ℕ → MvPolynomial (Fin D) R →ₗ[R] MvPolynomial (Fin D) R →ₗ[R] MvPolynomial (Fin D) R)
    (hterm : ∀ n f g, f.totalDegree < n ∨ g.totalDegree < n → term n f g = 0)
    (f₁ f₂ g : MvPolynomial (Fin D) R) :
    ∑ n ∈ Finset.range ((f₁ + f₂).totalDegree + 1), term n (f₁ + f₂) g =
      ∑ n ∈ Finset.range (f₁.totalDegree + 1), term n f₁ g +
        ∑ n ∈ Finset.range (f₂.totalDegree + 1), term n f₂ g := by
  let N := max (f₁ + f₂).totalDegree (max f₁.totalDegree f₂.totalDegree)
  rw [← starPoly_eq_sum_range term hterm (f₁ + f₂) g N (by omega),
    ← starPoly_eq_sum_range term hterm f₁ g N (by omega),
    ← starPoly_eq_sum_range term hterm f₂ g N (by omega), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_add, LinearMap.add_apply]

private lemma starPoly_smul_left {D : ℕ}
    (term : ℕ → MvPolynomial (Fin D) R →ₗ[R] MvPolynomial (Fin D) R →ₗ[R] MvPolynomial (Fin D) R)
    (hterm : ∀ n f g, f.totalDegree < n ∨ g.totalDegree < n → term n f g = 0)
    (r : R) (f g : MvPolynomial (Fin D) R) :
    ∑ n ∈ Finset.range ((r • f).totalDegree + 1), term n (r • f) g =
      r • ∑ n ∈ Finset.range (f.totalDegree + 1), term n f g := by
  let N := max (r • f).totalDegree f.totalDegree
  rw [← starPoly_eq_sum_range term hterm (r • f) g N (by omega),
    ← starPoly_eq_sum_range term hterm f g N (by omega), Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, LinearMap.smul_apply]

/-- `moyalStarTerm D hbar θ n f g` vanishes when `n` exceeds `f.totalDegree` or
`g.totalDegree`. -/
theorem moyalStarTerm_eq_zero_of_totalDegree_lt {D : ℕ} [Algebra ℚ R] (hbar : R)
    (θ : Fin D → Fin D → R) (n : ℕ) (f g : MvPolynomial (Fin D) R)
    (h : f.totalDegree < n ∨ g.totalDegree < n) : moyalStarTerm D hbar θ n f g = 0 := by
  rw [moyalStarTerm_apply]
  suffices hsum : (∑ idx : Fin n → Fin D, ∑ jdx : Fin n → Fin D,
      (∏ r : Fin n, θ (idx r) (jdx r)) • (iterPDeriv n idx f * iterPDeriv n jdx g)) = 0 by
    rw [hsum, smul_zero]
  refine Finset.sum_eq_zero fun idx _ ↦ Finset.sum_eq_zero fun jdx _ ↦ ?_
  rcases h with hf | hg
  · rw [iterPDeriv_eq_zero_of_totalDegree_lt n idx f hf, zero_mul, smul_zero]
  · rw [iterPDeriv_eq_zero_of_totalDegree_lt n jdx g hg, mul_zero, smul_zero]

/-- Truncation invariance for `moyalStarPoly` when `min f.totalDegree g.totalDegree ≤ N`. -/
theorem moyalStarPoly_eq_sum_range {D : ℕ} [Algebra ℚ R] (hbar : R) (θ : Fin D → Fin D → R)
    (f g : MvPolynomial (Fin D) R) (N : ℕ) (hN : min f.totalDegree g.totalDegree ≤ N) :
    ∑ n ∈ Finset.range (N + 1), moyalStarTerm D hbar θ n f g = moyalStarPoly D hbar θ f g := by
  rw [moyalStarPoly_def]
  exact starPoly_eq_sum_range (moyalStarTerm D hbar θ)
    (moyalStarTerm_eq_zero_of_totalDegree_lt hbar θ) f g N hN

/-- Left additivity of `moyalStarPoly`. -/
theorem moyalStarPoly_add_left {D : ℕ} [Algebra ℚ R] (hbar : R) (θ : Fin D → Fin D → R)
    (f₁ f₂ g : MvPolynomial (Fin D) R) :
    moyalStarPoly D hbar θ (f₁ + f₂) g =
      moyalStarPoly D hbar θ f₁ g + moyalStarPoly D hbar θ f₂ g := by
  simp only [moyalStarPoly_def]
  exact starPoly_add_left (moyalStarTerm D hbar θ)
    (moyalStarTerm_eq_zero_of_totalDegree_lt hbar θ) f₁ f₂ g

/-- Right additivity of `moyalStarPoly`. -/
theorem moyalStarPoly_add_right {D : ℕ} [Algebra ℚ R] (hbar : R) (θ : Fin D → Fin D → R)
    (f g₁ g₂ : MvPolynomial (Fin D) R) :
    moyalStarPoly D hbar θ f (g₁ + g₂) =
      moyalStarPoly D hbar θ f g₁ + moyalStarPoly D hbar θ f g₂ := by
  simp only [moyalStarPoly_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ map_add _ _ _

/-- Left $R$-scalar homogeneity of `moyalStarPoly`. -/
theorem moyalStarPoly_smul_left {D : ℕ} [Algebra ℚ R] (hbar : R) (θ : Fin D → Fin D → R)
    (r : R) (f g : MvPolynomial (Fin D) R) :
    moyalStarPoly D hbar θ (r • f) g = r • moyalStarPoly D hbar θ f g := by
  simp only [moyalStarPoly_def]
  exact starPoly_smul_left (moyalStarTerm D hbar θ)
    (moyalStarTerm_eq_zero_of_totalDegree_lt hbar θ) r f g

/-- Right $R$-scalar homogeneity of `moyalStarPoly`. -/
theorem moyalStarPoly_smul_right {D : ℕ} [Algebra ℚ R] (hbar : R) (θ : Fin D → Fin D → R)
    (r : R) (f g : MvPolynomial (Fin D) R) :
    moyalStarPoly D hbar θ f (r • g) = r • moyalStarPoly D hbar θ f g := by
  simp only [moyalStarPoly_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ map_smul _ _ _

/-- Left zero law for `moyalStarPoly`. -/
@[simp] theorem moyalStarPoly_zero_left {D : ℕ} [Algebra ℚ R] (hbar : R) (θ : Fin D → Fin D → R)
    (g : MvPolynomial (Fin D) R) : moyalStarPoly D hbar θ 0 g = 0 := by
  rw [moyalStarPoly_def]; simp

/-- Right zero law for `moyalStarPoly`. -/
@[simp] theorem moyalStarPoly_zero_right {D : ℕ} [Algebra ℚ R] (hbar : R) (θ : Fin D → Fin D → R)
    (f : MvPolynomial (Fin D) R) : moyalStarPoly D hbar θ f 0 = 0 := by
  rw [moyalStarPoly_def]; simp

/-- Left unit law `1 ⋆ f = f` for `moyalStarPoly`. -/
@[simp] theorem moyalStarPoly_one_left {D : ℕ} [Algebra ℚ R] (hbar : R) (θ : Fin D → Fin D → R)
    (f : MvPolynomial (Fin D) R) : moyalStarPoly D hbar θ 1 f = f := by
  rw [← moyalStarPoly_eq_sum_range hbar θ 1 f 0 (by simp)]; simp [moyalStarTerm_apply]

/-- Right unit law `f ⋆ 1 = f` for `moyalStarPoly`. -/
@[simp] theorem moyalStarPoly_one_right {D : ℕ} [Algebra ℚ R] (hbar : R) (θ : Fin D → Fin D → R)
    (f : MvPolynomial (Fin D) R) : moyalStarPoly D hbar θ f 1 = f := by
  rw [← moyalStarPoly_eq_sum_range hbar θ f 1 0 (by simp)]; simp [moyalStarTerm_apply]

/-- Classical limit `hbar = 0` of `moyalStarPoly`, recovering ordinary multiplication. -/
@[simp] theorem moyalStarPoly_hbar_zero {D : ℕ} [Algebra ℚ R] (θ : Fin D → Fin D → R)
    (f g : MvPolynomial (Fin D) R) : moyalStarPoly D 0 θ f g = f * g := by
  rw [moyalStarPoly_def, Finset.sum_range_succ',
    Finset.sum_eq_zero (fun k _ ↦ by simp [moyalStarTerm_apply, zero_pow (Nat.succ_ne_zero k)]),
    zero_add]; simp [moyalStarTerm_apply]

/-- Commutative limit `θ = 0` of `moyalStarPoly`, recovering ordinary multiplication. -/
@[simp] theorem moyalStarPoly_theta_zero {D : ℕ} [Algebra ℚ R] (hbar : R)
    (f g : MvPolynomial (Fin D) R) :
    moyalStarPoly D hbar (0 : Fin D → Fin D → R) f g = f * g := by
  rw [moyalStarPoly_def, Finset.sum_range_succ',
    Finset.sum_eq_zero (fun _ _ ↦ by simp [moyalStarTerm_apply]), zero_add]
  simp [moyalStarTerm_apply]

private lemma moyalStarTerm_one_apply {D : ℕ} [Algebra ℚ R] (hbar : R) (θ : Fin D → Fin D → R)
    (f g : MvPolynomial (Fin D) R) :
    moyalStarTerm D hbar θ 1 f g = (algebraMap ℚ R (1 / 2) * hbar) •
      ∑ a : Fin D, ∑ b : Fin D, θ a b • (MvPolynomial.pderiv a f * MvPolynomial.pderiv b g) := by
  rw [moyalStarTerm_apply]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_mul, pow_one,
    Fin.prod_univ_one]
  have h1 : ∀ (idx : Fin 1 → Fin D) (p : MvPolynomial (Fin D) R),
      iterPDeriv 1 idx p = MvPolynomial.pderiv (idx 0) p := fun idx p ↦ by
    rw [iterPDeriv_succ_apply, iterPDeriv_zero_apply]
  simp_rw [h1]; rw [mul_comm hbar]; congr 1
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin D)) _ _ fun _ ↦
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin D)) _ _ fun _ ↦ rfl

/-- Moyal star product of two linear coordinates `X μ` and `X ν`. -/
theorem moyalStarPoly_X_mul_X {D : ℕ} [Algebra ℚ R] (hbar : R) (θ : Fin D → Fin D → R)
    (μ ν : Fin D) :
    moyalStarPoly D hbar θ (MvPolynomial.X μ) (MvPolynomial.X ν : MvPolynomial (Fin D) R) =
      MvPolynomial.X μ * MvPolynomial.X ν + (algebraMap ℚ R (1 / 2) * hbar * θ μ ν) • 1 := by
  rw [← moyalStarPoly_eq_sum_range hbar θ _ _ 1 (by simp [totalDegree_X_le_one]),
    Finset.sum_range_succ, Finset.sum_range_one, moyalStarTerm_one_apply]
  simp [moyalStarTerm_apply, MvPolynomial.pderiv_X, Pi.single_apply, smul_smul]

/-- Star commutator of two linear coordinates `X μ` and `X ν` when `θ` is antisymmetric. -/
theorem moyalStarPoly_X_comm {D : ℕ} [Algebra ℚ R] (hbar : R) (θ : Fin D → Fin D → R)
    (hθ : ∀ μ ν, θ ν μ = -θ μ ν) (μ ν : Fin D) :
    moyalStarPoly D hbar θ (MvPolynomial.X μ) (MvPolynomial.X ν : MvPolynomial (Fin D) R) -
        moyalStarPoly D hbar θ (MvPolynomial.X ν) (MvPolynomial.X μ) =
      (hbar * θ μ ν) • (1 : MvPolynomial (Fin D) R) := by
  rw [moyalStarPoly_X_mul_X, moyalStarPoly_X_mul_X, hθ μ ν,
    mul_comm (MvPolynomial.X ν) (MvPolynomial.X μ), mul_neg, neg_smul,
    add_sub_add_left_eq_sub, sub_neg_eq_add, ← add_smul]
  have h12 : algebraMap ℚ R (1 / 2) + algebraMap ℚ R (1 / 2) = 1 := by rw [← map_add]; norm_num
  rw [show algebraMap ℚ R (1 / 2) * hbar * θ μ ν + algebraMap ℚ R (1 / 2) * hbar * θ μ ν =
    (algebraMap ℚ R (1 / 2) + algebraMap ℚ R (1 / 2)) * (hbar * θ μ ν) by ring, h12, one_mul]

private lemma succMap_orderEmb {m : ℕ} (T : Finset (Fin m)) :
    (fun i : Fin T.card ↦ (T.orderEmbOfFin rfl i).succ) =
      ⇑((T.map (Fin.succEmb m)).orderEmbOfFin (by simp)) :=
  Finset.orderEmbOfFin_unique _
    (fun i ↦ Finset.mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem T rfl i, rfl⟩)
    (fun _ _ hij ↦ Fin.succ_lt_succ_iff.mpr ((T.orderEmbOfFin rfl).strictMono hij))

private lemma insertZero_succMap_card {m : ℕ} (T : Finset (Fin m)) :
    (insert (0 : Fin (m + 1)) (T.map (Fin.succEmb m))).card = T.card + 1 := by
  rw [Finset.card_insert_of_notMem (by simp [Finset.mem_map]), Finset.card_map]

private lemma insertZero_succMap_orderEmb {m : ℕ} (T : Finset (Fin m)) :
    Fin.cons (0 : Fin (m + 1)) (fun i : Fin T.card ↦ (T.orderEmbOfFin rfl i).succ) =
      ⇑((insert (0 : Fin (m + 1)) (T.map (Fin.succEmb m))).orderEmbOfFin
        (insertZero_succMap_card T)) := by
  refine Finset.orderEmbOfFin_unique _ (fun i ↦ Fin.cases (Finset.mem_insert_self 0 _)
    (fun r ↦ Finset.mem_insert_of_mem (Finset.mem_map.mpr
      ⟨_, Finset.orderEmbOfFin_mem T rfl r, rfl⟩)) i) fun i j hij ↦ ?_
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨b, rfl⟩
  · exact absurd hij (lt_irrefl _)
  · exact Fin.succ_pos _
  · exact absurd hij (Fin.not_lt_zero _)
  · exact Fin.succ_lt_succ_iff.mpr
      ((T.orderEmbOfFin rfl).strictMono (Fin.succ_lt_succ_iff.mp hij))

private lemma iterPDeriv_finset_congr {m D : ℕ} {S T : Finset (Fin m)} (h : S = T)
    (idx : Fin m → Fin D) (f : MvPolynomial (Fin D) R) :
    iterPDeriv S.card (fun i ↦ idx (S.orderEmbOfFin rfl i)) f =
      iterPDeriv T.card (fun i ↦ idx (T.orderEmbOfFin rfl i)) f := by subst h; rfl

private lemma iterPDeriv_succMap {m D : ℕ} (T : Finset (Fin m))
    (idx : Fin (m + 1) → Fin D) (f : MvPolynomial (Fin D) R) :
    iterPDeriv (T.map (Fin.succEmb m)).card
      (fun i ↦ idx ((T.map (Fin.succEmb m)).orderEmbOfFin rfl i)) f =
      iterPDeriv T.card (fun i ↦ idx (T.orderEmbOfFin rfl i).succ) f := by
  have hc : (T.map (Fin.succEmb m)).card = T.card := Finset.card_map (Fin.succEmb m)
  rw [show (fun i : Fin (T.map (Fin.succEmb m)).card ↦
      idx ((T.map (Fin.succEmb m)).orderEmbOfFin rfl i)) =
      (fun i : Fin T.card ↦ idx (T.orderEmbOfFin rfl i).succ) ∘ Fin.cast hc from
    funext fun i ↦ congrArg idx (congrFun (succMap_orderEmb T).symm (Fin.cast hc i)),
    iterPDeriv_cast]

private lemma iterPDeriv_insertZero_succMap {m D : ℕ} (T : Finset (Fin m))
    (idx : Fin (m + 1) → Fin D) (f : MvPolynomial (Fin D) R) :
    iterPDeriv (insert (0 : Fin (m + 1)) (T.map (Fin.succEmb m))).card
      (fun i ↦ idx ((insert (0 : Fin (m + 1)) (T.map (Fin.succEmb m))).orderEmbOfFin rfl i)) f =
      MvPolynomial.pderiv (idx 0)
        (iterPDeriv T.card (fun i ↦ idx (T.orderEmbOfFin rfl i).succ) f) := by
  let S := insert (0 : Fin (m + 1)) (T.map (Fin.succEmb m))
  change iterPDeriv S.card (fun i ↦ idx (S.orderEmbOfFin rfl i)) f = _
  have hSc : S.card = T.card + 1 := insertZero_succMap_card T
  have h1 : (fun i : Fin S.card ↦ idx (S.orderEmbOfFin rfl i)) =
      (fun i : Fin (T.card + 1) ↦ idx (S.orderEmbOfFin hSc i)) ∘ Fin.cast hSc := rfl
  have h2 : (fun i : Fin (T.card + 1) ↦ idx (S.orderEmbOfFin hSc i)) =
      Fin.cons (idx 0) (fun i : Fin T.card ↦ idx (T.orderEmbOfFin rfl i).succ) := by
    funext i; rw [← insertZero_succMap_orderEmb T]; exact Fin.cases rfl (fun _ ↦ rfl) i
  rw [h1, iterPDeriv_cast hSc, h2, iterPDeriv_pderiv_comp]

private lemma iterPDeriv_moyalStarTerm_mul_choose {D : ℕ} [Algebra ℚ R] (hbar : R)
    (θ : Fin D → Fin D → R) (p : ℕ) :
    ∀ (m : ℕ) (idx : Fin m → Fin D) (f g : MvPolynomial (Fin D) R),
      iterPDeriv m idx (moyalStarTerm D hbar θ p f g) =
        ∑ S : Finset (Fin m), moyalStarTerm D hbar θ p
          (iterPDeriv S.card (fun i ↦ idx (S.orderEmbOfFin rfl i)) f)
          (iterPDeriv Sᶜ.card (fun i ↦ idx (Sᶜ.orderEmbOfFin rfl i)) g)
  | 0, idx, f, g => by
      have hu : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
        ext S; simp [Finset.eq_empty_of_forall_notMem]
      have hce : (∅ : Finset (Fin 0))ᶜ = ∅ :=
        Finset.eq_empty_of_forall_notMem fun x _ ↦ Fin.elim0 x
      change iterPDeriv 0 idx (moyalStarTerm D hbar θ p f g) =
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin 0))), _
      rw [iterPDeriv_zero_apply, hu, Finset.sum_singleton, iterPDeriv_finset_congr hce idx g]
      simp
  | m + 1, idx, f, g => by
      rw [iterPDeriv_succ_apply,
        iterPDeriv_moyalStarTerm_mul_choose hbar θ p m (fun r ↦ idx r.succ) f g, map_sum]
      simp_rw [pderiv_moyalStarTerm]; rw [Finset.sum_add_distrib]; symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun S : Finset (Fin (m + 1)) ↦ (0 : Fin (m + 1)) ∈ S)]
      have hc1 : ∀ T : Finset (Fin m),
          (insert (0 : Fin (m + 1)) (T.map (Fin.succEmb m)))ᶜ = Tᶜ.map (Fin.succEmb m) :=
        fun T ↦ by ext x; refine Fin.cases ?_ ?_ x <;> simp [Finset.mem_map]
      have hc2 : ∀ T : Finset (Fin m),
          (T.map (Fin.succEmb m))ᶜ = insert (0 : Fin (m + 1)) (Tᶜ.map (Fin.succEmb m)) :=
        fun T ↦ by ext x; refine Fin.cases ?_ ?_ x <;> simp [Finset.mem_map]
      change (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (m + 1)) ↦ 0 ∈ S), _) +
          (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (m + 1)) ↦ 0 ∉ S), _) =
        (∑ T ∈ (Finset.univ : Finset (Finset (Fin m))), _) +
          (∑ T ∈ (Finset.univ : Finset (Finset (Fin m))), _)
      congr 1 <;> symm
      · refine Finset.sum_bij (fun (T : Finset (Fin m)) _ ↦ insert 0 (T.map (Fin.succEmb m)))
          (fun _ _ ↦ by simp)
          (fun T₁ _ T₂ _ h ↦ by
            have he := congrArg (fun S : Finset (Fin (m + 1)) ↦ S.erase 0) h
            rw [Finset.erase_insert (by simp), Finset.erase_insert (by simp)] at he
            exact Finset.map_inj.mp he)
          (fun S hS ↦ ⟨Finset.univ.filter (fun r : Fin m ↦ r.succ ∈ S), Finset.mem_univ _, by
            ext x; refine Fin.cases ?_ (fun r ↦ by simp) x
            simpa using (Finset.mem_filter.mp hS).2⟩)
          (fun T _ ↦ by rw [iterPDeriv_insertZero_succMap, iterPDeriv_finset_congr (hc1 T),
            iterPDeriv_succMap])
      · refine Finset.sum_bij (fun (T : Finset (Fin m)) _ ↦ T.map (Fin.succEmb m))
          (fun _ _ ↦ by simp) (fun _ _ _ _ h ↦ Finset.map_inj.mp h)
          (fun S hS ↦ ⟨Finset.univ.filter (fun r : Fin m ↦ r.succ ∈ S), Finset.mem_univ _, by
            ext x; refine Fin.cases ?_ (fun r ↦ by simp) x
            simpa using (Finset.mem_filter.mp hS).2⟩)
          (fun T _ ↦ by rw [iterPDeriv_succMap, iterPDeriv_finset_congr (hc2 T),
            iterPDeriv_insertZero_succMap])

private def finConsEquiv (n D : ℕ) : Fin D × (Fin n → Fin D) ≃ (Fin (n + 1) → Fin D) where
  toFun p := Fin.cons p.1 p.2
  invFun idx := (idx 0, fun r ↦ idx r.succ)
  left_inv p := by
    cases p with
    | mk a f => exact Prod.ext rfl (funext fun r ↦ @Fin.cons_succ _ (fun _ ↦ Fin D) a f r)
  right_inv _ := funext (Fin.cases rfl (fun _ ↦ rfl))

private lemma sum_finSucc_theta {D n : ℕ} {M : Type*} [AddCommMonoid M] [Module R M]
    (θ : Fin D → Fin D → R) (F : (Fin (n + 1) → Fin D) → (Fin (n + 1) → Fin D) → M) :
    (∑ idx : Fin (n + 1) → Fin D, ∑ jdx : Fin (n + 1) → Fin D,
        (∏ r : Fin (n + 1), θ (idx r) (jdx r)) • F idx jdx) =
      ∑ a : Fin D, ∑ b : Fin D, θ a b • ∑ idx : Fin n → Fin D, ∑ jdx : Fin n → Fin D,
        (∏ r : Fin n, θ (idx r) (jdx r)) • F (Fin.cons a idx) (Fin.cons b jdx) := by
  have h1 : ∀ G : (Fin (n + 1) → Fin D) → M,
      (∑ idx : Fin (n + 1) → Fin D, G idx) =
        ∑ a : Fin D, ∑ idx : Fin n → Fin D, G (Fin.cons a idx) := fun G ↦ by
    rw [← Fintype.sum_equiv (finConsEquiv n D) (fun p ↦ G (Fin.cons p.1 p.2)) G (fun _ ↦ rfl),
      Fintype.sum_prod_type]
  rw [h1]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  refine (Finset.sum_congr rfl fun idx _ ↦ h1 _).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun jdx _ ↦ ?_
  rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_zero]
  have ht : (∏ r : Fin n,
      θ (Fin.cons (α := fun _ ↦ Fin D) a idx r.succ)
        (Fin.cons (α := fun _ ↦ Fin D) b jdx r.succ)) =
      ∏ r : Fin n, θ (idx r) (jdx r) :=
    Finset.prod_congr rfl fun r _ ↦ by
      rw [@Fin.cons_succ _ (fun _ ↦ Fin D), @Fin.cons_succ _ (fun _ ↦ Fin D)]
  rw [ht, mul_smul]

private lemma sum_comm_2_2 {A B C E M : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype E]
    [AddCommMonoid M] (g : A → B → C → E → M) :
    (∑ a : A, ∑ b : B, ∑ c : C, ∑ e : E, g a b c e) =
      ∑ c : C, ∑ e : E, ∑ a : A, ∑ b : B, g a b c e :=
  calc (∑ a : A, ∑ b : B, ∑ c : C, ∑ e : E, g a b c e)
    _ = ∑ p : A × B, ∑ q : C × E, g p.1 p.2 q.1 q.2 := by simp [Fintype.sum_prod_type]
    _ = ∑ q : C × E, ∑ p : A × B, g p.1 p.2 q.1 q.2 := Finset.sum_comm
    _ = _ := by simp [Fintype.sum_prod_type]

private lemma sum_2_range_comm {A B M : Type*} [Fintype A] [Fintype B] [AddCommMonoid M]
    (n : ℕ) (g : A → B → ℕ → M) :
    (∑ a : A, ∑ b : B, ∑ k ∈ Finset.range n, g a b k) =
      ∑ k ∈ Finset.range n, ∑ a : A, ∑ b : B, g a b k :=
  calc (∑ a : A, ∑ b : B, ∑ k ∈ Finset.range n, g a b k)
    _ = ∑ p : A × B, ∑ k ∈ Finset.range n, g p.1 p.2 k := by simp [Fintype.sum_prod_type]
    _ = ∑ k ∈ Finset.range n, ∑ p : A × B, g p.1 p.2 k := Finset.sum_comm
    _ = _ := by simp [Fintype.sum_prod_type]

private noncomputable def moyalRaw {D : ℕ} (θ : Fin D → Fin D → R) (n : ℕ)
    (f g : MvPolynomial (Fin D) R) : MvPolynomial (Fin D) R :=
  ∑ idx : Fin n → Fin D, ∑ jdx : Fin n → Fin D,
    (∏ r : Fin n, θ (idx r) (jdx r)) • (iterPDeriv n idx f * iterPDeriv n jdx g)

private lemma moyalRaw_zero {D : ℕ} (θ : Fin D → Fin D → R) (f g : MvPolynomial (Fin D) R) :
    moyalRaw θ 0 f g = f * g := by simp [moyalRaw]

private lemma moyalRaw_succ {D : ℕ} (θ : Fin D → Fin D → R) (n : ℕ)
    (f g : MvPolynomial (Fin D) R) :
    moyalRaw θ (n + 1) f g =
      ∑ a : Fin D, ∑ b : Fin D,
        θ a b • moyalRaw θ n (MvPolynomial.pderiv a f) (MvPolynomial.pderiv b g) := by
  rw [moyalRaw, sum_finSucc_theta]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    congrArg (_ • ·) (Finset.sum_congr rfl fun idx _ ↦ Finset.sum_congr rfl fun jdx _ ↦ ?_)
  rw [← iterPDeriv_pderiv_comp, ← iterPDeriv_pderiv_comp, iterPDeriv_pderiv_comm,
    iterPDeriv_pderiv_comm]

private lemma pderiv_moyalRaw {D : ℕ} (θ : Fin D → Fin D → R) (n : ℕ) (k : Fin D)
    (f g : MvPolynomial (Fin D) R) :
    MvPolynomial.pderiv k (moyalRaw θ n f g) =
      moyalRaw θ n (MvPolynomial.pderiv k f) g + moyalRaw θ n f (MvPolynomial.pderiv k g) := by
  simp only [moyalRaw, map_sum, Derivation.map_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [MvPolynomial.pderiv_mul, iterPDeriv_pderiv_comm, iterPDeriv_pderiv_comm, smul_add]

private lemma moyalRaw_add_left {D : ℕ} (θ : Fin D → Fin D → R) (n : ℕ)
    (f₁ f₂ g : MvPolynomial (Fin D) R) :
    moyalRaw θ n (f₁ + f₂) g = moyalRaw θ n f₁ g + moyalRaw θ n f₂ g := by
  simp only [moyalRaw, map_add, add_mul, smul_add, Finset.sum_add_distrib]

private lemma moyalRaw_add_right {D : ℕ} (θ : Fin D → Fin D → R) (n : ℕ)
    (f g₁ g₂ : MvPolynomial (Fin D) R) :
    moyalRaw θ n f (g₁ + g₂) = moyalRaw θ n f g₁ + moyalRaw θ n f g₂ := by
  simp only [moyalRaw, map_add, mul_add, smul_add, Finset.sum_add_distrib]

private lemma moyalRaw_smul_left {D : ℕ} (θ : Fin D → Fin D → R) (n : ℕ)
    (c : R) (f g : MvPolynomial (Fin D) R) :
    moyalRaw θ n (c • f) g = c • moyalRaw θ n f g := by
  simp only [moyalRaw, map_smul, smul_mul_assoc, smul_comm (_ : R) c, Finset.smul_sum]

private lemma moyalRaw_smul_right {D : ℕ} (θ : Fin D → Fin D → R) (n : ℕ)
    (c : R) (f g : MvPolynomial (Fin D) R) :
    moyalRaw θ n f (c • g) = c • moyalRaw θ n f g := by
  simp only [moyalRaw, map_smul, mul_smul_comm, smul_comm (_ : R) c, Finset.smul_sum]

private noncomputable def moyalTripleRaw {D : ℕ} (θ : Fin D → Fin D → R)
    (p a b : ℕ) (f g h : MvPolynomial (Fin D) R) : MvPolynomial (Fin D) R :=
  ∑ idxp : Fin p → Fin D, ∑ jdxp : Fin p → Fin D,
  ∑ idxa : Fin a → Fin D, ∑ kdxpa : Fin a → Fin D,
  ∑ jdxq : Fin b → Fin D, ∑ kdxqb : Fin b → Fin D,
    ((∏ u : Fin p, θ (idxp u) (jdxp u)) * (∏ v : Fin a, θ (idxa v) (kdxpa v)) *
      (∏ w : Fin b, θ (jdxq w) (kdxqb w))) •
      (iterPDeriv p idxp (iterPDeriv a idxa f) * iterPDeriv p jdxp (iterPDeriv b jdxq g) *
        iterPDeriv a kdxpa (iterPDeriv b kdxqb h))

private lemma moyalTripleRaw_left_step {D : ℕ} (θ : Fin D → Fin D → R) (p a b : ℕ)
    (f g h : MvPolynomial (Fin D) R) :
    (∑ i : Fin D, ∑ k : Fin D,
        θ i k • moyalTripleRaw θ p a b (MvPolynomial.pderiv i f) g (MvPolynomial.pderiv k h)) =
      moyalTripleRaw θ p (a + 1) b f g h := by
  simp only [moyalTripleRaw, Finset.smul_sum]; rw [sum_comm_2_2]
  refine Finset.sum_congr rfl fun idxp _ ↦ Finset.sum_congr rfl fun jdxp _ ↦ ?_
  let F : (Fin (a + 1) → Fin D) → (Fin (a + 1) → Fin D) → MvPolynomial (Fin D) R :=
    fun idxa' kdxpa' ↦ ∑ jdxq : Fin b → Fin D, ∑ kdxqb : Fin b → Fin D,
      ((∏ u : Fin p, θ (idxp u) (jdxp u)) * (∏ w : Fin b, θ (jdxq w) (kdxqb w))) •
        (iterPDeriv p idxp (iterPDeriv (a + 1) idxa' f) *
          iterPDeriv p jdxp (iterPDeriv b jdxq g) *
          iterPDeriv (a + 1) kdxpa' (iterPDeriv b kdxqb h))
  trans ∑ i : Fin D, ∑ k : Fin D, θ i k • ∑ idxa : Fin a → Fin D, ∑ kdxpa : Fin a → Fin D,
      (∏ v : Fin a, θ (idxa v) (kdxpa v)) • F (Fin.cons i idxa) (Fin.cons k kdxpa)
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun idxa _ ↦ ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun kdxpa _ ↦ ?_
    simp only [F, Finset.smul_sum]
    refine Finset.sum_congr rfl fun jdxq _ ↦ Finset.sum_congr rfl fun kdxqb _ ↦ ?_
    rw [iterPDeriv_pderiv_comm, iterPDeriv_pderiv_comp, iterPDeriv_pderiv_comm,
      iterPDeriv_pderiv_comm, iterPDeriv_pderiv_comp, smul_smul, smul_smul, smul_smul]
    exact congrArg (· • _) (by ring)
  rw [← sum_finSucc_theta θ F]
  refine Finset.sum_congr rfl fun idxa _ ↦ Finset.sum_congr rfl fun kdxpa _ ↦ ?_
  simp only [F, Finset.smul_sum]
  refine Finset.sum_congr rfl fun jdxq _ ↦ Finset.sum_congr rfl fun kdxqb _ ↦ ?_
  rw [smul_smul]; exact congrArg (· • _) (by ring)

private lemma moyalTripleRaw_mid_step {D : ℕ} (θ : Fin D → Fin D → R) (p a b : ℕ)
    (f g h : MvPolynomial (Fin D) R) :
    (∑ i : Fin D, ∑ k : Fin D,
        θ i k • moyalTripleRaw θ p a b f (MvPolynomial.pderiv i g) (MvPolynomial.pderiv k h)) =
      moyalTripleRaw θ p a (b + 1) f g h := by
  simp only [moyalTripleRaw, Finset.smul_sum]; rw [sum_comm_2_2]
  refine Finset.sum_congr rfl fun idxp _ ↦ Finset.sum_congr rfl fun jdxp _ ↦ ?_
  rw [sum_comm_2_2]
  refine Finset.sum_congr rfl fun idxa _ ↦ Finset.sum_congr rfl fun kdxpa _ ↦ ?_
  let F : (Fin (b + 1) → Fin D) → (Fin (b + 1) → Fin D) → MvPolynomial (Fin D) R :=
    fun jdxq' kdxqb' ↦
      ((∏ u : Fin p, θ (idxp u) (jdxp u)) * (∏ v : Fin a, θ (idxa v) (kdxpa v))) •
        (iterPDeriv p idxp (iterPDeriv a idxa f) *
          iterPDeriv p jdxp (iterPDeriv (b + 1) jdxq' g) *
          iterPDeriv a kdxpa (iterPDeriv (b + 1) kdxqb' h))
  trans ∑ i : Fin D, ∑ k : Fin D, θ i k • ∑ jdxq : Fin b → Fin D, ∑ kdxqb : Fin b → Fin D,
      (∏ w : Fin b, θ (jdxq w) (kdxqb w)) • F (Fin.cons i jdxq) (Fin.cons k kdxqb)
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun jdxq _ ↦ ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun kdxqb _ ↦ ?_
    simp only [F]; rw [iterPDeriv_pderiv_comm, iterPDeriv_pderiv_comp, iterPDeriv_pderiv_comm,
      iterPDeriv_pderiv_comp, smul_smul, smul_smul, smul_smul]
    exact congrArg (· • _) (by ring)
  rw [← sum_finSucc_theta θ F]
  refine Finset.sum_congr rfl fun jdxq _ ↦ Finset.sum_congr rfl fun kdxqb _ ↦ ?_
  simp only [F]; rw [smul_smul]; exact congrArg (· • _) (by ring)

private lemma moyalTripleRaw_outer_step {D : ℕ} (θ : Fin D → Fin D → R) (p a b : ℕ)
    (f g h : MvPolynomial (Fin D) R) :
    (∑ i : Fin D, ∑ j : Fin D,
        θ i j • moyalTripleRaw θ p a b (MvPolynomial.pderiv i f) (MvPolynomial.pderiv j g) h) =
      moyalTripleRaw θ (p + 1) a b f g h := by
  simp only [moyalTripleRaw]
  let F : (Fin (p + 1) → Fin D) → (Fin (p + 1) → Fin D) → MvPolynomial (Fin D) R :=
    fun idxp' jdxp' ↦ ∑ idxa : Fin a → Fin D, ∑ kdxpa : Fin a → Fin D,
      ∑ jdxq : Fin b → Fin D, ∑ kdxqb : Fin b → Fin D,
        ((∏ v : Fin a, θ (idxa v) (kdxpa v)) * (∏ w : Fin b, θ (jdxq w) (kdxqb w))) •
          (iterPDeriv (p + 1) idxp' (iterPDeriv a idxa f) *
            iterPDeriv (p + 1) jdxp' (iterPDeriv b jdxq g) *
            iterPDeriv a kdxpa (iterPDeriv b kdxqb h))
  trans ∑ i : Fin D, ∑ j : Fin D, θ i j • ∑ idxp : Fin p → Fin D, ∑ jdxp : Fin p → Fin D,
      (∏ u : Fin p, θ (idxp u) (jdxp u)) • F (Fin.cons i idxp) (Fin.cons j jdxp)
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ congrArg (_ • ·) <|
      Finset.sum_congr rfl fun idxp _ ↦ Finset.sum_congr rfl fun jdxp _ ↦ ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun idxa _ ↦ ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun kdxpa _ ↦ ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun jdxq _ ↦ ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun kdxqb _ ↦ ?_
    rw [iterPDeriv_pderiv_comm, iterPDeriv_pderiv_comm, iterPDeriv_pderiv_comp,
      iterPDeriv_pderiv_comm, iterPDeriv_pderiv_comm, iterPDeriv_pderiv_comp, smul_smul,
      mul_assoc]
  rw [← sum_finSucc_theta θ F]
  refine Finset.sum_congr rfl fun idxp _ ↦ Finset.sum_congr rfl fun jdxp _ ↦ ?_
  simp only [F, Finset.smul_sum]
  refine Finset.sum_congr rfl fun idxa _ ↦ Finset.sum_congr rfl fun kdxpa _ ↦
    Finset.sum_congr rfl fun jdxq _ ↦ Finset.sum_congr rfl fun kdxqb _ ↦ ?_
  rw [smul_smul]; exact congrArg (· • _) (by ring)

private lemma sum_choose_pascal {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ → ℕ → M) :
    (∑ a ∈ Finset.range (n + 1), (n.choose a) • F (a + 1) (n - a)) +
        (∑ a ∈ Finset.range (n + 1), (n.choose a) • F a (n - a + 1)) =
      ∑ a ∈ Finset.range (n + 2), ((n + 1).choose a) • F a (n + 1 - a) := by
  rw [Finset.sum_range_succ, Nat.choose_self, one_nsmul, Nat.sub_self,
    Finset.sum_range_succ' (fun a ↦ (n.choose a) • F a (n - a + 1)), Nat.choose_zero_right,
    one_nsmul, Nat.sub_zero, Finset.sum_range_succ (fun a ↦ ((n + 1).choose a) • F a (n + 1 - a)),
    Nat.choose_self, one_nsmul, Nat.sub_self,
    Finset.sum_range_succ' (fun a ↦ ((n + 1).choose a) • F a (n + 1 - a)), Nat.choose_zero_right,
    one_nsmul, Nat.sub_zero]
  have hmid : (∑ x ∈ Finset.range n, (n.choose x) • F (x + 1) (n - x)) +
      ∑ x ∈ Finset.range n, (n.choose (x + 1)) • F (x + 1) (n - (x + 1) + 1) =
      ∑ x ∈ Finset.range n, ((n + 1).choose (x + 1)) • F (x + 1) (n + 1 - (x + 1)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxn : x < n := Finset.mem_range.mp hx
    rw [show n - (x + 1) + 1 = n - x by omega, show n + 1 - (x + 1) = n - x by omega,
      ← add_nsmul, Nat.choose_succ_succ]
  calc (∑ x ∈ Finset.range n, (n.choose x) • F (x + 1) (n - x)) + F (n + 1) 0 +
        ((∑ x ∈ Finset.range n, (n.choose (x + 1)) • F (x + 1) (n - (x + 1) + 1)) +
          F 0 (n + 1))
    _ = F 0 (n + 1) + ((∑ x ∈ Finset.range n, (n.choose x) • F (x + 1) (n - x)) +
          ∑ x ∈ Finset.range n, (n.choose (x + 1)) • F (x + 1) (n - (x + 1) + 1)) +
          F (n + 1) 0 := by abel
    _ = _ := by rw [hmid]; abel

private lemma moyalRaw_left_expand {D : ℕ} (θ : Fin D → Fin D → R) (p : ℕ) :
    ∀ (q : ℕ) (f g h : MvPolynomial (Fin D) R),
      moyalRaw θ q (moyalRaw θ p f g) h =
        ∑ a ∈ Finset.range (q + 1), (q.choose a) • moyalTripleRaw θ p a (q - a) f g h
  | 0, f, g, h => by simp [moyalTripleRaw, moyalRaw, Finset.sum_mul, Finset.smul_sum]
  | q + 1, f, g, h => by
      rw [moyalRaw_succ]
      simp_rw [pderiv_moyalRaw, moyalRaw_add_left, moyalRaw_left_expand θ p q, smul_add,
        Finset.smul_sum, Finset.sum_add_distrib, sum_2_range_comm]
      simp_rw [smul_comm (_ : R) (q.choose _ : ℕ), ← Finset.smul_sum,
        moyalTripleRaw_left_step, moyalTripleRaw_mid_step]
      exact sum_choose_pascal q (fun a b ↦ moyalTripleRaw θ p a b f g h)

private lemma moyalRaw_right_expand {D : ℕ} (θ : Fin D → Fin D → R) (q : ℕ) :
    ∀ (p : ℕ) (f g h : MvPolynomial (Fin D) R),
      moyalRaw θ p f (moyalRaw θ q g h) =
        ∑ a ∈ Finset.range (p + 1), (p.choose a) • moyalTripleRaw θ a (p - a) q f g h
  | 0, f, g, h => by simp [moyalTripleRaw, moyalRaw, Finset.mul_sum, Finset.smul_sum, mul_assoc]
  | p + 1, f, g, h => by
      rw [moyalRaw_succ]
      simp_rw [pderiv_moyalRaw, moyalRaw_add_right, moyalRaw_right_expand θ q p, smul_add,
        Finset.smul_sum, Finset.sum_add_distrib, sum_2_range_comm]
      simp_rw [smul_comm (_ : R) (p.choose _ : ℕ), ← Finset.smul_sum,
        moyalTripleRaw_outer_step, moyalTripleRaw_left_step]
      exact sum_choose_pascal p (fun a b ↦ moyalTripleRaw θ a b q f g h)

private noncomputable def moyalTripleTerm {D : ℕ} [Algebra ℚ R] (hbar : R)
    (θ : Fin D → Fin D → R) (f g h : MvPolynomial (Fin D) R) (p a b : ℕ) :
    MvPolynomial (Fin D) R :=
  (algebraMap ℚ R ((p.factorial : ℚ)⁻¹ * (a.factorial : ℚ)⁻¹ * (b.factorial : ℚ)⁻¹) *
      (hbar * algebraMap ℚ R (1 / 2)) ^ (p + a + b)) •
    moyalTripleRaw θ p a b f g h

private lemma inv_factorial_choose_eq {q a : ℕ} (ha : a ≤ q) :
    (q.factorial : ℚ)⁻¹ * (q.choose a : ℚ) = (a.factorial : ℚ)⁻¹ * ((q - a).factorial : ℚ)⁻¹ := by
  have hnat : (q.choose a : ℚ) * (a.factorial : ℚ) * ((q - a).factorial : ℚ) =
      (q.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha
  have hq : (q.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  have ha' : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  have hqa : ((q - a).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (q - a))
  field_simp; linarith

private lemma moyalStarTerm_left_expand {D : ℕ} [Algebra ℚ R] (hbar : R) (θ : Fin D → Fin D → R)
    (f g h : MvPolynomial (Fin D) R) (q p : ℕ) :
    moyalStarTerm D hbar θ q (moyalStarTerm D hbar θ p f g) h =
      ∑ a ∈ Finset.range (q + 1), moyalTripleTerm hbar θ f g h p a (q - a) := by
  have h1 : ∀ n F G, moyalStarTerm D hbar θ n F G =
      (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (hbar * algebraMap ℚ R (1 / 2)) ^ n) •
        moyalRaw θ n F G := fun n F G ↦ by rw [moyalStarTerm_apply]; rfl
  rw [h1 q (moyalStarTerm D hbar θ p f g) h, h1 p f g, moyalRaw_smul_left,
    moyalRaw_left_expand, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have haq : a ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [← Nat.cast_smul_eq_nsmul R, smul_smul, moyalTripleTerm]
  refine congrArg (· • _) ?_
  have hq : algebraMap ℚ R (q.factorial : ℚ)⁻¹ * (q.choose a : R) =
      algebraMap ℚ R ((a.factorial : ℚ)⁻¹ * ((q - a).factorial : ℚ)⁻¹) := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_factorial_choose_eq haq]
  rw [show p + a + (q - a) = q + p by omega, pow_add,
    show (algebraMap ℚ R (q.factorial : ℚ)⁻¹ * (hbar * algebraMap ℚ R (1 / 2)) ^ q) *
        (algebraMap ℚ R (p.factorial : ℚ)⁻¹ * (hbar * algebraMap ℚ R (1 / 2)) ^ p) *
        (q.choose a : R) =
      (algebraMap ℚ R (q.factorial : ℚ)⁻¹ * (q.choose a : R)) *
        algebraMap ℚ R (p.factorial : ℚ)⁻¹ *
        ((hbar * algebraMap ℚ R (1 / 2)) ^ q * (hbar * algebraMap ℚ R (1 / 2)) ^ p) by ring,
    hq]
  simp only [map_mul]; ring

private lemma moyalStarTerm_right_expand {D : ℕ} [Algebra ℚ R] (hbar : R) (θ : Fin D → Fin D → R)
    (f g h : MvPolynomial (Fin D) R) (p q : ℕ) :
    moyalStarTerm D hbar θ p f (moyalStarTerm D hbar θ q g h) =
      ∑ a ∈ Finset.range (p + 1), moyalTripleTerm hbar θ f g h a (p - a) q := by
  have h1 : ∀ n F G, moyalStarTerm D hbar θ n F G =
      (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (hbar * algebraMap ℚ R (1 / 2)) ^ n) •
        moyalRaw θ n F G := fun n F G ↦ by rw [moyalStarTerm_apply]; rfl
  rw [h1 p f (moyalStarTerm D hbar θ q g h), h1 q g h, moyalRaw_smul_right,
    moyalRaw_right_expand, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hap : a ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [← Nat.cast_smul_eq_nsmul R, smul_smul, moyalTripleTerm]
  refine congrArg (· • _) ?_
  have hp : algebraMap ℚ R (p.factorial : ℚ)⁻¹ * (p.choose a : R) =
      algebraMap ℚ R ((a.factorial : ℚ)⁻¹ * ((p - a).factorial : ℚ)⁻¹) := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_factorial_choose_eq hap]
  rw [show a + (p - a) + q = p + q by omega, pow_add,
    show (algebraMap ℚ R (p.factorial : ℚ)⁻¹ * (hbar * algebraMap ℚ R (1 / 2)) ^ p) *
        (algebraMap ℚ R (q.factorial : ℚ)⁻¹ * (hbar * algebraMap ℚ R (1 / 2)) ^ q) *
        (p.choose a : R) =
      (algebraMap ℚ R (p.factorial : ℚ)⁻¹ * (p.choose a : R)) *
        algebraMap ℚ R (q.factorial : ℚ)⁻¹ *
        ((hbar * algebraMap ℚ R (1 / 2)) ^ p * (hbar * algebraMap ℚ R (1 / 2)) ^ q) by ring,
    hp]
  simp only [map_mul]

private lemma sum_range_triangle_eq_square {M : Type*} [AddCommMonoid M]
    (N : ℕ) (T : ℕ → ℕ → M) (hT : ∀ a b, N < a + b → T a b = 0) :
    (∑ s ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (s + 1), T a (s - a)) =
      ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1), T a b := by
  trans ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
      (fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ N), T p.1 p.2
  · rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1 - p.2))
      (fun p hp ↦ by simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
        Finset.mem_product] at hp ⊢; exact ⟨⟨by omega, by omega⟩, by omega⟩)
      (fun ⟨s₁, a₁⟩ hp₁ ⟨s₂, a₂⟩ hp₂ h ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
        simp only [Prod.mk.injEq] at h; have : s₁ = s₂ := by omega
        subst this; rw [h.1])
      (fun q hq ↦ by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        exact ⟨⟨q.1 + q.2, q.1⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega,
          by ext <;> simp⟩)
      (fun _ _ ↦ rfl)
  symm; rw [← Finset.sum_product']
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hpnot ↦ ?_).symm
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_and, not_le] at hp hpnot
  exact hT p.1 p.2 (hpnot hp)

private lemma moyal_assoc_term_sum {D : ℕ} [Algebra ℚ R] (hbar : R) (θ : Fin D → Fin D → R)
    (f g h : MvPolynomial (Fin D) R) (N : ℕ)
    (hf : f.totalDegree ≤ N) (hh : h.totalDegree ≤ N) :
    (∑ q ∈ Finset.range (N + 1), ∑ p ∈ Finset.range (N + 1),
        moyalStarTerm D hbar θ q (moyalStarTerm D hbar θ p f g) h) =
      ∑ p ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
        moyalStarTerm D hbar θ p f (moyalStarTerm D hbar θ q g h) := by
  simp_rw [moyalStarTerm_left_expand, moyalStarTerm_right_expand]; rw [Finset.sum_comm]
  have hzL : ∀ p a b, N < a + b → moyalTripleTerm hbar θ f g h p a b = 0 := fun p a b hab ↦ by
    simp [moyalTripleTerm, moyalTripleRaw,
      iterPDeriv_iterPDeriv_eq_zero_of_lt _ _ h (by omega : h.totalDegree < a + b)]
  have hzR : ∀ q a b, N < a + b → moyalTripleTerm hbar θ f g h a b q = 0 := fun q a b hab ↦ by
    simp [moyalTripleTerm, moyalTripleRaw,
      iterPDeriv_iterPDeriv_eq_zero_of_lt _ _ f (by omega : f.totalDegree < a + b)]
  have hL : (∑ p ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
      ∑ a ∈ Finset.range (q + 1), moyalTripleTerm hbar θ f g h p a (q - a)) =
      ∑ p ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (N + 1),
      ∑ b ∈ Finset.range (N + 1), moyalTripleTerm hbar θ f g h p a b :=
    Finset.sum_congr rfl fun p _ ↦ sum_range_triangle_eq_square N _ (hzL p)
  have hR : (∑ p ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
      ∑ a ∈ Finset.range (p + 1), moyalTripleTerm hbar θ f g h a (p - a) q) =
      ∑ p ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (N + 1),
      ∑ b ∈ Finset.range (N + 1), moyalTripleTerm hbar θ f g h p a b := by
    conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
    exact sum_range_triangle_eq_square N
      (fun a b ↦ ∑ q ∈ Finset.range (N + 1), moyalTripleTerm hbar θ f g h a b q)
      fun a b hab ↦ Finset.sum_eq_zero fun q _ ↦ hzR q a b hab
  exact hL.trans hR.symm

/-- Associativity of the polynomial Moyal star product `moyalStarPoly`. -/
theorem moyalStarPoly_assoc {D : ℕ} [Algebra ℚ R] (hbar : R) (θ : Fin D → Fin D → R)
    (f g h : MvPolynomial (Fin D) R) :
    moyalStarPoly D hbar θ (moyalStarPoly D hbar θ f g) h =
      moyalStarPoly D hbar θ f (moyalStarPoly D hbar θ g h) := by
  let N := max (max f.totalDegree g.totalDegree)
    (max h.totalDegree (max (moyalStarPoly D hbar θ f g).totalDegree
      (moyalStarPoly D hbar θ g h).totalDegree))
  rw [← moyalStarPoly_eq_sum_range hbar θ (moyalStarPoly D hbar θ f g) h N
      (le_trans (min_le_right _ _) (by omega)),
    ← moyalStarPoly_eq_sum_range hbar θ f (moyalStarPoly D hbar θ g h) N
      (le_trans (min_le_left _ _) (by omega)),
    ← moyalStarPoly_eq_sum_range hbar θ f g N (le_trans (min_le_left _ _) (by omega)),
    ← moyalStarPoly_eq_sum_range hbar θ g h N (le_trans (min_le_left _ _) (by omega))]
  simp_rw [map_sum, LinearMap.sum_apply]
  exact moyal_assoc_term_sum hbar θ f g h N (by omega) (by omega)

end PolynomialMoyal

/-- The polynomial Moyal algebra on `MvPolynomial (Fin D) R` equipped with `moyalStarPoly`. -/
@[ext]
structure MoyalPolyAlgebra (R : Type*) [CommRing R] [Algebra ℚ R] (D : ℕ) (hbar : R)
    (θ : Fin D → Fin D → R) where
  /-- Underlying multivariate polynomial. -/
  toMvPolynomial : MvPolynomial (Fin D) R

namespace MoyalPolyAlgebra

section
variable {R : Type*} [CommRing R] [Algebra ℚ R] {D : ℕ} {hbar : R} {θ : Fin D → Fin D → R}

noncomputable instance instZero : Zero (MoyalPolyAlgebra R D hbar θ) := ⟨⟨0⟩⟩
noncomputable instance instOne : One (MoyalPolyAlgebra R D hbar θ) := ⟨⟨1⟩⟩
noncomputable instance instAdd : Add (MoyalPolyAlgebra R D hbar θ) :=
  ⟨fun f g ↦ ⟨f.toMvPolynomial + g.toMvPolynomial⟩⟩
noncomputable instance instNeg : Neg (MoyalPolyAlgebra R D hbar θ) :=
  ⟨fun f ↦ ⟨-f.toMvPolynomial⟩⟩
noncomputable instance instSub : Sub (MoyalPolyAlgebra R D hbar θ) :=
  ⟨fun f g ↦ ⟨f.toMvPolynomial - g.toMvPolynomial⟩⟩
noncomputable instance instMul : Mul (MoyalPolyAlgebra R D hbar θ) :=
  ⟨fun f g ↦ ⟨moyalStarPoly D hbar θ f.toMvPolynomial g.toMvPolynomial⟩⟩
noncomputable instance instSMul : SMul R (MoyalPolyAlgebra R D hbar θ) :=
  ⟨fun r f ↦ ⟨r • f.toMvPolynomial⟩⟩
noncomputable instance instNatCast : NatCast (MoyalPolyAlgebra R D hbar θ) :=
  ⟨fun n ↦ ⟨(n : MvPolynomial (Fin D) R)⟩⟩
noncomputable instance instIntCast : IntCast (MoyalPolyAlgebra R D hbar θ) :=
  ⟨fun z ↦ ⟨(z : MvPolynomial (Fin D) R)⟩⟩

/-- Projection of `0` in `MoyalPolyAlgebra`. -/
@[simp, grind =] theorem toMvPolynomial_zero :
    (0 : MoyalPolyAlgebra R D hbar θ).toMvPolynomial = 0 := rfl
/-- Projection of `1` in `MoyalPolyAlgebra`. -/
@[simp, grind =] theorem toMvPolynomial_one :
    (1 : MoyalPolyAlgebra R D hbar θ).toMvPolynomial = 1 := rfl
/-- Projection of `f + g` in `MoyalPolyAlgebra`. -/
@[simp, grind =] theorem toMvPolynomial_add (f g : MoyalPolyAlgebra R D hbar θ) :
    (f + g).toMvPolynomial = f.toMvPolynomial + g.toMvPolynomial := rfl
/-- Projection of `-f` in `MoyalPolyAlgebra`. -/
@[simp, grind =] theorem toMvPolynomial_neg (f : MoyalPolyAlgebra R D hbar θ) :
    (-f).toMvPolynomial = -f.toMvPolynomial := rfl
/-- Projection of `f - g` in `MoyalPolyAlgebra`. -/
@[simp, grind =] theorem toMvPolynomial_sub (f g : MoyalPolyAlgebra R D hbar θ) :
    (f - g).toMvPolynomial = f.toMvPolynomial - g.toMvPolynomial := rfl
/-- Projection of `f * g` in `MoyalPolyAlgebra`. -/
@[simp, grind =] theorem toMvPolynomial_mul (f g : MoyalPolyAlgebra R D hbar θ) :
    (f * g).toMvPolynomial = moyalStarPoly D hbar θ f.toMvPolynomial g.toMvPolynomial := rfl
/-- Projection of `r • f` in `MoyalPolyAlgebra`. -/
@[simp, grind =] theorem toMvPolynomial_smul (r : R) (f : MoyalPolyAlgebra R D hbar θ) :
    (r • f).toMvPolynomial = r • f.toMvPolynomial := rfl
/-- Projection of `(n : ℕ)` in `MoyalPolyAlgebra`. -/
@[simp, grind =] theorem toMvPolynomial_natCast (n : ℕ) :
    ((n : MoyalPolyAlgebra R D hbar θ)).toMvPolynomial = (n : MvPolynomial (Fin D) R) := rfl
/-- Projection of `(z : ℤ)` in `MoyalPolyAlgebra`. -/
@[simp, grind =] theorem toMvPolynomial_intCast (z : ℤ) :
    ((z : MoyalPolyAlgebra R D hbar θ)).toMvPolynomial = (z : MvPolynomial (Fin D) R) := rfl

noncomputable instance instRing : Ring (MoyalPolyAlgebra R D hbar θ) where
  add_assoc _ _ _ := by apply MoyalPolyAlgebra.ext; simp [add_assoc]
  zero_add _ := by apply MoyalPolyAlgebra.ext; simp
  add_zero _ := by apply MoyalPolyAlgebra.ext; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by apply MoyalPolyAlgebra.ext; simp
  add_comm _ _ := by apply MoyalPolyAlgebra.ext; simp [add_comm]
  sub_eq_add_neg _ _ := by apply MoyalPolyAlgebra.ext; simp [sub_eq_add_neg]
  left_distrib _ _ _ := by apply MoyalPolyAlgebra.ext; exact moyalStarPoly_add_right hbar θ _ _ _
  right_distrib _ _ _ := by apply MoyalPolyAlgebra.ext; exact moyalStarPoly_add_left hbar θ _ _ _
  zero_mul _ := by apply MoyalPolyAlgebra.ext; exact moyalStarPoly_zero_left hbar θ _
  mul_zero _ := by apply MoyalPolyAlgebra.ext; exact moyalStarPoly_zero_right hbar θ _
  mul_assoc _ _ _ := by apply MoyalPolyAlgebra.ext; exact moyalStarPoly_assoc hbar θ _ _ _
  one_mul _ := by apply MoyalPolyAlgebra.ext; exact moyalStarPoly_one_left hbar θ _
  mul_one _ := by apply MoyalPolyAlgebra.ext; exact moyalStarPoly_one_right hbar θ _
  npow := npowRec
  natCast_zero := by apply MoyalPolyAlgebra.ext; simp
  natCast_succ _ := by apply MoyalPolyAlgebra.ext; simp
  intCast_ofNat _ := by apply MoyalPolyAlgebra.ext; simp
  intCast_negSucc _ := by apply MoyalPolyAlgebra.ext; simp

noncomputable instance instAlgebra : Algebra R (MoyalPolyAlgebra R D hbar θ) where
  algebraMap :=
    { toFun := fun r ↦ ⟨algebraMap R (MvPolynomial (Fin D) R) r⟩
      map_one' := by apply MoyalPolyAlgebra.ext; simp
      map_mul' := fun r s ↦ by
        apply MoyalPolyAlgebra.ext
        change algebraMap R (MvPolynomial (Fin D) R) (r * s) =
          moyalStarPoly D hbar θ (algebraMap R (MvPolynomial (Fin D) R) r)
            (algebraMap R (MvPolynomial (Fin D) R) s)
        simp only [Algebra.algebraMap_eq_smul_one, moyalStarPoly_smul_left,
          moyalStarPoly_one_left, smul_smul]
      map_zero' := by apply MoyalPolyAlgebra.ext; simp
      map_add' := fun _ _ ↦ by apply MoyalPolyAlgebra.ext; simp }
  commutes' r x := by
    apply MoyalPolyAlgebra.ext
    change moyalStarPoly D hbar θ (algebraMap R (MvPolynomial (Fin D) R) r) x.toMvPolynomial =
      moyalStarPoly D hbar θ x.toMvPolynomial (algebraMap R (MvPolynomial (Fin D) R) r)
    rw [Algebra.algebraMap_eq_smul_one, moyalStarPoly_smul_left, moyalStarPoly_smul_right,
      moyalStarPoly_one_left, moyalStarPoly_one_right]
  smul_def' r x := by
    apply MoyalPolyAlgebra.ext
    change r • x.toMvPolynomial =
      moyalStarPoly D hbar θ (algebraMap R (MvPolynomial (Fin D) R) r) x.toMvPolynomial
    rw [Algebra.algebraMap_eq_smul_one, moyalStarPoly_smul_left, moyalStarPoly_one_left]

/-- Projection of `algebraMap R (MoyalPolyAlgebra R D hbar θ) r`. -/
@[simp, grind =] theorem toMvPolynomial_algebraMap (r : R) :
    (algebraMap R (MoyalPolyAlgebra R D hbar θ) r).toMvPolynomial =
      algebraMap R (MvPolynomial (Fin D) R) r := rfl

end

end MoyalPolyAlgebra

/-- Canonical $R$-algebra homomorphism from `CanonicalNCAlgebra R D hbar θ` into
`MoyalPolyAlgebra R D hbar θ` sending `coord μ` to `⟨MvPolynomial.X μ⟩`. -/
noncomputable def canonicalNCToMoyalPoly {R : Type*} [CommRing R] [Algebra ℚ R] {D : ℕ}
    (hbar : R) (θ : Fin D → Fin D → R) (hθ : ∀ μ ν, θ ν μ = -θ μ ν) :
    CanonicalNCAlgebra R D hbar θ →ₐ[R] MoyalPolyAlgebra R D hbar θ :=
  CanonicalNCAlgebra.lift (fun μ ↦ ⟨MvPolynomial.X μ⟩) fun μ ν ↦ by
    apply MoyalPolyAlgebra.ext
    change moyalStarPoly D hbar θ (MvPolynomial.X μ) (MvPolynomial.X ν) -
        moyalStarPoly D hbar θ (MvPolynomial.X ν) (MvPolynomial.X μ) =
      algebraMap R (MvPolynomial (Fin D) R) (hbar * θ μ ν)
    rw [moyalStarPoly_X_comm hbar θ hθ μ ν, Algebra.algebraMap_eq_smul_one]

/-- Evaluation of `canonicalNCToMoyalPoly` on coordinate generators. -/
@[simp, grind =]
theorem canonicalNCToMoyalPoly_coord {R : Type*} [CommRing R] [Algebra ℚ R] {D : ℕ}
    (hbar : R) (θ : Fin D → Fin D → R) (hθ : ∀ μ ν, θ ν μ = -θ μ ν) (μ : Fin D) :
    (canonicalNCToMoyalPoly hbar θ hθ (CanonicalNCAlgebra.coord μ)).toMvPolynomial =
      MvPolynomial.X μ := by
  rw [canonicalNCToMoyalPoly, CanonicalNCAlgebra.lift_coord]

section NestedCommutators

/-- Expansion of the nested commutator $[x^k, [x^i, x^j]]$ in any $K$-algebra satisfying
$[x^a, x^b] = \sum_{\sigma,\tau} Q^{ab}_{\sigma\tau} x^\sigma x^\tau$. -/
theorem nested_comm_identity {K A : Type*} [CommRing K] [Ring A] [Algebra K A] {D : ℕ}
    (x : Fin D → A) (Q : Fin D → Fin D → Fin D → Fin D → K)
    (hcomm : ∀ a b, x a * x b - x b * x a =
      ∑ σ : Fin D, ∑ τ : Fin D, Q a b σ τ • (x σ * x τ)) (k i j : Fin D) :
    x k * (x i * x j - x j * x i) - (x i * x j - x j * x i) * x k =
      ∑ n : Fin D, ∑ a : Fin D, ∑ b : Fin D,
        (∑ l : Fin D, (Q i j l b * Q k l n a + Q i j n l * Q k l a b)) •
          (x n * x a * x b) := by
  have hdiff : ∀ σ τ : Fin D, x k * (x σ * x τ) - (x σ * x τ) * x k =
      (∑ n : Fin D, ∑ a : Fin D, Q k σ n a • (x n * x a * x τ)) +
        ∑ a : Fin D, ∑ b : Fin D, Q k τ a b • (x σ * x a * x b) := fun σ τ ↦ by
    calc x k * (x σ * x τ) - (x σ * x τ) * x k
      _ = (x k * x σ - x σ * x k) * x τ + x σ * (x k * x τ - x τ * x k) := by noncomm_ring
      _ = (∑ n, ∑ a, Q k σ n a • (x n * x a)) * x τ +
            x σ * (∑ a, ∑ b, Q k τ a b • (x a * x b)) := by rw [hcomm k σ, hcomm k τ]
      _ = _ := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, mul_assoc]
  rw [hcomm i j, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have hsplit : (∑ σ : Fin D, (x k * ∑ τ : Fin D, Q i j σ τ • (x σ * x τ) -
        (∑ τ : Fin D, Q i j σ τ • (x σ * x τ)) * x k)) =
      (∑ σ : Fin D, ∑ τ : Fin D, ∑ n : Fin D, ∑ a : Fin D,
        (Q i j σ τ * Q k σ n a) • (x n * x a * x τ)) +
      (∑ σ : Fin D, ∑ τ : Fin D, ∑ a : Fin D, ∑ b : Fin D,
        (Q i j σ τ * Q k τ a b) • (x σ * x a * x b)) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, mul_smul_comm,
      smul_mul_assoc, ← smul_sub, hdiff, smul_add, Finset.smul_sum, smul_smul,
      Finset.sum_add_distrib]
  have h1 : (∑ σ : Fin D, ∑ τ : Fin D, ∑ n : Fin D, ∑ a : Fin D,
      (Q i j σ τ * Q k σ n a) • (x n * x a * x τ)) =
      ∑ n : Fin D, ∑ a : Fin D, ∑ b : Fin D, ∑ l : Fin D,
        (Q i j l b * Q k l n a) • (x n * x a * x b) := by
    let eqv : Fin D × Fin D × Fin D × Fin D ≃ Fin D × Fin D × Fin D × Fin D :=
      { toFun := fun ⟨l, b, n, a⟩ ↦ ⟨n, a, b, l⟩, invFun := fun ⟨n, a, b, l⟩ ↦ ⟨l, b, n, a⟩
        left_inv := fun ⟨_, _, _, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
    simpa only [Fintype.sum_prod_type] using Fintype.sum_equiv eqv
      (fun p ↦ (Q i j p.1 p.2.1 * Q k p.1 p.2.2.1 p.2.2.2) • (x p.2.2.1 * x p.2.2.2 * x p.2.1))
      (fun q ↦ (Q i j q.2.2.2 q.2.2.1 * Q k q.2.2.2 q.1 q.2.1) • (x q.1 * x q.2.1 * x q.2.2.1))
      (fun _ ↦ rfl)
  have h2 : (∑ σ : Fin D, ∑ τ : Fin D, ∑ a : Fin D, ∑ b : Fin D,
      (Q i j σ τ * Q k τ a b) • (x σ * x a * x b)) =
      ∑ n : Fin D, ∑ a : Fin D, ∑ b : Fin D, ∑ l : Fin D,
        (Q i j n l * Q k l a b) • (x n * x a * x b) := by
    let eqv : Fin D × Fin D × Fin D × Fin D ≃ Fin D × Fin D × Fin D × Fin D :=
      { toFun := fun ⟨n, l, a, b⟩ ↦ ⟨n, a, b, l⟩, invFun := fun ⟨n, a, b, l⟩ ↦ ⟨n, l, a, b⟩
        left_inv := fun ⟨_, _, _, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
    simpa only [Fintype.sum_prod_type] using Fintype.sum_equiv eqv
      (fun p ↦ (Q i j p.1 p.2.1 * Q k p.2.1 p.2.2.1 p.2.2.2) • (x p.1 * x p.2.2.1 * x p.2.2.2))
      (fun q ↦ (Q i j q.1 q.2.2.2 * Q k q.2.2.2 q.2.1 q.2.2.1) • (x q.1 * x q.2.1 * x q.2.2.1))
      (fun _ ↦ rfl)
  rw [hsplit, h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [← Finset.sum_add_distrib, Finset.sum_smul]
  exact Finset.sum_congr rfl fun l _ ↦ (add_smul _ _ _).symm

/-- Left diagonal nested commutator $[x^i, [x^i, x^j]]$. -/
theorem nested_comm_left_diag {K A : Type*} [CommRing K] [Ring A] [Algebra K A] {D : ℕ}
    (x : Fin D → A) (Q : Fin D → Fin D → Fin D → Fin D → K)
    (hcomm : ∀ a b, x a * x b - x b * x a =
      ∑ σ : Fin D, ∑ τ : Fin D, Q a b σ τ • (x σ * x τ)) (i j : Fin D) :
    x i * (x i * x j - x j * x i) - (x i * x j - x j * x i) * x i =
      ∑ n : Fin D, ∑ a : Fin D, ∑ b : Fin D,
        (∑ l : Fin D, (Q i j l b * Q i l n a + Q i j n l * Q i l a b)) • (x n * x a * x b) :=
  nested_comm_identity x Q hcomm i i j

/-- Right diagonal nested commutator $[x^j, [x^i, x^j]]$. -/
theorem nested_comm_right_diag {K A : Type*} [CommRing K] [Ring A] [Algebra K A] {D : ℕ}
    (x : Fin D → A) (Q : Fin D → Fin D → Fin D → Fin D → K)
    (hcomm : ∀ a b, x a * x b - x b * x a =
      ∑ σ : Fin D, ∑ τ : Fin D, Q a b σ τ • (x σ * x τ)) (i j : Fin D) :
    x j * (x i * x j - x j * x i) - (x i * x j - x j * x i) * x j =
      ∑ n : Fin D, ∑ a : Fin D, ∑ b : Fin D,
        (∑ l : Fin D, (Q i j l b * Q j l n a + Q i j n l * Q j l a b)) • (x n * x a * x b) :=
  nested_comm_identity x Q hcomm j i j

/-- Nested commutator identity specialized to `RMatrixAlgebra K D qInv Rmat` and `qTensor`. -/
theorem rMatrix_nested_comm {K : Type*} [CommRing K] {D : ℕ} (qInv : K)
    (Rmat : Fin D → Fin D → Fin D → Fin D → K) (k i j : Fin D) :
    (RMatrixAlgebra.coord k : RMatrixAlgebra K D qInv Rmat) *
          (RMatrixAlgebra.coord i * RMatrixAlgebra.coord j -
            RMatrixAlgebra.coord j * RMatrixAlgebra.coord i) -
        (RMatrixAlgebra.coord i * RMatrixAlgebra.coord j -
          RMatrixAlgebra.coord j * RMatrixAlgebra.coord i) * RMatrixAlgebra.coord k =
      ∑ n : Fin D, ∑ a : Fin D, ∑ b : Fin D,
        (∑ l : Fin D, (qTensor qInv Rmat i j l b * qTensor qInv Rmat k l n a +
            qTensor qInv Rmat i j n l * qTensor qInv Rmat k l a b)) •
          ((RMatrixAlgebra.coord n : RMatrixAlgebra K D qInv Rmat) *
            RMatrixAlgebra.coord a * RMatrixAlgebra.coord b) :=
  nested_comm_identity RMatrixAlgebra.coord (qTensor qInv Rmat) RMatrixAlgebra.coord_comm k i j

private lemma quantumPlane_hecke_left_nested {K : Type*} [CommRing K] (q : Kˣ) :
    let e := RMatrixAlgebra.quantumPlaneAlgEquiv K q
    let X := e (RMatrixAlgebra.coord 0)
    let Y := e (RMatrixAlgebra.coord 1)
    X * (X * Y - Y * X) - (X * Y - Y * X) * X =
      ((q : K) - 1) ^ 2 • TauCeti.QuantumPlane.basis (q : K) (1, 2) := by
  dsimp only
  rw [RMatrixAlgebra.quantumPlaneAlgEquiv_coord_zero,
    RMatrixAlgebra.quantumPlaneAlgEquiv_coord_one]
  set x := TauCeti.QuantumPlane.x (q : K); set y := TauCeti.QuantumPlane.y (q : K)
  have hcomm : x * y - y * x = ((q : K) - 1) • (y * x) := by
    rw [TauCeti.QuantumPlane.x_mul_y, sub_smul, one_smul]
  have hsub : ∀ b : TauCeti.QuantumPlane (q : K), (q : K) • b - b = ((q : K) - 1) • b :=
    fun b ↦ by rw [sub_smul, one_smul]
  have hbas : y * x * x = TauCeti.QuantumPlane.basis (q : K) (1, 2) := by
    rw [TauCeti.QuantumPlane.basis_apply, pow_one, sq, mul_assoc]
  rw [hcomm, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← mul_assoc x y x,
    TauCeti.QuantumPlane.x_mul_y, smul_mul_assoc, hbas, hsub, smul_smul, ← sq]

private lemma quantumPlane_hecke_right_nested {K : Type*} [CommRing K] (q : Kˣ) :
    let e := RMatrixAlgebra.quantumPlaneAlgEquiv K q
    let X := e (RMatrixAlgebra.coord 0)
    let Y := e (RMatrixAlgebra.coord 1)
    Y * (X * Y - Y * X) - (X * Y - Y * X) * Y =
      -(((q : K) - 1) ^ 2 • TauCeti.QuantumPlane.basis (q : K) (2, 1)) := by
  dsimp only
  rw [RMatrixAlgebra.quantumPlaneAlgEquiv_coord_zero,
    RMatrixAlgebra.quantumPlaneAlgEquiv_coord_one]
  set x := TauCeti.QuantumPlane.x (q : K); set y := TauCeti.QuantumPlane.y (q : K)
  have hcomm : x * y - y * x = ((q : K) - 1) • (y * x) := by
    rw [TauCeti.QuantumPlane.x_mul_y, sub_smul, one_smul]
  have hsub : ∀ b : TauCeti.QuantumPlane (q : K), b - (q : K) • b = (1 - (q : K)) • b :=
    fun b ↦ by rw [sub_smul, one_smul]
  have hbas : y * (y * x) = TauCeti.QuantumPlane.basis (q : K) (2, 1) := by
    rw [TauCeti.QuantumPlane.basis_apply, sq, pow_one, mul_assoc]
  rw [hcomm, mul_smul_comm, smul_mul_assoc, ← smul_sub, mul_assoc y x y,
    TauCeti.QuantumPlane.x_mul_y, mul_smul_comm, hbas, hsub, smul_smul, ← neg_smul]
  congr 1; ring

/-- Non-vanishing of the nested commutator $[x^0, [x^0, x^1]]$ in the 2D Hecke $R$-matrix algebra
whenever $(q - 1)^2 \ne 0$. -/
theorem hecke_nested_comm_ne {K : Type*} [CommRing K] {q : Kˣ} (hq : ((q : K) - 1) ^ 2 ≠ 0) :
    let x := (RMatrixAlgebra.coord : Fin 2 →
      RMatrixAlgebra K 2 ((q⁻¹ : Kˣ) : K) (heckeRMatrix q))
    x 0 * (x 0 * x 1 - x 1 * x 0) - (x 0 * x 1 - x 1 * x 0) * x 0 ≠ 0 := by
  intro x h0
  have hm := congrArg (RMatrixAlgebra.quantumPlaneAlgEquiv K q) h0
  simp only [map_sub, map_mul, map_zero] at hm; rw [quantumPlane_hecke_left_nested] at hm
  have hr := congrArg (fun a ↦ (TauCeti.QuantumPlane.basis (q : K)).repr a (1, 2)) hm
  simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, mul_one, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hr
  exact hq hr

/-- Non-vanishing of $[x^0, [x^0, x^1]]$ in the 2D Hecke $R$-matrix algebra over any integral
domain with $q \ne 1$. -/
theorem hecke_nested_comm_ne_of_isDomain {K : Type*} [CommRing K] [IsDomain K] {q : Kˣ}
    (hq : (q : K) ≠ 1) :
    let x := (RMatrixAlgebra.coord : Fin 2 →
      RMatrixAlgebra K 2 ((q⁻¹ : Kˣ) : K) (heckeRMatrix q))
    x 0 * (x 0 * x 1 - x 1 * x 0) - (x 0 * x 1 - x 1 * x 0) * x 0 ≠ 0 :=
  hecke_nested_comm_ne (pow_ne_zero 2 (sub_ne_zero.mpr hq))

/-- Distinctness of $[x^0, [x^0, x^1]]$ and $[x^1, [x^0, x^1]]$ on the 2D Hecke $R$-matrix
quantum plane whenever $(q - 1)^2 \ne 0$. -/
theorem hecke_nested_comm_left_ne_right {K : Type*} [CommRing K] {q : Kˣ}
    (hq : ((q : K) - 1) ^ 2 ≠ 0) :
    let x := (RMatrixAlgebra.coord : Fin 2 →
      RMatrixAlgebra K 2 ((q⁻¹ : Kˣ) : K) (heckeRMatrix q))
    x 0 * (x 0 * x 1 - x 1 * x 0) - (x 0 * x 1 - x 1 * x 0) * x 0 ≠
      x 1 * (x 0 * x 1 - x 1 * x 0) - (x 0 * x 1 - x 1 * x 0) * x 1 := by
  intro x heq
  have hm := congrArg (RMatrixAlgebra.quantumPlaneAlgEquiv K q) heq
  simp only [map_sub, map_mul] at hm
  rw [quantumPlane_hecke_left_nested, quantumPlane_hecke_right_nested] at hm
  have hr := congrArg (fun a ↦ (TauCeti.QuantumPlane.basis (q : K)).repr a (1, 2)) hm
  have hne : ((1, 2) : ℕ × ℕ) ≠ (2, 1) := by decide
  simp only [map_neg, map_smul, Finsupp.coe_neg, Finsupp.coe_smul, Pi.neg_apply, Pi.smul_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hr
  rw [Finsupp.single_eq_of_ne hne, mul_zero, neg_zero] at hr
  exact hq hr

end NestedCommutators

section PolynomialQStar

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Vanishing of `qBivector` when `Q = 0`. -/
@[simp] theorem qBivector_zero {D : ℕ} (a b : Fin D) :
    qBivector D (0 : Fin D → Fin D → Fin D → Fin D → R) a b = 0 := by simp [qBivector_def]

/-- `qStarTerm D Q p f g` vanishes when `p` exceeds `f.totalDegree` or `g.totalDegree`. -/
theorem qStarTerm_eq_zero_of_totalDegree_lt {D : ℕ} (Q : Fin D → Fin D → Fin D → Fin D → R)
    (p : ℕ) (f g : MvPolynomial (Fin D) R) (h : f.totalDegree < p ∨ g.totalDegree < p) :
    qStarTerm D Q p f g = 0 := by
  rw [qStarTerm_apply]
  suffices hsum : (∑ idx : Fin p → Fin D, ∑ jdx : Fin p → Fin D,
      (∏ r : Fin p, qBivector D Q (idx r) (jdx r)) * iterPDeriv p idx f * iterPDeriv p jdx g) =
      0 by rw [hsum, smul_zero]
  refine Finset.sum_eq_zero fun idx _ ↦ Finset.sum_eq_zero fun jdx _ ↦ ?_
  rcases h with hf | hg
  · rw [iterPDeriv_eq_zero_of_totalDegree_lt p idx f hf, mul_zero, zero_mul]
  · rw [iterPDeriv_eq_zero_of_totalDegree_lt p jdx g hg, mul_zero]

/-- Truncation invariance for `qStarPoly` when `min f.totalDegree g.totalDegree ≤ N`. -/
theorem qStarPoly_eq_sum_range {D : ℕ} (Q : Fin D → Fin D → Fin D → Fin D → R)
    (f g : MvPolynomial (Fin D) R) (N : ℕ) (hN : min f.totalDegree g.totalDegree ≤ N) :
    ∑ p ∈ Finset.range (N + 1), qStarTerm D Q p f g = qStarPoly D Q f g := by
  rw [qStarPoly_def]
  exact starPoly_eq_sum_range (qStarTerm D Q) (qStarTerm_eq_zero_of_totalDegree_lt Q) f g N hN

/-- Left additivity of `qStarPoly`. -/
theorem qStarPoly_add_left {D : ℕ} (Q : Fin D → Fin D → Fin D → Fin D → R)
    (f₁ f₂ g : MvPolynomial (Fin D) R) :
    qStarPoly D Q (f₁ + f₂) g = qStarPoly D Q f₁ g + qStarPoly D Q f₂ g := by
  simp only [qStarPoly_def]
  exact starPoly_add_left (qStarTerm D Q) (qStarTerm_eq_zero_of_totalDegree_lt Q) f₁ f₂ g

/-- Right additivity of `qStarPoly`. -/
theorem qStarPoly_add_right {D : ℕ} (Q : Fin D → Fin D → Fin D → Fin D → R)
    (f g₁ g₂ : MvPolynomial (Fin D) R) :
    qStarPoly D Q f (g₁ + g₂) = qStarPoly D Q f g₁ + qStarPoly D Q f g₂ := by
  simp only [qStarPoly_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ map_add _ _ _

/-- Left $R$-scalar homogeneity of `qStarPoly`. -/
theorem qStarPoly_smul_left {D : ℕ} (Q : Fin D → Fin D → Fin D → Fin D → R)
    (r : R) (f g : MvPolynomial (Fin D) R) :
    qStarPoly D Q (r • f) g = r • qStarPoly D Q f g := by
  simp only [qStarPoly_def]
  exact starPoly_smul_left (qStarTerm D Q) (qStarTerm_eq_zero_of_totalDegree_lt Q) r f g

/-- Right $R$-scalar homogeneity of `qStarPoly`. -/
theorem qStarPoly_smul_right {D : ℕ} (Q : Fin D → Fin D → Fin D → Fin D → R)
    (r : R) (f g : MvPolynomial (Fin D) R) :
    qStarPoly D Q f (r • g) = r • qStarPoly D Q f g := by
  simp only [qStarPoly_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ map_smul _ _ _

/-- Left zero law for `qStarPoly`. -/
@[simp] theorem qStarPoly_zero_left {D : ℕ} (Q : Fin D → Fin D → Fin D → Fin D → R)
    (g : MvPolynomial (Fin D) R) : qStarPoly D Q 0 g = 0 := by rw [qStarPoly_def]; simp

/-- Right zero law for `qStarPoly`. -/
@[simp] theorem qStarPoly_zero_right {D : ℕ} (Q : Fin D → Fin D → Fin D → Fin D → R)
    (f : MvPolynomial (Fin D) R) : qStarPoly D Q f 0 = 0 := by rw [qStarPoly_def]; simp

/-- Left unit law `1 ⋆_q f = f` for `qStarPoly`. -/
@[simp] theorem qStarPoly_one_left {D : ℕ} (Q : Fin D → Fin D → Fin D → Fin D → R)
    (f : MvPolynomial (Fin D) R) : qStarPoly D Q 1 f = f := by
  rw [← qStarPoly_eq_sum_range Q 1 f 0 (by simp)]; simp [qStarTerm_apply]

/-- Right unit law `f ⋆_q 1 = f` for `qStarPoly`. -/
@[simp] theorem qStarPoly_one_right {D : ℕ} (Q : Fin D → Fin D → Fin D → Fin D → R)
    (f : MvPolynomial (Fin D) R) : qStarPoly D Q f 1 = f := by
  rw [← qStarPoly_eq_sum_range Q f 1 0 (by simp)]; simp [qStarTerm_apply]

/-- Commutative limit `Q = 0` of `qStarPoly`, recovering ordinary multiplication. -/
@[simp] theorem qStarPoly_zero_tensor {D : ℕ} (f g : MvPolynomial (Fin D) R) :
    qStarPoly D (0 : Fin D → Fin D → Fin D → Fin D → R) f g = f * g := by
  rw [qStarPoly_def, Finset.sum_range_succ',
    Finset.sum_eq_zero (fun _ _ ↦ by simp [qStarTerm_apply]), zero_add]
  simp [qStarTerm_apply]

/-- Classical limit $q = 1$ with `flipRMatrix` of `qStarPoly`. -/
@[simp] theorem qStarPoly_flipRMatrix_one {D : ℕ} (f g : MvPolynomial (Fin D) R) :
    qStarPoly D (qTensor (1 : R) flipRMatrix) f g = f * g := by
  rw [qTensor_one_flipRMatrix, qStarPoly_zero_tensor]

private lemma qStarTerm_one_apply {D : ℕ} (Q : Fin D → Fin D → Fin D → Fin D → R)
    (f g : MvPolynomial (Fin D) R) :
    qStarTerm D Q 1 f g = ∑ a : Fin D, ∑ b : Fin D,
      qBivector D Q a b * MvPolynomial.pderiv a f * MvPolynomial.pderiv b g := by
  rw [qStarTerm_apply]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_smul, Fin.prod_univ_one]
  have h1 : ∀ (idx : Fin 1 → Fin D) (p : MvPolynomial (Fin D) R),
      iterPDeriv 1 idx p = MvPolynomial.pderiv (idx 0) p := fun idx p ↦ by
    rw [iterPDeriv_succ_apply, iterPDeriv_zero_apply]
  simp_rw [h1]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin D)) _ _ fun _ ↦
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin D)) _ _ fun _ ↦ rfl

/-- Polynomial $q$-star product of two linear coordinates `X μ` and `X ν`. -/
theorem qStarPoly_X_mul_X {D : ℕ} (Q : Fin D → Fin D → Fin D → Fin D → R) (μ ν : Fin D) :
    qStarPoly D Q (MvPolynomial.X μ) (MvPolynomial.X ν : MvPolynomial (Fin D) R) =
      MvPolynomial.X μ * MvPolynomial.X ν + qBivector D Q μ ν := by
  rw [← qStarPoly_eq_sum_range Q _ _ 1 (le_trans (min_le_left _ _) (totalDegree_X_le_one μ)),
    Finset.sum_range_succ, Finset.sum_range_one, qStarTerm_one_apply]
  simp [qStarTerm_apply, MvPolynomial.pderiv_X, Pi.single_apply, mul_ite]

/-- Polynomial $q$-star commutator of two linear coordinates `X μ` and `X ν`. -/
theorem qStarPoly_X_comm {D : ℕ} (Q : Fin D → Fin D → Fin D → Fin D → R) (μ ν : Fin D) :
    qStarPoly D Q (MvPolynomial.X μ) (MvPolynomial.X ν : MvPolynomial (Fin D) R) -
        qStarPoly D Q (MvPolynomial.X ν) (MvPolynomial.X μ) =
      qBivector D Q μ ν - qBivector D Q ν μ := by
  rw [qStarPoly_X_mul_X, qStarPoly_X_mul_X, mul_comm (MvPolynomial.X ν) (MvPolynomial.X μ),
    add_sub_add_left_eq_sub]

/-- When `Q` is antisymmetric in its upper indices, the $q$-star commutator of `X μ` and `X ν`
recovers $\sum_{m, l} Q^{\mu\nu}_{ml} X^m X^l$. -/
theorem qStarPoly_X_comm_of_antisymm {D : ℕ} (Q : Fin D → Fin D → Fin D → Fin D → R)
    (hQ : ∀ μ ν m l, Q ν μ m l = -Q μ ν m l) (μ ν : Fin D) :
    qStarPoly D Q (MvPolynomial.X μ) (MvPolynomial.X ν : MvPolynomial (Fin D) R) -
        qStarPoly D Q (MvPolynomial.X ν) (MvPolynomial.X μ) =
      ∑ m : Fin D, ∑ l : Fin D, Q μ ν m l • (MvPolynomial.X m * MvPolynomial.X l) := by
  rw [qStarPoly_X_comm, qBivector_def, qBivector_def]
  simp_rw [hQ μ ν, neg_smul, Finset.sum_neg_distrib, smul_neg, sub_neg_eq_add, ← two_smul ℕ,
    ← Nat.cast_smul_eq_nsmul R 2, smul_smul]
  have h12 : ((2 : ℕ) : R) * algebraMap ℚ R (1 / 2) = 1 := by
    rw [← map_natCast (algebraMap ℚ R) 2, ← map_mul]; norm_num
  rw [h12, one_smul]

private lemma sum_qTensor_hecke_01 {K : Type*} [CommRing K] (q : Kˣ) :
    (∑ m : Fin 2, ∑ l : Fin 2, qTensor ((q⁻¹ : Kˣ) : K) (heckeRMatrix q) 0 1 m l •
        ((MvPolynomial.X m : MvPolynomial (Fin 2) K) * MvPolynomial.X l)) =
      (((q⁻¹ : Kˣ) : K) - ((q⁻¹ : Kˣ) : K) ^ 2) • (MvPolynomial.X 0 * MvPolynomial.X 1) := by
  simp only [qTensor_def, Fin.sum_univ_two, Fin.isValue, heckeRMatrix_01_00, heckeRMatrix_01_01,
    heckeRMatrix_01_10, heckeRMatrix_01_11, flipRMatrix_apply, mul_zero, one_ne_zero, zero_ne_one,
    ↓reduceIte, mul_one, one_mul, zero_smul, zero_add, add_zero, sub_zero,
    mul_comm (MvPolynomial.X (1 : Fin 2)) (MvPolynomial.X 0), ← add_smul]
  congr 1; have hinv : ((q⁻¹ : Kˣ) : K) * (q : K) = 1 := Units.inv_mul q
  calc ((q⁻¹ : Kˣ) : K) * ((q : K) - ((q⁻¹ : Kˣ) : K)) + (((q⁻¹ : Kˣ) : K) - 1)
    _ = ((q⁻¹ : Kˣ) : K) * (q : K) - ((q⁻¹ : Kˣ) : K) ^ 2 + (((q⁻¹ : Kˣ) : K) - 1) := by ring
    _ = _ := by rw [hinv]; ring

private lemma qBivector_hecke_00 {K : Type*} [CommRing K] [Algebra ℚ K] (q : Kˣ) :
    qBivector 2 (qTensor ((q⁻¹ : Kˣ) : K) (heckeRMatrix q)) (0 : Fin 2) 0 =
      (0 : MvPolynomial (Fin 2) K) := by
  simp [qBivector_def, qTensor_def, Fin.sum_univ_two]

private lemma qBivector_hecke_01 {K : Type*} [CommRing K] [Algebra ℚ K] (q : Kˣ) :
    qBivector 2 (qTensor ((q⁻¹ : Kˣ) : K) (heckeRMatrix q)) (0 : Fin 2) 1 =
      (algebraMap ℚ K (1 / 2) * (((q⁻¹ : Kˣ) : K) - ((q⁻¹ : Kˣ) : K) ^ 2)) •
        (MvPolynomial.X 0 * MvPolynomial.X 1) := by
  rw [qBivector_def, sum_qTensor_hecke_01, smul_smul]

private lemma qBivector_hecke_10 {K : Type*} [CommRing K] [Algebra ℚ K] (q : Kˣ) :
    qBivector 2 (qTensor ((q⁻¹ : Kˣ) : K) (heckeRMatrix q)) (1 : Fin 2) 0 =
      (algebraMap ℚ K (1 / 2) * (((q⁻¹ : Kˣ) : K) - 1)) •
        (MvPolynomial.X 0 * MvPolynomial.X 1) := by
  simp only [qBivector_def, qTensor_def, Fin.sum_univ_two, Fin.isValue, heckeRMatrix_10_00,
    heckeRMatrix_10_01, heckeRMatrix_10_10, heckeRMatrix_10_11, flipRMatrix_apply, mul_zero,
    one_ne_zero, zero_ne_one, ↓reduceIte, mul_one, one_mul, zero_smul, zero_add, add_zero,
    sub_zero, smul_smul]

/-- Polynomial $q$-star commutator of `X 0` and `X 1` for the 2D Hecke $R$-matrix tensor. -/
theorem qStarPoly_hecke_X0_X1_comm {K : Type*} [CommRing K] [Algebra ℚ K] (q : Kˣ) :
    let Q := qTensor ((q⁻¹ : Kˣ) : K) (heckeRMatrix q)
    qStarPoly 2 Q (MvPolynomial.X 0) (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) -
        qStarPoly 2 Q (MvPolynomial.X 1) (MvPolynomial.X 0) =
      (algebraMap ℚ K (1 / 2) * (1 - ((q⁻¹ : Kˣ) : K) ^ 2)) •
        (MvPolynomial.X 0 * MvPolynomial.X 1) := by
  dsimp only; rw [qStarPoly_X_comm, qBivector_hecke_01, qBivector_hecke_10, ← sub_smul]
  congr 1; ring

/-- Exact discrepancy between the polynomial $q$-star commutator $[X^0, X^1]_{\star_q}$ and the
defining $Q$-tensor commutator on the 2D Hecke quantum plane. -/
theorem qStarPoly_hecke_comm_diff {K : Type*} [CommRing K] [Algebra ℚ K] (q : Kˣ) :
    let Q := qTensor ((q⁻¹ : Kˣ) : K) (heckeRMatrix q)
    (qStarPoly 2 Q (MvPolynomial.X 0) (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) -
        qStarPoly 2 Q (MvPolynomial.X 1) (MvPolynomial.X 0)) -
      (∑ m : Fin 2, ∑ l : Fin 2, Q 0 1 m l • (MvPolynomial.X m * MvPolynomial.X l)) =
      (algebraMap ℚ K (1 / 2) * (1 - ((q⁻¹ : Kˣ) : K)) ^ 2) •
        (MvPolynomial.X 0 * MvPolynomial.X 1) := by
  dsimp only; rw [qStarPoly_hecke_X0_X1_comm, sum_qTensor_hecke_01, ← sub_smul]; congr 1
  have h12 : (1 : K) = algebraMap ℚ K (1 / 2) + algebraMap ℚ K (1 / 2) := by
    rw [← map_add]; norm_num
  calc algebraMap ℚ K (1 / 2) * (1 - ((q⁻¹ : Kˣ) : K) ^ 2) -
        (((q⁻¹ : Kˣ) : K) - ((q⁻¹ : Kˣ) : K) ^ 2)
    _ = algebraMap ℚ K (1 / 2) * (1 - ((q⁻¹ : Kˣ) : K) ^ 2) - (algebraMap ℚ K (1 / 2) +
          algebraMap ℚ K (1 / 2)) * (((q⁻¹ : Kˣ) : K) - ((q⁻¹ : Kˣ) : K) ^ 2) := by
        rw [← h12, one_mul]
    _ = algebraMap ℚ K (1 / 2) * (1 - ((q⁻¹ : Kˣ) : K)) ^ 2 := by ring

/-- Non-associativity counterexample for the truncated polynomial $q$-star product on the 2D Hecke
$R$-matrix quantum plane at $q = 2$ over $\mathbb{Q}$. -/
theorem qStarPoly_hecke_nonassoc :
    let q2 : ℚˣ := Units.mk0 2 two_ne_zero
    let Q := qTensor ((q2⁻¹ : ℚˣ) : ℚ) (heckeRMatrix q2)
    ∃ f g h : MvPolynomial (Fin 2) ℚ,
      qStarPoly 2 Q (qStarPoly 2 Q f g) h ≠ qStarPoly 2 Q f (qStarPoly 2 Q g h) := by
  intro q2 Q
  refine ⟨MvPolynomial.X 0, MvPolynomial.X 0, MvPolynomial.X 1, ?_⟩
  have hQ00 : qBivector 2 Q 0 0 = 0 := qBivector_hecke_00 q2
  have hQ01 : qBivector 2 Q 0 1 = (1 / 8 : ℚ) • (MvPolynomial.X 0 * MvPolynomial.X 1) := by
    rw [qBivector_hecke_01, show ((q2⁻¹ : ℚˣ) : ℚ) = 1 / 2 by simp [q2]]; norm_num
  have hadd : ∀ c : ℚ, ∀ p : MvPolynomial (Fin 2) ℚ, p + c • p = (1 + c) • p :=
    fun c p ↦ (by rw [add_smul, one_smul] : (1 + c) • p = p + c • p).symm
  have h00 : qStarPoly 2 Q (MvPolynomial.X 0) (MvPolynomial.X 0) = MvPolynomial.X 0 ^ 2 := by
    rw [qStarPoly_X_mul_X, hQ00, add_zero, sq]
  have h01 : qStarPoly 2 Q (MvPolynomial.X 0) (MvPolynomial.X 1) =
      (9 / 8 : ℚ) • (MvPolynomial.X 0 * MvPolynomial.X 1) := by
    rw [qStarPoly_X_mul_X, hQ01, hadd]; norm_num
  have hLHS : qStarPoly 2 Q (MvPolynomial.X 0 ^ 2) (MvPolynomial.X 1) =
      (5 / 4 : ℚ) • (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1) := by
    rw [← qStarPoly_eq_sum_range Q _ _ 1 (le_trans (min_le_right _ _) (totalDegree_X_le_one 1)),
      Finset.sum_range_succ, Finset.sum_range_one]
    have ht0 : qStarTerm 2 Q 0 (MvPolynomial.X 0 ^ 2) (MvPolynomial.X 1) =
        MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 := by simp [qStarTerm_apply]
    have ht1 : qStarTerm 2 Q 1 (MvPolynomial.X 0 ^ 2) (MvPolynomial.X 1) =
        (1 / 4 : ℚ) • (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1) := by
      rw [qStarTerm_one_apply]
      have hp00 : MvPolynomial.pderiv (0 : Fin 2)
          (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) = (2 : ℚ) • MvPolynomial.X 0 := by
        simp [sq, two_smul]
      have hp10 : MvPolynomial.pderiv (1 : Fin 2)
          (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) = 0 := by simp [sq]
      simp only [Fin.sum_univ_two, Fin.isValue, hp00, hp10, MvPolynomial.pderiv_X,
        Pi.single_apply, one_ne_zero, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one, hQ01,
        smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [mul_comm (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1) (MvPolynomial.X 0),
        ← mul_assoc, ← sq]; norm_num
    rw [ht0, ht1, hadd]; norm_num
  have hRHS : qStarPoly 2 Q (MvPolynomial.X 0) (MvPolynomial.X 0 * MvPolynomial.X 1) =
      (9 / 8 : ℚ) • (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1) := by
    rw [← qStarPoly_eq_sum_range Q _ _ 1 (le_trans (min_le_left _ _) (totalDegree_X_le_one 0)),
      Finset.sum_range_succ, Finset.sum_range_one]
    have ht0 : qStarTerm 2 Q 0 (MvPolynomial.X 0) (MvPolynomial.X 0 * MvPolynomial.X 1) =
        MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 := by simp [qStarTerm_apply, sq, mul_assoc]
    have ht1 : qStarTerm 2 Q 1 (MvPolynomial.X 0) (MvPolynomial.X 0 * MvPolynomial.X 1) =
        (1 / 8 : ℚ) • (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1) := by
      rw [qStarTerm_one_apply]
      have hp01 : MvPolynomial.pderiv (0 : Fin 2)
          (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.X 1 := by
        simp [MvPolynomial.pderiv_X]
      have hp11 : MvPolynomial.pderiv (1 : Fin 2)
          (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.X 0 := by
        simp [MvPolynomial.pderiv_X]
      simp only [Fin.sum_univ_two, Fin.isValue, hp01, hp11, MvPolynomial.pderiv_X,
        Pi.single_apply, zero_ne_one, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one,
        hQ00, hQ01, smul_mul_assoc]
      rw [mul_comm (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1) (MvPolynomial.X 0),
        ← mul_assoc, ← sq]
    rw [ht0, ht1, hadd]; norm_num
  rw [h00, h01, qStarPoly_smul_right, hLHS, hRHS, smul_smul]
  intro heq
  have hev := congrArg (MvPolynomial.aeval (fun _ : Fin 2 ↦ (1 : ℚ))) heq
  simp only [map_smul, map_mul, map_pow, MvPolynomial.aeval_X, one_pow, mul_one,
    smul_eq_mul] at hev
  norm_num at hev

end PolynomialQStar

end Papers.arxiv_2301_03108
end
