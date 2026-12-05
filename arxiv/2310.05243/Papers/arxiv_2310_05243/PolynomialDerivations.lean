module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: D. Efimov, M. Sydorov, K. Sysak,
"On maximality of some solvable and locally nilpotent subalgebras of the Lie algebra W_n(K)",
arXiv:2310.05243 (v1), https://arxiv.org/abs/2310.05243v1. Original paper copyright (c) 2023
D. Efimov, M. Sydorov, K. Sysak, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.Triangular
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.RingTheory.Derivation.Lie
public import TauCeti.RingTheory.Derivation.Coordinates

/-!
# Polynomial Derivations, Multi-Index Partial Derivatives, and Variable Indices

Foundational calculus of polynomial derivations in the Witt Lie algebra
$W_n(R) = \mathrm{Der}_R(R[x_1, \dots, x_n])$, commutator identities for scaled derivations,
multi-index partial-derivative reduction on multivariate polynomials, and highest-variable
indices of derivations and polynomials, following Sections 1–3 of Efimov, Sydorov, and Sysak
(`arXiv:2310.05243v1`).

## Main declarations

- **Coordinate decomposition and commuting partial derivatives**:
  `Papers.arxiv_2310_05243.derivation_eq_sum_pderiv`,
  `Papers.arxiv_2310_05243.mkDerivationEquiv`,
  `Papers.arxiv_2310_05243.commute_coe_pderiv`,
  `Papers.arxiv_2310_05243.lie_pderiv_apply_X`,
  `Papers.arxiv_2310_05243.ad_pderiv_pow_apply_X`,
  `Papers.arxiv_2310_05243.exists_mem_forall_apply_X_eq_multiIndexDeriv`.
- **Commutators of polynomial-scaled derivations**:
  `Papers.arxiv_2310_05243.lie_smul_smul`,
  `Papers.arxiv_2310_05243.lie_smul_smul_of_lie_eq_zero`.
- **Multi-index partial derivatives and reduction to constants or affine forms**:
  `Papers.arxiv_2310_05243.multiIndexDeriv_pderiv_mem_supported`,
  `Papers.arxiv_2310_05243.multiIndexDeriv_pderiv_mul_of_supported`,
  `Papers.arxiv_2310_05243.multiIndexDeriv_pderiv_eq_ite_of_supported`,
  `Papers.arxiv_2310_05243.exists_multiIndexDeriv_pderiv_eq_C_of_ne_zero`,
  `Papers.arxiv_2310_05243.exists_multiIndexDeriv_pderiv_eq_C_of_one_le_totalDegree`,
  `Papers.arxiv_2310_05243.exists_multiIndexDeriv_pderiv_eq_C_mul_X_add_of_one_le_degreeOf`.
- **Highest-variable indices of derivations and polynomials**:
  `Papers.arxiv_2310_05243.HasDerivIndex`,
  `Papers.arxiv_2310_05243.exists_hasDerivIndex_of_ne_zero`,
  `Papers.arxiv_2310_05243.HasPolyIndex`,
  `Papers.arxiv_2310_05243.mem_supported_iff_forall_degreeOf_eq_zero`,
  `Papers.arxiv_2310_05243.pderiv_eq_zero_iff_degreeOf_eq_zero`,
  `Papers.arxiv_2310_05243.hasPolyIndex_iff_degreeOf_and_supported`,
  `Papers.arxiv_2310_05243.exists_hasPolyIndex_of_one_le_totalDegree`.

## Source correspondence

- Section 1 (`arXiv:2310.05243v1`, Introduction, line 85): coordinate expansion
  `Papers.arxiv_2310_05243.derivation_eq_sum_pderiv` and coordinate equivalence
  `Papers.arxiv_2310_05243.mkDerivationEquiv`.
- Section 1 & Section 3 (`arXiv:2310.05243v1`, lines 95 and 190): highest-variable indices
  `Papers.arxiv_2310_05243.HasDerivIndex` and `Papers.arxiv_2310_05243.HasPolyIndex`.
- `\label{commuting}` (Section 2, Lemma 1): `Papers.arxiv_2310_05243.lie_smul_smul`,
  `Papers.arxiv_2310_05243.lie_smul_smul_of_lie_eq_zero`.
- `\label{diff}` (Section 2, Lemma 2):
  `Papers.arxiv_2310_05243.exists_multiIndexDeriv_pderiv_eq_C_of_one_le_totalDegree`,
  `Papers.arxiv_2310_05243.exists_multiIndexDeriv_pderiv_eq_C_mul_X_add_of_one_le_degreeOf`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_05243

open MvPolynomial
open scoped Nat

private theorem exists_eq_add_single_of_sum_eq_succ {n m : ℕ} {α : Fin n → ℕ}
    (h : ∑ i : Fin n, α i = m + 1) :
    ∃ (j : Fin n) (α' : Fin n → ℕ), α j ≠ 0 ∧ α' = α - Pi.single j 1 ∧
      α = α' + Pi.single j 1 ∧ ∑ k : Fin n, α' k = m := by
  obtain ⟨j, hj⟩ : ∃ j : Fin n, α j ≠ 0 := by
    by_contra! hc
    simp [hc] at h
  let α' : Fin n → ℕ := α - Pi.single j 1
  have hα : α = α' + Pi.single j 1 := by
    funext k
    by_cases hk : k = j
    · subst hk
      simp only [α', Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
      omega
    · simp [α', hk]
  have hsum : ∑ k : Fin n, α' k = m := by
    simp only [hα, Pi.add_apply, Finset.sum_add_distrib, Fintype.sum_pi_single'] at h
    omega
  exact ⟨j, α', hj, rfl, hα, hsum⟩

/-! ### 1. Coordinate decomposition and commuting partial derivatives -/

/-- Every `R`-derivation `D` on `R[X_σ]` over a finite index type `σ` expands in the
partial-derivative basis as `D = ∑ i, D (X i) • pderiv i`. -/
theorem derivation_eq_sum_pderiv {σ R : Type*} [Fintype σ] [CommSemiring R]
    (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) :
    D = ∑ i : σ, D (X i) • pderiv i := by
  classical
  refine derivation_ext fun j ↦ ?_
  have hsum :=
    LinearMap.congr_fun
      (Derivation.coe_sum_linearMap Finset.univ fun i : σ ↦
        (D (X i) • pderiv i : Derivation R (MvPolynomial σ R) (MvPolynomial σ R))) (X j)
  simp only [Derivation.coeFn_coe, LinearMap.sum_apply] at hsum
  rw [hsum]
  simp [pderiv_X, Pi.single_apply]

/-- Over a finite index type `σ`, specifying the values `f i = D (X i)` gives an `R`-linear
equivalence `(σ → MvPolynomial σ R) ≃ₗ[R] Derivation R (MvPolynomial σ R) (MvPolynomial σ R)`
sending `f` to `∑ i, f i • pderiv i`. -/
@[expose] noncomputable def mkDerivationEquiv (σ R : Type*) [Fintype σ] [CommSemiring R] :
    (σ → MvPolynomial σ R) ≃ₗ[R] Derivation R (MvPolynomial σ R) (MvPolynomial σ R) where
  toFun f := ∑ i : σ, f i • pderiv i
  map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r f := by simp [Finset.smul_sum]
  invFun D i := D (X i)
  left_inv f := by
    classical
    funext j
    have hsum :=
      LinearMap.congr_fun
        (Derivation.coe_sum_linearMap Finset.univ fun i : σ ↦
          (f i • pderiv i : Derivation R (MvPolynomial σ R) (MvPolynomial σ R))) (X j)
    simp only [Derivation.coeFn_coe, LinearMap.sum_apply] at hsum
    dsimp only
    rw [hsum]
    simp [pderiv_X, Pi.single_apply]
  right_inv D := (derivation_eq_sum_pderiv D).symm

@[simp, grind =]
theorem mkDerivationEquiv_apply {σ R : Type*} [Fintype σ] [CommSemiring R]
    (f : σ → MvPolynomial σ R) :
    mkDerivationEquiv σ R f = ∑ i : σ, f i • pderiv i :=
  rfl

@[simp, grind =]
theorem mkDerivationEquiv_symm_apply {σ R : Type*} [Fintype σ] [CommSemiring R]
    (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) (i : σ) :
    (mkDerivationEquiv σ R).symm D i = D (X i) :=
  rfl

/-- Formal partial derivatives on `R[X_σ]` pairwise commute as `R`-linear endomorphisms. -/
theorem commute_coe_pderiv (R : Type*) [CommSemiring R] {σ : Type*} (i j : σ) :
    Commute (pderiv (R := R) i : Module.End R (MvPolynomial σ R))
      (pderiv (R := R) j : Module.End R (MvPolynomial σ R)) :=
  LinearMap.ext fun p ↦ pderiv_comm i j p

/-- Evaluating the commutator `⁅pderiv i, D⁆` on a coordinate variable `X j` applies `pderiv i`
to the `j`-th coefficient `D (X j)`. -/
theorem lie_pderiv_apply_X {σ R : Type*} [CommRing R] (i j : σ)
    (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) :
    ⁅(pderiv i : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)), D⁆
      (X j) = pderiv i (D (X j)) := by
  classical
  rw [Derivation.commutator_apply, pderiv_X, Pi.single_apply]
  split_ifs <;> simp

/-- Iterated adjoint action `(ad (pderiv i)) ^ k` on a polynomial derivation `D` acts componentwise
on every coordinate `D (X j)` by `(pderiv i) ^ k`. -/
theorem ad_pderiv_pow_apply_X {σ R : Type*} [CommRing R] (i j : σ) (k : ℕ)
    (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) :
    ((LieAlgebra.ad R _
      (pderiv i : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) ^ k) D)
      (X j) =
      ((pderiv (R := R) i : Module.End R (MvPolynomial σ R)) ^ k)
        (D (X j)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, LieAlgebra.ad_apply,
      lie_pderiv_apply_X, ih, Derivation.coeFn_coe]

/-- Any Lie subalgebra `S` of polynomial derivations on `R[X_0, ..., X_{n-1}]` containing all
partial derivatives `pderiv i` is closed under applying any multi-index differential operator
`∂^α` simultaneously to the coordinate coefficients `D (X j)` of `D ∈ S`. -/
theorem exists_mem_forall_apply_X_eq_multiIndexDeriv {n : ℕ} {R : Type*} [CommRing R]
    {S : LieSubalgebra R (Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R))}
    (hp : ∀ i : Fin n, (pderiv i : Derivation R _ _) ∈ S)
    {D : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)} (hD : D ∈ S)
    (α : Fin n → ℕ) :
    ∃ D' ∈ S, ∀ j : Fin n, D' (X j) =
      TauCeti.multiIndexDeriv pderiv (commute_coe_pderiv R) α (D (X j)) := by
  induction h : ∑ i : Fin n, α i generalizing α D with
  | zero =>
    obtain rfl : α = 0 := funext fun i ↦ (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)
    exact ⟨D, hD, fun j ↦ by simp⟩
  | succ m ih =>
    obtain ⟨i, α', _, _, hα, hα'⟩ := exists_eq_add_single_of_sum_eq_succ h
    have hD₁ : ⁅(pderiv i : Derivation R _ _), D⁆ ∈ S := S.lie_mem (hp i) hD
    obtain ⟨D', hD'S, hD'⟩ := ih hD₁ α' hα'
    refine ⟨D', hD'S, fun j ↦ ?_⟩
    rw [hD' j, lie_pderiv_apply_X, hα, TauCeti.multiIndexDeriv_add_single, mul_apply_eq_comp,
      Derivation.coeFn_coe]

/-! ### 2. Commutators of `A`-scaled derivations -/

/-- For `R`-derivations `D₁, D₂` of a commutative `R`-algebra `A` and elements `a, b ∈ A`,
`⁅a • D₁, b • D₂⁆ = (a * b) • ⁅D₁, D₂⁆ + (a * D₁ b) • D₂ - (b * D₂ a) • D₁`. -/
theorem lie_smul_smul {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (a b : A)
    (D₁ D₂ : Derivation R A A) :
    ⁅a • D₁, b • D₂⁆ = (a * b) • ⁅D₁, D₂⁆ + (a * D₁ b) • D₂ - (b * D₂ a) • D₁ := by
  ext x
  simp only [Derivation.commutator_apply, add_apply, sub_apply, smul_apply, Derivation.leibniz,
    smul_eq_mul]
  ring

/-- If two `R`-derivations `D₁, D₂` of a commutative `R`-algebra `A` commute (`⁅D₁, D₂⁆ = 0`), then
`⁅a • D₁, b • D₂⁆ = (a * D₁ b) • D₂ - (b * D₂ a) • D₁` for all `a, b ∈ A`. -/
theorem lie_smul_smul_of_lie_eq_zero {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (a b : A)
    {D₁ D₂ : Derivation R A A} (h : ⁅D₁, D₂⁆ = 0) :
    ⁅a • D₁, b • D₂⁆ = (a * D₁ b) • D₂ - (b * D₂ a) • D₁ := by
  rw [lie_smul_smul, h, smul_zero, zero_add]

/-! ### 3. Multi-index partial derivatives and degree reduction -/

/-- Every variable `X i` with `i ∈ S` belongs to `MvPolynomial.supported R S`. -/
theorem X_mem_supported_of_mem {σ R : Type*} [CommSemiring R] {S : Set σ} {i : σ}
    (hi : i ∈ S) : (X i : MvPolynomial σ R) ∈ supported R S := by
  rw [supported_eq_adjoin_X]
  exact Algebra.subset_adjoin ⟨i, hi, rfl⟩

/-- Formal partial derivatives preserve `MvPolynomial.supported R S`. -/
theorem pderiv_mem_supported {σ R : Type*} [CommSemiring R] (i : σ) {S : Set σ}
    {f : MvPolynomial σ R} (hf : f ∈ supported R S) : pderiv i f ∈ supported R S := by
  rw [supported_eq_adjoin_X] at hf ⊢
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨j, _, rfl⟩
    classical
    rw [pderiv_X, Pi.single_apply]
    split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _
  | algebraMap r =>
    rw [algebraMap_eq, pderiv_C]
    exact Subalgebra.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Subalgebra.add_mem _ hx hy
  | mul x y hx_mem hy_mem hx hy =>
    rw [pderiv_mul]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ hx hy_mem) (Subalgebra.mul_mem _ hx_mem hy)

/-- If a derivation `D` maps `X k` into `supported R S` for all `k ∈ S`, then `D` maps
`supported R S` into itself. -/
theorem apply_mem_supported_of_forall_X {σ R : Type*} [CommSemiring R] {S : Set σ}
    {D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)}
    (hD : ∀ k ∈ S, D (X k) ∈ supported R S) {g : MvPolynomial σ R} (hg : g ∈ supported R S) :
    D g ∈ supported R S := by
  rw [supported_eq_adjoin_X] at hg ⊢
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨k, hk, rfl⟩
    exact hD k hk
  | algebraMap r =>
    rw [algebraMap_eq, derivation_C]
    exact Subalgebra.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Subalgebra.add_mem _ hx hy
  | mul x y hx_mem hy_mem hx hy =>
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ hx_mem hy) (Subalgebra.mul_mem _ hy_mem hx)

/-- If a derivation `D` vanishes on `X k` for all `k ∈ S`, then `D` vanishes on `supported R S`. -/
theorem apply_eq_zero_of_forall_X {σ R : Type*} [CommSemiring R] {S : Set σ}
    {D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)} (hD : ∀ k ∈ S, D (X k) = 0)
    {g : MvPolynomial σ R} (hg : g ∈ supported R S) : D g = 0 :=
  derivation_eq_zero_of_forall_mem_vars fun k hk ↦ hD k (mem_supported.mp hg hk)

/-- Every multi-index partial derivative `∂^α` preserves `MvPolynomial.supported R S`. -/
theorem multiIndexDeriv_pderiv_mem_supported {n : ℕ} {R : Type*} [CommRing R] {S : Set (Fin n)}
    {f : MvPolynomial (Fin n) R} (hf : f ∈ supported R S) (α : Fin n → ℕ) :
    TauCeti.multiIndexDeriv pderiv (commute_coe_pderiv R) α f ∈ supported R S := by
  induction h : ∑ i : Fin n, α i generalizing α f with
  | zero =>
    obtain rfl : α = 0 := funext fun i ↦ (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)
    simpa using hf
  | succ m ih =>
    obtain ⟨i, α', _, _, hα, hα'⟩ := exists_eq_add_single_of_sum_eq_succ h
    rw [hα, TauCeti.multiIndexDeriv_add_single, mul_apply_eq_comp, Derivation.coeFn_coe]
    exact ih (pderiv_mem_supported i hf) α' hα'

/-- If `g ∈ supported R S` and `α` vanishes on `S`, then `∂^α` treats `g` as a constant factor:
`∂^α (f * g) = (∂^α f) * g`. -/
theorem multiIndexDeriv_pderiv_mul_of_supported {n : ℕ} {R : Type*} [CommRing R]
    {S : Set (Fin n)} (f : MvPolynomial (Fin n) R) {g : MvPolynomial (Fin n) R}
    (hg : g ∈ supported R S) {α : Fin n → ℕ} (hα : ∀ i ∈ S, α i = 0) :
    TauCeti.multiIndexDeriv pderiv (commute_coe_pderiv R) α (f * g) =
      TauCeti.multiIndexDeriv pderiv (commute_coe_pderiv R) α f * g := by
  induction h : ∑ i : Fin n, α i generalizing α f with
  | zero =>
    obtain rfl : α = 0 := funext fun i ↦ (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)
    simp
  | succ m ih =>
    obtain ⟨j, α', hj, hα'_def, hα_eq, hα'_sum⟩ := exists_eq_add_single_of_sum_eq_succ h
    have hjS : j ∉ S := fun hmem ↦ hj (hα j hmem)
    have hpg : pderiv j g = 0 :=
      pderiv_eq_zero_of_notMem_vars fun hvars ↦ hjS (mem_supported.mp hg hvars)
    have hα'_zero : ∀ i ∈ S, α' i = 0 := fun i hi ↦ by
      rw [hα'_def, Pi.sub_apply, hα i hi, Nat.zero_sub]
    rw [hα_eq, TauCeti.multiIndexDeriv_add_single, mul_apply_eq_comp, Derivation.coeFn_coe,
      pderiv_mul, hpg, mul_zero, add_zero, ih (pderiv j f) hα'_zero hα'_sum,
      mul_apply_eq_comp, Derivation.coeFn_coe]

/-- If `f ∈ supported R S` and `α` vanishes on `S`, then `∂^α f` equals `f` when `α = 0` and `0`
when `α ≠ 0`. -/
theorem multiIndexDeriv_pderiv_eq_ite_of_supported {n : ℕ} {R : Type*} [CommRing R]
    {S : Set (Fin n)} {f : MvPolynomial (Fin n) R} (hf : f ∈ supported R S) {α : Fin n → ℕ}
    (hα : ∀ i ∈ S, α i = 0) :
    TauCeti.multiIndexDeriv pderiv (commute_coe_pderiv R) α f = if α = 0 then f else 0 := by
  classical
  split_ifs with h0
  · subst h0
    simp
  · obtain ⟨j, hj⟩ : ∃ j : Fin n, α j ≠ 0 := by
      by_contra! hc
      exact h0 (funext hc)
    have hjS : j ∉ S := fun hmem ↦ hj (hα j hmem)
    have hpf : pderiv j f = 0 :=
      pderiv_eq_zero_of_notMem_vars fun hvars ↦ hjS (mem_supported.mp hf hvars)
    have hα_eq : α = (α - Pi.single j 1) + Pi.single j 1 := by
      funext k
      by_cases hk : k = j
      · subst hk
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [hk]
    rw [hα_eq, TauCeti.multiIndexDeriv_add_single, mul_apply_eq_comp, Derivation.coeFn_coe,
      hpf, map_zero]

private theorem multiIndexDeriv_pderiv_monomial {n : ℕ} {R : Type*} [CommRing R]
    (α : Fin n → ℕ) (d : Fin n →₀ ℕ) (r : R) :
    TauCeti.multiIndexDeriv pderiv (commute_coe_pderiv R) α (monomial d r) =
      monomial (d - Finsupp.equivFunOnFinite.symm α)
        (r * ((∏ i : Fin n, (d i).descFactorial (α i) : ℕ) : R)) := by
  induction h : ∑ i : Fin n, α i generalizing α with
  | zero =>
    obtain rfl : α = 0 := funext fun i ↦ (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)
    have h0 : d - Finsupp.equivFunOnFinite.symm 0 = d := by
      ext i
      simp
    rw [TauCeti.multiIndexDeriv_zero, h0]
    simp
  | succ m ih =>
    obtain ⟨j, α', _, _, hα_add, hα'⟩ := exists_eq_add_single_of_sum_eq_succ h
    let e_j : Fin n → ℕ := Pi.single j 1
    have hα : α = e_j + α' := by rw [add_comm, ← hα_add]
    rw [hα, TauCeti.multiIndexDeriv_add, show e_j = Pi.single j 1 from rfl,
      TauCeti.multiIndexDeriv_single, pow_one, mul_apply_eq_comp, ih α' hα', Derivation.coeFn_coe,
      pderiv_monomial]
    have hexp :
        d - Finsupp.equivFunOnFinite.symm α' - Finsupp.single j 1 =
          d - Finsupp.equivFunOnFinite.symm (e_j + α') := by
      ext k
      simp only [Finsupp.tsub_apply, Finsupp.coe_equivFunOnFinite_symm, Pi.add_apply, e_j]
      by_cases hkj : k = j
      · subst hkj
        simp only [Finsupp.single_eq_same, Pi.single_eq_same]
        omega
      · simp [hkj]
    have hprod :
        (∏ i : Fin n, (d i).descFactorial ((e_j + α') i)) =
          (∏ i : Fin n, (d i).descFactorial (α' i)) * (d j - α' j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hrest :
          ∏ i ∈ Finset.univ.erase j, (d i).descFactorial ((e_j + α') i) =
            ∏ i ∈ Finset.univ.erase j, (d i).descFactorial (α' i) :=
        Finset.prod_congr rfl fun i hi ↦ by
          have hij : i ≠ j := Finset.ne_of_mem_erase hi
          simp [e_j, hij]
      rw [hrest]
      simp only [e_j, Pi.add_apply, Pi.single_eq_same, add_comm 1 (α' j), Nat.descFactorial_succ]
      ring
    rw [hexp, show (Pi.single j 1 + α' : Fin n → ℕ) = e_j + α' from rfl, hprod]
    rw [Finsupp.tsub_apply, Finsupp.coe_equivFunOnFinite_symm]
    push_cast
    ring_nf

/-- For every nonzero polynomial `f ∈ K[X_0, ..., X_{n-1}]` over a characteristic-zero field `K`,
there exist a multi-index `α : Fin n → ℕ` and `c ≠ 0` in `K` such that `α i = 0` whenever
`f.degreeOf i = 0` and `∂^α f = C c`. -/
theorem exists_multiIndexDeriv_pderiv_eq_C_of_ne_zero {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {f : MvPolynomial (Fin n) K} (hf : f ≠ 0) :
    ∃ (α : Fin n → ℕ) (c : K), c ≠ 0 ∧ (∀ i : Fin n, f.degreeOf i = 0 → α i = 0) ∧
      TauCeti.multiIndexDeriv pderiv (commute_coe_pderiv K) α f = C c := by
  obtain ⟨m, hm, hmax⟩ :=
    f.support.exists_max_image (fun d : Fin n →₀ ℕ ↦ ∑ i : Fin n, d i)
      (support_nonempty.mpr hf)
  let α : Fin n → ℕ := fun i ↦ m i
  let c : K := f.coeff m * ((∏ i : Fin n, (m i)! : ℕ) : K)
  have hc : c ≠ 0 := by
    refine mul_ne_zero (mem_support_iff.mp hm) ?_
    exact_mod_cast Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.factorial_ne_zero (m i)
  refine ⟨α, c, hc, fun i hdeg ↦ ?_, ?_⟩
  · have hle : m i ≤ f.degreeOf i := monomial_le_degreeOf i hm
    change m i = 0
    omega
  · conv_lhs => rw [f.as_sum]
    rw [map_sum]
    refine (Finset.sum_eq_single m (fun d hd hdm ↦ ?_)
      fun hm_not ↦ absurd hm hm_not).trans ?_
    · rw [multiIndexDeriv_pderiv_monomial]
      have hnot_le : ¬ ∀ i : Fin n, m i ≤ d i := fun hle_all ↦ by
        have hsum_eq : ∑ i : Fin n, m i = ∑ i : Fin n, d i :=
          le_antisymm (Finset.sum_le_sum fun i _ ↦ hle_all i) (hmax d hd)
        have heq :=
          (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun i _ ↦ hle_all i).mp hsum_eq
        exact hdm (Finsupp.ext fun i ↦ (heq i (Finset.mem_univ i)).symm)
      push Not at hnot_le
      obtain ⟨i, hlt⟩ := hnot_le
      have hzero : (∏ j : Fin n, (d j).descFactorial (α j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (Nat.descFactorial_eq_zero_iff_lt.mpr hlt)
      simp [hzero]
    · rw [multiIndexDeriv_pderiv_monomial]
      have hsub : m - Finsupp.equivFunOnFinite.symm α = 0 := by
        ext i
        simp [α]
      have hfac : (∏ i : Fin n, (m i).descFactorial (α i)) = ∏ i : Fin n, (m i)! :=
        Finset.prod_congr rfl fun i _ ↦ Nat.descFactorial_self (m i)
      rw [hsub, hfac]
      rfl

/-- For every polynomial `f ∈ K[X_0, ..., X_{n-1}]` of total degree at least `1` over a
characteristic-zero field `K`, there exist a multi-index `α : Fin n → ℕ` and `c ≠ 0` in `K` such
that `∂^α f = C c`. -/
theorem exists_multiIndexDeriv_pderiv_eq_C_of_one_le_totalDegree {n : ℕ} {K : Type*} [Field K]
    [CharZero K] {f : MvPolynomial (Fin n) K} (hf : 1 ≤ f.totalDegree) :
    ∃ (α : Fin n → ℕ) (c : K), c ≠ 0 ∧
      TauCeti.multiIndexDeriv pderiv (commute_coe_pderiv K) α f = C c := by
  have hf_ne : f ≠ 0 := by
    rintro rfl
    simp at hf
  obtain ⟨α, c, hc, _, hαf⟩ := exists_multiIndexDeriv_pderiv_eq_C_of_ne_zero hf_ne
  exact ⟨α, c, hc, hαf⟩

/-- The coefficient of `X i ^ k` in `f ∈ R[X_0, ..., X_{n-1}]`, viewed as a polynomial in the
remaining variables. -/
noncomputable def sliceCoeff {n : ℕ} {R : Type*} [CommSemiring R] (i : Fin n) (k : ℕ)
    (f : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  ∑ d ∈ f.support with d i = k, monomial (d.erase i) (f.coeff d)

/-- If `f ∈ supported R S`, then `sliceCoeff i k f ∈ supported R (S \ {i})`. -/
theorem sliceCoeff_mem_supported {n : ℕ} {R : Type*} [CommSemiring R] (i : Fin n) (k : ℕ)
    {S : Set (Fin n)} {f : MvPolynomial (Fin n) R} (hf : f ∈ supported R S) :
    sliceCoeff i k f ∈ supported R (S \ {i}) := by
  rw [supported_eq_adjoin_X] at hf ⊢
  have hf_supp := (mem_adjoin_image_X_iff S f).mp hf
  refine Subalgebra.sum_mem _ fun d hd ↦ (mem_adjoin_image_X_iff (S \ {i}) _).mpr ?_
  intro m hm j hj
  have hmd : m = d.erase i := Finset.mem_singleton.mp (support_monomial_subset hm)
  subst hmd
  have hji : j ≠ i := by
    rintro rfl
    simp at hj
  have hjd : j ∈ d.support := by
    rw [Finsupp.mem_support_iff] at hj ⊢
    rwa [Finsupp.erase_ne hji] at hj
  exact ⟨hf_supp d (Finset.mem_filter.mp hd).1 j hjd, hji⟩

/-- Univariate expansion of `f ∈ R[X_0, ..., X_{n-1}]` in powers of `X i` up to any bound `m`
with `f.degreeOf i ≤ m`. -/
theorem eq_sum_sliceCoeff_mul_X_pow {n : ℕ} {R : Type*} [CommSemiring R] (i : Fin n)
    {m : ℕ} {f : MvPolynomial (Fin n) R} (hm : f.degreeOf i ≤ m) :
    f = ∑ k ∈ Finset.range (m + 1), sliceCoeff i k f * X i ^ k := by
  have hterm : ∀ (d : Fin n →₀ ℕ) (k : ℕ), d i = k →
      monomial (d.erase i) (f.coeff d) * X i ^ k = monomial d (f.coeff d) := by
    intro d k hdk
    subst hdk
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one]
    have hexp : d.erase i + Finsupp.single i (d i) = d := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    rw [hexp]
  have hmaps : ∀ d ∈ f.support, d i ∈ Finset.range (m + 1) := fun d hd ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((monomial_le_degreeOf i hd).trans hm))
  calc
    f = ∑ d ∈ f.support, monomial d (f.coeff d) := f.as_sum
    _ = ∑ k ∈ Finset.range (m + 1), ∑ d ∈ f.support with d i = k, monomial d (f.coeff d) :=
      (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ k ∈ Finset.range (m + 1), sliceCoeff i k f * X i ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [sliceCoeff, Finset.sum_mul]
      exact Finset.sum_congr rfl fun d hd ↦ (hterm d k (Finset.mem_filter.mp hd).2).symm

private theorem sliceCoeff_degreeOf_ne_zero {n : ℕ} {R : Type*} [CommSemiring R] {i : Fin n}
    {f : MvPolynomial (Fin n) R} (hf : 1 ≤ f.degreeOf i) :
    sliceCoeff i (f.degreeOf i) f ≠ 0 := by
  have hf_ne : f ≠ 0 := by
    rintro rfl
    rw [degreeOf_zero] at hf
    omega
  obtain ⟨m, hm, hmi⟩ := Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hf_ne)
    fun d : Fin n →₀ ℕ ↦ d i
  rw [← degreeOf_eq_sup] at hmi
  intro hzero
  have hcoeff : (sliceCoeff i (f.degreeOf i) f).coeff (m.erase i) = f.coeff m := by
    classical
    rw [sliceCoeff, coeff_sum]
    refine (Finset.sum_eq_single m (fun d hd hdm ↦ ?_) fun hm_not ↦ ?_).trans ?_
    · rw [coeff_monomial, ite_eq_right_iff]
      intro h_erase
      exfalso
      apply hdm
      ext j
      by_cases hj : j = i
      · subst hj
        exact (Finset.mem_filter.mp hd).2.trans hmi
      · have hval := DFunLike.congr_fun h_erase j
        simpa [hj] using hval
    · exfalso
      exact hm_not (Finset.mem_filter.mpr ⟨hm, hmi.symm⟩)
    · simp
  rw [hzero] at hcoeff
  have hcoeff0 : (0 : MvPolynomial (Fin n) R).coeff (m.erase i) = 0 := by simp
  rw [hcoeff0] at hcoeff
  exact mem_support_iff.mp hm hcoeff.symm

/-- If `f ∈ K[X_0, ..., X_{n-1}]` has degree at least `1` in `X i` over a characteristic-zero field
`K`, then some multi-index partial derivative `∂^β f` takes the affine form `C c * X i + g` with
`c ≠ 0` and `g ∈ supported K {j | j ≠ i}`. -/
theorem exists_multiIndexDeriv_pderiv_eq_C_mul_X_add_of_one_le_degreeOf {n : ℕ} {K : Type*}
    [Field K] [CharZero K] {f : MvPolynomial (Fin n) K} {i : Fin n} (hf : 1 ≤ f.degreeOf i) :
    ∃ (β : Fin n → ℕ) (c : K) (g : MvPolynomial (Fin n) K),
      c ≠ 0 ∧ g ∈ supported K {j : Fin n | j ≠ i} ∧
        TauCeti.multiIndexDeriv pderiv (commute_coe_pderiv K) β f = C c * X i + g := by
  let d : ℕ := f.degreeOf i
  have hd : 1 ≤ d := hf
  have hcompl : (Set.univ : Set (Fin n)) \ {i} = {j : Fin n | j ≠ i} := by
    ext j
    simp
  have hslice_mem : ∀ k : ℕ, sliceCoeff i k f ∈ supported K {j : Fin n | j ≠ i} := fun k ↦ by
    rw [← hcompl]
    exact sliceCoeff_mem_supported i k (by simp : f ∈ supported K Set.univ)
  let γ : Fin n → ℕ := Pi.single i (d - 1)
  have hγ_zero : ∀ j ∈ ({m : Fin n | m ≠ i} : Set (Fin n)), γ j = 0 := fun j hj ↦ by
    have hji : j ≠ i := hj
    simp [γ, hji]
  have hstep :
      TauCeti.multiIndexDeriv pderiv (commute_coe_pderiv K) γ f =
        sliceCoeff i (d - 1) f * C (((d - 1)! : ℕ) : K) +
          (sliceCoeff i d f * C ((d ! : ℕ) : K)) * X i := by
    conv_lhs => rw [eq_sum_sliceCoeff_mul_X_pow i (le_refl d)]
    rw [map_sum]
    have hterm : ∀ k ∈ Finset.range (d + 1),
        TauCeti.multiIndexDeriv pderiv (commute_coe_pderiv K) γ (sliceCoeff i k f * X i ^ k) =
          if k = d - 1 then sliceCoeff i (d - 1) f * C (((d - 1)! : ℕ) : K)
          else if k = d then (sliceCoeff i d f * C ((d ! : ℕ) : K)) * X i
          else 0 := by
      intro k hk
      have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [mul_comm (sliceCoeff i k f),
        multiIndexDeriv_pderiv_mul_of_supported (X i ^ k) (hslice_mem k) hγ_zero, mul_comm,
        X_pow_eq_monomial, multiIndexDeriv_pderiv_monomial]
      have hprod :
          (∏ j : Fin n, (Finsupp.single i k j).descFactorial (γ j)) =
            k.descFactorial (d - 1) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hrest :
            ∏ j ∈ Finset.univ.erase i, (Finsupp.single i k j).descFactorial (γ j) = 1 :=
          Finset.prod_eq_one fun j hj ↦ by
            have hji : j ≠ i := Finset.ne_of_mem_erase hj
            simp [γ, hji]
        rw [hrest, mul_one, Finsupp.single_eq_same]
        simp [γ]
      rw [hprod, one_mul]
      by_cases hk1 : k = d - 1
      · subst hk1
        have hexp : Finsupp.single i (d - 1) - Finsupp.equivFunOnFinite.symm γ = 0 := by
          ext j
          simp only [Finsupp.tsub_apply, Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_zero,
            Pi.zero_apply, γ]
          by_cases hj : j = i
          · subst hj
            simp
          · simp [hj]
        rw [ite_eq_left rfl, hexp, Nat.descFactorial_self]
        rfl
      · rw [ite_eq_right hk1]
        by_cases hk2 : k = d
        · subst hk2
          have hexp :
              Finsupp.single i d - Finsupp.equivFunOnFinite.symm γ = Finsupp.single i 1 := by
            ext j
            simp only [Finsupp.tsub_apply, Finsupp.coe_equivFunOnFinite_symm, γ]
            by_cases hj : j = i
            · subst hj
              simp only [Finsupp.single_eq_same, Pi.single_eq_same]
              omega
            · simp [hj]
          have hdesc : d.descFactorial (d - 1) = d ! := by
            obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
            rw [hm_eq, Nat.succ_sub_one]
            have hchoose : (m + 1).choose m = m + 1 := by simp
            rw [Nat.descFactorial_eq_factorial_mul_choose, hchoose, mul_comm, Nat.factorial_succ]
          rw [ite_eq_left rfl, hexp, hdesc, ← C_mul_X_pow_eq_monomial, pow_one, mul_assoc]
        · rw [ite_eq_right hk2]
          have hlt : k < d - 1 := by omega
          rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, monomial_zero, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have hsplit1 : d = m + 1 := hm_eq
    rw [hsplit1, Nat.add_sub_cancel, Finset.sum_range_succ, Finset.sum_range_succ]
    have hzero_sum :
        (∑ x ∈ Finset.range m,
          if x = m then sliceCoeff i m f * C ((m ! : ℕ) : K)
          else if x = m + 1 then (sliceCoeff i (m + 1) f * C (((m + 1)! : ℕ) : K)) * X i
          else 0) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hlt : x < m := Finset.mem_range.mp hx
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hzero_sum, zero_add, ite_eq_left rfl, ite_eq_right (by omega : m + 1 ≠ m),
      ite_eq_left rfl]
  let t₀ : MvPolynomial (Fin n) K := sliceCoeff i (d - 1) f * C (((d - 1)! : ℕ) : K)
  let t₁ : MvPolynomial (Fin n) K := sliceCoeff i d f * C ((d ! : ℕ) : K)
  have ht₀_mem : t₀ ∈ supported K {j : Fin n | j ≠ i} :=
    Subalgebra.mul_mem _ (hslice_mem (d - 1))
      (by rw [← algebraMap_eq]; exact Subalgebra.algebraMap_mem _ _)
  have ht₁_mem : t₁ ∈ supported K {j : Fin n | j ≠ i} :=
    Subalgebra.mul_mem _ (hslice_mem d)
      (by rw [← algebraMap_eq]; exact Subalgebra.algebraMap_mem _ _)
  have ht₁_ne : t₁ ≠ 0 := by
    refine mul_ne_zero (sliceCoeff_degreeOf_ne_zero hf) ?_
    rw [ne_eq, C_eq_zero]
    exact_mod_cast Nat.factorial_ne_zero d
  obtain ⟨α, c, hc, hα_deg, hα_t₁⟩ := exists_multiIndexDeriv_pderiv_eq_C_of_ne_zero ht₁_ne
  have ht₁_deg_i : t₁.degreeOf i = 0 := by
    by_contra hdeg_ne
    have hmem_vars : i ∈ t₁.vars := mem_vars_iff_degreeOf_ne_zero.mpr hdeg_ne
    exact (mem_supported.mp ht₁_mem hmem_vars) rfl
  have hα_i : α i = 0 := hα_deg i ht₁_deg_i
  have hXi_supp : (X i : MvPolynomial (Fin n) K) ∈ supported K ({i} : Set (Fin n)) :=
    X_mem_supported_of_mem rfl
  refine ⟨α + γ, c, TauCeti.multiIndexDeriv pderiv (commute_coe_pderiv K) α t₀, hc,
    multiIndexDeriv_pderiv_mem_supported ht₀_mem α, ?_⟩
  rw [TauCeti.multiIndexDeriv_add, mul_apply_eq_comp, hstep, map_add,
    multiIndexDeriv_pderiv_mul_of_supported t₁ hXi_supp
      (fun j hj ↦ by rwa [Set.mem_singleton_iff.mp hj]),
    hα_t₁, add_comm]

/-! ### 4. Highest-variable indices of derivations and polynomials -/

/-- A polynomial derivation `D` on `R[X_0, ..., X_{n-1}]` has *index* `k : Fin n` if `D (X k) ≠ 0`
and `D (X m) = 0` for every `m > k`. -/
def HasDerivIndex {n : ℕ} {R : Type*} [CommSemiring R]
    (D : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)) (k : Fin n) : Prop :=
  D (X k) ≠ 0 ∧ ∀ m : Fin n, k < m → D (X m) = 0

/-- Defining equivalence for `HasDerivIndex`. -/
theorem hasDerivIndex_def {n : ℕ} {R : Type*} [CommSemiring R]
    (D : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)) (k : Fin n) :
    HasDerivIndex D k ↔ D (X k) ≠ 0 ∧ ∀ m : Fin n, k < m → D (X m) = 0 :=
  Iff.rfl

@[simp, grind =]
theorem hasDerivIndex_iff {n : ℕ} {R : Type*} [CommSemiring R]
    (D : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)) (k : Fin n) :
    HasDerivIndex D k ↔ D (X k) ≠ 0 ∧ ∀ m : Fin n, k < m → D (X m) = 0 :=
  Iff.rfl

/-- If `D` has index `k`, then `D (X k) ≠ 0`. -/
theorem HasDerivIndex.apply_X_ne_zero {n : ℕ} {R : Type*} [CommSemiring R]
    {D : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)} {k : Fin n}
    (h : HasDerivIndex D k) : D (X k) ≠ 0 :=
  h.1

/-- If `D` has index `k` and `k < m`, then `D (X m) = 0`. -/
theorem HasDerivIndex.apply_X_eq_zero_of_lt {n : ℕ} {R : Type*} [CommSemiring R]
    {D : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)} {k m : Fin n}
    (h : HasDerivIndex D k) (hkm : k < m) : D (X m) = 0 :=
  h.2 m hkm

/-- Any derivation having a derivation index is nonzero. -/
theorem HasDerivIndex.ne_zero {n : ℕ} {R : Type*} [CommSemiring R]
    {D : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)} {k : Fin n}
    (h : HasDerivIndex D k) : D ≠ 0 := by
  rintro rfl
  exact h.1 rfl

/-- The index of a polynomial derivation is unique whenever it exists. -/
theorem HasDerivIndex.eq {n : ℕ} {R : Type*} [CommSemiring R]
    {D : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)} {k₁ k₂ : Fin n}
    (h₁ : HasDerivIndex D k₁) (h₂ : HasDerivIndex D k₂) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd (h₁.2 k₂ hlt) h₂.1
  · rfl
  · exact absurd (h₂.2 k₁ hgt) h₁.1

/-- Every nonzero polynomial derivation on `R[X_0, ..., X_{n-1}]` has a unique highest-variable
index `k : Fin n`. -/
theorem exists_hasDerivIndex_of_ne_zero {n : ℕ} {R : Type*} [CommSemiring R]
    {D : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)} (hD : D ≠ 0) :
    ∃ k : Fin n, HasDerivIndex D k := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ D (X i) ≠ 0
  have hS : S.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    refine hD (derivation_ext fun i ↦ ?_)
    by_contra hi
    have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [h_empty] at hmem
    exact Finset.notMem_empty i hmem
  refine ⟨S.max' hS, (Finset.mem_filter.mp (S.max'_mem hS)).2, fun m hm ↦ ?_⟩
  by_contra hm_ne
  exact absurd (S.le_max' m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm_ne⟩)) (not_le_of_gt hm)

/-- A polynomial `f ∈ R[X_0, ..., X_{n-1}]` has *index* `s : Fin n` if `pderiv s f ≠ 0` and
`pderiv i f = 0` for every `i > s`. -/
def HasPolyIndex {n : ℕ} {R : Type*} [CommSemiring R] (f : MvPolynomial (Fin n) R)
    (s : Fin n) : Prop :=
  pderiv s f ≠ 0 ∧ ∀ i : Fin n, s < i → pderiv i f = 0

/-- Defining equivalence for `HasPolyIndex`. -/
theorem hasPolyIndex_def {n : ℕ} {R : Type*} [CommSemiring R] (f : MvPolynomial (Fin n) R)
    (s : Fin n) : HasPolyIndex f s ↔ pderiv s f ≠ 0 ∧ ∀ i : Fin n, s < i → pderiv i f = 0 :=
  Iff.rfl

@[simp, grind =]
theorem hasPolyIndex_iff {n : ℕ} {R : Type*} [CommSemiring R] (f : MvPolynomial (Fin n) R)
    (s : Fin n) : HasPolyIndex f s ↔ pderiv s f ≠ 0 ∧ ∀ i : Fin n, s < i → pderiv i f = 0 :=
  Iff.rfl

/-- The index of a multivariate polynomial is unique whenever it exists. -/
theorem HasPolyIndex.eq {n : ℕ} {R : Type*} [CommSemiring R] {f : MvPolynomial (Fin n) R}
    {s₁ s₂ : Fin n} (h₁ : HasPolyIndex f s₁) (h₂ : HasPolyIndex f s₂) : s₁ = s₂ := by
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · exact absurd (h₁.2 s₂ hlt) h₂.1
  · rfl
  · exact absurd (h₂.2 s₁ hgt) h₁.1

/-- A polynomial `f ∈ R[X_σ]` lies in `supported R S` if and only if `f.degreeOf i = 0` for every
variable index `i ∉ S`. -/
theorem mem_supported_iff_forall_degreeOf_eq_zero {σ R : Type*} [CommSemiring R] {S : Set σ}
    {f : MvPolynomial σ R} :
    f ∈ supported R S ↔ ∀ i : σ, i ∉ S → f.degreeOf i = 0 := by
  rw [mem_supported]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · by_contra hdeg
    exact hi (h (mem_vars_iff_degreeOf_ne_zero.mpr hdeg))
  · by_contra hiS
    exact mem_vars_iff_degreeOf_ne_zero.mp hi (h i hiS)

/-- Over a characteristic-zero commutative ring `K` without zero divisors, `pderiv i f = 0` if and
only if `f.degreeOf i = 0`. -/
theorem pderiv_eq_zero_iff_degreeOf_eq_zero {σ K : Type*} [CommRing K] [NoZeroDivisors K]
    [CharZero K] (i : σ) (f : MvPolynomial σ K) :
    pderiv i f = 0 ↔ f.degreeOf i = 0 := by
  refine ⟨fun hp ↦ ?_, fun hdeg ↦ ?_⟩
  · by_contra hdeg
    obtain ⟨d, hd, hdi⟩ := (mem_vars_iff_mem_support i).mp
      (mem_vars_iff_degreeOf_ne_zero.mpr hdeg)
    classical
    have hd_ne : d i ≠ 0 := Finsupp.mem_support_iff.mp hdi
    let d' : σ →₀ ℕ := d - Finsupp.single i 1
    have hd'_add : d' + Finsupp.single i 1 = d := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp only [d', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_same]
        omega
      · simp [d', hj]
    have hd'_cast : (d' i : K) + 1 = (d i : K) := by
      have hnat : d' i + 1 = d i := by
        simp only [d', Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
        omega
      exact_mod_cast hnat
    have hcoeff : (pderiv i f).coeff d' ≠ 0 := by
      rw [coeff_pderiv, hd'_add, hd'_cast]
      exact mul_ne_zero (mem_support_iff.mp hd) (Nat.cast_ne_zero.mpr hd_ne)
    rw [hp] at hcoeff
    simp at hcoeff
  · exact pderiv_eq_zero_of_notMem_vars fun hi ↦ mem_vars_iff_degreeOf_ne_zero.mp hi hdeg

/-- Over a characteristic-zero commutative ring `K` without zero divisors, `f` has polynomial
index `s` if and only if `1 ≤ f.degreeOf s` and `f ∈ supported K {j | j ≤ s}`. -/
theorem hasPolyIndex_iff_degreeOf_and_supported {n : ℕ} {K : Type*} [CommRing K]
    [NoZeroDivisors K] [CharZero K] {f : MvPolynomial (Fin n) K} {s : Fin n} :
    HasPolyIndex f s ↔ 1 ≤ f.degreeOf s ∧ f ∈ supported K {j : Fin n | j ≤ s} := by
  rw [hasPolyIndex_iff, ne_eq, pderiv_eq_zero_iff_degreeOf_eq_zero, Nat.one_le_iff_ne_zero,
    mem_supported_iff_forall_degreeOf_eq_zero]
  refine and_congr_right fun _ ↦ ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · rw [Set.mem_ofPred_eq, not_le] at hi
    exact (pderiv_eq_zero_iff_degreeOf_eq_zero i f).mp (h i hi)
  · rw [pderiv_eq_zero_iff_degreeOf_eq_zero]
    exact h i (by rw [Set.mem_ofPred_eq, not_le]; exact hi)

/-- Over a characteristic-zero commutative ring `K` without zero divisors, every polynomial
`f ∈ K[X_0, ..., X_{n-1}]` of total degree at least `1` has a polynomial index `s : Fin n`. -/
theorem exists_hasPolyIndex_of_one_le_totalDegree {n : ℕ} {K : Type*} [CommRing K]
    [NoZeroDivisors K] [CharZero K] {f : MvPolynomial (Fin n) K} (hf : 1 ≤ f.totalDegree) :
    ∃ s : Fin n, HasPolyIndex f s := by
  have hvars_ne : f.vars.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty, vars_eq_empty_iff_eq_C] at h_empty
    rw [h_empty, totalDegree_C] at hf
    omega
  refine ⟨f.vars.max' hvars_ne, ?_, fun i hi ↦ ?_⟩
  · rw [ne_eq, pderiv_eq_zero_iff_degreeOf_eq_zero]
    exact mem_vars_iff_degreeOf_ne_zero.mp (f.vars.max'_mem hvars_ne)
  · refine pderiv_eq_zero_of_notMem_vars fun hmem ↦ ?_
    exact not_le_of_gt hi (f.vars.le_max' i hmem)

end Papers.arxiv_2310_05243
