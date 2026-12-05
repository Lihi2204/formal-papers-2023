module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. A. Rozikov, S. K. Shoyimardonov, R.
   Varro, "Gonosomal algebras and associated discrete-time dynamical systems", arXiv:2304.01540,
   https://arxiv.org/abs/2304.01540v1, DOI: https://doi.org/10.1016/j.jalgebra.2023.09.021.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssoc.PowerAssociative.Basic
public import PaperLib.Algebra.NonAssociative.Variety
public import Papers.arxiv_2304_01540.GonosomalAlgebra

import Mathlib.Tactic.LinearCombination

open scoped NonUnitalAlgEquiv

/-!
# Gonosomal Algebras: Basis Changes, Isomorphism Symmetry, and Variety Disjointness

Formalization of the structural and classification theorems in Section 3 (lines 287–508) of
U. A. Rozikov, S. K. Shoyimardonov, and R. Varro, *Gonosomal algebras and associated discrete-time
dynamical systems* (`arXiv:2304.01540v1`).

We prove stability of gonosomal bases under block basis changes with unit column sums
(Proposition 1), sex-type swap symmetry `(n, ν) ↔ (ν, n)` (Proposition 2), stability of the
gonosomal property under non-unital `K`-algebra isomorphism (Proposition 3), disjointness of
gonosomal algebras from associative, Lie, power-associative, Jordan, and alternative algebras
(Theorem 1), and failure of the Jacobi identity on every gonosomal algebra (Proposition 4).

## Main declarations

- `Papers.arxiv_2304_01540.GonosomalBasis.ofBlockChange`: unit-column-sum block change of
  gonosomal basis (Proposition 1).
- `Papers.arxiv_2304_01540.GonosomalBasis.swap`,
  `Papers.arxiv_2304_01540.GonosomalModel.swapAlgEquiv`,
  `Papers.arxiv_2304_01540.IsGonosomalAlgebra.exists_algEquiv_swap`: `(n, ν) ↔ (ν, n)`
  isomorphism symmetry (Proposition 2).
- `Papers.arxiv_2304_01540.GonosomalBasis.map`,
  `Papers.arxiv_2304_01540.IsGonosomalAlgebra.of_algEquiv`,
  `Papers.arxiv_2304_01540.IsGonosomalAlgebra.type_or_swap_of_algEquiv`: invariance under
  `K`-algebra isomorphism (Proposition 3).
- `Papers.arxiv_2304_01540.IsGonosomalAlgebra.not_associative`,
  `Papers.arxiv_2304_01540.IsGonosomalAlgebra.not_lie`,
  `Papers.arxiv_2304_01540.IsGonosomalAlgebra.not_fourthPowerAssociative`,
  `Papers.arxiv_2304_01540.IsGonosomalAlgebra.not_powerAssociative`,
  `Papers.arxiv_2304_01540.IsGonosomalAlgebra.not_jordan`,
  `Papers.arxiv_2304_01540.IsGonosomalAlgebra.not_alternative`,
  `Papers.arxiv_2304_01540.IsGonosomalAlgebra.disjoint_classical_classes`: Theorem 1.
- `Papers.arxiv_2304_01540.IsGonosomalAlgebra.not_jacobi`: Proposition 4.

## Source correspondence

- `main.tex` (`arXiv:2304.01540v1`):
  - Proposition 1 (lines 305–328): `GonosomalBasis.ofBlockChange`
  - Proposition 2 (, lines 329–338):
    `GonosomalBasis.swap`, `GonosomalModel.swapAlgEquiv`,
    `IsGonosomalAlgebra.exists_algEquiv_swap`
  - Proposition 3 (lines 339–352): `GonosomalBasis.map`, `IsGonosomalAlgebra.of_algEquiv`,
    `IsGonosomalAlgebra.type_or_swap_of_algEquiv`
  - Theorem 1 (lines 386–496): `IsGonosomalAlgebra.not_associative`,
    `IsGonosomalAlgebra.not_lie`, `IsGonosomalAlgebra.not_fourthPowerAssociative`,
    `IsGonosomalAlgebra.not_powerAssociative`, `IsGonosomalAlgebra.not_jordan`,
    `IsGonosomalAlgebra.not_alternative`, `IsGonosomalAlgebra.disjoint_classical_classes`
  - Proposition 4 (lines 497–507): `IsGonosomalAlgebra.not_jacobi`

## Formalization Notes

None in Section 3.
-/

@[expose] public section

namespace Papers.arxiv_2304_01540

/-! ### 1. Block basis changes, sex-type swap `(n, ν) ↔ (ν, n)`, and isomorphism invariance -/

section BasisChangesAndIsomorphisms

section BlockChange

variable {K A : Type*} [CommRing K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A] {n ν : ℕ}

/-- Any module basis `b'` of `A` whose female vectors `a_i = ∑ j, αF_{ji} e_j` and male vectors
`ã_p = ∑ q, αM_{qp} ẽ_q` have unit column sums `∑ j, αF_{ji} = 1` and `∑ q, αM_{qp} = 1` is again
a gonosomal basis of `A` of type `(n, ν)`. -/
def GonosomalBasis.ofBlockChange (B : GonosomalBasis K A n ν)
    (b' : Module.Basis (Fin n ⊕ Fin ν) K A)
    (αF : Fin n → Fin n → K) (αM : Fin ν → Fin ν → K)
    (ha : ∀ i : Fin n, b' (.inl i) = ∑ j : Fin n, αF j i • B.female j)
    (ha_tilde : ∀ p : Fin ν, b' (.inr p) = ∑ q : Fin ν, αM q p • B.male q)
    (hsum_αF : ∀ i : Fin n, ∑ j : Fin n, αF j i = 1)
    (hsum_αM : ∀ p : Fin ν, ∑ q : Fin ν, αM q p = 1) :
    GonosomalBasis K A n ν where
  hn := B.hn
  hν := B.hν
  basis := b'
  mul_inl_inl i j := by
    rw [ha i, ha j]
    simp [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  mul_inr_inr p q := by
    rw [ha_tilde p, ha_tilde q]
    simp [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  mul_inl_inr_comm i p := B.comm _ _
  sum_repr_mul_inl_inr i p := by
    have hw_inl : ∀ k : Fin n, B.weight (b' (.inl k)) = 1 := fun k ↦ by
      rw [ha k, map_sum]
      simp [hsum_αF k]
    have hw_inr : ∀ r : Fin ν, B.weight (b' (.inr r)) = 1 := fun r ↦ by
      rw [ha_tilde r, map_sum]
      simp [hsum_αM r]
    have hprod : B.weight (b' (.inl i) * b' (.inr p)) = 1 := by
      rw [B.weight_mul, ha i, ha_tilde p]
      simp [map_sum, hsum_αF i, hsum_αM p]
    have hexp := congrArg B.weight (b'.sum_repr (b' (.inl i) * b' (.inr p)))
    rw [hprod, map_sum, Fintype.sum_sum_type] at hexp
    simpa [hw_inl, hw_inr] using hexp

end BlockChange

section SwapAndMap

variable {K A A' : Type*} [CommRing K] [NonUnitalNonAssocRing A] [Module K A]
  [NonUnitalNonAssocRing A'] [Module K A'] {n ν : ℕ}

/-- Swapping the female and male basis blocks turns any gonosomal basis of type `(n, ν)` on `A`
into a gonosomal basis of type `(ν, n)` on `A`. -/
noncomputable def GonosomalBasis.swap (B : GonosomalBasis K A n ν) : GonosomalBasis K A ν n where
  hn := B.hν
  hν := B.hn
  basis := B.basis.reindex (Equiv.sumComm (Fin n) (Fin ν))
  mul_inl_inl p q := by simp [B.mul_inr_inr]
  mul_inr_inr i j := by simp [B.mul_inl_inl]
  mul_inl_inr_comm p i := by simp [← B.mul_inl_inr_comm]
  sum_repr_mul_inl_inr p i := by
    rw [add_comm]
    simpa [← B.mul_inl_inr_comm i p] using B.sum_repr_mul_inl_inr i p

/-- Transport of a gonosomal basis along a non-unital `K`-algebra equivalence `φ : A ≃ₙₐ[K] A'`. -/
noncomputable def GonosomalBasis.map (B : GonosomalBasis K A n ν) (φ : A ≃ₙₐ[K] A') :
    GonosomalBasis K A' n ν where
  hn := B.hn
  hν := B.hν
  basis := B.basis.map (nonUnitalAlgEquivToLinearEquiv φ)
  mul_inl_inl i j := by
    change φ (B.basis (.inl i)) * φ (B.basis (.inl j)) = 0
    rw [← map_mul φ, B.mul_inl_inl, map_zero]
  mul_inr_inr p q := by
    change φ (B.basis (.inr p)) * φ (B.basis (.inr q)) = 0
    rw [← map_mul φ, B.mul_inr_inr, map_zero]
  mul_inl_inr_comm i p := by
    change φ (B.basis (.inl i)) * φ (B.basis (.inr p)) =
      φ (B.basis (.inr p)) * φ (B.basis (.inl i))
    rw [← map_mul φ, ← map_mul φ, B.mul_inl_inr_comm]
  sum_repr_mul_inl_inr i p := by
    have hmul : (B.basis.map (nonUnitalAlgEquivToLinearEquiv φ)) (.inl i) *
        (B.basis.map (nonUnitalAlgEquivToLinearEquiv φ)) (.inr p) =
          φ (B.basis (.inl i) * B.basis (.inr p)) := (map_mul φ _ _).symm
    simpa [hmul] using B.sum_repr_mul_inl_inr i p

/-- Explicit coordinate algebra isomorphism between `GonosomalModel γF γM` of type `(n, ν)` and the
opposite-sex coordinate model `GonosomalModel (fun p i q ↦ γM i p q) (fun p i k ↦ γF i p k)` of type
`(ν, n)`. -/
def GonosomalModel.swapAlgEquiv
    (γF : Fin n → Fin ν → Fin n → K) (γM : Fin n → Fin ν → Fin ν → K) :
    GonosomalModel γF γM ≃ₙₐ[K]
      GonosomalModel (fun p i q ↦ γM i p q) (fun p i k ↦ γF i p k) where
  toFun u := GonosomalModel.ofPair _ _ (fun p ↦ u (.inr p)) (fun i ↦ u (.inl i))
  invFun v := GonosomalModel.ofPair γF γM (fun i ↦ v (.inr i)) (fun p ↦ v (.inl p))
  left_inv u := by ext idx; cases idx <;> rfl
  right_inv v := by ext idx; cases idx <;> rfl
  map_add' u v := by ext idx; cases idx <;> rfl
  map_smul' c u := by ext idx; cases idx <;> rfl
  map_mul' u v := by
    ext idx
    cases idx with
    | inl r =>
      simp only [GonosomalModel.ofPair_inl, GonosomalModel.mul_inr, GonosomalModel.mul_inl,
        GonosomalModel.ofPair_inr]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    | inr k =>
      simp only [GonosomalModel.ofPair_inr, GonosomalModel.mul_inl, GonosomalModel.mul_inr,
        GonosomalModel.ofPair_inl]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring

/-- Every gonosomal `K`-algebra of type `(n, ν)` is also gonosomal of type `(ν, n)`. -/
theorem IsGonosomalAlgebra.swap (h : IsGonosomalAlgebra K A n ν) :
    IsGonosomalAlgebra K A ν n :=
  let ⟨B⟩ := h
  ⟨B.swap⟩

/-- Every gonosomal `K`-algebra `A` of type `(n, ν)` is `K`-algebra isomorphic to a gonosomal
`K`-algebra of type `(ν, n)` (constructed explicitly via `GonosomalModel`). -/
theorem IsGonosomalAlgebra.exists_algEquiv_swap [IsScalarTower K A A] [SMulCommClass K A A]
    (h : IsGonosomalAlgebra K A n ν) :
    ∃ (γF' : Fin ν → Fin n → Fin ν → K) (γM' : Fin ν → Fin n → Fin n → K),
      IsGonosomalAlgebra K (GonosomalModel γF' γM') ν n ∧
        Nonempty (A ≃ₙₐ[K] GonosomalModel γF' γM') := by
  obtain ⟨B⟩ := h
  refine ⟨fun p i q ↦ B.maleConst i p q, fun p i k ↦ B.femaleConst i p k, ?_,
    ⟨B.equivModel.trans (GonosomalModel.swapAlgEquiv B.femaleConst B.maleConst)⟩⟩
  refine GonosomalModel.isGonosomalAlgebra _ _ B.hν B.hn fun p i ↦ ?_
  rw [add_comm]
  exact B.sum_femaleConst_add_sum_maleConst i p

/-- Invariance of `IsGonosomalAlgebra` under `K`-algebra isomorphism. -/
theorem IsGonosomalAlgebra.of_algEquiv (h : IsGonosomalAlgebra K A n ν) (φ : A ≃ₙₐ[K] A') :
    IsGonosomalAlgebra K A' n ν :=
  let ⟨B⟩ := h
  ⟨B.map φ⟩

/-- Any algebra `A'` isomorphic to a gonosomal algebra `A` of type `(n, ν)` is gonosomal of type
`(n, ν)` (and also of type `(ν, n)`). -/
theorem IsGonosomalAlgebra.type_or_swap_of_algEquiv (h : IsGonosomalAlgebra K A n ν)
    (φ : A ≃ₙₐ[K] A') :
    IsGonosomalAlgebra K A' n ν ∨ IsGonosomalAlgebra K A' ν n :=
  Or.inl (h.of_algEquiv φ)

end SwapAndMap

end BasisChangesAndIsomorphisms

/-! ### 2. Disjointness from associative, Lie, power-associative, Jordan, alternative, and Jacobi
classes -/

section Disjointness

section CharFree

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A] {n ν : ℕ}

/-- Every gonosomal `K`-algebra has commutative multiplication. -/
theorem IsGonosomalAlgebra.mul_comm (h : IsGonosomalAlgebra K A n ν) (x y : A) :
    x * y = y * x :=
  let ⟨B⟩ := h
  B.comm x y

private lemma not_mul_left_mul_female_male_and_right (B : GonosomalBasis K A n ν)
    (i : Fin n) (p : Fin ν)
    (h1 : B.female i * (B.female i * B.male p) = 0)
    (h2 : (B.female i * B.male p) * B.male p = 0) : False := by
  have hw2 : B.maleWeight (B.female i * B.male p) = 0 := by
    have := congrArg B.weight h1
    simpa [B.weight_mul] using this
  have hw1 : B.femaleWeight (B.female i * B.male p) = 0 := by
    have := congrArg B.weight h2
    simpa [B.weight_mul] using this
  have hsum : B.weight (B.female i * B.male p) = 0 := by
    rw [B.weight_eq_add, hw1, hw2, add_zero]
  rw [B.weight_mul_female_male] at hsum
  exact one_ne_zero hsum

/-- No gonosomal `K`-algebra is associative (`¬ ∀ x y z : A, x * (y * z) = (x * y) * z`). -/
theorem IsGonosomalAlgebra.not_associative (h : IsGonosomalAlgebra K A n ν) :
    ¬ ∀ x y z : A, x * (y * z) = (x * y) * z := by
  obtain ⟨B⟩ := h
  intro hassoc
  let i₀ : Fin n := ⟨0, B.hn⟩
  let p₀ : Fin ν := ⟨0, B.hν⟩
  have h1 : B.female i₀ * (B.female i₀ * B.male p₀) = 0 := by
    rw [hassoc, B.mul_female_female, zero_mul]
  have h2 : (B.female i₀ * B.male p₀) * B.male p₀ = 0 := by
    rw [← hassoc, B.mul_male_male, mul_zero]
  exact not_mul_left_mul_female_male_and_right B i₀ p₀ h1 h2

/-- No gonosomal `K`-algebra satisfies the associative variety identities `assocIdentities K`. -/
theorem IsGonosomalAlgebra.not_satisfiesIdentities_assoc (h : IsGonosomalAlgebra K A n ν) :
    ¬ FreeNonUnitalNonAssocAlgebra.SatisfiesIdentities
        (FreeNonUnitalNonAssocAlgebra.assocIdentities K) A := by
  rw [FreeNonUnitalNonAssocAlgebra.satisfiesIdentities_assocIdentities_iff]
  exact h.not_associative

end CharFree

section AntiComm

variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocRing A] [Module K A]
  {n ν : ℕ}

/-- No gonosomal `K`-algebra is anticommutative (`¬ ∀ x y : A, x * y + y * x = 0`). -/
theorem IsGonosomalAlgebra.not_anticommutative (h : IsGonosomalAlgebra K A n ν) :
    ¬ ∀ x y : A, x * y + y * x = 0 := by
  obtain ⟨B⟩ := h
  intro hanti
  let i₀ : Fin n := ⟨0, B.hn⟩
  let p₀ : Fin ν := ⟨0, B.hν⟩
  have h2zero : (2 : K) • (B.female i₀ * B.male p₀) = 0 := by
    have ha := hanti (B.female i₀) (B.male p₀)
    rw [← B.mul_female_male_comm i₀ p₀, ← two_smul K] at ha
    exact ha
  have hzero : B.female i₀ * B.male p₀ = 0 :=
    (smul_eq_zero.mp h2zero).resolve_left (NeZero.ne (2 : K))
  have h1 := congrArg B.weight hzero
  simp at h1

/-- No gonosomal `K`-algebra is a Lie algebra (`x * y + y * x = 0` and Jacobi identity). -/
theorem IsGonosomalAlgebra.not_lie (h : IsGonosomalAlgebra K A n ν) :
    ¬ ((∀ x y : A, x * y + y * x = 0) ∧
      (∀ x y z : A, (x * y) * z + (y * z) * x + (z * x) * y = 0)) :=
  fun ⟨hanti, _⟩ ↦ h.not_anticommutative hanti

end AntiComm

section CharNeTwo

variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A] {n ν : ℕ}

/-- No gonosomal `K`-algebra satisfies the operadic Lie variety identities. -/
theorem IsGonosomalAlgebra.not_satisfiesIdentities_lie (h : IsGonosomalAlgebra K A n ν) :
    ¬ FreeNonUnitalNonAssocAlgebra.SatisfiesIdentities
        (FreeNonUnitalNonAssocAlgebra.lieOperadicIdentities K) A := by
  rw [FreeNonUnitalNonAssocAlgebra.satisfiesIdentities_lieOperadicIdentities_iff]
  exact fun ⟨hanti, _⟩ ↦ h.not_anticommutative hanti

/-- No gonosomal `K`-algebra satisfies the Jacobi identity
`(x * y) * z + (y * z) * x + (z * x) * y = 0`. -/
theorem IsGonosomalAlgebra.not_jacobi (h : IsGonosomalAlgebra K A n ν) :
    ¬ ∀ x y z : A, (x * y) * z + (y * z) * x + (z * x) * y = 0 := by
  obtain ⟨B⟩ := h
  intro hjac
  let i₀ : Fin n := ⟨0, B.hn⟩
  let p₀ : Fin ν := ⟨0, B.hν⟩
  have h1_two : (2 : K) • (B.female i₀ * (B.female i₀ * B.male p₀)) = 0 := by
    have hj := hjac (B.female i₀) (B.female i₀) (B.male p₀)
    rw [B.mul_female_female, zero_mul, zero_add, B.comm (B.female i₀ * B.male p₀) (B.female i₀),
      ← B.mul_female_male_comm i₀ p₀, B.comm (B.female i₀ * B.male p₀) (B.female i₀),
      ← two_smul K] at hj
    exact hj
  have h1 : B.female i₀ * (B.female i₀ * B.male p₀) = 0 :=
    (smul_eq_zero.mp h1_two).resolve_left (NeZero.ne (2 : K))
  have h2_two : (2 : K) • ((B.female i₀ * B.male p₀) * B.male p₀) = 0 := by
    have hj := hjac (B.male p₀) (B.male p₀) (B.female i₀)
    rw [B.mul_male_male, zero_mul, zero_add, ← B.mul_female_male_comm i₀ p₀, ← two_smul K] at hj
    exact hj
  have h2 : (B.female i₀ * B.male p₀) * B.male p₀ = 0 :=
    (smul_eq_zero.mp h2_two).resolve_left (NeZero.ne (2 : K))
  exact not_mul_left_mul_female_male_and_right B i₀ p₀ h1 h2

/-- No gonosomal `K`-algebra is fourth-power associative (`(x * x) * (x * x) = x * (x * (x * x))`).
-/
theorem IsGonosomalAlgebra.not_fourthPowerAssociative (h : IsGonosomalAlgebra K A n ν) :
    ¬ IsFourthPowerAssociative A := by
  obtain ⟨B⟩ := h
  intro h4
  have htwo : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hhalf : ∀ (i : Fin n) (p : Fin ν),
      B.femaleWeight (B.female i * B.male p) = (2 : K)⁻¹ ∧
        B.maleWeight (B.female i * B.male p) = (2 : K)⁻¹ := by
    intro i p
    let x := B.female i + B.male p
    let u := B.female i * B.male p
    have hx1 : B.femaleWeight x = 1 := by simp [x]
    have hx2 : B.maleWeight x = 1 := by simp [x]
    have hwx : ∀ w : A, B.weight (x * w) = B.weight w := fun w ↦ by
      rw [B.weight_mul, hx1, hx2, one_mul, one_mul, add_comm, ← B.weight_eq_add]
    have hx_sq : x * x = (2 : K) • u := by
      simp only [x, u, add_mul, mul_add, B.mul_female_female, B.mul_male_male, zero_add, add_zero,
        ← B.mul_female_male_comm i p, two_smul]
    have hlhs : B.weight ((x * x) * (x * x)) =
        8 * B.femaleWeight u * B.maleWeight u := by
      rw [hx_sq, smul_mul_assoc, mul_smul_comm, smul_smul, map_smul, B.weight_mul, smul_eq_mul]
      ring
    have hrhs : B.weight (x * (x * (x * x))) = 2 := by
      rw [hwx, hwx, hwx, B.weight_eq_add, hx1, hx2]
      norm_num
    have heq := congrArg B.weight (h4.sq_mul_sq x)
    rw [hlhs, hrhs] at heq
    have hsum : B.femaleWeight u + B.maleWeight u = 1 := by
      rw [← B.weight_eq_add]
      exact B.weight_mul_female_male i p
    have h2_sq : 2 * (2 * B.femaleWeight u - 1) ^ 2 = 0 := by
      linear_combination 8 * B.femaleWeight u * hsum - heq
    have hdiff_sq : (2 * B.femaleWeight u - 1) ^ 2 = 0 :=
      (mul_eq_zero.mp h2_sq).resolve_left htwo
    have hdiff : 2 * B.femaleWeight u - 1 = 0 := sq_eq_zero_iff.mp hdiff_sq
    have hf : B.femaleWeight u = (2 : K)⁻¹ := by
      apply mul_left_cancel₀ htwo
      rw [mul_inv_cancel₀ htwo]
      linear_combination hdiff
    refine ⟨hf, ?_⟩
    apply mul_left_cancel₀ htwo
    calc 2 * B.maleWeight u
        = 2 * (B.femaleWeight u + B.maleWeight u) - 2 * B.femaleWeight u := by ring
      _ = 2 * 1 - 2 * (2 : K)⁻¹ := by rw [hsum, hf]
      _ = 2 * (2 : K)⁻¹ := by rw [mul_inv_cancel₀ htwo]; ring
  have hprod_eq : ∀ v w : A, B.femaleWeight (v * w) = B.maleWeight (v * w) := fun v w ↦ by
    rw [B.mul_eq_sum v w, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [(hhalf i p).1, (hhalf i p).2]
  let i₀ : Fin n := ⟨0, B.hn⟩
  let p₀ : Fin ν := ⟨0, B.hν⟩
  let y := B.female i₀ - B.male p₀
  let u₀ := B.female i₀ * B.male p₀
  have hy1 : B.femaleWeight y = 1 := by simp [y]
  have hy2 : B.maleWeight y = -1 := by simp [y]
  have hy_sq : y * y = -((2 : K) • u₀) := by
    simp only [y, u₀, sub_mul, mul_sub, B.mul_female_female, B.mul_male_male, zero_sub, sub_zero,
      ← B.mul_female_male_comm i₀ p₀]
    rw [two_smul]
    abel
  have hlhs0 : B.weight ((y * y) * (y * y)) = 2 := by
    rw [hy_sq, neg_mul_neg, smul_mul_assoc, mul_smul_comm, smul_smul, map_smul, B.weight_mul,
      (hhalf i₀ p₀).1, (hhalf i₀ p₀).2, smul_eq_mul]
    field_simp [htwo]
    ring
  have hy3_wt : B.weight (y * (y * y)) = 0 := by
    rw [B.weight_mul, hy1, hy2, hprod_eq y y]
    ring
  have hy3_f : B.femaleWeight (y * (y * y)) = 0 := by
    have hsum3 : B.femaleWeight (y * (y * y)) + B.maleWeight (y * (y * y)) = 0 := by
      rwa [← B.weight_eq_add]
    rw [← hprod_eq y (y * y), ← two_smul K] at hsum3
    exact (smul_eq_zero.mp hsum3).resolve_left htwo
  have hy3_m : B.maleWeight (y * (y * y)) = 0 := by
    rw [← hprod_eq y (y * y), hy3_f]
  have hrhs0 : B.weight (y * (y * (y * y))) = 0 := by
    rw [B.weight_mul, hy3_f, hy3_m, mul_zero, mul_zero, add_zero]
  have hcontra := congrArg B.weight (h4.sq_mul_sq y)
  rw [hlhs0, hrhs0] at hcontra
  exact htwo hcontra

/-- No gonosomal `K`-algebra is power-associative. -/
theorem IsGonosomalAlgebra.not_powerAssociative (h : IsGonosomalAlgebra K A n ν) :
    ¬ IsPowerAssociative A :=
  fun hpa ↦ h.not_fourthPowerAssociative hpa.toIsFourthPowerAssociative

/-- No gonosomal `K`-algebra is alternative. -/
theorem IsGonosomalAlgebra.not_alternative (h : IsGonosomalAlgebra K A n ν) :
    ¬ IsAlternative A :=
  fun _ ↦ h.not_powerAssociative inferInstance

/-- No gonosomal `K`-algebra is a Jordan algebra (`IsJordan A`). -/
theorem IsGonosomalAlgebra.not_jordan (h : IsGonosomalAlgebra K A n ν) :
    ¬ IsJordan A := by
  intro hjord
  let instComm : NonUnitalNonAssocCommRing A :=
    { (inferInstance : NonUnitalNonAssocRing A) with mul_comm := h.mul_comm }
  let instCJ : @IsCommJordan A instComm.toCommMagma :=
    @IsCommJordan.mk A instComm.toCommMagma hjord.lmul_comm_rmul_rmul
  let instInv2 : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne (2 : K))
  have hpa : IsPowerAssociative A :=
    @CommJordan.isPowerAssociative K A _ instComm _ _ instCJ instInv2
  exact h.not_powerAssociative hpa

/-- Combined disjointness theorem: every gonosomal `K`-algebra over a field of characteristic
`≠ 2` is not associative, not Lie, not power-associative, not Jordan, and not alternative. -/
theorem IsGonosomalAlgebra.disjoint_classical_classes (h : IsGonosomalAlgebra K A n ν) :
    (¬ ∀ x y z : A, x * (y * z) = (x * y) * z) ∧
      ¬ ((∀ x y : A, x * y + y * x = 0) ∧
        (∀ x y z : A, (x * y) * z + (y * z) * x + (z * x) * y = 0)) ∧
      ¬ IsPowerAssociative A ∧
      ¬ IsJordan A ∧
      ¬ IsAlternative A :=
  ⟨h.not_associative, h.not_lie, h.not_powerAssociative, h.not_jordan, h.not_alternative⟩

end CharNeTwo

end Disjointness

end Papers.arxiv_2304_01540

end
