module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Mouloua, Mustapha Najmeddine,
   Maria Isabel Garcia-Planas, Hassan Ouazzou, "Monomial codes under linear algebra point of
   view", arXiv:2304.00398 (v1), https://arxiv.org/abs/2304.00398. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.End.Cyclic
public import Papers.arxiv_2304_00398.MonomialCodes

import PaperLib.LinearAlgebra.Charpoly.Cyclic

/-!
# Characteristic Subspaces, Hyperinvariant Subspaces, and Monomial Codes

Formalizes Section 3 of E. M. Mouloua, M. Najmeddine, M. I. Garcia-Planas, and H. Ouazzou,
"Monomial codes under linear algebra point of view" (`arXiv:2304.00398v1`):

1. Characteristic subspaces (`IsCharacteristicSubspace`) and hyperinvariant subspaces
   (`IsHyperinvariantSubspace`) of a linear endomorphism `A : Module.End R M`, along with the
   invariance properties of images `X(F)` and conjugations `S⁻¹ F` under commuting maps.
2. Explicit description of the centralizer of the companion simple monomial matrix `A_a` as
   polynomials `∑ k < n, y_k A_a^k` (and the Toeplitz-type matrix formula) and centralizers of
   similar matrices `T A_a T⁻¹`.
3. Hyperinvariance (and characteristicity) of Krylov subspaces `krylovSubmodule` for cyclic
   endomorphisms, companion simple monomial matrices, and simple monomial matrices, as well as
   eigenspaces `eigenspace A μ` and polynomial kernels `ker(p(A))`.
4. Equivalence between monomial codes `IsMonomialCode a C` and characteristic (and
   hyperinvariant) subspaces of `simpleMonomialLin a`.

## Main declarations

* `Papers.arxiv_2304_00398.IsCharacteristicSubspace`,
  `Papers.arxiv_2304_00398.IsHyperinvariantSubspace`,
  `Papers.arxiv_2304_00398.IsHyperinvariantSubspace.isCharacteristicSubspace`,
  `Papers.arxiv_2304_00398.mem_invtSubmodule_map_of_commute`,
  `Papers.arxiv_2304_00398.map_inv_mem_invtSubmodule_conj_iff`.
* `Papers.arxiv_2304_00398.centralizer_toLin'_companionSimpleMonomial`,
  `Papers.arxiv_2304_00398.mem_centralizer_companionSimpleMonomial_iff`,
  `Papers.arxiv_2304_00398.mem_centralizer_companionSimpleMonomial_iff_rev`,
  `Papers.arxiv_2304_00398.companionCentralizerSum_apply`,
  `Papers.arxiv_2304_00398.mem_centralizer_conj_iff`.
* `Papers.arxiv_2304_00398.krylovSubmodule_eq_span_fin`,
  `Papers.arxiv_2304_00398.isHyperinvariantSubspace_krylovSubmodule_companionSimpleMonomial`,
  `Papers.arxiv_2304_00398.isHyperinvariantSubspace_krylovSubmodule_simpleMonomialLin`,
  `Papers.arxiv_2304_00398.isHyperinvariantSubspace_eigenspace`,
  `Papers.arxiv_2304_00398.isHyperinvariantSubspace_ker_aeval`.
* `Papers.arxiv_2304_00398.isMonomialCode_iff_isCharacteristicSubspace`,
  `Papers.arxiv_2304_00398.isMonomialCode_iff_isHyperinvariantSubspace`.

## Source correspondence

* `Manuscript.tex` (`arXiv:2304.00398v1`), Section 3:
  * Definitions (L485-487): `IsCharacteristicSubspace`, `IsHyperinvariantSubspace`.
  * Remark (L489-495): `mem_invtSubmodule_map_of_commute`, `map_inv_mem_invtSubmodule_conj_iff`.
  * Proposition (centralizer of `A_a` and `T A_a T⁻¹`, L503-527):
    `centralizer_toLin'_companionSimpleMonomial`,
    `mem_centralizer_companionSimpleMonomial_iff`,
    `mem_centralizer_companionSimpleMonomial_iff_rev`,
    `companionCentralizerSum_apply`, `mem_centralizer_conj_iff`.
  * Krylov bound & Corollaries 1-2 (L529-546): `krylovSubmodule_eq_span_fin`,
    `isHyperinvariantSubspace_krylovSubmodule_companionSimpleMonomial`,
    `isHyperinvariantSubspace_krylovSubmodule_simpleMonomialLin`.
  * Proposition (eigenspaces & polynomial kernels, L547-557):
    `isHyperinvariantSubspace_eigenspace`, `isHyperinvariantSubspace_ker_aeval`.
  * Theorem 3 (L559-560): `isMonomialCode_iff_isCharacteristicSubspace`,
    `isMonomialCode_iff_isHyperinvariantSubspace`.
-/

public section

open Matrix PaperLib Polynomial Finset

namespace Papers.arxiv_2304_00398

/-! ### Characteristic and hyperinvariant subspaces -/

section SubspaceDefs

/-- A submodule `W` is a **characteristic subspace** of `A : Module.End R M` if it is
`A`-invariant and invariant under every automorphism `X : M ≃ₗ[R] M` commuting with `A`. -/
def IsCharacteristicSubspace {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (A : Module.End R M) (W : Submodule R M) : Prop :=
  W ∈ A.invtSubmodule ∧
    ∀ X : M ≃ₗ[R] M,
      Commute (X : Module.End R M) A → W ∈ Module.End.invtSubmodule (X : Module.End R M)

/-- Defining equation for `IsCharacteristicSubspace`. -/
theorem isCharacteristicSubspace_def {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (A : Module.End R M) (W : Submodule R M) :
    IsCharacteristicSubspace A W =
      (W ∈ A.invtSubmodule ∧
        ∀ X : M ≃ₗ[R] M,
          Commute (X : Module.End R M) A → W ∈ Module.End.invtSubmodule (X : Module.End R M)) :=
  by rfl

/-- Unfolding `IsCharacteristicSubspace`. -/
@[simp, grind =]
theorem isCharacteristicSubspace_iff {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {A : Module.End R M} {W : Submodule R M} :
    IsCharacteristicSubspace A W ↔
      W ∈ A.invtSubmodule ∧
        ∀ X : M ≃ₗ[R] M,
          Commute (X : Module.End R M) A → W ∈ Module.End.invtSubmodule (X : Module.End R M) :=
  Iff.rfl

/-- Every characteristic subspace of `A` is `A`-invariant. -/
theorem IsCharacteristicSubspace.mem_invtSubmodule {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {A : Module.End R M} {W : Submodule R M} (hW : IsCharacteristicSubspace A W) :
    W ∈ A.invtSubmodule :=
  hW.1

/-- An automorphism `X` commutes with `A` iff `X.symm` commutes with `A`. -/
private lemma commute_symm_iff {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (X : M ≃ₗ[R] M) (A : Module.End R M) :
    Commute (X.symm : Module.End R M) A ↔ Commute (X : Module.End R M) A := by
  constructor <;> intro h
  · have heq := congrArg (fun f ↦ (X : Module.End R M) ∘ₗ f ∘ₗ (X : Module.End R M)) h.eq
    refine LinearMap.ext fun v ↦ ?_
    simpa [LinearMap.comp_apply] using congrArg (fun f : Module.End R M ↦ f v) heq.symm
  · have heq :=
      congrArg (fun f ↦ (X.symm : Module.End R M) ∘ₗ f ∘ₗ (X.symm : Module.End R M)) h.eq
    refine LinearMap.ext fun v ↦ ?_
    simpa [LinearMap.comp_apply] using congrArg (fun f : Module.End R M ↦ f v) heq.symm

/-- A characteristic subspace is fixed setwise (`W.map X = W`) by every automorphism commuting
with `A`. -/
theorem isCharacteristicSubspace_iff_map_eq {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {A : Module.End R M} {W : Submodule R M} :
    IsCharacteristicSubspace A W ↔
      W ∈ A.invtSubmodule ∧
        ∀ X : M ≃ₗ[R] M, Commute (X : Module.End R M) A → W.map (X : Module.End R M) = W := by
  rw [isCharacteristicSubspace_iff]
  refine and_congr_right fun _ ↦ ⟨fun h X hcomm ↦ ?_, fun h X hcomm ↦ ?_⟩
  · refine le_antisymm
      ((Module.End.mem_invtSubmodule_iff_map_le (X : Module.End R M)).mp (h X hcomm)) ?_
    have hsymm := (Module.End.mem_invtSubmodule_iff_map_le (X.symm : Module.End R M)).mp
      (h X.symm ((commute_symm_iff X A).mpr hcomm))
    intro w hw
    have hw_symm : X.symm w ∈ W := hsymm ⟨w, hw, rfl⟩
    exact ⟨X.symm w, hw_symm, X.apply_symm_apply w⟩
  · rw [Module.End.mem_invtSubmodule_iff_map_le, h X hcomm]

/-- A submodule `W` is a **hyperinvariant subspace** of `A : Module.End R M` if it is invariant
under every linear endomorphism `X : Module.End R M` commuting with `A`. -/
def IsHyperinvariantSubspace {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (A : Module.End R M) (W : Submodule R M) : Prop :=
  ∀ X : Module.End R M, Commute X A → W ∈ X.invtSubmodule

/-- Defining equation for `IsHyperinvariantSubspace`. -/
theorem isHyperinvariantSubspace_def {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (A : Module.End R M) (W : Submodule R M) :
    IsHyperinvariantSubspace A W = ∀ X : Module.End R M, Commute X A → W ∈ X.invtSubmodule := by
  rfl

/-- Unfolding `IsHyperinvariantSubspace`. -/
@[simp, grind =]
theorem isHyperinvariantSubspace_iff {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {A : Module.End R M} {W : Submodule R M} :
    IsHyperinvariantSubspace A W ↔ ∀ X : Module.End R M, Commute X A → W ∈ X.invtSubmodule :=
  Iff.rfl

/-- Every hyperinvariant subspace of `A` is `A`-invariant. -/
theorem IsHyperinvariantSubspace.mem_invtSubmodule {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {A : Module.End R M} {W : Submodule R M} (hW : IsHyperinvariantSubspace A W) :
    W ∈ A.invtSubmodule :=
  hW A rfl

/-- Every hyperinvariant subspace is characteristic. -/
theorem IsHyperinvariantSubspace.isCharacteristicSubspace {R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] {A : Module.End R M} {W : Submodule R M}
    (hW : IsHyperinvariantSubspace A W) :
    IsCharacteristicSubspace A W :=
  ⟨hW.mem_invtSubmodule, fun X hX ↦ hW (X : Module.End R M) hX⟩

/-- Characterization of hyperinvariant subspaces via `Subalgebra.centralizer`. -/
theorem isHyperinvariantSubspace_iff_mem_centralizer {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] {A : Module.End R M} {W : Submodule R M} :
    IsHyperinvariantSubspace A W ↔
      ∀ X ∈ Subalgebra.centralizer R ({A} : Set (Module.End R M)), W ∈ X.invtSubmodule := by
  simp only [isHyperinvariantSubspace_iff, Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff,
    forall_eq]
  refine ⟨fun h X hAX ↦ h X hAX.symm, fun h X hXA ↦ h X hXA.symm⟩

end SubspaceDefs

/-! ### Invariance remarks under commuting maps and similarity -/

section Remarks

/-- If `F` is `A`-invariant and `X` commutes with `A`, then `F.map X` is `A`-invariant. -/
theorem mem_invtSubmodule_map_of_commute {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {A X : Module.End R M} {F : Submodule R M} (hF : F ∈ A.invtSubmodule)
    (hXA : Commute X A) :
    F.map X ∈ A.invtSubmodule := by
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem] at hF ⊢
  rintro _ ⟨v, hv, rfl⟩
  have hcomm : A (X v) = X (A v) := congrArg (fun f : Module.End R M ↦ f v) hXA.symm.eq
  rw [hcomm]
  exact ⟨A v, hF v hv, rfl⟩

/-- Matrix form: if `F` is `A`-invariant and `A * X = X * A`, then `F.map (toLin' X)` is
`A`-invariant. -/
theorem mem_invtSubmodule_toLin'_map_of_commute {R : Type*} [CommRing R] {n : ℕ}
    {A X : Matrix (Fin n) (Fin n) R} {F : Submodule R (Fin n → R)}
    (hF : F ∈ Module.End.invtSubmodule (Matrix.toLin' A)) (hAX : A * X = X * A) :
    F.map (Matrix.toLin' X) ∈ Module.End.invtSubmodule (Matrix.toLin' A) := by
  refine mem_invtSubmodule_map_of_commute hF ?_
  change Matrix.toLin' X ∘ₗ Matrix.toLin' A = Matrix.toLin' A ∘ₗ Matrix.toLin' X
  rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hAX]

/-- Invariance under similarity: if `A = S * J * S⁻¹` with `IsUnit S.det`, then `U` is
`A`-invariant iff `U.map (Matrix.toLin' S⁻¹)` is `J`-invariant. -/
theorem map_inv_mem_invtSubmodule_conj_iff {F : Type*} [Field F] {n : ℕ}
    {A S J : Matrix (Fin n) (Fin n) F} (hS : IsUnit S.det) (hA : A = S * J * S⁻¹)
    (U : Submodule F (Fin n → F)) :
    U ∈ Module.End.invtSubmodule (Matrix.toLin' A) ↔
      U.map (Matrix.toLin' S⁻¹) ∈ Module.End.invtSubmodule (Matrix.toLin' J) := by
  have hinv := (Matrix.isUnit_iff_isUnit_det S).mpr hS
  let _ : Invertible S := hinv.invertible
  let e : (Fin n → F) ≃ₗ[F] (Fin n → F) :=
    { toFun := Matrix.toLin' S⁻¹
      invFun := Matrix.toLin' S
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun v ↦ by
        rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, Matrix.mul_inv_of_invertible,
          Matrix.toLin'_one, LinearMap.id_apply]
      right_inv := fun v ↦ by
        rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, Matrix.inv_mul_of_invertible,
          Matrix.toLin'_one, LinearMap.id_apply] }
  have hconj : e.conj (Matrix.toLin' A) = Matrix.toLin' J := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    rw [LinearEquiv.conj_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    change (Matrix.toLin' S⁻¹ (Matrix.toLin' A (Matrix.toLin' S v))) i = Matrix.toLin' J v i
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.toLin'_mul,
      ← Matrix.toLin'_mul, hA, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.inv_mul_of_invertible,
      Matrix.mul_one, ← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
  rw [← hconj]
  exact (LinearEquiv.map_mem_invtSubmodule_conj_iff (e := e) (f := Matrix.toLin' A)).symm

end Remarks

/-! ### Centralizer of `A_a` and conjugated matrices -/

section Centralizer

/-- For `n ≥ 1`, `Matrix.toLin' (companionSimpleMonomial n a)` is a cyclic endomorphism over any
commutative ring. -/
theorem isCyclicEnd_companionSimpleMonomial {R : Type*} [CommRing R] {n : ℕ} [NeZero n] (a : R) :
    Module.End.IsCyclicEnd (Matrix.toLin' (companionSimpleMonomial n a)) := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ d =>
    rw [companionSimpleMonomial_def]
    exact (Module.End.isCyclicVector_toLin'_companion d _).isCyclicEnd

/-- Operator centralizer of `companionSimpleMonomial n a` equals the polynomial subalgebra
generated by it. -/
theorem centralizer_toLin'_companionSimpleMonomial {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (a : R) :
    Subalgebra.centralizer R ({Matrix.toLin' (companionSimpleMonomial n a)} :
        Set (Module.End R (Fin n → R))) =
      Algebra.adjoin R ({Matrix.toLin' (companionSimpleMonomial n a)} :
        Set (Module.End R (Fin n → R))) :=
  (isCyclicEnd_companionSimpleMonomial (n := n) a).centralizer_eq_adjoin

/-- Characteristic polynomial of `companionSimpleMonomial n a` equals `X ^ n - C a`. -/
theorem charpoly_companionSimpleMonomial {R : Type*} [CommRing R] {n : ℕ} [NeZero n] (a : R) :
    (companionSimpleMonomial n a).charpoly = X ^ n - C a := by
  rcases subsingleton_or_nontrivial R with hsub | _
  · exact Subsingleton.elim _ _
  · rw [companionSimpleMonomial_def]
    exact Matrix.charpoly_companion (monic_X_pow_sub_C a (NeZero.ne n))
      (degree_X_pow_sub_C (NeZero.pos n) a)

/-- Matrix centralizer of `companionSimpleMonomial n a` over a field `F`: a matrix `X` commutes
with `companionSimpleMonomial n a` iff
`X = ∑ k : Fin n, y k • (companionSimpleMonomial n a) ^ k.1`. -/
theorem mem_centralizer_companionSimpleMonomial_iff {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (a : F) (Xmat : Matrix (Fin n) (Fin n) F) :
    Xmat ∈ Subalgebra.centralizer F
        ({companionSimpleMonomial n a} : Set (Matrix (Fin n) (Fin n) F)) ↔
      ∃ y : Fin n → F, Xmat = ∑ k : Fin n, y k • companionSimpleMonomial n a ^ (k : ℕ) := by
  constructor
  · intro hX
    rw [Subalgebra.mem_centralizer_iff] at hX
    have hcomm := hX (companionSimpleMonomial n a) rfl
    have hlin : Matrix.toLin' Xmat ∈
        Subalgebra.centralizer F ({Matrix.toLin' (companionSimpleMonomial n a)} :
          Set (Module.End F (Fin n → F))) := by
      rw [Subalgebra.mem_centralizer_iff]
      intro g hg
      rcases Set.mem_singleton_iff.mp hg with rfl
      change Matrix.toLin' (companionSimpleMonomial n a) ∘ₗ Matrix.toLin' Xmat =
        Matrix.toLin' Xmat ∘ₗ Matrix.toLin' (companionSimpleMonomial n a)
      rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hcomm]
    rw [centralizer_toLin'_companionSimpleMonomial, Algebra.adjoin_singleton_eq_range_aeval] at hlin
    obtain ⟨p, hp⟩ := hlin
    change aeval (Matrix.toLin' (companionSimpleMonomial n a)) p = Matrix.toLin' Xmat at hp
    let m : F[X] := (X : F[X]) ^ n - C a
    have hm_mon : m.Monic := monic_X_pow_sub_C a (NeZero.ne n)
    have hm_deg : m.natDegree = n := Polynomial.natDegree_X_pow_sub_C a
    let r : F[X] := p %ₘ m
    have hr_deg : r.degree < (n : WithBot ℕ) := by
      rw [← hm_deg, ← Polynomial.degree_eq_natDegree hm_mon.ne_zero]
      exact Polynomial.degree_modByMonic_lt p hm_mon
    have hp_mod : aeval (Matrix.toLin' (companionSimpleMonomial n a)) p =
        aeval (Matrix.toLin' (companionSimpleMonomial n a)) r := by
      have hdiv := Polynomial.modByMonic_add_div p m
      have hsub : p = r + m * (p /ₘ m) := by simpa [r, add_comm] using hdiv.symm
      conv_lhs => rw [hsub, map_add, map_mul]
      have hm_lin : aeval (Matrix.toLin' (companionSimpleMonomial n a)) m = 0 := by
        have hch : aeval (Matrix.toLin' (companionSimpleMonomial n a))
            (Matrix.toLin' (companionSimpleMonomial n a)).charpoly = 0 :=
          LinearMap.aeval_self_charpoly _
        rwa [Matrix.charpoly_toLin', charpoly_companionSimpleMonomial] at hch
      rw [hm_lin, zero_mul, add_zero]
    have hr_lt : r.natDegree < n := by
      by_cases hr0 : r = 0
      · rw [hr0, Polynomial.natDegree_zero]
        exact NeZero.pos n
      · exact (Polynomial.natDegree_lt_iff_degree_lt hr0).mpr hr_deg
    have hr_as : r = ∑ k ∈ Finset.range n, C (r.coeff k) * (X : F[X]) ^ k := by
      conv_lhs => rw [Polynomial.as_sum_range' r n hr_lt]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.C_mul_X_pow_eq_monomial]
    have hr_sum : r = ∑ k : Fin n, C (r.coeff k.1) * (X : F[X]) ^ (k : ℕ) := by
      conv_lhs => rw [hr_as]
      exact (Fin.sum_univ_eq_sum_range _ n).symm
    have htoLin_eq : Matrix.toLin' Xmat =
        Matrix.toLin' (∑ k : Fin n, r.coeff k.1 • companionSimpleMonomial n a ^ (k : ℕ)) := by
      rw [← hp, hp_mod]
      conv_lhs => rw [hr_sum]
      simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, map_smul, Matrix.toLin'_pow]
    refine ⟨fun k ↦ r.coeff k.1, ?_⟩
    rw [← LinearMap.toMatrix'_toLin' Xmat, htoLin_eq, LinearMap.toMatrix'_toLin']
  · rintro ⟨y, rfl⟩
    rw [Subalgebra.mem_centralizer_iff]
    intro B hB
    rcases Set.mem_singleton_iff.mp hB with rfl
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← pow_succ', ← pow_succ]

private lemma companionSimpleMonomial_pow_apply {R : Type*} [CommRing R] {n : ℕ}
    (a : R) (k : ℕ) (hk : k < n) (i j : Fin n) :
    (companionSimpleMonomial n a ^ k) i j =
      if (j : ℕ) + k < n then (if (i : ℕ) = (j : ℕ) + k then 1 else 0)
      else if (i : ℕ) + n = (j : ℕ) + k then a else 0 := by
  induction k generalizing i j with
  | zero =>
    simp only [add_zero, j.2, ↓reduceIte, pow_zero, Matrix.one_apply, Fin.ext_iff]
  | succ k ih =>
    have hk_lt : k < n := Nat.lt_of_succ_lt hk
    rw [pow_succ', Matrix.mul_apply]
    have hcomp_row : ∀ r : Fin n,
        companionSimpleMonomial n a i r =
          (if r.1 + 1 < n then (if i.1 = r.1 + 1 then 1 else 0)
           else if i.1 = 0 then a else 0) := fun r ↦ companionSimpleMonomial_apply a i r
    simp_rw [hcomp_row]
    by_cases hjk : (j : ℕ) + k < n
    · let r₀ : Fin n := ⟨(j : ℕ) + k, hjk⟩
      rw [Finset.sum_eq_single r₀]
      · have hr_eq : (r₀ : ℕ) = (j : ℕ) + k := rfl
        have hr_pow : (companionSimpleMonomial n a ^ k) r₀ j = 1 := by
          rw [ih hk_lt r₀ j, ite_eq_left hjk, ite_eq_left hr_eq]
        rw [hr_pow, mul_one]
        by_cases hjk1 : (j : ℕ) + (k + 1) < n
        · have hr1 : r₀.1 + 1 < n := by dsimp [r₀]; omega
          rw [ite_eq_left hr1, ite_eq_left hjk1, hr_eq, add_assoc]
        · have hr1 : ¬ (r₀.1 + 1 < n) := by dsimp [r₀]; omega
          have hr_last : r₀.1 = n - 1 := by dsimp [r₀]; omega
          rw [ite_eq_right hr1, ite_eq_right hjk1]
          have hadd_eq : (i : ℕ) + n = (j : ℕ) + (k + 1) ↔ (i : ℕ) = 0 := by
            dsimp [r₀] at hr_last; omega
          by_cases hi0 : (i : ℕ) = 0
          · rw [ite_eq_left hi0, ite_eq_left (hadd_eq.mpr hi0)]
          · rw [ite_eq_right hi0, ite_eq_right (mt hadd_eq.mp hi0)]
      · intro r _ hr
        rw [ih hk_lt r j, ite_eq_left hjk, ite_eq_right (fun h ↦ hr (Fin.ext h)), mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · have hjk_lt_2n : (j : ℕ) + k < 2 * n := by have := j.2; omega
      let r₀ : Fin n := ⟨(j : ℕ) + k - n, by omega⟩
      rw [Finset.sum_eq_single r₀]
      · have hr_pow : (companionSimpleMonomial n a ^ k) r₀ j = a := by
          rw [ih hk_lt r₀ j, ite_eq_right hjk, ite_eq_left (by dsimp [r₀]; omega)]
        have hjk1 : ¬ ((j : ℕ) + (k + 1) < n) := by omega
        have hr1 : r₀.1 + 1 < n := by dsimp [r₀]; omega
        rw [hr_pow, ite_eq_left hr1, ite_eq_right hjk1]
        have hiff : (i : ℕ) = r₀.1 + 1 ↔ (i : ℕ) + n = (j : ℕ) + (k + 1) := by
          dsimp [r₀]; omega
        by_cases hi : (i : ℕ) = r₀.1 + 1
        · rw [ite_eq_left hi, one_mul, ite_eq_left (hiff.mp hi)]
        · rw [ite_eq_right hi, zero_mul, ite_eq_right (mt hiff.mpr hi)]
      · intro r _ hr
        rw [ih hk_lt r j, ite_eq_right hjk]
        have hne : (r : ℕ) + n ≠ (j : ℕ) + k := fun h ↦
          hr (Fin.ext (by dsimp [r₀]; omega))
        rw [ite_eq_right hne, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem

/-- Explicit Toeplitz-type entry formula for the companion centralizer element
`x_{n-1} I + x_{n-2} A_a + ⋯ + x_0 A_a^{n-1}`. -/
theorem companionCentralizerSum_apply {R : Type*} [CommRing R] {n : ℕ} (a : R)
    (x : Fin n → R) (i j : Fin n) :
    (∑ k : Fin n,
        x ⟨n - 1 - (k : ℕ), by have := k.2; omega⟩ • companionSimpleMonomial n a ^ (k : ℕ))
        i j =
      if (j : ℕ) ≤ (i : ℕ) then x ⟨n - 1 - ((i : ℕ) - (j : ℕ)), by have := i.2; omega⟩
      else a * x ⟨(j : ℕ) - (i : ℕ) - 1, by have := j.2; omega⟩ := by
  rw [Matrix.sum_apply]
  simp_rw [Matrix.smul_apply, smul_eq_mul]
  have hpow : ∀ k : Fin n,
      x ⟨n - 1 - (k : ℕ), by have := k.2; omega⟩ * (companionSimpleMonomial n a ^ (k : ℕ)) i j =
        x ⟨n - 1 - (k : ℕ), by have := k.2; omega⟩ *
          (if (j : ℕ) + (k : ℕ) < n then (if (i : ℕ) = (j : ℕ) + (k : ℕ) then 1 else 0)
           else if (i : ℕ) + n = (j : ℕ) + (k : ℕ) then a else 0) := fun k ↦ by
    rw [companionSimpleMonomial_pow_apply a k.1 k.2 i j]
  simp_rw [hpow]
  by_cases hij : (j : ℕ) ≤ (i : ℕ)
  · rw [ite_eq_left hij]
    let k₀ : Fin n := ⟨(i : ℕ) - (j : ℕ), by have := i.2; omega⟩
    rw [Finset.sum_eq_single k₀]
    · have hk_lt : (j : ℕ) + (k₀ : ℕ) < n := by dsimp [k₀]; have := i.2; omega
      have heq : (i : ℕ) = (j : ℕ) + (k₀ : ℕ) := by dsimp [k₀]; omega
      rw [ite_eq_left hk_lt, ite_eq_left heq, mul_one]
    · intro k _ hk
      by_cases hjk : (j : ℕ) + (k : ℕ) < n
      · have hne : (i : ℕ) ≠ (j : ℕ) + (k : ℕ) := fun h ↦ hk (Fin.ext (by dsimp [k₀]; omega))
        rw [ite_eq_left hjk, ite_eq_right hne, mul_zero]
      · have hne : (i : ℕ) + n ≠ (j : ℕ) + (k : ℕ) := by have := k.2; omega
        rw [ite_eq_right hjk, ite_eq_right hne, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right hij]
    let k₀ : Fin n := ⟨n + (i : ℕ) - (j : ℕ), by have := j.2; omega⟩
    rw [Finset.sum_eq_single k₀]
    · have hk_not_lt : ¬ ((j : ℕ) + (k₀ : ℕ) < n) := by dsimp [k₀]; omega
      have heq : (i : ℕ) + n = (j : ℕ) + (k₀ : ℕ) := by dsimp [k₀]; omega
      rw [ite_eq_right hk_not_lt, ite_eq_left heq, mul_comm]
      congr 1
      refine congrArg x (Fin.ext ?_)
      dsimp [k₀]
      have := j.2
      omega
    · intro k _ hk
      by_cases hjk : (j : ℕ) + (k : ℕ) < n
      · have hne : (i : ℕ) ≠ (j : ℕ) + (k : ℕ) := by omega
        rw [ite_eq_left hjk, ite_eq_right hne, mul_zero]
      · have hne : (i : ℕ) + n ≠ (j : ℕ) + (k : ℕ) := fun h ↦ hk (Fin.ext (by dsimp [k₀]; omega))
        rw [ite_eq_right hjk, ite_eq_right hne, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- Reversed-index polynomial characterization of the centralizer of `companionSimpleMonomial n a`,
matching the Toeplitz sum `x_{n-1} I + x_{n-2} A_a + ⋯ + x_0 A_a^{n-1}`. -/
theorem mem_centralizer_companionSimpleMonomial_iff_rev {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (a : F) (Xmat : Matrix (Fin n) (Fin n) F) :
    Xmat ∈ Subalgebra.centralizer F
        ({companionSimpleMonomial n a} : Set (Matrix (Fin n) (Fin n) F)) ↔
      ∃ x : Fin n → F,
        Xmat = ∑ k : Fin n,
          x ⟨n - 1 - (k : ℕ), by have := k.2; omega⟩ •
            companionSimpleMonomial n a ^ (k : ℕ) := by
  rw [mem_centralizer_companionSimpleMonomial_iff]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨fun k ↦ y ⟨n - 1 - (k : ℕ), by have := k.2; omega⟩, ?_⟩
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2
    exact Fin.ext (by dsimp; have := k.2; omega)
  · rintro ⟨x, rfl⟩
    exact ⟨fun k ↦ x ⟨n - 1 - (k : ℕ), by have := k.2; omega⟩, rfl⟩

/-- Conjugation of centralizer: if `Abar = T * B * T⁻¹` with `IsUnit T.det`, then
`Y ∈ C(Abar)` iff `Y = T * X * T⁻¹` for some `X ∈ C(B)`. -/
theorem mem_centralizer_conj_iff {F : Type*} [Field F] {n : ℕ}
    {Abar T B Y : Matrix (Fin n) (Fin n) F} (hT : IsUnit T.det) (hA : Abar = T * B * T⁻¹) :
    Y ∈ Subalgebra.centralizer F ({Abar} : Set (Matrix (Fin n) (Fin n) F)) ↔
      ∃ X ∈ Subalgebra.centralizer F ({B} : Set (Matrix (Fin n) (Fin n) F)),
        Y = T * X * T⁻¹ := by
  have hinv := (Matrix.isUnit_iff_isUnit_det T).mpr hT
  let _ : Invertible T := hinv.invertible
  simp only [Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  constructor
  · intro hcomm
    refine ⟨T⁻¹ * Y * T, ?_, ?_⟩
    · calc
        B * (T⁻¹ * Y * T) = (T⁻¹ * Abar * T) * (T⁻¹ * Y * T) := by
          rw [hA]
          simp only [Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one,
            Matrix.inv_mul_cancel_left_of_invertible]
        _ = T⁻¹ * (Abar * Y) * T := by
          simp only [Matrix.mul_assoc, Matrix.mul_inv_cancel_left_of_invertible]
        _ = T⁻¹ * (Y * Abar) * T := by rw [hcomm]
        _ = (T⁻¹ * Y * T) * (T⁻¹ * Abar * T) := by
          simp only [Matrix.mul_assoc, Matrix.mul_inv_cancel_left_of_invertible]
        _ = (T⁻¹ * Y * T) * B := by
          rw [hA]
          simp only [Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one,
            Matrix.inv_mul_cancel_left_of_invertible]
    · simp only [Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one,
        Matrix.mul_inv_cancel_left_of_invertible]
  · rintro ⟨X, hX, rfl⟩
    rw [hA]
    calc
      T * B * T⁻¹ * (T * X * T⁻¹) = T * (B * X) * T⁻¹ := by
        simp only [Matrix.mul_assoc, Matrix.inv_mul_cancel_left_of_invertible]
      _ = T * (X * B) * T⁻¹ := by rw [hX]
      _ = T * X * T⁻¹ * (T * B * T⁻¹) := by
        simp only [Matrix.mul_assoc, Matrix.inv_mul_cancel_left_of_invertible]

end Centralizer

/-! ### Krylov subspaces, eigenspaces, polynomial kernels, and equivalence with monomial codes -/

section CharacteristicResults

/-- By Cayley-Hamilton, the Krylov subspace of a matrix endomorphism `Matrix.toLin' A` at `x`
is spanned by `{x, A x, …, A^(n-1) x}`. -/
theorem krylovSubmodule_eq_span_fin {F : Type*} [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (x : Fin n → F) :
    Module.End.krylovSubmodule (Matrix.toLin' A) x =
      Submodule.span F (Set.range fun k : Fin n ↦ ((Matrix.toLin' A) ^ (k : ℕ)) x) := by
  have hch : aeval (Matrix.toLin' A) (Matrix.toLin' A).charpoly x = 0 := by
    rw [LinearMap.aeval_self_charpoly, LinearMap.zero_apply]
  have hmon : (Matrix.toLin' A).charpoly.Monic := LinearMap.charpoly_monic _
  have hdeg : (Matrix.toLin' A).charpoly.natDegree = n := by
    rw [LinearMap.charpoly_natDegree, Module.finrank_fin_fun]
  rw [Module.End.krylovSubmodule_eq_span_fin_of_aeval_eq_zero hmon hch, hdeg]

/-- Every Krylov subspace of a cyclic endomorphism is hyperinvariant (hence characteristic). -/
theorem isHyperinvariantSubspace_krylovSubmodule_of_isCyclicEnd {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {f : Module.End R M} (hf : f.IsCyclicEnd) (x : M) :
    IsHyperinvariantSubspace f (f.krylovSubmodule x) := by
  rw [isHyperinvariantSubspace_iff]
  intro X hXf
  have hmem := hf.commute_iff_mem_adjoin.mp hXf.symm
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, rfl⟩ := hmem
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  intro y hy
  rw [Module.End.mem_krylovSubmodule_iff_exists_aeval] at hy ⊢
  obtain ⟨q, rfl⟩ := hy
  refine ⟨p * q, ?_⟩
  rw [map_mul, mul_apply_eq_comp]
  rfl

/-- Every Krylov subspace of `companionSimpleMonomial n a` (`n ≥ 1`) is hyperinvariant and
characteristic. -/
theorem isHyperinvariantSubspace_krylovSubmodule_companionSimpleMonomial {R : Type*} [CommRing R]
    {n : ℕ} [NeZero n] (a : R) (x : Fin n → R) :
    IsHyperinvariantSubspace (Matrix.toLin' (companionSimpleMonomial n a))
        (Module.End.krylovSubmodule (Matrix.toLin' (companionSimpleMonomial n a)) x) ∧
      IsCharacteristicSubspace (Matrix.toLin' (companionSimpleMonomial n a))
        (Module.End.krylovSubmodule (Matrix.toLin' (companionSimpleMonomial n a)) x) :=
  have hhyp := isHyperinvariantSubspace_krylovSubmodule_of_isCyclicEnd
    (isCyclicEnd_companionSimpleMonomial a) x
  ⟨hhyp, hhyp.isCharacteristicSubspace⟩

/-- Every Krylov subspace of `simpleMonomialLin a` (`n ≥ 1`, `∀ i, a i ≠ 0`) is hyperinvariant
and characteristic. -/
theorem isHyperinvariantSubspace_krylovSubmodule_simpleMonomialLin {F : Type*} [Field F] {n : ℕ}
    [NeZero n] (a : Fin n → F) (ha : ∀ i, a i ≠ 0) (x : Fin n → F) :
    IsHyperinvariantSubspace (simpleMonomialLin a) ((simpleMonomialLin a).krylovSubmodule x) ∧
      IsCharacteristicSubspace (simpleMonomialLin a) ((simpleMonomialLin a).krylovSubmodule x) :=
  have hhyp := isHyperinvariantSubspace_krylovSubmodule_of_isCyclicEnd
    (isCyclicEnd_simpleMonomialLin a ha) x
  ⟨hhyp, hhyp.isCharacteristicSubspace⟩

/-- Every eigenspace `eigenspace A μ` is hyperinvariant (hence characteristic) for `A`. -/
theorem isHyperinvariantSubspace_eigenspace {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (A : Module.End R M) (μ : R) :
    IsHyperinvariantSubspace A (Module.End.eigenspace A μ) ∧
      IsCharacteristicSubspace A (Module.End.eigenspace A μ) := by
  have hhyp : IsHyperinvariantSubspace A (Module.End.eigenspace A μ) := by
    intro X hXA
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    intro v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    have hcomm : A (X v) = X (A v) := congrArg (fun f : Module.End R M ↦ f v) hXA.symm.eq
    rw [hcomm, hv, map_smul]
  exact ⟨hhyp, hhyp.isCharacteristicSubspace⟩

/-- For any polynomial `p : R[X]`, `LinearMap.ker (aeval A p)` is hyperinvariant (hence
characteristic) for `A`. -/
theorem isHyperinvariantSubspace_ker_aeval {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (A : Module.End R M) (p : R[X]) :
    IsHyperinvariantSubspace A (LinearMap.ker (aeval A p)) ∧
      IsCharacteristicSubspace A (LinearMap.ker (aeval A p)) := by
  have hhyp : IsHyperinvariantSubspace A (LinearMap.ker (aeval A p)) := by
    intro X hXA
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have hpow : ∀ k : ℕ, Commute X (A ^ k) := fun k ↦ hXA.pow_right k
    have haeval_comm : ∀ q : R[X], Commute X (aeval A q) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ hq₁ hq₂ =>
        rw [map_add]
        exact hq₁.add_right hq₂
      | monomial k c =>
        simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact (hpow k).smul_right c
    have hcomm : aeval A p (X v) = X (aeval A p v) :=
      congrArg (fun f : Module.End R M ↦ f v) (haeval_comm p).symm.eq
    rw [hcomm, hv, map_zero]
  exact ⟨hhyp, hhyp.isCharacteristicSubspace⟩

/-- For a cyclic endomorphism `f`, `f`-invariant subspaces coincide with hyperinvariant
subspaces. -/
theorem mem_invtSubmodule_iff_isHyperinvariantSubspace_of_isCyclicEnd {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {f : Module.End R M} (hf : f.IsCyclicEnd)
    {W : Submodule R M} :
    W ∈ f.invtSubmodule ↔ IsHyperinvariantSubspace f W := by
  refine ⟨fun hW X hXf ↦ ?_, fun hW ↦ hW.mem_invtSubmodule⟩
  have hmem := hf.commute_iff_mem_adjoin.mp hXf.symm
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, rfl⟩ := hmem
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  intro w hw
  have hpow : ∀ k : ℕ, (f ^ k) w ∈ W := fun k ↦ by
    induction k with
    | zero => simpa using hw
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem f).mp hW _ ih
  have haeval_mem : ∀ q : R[X], aeval f q w ∈ W := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ =>
      rw [map_add, LinearMap.add_apply]
      exact W.add_mem hq₁ hq₂
    | monomial k c =>
      simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        LinearMap.smul_apply]
      exact W.smul_mem c (hpow k)
  exact haeval_mem p

/-- For a cyclic endomorphism `f`, `f`-invariant subspaces coincide with characteristic
subspaces. -/
theorem mem_invtSubmodule_iff_isCharacteristicSubspace_of_isCyclicEnd {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {f : Module.End R M} (hf : f.IsCyclicEnd)
    {W : Submodule R M} :
    W ∈ f.invtSubmodule ↔ IsCharacteristicSubspace f W :=
  ⟨fun hW ↦
      (mem_invtSubmodule_iff_isHyperinvariantSubspace_of_isCyclicEnd hf |>.mp hW)
        |>.isCharacteristicSubspace,
    fun hW ↦ hW.mem_invtSubmodule⟩

/-- A linear code `C` over a field `F` is a monomial code wrt `a` (`∀ i, a i ≠ 0`) if and only
if `C` is a characteristic subspace of `simpleMonomialLin a`. -/
theorem isMonomialCode_iff_isCharacteristicSubspace {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → F) (ha : ∀ i, a i ≠ 0) {C : TauCeti.LinearCode F (Fin n)} :
    IsMonomialCode a C ↔ IsCharacteristicSubspace (simpleMonomialLin a) C := by
  rw [isMonomialCode_iff_mem_invtSubmodule]
  cases n with
  | zero =>
    refine ⟨fun hC ↦ ⟨hC, fun X _ ↦ ?_⟩, fun hC ↦ hC.mem_invtSubmodule⟩
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    intro v _
    have hv : v = 0 := Subsingleton.elim v 0
    rw [hv, map_zero]
    exact C.zero_mem
  | succ m =>
    exact mem_invtSubmodule_iff_isCharacteristicSubspace_of_isCyclicEnd
      (isCyclicEnd_simpleMonomialLin a ha)

/-- A linear code `C` over a field `F` is a monomial code wrt `a` (`∀ i, a i ≠ 0`) if and only
if `C` is a hyperinvariant subspace of `simpleMonomialLin a`. -/
theorem isMonomialCode_iff_isHyperinvariantSubspace {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → F) (ha : ∀ i, a i ≠ 0) {C : TauCeti.LinearCode F (Fin n)} :
    IsMonomialCode a C ↔ IsHyperinvariantSubspace (simpleMonomialLin a) C := by
  rw [isMonomialCode_iff_mem_invtSubmodule]
  cases n with
  | zero =>
    refine ⟨fun hC X _ ↦ ?_, fun hC ↦ hC.mem_invtSubmodule⟩
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    intro v _
    have hv : v = 0 := Subsingleton.elim v 0
    rw [hv, map_zero]
    exact C.zero_mem
  | succ m =>
    exact mem_invtSubmodule_iff_isHyperinvariantSubspace_of_isCyclicEnd
      (isCyclicEnd_simpleMonomialLin a ha)

end CharacteristicResults

end Papers.arxiv_2304_00398
