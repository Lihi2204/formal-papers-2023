module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Labib Haddad, Charles Helou, "Variations on
   a result of Granville about polynomial invariance", arXiv:2303.12523 (v1),
   https://arxiv.org/abs/2303.12523v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.MvPolynomial.Basic
public import TauCeti.Algebra.MvPolynomial.Equiv
public import Papers.arxiv_2303_12523.AffineCyclicInvariants

import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.TFAE

/-!
# Multivariate Polynomial Invariance and Granville's Theorem

This module bridges the univariate polynomial invariance theory over `R[x₁, …, xₙ]` in
`AffineCyclicInvariants` to the multivariate polynomial ring `R[x₁, …, xₙ, z]` via
`MvPolynomial.finSuccEquiv' R (Fin.last n)`, establishing all multivariate results of
Haddad and Helou (`arXiv:2303.12523v1`) as well as Granville's 2004 invariance theorem for
`φ : z ↦ -(x + y + z)` over arbitrary integral domains.

## Main declarations

* `Papers.arxiv_2303_12523.mvEquiv`: the canonical `R`-algebra isomorphism
  `R[x₁, …, xₙ, z] ≃ₐ[R] R[x₁, …, xₙ][Z]`.
* `Papers.arxiv_2303_12523.mvVarTransform`: the `R[x]`-algebra endomorphism `T` sending
  `F(x, z)` to `F(x, p(x, z))`.
* `Papers.arxiv_2303_12523.mvInvariantSubalgebra`,
  `Papers.arxiv_2303_12523.mvProperInvariants`: the invariant subalgebra `B` and proper
  invariants `C = B \ R[x]`.
* `Papers.arxiv_2303_12523.MvIsAlaGranville`,
  `Papers.arxiv_2303_12523.MvIsAdequateOfOrder`, `Papers.arxiv_2303_12523.MvIsAdequate`:
  multivariate affine-involution and adequacy predicates.
* `Papers.arxiv_2303_12523.mem_mvInvariantSubalgebra_iff_exists_poly`,
  `Papers.arxiv_2303_12523.mv_tfae_invariant_conditions`: characterization of `B` as
  `R[x][b]` and equivalence of `C ≠ ∅`, periodicity of `T`, and adequacy of `p`.
* `Papers.arxiv_2303_12523.granville_invariant_iff_exists_comp`,
  `Papers.arxiv_2303_12523.granville_invariantSubalgebra_eq_adjoin`: Granville's theorem that
  polynomials in `R[x, y, z]` invariant under `z ↦ -(x + y + z)` are polynomials in
  `b = z(x + y + z)` over `R[x, y]`.

## Source correspondence

* `main.tex` (`arXiv:2303.12523v1`):
  - Abstract, History, and Section `The variation`: `granvillePoly`, `granvilleGenerator`,
    `granvilleMap`, `granville_invariant_iff_exists_comp`,
    `granville_invariantSubalgebra_eq_adjoin`.
  - Equations (1)–(4), Section 1 (`Preparation`): `mvVarTransform`, `mvInvariantSubalgebra`,
    `mvProperInvariants`, `MvIsAlaGranville`, `mvIterPoly`, `MvIsAdequateOfOrder`,
    `MvIsAdequate`.
  - Section 2 (`Remark`): `mvIterPoly_eq_of_mvIsAdequateOfOrder`,
    `mvIterPoly_period_of_mvIsAdequateOfOrder`,
    `mvVarTransform_iterate_eq_id_of_mvIsAdequateOfOrder`, `pairwise_isRelPrime_mvIterPoly`.
  - Section 3 (`Theorem`), `Lemma 1`: `mvIterPoly_dvd_sub_eval_zero`,
    `mvInvariantGenerator_dvd_sub_eval_zero`, `mem_mvInvariantSubalgebra_iff_exists_comp`,
    `mem_mvInvariantSubalgebra_iff_exists_poly`, `mvInvariantSubalgebra_eq_adjoin`,
    `mvInvariantGeneratorEquiv`.
  - `Lemma 2`, `Lemma 3`, `Lemma 4`, `Complement`: `mvDegZ_mvVarTransform`,
    `mvInvariantSubalgebra_eq_range_rename_of_mvDegZ_ne_one`,
    `mvInvariantGenerator_mem_mvProperInvariants_of_iterate_eq_id`,
    `mvIsAdequate_of_mvProperInvariants_nonempty`, `mv_tfae_invariant_conditions`.
-/

public section

namespace Papers.arxiv_2303_12523

section DefinitionsAndBridges

/-- The canonical `R`-algebra isomorphism viewing `R[x₁, …, xₙ, z]` as univariate polynomials
in `z = X (Fin.last n)` with coefficients in `R[x₁, …, xₙ]`. -/
noncomputable def mvEquiv (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) R ≃ₐ[R] Polynomial (MvPolynomial (Fin n) R) :=
  MvPolynomial.finSuccEquiv' R (Fin.last n)

theorem mvEquiv_def (R : Type*) [CommRing R] (n : ℕ) :
    mvEquiv R n = MvPolynomial.finSuccEquiv' R (Fin.last n) := by
  rfl

@[simp]
theorem mvEquiv_X_last (R : Type*) [CommRing R] (n : ℕ) :
    mvEquiv R n (MvPolynomial.X (Fin.last n)) = Polynomial.X := by
  rw [mvEquiv_def, MvPolynomial.finSuccEquiv'_X_self]

@[simp]
theorem mvEquiv_X_castSucc (R : Type*) [CommRing R] (n : ℕ) (i : Fin n) :
    mvEquiv R n (MvPolynomial.X i.castSucc) = Polynomial.C (MvPolynomial.X i) := by
  have h : i.castSucc = (Fin.last n).succAbove i := (Fin.succAbove_last_apply i).symm
  rw [mvEquiv_def, h, MvPolynomial.finSuccEquiv'_X_succAbove]

theorem mvEquiv_rename_succAbove (R : Type*) [CommRing R] (n : ℕ) (f : MvPolynomial (Fin n) R) :
    mvEquiv R n (MvPolynomial.rename (Fin.last n).succAbove f) = Polynomial.C f := by
  rw [mvEquiv_def, MvPolynomial.finSuccEquiv'_rename_succAbove]

@[simp]
theorem mvEquiv_rename_castSucc (R : Type*) [CommRing R] (n : ℕ) (f : MvPolynomial (Fin n) R) :
    mvEquiv R n (MvPolynomial.rename Fin.castSucc f) = Polynomial.C f := by
  rw [← Fin.succAbove_last, mvEquiv_rename_succAbove]

@[simp]
theorem mvEquiv_symm_X (R : Type*) [CommRing R] (n : ℕ) :
    (mvEquiv R n).symm Polynomial.X = MvPolynomial.X (Fin.last n) := by
  rw [mvEquiv_def, MvPolynomial.finSuccEquiv'_symm_X]

@[simp]
theorem mvEquiv_symm_C (R : Type*) [CommRing R] (n : ℕ) (f : MvPolynomial (Fin n) R) :
    (mvEquiv R n).symm (Polynomial.C f) = MvPolynomial.rename (Fin.last n).succAbove f := by
  rw [mvEquiv_def, MvPolynomial.finSuccEquiv'_symm_C]

theorem mvEquiv_symm_apply (R : Type*) [CommRing R] (n : ℕ)
    (f : Polynomial (MvPolynomial (Fin n) R)) :
    (mvEquiv R n).symm f =
      (f.map (MvPolynomial.rename (Fin.last n).succAbove).toRingHom).eval
        (MvPolynomial.X (Fin.last n)) := by
  rw [mvEquiv_def, MvPolynomial.finSuccEquiv'_symm_apply]

section

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The `R[x]`-algebra endomorphism `T` of `R[x₁, …, xₙ, z]` mapping `F(x, z)` to `F(x, p(x, z))`
(Eq. 1). -/
noncomputable def mvVarTransform (p : MvPolynomial (Fin (n + 1)) R) :
    MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin (n + 1)) R :=
  MvPolynomial.aeval (Fin.snoc (fun i : Fin n ↦ MvPolynomial.X i.castSucc) p)

theorem mvVarTransform_def (p : MvPolynomial (Fin (n + 1)) R) :
    mvVarTransform p =
      MvPolynomial.aeval (Fin.snoc (fun i : Fin n ↦ MvPolynomial.X i.castSucc) p) := by
  rfl

@[simp]
theorem mvVarTransform_X_castSucc (p : MvPolynomial (Fin (n + 1)) R) (i : Fin n) :
    mvVarTransform p (MvPolynomial.X i.castSucc) = MvPolynomial.X i.castSucc := by
  rw [mvVarTransform_def, MvPolynomial.aeval_X, Fin.snoc_castSucc]

@[simp]
theorem mvVarTransform_X_last (p : MvPolynomial (Fin (n + 1)) R) :
    mvVarTransform p (MvPolynomial.X (Fin.last n)) = p := by
  rw [mvVarTransform_def, MvPolynomial.aeval_X, Fin.snoc_last]

theorem mvVarTransform_rename_succAbove (p : MvPolynomial (Fin (n + 1)) R)
    (f : MvPolynomial (Fin n) R) :
    mvVarTransform p (MvPolynomial.rename (Fin.last n).succAbove f) =
      MvPolynomial.rename (Fin.last n).succAbove f := by
  have h :
      (mvVarTransform p).comp (MvPolynomial.rename (Fin.last n).succAbove) =
        MvPolynomial.rename (Fin.last n).succAbove := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.rename_X, Fin.succAbove_last_apply,
      mvVarTransform_X_castSucc]
  exact DFunLike.congr_fun h f

@[simp]
theorem mvVarTransform_rename_castSucc (p : MvPolynomial (Fin (n + 1)) R)
    (f : MvPolynomial (Fin n) R) :
    mvVarTransform p (MvPolynomial.rename Fin.castSucc f) =
      MvPolynomial.rename Fin.castSucc f := by
  rw [← Fin.succAbove_last, mvVarTransform_rename_succAbove]

/-- Bridge between `mvVarTransform` on `R[x, z]` and `varTransform` on `R[x][Z]`. -/
theorem mvEquiv_mvVarTransform (p F : MvPolynomial (Fin (n + 1)) R) :
    mvEquiv R n (mvVarTransform p F) = varTransform (mvEquiv R n p) (mvEquiv R n F) := by
  induction F using MvPolynomial.induction_on with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgEquiv.commutes,
      Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, varTransform_C]
  | add f g hf hg =>
    rw [map_add, map_add, hf, hg, map_add (mvEquiv R n), map_add]
  | mul_X f j hf =>
    rw [map_mul, map_mul, hf, map_mul (mvEquiv R n), map_mul]
    congr 1
    refine Fin.lastCases ?_ ?_ j
    · rw [mvVarTransform_X_last, mvEquiv_X_last, varTransform_X]
    · intro i
      rw [mvVarTransform_X_castSucc, mvEquiv_X_castSucc, varTransform_C]

theorem mvEquiv_symm_varTransform (p : MvPolynomial (Fin (n + 1)) R)
    (G : Polynomial (MvPolynomial (Fin n) R)) :
    (mvEquiv R n).symm (varTransform (mvEquiv R n p) G) =
      mvVarTransform p ((mvEquiv R n).symm G) := by
  apply (mvEquiv R n).injective
  rw [AlgEquiv.apply_symm_apply, mvEquiv_mvVarTransform, AlgEquiv.apply_symm_apply]

theorem mvEquiv_mvVarTransform_iterate (p F : MvPolynomial (Fin (n + 1)) R) (k : ℕ) :
    mvEquiv R n ((mvVarTransform p)^[k] F) =
      (varTransform (mvEquiv R n p))^[k] (mvEquiv R n F) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mvEquiv_mvVarTransform, ih]

theorem mvEquiv_eval_map_rename (G : Polynomial (MvPolynomial (Fin n) R))
    (b : MvPolynomial (Fin (n + 1)) R) :
    mvEquiv R n
      ((G.map (MvPolynomial.rename (Fin.last n).succAbove).toRingHom).eval b) =
      G.comp (mvEquiv R n b) := by
  induction G using Polynomial.induction_on with
  | C g =>
    rw [Polynomial.map_C, Polynomial.eval_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      mvEquiv_rename_succAbove, Polynomial.C_comp]
  | add f₁ f₂ hf₁ hf₂ =>
    rw [Polynomial.map_add, Polynomial.eval_add, map_add, hf₁, hf₂, Polynomial.add_comp]
  | monomial k g hk =>
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hk ⊢
    rw [pow_succ, ← mul_assoc, map_mul, hk, pow_succ, ← mul_assoc,
      Polynomial.mul_comp _ Polynomial.X, Polynomial.X_comp]

/-- The invariant subalgebra `B = {F ∈ R[x, z] | TF = F}` (Eq. 2). -/
noncomputable def mvInvariantSubalgebra (p : MvPolynomial (Fin (n + 1)) R) :
    Subalgebra R (MvPolynomial (Fin (n + 1)) R) :=
  AlgHom.equalizer (mvVarTransform p) (AlgHom.id R _)

theorem mvInvariantSubalgebra_def (p : MvPolynomial (Fin (n + 1)) R) :
    mvInvariantSubalgebra p = AlgHom.equalizer (mvVarTransform p) (AlgHom.id R _) := by
  rfl

@[simp]
theorem mem_mvInvariantSubalgebra_iff (p F : MvPolynomial (Fin (n + 1)) R) :
    F ∈ mvInvariantSubalgebra p ↔ mvVarTransform p F = F := by
  simp [mvInvariantSubalgebra_def, AlgHom.mem_equalizer]

theorem mvEquiv_mem_invariantSubalgebra_iff (p F : MvPolynomial (Fin (n + 1)) R) :
    mvEquiv R n F ∈ invariantSubalgebra (mvEquiv R n p) ↔ F ∈ mvInvariantSubalgebra p := by
  rw [mem_invariantSubalgebra_iff, ← varTransform_apply, ← mvEquiv_mvVarTransform,
    (mvEquiv R n).injective.eq_iff, mem_mvInvariantSubalgebra_iff]

/-- The set `C = B \ R[x]` of proper invariants (Eq. 3). -/
noncomputable def mvProperInvariants (p : MvPolynomial (Fin (n + 1)) R) :
    Set (MvPolynomial (Fin (n + 1)) R) :=
  (mvInvariantSubalgebra p : Set _) \
    Set.range (MvPolynomial.rename (Fin.last n).succAbove)

theorem mvProperInvariants_def (p : MvPolynomial (Fin (n + 1)) R) :
    mvProperInvariants p =
      (mvInvariantSubalgebra p : Set _) \
        Set.range (MvPolynomial.rename (Fin.last n).succAbove) := by
  rfl

@[simp]
theorem mem_mvProperInvariants_iff (p F : MvPolynomial (Fin (n + 1)) R) :
    F ∈ mvProperInvariants p ↔
      mvVarTransform p F = F ∧
        F ∉ Set.range (MvPolynomial.rename (Fin.last n).succAbove) := by
  simp [mvProperInvariants_def]

theorem mvEquiv_mem_properInvariants_iff (p F : MvPolynomial (Fin (n + 1)) R) :
    mvEquiv R n F ∈ properInvariants (mvEquiv R n p) ↔ F ∈ mvProperInvariants p := by
  have hrange :
      mvEquiv R n F ∈ Set.range Polynomial.C ↔
        F ∈ Set.range (MvPolynomial.rename (Fin.last n).succAbove) := by
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨g, ?_⟩
      apply (mvEquiv R n).injective
      rw [mvEquiv_rename_succAbove, hg]
    · rintro ⟨g, rfl⟩
      exact ⟨g, (mvEquiv_rename_succAbove R n g).symm⟩
  rw [properInvariants_def, Set.mem_sdiff, SetLike.mem_coe,
    mvEquiv_mem_invariantSubalgebra_iff, hrange, mvProperInvariants_def, Set.mem_sdiff,
    SetLike.mem_coe]

/-- The degree `d(F)` of `F ∈ R[x₁, …, xₙ, z]` in the distinguished variable `z`. -/
noncomputable def mvDegZ (F : MvPolynomial (Fin (n + 1)) R) : ℕ :=
  (mvEquiv R n F).natDegree

theorem mvDegZ_def (F : MvPolynomial (Fin (n + 1)) R) :
    mvDegZ F = (mvEquiv R n F).natDegree := by
  rfl

@[simp]
theorem mvDegZ_apply (F : MvPolynomial (Fin (n + 1)) R) :
    mvDegZ F = (mvEquiv R n F).natDegree := by
  rfl

/-- The iterated polynomials `p_k = T^k z` in `R[x₁, …, xₙ, z]`. -/
noncomputable def mvIterPoly (p : MvPolynomial (Fin (n + 1)) R) (k : ℕ) :
    MvPolynomial (Fin (n + 1)) R :=
  (mvVarTransform p)^[k] (MvPolynomial.X (Fin.last n))

theorem mvIterPoly_def (p : MvPolynomial (Fin (n + 1)) R) (k : ℕ) :
    mvIterPoly p k = (mvVarTransform p)^[k] (MvPolynomial.X (Fin.last n)) := by
  rfl

@[simp]
theorem mvIterPoly_zero (p : MvPolynomial (Fin (n + 1)) R) :
    mvIterPoly p 0 = MvPolynomial.X (Fin.last n) := by
  rw [mvIterPoly_def]; rfl

theorem mvIterPoly_one (p : MvPolynomial (Fin (n + 1)) R) :
    mvIterPoly p 1 = p := by
  simp [mvIterPoly_def]

@[simp]
theorem mvIterPoly_succ (p : MvPolynomial (Fin (n + 1)) R) (k : ℕ) :
    mvIterPoly p (k + 1) = mvVarTransform p (mvIterPoly p k) := by
  rw [mvIterPoly_def, Function.iterate_succ_apply', mvIterPoly_def]

theorem mvEquiv_mvIterPoly (p : MvPolynomial (Fin (n + 1)) R) (k : ℕ) :
    mvEquiv R n (mvIterPoly p k) = iterPoly (mvEquiv R n p) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mvIterPoly_succ, mvEquiv_mvVarTransform, ih, iterPoly_succ, varTransform_apply]

/-- The generating product `b = ∏ k ∈ Finset.range m, p_k` in `R[x₁, …, xₙ, z]`. -/
noncomputable def mvInvariantGenerator (p : MvPolynomial (Fin (n + 1)) R) (m : ℕ) :
    MvPolynomial (Fin (n + 1)) R :=
  ∏ k ∈ Finset.range m, mvIterPoly p k

theorem mvInvariantGenerator_def (p : MvPolynomial (Fin (n + 1)) R) (m : ℕ) :
    mvInvariantGenerator p m = ∏ k ∈ Finset.range m, mvIterPoly p k := by
  rfl

theorem mvEquiv_mvInvariantGenerator (p : MvPolynomial (Fin (n + 1)) R) (m : ℕ) :
    mvEquiv R n (mvInvariantGenerator p m) = invariantGenerator (mvEquiv R n p) m := by
  rw [mvInvariantGenerator_def, invariantGenerator_def, map_prod]
  exact Finset.prod_congr rfl fun k _ ↦ mvEquiv_mvIterPoly p k

/-- A multivariate polynomial `p(x, z)` is *à la Granville* when `p(x, z) = -z + r(x)` (Eq. 4). -/
def MvIsAlaGranville (p : MvPolynomial (Fin (n + 1)) R) : Prop :=
  ∃ r : MvPolynomial (Fin n) R,
    p = -MvPolynomial.X (Fin.last n) + MvPolynomial.rename (Fin.last n).succAbove r

theorem mvIsAlaGranville_def (p : MvPolynomial (Fin (n + 1)) R) :
    MvIsAlaGranville p ↔
      ∃ r : MvPolynomial (Fin n) R,
        p = -MvPolynomial.X (Fin.last n) + MvPolynomial.rename (Fin.last n).succAbove r := by
  rfl

theorem mvIsAlaGranville_iff_isAlaGranville (p : MvPolynomial (Fin (n + 1)) R) :
    MvIsAlaGranville p ↔ IsAlaGranville (mvEquiv R n p) := by
  rw [mvIsAlaGranville_def, isAlaGranville_def]
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨r, ?_⟩
    rw [map_add, map_neg, mvEquiv_X_last, mvEquiv_rename_succAbove]
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    apply (mvEquiv R n).injective
    rw [hr, map_add, map_neg, mvEquiv_X_last, mvEquiv_rename_succAbove]

/-- A multivariate polynomial `p(x, z)` is `m`-adequate (`m ≥ 1`): `1`-adequate means
`p(x, z) = z`, and for `m > 1`, `p(x, z) = q z + r(x)` where `q ∈ R` is a primitive `m`-th root
of unity and `r(x) ∈ R[x]`. -/
def MvIsAdequateOfOrder (p : MvPolynomial (Fin (n + 1)) R) (m : ℕ) : Prop :=
  (m = 1 ∧ p = MvPolynomial.X (Fin.last n)) ∨
    (1 < m ∧ ∃ q : R, IsPrimitiveRoot q m ∧
      ∃ r : MvPolynomial (Fin n) R,
        p = MvPolynomial.C q * MvPolynomial.X (Fin.last n) +
          MvPolynomial.rename (Fin.last n).succAbove r)

theorem mvIsAdequateOfOrder_def (p : MvPolynomial (Fin (n + 1)) R) (m : ℕ) :
    MvIsAdequateOfOrder p m ↔
      (m = 1 ∧ p = MvPolynomial.X (Fin.last n)) ∨
        (1 < m ∧ ∃ q : R, IsPrimitiveRoot q m ∧
          ∃ r : MvPolynomial (Fin n) R,
            p = MvPolynomial.C q * MvPolynomial.X (Fin.last n) +
              MvPolynomial.rename (Fin.last n).succAbove r) := by
  rfl

/-- A multivariate polynomial `p(x, z)` is adequate if it is `m`-adequate for some `m ≥ 1`. -/
def MvIsAdequate (p : MvPolynomial (Fin (n + 1)) R) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ MvIsAdequateOfOrder p m

theorem mvIsAdequate_def (p : MvPolynomial (Fin (n + 1)) R) :
    MvIsAdequate p ↔ ∃ m : ℕ, 1 ≤ m ∧ MvIsAdequateOfOrder p m := by
  rfl

end

/-- Over an integral domain `R`, every root of unity in `R[x₁, …, xₙ]` is a constant scalar. -/
theorem mvPolynomial_eq_C_of_pow_eq_one {R : Type*} [CommRing R] [IsDomain R]
    {n m : ℕ} (hm : 1 ≤ m) {q : MvPolynomial (Fin n) R} (hq : q ^ m = 1) :
    ∃ q₀ : R, q = MvPolynomial.C q₀ := by
  induction n with
  | zero =>
    exact ⟨MvPolynomial.constantCoeff q, MvPolynomial.eq_C_of_isEmpty q⟩
  | succ n ih =>
    set f := MvPolynomial.finSuccEquiv R n q
    have hfm : f ^ m = 1 := by
      rw [← map_pow, hq, map_one]
    have hdeg0 : f.natDegree = 0 := by
      have hdeg := congrArg Polynomial.natDegree hfm
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_one] at hdeg
      exact (Nat.mul_eq_zero.mp hdeg).resolve_left (Nat.ne_of_gt hm)
    have hfc : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc_pow : (f.coeff 0) ^ m = 1 := by
      apply Polynomial.C_injective
      rw [map_pow, ← hfc, hfm, map_one]
    obtain ⟨q₀, hq₀⟩ := ih hc_pow
    refine ⟨q₀, ?_⟩
    apply (MvPolynomial.finSuccEquiv R n).injective
    rw [show MvPolynomial.finSuccEquiv R n q = f from rfl, hfc, hq₀,
      MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]

private lemma isPrimitiveRoot_C_iff {R : Type*} [CommRing R] {n m : ℕ} (hm : 0 < m) {q : R} :
    IsPrimitiveRoot (MvPolynomial.C q : MvPolynomial (Fin n) R) m ↔ IsPrimitiveRoot q m := by
  constructor
  · intro h
    refine IsPrimitiveRoot.mk_of_lt q hm ?_ (fun l hl0 hlm hql ↦ ?_)
    · apply MvPolynomial.C_injective (Fin n) R
      rw [map_pow, h.pow_eq_one, map_one]
    · apply h.pow_ne_one_of_pos_of_lt hl0.ne' hlm
      rw [← map_pow, hql, map_one]
  · intro h
    refine IsPrimitiveRoot.mk_of_lt (MvPolynomial.C q) hm ?_ (fun l hl0 hlm hql ↦ ?_)
    · rw [← map_pow, h.pow_eq_one, map_one]
    · apply h.pow_ne_one_of_pos_of_lt hl0.ne' hlm
      apply MvPolynomial.C_injective (Fin n) R
      rw [map_pow, hql, map_one]

private lemma mvEquiv_C_mul_X_add_rename {R : Type*} [CommRing R] {n : ℕ}
    (q : R) (r : MvPolynomial (Fin n) R) :
    mvEquiv R n
      (MvPolynomial.C q * MvPolynomial.X (Fin.last n) +
        MvPolynomial.rename (Fin.last n).succAbove r) =
      Polynomial.C (MvPolynomial.C q) * Polynomial.X + Polynomial.C r := by
  rw [map_add, map_mul, mvEquiv_X_last, mvEquiv_rename_succAbove, mvEquiv_def,
    MvPolynomial.finSuccEquiv'_C]

theorem mvIsAdequateOfOrder_iff_isAdequateOfOrder {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} (p : MvPolynomial (Fin (n + 1)) R) (m : ℕ) :
    MvIsAdequateOfOrder p m ↔ IsAdequateOfOrder (mvEquiv R n p) m := by
  rw [mvIsAdequateOfOrder_def, isAdequateOfOrder_def]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨hm, q, hq, r, rfl⟩)
    · exact Or.inl ⟨rfl, mvEquiv_X_last R n⟩
    · exact Or.inr ⟨hm, MvPolynomial.C q, r, (isPrimitiveRoot_C_iff (zero_lt_one.trans hm)).mpr hq,
        mvEquiv_C_mul_X_add_rename q r⟩
  · rintro (⟨rfl, hp⟩ | ⟨hm, Q, r, hQ, hp⟩)
    · refine Or.inl ⟨rfl, ?_⟩
      apply (mvEquiv R n).injective
      rw [hp, mvEquiv_X_last]
    · obtain ⟨q, rfl⟩ := mvPolynomial_eq_C_of_pow_eq_one (by omega : 1 ≤ m) hQ.pow_eq_one
      refine Or.inr ⟨hm, q, (isPrimitiveRoot_C_iff (zero_lt_one.trans hm)).mp hQ, r, ?_⟩
      apply (mvEquiv R n).injective
      rw [hp, mvEquiv_C_mul_X_add_rename]

theorem mvIsAdequate_iff_isAdequate {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} (p : MvPolynomial (Fin (n + 1)) R) :
    MvIsAdequate p ↔ IsAdequate (mvEquiv R n p) := by
  rw [mvIsAdequate_def, isAdequate_def]
  exact exists_congr fun m ↦ and_congr_right fun _ ↦
    mvIsAdequateOfOrder_iff_isAdequateOfOrder p m

end DefinitionsAndBridges

section MultivariateVariation

variable {R : Type*} [CommRing R] {n : ℕ}

private theorem mvVarTransform_sq_eq_id_of_mvIsAlaGranville_apply
    {p : MvPolynomial (Fin (n + 1)) R} (hp : MvIsAlaGranville p)
    (F : MvPolynomial (Fin (n + 1)) R) :
    (mvVarTransform p)^[2] F = F := by
  apply (mvEquiv R n).injective
  rw [mvEquiv_mvVarTransform_iterate,
    varTransform_sq_eq_id_of_isAlaGranville ((mvIsAlaGranville_iff_isAlaGranville p).mp hp),
    id_eq]

theorem mvVarTransform_sq_eq_id_of_mvIsAlaGranville {p : MvPolynomial (Fin (n + 1)) R}
    (hp : MvIsAlaGranville p) : (mvVarTransform p)^[2] = id := by
  funext F
  exact mvVarTransform_sq_eq_id_of_mvIsAlaGranville_apply hp F

theorem mvIsAlaGranville_iff_mvIsAdequateOfOrder_two [IsDomain R] (h2 : (2 : R) ≠ 0)
    {p : MvPolynomial (Fin (n + 1)) R} :
    MvIsAlaGranville p ↔ MvIsAdequateOfOrder p 2 := by
  have h2' : (2 : MvPolynomial (Fin n) R) ≠ 0 := by
    intro h0
    apply h2
    apply MvPolynomial.C_injective (Fin n) R
    rw [map_ofNat, map_zero]
    exact h0
  rw [mvIsAlaGranville_iff_isAlaGranville, isAlaGranville_iff_isAdequateOfOrder_two h2',
    mvIsAdequateOfOrder_iff_isAdequateOfOrder]

/-- Explicit formula for `mvIterPoly p k` when `p` is `m`-adequate (Section 2, Remark). -/
theorem mvIterPoly_eq_of_mvIsAdequateOfOrder {p : MvPolynomial (Fin (n + 1)) R} {m : ℕ}
    (hp : MvIsAdequateOfOrder p m) (k : ℕ) :
    ∃ q : R, IsPrimitiveRoot q m ∧ ∃ r : MvPolynomial (Fin n) R,
      p = MvPolynomial.C q * MvPolynomial.X (Fin.last n) +
        MvPolynomial.rename (Fin.last n).succAbove r ∧
      mvIterPoly p k = MvPolynomial.C (q ^ k) * MvPolynomial.X (Fin.last n) +
        MvPolynomial.C (∑ i ∈ Finset.range k, q ^ i) *
          MvPolynomial.rename (Fin.last n).succAbove r := by
  rcases (mvIsAdequateOfOrder_def p m).mp hp with ⟨rfl, rfl⟩ | ⟨_, q, hq, r, rfl⟩
  · refine ⟨1, IsPrimitiveRoot.one, 0, by simp, ?_⟩
    have hiter : mvIterPoly (MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) k =
        MvPolynomial.X (Fin.last n) := by
      induction k with
      | zero => simp
      | succ k ih => rw [mvIterPoly_succ, ih, mvVarTransform_X_last]
    simp [hiter]
  · refine ⟨q, hq, r, rfl, ?_⟩
    apply (mvEquiv R n).injective
    rw [mvEquiv_mvIterPoly, mvEquiv_C_mul_X_add_rename, iterPoly_eq_of_linear,
      map_add (mvEquiv R n), map_mul (mvEquiv R n), map_mul (mvEquiv R n),
      mvEquiv_X_last, mvEquiv_rename_succAbove, mvEquiv_def, MvPolynomial.finSuccEquiv'_C,
      MvPolynomial.finSuccEquiv'_C, map_mul Polynomial.C]
    simp only [map_pow, map_sum]

/-- Periodicity `p_m = z` for an `m`-adequate multivariate polynomial (Section 2, Remark). -/
theorem mvIterPoly_period_of_mvIsAdequateOfOrder [IsDomain R]
    {p : MvPolynomial (Fin (n + 1)) R} {m : ℕ}
    (hp : MvIsAdequateOfOrder p m) :
    mvIterPoly p m = MvPolynomial.X (Fin.last n) := by
  apply (mvEquiv R n).injective
  rw [mvEquiv_mvIterPoly,
    iterPoly_period_of_isAdequateOfOrder ((mvIsAdequateOfOrder_iff_isAdequateOfOrder p m).mp hp),
    mvEquiv_X_last]

/-- Periodicity `T^m = id` for an `m`-adequate multivariate polynomial (Section 2, Remark). -/
theorem mvVarTransform_iterate_eq_id_of_mvIsAdequateOfOrder [IsDomain R]
    {p : MvPolynomial (Fin (n + 1)) R} {m : ℕ}
    (hp : MvIsAdequateOfOrder p m) :
    (mvVarTransform p)^[m] = id := by
  funext F
  apply (mvEquiv R n).injective
  rw [mvEquiv_mvVarTransform_iterate,
    varTransform_iterate_eq_id_of_isAdequateOfOrder
      ((mvIsAdequateOfOrder_iff_isAdequateOfOrder p m).mp hp),
    id_eq, id_eq]

private lemma isRelPrime_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    {a b : A} (h : IsRelPrime (e a) (e b)) : IsRelPrime a b := by
  intro d hda hdb
  have hu : IsUnit (e d) := h (map_dvd e hda) (map_dvd e hdb)
  have hu' : IsUnit (e.symm (e d)) := hu.map e.symm.toRingHom
  simpa using hu'

/-- When `r(x) ≠ 0`, `p_0, …, p_{m-1}` are pairwise relatively prime in `R[x₁, …, xₙ, z]`
(Section 2, Remark). -/
theorem pairwise_isRelPrime_mvIterPoly [IsDomain R]
    {q : R} {r : MvPolynomial (Fin n) R} {m : ℕ}
    (hm : 0 < m) (hq : IsPrimitiveRoot q m) (hr : r ≠ 0) :
    Pairwise (fun i j : Fin m ↦
      IsRelPrime
        (mvIterPoly
          (MvPolynomial.C q * MvPolynomial.X (Fin.last n) +
            MvPolynomial.rename (Fin.last n).succAbove r) i)
        (mvIterPoly
          (MvPolynomial.C q * MvPolynomial.X (Fin.last n) +
            MvPolynomial.rename (Fin.last n).succAbove r) j)) := by
  have hbase :=
    pairwise_isRelPrime_iterPoly hm ((isPrimitiveRoot_C_iff (n := n) hm).mpr hq) hr
  intro i j hij
  apply isRelPrime_of_ringEquiv (mvEquiv R n).toRingEquiv
  have h1 : ∀ k : ℕ,
      (mvEquiv R n).toRingEquiv
        (mvIterPoly
          (MvPolynomial.C q * MvPolynomial.X (Fin.last n) +
            MvPolynomial.rename (Fin.last n).succAbove r) k) =
        iterPoly (Polynomial.C (MvPolynomial.C q) * Polynomial.X + Polynomial.C r) k := by
    intro k
    change mvEquiv R n _ = _
    rw [mvEquiv_mvIterPoly, mvEquiv_C_mul_X_add_rename]
  rw [h1 i, h1 j]
  exact hbase hij

private lemma mvEquiv_eval_zero (F : MvPolynomial (Fin (n + 1)) R) :
    mvEquiv R n
      (MvPolynomial.aeval (Fin.snoc (fun i : Fin n ↦ MvPolynomial.X i.castSucc) 0) F) =
      Polynomial.C ((mvEquiv R n F).coeff 0) := by
  have h := mvEquiv_mvVarTransform (0 : MvPolynomial (Fin (n + 1)) R) F
  rw [mvVarTransform_def, map_zero, varTransform_apply, Polynomial.comp_zero] at h
  rw [h, Polynomial.coeff_zero_eq_eval_zero]

/-- **Lemma 1** (first statement): If `F ∈ B`, each `p_k` (`k ≥ 0`) divides `F(x, z) - F(x, 0)`
in `R[x₁, …, xₙ, z]`. -/
theorem mvIterPoly_dvd_sub_eval_zero {p F : MvPolynomial (Fin (n + 1)) R}
    (hF : F ∈ mvInvariantSubalgebra p) (k : ℕ) :
    mvIterPoly p k ∣
      F - MvPolynomial.aeval (Fin.snoc (fun i : Fin n ↦ MvPolynomial.X i.castSucc) 0) F := by
  have hdvd := iterPoly_dvd_sub_C_coeff_zero ((mvEquiv_mem_invariantSubalgebra_iff p F).mpr hF) k
  rw [← mvEquiv_mvIterPoly, ← mvEquiv_eval_zero, ← map_sub] at hdvd
  exact (map_dvd_iff (mvEquiv R n).toRingEquiv).mp hdvd

/-- **Lemma 1** (second statement): When `p(x, z) = q z + r(x)` with `q` a primitive `m`-th root
of unity and `r(x) ≠ 0`, `b = ∏ k < m, p_k` divides `F(x, z) - F(x, 0)` for every `F ∈ B`. -/
theorem mvInvariantGenerator_dvd_sub_eval_zero [IsDomain R]
    {q : R} {r : MvPolynomial (Fin n) R} {m : ℕ}
    (hm : 0 < m) (hq : IsPrimitiveRoot q m) (hr : r ≠ 0) {F : MvPolynomial (Fin (n + 1)) R}
    (hF : F ∈ mvInvariantSubalgebra
      (MvPolynomial.C q * MvPolynomial.X (Fin.last n) +
        MvPolynomial.rename (Fin.last n).succAbove r)) :
    mvInvariantGenerator
      (MvPolynomial.C q * MvPolynomial.X (Fin.last n) +
        MvPolynomial.rename (Fin.last n).succAbove r) m ∣
      F - MvPolynomial.aeval (Fin.snoc (fun i : Fin n ↦ MvPolynomial.X i.castSucc) 0) F := by
  have hF' :
      mvEquiv R n F ∈
        invariantSubalgebra (Polynomial.C (MvPolynomial.C q) * Polynomial.X + Polynomial.C r) := by
    rw [← mvEquiv_C_mul_X_add_rename q r]
    exact (mvEquiv_mem_invariantSubalgebra_iff _ F).mpr hF
  have hdvd :=
    invariantGenerator_dvd_sub_C_coeff_zero ((isPrimitiveRoot_C_iff (n := n) hm).mpr hq) hr hF'
  rw [← mvEquiv_C_mul_X_add_rename q r, ← mvEquiv_mvInvariantGenerator, ← mvEquiv_eval_zero,
    ← map_sub] at hdvd
  exact (map_dvd_iff (mvEquiv R n).toRingEquiv).mp hdvd

/-- If `p` is `m`-adequate, then the generating product `b` belongs to `B`. -/
theorem mvInvariantGenerator_mem_mvInvariantSubalgebra [IsDomain R]
    {p : MvPolynomial (Fin (n + 1)) R} {m : ℕ}
    (hp : MvIsAdequateOfOrder p m) :
    mvInvariantGenerator p m ∈ mvInvariantSubalgebra p := by
  rw [← mvEquiv_mem_invariantSubalgebra_iff, mvEquiv_mvInvariantGenerator]
  exact invariantGenerator_mem_invariantSubalgebra
    ((mvIsAdequateOfOrder_iff_isAdequateOfOrder p m).mp hp)

/-- **Theorem 3** (via `mvEquiv`): For `m`-adequate `p`, `F ∈ B` iff `mvEquiv F = G(mvEquiv b)`
for some `G ∈ R[x][Y]`. -/
theorem mem_mvInvariantSubalgebra_iff_exists_comp [IsDomain R]
    {p : MvPolynomial (Fin (n + 1)) R} {m : ℕ}
    (hp : MvIsAdequateOfOrder p m) (F : MvPolynomial (Fin (n + 1)) R) :
    F ∈ mvInvariantSubalgebra p ↔
      ∃ G : Polynomial (MvPolynomial (Fin n) R),
        mvEquiv R n F = G.comp (mvEquiv R n (mvInvariantGenerator p m)) := by
  rw [← mvEquiv_mem_invariantSubalgebra_iff,
    mem_invariantSubalgebra_iff_exists_comp
      ((mvIsAdequateOfOrder_iff_isAdequateOfOrder p m).mp hp),
    mvEquiv_mvInvariantGenerator]
  exact exists_congr fun G ↦ eq_comm

/-- **Theorem 3** (`B = R[x][b]`, Eq. 6): For `m`-adequate `p`, `F(x, z) ∈ B` if and only if
`F(x, z) = G(x, b(x, z))` for some `G ∈ R[x][Y]`. -/
theorem mem_mvInvariantSubalgebra_iff_exists_poly [IsDomain R]
    {p : MvPolynomial (Fin (n + 1)) R} {m : ℕ}
    (hp : MvIsAdequateOfOrder p m) (F : MvPolynomial (Fin (n + 1)) R) :
    F ∈ mvInvariantSubalgebra p ↔
      ∃ G : Polynomial (MvPolynomial (Fin n) R),
        (G.map (MvPolynomial.rename (Fin.last n).succAbove).toRingHom).eval
          (mvInvariantGenerator p m) = F := by
  rw [mem_mvInvariantSubalgebra_iff_exists_comp hp]
  refine exists_congr fun G ↦ ?_
  rw [← mvEquiv_eval_map_rename, (mvEquiv R n).injective.eq_iff, eq_comm]

private lemma eval_map_rename_mem_adjoin
    (S : Set (MvPolynomial (Fin (n + 1)) R))
    (hX : ∀ i : Fin n, MvPolynomial.X i.castSucc ∈ Algebra.adjoin R S)
    {b : MvPolynomial (Fin (n + 1)) R} (hb : b ∈ Algebra.adjoin R S)
    (G : Polynomial (MvPolynomial (Fin n) R)) :
    (G.map (MvPolynomial.rename (Fin.last n).succAbove).toRingHom).eval b ∈
      Algebra.adjoin R S := by
  have hrename_mem :
      ∀ g : MvPolynomial (Fin n) R,
        MvPolynomial.rename (Fin.last n).succAbove g ∈ Algebra.adjoin R S := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C r =>
      simpa using (Algebra.adjoin R S).algebraMap_mem r
    | add a b ha hb' =>
      rw [map_add]
      exact (Algebra.adjoin R S).add_mem ha hb'
    | mul_X a i ha =>
      rw [map_mul, MvPolynomial.rename_X, Fin.succAbove_last_apply]
      exact (Algebra.adjoin R S).mul_mem ha (hX i)
  induction G using Polynomial.induction_on with
  | C g =>
    simpa using hrename_mem g
  | add f₁ f₂ hf₁ hf₂ =>
    rw [Polynomial.map_add, Polynomial.eval_add]
    exact (Algebra.adjoin R S).add_mem hf₁ hf₂
  | monomial k g hk =>
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hk ⊢
    rw [pow_succ, ← mul_assoc]
    exact (Algebra.adjoin R S).mul_mem hk hb

/-- The invariant subalgebra `B` is generated over `R` by `x₁, …, xₙ` and `b`. -/
theorem mvInvariantSubalgebra_eq_adjoin [IsDomain R]
    {p : MvPolynomial (Fin (n + 1)) R} {m : ℕ}
    (hp : MvIsAdequateOfOrder p m) :
    mvInvariantSubalgebra p =
      Algebra.adjoin R
        (Set.range (fun i : Fin n ↦ MvPolynomial.X i.castSucc) ∪
          {mvInvariantGenerator p m}) := by
  set S : Set (MvPolynomial (Fin (n + 1)) R) :=
    Set.range (fun i : Fin n ↦ MvPolynomial.X i.castSucc) ∪ {mvInvariantGenerator p m}
  apply le_antisymm
  · intro F hF
    obtain ⟨G, rfl⟩ := (mem_mvInvariantSubalgebra_iff_exists_poly hp F).mp hF
    refine eval_map_rename_mem_adjoin S (fun i ↦ ?_) ?_ G
    · exact Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inr (Set.mem_singleton _))
  · rw [Algebra.adjoin_le_iff]
    rintro y (⟨i, rfl⟩ | hy)
    · change (fun i : Fin n ↦ MvPolynomial.X i.castSucc) i ∈ mvInvariantSubalgebra p
      rw [mem_mvInvariantSubalgebra_iff, mvVarTransform_X_castSucc]
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      exact mvInvariantGenerator_mem_mvInvariantSubalgebra hp

/-- The `R`-algebra isomorphism `R[x₁, …, xₙ][Y] ≃ₐ[R] B` mapping `Y ↦ b` for `m`-adequate `p`. -/
noncomputable def mvInvariantGeneratorEquiv [IsDomain R]
    {p : MvPolynomial (Fin (n + 1)) R} {m : ℕ}
    (hp : MvIsAdequateOfOrder p m) :
    Polynomial (MvPolynomial (Fin n) R) ≃ₐ[R] mvInvariantSubalgebra p :=
  (AlgEquiv.ofBijective
    { toFun := fun G ↦
        ⟨(G.map (MvPolynomial.rename (Fin.last n).succAbove).toRingHom).eval
            (mvInvariantGenerator p m),
          (mem_mvInvariantSubalgebra_iff_exists_poly hp _).mpr ⟨G, rfl⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun G₁ G₂ ↦ Subtype.ext (by simp [Polynomial.map_mul, Polynomial.eval_mul])
      map_zero' := Subtype.ext (by simp)
      map_add' := fun G₁ G₂ ↦ Subtype.ext (by simp [Polynomial.map_add, Polynomial.eval_add])
      commutes' := fun r ↦ by
        apply Subtype.ext
        dsimp only
        rw [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, Polynomial.map_C,
          Polynomial.eval_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_C,
          Subalgebra.coe_algebraMap, MvPolynomial.algebraMap_eq] }
    ⟨fun G₁ G₂ h ↦ by
      have hcomp :
          G₁.comp (mvEquiv R n (mvInvariantGenerator p m)) =
            G₂.comp (mvEquiv R n (mvInvariantGenerator p m)) := by
        have hval := congrArg (fun x : mvInvariantSubalgebra p ↦ mvEquiv R n x.1) h
        change mvEquiv R n
            ((G₁.map (MvPolynomial.rename (Fin.last n).succAbove).toRingHom).eval
              (mvInvariantGenerator p m)) =
          mvEquiv R n
            ((G₂.map (MvPolynomial.rename (Fin.last n).succAbove).toRingHom).eval
              (mvInvariantGenerator p m)) at hval
        rw [mvEquiv_eval_map_rename, mvEquiv_eval_map_rename] at hval
        exact hval
      have heq :
          (invariantGeneratorEquiv ((mvIsAdequateOfOrder_iff_isAdequateOfOrder p m).mp hp) G₁ :
              Polynomial (MvPolynomial (Fin n) R)) =
            (invariantGeneratorEquiv ((mvIsAdequateOfOrder_iff_isAdequateOfOrder p m).mp hp) G₂ :
              Polynomial (MvPolynomial (Fin n) R)) := by
        simpa [coe_invariantGeneratorEquiv, mvEquiv_mvInvariantGenerator] using hcomp
      exact
        (invariantGeneratorEquiv ((mvIsAdequateOfOrder_iff_isAdequateOfOrder p m).mp hp)).injective
          (Subtype.ext heq),
    fun ⟨F, hF⟩ ↦ by
      obtain ⟨G, hG⟩ := (mem_mvInvariantSubalgebra_iff_exists_poly hp F).mp hF
      exact ⟨G, Subtype.ext hG⟩⟩)

@[simp]
theorem coe_mvInvariantGeneratorEquiv [IsDomain R]
    {p : MvPolynomial (Fin (n + 1)) R} {m : ℕ}
    (hp : MvIsAdequateOfOrder p m) (G : Polynomial (MvPolynomial (Fin n) R)) :
    (mvInvariantGeneratorEquiv hp G : MvPolynomial (Fin (n + 1)) R) =
      (G.map (MvPolynomial.rename (Fin.last n).succAbove).toRingHom).eval
        (mvInvariantGenerator p m) := by
  rfl

/-- **Lemma 2** (degree law): `d(TF) = d(F) * d(p)`. -/
theorem mvDegZ_mvVarTransform [IsDomain R] (p F : MvPolynomial (Fin (n + 1)) R) :
    mvDegZ (mvVarTransform p F) = mvDegZ F * mvDegZ p := by
  rw [mvDegZ_apply, mvDegZ_apply, mvDegZ_apply, mvEquiv_mvVarTransform, natDegree_varTransform]

/-- **Lemma 2**: If `d(p) ≠ 1`, then `B = R[x₁, …, xₙ]`. -/
theorem mvInvariantSubalgebra_eq_range_rename_of_mvDegZ_ne_one [IsDomain R]
    {p : MvPolynomial (Fin (n + 1)) R} (hp : mvDegZ p ≠ 1) :
    (mvInvariantSubalgebra p : Set (MvPolynomial (Fin (n + 1)) R)) =
      Set.range (MvPolynomial.rename (Fin.last n).succAbove) := by
  ext F
  rw [SetLike.mem_coe, ← mvEquiv_mem_invariantSubalgebra_iff,
    invariantSubalgebra_eq_bot_of_natDegree_ne_one hp, Algebra.mem_bot]
  constructor
  · rintro ⟨g, hg⟩
    rw [Polynomial.algebraMap_eq] at hg
    refine ⟨g, ?_⟩
    apply (mvEquiv R n).injective
    rw [mvEquiv_rename_succAbove, hg]
  · rintro ⟨g, rfl⟩
    exact ⟨g, (mvEquiv_rename_succAbove R n g).symm⟩

private lemma mvVarTransform_iterate_eq_id_iff_varTransform (p : MvPolynomial (Fin (n + 1)) R)
    (m : ℕ) :
    (mvVarTransform p)^[m] = id ↔ (varTransform (mvEquiv R n p))^[m] = id := by
  constructor
  · intro h
    funext G
    have hF := congrFun h ((mvEquiv R n).symm G)
    have hF' := congrArg (mvEquiv R n) hF
    rw [mvEquiv_mvVarTransform_iterate, AlgEquiv.apply_symm_apply, id_eq,
      AlgEquiv.apply_symm_apply] at hF'
    exact hF'
  · intro h
    funext F
    apply (mvEquiv R n).injective
    rw [mvEquiv_mvVarTransform_iterate, congrFun h (mvEquiv R n F), id_eq, id_eq]

/-- **Lemma 4**: If `T^m = id` (`m ≥ 1`), then `b = ∏ k < m, p_k` lies in `B`, has `d(b) ≥ 1`,
and lies in `C = B \ R[x]`. -/
theorem mvInvariantGenerator_mem_mvProperInvariants_of_iterate_eq_id [IsDomain R]
    {p : MvPolynomial (Fin (n + 1)) R} {m : ℕ}
    (hm : 0 < m) (hT : (mvVarTransform p)^[m] = id) :
    mvInvariantGenerator p m ∈ mvInvariantSubalgebra p ∧
      1 ≤ mvDegZ (mvInvariantGenerator p m) ∧
      mvInvariantGenerator p m ∈ mvProperInvariants p := by
  obtain ⟨hb_mem, hb_deg, hb_prop⟩ :=
    invariantGenerator_mem_properInvariants_of_iterate_eq_id hm
      ((mvVarTransform_iterate_eq_id_iff_varTransform p m).mp hT)
  rw [← mvEquiv_mvInvariantGenerator] at hb_mem hb_deg hb_prop
  exact ⟨(mvEquiv_mem_invariantSubalgebra_iff p _).mp hb_mem, hb_deg,
    (mvEquiv_mem_properInvariants_iff p _).mp hb_prop⟩

/-- **Unconditional `(i) ↔ (ii)` of Complement**: Over any integral domain `R` (any
characteristic), `C` is nonempty if and only if `T^m = id` for some `m ≥ 1`. -/
theorem mvProperInvariants_nonempty_iff_exists_iterate_eq_id [IsDomain R]
    {p : MvPolynomial (Fin (n + 1)) R} :
    (mvProperInvariants p).Nonempty ↔ ∃ m : ℕ, 1 ≤ m ∧ (mvVarTransform p)^[m] = id := by
  have hnonempty :
      (mvProperInvariants p).Nonempty ↔ (properInvariants (mvEquiv R n p)).Nonempty := by
    constructor
    · rintro ⟨F, hF⟩
      exact ⟨mvEquiv R n F, (mvEquiv_mem_properInvariants_iff p F).mpr hF⟩
    · rintro ⟨G, hG⟩
      refine ⟨(mvEquiv R n).symm G, (mvEquiv_mem_properInvariants_iff p _).mp ?_⟩
      simpa using hG
  rw [hnonempty, properInvariants_nonempty_iff_exists_iterate_eq_id]
  exact exists_congr fun m ↦ and_congr_right fun _ ↦
    (mvVarTransform_iterate_eq_id_iff_varTransform p m).symm

/-- **Lemma 3 (with `[CharZero R]`)**: If `C` is nonempty and `char(R) = 0`, then `p` is
adequate. -/
theorem mvIsAdequate_of_mvProperInvariants_nonempty [IsDomain R] [CharZero R]
    {p : MvPolynomial (Fin (n + 1)) R}
    (hC : (mvProperInvariants p).Nonempty) : MvIsAdequate p := by
  obtain ⟨F, hF⟩ := hC
  rw [mvIsAdequate_iff_isAdequate]
  exact isAdequate_of_properInvariants_nonempty
    ⟨mvEquiv R n F, (mvEquiv_mem_properInvariants_iff p F).mpr hF⟩

/-- **Complement (with `[CharZero R]`)**: When `char(R) = 0`, the three conditions
(i) `C ≠ ∅`, (ii) `∃ m ≥ 1, T^m = id`, and (iii) `p` is adequate are equivalent. -/
theorem mv_tfae_invariant_conditions [IsDomain R] [CharZero R]
    (p : MvPolynomial (Fin (n + 1)) R) :
    List.TFAE
      [ (mvProperInvariants p).Nonempty
      , ∃ m : ℕ, 1 ≤ m ∧ (mvVarTransform p)^[m] = id
      , MvIsAdequate p
      ] := by
  tfae_have 1 ↔ 2 := mvProperInvariants_nonempty_iff_exists_iterate_eq_id
  tfae_have 1 → 3 := mvIsAdequate_of_mvProperInvariants_nonempty
  tfae_have 3 → 2 := by
    rintro ⟨m, hm, hp⟩
    exact ⟨m, hm, mvVarTransform_iterate_eq_id_of_mvIsAdequateOfOrder hp⟩
  tfae_finish

end MultivariateVariation

section GranvillesTheorem

/-- Granville's polynomial `p(x, y, z) = -(x + y + z)` in `R[x, y, z]`. -/
noncomputable def granvillePoly (R : Type*) [CommRing R] : MvPolynomial (Fin 3) R :=
  -(MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)

theorem granvillePoly_def (R : Type*) [CommRing R] :
    granvillePoly R = -(MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) := by
  rfl

/-- Granville's invariant generator `b(x, y, z) = z(x + y + z)` in `R[x, y, z]`. -/
noncomputable def granvilleGenerator (R : Type*) [CommRing R] : MvPolynomial (Fin 3) R :=
  MvPolynomial.X 2 * (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)

theorem granvilleGenerator_def (R : Type*) [CommRing R] :
    granvilleGenerator R =
      MvPolynomial.X 2 * (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) := by
  rfl

/-- Granville's involution `φ : R[x, y, z] →ₐ[R] R[x, y, z]` sending `x ↦ x`, `y ↦ y`,
`z ↦ -(x + y + z)`. -/
noncomputable def granvilleMap (R : Type*) [CommRing R] :
    MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 3) R :=
  mvVarTransform (granvillePoly R)

theorem granvilleMap_def (R : Type*) [CommRing R] :
    granvilleMap R = mvVarTransform (granvillePoly R) := by
  rfl

@[simp]
theorem granvilleMap_X_zero (R : Type*) [CommRing R] :
    granvilleMap R (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  rw [granvilleMap_def]
  exact mvVarTransform_X_castSucc (granvillePoly R) 0

@[simp]
theorem granvilleMap_X_one (R : Type*) [CommRing R] :
    granvilleMap R (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  rw [granvilleMap_def]
  exact mvVarTransform_X_castSucc (granvillePoly R) 1

@[simp]
theorem granvilleMap_X_two (R : Type*) [CommRing R] :
    granvilleMap R (MvPolynomial.X 2) =
      -(MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) := by
  rw [granvilleMap_def]
  exact mvVarTransform_X_last (granvillePoly R)

theorem granvillePoly_mvIsAlaGranville (R : Type*) [CommRing R] :
    MvIsAlaGranville (granvillePoly R) := by
  refine ⟨-(MvPolynomial.X 0 + MvPolynomial.X 1), ?_⟩
  rw [granvillePoly_def, map_neg, map_add]
  have h0 : MvPolynomial.rename (Fin.last 2).succAbove (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) =
      MvPolynomial.X 0 := by
    rw [MvPolynomial.rename_X, Fin.succAbove_last_apply]
    rfl
  have h1 : MvPolynomial.rename (Fin.last 2).succAbove (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) =
      MvPolynomial.X 1 := by
    rw [MvPolynomial.rename_X, Fin.succAbove_last_apply]
    rfl
  rw [h0, h1]
  change -(MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) =
    -MvPolynomial.X 2 + -(MvPolynomial.X 0 + MvPolynomial.X 1)
  ring

theorem granvilleMap_involutive (R : Type*) [CommRing R] :
    Function.Involutive (granvilleMap R) := by
  intro F
  rw [granvilleMap_def]
  exact mvVarTransform_sq_eq_id_of_mvIsAlaGranville_apply (granvillePoly_mvIsAlaGranville R) F

theorem granvilleGenerator_eq_neg_mvInvariantGenerator (R : Type*) [CommRing R] :
    granvilleGenerator R = -mvInvariantGenerator (granvillePoly R) 2 := by
  rw [granvilleGenerator_def, mvInvariantGenerator_def, Finset.prod_range_succ,
    Finset.prod_range_one, mvIterPoly_zero, mvIterPoly_one, granvillePoly_def]
  change MvPolynomial.X 2 * (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) =
    -(MvPolynomial.X 2 * -(MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2))
  ring

@[simp]
theorem granvilleMap_granvilleGenerator (R : Type*) [CommRing R] :
    granvilleMap R (granvilleGenerator R) = granvilleGenerator R := by
  rw [granvilleGenerator_def, map_mul, map_add, map_add, granvilleMap_X_zero,
    granvilleMap_X_one, granvilleMap_X_two]
  ring

private lemma granville_univariate_induction {S : Type*} [CommRing S] [IsDomain S]
    {s : S} (hs : s ≠ 0) (f : Polynomial S)
    (hf : f.comp (-Polynomial.X - Polynomial.C s) = f) :
    ∃ G : Polynomial S, G.comp (Polynomial.X * (Polynomial.X + Polynomial.C s)) = f := by
  set p₁ : Polynomial S := -Polynomial.X - Polynomial.C s
  set b₁ : Polynomial S := Polynomial.X * (Polynomial.X + Polynomial.C s)
  have hb₁_fix : b₁.comp p₁ = b₁ := by
    simp only [b₁, p₁, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp,
      Polynomial.C_comp]
    ring
  have hb₁_eq : b₁ = Polynomial.X ^ 2 + Polynomial.C s * Polynomial.X := by
    simp only [b₁]
    ring
  have hb₁_deg : b₁.natDegree = 2 := by
    rw [hb₁_eq, add_comm]
    have hdeg1 : (Polynomial.C s * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have hlt :
        (Polynomial.C s * Polynomial.X).natDegree <
          (Polynomial.X ^ 2 : Polynomial S).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      omega
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hb₁_ne : b₁ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hb₁_deg
    omega
  induction hdeg : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ d ih =>
    by_cases hd0 : d = 0
    · subst hd0
      refine ⟨Polynomial.C (f.coeff 0), ?_⟩
      rw [Polynomial.C_comp]
      exact (Polynomial.eq_C_of_natDegree_eq_zero hdeg).symm
    · set W := f - Polynomial.C (f.coeff 0)
      have hW_ne : W ≠ 0 := by
        intro h0
        have := congrArg Polynomial.natDegree (sub_eq_zero.mp h0)
        rw [Polynomial.natDegree_C] at this
        exact hd0 (hdeg.symm.trans this)
      have hW_fix : W.comp p₁ = W := by
        simp only [W, Polynomial.sub_comp, Polynomial.C_comp, hf]
      have hW_eval0 : W.eval 0 = 0 := by
        simp [W, Polynomial.coeff_zero_eq_eval_zero]
      obtain ⟨U, hU⟩ := Polynomial.dvd_iff_isRoot.mpr hW_eval0
      have hWU : Polynomial.X * U = W := by
        simpa [sub_zero] using hU.symm
      set V₀ := U /ₘ (Polynomial.X + Polynomial.C s)
      have hU_decomp : U = (Polynomial.X + Polynomial.C s) * V₀ + Polynomial.C (U.eval (-s)) := by
        have hrem := Polynomial.modByMonic_add_div U (Polynomial.X - Polynomial.C (-s))
        rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, map_neg, sub_neg_eq_add, add_comm] at hrem
        exact hrem.symm
      have hW_decomp : W = b₁ * V₀ + Polynomial.C (U.eval (-s)) * Polynomial.X := by
        calc
          W = Polynomial.X * U := hWU.symm
          _ = Polynomial.X * ((Polynomial.X + Polynomial.C s) * V₀ +
                Polynomial.C (U.eval (-s))) := by rw [← hU_decomp]
          _ = b₁ * V₀ + Polynomial.C (U.eval (-s)) * Polynomial.X := by
                simp only [b₁]
                ring
      have hW_eval_neg : W.eval (-s) = 0 := by
        have hcomp_eval := congrArg (fun g : Polynomial S ↦ g.eval 0) hW_fix
        rw [Polynomial.eval_comp, hW_eval0] at hcomp_eval
        have hp₁0 : p₁.eval 0 = -s := by simp [p₁]
        rw [hp₁0] at hcomp_eval
        exact hcomp_eval
      have hc_zero : U.eval (-s) = 0 := by
        have hev := congrArg (fun g : Polynomial S ↦ g.eval (-s)) hW_decomp
        rw [hW_eval_neg] at hev
        have hb₁_neg : b₁.eval (-s) = 0 := by simp [b₁]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, hb₁_neg, zero_mul, zero_add,
          Polynomial.eval_C, Polynomial.eval_X] at hev
        exact (mul_eq_zero.mp hev.symm).resolve_right (neg_ne_zero.mpr hs)
      have hW_bV : W = b₁ * V₀ := by
        rw [hW_decomp, hc_zero, map_zero, zero_mul, add_zero]
      have hV₀_ne : V₀ ≠ 0 := by
        intro h0
        apply hW_ne
        rw [hW_bV, h0, mul_zero]
      have hV₀_fix : V₀.comp p₁ = V₀ := by
        apply mul_left_cancel₀ hb₁_ne
        rw [← hb₁_fix, ← Polynomial.mul_comp b₁ V₀ p₁, ← hW_bV, hW_fix, hW_bV, hb₁_fix]
      have hV₀_lt : V₀.natDegree < d := by
        have hprod := Polynomial.natDegree_mul hb₁_ne hV₀_ne
        rw [← hW_bV, show W.natDegree = d from by rw [← hdeg]; exact Polynomial.natDegree_sub_C,
          hb₁_deg] at hprod
        omega
      obtain ⟨G₁, hG₁⟩ := ih V₀.natDegree hV₀_lt V₀ hV₀_fix rfl
      refine ⟨Polynomial.X * G₁ + Polynomial.C (f.coeff 0), ?_⟩
      rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.C_comp,
        hG₁, ← hW_bV, sub_add_cancel]

/-- **Granville's Theorem (2004)**: Over any integral domain `R` (including `ℤ`, `ℚ`, and
characteristic `2`), a polynomial `F(x, y, z) ∈ R[x, y, z]` is invariant under
`φ : z ↦ -(x + y + z)` if and only if `F(x, y, z) = G(x, y, z(x + y + z))` for some
`G ∈ R[x, y][Y]`. -/
theorem granville_invariant_iff_exists_comp (R : Type*) [CommRing R] [IsDomain R]
    (F : MvPolynomial (Fin 3) R) :
    granvilleMap R F = F ↔
      ∃ G : Polynomial (MvPolynomial (Fin 2) R),
        (G.map (MvPolynomial.rename (Fin.last 2).succAbove).toRingHom).eval
          (granvilleGenerator R) = F := by
  constructor
  · intro hF
    set s : MvPolynomial (Fin 2) R := MvPolynomial.X 0 + MvPolynomial.X 1
    have hs : s ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : MvPolynomial (Fin 2) R ↦ p.coeff (Finsupp.single 0 1)) h0
      dsimp only [s] at hc
      have h0c : (0 : MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 1) = 0 := by simp
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h0c] at hc
      change (MvPolynomial.X 0 : MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 1) +
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 1) = 0 at hc
      rw [MvPolynomial.coeff_X, MvPolynomial.coeff_X, ite_eq_left rfl,
        ite_eq_right (fun h ↦ by
          have := Finsupp.ext_iff.mp h 0
          simp at this), add_zero] at hc
      exact one_ne_zero hc
    have hp_eq :
        mvEquiv R 2 (granvillePoly R) = -Polynomial.X - Polynomial.C s := by
      rw [granvillePoly_def, map_neg, map_add, map_add]
      have h0 : mvEquiv R 2 (MvPolynomial.X 0 : MvPolynomial (Fin 3) R) =
          Polynomial.C (MvPolynomial.X 0) :=
        mvEquiv_X_castSucc R 2 (0 : Fin 2)
      have h1 : mvEquiv R 2 (MvPolynomial.X 1 : MvPolynomial (Fin 3) R) =
          Polynomial.C (MvPolynomial.X 1) :=
        mvEquiv_X_castSucc R 2 (1 : Fin 2)
      have h2 : mvEquiv R 2 (MvPolynomial.X 2 : MvPolynomial (Fin 3) R) = Polynomial.X :=
        mvEquiv_X_last R 2
      rw [h0, h1, h2]
      simp only [s, map_add]
      ring
    have hb_eq :
        mvEquiv R 2 (granvilleGenerator R) =
          Polynomial.X * (Polynomial.X + Polynomial.C s) := by
      rw [granvilleGenerator_def, map_mul, map_add, map_add]
      have h0 : mvEquiv R 2 (MvPolynomial.X 0 : MvPolynomial (Fin 3) R) =
          Polynomial.C (MvPolynomial.X 0) :=
        mvEquiv_X_castSucc R 2 (0 : Fin 2)
      have h1 : mvEquiv R 2 (MvPolynomial.X 1 : MvPolynomial (Fin 3) R) =
          Polynomial.C (MvPolynomial.X 1) :=
        mvEquiv_X_castSucc R 2 (1 : Fin 2)
      have h2 : mvEquiv R 2 (MvPolynomial.X 2 : MvPolynomial (Fin 3) R) = Polynomial.X :=
        mvEquiv_X_last R 2
      rw [h0, h1, h2]
      simp only [s, map_add]
      ring
    have hf_fix : (mvEquiv R 2 F).comp (-Polynomial.X - Polynomial.C s) = mvEquiv R 2 F := by
      have h := congrArg (mvEquiv R 2) hF
      rw [granvilleMap_def, mvEquiv_mvVarTransform, varTransform_apply, hp_eq] at h
      exact h
    obtain ⟨G, hG⟩ := granville_univariate_induction hs (mvEquiv R 2 F) hf_fix
    refine ⟨G, ?_⟩
    apply (mvEquiv R 2).injective
    rw [mvEquiv_eval_map_rename, hb_eq, hG]
  · rintro ⟨G, rfl⟩
    induction G using Polynomial.induction_on with
    | C g =>
      rw [Polynomial.map_C, Polynomial.eval_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        granvilleMap_def]
      exact mvVarTransform_rename_succAbove (granvillePoly R) g
    | add f₁ f₂ hf₁ hf₂ =>
      rw [Polynomial.map_add, Polynomial.eval_add, map_add, hf₁, hf₂]
    | monomial k g hk =>
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hk ⊢
      rw [pow_succ, ← mul_assoc, map_mul, hk, granvilleMap_granvilleGenerator]

/-- Over any integral domain `R`, the subalgebra of `R[x, y, z]` invariant under
`z ↦ -(x + y + z)` is generated over `R` by `{x, y, z(x + y + z)}`. -/
theorem granville_invariantSubalgebra_eq_adjoin (R : Type*) [CommRing R] [IsDomain R] :
    mvInvariantSubalgebra (granvillePoly R) =
      Algebra.adjoin R {MvPolynomial.X 0, MvPolynomial.X 1, granvilleGenerator R} := by
  set S : Set (MvPolynomial (Fin 3) R) :=
    {MvPolynomial.X 0, MvPolynomial.X 1, granvilleGenerator R}
  apply le_antisymm
  · intro F hF
    rw [mem_mvInvariantSubalgebra_iff, ← granvilleMap_def] at hF
    obtain ⟨G, rfl⟩ := (granville_invariant_iff_exists_comp R F).mp hF
    refine eval_map_rename_mem_adjoin S (fun i ↦ ?_) ?_ G
    · fin_cases i
      · exact Algebra.subset_adjoin (by simp [S])
      · exact Algebra.subset_adjoin (by simp [S])
    · exact Algebra.subset_adjoin (by simp [S])
  · rw [Algebra.adjoin_le_iff]
    intro y hy
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    change y ∈ mvInvariantSubalgebra (granvillePoly R)
    rw [mem_mvInvariantSubalgebra_iff, ← granvilleMap_def]
    rcases hy with rfl | rfl | rfl
    · exact granvilleMap_X_zero R
    · exact granvilleMap_X_one R
    · exact granvilleMap_granvilleGenerator R

end GranvillesTheorem

end Papers.arxiv_2303_12523
