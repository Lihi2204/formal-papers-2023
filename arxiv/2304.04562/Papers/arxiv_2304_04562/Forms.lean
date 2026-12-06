module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Balestrieri, "Degrees of closed
   points on hypersurfaces", arXiv:2304.04562v2, https://arxiv.org/abs/2304.04562v2, DOI:
   https://doi.org/10.1002/mana.202300160. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.Scheme
public import PaperLib.RingTheory.PolynomialLaw.BaseChange
public import PaperLib.RingTheory.PolynomialLaw.MvPolynomial
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Multiplicity
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import TauCeti.Algebra.Polynomial.BigOperators

/-!
# Preliminaries on Degree-`d` Forms

Formalization of the preliminaries on degree-`d` forms, isotropic and anisotropic forms,
diagonal-fullness, represented units, and function-field properties from Section 2 of
Francesca Balestrieri, *Degrees of closed points on hypersurfaces* (`arXiv:2304.04562`),
under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_04562

open TensorProduct

section ScalarExtension

universe u v

variable {R : Type u} [CommSemiring R] {V : Type*} [AddCommMonoid V] [Module R V]

/-- Scalar extension of an `R`-polynomial law `φ : V →ₚₗ[R] R` to an `S`-polynomial law
`(S ⊗[R] V) →ₚₗ[S] S` for any commutative `R`-algebra `S`. -/
def extendForm (S : Type v) [CommSemiring S] [Algebra R S] (φ : V →ₚₗ[R] R) :
    (S ⊗[R] V) →ₚₗ[S] S :=
  (TensorProduct.AlgebraTensorModule.rid R S S).toLinearMap.toPolynomialLaw.comp
    (φ.baseChange S)

theorem extendForm_def (S : Type v) [CommSemiring S] [Algebra R S] (φ : V →ₚₗ[R] R) :
    extendForm S φ =
      (TensorProduct.AlgebraTensorModule.rid R S S).toLinearMap.toPolynomialLaw.comp
        (φ.baseChange S) := by
  rfl

/-- Evaluation of the scalar extension of `φ : V →ₚₗ[R] R` at `x : S ⊗[R] V`, i.e. the ground
map of `extendForm S φ`. -/
def evalScalar (S : Type*) [CommSemiring S] [Algebra R S] (φ : V →ₚₗ[R] R) (x : S ⊗[R] V) : S :=
  (extendForm S φ).ground x

theorem evalScalar_def (S : Type*) [CommSemiring S] [Algebra R S] (φ : V →ₚₗ[R] R) :
    evalScalar S φ = fun x ↦ (extendForm S φ).ground x := by
  rfl

@[simp]
theorem ground_extendForm (S : Type*) [CommSemiring S] [Algebra R S] (φ : V →ₚₗ[R] R)
    (x : S ⊗[R] V) : (extendForm S φ).ground x = evalScalar S φ x := by
  rfl

theorem evalScalar_eq_rid_toFun (S : Type*) [CommSemiring S] [Algebra R S] (φ : V →ₚₗ[R] R)
    (x : S ⊗[R] V) :
    evalScalar S φ x = TensorProduct.AlgebraTensorModule.rid R S S (φ.toFun S x) := by
  rw [evalScalar_def, extendForm_def]
  dsimp only
  rw [PolynomialLaw.ground_comp_apply, LinearMap.ground_toPolynomialLaw,
    LinearEquiv.coe_toLinearMap, PolynomialLaw.ground_baseChange]

/-- Scalar extension preserves homogeneity of degree `d`. -/
theorem isHomogeneousOfDegree_extendForm (S : Type*) [CommSemiring S] [Algebra R S] {d : ℕ}
    {φ : V →ₚₗ[R] R} (hφ : φ.IsHomogeneousOfDegree d) :
    (extendForm S φ).IsHomogeneousOfDegree d := by
  rw [extendForm_def]
  simpa only [mul_one] using
    (LinearMap.isHomogeneousOfDegree_toPolynomialLaw
      (TensorProduct.AlgebraTensorModule.rid R S S).toLinearMap).comp (hφ.baseChange S)

theorem evalScalar_smul (S : Type*) [CommSemiring S] [Algebra R S] {d : ℕ} {φ : V →ₚₗ[R] R}
    (hφ : φ.IsHomogeneousOfDegree d) (s : S) (x : S ⊗[R] V) :
    evalScalar S φ (s • x) = s ^ d * evalScalar S φ x := by
  rw [← ground_extendForm, (isHomogeneousOfDegree_extendForm S hφ).ground_smul, smul_eq_mul,
    ground_extendForm]

/-- Pure-tensor formula for scalar extension: `φ_S(w ⊗ v) = w^d * algebraMap R S (φ(v))`. -/
theorem extendForm_ground_tmul (S : Type*) [CommSemiring S] [Algebra R S] {d : ℕ} {φ : V →ₚₗ[R] R}
    (hφ : φ.IsHomogeneousOfDegree d) (w : S) (v : V) :
    (extendForm S φ).ground (w ⊗ₜ[R] v) = w ^ d * algebraMap R S (φ.ground v) := by
  have hw : w ⊗ₜ[R] v = w • ((1 : S) ⊗ₜ[R] v) := by
    rw [smul_tmul', smul_eq_mul, mul_one]
  rw [ground_extendForm, evalScalar_eq_rid_toFun, hw, hφ.toFun_smul,
    ← PolynomialLaw.one_tmul_ground, map_smul, TensorProduct.AlgebraTensorModule.rid_tmul,
    smul_eq_mul, Algebra.smul_def, mul_one]

theorem evalScalar_tmul (S : Type*) [CommSemiring S] [Algebra R S] {d : ℕ} {φ : V →ₚₗ[R] R}
    (hφ : φ.IsHomogeneousOfDegree d) (w : S) (v : V) :
    evalScalar S φ (w ⊗ₜ[R] v) = w ^ d * algebraMap R S (φ.ground v) :=
  extendForm_ground_tmul S hφ w v

theorem extendForm_ground_self_one_tmul (φ : V →ₚₗ[R] R) (v : V) :
    (extendForm R φ).ground ((1 : R) ⊗ₜ[R] v) = φ.ground v := by
  rw [ground_extendForm, evalScalar_eq_rid_toFun, ← PolynomialLaw.one_tmul_ground,
    TensorProduct.AlgebraTensorModule.rid_tmul, smul_eq_mul, mul_one]

/-- Identifying `R ⊗[R] V` with `V` via `TensorProduct.lid R V` identifies `extendForm R φ`
with `φ` on ground maps. -/
theorem extendForm_ground_self_lid_symm (φ : V →ₚₗ[R] R) (v : V) :
    (extendForm R φ).ground ((TensorProduct.lid R V).symm v) = φ.ground v := by
  rw [TensorProduct.lid_symm_apply, extendForm_ground_self_one_tmul]

@[simp]
theorem evalScalar_self_eq_ground_lid (φ : V →ₚₗ[R] R) (x : R ⊗[R] V) :
    evalScalar R φ x = φ.ground (TensorProduct.lid R V x) := by
  conv_lhs => rw [← (TensorProduct.lid R V).symm_apply_apply x]
  rw [TensorProduct.lid_symm_apply, ← ground_extendForm, extendForm_ground_self_one_tmul]

/-- Functoriality of `evalScalar` along an `R`-algebra homomorphism `ψ : S →ₐ[R] S'`. -/
@[simp]
theorem evalScalar_rTensor {S S' : Type*} [CommSemiring S] [Algebra R S] [CommSemiring S']
    [Algebra R S'] (ψ : S →ₐ[R] S') (φ : V →ₚₗ[R] R) (x : S ⊗[R] V) :
    evalScalar S' φ (ψ.toLinearMap.rTensor V x) = ψ (evalScalar S φ x) := by
  rw [evalScalar_eq_rid_toFun, evalScalar_eq_rid_toFun, ← φ.isCompat_apply ψ]
  induction φ.toFun S x using TensorProduct.inductionOn with
  | tmul s c =>
    simp [map_smul]
  | add y z hy hz =>
    simp only [map_add, hy, hz]

/-- Coordinate evaluation formula for `evalScalar` with respect to a finite `R`-basis `b`. -/
theorem evalScalar_eq_aeval_mvPolynomialAlgEquiv {ι : Type*} [Fintype ι]
    (b : Module.Basis ι R V) (S : Type*) [CommSemiring S] [Algebra R S] (φ : V →ₚₗ[R] R)
    (x : S ⊗[R] V) :
    evalScalar S φ x =
      MvPolynomial.aeval (fun i ↦ b.coordBaseChange S i x)
        (PolynomialLaw.mvPolynomialAlgEquiv b φ) := by
  let ψ : MvPolynomial ι R →ₐ[R] S := MvPolynomial.aeval (fun i ↦ b.coordBaseChange S i x)
  have hx : ψ.toLinearMap.rTensor V (∑ i : ι, MvPolynomial.X i ⊗ₜ[R] b i) = x := by
    rw [map_sum]
    conv_rhs => rw [← b.sum_coordBaseChange_tmul_eq x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [ψ]
  have h1 := congrArg (TensorProduct.AlgebraTensorModule.rid R S S) (φ.isCompat_apply ψ
    (∑ i : ι, MvPolynomial.X i ⊗ₜ[R] b i))
  rw [hx, ← evalScalar_eq_rid_toFun] at h1
  rw [← h1, PolynomialLaw.mvPolynomialAlgEquiv_apply]
  induction φ.toFun (MvPolynomial ι R) (∑ i : ι, MvPolynomial.X i ⊗ₜ[R] b i) using
    TensorProduct.inductionOn with
  | tmul p c =>
    simp [ψ]
  | add y z hy hz =>
    simp only [map_add, hy, hz]

/-- Tower compatibility of scalar extension along `R → K → L`. -/
@[simp]
theorem evalScalar_extendForm_cancelBaseChange (K L : Type*) [CommSemiring K] [Algebra R K]
    [CommSemiring L] [Algebra R L] [Algebra K L] [IsScalarTower R K L] (φ : V →ₚₗ[R] R)
    (z : L ⊗[K] (K ⊗[R] V)) :
    evalScalar L (extendForm K φ) z =
      evalScalar L φ (TensorProduct.AlgebraTensorModule.cancelBaseChange R K L L V z) := by
  rw [evalScalar_eq_rid_toFun, evalScalar_eq_rid_toFun, extendForm_def,
    PolynomialLaw.toFun_comp_apply, PolynomialLaw.baseChange_toFun,
    LinearMap.toPolynomialLaw_toFun]
  induction φ.toFun L (TensorProduct.AlgebraTensorModule.cancelBaseChange R K L L V z) using
    TensorProduct.inductionOn with
  | tmul l c =>
    simp [Algebra.smul_def, ← IsScalarTower.algebraMap_apply R K L]
  | add a b ha hb =>
    simp only [map_add, ha, hb]

end ScalarExtension

section Isotropy

universe u

variable {k : Type u} [CommSemiring k] {V : Type*} [AddCommMonoid V] [Module k V]

/-- A polynomial law `φ : M →ₚₗ[R] R` is isotropic if `φ.ground v = 0` for some `v ≠ 0`. -/
def IsIsotropic {R : Type u} [CommSemiring R] {M : Type*} [AddCommMonoid M] [Module R M]
    (φ : M →ₚₗ[R] R) : Prop :=
  ∃ v : M, v ≠ 0 ∧ φ.ground v = 0

theorem isIsotropic_def {R : Type u} [CommSemiring R] {M : Type*} [AddCommMonoid M] [Module R M]
    (φ : M →ₚₗ[R] R) : IsIsotropic φ = ∃ v : M, v ≠ 0 ∧ φ.ground v = 0 := by
  rfl

theorem isIsotropic_iff {R : Type u} [CommSemiring R] {M : Type*} [AddCommMonoid M] [Module R M]
    (φ : M →ₚₗ[R] R) : IsIsotropic φ ↔ ∃ v : M, v ≠ 0 ∧ φ.ground v = 0 := by
  rfl

/-- A polynomial law `φ : M →ₚₗ[R] R` is anisotropic if `φ.ground v = 0` implies `v = 0`. -/
def IsAnisotropic {R : Type u} [CommSemiring R] {M : Type*} [AddCommMonoid M] [Module R M]
    (φ : M →ₚₗ[R] R) : Prop :=
  ∀ v : M, φ.ground v = 0 → v = 0

theorem isAnisotropic_def {R : Type u} [CommSemiring R] {M : Type*} [AddCommMonoid M]
    [Module R M] (φ : M →ₚₗ[R] R) : IsAnisotropic φ = ∀ v : M, φ.ground v = 0 → v = 0 := by
  rfl

theorem isAnisotropic_iff {R : Type u} [CommSemiring R] {M : Type*} [AddCommMonoid M]
    [Module R M] (φ : M →ₚₗ[R] R) : IsAnisotropic φ ↔ ∀ v : M, φ.ground v = 0 → v = 0 := by
  rfl

@[simp]
theorem not_isIsotropic_iff_isAnisotropic {R : Type u} [CommSemiring R] {M : Type*}
    [AddCommMonoid M] [Module R M] (φ : M →ₚₗ[R] R) :
    ¬ IsIsotropic φ ↔ IsAnisotropic φ := by
  simp only [isIsotropic_iff, isAnisotropic_iff, not_exists, not_and]
  exact ⟨fun h v hv ↦ by_contra fun hne ↦ h v hne hv, fun h v hne hv ↦ hne (h v hv)⟩

@[simp]
theorem not_isAnisotropic_iff_isIsotropic {R : Type u} [CommSemiring R] {M : Type*}
    [AddCommMonoid M] [Module R M] (φ : M →ₚₗ[R] R) :
    ¬ IsAnisotropic φ ↔ IsIsotropic φ := by
  rw [← not_isIsotropic_iff_isAnisotropic, not_not]

/-- `φ : V →ₚₗ[k] k` is isotropic over `K` if its scalar extension `extendForm K φ` is
isotropic. -/
def IsIsotropicOver (K : Type*) [CommSemiring K] [Algebra k K] (φ : V →ₚₗ[k] k) : Prop :=
  IsIsotropic (extendForm K φ)

theorem isIsotropicOver_def (K : Type*) [CommSemiring K] [Algebra k K] (φ : V →ₚₗ[k] k) :
    IsIsotropicOver K φ = IsIsotropic (extendForm K φ) := by
  rfl

theorem isIsotropicOver_iff (K : Type*) [CommSemiring K] [Algebra k K] (φ : V →ₚₗ[k] k) :
    IsIsotropicOver K φ ↔ ∃ v : K ⊗[k] V, v ≠ 0 ∧ evalScalar K φ v = 0 := by
  rw [isIsotropicOver_def, isIsotropic_iff]
  simp only [ground_extendForm]

/-- `φ : V →ₚₗ[k] k` is anisotropic over `K` if its scalar extension `extendForm K φ` is
anisotropic. -/
def IsAnisotropicOver (K : Type*) [CommSemiring K] [Algebra k K] (φ : V →ₚₗ[k] k) : Prop :=
  IsAnisotropic (extendForm K φ)

theorem isAnisotropicOver_def (K : Type*) [CommSemiring K] [Algebra k K] (φ : V →ₚₗ[k] k) :
    IsAnisotropicOver K φ = IsAnisotropic (extendForm K φ) := by
  rfl

theorem isAnisotropicOver_iff (K : Type*) [CommSemiring K] [Algebra k K] (φ : V →ₚₗ[k] k) :
    IsAnisotropicOver K φ ↔ ∀ v : K ⊗[k] V, evalScalar K φ v = 0 → v = 0 := by
  rw [isAnisotropicOver_def, isAnisotropic_iff]
  simp only [ground_extendForm]

@[simp]
theorem not_isIsotropicOver_iff_isAnisotropicOver (K : Type*) [CommSemiring K] [Algebra k K]
    (φ : V →ₚₗ[k] k) : ¬ IsIsotropicOver K φ ↔ IsAnisotropicOver K φ := by
  rw [isIsotropicOver_def, isAnisotropicOver_def, not_isIsotropic_iff_isAnisotropic]

@[simp]
theorem not_isAnisotropicOver_iff_isIsotropicOver (K : Type*) [CommSemiring K] [Algebra k K]
    (φ : V →ₚₗ[k] k) : ¬ IsAnisotropicOver K φ ↔ IsIsotropicOver K φ := by
  rw [← not_isIsotropicOver_iff_isAnisotropicOver, not_not]

@[simp]
theorem isIsotropicOver_self_iff (φ : V →ₚₗ[k] k) : IsIsotropicOver k φ ↔ IsIsotropic φ := by
  rw [isIsotropicOver_iff, isIsotropic_iff]
  constructor
  · rintro ⟨v, hv0, hvev⟩
    refine ⟨TensorProduct.lid k V v, ?_, ?_⟩
    · intro h
      exact hv0 ((TensorProduct.lid k V).injective (h.trans (map_zero _).symm))
    · rwa [← evalScalar_self_eq_ground_lid]
  · rintro ⟨v, hv0, hvev⟩
    refine ⟨(TensorProduct.lid k V).symm v, ?_, ?_⟩
    · intro h
      exact hv0 ((TensorProduct.lid k V).symm.injective (h.trans (map_zero _).symm))
    · simpa only [evalScalar_self_eq_ground_lid, LinearEquiv.apply_symm_apply] using hvev

@[simp]
theorem isAnisotropicOver_self_iff (φ : V →ₚₗ[k] k) :
    IsAnisotropicOver k φ ↔ IsAnisotropic φ := by
  rw [← not_isIsotropicOver_iff_isAnisotropicOver, isIsotropicOver_self_iff,
    not_isIsotropic_iff_isAnisotropic]

/-- Monotonicity of isotropy along any `k`-algebra map `ψ : K →ₐ[k] L` between fields. -/
theorem IsIsotropicOver.of_algHom {F : Type u} [Field F] {W : Type*} [AddCommGroup W] [Module F W]
    {K L : Type*} [Field K] [Algebra F K] [Field L] [Algebra F L]
    (ψ : K →ₐ[F] L) {φ : W →ₚₗ[F] F} (h : IsIsotropicOver K φ) : IsIsotropicOver L φ := by
  obtain ⟨v, hv0, hvev⟩ := (isIsotropicOver_iff K φ).mp h
  refine (isIsotropicOver_iff L φ).mpr ⟨ψ.toLinearMap.rTensor W v, ?_, ?_⟩
  · have hinj : Function.Injective (ψ.toLinearMap.rTensor W) :=
      Module.Flat.rTensor_preserves_injective_linearMap ψ.toLinearMap ψ.injective
    exact fun hzero ↦ hv0 (hinj (hzero.trans (map_zero _).symm))
  · rw [evalScalar_rTensor, hvev, map_zero]

/-- Tower transitivity of isotropy over `k → E → K`. -/
@[simp]
theorem isIsotropicOver_extendForm_iff (E K : Type*) [CommSemiring E] [Algebra k E]
    [CommSemiring K] [Algebra k K] [Algebra E K] [IsScalarTower k E K] (φ : V →ₚₗ[k] k) :
    IsIsotropicOver K (extendForm E φ) ↔ IsIsotropicOver K φ := by
  rw [isIsotropicOver_iff, isIsotropicOver_iff]
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange k E K K V
  constructor
  · rintro ⟨z, hz0, hzev⟩
    refine ⟨e z, fun h ↦ hz0 (e.injective (h.trans (map_zero e).symm)), ?_⟩
    rwa [← evalScalar_extendForm_cancelBaseChange]
  · rintro ⟨w, hw0, hwev⟩
    refine ⟨e.symm w, fun h ↦ hw0 (e.symm.injective (h.trans (map_zero e.symm).symm)), ?_⟩
    simpa only [evalScalar_extendForm_cancelBaseChange, LinearEquiv.apply_symm_apply, e] using
      hwev

end Isotropy

section HypersurfaceEquivalence

universe u

/-- Degree-`d` form on `Fin (N + 1) → k` associated to a multivariate polynomial
`F : MvPolynomial (Fin (N + 1)) k`. -/
def formOfMvPolynomial {k : Type u} [CommSemiring k] {N : ℕ}
    (F : MvPolynomial (Fin (N + 1)) k) : ((Fin (N + 1) → k) →ₚₗ[k] k) :=
  (PolynomialLaw.mvPolynomialAlgEquiv (Pi.basisFun k (Fin (N + 1)))).symm F

theorem formOfMvPolynomial_def {k : Type u} [CommSemiring k] {N : ℕ}
    (F : MvPolynomial (Fin (N + 1)) k) :
    formOfMvPolynomial F =
      (PolynomialLaw.mvPolynomialAlgEquiv (Pi.basisFun k (Fin (N + 1)))).symm F := by
  rfl

@[simp]
theorem mvPolynomialAlgEquiv_formOfMvPolynomial {k : Type u} [CommSemiring k] {N : ℕ}
    (F : MvPolynomial (Fin (N + 1)) k) :
    PolynomialLaw.mvPolynomialAlgEquiv (Pi.basisFun k (Fin (N + 1)))
      (formOfMvPolynomial F) = F := by
  rw [formOfMvPolynomial_def, AlgEquiv.apply_symm_apply]

@[simp]
theorem isHomogeneousOfDegree_formOfMvPolynomial_iff {k : Type u} [CommSemiring k] {N d : ℕ}
    (F : MvPolynomial (Fin (N + 1)) k) :
    (formOfMvPolynomial F).IsHomogeneousOfDegree d ↔ F.IsHomogeneous d := by
  rw [← PolynomialLaw.isHomogeneous_mvPolynomialAlgEquiv_iff (Pi.basisFun k (Fin (N + 1))),
    mvPolynomialAlgEquiv_formOfMvPolynomial]

@[simp]
theorem evalScalar_formOfMvPolynomial {k : Type u} [CommSemiring k] {N : ℕ}
    (F : MvPolynomial (Fin (N + 1)) k) (S : Type*) [CommSemiring S] [Algebra k S]
    (x : S ⊗[k] (Fin (N + 1) → k)) :
    evalScalar S (formOfMvPolynomial F) x =
      MvPolynomial.aeval (fun i ↦ (Pi.basisFun k (Fin (N + 1))).coordBaseChange S i x) F := by
  rw [evalScalar_eq_aeval_mvPolynomialAlgEquiv (Pi.basisFun k (Fin (N + 1))),
    mvPolynomialAlgEquiv_formOfMvPolynomial]

/-- Remark 2.3 (zero-set version, universe-polymorphic in `K`): `V_ℙ(F)(K)` is nonempty iff
`formOfMvPolynomial F` is isotropic over `K`. -/
theorem nonempty_projectiveZeroSet_iff_isIsotropicOver {k : Type u} [Field k] {N d : ℕ}
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (K : Type*) [Field K]
    [Algebra k K] :
    (F.projectiveZeroSet K).Nonempty ↔ IsIsotropicOver K (formOfMvPolynomial F) := by
  let b := Pi.basisFun k (Fin (N + 1))
  rw [isIsotropicOver_iff]
  constructor
  · rintro ⟨pt, hpt⟩
    refine ⟨∑ i : Fin (N + 1), pt.rep i ⊗ₜ[k] b i, ?_, ?_⟩
    · intro hzero
      apply pt.rep_ne_zero
      ext i
      have hi := congrArg (b.coordBaseChange K i) hzero
      rw [b.coordBaseChange_sum_tmul, map_zero] at hi
      exact hi
    · rw [evalScalar_formOfMvPolynomial]
      have hcoord : (fun i ↦ b.coordBaseChange K i (∑ j : Fin (N + 1), pt.rep j ⊗ₜ[k] b j)) =
          pt.rep := by
        ext i
        exact b.coordBaseChange_sum_tmul K pt.rep i
      rw [hcoord]
      exact (hF.mem_projectiveZeroSet_iff_aeval_rep pt).mp hpt
  · rintro ⟨x, hx0, hxev⟩
    let v : Fin (N + 1) → K := fun i ↦ b.coordBaseChange K i x
    have hv0 : v ≠ 0 := by
      intro hv
      apply hx0
      rw [← b.sum_coordBaseChange_tmul_eq x]
      exact Finset.sum_eq_zero fun i _ ↦ by
        change v i ⊗ₜ[k] b i = 0
        rw [hv, Pi.zero_apply, zero_tmul]
    refine ⟨Projectivization.mk K v hv0, (hF.mem_projectiveZeroSet_mk_iff hv0).mpr ?_⟩
    rw [evalScalar_formOfMvPolynomial] at hxev
    exact hxev

/-- Remark 2.3 (scheme rational-point version): the hypersurface `V(F) ⊂ ℙ^N_k` has a `K`-rational
point iff `formOfMvPolynomial F` is isotropic over `K`. -/
theorem nonempty_rationalPoint_projectiveHypersurface_iff_isIsotropicOver {k : Type u} [Field k]
    {N d : ℕ} {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (K : Type u)
    [Field K] [Algebra k K] :
    Nonempty ((TauCeti.AlgebraicGeometry.projectiveHypersurface hF ↘
      AlgebraicGeometry.Spec (.of k)).RationalPoint K) ↔
      IsIsotropicOver K (formOfMvPolynomial F) := by
  rw [← nonempty_projectiveZeroSet_iff_isIsotropicOver hF K]
  exact ⟨fun ⟨pt⟩ ↦ ⟨TauCeti.AlgebraicGeometry.projectiveHypersurface.rationalPointEquiv hF K pt,
    (TauCeti.AlgebraicGeometry.projectiveHypersurface.rationalPointEquiv hF K pt).2⟩,
    fun ⟨pt, hpt⟩ ↦
      ⟨(TauCeti.AlgebraicGeometry.projectiveHypersurface.rationalPointEquiv hF K).symm ⟨pt, hpt⟩⟩⟩

end HypersurfaceEquivalence

section DiagonalFull

universe u

variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- Definition 2.4 (`\label{diagfull}`): a form `φ : V →ₚₗ[k] k` of degree `d` is diagonal-full
with respect to a finite `k`-basis `b` if each pure power `X_i^d` has nonzero coefficient. -/
def IsDiagonalFull {ι : Type*} [Fintype ι] (b : Module.Basis ι k V) (d : ℕ)
    (φ : V →ₚₗ[k] k) : Prop :=
  ∀ i : ι, PolynomialLaw.coeff k k b φ (Finsupp.single i d) ≠ 0

theorem isDiagonalFull_def {ι : Type*} [Fintype ι] (b : Module.Basis ι k V) (d : ℕ)
    (φ : V →ₚₗ[k] k) :
    IsDiagonalFull b d φ = ∀ i : ι, PolynomialLaw.coeff k k b φ (Finsupp.single i d) ≠ 0 := by
  rfl

@[simp]
theorem isDiagonalFull_iff {ι : Type*} [Fintype ι] (b : Module.Basis ι k V) (d : ℕ)
    (φ : V →ₚₗ[k] k) :
    IsDiagonalFull b d φ ↔ ∀ i : ι, PolynomialLaw.coeff k k b φ (Finsupp.single i d) ≠ 0 := by
  rfl

/-- Polynomial version of Definition 2.4: `F` has nonzero coefficient at every `X_i^d`. -/
def IsDiagonalFullPoly {ι : Type*} (d : ℕ) (F : MvPolynomial ι k) : Prop :=
  ∀ i : ι, F.coeff (Finsupp.single i d) ≠ 0

theorem isDiagonalFullPoly_def {ι : Type*} (d : ℕ) (F : MvPolynomial ι k) :
    IsDiagonalFullPoly d F = ∀ i : ι, F.coeff (Finsupp.single i d) ≠ 0 := by
  rfl

@[simp]
theorem isDiagonalFullPoly_iff {ι : Type*} (d : ℕ) (F : MvPolynomial ι k) :
    IsDiagonalFullPoly d F ↔ ∀ i : ι, F.coeff (Finsupp.single i d) ≠ 0 := by
  rfl

theorem isDiagonalFull_iff_isDiagonalFullPoly {ι : Type*} [Fintype ι] (b : Module.Basis ι k V)
    (d : ℕ) (φ : V →ₚₗ[k] k) :
    IsDiagonalFull b d φ ↔ IsDiagonalFullPoly d (PolynomialLaw.mvPolynomialAlgEquiv b φ) := by
  simp only [isDiagonalFull_iff, isDiagonalFullPoly_iff, PolynomialLaw.coeff_mvPolynomialAlgEquiv]

/-- For a degree-`d` homogeneous polynomial law `φ`, `φ(b i)` equals the `X_i^d` coefficient. -/
theorem ground_basis_eq_coeff_single {ι : Type*} [Fintype ι]
    (b : Module.Basis ι k V) {d : ℕ} {φ : V →ₚₗ[k] k} (hφ : φ.IsHomogeneousOfDegree d) (i : ι) :
    φ.ground (b i) = PolynomialLaw.coeff k k b φ (Finsupp.single i d) := by
  classical
  conv_lhs => rw [← PolynomialLaw.ofCoeff_coeff b φ]
  rw [PolynomialLaw.ground_ofCoeff]
  have hterm (e : ι →₀ ℕ) (he : e ∈ (PolynomialLaw.coeff k k b φ).support) :
      (∏ j : ι, b.repr (b i) j ^ e j) • PolynomialLaw.coeff k k b φ e =
        if e = Finsupp.single i d then
          PolynomialLaw.coeff k k b φ (Finsupp.single i d)
        else 0 := by
    have hsum : ∑ j : ι, e j = d := by
      by_contra hne
      exact (Finsupp.mem_support_iff.mp he) (hφ.coeff_eq_zero b hne)
    by_cases heq : e = Finsupp.single i d
    · subst heq
      have hprod : ∏ j : ι, b.repr (b i) j ^ (Finsupp.single i d) j = 1 :=
        Finset.prod_eq_one fun j _ ↦ by
          by_cases hji : j = i
          · subst hji
            simp [Module.Basis.repr_self]
          · simp [Finsupp.single_eq_of_ne hji]
      rw [hprod, one_smul, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]
      have hne0 : ∃ j : ι, j ≠ i ∧ e j ≠ 0 := by
        by_contra hnone
        push Not at hnone
        apply heq
        ext j
        by_cases hji : j = i
        · subst hji
          rw [Finsupp.single_eq_same, ← hsum]
          exact (Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun l _ hlj ↦
            hnone l hlj).symm
        · rw [Finsupp.single_eq_of_ne hji]
          exact hnone j hji
      obtain ⟨j, hji, hej⟩ := hne0
      have hzero : ∏ l : ι, b.repr (b i) l ^ e l = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by
          rw [b.repr_self, Finsupp.single_eq_of_ne hji, zero_pow hej])
      rw [hzero, zero_smul]
  rw [Finsupp.sum]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hmem : Finsupp.single i d ∈ (PolynomialLaw.coeff k k b φ).support
  · exact ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem), Finsupp.notMem_support_iff.mp hmem]

/-- Remark 2.5 (`\label{alreadyiso}`): if a degree-`d` form `φ` is not diagonal-full, then `φ` is
already isotropic (witnessed by the missing basis vector `b i`). -/
theorem isIsotropic_of_not_isDiagonalFull {ι : Type*} [Fintype ι] (b : Module.Basis ι k V) {d : ℕ}
    {φ : V →ₚₗ[k] k} (hφ : φ.IsHomogeneousOfDegree d) (hnd : ¬ IsDiagonalFull b d φ) :
    IsIsotropic φ := by
  classical
  simp only [isDiagonalFull_iff, not_forall, not_not] at hnd
  obtain ⟨i, hi⟩ := hnd
  refine (isIsotropic_iff φ).mpr ⟨b i, b.ne_zero i, ?_⟩
  rw [ground_basis_eq_coeff_single b hφ i, hi]

/-- Contrapositive form of Remark 2.5: every anisotropic degree-`d` form is diagonal-full. -/
theorem IsAnisotropic.isDiagonalFull {ι : Type*} [Fintype ι] (b : Module.Basis ι k V) {d : ℕ}
    {φ : V →ₚₗ[k] k} (hφ : φ.IsHomogeneousOfDegree d) (haniso : IsAnisotropic φ) :
    IsDiagonalFull b d φ := by
  by_contra hnd
  exact (not_isIsotropic_iff_isAnisotropic φ).mpr haniso
    (isIsotropic_of_not_isDiagonalFull b hφ hnd)

end DiagonalFull

section RepresentedUnits

universe u

variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- Definition 2.6: `D(φ_K) ⊂ Kˣ` is the set of nonzero values represented by `φ_K` on
`K ⊗[k] V`. -/
def representedUnits (K : Type*) [Field K] [Algebra k K] (φ : V →ₚₗ[k] k) : Set Kˣ :=
  {u : Kˣ | ∃ w : K ⊗[k] V, evalScalar K φ w = (u : K)}

theorem representedUnits_def (K : Type*) [Field K] [Algebra k K] (φ : V →ₚₗ[k] k) :
    representedUnits K φ = {u : Kˣ | ∃ w : K ⊗[k] V, evalScalar K φ w = (u : K)} := by
  rfl

@[simp]
theorem mem_representedUnits_iff (K : Type*) [Field K] [Algebra k K] (φ : V →ₚₗ[k] k) (u : Kˣ) :
    u ∈ representedUnits K φ ↔ ∃ w : K ⊗[k] V, evalScalar K φ w = (u : K) := by
  rfl

/-- Definition 2.6: `⟨D(φ_K)⟩ ≤ Kˣ` is the submonoid generated by `D(φ_K)`. -/
def representedSubmonoid (K : Type*) [Field K] [Algebra k K] (φ : V →ₚₗ[k] k) : Submonoid Kˣ :=
  Submonoid.closure (representedUnits K φ)

theorem representedSubmonoid_def (K : Type*) [Field K] [Algebra k K] (φ : V →ₚₗ[k] k) :
    representedSubmonoid K φ = Submonoid.closure (representedUnits K φ) := by
  rfl

@[simp]
theorem subset_representedSubmonoid (K : Type*) [Field K] [Algebra k K] (φ : V →ₚₗ[k] k) :
    representedUnits K φ ⊆ representedSubmonoid K φ :=
  Submonoid.subset_closure

theorem mem_representedSubmonoid_of_evalScalar {K : Type*} [Field K] [Algebra k K]
    {φ : V →ₚₗ[k] k} {w : K ⊗[k] V} {u : Kˣ} (hw : evalScalar K φ w = (u : K)) :
    u ∈ representedSubmonoid K φ :=
  subset_representedSubmonoid K φ ⟨w, hw⟩

end RepresentedUnits

section Lemma27

universe u

private theorem exists_factor_coprime_dvd_evalScalar {k : Type u} [Field k] {V : Type*}
    [AddCommGroup V] [Module k V] {d : ℕ} {φ : V →ₚₗ[k] k}
    {p : Polynomial k} (hp : Prime p) {w : Multiset (Polynomial k ⊗[k] V)} {h q : Polynomial k}
    (hh : h ≠ 0) (hq : q ≠ 0) (hcop : Nat.Coprime (multiplicity p q) d)
    (h2 : 2 ≤ d) (heq : q * h ^ d = (w.map (evalScalar (Polynomial k) φ)).prod)
    (hw : ∀ x ∈ w, evalScalar (Polynomial k) φ x ≠ 0) :
    ∃ x ∈ w, ¬ d ∣ multiplicity p (evalScalar (Polynomial k) φ x) := by
  classical
  have hfinq : FiniteMultiplicity p q := FiniteMultiplicity.of_prime_left hp hq
  have hfinh : FiniteMultiplicity p h := FiniteMultiplicity.of_prime_left hp hh
  have hfin_lhs : FiniteMultiplicity p (q * h ^ d) :=
    hp.finiteMultiplicity_mul hfinq (hfinh.pow hp)
  have hmult_lhs : multiplicity p (q * h ^ d) = multiplicity p q + d * multiplicity p h := by
    rw [multiplicity_mul hp hfin_lhs, multiplicity_pow hp]
  have hmult_prod :
      ∀ s : Multiset (Polynomial k ⊗[k] V),
        (∀ x ∈ s, evalScalar (Polynomial k) φ x ≠ 0) →
        multiplicity p (s.map (evalScalar (Polynomial k) φ)).prod =
          (s.map fun x ↦ multiplicity p (evalScalar (Polynomial k) φ x)).sum := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty =>
      simp [multiplicity_eq_zero_of_not_dvd (fun hp1 ↦ hp.not_isUnit (isUnit_of_dvd_one hp1))]
    | @cons a t ih =>
      simp only [Multiset.mem_cons, forall_eq_or_imp] at hs
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
      have hfina : FiniteMultiplicity p (evalScalar (Polynomial k) φ a) :=
        FiniteMultiplicity.of_prime_left hp hs.1
      have hprod_ne : (t.map (evalScalar (Polynomial k) φ)).prod ≠ 0 := by
        refine Multiset.prod_ne_zero ?_
        intro h0
        obtain ⟨x, hxt, hx0⟩ := Multiset.mem_map.mp h0
        exact hs.2 x hxt hx0
      have hfint : FiniteMultiplicity p (t.map (evalScalar (Polynomial k) φ)).prod :=
        FiniteMultiplicity.of_prime_left hp hprod_ne
      rw [multiplicity_mul hp (hp.finiteMultiplicity_mul hfina hfint), ih hs.2]
  have hmult_eq :
      multiplicity p q + d * multiplicity p h =
        (w.map fun x ↦ multiplicity p (evalScalar (Polynomial k) φ x)).sum := by
    rw [← hmult_lhs, heq, hmult_prod w hw]
  by_contra hnone
  push Not at hnone
  have hdvd_sum : d ∣ (w.map fun x ↦ multiplicity p (evalScalar (Polynomial k) φ x)).sum := by
    apply Multiset.dvd_sum
    intro m hm
    obtain ⟨x, hxw, rfl⟩ := Multiset.mem_map.mp hm
    exact hnone x hxw
  rw [← hmult_eq] at hdvd_sum
  have hdvd_q : d ∣ multiplicity p q := (Nat.dvd_add_left ⟨multiplicity p h, rfl⟩).mp hdvd_sum
  have hd1 : d ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd_q dvd_rfl
  have hd_eq1 : d = 1 := Nat.dvd_one.mp hd1
  omega

private theorem adjoinRoot_isotropic_of_not_dvd_mult {k : Type u} [Field k] {V : Type*}
    [AddCommGroup V] [Module k V] [Module.Finite k V] {d : ℕ} (hd : 2 ≤ d)
    {φ : V →ₚₗ[k] k} (hφ : φ.IsHomogeneousOfDegree d) {p : Polynomial k} (hp : Irreducible p)
    (v : Polynomial k ⊗[k] V) (hvne : evalScalar (Polynomial k) φ v ≠ 0)
    (hndvd : ¬ d ∣ multiplicity p (evalScalar (Polynomial k) φ v)) :
    IsIsotropicOver (AdjoinRoot p) φ := by
  classical
  have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
  let b := Module.finBasis k V
  have hsome_ne0 : ∃ i, b.coordBaseChange (Polynomial k) i v ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hv0 : v = 0 := by
      rw [← b.sum_coordBaseChange_tmul_eq v]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hnone i, zero_tmul]
    apply hvne
    rw [hv0, ← zero_smul (Polynomial k) (0 : Polynomial k ⊗[k] V), evalScalar_smul _ hφ,
      zero_pow (by omega : d ≠ 0), zero_mul]
  let S : Finset (Fin (Module.finrank k V)) :=
    Finset.univ.filter fun i ↦ b.coordBaseChange (Polynomial k) i v ≠ 0
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hsome_ne0
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let m : Fin (Module.finrank k V) → ℕ :=
    fun i ↦ multiplicity p (b.coordBaseChange (Polynomial k) i v)
  obtain ⟨i₀, hi₀S, hi₀min⟩ := S.exists_min_image m hSne
  have hi₀_ne : b.coordBaseChange (Polynomial k) i₀ v ≠ 0 := (Finset.mem_filter.mp hi₀S).2
  let kmin := m i₀
  have hdvd_coord : ∀ i, p ^ kmin ∣ b.coordBaseChange (Polynomial k) i v := by
    intro i
    by_cases hi : b.coordBaseChange (Polynomial k) i v = 0
    · rw [hi]
      exact dvd_zero _
    · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hle : kmin ≤ m i := hi₀min i hiS
      exact (pow_dvd_pow p hle).trans (pow_multiplicity_dvd p _)
  let c : Fin (Module.finrank k V) → Polynomial k := fun i ↦ Classical.choose (hdvd_coord i)
  have hc_spec : ∀ i, b.coordBaseChange (Polynomial k) i v = p ^ kmin * c i :=
    fun i ↦ Classical.choose_spec (hdvd_coord i)
  have hnot_dvd_ci₀ : ¬ p ∣ c i₀ := by
    intro hdvd
    have hfin : FiniteMultiplicity p (b.coordBaseChange (Polynomial k) i₀ v) :=
      FiniteMultiplicity.of_prime_left hp_prime hi₀_ne
    apply hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self kmin)
    obtain ⟨r, hr⟩ := hdvd
    refine ⟨r, ?_⟩
    rw [hc_spec i₀, hr, pow_succ, mul_assoc]
  let v' : Polynomial k ⊗[k] V := ∑ i, c i ⊗ₜ[k] b i
  have hv_eq : v = p ^ kmin • v' := by
    conv_lhs => rw [← b.sum_coordBaseChange_tmul_eq v]
    simp_rw [hc_spec, v', Finset.smul_sum, smul_tmul', smul_eq_mul]
  have hv'_div : p ∣ evalScalar (Polynomial k) φ v' := by
    have hev :
        evalScalar (Polynomial k) φ v = p ^ (d * kmin) * evalScalar (Polynomial k) φ v' := by
      conv_lhs => rw [hv_eq, evalScalar_smul (Polynomial k) hφ, ← pow_mul, mul_comm kmin d]
    have hv'_ne : evalScalar (Polynomial k) φ v' ≠ 0 := by
      rw [hev] at hvne
      exact right_ne_zero_of_mul hvne
    have hfin_lhs : FiniteMultiplicity p (p ^ (d * kmin) * evalScalar (Polynomial k) φ v') :=
      hp_prime.finiteMultiplicity_mul ((FiniteMultiplicity.of_prime_left hp_prime
        hp_prime.ne_zero).pow hp_prime) (FiniteMultiplicity.of_prime_left hp_prime hv'_ne)
    have hmult :
        multiplicity p (evalScalar (Polynomial k) φ v) =
          d * kmin + multiplicity p (evalScalar (Polynomial k) φ v') := by
      rw [hev, multiplicity_mul hp_prime hfin_lhs,
        multiplicity_pow_self hp_prime.ne_zero hp_prime.not_isUnit]
    have hpos : 0 < multiplicity p (evalScalar (Polynomial k) φ v') := by
      by_contra h0
      have hz : multiplicity p (evalScalar (Polynomial k) φ v') = 0 := Nat.eq_zero_of_not_pos h0
      rw [hz, add_zero] at hmult
      exact hndvd (hmult ▸ ⟨kmin, rfl⟩)
    have h1 : p ^ 1 ∣ evalScalar (Polynomial k) φ v' :=
      (pow_dvd_pow p hpos).trans (pow_multiplicity_dvd p _)
    simpa only [pow_one] using h1
  let ψ : Polynomial k →ₐ[k] AdjoinRoot p := AdjoinRoot.mkₐ p
  refine (isIsotropicOver_iff (AdjoinRoot p) φ).mpr ⟨ψ.toLinearMap.rTensor V v', ?_, ?_⟩
  · intro hzero
    apply hnot_dvd_ci₀
    have hi₀ := congrArg (b.coordBaseChange (AdjoinRoot p) i₀) hzero
    rw [b.coordBaseChange_rTensor, map_zero, b.coordBaseChange_sum_tmul] at hi₀
    exact AdjoinRoot.mk_eq_zero.mp hi₀
  · rw [evalScalar_rTensor]
    exact AdjoinRoot.mk_eq_zero.mpr hv'_div

private theorem clearDenom_ratFunc_tensor {k : Type u} [Field k] {V : Type*} [AddCommGroup V]
    [Module k V] [Module.Finite k V] (z : RatFunc k ⊗[k] V) :
    ∃ (h : Polynomial k) (v : Polynomial k ⊗[k] V),
      h ≠ 0 ∧ algebraMap (Polynomial k) (RatFunc k) h • z =
        (IsScalarTower.toAlgHom k (Polynomial k) (RatFunc k)).toLinearMap.rTensor V v := by
  classical
  let b := Module.finBasis k V
  let denomProd : Polynomial k := ∏ i : Fin (Module.finrank k V),
    (b.coordBaseChange (RatFunc k) i z).denom
  have hdenom_ne : denomProd ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
    RatFunc.denom_ne_zero _
  let coordNum : Fin (Module.finrank k V) → Polynomial k := fun i ↦
    (b.coordBaseChange (RatFunc k) i z).num *
      ∏ j ∈ Finset.univ.erase i, (b.coordBaseChange (RatFunc k) j z).denom
  have hcoord : ∀ i,
      algebraMap (Polynomial k) (RatFunc k) (coordNum i) =
        algebraMap (Polynomial k) (RatFunc k) denomProd * b.coordBaseChange (RatFunc k) i z := by
    intro i
    have hsplit : denomProd = (b.coordBaseChange (RatFunc k) i z).denom *
        ∏ j ∈ Finset.univ.erase i, (b.coordBaseChange (RatFunc k) j z).denom := by
      change (∏ j, (b.coordBaseChange (RatFunc k) j z).denom) = _
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (b.coordBaseChange (RatFunc k) j z).denom)
        (Finset.mem_univ i)]
    have hnum_denom :
        algebraMap (Polynomial k) (RatFunc k) ((b.coordBaseChange (RatFunc k) i z).num) =
          algebraMap (Polynomial k) (RatFunc k) ((b.coordBaseChange (RatFunc k) i z).denom) *
            b.coordBaseChange (RatFunc k) i z := by
      have hd_ne : algebraMap (Polynomial k) (RatFunc k)
          ((b.coordBaseChange (RatFunc k) i z).denom) ≠ 0 :=
        RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)
      have hnd := congrArg (algebraMap (Polynomial k) (RatFunc k)
        ((b.coordBaseChange (RatFunc k) i z).denom) * ·)
        (RatFunc.num_div_denom (b.coordBaseChange (RatFunc k) i z))
      rw [mul_div_cancel₀ _ hd_ne] at hnd
      exact hnd
    simp only [coordNum, map_mul]
    rw [hnum_denom, hsplit, map_mul]
    ring
  let v : Polynomial k ⊗[k] V := ∑ i, coordNum i ⊗ₜ[k] b i
  refine ⟨denomProd, v, hdenom_ne, ?_⟩
  conv_lhs => rw [← b.sum_coordBaseChange_tmul_eq z]
  rw [Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_tmul', smul_eq_mul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
    IsScalarTower.toAlgHom_apply, hcoord i]

/-- Lemma 2.7 (`\label{lemma1}`), sharp repaired version for `2 ≤ d`: if `a * f` belongs to the
multiplicative submonoid `⟨D(φ_{k(t)})⟩` for `a ∈ kˣ` and `f ∈ k[t]` non-constant, and `p` is an
irreducible polynomial whose multiplicity in `f` is coprime to `d`, then `φ_{k(p)}` is
isotropic. -/
theorem isIsotropicOver_adjoinRoot_of_mem_representedSubmonoid
    {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    {d : ℕ} (hd : 2 ≤ d) {φ : V →ₚₗ[k] k} (hφ : φ.IsHomogeneousOfDegree d)
    {f : Polynomial k} (hf : 0 < f.natDegree) {a : kˣ}
    (haf : ∃ u ∈ representedSubmonoid (RatFunc k) φ,
      (u : RatFunc k) = algebraMap k (RatFunc k) (a : k) *
        algebraMap (Polynomial k) (RatFunc k) f)
    {p : Polynomial k} (hp : Irreducible p) (hmult : Nat.Coprime (multiplicity p f) d) :
    IsIsotropicOver (AdjoinRoot p) φ := by
  classical
  have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hf
    exact Nat.lt_irrefl 0 hf
  obtain ⟨u, hu_mem, hu_eq⟩ := haf
  have hrep : ∃ (S : Multiset (RatFunc k ⊗[k] V)),
      (∀ z ∈ S, evalScalar (RatFunc k) φ z ≠ 0) ∧
        (u : RatFunc k) = (S.map (evalScalar (RatFunc k) φ)).prod := by
    rw [representedSubmonoid_def] at hu_mem
    refine Submonoid.closure_induction (s := representedUnits (RatFunc k) φ)
      (motive := fun x _ ↦
        ∃ (S : Multiset (RatFunc k ⊗[k] V)),
          (∀ z ∈ S, evalScalar (RatFunc k) φ z ≠ 0) ∧
            (x : RatFunc k) = (S.map (evalScalar (RatFunc k) φ)).prod)
      ?_ ?_ ?_ hu_mem
    · rintro y hy
      obtain ⟨z, hz⟩ := (mem_representedUnits_iff (RatFunc k) φ y).mp hy
      refine ⟨{z}, ?_, ?_⟩
      · intro w hw
        rw [Multiset.mem_singleton] at hw
        rw [hw, hz]
        exact y.ne_zero
      · rw [Multiset.map_singleton, Multiset.prod_singleton, hz]
    · exact ⟨0, by simp, by simp⟩
    · rintro x y _ _ ⟨S₁, hS₁, hx⟩ ⟨S₂, hS₂, hy⟩
      refine ⟨S₁ + S₂, ?_, ?_⟩
      · intro z hz
        rcases Multiset.mem_add.mp hz with h1 | h2
        · exact hS₁ z h1
        · exact hS₂ z h2
      · rw [Units.val_mul, hx, hy, Multiset.map_add, Multiset.prod_add]
  obtain ⟨S, hS_ne, hS_prod⟩ := hrep
  have hpoly : ∃ (w : Multiset (Polynomial k ⊗[k] V)) (h : Polynomial k),
      h ≠ 0 ∧ (∀ x ∈ w, evalScalar (Polynomial k) φ x ≠ 0) ∧
        algebraMap k (Polynomial k) (a : k) * f * h ^ d =
          (w.map (evalScalar (Polynomial k) φ)).prod := by
    have hex_list : ∀ s : Multiset (RatFunc k ⊗[k] V),
        (∀ z ∈ s, evalScalar (RatFunc k) φ z ≠ 0) →
        ∃ (w : Multiset (Polynomial k ⊗[k] V)) (h : Polynomial k),
          h ≠ 0 ∧ (∀ x ∈ w, evalScalar (Polynomial k) φ x ≠ 0) ∧
            algebraMap (Polynomial k) (RatFunc k) (h ^ d) *
              (s.map (evalScalar (RatFunc k) φ)).prod =
              algebraMap (Polynomial k) (RatFunc k)
                (w.map (evalScalar (Polynomial k) φ)).prod := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty =>
        exact ⟨0, 1, one_ne_zero, by simp, by simp⟩
      | @cons z t ih =>
        simp only [Multiset.mem_cons, forall_eq_or_imp] at hs
        obtain ⟨hz_ne, ht_ne⟩ := hs
        obtain ⟨w, h, hh_ne, hw_ne, hwt⟩ := ih ht_ne
        obtain ⟨h₁, v₁, hh₁_ne, hv₁⟩ := clearDenom_ratFunc_tensor z
        have hv₁_eval : evalScalar (RatFunc k) φ
            ((IsScalarTower.toAlgHom k (Polynomial k) (RatFunc k)).toLinearMap.rTensor V v₁) =
            algebraMap (Polynomial k) (RatFunc k) (evalScalar (Polynomial k) φ v₁) := by
          rw [evalScalar_rTensor, IsScalarTower.toAlgHom_apply]
        have hv₁_ne : evalScalar (Polynomial k) φ v₁ ≠ 0 := by
          intro h0
          apply hz_ne
          have hev : evalScalar (RatFunc k) φ
              (algebraMap (Polynomial k) (RatFunc k) h₁ • z) =
              algebraMap (Polynomial k) (RatFunc k) (evalScalar (Polynomial k) φ v₁) := by
            rw [hv₁, hv₁_eval]
          rw [evalScalar_smul _ hφ, h0, map_zero, mul_eq_zero, pow_eq_zero_iff (by omega)] at hev
          exact hev.elim (fun h1 ↦ absurd ((RatFunc.algebraMap_injective k).eq_iff.mp
            (h1.trans (map_zero _).symm)) hh₁_ne) _root_.id
        refine ⟨v₁ ::ₘ w, h₁ * h, mul_ne_zero hh₁_ne hh_ne, ?_, ?_⟩
        · intro x hx
          rcases Multiset.mem_cons.mp hx with rfl | hxw
          · exact hv₁_ne
          · exact hw_ne x hxw
        · rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
            mul_pow, map_mul (algebraMap (Polynomial k) (RatFunc k)),
            map_mul (algebraMap (Polynomial k) (RatFunc k))]
          calc
            algebraMap (Polynomial k) (RatFunc k) (h₁ ^ d) *
                algebraMap (Polynomial k) (RatFunc k) (h ^ d) *
                (evalScalar (RatFunc k) φ z * (t.map (evalScalar (RatFunc k) φ)).prod) =
                (algebraMap (Polynomial k) (RatFunc k) h₁ ^ d * evalScalar (RatFunc k) φ z) *
                  (algebraMap (Polynomial k) (RatFunc k) (h ^ d) *
                    (t.map (evalScalar (RatFunc k) φ)).prod) := by
                rw [map_pow]; ring
            _ = algebraMap (Polynomial k) (RatFunc k) (evalScalar (Polynomial k) φ v₁) *
                  algebraMap (Polynomial k) (RatFunc k)
                    (w.map (evalScalar (Polynomial k) φ)).prod := by
                rw [← evalScalar_smul (RatFunc k) hφ, hv₁, hv₁_eval, hwt]
    obtain ⟨w, h, hh_ne, hw_ne, hprod_eq⟩ := hex_list S hS_ne
    refine ⟨w, h, hh_ne, hw_ne, ?_⟩
    apply RatFunc.algebraMap_injective k
    have hua : (u : RatFunc k) = algebraMap (Polynomial k) (RatFunc k)
        (algebraMap k (Polynomial k) (a : k) * f) := by
      rw [hu_eq, map_mul, IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k)]
    rw [map_mul, mul_comm (algebraMap (Polynomial k) (RatFunc k) _),
      ← hua, hS_prod, hprod_eq]
  obtain ⟨w, h, hh_ne, hw_ne, heq⟩ := hpoly
  let q := algebraMap k (Polynomial k) (a : k) * f
  have hq_ne : q ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr a.ne_zero) hf_ne
  have hq_mult : multiplicity p q = multiplicity p f := by
    have hu_a : IsUnit (algebraMap k (Polynomial k) (a : k)) := a.isUnit.map _
    have h0 : multiplicity p (algebraMap k (Polynomial k) (a : k)) = 0 :=
      multiplicity_eq_zero_of_not_dvd fun hpu ↦ hp_prime.not_isUnit (isUnit_of_dvd_unit hpu hu_a)
    rw [show q = algebraMap k (Polynomial k) (a : k) * f from rfl,
      multiplicity_mul hp_prime (hp_prime.finiteMultiplicity_mul
        (FiniteMultiplicity.of_prime_left hp_prime hu_a.ne_zero)
        (FiniteMultiplicity.of_prime_left hp_prime hf_ne)), h0, zero_add]
  have hcop_q : Nat.Coprime (multiplicity p q) d := hq_mult ▸ hmult
  obtain ⟨v, hvw, hv_ndvd⟩ := exists_factor_coprime_dvd_evalScalar hp_prime hh_ne hq_ne hcop_q
    hd heq hw_ne
  exact adjoinRoot_isotropic_of_not_dvd_mult hd hφ hp v (hw_ne v hvw) hv_ndvd

/-- Genuine domain-authentic counterexample showing that Lemma 2.7 fails in degree `d = 1`:
over `k = ℚ` with `V = Fin 1 → ℚ` and `φ(x₀) = x₀`, taking `f = X`, `p = X`, and `a = 1`, we have
`0 < f.natDegree`, `Irreducible p`, `Nat.Coprime (multiplicity p f) 1`, and
`t ∈ ⟨D(φ_{ℚ(t)})⟩`, yet `φ_{ℚ[t]/(t)}` is anisotropic. -/
theorem lemma1_counterexample_degree_one :
    ∃ (φ : (Fin 1 → ℚ) →ₚₗ[ℚ] ℚ) (f p : Polynomial ℚ) (a : ℚˣ),
      φ.IsHomogeneousOfDegree 1 ∧
      0 < f.natDegree ∧
      Irreducible p ∧
      Nat.Coprime (multiplicity p f) 1 ∧
      (∃ u ∈ representedSubmonoid (RatFunc ℚ) φ,
        (u : RatFunc ℚ) = algebraMap ℚ (RatFunc ℚ) (a : ℚ) *
          algebraMap (Polynomial ℚ) (RatFunc ℚ) f) ∧
      ¬ IsIsotropicOver (AdjoinRoot p) φ := by
  let φ : (Fin 1 → ℚ) →ₚₗ[ℚ] ℚ :=
    (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 1 ↦ ℚ) 0).toPolynomialLaw
  refine ⟨φ, Polynomial.X, Polynomial.X, 1,
    LinearMap.isHomogeneousOfDegree_toPolynomialLaw _, by simp, Polynomial.irreducible_X,
    by simp, ?_, ?_⟩
  · let u : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
    refine ⟨u, mem_representedSubmonoid_of_evalScalar (w := RatFunc.X ⊗ₜ[ℚ] (Pi.single 0 1)) ?_,
      ?_⟩
    · rw [evalScalar_tmul _ (LinearMap.isHomogeneousOfDegree_toPolynomialLaw _), pow_one,
        LinearMap.ground_toPolynomialLaw, LinearMap.proj_apply, Pi.single_eq_same, map_one,
        mul_one]
      rfl
    · rw [Units.val_mk0, Units.val_one, map_one, one_mul, RatFunc.algebraMap_X]
  · rw [isIsotropicOver_iff]
    rintro ⟨v, hv0, hvev⟩
    apply hv0
    let b := Pi.basisFun ℚ (Fin 1)
    rw [← b.sum_coordBaseChange_tmul_eq v]
    have hzero : b.coordBaseChange (AdjoinRoot Polynomial.X) 0 v = 0 := by
      have hcoord : evalScalar (AdjoinRoot Polynomial.X) φ v =
          b.coordBaseChange (AdjoinRoot Polynomial.X) 0 v := by
        rw [evalScalar_eq_aeval_mvPolynomialAlgEquiv b]
        have hmv : PolynomialLaw.mvPolynomialAlgEquiv b φ = MvPolynomial.X 0 := by
          change PolynomialLaw.mvPolynomialAlgEquiv b (b.coord 0).toPolynomialLaw =
            MvPolynomial.X 0
          exact PolynomialLaw.mvPolynomialAlgEquiv_toPolynomialLaw_coord b 0
        rw [hmv, MvPolynomial.aeval_X]
      rwa [← hcoord]
    simp [hzero]

end Lemma27

section Lemma28

universe u

variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- Maximum polynomial degree of a polynomial vector `s : k[X] ⊗[k] V` with respect to a finite
`k`-basis `b`. -/
def polyVecDegree {ι : Type*} [Fintype ι] (b : Module.Basis ι k V) (s : Polynomial k ⊗[k] V) :
    WithBot ℕ :=
  Finset.univ.sup fun i ↦ (b.coordBaseChange (Polynomial k) i s).degree

theorem polyVecDegree_def {ι : Type*} [Fintype ι] (b : Module.Basis ι k V)
    (s : Polynomial k ⊗[k] V) :
    polyVecDegree b s =
      Finset.univ.sup fun i ↦ (b.coordBaseChange (Polynomial k) i s).degree := by
  rfl

/-- Maximum natural polynomial degree of `s : k[X] ⊗[k] V` with respect to a finite basis `b`. -/
def polyVecNatDegree {ι : Type*} [Fintype ι] (b : Module.Basis ι k V)
    (s : Polynomial k ⊗[k] V) : ℕ :=
  Finset.univ.sup fun i ↦ (b.coordBaseChange (Polynomial k) i s).natDegree

theorem polyVecNatDegree_def {ι : Type*} [Fintype ι] (b : Module.Basis ι k V)
    (s : Polynomial k ⊗[k] V) :
    polyVecNatDegree b s =
      Finset.univ.sup fun i ↦ (b.coordBaseChange (Polynomial k) i s).natDegree := by
  rfl

theorem polyVec_eq_zero_iff {ι : Type*} [Finite ι] (b : Module.Basis ι k V)
    (s : Polynomial k ⊗[k] V) :
    s = 0 ↔ ∀ i : ι, b.coordBaseChange (Polynomial k) i s = 0 := by
  let _ := Fintype.ofFinite ι
  constructor
  · intro hs i
    rw [hs, map_zero]
  · intro h
    rw [← b.sum_coordBaseChange_tmul_eq s]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [h i, zero_tmul]

theorem natDegree_coord_le_polyVecNatDegree {ι : Type*} [Fintype ι] (b : Module.Basis ι k V)
    (s : Polynomial k ⊗[k] V) (i : ι) :
    (b.coordBaseChange (Polynomial k) i s).natDegree ≤ polyVecNatDegree b s := by
  rw [polyVecNatDegree_def]
  exact Finset.le_sup (f := fun j ↦ (b.coordBaseChange (Polynomial k) j s).natDegree)
    (Finset.mem_univ i)

theorem polyVecDegree_eq_natDegree {ι : Type*} [Fintype ι] (b : Module.Basis ι k V)
    {s : Polynomial k ⊗[k] V} (hs : s ≠ 0) :
    polyVecDegree b s = (polyVecNatDegree b s : WithBot ℕ) := by
  classical
  have hsome : ∃ i : ι, b.coordBaseChange (Polynomial k) i s ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hs ((polyVec_eq_zero_iff b s).mpr hnone)
  obtain ⟨i₀, hi₀⟩ := hsome
  apply le_antisymm
  · rw [polyVecDegree_def, Finset.sup_le_iff]
    intro i _
    exact (Polynomial.degree_le_natDegree).trans
      (WithBot.coe_le_coe.mpr (natDegree_coord_le_polyVecNatDegree b s i))
  · have hsup_eq : ∃ j ∈ Finset.univ.filter (fun i ↦ b.coordBaseChange (Polynomial k) i s ≠ 0),
        (b.coordBaseChange (Polynomial k) j s).natDegree = polyVecNatDegree b s := by
      let S := Finset.univ.filter fun i ↦ b.coordBaseChange (Polynomial k) i s ≠ 0
      have hSne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
      obtain ⟨j, hjS, hjmax⟩ := S.exists_max_image
        (fun i ↦ (b.coordBaseChange (Polynomial k) i s).natDegree) hSne
      refine ⟨j, hjS, le_antisymm (natDegree_coord_le_polyVecNatDegree b s j) ?_⟩
      rw [polyVecNatDegree_def, Finset.sup_le_iff]
      intro i _
      by_cases hi : b.coordBaseChange (Polynomial k) i s = 0
      · rw [hi, Polynomial.natDegree_zero]
        exact Nat.zero_le _
      · exact hjmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    obtain ⟨j, hjS, hj⟩ := hsup_eq
    have hj_ne : b.coordBaseChange (Polynomial k) j s ≠ 0 := (Finset.mem_filter.mp hjS).2
    rw [← hj, ← Polynomial.degree_eq_natDegree hj_ne, polyVecDegree_def]
    exact Finset.le_sup (f := fun i ↦ (b.coordBaseChange (Polynomial k) i s).degree)
      (Finset.mem_univ j)

private theorem coeff_evalScalar_poly_top {ι : Type*} [Fintype ι]
    (b : Module.Basis ι k V) {d : ℕ} {φ : V →ₚₗ[k] k} (hφ : φ.IsHomogeneousOfDegree d)
    (s : Polynomial k ⊗[k] V) :
    let m := polyVecNatDegree b s
    let sTilde : V := ∑ i : ι, (b.coordBaseChange (Polynomial k) i s).coeff m • b i
    (evalScalar (Polynomial k) φ s).coeff (d * m) = φ.ground sTilde ∧
      ∀ r : ℕ, d * m < r → (evalScalar (Polynomial k) φ s).coeff r = 0 := by
  classical
  intro m sTilde
  let F := PolynomialLaw.mvPolynomialAlgEquiv b φ
  have hF : F.IsHomogeneous d :=
    (PolynomialLaw.isHomogeneous_mvPolynomialAlgEquiv_iff b φ d).mpr hφ
  have hpoly : evalScalar (Polynomial k) φ s =
      MvPolynomial.aeval (fun i ↦ b.coordBaseChange (Polynomial k) i s) F :=
    evalScalar_eq_aeval_mvPolynomialAlgEquiv b (Polynomial k) φ s
  have hground : φ.ground sTilde = MvPolynomial.eval (b.repr sTilde) F :=
    PolynomialLaw.ground_eq_eval_mvPolynomialAlgEquiv b φ sTilde
  have hsTilde_repr :
      ∀ i : ι, b.repr sTilde i = (b.coordBaseChange (Polynomial k) i s).coeff m := by
    intro i
    change b.repr (∑ c : ι, (b.coordBaseChange (Polynomial k) c s).coeff m • b c) i = _
    rw [b.repr_sum_self]
  have haeval_eq :
      MvPolynomial.aeval (fun i ↦ b.coordBaseChange (Polynomial k) i s) F =
        ∑ e ∈ F.support, Polynomial.C (F.coeff e) *
          ∏ i : ι, b.coordBaseChange (Polynomial k) i s ^ e i := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [Polynomial.C_eq_algebraMap]
  have he_sum : ∀ e ∈ F.support, ∑ i : ι, e i = d := by
    intro e he
    have hdeg : Finsupp.weight 1 e = d := hF (MvPolynomial.mem_support_iff.mp he)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hdeg
    simpa using hdeg
  have hterm_deg : ∀ e ∈ F.support,
      (Polynomial.C (F.coeff e) *
        ∏ i : ι, b.coordBaseChange (Polynomial k) i s ^ e i).natDegree ≤ d * m := by
    intro e he
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc
      ∑ i : ι, (b.coordBaseChange (Polynomial k) i s ^ e i).natDegree
        ≤ ∑ i : ι, e i * (b.coordBaseChange (Polynomial k) i s).natDegree :=
          Finset.sum_le_sum fun i _ ↦ Polynomial.natDegree_pow_le
      _ ≤ ∑ i : ι, e i * m :=
          Finset.sum_le_sum fun i _ ↦
            Nat.mul_le_mul_left (e i) (natDegree_coord_le_polyVecNatDegree b s i)
      _ = (∑ i : ι, e i) * m := (Finset.sum_mul _ _ _).symm
      _ = d * m := by rw [he_sum e he]
  have hterm_top : ∀ e ∈ F.support,
      (Polynomial.C (F.coeff e) *
        ∏ i : ι, b.coordBaseChange (Polynomial k) i s ^ e i).coeff (d * m) =
        F.coeff e * ∏ i : ι, b.repr sTilde i ^ e i := by
    intro e he
    rw [Polynomial.coeff_C_mul]
    congr 1
    have hpow_prod :
        ∏ i : ι, b.coordBaseChange (Polynomial k) i s ^ e i =
          ∏ x : Σ i : ι, Fin (e i), b.coordBaseChange (Polynomial k) x.1 s := by
      rw [Fintype.prod_sigma (fun x : Σ i : ι, Fin (e i) ↦
        b.coordBaseChange (Polynomial k) x.1 s)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hcard : (Finset.univ : Finset (Σ i : ι, Fin (e i))).card = d := by
      rw [Finset.card_univ, Fintype.card_sigma]
      simpa [Fintype.card_fin] using he_sum e he
    rw [hpow_prod, ← hcard, Polynomial.coeff_prod_of_natDegree_le (s := Finset.univ)
      (fun x : Σ i : ι, Fin (e i) ↦ b.coordBaseChange (Polynomial k) x.1 s) m
      (fun x _ ↦ natDegree_coord_le_polyVecNatDegree b s x.1)]
    rw [Fintype.prod_sigma (fun x : Σ i : ι, Fin (e i) ↦
      (b.coordBaseChange (Polynomial k) x.1 s).coeff m)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hsTilde_repr]
  constructor
  · rw [hpoly, haeval_eq, Polynomial.finsetSum_coeff, hground, MvPolynomial.eval_eq']
    exact Finset.sum_congr rfl fun e he ↦ hterm_top e he
  · intro r hr
    rw [hpoly, haeval_eq, Polynomial.finsetSum_coeff]
    exact Finset.sum_eq_zero fun e he ↦
      Polynomial.coeff_eq_zero_of_natDegree_lt ((hterm_deg e he).trans_lt hr)

/-- Lemma 2.8 (`\label{degr}`), nonvanishing and natural degree formula for a given finite basis.
-/
theorem natDegree_evalScalar_poly_eq_and_ne_zero {ι : Type*} [Fintype ι]
    (b : Module.Basis ι k V) {d : ℕ} {φ : V →ₚₗ[k] k} (hφ : φ.IsHomogeneousOfDegree d)
    (haniso : IsAnisotropic φ) {s : Polynomial k ⊗[k] V} (hs : s ≠ 0) :
    evalScalar (Polynomial k) φ s ≠ 0 ∧
      (evalScalar (Polynomial k) φ s).natDegree = d * polyVecNatDegree b s := by
  classical
  have htop := coeff_evalScalar_poly_top b hφ s
  dsimp only at htop
  let m := polyVecNatDegree b s
  let sTilde : V := ∑ i : ι, (b.coordBaseChange (Polynomial k) i s).coeff m • b i
  have hsome : ∃ i : ι, b.coordBaseChange (Polynomial k) i s ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hs ((polyVec_eq_zero_iff b s).mpr hnone)
  obtain ⟨i₀, hi₀⟩ := hsome
  let S := Finset.univ.filter fun i ↦ b.coordBaseChange (Polynomial k) i s ≠ 0
  have hSne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  obtain ⟨j, hjS, hjmax⟩ := S.exists_max_image
    (fun i ↦ (b.coordBaseChange (Polynomial k) i s).natDegree) hSne
  have hj_ne : b.coordBaseChange (Polynomial k) j s ≠ 0 := (Finset.mem_filter.mp hjS).2
  have hjm : (b.coordBaseChange (Polynomial k) j s).natDegree = m := by
    refine le_antisymm (natDegree_coord_le_polyVecNatDegree b s j) ?_
    rw [show m = polyVecNatDegree b s from rfl, polyVecNatDegree_def, Finset.sup_le_iff]
    intro i _
    by_cases hi : b.coordBaseChange (Polynomial k) i s = 0
    · rw [hi, Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · exact hjmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  have hj_coeff : (b.coordBaseChange (Polynomial k) j s).coeff m ≠ 0 := by
    rw [← hjm]
    exact Polynomial.leadingCoeff_ne_zero.mpr hj_ne
  have hsTilde_ne : sTilde ≠ 0 := by
    intro h0
    apply hj_coeff
    have hj0 := congrArg (fun v ↦ b.repr v j) h0
    dsimp only [sTilde] at hj0
    rw [b.repr_sum_self, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hj0
    exact hj0
  have hground_ne : φ.ground sTilde ≠ 0 := by
    intro h0
    exact hsTilde_ne (haniso sTilde h0)
  have hcoeff_ne : (evalScalar (Polynomial k) φ s).coeff (d * m) ≠ 0 := by
    rw [htop.1]
    exact hground_ne
  have hne0 : evalScalar (Polynomial k) φ s ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hcoeff_ne
    exact hcoeff_ne rfl
  refine ⟨hne0, le_antisymm ?_ ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    exact htop.2
  · exact Polynomial.le_natDegree_of_ne_zero hcoeff_ne

/-- Lemma 2.8 (`\label{degr}`), nonvanishing part: for an anisotropic homogeneous form `φ` and
`s ≠ 0` in `k[X] ⊗[k] V`, `evalScalar k[X] φ s ≠ 0`. -/
theorem evalScalar_poly_ne_zero [Module.Finite k V] {d : ℕ} {φ : V →ₚₗ[k] k}
    (hφ : φ.IsHomogeneousOfDegree d) (haniso : IsAnisotropic φ) {s : Polynomial k ⊗[k] V}
    (hs : s ≠ 0) :
    evalScalar (Polynomial k) φ s ≠ 0 :=
  (natDegree_evalScalar_poly_eq_and_ne_zero (Module.finBasis k V) hφ haniso hs).1

/-- Lemma 2.8 (`\label{degr}`), natural degree formula:
`(evalScalar k[X] φ s).natDegree = d * polyVecNatDegree b s`. -/
theorem natDegree_evalScalar_poly_eq {ι : Type*} [Fintype ι] (b : Module.Basis ι k V) {d : ℕ}
    {φ : V →ₚₗ[k] k} (hφ : φ.IsHomogeneousOfDegree d) (haniso : IsAnisotropic φ)
    {s : Polynomial k ⊗[k] V} (hs : s ≠ 0) :
    (evalScalar (Polynomial k) φ s).natDegree = d * polyVecNatDegree b s :=
  (natDegree_evalScalar_poly_eq_and_ne_zero b hφ haniso hs).2

/-- Lemma 2.8 (`\label{degr}`), `WithBot ℕ` degree formula:
`(evalScalar k[X] φ s).degree = d • polyVecDegree b s`. -/
theorem degree_evalScalar_poly_eq {ι : Type*} [Fintype ι] (b : Module.Basis ι k V) {d : ℕ}
    {φ : V →ₚₗ[k] k} (hφ : φ.IsHomogeneousOfDegree d) (haniso : IsAnisotropic φ)
    {s : Polynomial k ⊗[k] V} (hs : s ≠ 0) :
    (evalScalar (Polynomial k) φ s).degree = d • polyVecDegree b s := by
  have h := natDegree_evalScalar_poly_eq_and_ne_zero b hφ haniso hs
  rw [Polynomial.degree_eq_natDegree h.1, h.2, polyVecDegree_eq_natDegree b hs,
    ← smul_eq_mul]
  exact WithBot.coe_nsmul (polyVecNatDegree b s) d

end Lemma28

section Lemma29

universe u

/-- Lemma 2.9 (`\label{stayaniso}`): if `φ` is anisotropic over `k`, then `φ` remains anisotropic
over the rational function field `k(t)`. -/
theorem isAnisotropicOver_ratFunc_of_isAnisotropic {k : Type u} [Field k] {V : Type*}
    [AddCommGroup V] [Module k V] [Module.Finite k V] {d : ℕ} {φ : V →ₚₗ[k] k}
    (hφ : φ.IsHomogeneousOfDegree d) (haniso : IsAnisotropic φ) :
    IsAnisotropicOver (RatFunc k) φ := by
  classical
  rw [isAnisotropicOver_iff]
  intro w hwev
  by_contra hw_ne
  obtain ⟨h, u, hh_ne, hu_eq⟩ := clearDenom_ratFunc_tensor w
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply hw_ne
    have h0 : algebraMap (Polynomial k) (RatFunc k) h • w = 0 := by
      rw [hu_eq, hu0, map_zero]
    exact (smul_eq_zero.mp h0).resolve_left (RatFunc.algebraMap_ne_zero hh_ne)
  have hu_eval : evalScalar (Polynomial k) φ u = 0 := by
    apply RatFunc.algebraMap_injective k
    have hev : evalScalar (RatFunc k) φ
        (algebraMap (Polynomial k) (RatFunc k) h • w) =
        algebraMap (Polynomial k) (RatFunc k) (evalScalar (Polynomial k) φ u) := by
      rw [hu_eq, evalScalar_rTensor, IsScalarTower.toAlgHom_apply]
    rw [evalScalar_smul (RatFunc k) hφ, hwev, mul_zero] at hev
    rw [map_zero]
    exact hev.symm
  exact evalScalar_poly_ne_zero hφ haniso hu_ne hu_eval

end Lemma29

end Papers.arxiv_2304_04562
