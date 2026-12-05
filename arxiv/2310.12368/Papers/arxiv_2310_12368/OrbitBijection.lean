module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yangjiang Wei, Yi Ming Zou, "Isomorphism
   classes of idempotent evolution algebras", arXiv:2310.12368,
   https://arxiv.org/abs/2310.12368, DOI: https://doi.org/10.1016/j.laa.2023.06.006. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.EvolutionAlgebra.Automorphism
public import Mathlib.Data.Matrix.Basis
public import Papers.arxiv_2310_12368.Defs

/-!
# Orbit Bijection for Idempotent Evolution Algebras

Perfection and nonsingularity criteria, permutation and monomial matrix identities, the
Elduque–Labra isomorphism theorem on column-convention structure matrices, universal model
classification for arbitrary `n`-dimensional idempotent evolution algebras, and the bijection
between isomorphism classes and `G = S_n ⋊ T_n`-orbits on `GL_n(𝔽)` from Section 1 of Yangjiang
Wei and Yi Ming Zou, *Isomorphism classes of idempotent evolution algebras* (`arXiv:2310.12368v1`,
Linear Algebra Appl., 2023), formalized under standard Lean axioms.

## Main declarations

- **Perfection and nonsingularity criteria**: `mul_self_eq_sum_transpose_structureMatrix`,
  `isPerfect_iff_mul_self_basis`, `isPerfect_iff_exists_basis_mul_self`,
  `isPerfect_iff_isUnit_transpose_structureMatrix`,
  `isPerfect_iff_det_transpose_structureMatrix_ne_zero`,
  `isPerfect_colEvolutionAlgebra_iff_isUnit`, `isPerfect_colEvolutionAlgebra_iff_det_ne_zero`
- **Permutation, diagonal, and monomial matrix identities**: `sum_permMatrix_smul`,
  `permMatrix_inv`, `permMatrix_inv_mul_single_mul`, `permGL_conj_apply`, `permGL_conj_diagGL`,
  `hadamardSq_diagGL`, `hadamardSq_monomialElem_eq_mul_hadamardSq`, `hadamardSq_monomialElem`,
  `op_monomialElem_smul_eq`, `monomialToGL_injective`, `monomialEquivSubgroup`
- **Elduque–Labra isomorphism criterion**: `exists_monomialElem_of_support_iff`, `colMonomialIso`,
  `colEvolutionAlgebra_isomorphic_iff_orbitRel`, `elduque_labra_isomorphic_iff`
- **Universal classification and orbit bijection**: `colMulMap`, `modelOfGL`,
  `modelAlgebraEquivCol`, `exists_gl_equiv_of_isPerfect`, `existsUnique_isoClass_of_isPerfect`,
  `isoClassEquivOrbit`, `numIsoClasses_eq_card_orbits`

## Source correspondence

- `main.tex` (`arXiv:2310.12368v1`):
  - Section 1: `isPerfect_iff_mul_self_basis`,
    `isPerfect_iff_exists_basis_mul_self`, `isPerfect_iff_isUnit_transpose_structureMatrix`,
    `isPerfect_colEvolutionAlgebra_iff_isUnit`, `isPerfect_colEvolutionAlgebra_iff_det_ne_zero`.
  - Section 1: `elduque_labra_isomorphic_iff`,
    `colEvolutionAlgebra_isomorphic_iff_orbitRel`.
  - Section 1:
    `sum_permMatrix_smul`, `permMatrix_inv_mul_single_mul`, `permGL_conj_apply`,
    `permGL_conj_diagGL`, `hadamardSq_monomialElem_eq_mul_hadamardSq`,
    `hadamardSq_monomialElem`, `op_monomialElem_smul_eq`, `monomialToGL_injective`,
    `monomialEquivSubgroup`.
  - Section 1: `exists_gl_equiv_of_isPerfect`,
    `existsUnique_isoClass_of_isPerfect`, `isoClassEquivOrbit`, `numIsoClasses_eq_card_orbits`.

## Formalization Notes

None.
-/

public section

universe u v

namespace Papers.arxiv_2310_12368

open scoped BigOperators Matrix NonUnitalAlgEquiv

/-! ### 1. Nonsingularity and perfection criteria -/

section PerfectionCriteria

variable {n : ℕ} {F : Type u} [Field F] {E : Type v} [NonUnitalNonAssocRing E] [Module F E]

/-- In column convention `A = (structureMatrix e)ᵀ`, the square `e j * e j` of the `j`-th basis
vector expands along column `j` of `A`. -/
theorem mul_self_eq_sum_transpose_structureMatrix (e : Module.Basis (Fin n) F E) (j : Fin n) :
    e j * e j = ∑ i : Fin n, (EvolutionAlgebra.structureMatrix e)ᵀ i j • e i := by
  rw [EvolutionAlgebra.mul_self_eq_sum_structureMatrix]
  rfl

variable [IsScalarTower F E E] [SMulCommClass F E E]

/-- An evolution algebra over a field with natural basis `e` is idempotent (`E² = E`) if and only
if the basis squares `e i * e i` are linearly independent and span `E`. -/
theorem isPerfect_iff_mul_self_basis (e : Module.Basis (Fin n) F E)
    (he : EvolutionAlgebra.IsNaturalBasis e) :
    NonAssocAlgebra.IsPerfect F E ↔
      LinearIndependent F (fun i ↦ e i * e i) ∧
        Submodule.span F (Set.range fun i ↦ e i * e i) = ⊤ := by
  constructor
  · intro hperf
    refine ⟨EvolutionAlgebra.linearIndependent_mul_self_of_isPerfect e he hperf, ?_⟩
    rw [← EvolutionAlgebra.squareSubmodule_eq_span_mul_self e he]
    exact (NonAssocAlgebra.isPerfect_iff F E).mp hperf
  · rintro ⟨_, hspan⟩
    rw [NonAssocAlgebra.isPerfect_iff, EvolutionAlgebra.squareSubmodule_eq_span_mul_self e he]
    exact hspan

/-- An evolution algebra over a field with natural basis `e : Module.Basis (Fin n) F E` is
idempotent if and only if `(e i * e i)_{i : Fin n}` forms an `F`-basis of `E`. -/
theorem isPerfect_iff_exists_basis_mul_self (e : Module.Basis (Fin n) F E)
    (he : EvolutionAlgebra.IsNaturalBasis e) :
    NonAssocAlgebra.IsPerfect F E ↔
      ∃ b : Module.Basis (Fin n) F E, ∀ i : Fin n, b i = e i * e i := by
  rw [isPerfect_iff_mul_self_basis e he]
  constructor
  · rintro ⟨hli, hspan⟩
    exact ⟨Module.Basis.mk hli (le_of_eq hspan.symm), fun i ↦ Module.Basis.mk_apply hli _ i⟩
  · rintro ⟨b, hb⟩
    have hfun : (fun i ↦ e i * e i) = ⇑b := funext fun i ↦ (hb i).symm
    rw [hfun]
    exact ⟨b.linearIndependent, b.span_eq⟩

/-- An evolution algebra over a field with natural basis `e : Module.Basis (Fin n) F E` is
idempotent if and only if its column structure matrix `(structureMatrix e)ᵀ` is a unit. -/
theorem isPerfect_iff_isUnit_transpose_structureMatrix (e : Module.Basis (Fin n) F E)
    (he : EvolutionAlgebra.IsNaturalBasis e) :
    NonAssocAlgebra.IsPerfect F E ↔ IsUnit (EvolutionAlgebra.structureMatrix e)ᵀ := by
  rw [EvolutionAlgebra.isPerfect_iff_isUnit_structureMatrix e he, Matrix.isUnit_iff_isUnit_det,
    Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]

/-- An evolution algebra over a field with natural basis `e : Module.Basis (Fin n) F E` is
idempotent if and only if `det ((structureMatrix e)ᵀ) ≠ 0`. -/
theorem isPerfect_iff_det_transpose_structureMatrix_ne_zero (e : Module.Basis (Fin n) F E)
    (he : EvolutionAlgebra.IsNaturalBasis e) :
    NonAssocAlgebra.IsPerfect F E ↔ (EvolutionAlgebra.structureMatrix e)ᵀ.det ≠ 0 := by
  rw [isPerfect_iff_isUnit_transpose_structureMatrix e he, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]

end PerfectionCriteria

section ColPerfection

variable {n : ℕ} {F : Type u} [Field F]

/-- In `ColEvolutionAlgebra A`, the square of the `j`-th standard basis vector has coordinates
given by column `j` of `A`. -/
theorem stdBasis_mul_self_colEvolutionAlgebra (A : Matrix (Fin n) (Fin n) F) (j : Fin n) :
    EvolutionAlgebra.stdBasis Aᵀ j * EvolutionAlgebra.stdBasis Aᵀ j =
      ∑ i : Fin n, A i j • EvolutionAlgebra.stdBasis Aᵀ i := by
  simpa [EvolutionAlgebra.structureMatrix_stdBasis] using
    mul_self_eq_sum_transpose_structureMatrix (EvolutionAlgebra.stdBasis Aᵀ) j

/-- The column-convention evolution algebra `ColEvolutionAlgebra A` over a field `F` is idempotent
if and only if `A` is nonsingular (`IsUnit A`). -/
theorem isPerfect_colEvolutionAlgebra_iff_isUnit (A : Matrix (Fin n) (Fin n) F) :
    NonAssocAlgebra.IsPerfect F (ColEvolutionAlgebra A) ↔ IsUnit A := by
  rw [EvolutionAlgebra.isPerfect_ofMatrix_iff_det_ne_zero, Matrix.det_transpose,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- The column-convention evolution algebra `ColEvolutionAlgebra A` over a field `F` is idempotent
if and only if `A.det ≠ 0`. -/
theorem isPerfect_colEvolutionAlgebra_iff_det_ne_zero (A : Matrix (Fin n) (Fin n) F) :
    NonAssocAlgebra.IsPerfect F (ColEvolutionAlgebra A) ↔ A.det ≠ 0 := by
  rw [isPerfect_colEvolutionAlgebra_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

end ColPerfection

/-! ### 2. Permutation, diagonal, and monomial matrix identities -/

section MonomialIdentities

variable {n : ℕ} {R : Type u}

/-- Column action `(v_1, ..., v_n) P_σ = (v_{σ(1)}, ..., v_{σ(n)})` of `permMatrix n R σ` on an
`n`-tuple of vectors in an `R`-module. -/
theorem sum_permMatrix_smul [Semiring R] {M : Type v} [AddCommMonoid M] [Module R M]
    (σ : Equiv.Perm (Fin n)) (v : Fin n → M) (j : Fin n) :
    ∑ i : Fin n, permMatrix n R σ i j • v i = v (σ j) := by
  rw [Finset.sum_eq_single (σ j)]
  · simp [permMatrix_apply]
  · intro i _ hi
    simp [permMatrix_apply, hi]
  · intro hm
    exact (hm (Finset.mem_univ _)).elim

/-- Matrix inverse of `permMatrix n R σ` equals `permMatrix n R σ⁻¹`. -/
@[simp]
theorem permMatrix_inv [CommRing R] (σ : Equiv.Perm (Fin n)) :
    (permMatrix n R σ)⁻¹ = permMatrix n R σ⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [← permMatrix_mul, inv_mul_cancel, permMatrix_one]

/-- Conjugation of a matrix `A` by `permMatrix n R σ` permutes rows and columns via `(i, j) ↦
(σ i, σ j)`. -/
theorem permMatrix_conj_apply [CommRing R] (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    ((permMatrix n R σ)⁻¹ * A * permMatrix n R σ) i j = A (σ i) (σ j) := by
  rw [permMatrix_inv, Matrix.mul_apply, Finset.sum_eq_single (σ j)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
    · simp [permMatrix_apply]
    · intro u _ hu
      have hui : i ≠ σ.symm u := fun h ↦ hu (by rw [h, Equiv.apply_symm_apply])
      simp [permMatrix_apply, Equiv.Perm.inv_def, hui]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro v _ hv
    simp [permMatrix_apply, hv]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Conjugation of `Matrix.single k l 1` by `permMatrix n R σ` shifts both indices by `σ⁻¹`. -/
theorem permMatrix_inv_mul_single_mul [CommRing R] (σ : Equiv.Perm (Fin n)) (k l : Fin n) :
    (permMatrix n R σ)⁻¹ * Matrix.single k l (1 : R) * permMatrix n R σ =
      Matrix.single (σ⁻¹ k) (σ⁻¹ l) (1 : R) := by
  ext i j
  rw [permMatrix_conj_apply, Matrix.single_apply, Matrix.single_apply, Equiv.Perm.inv_def]
  have hik : (k = σ i) ↔ (σ.symm k = i) :=
    ⟨fun h ↦ by rw [h, σ.symm_apply_apply], fun h ↦ by rw [← h, σ.apply_symm_apply]⟩
  have hjl : (l = σ j) ↔ (σ.symm l = j) :=
    ⟨fun h ↦ by rw [h, σ.symm_apply_apply], fun h ↦ by rw [← h, σ.apply_symm_apply]⟩
  simp [hik, hjl]

/-- Conjugation of a matrix `A` by `permGL n R σ` has `(i, j)`-entry `A (σ i) (σ j)`. -/
theorem permGL_conj_apply [CommRing R] (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (((permGL n R σ)⁻¹ : GL (Fin n) R).val * A * (permGL n R σ : GL (Fin n) R).val) i j =
      A (σ i) (σ j) := by
  rw [permGL_inv_val, permGL_val, ← permMatrix_inv]
  exact permMatrix_conj_apply σ A i j

/-- Conjugation of a diagonal torus matrix `diagGL n R t` by `permGL n R σ` acts on the diagonal
entries by `permActTorus σ t`. -/
theorem permGL_conj_diagGL [CommRing R] (σ : Equiv.Perm (Fin n)) (t : Fin n → Rˣ) :
    (permGL n R σ)⁻¹ * diagGL n R t * permGL n R σ = diagGL n R (permActTorus σ t) := by
  ext i j
  simp only [Units.val_mul]
  rw [permGL_conj_apply]
  simp [diagGL_val, diagMatrixOfUnits_apply, permActTorus_apply, σ.injective.eq_iff]

/-- Entrywise square of `diagGL n R t` equals the matrix square `diagGL n R (t ^ 2)`. -/
theorem hadamardSq_diagGL [CommRing R] (t : Fin n → Rˣ) :
    hadamardSq (diagGL n R t : Matrix (Fin n) (Fin n) R) =
      (diagGL n R (t ^ 2) : Matrix (Fin n) (Fin n) R) := by
  ext i j
  simp only [hadamardSq_apply, diagGL_val, diagMatrixOfUnits_apply, Pi.pow_apply,
    Units.val_pow_eq_pow_val]
  by_cases hij : i = j <;> simp [hij]

/-- Entrywise square `(σ t)^{(2)}` of `monomialElem σ t` factors as `σ * t^{(2)}`. -/
theorem hadamardSq_monomialElem_eq_mul_hadamardSq [CommRing R]
    (σ : Equiv.Perm (Fin n)) (t : Fin n → Rˣ) :
    hadamardSq (monomialToGL n R (monomialElem σ t) : Matrix (Fin n) (Fin n) R) =
      (permGL n R σ : Matrix (Fin n) (Fin n) R) *
        hadamardSq (diagGL n R t : Matrix (Fin n) (Fin n) R) := by
  rw [← monomialSqGL_val, monomialSqGL_monomialElem, Units.val_mul, hadamardSq_diagGL]

/-- Entrywise square `(σ t)^{(2)}` of `monomialElem σ t` equals `σ * t^2` in `GL_n(R)`. -/
theorem hadamardSq_monomialElem [CommRing R] (σ : Equiv.Perm (Fin n)) (t : Fin n → Rˣ) :
    hadamardSq (monomialToGL n R (monomialElem σ t) : Matrix (Fin n) (Fin n) R) =
      (permGL n R σ * diagGL n R (t ^ 2) : GL (Fin n) R).val := by
  rw [← monomialSqGL_val, monomialSqGL_monomialElem]

/-- Expanded group-action formula `op (σ t) • A = t⁻¹ * (σ⁻¹ * A * σ) * t^2` in `GL_n(R)`. -/
theorem op_monomialElem_smul_eq [CommRing R] (σ : Equiv.Perm (Fin n)) (t : Fin n → Rˣ)
    (A : GL (Fin n) R) :
    MulOpposite.op (monomialElem σ t) • A =
      (diagGL n R t)⁻¹ * ((permGL n R σ)⁻¹ * A * permGL n R σ) * diagGL n R (t ^ 2) := by
  rw [op_smul_gl_eq, monomialToGL_monomialElem, monomialSqGL_monomialElem, mul_inv_rev]
  simp [mul_assoc]

/-- Over a nontrivial commutative ring, `monomialToGL n R` embeds `MonomialSemidirect n R`
injectively into `GL_n(R)`. -/
theorem monomialToGL_injective [CommRing R] [Nontrivial R] :
    Function.Injective (monomialToGL n R) := by
  intro g₁ g₂ hg
  have hmat : ∀ i j : Fin n,
      (monomialToGL n R g₁ : Matrix (Fin n) (Fin n) R) i j =
        (monomialToGL n R g₂ : Matrix (Fin n) (Fin n) R) i j := fun i j ↦ by rw [hg]
  have hright : g₁.right = g₂.right := by
    refine Equiv.Perm.ext fun j ↦ ?_
    have hj := hmat (g₁.right j) j
    rw [monomialToGL_val_apply, monomialToGL_val_apply,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at hj
    by_contra hne
    rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim] at hj
    exact (g₁.left (g₁.right j)).ne_zero hj
  have hleft : g₁.left = g₂.left := by
    funext i
    apply Units.ext
    have hi := hmat i (g₁.right.symm i)
    rw [monomialToGL_val_apply, monomialToGL_val_apply, hright] at hi
    have heq : i = g₂.right (g₂.right.symm i) := (g₂.right.apply_symm_apply i).symm
    rw [ite_eq_left_iff.mpr fun h ↦ (h heq).elim,
      ite_eq_left_iff.mpr fun h ↦ (h heq).elim] at hi
    exact hi
  ext
  · rw [hleft]
  · rw [hright]

/-- Multiplicative group isomorphism identifying `MonomialSemidirect n R` with the monomial
subgroup `monomialSubgroup n R ≤ GL_n(R)` over any nontrivial commutative ring `R`. -/
noncomputable def monomialEquivSubgroup (n : ℕ) (R : Type u) [CommRing R] [Nontrivial R] :
    MonomialSemidirect n R ≃* monomialSubgroup n R :=
  (MulEquiv.ofBijective (monomialToGL n R).rangeRestrict
    ⟨Function.Injective.of_comp (f := Subtype.val) monomialToGL_injective,
      (monomialToGL n R).rangeRestrict_surjective⟩).trans
    (MulEquiv.subgroupCongr (monomialSubgroup_def n R).symm)

@[simp]
theorem monomialEquivSubgroup_apply_coe [CommRing R] [Nontrivial R]
    (g : MonomialSemidirect n R) :
    ((monomialEquivSubgroup n R g : monomialSubgroup n R) : GL (Fin n) R) =
      monomialToGL n R g := by rfl

end MonomialIdentities

/-! ### 3. Elduque–Labra isomorphism criterion and monomial orbit relation -/

section ElduqueLabra

/-- Over a field `F`, a matrix `P : Matrix (Fin n) (Fin n) F` has support `P i j ≠ 0 ↔ i = σ j`
if and only if `P` is the image of `monomialElem σ t` for some `t : Fin n → Fˣ`. -/
theorem exists_monomialElem_of_support_iff {n : ℕ} {F : Type u} [Field F]
    (σ : Equiv.Perm (Fin n)) (P : Matrix (Fin n) (Fin n) F) :
    (∀ i j : Fin n, P i j ≠ 0 ↔ i = σ j) ↔
      ∃ t : Fin n → Fˣ, P = (monomialToGL n F (monomialElem σ t) : Matrix (Fin n) (Fin n) F) := by
  constructor
  · intro hsupp
    refine ⟨fun j ↦ Units.mk0 (P (σ j) j) ((hsupp (σ j) j).mpr rfl), ?_⟩
    ext i j
    rw [monomialToGL_val_apply, monomialElem_right, monomialElem_left, torusPermAut_apply,
      Equiv.Perm.inv_def]
    by_cases hij : i = σ j
    · subst hij
      simp
    · have hp0 : P i j = 0 := not_not.mp (mt (hsupp i j).mp hij)
      simp [hij, hp0]
  · rintro ⟨t, rfl⟩ i j
    rw [monomialToGL_val_apply, monomialElem_right, monomialElem_left]
    by_cases hij : i = σ j
    · simp [hij, Units.ne_zero]
    · simp [hij]

/-- Explicit non-unital `R`-algebra isomorphism
`ColEvolutionAlgebra A ≃ₙₐ[R] ColEvolutionAlgebra B` induced by `σ` and `t` satisfying
`t_i A_{ij} = B_{σ(i), σ(j)} t_j^2`, sending `stdBasis Aᵀ j` to `t_j • stdBasis Bᵀ (σ j)`. -/
def colMonomialIso {n : ℕ} {R : Type u} [CommRing R]
    (A B : Matrix (Fin n) (Fin n) R) (σ : Equiv.Perm (Fin n)) (t : Fin n → Rˣ)
    (h : ∀ i j : Fin n, (t i : R) * A i j = B (σ i) (σ j) * (t j : R) ^ 2) :
    ColEvolutionAlgebra A ≃ₙₐ[R] ColEvolutionAlgebra B :=
  let toF : ColEvolutionAlgebra A → ColEvolutionAlgebra B := fun x ↦
    (EvolutionAlgebra.ofMatrixEquiv Bᵀ).symm fun i ↦
      (t (σ.symm i) : R) * EvolutionAlgebra.ofMatrixEquiv Aᵀ x (σ.symm i)
  let invF : ColEvolutionAlgebra B → ColEvolutionAlgebra A := fun y ↦
    (EvolutionAlgebra.ofMatrixEquiv Aᵀ).symm fun j ↦
      ((t j)⁻¹ : Rˣ) * EvolutionAlgebra.ofMatrixEquiv Bᵀ y (σ j)
  { toFun := toF
    invFun := invF
    left_inv := fun x ↦ (EvolutionAlgebra.ofMatrixEquiv Aᵀ).injective <| funext fun j ↦ by
      simp only [toF, invF, LinearEquiv.apply_symm_apply, Equiv.symm_apply_apply, ← mul_assoc,
        Units.inv_mul, one_mul]
    right_inv := fun y ↦ (EvolutionAlgebra.ofMatrixEquiv Bᵀ).injective <| funext fun i ↦ by
      simp only [toF, invF, LinearEquiv.apply_symm_apply, Equiv.apply_symm_apply, ← mul_assoc,
        Units.mul_inv, one_mul]
    map_add' := fun x y ↦ (EvolutionAlgebra.ofMatrixEquiv Bᵀ).injective <| funext fun i ↦ by
      simp only [toF, map_add, LinearEquiv.apply_symm_apply, Pi.add_apply, mul_add]
    map_smul' := fun r x ↦ (EvolutionAlgebra.ofMatrixEquiv Bᵀ).injective <| funext fun i ↦ by
      simp only [toF, map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul]
      ring
    map_mul' := fun x y ↦ (EvolutionAlgebra.ofMatrixEquiv Bᵀ).injective <| funext fun i ↦ by
      change (t (σ.symm i) : R) * ((x * y) (σ.symm i)) = (toF x * toF y) i
      rw [EvolutionAlgebra.ofMatrix_mul_apply, EvolutionAlgebra.ofMatrix_mul_apply,
        Finset.mul_sum]
      symm
      rw [← Equiv.sum_comp σ (fun u ↦ Bᵀ u i * (toF x u * toF y u))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hij := h (σ.symm i) j
      rw [Equiv.apply_symm_apply] at hij
      have htx : toF x (σ j) = (t j : R) * x j := by
        change (t (σ.symm (σ j)) : R) * x (σ.symm (σ j)) = _
        rw [σ.symm_apply_apply]
      have hty : toF y (σ j) = (t j : R) * y j := by
        change (t (σ.symm (σ j)) : R) * y (σ.symm (σ j)) = _
        rw [σ.symm_apply_apply]
      change B i (σ j) * (toF x (σ j) * toF y (σ j)) =
        (t (σ.symm i) : R) * (A (σ.symm i) j * (x j * y j))
      rw [htx, hty]
      linear_combination -(x j * y j) * hij }

private lemma colEvolutionAlgebra_iso_imp_monomial {n : ℕ} {F : Type u} [Field F]
    (A B : GL (Fin n) F) (φ : ColEvolutionAlgebra A.val ≃ₙₐ[F] ColEvolutionAlgebra B.val) :
    ∃ (σ : Equiv.Perm (Fin n)) (t : Fin n → Fˣ),
      MulOpposite.op (monomialElem σ t) • B = A := by
  let eA : Module.Basis (Fin n) F (ColEvolutionAlgebra A.val) :=
    EvolutionAlgebra.stdBasis A.valᵀ
  let eB : Module.Basis (Fin n) F (ColEvolutionAlgebra B.val) :=
    EvolutionAlgebra.stdBasis B.valᵀ
  have heA : EvolutionAlgebra.IsNaturalBasis eA := EvolutionAlgebra.isNaturalBasis_stdBasis A.valᵀ
  have heB : EvolutionAlgebra.IsNaturalBasis eB := EvolutionAlgebra.isNaturalBasis_stdBasis B.valᵀ
  have hperfB : NonAssocAlgebra.IsPerfect F (ColEvolutionAlgebra B.val) :=
    (isPerfect_colEvolutionAlgebra_iff_isUnit B.val).mpr B.isUnit
  let c : Module.Basis (Fin n) F (ColEvolutionAlgebra B.val) :=
    eA.map (NonAssocAlgebra.toLinearEquiv φ)
  obtain ⟨σ, t, hc⟩ := EvolutionAlgebra.exists_perm_units_of_isNaturalBasis_of_isPerfect
    eB c heB (heA.map φ) hperfB
  have hmat := fun j i ↦ EvolutionAlgebra.structureMatrix_eq_of_monomial_basis (hc := hc) j i
  have hc_struct : ∀ j i : Fin n,
      EvolutionAlgebra.structureMatrix c j i = A.val i j := fun j i ↦ by
    simp only [EvolutionAlgebra.structureMatrix_apply, c, Module.Basis.map_apply,
      NonAssocAlgebra.toLinearEquiv_apply, ← map_mul φ, Module.Basis.map_repr,
      LinearEquiv.trans_apply, NonAssocAlgebra.toLinearEquiv_symm_apply,
      NonUnitalAlgEquiv.symm_apply_apply]
    change (EvolutionAlgebra.structureMatrix eA) j i = A.val i j
    rw [EvolutionAlgebra.structureMatrix_stdBasis, Matrix.transpose_apply]
  have hb_struct : ∀ j i : Fin n,
      EvolutionAlgebra.structureMatrix eB j i = B.val i j := fun j i ↦ by
    rw [EvolutionAlgebra.structureMatrix_stdBasis, Matrix.transpose_apply]
  refine ⟨σ, t, Units.ext ?_⟩
  ext i j
  rw [op_monomialElem_smul_apply]
  have hij := hmat j i
  rw [hc_struct j i, hb_struct (σ j) (σ i)] at hij
  calc ((t i)⁻¹ : Fˣ) * B.val (σ i) (σ j) * (t j : F) ^ 2
      = ((t i)⁻¹ : Fˣ) * ((t j : F) ^ 2 * B.val (σ i) (σ j)) := by ring
    _ = ((t i)⁻¹ : Fˣ) * ((t i : F) * A.val i j) := by rw [← hij]
    _ = (((t i)⁻¹ : Fˣ) * (t i : F)) * A.val i j := by ring
    _ = A.val i j := by simp

/-- For `A, B ∈ GL_n(F)`, the idempotent evolution algebras `ColEvolutionAlgebra A.val` and
`ColEvolutionAlgebra B.val` are isomorphic if and only if `A` and `B` lie in the same orbit of
`(MonomialSemidirect n F)ᵐᵒᵖ` on `GL_n(F)`. -/
theorem colEvolutionAlgebra_isomorphic_iff_orbitRel {n : ℕ} {F : Type u} [Field F]
    (A B : GL (Fin n) F) :
    Nonempty (ColEvolutionAlgebra A.val ≃ₙₐ[F] ColEvolutionAlgebra B.val) ↔
      MulAction.orbitRel (MonomialSemidirect n F)ᵐᵒᵖ (GL (Fin n) F) A B := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨φ⟩
    obtain ⟨σ, t, hEq⟩ := colEvolutionAlgebra_iso_imp_monomial A B φ
    exact ⟨MulOpposite.op (monomialElem σ t), hEq⟩
  · rintro ⟨g, hg⟩
    let σ : Equiv.Perm (Fin n) := g.unop.right
    let t : Fin n → Fˣ := (torusPermAut n F σ).symm g.unop.left
    have hg_eq : g = MulOpposite.op (monomialElem σ t) := by
      apply MulOpposite.unop_injective
      ext <;> simp [σ, t]
    rw [hg_eq] at hg
    refine ⟨colMonomialIso A.val B.val σ t fun i j ↦ ?_⟩
    have hij : ((MulOpposite.op (monomialElem σ t) • B : GL (Fin n) F) :
        Matrix (Fin n) (Fin n) F) i j = A.val i j := by rw [hg]
    rw [op_monomialElem_smul_apply] at hij
    calc (t i : F) * A.val i j
        = (t i : F) * (((t i)⁻¹ : Fˣ) * B.val (σ i) (σ j) * (t j : F) ^ 2) := by rw [← hij]
      _ = ((t i : F) * ((t i)⁻¹ : Fˣ)) * B.val (σ i) (σ j) * (t j : F) ^ 2 := by ring
      _ = B.val (σ i) (σ j) * (t j : F) ^ 2 := by simp

/-- **Elduque–Labra isomorphism theorem** on nonsingular column-convention structure matrices: for
invertible `A, B : Matrix (Fin n) (Fin n) F`, `ColEvolutionAlgebra A` and `ColEvolutionAlgebra B`
are isomorphic as non-unital `F`-algebras if and only if there exist `σ ∈ S_n` and an invertible
matrix `P` with `P i j ≠ 0 ↔ i = σ j` and `P⁻¹ * B * P^{(2)} = A`. -/
theorem elduque_labra_isomorphic_iff {n : ℕ} {F : Type u} [Field F]
    {A B : Matrix (Fin n) (Fin n) F} (hA : IsUnit A) (hB : IsUnit B) :
    Nonempty (ColEvolutionAlgebra A ≃ₙₐ[F] ColEvolutionAlgebra B) ↔
      ∃ (σ : Equiv.Perm (Fin n)) (P : Matrix (Fin n) (Fin n) F),
        IsUnit P ∧ (∀ i j : Fin n, P i j ≠ 0 ↔ i = σ j) ∧ P⁻¹ * B * hadamardSq P = A := by
  have huA : (hA.unit : Matrix (Fin n) (Fin n) F) = A := hA.unit_spec
  have huB : (hB.unit : Matrix (Fin n) (Fin n) F) = B := hB.unit_spec
  rw [← huA, ← huB, colEvolutionAlgebra_isomorphic_iff_orbitRel hA.unit hB.unit,
    MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg⟩
    let σ : Equiv.Perm (Fin n) := g.unop.right
    let t : Fin n → Fˣ := (torusPermAut n F σ).symm g.unop.left
    have hg_eq : g.unop = monomialElem σ t := by ext <;> simp [σ, t]
    let uP : GL (Fin n) F := monomialToGL n F (monomialElem σ t)
    refine ⟨σ, uP.val, uP.isUnit, (exists_monomialElem_of_support_iff σ uP.val).mpr ⟨t, rfl⟩, ?_⟩
    have hval := congrArg (fun u : GL (Fin n) F ↦ (u : Matrix (Fin n) (Fin n) F)) hg
    change ((MulOpposite.op g.unop • hB.unit : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
      (hA.unit : Matrix (Fin n) (Fin n) F) at hval
    rw [hg_eq, op_smul_gl_val, Matrix.GeneralLinearGroup.coe_inv] at hval
    exact hval
  · rintro ⟨σ, P, _, hsupp, hPBA⟩
    obtain ⟨t, rfl⟩ := (exists_monomialElem_of_support_iff σ P).mp hsupp
    refine ⟨MulOpposite.op (monomialElem σ t), Units.ext ?_⟩
    rw [op_smul_gl_val, Matrix.GeneralLinearGroup.coe_inv]
    exact hPBA

end ElduqueLabra

/-! ### 4. Universal model classification and orbit bijection -/

section UniversalAndOrbitBijection

/-- Bilinear multiplication map on `Fin n → R` corresponding to `ColEvolutionAlgebra M`. -/
def colMulMap {n : ℕ} {R : Type u} [CommRing R] (M : Matrix (Fin n) (Fin n) R) :
    (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R) where
  toFun x :=
    { toFun := fun y j ↦ ∑ i : Fin n, M j i * (x i * y i)
      map_add' := fun y₁ y₂ ↦ funext fun j ↦ by
        change ∑ i : Fin n, M j i * (x i * (y₁ i + y₂ i)) =
          (∑ i : Fin n, M j i * (x i * y₁ i)) + ∑ i : Fin n, M j i * (x i * y₂ i)
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      map_smul' := fun r y ↦ funext fun j ↦ by
        change ∑ i : Fin n, M j i * (x i * (r * y i)) =
          r * ∑ i : Fin n, M j i * (x i * y i)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ funext fun j ↦ by
    change ∑ i : Fin n, M j i * ((x₁ i + x₂ i) * y i) =
      (∑ i : Fin n, M j i * (x₁ i * y i)) + ∑ i : Fin n, M j i * (x₂ i * y i)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  map_smul' r x := LinearMap.ext fun y ↦ funext fun j ↦ by
    change ∑ i : Fin n, M j i * ((r * x i) * y i) =
      r * ∑ i : Fin n, M j i * (x i * y i)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

@[simp, grind =]
theorem colMulMap_apply {n : ℕ} {R : Type u} [CommRing R] (M : Matrix (Fin n) (Fin n) R)
    (x y : Fin n → R) (j : Fin n) :
    colMulMap M x y j = ∑ i : Fin n, M j i * (x i * y i) := by rfl

/-- Canonical non-unital `R`-algebra isomorphism identifying `ModelAlgebra (colMulMap M)` with
`ColEvolutionAlgebra M`. -/
def colModelAlgebraEquiv {n : ℕ} {R : Type u} [CommRing R] (M : Matrix (Fin n) (Fin n) R) :
    ModelAlgebra (colMulMap M) ≃ₙₐ[R] ColEvolutionAlgebra M where
  toFun x := (EvolutionAlgebra.ofMatrixEquiv Mᵀ).symm x.coords
  invFun v := ⟨EvolutionAlgebra.ofMatrixEquiv Mᵀ v⟩
  left_inv _ := ModelAlgebra.ext rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_mul' _ _ := rfl

/-- The `n`-dimensional idempotent evolution algebra model attached to `A ∈ GL_n(F)`. -/
def modelOfGL {n : ℕ} {F : Type u} [Field F] (A : GL (Fin n) F) :
    IdempotentEvolutionModel n F where
  mulMap := colMulMap A.val
  isEvolution := (EvolutionAlgebra.isEvolutionAlgebra_congr (colModelAlgebraEquiv A.val)).mpr
    (EvolutionAlgebra.isEvolutionAlgebra_ofMatrix A.valᵀ)
  isPerfect := (NonAssocAlgebra.isPerfect_congr (colModelAlgebraEquiv A.val)).mpr
    ((isPerfect_colEvolutionAlgebra_iff_isUnit A.val).mpr A.isUnit)

@[simp, grind =]
theorem modelOfGL_mulMap {n : ℕ} {F : Type u} [Field F] (A : GL (Fin n) F) :
    (modelOfGL A).mulMap = colMulMap A.val := by rfl

/-- Explicit non-unital `F`-algebra isomorphism between `ModelAlgebra (modelOfGL A).mulMap` and
`ColEvolutionAlgebra A.val`. -/
def modelAlgebraEquivCol {n : ℕ} {F : Type u} [Field F] (A : GL (Fin n) F) :
    ModelAlgebra (modelOfGL A).mulMap ≃ₙₐ[F] ColEvolutionAlgebra A.val :=
  colModelAlgebraEquiv A.val

@[simp]
theorem mkIsoClass_modelOfGL_eq_iff {n : ℕ} {F : Type u} [Field F] (A B : GL (Fin n) F) :
    mkIsoClass (modelOfGL A) = mkIsoClass (modelOfGL B) ↔
      MulAction.orbitRel (MonomialSemidirect n F)ᵐᵒᵖ (GL (Fin n) F) A B := by
  rw [mkIsoClass_eq_iff, ← colEvolutionAlgebra_isomorphic_iff_orbitRel]
  exact ⟨fun ⟨e⟩ ↦ ⟨(modelAlgebraEquivCol A).symm.trans (e.trans (modelAlgebraEquivCol B))⟩,
    fun ⟨e⟩ ↦ ⟨(modelAlgebraEquivCol A).trans (e.trans (modelAlgebraEquivCol B).symm)⟩⟩

private def ofMatrixCongr {ι R : Type*} [Fintype ι] [CommRing R] {ω₁ ω₂ : Matrix ι ι R}
    (h : ω₁ = ω₂) : EvolutionAlgebra.OfMatrix ω₁ ≃ₙₐ[R] EvolutionAlgebra.OfMatrix ω₂ := by
  subst h
  exact NonUnitalAlgEquiv.refl R _

/-- **Universal structure-matrix realization**: every `n`-dimensional idempotent evolution algebra
`E` over a field `F` (in an arbitrary universe `Type v`) is isomorphic to `ColEvolutionAlgebra A`
for some nonsingular matrix `A ∈ GL_n(F)`. -/
theorem exists_gl_equiv_of_isPerfect {n : ℕ} {F : Type u} [Field F]
    (E : Type v) [NonUnitalNonAssocRing E] [Module F E] [IsScalarTower F E E]
    [SMulCommClass F E E] [FiniteDimensional F E]
    (hE : EvolutionAlgebra.IsEvolutionAlgebra F E) (hperf : NonAssocAlgebra.IsPerfect F E)
    (hdim : Module.finrank F E = n) :
    ∃ A : GL (Fin n) F, Nonempty (E ≃ₙₐ[F] ColEvolutionAlgebra A.val) := by
  obtain ⟨s, b₀, hb₀⟩ := hE
  let _ : Fintype s := FiniteDimensional.fintypeBasisIndex b₀
  have hcard : Fintype.card s = Fintype.card (Fin n) := by
    rw [Fintype.card_fin, ← Module.finrank_eq_card_basis b₀, hdim]
  let eIdx : s ≃ Fin n := Fintype.equivOfCardEq hcard
  let b : Module.Basis (Fin n) F E := b₀.reindex eIdx
  have hb : EvolutionAlgebra.IsNaturalBasis b := fun i j hij ↦ by
    simp only [b, Module.Basis.reindex_apply]
    exact hb₀ _ _ (eIdx.symm.injective.ne hij)
  have hunit : IsUnit (EvolutionAlgebra.structureMatrix b)ᵀ :=
    (isPerfect_iff_isUnit_transpose_structureMatrix b hb).mp hperf
  refine ⟨hunit.unit, ?_⟩
  have hval : EvolutionAlgebra.structureMatrix b = (hunit.unit : Matrix (Fin n) (Fin n) F)ᵀ := by
    rw [hunit.unit_spec, Matrix.transpose_transpose]
  exact ⟨(EvolutionAlgebra.equivOfMatrix b hb).trans (ofMatrixCongr hval)⟩

/-- **Universal isomorphism-class classification**: every `n`-dimensional idempotent evolution
algebra `E` over a field `F` determines a unique class `c : IdempotentEvolutionIsoClass n F` whose
representing models are precisely those isomorphic to `E`. -/
theorem existsUnique_isoClass_of_isPerfect {n : ℕ} {F : Type u} [Field F]
    (E : Type v) [NonUnitalNonAssocRing E] [Module F E] [IsScalarTower F E E]
    [SMulCommClass F E E] [FiniteDimensional F E]
    (hE : EvolutionAlgebra.IsEvolutionAlgebra F E) (hperf : NonAssocAlgebra.IsPerfect F E)
    (hdim : Module.finrank F E = n) :
    ∃! c : IdempotentEvolutionIsoClass n F,
      ∀ M : IdempotentEvolutionModel n F,
        mkIsoClass M = c → Nonempty (E ≃ₙₐ[F] ModelAlgebra M.mulMap) := by
  obtain ⟨A, ⟨eA⟩⟩ := exists_gl_equiv_of_isPerfect E hE hperf hdim
  refine ⟨mkIsoClass (modelOfGL A), fun M hM ↦ ?_, fun c' hc' ↦ ?_⟩
  · obtain ⟨eM⟩ := (mkIsoClass_eq_iff M (modelOfGL A)).mp hM
    exact ⟨eA.trans ((modelAlgebraEquivCol A).symm.trans eM.symm)⟩
  · obtain ⟨M', rfl⟩ := mkIsoClass_surjective c'
    obtain ⟨eM'⟩ := hc' M' rfl
    exact (mkIsoClass_eq_iff M' (modelOfGL A)).mpr
      ⟨eM'.symm.trans (eA.trans (modelAlgebraEquivCol A).symm)⟩

private noncomputable def orbitToIsoClass (n : ℕ) (F : Type u) [Field F] :
    MulAction.orbitRel.Quotient (MonomialSemidirect n F)ᵐᵒᵖ (GL (Fin n) F) →
      IdempotentEvolutionIsoClass n F :=
  Quotient.lift (fun A ↦ mkIsoClass (modelOfGL A)) fun A B hAB ↦
    (mkIsoClass_modelOfGL_eq_iff A B).mpr hAB

private lemma orbitToIsoClass_bijective (n : ℕ) (F : Type u) [Field F] :
    Function.Bijective (orbitToIsoClass n F) := by
  refine ⟨fun q₁ q₂ hq ↦ ?_, fun c ↦ ?_⟩
  · induction q₁ using Quotient.inductionOn' with | _ A =>
    induction q₂ using Quotient.inductionOn' with | _ B =>
    exact Quotient.sound' ((mkIsoClass_modelOfGL_eq_iff A B).mp hq)
  · obtain ⟨M, rfl⟩ := mkIsoClass_surjective c
    let _ : FiniteDimensional F (ModelAlgebra M.mulMap) :=
      Module.Finite.equiv (modelAlgebraLinearEquiv M.mulMap).symm
    have hdim : Module.finrank F (ModelAlgebra M.mulMap) = n := by
      rw [(modelAlgebraLinearEquiv M.mulMap).finrank_eq, Module.finrank_fin_fun]
    obtain ⟨A, ⟨eA⟩⟩ := exists_gl_equiv_of_isPerfect (ModelAlgebra M.mulMap)
      M.isEvolution M.isPerfect hdim
    refine ⟨Quotient.mk'' A, (mkIsoClass_eq_iff (modelOfGL A) M).mpr ?_⟩
    exact ⟨(modelAlgebraEquivCol A).trans eA.symm⟩

/-- **Orbit bijection**: isomorphism classes of `n`-dimensional idempotent evolution algebras over
an arbitrary field `F` are in canonical bijection with the `(MonomialSemidirect n F)ᵐᵒᵖ`-orbits on
`GL_n(F)`. -/
noncomputable def isoClassEquivOrbit (n : ℕ) (F : Type u) [Field F] :
    IdempotentEvolutionIsoClass n F ≃
      MulAction.orbitRel.Quotient (MonomialSemidirect n F)ᵐᵒᵖ (GL (Fin n) F) :=
  (Equiv.ofBijective (orbitToIsoClass n F) (orbitToIsoClass_bijective n F)).symm

@[simp]
theorem isoClassEquivOrbit_symm_mk {n : ℕ} {F : Type u} [Field F] (A : GL (Fin n) F) :
    (isoClassEquivOrbit n F).symm (Quotient.mk'' A) = mkIsoClass (modelOfGL A) := by rfl

@[simp]
theorem isoClassEquivOrbit_mkIsoClass_modelOfGL {n : ℕ} {F : Type u} [Field F]
    (A : GL (Fin n) F) :
    isoClassEquivOrbit n F (mkIsoClass (modelOfGL A)) = Quotient.mk'' A := by
  apply (isoClassEquivOrbit n F).symm.injective
  simp

/-- The number `numIsoClasses n F` of isomorphism classes of `n`-dimensional idempotent evolution
algebras over `F` equals the `Nat.card` of the orbit space `GL_n(F) / G`. -/
theorem numIsoClasses_eq_card_orbits (n : ℕ) (F : Type u) [Field F] :
    numIsoClasses n F =
      Nat.card (MulAction.orbitRel.Quotient (MonomialSemidirect n F)ᵐᵒᵖ (GL (Fin n) F)) := by
  rw [numIsoClasses_def, Nat.card_congr (isoClassEquivOrbit n F)]

end UniversalAndOrbitBijection

end Papers.arxiv_2310_12368
