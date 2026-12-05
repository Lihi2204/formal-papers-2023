/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sherwin Kouchekian, Boris Shektman, "On
   simultaneous similarity of families of commuting operators", arXiv:2305.01196 (v1),
   https://arxiv.org/abs/2305.01196v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.MvPolynomial.CommutingEval
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

/-!
# Commuting Operator Families, Simultaneous Similarity, and Multi-Cyclic Subspaces

This module develops the foundational definitions and algebraic-topological API for simultaneous
similarity and $k$-cyclicity of commuting operator and matrix families from Sections 1 and 2 of
Kouchekian and Shekhtman, *On simultaneous similarity of families of commuting operators*
(`arXiv:2305.01196v1`):

1. **Commuting families and simultaneous similarity** (`Papers.arxiv_2305_01196.IsCommutingTuple`,
   `Papers.arxiv_2305_01196.AreSimultaneouslySimilar`): pairwise commuting indexed families in a
   monoid or algebra, simultaneous conjugation by a unit (`S : Rˣ` with `B j = S * A j * S⁻¹`),
   equivalence relation structure, transfer along multiplicative equivalences, and conjugation
   functoriality of `MvPolynomial.aevalOfCommute`.
2. **Continuous linear equivalence characterizations**
   (`Papers.arxiv_2305_01196.areSimultaneouslySimilar_iff_continuousLinearEquiv`,
   `Papers.arxiv_2305_01196.areSimultaneouslySimilar_iff_intertwine`): equivalence between unit
   conjugation in `X →L[ℂ] X` and intertwining by a bounded linear isomorphism `S : X ≃L[ℂ] X`.
3. **Multi-cyclic polynomial subspaces and $k$-cyclicity**
   (`Papers.arxiv_2305_01196.polyTupleCombination`,
   `Papers.arxiv_2305_01196.polyTupleSubmodule`,
   `Papers.arxiv_2305_01196.IsCyclicTuple`,
   `Papers.arxiv_2305_01196.IsKCyclic`,
   `Papers.arxiv_2305_01196.polyVanishingSet`): the linear subspace
   $\mathcal{L}_{\mathbf{A}}(\mathbf{u}) = \{\sum_{j=1}^k p_j(\mathbf{A}) u_j : p_j \in
   \mathbb{C}[z_1, \dots, z_m]\}$, density characterization of cyclic $k$-tuples and $k$-cyclic
   $m$-tuples, polynomial vanishing syzygy sets, invariance under $A_\ell$, and specialization to
   classical single-operator cyclicity when $m = k = 1$.

## Main declarations

* `Papers.arxiv_2305_01196.IsCommutingTuple`,
  `Papers.arxiv_2305_01196.AreSimultaneouslySimilar`,
  `Papers.arxiv_2305_01196.areSimultaneouslySimilar_equivalence`,
  `Papers.arxiv_2305_01196.aevalOfCommute_conj_units`: commuting tuples, simultaneous
  similarity, and conjugation of multivariate polynomial evaluations.
* `Papers.arxiv_2305_01196.polyTupleCombination`,
  `Papers.arxiv_2305_01196.polyTupleSubmodule`,
  `Papers.arxiv_2305_01196.IsCyclicTuple`,
  `Papers.arxiv_2305_01196.IsKCyclic`,
  `Papers.arxiv_2305_01196.polyVanishingSet`: polynomial-tuple evaluation,
  $\mathcal{L}_{\mathbf{A}}(\mathbf{u})$, cyclic $k$-tuples, $k$-cyclicity, and polynomial
  vanishing sets.
* `Papers.arxiv_2305_01196.isCyclicTuple_singleton_iff_topologicalClosure_span_eq_top`:
  compatibility between `IsCyclicTuple` for $(m, k) = (1, 1)$ and classical single-operator
  cyclicity.

## Source correspondence

* `main.tex` (`arXiv:2305.01196v1`):
  - Section 1, lines 123–127 (commuting $m$-tuples, simultaneous similarity, $p(\mathbf{A})$):
    `Papers.arxiv_2305_01196.IsCommutingTuple`,
    `Papers.arxiv_2305_01196.AreSimultaneouslySimilar`,
    `Papers.arxiv_2305_01196.areSimultaneouslySimilar_iff_continuousLinearEquiv`,
    `Papers.arxiv_2305_01196.areSimultaneouslySimilar_iff_intertwine`.
  - Section 2,  and  (lines 136–142):
    `Papers.arxiv_2305_01196.polyTupleCombination`,
    `Papers.arxiv_2305_01196.polyTupleSubmodule`,
    `Papers.arxiv_2305_01196.IsCyclicTuple`,
    `Papers.arxiv_2305_01196.IsKCyclic`,
    `Papers.arxiv_2305_01196.isCyclicTuple_singleton_iff_topologicalClosure_span_eq_top`.

## Formalization notes

None in Sections 1–2 (see `Papers/arxiv_2305_01196/README.md`, `## Formalization Notes`, for
Section 4).
-/

public section

namespace Papers.arxiv_2305_01196

/-! ### 1. Commuting families and simultaneous similarity in monoids and algebras -/

section Monoid

variable {ι R S : Type*}

/-- An indexed family `A : ι → R` in a type with multiplication is a *commuting tuple* if its
entries commute pairwise (`A i * A j = A j * A i` for all `i, j`). -/
abbrev IsCommutingTuple [Mul R] (A : ι → R) : Prop :=
  ∀ i j, Commute (A i) (A j)

theorem isCommutingTuple_def [Mul R] (A : ι → R) :
    IsCommutingTuple A = ∀ i j, Commute (A i) (A j) := rfl

theorem isCommutingTuple_iff [Mul R] {A : ι → R} :
    IsCommutingTuple A ↔ ∀ i j, Commute (A i) (A j) := Iff.rfl

/-- Any family indexed by a subsingleton type is automatically a commuting tuple. -/
theorem isCommutingTuple_of_subsingleton [Mul R] [Subsingleton ι] (A : ι → R) :
    IsCommutingTuple A := fun i j ↦ by
  rw [Subsingleton.elim i j]

/-- Two indexed families `A, B : ι → R` in a monoid `R` are *simultaneously similar* if there
exists a unit `U : Rˣ` such that `B j = U * A j * U⁻¹` for every `j : ι`. -/
def AreSimultaneouslySimilar [Monoid R] (A B : ι → R) : Prop :=
  ∃ U : Rˣ, ∀ j, B j = (U : R) * A j * (↑U⁻¹ : R)

theorem areSimultaneouslySimilar_def [Monoid R] (A B : ι → R) :
    AreSimultaneouslySimilar A B = ∃ U : Rˣ, ∀ j, B j = (U : R) * A j * (↑U⁻¹ : R) := by
  rw [AreSimultaneouslySimilar]

@[simp, grind =]
theorem areSimultaneouslySimilar_iff [Monoid R] {A B : ι → R} :
    AreSimultaneouslySimilar A B ↔ ∃ U : Rˣ, ∀ j, B j = (U : R) * A j * (↑U⁻¹ : R) := Iff.rfl

/-- Simultaneous similarity is reflexive. -/
@[refl]
theorem AreSimultaneouslySimilar.refl [Monoid R] (A : ι → R) :
    AreSimultaneouslySimilar A A :=
  ⟨1, fun j ↦ by simp⟩

/-- Simultaneous similarity is symmetric. -/
@[symm]
theorem AreSimultaneouslySimilar.symm [Monoid R] {A B : ι → R}
    (h : AreSimultaneouslySimilar A B) : AreSimultaneouslySimilar B A := by
  rcases h with ⟨U, hU⟩
  refine ⟨U⁻¹, fun j ↦ ?_⟩
  rw [hU j]
  simp [mul_assoc]

/-- Symmetric swap of arguments for `AreSimultaneouslySimilar`. -/
theorem areSimultaneouslySimilar_comm [Monoid R] {A B : ι → R} :
    AreSimultaneouslySimilar A B ↔ AreSimultaneouslySimilar B A :=
  ⟨AreSimultaneouslySimilar.symm, AreSimultaneouslySimilar.symm⟩

/-- Simultaneous similarity is transitive. -/
@[trans]
theorem AreSimultaneouslySimilar.trans [Monoid R] {A B C : ι → R}
    (hAB : AreSimultaneouslySimilar A B) (hBC : AreSimultaneouslySimilar B C) :
    AreSimultaneouslySimilar A C := by
  rcases hAB with ⟨U, hU⟩
  rcases hBC with ⟨V, hV⟩
  refine ⟨V * U, fun j ↦ ?_⟩
  rw [hV j, hU j, mul_inv_rev, Units.val_mul, Units.val_mul]
  simp only [mul_assoc]

/-- Simultaneous similarity is an equivalence relation on `ι → R`. -/
theorem areSimultaneouslySimilar_equivalence (ι R : Type*) [Monoid R] :
    Equivalence (AreSimultaneouslySimilar (ι := ι) (R := R)) :=
  ⟨AreSimultaneouslySimilar.refl, AreSimultaneouslySimilar.symm, AreSimultaneouslySimilar.trans⟩

/-- Simultaneous similarity is preserved and reflected by any multiplicative equivalence
`e : R ≃* S`. -/
theorem areSimultaneouslySimilar_comp_iff [Monoid R] [Monoid S] (e : R ≃* S)
    {A B : ι → R} :
    AreSimultaneouslySimilar (e ∘ A) (e ∘ B) ↔ AreSimultaneouslySimilar A B := by
  refine ⟨fun ⟨V, hV⟩ ↦ ⟨Units.map e.symm.toMonoidHom V, fun j ↦ ?_⟩,
    fun ⟨U, hU⟩ ↦ ⟨Units.map e.toMonoidHom U, fun j ↦ ?_⟩⟩
  · apply e.injective
    simpa [Function.comp_apply, map_mul] using hV j
  · simp [Function.comp_apply, hU j, map_mul]

/-- Pairwise commutativity is preserved across simultaneous similarity. -/
theorem AreSimultaneouslySimilar.isCommutingTuple [Monoid R] {A B : ι → R}
    (hsim : AreSimultaneouslySimilar A B) (hA : IsCommutingTuple A) :
    IsCommutingTuple B := by
  rcases hsim with ⟨U, hU⟩
  intro i j
  rw [Commute, SemiconjBy, hU i, hU j]
  have cancel_mid : ∀ x y : R,
      ((U : R) * x * (↑U⁻¹ : R)) * ((U : R) * y * (↑U⁻¹ : R)) =
        (U : R) * (x * y) * (↑U⁻¹ : R) := fun x y ↦ by
    calc
      ((U : R) * x * (↑U⁻¹ : R)) * ((U : R) * y * (↑U⁻¹ : R))
          = (U : R) * x * ((↑U⁻¹ : R) * (U : R)) * y * (↑U⁻¹ : R) := by simp only [mul_assoc]
      _ = (U : R) * (x * y) * (↑U⁻¹ : R) := by simp [mul_assoc]
  rw [cancel_mid, cancel_mid, (hA i j).eq]

/-- Two simultaneously similar families are commuting tuples simultaneously. -/
theorem AreSimultaneouslySimilar.isCommutingTuple_iff [Monoid R] {A B : ι → R}
    (hsim : AreSimultaneouslySimilar A B) :
    IsCommutingTuple A ↔ IsCommutingTuple B :=
  ⟨hsim.isCommutingTuple, hsim.symm.isCommutingTuple⟩

end Monoid

section Algebra

/-- Inner conjugation `x ↦ U * x * U⁻¹` by a unit `U : Rˣ` as a `K`-algebra homomorphism. -/
def unitsConjAlgHom (K : Type*) {R : Type*} [CommSemiring K] [Semiring R] [Algebra K R]
    (U : Rˣ) : R →ₐ[K] R where
  toFun x := (U : R) * x * (↑U⁻¹ : R)
  map_one' := by simp
  map_mul' x y := by
    calc
      (U : R) * (x * y) * (↑U⁻¹ : R)
          = (U : R) * x * ((↑U⁻¹ : R) * (U : R)) * y * (↑U⁻¹ : R) := by simp [mul_assoc]
      _ = ((U : R) * x * (↑U⁻¹ : R)) * ((U : R) * y * (↑U⁻¹ : R)) := by simp only [mul_assoc]
  map_zero' := by simp
  map_add' x y := by rw [mul_add, add_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, Units.mul_inv]

variable {σ K R : Type*} [CommSemiring K] [Semiring R] [Algebra K R]

theorem unitsConjAlgHom_def (U : Rˣ) (x : R) :
    unitsConjAlgHom K U x = (U : R) * x * (↑U⁻¹ : R) := by
  rw [unitsConjAlgHom]
  rfl

@[simp, grind =]
theorem unitsConjAlgHom_apply (U : Rˣ) (x : R) :
    unitsConjAlgHom K U x = (U : R) * x * (↑U⁻¹ : R) :=
  unitsConjAlgHom_def U x

/-- If `B j = U * A j * U⁻¹` for every `j`, then `p(B) = U * p(A) * U⁻¹` for every multivariate
polynomial `p`. -/
theorem aevalOfCommute_conj_units {A B : σ → R} (hA : IsCommutingTuple A)
    (hB : IsCommutingTuple B) (U : Rˣ) (hU : ∀ j, B j = (U : R) * A j * (↑U⁻¹ : R))
    (p : MvPolynomial σ K) :
    MvPolynomial.aevalOfCommute (R := K) hB p =
      (U : R) * MvPolynomial.aevalOfCommute (R := K) hA p * (↑U⁻¹ : R) := by
  have hcomp : (unitsConjAlgHom K U).comp (MvPolynomial.aevalOfCommute (R := K) hA) =
      MvPolynomial.aevalOfCommute (R := K) hB := by
    ext j
    simp [hU j]
  exact (DFunLike.congr_fun hcomp p).symm

/-- Inverse conjugation formula `p(A) = U⁻¹ * p(B) * U` when `B j = U * A j * U⁻¹` for all `j`. -/
theorem aevalOfCommute_inv_conj_units {A B : σ → R} (hA : IsCommutingTuple A)
    (hB : IsCommutingTuple B) (U : Rˣ) (hU : ∀ j, B j = (U : R) * A j * (↑U⁻¹ : R))
    (p : MvPolynomial σ K) :
    MvPolynomial.aevalOfCommute (R := K) hA p =
      (↑U⁻¹ : R) * MvPolynomial.aevalOfCommute (R := K) hB p * (U : R) := by
  rw [aevalOfCommute_conj_units hA hB U hU p]
  calc
    MvPolynomial.aevalOfCommute (R := K) hA p
        = ((↑U⁻¹ : R) * (U : R)) * MvPolynomial.aevalOfCommute (R := K) hA p *
            ((↑U⁻¹ : R) * (U : R)) := by
          simp
    _ = (↑U⁻¹ : R) *
          ((U : R) * MvPolynomial.aevalOfCommute (R := K) hA p * (↑U⁻¹ : R)) * (U : R) := by
          simp only [mul_assoc]

/-- Over `Fin 1`, `MvPolynomial.aevalOfCommute` coincides with `Polynomial.aeval` along
`MvPolynomial.uniqueAlgEquiv`. -/
theorem aevalOfCommute_fin_one_eq_aeval (T : R) (p : MvPolynomial (Fin 1) K) :
    MvPolynomial.aevalOfCommute (R := K)
        (isCommutingTuple_of_subsingleton (fun _ : Fin 1 ↦ T)) p =
      Polynomial.aeval T (MvPolynomial.uniqueAlgEquiv K (Fin 1) p) := by
  have hcomp :
      (Polynomial.aeval T).comp (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toAlgHom =
        MvPolynomial.aevalOfCommute (R := K)
          (isCommutingTuple_of_subsingleton (fun _ : Fin 1 ↦ T)) := by
    ext i
    simp [MvPolynomial.uniqueAlgEquiv_apply]
  exact (DFunLike.congr_fun hcomp p).symm

/-- Evaluating `(MvPolynomial.uniqueAlgEquiv K (Fin 1)).symm q` via `MvPolynomial.aevalOfCommute`
at `(fun _ ↦ T)` agrees with `Polynomial.aeval T q`. -/
theorem aevalOfCommute_uniqueAlgEquiv_symm (T : R) (q : Polynomial K) :
    MvPolynomial.aevalOfCommute (R := K)
        (isCommutingTuple_of_subsingleton (fun _ : Fin 1 ↦ T))
        ((MvPolynomial.uniqueAlgEquiv K (Fin 1)).symm q) =
      Polynomial.aeval T q := by
  rw [aevalOfCommute_fin_one_eq_aeval, AlgEquiv.apply_symm_apply]

end Algebra

/-! ### 2. Bounded operator tuples, multi-cyclic subspaces, and vanishing sets -/

section NormedSpace

variable {ι : Type*} {m k : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Simultaneous similarity in `X →L[ℂ] X` expressed via a bounded linear equivalence
`S : X ≃L[ℂ] X` satisfying `B j = S ∘L A j ∘L S⁻¹`. -/
theorem areSimultaneouslySimilar_iff_continuousLinearEquiv {A B : ι → (X →L[ℂ] X)} :
    AreSimultaneouslySimilar A B ↔
      ∃ S : X ≃L[ℂ] X,
        ∀ j, B j = S.toContinuousLinearMap * A j * S.symm.toContinuousLinearMap := by
  refine ⟨fun ⟨U, hU⟩ ↦ ⟨ContinuousLinearEquiv.ofUnit U, fun j ↦ ?_⟩,
    fun ⟨S, hS⟩ ↦ ⟨S.toUnit, fun j ↦ hS j⟩⟩
  ext x
  rw [hU j]
  rfl

/-- Simultaneous similarity in `X →L[ℂ] X` expressed in intertwining form `B j ∘L S = S ∘L A j`
for a bounded linear equivalence `S : X ≃L[ℂ] X`. -/
theorem areSimultaneouslySimilar_iff_intertwine {A B : ι → (X →L[ℂ] X)} :
    AreSimultaneouslySimilar A B ↔
      ∃ S : X ≃L[ℂ] X,
        ∀ j, (B j).comp S.toContinuousLinearMap = S.toContinuousLinearMap.comp (A j) := by
  rw [areSimultaneouslySimilar_iff_continuousLinearEquiv]
  refine exists_congr fun S ↦ forall_congr' fun j ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext x
    rw [h]
    simp [ContinuousLinearMap.mul_def]
  · ext x
    simpa [ContinuousLinearMap.mul_def] using DFunLike.congr_fun h (S.symm x)

/-- The $\mathbb{C}$-linear polynomial-tuple evaluation map
`(p₁, ..., pₖ) ↦ ∑ j, pⱼ(A) uⱼ` associated to a commuting $m$-tuple `A` on `X` and a $k$-tuple
`u : Fin k → X`. -/
noncomputable def polyTupleCombination {A : Fin m → (X →L[ℂ] X)}
    (hA : IsCommutingTuple A) (u : Fin k → X) :
    (Fin k → MvPolynomial (Fin m) ℂ) →ₗ[ℂ] X where
  toFun p := ∑ j : Fin k, (MvPolynomial.aevalOfCommute (R := ℂ) hA (p j)) (u j)
  map_add' p q := by
    simp only [Pi.add_apply, map_add, add_apply, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [Pi.smul_apply, AlgHom.map_smul_of_tower, smul_apply,
      RingHom.id_apply, Finset.smul_sum]

theorem polyTupleCombination_def {A : Fin m → (X →L[ℂ] X)}
    (hA : IsCommutingTuple A) (u : Fin k → X)
    (p : Fin k → MvPolynomial (Fin m) ℂ) :
    polyTupleCombination hA u p =
      ∑ j : Fin k, (MvPolynomial.aevalOfCommute (R := ℂ) hA (p j)) (u j) := by
  rw [polyTupleCombination]
  rfl

@[simp, grind =]
theorem polyTupleCombination_apply {A : Fin m → (X →L[ℂ] X)}
    (hA : IsCommutingTuple A) (u : Fin k → X)
    (p : Fin k → MvPolynomial (Fin m) ℂ) :
    polyTupleCombination hA u p =
      ∑ j : Fin k, (MvPolynomial.aevalOfCommute (R := ℂ) hA (p j)) (u j) :=
  polyTupleCombination_def hA u p

/-- The linear subspace $\mathcal{L}_{\mathbf{A}}(\mathbf{u}) = \{\sum_{j=1}^k p_j(\mathbf{A}) u_j :
p_j \in \mathbb{C}[z_1, \dots, z_m]\}$ of `X` generated by a commuting $m$-tuple `A` acting on a
$k$-tuple `u : Fin k → X`. -/
noncomputable def polyTupleSubmodule {A : Fin m → (X →L[ℂ] X)}
    (hA : IsCommutingTuple A) (u : Fin k → X) : Submodule ℂ X :=
  LinearMap.range (polyTupleCombination hA u)

theorem polyTupleSubmodule_def {A : Fin m → (X →L[ℂ] X)}
    (hA : IsCommutingTuple A) (u : Fin k → X) :
    polyTupleSubmodule hA u = LinearMap.range (polyTupleCombination hA u) := by
  rw [polyTupleSubmodule]

@[simp, grind =]
theorem mem_polyTupleSubmodule_iff {A : Fin m → (X →L[ℂ] X)}
    {hA : IsCommutingTuple A} {u : Fin k → X} {x : X} :
    x ∈ polyTupleSubmodule hA u ↔
      ∃ p : Fin k → MvPolynomial (Fin m) ℂ,
        (∑ j : Fin k, (MvPolynomial.aevalOfCommute (R := ℂ) hA (p j)) (u j)) = x := Iff.rfl

/-- Explicit set formula `(polyTupleSubmodule hA u : Set X) = {∑ j, pⱼ(A) uⱼ : pⱼ ∈ ℂ[z]}`. -/
theorem coe_polyTupleSubmodule_eq_setOf {A : Fin m → (X →L[ℂ] X)}
    (hA : IsCommutingTuple A) (u : Fin k → X) :
    (polyTupleSubmodule hA u : Set X) =
      {x : X | ∃ p : Fin k → MvPolynomial (Fin m) ℂ,
        (∑ j : Fin k, (MvPolynomial.aevalOfCommute (R := ℂ) hA (p j)) (u j)) = x} := by
  ext x
  exact mem_polyTupleSubmodule_iff

/-- Every polynomial combination `∑ j, pⱼ(A) uⱼ` belongs to `polyTupleSubmodule hA u`. -/
theorem polyTupleCombination_mem_polyTupleSubmodule {A : Fin m → (X →L[ℂ] X)}
    (hA : IsCommutingTuple A) (u : Fin k → X)
    (p : Fin k → MvPolynomial (Fin m) ℂ) :
    polyTupleCombination hA u p ∈ polyTupleSubmodule hA u :=
  ⟨p, rfl⟩

/-- Each generating vector `u i` belongs to `polyTupleSubmodule hA u`. -/
theorem generator_mem_polyTupleSubmodule {A : Fin m → (X →L[ℂ] X)}
    (hA : IsCommutingTuple A) (u : Fin k → X) (i : Fin k) :
    u i ∈ polyTupleSubmodule hA u := by
  classical
  refine ⟨fun j ↦ if j = i then 1 else 0, ?_⟩
  rw [polyTupleCombination_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Multiplying each coordinate polynomial by `X ℓ` corresponds to applying `A ℓ` to
`polyTupleCombination hA u p`. -/
theorem apply_polyTupleCombination {A : Fin m → (X →L[ℂ] X)}
    (hA : IsCommutingTuple A) (u : Fin k → X) (ℓ : Fin m)
    (p : Fin k → MvPolynomial (Fin m) ℂ) :
    A ℓ (polyTupleCombination hA u p) =
      polyTupleCombination hA u (fun j ↦ MvPolynomial.X ℓ * p j) := by
  rw [polyTupleCombination_apply, polyTupleCombination_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, MvPolynomial.aevalOfCommute_X]
  rfl

/-- The subspace $\mathcal{L}_{\mathbf{A}}(\mathbf{u})$ is invariant under each operator `A ℓ` of
the commuting $m$-tuple `A`. -/
theorem apply_mem_polyTupleSubmodule {A : Fin m → (X →L[ℂ] X)}
    (hA : IsCommutingTuple A) {u : Fin k → X} (ℓ : Fin m) {x : X}
    (hx : x ∈ polyTupleSubmodule hA u) : A ℓ x ∈ polyTupleSubmodule hA u := by
  rcases hx with ⟨p, rfl⟩
  rw [apply_polyTupleCombination]
  exact polyTupleCombination_mem_polyTupleSubmodule hA u _

/-- A $k$-tuple `u : Fin k → X` is a *cyclic $k$-tuple* for a commuting $m$-tuple `A` on `X` if
$\mathcal{L}_{\mathbf{A}}(\mathbf{u})$ is norm-dense in `X`. -/
def IsCyclicTuple {A : Fin m → (X →L[ℂ] X)} (hA : IsCommutingTuple A)
    (u : Fin k → X) : Prop :=
  Dense (polyTupleSubmodule hA u : Set X)

theorem isCyclicTuple_def {A : Fin m → (X →L[ℂ] X)} (hA : IsCommutingTuple A)
    (u : Fin k → X) :
    IsCyclicTuple hA u = Dense (polyTupleSubmodule hA u : Set X) := by
  rw [IsCyclicTuple]

@[simp, grind =]
theorem isCyclicTuple_iff {A : Fin m → (X →L[ℂ] X)} {hA : IsCommutingTuple A}
    {u : Fin k → X} :
    IsCyclicTuple hA u ↔ Dense (polyTupleSubmodule hA u : Set X) := Iff.rfl

/-- Characterization of `IsCyclicTuple` via `DenseRange` of `polyTupleCombination`. -/
theorem isCyclicTuple_iff_denseRange {A : Fin m → (X →L[ℂ] X)}
    (hA : IsCommutingTuple A) (u : Fin k → X) :
    IsCyclicTuple hA u ↔ DenseRange (polyTupleCombination hA u) := Iff.rfl

/-- Characterization of `IsCyclicTuple` via `Submodule.topologicalClosure` equaling `⊤`. -/
theorem isCyclicTuple_iff_topologicalClosure_eq_top {A : Fin m → (X →L[ℂ] X)}
    (hA : IsCommutingTuple A) (u : Fin k → X) :
    IsCyclicTuple hA u ↔ (polyTupleSubmodule hA u).topologicalClosure = ⊤ :=
  (polyTupleSubmodule hA u).dense_iff_topologicalClosure_eq_top

/-- A commuting $m$-tuple `A` on `X` is *$k$-cyclic* if there exists a cyclic $k$-tuple
`u : Fin k → X` for `A`. -/
def IsKCyclic (k : ℕ) {A : Fin m → (X →L[ℂ] X)} (hA : IsCommutingTuple A) : Prop :=
  ∃ u : Fin k → X, IsCyclicTuple hA u

theorem isKCyclic_def (k : ℕ) {A : Fin m → (X →L[ℂ] X)}
    (hA : IsCommutingTuple A) :
    IsKCyclic k hA = ∃ u : Fin k → X, IsCyclicTuple hA u := by
  rw [IsKCyclic]

@[simp, grind =]
theorem isKCyclic_iff {k : ℕ} {A : Fin m → (X →L[ℂ] X)}
    {hA : IsCommutingTuple A} :
    IsKCyclic k hA ↔ ∃ u : Fin k → X, IsCyclicTuple hA u := Iff.rfl

/-- Any cyclic $k$-tuple `u` for `A` witnesses `IsKCyclic k hA`. -/
theorem IsCyclicTuple.isKCyclic {A : Fin m → (X →L[ℂ] X)}
    {hA : IsCommutingTuple A} {u : Fin k → X} (hu : IsCyclicTuple hA u) :
    IsKCyclic k hA :=
  ⟨u, hu⟩

/-- The polynomial vanishing (syzygy) set
`{p ∈ (ℂ[z₁, ..., zₘ])ᵏ : ∑ j, pⱼ(A) uⱼ = 0}` of a commuting $m$-tuple `A` at `u`. -/
def polyVanishingSet {A : Fin m → (X →L[ℂ] X)} (hA : IsCommutingTuple A)
    (u : Fin k → X) : Set (Fin k → MvPolynomial (Fin m) ℂ) :=
  {p | ∑ j : Fin k, (MvPolynomial.aevalOfCommute (R := ℂ) hA (p j)) (u j) = 0}

theorem polyVanishingSet_def {A : Fin m → (X →L[ℂ] X)} (hA : IsCommutingTuple A)
    (u : Fin k → X) :
    polyVanishingSet hA u =
      {p | ∑ j : Fin k, (MvPolynomial.aevalOfCommute (R := ℂ) hA (p j)) (u j) = 0} := by
  rw [polyVanishingSet]

@[simp, grind =]
theorem mem_polyVanishingSet_iff {A : Fin m → (X →L[ℂ] X)}
    {hA : IsCommutingTuple A} {u : Fin k → X}
    {p : Fin k → MvPolynomial (Fin m) ℂ} :
    p ∈ polyVanishingSet hA u ↔
      ∑ j : Fin k, (MvPolynomial.aevalOfCommute (R := ℂ) hA (p j)) (u j) = 0 := Iff.rfl

/-- `polyVanishingSet hA u` coincides with the kernel of `polyTupleCombination hA u`. -/
theorem polyVanishingSet_eq_ker {A : Fin m → (X →L[ℂ] X)}
    (hA : IsCommutingTuple A) (u : Fin k → X) :
    polyVanishingSet hA u = (LinearMap.ker (polyTupleCombination hA u) : Set _) := by
  ext p
  simp [LinearMap.mem_ker]

/-- For a single operator `T : X →L[ℂ] X` (`m = 1`) and a single vector `v : X` (`k = 1`),
`polyTupleSubmodule` coincides with the $\mathbb{C}$-linear span of the forward orbit
`{(T ^ n) v : n ∈ ℕ}`. -/
theorem polyTupleSubmodule_singleton_eq_span_orbit (T : X →L[ℂ] X) (v : X) :
    polyTupleSubmodule (isCommutingTuple_of_subsingleton (fun _ : Fin 1 ↦ T))
        (fun _ : Fin 1 ↦ v) =
      Submodule.span ℂ (Set.range fun n : ℕ ↦ (T ^ n) v) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨p, rfl⟩
    rw [polyTupleCombination_apply, Fin.sum_univ_one, aevalOfCommute_fin_one_eq_aeval]
    set q : Polynomial ℂ := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) (p 0)
    induction q using Polynomial.induction_on' with
    | add r s hr hs =>
      rw [map_add, add_apply]
      exact Submodule.add_mem _ hr hs
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        smul_apply]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨n, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    refine ⟨fun _ ↦ MvPolynomial.X 0 ^ n, ?_⟩
    rw [polyTupleCombination_apply, Fin.sum_univ_one, map_pow, MvPolynomial.aevalOfCommute_X]

/-- For $(m, k) = (1, 1)$, `IsCyclicTuple` coincides with classical single-operator cyclicity
`(Submodule.span ℂ {T^n v : n ∈ ℕ}).topologicalClosure = ⊤`. -/
theorem isCyclicTuple_singleton_iff_topologicalClosure_span_eq_top (T : X →L[ℂ] X) (v : X) :
    IsCyclicTuple (isCommutingTuple_of_subsingleton (fun _ : Fin 1 ↦ T))
        (fun _ : Fin 1 ↦ v) ↔
      (Submodule.span ℂ (Set.range fun n : ℕ ↦ (T ^ n) v)).topologicalClosure = ⊤ := by
  rw [isCyclicTuple_iff_topologicalClosure_eq_top, polyTupleSubmodule_singleton_eq_span_orbit]

end NormedSpace

end Papers.arxiv_2305_01196
