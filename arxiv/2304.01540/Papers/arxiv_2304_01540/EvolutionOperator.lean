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

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2304_01540.GonosomalAlgebra

open scoped NonUnitalAlgEquiv

/-!
# Gonosomal Evolution Operators, Conjugacy, Non-Negative Cones, and Stochastic Algebras

Formalization of the first part of Section 4 (lines 509–694) of U. A. Rozikov,
S. K. Shoyimardonov, and R. Varro, *Gonosomal algebras and associated discrete-time dynamical
systems* (`arXiv:2304.01540v1`).

To any gonosomal algebra `A` we attach the quadratic evolution operator `W(z) = (1/2) z^2`
(`gonosomalOp`). We prove the bijection `e ↦ 2 e` between idempotents of `A` and fixed points of
`W`, equivariance `φ ∘ W₁ = W₂ ∘ φ` under algebra isomorphisms, the induced bijections on fixed
points and trajectory limit points for conjugate gonosomal operators, the canonical weight product
identity `ϖ(W(z)) = ϖ₁(z) ϖ₂(z)`, the lower bound `ϖ(z*) ≥ 4` for nonzero non-negative fixed
points of `W`, the characterization of cone-preserving gonosomal operators via non-negative
structure constants (`IsStochastic`), and the simplex bound `ϖ(W(z)) ≤ 1/4`.

## Main declarations

- `Papers.arxiv_2304_01540.gonosomalOp`: quadratic evolution operator `W(z) = 2⁻¹ • (z * z)`.
- `Papers.arxiv_2304_01540.idempotentsEquivFixedPoints`: bijection `e ↦ 2 e` between
  `NonAssocAlgebra.idempotents A` and `Function.fixedPoints gonosomalOp` (Proposition 5).
- `Papers.arxiv_2304_01540.algEquiv_comp_gonosomalOp`,
  `Papers.arxiv_2304_01540.AreConjugateOperators`,
  `Papers.arxiv_2304_01540.conjFixedPointsEquiv`,
  `Papers.arxiv_2304_01540.conjLimitPointsEquiv`: equivariance and conjugacy transport of fixed
  points and trajectory limit points (Proposition 6, Definition 2, Proposition 7).
- `Papers.arxiv_2304_01540.GonosomalBasis.nonnegCone`,
  `Papers.arxiv_2304_01540.GonosomalBasis.simplex`,
  `Papers.arxiv_2304_01540.GonosomalBasis.simplexEquivStdSimplex`,
  `Papers.arxiv_2304_01540.GonosomalBasis.l1Norm`: positive orthant `ℝ₊^{n+ν}`, frequency
  simplex `S^{n+ν-1}` (bridged to `Convexity.StdSimplex`), and coordinate `ℓ¹` norm.
- `Papers.arxiv_2304_01540.GonosomalBasis.four_le_weight_of_nonneg_isFixedPt`: `ϖ(z*) ≥ 4` for
  every nonzero non-negative fixed point of `W` (Proposition 8).
- `Papers.arxiv_2304_01540.GonosomalBasis.mapsTo_nonnegCone_gonosomalOp_iff`,
  `Papers.arxiv_2304_01540.GonosomalBasis.weight_gonosomalOp_le_quarter_of_mem_simplex`,
  `Papers.arxiv_2304_01540.GonosomalBasis.IsStochastic`,
  `Papers.arxiv_2304_01540.IsGonosomalStochasticAlgebra`: stochasticity characterization and
  simplex bound `ϖ(W(z)) ≤ 1/4` (Proposition 9, Definition 3).

## Source correspondence

- `main.tex` (`arXiv:2304.01540v1`):
  - Equations (4.1)–(4.4) (, , ,
    lines 520–572): `gonosomalOp`, `GonosomalBasis.femaleCoord_gonosomalOp`,
    `GonosomalBasis.maleCoord_gonosomalOp`, `forall_pos_iterate_gonosomalOp_eq_iff_isFixedPt`
  - Proposition 5 (lines 576–585): `idempotentsEquivFixedPoints`
  - Proposition 6 (, lines 588–594): `algEquiv_comp_gonosomalOp`
  - Definition 2 (, lines 597–601): `AreConjugateOperators`
  - Proposition 7 (, lines 611–624): `IsGonosomalAlgebra.isFixedPt_of_tendsto`,
    `conjFixedPointsEquiv`, `conjLimitPointsEquiv`
  - Equations (4.6)–(4.7) (, , lines 627–634):
    `GonosomalBasis.weight_gonosomalOp`
  - Proposition 8 (, lines 640–651):
    `GonosomalBasis.four_le_weight_of_nonneg_isFixedPt`
  - Proposition 9 (, lines 663–677):
    `GonosomalBasis.mapsTo_nonnegCone_gonosomalOp_iff`,
    `GonosomalBasis.weight_gonosomalOp_le_quarter_of_mem_simplex`
  - Definition 3 (lines 679–685): `GonosomalBasis.IsStochastic`, `IsGonosomalStochasticAlgebra`

## Formalization Notes

None in lines 509–694.
-/

@[expose] public section

namespace Papers.arxiv_2304_01540

/-! ### 1. Gonosomal operator `W(z) = (1/2) z^2`, idempotents, and conjugacy -/

section AlgebraicOperator

/-- The *gonosomal evolution operator* `W : A → A` defined by `W(z) = (1/2) z^2`. -/
noncomputable def gonosomalOp {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    (z : A) : A :=
  (2 : K)⁻¹ • (z * z)

theorem gonosomalOp_def {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A] (z : A) :
    gonosomalOp (K := K) z = (2 : K)⁻¹ • (z * z) := rfl

@[simp]
theorem gonosomalOp_zero {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A] :
    gonosomalOp (K := K) (0 : A) = 0 := by
  simp [gonosomalOp_def]

/-- Quadratic homogeneity `W(c • z) = c^2 • W(z)` of the gonosomal operator. -/
theorem gonosomalOp_smul {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (c : K) (z : A) :
    gonosomalOp (K := K) (c • z) = (c ^ 2) • gonosomalOp (K := K) z := by
  rw [gonosomalOp_def, gonosomalOp_def, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
    smul_smul]
  congr 1
  ring

/-- Along the ray through any fixed point `z*` of `W`, iterates scale by
`W^[t](c • z*) = c^(2^t) • z*`. -/
theorem gonosomalOp_iterate_smul_of_isFixedPt {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] {z : A}
    (hz : Function.IsFixedPt (gonosomalOp (K := K)) z) (c : K) (t : ℕ) :
    (gonosomalOp (K := K))^[t] (c • z) = (c ^ (2 ^ t)) • z := by
  induction t generalizing c with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, gonosomalOp_smul, hz.eq, ih (c ^ 2)]
    congr 1
    rw [← pow_mul, pow_succ']

/-- An element `z*` satisfies `W^[t](z*) = z*` for all `t ≥ 1` iff `z*` is a fixed point of `W`. -/
theorem forall_pos_iterate_gonosomalOp_eq_iff_isFixedPt {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] (z : A) :
    (∀ t : ℕ, 1 ≤ t → (gonosomalOp (K := K))^[t] z = z) ↔
      Function.IsFixedPt (gonosomalOp (K := K)) z :=
  ⟨fun h ↦ h 1 le_rfl, fun hz t _ ↦ hz.iterate t⟩

/-- Bijection `e ↦ 2 • e` between the idempotents of `A` and the fixed points of `gonosomalOp`. -/
noncomputable def idempotentsEquivFixedPoints {K A : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] :
    NonAssocAlgebra.idempotents A ≃ Function.fixedPoints (gonosomalOp (K := K) (A := A)) where
  toFun e := ⟨(2 : K) • e.1, by
    have htwo : (2 : K) ≠ 0 := NeZero.ne (2 : K)
    change (2 : K)⁻¹ • (((2 : K) • e.1) * ((2 : K) • e.1)) = (2 : K) • e.1
    rw [smul_mul_assoc, mul_smul_comm, e.2, smul_smul, smul_smul]
    congr 1
    field_simp [htwo]⟩
  invFun z := ⟨(2 : K)⁻¹ • z.1, by
    change ((2 : K)⁻¹ • z.1) * ((2 : K)⁻¹ • z.1) = (2 : K)⁻¹ • z.1
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    calc ((2 : K)⁻¹ * (2 : K)⁻¹) • (z.1 * z.1)
        = (2 : K)⁻¹ • ((2 : K)⁻¹ • (z.1 * z.1)) := by rw [smul_smul]
      _ = (2 : K)⁻¹ • gonosomalOp (K := K) z.1 := rfl
      _ = (2 : K)⁻¹ • z.1 := by rw [z.2.eq]⟩
  left_inv e := by
    ext
    have htwo : (2 : K) ≠ 0 := NeZero.ne (2 : K)
    simp [smul_smul, inv_mul_cancel₀ htwo]
  right_inv z := by
    ext
    have htwo : (2 : K) ≠ 0 := NeZero.ne (2 : K)
    simp [smul_smul, mul_inv_cancel₀ htwo]

@[simp]
theorem idempotentsEquivFixedPoints_apply {K A : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (e : NonAssocAlgebra.idempotents A) :
    (idempotentsEquivFixedPoints (K := K) e : A) = (2 : K) • e.1 := rfl

@[simp]
theorem idempotentsEquivFixedPoints_symm_apply {K A : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (z : Function.fixedPoints (gonosomalOp (K := K) (A := A))) :
    ((idempotentsEquivFixedPoints (K := K)).symm z : A) = (2 : K)⁻¹ • z.1 := rfl

section Conjugacy

variable {K A₁ A₂ : Type*} [Field K] [NonUnitalNonAssocRing A₁] [Module K A₁]
  [NonUnitalNonAssocRing A₂] [Module K A₂]

/-- Any `K`-algebra isomorphism intertwines the associated gonosomal operators:
`φ (W₁ x) = W₂ (φ x)`. -/
@[simp]
theorem algEquiv_gonosomalOp (φ : A₁ ≃ₙₐ[K] A₂) (x : A₁) :
    φ (gonosomalOp (K := K) x) = gonosomalOp (K := K) (φ x) := by
  simp [gonosomalOp_def, map_smul, map_mul]

/-- Functional form `φ ∘ W₁ = W₂ ∘ φ` of gonosomal operator equivariance under an algebra
isomorphism. -/
theorem algEquiv_comp_gonosomalOp (φ : A₁ ≃ₙₐ[K] A₂) :
    (φ : A₁ → A₂) ∘ gonosomalOp (K := K) = gonosomalOp (K := K) ∘ (φ : A₁ → A₂) :=
  funext (algEquiv_gonosomalOp φ)

@[simp]
theorem algEquiv_iterate_gonosomalOp (φ : A₁ ≃ₙₐ[K] A₂) (t : ℕ) (x : A₁) :
    φ ((gonosomalOp (K := K))^[t] x) = (gonosomalOp (K := K))^[t] (φ x) :=
  Function.Semiconj.iterate_right (algEquiv_gonosomalOp φ) t x

variable (K A₁ A₂) in
/-- Two gonosomal operators `W₁ : A₁ → A₁` and `W₂ : A₂ → A₂` are *conjugate* if there exists a
`K`-algebra isomorphism `φ : A₁ ≃ₙₐ[K] A₂` satisfying `φ ∘ W₁ = W₂ ∘ φ`. -/
def AreConjugateOperators : Prop :=
  ∃ φ : A₁ ≃ₙₐ[K] A₂, (φ : A₁ → A₂) ∘ gonosomalOp (K := K) = gonosomalOp (K := K) ∘ (φ : A₁ → A₂)

theorem areConjugateOperators_def :
    AreConjugateOperators K A₁ A₂ =
      ∃ φ : A₁ ≃ₙₐ[K] A₂,
        (φ : A₁ → A₂) ∘ gonosomalOp (K := K) = gonosomalOp (K := K) ∘ (φ : A₁ → A₂) := rfl

/-- By `algEquiv_comp_gonosomalOp`, two gonosomal operators are conjugate iff their underlying
algebras are isomorphic. -/
theorem areConjugateOperators_iff_nonempty_algEquiv :
    AreConjugateOperators K A₁ A₂ ↔ Nonempty (A₁ ≃ₙₐ[K] A₂) :=
  ⟨fun ⟨φ, _⟩ ↦ ⟨φ⟩, fun ⟨φ⟩ ↦ ⟨φ, algEquiv_comp_gonosomalOp φ⟩⟩

/-- Bijection between the fixed-point sets of two gonosomal operators induced by a conjugating
algebra isomorphism `φ`. -/
def conjFixedPointsEquiv (φ : A₁ ≃ₙₐ[K] A₂) :
    Function.fixedPoints (gonosomalOp (K := K) (A := A₁)) ≃
      Function.fixedPoints (gonosomalOp (K := K) (A := A₂)) where
  toFun z := ⟨φ z.1, by
    change gonosomalOp (K := K) (φ z.1) = φ z.1
    rw [← algEquiv_gonosomalOp, z.2.eq]⟩
  invFun w := ⟨φ.symm w.1, by
    change gonosomalOp (K := K) (φ.symm w.1) = φ.symm w.1
    rw [← algEquiv_gonosomalOp, w.2.eq]⟩
  left_inv z := by ext; simp
  right_inv w := by ext; simp

@[simp]
theorem conjFixedPointsEquiv_apply (φ : A₁ ≃ₙₐ[K] A₂)
    (z : Function.fixedPoints (gonosomalOp (K := K) (A := A₁))) :
    (conjFixedPointsEquiv (K := K) φ z : A₂) = φ z.1 := rfl

end Conjugacy

/-! #### Coordinate representation of `gonosomalOp` and weight identity `ϖ(W(z)) = ϖ₁(z) ϖ₂(z)` -/

namespace GonosomalBasis

variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A] {n ν : ℕ} (B : GonosomalBasis K A n ν)

/-- Female coordinate formula `(W(z))_k = ∑ i, ∑ p, γ_{ipk} x_i y_p`. -/
theorem femaleCoord_gonosomalOp (z : A) (k : Fin n) :
    B.femaleCoord (gonosomalOp (K := K) z) k =
      ∑ i : Fin n, ∑ p : Fin ν,
        B.femaleConst i p k * (B.femaleCoord z i * B.maleCoord z p) := by
  have htwo : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [gonosomalOp_def, B.femaleCoord_smul, B.femaleCoord_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  field_simp [htwo]
  ring

/-- Male coordinate formula `(W(z))_r = ∑ i, ∑ p, γ̃_{ipr} x_i y_p`. -/
theorem maleCoord_gonosomalOp (z : A) (r : Fin ν) :
    B.maleCoord (gonosomalOp (K := K) z) r =
      ∑ i : Fin n, ∑ p : Fin ν,
        B.maleConst i p r * (B.femaleCoord z i * B.maleCoord z p) := by
  have htwo : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [gonosomalOp_def, B.maleCoord_smul, B.maleCoord_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  field_simp [htwo]
  ring

/-- Basis expansion of `W(z)` matching equation (4.2) of `arXiv:2304.01540v1`. -/
theorem gonosomalOp_eq_sum (z : A) :
    gonosomalOp (K := K) z =
      (∑ k : Fin n,
        (∑ i : Fin n, ∑ p : Fin ν, B.femaleConst i p k * (B.femaleCoord z i * B.maleCoord z p)) •
          B.female k) +
      (∑ r : Fin ν,
        (∑ i : Fin n, ∑ p : Fin ν, B.maleConst i p r * (B.femaleCoord z i * B.maleCoord z p)) •
          B.male r) := by
  simpa [B.femaleCoord_gonosomalOp, B.maleCoord_gonosomalOp] using
    B.eq_sum_female_add_sum_male (gonosomalOp (K := K) z)

/-- Canonical weight factorization `ϖ(W(z)) = ϖ₁(z) * ϖ₂(z) = (∑ i, x_i)(∑ p, y_p)`. -/
theorem weight_gonosomalOp (z : A) :
    B.weight (gonosomalOp (K := K) z) = B.femaleWeight z * B.maleWeight z := by
  have htwo : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [gonosomalOp_def, map_smul, B.weight_mul, smul_eq_mul]
  field_simp [htwo]
  ring

omit [IsScalarTower K A A] [SMulCommClass K A A] in
/-- Evaluated on `e_i + ẽ_p`, `W(e_i + ẽ_p) = e_i * ẽ_p`. -/
@[simp]
theorem gonosomalOp_female_add_male (i : Fin n) (p : Fin ν) :
    gonosomalOp (K := K) (B.female i + B.male p) = B.female i * B.male p := by
  have htwo : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  simp only [gonosomalOp_def, add_mul, mul_add, B.mul_female_female, B.mul_male_male, zero_add,
    add_zero, ← B.mul_female_male_comm i p, ← two_smul K, smul_smul, inv_mul_cancel₀ htwo, one_smul]

end GonosomalBasis

end AlgebraicOperator

/-! ### 2. Topological continuity and trajectory limit points over `ℝ` -/

section TopologicalDynamics

private lemma continuous_finset_sum_aux {X M ι : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- On any finite-dimensional real gonosomal algebra, `gonosomalOp` is continuous. -/
theorem GonosomalBasis.continuous_gonosomalOp {A : Type*}
    [NonUnitalNonAssocRing A] [Module ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul ℝ A] [T2Space A]
    {n ν : ℕ} (B : GonosomalBasis ℝ A n ν) :
    Continuous (gonosomalOp (K := ℝ) (A := A)) := by
  have : FiniteDimensional ℝ A := Module.Finite.of_basis B.basis
  have hfc : ∀ i : Fin n, Continuous (fun z : A ↦ B.femaleCoord z i) := fun i ↦ by
    let l : A →ₗ[ℝ] ℝ := (Finsupp.lapply (.inl i)).comp B.basis.repr.toLinearMap
    exact l.continuous_of_finiteDimensional
  have hmc : ∀ p : Fin ν, Continuous (fun z : A ↦ B.maleCoord z p) := fun p ↦ by
    let l : A →ₗ[ℝ] ℝ := (Finsupp.lapply (.inr p)).comp B.basis.repr.toLinearMap
    exact l.continuous_of_finiteDimensional
  have heq : (gonosomalOp (K := ℝ) : A → A) = fun z ↦
      (∑ k : Fin n,
        (∑ i : Fin n, ∑ p : Fin ν, B.femaleConst i p k * (B.femaleCoord z i * B.maleCoord z p)) •
          B.female k) +
      (∑ r : Fin ν,
        (∑ i : Fin n, ∑ p : Fin ν, B.maleConst i p r * (B.femaleCoord z i * B.maleCoord z p)) •
          B.male r) := funext B.gonosomalOp_eq_sum
  rw [heq]
  refine Continuous.add ?_ ?_
  · refine continuous_finset_sum_aux _ fun k _ ↦ Continuous.smul ?_ continuous_const
    exact continuous_finset_sum_aux _ fun i _ ↦ continuous_finset_sum_aux _ fun p _ ↦
      continuous_const.mul ((hfc i).mul (hmc p))
  · refine continuous_finset_sum_aux _ fun r _ ↦ Continuous.smul ?_ continuous_const
    exact continuous_finset_sum_aux _ fun i _ ↦ continuous_finset_sum_aux _ fun p _ ↦
      continuous_const.mul ((hfc i).mul (hmc p))

/-- Every limit point of a convergent trajectory `W^[t](z₀) → zLim` of a gonosomal `ℝ`-algebra is
a fixed point of `W`. -/
theorem IsGonosomalAlgebra.isFixedPt_of_tendsto_gonosomalOp {A : Type*}
    [NonUnitalNonAssocRing A] [Module ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul ℝ A] [T2Space A]
    {n ν : ℕ} (hA : IsGonosomalAlgebra ℝ A n ν) {z₀ zLim : A}
    (htend : Filter.Tendsto (fun t ↦ (gonosomalOp (K := ℝ))^[t] z₀) Filter.atTop (nhds zLim)) :
    Function.IsFixedPt (gonosomalOp (K := ℝ)) zLim := by
  obtain ⟨B⟩ := hA
  have h1 : Filter.Tendsto (fun t ↦ gonosomalOp (K := ℝ) ((gonosomalOp (K := ℝ))^[t] z₀))
      Filter.atTop (nhds (gonosomalOp (K := ℝ) zLim)) :=
    (B.continuous_gonosomalOp.tendsto zLim).comp htend
  have h2 : Filter.Tendsto (fun t ↦ (gonosomalOp (K := ℝ))^[t + 1] z₀)
      Filter.atTop (nhds zLim) := (Filter.tendsto_add_atTop_iff_nat 1).mpr htend
  simp only [Function.iterate_succ_apply'] at h2
  exact tendsto_nhds_unique h1 h2

/-- Set of trajectory limit points `{zLim | ∃ z₀, lim_{t → ∞} W^[t](z₀) = zLim}` of `gonosomalOp`
on `A`. -/
def limitPoints (A : Type*) [NonUnitalNonAssocRing A] [Module ℝ A] [TopologicalSpace A] : Set A :=
  {zLim | ∃ z₀ : A, Filter.Tendsto (fun t ↦ (gonosomalOp (K := ℝ))^[t] z₀) Filter.atTop (nhds zLim)}

@[simp]
theorem mem_limitPoints_iff {A : Type*} [NonUnitalNonAssocRing A] [Module ℝ A]
    [TopologicalSpace A] {zLim : A} :
    zLim ∈ limitPoints A ↔
      ∃ z₀ : A, Filter.Tendsto (fun t ↦ (gonosomalOp (K := ℝ))^[t] z₀) Filter.atTop (nhds zLim) :=
  Iff.rfl

/-- Bijection between the trajectory limit-point sets of two conjugate finite-dimensional real
gonosomal operators. -/
noncomputable def conjLimitPointsEquiv {A₁ A₂ : Type*}
    [NonUnitalNonAssocRing A₁] [Module ℝ A₁]
    [TopologicalSpace A₁] [IsTopologicalAddGroup A₁] [ContinuousSMul ℝ A₁] [T2Space A₁]
    [NonUnitalNonAssocRing A₂] [Module ℝ A₂]
    [TopologicalSpace A₂] [IsTopologicalAddGroup A₂] [ContinuousSMul ℝ A₂] [T2Space A₂]
    {n₁ ν₁ : ℕ}
    (hA₁ : IsGonosomalAlgebra ℝ A₁ n₁ ν₁) (φ : A₁ ≃ₙₐ[ℝ] A₂) :
    limitPoints A₁ ≃ limitPoints A₂ := by
  have : FiniteDimensional ℝ A₁ := let ⟨B₁⟩ := hA₁; Module.Finite.of_basis B₁.basis
  let e : A₁ ≃L[ℝ] A₂ := (nonUnitalAlgEquivToLinearEquiv φ).toContinuousLinearEquiv
  exact
  { toFun := fun z ↦ ⟨φ z.1, by
      obtain ⟨z₀, hz₀⟩ := z.2
      refine ⟨φ z₀, ?_⟩
      have h := (e.continuous.tendsto z.1).comp hz₀
      have heq : (e ∘ fun t ↦ (gonosomalOp (K := ℝ))^[t] z₀) =
          fun t ↦ (gonosomalOp (K := ℝ))^[t] (φ z₀) :=
        funext fun t ↦ by simp [e, algEquiv_iterate_gonosomalOp]
      rwa [heq] at h⟩
    invFun := fun w ↦ ⟨φ.symm w.1, by
      obtain ⟨w₀, hw₀⟩ := w.2
      refine ⟨φ.symm w₀, ?_⟩
      have h := (e.symm.continuous.tendsto w.1).comp hw₀
      have heq : (e.symm ∘ fun t ↦ (gonosomalOp (K := ℝ))^[t] w₀) =
          fun t ↦ (gonosomalOp (K := ℝ))^[t] (φ.symm w₀) :=
        funext fun t ↦ by simp [e, algEquiv_iterate_gonosomalOp]
      rwa [heq] at h⟩
    left_inv := fun z ↦ by ext; simp
    right_inv := fun w ↦ by ext; simp }

/-- If two real gonosomal operators on `A₁` and `A₂` are conjugate, both their fixed-point sets
and their trajectory limit-point sets stand in bijection. -/
theorem AreConjugateOperators.nonempty_fixedPoints_and_limitPoints_equiv {A₁ A₂ : Type*}
    [NonUnitalNonAssocRing A₁] [Module ℝ A₁]
    [TopologicalSpace A₁] [IsTopologicalAddGroup A₁] [ContinuousSMul ℝ A₁] [T2Space A₁]
    [NonUnitalNonAssocRing A₂] [Module ℝ A₂]
    [TopologicalSpace A₂] [IsTopologicalAddGroup A₂] [ContinuousSMul ℝ A₂] [T2Space A₂]
    {n₁ ν₁ : ℕ}
    (hA₁ : IsGonosomalAlgebra ℝ A₁ n₁ ν₁) (hconj : AreConjugateOperators ℝ A₁ A₂) :
    Nonempty (Function.fixedPoints (gonosomalOp (K := ℝ) (A := A₁)) ≃
        Function.fixedPoints (gonosomalOp (K := ℝ) (A := A₂))) ∧
      Nonempty (limitPoints A₁ ≃ limitPoints A₂) := by
  obtain ⟨φ, _⟩ := hconj
  exact ⟨⟨conjFixedPointsEquiv (K := ℝ) φ⟩, ⟨conjLimitPointsEquiv hA₁ φ⟩⟩

end TopologicalDynamics

/-! ### 3. Non-negative cone `ℝ₊^{n+ν}`, simplex `S^{n+ν-1}`, and stochastic gonosomal algebras -/

section RealStochastic

namespace GonosomalBasis

section ConeAndSimplex

variable {A : Type*} [NonUnitalNonAssocRing A] [Module ℝ A] {n ν : ℕ}
  (B : GonosomalBasis ℝ A n ν)

/-- The non-negative cone `ℝ₊^{n+ν}` of elements with non-negative coordinates in `B`. -/
def nonnegCone : Set A :=
  {z | (∀ i : Fin n, 0 ≤ B.femaleCoord z i) ∧ (∀ p : Fin ν, 0 ≤ B.maleCoord z p)}

/-- The `(n + ν - 1)`-dimensional probability simplex `S^{n+ν-1}` of `B`. -/
def simplex : Set A :=
  {z ∈ B.nonnegCone | B.weight z = 1}

/-- The coordinate `ℓ¹` norm `‖z‖₁ = ∑ i, |x_i| + ∑ p, |y_p|` induced by `B`. -/
noncomputable def l1Norm (z : A) : ℝ :=
  (∑ i : Fin n, |B.femaleCoord z i|) + (∑ p : Fin ν, |B.maleCoord z p|)

theorem l1Norm_def (z : A) :
    B.l1Norm z = (∑ i : Fin n, |B.femaleCoord z i|) + (∑ p : Fin ν, |B.maleCoord z p|) := rfl

@[simp]
theorem mem_nonnegCone_iff {z : A} :
    z ∈ B.nonnegCone ↔
      (∀ i : Fin n, 0 ≤ B.femaleCoord z i) ∧ (∀ p : Fin ν, 0 ≤ B.maleCoord z p) := Iff.rfl

@[simp]
theorem mem_simplex_iff {z : A} :
    z ∈ B.simplex ↔ z ∈ B.nonnegCone ∧ B.weight z = 1 := Iff.rfl

/-- Canonical equivalence identifying `B.simplex` with Mathlib's `Convexity.StdSimplex ℝ` on
`Fin n ⊕ Fin ν` via `B.basis.repr`. -/
noncomputable def simplexEquivStdSimplex :
    B.simplex ≃ Convexity.StdSimplex ℝ (Fin n ⊕ Fin ν) where
  toFun z :=
    { weights := B.basis.repr z.1
      nonneg := fun idx ↦ by
        cases idx with
        | inl i => exact z.2.1.1 i
        | inr p => exact z.2.1.2 p
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
        exact z.2.2 }
  invFun s :=
    ⟨B.basis.repr.symm s.weights, ⟨⟨fun i ↦ by simp [femaleCoord_def],
      fun p ↦ by simp [maleCoord_def]⟩, by
      simp [weight_apply, femaleCoord_def, maleCoord_def, ← Fintype.sum_sum_type]⟩⟩
  left_inv z := by ext; simp
  right_inv s := by ext idx; simp

/-- The zero element belongs to the non-negative cone `B.nonnegCone`. -/
theorem zero_mem_nonnegCone : (0 : A) ∈ B.nonnegCone := by simp

theorem smul_mem_nonnegCone {c : ℝ} (hc : 0 ≤ c) {z : A} (hz : z ∈ B.nonnegCone) :
    c • z ∈ B.nonnegCone :=
  ⟨fun i ↦ by rw [B.femaleCoord_smul]; exact mul_nonneg hc (hz.1 i),
    fun p ↦ by rw [B.maleCoord_smul]; exact mul_nonneg hc (hz.2 p)⟩

theorem femaleWeight_nonneg {z : A} (hz : z ∈ B.nonnegCone) : 0 ≤ B.femaleWeight z := by
  rw [femaleWeight_apply]
  exact Finset.sum_nonneg fun i _ ↦ hz.1 i

theorem maleWeight_nonneg {z : A} (hz : z ∈ B.nonnegCone) : 0 ≤ B.maleWeight z := by
  rw [maleWeight_apply]
  exact Finset.sum_nonneg fun p _ ↦ hz.2 p

theorem weight_nonneg {z : A} (hz : z ∈ B.nonnegCone) : 0 ≤ B.weight z := by
  rw [B.weight_eq_add]
  exact add_nonneg (B.femaleWeight_nonneg hz) (B.maleWeight_nonneg hz)

theorem l1Norm_nonneg (z : A) : 0 ≤ B.l1Norm z :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

@[simp]
theorem l1Norm_zero : B.l1Norm 0 = 0 := by simp [l1Norm]

theorem l1Norm_eq_zero_iff {z : A} : B.l1Norm z = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact B.l1Norm_zero⟩
  have h0 := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp h
  refine B.ext_coord (fun i ↦ ?_) (fun p ↦ ?_)
  · have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg (B.femaleCoord z j)).mp h0.1
      i (Finset.mem_univ i)
    simpa using abs_eq_zero.mp hi
  · have hp := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ abs_nonneg (B.maleCoord z q)).mp h0.2
      p (Finset.mem_univ p)
    simpa using abs_eq_zero.mp hp

theorem l1Norm_smul (c : ℝ) (z : A) : B.l1Norm (c • z) = |c| * B.l1Norm z := by
  simp only [l1Norm, B.femaleCoord_smul, B.maleCoord_smul, abs_mul, ← Finset.mul_sum, mul_add]

theorem l1Norm_triangle (x y : A) : B.l1Norm (x + y) ≤ B.l1Norm x + B.l1Norm y := by
  simp only [l1Norm, B.femaleCoord_add, B.maleCoord_add]
  have h1 : ∑ i : Fin n, |B.femaleCoord x i + B.femaleCoord y i| ≤
      (∑ i : Fin n, |B.femaleCoord x i|) + (∑ i : Fin n, |B.femaleCoord y i|) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ abs_add_le _ _
  have h2 : ∑ p : Fin ν, |B.maleCoord x p + B.maleCoord y p| ≤
      (∑ p : Fin ν, |B.maleCoord x p|) + (∑ p : Fin ν, |B.maleCoord y p|) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p _ ↦ abs_add_le _ _
  linarith

theorem abs_weight_le_l1Norm (z : A) : |B.weight z| ≤ B.l1Norm z := by
  rw [weight_apply, l1Norm]
  calc |(∑ i : Fin n, B.femaleCoord z i) + (∑ p : Fin ν, B.maleCoord z p)|
      ≤ |∑ i : Fin n, B.femaleCoord z i| + |∑ p : Fin ν, B.maleCoord z p| := abs_add_le _ _
    _ ≤ (∑ i : Fin n, |B.femaleCoord z i|) + (∑ p : Fin ν, |B.maleCoord z p|) :=
      add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)

theorem abs_weight_sub_le_l1Norm (x y : A) : |B.weight x - B.weight y| ≤ B.l1Norm (x - y) := by
  rw [← map_sub]
  exact B.abs_weight_le_l1Norm (x - y)

/-- On the non-negative cone `ℝ₊^{n+ν}`, the `ℓ¹` norm agrees with `ϖ(z)`. -/
theorem l1Norm_eq_weight_of_mem_nonnegCone {z : A} (hz : z ∈ B.nonnegCone) :
    B.l1Norm z = B.weight z := by
  simp only [l1Norm, weight_apply]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hz.1 i)
  · exact Finset.sum_congr rfl fun p _ ↦ abs_of_nonneg (hz.2 p)

/-- For `z ∈ ℝ₊^{n+ν}`, `ϖ(z) = 0` implies `z = 0`. -/
theorem eq_zero_of_mem_nonnegCone_of_weight_eq_zero {z : A} (hz : z ∈ B.nonnegCone)
    (hw : B.weight z = 0) : z = 0 := by
  rw [← B.l1Norm_eq_zero_iff, B.l1Norm_eq_weight_of_mem_nonnegCone hz, hw]

theorem weight_pos_iff_ne_zero_of_mem_nonnegCone {z : A} (hz : z ∈ B.nonnegCone) :
    0 < B.weight z ↔ z ≠ 0 := by
  refine ⟨fun h h0 ↦ by subst h0; simp at h, fun hne ↦ ?_⟩
  exact lt_of_le_of_ne (B.weight_nonneg hz) fun h ↦
    hne (B.eq_zero_of_mem_nonnegCone_of_weight_eq_zero hz h.symm)

/-- A real gonosomal basis `B` is *stochastic* if all female and male structure constants are
non-negative. -/
def IsStochastic : Prop :=
  (∀ (i : Fin n) (p : Fin ν) (k : Fin n), 0 ≤ B.femaleConst i p k) ∧
    (∀ (i : Fin n) (p : Fin ν) (r : Fin ν), 0 ≤ B.maleConst i p r)

theorem isStochastic_def :
    B.IsStochastic =
      ((∀ (i : Fin n) (p : Fin ν) (k : Fin n), 0 ≤ B.femaleConst i p k) ∧
        (∀ (i : Fin n) (p : Fin ν) (r : Fin ν), 0 ≤ B.maleConst i p r)) := rfl

end ConeAndSimplex

section ConeDynamics

variable {A : Type*} [NonUnitalNonAssocRing A] [Module ℝ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] {n ν : ℕ} (B : GonosomalBasis ℝ A n ν)

/-- Every nonzero fixed point `z* ∈ ℝ₊^{n+ν}` of `gonosomalOp` satisfies `4 ≤ ϖ(z*)`. -/
theorem four_le_weight_of_nonneg_isFixedPt {z : A} (hz : z ∈ B.nonnegCone) (hne : z ≠ 0)
    (hfix : Function.IsFixedPt (gonosomalOp (K := ℝ)) z) : 4 ≤ B.weight z := by
  have hw_pos : 0 < B.weight z := (B.weight_pos_iff_ne_zero_of_mem_nonnegCone hz).mpr hne
  have hprod : B.femaleWeight z * B.maleWeight z = B.weight z := by
    rw [← B.weight_gonosomalOp, hfix.eq]
  have hamgm : 4 * (B.femaleWeight z * B.maleWeight z) ≤ (B.weight z) ^ 2 := by
    rw [B.weight_eq_add]
    nlinarith [sq_nonneg (B.femaleWeight z - B.maleWeight z)]
  rw [hprod] at hamgm
  nlinarith

/-- Universal AM-GM inequality `4 ϖ(W(z)) ≤ ϖ(z)^2` on any real gonosomal basis. -/
theorem four_mul_weight_gonosomalOp_le_sq (z : A) :
    4 * B.weight (gonosomalOp (K := ℝ) z) ≤ (B.weight z) ^ 2 := by
  rw [B.weight_gonosomalOp, B.weight_eq_add]
  nlinarith [sq_nonneg (B.femaleWeight z - B.maleWeight z)]

/-- For every `z ∈ S^{n+ν-1}`, `ϖ(W(z)) ≤ 1/4`. -/
theorem weight_gonosomalOp_le_quarter_of_mem_simplex {z : A} (hz : z ∈ B.simplex) :
    B.weight (gonosomalOp (K := ℝ) z) ≤ 1 / 4 := by
  have h := B.four_mul_weight_gonosomalOp_le_sq z
  rw [hz.2] at h
  linarith

/-- `W(ℝ₊^{n+ν}) ⊆ ℝ₊^{n+ν}` holds if and only if all structure constants `γ_{ipk}` and `γ̃_{ipr}`
are non-negative. -/
theorem mapsTo_nonnegCone_gonosomalOp_iff :
    Set.MapsTo (gonosomalOp (K := ℝ)) B.nonnegCone B.nonnegCone ↔ B.IsStochastic := by
  refine ⟨fun hmap ↦ ⟨fun i p k ↦ ?_, fun i p r ↦ ?_⟩, fun hst z hz ↦ ⟨fun k ↦ ?_, fun r ↦ ?_⟩⟩
  · have hmem : B.female i + B.male p ∈ B.nonnegCone := by
      refine ⟨fun j ↦ ?_, fun q ↦ ?_⟩ <;> simp <;> split_ifs <;> norm_num
    have hw := hmap hmem
    rw [B.gonosomalOp_female_add_male] at hw
    exact hw.1 k
  · have hmem : B.female i + B.male p ∈ B.nonnegCone := by
      refine ⟨fun j ↦ ?_, fun q ↦ ?_⟩ <;> simp <;> split_ifs <;> norm_num
    have hw := hmap hmem
    rw [B.gonosomalOp_female_add_male] at hw
    exact hw.2 r
  · rw [B.femaleCoord_gonosomalOp]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun p _ ↦
      mul_nonneg (hst.1 i p k) (mul_nonneg (hz.1 i) (hz.2 p))
  · rw [B.maleCoord_gonosomalOp]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun p _ ↦
      mul_nonneg (hst.2 i p r) (mul_nonneg (hz.1 i) (hz.2 p))

end ConeDynamics

end GonosomalBasis

/-- A real `ℝ`-algebra `A` is a *gonosomal stochastic algebra of type `(n, ν)`* if it admits a
stochastic gonosomal basis of type `(n, ν)`. -/
def IsGonosomalStochasticAlgebra (A : Type*) [NonUnitalNonAssocRing A] [Module ℝ A]
    (n ν : ℕ) : Prop :=
  ∃ B : GonosomalBasis ℝ A n ν, B.IsStochastic

theorem isGonosomalStochasticAlgebra_def (A : Type*) [NonUnitalNonAssocRing A] [Module ℝ A]
    (n ν : ℕ) :
    IsGonosomalStochasticAlgebra A n ν = ∃ B : GonosomalBasis ℝ A n ν, B.IsStochastic := rfl

theorem IsGonosomalStochasticAlgebra.toIsGonosomalAlgebra {A : Type*} [NonUnitalNonAssocRing A]
    [Module ℝ A] {n ν : ℕ} (h : IsGonosomalStochasticAlgebra A n ν) :
    IsGonosomalAlgebra ℝ A n ν :=
  let ⟨B, _⟩ := h
  ⟨B⟩

end RealStochastic

end Papers.arxiv_2304_01540

end
