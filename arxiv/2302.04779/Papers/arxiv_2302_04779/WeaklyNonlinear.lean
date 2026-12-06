module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorin G. Gal, Constantin P. Niculescu,
   "Quantitative estimates of convergence in nonlinear operator extensions of Korovkin's
   theorems", arXiv:2302.04779 (v1), https://arxiv.org/abs/2302.04779, DOI:
   https://doi.org/10.1007/s40574-023-00397-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BanachLattice.SublinearOperator
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Subadditive
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.UnitInterval

import Mathlib.Data.Finsupp.Basic

/-!
# Weakly Nonlinear Operators, Comonotonic Additivity, and Krein's Lemma

This module formalizes the foundational theory of weakly nonlinear operators, strong
translatability, comonotonic additivity, continuous sublinear operator norms and Lipschitz bounds,
and the Krein–Abramovich–Aliprantis automatic Lipschitz continuity lemma from Sections 1 and 2 of
Sorin G. Gal and Constantin P. Niculescu, *Quantitative estimates of convergence in nonlinear
operator extensions of Korovkin's theorems* (`arXiv:2302.04779v1`). All results use standard Lean
axioms only and reuse the canonical Banach-lattice and sublinear-operator predicates from
`PaperLib.Analysis.Normed.BanachLattice.SublinearOperator` and
`PaperLib.Analysis.SublinearOperator.Basic`.

## Main declarations

- **Translatability, unitality, and weak nonlinearity (Section 1)**:
  - `Papers.arxiv_2302_04779.IsTranslatable`,
    `Papers.arxiv_2302_04779.IsStronglyTranslatable`,
    `Papers.arxiv_2302_04779.IsUnital`, `Papers.arxiv_2302_04779.IsWeaklyNonlinear`:
    operator predicates `(TR)`, `(TR*)`, unitality $T(1) = 1$, and weak nonlinearity `(SL) + (TR)`.
  - `Papers.arxiv_2302_04779.isSublinearOperator_iff_isSublinearMap`: equivalence between
    `BanachLattice.IsSublinearOperator` and `Subadditive.IsSublinearMap`.
  - `Papers.arxiv_2302_04779.isTranslatable_iff_of_isUnital`,
    `Papers.arxiv_2302_04779.isStronglyTranslatable_iff_isTranslatable`,
    `Papers.arxiv_2302_04779.IsWeaklyNonlinear.isStronglyTranslatable`,
    `Papers.arxiv_2302_04779.IsWeaklyNonlinear.map_add_smul_one_real`,
    `Papers.arxiv_2302_04779.IsWeaklyNonlinear.map_smul_one_real`: equivalence of `(TR)` and
    `(TR*)` on real vector spaces and signed-constant homogeneity $T(\alpha \cdot 1) = \alpha T(1)$.
  - Cone, composition, linear, and vector-lattice supremum closure (`id`, `zero`, `add`, `smul`,
    `smul_of_nonneg`, `of_linearMap`, `comp`, `sup`).
- **Comonotonicity and comonotonic additivity `(CA)` (Section 1)**:
  - `Papers.arxiv_2302_04779.AreComonotone`,
    `Papers.arxiv_2302_04779.IsComonotonicAdditive`: comonotonicity and comonotonic additivity on
    an abstract real-valued function space `E` over `X` (`[FunLike E X ℝ]`) as well as
    `(X → ℝ) → F` via `BanachLattice.IsComonotoneAdditive`, plus derivation of `(TR*)` and weak
    nonlinearity.
  - `Papers.arxiv_2302_04779.endpointMaxFunctional` (`_def`, `_apply`),
    `Papers.arxiv_2302_04779.isComonotonicAdditive_endpointMaxFunctional`,
    `Papers.arxiv_2302_04779.isWeaklyNonlinear_endpointMaxFunctional`,
    `Papers.arxiv_2302_04779.monotone_endpointMaxFunctional`,
    `Papers.arxiv_2302_04779.isUnital_endpointMaxFunctional`, and
    `Papers.arxiv_2302_04779.exists_endpointMaxFunctional_add_ne`: concrete genuinely nonlinear
    comonotonically additive witness on $C([0, 1], \mathbb{R})$.
- **Positivity, sublinear operator norm, and Krein's lemma (Section 2)**:
  - `Papers.arxiv_2302_04779.IsWeaklyNonlinear.neg_apply_neg_le`,
    `Papers.arxiv_2302_04779.IsWeaklyNonlinear.apply_nonneg`,
    `Papers.arxiv_2302_04779.IsWeaklyNonlinear.apply_nonpos`,
    `Papers.arxiv_2302_04779.linearMap_monotone_iff_apply_nonneg`: order consequences and
    Eq. (2.1).
  - `Papers.arxiv_2302_04779.sublinear_opNorm_eq_sInf_pos_bound`,
    `Papers.arxiv_2302_04779.sublinear_opNorm_eq_sSup_closedBall`,
    `Papers.arxiv_2302_04779.sublinear_opNorm_eq_sSup_unitBall`,
    `Papers.arxiv_2302_04779.sublinear_sInf_pos_bound_eq_sSup_unitBall`,
    `Papers.arxiv_2302_04779.sublinear_norm_sub_le_two_mul_opNorm`,
    `Papers.arxiv_2302_04779.sublinear_lipschitzWith_two_mul_opNorm`,
    `Papers.arxiv_2302_04779.exists_discontinuous_sublinearMap`: infimum–supremum norm
    characterization, $2\|T\|$-Lipschitz continuity of continuous sublinear operators, and
    existence of a discontinuous sublinear map.
  - `Papers.arxiv_2302_04779.krein_abs_sub_le`, `Papers.arxiv_2302_04779.krein_norm_sub_le`,
    `Papers.arxiv_2302_04779.krein_lipschitzWith`,
    `Papers.arxiv_2302_04779.krein_opNorm_le_of_lipschitz`,
    `Papers.arxiv_2302_04779.krein_continuous`, their `C(K, ℝ)` specializations, and
    `Papers.arxiv_2302_04779.IsWeaklyNonlinear.abs_apply_sub_smul_apply_one_le`: Lemma 1 and
    optimality of the Lipschitz constant `Subadditive.opNorm T`.

## Source correspondence

Sorin G. Gal and Constantin P. Niculescu, *Quantitative estimates of convergence in nonlinear
operator extensions of Korovkin's theorems* (`arXiv:2302.04779v1`):
- Section 1, `(SL)`, `(TR)`, unitality, `(TR*)` (lines 89–118): `IsTranslatable`,
  `IsWeaklyNonlinear`, `IsUnital`, `IsStronglyTranslatable`, and closure properties in
  `Papers.arxiv_2302_04779`.
- Section 1, `(CA)` (lines 119–130): `AreComonotone`, `IsComonotonicAdditive`,
  `IsComonotonicAdditive.isStronglyTranslatable`, `IsComonotonicAdditive.isWeaklyNonlinear`,
  `isStronglyTranslatable_of_isComonotoneAdditive`, `isWeaklyNonlinear_of_isComonotoneAdditive`,
  and the nonlinear witness `endpointMaxFunctional` (`isComonotonicAdditive_endpointMaxFunctional`,
  `isWeaklyNonlinear_endpointMaxFunctional`, `monotone_endpointMaxFunctional`,
  `isUnital_endpointMaxFunctional`, `exists_endpointMaxFunctional_add_ne`).
- Section 2, Eq. (2.1) (lines 232–245): `IsWeaklyNonlinear.neg_apply_neg_le`,
  `IsWeaklyNonlinear.apply_nonneg`, `IsWeaklyNonlinear.apply_nonpos`,
  `linearMap_monotone_iff_apply_nonneg`.
- Section 2, sublinear operator norm and $2\|T\|$-Lipschitz bound (lines 247–263):
  `sublinear_opNorm_eq_sInf_pos_bound`, `sublinear_opNorm_eq_sSup_closedBall`,
  `sublinear_opNorm_eq_sSup_unitBall`, `sublinear_sInf_pos_bound_eq_sSup_unitBall`,
  `sublinear_norm_sub_le_two_mul_opNorm`, `sublinear_lipschitzWith_two_mul_opNorm`,
  `exists_discontinuous_sublinearMap`.
- Section 2, Lemma 1 (lines 267–281): `krein_abs_sub_le`,
  `krein_norm_sub_le`, `krein_lipschitzWith`, `krein_opNorm_le_of_lipschitz`,
  `krein_continuous`, `krein_abs_sub_le_continuousMap`, `krein_norm_sub_le_continuousMap`,
  `krein_lipschitzWith_continuousMap`, `krein_continuous_continuousMap`,
  `IsWeaklyNonlinear.abs_apply_sub_smul_apply_one_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_04779

namespace Subadditive

/-- Positive homogeneity predicate: $T(c \cdot x) = c \cdot T(x)$ for all $c \ge 0$ and $x$. -/
@[expose] def IsPosHomogeneousMap {E F : Type*} [SMul ℝ E] [SMul ℝ F] (T : E → F) : Prop :=
  ∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ x : E, T (c • x) = c • T x

/-- Sublinearity predicate: subadditive and positively homogeneous. -/
@[expose] def IsSublinearMap {E F : Type*} [Add E] [SMul ℝ E] [Add F] [Preorder F] [SMul ℝ F]
    (T : E → F) : Prop :=
  Subadditive T ∧ IsPosHomogeneousMap T

/-- Operator norm of a sublinear operator, delegating to `BanachLattice.sublinearOpNorm`. -/
noncomputable abbrev opNorm {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (T : E → F) : ℝ :=
  BanachLattice.sublinearOpNorm T

/-- Subadditivity projection for `Subadditive.IsSublinearMap`. -/
theorem IsSublinearMap.subadditive {E F : Type*} [Add E] [SMul ℝ E] [Add F] [Preorder F]
    [SMul ℝ F] {T : E → F} (hT : IsSublinearMap T) : Subadditive T :=
  hT.1

/-- Positive-homogeneity projection for `Subadditive.IsSublinearMap`. -/
theorem IsSublinearMap.isPosHomogeneousMap {E F : Type*} [Add E] [SMul ℝ E] [Add F] [Preorder F]
    [SMul ℝ F] {T : E → F} (hT : IsSublinearMap T) : IsPosHomogeneousMap T :=
  hT.2

/-- Every positively homogeneous map sends `0` to `0`. -/
theorem IsPosHomogeneousMap.map_zero {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] {T : E → F} (hT : IsPosHomogeneousMap T) : T 0 = 0 := by
  have h := hT (le_refl (0 : ℝ)) (0 : E)
  simpa using h

/-- Every sublinear map sends `0` to `0`. -/
theorem IsSublinearMap.map_zero {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Preorder F] [Module ℝ F] {T : E → F} (hT : IsSublinearMap T) : T 0 = 0 :=
  hT.2.map_zero

/-- Positive homogeneity projection applied directly to a sublinear map. -/
theorem IsSublinearMap.map_smul_of_nonneg {E F : Type*} [Add E] [SMul ℝ E] [Add F] [Preorder F]
    [SMul ℝ F] {T : E → F} (hT : IsSublinearMap T) {c : ℝ} (hc : 0 ≤ c) (x : E) :
    T (c • x) = c • T x :=
  hT.2 hc x

/-- The identity map is sublinear. -/
theorem IsSublinearMap.id {E : Type*} [Add E] [Preorder E] [SMul ℝ E] :
    IsSublinearMap (fun x : E ↦ x) :=
  ⟨fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl⟩

/-- Composition of a monotone sublinear map with a sublinear map is sublinear. -/
theorem IsSublinearMap.comp_of_monotone {E F G : Type*} [Add E] [SMul ℝ E] [Add F] [Preorder F]
    [SMul ℝ F] [Add G] [Preorder G] [SMul ℝ G] {S : F → G} {T : E → F}
    (hS : IsSublinearMap S) (hSm : Monotone S) (hT : IsSublinearMap T) :
    IsSublinearMap (S ∘ T) :=
  ⟨fun x y ↦ (hSm (hT.1 x y)).trans (hS.1 (T x) (T y)),
    fun c hc x ↦ by simp only [Function.comp_apply, hT.2 hc x, hS.2 hc (T x)]⟩

/-- Nonnegativity of `Subadditive.opNorm`. -/
theorem opNorm_nonneg {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (T : E → F) : 0 ≤ opNorm T :=
  BanachLattice.sublinearOpNorm_nonneg T

end Subadditive

namespace Finsupp

private noncomputable def withLpTopToBounded (f : WithLp ⊤ (ℕ →₀ ℝ)) :
    BoundedContinuousFunction ℕ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun n ↦ (WithLp.ofLp f) n, continuous_of_discreteTopology⟩
    (2 * (((WithLp.ofLp f).support.sup fun n ↦ ‖(WithLp.ofLp f) n‖₊ : NNReal) : ℝ))
    (fun x y ↦ by
      have hle (k : ℕ) : ‖(WithLp.ofLp f) k‖ ≤
          (((WithLp.ofLp f).support.sup fun n ↦ ‖(WithLp.ofLp f) n‖₊ : NNReal) : ℝ) := by
        by_cases hk : k ∈ (WithLp.ofLp f).support
        · exact_mod_cast Finset.le_sup (f := fun n ↦ ‖(WithLp.ofLp f) n‖₊) hk
        · simp [Finsupp.notMem_support_iff.mp hk]
      calc dist ((WithLp.ofLp f) x) ((WithLp.ofLp f) y)
          ≤ ‖(WithLp.ofLp f) x‖ + ‖(WithLp.ofLp f) y‖ := dist_le_norm_add_norm _ _
        _ ≤ _ + _ := add_le_add (hle x) (hle y)
        _ = 2 * _ := by ring)

private noncomputable def withLpTopToBoundedLin :
    WithLp ⊤ (ℕ →₀ ℝ) →ₗ[ℝ] BoundedContinuousFunction ℕ ℝ where
  toFun := withLpTopToBounded
  map_add' _ _ := by ext n; rfl
  map_smul' _ _ := by ext n; rfl

private lemma withLpTopToBoundedLin_injective :
    Function.Injective withLpTopToBoundedLin := by
  intro f g h
  exact (WithLp.ofLp_injective ⊤) (Finsupp.ext fun n ↦
    congr_fun (congr_arg DFunLike.coe h) n)

/-- Sup-normed additive group structure on `WithLp ⊤ (ℕ →₀ ℝ)`. -/
@[instance_reducible]
noncomputable def instWithLpTopNormedAddCommGroup :
    NormedAddCommGroup (WithLp ⊤ (ℕ →₀ ℝ)) :=
  NormedAddCommGroup.induced (WithLp ⊤ (ℕ →₀ ℝ)) (BoundedContinuousFunction ℕ ℝ)
    withLpTopToBoundedLin.toAddMonoidHom withLpTopToBoundedLin_injective

section
attribute [local instance] instWithLpTopNormedAddCommGroup

/-- Real normed space structure on `WithLp ⊤ (ℕ →₀ ℝ)`. -/
@[instance_reducible]
noncomputable def instWithLpTopNormedSpace :
    @NormedSpace ℝ (WithLp ⊤ (ℕ →₀ ℝ)) _
      instWithLpTopNormedAddCommGroup.toSeminormedAddCommGroup :=
  NormedSpace.induced ℝ (WithLp ⊤ (ℕ →₀ ℝ)) (BoundedContinuousFunction ℕ ℝ) withLpTopToBoundedLin

end

end Finsupp

open scoped NNReal

/-! ### 1. Translatability, strong translatability, unitality, and weak nonlinearity -/

section Defs

/-- Equivalence between `BanachLattice.IsSublinearOperator` and `Subadditive.IsSublinearMap`. -/
theorem isSublinearOperator_iff_isSublinearMap {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] [Preorder F] {T : E → F} :
    BanachLattice.IsSublinearOperator T ↔ Subadditive.IsSublinearMap T :=
  ⟨fun h ↦ ⟨h.1, fun _ hα x ↦ h.2 _ hα x⟩, fun h ↦ ⟨h.1, fun _ hα x ↦ h.2 hα x⟩⟩

/-- Condition `(TR)` (*translatability*): $T(f + \alpha \cdot 1) = T(f) + \alpha T(1)$ for all
$f \in E$ and all $\alpha \ge 0$. -/
abbrev IsTranslatable {E F : Type*} [Add E] [One E] [SMul ℝ E] [Add F] [SMul ℝ F]
    (T : E → F) : Prop :=
  BanachLattice.IsTranslatable (1 : E) T

/-- Definitional equality expanding `Papers.arxiv_2302_04779.IsTranslatable`. -/
theorem isTranslatable_def {E F : Type*} [Add E] [One E] [SMul ℝ E] [Add F] [SMul ℝ F]
    (T : E → F) :
    IsTranslatable T = (∀ (f : E) (α : ℝ), 0 ≤ α → T (f + α • (1 : E)) = T f + α • T 1) := rfl

/-- Unfolding equivalence for `Papers.arxiv_2302_04779.IsTranslatable`. -/
theorem isTranslatable_iff {E F : Type*} [Add E] [One E] [SMul ℝ E] [Add F] [SMul ℝ F]
    {T : E → F} :
    IsTranslatable T ↔ ∀ (f : E) (α : ℝ), 0 ≤ α → T (f + α • (1 : E)) = T f + α • T 1 :=
  BanachLattice.isTranslatable_iff

/-- Nonnegative-constant translation identity $T(f + \alpha \cdot 1) = T(f) + \alpha T(1)$ for a
translatable operator `T`. -/
theorem IsTranslatable.map_add_smul_one {E F : Type*} [Add E] [One E] [SMul ℝ E] [Add F]
    [SMul ℝ F] {T : E → F} (hT : IsTranslatable T) (f : E) {α : ℝ} (hα : 0 ≤ α) :
    T (f + α • (1 : E)) = T f + α • T 1 :=
  hT f α hα

/-- An operator $T : E \to F$ is *weakly nonlinear* if it is sublinear (`(SL)`: subadditive and
positively homogeneous) and translatable (`(TR)`). -/
abbrev IsWeaklyNonlinear {E F : Type*} [AddCommMonoid E] [One E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] [Preorder F] (T : E → F) : Prop :=
  BanachLattice.IsWeaklyNonlinear (1 : E) T

/-- Definitional equality expanding `Papers.arxiv_2302_04779.IsWeaklyNonlinear`. -/
theorem isWeaklyNonlinear_def {E F : Type*} [AddCommMonoid E] [One E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] [Preorder F] (T : E → F) :
    IsWeaklyNonlinear T = (BanachLattice.IsSublinearOperator T ∧ IsTranslatable T) := rfl

/-- Unfolding equivalence for `Papers.arxiv_2302_04779.IsWeaklyNonlinear`. -/
theorem isWeaklyNonlinear_iff {E F : Type*} [AddCommMonoid E] [One E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] [Preorder F] {T : E → F} :
    IsWeaklyNonlinear T ↔ Subadditive.IsSublinearMap T ∧ IsTranslatable T :=
  and_congr_left' isSublinearOperator_iff_isSublinearMap

/-- Sublinearity projection `(SL)` for `Papers.arxiv_2302_04779.IsWeaklyNonlinear`. -/
theorem IsWeaklyNonlinear.isSublinearMap {E F : Type*} [AddCommMonoid E] [One E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] [Preorder F] {T : E → F} (hT : IsWeaklyNonlinear T) :
    Subadditive.IsSublinearMap T :=
  isSublinearOperator_iff_isSublinearMap.mp hT.1

/-- Subadditivity projection for `Papers.arxiv_2302_04779.IsWeaklyNonlinear`. -/
theorem IsWeaklyNonlinear.subadditive {E F : Type*} [AddCommMonoid E] [One E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] [Preorder F] {T : E → F} (hT : IsWeaklyNonlinear T) :
    Subadditive T :=
  hT.isSublinearMap.subadditive

/-- Positive-homogeneity projection for `Papers.arxiv_2302_04779.IsWeaklyNonlinear`. -/
theorem IsWeaklyNonlinear.isPosHomogeneousMap {E F : Type*} [AddCommMonoid E] [One E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] [Preorder F] {T : E → F} (hT : IsWeaklyNonlinear T) :
    Subadditive.IsPosHomogeneousMap T :=
  hT.isSublinearMap.isPosHomogeneousMap

/-- Translatability projection `(TR)` for `Papers.arxiv_2302_04779.IsWeaklyNonlinear`. -/
theorem IsWeaklyNonlinear.isTranslatable {E F : Type*} [AddCommMonoid E] [One E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] [Preorder F] {T : E → F} (hT : IsWeaklyNonlinear T) :
    IsTranslatable T :=
  hT.2

/-- Every weakly nonlinear operator vanishes at the origin: $T(0) = 0$. -/
theorem IsWeaklyNonlinear.map_zero {E F : Type*} [AddCommMonoid E] [One E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] [Preorder F] {T : E → F} (hT : IsWeaklyNonlinear T) :
    T 0 = 0 :=
  hT.1.map_zero

/-- Nonnegative scalar homogeneity $T(c f) = c T(f)$ ($c \ge 0$) for a weakly nonlinear operator. -/
theorem IsWeaklyNonlinear.map_smul_of_nonneg {E F : Type*} [AddCommMonoid E] [One E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] [Preorder F] {T : E → F} (hT : IsWeaklyNonlinear T) {c : ℝ}
    (hc : 0 ≤ c) (f : E) : T (c • f) = c • T f :=
  hT.1.map_smul_of_nonneg hc f

/-- Nonnegative-constant translation identity $T(f + \alpha \cdot 1) = T(f) + \alpha T(1)$
($\alpha \ge 0$) for a weakly nonlinear operator. -/
theorem IsWeaklyNonlinear.map_add_smul_one {E F : Type*} [AddCommMonoid E] [One E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] [Preorder F] {T : E → F} (hT : IsWeaklyNonlinear T) (f : E)
    {α : ℝ} (hα : 0 ≤ α) : T (f + α • (1 : E)) = T f + α • T 1 :=
  hT.isTranslatable.map_add_smul_one f hα

/-- An operator $T : E \to F$ is *unital* if $T(1) = 1$. -/
abbrev IsUnital {E F : Type*} [One E] [One F] (T : E → F) : Prop :=
  BanachLattice.IsUnitalOperator (1 : E) (1 : F) T

/-- Definitional equality expanding `Papers.arxiv_2302_04779.IsUnital`. -/
theorem isUnital_def {E F : Type*} [One E] [One F] (T : E → F) : IsUnital T = (T 1 = 1) := rfl

/-- Unfolding equivalence for `Papers.arxiv_2302_04779.IsUnital`. -/
theorem isUnital_iff {E F : Type*} [One E] [One F] {T : E → F} : IsUnital T ↔ T 1 = 1 :=
  BanachLattice.isUnitalOperator_iff

/-- Unit-preservation identity $T(1) = 1$ for a unital operator. -/
theorem IsUnital.map_one {E F : Type*} [One E] [One F] {T : E → F} (hu : IsUnital T) :
    T 1 = 1 :=
  hu

/-- When $T$ is unital ($T(1) = 1$), translatability `(TR)` takes the form
$T(f + \alpha \cdot 1) = T(f) + \alpha \cdot 1$ for all $f \in E$ and $\alpha \ge 0$. -/
theorem isTranslatable_iff_of_isUnital {E F : Type*} [Add E] [One E] [SMul ℝ E] [Add F] [One F]
    [SMul ℝ F] {T : E → F} (hu : IsUnital T) :
    IsTranslatable T ↔ ∀ (f : E) ⦃α : ℝ⦄, 0 ≤ α → T (f + α • (1 : E)) = T f + α • (1 : F) := by
  refine ⟨fun hT f _ hα ↦ ?_, fun hT f _ hα ↦ ?_⟩
  · rw [hT f _ hα, hu.map_one]
  · rw [hT f hα, hu.map_one]

/-- Condition `(TR*)` (*strong translatability*): $T(f + \alpha \cdot 1) = T(f) + \alpha T(1)$ for
all $f \in E$ and all $\alpha \in \mathbb{R}$. -/
@[expose] def IsStronglyTranslatable {E F : Type*} [Add E] [One E] [SMul ℝ E] [Add F] [SMul ℝ F]
    (T : E → F) : Prop :=
  ∀ (f : E) (α : ℝ), T (f + α • (1 : E)) = T f + α • T 1

/-- Definitional equality expanding `Papers.arxiv_2302_04779.IsStronglyTranslatable`. -/
theorem isStronglyTranslatable_def {E F : Type*} [Add E] [One E] [SMul ℝ E] [Add F] [SMul ℝ F]
    (T : E → F) :
    IsStronglyTranslatable T = (∀ (f : E) (α : ℝ), T (f + α • (1 : E)) = T f + α • T 1) := rfl

/-- Unfolding equivalence for `Papers.arxiv_2302_04779.IsStronglyTranslatable`. -/
@[simp, grind =]
theorem isStronglyTranslatable_iff {E F : Type*} [Add E] [One E] [SMul ℝ E] [Add F] [SMul ℝ F]
    {T : E → F} :
    IsStronglyTranslatable T ↔ ∀ (f : E) (α : ℝ), T (f + α • (1 : E)) = T f + α • T 1 := Iff.rfl

/-- Real-constant translation identity $T(f + \alpha \cdot 1) = T(f) + \alpha T(1)$ for a strongly
translatable operator. -/
theorem IsStronglyTranslatable.map_add_smul_one {E F : Type*} [Add E] [One E] [SMul ℝ E] [Add F]
    [SMul ℝ F] {T : E → F} (hT : IsStronglyTranslatable T) (f : E) (α : ℝ) :
    T (f + α • (1 : E)) = T f + α • T 1 :=
  hT f α

/-- Strong translatability `(TR*)` implies translatability `(TR)`. -/
theorem IsStronglyTranslatable.isTranslatable {E F : Type*} [Add E] [One E] [SMul ℝ E] [Add F]
    [SMul ℝ F] {T : E → F} (hT : IsStronglyTranslatable T) : IsTranslatable T :=
  fun f α _ ↦ hT f α

/-- On full real vector spaces $E$ and $F$ (where additive inverses exist), strong translatability
`(TR*)` is equivalent to nonnegative translatability `(TR)`. -/
theorem isStronglyTranslatable_iff_isTranslatable {E F : Type*} [AddCommGroup E] [One E]
    [Module ℝ E] [AddCommGroup F] [Module ℝ F] {T : E → F} :
    IsStronglyTranslatable T ↔ IsTranslatable T := by
  refine ⟨IsStronglyTranslatable.isTranslatable, fun hT f α ↦ ?_⟩
  rcases le_or_gt 0 α with hα | hα
  · exact hT f α hα
  · have hneg : 0 ≤ -α := neg_nonneg.mpr hα.le
    have hshift := hT (f + α • (1 : E)) (-α) hneg
    have hcancel : f + α • (1 : E) + (-α) • (1 : E) = f := by
      rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    rw [hcancel, neg_smul, ← sub_eq_add_neg] at hshift
    exact eq_add_of_sub_eq hshift.symm

/-- Every weakly nonlinear operator between real vector spaces is automatically strongly
translatable. -/
theorem IsWeaklyNonlinear.isStronglyTranslatable {E F : Type*} [AddCommGroup E] [One E]
    [Module ℝ E] [AddCommGroup F] [Preorder F] [Module ℝ F] {T : E → F}
    (hT : IsWeaklyNonlinear T) : IsStronglyTranslatable T :=
  isStronglyTranslatable_iff_isTranslatable.mpr hT.isTranslatable

/-- For a weakly nonlinear operator between real vector spaces, $T(f + \alpha \cdot 1) =
T(f) + \alpha T(1)$ holds for all $\alpha \in \mathbb{R}$. -/
theorem IsWeaklyNonlinear.map_add_smul_one_real {E F : Type*} [AddCommGroup E] [One E]
    [Module ℝ E] [AddCommGroup F] [Preorder F] [Module ℝ F] {T : E → F}
    (hT : IsWeaklyNonlinear T) (f : E) (α : ℝ) : T (f + α • (1 : E)) = T f + α • T 1 :=
  hT.isStronglyTranslatable f α

/-- For a weakly nonlinear operator between real vector spaces, $T(f - \alpha \cdot 1) =
T(f) - \alpha T(1)$ holds for all $\alpha \in \mathbb{R}$. -/
theorem IsWeaklyNonlinear.map_sub_smul_one {E F : Type*} [AddCommGroup E] [One E] [Module ℝ E]
    [AddCommGroup F] [Preorder F] [Module ℝ F] {T : E → F} (hT : IsWeaklyNonlinear T) (f : E)
    (α : ℝ) : T (f - α • (1 : E)) = T f - α • T 1 := by
  simpa only [sub_eq_add_neg, neg_smul] using hT.map_add_smul_one_real f (-α)

/-- For a weakly nonlinear operator between real vector spaces, $T(\alpha \cdot 1) = \alpha T(1)$
holds for all $\alpha \in \mathbb{R}$ (including negative $\alpha$). -/
theorem IsWeaklyNonlinear.map_smul_one_real {E F : Type*} [AddCommGroup E] [One E] [Module ℝ E]
    [AddCommGroup F] [Preorder F] [Module ℝ F] {T : E → F} (hT : IsWeaklyNonlinear T) (α : ℝ) :
    T (α • (1 : E)) = α • T 1 := by
  simpa only [zero_add, hT.map_zero] using hT.map_add_smul_one_real 0 α

end Defs

section Closure

private lemma add_sup_add_right {F : Type*} [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
    (a b c : F) : (a + c) ⊔ (b + c) = (a ⊔ b) + c := by
  have hle : ∀ x y z : F, (x + z) ⊔ (y + z) ≤ (x ⊔ y) + z :=
    fun x y z ↦ sup_le (add_le_add_left le_sup_left z) (add_le_add_left le_sup_right z)
  refine le_antisymm (hle a b c) ?_
  have hinv := hle (a + c) (b + c) (-c)
  simp only [← sub_eq_add_neg, add_sub_cancel_right] at hinv
  exact le_sub_iff_add_le.mp hinv

/-- The identity map is translatable. -/
theorem IsTranslatable.id {E : Type*} [Add E] [One E] [SMul ℝ E] :
    IsTranslatable (id : E → E) :=
  fun _ _ _ ↦ rfl

/-- The identity map is strongly translatable. -/
theorem IsStronglyTranslatable.id {E : Type*} [Add E] [One E] [SMul ℝ E] :
    IsStronglyTranslatable (id : E → E) :=
  fun _ _ ↦ rfl

/-- The identity map is unital. -/
theorem IsUnital.id {E : Type*} [One E] : IsUnital (id : E → E) := rfl

/-- The identity map on a preordered real module with `1` is weakly nonlinear. -/
theorem IsWeaklyNonlinear.id {E : Type*} [AddCommMonoid E] [One E] [Preorder E] [Module ℝ E] :
    IsWeaklyNonlinear (id : E → E) :=
  isWeaklyNonlinear_iff.mpr ⟨⟨fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl⟩, IsTranslatable.id⟩

/-- The identically zero map is translatable. -/
theorem IsTranslatable.zero {E F : Type*} [Add E] [One E] [SMul ℝ E] [AddZeroClass F]
    [SMulZeroClass ℝ F] : IsTranslatable (0 : E → F) :=
  fun _ _ _ ↦ by simp

/-- The identically zero map is strongly translatable. -/
theorem IsStronglyTranslatable.zero {E F : Type*} [Add E] [One E] [SMul ℝ E] [AddZeroClass F]
    [SMulZeroClass ℝ F] : IsStronglyTranslatable (0 : E → F) :=
  fun _ _ ↦ by simp

/-- The identically zero map into a preordered real module is weakly nonlinear. -/
theorem IsWeaklyNonlinear.zero {E F : Type*} [AddCommMonoid E] [One E] [Module ℝ E]
    [AddCommMonoid F] [Preorder F] [Module ℝ F] : IsWeaklyNonlinear (0 : E → F) :=
  isWeaklyNonlinear_iff.mpr
    ⟨⟨fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩, IsTranslatable.zero⟩

/-- Pointwise sum of two translatable maps is translatable. -/
theorem IsTranslatable.add {E F : Type*} [Add E] [One E] [SMul ℝ E] [AddCommMonoid F]
    [DistribSMul ℝ F] {T₁ T₂ : E → F} (h₁ : IsTranslatable T₁) (h₂ : IsTranslatable T₂) :
    IsTranslatable (T₁ + T₂) := fun f α hα ↦ by
  simp only [Pi.add_apply, h₁ f α hα, h₂ f α hα, smul_add, add_add_add_comm]

/-- Pointwise sum of two strongly translatable maps is strongly translatable. -/
theorem IsStronglyTranslatable.add {E F : Type*} [Add E] [One E] [SMul ℝ E] [AddCommMonoid F]
    [DistribSMul ℝ F] {T₁ T₂ : E → F} (h₁ : IsStronglyTranslatable T₁)
    (h₂ : IsStronglyTranslatable T₂) : IsStronglyTranslatable (T₁ + T₂) := fun f α ↦ by
  simp only [Pi.add_apply, h₁ f α, h₂ f α, smul_add, add_add_add_comm]

/-- Pointwise sum of two weakly nonlinear operators is weakly nonlinear. -/
theorem IsWeaklyNonlinear.add {E F : Type*} [AddCommMonoid E] [One E] [Module ℝ E]
    [AddCommMonoid F] [Preorder F] [AddLeftMono F] [Module ℝ F] {T₁ T₂ : E → F}
    (h₁ : IsWeaklyNonlinear T₁) (h₂ : IsWeaklyNonlinear T₂) : IsWeaklyNonlinear (T₁ + T₂) :=
  isWeaklyNonlinear_iff.mpr
    ⟨⟨fun x y ↦ by
        simp only [Pi.add_apply]
        calc T₁ (x + y) + T₂ (x + y)
            ≤ (T₁ x + T₁ y) + (T₂ x + T₂ y) :=
              add_le_add (h₁.1.1 x y) (h₂.1.1 x y)
          _ = (T₁ x + T₂ x) + (T₁ y + T₂ y) := add_add_add_comm _ _ _ _,
      fun _ hc x ↦ by simp only [Pi.add_apply, h₁.1.2 _ hc x, h₂.1.2 _ hc x, smul_add]⟩,
      h₁.isTranslatable.add h₂.isTranslatable⟩

/-- Any real scalar multiple of a translatable operator into a real module is translatable. -/
theorem IsTranslatable.smul {E F : Type*} [Add E] [One E] [SMul ℝ E] [AddCommMonoid F]
    [Module ℝ F] {T : E → F} (hT : IsTranslatable T) (c : ℝ) : IsTranslatable (c • T) :=
  fun f α hα ↦ by simp only [Pi.smul_apply, hT f α hα, smul_add, smul_comm c α]

/-- Any real scalar multiple of a strongly translatable operator into a real module is strongly
translatable. -/
theorem IsStronglyTranslatable.smul {E F : Type*} [Add E] [One E] [SMul ℝ E] [AddCommMonoid F]
    [Module ℝ F] {T : E → F} (hT : IsStronglyTranslatable T) (c : ℝ) :
    IsStronglyTranslatable (c • T) :=
  fun f α ↦ by simp only [Pi.smul_apply, hT f α, smul_add, smul_comm c α]

/-- Nonnegative scalar multiple of a weakly nonlinear operator is weakly nonlinear. -/
theorem IsWeaklyNonlinear.smul_of_nonneg {E F : Type*} [AddCommMonoid E] [One E] [Module ℝ E]
    [AddCommMonoid F] [Preorder F] [Module ℝ F] [PosSMulMono ℝ F] {T : E → F}
    (hT : IsWeaklyNonlinear T) {c : ℝ} (hc : 0 ≤ c) : IsWeaklyNonlinear (c • T) :=
  BanachLattice.IsWeaklyNonlinear.smul_of_nonneg hT hc

/-- Every `ℝ`-linear map is translatable. -/
theorem IsTranslatable.of_linearMap {E F : Type*} [AddCommMonoid E] [One E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (L : E →ₗ[ℝ] F) : IsTranslatable L :=
  fun f α _ ↦ by rw [L.map_add, L.map_smul]

/-- Every `ℝ`-linear map is strongly translatable. -/
theorem IsStronglyTranslatable.of_linearMap {E F : Type*} [AddCommMonoid E] [One E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (L : E →ₗ[ℝ] F) : IsStronglyTranslatable L :=
  fun f α ↦ by rw [L.map_add, L.map_smul]

/-- Every `ℝ`-linear map into a preordered real module is weakly nonlinear. -/
theorem IsWeaklyNonlinear.of_linearMap {E F : Type*} [AddCommMonoid E] [One E] [Module ℝ E]
    [AddCommMonoid F] [Preorder F] [Module ℝ F] (L : E →ₗ[ℝ] F) : IsWeaklyNonlinear L :=
  isWeaklyNonlinear_iff.mpr
    ⟨⟨fun x y ↦ (L.map_add x y).le, fun _ _ x ↦ L.map_smul _ x⟩,
      IsTranslatable.of_linearMap L⟩

/-- Composition of two unital maps is unital. -/
theorem IsUnital.comp {E F G : Type*} [One E] [One F] [One G] {S : F → G} {T : E → F}
    (hS : IsUnital S) (hT : IsUnital T) : IsUnital (S ∘ T) := by
  simp only [isUnital_iff, Function.comp_apply, hT.map_one, hS.map_one]

/-- Composition `S ∘ T` of translatable maps is translatable whenever the inner map `T` is
unital. -/
theorem IsTranslatable.comp {E F G : Type*} [Add E] [One E] [SMul ℝ E] [Add F] [One F] [SMul ℝ F]
    [Add G] [SMul ℝ G] {S : F → G} {T : E → F} (hS : IsTranslatable S) (hT : IsTranslatable T)
    (hu : IsUnital T) : IsTranslatable (S ∘ T) := fun f α hα ↦ by
  simp only [Function.comp_apply, hT f α hα, hu.map_one, hS (T f) α hα]

/-- Composition `S ∘ T` of strongly translatable maps is strongly translatable whenever the inner
map `T` is unital. -/
theorem IsStronglyTranslatable.comp {E F G : Type*} [Add E] [One E] [SMul ℝ E] [Add F] [One F]
    [SMul ℝ F] [Add G] [SMul ℝ G] {S : F → G} {T : E → F} (hS : IsStronglyTranslatable S)
    (hT : IsStronglyTranslatable T) (hu : IsUnital T) : IsStronglyTranslatable (S ∘ T) :=
  fun f α ↦ by simp only [Function.comp_apply, hT f α, hu.map_one, hS (T f) α]

/-- Composition `S ∘ T` of weakly nonlinear operators is weakly nonlinear whenever the outer
operator `S` is monotone and the inner operator `T` is unital. -/
theorem IsWeaklyNonlinear.comp {E F G : Type*} [AddCommMonoid E] [One E] [Module ℝ E]
    [AddCommMonoid F] [One F] [Preorder F] [Module ℝ F] [AddCommMonoid G] [Preorder G]
    [Module ℝ G] {S : F → G} {T : E → F} (hS : IsWeaklyNonlinear S) (hm : Monotone S)
    (hT : IsWeaklyNonlinear T) (hu : IsUnital T) : IsWeaklyNonlinear (S ∘ T) :=
  isWeaklyNonlinear_iff.mpr
    ⟨⟨fun x y ↦ (hm (hT.1.1 x y)).trans (hS.1.1 (T x) (T y)),
      fun _ hc x ↦ by simp only [Function.comp_apply, hT.1.2 _ hc x, hS.1.2 _ hc (T x)]⟩,
      hS.isTranslatable.comp hT.isTranslatable hu⟩

/-- Pointwise binary supremum of two unital maps into a join-semilattice with `1` is unital. -/
theorem IsUnital.sup {E F : Type*} [One E] [SemilatticeSup F] [One F] {T₁ T₂ : E → F}
    (h₁ : IsUnital T₁) (h₂ : IsUnital T₂) : IsUnital (T₁ ⊔ T₂) := by
  simp only [isUnital_iff, Pi.sup_apply, h₁.map_one, h₂.map_one, sup_idem]

/-- Pointwise binary supremum of two unital translatable maps into a lattice-ordered abelian group
is translatable. -/
theorem IsTranslatable.sup {E F : Type*} [Add E] [One E] [SMul ℝ E] [AddCommGroup F] [Lattice F]
    [IsOrderedAddMonoid F] [One F] [SMul ℝ F] {T₁ T₂ : E → F} (h₁ : IsTranslatable T₁)
    (h₂ : IsTranslatable T₂) (hu₁ : IsUnital T₁) (hu₂ : IsUnital T₂) :
    IsTranslatable (T₁ ⊔ T₂) := fun f α hα ↦ by
  simp only [Pi.sup_apply, h₁ f α hα, h₂ f α hα, hu₁.map_one, hu₂.map_one, sup_idem,
    add_sup_add_right]

/-- Pointwise binary supremum of two unital strongly translatable maps into a lattice-ordered
abelian group is strongly translatable. -/
theorem IsStronglyTranslatable.sup {E F : Type*} [Add E] [One E] [SMul ℝ E] [AddCommGroup F]
    [Lattice F] [IsOrderedAddMonoid F] [One F] [SMul ℝ F] {T₁ T₂ : E → F}
    (h₁ : IsStronglyTranslatable T₁) (h₂ : IsStronglyTranslatable T₂) (hu₁ : IsUnital T₁)
    (hu₂ : IsUnital T₂) : IsStronglyTranslatable (T₁ ⊔ T₂) := fun f α ↦ by
  simp only [Pi.sup_apply, h₁ f α, h₂ f α, hu₁.map_one, hu₂.map_one, sup_idem, add_sup_add_right]

/-- Pointwise binary supremum of two unital weakly nonlinear operators into a real vector lattice
is weakly nonlinear. -/
theorem IsWeaklyNonlinear.sup {E F : Type*} [AddCommMonoid E] [One E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [One F] [Module ℝ F] [PosSMulMono ℝ F]
    {T₁ T₂ : E → F} (h₁ : IsWeaklyNonlinear T₁) (h₂ : IsWeaklyNonlinear T₂) (hu₁ : IsUnital T₁)
    (hu₂ : IsUnital T₂) : IsWeaklyNonlinear (T₁ ⊔ T₂) :=
  isWeaklyNonlinear_iff.mpr
    ⟨⟨fun x y ↦ by
        simp only [Pi.sup_apply]
        exact sup_le
          ((h₁.1.1 x y).trans (add_le_add le_sup_left le_sup_left))
          ((h₂.1.1 x y).trans (add_le_add le_sup_right le_sup_right)),
      fun c hc x ↦ by
        simp only [Pi.sup_apply, h₁.1.2 c hc x, h₂.1.2 c hc x]
        refine le_antisymm
          (sup_le (smul_le_smul_of_nonneg_left le_sup_left hc)
            (smul_le_smul_of_nonneg_left le_sup_right hc)) ?_
        rcases eq_or_lt_of_le hc with rfl | hcpos
        · simp
        · rw [← smul_le_smul_iff_of_pos_left (inv_pos.mpr hcpos), inv_smul_smul₀ hcpos.ne']
          refine sup_le ?_ ?_
          · rw [← smul_le_smul_iff_of_pos_left hcpos, smul_inv_smul₀ hcpos.ne']
            exact le_sup_left
          · rw [← smul_le_smul_iff_of_pos_left hcpos, smul_inv_smul₀ hcpos.ne']
            exact le_sup_right⟩,
      h₁.isTranslatable.sup h₂.isTranslatable hu₁ hu₂⟩

end Closure

/-! ### 2. Comonotonicity and comonotonic additivity `(CA)` -/

section Comonotone

open scoped unitInterval

/-- Two real-valued functions $f, g : X \to \mathbb{R}$ are *comonotone* if
$(f(s) - f(t))(g(s) - g(t)) \ge 0$ for all $s, t \in X$. -/
abbrev AreComonotone {X : Type*} (f g : X → ℝ) : Prop :=
  BanachLattice.IsComonotone f g

/-- Definitional equality expanding `Papers.arxiv_2302_04779.AreComonotone`. -/
theorem areComonotone_def {X : Type*} (f g : X → ℝ) :
    AreComonotone f g = (∀ s t : X, 0 ≤ (f s - f t) * (g s - g t)) := rfl

/-- Unfolding equivalence for `Papers.arxiv_2302_04779.AreComonotone`. -/
theorem areComonotone_iff {X : Type*} {f g : X → ℝ} :
    AreComonotone f g ↔ ∀ s t : X, 0 ≤ (f s - f t) * (g s - g t) :=
  BanachLattice.isComonotone_iff

/-- Comonotonicity is symmetric. -/
theorem AreComonotone.symm {X : Type*} {f g : X → ℝ} (h : AreComonotone f g) :
    AreComonotone g f :=
  fun s t ↦ mul_comm (f s - f t) (g s - g t) ▸ h s t

/-- Symmetry equivalence for `Papers.arxiv_2302_04779.AreComonotone`. -/
theorem areComonotone_comm {X : Type*} {f g : X → ℝ} : AreComonotone f g ↔ AreComonotone g f :=
  ⟨AreComonotone.symm, AreComonotone.symm⟩

/-- Every real-valued function is comonotone with itself. -/
theorem areComonotone_self {X : Type*} (f : X → ℝ) : AreComonotone f f :=
  fun s t ↦ mul_self_nonneg (f s - f t)

/-- Every real-valued function is comonotone with any constant function on the right. -/
theorem areComonotone_const_right {X : Type*} (f : X → ℝ) (c : ℝ) :
    AreComonotone f (fun _ ↦ c) :=
  BanachLattice.isComonotone_const_right f c

/-- Any constant function is comonotone with every real-valued function on the left. -/
theorem areComonotone_const_left {X : Type*} (c : ℝ) (g : X → ℝ) :
    AreComonotone (fun _ ↦ c) g :=
  BanachLattice.isComonotone_const_left c g

/-- Condition `(CA)` (*comonotonic additivity*) on an abstract function space `E` of real-valued
functions on `X`: $T(f + g) = T(f) + T(g)$ whenever $f, g \in E$ are comonotone on $X$. -/
@[expose] def IsComonotonicAdditive {X E F : Type*} [FunLike E X ℝ] [Add E] [Add F]
    (T : E → F) : Prop :=
  ∀ ⦃f g : E⦄, AreComonotone (f : X → ℝ) (g : X → ℝ) → T (f + g) = T f + T g

/-- Definitional equality expanding `Papers.arxiv_2302_04779.IsComonotonicAdditive`. -/
theorem isComonotonicAdditive_def {X E F : Type*} [FunLike E X ℝ] [Add E] [Add F]
    (T : E → F) :
    IsComonotonicAdditive T =
      (∀ ⦃f g : E⦄, AreComonotone (f : X → ℝ) (g : X → ℝ) → T (f + g) = T f + T g) :=
  rfl

/-- Unfolding equivalence for `Papers.arxiv_2302_04779.IsComonotonicAdditive`. -/
@[simp, grind =]
theorem isComonotonicAdditive_iff {X E F : Type*} [FunLike E X ℝ] [Add E] [Add F]
    {T : E → F} :
    IsComonotonicAdditive T ↔
      ∀ ⦃f g : E⦄, AreComonotone (f : X → ℝ) (g : X → ℝ) → T (f + g) = T f + T g :=
  Iff.rfl

/-- Additivity of a comonotonically additive operator on a comonotone pair. -/
theorem IsComonotonicAdditive.map_add_of_areComonotone {X E F : Type*} [FunLike E X ℝ]
    [Add E] [Add F] {T : E → F} (hT : IsComonotonicAdditive T) {f g : E}
    (hfg : AreComonotone (f : X → ℝ) (g : X → ℝ)) :
    T (f + g) = T f + T g :=
  hT hfg

/-- Every comonotonically additive and positively homogeneous operator $T : E \to F$ on a function
space `E` of real-valued functions on `X` (whose constant multiples $\alpha \cdot 1$ are
pointwise constant on `X`) into a real vector space is strongly translatable (`(TR*)`). -/
theorem IsComonotonicAdditive.isStronglyTranslatable {X E F : Type*} [FunLike E X ℝ]
    [AddCommGroup E] [One E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] {T : E → F}
    (hca : IsComonotonicAdditive T) (hhom : Subadditive.IsPosHomogeneousMap T)
    (hconst : ∀ (α : ℝ) (s t : X), (α • (1 : E)) s = (α • (1 : E)) t) :
    IsStronglyTranslatable T := by
  have hneg_one : T (-1 : E) = -T 1 := by
    have hcom : AreComonotone ⇑(1 : E) ⇑(-1 : E) := fun s t ↦ by
      have h1 : (1 : E) s = (1 : E) t := by
        simpa only [one_smul] using hconst 1 s t
      simp [h1]
    have hsum : T ((1 : E) + (-1 : E)) = T 1 + T (-1) := hca hcom
    rw [add_neg_cancel, hhom.map_zero] at hsum
    exact eq_neg_of_add_eq_zero_right hsum.symm
  intro f α
  have hcom_const : AreComonotone ⇑f ⇑(α • (1 : E)) := fun s t ↦ by
    have h : (α • (1 : E)) s - (α • (1 : E)) t = 0 := sub_eq_zero.mpr (hconst α s t)
    simp [h]
  rw [hca hcom_const]
  rcases le_or_gt 0 α with hα | hα
  · rw [hhom hα 1]
  · have hα' : 0 ≤ -α := neg_nonneg.mpr hα.le
    have hrewrite : α • (1 : E) = (-α) • (-1 : E) := by
      rw [smul_neg, neg_smul, neg_neg]
    rw [hrewrite, hhom hα' (-1), hneg_one, smul_neg, neg_smul, neg_neg]

/-- Specialization of `IsComonotonicAdditive.isStronglyTranslatable` to $C(K, \mathbb{R}) \to F$.
-/
theorem IsComonotonicAdditive.isStronglyTranslatable_continuousMap {K F : Type*}
    [TopologicalSpace K] [AddCommGroup F] [Module ℝ F] {T : C(K, ℝ) → F}
    (hca : IsComonotonicAdditive T) (hhom : Subadditive.IsPosHomogeneousMap T) :
    IsStronglyTranslatable T :=
  hca.isStronglyTranslatable hhom fun _ _ _ ↦ by simp

/-- Every subadditive, positively homogeneous, and comonotonically additive operator
$T : E \to F$ into a preordered real vector space is weakly nonlinear. -/
theorem IsComonotonicAdditive.isWeaklyNonlinear {X E F : Type*} [FunLike E X ℝ]
    [AddCommGroup E] [One E] [Module ℝ E] [AddCommGroup F] [Preorder F] [Module ℝ F]
    {T : E → F} (hca : IsComonotonicAdditive T) (hsub : Subadditive T)
    (hhom : Subadditive.IsPosHomogeneousMap T)
    (hconst : ∀ (α : ℝ) (s t : X), (α • (1 : E)) s = (α • (1 : E)) t) :
    IsWeaklyNonlinear T :=
  isWeaklyNonlinear_iff.mpr
    ⟨⟨hsub, hhom⟩, (hca.isStronglyTranslatable hhom hconst).isTranslatable⟩

/-- Specialization of `IsComonotonicAdditive.isWeaklyNonlinear` to $C(K, \mathbb{R}) \to F$. -/
theorem IsComonotonicAdditive.isWeaklyNonlinear_continuousMap {K F : Type*} [TopologicalSpace K]
    [AddCommGroup F] [Preorder F] [Module ℝ F] {T : C(K, ℝ) → F}
    (hca : IsComonotonicAdditive T) (hsub : Subadditive T)
    (hhom : Subadditive.IsPosHomogeneousMap T) : IsWeaklyNonlinear T :=
  hca.isWeaklyNonlinear hsub hhom fun _ _ _ ↦ by simp

/-- Variant of `IsComonotonicAdditive.isWeaklyNonlinear` accepting `Subadditive.IsSublinearMap`. -/
theorem IsComonotonicAdditive.isWeaklyNonlinear_of_isSublinearMap {X E F : Type*} [FunLike E X ℝ]
    [AddCommGroup E] [One E] [Module ℝ E] [AddCommGroup F] [Preorder F] [Module ℝ F]
    {T : E → F} (hca : IsComonotonicAdditive T) (hsl : Subadditive.IsSublinearMap T)
    (hconst : ∀ (α : ℝ) (s t : X), (α • (1 : E)) s = (α • (1 : E)) t) :
    IsWeaklyNonlinear T :=
  hca.isWeaklyNonlinear hsl.subadditive hsl.isPosHomogeneousMap hconst

/-- Every `BanachLattice.IsComonotoneAdditive` and positively homogeneous operator
$T : (X \to \mathbb{R}) \to F$ on the full real function space is strongly translatable (`(TR*)`).
-/
theorem isStronglyTranslatable_of_isComonotoneAdditive {X F : Type*} [AddCommGroup F]
    [Module ℝ F] {T : (X → ℝ) → F} (hca : BanachLattice.IsComonotoneAdditive T)
    (hhom : Subadditive.IsPosHomogeneousMap T) : IsStronglyTranslatable T := by
  have hneg_one : T (-1 : X → ℝ) = -T 1 := by
    have hcom : BanachLattice.IsComonotone (1 : X → ℝ) (-1 : X → ℝ) := fun _ _ ↦ by simp
    have hsum : T ((1 : X → ℝ) + (-1 : X → ℝ)) = T 1 + T (-1) := hca 1 (-1) hcom
    rw [add_neg_cancel, hhom.map_zero] at hsum
    exact eq_neg_of_add_eq_zero_right hsum.symm
  intro f α
  have hcom_const : BanachLattice.IsComonotone f (α • (1 : X → ℝ)) := fun _ _ ↦ by simp
  rw [hca f (α • (1 : X → ℝ)) hcom_const]
  rcases le_or_gt 0 α with hα | hα
  · rw [hhom hα 1]
  · have hα' : 0 ≤ -α := neg_nonneg.mpr hα.le
    have hrewrite : α • (1 : X → ℝ) = (-α) • (-1 : X → ℝ) := by
      rw [smul_neg, neg_smul, neg_neg]
    rw [hrewrite, hhom hα' (-1), hneg_one, smul_neg, neg_smul, neg_neg]

/-- Every subadditive, positively homogeneous, and `BanachLattice.IsComonotoneAdditive` operator
$T : (X \to \mathbb{R}) \to F$ is weakly nonlinear. -/
theorem isWeaklyNonlinear_of_isComonotoneAdditive {X F : Type*} [AddCommGroup F] [Preorder F]
    [Module ℝ F] {T : (X → ℝ) → F} (hca : BanachLattice.IsComonotoneAdditive T)
    (hsub : Subadditive T) (hhom : Subadditive.IsPosHomogeneousMap T) : IsWeaklyNonlinear T :=
  isWeaklyNonlinear_iff.mpr
    ⟨⟨hsub, hhom⟩, (isStronglyTranslatable_of_isComonotoneAdditive hca hhom).isTranslatable⟩

/-- The nonlinear endpoint-maximum functional $T(f) = \max\{f(0), f(1)\}$ on
$C([0, 1], \mathbb{R})$. -/
def endpointMaxFunctional (f : C(I, ℝ)) : ℝ :=
  max (f 0) (f 1)

/-- Definitional unfolding of `Papers.arxiv_2302_04779.endpointMaxFunctional`. -/
theorem endpointMaxFunctional_def :
    endpointMaxFunctional = fun f : C(I, ℝ) ↦ max (f 0) (f 1) := by
  unfold endpointMaxFunctional
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2302_04779.endpointMaxFunctional`. -/
@[simp, grind =]
theorem endpointMaxFunctional_apply (f : C(I, ℝ)) :
    endpointMaxFunctional f = max (f 0) (f 1) := by
  unfold endpointMaxFunctional
  rfl

/-- The endpoint-maximum functional $T(f) = \max\{f(0), f(1)\}$ is comonotonically additive on
$C([0, 1], \mathbb{R})$. -/
theorem isComonotonicAdditive_endpointMaxFunctional :
    IsComonotonicAdditive endpointMaxFunctional := by
  intro f g hfg
  have h01 : 0 ≤ (f 0 - f 1) * (g 0 - g 1) := hfg 0 1
  simp only [endpointMaxFunctional_apply, ContinuousMap.add_apply]
  rcases le_total (f 0) (f 1) with hf | hf <;> rcases le_total (g 0) (g 1) with hg | hg
  · rw [max_eq_right (add_le_add hf hg), max_eq_right hf, max_eq_right hg]
  · have heq : f 0 = f 1 ∨ g 0 = g 1 := by
      rcases eq_or_lt_of_le hf with hfeq | hflt
      · exact Or.inl hfeq
      · rcases eq_or_lt_of_le hg with hgeq | hglt
        · exact Or.inr hgeq.symm
        · exfalso
          have hneg : (f 0 - f 1) * (g 0 - g 1) < 0 :=
            mul_neg_of_neg_of_pos (sub_neg.mpr hflt) (sub_pos.mpr hglt)
          linarith
    rcases heq with hfeq | hgeq
    · rw [hfeq, max_eq_left (add_le_add_right hg (f 1)), max_self, max_eq_left hg]
    · rw [hgeq, max_eq_right (add_le_add_left hf (g 1)), max_eq_right hf, max_self]
  · have heq : f 0 = f 1 ∨ g 0 = g 1 := by
      rcases eq_or_lt_of_le hf with hfeq | hflt
      · exact Or.inl hfeq.symm
      · rcases eq_or_lt_of_le hg with hgeq | hglt
        · exact Or.inr hgeq
        · exfalso
          have hneg : (f 0 - f 1) * (g 0 - g 1) < 0 :=
            mul_neg_of_pos_of_neg (sub_pos.mpr hflt) (sub_neg.mpr hglt)
          linarith
    rcases heq with hfeq | hgeq
    · rw [hfeq, max_eq_right (add_le_add_right hg (f 1)), max_self, max_eq_right hg]
    · rw [hgeq, max_eq_left (add_le_add_left hf (g 1)), max_eq_left hf, max_self]
  · rw [max_eq_left (add_le_add hf hg), max_eq_left hf, max_eq_left hg]

/-- The endpoint-maximum functional $T(f) = \max\{f(0), f(1)\}$ is weakly nonlinear on
$C([0, 1], \mathbb{R})$. -/
theorem isWeaklyNonlinear_endpointMaxFunctional :
    IsWeaklyNonlinear endpointMaxFunctional := by
  refine isComonotonicAdditive_endpointMaxFunctional.isWeaklyNonlinear_continuousMap ?_ ?_
  · intro f g
    simp only [endpointMaxFunctional_apply, ContinuousMap.add_apply]
    exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
      (add_le_add (le_max_right _ _) (le_max_right _ _))
  · intro α hα f
    simp only [endpointMaxFunctional_apply, ContinuousMap.smul_apply, smul_eq_mul]
    rcases le_total (f 0) (f 1) with hf | hf
    · rw [max_eq_right hf, max_eq_right (mul_le_mul_of_nonneg_left hf hα)]
    · rw [max_eq_left hf, max_eq_left (mul_le_mul_of_nonneg_left hf hα)]

/-- The endpoint-maximum functional $T(f) = \max\{f(0), f(1)\}$ is monotone on
$C([0, 1], \mathbb{R})$. -/
theorem monotone_endpointMaxFunctional : Monotone endpointMaxFunctional := by
  intro f g hfg
  simp only [endpointMaxFunctional_apply]
  exact max_le_max (hfg 0) (hfg 1)

/-- The endpoint-maximum functional $T(f) = \max\{f(0), f(1)\}$ is unital ($T(1) = 1$). -/
theorem isUnital_endpointMaxFunctional : IsUnital endpointMaxFunctional := by
  simp

/-- The endpoint-maximum functional is genuinely nonlinear: it fails to be additive on
$f(x) = x$ and $g(x) = 1 - x$ in $C([0, 1], \mathbb{R})$. -/
theorem exists_endpointMaxFunctional_add_ne :
    ∃ f g : C(I, ℝ),
      endpointMaxFunctional (f + g) ≠ endpointMaxFunctional f + endpointMaxFunctional g := by
  refine ⟨⟨fun x : I ↦ (x : ℝ), continuous_subtype_val⟩,
    ⟨fun x : I ↦ 1 - (x : ℝ), continuous_const.sub continuous_subtype_val⟩, ?_⟩
  simp [endpointMaxFunctional_apply]

end Comonotone

/-! ### 3. Section 2 background, operator norm,
  and Lemma 1 -/

section Section2Background

/-- Every weakly nonlinear operator into an ordered abelian group satisfies $-T(-f) \le T(f)$. -/
theorem IsWeaklyNonlinear.neg_apply_neg_le {E F : Type*} [AddCommGroup E] [One E] [Module ℝ E]
    [AddCommGroup F] [Preorder F] [IsOrderedAddMonoid F] [Module ℝ F] {T : E → F}
    (hT : IsWeaklyNonlinear T) (f : E) : -T (-f) ≤ T f := by
  have h0 : 0 ≤ T f + T (-f) := by
    simpa only [add_neg_cancel, hT.map_zero] using hT.1.1 f (-f)
  exact neg_le_iff_add_nonneg.mpr (add_comm (T f) (T (-f)) ▸ h0)

/-- Nonnegativity preservation: every weakly nonlinear monotone operator $T : E \to F$ between
preordered real modules maps nonnegative elements to nonnegative elements
($0 \le f \implies 0 \le T(f)$). -/
theorem IsWeaklyNonlinear.apply_nonneg {E F : Type*} [AddCommMonoid E] [One E] [Preorder E]
    [Module ℝ E] [AddCommMonoid F] [Preorder F] [Module ℝ F] {T : E → F}
    (hT : IsWeaklyNonlinear T) (hm : Monotone T) {f : E} (hf : 0 ≤ f) : 0 ≤ T f :=
  hT.1.map_nonneg_of_monotone hm hf

/-- Nonpositivity preservation: every weakly nonlinear monotone operator maps nonpositive elements
to nonpositive elements ($f \le 0 \implies T(f) \le 0$). -/
theorem IsWeaklyNonlinear.apply_nonpos {E F : Type*} [AddCommMonoid E] [One E] [Preorder E]
    [Module ℝ E] [AddCommMonoid F] [Preorder F] [Module ℝ F] {T : E → F}
    (hT : IsWeaklyNonlinear T) (hm : Monotone T) {f : E} (hf : f ≤ 0) : T f ≤ 0 := by
  simpa only [hT.map_zero] using hm hf

/-- For an `ℝ`-linear operator between partially ordered real vector spaces, monotonicity is
equivalent to positivity ($0 \le f \implies 0 \le L(f)$). -/
theorem linearMap_monotone_iff_apply_nonneg {E F : Type*} [AddCommGroup E] [PartialOrder E]
    [IsOrderedAddMonoid E] [Module ℝ E] [AddCommGroup F] [PartialOrder F] [IsOrderedAddMonoid F]
    [Module ℝ F] (L : E →ₗ[ℝ] F) : Monotone L ↔ ∀ f : E, 0 ≤ f → 0 ≤ L f := by
  refine ⟨fun hm f hf ↦ by simpa only [L.map_zero] using hm hf, fun hp f g hfg ↦ ?_⟩
  have hsub : 0 ≤ L (g - f) := hp (g - f) (sub_nonneg.mpr hfg)
  rw [L.map_sub] at hsub
  exact sub_nonneg.mp hsub

private lemma exists_pos_bound_of_isPosHomogeneous_continuous {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {T : E → F} (hT : Subadditive.IsPosHomogeneousMap T) (hc : Continuous T) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E, ‖T x‖ ≤ C * ‖x‖ := by
  have hmem : T ⁻¹' Metric.closedBall (0 : F) 1 ∈ nhds (0 : E) := by
    have h0 : Metric.closedBall (0 : F) 1 ∈ nhds (T 0) := by
      rw [hT.map_zero]
      exact Metric.closedBall_mem_nhds (0 : F) zero_lt_one
    exact hc.continuousAt.preimage_mem_nhds h0
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨2 / δ, by positivity, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ = 0
  · rw [hx, mul_zero, norm_eq_zero.mp hx, hT.map_zero, norm_zero]
  · have hxpos : 0 < ‖x‖ := (norm_nonneg x).lt_of_ne' hx
    let α : ℝ := δ / (2 * ‖x‖)
    have hαpos : 0 < α := by positivity
    have hball : α • x ∈ Metric.ball (0 : E) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hαpos]
      dsimp [α]
      have hcalc : δ / (2 * ‖x‖) * ‖x‖ = δ / 2 := by field_simp [hx]
      rw [hcalc]
      linarith
    have hle1 : ‖T (α • x)‖ ≤ 1 := by
      simpa only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] using hδ hball
    rw [hT hαpos.le x, norm_smul, Real.norm_eq_abs, abs_of_pos hαpos] at hle1
    have hmul : α * ‖T x‖ ≤ α * (2 / δ * ‖x‖) := by
      refine hle1.trans ?_
      dsimp [α]
      have heq : δ / (2 * ‖x‖) * (2 / δ * ‖x‖) = 1 := by field_simp [hx, hδpos.ne']
      linarith
    exact le_of_mul_le_mul_left hmul hαpos

/-- Infimum norm formula for continuous positively homogeneous (in particular, continuous
sublinear) operators: the infimum of all positive linear growth bounds equals
`Subadditive.opNorm T`. -/
theorem sublinear_opNorm_eq_sInf_pos_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {T : E → F}
    (hT : Subadditive.IsPosHomogeneousMap T) (hc : Continuous T) :
    sInf {c : ℝ | 0 < c ∧ ∀ x : E, ‖T x‖ ≤ c * ‖x‖} = Subadditive.opNorm T := by
  obtain ⟨C, hCpos, hC⟩ := exists_pos_bound_of_isPosHomogeneous_continuous hT hc
  let S₀ : Set ℝ := {c : ℝ | 0 ≤ c ∧ ∀ x : E, ‖T x‖ ≤ c * ‖x‖}
  let Spos : Set ℝ := {c : ℝ | 0 < c ∧ ∀ x : E, ‖T x‖ ≤ c * ‖x‖}
  have hSpos_ne : Spos.Nonempty := ⟨C, hCpos, hC⟩
  have hS₀_ne : S₀.Nonempty := ⟨C, hCpos.le, hC⟩
  have hS₀_bdd : BddBelow S₀ := ⟨0, fun _ hc ↦ hc.1⟩
  have hSpos_bdd : BddBelow Spos := ⟨0, fun _ hc ↦ hc.1.le⟩
  change sInf Spos = sInf S₀
  refine le_antisymm ?_ (csInf_le_csInf hS₀_bdd hSpos_ne fun c hc ↦ ⟨hc.1.le, hc.2⟩)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hle : sInf Spos - ε ≤ sInf S₀ := by
    refine le_csInf hS₀_ne fun c hc ↦ ?_
    have hmem' : c + ε ∈ Spos :=
      ⟨by linarith [hc.1], fun x ↦ (hc.2 x).trans (by
        have := norm_nonneg x
        nlinarith)⟩
    have := csInf_le hSpos_bdd hmem'
    linarith
  linarith

/-- Closed-unit-ball supremum characterization of `Subadditive.opNorm` for continuous positively
homogeneous (in particular, continuous sublinear) operators:
$\|T\| = \sup\{\|T(f)\| : f \in E, \|f\| \le 1\}$. -/
theorem sublinear_opNorm_eq_sSup_closedBall {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] {T : E → F}
    (hT : Subadditive.IsPosHomogeneousMap T) (hc : Continuous T) :
    Subadditive.opNorm T = sSup ((fun f : E ↦ ‖T f‖) '' Metric.closedBall (0 : E) 1) := by
  obtain ⟨C, hCpos, hC⟩ := exists_pos_bound_of_isPosHomogeneous_continuous hT hc
  have hbdd : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ x : E, ‖T x‖ ≤ C₀ * ‖x‖ := ⟨C, hCpos.le, hC⟩
  have hne : ((fun f : E ↦ ‖T f‖) '' Metric.closedBall (0 : E) 1).Nonempty :=
    ⟨‖T 0‖, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  have hba : BddAbove ((fun f : E ↦ ‖T f‖) '' Metric.closedBall (0 : E) 1) := by
    refine ⟨Subadditive.opNorm T, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hf
    exact (BanachLattice.norm_apply_le_sublinearOpNorm_mul hbdd f).trans
      (mul_le_of_le_one_right (Subadditive.opNorm_nonneg T) hf)
  refine le_antisymm ?_ (csSup_le hne ?_)
  · refine BanachLattice.sublinearOpNorm_le_of_bound (Real.sSup_nonneg ?_) fun x ↦ ?_
    · rintro _ ⟨f, _, rfl⟩
      exact norm_nonneg (T f)
    · by_cases hx : ‖x‖ = 0
      · rw [hx, mul_zero, norm_eq_zero.mp hx, hT.map_zero, norm_zero]
      · have hxpos : 0 < ‖x‖ := (norm_nonneg x).lt_of_ne' hx
        let u : E := ‖x‖⁻¹ • x
        have hu : u ∈ Metric.closedBall (0 : E) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right]
          dsimp [u]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ hx]
        have hle : ‖T u‖ ≤ sSup ((fun f : E ↦ ‖T f‖) '' Metric.closedBall (0 : E) 1) :=
          le_csSup hba ⟨u, hu, rfl⟩
        dsimp [u] at hle
        rw [hT (inv_nonneg.mpr hxpos.le) x, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hxpos), inv_mul_le_iff₀ hxpos, mul_comm] at hle
        exact hle
  · rintro _ ⟨f, hf, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hf
    exact (BanachLattice.norm_apply_le_sublinearOpNorm_mul hbdd f).trans
      (mul_le_of_le_one_right (Subadditive.opNorm_nonneg T) hf)

/-- Unit-ball supremum formula for continuous positively homogeneous (in particular, continuous
sublinear) operators:
$\|T\| = \sup\{\|T(f)\| : f \in E, \|f\| \le 1\}$. -/
theorem sublinear_opNorm_eq_sSup_unitBall {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {T : E → F}
    (hT : Subadditive.IsPosHomogeneousMap T) (hc : Continuous T) :
    Subadditive.opNorm T = sSup {r : ℝ | ∃ f : E, ‖f‖ ≤ 1 ∧ ‖T f‖ = r} := by
  rw [sublinear_opNorm_eq_sSup_closedBall hT hc]
  congr 1
  ext r
  simp [Metric.mem_closedBall, dist_zero_right]

/-- Equivalence of the positive-growth infimum and closed-unit-ball supremum formulas for the
operator norm of a continuous positively homogeneous (in particular, continuous sublinear)
operator. -/
theorem sublinear_sInf_pos_bound_eq_sSup_unitBall {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] {T : E → F}
    (hT : Subadditive.IsPosHomogeneousMap T) (hc : Continuous T) :
    sInf {c : ℝ | 0 < c ∧ ∀ x : E, ‖T x‖ ≤ c * ‖x‖} =
      sSup {r : ℝ | ∃ f : E, ‖f‖ ≤ 1 ∧ ‖T f‖ = r} :=
  (sublinear_opNorm_eq_sInf_pos_bound hT hc).trans (sublinear_opNorm_eq_sSup_unitBall hT hc)

/-- Every continuous sublinear operator $T : E \to F$ from a real normed space into a normed Riesz
space satisfies $\|T(f) - T(g)\| \le 2 \|T\| \|f - g\|$ for all $f, g \in E$. -/
theorem sublinear_norm_sub_le_two_mul_opNorm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F]
    {T : E → F} (hT : Subadditive.IsSublinearMap T) (hc : Continuous T) (f g : E) :
    ‖T f - T g‖ ≤ 2 * Subadditive.opNorm T * ‖f - g‖ :=
  (isSublinearOperator_iff_isSublinearMap.mpr hT).norm_sub_le_two_mul_opNorm hc f g

/-- Every continuous sublinear operator $T : E \to F$ from a real normed space into a normed Riesz
space is globally $(2 \|T\|)$-Lipschitz continuous. -/
theorem sublinear_lipschitzWith_two_mul_opNorm {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [HasSolidNorm F] {T : E → F} (hT : Subadditive.IsSublinearMap T) (hc : Continuous T) :
    LipschitzWith ⟨2 * Subadditive.opNorm T,
      mul_nonneg zero_le_two (Subadditive.opNorm_nonneg T)⟩ T :=
  (isSublinearOperator_iff_isSublinearMap.mpr hT).lipschitzWith_two_mul_opNorm hc

section DiscontinuousExample

attribute [local instance] Finsupp.instWithLpTopNormedAddCommGroup
  Finsupp.instWithLpTopNormedSpace

/-- A sublinear operator need not be continuous: the coordinate-weighted linear functional on
`WithLp ⊤ (ℕ →₀ ℝ)` is sublinear yet discontinuous. -/
theorem exists_discontinuous_sublinearMap :
    ∃ T : WithLp ⊤ (ℕ →₀ ℝ) → ℝ, Subadditive.IsSublinearMap T ∧ ¬ Continuous T := by
  let L : WithLp ⊤ (ℕ →₀ ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ (WithLp.ofLp f).sum fun n v ↦ ((n : ℝ) + 1) * v
      map_add' := fun f g ↦ by
        change (WithLp.ofLp f + WithLp.ofLp g).sum (fun n v ↦ ((n : ℝ) + 1) * v) = _
        exact Finsupp.sum_add_index' (fun _ ↦ by ring) (fun _ _ _ ↦ by ring)
      map_smul' := fun c f ↦ by
        change (c • WithLp.ofLp f).sum (fun n v ↦ ((n : ℝ) + 1) * v) = _
        rw [Finsupp.sum_smul_index' (fun _ ↦ by ring), RingHom.id_apply, smul_eq_mul,
          Finsupp.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ by ring }
  refine ⟨L, ⟨fun x y ↦ (L.map_add x y).le, fun _ _ x ↦ L.map_smul _ x⟩, fun hc ↦ ?_⟩
  have hmem : L ⁻¹' Metric.closedBall (0 : ℝ) 1 ∈ nhds (0 : WithLp ⊤ (ℕ →₀ ℝ)) := by
    have h0 : Metric.closedBall (0 : ℝ) 1 ∈ nhds (L 0) := by
      rw [L.map_zero]
      exact Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one
    exact hc.continuousAt.preimage_mem_nhds h0
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hmem
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / δ)
  let x : WithLp ⊤ (ℕ →₀ ℝ) := WithLp.toLp ⊤ (Finsupp.single n (δ / 2))
  have hnx : ‖x‖ ≤ δ / 2 := by
    change ‖Finsupp.withLpTopToBounded x‖ ≤ δ / 2
    rw [BoundedContinuousFunction.norm_le (by positivity)]
    intro k
    change ‖Finsupp.single n (δ / 2) k‖ ≤ δ / 2
    by_cases hk : k = n
    · subst hk
      rw [Finsupp.single_eq_same, Real.norm_eq_abs, abs_of_pos (half_pos hδpos)]
    · rw [Finsupp.single_apply, ite_eq_right_iff.mpr (fun h ↦ (hk h.symm).elim), norm_zero]
      exact (half_pos hδpos).le
  have hxball : x ∈ Metric.ball (0 : WithLp ⊤ (ℕ →₀ ℝ)) δ := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hle1 : ‖L x‖ ≤ 1 := by
    simpa only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] using hδ hxball
  have hLx : L x = ((n : ℝ) + 1) * (δ / 2) := by
    change (Finsupp.single n (δ / 2)).sum (fun k v ↦ ((k : ℝ) + 1) * v) = _
    rw [Finsupp.sum_single_index (by ring)]
  rw [hLx, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hle1
  have hgt : 1 < ((n : ℝ) + 1) * (δ / 2) := by
    have h1 : 2 / δ < (n : ℝ) + 1 := by linarith
    have h2 : (2 / δ) * (δ / 2) < ((n : ℝ) + 1) * (δ / 2) :=
      mul_lt_mul_of_pos_right h1 (half_pos hδpos)
    have h3 : (2 / δ) * (δ / 2) = 1 := by field_simp [hδpos.ne']
    linarith
  linarith

end DiscontinuousExample

/-- Riesz modulus inequality for sublinear monotone operators: if $E$ is an abelian group with a
lattice structure and a real scalar action, $F$ is a lattice-ordered abelian group with a real
scalar action, and $T : E \to F$ is sublinear and monotone, then $|T(f) - T(g)| \le T(|f - g|)$
for all $f, g \in E$. -/
theorem krein_abs_sub_le {E F : Type*} [AddCommGroup E] [Lattice E] [SMul ℝ E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [SMul ℝ F] {T : E → F}
    (hT : Subadditive.IsSublinearMap T) (hm : Monotone T) (f g : E) :
    |T f - T g| ≤ T |f - g| := by
  have h1 : T f - T g ≤ T |f - g| := by
    have hfg : T f ≤ T g + T (f - g) := by
      simpa only [add_sub_cancel] using hT.1 g (f - g)
    exact (sub_le_iff_le_add'.mpr hfg).trans (hm (le_abs_self (f - g)))
  have h2 : -(T f - T g) ≤ T |f - g| := by
    rw [neg_sub]
    have hgf : T g ≤ T f + T (g - f) := by
      simpa only [add_sub_cancel] using hT.1 f (g - f)
    have habs : g - f ≤ |f - g| := by
      rw [← abs_neg, neg_sub]
      exact le_abs_self (g - f)
    exact (sub_le_iff_le_add'.mpr hgf).trans (hm habs)
  exact sup_le h1 h2

/-- Operator-norm Lipschitz inequality for sublinear monotone operators: every sublinear and
monotone operator $T : E \to F$ from a real Banach lattice $E$ into a normed lattice-ordered real
vector space $F$ with solid norm satisfies $\|T(f) - T(g)\| \le \|T\| \|f - g\|$ for all
$f, g \in E$. -/
theorem krein_norm_sub_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F]
    {T : E → F} (hT : Subadditive.IsSublinearMap T) (hm : Monotone T) (f g : E) :
    ‖T f - T g‖ ≤ Subadditive.opNorm T * ‖f - g‖ :=
  (isSublinearOperator_iff_isSublinearMap.mpr hT).norm_sub_le_opNorm_mul_of_monotone hm f g

/-- Automatic Lipschitz continuity of sublinear monotone operators: every sublinear and monotone
operator $T : E \to F$ from a real Banach lattice $E$ into a normed lattice-ordered real vector
space $F$ with solid norm is globally $\|T\|$-Lipschitz continuous. -/
theorem krein_lipschitzWith {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F]
    {T : E → F} (hT : Subadditive.IsSublinearMap T) (hm : Monotone T) :
    LipschitzWith ⟨Subadditive.opNorm T, Subadditive.opNorm_nonneg T⟩ T :=
  (isSublinearOperator_iff_isSublinearMap.mpr hT).lipschitzWith_of_monotone hm

/-- Optimality of the Lipschitz constant in Krein's lemma: every nonnegative
Lipschitz constant $K \ge 0$ for a sublinear operator $T : E \to F$ (in particular, for any
sublinear monotone operator between a real Banach lattice and a normed Riesz space) satisfies
$\|T\| \le K$. -/
theorem krein_opNorm_le_of_lipschitz {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F]
    {T : E → F} (hT : Subadditive.IsSublinearMap T)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ f g : E, ‖T f - T g‖ ≤ K * ‖f - g‖) :
    Subadditive.opNorm T ≤ K :=
  (isSublinearOperator_iff_isSublinearMap.mpr hT).opNorm_le_of_lipschitz hK0 hK

/-- Every sublinear and monotone operator from a real Banach lattice into a real normed Riesz
space is automatically continuous. -/
theorem krein_continuous {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F]
    {T : E → F} (hT : Subadditive.IsSublinearMap T) (hm : Monotone T) : Continuous T :=
  (isSublinearOperator_iff_isSublinearMap.mpr hT).continuous_of_monotone hm

/-- Specialization of `krein_abs_sub_le` to operators $T : C(K, \mathbb{R}) \to C(X, \mathbb{R})$.
-/
theorem krein_abs_sub_le_continuousMap {K X : Type*} [TopologicalSpace K] [TopologicalSpace X]
    {T : C(K, ℝ) → C(X, ℝ)} (hT : Subadditive.IsSublinearMap T) (hm : Monotone T)
    (f g : C(K, ℝ)) : |T f - T g| ≤ T |f - g| := by
  have : IsOrderedAddMonoid C(X, ℝ) :=
    { add_le_add_left := fun _ _ h c x ↦ add_le_add_left (h x) (c x) }
  exact krein_abs_sub_le hT hm f g

/-- Operator-norm Lipschitz inequality for sublinear monotone operators
$T : C(K, \mathbb{R}) \to C(X, \mathbb{R})$ between spaces of continuous real-valued functions on
compact spaces $K$ and $X$: $\|T(f) - T(g)\| \le \|T\| \|f - g\|$ for all
$f, g \in C(K, \mathbb{R})$. -/
theorem krein_norm_sub_le_continuousMap {K X : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace X] [CompactSpace X] {T : C(K, ℝ) → C(X, ℝ)}
    (hT : Subadditive.IsSublinearMap T) (hm : Monotone T) (f g : C(K, ℝ)) :
    ‖T f - T g‖ ≤ Subadditive.opNorm T * ‖f - g‖ := by
  have : IsOrderedAddMonoid C(K, ℝ) :=
    { add_le_add_left := fun _ _ h c x ↦ add_le_add_left (h x) (c x) }
  have : IsOrderedAddMonoid C(X, ℝ) :=
    { add_le_add_left := fun _ _ h c x ↦ add_le_add_left (h x) (c x) }
  have : PosSMulMono ℝ C(K, ℝ) :=
    ⟨fun _ hc _ _ hfg s ↦ smul_le_smul_of_nonneg_left (hfg s) hc⟩
  have : HasSolidNorm C(K, ℝ) := ⟨fun a b h ↦
    (ContinuousMap.norm_le _ (norm_nonneg b)).mpr fun x ↦ by
      have hx : |a x| ≤ |b x| := h x
      simpa [Real.norm_eq_abs] using hx.trans (ContinuousMap.norm_coe_le_norm b x)⟩
  have : HasSolidNorm C(X, ℝ) := ⟨fun a b h ↦
    (ContinuousMap.norm_le _ (norm_nonneg b)).mpr fun x ↦ by
      have hx : |a x| ≤ |b x| := h x
      simpa [Real.norm_eq_abs] using hx.trans (ContinuousMap.norm_coe_le_norm b x)⟩
  exact krein_norm_sub_le hT hm f g

/-- Every sublinear monotone operator $T : C(K, \mathbb{R}) \to C(X, \mathbb{R})$ between spaces of
continuous real-valued functions on compact spaces $K$ and $X$ is globally $\|T\|$-Lipschitz
continuous. -/
theorem krein_lipschitzWith_continuousMap {K X : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace X] [CompactSpace X] {T : C(K, ℝ) → C(X, ℝ)}
    (hT : Subadditive.IsSublinearMap T) (hm : Monotone T) :
    LipschitzWith ⟨Subadditive.opNorm T, Subadditive.opNorm_nonneg T⟩ T := by
  have : IsOrderedAddMonoid C(K, ℝ) :=
    { add_le_add_left := fun _ _ h c x ↦ add_le_add_left (h x) (c x) }
  have : IsOrderedAddMonoid C(X, ℝ) :=
    { add_le_add_left := fun _ _ h c x ↦ add_le_add_left (h x) (c x) }
  have : PosSMulMono ℝ C(K, ℝ) :=
    ⟨fun _ hc _ _ hfg s ↦ smul_le_smul_of_nonneg_left (hfg s) hc⟩
  have : HasSolidNorm C(K, ℝ) := ⟨fun a b h ↦
    (ContinuousMap.norm_le _ (norm_nonneg b)).mpr fun x ↦ by
      have hx : |a x| ≤ |b x| := h x
      simpa [Real.norm_eq_abs] using hx.trans (ContinuousMap.norm_coe_le_norm b x)⟩
  have : HasSolidNorm C(X, ℝ) := ⟨fun a b h ↦
    (ContinuousMap.norm_le _ (norm_nonneg b)).mpr fun x ↦ by
      have hx : |a x| ≤ |b x| := h x
      simpa [Real.norm_eq_abs] using hx.trans (ContinuousMap.norm_coe_le_norm b x)⟩
  exact krein_lipschitzWith hT hm

/-- Automatic continuity of sublinear monotone operators $T : C(K, \mathbb{R}) \to C(X, \mathbb{R})$
on compact spaces $K$ and $X$. -/
theorem krein_continuous_continuousMap {K X : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace X] [CompactSpace X] {T : C(K, ℝ) → C(X, ℝ)}
    (hT : Subadditive.IsSublinearMap T) (hm : Monotone T) : Continuous T :=
  (krein_lipschitzWith_continuousMap hT hm).continuous

/-- Combined weak-nonlinearity and Krein modulus bound: for a weakly nonlinear monotone operator
$T : E \to F$ between lattice-ordered real vector spaces and any $\alpha \in \mathbb{R}$,
$|T(f) - \alpha T(1)| \le T(|f - \alpha \cdot 1|)$. -/
theorem IsWeaklyNonlinear.abs_apply_sub_smul_apply_one_le {E F : Type*} [AddCommGroup E]
    [Lattice E] [One E] [Module ℝ E] [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
    [Module ℝ F] {T : E → F} (hT : IsWeaklyNonlinear T) (hm : Monotone T) (f : E) (α : ℝ) :
    |T f - α • T 1| ≤ T |f - α • (1 : E)| := by
  rw [← hT.map_smul_one_real α]
  exact krein_abs_sub_le hT.isSublinearMap hm f (α • (1 : E))

end Section2Background

attribute [nolint defsWithUnderscore]
  Subadditive.IsPosHomogeneousMap Subadditive.IsSublinearMap Subadditive.opNorm
  Finsupp.instWithLpTopNormedAddCommGroup Finsupp.instWithLpTopNormedSpace
  IsTranslatable IsWeaklyNonlinear IsUnital IsStronglyTranslatable
  AreComonotone IsComonotonicAdditive endpointMaxFunctional

end Papers.arxiv_2302_04779
