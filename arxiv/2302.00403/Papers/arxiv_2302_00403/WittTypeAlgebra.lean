module

public import PaperLib.Algebra.Lie.WittAlgebra.WittType
public import Papers.arxiv_2302_00403.Preliminaries

/-!
# Witt-Type Lie Algebras, Mutations, and Transposed Poisson Structures

This module formalizes Section 2.1 of Kaygorodov and Khrypchenko, *Transposed Poisson structures
on generalized Witt algebras and Block Lie algebras* (`arXiv:2302.00403`), on Yu's class of
Witt-type Lie algebras $V(f)$ over a commutative ring $F$ associated to an abelian group $(A, +)$
and an additive map $f : A \to+ F$:

$$[e_a, e_b] = (f(b) - f(a)) e_{a+b}.$$

Using the canonical carrier `LieAlgebra.WittType f` and group algebra product `groupMul` from
`PaperLib.Algebra.Lie.WittAlgebra.WittType`, together with `LieAlgebra.mutationMul` from
`PaperLib.Algebra.TransposedPoisson.ExtensionMutation`, we recall Yu's Lie bracket criterion and
the commutativity/associativity of `groupMul`, prove that every mutation of `groupMul` defines a
transposed Poisson structure on `LieAlgebra.WittType f`, and completely classify all
$\frac{1}{2}$-derivations and transposed Poisson algebra structures on `LieAlgebra.WittType f` when
$f : A \to+ F$ is injective in characteristic zero.

## Main declarations

All declarations live in `Papers.arxiv_2302_00403.WittType`:

* `isLieBracket_wittTypeBracket_iff`, `isCommutativeMul_groupMul`, `isAssociativeMul_groupMul`:
  1-to-1 recalls of Yu's Lie bracket criterion and the commutativity and associativity of
  `LieAlgebra.WittType.groupMul`.
* `isDeltaDerivation_inv_two_groupMul_left`, `isTransposedPoissonMul_mutationMul_groupMul`:
  left multiplication by `groupMul w` is a `2⁻¹`-derivation, and every mutation
  `LieAlgebra.mutationMul groupMul w` defines a transposed Poisson structure on
  `LieAlgebra.WittType f`.
* `gradeCoeff`, `gradeCoeff_def`, `gradeCoeff_apply`, `mkHomogEnd`, `mkHomogEnd_def`,
  `mkHomogEnd_e`, `homogComponent`, `homogComponent_def`, `homogComponent_e`,
  `isDeltaDerivation_iff_e`, `isDeltaDerivation_iff_forall_homogComponent`,
  `isDeltaDerivation_inv_two_iff_coeff`:
  homogeneous decomposition of linear endomorphisms and $\delta$-derivations on
  `LieAlgebra.WittType f`.
* `isAddTorsionFree_of_injective`, `infinite_of_injective`,
  `eq_constant_of_isDeltaDerivation_inv_two_homog`,
  `eq_groupMul_apply_zero_of_isDeltaDerivation`,
  `deltaDerivationSubmodule_inv_two_eq_range_groupMul`,
  `eq_mutationMul_apply_zero_of_isTransposedPoissonMul`,
  `eq_apply_e_zero_of_eq_mutationMul_groupMul`,
  `isTransposedPoissonMul_iff_exists_mutationMul`,
  `isTransposedPoissonMul_iff_existsUnique_mutationMul`,
  `isTransposedPoissonAlgebra_iff_exists_ne_zero_mutationMul`:
  complete classification of $\frac{1}{2}$-derivations and transposed Poisson algebra structures on
  `LieAlgebra.WittType f` for injective additive `f` in characteristic zero.
* `isTransposedPoissonAlgebra_mutationMul_e_zero_rat`,
  `isTransposedPoissonAlgebra_mutationMul_e_one_rat`:
  concrete non-vacuity checks on the classical rational Witt algebra (`A = ℤ`, `F = ℚ`,
  `f = Int.castAddHom ℚ`).

## Source correspondence

From `main.tex`:
*  and Yu's Lie bracket criterion:
  `isLieBracket_wittTypeBracket_iff`, `isCommutativeMul_groupMul`, `isAssociativeMul_groupMul`.
* Classification of $\frac{1}{2}$-derivations and transposed Poisson structures on $V(f)$ (cited
  from `[kk23]` for ):
  `isDeltaDerivation_inv_two_groupMul_left`, `isTransposedPoissonMul_mutationMul_groupMul`,
  `eq_constant_of_isDeltaDerivation_inv_two_homog`,
  `eq_groupMul_apply_zero_of_isDeltaDerivation`,
  `deltaDerivationSubmodule_inv_two_eq_range_groupMul`,
  `isTransposedPoissonMul_iff_exists_mutationMul`,
  `isTransposedPoissonAlgebra_iff_exists_ne_zero_mutationMul`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2302_00403

namespace WittType

open LieAlgebra LieAlgebra.WittType Prelim

/-! ### 1. Recalls on Yu's Criterion and the Group Algebra Product -/

section Recalls

/-- Yu's Lie bracket criterion (`1`-to-`1` recall of
`LieAlgebra.WittType.isLieBracket_wittTypeBracket_iff`). -/
theorem isLieBracket_wittTypeBracket_iff {F A : Type*} [CommRing F] [AddCommMonoid A]
    (f : A → F) (hf0 : f 0 = 0) :
    ((∀ x : AddMonoidAlgebra F A, wittTypeBracket f x x = 0) ∧
      (∀ x y z : AddMonoidAlgebra F A,
        wittTypeBracket f x (wittTypeBracket f y z) +
          wittTypeBracket f y (wittTypeBracket f z x) +
          wittTypeBracket f z (wittTypeBracket f x y) = 0)) ↔
      ∀ a b : A, (f (a + b) - f a - f b) * (f a - f b) = 0 :=
  LieAlgebra.WittType.isLieBracket_wittTypeBracket_iff f hf0

/-- `LieAlgebra.WittType.groupMul` is commutative (`1`-to-`1` recall of
`LieAlgebra.WittType.groupMul_comm`). -/
theorem isCommutativeMul_groupMul {F A : Type*} [CommRing F] [AddCommGroup A] {f : A →+ F} :
    ∀ x y : LieAlgebra.WittType f, groupMul x y = groupMul y x :=
  LieAlgebra.WittType.groupMul_comm

/-- `LieAlgebra.WittType.groupMul` is associative (`1`-to-`1` recall of
`LieAlgebra.WittType.groupMul_assoc`). -/
theorem isAssociativeMul_groupMul {F A : Type*} [CommRing F] [AddCommGroup A] {f : A →+ F} :
    ∀ x y z : LieAlgebra.WittType f,
      groupMul (groupMul x y) z = groupMul x (groupMul y z) :=
  LieAlgebra.WittType.groupMul_assoc

end Recalls

/-! ### 2. Transposed Poisson Mutations and Half-Derivations on `LieAlgebra.WittType f` -/

section GroupMul

variable {F A : Type*} [CommRing F] [AddCommGroup A] {f : A →+ F}

private lemma two_smul_groupMul_lie (w x y : LieAlgebra.WittType f) :
    (2 : F) • groupMul w ⁅x, y⁆ = ⁅groupMul w x, y⁆ + ⁅x, groupMul w y⁆ := by
  have hxy : ∀ a b : A, ∀ w' : LieAlgebra.WittType f,
      (2 : F) • groupMul w' ⁅(e a : LieAlgebra.WittType f), e b⁆ =
        ⁅groupMul w' (e a), e b⁆ + ⁅(e a : LieAlgebra.WittType f), groupMul w' (e b)⁆ := by
    intro a b
    let Lmap : LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f :=
      { toFun := fun w' ↦ (2 : F) • groupMul w' ⁅(e a : LieAlgebra.WittType f), e b⁆
        map_add' := fun w₁ w₂ ↦ by simp [smul_add]
        map_smul' := fun r w₁ ↦ by
          simp only [map_smul, RingHom.id_apply]
          exact smul_comm (2 : F) r _ }
    let Rmap : LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f :=
      { toFun := fun w' ↦
          ⁅groupMul w' (e a), (e b : LieAlgebra.WittType f)⁆ +
            ⁅(e a : LieAlgebra.WittType f), groupMul w' (e b)⁆
        map_add' := fun w₁ w₂ ↦ by simp [add_lie, lie_add]; abel
        map_smul' := fun r w₁ ↦ by simp [smul_lie, lie_smul, smul_add] }
    exact fun w' ↦ DFunLike.congr_fun (linearMap_ext_e (φ₁ := Lmap) (φ₂ := Rmap) fun c ↦ by
      simp only [Lmap, Rmap, LinearMap.coe_mk, AddHom.coe_mk, lie_e_e, map_smul, groupMul_e_e,
        map_add, smul_smul]
      have h1 : c + (a + b) = c + a + b := by abel
      have h2 : a + (c + b) = c + a + b := by abel
      rw [h1, h2, ← add_smul]
      congr 1
      ring) w'
  have hy : ∀ b : A, ∀ x' : LieAlgebra.WittType f,
      (2 : F) • groupMul w ⁅x', (e b : LieAlgebra.WittType f)⁆ =
        ⁅groupMul w x', e b⁆ + ⁅x', groupMul w (e b)⁆ := by
    intro b
    let Lmap : LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f :=
      { toFun := fun x' ↦ (2 : F) • groupMul w ⁅x', (e b : LieAlgebra.WittType f)⁆
        map_add' := fun x₁ x₂ ↦ by simp [add_lie, smul_add]
        map_smul' := fun r x₁ ↦ by
          simp only [smul_lie, map_smul, RingHom.id_apply]
          exact smul_comm (2 : F) r _ }
    let Rmap : LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f :=
      { toFun := fun x' ↦
          ⁅groupMul w x', (e b : LieAlgebra.WittType f)⁆ + ⁅x', groupMul w (e b)⁆
        map_add' := fun x₁ x₂ ↦ by simp [add_lie]; abel
        map_smul' := fun r x₁ ↦ by simp [smul_lie, smul_add] }
    exact fun x' ↦ DFunLike.congr_fun
      (linearMap_ext_e (φ₁ := Lmap) (φ₂ := Rmap) fun a ↦ hxy a b w) x'
  let Lmap₂ : LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f :=
    { toFun := fun y' ↦ (2 : F) • groupMul w ⁅x, y'⁆
      map_add' := fun y₁ y₂ ↦ by simp [lie_add, smul_add]
      map_smul' := fun r y₁ ↦ by
        simp only [lie_smul, map_smul, RingHom.id_apply]
        exact smul_comm (2 : F) r _ }
  let Rmap₂ : LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f :=
    { toFun := fun y' ↦ ⁅groupMul w x, y'⁆ + ⁅x, groupMul w y'⁆
      map_add' := fun y₁ y₂ ↦ by simp [lie_add]; abel
      map_smul' := fun r y₁ ↦ by simp [lie_smul, smul_add] }
  exact DFunLike.congr_fun (linearMap_ext_e (φ₁ := Lmap₂) (φ₂ := Rmap₂) fun b ↦ hy b x) y

/-- For every `w : LieAlgebra.WittType f` (over any commutative ring `F`),
`LieAlgebra.mutationMul groupMul w` is a transposed Poisson algebra structure on
`LieAlgebra.WittType f`. -/
theorem isTransposedPoissonMul_mutationMul_groupMul (w : LieAlgebra.WittType f) :
    IsTransposedPoissonMul (mutationMul groupMul w) := by
  rw [isTransposedPoissonMul_iff_two_smul]
  refine ⟨isCommutative_mutationMul isCommutativeMul_groupMul isAssociativeMul_groupMul w,
    isAssociative_mutationMul isAssociativeMul_groupMul w, ?_⟩
  intro x y z
  have hrew : ∀ t : LieAlgebra.WittType f,
      mutationMul groupMul w z t = groupMul (groupMul w z) t := fun t ↦ by
    rw [mutationMul_apply, ← isAssociativeMul_groupMul z w t, isCommutativeMul_groupMul z w]
  rw [hrew ⁅x, y⁆, hrew x, hrew y]
  exact two_smul_groupMul_lie (groupMul w z) x y

end GroupMul

section GroupMulField

/-- Over a field `F` with `(2 : F) ≠ 0`, left multiplication `groupMul w` is a `2⁻¹`-derivation
of `LieAlgebra.WittType f` for every `w : LieAlgebra.WittType f`. -/
theorem isDeltaDerivation_inv_two_groupMul_left {F A : Type*} [Field F] [AddCommGroup A]
    {f : A →+ F} (h2 : (2 : F) ≠ 0) (w : LieAlgebra.WittType f) :
    IsDeltaDerivation ((2 : F)⁻¹) (groupMul w) :=
  (isDeltaDerivation_inv_two_iff_two_smul h2).mpr (two_smul_groupMul_lie w)

end GroupMulField

/-! ### 3. Homogeneous Decomposition and Classification on `LieAlgebra.WittType f` -/

section HomogeneousDelta

variable {F A : Type*} [CommRing F] [AddCommGroup A] {f : A →+ F}

/-- The degree-`a` coefficient `(toFinsuppEquiv (φ (e b))) (a + b)` of an `F`-linear
endomorphism `φ` of `LieAlgebra.WittType f`. -/
noncomputable def gradeCoeff (φ : LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f)
    (a b : A) : F :=
  toFinsuppEquiv (φ (e b)) (a + b)

/-- Definitional unfolding of `gradeCoeff`. -/
theorem gradeCoeff_def (φ : LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f) (a b : A) :
    gradeCoeff φ a b = toFinsuppEquiv (φ (e b)) (a + b) := by
  rw [gradeCoeff]

/-- Pointwise evaluation of `gradeCoeff`. -/
@[simp, grind =]
theorem gradeCoeff_apply (φ : LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f) (a b : A) :
    gradeCoeff φ a b = toFinsuppEquiv (φ (e b)) (a + b) := by
  rw [gradeCoeff]

/-- Construct the degree-`a` homogeneous linear endomorphism of `LieAlgebra.WittType f` sending
`e b` to `d b • e (a + b)`. -/
noncomputable def mkHomogEnd (a : A) (d : A → F) :
    LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f :=
  (basis : Module.Basis A F (LieAlgebra.WittType f)).constr F fun b ↦ d b • e (a + b)

/-- Definitional unfolding of `mkHomogEnd`. -/
theorem mkHomogEnd_def (a : A) (d : A → F) :
    (mkHomogEnd a d : LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f) =
      (basis : Module.Basis A F (LieAlgebra.WittType f)).constr F fun b ↦ d b • e (a + b) := by
  rw [mkHomogEnd]

/-- Evaluation of `mkHomogEnd` on basis elements `e b`. -/
@[simp, grind =]
theorem mkHomogEnd_e (a : A) (d : A → F) (b : A) :
    (mkHomogEnd a d : LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f) (e b) =
      d b • e (a + b) := by
  rw [mkHomogEnd_def, ← basis_apply b, Module.Basis.constr_basis]

/-- The degree-`a` homogeneous component of a linear endomorphism `φ` of
`LieAlgebra.WittType f`. -/
noncomputable def homogComponent (φ : LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f)
    (a : A) : LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f :=
  mkHomogEnd a (gradeCoeff φ a)

/-- Definitional unfolding of `homogComponent`. -/
theorem homogComponent_def (φ : LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f) (a : A) :
    homogComponent φ a = mkHomogEnd a (gradeCoeff φ a) := by
  rw [homogComponent]

/-- Evaluation of `homogComponent` on basis elements `e b`. -/
@[simp, grind =]
theorem homogComponent_e (φ : LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f) (a b : A) :
    homogComponent φ a (e b) = gradeCoeff φ a b • e (a + b) := by
  rw [homogComponent_def, mkHomogEnd_e]

private lemma toFinsuppEquiv_lie_e_right_add (x : LieAlgebra.WittType f) (a b : A) :
    toFinsuppEquiv ⁅x, (e b : LieAlgebra.WittType f)⁆ (a + b) =
      toFinsuppEquiv x a * (f b - f a) := by
  classical
  let lhs : LieAlgebra.WittType f →ₗ[F] F :=
    { toFun := fun y ↦ toFinsuppEquiv ⁅y, (e b : LieAlgebra.WittType f)⁆ (a + b)
      map_add' := fun y₁ y₂ ↦ by simp [add_lie]
      map_smul' := fun r y ↦ by simp [smul_lie] }
  let rhs : LieAlgebra.WittType f →ₗ[F] F :=
    { toFun := fun y ↦ toFinsuppEquiv y a * (f b - f a)
      map_add' := fun y₁ y₂ ↦ by simp [add_mul]
      map_smul' := fun r y ↦ by simp [mul_assoc] }
  change lhs x = rhs x
  have heq : lhs = rhs := linearMap_ext_e fun c ↦ by
    simp only [lhs, rhs, LinearMap.coe_mk, AddHom.coe_mk, lie_e_e, map_smul,
      toFinsuppEquiv_e, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hca : c = a
    · subst hca; simp
    · have hcab : c + b ≠ a + b := fun h ↦ hca (add_right_cancel h)
      rw [Finsupp.single_eq_of_ne (Ne.symm hca), Finsupp.single_eq_of_ne (Ne.symm hcab)]
      simp
  exact DFunLike.congr_fun heq x

private lemma toFinsuppEquiv_groupMul_e_right_add (x : LieAlgebra.WittType f) (a b : A) :
    toFinsuppEquiv (groupMul x (e b : LieAlgebra.WittType f)) (a + b) =
      toFinsuppEquiv x a := by
  classical
  let lhs : LieAlgebra.WittType f →ₗ[F] F :=
    { toFun := fun y ↦ toFinsuppEquiv (groupMul y (e b : LieAlgebra.WittType f)) (a + b)
      map_add' := fun y₁ y₂ ↦ by simp
      map_smul' := fun r y ↦ by simp }
  let rhs : LieAlgebra.WittType f →ₗ[F] F :=
    { toFun := fun y ↦ toFinsuppEquiv y a
      map_add' := fun y₁ y₂ ↦ by simp
      map_smul' := fun r y ↦ by simp }
  change lhs x = rhs x
  have heq : lhs = rhs := linearMap_ext_e fun c ↦ by
    simp only [lhs, rhs, LinearMap.coe_mk, AddHom.coe_mk, groupMul_e_e, toFinsuppEquiv_e]
    by_cases hca : c = a
    · subst hca; simp
    · have hcab : c + b ≠ a + b := fun h ↦ hca (add_right_cancel h)
      rw [Finsupp.single_eq_of_ne (Ne.symm hca), Finsupp.single_eq_of_ne (Ne.symm hcab)]
  exact DFunLike.congr_fun heq x

/-- An `F`-linear endomorphism `φ` of `LieAlgebra.WittType f` is a `δ`-derivation iff the
`δ`-derivation identity holds on all pairs of basis vectors `(e x, e y)`. -/
theorem isDeltaDerivation_iff_e {δ : F}
    {φ : LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f} :
    IsDeltaDerivation δ φ ↔
      ∀ x y : A,
        φ ⁅(e x : LieAlgebra.WittType f), e y⁆ =
          δ • (⁅φ (e x), e y⁆ + ⁅(e x : LieAlgebra.WittType f), φ (e y)⁆) := by
  rw [isDeltaDerivation_iff]
  refine ⟨fun h x y ↦ h (e x) (e y), fun h p q ↦ ?_⟩
  have hq : ∀ y : A, ∀ p' : LieAlgebra.WittType f,
      φ ⁅p', (e y : LieAlgebra.WittType f)⁆ =
        δ • (⁅φ p', (e y : LieAlgebra.WittType f)⁆ + ⁅p', φ (e y)⁆) := by
    intro y
    let Lmap : LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f :=
      { toFun := fun p' ↦ φ ⁅p', (e y : LieAlgebra.WittType f)⁆
        map_add' := fun p₁ p₂ ↦ by simp [add_lie]
        map_smul' := fun r p₁ ↦ by simp [smul_lie] }
    let Rmap : LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f :=
      { toFun := fun p' ↦ δ • (⁅φ p', (e y : LieAlgebra.WittType f)⁆ + ⁅p', φ (e y)⁆)
        map_add' := fun p₁ p₂ ↦ by simp [add_lie, smul_add]; abel
        map_smul' := fun r p₁ ↦ by
          simp only [map_smul, smul_lie, ← smul_add, smul_comm δ r, RingHom.id_apply] }
    exact fun p' ↦ DFunLike.congr_fun
      (linearMap_ext_e (φ₁ := Lmap) (φ₂ := Rmap) fun x ↦ h x y) p'
  let Lmap₂ : LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f :=
    { toFun := fun q' ↦ φ ⁅p, q'⁆
      map_add' := fun q₁ q₂ ↦ by simp [lie_add]
      map_smul' := fun r q₁ ↦ by simp [lie_smul] }
  let Rmap₂ : LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f :=
    { toFun := fun q' ↦ δ • (⁅φ p, q'⁆ + ⁅p, φ q'⁆)
      map_add' := fun q₁ q₂ ↦ by simp [lie_add, smul_add]; abel
      map_smul' := fun r q₁ ↦ by
        simp only [map_smul, lie_smul, ← smul_add, smul_comm δ r, RingHom.id_apply] }
  exact DFunLike.congr_fun (linearMap_ext_e (φ₁ := Lmap₂) (φ₂ := Rmap₂) fun y ↦ hq y p) q

private lemma toFinsuppEquiv_homog_match
    (φ : LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f) (a x y : A) :
    toFinsuppEquiv (φ ⁅(e x : LieAlgebra.WittType f), e y⁆) (a + x + y) =
      toFinsuppEquiv (homogComponent φ a ⁅(e x : LieAlgebra.WittType f), e y⁆)
        (a + x + y) ∧
    toFinsuppEquiv
        (⁅φ (e x), (e y : LieAlgebra.WittType f)⁆ +
          ⁅(e x : LieAlgebra.WittType f), φ (e y)⁆) (a + x + y) =
      toFinsuppEquiv
        (⁅homogComponent φ a (e x), (e y : LieAlgebra.WittType f)⁆ +
          ⁅(e x : LieAlgebra.WittType f), homogComponent φ a (e y)⁆) (a + x + y) := by
  classical
  have hgrade : ∀ b : A, gradeCoeff (homogComponent φ a) a b = gradeCoeff φ a b := fun b ↦ by
    simp [gradeCoeff]
  have hL : ∀ ψ : LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f,
      toFinsuppEquiv (ψ ⁅(e x : LieAlgebra.WittType f), e y⁆) (a + x + y) =
        (f y - f x) * gradeCoeff ψ a (x + y) := fun ψ ↦ by
    have hadd : a + (x + y) = a + x + y := (add_assoc a x y).symm
    simp [hadd]
  have hR1 : ∀ ψ : LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f,
      toFinsuppEquiv ⁅ψ (e x), (e y : LieAlgebra.WittType f)⁆ (a + x + y) =
        gradeCoeff ψ a x * (f y - f (a + x)) := fun ψ ↦ by
    simpa [gradeCoeff] using toFinsuppEquiv_lie_e_right_add (ψ (e x)) (a + x) y
  have hR2 : ∀ ψ : LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f,
      toFinsuppEquiv ⁅(e x : LieAlgebra.WittType f), ψ (e y)⁆ (a + x + y) =
        -(gradeCoeff ψ a y * (f x - f (a + y))) := fun ψ ↦ by
    have hcomm : a + y + x = a + x + y := by abel
    rw [← lie_skew, map_neg, Finsupp.coe_neg, Pi.neg_apply, ← hcomm,
      toFinsuppEquiv_lie_e_right_add (ψ (e y)) (a + y) x, gradeCoeff_apply]
  refine ⟨by rw [hL φ, hL (homogComponent φ a), hgrade (x + y)], ?_⟩
  simp only [map_add, Finsupp.coe_add, Pi.add_apply, hR1, hR2, hgrade x, hgrade y]

/-- An `F`-linear endomorphism `φ` of `LieAlgebra.WittType f` is a `δ`-derivation iff every
homogeneous component `homogComponent φ a` (`a : A`) is a `δ`-derivation. -/
theorem isDeltaDerivation_iff_forall_homogComponent {δ : F}
    {φ : LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f} :
    IsDeltaDerivation δ φ ↔
      ∀ a : A, IsDeltaDerivation δ (homogComponent φ a) := by
  classical
  simp_rw [isDeltaDerivation_iff_e]
  constructor
  · intro hφ a x y
    apply ext_coeff
    intro c
    by_cases hc : c = a + x + y
    · subst hc
      obtain ⟨hL, hR⟩ := toFinsuppEquiv_homog_match φ a x y
      have hRc : toFinsuppEquiv
            (δ • (⁅φ (e x), (e y : LieAlgebra.WittType f)⁆ +
              ⁅(e x : LieAlgebra.WittType f), φ (e y)⁆)) (a + x + y) =
          toFinsuppEquiv
            (δ • (⁅homogComponent φ a (e x), (e y : LieAlgebra.WittType f)⁆ +
              ⁅(e x : LieAlgebra.WittType f), homogComponent φ a (e y)⁆)) (a + x + y) := by
        simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hR]
      rw [← hL, ← hRc, hφ x y]
    · have hadd : a + (x + y) ≠ c := by rw [← add_assoc]; exact Ne.symm hc
      have h1 : a + x + y ≠ c := Ne.symm hc
      have h2 : x + (a + y) ≠ c := fun h ↦ hc (by rw [← h]; abel)
      simp only [lie_e_e, homogComponent_e, map_smul, smul_lie, lie_smul, map_add,
        toFinsuppEquiv_e, Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul]
      rw [Finsupp.single_eq_of_ne hadd.symm, Finsupp.single_eq_of_ne h1.symm,
        Finsupp.single_eq_of_ne h2.symm]
      simp
  · intro hφ x y
    apply ext_coeff
    intro c
    obtain ⟨hL, hR⟩ := toFinsuppEquiv_homog_match φ (c - x - y) x y
    have hc : c - x - y + x + y = c := by abel
    rw [hc] at hL hR
    have hRc : toFinsuppEquiv
          (δ • (⁅φ (e x), (e y : LieAlgebra.WittType f)⁆ +
            ⁅(e x : LieAlgebra.WittType f), φ (e y)⁆)) c =
        toFinsuppEquiv
          (δ • (⁅homogComponent φ (c - x - y) (e x), (e y : LieAlgebra.WittType f)⁆ +
            ⁅(e x : LieAlgebra.WittType f), homogComponent φ (c - x - y) (e y)⁆)) c := by
      simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hR]
    rw [hL, hRc, hφ (c - x - y) x y]

end HomogeneousDelta

section HalfDerivationField

/-- Homogeneous $\frac{1}{2}$-derivation criterion on `LieAlgebra.WittType f`: over a field `F`
with `2 ≠ 0`, a degree-`a` homogeneous linear map `φ` satisfying `φ (e b) = d b • e (a + b)` is
a `2⁻¹`-derivation if and only if for all `x, y : A`,
`2 * (f y - f x) * d (x + y) = (f y - f (a + x)) * d x + (f (a + y) - f x) * d y`. -/
theorem isDeltaDerivation_inv_two_iff_coeff {F A : Type*} [Field F] [AddCommGroup A]
    (h2 : (2 : F) ≠ 0) {f : A →+ F} {a : A}
    {φ : LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f} {d : A → F}
    (hφ : ∀ b : A, φ (e b) = d b • e (a + b)) :
    IsDeltaDerivation ((2 : F)⁻¹) φ ↔
      ∀ x y : A, 2 * (f y - f x) * d (x + y) =
        (f y - f (a + x)) * d x + (f (a + y) - f x) * d y := by
  rw [isDeltaDerivation_iff_e]
  refine forall₂_congr fun x y ↦ ?_
  have hxy : x + (a + y) = a + x + y := by abel
  have hassoc : a + (x + y) = a + x + y := (add_assoc a x y).symm
  have hlhs : φ ⁅(e x : LieAlgebra.WittType f), (e y : LieAlgebra.WittType f)⁆ =
      ((f y - f x) * d (x + y)) • e (a + x + y) := by
    rw [lie_e_e, map_smul, hφ (x + y), smul_smul, hassoc]
  have hrhs :
      (2 : F)⁻¹ • (⁅φ (e x), (e y : LieAlgebra.WittType f)⁆ +
        ⁅(e x : LieAlgebra.WittType f), φ (e y)⁆) =
      ((2 : F)⁻¹ * ((f y - f (a + x)) * d x + (f (a + y) - f x) * d y)) • e (a + x + y) := by
    rw [hφ x, hφ y, smul_lie, lie_smul, lie_e_e, lie_e_e, hxy, smul_smul, smul_smul,
      ← add_smul, smul_smul, mul_comm (d x), mul_comm (d y)]
  rw [hlhs, hrhs]
  constructor
  · intro heq
    have hcoeff := congrArg (fun z : LieAlgebra.WittType f ↦ toFinsuppEquiv z (a + x + y)) heq
    simp only [map_smul, toFinsuppEquiv_e, Finsupp.coe_smul, Pi.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one] at hcoeff
    calc 2 * (f y - f x) * d (x + y)
        = 2 * ((f y - f x) * d (x + y)) := by ring
      _ = 2 * ((2 : F)⁻¹ * ((f y - f (a + x)) * d x + (f (a + y) - f x) * d y)) := by
          rw [hcoeff]
      _ = (f y - f (a + x)) * d x + (f (a + y) - f x) * d y := by
          rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  · intro heq
    congr 1
    calc (f y - f x) * d (x + y)
        = (2 : F)⁻¹ * 2 * ((f y - f x) * d (x + y)) := by rw [inv_mul_cancel₀ h2, one_mul]
      _ = (2 : F)⁻¹ * (2 * (f y - f x) * d (x + y)) := by ring
      _ = (2 : F)⁻¹ * ((f y - f (a + x)) * d x + (f (a + y) - f x) * d y) := by rw [heq]

end HalfDerivationField

section Classification

/-- If `f : A →+ F` is injective into a characteristic-zero integral domain `F`, then `A` is
torsion-free (`IsAddTorsionFree A`). -/
theorem isAddTorsionFree_of_injective {F A : Type*} [CommRing F] [IsDomain F] [CharZero F]
    [AddCommGroup A] {f : A →+ F} (hf : Function.Injective f) : IsAddTorsionFree A where
  eq_of_nsmul_eq_nsmul_of_addCommute n hn a b _ h := by
    have hf_eq : f (n • a) = f (n • b) := congrArg f h
    simp only [map_nsmul, nsmul_eq_mul] at hf_eq
    exact hf (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn) hf_eq)

/-- If `A` is nontrivial and admits an injective additive map `f : A →+ F` into a
characteristic-zero integral domain `F`, then `A` is infinite. -/
theorem infinite_of_injective {F A : Type*} [CommRing F] [IsDomain F] [CharZero F]
    [AddCommGroup A] [Nontrivial A] {f : A →+ F} (hf : Function.Injective f) : Infinite A :=
  let _inst : IsAddTorsionFree A := isAddTorsionFree_of_injective hf
  let ⟨_, ha⟩ := exists_ne (0 : A)
  Infinite.of_injective _ (IsAddTorsionFree.nsmul_left_injective ha)

/-- For an injective additive map `f : A →+ F` in characteristic zero, any homogeneous degree-`a`
`2⁻¹`-derivation `φ` (`φ (e b) = d b • e (a + b)`) has constant coefficients `d b = d 0`. -/
theorem eq_constant_of_isDeltaDerivation_inv_two_homog {F A : Type*} [Field F] [CharZero F]
    [AddCommGroup A] {f : A →+ F} (hf : Function.Injective f) {a : A}
    {φ : LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f} {d : A → F}
    (hφ : ∀ b : A, φ (e b) = d b • e (a + b))
    (hΔ : IsDeltaDerivation ((2 : F)⁻¹) φ) : ∀ b : A, d b = d 0 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hc := (isDeltaDerivation_inv_two_iff_coeff h2 hφ).mp hΔ
  have hne : ∀ x : A, x ≠ a → d x = d 0 := by
    intro x hx
    have h0 := hc x 0
    simp only [map_zero, add_zero, map_add] at h0
    have hmul : (f a - f x) * (d x - d 0) = 0 := by
      calc (f a - f x) * (d x - d 0)
          = 2 * (0 - f x) * d x - ((0 - (f a + f x)) * d x + (f a - f x) * d 0) := by ring
        _ = 0 := by rw [h0, sub_self]
    have hsub : f a - f x ≠ 0 := sub_ne_zero.mpr (hf.ne hx.symm)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hsub)
  intro b
  rcases eq_or_ne b a with rfl | hb
  · by_cases ha : b = 0
    · subst ha; rfl
    · have hna : -b ≠ b := by
        intro hneg
        have hfb : f (-b) = f b := congrArg f hneg
        rw [map_neg] at hfb
        have hfb0 : f b ≠ 0 := by simpa only [map_zero] using hf.ne ha
        have htwo : (2 : F) * f b = 0 := by
          calc (2 : F) * f b = f b + f b := two_mul (f b)
            _ = -f b + f b := by rw [hfb]
            _ = 0 := neg_add_cancel (f b)
        exact h2 ((mul_eq_zero.mp htwo).resolve_right hfb0)
      have hda : b + b ≠ b := fun hadd ↦ ha (add_eq_right.mp hadd)
      have hd1 : d (-b) = d 0 := hne (-b) hna
      have hd2 : d (b + b) = d 0 := hne (b + b) hda
      have hsp := hc (-b) (b + b)
      have hs1 : -b + (b + b) = b := by abel
      have hs2 : b + -b = 0 := add_neg_cancel b
      rw [hs1, hs2, hd1, hd2] at hsp
      simp only [map_add, map_neg, map_zero] at hsp
      have hmul : (6 : F) * f b * (d b - d 0) = 0 := by
        calc (6 : F) * f b * (d b - d 0)
            = 2 * (f b + f b - -f b) * d b -
                ((f b + f b - 0) * d 0 + (f b + (f b + f b) - -f b) * d 0) := by ring
          _ = 0 := by rw [hsp, sub_self]
      have h6 : (6 : F) ≠ 0 := by norm_num
      have hfb0 : f b ≠ 0 := by simpa only [map_zero] using hf.ne ha
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero h6 hfb0))
  · exact hne b hb

/-- In characteristic zero with injective additive `f : A →+ F`, every `2⁻¹`-derivation `φ` of
`LieAlgebra.WittType f` equals left group-algebra multiplication by `φ (e 0)`. -/
theorem eq_groupMul_apply_zero_of_isDeltaDerivation {F A : Type*} [Field F] [CharZero F]
    [AddCommGroup A] {f : A →+ F} (hf : Function.Injective f)
    {φ : LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f}
    (hφ : IsDeltaDerivation ((2 : F)⁻¹) φ) (x : LieAlgebra.WittType f) :
    φ x = groupMul (φ (e 0)) x := by
  have hcomp := isDeltaDerivation_iff_forall_homogComponent.mp hφ
  have hlin : φ = groupMul (φ (e 0)) := linearMap_ext_e fun b ↦ by
    apply ext_coeff
    intro c
    have hconst := eq_constant_of_isDeltaDerivation_inv_two_homog hf
      (homogComponent_e φ (c - b)) (hcomp (c - b)) b
    have hlhs : toFinsuppEquiv (φ (e b)) c = gradeCoeff φ (c - b) b := by
      simp [gradeCoeff]
    have hrhs : toFinsuppEquiv (groupMul (φ (e 0)) (e b)) c = gradeCoeff φ (c - b) 0 := by
      have hmul := toFinsuppEquiv_groupMul_e_right_add (φ (e 0)) (c - b) b
      rw [sub_add_cancel] at hmul
      rw [hmul, gradeCoeff_apply, add_zero]
    rw [hlhs, hrhs, hconst]
  exact DFunLike.congr_fun hlin x

/-- In characteristic zero with injective additive `f : A →+ F`, the submodule of
`2⁻¹`-derivations of `LieAlgebra.WittType f` equals the range of left group-algebra
multiplication. -/
theorem deltaDerivationSubmodule_inv_two_eq_range_groupMul {F A : Type*} [Field F] [CharZero F]
    [AddCommGroup A] {f : A →+ F} (hf : Function.Injective f) :
    deltaDerivationSubmodule F (LieAlgebra.WittType f) ((2 : F)⁻¹) =
      LinearMap.range
        (groupMul : LieAlgebra.WittType f →ₗ[F] Module.End F (LieAlgebra.WittType f)) := by
  refine le_antisymm ?_ ?_
  · intro φ hφ
    rw [mem_deltaDerivationSubmodule_iff] at hφ
    exact ⟨φ (e 0),
      LinearMap.ext fun x ↦ (eq_groupMul_apply_zero_of_isDeltaDerivation hf hφ x).symm⟩
  · rintro φ ⟨w, rfl⟩
    rw [mem_deltaDerivationSubmodule_iff]
    exact isDeltaDerivation_inv_two_groupMul_left two_ne_zero w

/-- Every transposed Poisson multiplication `mul` on `LieAlgebra.WittType f` (for injective
additive `f` in characteristic zero) is the mutation of `groupMul` by `mul (e 0) (e 0)`. -/
theorem eq_mutationMul_apply_zero_of_isTransposedPoissonMul {F A : Type*} [Field F] [CharZero F]
    [AddCommGroup A] {f : A →+ F} (hf : Function.Injective f)
    {mul : LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f}
    (hmul : IsTransposedPoissonMul mul) :
    mul = mutationMul groupMul (mul (e 0) (e 0)) := by
  have htp := (isTransposedPoissonMul_iff_forall_isDeltaDerivation two_ne_zero).mp hmul
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  calc mul x y = groupMul (mul x (e 0)) y :=
        eq_groupMul_apply_zero_of_isDeltaDerivation hf (htp.2.2 x) y
    _ = groupMul (mul (e 0) x) y := by rw [htp.1 x (e 0)]
    _ = groupMul (groupMul (mul (e 0) (e 0)) x) y := by
        rw [eq_groupMul_apply_zero_of_isDeltaDerivation hf (htp.2.2 (e 0)) x]
    _ = groupMul x (groupMul (mul (e 0) (e 0)) y) := by
        rw [isCommutativeMul_groupMul (mul (e 0) (e 0)) x,
          isAssociativeMul_groupMul x (mul (e 0) (e 0)) y]
    _ = mutationMul groupMul (mul (e 0) (e 0)) x y := rfl

/-- Uniqueness of the mutation parameter: if `mul = mutationMul groupMul w`, then
`w = mul (e 0) (e 0)`. -/
theorem eq_apply_e_zero_of_eq_mutationMul_groupMul {F A : Type*} [CommRing F] [AddCommGroup A]
    {f : A →+ F}
    {mul : LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f}
    {w : LieAlgebra.WittType f} (h : mul = mutationMul groupMul w) :
    w = mul (e 0) (e 0) := by
  subst h
  simp

/-- Complete classification of transposed Poisson multiplication structures on
`LieAlgebra.WittType f` (for injective additive `f` in characteristic zero): `mul` is a transposed
Poisson multiplication if and only if `mul = mutationMul groupMul w` for some
`w : LieAlgebra.WittType f`. -/
theorem isTransposedPoissonMul_iff_exists_mutationMul {F A : Type*} [Field F] [CharZero F]
    [AddCommGroup A] {f : A →+ F} (hf : Function.Injective f)
    {mul : LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f} :
    IsTransposedPoissonMul mul ↔
      ∃ w : LieAlgebra.WittType f, mul = mutationMul groupMul w :=
  ⟨fun h ↦ ⟨mul (e 0) (e 0), eq_mutationMul_apply_zero_of_isTransposedPoissonMul hf h⟩,
    fun ⟨w, hw⟩ ↦ hw ▸ isTransposedPoissonMul_mutationMul_groupMul w⟩

/-- Unique-parameter form of the classification of transposed Poisson multiplication structures on
`LieAlgebra.WittType f`. -/
theorem isTransposedPoissonMul_iff_existsUnique_mutationMul {F A : Type*} [Field F] [CharZero F]
    [AddCommGroup A] {f : A →+ F} (hf : Function.Injective f)
    {mul : LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f} :
    IsTransposedPoissonMul mul ↔
      ∃! w : LieAlgebra.WittType f, mul = mutationMul groupMul w := by
  rw [isTransposedPoissonMul_iff_exists_mutationMul hf]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨w, hw, fun w' hw' ↦ ?_⟩, fun ⟨w, hw, _⟩ ↦ ⟨w, hw⟩⟩
  calc w' = mul (e 0) (e 0) := eq_apply_e_zero_of_eq_mutationMul_groupMul hw'
    _ = w := (eq_apply_e_zero_of_eq_mutationMul_groupMul hw).symm

/-- Complete classification of nontrivial transposed Poisson algebra structures on
`LieAlgebra.WittType f` (for nontrivial `A` and injective additive `f` in characteristic zero):
`mul` satisfies `IsTransposedPoissonAlgebra mul` iff `mul = mutationMul groupMul w` for some
nonzero `w : LieAlgebra.WittType f`. -/
theorem isTransposedPoissonAlgebra_iff_exists_ne_zero_mutationMul {F A : Type*} [Field F]
    [CharZero F] [AddCommGroup A] [Nontrivial A] {f : A →+ F} (hf : Function.Injective f)
    {mul : LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f →ₗ[F] LieAlgebra.WittType f} :
    IsTransposedPoissonAlgebra mul ↔
      ∃ w : LieAlgebra.WittType f, w ≠ 0 ∧ mul = mutationMul groupMul w := by
  rw [isTransposedPoissonAlgebra_iff_not_isLieAbelian,
    isTransposedPoissonMul_iff_exists_mutationMul hf]
  constructor
  · rintro ⟨hmul0, _, w, rfl⟩
    refine ⟨w, fun hw0 ↦ hmul0 ?_, rfl⟩
    subst hw0
    simp
  · rintro ⟨w, hw0, rfl⟩
    refine ⟨?_, LieAlgebra.WittType.not_isLieAbelian hf, w, rfl⟩
    intro h0
    apply hw0
    simpa using DFunLike.congr_fun (DFunLike.congr_fun h0 (e (0 : A))) (e (0 : A))

end Classification

/-! ### 4. Concrete Non-Vacuity Witnesses on the Classical Rational Witt Algebra -/

section SanityChecks

/-- Non-vacuity witness: on the classical rational Witt algebra
`LieAlgebra.WittType (Int.castAddHom ℚ)`, mutating `groupMul` by `e (0 : ℤ)` defines a
nontrivial transposed Poisson algebra structure. -/
theorem isTransposedPoissonAlgebra_mutationMul_e_zero_rat :
    IsTransposedPoissonAlgebra
      (mutationMul
        (groupMul : LieAlgebra.WittType (Int.castAddHom ℚ) →ₗ[ℚ]
          LieAlgebra.WittType (Int.castAddHom ℚ) →ₗ[ℚ]
          LieAlgebra.WittType (Int.castAddHom ℚ))
        (e (0 : ℤ))) :=
  (isTransposedPoissonAlgebra_iff_exists_ne_zero_mutationMul Int.cast_injective).mpr
    ⟨e (0 : ℤ), e_ne_zero (0 : ℤ), rfl⟩

/-- Non-vacuity witness: on the classical rational Witt algebra
`LieAlgebra.WittType (Int.castAddHom ℚ)`, mutating `groupMul` by `e (1 : ℤ)` defines a
nontrivial transposed Poisson algebra structure. -/
theorem isTransposedPoissonAlgebra_mutationMul_e_one_rat :
    IsTransposedPoissonAlgebra
      (mutationMul
        (groupMul : LieAlgebra.WittType (Int.castAddHom ℚ) →ₗ[ℚ]
          LieAlgebra.WittType (Int.castAddHom ℚ) →ₗ[ℚ]
          LieAlgebra.WittType (Int.castAddHom ℚ))
        (e (1 : ℤ))) :=
  (isTransposedPoissonAlgebra_iff_exists_ne_zero_mutationMul Int.cast_injective).mpr
    ⟨e (1 : ℤ), e_ne_zero (1 : ℤ), rfl⟩

end SanityChecks

end WittType

end Papers.arxiv_2302_00403
