module

public import PaperLib.Algebra.Lie.BlockLieAlgebra
public import PaperLib.Algebra.Lie.DeltaDerivation.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Block Lie Algebras, Concrete $\mathcal{B}(q)$ Checks, and Homogeneous Criterion

This module provides the paper-level recalls and $\frac{1}{2}$-derivation decomposition for
Section 3 of Kaygorodov and Khrypchenko, *Transposed Poisson structures
on generalized Witt algebras and Block Lie algebras* (`arXiv:2302.00403`), built on the canonical
carrier `LieAlgebra.BlockLie` from `PaperLib.Algebra.Lie.BlockLieAlgebra` and
`LieAlgebra.IsDeltaDerivation` from `PaperLib.Algebra.Lie.DeltaDerivation.Basic`.

## Main declarations

All declarations live in `Papers.arxiv_2302_00403.BlockAlg`:

* `isLieBracket_blockBracket_iff`, `isLieBracket_blockBracket_iff_of_skew`:
  1-to-1 paper recalls of Block's Lie bracket criterion (`LieAlgebra.BlockLie`).
* `center_toSubmodule_eq_of_g_eq_zero`, `center_toSubmodule_eq_of_g_ne_zero`,
  `derivedSeries_one_toSubmodule_eq_of_g_eq_zero`,
  `derivedSeries_one_toSubmodule_eq_of_g_ne_zero`:
  1-to-1 paper recalls of the center $Z(L)$ and derived ideal $[L, L]$ characterizations.
* `blockG_rat_zero`, `blockG_rat_one_ne_zero`, `blockG_rat_inv_two_ne_zero`:
  rational parameter sanity checks for $\mathcal{B}(q)$.
* `isNondegenerate_blockF_complex`, `blockG_complex_zero`, `blockG_complex_ne_zero`:
  complex Block algebra $\mathcal{B}(q)$ checks.
* `exists_apply_ne_zero_and_apply_ne_zero`:
  common non-vanishing for pairs of nonzero additive maps.
* `gradeCoeff`, `gradeCoeff_def`, `gradeCoeff_apply`, `mkHomogEnd`, `mkHomogEnd_u`,
  `homogComponent`, `homogComponent_u`, `isDeltaDerivation_iff_u`,
  `isDeltaDerivation_iff_forall_homogComponent`, `isDeltaDerivation_inv_two_iff_coeff`:
  homogeneous $\frac{1}{2}$-derivation decomposition and coefficient criterion on
  `LieAlgebra.BlockLie g f hf hgf`.

## Source correspondence

From `main.tex`:
* , :
  `isLieBracket_blockBracket_iff`, `isLieBracket_blockBracket_iff_of_skew`.
* ,  (lines 537--545):
  `isNondegenerate_blockF_complex`, `blockG_complex_zero`, `blockG_complex_ne_zero`.
* :
  `center_toSubmodule_eq_of_g_eq_zero`, `center_toSubmodule_eq_of_g_ne_zero`,
  `derivedSeries_one_toSubmodule_eq_of_g_eq_zero`,
  `derivedSeries_one_toSubmodule_eq_of_g_ne_zero`.
* :
  `exists_apply_ne_zero_and_apply_ne_zero`.
* , :
  `gradeCoeff`, `mkHomogEnd`, `homogComponent`, `isDeltaDerivation_iff_u`,
  `isDeltaDerivation_iff_forall_homogComponent`, `isDeltaDerivation_inv_two_iff_coeff`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2302_00403

namespace BlockAlg

open LieAlgebra LieAlgebra.BlockLie

/-! ### 1. Recalls of Block's Lie Criterion, Center, and Derived Ideal -/

section Recalls

/-- Block's criterion: over a field `F`, for an alternating biadditive map `f : A →+ A →+ F`,
`blockBracket g f` is a Lie bracket if and only if either `g = 0` or there exists an additive
map `h : A →+ F` such that `f a b = g a * h b - g b * h a` for all `a, b : A`. -/
theorem isLieBracket_blockBracket_iff {F A : Type*} [Field F] [AddCommGroup A]
    (g : A →+ F) {f : A →+ A →+ F} (hf : ∀ a : A, f a a = 0) :
    ((∀ x : AddMonoidAlgebra F A, blockBracket g f x x = 0) ∧
      (∀ x y z : AddMonoidAlgebra F A,
        blockBracket g f x (blockBracket g f y z) +
          blockBracket g f y (blockBracket g f z x) +
          blockBracket g f z (blockBracket g f x y) = 0)) ↔
      (g = 0 ∨ ∃ h : A →+ F, ∀ a b : A, f a b = g a * h b - g b * h a) :=
  LieAlgebra.BlockLie.isLieBracket_blockBracket_iff g hf

/-- Block's criterion for anti-symmetric biadditive maps `f : A →+ A →+ F` over a field `F`
with `2 ≠ 0`. -/
theorem isLieBracket_blockBracket_iff_of_skew {F A : Type*} [Field F] [AddCommGroup A]
    (h2 : (2 : F) ≠ 0) (g : A →+ F) {f : A →+ A →+ F}
    (hf : ∀ a b : A, f a b = -f b a) :
    ((∀ x : AddMonoidAlgebra F A, blockBracket g f x x = 0) ∧
      (∀ x y z : AddMonoidAlgebra F A,
        blockBracket g f x (blockBracket g f y z) +
          blockBracket g f y (blockBracket g f z x) +
          blockBracket g f z (blockBracket g f x y) = 0)) ↔
      (g = 0 ∨ ∃ h : A →+ F, ∀ a b : A, f a b = g a * h b - g b * h a) :=
  LieAlgebra.BlockLie.isLieBracket_blockBracket_iff_of_skew h2 g hf

variable {F A : Type*} [Field F] [AddCommGroup A]
  {g : A →+ F} {f : A →+ A →+ F} {hf : ∀ a : A, f a a = 0}
  {hgf : g = 0 ∨ ∃ h : A →+ F, ∀ a b : A, f a b = g a * h b - g b * h a}

/-- When `g = 0` and `f` is non-degenerate, the center of `BlockLie g f hf hgf` is
`span {u 0}`. -/
theorem center_toSubmodule_eq_of_g_eq_zero (hg : g = 0) (hfnd : IsNondegenerate f) :
    (LieAlgebra.center F (BlockLie g f hf hgf)).toSubmodule = Submodule.span F {u (0 : A)} :=
  LieAlgebra.BlockLie.center_toSubmodule_eq_of_g_eq_zero hg hfnd

/-- When `g ≠ 0` and `f a b = g a * h b - g b * h a`, the center of `BlockLie g f hf hgf` is
`span (u '' {a | g a = 0 ∧ h a + 1 = 0})`. -/
theorem center_toSubmodule_eq_of_g_ne_zero (hg : g ≠ 0) {h : A →+ F}
    (hh : ∀ a b : A, f a b = g a * h b - g b * h a) :
    (LieAlgebra.center F (BlockLie g f hf hgf)).toSubmodule =
      Submodule.span F ((u : A → BlockLie g f hf hgf) '' {a | g a = 0 ∧ h a + 1 = 0}) :=
  LieAlgebra.BlockLie.center_toSubmodule_eq_of_g_ne_zero hg hh

/-- When `g = 0` and `f` is non-degenerate, the derived ideal `[L, L]` of `BlockLie g f hf hgf`
is `span (u '' {a | a ≠ 0})`. -/
theorem derivedSeries_one_toSubmodule_eq_of_g_eq_zero (hg : g = 0)
    (hfnd : IsNondegenerate f) :
    (LieAlgebra.derivedSeries F (BlockLie g f hf hgf) 1).toSubmodule =
      Submodule.span F ((u : A → BlockLie g f hf hgf) '' {a | a ≠ 0}) :=
  LieAlgebra.BlockLie.derivedSeries_one_toSubmodule_eq_of_g_eq_zero hg hfnd

/-- When `g ≠ 0` and `f a b = g a * h b - g b * h a`, the derived ideal `[L, L]` of
`BlockLie g f hf hgf` is `span (u '' {a | g a ≠ 0 ∨ h a + 2 ≠ 0})`. -/
theorem derivedSeries_one_toSubmodule_eq_of_g_ne_zero (hg : g ≠ 0) {h : A →+ F}
    (hh : ∀ a b : A, f a b = g a * h b - g b * h a) :
    (LieAlgebra.derivedSeries F (BlockLie g f hf hgf) 1).toSubmodule =
      Submodule.span F ((u : A → BlockLie g f hf hgf) '' {a | g a ≠ 0 ∨ h a + 2 ≠ 0}) :=
  LieAlgebra.BlockLie.derivedSeries_one_toSubmodule_eq_of_g_ne_zero hg hh

end Recalls

/-! ### 2. Concrete $\mathcal{B}(q)$ Checks over $\mathbb{Q}$ and $\mathbb{C}$ -/

section ConcreteChecks

/-- Sanity check: `blockG (0 : ℚ) = 0`, instantiating the `g = 0` regime on `BAlg ℚ 0`. -/
theorem blockG_rat_zero : blockG (0 : ℚ) = 0 := by
  ext ⟨m, i⟩
  simp

/-- Sanity check: `blockG (1 : ℚ) ≠ 0`, instantiating the `g ≠ 0` regime on `BAlg ℚ 1`. -/
theorem blockG_rat_one_ne_zero : blockG (1 : ℚ) ≠ 0 := by
  intro h
  have h1 := DFunLike.congr_fun h (1, 0)
  simp at h1

/-- Sanity check: `blockG ((2 : ℚ)⁻¹) ≠ 0`, instantiating `BAlg ℚ (2⁻¹)`. -/
theorem blockG_rat_inv_two_ne_zero : blockG ((2 : ℚ)⁻¹) ≠ 0 := by
  intro h
  have h1 := DFunLike.congr_fun h (1, 0)
  simp at h1

/-- Over `ℂ`, the standard Block form `blockF ℂ` on `ℤ × ℤ` is non-degenerate. -/
theorem isNondegenerate_blockF_complex : LieAlgebra.BlockLie.IsNondegenerate (blockF ℂ) :=
  isNondegenerate_blockF ℂ

/-- Over `ℂ`, `blockG (0 : ℂ) = 0`. -/
theorem blockG_complex_zero : blockG (0 : ℂ) = 0 := by
  ext ⟨m, i⟩
  simp

/-- Over `ℂ`, `blockG q ≠ 0` whenever `q ≠ 0`. -/
theorem blockG_complex_ne_zero {q : ℂ} (hq : q ≠ 0) : blockG q ≠ 0 := by
  intro h
  have h1 := DFunLike.congr_fun h (1, 0)
  simp [hq] at h1

end ConcreteChecks

/-! ### 3. Nonzero Additive Maps and Homogeneous $\frac{1}{2}$-Derivation Criterion -/

section AdditiveAndHalfDerivation

/-- Two nonzero additive maps `α, β : A →+ F` admit a common element `a : A` with
`α a ≠ 0` and `β a ≠ 0`. -/
theorem exists_apply_ne_zero_and_apply_ne_zero {F A : Type*} [AddMonoid F] [AddMonoid A]
    {α β : A →+ F} (hα : α ≠ 0) (hβ : β ≠ 0) : ∃ a : A, α a ≠ 0 ∧ β a ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ : ∃ a : A, α a ≠ 0 := by
    by_contra! hzero
    exact hα (DFunLike.ext _ _ hzero)
  by_cases hba : β a = 0
  · obtain ⟨b, hb⟩ : ∃ b : A, β b ≠ 0 := by
      by_contra! hzero
      exact hβ (DFunLike.ext _ _ hzero)
    by_cases hab : α b = 0
    · exact ⟨a + b, by simpa [hab] using ha, by simpa [hba] using hb⟩
    · exact ⟨b, hab, hb⟩
  · exact ⟨a, ha, hba⟩

section HomogeneousDelta

variable {F A : Type*} [CommRing F] [AddCommGroup A]
  {g : A →+ F} {f : A →+ A →+ F} {hf : ∀ a : A, f a a = 0}
  {hgf : g = 0 ∨ ∃ h : A →+ F, ∀ a b : A, f a b = g a * h b - g b * h a}

/-- The degree-`a` coefficient `(toFinsuppEquiv (φ (u b))) (a + b)` of a linear endomorphism
`φ : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf`. -/
noncomputable def gradeCoeff
    (φ : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf) (a b : A) : F :=
  toFinsuppEquiv (φ (u b)) (a + b)

/-- Definitional unfolding of `gradeCoeff`. -/
theorem gradeCoeff_def
    (φ : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf) (a b : A) :
    gradeCoeff φ a b = toFinsuppEquiv (φ (u b)) (a + b) := by rw [gradeCoeff]

/-- Evaluation of `gradeCoeff`. -/
@[simp, grind =]
theorem gradeCoeff_apply
    (φ : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf) (a b : A) :
    gradeCoeff φ a b = toFinsuppEquiv (φ (u b)) (a + b) := by rw [gradeCoeff]

/-- Construct the degree-`a` homogeneous linear endomorphism of `BlockLie g f hf hgf` sending
`u b` to `d b • u (a + b)`. -/
noncomputable def mkHomogEnd (a : A) (d : A → F) :
    BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf :=
  (basis : Module.Basis A F (BlockLie g f hf hgf)).constr F fun b ↦ d b • u (a + b)

/-- Evaluation of `mkHomogEnd` on basis elements `u b`. -/
@[simp, grind =]
theorem mkHomogEnd_u (a : A) (d : A → F) (b : A) :
    (mkHomogEnd a d : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf) (u b) =
      d b • u (a + b) := by
  rw [mkHomogEnd, ← basis_apply b, Module.Basis.constr_basis]

/-- The degree-`a` homogeneous component of a linear endomorphism `φ` of `BlockLie g f hf hgf`. -/
noncomputable def homogComponent
    (φ : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf) (a : A) :
    BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf :=
  mkHomogEnd a (gradeCoeff φ a)

/-- Evaluation of `homogComponent` on basis elements `u b`. -/
@[simp, grind =]
theorem homogComponent_u
    (φ : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf) (a b : A) :
    homogComponent φ a (u b) = gradeCoeff φ a b • u (a + b) :=
  mkHomogEnd_u a (gradeCoeff φ a) b

/-- An `F`-linear endomorphism `φ` of `BlockLie g f hf hgf` is a `δ`-derivation if and only if
the `δ`-derivation identity holds on all pairs of basis vectors `(u x, u y)`. -/
theorem isDeltaDerivation_iff_u {δ : F}
    {φ : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf} :
    LieAlgebra.IsDeltaDerivation δ φ ↔
      ∀ x y : A,
        φ ⁅(u x : BlockLie g f hf hgf), (u y : BlockLie g f hf hgf)⁆ =
          δ • (⁅φ (u x), (u y : BlockLie g f hf hgf)⁆ +
            ⁅(u x : BlockLie g f hf hgf), φ (u y)⁆) := by
  rw [LieAlgebra.isDeltaDerivation_iff]
  refine ⟨fun h x y ↦ h (u x) (u y), fun h p q ↦ ?_⟩
  have hq : ∀ y : A, ∀ p' : BlockLie g f hf hgf,
      φ ⁅p', (u y : BlockLie g f hf hgf)⁆ =
        δ • (⁅φ p', (u y : BlockLie g f hf hgf)⁆ + ⁅p', φ (u y)⁆) := by
    intro y
    let Lmap : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf :=
      { toFun := fun p' ↦ φ ⁅p', (u y : BlockLie g f hf hgf)⁆
        map_add' := fun p₁ p₂ ↦ by simp [add_lie]
        map_smul' := fun r p₁ ↦ by simp [smul_lie] }
    let Rmap : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf :=
      { toFun := fun p' ↦ δ • (⁅φ p', (u y : BlockLie g f hf hgf)⁆ + ⁅p', φ (u y)⁆)
        map_add' := fun p₁ p₂ ↦ by simp [add_lie, smul_add]; abel
        map_smul' := fun r p₁ ↦ by
          simp only [map_smul, smul_lie, ← smul_add, smul_comm δ r, RingHom.id_apply] }
    exact fun p' ↦ DFunLike.congr_fun
      (linearMap_ext_u (φ₁ := Lmap) (φ₂ := Rmap) fun x ↦ h x y) p'
  let Lmap₂ : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf :=
    { toFun := fun q' ↦ φ ⁅p, q'⁆
      map_add' := fun q₁ q₂ ↦ by simp [lie_add]
      map_smul' := fun r q₁ ↦ by simp [lie_smul] }
  let Rmap₂ : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf :=
    { toFun := fun q' ↦ δ • (⁅φ p, q'⁆ + ⁅p, φ q'⁆)
      map_add' := fun q₁ q₂ ↦ by simp [lie_add, smul_add]; abel
      map_smul' := fun r q₁ ↦ by
        simp only [map_smul, lie_smul, ← smul_add, smul_comm δ r, RingHom.id_apply] }
  exact DFunLike.congr_fun
    (linearMap_ext_u (φ₁ := Lmap₂) (φ₂ := Rmap₂) fun y ↦ hq y p) q

private lemma homogComponent_coord_eq
    (δ : F) (φ : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf) (a x y : A) :
    toFinsuppEquiv (φ ⁅(u x : BlockLie g f hf hgf), (u y : BlockLie g f hf hgf)⁆)
        (a + x + y) =
      toFinsuppEquiv
        (homogComponent φ a ⁅(u x : BlockLie g f hf hgf), (u y : BlockLie g f hf hgf)⁆)
        (a + x + y) ∧
    toFinsuppEquiv
        (δ • (⁅φ (u x), (u y : BlockLie g f hf hgf)⁆ +
          ⁅(u x : BlockLie g f hf hgf), φ (u y)⁆)) (a + x + y) =
      toFinsuppEquiv
        (δ • (⁅homogComponent φ a (u x), (u y : BlockLie g f hf hgf)⁆ +
          ⁅(u x : BlockLie g f hf hgf), homogComponent φ a (u y)⁆))
        (a + x + y) := by
  have hadd : a + (x + y) = a + x + y := (add_assoc a x y).symm
  have hlhs :
      toFinsuppEquiv (φ ⁅(u x : BlockLie g f hf hgf), (u y : BlockLie g f hf hgf)⁆)
          (a + x + y) =
        (f x y + g (x - y)) * gradeCoeff φ a (x + y) := by
    simp [hadd]
  have hlhs' :
      toFinsuppEquiv
          (homogComponent φ a ⁅(u x : BlockLie g f hf hgf), (u y : BlockLie g f hf hgf)⁆)
          (a + x + y) =
        (f x y + g (x - y)) * gradeCoeff φ a (x + y) := by
    simp [hadd]
  have h1 : toFinsuppEquiv ⁅φ (u x), (u y : BlockLie g f hf hgf)⁆ (a + x + y) =
      gradeCoeff φ a x * (f (a + x) y + g (a + x - y)) := by
    simpa [gradeCoeff] using toFinsuppEquiv_lie_u_right_add (φ (u x)) (a + x) y
  have h2 : toFinsuppEquiv ⁅(u x : BlockLie g f hf hgf), φ (u y)⁆ (a + x + y) =
      gradeCoeff φ a y * (f x (a + y) + g (x - a - y)) := by
    have hcomm : a + y + x = a + x + y := by abel
    have hsub : a + y - x = -(x - a - y) := by abel
    have hgneg : g (a + y - x) = -g (x - a - y) := by rw [hsub, map_neg]
    rw [← lie_skew, map_neg, Finsupp.coe_neg, Pi.neg_apply, ← hcomm,
      toFinsuppEquiv_lie_u_right_add (φ (u y)) (a + y) x,
      apply_comm_neg_of_apply_self hf (a + y) x, hgneg]
    simp only [gradeCoeff]
    ring
  have h1' : toFinsuppEquiv
      ⁅homogComponent φ a (u x), (u y : BlockLie g f hf hgf)⁆ (a + x + y) =
      gradeCoeff φ a x * (f (a + x) y + g (a + x - y)) := by
    simpa using toFinsuppEquiv_lie_u_right_add (homogComponent φ a (u x)) (a + x) y
  have h2' : toFinsuppEquiv
      ⁅(u x : BlockLie g f hf hgf), homogComponent φ a (u y)⁆ (a + x + y) =
      gradeCoeff φ a y * (f x (a + y) + g (x - a - y)) := by
    have hcomm : a + y + x = a + x + y := by abel
    have hsub : a + y - x = -(x - a - y) := by abel
    have hgneg : g (a + y - x) = -g (x - a - y) := by rw [hsub, map_neg]
    rw [← lie_skew, map_neg, Finsupp.coe_neg, Pi.neg_apply, ← hcomm,
      toFinsuppEquiv_lie_u_right_add (homogComponent φ a (u y)) (a + y) x,
      apply_comm_neg_of_apply_self hf (a + y) x, hgneg]
    simp only [homogComponent_u, map_smul, toFinsuppEquiv_u, Finsupp.coe_smul,
      Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    ring
  refine ⟨hlhs.trans hlhs'.symm, ?_⟩
  simp only [map_smul, map_add, Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, h1, h2, h1', h2']

/-- An `F`-linear endomorphism `φ` of `BlockLie g f hf hgf` is a `δ`-derivation if and only if
every homogeneous component `homogComponent φ a` (`a : A`) is a `δ`-derivation. -/
theorem isDeltaDerivation_iff_forall_homogComponent {δ : F}
    {φ : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf} :
    LieAlgebra.IsDeltaDerivation δ φ ↔
      ∀ a : A, LieAlgebra.IsDeltaDerivation δ (homogComponent φ a) := by
  classical
  simp_rw [isDeltaDerivation_iff_u]
  constructor
  · intro hφ a x y
    apply ext_coeff
    intro c
    by_cases hc : c = a + x + y
    · subst hc
      obtain ⟨hL, hR⟩ := homogComponent_coord_eq δ φ a x y
      rw [← hL, ← hR, hφ x y]
    · have hadd : a + (x + y) ≠ c := by rw [← add_assoc]; exact Ne.symm hc
      have h1 : a + x + y ≠ c := Ne.symm hc
      have h2 : x + (a + y) ≠ c := by
        intro h; apply hc; rw [← h]; abel
      simp only [lie_u_u, homogComponent_u, map_smul, smul_lie, lie_smul, map_add,
        toFinsuppEquiv_u, Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul]
      rw [Finsupp.single_eq_of_ne hadd.symm, Finsupp.single_eq_of_ne h1.symm,
        Finsupp.single_eq_of_ne h2.symm]
      simp
  · intro hφ x y
    apply ext_coeff
    intro c
    obtain ⟨hL, hR⟩ := homogComponent_coord_eq δ φ (c - x - y) x y
    have hc : c - x - y + x + y = c := by abel
    rw [hc] at hL hR
    rw [hL, hR, hφ (c - x - y) x y]

end HomogeneousDelta

section HalfDerivationField

/-- Homogeneous $\frac{1}{2}$-derivation criterion: for a field `F` with `2 ≠ 0`, a degree-`a`
homogeneous linear map `φ` on `BlockLie g f hf hgf` satisfying `φ (u b) = d b • u (a + b)` is a
`2⁻¹`-derivation if and only if for all `x, y : A`,
`2 * (f x y + g (x - y)) * d (x + y) =`
`(f (a + x) y + g (a + x - y)) * d x + (f x (a + y) + g (x - a - y)) * d y`. -/
theorem isDeltaDerivation_inv_two_iff_coeff {F A : Type*} [Field F] [AddCommGroup A]
    (h2 : (2 : F) ≠ 0) {g : A →+ F} {f : A →+ A →+ F} {hf : ∀ a : A, f a a = 0}
    {hgf : g = 0 ∨ ∃ h : A →+ F, ∀ a b : A, f a b = g a * h b - g b * h a}
    {a : A} {φ : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf} {d : A → F}
    (hφ : ∀ b : A, φ (u b) = d b • u (a + b)) :
    LieAlgebra.IsDeltaDerivation ((2 : F)⁻¹) φ ↔
      ∀ x y : A, 2 * (f x y + g (x - y)) * d (x + y) =
        (f (a + x) y + g (a + x - y)) * d x + (f x (a + y) + g (x - a - y)) * d y := by
  rw [isDeltaDerivation_iff_u]
  refine forall₂_congr fun x y ↦ ?_
  have hxy : x + (a + y) = a + x + y := by abel
  have hsub : x - (a + y) = x - a - y := sub_add_eq_sub_sub x a y
  have hassoc : a + (x + y) = a + x + y := (add_assoc a x y).symm
  have hlhs : φ ⁅(u x : BlockLie g f hf hgf), (u y : BlockLie g f hf hgf)⁆ =
      ((f x y + g (x - y)) * d (x + y)) • u (a + x + y) := by
    rw [lie_u_u, map_smul, hφ (x + y), smul_smul, hassoc]
  have hrhs :
      (2 : F)⁻¹ • (⁅φ (u x), (u y : BlockLie g f hf hgf)⁆ +
        ⁅(u x : BlockLie g f hf hgf), φ (u y)⁆) =
      ((2 : F)⁻¹ * ((f (a + x) y + g (a + x - y)) * d x +
        (f x (a + y) + g (x - a - y)) * d y)) • u (a + x + y) := by
    rw [hφ x, hφ y, smul_lie, lie_smul, lie_u_u, lie_u_u, hxy, hsub, smul_smul, smul_smul,
      ← add_smul, smul_smul, mul_comm (d x), mul_comm (d y)]
  rw [hlhs, hrhs]
  constructor
  · intro heq
    have hcoeff := congrArg (fun z : BlockLie g f hf hgf ↦ toFinsuppEquiv z (a + x + y)) heq
    simp only [map_smul, toFinsuppEquiv_u, Finsupp.coe_smul, Pi.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one] at hcoeff
    calc 2 * (f x y + g (x - y)) * d (x + y)
        = 2 * ((f x y + g (x - y)) * d (x + y)) := by ring
      _ = 2 * ((2 : F)⁻¹ * ((f (a + x) y + g (a + x - y)) * d x +
            (f x (a + y) + g (x - a - y)) * d y)) := by rw [hcoeff]
      _ = (f (a + x) y + g (a + x - y)) * d x +
            (f x (a + y) + g (x - a - y)) * d y := by
          rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  · intro heq
    congr 1
    calc (f x y + g (x - y)) * d (x + y)
        = (2 : F)⁻¹ * 2 * ((f x y + g (x - y)) * d (x + y)) := by
          rw [inv_mul_cancel₀ h2, one_mul]
      _ = (2 : F)⁻¹ * (2 * (f x y + g (x - y)) * d (x + y)) := by ring
      _ = (2 : F)⁻¹ * ((f (a + x) y + g (a + x - y)) * d x +
            (f x (a + y) + g (x - a - y)) * d y) := by rw [heq]

end HalfDerivationField

end AdditiveAndHalfDerivation

end BlockAlg

end Papers.arxiv_2302_00403
