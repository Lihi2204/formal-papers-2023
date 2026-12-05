module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgia Bellomonte, Camillo Trapani,
   "Topological aspects of quasi *-algebras with sufficiently many *-representations",
   arXiv:2304.05725, https://arxiv.org/abs/2304.05725. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Star.Module
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Core Definitions for Quasi *-Algebras, Operator Spaces, and *-Representations

This module formalizes the foundational Section 2 (`Sect_Prelim`) definitions of Bellomonte and
Trapani, *Topological aspects of quasi \*-algebras with sufficiently many \*-representations*
(`arXiv:2304.05725`):
- Quasi \*-algebras `(A, A₀)` (`QuasiStarAlgebra`), units (`UnitalQuasiStarAlgebra`, `qunit`),
  module actions `qrmul`/`qlmul`, and subalgebra operations `subMul`/`subStar`;
- Locally convex, normed, and Banach quasi \*-algebras (`IsLocallyConvexQuasiStarAlgebra`,
  `IsNormedQuasiStarAlgebra` with `IsNormedQuasiStarAlgebra.continuous_star`,
  `IsBanachQuasiStarAlgebra`, Definition 2.1);
- Operator families `LDH` (`ℒ†(D, H)`, bridged to `H →ₗ.[ℂ] H` via `LDH.toLinearPMap`),
  `LDH.LD` (`ℒ†(D)`), `LDH.LDb` (`ℒ†(D)_b`), weak operator multiplication `LDH.WeakOpMul` (`□`,
  `eqn_wmult`), graph-boundedness `LDH.IsGraphBounded`, and operator seminorms (`weakOpSeminorm`,
  `strongOpSeminorm`, `strongStarOpSeminorm`, `unifWeakOpSeminorm`, `unifStrongOpSeminorm`,
  `unifStrongStarOpSeminorm`);
- \*-Representations and qu\*-representations (`StarRepresentation`, `IsUnital`, `IsQuStar`,
  `IsBounded`, `IsCyclicVector`, Definition 2.2).
-/

public section

namespace Papers.arxiv_2304_05725

open scoped ComplexOrder InnerProductSpace

universe u v

/-! ## Section 2: Quasi *-Algebras -/

/-- A *quasi \*-algebra* `(A, A₀)` (`main.tex:213-232`) consists of a complex vector space `A`
with involution `*` and a distinguished linear subspace `A₀ ≤ A` equipped with left and right
module multiplications `lmul : A₀ →ₗ[ℂ] A →ₗ[ℂ] A` and `rmul : A →ₗ[ℂ] A₀ →ₗ[ℂ] A` such that:
(i) `A₀` is closed under `*`;
(ii) `A` is a bimodule over `A₀` extending a multiplication on `A₀`;
(iii) `(a x)* = x* a*` for all `a ∈ A` and `x ∈ A₀`;
together with the standing non-degeneracy conditions `(∀ x ∈ A₀, a x = 0) ⇒ a = 0` and
`(∀ a ∈ A, a x = 0) ⇒ x = 0` (`main.tex:227-231`). -/
class QuasiStarAlgebra (A : Type u) [AddCommGroup A] [Module ℂ A]
    [StarAddMonoid A] [StarModule ℂ A] (A₀ : Submodule ℂ A) where
  /-- The subspace `A₀` is closed under the involution `*`. -/
  star_mem : ∀ {x : A}, x ∈ A₀ → star x ∈ A₀
  /-- Left module multiplication `(x, a) ↦ x a` for `x ∈ A₀` and `a ∈ A`. -/
  lmul : A₀ →ₗ[ℂ] A →ₗ[ℂ] A
  /-- Right module multiplication `(a, x) ↦ a x` for `a ∈ A` and `x ∈ A₀`. -/
  rmul : A →ₗ[ℂ] A₀ →ₗ[ℂ] A
  /-- Left and right multiplications coincide on `A₀ × A₀`. -/
  lmul_eq_rmul : ∀ x y : A₀, lmul x (y : A) = rmul (x : A) y
  /-- `A₀` is closed under multiplication. -/
  mul_mem : ∀ x y : A₀, rmul (x : A) y ∈ A₀
  /-- Bimodule associativity `(x a) y = x (a y)` (`main.tex:218`). -/
  lmul_rmul_assoc : ∀ (x : A₀) (a : A) (y : A₀), rmul (lmul x a) y = lmul x (rmul a y)
  /-- Right module associativity `a (x y) = (a x) y` (`main.tex:218`). -/
  rmul_assoc : ∀ (a : A) (x y : A₀),
    rmul a ⟨rmul (x : A) y, mul_mem x y⟩ = rmul (rmul a x) y
  /-- Involution law `(a x)* = x* a*` (`main.tex:220`). -/
  star_rmul : ∀ (a : A) (x : A₀),
    star (rmul a x) = lmul ⟨star (x : A), star_mem x.2⟩ (star a)
  /-- Standing right non-degeneracy: `a x = 0` for all `x ∈ A₀` implies `a = 0` (`main.tex:229`). -/
  eq_zero_of_rmul_eq_zero : ∀ {a : A}, (∀ x : A₀, rmul a x = 0) → a = 0
  /-- Standing left non-degeneracy: `a x = 0` for all `a ∈ A` implies `x = 0` (`main.tex:230`). -/
  eq_zero_of_all_rmul_eq_zero : ∀ {x : A₀}, (∀ a : A, rmul a x = 0) → x = 0

variable {A : Type u} [AddCommGroup A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A]
variable {A₀ : Submodule ℂ A}

/-- Right multiplication `a x` of `a ∈ A` by `x ∈ A₀` in a quasi \*-algebra. -/
def qrmul [QuasiStarAlgebra A A₀] (a : A) (x : A₀) : A :=
  QuasiStarAlgebra.rmul a x

theorem qrmul_def [QuasiStarAlgebra A A₀] (a : A) (x : A₀) :
    qrmul a x = QuasiStarAlgebra.rmul a x := by rfl

/-- Left multiplication `x a` of `a ∈ A` by `x ∈ A₀` in a quasi \*-algebra. -/
def qlmul [QuasiStarAlgebra A A₀] (x : A₀) (a : A) : A :=
  QuasiStarAlgebra.lmul x a

theorem qlmul_def [QuasiStarAlgebra A A₀] (x : A₀) (a : A) :
    qlmul x a = QuasiStarAlgebra.lmul x a := by rfl

/-- The involution on `A₀` inherited from `A`. -/
def subStar [QuasiStarAlgebra A A₀] (x : A₀) : A₀ :=
  ⟨star (x : A), QuasiStarAlgebra.star_mem x.2⟩

/-- The multiplication on `A₀` inherited from `(A, A₀)`. -/
def subMul [QuasiStarAlgebra A A₀] (x y : A₀) : A₀ :=
  ⟨qrmul (x : A) y, QuasiStarAlgebra.mul_mem x y⟩

@[simp]
theorem coe_subStar [QuasiStarAlgebra A A₀] (x : A₀) :
    ((subStar x : A₀) : A) = star (x : A) := by rfl

@[simp]
theorem subStar_subStar [QuasiStarAlgebra A A₀] (x : A₀) :
    subStar (subStar x) = x := by
  ext
  simp

@[simp]
theorem subStar_add [QuasiStarAlgebra A A₀] (x y : A₀) :
    subStar (x + y) = subStar x + subStar y := by
  ext
  simp

@[simp]
theorem subStar_smul [QuasiStarAlgebra A A₀] (c : ℂ) (x : A₀) :
    subStar (c • x) = star c • subStar x := by
  ext
  simp

@[simp]
theorem coe_subMul [QuasiStarAlgebra A A₀] (x y : A₀) :
    ((subMul x y : A₀) : A) = qrmul (x : A) y := by rfl

@[simp]
theorem qlmul_coe_eq_qrmul [QuasiStarAlgebra A A₀] (x y : A₀) :
    qlmul x (y : A) = qrmul (x : A) y :=
  QuasiStarAlgebra.lmul_eq_rmul x y

@[simp]
theorem qrmul_add_left [QuasiStarAlgebra A A₀] (a b : A) (x : A₀) :
    qrmul (a + b) x = qrmul a x + qrmul b x := by
  simp [qrmul]

@[simp]
theorem qrmul_add_right [QuasiStarAlgebra A A₀] (a : A) (x y : A₀) :
    qrmul a (x + y) = qrmul a x + qrmul a y := by
  simp [qrmul]

@[simp]
theorem qrmul_zero_left [QuasiStarAlgebra A A₀] (x : A₀) :
    qrmul (0 : A) x = 0 := by
  simp [qrmul]

@[simp]
theorem qrmul_zero_right [QuasiStarAlgebra A A₀] (a : A) :
    qrmul a (0 : A₀) = 0 := by
  simp [qrmul]

@[simp]
theorem qrmul_neg_left [QuasiStarAlgebra A A₀] (a : A) (x : A₀) :
    qrmul (-a) x = -qrmul a x := by
  simp [qrmul]

@[simp]
theorem qrmul_neg_right [QuasiStarAlgebra A A₀] (a : A) (x : A₀) :
    qrmul a (-x) = -qrmul a x := by
  simp [qrmul]

@[simp]
theorem qrmul_sub_left [QuasiStarAlgebra A A₀] (a b : A) (x : A₀) :
    qrmul (a - b) x = qrmul a x - qrmul b x := by
  simp [qrmul]

@[simp]
theorem qrmul_sub_right [QuasiStarAlgebra A A₀] (a : A) (x y : A₀) :
    qrmul a (x - y) = qrmul a x - qrmul a y := by
  simp [qrmul]

@[simp]
theorem qrmul_smul_left [QuasiStarAlgebra A A₀] (c : ℂ) (a : A) (x : A₀) :
    qrmul (c • a) x = c • qrmul a x := by
  simp [qrmul]

@[simp]
theorem qrmul_smul_right [QuasiStarAlgebra A A₀] (c : ℂ) (a : A) (x : A₀) :
    qrmul a (c • x) = c • qrmul a x := by
  simp [qrmul]

@[simp]
theorem qlmul_add_left [QuasiStarAlgebra A A₀] (x y : A₀) (a : A) :
    qlmul (x + y) a = qlmul x a + qlmul y a := by
  simp [qlmul]

@[simp]
theorem qlmul_add_right [QuasiStarAlgebra A A₀] (x : A₀) (a b : A) :
    qlmul x (a + b) = qlmul x a + qlmul x b := by
  simp [qlmul]

@[simp]
theorem qlmul_zero_left [QuasiStarAlgebra A A₀] (a : A) :
    qlmul (0 : A₀) a = 0 := by
  simp [qlmul]

@[simp]
theorem qlmul_zero_right [QuasiStarAlgebra A A₀] (x : A₀) :
    qlmul x (0 : A) = 0 := by
  simp [qlmul]

@[simp]
theorem qlmul_neg_left [QuasiStarAlgebra A A₀] (x : A₀) (a : A) :
    qlmul (-x) a = -qlmul x a := by
  simp [qlmul]

@[simp]
theorem qlmul_neg_right [QuasiStarAlgebra A A₀] (x : A₀) (a : A) :
    qlmul x (-a) = -qlmul x a := by
  simp [qlmul]

@[simp]
theorem qlmul_sub_left [QuasiStarAlgebra A A₀] (x y : A₀) (a : A) :
    qlmul (x - y) a = qlmul x a - qlmul y a := by
  simp [qlmul]

@[simp]
theorem qlmul_sub_right [QuasiStarAlgebra A A₀] (x : A₀) (a b : A) :
    qlmul x (a - b) = qlmul x a - qlmul x b := by
  simp [qlmul]

@[simp]
theorem qlmul_smul_left [QuasiStarAlgebra A A₀] (c : ℂ) (x : A₀) (a : A) :
    qlmul (c • x) a = c • qlmul x a := by
  simp [qlmul]

@[simp]
theorem qlmul_smul_right [QuasiStarAlgebra A A₀] (c : ℂ) (x : A₀) (a : A) :
    qlmul x (c • a) = c • qlmul x a := by
  simp [qlmul]

theorem qlmul_qrmul_assoc [QuasiStarAlgebra A A₀] (x : A₀) (a : A) (y : A₀) :
    qrmul (qlmul x a) y = qlmul x (qrmul a y) :=
  QuasiStarAlgebra.lmul_rmul_assoc x a y

theorem qrmul_subMul [QuasiStarAlgebra A A₀] (a : A) (x y : A₀) :
    qrmul a (subMul x y) = qrmul (qrmul a x) y :=
  QuasiStarAlgebra.rmul_assoc a x y

theorem star_qrmul [QuasiStarAlgebra A A₀] (a : A) (x : A₀) :
    star (qrmul a x) = qlmul (subStar x) (star a) :=
  QuasiStarAlgebra.star_rmul a x

theorem star_qlmul [QuasiStarAlgebra A A₀] (x : A₀) (a : A) :
    star (qlmul x a) = qrmul (star a) (subStar x) := by
  have h := star_qrmul (A₀ := A₀) (star a) (subStar x)
  rw [subStar_subStar, star_star] at h
  exact (star_injective (by simpa using h.symm))

theorem subStar_subMul [QuasiStarAlgebra A A₀] (x y : A₀) :
    subStar (subMul x y) = subMul (subStar y) (subStar x) := by
  ext
  rw [coe_subStar, coe_subMul, star_qrmul, coe_subMul]
  exact qlmul_coe_eq_qrmul (subStar y) (subStar x)

theorem qlmul_subMul [QuasiStarAlgebra A A₀] (x y : A₀) (a : A) :
    qlmul (subMul x y) a = qlmul x (qlmul y a) := by
  apply star_injective
  rw [star_qlmul, star_qlmul, star_qlmul, subStar_subMul, qrmul_subMul]

theorem eq_zero_of_qrmul_eq_zero [QuasiStarAlgebra A A₀] {a : A}
    (h : ∀ x : A₀, qrmul a x = 0) : a = 0 :=
  QuasiStarAlgebra.eq_zero_of_rmul_eq_zero h

theorem eq_zero_of_all_qrmul_eq_zero [QuasiStarAlgebra A A₀] {x : A₀}
    (h : ∀ a : A, qrmul a x = 0) : x = 0 :=
  QuasiStarAlgebra.eq_zero_of_all_rmul_eq_zero h

/-- A *unital quasi \*-algebra* `(A, A₀)` (`main.tex:223-225`) is a quasi \*-algebra equipped with
an identity element `e ∈ A₀` satisfying `a e = a = e a` for all `a ∈ A`. -/
class UnitalQuasiStarAlgebra (B : Type u) [AddCommGroup B] [Module ℂ B]
    [StarAddMonoid B] [StarModule ℂ B] (B₀ : Submodule ℂ B) extends QuasiStarAlgebra B B₀ where
  /-- The identity element `e ∈ A₀`. -/
  unit : B₀
  /-- Right identity law `a e = a` for all `a ∈ A`. -/
  rmul_unit : ∀ a : B, rmul a unit = a
  /-- Left identity law `e a = a` for all `a ∈ A`. -/
  lmul_unit : ∀ a : B, lmul unit a = a

/-- The identity element `e ∈ A₀` of a unital quasi \*-algebra. -/
def qunit (B : Type u) [AddCommGroup B] [Module ℂ B] [StarAddMonoid B] [StarModule ℂ B]
    (B₀ : Submodule ℂ B) [UnitalQuasiStarAlgebra B B₀] : B₀ :=
  UnitalQuasiStarAlgebra.unit

theorem qunit_def (B : Type u) [AddCommGroup B] [Module ℂ B] [StarAddMonoid B] [StarModule ℂ B]
    (B₀ : Submodule ℂ B) [UnitalQuasiStarAlgebra B B₀] :
    qunit B B₀ = UnitalQuasiStarAlgebra.unit := by rfl

@[simp]
theorem qrmul_qunit [UnitalQuasiStarAlgebra A A₀] (a : A) :
    qrmul a (qunit A A₀) = a :=
  UnitalQuasiStarAlgebra.rmul_unit a

@[simp]
theorem qlmul_qunit [UnitalQuasiStarAlgebra A A₀] (a : A) :
    qlmul (qunit A A₀) a = a :=
  UnitalQuasiStarAlgebra.lmul_unit a

@[simp]
theorem subMul_qunit [UnitalQuasiStarAlgebra A A₀] (x : A₀) :
    subMul x (qunit A A₀) = x := by
  ext
  simp

@[simp]
theorem qunit_subMul [UnitalQuasiStarAlgebra A A₀] (x : A₀) :
    subMul (qunit A A₀) x = x := by
  ext
  rw [coe_subMul, ← qlmul_coe_eq_qrmul, qlmul_qunit]

/-- The identity element `e ∈ A₀` of `(A, A₀)` is unique (`main.tex:224-225`). -/
theorem qunit_unique [QuasiStarAlgebra A A₀] {e₁ e₂ : A₀}
    (hr₁ : ∀ a : A, qrmul a e₁ = a) (hl₂ : ∀ a : A, qlmul e₂ a = a) :
    e₁ = e₂ := by
  ext
  have h1 : qrmul (e₂ : A) e₁ = (e₂ : A) := hr₁ (e₂ : A)
  have h2 : qrmul (e₂ : A) e₁ = (e₁ : A) := by
    rw [← qlmul_coe_eq_qrmul]
    exact hl₂ (e₁ : A)
  exact h2.symm.trans h1

@[simp]
theorem subStar_qunit [UnitalQuasiStarAlgebra A A₀] :
    subStar (qunit A A₀) = qunit A A₀ := by
  apply qunit_unique (e₁ := subStar (qunit A A₀)) (e₂ := qunit A A₀)
  · intro a
    calc
      qrmul a (subStar (qunit A A₀)) = star (qlmul (qunit A A₀) (star a)) := by
        rw [star_qlmul, star_star]
      _ = a := by simp
  · exact qlmul_qunit

@[simp]
theorem star_coe_qunit [UnitalQuasiStarAlgebra A A₀] :
    star ((qunit A A₀ : A₀) : A) = ((qunit A A₀ : A₀) : A) := by
  change ((subStar (qunit A A₀) : A₀) : A) = _
  rw [subStar_qunit]

/-! ## Definition 2.1: Locally Convex, Normed, and Banach Quasi *-Algebras -/

/-- Definition 2.1 (`main.tex:233-240`, with standard `(lc2)` as used in `main.tex:458-462, 844-850`
and `[FT_book]`): A quasi \*-algebra `(A, A₀)` equipped with a topology `τ` is a *locally convex
quasi \*-algebra* if `A[τ]` is a locally convex topological vector space such that:
- `(lc1)` the involution `x ↦ x*`, `x ∈ A₀`, is continuous;
- `(lc2)` for every `x ∈ A₀`, the multiplication maps `a ↦ a x` and `a ↦ x a` on `A` are
  continuous;
- `(lc3)` `A₀` is dense in `A[τ]`. -/
structure IsLocallyConvexQuasiStarAlgebra (B : Type u) [AddCommGroup B] [Module ℂ B]
    [StarAddMonoid B] [StarModule ℂ B] (B₀ : Submodule ℂ B)
    [QuasiStarAlgebra B B₀] [TopologicalSpace B] : Prop where
  /-- `A[τ]` is a topological additive group. -/
  isTopologicalAddGroup : IsTopologicalAddGroup B
  /-- `A[τ]` has continuous scalar multiplication by `ℂ`. -/
  continuousSMul : ContinuousSMul ℂ B
  /-- `A[τ]` is locally convex over `ℝ`. -/
  locallyConvex : @LocallyConvexSpace ℝ B _ _ _ (Module.complexToReal B) _
  /-- `(lc1)` Continuity of `x ↦ x*` for `x ∈ A₀` (matches `main.tex:236` literally, whereas
  `main.tex:815,822,850` and concrete/GA\* structures also establish full
  `Continuous (star : B → B)`). -/
  continuous_star : Continuous (fun x : B₀ ↦ (star (x : B) : B))
  /-- `(lc2)` Continuity of right multiplication `a ↦ a x` for every `x ∈ A₀`. -/
  continuous_qrmul_left : ∀ x : B₀, Continuous (fun a : B ↦ qrmul a x)
  /-- `(lc2)` Continuity of left multiplication `a ↦ x a` for every `x ∈ A₀`. -/
  continuous_qlmul_right : ∀ x : B₀, Continuous (fun a : B ↦ qlmul x a)
  /-- `(lc3)` Density of `A₀` in `A[τ]`. -/
  dense_subalgebra : Dense (B₀ : Set B)

/-- Definition 2.1 (`main.tex:242-246`): A normed space `B` forming a quasi \*-algebra `(B, B₀)` is
a *normed quasi \*-algebra* if it is a locally convex quasi \*-algebra whose norm satisfies
`(bq*)` `‖a*‖ = ‖a‖` for all `a ∈ B`. -/
structure IsNormedQuasiStarAlgebra (B : Type u) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [StarAddMonoid B] [StarModule ℂ B] (B₀ : Submodule ℂ B) [QuasiStarAlgebra B B₀] : Prop where
  /-- `(B[‖·‖], B₀)` is a locally convex quasi \*-algebra. -/
  toLocallyConvex : IsLocallyConvexQuasiStarAlgebra B B₀
  /-- `(bq*)` Isometric involution `‖a*‖ = ‖a‖` for all `a ∈ B`. -/
  norm_star : ∀ a : B, ‖star a‖ = ‖a‖

/-- In a normed quasi \*-algebra, `(bq*)` implies full continuity `Continuous (star : B → B)`. -/
theorem IsNormedQuasiStarAlgebra.continuous_star {B : Type u} [NormedAddCommGroup B]
    [NormedSpace ℂ B] [StarAddMonoid B] [StarModule ℂ B] {B₀ : Submodule ℂ B}
    [QuasiStarAlgebra B B₀] (h : IsNormedQuasiStarAlgebra B B₀) :
    Continuous (star : B → B) :=
  Isometry.continuous fun a b ↦ by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← star_sub, h.norm_star]

/-- Definition 2.1 (`main.tex:246-247`): A *Banach quasi \*-algebra* is a complete normed quasi
\*-algebra. -/
structure IsBanachQuasiStarAlgebra (B : Type u) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [StarAddMonoid B] [StarModule ℂ B] (B₀ : Submodule ℂ B) [QuasiStarAlgebra B B₀] : Prop where
  /-- `(B[‖·‖], B₀)` is a normed quasi \*-algebra. -/
  toNormed : IsNormedQuasiStarAlgebra B B₀
  /-- `B[‖·‖]` is complete. -/
  complete : CompleteSpace B

/-! ## Section 2: Unbounded Operator Families `ℒ†(D, H)`, `ℒ†(D)`, `ℒ†(D)_b` -/

/-- The space `ℒ†(D, H)` (`main.tex:256-259`) of linear operators `X : D →ₗ[ℂ] H` defined on a
dense domain `D ≤ H` whose Hilbert space adjoint `X*` contains `D` in its domain, equipped with
the restriction `X† := X* ↾ D : D →ₗ[ℂ] H` satisfying `⟪X ξ, η⟫ = ⟪ξ, X† η⟫` for all `ξ, η ∈ D`. -/
structure LDH {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : Submodule ℂ H) where
  /-- The underlying linear map `X : D →ₗ[ℂ] H`. -/
  toLinearMap : D →ₗ[ℂ] H
  /-- The formal adjoint `X† = X* ↾ D : D →ₗ[ℂ] H`. -/
  adj : D →ₗ[ℂ] H
  /-- Formal adjoint identity `⟪X ξ, η⟫_ℂ = ⟪ξ, X† η⟫_ℂ` on `D`. -/
  inner_apply : ∀ ξ η : D, ⟪toLinearMap ξ, (η : H)⟫_ℂ = ⟪(ξ : H), adj η⟫_ℂ

namespace LDH

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}

instance instCoeFun : CoeFun (LDH D) (fun _ ↦ D → H) where
  coe X := X.toLinearMap

@[simp]
theorem coe_mk (T S : D →ₗ[ℂ] H) (h : ∀ ξ η : D, ⟪T ξ, (η : H)⟫_ℂ = ⟪(ξ : H), S η⟫_ℂ) (ξ : D) :
    (mk T S h : D → H) ξ = T ξ := rfl

@[ext]
theorem ext {X Y : LDH D} (h1 : ∀ ξ : D, X ξ = Y ξ) (h2 : ∀ ξ : D, X.adj ξ = Y.adj ξ) :
    X = Y := by
  cases X
  cases Y
  simp only [mk.injEq]
  exact ⟨LinearMap.ext h1, LinearMap.ext h2⟩

/-- On a dense domain `D ≤ H`, an operator `X ∈ ℒ†(D, H)` is uniquely determined by its action on
`D` because `X†` is uniquely determined by `⟪ξ, X† η⟫ = ⟪X ξ, η⟫`. -/
theorem ext_of_dense (hD : Dense (D : Set H)) {X Y : LDH D} (h : ∀ ξ : D, X ξ = Y ξ) :
    X = Y := by
  apply ext h
  intro η
  have horth : ∀ ξ : D, ⟪(ξ : H), X.adj η - Y.adj η⟫_ℂ = 0 := by
    intro ξ
    rw [inner_sub_right, ← X.inner_apply, ← Y.inner_apply, h ξ, sub_self]
  have hcl : ∀ z ∈ closure (D : Set H), ⟪z, X.adj η - Y.adj η⟫_ℂ = 0 := by
    intro z hz
    refine mem_closure_iff_seq_limit.mp hz |> fun ⟨u, huD, hu⟩ ↦ ?_
    have hlim : Filter.Tendsto (fun n ↦ ⟪u n, X.adj η - Y.adj η⟫_ℂ) Filter.atTop
        (nhds ⟪z, X.adj η - Y.adj η⟫_ℂ) :=
      (Continuous.inner continuous_id continuous_const).tendsto z |>.comp hu
    have hzero : (fun n ↦ ⟪u n, X.adj η - Y.adj η⟫_ℂ) = fun _ ↦ 0 := by
      ext n
      exact horth ⟨u n, huD n⟩
    rw [hzero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hself := hcl (X.adj η - Y.adj η) (hD (X.adj η - Y.adj η))
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

/-- View `X ∈ ℒ†(D, H)` as a `LinearPMap` on `H` with domain `D`. -/
@[expose]
def toLinearPMap (X : LDH D) : H →ₗ.[ℂ] H :=
  ⟨D, X.toLinearMap⟩

@[simp]
theorem toLinearPMap_domain (X : LDH D) : X.toLinearPMap.domain = D := rfl

@[simp]
theorem toLinearPMap_apply (X : LDH D) (ξ : D) : X.toLinearPMap ξ = X ξ := rfl

theorem isFormalAdjoint_toLinearPMap (X : LDH D) :
    X.toLinearPMap.IsFormalAdjoint (LDH.mk X.adj X.toLinearMap
      (fun ξ η ↦ by
        rw [← inner_conj_symm, ← X.inner_apply, inner_conj_symm])).toLinearPMap := by
  intro ξ η
  exact X.inner_apply ξ η

instance instZero : Zero (LDH D) where
  zero := ⟨0, 0, fun _ _ ↦ by simp⟩

instance instAdd : Add (LDH D) where
  add X Y := ⟨X.toLinearMap + Y.toLinearMap, X.adj + Y.adj, fun ξ η ↦ by
    simp [inner_add_left, inner_add_right, X.inner_apply, Y.inner_apply]⟩

instance instNeg : Neg (LDH D) where
  neg X := ⟨-X.toLinearMap, -X.adj, fun ξ η ↦ by
    simp [X.inner_apply]⟩

instance instSub : Sub (LDH D) where
  sub X Y := ⟨X.toLinearMap - Y.toLinearMap, X.adj - Y.adj, fun ξ η ↦ by
    simp [inner_sub_left, inner_sub_right, X.inner_apply, Y.inner_apply]⟩

instance instSMul : SMul ℂ (LDH D) where
  smul c X := ⟨c • X.toLinearMap, star c • X.adj, fun ξ η ↦ by
    simp [inner_smul_left, inner_smul_right, X.inner_apply]⟩

instance instStar : Star (LDH D) where
  star X := ⟨X.adj, X.toLinearMap, fun ξ η ↦ by
    rw [← inner_conj_symm, ← X.inner_apply, inner_conj_symm]⟩

@[simp]
theorem zero_apply (ξ : D) : (0 : LDH D) ξ = 0 := rfl

@[simp]
theorem add_apply (X Y : LDH D) (ξ : D) : (X + Y) ξ = X ξ + Y ξ := rfl

@[simp]
theorem neg_apply (X : LDH D) (ξ : D) : (-X) ξ = -X ξ := rfl

@[simp]
theorem sub_apply (X Y : LDH D) (ξ : D) : (X - Y) ξ = X ξ - Y ξ := rfl

@[simp]
theorem smul_apply (c : ℂ) (X : LDH D) (ξ : D) : (c • X) ξ = c • X ξ := rfl

@[simp]
theorem star_apply (X : LDH D) (ξ : D) : (star X : LDH D) ξ = X.adj ξ := rfl

@[simp]
theorem adj_zero : (0 : LDH D).adj = 0 := rfl

@[simp]
theorem adj_add (X Y : LDH D) : (X + Y).adj = X.adj + Y.adj := rfl

@[simp]
theorem adj_neg (X : LDH D) : (-X).adj = -X.adj := rfl

@[simp]
theorem adj_sub (X Y : LDH D) : (X - Y).adj = X.adj - Y.adj := rfl

@[simp]
theorem adj_smul (c : ℂ) (X : LDH D) : (c • X).adj = star c • X.adj := rfl

@[simp]
theorem adj_star (X : LDH D) : (star X).adj = X.toLinearMap := rfl

instance instAddCommGroup : AddCommGroup (LDH D) where
  add_assoc X Y Z := by ext ξ <;> simp [add_assoc]
  zero_add X := by ext ξ <;> simp
  add_zero X := by ext ξ <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel X := by ext ξ <;> simp
  add_comm X Y := by ext ξ <;> simp [add_comm]
  sub_eq_add_neg X Y := by ext ξ <;> simp [sub_eq_add_neg]

instance instModule : Module ℂ (LDH D) where
  one_smul X := by ext ξ <;> simp
  mul_smul c₁ c₂ X := by ext ξ <;> simp [mul_smul]
  smul_zero c := by ext ξ <;> simp
  smul_add c X Y := by ext ξ <;> simp [smul_add]
  add_smul c₁ c₂ X := by ext ξ <;> simp [add_smul]
  zero_smul X := by ext ξ <;> simp

instance instStarAddMonoid : StarAddMonoid (LDH D) where
  star_involutive X := by ext ξ <;> rfl
  star_add X Y := by ext ξ <;> rfl

instance instStarModule : StarModule ℂ (LDH D) where
  star_smul c X := by ext ξ <;> simp

/-- The identity operator `I_D ∈ ℒ†(D, H)` (`main.tex:336`). -/
def idOp (D : Submodule ℂ H) : LDH D where
  toLinearMap := D.subtype
  adj := D.subtype
  inner_apply _ _ := rfl

@[simp]
theorem idOp_apply (ξ : D) : idOp D ξ = (ξ : H) := by rfl

@[simp]
theorem star_idOp : star (idOp D) = idOp D := by rfl

/-- Equation (2.1) (`eqn_wmult`, `main.tex:266-270`): Weak partial multiplication `Z = X₁ □ X₂`
in `ℒ†(D, H)`, characterized on the domain `D` by `⟪Z ξ, η⟫ = ⟪X₂ ξ, X₁† η⟫` for all `ξ, η ∈ D`. -/
@[expose]
def WeakOpMul (X₁ X₂ Z : LDH D) : Prop :=
  ∀ ξ η : D, ⟪Z ξ, (η : H)⟫_ℂ = ⟪X₂ ξ, X₁.adj η⟫_ℂ

theorem weakOpMul_iff {X₁ X₂ Z : LDH D} :
    WeakOpMul X₁ X₂ Z ↔ ∀ ξ η : D, ⟪Z ξ, (η : H)⟫_ℂ = ⟪X₂ ξ, X₁.adj η⟫_ℂ :=
  Iff.rfl

/-- The maximal O\*-algebra `ℒ†(D)` (`main.tex:256, 260`) as a submodule of `ℒ†(D, H)`:
`{X ∈ ℒ†(D, H) : X(D) ⊂ D and X*(D) ⊂ D}`. -/
def LD (D : Submodule ℂ H) : Submodule ℂ (LDH D) where
  carrier := {X : LDH D | (∀ ξ : D, X ξ ∈ D) ∧ (∀ ξ : D, X.adj ξ ∈ D)}
  add_mem' {_ _} hX hY :=
    ⟨fun ξ ↦ D.add_mem (hX.1 ξ) (hY.1 ξ), fun ξ ↦ D.add_mem (hX.2 ξ) (hY.2 ξ)⟩
  zero_mem' := ⟨fun _ ↦ D.zero_mem, fun _ ↦ D.zero_mem⟩
  smul_mem' c {_} hX :=
    ⟨fun ξ ↦ D.smul_mem c (hX.1 ξ), fun ξ ↦ D.smul_mem (star c) (hX.2 ξ)⟩

@[simp]
theorem mem_LD_iff {X : LDH D} :
    X ∈ LD D ↔ (∀ ξ : D, X ξ ∈ D) ∧ (∀ ξ : D, X.adj ξ ∈ D) := by rfl

/-- An operator `X ∈ ℒ†(D, H)` is bounded on `D` if `∃ C ≥ 0, ∀ ξ ∈ D, ‖X ξ‖ ≤ C ‖ξ‖`. -/
@[expose]
def IsBoundedOnDomain (X : LDH D) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : D, ‖X ξ‖ ≤ C * ‖(ξ : H)‖

theorem isBoundedOnDomain_iff {X : LDH D} :
    IsBoundedOnDomain X ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : D, ‖X ξ‖ ≤ C * ‖(ξ : H)‖ :=
  Iff.rfl

/-- The operator norm `sup_{ξ ∈ D, ‖ξ‖ ≤ 1} ‖X ξ‖` of `X ∈ ℒ†(D, H)` on `D`. -/
noncomputable def domainOpNorm (X : LDH D) : ℝ :=
  sSup {r : ℝ | ∃ ξ : D, ‖(ξ : H)‖ ≤ 1 ∧ r = ‖X ξ‖}

theorem domainOpNorm_def (X : LDH D) :
    domainOpNorm X = sSup {r : ℝ | ∃ ξ : D, ‖(ξ : H)‖ ≤ 1 ∧ r = ‖X ξ‖} := by rfl

/-- The bounded O\*-subalgebra `ℒ†(D)_b` (`main.tex:256`) of operators `Y ∈ ℒ†(D)` such that both
`Y` and `Y†` are bounded on `D` (equivalently, `Ȳ` is bounded on `H` when `D` is dense). -/
def LDb (D : Submodule ℂ H) : Submodule ℂ (LDH D) where
  carrier := {Y : LDH D | Y ∈ LD D ∧ IsBoundedOnDomain Y ∧ IsBoundedOnDomain (star Y)}
  add_mem' {X Y} hX hY := by
    refine ⟨(LD D).add_mem hX.1 hY.1, ?_, ?_⟩
    · rcases hX.2.1 with ⟨C₁, hC₁, h1⟩
      rcases hY.2.1 with ⟨C₂, hC₂, h2⟩
      refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun ξ ↦ ?_⟩
      calc
        ‖(X + Y) ξ‖ ≤ ‖X ξ‖ + ‖Y ξ‖ := norm_add_le _ _
        _ ≤ C₁ * ‖(ξ : H)‖ + C₂ * ‖(ξ : H)‖ := add_le_add (h1 ξ) (h2 ξ)
        _ = (C₁ + C₂) * ‖(ξ : H)‖ := by ring
    · rcases hX.2.2 with ⟨C₁, hC₁, h1⟩
      rcases hY.2.2 with ⟨C₂, hC₂, h2⟩
      refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun ξ ↦ ?_⟩
      calc
        ‖(star (X + Y) : LDH D) ξ‖ ≤ ‖(star X : LDH D) ξ‖ + ‖(star Y : LDH D) ξ‖ :=
          norm_add_le _ _
        _ ≤ C₁ * ‖(ξ : H)‖ + C₂ * ‖(ξ : H)‖ := add_le_add (h1 ξ) (h2 ξ)
        _ = (C₁ + C₂) * ‖(ξ : H)‖ := by ring
  zero_mem' := ⟨(LD D).zero_mem, ⟨0, le_rfl, fun _ ↦ by simp⟩, ⟨0, le_rfl, fun _ ↦ by simp⟩⟩
  smul_mem' c {X} hX := by
    refine ⟨(LD D).smul_mem c hX.1, ?_, ?_⟩
    · rcases hX.2.1 with ⟨C, hC, h1⟩
      refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun ξ ↦ ?_⟩
      rw [smul_apply, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h1 ξ) (norm_nonneg c)
    · rcases hX.2.2 with ⟨C, hC, h1⟩
      refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun ξ ↦ ?_⟩
      change ‖star c • (star X : LDH D) ξ‖ ≤ _
      rw [norm_smul, norm_star, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h1 ξ) (norm_nonneg c)

@[simp]
theorem mem_LDb_iff {Y : LDH D} :
    Y ∈ LDb D ↔ Y ∈ LD D ∧ IsBoundedOnDomain Y ∧ IsBoundedOnDomain (star Y) := by rfl

/-- Weak seminorm `r_{ξ, η}(X) = |⟪X ξ | η⟫|` on `ℒ†(D, H)` (`main.tex:282`). -/
noncomputable def weakOpSeminorm (ξ η : D) (X : LDH D) : ℝ :=
  ‖⟪X ξ, (η : H)⟫_ℂ‖

@[simp]
theorem weakOpSeminorm_apply (ξ η : D) (X : LDH D) :
    weakOpSeminorm ξ η X = ‖⟪X ξ, (η : H)⟫_ℂ‖ := by rfl

/-- Strong seminorm `p_ξ(X) = ‖X ξ‖` on `ℒ†(D, H)` (`main.tex:285`). -/
noncomputable def strongOpSeminorm (ξ : D) (X : LDH D) : ℝ :=
  ‖X ξ‖

@[simp]
theorem strongOpSeminorm_apply (ξ : D) (X : LDH D) :
    strongOpSeminorm ξ X = ‖X ξ‖ := by rfl

/-- Strong\* seminorm `p*_ξ(X) = max {‖X ξ‖, ‖X† ξ‖}` on `ℒ†(D, H)` (`main.tex:289`). -/
noncomputable def strongStarOpSeminorm (ξ : D) (X : LDH D) : ℝ :=
  max ‖X ξ‖ ‖(star X : LDH D) ξ‖

@[simp]
theorem strongStarOpSeminorm_apply (ξ : D) (X : LDH D) :
    strongStarOpSeminorm ξ X = max ‖X ξ‖ ‖(star X : LDH D) ξ‖ := by rfl

/-- A subset `ℬ ⊆ D` is bounded in the graph topology `t_†` (`main.tex:300-302`) if
`sup_{ξ ∈ ℬ} ‖X ξ‖ < ∞` for every `X ∈ ℒ†(D, H)`. -/
@[expose]
def IsGraphBounded (B : Set D) : Prop :=
  BddAbove (Set.image (fun ξ : D ↦ ‖(ξ : H)‖) B) ∧
    ∀ X : LDH D, BddAbove (Set.image (fun ξ : D ↦ ‖X ξ‖) B)

theorem isGraphBounded_iff {B : Set D} :
    IsGraphBounded B ↔
      BddAbove (Set.image (fun ξ : D ↦ ‖(ξ : H)‖) B) ∧
        ∀ X : LDH D, BddAbove (Set.image (fun ξ : D ↦ ‖X ξ‖) B) :=
  Iff.rfl

/-- Uniform seminorm `p_ℬ(X) = sup_{ξ, η ∈ ℬ} |⟪X ξ | η⟫|` for `tt_u` (`main.tex:307`). -/
noncomputable def unifWeakOpSeminorm (B : Set D) (X : LDH D) : ℝ :=
  sSup (Set.image2 (fun ξ η : D ↦ ‖⟪X ξ, (η : H)⟫_ℂ‖) B B)

theorem unifWeakOpSeminorm_def (B : Set D) (X : LDH D) :
    unifWeakOpSeminorm B X = sSup (Set.image2 (fun ξ η : D ↦ ‖⟪X ξ, (η : H)⟫_ℂ‖) B B) := by rfl

/-- Uniform seminorm `p^ℬ(X) = sup_{ξ ∈ ℬ} ‖X ξ‖` for `tt^u` (`main.tex:309`). -/
noncomputable def unifStrongOpSeminorm (B : Set D) (X : LDH D) : ℝ :=
  sSup (Set.image (fun ξ : D ↦ ‖X ξ‖) B)

theorem unifStrongOpSeminorm_def (B : Set D) (X : LDH D) :
    unifStrongOpSeminorm B X = sSup (Set.image (fun ξ : D ↦ ‖X ξ‖) B) := by rfl

/-- Uniform seminorm `p^ℬ_*(X) = max {p^ℬ(X), p^ℬ(X†)}` for `tt^u_*` (`main.tex:311`). -/
noncomputable def unifStrongStarOpSeminorm (B : Set D) (X : LDH D) : ℝ :=
  max (unifStrongOpSeminorm B X) (unifStrongOpSeminorm B (star X))

theorem unifStrongStarOpSeminorm_def (B : Set D) (X : LDH D) :
    unifStrongStarOpSeminorm B X =
      max (unifStrongOpSeminorm B X) (unifStrongOpSeminorm B (star X)) := by rfl

end LDH

/-! ## Definition 2.2: *-Representations and qu*-Representations -/

/-- Definition 2.2 (`defn_starrep`, `main.tex:323-338`): A *\*-representation* of a quasi
\*-algebra `(A, A₀)` on a dense domain `D_π` of a Hilbert space `H_π` is a linear map
`π : A →ₗ[ℂ] ℒ†(D_π, H_π)` such that:
(i) `π(a*) = π(a)†` for all `a ∈ A`;
(ii) for all `a ∈ A` and `x ∈ A₀`, `π(a) □ π(x)` is well-defined and equal to `π(a x)`. -/
structure StarRepresentation (B : Type u) [AddCommGroup B] [Module ℂ B]
    [StarAddMonoid B] [StarModule ℂ B] (B₀ : Submodule ℂ B) [QuasiStarAlgebra B B₀]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (D : Submodule ℂ H) where
  /-- The underlying linear map `π : A →ₗ[ℂ] ℒ†(D, H)`. -/
  toLinearMap : B →ₗ[ℂ] LDH D
  /-- Density of the domain `D` in `H`. -/
  dense_domain : Dense (D : Set H)
  /-- (i) `π(a*) = π(a)†` for all `a ∈ A`. -/
  map_star' : ∀ a : B, toLinearMap (star a) = star (toLinearMap a)
  /-- (ii) `π(a) □ π(x) = π(a x)` for all `a ∈ A` and `x ∈ A₀`. -/
  map_qrmul' : ∀ (a : B) (x : B₀),
    LDH.WeakOpMul (toLinearMap a) (toLinearMap (x : B)) (toLinearMap (qrmul a x))

namespace StarRepresentation

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}

instance instCoeFun [QuasiStarAlgebra A A₀] :
    CoeFun (StarRepresentation A A₀ D) (fun _ ↦ A → LDH D) where
  coe π := π.toLinearMap

@[simp]
theorem map_add [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D) (a b : A) :
    π (a + b) = π a + π b :=
  π.toLinearMap.map_add a b

@[simp]
theorem map_zero [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D) :
    π 0 = 0 :=
  π.toLinearMap.map_zero

@[simp]
theorem map_neg [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D) (a : A) :
    π (-a) = -π a :=
  π.toLinearMap.map_neg a

@[simp]
theorem map_sub [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D) (a b : A) :
    π (a - b) = π a - π b :=
  π.toLinearMap.map_sub a b

theorem map_smul [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D) (c : ℂ) (a : A) :
    π (c • a) = c • π a :=
  π.toLinearMap.map_smul c a

@[simp]
theorem map_star [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D) (a : A) :
    π (star a) = star (π a) :=
  π.map_star' a

theorem map_qrmul [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D) (a : A) (x : A₀) :
    LDH.WeakOpMul (π a) (π (x : A)) (π (qrmul a x)) :=
  π.map_qrmul' a x

/-- A \*-representation `π` of a unital quasi \*-algebra is *unital* (`main.tex:335-337`) if
`π(e) = I_{D_π}`. -/
@[expose]
def IsUnital [UnitalQuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D) : Prop :=
  π (qunit A A₀ : A) = LDH.idOp D

theorem isUnital_iff [UnitalQuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D) :
    π.IsUnital ↔ π (qunit A A₀ : A) = LDH.idOp D :=
  Iff.rfl

/-- A \*-representation `π` is a *qu\*-representation* (`main.tex:340-341`) if `π(A₀) ⊆ ℒ†(D_π)`. -/
@[expose]
def IsQuStar [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D) : Prop :=
  ∀ x : A₀, π (x : A) ∈ LDH.LD D

theorem isQuStar_iff [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D) :
    π.IsQuStar ↔ ∀ x : A₀, π (x : A) ∈ LDH.LD D :=
  Iff.rfl

/-- A \*-representation `π` is *bounded* (`main.tex:345-346`) if `π(a)` is a bounded operator on
`D_π` for every `a ∈ A`. -/
@[expose]
def IsBounded [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D) : Prop :=
  ∀ a : A, LDH.IsBoundedOnDomain (π a)

theorem isBounded_iff [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D) :
    π.IsBounded ↔ ∀ a : A, LDH.IsBoundedOnDomain (π a) :=
  Iff.rfl

/-- A vector `ξ ∈ D_π` is *cyclic* for `π` (`main.tex:402-403`) if `π(A₀) ξ` is dense in `H_π`. -/
@[expose]
def IsCyclicVector [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D) (ξ : D) : Prop :=
  Dense (Set.range (fun x : A₀ ↦ (π (x : A)) ξ))

theorem isCyclicVector_iff [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D) (ξ : D) :
    π.IsCyclicVector ξ ↔ Dense (Set.range (fun x : A₀ ↦ (π (x : A)) ξ)) :=
  Iff.rfl

end StarRepresentation

end Papers.arxiv_2304_05725
