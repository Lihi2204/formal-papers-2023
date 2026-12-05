module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Abramov, Olga Liivapuu, "Transposed
   Poisson superalgebra", arXiv:2311.02604 (v1), https://arxiv.org/abs/2311.02604. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02604.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-! # Classification of (1,1)-Dimensional Transposed Poisson Superalgebras
Formalization of Section 3 of Abramov & Liivapuu (`arXiv:2311.02604v1`) under standard Lean
axioms: canonical `(1,1)` superspace `SuperVec11`, parameterized model `Model11 p`, structure
extraction, Lie and transposed Poisson classifications, non-equivalence, and errata witnesses. -/

public section

namespace Papers.arxiv_2311_02604

open Superalgebra

/-! ### 1. Canonical `(1,1)` Superspace -/

/-- Canonical `(1,1)`-dimensional complex superspace with even and odd coordinates. -/
@[ext]
structure SuperVec11 where
  /-- Even coordinate (coefficient of `e₀`). -/
  even : ℂ
  /-- Odd coordinate (coefficient of `e₁`). -/
  odd : ℂ

instance instAddCommGroupSuperVec11 : AddCommGroup SuperVec11 where
  add x y := ⟨x.even + y.even, x.odd + y.odd⟩; zero := ⟨0, 0⟩; neg x := ⟨-x.even, -x.odd⟩
  sub x y := ⟨x.even - y.even, x.odd - y.odd⟩
  nsmul n x := ⟨n • x.even, n • x.odd⟩; zsmul n x := ⟨n • x.even, n • x.odd⟩
  add_assoc _ _ _ := (by ext <;> apply add_assoc); zero_add _ := (by ext <;> apply zero_add)
  add_zero _ := (by ext <;> apply add_zero); neg_add_cancel _ := (by ext <;> apply neg_add_cancel)
  nsmul_zero _ := (by ext <;> apply zero_nsmul); add_comm _ _ := (by ext <;> apply add_comm)
  nsmul_succ _ _ := (by ext <;> apply succ_nsmul); zsmul_zero' _ := (by ext <;> apply zero_zsmul)
  zsmul_succ' _ _ := (by ext <;> apply SubNegMonoid.zsmul_succ')
  zsmul_neg' _ _ := (by ext <;> apply SubNegMonoid.zsmul_neg')
  sub_eq_add_neg _ _ := (by ext <;> apply sub_eq_add_neg)

instance instModuleSuperVec11 : Module ℂ SuperVec11 where
  smul c x := ⟨c * x.even, c * x.odd⟩; one_smul _ := (by ext <;> apply one_mul)
  mul_smul _ _ _ := (by ext <;> apply mul_assoc); smul_zero _ := (by ext <;> apply mul_zero)
  smul_add _ _ _ := (by ext <;> apply mul_add); add_smul _ _ _ := (by ext <;> apply add_mul)
  zero_smul _ := (by ext <;> apply zero_mul)

namespace SuperVec11
@[simp, grind =] theorem add_even (x y : SuperVec11) : (x + y).even = x.even + y.even := by rfl
@[simp, grind =] theorem add_odd (x y : SuperVec11) : (x + y).odd = x.odd + y.odd := by rfl
@[simp, grind =] theorem smul_even (c : ℂ) (x : SuperVec11) : (c • x).even = c * x.even := by rfl
@[simp, grind =] theorem smul_odd (c : ℂ) (x : SuperVec11) : (c • x).odd = c * x.odd := by rfl
/-- Standard even basis vector `e₀ = (1, 0)` of `SuperVec11`. -/
def e0 : SuperVec11 := ⟨1, 0⟩
/-- Standard odd basis vector `e₁ = (0, 1)` of `SuperVec11`. -/
def e1 : SuperVec11 := ⟨0, 1⟩
@[simp, grind =] theorem e0_even : e0.even = 1 := by rfl
@[simp, grind =] theorem e0_odd : e0.odd = 0 := by rfl
@[simp, grind =] theorem e1_even : e1.even = 0 := by rfl
@[simp, grind =] theorem e1_odd : e1.odd = 1 := by rfl
/-- Decomposition of any element of `SuperVec11` in the basis `{e₀, e₁}`. -/
theorem mk_even_odd (x : SuperVec11) : x = x.even • e0 + x.odd • e1 := by ext <;> simp
/-- Linear equivalence from `SuperVec11` to `ℂ × ℂ`. -/
def toProd : SuperVec11 ≃ₗ[ℂ] ℂ × ℂ where
  toFun x := (x.even, x.odd); invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp, grind =] theorem toProd_apply (x : SuperVec11) : toProd x = (x.even, x.odd) := by rfl
end SuperVec11

/-- Canonical `ZMod 2`-grading on `SuperVec11` (`odd = 0` for even, `even = 0` for odd). -/
def grading11 : ZMod 2 → Submodule ℂ SuperVec11 :=
  comapGrading (prodGrading ℂ ℂ ℂ) SuperVec11.toProd
/-- Definitional unfolding of `grading11`. -/
theorem grading11_def : grading11 = comapGrading (prodGrading ℂ ℂ ℂ) SuperVec11.toProd := by rfl
@[simp, grind =] theorem mem_grading11_zero_iff {x : SuperVec11} : x ∈ grading11 0 ↔ x.odd = 0 := by
  rw [grading11_def, mem_comapGrading_iff, mem_prodGrading_zero_iff, SuperVec11.toProd_apply]
@[simp, grind =] theorem mem_grading11_one_iff {x : SuperVec11} : x ∈ grading11 1 ↔ x.even = 0 := by
  rw [grading11_def, mem_comapGrading_iff, mem_prodGrading_one_iff, SuperVec11.toProd_apply]
instance instDecompositionGrading11 : DirectSum.Decomposition grading11 := by
  rw [grading11_def]; exact instDecompositionComapGrading (prodGrading ℂ ℂ ℂ) SuperVec11.toProd
theorem e0_mem_grading11 : SuperVec11.e0 ∈ grading11 0 := by simp
theorem e1_mem_grading11 : SuperVec11.e1 ∈ grading11 1 := by simp

private lemma finrank_eq_one_of_coord {M : Type*} [AddCommGroup M] [Module ℂ M]
    {S : Submodule ℂ M} (e : M) (he : e ∈ S) (f : M → ℂ) (hinv : ∀ x ∈ S, f x • e = x)
    (hfa : ∀ x y, f (x + y) = f x + f y := by intros; rfl)
    (hfs : ∀ (c : ℂ) x, f (c • x) = c * f x := by intros; rfl)
    (hfe : f e = 1 := by rfl) : Module.finrank ℂ ↥S = 1 := by
  let eqv : ↥S ≃ₗ[ℂ] ℂ :=
    { toFun x := f x.1, invFun c := ⟨c • e, S.smul_mem c he⟩
      left_inv x := Subtype.ext (hinv x.1 x.2), right_inv c := by dsimp only; rw [hfs, hfe, mul_one]
      map_add' _ _ := hfa _ _, map_smul' _ _ := hfs _ _ }
  rw [eqv.finrank_eq, Module.finrank_self]

theorem finrank_grading11_zero : Module.finrank ℂ ↥(grading11 0) = 1 :=
  finrank_eq_one_of_coord SuperVec11.e0 e0_mem_grading11 SuperVec11.even fun _ hx ↦
    SuperVec11.ext (mul_one _) (by simp [mem_grading11_zero_iff.mp hx])
theorem finrank_grading11_one : Module.finrank ℂ ↥(grading11 1) = 1 :=
  finrank_eq_one_of_coord SuperVec11.e1 e1_mem_grading11 SuperVec11.odd fun _ hx ↦
    SuperVec11.ext (by simp [mem_grading11_one_iff.mp hx]) (mul_one _)

/-! ### 2. Parameterized `(1,1)` Associative Superalgebra and Lie Superalgebra Carrier -/

/-- Structure constants `(a, b, α, β)` for a `(1,1)`-dimensional associative supercommutative
complex algebra and Lie superalgebra in a basis `{e₀, e₁}`. -/
@[ext]
structure Params11 where
  /-- Coefficient `a` in `e₀ * e₀ = a • e₀`. -/
  a : ℂ
  /-- Coefficient `b` in `e₀ * e₁ = e₁ * e₀ = b • e₁`. -/
  b : ℂ
  /-- Coefficient `α` in `[e₀, e₁] = α • e₁`. -/
  alpha : ℂ
  /-- Coefficient `β` in `[e₁, e₁] = β • e₀`. -/
  beta : ℂ
  /-- Associativity condition `b ^ 2 = a * b`. -/
  assoc : b ^ 2 = a * b
  /-- Graded Jacobi condition `α * β = 0`. -/
  jacobi : alpha * beta = 0

/-- The `(1,1)`-dimensional complex superspace carrying multiplication and superbracket `p`. -/
@[ext]
structure Model11 (p : Params11) where
  /-- Even coordinate (coefficient of `e₀`). -/
  even : ℂ
  /-- Odd coordinate (coefficient of `e₁`). -/
  odd : ℂ

instance instNonUnitalRingModel11 (p : Params11) : NonUnitalRing (Model11 p) where
  add x y := ⟨x.even + y.even, x.odd + y.odd⟩; zero := ⟨0, 0⟩; neg x := ⟨-x.even, -x.odd⟩
  sub x y := ⟨x.even - y.even, x.odd - y.odd⟩
  nsmul n x := ⟨n • x.even, n • x.odd⟩; zsmul n x := ⟨n • x.even, n • x.odd⟩
  mul x y := ⟨p.a * x.even * y.even, p.b * (x.even * y.odd + x.odd * y.even)⟩
  add_assoc _ _ _ := (by ext <;> apply add_assoc); zero_add _ := (by ext <;> apply zero_add)
  add_zero _ := (by ext <;> apply add_zero); neg_add_cancel _ := (by ext <;> apply neg_add_cancel)
  nsmul_zero _ := (by ext <;> apply zero_nsmul); add_comm _ _ := (by ext <;> apply add_comm)
  nsmul_succ _ _ := (by ext <;> apply succ_nsmul); zsmul_zero' _ := (by ext <;> apply zero_zsmul)
  zsmul_succ' _ _ := (by ext <;> apply SubNegMonoid.zsmul_succ')
  zsmul_neg' _ _ := (by ext <;> apply SubNegMonoid.zsmul_neg')
  sub_eq_add_neg _ _ := (by ext <;> apply sub_eq_add_neg)
  left_distrib x y z := Model11.ext (mul_add (p.a * x.even) y.even z.even)
    (by change p.b * (x.even * (y.odd + z.odd) + x.odd * (y.even + z.even)) =
          p.b * (x.even * y.odd + x.odd * y.even) + p.b * (x.even * z.odd + x.odd * z.even)
        ring)
  right_distrib x y z := Model11.ext
    ((congrArg (· * z.even) (mul_add p.a x.even y.even)).trans (add_mul _ _ _))
    (by change p.b * ((x.even + y.even) * z.odd + (x.odd + y.odd) * z.even) =
          p.b * (x.even * z.odd + x.odd * z.even) + p.b * (y.even * z.odd + y.odd * z.even)
        ring)
  zero_mul _ := Model11.ext (by change p.a * 0 * _ = 0; ring)
    (by change p.b * (0 * _ + 0 * _) = 0; ring)
  mul_zero _ := Model11.ext (by change p.a * _ * 0 = 0; ring)
    (by change p.b * (_ * 0 + _ * 0) = 0; ring)
  mul_assoc x y z := Model11.ext
    (by change p.a * (p.a * x.even * y.even) * z.even = p.a * x.even * (p.a * y.even * z.even)
        ring)
    (by change p.b * (p.a * x.even * y.even * z.odd + p.b * (x.even * y.odd + x.odd * y.even) *
          z.even) = p.b * (x.even * (p.b * (y.even * z.odd + y.odd * z.even)) +
          x.odd * (p.a * y.even * z.even))
        linear_combination (x.odd * y.even * z.even - x.even * y.even * z.odd) * p.assoc)

instance instModuleModel11 (p : Params11) : Module ℂ (Model11 p) where
  smul c x := ⟨c * x.even, c * x.odd⟩; one_smul _ := (by ext <;> apply one_mul)
  mul_smul _ _ _ := (by ext <;> apply mul_assoc); smul_zero _ := (by ext <;> apply mul_zero)
  smul_add _ _ _ := (by ext <;> apply mul_add); add_smul _ _ _ := (by ext <;> apply add_mul)
  zero_smul _ := (by ext <;> apply zero_mul)

namespace Model11
variable {p : Params11}
@[simp, grind =] theorem zero_even : (0 : Model11 p).even = 0 := by rfl
@[simp, grind =] theorem zero_odd : (0 : Model11 p).odd = 0 := by rfl
@[simp, grind =] theorem add_even (x y : Model11 p) : (x + y).even = x.even + y.even := by rfl
@[simp, grind =] theorem add_odd (x y : Model11 p) : (x + y).odd = x.odd + y.odd := by rfl
@[simp, grind =] theorem neg_even (x : Model11 p) : (-x).even = -x.even := by rfl
@[simp, grind =] theorem neg_odd (x : Model11 p) : (-x).odd = -x.odd := by rfl
@[simp, grind =] theorem smul_even (c : ℂ) (x : Model11 p) : (c • x).even = c * x.even := by rfl
@[simp, grind =] theorem smul_odd (c : ℂ) (x : Model11 p) : (c • x).odd = c * x.odd := by rfl
@[simp, grind =] theorem mul_even (x y : Model11 p) : (x * y).even = p.a * x.even * y.even := by rfl
@[simp, grind =] theorem mul_odd (x y : Model11 p) :
    (x * y).odd = p.b * (x.even * y.odd + x.odd * y.even) := by rfl
/-- Standard even basis vector `e₀ = (1, 0)` of `Model11 p`. -/
def e0 : Model11 p := ⟨1, 0⟩
/-- Standard odd basis vector `e₁ = (0, 1)` of `Model11 p`. -/
def e1 : Model11 p := ⟨0, 1⟩
@[simp, grind =] theorem e0_even : (e0 : Model11 p).even = 1 := by rfl
@[simp, grind =] theorem e0_odd : (e0 : Model11 p).odd = 0 := by rfl
@[simp, grind =] theorem e1_even : (e1 : Model11 p).even = 0 := by rfl
@[simp, grind =] theorem e1_odd : (e1 : Model11 p).odd = 1 := by rfl
@[simp] theorem e0_ne_zero : (e0 : Model11 p) ≠ 0 := fun h ↦ one_ne_zero (congrArg even h)
@[simp] theorem e1_ne_zero : (e1 : Model11 p) ≠ 0 := fun h ↦ one_ne_zero (congrArg odd h)
/-- Decomposition of any element of `Model11 p` in the basis `{e₀, e₁}`. -/
theorem mk_even_odd (x : Model11 p) : x = x.even • e0 + x.odd • e1 := by ext <;> simp
/-- Linear equivalence from `Model11 p` to `SuperVec11`. -/
def toSuperVec11 (p : Params11) : Model11 p ≃ₗ[ℂ] SuperVec11 where
  toFun x := ⟨x.even, x.odd⟩; invFun x := ⟨x.even, x.odd⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp, grind =]
theorem toSuperVec11_apply (x : Model11 p) : toSuperVec11 p x = ⟨x.even, x.odd⟩ := by rfl
@[simp, grind =] theorem e0_mul_e0 : (e0 : Model11 p) * e0 = p.a • e0 := by ext <;> simp
@[simp, grind =] theorem e0_mul_e1 : (e0 : Model11 p) * e1 = p.b • e1 := by ext <;> simp
@[simp, grind =] theorem e1_mul_e0 : (e1 : Model11 p) * e0 = p.b • e1 := by ext <;> simp
@[simp, grind =] theorem e1_mul_e1 : (e1 : Model11 p) * e1 = 0 := by ext <;> simp
end Model11

instance instIsScalarTowerModel11 (p : Params11) : IsScalarTower ℂ (Model11 p) (Model11 p) :=
  ⟨fun _ _ _ ↦ Model11.ext (by simp; ring) (by simp; ring)⟩
instance instSMulCommClassModel11 (p : Params11) : SMulCommClass ℂ (Model11 p) (Model11 p) :=
  ⟨fun _ _ _ ↦ Model11.ext (by simp; ring) (by simp; ring)⟩

/-- Canonical `ZMod 2`-grading on `Model11 p` (`odd = 0` for even, `even = 0` for odd). -/
def model11Grading (p : Params11) : ZMod 2 → Submodule ℂ (Model11 p) :=
  comapGrading grading11 (Model11.toSuperVec11 p)
/-- Definitional unfolding of `model11Grading`. -/
theorem model11Grading_def (p : Params11) :
    model11Grading p = comapGrading grading11 (Model11.toSuperVec11 p) := by rfl
@[simp, grind =] theorem mem_model11Grading_zero_iff {p : Params11} {x : Model11 p} :
    x ∈ model11Grading p 0 ↔ x.odd = 0 := by
  rw [model11Grading_def, mem_comapGrading_iff, mem_grading11_zero_iff, Model11.toSuperVec11_apply]
@[simp, grind =] theorem mem_model11Grading_one_iff {p : Params11} {x : Model11 p} :
    x ∈ model11Grading p 1 ↔ x.even = 0 := by
  rw [model11Grading_def, mem_comapGrading_iff, mem_grading11_one_iff, Model11.toSuperVec11_apply]
instance instDecompositionModel11Grading (p : Params11) :
    DirectSum.Decomposition (model11Grading p) := by
  rw [model11Grading_def]; exact instDecompositionComapGrading grading11 (Model11.toSuperVec11 p)
theorem e0_mem_model11Grading {p} : (Model11.e0 : Model11 p) ∈ model11Grading p 0 := by simp
theorem e1_mem_model11Grading {p} : (Model11.e1 : Model11 p) ∈ model11Grading p 1 := by simp

instance instGradedMulModel11Grading (p : Params11) : SetLike.GradedMul (model11Grading p) where
  mul_mem {i j _ _} hx hy := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    · simp only [mem_model11Grading_zero_iff, mem_model11Grading_one_iff,
        show (1 : ZMod 2) + 1 = 0 by decide, add_zero, zero_add] at hx hy ⊢
      simp only [Model11.mul_even, Model11.mul_odd, hx, hy]; ring

instance instIsNonUnitalSuperCommutativeModel11 (p : Params11) :
    IsNonUnitalSuperCommutative (model11Grading p) where
  mul_comm_koszul {i j _ _} hx hy := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    · simp only [mem_model11Grading_zero_iff, mem_model11Grading_one_iff] at hx hy
      simp only [koszulSign_smul_eq_ite, zero_ne_one, and_false, false_and, and_self, ↓reduceIte]
      ext <;> (simp only [Model11.mul_even, Model11.mul_odd, Model11.neg_even, Model11.neg_odd,
        hx, hy]; ring)

instance instLieSuperalgebraModel11 (p : Params11) : LieSuperalgebra ℂ (model11Grading p) where
  bracket := LinearMap.mk₂ ℂ
    (fun x y ↦ ⟨p.beta * (x.odd * y.odd), p.alpha * (x.even * y.odd - x.odd * y.even)⟩)
    (fun _ _ _ ↦ by ext <;> simp <;> ring) (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring) (fun _ _ _ ↦ by ext <;> simp <;> ring)
  bracket_mem_grading {i j _ _} hx hy := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    · simp only [mem_model11Grading_zero_iff, mem_model11Grading_one_iff,
        show (1 : ZMod 2) + 1 = 0 by decide, add_zero, zero_add] at hx hy ⊢
      simp only [LinearMap.mk₂_apply, hx, hy]; ring
  bracket_skew {i j _ _} hx hy := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    · simp only [mem_model11Grading_zero_iff, mem_model11Grading_one_iff] at hx hy
      simp only [koszulSign_smul_eq_ite, zero_ne_one, and_false, false_and, and_self, ↓reduceIte]
      ext <;> (simp only [LinearMap.mk₂_apply, Model11.neg_even, Model11.neg_odd, hx, hy]; ring)
  bracket_jacobi {i j _ _} _ hx hy := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases mul_eq_zero.mp p.jacobi with hp | hp <;>
    · simp only [mem_model11Grading_zero_iff, mem_model11Grading_one_iff] at hx hy
      simp only [koszulSign_smul_eq_ite, zero_ne_one, and_false, false_and, and_self, ↓reduceIte]
      ext <;> (simp only [LinearMap.mk₂_apply, Model11.add_even, Model11.add_odd,
        Model11.neg_even, Model11.neg_odd, hx, hy, hp]; ring)

namespace Model11
variable {p : Params11}
@[simp, grind =] theorem bracket_even (x y : Model11 p) :
    (LieSuperalgebra.bracket (model11Grading p) x y).even = p.beta * (x.odd * y.odd) := by rfl
@[simp, grind =] theorem bracket_odd (x y : Model11 p) :
    (LieSuperalgebra.bracket (model11Grading p) x y).odd =
      p.alpha * (x.even * y.odd - x.odd * y.even) := by rfl
@[simp, grind =] theorem bracket_e0_e0 :
    LieSuperalgebra.bracket (model11Grading p) (e0 : Model11 p) e0 = 0 := by ext <;> simp
@[simp, grind =] theorem bracket_e0_e1 :
    LieSuperalgebra.bracket (model11Grading p) (e0 : Model11 p) e1 = p.alpha • e1 := by ext <;> simp
@[simp, grind =] theorem bracket_e1_e0 : LieSuperalgebra.bracket (model11Grading p)
    (e1 : Model11 p) e0 = (-p.alpha) • e1 := by ext <;> simp
@[simp, grind =] theorem bracket_e1_e1 :
    LieSuperalgebra.bracket (model11Grading p) (e1 : Model11 p) e1 = p.beta • e0 := by ext <;> simp
end Model11

theorem finrank_model11Grading_zero (p : Params11) : Module.finrank ℂ ↥(model11Grading p 0) = 1 :=
  finrank_eq_one_of_coord Model11.e0 e0_mem_model11Grading Model11.even fun _ hx ↦
    Model11.ext (mul_one _) (by simp [mem_model11Grading_zero_iff.mp hx])
theorem finrank_model11Grading_one (p : Params11) : Module.finrank ℂ ↥(model11Grading p 1) = 1 :=
  finrank_eq_one_of_coord Model11.e1 e1_mem_model11Grading Model11.odd fun _ hx ↦
    Model11.ext (by simp [mem_model11Grading_one_iff.mp hx]) (mul_one _)

/-! ### 3. Compatibility Criterion and Canonical Families -/

/-- Compatibility criterion for `Model11 p`: `α * (a - b) = 0`, `b * β = 0`, `(a - b) * β = 0`. -/
theorem isTransposedPoissonSuperalgebra_model11_iff (p : Params11) :
    IsTransposedPoissonSuperalgebra ℂ (model11Grading p) ↔
      p.alpha * (p.a - p.b) = 0 ∧ p.b * p.beta = 0 ∧ (p.a - p.b) * p.beta = 0 := by
  constructor
  · intro hP
    let m0 := e0_mem_model11Grading (p := p); let m1 := e1_mem_model11Grading (p := p)
    have h010 := congrArg Model11.odd (hP.transposed_compat Model11.e1 m0 m0)
    have h011 := congrArg Model11.even (hP.transposed_compat Model11.e1 m0 m1)
    have h110 := congrArg Model11.even (hP.transposed_compat Model11.e1 m1 m0)
    open Model11 in simp only [bracket_e0_e1, bracket_e1_e1, e0_mul_e0, e0_mul_e1, e1_mul_e0,
      e1_mul_e1, mul_smul_comm, two_nsmul, koszulSign_zero_left, koszulSign_zero_right, one_smul,
      map_smul, LinearMap.smul_apply, map_zero, smul_zero, add_zero, mul_one, zero_even,
      add_even, add_odd, smul_even, smul_odd, e0_even, e1_odd] at h010 h011 h110
    exact ⟨by linear_combination -h010, by linear_combination -h011,
      by linear_combination h110 / 2⟩
  · rintro ⟨hα, hbβ, habβ⟩
    rw [isTransposedPoissonSuperalgebra_iff_homogeneous]; intro i j k x y z hx hy hz
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases eq_zero_or_eq_one k with rfl | rfl <;>
    · simp only [mem_model11Grading_zero_iff, mem_model11Grading_one_iff] at hx hy hz
      simp only [koszulSign_smul_eq_ite, zero_ne_one, and_false, false_and, and_self, ↓reduceIte,
        two_nsmul]
      ext <;> simp only [Model11.add_even, Model11.add_odd, Model11.neg_even, Model11.neg_odd,
        Model11.mul_even, Model11.mul_odd, Model11.bracket_even, Model11.bracket_odd] <;>
        rw [hx, hy, hz] <;> first
          | ring1 | linear_combination z.even * x.odd * y.even * hα
          | linear_combination -(z.even * x.even * y.odd) * hα
          | linear_combination z.odd * x.odd * y.even * hbβ
          | linear_combination -(z.odd * x.even * y.odd) * hbβ
          | linear_combination 2 * z.odd * x.odd * y.odd * hbβ
          | linear_combination 2 * z.even * x.odd * y.odd * habβ

/-- Equivalent form separating `a * β = 0` and `b * β = 0`. -/
theorem isTransposedPoissonSuperalgebra_model11_iff' (p : Params11) :
    IsTransposedPoissonSuperalgebra ℂ (model11Grading p) ↔
      p.alpha * (p.a - p.b) = 0 ∧ p.a * p.beta = 0 ∧ p.b * p.beta = 0 := by
  rw [isTransposedPoissonSuperalgebra_model11_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linear_combination h2 + h3, h2⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, by linear_combination h2 - h3⟩⟩

/-- Parameter constructor for Case I (`α = 0, β = 0`, abelian Lie superalgebra). -/
def caseIParams (a b : ℂ) (hab : b ^ 2 = a * b := by norm_num) : Params11 :=
  ⟨a, b, 0, 0, hab, mul_zero 0⟩
/-- Parameter constructor for Case II (`α = 0, β = 1`). -/
def caseIIParams (a b : ℂ) (hab : b ^ 2 = a * b := by norm_num) : Params11 :=
  ⟨a, b, 0, 1, hab, zero_mul 1⟩
/-- Parameter constructor for Case III (`α = 1, β = 0`, `a = b`). -/
def caseIIIParams (a : ℂ) : Params11 := ⟨a, a, 1, 0, by ring, mul_zero 1⟩
/-- Erroneous displayed formula in Case II (`a = 1, b = 0, α = 0, β = 1`). -/
def caseIIDisplayedParams : Params11 := ⟨1, 0, 0, 1, by norm_num, by norm_num⟩

@[simp] theorem caseIParams_a (a b : ℂ) (h) : (caseIParams a b h).a = a := by rfl
@[simp] theorem caseIParams_b (a b : ℂ) (h) : (caseIParams a b h).b = b := by rfl
@[simp] theorem caseIParams_alpha (a b : ℂ) (h) : (caseIParams a b h).alpha = 0 := by rfl
@[simp] theorem caseIParams_beta (a b : ℂ) (h) : (caseIParams a b h).beta = 0 := by rfl
@[simp] theorem caseIIParams_a (a b : ℂ) (h) : (caseIIParams a b h).a = a := by rfl
@[simp] theorem caseIIParams_b (a b : ℂ) (h) : (caseIIParams a b h).b = b := by rfl
@[simp] theorem caseIIParams_alpha (a b : ℂ) (h) : (caseIIParams a b h).alpha = 0 := by rfl
@[simp] theorem caseIIParams_beta (a b : ℂ) (h) : (caseIIParams a b h).beta = 1 := by rfl
@[simp] theorem caseIIIParams_a (a : ℂ) : (caseIIIParams a).a = a := by rfl
@[simp] theorem caseIIIParams_b (a : ℂ) : (caseIIIParams a).b = a := by rfl
@[simp] theorem caseIIIParams_alpha (a : ℂ) : (caseIIIParams a).alpha = 1 := by rfl
@[simp] theorem caseIIIParams_beta (a : ℂ) : (caseIIIParams a).beta = 0 := by rfl
@[simp] theorem caseIIDisplayedParams_a : caseIIDisplayedParams.a = 1 := by rfl
@[simp] theorem caseIIDisplayedParams_b : caseIIDisplayedParams.b = 0 := by rfl
@[simp] theorem caseIIDisplayedParams_alpha : caseIIDisplayedParams.alpha = 0 := by rfl
@[simp] theorem caseIIDisplayedParams_beta : caseIIDisplayedParams.beta = 1 := by rfl

theorem isTransposedPoissonSuperalgebra_caseI (a b : ℂ) (hab : b ^ 2 = a * b) :
    IsTransposedPoissonSuperalgebra ℂ (model11Grading (caseIParams a b hab)) := by
  rw [isTransposedPoissonSuperalgebra_model11_iff]; simp
theorem isTransposedPoissonSuperalgebra_caseII_00 :
    IsTransposedPoissonSuperalgebra ℂ (model11Grading (caseIIParams 0 0)) := by
  rw [isTransposedPoissonSuperalgebra_model11_iff]; simp
theorem isTransposedPoissonSuperalgebra_caseIII (a : ℂ) :
    IsTransposedPoissonSuperalgebra ℂ (model11Grading (caseIIIParams a)) := by
  rw [isTransposedPoissonSuperalgebra_model11_iff]; simp

/-! ### 4. Parameter Extraction and Classification of Arbitrary `(1,1)` Carriers -/

private lemma exists_ne_zero_of_finrank_eq_one {M : Type*} [AddCommGroup M] [Module ℂ M]
    {S : Submodule ℂ M} (hS : Module.finrank ℂ ↥S = 1) : ∃ e ∈ S, e ≠ 0 :=
  have := Module.nontrivial_of_finrank_eq_succ hS
  let ⟨⟨e, he⟩, hne⟩ := exists_ne (0 : ↥S); ⟨e, he, fun h ↦ hne (Subtype.ext h)⟩

private lemma exists_smul_eq_of_finrank_eq_one {M : Type*} [AddCommGroup M] [Module ℂ M]
    {S : Submodule ℂ M} (hS : Module.finrank ℂ ↥S = 1) {e : M} (he : e ∈ S) (hne : e ≠ 0)
    {w : M} (hw : w ∈ S) : ∃ c : ℂ, c • e = w := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨e, he⟩
    (fun h ↦ hne (congrArg Subtype.val h))).mp hS ⟨w, hw⟩; exact ⟨c, congrArg Subtype.val hc⟩

/-- Structure constants for any associative supercommutative `(1,1)`-dimensional superalgebra. -/
theorem mul_structure_of_dim_11 {G : Type*} [NonUnitalRing G] [Module ℂ G]
    [IsScalarTower ℂ G G] [SMulCommClass ℂ G G] (𝒜 : ZMod 2 → Submodule ℂ G)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] [IsNonUnitalSuperCommutative 𝒜]
    (h0 : Module.finrank ℂ ↥(𝒜 0) = 1) (h1 : Module.finrank ℂ ↥(𝒜 1) = 1)
    {e0 e1 : G} (he0_mem : e0 ∈ 𝒜 0) (he0 : e0 ≠ 0) (he1_mem : e1 ∈ 𝒜 1) (he1 : e1 ≠ 0) :
    ∃ a b : ℂ, e0 * e0 = a • e0 ∧ e0 * e1 = b • e1 ∧ e1 * e0 = b • e1 ∧ e1 * e1 = 0 ∧
      b ^ 2 = a * b ∧ ((a = 0 ∧ b = 0) ∨ (a = b ∧ a ≠ 0) ∨ (a ≠ 0 ∧ b = 0)) := by
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one h0 he0_mem he0
    (by simpa using SetLike.mul_mem_graded he0_mem he0_mem)
  obtain ⟨b, hb⟩ := exists_smul_eq_of_finrank_eq_one h1 he1_mem he1
    (by simpa using SetLike.mul_mem_graded he0_mem he1_mem)
  have hab : b ^ 2 = a * b := smul_left_injective ℂ he1 (by
    dsimp only; rw [sq, mul_smul, hb, ← mul_smul_comm, hb, ← mul_assoc, ← ha, smul_mul_assoc,
      ← hb, ← mul_smul])
  refine ⟨a, b, ha.symm, hb.symm, (mul_comm_of_mem_zero_left he0_mem e1).symm.trans hb.symm,
    mul_self_eq_zero_of_odd he1_mem, hab, ?_⟩
  by_cases ha0 : a = 0; · exact Or.inl ⟨ha0, sq_eq_zero_iff.mp (by simpa [ha0] using hab)⟩
  exact if hb0 : b = 0 then Or.inr (Or.inr ⟨ha0, hb0⟩)
    else Or.inr (Or.inl ⟨(mul_right_cancel₀ hb0 (by simpa [sq] using hab)).symm, ha0⟩)

/-- Structure constants for any `(1,1)`-dimensional complex Lie superalgebra. -/
theorem bracket_structure_of_dim_11 {L : Type*} [AddCommGroup L] [Module ℂ L]
    (ℒ : ZMod 2 → Submodule ℂ L) [DirectSum.Decomposition ℒ] [LieSuperalgebra ℂ ℒ]
    (h0 : Module.finrank ℂ ↥(ℒ 0) = 1) (h1 : Module.finrank ℂ ↥(ℒ 1) = 1)
    {e0 e1 : L} (he0_mem : e0 ∈ ℒ 0) (he0 : e0 ≠ 0) (he1_mem : e1 ∈ ℒ 1) (he1 : e1 ≠ 0) :
    ∃ alpha beta : ℂ,
      LieSuperalgebra.bracket ℒ e0 e0 = 0 ∧ LieSuperalgebra.bracket ℒ e0 e1 = alpha • e1 ∧
      LieSuperalgebra.bracket ℒ e1 e0 = (-alpha) • e1 ∧
      LieSuperalgebra.bracket ℒ e1 e1 = beta • e0 ∧ alpha * beta = 0 := by
  have h00 := LieSuperalgebra.bracket_self_eq_zero_of_mem_zero ℒ he0_mem
  obtain ⟨alpha, halpha⟩ := exists_smul_eq_of_finrank_eq_one h1 he1_mem he1
    (by simpa using LieSuperalgebra.bracket_mem_grading he0_mem he1_mem)
  obtain ⟨beta, hbeta⟩ := exists_smul_eq_of_finrank_eq_one h0 he0_mem he0 (by
    simpa [show (1 : ZMod 2) + 1 = 0 by decide] using
      LieSuperalgebra.bracket_mem_grading he1_mem he1_mem)
  have hjac : (2 * (alpha * beta)) • e0 = 0 := by
    have hj := LieSuperalgebra.bracket_jacobi (ℒ := ℒ) e1 he0_mem he1_mem
    rw [← hbeta, map_smul, h00, smul_zero, ← halpha, koszulSign_zero_left, one_smul, map_smul,
      LinearMap.smul_apply, map_smul, ← hbeta, smul_smul, ← two_smul ℂ, smul_smul] at hj
    exact hj.symm
  exact ⟨alpha, beta, h00, halpha.symm,
    by rw [LieSuperalgebra.bracket_skew_of_mem_zero_right ℒ e1 he0_mem, ← halpha, neg_smul],
    hbeta.symm, (mul_eq_zero.mp ((smul_eq_zero.mp hjac).resolve_right he0)).resolve_left
      (by norm_num)⟩

/-- Pullback of `IsTransposedPoissonSuperalgebra` along `TransposedPoissonSuperEquiv`. -/
theorem isTransposedPoissonSuperalgebra_of_equiv {R G₁ G₂ : Type*} [CommRing R]
    [NonUnitalRing G₁] [Module R G₁] [IsScalarTower R G₁ G₁] [SMulCommClass R G₁ G₁]
    [NonUnitalRing G₂] [Module R G₂] [IsScalarTower R G₂ G₂] [SMulCommClass R G₂ G₂]
    {𝒜₁ : ZMod 2 → Submodule R G₁} [DirectSum.Decomposition 𝒜₁] [SetLike.GradedMul 𝒜₁]
    [IsNonUnitalSuperCommutative 𝒜₁] [LieSuperalgebra R 𝒜₁]
    {𝒜₂ : ZMod 2 → Submodule R G₂} [DirectSum.Decomposition 𝒜₂] [SetLike.GradedMul 𝒜₂]
    [IsNonUnitalSuperCommutative 𝒜₂] [LieSuperalgebra R 𝒜₂]
    (e : TransposedPoissonSuperEquiv R 𝒜₁ 𝒜₂) [hP : IsTransposedPoissonSuperalgebra R 𝒜₂] :
    IsTransposedPoissonSuperalgebra R 𝒜₁ where
  transposed_compat {i k x z} y hx hz := by
    apply e.toLinearEquiv.injective
    simpa only [LieSuperEquiv.coe_toLinearEquiv, TransposedPoissonSuperEquiv.coe_toLieSuperEquiv,
      map_nsmul, map_add, Units.smul_def, map_zsmul, e.map_mul, e.map_bracket] using
      hP.transposed_compat (e y) (e.map_mem hx) (e.map_mem hz)

private noncomputable def model11BasisLieEquiv {L : Type*} [AddCommGroup L] [Module ℂ L]
    (ℒ : ZMod 2 → Submodule ℂ L) [DirectSum.Decomposition ℒ] [LieSuperalgebra ℂ ℒ]
    (h0 : Module.finrank ℂ ↥(ℒ 0) = 1) (h1 : Module.finrank ℂ ↥(ℒ 1) = 1)
    {e0 e1 : L} (he0_mem : e0 ∈ ℒ 0) (he0 : e0 ≠ 0) (he1_mem : e1 ∈ ℒ 1) (he1 : e1 ≠ 0)
    (p : Params11) (hbr00 : LieSuperalgebra.bracket ℒ e0 e0 = 0)
    (hbr01 : LieSuperalgebra.bracket ℒ e0 e1 = p.alpha • e1)
    (hbr10 : LieSuperalgebra.bracket ℒ e1 e0 = (-p.alpha) • e1)
    (hbr11 : LieSuperalgebra.bracket ℒ e1 e1 = p.beta • e0) :
    LieSuperEquiv ℂ (model11Grading p) ℒ :=
  let φ : Model11 p →ₗ[ℂ] L :=
    { toFun x := x.even • e0 + x.odd • e1
      map_add' _ _ := by simp only [Model11.add_even, Model11.add_odd, add_smul]; abel
      map_smul' _ _ := by simp [smul_add, mul_smul] }
  { toLinearEquiv := LinearEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero φ).mpr fun x hx ↦ by
      have hs : x.even • e0 = -(x.odd • e1) := eq_neg_of_add_eq_zero_left hx
      have hz0 : x.even • e0 = 0 := eq_zero_of_mem_of_mem_add_one ℒ (Submodule.smul_mem _ _ he0_mem)
        (hs ▸ Submodule.neg_mem _ (Submodule.smul_mem _ _ he1_mem))
      have hz1 : x.odd • e1 = 0 := by simpa [hz0] using hs.symm
      exact Model11.ext ((smul_eq_zero.mp hz0).resolve_right he0)
        ((smul_eq_zero.mp hz1).resolve_right he1),
    fun y ↦ by
      obtain ⟨c0, hc0⟩ := exists_smul_eq_of_finrank_eq_one h0 he0_mem he0 (proj_mem ℒ 0 y)
      obtain ⟨c1, hc1⟩ := exists_smul_eq_of_finrank_eq_one h1 he1_mem he1 (proj_mem ℒ 1 y)
      exact ⟨⟨c0, c1⟩, by simp [φ, hc0, hc1, proj_zero_add_proj_one]⟩⟩
    map_mem {i x} hx := by
      change φ x ∈ ℒ i; rcases eq_zero_or_eq_one i with rfl | rfl
      · simpa [φ, mem_model11Grading_zero_iff.mp hx] using Submodule.smul_mem _ x.even he0_mem
      · simpa [φ, mem_model11Grading_one_iff.mp hx] using Submodule.smul_mem _ x.odd he1_mem
    map_bracket x y := by
      change (p.beta * (x.odd * y.odd)) • e0 + (p.alpha * (x.even * y.odd - x.odd * y.even)) • e1 =
        LieSuperalgebra.bracket ℒ (x.even • e0 + x.odd • e1) (y.even • e0 + y.odd • e1)
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        hbr00, hbr01, hbr10, hbr11, smul_zero, zero_add]; module }

/-- Every `(1,1)`-dimensional complex Lie superalgebra is `LieSuperEquiv` to `Model11 p`. -/
theorem exists_lieSuperEquiv_model11 {L : Type*} [AddCommGroup L] [Module ℂ L]
    (ℒ : ZMod 2 → Submodule ℂ L) [DirectSum.Decomposition ℒ] [LieSuperalgebra ℂ ℒ]
    (h0 : Module.finrank ℂ ↥(ℒ 0) = 1) (h1 : Module.finrank ℂ ↥(ℒ 1) = 1) :
    ∃ p : Params11, Nonempty (LieSuperEquiv ℂ ℒ (model11Grading p)) := by
  obtain ⟨e0, he0_mem, he0⟩ := exists_ne_zero_of_finrank_eq_one h0
  obtain ⟨e1, he1_mem, he1⟩ := exists_ne_zero_of_finrank_eq_one h1
  obtain ⟨α, β, h00, h01, h10, h11, hjac⟩ :=
    bracket_structure_of_dim_11 ℒ h0 h1 he0_mem he0 he1_mem he1
  exact ⟨⟨0, 0, α, β, by norm_num, hjac⟩,
    ⟨(model11BasisLieEquiv ℒ h0 h1 he0_mem he0 he1_mem he1 _ h00 h01 h10 h11).symm⟩⟩

/-- Every `(1,1)`-dimensional associative supercommutative algebra with Lie superbracket is
`TransposedPoissonSuperEquiv` to `Model11 p`. -/
theorem exists_transposedPoissonSuperEquiv_model11 {G : Type*} [NonUnitalRing G] [Module ℂ G]
    [IsScalarTower ℂ G G] [SMulCommClass ℂ G G] (𝒜 : ZMod 2 → Submodule ℂ G)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] [IsNonUnitalSuperCommutative 𝒜]
    [LieSuperalgebra ℂ 𝒜] (h0 : Module.finrank ℂ ↥(𝒜 0) = 1) (h1 : Module.finrank ℂ ↥(𝒜 1) = 1) :
    ∃ p : Params11, Nonempty (TransposedPoissonSuperEquiv ℂ 𝒜 (model11Grading p)) := by
  obtain ⟨e0, he0_mem, he0⟩ := exists_ne_zero_of_finrank_eq_one h0
  obtain ⟨e1, he1_mem, he1⟩ := exists_ne_zero_of_finrank_eq_one h1
  obtain ⟨a, b, hm00, hm01, hm10, hm11, hassoc, _⟩ :=
    mul_structure_of_dim_11 𝒜 h0 h1 he0_mem he0 he1_mem he1
  obtain ⟨α, β, h00, h01, h10, h11, hjac⟩ :=
    bracket_structure_of_dim_11 𝒜 h0 h1 he0_mem he0 he1_mem he1
  refine ⟨⟨a, b, α, β, hassoc, hjac⟩, ⟨TransposedPoissonSuperEquiv.symm
    { toLieSuperEquiv := model11BasisLieEquiv 𝒜 h0 h1 he0_mem he0 he1_mem he1 _ h00 h01 h10 h11
      map_mul x y := by
        change (a * x.even * y.even) • e0 + (b * (x.even * y.odd + x.odd * y.even)) • e1 =
          (x.even • e0 + x.odd • e1) * (y.even • e0 + y.odd • e1)
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hm00, hm01, hm10, hm11,
          smul_zero, add_zero]; module }⟩⟩

private noncomputable def rescaleLieEquiv {p₁ p₂ : Params11} (c0 : ℂ) (hc0 : c0 ≠ 0)
    (hα : p₁.alpha = c0 * p₂.alpha) (hβ : c0 * p₁.beta = p₂.beta) :
    LieSuperEquiv ℂ (model11Grading p₁) (model11Grading p₂) where
  toFun x := ⟨c0 * x.even, x.odd⟩; invFun y := ⟨c0⁻¹ * y.even, y.odd⟩
  left_inv x := Model11.ext (inv_mul_cancel_left₀ hc0 x.even) rfl
  right_inv y := Model11.ext (mul_inv_cancel_left₀ hc0 y.even) rfl
  map_add' _ _ := Model11.ext (mul_add _ _ _) rfl
  map_smul' _ _ := Model11.ext (by simp; ring) rfl
  map_mem {i _} hx := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;>
      simp only [mem_model11Grading_zero_iff, mem_model11Grading_one_iff] at hx ⊢
    exacts [hx, mul_eq_zero_of_right c0 hx]
  map_bracket x y := Model11.ext
    (by change c0 * (p₁.beta * (x.odd * y.odd)) = p₂.beta * (x.odd * y.odd)
        linear_combination x.odd * y.odd * hβ)
    (by change p₁.alpha * (x.even * y.odd - x.odd * y.even) =
          p₂.alpha * ((c0 * x.even) * y.odd - x.odd * (c0 * y.even))
        linear_combination (x.even * y.odd - x.odd * y.even) * hα)

private noncomputable def rescaleTransposedPoissonEquiv {p₁ p₂ : Params11} (c0 : ℂ) (hc0 : c0 ≠ 0)
    (ha : p₁.a = c0 * p₂.a) (hb : p₁.b = c0 * p₂.b)
    (hα : p₁.alpha = c0 * p₂.alpha) (hβ : c0 * p₁.beta = p₂.beta) :
    TransposedPoissonSuperEquiv ℂ (model11Grading p₁) (model11Grading p₂) where
  toLieSuperEquiv := rescaleLieEquiv c0 hc0 hα hβ
  map_mul x y := Model11.ext
    (by change c0 * (p₁.a * x.even * y.even) = p₂.a * (c0 * x.even) * (c0 * y.even)
        linear_combination c0 * x.even * y.even * ha)
    (by change p₁.b * (x.even * y.odd + x.odd * y.even) =
          p₂.b * ((c0 * x.even) * y.odd + x.odd * (c0 * y.even))
        linear_combination (x.even * y.odd + x.odd * y.even) * hb)

/-- Classification of `(1,1)`-dimensional complex Lie superalgebras into I, II, and III. -/
theorem lieClassification_11 {L : Type*} [AddCommGroup L] [Module ℂ L]
    (ℒ : ZMod 2 → Submodule ℂ L) [DirectSum.Decomposition ℒ] [LieSuperalgebra ℂ ℒ]
    (h0 : Module.finrank ℂ ↥(ℒ 0) = 1) (h1 : Module.finrank ℂ ↥(ℒ 1) = 1) :
    Nonempty (LieSuperEquiv ℂ ℒ (model11Grading (caseIParams 0 0))) ∨
      Nonempty (LieSuperEquiv ℂ ℒ (model11Grading (caseIIParams 0 0))) ∨
      Nonempty (LieSuperEquiv ℂ ℒ (model11Grading (caseIIIParams 0))) := by
  obtain ⟨⟨_, _, α, β, _, hjac⟩, ⟨e⟩⟩ := exists_lieSuperEquiv_model11 ℒ h0 h1
  rcases eq_or_ne α 0 with rfl | hα
  · rcases eq_or_ne β 0 with rfl | hβ
    · exact Or.inl ⟨e.trans (rescaleLieEquiv 1 one_ne_zero (mul_zero _).symm (mul_zero _))⟩
    · exact Or.inr (Or.inl ⟨e.trans (rescaleLieEquiv β⁻¹ (inv_ne_zero hβ) (mul_zero _).symm
        (inv_mul_cancel₀ hβ))⟩)
  · obtain rfl : β = 0 := (mul_eq_zero.mp hjac).resolve_left hα
    exact Or.inr (Or.inr ⟨e.trans (rescaleLieEquiv α hα (mul_one _).symm (mul_zero _))⟩)

/-- Complete classification of `(1,1)`-dimensional complex transposed Poisson superalgebras:
Case I `(0, 0), (1, 0), (1, 1)`, Case II `(0, 0)`, and Case III `(a, a)` for `a : ℂ`. -/
theorem classification_11 {G : Type*} [NonUnitalRing G] [Module ℂ G]
    [IsScalarTower ℂ G G] [SMulCommClass ℂ G G] (𝒜 : ZMod 2 → Submodule ℂ G)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] [IsNonUnitalSuperCommutative 𝒜]
    [LieSuperalgebra ℂ 𝒜] [IsTransposedPoissonSuperalgebra ℂ 𝒜]
    (h0 : Module.finrank ℂ ↥(𝒜 0) = 1) (h1 : Module.finrank ℂ ↥(𝒜 1) = 1) :
    Nonempty (TransposedPoissonSuperEquiv ℂ 𝒜 (model11Grading (caseIParams 0 0))) ∨
      Nonempty (TransposedPoissonSuperEquiv ℂ 𝒜 (model11Grading (caseIParams 1 0))) ∨
      Nonempty (TransposedPoissonSuperEquiv ℂ 𝒜 (model11Grading (caseIParams 1 1))) ∨
      Nonempty (TransposedPoissonSuperEquiv ℂ 𝒜 (model11Grading (caseIIParams 0 0))) ∨
      ∃ a : ℂ, Nonempty (TransposedPoissonSuperEquiv ℂ 𝒜 (model11Grading (caseIIIParams a))) := by
  obtain ⟨p, ⟨e⟩⟩ := exists_transposedPoissonSuperEquiv_model11 𝒜 h0 h1
  obtain ⟨hα_ab, hbβ, habβ⟩ := (isTransposedPoissonSuperalgebra_model11_iff p).mp
    (isTransposedPoissonSuperalgebra_of_equiv e.symm)
  rcases p with ⟨a, b, α, β, hassoc, hjac⟩; dsimp only at hassoc hjac hα_ab hbβ habβ
  let mk {p₂} := @rescaleTransposedPoissonEquiv ⟨a, b, α, β, hassoc, hjac⟩ p₂
  rcases eq_or_ne α 0 with rfl | hα
  · rcases eq_or_ne β 0 with rfl | hβ
    · rcases eq_or_ne a 0 with rfl | ha
      · obtain rfl : b = 0 := sq_eq_zero_iff.mp (by simpa using hassoc)
        exact Or.inl ⟨e.trans (mk 1 one_ne_zero (mul_zero _).symm (mul_zero _).symm
          (mul_zero _).symm (mul_zero _))⟩
      · rcases eq_or_ne b 0 with rfl | hb
        · exact Or.inr (Or.inl ⟨e.trans (mk a ha (mul_one _).symm (mul_zero _).symm
            (mul_zero _).symm (mul_zero _))⟩)
        · obtain rfl : a = b := (mul_right_cancel₀ hb (by simpa [sq] using hassoc)).symm
          exact Or.inr (Or.inr (Or.inl ⟨e.trans (mk a ha (mul_one _).symm (mul_one _).symm
            (mul_zero _).symm (mul_zero _))⟩))
    · obtain rfl : b = 0 := (mul_eq_zero.mp hbβ).resolve_right hβ
      obtain rfl : a = 0 := by linear_combination (mul_eq_zero.mp habβ).resolve_right hβ
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e.trans (mk β⁻¹ (inv_ne_zero hβ) (mul_zero _).symm
        (mul_zero _).symm (mul_zero _).symm (inv_mul_cancel₀ hβ))⟩)))
  · obtain rfl : β = 0 := (mul_eq_zero.mp hjac).resolve_left hα
    obtain rfl : a = b := sub_eq_zero.mp ((mul_eq_zero.mp hα_ab).resolve_left hα)
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a / α, ⟨e.trans (mk α hα (mul_div_cancel₀ _ hα).symm
      (mul_div_cancel₀ _ hα).symm (mul_one _).symm (mul_zero _))⟩⟩)))

/-! ### 5. Pairwise Non-Equivalence and Source Discrepancy Witnesses -/

private lemma lieEquiv_model11_coords {p₁ p₂ : Params11}
    (e : LieSuperEquiv ℂ (model11Grading p₁) (model11Grading p₂)) :
    (e Model11.e0).even ≠ 0 ∧ (e Model11.e1).odd ≠ 0 ∧
      e Model11.e0 = (e Model11.e0).even • Model11.e0 ∧
      e Model11.e1 = (e Model11.e1).odd • Model11.e1 ∧ p₁.alpha = (e Model11.e0).even * p₂.alpha ∧
      p₁.beta * (e Model11.e0).even = (e Model11.e1).odd ^ 2 * p₂.beta := by
  have he0 : e Model11.e0 = (e Model11.e0).even • Model11.e0 := Model11.ext (mul_one _).symm
    (by simp [mem_model11Grading_zero_iff.mp (e.map_mem_apply e0_mem_model11Grading)])
  have he1 : e Model11.e1 = (e Model11.e1).odd • Model11.e1 := Model11.ext
    ((mem_model11Grading_one_iff.mp (e.map_mem_apply (e1_mem_model11Grading (p := p₁)))).trans
      (mul_zero _).symm) (mul_one _).symm
  have hc0 : (e Model11.e0).even ≠ 0 := fun h ↦ Model11.e0_ne_zero
    (e.toLinearEquiv.injective <| by rw [e.coe_toLinearEquiv, he0, h, zero_smul, map_zero])
  have hc1 : (e Model11.e1).odd ≠ 0 := fun h ↦ Model11.e1_ne_zero
    (e.toLinearEquiv.injective <| by rw [e.coe_toLinearEquiv, he1, h, zero_smul, map_zero])
  have hbr01 := congrArg Model11.odd (e.map_bracket_apply Model11.e0 Model11.e1)
  have hbr11 := congrArg Model11.even (e.map_bracket_apply Model11.e1 Model11.e1)
  rw [Model11.bracket_e0_e1, e.map_smul_apply, he0, he1] at hbr01
  rw [Model11.bracket_e1_e1, e.map_smul_apply, he1] at hbr11
  simp only [map_smul, LinearMap.smul_apply, Model11.bracket_e0_e1, Model11.bracket_e1_e1,
    smul_smul, Model11.smul_odd, Model11.e1_odd, Model11.smul_even, Model11.e0_even,
    mul_one] at hbr01 hbr11
  exact ⟨hc0, hc1, he0, he1, mul_right_cancel₀ hc1 (by linear_combination hbr01),
    by linear_combination hbr11⟩

/-- Parameter invariants from any `LieSuperEquiv` between `Model11 p₁` and `Model11 p₂`. -/
theorem LieSuperEquiv.model11_invariants {p₁ p₂ : Params11}
    (e : LieSuperEquiv ℂ (model11Grading p₁) (model11Grading p₂)) :
    ∃ c0 c1 : ℂ, c0 ≠ 0 ∧ c1 ≠ 0 ∧
      p₁.alpha = c0 * p₂.alpha ∧ p₁.beta * c0 = c1 ^ 2 * p₂.beta :=
  let ⟨hc0, hc1, _, _, hα, hβ⟩ := lieEquiv_model11_coords e; ⟨_, _, hc0, hc1, hα, hβ⟩

/-- Parameter invariants from any `TransposedPoissonSuperEquiv` between `Model11`s. -/
theorem TransposedPoissonSuperEquiv.model11_invariants {p₁ p₂ : Params11}
    (e : TransposedPoissonSuperEquiv ℂ (model11Grading p₁) (model11Grading p₂)) :
    ∃ c0 c1 : ℂ, c0 ≠ 0 ∧ c1 ≠ 0 ∧ p₁.a = c0 * p₂.a ∧ p₁.b = c0 * p₂.b ∧
      p₁.alpha = c0 * p₂.alpha ∧ p₁.beta * c0 = c1 ^ 2 * p₂.beta := by
  obtain ⟨hc0, hc1, he0, he1, hα, hβ⟩ := lieEquiv_model11_coords e.toLieSuperEquiv
  have hm00 := congrArg Model11.even (e.map_mul_apply Model11.e0 Model11.e0)
  have hm01 := congrArg Model11.odd (e.map_mul_apply Model11.e0 Model11.e1)
  simp only [Model11.e0_mul_e0, Model11.e0_mul_e1, e.map_smul_apply,
    ← coe_toLieSuperEquiv] at hm00 hm01; rw [he0] at hm00; rw [he0, he1] at hm01
  simp only [smul_mul_assoc, mul_smul_comm, Model11.e0_mul_e0, Model11.e0_mul_e1, smul_smul,
    Model11.smul_even, Model11.e0_even, Model11.smul_odd, Model11.e1_odd,
    mul_one] at hm00 hm01
  exact ⟨_, _, hc0, hc1, mul_right_cancel₀ hc0 (by linear_combination hm00),
    mul_right_cancel₀ hc1 (by linear_combination hm01), hα, hβ⟩

private lemma not_lieEquiv_of_beta_zero_one {p₁ p₂ : Params11} (h1 : p₁.beta = 0)
    (h2 : p₂.beta = 1) : IsEmpty (LieSuperEquiv ℂ (model11Grading p₁) (model11Grading p₂)) :=
  ⟨fun e ↦ let ⟨_, _, _, hc1, _, h⟩ := e.model11_invariants
    hc1 (sq_eq_zero_iff.mp (by rw [h1, zero_mul, h2, mul_one] at h; exact h.symm))⟩
private lemma not_lieEquiv_of_alpha_zero_one {p₁ p₂ : Params11} (h1 : p₁.alpha = 0)
    (h2 : p₂.alpha = 1) : IsEmpty (LieSuperEquiv ℂ (model11Grading p₁) (model11Grading p₂)) :=
  ⟨fun e ↦ let ⟨_, _, hc0, _, h, _⟩ := e.model11_invariants
    hc0 (by rw [h1, h2, mul_one] at h; exact h.symm)⟩

/-- The three canonical `(1,1)` Lie superalgebras I, II, and III are pairwise non-isomorphic. -/
theorem lie11_pairwise_not_equiv :
    IsEmpty (LieSuperEquiv ℂ (model11Grading (caseIParams 0 0)) (model11Grading (caseIIParams 0 0)))
      ∧ IsEmpty (LieSuperEquiv ℂ (model11Grading (caseIParams 0 0))
        (model11Grading (caseIIIParams 0))) ∧
      IsEmpty (LieSuperEquiv ℂ (model11Grading (caseIIParams 0 0))
        (model11Grading (caseIIIParams 0))) :=
  ⟨not_lieEquiv_of_beta_zero_one rfl rfl, not_lieEquiv_of_alpha_zero_one rfl rfl,
    not_lieEquiv_of_alpha_zero_one rfl rfl⟩

/-- Case III rigidity: `caseIIIParams a₁` and `caseIIIParams a₂` differ when `a₁ ≠ a₂`. -/
theorem caseIII_not_equiv_of_ne {a₁ a₂ : ℂ} (h : a₁ ≠ a₂) :
    IsEmpty (TransposedPoissonSuperEquiv ℂ (model11Grading (caseIIIParams a₁))
      (model11Grading (caseIIIParams a₂))) :=
  ⟨fun e ↦ by obtain ⟨_, _, _, _, ha, _, hα, _⟩ := e.model11_invariants
              simp only [caseIIIParams_a, caseIIIParams_alpha] at ha hα
              exact h (by linear_combination ha - a₂ * hα)⟩

/-- The three Case I models `(0, 0)`, `(1, 0)`, and `(1, 1)` are pairwise non-isomorphic. -/
theorem caseI_pairwise_not_equiv :
    IsEmpty (TransposedPoissonSuperEquiv ℂ (model11Grading (caseIParams 0 0))
        (model11Grading (caseIParams 1 0))) ∧
      IsEmpty (TransposedPoissonSuperEquiv ℂ (model11Grading (caseIParams 0 0))
        (model11Grading (caseIParams 1 1))) ∧
      IsEmpty (TransposedPoissonSuperEquiv ℂ (model11Grading (caseIParams 1 0))
        (model11Grading (caseIParams 1 1))) := by
  refine ⟨⟨fun e ↦ ?_⟩, ⟨fun e ↦ ?_⟩, ⟨fun e ↦ ?_⟩⟩ <;>
    obtain ⟨_, _, hc0, _, ha, hb, _⟩ := e.model11_invariants <;>
    simp only [caseIParams_a, caseIParams_b, mul_one] at ha hb <;>
    first | exact hc0 ha.symm | exact hc0 hb.symm

/-- Canonical Case I, II, and III transposed Poisson superalgebras are pairwise inequivalent. -/
theorem canonical11_cross_case_not_equiv (a₁ b₁ a₂ : ℂ) (hab₁ : b₁ ^ 2 = a₁ * b₁) :
    IsEmpty (TransposedPoissonSuperEquiv ℂ (model11Grading (caseIParams a₁ b₁ hab₁))
        (model11Grading (caseIIParams 0 0))) ∧
      IsEmpty (TransposedPoissonSuperEquiv ℂ (model11Grading (caseIParams a₁ b₁ hab₁))
        (model11Grading (caseIIIParams a₂))) ∧
      IsEmpty (TransposedPoissonSuperEquiv ℂ (model11Grading (caseIIParams 0 0))
        (model11Grading (caseIIIParams a₂))) :=
  ⟨⟨fun e ↦ (not_lieEquiv_of_beta_zero_one rfl rfl).false e.toLieSuperEquiv⟩,
    ⟨fun e ↦ (not_lieEquiv_of_alpha_zero_one rfl rfl).false e.toLieSuperEquiv⟩,
    ⟨fun e ↦ (not_lieEquiv_of_alpha_zero_one rfl rfl).false e.toLieSuperEquiv⟩⟩

/-- Case II counterexample: `caseIIDisplayedParams` fails transposed Poisson compatibility. -/
theorem caseII_displayed_counterexample :
    (2 : ℕ) • (Model11.e0 * LieSuperalgebra.bracket (model11Grading caseIIDisplayedParams)
        Model11.e1 Model11.e1) ≠
      LieSuperalgebra.bracket (model11Grading caseIIDisplayedParams)
          (Model11.e0 * Model11.e1) Model11.e1 +
        koszulSign 1 0 • LieSuperalgebra.bracket (model11Grading caseIIDisplayedParams)
          Model11.e1 (Model11.e0 * Model11.e1) ∧
      ¬ IsTransposedPoissonSuperalgebra ℂ (model11Grading caseIIDisplayedParams) :=
  (and_iff_left_of_imp fun hne hP ↦ hne (hP.transposed_compat
      (Model11.e1 : Model11 caseIIDisplayedParams) e1_mem_model11Grading e0_mem_model11Grading)).mpr
    fun h ↦ by have hev := congrArg Model11.even h; simp [caseIIDisplayedParams_a,
      caseIIDisplayedParams_b, caseIIDisplayedParams_beta, two_nsmul] at hev

/-- Sharp repair for Case II: compatibility with `β = 1` forces `a = 0 ∧ b = 0 ∧ α = 0`. -/
theorem caseII_unique_zero_mul {p : Params11} (hβ : p.beta = 1)
    (hP : IsTransposedPoissonSuperalgebra ℂ (model11Grading p)) :
    p.a = 0 ∧ p.b = 0 ∧ p.alpha = 0 ∧
      IsTransposedPoissonSuperalgebra ℂ (model11Grading (caseIIParams 0 0)) := by
  obtain ⟨_, hbβ, habβ⟩ := (isTransposedPoissonSuperalgebra_model11_iff p).mp hP
  rw [hβ, mul_one] at hbβ habβ; exact ⟨by linear_combination habβ + hbβ, hbβ,
    by simpa [hβ] using p.jacobi, isTransposedPoissonSuperalgebra_caseII_00⟩

/-- Zero-multiplication witness (`a = 0, b = 0`): valid in Cases I and III, and non-isomorphic to
`(1, 0)`, `(1, 1)` in Case I and to `caseIIIParams a` (`a ≠ 0`) in Case III. -/
theorem zero_mul_witnesses (a : ℂ) (ha : a ≠ 0) :
    IsTransposedPoissonSuperalgebra ℂ (model11Grading (caseIParams 0 0)) ∧
      IsTransposedPoissonSuperalgebra ℂ (model11Grading (caseIIIParams 0)) ∧
      IsEmpty (TransposedPoissonSuperEquiv ℂ (model11Grading (caseIParams 0 0))
        (model11Grading (caseIParams 1 0))) ∧
      IsEmpty (TransposedPoissonSuperEquiv ℂ (model11Grading (caseIParams 0 0))
        (model11Grading (caseIParams 1 1))) ∧
      IsEmpty (TransposedPoissonSuperEquiv ℂ (model11Grading (caseIIIParams 0))
        (model11Grading (caseIIIParams a))) :=
  ⟨isTransposedPoissonSuperalgebra_caseI 0 0 (by norm_num),
    isTransposedPoissonSuperalgebra_caseIII 0, caseI_pairwise_not_equiv.1,
    caseI_pairwise_not_equiv.2.1, caseIII_not_equiv_of_ne ha.symm⟩

end Papers.arxiv_2311_02604
