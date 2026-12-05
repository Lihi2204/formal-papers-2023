module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Manuel Fernández Vilaboa, Ramón
   González Rodríguez, Brais Ramos Pérez, Ana Belén Rodríguez Raposo, "Modules over invertible
   1-cocycles", arXiv:2311.05233, https://arxiv.org/abs/2311.05233, DOI:
   https://doi.org/10.55730/1300-0098.3504. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05233.BraceModule
public import Papers.arxiv_2311_05233.MonoidalCocycleModule
public import PaperLib.Algebra.YangBaxter.SkewBrace
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Concrete Domain Witnesses for Hopf Braces, Invertible 1-Cocycles, and Their Modules

Constructs explicit, non-degenerate intended-domain witnesses in `Type 0` (cocommutative Cartesian
setting) and in `ModuleCat.{0} ℚ` (non-cocommutative 4-dimensional Sweedler-type setting) for
`arXiv:2311.05233`:
- a non-abelian, non-trivial skew left brace `Z2Skew` on `ℤ × ℤ`, the resulting cocommutative
  Cartesian Hopf brace `z2HopfBrace`, the separated invertible 1-cocycle `z2Cocycle` with distinct
  carriers `Z2Mult ≅ Z2Add`, a non-degenerate module `z2CocycleMod` with `M = ℤ`,
  `N = Multiplicative ℤ`, three non-trivial actions, a non-identity endomorphism, symmetric
  monoidal structures, and categorical equivalence instantiations;
- the 4-dimensional non-cocommutative Sweedler-type Hopf brace `sweedlerHopfBrace` in
  `ModuleCat.{0} ℚ`, witnessing non-cocommutativity, `μ₁ ≠ μ₂`, non-trivial `Γ`, failure of Zhu's
  condition on the self module (`BraceMod.self_isZhuModule_iff`), a non-identity endomorphism,
  and the transported cocycle module.

## Main declarations
- `Z2Skew`, `z2Skew_nonabelian`, `z2Skew_not_isTrivial`: non-abelian non-trivial skew left brace.
- `skewLeftBraceToHopfBrace`, `z2HopfBrace`, `z2HopfBrace_mul₁_ne_mul₂`, `z2HopfBrace_isCocomm`:
  Cartesian Hopf brace from any skew left brace.
- `Z2Mult`, `Z2Add`, `z2Cocycle`, `z2CocycleMod`, `z2CocycleModMulTwo`: non-degenerate `Type 0`
  invertible 1-cocycle, module, endomorphism, and symmetric monoidal/equivalence witnesses.
- `sweedlerHopfBrace`, `sweedlerHopfBrace_not_isCocomm`, `sweedlerHopfBrace_mul₁_ne_mul₂`,
  `sweedlerHopfBrace_gamma_x_g`, `sweedlerSelf_not_isZhuModule`, `sweedlerSelfMulTwo`:
  4-dimensional Sweedler-type `ModuleCat.{0} ℚ` Hopf brace witnesses.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2311_05233

open CategoryTheory MonoidalCategory BraidedCategory
open scoped MonObj ComonObj HopfObj

section CartesianWitnesses

/-- Parity sign `(-1)^k` on `ℤ`, equal to `1` for even `k` and `-1` for odd `k`. -/
def z2Sign (k : ℤ) : ℤ :=
  if Even k then 1 else -1

private lemma z2Sign_zero : z2Sign 0 = 1 := by simp [z2Sign]

private lemma z2Sign_one : z2Sign 1 = -1 := by simp [z2Sign]

private lemma z2Sign_neg (k : ℤ) : z2Sign (-k) = z2Sign k := by
  simp [z2Sign, even_neg]

private lemma z2Sign_add (k l : ℤ) : z2Sign (k + l) = z2Sign k * z2Sign l := by
  by_cases hk : Even k <;> by_cases hl : Even l <;>
    simp [z2Sign, Int.even_add, hk, hl]

private lemma z2Sign_mul_left (a b : ℤ) : z2Sign (z2Sign a * b) = z2Sign b := by
  by_cases ha : Even a <;> simp [z2Sign, ha, even_neg]

/-- Carrier `ℤ × ℤ` for a non-abelian, non-trivial skew left brace `ℤ ⋊ ℤ`. -/
@[ext]
structure Z2Skew where
  /-- First integer coordinate, acting on the second by parity sign. -/
  fst : ℤ
  /-- Second integer coordinate. -/
  snd : ℤ
  deriving DecidableEq

namespace Z2Skew

/-- Additive group structure on `Z2Skew` given componentwise by `ℤ × ℤ`. -/
instance instAddGroup : AddGroup Z2Skew where
  zero := ⟨0, 0⟩
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  add_assoc x y z := by ext <;> exact add_assoc _ _ _
  zero_add x := by ext <;> exact zero_add _
  add_zero x := by ext <;> exact add_zero _
  neg_add_cancel x := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg x y := by ext <;> exact sub_eq_add_neg _ _
  nsmul_zero x := by ext <;> exact zero_nsmul _
  nsmul_succ n x := by ext <;> exact succ_nsmul _ _
  zsmul_zero' x := by ext <;> exact zero_zsmul _
  zsmul_succ' n x := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n x := by ext <;> exact SubNegMonoid.zsmul_neg' n _

@[simp] lemma zero_fst : (0 : Z2Skew).fst = 0 := rfl
@[simp] lemma zero_snd : (0 : Z2Skew).snd = 0 := rfl
@[simp] lemma add_fst (x y : Z2Skew) : (x + y).fst = x.fst + y.fst := rfl
@[simp] lemma add_snd (x y : Z2Skew) : (x + y).snd = x.snd + y.snd := rfl
@[simp] lemma neg_fst (x : Z2Skew) : (-x).fst = -x.fst := rfl
@[simp] lemma neg_snd (x : Z2Skew) : (-x).snd = -x.snd := rfl
@[simp] lemma sub_fst (x y : Z2Skew) : (x - y).fst = x.fst - y.fst := rfl
@[simp] lemma sub_snd (x y : Z2Skew) : (x - y).snd = x.snd - y.snd := rfl

/-- Semidirect multiplicative group structure on `Z2Skew`:
`(a₁, b₁) * (a₂, b₂) = (a₁ + a₂, (-1)^a₁ * b₂ + b₁)`. -/
instance instGroup : Group Z2Skew where
  one := ⟨0, 0⟩
  mul x y := ⟨x.fst + y.fst, z2Sign x.fst * y.snd + x.snd⟩
  inv x := ⟨-x.fst, -(z2Sign x.fst * x.snd)⟩
  mul_assoc x y z := by
    apply Z2Skew.ext
    · exact add_assoc _ _ _
    · change z2Sign (x.fst + y.fst) * z.snd + (z2Sign x.fst * y.snd + x.snd) =
        z2Sign x.fst * (z2Sign y.fst * z.snd + y.snd) + x.snd
      rw [z2Sign_add]
      ring
  one_mul x := by
    apply Z2Skew.ext
    · exact zero_add _
    · change z2Sign 0 * x.snd + 0 = x.snd
      simp [z2Sign_zero]
  mul_one x := by
    apply Z2Skew.ext
    · exact add_zero _
    · change z2Sign x.fst * 0 + x.snd = x.snd
      ring
  inv_mul_cancel x := by
    apply Z2Skew.ext
    · exact neg_add_cancel _
    · change z2Sign (-x.fst) * x.snd + -(z2Sign x.fst * x.snd) = 0
      rw [z2Sign_neg]
      ring

@[simp] lemma one_fst : (1 : Z2Skew).fst = 0 := rfl
@[simp] lemma one_snd : (1 : Z2Skew).snd = 0 := rfl
@[simp] lemma mul_fst (x y : Z2Skew) : (x * y).fst = x.fst + y.fst := rfl
@[simp] lemma mul_snd (x y : Z2Skew) : (x * y).snd = z2Sign x.fst * y.snd + x.snd := rfl
@[simp] lemma inv_fst (x : Z2Skew) : x⁻¹.fst = -x.fst := rfl
@[simp] lemma inv_snd (x : Z2Skew) : x⁻¹.snd = -(z2Sign x.fst * x.snd) := rfl

/-- Skew left brace structure on `Z2Skew`. -/
instance instSkewLeftBrace : SkewLeftBrace Z2Skew where
  mul_add a b c := by
    apply Z2Skew.ext <;>
      simp only [mul_fst, mul_snd, add_fst, add_snd, sub_fst, sub_snd] <;> ring

end Z2Skew

/-- `Z2Skew` has a non-abelian multiplicative group. -/
theorem z2Skew_nonabelian : ∃ x y : Z2Skew, x * y ≠ y * x := by
  refine ⟨⟨1, 0⟩, ⟨0, 1⟩, ?_⟩
  intro h
  have hs := congrArg Z2Skew.snd h
  simp [z2Sign_zero, z2Sign_one] at hs

/-- `Z2Skew` is a non-trivial skew left brace. -/
theorem z2Skew_not_isTrivial : ¬ SkewLeftBrace.IsTrivial Z2Skew := by
  intro h
  rw [SkewLeftBrace.isTrivial_iff] at h
  have hs := congrArg Z2Skew.snd (h ⟨1, 0⟩ ⟨0, 1⟩)
  simp [z2Sign_one] at hs

/-- Construct a Cartesian Hopf brace in `Type 0` from any skew left brace `B` via
`GrpObj.cartesianHopfObj`. -/
noncomputable def skewLeftBraceToHopfBrace (B : Type) [SkewLeftBrace B] : HopfBrace (Type 0) :=
  let m₁ : MonObj B :=
    { one := ↾fun _ ↦ (0 : B)
      mul := ↾fun p ↦ p.1 + p.2
      one_mul := by apply ConcreteCategory.hom_ext; rintro ⟨_, x⟩; exact zero_add x
      mul_one := by apply ConcreteCategory.hom_ext; rintro ⟨x, _⟩; exact add_zero x
      mul_assoc := by apply ConcreteCategory.hom_ext; rintro ⟨⟨x, y⟩, z⟩; exact add_assoc x y z }
  let g₁ : GrpObj B :=
    let := m₁
    { inv := ↾fun b ↦ -b
      left_inv := by apply ConcreteCategory.hom_ext; intro x; exact neg_add_cancel x
      right_inv := by apply ConcreteCategory.hom_ext; intro x; exact add_neg_cancel x }
  let m₂ : MonObj B :=
    { one := ↾fun _ ↦ (1 : B)
      mul := ↾fun p ↦ p.1 * p.2
      one_mul := by apply ConcreteCategory.hom_ext; rintro ⟨_, x⟩; exact one_mul x
      mul_one := by apply ConcreteCategory.hom_ext; rintro ⟨x, _⟩; exact mul_one x
      mul_assoc := by apply ConcreteCategory.hom_ext; rintro ⟨⟨x, y⟩, z⟩; exact mul_assoc x y z }
  let g₂ : GrpObj B :=
    let := m₂
    { inv := ↾fun b ↦ b⁻¹
      left_inv := by apply ConcreteCategory.hom_ext; intro x; exact inv_mul_cancel x
      right_inv := by apply ConcreteCategory.hom_ext; intro x; exact mul_inv_cancel x }
  let h₁ : HopfObj B := let := g₁; GrpObj.cartesianHopfObj B
  let h₂ : HopfObj B := let := g₂; GrpObj.cartesianHopfObj B
  { X := B
    hopf₁ := h₁
    hopf₂ := h₂
    comon_eq := by
      have h : ∀ {c₁ c₂ : ComonObj B},
          c₁.counit = c₂.counit → c₁.comul = c₂.comul → c₁ = c₂ := by
        rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ rfl rfl
        rfl
      exact h rfl rfl
    brace_compat := by
      let := h₁.toComonObj
      apply ConcreteCategory.hom_ext
      rintro ⟨a, b, c⟩
      change a * (b + c) = a * b + (-a + a * c)
      rw [SkewLeftBrace.mul_add, sub_eq_add_neg, add_assoc] }

lemma skewLeftBraceToHopfBrace_mul₁_apply (B : Type) [SkewLeftBrace B] (a b : B) :
    (skewLeftBraceToHopfBrace B).mul₁ (a, b) = a + b :=
  rfl

lemma skewLeftBraceToHopfBrace_mul₂_apply (B : Type) [SkewLeftBrace B] (a b : B) :
    (skewLeftBraceToHopfBrace B).mul₂ (a, b) = a * b :=
  rfl

/-- On `skewLeftBraceToHopfBrace B`, the induced action `Γ` coincides with
`SkewLeftBrace.lambdaFun`. -/
theorem skewLeftBraceToHopfBrace_gamma_apply (B : Type) [SkewLeftBrace B] (a b : B) :
    (skewLeftBraceToHopfBrace B).gamma (a, b) = SkewLeftBrace.lambdaFun a b :=
  rfl

/-- Every Cartesian Hopf brace `skewLeftBraceToHopfBrace B` is cocommutative. -/
theorem skewLeftBraceToHopfBrace_isCocomm (B : Type) [SkewLeftBrace B] :
    (skewLeftBraceToHopfBrace B).IsCocomm := by
  rw [HopfBrace.isCocomm_iff]
  apply ConcreteCategory.hom_ext
  intro x
  rfl

/-- Concrete cocommutative Hopf brace `z2HopfBrace` in `Type 0` induced by `Z2Skew`. -/
noncomputable def z2HopfBrace : HopfBrace (Type 0) :=
  skewLeftBraceToHopfBrace Z2Skew

/-- The two Hopf algebra multiplications of `z2HopfBrace` are distinct. -/
theorem z2HopfBrace_mul₁_ne_mul₂ : z2HopfBrace.mul₁ ≠ z2HopfBrace.mul₂ := by
  intro h
  have hv := congrFun (congrArg (fun f : Z2Skew ⊗ Z2Skew ⟶ Z2Skew ↦ (f : _ → _)) h)
    ((⟨1, 0⟩ : Z2Skew), (⟨0, 1⟩ : Z2Skew))
  change (skewLeftBraceToHopfBrace Z2Skew).mul₁ (⟨1, 0⟩, ⟨0, 1⟩) =
    (skewLeftBraceToHopfBrace Z2Skew).mul₂ (⟨1, 0⟩, ⟨0, 1⟩) at hv
  rw [skewLeftBraceToHopfBrace_mul₁_apply, skewLeftBraceToHopfBrace_mul₂_apply] at hv
  have hs := congrArg Z2Skew.snd hv
  simp [z2Sign_one] at hs

/-- Evaluation of `z2HopfBrace.gamma` on `(⟨1, 0⟩, ⟨0, 1⟩)`. -/
theorem z2HopfBrace_gamma_val :
    z2HopfBrace.gamma ((⟨1, 0⟩ : Z2Skew), (⟨0, 1⟩ : Z2Skew)) = ⟨0, -1⟩ := by
  change (skewLeftBraceToHopfBrace Z2Skew).gamma (⟨1, 0⟩, ⟨0, 1⟩) = ⟨0, -1⟩
  rw [skewLeftBraceToHopfBrace_gamma_apply, SkewLeftBrace.lambdaFun_apply]
  apply Z2Skew.ext <;> simp [z2Sign_one]

/-- The induced action `z2HopfBrace.gamma` differs from the trivial counit action. -/
theorem z2HopfBrace_gamma_nontrivial :
    z2HopfBrace.gamma ≠ z2HopfBrace.counit ▷ Z2Skew ≫ (λ_ Z2Skew).hom := by
  intro h
  have hv := congrFun (congrArg (fun f : Z2Skew ⊗ Z2Skew ⟶ Z2Skew ↦ (f : _ → _)) h)
    ((⟨1, 0⟩ : Z2Skew), (⟨0, 1⟩ : Z2Skew))
  change z2HopfBrace.gamma ((⟨1, 0⟩ : Z2Skew), (⟨0, 1⟩ : Z2Skew)) = ⟨0, 1⟩ at hv
  rw [z2HopfBrace_gamma_val] at hv
  have hs := congrArg Z2Skew.snd hv
  simp at hs

/-- `z2HopfBrace` is cocommutative. -/
theorem z2HopfBrace_isCocomm : z2HopfBrace.IsCocomm :=
  skewLeftBraceToHopfBrace_isCocomm Z2Skew

/-- Carrier wrapper equipping `Z2Skew` with its multiplicative group `(Z2Skew, *)`. -/
@[ext]
structure Z2Mult where
  /-- Underlying `Z2Skew` element. -/
  val : Z2Skew
  deriving DecidableEq

namespace Z2Mult

/-- Multiplicative group instance on `Z2Mult` inherited from `Z2Skew`. -/
instance instGroup : Group Z2Mult where
  one := ⟨1⟩
  mul x y := ⟨x.val * y.val⟩
  inv x := ⟨x.val⁻¹⟩
  mul_assoc x y z := by apply Z2Mult.ext; exact mul_assoc x.val y.val z.val
  one_mul x := by apply Z2Mult.ext; exact one_mul x.val
  mul_one x := by apply Z2Mult.ext; exact mul_one x.val
  inv_mul_cancel x := by apply Z2Mult.ext; exact inv_mul_cancel x.val

@[simp] lemma one_val : (1 : Z2Mult).val = 1 := rfl
@[simp] lemma mul_val (x y : Z2Mult) : (x * y).val = x.val * y.val := rfl
@[simp] lemma inv_val (x : Z2Mult) : x⁻¹.val = x.val⁻¹ := rfl

end Z2Mult

/-- Carrier wrapper equipping `Z2Skew` with its additive group `(Z2Skew, +)`. -/
@[ext]
structure Z2Add where
  /-- Underlying `Z2Skew` element. -/
  val : Z2Skew
  deriving DecidableEq

namespace Z2Add

/-- Group instance on `Z2Add` given by the additive group `(Z2Skew, +)`. -/
instance instGroup : Group Z2Add where
  one := ⟨0⟩
  mul x y := ⟨x.val + y.val⟩
  inv x := ⟨-x.val⟩
  mul_assoc x y z := by apply Z2Add.ext; exact add_assoc x.val y.val z.val
  one_mul x := by apply Z2Add.ext; exact zero_add x.val
  mul_one x := by apply Z2Add.ext; exact add_zero x.val
  inv_mul_cancel x := by apply Z2Add.ext; exact neg_add_cancel x.val

@[simp] lemma one_val : (1 : Z2Add).val = 0 := rfl
@[simp] lemma mul_val (x y : Z2Add) : (x * y).val = x.val + y.val := rfl
@[simp] lemma inv_val (x : Z2Add) : x⁻¹.val = -x.val := rfl

end Z2Add

/-- Cartesian Hopf algebra `HopfObj G` in `Type 0` for any group `G`. -/
@[instance_reducible]
noncomputable def groupHopfObj (G : Type) [Group G] : HopfObj G :=
  let m : MonObj G :=
    { one := ↾fun _ ↦ (1 : G)
      mul := ↾fun p ↦ p.1 * p.2
      one_mul := by apply ConcreteCategory.hom_ext; rintro ⟨_, x⟩; exact one_mul x
      mul_one := by apply ConcreteCategory.hom_ext; rintro ⟨x, _⟩; exact mul_one x
      mul_assoc := by apply ConcreteCategory.hom_ext; rintro ⟨⟨x, y⟩, z⟩; exact mul_assoc x y z }
  let g : GrpObj G :=
    let := m
    { inv := ↾fun x ↦ x⁻¹
      left_inv := by apply ConcreteCategory.hom_ext; intro x; exact inv_mul_cancel x
      right_inv := by apply ConcreteCategory.hom_ext; intro x; exact mul_inv_cancel x }
  let := g
  GrpObj.cartesianHopfObj G

/-- Non-degenerate cocommutative invertible 1-cocycle `z2Cocycle` in `Type 0` with distinct
carriers `A := Z2Mult` and `H := Z2Add` and non-trivial `λ`-action `φ_H`. -/
noncomputable def z2Cocycle : InvertibleCocycle (Type 0) :=
  let hA : HopfObj Z2Mult := groupHopfObj Z2Mult
  let hH : HopfObj Z2Add := groupHopfObj Z2Add
  let modH : let := hA.toMonObj; ModObj Z2Mult Z2Add :=
    let := hA.toMonObj
    { smul := ↾fun p ↦ ⟨SkewLeftBrace.lambdaFun p.1.val p.2.val⟩
      one_smul := by
        apply ConcreteCategory.hom_ext
        rintro ⟨_, b⟩
        exact congrArg Z2Add.mk (SkewLeftBrace.lambdaFun_one b.val)
      mul_smul := by
        apply ConcreteCategory.hom_ext
        rintro ⟨⟨a₁, a₂⟩, b⟩
        exact congrArg Z2Add.mk (SkewLeftBrace.lambdaFun_mul a₁.val a₂.val b.val) }
  { A := Z2Mult
    H := Z2Add
    hopfA := hA
    hopfH := hH
    modH := modH
    isModAlg :=
      let := hA.toBimonObj
      let := hH.toMonObj
      let := modH
      { smul_one := by
          apply ConcreteCategory.hom_ext
          rintro ⟨a, _⟩
          have h0 : SkewLeftBrace.lambdaFun a.val (0 : Z2Skew) = 0 := by
            simp [SkewLeftBrace.lambdaFun_apply]
          exact congrArg Z2Add.mk h0
        smul_mul := by
          apply ConcreteCategory.hom_ext
          rintro ⟨a, b, c⟩
          exact congrArg Z2Add.mk (SkewLeftBrace.lambdaFun_add a.val b.val c.val) }
    pi :=
      { hom := ↾fun a ↦ ⟨a.val⟩
        inv := ↾fun h ↦ ⟨h.val⟩
        hom_inv_id := rfl
        inv_hom_id := rfl }
    isComonHom_pi :=
      let := hA.toComonObj
      let := hH.toComonObj
      { hom_counit := by apply ConcreteCategory.hom_ext; intro a; rfl
        hom_comul := by apply ConcreteCategory.hom_ext; intro a; rfl }
    cocycle_eq := by
      let := hA.toComonObj
      let := modH
      apply ConcreteCategory.hom_ext
      rintro ⟨a, b⟩
      exact congrArg Z2Add.mk (SkewLeftBrace.mul_eq_add_lambdaFun a.val b.val) }

/-- `z2Cocycle` is cocommutative. -/
theorem z2Cocycle_isCocomm : z2Cocycle.IsCocomm := by
  rw [InvertibleCocycle.isCocomm_iff]
  apply ConcreteCategory.hom_ext
  intro h
  rfl

/-- The cocycle action `z2Cocycle.smul` is non-trivial. -/
theorem z2Cocycle_smul_nontrivial :
    z2Cocycle.smul ≠ z2Cocycle.counitA ▷ z2Cocycle.H ≫ (λ_ z2Cocycle.H).hom := by
  intro h
  have hv := congrFun
    (congrArg (fun f : z2Cocycle.A ⊗ z2Cocycle.H ⟶ z2Cocycle.H ↦ (f : _ → _)) h)
    ((⟨⟨1, 0⟩⟩ : Z2Mult), (⟨⟨0, 1⟩⟩ : Z2Add))
  change (⟨SkewLeftBrace.lambdaFun (⟨1, 0⟩ : Z2Skew) (⟨0, 1⟩ : Z2Skew)⟩ : Z2Add) =
    (⟨⟨0, 1⟩⟩ : Z2Add) at hv
  have hs := congrArg (fun x : Z2Add ↦ x.val.snd) hv
  simp [SkewLeftBrace.lambdaFun_apply, z2Sign_one] at hs

/-- Non-degenerate left `z2Cocycle`-module `z2CocycleMod` with `M := ℤ`, `N := Multiplicative ℤ`,
parity-sign actions `φ_M`, `ψ_M`, `φ_N`, and `gamma` given by `toAdd`/`ofAdd`. -/
noncomputable def z2CocycleMod : CocycleMod z2Cocycle :=
  let modAM : let := z2Cocycle.hopfA.toMonObj; ModObj z2Cocycle.A ℤ :=
    let := z2Cocycle.hopfA.toMonObj
    { smul := ↾fun (p : Z2Mult × ℤ) ↦ z2Sign p.1.val.fst * p.2
      one_smul := by
        apply ConcreteCategory.hom_ext
        rintro ⟨_, m⟩
        change z2Sign 0 * m = m
        simp [z2Sign_zero]
      mul_smul := by
        apply ConcreteCategory.hom_ext
        rintro ⟨⟨(a₁ : Z2Mult), (a₂ : Z2Mult)⟩, m⟩
        change z2Sign (a₁.val.fst + a₂.val.fst) * m =
          z2Sign a₁.val.fst * (z2Sign a₂.val.fst * m)
        rw [z2Sign_add, mul_assoc] }
  let modHM : let := z2Cocycle.hopfH.toMonObj; ModObj z2Cocycle.H ℤ :=
    let := z2Cocycle.hopfH.toMonObj
    { smul := ↾fun (p : Z2Add × ℤ) ↦ z2Sign p.1.val.snd * p.2
      one_smul := by
        apply ConcreteCategory.hom_ext
        rintro ⟨_, m⟩
        change z2Sign 0 * m = m
        simp [z2Sign_zero]
      mul_smul := by
        apply ConcreteCategory.hom_ext
        rintro ⟨⟨(c₁ : Z2Add), (c₂ : Z2Add)⟩, m⟩
        change z2Sign (c₁.val.snd + c₂.val.snd) * m =
          z2Sign c₁.val.snd * (z2Sign c₂.val.snd * m)
        rw [z2Sign_add, mul_assoc] }
  let modAN : let := z2Cocycle.hopfA.toMonObj; ModObj z2Cocycle.A (Multiplicative ℤ) :=
    let := z2Cocycle.hopfA.toMonObj
    { smul := ↾fun (p : Z2Mult × Multiplicative ℤ) ↦
        Multiplicative.ofAdd (z2Sign (p.1.val.fst + p.1.val.snd) * p.2.toAdd)
      one_smul := by
        apply ConcreteCategory.hom_ext
        rintro ⟨_, n⟩
        apply Multiplicative.toAdd.injective
        change z2Sign (0 + 0) * n.toAdd = n.toAdd
        simp [z2Sign_zero]
      mul_smul := by
        apply ConcreteCategory.hom_ext
        rintro ⟨⟨(a₁ : Z2Mult), (a₂ : Z2Mult)⟩, n⟩
        apply Multiplicative.toAdd.injective
        change z2Sign ((a₁.val.fst + a₂.val.fst) +
            (z2Sign a₁.val.fst * a₂.val.snd + a₁.val.snd)) * n.toAdd =
          z2Sign (a₁.val.fst + a₁.val.snd) * (z2Sign (a₂.val.fst + a₂.val.snd) * n.toAdd)
        have hpar : z2Sign ((a₁.val.fst + a₂.val.fst) +
              (z2Sign a₁.val.fst * a₂.val.snd + a₁.val.snd)) =
            z2Sign (a₁.val.fst + a₁.val.snd) * z2Sign (a₂.val.fst + a₂.val.snd) := by
          rw [← z2Sign_add]
          simp only [z2Sign, Int.even_add]
          by_cases h1 : Even a₁.val.fst <;> by_cases h2 : Even a₂.val.fst <;>
            by_cases h3 : Even a₁.val.snd <;> by_cases h4 : Even a₂.val.snd <;>
            simp [h1, h2, h3, h4]
        rw [hpar, mul_assoc] }
  { M := ℤ
    N := Multiplicative ℤ
    modAM := modAM
    modHM := modHM
    compat_smul := by
      let := z2Cocycle.hopfA.toMonObj
      let := z2Cocycle.hopfH.toMonObj
      let := modAM
      let := modHM
      apply ConcreteCategory.hom_ext
      rintro ⟨(a : Z2Mult), (c : Z2Add), m⟩
      change z2Sign a.val.fst * (z2Sign c.val.snd * m) =
        z2Sign (-a.val.snd + (z2Sign a.val.fst * c.val.snd + a.val.snd)) * (z2Sign a.val.fst * m)
      have hc : z2Sign (-a.val.snd + (z2Sign a.val.fst * c.val.snd + a.val.snd)) =
          z2Sign c.val.snd := by
        have heq : -a.val.snd + (z2Sign a.val.fst * c.val.snd + a.val.snd) =
            z2Sign a.val.fst * c.val.snd := by ring
        rw [heq, z2Sign_mul_left]
      rw [hc]
      ring
    modAN := modAN
    gamma :=
      { hom := ↾Multiplicative.toAdd
        inv := ↾Multiplicative.ofAdd
        hom_inv_id := rfl
        inv_hom_id := rfl }
    gamma_compat := by
      let := z2Cocycle.hopfA.toMonObj
      let := z2Cocycle.hopfH.toMonObj
      let := modAM
      let := modHM
      let := modAN
      apply ConcreteCategory.hom_ext
      rintro ⟨(a : Z2Mult), n⟩
      change z2Sign (a.val.fst + a.val.snd) * n.toAdd =
        z2Sign a.val.snd * (z2Sign a.val.fst * n.toAdd)
      rw [z2Sign_add]
      ring }

/-- The left `z2Cocycle.A`-action `z2CocycleMod.smulAM` is non-trivial. -/
theorem z2CocycleMod_smulAM_nontrivial :
    z2CocycleMod.smulAM ≠ z2Cocycle.counitA ▷ z2CocycleMod.M ≫ (λ_ z2CocycleMod.M).hom := by
  intro h
  have hv := congrFun
    (congrArg (fun f : z2Cocycle.A ⊗ z2CocycleMod.M ⟶ z2CocycleMod.M ↦ (f : _ → _)) h)
    ((⟨⟨1, 0⟩⟩ : Z2Mult), (1 : ℤ))
  change z2Sign 1 * 1 = (1 : ℤ) at hv
  simp [z2Sign_one] at hv

/-- The left `z2Cocycle.H`-action `z2CocycleMod.smulHM` is non-trivial. -/
theorem z2CocycleMod_smulHM_nontrivial :
    z2CocycleMod.smulHM ≠ z2Cocycle.counitH ▷ z2CocycleMod.M ≫ (λ_ z2CocycleMod.M).hom := by
  intro h
  have hv := congrFun
    (congrArg (fun f : z2Cocycle.H ⊗ z2CocycleMod.M ⟶ z2CocycleMod.M ↦ (f : _ → _)) h)
    ((⟨⟨0, 1⟩⟩ : Z2Add), (1 : ℤ))
  change z2Sign 1 * 1 = (1 : ℤ) at hv
  simp [z2Sign_one] at hv

/-- The left `z2Cocycle.A`-action `z2CocycleMod.smulAN` on `Multiplicative ℤ` is non-trivial. -/
theorem z2CocycleMod_smulAN_nontrivial :
    z2CocycleMod.smulAN ≠ z2Cocycle.counitA ▷ z2CocycleMod.N ≫ (λ_ z2CocycleMod.N).hom := by
  intro h
  have hv := congrFun
    (congrArg (fun f : z2Cocycle.A ⊗ z2CocycleMod.N ⟶ z2CocycleMod.N ↦ (f : _ → _)) h)
    ((⟨⟨1, 0⟩⟩ : Z2Mult), Multiplicative.ofAdd (1 : ℤ))
  have ht := congrArg Multiplicative.toAdd hv
  change z2Sign (1 + 0) * 1 = (1 : ℤ) at ht
  simp [z2Sign_one] at ht

/-- Non-identity endomorphism `m ↦ 2 * m` in `CocycleMod z2Cocycle`. -/
noncomputable def z2CocycleModMulTwo : z2CocycleMod ⟶ z2CocycleMod where
  h := ↾fun (m : ℤ) ↦ 2 * m
  l := ↾fun (n : Multiplicative ℤ) ↦ Multiplicative.ofAdd (2 * n.toAdd)
  isModHomA_h :=
    let := z2Cocycle.hopfA.toMonObj
    let := z2CocycleMod.modAM
    { smul_hom := by
        apply ConcreteCategory.hom_ext
        rintro ⟨(a : Z2Mult), (m : ℤ)⟩
        change 2 * (z2Sign a.val.fst * m) = z2Sign a.val.fst * (2 * m)
        ring }
  isModHomH_h :=
    let := z2Cocycle.hopfH.toMonObj
    let := z2CocycleMod.modHM
    { smul_hom := by
        apply ConcreteCategory.hom_ext
        rintro ⟨(c : Z2Add), (m : ℤ)⟩
        change 2 * (z2Sign c.val.snd * m) = z2Sign c.val.snd * (2 * m)
        ring }
  isModHomA_l :=
    let := z2Cocycle.hopfA.toMonObj
    let := z2CocycleMod.modAN
    { smul_hom := by
        apply ConcreteCategory.hom_ext
        rintro ⟨(a : Z2Mult), (n : Multiplicative ℤ)⟩
        apply Multiplicative.toAdd.injective
        change 2 * (z2Sign (a.val.fst + a.val.snd) * n.toAdd) =
          z2Sign (a.val.fst + a.val.snd) * (2 * n.toAdd)
        ring }
  hom_gamma := rfl

/-- `z2CocycleModMulTwo` is not the identity morphism on `z2CocycleMod`. -/
theorem z2CocycleModMulTwo_ne_id : z2CocycleModMulTwo ≠ 𝟙 z2CocycleMod := by
  intro h
  have hv := congrFun
    (congrArg (fun φ : z2CocycleMod ⟶ z2CocycleMod ↦ (φ.h : z2CocycleMod.M → z2CocycleMod.M)) h)
    (1 : ℤ)
  change (2 * 1 : ℤ) = 1 at hv
  omega

/-- Symmetric monoidal category instance witness on `CocycleMod z2Cocycle`. -/
@[instance_reducible]
noncomputable def z2CocycleModSymm :
    let := cocycleModMonoidalCategory z2Cocycle z2Cocycle_isCocomm
    SymmetricCategory (CocycleMod z2Cocycle) :=
  cocycleModSymmetricCategory z2Cocycle z2Cocycle_isCocomm

/-- Symmetric monoidal category instance witness on `BraceMod z2HopfBrace`. -/
@[instance_reducible]
noncomputable def z2BraceModSymm :
    let := braceModMonoidalCategory z2HopfBrace z2HopfBrace_isCocomm
    SymmetricCategory (BraceMod z2HopfBrace) :=
  braceModSymmetricCategory z2HopfBrace z2HopfBrace_isCocomm

/-- Instantiated equivalence `CocycleMod z2Cocycle ≌ BraceMod z2Cocycle.toHopfBrace`. -/
noncomputable def z2CocycleModEquivBraceMod :
    CocycleMod z2Cocycle ≌ BraceMod z2Cocycle.toHopfBrace :=
  cocycleModEquivBraceMod z2Cocycle

/-- Instantiated equivalence `CocycleMod (braceToIC z2HopfBrace) ≌ BraceMod z2HopfBrace`. -/
noncomputable def z2BraceToICModEquivBraceMod :
    CocycleMod (braceToIC z2HopfBrace) ≌ BraceMod z2HopfBrace :=
  braceToICModEquivBraceMod z2HopfBrace

/-- Transported left Hopf-brace module `(cocycleModToBraceModFunctor z2Cocycle).obj z2CocycleMod`.
-/
noncomputable def z2TransportedBraceMod : BraceMod z2Cocycle.toHopfBrace :=
  (cocycleModToBraceModFunctor z2Cocycle).obj z2CocycleMod

/-- The two Hopf actions on `z2TransportedBraceMod` are distinct. -/
theorem z2TransportedBraceMod_smul_ne :
    z2TransportedBraceMod.smul₁ ≠ z2TransportedBraceMod.smul₂ := by
  intro h
  have hv := congrFun
    (congrArg (fun f : z2Cocycle.toHopfBrace.X ⊗ z2TransportedBraceMod.M ⟶
      z2TransportedBraceMod.M ↦ (f : _ → _)) h)
    ((⟨⟨1, 0⟩⟩ : Z2Add), (1 : ℤ))
  change z2Sign 0 * 1 = z2Sign (1 + 0) * 1 at hv
  simp [z2Sign_zero, z2Sign_one] at hv

end CartesianWitnesses

section SweedlerWitnesses

open ModuleCat.MonoidalCategory (tensor_ext tensor_ext₃ tensor_ext₃' tensorHom_tmul)

/-- 4-dimensional `ℚ`-vector space `ModuleCat.of ℚ (Fin 4 → ℚ)` with basis `1, g, x, gx`. -/
abbrev sweedlerCarrier : ModuleCat.{0} ℚ :=
  ModuleCat.of ℚ (Fin 4 → ℚ)

/-- Standard basis vector `eᵢ` in `sweedlerCarrier` (`0 ↦ 1`, `1 ↦ g`, `2 ↦ x`, `3 ↦ gx`). -/
def sweedlerBasis (i : Fin 4) : sweedlerCarrier :=
  Pi.single i 1

private lemma sw_vec_expand (v : sweedlerCarrier) :
    v = v 0 • sweedlerBasis 0 + v 1 • sweedlerBasis 1 +
      v 2 • sweedlerBasis 2 + v 3 • sweedlerBasis 3 := by
  ext i
  fin_cases i <;> simp [sweedlerBasis]

private lemma sw_hom_ext {M N : ModuleCat.{0} ℚ} {f g : M ⟶ N} (h : ∀ x, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ h

private lemma sw_tensor_ext {M N K : ModuleCat.{0} ℚ} {f g : M ⊗ N ⟶ K}
    (h : ∀ m n, f (m ⊗ₜ[ℚ] n) = g (m ⊗ₜ[ℚ] n)) : f = g :=
  tensor_ext h

private lemma sw_hom_eq_of_basis {M : ModuleCat.{0} ℚ} {f g : sweedlerCarrier ⟶ M}
    (h : ∀ i : Fin 4, f (sweedlerBasis i) = g (sweedlerBasis i)) : f = g := by
  refine sw_hom_ext fun v ↦ ?_
  conv_lhs => rw [sw_vec_expand v]
  conv_rhs => rw [sw_vec_expand v]
  simp only [map_add, map_smul, h]

private lemma sw_tensor_hom_eq_of_basis {M : ModuleCat.{0} ℚ}
    {f g : sweedlerCarrier ⊗ sweedlerCarrier ⟶ M}
    (h : ∀ i j : Fin 4,
      f (sweedlerBasis i ⊗ₜ[ℚ] sweedlerBasis j) = g (sweedlerBasis i ⊗ₜ[ℚ] sweedlerBasis j)) :
    f = g := by
  refine sw_tensor_ext fun u v ↦ ?_
  conv_lhs => rw [sw_vec_expand u, sw_vec_expand v]
  conv_rhs => rw [sw_vec_expand u, sw_vec_expand v]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add,
    TensorProduct.smul_tmul_smul, map_add, map_smul, h]

private lemma sw_tmul_smul_right (r : ℚ) (a b : sweedlerCarrier) :
    a ⊗ₜ[ℚ] (r • b) = r • (a ⊗ₜ[ℚ] b) :=
  TensorProduct.tmul_smul r a b

/-- Coordinate formula for the first multiplication `μ₁` of the Sweedler Hopf brace. -/
def sweedlerMul₁Fn (u v : Fin 4 → ℚ) : Fin 4 → ℚ :=
  ![u 0 * v 0 + u 1 * v 1,
    u 0 * v 1 + u 1 * v 0,
    u 0 * v 2 + u 2 * v 0 + u 1 * v 3 - u 3 * v 1,
    u 0 * v 3 + u 3 * v 0 + u 1 * v 2 - u 2 * v 1]

/-- Counit `ε` of the 4-dimensional Sweedler coalgebra (`1 ↦ 1, g ↦ 1, x ↦ 0, gx ↦ 0`). -/
def sweedlerCounit : sweedlerCarrier ⟶ 𝟙_ (ModuleCat.{0} ℚ) :=
  ModuleCat.ofHom
    { toFun := fun v ↦ v 0 + v 1
      map_add' := fun x y ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun r x ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

/-- Comultiplication `Δ` of the 4-dimensional Sweedler coalgebra:
`1 ↦ 1⊗1`, `g ↦ g⊗g`, `x ↦ x⊗1 + g⊗x`, `gx ↦ gx⊗g + 1⊗gx`. -/
noncomputable def sweedlerComul : sweedlerCarrier ⟶ sweedlerCarrier ⊗ sweedlerCarrier :=
  ModuleCat.ofHom
    { toFun := fun v ↦
        v 0 • (sweedlerBasis 0 ⊗ₜ[ℚ] sweedlerBasis 0) +
        v 1 • (sweedlerBasis 1 ⊗ₜ[ℚ] sweedlerBasis 1) +
        v 2 • (sweedlerBasis 2 ⊗ₜ[ℚ] sweedlerBasis 0 + sweedlerBasis 1 ⊗ₜ[ℚ] sweedlerBasis 2) +
        v 3 • (sweedlerBasis 3 ⊗ₜ[ℚ] sweedlerBasis 1 + sweedlerBasis 0 ⊗ₜ[ℚ] sweedlerBasis 3)
      map_add' := fun x y ↦ by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun r x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }

private lemma sweedlerCounit_apply (v : sweedlerCarrier) : sweedlerCounit v = v 0 + v 1 := rfl

private lemma sweedlerComul_apply (v : sweedlerCarrier) :
    sweedlerComul v =
      v 0 • (sweedlerBasis 0 ⊗ₜ[ℚ] sweedlerBasis 0) +
      v 1 • (sweedlerBasis 1 ⊗ₜ[ℚ] sweedlerBasis 1) +
      v 2 • (sweedlerBasis 2 ⊗ₜ[ℚ] sweedlerBasis 0 + sweedlerBasis 1 ⊗ₜ[ℚ] sweedlerBasis 2) +
      v 3 • (sweedlerBasis 3 ⊗ₜ[ℚ] sweedlerBasis 1 + sweedlerBasis 0 ⊗ₜ[ℚ] sweedlerBasis 3) :=
  rfl

private lemma sweedlerComul_e0 :
    sweedlerComul (sweedlerBasis 0) = sweedlerBasis 0 ⊗ₜ[ℚ] sweedlerBasis 0 := by
  rw [sweedlerComul_apply]; simp [sweedlerBasis]

private lemma sweedlerComul_e1 :
    sweedlerComul (sweedlerBasis 1) = sweedlerBasis 1 ⊗ₜ[ℚ] sweedlerBasis 1 := by
  rw [sweedlerComul_apply]; simp [sweedlerBasis]

private lemma sweedlerComul_e2 :
    sweedlerComul (sweedlerBasis 2) =
      sweedlerBasis 2 ⊗ₜ[ℚ] sweedlerBasis 0 + sweedlerBasis 1 ⊗ₜ[ℚ] sweedlerBasis 2 := by
  rw [sweedlerComul_apply]; simp [sweedlerBasis]

private lemma sweedlerComul_e3 :
    sweedlerComul (sweedlerBasis 3) =
      sweedlerBasis 3 ⊗ₜ[ℚ] sweedlerBasis 1 + sweedlerBasis 0 ⊗ₜ[ℚ] sweedlerBasis 3 := by
  rw [sweedlerComul_apply]; simp [sweedlerBasis]

private lemma sw_fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  revert i; decide

/-- Shared coalgebra `ComonObj` structure on `sweedlerCarrier`. -/
@[instance_reducible]
noncomputable def sweedlerComonObj : ComonObj sweedlerCarrier where
  counit := sweedlerCounit
  comul := sweedlerComul
  counit_comul := by
    apply sw_hom_eq_of_basis
    intro i
    change (sweedlerComul ≫ sweedlerCounit ▷ sweedlerCarrier) (sweedlerBasis i) =
      (λ_ sweedlerCarrier).inv (sweedlerBasis i)
    rw [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.leftUnitor_inv_apply]
    rcases sw_fin4_cases i with rfl | rfl | rfl | rfl
    · rw [sweedlerComul_e0, ModuleCat.MonoidalCategory.whiskerRight_apply, sweedlerCounit_apply]
      simp [sweedlerBasis]
    · rw [sweedlerComul_e1, ModuleCat.MonoidalCategory.whiskerRight_apply, sweedlerCounit_apply]
      simp [sweedlerBasis]
    · rw [sweedlerComul_e2, map_add, ModuleCat.MonoidalCategory.whiskerRight_apply,
        ModuleCat.MonoidalCategory.whiskerRight_apply, sweedlerCounit_apply, sweedlerCounit_apply]
      simp [sweedlerBasis]
    · rw [sweedlerComul_e3, map_add, ModuleCat.MonoidalCategory.whiskerRight_apply,
        ModuleCat.MonoidalCategory.whiskerRight_apply, sweedlerCounit_apply, sweedlerCounit_apply]
      simp [sweedlerBasis]
  comul_counit := by
    apply sw_hom_eq_of_basis
    intro i
    change (sweedlerComul ≫ sweedlerCarrier ◁ sweedlerCounit) (sweedlerBasis i) =
      (ρ_ sweedlerCarrier).inv (sweedlerBasis i)
    rw [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.rightUnitor_inv_apply]
    rcases sw_fin4_cases i with rfl | rfl | rfl | rfl
    · rw [sweedlerComul_e0, ModuleCat.MonoidalCategory.whiskerLeft_apply, sweedlerCounit_apply]
      simp [sweedlerBasis]
    · rw [sweedlerComul_e1, ModuleCat.MonoidalCategory.whiskerLeft_apply, sweedlerCounit_apply]
      simp [sweedlerBasis]
    · rw [sweedlerComul_e2, map_add, ModuleCat.MonoidalCategory.whiskerLeft_apply,
        ModuleCat.MonoidalCategory.whiskerLeft_apply, sweedlerCounit_apply, sweedlerCounit_apply]
      simp [sweedlerBasis]
    · rw [sweedlerComul_e3, map_add, ModuleCat.MonoidalCategory.whiskerLeft_apply,
        ModuleCat.MonoidalCategory.whiskerLeft_apply, sweedlerCounit_apply, sweedlerCounit_apply]
      simp [sweedlerBasis]
  comul_assoc := by
    apply sw_hom_eq_of_basis
    intro i
    change (sweedlerComul ≫ sweedlerCarrier ◁ sweedlerComul) (sweedlerBasis i) =
      (sweedlerComul ≫ sweedlerComul ▷ sweedlerCarrier ≫
        (α_ sweedlerCarrier sweedlerCarrier sweedlerCarrier).hom) (sweedlerBasis i)
    repeat rw [ModuleCat.comp_apply]
    rcases sw_fin4_cases i with rfl | rfl | rfl | rfl
    · rw [sweedlerComul_e0, ModuleCat.MonoidalCategory.whiskerLeft_apply,
        ModuleCat.MonoidalCategory.whiskerRight_apply, sweedlerComul_e0,
        ModuleCat.MonoidalCategory.associator_hom_apply]
    · rw [sweedlerComul_e1, ModuleCat.MonoidalCategory.whiskerLeft_apply,
        ModuleCat.MonoidalCategory.whiskerRight_apply, sweedlerComul_e1,
        ModuleCat.MonoidalCategory.associator_hom_apply]
    · rw [sweedlerComul_e2, map_add, map_add, map_add,
        ModuleCat.MonoidalCategory.whiskerLeft_apply,
        ModuleCat.MonoidalCategory.whiskerLeft_apply,
        ModuleCat.MonoidalCategory.whiskerRight_apply,
        ModuleCat.MonoidalCategory.whiskerRight_apply,
        sweedlerComul_e0, sweedlerComul_e1, sweedlerComul_e2]
      repeat rw [TensorProduct.add_tmul]
      repeat rw [TensorProduct.tmul_add]
      repeat rw [map_add]
      repeat rw [ModuleCat.MonoidalCategory.associator_hom_apply]
      abel
    · rw [sweedlerComul_e3, map_add, map_add, map_add,
        ModuleCat.MonoidalCategory.whiskerLeft_apply,
        ModuleCat.MonoidalCategory.whiskerLeft_apply,
        ModuleCat.MonoidalCategory.whiskerRight_apply,
        ModuleCat.MonoidalCategory.whiskerRight_apply,
        sweedlerComul_e0, sweedlerComul_e1, sweedlerComul_e3]
      repeat rw [TensorProduct.add_tmul]
      repeat rw [TensorProduct.tmul_add]
      repeat rw [map_add]
      repeat rw [ModuleCat.MonoidalCategory.associator_hom_apply]
      abel

/-- Unit `η` of the Sweedler Hopf algebras (`r ↦ r • 1`). -/
def sweedlerOne : 𝟙_ (ModuleCat.{0} ℚ) ⟶ sweedlerCarrier :=
  ModuleCat.ofHom
    { toFun := fun r ↦ r • sweedlerBasis 0
      map_add' := fun r s ↦ add_smul r s _
      map_smul' := fun r s ↦ smul_eq_mul r s ▸ mul_smul r s _ }

private lemma sweedlerOne_apply (r : ℚ) : sweedlerOne r = r • sweedlerBasis 0 := rfl

/-- First multiplication `μ₁` of the Sweedler Hopf brace (`g·₁x = gx`, `x·₁g = -gx`). -/
noncomputable def sweedlerMul₁ : sweedlerCarrier ⊗ sweedlerCarrier ⟶ sweedlerCarrier :=
  ModuleCat.ofHom <| TensorProduct.lift <| LinearMap.mk₂ ℚ sweedlerMul₁Fn
    (fun u₁ u₂ v ↦ by ext k; fin_cases k <;> simp [sweedlerMul₁Fn] <;> ring)
    (fun r u v ↦ by ext k; fin_cases k <;> simp [sweedlerMul₁Fn] <;> ring)
    (fun u v₁ v₂ ↦ by ext k; fin_cases k <;> simp [sweedlerMul₁Fn] <;> ring)
    (fun r u v ↦ by ext k; fin_cases k <;> simp [sweedlerMul₁Fn] <;> ring)

/-- First antipode `λ₁` (`1 ↦ 1, g ↦ g, x ↦ -gx, gx ↦ x`). -/
def sweedlerAntipode₁ : sweedlerCarrier ⟶ sweedlerCarrier :=
  ModuleCat.ofHom
    { toFun := fun u ↦ ![u 0, u 1, u 3, -u 2]
      map_add' := fun u v ↦ by ext k; fin_cases k <;> simp; ring
      map_smul' := fun r u ↦ by ext k; fin_cases k <;> simp }

/-- Second multiplication `μ₂ = (β_ V V).hom ≫ μ₁` (`g·₂x = -gx`, `x·₂g = gx`). -/
noncomputable def sweedlerMul₂ : sweedlerCarrier ⊗ sweedlerCarrier ⟶ sweedlerCarrier :=
  (β_ sweedlerCarrier sweedlerCarrier).hom ≫ sweedlerMul₁

/-- Second antipode `λ₂` (`1 ↦ 1, g ↦ g, x ↦ gx, gx ↦ -x`). -/
def sweedlerAntipode₂ : sweedlerCarrier ⟶ sweedlerCarrier :=
  ModuleCat.ofHom
    { toFun := fun u ↦ ![u 0, u 1, -u 3, u 2]
      map_add' := fun u v ↦ by ext k; fin_cases k <;> simp; ring
      map_smul' := fun r u ↦ by ext k; fin_cases k <;> simp }

private lemma sweedlerAntipode₁_apply (u : sweedlerCarrier) :
    sweedlerAntipode₁ u = ![u 0, u 1, u 3, -u 2] := rfl

private lemma sweedlerAntipode₂_apply (u : sweedlerCarrier) :
    sweedlerAntipode₂ u = ![u 0, u 1, -u 3, u 2] := rfl

private lemma sweedlerMul₁_tmul (u v : sweedlerCarrier) :
    sweedlerMul₁ (u ⊗ₜ[ℚ] v) = sweedlerMul₁Fn u v := rfl

private lemma sweedlerMul₂_tmul (u v : sweedlerCarrier) :
    sweedlerMul₂ (u ⊗ₜ[ℚ] v) = sweedlerMul₁Fn v u := rfl

private lemma sw_tensorμ_eq (a₁ a₂ b₁ b₂ : sweedlerCarrier) :
    (tensorμ sweedlerCarrier sweedlerCarrier sweedlerCarrier sweedlerCarrier)
      ((a₁ ⊗ₜ[ℚ] a₂) ⊗ₜ[ℚ] (b₁ ⊗ₜ[ℚ] b₂)) = (a₁ ⊗ₜ[ℚ] b₁) ⊗ₜ[ℚ] (a₂ ⊗ₜ[ℚ] b₂) := rfl

private lemma sw_mul₁_0_left (j : Fin 4) :
    sweedlerMul₁ (sweedlerBasis 0 ⊗ₜ[ℚ] sweedlerBasis j) = sweedlerBasis j := by
  rw [sweedlerMul₁_tmul]
  rcases sw_fin4_cases j with rfl | rfl | rfl | rfl <;>
    (ext k; fin_cases k <;> simp [sweedlerMul₁Fn, sweedlerBasis])

private lemma sw_mul₁_0_right (i : Fin 4) :
    sweedlerMul₁ (sweedlerBasis i ⊗ₜ[ℚ] sweedlerBasis 0) = sweedlerBasis i := by
  rw [sweedlerMul₁_tmul]
  rcases sw_fin4_cases i with rfl | rfl | rfl | rfl <;>
    (ext k; fin_cases k <;> simp [sweedlerMul₁Fn, sweedlerBasis])

private lemma sw_mul₁_11 :
    sweedlerMul₁ (sweedlerBasis 1 ⊗ₜ[ℚ] sweedlerBasis 1) = sweedlerBasis 0 := by
  rw [sweedlerMul₁_tmul]; ext k; fin_cases k <;> simp [sweedlerMul₁Fn, sweedlerBasis]

private lemma sw_mul₁_12 :
    sweedlerMul₁ (sweedlerBasis 1 ⊗ₜ[ℚ] sweedlerBasis 2) = sweedlerBasis 3 := by
  rw [sweedlerMul₁_tmul]; ext k; fin_cases k <;> simp [sweedlerMul₁Fn, sweedlerBasis]

private lemma sw_mul₁_21 :
    sweedlerMul₁ (sweedlerBasis 2 ⊗ₜ[ℚ] sweedlerBasis 1) = -sweedlerBasis 3 := by
  rw [sweedlerMul₁_tmul]; ext k; fin_cases k <;> simp [sweedlerMul₁Fn, sweedlerBasis]

private lemma sw_mul₁_13 :
    sweedlerMul₁ (sweedlerBasis 1 ⊗ₜ[ℚ] sweedlerBasis 3) = sweedlerBasis 2 := by
  rw [sweedlerMul₁_tmul]; ext k; fin_cases k <;> simp [sweedlerMul₁Fn, sweedlerBasis]

private lemma sw_mul₁_31 :
    sweedlerMul₁ (sweedlerBasis 3 ⊗ₜ[ℚ] sweedlerBasis 1) = -sweedlerBasis 2 := by
  rw [sweedlerMul₁_tmul]; ext k; fin_cases k <;> simp [sweedlerMul₁Fn, sweedlerBasis]

private lemma sw_mul₁_nil {i j : Fin 4} (hi : i = 2 ∨ i = 3) (hj : j = 2 ∨ j = 3) :
    sweedlerMul₁ (sweedlerBasis i ⊗ₜ[ℚ] sweedlerBasis j) = 0 := by
  rw [sweedlerMul₁_tmul]; change sweedlerMul₁Fn _ _ = (0 : Fin 4 → ℚ)
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    (ext k; fin_cases k <;> simp [sweedlerMul₁Fn, sweedlerBasis])

private lemma sw_mul₁_comul_basis (i j : Fin 4) :
    (sweedlerMul₁ ≫ sweedlerComul) (sweedlerBasis i ⊗ₜ[ℚ] sweedlerBasis j) =
      ((sweedlerComul ⊗ₘ sweedlerComul) ≫
        tensorμ sweedlerCarrier sweedlerCarrier sweedlerCarrier sweedlerCarrier ≫
        (sweedlerMul₁ ⊗ₘ sweedlerMul₁)) (sweedlerBasis i ⊗ₜ[ℚ] sweedlerBasis j) := by
  repeat rw [ModuleCat.comp_apply]
  rw [tensorHom_tmul]
  rcases sw_fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases sw_fin4_cases j with rfl | rfl | rfl | rfl
  · rw [sw_mul₁_0_left, sweedlerComul_e0, sw_tensorμ_eq, tensorHom_tmul, sw_mul₁_0_left]
  · rw [sw_mul₁_0_left, sweedlerComul_e0, sweedlerComul_e1, sw_tensorμ_eq, tensorHom_tmul,
      sw_mul₁_0_left]
  · rw [sw_mul₁_0_left, sweedlerComul_e0, sweedlerComul_e2, TensorProduct.tmul_add, map_add,
      sw_tensorμ_eq, sw_tensorμ_eq, map_add, tensorHom_tmul, tensorHom_tmul,
      sw_mul₁_0_left, sw_mul₁_0_left, sw_mul₁_0_left]
  · rw [sw_mul₁_0_left, sweedlerComul_e0, sweedlerComul_e3, TensorProduct.tmul_add, map_add,
      sw_tensorμ_eq, sw_tensorμ_eq, map_add, tensorHom_tmul, tensorHom_tmul,
      sw_mul₁_0_left, sw_mul₁_0_left, sw_mul₁_0_left]
  · rw [sw_mul₁_0_right, sweedlerComul_e1, sweedlerComul_e0, sw_tensorμ_eq, tensorHom_tmul,
      sw_mul₁_0_right]
  · rw [sw_mul₁_11, sweedlerComul_e0, sweedlerComul_e1, sw_tensorμ_eq, tensorHom_tmul,
      sw_mul₁_11]
  · rw [sw_mul₁_12, sweedlerComul_e3, sweedlerComul_e1, sweedlerComul_e2, TensorProduct.tmul_add,
      map_add, sw_tensorμ_eq, sw_tensorμ_eq, map_add, tensorHom_tmul, tensorHom_tmul,
      sw_mul₁_12, sw_mul₁_0_right, sw_mul₁_11]
  · rw [sw_mul₁_13, sweedlerComul_e2, sweedlerComul_e1, sweedlerComul_e3, TensorProduct.tmul_add,
      map_add, sw_tensorμ_eq, sw_tensorμ_eq, map_add, tensorHom_tmul, tensorHom_tmul,
      sw_mul₁_13, sw_mul₁_11, sw_mul₁_0_right]
  · rw [sw_mul₁_0_right, sweedlerComul_e2, sweedlerComul_e0, TensorProduct.add_tmul, map_add,
      sw_tensorμ_eq, sw_tensorμ_eq, map_add, tensorHom_tmul, tensorHom_tmul,
      sw_mul₁_0_right, sw_mul₁_0_right, sw_mul₁_0_right]
  · rw [sw_mul₁_21, map_neg, sweedlerComul_e3, sweedlerComul_e2, sweedlerComul_e1,
      TensorProduct.add_tmul, map_add, sw_tensorμ_eq, sw_tensorμ_eq, map_add, tensorHom_tmul,
      tensorHom_tmul, sw_mul₁_21, sw_mul₁_0_left, sw_mul₁_11,
      TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    abel
  · rw [sw_mul₁_nil (Or.inl rfl) (Or.inl rfl), map_zero, sweedlerComul_e2]
    repeat rw [TensorProduct.add_tmul]
    repeat rw [TensorProduct.tmul_add]
    repeat rw [map_add]
    repeat rw [sw_tensorμ_eq]
    repeat rw [tensorHom_tmul]
    rw [sw_mul₁_nil (Or.inl rfl) (Or.inl rfl)]
    repeat rw [sw_mul₁_0_left]
    rw [sw_mul₁_21, sw_mul₁_12, sw_mul₁_0_right, sw_mul₁_11,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, TensorProduct.neg_tmul]
    abel
  · rw [sw_mul₁_nil (Or.inl rfl) (Or.inr rfl), map_zero, sweedlerComul_e2, sweedlerComul_e3]
    repeat rw [TensorProduct.add_tmul]
    repeat rw [TensorProduct.tmul_add]
    repeat rw [map_add]
    repeat rw [sw_tensorμ_eq]
    repeat rw [tensorHom_tmul]
    rw [sw_mul₁_nil (Or.inl rfl) (Or.inr rfl)]
    repeat rw [sw_mul₁_0_left]
    repeat rw [sw_mul₁_0_right]
    rw [sw_mul₁_13, sw_mul₁_21, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      TensorProduct.tmul_neg]
    abel
  · rw [sw_mul₁_0_right, sweedlerComul_e3, sweedlerComul_e0, TensorProduct.add_tmul, map_add,
      sw_tensorμ_eq, sw_tensorμ_eq, map_add, tensorHom_tmul, tensorHom_tmul,
      sw_mul₁_0_right, sw_mul₁_0_right, sw_mul₁_0_right]
  · rw [sw_mul₁_31, map_neg, sweedlerComul_e2, sweedlerComul_e3, sweedlerComul_e1,
      TensorProduct.add_tmul, map_add, sw_tensorμ_eq, sw_tensorμ_eq, map_add, tensorHom_tmul,
      tensorHom_tmul, sw_mul₁_31, sw_mul₁_11, sw_mul₁_0_left,
      TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    abel
  · rw [sw_mul₁_nil (Or.inr rfl) (Or.inl rfl), map_zero, sweedlerComul_e3, sweedlerComul_e2]
    repeat rw [TensorProduct.add_tmul]
    repeat rw [TensorProduct.tmul_add]
    repeat rw [map_add]
    repeat rw [sw_tensorμ_eq]
    repeat rw [tensorHom_tmul]
    rw [sw_mul₁_nil (Or.inr rfl) (Or.inl rfl)]
    repeat rw [sw_mul₁_0_right]
    rw [sw_mul₁_31, sw_mul₁_12, sw_mul₁_0_left, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      TensorProduct.neg_tmul]
    abel
  · rw [sw_mul₁_nil (Or.inr rfl) (Or.inr rfl), map_zero, sweedlerComul_e3]
    repeat rw [TensorProduct.add_tmul]
    repeat rw [TensorProduct.tmul_add]
    repeat rw [map_add]
    repeat rw [sw_tensorμ_eq]
    repeat rw [tensorHom_tmul]
    rw [sw_mul₁_nil (Or.inr rfl) (Or.inr rfl), sw_mul₁_11]
    repeat rw [sw_mul₁_0_right]
    rw [sw_mul₁_13, sw_mul₁_0_left, sw_mul₁_31, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      TensorProduct.tmul_neg]
    abel

private lemma sw_one_comul :
    sweedlerOne ≫ sweedlerComul =
      (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv ≫ (sweedlerOne ⊗ₘ sweedlerOne) := by
  apply sw_hom_ext
  intro (r : ℚ)
  repeat rw [ModuleCat.comp_apply]
  rw [sweedlerOne_apply, map_smul, sweedlerComul_e0,
    ModuleCat.MonoidalCategory.leftUnitor_inv_apply, tensorHom_tmul,
    sweedlerOne_apply 1, sweedlerOne_apply r, one_smul, sw_tmul_smul_right]

private lemma sw_one_counit : sweedlerOne ≫ sweedlerCounit = 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) := by
  apply sw_hom_ext
  intro (r : ℚ)
  change sweedlerCounit (sweedlerOne r) = r
  rw [sweedlerOne_apply, sweedlerCounit_apply]; simp [sweedlerBasis]

/-- First Sweedler Hopf algebra `H₁` in `ModuleCat.{0} ℚ`. -/
@[instance_reducible]
noncomputable def sweedlerHopf₁ : HopfObj sweedlerCarrier where
  toComonObj := sweedlerComonObj
  one := sweedlerOne
  mul := sweedlerMul₁
  one_mul := by
    refine sw_tensor_ext fun (r : ℚ) v ↦ ?_
    change ((sweedlerOne ▷ sweedlerCarrier) ≫ sweedlerMul₁) (r ⊗ₜ[ℚ] v) =
      (λ_ sweedlerCarrier).hom (r ⊗ₜ[ℚ] v)
    rw [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
      ModuleCat.MonoidalCategory.leftUnitor_hom_apply, sweedlerOne_apply, sweedlerMul₁_tmul]
    ext k; fin_cases k <;> simp [sweedlerMul₁Fn, sweedlerBasis]
  mul_one := by
    refine sw_tensor_ext fun v (r : ℚ) ↦ ?_
    change ((sweedlerCarrier ◁ sweedlerOne) ≫ sweedlerMul₁) (v ⊗ₜ[ℚ] r) =
      (ρ_ sweedlerCarrier).hom (v ⊗ₜ[ℚ] r)
    rw [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply,
      ModuleCat.MonoidalCategory.rightUnitor_hom_apply, sweedlerOne_apply, sweedlerMul₁_tmul]
    ext k; fin_cases k <;> simp [sweedlerMul₁Fn, sweedlerBasis] <;> ring
  mul_assoc := by
    apply tensor_ext₃'
    intro u v w
    change ((sweedlerMul₁ ▷ sweedlerCarrier) ≫ sweedlerMul₁) (u ⊗ₜ[ℚ] v ⊗ₜ[ℚ] w) =
      ((α_ sweedlerCarrier sweedlerCarrier sweedlerCarrier).hom ≫
        (sweedlerCarrier ◁ sweedlerMul₁) ≫ sweedlerMul₁) (u ⊗ₜ[ℚ] v ⊗ₜ[ℚ] w)
    repeat rw [ModuleCat.comp_apply]
    rw [ModuleCat.MonoidalCategory.whiskerRight_apply,
      ModuleCat.MonoidalCategory.associator_hom_apply,
      ModuleCat.MonoidalCategory.whiskerLeft_apply,
      sweedlerMul₁_tmul, sweedlerMul₁_tmul, sweedlerMul₁_tmul, sweedlerMul₁_tmul]
    ext k; fin_cases k <;> simp [sweedlerMul₁Fn] <;> ring
  mul_comul := by exact sw_tensor_hom_eq_of_basis sw_mul₁_comul_basis
  one_comul := by exact sw_one_comul
  mul_counit := by
    refine sw_tensor_ext fun u v ↦ ?_
    change (sweedlerMul₁ ≫ sweedlerCounit) (u ⊗ₜ[ℚ] v) =
      ((sweedlerCounit ⊗ₘ sweedlerCounit) ≫ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom) (u ⊗ₜ[ℚ] v)
    repeat rw [ModuleCat.comp_apply]
    rw [sweedlerMul₁_tmul, sweedlerCounit_apply, tensorHom_tmul,
      ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
      sweedlerCounit_apply, sweedlerCounit_apply, smul_eq_mul]
    simp [sweedlerMul₁Fn]; ring
  one_counit := by exact sw_one_counit
  antipode := sweedlerAntipode₁
  antipode_left := by
    apply sw_hom_eq_of_basis
    intro i
    change (sweedlerComul ≫ sweedlerAntipode₁ ▷ sweedlerCarrier ≫ sweedlerMul₁)
        (sweedlerBasis i) = (sweedlerCounit ≫ sweedlerOne) (sweedlerBasis i)
    repeat rw [ModuleCat.comp_apply]
    rw [sweedlerCounit_apply, sweedlerOne_apply]
    rcases sw_fin4_cases i with rfl | rfl | rfl | rfl
    · rw [sweedlerComul_e0, ModuleCat.MonoidalCategory.whiskerRight_apply,
        sweedlerAntipode₁_apply, sweedlerMul₁_tmul]
      ext k; fin_cases k <;> simp [sweedlerMul₁Fn, sweedlerBasis]
    · rw [sweedlerComul_e1, ModuleCat.MonoidalCategory.whiskerRight_apply,
        sweedlerAntipode₁_apply, sweedlerMul₁_tmul]
      ext k; fin_cases k <;> simp [sweedlerMul₁Fn, sweedlerBasis]
    · rw [sweedlerComul_e2, map_add, ModuleCat.MonoidalCategory.whiskerRight_apply,
        ModuleCat.MonoidalCategory.whiskerRight_apply, map_add,
        sweedlerAntipode₁_apply, sweedlerAntipode₁_apply, sweedlerMul₁_tmul, sweedlerMul₁_tmul]
      ext k; fin_cases k <;> simp [sweedlerMul₁Fn, sweedlerBasis]
    · rw [sweedlerComul_e3, map_add, ModuleCat.MonoidalCategory.whiskerRight_apply,
        ModuleCat.MonoidalCategory.whiskerRight_apply, map_add,
        sweedlerAntipode₁_apply, sweedlerAntipode₁_apply, sweedlerMul₁_tmul, sweedlerMul₁_tmul]
      ext k; fin_cases k <;> simp [sweedlerMul₁Fn, sweedlerBasis]
  antipode_right := by
    apply sw_hom_eq_of_basis
    intro i
    change (sweedlerComul ≫ sweedlerCarrier ◁ sweedlerAntipode₁ ≫ sweedlerMul₁)
        (sweedlerBasis i) = (sweedlerCounit ≫ sweedlerOne) (sweedlerBasis i)
    repeat rw [ModuleCat.comp_apply]
    rw [sweedlerCounit_apply, sweedlerOne_apply]
    rcases sw_fin4_cases i with rfl | rfl | rfl | rfl
    · rw [sweedlerComul_e0, ModuleCat.MonoidalCategory.whiskerLeft_apply,
        sweedlerAntipode₁_apply, sweedlerMul₁_tmul]
      ext k; fin_cases k <;> simp [sweedlerMul₁Fn, sweedlerBasis]
    · rw [sweedlerComul_e1, ModuleCat.MonoidalCategory.whiskerLeft_apply,
        sweedlerAntipode₁_apply, sweedlerMul₁_tmul]
      ext k; fin_cases k <;> simp [sweedlerMul₁Fn, sweedlerBasis]
    · rw [sweedlerComul_e2, map_add, ModuleCat.MonoidalCategory.whiskerLeft_apply,
        ModuleCat.MonoidalCategory.whiskerLeft_apply, map_add,
        sweedlerAntipode₁_apply, sweedlerAntipode₁_apply, sweedlerMul₁_tmul, sweedlerMul₁_tmul]
      ext k; fin_cases k <;> simp [sweedlerMul₁Fn, sweedlerBasis]
    · rw [sweedlerComul_e3, map_add, ModuleCat.MonoidalCategory.whiskerLeft_apply,
        ModuleCat.MonoidalCategory.whiskerLeft_apply, map_add,
        sweedlerAntipode₁_apply, sweedlerAntipode₁_apply, sweedlerMul₁_tmul, sweedlerMul₁_tmul]
      ext k; fin_cases k <;> simp [sweedlerMul₁Fn, sweedlerBasis]

private lemma sw_mul₂_comul_aux :
    let := sweedlerComonObj
    sweedlerMul₂ ≫ Δ[sweedlerCarrier] =
      (Δ[sweedlerCarrier] ⊗ₘ Δ[sweedlerCarrier]) ≫
        tensorμ sweedlerCarrier sweedlerCarrier sweedlerCarrier sweedlerCarrier ≫
        (sweedlerMul₂ ⊗ₘ sweedlerMul₂) := by
  have hm1 : sweedlerMul₁ ≫ sweedlerComul =
      (sweedlerComul ⊗ₘ sweedlerComul) ≫
        tensorμ sweedlerCarrier sweedlerCarrier sweedlerCarrier sweedlerCarrier ≫
        (sweedlerMul₁ ⊗ₘ sweedlerMul₁) := sweedlerHopf₁.mul_comul
  change ((β_ sweedlerCarrier sweedlerCarrier).hom ≫ sweedlerMul₁) ≫ sweedlerComul =
    (sweedlerComul ⊗ₘ sweedlerComul) ≫
      tensorμ sweedlerCarrier sweedlerCarrier sweedlerCarrier sweedlerCarrier ≫
      (((β_ sweedlerCarrier sweedlerCarrier).hom ≫ sweedlerMul₁) ⊗ₘ
        ((β_ sweedlerCarrier sweedlerCarrier).hom ≫ sweedlerMul₁))
  rw [Category.assoc, hm1,
    ← BraidedCategory.braiding_naturality_assoc (f := sweedlerComul) (g := sweedlerComul),
    ← tensorHom_comp_tensorHom (β_ sweedlerCarrier sweedlerCarrier).hom
      (β_ sweedlerCarrier sweedlerCarrier).hom sweedlerMul₁ sweedlerMul₁]
  have hbraid :
      (β_ (sweedlerCarrier ⊗ sweedlerCarrier) (sweedlerCarrier ⊗ sweedlerCarrier)).hom ≫
          tensorμ sweedlerCarrier sweedlerCarrier sweedlerCarrier sweedlerCarrier =
        tensorμ sweedlerCarrier sweedlerCarrier sweedlerCarrier sweedlerCarrier ≫
          ((β_ sweedlerCarrier sweedlerCarrier).hom ⊗ₘ
            (β_ sweedlerCarrier sweedlerCarrier).hom) := by
    apply tensor_ext
    intro p q
    induction p using TensorProduct.inductionOn with
    | tmul a b =>
      induction q using TensorProduct.inductionOn with
      | tmul c d => rfl
      | add q₁ q₂ hq₁ hq₂ => simp only [TensorProduct.tmul_add, map_add, hq₁, hq₂]
    | add p₁ p₂ hp₁ hp₂ => simp only [TensorProduct.add_tmul, map_add, hp₁, hp₂]
  rw [reassoc_of% hbraid]

/-- Second Sweedler Hopf algebra `H₂ = H₁^{op}` in `ModuleCat.{0} ℚ`. -/
@[instance_reducible]
noncomputable def sweedlerHopf₂ : HopfObj sweedlerCarrier where
  toComonObj := sweedlerComonObj
  one := sweedlerOne
  mul := sweedlerMul₂
  one_mul := by
    refine sw_tensor_ext fun (r : ℚ) v ↦ ?_
    change ((sweedlerOne ▷ sweedlerCarrier) ≫ sweedlerMul₂) (r ⊗ₜ[ℚ] v) =
      (λ_ sweedlerCarrier).hom (r ⊗ₜ[ℚ] v)
    rw [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
      ModuleCat.MonoidalCategory.leftUnitor_hom_apply, sweedlerOne_apply, sweedlerMul₂_tmul]
    ext k; fin_cases k <;> simp [sweedlerMul₁Fn, sweedlerBasis] <;> ring
  mul_one := by
    refine sw_tensor_ext fun v (r : ℚ) ↦ ?_
    change ((sweedlerCarrier ◁ sweedlerOne) ≫ sweedlerMul₂) (v ⊗ₜ[ℚ] r) =
      (ρ_ sweedlerCarrier).hom (v ⊗ₜ[ℚ] r)
    rw [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply,
      ModuleCat.MonoidalCategory.rightUnitor_hom_apply, sweedlerOne_apply, sweedlerMul₂_tmul]
    ext k; fin_cases k <;> simp [sweedlerMul₁Fn, sweedlerBasis]
  mul_assoc := by
    apply tensor_ext₃'
    intro u v w
    change ((sweedlerMul₂ ▷ sweedlerCarrier) ≫ sweedlerMul₂) (u ⊗ₜ[ℚ] v ⊗ₜ[ℚ] w) =
      ((α_ sweedlerCarrier sweedlerCarrier sweedlerCarrier).hom ≫
        (sweedlerCarrier ◁ sweedlerMul₂) ≫ sweedlerMul₂) (u ⊗ₜ[ℚ] v ⊗ₜ[ℚ] w)
    repeat rw [ModuleCat.comp_apply]
    rw [ModuleCat.MonoidalCategory.whiskerRight_apply,
      ModuleCat.MonoidalCategory.associator_hom_apply,
      ModuleCat.MonoidalCategory.whiskerLeft_apply,
      sweedlerMul₂_tmul, sweedlerMul₂_tmul, sweedlerMul₂_tmul, sweedlerMul₂_tmul]
    ext k; fin_cases k <;> simp [sweedlerMul₁Fn] <;> ring
  mul_comul := by exact sw_mul₂_comul_aux
  one_comul := by exact sw_one_comul
  mul_counit := by
    refine sw_tensor_ext fun u v ↦ ?_
    change (sweedlerMul₂ ≫ sweedlerCounit) (u ⊗ₜ[ℚ] v) =
      ((sweedlerCounit ⊗ₘ sweedlerCounit) ≫ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom) (u ⊗ₜ[ℚ] v)
    repeat rw [ModuleCat.comp_apply]
    rw [sweedlerMul₂_tmul, sweedlerCounit_apply, tensorHom_tmul,
      ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
      sweedlerCounit_apply, sweedlerCounit_apply, smul_eq_mul]
    simp [sweedlerMul₁Fn]; ring
  one_counit := by exact sw_one_counit
  antipode := sweedlerAntipode₂
  antipode_left := by
    apply sw_hom_eq_of_basis
    intro i
    change (sweedlerComul ≫ sweedlerAntipode₂ ▷ sweedlerCarrier ≫ sweedlerMul₂)
        (sweedlerBasis i) = (sweedlerCounit ≫ sweedlerOne) (sweedlerBasis i)
    repeat rw [ModuleCat.comp_apply]
    rw [sweedlerCounit_apply, sweedlerOne_apply]
    rcases sw_fin4_cases i with rfl | rfl | rfl | rfl
    · rw [sweedlerComul_e0, ModuleCat.MonoidalCategory.whiskerRight_apply,
        sweedlerAntipode₂_apply, sweedlerMul₂_tmul]
      ext k; fin_cases k <;> simp [sweedlerMul₁Fn, sweedlerBasis]
    · rw [sweedlerComul_e1, ModuleCat.MonoidalCategory.whiskerRight_apply,
        sweedlerAntipode₂_apply, sweedlerMul₂_tmul]
      ext k; fin_cases k <;> simp [sweedlerMul₁Fn, sweedlerBasis]
    · rw [sweedlerComul_e2, map_add, ModuleCat.MonoidalCategory.whiskerRight_apply,
        ModuleCat.MonoidalCategory.whiskerRight_apply, map_add,
        sweedlerAntipode₂_apply, sweedlerAntipode₂_apply, sweedlerMul₂_tmul, sweedlerMul₂_tmul]
      ext k; fin_cases k <;> simp [sweedlerMul₁Fn, sweedlerBasis]
    · rw [sweedlerComul_e3, map_add, ModuleCat.MonoidalCategory.whiskerRight_apply,
        ModuleCat.MonoidalCategory.whiskerRight_apply, map_add,
        sweedlerAntipode₂_apply, sweedlerAntipode₂_apply, sweedlerMul₂_tmul, sweedlerMul₂_tmul]
      ext k; fin_cases k <;> simp [sweedlerMul₁Fn, sweedlerBasis]
  antipode_right := by
    apply sw_hom_eq_of_basis
    intro i
    change (sweedlerComul ≫ sweedlerCarrier ◁ sweedlerAntipode₂ ≫ sweedlerMul₂)
        (sweedlerBasis i) = (sweedlerCounit ≫ sweedlerOne) (sweedlerBasis i)
    repeat rw [ModuleCat.comp_apply]
    rw [sweedlerCounit_apply, sweedlerOne_apply]
    rcases sw_fin4_cases i with rfl | rfl | rfl | rfl
    · rw [sweedlerComul_e0, ModuleCat.MonoidalCategory.whiskerLeft_apply,
        sweedlerAntipode₂_apply, sweedlerMul₂_tmul]
      ext k; fin_cases k <;> simp [sweedlerMul₁Fn, sweedlerBasis]
    · rw [sweedlerComul_e1, ModuleCat.MonoidalCategory.whiskerLeft_apply,
        sweedlerAntipode₂_apply, sweedlerMul₂_tmul]
      ext k; fin_cases k <;> simp [sweedlerMul₁Fn, sweedlerBasis]
    · rw [sweedlerComul_e2, map_add, ModuleCat.MonoidalCategory.whiskerLeft_apply,
        ModuleCat.MonoidalCategory.whiskerLeft_apply, map_add,
        sweedlerAntipode₂_apply, sweedlerAntipode₂_apply, sweedlerMul₂_tmul, sweedlerMul₂_tmul]
      ext k; fin_cases k <;> simp [sweedlerMul₁Fn, sweedlerBasis]
    · rw [sweedlerComul_e3, map_add, ModuleCat.MonoidalCategory.whiskerLeft_apply,
        ModuleCat.MonoidalCategory.whiskerLeft_apply, map_add,
        sweedlerAntipode₂_apply, sweedlerAntipode₂_apply, sweedlerMul₂_tmul, sweedlerMul₂_tmul]
      ext k; fin_cases k <;> simp [sweedlerMul₁Fn, sweedlerBasis]

/-- Coordinate formula for the induced action `Γ` of `sweedlerHopfBrace`. -/
def sweedlerGammaFn (u v : Fin 4 → ℚ) : Fin 4 → ℚ :=
  ![u 0 * v 0 + u 1 * v 0,
    u 0 * v 1 + u 1 * v 1,
    u 0 * v 2 - u 1 * v 2 + 2 * (u 2 + u 3) * v 1,
    u 0 * v 3 - u 1 * v 3]

private lemma sw_gamma_eval (u v : sweedlerCarrier) :
    let := sweedlerComonObj
    (Δ[sweedlerCarrier] ▷ sweedlerCarrier ≫
      (α_ sweedlerCarrier sweedlerCarrier sweedlerCarrier).hom ≫
      (sweedlerAntipode₁ ⊗ₘ sweedlerMul₂) ≫ sweedlerMul₁) (u ⊗ₜ[ℚ] v) = sweedlerGammaFn u v := by
  let := sweedlerComonObj
  change sweedlerMul₁ ((sweedlerAntipode₁ ⊗ₘ sweedlerMul₂)
    ((α_ sweedlerCarrier sweedlerCarrier sweedlerCarrier).hom
      ((sweedlerComul u) ⊗ₜ[ℚ] v))) = sweedlerGammaFn u v
  rw [sweedlerComul_apply]
  repeat rw [TensorProduct.add_tmul]
  repeat rw [← TensorProduct.smul_tmul']
  repeat rw [TensorProduct.add_tmul]
  simp only [map_add, map_smul]
  repeat rw [ModuleCat.MonoidalCategory.associator_hom_apply]
  repeat rw [tensorHom_tmul]
  repeat rw [sweedlerAntipode₁_apply]
  repeat rw [sweedlerMul₂_tmul]
  repeat rw [sweedlerMul₁_tmul]
  ext k; fin_cases k <;> simp [sweedlerMul₁Fn, sweedlerBasis, sweedlerGammaFn] <;> ring

/-- The 4-dimensional non-cocommutative Sweedler-type Hopf brace in `ModuleCat.{0} ℚ`. -/
noncomputable def sweedlerHopfBrace : HopfBrace (ModuleCat.{0} ℚ) where
  X := sweedlerCarrier
  hopf₁ := sweedlerHopf₁
  hopf₂ := sweedlerHopf₂
  comon_eq := rfl
  brace_compat := by
    let := sweedlerComonObj
    apply tensor_ext₃
    intro u v w
    change sweedlerMul₂ (u ⊗ₜ[ℚ] sweedlerMul₁ (v ⊗ₜ[ℚ] w)) =
      sweedlerMul₁ ((sweedlerMul₂ ⊗ₘ
          (Δ[sweedlerCarrier] ▷ sweedlerCarrier ≫
            (α_ sweedlerCarrier sweedlerCarrier sweedlerCarrier).hom ≫
            (sweedlerAntipode₁ ⊗ₘ sweedlerMul₂) ≫ sweedlerMul₁))
        (tensorμ sweedlerCarrier sweedlerCarrier sweedlerCarrier sweedlerCarrier
          ((sweedlerComul u) ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] w))))
    rw [sweedlerComul_apply]
    repeat rw [TensorProduct.add_tmul]
    repeat rw [← TensorProduct.smul_tmul']
    repeat rw [TensorProduct.add_tmul]
    simp only [map_add, map_smul]
    repeat rw [sw_tensorμ_eq]
    repeat rw [tensorHom_tmul]
    repeat rw [sw_gamma_eval]
    repeat rw [sweedlerMul₂_tmul]
    repeat rw [sweedlerMul₁_tmul]
    ext k; fin_cases k <;> simp [sweedlerMul₁Fn, sweedlerBasis, sweedlerGammaFn] <;> ring

/-- `sweedlerHopfBrace` is non-cocommutative. -/
theorem sweedlerHopfBrace_not_isCocomm : ¬ sweedlerHopfBrace.IsCocomm := by
  rw [HopfBrace.isCocomm_iff]
  intro h
  have hv := congrFun
    (congrArg (fun f : sweedlerCarrier ⟶ sweedlerCarrier ⊗ sweedlerCarrier ↦ (f : _ → _)) h)
    (sweedlerBasis 2)
  let func : TensorProduct ℚ (Fin 4 → ℚ) (Fin 4 → ℚ) →ₗ[ℚ] ℚ :=
    TensorProduct.lift <| LinearMap.mk₂ ℚ (fun a b : Fin 4 → ℚ ↦ a 2 * b 0)
      (fun a₁ a₂ b ↦ by simp; ring) (fun r a b ↦ by simp; ring)
      (fun a b₁ b₂ ↦ by simp; ring) (fun r a b ↦ by simp; ring)
  have hf := congrArg func hv
  change func ((β_ sweedlerCarrier sweedlerCarrier).hom (sweedlerComul (sweedlerBasis 2))) =
    func (sweedlerComul (sweedlerBasis 2)) at hf
  rw [sweedlerComul_e2, map_add, ModuleCat.MonoidalCategory.braiding_hom_apply,
    ModuleCat.MonoidalCategory.braiding_hom_apply, map_add] at hf
  simp [func, sweedlerBasis] at hf

/-- The two multiplications `μ₁` and `μ₂` of `sweedlerHopfBrace` are distinct. -/
theorem sweedlerHopfBrace_mul₁_ne_mul₂ : sweedlerHopfBrace.mul₁ ≠ sweedlerHopfBrace.mul₂ := by
  intro h
  have hv := congrFun
    (congrArg (fun f : sweedlerCarrier ⊗ sweedlerCarrier ⟶ sweedlerCarrier ↦ (f : _ → _)) h)
    (sweedlerBasis 1 ⊗ₜ[ℚ] sweedlerBasis 2)
  have h3 := congrFun hv 3
  change sweedlerMul₁ (sweedlerBasis 1 ⊗ₜ[ℚ] sweedlerBasis 2) 3 =
    sweedlerMul₂ (sweedlerBasis 1 ⊗ₜ[ℚ] sweedlerBasis 2) 3 at h3
  rw [sweedlerMul₁_tmul, sweedlerMul₂_tmul] at h3
  suffices h1 : (1 : ℚ) = -1 from absurd h1 (by decide)
  simpa [sweedlerMul₁Fn, sweedlerBasis] using h3

/-- On `x ⊗ g = Pi.single 2 1 ⊗ₜ Pi.single 1 1`, `sweedlerHopfBrace.gamma` yields `2 • x`. -/
theorem sweedlerHopfBrace_gamma_x_g :
    (sweedlerHopfBrace.gamma :
        ModuleCat.of ℚ (Fin 4 → ℚ) ⊗ ModuleCat.of ℚ (Fin 4 → ℚ) ⟶ ModuleCat.of ℚ (Fin 4 → ℚ))
      ((Pi.single 2 (1 : ℚ) : Fin 4 → ℚ) ⊗ₜ[ℚ] (Pi.single 1 (1 : ℚ) : Fin 4 → ℚ)) =
      (2 : ℚ) • (Pi.single 2 (1 : ℚ) : Fin 4 → ℚ) := by
  let := sweedlerComonObj
  change (Δ[sweedlerCarrier] ▷ sweedlerCarrier ≫
    (α_ sweedlerCarrier sweedlerCarrier sweedlerCarrier).hom ≫
    (sweedlerAntipode₁ ⊗ₘ sweedlerMul₂) ≫ sweedlerMul₁)
    (sweedlerBasis 2 ⊗ₜ[ℚ] sweedlerBasis 1) = (2 : ℚ) • sweedlerBasis 2
  rw [sw_gamma_eval]
  ext k; fin_cases k <;> simp [sweedlerGammaFn, sweedlerBasis]

/-- `sweedlerHopfBrace.gamma` is non-trivial (distinct from the counit action). -/
theorem sweedlerHopfBrace_gamma_nontrivial :
    sweedlerHopfBrace.gamma ≠
      sweedlerHopfBrace.counit ▷ sweedlerHopfBrace.X ≫ (λ_ sweedlerHopfBrace.X).hom := by
  intro h
  have hv := congrFun
    (congrArg (fun f : sweedlerCarrier ⊗ sweedlerCarrier ⟶ sweedlerCarrier ↦ (f : _ → _)) h)
    (sweedlerBasis 2 ⊗ₜ[ℚ] sweedlerBasis 1)
  change sweedlerHopfBrace.gamma
      ((Pi.single 2 (1 : ℚ) : Fin 4 → ℚ) ⊗ₜ[ℚ] (Pi.single 1 (1 : ℚ) : Fin 4 → ℚ)) =
    ((sweedlerHopfBrace.counit ▷ sweedlerHopfBrace.X ≫ (λ_ sweedlerHopfBrace.X).hom)
      (sweedlerBasis 2 ⊗ₜ[ℚ] sweedlerBasis 1)) at hv
  rw [sweedlerHopfBrace_gamma_x_g] at hv
  have h2 := congrFun hv 2
  change ((2 : ℚ) • (Pi.single 2 (1 : ℚ) : Fin 4 → ℚ)) 2 =
    ((sweedlerCounit (sweedlerBasis 2)) • sweedlerBasis 1) 2 at h2
  rw [sweedlerCounit_apply] at h2
  simp [sweedlerBasis] at h2

/-- The self module `BraceMod.self sweedlerHopfBrace` fails Zhu's condition (Remark `ch`). -/
theorem sweedlerSelf_not_isZhuModule : ¬ (BraceMod.self sweedlerHopfBrace).IsZhuModule := by
  intro h
  rw [BraceMod.self_isZhuModule_iff] at h
  have hv := congrFun
    (congrArg (fun f : sweedlerCarrier ⊗ sweedlerCarrier ⟶ sweedlerCarrier ⊗ sweedlerCarrier ↦
      (f : _ → _)) h)
    (sweedlerBasis 2 ⊗ₜ[ℚ] sweedlerBasis 1)
  let func : TensorProduct ℚ (Fin 4 → ℚ) (Fin 4 → ℚ) →ₗ[ℚ] ℚ :=
    TensorProduct.lift <| LinearMap.mk₂ ℚ (fun a b : Fin 4 → ℚ ↦ a 2 * b 0)
      (fun a₁ a₂ b ↦ by simp; ring) (fun r a b ↦ by simp; ring)
      (fun a b₁ b₂ ↦ by simp; ring) (fun r a b ↦ by simp; ring)
  have hf := congrArg func hv
  let gam : sweedlerCarrier ⊗ sweedlerCarrier ⟶ sweedlerCarrier := sweedlerHopfBrace.gamma
  have hgam : ∀ i j : Fin 4,
      gam (sweedlerBasis i ⊗ₜ[ℚ] sweedlerBasis j) =
        sweedlerGammaFn (sweedlerBasis i) (sweedlerBasis j) :=
    fun i j ↦ sw_gamma_eval (sweedlerBasis i) (sweedlerBasis j)
  change func ((gam ▷ sweedlerCarrier)
      ((α_ sweedlerCarrier sweedlerCarrier sweedlerCarrier).inv
        ((sweedlerCarrier ◁ (β_ sweedlerCarrier sweedlerCarrier).hom)
          ((α_ sweedlerCarrier sweedlerCarrier sweedlerCarrier).hom
            ((sweedlerComul (sweedlerBasis 2)) ⊗ₜ[ℚ] sweedlerBasis 1))))) =
    func ((gam ▷ sweedlerCarrier)
      ((α_ sweedlerCarrier sweedlerCarrier sweedlerCarrier).inv
        ((sweedlerCarrier ◁ (β_ sweedlerCarrier sweedlerCarrier).hom)
          ((α_ sweedlerCarrier sweedlerCarrier sweedlerCarrier).hom
            (((β_ sweedlerCarrier sweedlerCarrier).hom (sweedlerComul (sweedlerBasis 2))) ⊗ₜ[ℚ]
              sweedlerBasis 1))))) at hf
  rw [sweedlerComul_e2] at hf
  repeat rw [map_add] at hf
  repeat rw [ModuleCat.MonoidalCategory.braiding_hom_apply] at hf
  repeat rw [TensorProduct.add_tmul] at hf
  repeat rw [map_add] at hf
  repeat rw [ModuleCat.MonoidalCategory.associator_hom_apply] at hf
  repeat rw [ModuleCat.MonoidalCategory.whiskerLeft_apply] at hf
  repeat rw [ModuleCat.MonoidalCategory.braiding_hom_apply] at hf
  repeat rw [ModuleCat.MonoidalCategory.associator_inv_apply] at hf
  repeat rw [ModuleCat.MonoidalCategory.whiskerRight_apply] at hf
  repeat rw [hgam] at hf
  simp [func, sweedlerGammaFn, sweedlerBasis] at hf

/-- Invertible 1-cocycle associated to the 4-dimensional Sweedler Hopf brace. -/
noncomputable def sweedlerCocycle : InvertibleCocycle (ModuleCat.{0} ℚ) :=
  braceToIC sweedlerHopfBrace

/-- Non-identity endomorphism `(2 : ℚ) • 𝟙 _` on `BraceMod.self sweedlerHopfBrace`. -/
noncomputable def sweedlerSelfMulTwo :
    BraceMod.self sweedlerHopfBrace ⟶ BraceMod.self sweedlerHopfBrace where
  hom := ModuleCat.ofHom
    ((2 : ℚ) • (LinearMap.id : sweedlerCarrier →ₗ[ℚ] sweedlerCarrier))
  isModHom₁ :=
    let := sweedlerHopfBrace.hopf₁.toMonObj
    let := (BraceMod.self sweedlerHopfBrace).mod₁
    { smul_hom := by
        refine sw_tensor_ext fun (a b : sweedlerCarrier) ↦ ?_
        change (2 : ℚ) • sweedlerMul₁ (a ⊗ₜ[ℚ] b) = sweedlerMul₁ (a ⊗ₜ[ℚ] ((2 : ℚ) • b))
        rw [sw_tmul_smul_right, map_smul] }
  isModHom₂ :=
    let := sweedlerHopfBrace.hopf₂.toMonObj
    let := (BraceMod.self sweedlerHopfBrace).mod₂
    { smul_hom := by
        refine sw_tensor_ext fun (a b : sweedlerCarrier) ↦ ?_
        change (2 : ℚ) • sweedlerMul₂ (a ⊗ₜ[ℚ] b) = sweedlerMul₂ (a ⊗ₜ[ℚ] ((2 : ℚ) • b))
        rw [sw_tmul_smul_right, map_smul] }

/-- `sweedlerSelfMulTwo.hom` equals `(2 : ℚ) • 𝟙 sweedlerHopfBrace.X`. -/
lemma sweedlerSelfMulTwo_hom : sweedlerSelfMulTwo.hom = (2 : ℚ) • 𝟙 sweedlerHopfBrace.X := by
  apply sw_hom_ext
  intro x
  rfl

/-- `sweedlerSelfMulTwo` is not the identity morphism. -/
theorem sweedlerSelfMulTwo_ne_id :
    sweedlerSelfMulTwo ≠ 𝟙 (BraceMod.self sweedlerHopfBrace) := by
  intro h
  have hv := congrFun
    (congrArg (fun φ : BraceMod.self sweedlerHopfBrace ⟶ BraceMod.self sweedlerHopfBrace ↦
      (φ.hom : sweedlerCarrier → sweedlerCarrier)) h)
    (sweedlerBasis 0)
  have h0 := congrFun hv 0
  change (2 : ℚ) * (sweedlerBasis 0 0) = sweedlerBasis 0 0 at h0
  simp [sweedlerBasis] at h0

/-- Transported cocycle module
`(braceModToCocycleModFunctor sweedlerHopfBrace).obj (BraceMod.self sweedlerHopfBrace)`. -/
noncomputable def sweedlerSelfAsCocycleMod :
    CocycleMod (braceToIC sweedlerHopfBrace) :=
  (braceModToCocycleModFunctor sweedlerHopfBrace).obj (BraceMod.self sweedlerHopfBrace)

/-- The `A`-action on `sweedlerSelfAsCocycleMod.M` is non-trivial. -/
theorem sweedlerSelfAsCocycleMod_smulAM_nontrivial :
    sweedlerSelfAsCocycleMod.smulAM ≠
      sweedlerCocycle.counitA ▷ sweedlerSelfAsCocycleMod.M ≫
        (λ_ sweedlerSelfAsCocycleMod.M).hom := by
  intro h
  have hv := congrFun
    (congrArg (fun f : sweedlerCocycle.A ⊗ sweedlerSelfAsCocycleMod.M ⟶
      sweedlerSelfAsCocycleMod.M ↦ (f : _ → _)) h)
    (sweedlerBasis 2 ⊗ₜ[ℚ] sweedlerBasis 1)
  change sweedlerHopfBrace.gamma
      ((Pi.single 2 (1 : ℚ) : Fin 4 → ℚ) ⊗ₜ[ℚ] (Pi.single 1 (1 : ℚ) : Fin 4 → ℚ)) =
    ((sweedlerHopfBrace.counit ▷ sweedlerHopfBrace.X ≫ (λ_ sweedlerHopfBrace.X).hom)
      (sweedlerBasis 2 ⊗ₜ[ℚ] sweedlerBasis 1)) at hv
  rw [sweedlerHopfBrace_gamma_x_g] at hv
  have h2 := congrFun hv 2
  change ((2 : ℚ) • (Pi.single 2 (1 : ℚ) : Fin 4 → ℚ)) 2 =
    ((sweedlerCounit (sweedlerBasis 2)) • sweedlerBasis 1) 2 at h2
  rw [sweedlerCounit_apply] at h2
  simp [sweedlerBasis] at h2

end SweedlerWitnesses

end Papers.arxiv_2311_05233
