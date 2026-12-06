module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riley Britten, Michael Kinyon, Kenneth Kunen,
   and J. D. Phillips, "Loops with universal and semi-universal flexibility", arXiv:2312.06061 (v1),
   https://arxiv.org/abs/2312.06061. Original paper copyright (c) 2023 the author(s), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2312_06061.UFIPMoufang
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
/-!
# Middle Bol Loop Examples and Open Problems (Sections 5 and 7)

Section 5 examples and Section 7 problem reduction
from *Loops with universal and semi-universal flexibility* (`arXiv:2312.06061v1`):
- **Example 5.1** (`Table 2`, `MiddleBolLoop16`): 16-element flexible middle Bol loop
  whose right isotope by `⟨8⟩` is middle Bol but not flexible.
- **Example 5.2** (`WedgeExtLoop`, `WedgeExtLoopRaw`): exterior-power loop on `V × ⋀[K]^2 V`
  (non-flexible counterexample for literal `-2 • x`; `-x` gives UF, AAIP, and middle Bol).
- **Example 5.3** (`Table 3`, `UFLoop32`): 32-element commutative
  UF loop without AAIP, two principal isotope classes, minimal non-middle-Bol, and universal SAIP.
- **Section 7** (`problem1_implies_problem2`): non-Moufang SUF IP loop
  existence implies non-UF SUF loop existence.
-/
public section
namespace Papers.arxiv_2312_06061
open Loop
/-! ### Section 5, Example 5.1 (`Table 2`) -/
/-- The 16-element flexible middle Bol loop of `Table 2` on `Fin 16`, whose right
isotope by `⟨8⟩` is middle Bol but not flexible. -/
@[ext] structure MiddleBolLoop16 where
  /-- Underlying element index in `Fin 16`. -/
  val : Fin 16 deriving DecidableEq
namespace MiddleBolLoop16
/-- Packed hexadecimal rows encoding the multiplication table of `MiddleBolLoop16`. -/
def mulRows : Array Nat := #[0xfedcba9876543210, 0xefcdab8967452301, 0xdcfe98ba54761032,
  0xcdef89ab45670123, 0xba98fedc32107654, 0xab89efcd23016745, 0x98badcfe10325476,
  0x89abcdef01234567, 0x67325410fedcba98, 0x76234501efcdab89, 0x32671054dcfe98ba,
  0x23760145cdef89ab, 0x54106732ba98fedc, 0x45017623ab89efcd, 0x1054326798badcfe,
  0x0145237689abcdef]
/-- Packed hexadecimal rows encoding the left division table of `MiddleBolLoop16`. -/
def ldivRows : Array Nat := #[0xfedcba9876543210, 0xefcdab8967452301, 0xdcfe98ba54761032,
  0xcdef89ab45670123, 0xba98fedc32107654, 0xab89efcd23016745, 0x98badcfe10325476,
  0x89abcdef01234567, 0x76543210efbadc98, 0x67452301feabcd89, 0x54761032cd98feba,
  0x45670123dc89efab, 0x32107654abfe98dc, 0x23016745baef89cd, 0x1032547689dcbafe,
  0x0123456798cdabef]
/-- Multiplication table of `MiddleBolLoop16` (`Table 2`). -/
def mulVal (x y : Fin 16) : Fin 16 :=
  ⟨(mulRows[x.val]! >>> (4 * y.val)) &&& 15, Nat.and_lt_two_pow _ (by decide : 15 < 2 ^ 4)⟩
/-- Left division table of `MiddleBolLoop16`. -/
def ldivVal (x y : Fin 16) : Fin 16 :=
  ⟨(ldivRows[x.val]! >>> (4 * y.val)) &&& 15, Nat.and_lt_two_pow _ (by decide : 15 < 2 ^ 4)⟩
/-- Right division table of `MiddleBolLoop16` (symmetric to `ldivVal` by commutativity). -/
def rdivVal (x y : Fin 16) : Fin 16 := ldivVal y x
private theorem mulVal_zero_left : ∀ x : Fin 16, mulVal 0 x = x := by decide
private theorem mulVal_zero_right : ∀ x : Fin 16, mulVal x 0 = x := by decide
private theorem mulVal_ldivVal : ∀ x y : Fin 16, mulVal x (ldivVal x y) = y := by
  intro x; fin_cases x <;> decide
private theorem ldivVal_mulVal : ∀ x y : Fin 16, ldivVal x (mulVal x y) = y := by
  intro x; fin_cases x <;> decide
private theorem rdivVal_mulVal : ∀ x y : Fin 16, mulVal (rdivVal x y) y = x := by
  intro x; fin_cases x <;> decide
private theorem mulVal_rdivVal : ∀ x y : Fin 16, rdivVal (mulVal x y) y = x := by
  intro x; fin_cases x <;> decide
/-- Loop structure on `MiddleBolLoop16`. -/
instance instLoop : Loop MiddleBolLoop16 where
  one := ⟨0⟩
  mul x y := ⟨mulVal x.val y.val⟩
  ldiv x y := ⟨ldivVal x.val y.val⟩
  rdiv x y := ⟨rdivVal x.val y.val⟩
  one_mul x := by exact MiddleBolLoop16.ext (mulVal_zero_left x.val)
  mul_one x := by exact MiddleBolLoop16.ext (mulVal_zero_right x.val)
  mul_ldiv_cancel x y := by exact MiddleBolLoop16.ext (mulVal_ldivVal x.val y.val)
  ldiv_mul_cancel x y := by exact MiddleBolLoop16.ext (ldivVal_mulVal x.val y.val)
  rdiv_mul_cancel x y := by exact MiddleBolLoop16.ext (rdivVal_mulVal x.val y.val)
  mul_rdiv_cancel x y := by exact MiddleBolLoop16.ext (mulVal_rdivVal x.val y.val)
/-- `MiddleBolLoop16` is nontrivial. -/
@[expose] instance instNontrivial : Nontrivial MiddleBolLoop16 := ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩
private theorem mulVal_flex : ∀ x y : Fin 16, mulVal (mulVal x y) x = mulVal x (mulVal y x) := by
  intro x; fin_cases x <;> decide
/-- `MiddleBolLoop16` is flexible. -/
theorem isFlexible : IsFlexible MiddleBolLoop16 :=
  fun x y ↦ MiddleBolLoop16.ext (mulVal_flex x.val y.val)
private def checkMiddleBolRow (x y : Fin 16) : Bool :=
  (List.finRange 16).all fun z ↦
    mulVal x (ldivVal (mulVal y z) x) == mulVal (rdivVal x z) (ldivVal y x)
private theorem checkMiddleBolRow_true : ∀ x y : Fin 16, checkMiddleBolRow x y = true := by
  intro x; fin_cases x <;> decide
/-- `MiddleBolLoop16` is a middle Bol loop. -/
theorem isMiddleBol : IsMiddleBol MiddleBolLoop16 := fun x y z ↦ MiddleBolLoop16.ext <|
  beq_iff_eq.mp (List.all_eq_true.mp (checkMiddleBolRow_true x.val y.val) z.val
    (List.mem_finRange z.val))
/-- The right isotope `PrincipalIsotope (1 : MiddleBolLoop16) ⟨8⟩` is a middle Bol loop. -/
theorem rightIsotope8_isMiddleBol : IsMiddleBol (PrincipalIsotope (1 : MiddleBolLoop16) ⟨8⟩) :=
  isMiddleBol.isUniversal 1 ⟨8⟩
/-- In `PrincipalIsotope (1 : MiddleBolLoop16) ⟨8⟩`, `(2 * 0) * 2 ≠ 2 * (0 * 2)`, so it is not
flexible. -/
theorem rightIsotope8_not_isFlexible :
    ¬ IsFlexible (PrincipalIsotope (1 : MiddleBolLoop16) ⟨8⟩) := by
  intro h
  have hv := congrArg (fun w : PrincipalIsotope (1 : MiddleBolLoop16) ⟨8⟩ ↦ w.val.val)
    (h ⟨⟨2⟩⟩ ⟨⟨0⟩⟩)
  revert hv; decide
/-- `MiddleBolLoop16` is not right semi-universally flexible. -/
theorem not_isRightSUF : ¬ IsRightSUF MiddleBolLoop16 :=
  fun h ↦ rightIsotope8_not_isFlexible (h ⟨8⟩)
/-- `MiddleBolLoop16` is not semi-universally flexible. -/
theorem not_isSUF : ¬ IsSUF MiddleBolLoop16 := fun h ↦ not_isRightSUF h.isRightSUF
/-- `MiddleBolLoop16` is not universally flexible. -/
theorem not_isUniversallyFlexible : ¬ IsUniversallyFlexible MiddleBolLoop16 :=
  fun h ↦ not_isSUF h.isSUF
end MiddleBolLoop16
/-! ### Section 5, Example 5.2 (Exterior-Power Loop Construction) -/
/-- The wedge product `x ∧ y` of two vectors `x, y : V` in the second exterior power `⋀[K]^2 V`. -/
@[expose] def wedge (K : Type*) {V : Type*} [CommRing K] [AddCommGroup V] [Module K V] (x y : V) :
    ExteriorAlgebra.exteriorPower K 2 V :=
  ⟨ExteriorAlgebra.ι K x * ExteriorAlgebra.ι K y, by
    rw [ExteriorAlgebra.exteriorPower, sq]
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ y)⟩
section WedgeLemmas
variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
@[simp] theorem wedge_val (x y : V) :
    (wedge K x y : ExteriorAlgebra K V) = ExteriorAlgebra.ι K x * ExteriorAlgebra.ι K y := rfl
@[simp] theorem wedge_zero_left (y : V) : wedge K (0 : V) y = 0 := by ext; simp
@[simp] theorem wedge_zero_right (x : V) : wedge K x (0 : V) = 0 := by ext; simp
@[simp] theorem wedge_self (x : V) : wedge K x x = 0 := by ext; exact ExteriorAlgebra.ι_sq_zero x
private theorem wedge_swap (x y : V) : wedge K y x = -wedge K x y := by
  ext; exact eq_neg_of_add_eq_zero_right (ExteriorAlgebra.ι_add_mul_swap x y)
private theorem wedge_add_left (x₁ x₂ y : V) :
    wedge K (x₁ + x₂) y = wedge K x₁ y + wedge K x₂ y := by ext; simp [add_mul]
private theorem wedge_add_right (x y₁ y₂ : V) :
    wedge K x (y₁ + y₂) = wedge K x y₁ + wedge K x y₂ := by ext; simp [mul_add]
private theorem wedge_neg_left (x y : V) : wedge K (-x) y = -wedge K x y := by ext; simp
private theorem wedge_neg_right (x y : V) : wedge K x (-y) = -wedge K x y := by ext; simp
private theorem wedge_sub_sub_sub (x a b y : V) :
    wedge K (x - a - b) (y - b - a) - wedge K b a =
      wedge K (x - a) (y - b) - wedge K (x - a) a - wedge K b (y - b) := by
  rw [sub_eq_add_neg (x - a) b, sub_eq_add_neg (y - b) a, wedge_add_left, wedge_add_right,
    wedge_add_right, wedge_neg_right, wedge_neg_left, wedge_neg_left, wedge_neg_right, neg_neg]
  abel
end WedgeLemmas
/-- Group homomorphism from `(V, +)` to `K`-linear automorphisms of `⋀[K]^2 V`. -/
abbrev ExtActHom (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V] :=
  Multiplicative V →*
    (ExteriorAlgebra.exteriorPower K 2 V ≃ₗ[K] ExteriorAlgebra.exteriorPower K 2 V)
section ExtAct
variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
/-- Action `φ_x(ω)` of `x : V` on `ω : ⋀[K]^2 V` induced by `φ : ExtActHom K V`. -/
def extAct (φ : ExtActHom K V) (x : V) (ω : ExteriorAlgebra.exteriorPower K 2 V) :
    ExteriorAlgebra.exteriorPower K 2 V := φ (Multiplicative.ofAdd x) ω
theorem extAct_zero (φ : ExtActHom K V) (ω : ExteriorAlgebra.exteriorPower K 2 V) :
    extAct φ 0 ω = ω := by simp [extAct]
theorem extAct_add (φ : ExtActHom K V) (x y : V) (ω : ExteriorAlgebra.exteriorPower K 2 V) :
    extAct φ (x + y) ω = extAct φ x (extAct φ y ω) := by simp [extAct, ofAdd_add, map_mul]
private theorem extAct_map_zero (φ : ExtActHom K V) (x : V) : extAct φ x 0 = 0 := map_zero _
private theorem extAct_sub (φ : ExtActHom K V) (x : V) (a b : ExteriorAlgebra.exteriorPower K 2 V) :
    extAct φ x (a - b) = extAct φ x a - extAct φ x b := map_sub _ a b
private theorem extAct_add_arg (φ : ExtActHom K V) (x : V)
    (a b : ExteriorAlgebra.exteriorPower K 2 V) :
    extAct φ x (a + b) = extAct φ x a + extAct φ x b := map_add _ a b
private theorem extAct_neg (φ : ExtActHom K V) (x : V)
    (a : ExteriorAlgebra.exteriorPower K 2 V) :
    extAct φ x (-a) = -extAct φ x a := map_neg _ a
end ExtAct
/-- Exponent-adjusted exterior-power loop `V × ⋀[K]^2 V` from Example 5.2 with multiplication
`(x, ω) * (y, η) = (x + y, ω + φ (-x) η + φ (-x) (wedge K x y))` (replacing `-2 • x` by `-x`).
This loop is universally flexible, and always satisfies AAIP and the middle Bol identity. -/
@[ext] structure WedgeExtLoop (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V]
    (φ : ExtActHom K V) where
  /-- First coordinate in the `K`-module `V`. -/
  fst : V
  /-- Second coordinate in the second exterior power `⋀[K]^2 V`. -/
  snd : ExteriorAlgebra.exteriorPower K 2 V
namespace WedgeExtLoop
section Operations
variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] {φ : ExtActHom K V}
/-- Loop structure on `WedgeExtLoop K V φ`. -/
instance instLoop : Loop (WedgeExtLoop K V φ) where
  one := ⟨0, 0⟩
  mul p q :=
    ⟨p.fst + q.fst, p.snd + extAct φ (-p.fst) q.snd + extAct φ (-p.fst) (wedge K p.fst q.fst)⟩
  ldiv p q := ⟨q.fst - p.fst, extAct φ p.fst (q.snd - p.snd) - wedge K p.fst (q.fst - p.fst)⟩
  rdiv p q := ⟨p.fst - q.fst, p.snd - extAct φ (-(p.fst - q.fst)) q.snd -
    extAct φ (-(p.fst - q.fst)) (wedge K (p.fst - q.fst) q.fst)⟩
  one_mul p := WedgeExtLoop.ext (zero_add p.fst) (by
    change (0 : ExteriorAlgebra.exteriorPower K 2 V) + extAct φ (-(0 : V)) p.snd +
      extAct φ (-(0 : V)) (wedge K 0 p.fst) = p.snd; simp [extAct_zero])
  mul_one p := WedgeExtLoop.ext (add_zero p.fst) (by
    change p.snd + extAct φ (-p.fst) 0 + extAct φ (-p.fst) (wedge K p.fst 0) = p.snd
    simp [extAct_map_zero])
  mul_ldiv_cancel p q := WedgeExtLoop.ext (add_sub_cancel p.fst q.fst) (by
    dsimp only [HMul.hMul, Mul.mul, Quasigroup.ldiv]
    rw [extAct_sub, ← extAct_add, neg_add_cancel, extAct_zero]; abel)
  ldiv_mul_cancel p q := WedgeExtLoop.ext (add_sub_cancel_left p.fst q.fst) (by
    dsimp only [HMul.hMul, Mul.mul, Quasigroup.ldiv]
    rw [add_assoc p.snd, add_sub_cancel_left, extAct_add_arg, ← extAct_add, add_neg_cancel,
      extAct_zero, ← extAct_add, add_neg_cancel, extAct_zero, add_sub_cancel_left p.fst,
      add_sub_cancel_right])
  rdiv_mul_cancel p q := WedgeExtLoop.ext (sub_add_cancel p.fst q.fst)
    (by dsimp only [HMul.hMul, Mul.mul, Quasigroup.rdiv]; abel)
  mul_rdiv_cancel p q := WedgeExtLoop.ext (add_sub_cancel_right p.fst q.fst) (by
    dsimp only [HMul.hMul, Mul.mul, Quasigroup.rdiv]; rw [add_sub_cancel_right]; abel)
@[simp] theorem mul_fst (p q : WedgeExtLoop K V φ) : (p * q).fst = p.fst + q.fst := rfl
@[simp] theorem mul_snd (p q : WedgeExtLoop K V φ) :
    (p * q).snd = p.snd + extAct φ (-p.fst) q.snd + extAct φ (-p.fst) (wedge K p.fst q.fst) := rfl
@[simp] theorem ldiv_snd (p q : WedgeExtLoop K V φ) :
    (Quasigroup.ldiv p q).snd =
      extAct φ p.fst (q.snd - p.snd) - wedge K p.fst (q.fst - p.fst) := rfl
@[simp] theorem rdiv_snd (p q : WedgeExtLoop K V φ) :
    (Quasigroup.rdiv p q).snd = p.snd - extAct φ (-(p.fst - q.fst)) q.snd -
      extAct φ (-(p.fst - q.fst)) (wedge K (p.fst - q.fst) q.fst) := rfl
private theorem isotope_mul_snd (u v : WedgeExtLoop K V φ) (p q : PrincipalIsotope u v) :
    let c := u.fst + v.fst
    let γ := -u.snd - extAct φ v.fst v.snd - wedge K v.fst u.fst
    let tx := p.val.fst - c; let ty := q.val.fst - c
    (p * q).val.snd = p.val.snd + extAct φ (-tx) q.val.snd +
      extAct φ (-v.fst + -tx) (γ + wedge K tx ty) := by
  rw [PrincipalIsotope.mul_val, mul_snd, rdiv_snd, ldiv_snd]
  dsimp only [HMul.hMul, Mul.mul, Quasigroup.ldiv, Quasigroup.rdiv]
  have h1 : -(p.val.fst - u.fst) = -v.fst + -(p.val.fst - (u.fst + v.fst)) := by abel
  have h2 : -(p.val.fst - u.fst) + v.fst = -(p.val.fst - (u.fst + v.fst)) := by abel
  have hsub :
      wedge K (p.val.fst - (u.fst + v.fst)) (q.val.fst - (u.fst + v.fst)) - wedge K v.fst u.fst =
      wedge K (p.val.fst - u.fst) (q.val.fst - v.fst) -
        wedge K (p.val.fst - u.fst) u.fst - wedge K v.fst (q.val.fst - v.fst) := by
    have ha : p.val.fst - (u.fst + v.fst) = p.val.fst - u.fst - v.fst := sub_add_eq_sub_sub _ _ _
    have hb : q.val.fst - (u.fst + v.fst) = q.val.fst - v.fst - u.fst := by abel
    rw [ha, hb]; exact wedge_sub_sub_sub p.val.fst u.fst v.fst q.val.fst
  rw [extAct_sub, extAct_sub, extAct_sub, extAct_add_arg, extAct_sub, extAct_sub, ← extAct_add,
    h2, h1, extAct_add φ (-v.fst)]
  have h0 := congrArg (extAct φ (-v.fst + -(p.val.fst - (u.fst + v.fst))))
    (sub_eq_zero.mpr hsub.symm)
  rw [extAct_map_zero, extAct_sub, extAct_sub, extAct_sub, extAct_sub] at h0
  rw [← extAct_add, show extAct φ (-v.fst + -(p.val.fst - (u.fst + v.fst))) (-u.snd) =
    -extAct φ (-v.fst + -(p.val.fst - (u.fst + v.fst))) u.snd from LinearMap.map_neg _ u.snd]
  apply eq_of_sub_eq_zero; rw [← h0]; abel
/-- Every `WedgeExtLoop K V φ` is universally flexible. -/
theorem isUniversallyFlexible : IsUniversallyFlexible (WedgeExtLoop K V φ) := by
  intro u v p q; apply PrincipalIsotope.ext; apply WedgeExtLoop.ext
  · dsimp only [PrincipalIsotope.mul_val, HMul.hMul, Mul.mul, Quasigroup.ldiv, Quasigroup.rdiv]
    abel
  · set c := u.fst + v.fst; set γ := -u.snd - extAct φ v.fst v.snd - wedge K v.fst u.fst
    set tx := p.val.fst - c; set ty := q.val.fst - c
    have htr : (p * q).val.fst - c = tx + ty := by
      dsimp only [PrincipalIsotope.mul_val, HMul.hMul, Mul.mul, Quasigroup.ldiv, Quasigroup.rdiv,
        c, tx, ty]
      abel
    have hts : (q * p).val.fst - c = tx + ty := by
      dsimp only [PrincipalIsotope.mul_val, HMul.hMul, Mul.mul, Quasigroup.ldiv, Quasigroup.rdiv,
        c, tx, ty]
      abel
    rw [isotope_mul_snd u v (p * q) p, isotope_mul_snd u v p (q * p),
      isotope_mul_snd u v p q, isotope_mul_snd u v q p, htr, hts]
    change p.val.snd + extAct φ (-tx) q.val.snd + extAct φ (-v.fst + -tx) (γ + wedge K tx ty) +
        extAct φ (-(tx + ty)) p.val.snd +
        extAct φ (-v.fst + -(tx + ty)) (γ + wedge K (tx + ty) tx) =
      p.val.snd + extAct φ (-tx) (q.val.snd + extAct φ (-ty) p.val.snd +
        extAct φ (-v.fst + -ty) (γ + wedge K ty tx)) +
        extAct φ (-v.fst + -tx) (γ + wedge K tx (tx + ty))
    rw [wedge_add_left, wedge_add_right, wedge_self, zero_add, wedge_swap ty tx, neg_add tx ty]
    simp only [extAct_add_arg, extAct_map_zero, ← extAct_add]
    rw [show -tx + (-v.fst + -ty) = -v.fst + (-tx + -ty) by abel]; abel_nf
private theorem leftInv_eq (p : WedgeExtLoop K V φ) :
    leftInv p = ⟨-p.fst, -extAct φ p.fst p.snd⟩ := by
  apply WedgeExtLoop.ext
  · change (0 : V) - p.fst = -p.fst; abel
  · change (0 : ExteriorAlgebra.exteriorPower K 2 V) - extAct φ (-((0 : V) - p.fst)) p.snd -
      extAct φ (-((0 : V) - p.fst)) (wedge K ((0 : V) - p.fst) p.fst) = -extAct φ p.fst p.snd
    simp only [show (0 : V) - p.fst = -p.fst by abel, neg_neg, wedge_neg_left, wedge_self,
      neg_zero, extAct_map_zero, sub_zero, zero_sub]
/-- Every `WedgeExtLoop K V φ` satisfies the antiautomorphic inverse property (AAIP), so replacing
`-2 • x` by `-x` does not realize Example 5.2's non-AAIP claim. -/
theorem hasAAIP : HasAAIP (WedgeExtLoop K V φ) := by
  intro p q; rw [leftInv_eq, leftInv_eq, leftInv_eq]; apply WedgeExtLoop.ext
  · simp only [mul_fst]; abel
  · simp only [mul_snd, mul_fst, extAct_add_arg, extAct_neg, ← extAct_add]
    rw [wedge_neg_left, wedge_neg_right, neg_neg, neg_neg, wedge_swap q.fst p.fst, extAct_neg]
    rw [show p.fst + q.fst + -p.fst = q.fst by abel, add_comm p.fst q.fst]
    abel
/-- Every `WedgeExtLoop K V φ` is a middle Bol loop. -/
theorem isMiddleBol : IsMiddleBol (WedgeExtLoop K V φ) := by
  intro x y z; apply WedgeExtLoop.ext
  · dsimp only [HMul.hMul, Mul.mul, Quasigroup.ldiv, Quasigroup.rdiv]; abel
  · dsimp only [HMul.hMul, Mul.mul, Quasigroup.ldiv, Quasigroup.rdiv]
    simp only [extAct_sub, extAct_add_arg, ← extAct_add]
    have h1 : -x.fst + (y.fst + z.fst) = -(x.fst - z.fst) + y.fst := by abel
    have h2 : -x.fst + (y.fst + z.fst + -y.fst) = -(x.fst - z.fst) := by abel
    have hwL : wedge K x.fst (x.fst - (y.fst + z.fst)) -
        wedge K (y.fst + z.fst) (x.fst - (y.fst + z.fst)) = 0 := by
      simp only [sub_eq_add_neg, wedge_add_left, wedge_add_right, wedge_neg_right,
        wedge_self, wedge_swap y.fst x.fst, wedge_swap z.fst x.fst]
      abel
    have hwR : -(wedge K (x.fst - z.fst) z.fst) - wedge K y.fst (x.fst - y.fst) +
        wedge K (x.fst - z.fst) (x.fst - y.fst) = -wedge K y.fst z.fst := by
      simp only [sub_eq_add_neg, wedge_add_left, wedge_add_right, wedge_neg_left, wedge_neg_right,
        wedge_self, wedge_swap z.fst x.fst, wedge_swap y.fst x.fst, wedge_swap y.fst z.fst]
      abel
    have hL0 := congrArg (extAct φ (-x.fst)) hwL
    rw [extAct_sub, extAct_map_zero] at hL0
    have hR0 := congrArg (extAct φ (-(x.fst - z.fst))) hwR
    rw [extAct_add_arg, extAct_sub, extAct_neg, extAct_neg] at hR0
    rw [h1, h2]; apply eq_of_sub_eq_zero
    have hcomb :
        (x.snd +
          (extAct φ (-(x.fst - z.fst) + y.fst) x.snd -
            (extAct φ (-(x.fst - z.fst) + y.fst) y.snd +
              extAct φ (-(x.fst - z.fst)) z.snd +
              extAct φ (-(x.fst - z.fst)) (wedge K y.fst z.fst)) -
            extAct φ (-x.fst) (wedge K (y.fst + z.fst) (x.fst - (y.fst + z.fst)))) +
          extAct φ (-x.fst) (wedge K x.fst (x.fst - (y.fst + z.fst)))) -
        (x.snd - extAct φ (-(x.fst - z.fst)) z.snd -
          extAct φ (-(x.fst - z.fst)) (wedge K (x.fst - z.fst) z.fst) +
          (extAct φ (-(x.fst - z.fst) + y.fst) x.snd -
            extAct φ (-(x.fst - z.fst) + y.fst) y.snd -
            extAct φ (-(x.fst - z.fst)) (wedge K y.fst (x.fst - y.fst))) +
          extAct φ (-(x.fst - z.fst)) (wedge K (x.fst - z.fst) (x.fst - y.fst))) =
        (extAct φ (-x.fst) (wedge K x.fst (x.fst - (y.fst + z.fst))) -
          extAct φ (-x.fst) (wedge K (y.fst + z.fst) (x.fst - (y.fst + z.fst)))) -
        (-extAct φ (-(x.fst - z.fst)) (wedge K (x.fst - z.fst) z.fst) -
          extAct φ (-(x.fst - z.fst)) (wedge K y.fst (x.fst - y.fst)) +
          extAct φ (-(x.fst - z.fst)) (wedge K (x.fst - z.fst) (x.fst - y.fst)) +
          extAct φ (-(x.fst - z.fst)) (wedge K y.fst z.fst)) := by
      abel
    rw [hcomb, hL0, hR0]; abel
end Operations
end WedgeExtLoop
/-- Unmodified exterior-power loop from `arXiv:2312.06061v1` line 540 using exponent `-2 • x`
instead of `-x`. -/
@[ext] structure WedgeExtLoopRaw (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V]
    (φ : ExtActHom K V) where
  /-- First coordinate in the `K`-module `V`. -/
  fst : V
  /-- Second coordinate in the second exterior power `⋀[K]^2 V`. -/
  snd : ExteriorAlgebra.exteriorPower K 2 V
namespace WedgeExtLoopRaw
section Operations
variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] {φ : ExtActHom K V}
/-- Loop structure on `WedgeExtLoopRaw K V φ`. -/
instance instLoop : Loop (WedgeExtLoopRaw K V φ) where
  one := ⟨0, 0⟩
  mul p q := ⟨p.fst + q.fst,
    p.snd + extAct φ (-p.fst) q.snd + extAct φ (-(2 : ℤ) • p.fst) (wedge K p.fst q.fst)⟩
  ldiv p q := ⟨q.fst - p.fst,
    extAct φ p.fst (q.snd - p.snd) - extAct φ (-p.fst) (wedge K p.fst (q.fst - p.fst))⟩
  rdiv p q := ⟨p.fst - q.fst, p.snd - extAct φ (-(p.fst - q.fst)) q.snd -
    extAct φ (-(2 : ℤ) • (p.fst - q.fst)) (wedge K (p.fst - q.fst) q.fst)⟩
  one_mul p := WedgeExtLoopRaw.ext (zero_add p.fst) (by
    change (0 : ExteriorAlgebra.exteriorPower K 2 V) + extAct φ (-(0 : V)) p.snd +
      extAct φ (-(2 : ℤ) • (0 : V)) (wedge K 0 p.fst) = p.snd; simp [extAct_zero])
  mul_one p := WedgeExtLoopRaw.ext (add_zero p.fst) (by
    change p.snd + extAct φ (-p.fst) 0 + extAct φ (-(2 : ℤ) • p.fst) (wedge K p.fst 0) = p.snd
    simp [extAct_map_zero])
  mul_ldiv_cancel p q := WedgeExtLoopRaw.ext (add_sub_cancel p.fst q.fst) (by
    dsimp only [HMul.hMul, Mul.mul, Quasigroup.ldiv]
    rw [extAct_sub, ← extAct_add, neg_add_cancel, extAct_zero, ← extAct_add,
      show -p.fst + -p.fst = -(2 : ℤ) • p.fst by module]; abel)
  ldiv_mul_cancel p q := WedgeExtLoopRaw.ext (add_sub_cancel_left p.fst q.fst) (by
    dsimp only [HMul.hMul, Mul.mul, Quasigroup.ldiv]
    rw [add_assoc p.snd, add_sub_cancel_left, extAct_add_arg, ← extAct_add, add_neg_cancel,
      extAct_zero, ← extAct_add, show p.fst + -(2 : ℤ) • p.fst = -p.fst by module,
      add_sub_cancel_left p.fst, add_sub_cancel_right])
  rdiv_mul_cancel p q := WedgeExtLoopRaw.ext (sub_add_cancel p.fst q.fst)
    (by dsimp only [HMul.hMul, Mul.mul, Quasigroup.rdiv]; abel)
  mul_rdiv_cancel p q := WedgeExtLoopRaw.ext (add_sub_cancel_right p.fst q.fst) (by
    dsimp only [HMul.hMul, Mul.mul, Quasigroup.rdiv]; rw [add_sub_cancel_right]; abel)
@[simp] theorem mul_snd (p q : WedgeExtLoopRaw K V φ) :
    (p * q).snd = p.snd + extAct φ (-p.fst) q.snd +
      extAct φ (-(2 : ℤ) • p.fst) (wedge K p.fst q.fst) := rfl
end Operations
/-- Shelekhov's homomorphism `φ : Multiplicative (ℝ × ℝ) →* Aut_ℝ(⋀[ℝ]^2 (ℝ × ℝ))` sending `x` to
scalar multiplication by `Real.exp x.1`. -/
noncomputable def shelekhovHomReal : ExtActHom ℝ (ℝ × ℝ) where
  toFun x := LinearEquiv.smulOfNeZero ℝ (ExteriorAlgebra.exteriorPower ℝ 2 (ℝ × ℝ))
    (Real.exp x.toAdd.1) (Real.exp_ne_zero _)
  map_one' := by ext ω; simp [toAdd_one]
  map_mul' x y := by
    apply LinearEquiv.ext; intro ω; apply Subtype.ext
    simp only [toAdd_mul, Prod.fst_add, LinearEquiv.smulOfNeZero_apply, SetLike.val_smul,
      mul_apply_eq_comp, map_smul, Real.exp_add, mul_smul]
    exact smul_comm _ _ _
private noncomputable def upperTriLift : ExteriorAlgebra ℝ (ℝ × ℝ) →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
  ExteriorAlgebra.lift ℝ
    ⟨{ toFun := fun v ↦ !![0, v.1, v.2, 0; 0, 0, 0, -v.2; 0, 0, 0, v.1; 0, 0, 0, 0]
       map_add' := fun u v ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
       map_smul' := fun r v ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp },
     fun v ↦ by
       ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]; ring⟩
private theorem wedge_e1_e2_ne_zero : wedge ℝ ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) ≠ 0 := by
  intro h0; have hmap := congrArg (fun z ↦ upperTriLift z 0 3) (congrArg Subtype.val h0)
  simp only [upperTriLift] at hmap; norm_num [Matrix.mul_apply, Fin.sum_univ_succ] at hmap
/-- Counterexample to Example 5.2 in `arXiv:2312.06061v1` (line 540): with exponent `-2 • x`,
`WedgeExtLoopRaw ℝ (ℝ × ℝ) shelekhovHomReal` is not flexible. -/
theorem not_isFlexible_real : ¬ IsFlexible (WedgeExtLoopRaw ℝ (ℝ × ℝ) shelekhovHomReal) := by
  intro hflex
  let p : WedgeExtLoopRaw ℝ (ℝ × ℝ) shelekhovHomReal := ⟨(1, 0), 0⟩
  let q : WedgeExtLoopRaw ℝ (ℝ × ℝ) shelekhovHomReal := ⟨(0, 1), 0⟩
  have h2 := congrArg WedgeExtLoopRaw.snd (hflex p q)
  have h11 : ((1 : ℝ), (1 : ℝ)) = ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hw1 : wedge ℝ ((1 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)) = -wedge ℝ (1, 0) (0, 1) := by
    rw [h11, wedge_add_left, wedge_self, zero_add, wedge_swap]
  have hw2 : wedge ℝ ((1 : ℝ), (0 : ℝ)) ((1 : ℝ), (1 : ℝ)) = wedge ℝ (1, 0) (0, 1) := by
    rw [h11, wedge_add_right, wedge_self, zero_add]
  have hpq1 : (p * q).fst = ((1 : ℝ), (1 : ℝ)) := by ext <;> norm_num [p, q, HMul.hMul, Mul.mul]
  have hqp1 : (q * p).fst = ((1 : ℝ), (1 : ℝ)) := by ext <;> norm_num [p, q, HMul.hMul, Mul.mul]
  rw [mul_snd, mul_snd, mul_snd, mul_snd, hpq1, hqp1, hw1, hw2] at h2
  simp only [p, q, extAct, shelekhovHomReal, zsmul_eq_mul] at h2
  norm_num at h2; rw [wedge_swap ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)), smul_neg] at h2
  have hdiff :
      (Real.exp (-2) - Real.exp (-1)) • wedge ℝ ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) = 0 := by
    have hmod :
        (Real.exp (-2) - Real.exp (-1)) • wedge ℝ ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) =
          -(Real.exp (-1) • wedge ℝ ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))) +
            Real.exp (-2) • wedge ℝ ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) := by module
    exact hmod.trans h2.symm
  rcases smul_eq_zero.mp hdiff with hexp | hw0
  · exact absurd (Real.exp_injective (sub_eq_zero.mp hexp)) (by norm_num)
  · exact wedge_e1_e2_ne_zero hw0
/-- `WedgeExtLoopRaw ℝ (ℝ × ℝ) shelekhovHomReal` is not universally flexible. -/
theorem not_isUniversallyFlexible_real :
    ¬ IsUniversallyFlexible (WedgeExtLoopRaw ℝ (ℝ × ℝ) shelekhovHomReal) :=
  fun h ↦ not_isFlexible_real h.isFlexible
end WedgeExtLoopRaw
/-! ### Section 5, Example 5.3 (`Table 3`) -/
/-- A loop `L` has the semi-automorphic inverse property (SAIP) if
`leftInv (x * (y * x)) = leftInv x * (leftInv y * leftInv x)` for all `x, y : L`. -/
@[expose] def HasSAIP (L : Type*) [Loop L] : Prop :=
  ∀ x y : L, leftInv (x * (y * x)) = leftInv x * (leftInv y * leftInv x)
section SAIPProps
variable {L L₁ L₂ : Type*} [Loop L] [Loop L₁] [Loop L₂]
@[simp, grind =] theorem hasSAIP_iff :
    HasSAIP L ↔ ∀ x y : L, leftInv (x * (y * x)) = leftInv x * (leftInv y * leftInv x) := Iff.rfl
/-- SAIP is invariant under loop isomorphism. -/
theorem HasSAIP.of_equiv (h : HasSAIP L₁) (e : L₁ ≃* L₂) : HasSAIP L₂ := by
  intro x y; obtain ⟨a, rfl⟩ := e.surjective x; obtain ⟨b, rfl⟩ := e.surjective y
  have hinv (t : L₁) : leftInv (e t) = e (leftInv t) := (map_leftInv e.toMonoidHom t).symm
  rw [← map_mul, ← map_mul, hinv, hinv a, hinv b, h a b, map_mul, map_mul]
end SAIPProps
/-- The 32-element commutative universally flexible loop of `Table 3` on `Fin 32`
(0-indexed; identity `⟨0⟩` and 1-indexed element `3` is `⟨2⟩`). -/
@[ext] structure UFLoop32 where
  /-- Underlying element index in `Fin 32`. -/
  val : Fin 32
  deriving DecidableEq
namespace UFLoop32
/-- Packed hexadecimal rows for the 16-element quotient quasigroup of `UFLoop32`. -/
@[expose] def q16Row : Nat → Nat
  | 0 => 0xfedcba9876543210 | 1 => 0xac8e9fbd27065431 | 2 => 0xdbf9e8ca53716042
  | 3 => 0xca9f8edb42170653 | 4 => 0x89abcdef05237164 | 5 => 0xefbadc8964321705
  | 6 => 0x98cdabfe10452376 | 7 => 0xbde8f9ac31604527 | 8 => 0x40172356ce9fbad8
  | 9 => 0x34601725af8edcb9 | 10 => 0x124506739bcde8fa | 11 => 0x73546012fadc8e9b
  | 12 => 0x613245078dabf9ec | 13 => 0x07235461ecba9f8d | 14 => 0x56713240d8f9abce
  | _ => 0x25067134b9e8cdaf
/-- Packed hexadecimal rows for left division in the 16-element quotient of `UFLoop32`. -/
@[expose] def q16LdivRow : Nat → Nat
  | 0 => 0xfedcba9876543210 | 1 => 0xac8e9fbd64321705 | 2 => 0xdbf9e8ca53716042
  | 3 => 0xca9f8edb42170653 | 4 => 0x89abcdef31604527 | 5 => 0xefbadc8927065431
  | 6 => 0x98cdabfe10452376 | 7 => 0xbde8f9ac05237164 | 8 => 0x46173250c89fabde
  | 9 => 0x64321705ad8ef9bc | 10 => 0x134560729acd8efb | 11 => 0x72540613fbdce89a
  | 12 => 0x316045278fabdce9 | 13 => 0x27065431e9bacd8f | 14 => 0x50712346def9bac8
  | _ => 0x05237164bce89fad
/-- Bitmask rows encoding the central `ℤ/2ℤ` cocycle of `UFLoop32`. -/
@[expose] def cocycMaskRow : Nat → Nat
  | 0 | 1 => 0x0000 | 2 | 4 => 0x00e8 | 3 | 5 => 0x00d4 | 6 | 7 => 0xff3c
  | 8 | 13 => 0x50c0 | 9 | 11 => 0x84c0 | 10 | 15 => 0x0ac0 | _ => 0x21c0
/-- Multiplication operation on the 16-element quotient of `UFLoop32`. -/
@[expose] def q16 (i j : Fin 16) : Fin 16 :=
  ⟨(q16Row i.val >>> (4 * j.val)) &&& 15, Nat.and_lt_two_pow _ (by decide : 15 < 2 ^ 4)⟩
/-- Left division operation on the 16-element quotient of `UFLoop32`. -/
@[expose] def q16Ldiv (i j : Fin 16) : Fin 16 :=
  ⟨(q16LdivRow i.val >>> (4 * j.val)) &&& 15, Nat.and_lt_two_pow _ (by decide : 15 < 2 ^ 4)⟩
/-- Central `ℤ/2ℤ` cocycle bit of `UFLoop32` at quotient indices `(i, j)`. -/
@[expose] def cocyc (i j : Fin 16) : Bool := ((cocycMaskRow i.val >>> j.val) &&& 1) == 1
/-- Lift a quotient index `q` and cocycle bit `c` to an element of `Fin 32`. -/
@[expose] def blockEntry (q : Fin 16) (c : Bool) (x y : Fin 32) : Fin 32 :=
  let p := xor (decide (x.val % 2 = 1)) (xor (decide (y.val % 2 = 1)) c)
  ⟨2 * q.val + if p then 1 else 0, by cases p <;> simp <;> omega⟩
/-- Multiplication table of `UFLoop32` (`Table 3`). -/
@[expose] def mulVal (x y : Fin 32) : Fin 32 :=
  let i : Fin 16 := ⟨x.val / 2, by omega⟩; let j : Fin 16 := ⟨y.val / 2, by omega⟩
  blockEntry (q16 i j) (cocyc i j) x y
/-- Left division table of `UFLoop32`. -/
@[expose] def ldivVal (x y : Fin 32) : Fin 32 :=
  let i : Fin 16 := ⟨x.val / 2, by omega⟩; let j : Fin 16 := ⟨y.val / 2, by omega⟩
  let k := q16Ldiv i j; blockEntry k (cocyc i k) x y
/-- Right division table of `UFLoop32` (symmetric to `ldivVal` by commutativity). -/
@[expose] def rdivVal (x y : Fin 32) : Fin 32 := ldivVal y x
private theorem mulVal_zero_left : ∀ x : Fin 32, mulVal 0 x = x := by decide +kernel
private theorem mulVal_zero_right : ∀ x : Fin 32, mulVal x 0 = x := by decide +kernel
private theorem mulVal_comm : ∀ x y : Fin 32, mulVal x y = mulVal y x := by
  intro x; fin_cases x <;> dsimp only <;> decide +kernel
private theorem mulVal_ldivVal : ∀ x y : Fin 32, mulVal x (ldivVal x y) = y := by
  intro x; fin_cases x <;> dsimp only <;> decide +kernel
private theorem ldivVal_mulVal : ∀ x y : Fin 32, ldivVal x (mulVal x y) = y := by
  intro x; fin_cases x <;> dsimp only <;> decide +kernel
private theorem rdivVal_mulVal (x y : Fin 32) : mulVal (rdivVal x y) y = x :=
  Eq.trans (mulVal_comm (ldivVal y x) y) (mulVal_ldivVal y x)
private theorem mulVal_rdivVal (x y : Fin 32) : rdivVal (mulVal x y) y = x :=
  Eq.trans (congrArg (ldivVal y) (mulVal_comm x y)) (ldivVal_mulVal y x)
/-- Loop structure on `UFLoop32`. -/
instance instLoop : Loop UFLoop32 where
  one := ⟨0⟩
  mul x y := ⟨mulVal x.val y.val⟩
  ldiv x y := ⟨ldivVal x.val y.val⟩
  rdiv x y := ⟨rdivVal x.val y.val⟩
  one_mul x := by exact UFLoop32.ext (mulVal_zero_left x.val)
  mul_one x := by exact UFLoop32.ext (mulVal_zero_right x.val)
  mul_ldiv_cancel x y := by exact UFLoop32.ext (mulVal_ldivVal x.val y.val)
  ldiv_mul_cancel x y := by exact UFLoop32.ext (ldivVal_mulVal x.val y.val)
  rdiv_mul_cancel x y := by exact UFLoop32.ext (rdivVal_mulVal x.val y.val)
  mul_rdiv_cancel x y := by exact UFLoop32.ext (mulVal_rdivVal x.val y.val)
@[simp] theorem one_val : (1 : UFLoop32).val = 0 := rfl
@[simp] theorem mul_val (x y : UFLoop32) : (x * y).val = mulVal x.val y.val := rfl
@[simp] theorem ldiv_val (x y : UFLoop32) : (Quasigroup.ldiv x y).val = ldivVal x.val y.val := rfl
@[simp] theorem rdiv_val (x y : UFLoop32) : (Quasigroup.rdiv x y).val = rdivVal x.val y.val := rfl
/-- `UFLoop32` is nontrivial. -/
@[expose] instance instNontrivial : Nontrivial UFLoop32 := ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩
/-- `UFLoop32` is commutative. -/
theorem isCommutative : IsCommutative UFLoop32 := fun x y ↦ UFLoop32.ext (mulVal_comm x.val y.val)
/-- `UFLoop32` does not have the antiautomorphic inverse property (AAIP). -/
theorem not_hasAAIP : ¬ HasAAIP UFLoop32 := by
  intro h; have hv := congrArg UFLoop32.val (h ⟨2⟩ ⟨16⟩); revert hv; decide +kernel
private theorem rightIsotope2_hasAAIP_fin32 : ∀ x y : Fin 32,
    rdivVal 2 (ldivVal 2 (mulVal x (ldivVal 2 y))) =
      mulVal (rdivVal 2 (ldivVal 2 y)) (ldivVal 2 (rdivVal 2 (ldivVal 2 x))) := by
  intro x; fin_cases x <;> dsimp only <;> decide +kernel
/-- The right isotope `PrincipalIsotope (1 : UFLoop32) ⟨2⟩` satisfies AAIP. -/
theorem rightIsotope2_hasAAIP : HasAAIP (PrincipalIsotope (1 : UFLoop32) ⟨2⟩) := by
  intro x y; apply PrincipalIsotope.ext; apply UFLoop32.ext
  simp only [PrincipalIsotope.leftInv_val, PrincipalIsotope.mul_val, mul_one, rdiv_one,
    mul_val, ldiv_val, rdiv_val]
  exact rightIsotope2_hasAAIP_fin32 x.val.val y.val.val
/-- The right isotope `PrincipalIsotope (1 : UFLoop32) ⟨2⟩` is not a middle Bol loop. -/
theorem rightIsotope2_not_isMiddleBol : ¬ IsMiddleBol (PrincipalIsotope (1 : UFLoop32) ⟨2⟩) := by
  intro h; have hv := congrArg (fun w : PrincipalIsotope (1 : UFLoop32) ⟨2⟩ ↦ w.val.val)
    (h ⟨⟨0⟩⟩ ⟨⟨2⟩⟩ ⟨⟨16⟩⟩)
  simp only [PrincipalIsotope.mul_val, PrincipalIsotope.ldiv_val, PrincipalIsotope.rdiv_val,
    rdiv_one, mul_one, mul_val, ldiv_val, rdiv_val] at hv
  revert hv; decide +kernel
/-- The right isotope `PrincipalIsotope (1 : UFLoop32) ⟨2⟩` is not commutative. -/
theorem rightIsotope2_not_isCommutative :
    ¬ IsCommutative (PrincipalIsotope (1 : UFLoop32) ⟨2⟩) := by
  intro h; have hv := congrArg (fun w : PrincipalIsotope (1 : UFLoop32) ⟨2⟩ ↦ w.val.val)
    (h ⟨⟨0⟩⟩ ⟨⟨4⟩⟩)
  simp only [PrincipalIsotope.mul_val, rdiv_one, mul_val, ldiv_val] at hv
  revert hv; decide +kernel
private theorem mulVal_saip : ∀ x y : Fin 32,
    rdivVal 0 (mulVal x (mulVal y x)) =
      mulVal (rdivVal 0 x) (mulVal (rdivVal 0 y) (rdivVal 0 x)) := by
  intro x; fin_cases x <;> dsimp only <;> decide +kernel
/-- `UFLoop32` satisfies SAIP. -/
theorem hasSAIP : HasSAIP UFLoop32 := fun x y ↦ UFLoop32.ext (mulVal_saip x.val y.val)
private theorem rightIsotope2_saip_fin32 : ∀ x y : Fin 32,
    rdivVal 2 (ldivVal 2 (mulVal x (ldivVal 2 (mulVal y (ldivVal 2 x))))) =
      mulVal (rdivVal 2 (ldivVal 2 x))
        (ldivVal 2 (mulVal (rdivVal 2 (ldivVal 2 y)) (ldivVal 2 (rdivVal 2 (ldivVal 2 x))))) := by
  intro x; fin_cases x <;> dsimp only <;> decide +kernel
/-- `PrincipalIsotope (1 : UFLoop32) ⟨2⟩` satisfies SAIP. -/
theorem rightIsotope2_hasSAIP : HasSAIP (PrincipalIsotope (1 : UFLoop32) ⟨2⟩) := by
  intro x y; apply PrincipalIsotope.ext; apply UFLoop32.ext
  simp only [PrincipalIsotope.leftInv_val, PrincipalIsotope.mul_val, mul_one, rdiv_one,
    mul_val, ldiv_val, rdiv_val]
  exact rightIsotope2_saip_fin32 x.val.val y.val.val
/-! #### Principal Isotope Classification, Universal Flexibility, and Universal SAIP -/
private theorem principalIsotope_mulEquiv_rightIsotope_of_autotopism
    {L : Type*} [Loop L] (a b : L) (α β γ : L ≃ L)
    (hauto : ∀ x y : L, γ (x * y) = α x * β y) (hβ1 : β 1 = a) :
    Nonempty (PrincipalIsotope (1 : L) (γ.symm (b * a)) ≃* PrincipalIsotope a b) := by
  have hα (x : L) : α x = Quasigroup.rdiv (γ x) a :=
    Quasigroup.eq_rdiv_iff.mpr <| by rw [← hβ1, ← hauto x 1, mul_one]
  set c := γ.symm (b * a)
  have hαc : α c = b := by rw [hα c, γ.apply_symm_apply (b * a), Quasigroup.mul_rdiv_cancel]
  have hβ (y : L) : β (Quasigroup.ldiv c (γ.symm y)) = Quasigroup.ldiv b y :=
    Quasigroup.eq_ldiv_iff.mpr <| by
      rw [← hαc, ← hauto c (Quasigroup.ldiv c (γ.symm y)), Quasigroup.mul_ldiv_cancel,
        γ.apply_symm_apply]
  refine ⟨⟨⟨fun x ↦ ⟨γ x.val⟩, fun x ↦ ⟨γ.symm x.val⟩,
    fun ⟨x⟩ ↦ PrincipalIsotope.ext (γ.symm_apply_apply x),
    fun ⟨x⟩ ↦ PrincipalIsotope.ext (γ.apply_symm_apply x)⟩,
    fun x y ↦ PrincipalIsotope.ext <| by
      change γ (Quasigroup.rdiv x.val 1 * Quasigroup.ldiv c y.val) =
        Quasigroup.rdiv (γ x.val) a * Quasigroup.ldiv b (γ y.val)
      rw [rdiv_one, hauto, hα x.val, ← γ.symm_apply_apply y.val, hβ (γ y.val),
        γ.apply_symm_apply]⟩⟩
private def fin32Inv (f : Fin 32 → Fin 32) (y : Fin 32) : Fin 32 :=
  ((List.finRange 32).find? fun x ↦ f x == y).getD 0
private def autoG0 (a : Fin 32) : Fin 32 :=
  if a.val < 16 then if (a.val / 2) ∈ ({1, 4, 5, 7} : List ℕ) then 2 else 0
  else if (a.val / 2) ∈ ({9, 12, 13, 15} : List ℕ) then 18 else 16
private def autoGammaPair : Nat → Nat
  | 0 => 0xf7fbcd6f19bdab494e307b98d5a92831c8518801ffbbcdeb38bdab49ca307b9ac5a928398a418820
  | 1 => 0xad319b5fbcdebdf846724a18d5a9ee00485188c7a5719bdb9ddebdf8c2724a1ac5a9ee080a4188e6
  | 2 => 0xd6f9df7e72b5eb4ce23073cc752d286340118885deb9dffa53b5eb4c663073ce652d286b020188a4
  | 3 => 0xe773884695debfeb5e724258d5a9cf00485188c7ef3388c2b4debfebda72425ac5a9cf080a4188e6
  | 4 => 0x84719e76f6d6ffead2724a0c752dcf214011898d8c319ef2d7d6ffea56724a0e652dcf29020189ac
  | 5 => 0xce39d94ffebda95d6e3073d8d5a90931c8518801c679d9cbdfbda95dea3073dac5a909398a418820
  | 6 => 0xb5f38ad230d6fdfe7672424c752dee214011898dbdb38a5611d6fdfef272424e652dee29020189ac
  | 7 => 0x94fbcce37ab5e95f7e307b8c752d0963401188859cbbcc675bb5e95ffa307b8e652d096b020188a4
  | 8 => 0xad319b5fbcdebdf846724a0c75a9ee214011898da5719bdb9ddebdf8c2724a0e65a9ee29020189ac
  | 9 => 0xf7fbcd6f19bdab494e307b8c75a9286340118885ffbbcdeb38bdab49ca307b8e65a9286b020188a4
  | 10 => 0x84719e76f6d6ffead2724a18d52dcf00485188c78c319ef2d7d6ffea56724a1ac52dcf080a4188e6
  | 11 => 0xce39d94ffebda95d6e3073cc75a9096340118885c679d9cbdfbda95dea3073ce65a9096b020188a4
  | 12 => 0xd6f9df7e72b5eb4ce23073d8d52d2831c8518801deb9dffa53b5eb4c663073dac52d28398a418820
  | 13 => 0xe773884695debfeb5e72424c75a9cf214011898def3388c2b4debfebda72424e65a9cf29020189ac
  | 14 => 0x94fbcce37ab5e95f7e3073dac5a928398a410c209cbbcc675bb5e95ffa3073d8d5a92831c8510c01
  | 15 => 0xb5f38ad230d6fdfe76724a1ac5a9cf080a410ce6bdb38a5611d6fdfef2724a18d5a9cf0048510cc7
  | _ => 0
private def autoGamma (a x : Fin 32) : Fin 32 :=
  ⟨(autoGammaPair (a.val / 2) >>> (160 * (a.val % 2) + 5 * x.val)) &&& 31,
    Nat.and_lt_two_pow _ (by decide : 31 < 2 ^ 5)⟩
private theorem auto_left_inv : ∀ a x : Fin 32, fin32Inv (autoGamma a) (autoGamma a x) = x := by
  intro a; fin_cases a <;> dsimp only <;> decide +kernel
private theorem auto_right_inv : ∀ a y : Fin 32, autoGamma a (fin32Inv (autoGamma a) y) = y := by
  intro a; fin_cases a <;> dsimp only <;> decide +kernel
private theorem auto_beta_zero : ∀ a : Fin 32, ldivVal (autoG0 a) (autoGamma a 0) = a := by
  decide +kernel
private def checkAutoEq (a : Fin 32) : Bool :=
  (List.finRange 32).all fun x ↦ (List.finRange 32).all fun y ↦
    autoGamma a (mulVal x y) ==
      mulVal (rdivVal (autoGamma a x) a) (ldivVal (autoG0 a) (autoGamma a y))
private theorem checkAutoEq_all : ∀ a : Fin 32, checkAutoEq a = true := by decide +kernel
private theorem auto_eq (a x y : Fin 32) :
    autoGamma a (mulVal x y) =
      mulVal (rdivVal (autoGamma a x) a) (ldivVal (autoG0 a) (autoGamma a y)) := by
  have hc := checkAutoEq_all a
  simp only [checkAutoEq, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at hc
  exact hc x y
private def isCommRightIso (c : Fin 32) : Bool :=
  c.val == 0 || c.val == 1 || c.val == 4 || c.val == 5 ||
    c.val == 6 || c.val == 7 || c.val == 12 || c.val == 13
private def isoPermPair : Nat → Nat
  | 0 => 0xf7fbcd6f19bdab494e307b98d5a92831c8518801ffbbcdeb38bdab49ca307b9ac5a928398a418820
  | 1 => 0xf7fbcd6f19bdab494e3073dac52d09398a410c20ffbbcdeb38bdab49ca307b9ac5a928398a418820
  | 2 => 0xd6f9df7e72b5eb4ce23073cc752d286340118885deb9dffa53b5eb4c663073ce652d286b020188a4
  | 3 => 0x8456ae76954a1cfb5c62d6d8dce3fe004c79c8858c16aef2b44a1cfbd862d6dacce3fe080e69c8a4
  | 4 => 0xd6fbcf7e53bdab4c66305a9ac7b843398a442420debbcffa72bdab4ce23052dac73c62398a44a020
  | 5 => 0xc67bc94fdfbdab4d6e304a1ac10dee398a452c20ce3bc9cbfebdab4dea30425ac189cf398a45a820
  | 6 => 0x84719e76f6d6ffead2724a00152dcf634c7188858c319ef2d7d6ffea56724a02052dcf6b0e6188a4
  | 7 => 0x8c319e76f6debdfa567210ca47b96a399ac4242084719ef2d7debdfad272188a473d4b399ac4a020
  | 8 => 0xf7d6ad6e7273d09ce043bd8e6e76b46b0a48c020ff94bdea537b928c6462bd8e6e76b46b0a48c020
  | 9 => 0x4a25373d4bd6ffe10f38ad0a4e76f66b0e68c020426727b96adebdf18b19ad0a4e76f66b0e68c020
  | 10 => 0xd6dcff7f385a8439c909bd8e6e76b46b0a48c020de9eeffb1952c6294d28bd8e6e76b46b0a48c020
  | 11 => 0x9c909ce3df10d6ad6dcfbd8e6e76b46b0a48c02094d28c67fe1894bde9eebd8e6e76b46b0a48c020
  | 12 => 0x73f5b4a04394f3852ffead0a4e76f66b0e68c0207bb7a424629cb195abdfad0a4e76f66b0e68c020
  | 13 => 0x52ffe10d28ce25373f5bad0a4e76f66b0e68c0205abdf18909c66727bb7aad0a4e76f66b0e68c020
  | 14 => 0xce0439cb5b425cff7d6abd8e6e76b46b0a48c020c646294f7a4a1eeff94bbd8e6e76b46b0a48c020
  | 15 => 0x10f3852dcfffb5b4a253ad0a4e76f66b0e68c02018b195a9eef7f7a42672ad0a4e76f66b0e68c020
  | _ => 0
private def isoPerm (c x : Fin 32) : Fin 32 :=
  ⟨(isoPermPair (c.val / 2) >>> (160 * (c.val % 2) + 5 * x.val)) &&& 31,
    Nat.and_lt_two_pow _ (by decide : 31 < 2 ^ 5)⟩
private theorem isoPerm_left_inv : ∀ c x : Fin 32, fin32Inv (isoPerm c) (isoPerm c x) = x := by
  intro c; fin_cases c <;> dsimp only <;> decide +kernel
private theorem isoPerm_right_inv : ∀ c y : Fin 32, isoPerm c (fin32Inv (isoPerm c) y) = y := by
  intro c; fin_cases c <;> dsimp only <;> decide +kernel
private def checkIsoPermMul (c : Fin 32) : Bool :=
  (List.finRange 32).all fun x ↦ (List.finRange 32).all fun y ↦
    isoPerm c (mulVal x (ldivVal c y)) ==
      mulVal (isoPerm c x) (ldivVal (if isCommRightIso c then 0 else 2) (isoPerm c y))
private theorem checkIsoPermMul_all : ∀ c : Fin 32, checkIsoPermMul c = true := by decide +kernel
private theorem isoPerm_mul_eq (c x y : Fin 32) :
    isoPerm c (mulVal x (ldivVal c y)) =
      mulVal (isoPerm c x) (ldivVal (if isCommRightIso c then 0 else 2) (isoPerm c y)) := by
  have hc := checkIsoPermMul_all c
  simp only [checkIsoPermMul, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at hc
  exact hc x y
private theorem rightIsotope_iso_classification (c : UFLoop32) :
    Nonempty (PrincipalIsotope (1 : UFLoop32) c ≃* UFLoop32) ∨
      Nonempty (PrincipalIsotope (1 : UFLoop32) c ≃* PrincipalIsotope (1 : UFLoop32) ⟨2⟩) := by
  by_cases hcomm : isCommRightIso c.val = true
  · left; refine ⟨⟨⟨fun x ↦ ⟨isoPerm c.val x.val.val⟩,
      fun x ↦ ⟨⟨fin32Inv (isoPerm c.val) x.val⟩⟩,
      fun ⟨⟨x⟩⟩ ↦ PrincipalIsotope.ext (UFLoop32.ext (isoPerm_left_inv c.val x)),
      fun ⟨x⟩ ↦ UFLoop32.ext (isoPerm_right_inv c.val x)⟩,
      fun x y ↦ UFLoop32.ext <| by
        simp only [PrincipalIsotope.mul_val, rdiv_one]
        have h := isoPerm_mul_eq c.val x.val.val y.val.val
        have h0 : ldivVal 0 (isoPerm c.val y.val.val) = isoPerm c.val y.val.val := by
          rw [← mulVal_zero_left (isoPerm c.val y.val.val), ldivVal_mulVal, mulVal_zero_left]
        simp only [hcomm, ↓reduceIte, h0] at h; exact h⟩⟩
  · right; refine ⟨⟨⟨fun x ↦ ⟨⟨isoPerm c.val x.val.val⟩⟩,
      fun x ↦ ⟨⟨fin32Inv (isoPerm c.val) x.val.val⟩⟩,
      fun ⟨⟨x⟩⟩ ↦ PrincipalIsotope.ext (UFLoop32.ext (isoPerm_left_inv c.val x)),
      fun ⟨⟨x⟩⟩ ↦ PrincipalIsotope.ext (UFLoop32.ext (isoPerm_right_inv c.val x))⟩,
      fun x y ↦ PrincipalIsotope.ext <| UFLoop32.ext <| by
        simp only [PrincipalIsotope.mul_val, rdiv_one]
        have h := isoPerm_mul_eq c.val x.val.val y.val.val
        simp only [hcomm, Bool.false_eq_true, ↓reduceIte] at h; exact h⟩⟩
/-- Up to isomorphism, `UFLoop32` has only two principal loop isotopes: `UFLoop32` itself and
`PrincipalIsotope (1 : UFLoop32) ⟨2⟩`. -/
theorem principalIsotope_iso_classification (a b : UFLoop32) :
    Nonempty (PrincipalIsotope a b ≃* UFLoop32) ∨
      Nonempty (PrincipalIsotope a b ≃* PrincipalIsotope (1 : UFLoop32) ⟨2⟩) := by
  obtain ⟨γ, hγ⟩ : ∃ γ : UFLoop32 ≃ UFLoop32, ∀ x : UFLoop32, γ x = ⟨autoGamma a.val x.val⟩ :=
    ⟨⟨fun x ↦ ⟨autoGamma a.val x.val⟩, fun x ↦ ⟨fin32Inv (autoGamma a.val) x.val⟩,
      fun ⟨x⟩ ↦ UFLoop32.ext (auto_left_inv a.val x),
      fun ⟨x⟩ ↦ UFLoop32.ext (auto_right_inv a.val x)⟩, fun _ ↦ rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : UFLoop32 ≃ UFLoop32, ∀ x, α x = Quasigroup.rdiv (γ x) a :=
    ⟨γ.trans (Quasigroup.rightMulPerm a).symm, fun x ↦
      (Equiv.trans_apply γ (Quasigroup.rightMulPerm a).symm x).trans
        (Quasigroup.rightMulPerm_symm_apply a (γ x))⟩
  obtain ⟨β, hβ⟩ : ∃ β : UFLoop32 ≃ UFLoop32, ∀ y, β y = Quasigroup.ldiv ⟨autoG0 a.val⟩ (γ y) :=
    ⟨γ.trans (Quasigroup.leftMulPerm (⟨autoG0 a.val⟩ : UFLoop32)).symm, fun y ↦
      (Equiv.trans_apply γ (Quasigroup.leftMulPerm (⟨autoG0 a.val⟩ : UFLoop32)).symm y).trans
        (Quasigroup.leftMulPerm_symm_apply (⟨autoG0 a.val⟩ : UFLoop32) (γ y))⟩
  have hβ1 : β 1 = a := by
    rw [hβ 1]; apply UFLoop32.ext; change ldivVal (autoG0 a.val) (γ 1).val = a.val
    rw [hγ 1]; exact auto_beta_zero a.val
  obtain ⟨e1⟩ := principalIsotope_mulEquiv_rightIsotope_of_autotopism a b α β γ (fun x y ↦ by
    rw [hα x, hβ y, hγ (x * y), hγ x, hγ y]; exact UFLoop32.ext (auto_eq a.val x.val y.val)) hβ1
  exact (rightIsotope_iso_classification (γ.symm (b * a))).imp
    (fun ⟨e2⟩ ↦ ⟨e1.symm.trans e2⟩) (fun ⟨e2⟩ ↦ ⟨e1.symm.trans e2⟩)
/-- `UFLoop32` is universally flexible. -/
theorem isUniversallyFlexible : IsUniversallyFlexible UFLoop32 := by
  intro a b; rcases principalIsotope_iso_classification a b with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact isCommutative.isFlexible.of_equiv e.symm
  · have hflex2 : IsFlexible (PrincipalIsotope (1 : UFLoop32) ⟨2⟩) := by
      intro ⟨⟨x⟩⟩ ⟨⟨y⟩⟩; apply PrincipalIsotope.ext; apply UFLoop32.ext
      simp only [PrincipalIsotope.mul_val, rdiv_one, ldiv_val, mul_val]
      revert x y; intro x; fin_cases x <;> dsimp only <;> decide +kernel
    exact hflex2.of_equiv e.symm
/-- `UFLoop32` satisfies the semi-automorphic inverse property universally. -/
theorem isUniversal_hasSAIP : IsUniversal (fun Q _ ↦ HasSAIP Q) UFLoop32 := fun a b ↦
  (principalIsotope_iso_classification a b).elim (fun ⟨e⟩ ↦ hasSAIP.of_equiv e.symm)
    (fun ⟨e⟩ ↦ rightIsotope2_hasSAIP.of_equiv e.symm)
/-! #### Minimal Non-Middle-Bol Properties of `UFLoop32` -/
private def even32 (i : Fin 16) : Fin 32 := ⟨2 * i.val, by omega⟩
private theorem bit_or_eq_one {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) :
    (a ||| b) = 1 ↔ a = 1 ∨ b = 1 := by interval_cases a <;> interval_cases b <;> decide
/-- Single-bit mask `2 ^ n` for `n < 16`. -/
@[expose] def bit16 : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | 6 => 64 | 7 => 128 | 8 => 256
  | 9 => 512 | 10 => 1024 | 11 => 2048 | 12 => 4096 | 13 => 8192 | 14 => 16384 | _ => 32768
private theorem shift_one_bit16 (a b : Fin 16) :
    ((bit16 a.val >>> b.val) &&& 1 = 1) ↔ b = a := by revert b; fin_cases a <;> decide
private theorem hasBit_insert16 (m : Nat) (v u : Fin 16) :
    ((m ||| bit16 v.val) >>> u.val) &&& 1 = 1 ↔ (m >>> u.val) &&& 1 = 1 ∨ u = v := by
  rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right,
    bit_or_eq_one Nat.and_le_right Nat.and_le_right, shift_one_bit16]
/-- Left fold over all 16 elements of `Fin 16`. -/
@[expose] def fold16 {α : Type} (f : α → Fin 16 → α) (acc : α) : α :=
  f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f acc 0) 1) 2) 3) 4) 5) 6) 7) 8) 9) 10) 11)
    12) 13) 14) 15
private theorem fold16_inv {α : Type} (f : α → Fin 16 → α) (P : α → Prop)
    (hf : ∀ b a, P b → P (f b a)) (b : α) (hb : P b) : P (fold16 f b) :=
  hf _ 15 (hf _ 14 (hf _ 13 (hf _ 12 (hf _ 11 (hf _ 10 (hf _ 9 (hf _ 8
    (hf _ 7 (hf _ 6 (hf _ 5 (hf _ 4 (hf _ 3 (hf _ 2 (hf _ 1 (hf _ 0 hb)))))))))))))))
/-- One row step of bitmask multiplication closure in the 16-element quotient of `UFLoop32`. -/
@[expose] def stepRow16 (m : Nat) (acc : Nat) (i : Fin 16) : Nat :=
  acc ||| if (m >>> i.val) &&& 1 == 1 then
    fold16 (fun a j ↦ a ||| if (m >>> j.val) &&& 1 == 1 then bit16 (q16 i j).val else 0) 0
  else 0
/-- One full multiplication-closure round on a 16-bit subset mask `m`. -/
@[expose] def stepMask16 (m : Nat) : Nat := fold16 (stepRow16 m) m
/-- Initial 16-bit subset mask `{i, j, k}`. -/
@[expose] def initMask16 (i j k : Fin 16) : Nat :=
  ((0 ||| bit16 i.val) ||| bit16 j.val) ||| bit16 k.val
/-- Three-step multiplication closure bitmask of `{i, j, k}` in the quotient of `UFLoop32`. -/
@[expose] def genMask16 (i j k : Fin 16) : Nat :=
  stepMask16 (stepMask16 (stepMask16 (initMask16 i j k)))
/-- Cocycle parity condition ensuring the middle Bol identity holds at quotient triple
`(i, j, k)`. -/
@[expose] def mbParityOk16 (i j k : Fin 16) : Bool :=
  let a := q16Ldiv (q16 j k) i; let b := q16Ldiv k i; let d := q16Ldiv j i
  xor (xor (cocyc j k) (xor (cocyc (q16 j k) a) (cocyc i a)))
    (xor (cocyc k b) (xor (cocyc j d) (cocyc b d))) == false
/-- Disjunction asserting either middle Bol cocycle parity holds or `{i, j, k}` generates all
16 quotient elements. -/
@[expose] def mbOrGen (i j k : Fin 16) : Bool :=
  mbParityOk16 i j k || (genMask16 i j k == 65535)
private theorem mb_or_gen16_row (i j : Fin 16) : ∀ k : Fin 16, mbOrGen i j k = true := by
  fin_cases i <;> fin_cases j <;> dsimp only <;> decide +kernel
private theorem mb_or_gen16_full_bool (i j k : Fin 16) : mbOrGen i j k = true :=
  mb_or_gen16_row i j k
private theorem mb_or_gen16_full (i j k : Fin 16) :
    mbParityOk16 i j k = true ∨ ∀ u : Fin 16, (genMask16 i j k >>> u.val) &&& 1 = 1 :=
  (Bool.or_eq_true_iff.mp (mb_or_gen16_full_bool i j k)).imp_right fun h u ↦ by
    rw [beq_iff_eq.mp h]; fin_cases u <;> decide
private theorem even32_q16_cases : ∀ a b : Fin 16,
    (even32 (q16 a b) == mulVal (even32 a) (even32 b) ||
      even32 (q16 a b) == mulVal (mulVal (even32 a) (even32 b)) ⟨1, by omega⟩) = true := by
  intro a; fin_cases a <;> decide
private theorem stepMask16_mem {S : Set UFLoop32} (hS : IsSubloop S) (h1 : (⟨1⟩ : UFLoop32) ∈ S)
    {m : Nat} (hm : ∀ u : Fin 16, (m >>> u.val) &&& 1 = 1 → (⟨even32 u⟩ : UFLoop32) ∈ S) :
    ∀ u : Fin 16, (stepMask16 m >>> u.val) &&& 1 = 1 → (⟨even32 u⟩ : UFLoop32) ∈ S := by
  refine fold16_inv _ (fun acc ↦ ∀ u : Fin 16, (acc >>> u.val) &&& 1 = 1 →
      (⟨even32 u⟩ : UFLoop32) ∈ S) (fun acc i hacc ↦ ?_) m hm
  dsimp only [stepRow16]; intro u hu
  rcases (bit_or_eq_one Nat.and_le_right Nat.and_le_right).mp
      (by rwa [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right] at hu) with hacc_u | hrow_u
  · exact hacc u hacc_u
  · split at hrow_u
    · next hi =>
      refine fold16_inv _ (fun a ↦ ∀ v : Fin 16, (a >>> v.val) &&& 1 = 1 →
          (⟨even32 v⟩ : UFLoop32) ∈ S) (fun a j ha v hv ↦ ?_) 0 (by simp) u hrow_u
      rcases (bit_or_eq_one Nat.and_le_right Nat.and_le_right).mp
          (by rwa [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right] at hv) with ha_v | hj_v
      · exact ha v ha_v
      · split at hj_v
        · next hj =>
          obtain rfl := (shift_one_bit16 (q16 i j) v).mp hj_v
          have hmij : (⟨mulVal (even32 i) (even32 j)⟩ : UFLoop32) ∈ S :=
            hS.mul_mem (hm i (beq_iff_eq.mp hi)) (hm j (beq_iff_eq.mp hj))
          rcases Bool.or_eq_true_iff.mp (even32_q16_cases i j) with hq | hq <;>
            rw [congrArg UFLoop32.mk (beq_iff_eq.mp hq)]; exacts [hmij, hS.mul_mem hmij h1]
        · simp at hj_v
    · simp at hrow_u
private theorem q16_middleBol (i j k : Fin 16) :
    q16 i (q16Ldiv (q16 j k) i) = q16 (q16Ldiv k i) (q16Ldiv j i) := by
  revert j; fin_cases i <;> fin_cases k <;> dsimp only <;> decide
private theorem mulVal_div2 (x y : Fin 32) :
    (⟨(mulVal x y).val / 2, by omega⟩ : Fin 16) =
      q16 ⟨x.val / 2, by omega⟩ ⟨y.val / 2, by omega⟩ := by
  apply Fin.ext; dsimp only [mulVal, blockEntry]; split <;> omega
private theorem ldivVal_div2 (x y : Fin 32) :
    (⟨(ldivVal x y).val / 2, by omega⟩ : Fin 16) =
      q16Ldiv ⟨x.val / 2, by omega⟩ ⟨y.val / 2, by omega⟩ := by
  apply Fin.ext; dsimp only [ldivVal, blockEntry]; split <;> omega
private theorem mulVal_half (x y : Fin 32) :
    (mulVal x y).val / 2 = (q16 ⟨x.val / 2, by omega⟩ ⟨y.val / 2, by omega⟩).val :=
  congrArg Fin.val (mulVal_div2 x y)
private theorem ldivVal_half (x y : Fin 32) :
    (ldivVal x y).val / 2 = (q16Ldiv ⟨x.val / 2, by omega⟩ ⟨y.val / 2, by omega⟩).val :=
  congrArg Fin.val (ldivVal_div2 x y)
private theorem blockEntry_parity (q : Fin 16) (c : Bool) (x y : Fin 32) :
    (blockEntry q c x y).val % 2 = (x.val % 2 + y.val % 2 + if c then 1 else 0) % 2 := by
  dsimp only [blockEntry]
  by_cases hx : x.val % 2 = 1 <;> by_cases hy : y.val % 2 = 1 <;>
    cases c <;> simp [hx, hy] <;> omega
private theorem mulVal_parity (x y : Fin 32) :
    (mulVal x y).val % 2 = (x.val % 2 + y.val % 2 +
      if cocyc ⟨x.val / 2, by omega⟩ ⟨y.val / 2, by omega⟩ then 1 else 0) % 2 :=
  blockEntry_parity _ _ x y
private theorem ldivVal_parity (x y : Fin 32) :
    (ldivVal x y).val % 2 = (x.val % 2 + y.val % 2 +
      if cocyc ⟨x.val / 2, by omega⟩ (q16Ldiv ⟨x.val / 2, by omega⟩ ⟨y.val / 2, by omega⟩)
      then 1 else 0) % 2 :=
  blockEntry_parity _ _ x y
private theorem middleBol_defect_half (x y z : UFLoop32) :
    (x * Quasigroup.ldiv (y * z) x).val.val / 2 =
      (Quasigroup.rdiv x z * Quasigroup.ldiv y x).val.val / 2 := by
  have h := congrArg Fin.val (q16_middleBol ⟨x.val.val / 2, by omega⟩
    ⟨y.val.val / 2, by omega⟩ ⟨z.val.val / 2, by omega⟩)
  simp only [mul_val, ldiv_val, rdiv_val, rdivVal, mulVal_half, ldivVal_half, Fin.eta]
  exact h
private theorem mod2_eq_ite (n : ℕ) : n % 2 = if decide (n % 2 = 1) then 1 else 0 := by
  split <;> simp at * <;> omega
private theorem mod2_add3 (x y a : Bool) : ((if x then 1 else 0) + (if y then 1 else 0) +
    (if a then 1 else 0)) % 2 = if xor x (xor y a) then 1 else 0 := by
  cases x <;> cases y <;> cases a <;> decide
private theorem xor4_canon (x y z a b c : Bool) :
    xor x (xor (xor (xor y (xor z a)) (xor x b)) c) = xor (xor y z) (xor a (xor b c)) ∧
      xor (xor z (xor x a)) (xor (xor y (xor x b)) c) = xor (xor y z) (xor a (xor b c)) := by
  cases x <;> cases y <;> cases z <;> cases a <;> cases b <;> cases c <;> decide
private theorem xor6_eq (x y z a b c d e f : Bool)
    (h : xor (xor a (xor b c)) (xor d (xor e f)) = false) :
    xor x (xor (xor (xor y (xor z a)) (xor x b)) c) =
      xor (xor z (xor x d)) (xor (xor y (xor x e)) f) := by
  rw [(xor4_canon x y z a b c).1, (xor4_canon x y z d e f).2,
    show xor a (xor b c) = xor d (xor e f) by
      revert h; cases xor a (xor b c) <;> cases xor d (xor e f) <;> decide]
private theorem middleBol_of_mbParityOk16 (x y z : UFLoop32)
    (hpar : mbParityOk16 ⟨x.val.val / 2, by omega⟩ ⟨y.val.val / 2, by omega⟩
      ⟨z.val.val / 2, by omega⟩ = true) :
    x * Quasigroup.ldiv (y * z) x = Quasigroup.rdiv x z * Quasigroup.ldiv y x := by
  have hhalf := middleBol_defect_half x y z; simp only [mul_val, ldiv_val, rdiv_val] at hhalf
  have hmod : (mulVal x.val (ldivVal (mulVal y.val z.val) x.val)).val % 2 =
      (mulVal (rdivVal x.val z.val) (ldivVal y.val x.val)).val % 2 := by
    simp only [rdivVal, mulVal_parity, ldivVal_parity, mulVal_div2, ldivVal_div2]
    rw [mod2_eq_ite x.val.val, mod2_eq_ite y.val.val, mod2_eq_ite z.val.val, mod2_add3, mod2_add3,
      mod2_add3, mod2_add3, mod2_add3, mod2_add3, xor6_eq _ _ _ _ _ _ _ _ _ (beq_iff_eq.mp hpar)]
  apply UFLoop32.ext; apply Fin.ext; simp only [mul_val, ldiv_val, rdiv_val]; omega
private theorem mulVal_one_cases : ∀ u : Fin 32,
    (if u.val % 2 == 1 then (mulVal u 1).val == u.val - 1
     else (mulVal u 1).val == u.val + 1) = true := by decide +kernel
private theorem even32_or_mul_one (w : Fin 32) :
    (even32 ⟨w.val / 2, by omega⟩ = w ∨ even32 ⟨w.val / 2, by omega⟩ = mulVal w 1) ∧
    (w = even32 ⟨w.val / 2, by omega⟩ ∨ w = mulVal (even32 ⟨w.val / 2, by omega⟩) 1) := by
  have hw := mulVal_one_cases w; have he := mulVal_one_cases (even32 ⟨w.val / 2, by omega⟩)
  rcases (by omega : w.val % 2 = 0 ∨ w.val % 2 = 1) with h0 | h1
  · exact ⟨Or.inl (Fin.ext (by simp [even32]; omega)), Or.inl (Fin.ext (by simp [even32]; omega))⟩
  · have he0 : ((even32 ⟨w.val / 2, by omega⟩).val % 2 == 1) = false := by simp [even32]
    have hval : (even32 ⟨w.val / 2, by omega⟩).val = 2 * (w.val / 2) := rfl
    simp only [beq_iff_eq, h1, ↓reduceIte] at hw
    simp only [he0, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at he
    exact ⟨Or.inr (Fin.ext (by omega)), Or.inr (Fin.ext (by omega))⟩
private theorem middleBol_lhs_eq_or_mul_one (x y z : UFLoop32) :
    x * Quasigroup.ldiv (y * z) x = Quasigroup.rdiv x z * Quasigroup.ldiv y x ∨
      x * Quasigroup.ldiv (y * z) x = (Quasigroup.rdiv x z * Quasigroup.ldiv y x) * ⟨1⟩ := by
  set lhs := x * Quasigroup.ldiv (y * z) x; set rhs := Quasigroup.rdiv x z * Quasigroup.ldiv y x
  have hhalf : lhs.val.val / 2 = rhs.val.val / 2 := middleBol_defect_half x y z
  have hc := mulVal_one_cases rhs.val
  rcases (by omega : lhs.val.val % 2 = 0 ∨ lhs.val.val % 2 = 1) with hl0 | hl1 <;>
    rcases (by omega : rhs.val.val % 2 = 0 ∨ rhs.val.val % 2 = 1) with hr0 | hr1
  · exact Or.inl (UFLoop32.ext (Fin.ext (by omega)))
  · right; apply UFLoop32.ext; apply Fin.ext; simp only [mul_val]
    simp only [beq_iff_eq.mpr hr1, ↓reduceIte, beq_iff_eq] at hc; omega
  · right; apply UFLoop32.ext; apply Fin.ext; simp only [mul_val]
    simp only [beq_eq_false_iff_ne.mpr (by omega : rhs.val.val % 2 ≠ 1),
      Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hc; omega
  · exact Or.inl (UFLoop32.ext (Fin.ext (by omega)))
/-- Every proper subloop of `UFLoop32` satisfies the middle Bol identity. -/
theorem proper_subloop_middleBol {S : Set UFLoop32} (hS : IsSubloop S) (hS_ne : S ≠ Set.univ)
    {x y z : UFLoop32} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    x * Quasigroup.ldiv (y * z) x = Quasigroup.rdiv x z * Quasigroup.ldiv y x := by
  by_cases h1 : (⟨1⟩ : UFLoop32) ∈ S
  · set i : Fin 16 := ⟨x.val.val / 2, by omega⟩
    set j : Fin 16 := ⟨y.val.val / 2, by omega⟩; set k : Fin 16 := ⟨z.val.val / 2, by omega⟩
    rcases mb_or_gen16_full i j k with hpar | hfull
    · exact middleBol_of_mbParityOk16 x y z hpar
    · exfalso
      have hev {w : UFLoop32} (hw : w ∈ S) :
          (⟨even32 ⟨w.val.val / 2, by omega⟩⟩ : UFLoop32) ∈ S := by
        rcases (even32_or_mul_one w.val).1 with h0 | h0
        · rw [show (⟨even32 ⟨w.val.val / 2, by omega⟩⟩ : UFLoop32) = w from UFLoop32.ext h0]
          exact hw
        · rw [show (⟨even32 ⟨w.val.val / 2, by omega⟩⟩ : UFLoop32) = w * ⟨1⟩ from
            UFLoop32.ext (by simp only [mul_val]; exact h0)]; exact hS.mul_mem hw h1
      have hm0 : ∀ u : Fin 16, (initMask16 i j k >>> u.val) &&& 1 = 1 →
          (⟨even32 u⟩ : UFLoop32) ∈ S := by
        intro u hu; simp only [initMask16, hasBit_insert16, Nat.zero_shiftRight, Nat.zero_and,
          zero_ne_one, false_or] at hu
        rcases hu with (rfl | rfl) | rfl; exacts [hev hx, hev hy, hev hz]
      have hm3 := stepMask16_mem hS h1 (stepMask16_mem hS h1 (stepMask16_mem hS h1 hm0))
      refine hS_ne (Set.eq_univ_of_forall fun ⟨w⟩ ↦ ?_)
      have hew := hm3 ⟨w.val / 2, by omega⟩ (hfull _)
      rcases (even32_or_mul_one w).2 with h0 | h0
      · exact (UFLoop32.ext h0) ▸ hew
      · rw [show (⟨w⟩ : UFLoop32) = (⟨even32 ⟨w.val / 2, by omega⟩⟩ : UFLoop32) * ⟨1⟩ from
          UFLoop32.ext (by simp only [mul_val]; exact h0)]; exact hS.mul_mem hew h1
  · refine (middleBol_lhs_eq_or_mul_one x y z).elim id fun heq ↦ False.elim ?_
    have hd := hS.ldiv_mem (hS.mul_mem (hS.rdiv_mem hx hz) (hS.ldiv_mem hy hx))
      (hS.mul_mem hx (hS.ldiv_mem (hS.mul_mem hy hz) hx))
    rw [heq, Quasigroup.ldiv_mul_cancel] at hd; exact h1 hd
private theorem exists_inner_one (a : Fin 32) (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    ∃ u v : Fin 32, ldivVal a (ldivVal (mulVal u v) (mulVal u (mulVal v a))) = 1 := by
  have hall : ∀ x : Fin 32, (x == 0 || x == 1 ||
      ([(4, 2), (16, 16), (2, 2), (6, 18), (4, 16)] : List (Fin 32 × Fin 32)).any
        fun p ↦ ldivVal x (ldivVal (mulVal p.1 p.2) (mulVal p.1 (mulVal p.2 x))) == 1) =
      true := by decide +kernel
  have hx := hall a
  rw [beq_eq_false_iff_ne.mpr ha0, beq_eq_false_iff_ne.mpr ha1, Bool.false_or, Bool.false_or,
    List.any_eq_true] at hx
  obtain ⟨p, _, hp⟩ := hx; exact ⟨p.1, p.2, beq_iff_eq.mp hp⟩
private theorem one_mem_of_isNormalSubloop_ne_bot {N : Set UFLoop32} (hN : IsNormalSubloop N)
    (hN_ne : N ≠ {1}) : (⟨1⟩ : UFLoop32) ∈ N := by
  obtain ⟨a, haN, ha1⟩ : ∃ a ∈ N, a ≠ (1 : UFLoop32) := by
    by_contra h; push Not at h; apply hN_ne; ext x
    exact ⟨fun hx ↦ h x hx, fun hx ↦ hx ▸ hN.isSubloop.one_mem⟩
  by_cases ha_eq1 : a = ⟨1⟩
  · exact ha_eq1 ▸ haN
  · obtain ⟨u, v, huv⟩ := exists_inner_one a.val
      (fun h0 ↦ ha1 (UFLoop32.ext (by simp only [one_val]; exact h0)))
      (fun h1 ↦ ha_eq1 (UFLoop32.ext h1))
    have hdiv := hN.isSubloop.ldiv_mem haN (hN.leftInnerPerm_mem ⟨u⟩ ⟨v⟩ haN)
    rwa [show Quasigroup.ldiv a (leftInnerPerm (⟨u⟩ : UFLoop32) ⟨v⟩ a) = ⟨1⟩ from
      UFLoop32.ext (by simp only [ldiv_val, leftInnerPerm_apply, mul_val]; exact huv)] at hdiv
/-- Every nontrivial normal subloop `N` of `UFLoop32` yields a middle Bol quotient: the middle
Bol defect lies in `N` for all `x, y, z : UFLoop32`. -/
theorem nontrivial_normal_subloop_quotient_middleBol {N : Set UFLoop32} (hN : IsNormalSubloop N)
    (hN_ne : N ≠ {1}) (x y z : UFLoop32) :
    Quasigroup.ldiv (Quasigroup.rdiv x z * Quasigroup.ldiv y x) (x * Quasigroup.ldiv (y * z) x) ∈
      N :=
  (middleBol_lhs_eq_or_mul_one x y z).elim
    (fun h ↦ by rw [h, ldiv_self]; exact hN.isSubloop.one_mem)
    (fun h ↦ by
      rw [h, Quasigroup.ldiv_mul_cancel]; exact one_mem_of_isNormalSubloop_ne_bot hN hN_ne)
end UFLoop32
/-! ### Section 7: Open Problems -/
universe u
/-- Problem 1 implies Problem 2 in Section 7:
if there exists a semi-universally flexible inverse-property loop that is not Moufang, then
there exists a semi-universally flexible loop that is not universally flexible. -/
theorem problem1_implies_problem2 :
    (∃ (L : Type u) (_ : Loop L), IsSUF L ∧ HasInverseProperty L ∧ ¬ IsMoufang L) →
      (∃ (L : Type u) (_ : Loop L), IsSUF L ∧ ¬ IsUniversallyFlexible L) :=
  fun ⟨L, inst, hsuf, hip, hnotm⟩ ↦
    ⟨L, inst, hsuf, fun huf ↦ hnotm (universallyFlexible_ip_isMoufang huf hip)⟩
end Papers.arxiv_2312_06061
