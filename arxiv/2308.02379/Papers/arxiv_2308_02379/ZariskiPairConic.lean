module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meirav Amram, Michael Dettweiler, Stefan
   Reiter, "Monodromy of the Radon transform", arXiv:2308.02379,
   https://arxiv.org/abs/2308.02379. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02379.BraidCocycleMonodromy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.LinearCombination

/-!
# Radon Transform Monodromy of the Six-Cuspidal Zariski Sextic with Cusps on a Conic

This module formalizes Section 5 (Theorem 5.3, part 1, and Remark 5.4(1),
lines 1657--1700) of Meirav Amram, Michael Dettweiler, and Stefan Reiter, *Monodromy of the Radon
transform* (`arXiv:2308.02379v1`), for the six-cuspidal plane sextic $C \subset \mathbb{P}^2$ whose
six cusps lie on a conic:

1. **Rank-one local system and 4-dimensional Radon stalk**: over any field $k$ with $\zeta \in k$
   satisfying $\zeta^2 - \zeta + 1 = 0$, defines `zariskiSeedTuple ζ hζ : Fin 6 → (k ≃ₗ[k] k)ᵐᵒᵖ`,
   proves `monodromyProd = 1`, `IsSimpleTuple`, `fixedSubmodule = ⊥`, and
   `Module.finrank k (ParabolicQuotient (zariskiSeedTuple ζ hζ)) = 4`, and constructs the cocycle
   basis `zariskiQuotientBasis ζ hζ`.
2. **Braid monodromy and explicit $4 \times 4$ matrices**: defines the $18$-tuple
   `zariskiConicBraidWords`, evaluates `zariskiConicBraids`, proves Hurwitz invariance on
   `zariskiSeedTuple ζ hζ`, forms `zariskiConicRadonTuple ζ hζ`, and computes its exact $4 \times 4$
   matrix representation `zariskiConicMat ζ j` (`zariskiConicRadonTuple_matrix`).
3. **$3 \oplus 1$ splitting, irreducibility, solvability, and order $648$**: splits
   `ParabolicQuotient` into `zariskiTrivSummand ⊕ zariskiIrrSummand` (`3 ⊕ 1` when
   `NeZero (3 : k)`), proving failure of `IsSimpleTuple` on `zariskiConicRadonTuple`
   (Remark 5.4(1)), irreducibility on `zariskiIrrSummand` (`zariskiConic_irrSummand_irreducible`),
   finiteness, solvability (`Group.IsSolvable`), and order `648` in characteristic zero, and
   instantiating everything over $\mathbb{C}$ at $\zeta_6 = \exp(2\pi i / 6)$
   (`zariskiConic_complex_theorem`).

## Source correspondence

- `main.tex` (`arXiv:2308.02379v1`):
  - Section 5, lines 1663--1679: `zariskiSeedTuple`, `zariskiConicBraidWords`,
    `zariskiConicBraids`, `zariskiConicRadonTuple`, `zariskiConicMat`,
    `zariskiConicRadonTuple_matrix`.
  - Section 5, Theorem 5.3 (`\label{thmzariski}`, lines 1690--1693, part 1):
    `zariskiConicMonodromyGroup`, `zariskiConicMatrixGroup`,
    `zariskiConicMonodromyGroup_isSolvable`, `zariskiConicMonodromyGroup_natCard`,
    `zariskiConic_irrSummand_irreducible`, `zariskiComplexRoot`, `zariskiConic_complex_theorem`.
  - Section 5, Remark 5.4(1) (lines 1696--1700):
    `zariskiTrivSummand`, `zariskiIrrSummand`, `zariskiConic_summands_sup_eq_top`,
    `zariskiConic_summands_inf_eq_bot`, `not_isSimpleTuple_zariskiConicRadonTuple`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_02379

open PaperLib.GroupTheory.Braid.HurwitzAction
open TauCeti (BraidGroup)
open TauCeti.BraidGroup

/-! ### 1. Cyclotomic Ring `ℤ[ζ_6]` and Sixth-Root-of-Unity Arithmetic -/

section CyclotomicSixthRoot

/-- Concrete model of the sixth cyclotomic integer ring `ℤ[ζ]/(ζ^2 - ζ + 1)` represented as pairs
`re + im * ζ`. -/
@[ext]
structure CyclotomicSixInt : Type where
  /-- Rational integer constant term. -/
  re : ℤ
  /-- Coefficient of the primitive sixth root `ζ`. -/
  im : ℤ
  deriving DecidableEq

namespace CyclotomicSixInt

/-- The generator `ζ` (`0 + 1 * ζ`) in `CyclotomicSixInt`. -/
def zeta : CyclotomicSixInt := ⟨0, 1⟩

instance : Zero CyclotomicSixInt := ⟨⟨0, 0⟩⟩
instance : One CyclotomicSixInt := ⟨⟨1, 0⟩⟩
instance : Add CyclotomicSixInt := ⟨fun x y ↦ ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg CyclotomicSixInt := ⟨fun x ↦ ⟨-x.re, -x.im⟩⟩
instance : Sub CyclotomicSixInt := ⟨fun x y ↦ ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul CyclotomicSixInt :=
  ⟨fun x y ↦ ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re + x.im * y.im⟩⟩
instance : NatCast CyclotomicSixInt := ⟨fun n ↦ ⟨n, 0⟩⟩
instance : IntCast CyclotomicSixInt := ⟨fun n ↦ ⟨n, 0⟩⟩
instance : SMul ℕ CyclotomicSixInt := ⟨fun n x ↦ ⟨n * x.re, n * x.im⟩⟩
instance : SMul ℤ CyclotomicSixInt := ⟨fun n x ↦ ⟨n * x.re, n * x.im⟩⟩

@[simp] lemma zero_re : (0 : CyclotomicSixInt).re = 0 := rfl
@[simp] lemma zero_im : (0 : CyclotomicSixInt).im = 0 := rfl
@[simp] lemma one_re : (1 : CyclotomicSixInt).re = 1 := rfl
@[simp] lemma one_im : (1 : CyclotomicSixInt).im = 0 := rfl
@[simp] lemma zeta_re : zeta.re = 0 := rfl
@[simp] lemma zeta_im : zeta.im = 1 := rfl
@[simp] lemma add_re (x y : CyclotomicSixInt) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : CyclotomicSixInt) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : CyclotomicSixInt) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : CyclotomicSixInt) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : CyclotomicSixInt) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : CyclotomicSixInt) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : CyclotomicSixInt) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] lemma mul_im (x y : CyclotomicSixInt) :
    (x * y).im = x.re * y.im + x.im * y.re + x.im * y.im := rfl
@[simp] lemma natCast_re (n : ℕ) : (n : CyclotomicSixInt).re = n := rfl
@[simp] lemma natCast_im (n : ℕ) : (n : CyclotomicSixInt).im = 0 := rfl
@[simp] lemma intCast_re (n : ℤ) : (n : CyclotomicSixInt).re = n := rfl
@[simp] lemma intCast_im (n : ℤ) : (n : CyclotomicSixInt).im = 0 := rfl
@[simp] lemma nsmul_re (n : ℕ) (x : CyclotomicSixInt) : (n • x).re = n * x.re := rfl
@[simp] lemma nsmul_im (n : ℕ) (x : CyclotomicSixInt) : (n • x).im = n * x.im := rfl
@[simp] lemma zsmul_re (n : ℤ) (x : CyclotomicSixInt) : (n • x).re = n * x.re := rfl
@[simp] lemma zsmul_im (n : ℤ) (x : CyclotomicSixInt) : (n • x).im = n * x.im := rfl

instance : CommRing CyclotomicSixInt where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul n a := n • a
  nsmul_zero a := by ext <;> simp
  nsmul_succ n a := by ext <;> simp <;> ring
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  zsmul n a := n • a
  zsmul_zero' a := by ext <;> simp
  zsmul_succ' n a := by ext <;> simp <;> ring
  zsmul_neg' n a := by ext <;> simp [Int.negSucc_eq, Nat.cast_add] <;> ring
  add_comm a b := by ext <;> simp <;> ring
  mul_assoc a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  mul_comm a b := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.negSucc_eq]

/-- `zeta` satisfies `zeta ^ 2 - zeta + 1 = 0` in `CyclotomicSixInt`. -/
theorem zeta_sq_sub_add_one : zeta ^ 2 - zeta + 1 = 0 := by ext <;> decide

/-- Canonical ring homomorphism `CyclotomicSixInt →+* R` sending `zeta ↦ ζ` whenever
`ζ ^ 2 - ζ + 1 = 0` in a commutative ring `R`. -/
def evalHom {R : Type*} [CommRing R] (ζ : R) (hζ : ζ ^ 2 - ζ + 1 = 0) :
    CyclotomicSixInt →+* R where
  toFun x := (x.re : R) + (x.im : R) * ζ
  map_one' := by simp
  map_mul' x y := by
    simp only [mul_re, mul_im, Int.cast_sub, Int.cast_mul, Int.cast_add]
    linear_combination -((x.im : R) * (y.im : R)) * hζ
  map_zero' := by simp
  map_add' x y := by simp only [add_re, add_im, Int.cast_add]; ring

@[simp]
theorem evalHom_apply {R : Type*} [CommRing R] (ζ : R) (hζ : ζ ^ 2 - ζ + 1 = 0)
    (x : CyclotomicSixInt) : evalHom ζ hζ x = (x.re : R) + (x.im : R) * ζ := rfl

theorem evalHom_zeta {R : Type*} [CommRing R] (ζ : R) (hζ : ζ ^ 2 - ζ + 1 = 0) :
    evalHom ζ hζ zeta = ζ := by simp

/-- In characteristic zero, `evalHom ζ hζ : CyclotomicSixInt →+* R` is injective. -/
theorem evalHom_injective {R : Type*} [CommRing R] [CharZero R] (ζ : R)
    (hζ : ζ ^ 2 - ζ + 1 = 0) : Function.Injective (evalHom ζ hζ) := by
  intro x y hxy
  have hdiff : ((x.re - y.re : ℤ) : R) + ((x.im - y.im : ℤ) : R) * ζ = 0 := by
    simp only [evalHom_apply] at hxy; push_cast; linear_combination hxy
  set a : ℤ := x.re - y.re; set b : ℤ := x.im - y.im
  have hnormR : ((a ^ 2 + a * b + b ^ 2 : ℤ) : R) = 0 := by
    push_cast; linear_combination ((a : R) + (b : R) * (1 - ζ)) * hdiff + ((b : R) ^ 2) * hζ
  have hnormZ : a ^ 2 + a * b + b ^ 2 = 0 := Int.cast_eq_zero.mp hnormR
  have hsq : (2 * a + b) ^ 2 + 3 * b ^ 2 = 0 := by linarith
  have hb : b = 0 := by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
  have ha : a = 0 := by nlinarith [sq_nonneg a]
  ext
  · exact sub_eq_zero.mp ha
  · exact sub_eq_zero.mp hb

/-- Quotient homomorphism `CyclotomicSixInt →+* ZMod 3` modulo the ideal `(1 + ζ)` of norm `3`. -/
def modThreeHom : CyclotomicSixInt →+* ZMod 3 where
  toFun x := ((x.re - x.im : ℤ) : ZMod 3)
  map_one' := by simp
  map_mul' x y := by
    simp only [mul_re, mul_im, Int.cast_sub, Int.cast_mul, Int.cast_add]
    have h3 : ((3 : ℤ) : ZMod 3) = 0 := by decide
    linear_combination -((x.im : ZMod 3) * (y.im : ZMod 3)) * h3
  map_zero' := by simp
  map_add' x y := by simp only [add_re, add_im, Int.cast_sub, Int.cast_add]; ring

@[simp]
theorem modThreeHom_apply (x : CyclotomicSixInt) :
    modThreeHom x = ((x.re - x.im : ℤ) : ZMod 3) := rfl

end CyclotomicSixInt

section RootIdentities

variable {k : Type*} [CommRing k] {ζ : k}

private lemma zeta_six_eq (hζ : ζ ^ 2 - ζ + 1 = 0) : ζ ^ 6 = 1 := by
  linear_combination (ζ ^ 4 + ζ ^ 3 - ζ - 1) * hζ

private lemma zeta_sub_one_mul_neg (hζ : ζ ^ 2 - ζ + 1 = 0) : (ζ - 1) * (-ζ) = 1 := by
  linear_combination -hζ

/-- Algebraic identity `(2 - ζ) * (1 + ζ) = 3` when `ζ ^ 2 - ζ + 1 = 0`. -/
theorem two_sub_zeta_mul_one_add (hζ : ζ ^ 2 - ζ + 1 = 0) : (2 - ζ) * (1 + ζ) = 3 := by
  linear_combination -hζ

end RootIdentities

end CyclotomicSixthRoot

/-! ### 2. Rank-One Local System and 4-Dimensional Radon Stalk -/

section SeedTupleAndBasis

/-- Constant $6$-tuple `(ζ, ζ, ζ, ζ, ζ, ζ)` in `(k ≃ₗ[k] k)ᵐᵒᵖ` for the rank-one local system on
$\mathbb{P}^2 \setminus C$ attached to a primitive sixth root of unity `ζ` (`ζ ^ 2 - ζ + 1 = 0`). -/
def zariskiSeedTuple {k : Type*} [CommRing k] (ζ : k) (hζ : ζ ^ 2 - ζ + 1 = 0) :
    Fin 6 → (k ≃ₗ[k] k)ᵐᵒᵖ := fun _ ↦
  MulOpposite.op
    { toFun := fun x ↦ x * ζ
      map_add' := fun x y ↦ add_mul x y ζ
      map_smul' := fun c x ↦ by simp [smul_eq_mul, mul_assoc]
      invFun := fun x ↦ x * (1 - ζ)
      left_inv := fun x ↦ by change x * ζ * (1 - ζ) = x; linear_combination -x * hζ
      right_inv := fun x ↦ by change x * (1 - ζ) * ζ = x; linear_combination -x * hζ }

@[simp]
theorem rightAct_zariskiSeedTuple {k : Type*} [CommRing k] (ζ : k) (hζ : ζ ^ 2 - ζ + 1 = 0)
    (i : Fin 6) (x : k) : rightAct (zariskiSeedTuple ζ hζ i) x = x * ζ := rfl

@[simp]
theorem rightAct_zariskiSeedTuple_inv {k : Type*} [CommRing k] (ζ : k) (hζ : ζ ^ 2 - ζ + 1 = 0)
    (i : Fin 6) (x : k) : rightAct (zariskiSeedTuple ζ hζ i)⁻¹ x = x * (1 - ζ) := rfl

/-- The ordered monodromy product of `zariskiSeedTuple ζ hζ` is `1` since `ζ ^ 6 = 1`. -/
theorem monodromyProd_zariskiSeedTuple {k : Type*} [CommRing k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) : monodromyProd (zariskiSeedTuple ζ hζ) = 1 := by
  apply MulOpposite.unop_injective
  refine LinearEquiv.ext fun x ↦ ?_
  simp only [monodromyProd_def, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one, MulOpposite.unop_mul, MulOpposite.unop_one, mul_apply_eq_comp]
  change x * ζ * ζ * ζ * ζ * ζ * ζ = x
  calc x * ζ * ζ * ζ * ζ * ζ * ζ = x * ζ ^ 6 := by ring
    _ = x := by rw [zeta_six_eq hζ, mul_one]

/-- Over a field `k`, `zariskiSeedTuple ζ hζ` is an irreducible (`IsSimpleTuple`) rank-one tuple. -/
theorem isSimpleTuple_zariskiSeedTuple {k : Type*} [Field k] (ζ : k) (hζ : ζ ^ 2 - ζ + 1 = 0) :
    IsSimpleTuple (zariskiSeedTuple ζ hζ) := by
  refine ⟨inferInstance, fun W _ ↦ ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right; rw [Submodule.eq_top_iff']
    obtain ⟨w, hwW, hw0⟩ := (Submodule.ne_bot_iff W).mp hbot
    intro x
    have hx : (x * w⁻¹) • w ∈ W := W.smul_mem (x * w⁻¹) hwW
    rwa [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hw0, mul_one] at hx

/-- Each coordinate `zariskiSeedTuple ζ hζ i` has trivial fixed subspace `⊥`. -/
theorem fixedSubmodule_zariskiSeedTuple_eq_bot {k : Type*} [Field k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) (i : Fin 6) :
    fixedSubmodule (zariskiSeedTuple ζ hζ i) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx
  rw [mem_fixedSubmodule, rightAct_zariskiSeedTuple] at hx
  calc x = x * ((ζ - 1) * (-ζ)) := by rw [zeta_sub_one_mul_neg hζ, mul_one]
    _ = (x * ζ - x) * (-ζ) := by ring
    _ = 0 := by rw [hx, sub_self, zero_mul]

private lemma zariskiSeedTuple_zero_ne_one {k : Type*} [Field k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) : zariskiSeedTuple ζ hζ 0 ≠ 1 := by
  intro h
  have h1 := congrArg (fun g : (k ≃ₗ[k] k)ᵐᵒᵖ ↦ rightAct g 1) h
  simp only [rightAct_zariskiSeedTuple, one_mul, rightAct_one] at h1
  exact one_ne_zero (by calc (1 : k) = (ζ - 1) * (-ζ) := (zeta_sub_one_mul_neg hζ).symm
    _ = 0 := by rw [h1, sub_self, zero_mul])

/-- The Radon transform stalk `ParabolicQuotient (zariskiSeedTuple ζ hζ)` has `k`-dimension `4`. -/
theorem finrank_parabolicQuotient_zariskiSeedTuple {k : Type*} [Field k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) :
    Module.finrank k (ParabolicQuotient (zariskiSeedTuple ζ hζ)) = 4 := by
  have hstalk := finrank_radonStalk_of_isSimpleTuple
    (isSimpleTuple_zariskiSeedTuple ζ hζ) (monodromyProd_zariskiSeedTuple ζ hζ)
    ⟨0, zariskiSeedTuple_zero_ne_one ζ hζ⟩
  have hsum : ∑ i : Fin 6, Module.finrank k (fixedSubmodule (zariskiSeedTuple ζ hζ i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [fixedSubmodule_zariskiSeedTuple_eq_bot ζ hζ i, finrank_bot]
  rw [hsum, Module.finrank_self] at hstalk; simpa using hstalk

/-- Explicit ambient cocycle basis vectors `(1, -ζ, 0, 0, 0, 0)`, ..., `(0, 0, 0, 1, -ζ, 0)` in
`Fin 6 → k`. -/
def zariskiCocycleVec {k : Type*} [Ring k] (ζ : k) : Fin 4 → (Fin 6 → k)
  | 0 => ![1, -ζ, 0, 0, 0, 0]
  | 1 => ![0, 1, -ζ, 0, 0, 0]
  | 2 => ![0, 0, 1, -ζ, 0, 0]
  | 3 => ![0, 0, 0, 1, -ζ, 0]

/-- Membership of `zariskiCocycleVec ζ r` in `parabolicHSubmodule (zariskiSeedTuple ζ hζ)`. -/
lemma zariskiCocycleVec_mem_H {k : Type*} [CommRing k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) (r : Fin 4) :
    zariskiCocycleVec ζ r ∈ parabolicHSubmodule (zariskiSeedTuple ζ hζ) := by
  rw [mem_parabolicHSubmodule]
  refine ⟨?_, ?_⟩
  · rw [mem_parabolicImageSubmodule]; intro q
    refine ⟨zariskiCocycleVec ζ r q * (-ζ), ?_⟩
    simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
    change zariskiCocycleVec ζ r q * (-ζ) * ζ - zariskiCocycleVec ζ r q * (-ζ) =
      zariskiCocycleVec ζ r q
    linear_combination -(zariskiCocycleVec ζ r q) * hζ
  · fin_cases r <;>
      simp [zariskiCocycleVec, cocycleSum_def, suffixProd_def, Fin.sum_univ_six, List.ofFn_succ]

/-- Bundled cocycle vectors in `parabolicHSubmodule (zariskiSeedTuple ζ hζ)`. -/
def zariskiCocycleSubmoduleVec {k : Type*} [CommRing k] (ζ : k) (hζ : ζ ^ 2 - ζ + 1 = 0)
    (r : Fin 4) : parabolicHSubmodule (zariskiSeedTuple ζ hζ) :=
  ⟨zariskiCocycleVec ζ r, zariskiCocycleVec_mem_H ζ hζ r⟩

/-- Linear independence of the four basis classes in `ParabolicQuotient (zariskiSeedTuple ζ hζ)`. -/
lemma zariskiCocycle_quotient_linearIndependent {k : Type*} [Field k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) :
    LinearIndependent k
      (fun r : Fin 4 ↦
        (Submodule.Quotient.mk (zariskiCocycleSubmoduleVec ζ hζ r) :
          ParabolicQuotient (zariskiSeedTuple ζ hζ))) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  change Submodule.mkQ _ (∑ r : Fin 4, c r • zariskiCocycleSubmoduleVec ζ hζ r) = 0 at hc
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    Submodule.coe_subtype, mem_parabolicESubmodule] at hc
  rcases hc with ⟨w, hw⟩
  have hz5 : ∀ r : Fin 4, zariskiCocycleVec ζ r 5 = 0 := fun r ↦ by fin_cases r <;> rfl
  have h5 := hw 5
  simp only [rightAct_zariskiSeedTuple, Fin.sum_univ_four, Submodule.coe_add, Submodule.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, zariskiCocycleSubmoduleVec, hz5, mul_zero,
    add_zero] at h5
  have hw0 : w = 0 := by
    calc w = (w * ζ - w) * (-ζ) := by linear_combination w * hζ
      _ = 0 := by rw [h5, zero_mul]
  have hq : ∀ q : Fin 6, (∑ r : Fin 4, c r • zariskiCocycleVec ζ r) q = 0 := fun q ↦ by
    have h := hw q; rw [hw0, rightAct_zero, sub_self] at h
    simpa [zariskiCocycleSubmoduleVec] using h.symm
  have h0 : c 0 = 0 := by
    simpa [zariskiCocycleVec, Fin.sum_univ_four] using hq 0
  have h1 : c 0 * -ζ + c 1 = 0 := by
    simpa [zariskiCocycleVec, Fin.sum_univ_four] using hq 1
  have h2 : c 1 * -ζ + c 2 = 0 := by
    simpa [zariskiCocycleVec, Fin.sum_univ_four] using hq 2
  have h3 : c 2 * -ζ + c 3 = 0 := by
    simpa [zariskiCocycleVec, Fin.sum_univ_four] using hq 3
  have hc0 : c 0 = 0 := h0
  have hc1 : c 1 = 0 := by linear_combination h1 + ζ * hc0
  have hc2 : c 2 = 0 := by linear_combination h2 + ζ * hc1
  have hc3 : c 3 = 0 := by linear_combination h3 + ζ * hc2
  intro r; fin_cases r <;> assumption

/-- Explicit $4$-element $k$-basis of `ParabolicQuotient (zariskiSeedTuple ζ hζ)` given by the
classes of `(1, -ζ, 0, 0, 0, 0)`, `(0, 1, -ζ, 0, 0, 0)`, `(0, 0, 1, -ζ, 0, 0)`, and
`(0, 0, 0, 1, -ζ, 0)`. -/
noncomputable def zariskiQuotientBasis {k : Type*} [Field k] (ζ : k) (hζ : ζ ^ 2 - ζ + 1 = 0) :
    Module.Basis (Fin 4) k (ParabolicQuotient (zariskiSeedTuple ζ hζ)) :=
  basisOfLinearIndependentOfCardEqFinrank
    (zariskiCocycle_quotient_linearIndependent ζ hζ)
    (by rw [Fintype.card_fin, finrank_parabolicQuotient_zariskiSeedTuple ζ hζ])

@[simp]
theorem zariskiQuotientBasis_apply {k : Type*} [Field k] (ζ : k) (hζ : ζ ^ 2 - ζ + 1 = 0)
    (r : Fin 4) :
    zariskiQuotientBasis ζ hζ r = Submodule.Quotient.mk (zariskiCocycleSubmoduleVec ζ hζ r) := by
  rw [zariskiQuotientBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- Explicit coordinate formula for `zariskiQuotientBasis ζ hζ` on any cocycle vector `v`. -/
theorem zariskiQuotientBasis_repr_mk {k : Type*} [Field k] (ζ : k) (hζ : ζ ^ 2 - ζ + 1 = 0)
    (v : parabolicHSubmodule (zariskiSeedTuple ζ hζ)) (r : Fin 4) :
    (zariskiQuotientBasis ζ hζ).repr (Submodule.Quotient.mk v) r =
      (![v.1 0 - v.1 5,
        v.1 1 + ζ * (v.1 0 - v.1 5) - v.1 5,
        v.1 2 + ζ * (v.1 1 + ζ * (v.1 0 - v.1 5) - v.1 5) - v.1 5,
        v.1 3 + ζ * (v.1 2 + ζ * (v.1 1 + ζ * (v.1 0 - v.1 5) - v.1 5) - v.1 5) - v.1 5] :
        Fin 4 → k) r := by
  suffices h : (zariskiQuotientBasis ζ hζ).repr (Submodule.Quotient.mk v) =
      Finsupp.equivFunOnFinite.symm
        ![v.1 0 - v.1 5,
          v.1 1 + ζ * (v.1 0 - v.1 5) - v.1 5,
          v.1 2 + ζ * (v.1 1 + ζ * (v.1 0 - v.1 5) - v.1 5) - v.1 5,
          v.1 3 + ζ * (v.1 2 + ζ * (v.1 1 + ζ * (v.1 0 - v.1 5) - v.1 5) - v.1 5) - v.1 5] from
    DFunLike.congr_fun h r
  apply (zariskiQuotientBasis ζ hζ).repr.symm.injective
  rw [LinearEquiv.symm_apply_apply, Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_fintype _ _ (fun i ↦ zero_smul k ((zariskiQuotientBasis ζ hζ) i))]
  simp only [zariskiQuotientBasis_apply, ← Submodule.Quotient.mk_smul,
    Finsupp.equivFunOnFinite_symm_apply_apply]
  change Submodule.mkQ _ v = ∑ i, Submodule.mkQ _ _
  rw [← map_sum, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
    Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub, mem_parabolicESubmodule]
  refine ⟨v.1 5 * (-ζ), fun q ↦ ?_⟩
  have hcoc : cocycleSum (zariskiSeedTuple ζ hζ) v.1 = 0 := (mem_parabolicHSubmodule.mp v.2).2
  simp only [cocycleSum_def, suffixProd_def, Fin.sum_univ_six, List.ofFn_succ, List.ofFn_zero,
    List.drop, List.prod_cons, List.prod_nil, mul_one, rightAct_mul, rightAct_one,
    rightAct_zariskiSeedTuple] at hcoc
  simp only [Fin.isValue, mul_neg, rightAct_neg, rightAct_zariskiSeedTuple, sub_neg_eq_add,
    Nat.succ_eq_add_one, Nat.reduceAdd, Pi.sub_apply, Fin.sum_univ_four,
    Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases q
  · dsimp [zariskiCocycleSubmoduleVec, zariskiCocycleVec]; linear_combination -v.1 5 * hζ
  · dsimp [zariskiCocycleSubmoduleVec, zariskiCocycleVec]; linear_combination -v.1 5 * hζ
  · dsimp [zariskiCocycleSubmoduleVec, zariskiCocycleVec]; linear_combination -v.1 5 * hζ
  · dsimp [zariskiCocycleSubmoduleVec, zariskiCocycleVec]; linear_combination -v.1 5 * hζ
  · dsimp [zariskiCocycleSubmoduleVec, zariskiCocycleVec]
    have h4 : v.1 4 - (-ζ * (v.1 3 + ζ * (v.1 2 + ζ * (v.1 1 + ζ * (v.1 0 - v.1 5) - v.1 5) -
        v.1 5) - v.1 5) + v.1 5) = 0 := by
      linear_combination ζ ^ 5 * hcoc +
        (v.1 0 * (-ζ ^ 8 - ζ ^ 7 + ζ ^ 5 + ζ ^ 4) +
         v.1 1 * (-ζ ^ 7 - ζ ^ 6 + ζ ^ 4 + ζ ^ 3) +
         v.1 2 * (-ζ ^ 6 - ζ ^ 5 + ζ ^ 3 + ζ ^ 2) +
         v.1 3 * (-ζ ^ 5 - ζ ^ 4 + ζ ^ 2 + ζ) +
         v.1 4 * (-ζ ^ 4 - ζ ^ 3 + ζ + 1) +
         v.1 5 * (-ζ ^ 3 - 2 * ζ ^ 2 - 2 * ζ - 1)) * hζ
    linear_combination -h4 - v.1 5 * hζ
  · dsimp [zariskiCocycleSubmoduleVec, zariskiCocycleVec]; linear_combination -v.1 5 * hζ

end SeedTupleAndBasis

/-! ### 3. Braid Monodromy of the Conic Zariski Curve and `4 × 4` Matrices -/

section BraidMonodromyMatrices

/-- Right-conjugation `y⁻¹ * x * y` of braid words. -/
def zariskiConjBraidWord {r : ℕ} (x y : List (BraidLetter r)) : List (BraidLetter r) :=
  (y.reverse.map fun | .pos i => .neg i | .neg i => .pos i) ++ x ++ y

/-- The $9$ fundamental braid monodromy words for the six-cuspidal Zariski sextic $C$ with cusps
on a conic (`arXiv:2308.02379v1`, Section 5, line 1666). -/
def zariskiConicHalfWords : Fin 9 → List (BraidLetter 6)
  | 0 => [.pos 0, .pos 0, .pos 0]
  | 1 => zariskiConjBraidWord [.pos 0] [.neg 1, .pos 0]
  | 2 => [.pos 2, .pos 2, .pos 2]
  | 3 => zariskiConjBraidWord [.pos 2] [.neg 3, .pos 2]
  | 4 => [.pos 4, .pos 4, .pos 4]
  | 5 => zariskiConjBraidWord [.pos 1] [.pos 2, .pos 2, .pos 0]
  | 6 => zariskiConjBraidWord [.pos 3] [.pos 4, .pos 4, .pos 2]
  | 7 => zariskiConjBraidWord [.pos 2] [.neg 1]
  | 8 => zariskiConjBraidWord [.pos 4] [.neg 3]

/-- Twice the $9$-tuple of braid monodromy words for the Zariski conic sextic $C$. -/
def zariskiConicBraidWords : Fin 18 → List (BraidLetter 6) := fun j ↦
  zariskiConicHalfWords ⟨j.1 % 9, Nat.mod_lt j.1 (by decide)⟩

/-- Evaluated braid monodromy $18$-tuple in `TauCeti.BraidGroup 6` for the Zariski conic sextic
$C$. -/
def zariskiConicBraids : Fin 18 → BraidGroup 6 := fun j ↦
  evalBraidWord (zariskiConicBraidWords j)

private lemma hurwitzRightAction_const_letter {r : ℕ} {G : Type*} [Group G] (a : G)
    (l : BraidLetter r) :
    hurwitzRightAction (fun _ : Fin r ↦ a) (evalBraidLetter l) = fun _ ↦ a := by
  rcases l with i | i
  · ext q; by_cases h1 : q = strand i
    · subst h1; simp
    · by_cases h2 : q = strandSucc i
      · subst h2; simp
      · simp [hurwitzRightAction_sigma_of_ne i _ h1 h2]
  · ext q; by_cases h1 : q = strand i
    · subst h1; simp
    · by_cases h2 : q = strandSucc i
      · subst h2; simp
      · rw [evalBraidLetter_neg, hurwitzRightAction_sigma_inv,
          hurwitzGenFun_of_ne i _ h1 h2]

private lemma hurwitzRightAction_const_word {r : ℕ} {G : Type*} [Group G] (a : G) :
    ∀ w : List (BraidLetter r), hurwitzRightAction (fun _ : Fin r ↦ a) (evalBraidWord w) =
      fun _ ↦ a
  | [] => by simp
  | l :: ls => by
    rw [evalBraidWord_cons, ← hurwitzRightAction_mul, hurwitzRightAction_const_letter,
      hurwitzRightAction_const_word a ls]

/-- Every braid in `zariskiConicBraids` stabilizes `zariskiSeedTuple ζ hζ` under
`hurwitzRightAction`. -/
theorem hurwitzRightAction_zariskiSeedTuple_braids {k : Type*} [CommRing k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) (j : Fin 18) :
    hurwitzRightAction (zariskiSeedTuple ζ hζ) (zariskiConicBraids j) =
      zariskiSeedTuple ζ hζ :=
  hurwitzRightAction_const_word _ _

/-- Radon transform monodromy $18$-tuple `zariskiConicRadonTuple ζ hζ` on
`ParabolicQuotient (zariskiSeedTuple ζ hζ)` for the Zariski conic sextic $C$. -/
def zariskiConicRadonTuple {k : Type*} [CommRing k] (ζ : k) (hζ : ζ ^ 2 - ζ + 1 = 0) :
    Fin 18 →
      (ParabolicQuotient (zariskiSeedTuple ζ hζ) ≃ₗ[k]
        ParabolicQuotient (zariskiSeedTuple ζ hζ))ᵐᵒᵖ :=
  radonMonodromyTuple (zariskiSeedTuple ζ hζ) zariskiConicBraids
    (hurwitzRightAction_zariskiSeedTuple_braids ζ hζ)

/-- Explicit $4 \times 4$ matrices for the nine half-tuple generators of the Zariski conic
monodromy in `zariskiQuotientBasis ζ hζ`. -/
def zariskiConicHalfMat {k : Type*} [Ring k] (ζ : k) : Fin 9 → Matrix (Fin 4) (Fin 4) k
  | 0 => 1
  | 1 => Matrix.of ![![1 - ζ, 1 - ζ, 0, 0], ![-1 + ζ, 0, 0, 0],
      ![1 - ζ, 1, 1, 0], ![0, 0, 0, 1]]
  | 2 => 1
  | 3 => Matrix.of ![![1, 0, 0, 0], ![0, 1, ζ, -1 + ζ],
      ![0, 0, 1 - ζ, 1 - ζ], ![0, 0, -1 + ζ, 0]]
  | 4 => 1
  | 5 => Matrix.of ![![0, -1, -1, 0], ![0, 1, 0, 0],
      ![-ζ, -ζ, 1 - ζ, 0], ![1, 1, 1, 1]]
  | 6 => Matrix.of ![![1, 0, 0, 0], ![-1 + ζ, -1 + ζ, -2 + ζ, -1],
      ![-ζ, 1 - 2 * ζ, 2 - 2 * ζ, 1 - ζ], ![0, 0, 0, 1]]
  | 7 => Matrix.of ![![1, ζ, -1 + ζ, 0], ![0, 1 - ζ, 1 - ζ, 0],
      ![0, -1 + ζ, 0, 0], ![0, 1 - ζ, 1, 1]]
  | 8 => Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0],
      ![-1, -1 - ζ, 1 - 2 * ζ, 1 - ζ], ![1, 1 + ζ, 2 * ζ, ζ]]

/-- Exact $4 \times 4$ matrix `zariskiConicMat ζ j` representing `zariskiConicRadonTuple ζ hζ j`
in `zariskiQuotientBasis ζ hζ` via row-vector multiplication. -/
def zariskiConicMat {k : Type*} [Ring k] (ζ : k) (j : Fin 18) : Matrix (Fin 4) (Fin 4) k :=
  zariskiConicHalfMat ζ ⟨j.1 % 9, Nat.mod_lt j.1 (by decide)⟩

/-- Definitional characterization of `zariskiConicMat`. -/
theorem zariskiConicMat_def {k : Type*} [Ring k] (ζ : k) (j : Fin 18) :
    zariskiConicMat ζ j = zariskiConicHalfMat ζ ⟨j.1 % 9, Nat.mod_lt j.1 (by decide)⟩ := rfl

/-- Entrywise evaluation of `zariskiConicMat`. -/
@[simp]
theorem zariskiConicMat_apply {k : Type*} [Ring k] (ζ : k) (j : Fin 18) (r c : Fin 4) :
    zariskiConicMat ζ j r c =
      zariskiConicHalfMat ζ ⟨j.1 % 9, Nat.mod_lt j.1 (by decide)⟩ r c := rfl

private lemma zariskiSeedTuple_conj {k : Type*} [CommRing k] (ζ : k) (hζ : ζ ^ 2 - ζ + 1 = 0)
    (p q : Fin 6) :
    (zariskiSeedTuple ζ hζ q)⁻¹ * zariskiSeedTuple ζ hζ p * zariskiSeedTuple ζ hζ q =
      zariskiSeedTuple ζ hζ p := by
  change (zariskiSeedTuple ζ hζ p)⁻¹ * zariskiSeedTuple ζ hζ p * zariskiSeedTuple ζ hζ p =
    zariskiSeedTuple ζ hζ p
  rw [inv_mul_cancel, one_mul]

/-- Elementary braid letter action on `Fin 6 → CyclotomicSixInt` for the sixth-root seed tuple. -/
def z6BraidLetterStep : BraidLetter 6 → (Fin 6 → CyclotomicSixInt) →
    (Fin 6 → CyclotomicSixInt)
  | .pos i, v => fun q ↦
      if q = ⟨i.1, by omega⟩ then v ⟨i.1 + 1, by omega⟩
      else if q = ⟨i.1 + 1, by omega⟩ then
        v ⟨i.1, by omega⟩ * CyclotomicSixInt.zeta + v ⟨i.1 + 1, by omega⟩ -
          v ⟨i.1 + 1, by omega⟩ * CyclotomicSixInt.zeta
      else v q
  | .neg i, v => fun q ↦
      if q = ⟨i.1, by omega⟩ then
        (v ⟨i.1 + 1, by omega⟩ - v ⟨i.1, by omega⟩ +
          v ⟨i.1, by omega⟩ * CyclotomicSixInt.zeta) * (1 - CyclotomicSixInt.zeta)
      else if q = ⟨i.1 + 1, by omega⟩ then v ⟨i.1, by omega⟩
      else v q

/-- Definitional characterization of `z6BraidLetterStep`. -/
theorem z6BraidLetterStep_def (l : BraidLetter 6) (v : Fin 6 → CyclotomicSixInt)
    (q : Fin 6) :
    z6BraidLetterStep l v q =
      match l with
      | .pos i =>
        if q = ⟨i.1, by omega⟩ then v ⟨i.1 + 1, by omega⟩
        else if q = ⟨i.1 + 1, by omega⟩ then
          v ⟨i.1, by omega⟩ * CyclotomicSixInt.zeta + v ⟨i.1 + 1, by omega⟩ -
            v ⟨i.1 + 1, by omega⟩ * CyclotomicSixInt.zeta
        else v q
      | .neg i =>
        if q = ⟨i.1, by omega⟩ then
          (v ⟨i.1 + 1, by omega⟩ - v ⟨i.1, by omega⟩ +
            v ⟨i.1, by omega⟩ * CyclotomicSixInt.zeta) * (1 - CyclotomicSixInt.zeta)
        else if q = ⟨i.1 + 1, by omega⟩ then v ⟨i.1, by omega⟩
        else v q := by
  cases l <;> rfl

private lemma z6BraidLetterStep_eq_strand (l : BraidLetter 6) (v : Fin 6 → CyclotomicSixInt)
    (q : Fin 6) :
    z6BraidLetterStep l v q =
      match l with
      | .pos i =>
        if q = strand i then v (strandSucc i)
        else if q = strandSucc i then
          v (strand i) * CyclotomicSixInt.zeta + v (strandSucc i) -
            v (strandSucc i) * CyclotomicSixInt.zeta
        else v q
      | .neg i =>
        if q = strand i then
          (v (strandSucc i) - v (strand i) + v (strand i) * CyclotomicSixInt.zeta) *
            (1 - CyclotomicSixInt.zeta)
        else if q = strandSucc i then v (strand i)
        else v q := by
  rcases l with i | i
  · have hs : strand i = ⟨i.1, by omega⟩ := Fin.ext (val_strand i)
    have hss : strandSucc i = ⟨i.1 + 1, by omega⟩ := Fin.ext (val_strandSucc i)
    simp [z6BraidLetterStep, hs, hss]
  · have hs : strand i = ⟨i.1, by omega⟩ := Fin.ext (val_strand i)
    have hss : strandSucc i = ⟨i.1 + 1, by omega⟩ := Fin.ext (val_strandSucc i)
    simp [z6BraidLetterStep, hs, hss]

private lemma ambientBraidWordMap_z6_eq :
    ∀ (w : List (BraidLetter 6)) (v : Fin 6 → CyclotomicSixInt),
      (ambientBraidWordMap (zariskiSeedTuple CyclotomicSixInt.zeta
        CyclotomicSixInt.zeta_sq_sub_add_one) w v : Fin 6 → CyclotomicSixInt) =
        w.foldl (fun acc l ↦ z6BraidLetterStep l acc) v
  | [], _ => rfl
  | l :: ls, v => by
    simp only [ambientBraidWordMap_cons, LinearMap.comp_apply, List.foldl_cons]
    have hact :
        hurwitzRightAction
            (zariskiSeedTuple CyclotomicSixInt.zeta CyclotomicSixInt.zeta_sq_sub_add_one)
            (evalBraidLetter l) =
          zariskiSeedTuple CyclotomicSixInt.zeta CyclotomicSixInt.zeta_sq_sub_add_one :=
      hurwitzRightAction_const_letter _ l
    have hstep :
        (ambientBraidLetterMap (zariskiSeedTuple CyclotomicSixInt.zeta
          CyclotomicSixInt.zeta_sq_sub_add_one) l v : Fin 6 → CyclotomicSixInt) =
          z6BraidLetterStep l v := by
      refine funext fun q ↦ ?_
      rcases l with i | i
      · by_cases h1 : q = strand i
        · subst h1; simp [z6BraidLetterStep_eq_strand, ambientBraidGenMap_strand]
        · by_cases h2 : q = strandSucc i
          · subst h2
            simp only [ambientBraidLetterMap_pos, ambientBraidGenMap_strandSucc,
              zariskiSeedTuple_conj, rightAct_zariskiSeedTuple, z6BraidLetterStep_eq_strand,
              (strand_ne_strandSucc i).symm, ↓reduceIte]
          · simp [z6BraidLetterStep_eq_strand, h1, h2, ambientBraidGenMap_of_ne _ _ _ h1 h2]
      · by_cases h1 : q = strand i
        · subst h1
          simp only [ambientBraidLetterMap_neg, ambientBraidGenInvMap_strand,
            rightAct_zariskiSeedTuple, rightAct_zariskiSeedTuple_inv,
            z6BraidLetterStep_eq_strand, ↓reduceIte]
        · by_cases h2 : q = strandSucc i
          · subst h2
            simp only [ambientBraidLetterMap_neg, ambientBraidGenInvMap_strandSucc,
              z6BraidLetterStep_eq_strand, (strand_ne_strandSucc i).symm, ↓reduceIte]
          · simp [z6BraidLetterStep_eq_strand, h1, h2,
              ambientBraidGenInvMap_of_ne _ _ _ h1 h2]
    rw [hact, hstep, ambientBraidWordMap_z6_eq ls]

private lemma ambientBraidWordMap_zariski_comm {k : Type*} [CommRing k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) :
    ∀ (w : List (BraidLetter 6)) (v : Fin 6 → CyclotomicSixInt) (q : Fin 6),
      ambientBraidWordMap (zariskiSeedTuple ζ hζ) w
          (fun p ↦ CyclotomicSixInt.evalHom ζ hζ (v p)) q =
        CyclotomicSixInt.evalHom ζ hζ
          (ambientBraidWordMap (zariskiSeedTuple CyclotomicSixInt.zeta
            CyclotomicSixInt.zeta_sq_sub_add_one) w v q)
  | [], _, _ => rfl
  | l :: ls, v, q => by
    simp only [ambientBraidWordMap_cons, LinearMap.comp_apply]
    have hact1 :
        hurwitzRightAction (zariskiSeedTuple ζ hζ) (evalBraidLetter l) =
          zariskiSeedTuple ζ hζ :=
      hurwitzRightAction_const_letter _ l
    have hact2 :
        hurwitzRightAction
            (zariskiSeedTuple CyclotomicSixInt.zeta CyclotomicSixInt.zeta_sq_sub_add_one)
            (evalBraidLetter l) =
          zariskiSeedTuple CyclotomicSixInt.zeta CyclotomicSixInt.zeta_sq_sub_add_one :=
      hurwitzRightAction_const_letter _ l
    have hstep :
        ambientBraidLetterMap (zariskiSeedTuple ζ hζ) l
            (fun p ↦ CyclotomicSixInt.evalHom ζ hζ (v p)) =
          fun p ↦ CyclotomicSixInt.evalHom ζ hζ
            (ambientBraidLetterMap (zariskiSeedTuple CyclotomicSixInt.zeta
              CyclotomicSixInt.zeta_sq_sub_add_one) l v p) := by
      ext p
      rcases l with i | i
      · by_cases h1 : p = strand i
        · subst h1; simp [ambientBraidGenMap_strand]
        · by_cases h2 : p = strandSucc i
          · subst h2
            simp only [ambientBraidLetterMap_pos, ambientBraidGenMap_strandSucc,
              zariskiSeedTuple_conj, rightAct_zariskiSeedTuple, map_add, map_sub,
              map_mul, CyclotomicSixInt.evalHom_zeta]
          · simp [ambientBraidGenMap_of_ne _ _ _ h1 h2]
      · by_cases h1 : p = strand i
        · subst h1
          simp only [ambientBraidLetterMap_neg, ambientBraidGenInvMap_strand,
            rightAct_zariskiSeedTuple_inv, rightAct_zariskiSeedTuple, map_mul, map_add,
            map_sub, map_one, CyclotomicSixInt.evalHom_zeta]
        · by_cases h2 : p = strandSucc i
          · subst h2; simp [ambientBraidGenInvMap_strandSucc]
          · simp [ambientBraidGenInvMap_of_ne _ _ _ h1 h2]
    rw [hact1, hact2, hstep, ambientBraidWordMap_zariski_comm ζ hζ ls _ q]

private lemma re_two : (2 : CyclotomicSixInt).re = 2 := rfl
private lemma im_two : (2 : CyclotomicSixInt).im = 0 := rfl

private lemma finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi]

/-- Specialization of `zariskiConicHalfMat` from `CyclotomicSixInt.zeta` via `evalHom`. -/
theorem zariskiConicHalfMat_evalHom {k : Type*} [CommRing k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) (m : Fin 9) (r c : Fin 4) :
    zariskiConicHalfMat ζ m r c =
      CyclotomicSixInt.evalHom ζ hζ (zariskiConicHalfMat CyclotomicSixInt.zeta m r c) := by
  fin_cases m <;> fin_cases r <;> fin_cases c <;>
    simp [zariskiConicHalfMat, CyclotomicSixInt.zeta, re_two, im_two] <;> ring

private lemma zariskiCocycleVec_evalHom {k : Type*} [CommRing k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) (r : Fin 4) (q : Fin 6) :
    zariskiCocycleVec ζ r q =
      CyclotomicSixInt.evalHom ζ hζ (zariskiCocycleVec CyclotomicSixInt.zeta r q) := by
  fin_cases r <;> fin_cases q <;> simp [zariskiCocycleVec, CyclotomicSixInt.zeta]

private lemma zariskiConicHalfMat_z6_spec (m : Fin 9) (r c : Fin 4) :
    let v' := (zariskiConicHalfWords m).foldl (fun acc l ↦ z6BraidLetterStep l acc)
      (zariskiCocycleVec CyclotomicSixInt.zeta r)
    let c0 := v' 0 - v' 5
    let c1 := v' 1 + CyclotomicSixInt.zeta * c0 - v' 5
    let c2 := v' 2 + CyclotomicSixInt.zeta * c1 - v' 5
    let c3 := v' 3 + CyclotomicSixInt.zeta * c2 - v' 5
    (match c with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3) =
      zariskiConicHalfMat CyclotomicSixInt.zeta m r c := by
  fin_cases m <;> fin_cases r <;> fin_cases c <;> decide

/-- **Matrix representation of `zariskiConicRadonTuple`**: in `zariskiQuotientBasis ζ hζ`, the
right monodromy action of `zariskiConicRadonTuple ζ hζ j` is row-vector multiplication by
`zariskiConicMat ζ j`. -/
theorem zariskiConicRadonTuple_matrix {k : Type*} [Field k] (ζ : k) (hζ : ζ ^ 2 - ζ + 1 = 0)
    (j : Fin 18) (x : ParabolicQuotient (zariskiSeedTuple ζ hζ)) :
    (zariskiQuotientBasis ζ hζ).repr (rightAct (zariskiConicRadonTuple ζ hζ j) x) =
      Matrix.vecMul ((zariskiQuotientBasis ζ hζ).repr x) (zariskiConicMat ζ j) := by
  let b := zariskiQuotientBasis ζ hζ
  have hx : x = ∑ r : Fin 4, b.repr x r • b r := (b.sum_repr x).symm
  conv_lhs => rw [hx]
  change (b.repr (rightActLinear (zariskiConicRadonTuple ζ hζ j)
    (∑ r : Fin 4, b.repr x r • b r)) : Fin 4 → k) = _
  rw [map_sum, map_sum]; ext c
  simp only [map_smul, rightActLinear_apply, finsupp_finset_sum_apply, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun r _ ↦ congrArg (b.repr x r * ·) ?_
  rw [zariskiQuotientBasis_apply, zariskiConicRadonTuple,
    radonMonodromyTuple_apply_mk_of_word _ _ _ j (zariskiConicBraidWords j) rfl,
    zariskiQuotientBasis_repr_mk]
  have hvec :
      ambientBraidWordMap (zariskiSeedTuple ζ hζ) (zariskiConicBraidWords j)
          (zariskiCocycleSubmoduleVec ζ hζ r).1 =
        fun q ↦ CyclotomicSixInt.evalHom ζ hζ
          (ambientBraidWordMap
            (zariskiSeedTuple CyclotomicSixInt.zeta CyclotomicSixInt.zeta_sq_sub_add_one)
            (zariskiConicBraidWords j) (zariskiCocycleVec CyclotomicSixInt.zeta r) q) := by
    ext q
    have h0 : (zariskiCocycleSubmoduleVec ζ hζ r).1 =
        fun p ↦ CyclotomicSixInt.evalHom ζ hζ (zariskiCocycleVec CyclotomicSixInt.zeta r p) :=
      funext (zariskiCocycleVec_evalHom ζ hζ r)
    rw [h0, ambientBraidWordMap_zariski_comm]
  have hvec' : ∀ q,
      ambientBraidWordMap (zariskiSeedTuple ζ hζ) (zariskiConicBraidWords j)
          (zariskiCocycleSubmoduleVec ζ hζ r).1 q =
        CyclotomicSixInt.evalHom ζ hζ
          (ambientBraidWordMap
            (zariskiSeedTuple CyclotomicSixInt.zeta CyclotomicSixInt.zeta_sq_sub_add_one)
            (zariskiConicBraidWords j) (zariskiCocycleVec CyclotomicSixInt.zeta r) q) :=
    fun q ↦ congrFun hvec q
  simp only [hvec', zariskiConicMat_apply]
  rw [zariskiConicHalfMat_evalHom ζ hζ]
  have hspec := zariskiConicHalfMat_z6_spec ⟨j.1 % 9, Nat.mod_lt j.1 (by decide)⟩ r c
  dsimp only [zariskiConicBraidWords] at hspec ⊢
  rw [ambientBraidWordMap_z6_eq, ← hspec]
  fin_cases c
  · change CyclotomicSixInt.evalHom ζ hζ _ - CyclotomicSixInt.evalHom ζ hζ _ =
      CyclotomicSixInt.evalHom ζ hζ (_ - _)
    rw [map_sub]
  · change CyclotomicSixInt.evalHom ζ hζ _ + ζ * (CyclotomicSixInt.evalHom ζ hζ _ -
      CyclotomicSixInt.evalHom ζ hζ _) - CyclotomicSixInt.evalHom ζ hζ _ =
      CyclotomicSixInt.evalHom ζ hζ (_ + CyclotomicSixInt.zeta * (_ - _) - _)
    simp only [map_add, map_sub, map_mul, CyclotomicSixInt.evalHom_zeta]
  · change CyclotomicSixInt.evalHom ζ hζ _ + ζ * (CyclotomicSixInt.evalHom ζ hζ _ +
      ζ * (CyclotomicSixInt.evalHom ζ hζ _ - CyclotomicSixInt.evalHom ζ hζ _) -
      CyclotomicSixInt.evalHom ζ hζ _) - CyclotomicSixInt.evalHom ζ hζ _ =
      CyclotomicSixInt.evalHom ζ hζ (_ + CyclotomicSixInt.zeta * (_ + CyclotomicSixInt.zeta *
        (_ - _) - _) - _)
    simp only [map_add, map_sub, map_mul, CyclotomicSixInt.evalHom_zeta]
  · change CyclotomicSixInt.evalHom ζ hζ _ + ζ * (CyclotomicSixInt.evalHom ζ hζ _ +
      ζ * (CyclotomicSixInt.evalHom ζ hζ _ + ζ * (CyclotomicSixInt.evalHom ζ hζ _ -
        CyclotomicSixInt.evalHom ζ hζ _) - CyclotomicSixInt.evalHom ζ hζ _) -
      CyclotomicSixInt.evalHom ζ hζ _) - CyclotomicSixInt.evalHom ζ hζ _ =
      CyclotomicSixInt.evalHom ζ hζ (_ + CyclotomicSixInt.zeta * (_ + CyclotomicSixInt.zeta *
        (_ + CyclotomicSixInt.zeta * (_ - _) - _) - _) - _)
    simp only [map_add, map_sub, map_mul, CyclotomicSixInt.evalHom_zeta]

end BraidMonodromyMatrices

/-! ### 4. `3 ⊕ 1` Splitting, Failure of Property `P`, and Irreducibility -/

section SplittingAndIrreducibility

/-- Invariant row coordinate vector `(1 - ζ, 1 - ζ, 1, 1)` spanning the `1`-dimensional trivial
summand in `zariskiQuotientBasis ζ hζ`. -/
def zariskiTrivRowCoord {k : Type*} [Ring k] (ζ : k) : Fin 4 → k := ![1 - ζ, 1 - ζ, 1, 1]

/-- Invariant column coordinate vector `(1, ζ - 1, -ζ, 1)` cutting out the `3`-dimensional
irreducible summand in `zariskiQuotientBasis ζ hζ`. -/
def zariskiIrrColCoord {k : Type*} [Ring k] (ζ : k) : Fin 4 → k := ![1, ζ - 1, -ζ, 1]

private lemma zariskiTrivRowCoord_z6_vecMul (m : Fin 9) :
    Matrix.vecMul (zariskiTrivRowCoord CyclotomicSixInt.zeta)
      (zariskiConicHalfMat CyclotomicSixInt.zeta m) =
      zariskiTrivRowCoord CyclotomicSixInt.zeta := by revert m; decide

private lemma zariskiIrrColCoord_z6_mulVec (m : Fin 9) :
    Matrix.mulVec (zariskiConicHalfMat CyclotomicSixInt.zeta m)
      (zariskiIrrColCoord CyclotomicSixInt.zeta) =
      zariskiIrrColCoord CyclotomicSixInt.zeta := by revert m; decide

private lemma zariskiConicHalfMat_z6_cube (m : Fin 9) :
    zariskiConicHalfMat CyclotomicSixInt.zeta m *
      (zariskiConicHalfMat CyclotomicSixInt.zeta m *
        zariskiConicHalfMat CyclotomicSixInt.zeta m) = 1 := by revert m; decide

private lemma zariskiTrivRowCoord_evalHom {k : Type*} [CommRing k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) (r : Fin 4) :
    zariskiTrivRowCoord ζ r =
      CyclotomicSixInt.evalHom ζ hζ (zariskiTrivRowCoord CyclotomicSixInt.zeta r) := by
  fin_cases r <;> simp [zariskiTrivRowCoord, CyclotomicSixInt.zeta, sub_eq_add_neg]

private lemma zariskiIrrColCoord_evalHom {k : Type*} [CommRing k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) (r : Fin 4) :
    zariskiIrrColCoord ζ r =
      CyclotomicSixInt.evalHom ζ hζ (zariskiIrrColCoord CyclotomicSixInt.zeta r) := by
  fin_cases r <;> simp [zariskiIrrColCoord, CyclotomicSixInt.zeta, sub_eq_add_neg]; ring

private lemma zariskiTrivRowCoord_vecMul {k : Type*} [CommRing k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) (j : Fin 18) :
    Matrix.vecMul (zariskiTrivRowCoord ζ) (zariskiConicMat ζ j) = zariskiTrivRowCoord ζ := by
  let m : Fin 9 := ⟨j.1 % 9, Nat.mod_lt j.1 (by decide)⟩
  change Matrix.vecMul (zariskiTrivRowCoord ζ) (zariskiConicHalfMat ζ m) = zariskiTrivRowCoord ζ
  ext c
  have h0 := congrArg (CyclotomicSixInt.evalHom ζ hζ)
    (congrFun (zariskiTrivRowCoord_z6_vecMul m) c)
  simpa only [Matrix.vecMul, dotProduct, map_sum, map_mul, zariskiTrivRowCoord_evalHom ζ hζ,
    zariskiConicHalfMat_evalHom ζ hζ] using h0

private lemma zariskiIrrColCoord_mulVec {k : Type*} [CommRing k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) (j : Fin 18) :
    Matrix.mulVec (zariskiConicMat ζ j) (zariskiIrrColCoord ζ) = zariskiIrrColCoord ζ := by
  let m : Fin 9 := ⟨j.1 % 9, Nat.mod_lt j.1 (by decide)⟩
  change Matrix.mulVec (zariskiConicHalfMat ζ m) (zariskiIrrColCoord ζ) = zariskiIrrColCoord ζ
  ext r
  have h0 := congrArg (CyclotomicSixInt.evalHom ζ hζ)
    (congrFun (zariskiIrrColCoord_z6_mulVec m) r)
  simpa only [Matrix.mulVec, dotProduct, map_sum, map_mul, zariskiIrrColCoord_evalHom ζ hζ,
    zariskiConicHalfMat_evalHom ζ hζ] using h0

/-- Every generator matrix `zariskiConicMat ζ j` has order dividing `3`. -/
theorem zariskiConicMat_cube {k : Type*} [CommRing k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) (j : Fin 18) :
    zariskiConicMat ζ j * (zariskiConicMat ζ j * zariskiConicMat ζ j) = 1 := by
  let m : Fin 9 := ⟨j.1 % 9, Nat.mod_lt j.1 (by decide)⟩
  change zariskiConicHalfMat ζ m * (zariskiConicHalfMat ζ m * zariskiConicHalfMat ζ m) = 1
  ext r c
  have h0 := congrArg (CyclotomicSixInt.evalHom ζ hζ)
    (congrFun (congrFun (zariskiConicHalfMat_z6_cube m) r) c)
  simpa only [Matrix.mul_apply, Matrix.one_apply, apply_ite (CyclotomicSixInt.evalHom ζ hζ),
    map_sum, map_mul, map_one, map_zero, zariskiConicHalfMat_evalHom ζ hζ] using h0

private lemma dotProduct_zariskiTriv_zariskiIrr {k : Type*} [CommRing k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) :
    dotProduct (zariskiTrivRowCoord ζ) (zariskiIrrColCoord ζ) = 2 - ζ := by
  simp [dotProduct, Fin.sum_univ_four, zariskiTrivRowCoord, zariskiIrrColCoord]
  linear_combination -hζ

/-- Generator vector of the $1$-dimensional trivial direct summand `zariskiTrivSummand ζ hζ`. -/
noncomputable def zariskiTrivVec {k : Type*} [Field k] (ζ : k) (hζ : ζ ^ 2 - ζ + 1 = 0) :
    ParabolicQuotient (zariskiSeedTuple ζ hζ) :=
  (zariskiQuotientBasis ζ hζ).repr.symm (Finsupp.equivFunOnFinite.symm (zariskiTrivRowCoord ζ))

/-- The $1$-dimensional trivial direct summand $V_{\mathrm{triv}} \subset W_g$ of the Radon
transform stalk (`Remark 5.4(1)`). -/
noncomputable def zariskiTrivSummand {k : Type*} [Field k] (ζ : k) (hζ : ζ ^ 2 - ζ + 1 = 0) :
    Submodule k (ParabolicQuotient (zariskiSeedTuple ζ hζ)) :=
  Submodule.span k {zariskiTrivVec ζ hζ}

/-- Linear functional cutting out the $3$-dimensional direct summand `zariskiIrrSummand ζ hζ`. -/
noncomputable def zariskiIrrFunctional {k : Type*} [Field k] (ζ : k) (hζ : ζ ^ 2 - ζ + 1 = 0) :
    ParabolicQuotient (zariskiSeedTuple ζ hζ) →ₗ[k] k where
  toFun x := dotProduct ((zariskiQuotientBasis ζ hζ).repr x) (zariskiIrrColCoord ζ)
  map_add' x y := by simp [add_dotProduct]
  map_smul' c x := by simp [smul_dotProduct]

/-- The $3$-dimensional direct summand $V_{\mathrm{irr}} \subset W_g$ of the Radon transform
stalk (`Theorem 5.3` & `Remark 5.4(1)`). -/
noncomputable def zariskiIrrSummand {k : Type*} [Field k] (ζ : k) (hζ : ζ ^ 2 - ζ + 1 = 0) :
    Submodule k (ParabolicQuotient (zariskiSeedTuple ζ hζ)) :=
  LinearMap.ker (zariskiIrrFunctional ζ hζ)

/-- Every generator `zariskiConicRadonTuple ζ hζ j` fixes `zariskiTrivVec ζ hζ`. -/
theorem rightAct_zariskiTrivVec {k : Type*} [Field k] (ζ : k) (hζ : ζ ^ 2 - ζ + 1 = 0)
    (j : Fin 18) :
    rightAct (zariskiConicRadonTuple ζ hζ j) (zariskiTrivVec ζ hζ) = zariskiTrivVec ζ hζ := by
  apply (zariskiQuotientBasis ζ hζ).repr.injective; ext c
  rw [zariskiConicRadonTuple_matrix]
  simp [zariskiTrivVec, zariskiTrivRowCoord_vecMul ζ hζ j]

/-- `zariskiTrivSummand ζ hζ` is invariant under `zariskiConicRadonTuple ζ hζ j`. -/
theorem rightAct_mem_zariskiTrivSummand {k : Type*} [Field k] (ζ : k) (hζ : ζ ^ 2 - ζ + 1 = 0)
    (j : Fin 18) {x : ParabolicQuotient (zariskiSeedTuple ζ hζ)}
    (hx : x ∈ zariskiTrivSummand ζ hζ) :
    rightAct (zariskiConicRadonTuple ζ hζ j) x ∈ zariskiTrivSummand ζ hζ := by
  rw [zariskiTrivSummand, Submodule.mem_span_singleton] at hx ⊢
  rcases hx with ⟨c, rfl⟩; exact ⟨c, by rw [rightAct_smul, rightAct_zariskiTrivVec]⟩

/-- `zariskiIrrSummand ζ hζ` is invariant under `zariskiConicRadonTuple ζ hζ j`. -/
theorem rightAct_mem_zariskiIrrSummand {k : Type*} [Field k] (ζ : k) (hζ : ζ ^ 2 - ζ + 1 = 0)
    (j : Fin 18) {x : ParabolicQuotient (zariskiSeedTuple ζ hζ)}
    (hx : x ∈ zariskiIrrSummand ζ hζ) :
    rightAct (zariskiConicRadonTuple ζ hζ j) x ∈ zariskiIrrSummand ζ hζ := by
  rw [zariskiIrrSummand, LinearMap.mem_ker] at hx ⊢
  change dotProduct ((zariskiQuotientBasis ζ hζ).repr
    (rightAct (zariskiConicRadonTuple ζ hζ j) x)) (zariskiIrrColCoord ζ) = 0
  rw [zariskiConicRadonTuple_matrix, ← Matrix.dotProduct_mulVec, zariskiIrrColCoord_mulVec ζ hζ j]
  exact hx

/-- `zariskiTrivVec ζ hζ` is nonzero. -/
theorem zariskiTrivVec_ne_zero {k : Type*} [Field k] (ζ : k) (hζ : ζ ^ 2 - ζ + 1 = 0) :
    zariskiTrivVec ζ hζ ≠ 0 := by
  intro h
  have h2 := congrArg (fun x ↦ (zariskiQuotientBasis ζ hζ).repr x 2) h
  simp [zariskiTrivVec, zariskiTrivRowCoord] at h2

/-- `zariskiTrivSummand ζ hζ` has dimension `1`. -/
theorem finrank_zariskiTrivSummand {k : Type*} [Field k] (ζ : k) (hζ : ζ ^ 2 - ζ + 1 = 0) :
    Module.finrank k (zariskiTrivSummand ζ hζ) = 1 :=
  finrank_span_singleton (zariskiTrivVec_ne_zero ζ hζ)

/-- **Remark 5.4(1)**: because `zariskiTrivSummand` is a nontrivial proper invariant subspace of
dimension `1`, the Radon monodromy tuple `zariskiConicRadonTuple ζ hζ` is not simple
(corresponding to the failure of property `P` for $\mathcal{L}$). -/
theorem not_isSimpleTuple_zariskiConicRadonTuple {k : Type*} [Field k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) : ¬ IsSimpleTuple (zariskiConicRadonTuple ζ hζ) := by
  rintro ⟨_, hsimple⟩
  rcases hsimple (zariskiTrivSummand ζ hζ)
    (fun j _ hx ↦ rightAct_mem_zariskiTrivSummand ζ hζ j hx) with hbot | htop
  · have hdim := congrArg (fun S : Submodule k _ ↦ Module.finrank k S) hbot
    rw [finrank_zariskiTrivSummand, finrank_bot] at hdim; omega
  · have hdim := congrArg (fun S : Submodule k _ ↦ Module.finrank k S) htop
    rw [finrank_zariskiTrivSummand, finrank_top,
      finrank_parabolicQuotient_zariskiSeedTuple ζ hζ] at hdim; omega

private lemma two_sub_zeta_ne_zero {k : Type*} [Field k] [NeZero (3 : k)] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) : 2 - ζ ≠ 0 := fun h0 ↦
  NeZero.ne (3 : k) (by calc (3 : k) = (2 - ζ) * (1 + ζ) := (two_sub_zeta_mul_one_add hζ).symm
    _ = 0 := by rw [h0, zero_mul])

/-- When `NeZero (3 : k)`, `zariskiTrivSummand ζ hζ` and `zariskiIrrSummand ζ hζ` intersect
trivially (`⊥`). -/
theorem zariskiConic_summands_inf_eq_bot {k : Type*} [Field k] [NeZero (3 : k)] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) : zariskiTrivSummand ζ hζ ⊓ zariskiIrrSummand ζ hζ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx
  rcases Submodule.mem_inf.mp hx with ⟨htriv, hirr⟩
  rw [zariskiTrivSummand, Submodule.mem_span_singleton] at htriv; rcases htriv with ⟨c, rfl⟩
  rw [zariskiIrrSummand, LinearMap.mem_ker, map_smul, smul_eq_mul] at hirr
  have hval : zariskiIrrFunctional ζ hζ (zariskiTrivVec ζ hζ) = 2 - ζ := by
    simp [zariskiIrrFunctional, zariskiTrivVec, dotProduct_zariskiTriv_zariskiIrr ζ hζ]
  rw [hval] at hirr; simp [(mul_eq_zero.mp hirr).resolve_right (two_sub_zeta_ne_zero ζ hζ)]

/-- When `NeZero (3 : k)`, `zariskiTrivSummand ζ hζ` and `zariskiIrrSummand ζ hζ` span the whole
4-dimensional Radon stalk (`⊤`). -/
theorem zariskiConic_summands_sup_eq_top {k : Type*} [Field k] [NeZero (3 : k)] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) : zariskiTrivSummand ζ hζ ⊔ zariskiIrrSummand ζ hζ = ⊤ := by
  rw [Submodule.eq_top_iff']; intro x
  let α : k := zariskiIrrFunctional ζ hζ x * (2 - ζ)⁻¹
  rw [show x = α • zariskiTrivVec ζ hζ + (x - α • zariskiTrivVec ζ hζ) by abel]
  refine Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨α, rfl⟩) ?_
  rw [zariskiIrrSummand, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul]
  have hval : zariskiIrrFunctional ζ hζ (zariskiTrivVec ζ hζ) = 2 - ζ := by
    simp [zariskiIrrFunctional, zariskiTrivVec, dotProduct_zariskiTriv_zariskiIrr ζ hζ]
  rw [hval]; dsimp only [α]
  rw [mul_assoc, inv_mul_cancel₀ (two_sub_zeta_ne_zero ζ hζ), mul_one, sub_self]

/-- When `NeZero (3 : k)`, `zariskiIrrSummand ζ hζ` has dimension `3`. -/
theorem finrank_zariskiIrrSummand {k : Type*} [Field k] [NeZero (3 : k)] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) : Module.finrank k (zariskiIrrSummand ζ hζ) = 3 := by
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq
    (zariskiTrivSummand ζ hζ) (zariskiIrrSummand ζ hζ)
  rw [zariskiConic_summands_sup_eq_top ζ hζ, zariskiConic_summands_inf_eq_bot ζ hζ,
    finrank_top, finrank_bot, finrank_zariskiTrivSummand ζ hζ,
    finrank_parabolicQuotient_zariskiSeedTuple ζ hζ] at hmod
  omega

/-- Induced $3 \times 3$ matrices describing the right action of the nine half-tuple generators on
`zariskiIrrSummand ζ hζ` in the basis `u_0 = (1 - ζ, 1, 0, 0)`, `u_1 = (ζ, 0, 1, 0)`,
`u_2 = (-1, 0, 0, 1)`. -/
def zariskiIrrHalfMat {k : Type*} [Ring k] (ζ : k) : Fin 9 → Matrix (Fin 3) (Fin 3) k
  | 0 => 1
  | 1 => Matrix.of ![![-ζ, 0, 0], ![2, 1, 0], ![-1 + ζ, 0, 1]]
  | 2 => 1
  | 3 => Matrix.of ![![1, ζ, -1 + ζ], ![0, 1 - ζ, 1 - ζ], ![0, -1 + ζ, 0]]
  | 4 => 1
  | 5 => Matrix.of ![![ζ, -1 + ζ, 0], ![-2 * ζ, 1 - 2 * ζ, 0], ![2, 2, 1]]
  | 6 => Matrix.of ![![-1 + ζ, -2 + ζ, -1], ![1 - 2 * ζ, 2 - 2 * ζ, 1 - ζ], ![0, 0, 1]]
  | 7 => Matrix.of ![![2 - ζ, 1, 0], ![-2 + 2 * ζ, -1, 0], ![1 - 2 * ζ, 2 - ζ, 1]]
  | 8 => Matrix.of ![![1, 0, 0], ![-1 - ζ, 1 - 2 * ζ, 1 - ζ], ![1 + ζ, 2 * ζ, ζ]]

/-- Coordinates of the three basis vectors of `zariskiIrrSummand ζ hζ` in `zariskiQuotientBasis`. -/
def zariskiIrrBasisCoord {k : Type*} [Ring k] (ζ : k) : Fin 3 → Fin 4 → k
  | 0 => ![1 - ζ, 1, 0, 0]
  | 1 => ![ζ, 0, 1, 0]
  | 2 => ![-1, 0, 0, 1]

/-- Basis vectors `(1 - ζ, 1, 0, 0)`, `(ζ, 0, 1, 0)`, and `(-1, 0, 0, 1)` of `zariskiIrrSummand`
expressed in `zariskiQuotientBasis ζ hζ`. -/
noncomputable def zariskiIrrBasisVec {k : Type*} [Field k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) (r : Fin 3) : zariskiIrrSummand ζ hζ :=
  ⟨(zariskiQuotientBasis ζ hζ).repr.symm
      (Finsupp.equivFunOnFinite.symm (zariskiIrrBasisCoord ζ r)), by
    rw [zariskiIrrSummand, LinearMap.mem_ker]
    change dotProduct ((zariskiQuotientBasis ζ hζ).repr _) (zariskiIrrColCoord ζ) = 0
    rw [LinearEquiv.apply_symm_apply]
    fin_cases r <;>
      simp [dotProduct, Fin.sum_univ_four, zariskiIrrBasisCoord, zariskiIrrColCoord]⟩

/-- Definitional characterization of `zariskiIrrBasisVec`. -/
theorem zariskiIrrBasisVec_def {k : Type*} [Field k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) (r : Fin 3) :
    (zariskiIrrBasisVec ζ hζ r).1 =
      (zariskiQuotientBasis ζ hζ).repr.symm
        (Finsupp.equivFunOnFinite.symm (zariskiIrrBasisCoord ζ r)) := rfl

/-- Explicit $3$-element basis of `zariskiIrrSummand ζ hζ` given by `(1 - ζ, 1, 0, 0)`,
`(ζ, 0, 1, 0)`, and `(-1, 0, 0, 1)` in `zariskiQuotientBasis ζ hζ`. -/
noncomputable def zariskiIrrBasis {k : Type*} [Field k] [NeZero (3 : k)] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) : Module.Basis (Fin 3) k (zariskiIrrSummand ζ hζ) :=
  have hli : LinearIndependent k (zariskiIrrBasisVec ζ hζ) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hval := congrArg (fun z : zariskiIrrSummand ζ hζ ↦
      (zariskiQuotientBasis ζ hζ).repr z.1) hc
    simp only [Fin.sum_univ_three, Submodule.coe_add, Submodule.coe_smul, map_add, map_smul,
      zariskiIrrBasisVec, LinearEquiv.apply_symm_apply] at hval
    have h1 := congrArg (fun f : Fin 4 →₀ k ↦ f 1) hval
    have h2 := congrArg (fun f : Fin 4 →₀ k ↦ f 2) hval
    have h3 := congrArg (fun f : Fin 4 →₀ k ↦ f 3) hval
    simp only [Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h1 h2 h3
    have hc0 : c 0 = 0 := by simpa [zariskiIrrBasisCoord] using h1
    have hc1 : c 1 = 0 := by simpa [zariskiIrrBasisCoord] using h2
    have hc2 : c 2 = 0 := by simpa [zariskiIrrBasisCoord] using h3
    intro r; fin_cases r <;> assumption
  let instFree : Module.Free k (zariskiIrrSummand ζ hζ) :=
    Module.Free.of_divisionRing k (zariskiIrrSummand ζ hζ)
  basisOfLinearIndependentOfCardEqFinrank hli
    (by rw [Fintype.card_fin, finrank_zariskiIrrSummand ζ hζ])

private lemma zariskiIrrBasis_val {k : Type*} [Field k] [NeZero (3 : k)] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) (r : Fin 3) :
    (zariskiIrrBasis ζ hζ r).1 =
      (zariskiQuotientBasis ζ hζ).repr.symm
        (Finsupp.equivFunOnFinite.symm (zariskiIrrBasisCoord ζ r)) := by
  rw [zariskiIrrBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  rfl

private lemma zariskiIrrBasis_repr_apply {k : Type*} [Field k] [NeZero (3 : k)] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) (w : zariskiIrrSummand ζ hζ) (c : Fin 3) :
    (zariskiIrrBasis ζ hζ).repr w c =
      (zariskiQuotientBasis ζ hζ).repr w.1 ⟨c.1 + 1, by omega⟩ := by
  let b := zariskiIrrBasis ζ hζ
  have hw : w = ∑ p : Fin 3, b.repr w p • b p := (b.sum_repr w).symm
  have h1 := congrArg (fun z : zariskiIrrSummand ζ hζ ↦
    (zariskiQuotientBasis ζ hζ).repr z.1 ⟨c.1 + 1, by omega⟩) hw
  simp only [b, Fin.sum_univ_three, Submodule.coe_add, Submodule.coe_smul, map_add, map_smul,
    zariskiIrrBasis_val, LinearEquiv.apply_symm_apply, Finsupp.add_apply,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finsupp.equivFunOnFinite_symm_apply_apply] at h1
  fin_cases c <;> simpa [zariskiIrrBasisCoord] using h1.symm

private lemma zariskiConicRadonTuple_cube {k : Type*} [Field k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) (j : Fin 18) : (zariskiConicRadonTuple ζ hζ j) ^ 3 = 1 := by
  apply MulOpposite.unop_injective
  refine LinearEquiv.ext fun x ↦ (zariskiQuotientBasis ζ hζ).repr.injective (Finsupp.ext fun c ↦ ?_)
  have hx1 := zariskiConicRadonTuple_matrix ζ hζ j x
  have hx2 := zariskiConicRadonTuple_matrix ζ hζ j
    (rightAct (zariskiConicRadonTuple ζ hζ j) x)
  have hx3 := zariskiConicRadonTuple_matrix ζ hζ j
    (rightAct (zariskiConicRadonTuple ζ hζ j) (rightAct (zariskiConicRadonTuple ζ hζ j) x))
  simp only [pow_succ, pow_zero, one_mul, MulOpposite.unop_mul, mul_apply_eq_comp,
    MulOpposite.unop_one]
  change (zariskiQuotientBasis ζ hζ).repr
    (rightAct (zariskiConicRadonTuple ζ hζ j)
      (rightAct (zariskiConicRadonTuple ζ hζ j)
        (rightAct (zariskiConicRadonTuple ζ hζ j) x))) c =
    (zariskiQuotientBasis ζ hζ).repr x c
  rw [congrFun hx3 c, hx2, hx1, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
    zariskiConicMat_cube ζ hζ j, Matrix.vecMul_one]

/-- Restricted Radon monodromy $18$-tuple acting on the $3$-dimensional invariant summand
`zariskiIrrSummand ζ hζ`. -/
noncomputable def zariskiConicIrrTuple {k : Type*} [Field k] (ζ : k) (hζ : ζ ^ 2 - ζ + 1 = 0) :
    Fin 18 → (zariskiIrrSummand ζ hζ ≃ₗ[k] zariskiIrrSummand ζ hζ)ᵐᵒᵖ := fun j ↦
  MulOpposite.op
    { toFun := fun u ↦ ⟨rightAct (zariskiConicRadonTuple ζ hζ j) u.1,
        rightAct_mem_zariskiIrrSummand ζ hζ j u.2⟩
      map_add' := fun u v ↦ Subtype.ext (rightAct_add _ u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (rightAct_smul _ c u.1)
      invFun := fun u ↦ ⟨rightAct (zariskiConicRadonTuple ζ hζ j)
        (rightAct (zariskiConicRadonTuple ζ hζ j) u.1),
        rightAct_mem_zariskiIrrSummand ζ hζ j (rightAct_mem_zariskiIrrSummand ζ hζ j u.2)⟩
      left_inv := fun u ↦ Subtype.ext <| by
        have h3 := congrArg (fun g ↦ rightAct g u.1) (zariskiConicRadonTuple_cube ζ hζ j)
        simpa [pow_succ, pow_zero, one_mul, rightAct_mul] using h3
      right_inv := fun u ↦ Subtype.ext <| by
        have h3 := congrArg (fun g ↦ rightAct g u.1) (zariskiConicRadonTuple_cube ζ hζ j)
        simpa [pow_succ, pow_zero, one_mul, rightAct_mul] using h3 }

private lemma zariskiIrrHalfMat_z6_intertwine (m : Fin 9) (r : Fin 3) (c : Fin 4) :
    Matrix.vecMul (zariskiIrrBasisCoord CyclotomicSixInt.zeta r)
      (zariskiConicHalfMat CyclotomicSixInt.zeta m) c =
      Matrix.vecMul (zariskiIrrHalfMat CyclotomicSixInt.zeta m r)
        (Matrix.of (zariskiIrrBasisCoord CyclotomicSixInt.zeta)) c := by revert m r c; decide

private lemma zariskiIrrHalfMat_evalHom {k : Type*} [CommRing k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) (m : Fin 9) (r c : Fin 3) :
    zariskiIrrHalfMat ζ m r c =
      CyclotomicSixInt.evalHom ζ hζ (zariskiIrrHalfMat CyclotomicSixInt.zeta m r c) := by
  fin_cases m <;> fin_cases r <;> fin_cases c <;>
    simp [zariskiIrrHalfMat, CyclotomicSixInt.zeta, re_two, im_two] <;> ring

private lemma zariskiConicIrrTuple_matrix {k : Type*} [Field k] [NeZero (3 : k)] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) (j : Fin 18) (u : zariskiIrrSummand ζ hζ) :
    (zariskiIrrBasis ζ hζ).repr (rightAct (zariskiConicIrrTuple ζ hζ j) u) =
      Matrix.vecMul ((zariskiIrrBasis ζ hζ).repr u)
        (zariskiIrrHalfMat ζ ⟨j.1 % 9, Nat.mod_lt j.1 (by decide)⟩) := by
  let b := zariskiIrrBasis ζ hζ
  let m : Fin 9 := ⟨j.1 % 9, Nat.mod_lt j.1 (by decide)⟩
  have hu : u = ∑ r : Fin 3, b.repr u r • b r := (b.sum_repr u).symm
  conv_lhs => rw [hu]
  change (b.repr (rightActLinear (zariskiConicIrrTuple ζ hζ j)
    (∑ r : Fin 3, b.repr u r • b r)) : Fin 3 → k) =
    Matrix.vecMul (b.repr u) (zariskiIrrHalfMat ζ m)
  rw [map_sum, map_sum]; ext c
  simp only [map_smul, rightActLinear_apply, finsupp_finset_sum_apply, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun r _ ↦ congrArg (b.repr u r * ·) ?_
  rw [zariskiIrrBasis_repr_apply]
  have hval : (rightAct (zariskiConicIrrTuple ζ hζ j) (b r)).1 =
      rightAct (zariskiConicRadonTuple ζ hζ j) (b r).1 := rfl
  rw [hval, zariskiConicRadonTuple_matrix]
  have hbr : (zariskiQuotientBasis ζ hζ).repr (b r).1 =
      Finsupp.equivFunOnFinite.symm (zariskiIrrBasisCoord ζ r) := by
    rw [zariskiIrrBasis_val, LinearEquiv.apply_symm_apply]
  rw [hbr]
  have h0 := congrArg (CyclotomicSixInt.evalHom ζ hζ)
    (zariskiIrrHalfMat_z6_intertwine m r ⟨c.1 + 1, by omega⟩)
  simp only [Matrix.vecMul, dotProduct] at h0
  have hcoord : ∀ p q, zariskiIrrBasisCoord ζ p q =
      CyclotomicSixInt.evalHom ζ hζ (zariskiIrrBasisCoord CyclotomicSixInt.zeta p q) := by
    intro p q; fin_cases p <;> fin_cases q <;>
      simp [zariskiIrrBasisCoord, CyclotomicSixInt.zeta, sub_eq_add_neg]
  simp only [Matrix.vecMul, dotProduct, Finsupp.equivFunOnFinite_symm_apply_apply,
    zariskiConicMat_apply, zariskiConicHalfMat_evalHom ζ hζ, hcoord, ← map_mul, ← map_sum]
  rw [h0]
  fin_cases c <;>
    simp [Fin.sum_univ_three, zariskiIrrBasisCoord, zariskiIrrHalfMat_evalHom ζ hζ]

/-- **Theorem 5.3 (irreducibility on the 3-dimensional direct summand)**: whenever `NeZero (3 : k)`,
the Radon monodromy tuple acts irreducibly (`IsSimpleTuple`) on the $3$-dimensional summand
`zariskiIrrSummand ζ hζ`. -/
theorem zariskiConic_irrSummand_irreducible {k : Type*} [Field k] [NeZero (3 : k)] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) : IsSimpleTuple (zariskiConicIrrTuple ζ hζ) := by
  let b := zariskiIrrBasis ζ hζ
  have hdim : Module.finrank k (zariskiIrrSummand ζ hζ) = 3 := finrank_zariskiIrrSummand ζ hζ
  have hnt : Nontrivial (zariskiIrrSummand ζ hζ) :=
    Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank k (zariskiIrrSummand ζ hζ))
  refine ⟨hnt, fun U hU ↦ ?_⟩
  by_cases hbot : U = ⊥
  · exact Or.inl hbot
  · right; rw [Submodule.eq_top_iff']
    obtain ⟨w, hwU, hw0⟩ := (Submodule.ne_bot_iff U).mp hbot
    let mkVec : (Fin 3 → k) → zariskiIrrSummand ζ hζ :=
      fun c ↦ b.repr.symm (Finsupp.equivFunOnFinite.symm c)
    let D (m : Fin 9) (v : zariskiIrrSummand ζ hζ) : zariskiIrrSummand ζ hζ :=
      mkVec (Matrix.vecMul (b.repr v) (zariskiIrrHalfMat ζ m) - b.repr v)
    have hD_repr : ∀ (m : Fin 9) (v : zariskiIrrSummand ζ hζ) (d : Fin 3),
        b.repr (D m v) d =
          ∑ r : Fin 3, b.repr v r * zariskiIrrHalfMat ζ m r d - b.repr v d := by
      intro m v d
      simp only [D, mkVec, LinearEquiv.apply_symm_apply]
      rfl
    have diff_mem : ∀ (m : Fin 9) (v : zariskiIrrSummand ζ hζ), v ∈ U → D m v ∈ U := by
      intro m v hv
      have hact := hU ⟨m.1, by omega⟩ v hv
      have hmat := zariskiConicIrrTuple_matrix ζ hζ ⟨m.1, by omega⟩ v
      have hfin : (⟨(⟨m.1, by omega⟩ : Fin 18).1 % 9,
          Nat.mod_lt _ (by decide)⟩ : Fin 9) = m := Fin.ext (Nat.mod_eq_of_lt m.2)
      rw [hfin] at hmat
      have heq : D m v = rightAct (zariskiConicIrrTuple ζ hζ ⟨m.1, by omega⟩) v - v := by
        apply b.repr.injective; ext d
        rw [hD_repr, map_sub, Finsupp.coe_sub, Pi.sub_apply, hmat]
        simp only [Matrix.vecMul, dotProduct]
        rfl
      rw [heq]; exact U.sub_mem hact hv
    have step1 : ∀ v : zariskiIrrSummand ζ hζ, v ∈ U →
        ((-1 - ζ) * b.repr v 0 + 2 * b.repr v 1 + (-1 + ζ) * b.repr v 2) • b 0 ∈ U := by
      intro v hv
      have heq : ((-1 - ζ) * b.repr v 0 + 2 * b.repr v 1 + (-1 + ζ) * b.repr v 2) • b 0 =
          D 1 v := by
        apply b.repr.injective; ext d
        rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self_apply,
          hD_repr, Fin.sum_univ_three]
        fin_cases d <;> simp [zariskiIrrHalfMat]; ring
      rw [heq]; exact diff_mem 1 v hv
    have step5 : ∀ v : zariskiIrrSummand ζ hζ, v ∈ U →
        ((1 - ζ) * ((-1 + ζ) * b.repr v 0 - 2 * ζ * b.repr v 1 + 2 * b.repr v 2)) • b 0 ∈ U := by
      intro v hv; have hs := step1 _ (diff_mem 5 v hv)
      have hcoeff : (-1 - ζ) * b.repr (D 5 v) 0 + 2 * b.repr (D 5 v) 1 +
          (-1 + ζ) * b.repr (D 5 v) 2 =
          (1 - ζ) * ((-1 + ζ) * b.repr v 0 - 2 * ζ * b.repr v 1 + 2 * b.repr v 2) := by
        simp only [hD_repr, Fin.sum_univ_three]
        simp [zariskiIrrHalfMat]
        ring
      rwa [hcoeff] at hs
    have step8 : ∀ v : zariskiIrrSummand ζ hζ, v ∈ U →
        (-(b.repr v 2 - b.repr v 1)) • b 0 ∈ U := by
      intro v hv; have hs := step5 _ (diff_mem 8 v hv)
      have hcoeff : (1 - ζ) * ((-1 + ζ) * b.repr (D 8 v) 0 - 2 * ζ * b.repr (D 8 v) 1 +
          2 * b.repr (D 8 v) 2) = -(b.repr v 2 - b.repr v 1) := by
        simp only [hD_repr, Fin.sum_univ_three]
        simp [zariskiIrrHalfMat]
        linear_combination (3 * ζ - 2) * (b.repr v 2 - b.repr v 1) * hζ
      rwa [hcoeff] at hs
    have hb0 : b 0 ∈ U := by
      by_cases hc1 : (-1 - ζ) * b.repr w 0 + 2 * b.repr w 1 + (-1 + ζ) * b.repr w 2 ≠ 0
      · have h := U.smul_mem ((-1 - ζ) * b.repr w 0 + 2 * b.repr w 1 + (-1 + ζ) * b.repr w 2)⁻¹
          (step1 w hwU)
        rwa [smul_smul, inv_mul_cancel₀ hc1, one_smul] at h
      · push Not at hc1
        by_cases hc5 : (-1 + ζ) * b.repr w 0 - 2 * ζ * b.repr w 1 + 2 * b.repr w 2 ≠ 0
        · have h1z : 1 - ζ ≠ 0 := fun h0 ↦ one_ne_zero (by linear_combination hζ + ζ * h0)
          have h := U.smul_mem
            ((1 - ζ) * ((-1 + ζ) * b.repr w 0 - 2 * ζ * b.repr w 1 + 2 * b.repr w 2))⁻¹
            (step5 w hwU)
          rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero h1z hc5), one_smul] at h
        · push Not at hc5
          by_cases hc8 : b.repr w 2 - b.repr w 1 ≠ 0
          · have h := U.smul_mem (-(b.repr w 2 - b.repr w 1))⁻¹ (step8 w hwU)
            rwa [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hc8), one_smul] at h
          · push Not at hc8; exfalso
            have hw21 : b.repr w 2 = b.repr w 1 := sub_eq_zero.mp hc8
            have h3w1 : (-3 : k) * b.repr w 1 = 0 := by
              linear_combination (1 - ζ ^ 2) * hc1 - (1 + ζ) ^ 2 * hc5 -
                (ζ + 2) * b.repr w 1 * hζ + (3 + 3 * ζ + ζ ^ 2 + ζ ^ 3) * hw21
            have hw1 : b.repr w 1 = 0 :=
              (mul_eq_zero.mp h3w1).resolve_left (neg_ne_zero.mpr (NeZero.ne (3 : k)))
            have hw2 : b.repr w 2 = 0 := by rw [hw21, hw1]
            have hw0' : b.repr w 0 = 0 := by
              have hrel : (-1 - ζ) * b.repr w 0 = 0 := by
                linear_combination hc1 - 2 * hw1 - (-1 + ζ) * hw2
              have h1z : -1 - ζ ≠ 0 := fun h0 ↦
                NeZero.ne (3 : k) (by linear_combination hζ + (ζ - 2) * h0)
              exact (mul_eq_zero.mp hrel).resolve_left h1z
            apply hw0; apply b.repr.injective; ext d; fin_cases d <;> simp [hw0', hw1, hw2]
    have hb1 : b 1 ∈ U := by
      have hsub := U.sub_mem (diff_mem 7 (b 0) hb0) (U.smul_mem (1 - ζ) hb0)
      have heq : D 7 (b 0) - (1 - ζ) • b 0 = b 1 := by
        apply b.repr.injective; ext d
        rw [map_sub, map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, hD_repr, Fin.sum_univ_three, Module.Basis.repr_self_apply]
        fin_cases d <;> simp [zariskiIrrHalfMat]; ring
      rwa [heq] at hsub
    have hb2 : b 2 ∈ U := by
      have hsub := U.sub_mem (U.add_mem (U.smul_mem (-2 + ζ) hb0) (U.smul_mem (-2 + ζ) hb1))
        (diff_mem 6 (b 0) hb0)
      have heq : ((-2 + ζ) • b 0 + (-2 + ζ) • b 1) - D 6 (b 0) = b 2 := by
        apply b.repr.injective; ext d
        rw [map_sub, map_add, map_smul, map_smul, Finsupp.coe_sub, Finsupp.coe_add,
          Finsupp.coe_smul, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
          Pi.smul_apply, smul_eq_mul, smul_eq_mul, hD_repr, Fin.sum_univ_three,
          Module.Basis.repr_self_apply]
        fin_cases d <;> simp [zariskiIrrHalfMat]; ring
      rwa [heq] at hsub
    intro x; rw [← b.sum_repr x, Fin.sum_univ_three]
    exact U.add_mem (U.add_mem (U.smul_mem _ hb0) (U.smul_mem _ hb1)) (U.smul_mem _ hb2)

end SplittingAndIrreducibility


end Papers.arxiv_2308_02379

end
