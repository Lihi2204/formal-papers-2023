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
public import PaperLib.LinearAlgebra.SymplecticGroup.TransvectionGen
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Tactic.LinearCombination

/-!
# Radon Transform Monodromy of the Six-Cuspidal Zariski Sextic with Cusps Not on a Conic

This module formalizes Section 5 (Theorem 5.3, part 2, lines 1657--1695) of
Meirav Amram, Michael Dettweiler, and Stefan Reiter, *Monodromy of the Radon transform*
(`arXiv:2308.02379v1`), for the six-cuspidal plane sextic $C' \subset \mathbb{P}^2$ whose six
cusps do not lie on a conic:

1. **Rank-one local system and 4-dimensional Radon stalk**: over any field $k$ equipped with a
   primitive sixth root of unity $\zeta \in k$ satisfying $\zeta^2 - \zeta + 1 = 0$, defines the
   constant $6$-tuple `zariskiNonConicSeedTuple ζ hζ : Fin 6 → (k ≃ₗ[k] k)ᵐᵒᵖ` sending each
   puncture loop to right multiplication by $\zeta$, proves `monodromyProd` equals `1`,
   `IsSimpleTuple`, `fixedSubmodule` equals `⊥`, and `Module.finrank k (ParabolicQuotient _) = 4`,
   with explicit cocycle basis `zariskiNonConicQuotientBasis ζ hζ` induced by
   $(1, -\zeta, 0, 0, 0, 0)$, $(0, 1, -\zeta, 0, 0, 0)$, $(0, 0, 1, -\zeta, 0, 0)$, and
   $(0, 0, 0, 1, -\zeta, 0)$.
2. **Braid monodromy of $C'$ and explicit $4 \times 4$ matrices**: defines the $18$-tuple
   `zariskiNonConicBraidWords` of Artin braid words from Lee--Rudolph / Artal Bartolo et al.,
   evaluates `zariskiNonConicBraids`, verifies Hurwitz invariance on `zariskiNonConicSeedTuple`,
   forms `zariskiNonConicRadonTuple ζ hζ`, and computes the exact $4 \times 4$ matrices
   `zariskiNonConicMat ζ j` in `zariskiNonConicQuotientBasis ζ hζ`.
3. **Direct-product decomposition $C_3 \times \mathrm{Sp}_4(3)$ and order $155520$**: using the
   cyclotomic ring $\mathbb{Z}[\zeta_6]$ (`NonConicCyclotomicSixInt`), the invariant
   positive-definite Hermitian form $H$ of rank $4$, and the reduction homomorphism
   $\mathbb{Z}[\zeta_6] \to \mathbb{F}_3$ modulo $(2\zeta - 1)$ conjugated by $Q$, proves
   surjectivity onto $\mathrm{Sp}_4(3)$ via
   `Matrix.SymplecticGroup.transvectionSubgroup_closure_eq_top_of_transitive`, identifies the
   kernel with the central cyclic scalar subgroup $\{1, \zeta^2 I, \zeta^4 I\}$ of order $3$,
   constructs `zariskiNonConicMonodromyGroupIso` onto
   `Multiplicative (ZMod 3) × Matrix.symplecticGroup (Fin 2) (ZMod 3)` of order $155520$ in
   characteristic zero, and instantiates all results over $\mathbb{C}$ at
   $\zeta_6 = \exp(2\pi i / 6)$.

## Main declarations

* `NonConicCyclotomicSixInt`, `evalHom`, `modThreeHom`: $\mathbb{Z}[\zeta_6]$ and reduction
  modulo $(2\zeta - 1)$.
* `zariskiNonConicSeedTuple`, `monodromyProd_zariskiNonConicSeedTuple`,
  `isSimpleTuple_zariskiNonConicSeedTuple`,
  `finrank_parabolicQuotient_zariskiNonConicSeedTuple`, `zariskiNonConicQuotientBasis`:
  rank-one local system and explicit $4$-dimensional Radon stalk basis.
* `zariskiNonConicBraidWords`, `zariskiNonConicBraids`, `zariskiNonConicRadonTuple`,
  `zariskiNonConicMat`, `zariskiNonConicRadonTuple_matrix`: braid monodromy of $C'$ and exact
  $4 \times 4$ matrix representation.
* `zariskiNonConicMonodromyGroup`, `zariskiNonConicMatrixGroup`, `zariskiNonConicCentralScalar`,
  `zariskiNonConicReduceSp4`, `zariskiNonConicReduceSp4_surjective`,
  `zariskiNonConicMonodromyGroupIso`, `zariskiNonConicMonodromyGroup_natCard`,
  `zariskiNonConicComplexRoot`, `zariskiNonConic_complex_theorem`: direct-product isomorphism
  $C_3 \times \mathrm{Sp}_4(3)$, order $155520$, and $\mathbb{C}$ instantiation.

## Source correspondence

- `main.tex` (`arXiv:2308.02379v1`), Section 5, Theorem 5.3
  (`\label{thmzariski}`, lines 1668--1693, second assertion).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_02379

open PaperLib.GroupTheory.Braid.HurwitzAction
open TauCeti (BraidGroup)
open TauCeti.BraidGroup
open scoped Matrix

/-! ### 1. Cyclotomic Ring `ℤ[ζ_6]` and Reduction Modulo `(2ζ - 1)` -/

section CyclotomicSixthRoot

/-- Concrete model of the sixth cyclotomic integer ring `ℤ[ζ]/(ζ^2 - ζ + 1)` represented as
pairs `re + im * ζ`. -/
@[ext]
structure NonConicCyclotomicSixInt : Type where
  /-- Rational integer constant term. -/
  re : ℤ
  /-- Coefficient of the primitive sixth root `ζ`. -/
  im : ℤ
  deriving DecidableEq

namespace NonConicCyclotomicSixInt

/-- The generator `ζ` (`0 + 1 * ζ`) in `NonConicCyclotomicSixInt`. -/
def zeta : NonConicCyclotomicSixInt := ⟨0, 1⟩

/-- Complex conjugation `a + b * ζ ↦ a + b * (1 - ζ) = (a + b) - b * ζ`. -/
def conj (x : NonConicCyclotomicSixInt) : NonConicCyclotomicSixInt := ⟨x.re + x.im, -x.im⟩

instance : Zero NonConicCyclotomicSixInt := ⟨⟨0, 0⟩⟩
instance : One NonConicCyclotomicSixInt := ⟨⟨1, 0⟩⟩
instance : Add NonConicCyclotomicSixInt := ⟨fun x y ↦ ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg NonConicCyclotomicSixInt := ⟨fun x ↦ ⟨-x.re, -x.im⟩⟩
instance : Sub NonConicCyclotomicSixInt := ⟨fun x y ↦ ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul NonConicCyclotomicSixInt :=
  ⟨fun x y ↦ ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re + x.im * y.im⟩⟩

@[simp] lemma zero_re : (0 : NonConicCyclotomicSixInt).re = 0 := rfl
@[simp] lemma zero_im : (0 : NonConicCyclotomicSixInt).im = 0 := rfl
@[simp] lemma one_re : (1 : NonConicCyclotomicSixInt).re = 1 := rfl
@[simp] lemma one_im : (1 : NonConicCyclotomicSixInt).im = 0 := rfl
@[simp] lemma zeta_re : zeta.re = 0 := rfl
@[simp] lemma zeta_im : zeta.im = 1 := rfl
@[simp] lemma conj_re (x : NonConicCyclotomicSixInt) : x.conj.re = x.re + x.im := rfl
@[simp] lemma conj_im (x : NonConicCyclotomicSixInt) : x.conj.im = -x.im := rfl
@[simp] lemma add_re (x y : NonConicCyclotomicSixInt) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : NonConicCyclotomicSixInt) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : NonConicCyclotomicSixInt) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : NonConicCyclotomicSixInt) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : NonConicCyclotomicSixInt) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : NonConicCyclotomicSixInt) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : NonConicCyclotomicSixInt) :
    (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] lemma mul_im (x y : NonConicCyclotomicSixInt) :
    (x * y).im = x.re * y.im + x.im * y.re + x.im * y.im := rfl

instance : CommRing NonConicCyclotomicSixInt where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  add_comm a b := by ext <;> simp <;> ring
  mul_assoc a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  mul_comm a b := by ext <;> simp <;> ring

private lemma natCast_re (n : ℕ) : (n : NonConicCyclotomicSixInt).re = n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [ih]

private lemma natCast_im (n : ℕ) : (n : NonConicCyclotomicSixInt).im = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [ih]

@[simp] lemma ofNat_re (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : NonConicCyclotomicSixInt).re = n :=
  natCast_re n

@[simp] lemma ofNat_im (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : NonConicCyclotomicSixInt).im = 0 :=
  natCast_im n

@[simp] lemma conj_zero : (0 : NonConicCyclotomicSixInt).conj = 0 := by ext <;> simp
@[simp] lemma conj_one : (1 : NonConicCyclotomicSixInt).conj = 1 := by ext <;> simp
@[simp] lemma conj_add (x y : NonConicCyclotomicSixInt) :
    (x + y).conj = x.conj + y.conj := by ext <;> simp <;> ring
@[simp] lemma conj_mul (x y : NonConicCyclotomicSixInt) :
    (x * y).conj = x.conj * y.conj := by ext <;> simp <;> ring

/-- `zeta` satisfies `zeta ^ 2 - zeta + 1 = 0` in `NonConicCyclotomicSixInt`. -/
theorem zeta_sq_sub_add_one : zeta ^ 2 - zeta + 1 = 0 := by ext <;> decide

/-- Canonical ring homomorphism `NonConicCyclotomicSixInt →+* R` sending `zeta ↦ ζ` whenever
`ζ ^ 2 - ζ + 1 = 0` in a commutative ring `R`. -/
def evalHom {R : Type*} [CommRing R] (ζ : R) (hζ : ζ ^ 2 - ζ + 1 = 0) :
    NonConicCyclotomicSixInt →+* R where
  toFun x := (x.re : R) + (x.im : R) * ζ
  map_one' := by simp
  map_mul' x y := by
    simp only [mul_re, mul_im, Int.cast_sub, Int.cast_mul, Int.cast_add]
    linear_combination -((x.im : R) * (y.im : R)) * hζ
  map_zero' := by simp
  map_add' x y := by simp only [add_re, add_im, Int.cast_add]; ring

@[simp]
theorem evalHom_apply {R : Type*} [CommRing R] (ζ : R) (hζ : ζ ^ 2 - ζ + 1 = 0)
    (x : NonConicCyclotomicSixInt) :
    evalHom ζ hζ x = (x.re : R) + (x.im : R) * ζ := rfl

theorem evalHom_zeta {R : Type*} [CommRing R] (ζ : R) (hζ : ζ ^ 2 - ζ + 1 = 0) :
    evalHom ζ hζ zeta = ζ := by simp

/-- In characteristic zero, `evalHom ζ hζ : NonConicCyclotomicSixInt →+* R` is injective. -/
theorem evalHom_injective {R : Type*} [CommRing R] [CharZero R] (ζ : R)
    (hζ : ζ ^ 2 - ζ + 1 = 0) : Function.Injective (evalHom ζ hζ) := by
  intro x y hxy
  have hdiff : ((x.re - y.re : ℤ) : R) + ((x.im - y.im : ℤ) : R) * ζ = 0 := by
    simp only [evalHom_apply] at hxy; push_cast; linear_combination hxy
  set a : ℤ := x.re - y.re
  set b : ℤ := x.im - y.im
  have hnormR : ((a ^ 2 + a * b + b ^ 2 : ℤ) : R) = 0 := by
    push_cast; linear_combination ((a : R) + (b : R) * (1 - ζ)) * hdiff + ((b : R) ^ 2) * hζ
  have hnormZ : a ^ 2 + a * b + b ^ 2 = 0 := Int.cast_eq_zero.mp hnormR
  have hsq : (2 * a + b) ^ 2 + 3 * b ^ 2 = 0 := by linarith
  have hb : b = 0 := by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
  have ha : a = 0 := by nlinarith [sq_nonneg a]
  ext
  · exact sub_eq_zero.mp ha
  · exact sub_eq_zero.mp hb

/-- Quotient homomorphism `NonConicCyclotomicSixInt →+* ZMod 3` modulo the ramified prime ideal
`(2 * ζ - 1)` of norm `3`, sending `a + b * ζ ↦ (a + 2 * b : ZMod 3)`. -/
def modThreeHom : NonConicCyclotomicSixInt →+* ZMod 3 where
  toFun x := ((x.re + 2 * x.im : ℤ) : ZMod 3)
  map_one' := by simp
  map_mul' x y := by
    simp only [mul_re, mul_im, Int.cast_sub, Int.cast_mul, Int.cast_add]
    have h3 : ((3 : ℤ) : ZMod 3) = 0 := by decide
    linear_combination -((x.im : ZMod 3) * (y.im : ZMod 3)) * h3
  map_zero' := by simp
  map_add' x y := by simp only [add_re, add_im]; push_cast; ring

@[simp]
theorem modThreeHom_apply (x : NonConicCyclotomicSixInt) :
    modThreeHom x = ((x.re + 2 * x.im : ℤ) : ZMod 3) := rfl

end NonConicCyclotomicSixInt

private lemma zeta_six_eq_one {k : Type*} [CommRing k] {ζ : k} (hζ : ζ ^ 2 - ζ + 1 = 0) :
    ζ ^ 6 = 1 := by
  linear_combination (ζ ^ 4 + ζ ^ 3 - ζ - 1) * hζ

private lemma zeta_sub_one_mul_neg_eq_one {k : Type*} [CommRing k] {ζ : k}
    (hζ : ζ ^ 2 - ζ + 1 = 0) :
    (ζ - 1) * (-ζ) = 1 := by
  linear_combination -hζ

end CyclotomicSixthRoot

/-! ### 2. Rank-One Local System and 4-Dimensional Radon Stalk -/

section SeedTupleAndBasis

/-- Linear automorphism `x ↦ x * ζ` of `k` attached to `ζ ^ 2 - ζ + 1 = 0`. -/
def zariskiNonConicMulEquiv {k : Type*} [CommRing k] (ζ : k) (hζ : ζ ^ 2 - ζ + 1 = 0) :
    k ≃ₗ[k] k where
  toFun x := x * ζ
  map_add' x y := add_mul x y ζ
  map_smul' c x := by simp [smul_eq_mul, mul_assoc]
  invFun x := x * (1 - ζ)
  left_inv x := by change x * ζ * (1 - ζ) = x; linear_combination -x * hζ
  right_inv x := by change x * (1 - ζ) * ζ = x; linear_combination -x * hζ

/-- Constant $6$-tuple `(ζ, ζ, ζ, ζ, ζ, ζ)` in `(k ≃ₗ[k] k)ᵐᵒᵖ` for the rank-one local system on
$\mathbb{P}^2 \setminus C'$ attached to a primitive sixth root of unity `ζ`
(`ζ ^ 2 - ζ + 1 = 0`). -/
def zariskiNonConicSeedTuple {k : Type*} [CommRing k] (ζ : k) (hζ : ζ ^ 2 - ζ + 1 = 0) :
    Fin 6 → (k ≃ₗ[k] k)ᵐᵒᵖ := fun _ ↦ MulOpposite.op (zariskiNonConicMulEquiv ζ hζ)

/-- Definitional characterization of `zariskiNonConicSeedTuple`. -/
theorem zariskiNonConicSeedTuple_def {k : Type*} [CommRing k] (ζ : k) (hζ : ζ ^ 2 - ζ + 1 = 0)
    (i : Fin 6) :
    zariskiNonConicSeedTuple ζ hζ i = MulOpposite.op (zariskiNonConicMulEquiv ζ hζ) := rfl

@[simp]
theorem rightAct_zariskiNonConicSeedTuple {k : Type*} [CommRing k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) (i : Fin 6) (x : k) :
    rightAct (zariskiNonConicSeedTuple ζ hζ i) x = x * ζ := rfl

@[simp]
theorem rightAct_zariskiNonConicSeedTuple_inv {k : Type*} [CommRing k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) (i : Fin 6) (x : k) :
    rightAct (zariskiNonConicSeedTuple ζ hζ i)⁻¹ x = x * (1 - ζ) := rfl

/-- The ordered monodromy product of `zariskiNonConicSeedTuple ζ hζ` is `1` since `ζ ^ 6 = 1`. -/
theorem monodromyProd_zariskiNonConicSeedTuple {k : Type*} [CommRing k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) :
    monodromyProd (zariskiNonConicSeedTuple ζ hζ) = 1 := by
  apply MulOpposite.unop_injective
  refine LinearEquiv.ext fun x ↦ ?_
  simp only [monodromyProd_def, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one, MulOpposite.unop_mul, MulOpposite.unop_one]
  change x * ζ * ζ * ζ * ζ * ζ * ζ = x
  have h6 : ζ ^ 6 = 1 := zeta_six_eq_one hζ
  calc
    x * ζ * ζ * ζ * ζ * ζ * ζ = x * ζ ^ 6 := by ring
    _ = x := by rw [h6, mul_one]

/-- Over a field `k`, `zariskiNonConicSeedTuple ζ hζ` is an irreducible (`IsSimpleTuple`) rank-one
tuple. -/
theorem isSimpleTuple_zariskiNonConicSeedTuple {k : Type*} [Field k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) :
    IsSimpleTuple (zariskiNonConicSeedTuple ζ hζ) := by
  refine ⟨inferInstance, fun W _ ↦ ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    rw [Submodule.eq_top_iff']
    obtain ⟨w, hwW, hw0⟩ := (Submodule.ne_bot_iff W).mp hbot
    intro x
    have hx : (x * w⁻¹) • w ∈ W := W.smul_mem (x * w⁻¹) hwW
    rwa [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hw0, mul_one] at hx

/-- Each coordinate `zariskiNonConicSeedTuple ζ hζ i` has trivial fixed subspace `⊥`. -/
theorem fixedSubmodule_zariskiNonConicSeedTuple_eq_bot {k : Type*} [Field k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) (i : Fin 6) :
    fixedSubmodule (zariskiNonConicSeedTuple ζ hζ i) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [mem_fixedSubmodule, rightAct_zariskiNonConicSeedTuple] at hx
  calc
    x = x * ((ζ - 1) * (-ζ)) := by rw [zeta_sub_one_mul_neg_eq_one hζ, mul_one]
    _ = (x * ζ - x) * (-ζ) := by ring
    _ = 0 := by rw [hx, sub_self, zero_mul]

private lemma zariskiNonConicSeedTuple_zero_ne_one {k : Type*} [Field k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) :
    zariskiNonConicSeedTuple ζ hζ 0 ≠ 1 := by
  intro h
  have h1 := congrArg (fun g : (k ≃ₗ[k] k)ᵐᵒᵖ ↦ rightAct g 1) h
  simp only [rightAct_zariskiNonConicSeedTuple, one_mul, rightAct_one] at h1
  have h0 : (1 : k) = 0 := by
    calc
      (1 : k) = (ζ - 1) * (-ζ) := (zeta_sub_one_mul_neg_eq_one hζ).symm
      _ = 0 := by rw [h1, sub_self, zero_mul]
  exact one_ne_zero h0

/-- The Radon transform stalk `ParabolicQuotient (zariskiNonConicSeedTuple ζ hζ)` has
`k`-dimension `4`. -/
theorem finrank_parabolicQuotient_zariskiNonConicSeedTuple {k : Type*} [Field k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) :
    Module.finrank k (ParabolicQuotient (zariskiNonConicSeedTuple ζ hζ)) = 4 := by
  have hstalk := finrank_radonStalk_of_isSimpleTuple
    (isSimpleTuple_zariskiNonConicSeedTuple ζ hζ) (monodromyProd_zariskiNonConicSeedTuple ζ hζ)
    ⟨0, zariskiNonConicSeedTuple_zero_ne_one ζ hζ⟩
  have hsum :
      ∑ i : Fin 6, Module.finrank k (fixedSubmodule (zariskiNonConicSeedTuple ζ hζ i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [fixedSubmodule_zariskiNonConicSeedTuple_eq_bot ζ hζ i, finrank_bot]
  rw [hsum, Module.finrank_self] at hstalk
  simpa using hstalk

/-- Explicit ambient cocycle basis vectors `(1, -ζ, 0, 0, 0, 0)`, ..., `(0, 0, 0, 1, -ζ, 0)` in
`Fin 6 → k`. -/
def zariskiNonConicCocycleVec {k : Type*} [Ring k] (ζ : k) : Fin 4 → (Fin 6 → k)
  | 0 => ![1, -ζ, 0, 0, 0, 0]
  | 1 => ![0, 1, -ζ, 0, 0, 0]
  | 2 => ![0, 0, 1, -ζ, 0, 0]
  | 3 => ![0, 0, 0, 1, -ζ, 0]

/-- Membership of `zariskiNonConicCocycleVec ζ r` in `parabolicHSubmodule`. -/
theorem zariskiNonConicCocycleVec_mem_H {k : Type*} [CommRing k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) (r : Fin 4) :
    zariskiNonConicCocycleVec ζ r ∈ parabolicHSubmodule (zariskiNonConicSeedTuple ζ hζ) := by
  rw [mem_parabolicHSubmodule]
  refine ⟨?_, ?_⟩
  · rw [mem_parabolicImageSubmodule]
    intro q
    refine ⟨zariskiNonConicCocycleVec ζ r q * (-ζ), ?_⟩
    simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
    change zariskiNonConicCocycleVec ζ r q * (-ζ) * ζ - zariskiNonConicCocycleVec ζ r q * (-ζ) =
      zariskiNonConicCocycleVec ζ r q
    linear_combination -(zariskiNonConicCocycleVec ζ r q) * hζ
  · fin_cases r <;>
      simp [zariskiNonConicCocycleVec, cocycleSum_def, suffixProd_def, Fin.sum_univ_six,
        List.ofFn_succ]

/-- Bundled cocycle vectors in `parabolicHSubmodule (zariskiNonConicSeedTuple ζ hζ)`. -/
def zariskiNonConicCocycleSubmoduleVec {k : Type*} [CommRing k] (ζ : k) (hζ : ζ ^ 2 - ζ + 1 = 0)
    (r : Fin 4) : parabolicHSubmodule (zariskiNonConicSeedTuple ζ hζ) :=
  ⟨zariskiNonConicCocycleVec ζ r, zariskiNonConicCocycleVec_mem_H ζ hζ r⟩

private lemma zariskiNonConicCocycleVec_apply {k : Type*} [CommRing k] (ζ : k)
    (r : Fin 4) (q : Fin 6) :
    zariskiNonConicCocycleVec ζ r q =
      if q.1 = r.1 then 1 else if q.1 = r.1 + 1 then -ζ else 0 := by
  fin_cases r <;> fin_cases q <;> rfl

private lemma val_sum_cocycle {k : Type*} [Field k] (ζ : k) (hζ : ζ ^ 2 - ζ + 1 = 0)
    (c : Fin 4 → k) (q : Fin 6) :
    (∑ i : Fin 4, c i • zariskiNonConicCocycleSubmoduleVec ζ hζ i).1 q =
      ∑ i : Fin 4, c i * zariskiNonConicCocycleVec ζ i q := by
  simp only [Fin.sum_univ_four, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, zariskiNonConicCocycleSubmoduleVec]

/-- Linear independence of the four quotient classes `zariskiNonConicCocycleSubmoduleVec ζ hζ`. -/
theorem zariskiNonConicCocycle_quotient_linearIndependent {k : Type*} [Field k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) :
    LinearIndependent k
      (fun r : Fin 4 ↦
        (Submodule.Quotient.mk (zariskiNonConicCocycleSubmoduleVec ζ hζ r) :
          ParabolicQuotient (zariskiNonConicSeedTuple ζ hζ))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc' : (∑ i : Fin 4, c i • zariskiNonConicCocycleSubmoduleVec ζ hζ i) ∈
      (parabolicESubmodule (zariskiNonConicSeedTuple ζ hζ)).comap
        (parabolicHSubmodule (zariskiNonConicSeedTuple ζ hζ)).subtype := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change ((parabolicESubmodule (zariskiNonConicSeedTuple ζ hζ)).comap
      (parabolicHSubmodule (zariskiNonConicSeedTuple ζ hζ)).subtype).mkQ
      (∑ i : Fin 4, c i • zariskiNonConicCocycleSubmoduleVec ζ hζ i) = 0
    rw [map_sum]
    simpa only [map_smul, Submodule.mkQ_apply] using hc
  rw [Submodule.mem_comap, Submodule.coe_subtype, mem_parabolicESubmodule] at hc'
  rcases hc' with ⟨w, hw⟩
  have h5 : w * ζ - w = 0 := by
    have h := hw 5
    rw [val_sum_cocycle] at h
    simpa [rightAct_zariskiNonConicSeedTuple, Fin.sum_univ_four,
      zariskiNonConicCocycleVec_apply] using h
  have hw0 : w = 0 := by
    calc
      w = (w * ζ - w) * (-ζ) + w * (ζ ^ 2 - ζ + 1) := by ring
      _ = 0 := by rw [h5, hζ, zero_mul, mul_zero, add_zero]
  have hq : ∀ q : Fin 6, (∑ r : Fin 4, c r • zariskiNonConicCocycleVec ζ r) q = 0 := fun q ↦ by
    have h := hw q
    rw [hw0, rightAct_zero, sub_self, val_sum_cocycle] at h
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h.symm
  have hc0 : c 0 = 0 := by
    simpa [Fin.sum_univ_four, zariskiNonConicCocycleVec_apply] using hq 0
  have h1 : c 0 * (-ζ) + c 1 = 0 := by
    simpa [Fin.sum_univ_four, zariskiNonConicCocycleVec_apply] using hq 1
  have h2 : c 1 * (-ζ) + c 2 = 0 := by
    simpa [Fin.sum_univ_four, zariskiNonConicCocycleVec_apply] using hq 2
  have h3 : c 2 * (-ζ) + c 3 = 0 := by
    simpa [Fin.sum_univ_four, zariskiNonConicCocycleVec_apply] using hq 3
  have hc1 : c 1 = 0 := by linear_combination h1 + ζ * hc0
  have hc2 : c 2 = 0 := by linear_combination h2 + ζ * hc1
  have hc3 : c 3 = 0 := by linear_combination h3 + ζ * hc2
  intro r
  fin_cases r <;> assumption

/-- Explicit $4$-element $k$-basis of `ParabolicQuotient (zariskiNonConicSeedTuple ζ hζ)` given by
the classes of `(1, -ζ, 0, 0, 0, 0)`, `(0, 1, -ζ, 0, 0, 0)`, `(0, 0, 1, -ζ, 0, 0)`, and
`(0, 0, 0, 1, -ζ, 0)`. -/
noncomputable def zariskiNonConicQuotientBasis {k : Type*} [Field k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) :
    Module.Basis (Fin 4) k (ParabolicQuotient (zariskiNonConicSeedTuple ζ hζ)) :=
  basisOfLinearIndependentOfCardEqFinrank
    (zariskiNonConicCocycle_quotient_linearIndependent ζ hζ)
    (by rw [Fintype.card_fin, finrank_parabolicQuotient_zariskiNonConicSeedTuple ζ hζ])

@[simp]
theorem zariskiNonConicQuotientBasis_apply {k : Type*} [Field k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) (r : Fin 4) :
    zariskiNonConicQuotientBasis ζ hζ r =
      Submodule.Quotient.mk (zariskiNonConicCocycleSubmoduleVec ζ hζ r) := by
  rw [zariskiNonConicQuotientBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- Explicit coordinate formula for `zariskiNonConicQuotientBasis ζ hζ` on any cocycle
vector `v`. -/
theorem zariskiNonConicQuotientBasis_repr_mk {k : Type*} [Field k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) (v : parabolicHSubmodule (zariskiNonConicSeedTuple ζ hζ)) :
    ⇑((zariskiNonConicQuotientBasis ζ hζ).repr (Submodule.Quotient.mk v)) =
      ![v.1 0 - v.1 5,
        v.1 1 + ζ * (v.1 0 - v.1 5) - v.1 5,
        v.1 2 + ζ * (v.1 1 + ζ * (v.1 0 - v.1 5) - v.1 5) - v.1 5,
        v.1 3 + ζ * (v.1 2 + ζ * (v.1 1 + ζ * (v.1 0 - v.1 5) - v.1 5) - v.1 5) - v.1 5] := by
  suffices h : (zariskiNonConicQuotientBasis ζ hζ).repr (Submodule.Quotient.mk v) =
      Finsupp.equivFunOnFinite.symm
        ![v.1 0 - v.1 5,
          v.1 1 + ζ * (v.1 0 - v.1 5) - v.1 5,
          v.1 2 + ζ * (v.1 1 + ζ * (v.1 0 - v.1 5) - v.1 5) - v.1 5,
          v.1 3 + ζ * (v.1 2 + ζ * (v.1 1 + ζ * (v.1 0 - v.1 5) - v.1 5) - v.1 5) - v.1 5] by
    ext c; exact DFunLike.congr_fun h c
  apply (zariskiNonConicQuotientBasis ζ hζ).repr.symm.injective
  rw [LinearEquiv.symm_apply_apply, Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_fintype _ _ (fun i ↦ zero_smul k ((zariskiNonConicQuotientBasis ζ hζ) i))]
  simp only [zariskiNonConicQuotientBasis_apply]
  change ((parabolicESubmodule (zariskiNonConicSeedTuple ζ hζ)).comap
      (parabolicHSubmodule (zariskiNonConicSeedTuple ζ hζ)).subtype).mkQ v =
    ((parabolicESubmodule (zariskiNonConicSeedTuple ζ hζ)).comap
      (parabolicHSubmodule (zariskiNonConicSeedTuple ζ hζ)).subtype).mkQ
      (∑ i : Fin 4,
        (Finsupp.equivFunOnFinite.symm
          ![v.1 0 - v.1 5,
            v.1 1 + ζ * (v.1 0 - v.1 5) - v.1 5,
            v.1 2 + ζ * (v.1 1 + ζ * (v.1 0 - v.1 5) - v.1 5) - v.1 5,
            v.1 3 + ζ * (v.1 2 + ζ * (v.1 1 + ζ * (v.1 0 - v.1 5) - v.1 5) - v.1 5) -
              v.1 5]) i •
          zariskiNonConicCocycleSubmoduleVec ζ hζ i)
  simp only [Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.mem_comap,
    Submodule.coe_subtype, Submodule.coe_sub, Pi.sub_apply, mem_parabolicESubmodule]
  refine ⟨-v.1 5 * ζ, fun q ↦ ?_⟩
  have hcoc : cocycleSum (zariskiNonConicSeedTuple ζ hζ) v.1 = 0 :=
    (mem_parabolicHSubmodule.mp v.2).2
  simp only [cocycleSum_def, suffixProd_def, Fin.sum_univ_six, List.ofFn_succ, List.ofFn_zero,
    List.drop, List.prod_cons, List.prod_nil, mul_one, rightAct_mul, rightAct_one,
    rightAct_zariskiNonConicSeedTuple] at hcoc
  rw [val_sum_cocycle]
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, zariskiNonConicCocycleVec_apply,
    Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, rightAct_zariskiNonConicSeedTuple]
  fin_cases q
  · norm_num; linear_combination (-v.1 5) * hζ
  · norm_num; linear_combination (-v.1 5) * hζ
  · norm_num; linear_combination (-v.1 5) * hζ
  · norm_num; linear_combination (-v.1 5) * hζ
  · norm_num
    have h4 : v.1 4 - (-ζ * (v.1 3 + ζ * (v.1 2 + ζ * (v.1 1 + ζ * (v.1 0 - v.1 5) - v.1 5) -
        v.1 5) - v.1 5) + v.1 5) = 0 := by
      linear_combination ζ ^ 5 * hcoc -
        ((v.1 0 * ζ ^ 4 + v.1 1 * ζ ^ 3 + v.1 2 * ζ ^ 2 + v.1 3 * ζ + v.1 4) *
          (ζ ^ 4 + ζ ^ 3 - ζ - 1) + v.1 5 * (ζ ^ 3 + 2 * ζ ^ 2 + 2 * ζ + 1)) * hζ
    linear_combination -h4 + (-v.1 5) * hζ
  · norm_num; linear_combination (-v.1 5) * hζ

end SeedTupleAndBasis

/-! ### 3. Braid Monodromy of the Non-Conic Zariski Sextic and `4 × 4` Matrices -/

section BraidMonodromyMatrices

/-- Conjugation `y⁻¹ ++ x ++ y` of a braid word `x` by `y`. -/
def nonConicConjBraidWord {r : ℕ} (x y : List (BraidLetter r)) : List (BraidLetter r) :=
  (y.reverse.map fun | .pos i => .neg i | .neg i => .pos i) ++ x ++ y

/-- Auxiliary `ℕ`-indexed table of Artin braid words for `zariskiNonConicBraidWords`. -/
def zariskiNonConicBraidWordAux : ℕ → List (BraidLetter 6)
  | 0 | 13 | 14 => nonConicConjBraidWord [.pos 2] [.neg 1, .pos 0, .neg 1]
  | 1 => [.pos 3]
  | 2 => [.pos 4]
  | 3 => [.pos 1, .pos 1, .pos 1]
  | 4 => let w := nonConicConjBraidWord [.pos 1] [.neg 0]; w ++ w ++ w
  | 5 => nonConicConjBraidWord [.pos 1] [.neg 2]
  | 6 => nonConicConjBraidWord [.pos 1] [.neg 0, .neg 2, .neg 3]
  | 7 | 12 | 15 => [.pos 0, .pos 0, .pos 0]
  | 8 => nonConicConjBraidWord [.pos 0] [.neg 1, .pos 2, .neg 3]
  | 9 => nonConicConjBraidWord [.pos 4] [.neg 3, .neg 3]
  | 10 => nonConicConjBraidWord [.pos 2] [.neg 1, .neg 3, .neg 3]
  | 11 => [.pos 3, .pos 3, .pos 3]
  | 16 => nonConicConjBraidWord [.pos 0] [.neg 1, .neg 1]
  | 17 => [.pos 1]
  | _ => []

/-- The $18$-tuple of Artin braid monodromy words for the six-cuspidal Zariski sextic $C'$
whose cusps do not lie on a conic (`arXiv:2308.02379v1`, Section 5, lines 1669--1673). -/
def zariskiNonConicBraidWords (j : Fin 18) : List (BraidLetter 6) :=
  zariskiNonConicBraidWordAux j.1

/-- Evaluated braid monodromy $18$-tuple in `TauCeti.BraidGroup 6` for the non-conic Zariski
sextic $C'$. -/
def zariskiNonConicBraids : Fin 18 → BraidGroup 6 := fun j ↦
  evalBraidWord (zariskiNonConicBraidWords j)

private lemma hurwitzRightAction_const_word_nonConic {r : ℕ} {G : Type*} [Group G] (a : G) :
    ∀ w : List (BraidLetter r), hurwitzRightAction (fun _ : Fin r ↦ a) (evalBraidWord w) =
      fun _ ↦ a
  | [] => by simp
  | l :: ls => by
    rw [evalBraidWord_cons, ← hurwitzRightAction_mul]
    have hl : hurwitzRightAction (fun _ : Fin r ↦ a) (evalBraidLetter l) = fun _ ↦ a := by
      cases l with
      | pos i =>
        ext q; by_cases h1 : q = strand i
        · subst h1; simp
        · by_cases h2 : q = strandSucc i
          · subst h2; simp
          · simp [hurwitzRightAction_sigma_of_ne i _ h1 h2]
      | neg i =>
        ext q; by_cases h1 : q = strand i
        · subst h1; simp
        · by_cases h2 : q = strandSucc i
          · subst h2; simp
          · rw [evalBraidLetter_neg, hurwitzRightAction_sigma_inv, hurwitzGenFun_of_ne i _ h1 h2]
    rw [hl, hurwitzRightAction_const_word_nonConic a ls]

private lemma hurwitzRightAction_zariskiNonConicSeedTuple_letter {k : Type*} [CommRing k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) (l : BraidLetter 6) :
    hurwitzRightAction (zariskiNonConicSeedTuple ζ hζ) (evalBraidLetter l) =
      zariskiNonConicSeedTuple ζ hζ := by
  have h : hurwitzRightAction (zariskiNonConicSeedTuple ζ hζ) (evalBraidWord [l]) =
      zariskiNonConicSeedTuple ζ hζ :=
    hurwitzRightAction_const_word_nonConic _ [l]
  simpa using h

private lemma seed_conj_eq {k : Type*} [CommRing k] (ζ : k) (hζ : ζ ^ 2 - ζ + 1 = 0)
    (i j : Fin 6) :
    (zariskiNonConicSeedTuple ζ hζ i)⁻¹ * zariskiNonConicSeedTuple ζ hζ j *
        zariskiNonConicSeedTuple ζ hζ i =
      zariskiNonConicSeedTuple ζ hζ j := by
  simp [zariskiNonConicSeedTuple_def]

/-- Every braid in `zariskiNonConicBraids` stabilizes `zariskiNonConicSeedTuple ζ hζ`. -/
theorem hurwitzRightAction_zariskiNonConicSeedTuple_braids {k : Type*} [CommRing k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) (j : Fin 18) :
    hurwitzRightAction (zariskiNonConicSeedTuple ζ hζ) (zariskiNonConicBraids j) =
      zariskiNonConicSeedTuple ζ hζ :=
  hurwitzRightAction_const_word_nonConic _ _

/-- Radon transform monodromy $18$-tuple `zariskiNonConicRadonTuple ζ hζ` on
`ParabolicQuotient (zariskiNonConicSeedTuple ζ hζ)` for the non-conic Zariski sextic $C'$. -/
def zariskiNonConicRadonTuple {k : Type*} [CommRing k] (ζ : k) (hζ : ζ ^ 2 - ζ + 1 = 0) :
    Fin 18 → (ParabolicQuotient (zariskiNonConicSeedTuple ζ hζ) ≃ₗ[k]
      ParabolicQuotient (zariskiNonConicSeedTuple ζ hζ))ᵐᵒᵖ :=
  radonMonodromyTuple (zariskiNonConicSeedTuple ζ hζ) zariskiNonConicBraids
    (hurwitzRightAction_zariskiNonConicSeedTuple_braids ζ hζ)

/-- Auxiliary `ℕ`-indexed table of `4 × 4` monodromy matrices for `zariskiNonConicMat`. -/
def zariskiNonConicMatAux {k : Type*} [Ring k] (ζ : k) : ℕ → Matrix (Fin 4) (Fin 4) k
  | 0 | 13 | 14 => Matrix.of ![![1, 0, 0, 0], ![-1, -ζ, -ζ, 0],
      ![0, 0, 1, 0], ![1 - ζ, 2 - ζ, 1, 1]]
  | 1 => Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, ζ], ![0, 0, 0, -ζ]]
  | 2 => Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![-1 + ζ, -2 + ζ, -2, -ζ]]
  | 3 | 4 | 7 | 11 | 12 | 15 => 1
  | 5 => Matrix.of ![![1, ζ, ζ, 0], ![0, 0, -1, 0], ![0, -ζ, 1 - ζ, 0], ![0, 1, 1, 1]]
  | 6 => Matrix.of ![![1 - ζ, 1 - ζ, 1 - ζ, 1 - ζ], ![ζ, ζ, -1 + ζ, -1 + ζ],
      ![0, 0, 1, 0], ![-1, -ζ, -ζ, 1 - ζ]]
  | 8 => Matrix.of ![![0, -1, -ζ, -ζ], ![1 - ζ, 2 - ζ, 1, 1],
      ![ζ, ζ, ζ, -1 + ζ], ![-1, -1, -ζ, 1 - ζ]]
  | 9 => Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0],
      ![-1 + ζ, -2 + ζ, -1, -1], ![-ζ, 1 - 2 * ζ, 2 - 2 * ζ, 2 - ζ]]
  | 10 => Matrix.of ![![1, ζ, -1 + ζ, -1], ![0, 1 - ζ, 1 - ζ, 1],
      ![0, 0, 1, 0], ![0, ζ, -1 + ζ, 0]]
  | 16 => Matrix.of ![![1 - ζ, 1 - ζ, 0, 0], ![-1 + ζ, 0, 0, 0],
      ![1 - ζ, 1, 1, 0], ![0, 0, 0, 1]]
  | 17 => Matrix.of ![![1, ζ, 0, 0], ![0, -ζ, 0, 0], ![0, 1, 1, 0], ![0, 0, 0, 1]]
  | _ => 1

/-- Exact $4 \times 4$ matrix `zariskiNonConicMat ζ j` representing
`zariskiNonConicRadonTuple ζ hζ j` in `zariskiNonConicQuotientBasis ζ hζ`. -/
def zariskiNonConicMat {k : Type*} [Ring k] (ζ : k) (j : Fin 18) : Matrix (Fin 4) (Fin 4) k :=
  zariskiNonConicMatAux ζ j.1

private lemma ambientBraidWordMap_nonConic_comm {k : Type*} [CommRing k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) :
    ∀ (w : List (BraidLetter 6)) (v : Fin 6 → NonConicCyclotomicSixInt) (q : Fin 6),
      ambientBraidWordMap (zariskiNonConicSeedTuple ζ hζ) w
          (fun p ↦ NonConicCyclotomicSixInt.evalHom ζ hζ (v p)) q =
        NonConicCyclotomicSixInt.evalHom ζ hζ
          (ambientBraidWordMap (zariskiNonConicSeedTuple NonConicCyclotomicSixInt.zeta
            NonConicCyclotomicSixInt.zeta_sq_sub_add_one) w v q)
  | [], _, _ => rfl
  | l :: ls, v, q => by
    simp only [ambientBraidWordMap_cons, LinearMap.comp_apply,
      hurwitzRightAction_zariskiNonConicSeedTuple_letter]
    have hstep : ambientBraidLetterMap (zariskiNonConicSeedTuple ζ hζ) l
          (fun p ↦ NonConicCyclotomicSixInt.evalHom ζ hζ (v p)) =
        fun p ↦ NonConicCyclotomicSixInt.evalHom ζ hζ
          (ambientBraidLetterMap (zariskiNonConicSeedTuple NonConicCyclotomicSixInt.zeta
            NonConicCyclotomicSixInt.zeta_sq_sub_add_one) l v p) := by
      ext p; cases l with
      | pos i =>
        by_cases h1 : p = strand i
        · subst h1; simp
        · by_cases h2 : p = strandSucc i
          · subst h2
            simp only [ambientBraidLetterMap_pos, ambientBraidGenMap_strandSucc, seed_conj_eq,
              rightAct_zariskiNonConicSeedTuple, map_add, map_sub, map_mul,
              NonConicCyclotomicSixInt.evalHom_zeta]
          · simp [ambientBraidGenMap_of_ne _ _ _ h1 h2]
      | neg i =>
        by_cases h1 : p = strand i
        · subst h1
          simp only [ambientBraidLetterMap_neg, ambientBraidGenInvMap_strand,
            rightAct_zariskiNonConicSeedTuple_inv, rightAct_zariskiNonConicSeedTuple, map_mul,
            map_add, map_sub, map_one, NonConicCyclotomicSixInt.evalHom_zeta]
        · by_cases h2 : p = strandSucc i
          · subst h2; simp
          · simp [ambientBraidGenInvMap_of_ne _ _ _ h1 h2]
    rw [hstep, ambientBraidWordMap_nonConic_comm ζ hζ ls _ q]

private lemma zariskiNonConicMatAux_evalHom_lo {k : Type*} [CommRing k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) {n : ℕ} (hn : n < 8) (r c : Fin 4) :
    zariskiNonConicMatAux ζ n r c =
      NonConicCyclotomicSixInt.evalHom ζ hζ
        (zariskiNonConicMatAux NonConicCyclotomicSixInt.zeta n r c) := by
  interval_cases n <;>
    fin_cases r <;> fin_cases c <;>
    simp [zariskiNonConicMatAux, map_ofNat, NonConicCyclotomicSixInt.evalHom_zeta,
      -NonConicCyclotomicSixInt.evalHom_apply]

private lemma zariskiNonConicMatAux_evalHom_mid {k : Type*} [CommRing k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) {n : ℕ} (hn₁ : 8 ≤ n) (hn₂ : n < 13) (r c : Fin 4) :
    zariskiNonConicMatAux ζ n r c =
      NonConicCyclotomicSixInt.evalHom ζ hζ
        (zariskiNonConicMatAux NonConicCyclotomicSixInt.zeta n r c) := by
  interval_cases n <;>
    fin_cases r <;> fin_cases c <;>
    simp [zariskiNonConicMatAux, map_ofNat, NonConicCyclotomicSixInt.evalHom_zeta,
      -NonConicCyclotomicSixInt.evalHom_apply]

private lemma zariskiNonConicMatAux_evalHom_hi {k : Type*} [CommRing k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) {n : ℕ} (hn₁ : 13 ≤ n) (hn₂ : n < 18) (r c : Fin 4) :
    zariskiNonConicMatAux ζ n r c =
      NonConicCyclotomicSixInt.evalHom ζ hζ
        (zariskiNonConicMatAux NonConicCyclotomicSixInt.zeta n r c) := by
  interval_cases n <;>
    fin_cases r <;> fin_cases c <;>
    simp [zariskiNonConicMatAux, map_ofNat, NonConicCyclotomicSixInt.evalHom_zeta,
      -NonConicCyclotomicSixInt.evalHom_apply]

/-- Specialization of `zariskiNonConicMat` from `NonConicCyclotomicSixInt.zeta` via `evalHom`. -/
theorem zariskiNonConicMat_evalHom {k : Type*} [CommRing k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) (j : Fin 18) (r c : Fin 4) :
    zariskiNonConicMat ζ j r c =
      NonConicCyclotomicSixInt.evalHom ζ hζ
        (zariskiNonConicMat NonConicCyclotomicSixInt.zeta j r c) := by
  by_cases hj : j.1 < 8
  · exact zariskiNonConicMatAux_evalHom_lo ζ hζ hj r c
  · by_cases hj₂ : j.1 < 13
    · exact zariskiNonConicMatAux_evalHom_mid ζ hζ (by omega) hj₂ r c
    · exact zariskiNonConicMatAux_evalHom_hi ζ hζ (by omega) j.2 r c

private lemma zariskiNonConicCocycleVec_evalHom {k : Type*} [CommRing k] (ζ : k)
    (hζ : ζ ^ 2 - ζ + 1 = 0) (r : Fin 4) (q : Fin 6) :
    zariskiNonConicCocycleVec ζ r q = NonConicCyclotomicSixInt.evalHom ζ hζ
      (zariskiNonConicCocycleVec NonConicCyclotomicSixInt.zeta r q) := by
  fin_cases r <;> fin_cases q <;> simp [zariskiNonConicCocycleVec, NonConicCyclotomicSixInt.zeta]

private lemma strand_six_eq (i : Fin (6 - 1)) : strand i = ⟨i.1, by omega⟩ :=
  Fin.ext (val_strand i)

private lemma strandSucc_six_eq (i : Fin (6 - 1)) : strandSucc i = ⟨i.1 + 1, by omega⟩ :=
  Fin.ext (val_strandSucc i)

private def nonConicWordEval (ζ : NonConicCyclotomicSixInt) :
    List (BraidLetter 6) → (Fin 6 → NonConicCyclotomicSixInt) →
      (Fin 6 → NonConicCyclotomicSixInt)
  | [], v => v
  | .pos i :: ls, v =>
    nonConicWordEval ζ ls fun q ↦
      if q.1 = i.1 then v ⟨i.1 + 1, by omega⟩
      else if q.1 = i.1 + 1 then
        v ⟨i.1, by omega⟩ * ζ + v ⟨i.1 + 1, by omega⟩ - v ⟨i.1 + 1, by omega⟩ * ζ
      else v q
  | .neg i :: ls, v =>
    nonConicWordEval ζ ls fun q ↦
      if q.1 = i.1 then
        (v ⟨i.1 + 1, by omega⟩ - v ⟨i.1, by omega⟩ + v ⟨i.1, by omega⟩ * ζ) * (1 - ζ)
      else if q.1 = i.1 + 1 then v ⟨i.1, by omega⟩
      else v q

private lemma ambientBraidWordMap_nonConic_eq_eval :
    ∀ (w : List (BraidLetter 6)) (v : Fin 6 → NonConicCyclotomicSixInt),
      ambientBraidWordMap
        (zariskiNonConicSeedTuple NonConicCyclotomicSixInt.zeta
          NonConicCyclotomicSixInt.zeta_sq_sub_add_one) w v =
        nonConicWordEval NonConicCyclotomicSixInt.zeta w v
  | [], _ => rfl
  | l :: ls, v => by
    simp only [ambientBraidWordMap_cons, LinearMap.comp_apply,
      hurwitzRightAction_zariskiNonConicSeedTuple_letter,
      ambientBraidWordMap_nonConic_eq_eval ls]
    cases l with
    | pos i =>
      refine congrArg (nonConicWordEval NonConicCyclotomicSixInt.zeta ls) (funext fun q ↦ ?_)
      simp only [ambientBraidLetterMap_pos, ambientBraidGenMap_def, seed_conj_eq,
        rightAct_zariskiNonConicSeedTuple, strand_six_eq, strandSucc_six_eq, Fin.ext_iff]
    | neg i =>
      refine congrArg (nonConicWordEval NonConicCyclotomicSixInt.zeta ls) (funext fun q ↦ ?_)
      simp only [ambientBraidLetterMap_neg, ambientBraidGenInvMap_def,
        rightAct_zariskiNonConicSeedTuple_inv, rightAct_zariskiNonConicSeedTuple,
        strand_six_eq, strandSucc_six_eq, Fin.ext_iff]

private lemma zariskiNonConicMat_z6_spec (j : Fin 18) (r c : Fin 4) :
    let v' := ambientBraidWordMap
      (zariskiNonConicSeedTuple NonConicCyclotomicSixInt.zeta
        NonConicCyclotomicSixInt.zeta_sq_sub_add_one)
      (zariskiNonConicBraidWords j) (zariskiNonConicCocycleVec NonConicCyclotomicSixInt.zeta r)
    let c0 := v' 0 - v' 5; let c1 := v' 1 + NonConicCyclotomicSixInt.zeta * c0 - v' 5
    let c2 := v' 2 + NonConicCyclotomicSixInt.zeta * c1 - v' 5
    let c3 := v' 3 + NonConicCyclotomicSixInt.zeta * c2 - v' 5
    (![c0, c1, c2, c3] : Fin 4 → NonConicCyclotomicSixInt) c =
      zariskiNonConicMat NonConicCyclotomicSixInt.zeta j r c := by
  simp only [ambientBraidWordMap_nonConic_eq_eval]
  fin_cases j <;> fin_cases r <;> fin_cases c <;> decide

/-- **Matrix representation of `zariskiNonConicRadonTuple`**: in
`zariskiNonConicQuotientBasis ζ hζ`, the right monodromy action of
`zariskiNonConicRadonTuple ζ hζ j` is row-vector multiplication by `zariskiNonConicMat ζ j`. -/
theorem zariskiNonConicRadonTuple_matrix {k : Type*} [Field k] (ζ : k) (hζ : ζ ^ 2 - ζ + 1 = 0)
    (j : Fin 18) (x : ParabolicQuotient (zariskiNonConicSeedTuple ζ hζ)) :
    (zariskiNonConicQuotientBasis ζ hζ).repr (rightAct (zariskiNonConicRadonTuple ζ hζ j) x) =
      Matrix.vecMul ((zariskiNonConicQuotientBasis ζ hζ).repr x) (zariskiNonConicMat ζ j) := by
  let b := zariskiNonConicQuotientBasis ζ hζ
  have hx : x = ∑ r : Fin 4, b.repr x r • b r := (b.sum_repr x).symm
  conv_lhs => rw [hx]
  rw [rightAct_def, map_sum, map_sum]; ext c
  simp only [← rightAct_def, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  refine congrArg (fun t : k ↦ b.repr x r * t) ?_
  rw [zariskiNonConicQuotientBasis_apply, zariskiNonConicRadonTuple,
    radonMonodromyTuple_apply_mk_of_word _ _ _ j (zariskiNonConicBraidWords j) rfl,
    zariskiNonConicQuotientBasis_repr_mk]
  have hvec : ambientBraidWordMap (zariskiNonConicSeedTuple ζ hζ) (zariskiNonConicBraidWords j)
        (zariskiNonConicCocycleSubmoduleVec ζ hζ r).1 =
      fun q ↦ NonConicCyclotomicSixInt.evalHom ζ hζ
        (ambientBraidWordMap (zariskiNonConicSeedTuple NonConicCyclotomicSixInt.zeta
          NonConicCyclotomicSixInt.zeta_sq_sub_add_one) (zariskiNonConicBraidWords j)
          (zariskiNonConicCocycleVec NonConicCyclotomicSixInt.zeta r) q) := by
    ext q; have h0 : (zariskiNonConicCocycleSubmoduleVec ζ hζ r).1 =
        fun p ↦ NonConicCyclotomicSixInt.evalHom ζ hζ
          (zariskiNonConicCocycleVec NonConicCyclotomicSixInt.zeta r p) :=
      funext fun p ↦ zariskiNonConicCocycleVec_evalHom ζ hζ r p
    rw [h0, ambientBraidWordMap_nonConic_comm]
  simp only [hvec, zariskiNonConicMat_evalHom ζ hζ, ← zariskiNonConicMat_z6_spec j r c]
  fin_cases c <;>
    simp [NonConicCyclotomicSixInt.evalHom_zeta, -NonConicCyclotomicSixInt.evalHom_apply]

end BraidMonodromyMatrices

/-! ### 4. Reduction Modulo `(2ζ - 1)` and Surjectivity onto `Sp_4(3)` -/

section SymplecticReduction

/-- The `j`-th generator matrix over `NonConicCyclotomicSixInt`. -/
def nonConicZ6Gen (j : Fin 18) : Matrix (Fin 4) (Fin 4) NonConicCyclotomicSixInt :=
  zariskiNonConicMat NonConicCyclotomicSixInt.zeta j

/-- Definitional characterization of `nonConicZ6Gen`. -/
theorem nonConicZ6Gen_def :
    nonConicZ6Gen = fun j ↦ zariskiNonConicMat NonConicCyclotomicSixInt.zeta j := rfl

/-- Evaluation of `nonConicZ6Gen` at `j : Fin 18`. -/
@[simp]
theorem nonConicZ6Gen_apply (j : Fin 18) :
    nonConicZ6Gen j = zariskiNonConicMat NonConicCyclotomicSixInt.zeta j := rfl

/-- Every generator matrix `nonConicZ6Gen j` has order dividing `3`. -/
theorem nonConicZ6Gen_cube (j : Fin 18) :
    nonConicZ6Gen j * (nonConicZ6Gen j * nonConicZ6Gen j) = 1 := by fin_cases j <;> decide

/-- The `j`-th invertible generator in `GL_4(ℤ[ζ_6])`. -/
def nonConicZ6Unit (j : Fin 18) : (Matrix (Fin 4) (Fin 4) NonConicCyclotomicSixInt)ˣ where
  val := nonConicZ6Gen j
  inv := nonConicZ6Gen j * nonConicZ6Gen j
  val_inv := nonConicZ6Gen_cube j
  inv_val := by rw [mul_assoc, nonConicZ6Gen_cube j]

/-- Subgroup of `GL_4(ℤ[ζ_6])` generated by `nonConicZ6Unit`. -/
def nonConicZ6Group : Subgroup (Matrix (Fin 4) (Fin 4) NonConicCyclotomicSixInt)ˣ :=
  Subgroup.closure (Set.range nonConicZ6Unit)

/-- Definitional characterization of `nonConicZ6Group`. -/
theorem nonConicZ6Group_def :
    nonConicZ6Group = Subgroup.closure (Set.range nonConicZ6Unit) := rfl

/-- Membership characterization for `nonConicZ6Group`. -/
@[simp]
theorem nonConicZ6Group_apply (g : (Matrix (Fin 4) (Fin 4) NonConicCyclotomicSixInt)ˣ) :
    g ∈ nonConicZ6Group ↔ g ∈ Subgroup.closure (Set.range nonConicZ6Unit) := Iff.rfl

private lemma nonConicZ6Unit_cube (j : Fin 18) : nonConicZ6Unit j ^ 3 = 1 := by
  apply Units.ext
  simpa [pow_succ, pow_zero, one_mul, mul_assoc, nonConicZ6Unit] using nonConicZ6Gen_cube j

/-- Every element of `nonConicZ6Group` lies in the submonoid generated by `nonConicZ6Unit`. -/
theorem nonConicZ6Group_le_submonoid :
    (nonConicZ6Group : Set (Matrix (Fin 4) (Fin 4) NonConicCyclotomicSixInt)ˣ) ⊆
      (Submonoid.closure (Set.range nonConicZ6Unit) :
        Set (Matrix (Fin 4) (Fin 4) NonConicCyclotomicSixInt)ˣ) := by
  let H : Subgroup (Matrix (Fin 4) (Fin 4) NonConicCyclotomicSixInt)ˣ :=
    { carrier := Submonoid.closure (Set.range nonConicZ6Unit)
      one_mem' := one_mem _
      mul_mem' := mul_mem
      inv_mem' := by
        intro x hx
        refine Submonoid.closure_induction
          (motive := fun z _ ↦ z⁻¹ ∈ Submonoid.closure (Set.range nonConicZ6Unit))
          (fun z hz ↦ ?_) (by simp)
          (fun a b _ _ iha ihb ↦ by rw [mul_inv_rev]; exact mul_mem ihb iha) hx
        rcases hz with ⟨j, rfl⟩
        have hinv : (nonConicZ6Unit j)⁻¹ = nonConicZ6Unit j * nonConicZ6Unit j := by
          apply mul_left_cancel (a := nonConicZ6Unit j)
          rw [mul_inv_cancel, ← pow_two, ← pow_succ', nonConicZ6Unit_cube]
        rw [hinv]
        exact mul_mem (Submonoid.subset_closure ⟨j, rfl⟩) (Submonoid.subset_closure ⟨j, rfl⟩) }
  exact (Subgroup.closure_le (K := H)).mpr (fun _ hx ↦ Submonoid.subset_closure hx)

/-- Conjugating matrix `Q ∈ GL_4(𝔽_3)` aligning the reduced form with
`Matrix.J (Fin 2) (ZMod 3)`. -/
def spConjQ : Matrix (Fin 4) (Fin 4) (ZMod 3) :=
  Matrix.of ![![1, 0, 0, 0], ![1, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

/-- Inverse of `spConjQ` over `ZMod 3`. -/
def spConjQInv : Matrix (Fin 4) (Fin 4) (ZMod 3) :=
  Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0], ![2, 1, 0, 0], ![0, 0, 0, 1]]

/-- `spConjQInv` is the left inverse of `spConjQ` over `ZMod 3`. -/
theorem spConjQInv_mul_spConjQ : spConjQInv * spConjQ = 1 := by decide

/-- Reduction modulo `(2ζ - 1)` followed by conjugation by `spConjQ` and reindexing along
`finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4`. -/
def projectToSp4Mat (M : Matrix (Fin 4) (Fin 4) NonConicCyclotomicSixInt) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3) :=
  (spConjQ * RingHom.mapMatrix NonConicCyclotomicSixInt.modThreeHom M * spConjQInv).submatrix
    finSumFinEquiv finSumFinEquiv

/-- Definitional characterization of `projectToSp4Mat`. -/
theorem projectToSp4Mat_def :
    projectToSp4Mat = fun M ↦
      (spConjQ * RingHom.mapMatrix NonConicCyclotomicSixInt.modThreeHom M * spConjQInv).submatrix
        finSumFinEquiv finSumFinEquiv := rfl

/-- Evaluation of `projectToSp4Mat` on a matrix `M`. -/
@[simp]
theorem projectToSp4Mat_apply (M : Matrix (Fin 4) (Fin 4) NonConicCyclotomicSixInt) :
    projectToSp4Mat M =
      (spConjQ * RingHom.mapMatrix NonConicCyclotomicSixInt.modThreeHom M * spConjQInv).submatrix
        finSumFinEquiv finSumFinEquiv := rfl

/-- `projectToSp4Mat` preserves the identity matrix. -/
theorem projectToSp4Mat_one : projectToSp4Mat 1 = 1 := by decide

/-- `projectToSp4Mat` preserves matrix multiplication. -/
theorem projectToSp4Mat_mul (M₁ M₂ : Matrix (Fin 4) (Fin 4) NonConicCyclotomicSixInt) :
    projectToSp4Mat (M₁ * M₂) = projectToSp4Mat M₁ * projectToSp4Mat M₂ := by
  have hconj :
      spConjQ * RingHom.mapMatrix NonConicCyclotomicSixInt.modThreeHom (M₁ * M₂) * spConjQInv =
        (spConjQ * RingHom.mapMatrix NonConicCyclotomicSixInt.modThreeHom M₁ * spConjQInv) *
          (spConjQ * RingHom.mapMatrix NonConicCyclotomicSixInt.modThreeHom M₂ * spConjQInv) := by
    rw [map_mul]
    calc
      spConjQ * (RingHom.mapMatrix NonConicCyclotomicSixInt.modThreeHom M₁ *
          RingHom.mapMatrix NonConicCyclotomicSixInt.modThreeHom M₂) * spConjQInv
        = spConjQ * RingHom.mapMatrix NonConicCyclotomicSixInt.modThreeHom M₁ *
            (spConjQInv * spConjQ) *
            RingHom.mapMatrix NonConicCyclotomicSixInt.modThreeHom M₂ * spConjQInv := by
          rw [spConjQInv_mul_spConjQ]; simp [Matrix.mul_assoc]
      _ = _ := by simp [Matrix.mul_assoc]
  rw [projectToSp4Mat_apply, projectToSp4Mat_apply, projectToSp4Mat_apply, hconj]
  ext r c
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) fun k ↦
    (spConjQ * RingHom.mapMatrix NonConicCyclotomicSixInt.modThreeHom M₁ * spConjQInv)
      (finSumFinEquiv r) k *
    (spConjQ * RingHom.mapMatrix NonConicCyclotomicSixInt.modThreeHom M₂ * spConjQInv)
      k (finSumFinEquiv c)).symm

private lemma projectToSp4Mat_gen_mem (j : Fin 18) :
    projectToSp4Mat (nonConicZ6Unit j).1 ∈ Matrix.symplecticGroup (Fin 2) (ZMod 3) := by
  rw [_root_.SymplecticGroup.mem_iff']
  fin_cases j <;> decide

/-- Every element of `nonConicZ6Group` projects into `Matrix.symplecticGroup (Fin 2) (ZMod 3)`. -/
theorem projectToSp4Mat_mem {g : (Matrix (Fin 4) (Fin 4) NonConicCyclotomicSixInt)ˣ}
    (hg : g ∈ nonConicZ6Group) :
    projectToSp4Mat g.1 ∈ Matrix.symplecticGroup (Fin 2) (ZMod 3) := by
  have hsub : g ∈ Submonoid.closure (Set.range nonConicZ6Unit) := nonConicZ6Group_le_submonoid hg
  clear hg
  generalize hs : Set.range nonConicZ6Unit = s at hsub
  induction hsub using Submonoid.closure_induction with
  | mem x hx => rw [← hs] at hx; rcases hx with ⟨j, rfl⟩; exact projectToSp4Mat_gen_mem j
  | one => rw [Units.val_one, projectToSp4Mat_one]; exact one_mem _
  | mul x y _ _ ihx ihy => rw [Units.val_mul, projectToSp4Mat_mul]; exact mul_mem ihx ihy

/-- Reduction group homomorphism `nonConicZ6Group →* Matrix.symplecticGroup (Fin 2) (ZMod 3)`. -/
def reduceSp4Z6 : nonConicZ6Group →* Matrix.symplecticGroup (Fin 2) (ZMod 3) where
  toFun g := ⟨projectToSp4Mat g.1.1, projectToSp4Mat_mem g.2⟩
  map_one' := Subtype.ext projectToSp4Mat_one
  map_mul' g₁ g₂ := Subtype.ext (projectToSp4Mat_mul g₁.1.1 g₂.1.1)

/-- Definitional characterization of `reduceSp4Z6`. -/
theorem reduceSp4Z6_def :
    reduceSp4Z6 =
      { toFun := fun g ↦ ⟨projectToSp4Mat g.1.1, projectToSp4Mat_mem g.2⟩
        map_one' := Subtype.ext projectToSp4Mat_one
        map_mul' := fun g₁ g₂ ↦ Subtype.ext (projectToSp4Mat_mul g₁.1.1 g₂.1.1) } := rfl

/-- Evaluation of `reduceSp4Z6` on `g : nonConicZ6Group`. -/
@[simp]
theorem reduceSp4Z6_apply (g : nonConicZ6Group) :
    reduceSp4Z6 g = ⟨projectToSp4Mat g.1.1, projectToSp4Mat_mem g.2⟩ := rfl

private def transSp4Index : Fin 4 → Fin 18 | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 5

private def transSp4Gen (i : Fin 4) : Matrix.symplecticGroup (Fin 2) (ZMod 3) :=
  reduceSp4Z6 ⟨nonConicZ6Unit (transSp4Index i), Subgroup.subset_closure ⟨_, rfl⟩⟩

private lemma transSp4Gen_mem_range (i : Fin 4) : transSp4Gen i ∈ reduceSp4Z6.range :=
  ⟨⟨nonConicZ6Unit (transSp4Index i), Subgroup.subset_closure ⟨_, rfl⟩⟩, rfl⟩

private def evalTransSp4Word : List (Fin 4) → Matrix.symplecticGroup (Fin 2) (ZMod 3)
  | [] => 1
  | i :: is => transSp4Gen i * evalTransSp4Word is

private lemma evalTransSp4Word_mem_range (w : List (Fin 4)) :
    evalTransSp4Word w ∈ reduceSp4Z6.range := by
  induction w with
  | nil => exact reduceSp4Z6.range.one_mem
  | cons i is ih => exact reduceSp4Z6.range.mul_mem (transSp4Gen_mem_range i) ih

private def evalTransSp4Mat : List (Fin 4) → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3)
  | [] => 1
  | i :: is => projectToSp4Mat (nonConicZ6Gen (transSp4Index i)) * evalTransSp4Mat is

private lemma coe_evalTransSp4Word (w : List (Fin 4)) :
    (evalTransSp4Word w : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3)) =
      evalTransSp4Mat w := by
  induction w with
  | nil => rfl
  | cons i is ih =>
    have hgen : (transSp4Gen i : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3)) =
        projectToSp4Mat (nonConicZ6Gen (transSp4Index i)) := by
      simp [transSp4Gen, reduceSp4Z6_apply, nonConicZ6Unit]
    change (transSp4Gen i : Matrix _ _ _) * (evalTransSp4Word is : Matrix _ _ _) =
      projectToSp4Mat (nonConicZ6Gen (transSp4Index i)) * evalTransSp4Mat is
    rw [hgen, ih]

private def transSp4WordTable : Vector (List (Fin 4)) 81 :=
  #v[[], [1,3,2,2,1,1,0], [1,3,3,1,0], [3,0,0], [1,3,3,2,1,0,0], [1,2,0,1,3,3], [3,1,2,2,1,3],
     [3,3], [1,2,2,1,3,3], [3,2,1,1,0], [3,2,2,1,1,0], [3,1,1,0], [3,3,1,0,0], [3,3,2,1,0,0],
     [3,3,2,2,1,0,0], [2,2,1,1,3,3], [1,1,3,3], [2,1,1,3,3], [3,3,2,2,1,0], [3,3,2,1,0], [3,3,1,0],
     [0,1,3,3], [2,2,0,1,3,3], [2,0,1,3,3], [2,1,3,3], [1,3,3], [2,2,1,3,3], [], [1,2,0,1,1,0],
     [1,3,2,1,1,3], [0,1,3,2,1,1,3], [0], [1,2,2,1,0], [0,1,2,2,1,0], [1,2,2,1,0,0], [0,0],
     [0,1,1,0], [2,0,1,1,0], [2,2,0,1,1,0], [2,2,1,1,0], [1,1,0], [2,1,1,0], [2,1,0,0],
     [2,2,1,0,0], [1,0,0], [3,1,1,3], [3,2,2,1,1,3], [3,2,1,1,3], [2,1,0], [1,0], [2,2,1,0],
     [2,2,1,1,0,0], [2,1,1,0,0], [1,1,0,0], [0,1,2,2,1,3], [0,3], [1,2,2,1,0,3], [3,1,2,0,1,1,0],
     [1,2,2,1,3], [3], [0,0,3], [1,3,3,2,1,1,0], [1,3,2,1,0], [3,2,2,1,0,0], [3,1,0,0],
     [3,2,1,0,0], [2,1,3], [2,2,1,3], [1,3], [3,3,1,1,0], [3,3,2,1,1,0], [1,1,3,2,1,0],
     [2,1,0,3], [1,0,3], [2,2,1,0,3], [2,2,1,1,3], [2,1,1,3], [1,1,3], [3,1,0], [3,2,2,1,0],
     [3,2,1,0]]

private def transSp4VecWord (v : (Fin 2 ⊕ Fin 2) → ZMod 3) : List (Fin 4) :=
  let idx := 27 * (v (Sum.inl 0)).val + 9 * (v (Sum.inl 1)).val +
    3 * (v (Sum.inr 0)).val + (v (Sum.inr 1)).val
  transSp4WordTable.getD idx []

private lemma evalTransSp4Mat_mulVec (v : (Fin 2 ⊕ Fin 2) → ZMod 3) (hv : v ≠ 0) :
    evalTransSp4Mat (transSp4VecWord v) *ᵥ Pi.single (Sum.inl 0) 1 = v := by
  revert v hv; decide

private lemma reduceSp4Z6_range_eq_top : reduceSp4Z6.range = ⊤ := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let v₀ : (Fin 2 ⊕ Fin 2) → ZMod 3 := Pi.single (Sum.inl 0) 1
  refine Matrix.SymplecticGroup.transvectionSubgroup_closure_eq_top_of_transitive
    reduceSp4Z6.range ⟨v₀, ?_, ?_, ?_⟩
  · decide
  · have h17 :
        reduceSp4Z6 ⟨nonConicZ6Unit 17, Subgroup.subset_closure ⟨_, rfl⟩⟩ =
          Matrix.SymplecticGroup.symplecticTransvectionElem v₀ 1 := by
      apply Subtype.ext
      rw [reduceSp4Z6_apply, Matrix.SymplecticGroup.coe_symplecticTransvectionElem,
        Matrix.symplecticTransvection_eq_one_add]
      decide
    rw [← h17]
    exact ⟨⟨nonConicZ6Unit 17, Subgroup.subset_closure ⟨_, rfl⟩⟩, rfl⟩
  · intro v hv
    refine ⟨evalTransSp4Word (transSp4VecWord v),
      evalTransSp4Word_mem_range (transSp4VecWord v), ?_⟩
    rw [coe_evalTransSp4Word]
    exact evalTransSp4Mat_mulVec v hv

/-- Reduction modulo `(2ζ - 1)` maps `nonConicZ6Group` surjectively onto `Sp_4(ZMod 3)`. -/
theorem reduceSp4Z6_surjective : Function.Surjective reduceSp4Z6 := by
  rw [← MonoidHom.range_eq_top]
  exact reduceSp4Z6_range_eq_top

end SymplecticReduction


end Papers.arxiv_2308_02379

end
