module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahem Yakzan Hasan, Rudra Narayan Padhan,
   "Finite-dimensional nilpotent Lie superalgebras of class two and skew-supersymmetric bilinear
   maps", arXiv:2303.15088, https://arxiv.org/abs/2303.15088. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2303.15088/README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.Heisenberg
public import Papers.arxiv_2303_15088.CategoryEquivalenceDefs
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Schur Multiplier and Epicenter in $\mathcal{SSKE}$

Formalization of even/odd bilinear maps, jacobiator submodule $X_f$, graded exterior square,
Schur multiplier $\mathcal{M}(f)$, epicenter $Z^*(f)$, and quotient behavior in Section 3 of
Ibrahem Yakzan Hasan and Rudra Narayan Padhan, "Finite-dimensional nilpotent Lie superalgebras of
class two and skew-supersymmetric bilinear maps" (`arXiv:2303.15088`, lines 665–760).

## Main declarations

- `Papers.«arxiv-2303.15088».IsEvenSSKE`, `Papers.«arxiv-2303.15088».isEvenSSKE_iff`,
  `Papers.«arxiv-2303.15088».IsOddSSKE`, `Papers.«arxiv-2303.15088».isOddSSKE_iff`: even and odd
  bilinear maps in $\mathcal{SSKE}$ (line 665).
- `Papers.«arxiv-2303.15088».jacobiatorSubmodule`,
  `Papers.«arxiv-2303.15088».superExteriorRelSubmodule`,
  `Papers.«arxiv-2303.15088».SuperExteriorSquare`, `Papers.«arxiv-2303.15088».superWedge`,
  `Papers.«arxiv-2303.15088».superExteriorMap`,
  `Papers.«arxiv-2303.15088».superExteriorMap_surjective`,
  `Papers.«arxiv-2303.15088».sskeSchurMultiplier`: $X_f$, $V \wedge_{\mathrm{super}} V$, $\rho$,
  and $\mathcal{M}(f)$ (lines 666–669).
- `Papers.«arxiv-2303.15088».sskeEpicenter`, `Papers.«arxiv-2303.15088».quotientSSKEObj`,
  `Papers.«arxiv-2303.15088».map_sskeEpicenter_le_quotient`: epicenter $Z^*(f)$
  (`\label{def44}`, lines 691–694) and quotient inclusion (`\label{lem4.7}`, lines 746–748).
-/

public section

namespace Papers.arxiv_2303_15088

open Superalgebra TensorProduct
open LieSuperalgebra hiding Module Subalgebra Equiv

universe u

private lemma map_units_smul {F M N : Type*} [Field F] [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] (f : M →ₗ[F] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_mem {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    (S : Submodule F M) (u : ℤˣ) {x : M} (hx : u • x ∈ S) : x ∈ S := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using hx
  · simpa using S.neg_mem hx

private lemma units_smul_mem_of_mem {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    (S : Submodule F M) (u : ℤˣ) {x : M} (hx : x ∈ S) : u • x ∈ S := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using hx
  · simpa using S.neg_mem hx

private lemma self_eq_zero_of_skew_even {F W : Type*} [Field F] [NeZero (2 : F)]
    [AddCommGroup W] [Module F W] {w : W}
    (h : w = -(Superalgebra.koszulSign 0 0 • w)) : w = 0 := by
  have h1 : w = -w := by simpa using h
  have h2 : (2 : F) • w = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr h1
  exact (smul_eq_zero.mp h2).resolve_left (NeZero.ne (2 : F))

private lemma f_mem_grading {F : Type u} [Field F] (A : SSKEObj F) {i j : ZMod 2} {x y : A.V}
    (hx : x ∈ A.𝒱 i) (hy : y ∈ A.𝒱 j) : A.f x y ∈ A.𝒲 (i + j) :=
  (isGradingPreservingBilinear_iff.mp A.gradingPreserving) i j x y hx hy

private lemma f_skew {F : Type u} [Field F] (A : SSKEObj F) {i j : ZMod 2} {x y : A.V}
    (hx : x ∈ A.𝒱 i) (hy : y ∈ A.𝒱 j) :
    A.f x y = -(Superalgebra.koszulSign i j • A.f y x) :=
  (isSkewSuperSymmetricBilinear_iff.mp A.skewSuperSymmetric) i j x y hx hy

/-! ### Section 1: Even and odd bilinear maps in $\mathcal{SSKE}$ -/

section EvenOdd

/-- An object `A : SSKEObj F` is **even** if `A.f` vanishes on `V₀ × V₁` and `V₁ × V₀`
(Section 3, line 665). -/
def IsEvenSSKE {F : Type u} [Field F] (A : SSKEObj F) : Prop :=
  (∀ x ∈ A.𝒱 0, ∀ y ∈ A.𝒱 1, A.f x y = 0) ∧ (∀ x ∈ A.𝒱 1, ∀ y ∈ A.𝒱 0, A.f x y = 0)

/-- Characterization of `IsEvenSSKE A`. -/
@[simp, grind =] theorem isEvenSSKE_iff {F : Type u} [Field F] (A : SSKEObj F) :
    IsEvenSSKE A ↔
      (∀ x ∈ A.𝒱 0, ∀ y ∈ A.𝒱 1, A.f x y = 0) ∧ (∀ x ∈ A.𝒱 1, ∀ y ∈ A.𝒱 0, A.f x y = 0) :=
  Iff.rfl

/-- An object `A : SSKEObj F` is **odd** if `A.f` vanishes on `V₀ × V₀` and `V₁ × V₁`
(Section 3, line 665). -/
def IsOddSSKE {F : Type u} [Field F] (A : SSKEObj F) : Prop :=
  (∀ x ∈ A.𝒱 0, ∀ y ∈ A.𝒱 0, A.f x y = 0) ∧ (∀ x ∈ A.𝒱 1, ∀ y ∈ A.𝒱 1, A.f x y = 0)

/-- Characterization of `IsOddSSKE A`. -/
@[simp, grind =] theorem isOddSSKE_iff {F : Type u} [Field F] (A : SSKEObj F) :
    IsOddSSKE A ↔
      (∀ x ∈ A.𝒱 0, ∀ y ∈ A.𝒱 0, A.f x y = 0) ∧ (∀ x ∈ A.𝒱 1, ∀ y ∈ A.𝒱 1, A.f x y = 0) :=
  Iff.rfl

/-- For skew-supersymmetric `A`, `IsEvenSSKE A` holds iff `A.f` vanishes on `V₀ × V₁`. -/
theorem isEvenSSKE_iff_zero_one {F : Type u} [Field F] (A : SSKEObj F) :
    IsEvenSSKE A ↔ ∀ x ∈ A.𝒱 0, ∀ y ∈ A.𝒱 1, A.f x y = 0 := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun x hx y hy ↦ ?_⟩⟩
  rw [f_skew A hx hy, h y hy x hx, smul_zero, neg_zero]

/-- If `A : SSKEObj F` is even, then `A.𝒲 1 = ⊥` and `Module.finrank F (A.𝒲 1) = 0`. -/
theorem finrank_W_one_eq_zero_of_isEvenSSKE {F : Type u} [Field F] {A : SSKEObj F}
    (heven : IsEvenSSKE A) : Module.finrank F (A.𝒲 1) = 0 := by
  have htop : (⊤ : Submodule F A.W) ≤ A.𝒲 0 := by
    rw [← A.span_range, Submodule.span_le]
    rintro _ ⟨x, y, rfl⟩
    rw [← proj_zero_add_proj_one A.𝒱 x, ← proj_zero_add_proj_one A.𝒱 y]
    simp only [map_add, LinearMap.add_apply]
    rw [heven.1 _ (proj_mem A.𝒱 0 x) _ (proj_mem A.𝒱 1 y),
      heven.2 _ (proj_mem A.𝒱 1 x) _ (proj_mem A.𝒱 0 y), add_zero, zero_add]
    exact add_mem
      ((show (0 : ZMod 2) + 0 = 0 by decide) ▸
        f_mem_grading A (proj_mem A.𝒱 0 x) (proj_mem A.𝒱 0 y))
      ((show (1 : ZMod 2) + 1 = 0 by decide) ▸
        f_mem_grading A (proj_mem A.𝒱 1 x) (proj_mem A.𝒱 1 y))
  have hbot : A.𝒲 1 = ⊥ :=
    eq_bot_iff.mpr fun w hw ↦ (Superalgebra.isCompl A.𝒲).disjoint.le_bot ⟨htop trivial, hw⟩
  rw [hbot, finrank_bot]

/-- If `A : SSKEObj F` is odd, then `A.𝒲 0 = ⊥` and `Module.finrank F (A.𝒲 0) = 0`. -/
theorem finrank_W_zero_eq_zero_of_isOddSSKE {F : Type u} [Field F] {A : SSKEObj F}
    (hodd : IsOddSSKE A) : Module.finrank F (A.𝒲 0) = 0 := by
  have htop : (⊤ : Submodule F A.W) ≤ A.𝒲 1 := by
    rw [← A.span_range, Submodule.span_le]
    rintro _ ⟨x, y, rfl⟩
    rw [← proj_zero_add_proj_one A.𝒱 x, ← proj_zero_add_proj_one A.𝒱 y]
    simp only [map_add, LinearMap.add_apply]
    rw [hodd.1 _ (proj_mem A.𝒱 0 x) _ (proj_mem A.𝒱 0 y),
      hodd.2 _ (proj_mem A.𝒱 1 x) _ (proj_mem A.𝒱 1 y), zero_add, add_zero]
    exact add_mem
      ((show (1 : ZMod 2) + 0 = 1 by decide) ▸
        f_mem_grading A (proj_mem A.𝒱 1 x) (proj_mem A.𝒱 0 y))
      ((show (0 : ZMod 2) + 1 = 1 by decide) ▸
        f_mem_grading A (proj_mem A.𝒱 0 x) (proj_mem A.𝒱 1 y))
  have hbot : A.𝒲 0 = ⊥ :=
    eq_bot_iff.mpr fun w hw ↦ (Superalgebra.isCompl A.𝒲).disjoint.le_bot ⟨hw, htop trivial⟩
  rw [hbot, finrank_bot]

end EvenOdd

/-!
### Section 2: Jacobiator submodule $X_f$, graded exterior square, $\rho$, and $\mathcal{M}(f)$
-/

section Multiplier

/-- The jacobiator submodule `X_f ≤ A.V ⊗[F] A.W` generated by all graded cyclic sums
`(-1)^{|a||c|} a ⊗ f(b, c) + (-1)^{|b||a|} b ⊗ f(c, a) + (-1)^{|c||b|} c ⊗ f(a, b)`
for homogeneous `a, b, c ∈ A.V` (Section 3, line 666). -/
def jacobiatorSubmodule {F : Type u} [Field F] (A : SSKEObj F) : Submodule F (A.V ⊗[F] A.W) :=
  Submodule.span F
    {z : A.V ⊗[F] A.W | ∃ (i j k : ZMod 2) (a b c : A.V),
      a ∈ A.𝒱 i ∧ b ∈ A.𝒱 j ∧ c ∈ A.𝒱 k ∧
      z = Superalgebra.koszulSign i k • (a ⊗ₜ[F] A.f b c) +
          Superalgebra.koszulSign j i • (b ⊗ₜ[F] A.f c a) +
          Superalgebra.koszulSign k j • (c ⊗ₜ[F] A.f a b)}

/-- Every homogeneous cyclic jacobiator element belongs to `jacobiatorSubmodule A`. -/
theorem jacobiatorGen_mem_jacobiatorSubmodule {F : Type u} [Field F] (A : SSKEObj F)
    {i j k : ZMod 2} {a b c : A.V} (ha : a ∈ A.𝒱 i) (hb : b ∈ A.𝒱 j) (hc : c ∈ A.𝒱 k) :
    Superalgebra.koszulSign i k • (a ⊗ₜ[F] A.f b c) +
        Superalgebra.koszulSign j i • (b ⊗ₜ[F] A.f c a) +
        Superalgebra.koszulSign k j • (c ⊗ₜ[F] A.f a b) ∈ jacobiatorSubmodule A :=
  Submodule.subset_span ⟨i, j, k, a, b, c, ha, hb, hc, rfl⟩

/-- Containment criterion for `jacobiatorSubmodule A`. -/
theorem jacobiatorSubmodule_le_iff {F : Type u} [Field F] (A : SSKEObj F)
    {S : Submodule F (A.V ⊗[F] A.W)} :
    jacobiatorSubmodule A ≤ S ↔
      ∀ (i j k : ZMod 2) (a b c : A.V), a ∈ A.𝒱 i → b ∈ A.𝒱 j → c ∈ A.𝒱 k →
        Superalgebra.koszulSign i k • (a ⊗ₜ[F] A.f b c) +
          Superalgebra.koszulSign j i • (b ⊗ₜ[F] A.f c a) +
          Superalgebra.koszulSign k j • (c ⊗ₜ[F] A.f a b) ∈ S := by
  rw [jacobiatorSubmodule, Submodule.span_le]
  exact ⟨fun h i j k a b c ha hb hc ↦ h ⟨i, j, k, a, b, c, ha, hb, hc, rfl⟩,
    by rintro h _ ⟨i, j, k, a, b, c, ha, hb, hc, rfl⟩; exact h i j k a b c ha hb hc⟩

/-- Relation submodule defining the graded exterior square `V ∧_super V`: generated by
`a ⊗ₜ b + (-1)^{|a||b|} (b ⊗ₜ a)` for homogeneous `a ∈ 𝒱 i, b ∈ 𝒱 j`, and `a ⊗ₜ a` for
even `a ∈ 𝒱 0` (Section 3, line 667). -/
def superExteriorRelSubmodule (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (𝒱 : ZMod 2 → Submodule F V) : Submodule F (V ⊗[F] V) :=
  Submodule.span F
    ({t : V ⊗[F] V | ∃ (i j : ZMod 2) (a b : V), a ∈ 𝒱 i ∧ b ∈ 𝒱 j ∧
        t = a ⊗ₜ[F] b + Superalgebra.koszulSign i j • (b ⊗ₜ[F] a)} ∪
     {t : V ⊗[F] V | ∃ (a : V), a ∈ 𝒱 0 ∧ t = a ⊗ₜ[F] a})

/-- The graded exterior square `V ∧_super V = (V ⊗[F] V) ⧸ superExteriorRelSubmodule F 𝒱`
of a vector superspace `(V, 𝒱)` (Section 3, line 667). -/
abbrev SuperExteriorSquare (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (𝒱 : ZMod 2 → Submodule F V) : Type _ :=
  (V ⊗[F] V) ⧸ superExteriorRelSubmodule F 𝒱

/-- The graded wedge product `V →ₗ[F] V →ₗ[F] SuperExteriorSquare F 𝒱` sending `(u, v)` to the
coset of `u ⊗ₜ[F] v`. -/
@[expose] def superWedge (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (𝒱 : ZMod 2 → Submodule F V) : V →ₗ[F] V →ₗ[F] SuperExteriorSquare F 𝒱 :=
  LinearMap.mk₂ F (fun u v ↦ (superExteriorRelSubmodule F 𝒱).mkQ (u ⊗ₜ[F] v))
    (fun _ _ _ ↦ by rw [TensorProduct.add_tmul, map_add])
    (fun c u v ↦ by rw [← TensorProduct.smul_tmul', map_smul])
    (fun _ _ _ ↦ by rw [TensorProduct.tmul_add, map_add])
    (fun _ _ _ ↦ by rw [TensorProduct.tmul_smul, map_smul])

/-- Evaluation of `superWedge F 𝒱`. -/
theorem superWedge_apply (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (𝒱 : ZMod 2 → Submodule F V) (u v : V) :
    superWedge F 𝒱 u v = (superExteriorRelSubmodule F 𝒱).mkQ (u ⊗ₜ[F] v) :=
  rfl

/-- Graded skew-symmetry of `superWedge F 𝒱` on homogeneous elements. -/
theorem superWedge_skew {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (𝒱 : ZMod 2 → Submodule F V) {i j : ZMod 2} {a b : V} (ha : a ∈ 𝒱 i) (hb : b ∈ 𝒱 j) :
    superWedge F 𝒱 a b = -(Superalgebra.koszulSign i j • superWedge F 𝒱 b a) := by
  have hmem : a ⊗ₜ[F] b + Superalgebra.koszulSign i j • (b ⊗ₜ[F] a) ∈
      superExteriorRelSubmodule F 𝒱 :=
    Submodule.subset_span (Or.inl ⟨i, j, a, b, ha, hb, rfl⟩)
  have hq : superWedge F 𝒱 a b + Superalgebra.koszulSign i j • superWedge F 𝒱 b a = 0 := by
    rw [superWedge_apply, superWedge_apply, ← map_units_smul, ← map_add]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hmem
  exact eq_neg_of_add_eq_zero_left hq

/-- Vanishing of `superWedge F 𝒱 a a` on even elements `a ∈ 𝒱 0`. -/
@[simp] theorem superWedge_self_even {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (𝒱 : ZMod 2 → Submodule F V) {a : V} (ha : a ∈ 𝒱 0) :
    superWedge F 𝒱 a a = 0 := by
  rw [superWedge_apply]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (Or.inr ⟨a, ha, rfl⟩))

/-- The canonical surjection `ρ : SuperExteriorSquare F A.𝒱 →ₗ[F] A.W` sending `u ∧ v` to
`A.f u v` (Section 3, line 667). -/
def superExteriorMap {F : Type u} [Field F] [NeZero (2 : F)] (A : SSKEObj F) :
    SuperExteriorSquare F A.𝒱 →ₗ[F] A.W :=
  (superExteriorRelSubmodule F A.𝒱).liftQ (TensorProduct.lift A.f) (by
    rw [superExteriorRelSubmodule, Submodule.span_le]
    rintro _ (⟨i, j, a, b, ha, hb, rfl⟩ | ⟨a, ha, rfl⟩)
    · change TensorProduct.lift A.f (a ⊗ₜ[F] b + Superalgebra.koszulSign i j • (b ⊗ₜ[F] a)) = 0
      rw [map_add, map_units_smul, TensorProduct.lift.tmul, TensorProduct.lift.tmul,
        f_skew A ha hb, neg_add_cancel]
    · change TensorProduct.lift A.f (a ⊗ₜ[F] a) = 0
      rw [TensorProduct.lift.tmul]
      exact self_eq_zero_of_skew_even (F := F) (f_skew A ha ha))

/-- Evaluation of `superExteriorMap A` on `superWedge F A.𝒱 u v`. -/
@[simp] theorem superExteriorMap_superWedge {F : Type u} [Field F] [NeZero (2 : F)]
    (A : SSKEObj F) (u v : A.V) :
    superExteriorMap A (superWedge F A.𝒱 u v) = A.f u v := by
  rw [superWedge_apply, superExteriorMap, Submodule.mkQ_apply, Submodule.liftQ_apply,
    TensorProduct.lift.tmul]

/-- `superExteriorMap A` is surjective (Section 3, line 667). -/
theorem superExteriorMap_surjective {F : Type u} [Field F] [NeZero (2 : F)] (A : SSKEObj F) :
    Function.Surjective (superExteriorMap A) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← A.span_range, Submodule.span_le]
  rintro _ ⟨u, v, rfl⟩
  exact ⟨superWedge F A.𝒱 u v, superExteriorMap_superWedge A u v⟩

/-- The Schur multiplier `ℳ(f) = ((V ⊗ W) ⧸ X_f) × ker ρ` of an object `A : SSKEObj F`
(Section 3, line 668). -/
abbrev sskeSchurMultiplier {F : Type u} [Field F] [NeZero (2 : F)] (A : SSKEObj F) : Type u :=
  ((A.V ⊗[F] A.W) ⧸ jacobiatorSubmodule A) × LinearMap.ker (superExteriorMap A)

end Multiplier

/-! ### Section 3: Epicenter $Z^*(f)$ and quotient behavior -/

section Epicenter

/-- The epicenter `Z^*(f)` of an object `A : SSKEObj F` (Definition `\label{def44}`, lines 691–694),
consisting of all `w ∈ A.W` such that `x ⊗ w ∈ X_f` (equivalently `(-1)^{|x||v|} x ⊗ w ∈ X_f`)
for all homogeneous `x ∈ A.𝒱 k`. -/
def sskeEpicenter {F : Type u} [Field F] (A : SSKEObj F) : Submodule F A.W where
  carrier := {w : A.W | ∀ (k : ZMod 2) (x : A.V), x ∈ A.𝒱 k →
    x ⊗ₜ[F] w ∈ jacobiatorSubmodule A}
  zero_mem' := fun _ _ _ ↦ by rw [TensorProduct.tmul_zero]; exact zero_mem _
  add_mem' := fun {a b} ha hb k x hx ↦ by
    rw [TensorProduct.tmul_add]; exact add_mem (ha k x hx) (hb k x hx)
  smul_mem' := fun c {w} hw k x hx ↦ by
    rw [TensorProduct.tmul_smul]; exact Submodule.smul_mem _ c (hw k x hx)

/-- Membership criterion for `sskeEpicenter A`. -/
@[simp] theorem mem_sskeEpicenter_iff {F : Type u} [Field F] (A : SSKEObj F) {w : A.W} :
    w ∈ sskeEpicenter A ↔
      ∀ (k : ZMod 2) (x : A.V), x ∈ A.𝒱 k → x ⊗ₜ[F] w ∈ jacobiatorSubmodule A :=
  Iff.rfl

/-- Membership of an image element `A.f u v` in `sskeEpicenter A`. -/
theorem f_mem_sskeEpicenter {F : Type u} [Field F] (A : SSKEObj F)
    (j : ZMod 2) {u v : A.V}
    (hw : ∀ (k : ZMod 2) (x : A.V), x ∈ A.𝒱 k →
      (Superalgebra.koszulSign k j • x) ⊗ₜ[F] A.f u v ∈ jacobiatorSubmodule A) :
    A.f u v ∈ sskeEpicenter A := fun k x hx ↦ by
  have h := hw k x hx
  rcases Int.units_eq_one_or (Superalgebra.koszulSign k j) with hs | hs
  · rwa [hs, one_smul] at h
  · rw [hs, Units.neg_smul, one_smul, TensorProduct.neg_tmul] at h
    exact neg_neg (x ⊗ₜ[F] A.f u v) ▸ Submodule.neg_mem _ h

/-- The quotient bilinear map `f̄ : A.V →ₗ[F] A.V →ₗ[F] (A.W ⧸ I)` given by
`f̄(x, y) = A.f x y + I` (Lemma `\label{lem4.7}`, line 747). -/
@[expose] def quotientSSKEBilinearMap {F : Type u} [Field F] (A : SSKEObj F)
    (I : Submodule F A.W) : A.V →ₗ[F] A.V →ₗ[F] (A.W ⧸ I) :=
  LinearMap.mk₂ F (fun x y ↦ I.mkQ (A.f x y))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

/-- Evaluation of `quotientSSKEBilinearMap A I`. -/
@[simp] theorem quotientSSKEBilinearMap_apply {F : Type u} [Field F] (A : SSKEObj F)
    (I : Submodule F A.W) (x y : A.V) :
    quotientSSKEBilinearMap A I x y = I.mkQ (A.f x y) :=
  rfl

/-- The quotient object `f̄ : V × V → W ⧸ I` in $\mathcal{SSKE}$ for a proper graded subspace
`I ≤ A.W` (Lemma `\label{lem4.7}`, line 747). -/
@[expose] def quotientSSKEObj {F : Type u} [Field F] (A : SSKEObj F) (I : Submodule F A.W)
    (hI : Superalgebra.IsGradedSubmodule A.𝒲 I) (hI_ne : I ≠ ⊤) : SSKEObj F where
  V := A.V
  addCommGroupV := inferInstance
  moduleV := inferInstance
  finiteDimensionalV := inferInstance
  nontrivialV := A.nontrivialV
  𝒱 := A.𝒱
  decompositionV := A.decompositionV
  W := A.W ⧸ I
  addCommGroupW := inferInstance
  moduleW := inferInstance
  finiteDimensionalW := inferInstance
  nontrivialW := Submodule.Quotient.nontrivial_iff.mpr hI_ne
  𝒲 := LieSuperalgebra.quotientGrading A.𝒲 I
  decompositionW := LieSuperalgebra.decompositionQuotientGrading A.𝒲 hI
  f := quotientSSKEBilinearMap A I
  gradingPreserving := isGradingPreservingBilinear_iff.mpr fun i j x y hx hy ↦
    (mem_quotientGrading_iff).mpr
      ⟨A.f x y, (isGradingPreservingBilinear_iff.mp A.gradingPreserving) i j x y hx hy, rfl⟩
  skewSuperSymmetric := isSkewSuperSymmetricBilinear_iff.mpr fun i j x y hx hy ↦ by
    change I.mkQ (A.f x y) = -(Superalgebra.koszulSign i j • I.mkQ (A.f y x))
    rw [(isSkewSuperSymmetricBilinear_iff.mp A.skewSuperSymmetric) i j x y hx hy, map_neg]
    rcases Int.units_eq_one_or (Superalgebra.koszulSign i j) with h | h <;> simp [h]
  span_range := by
    refine eq_top_iff.mpr fun q _ ↦ ?_
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective I q
    have hw : w ∈ Submodule.span F {y : A.W | ∃ u v : A.V, A.f u v = y} := by
      rw [A.span_range]; trivial
    have hle : Submodule.span F {y : A.W | ∃ u v : A.V, A.f u v = y} ≤
        (Submodule.span F {z : A.W ⧸ I | ∃ u v : A.V, quotientSSKEBilinearMap A I u v = z}).comap
          I.mkQ := by
      rw [Submodule.span_le]
      rintro _ ⟨u, v, rfl⟩
      exact Submodule.subset_span ⟨u, v, rfl⟩
    exact hle hw

/-- Underlying domain space of `quotientSSKEObj`. -/
@[simp] theorem quotientSSKEObj_V {F : Type u} [Field F] (A : SSKEObj F) (I : Submodule F A.W)
    (hI : Superalgebra.IsGradedSubmodule A.𝒲 I) (hI_ne : I ≠ ⊤) :
    (quotientSSKEObj A I hI hI_ne).V = A.V := rfl

/-- Underlying domain grading of `quotientSSKEObj`. -/
@[simp] theorem quotientSSKEObj_𝒱 {F : Type u} [Field F] (A : SSKEObj F) (I : Submodule F A.W)
    (hI : Superalgebra.IsGradedSubmodule A.𝒲 I) (hI_ne : I ≠ ⊤) :
    (quotientSSKEObj A I hI hI_ne).𝒱 = A.𝒱 := rfl

/-- Underlying codomain space of `quotientSSKEObj`. -/
@[simp] theorem quotientSSKEObj_W {F : Type u} [Field F] (A : SSKEObj F) (I : Submodule F A.W)
    (hI : Superalgebra.IsGradedSubmodule A.𝒲 I) (hI_ne : I ≠ ⊤) :
    (quotientSSKEObj A I hI hI_ne).W = (A.W ⧸ I) := rfl

/-- Underlying codomain grading of `quotientSSKEObj`. -/
@[simp] theorem quotientSSKEObj_𝒲 {F : Type u} [Field F] (A : SSKEObj F) (I : Submodule F A.W)
    (hI : Superalgebra.IsGradedSubmodule A.𝒲 I) (hI_ne : I ≠ ⊤) :
    (quotientSSKEObj A I hI hI_ne).𝒲 = LieSuperalgebra.quotientGrading A.𝒲 I := rfl

/-- Underlying bilinear map of `quotientSSKEObj`. -/
@[simp] theorem quotientSSKEObj_f {F : Type u} [Field F] (A : SSKEObj F) (I : Submodule F A.W)
    (hI : Superalgebra.IsGradedSubmodule A.𝒲 I) (hI_ne : I ≠ ⊤) :
    (quotientSSKEObj A I hI hI_ne).f = quotientSSKEBilinearMap A I := rfl

/-- For every proper graded subspace `I ≤ A.W`, `(Z^*(f) + I)/I ⊆ Z^*(f̄)`
(Lemma `\label{lem4.7}`, lines 746–748). -/
theorem map_sskeEpicenter_le_quotient {F : Type u} [Field F] (A : SSKEObj F)
    (I : Submodule F A.W) (hI : Superalgebra.IsGradedSubmodule A.𝒲 I) (hI_ne : I ≠ ⊤) :
    (sskeEpicenter A).map I.mkQ ≤ sskeEpicenter (quotientSSKEObj A I hI hI_ne) := by
  let η : (A.V ⊗[F] A.W) →ₗ[F] (A.V ⊗[F] (A.W ⧸ I)) := TensorProduct.map LinearMap.id I.mkQ
  have hη_jac : ∀ z ∈ jacobiatorSubmodule A,
      η z ∈ jacobiatorSubmodule (quotientSSKEObj A I hI hI_ne) := by
    intro z hz
    refine Submodule.span_induction
      (p := fun x _ ↦ η x ∈ jacobiatorSubmodule (quotientSSKEObj A I hI hI_ne))
      ?_ (by rw [map_zero]; exact zero_mem _)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
      (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hz
    rintro _ ⟨i, j, k, a, b, c, ha, hb, hc, rfl⟩
    simp only [η, map_add, map_units_smul, TensorProduct.map_tmul, LinearMap.id_coe, id_eq]
    exact jacobiatorGen_mem_jacobiatorSubmodule (quotientSSKEObj A I hI hI_ne) ha hb hc
  rintro _ ⟨w, hw, rfl⟩ k x hx
  exact hη_jac (x ⊗ₜ[F] w) (hw k x hx)

end Epicenter

end Papers.arxiv_2303_15088

