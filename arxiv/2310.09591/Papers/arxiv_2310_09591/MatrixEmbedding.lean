module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Dimitrov, Charles Paquette, David
   Wehlau, Tianyuan Xu, "Idempotents in the group algebra of the infinite dihedral group",
   arXiv:2310.09591, https://arxiv.org/abs/2310.09591. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.Algebra.Polynomial.Laurent.Basic

/-!
# Group Algebra of the Infinite Dihedral Group and Laurent Matrix Embedding

This module develops the foundational algebra for the group algebra $R = \mathbb{K} D_\infty$ of
the infinite dihedral group `DihedralGroup 0` and its embedding into $2 \times 2$ matrices over the
Laurent polynomial ring $\mathcal{A} = \mathbb{K}[T, T^{-1}]$:

1. **Infinite dihedral group presentation (`DihedralGroup`)**: generator relations on the two
   reflections `sr 0` ($a = s$) and `sr 1` ($b = st$) and the rotation `r 1` ($t = ab$), submonoid
   and subgroup generation (`submonoidClosure_sr_zero_sr_one`, `subgroupClosure_sr_zero_sr_one`),
   the universal property on pairs of involutions (`liftInvolutionPair`, `liftInvolutionPairEquiv`),
   and the involutive generator-swapping automorphism (`swapInvolutionAut`).
2. **Idempotent-involution correspondence (`IsIdempotentElem`)**: over any field $K$ of
   characteristic different from $2$, the affine bijection $x \mapsto 2x - 1$ with inverse
   $u \mapsto \frac{1}{2}(1 + u)$ identifies idempotents of any $K$-algebra $R$ with involutions of
   $R$ (`idempotentInvolutionEquiv`) and preserves multiplicative conjugacy (`IsConj`), inducing a
   bijection between conjugacy classes of idempotents and conjugacy classes of involutions
   (`conjClassesIdempotentEquivInvolution`).
3. **Group algebra presentations, symmetries, Laurent decomposition, and matrix embedding
   (`MonoidAlgebra`)**: canonical generators `dihedA`, `dihedB`, `dihedT`, `dihedTUnit` of
   `MonoidAlgebra K (DihedralGroup 0)`, universal $K$-algebra presentations on pairs of involutions
   (`dihedAlgHomEquivInvolutionPair`) and semidirect pairs (`dihedAlgHomEquivSemidirectPair`),
   generator-swap and sign automorphisms (`dihedSwapAlgEquiv`, `dihedSignAlgEquiv`), the linear
   decomposition $u = f(t) + s g(t)$ (`dihedOfLaurent`, `dihedLaurentDecomp`), the faithful
   $K$-algebra embedding into $M_{2 \times 2}(K[T, T^{-1}])$ (`dihedMatrixEmbed`,
   `dihedMatrixEmbed_injective`, `mem_range_dihedMatrixEmbed_iff`), and the four canonical
   non-trivial idempotents $e, 1 - e, e', 1 - e'$ (`dihedIdemE`, `dihedIdemE'`).

## Main declarations

* `DihedralGroup.sr_zero_sq`, `DihedralGroup.sr_one_sq`, `DihedralGroup.sr_zero_mul_sr_one`,
  `DihedralGroup.sr_one_mul_sr_zero`, `DihedralGroup.sr_zero_mul_r_one`,
  `DihedralGroup.r_one_mul_sr_zero`, `DihedralGroup.submonoidClosure_sr_zero_sr_one`,
  `DihedralGroup.subgroupClosure_sr_zero_sr_one`.
* `DihedralGroup.involutionUnit`, `DihedralGroup.liftInvolutionPair`,
  `DihedralGroup.liftInvolutionPair_unique`, `DihedralGroup.liftInvolutionPairEquiv`,
  `DihedralGroup.swapInvolutionAut`, `DihedralGroup.swapInvolutionAut_involutive`.
* `IsIdempotentElem.isIdempotentElem_iff_two_mul_sub_one_sq_eq_one`,
  `IsIdempotentElem.isIdempotentElem_half_one_add_iff`,
  `IsIdempotentElem.isIdempotentElem_half_one_sub_iff`,
  `IsIdempotentElem.idempotentInvolutionEquiv`,
  `IsIdempotentElem.isConj_two_mul_sub_one_iff`,
  `IsIdempotentElem.isConj_half_one_add_iff`,
  `IsIdempotentElem.isConj_half_one_sub_iff`,
  `IsIdempotentElem.conjClassesIdempotentEquivInvolution`.
* `MonoidAlgebra.dihedA`, `MonoidAlgebra.dihedB`, `MonoidAlgebra.dihedT`,
  `MonoidAlgebra.dihedTUnit`, `MonoidAlgebra.dihedAlgHomEquivInvolutionPair`,
  `MonoidAlgebra.dihedAlgHomEquivSemidirectPair`, `MonoidAlgebra.dihedSwapAlgEquiv`,
  `MonoidAlgebra.dihedSignAlgEquiv`.
* `MonoidAlgebra.dihedOfLaurent`, `MonoidAlgebra.dihedLaurentDecomp`,
  `MonoidAlgebra.dihedMatrixEmbed`, `MonoidAlgebra.dihedMatrixEmbed_injective`,
  `MonoidAlgebra.mem_range_dihedMatrixEmbed_iff`.
* `MonoidAlgebra.dihedIdemE`, `MonoidAlgebra.dihedIdemE'`,
  `MonoidAlgebra.one_sub_dihedIdemE`, `MonoidAlgebra.one_sub_dihedIdemE'`,
  `MonoidAlgebra.isIdempotentElem_dihedIdemE`,
  `MonoidAlgebra.isIdempotentElem_one_sub_dihedIdemE`,
  `MonoidAlgebra.isIdempotentElem_dihedIdemE'`,
  `MonoidAlgebra.isIdempotentElem_one_sub_dihedIdemE'`,
  `MonoidAlgebra.two_mul_dihedIdemE_sub_one`,
  `MonoidAlgebra.two_mul_one_sub_dihedIdemE_sub_one`,
  `MonoidAlgebra.two_mul_dihedIdemE'_sub_one`,
  `MonoidAlgebra.two_mul_one_sub_dihedIdemE'_sub_one`,
  `MonoidAlgebra.dihedSwapAlgEquiv_dihedIdemE`,
  `MonoidAlgebra.dihedSignAlgEquiv_dihedIdemE`,
  `MonoidAlgebra.dihedSignAlgEquiv_dihedIdemE'`.

## Source correspondence

Corresponds to `inv.tex` (Section 1 lines 147-149 and Section 2
lines 190-246):
* Presentation $D_\infty = \langle a, b \mid a^2 = b^2 = 1 \rangle$ and $R = \mathbb{K} D_\infty$
  (lines 147-149, 192, 198-199): `DihedralGroup.liftInvolutionPairEquiv`,
  `MonoidAlgebra.dihedAlgHomEquivInvolutionPair`, `MonoidAlgebra.dihedAlgHomEquivSemidirectPair`.
* Idempotent-involution conjugacy correspondence $r \leftrightarrow 2r - 1$ (lines 193-196):
  `IsIdempotentElem.isIdempotentElem_iff_two_mul_sub_one_sq_eq_one`,
  `IsIdempotentElem.idempotentInvolutionEquiv`, `IsIdempotentElem.isConj_two_mul_sub_one_iff`,
  `IsIdempotentElem.conjClassesIdempotentEquivInvolution`.
* Laurent decomposition $u = f(t) + s g(t)$ (lines 199-202): `MonoidAlgebra.dihedOfLaurent`,
  `MonoidAlgebra.dihedLaurentDecomp`.
* Matrix embedding `eq55` (lines 202-236): `MonoidAlgebra.dihedMatrixEmbed`,
  `MonoidAlgebra.dihedMatrixEmbed_dihedOfLaurent`, `MonoidAlgebra.dihedMatrixEmbed_injective`,
  `MonoidAlgebra.mem_range_dihedMatrixEmbed_iff`, `MonoidAlgebra.dihedMatrixEmbed_one`,
  `MonoidAlgebra.dihedMatrixEmbed_dihedA`, `MonoidAlgebra.dihedMatrixEmbed_dihedB`,
  `MonoidAlgebra.dihedMatrixEmbed_dihedT`.
* Four non-trivial idempotents $e, e', 1 - e, 1 - e'$ (lines 240-243):
  `MonoidAlgebra.dihedIdemE`, `MonoidAlgebra.dihedIdemE'`, `MonoidAlgebra.one_sub_dihedIdemE`,
  `MonoidAlgebra.one_sub_dihedIdemE'`, `MonoidAlgebra.isIdempotentElem_dihedIdemE`,
  `MonoidAlgebra.isIdempotentElem_dihedIdemE'`.
-/

public section

namespace Papers.arxiv_2310_09591

/-! ### Infinite dihedral group presentation and symmetries -/

namespace DihedralGroup

open _root_.DihedralGroup

/-- The reflection `sr 0` in the infinite dihedral group is an involution. -/
theorem sr_zero_sq : (sr 0 : DihedralGroup 0) ^ 2 = 1 := by rw [sq, sr_mul_self]

/-- The reflection `sr 1` in the infinite dihedral group is an involution. -/
theorem sr_one_sq : (sr 1 : DihedralGroup 0) ^ 2 = 1 := by rw [sq, sr_mul_self]

@[simp, grind =]
theorem sr_sq {n : ℕ} (i : ZMod n) : (sr i : DihedralGroup n) ^ 2 = 1 := by rw [sq, sr_mul_self]

/-- The product of the two generating reflections `sr 0` and `sr 1` is the rotation `r 1`. -/
theorem sr_zero_mul_sr_one : (sr 0 : DihedralGroup 0) * sr 1 = r 1 := by simp

/-- The reverse product `sr 1 * sr 0` is the inverse rotation `(r 1)⁻¹`. -/
theorem sr_one_mul_sr_zero : (sr 1 : DihedralGroup 0) * sr 0 = (r 1)⁻¹ := by simp

/-- Multiplying the reflection `sr 0` on the right by the rotation `r 1` yields `sr 1`. -/
theorem sr_zero_mul_r_one : (sr 0 : DihedralGroup 0) * r 1 = sr 1 := by simp

/-- Moving the rotation `r 1` past the reflection `sr 0` inverts `r 1`. -/
theorem r_one_mul_sr_zero : (r 1 : DihedralGroup 0) * sr 0 = sr 0 * (r 1)⁻¹ := by simp

/-- The reflections `sr 0` and `sr 1` generate `DihedralGroup 0` already as a submonoid, since both
generators have order two and their products `sr 0 * sr 1 = r 1` and `sr 1 * sr 0 = r (-1)`
generate all integer rotations. -/
@[simp]
theorem submonoidClosure_sr_zero_sr_one :
    Submonoid.closure ({sr 0, sr 1} : Set (DihedralGroup 0)) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hs0 : (sr 0 : DihedralGroup 0) ∈ Submonoid.closure ({sr 0, sr 1} : Set (DihedralGroup 0)) :=
    Submonoid.subset_closure (by simp)
  have hs1 : (sr 1 : DihedralGroup 0) ∈ Submonoid.closure ({sr 0, sr 1} : Set (DihedralGroup 0)) :=
    Submonoid.subset_closure (by simp)
  have hr1 : (r 1 : DihedralGroup 0) ∈ Submonoid.closure ({sr 0, sr 1} : Set (DihedralGroup 0)) :=
    sr_zero_mul_sr_one ▸ mul_mem hs0 hs1
  have hrn1 :
      (r (-1) : DihedralGroup 0) ∈ Submonoid.closure ({sr 0, sr 1} : Set (DihedralGroup 0)) := by
    have h : (sr 1 : DihedralGroup 0) * sr 0 = r (-1) := by simp
    exact h ▸ mul_mem hs1 hs0
  have hr : ∀ i : ZMod 0,
      (r i : DihedralGroup 0) ∈ Submonoid.closure ({sr 0, sr 1} : Set (DihedralGroup 0)) := by
    rw [ZMod.forall]
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih =>
      push_cast
      rw [← r_mul_r]
      exact mul_mem ih hr1
    | pred m ih =>
      rw [sub_eq_add_neg]
      push_cast
      rw [← r_mul_r]
      exact mul_mem ih hrn1
  rcases g with i | i
  · exact hr i
  · have h : (sr i : DihedralGroup 0) = sr 0 * r i := by simp
    exact h ▸ mul_mem hs0 (hr i)

/-- The reflections `sr 0` and `sr 1` generate the infinite dihedral group `DihedralGroup 0`. -/
@[simp]
theorem subgroupClosure_sr_zero_sr_one :
    Subgroup.closure ({sr 0, sr 1} : Set (DihedralGroup 0)) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hg : g ∈ Submonoid.closure ({sr 0, sr 1} : Set (DihedralGroup 0)) := by
    rw [submonoidClosure_sr_zero_sr_one]
    trivial
  exact Submonoid.closure_le.mpr Subgroup.subset_closure hg

section LiftInvolutionPair

variable {M : Type*} [Monoid M]

/-- An element `x` of a monoid satisfying `x ^ 2 = 1` viewed as a self-inverse unit. -/
def involutionUnit (x : M) (hx : x ^ 2 = 1) : Mˣ where
  val := x
  inv := x
  val_inv := by rwa [← sq]
  inv_val := by rwa [← sq]

@[simp, grind =]
theorem val_involutionUnit (x : M) (hx : x ^ 2 = 1) :
    ((involutionUnit x hx : Mˣ) : M) = x :=
  (rfl)

@[simp, grind =]
theorem inv_involutionUnit (x : M) (hx : x ^ 2 = 1) :
    (involutionUnit x hx)⁻¹ = involutionUnit x hx :=
  (rfl)

/-- Universal monoid homomorphism out of `DihedralGroup 0` determined by a pair of involutions
`x` and `y` in a monoid `M`, sending `sr 0 ↦ x` and `sr 1 ↦ y`. -/
def liftInvolutionPair (x y : M) (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) : DihedralGroup 0 →* M where
  toFun
    | r i => (((involutionUnit x hx * involutionUnit y hy) ^ (ZMod.cast i : ℤ) : Mˣ) : M)
    | sr i => x * (((involutionUnit x hx * involutionUnit y hy) ^ (ZMod.cast i : ℤ) : Mˣ) : M)
  map_one' := by
    change (((involutionUnit x hx * involutionUnit y hy) ^ (ZMod.cast (0 : ZMod 0) : ℤ) : Mˣ) :
      M) = 1
    rw [ZMod.cast_zero, zpow_zero, Units.val_one]
  map_mul' := by
    let ux : Mˣ := involutionUnit x hx
    let uy : Mˣ := involutionUnit y hy
    let ut : Mˣ := ux * uy
    have hux_inv : ux⁻¹ = ux := rfl
    have huy_inv : uy⁻¹ = uy := rfl
    have hux_sq : ux * ux = 1 := Units.ext (by simpa [ux, sq] using hx)
    have hconj : ux * ut * ux⁻¹ = ut⁻¹ := by
      rw [mul_inv_rev, hux_inv, huy_inv]
      change ux * (ux * uy) * ux = uy * ux
      rw [← mul_assoc ux ux uy, hux_sq, one_mul]
    have hmove : ∀ n : ℤ, (ut ^ n : Mˣ) * ux = ux * (ut ^ (-n) : Mˣ) := fun n ↦ by
      have h1 : ux * (ut ^ (-n)) * ux⁻¹ = ut ^ n := by
        rw [← conj_zpow, hconj, inv_zpow, zpow_neg, inv_inv]
      rw [← h1, mul_assoc, inv_mul_cancel, mul_one]
    have hmove_val : ∀ n : ℤ, ((ut ^ n : Mˣ) : M) * x = x * ((ut ^ (-n) : Mˣ) : M) := fun n ↦ by
      simpa [ux] using congrArg (Units.val : Mˣ → M) (hmove n)
    have hx_mul_x : ∀ z : M, x * (x * z) = z := fun z ↦ by
      rw [← mul_assoc, ← sq, hx, one_mul]
    rintro (i | i) (j | j)
    · change ((ut ^ (ZMod.cast (i + j) : ℤ) : Mˣ) : M) =
        ((ut ^ (ZMod.cast i : ℤ) : Mˣ) : M) * ((ut ^ (ZMod.cast j : ℤ) : Mˣ) : M)
      rw [ZMod.cast_add (dvd_refl 0), zpow_add, Units.val_mul]
    · change x * ((ut ^ (ZMod.cast (j - i) : ℤ) : Mˣ) : M) =
        ((ut ^ (ZMod.cast i : ℤ) : Mˣ) : M) * (x * ((ut ^ (ZMod.cast j : ℤ) : Mˣ) : M))
      rw [← mul_assoc, hmove_val, mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_eq_sub,
        ← ZMod.cast_sub (dvd_refl 0)]
    · change x * ((ut ^ (ZMod.cast (i + j) : ℤ) : Mˣ) : M) =
        x * ((ut ^ (ZMod.cast i : ℤ) : Mˣ) : M) * ((ut ^ (ZMod.cast j : ℤ) : Mˣ) : M)
      rw [ZMod.cast_add (dvd_refl 0), zpow_add, Units.val_mul, mul_assoc]
    · change ((ut ^ (ZMod.cast (j - i) : ℤ) : Mˣ) : M) =
        x * ((ut ^ (ZMod.cast i : ℤ) : Mˣ) : M) * (x * ((ut ^ (ZMod.cast j : ℤ) : Mˣ) : M))
      calc
        ((ut ^ (ZMod.cast (j - i) : ℤ) : Mˣ) : M)
          = ((ut ^ (-(ZMod.cast i : ℤ)) : Mˣ) : M) * ((ut ^ (ZMod.cast j : ℤ) : Mˣ) : M) := by
            rw [ZMod.cast_sub (dvd_refl 0), ← neg_add_eq_sub, zpow_add, Units.val_mul]
        _ = x * (x * (((ut ^ (-(ZMod.cast i : ℤ)) : Mˣ) : M) *
            ((ut ^ (ZMod.cast j : ℤ) : Mˣ) : M))) := (hx_mul_x _).symm
        _ = x * ((x * ((ut ^ (-(ZMod.cast i : ℤ)) : Mˣ) : M)) *
            ((ut ^ (ZMod.cast j : ℤ) : Mˣ) : M)) := by
            rw [mul_assoc x ((ut ^ (-(ZMod.cast i : ℤ)) : Mˣ) : M)]
        _ = x * ((((ut ^ (ZMod.cast i : ℤ) : Mˣ) : M) * x) *
            ((ut ^ (ZMod.cast j : ℤ) : Mˣ) : M)) := by rw [← hmove_val]
        _ = x * ((ut ^ (ZMod.cast i : ℤ) : Mˣ) : M) *
            (x * ((ut ^ (ZMod.cast j : ℤ) : Mˣ) : M)) := by simp [mul_assoc]

/-- Evaluation of `liftInvolutionPair` on an arbitrary rotation `r n`. -/
theorem liftInvolutionPair_r (x y : M) (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (n : ZMod 0) :
    liftInvolutionPair x y hx hy (r n) =
      (((involutionUnit x hx * involutionUnit y hy) ^ (ZMod.cast n : ℤ) : Mˣ) : M) :=
  (rfl)

/-- Evaluation of `liftInvolutionPair` on an arbitrary reflection `sr n`. -/
theorem liftInvolutionPair_sr (x y : M) (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (n : ZMod 0) :
    liftInvolutionPair x y hx hy (sr n) =
      x * (((involutionUnit x hx * involutionUnit y hy) ^ (ZMod.cast n : ℤ) : Mˣ) : M) :=
  (rfl)

@[simp, grind =]
theorem liftInvolutionPair_sr_zero (x y : M) (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) :
    liftInvolutionPair x y hx hy (sr 0) = x := by
  simp [liftInvolutionPair_sr]

@[simp, grind =]
theorem liftInvolutionPair_sr_one (x y : M) (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) :
    liftInvolutionPair x y hx hy (sr 1) = y := by
  rw [liftInvolutionPair_sr, ZMod.cast_one (dvd_refl 0), zpow_one, Units.val_mul,
    val_involutionUnit, val_involutionUnit, ← mul_assoc, ← sq, hx, one_mul]

@[simp, grind =]
theorem liftInvolutionPair_r_one (x y : M) (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) :
    liftInvolutionPair x y hx hy (r 1) = x * y := by
  rw [liftInvolutionPair_r, ZMod.cast_one (dvd_refl 0), zpow_one, Units.val_mul,
    val_involutionUnit, val_involutionUnit]

@[simp, grind =]
theorem liftInvolutionPair_r_neg_one (x y : M) (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) :
    liftInvolutionPair x y hx hy (r (-1)) = y * x := by
  rw [liftInvolutionPair_r, ZMod.cast_neg (dvd_refl 0), ZMod.cast_one (dvd_refl 0), zpow_neg_one,
    mul_inv_rev, inv_involutionUnit, inv_involutionUnit, Units.val_mul, val_involutionUnit,
    val_involutionUnit]

/-- In a division monoid, `liftInvolutionPair` evaluates on `r n` as `(x * y) ^ n`. -/
theorem liftInvolutionPair_r_zpow {G : Type*} [DivisionMonoid G] (x y : G)
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (n : ℤ) :
    liftInvolutionPair x y hx hy (r n) = (x * y) ^ n := by
  have hr : (r n : DihedralGroup 0) = r (Int.castRingHom (ZMod 0) n) := rfl
  have hz : (ZMod.cast (Int.castRingHom (ZMod 0) n) : ℤ) = n := by simp
  rw [hr, liftInvolutionPair_r, hz, Units.val_zpow_eq_zpow_val, Units.val_mul,
    val_involutionUnit, val_involutionUnit]

/-- In a division monoid, `liftInvolutionPair` evaluates on `sr n` as `x * (x * y) ^ n`. -/
theorem liftInvolutionPair_sr_zpow {G : Type*} [DivisionMonoid G] (x y : G)
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (n : ℤ) :
    liftInvolutionPair x y hx hy (sr n) = x * (x * y) ^ n := by
  have hsr : (sr n : DihedralGroup 0) = sr (Int.castRingHom (ZMod 0) n) := rfl
  have hz : (ZMod.cast (Int.castRingHom (ZMod 0) n) : ℤ) = n := by simp
  rw [hsr, liftInvolutionPair_sr, hz, Units.val_zpow_eq_zpow_val, Units.val_mul,
    val_involutionUnit, val_involutionUnit]

/-- Monoid homomorphisms out of `DihedralGroup 0` are uniquely determined by their values on the
two generating reflections `sr 0` and `sr 1`. -/
theorem hom_ext {f g : DihedralGroup 0 →* M}
    (h0 : f (sr 0) = g (sr 0)) (h1 : f (sr 1) = g (sr 1)) : f = g := by
  refine MonoidHom.eq_of_eqOn_denseM submonoidClosure_sr_zero_sr_one ?_
  rintro z (rfl | rfl)
  · exact h0
  · exact h1

/-- Uniqueness of `liftInvolutionPair`: any monoid homomorphism out of `DihedralGroup 0` sending
`sr 0 ↦ x` and `sr 1 ↦ y` equals `liftInvolutionPair x y hx hy`. -/
theorem liftInvolutionPair_unique {x y : M} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1)
    (f : DihedralGroup 0 →* M) (h0 : f (sr 0) = x) (h1 : f (sr 1) = y) :
    f = liftInvolutionPair x y hx hy :=
  hom_ext (h0.trans (liftInvolutionPair_sr_zero x y hx hy).symm)
    (h1.trans (liftInvolutionPair_sr_one x y hx hy).symm)

/-- Universal property of the infinite dihedral group on two involutions: monoid homomorphisms
`DihedralGroup 0 →* M` correspond bijectively to pairs `(x, y)` in `M` satisfying
`x ^ 2 = 1` and `y ^ 2 = 1`. -/
def liftInvolutionPairEquiv :
    (DihedralGroup 0 →* M) ≃ {p : M × M // p.1 ^ 2 = 1 ∧ p.2 ^ 2 = 1} where
  toFun f := ⟨(f (sr 0), f (sr 1)),
    ⟨by rw [← map_pow, sr_zero_sq, map_one], by rw [← map_pow, sr_one_sq, map_one]⟩⟩
  invFun p := liftInvolutionPair p.1.1 p.1.2 p.2.1 p.2.2
  left_inv f := (liftInvolutionPair_unique _ _ f rfl rfl).symm
  right_inv p := by ext <;> simp

@[simp, grind =]
theorem liftInvolutionPairEquiv_apply_coe (f : DihedralGroup 0 →* M) :
    (liftInvolutionPairEquiv f : M × M) = (f (sr 0), f (sr 1)) :=
  (rfl)

@[simp, grind =]
theorem liftInvolutionPairEquiv_symm_apply
    (p : {p : M × M // p.1 ^ 2 = 1 ∧ p.2 ^ 2 = 1}) :
    liftInvolutionPairEquiv.symm p = liftInvolutionPair p.1.1 p.1.2 p.2.1 p.2.2 :=
  (rfl)

end LiftInvolutionPair

/-- The involutive group automorphism of `DihedralGroup 0` swapping the two reflection generators
`sr 0` and `sr 1` via `r i ↦ r (-i)` and `sr i ↦ sr (1 - i)`. -/
def swapInvolutionAut : DihedralGroup 0 ≃* DihedralGroup 0 where
  toFun
    | r i => r (-i)
    | sr i => sr (1 - i)
  invFun
    | r i => r (-i)
    | sr i => sr (1 - i)
  left_inv := by rintro (i | i) <;> simp
  right_inv := by rintro (i | i) <;> simp
  map_mul' := by
    rintro (i | i) (j | j) <;>
      simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, r.injEq, sr.injEq] <;> ring

@[simp, grind =]
theorem swapInvolutionAut_r (i : ZMod 0) : swapInvolutionAut (r i) = r (-i) := (rfl)

@[simp, grind =]
theorem swapInvolutionAut_sr (i : ZMod 0) : swapInvolutionAut (sr i) = sr (1 - i) := (rfl)

/-- `swapInvolutionAut` sends `sr 0` to `sr 1`. -/
theorem swapInvolutionAut_sr_zero : swapInvolutionAut (sr 0) = sr 1 := by simp

/-- `swapInvolutionAut` sends `sr 1` to `sr 0`. -/
theorem swapInvolutionAut_sr_one : swapInvolutionAut (sr 1) = sr 0 := by simp

/-- `swapInvolutionAut` sends `r 1` to `(r 1)⁻¹`. -/
theorem swapInvolutionAut_r_one : swapInvolutionAut (r 1) = (r 1)⁻¹ := by simp

/-- `swapInvolutionAut` is an involution. -/
theorem swapInvolutionAut_involutive :
    Function.Involutive (swapInvolutionAut : DihedralGroup 0 → DihedralGroup 0) := by
  rintro (i | i) <;> simp

@[simp, grind =]
theorem swapInvolutionAut_symm : swapInvolutionAut.symm = swapInvolutionAut := (rfl)

@[simp, grind =]
theorem swapInvolutionAut_apply_apply (g : DihedralGroup 0) :
    swapInvolutionAut (swapInvolutionAut g) = g :=
  swapInvolutionAut_involutive g

end DihedralGroup

/-! ### Involution-idempotent correspondence and conjugacy -/

namespace IsIdempotentElem

private theorem two_smul_eq_two_mul (K : Type*) [Field K] {R : Type*} [Ring R] [Algebra K R]
    (z : R) : (2 : K) • z = 2 * z := by
  rw [Algebra.smul_def, map_ofNat]

private theorem two_mul_half_smul (K : Type*) [Field K] [NeZero (2 : K)] {R : Type*} [Ring R]
    [Algebra K R] (z : R) : 2 * ((2 : K)⁻¹ • z) = z := by
  rw [← two_smul_eq_two_mul K, smul_smul, mul_inv_cancel₀ (NeZero.ne (2 : K)), one_smul]

private theorem half_smul_two_mul (K : Type*) [Field K] [NeZero (2 : K)] {R : Type*} [Ring R]
    [Algebra K R] (z : R) : (2 : K)⁻¹ • (2 * z) = z := by
  rw [← two_smul_eq_two_mul K, smul_smul, inv_mul_cancel₀ (NeZero.ne (2 : K)), one_smul]

private theorem half_one_add_two_mul_sub_one (K : Type*) [Field K] [NeZero (2 : K)] {R : Type*}
    [Ring R] [Algebra K R] (x : R) : (2 : K)⁻¹ • (1 + (2 * x - 1)) = x := by
  have h : 1 + (2 * x - 1) = 2 * x := by abel
  rw [h, half_smul_two_mul K]

private theorem two_mul_half_one_add_sub_one (K : Type*) [Field K] [NeZero (2 : K)] {R : Type*}
    [Ring R] [Algebra K R] (u : R) : 2 * ((2 : K)⁻¹ • (1 + u)) - 1 = u := by
  rw [two_mul_half_smul K]
  abel

private theorem isConj_two_mul_sub_one {R : Type*} [Ring R] {x y : R} (h : IsConj x y) :
    IsConj (2 * x - 1) (2 * y - 1) := by
  rcases h with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  have hc2 : (c : R) * (2 * x) = 2 * (y * (c : R)) := by
    rw [two_mul, two_mul, mul_add, hc.eq]
  rw [SemiconjBy, mul_sub, sub_mul, mul_one, one_mul, hc2, ← mul_assoc]

private theorem isConj_half_one_add (K : Type*) [Field K] {R : Type*} [Ring R] [Algebra K R]
    {u v : R} (h : IsConj u v) : IsConj ((2 : K)⁻¹ • (1 + u)) ((2 : K)⁻¹ • (1 + v)) := by
  rcases h with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  rw [SemiconjBy, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, hc.eq]

/-- Over a field of characteristic different from `2`, an element `x` of a `K`-algebra `R` is an
idempotent if and only if `2 * x - 1` is an involution. -/
theorem isIdempotentElem_iff_two_mul_sub_one_sq_eq_one {K R : Type*} [Field K] [NeZero (2 : K)]
    [Ring R] [Algebra K R] {x : R} :
    IsIdempotentElem x ↔ (2 * x - 1) ^ 2 = 1 := by
  have expand : (2 * x - 1) ^ 2 - 1 = (2 : K) • ((2 : K) • (x * x - x)) := by
    rw [two_smul_eq_two_mul K, two_smul_eq_two_mul K, sq]
    have hx2 : x * 2 = 2 * x := by rw [mul_two, two_mul]
    calc
      (2 * x - 1) * (2 * x - 1) - 1
        = 2 * (x * 2) * x - 2 * x - 2 * x := by
          simp only [sub_mul, mul_sub, one_mul, mul_one, mul_assoc]
          abel
      _ = 2 * (2 * (x * x)) - 2 * (2 * x) := by
          rw [hx2]
          simp only [two_mul, add_mul, mul_add]
          abel
      _ = 2 * (2 * (x * x - x)) := by simp [mul_sub]
  rw [IsIdempotentElem, ← sub_eq_zero (a := x * x), ← sub_eq_zero (a := (2 * x - 1) ^ 2), expand]
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  simp [h2]

section Field

variable {K R : Type*} [Field K] [NeZero (2 : K)] [Ring R] [Algebra K R]

/-- Over a field of characteristic different from `2`, `(2 : K)⁻¹ • (1 + u)` is an idempotent if
and only if `u ^ 2 = 1`. -/
@[grind =]
theorem isIdempotentElem_half_one_add_iff {u : R} :
    IsIdempotentElem ((2 : K)⁻¹ • (1 + u)) ↔ u ^ 2 = 1 := by
  rw [isIdempotentElem_iff_two_mul_sub_one_sq_eq_one (K := K), two_mul_half_one_add_sub_one K]

/-- Over a field of characteristic different from `2`, `(2 : K)⁻¹ • (1 - u)` is an idempotent if
and only if `u ^ 2 = 1`. -/
@[simp, grind =]
theorem isIdempotentElem_half_one_sub_iff {u : R} :
    IsIdempotentElem ((2 : K)⁻¹ • (1 - u)) ↔ u ^ 2 = 1 := by
  rw [sub_eq_add_neg 1 u, isIdempotentElem_half_one_add_iff, neg_sq]

variable (K R) in
/-- Bijection between idempotents of a `K`-algebra `R` and involutions of `R` over a field `K` of
characteristic different from `2`, sending `x ↦ 2 * x - 1` with inverse
`u ↦ (2 : K)⁻¹ • (1 + u)`. -/
def idempotentInvolutionEquiv :
    {x : R // IsIdempotentElem x} ≃ {u : R // u ^ 2 = 1} where
  toFun x := ⟨2 * x.1 - 1, (isIdempotentElem_iff_two_mul_sub_one_sq_eq_one (K := K)).mp x.2⟩
  invFun u := ⟨(2 : K)⁻¹ • (1 + u.1), isIdempotentElem_half_one_add_iff.mpr u.2⟩
  left_inv x := Subtype.ext (half_one_add_two_mul_sub_one K x.1)
  right_inv u := Subtype.ext (two_mul_half_one_add_sub_one K u.1)

@[simp, grind =]
theorem idempotentInvolutionEquiv_apply (x : {x : R // IsIdempotentElem x}) :
    ((idempotentInvolutionEquiv K R x : {u : R // u ^ 2 = 1}) : R) = 2 * (x : R) - 1 :=
  (rfl)

@[simp, grind =]
theorem idempotentInvolutionEquiv_symm_apply (u : {u : R // u ^ 2 = 1}) :
    (((idempotentInvolutionEquiv K R).symm u : {x : R // IsIdempotentElem x}) : R) =
      (2 : K)⁻¹ • (1 + (u : R)) :=
  (rfl)

end Field

/-- Over a field of characteristic different from `2`, `2 * x - 1` and `2 * y - 1` are conjugate in
`R` if and only if `x` and `y` are conjugate in `R`. -/
theorem isConj_two_mul_sub_one_iff {K R : Type*} [Field K] [NeZero (2 : K)] [Ring R] [Algebra K R]
    {x y : R} : IsConj (2 * x - 1) (2 * y - 1) ↔ IsConj x y where
  mp h := by
    have h' := isConj_half_one_add K h
    rwa [half_one_add_two_mul_sub_one K, half_one_add_two_mul_sub_one K] at h'
  mpr := isConj_two_mul_sub_one

section ConjField

variable {K R : Type*} [Field K] [NeZero (2 : K)] [Ring R] [Algebra K R]

/-- Over a field of characteristic different from `2`, `(2 : K)⁻¹ • (1 + u)` and
`(2 : K)⁻¹ • (1 + v)` are conjugate in `R` if and only if `u` and `v` are conjugate in `R`. -/
@[grind =]
theorem isConj_half_one_add_iff {u v : R} :
    IsConj ((2 : K)⁻¹ • (1 + u)) ((2 : K)⁻¹ • (1 + v)) ↔ IsConj u v where
  mp h := by
    have h' := isConj_two_mul_sub_one h
    rwa [two_mul_half_one_add_sub_one K, two_mul_half_one_add_sub_one K] at h'
  mpr := isConj_half_one_add K

/-- Over a field of characteristic different from `2`, `(2 : K)⁻¹ • (1 - u)` and
`(2 : K)⁻¹ • (1 - v)` are conjugate in `R` if and only if `u` and `v` are conjugate in `R`. -/
@[simp, grind =]
theorem isConj_half_one_sub_iff {u v : R} :
    IsConj ((2 : K)⁻¹ • (1 - u)) ((2 : K)⁻¹ • (1 - v)) ↔ IsConj u v := by
  have hneg : IsConj (-u) (-v) ↔ IsConj u v := by
    refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
    · have h1 : -((c : R) * u) = -(v * (c : R)) := by simpa [SemiconjBy] using hc.eq
      exact neg_inj.mp h1
    · simp [SemiconjBy, hc.eq]
  rw [sub_eq_add_neg 1 u, sub_eq_add_neg 1 v, isConj_half_one_add_iff, hneg]

variable (K R) in
/-- Bijection between conjugacy classes of idempotents and conjugacy classes of involutions in a
`K`-algebra `R` over a field `K` of characteristic different from `2`. -/
def conjClassesIdempotentEquivInvolution :
    {c : ConjClasses R // ∃ x : R, IsIdempotentElem x ∧ ConjClasses.mk x = c} ≃
      {c : ConjClasses R // ∃ u : R, u ^ 2 = 1 ∧ ConjClasses.mk u = c} :=
  let φ : ConjClasses R → ConjClasses R :=
    Quotient.lift (s := IsConj.setoid R) (fun x ↦ ConjClasses.mk (2 * x - 1))
      (fun _ _ hxy ↦ ConjClasses.mk_eq_mk_iff_isConj.mpr
        ((isConj_two_mul_sub_one_iff (K := K)).mpr hxy))
  let ψ : ConjClasses R → ConjClasses R :=
    Quotient.lift (s := IsConj.setoid R) (fun u ↦ ConjClasses.mk ((2 : K)⁻¹ • (1 + u)))
      (fun _ _ huv ↦ ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_half_one_add_iff.mpr huv))
  { toFun := fun c ↦
      ⟨φ c.1, by
        rcases c.2 with ⟨x, hx, hxc⟩
        refine ⟨2 * x - 1, (isIdempotentElem_iff_two_mul_sub_one_sq_eq_one (K := K)).mp hx, ?_⟩
        rw [← hxc]
        rfl⟩
    invFun := fun d ↦
      ⟨ψ d.1, by
        rcases d.2 with ⟨u, hu, hud⟩
        refine ⟨(2 : K)⁻¹ • (1 + u), isIdempotentElem_half_one_add_iff.mpr hu, ?_⟩
        rw [← hud]
        rfl⟩
    left_inv := fun c ↦ by
      rcases c.2 with ⟨x, _, hxc⟩
      apply Subtype.ext
      change ψ (φ c.1) = c.1
      rw [← hxc]
      exact congrArg ConjClasses.mk (half_one_add_two_mul_sub_one K x)
    right_inv := fun d ↦ by
      rcases d.2 with ⟨u, _, hud⟩
      apply Subtype.ext
      change φ (ψ d.1) = d.1
      rw [← hud]
      exact congrArg ConjClasses.mk (two_mul_half_one_add_sub_one K u) }

@[simp, grind =]
theorem conjClassesIdempotentEquivInvolution_mk_coe {x : R}
    (h : ∃ y : R, IsIdempotentElem y ∧ ConjClasses.mk y = ConjClasses.mk x) :
    ((conjClassesIdempotentEquivInvolution K R ⟨ConjClasses.mk x, h⟩ :
      {c : ConjClasses R // ∃ u : R, u ^ 2 = 1 ∧ ConjClasses.mk u = c}) : ConjClasses R) =
      ConjClasses.mk (2 * x - 1) :=
  (rfl)

@[simp, grind =]
theorem conjClassesIdempotentEquivInvolution_symm_mk_coe {u : R}
    (h : ∃ v : R, v ^ 2 = 1 ∧ ConjClasses.mk v = ConjClasses.mk u) :
    (((conjClassesIdempotentEquivInvolution K R).symm ⟨ConjClasses.mk u, h⟩ :
      {c : ConjClasses R // ∃ x : R, IsIdempotentElem x ∧ ConjClasses.mk x = c}) : ConjClasses R) =
      ConjClasses.mk ((2 : K)⁻¹ • (1 + u)) :=
  (rfl)

end ConjField

end IsIdempotentElem

/-! ### Group algebra of the infinite dihedral group and Laurent matrix embedding -/

namespace MonoidAlgebra

open _root_.MonoidAlgebra

section Generators

variable (K : Type*) [Semiring K]

/-- First canonical involution generator $a = s = \mathrm{sr}(0)$ of $K[D_\infty]$. -/
noncomputable def dihedA : MonoidAlgebra K (DihedralGroup 0) :=
  of K (DihedralGroup 0) (.sr 0)

/-- Second canonical involution generator $b = st = \mathrm{sr}(1)$ of $K[D_\infty]$. -/
noncomputable def dihedB : MonoidAlgebra K (DihedralGroup 0) :=
  of K (DihedralGroup 0) (.sr 1)

/-- Canonical rotation generator $t = ab = \mathrm{r}(1)$ of $K[D_\infty]$. -/
noncomputable def dihedT : MonoidAlgebra K (DihedralGroup 0) :=
  of K (DihedralGroup 0) (.r 1)

/-- The rotation generator $t = \mathrm{r}(1)$ as a unit of $K[D_\infty]$ with inverse
$\mathrm{r}(-1)$. -/
noncomputable def dihedTUnit : (MonoidAlgebra K (DihedralGroup 0))ˣ where
  val := dihedT K
  inv := of K (DihedralGroup 0) (.r (-1))
  val_inv := by
    have h : (_root_.DihedralGroup.r 1 : DihedralGroup 0) * .r (-1) = 1 := by simp
    rw [dihedT, ← map_mul, h, map_one]
  inv_val := by
    have h : (_root_.DihedralGroup.r (-1) : DihedralGroup 0) * .r 1 = 1 := by simp
    rw [dihedT, ← map_mul, h, map_one]

/-- Unfolding of `dihedA` as `of K (DihedralGroup 0) (.sr 0)`. -/
theorem dihedA_def : dihedA K = of K (DihedralGroup 0) (.sr 0) := (rfl)

/-- Unfolding of `dihedB` as `of K (DihedralGroup 0) (.sr 1)`. -/
theorem dihedB_def : dihedB K = of K (DihedralGroup 0) (.sr 1) := (rfl)

/-- Unfolding of `dihedT` as `of K (DihedralGroup 0) (.r 1)`. -/
theorem dihedT_def : dihedT K = of K (DihedralGroup 0) (.r 1) := (rfl)

variable {K}

@[simp, grind =]
theorem val_dihedTUnit :
    ((dihedTUnit K : (MonoidAlgebra K (DihedralGroup 0))ˣ) :
      MonoidAlgebra K (DihedralGroup 0)) = dihedT K :=
  (rfl)

/-- The inverse of `dihedTUnit K` coerced to $K[D_\infty]$ is `of K (DihedralGroup 0) (.r (-1))`. -/
theorem val_inv_dihedTUnit_eq_of :
    (((dihedTUnit K)⁻¹ : (MonoidAlgebra K (DihedralGroup 0))ˣ) :
      MonoidAlgebra K (DihedralGroup 0)) = of K (DihedralGroup 0) (.r (-1)) :=
  (rfl)

@[simp, grind =]
theorem val_inv_dihedTUnit :
    (((dihedTUnit K)⁻¹ : (MonoidAlgebra K (DihedralGroup 0))ˣ) :
      MonoidAlgebra K (DihedralGroup 0)) = single (.r (-1)) 1 :=
  (rfl)

/-- Integer powers of `dihedTUnit K` evaluate to the rotation basis elements `.r n`. -/
theorem val_dihedTUnit_zpow (n : ℤ) :
    (((dihedTUnit K ^ n : (MonoidAlgebra K (DihedralGroup 0))ˣ)) :
      MonoidAlgebra K (DihedralGroup 0)) =
        of K (DihedralGroup 0) (.r (Int.castRingHom (ZMod 0) n)) := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, Units.val_one, map_zero, _root_.DihedralGroup.r_zero, map_one]
  | succ m ih =>
    rw [zpow_add_one, Units.val_mul, ih, val_dihedTUnit, dihedT_def, ← map_mul,
      _root_.DihedralGroup.r_mul_r, map_add, map_one]
  | pred m ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, ih, val_inv_dihedTUnit_eq_of,
      ← map_mul, _root_.DihedralGroup.r_mul_r, map_add, map_neg, map_neg, map_one]

@[simp, grind =]
theorem dihedA_mul_self : dihedA K * dihedA K = 1 := by
  rw [dihedA_def, ← map_mul, _root_.DihedralGroup.sr_mul_self, map_one]

@[simp, grind =]
theorem dihedB_mul_self : dihedB K * dihedB K = 1 := by
  rw [dihedB_def, ← map_mul, _root_.DihedralGroup.sr_mul_self, map_one]

@[simp, grind =]
theorem dihedA_sq : (dihedA K) ^ 2 = 1 := by rw [sq, dihedA_mul_self]

@[simp, grind =]
theorem dihedB_sq : (dihedB K) ^ 2 = 1 := by rw [sq, dihedB_mul_self]

@[simp, grind =]
theorem dihedA_mul_dihedB : dihedA K * dihedB K = dihedT K := by
  rw [dihedA_def, dihedB_def, dihedT_def, ← map_mul, DihedralGroup.sr_zero_mul_sr_one]

@[simp, grind =]
theorem dihedA_mul_dihedT : dihedA K * dihedT K = dihedB K := by
  rw [dihedA_def, dihedT_def, dihedB_def, ← map_mul, DihedralGroup.sr_zero_mul_r_one]

/-- The reverse product `dihedB K * dihedA K` is the inverse rotation unit `(dihedTUnit K)⁻¹`. -/
theorem dihedB_mul_dihedA :
    dihedB K * dihedA K = (((dihedTUnit K)⁻¹ : (MonoidAlgebra K (DihedralGroup 0))ˣ) :
      MonoidAlgebra K (DihedralGroup 0)) := by
  rw [dihedB_def, dihedA_def, val_inv_dihedTUnit_eq_of, ← map_mul]
  simp

/-- Semidirect commutation relation `dihedT K * dihedA K = dihedA K * (dihedTUnit K)⁻¹`. -/
theorem dihedT_mul_dihedA :
    dihedT K * dihedA K =
      dihedA K * (((dihedTUnit K)⁻¹ : (MonoidAlgebra K (DihedralGroup 0))ˣ) :
        MonoidAlgebra K (DihedralGroup 0)) := by
  rw [dihedT_def, dihedA_def, val_inv_dihedTUnit_eq_of, ← map_mul, ← map_mul]
  simp

end Generators

section Presentations

variable (K B : Type*) [CommSemiring K] [Semiring B] [Algebra K B]

/-- Universal presentation of $K[D_\infty]$ on two involutions: $K$-algebra homomorphisms
`MonoidAlgebra K (DihedralGroup 0) →ₐ[K] B` correspond bijectively to pairs `(x, y)` of elements of
`B` satisfying `x ^ 2 = 1` and `y ^ 2 = 1`. -/
noncomputable def dihedAlgHomEquivInvolutionPair :
    (MonoidAlgebra K (DihedralGroup 0) →ₐ[K] B) ≃ {p : B × B // p.1 ^ 2 = 1 ∧ p.2 ^ 2 = 1} :=
  (_root_.MonoidAlgebra.lift K B (DihedralGroup 0)).symm.trans DihedralGroup.liftInvolutionPairEquiv

variable {K B}

@[simp, grind =]
theorem dihedAlgHomEquivInvolutionPair_apply_coe
    (φ : MonoidAlgebra K (DihedralGroup 0) →ₐ[K] B) :
    ((dihedAlgHomEquivInvolutionPair K B φ : {p : B × B // p.1 ^ 2 = 1 ∧ p.2 ^ 2 = 1}) : B × B) =
      (φ (dihedA K), φ (dihedB K)) :=
  (rfl)

@[simp, grind =]
theorem dihedAlgHomEquivInvolutionPair_symm_apply_dihedA
    (p : {p : B × B // p.1 ^ 2 = 1 ∧ p.2 ^ 2 = 1}) :
    (dihedAlgHomEquivInvolutionPair K B).symm p (dihedA K) = p.1.1 := by
  simp [dihedAlgHomEquivInvolutionPair, dihedA_def]

@[simp, grind =]
theorem dihedAlgHomEquivInvolutionPair_symm_apply_dihedB
    (p : {p : B × B // p.1 ^ 2 = 1 ∧ p.2 ^ 2 = 1}) :
    (dihedAlgHomEquivInvolutionPair K B).symm p (dihedB K) = p.1.2 := by
  simp [dihedAlgHomEquivInvolutionPair, dihedB_def]

@[simp, grind =]
theorem dihedAlgHomEquivInvolutionPair_symm_apply_dihedT
    (p : {p : B × B // p.1 ^ 2 = 1 ∧ p.2 ^ 2 = 1}) :
    (dihedAlgHomEquivInvolutionPair K B).symm p (dihedT K) = p.1.1 * p.1.2 := by
  simp [dihedAlgHomEquivInvolutionPair, dihedT_def]

/-- Two $K$-algebra homomorphisms out of $K[D_\infty]$ are equal if they agree on `dihedA K` and
`dihedB K`. -/
theorem dihedAlgHom_ext {φ ψ : MonoidAlgebra K (DihedralGroup 0) →ₐ[K] B}
    (hA : φ (dihedA K) = ψ (dihedA K)) (hB : φ (dihedB K) = ψ (dihedB K)) : φ = ψ := by
  apply (dihedAlgHomEquivInvolutionPair K B).injective
  ext
  · exact hA
  · exact hB

variable (B) in
private def involutionPairEquivSemidirectPair :
    {p : B × B // p.1 ^ 2 = 1 ∧ p.2 ^ 2 = 1} ≃
      {q : B × Bˣ // q.1 ^ 2 = 1 ∧ (q.2 : B) * q.1 = q.1 * ↑q.2⁻¹} where
  toFun p :=
    let ux : Bˣ := DihedralGroup.involutionUnit p.1.1 p.2.1
    let uy : Bˣ := DihedralGroup.involutionUnit p.1.2 p.2.2
    ⟨(p.1.1, ux * uy), p.2.1, by
      change (p.1.1 * p.1.2) * p.1.1 = p.1.1 * ↑(ux * uy)⁻¹
      rw [mul_inv_rev, DihedralGroup.inv_involutionUnit, DihedralGroup.inv_involutionUnit,
        Units.val_mul, DihedralGroup.val_involutionUnit, DihedralGroup.val_involutionUnit,
        mul_assoc]⟩
  invFun q :=
    ⟨(q.1.1, q.1.1 * (q.1.2 : B)), q.2.1, by
      rw [sq]
      calc
        q.1.1 * (q.1.2 : B) * (q.1.1 * (q.1.2 : B))
          = q.1.1 * ((q.1.2 : B) * q.1.1) * (q.1.2 : B) := by simp [mul_assoc]
        _ = (q.1.1 * q.1.1) * ((q.1.2⁻¹ : Bˣ) * (q.1.2 : B)) := by
            rw [q.2.2]
            simp [mul_assoc]
        _ = 1 := by rw [← sq, q.2.1, Units.inv_mul, mul_one]⟩
  left_inv p := by
    ext
    · rfl
    · change p.1.1 * (p.1.1 * p.1.2) = p.1.2
      rw [← mul_assoc, ← sq, p.2.1, one_mul]
  right_inv q := by
    apply Subtype.ext
    ext
    · rfl
    · change q.1.1 * (q.1.1 * (q.1.2 : B)) = (q.1.2 : B)
      rw [← mul_assoc, ← sq, q.2.1, one_mul]

variable (K B) in
/-- Universal semidirect presentation $R = K\langle s, t \mid s^2 = 1, t s = s t^{-1}\rangle$:
$K$-algebra homomorphisms `MonoidAlgebra K (DihedralGroup 0) →ₐ[K] B` correspond bijectively to
pairs `(s, t)` with `s : B`, `t : Bˣ`, `s ^ 2 = 1`, and `t * s = s * t⁻¹`. -/
noncomputable def dihedAlgHomEquivSemidirectPair :
    (MonoidAlgebra K (DihedralGroup 0) →ₐ[K] B) ≃
      {p : B × Bˣ // p.1 ^ 2 = 1 ∧ (p.2 : B) * p.1 = p.1 * ↑p.2⁻¹} :=
  (dihedAlgHomEquivInvolutionPair K B).trans (involutionPairEquivSemidirectPair B)

@[simp, grind =]
theorem dihedAlgHomEquivSemidirectPair_apply_fst
    (φ : MonoidAlgebra K (DihedralGroup 0) →ₐ[K] B) :
    (dihedAlgHomEquivSemidirectPair K B φ).1.1 = φ (dihedA K) :=
  (rfl)

@[simp, grind =]
theorem dihedAlgHomEquivSemidirectPair_apply_snd_val
    (φ : MonoidAlgebra K (DihedralGroup 0) →ₐ[K] B) :
    (((dihedAlgHomEquivSemidirectPair K B φ).1.2 : Bˣ) : B) = φ (dihedT K) := by
  simp [dihedAlgHomEquivSemidirectPair, involutionPairEquivSemidirectPair, ← map_mul]

@[simp, grind =]
theorem dihedAlgHomEquivSemidirectPair_symm_apply_dihedA
    (p : {p : B × Bˣ // p.1 ^ 2 = 1 ∧ (p.2 : B) * p.1 = p.1 * ↑p.2⁻¹}) :
    (dihedAlgHomEquivSemidirectPair K B).symm p (dihedA K) = p.1.1 := by
  simp [dihedAlgHomEquivSemidirectPair, involutionPairEquivSemidirectPair]

@[simp, grind =]
theorem dihedAlgHomEquivSemidirectPair_symm_apply_dihedB
    (p : {p : B × Bˣ // p.1 ^ 2 = 1 ∧ (p.2 : B) * p.1 = p.1 * ↑p.2⁻¹}) :
    (dihedAlgHomEquivSemidirectPair K B).symm p (dihedB K) = p.1.1 * (p.1.2 : B) := by
  simp [dihedAlgHomEquivSemidirectPair, involutionPairEquivSemidirectPair]

@[simp, grind =]
theorem dihedAlgHomEquivSemidirectPair_symm_apply_dihedT
    (p : {p : B × Bˣ // p.1 ^ 2 = 1 ∧ (p.2 : B) * p.1 = p.1 * ↑p.2⁻¹}) :
    (dihedAlgHomEquivSemidirectPair K B).symm p (dihedT K) = (p.1.2 : B) := by
  rw [← dihedA_mul_dihedB, map_mul, dihedAlgHomEquivSemidirectPair_symm_apply_dihedA,
    dihedAlgHomEquivSemidirectPair_symm_apply_dihedB, ← mul_assoc, ← sq, p.2.1, one_mul]

end Presentations

section Automorphisms

/-- Involutive $K$-algebra automorphism of $K[D_\infty]$ swapping `dihedA K` and `dihedB K`,
induced by `DihedralGroup.swapInvolutionAut`. -/
noncomputable def dihedSwapAlgEquiv (K : Type*) [CommSemiring K] :
    MonoidAlgebra K (DihedralGroup 0) ≃ₐ[K] MonoidAlgebra K (DihedralGroup 0) :=
  domCongr K K DihedralGroup.swapInvolutionAut

/-- Unfolding of `dihedSwapAlgEquiv` as `domCongr K K DihedralGroup.swapInvolutionAut`. -/
theorem dihedSwapAlgEquiv_def (K : Type*) [CommSemiring K] :
    dihedSwapAlgEquiv K = domCongr K K DihedralGroup.swapInvolutionAut :=
  (rfl)

@[simp, grind =]
theorem dihedSwapAlgEquiv_dihedA {K : Type*} [CommSemiring K] :
    dihedSwapAlgEquiv K (dihedA K) = dihedB K := by
  simp [dihedSwapAlgEquiv_def, dihedA_def, dihedB_def]

@[simp, grind =]
theorem dihedSwapAlgEquiv_dihedB {K : Type*} [CommSemiring K] :
    dihedSwapAlgEquiv K (dihedB K) = dihedA K := by
  simp [dihedSwapAlgEquiv_def, dihedA_def, dihedB_def]

@[simp, grind =]
theorem dihedSwapAlgEquiv_symm (K : Type*) [CommSemiring K] :
    (dihedSwapAlgEquiv K).symm = dihedSwapAlgEquiv K :=
  (rfl)

/-- `dihedSwapAlgEquiv K` is an involution. -/
theorem dihedSwapAlgEquiv_involutive (K : Type*) [CommSemiring K] :
    Function.Involutive (dihedSwapAlgEquiv K) := fun u ↦ by
  simpa using (dihedSwapAlgEquiv K).symm_apply_apply u

@[simp, grind =]
theorem dihedSwapAlgEquiv_apply_apply {K : Type*} [CommSemiring K]
    (u : MonoidAlgebra K (DihedralGroup 0)) :
    dihedSwapAlgEquiv K (dihedSwapAlgEquiv K u) = u :=
  dihedSwapAlgEquiv_involutive K u

private noncomputable def dihedSignAlgHom (K : Type*) [CommRing K] :
    MonoidAlgebra K (DihedralGroup 0) →ₐ[K] MonoidAlgebra K (DihedralGroup 0) :=
  (dihedAlgHomEquivInvolutionPair K (MonoidAlgebra K (DihedralGroup 0))).symm
    ⟨(-dihedA K, -dihedB K), by simp, by simp⟩

private theorem dihedSignAlgHom_comp_self (K : Type*) [CommRing K] :
    (dihedSignAlgHom K).comp (dihedSignAlgHom K) =
      AlgHom.id K (MonoidAlgebra K (DihedralGroup 0)) := by
  apply dihedAlgHom_ext <;> simp [dihedSignAlgHom]

/-- Involutive $K$-algebra automorphism of $K[D_\infty]$ negating both reflection generators
`dihedA K ↦ -dihedA K` and `dihedB K ↦ -dihedB K` while fixing `dihedT K`. -/
noncomputable def dihedSignAlgEquiv (K : Type*) [CommRing K] :
    MonoidAlgebra K (DihedralGroup 0) ≃ₐ[K] MonoidAlgebra K (DihedralGroup 0) :=
  AlgEquiv.ofAlgHom (dihedSignAlgHom K) (dihedSignAlgHom K)
    (dihedSignAlgHom_comp_self K) (dihedSignAlgHom_comp_self K)

@[simp, grind =]
theorem dihedSignAlgEquiv_dihedA {K : Type*} [CommRing K] :
    dihedSignAlgEquiv K (dihedA K) = -dihedA K := by
  simp [dihedSignAlgEquiv, dihedSignAlgHom]

@[simp, grind =]
theorem dihedSignAlgEquiv_dihedB {K : Type*} [CommRing K] :
    dihedSignAlgEquiv K (dihedB K) = -dihedB K := by
  simp [dihedSignAlgEquiv, dihedSignAlgHom]

@[simp, grind =]
theorem dihedSignAlgEquiv_dihedT {K : Type*} [CommRing K] :
    dihedSignAlgEquiv K (dihedT K) = dihedT K := by
  simp [dihedSignAlgEquiv, dihedSignAlgHom]

@[simp, grind =]
theorem dihedSignAlgEquiv_symm (K : Type*) [CommRing K] :
    (dihedSignAlgEquiv K).symm = dihedSignAlgEquiv K :=
  (rfl)

/-- `dihedSignAlgEquiv K` is an involution. -/
theorem dihedSignAlgEquiv_involutive (K : Type*) [CommRing K] :
    Function.Involutive (dihedSignAlgEquiv K) := fun u ↦ by
  simpa using (dihedSignAlgEquiv K).symm_apply_apply u

@[simp, grind =]
theorem dihedSignAlgEquiv_apply_apply {K : Type*} [CommRing K]
    (u : MonoidAlgebra K (DihedralGroup 0)) :
    dihedSignAlgEquiv K (dihedSignAlgEquiv K u) = u :=
  dihedSignAlgEquiv_involutive K u

end Automorphisms

section LaurentDecomp

variable (K : Type*) [CommSemiring K]

/-- Canonical $K$-linear synthesis map sending a pair `(f, g)` of Laurent polynomials in
$K[T, T^{-1}]$ to $f(t) + s g(t) \in K[D_\infty]$. -/
noncomputable def dihedOfLaurent (f g : LaurentPolynomial K) :
    MonoidAlgebra K (DihedralGroup 0) :=
  TauCeti.laurentEval (dihedTUnit K) f + dihedA K * TauCeti.laurentEval (dihedTUnit K) g

/-- Explicit formula for `dihedOfLaurent K f g`. -/
theorem dihedOfLaurent_def (f g : LaurentPolynomial K) :
    dihedOfLaurent K f g =
      TauCeti.laurentEval (dihedTUnit K) f + dihedA K * TauCeti.laurentEval (dihedTUnit K) g :=
  (rfl)

@[simp, grind =]
theorem dihedOfLaurent_zero_zero : dihedOfLaurent K 0 0 = 0 := by simp [dihedOfLaurent_def]

@[simp, grind =]
theorem dihedOfLaurent_one_zero : dihedOfLaurent K 1 0 = 1 := by simp [dihedOfLaurent_def]

@[simp, grind =]
theorem dihedOfLaurent_zero_one : dihedOfLaurent K 0 1 = dihedA K := by simp [dihedOfLaurent_def]

/-- `dihedOfLaurent K` sends `(0, T 1)` to `dihedB K`. -/
theorem dihedOfLaurent_zero_T_one : dihedOfLaurent K 0 (LaurentPolynomial.T 1) = dihedB K := by
  simp [dihedOfLaurent_def]

/-- `dihedOfLaurent K` sends `(T 1, 0)` to `dihedT K`. -/
theorem dihedOfLaurent_T_one_zero : dihedOfLaurent K (LaurentPolynomial.T 1) 0 = dihedT K := by
  simp [dihedOfLaurent_def]

variable {K} in
/-- `dihedOfLaurent K` is additive in the pair `(f, g)`. -/
theorem dihedOfLaurent_add (f₁ f₂ g₁ g₂ : LaurentPolynomial K) :
    dihedOfLaurent K (f₁ + f₂) (g₁ + g₂) = dihedOfLaurent K f₁ g₁ + dihedOfLaurent K f₂ g₂ := by
  simp only [dihedOfLaurent_def, map_add, mul_add]
  abel

variable {K} in
/-- `dihedOfLaurent K` preserves scalar multiplication by `K`. -/
theorem dihedOfLaurent_smul (c : K) (f g : LaurentPolynomial K) :
    dihedOfLaurent K (c • f) (c • g) = c • dihedOfLaurent K f g := by
  simp [dihedOfLaurent_def, smul_add]

private theorem laurentEval_dihedTUnit_C_mul_T (c : K) (n : ℤ) :
    TauCeti.laurentEval (dihedTUnit K) (LaurentPolynomial.C c * LaurentPolynomial.T n) =
      single (.r (Int.castRingHom (ZMod 0) n)) c := by
  rw [map_mul, AlgHom.apply_laurentPolynomial_C, TauCeti.laurentEval_T, val_dihedTUnit_zpow,
    ← single_eq_algebraMap_mul_of]

private theorem dihedA_mul_laurentEval_dihedTUnit_C_mul_T (c : K) (n : ℤ) :
    dihedA K * TauCeti.laurentEval (dihedTUnit K) (LaurentPolynomial.C c * LaurentPolynomial.T n) =
      single (.sr (Int.castRingHom (ZMod 0) n)) c := by
  rw [laurentEval_dihedTUnit_C_mul_T, dihedA_def, of_apply, single_mul_single,
    _root_.DihedralGroup.sr_mul_r, zero_add, one_mul]

private def rInt (n : ℤ) : DihedralGroup 0 := .r (Int.castRingHom (ZMod 0) n)

private def srInt (n : ℤ) : DihedralGroup 0 := .sr (Int.castRingHom (ZMod 0) n)

private theorem zmodCast_intCastRingHom (n : ℤ) :
    (ZMod.cast (Int.castRingHom (ZMod 0) n) : ℤ) = n := by
  simp

private theorem intCastRingHom_zmodCast (i : ZMod 0) :
    Int.castRingHom (ZMod 0) (ZMod.cast i : ℤ) = i := by
  simp

private theorem intCast_zmodZero_injective :
    Function.Injective (Int.castRingHom (ZMod 0)) := by
  intro m n h
  simpa using congrArg (ZMod.cast : ZMod 0 → ℤ) h

private theorem rInt_injective : Function.Injective rInt :=
  fun _ _ h ↦ intCast_zmodZero_injective (_root_.DihedralGroup.r.inj h)

private theorem srInt_injective : Function.Injective srInt :=
  fun _ _ h ↦ intCast_zmodZero_injective (_root_.DihedralGroup.sr.inj h)

private noncomputable def dihedRotationPart (u : MonoidAlgebra K (DihedralGroup 0)) :
    LaurentPolynomial K :=
  AddMonoidAlgebra.ofCoeff (u.coeff.comapDomain rInt (Set.injOn_of_injective rInt_injective))

private noncomputable def dihedReflectionPart (u : MonoidAlgebra K (DihedralGroup 0)) :
    LaurentPolynomial K :=
  AddMonoidAlgebra.ofCoeff (u.coeff.comapDomain srInt (Set.injOn_of_injective srInt_injective))

@[simp]
private theorem coeff_dihedRotationPart (u : MonoidAlgebra K (DihedralGroup 0)) (n : ℤ) :
    (dihedRotationPart K u).coeff n = u.coeff (.r (Int.castRingHom (ZMod 0) n)) := by
  simp [dihedRotationPart, Finsupp.comapDomain_apply, rInt]

@[simp]
private theorem coeff_dihedReflectionPart (u : MonoidAlgebra K (DihedralGroup 0)) (n : ℤ) :
    (dihedReflectionPart K u).coeff n = u.coeff (.sr (Int.castRingHom (ZMod 0) n)) := by
  simp [dihedReflectionPart, Finsupp.comapDomain_apply, srInt]

private theorem dihedRotationPart_add (u v : MonoidAlgebra K (DihedralGroup 0)) :
    dihedRotationPart K (u + v) = dihedRotationPart K u + dihedRotationPart K v := by
  ext n; simp

private theorem dihedReflectionPart_add (u v : MonoidAlgebra K (DihedralGroup 0)) :
    dihedReflectionPart K (u + v) = dihedReflectionPart K u + dihedReflectionPart K v := by
  ext n; simp

private theorem dihedRotationPart_single_r (i : ZMod 0) (c : K) :
    dihedRotationPart K (single (.r i) c) =
      LaurentPolynomial.C c * LaurentPolynomial.T (ZMod.cast i : ℤ) := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  ext n
  rw [coeff_dihedRotationPart, AddMonoidAlgebra.coeff_single, coeff_single,
    Finsupp.single_apply, Finsupp.single_apply]
  have heq : (i = Int.castRingHom (ZMod 0) n) ↔ (ZMod.cast i : ℤ) = n :=
    ⟨fun h ↦ by rw [h, zmodCast_intCastRingHom], fun h ↦ by rw [← h, intCastRingHom_zmodCast]⟩
  simp only [_root_.DihedralGroup.r.injEq, heq]

private theorem dihedReflectionPart_single_r (i : ZMod 0) (c : K) :
    dihedReflectionPart K (single (.r i) c) = 0 := by
  ext n; simp

private theorem dihedRotationPart_single_sr (i : ZMod 0) (c : K) :
    dihedRotationPart K (single (.sr i) c) = 0 := by
  ext n; simp

private theorem dihedReflectionPart_single_sr (i : ZMod 0) (c : K) :
    dihedReflectionPart K (single (.sr i) c) =
      LaurentPolynomial.C c * LaurentPolynomial.T (ZMod.cast i : ℤ) := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  ext n
  rw [coeff_dihedReflectionPart, AddMonoidAlgebra.coeff_single, coeff_single,
    Finsupp.single_apply, Finsupp.single_apply]
  have heq : (i = Int.castRingHom (ZMod 0) n) ↔ (ZMod.cast i : ℤ) = n :=
    ⟨fun h ↦ by rw [h, zmodCast_intCastRingHom], fun h ↦ by rw [← h, intCastRingHom_zmodCast]⟩
  simp only [_root_.DihedralGroup.sr.injEq, heq]

/-- Canonical $K$-linear decomposition $K[D_\infty] \simeq_K K[T, T^{-1}] \times K[T, T^{-1}]$
extracting the rotation and reflection Laurent polynomials $(f, g)$ of $u = f(t) + s g(t)$ via
`f.coeff n = u.coeff (.r n)` and `g.coeff n = u.coeff (.sr n)`. -/
noncomputable def dihedLaurentDecomp :
    MonoidAlgebra K (DihedralGroup 0) ≃ₗ[K] LaurentPolynomial K × LaurentPolynomial K where
  toFun u := (dihedRotationPart K u, dihedReflectionPart K u)
  map_add' u v := by ext n <;> simp
  map_smul' c u := by ext n <;> simp
  invFun p := dihedOfLaurent K p.1 p.2
  left_inv u := by
    induction u using _root_.MonoidAlgebra.induction_linear with
    | zero =>
      have h1 : dihedRotationPart K 0 = 0 := by ext; simp
      have h2 : dihedReflectionPart K 0 = 0 := by ext; simp
      change dihedOfLaurent K (dihedRotationPart K 0) (dihedReflectionPart K 0) = 0
      rw [h1, h2, dihedOfLaurent_zero_zero]
    | add u v ihu ihv =>
      change dihedOfLaurent K (dihedRotationPart K (u + v)) (dihedReflectionPart K (u + v)) = u + v
      rw [dihedRotationPart_add, dihedReflectionPart_add, dihedOfLaurent_add]
      exact congrArg₂ (· + ·) ihu ihv
    | single m c =>
      change dihedOfLaurent K (dihedRotationPart K (single m c))
        (dihedReflectionPart K (single m c)) = single m c
      rcases m with i | i
      · rw [dihedRotationPart_single_r, dihedReflectionPart_single_r, dihedOfLaurent_def,
          map_zero, mul_zero, add_zero, laurentEval_dihedTUnit_C_mul_T, intCastRingHom_zmodCast]
      · rw [dihedRotationPart_single_sr, dihedReflectionPart_single_sr, dihedOfLaurent_def,
          map_zero, zero_add, dihedA_mul_laurentEval_dihedTUnit_C_mul_T, intCastRingHom_zmodCast]
  right_inv := by
    rintro ⟨f, g⟩
    change (dihedRotationPart K (dihedOfLaurent K f g),
      dihedReflectionPart K (dihedOfLaurent K f g)) = (f, g)
    have hf : ∀ p : LaurentPolynomial K,
        (dihedRotationPart K (dihedOfLaurent K p 0),
          dihedReflectionPart K (dihedOfLaurent K p 0)) = (p, 0) := by
      intro p
      induction p using LaurentPolynomial.induction_on' with
      | add p q ihp ihq =>
        have hadd : dihedOfLaurent K (p + q) 0 = dihedOfLaurent K p 0 + dihedOfLaurent K q 0 := by
          simpa using dihedOfLaurent_add p q 0 0
        rw [hadd, dihedRotationPart_add, dihedReflectionPart_add, Prod.mk.injEq]
        exact ⟨by rw [(Prod.mk.inj ihp).1, (Prod.mk.inj ihq).1],
          by rw [(Prod.mk.inj ihp).2, (Prod.mk.inj ihq).2, add_zero]⟩
      | C_mul_T n c =>
        have heval : dihedOfLaurent K (LaurentPolynomial.C c * LaurentPolynomial.T n) 0 =
            single (.r (Int.castRingHom (ZMod 0) n)) c := by
          rw [dihedOfLaurent_def, map_zero, mul_zero, add_zero, laurentEval_dihedTUnit_C_mul_T]
        rw [heval, dihedRotationPart_single_r, dihedReflectionPart_single_r,
          zmodCast_intCastRingHom]
    have hg : ∀ q : LaurentPolynomial K,
        (dihedRotationPart K (dihedOfLaurent K 0 q),
          dihedReflectionPart K (dihedOfLaurent K 0 q)) = (0, q) := by
      intro q
      induction q using LaurentPolynomial.induction_on' with
      | add p q ihp ihq =>
        have hadd : dihedOfLaurent K 0 (p + q) = dihedOfLaurent K 0 p + dihedOfLaurent K 0 q := by
          simpa using dihedOfLaurent_add 0 0 p q
        rw [hadd, dihedRotationPart_add, dihedReflectionPart_add, Prod.mk.injEq]
        exact ⟨by rw [(Prod.mk.inj ihp).1, (Prod.mk.inj ihq).1, add_zero],
          by rw [(Prod.mk.inj ihp).2, (Prod.mk.inj ihq).2]⟩
      | C_mul_T n c =>
        have heval : dihedOfLaurent K 0 (LaurentPolynomial.C c * LaurentPolynomial.T n) =
            single (.sr (Int.castRingHom (ZMod 0) n)) c := by
          rw [dihedOfLaurent_def, map_zero, zero_add, dihedA_mul_laurentEval_dihedTUnit_C_mul_T]
        rw [heval, dihedRotationPart_single_sr, dihedReflectionPart_single_sr,
          zmodCast_intCastRingHom]
    have hfg : dihedOfLaurent K f g = dihedOfLaurent K f 0 + dihedOfLaurent K 0 g := by
      simpa using dihedOfLaurent_add f 0 0 g
    rw [hfg, dihedRotationPart_add, dihedReflectionPart_add, Prod.mk.injEq]
    exact ⟨by rw [(Prod.mk.inj (hf f)).1, (Prod.mk.inj (hg g)).1, add_zero],
      by rw [(Prod.mk.inj (hf f)).2, (Prod.mk.inj (hg g)).2, zero_add]⟩

variable {K}

@[simp, grind =]
theorem coeff_fst_dihedLaurentDecomp (u : MonoidAlgebra K (DihedralGroup 0)) (n : ℤ) :
    (dihedLaurentDecomp K u).1.coeff n = u.coeff (.r n) := by
  have hr : (_root_.DihedralGroup.r n : DihedralGroup 0) = .r (Int.castRingHom (ZMod 0) n) := rfl
  rw [hr]
  simp [dihedLaurentDecomp]

@[simp, grind =]
theorem coeff_snd_dihedLaurentDecomp (u : MonoidAlgebra K (DihedralGroup 0)) (n : ℤ) :
    (dihedLaurentDecomp K u).2.coeff n = u.coeff (.sr n) := by
  have hsr : (_root_.DihedralGroup.sr n : DihedralGroup 0) = .sr (Int.castRingHom (ZMod 0) n) := rfl
  rw [hsr]
  simp [dihedLaurentDecomp]

@[simp, grind =]
theorem dihedLaurentDecomp_symm_apply (p : LaurentPolynomial K × LaurentPolynomial K) :
    (dihedLaurentDecomp K).symm p = dihedOfLaurent K p.1 p.2 :=
  (rfl)

@[simp, grind =]
theorem dihedLaurentDecomp_dihedOfLaurent (f g : LaurentPolynomial K) :
    dihedLaurentDecomp K (dihedOfLaurent K f g) = (f, g) :=
  (dihedLaurentDecomp K).apply_symm_apply (f, g)

@[simp, grind =]
theorem dihedOfLaurent_dihedLaurentDecomp (u : MonoidAlgebra K (DihedralGroup 0)) :
    dihedOfLaurent K (dihedLaurentDecomp K u).1 (dihedLaurentDecomp K u).2 = u :=
  (dihedLaurentDecomp K).symm_apply_apply u

end LaurentDecomp

section MatrixEmbedding

variable (K : Type*) [CommSemiring K]

private noncomputable def matGenA : Matrix (Fin 2) (Fin 2) (LaurentPolynomial K) :=
  Matrix.of ![![0, 1], ![1, 0]]

private noncomputable def matGenB : Matrix (Fin 2) (Fin 2) (LaurentPolynomial K) :=
  Matrix.of ![![0, LaurentPolynomial.T (-1)], ![LaurentPolynomial.T 1, 0]]

private theorem matGenA_sq : (matGenA K) ^ 2 = 1 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matGenA, Matrix.mul_apply, Fin.sum_univ_two]

private theorem matGenB_sq : (matGenB K) ^ 2 = 1 := by
  have h1 : (LaurentPolynomial.T (-1) : LaurentPolynomial K) * LaurentPolynomial.T 1 = 1 := by
    rw [← LaurentPolynomial.T_add]
    simp
  have h2 : (LaurentPolynomial.T 1 : LaurentPolynomial K) * LaurentPolynomial.T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add]
    simp
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matGenB, Matrix.mul_apply, Fin.sum_univ_two, h1, h2]

/-- Canonical $K$-algebra embedding $\iota : K[D_\infty] \to M_{2 \times 2}(K[T, T^{-1}])$ sending
$f(t) + s g(t)$ to $\begin{bmatrix} f & g^* \\ g & f^* \end{bmatrix}$, where $h^*(T) = h(T^{-1})$
is `LaurentPolynomial.invert`. -/
noncomputable def dihedMatrixEmbed :
    MonoidAlgebra K (DihedralGroup 0) →ₐ[K] Matrix (Fin 2) (Fin 2) (LaurentPolynomial K) :=
  (dihedAlgHomEquivInvolutionPair K (Matrix (Fin 2) (Fin 2) (LaurentPolynomial K))).symm
    ⟨(matGenA K, matGenB K), matGenA_sq K, matGenB_sq K⟩

variable {K} in
/-- Evaluation of `dihedMatrixEmbed` at `1` as an explicit $2 \times 2$ matrix. -/
theorem dihedMatrixEmbed_one :
    dihedMatrixEmbed K 1 = Matrix.of ![![1, 0], ![0, 1]] := by
  rw [map_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

variable {K} in
/-- Evaluation of `dihedMatrixEmbed` on the first reflection generator `dihedA K`. -/
@[simp, grind =]
theorem dihedMatrixEmbed_dihedA :
    dihedMatrixEmbed K (dihedA K) = Matrix.of ![![0, 1], ![1, 0]] := by
  simp [dihedMatrixEmbed, matGenA]

variable {K} in
/-- Evaluation of `dihedMatrixEmbed` on the second reflection generator `dihedB K`. -/
@[simp, grind =]
theorem dihedMatrixEmbed_dihedB :
    dihedMatrixEmbed K (dihedB K) =
      Matrix.of ![![0, LaurentPolynomial.T (-1)], ![LaurentPolynomial.T 1, 0]] := by
  simp [dihedMatrixEmbed, matGenB]

variable {K} in
/-- Evaluation of `dihedMatrixEmbed` on the rotation generator `dihedT K`. -/
@[simp, grind =]
theorem dihedMatrixEmbed_dihedT :
    dihedMatrixEmbed K (dihedT K) =
      Matrix.of ![![LaurentPolynomial.T 1, 0], ![0, LaurentPolynomial.T (-1)]] := by
  rw [dihedMatrixEmbed, dihedAlgHomEquivInvolutionPair_symm_apply_dihedT]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matGenA, matGenB, Matrix.mul_apply, Fin.sum_univ_two]

private noncomputable def diagLaurentMatrixAlgHom :
    LaurentPolynomial K →ₐ[K] Matrix (Fin 2) (Fin 2) (LaurentPolynomial K) where
  toFun f := Matrix.of ![![f, 0], ![0, LaurentPolynomial.invert f]]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' f g := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' f g := by ext i j; fin_cases i <;> fin_cases j <;> simp
  commutes' r := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.algebraMap_matrix_apply, ← LaurentPolynomial.C_eq_algebraMap]

private theorem dihedMatrixEmbed_laurentEval (f : LaurentPolynomial K) :
    dihedMatrixEmbed K (TauCeti.laurentEval (dihedTUnit K) f) =
      Matrix.of ![![f, 0], ![0, LaurentPolynomial.invert f]] := by
  have hcomp :
      (dihedMatrixEmbed K).comp (TauCeti.laurentEval (dihedTUnit K)) =
        diagLaurentMatrixAlgHom K := by
    rw [TauCeti.comp_laurentEval]
    symm
    refine TauCeti.laurentEval_unique _ _ ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagLaurentMatrixAlgHom]
  exact DFunLike.congr_fun hcomp f

variable {K} in
/-- Explicit matrix formula for `dihedMatrixEmbed` on `dihedOfLaurent K f g`. -/
@[simp, grind =]
theorem dihedMatrixEmbed_dihedOfLaurent (f g : LaurentPolynomial K) :
    dihedMatrixEmbed K (dihedOfLaurent K f g) =
      Matrix.of ![![f, LaurentPolynomial.invert g], ![g, LaurentPolynomial.invert f]] := by
  rw [dihedOfLaurent_def, map_add, map_mul, dihedMatrixEmbed_laurentEval,
    dihedMatrixEmbed_laurentEval, dihedMatrixEmbed_dihedA]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrix homomorphism `dihedMatrixEmbed K` is injective over any commutative semiring `K`. -/
theorem dihedMatrixEmbed_injective : Function.Injective (dihedMatrixEmbed K) := by
  intro u v huv
  rw [← dihedOfLaurent_dihedLaurentDecomp u, ← dihedOfLaurent_dihedLaurentDecomp v] at huv ⊢
  rw [dihedMatrixEmbed_dihedOfLaurent, dihedMatrixEmbed_dihedOfLaurent] at huv
  have hf : (dihedLaurentDecomp K u).1 = (dihedLaurentDecomp K v).1 := by
    simpa using congrArg (fun M ↦ M 0 0) huv
  have hg : (dihedLaurentDecomp K u).2 = (dihedLaurentDecomp K v).2 := by
    simpa using congrArg (fun M ↦ M 1 0) huv
  rw [hf, hg]

variable {K} in
/-- Characterization of the image of `dihedMatrixEmbed K` inside $2 \times 2$ Laurent matrices:
a matrix $M$ lies in the range if and only if $M_{1,1} = M_{0,0}^*$ and $M_{0,1} = M_{1,0}^*$. -/
theorem mem_range_dihedMatrixEmbed_iff
    {M : Matrix (Fin 2) (Fin 2) (LaurentPolynomial K)} :
    M ∈ (dihedMatrixEmbed K).range ↔
      M 1 1 = LaurentPolynomial.invert (M 0 0) ∧ M 0 1 = LaurentPolynomial.invert (M 1 0) := by
  rw [AlgHom.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, rfl⟩
    rw [← dihedOfLaurent_dihedLaurentDecomp u, dihedMatrixEmbed_dihedOfLaurent]
    simp
  · rintro ⟨h11, h01⟩
    refine ⟨dihedOfLaurent K (M 0 0) (M 1 0), ?_⟩
    rw [dihedMatrixEmbed_dihedOfLaurent]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · rfl
    · exact h01.symm
    · rfl
    · exact h11.symm

end MatrixEmbedding

section CanonicalIdempotents

/-- Canonical non-trivial idempotent $e = \frac{1}{2}(1 - a)$ in $K[D_\infty]$. -/
noncomputable def dihedIdemE (K : Type*) [Field K] : MonoidAlgebra K (DihedralGroup 0) :=
  (2 : K)⁻¹ • (1 - dihedA K)

/-- Canonical non-trivial idempotent $e' = \frac{1}{2}(1 - b)$ in $K[D_\infty]$. -/
noncomputable def dihedIdemE' (K : Type*) [Field K] : MonoidAlgebra K (DihedralGroup 0) :=
  (2 : K)⁻¹ • (1 - dihedB K)

/-- Unfolding of `dihedIdemE K` as `(2 : K)⁻¹ • (1 - dihedA K)`. -/
theorem dihedIdemE_def (K : Type*) [Field K] :
    dihedIdemE K = (2 : K)⁻¹ • (1 - dihedA K) :=
  (rfl)

/-- Unfolding of `dihedIdemE' K` as `(2 : K)⁻¹ • (1 - dihedB K)`. -/
theorem dihedIdemE'_def (K : Type*) [Field K] :
    dihedIdemE' K = (2 : K)⁻¹ • (1 - dihedB K) :=
  (rfl)

/-- The generator-swapping automorphism maps $e$ to $e'$. -/
@[simp, grind =]
theorem dihedSwapAlgEquiv_dihedIdemE {K : Type*} [Field K] :
    dihedSwapAlgEquiv K (dihedIdemE K) = dihedIdemE' K := by
  rw [dihedIdemE_def, dihedIdemE'_def, map_smul, map_sub, map_one, dihedSwapAlgEquiv_dihedA]

/-- The generator-swapping automorphism maps $e'$ to $e$. -/
@[simp, grind =]
theorem dihedSwapAlgEquiv_dihedIdemE' {K : Type*} [Field K] :
    dihedSwapAlgEquiv K (dihedIdemE' K) = dihedIdemE K := by
  rw [dihedIdemE'_def, dihedIdemE_def, map_smul, map_sub, map_one, dihedSwapAlgEquiv_dihedB]

private theorem two_smul_dihed {K : Type*} [Field K] (z : MonoidAlgebra K (DihedralGroup 0)) :
    (2 : K) • z = 2 * z := by
  rw [Algebra.smul_def, map_ofNat]

section CharNeTwo

variable {K : Type*} [Field K] [NeZero (2 : K)]

private theorem two_mul_half_dihed (z : MonoidAlgebra K (DihedralGroup 0)) :
    2 * ((2 : K)⁻¹ • z) = z := by
  rw [← two_smul_dihed, smul_smul, mul_inv_cancel₀ (NeZero.ne (2 : K)), one_smul]

private theorem half_smul_two_dihed (z : MonoidAlgebra K (DihedralGroup 0)) :
    (2 : K)⁻¹ • (2 * z) = z := by
  rw [← two_smul_dihed, smul_smul, inv_mul_cancel₀ (NeZero.ne (2 : K)), one_smul]

/-- Formula for the complementary idempotent $1 - e = \frac{1}{2}(1 + a)$. -/
theorem one_sub_dihedIdemE :
    1 - dihedIdemE K = (2 : K)⁻¹ • (1 + dihedA K) := by
  have hsub : (2 : MonoidAlgebra K (DihedralGroup 0)) - (1 - dihedA K) = 1 + dihedA K := by
    rw [← one_add_one_eq_two]
    abel
  calc
    1 - dihedIdemE K = (2 : K)⁻¹ • (2 * (1 - dihedIdemE K)) := (half_smul_two_dihed _).symm
    _ = (2 : K)⁻¹ • (2 - 2 * dihedIdemE K) := by rw [mul_sub, mul_one]
    _ = (2 : K)⁻¹ • (1 + dihedA K) := by rw [dihedIdemE_def, two_mul_half_dihed, hsub]

/-- Formula for the complementary idempotent $1 - e' = \frac{1}{2}(1 + b)$. -/
theorem one_sub_dihedIdemE' :
    1 - dihedIdemE' K = (2 : K)⁻¹ • (1 + dihedB K) := by
  have hsub : (2 : MonoidAlgebra K (DihedralGroup 0)) - (1 - dihedB K) = 1 + dihedB K := by
    rw [← one_add_one_eq_two]
    abel
  calc
    1 - dihedIdemE' K = (2 : K)⁻¹ • (2 * (1 - dihedIdemE' K)) := (half_smul_two_dihed _).symm
    _ = (2 : K)⁻¹ • (2 - 2 * dihedIdemE' K) := by rw [mul_sub, mul_one]
    _ = (2 : K)⁻¹ • (1 + dihedB K) := by rw [dihedIdemE'_def, two_mul_half_dihed, hsub]

/-- The element $e = \frac{1}{2}(1 - a)$ is an idempotent of $K[D_\infty]$. -/
@[simp]
theorem isIdempotentElem_dihedIdemE : IsIdempotentElem (dihedIdemE K) := by
  rw [dihedIdemE_def, IsIdempotentElem.isIdempotentElem_half_one_sub_iff, dihedA_sq]

/-- The complementary element $1 - e = \frac{1}{2}(1 + a)$ is an idempotent of $K[D_\infty]$. -/
theorem isIdempotentElem_one_sub_dihedIdemE : IsIdempotentElem (1 - dihedIdemE K) := by
  rw [one_sub_dihedIdemE, IsIdempotentElem.isIdempotentElem_half_one_add_iff, dihedA_sq]

/-- The element $e' = \frac{1}{2}(1 - b)$ is an idempotent of $K[D_\infty]$. -/
@[simp]
theorem isIdempotentElem_dihedIdemE' : IsIdempotentElem (dihedIdemE' K) := by
  rw [dihedIdemE'_def, IsIdempotentElem.isIdempotentElem_half_one_sub_iff, dihedB_sq]

/-- The complementary element $1 - e' = \frac{1}{2}(1 + b)$ is an idempotent of $K[D_\infty]$. -/
theorem isIdempotentElem_one_sub_dihedIdemE' : IsIdempotentElem (1 - dihedIdemE' K) := by
  rw [one_sub_dihedIdemE', IsIdempotentElem.isIdempotentElem_half_one_add_iff, dihedB_sq]

/-- Under $x \mapsto 2x - 1$, the idempotent $e$ corresponds to the involution $-a$. -/
@[simp, grind =]
theorem two_mul_dihedIdemE_sub_one : 2 * dihedIdemE K - 1 = -dihedA K := by
  rw [dihedIdemE_def, two_mul_half_dihed]
  abel

/-- Under $x \mapsto 2x - 1$, the idempotent $1 - e$ corresponds to the involution $a$. -/
@[simp, grind =]
theorem two_mul_one_sub_dihedIdemE_sub_one : 2 * (1 - dihedIdemE K) - 1 = dihedA K := by
  rw [one_sub_dihedIdemE, two_mul_half_dihed]
  abel

/-- Under $x \mapsto 2x - 1$, the idempotent $e'$ corresponds to the involution $-b$. -/
@[simp, grind =]
theorem two_mul_dihedIdemE'_sub_one : 2 * dihedIdemE' K - 1 = -dihedB K := by
  rw [dihedIdemE'_def, two_mul_half_dihed]
  abel

/-- Under $x \mapsto 2x - 1$, the idempotent $1 - e'$ corresponds to the involution $b$. -/
@[simp, grind =]
theorem two_mul_one_sub_dihedIdemE'_sub_one : 2 * (1 - dihedIdemE' K) - 1 = dihedB K := by
  rw [one_sub_dihedIdemE', two_mul_half_dihed]
  abel

/-- The sign automorphism maps $e$ to its complementary idempotent $1 - e$. -/
@[simp, grind =]
theorem dihedSignAlgEquiv_dihedIdemE :
    dihedSignAlgEquiv K (dihedIdemE K) = 1 - dihedIdemE K := by
  rw [one_sub_dihedIdemE, dihedIdemE_def, map_smul, map_sub, map_one, dihedSignAlgEquiv_dihedA,
    sub_neg_eq_add]

/-- The sign automorphism maps $e'$ to its complementary idempotent $1 - e'$. -/
@[simp, grind =]
theorem dihedSignAlgEquiv_dihedIdemE' :
    dihedSignAlgEquiv K (dihedIdemE' K) = 1 - dihedIdemE' K := by
  rw [one_sub_dihedIdemE', dihedIdemE'_def, map_smul, map_sub, map_one, dihedSignAlgEquiv_dihedB,
    sub_neg_eq_add]

end CharNeTwo

end CanonicalIdempotents

end MonoidAlgebra

end Papers.arxiv_2310_09591

end
