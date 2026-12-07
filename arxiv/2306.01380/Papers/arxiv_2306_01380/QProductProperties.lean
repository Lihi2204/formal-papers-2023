module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emzar Khmaladze, Manuel Ladra, "$q$-crossed
   modules and $q$-capability of Lie algebras", arXiv:2306.01380v1,
   https://arxiv.org/abs/2306.01380v1, DOI: https://doi.org/10.1142/s0219498825501233. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.OuterAction
public import PaperLib.LinearAlgebra.QuadraticForm.DividedSquareExact
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Module.Torsion.Basic
public import Papers.arxiv_2306_01380.QTensorProduct

import PaperLib.Algebra.Lie.Abelianization
import Mathlib.Data.ZMod.QuotientRing

/-!
# Abelian $q$-Tensor/Exterior Splittings and the Divided-Square Exact Sequence

Formalizes Section `\ref{S:additional}` (`\label{abelian1}` and `\label{theorem1}`) of Emzar
Khmaladze and Manuel Ladra, *$q$-crossed modules and $q$-capability of Lie algebras*
(`arXiv:2306.01380`, `main.tex` lines 364–398 and 421–488):
1. `QRing R q = R / qR`, `qMultipleIdeal`, and `QAbQuot R q L = L / (L #_q L)`.
2. Proposition `\label{abelian1}`: abelianness for all `q : ℕ`, `q = 0` equivalences, sharp
   `0 < q` splittings, and `q = 0` counterexamples at `R = ℤ`, `L = AbelianLie ℤ`.
3. Theorem `\label{theorem1}`: `qTensorDividedSquareMap`, exactness `(i)`, Lie homomorphism `(ii)`,
   sharp `Γ^2_{QRing R q}` lift `qTensorDividedSquareModQMap` with injectivity under `QRing R q`-
   freeness for all `q : ℕ`, and counterexample at `R = ℤ`, `q = 2`, `L = AbelianLie (ZMod 2)`.

Source discrepancies: `\label{abelian1}` omits `0 < q` (counterexamples at `q = 0`),
`main.tex:396` prints
`π_1 σ_1 + π_2 σ_2 = 1` for `σ_1 π_1 + σ_2 π_2 = 1`, and `\label{theorem1}(iii)` requires
`Γ_{R_q}` rather than `Γ_R`.
-/

public section

namespace Papers.arxiv_2306_01380

open LieAlgebra
open scoped Pointwise TensorProduct

universe uR uL uL'

/-! ### 1. Ground ring `R_q = R / qR` and quotient `QAbQuot` (`L / (L #_q L)`) -/

section QRingAndMultiple

/-- The modulo-`q` quotient ring `R_q = R ⧸ Ideal.span {(q : R)}`. -/
abbrev QRing (R : Type uR) [CommRing R] (q : ℕ) : Type uR := R ⧸ Ideal.span {(q : R)}

/-- At `q = 0`, `QRing R 0` is canonically ring-isomorphic to `R`. -/
def qRingZeroEquiv (R : Type uR) [CommRing R] : QRing R 0 ≃+* R :=
  (Ideal.quotEquivOfEq (by simp : Ideal.span {((0 : ℕ) : R)} = ⊥)).trans (RingEquiv.quotientBot R)

@[simp, grind =] theorem qRingZeroEquiv_symm_apply (R : Type uR) [CommRing R] (r : R) :
    (qRingZeroEquiv R).symm r = algebraMap R (QRing R 0) r := by dsimp [qRingZeroEquiv]; rfl
theorem qRingZeroEquiv_algebraMap (R : Type uR) [CommRing R] (r : R) :
    qRingZeroEquiv R (algebraMap R (QRing R 0) r) = r := by dsimp [qRingZeroEquiv]
@[simp, grind =] theorem qRingZeroEquiv_mk (R : Type uR) [CommRing R] (r : R) :
    qRingZeroEquiv R (Ideal.Quotient.mk (Ideal.span {((0 : ℕ) : R)}) r) = r := by
  dsimp [qRingZeroEquiv]

/-- The `q`-multiple Lie ideal `(q : R) • ⊤` of an `R`-Lie algebra `L`. -/
def qMultipleIdeal (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL)
    [LieRing L] [LieAlgebra R L] : LieIdeal R L where
  __ := (q : R) • (⊤ : Submodule R L)
  lie_mem {x y} hy := by
    rcases (Submodule.mem_smul_pointwise_iff_exists y (q : R) ⊤).mp hy with ⟨m, -, rfl⟩
    rw [lie_smul]; exact Submodule.smul_mem_pointwise_smul ⁅x, m⁆ (q : R) ⊤ ⟨⟩

/-- The underlying `R`-submodule of `qMultipleIdeal R q L` is `(q : R) • ⊤`. -/
theorem qMultipleIdeal_toSubmodule (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL)
    [LieRing L] [LieAlgebra R L] :
    (qMultipleIdeal R q L).toSubmodule = (q : R) • (⊤ : Submodule R L) := by rfl

@[simp, grind =] theorem mem_qMultipleIdeal_iff {R : Type uR} [CommRing R] {q : ℕ} {L : Type uL}
    [LieRing L] [LieAlgebra R L] {x : L} :
    x ∈ qMultipleIdeal R q L ↔ ∃ m : L, q • m = x := by
  change x ∈ (q : R) • (⊤ : Submodule R L) ↔ ∃ m : L, q • m = x
  rw [Submodule.mem_smul_pointwise_iff_exists]; simp [Nat.cast_smul_eq_nsmul]

/-- Every `q • m` lies in `qMultipleIdeal R q L`. -/
theorem nsmul_mem_qMultipleIdeal (R : Type uR) [CommRing R] (q : ℕ) {L : Type uL} [LieRing L]
    [LieAlgebra R L] (m : L) : q • m ∈ qMultipleIdeal R q L := mem_qMultipleIdeal_iff.mpr ⟨m, rfl⟩

/-- When `L` is an abelian Lie algebra, `qMultipleIdeal R q L = qHash R q L ⊤`. -/
theorem qMultipleIdeal_eq_qHash_of_isLieAbelian (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL)
    [LieRing L] [LieAlgebra R L] [IsLieAbelian L] : qMultipleIdeal R q L = qHash R q L ⊤ := by
  rw [← LieSubmodule.toSubmodule_inj, qMultipleIdeal_toSubmodule, qHash_toSubmodule]
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro x hx
    rcases (Submodule.mem_smul_pointwise_iff_exists x (q : R) ⊤).mp hx with ⟨m, -, rfl⟩
    rw [Nat.cast_smul_eq_nsmul]; exact Submodule.subset_span (Or.inr ⟨⟨m, trivial⟩, rfl⟩)
  · rintro x (⟨h, g, rfl⟩ | ⟨h, rfl⟩)
    · rw [trivial_lie_zero]; exact Submodule.zero_mem _
    · rw [← Nat.cast_smul_eq_nsmul R]; exact Submodule.smul_mem_pointwise_smul (h : L) (q : R) ⊤ ⟨⟩

end QRingAndMultiple

private def abelianLieHom {R : Type uR} [CommRing R] {M N : Type*}
    [AddCommGroup M] [Module R M] [LieRing N] [LieAlgebra R N] [IsLieAbelian N]
    (f : M →ₗ[R] N) : AbelianLie M →ₗ⁅R⁆ N where
  toLinearMap := f.comp (AbelianLie.linearEquiv R M).symm.toLinearMap
  map_lie' := by simp [trivial_lie_zero]

section QAbQuotSection

/-- The quotient `L ⧸ (L #_q L)` equipped with canonical `R`-module, `QRing R q`-module, and
abelian `R`-Lie algebra structures. -/
@[ext] structure QAbQuot (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL)
    [LieRing L] [LieAlgebra R L] where
  /-- The underlying coset in `L ⧸ qHash R q L ⊤`. -/
  val : L ⧸ qHash R q L ⊤

namespace QAbQuot

section
variable {R : Type uR} [CommRing R] {q : ℕ} {L : Type uL} [LieRing L] [LieAlgebra R L]

/-- `AddCommGroup` on `QAbQuot R q L` with `zsmul n x := ⟨(n : R) • x.val⟩` so
`AddCommGroup.toIntModule` agrees definitionally with `QAbQuot.instModule` at `R = ℤ`. -/
instance instAddCommGroup : AddCommGroup (QAbQuot R q L) where
  zero := ⟨0⟩; add x y := ⟨x.val + y.val⟩; neg x := ⟨-x.val⟩; sub x y := ⟨x.val - y.val⟩
  add_assoc _ _ _ := QAbQuot.ext (add_assoc _ _ _); zero_add _ := QAbQuot.ext (zero_add _)
  add_zero _ := QAbQuot.ext (add_zero _); nsmul n x := ⟨n • x.val⟩
  nsmul_zero _ := QAbQuot.ext (zero_nsmul _); nsmul_succ _ _ := QAbQuot.ext (succ_nsmul _ _)
  zsmul n x := ⟨(n : R) • x.val⟩
  zsmul_zero' x := QAbQuot.ext (by change ((0 : ℤ) : R) • x.val = 0; simp)
  zsmul_succ' n x := QAbQuot.ext (by
    change (((n.succ : ℕ) : ℤ) : R) • x.val = (((n : ℕ) : ℤ) : R) • x.val + x.val
    push_cast; rw [add_smul, one_smul])
  zsmul_neg' n x := QAbQuot.ext (by
    change (Int.negSucc n : R) • x.val = -((((n.succ : ℕ) : ℤ) : R) • x.val)
    rw [Int.cast_negSucc, neg_smul]; push_cast; rfl)
  neg_add_cancel _ := QAbQuot.ext (neg_add_cancel _); add_comm _ _ := QAbQuot.ext (add_comm _ _)
  sub_eq_add_neg _ _ := QAbQuot.ext (sub_eq_add_neg _ _)

@[simp, grind =] theorem val_zero : (0 : QAbQuot R q L).val = 0 := by rfl
@[simp, grind =] theorem val_add (x y : QAbQuot R q L) : (x + y).val = x.val + y.val := by rfl
@[simp, grind =] theorem val_neg (x : QAbQuot R q L) : (-x).val = -x.val := by rfl
@[simp, grind =] theorem val_sub (x y : QAbQuot R q L) : (x - y).val = x.val - y.val := by rfl

/-- `R`-module structure on `QAbQuot R q L` transported from `L ⧸ qHash R q L ⊤`. -/
instance instModule : Module R (QAbQuot R q L) where
  smul r x := ⟨r • x.val⟩; one_smul x := QAbQuot.ext (one_smul R x.val)
  mul_smul r s x := QAbQuot.ext (mul_smul r s x.val); smul_zero r := QAbQuot.ext (smul_zero r)
  smul_add r x y := QAbQuot.ext (smul_add r x.val y.val)
  add_smul r s x := QAbQuot.ext (add_smul r s x.val); zero_smul x := QAbQuot.ext (zero_smul R x.val)

@[simp, grind =] theorem val_smul (r : R) (x : QAbQuot R q L) : (r • x).val = r • x.val := by rfl

/-- Trivial (abelian) Lie bracket on `QAbQuot R q L`. -/
instance instBracket : Bracket (QAbQuot R q L) (QAbQuot R q L) := ⟨fun _ _ ↦ 0⟩
@[simp, grind =] theorem lie_eq_zero (x y : QAbQuot R q L) : ⁅x, y⁆ = 0 := by rfl

/-- Abelian `LieRing` structure on `QAbQuot R q L`. -/
instance instLieRing : LieRing (QAbQuot R q L) where
  add_lie _ _ _ := (add_zero 0).symm; lie_add _ _ _ := (add_zero 0).symm
  lie_self _ := rfl; leibniz_lie _ _ _ := (add_zero 0).symm

/-- `QAbQuot R q L` is an abelian Lie ring. -/
instance instIsLieAbelian : IsLieAbelian (QAbQuot R q L) := ⟨fun _ _ ↦ rfl⟩

/-- Abelian `LieAlgebra R` structure on `QAbQuot R q L`. -/
instance instLieAlgebra : LieAlgebra R (QAbQuot R q L) where lie_smul c _ _ := (smul_zero c).symm
end

/-- Every element of `QAbQuot R q L` is annihilated by `(q : R)`. -/
theorem isTorsionBy (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL)
    [LieRing L] [LieAlgebra R L] : Module.IsTorsionBy R (QAbQuot R q L) (q : R) := by
  rintro ⟨x⟩; obtain ⟨g, rfl⟩ := (qHash R q L ⊤).surjective_mkQ x
  apply QAbQuot.ext; rw [val_smul, val_zero]; change (q : R) • (qHash R q L ⊤).mkQ g = 0
  rw [← map_smul, Nat.cast_smul_eq_nsmul, LieIdeal.mkQ_eq_zero]
  exact nsmul_mem_qHash (⟨g, trivial⟩ : (⊤ : LieIdeal R L))

/-- `QAbQuot R q L` is torsion by the ideal `Ideal.span {(q : R)}`. -/
theorem isTorsionBySet_span (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL) [LieRing L]
    [LieAlgebra R L] : Module.IsTorsionBySet R (QAbQuot R q L) (Ideal.span {(q : R)}) :=
  (Module.isTorsionBySet_span_singleton_iff (q : R)).mpr (isTorsionBy R q L)

section
variable {R : Type uR} [CommRing R] {q : ℕ} {L : Type uL} [LieRing L] [LieAlgebra R L]

/-- Canonical `QRing R q`-module structure on `QAbQuot R q L`. -/
instance instModuleQRing : Module (QRing R q) (QAbQuot R q L) := (isTorsionBySet_span R q L).module

@[simp, grind =] theorem quotientMk_smul (r : R) (x : QAbQuot R q L) :
    (Ideal.Quotient.mk (Ideal.span {(q : R)}) r : QRing R q) • x = r • x := rfl

/-- Scalar tower `R → QRing R q → QAbQuot R q L`. -/
instance instIsScalarTowerQRing : IsScalarTower R (QRing R q) (QAbQuot R q L) :=
  IsScalarTower.mk fun r c x ↦ by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [← Ideal.Quotient.algebraMap_eq, Algebra.smul_def, ← RingHom.map_mul,
      Ideal.Quotient.algebraMap_eq, quotientMk_smul, quotientMk_smul, mul_smul]
end

end QAbQuot

variable (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL) [LieRing L] [LieAlgebra R L]

/-- Canonical surjective Lie algebra homomorphism `L →ₗ⁅R⁆ QAbQuot R q L`. -/
def qAbQuotMk : L →ₗ⁅R⁆ QAbQuot R q L where
  toFun g := ⟨(qHash R q L ⊤).mkQ g⟩
  map_add' _ _ := QAbQuot.ext (map_add _ _ _); map_smul' _ _ := QAbQuot.ext (map_smul _ _ _)
  map_lie' {x y} := QAbQuot.ext <| by
    rw [QAbQuot.lie_eq_zero, QAbQuot.val_zero]
    exact (LieIdeal.mkQ_eq_zero (I := qHash R q L ⊤)).mpr
      (lie_mem_qHash (⟨x, trivial⟩ : (⊤ : LieIdeal R L)) y)

/-- Definitional formula for `qAbQuotMk`. -/
theorem qAbQuotMk_def (g : L) : qAbQuotMk R q L g = ⟨(qHash R q L ⊤).mkQ g⟩ := by dsimp [qAbQuotMk]
@[simp, grind =] theorem qAbQuotMk_val (g : L) :
    (qAbQuotMk R q L g).val = (qHash R q L ⊤).mkQ g := by dsimp [qAbQuotMk]

/-- `qAbQuotMk R q L` is surjective. -/
theorem qAbQuotMk_surjective : Function.Surjective (qAbQuotMk R q L) := by
  rintro ⟨x⟩; obtain ⟨g, rfl⟩ := (qHash R q L ⊤).surjective_mkQ x; exact ⟨g, rfl⟩

/-- The kernel of `qAbQuotMk R q L` is `qHash R q L ⊤`. -/
@[simp, grind =] theorem ker_qAbQuotMk : (qAbQuotMk R q L).ker = qHash R q L ⊤ := by
  ext g; simp [LieHom.mem_ker, QAbQuot.ext_iff, qAbQuotMk_val]

variable {R q L}

@[simp, grind =] theorem qAbQuotMk_eq_zero_iff {g : L} :
    qAbQuotMk R q L g = 0 ↔ g ∈ qHash R q L ⊤ := by rw [← LieHom.mem_ker, ker_qAbQuotMk]

/-- Two elements of `L` have the same image in `QAbQuot R q L` iff their difference lies in
`qHash R q L ⊤`. -/
theorem qAbQuotMk_eq_mk_iff {g₁ g₂ : L} :
    qAbQuotMk R q L g₁ = qAbQuotMk R q L g₂ ↔ g₁ - g₂ ∈ qHash R q L ⊤ := by
  rw [← sub_eq_zero, ← map_sub, qAbQuotMk_eq_zero_iff]

@[simp, grind =] theorem qAbQuotMk_nsmul (g : L) : qAbQuotMk R q L (q • g) = 0 :=
  qAbQuotMk_eq_zero_iff.mpr (nsmul_mem_qHash (⟨g, trivial⟩ : (⊤ : LieIdeal R L)))
theorem qAbQuotMk_cast_smul (g : L) : qAbQuotMk R q L ((q : R) • g) = 0 := by
  rw [Nat.cast_smul_eq_nsmul, qAbQuotMk_nsmul]

/-- Two `R`-linear maps out of `QAbQuot R q L` agreeing on all `qAbQuotMk R q L g` are equal. -/
theorem QAbQuot.linearMap_ext {M : Type*} [AddCommGroup M] [Module R M]
    {f₁ f₂ : QAbQuot R q L →ₗ[R] M}
    (h : ∀ g : L, f₁ (qAbQuotMk R q L g) = f₂ (qAbQuotMk R q L g)) : f₁ = f₂ :=
  LinearMap.ext fun x ↦ by obtain ⟨g, rfl⟩ := qAbQuotMk_surjective R q L x; exact h g

/-- Two `R`-Lie homomorphisms out of `QAbQuot R q L` agreeing on all `qAbQuotMk R q L g` are
equal. -/
theorem QAbQuot.hom_ext {M : Type*} [LieRing M] [LieAlgebra R M]
    {f₁ f₂ : QAbQuot R q L →ₗ⁅R⁆ M}
    (h : ∀ g : L, f₁ (qAbQuotMk R q L g) = f₂ (qAbQuotMk R q L g)) : f₁ = f₂ :=
  LieHom.ext fun x ↦ LinearMap.congr_fun (QAbQuot.linearMap_ext h) x

variable (R q L)

/-- Canonical `R`-linear equivalence `QAbQuot R q L ≃ₗ[R] (L ⧸ qHash R q L ⊤)`. -/
def qAbQuotLinearEquiv : QAbQuot R q L ≃ₗ[R] (L ⧸ qHash R q L ⊤) where
  toFun := QAbQuot.val; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun := QAbQuot.mk; left_inv _ := rfl; right_inv _ := rfl

@[simp, grind =] theorem qAbQuotLinearEquiv_apply (x : QAbQuot R q L) :
    qAbQuotLinearEquiv R q L x = x.val := by dsimp [qAbQuotLinearEquiv]
@[simp, grind =] theorem qAbQuotLinearEquiv_symm_apply (y : L ⧸ qHash R q L ⊤) :
    (qAbQuotLinearEquiv R q L).symm y = ⟨y⟩ := by dsimp [qAbQuotLinearEquiv]

variable {R q L} {L' : Type uL'} [LieRing L'] [LieAlgebra R L']

/-- Functorial pushforward `QAbQuot R q L →ₗ⁅R⁆ QAbQuot R q L'` induced by `f : L →ₗ⁅R⁆ L'`. -/
def qAbQuotMap (f : L →ₗ⁅R⁆ L') : QAbQuot R q L →ₗ⁅R⁆ QAbQuot R q L' :=
  let φ := (qHash R q L ⊤).liftQ ((qAbQuotMk R q L').comp f) fun _ hx ↦ by
    rw [LieHom.mem_ker, LieHom.comp_apply, qAbQuotMk_eq_zero_iff]
    exact qHash_map_le (le_top : (⊤ : LieIdeal R L).map f ≤ ⊤) (LieIdeal.mem_map hx)
  { toLinearMap := φ.toLinearMap.comp (qAbQuotLinearEquiv R q L).toLinearMap
    map_lie' := by simp [QAbQuot.lie_eq_zero] }

@[simp, grind =] theorem qAbQuotMap_qAbQuotMk (f : L →ₗ⁅R⁆ L') (g : L) :
    qAbQuotMap f (qAbQuotMk R q L g) = qAbQuotMk R q L' (f g) := by
  dsimp [qAbQuotMap, qAbQuotLinearEquiv]
  change (qHash R q L ⊤).liftQ ((qAbQuotMk R q L').comp f) _ ((qHash R q L ⊤).mkQ g) = _
  rw [LieIdeal.mkQ_apply, LieIdeal.liftQ_apply, LieHom.comp_apply]

/-- `qAbQuotMap f` is also `QRing R q`-linear. -/
theorem qAbQuotMap_qring_smul (f : L →ₗ⁅R⁆ L') (c : QRing R q) (x : QAbQuot R q L) :
    qAbQuotMap f (c • x) = c • qAbQuotMap f x := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [QAbQuot.quotientMk_smul, QAbQuot.quotientMk_smul, map_smul]

/-- Functorial `QRing R q`-linear map `QAbQuot R q L →ₗ[QRing R q] QAbQuot R q L'`. -/
def qAbQuotMapLinear (f : L →ₗ⁅R⁆ L') : QAbQuot R q L →ₗ[QRing R q] QAbQuot R q L' where
  toFun := qAbQuotMap f; map_add' := (qAbQuotMap f).map_add; map_smul' := qAbQuotMap_qring_smul f

@[simp, grind =] theorem qAbQuotMapLinear_apply (f : L →ₗ⁅R⁆ L') (x : QAbQuot R q L) :
    qAbQuotMapLinear f x = qAbQuotMap f x := by dsimp [qAbQuotMapLinear]

variable (R q L)

/-- When `L` is an abelian `R`-Lie algebra, `QAbQuot R q L` is canonically `QRing R q`-linearly
isomorphic to `L ⧸ ((q : R) • (⊤ : Submodule R L))`. -/
def qAbQuotEquivOfIsLieAbelian [IsLieAbelian L] :
    QAbQuot R q L ≃ₗ[QRing R q] (L ⧸ ((q : R) • (⊤ : Submodule R L))) :=
  let hEq : (qHash R q L ⊤).toSubmodule = (q : R) • (⊤ : Submodule R L) := by
    rw [← qMultipleIdeal_eq_qHash_of_isLieAbelian R q L, qMultipleIdeal_toSubmodule]
  let eR := (qAbQuotLinearEquiv R q L).trans (Submodule.quotEquivOfEq _ _ hEq)
  { toAddEquiv := eR.toAddEquiv
    map_smul' c x := by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [RingHom.id_apply, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul, algebraMap_smul]
      exact eR.map_smul r x }

@[simp, grind =] theorem qAbQuotEquivOfIsLieAbelian_qAbQuotMk [IsLieAbelian L] (g : L) :
    qAbQuotEquivOfIsLieAbelian R q L (qAbQuotMk R q L g) = Submodule.Quotient.mk g := by
  dsimp [qAbQuotEquivOfIsLieAbelian, qAbQuotLinearEquiv, qAbQuotMk]; rfl
@[simp, grind =] theorem qAbQuotEquivOfIsLieAbelian_symm_mk [IsLieAbelian L] (g : L) :
    (qAbQuotEquivOfIsLieAbelian R q L).symm (Submodule.Quotient.mk g) = qAbQuotMk R q L g := by
  apply (qAbQuotEquivOfIsLieAbelian R q L).injective; simp

end QAbQuotSection

/-! ### 2. Abelian $q$-tensor and $q$-exterior products (`Proposition abelian1`) -/

section Abelian1

section IsLieAbelianProps

variable {R : Type uR} [CommRing R] {q : ℕ} {L : Type uL} [LieRing L] [LieAlgebra R L]
  [IsLieAbelian L]

private lemma q_smul_tm_of_isLieAbelian (h : (⊤ : LieIdeal R L)) (g : L) :
    q • tm (R := R) q h g = 0 := by
  rw [← t10, show (⟨⁅(h : L), g⁆, lie_mem_left R L ⊤ _ _ h.2⟩ : (⊤ : LieIdeal R L)) = 0 from
    Subtype.ext (trivial_lie_zero _ _ _ _), qBrace_zero]

/-- For an abelian `R`-Lie algebra `L` and every `q : ℕ`, `QTensor R q L ⊤` is abelian. -/
theorem isLieAbelian_qTensor_of_isLieAbelian : IsLieAbelian (QTensor R q L ⊤) := by
  refine ⟨fun x y ↦ ?_⟩
  induction x using QTensor.induction_on generalizing y with
  | tm_mem h₁ g₁ =>
    induction y using QTensor.induction_on with
    | tm_mem _ _ =>
      rw [t6, show (⟨⁅(h₁ : L), g₁⁆, lie_mem_left R L ⊤ _ _ h₁.2⟩ : (⊤ : LieIdeal R L)) = 0 from
        Subtype.ext (trivial_lie_zero _ _ _ _), tm_zero_left]
    | qBrace_mem h₂ =>
      rw [← lie_skew, t7, show ⁅q • h₂, h₁⁆ = 0 from Subtype.ext (trivial_lie_zero _ _ _ _),
        trivial_lie_zero _ _ (q • (h₂ : L)) g₁, tm_zero_left, tm_zero_right, add_zero, neg_zero]
    | zero_mem => exact lie_zero _
    | add_mem _ _ a b => rw [lie_add, a, b, add_zero]
    | smul_mem _ _ a => rw [lie_smul, a, smul_zero]
  | qBrace_mem h₁ =>
    induction y using QTensor.induction_on with
    | tm_mem h₂ g₂ =>
      rw [t7, show ⁅q • h₁, h₂⁆ = 0 from Subtype.ext (trivial_lie_zero _ _ _ _),
        trivial_lie_zero _ _ (q • (h₁ : L)) g₂, tm_zero_left, tm_zero_right, add_zero]
    | qBrace_mem _ => rw [t9, tm_nsmul_left, tm_nsmul_right, q_smul_tm_of_isLieAbelian, smul_zero]
    | zero_mem => exact lie_zero _
    | add_mem _ _ a b => rw [lie_add, a, b, add_zero]
    | smul_mem _ _ a => rw [lie_smul, a, smul_zero]
  | zero_mem => exact zero_lie _
  | add_mem _ _ a b => rw [add_lie, a y, b y, add_zero]
  | smul_mem _ _ a => rw [smul_lie, a y, smul_zero]

/-- For an abelian `R`-Lie algebra `L` and every `q : ℕ`, `QExterior R q L ⊤` is abelian. -/
theorem isLieAbelian_qExterior_of_isLieAbelian : IsLieAbelian (QExterior R q L ⊤) := by
  refine ⟨fun y₁ y₂ ↦ ?_⟩
  obtain ⟨x₁, rfl⟩ := qExteriorMk_surjective R q L ⊤ y₁
  obtain ⟨x₂, rfl⟩ := qExteriorMk_surjective R q L ⊤ y₂
  rw [← LieHom.map_lie, (isLieAbelian_qTensor_of_isLieAbelian).trivial x₁ x₂, map_zero]

end IsLieAbelianProps

section AbelianLifts

variable {R : Type uR} [CommRing R] {q : ℕ} {L : Type uL} [LieRing L] [LieAlgebra R L]
  [IsLieAbelian L]

private noncomputable def abelianQTensorHom {M : Type*} [LieRing M] [LieAlgebra R M]
    [IsLieAbelian M] (ftm : L →ₗ[R] L →ₗ[R] M) (fbrace : L →ₗ[R] M)
    (hq : 0 < q → ∀ x y : L, q • ftm x y = 0) : QTensor R q L ⊤ →ₗ⁅R⁆ M :=
  qTensorLift (fun h g ↦ ftm (h : L) g) (fun h ↦ fbrace (h : L))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp [trivial_lie_zero]) (fun _ _ _ ↦ by simp [trivial_lie_zero])
    (fun _ _ _ _ ↦ by simp [trivial_lie_zero]) (fun _ _ _ _ ↦ by simp [trivial_lie_zero])
    (fun _ _ _ _ _ ↦ by simp)
    (fun hq' _ _ ↦ by rw [trivial_lie_zero _ _ (fbrace _) (fbrace _), map_nsmul, hq hq'])
    (fun hq' _ _ ↦ by simp [trivial_lie_zero, hq hq'])

private lemma abelianQTensorHom_tm {M : Type*} [LieRing M] [LieAlgebra R M] [IsLieAbelian M]
    (ftm : L →ₗ[R] L →ₗ[R] M) (fbrace : L →ₗ[R] M) (hq : 0 < q → ∀ x y : L, q • ftm x y = 0)
    (h : (⊤ : LieIdeal R L)) (g : L) :
    abelianQTensorHom ftm fbrace hq (tm q h g) = ftm (h : L) g :=
  qTensorLift_tm _ _ _ _ _ _ _ _ _ _ _ _ _ h g
private lemma abelianQTensorHom_qBrace {M : Type*} [LieRing M] [LieAlgebra R M] [IsLieAbelian M]
    (ftm : L →ₗ[R] L →ₗ[R] M) (fbrace : L →ₗ[R] M) (hq : 0 < q → ∀ x y : L, q • ftm x y = 0)
    (hq' : 0 < q) (h : (⊤ : LieIdeal R L)) :
    abelianQTensorHom ftm fbrace hq (qBrace q h) = fbrace (h : L) :=
  qTensorLift_qBrace_of_pos _ _ _ _ _ _ _ _ _ _ _ _ _ hq' h

private noncomputable def abelianQExteriorHom {M : Type*} [LieRing M] [LieAlgebra R M]
    [IsLieAbelian M] (fw : L →ₗ[R] L →ₗ[R] M) (fbrace : L →ₗ[R] M)
    (hq : 0 < q → ∀ x y : L, q • fw x y = 0) (hdiag : ∀ x : L, fw x x = 0) :
    QExterior R q L ⊤ →ₗ⁅R⁆ M :=
  qExteriorLiftOfQTensor (abelianQTensorHom fw fbrace hq) fun h ↦
    (abelianQTensorHom_tm fw fbrace hq h (h : L)).trans (hdiag (h : L))

private lemma abelianQExteriorHom_wedge {M : Type*} [LieRing M] [LieAlgebra R M] [IsLieAbelian M]
    (fw : L →ₗ[R] L →ₗ[R] M) (fbrace : L →ₗ[R] M) (hq : 0 < q → ∀ x y : L, q • fw x y = 0)
    (hdiag : ∀ x : L, fw x x = 0) (h : (⊤ : LieIdeal R L)) (g : L) :
    abelianQExteriorHom fw fbrace hq hdiag (wedge q h g) = fw (h : L) g := by
  dsimp [abelianQExteriorHom]; rw [← qExteriorMk_tm, qExteriorLiftOfQTensor_qExteriorMk,
    abelianQTensorHom_tm]
private lemma abelianQExteriorHom_qBraceExt {M : Type*} [LieRing M] [LieAlgebra R M]
    [IsLieAbelian M] (fw : L →ₗ[R] L →ₗ[R] M) (fbrace : L →ₗ[R] M)
    (hq : 0 < q → ∀ x y : L, q • fw x y = 0) (hdiag : ∀ x : L, fw x x = 0)
    (hq' : 0 < q) (h : (⊤ : LieIdeal R L)) :
    abelianQExteriorHom fw fbrace hq hdiag (qBraceExt q h) = fbrace (h : L) := by
  dsimp [abelianQExteriorHom]; rw [← qExteriorMk_qBrace, qExteriorLiftOfQTensor_qExteriorMk,
    abelianQTensorHom_qBrace _ _ _ hq']

private lemma fin2_01 : (0 : Fin 2) ≠ 1 := by decide
private lemma fin2_10 : (1 : Fin 2) ≠ 0 := by decide
private lemma update0 {M : Type*} (x y z : M) :
    Function.update ![x, y] 0 z = ![z, y] := by ext i; fin_cases i <;> rfl
private lemma update1 {M : Type*} (x y z : M) :
    Function.update ![x, y] 1 z = ![x, z] := by ext i; fin_cases i <;> rfl
private lemma ιMulti_diag_zero (S M : Type*) [CommRing S] [AddCommGroup M] [Module S M] (x : M) :
    exteriorPower.ιMulti S 2 ![x, x] = 0 :=
  (exteriorPower.ιMulti S 2).map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl fin2_01

private noncomputable def ιMultiBilin (S M : Type*) [CommRing S] [AddCommGroup M] [Module S M] :
    M →ₗ[S] M →ₗ[S] (⋀[S]^2 M) :=
  LinearMap.mk₂ S (fun x y ↦ exteriorPower.ιMulti S 2 ![x, y])
    (fun x₁ x₂ y ↦ by
      rw [← update0 x₁ y (x₁ + x₂), AlternatingMap.map_update_add, update0, update0])
    (fun r x y ↦ by rw [← update0 x y (r • x), AlternatingMap.map_update_smul, update0])
    (fun x y₁ y₂ ↦ by
      rw [← update1 x y₁ (y₁ + y₂), AlternatingMap.map_update_add, update1, update1])
    (fun r x y ↦ by rw [← update1 x y (r • y), AlternatingMap.map_update_smul, update1])

end AbelianLifts

private noncomputable def wedgeTopAlt (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL)
    [LieRing L] [LieAlgebra R L] : L [⋀^Fin 2]→ₗ[R] QExterior R q L ⊤ where
  toFun v := wedge q (⟨v 0, trivial⟩ : (⊤ : LieIdeal R L)) (v 1)
  map_update_add' v i x y := by
    fin_cases i <;> dsimp <;>
      simp only [Function.update_self, Function.update_of_ne fin2_01,
        Function.update_of_ne fin2_10]
    · exact wedge_add_left ⟨x, trivial⟩ ⟨y, trivial⟩ (v 1)
    · exact wedge_add_right ⟨v 0, trivial⟩ x y
  map_update_smul' v i r x := by
    fin_cases i <;> dsimp <;>
      simp only [Function.update_self, Function.update_of_ne fin2_01,
        Function.update_of_ne fin2_10]
    · exact wedge_smul_left r ⟨x, trivial⟩ (v 1)
    · exact wedge_smul_right r ⟨v 0, trivial⟩ x
  map_eq_zero_of_eq' v i j hij _ := by
    have hv : v 0 = v 1 := by fin_cases i <;> fin_cases j <;> simp_all
    change wedge q (⟨v 0, trivial⟩ : (⊤ : LieIdeal R L)) (v 1) = 0
    rw [hv]; exact wedge_self_eq_zero ⟨v 1, trivial⟩

section AbelianZero

variable (R : Type uR) [CommRing R] (L : Type uL) [LieRing L] [LieAlgebra R L] [IsLieAbelian L]

private noncomputable def qTensorZeroFwd : QTensor R 0 L ⊤ →ₗ⁅R⁆ AbelianLie (L ⊗[R] L) :=
  abelianQTensorHom (q := 0)
    (LinearMap.mk₂ R (fun g₁ g₂ ↦ ⟨g₁ ⊗ₜ[R] g₂⟩)
      (fun _ _ _ ↦ AbelianLie.ext (TensorProduct.add_tmul _ _ _))
      (fun _ _ _ ↦ AbelianLie.ext (TensorProduct.smul_tmul' _ _ _).symm)
      (fun _ _ _ ↦ AbelianLie.ext (TensorProduct.tmul_add _ _ _))
      (fun _ _ _ ↦ AbelianLie.ext (TensorProduct.tmul_smul _ _ _)))
    0 (fun hq ↦ absurd hq (Nat.lt_irrefl 0))

private lemma qTensorZeroFwd_tm (h : (⊤ : LieIdeal R L)) (g : L) :
    qTensorZeroFwd R L (tm 0 h g) = ⟨(h : L) ⊗ₜ[R] g⟩ := by
  dsimp [qTensorZeroFwd]; rw [abelianQTensorHom_tm]; rfl

/-- At `q = 0`, for an abelian Lie algebra `L`, `QTensor R 0 L ⊤ ≃ₗ⁅R⁆ AbelianLie (L ⊗[R] L)`. -/
noncomputable def qTensorZeroAbelianEquiv : QTensor R 0 L ⊤ ≃ₗ⁅R⁆ AbelianLie (L ⊗[R] L) :=
  let _ : IsLieAbelian (QTensor R 0 L ⊤) := isLieAbelian_qTensor_of_isLieAbelian
  let fwd := qTensorZeroFwd R L
  let bwdLin : (L ⊗[R] L) →ₗ[R] QTensor R 0 L ⊤ := TensorProduct.lift <| LinearMap.mk₂ R
    (fun g₁ g₂ ↦ tm 0 (⟨g₁, trivial⟩ : (⊤ : LieIdeal R L)) g₂)
    (fun _ _ _ ↦ t2 ⟨_, trivial⟩ ⟨_, trivial⟩ _) (fun _ _ _ ↦ (t1a _ ⟨_, trivial⟩ _).symm)
    (fun _ _ _ ↦ t3 ⟨_, trivial⟩ _ _) (fun _ _ _ ↦ (t1b _ ⟨_, trivial⟩ _).symm)
  let bwd := abelianLieHom bwdLin
  { toLieHom := fwd, invFun := bwd
    left_inv := DFunLike.congr_fun <| QTensor.hom_ext (f₁ := bwd.comp fwd) (f₂ := LieHom.id)
      (fun h g ↦ by
        change bwd (qTensorZeroFwd R L (tm 0 h g)) = tm 0 h g; rw [qTensorZeroFwd_tm]
        change bwdLin ((h : L) ⊗ₜ[R] g) = tm 0 h g; simp [bwdLin])
      (fun hq ↦ absurd hq (Nat.lt_irrefl 0))
    right_inv := fun ⟨z⟩ ↦ AbelianLie.ext <| LinearMap.congr_fun
      (show ((AbelianLie.linearEquiv R (L ⊗[R] L)).symm.toLinearMap.comp fwd.toLinearMap).comp
          bwdLin = LinearMap.id from TensorProduct.ext' fun g₁ g₂ ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AbelianLie.linearEquiv_symm_apply,
          LieHom.coe_toLinearMap, LinearMap.id_apply]
        have hb : bwdLin (g₁ ⊗ₜ[R] g₂) = tm 0 ⟨g₁, trivial⟩ g₂ := by simp [bwdLin]
        rw [hb]; exact congrArg AbelianLie.val (qTensorZeroFwd_tm R L ⟨g₁, trivial⟩ g₂)) z }

@[simp, grind =] theorem qTensorZeroAbelianEquiv_tm (h : (⊤ : LieIdeal R L)) (g : L) :
    qTensorZeroAbelianEquiv R L (tm 0 h g) = ⟨(h : L) ⊗ₜ[R] g⟩ := qTensorZeroFwd_tm R L h g
@[simp, grind =] theorem qTensorZeroAbelianEquiv_symm_tmul (g₁ g₂ : L) :
    (qTensorZeroAbelianEquiv R L).symm ⟨g₁ ⊗ₜ[R] g₂⟩ = tm 0 ⟨g₁, trivial⟩ g₂ := by
  apply (qTensorZeroAbelianEquiv R L).injective; simp

private noncomputable def qExteriorZeroFwd : QExterior R 0 L ⊤ →ₗ⁅R⁆ AbelianLie (⋀[R]^2 L) :=
  abelianQExteriorHom (q := 0)
    (LinearMap.mk₂ R (fun g₁ g₂ ↦ ⟨ιMultiBilin R L g₁ g₂⟩)
      (fun _ _ _ ↦ AbelianLie.ext (by simp)) (fun _ _ _ ↦ AbelianLie.ext (by simp))
      (fun _ _ _ ↦ AbelianLie.ext (by simp)) (fun _ _ _ ↦ AbelianLie.ext (by simp)))
    0 (fun hq ↦ absurd hq (Nat.lt_irrefl 0)) (fun x ↦ AbelianLie.ext (ιMulti_diag_zero R L x))

private lemma qExteriorZeroFwd_wedge (h : (⊤ : LieIdeal R L)) (g : L) :
    qExteriorZeroFwd R L (wedge 0 h g) = ⟨exteriorPower.ιMulti R 2 ![(h : L), g]⟩ := by
  dsimp [qExteriorZeroFwd]; rw [abelianQExteriorHom_wedge]; rfl

/-- At `q = 0`, for an abelian Lie algebra `L`,
`QExterior R 0 L ⊤ ≃ₗ⁅R⁆ AbelianLie (⋀[R]^2 L)`. -/
noncomputable def qExteriorZeroAbelianEquiv : QExterior R 0 L ⊤ ≃ₗ⁅R⁆ AbelianLie (⋀[R]^2 L) :=
  let _ : IsLieAbelian (QExterior R 0 L ⊤) := isLieAbelian_qExterior_of_isLieAbelian
  let fwd := qExteriorZeroFwd R L
  let bwdLin : (⋀[R]^2 L) →ₗ[R] QExterior R 0 L ⊤ :=
    exteriorPower.alternatingMapLinearEquiv (wedgeTopAlt R 0 L)
  let bwd := abelianLieHom bwdLin
  { toLieHom := fwd, invFun := bwd
    left_inv := DFunLike.congr_fun <| QExterior.hom_ext (f₁ := bwd.comp fwd) (f₂ := LieHom.id)
      (fun h g ↦ by
        change bwd (qExteriorZeroFwd R L (wedge 0 h g)) = wedge 0 h g; rw [qExteriorZeroFwd_wedge]
        change bwdLin (exteriorPower.ιMulti R 2 ![(h : L), g]) = wedge 0 h g
        simp [bwdLin, wedgeTopAlt])
      (fun hq ↦ absurd hq (Nat.lt_irrefl 0))
    right_inv := fun ⟨z⟩ ↦ AbelianLie.ext <| LinearMap.congr_fun (by
      change ((AbelianLie.linearEquiv R (⋀[R]^2 L)).symm.toLinearMap.comp fwd.toLinearMap).comp
        bwdLin = LinearMap.id
      exact exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ by
        have hv : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
        simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
          LinearEquiv.coe_coe, AbelianLie.linearEquiv_symm_apply, LieHom.coe_toLinearMap,
          LinearMap.id_apply]
        have hb : bwdLin (exteriorPower.ιMulti R 2 v) = wedge 0 ⟨v 0, trivial⟩ (v 1) := by
          simp [bwdLin, wedgeTopAlt]
        rw [hb]; exact (congrArg AbelianLie.val
          (qExteriorZeroFwd_wedge R L ⟨v 0, trivial⟩ (v 1))).trans (by rw [hv])) z }

@[simp, grind =] theorem qExteriorZeroAbelianEquiv_wedge (h : (⊤ : LieIdeal R L)) (g : L) :
    qExteriorZeroAbelianEquiv R L (wedge 0 h g) = ⟨exteriorPower.ιMulti R 2 ![(h : L), g]⟩ :=
  qExteriorZeroFwd_wedge R L h g
@[simp, grind =] theorem qExteriorZeroAbelianEquiv_symm_ιMulti (g₁ g₂ : L) :
    (qExteriorZeroAbelianEquiv R L).symm ⟨exteriorPower.ιMulti R 2 ![g₁, g₂]⟩ =
      wedge 0 ⟨g₁, trivial⟩ g₂ := by
  apply (qExteriorZeroAbelianEquiv R L).injective; simp

end AbelianZero

section AbelianPos

variable {R : Type uR} [CommRing R] {q : ℕ} {L : Type uL} [LieRing L] [LieAlgebra R L]

private lemma q_smul_mk_quot_eq_zero (g : L) : q • ((q : R) • (⊤ : Submodule R L)).mkQ g = 0 := by
  rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← Nat.cast_smul_eq_nsmul R]
  exact Submodule.smul_mem_pointwise_smul g (q : R) ⊤ ⟨⟩

private lemma isScalarTower_exteriorPower_qring (M : Type*) [AddCommGroup M] [Module R M]
    [Module (QRing R q) M] [IsScalarTower R (QRing R q) M] :
    IsScalarTower R (QRing R q) (⋀[QRing R q]^2 M) :=
  IsScalarTower.mk fun r c x ↦ Subtype.ext <| smul_assoc r c (x : ExteriorAlgebra (QRing R q) M)

private noncomputable def descendModQTorsionBilin {N : Type*} [AddCommGroup N] [Module R N]
    (fR : L →ₗ[R] L →ₗ[R] Submodule.torsionBy R N (q : R)) :
    let S := (q : R) • (⊤ : Submodule R L)
    (L ⧸ S) →ₗ[QRing R q] (L ⧸ S) →ₗ[QRing R q] Submodule.torsionBy R N (q : R) :=
  let S : Submodule R L := (q : R) • (⊤ : Submodule R L); let M := L ⧸ S
  let T := Submodule.torsionBy R N (q : R)
  let f1 : L →ₗ[R] M →ₗ[R] T :=
    { toFun := fun g₁ ↦ S.liftQ (fR g₁) fun g₂ hg₂ ↦ by
        rcases (Submodule.mem_smul_pointwise_iff_exists g₂ (q : R) ⊤).mp hg₂ with ⟨m, -, rfl⟩
        rw [LinearMap.mem_ker, map_smul, Submodule.smul_torsionBy]
      map_add' := fun a b ↦ LinearMap.ext fun y ↦ by
        obtain ⟨g₂, rfl⟩ := S.mkQ_surjective y; exact LinearMap.congr_fun (fR.map_add a b) g₂
      map_smul' := fun r a ↦ LinearMap.ext fun y ↦ by
        obtain ⟨g₂, rfl⟩ := S.mkQ_surjective y; exact LinearMap.congr_fun (fR.map_smul r a) g₂ }
  let f2 : M →ₗ[R] M →ₗ[R] T := S.liftQ f1 fun g₁ hg₁ ↦ by
    rw [LinearMap.mem_ker]; refine LinearMap.ext fun y ↦ ?_
    rcases (Submodule.mem_smul_pointwise_iff_exists g₁ (q : R) ⊤).mp hg₁ with ⟨m, -, rfl⟩
    rw [map_smul, LinearMap.smul_apply, Submodule.smul_torsionBy]; simp
  { toFun := fun x ↦
      { toFun := fun y ↦ f2 x y, map_add' := fun y₁ y₂ ↦ (f2 x).map_add y₁ y₂
        map_smul' := fun c y ↦ by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
          simp only [RingHom.id_apply, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul, map_smul] }
    map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by rw [f2.map_add, LinearMap.add_apply]; rfl
    map_smul' := fun c x ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c; refine LinearMap.ext fun y ↦ ?_
      simp only [RingHom.id_apply, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
      exact LinearMap.congr_fun (f2.map_smul r x) y }

variable [IsLieAbelian L]

private noncomputable def qTensorAbelianBilin :
    let S := (q : R) • (⊤ : Submodule R L)
    (L ⧸ S) →ₗ[QRing R q] (L ⧸ S) →ₗ[QRing R q] Submodule.torsionBy R (QTensor R q L ⊤) (q : R) :=
  have hmem (g₁ g₂ : L) : tm q (⟨g₁, trivial⟩ : (⊤ : LieIdeal R L)) g₂ ∈
      Submodule.torsionBy R (QTensor R q L ⊤) (q : R) := by
    rw [Submodule.mem_torsionBy_iff, Nat.cast_smul_eq_nsmul]
    exact q_smul_tm_of_isLieAbelian ⟨g₁, trivial⟩ g₂
  descendModQTorsionBilin <| LinearMap.mk₂ R
    (fun g₁ g₂ ↦ ⟨tm q (⟨g₁, trivial⟩ : (⊤ : LieIdeal R L)) g₂, hmem g₁ g₂⟩)
    (fun _ _ _ ↦ Subtype.ext (t2 ⟨_, trivial⟩ ⟨_, trivial⟩ _))
    (fun _ _ _ ↦ Subtype.ext (t1a _ ⟨_, trivial⟩ _).symm)
    (fun _ _ _ ↦ Subtype.ext (t3 ⟨_, trivial⟩ _ _))
    (fun _ _ _ ↦ Subtype.ext (t1b _ ⟨_, trivial⟩ _).symm)

private lemma qTensorAbelianBilin_mkQ (g₁ g₂ : L) :
    (qTensorAbelianBilin (R := R) (q := q) (L := L) (((q : R) • (⊤ : Submodule R L)).mkQ g₁)
      (((q : R) • (⊤ : Submodule R L)).mkQ g₂) : QTensor R q L ⊤) = tm q ⟨g₁, trivial⟩ g₂ := rfl

private noncomputable def qTensorAbelianFtm :
    let S := (q : R) • (⊤ : Submodule R L)
    L →ₗ[R] L →ₗ[R] L × AbelianLie ((L ⧸ S) ⊗[QRing R q] (L ⧸ S)) :=
  let S : Submodule R L := (q : R) • (⊤ : Submodule R L)
  LinearMap.mk₂ R (fun g₁ g₂ ↦ (0, ⟨S.mkQ g₁ ⊗ₜ[QRing R q] S.mkQ g₂⟩))
    (fun _ _ _ ↦ Prod.ext (zero_add 0).symm (AbelianLie.ext (by simp [TensorProduct.add_tmul])))
    (fun r _ _ ↦ Prod.ext (smul_zero r).symm (AbelianLie.ext (by simp [TensorProduct.smul_tmul'])))
    (fun _ _ _ ↦ Prod.ext (zero_add 0).symm (AbelianLie.ext (by simp [TensorProduct.tmul_add])))
    (fun r g₁ g₂ ↦ Prod.ext (smul_zero r).symm (AbelianLie.ext <| by
      change S.mkQ g₁ ⊗ₜ[QRing R q] S.mkQ (r • g₂) = r • (S.mkQ g₁ ⊗ₜ[QRing R q] S.mkQ g₂)
      rw [map_smul, ← algebraMap_smul (QRing R q) r, TensorProduct.tmul_smul, algebraMap_smul]))

private noncomputable def qTensorAbelianFwd :
    let S := (q : R) • (⊤ : Submodule R L)
    QTensor R q L ⊤ →ₗ⁅R⁆ L × AbelianLie ((L ⧸ S) ⊗[QRing R q] (L ⧸ S)) :=
  let S : Submodule R L := (q : R) • (⊤ : Submodule R L); let M := L ⧸ S
  abelianQTensorHom (q := q) (qTensorAbelianFtm (R := R) (q := q) (L := L))
    (LinearMap.inl R L (AbelianLie (M ⊗[QRing R q] M)))
    fun _ x y ↦ Prod.ext (smul_zero q) (AbelianLie.ext <| by
      change q • (S.mkQ x ⊗ₜ[QRing R q] S.mkQ y) = 0
      rw [TensorProduct.smul_tmul', q_smul_mk_quot_eq_zero, TensorProduct.zero_tmul])

private lemma qTensorAbelianFwd_tm (h : (⊤ : LieIdeal R L)) (g : L) :
    qTensorAbelianFwd (tm q h g) =
      (0, ⟨Submodule.Quotient.mk (h : L) ⊗ₜ[QRing R q] Submodule.Quotient.mk g⟩) := by
  unfold qTensorAbelianFwd; rw [abelianQTensorHom_tm]; rfl
private lemma qTensorAbelianFwd_qBrace (hq : 0 < q) (h : (⊤ : LieIdeal R L)) :
    qTensorAbelianFwd (qBrace q h) = ((h : L), 0) := by
  unfold qTensorAbelianFwd; rw [abelianQTensorHom_qBrace _ _ _ hq]; rfl

/-- Sharp `abelian1` tensor splitting for `0 < q`:
`QTensor R q L ⊤ ≃ₗ⁅R⁆ L × AbelianLie (M ⊗[QRing R q] M)` for
`M = L ⧸ ((q : R) • (⊤ : Submodule R L))`. -/
noncomputable def qTensorAbelianEquiv (hq : 0 < q) :
    QTensor R q L ⊤ ≃ₗ⁅R⁆
      L × AbelianLie ((L ⧸ ((q : R) • (⊤ : Submodule R L))) ⊗[QRing R q]
        (L ⧸ ((q : R) • (⊤ : Submodule R L)))) :=
  let _ : IsLieAbelian (QTensor R q L ⊤) := isLieAbelian_qTensor_of_isLieAbelian
  let S : Submodule R L := (q : R) • (⊤ : Submodule R L); let M := L ⧸ S
  let fwd := qTensorAbelianFwd (R := R) (q := q) (L := L)
  let bwd1 : L →ₗ⁅R⁆ QTensor R q L ⊤ :=
    { toFun := fun g ↦ qBrace q ⟨g, trivial⟩
      map_add' := fun _ _ ↦ qBrace_add ⟨_, trivial⟩ ⟨_, trivial⟩
      map_smul' := fun r _ ↦ qBrace_smul r ⟨_, trivial⟩
      map_lie' := by
        simp [trivial_lie_zero, show (⟨0, trivial⟩ : (⊤ : LieIdeal R L)) = 0 from rfl] }
  let T := Submodule.torsionBy R (QTensor R q L ⊤) (q : R)
  let bwd2 := abelianLieHom (T.subtype.comp ((TensorProduct.lift
    (qTensorAbelianBilin (R := R) (q := q) (L := L))).restrictScalars R))
  let bwd : L × AbelianLie (M ⊗[QRing R q] M) →ₗ⁅R⁆ QTensor R q L ⊤ :=
    { toLinearMap := bwd1.toLinearMap.comp (LinearMap.fst R L _) +
        bwd2.toLinearMap.comp (LinearMap.snd R L _)
      map_lie' := by simp [trivial_lie_zero] }
  have hbwd2 (g₁ g₂ : L) : bwd2 ⟨S.mkQ g₁ ⊗ₜ[QRing R q] S.mkQ g₂⟩ = tm q ⟨g₁, trivial⟩ g₂ := by
    change ((TensorProduct.lift (qTensorAbelianBilin (R := R) (q := q) (L := L))
      (S.mkQ g₁ ⊗ₜ[QRing R q] S.mkQ g₂) : T) : QTensor R q L ⊤) = _
    rw [TensorProduct.lift.tmul, qTensorAbelianBilin_mkQ]
  { toLieHom := fwd, invFun := bwd
    left_inv := DFunLike.congr_fun <| QTensor.hom_ext (f₁ := bwd.comp fwd) (f₂ := LieHom.id)
      (fun h g ↦ by
        change bwd (qTensorAbelianFwd (tm q h g)) = tm q h g; rw [qTensorAbelianFwd_tm]
        change bwd1 0 + bwd2 ⟨S.mkQ (h : L) ⊗ₜ[QRing R q] S.mkQ g⟩ = tm q h g
        rw [map_zero, zero_add, hbwd2])
      (fun hq' h ↦ by
        change bwd (qTensorAbelianFwd (qBrace q h)) = qBrace q h
        rw [qTensorAbelianFwd_qBrace hq']
        change bwd1 (h : L) + bwd2 0 = qBrace q h; rw [map_zero, add_zero]; rfl)
    right_inv := fun ⟨g, ⟨w⟩⟩ ↦ by
      have hfb2 : ∀ u : M ⊗[QRing R q] M, fwd (bwd2 ⟨u⟩) = (0, ⟨u⟩) := fun u ↦ by
        induction u using TensorProduct.inductionOn with
        | tmul m₁ m₂ =>
          obtain ⟨g₁, rfl⟩ := S.mkQ_surjective m₁; obtain ⟨g₂, rfl⟩ := S.mkQ_surjective m₂
          rw [hbwd2]; exact qTensorAbelianFwd_tm ⟨g₁, trivial⟩ g₂
        | add u₁ u₂ h₁ h₂ =>
          rw [show (⟨u₁ + u₂⟩ : AbelianLie (M ⊗[QRing R q] M)) = ⟨u₁⟩ + ⟨u₂⟩ from rfl,
            map_add, map_add, h₁, h₂]; ext <;> simp
      change fwd (bwd1 g + bwd2 ⟨w⟩) = (g, ⟨w⟩)
      rw [map_add, show fwd (bwd1 g) = (g, 0) from qTensorAbelianFwd_qBrace hq ⟨g, trivial⟩, hfb2]
      exact Prod.ext (add_zero g) (AbelianLie.ext (zero_add w)) }

@[simp, grind =] theorem qTensorAbelianEquiv_tm (hq : 0 < q) (h : (⊤ : LieIdeal R L)) (g : L) :
    qTensorAbelianEquiv hq (tm q h g) =
      (0, ⟨Submodule.Quotient.mk (h : L) ⊗ₜ[QRing R q] Submodule.Quotient.mk g⟩) :=
  qTensorAbelianFwd_tm h g
@[simp, grind =] theorem qTensorAbelianEquiv_qBrace (hq : 0 < q) (h : (⊤ : LieIdeal R L)) :
    qTensorAbelianEquiv hq (qBrace q h) = ((h : L), 0) := qTensorAbelianFwd_qBrace hq h
@[simp, grind =] theorem qTensorAbelianEquiv_symm_fst (hq : 0 < q) (g : L) :
    (qTensorAbelianEquiv (R := R) (L := L) hq).symm (g, 0) = qBrace q ⟨g, trivial⟩ := by
  apply (qTensorAbelianEquiv hq).injective; simp
@[simp, grind =] theorem qTensorAbelianEquiv_symm_snd_tmul (hq : 0 < q) (g₁ g₂ : L) :
    (qTensorAbelianEquiv (R := R) (L := L) hq).symm
        (0, ⟨Submodule.Quotient.mk g₁ ⊗ₜ[QRing R q] Submodule.Quotient.mk g₂⟩) =
      tm q ⟨g₁, trivial⟩ g₂ := by
  apply (qTensorAbelianEquiv hq).injective; simp

private noncomputable def qExteriorAbelianAlt :
    let S := (q : R) • (⊤ : Submodule R L)
    (L ⧸ S) [⋀^Fin 2]→ₗ[QRing R q] Submodule.torsionBy R (QExterior R q L ⊤) (q : R) :=
  let S : Submodule R L := (q : R) • (⊤ : Submodule R L)
  have hmem (g₁ g₂ : L) : wedge q (⟨g₁, trivial⟩ : (⊤ : LieIdeal R L)) g₂ ∈
      Submodule.torsionBy R (QExterior R q L ⊤) (q : R) := by
    rw [Submodule.mem_torsionBy_iff, Nat.cast_smul_eq_nsmul, ← qBraceExt_lie,
      show (⟨⁅g₁, g₂⁆, lie_mem_left R L ⊤ _ _ trivial⟩ : (⊤ : LieIdeal R L)) = 0 from
        Subtype.ext (trivial_lie_zero _ _ _ _), qBraceExt_zero]
  let b := descendModQTorsionBilin <|
    LinearMap.mk₂ R (fun g₁ g₂ ↦ ⟨wedge q (⟨g₁, trivial⟩ : (⊤ : LieIdeal R L)) g₂, hmem g₁ g₂⟩)
      (fun _ _ _ ↦ Subtype.ext (wedge_add_left (q := q) ⟨_, trivial⟩ ⟨_, trivial⟩ _))
      (fun r g₁ g₂ ↦ Subtype.ext <| by
        change wedge q (r • (⟨g₁, trivial⟩ : (⊤ : LieIdeal R L))) g₂ = r • wedge q ⟨g₁, trivial⟩ g₂
        exact wedge_smul_left r ⟨g₁, trivial⟩ g₂)
      (fun _ _ _ ↦ Subtype.ext (wedge_add_right (q := q) ⟨_, trivial⟩ _ _))
      (fun r g₁ g₂ ↦ Subtype.ext (wedge_smul_right (q := q) r ⟨g₁, trivial⟩ g₂))
  { toFun := fun v ↦ b (v 0) (v 1), map_update_add' := fun v i x y ↦ by fin_cases i <;> simp
    map_update_smul' := fun v i c x ↦ by fin_cases i <;> simp
    map_eq_zero_of_eq' := fun v i j hij _ ↦ by
      have hv : v 0 = v 1 := by fin_cases i <;> fin_cases j <;> simp_all
      change b (v 0) (v 1) = 0; obtain ⟨g, hg⟩ := S.mkQ_surjective (v 1); rw [hv, ← hg]
      exact Subtype.ext (wedge_self_eq_zero (⟨g, trivial⟩ : (⊤ : LieIdeal R L))) }

private lemma qExteriorAbelianAlt_mkQ (g₁ g₂ : L) :
    (qExteriorAbelianAlt (R := R) (q := q) (L := L) ![((q : R) • (⊤ : Submodule R L)).mkQ g₁,
      ((q : R) • (⊤ : Submodule R L)).mkQ g₂] : QExterior R q L ⊤) =
      wedge q ⟨g₁, trivial⟩ g₂ := by dsimp [qExteriorAbelianAlt, descendModQTorsionBilin]; rfl

private noncomputable def qExteriorAbelianFw :
    let S := (q : R) • (⊤ : Submodule R L)
    L →ₗ[R] L →ₗ[R] L × AbelianLie (⋀[QRing R q]^2 (L ⧸ S)) :=
  let S : Submodule R L := (q : R) • (⊤ : Submodule R L); let M := L ⧸ S
  let _ : IsScalarTower R (QRing R q) (⋀[QRing R q]^2 M) := isScalarTower_exteriorPower_qring M
  LinearMap.mk₂ R (fun g₁ g₂ ↦ (0, ⟨ιMultiBilin (QRing R q) M (S.mkQ g₁) (S.mkQ g₂)⟩))
    (fun _ _ _ ↦ Prod.ext (zero_add 0).symm (AbelianLie.ext (by simp)))
    (fun r g₁ g₂ ↦ Prod.ext (smul_zero r).symm (AbelianLie.ext <| by
      change ιMultiBilin (QRing R q) M (S.mkQ (r • g₁)) (S.mkQ g₂) =
        r • ιMultiBilin (QRing R q) M (S.mkQ g₁) (S.mkQ g₂)
      rw [map_smul, ← algebraMap_smul (QRing R q) r, LinearMap.map_smul, LinearMap.smul_apply,
        algebraMap_smul]))
    (fun _ _ _ ↦ Prod.ext (zero_add 0).symm (AbelianLie.ext (by simp)))
    (fun r g₁ g₂ ↦ Prod.ext (smul_zero r).symm (AbelianLie.ext <| by
      change ιMultiBilin (QRing R q) M (S.mkQ g₁) (S.mkQ (r • g₂)) =
        r • ιMultiBilin (QRing R q) M (S.mkQ g₁) (S.mkQ g₂)
      rw [map_smul, ← algebraMap_smul (QRing R q) r, LinearMap.map_smul, algebraMap_smul]))

private noncomputable def qExteriorAbelianFwd :
    let S := (q : R) • (⊤ : Submodule R L)
    QExterior R q L ⊤ →ₗ⁅R⁆ L × AbelianLie (⋀[QRing R q]^2 (L ⧸ S)) :=
  let S : Submodule R L := (q : R) • (⊤ : Submodule R L); let M := L ⧸ S
  let _ : IsScalarTower R (QRing R q) (⋀[QRing R q]^2 M) := isScalarTower_exteriorPower_qring M
  abelianQExteriorHom (q := q) (qExteriorAbelianFw (R := R) (q := q) (L := L))
    (LinearMap.inl R L (AbelianLie (⋀[QRing R q]^2 M)))
    (fun _ x y ↦ Prod.ext (smul_zero q) (AbelianLie.ext <| by
      change q • ιMultiBilin (QRing R q) M (S.mkQ x) (S.mkQ y) = 0
      rw [← map_nsmul, q_smul_mk_quot_eq_zero, map_zero]))
    (fun x ↦ Prod.ext rfl (AbelianLie.ext (ιMulti_diag_zero (QRing R q) M (S.mkQ x))))

private lemma qExteriorAbelianFwd_wedge (h : (⊤ : LieIdeal R L)) (g : L) :
    qExteriorAbelianFwd (wedge q h g) = (0, ⟨exteriorPower.ιMulti (QRing R q) 2
      ![Submodule.Quotient.mk (h : L), Submodule.Quotient.mk g]⟩) := by
  unfold qExteriorAbelianFwd; rw [abelianQExteriorHom_wedge]; rfl
private lemma qExteriorAbelianFwd_qBraceExt (hq : 0 < q) (h : (⊤ : LieIdeal R L)) :
    qExteriorAbelianFwd (qBraceExt q h) = ((h : L), 0) := by
  unfold qExteriorAbelianFwd; rw [abelianQExteriorHom_qBraceExt _ _ _ _ hq]; rfl

/-- Sharp `abelian1` exterior splitting for `0 < q`:
`QExterior R q L ⊤ ≃ₗ⁅R⁆ L × AbelianLie (⋀[QRing R q]^2 M)` for
`M = L ⧸ ((q : R) • (⊤ : Submodule R L))`. -/
noncomputable def qExteriorAbelianEquiv (hq : 0 < q) :
    QExterior R q L ⊤ ≃ₗ⁅R⁆
      L × AbelianLie (⋀[QRing R q]^2 (L ⧸ ((q : R) • (⊤ : Submodule R L)))) :=
  let _ : IsLieAbelian (QExterior R q L ⊤) := isLieAbelian_qExterior_of_isLieAbelian
  let S : Submodule R L := (q : R) • (⊤ : Submodule R L); let M := L ⧸ S
  let _ : IsScalarTower R (QRing R q) (⋀[QRing R q]^2 M) := isScalarTower_exteriorPower_qring M
  let fwd := qExteriorAbelianFwd (R := R) (q := q) (L := L)
  let bwd1 : L →ₗ⁅R⁆ QExterior R q L ⊤ :=
    { toFun := fun g ↦ qBraceExt q ⟨g, trivial⟩
      map_add' := fun _ _ ↦ qBraceExt_add ⟨_, trivial⟩ ⟨_, trivial⟩
      map_smul' := fun r _ ↦ qBraceExt_smul r ⟨_, trivial⟩
      map_lie' := by
        simp [trivial_lie_zero, show (⟨0, trivial⟩ : (⊤ : LieIdeal R L)) = 0 from rfl] }
  let T := Submodule.torsionBy R (QExterior R q L ⊤) (q : R)
  let bwd2 : AbelianLie (⋀[QRing R q]^2 M) →ₗ⁅R⁆ QExterior R q L ⊤ :=
    { toLinearMap := (T.subtype.comp ((exteriorPower.alternatingMapLinearEquiv
        (qExteriorAbelianAlt (R := R) (q := q) (L := L))).restrictScalars R)).comp
        (AbelianLie.linearEquiv R (⋀[QRing R q]^2 M)).symm.toLinearMap
      map_lie' := by simp [trivial_lie_zero] }
  let bwd : L × AbelianLie (⋀[QRing R q]^2 M) →ₗ⁅R⁆ QExterior R q L ⊤ :=
    { toLinearMap := bwd1.toLinearMap.comp (LinearMap.fst R L _) +
        bwd2.toLinearMap.comp (LinearMap.snd R L _)
      map_lie' := by simp [trivial_lie_zero] }
  have hbwd2 (g₁ g₂ : L) : bwd2 ⟨exteriorPower.ιMulti (QRing R q) 2 ![S.mkQ g₁, S.mkQ g₂]⟩ =
      wedge q ⟨g₁, trivial⟩ g₂ := by
    change ((exteriorPower.alternatingMapLinearEquiv
      (qExteriorAbelianAlt (R := R) (q := q) (L := L))
      (exteriorPower.ιMulti (QRing R q) 2 ![S.mkQ g₁, S.mkQ g₂]) : T) : QExterior R q L ⊤) = _
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, qExteriorAbelianAlt_mkQ]
  { toLieHom := fwd, invFun := bwd
    left_inv := DFunLike.congr_fun <| QExterior.hom_ext (f₁ := bwd.comp fwd) (f₂ := LieHom.id)
      (fun h g ↦ by
        change bwd (qExteriorAbelianFwd (wedge q h g)) = wedge q h g
        rw [qExteriorAbelianFwd_wedge]
        change bwd1 0 + bwd2 ⟨exteriorPower.ιMulti (QRing R q) 2 ![S.mkQ (h : L), S.mkQ g]⟩ = _
        rw [map_zero, zero_add, hbwd2])
      (fun hq' h ↦ by
        change bwd (qExteriorAbelianFwd (qBraceExt q h)) = qBraceExt q h
        rw [qExteriorAbelianFwd_qBraceExt hq']
        change bwd1 (h : L) + bwd2 0 = qBraceExt q h; rw [map_zero, add_zero]; rfl)
    right_inv := fun ⟨g, ⟨w⟩⟩ ↦ by
      have hw : w ∈ Submodule.span (QRing R q) (Set.range (exteriorPower.ιMulti (QRing R q) 2)) :=
        exteriorPower.ιMulti_span (QRing R q) 2 M ▸ Submodule.mem_top
      have hfb2 : fwd (bwd2 ⟨w⟩) = (0, ⟨w⟩) := by
        induction hw using Submodule.span_induction with
        | mem _ hv =>
          obtain ⟨v, rfl⟩ := hv; obtain ⟨g₁, hg₁⟩ := S.mkQ_surjective (v 0)
          obtain ⟨g₂, hg₂⟩ := S.mkQ_surjective (v 1)
          have hv' : ![S.mkQ g₁, S.mkQ g₂] = v := by ext i; fin_cases i <;> [exact hg₁; exact hg₂]
          rw [← hv', hbwd2]; exact qExteriorAbelianFwd_wedge ⟨g₁, trivial⟩ g₂
        | zero => change fwd (bwd2 0) = (0, ⟨0⟩); rw [map_zero, map_zero]; rfl
        | add u v _ _ hu hv =>
          rw [show (⟨u + v⟩ : AbelianLie (⋀[QRing R q]^2 M)) = ⟨u⟩ + ⟨v⟩ from rfl,
            map_add, map_add, hu, hv]; ext <;> simp
        | smul c u _ hu =>
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
          have hsm : (⟨(Ideal.Quotient.mk (Ideal.span {(q : R)}) r : QRing R q) • u⟩ :
              AbelianLie (⋀[QRing R q]^2 M)) = r • ⟨u⟩ :=
            AbelianLie.ext (by rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul]; rfl)
          rw [hsm, map_smul, map_smul, hu]; ext <;> simp
      change fwd (bwd1 g + bwd2 ⟨w⟩) = (g, ⟨w⟩)
      rw [map_add, show fwd (bwd1 g) = (g, 0) from qExteriorAbelianFwd_qBraceExt hq ⟨g, trivial⟩,
        hfb2]
      exact Prod.ext (add_zero g) (AbelianLie.ext (zero_add w)) }

@[simp, grind =] theorem qExteriorAbelianEquiv_wedge (hq : 0 < q) (h : (⊤ : LieIdeal R L))
    (g : L) : qExteriorAbelianEquiv hq (wedge q h g) = (0, ⟨exteriorPower.ιMulti (QRing R q) 2
      ![Submodule.Quotient.mk (h : L), Submodule.Quotient.mk g]⟩) :=
  qExteriorAbelianFwd_wedge h g
@[simp, grind =] theorem qExteriorAbelianEquiv_qBraceExt (hq : 0 < q) (h : (⊤ : LieIdeal R L)) :
    qExteriorAbelianEquiv hq (qBraceExt q h) = ((h : L), 0) := qExteriorAbelianFwd_qBraceExt hq h
@[simp, grind =] theorem qExteriorAbelianEquiv_symm_fst (hq : 0 < q) (g : L) :
    (qExteriorAbelianEquiv (R := R) (L := L) hq).symm (g, 0) = qBraceExt q ⟨g, trivial⟩ := by
  apply (qExteriorAbelianEquiv hq).injective; simp
@[simp, grind =] theorem qExteriorAbelianEquiv_symm_snd_ιMulti (hq : 0 < q) (g₁ g₂ : L) :
    (qExteriorAbelianEquiv (R := R) (L := L) hq).symm (0, ⟨exteriorPower.ιMulti (QRing R q) 2
      ![Submodule.Quotient.mk g₁, Submodule.Quotient.mk g₂]⟩) = wedge q ⟨g₁, trivial⟩ g₂ := by
  apply (qExteriorAbelianEquiv hq).injective; simp

end AbelianPos

section AbelianZeroDisproofs

/-- Counterexample refuting literal `q = 0` exterior splitting of `abelian1` at `R = ℤ`,
`L = AbelianLie ℤ`. -/
theorem not_nonempty_qExterior_zero_equiv_abelian1_int :
    ¬ Nonempty (QExterior ℤ 0 (AbelianLie ℤ) ⊤ ≃ₗ[ℤ]
      AbelianLie ℤ ×
        (⋀[QRing ℤ 0]^2 (AbelianLie ℤ ⧸ ((0 : ℤ) • (⊤ : Submodule ℤ (AbelianLie ℤ)))))) := by
  rintro ⟨e⟩
  have hspan : Submodule.span ℤ (Set.range (fun _ : Unit ↦ (⟨1⟩ : AbelianLie ℤ))) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨n⟩ _
    rw [show (⟨n⟩ : AbelianLie ℤ) = n • (⟨1⟩ : AbelianLie ℤ) from AbelianLie.ext (by simp)]
    exact Submodule.smul_mem _ n (Submodule.subset_span ⟨(), rfl⟩)
  have hsubExt : Subsingleton (⋀[ℤ]^2 (AbelianLie ℤ)) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt (R := ℤ) (M := AbelianLie ℤ)
      (fun _ ↦ ⟨1⟩) hspan 2 (by simp)
  have hsubQ : Subsingleton (QExterior ℤ 0 (AbelianLie ℤ) ⊤) :=
    (qExteriorZeroAbelianEquiv ℤ (AbelianLie ℤ)).toLinearEquiv.toEquiv.subsingleton_congr.mpr
      ((AbelianLie.equiv (⋀[ℤ]^2 (AbelianLie ℤ))).subsingleton_congr.mp hsubExt)
  exact one_ne_zero (congrArg (fun p : AbelianLie ℤ × (⋀[QRing ℤ 0]^2 (AbelianLie ℤ ⧸
    ((0 : ℤ) • (⊤ : Submodule ℤ (AbelianLie ℤ))))) ↦ p.1.val)
    (@Subsingleton.elim _ (e.toEquiv.subsingleton_congr.mp hsubQ) (⟨1⟩, 0) (0, 0)))

/-- Counterexample refuting literal `q = 0` Lie-algebra exterior splitting of `abelian1` at
`R = ℤ`, `L = AbelianLie ℤ`. -/
theorem not_nonempty_qExterior_zero_lieEquiv_abelian1_int :
    ¬ Nonempty (QExterior ℤ 0 (AbelianLie ℤ) ⊤ ≃ₗ⁅ℤ⁆
      AbelianLie ℤ × AbelianLie
        (⋀[QRing ℤ 0]^2 (AbelianLie ℤ ⧸ ((0 : ℤ) • (⊤ : Submodule ℤ (AbelianLie ℤ)))))) := by
  rintro ⟨e⟩
  exact not_nonempty_qExterior_zero_equiv_abelian1_int
    ⟨e.toLinearEquiv.trans ((LinearEquiv.refl ℤ _).prodCongr (AbelianLie.linearEquiv ℤ _).symm)⟩

/-- Counterexample refuting literal `q = 0` tensor splitting of `abelian1` at `R = ℤ`,
`L = AbelianLie ℤ`. -/
theorem not_nonempty_qTensor_zero_equiv_abelian1_int :
    ¬ Nonempty (QTensor ℤ 0 (AbelianLie ℤ) ⊤ ≃ₗ[ℤ]
      AbelianLie ℤ ×
        ((AbelianLie ℤ ⧸ ((0 : ℤ) • (⊤ : Submodule ℤ (AbelianLie ℤ)))) ⊗[QRing ℤ 0]
          (AbelianLie ℤ ⧸ ((0 : ℤ) • (⊤ : Submodule ℤ (AbelianLie ℤ)))))) := by
  rintro ⟨e⟩
  let L := AbelianLie ℤ; let S : Submodule ℤ L := (0 : ℤ) • (⊤ : Submodule ℤ L); let M := L ⧸ S
  let g₀ : QTensor ℤ 0 L ⊤ := tm 0 ⟨⟨1⟩, trivial⟩ ⟨1⟩
  have hcyc : ∀ x : QTensor ℤ 0 L ⊤, ∃ n : ℤ, x = n • g₀ := fun x ↦ by
    induction x using QTensor.induction_on with
    | tm_mem h g =>
      rcases h with ⟨⟨a⟩, ha⟩; rcases g with ⟨b⟩; refine ⟨a * b, ?_⟩
      rw [show (⟨⟨a⟩, ha⟩ : (⊤ : LieIdeal ℤ L)) = a • ⟨⟨1⟩, trivial⟩ from
          Subtype.ext (AbelianLie.ext (by change a = a • (1 : ℤ); simp)),
        show (⟨b⟩ : L) = b • ⟨1⟩ from AbelianLie.ext (by change b = b • (1 : ℤ); simp),
        ← t1a, ← t1b, smul_smul, mul_comm]
    | qBrace_mem _ => exact ⟨0, by simp⟩
    | zero_mem => exact ⟨0, by simp⟩
    | add_mem _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, (add_smul a b g₀).symm⟩
    | smul_mem r _ hx => obtain ⟨a, rfl⟩ := hx; exact ⟨r * a, (mul_smul r a g₀).symm⟩
  let u₁ : L × (M ⊗[QRing ℤ 0] M) := (⟨1⟩, 0)
  let u₂ : L × (M ⊗[QRing ℤ 0] M) := (0, S.mkQ ⟨1⟩ ⊗ₜ[QRing ℤ 0] S.mkQ ⟨1⟩)
  obtain ⟨n₁, hn₁⟩ := hcyc (e.symm u₁); obtain ⟨n₂, hn₂⟩ := hcyc (e.symm u₂)
  have hrel : n₂ • u₁ = n₁ • u₂ := by
    calc n₂ • u₁ = n₂ • e (e.symm u₁) := by simp
      _ = e (n₁ • (n₂ • g₀)) := by rw [← map_smul, hn₁, smul_comm]
      _ = n₁ • u₂ := by rw [map_smul, ← hn₂, e.apply_symm_apply]
  have hn₂0 : n₂ = 0 := by
    have h1 : n₂ • (1 : ℤ) = n₁ • (0 : ℤ) := congrArg (fun p ↦ p.1.val) hrel; simpa using h1
  have hu₂0 : S.mkQ ⟨1⟩ ⊗ₜ[QRing ℤ 0] S.mkQ ⟨1⟩ = 0 := by
    have heu₂ : e.symm u₂ = 0 := by rw [hn₂, hn₂0, zero_smul]
    exact (congrArg Prod.snd (e.symm_apply_eq.mp heu₂)).trans (by simp)
  let _ : Algebra (QRing ℤ 0) ℤ := (qRingZeroEquiv ℤ).toRingHom.toAlgebra
  let φZ := (AbelianLie.linearEquiv ℤ ℤ).symm.toLinearMap.comp
    (S.quotEquivOfEqBot (by simp [S])).toLinearMap
  let φ : M →ₗ[QRing ℤ 0] ℤ :=
    { toFun := φZ, map_add' := φZ.map_add
      map_smul' := fun c m ↦ by
        obtain ⟨n, rfl⟩ := Ideal.Quotient.mk_surjective c
        rw [RingHom.id_apply, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul,
          Algebra.smul_def, RingHom.algebraMap_toAlgebra]
        change φZ (n • m) = qRingZeroEquiv ℤ (algebraMap ℤ (QRing ℤ 0) n) * φZ m
        rw [qRingZeroEquiv_algebraMap, φZ.map_smul, zsmul_eq_mul, Int.cast_id] }
  have h10 := congrArg (TensorProduct.lift ((LinearMap.mul (QRing ℤ 0) ℤ).compl₁₂ φ φ)) hu₂0
  rw [TensorProduct.lift.tmul, map_zero] at h10
  change φZ (S.mkQ ⟨1⟩) * φZ (S.mkQ ⟨1⟩) = 0 at h10
  dsimp [φZ] at h10; exact one_ne_zero h10

/-- Counterexample refuting literal `q = 0` Lie-algebra tensor splitting of `abelian1` at
`R = ℤ`, `L = AbelianLie ℤ`. -/
theorem not_nonempty_qTensor_zero_lieEquiv_abelian1_int :
    ¬ Nonempty (QTensor ℤ 0 (AbelianLie ℤ) ⊤ ≃ₗ⁅ℤ⁆
      AbelianLie ℤ × AbelianLie
        ((AbelianLie ℤ ⧸ ((0 : ℤ) • (⊤ : Submodule ℤ (AbelianLie ℤ)))) ⊗[QRing ℤ 0]
          (AbelianLie ℤ ⧸ ((0 : ℤ) • (⊤ : Submodule ℤ (AbelianLie ℤ)))))) := by
  rintro ⟨e⟩
  exact not_nonempty_qTensor_zero_equiv_abelian1_int
    ⟨e.toLinearEquiv.trans ((LinearEquiv.refl ℤ _).prodCongr (AbelianLie.linearEquiv ℤ _).symm)⟩

end AbelianZeroDisproofs

end Abelian1

/-! ### 3. Divided-square exact sequence (`Theorem theorem1`) -/

section Theorem1

section QTensorDiagHelpers

variable {R : Type uR} [CommRing R] {q : ℕ} {L : Type uL} [LieRing L] [LieAlgebra R L]

private lemma tm_top_neg_lie (x y z : L) :
    tm (R := R) q (⟨⁅x, y⁆, trivial⟩ : (⊤ : LieIdeal R L)) z =
      -tm q (⟨⁅y, x⁆, trivial⟩ : (⊤ : LieIdeal R L)) z := by
  rw [show (⟨⁅x, y⁆, trivial⟩ : (⊤ : LieIdeal R L)) = -⟨⁅y, x⁆, trivial⟩ from
    Subtype.ext (lie_skew x y).symm, tm_neg_left]

private lemma tm_lie_add_eq_zero (a b g : L) :
    tm (R := R) q (⟨⁅a, b⁆, trivial⟩ : (⊤ : LieIdeal R L)) g +
      tm (R := R) q (⟨g, trivial⟩ : (⊤ : LieIdeal R L)) ⁅a, b⁆ = 0 := by
  have ht4 : tm (R := R) q (⟨⁅a, b⁆, trivial⟩ : (⊤ : LieIdeal R L)) g =
      tm q ⟨a, trivial⟩ ⁅b, g⁆ - tm q ⟨b, trivial⟩ ⁅a, g⁆ := t4 ⟨a, trivial⟩ ⟨b, trivial⟩ g
  have h5a : tm (R := R) q (⟨a, trivial⟩ : (⊤ : LieIdeal R L)) ⁅b, g⁆ =
      tm q ⟨⁅g, a⁆, trivial⟩ b - tm q ⟨⁅b, a⁆, trivial⟩ g := t5 ⟨a, trivial⟩ b g
  have h5b : tm (R := R) q (⟨b, trivial⟩ : (⊤ : LieIdeal R L)) ⁅a, g⁆ =
      tm q ⟨⁅g, b⁆, trivial⟩ a - tm q ⟨⁅a, b⁆, trivial⟩ g := t5 ⟨b, trivial⟩ a g
  have h5g : tm (R := R) q (⟨g, trivial⟩ : (⊤ : LieIdeal R L)) ⁅a, b⁆ =
      tm q ⟨⁅b, g⁆, trivial⟩ a - tm q ⟨⁅a, g⁆, trivial⟩ b := t5 ⟨g, trivial⟩ a b
  rw [show tm (R := R) q (⟨⁅b, a⁆, trivial⟩ : (⊤ : LieIdeal R L)) g = -tm q ⟨⁅a, b⁆, trivial⟩ g
    from tm_top_neg_lie b a g, sub_neg_eq_add] at h5a
  rw [show tm (R := R) q (⟨⁅b, g⁆, trivial⟩ : (⊤ : LieIdeal R L)) a = -tm q ⟨⁅g, b⁆, trivial⟩ a
    from tm_top_neg_lie b g a, show tm (R := R) q (⟨⁅a, g⁆, trivial⟩ : (⊤ : LieIdeal R L)) b =
    -tm q ⟨⁅g, a⁆, trivial⟩ b from tm_top_neg_lie a g b] at h5g
  rw [h5a, h5b] at ht4
  apply add_right_cancel (b := tm (R := R) q ⟨⁅a, b⁆, trivial⟩ g)
  rw [zero_add, h5g]
  calc (tm (R := R) q ⟨⁅a, b⁆, trivial⟩ g +
          (-tm q ⟨⁅g, b⁆, trivial⟩ a - -tm q ⟨⁅g, a⁆, trivial⟩ b)) +
        tm q ⟨⁅a, b⁆, trivial⟩ g
      = (tm q ⟨⁅g, a⁆, trivial⟩ b + tm q ⟨⁅a, b⁆, trivial⟩ g) -
          (tm q ⟨⁅g, b⁆, trivial⟩ a - tm q ⟨⁅a, b⁆, trivial⟩ g) := by abel
    _ = tm q ⟨⁅a, b⁆, trivial⟩ g := ht4.symm

private lemma tm_nsmul_add_eq_zero (h g : L) :
    tm (R := R) q (⟨q • h, trivial⟩ : (⊤ : LieIdeal R L)) g +
      tm (R := R) q (⟨g, trivial⟩ : (⊤ : LieIdeal R L)) (q • h) = 0 := by
  rw [show (⟨q • h, trivial⟩ : (⊤ : LieIdeal R L)) = q • ⟨h, trivial⟩ from rfl,
    tm_nsmul_left, tm_nsmul_right, ← t10, ← t10, ← qBrace_add]
  have h0 : (⟨⁅h, g⁆, lie_mem_left R L ⊤ _ _ trivial⟩ : (⊤ : LieIdeal R L)) +
      ⟨⁅g, h⁆, lie_mem_left R L ⊤ _ _ trivial⟩ = 0 :=
    Subtype.ext (by change ⁅h, g⁆ + ⁅g, h⁆ = 0; rw [← lie_skew g h, add_neg_cancel])
  rw [h0, qBrace_zero]

/-- For every `k ∈ qHash R q L ⊤` and `g : L`, `k ⊗ g + g ⊗ k = 0` in `QTensor R q L ⊤`. -/
theorem tm_qHash_add_eq_zero {k : L} (hk : k ∈ qHash R q L ⊤) (g : L) :
    tm (R := R) q (⟨k, trivial⟩ : (⊤ : LieIdeal R L)) g +
      tm (R := R) q (⟨g, trivial⟩ : (⊤ : LieIdeal R L)) k = 0 := by
  have hk' : k ∈ (qHash R q L ⊤).toSubmodule := hk; rw [qHash_toSubmodule] at hk'; clear hk
  induction hk' using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨h, b, rfl⟩ | ⟨h, rfl⟩
    · exact tm_lie_add_eq_zero (h : L) b g
    · exact tm_nsmul_add_eq_zero (h : L) g
  | zero => rw [show (⟨0, trivial⟩ : (⊤ : LieIdeal R L)) = 0 from rfl,
      tm_zero_left, tm_zero_right, add_zero]
  | add u v _ _ hu hv =>
    change tm q ((⟨u, trivial⟩ : (⊤ : LieIdeal R L)) + ⟨v, trivial⟩) g +
      tm q (⟨g, trivial⟩ : (⊤ : LieIdeal R L)) (u + v) = 0
    rw [t2, t3, add_add_add_comm, hu, hv, add_zero]
  | smul r u _ hu =>
    change tm q (r • (⟨u, trivial⟩ : (⊤ : LieIdeal R L))) g +
      tm q (⟨g, trivial⟩ : (⊤ : LieIdeal R L)) (r • u) = 0
    rw [← t1a, ← t1b, ← smul_add, hu, smul_zero]

/-- For every `k ∈ qHash R q L ⊤`, `k ⊗ k = 0` in `QTensor R q L ⊤`. -/
theorem tm_qHash_self {k : L} (hk : k ∈ qHash R q L ⊤) :
    tm (R := R) q (⟨k, trivial⟩ : (⊤ : LieIdeal R L)) k = 0 := by
  obtain ⟨x, rfl⟩ := (xiTensor_range_eq_qHash (R := R) (q := q) (L := L) (H := ⊤)).ge hk
  exact (tm_xiTensor x x).trans (lie_self x)

/-- Every diagonal tensor `g ⊗ g` lies in the center of `QTensor R q L ⊤`. -/
theorem tm_diag_mem_center (g : L) :
    tm (R := R) q (⟨g, trivial⟩ : (⊤ : LieIdeal R L)) g ∈ center R (QTensor R q L ⊤) := by
  rw [LieModule.mem_maxTrivSubmodule]; intro y
  induction y using QTensor.induction_on with
  | tm_mem _ _ => rw [t6, lie_self, tm_zero_right]
  | qBrace_mem h' =>
    rw [t7, show ⁅q • h', (⟨g, trivial⟩ : (⊤ : LieIdeal R L))⁆ =
      ⟨⁅q • (h' : L), g⁆, trivial⟩ from Subtype.ext (by simp [← Nat.cast_smul_eq_nsmul R])]
    exact tm_lie_add_eq_zero (q • (h' : L)) g g
  | zero_mem => exact zero_lie _
  | add_mem _ _ a b => rw [add_lie, a, b, add_zero]
  | smul_mem _ _ a => rw [smul_lie, a, smul_zero]

/-- Every diagonal tensor `tm q ⟨g, trivial⟩ g` is annihilated by `q`. -/
theorem q_smul_tm_diag (g : L) :
    q • tm (R := R) q (⟨g, trivial⟩ : (⊤ : LieIdeal R L)) g = 0 := by
  rw [← t10, show (⟨⁅g, g⁆, lie_mem_left R L ⊤ _ _ trivial⟩ : (⊤ : LieIdeal R L)) = 0 from
    Subtype.ext (lie_self g), qBrace_zero]

end QTensorDiagHelpers

/-- The underlying `R`-submodule of `qExteriorRelIdeal R q L ⊤` is the `R`-span of the diagonal
tensors `tm q ⟨g, trivial⟩ g`. -/
theorem qExteriorRelIdeal_toSubmodule (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL)
    [LieRing L] [LieAlgebra R L] :
    (qExteriorRelIdeal R q L ⊤).toSubmodule =
      Submodule.span R {x : QTensor R q L ⊤ | ∃ g : L, tm q ⟨g, trivial⟩ g = x} := by
  let S : Submodule R (QTensor R q L ⊤) := Submodule.span R {x | ∃ g : L, tm q ⟨g, trivial⟩ g = x}
  let I : LieIdeal R (QTensor R q L ⊤) :=
    { S with
      lie_mem := fun {x y} hy ↦ by
        induction hy using Submodule.span_induction with
        | mem _ hg => obtain ⟨g, rfl⟩ := hg; rw [tm_diag_mem_center g x]; exact S.zero_mem
        | zero => rw [lie_zero]; exact S.zero_mem
        | add _ _ _ _ ha hb => rw [lie_add]; exact S.add_mem ha hb
        | smul _ _ _ ha => rw [lie_smul]; exact S.smul_mem _ ha }
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · have hkill : ∀ h : (⊤ : LieIdeal R L), I.mkQ (tm q h (h : L)) = 0 := fun h ↦
      (LieIdeal.mkQ_eq_zero (I := I)).mpr <| Submodule.subset_span ⟨(h : L), rfl⟩
    intro x hx; change x ∈ (qExteriorRelIdeal R q L ⊤).toSubmodule at hx
    rw [← qExteriorMk_ker] at hx; refine (LieIdeal.mkQ_eq_zero (I := I)).mp ?_
    rw [← qExteriorLiftOfQTensor_qExteriorMk I.mkQ hkill x, show qExteriorMk R q L ⊤ x = 0 from hx,
      map_zero]
  · rintro _ ⟨g, rfl⟩
    change tm q (⟨g, trivial⟩ : (⊤ : LieIdeal R L)) g ∈ qExteriorRelIdeal R q L ⊤
    rw [← qExteriorMk_ker, LieHom.mem_ker, qExteriorMk_tm]; exact wedge_self_eq_zero ⟨g, trivial⟩

section DividedSquareMaps

variable (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL) [LieRing L] [LieAlgebra R L]

private noncomputable def qTensorDiagFun : QAbQuot R q L → QTensor R q L ⊤ :=
  fun x ↦ Quotient.liftOn' x.val (fun g ↦ tm q ⟨g, trivial⟩ g) fun g₁ g₂ hrel ↦ by
    have hmem : g₁ - g₂ ∈ qHash R q L ⊤ := (LieIdeal.mkQ_eq_zero (I := qHash R q L ⊤)).mp <| by
      rw [map_sub, sub_eq_zero]; exact Quotient.sound' hrel
    set k := g₁ - g₂; rw [show g₁ = g₂ + k from (add_sub_cancel g₂ g₁).symm]
    change tm q ((⟨g₂, trivial⟩ : (⊤ : LieIdeal R L)) + ⟨k, trivial⟩) (g₂ + k) = _
    rw [t2, t3, t3]
    calc _ = tm q (⟨g₂, trivial⟩ : (⊤ : LieIdeal R L)) g₂ +
          (tm q ⟨k, trivial⟩ g₂ + tm q ⟨g₂, trivial⟩ k) + tm q ⟨k, trivial⟩ k := by abel
      _ = tm q ⟨g₂, trivial⟩ g₂ := by
          rw [tm_qHash_add_eq_zero hmem g₂, tm_qHash_self hmem, add_zero, add_zero]

private lemma qTensorDiagFun_mk (g : L) :
    qTensorDiagFun R q L (qAbQuotMk R q L g) = tm q ⟨g, trivial⟩ g := rfl

private noncomputable def qTensorDiagBilin :
    QAbQuot R q L →ₗ[R] QAbQuot R q L →ₗ[R] QTensor R q L ⊤ :=
  let b0 : L →ₗ[R] L →ₗ[R] QTensor R q L ⊤ :=
    LinearMap.mk₂ R (fun g₁ g₂ ↦ tm q ⟨g₁, trivial⟩ g₂ + tm q ⟨g₂, trivial⟩ g₁)
      (fun a b c ↦ by
        change tm q ((⟨a, trivial⟩ : (⊤ : LieIdeal R L)) + ⟨b, trivial⟩) c +
          tm q ⟨c, trivial⟩ (a + b) = _; rw [t2, t3]; abel)
      (fun r a b ↦ by
        change tm q (r • (⟨a, trivial⟩ : (⊤ : LieIdeal R L))) b + tm q ⟨b, trivial⟩ (r • a) = _
        rw [← t1a, ← t1b, smul_add])
      (fun a b c ↦ by
        change tm q (⟨a, trivial⟩ : (⊤ : LieIdeal R L)) (b + c) +
          tm q (⟨b, trivial⟩ + ⟨c, trivial⟩) a = _; rw [t3, t2]; abel)
      (fun r a b ↦ by
        change tm q (⟨a, trivial⟩ : (⊤ : LieIdeal R L)) (r • b) + tm q (r • ⟨b, trivial⟩) a = _
        rw [← t1b, ← t1a, smul_add])
  let I : Submodule R L := (qHash R q L ⊤).toSubmodule
  let b1 : L →ₗ[R] QAbQuot R q L →ₗ[R] QTensor R q L ⊤ :=
    { toFun := fun g₁ ↦ (I.liftQ (b0 g₁) fun g₂ hg₂ ↦ by
        rw [LinearMap.mem_ker]; change tm q ⟨g₁, trivial⟩ g₂ + tm q ⟨g₂, trivial⟩ g₁ = 0
        rw [add_comm]; exact tm_qHash_add_eq_zero (R := R) (q := q) hg₂ g₁).comp
          (qAbQuotLinearEquiv R q L).toLinearMap
      map_add' := fun _ _ ↦ QAbQuot.linearMap_ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ QAbQuot.linearMap_ext fun _ ↦ by simp }
  (I.liftQ b1 fun g₁ hg₁ ↦ by
    rw [LinearMap.mem_ker]; refine QAbQuot.linearMap_ext fun g₂ ↦ ?_
    change b0 g₁ g₂ = 0; exact tm_qHash_add_eq_zero (R := R) (q := q) hg₁ g₂).comp
    (qAbQuotLinearEquiv R q L).toLinearMap

private lemma qTensorDiagBilin_mk (g₁ g₂ : L) :
    qTensorDiagBilin R q L (qAbQuotMk R q L g₁) (qAbQuotMk R q L g₂) =
      tm q ⟨g₁, trivial⟩ g₂ + tm q ⟨g₂, trivial⟩ g₁ := rfl

private lemma qTensorDiagFun_add (x y : QAbQuot R q L) :
    qTensorDiagFun R q L (x + y) =
      qTensorDiagFun R q L x + qTensorDiagFun R q L y + qTensorDiagBilin R q L x y := by
  obtain ⟨g₁, rfl⟩ := qAbQuotMk_surjective R q L x
  obtain ⟨g₂, rfl⟩ := qAbQuotMk_surjective R q L y
  rw [← map_add, qTensorDiagFun_mk, qTensorDiagFun_mk, qTensorDiagFun_mk, qTensorDiagBilin_mk]
  change tm q ((⟨g₁, trivial⟩ : (⊤ : LieIdeal R L)) + ⟨g₂, trivial⟩) (g₁ + g₂) = _
  rw [t2, t3, t3]; abel

private noncomputable def qTensorDiagQuadraticMap :
    QuadraticMap R (QAbQuot R q L) (QTensor R q L ⊤) where
  toFun := qTensorDiagFun R q L
  toFun_smul r x := by
    obtain ⟨g, rfl⟩ := qAbQuotMk_surjective R q L x
    rw [← map_smul, qTensorDiagFun_mk, qTensorDiagFun_mk]
    change tm q (r • (⟨g, trivial⟩ : (⊤ : LieIdeal R L))) (r • g) = (r * r) • tm q ⟨g, trivial⟩ g
    rw [← t1a, ← t1b, mul_smul]
  exists_companion' := ⟨qTensorDiagBilin R q L, qTensorDiagFun_add R q L⟩

/-- The canonical `R`-linear map `Γ^2_R(L / (L #_q L)) →ₗ[R] QTensor R q L ⊤` sending
`⟨dp R 2 (qAbQuotMk R q L g), _⟩` to `tm q ⟨g, trivial⟩ g` (`Theorem theorem1`). -/
noncomputable def qTensorDividedSquareMap :
    DividedPowerAlgebra.homogeneousSubmodule (R := R) (M := QAbQuot R q L) 2 →ₗ[R]
      QTensor R q L ⊤ := (qTensorDiagQuadraticMap R q L).liftDividedSquare

@[simp, grind =] theorem qTensorDividedSquareMap_dp (g : L) :
    qTensorDividedSquareMap R q L ⟨DividedPowerAlgebra.dp R 2 (qAbQuotMk R q L g),
      DividedPowerAlgebra.dp_mem_homogeneousSubmodule 2 _⟩ = tm q ⟨g, trivial⟩ g := by
  dsimp [qTensorDividedSquareMap]; rw [QuadraticMap.liftDividedSquare_dp]; rfl

/-- Exactness of `Γ^2_R(L / (L #_q L)) → QTensor R q L ⊤ → QExterior R q L ⊤`:
`LinearMap.range (qTensorDividedSquareMap R q L) = LinearMap.ker (qExteriorMk R q L ⊤)`
(`Theorem theorem1(i)`). -/
theorem range_qTensorDividedSquareMap_eq_ker_qExteriorMk :
    LinearMap.range (qTensorDividedSquareMap R q L) =
      LinearMap.ker (qExteriorMk R q L ⊤).toLinearMap := by
  refine le_antisymm ?_ ?_
  · rw [LinearMap.range_le_iff_comap, ← LinearMap.ker_comp,
      show (qExteriorMk R q L ⊤).toLinearMap.comp (qTensorDividedSquareMap R q L) = 0 from
        DividedPowerAlgebra.homogeneousSubmodule_two_ext fun x ↦ by
          obtain ⟨g, rfl⟩ := qAbQuotMk_surjective R q L x
          rw [LinearMap.comp_apply, QuadraticMap.universalDividedSquare_apply,
            qTensorDividedSquareMap_dp, LieHom.coe_toLinearMap, qExteriorMk_tm,
            wedge_self_eq_zero, LinearMap.zero_apply],
      LinearMap.ker_zero]
  · change LinearMap.ker (qExteriorMk R q L ⊤).toLinearMap ≤
      LinearMap.range (qTensorDividedSquareMap R q L)
    rw [← LieHom.ker_toSubmodule, qExteriorMk_ker, qExteriorRelIdeal_toSubmodule, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact ⟨⟨DividedPowerAlgebra.dp R 2 (qAbQuotMk R q L g),
      DividedPowerAlgebra.dp_mem_homogeneousSubmodule 2 _⟩, qTensorDividedSquareMap_dp R q L g⟩

/-- Exactness of `Γ^2_R(L / (L #_q L)) → QTensor R q L ⊤ → QExterior R q L ⊤`
(`Theorem theorem1(i)`). -/
theorem exact_qTensorDividedSquareMap_qExteriorMk :
    Function.Exact (qTensorDividedSquareMap R q L) (qExteriorMk R q L ⊤) :=
  LinearMap.exact_iff.mpr (range_qTensorDividedSquareMap_eq_ker_qExteriorMk R q L).symm

/-- Viewing `Γ^2_R(L / (L #_q L))` as an abelian Lie algebra via `AbelianLie`,
`qTensorDividedSquareMap R q L` is a Lie algebra homomorphism (`Theorem theorem1(ii)`). -/
noncomputable def qTensorDividedSquareLieHom :
    AbelianLie (DividedPowerAlgebra.homogeneousSubmodule (R := R) (M := QAbQuot R q L) 2) →ₗ⁅R⁆
      QTensor R q L ⊤ where
  toLinearMap := (qTensorDividedSquareMap R q L).comp (AbelianLie.linearEquiv R _).symm.toLinearMap
  map_lie' {x y} := by
    change qTensorDividedSquareMap R q L ((AbelianLie.linearEquiv R _).symm ⁅x, y⁆) =
      ⁅qTensorDividedSquareMap R q L x.val, qTensorDividedSquareMap R q L y.val⁆
    rw [AbelianLie.lie_eq_zero, map_zero, map_zero]
    have hy : qTensorDividedSquareMap R q L y.val ∈
        LinearMap.range (qTensorDividedSquareMap R q L) := LinearMap.mem_range_self _ y.val
    rw [range_qTensorDividedSquareMap_eq_ker_qExteriorMk, ← LieHom.ker_toSubmodule,
      qExteriorMk_ker, qExteriorRelIdeal_toSubmodule] at hy
    have hz : qTensorDividedSquareMap R q L y.val ∈ center R (QTensor R q L ⊤) :=
      (Submodule.span_le.mpr (by rintro _ ⟨g, rfl⟩; exact tm_diag_mem_center g)) hy
    rw [LieModule.mem_maxTrivSubmodule] at hz; exact (hz _).symm

@[simp, grind =] theorem qTensorDividedSquareLieHom_apply
    (z : DividedPowerAlgebra.homogeneousSubmodule (R := R) (M := QAbQuot R q L) 2) :
    qTensorDividedSquareLieHom R q L ⟨z⟩ = qTensorDividedSquareMap R q L z := by rfl

private noncomputable def qTensorDiagModQQuadraticMap :
    QuadraticMap (QRing R q) (QAbQuot R q L) (Submodule.torsionBy R (QTensor R q L ⊤) (q : R)) :=
  let T := Submodule.torsionBy R (QTensor R q L ⊤) (q : R)
  have hmem (x : QAbQuot R q L) : qTensorDiagQuadraticMap R q L x ∈ T := by
    obtain ⟨g, rfl⟩ := qAbQuotMk_surjective R q L x
    change (q : R) • qTensorDiagFun R q L (qAbQuotMk R q L g) = 0
    rw [qTensorDiagFun_mk, Nat.cast_smul_eq_nsmul]; exact q_smul_tm_diag (R := R) (q := q) g
  have hBmem (x y : QAbQuot R q L) : qTensorDiagBilin R q L x y ∈ T := by
    obtain ⟨g₁, rfl⟩ := qAbQuotMk_surjective R q L x
    obtain ⟨g₂, rfl⟩ := qAbQuotMk_surjective R q L y
    change (q : R) • qTensorDiagBilin R q L (qAbQuotMk R q L g₁) (qAbQuotMk R q L g₂) = 0
    rw [qTensorDiagBilin_mk, Nat.cast_smul_eq_nsmul, smul_add, ← t10, ← t10, ← qBrace_add,
      show (⟨⁅g₁, g₂⁆, lie_mem_left R L ⊤ _ _ trivial⟩ : (⊤ : LieIdeal R L)) +
        ⟨⁅g₂, g₁⁆, lie_mem_left R L ⊤ _ _ trivial⟩ = 0 from
          Subtype.ext (add_eq_zero_iff_eq_neg.mpr (lie_skew g₁ g₂).symm), qBrace_zero]
  let B : QAbQuot R q L →ₗ[QRing R q] QAbQuot R q L →ₗ[QRing R q] T :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟨qTensorDiagBilin R q L x y, hBmem x y⟩
          map_add' := fun y₁ y₂ ↦ Subtype.ext ((qTensorDiagBilin R q L x).map_add y₁ y₂)
          map_smul' := fun c y ↦ by
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
            rw [RingHom.id_apply, QAbQuot.quotientMk_smul, Submodule.torsionBy.mk_ideal_smul]
            exact Subtype.ext ((qTensorDiagBilin R q L x).map_smul r y) }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ Subtype.ext <| by
        change qTensorDiagBilin R q L (x₁ + x₂) y = _; rw [map_add, LinearMap.add_apply]; rfl
      map_smul' := fun c x ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c; ext y
        rw [RingHom.id_apply, LinearMap.smul_apply, QAbQuot.quotientMk_smul,
          Submodule.torsionBy.mk_ideal_smul]
        exact LinearMap.congr_fun ((qTensorDiagBilin R q L).map_smul r x) y }
  { toFun := fun x ↦ ⟨qTensorDiagQuadraticMap R q L x, hmem x⟩
    toFun_smul := fun c x ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [QAbQuot.quotientMk_smul, ← RingHom.map_mul, Submodule.torsionBy.mk_ideal_smul]
      exact Subtype.ext (QuadraticMap.map_smul (qTensorDiagQuadraticMap R q L) r x)
    exists_companion' := ⟨B, fun x y ↦ Subtype.ext (qTensorDiagFun_add R q L x y)⟩ }

/-- Sharp divided-square map `Γ^2_{QRing R q}(L / (L #_q L)) →ₗ[R] QTensor R q L ⊤`
repairing `Theorem theorem1(iii)` for all `q : ℕ`. -/
noncomputable def qTensorDividedSquareModQMap :
    DividedPowerAlgebra.homogeneousSubmodule (R := QRing R q) (M := QAbQuot R q L) 2 →ₗ[R]
      QTensor R q L ⊤ :=
  (Submodule.torsionBy R (QTensor R q L ⊤) (q : R)).subtype.comp
    ((qTensorDiagModQQuadraticMap R q L).liftDividedSquare.restrictScalars R)

@[simp, grind =] theorem qTensorDividedSquareModQMap_dp (g : L) :
    qTensorDividedSquareModQMap R q L ⟨DividedPowerAlgebra.dp (QRing R q) 2 (qAbQuotMk R q L g),
      DividedPowerAlgebra.dp_mem_homogeneousSubmodule 2 _⟩ = tm q ⟨g, trivial⟩ g := by
  dsimp [qTensorDividedSquareModQMap]
  change ((qTensorDiagModQQuadraticMap R q L).liftDividedSquare ⟨_, _⟩ : QTensor R q L ⊤) = _
  rw [QuadraticMap.liftDividedSquare_dp]; rfl

/-- `qTensorDividedSquareMap R q L` factors through `qTensorDividedSquareModQMap R q L` via
`DividedPowerAlgebra.restrictHomogeneousTwo`. -/
theorem qTensorDividedSquareMap_eq_comp_restrict :
    qTensorDividedSquareMap R q L = (qTensorDividedSquareModQMap R q L).comp
      (DividedPowerAlgebra.restrictHomogeneousTwo R (QRing R q) (QAbQuot R q L)) :=
  DividedPowerAlgebra.homogeneousSubmodule_two_ext fun x ↦ by
    obtain ⟨g, rfl⟩ := qAbQuotMk_surjective R q L x; simp

/-- `qTensorDividedSquareModQMap R q L` has the same range as `qTensorDividedSquareMap R q L`. -/
theorem range_qTensorDividedSquareModQMap_eq_range :
    LinearMap.range (qTensorDividedSquareModQMap R q L) =
      LinearMap.range (qTensorDividedSquareMap R q L) := by
  rw [qTensorDividedSquareMap_eq_comp_restrict, LinearMap.range_comp, LinearMap.range_eq_top.mpr
    (DividedPowerAlgebra.restrictHomogeneousTwo_surjective Ideal.Quotient.mk_surjective),
    Submodule.map_top]

/-- Exactness for the sharp `Γ^2_{QRing R q}` map:
`LinearMap.range (qTensorDividedSquareModQMap R q L) = LinearMap.ker (qExteriorMk R q L ⊤)`. -/
theorem range_qTensorDividedSquareModQMap_eq_ker_qExteriorMk :
    LinearMap.range (qTensorDividedSquareModQMap R q L) =
      LinearMap.ker (qExteriorMk R q L ⊤).toLinearMap := by
  rw [range_qTensorDividedSquareModQMap_eq_range, range_qTensorDividedSquareMap_eq_ker_qExteriorMk]

/-- Exactness `Function.Exact (qTensorDividedSquareModQMap R q L) (qExteriorMk R q L ⊤)`. -/
theorem exact_qTensorDividedSquareModQMap_qExteriorMk :
    Function.Exact (qTensorDividedSquareModQMap R q L) (qExteriorMk R q L ⊤) :=
  LinearMap.exact_iff.mpr (range_qTensorDividedSquareModQMap_eq_ker_qExteriorMk R q L).symm

private noncomputable def qTensorProjectToTensorSquare :
    (q : ℕ) → (L : Type uL) → [LieRing L] → [LieAlgebra R L] →
    QTensor R q (QAbQuot R q L) ⊤ →ₗ[R] (QAbQuot R q L ⊗[QRing R q] QAbQuot R q L)
  | 0, L, _, _ =>
    (DividedPowerAlgebra.restrictTensorSquare R (QRing R 0) (QAbQuot R 0 L)).comp
      ((AbelianLie.linearEquiv R _).symm.toLinearMap.comp
        (qTensorZeroAbelianEquiv R (QAbQuot R 0 L)).toLinearMap)
  | n + 1, L, _, _ =>
    let A := QAbQuot R (n + 1) L; let S_A : Submodule R A := ((n + 1 : ℕ) : R) • (⊤ : Submodule R A)
    have hSA : S_A = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
      rcases (Submodule.mem_smul_pointwise_iff_exists x ((n + 1 : ℕ) : R) ⊤).mp hx with ⟨a, -, rfl⟩
      exact QAbQuot.isTorsionBy R (n + 1) L (x := a)
    let eR : (A ⧸ S_A) ≃ₗ[R] A := S_A.quotEquivOfEqBot hSA
    let eQ : (A ⧸ S_A) ≃ₗ[QRing R (n + 1)] A :=
      { toAddEquiv := eR.toAddEquiv
        map_smul' := fun c y ↦ by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
          rw [RingHom.id_apply, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul, algebraMap_smul]
          exact eR.map_smul r y }
    (TensorProduct.congr eQ eQ).toLinearMap.restrictScalars R |>.comp
      ((AbelianLie.linearEquiv R _).symm.toLinearMap.comp ((LinearMap.snd R A _).comp
        (qTensorAbelianEquiv (R := R) (L := A) (Nat.succ_pos n)).toLinearMap))

private lemma qTensorProjectToTensorSquare_tm (x : QAbQuot R q L) :
    qTensorProjectToTensorSquare R q L (tm q ⟨x, trivial⟩ x) = x ⊗ₜ[QRing R q] x := by
  cases q with
  | zero => dsimp [qTensorProjectToTensorSquare]; simp
  | succ n => dsimp [qTensorProjectToTensorSquare]; rw [qTensorAbelianEquiv_tm]; simp

/-- Sharp `Theorem theorem1(iii)` for all `q : ℕ`: if `QAbQuot R q L` is a free
`QRing R q`-module, then `qTensorDividedSquareModQMap R q L` is injective. -/
theorem qTensorDividedSquareModQMap_injective_of_free [Module.Free (QRing R q) (QAbQuot R q L)] :
    Function.Injective (qTensorDividedSquareModQMap R q L) := by
  let A := QAbQuot R q L
  let p : QTensor R q L ⊤ →ₗ[R] QTensor R q A ⊤ :=
    (mapQTensor q (f := qAbQuotMk R q L) (H := ⊤) (H' := ⊤) le_top).toLinearMap
  let ΦR := (qTensorProjectToTensorSquare R q L).comp (p.comp (qTensorDividedSquareModQMap R q L))
  let ΦQ : DividedPowerAlgebra.homogeneousSubmodule (R := QRing R q) (M := A) 2 →ₗ[QRing R q]
      (A ⊗[QRing R q] A) :=
    { toFun := ΦR, map_add' := ΦR.map_add
      map_smul' := fun c z ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        rw [RingHom.id_apply, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul, algebraMap_smul,
          ΦR.map_smul] }
  have hΦ : ΦQ = DividedPowerAlgebra.toTensorSquare (QRing R q) A :=
    DividedPowerAlgebra.homogeneousSubmodule_two_ext fun x ↦ by
      obtain ⟨g, rfl⟩ := qAbQuotMk_surjective R q L x; dsimp [ΦQ, ΦR]
      rw [QuadraticMap.universalDividedSquare_apply, qTensorDividedSquareModQMap_dp]
      have hp : p (tm q ⟨g, trivial⟩ g) = tm q ⟨qAbQuotMk R q L g, trivial⟩ (qAbQuotMk R q L g) :=
        mapQTensor_tm q (f := qAbQuotMk R q L) (H := ⊤) (H' := ⊤) le_top ⟨g, trivial⟩ g
      rw [hp, qTensorProjectToTensorSquare_tm,
        ← DividedPowerAlgebra.toTensorSquare_dp (R := QRing R q) (qAbQuotMk R q L g)]
  have hinj : Function.Injective ΦQ := hΦ ▸ DividedPowerAlgebra.toTensorSquare_injective_of_free
  exact fun z₁ z₂ hz ↦ hinj (congrArg (fun u ↦ qTensorProjectToTensorSquare R q L (p u)) hz)

end DividedSquareMaps

section Theorem1Disproof

/-- Canonical `ℤ`-linear equivalence `QAbQuot ℤ 2 (AbelianLie (ZMod 2)) ≃ₗ[ℤ] ZMod 2`. -/
def qAbQuotIntZModTwoEquiv : QAbQuot ℤ 2 (AbelianLie (ZMod 2)) ≃ₗ[ℤ] ZMod 2 :=
  let L := AbelianLie (ZMod 2)
  have hhash : qHash ℤ 2 L ⊤ = ⊥ := by
    rw [← LieSubmodule.toSubmodule_inj, qHash_toSubmodule, LieSubmodule.bot_toSubmodule,
      eq_bot_iff, Submodule.span_le]
    rintro x (⟨_, _, rfl⟩ | ⟨h, rfl⟩)
    · exact trivial_lie_zero _ _ _ _
    · apply AbelianLie.ext; exact (by decide : ∀ y : ZMod 2, (2 : ℕ) • y = 0) (h : L).val
  (qAbQuotLinearEquiv ℤ 2 L).trans ((quotientIdealEquivOfEq hhash).toLinearEquiv.trans
    (((⊥ : LieIdeal ℤ L).toSubmodule.quotEquivOfEqBot rfl).trans
      (AbelianLie.linearEquiv ℤ (ZMod 2)).symm))

@[simp, grind =] theorem qAbQuotIntZModTwoEquiv_mk (a : ZMod 2) :
    qAbQuotIntZModTwoEquiv (qAbQuotMk ℤ 2 (AbelianLie (ZMod 2)) ⟨a⟩) = a := by
  dsimp [qAbQuotIntZModTwoEquiv]; rw [qAbQuotLinearEquiv_apply, qAbQuotMk_val]
  change (AbelianLie.linearEquiv ℤ (ZMod 2)).symm
    (((⊥ : LieIdeal ℤ _).toSubmodule.quotEquivOfEqBot rfl)
      ((quotientIdealEquivOfEq _).toLinearEquiv ((qHash ℤ 2 _ ⊤).mkQ ⟨a⟩))) = a
  rw [LieIdeal.mkQ_apply, LieEquiv.coe_toLinearEquiv, quotientIdealEquivOfEq_mk]
  change (AbelianLie.linearEquiv ℤ (ZMod 2)).symm
    (((⊥ : LieIdeal ℤ _).toSubmodule.quotEquivOfEqBot rfl) (Submodule.Quotient.mk ⟨a⟩)) = a
  rw [Submodule.quotEquivOfEqBot_apply_mk]; rfl
@[simp, grind =] theorem qAbQuotIntZModTwoEquiv_symm_apply (a : ZMod 2) :
    qAbQuotIntZModTwoEquiv.symm a = qAbQuotMk ℤ 2 (AbelianLie (ZMod 2)) ⟨a⟩ := by
  apply qAbQuotIntZModTwoEquiv.injective; simp

/-- Explicit rank-`1` `QRing ℤ 2`-basis for `QAbQuot ℤ 2 (AbelianLie (ZMod 2))`. -/
noncomputable def qAbQuotIntZModTwoBasis :
    Module.Basis Unit (QRing ℤ 2) (QAbQuot ℤ 2 (AbelianLie (ZMod 2))) :=
  let L := AbelianLie (ZMod 2); let rEq : QRing ℤ 2 ≃+* ZMod 2 := Int.quotientSpanNatEquivZMod 2
  let fwd : QAbQuot ℤ 2 L →ₗ[QRing ℤ 2] QRing ℤ 2 :=
    { toFun := fun x ↦ rEq.symm (qAbQuotIntZModTwoEquiv x), map_add' := fun _ _ ↦ by simp
      map_smul' := fun c x ↦ by
        obtain ⟨n, rfl⟩ := Ideal.Quotient.mk_surjective c
        rw [QAbQuot.quotientMk_smul, map_smul, map_zsmul, ← Ideal.Quotient.algebraMap_eq,
          Algebra.smul_def, RingHom.id_apply]; simp }
  let bwd : QRing ℤ 2 →ₗ[QRing ℤ 2] QAbQuot ℤ 2 L :=
    LinearMap.toSpanSingleton (QRing ℤ 2) (QAbQuot ℤ 2 L) (qAbQuotMk ℤ 2 L ⟨1⟩)
  let eQ : QAbQuot ℤ 2 L ≃ₗ[QRing ℤ 2] QRing ℤ 2 :=
    { toLinearMap := fwd, invFun := bwd
      left_inv := fun x ↦ by
        obtain ⟨⟨a⟩, rfl⟩ := qAbQuotMk_surjective ℤ 2 L x; fin_cases a
        · change bwd (rEq.symm (qAbQuotIntZModTwoEquiv (qAbQuotMk ℤ 2 L ⟨0⟩))) = qAbQuotMk ℤ 2 L ⟨0⟩
          rw [qAbQuotIntZModTwoEquiv_mk, map_zero, map_zero, show (⟨0⟩ : L) = 0 from rfl, map_zero]
        · change bwd (rEq.symm (qAbQuotIntZModTwoEquiv (qAbQuotMk ℤ 2 L ⟨1⟩))) = qAbQuotMk ℤ 2 L ⟨1⟩
          rw [qAbQuotIntZModTwoEquiv_mk, map_one]; simp [bwd]
      right_inv := fun c ↦ by
        obtain ⟨n, rfl⟩ := Ideal.Quotient.mk_surjective c
        change rEq.symm (qAbQuotIntZModTwoEquiv
          ((Ideal.Quotient.mk (Ideal.span {((2 : ℕ) : ℤ)}) n : QRing ℤ 2) •
            qAbQuotMk ℤ 2 L ⟨1⟩)) = Ideal.Quotient.mk (Ideal.span {((2 : ℕ) : ℤ)}) n
        rw [QAbQuot.quotientMk_smul, ← map_smul, show n • (⟨1⟩ : L) = ⟨(n : ZMod 2)⟩ from
          AbelianLie.ext (by simp [zsmul_eq_mul]), qAbQuotIntZModTwoEquiv_mk]
        exact RingHom.congr_fun (Int.quotientSpanNatEquivZMod_comp_castRingHom 2) n }
  (Module.Basis.singleton Unit (QRing ℤ 2)).map eQ.symm

/-- `QAbQuot ℤ 2 (AbelianLie (ZMod 2))` is a free `QRing ℤ 2`-module. -/
theorem free_qAbQuot_int_zmod_two :
    Module.Free (QRing ℤ 2) (QAbQuot ℤ 2 (AbelianLie (ZMod 2))) :=
  Module.Free.of_basis qAbQuotIntZModTwoBasis

/-- Disproof of literal `Theorem theorem1(iii)` for `Γ_ℤ`: for `R = ℤ`, `q = 2`,
`L = AbelianLie (ZMod 2)`, `QAbQuot ℤ 2 L` is free over `QRing ℤ 2`, yet
`qTensorDividedSquareMap ℤ 2 L` is not injective (`2 • ⟨dp ℤ 2 (qAbQuotMk 1), _⟩ ≠ 0`
lies in its kernel). -/
theorem not_injective_qTensorDividedSquareMap_int_zmod_two :
    ¬ Function.Injective (qTensorDividedSquareMap ℤ 2 (AbelianLie (ZMod 2))) := by
  intro hinj; let L := AbelianLie (ZMod 2)
  let w : DividedPowerAlgebra.homogeneousSubmodule (R := ℤ) (M := QAbQuot ℤ 2 L) 2 :=
    (2 : ℤ) • ⟨DividedPowerAlgebra.dp ℤ 2 (qAbQuotMk ℤ 2 L ⟨1⟩),
      DividedPowerAlgebra.dp_mem_homogeneousSubmodule 2 _⟩
  have hw0 : qTensorDividedSquareMap ℤ 2 L w = qTensorDividedSquareMap ℤ 2 L 0 := by
    rw [map_zero, map_smul, qTensorDividedSquareMap_dp]
    exact q_smul_tm_diag (R := ℤ) (q := 2) (L := L) ⟨1⟩
  have hmap := congrArg
    (DividedPowerAlgebra.mapHomogeneousSubmodule qAbQuotIntZModTwoEquiv.toLinearMap 2) (hinj hw0)
  rw [map_zero, map_smul, DividedPowerAlgebra.mapHomogeneousSubmodule_dp] at hmap
  have heq := congrArg DividedPowerAlgebra.homogeneousSubmoduleTwoIntZModTwoEquiv hmap
  dsimp only [L] at heq
  rw [LinearEquiv.coe_coe, qAbQuotIntZModTwoEquiv_mk, map_smul,
    DividedPowerAlgebra.homogeneousSubmoduleTwoIntZModTwoEquiv_dp_one, map_zero] at heq
  exact (by decide : (2 : ℤ) • (1 : ZMod 4) ≠ 0) heq

end Theorem1Disproof

end Theorem1

end Papers.arxiv_2306_01380
