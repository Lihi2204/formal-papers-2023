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

public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Lie.TransferInstance
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Papers.arxiv_2306_01380.QCrossedModule

/-!
# Inner $q$-Derivations and $q$-Capability of Lie Algebras

This module formalizes the inner $q$-derivation characterization of $q$-capability from Section
`\ref{S:CapL}` of Emzar Khmaladze and Manuel Ladra, *$q$-crossed modules and $q$-capability of Lie
algebras* (`arXiv:2306.01380`):

1. **The $q$-torsion ideal and the $q$-multiple Lie algebra `QMultiple R q M`**: for any
   commutative ring `R`, `q : ℕ`, and `R`-Lie algebra `M`, `qTorsionIdeal R q M` is the Lie ideal
   `{x : M | q • x = 0}`. The submodule `q • M` (`qMultipleSubmodule R q M`, equal to
   `(q : R) • (⊤ : Submodule R M)`) carries a canonical `R`-Lie algebra structure `QMultiple R q M`
   transferred along the linear equivalence
   `qMultipleLinearEquivQuot : QMultiple R q M ≃ₗ[R] (M ⧸ qTorsionIdeal R q M)` via
   `LinearEquiv.lieAlgebra`, so `⁅qMultipleMk R q M m, qMultipleMk R q M m'⁆ = qMultipleMk R q M
   ⁅m, m'⁆` uniformly for `q = 0` and all `q ≥ 1`.
2. **Inner $q$-derivations `IDer R q M`**: the product `LieDerivation R M M × QMultiple R q M` acts
   on `M` by Lie derivations via `(d, x) · m' = d m'` (`derivProdAct`). The Lie algebra
   homomorphism `innerQDerivHom R q M` sends `m ↦ (LieDerivation.ad R M m, qMultipleMk R q M m)`
   with kernel `qCenter R q M` and image `IDer R q M := (innerQDerivHom R q M).range`.
3. **The $q$-crossed module of inner $q$-derivations (`\label{Prop q-crossed}`)**: the short
   exact sequence `0 → qCenter R q M → M → IDer R q M → 0` equips `M → IDer R q M` with the
   structure of a $q$-crossed module (`qCrossedModuleOfInnerQDeriv`,
   `isQCrossed_qCrossedModuleOfInnerQDeriv`).
4. **Characterization of $q$-capability (`\label{Cor q-der}`)**: `L` is $q$-capable if and only if
   `L ≃ₗ⁅R⁆ IDer R q M` for some `R`-Lie algebra `M` (`isQCapable_iff_exists_equiv_innerQDeriv`).

## Main declarations

* `Papers.«arxiv-2306.01380».qTorsionIdeal`: Lie ideal `{x : M | q • x = 0}`.
* `Papers.«arxiv-2306.01380».qMultipleSubmodule`, `Papers.«arxiv-2306.01380».QMultiple`,
  `Papers.«arxiv-2306.01380».qMultipleEquivQuot`, `Papers.«arxiv-2306.01380».qMultipleMk`:
  the `R`-Lie algebra `q • M` isomorphic to `M ⧸ qTorsionIdeal R q M`.
* `Papers.«arxiv-2306.01380».derivProdAct`, `Papers.«arxiv-2306.01380».innerQDerivHom`,
  `Papers.«arxiv-2306.01380».IDer`, `Papers.«arxiv-2306.01380».innerQDerivBdry`,
  `Papers.«arxiv-2306.01380».innerQDerivAct`.
* `Papers.«arxiv-2306.01380».ker_innerQDerivHom`,
  `Papers.«arxiv-2306.01380».exact_qCenter_incl_innerQDerivBdry`,
  `Papers.«arxiv-2306.01380».qCrossedModuleOfInnerQDeriv`,
  `Papers.«arxiv-2306.01380».isQCrossed_qCrossedModuleOfInnerQDeriv`: Proposition
  (`\label{Prop q-crossed}`).
* `Papers.«arxiv-2306.01380».quotQCenterEquivIDer`,
  `Papers.«arxiv-2306.01380».isQCapable_of_equiv_innerQDeriv`,
  `Papers.«arxiv-2306.01380».isQCapable_iff_exists_equiv_innerQDeriv`: Corollary
  (`\label{Cor q-der}`).

## Source correspondence

In `main.tex` (`arXiv:2306.01380`, Section `\ref{S:CapL}`):
* Lines 554–575: `qTorsionIdeal`, `QMultiple`, `derivProdAct`, `innerQDerivHom`, `IDer`,
  `ker_innerQDerivHom`.
* Proposition `\label{Prop q-crossed}` (lines 576–600): `exact_qCenter_incl_innerQDerivBdry`,
  `innerQDerivAct`, `qCrossedModuleOfInnerQDeriv`, `isQCrossed_qCrossedModuleOfInnerQDeriv`.
* Corollary `\label{Cor q-der}` (lines 602–604): `quotQCenterEquivIDer`,
  `isQCapable_iff_exists_equiv_innerQDeriv`.
-/

public section

namespace Papers.arxiv_2306_01380

open LieAlgebra

universe uR uL uM

/-! ### 1. The $q$-torsion ideal and the Lie algebra $q\mathfrak{m}$ -/

section QTorsionAndMultiple

variable (R : Type uR) [CommRing R] (q : ℕ) (M : Type uM) [LieRing M] [LieAlgebra R M]

/-- The `q`-torsion Lie ideal `{x : M | q • x = 0}` of an `R`-Lie algebra `M`. -/
def qTorsionIdeal : LieIdeal R M where
  carrier := {x : M | q • x = 0}
  zero_mem' := smul_zero q
  add_mem' {x y} hx hy := by
    change q • (x + y) = 0
    rw [smul_add, hx, hy, add_zero]
  smul_mem' r x hx := by
    change q • (r • x) = 0
    rw [smul_comm, hx, smul_zero]
  lie_mem {x y} hy := by
    change q • ⁅x, y⁆ = 0
    rw [← lie_nsmul, hy, lie_zero]

@[simp, grind =]
theorem mem_qTorsionIdeal_iff {x : M} : x ∈ qTorsionIdeal R q M ↔ q • x = 0 := by
  rfl

/-- For `q = 0`, the `q`-torsion ideal is all of `M`. -/
@[simp, grind =]
theorem qTorsionIdeal_zero : qTorsionIdeal R 0 M = ⊤ := by
  ext x
  simp

/-- For `q = 1`, the `q`-torsion ideal is trivial. -/
@[simp, grind =]
theorem qTorsionIdeal_one : qTorsionIdeal R 1 M = ⊥ := by
  ext x
  simp

/-- The `q`-center is the intersection of the center and the `q`-torsion ideal. -/
theorem qCenter_eq_center_inf_qTorsionIdeal :
    qCenter R q M = center R M ⊓ qTorsionIdeal R q M := by
  ext x
  rw [mem_qCenter_iff_mem_center, LieSubmodule.mem_inf, mem_qTorsionIdeal_iff]

end QTorsionAndMultiple

section QMultiple

open scoped Pointwise

/-- The `R`-submodule `{q • m | m ∈ M}` inside an `R`-module `M`, equal to
`(q : R) • (⊤ : Submodule R M)`. -/
def qMultipleSubmodule (R : Type uR) [CommRing R] (q : ℕ) (M : Type uM)
    [AddCommGroup M] [Module R M] : Submodule R M :=
  LinearMap.range (DistribSMul.toLinearMap R M q)

/-- Definitional formula for `qMultipleSubmodule R q M`. -/
theorem qMultipleSubmodule_def (R : Type uR) [CommRing R] (q : ℕ) (M : Type uM)
    [AddCommGroup M] [Module R M] :
    qMultipleSubmodule R q M = LinearMap.range (DistribSMul.toLinearMap R M q) := by
  rfl

/-- Characterization of `qMultipleSubmodule R q M` as the pointwise `(q : R)`-multiple of `⊤`. -/
theorem qMultipleSubmodule_eq_cast_smul_top (R : Type uR) [CommRing R] (q : ℕ) (M : Type uM)
    [AddCommGroup M] [Module R M] :
    qMultipleSubmodule R q M = (q : R) • (⊤ : Submodule R M) := by
  rw [qMultipleSubmodule_def, LinearMap.range_eq_map, Submodule.pointwise_smul_def]
  congr 1
  ext m
  simp [Nat.cast_smul_eq_nsmul]

@[simp, grind =]
theorem mem_qMultipleSubmodule_iff {R : Type uR} [CommRing R] {q : ℕ} {M : Type uM}
    [AddCommGroup M] [Module R M] {x : M} :
    x ∈ qMultipleSubmodule R q M ↔ ∃ m : M, q • m = x := by
  rw [qMultipleSubmodule_def, LinearMap.mem_range]
  rfl

/-- Every `q`-multiple `q • m` lies in `qMultipleSubmodule R q M`. -/
theorem nsmul_mem_qMultipleSubmodule (R : Type uR) [CommRing R] (q : ℕ) {M : Type uM}
    [AddCommGroup M] [Module R M] (m : M) :
    q • m ∈ qMultipleSubmodule R q M :=
  (mem_qMultipleSubmodule_iff).mpr ⟨m, rfl⟩

/-- For `q = 0`, `qMultipleSubmodule R 0 M` is the zero submodule. -/
@[simp, grind =]
theorem qMultipleSubmodule_zero (R : Type uR) [CommRing R] (M : Type uM)
    [AddCommGroup M] [Module R M] :
    qMultipleSubmodule R 0 M = ⊥ := by
  ext x
  simp [eq_comm]

/-- For `q = 1`, `qMultipleSubmodule R 1 M` is the whole module. -/
@[simp, grind =]
theorem qMultipleSubmodule_one (R : Type uR) [CommRing R] (M : Type uM)
    [AddCommGroup M] [Module R M] :
    qMultipleSubmodule R 1 M = ⊤ := by
  ext x
  simp

/-- The carrier type of the `R`-Lie algebra `q • M`, whose elements are those of
`qMultipleSubmodule R q M` equipped with the Lie bracket transferred from
`M ⧸ qTorsionIdeal R q M` along `q • m ↔ mk m`. -/
@[expose] def QMultiple (R : Type uR) [CommRing R] (q : ℕ) (M : Type uM)
    [AddCommGroup M] [Module R M] : Type uM :=
  ↥(qMultipleSubmodule R q M)

instance instAddCommGroupQMultiple (R : Type uR) [CommRing R] (q : ℕ) (M : Type uM)
    [AddCommGroup M] [Module R M] : AddCommGroup (QMultiple R q M) :=
  inferInstanceAs (AddCommGroup (qMultipleSubmodule R q M))

instance instModuleQMultiple (R : Type uR) [CommRing R] (q : ℕ) (M : Type uM)
    [AddCommGroup M] [Module R M] : Module R (QMultiple R q M) :=
  inferInstanceAs (Module R (qMultipleSubmodule R q M))

/-- The underlying element of `M` for an element of `QMultiple R q M`, as an `R`-linear map. -/
def qMultipleVal (R : Type uR) [CommRing R] (q : ℕ) (M : Type uM)
    [AddCommGroup M] [Module R M] : QMultiple R q M →ₗ[R] M :=
  (qMultipleSubmodule R q M).subtype

@[ext]
theorem QMultiple.ext {R : Type uR} [CommRing R] {q : ℕ} {M : Type uM}
    [AddCommGroup M] [Module R M] {x y : QMultiple R q M}
    (h : qMultipleVal R q M x = qMultipleVal R q M y) : x = y :=
  Subtype.ext h

/-- The underlying value map `qMultipleVal R q M` is injective. -/
theorem qMultipleVal_injective (R : Type uR) [CommRing R] (q : ℕ) (M : Type uM)
    [AddCommGroup M] [Module R M] : Function.Injective (qMultipleVal R q M) :=
  Subtype.val_injective

/-- `qMultipleVal R q M` maps `0` to `0`. -/
theorem qMultipleVal_zero {R : Type uR} [CommRing R] {q : ℕ} {M : Type uM}
    [AddCommGroup M] [Module R M] : qMultipleVal R q M 0 = 0 :=
  map_zero (qMultipleVal R q M)

/-- Every value of `QMultiple R q M` lies in `qMultipleSubmodule R q M`. -/
theorem qMultipleVal_mem (R : Type uR) [CommRing R] (q : ℕ) {M : Type uM}
    [AddCommGroup M] [Module R M] (x : QMultiple R q M) :
    qMultipleVal R q M x ∈ qMultipleSubmodule R q M :=
  x.2

private lemma qTorsionIdeal_toSubmodule_eq_ker (R : Type uR) [CommRing R] (q : ℕ) (M : Type uM)
    [LieRing M] [LieAlgebra R M] :
    (qTorsionIdeal R q M).toSubmodule = LinearMap.ker (DistribSMul.toLinearMap R M q) := by
  ext x
  simp [mem_qTorsionIdeal_iff]

/-- The canonical `R`-linear equivalence `QMultiple R q M ≃ₗ[R] (M ⧸ qTorsionIdeal R q M)`
sending `q • m ↔ mk m`. -/
noncomputable def qMultipleLinearEquivQuot (R : Type uR) [CommRing R] (q : ℕ) (M : Type uM)
    [LieRing M] [LieAlgebra R M] :
    QMultiple R q M ≃ₗ[R] (M ⧸ qTorsionIdeal R q M) :=
  ((Submodule.quotEquivOfEq (qTorsionIdeal R q M).toSubmodule
      (LinearMap.ker (DistribSMul.toLinearMap R M q))
      (qTorsionIdeal_toSubmodule_eq_ker R q M)).trans
    (DistribSMul.toLinearMap R M q).quotKerEquivRange |>.trans
    (LinearEquiv.ofEq (LinearMap.range (DistribSMul.toLinearMap R M q))
      (qMultipleSubmodule R q M) (qMultipleSubmodule_def R q M).symm)).symm

@[simp, grind =]
theorem qMultipleLinearEquivQuot_symm_mk (R : Type uR) [CommRing R] (q : ℕ) (M : Type uM)
    [LieRing M] [LieAlgebra R M] (m : M) :
    qMultipleVal R q M
      ((qMultipleLinearEquivQuot R q M).symm (LieSubmodule.Quotient.mk m)) = q • m := by
  change (((DistribSMul.toLinearMap R M q).quotKerEquivRange
    (Submodule.quotEquivOfEq _ _ (qTorsionIdeal_toSubmodule_eq_ker R q M)
      (Submodule.Quotient.mk m))) : M) = q • m
  rw [Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivRange_apply_mk]
  rfl

noncomputable instance instLieRingQMultiple (R : Type uR) [CommRing R] (q : ℕ)
    (M : Type uM) [LieRing M] [LieAlgebra R M] : LieRing (QMultiple R q M) :=
  (qMultipleLinearEquivQuot R q M).toAddEquiv.lieRing

noncomputable instance instLieAlgebraQMultiple (R : Type uR) [CommRing R] (q : ℕ)
    (M : Type uM) [LieRing M] [LieAlgebra R M] : LieAlgebra R (QMultiple R q M) :=
  (qMultipleLinearEquivQuot R q M).lieAlgebra

/-- Canonical `R`-Lie algebra equivalence `QMultiple R q M ≃ₗ⁅R⁆ M ⧸ qTorsionIdeal R q M`
realizing the transferred Lie algebra structure on `QMultiple R q M`. -/
noncomputable def qMultipleEquivQuot (R : Type uR) [CommRing R] (q : ℕ) (M : Type uM)
    [LieRing M] [LieAlgebra R M] :
    QMultiple R q M ≃ₗ⁅R⁆ (M ⧸ qTorsionIdeal R q M) :=
  (qMultipleLinearEquivQuot R q M).lieEquiv R

/-- The canonical surjective Lie algebra homomorphism `M →ₗ⁅R⁆ QMultiple R q M` sending
`m ↦ q • m`. -/
noncomputable def qMultipleMk (R : Type uR) [CommRing R] (q : ℕ) (M : Type uM)
    [LieRing M] [LieAlgebra R M] : M →ₗ⁅R⁆ QMultiple R q M :=
  (qMultipleEquivQuot R q M).symm.toLieHom.comp (qTorsionIdeal R q M).mkQ

@[simp, grind =]
theorem qMultipleVal_qMultipleMk (R : Type uR) [CommRing R] (q : ℕ) (M : Type uM)
    [LieRing M] [LieAlgebra R M] (m : M) :
    qMultipleVal R q M (qMultipleMk R q M m) = q • m := by
  change qMultipleVal R q M
    ((qMultipleLinearEquivQuot R q M).symm (LieSubmodule.Quotient.mk m)) = q • m
  exact qMultipleLinearEquivQuot_symm_mk R q M m

@[simp, grind =]
theorem qMultipleEquivQuot_qMultipleMk (R : Type uR) [CommRing R] (q : ℕ) (M : Type uM)
    [LieRing M] [LieAlgebra R M] (m : M) :
    qMultipleEquivQuot R q M (qMultipleMk R q M m) = LieSubmodule.Quotient.mk m := by
  change (qMultipleEquivQuot R q M) ((qMultipleEquivQuot R q M).symm (LieSubmodule.Quotient.mk m)) =
    LieSubmodule.Quotient.mk m
  exact (qMultipleEquivQuot R q M).apply_symm_apply _

@[simp, grind =]
theorem qMultipleEquivQuot_symm_mk (R : Type uR) [CommRing R] (q : ℕ) (M : Type uM)
    [LieRing M] [LieAlgebra R M] (m : M) :
    (qMultipleEquivQuot R q M).symm (LieSubmodule.Quotient.mk m) = qMultipleMk R q M m := by
  rfl

/-- Bracket formula in `QMultiple R q M`: `⁅q • m, q • m'⁆ = q • ⁅m, m'⁆` for all `q : ℕ`
(including `q = 0` and all `q ≥ 1`). -/
theorem lie_qMultipleMk (R : Type uR) [CommRing R] (q : ℕ) (M : Type uM)
    [LieRing M] [LieAlgebra R M] (m m' : M) :
    ⁅qMultipleMk R q M m, qMultipleMk R q M m'⁆ = qMultipleMk R q M ⁅m, m'⁆ :=
  ((qMultipleMk R q M).map_lie m m').symm

/-- The homomorphism `qMultipleMk R q M : M →ₗ⁅R⁆ QMultiple R q M` is surjective. -/
theorem qMultipleMk_surjective (R : Type uR) [CommRing R] (q : ℕ) (M : Type uM)
    [LieRing M] [LieAlgebra R M] : Function.Surjective (qMultipleMk R q M) :=
  (qMultipleEquivQuot R q M).symm.surjective.comp (qTorsionIdeal R q M).surjective_mkQ

/-- The kernel of `qMultipleMk R q M` is `qTorsionIdeal R q M`. -/
@[simp, grind =]
theorem ker_qMultipleMk (R : Type uR) [CommRing R] (q : ℕ) (M : Type uM)
    [LieRing M] [LieAlgebra R M] :
    (qMultipleMk R q M).ker = qTorsionIdeal R q M := by
  ext m
  rw [LieHom.mem_ker, mem_qTorsionIdeal_iff]
  constructor
  · intro hm
    have hval := congrArg (qMultipleVal R q M) hm
    rwa [qMultipleVal_qMultipleMk, qMultipleVal_zero] at hval
  · intro hm
    apply qMultipleVal_injective R q M
    rw [qMultipleVal_qMultipleMk, qMultipleVal_zero, hm]

/-- An element `m : M` maps to `0` under `qMultipleMk R q M` if and only if `q • m = 0`. -/
theorem qMultipleMk_eq_zero_iff (R : Type uR) [CommRing R] (q : ℕ) {M : Type uM}
    [LieRing M] [LieAlgebra R M] {m : M} :
    qMultipleMk R q M m = 0 ↔ q • m = 0 := by
  rw [← LieHom.mem_ker, ker_qMultipleMk, mem_qTorsionIdeal_iff]

/-- For `q = 0`, `QMultiple R 0 M` is a subsingleton. -/
theorem subsingleton_qMultiple_zero (R : Type uR) [CommRing R] (M : Type uM)
    [AddCommGroup M] [Module R M] : Subsingleton (QMultiple R 0 M) := by
  refine ⟨fun x y ↦ QMultiple.ext ?_⟩
  have hx : qMultipleVal R 0 M x ∈ (⊥ : Submodule R M) :=
    qMultipleSubmodule_zero R M ▸ qMultipleVal_mem R 0 x
  have hy : qMultipleVal R 0 M y ∈ (⊥ : Submodule R M) :=
    qMultipleSubmodule_zero R M ▸ qMultipleVal_mem R 0 y
  rw [Submodule.mem_bot] at hx hy
  rw [hx, hy]

/-- For `q = 0`, `qMultipleMk R 0 M` vanishes identically. -/
@[simp, grind =]
theorem qMultipleMk_zero (R : Type uR) [CommRing R] (M : Type uM)
    [LieRing M] [LieAlgebra R M] (m : M) :
    qMultipleMk R 0 M m = 0 :=
  @Subsingleton.elim _ (subsingleton_qMultiple_zero R M) _ _

end QMultiple

/-! ### 2. Inner $q$-derivations and the $q$-crossed module `\label{Prop q-crossed}` -/

section InnerQDerivations

variable (R : Type uR) [CommRing R] (q : ℕ) (M : Type uM) [LieRing M] [LieAlgebra R M]

/-- The Lie action of `LieDerivation R M M × QMultiple R q M` on `M` by Lie derivations given by
`(d, x) · m' = d m'`. -/
noncomputable def derivProdAct :
    LieDerivation R M M × QMultiple R q M →ₗ⁅R⁆ LieDerivation R M M :=
  LieHom.fst R (LieDerivation R M M) (QMultiple R q M)

/-- Definitional formula for `derivProdAct`. -/
theorem derivProdAct_def :
    derivProdAct R q M = LieHom.fst R (LieDerivation R M M) (QMultiple R q M) := by
  rfl

@[simp, grind =]
theorem derivProdAct_apply (p : LieDerivation R M M × QMultiple R q M) :
    derivProdAct R q M p = p.1 := by
  rfl

/-- Action formula `(d, x) · m' = d m'` for `derivProdAct`. -/
theorem derivProdAct_apply_apply (p : LieDerivation R M M × QMultiple R q M) (m' : M) :
    derivProdAct R q M p m' = p.1 m' := by
  rfl

/-- The Lie algebra homomorphism `M →ₗ⁅R⁆ LieDerivation R M M × QMultiple R q M` sending
`m` to `(LieDerivation.ad R M m, qMultipleMk R q M m)`. -/
noncomputable def innerQDerivHom :
    M →ₗ⁅R⁆ LieDerivation R M M × QMultiple R q M :=
  (LieDerivation.ad R M).prod (qMultipleMk R q M)

/-- Definitional formula for `innerQDerivHom`. -/
theorem innerQDerivHom_def :
    innerQDerivHom R q M = (LieDerivation.ad R M).prod (qMultipleMk R q M) := by
  rfl

@[simp, grind =]
theorem innerQDerivHom_apply (m : M) :
    innerQDerivHom R q M m = (LieDerivation.ad R M m, qMultipleMk R q M m) := by
  rfl

/-- The Lie subalgebra `IDer(M, q)` of inner `q`-derivations of `M`, i.e., the range of
`innerQDerivHom R q M`. -/
noncomputable abbrev IDer :
    LieSubalgebra R (LieDerivation R M M × QMultiple R q M) :=
  (innerQDerivHom R q M).range

/-- Definitional formula for `IDer R q M`. -/
theorem IDer_def : IDer R q M = (innerQDerivHom R q M).range := by
  rfl

/-- Membership in `IDer R q M`. -/
theorem mem_IDer_iff {p : LieDerivation R M M × QMultiple R q M} :
    p ∈ IDer R q M ↔ ∃ m : M, innerQDerivHom R q M m = p := by
  rw [IDer_def, LieHom.mem_range]

/-- The kernel of `innerQDerivHom R q M` equals `qCenter R q M`. -/
@[simp, grind =]
theorem ker_innerQDerivHom : (innerQDerivHom R q M).ker = qCenter R q M := by
  ext m
  rw [LieHom.mem_ker, innerQDerivHom_apply, Prod.mk_eq_zero,
    ← LieHom.mem_ker, LieDerivation.ad_ker_eq_center, qMultipleMk_eq_zero_iff,
    mem_qCenter_iff_mem_center]

/-- The surjective boundary Lie homomorphism `M →ₗ⁅R⁆ IDer R q M` obtained by restricting
`innerQDerivHom R q M` to its range. -/
noncomputable def innerQDerivBdry : M →ₗ⁅R⁆ IDer R q M :=
  (innerQDerivHom R q M).rangeRestrict

/-- Definitional formula for `innerQDerivBdry`. -/
theorem innerQDerivBdry_def : innerQDerivBdry R q M = (innerQDerivHom R q M).rangeRestrict := by
  rfl

@[simp, grind =]
theorem coe_innerQDerivBdry_apply (m : M) :
    (innerQDerivBdry R q M m : LieDerivation R M M × QMultiple R q M) = innerQDerivHom R q M m := by
  rfl

/-- The boundary map `innerQDerivBdry R q M : M →ₗ⁅R⁆ IDer R q M` is surjective. -/
theorem innerQDerivBdry_surjective : Function.Surjective (innerQDerivBdry R q M) :=
  (innerQDerivHom R q M).surjective_rangeRestrict

/-- The kernel of `innerQDerivBdry R q M` equals `qCenter R q M`. -/
@[simp, grind =]
theorem ker_innerQDerivBdry : (innerQDerivBdry R q M).ker = qCenter R q M := by
  ext m
  rw [LieHom.mem_ker, ← ker_innerQDerivHom R q M, LieHom.mem_ker, Subtype.ext_iff,
    coe_innerQDerivBdry_apply, ZeroMemClass.coe_zero]

/-- Exactness of `0 → qCenter R q M → M → IDer R q M → 0` at `qCenter R q M` (injectivity of the
canonical inclusion). -/
theorem qCenter_incl_injective :
    Function.Injective (qCenter R q M : LieSubalgebra R M).incl :=
  Subtype.val_injective

/-- Exactness of `0 → qCenter R q M → M → IDer R q M → 0` in the middle (`M`). -/
theorem exact_qCenter_incl_innerQDerivBdry :
    Function.Exact (qCenter R q M : LieSubalgebra R M).incl (innerQDerivBdry R q M) := by
  intro m
  rw [← LieHom.mem_ker, ker_innerQDerivBdry]
  constructor
  · intro hm
    exact ⟨⟨m, hm⟩, rfl⟩
  · rintro ⟨⟨k, hk⟩, rfl⟩
    exact hk

/-- The short exact sequence `0 → qCenter R q M → M → IDer R q M → 0` makes `innerQDerivBdry` a
`q`-central extension of `IDer R q M`. -/
theorem isQCentralExtension_innerQDerivBdry : IsQCentralExtension q (innerQDerivBdry R q M) :=
  (isQCentralExtension_iff q (innerQDerivBdry R q M)).mpr
    ⟨innerQDerivBdry_surjective R q M, (ker_innerQDerivBdry R q M).le⟩

/-- The induced Lie action of `IDer R q M` on `M` by Lie derivations: `⟨(d, x), _⟩ · m' = d m'`. -/
noncomputable def innerQDerivAct : IDer R q M →ₗ⁅R⁆ LieDerivation R M M :=
  (derivProdAct R q M).comp (IDer R q M).incl

/-- Definitional formula for `innerQDerivAct`. -/
theorem innerQDerivAct_def :
    innerQDerivAct R q M = (derivProdAct R q M).comp (IDer R q M).incl := by
  rfl

@[simp, grind =]
theorem innerQDerivAct_apply (p : IDer R q M) :
    innerQDerivAct R q M p = (p : LieDerivation R M M × QMultiple R q M).1 := by
  rfl

/-- Evaluating `innerQDerivAct R q M p` on `m' : M` gives `p.1.1 m'`. -/
theorem innerQDerivAct_apply_apply (p : IDer R q M) (m' : M) :
    innerQDerivAct R q M p m' = (p : LieDerivation R M M × QMultiple R q M).1 m' := by
  rfl

/-- On an element `innerQDerivBdry R q M m`, the action `innerQDerivAct` equals `⁅m, m'⁆`
(`\eqref{action inner}`). -/
theorem innerQDerivAct_innerQDerivBdry (m m' : M) :
    innerQDerivAct R q M (innerQDerivBdry R q M m) m' = ⁅m, m'⁆ := by
  rw [innerQDerivAct_apply, coe_innerQDerivBdry_apply, innerQDerivHom_apply]
  change LieDerivation.ad R M m m' = ⁅m, m'⁆
  rw [← LieDerivation.coeFn_coe, LieDerivation.coe_ad_apply_eq_ad_apply]
  rfl

/-- **Proposition (`\label{Prop q-crossed}`)**: the short exact sequence
`0 → qCenter R q M → M → IDer R q M → 0` exhibits `innerQDerivBdry R q M` with action
`innerQDerivAct R q M` as a crossed `IDer R q M`-module. -/
noncomputable def qCrossedModuleOfInnerQDeriv : CrossedModule R M (IDer R q M) where
  bdry := innerQDerivBdry R q M
  act := innerQDerivAct R q M
  bdry_act p m' := by
    obtain ⟨m, hm⟩ := (mem_IDer_iff R q M).mp p.2
    have hp : innerQDerivBdry R q M m = p := Subtype.ext hm
    rw [← hp, innerQDerivAct_innerQDerivBdry, LieHom.map_lie]
  act_bdry m n := innerQDerivAct_innerQDerivBdry R q M m n

@[simp, grind =]
theorem qCrossedModuleOfInnerQDeriv_bdry :
    (qCrossedModuleOfInnerQDeriv R q M).bdry = innerQDerivBdry R q M := by
  rfl

@[simp, grind =]
theorem qCrossedModuleOfInnerQDeriv_act :
    (qCrossedModuleOfInnerQDeriv R q M).act = innerQDerivAct R q M := by
  rfl

/-- **Proposition (`\label{Prop q-crossed}`)**: `qCrossedModuleOfInnerQDeriv R q M` is a
`q`-crossed `IDer R q M`-module. -/
theorem isQCrossed_qCrossedModuleOfInnerQDeriv :
    IsQCrossed q (qCrossedModuleOfInnerQDeriv R q M) := by
  rw [isQCrossed_iff]
  intro k hk
  rw [CrossedModule.kerIdeal_def, qCrossedModuleOfInnerQDeriv_bdry, ker_innerQDerivBdry] at hk
  exact ((mem_qCenter_iff R q M).mp hk).2

end InnerQDerivations

/-! ### 3. Characterization of $q$-capability via `IDer` (`\label{Cor q-der}`) -/

section CapabilityInnerQDeriv

/-- First isomorphism equivalence `(M ⧸ qCenter R q M) ≃ₗ⁅R⁆ IDer R q M`. -/
noncomputable def quotQCenterEquivIDer (R : Type uR) [CommRing R] (q : ℕ) (M : Type uM)
    [LieRing M] [LieAlgebra R M] :
    (M ⧸ qCenter R q M) ≃ₗ⁅R⁆ IDer R q M :=
  (quotientIdealEquivOfEq (ker_innerQDerivBdry R q M).symm).trans
    ((innerQDerivBdry R q M).quotKerEquivOfSurjective (innerQDerivBdry_surjective R q M))

/-- Any Lie algebra equivalent to `IDer R q M` for an `R`-Lie algebra `M` in any universe is
`q`-capable. -/
theorem isQCapable_of_equiv_innerQDeriv {R : Type uR} [CommRing R] {q : ℕ}
    {L : Type uL} [LieRing L] [LieAlgebra R L] {M : Type uM} [LieRing M] [LieAlgebra R M]
    (e : L ≃ₗ⁅R⁆ IDer R q M) : IsQCapable R q L := by
  let π : M →ₗ⁅R⁆ L := e.symm.toLieHom.comp (innerQDerivBdry R q M)
  have hsurj : Function.Surjective π :=
    e.symm.surjective.comp (innerQDerivBdry_surjective R q M)
  have hker : π.ker = qCenter R q M := by
    ext m
    rw [LieHom.mem_ker, ← ker_innerQDerivBdry R q M, LieHom.mem_ker]
    change e.symm (innerQDerivBdry R q M m) = 0 ↔ _
    exact map_eq_zero_iff e.symm e.symm.injective
  exact isQCapable_of_surjective_ker_eq_qCenter π hsurj hker

/-- **Corollary (`\label{Cor q-der}`)**: a Lie algebra `L` over `R` is `q`-capable if and only if
it is isomorphic to the Lie algebra of inner `q`-derivations `IDer R q M` for some `R`-Lie
algebra `M`. -/
theorem isQCapable_iff_exists_equiv_innerQDeriv (R : Type uR) [CommRing R] (q : ℕ)
    (L : Type uL) [LieRing L] [LieAlgebra R L] :
    IsQCapable R q L ↔
      ∃ (M : Type (max uR uL)) (_ : LieRing M) (_ : LieAlgebra R M),
        Nonempty (L ≃ₗ⁅R⁆ IDer R q M) := by
  constructor
  · intro h
    obtain ⟨M, instLR, instLA, ⟨e⟩⟩ := (isQCapable_iff R q L).mp h
    exact ⟨M, instLR, instLA, ⟨e.trans (quotQCenterEquivIDer R q M)⟩⟩
  · rintro ⟨M, _, _, ⟨e⟩⟩
    exact isQCapable_of_equiv_innerQDeriv e

end CapabilityInnerQDeriv

end Papers.arxiv_2306_01380
