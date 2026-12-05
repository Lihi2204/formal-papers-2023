module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gangyong Lee, "The rational hull of
   modules", arXiv:2309.12621, https://arxiv.org/abs/2309.12621v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Localization.MaximalQuotient.ContinuousModule
public import PaperLib.RingTheory.Localization.MaximalQuotient.Polyform
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.RingTheory.Localization.AtPrime.Basic

import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Algebra.Module.Injective.Basic

/-!
# Rational Hulls of Quasi-Continuous, Quasi-Injective, and Extending Modules

This module formalizes the second half of Section 2 of Gangyong Lee, *The rational hull of modules*
(`arXiv:2309.12621`), covering:

1. **Minimal rational completeness without essentiality**: for every prime $p$, the natural right
   $\mathbb{Z}$-linear embedding $\mathbb{Z} \hookrightarrow \mathbb{Z}_{(p)} \oplus \mathbb{Z}_p$
   is not essential (so $\mathbb{Z}_{(p)} \oplus \mathbb{Z}_p$ is not a rational hull of
   $\mathbb{Z}$), even though $\mathbb{Z}_{(p)} \oplus \mathbb{Z}_p$ is minimal rationally complete
   over $\mathbb{Z}$.
2. **Relative density without essentiality**: for every prime $p$, the first factor
   $\mathbb{Z}_p \oplus \{0\}$ is $\mathbb{Z}$-dense in $\mathbb{Z}_p \oplus \mathbb{Z}_p$ without
   being essential (or $\mathbb{Z}_p$-dense).
3. **Permanence under passing to the rational hull**: quasi-continuity, quasi-injectivity, and
   the extending property pass from a right $R$-module $M$ to its rational hull $\widetilde{E}(M)$,
   and every injective module is isomorphic to its rational hull.
4. **Sharpness examples for the converses**:
   - $\widetilde{E}(\mathbb{Z}) \simeq \mathbb{Q}$ is injective (hence quasi-injective) while
     $\mathbb{Z}$ is not quasi-injective;
   - for any field $F$ and upper-triangular ring $T = \left(\begin{smallmatrix} F & F \\ 0 & F
     \end{smallmatrix}\right)$, $\widetilde{E}(T_T) \simeq M_2(F)$ is injective (hence
     quasi-continuous) while $T_T$ fails $(C_3)$ and is not quasi-continuous;
   - $\widetilde{E}(\mathbb{Z}^{(\mathbb{N})}) \simeq \mathbb{Q}^{(\mathbb{N})}$ is injective
     (hence extending) while $\mathbb{Z}^{(\mathbb{N})}$ is not extending.

## Main declarations

- Helpers & Example 2.2: `intCastRightLinearMap`, `intToAtPrimeProdZMod`,
  `intToAtPrimeProdZMod_injective`, `not_isEssential_range_intToAtPrimeProdZMod`,
  `isEmpty_atPrimeProdZMod_equiv_rationalHull`, `isRationallyComplete_atPrimeProdZMod`,
  `minimal_isRationallyComplete_atPrimeProdZMod`.
- Relative density vs essentiality: `isRelDense_range_inl_zmod_int`,
  `not_isEssential_range_inl_zmod`, `not_isRelDense_range_inl_zmod_zmod`.
- Permanence & injectives: `rationalHull_isQuasiContinuous`, `rationalHull_isQuasiInjective`,
  `rationalHull_isExtending`, `bijective_rationalHullEmbed_of_injective`,
  `equivRationalHullOfInjective`.
- Converse (`ℤ`): `rationalHullIntEquivRat`, `injective_rationalHull_int`,
  `isQuasiInjective_rationalHull_int`, `not_isQuasiInjective_int`.
- Converse ($2 \times 2$ upper-triangular matrices): `upperTriangularTwoSubring`,
  `upperTriangularTwoEmbed`, `upperTriangularTwoEmbed_injective`,
  `isDenseSubmodule_range_upperTriangularTwoEmbed`, `injective_matrix_upperTriangularTwo`,
  `rationalHullUpperTriangularTwoEquiv`, `injective_rationalHull_upperTriangularTwo`,
  `isQuasiContinuous_rationalHull_upperTriangularTwo`, `not_hasC3_upperTriangularTwo`,
  `not_isQuasiContinuous_upperTriangularTwo`.
- Converse (`ℤ^{(ℕ)}`): `finsuppIntToRat`, `finsuppIntToRat_injective`,
  `isDenseSubmodule_range_finsuppIntToRat`, `injective_finsuppNatRat`,
  `rationalHullFinsuppNatIntEquiv`, `injective_rationalHull_finsuppNatInt`,
  `isExtending_rationalHull_finsuppNatInt`, `not_isExtending_finsuppNatInt`.

## Source correspondence

- `main.tex`, Section 2 (`arXiv:2309.12621`):
  - Example 2.2 (lines 183–189): `intToAtPrimeProdZMod`, `intToAtPrimeProdZMod_injective`,
    `not_isEssential_range_intToAtPrimeProdZMod`, `isEmpty_atPrimeProdZMod_equiv_rationalHull`,
    `isRationallyComplete_atPrimeProdZMod`, `minimal_isRationallyComplete_atPrimeProdZMod`.
  - Line-342 remark (lines 342–343): `isRelDense_range_inl_zmod_int`,
    `not_isEssential_range_inl_zmod`, `not_isRelDense_range_inl_zmod_zmod`.
  - Theorem 2.16 (`\label{qiemqi}`, lines 373–383): `rationalHull_isQuasiContinuous`,
    `rationalHull_isQuasiInjective`.
  - Remark 2.17 (`\label{qiemqi2}`, lines 388–392): `rationalHull_isExtending`,
    `bijective_rationalHullEmbed_of_injective`, `equivRationalHullOfInjective`.
  - Example 2.18(i) (lines 398–399): `rationalHullIntEquivRat`, `injective_rationalHull_int`,
    `isQuasiInjective_rationalHull_int`, `not_isQuasiInjective_int`.
  - Example 2.18(ii) (lines 401–402): `upperTriangularTwoSubring`, `upperTriangularTwoEmbed`,
    `isDenseSubmodule_range_upperTriangularTwoEmbed`, `injective_matrix_upperTriangularTwo`,
    `rationalHullUpperTriangularTwoEquiv`, `injective_rationalHull_upperTriangularTwo`,
    `isQuasiContinuous_rationalHull_upperTriangularTwo`, `not_hasC3_upperTriangularTwo`,
    `not_isQuasiContinuous_upperTriangularTwo`.
  - Example 2.18(iii) (lines 404–405): `finsuppIntToRat`,
    `isDenseSubmodule_range_finsuppIntToRat`, `injective_finsuppNatRat`,
    `rationalHullFinsuppNatIntEquiv`, `injective_rationalHull_finsuppNatInt`,
    `isExtending_rationalHull_finsuppNatInt`, `not_isExtending_finsuppNatInt`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2309_12621

open PaperLib

universe u v

/-! ### 1. Right `ℤ`-Module Helpers and Dense Comparison Equivalence -/

section InternalHelpers

/-- Scoped right `ℤ`-module structure (`Module ℤᵐᵒᵖ ℚ`) on `ℚ`. -/
scoped instance instModuleIntOpRat : Module ℤᵐᵒᵖ ℚ :=
  Module.compHom ℚ (Int.castRingHom ℚ).op

/-- Scoped right `ℤ`-module structure (`Module ℤᵐᵒᵖ (ZMod n)`) on `ZMod n`. -/
scoped instance instModuleIntOpZMod (n : ℕ) : Module ℤᵐᵒᵖ (ZMod n) :=
  Module.compHom (ZMod n) (Int.castRingHom (ZMod n)).op

private theorem op_int_smul_eq_zsmul {X : Type*} [AddCommGroup X] [Module ℤᵐᵒᵖ X]
    (n : ℤ) (x : X) : MulOpposite.op n • x = n • x := by
  let φ : ℤ →+ X :=
    { toFun := fun k ↦ MulOpposite.op k • x
      map_zero' := by simp
      map_add' := fun a b ↦ by rw [MulOpposite.op_add, add_smul] }
  simpa [φ] using φ.map_zsmul n 1

private theorem isRelDense_rationalHull_of_dense {A : Type u} [Ring A]
    {M F : Type v} [AddCommGroup M] [Module A M] [AddCommGroup F] [Module A F] [Small.{v} A]
    {g : M →ₗ[A] F} (hg : Function.Injective g) (hden : (LinearMap.range g).IsDenseSubmodule) :
    (LinearMap.range (Module.rationalHullEmbed A M)).IsRelDense F := by
  have hN : (LinearMap.range (Module.rationalHullEmbed A M)).IsRelDense M :=
    (Submodule.isDenseSubmodule_iff_isRelDense_self.mp
      (Module.isDenseSubmodule_range_rationalHullEmbed A M)).of_injective_right
      (Module.rationalHullEmbed_injective A M)
  rw [Submodule.isRelDense_iff] at hN ⊢
  intro p y hy
  obtain ⟨b, ⟨m, hm⟩, hby0⟩ :=
    TauCeti.isEssential_iff_forall_exists_smul.mp hden.isEssential y hy
  obtain ⟨a, habp, ham0⟩ := hN (b • p) m fun h0 ↦ hby0 (by rw [← hm, h0, map_zero])
  refine ⟨a * b, by rwa [mul_smul], fun h0 ↦ ham0 (hg ?_)⟩
  rw [mul_smul, ← hm, ← map_smul] at h0
  exact h0.trans (map_zero g).symm

private noncomputable def rationalHullMapOfDense {A : Type u} [Ring A]
    {M F : Type v} [AddCommGroup M] [Module A M] [AddCommGroup F] [Module A F] [Small.{v} A]
    (hRC : Module.IsRationallyComplete A F) {g : M →ₗ[A] F} (hg : Function.Injective g)
    (hden : (LinearMap.range g).IsDenseSubmodule) : Module.RationalHull A M →ₗ[A] F :=
  let _ : Module.IsRationallyComplete A F := hRC
  let j := Module.rationalHullEmbed A M
  let e₀ := LinearEquiv.ofInjective j (Module.rationalHullEmbed_injective A M)
  (isRelDense_rationalHull_of_dense hg hden).extensionOfIsRationallyComplete
    (g ∘ₗ e₀.symm.toLinearMap)

private noncomputable def rationalHullEquivOfDense {A : Type u} [Ring A]
    {M F : Type v} [AddCommGroup M] [Module A M] [AddCommGroup F] [Module A F] [Small.{v} A]
    (hRC : Module.IsRationallyComplete A F) {g : M →ₗ[A] F} (hg : Function.Injective g)
    (hden : (LinearMap.range g).IsDenseSubmodule) : Module.RationalHull A M ≃ₗ[A] F :=
  let _ : Module.IsRationallyComplete A F := hRC
  let j := Module.rationalHullEmbed A M
  let e₀ := LinearEquiv.ofInjective j (Module.rationalHullEmbed_injective A M)
  let hrel := isRelDense_rationalHull_of_dense hg hden
  let φ := rationalHullMapOfDense hRC hg hden
  have hφj : φ ∘ₗ j = g := LinearMap.ext fun m ↦ by
    change hrel.extensionOfIsRationallyComplete (g ∘ₗ e₀.symm.toLinearMap) (e₀ m).1 = g m
    rw [hrel.extensionOfIsRationallyComplete_apply_coe, LinearMap.comp_apply,
      LinearEquiv.coe_coe, e₀.symm_apply_apply]
  have hφ_inj : Function.Injective φ :=
    (Module.isEssential_range_rationalHullEmbed A M).injective_of_injective_comp (hφj.symm ▸ hg)
  have hrange_le : LinearMap.range g ≤ LinearMap.range φ := by
    rintro _ ⟨m, rfl⟩; exact ⟨j m, LinearMap.congr_fun hφj m⟩
  LinearEquiv.ofBijective φ ⟨hφ_inj,
    Module.IsRationallyComplete.surjective_of_isDenseSubmodule_range φ hφ_inj
      (hden.mono hrange_le)⟩

private theorem rationalHullEquivOfDense_apply_rationalHullEmbed {A : Type u} [Ring A]
    {M F : Type v} [AddCommGroup M] [Module A M] [AddCommGroup F] [Module A F] [Small.{v} A]
    (hRC : Module.IsRationallyComplete A F) {g : M →ₗ[A] F} (hg : Function.Injective g)
    (hden : (LinearMap.range g).IsDenseSubmodule) (m : M) :
    rationalHullEquivOfDense hRC hg hden (Module.rationalHullEmbed A M m) = g m := by
  let _ : Module.IsRationallyComplete A F := hRC
  let e₀ := LinearEquiv.ofInjective (Module.rationalHullEmbed A M)
    (Module.rationalHullEmbed_injective A M)
  change (isRelDense_rationalHull_of_dense hg hden).extensionOfIsRationallyComplete
    (g ∘ₗ e₀.symm.toLinearMap) (e₀ m).1 = g m
  rw [Submodule.IsRelDense.extensionOfIsRationallyComplete_apply_coe, LinearMap.comp_apply,
    LinearEquiv.coe_coe, e₀.symm_apply_apply]

private theorem injective_intOp_of_baer {M : Type} [AddCommGroup M] [Module ℤᵐᵒᵖ M]
    (hM : Module.Baer ℤ M) : Module.Injective ℤᵐᵒᵖ M := by
  rw [Module.injective_iff_forall_isBaerMultiplier]
  intro I α
  let I₀ : Ideal ℤ := I.comap (RingEquiv.toOpposite ℤ : ℤ →+* ℤᵐᵒᵖ)
  let α₀ : I₀ →ₗ[ℤ] M :=
    { toFun := fun n ↦ α ⟨MulOpposite.op n.1, n.2⟩
      map_add' := fun a b ↦
        (congrArg α (Subtype.ext (MulOpposite.op_add a.1 b.1))).trans (α.map_add _ _)
      map_smul' := fun r a ↦
        (congrArg α (Subtype.ext (MulOpposite.op_inj.mpr (mul_comm _ _)))).trans
          ((α.map_smul _ _).trans (op_int_smul_eq_zsmul r _)) }
  obtain ⟨β, hβ⟩ := hM I₀ α₀
  refine ⟨β 1, fun ⟨r, hr⟩ ↦ ?_⟩
  obtain ⟨n, rfl⟩ := MulOpposite.op_surjective r
  have hβn : β n = n • β 1 := by simpa [zsmul_one] using map_zsmul β n 1
  rw [op_int_smul_eq_zsmul, ← hβn, hβ n hr]; rfl

private def submoduleIntToOp {M : Type*} [AddCommGroup M] [Module ℤᵐᵒᵖ M]
    (S : Submodule ℤ M) : Submodule ℤᵐᵒᵖ M where
  carrier := S
  zero_mem' := S.zero_mem
  add_mem' := S.add_mem
  smul_mem' r _ hx := by
    rw [← MulOpposite.op_unop r, op_int_smul_eq_zsmul]
    exact S.smul_mem r.unop hx

private def submoduleIntOpToInt {M : Type*} [AddCommGroup M] [Module ℤᵐᵒᵖ M]
    (S : Submodule ℤᵐᵒᵖ M) : Submodule ℤ M where
  carrier := S
  zero_mem' := S.zero_mem
  add_mem' := S.add_mem
  smul_mem' n _ hx := by rw [← op_int_smul_eq_zsmul]; exact S.smul_mem (MulOpposite.op n) hx

/-- Canonical right `ℤ`-linear cast map `ℤ →ₗ[ℤᵐᵒᵖ] A`. -/
@[expose] def intCastRightLinearMap (A : Type*) [Ring A] [Module ℤᵐᵒᵖ A] :
    ℤ →ₗ[ℤᵐᵒᵖ] A where
  toFun := Int.cast
  map_add' := Int.cast_add
  map_smul' r n := by
    obtain ⟨k, rfl⟩ := MulOpposite.op_surjective r
    change ((MulOpposite.op k • n : ℤ) : A) = MulOpposite.op k • (n : A)
    rw [op_int_smul_eq_zsmul, op_int_smul_eq_zsmul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul,
      Int.cast_id]

/-- Underlying function of `intCastRightLinearMap`. -/
theorem intCastRightLinearMap_def (A : Type*) [Ring A] [Module ℤᵐᵒᵖ A] :
    (intCastRightLinearMap A : ℤ → A) = Int.cast := rfl

@[simp, grind =]
theorem intCastRightLinearMap_apply (A : Type*) [Ring A] [Module ℤᵐᵒᵖ A] (n : ℤ) :
    intCastRightLinearMap A n = (n : A) := rfl

end InternalHelpers

/-! ### 2. Minimal Rational Completeness Without Essentiality -/

section Example2_2

private theorem isPrime_span_int_prime (p : ℕ) [Fact p.Prime] :
    (Ideal.span {(p : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp Fact.out)

attribute [local instance] isPrime_span_int_prime

/-- Localization of `ℤ` at the prime ideal `(p)`. -/
abbrev ZLoc (p : ℕ) [Fact p.Prime] := Localization.AtPrime (Ideal.span {(p : ℤ)})

/-- Natural right `ℤ`-linear embedding
`ℤ →ₗ[ℤᵐᵒᵖ] Localization.AtPrime (Ideal.span {(p : ℤ)}) × ZMod p` sending `n` to `(n, 0)`. -/
@[expose] noncomputable def intToAtPrimeProdZMod (p : ℕ) [Fact p.Prime] :
    ℤ →ₗ[ℤᵐᵒᵖ] Localization.AtPrime (Ideal.span {(p : ℤ)}) × ZMod p :=
  (intCastRightLinearMap (ZLoc p)).prod 0

/-- Definitional unfolding of `intToAtPrimeProdZMod`. -/
theorem intToAtPrimeProdZMod_def (p : ℕ) [Fact p.Prime] :
    intToAtPrimeProdZMod p =
      (intCastRightLinearMap (Localization.AtPrime (Ideal.span {(p : ℤ)}))).prod 0 := rfl

@[simp, grind =]
theorem intToAtPrimeProdZMod_apply (p : ℕ) [Fact p.Prime] (n : ℤ) :
    intToAtPrimeProdZMod p n = ((n : Localization.AtPrime (Ideal.span {(p : ℤ)})), 0) := rfl

private theorem algebraMap_zloc_eq_cast (p : ℕ) [Fact p.Prime] (n : ℤ) :
    algebraMap ℤ (ZLoc p) n = (n : ZLoc p) :=
  map_intCast (algebraMap ℤ (ZLoc p)) n

private theorem op_int_smul_zloc (p : ℕ) [Fact p.Prime] (n : ℤ) (x : ZLoc p) :
    MulOpposite.op n • x = (n : ZLoc p) * x := by
  rw [op_int_smul_eq_zsmul, zsmul_eq_mul]

private theorem primeCompl_iff_not_dvd (p : ℕ) [Fact p.Prime] {n : ℤ} :
    n ∈ (Ideal.span {(p : ℤ)}).primeCompl ↔ ¬ ((p : ℤ) ∣ n) := by
  rw [Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton]

private theorem algebraMap_zloc_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (algebraMap ℤ (ZLoc p)) :=
  IsLocalization.injective (ZLoc p) (M := (Ideal.span {(p : ℤ)}).primeCompl) fun _ hx ↦
    mem_nonZeroDivisors_of_ne_zero fun h0 ↦
      ((primeCompl_iff_not_dvd p).mp hx) ⟨0, by simp [h0]⟩

/-- For every prime $p$, `intToAtPrimeProdZMod p` is injective. -/
theorem intToAtPrimeProdZMod_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (intToAtPrimeProdZMod p) := fun _ _ h ↦
  algebraMap_zloc_injective p <| by
    rw [algebraMap_zloc_eq_cast, algebraMap_zloc_eq_cast]
    exact congrArg Prod.fst h

/-- For every prime $p$, the image of $\mathbb{Z}$ inside $\mathbb{Z}_{(p)} \oplus \mathbb{Z}_p$
is not essential. -/
theorem not_isEssential_range_intToAtPrimeProdZMod (p : ℕ) [Fact p.Prime] :
    ¬ TauCeti.IsEssential (LinearMap.range (intToAtPrimeProdZMod p)) := by
  intro hess
  let S₀ : Submodule ℤᵐᵒᵖ (ZLoc p × ZMod p) := (⊥ : Submodule ℤᵐᵒᵖ (ZLoc p)).prod ⊤
  have hdisj : LinearMap.range (intToAtPrimeProdZMod p) ⊓ S₀ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨x, y⟩ ⟨⟨n, hn⟩, hx0, _⟩
    have hn1 : ((n : ZLoc p), (0 : ZMod p)) = (x, y) := by simpa using hn
    exact Prod.ext hx0 (Prod.mk.inj hn1).2.symm
  have h01 : ((0 : ZLoc p), (1 : ZMod p)) ∈ S₀ := ⟨rfl, Submodule.mem_top⟩
  rw [TauCeti.isEssential_iff.mp hess S₀ hdisj, Submodule.mem_bot] at h01
  exact one_ne_zero (Prod.mk.inj h01).2

/-- Consequently, $\mathbb{Z}_{(p)} \oplus \mathbb{Z}_p$ cannot serve as the rational hull of
$\mathbb{Z}$ under `intToAtPrimeProdZMod p`. -/
theorem isEmpty_atPrimeProdZMod_equiv_rationalHull (p : ℕ) [Fact p.Prime] :
    IsEmpty
      {e : (Localization.AtPrime (Ideal.span {(p : ℤ)}) × ZMod p) ≃ₗ[ℤᵐᵒᵖ]
          Module.RationalHull ℤᵐᵒᵖ ℤ //
        (e : (Localization.AtPrime (Ideal.span {(p : ℤ)}) × ZMod p) →ₗ[ℤᵐᵒᵖ]
            Module.RationalHull ℤᵐᵒᵖ ℤ) ∘ₗ
          intToAtPrimeProdZMod p = Module.rationalHullEmbed ℤᵐᵒᵖ ℤ} := by
  refine ⟨fun ⟨e, he⟩ ↦ not_isEssential_range_intToAtPrimeProdZMod p ?_⟩
  rw [← TauCeti.isEssential_map_equiv_iff e, ← LinearMap.range_comp, he]
  exact Module.isEssential_range_rationalHullEmbed ℤᵐᵒᵖ ℤ

private theorem smul_zloc_prod_zmod_eq_zero (p : ℕ) [Fact p.Prime]
    {n : ℤ} (hn : n ∈ (Ideal.span {(p : ℤ)}).primeCompl) {z : ZLoc p × ZMod p}
    (hz : MulOpposite.op n • z = 0) : z = 0 := by
  have h1 : MulOpposite.op n • z.1 = 0 := congrArg Prod.fst hz
  have h2 : MulOpposite.op n • z.2 = 0 := congrArg Prod.snd hz
  rw [op_int_smul_zloc, ← algebraMap_zloc_eq_cast p n] at h1
  rw [op_int_smul_eq_zsmul, zsmul_eq_mul] at h2
  have hu := IsLocalization.map_units (ZLoc p) ⟨n, hn⟩
  have hnz : (n : ZMod p) ≠ 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd n p).not.mpr ((primeCompl_iff_not_dvd p).mp hn)
  exact Prod.ext (hu.mul_right_eq_zero.mp h1) ((mul_eq_zero.mp h2).resolve_left hnz)

/-- For every prime $p$, $\mathbb{Z}_{(p)} \oplus \mathbb{Z}_p$ is rationally complete as a
right $\mathbb{Z}$-module. -/
theorem isRationallyComplete_atPrimeProdZMod (p : ℕ) [Fact p.Prime] :
    Module.IsRationallyComplete ℤᵐᵒᵖ
      (Localization.AtPrime (Ideal.span {(p : ℤ)}) × ZMod p) := by
  rw [Module.isRationallyComplete_iff]
  intro F _ _ g hg hden w
  have he₂ : g (0, 1) ≠ 0 := fun h0 ↦
    one_ne_zero (congrArg Prod.snd (hg (h0.trans (map_zero g).symm)))
  obtain ⟨r, ⟨⟨q, u⟩, hqu⟩, hre₂⟩ := Submodule.isDenseSubmodule_iff.mp hden w (g (0, 1)) he₂
  obtain ⟨n, rfl⟩ := MulOpposite.op_surjective r
  have hn : n ∈ (Ideal.span {(p : ℤ)}).primeCompl := by
    rw [primeCompl_iff_not_dvd]; intro hdvd; apply hre₂
    have hn0 : (n : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mpr hdvd
    have hsmul0 : MulOpposite.op n • ((0 : ZLoc p), (1 : ZMod p)) = 0 :=
      Prod.ext (by rw [Prod.smul_fst, op_int_smul_zloc, mul_zero]; rfl) (by
        change MulOpposite.op n • (1 : ZMod p) = 0
        rw [op_int_smul_eq_zsmul, zsmul_eq_mul, hn0, zero_mul])
    change MulOpposite.op n • g (0, 1) = 0; rw [← map_smul g, hsmul0, map_zero]
  let un := (IsLocalization.map_units (ZLoc p) ⟨n, hn⟩).unit
  have hnz : (n : ZMod p) ≠ 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd n p).not.mpr ((primeCompl_iff_not_dvd p).mp hn)
  let z₀ : ZLoc p × ZMod p := ((↑un⁻¹ : ZLoc p) * q, (n : ZMod p)⁻¹ * u)
  have hnz₀ : MulOpposite.op n • z₀ = (q, u) := Prod.ext (by
    change MulOpposite.op n • ((↑un⁻¹ : ZLoc p) * q) = q
    rw [op_int_smul_zloc, ← algebraMap_zloc_eq_cast p n,
      show algebraMap ℤ (ZLoc p) n = un from rfl, ← mul_assoc, Units.mul_inv, one_mul]) (by
    change MulOpposite.op n • ((n : ZMod p)⁻¹ * u) = u
    rw [op_int_smul_eq_zsmul, zsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hnz, one_mul])
  refine ⟨z₀, ?_⟩; by_contra hne
  obtain ⟨m, ⟨z', hz'⟩, hm0⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp
    hden.isEssential (g z₀ - w) (sub_ne_zero.mpr hne)
  have hgz' : g (MulOpposite.op n • z') = 0 := by
    have hnδ : MulOpposite.op n • (g z₀ - w) = 0 := by
      rw [smul_sub, ← map_smul g, hnz₀, hqu, sub_self]
    rw [map_smul g, hz', ← mul_smul, mul_comm (MulOpposite.op n) m, mul_smul, hnδ, smul_zero]
  have hz'0 := smul_zloc_prod_zmod_eq_zero p hn (hg (hgz'.trans (map_zero g).symm))
  rw [hz'0, map_zero] at hz'; exact hm0 hz'.symm

private theorem isDenseSubmodule_range_intToRat :
    (LinearMap.range (intCastRightLinearMap ℚ)).IsDenseSubmodule := by
  rw [Submodule.isDenseSubmodule_iff]
  intro q₁ q₂ hq₂
  refine ⟨MulOpposite.op (q₁.den : ℤ), ⟨q₁.num, ?_⟩, ?_⟩
  · change (q₁.num : ℚ) = MulOpposite.op (q₁.den : ℤ) • q₁
    rw [op_int_smul_eq_zsmul, zsmul_eq_mul, Int.cast_natCast, mul_comm, Rat.mul_den_eq_num]
  · rw [op_int_smul_eq_zsmul, zsmul_eq_mul, Int.cast_natCast]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr q₁.pos.ne') hq₂

private theorem injective_rat_intOp : Module.Injective ℤᵐᵒᵖ ℚ :=
  injective_intOp_of_baer (Module.Baer.of_divisible ℚ)

private theorem isRationallyComplete_rat_intOp : Module.IsRationallyComplete ℤᵐᵒᵖ ℚ :=
  let _ : Module.Injective ℤᵐᵒᵖ ℚ := injective_rat_intOp; inferInstance

private noncomputable def prodZModToAtPrime (p : ℕ) [Fact p.Prime] :
    (ℤ × ZMod p) →ₗ[ℤᵐᵒᵖ] ZLoc p × ZMod p :=
  LinearMap.prodMap (intCastRightLinearMap (ZLoc p)) LinearMap.id

private theorem isDenseSubmodule_range_prodZModToAtPrime (p : ℕ) [Fact p.Prime] :
    (LinearMap.range (prodZModToAtPrime p)).IsDenseSubmodule := by
  rw [Submodule.isDenseSubmodule_iff]
  rintro ⟨q₁, u₁⟩ z₂ hz₂
  obtain ⟨⟨m, s⟩, hms⟩ := IsLocalization.surj (Ideal.span {(p : ℤ)}).primeCompl q₁
  refine ⟨MulOpposite.op (s : ℤ), ⟨(m, MulOpposite.op (s : ℤ) • u₁), Prod.ext ?_ rfl⟩,
    fun h0 ↦ hz₂ (smul_zloc_prod_zmod_eq_zero p s.2 h0)⟩
  change (m : ZLoc p) = MulOpposite.op (s : ℤ) • q₁
  rw [op_int_smul_zloc, mul_comm, ← algebraMap_zloc_eq_cast p (s : ℤ),
    hms, ← algebraMap_zloc_eq_cast p m]

private theorem not_injective_rat_to_zloc_prod_zmod (p : ℕ) [Fact p.Prime]
    (f : ℚ →ₗ[ℤᵐᵒᵖ] ZLoc p × ZMod p) (hf : Function.Injective f) : False := by
  have hp : p.Prime := Fact.out
  have hf12 : (f 1).2 = 0 := by
    have hdiv : (1 : ℚ) = MulOpposite.op (p : ℤ) • (p : ℚ)⁻¹ := by
      rw [op_int_smul_eq_zsmul, zsmul_eq_mul, Int.cast_natCast,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero)]
    conv_lhs => rw [hdiv, map_smul]
    change MulOpposite.op (p : ℤ) • (f (p : ℚ)⁻¹).2 = 0
    rw [op_int_smul_eq_zsmul, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  have hz0 : (f 1).1 ≠ 0 := fun h0 ↦
    one_ne_zero (hf ((Prod.ext h0 hf12).trans (map_zero f).symm))
  obtain ⟨⟨m, s⟩, hms⟩ := IsLocalization.surj (Ideal.span {(p : ℤ)}).primeCompl (f 1).1
  have hm0 : m ≠ 0 := fun h0 ↦ hz0 ((IsLocalization.map_units (ZLoc p) s).mul_right_eq_zero.mp
    (by rw [mul_comm, hms, h0, map_zero]))
  let k : ℕ := m.natAbs + 1
  have hdivk : (1 : ℚ) = MulOpposite.op ((p : ℤ) ^ k) • ((p : ℚ) ^ k)⁻¹ := by
    rw [op_int_smul_eq_zsmul, zsmul_eq_mul]
    push_cast; exact (mul_inv_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero))).symm
  have hzw : (f 1).1 = (((p : ℤ) ^ k : ℤ) : ZLoc p) * (f ((p : ℚ) ^ k)⁻¹).1 := by
    have he1 : f 1 = MulOpposite.op ((p : ℤ) ^ k) • f ((p : ℚ) ^ k)⁻¹ := by
      conv_lhs => rw [hdivk, map_smul]
    have h1 := congrArg Prod.fst he1
    rwa [Prod.smul_fst, op_int_smul_zloc] at h1
  obtain ⟨⟨m', s'⟩, hms'⟩ :=
    IsLocalization.surj (Ideal.span {(p : ℤ)}).primeCompl (f ((p : ℚ) ^ k)⁻¹).1
  have heq_int : (s' : ℤ) * m = (s : ℤ) * ((p : ℤ) ^ k * m') :=
    algebraMap_zloc_injective p <| by
      rw [map_mul, map_mul, map_mul, ← hms, ← hms', hzw,
        ← algebraMap_zloc_eq_cast p ((p : ℤ) ^ k)]
      ring
  have hdvd_nat : p ^ k ∣ (s' : ℤ).natAbs * m.natAbs := ⟨(s : ℤ).natAbs * m'.natAbs, by
    have habs := congrArg Int.natAbs heq_int
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow,
      Int.natAbs_natCast] at habs
    linarith⟩
  have hnotdvd_s' : ¬ (p ∣ (s' : ℤ).natAbs) := fun hdvd ↦
    ((primeCompl_iff_not_dvd p).mp s'.2) (Int.ofNat_dvd_left.mpr hdvd)
  have hdvd_m : p ^ k ∣ m.natAbs :=
    ((hp.coprime_iff_not_dvd.mpr hnotdvd_s').pow_left k).dvd_of_dvd_mul_left hdvd_nat
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hm0) hdvd_m)
    (not_le_of_gt ((Nat.lt_succ_self m.natAbs).trans_le (Nat.lt_pow_self hp.one_lt).le))

/-- For every prime $p$, $\mathbb{Z}_{(p)} \oplus \mathbb{Z}_p$ is minimal rationally complete
over the image of $\mathbb{Z}$ under `intToAtPrimeProdZMod p`. -/
theorem minimal_isRationallyComplete_atPrimeProdZMod (p : ℕ) [Fact p.Prime] :
    ∀ K : Submodule ℤᵐᵒᵖ (Localization.AtPrime (Ideal.span {(p : ℤ)}) × ZMod p),
      LinearMap.range (intToAtPrimeProdZMod p) ≤ K →
      Module.IsRationallyComplete ℤᵐᵒᵖ K → K = ⊤ := by
  have hp : p.Prime := Fact.out
  intro K hrange hK_rc
  let S₀ : Submodule ℤᵐᵒᵖ (ZLoc p × ZMod p) := (⊥ : Submodule ℤᵐᵒᵖ (ZLoc p)).prod ⊤
  by_cases hdisj : K ⊓ S₀ = ⊥
  · exfalso
    let jK : ℤ →ₗ[ℤᵐᵒᵖ] K := (intToAtPrimeProdZMod p).codRestrict K fun n ↦ hrange ⟨n, rfl⟩
    have hjK_inj : Function.Injective jK := fun _ _ h ↦
      intToAtPrimeProdZMod_injective p (congrArg Subtype.val h)
    have hjK_den : (LinearMap.range jK).IsDenseSubmodule := by
      rw [Submodule.isDenseSubmodule_iff]
      rintro ⟨x, hxK⟩ ⟨y, hyK⟩ hy0
      have hy1 : y.1 ≠ 0 := fun hy_zero ↦ hy0 <| Subtype.ext <| by
        have hy_mem : y ∈ K ⊓ S₀ := ⟨hyK, hy_zero, Submodule.mem_top⟩
        rwa [hdisj, Submodule.mem_bot] at hy_mem
      obtain ⟨⟨m, s⟩, hms⟩ := IsLocalization.surj (Ideal.span {(p : ℤ)}).primeCompl x.1
      refine ⟨MulOpposite.op ((p : ℤ) * (s : ℤ)), ⟨(p : ℤ) * m, Subtype.ext ?_⟩, fun h0 ↦ ?_⟩
      · have hx1 :
            MulOpposite.op ((p : ℤ) * (s : ℤ)) • x.1 = (((p : ℤ) * m : ℤ) : ZLoc p) := by
          rw [op_int_smul_zloc, mul_comm,
            ← algebraMap_zloc_eq_cast p ((p : ℤ) * (s : ℤ)),
            ← algebraMap_zloc_eq_cast p ((p : ℤ) * m), map_mul, map_mul]
          calc x.1 * (algebraMap ℤ _ (p : ℤ) * algebraMap ℤ _ (s : ℤ)) =
                (x.1 * algebraMap ℤ _ (s : ℤ)) * algebraMap ℤ _ (p : ℤ) := by ring
            _ = algebraMap ℤ _ (p : ℤ) * algebraMap ℤ _ m := by rw [hms, mul_comm]
        have hx2 : MulOpposite.op ((p : ℤ) * (s : ℤ)) • x.2 = 0 := by
          rw [op_int_smul_eq_zsmul, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
            ZMod.natCast_self, zero_mul, zero_mul]
        exact (Prod.ext hx1 hx2).symm
      · have hy_fst : (MulOpposite.op ((p : ℤ) * (s : ℤ)) • y).1 = 0 :=
          congrArg (fun z : K ↦ z.1.1) h0
        rw [Prod.smul_fst, op_int_smul_zloc,
          ← algebraMap_zloc_eq_cast p ((p : ℤ) * (s : ℤ))] at hy_fst
        have hs0 : (s : ℤ) ≠ 0 := fun hsz ↦
          ((primeCompl_iff_not_dvd p).mp s.2) ⟨0, by simp [hsz]⟩
        have hps0 : algebraMap ℤ (ZLoc p) ((p : ℤ) * (s : ℤ)) ≠ 0 := fun h0' ↦
          mul_ne_zero (Int.natCast_ne_zero.mpr hp.ne_zero) hs0
            (algebraMap_zloc_injective p (h0'.trans (map_zero _).symm))
        exact hy1 ((mul_eq_zero.mp hy_fst).resolve_left hps0)
    let eK := rationalHullEquivOfDense hK_rc hjK_inj hjK_den
    let eRat := rationalHullEquivOfDense isRationallyComplete_rat_intOp Int.cast_injective
      isDenseSubmodule_range_intToRat
    exact not_injective_rat_to_zloc_prod_zmod p (K.subtype ∘ₗ (eRat.symm.trans eK).toLinearMap)
      (K.injective_subtype.comp (eRat.symm.trans eK).injective)
  · obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).mp hdisj
    have hz1 : z.1 = 0 := hz.2.1
    have hz2 : z.2 ≠ 0 := fun h0 ↦ hz0 (Prod.ext hz1 h0)
    have h01 : ((0 : ZLoc p), (1 : ZMod p)) ∈ K := by
      let u : ℤ := ((z.2)⁻¹.val : ℤ)
      have hmul : MulOpposite.op u • z = (0, (1 : ZMod p)) := Prod.ext
        (by rw [Prod.smul_fst, hz1, op_int_smul_zloc, mul_zero])
        (by rw [Prod.smul_snd, op_int_smul_eq_zsmul, zsmul_eq_mul, Int.cast_natCast,
              ZMod.natCast_zmod_val, inv_mul_cancel₀ hz2])
      exact hmul ▸ K.smul_mem (MulOpposite.op u) hz.1
    have hL_le : LinearMap.range (prodZModToAtPrime p) ≤ K := by
      rintro _ ⟨⟨n, u⟩, rfl⟩
      have hn0 : ((n : ZLoc p), (0 : ZMod p)) ∈ K := hrange ⟨n, rfl⟩
      have h0u : ((0 : ZLoc p), u) ∈ K := by
        have hmul : MulOpposite.op (u.val : ℤ) • ((0 : ZLoc p), (1 : ZMod p)) = (0, u) :=
          Prod.ext (by rw [Prod.smul_fst, op_int_smul_zloc, mul_zero]) (by
            rw [Prod.smul_snd, op_int_smul_eq_zsmul, zsmul_eq_mul, Int.cast_natCast,
              ZMod.natCast_zmod_val, mul_one])
        exact hmul ▸ K.smul_mem (MulOpposite.op (u.val : ℤ)) h01
      simpa [prodZModToAtPrime] using K.add_mem hn0 h0u
    have hK_den : (LinearMap.range K.subtype).IsDenseSubmodule := by
      rw [Submodule.range_subtype]
      exact (isDenseSubmodule_range_prodZModToAtPrime p).mono hL_le
    have hsurj := hK_rc.surjective_of_isDenseSubmodule_range K.subtype K.injective_subtype hK_den
    exact eq_top_iff.mpr fun x _ ↦ by obtain ⟨y, hy⟩ := hsurj x; exact hy ▸ y.2

end Example2_2

/-! ### 3. Relative Density Without Essentiality -/

section Remark342

/-- For every prime $p$, the first factor $\mathbb{Z}_p \oplus \{0\}$ is $\mathbb{Z}$-dense in
$\mathbb{Z}_p \oplus \mathbb{Z}_p$. -/
theorem isRelDense_range_inl_zmod_int (p : ℕ) [Fact p.Prime] :
    (LinearMap.range (LinearMap.inl ℤᵐᵒᵖ (ZMod p) (ZMod p))).IsRelDense ℤ := by
  have hp : p.Prime := Fact.out
  rw [Submodule.isRelDense_iff]
  rintro ⟨u, v⟩ x hx0
  refine ⟨MulOpposite.op (p : ℤ), ⟨MulOpposite.op (p : ℤ) • u, Prod.ext rfl ?_⟩, ?_⟩
  · symm; change MulOpposite.op (p : ℤ) • v = 0
    rw [op_int_smul_eq_zsmul, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  · rw [op_int_smul_eq_zsmul, zsmul_eq_mul]
    exact mul_ne_zero (Int.natCast_ne_zero.mpr hp.ne_zero) hx0

/-- For every prime $p$, the first factor $\mathbb{Z}_p \oplus \{0\}$ is not essential in
$\mathbb{Z}_p \oplus \mathbb{Z}_p$. -/
theorem not_isEssential_range_inl_zmod (p : ℕ) [Fact p.Prime] :
    ¬ TauCeti.IsEssential (LinearMap.range (LinearMap.inl ℤᵐᵒᵖ (ZMod p) (ZMod p))) := by
  intro hess
  have hdisj : LinearMap.range (LinearMap.inl ℤᵐᵒᵖ (ZMod p) (ZMod p)) ⊓
      LinearMap.range (LinearMap.inr ℤᵐᵒᵖ (ZMod p) (ZMod p)) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨u, v⟩ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact Prod.ext (Prod.mk.inj hb).1.symm (Prod.mk.inj ha).2.symm
  have h01 : ((0 : ZMod p), (1 : ZMod p)) ∈
      LinearMap.range (LinearMap.inr ℤᵐᵒᵖ (ZMod p) (ZMod p)) := ⟨1, rfl⟩
  rw [TauCeti.isEssential_iff.mp hess _ hdisj, Submodule.mem_bot] at h01
  exact one_ne_zero (Prod.mk.inj h01).2

/-- The first factor $\mathbb{Z}_p \oplus \{0\}$ is not $\mathbb{Z}_p$-dense in
$\mathbb{Z}_p \oplus \mathbb{Z}_p$, showing why relative density requires $\mathbb{Z}$ as test
module. -/
theorem not_isRelDense_range_inl_zmod_zmod (p : ℕ) [Fact p.Prime] :
    ¬ (LinearMap.range (LinearMap.inl ℤᵐᵒᵖ (ZMod p) (ZMod p))).IsRelDense (ZMod p) := by
  intro hden
  obtain ⟨r, ⟨u, hu⟩, hr1⟩ :=
    Submodule.isRelDense_iff.mp hden ((0 : ZMod p), (1 : ZMod p)) (1 : ZMod p) one_ne_zero
  obtain ⟨n, rfl⟩ := MulOpposite.op_surjective r
  exact hr1 (Prod.mk.inj hu).2.symm

end Remark342

/-! ### 4. Rational Hulls of Quasi-Continuous, Quasi-Injective, and Extending Modules -/

section Permanence

/-- If $M$ is a quasi-continuous right $R$-module, then its rational hull $\widetilde{E}(M)$ is
also quasi-continuous. -/
theorem rationalHull_isQuasiContinuous {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] [Small.{v} Rᵐᵒᵖ] (h : Module.IsQuasiContinuous Rᵐᵒᵖ M) :
    Module.IsQuasiContinuous Rᵐᵒᵖ (Module.RationalHull Rᵐᵒᵖ M) :=
  @Module.IsQuasiContinuous.rationalHull Rᵐᵒᵖ M _ _ _ _ h

/-- If $M$ is a quasi-injective right $R$-module, then its rational hull $\widetilde{E}(M)$ is also
quasi-injective. -/
theorem rationalHull_isQuasiInjective {R M : Type u} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (h : Module.IsQuasiInjective Rᵐᵒᵖ M) :
    Module.IsQuasiInjective Rᵐᵒᵖ (Module.RationalHull Rᵐᵒᵖ M) :=
  @Module.IsQuasiInjective.rationalHull Rᵐᵒᵖ M _ _ _ h

/-- If $M$ is an extending right $R$-module, then its rational hull $\widetilde{E}(M)$ is also
extending. -/
theorem rationalHull_isExtending {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] [Small.{v} Rᵐᵒᵖ] (h : Module.IsExtending Rᵐᵒᵖ M) :
    Module.IsExtending Rᵐᵒᵖ (Module.RationalHull Rᵐᵒᵖ M) :=
  @Module.IsExtending.rationalHull Rᵐᵒᵖ M _ _ _ _ h

/-- If $M$ is an injective right $R$-module, then `Module.rationalHullEmbed Rᵐᵒᵖ M` is
bijective. -/
theorem bijective_rationalHullEmbed_of_injective {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] [Small.{v} Rᵐᵒᵖ] (h : Module.Injective Rᵐᵒᵖ M) :
    Function.Bijective (Module.rationalHullEmbed Rᵐᵒᵖ M) :=
  let _ : Module.Injective Rᵐᵒᵖ M := h
  Module.isRationallyComplete_iff_bijective_rationalHullEmbed.mp inferInstance

/-- Canonical $R^{\mathrm{op}}$-linear equivalence $M \simeq \widetilde{E}(M)$ for an injective
right $R$-module $M$. -/
@[expose] noncomputable def equivRationalHullOfInjective {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module Rᵐᵒᵖ M] [Small.{v} Rᵐᵒᵖ] (h : Module.Injective Rᵐᵒᵖ M) :
    M ≃ₗ[Rᵐᵒᵖ] Module.RationalHull Rᵐᵒᵖ M :=
  LinearEquiv.ofBijective (Module.rationalHullEmbed Rᵐᵒᵖ M)
    (bijective_rationalHullEmbed_of_injective h)

@[simp]
theorem equivRationalHullOfInjective_apply {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] [Small.{v} Rᵐᵒᵖ] (h : Module.Injective Rᵐᵒᵖ M) (m : M) :
    equivRationalHullOfInjective h m = Module.rationalHullEmbed Rᵐᵒᵖ M m := rfl

@[simp]
theorem equivRationalHullOfInjective_symm_apply_embed {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module Rᵐᵒᵖ M] [Small.{v} Rᵐᵒᵖ] (h : Module.Injective Rᵐᵒᵖ M) (m : M) :
    (equivRationalHullOfInjective h).symm (Module.rationalHullEmbed Rᵐᵒᵖ M m) = m :=
  (equivRationalHullOfInjective h).symm_apply_apply m

end Permanence

/-! ### 5. Converse Counterexamples: `ℤ`, Upper-Triangular Matrices, and `ℤ^{(ℕ)}` -/

section Example2_18_i

/-- Canonical right `ℤ`-linear equivalence $\widetilde{E}(\mathbb{Z}) \simeq \mathbb{Q}$. -/
noncomputable def rationalHullIntEquivRat : Module.RationalHull ℤᵐᵒᵖ ℤ ≃ₗ[ℤᵐᵒᵖ] ℚ :=
  rationalHullEquivOfDense isRationallyComplete_rat_intOp Int.cast_injective
    isDenseSubmodule_range_intToRat

@[simp]
theorem rationalHullIntEquivRat_apply_embed (n : ℤ) :
    rationalHullIntEquivRat (Module.rationalHullEmbed ℤᵐᵒᵖ ℤ n) = (n : ℚ) :=
  rationalHullEquivOfDense_apply_rationalHullEmbed isRationallyComplete_rat_intOp
    Int.cast_injective isDenseSubmodule_range_intToRat n

@[simp]
theorem rationalHullIntEquivRat_comp_embed :
    (rationalHullIntEquivRat : Module.RationalHull ℤᵐᵒᵖ ℤ →ₗ[ℤᵐᵒᵖ] ℚ) ∘ₗ
      Module.rationalHullEmbed ℤᵐᵒᵖ ℤ = intCastRightLinearMap ℚ :=
  LinearMap.ext rationalHullIntEquivRat_apply_embed

/-- $\widetilde{E}(\mathbb{Z})$ is injective as a right $\mathbb{Z}$-module. -/
theorem injective_rationalHull_int :
    Module.Injective ℤᵐᵒᵖ (Module.RationalHull ℤᵐᵒᵖ ℤ) :=
  Module.Injective.of_leftInverse injective_rat_intOp
    rationalHullIntEquivRat.toLinearMap rationalHullIntEquivRat.symm.toLinearMap
    rationalHullIntEquivRat.symm_apply_apply

/-- $\widetilde{E}(\mathbb{Z})$ is quasi-injective as a right $\mathbb{Z}$-module. -/
theorem isQuasiInjective_rationalHull_int :
    Module.IsQuasiInjective ℤᵐᵒᵖ (Module.RationalHull ℤᵐᵒᵖ ℤ) :=
  let _ : Module.Injective ℤᵐᵒᵖ (Module.RationalHull ℤᵐᵒᵖ ℤ) := injective_rationalHull_int
  inferInstance

/-- $\mathbb{Z}$ is not quasi-injective as a right $\mathbb{Z}$-module. -/
theorem not_isQuasiInjective_int : ¬ Module.IsQuasiInjective ℤᵐᵒᵖ ℤ := by
  intro hqi
  apply Module.not_isQuasiInjective_int_int
  rw [Module.isQuasiInjective_iff]
  intro K
  rw [LinearMap.isRelInjective_iff]
  intro g
  let gop : submoduleIntToOp K →ₗ[ℤᵐᵒᵖ] ℤ :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun r x ↦ by
        obtain ⟨n, rfl⟩ := MulOpposite.op_surjective r
        change g ⟨(MulOpposite.op n • x).1, (MulOpposite.op n • x).2⟩ =
          MulOpposite.op n • g ⟨x.1, x.2⟩
        have hx : (⟨(MulOpposite.op n • x).1, (MulOpposite.op n • x).2⟩ : K) =
            n • ⟨x.1, x.2⟩ := Subtype.ext (op_int_smul_eq_zsmul n x.1)
        rw [hx, map_zsmul, op_int_smul_eq_zsmul] }
  obtain ⟨fop, hfop⟩ := (LinearMap.isRelInjective_iff _ _).mp
    (hqi.isRelInjective_subtype (submoduleIntToOp K)) gop
  refine ⟨{
    toFun := fop
    map_add' := fop.map_add
    map_smul' := fun n x ↦ by
      rw [RingHom.id_apply, ← op_int_smul_eq_zsmul, ← op_int_smul_eq_zsmul, fop.map_smul] },
    LinearMap.ext fun x ↦ LinearMap.congr_fun hfop ⟨x.1, x.2⟩⟩

end Example2_18_i

section Example2_18_ii

/-- Subring of $2 \times 2$ upper-triangular matrices over a field $F$. -/
@[expose] def upperTriangularTwoSubring (F : Type u) [Field F] :
    Subring (Matrix (Fin 2) (Fin 2) F) where
  carrier := {A : Matrix (Fin 2) (Fin 2) F | A 1 0 = 0}
  mul_mem' {A B} hA hB := by
    change (A * B) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, hA, hB, zero_mul, mul_zero, add_zero]
  one_mem' := rfl
  add_mem' {A B} hA hB := by change A 1 0 + B 1 0 = 0; rw [hA, hB, add_zero]
  zero_mem' := rfl
  neg_mem' {A} hA := by change -A 1 0 = 0; rw [hA, neg_zero]

/-- Carrier characterization of `upperTriangularTwoSubring`. -/
theorem upperTriangularTwoSubring_def (F : Type u) [Field F] :
    (upperTriangularTwoSubring F : Set (Matrix (Fin 2) (Fin 2) F)) =
      {A : Matrix (Fin 2) (Fin 2) F | A 1 0 = 0} := rfl

@[simp, grind =]
theorem mem_upperTriangularTwoSubring_iff {F : Type u} [Field F]
    {A : Matrix (Fin 2) (Fin 2) F} :
    A ∈ upperTriangularTwoSubring F ↔ A 1 0 = 0 := Iff.rfl

/-- Scoped right `upperTriangularTwoSubring F`-module action on `Matrix (Fin 2) (Fin 2) F` by
right matrix multiplication. -/
scoped instance instModuleUpperTriangularTwoOpMatrix (F : Type u) [Field F] :
    Module (upperTriangularTwoSubring F)ᵐᵒᵖ (Matrix (Fin 2) (Fin 2) F) :=
  Module.compHom (Matrix (Fin 2) (Fin 2) F) (upperTriangularTwoSubring F).subtype.op

@[simp]
theorem op_smul_matrix_eq_mul {F : Type u} [Field F]
    (x : upperTriangularTwoSubring F) (A : Matrix (Fin 2) (Fin 2) F) :
    MulOpposite.op x • A = A * x.1 := rfl

/-- Canonical right-linear inclusion of `upperTriangularTwoSubring F` into
`Matrix (Fin 2) (Fin 2) F`. -/
@[expose] def upperTriangularTwoEmbed (F : Type u) [Field F] :
    upperTriangularTwoSubring F →ₗ[(upperTriangularTwoSubring F)ᵐᵒᵖ] Matrix (Fin 2) (Fin 2) F where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_smul' r _ := by obtain ⟨_, rfl⟩ := MulOpposite.op_surjective r; rfl

/-- Underlying function of `upperTriangularTwoEmbed`. -/
theorem upperTriangularTwoEmbed_def (F : Type u) [Field F] :
    (upperTriangularTwoEmbed F : upperTriangularTwoSubring F → Matrix (Fin 2) (Fin 2) F) =
      Subtype.val := rfl

@[simp]
theorem upperTriangularTwoEmbed_apply {F : Type u} [Field F] (x : upperTriangularTwoSubring F) :
    upperTriangularTwoEmbed F x = x.1 := rfl

/-- `upperTriangularTwoEmbed F` is injective. -/
theorem upperTriangularTwoEmbed_injective (F : Type u) [Field F] :
    Function.Injective (upperTriangularTwoEmbed F) :=
  Subtype.val_injective

/-- The upper-triangular subring is dense inside $M_2(F)$ as a right module over itself. -/
theorem isDenseSubmodule_range_upperTriangularTwoEmbed (F : Type u) [Field F] :
    (LinearMap.range (upperTriangularTwoEmbed F)).IsDenseSubmodule := by
  rw [Submodule.isDenseSubmodule_iff]
  intro A B hB
  have hex : ∃ i j : Fin 2, B i j ≠ 0 := by
    by_contra! h0; exact hB (Matrix.ext fun i j ↦ h0 i j)
  obtain ⟨i, j, hij⟩ := hex
  let rMat : Matrix (Fin 2) (Fin 2) F := Matrix.of fun a b ↦ if a = j ∧ b = 1 then 1 else 0
  have hr_mem : rMat ∈ upperTriangularTwoSubring F := by
    rw [mem_upperTriangularTwoSubring_iff]; simp [rMat]
  refine ⟨MulOpposite.op ⟨rMat, hr_mem⟩, ⟨⟨A * rMat, ?_⟩, rfl⟩, fun h0 ↦ hij ?_⟩
  · rw [mem_upperTriangularTwoSubring_iff, Matrix.mul_apply, Fin.sum_univ_two]
    have h00 : rMat 0 0 = 0 := by simp [rMat]
    rw [h00, hr_mem, mul_zero, mul_zero, add_zero]
  · have hmul : (B * rMat) i 1 = 0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M i 1) h0
    rw [Matrix.mul_apply, Fin.sum_univ_two] at hmul
    fin_cases j <;> simp_all [rMat]

private def upperTriElem {F : Type u} [Field F] (a b d : F) : upperTriangularTwoSubring F :=
  ⟨Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then 0 else d),
    by simp [mem_upperTriangularTwoSubring_iff]⟩

private lemma upperTriElem_eq {F : Type u} [Field F] (x : upperTriangularTwoSubring F) :
    x = upperTriElem (x.1 0 0) (x.1 0 1) (x.1 1 1) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [upperTriElem, mem_upperTriangularTwoSubring_iff.mp x.2]

private lemma upperTriElem_mul {F : Type u} [Field F] (a₁ b₁ d₁ a₂ b₂ d₂ : F) :
    upperTriElem a₁ b₁ d₁ * upperTriElem a₂ b₂ d₂ =
      upperTriElem (a₁ * a₂) (a₁ * b₂ + b₁ * d₂) (d₁ * d₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [upperTriElem, Matrix.mul_apply, Fin.sum_univ_two]

private lemma upperTriElem_add {F : Type u} [Field F] (a₁ b₁ d₁ a₂ b₂ d₂ : F) :
    upperTriElem a₁ b₁ d₁ + upperTriElem a₂ b₂ d₂ =
      upperTriElem (a₁ + a₂) (b₁ + b₂) (d₁ + d₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [upperTriElem]

private lemma upperTriElem_zero {F : Type u} [Field F] : (upperTriElem (0 : F) 0 0) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

section UpperTriInjectiveHelpers

private local instance instModuleUpperTriOpFinTwo (F : Type u) [Field F] :
    Module (upperTriangularTwoSubring F)ᵐᵒᵖ (Fin 2 → F) where
  smul r u := Matrix.vecMul u r.unop.1
  one_smul u := Matrix.vecMul_one u
  mul_smul r s u := (Matrix.vecMul_vecMul u s.unop.1 r.unop.1).symm
  smul_zero _ := Matrix.zero_vecMul _
  smul_add r u v := Matrix.add_vecMul r.unop.1 u v
  add_smul r s u := Matrix.vecMul_add r.unop.1 s.unop.1 u
  zero_smul u := Matrix.vecMul_zero u

private noncomputable def matrixEquivProdFinTwo (F : Type u) [Field F] :
    Matrix (Fin 2) (Fin 2) F ≃ₗ[(upperTriangularTwoSubring F)ᵐᵒᵖ]
      ((Fin 2 → F) × (Fin 2 → F)) where
  toFun M := (M.row 0, M.row 1)
  invFun p := Matrix.of fun i j ↦ if i = 0 then p.1 j else p.2 j
  left_inv M := Matrix.ext fun i _ ↦ by fin_cases i <;> rfl
  right_inv _ := Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)
  map_add' _ _ := rfl
  map_smul' r _ := by
    obtain ⟨_, rfl⟩ := MulOpposite.op_surjective r
    exact Prod.ext (Matrix.row_mul_eq_vecMul_row (i := 0)) (Matrix.row_mul_eq_vecMul_row (i := 1))

private lemma finTwo_smul_0 {F : Type u} [Field F] (u : Fin 2 → F)
    (x : upperTriangularTwoSubring F) : (MulOpposite.op x • u) 0 = u 0 * x.1 0 0 := by
  change Matrix.vecMul u x.1 0 = _
  rw [Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two]
  simp [mem_upperTriangularTwoSubring_iff.mp x.2]

private lemma finTwo_smul_1 {F : Type u} [Field F] (u : Fin 2 → F)
    (x : upperTriangularTwoSubring F) :
    (MulOpposite.op x • u) 1 = u 0 * x.1 0 1 + u 1 * x.1 1 1 := by
  change Matrix.vecMul u x.1 1 = _; rw [Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two]; rfl

private lemma fin2_fun_ext {α : Type*} {f g : Fin 2 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) : f = g :=
  funext fun j ↦ by fin_cases j <;> assumption

private lemma injective_finTwo_upperTri (F : Type u) [Field F] :
    Module.Injective (upperTriangularTwoSubring F)ᵐᵒᵖ (Fin 2 → F) := by
  classical
  rw [Module.injective_iff_forall_isBaerMultiplier]
  intro I α
  let e₀₀ : upperTriangularTwoSubring F := upperTriElem 1 0 0
  let e₀₁ : upperTriangularTwoSubring F := upperTriElem 0 1 0
  let scl : F → upperTriangularTwoSubring F := fun c ↦ upperTriElem c 0 c
  let ut0 : F × F → upperTriangularTwoSubring F := fun v ↦ upperTriElem 0 v.1 v.2
  have hut0_add : ∀ u v : F × F, ut0 (u + v) = ut0 u + ut0 v := fun u v ↦ by
    dsimp only [ut0]; rw [upperTriElem_add, zero_add]; rfl
  have hut0_smul : ∀ (c : F) (v : F × F), ut0 (c • v) = ut0 v * scl c := fun c v ↦ by
    dsimp only [ut0, scl]; rw [upperTriElem_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [upperTriElem, mul_comm]
  have hα_mul : ∀ {x : upperTriangularTwoSubring F} (hx : MulOpposite.op x ∈ I)
      (y : upperTriangularTwoSubring F),
      α ⟨MulOpposite.op (x * y), I.smul_mem (MulOpposite.op y) hx⟩ =
        MulOpposite.op y • α ⟨MulOpposite.op x, hx⟩ := fun {x} hx y ↦ by
    exact (congrArg α (Subtype.ext rfl :
      (⟨MulOpposite.op (x * y), I.smul_mem (MulOpposite.op y) hx⟩ : I) =
        MulOpposite.op y • ⟨MulOpposite.op x, hx⟩)).trans (α.map_smul _ _)
  have hα_0 : ∀ {x : upperTriangularTwoSubring F} (hx : MulOpposite.op x ∈ I),
      x.1 0 0 = 0 → α ⟨MulOpposite.op x, hx⟩ 0 = 0 := fun {x} hx hx00 ↦ by
    have hmul : x * e₀₀ = 0 := by
      rw [upperTriElem_eq x, hx00, upperTriElem_mul]; simp [upperTriElem_zero]
    have h := congrFun (hα_mul hx e₀₀) 0
    have hz : (⟨MulOpposite.op (x * e₀₀), I.smul_mem (MulOpposite.op e₀₀) hx⟩ : I) = 0 :=
      Subtype.ext (congrArg MulOpposite.op hmul)
    rw [hz, map_zero, finTwo_smul_0] at h
    exact (by simpa [e₀₀, upperTriElem] using h.symm : α ⟨MulOpposite.op x, hx⟩ 0 = 0)
  let W : Submodule F (F × F) :=
    { carrier := {v : F × F | MulOpposite.op (ut0 v) ∈ I}
      zero_mem' := by simp [ut0, upperTriElem_zero]
      add_mem' := fun {u v} hu hv ↦ by
        change MulOpposite.op (ut0 (u + v)) ∈ I
        rw [hut0_add, MulOpposite.op_add]; exact I.add_mem hu hv
      smul_mem' := fun c {v} hv ↦ by
        change MulOpposite.op (ut0 (c • v)) ∈ I
        rw [hut0_smul]; exact I.smul_mem (MulOpposite.op (scl c)) hv }
  let φ : W →ₗ[F] F :=
    { toFun := fun v ↦ α ⟨MulOpposite.op (ut0 v.1), v.2⟩ 1
      map_add' := fun u v ↦ by
        have hmk : (⟨MulOpposite.op (ut0 (u + v).1), (u + v).2⟩ : I) =
            ⟨MulOpposite.op (ut0 u.1), u.2⟩ + ⟨MulOpposite.op (ut0 v.1), v.2⟩ :=
          Subtype.ext (by change MulOpposite.op (ut0 (u.1 + v.1)) = _; rw [hut0_add]; rfl)
        exact congrFun ((congrArg α hmk).trans (α.map_add _ _)) 1
      map_smul' := fun c v ↦ by
        have h1 := congrFun (hα_mul v.2 (scl c)) 1
        have hmk : (⟨MulOpposite.op (ut0 v.1 * scl c), I.smul_mem _ v.2⟩ : I) =
            ⟨MulOpposite.op (ut0 (c • v).1), (c • v).2⟩ :=
          Subtype.ext (congrArg MulOpposite.op (hut0_smul c v.1).symm)
        rw [hmk, finTwo_smul_1, hα_0 v.2 rfl, zero_mul, zero_add] at h1
        simpa [scl, upperTriElem, mul_comm] using h1 }
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend φ
  let τ₀ : F := ψ (1, 0)
  let τ₁ : F := ψ (0, 1)
  have hτ : ∀ v : W, φ v = v.1.1 * τ₀ + v.1.2 * τ₁ := fun v ↦ by
    have hv : v.1 = v.1.1 • (1, 0) + v.1.2 • (0, 1) := Prod.ext (by simp) (by simp)
    calc φ v = ψ v.1 := (LinearMap.congr_fun hψ v).symm
      _ = ψ (v.1.1 • (1, 0) + v.1.2 • (0, 1)) := congrArg ψ hv
      _ = v.1.1 * τ₀ + v.1.2 * τ₁ := by rw [map_add, map_smul, map_smul]; rfl
  let σ : Fin 2 → F := fun j ↦ if j = 0 then τ₀ else τ₁
  refine ⟨σ, fun ⟨y, hyI⟩ ↦ ?_⟩
  obtain ⟨y', rfl⟩ := MulOpposite.op_surjective y
  by_cases h00 : ∃ x₀ : upperTriangularTwoSubring F, MulOpposite.op x₀ ∈ I ∧ x₀.1 0 0 ≠ 0
  · obtain ⟨x₀, hx₀I, hx₀0⟩ := h00
    have he₀₀I : MulOpposite.op e₀₀ ∈ I := by
      have hmul : x₀ * upperTriElem (x₀.1 0 0)⁻¹ 0 0 = e₀₀ := by
        dsimp only [e₀₀]; conv_lhs => congr; rw [upperTriElem_eq x₀]
        rw [upperTriElem_mul]; simp [mul_inv_cancel₀ hx₀0]
      exact hmul ▸ I.smul_mem (MulOpposite.op (upperTriElem (x₀.1 0 0)⁻¹ 0 0)) hx₀I
    have he₀₁I : MulOpposite.op e₀₁ ∈ I := by
      have hmul : e₀₀ * e₀₁ = e₀₁ := by dsimp only [e₀₀, e₀₁]; rw [upperTriElem_mul]; simp
      exact hmul ▸ I.smul_mem (MulOpposite.op e₀₁) he₀₀I
    have hα_e₀₀_1 : α ⟨MulOpposite.op e₀₀, he₀₀I⟩ 1 = 0 := by
      have hee : e₀₀ * e₀₀ = e₀₀ := by dsimp only [e₀₀]; rw [upperTriElem_mul]; simp
      have h := congrFun (hα_mul he₀₀I e₀₀) 1
      have hmk : (⟨MulOpposite.op (e₀₀ * e₀₀), I.smul_mem (MulOpposite.op e₀₀) he₀₀I⟩ : I) =
          ⟨MulOpposite.op e₀₀, he₀₀I⟩ :=
        Subtype.ext (congrArg MulOpposite.op hee)
      rw [hmk, finTwo_smul_1] at h; simpa [e₀₀, upperTriElem] using h
    have hτ₀_eq : τ₀ = α ⟨MulOpposite.op e₀₀, he₀₀I⟩ 0 := by
      have he1 : e₀₀ * e₀₁ = e₀₁ := by dsimp only [e₀₀, e₀₁]; rw [upperTriElem_mul]; simp
      have h := congrFun (hα_mul he₀₀I e₀₁) 1
      have hmk : (⟨MulOpposite.op (e₀₀ * e₀₁), I.smul_mem (MulOpposite.op e₀₁) he₀₀I⟩ : I) =
          ⟨MulOpposite.op e₀₁, he₀₁I⟩ :=
        Subtype.ext (congrArg MulOpposite.op he1)
      rw [hmk, finTwo_smul_1] at h
      have hφ10 := hτ ⟨(1, 0), he₀₁I⟩
      simp only [one_mul, zero_mul, add_zero] at hφ10
      rw [← hφ10]
      change α ⟨MulOpposite.op e₀₁, he₀₁I⟩ 1 = α ⟨MulOpposite.op e₀₀, he₀₀I⟩ 0
      rw [h]; simp [e₀₁, upperTriElem]
    have hv_mem : (y'.1 0 1, y'.1 1 1) ∈ W := by
      have hsub : y' - e₀₀ * scl (y'.1 0 0) = ut0 (y'.1 0 1, y'.1 1 1) := by
        apply sub_eq_iff_eq_add.mpr
        dsimp only [e₀₀, scl, ut0]
        rw [upperTriElem_mul, upperTriElem_add]; simp [← upperTriElem_eq]
      change MulOpposite.op (ut0 (y'.1 0 1, y'.1 1 1)) ∈ I
      rw [← hsub, MulOpposite.op_sub]
      exact I.sub_mem hyI (I.smul_mem (MulOpposite.op (scl (y'.1 0 0))) he₀₀I)
    have ha_eq : (⟨MulOpposite.op y', hyI⟩ : I) =
        MulOpposite.op (scl (y'.1 0 0)) • ⟨MulOpposite.op e₀₀, he₀₀I⟩ +
          ⟨MulOpposite.op (ut0 (y'.1 0 1, y'.1 1 1)), hv_mem⟩ := by
      apply Subtype.ext
      change MulOpposite.op y' =
        MulOpposite.op (e₀₀ * scl (y'.1 0 0)) + MulOpposite.op (ut0 (y'.1 0 1, y'.1 1 1))
      dsimp only [e₀₀, scl, ut0]; rw [← MulOpposite.op_add, upperTriElem_mul, upperTriElem_add]
      simp [← upperTriElem_eq]
    rw [show α ⟨MulOpposite.op y', hyI⟩ = MulOpposite.op (scl (y'.1 0 0)) •
      α ⟨MulOpposite.op e₀₀, he₀₀I⟩ + α ⟨MulOpposite.op (ut0 (y'.1 0 1, y'.1 1 1)), hv_mem⟩
      from by rw [ha_eq, map_add, α.map_smul]]
    apply fin2_fun_ext
    · rw [Pi.add_apply, finTwo_smul_0, finTwo_smul_0, hα_0 hv_mem rfl, add_zero, ← hτ₀_eq]
      simp [scl, upperTriElem, σ, mul_comm]
    · have hφ := hτ ⟨(y'.1 0 1, y'.1 1 1), hv_mem⟩
      rw [Pi.add_apply, finTwo_smul_1, finTwo_smul_1, hα_e₀₀_1]
      change _ + φ ⟨(y'.1 0 1, y'.1 1 1), hv_mem⟩ = _
      rw [hφ]; simp [scl, upperTriElem, σ, mul_comm]
  · push Not at h00
    have hy00 : y'.1 0 0 = 0 := h00 y' hyI
    have hy_eq : y' = ut0 (y'.1 0 1, y'.1 1 1) := by
      conv_lhs => rw [upperTriElem_eq y', hy00]
    have hv_mem : (y'.1 0 1, y'.1 1 1) ∈ W := hy_eq ▸ hyI
    have hmk : (⟨MulOpposite.op y', hyI⟩ : I) =
        ⟨MulOpposite.op (ut0 (y'.1 0 1, y'.1 1 1)), hv_mem⟩ :=
      Subtype.ext (congrArg MulOpposite.op hy_eq)
    apply fin2_fun_ext
    · rw [finTwo_smul_0, hy00, hα_0 hyI hy00, mul_zero]
    · have hφ := hτ ⟨(y'.1 0 1, y'.1 1 1), hv_mem⟩
      rw [finTwo_smul_1, hmk]; change φ ⟨(y'.1 0 1, y'.1 1 1), hv_mem⟩ = _
      rw [hφ]; simp [σ, mul_comm]

/-- For every field $F$, $M_2(F)$ is injective as a right module over
`upperTriangularTwoSubring F`. -/
theorem injective_matrix_upperTriangularTwo (F : Type u) [Field F] :
    Module.Injective (upperTriangularTwoSubring F)ᵐᵒᵖ (Matrix (Fin 2) (Fin 2) F) := by
  have hrow : Module.Injective (upperTriangularTwoSubring F)ᵐᵒᵖ (Fin 2 → F) :=
    injective_finTwo_upperTri F
  have hprod : Module.Injective (upperTriangularTwoSubring F)ᵐᵒᵖ ((Fin 2 → F) × (Fin 2 → F)) :=
    { out := fun {X Y} _ _ _ _ f hf g ↦ by
        obtain ⟨h₁, hh₁⟩ := hrow.out f hf (LinearMap.fst _ _ _ ∘ₗ g)
        obtain ⟨h₂, hh₂⟩ := hrow.out f hf (LinearMap.snd _ _ _ ∘ₗ g)
        exact ⟨h₁.prod h₂, fun x ↦ Prod.ext (hh₁ x) (hh₂ x)⟩ }
  let e := matrixEquivProdFinTwo F
  exact Module.Injective.of_leftInverse hprod e.toLinearMap e.symm.toLinearMap e.symm_apply_apply

end UpperTriInjectiveHelpers

/-- Canonical right-linear isomorphism $\widetilde{E}(T_T) \simeq M_2(F)$ for the upper-triangular
matrix ring $T$ over a field $F$. -/
noncomputable def rationalHullUpperTriangularTwoEquiv (F : Type u) [Field F] :
    Module.RationalHull (upperTriangularTwoSubring F)ᵐᵒᵖ (upperTriangularTwoSubring F) ≃ₗ[
      (upperTriangularTwoSubring F)ᵐᵒᵖ] Matrix (Fin 2) (Fin 2) F :=
  let _ : Module.Injective (upperTriangularTwoSubring F)ᵐᵒᵖ (Matrix (Fin 2) (Fin 2) F) :=
    injective_matrix_upperTriangularTwo F
  rationalHullEquivOfDense inferInstance (upperTriangularTwoEmbed_injective F)
    (isDenseSubmodule_range_upperTriangularTwoEmbed F)

@[simp]
theorem rationalHullUpperTriangularTwoEquiv_apply_embed (F : Type u) [Field F]
    (x : upperTriangularTwoSubring F) :
    rationalHullUpperTriangularTwoEquiv F
      (Module.rationalHullEmbed (upperTriangularTwoSubring F)ᵐᵒᵖ (upperTriangularTwoSubring F) x) =
      x.1 :=
  let _ : Module.Injective (upperTriangularTwoSubring F)ᵐᵒᵖ (Matrix (Fin 2) (Fin 2) F) :=
    injective_matrix_upperTriangularTwo F
  rationalHullEquivOfDense_apply_rationalHullEmbed inferInstance
    (upperTriangularTwoEmbed_injective F) (isDenseSubmodule_range_upperTriangularTwoEmbed F) x

/-- $\widetilde{E}(T_T)$ is injective as a right $T$-module. -/
theorem injective_rationalHull_upperTriangularTwo (F : Type u) [Field F] :
    Module.Injective (upperTriangularTwoSubring F)ᵐᵒᵖ
      (Module.RationalHull (upperTriangularTwoSubring F)ᵐᵒᵖ (upperTriangularTwoSubring F)) :=
  Module.Injective.of_leftInverse (injective_matrix_upperTriangularTwo F)
    (rationalHullUpperTriangularTwoEquiv F).toLinearMap
    (rationalHullUpperTriangularTwoEquiv F).symm.toLinearMap
    (rationalHullUpperTriangularTwoEquiv F).symm_apply_apply

/-- $\widetilde{E}(T_T)$ is quasi-continuous as a right $T$-module. -/
theorem isQuasiContinuous_rationalHull_upperTriangularTwo (F : Type u) [Field F] :
    Module.IsQuasiContinuous (upperTriangularTwoSubring F)ᵐᵒᵖ
      (Module.RationalHull (upperTriangularTwoSubring F)ᵐᵒᵖ (upperTriangularTwoSubring F)) :=
  let _ : Module.Injective (upperTriangularTwoSubring F)ᵐᵒᵖ
      (Module.RationalHull (upperTriangularTwoSubring F)ᵐᵒᵖ (upperTriangularTwoSubring F)) :=
    injective_rationalHull_upperTriangularTwo F
  inferInstance

private lemma isCompl_rightIdeal_of_idempotent {R : Type*} [Ring R] {e : R} (he : e * e = e) :
    IsCompl (Submodule.span Rᵐᵒᵖ ({e} : Set R)) (Submodule.span Rᵐᵒᵖ ({1 - e} : Set R)) := by
  refine ⟨Submodule.disjoint_def.mpr fun z hz₁ hz₂ ↦ ?_, codisjoint_iff_le_sup.mpr fun z _ ↦ ?_⟩
  · obtain ⟨r₁, hr₁⟩ := Submodule.mem_span_singleton.mp hz₁
    obtain ⟨r₂, hr₂⟩ := Submodule.mem_span_singleton.mp hz₂
    obtain ⟨y₁, rfl⟩ := MulOpposite.op_surjective r₁
    obtain ⟨y₂, rfl⟩ := MulOpposite.op_surjective r₂
    have h1 : e * z = z := by rw [← hr₁]; change e * (e * y₁) = e * y₁; rw [← mul_assoc, he]
    have h2 : e * z = 0 := by
      rw [← hr₂]; change e * ((1 - e) * y₂) = 0
      rw [← mul_assoc, mul_sub, mul_one, he, sub_self, zero_mul]
    exact h1.symm.trans h2
  · have hdecomp : MulOpposite.op z • e + MulOpposite.op z • (1 - e) = z := by
      change e * z + (1 - e) * z = z; rw [← add_mul, add_sub_cancel, one_mul]
    exact hdecomp ▸ Submodule.add_mem_sup
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

/-- As a right module over itself, `upperTriangularTwoSubring F` fails condition $(C_3)$. -/
theorem not_hasC3_upperTriangularTwo (F : Type u) [Field F] :
    ¬ Module.HasC3 (upperTriangularTwoSubring F)ᵐᵒᵖ (upperTriangularTwoSubring F) := by
  rw [Module.hasC3_iff]; push Not
  let e₂₂ : upperTriangularTwoSubring F := upperTriElem 0 0 1
  let g : upperTriangularTwoSubring F := upperTriElem 0 1 1
  let e₁₂ : upperTriangularTwoSubring F := upperTriElem 0 1 0
  have he₂₂ : e₂₂ * e₂₂ = e₂₂ := by dsimp only [e₂₂]; rw [upperTriElem_mul]; simp
  have hg : g * g = g := by dsimp only [g]; rw [upperTriElem_mul]; simp
  let D₁ : Submodule (upperTriangularTwoSubring F)ᵐᵒᵖ (upperTriangularTwoSubring F) :=
    Submodule.span _ {e₂₂}
  let D₂ : Submodule (upperTriangularTwoSubring F)ᵐᵒᵖ (upperTriangularTwoSubring F) :=
    Submodule.span _ {g}
  have hD₁ : ∀ z ∈ D₁, z.1 0 0 = 0 ∧ z.1 0 1 = 0 := fun z hz ↦ by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
    obtain ⟨y, rfl⟩ := MulOpposite.op_surjective r
    change (e₂₂ * y).1 0 0 = 0 ∧ (e₂₂ * y).1 0 1 = 0
    rw [upperTriElem_eq y]; dsimp only [e₂₂]; rw [upperTriElem_mul]; simp [upperTriElem]
  have hD₂ : ∀ z ∈ D₂, z.1 0 0 = 0 ∧ z.1 0 1 = z.1 1 1 := fun z hz ↦ by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
    obtain ⟨y, rfl⟩ := MulOpposite.op_surjective r
    change (g * y).1 0 0 = 0 ∧ (g * y).1 0 1 = (g * y).1 1 1
    rw [upperTriElem_eq y]; dsimp only [g]; rw [upperTriElem_mul]; simp [upperTriElem]
  have hdisj : Disjoint D₁ D₂ := Submodule.disjoint_def.mpr fun z hz₁ hz₂ ↦ by
    have h1 := hD₁ z hz₁; have h2 := hD₂ z hz₂
    rw [upperTriElem_eq z, h1.1, h1.2, h2.2.symm.trans h1.2, upperTriElem_zero]
  refine ⟨D₁, D₂, ⟨_, isCompl_rightIdeal_of_idempotent he₂₂⟩,
    ⟨_, isCompl_rightIdeal_of_idempotent hg⟩, hdisj, fun L hL ↦ ?_⟩
  obtain ⟨u, hu, x, hx, hux⟩ := Submodule.mem_sup.mp
    (hL.sup_eq_top ▸ Submodule.mem_top : (1 : upperTriangularTwoSubring F) ∈ (D₁ ⊔ D₂) ⊔ L)
  have hu00 : u.1 0 0 = 0 := by
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Submodule.mem_sup.mp hu
    change d₁.1 0 0 + d₂.1 0 0 = 0; rw [(hD₁ d₁ hd₁).1, (hD₂ d₂ hd₂).1, add_zero]
  have hx00 : x.1 0 0 = 1 := by
    have h100 := congrArg (fun z : upperTriangularTwoSubring F ↦ z.1 0 0) hux
    change u.1 0 0 + x.1 0 0 = 1 at h100; rwa [hu00, zero_add] at h100
  have hxe_mul : MulOpposite.op e₁₂ • x = e₁₂ := by
    change x * e₁₂ = e₁₂; rw [upperTriElem_eq x, hx00]; dsimp only [e₁₂]
    rw [upperTriElem_mul]; simp
  have hxe_D : MulOpposite.op e₁₂ • x ∈ D₁ ⊔ D₂ := by
    have hsum : e₂₂ * upperTriElem 0 0 (-1) + g * upperTriElem 0 0 1 = e₁₂ := by
      dsimp only [e₂₂, g, e₁₂]; rw [upperTriElem_mul, upperTriElem_mul, upperTriElem_add]; simp
    rw [hxe_mul, ← hsum]
    exact Submodule.add_mem_sup
      (D₁.smul_mem (MulOpposite.op (upperTriElem 0 0 (-1))) (Submodule.mem_span_singleton_self _))
      (D₂.smul_mem (MulOpposite.op (upperTriElem 0 0 1)) (Submodule.mem_span_singleton_self _))
  have hxe0 : MulOpposite.op e₁₂ • x = 0 :=
    Submodule.disjoint_def.mp hL.disjoint _ hxe_D (L.smul_mem _ hx)
  exact one_ne_zero
    (congrArg (fun z : upperTriangularTwoSubring F ↦ z.1 0 1) (hxe_mul.symm.trans hxe0))

/-- As a right module over itself, `upperTriangularTwoSubring F` is not quasi-continuous. -/
theorem not_isQuasiContinuous_upperTriangularTwo (F : Type u) [Field F] :
    ¬ Module.IsQuasiContinuous (upperTriangularTwoSubring F)ᵐᵒᵖ (upperTriangularTwoSubring F) :=
  fun h ↦ not_hasC3_upperTriangularTwo F h.hasC3

end Example2_18_ii

section Example2_18_iii

/-- Canonical right `ℤ`-linear embedding `(ℕ →₀ ℤ) →ₗ[ℤᵐᵒᵖ] (ℕ →₀ ℚ)`. -/
@[expose] noncomputable def finsuppIntToRat : (ℕ →₀ ℤ) →ₗ[ℤᵐᵒᵖ] (ℕ →₀ ℚ) where
  toFun := Finsupp.mapRange Int.cast Int.cast_zero
  map_add' _ _ := Finsupp.mapRange_add Int.cast_add _ _
  map_smul' r x := by
    obtain ⟨n, rfl⟩ := MulOpposite.op_surjective r
    ext i
    simp only [RingHom.id_apply, Finsupp.smul_apply, Finsupp.mapRange_apply,
      op_int_smul_eq_zsmul, zsmul_eq_mul, Int.cast_mul, Int.cast_id]

/-- Underlying function of `finsuppIntToRat`. -/
theorem finsuppIntToRat_def :
    (finsuppIntToRat : (ℕ →₀ ℤ) → (ℕ →₀ ℚ)) = Finsupp.mapRange Int.cast Int.cast_zero := rfl

@[simp, grind =]
theorem finsuppIntToRat_apply (x : ℕ →₀ ℤ) (i : ℕ) :
    finsuppIntToRat x i = (x i : ℚ) := rfl

/-- `finsuppIntToRat` is injective. -/
theorem finsuppIntToRat_injective : Function.Injective finsuppIntToRat :=
  Finsupp.mapRange_injective Int.cast Int.cast_zero Int.cast_injective

/-- The image of `ℕ →₀ ℤ` under `finsuppIntToRat` is dense in `ℕ →₀ ℚ`. -/
theorem isDenseSubmodule_range_finsuppIntToRat :
    (LinearMap.range finsuppIntToRat).IsDenseSubmodule := by
  rw [Submodule.isDenseSubmodule_iff]
  intro x y hy
  let D : ℕ := ∏ i ∈ x.support, (x i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (x i).pos
  let z : ℕ →₀ ℤ := x.mapRange (fun q : ℚ ↦ q.num * ((D / q.den : ℕ) : ℤ)) (by simp)
  refine ⟨MulOpposite.op (D : ℤ), ⟨z, Finsupp.ext fun i ↦ ?_⟩, fun h0 ↦ hy (Finsupp.ext fun i ↦ ?_)⟩
  · change ((z i : ℤ) : ℚ) = (MulOpposite.op (D : ℤ) • x) i
    rw [Finsupp.smul_apply, op_int_smul_eq_zsmul, zsmul_eq_mul, Int.cast_natCast]
    by_cases hi : i ∈ x.support
    · have hmul : ((D / (x i).den : ℕ) : ℚ) * ((x i).den : ℚ) = D := by
        exact_mod_cast Nat.div_mul_cancel (Finset.dvd_prod_of_mem (fun j ↦ (x j).den) hi)
      simp only [z, Finsupp.mapRange_apply, Int.cast_mul, Int.cast_natCast]
      rw [← Rat.mul_den_eq_num (x i), mul_assoc, mul_comm ((x i).den : ℚ), hmul, mul_comm]
    · simp [z, Finsupp.notMem_support_iff.mp hi]
  · have hyi : (MulOpposite.op (D : ℤ) • y) i = 0 := DFunLike.congr_fun h0 i
    rw [Finsupp.smul_apply, op_int_smul_eq_zsmul, zsmul_eq_mul, Int.cast_natCast] at hyi
    exact (mul_eq_zero.mp hyi).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')

/-- `ℕ →₀ ℚ` is injective as a right `ℤ`-module. -/
theorem injective_finsuppNatRat : Module.Injective ℤᵐᵒᵖ (ℕ →₀ ℚ) :=
  let _ : DivisibleBy (ℕ →₀ ℚ) ℤ :=
    { div := fun x n ↦ if n = 0 then 0 else (n : ℚ)⁻¹ • x
      div_zero := fun _ ↦ by simp
      div_cancel := fun {n} x hn ↦ by
        have hqn : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
        simp [hn, ← Int.cast_smul_eq_zsmul ℚ, smul_smul] }
  injective_intOp_of_baer (Module.Baer.of_divisible (ℕ →₀ ℚ))

/-- Canonical right `ℤ`-linear isomorphism $\widetilde{E}(\mathbb{Z}^{(\mathbb{N})}) \simeq
\mathbb{Q}^{(\mathbb{N})}$. -/
noncomputable def rationalHullFinsuppNatIntEquiv :
    Module.RationalHull ℤᵐᵒᵖ (ℕ →₀ ℤ) ≃ₗ[ℤᵐᵒᵖ] (ℕ →₀ ℚ) :=
  let _ : Module.Injective ℤᵐᵒᵖ (ℕ →₀ ℚ) := injective_finsuppNatRat
  rationalHullEquivOfDense inferInstance finsuppIntToRat_injective
    isDenseSubmodule_range_finsuppIntToRat

@[simp]
theorem rationalHullFinsuppNatIntEquiv_apply_embed (x : ℕ →₀ ℤ) :
    rationalHullFinsuppNatIntEquiv (Module.rationalHullEmbed ℤᵐᵒᵖ (ℕ →₀ ℤ) x) =
      finsuppIntToRat x :=
  let _ : Module.Injective ℤᵐᵒᵖ (ℕ →₀ ℚ) := injective_finsuppNatRat
  rationalHullEquivOfDense_apply_rationalHullEmbed inferInstance finsuppIntToRat_injective
    isDenseSubmodule_range_finsuppIntToRat x

/-- $\widetilde{E}(\mathbb{Z}^{(\mathbb{N})})$ is injective as a right $\mathbb{Z}$-module. -/
theorem injective_rationalHull_finsuppNatInt :
    Module.Injective ℤᵐᵒᵖ (Module.RationalHull ℤᵐᵒᵖ (ℕ →₀ ℤ)) :=
  Module.Injective.of_leftInverse injective_finsuppNatRat
    rationalHullFinsuppNatIntEquiv.toLinearMap
    rationalHullFinsuppNatIntEquiv.symm.toLinearMap
    rationalHullFinsuppNatIntEquiv.symm_apply_apply

/-- $\widetilde{E}(\mathbb{Z}^{(\mathbb{N})})$ is an extending right $\mathbb{Z}$-module. -/
theorem isExtending_rationalHull_finsuppNatInt :
    Module.IsExtending ℤᵐᵒᵖ (Module.RationalHull ℤᵐᵒᵖ (ℕ →₀ ℤ)) :=
  let _ : Module.Injective ℤᵐᵒᵖ (Module.RationalHull ℤᵐᵒᵖ (ℕ →₀ ℤ)) :=
    injective_rationalHull_finsuppNatInt
  inferInstance

/-- $\mathbb{Z}^{(\mathbb{N})}$ is not an extending right $\mathbb{Z}$-module. -/
theorem not_isExtending_finsuppNatInt : ¬ Module.IsExtending ℤᵐᵒᵖ (ℕ →₀ ℤ) := by
  intro hext
  apply Module.not_isExtending_finsupp_nat_int
  rw [Module.isExtending_iff]
  intro N
  obtain ⟨Dop, Kop, hDK, hND, hess⟩ := hext.exists_isCompl_and_isEssential (submoduleIntToOp N)
  refine ⟨submoduleIntOpToInt Dop, submoduleIntOpToInt Kop,
    ⟨Submodule.disjoint_def.mpr fun x hxD hxK ↦ Submodule.disjoint_def.mp hDK.disjoint x hxD hxK,
     codisjoint_iff_le_sup.mpr fun x _ ↦ ?_⟩, fun x hx ↦ hND hx, ?_⟩
  · obtain ⟨d, hd, k, hk, rfl⟩ := Submodule.mem_sup.mp
      (hDK.sup_eq_top ▸ Submodule.mem_top : x ∈ Dop ⊔ Kop)
    exact Submodule.mem_sup.mpr ⟨d, hd, k, hk, rfl⟩
  · rw [TauCeti.isEssential_comap_subtype_iff]
    intro x hxD hx0
    obtain ⟨r, hrN, hr0⟩ := TauCeti.isEssential_comap_subtype_iff.mp hess x hxD hx0
    obtain ⟨n, rfl⟩ := MulOpposite.op_surjective r
    exact ⟨n, (op_int_smul_eq_zsmul n x) ▸ hrN, (op_int_smul_eq_zsmul n x) ▸ hr0⟩

end Example2_18_iii

end Papers.arxiv_2309_12621
