module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gangyong Lee, "The rational hull of
   modules", arXiv:2309.12621, https://arxiv.org/abs/2309.12621v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Papers.arxiv_2309_12621.Counterexamples

import PaperLib.RingTheory.QuasiFrobenius.BassPapp
import Mathlib.Algebra.Module.PID
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Ideal.NatInt
import TauCeti.Algebra.Module.Injective.Basic

/-!
# Direct Sums of Rational Hulls of Modules

This module formalizes Section 3 (`\section{Direct sum of rational hulls of modules}`, lines
420–532) of Gangyong Lee, *The rational hull of modules* (`arXiv:2309.12621`), characterizing when
the rational hull $\widetilde{E}\!\left(\bigoplus_{k \in \Lambda} M_k\right)$ of an indexed direct
sum of right $R$-modules coincides with $\bigoplus_{k \in \Lambda} \widetilde{E}(M_k)$, together
with arithmetic and non-Noetherian sharpness examples (via `Counterexamples`), homogeneous and
complete corollaries, and Storrer's theorem on singular simple modules.

## Main declarations

- **Direct-sum relative density**:
  - `Submodule.dfinsuppSubmoduleEquiv`: canonical $A$-linear equivalence
    `↥(Submodule.dfinsuppSubmodule N) ≃ₗ[A] Π₀ i, ↥(N i)`.
  - `Submodule.isRelDense_rationalHull_iff`,
    `Submodule.forall_isRelDense_iff_isRelDense_dfinsupp`,
    `Submodule.isRelDense_dfinsupp_iff_isRelDense_dfinsupp_rationalHull`,
    `Submodule.dfinsuppSubmodule_isDenseSubmodule_iff`.
- **Arithmetic witnesses on $\mathbb{Z} \oplus \mathbb{Z}_p$**:
  - `Int.castRightLinearMap`, `Rat.instModuleIntOp`, `ZMod.instModuleIntOp`,
    `Rat.instIsRationallyCompleteIntOp`, `ZMod.instIsRationallyCompleteIntOp`,
    `Module.rationalHullIntOpEquivRat`, `Module.rationalHullIntOpZModEquiv`.
  - `Int.prodZModToAtPrime`, `Int.prodZModToAtPrime_injective`,
    `Int.isDenseSubmodule_range_prodZModToAtPrime`, `Int.isRationallyComplete_atPrime_prod_zmod`,
    `Module.rationalHullIntProdZModEquiv`.
  - `Int.prodZModToRatProdZMod`, `Int.not_isDenseSubmodule_range_prodZModToRatProdZMod`,
    `Int.isEmpty_atPrimeProdZMod_linearEquiv_ratProdZMod`,
    `Int.isEmpty_rationalHull_prod_zmod_linearEquiv`, `Int.isRelDense_zmod_intOp`,
    `Int.not_isRelDense_range_cast_rat_zmod`,
    `Int.not_isRelDense_range_rationalHullEmbed_int_zmod`.
- **Direct-sum inclusion and main equivalence**:
  - `Module.directSumInjectiveHullEmbed`, `Module.directSumInjectiveHullEmbed_injective`,
    `Module.isEssential_range_directSumInjectiveHullEmbed`,
    `Module.isInjectiveEnvelope_directSumInjectiveHullEmbed`,
    `Module.rationalHullSubmodule_directSumInjectiveHullEmbed_le`,
    `Module.rationalHullDirectSumToDirectSum`, `Module.rationalHullDirectSumToDirectSum_injective`.
  - `Module.rationalHullSubmodule_directSumInjectiveHullEmbed_eq_iff`,
    `Module.bijective_rationalHullDirectSumToDirectSum_iff_eq`,
    `Module.bijective_rationalHullDirectSumToDirectSum_iff`, `Module.rationalHullDirectSumEquiv`.
- **Homogeneous and rationally complete corollaries**:
  - `Module.isRationallyComplete_dfinsupp`,
    `Module.rationalHullSubmodule_const_directSumInjectiveHullEmbed_eq`,
    `Module.bijective_rationalHullDirectSumToDirectSum_const`,
    `Module.rationalHullConstDFinsuppEquiv`, `Module.rationalHullFinsuppEquiv`.
- **Storrer's singular-simple theorem (Proposition 3.11)**:
  - `Module.IsSingularSimpleRepFamily`, `Module.IsSingularSimpleRepFamily.existsUnique_equiv`,
    `Module.isRationallyComplete_of_injective_dfinsupp`,
    `Module.IsSingularSimpleRepFamily.isRationallyComplete_of_injective`.
  - `ZMod.pairwise_isEmpty_linearEquiv_intOp`, `ZMod.singularSubmodule_intOp_eq_top`,
    `Int.exists_prime_zmod_linearEquiv_of_isSimpleModule`, `Int.isSingularSimpleRepFamily_zmod`,
    `Int.isRationallyComplete_of_injective_dfinsupp_zmod`, `Int.isRationallyComplete_dfinsupp_zmod`,
    `Int.isRationallyComplete_dfinsupp_zmod_prod_int`.

## Source correspondence

- `main.tex`, Section 3 (lines 420–532):
  - Example 3.1 (`\label{notds}`, lines 428–433): `Module.rationalHullIntOpEquivRat`,
    `Module.rationalHullIntOpZModEquiv`, `Module.rationalHullIntProdZModEquiv`,
    `Int.not_isDenseSubmodule_range_prodZModToRatProdZMod`,
    `Int.isEmpty_rationalHull_prod_zmod_linearEquiv`.
  - Proposition 3.2 (`\label{noefinite}`, lines 439–450): `Module.directSumInjectiveHullEmbed`,
    `Module.isInjectiveEnvelope_directSumInjectiveHullEmbed`,
    `Module.rationalHullSubmodule_directSumInjectiveHullEmbed_le`,
    `Module.rationalHullDirectSumToDirectSum_injective`.
  - Remark 3.3 & Example 3.7 (`\label{sumexam}`, lines 453–455, 502–509): re-exported from
    `Papers.arxiv_2309_12621.Counterexamples`.
  - Lemma 3.4 (`\label{ndense2}`, lines 458–465): `Submodule.isRelDense_rationalHull_iff`,
    `Submodule.forall_isRelDense_iff_isRelDense_dfinsupp`,
    `Submodule.isRelDense_dfinsupp_iff_isRelDense_dfinsupp_rationalHull`.
  - Proposition 3.5 (`\label{ndense5}`, lines 470–482):
    `Submodule.dfinsuppSubmodule_isDenseSubmodule_iff`.
  - Theorem 3.6 (`\label{directsum}`, lines 485–499):
    `Module.rationalHullSubmodule_directSumInjectiveHullEmbed_eq_iff`,
    `Module.bijective_rationalHullDirectSumToDirectSum_iff`, `Module.rationalHullDirectSumEquiv`.
  - Example 3.8 (`\label{sumexam2}`, lines 512–515): `Int.isRelDense_zmod_intOp`,
    `Int.not_isRelDense_range_cast_rat_zmod`,
    `Int.not_isRelDense_range_rationalHullEmbed_int_zmod`.
  - Corollary 3.9 (`\label{noefinite2}`, lines 517–519):
    `Module.rationalHullConstDFinsuppEquiv`, `Module.rationalHullFinsuppEquiv`.
  - Corollary 3.10 (`\label{cordirectsum}`, lines 521–526): `Module.isRationallyComplete_dfinsupp`.
  - Proposition 3.11 (Storrer, lines 529–531): `Module.IsSingularSimpleRepFamily`,
    `Module.IsSingularSimpleRepFamily.isRationallyComplete_of_injective`,
    `Int.isSingularSimpleRepFamily_zmod`, `Int.isRationallyComplete_dfinsupp_zmod`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2309_12621

open PaperLib

universe u v w

/-! ### 1. Direct-Sum Relative Density -/

section DirectSumRelDense

/-- Canonical $A$-linear equivalence between `Submodule.dfinsuppSubmodule N` and `Π₀ i, ↥(N i)`. -/
@[expose]
def Submodule.dfinsuppSubmoduleEquiv {A : Type*} [Semiring A] {ι : Type*} {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module A (M i)] (N : ∀ i : ι, Submodule A (M i)) :
    ↥(Submodule.dfinsuppSubmodule N) ≃ₗ[A] Π₀ i, ↥(N i) where
  toFun y :=
    { toFun := fun i ↦ ⟨y.1 i, Submodule.mem_dfinsuppSubmodule_iff.mp y.2 i⟩
      support' := y.1.support'.map fun ⟨s, hs⟩ ↦ ⟨s, fun i ↦ (hs i).imp_right Subtype.ext⟩ }
  invFun z :=
    ⟨DFinsupp.mapRange.linearMap (fun i ↦ (N i).subtype) z,
      Submodule.mem_dfinsuppSubmodule_iff.mpr fun i ↦ (z i).2⟩
  left_inv _ := Subtype.ext (DFinsupp.ext fun _ ↦ rfl)
  right_inv _ := DFinsupp.ext fun _ ↦ rfl
  map_add' _ _ := DFinsupp.ext fun _ ↦ rfl
  map_smul' _ _ := DFinsupp.ext fun _ ↦ rfl

/-- Underlying evaluation of `Submodule.dfinsuppSubmoduleEquiv`. -/
theorem Submodule.dfinsuppSubmoduleEquiv_def {A : Type*} [Semiring A] {ι : Type*}
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module A (M i)]
    (N : ∀ i : ι, Submodule A (M i)) (y : ↥(Submodule.dfinsuppSubmodule N)) (i : ι) :
    Submodule.dfinsuppSubmoduleEquiv N y i =
      ⟨y.1 i, Submodule.mem_dfinsuppSubmodule_iff.mp y.2 i⟩ := rfl

@[simp, grind =]
theorem Submodule.dfinsuppSubmoduleEquiv_apply_coe {A : Type*} [Semiring A] {ι : Type*}
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module A (M i)]
    (N : ∀ i : ι, Submodule A (M i)) (y : ↥(Submodule.dfinsuppSubmodule N)) (i : ι) :
    (Submodule.dfinsuppSubmoduleEquiv N y i : M i) = y.1 i := rfl

@[simp, grind =]
theorem Submodule.dfinsuppSubmoduleEquiv_symm_apply_coe {A : Type*} [Semiring A] {ι : Type*}
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module A (M i)]
    (N : ∀ i : ι, Submodule A (M i)) (z : Π₀ i, ↥(N i)) (i : ι) :
    ((Submodule.dfinsuppSubmoduleEquiv N).symm z : Π₀ k, M k) i = (z i : M i) := rfl

/-- A submodule $N \le M$ is $\widetilde{E}(K)$-dense in $M$ iff it is $K$-dense in $M$. -/
theorem Submodule.isRelDense_rationalHull_iff {A : Type u} {M : Type v} {K : Type w}
    [Ring A] [AddCommGroup M] [Module A M] [AddCommGroup K] [Module A K] [Small.{w} A]
    {N : Submodule A M} : N.IsRelDense (Module.RationalHull A K) ↔ N.IsRelDense K :=
  ⟨fun h ↦ h.of_injective_right (Module.rationalHullEmbed_injective A K),
    fun h ↦ isRelDense_of_isEssential_range h (Module.rationalHullEmbed_injective A K)
      (Module.isEssential_range_rationalHullEmbed A K)⟩

/-- Relative density against every $K_i$ ($i \in \Lambda$) holds iff $N$ is
$\bigoplus_{i \in \Lambda} K_i$-dense in $M$. -/
theorem Submodule.forall_isRelDense_iff_isRelDense_dfinsupp {R M : Type u} [Ring R]
    [AddCommGroup M] [Module Rᵐᵒᵖ M] (N : Submodule Rᵐᵒᵖ M) {Λ : Type u} (K : Λ → Type u)
    [∀ i, AddCommGroup (K i)] [∀ i, Module Rᵐᵒᵖ (K i)] :
    (∀ i : Λ, N.IsRelDense (K i)) ↔ N.IsRelDense (Π₀ i, K i) :=
  Submodule.isRelDense_dfinsupp_iff.symm

/-- Relative density against $\bigoplus_{i \in \Lambda} K_i$ holds iff $N$ is
$\bigoplus_{i \in \Lambda} \widetilde{E}(K_i)$-dense in $M$. -/
theorem Submodule.isRelDense_dfinsupp_iff_isRelDense_dfinsupp_rationalHull {R M : Type u} [Ring R]
    [AddCommGroup M] [Module Rᵐᵒᵖ M] (N : Submodule Rᵐᵒᵖ M) {Λ : Type u} (K : Λ → Type u)
    [∀ i, AddCommGroup (K i)] [∀ i, Module Rᵐᵒᵖ (K i)] :
    N.IsRelDense (Π₀ i, K i) ↔ N.IsRelDense (Π₀ i, Module.RationalHull Rᵐᵒᵖ (K i)) := by
  rw [Submodule.isRelDense_dfinsupp_iff, Submodule.isRelDense_dfinsupp_iff]
  exact forall_congr' fun _ ↦ Submodule.isRelDense_rationalHull_iff.symm

/-- $\bigoplus_{i \in \Lambda} N_i$ is dense in $\bigoplus_{i \in \Lambda} M_i$ iff $N_i$ is
$M_j$-dense in $M_i$ for all $i, j \in \Lambda$. -/
theorem Submodule.dfinsuppSubmodule_isDenseSubmodule_iff {R : Type u} [Ring R] {Λ : Type u}
    {M : Λ → Type u} [∀ i, AddCommGroup (M i)] [∀ i, Module Rᵐᵒᵖ (M i)]
    (N : ∀ i : Λ, Submodule Rᵐᵒᵖ (M i)) :
    (Submodule.dfinsuppSubmodule N).IsDenseSubmodule ↔ ∀ i j : Λ, (N i).IsRelDense (M j) :=
  Submodule.isDenseSubmodule_dfinsuppSubmodule_iff N

end DirectSumRelDense

/-! ### 2. Arithmetic Witnesses on `ℤ × ZMod p` -/

section ArithmeticWitnesses

/-- Right `ℤ`-module structure (`Module ℤᵐᵒᵖ ℚ`) on `ℚ`. -/
scoped instance Rat.instModuleIntOp : Module ℤᵐᵒᵖ ℚ := Module.compHom ℚ (Int.castRingHom ℚ).op

/-- Right `ℤ`-module structure (`Module ℤᵐᵒᵖ (ZMod n)`) on `ZMod n`. -/
scoped instance ZMod.instModuleIntOp (n : ℕ) : Module ℤᵐᵒᵖ (ZMod n) :=
  Module.compHom (ZMod n) (Int.castRingHom (ZMod n)).op

open scoped Papers.arxiv_2309_12621.Rat Papers.arxiv_2309_12621.ZMod

/-- The integer cast `ℤ → A` bundled as a right `ℤ`-linear map (`ℤᵐᵒᵖ`-linear). -/
@[expose]
def Int.castRightLinearMap (A : Type*) [Ring A] [Module ℤᵐᵒᵖ A] : ℤ →ₗ[ℤᵐᵒᵖ] A where
  toFun := Int.cast
  map_add' := Int.cast_add
  map_smul' r n := by
    obtain ⟨k, rfl⟩ := MulOpposite.op_surjective r
    change ((MulOpposite.op k • n : ℤ) : A) = MulOpposite.op k • (n : A)
    rw [op_int_smul_eq_zsmul, op_int_smul_eq_zsmul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul,
      Int.cast_id]

/-- Underlying function of `Int.castRightLinearMap`. -/
theorem Int.castRightLinearMap_def (A : Type*) [Ring A] [Module ℤᵐᵒᵖ A] :
    (Int.castRightLinearMap A : ℤ → A) = Int.cast := rfl

@[simp, grind =]
theorem Int.castRightLinearMap_apply (A : Type*) [Ring A] [Module ℤᵐᵒᵖ A] (n : ℤ) :
    Int.castRightLinearMap A n = (n : A) := rfl

/-- `ℚ` is rationally complete as a right `ℤ`-module. -/
scoped instance Rat.instIsRationallyCompleteIntOp : Module.IsRationallyComplete ℤᵐᵒᵖ ℚ :=
  isRationallyComplete_intOp_of_int Rat.instIsRationallyCompleteInt

/-- For any prime $p$, `ZMod p` is rationally complete as a right `ℤ`-module. -/
scoped instance ZMod.instIsRationallyCompleteIntOp (p : ℕ) [Fact p.Prime] :
    Module.IsRationallyComplete ℤᵐᵒᵖ (ZMod p) :=
  isRationallyComplete_intOp_of_int (ZMod.instIsRationallyCompleteInt p)

private theorem isDenseSubmodule_range_castRightLinearMap_rat :
    (LinearMap.range (Int.castRightLinearMap ℚ)).IsDenseSubmodule := by
  rw [Submodule.isDenseSubmodule_iff]
  intro q₁ q₂ hq₂
  obtain ⟨n, ⟨m, hm⟩, hnq₂⟩ :=
    Submodule.isDenseSubmodule_iff.mp Rat.isDenseSubmodule_range_intCast q₁ q₂ hq₂
  exact ⟨MulOpposite.op n, ⟨m, by simpa [op_int_smul_eq_zsmul] using hm⟩,
    by rwa [op_int_smul_eq_zsmul]⟩

/-- Canonical right `ℤ`-linear isomorphism $\widetilde{E}(\mathbb{Z}) \simeq_{\mathbb{Z}}
\mathbb{Q}$. -/
noncomputable def Module.rationalHullIntOpEquivRat : Module.RationalHull ℤᵐᵒᵖ ℤ ≃ₗ[ℤᵐᵒᵖ] ℚ :=
  rationalHullEquivOfDense (g := Int.castRightLinearMap ℚ) Int.cast_injective
    isDenseSubmodule_range_castRightLinearMap_rat

@[simp]
theorem Module.rationalHullIntOpEquivRat_apply_rationalHullEmbed (n : ℤ) :
    Module.rationalHullIntOpEquivRat (Module.rationalHullEmbed ℤᵐᵒᵖ ℤ n) = (n : ℚ) :=
  rationalHullEquivOfDense_apply_rationalHullEmbed (g := Int.castRightLinearMap ℚ)
    Int.cast_injective isDenseSubmodule_range_castRightLinearMap_rat n

@[simp]
theorem Module.rationalHullIntOpEquivRat_comp_rationalHullEmbed :
    (Module.rationalHullIntOpEquivRat : Module.RationalHull ℤᵐᵒᵖ ℤ →ₗ[ℤᵐᵒᵖ] ℚ) ∘ₗ
      Module.rationalHullEmbed ℤᵐᵒᵖ ℤ = Int.castRightLinearMap ℚ :=
  LinearMap.ext Module.rationalHullIntOpEquivRat_apply_rationalHullEmbed

/-- Canonical right `ℤ`-linear isomorphism $\widetilde{E}(\mathbb{Z}_p) \simeq_{\mathbb{Z}}
\mathbb{Z}_p$ for prime $p$. -/
noncomputable def Module.rationalHullIntOpZModEquiv (p : ℕ) [Fact p.Prime] :
    Module.RationalHull ℤᵐᵒᵖ (ZMod p) ≃ₗ[ℤᵐᵒᵖ] ZMod p :=
  (LinearEquiv.ofBijective (Module.rationalHullEmbed ℤᵐᵒᵖ (ZMod p))
    (Module.isRationallyComplete_iff_bijective_rationalHullEmbed.mp inferInstance)).symm

@[simp]
theorem Module.rationalHullIntOpZModEquiv_apply_rationalHullEmbed (p : ℕ) [Fact p.Prime]
    (u : ZMod p) :
    Module.rationalHullIntOpZModEquiv p (Module.rationalHullEmbed ℤᵐᵒᵖ (ZMod p) u) = u :=
  (LinearEquiv.ofBijective (Module.rationalHullEmbed ℤᵐᵒᵖ (ZMod p))
    (Module.isRationallyComplete_iff_bijective_rationalHullEmbed.mp
      inferInstance)).symm_apply_apply u

/-- Natural right `ℤ`-linear embedding $\mathbb{Z} \oplus \mathbb{Z}_p \to
\mathbb{Z}_{(p)} \oplus \mathbb{Z}_p$. -/
@[expose]
noncomputable def Int.prodZModToAtPrime (p : ℕ) [Fact p.Prime] :
    (ℤ × ZMod p) →ₗ[ℤᵐᵒᵖ] Localization.AtPrime (Ideal.span {(p : ℤ)}) × ZMod p :=
  LinearMap.prodMap (Int.castRightLinearMap (Localization.AtPrime (Ideal.span {(p : ℤ)})))
    LinearMap.id

/-- Definitional unfolding of `Int.prodZModToAtPrime`. -/
theorem Int.prodZModToAtPrime_def (p : ℕ) [Fact p.Prime] :
    Int.prodZModToAtPrime p =
      LinearMap.prodMap (Int.castRightLinearMap (Localization.AtPrime (Ideal.span {(p : ℤ)})))
        LinearMap.id := rfl

@[simp, grind =]
theorem Int.prodZModToAtPrime_apply (p : ℕ) [Fact p.Prime] (n : ℤ) (u : ZMod p) :
    Int.prodZModToAtPrime p (n, u) =
      ((n : Localization.AtPrime (Ideal.span {(p : ℤ)})), u) := rfl

private theorem algebraMap_int_atPrime_eq_cast (p : ℕ) [Fact p.Prime] (n : ℤ) :
    algebraMap ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)})) n =
      (n : Localization.AtPrime (Ideal.span {(p : ℤ)})) :=
  map_intCast (algebraMap ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)}))) n

private theorem primeCompl_span_prime_iff_not_dvd (p : ℕ) [Fact p.Prime] {n : ℤ} :
    n ∈ (Ideal.span {(p : ℤ)}).primeCompl ↔ ¬ ((p : ℤ) ∣ n) := by
  rw [Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton]

private theorem smul_atPrime_prod_zmod_eq_zero_of_primeCompl (p : ℕ) [Fact p.Prime]
    {n : ℤ} (hn : n ∈ (Ideal.span {(p : ℤ)}).primeCompl)
    {z : Localization.AtPrime (Ideal.span {(p : ℤ)}) × ZMod p}
    (hz : MulOpposite.op n • z = 0) : z = 0 := by
  have h1 : MulOpposite.op n • z.1 = 0 := congrArg Prod.fst hz
  have h2 : MulOpposite.op n • z.2 = 0 := congrArg Prod.snd hz
  rw [op_int_smul_eq_zsmul, zsmul_eq_mul, ← algebraMap_int_atPrime_eq_cast p n] at h1
  have hu := IsLocalization.map_units (Localization.AtPrime (Ideal.span {(p : ℤ)})) ⟨n, hn⟩
  rw [op_int_smul_eq_zsmul, zsmul_eq_mul] at h2
  have hnz : (n : ZMod p) ≠ 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd n p).not.mpr ((primeCompl_span_prime_iff_not_dvd p).mp hn)
  exact Prod.ext (hu.mul_right_eq_zero.mp h1) ((mul_eq_zero.mp h2).resolve_left hnz)

private theorem algebraMap_int_atPrime_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (algebraMap ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)}))) :=
  IsLocalization.injective (Localization.AtPrime (Ideal.span {(p : ℤ)}))
    (M := (Ideal.span {(p : ℤ)}).primeCompl) fun _ hx ↦
    mem_nonZeroDivisors_of_ne_zero fun h0 ↦
      ((primeCompl_span_prime_iff_not_dvd p).mp hx) ⟨0, by simp [h0]⟩

/-- `Int.prodZModToAtPrime p` is injective for every prime $p$. -/
theorem Int.prodZModToAtPrime_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (Int.prodZModToAtPrime p) := by
  rintro ⟨n₁, u₁⟩ ⟨n₂, u₂⟩ h
  rw [Int.prodZModToAtPrime_apply, Int.prodZModToAtPrime_apply, Prod.mk.injEq] at h
  refine Prod.ext (algebraMap_int_atPrime_injective p ?_) h.2
  rw [algebraMap_int_atPrime_eq_cast, algebraMap_int_atPrime_eq_cast]; exact h.1

/-- The image of $\mathbb{Z} \oplus \mathbb{Z}_p$ under `Int.prodZModToAtPrime p` is dense in
$\mathbb{Z}_{(p)} \oplus \mathbb{Z}_p$. -/
theorem Int.isDenseSubmodule_range_prodZModToAtPrime (p : ℕ) [Fact p.Prime] :
    (LinearMap.range (Int.prodZModToAtPrime p)).IsDenseSubmodule := by
  rw [Submodule.isDenseSubmodule_iff]
  rintro ⟨q₁, u₁⟩ z₂ hz₂
  obtain ⟨⟨m, s⟩, hms⟩ := IsLocalization.surj (Ideal.span {(p : ℤ)}).primeCompl q₁
  refine ⟨MulOpposite.op (s : ℤ), ⟨(m, MulOpposite.op (s : ℤ) • u₁), Prod.ext ?_ rfl⟩,
    fun h0 ↦ hz₂ (smul_atPrime_prod_zmod_eq_zero_of_primeCompl p s.2 h0)⟩
  change (m : Localization.AtPrime (Ideal.span {(p : ℤ)})) = MulOpposite.op (s : ℤ) • q₁
  rw [op_int_smul_eq_zsmul, zsmul_eq_mul, mul_comm, ← algebraMap_int_atPrime_eq_cast p (s : ℤ),
    hms, ← algebraMap_int_atPrime_eq_cast p m]

/-- For every prime $p$, $\mathbb{Z}_{(p)} \oplus \mathbb{Z}_p$ is rationally complete as a right
$\mathbb{Z}$-module. -/
theorem Int.isRationallyComplete_atPrime_prod_zmod (p : ℕ) [Fact p.Prime] :
    Module.IsRationallyComplete ℤᵐᵒᵖ
      (Localization.AtPrime (Ideal.span {(p : ℤ)}) × ZMod p) := by
  rw [Module.isRationallyComplete_iff]
  intro F _ _ g hg hden w
  let e₂ : F := g (0, 1)
  have he₂ : e₂ ≠ 0 := fun h0 ↦ one_ne_zero (congrArg Prod.snd (hg (h0.trans (map_zero g).symm)))
  obtain ⟨r, ⟨⟨q, u⟩, hqu⟩, hre₂⟩ := Submodule.isDenseSubmodule_iff.mp hden w e₂ he₂
  obtain ⟨n, rfl⟩ := MulOpposite.op_surjective r
  have hn : n ∈ (Ideal.span {(p : ℤ)}).primeCompl := by
    rw [primeCompl_span_prime_iff_not_dvd]; intro hdvd; apply hre₂
    have hn0 : (n : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mpr hdvd
    have hsmul0 : MulOpposite.op n • ((0 : Localization.AtPrime (Ideal.span {(p : ℤ)})),
        (1 : ZMod p)) = 0 := Prod.ext (smul_zero _) (by
      change MulOpposite.op n • (1 : ZMod p) = 0
      rw [op_int_smul_eq_zsmul, zsmul_eq_mul, hn0, zero_mul])
    change MulOpposite.op n • g (0, 1) = 0; rw [← map_smul g, hsmul0, map_zero]
  let un := (IsLocalization.map_units (Localization.AtPrime (Ideal.span {(p : ℤ)})) ⟨n, hn⟩).unit
  have hnz : (n : ZMod p) ≠ 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd n p).not.mpr ((primeCompl_span_prime_iff_not_dvd p).mp hn)
  let z₀ : Localization.AtPrime (Ideal.span {(p : ℤ)}) × ZMod p :=
    ((↑un⁻¹ : Localization.AtPrime (Ideal.span {(p : ℤ)})) * q, (n : ZMod p)⁻¹ * u)
  have hnz₀ : MulOpposite.op n • z₀ = (q, u) := Prod.ext (by
    rw [Prod.smul_fst]
    change MulOpposite.op n • ((↑un⁻¹ : Localization.AtPrime (Ideal.span {(p : ℤ)})) * q) = q
    rw [op_int_smul_eq_zsmul, zsmul_eq_mul, ← algebraMap_int_atPrime_eq_cast p n,
      show algebraMap ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)})) n = un from rfl,
      ← mul_assoc, Units.mul_inv, one_mul]) (by
    rw [Prod.smul_snd]; change MulOpposite.op n • ((n : ZMod p)⁻¹ * u) = u
    rw [op_int_smul_eq_zsmul, zsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hnz, one_mul])
  refine ⟨z₀, ?_⟩; by_contra hne
  obtain ⟨m, ⟨z', hz'⟩, hm0⟩ :=
    TauCeti.isEssential_iff_forall_exists_smul.mp hden.isEssential (g z₀ - w) (sub_ne_zero.mpr hne)
  have hnδ : MulOpposite.op n • (g z₀ - w) = 0 := by
    rw [smul_sub, ← map_smul g, hnz₀, hqu, sub_self]
  have hgz' : g (MulOpposite.op n • z') = 0 := by
    rw [map_smul g, hz', ← mul_smul, mul_comm (MulOpposite.op n) m, mul_smul, hnδ, smul_zero]
  have hz'0 := smul_atPrime_prod_zmod_eq_zero_of_primeCompl p hn (hg (hgz'.trans (map_zero g).symm))
  rw [hz'0, map_zero] at hz'; exact hm0 hz'.symm

/-- Typeclass instance registering `Int.isRationallyComplete_atPrime_prod_zmod`. -/
scoped instance Int.instIsRationallyCompleteAtPrimeProdZMod (p : ℕ) [Fact p.Prime] :
    Module.IsRationallyComplete ℤᵐᵒᵖ (Localization.AtPrime (Ideal.span {(p : ℤ)}) × ZMod p) :=
  Int.isRationallyComplete_atPrime_prod_zmod p

open scoped Papers.arxiv_2309_12621.Int

/-- Canonical right `ℤ`-linear isomorphism $\widetilde{E}(\mathbb{Z} \oplus \mathbb{Z}_p)
\simeq_{\mathbb{Z}} \mathbb{Z}_{(p)} \oplus \mathbb{Z}_p$ for prime $p$. -/
noncomputable def Module.rationalHullIntProdZModEquiv (p : ℕ) [Fact p.Prime] :
    Module.RationalHull ℤᵐᵒᵖ (ℤ × ZMod p) ≃ₗ[ℤᵐᵒᵖ]
      Localization.AtPrime (Ideal.span {(p : ℤ)}) × ZMod p :=
  rationalHullEquivOfDense (Int.prodZModToAtPrime_injective p)
    (Int.isDenseSubmodule_range_prodZModToAtPrime p)

@[simp]
theorem Module.rationalHullIntProdZModEquiv_apply_rationalHullEmbed (p : ℕ) [Fact p.Prime]
    (x : ℤ × ZMod p) :
    Module.rationalHullIntProdZModEquiv p (Module.rationalHullEmbed ℤᵐᵒᵖ (ℤ × ZMod p) x) =
      Int.prodZModToAtPrime p x :=
  rationalHullEquivOfDense_apply_rationalHullEmbed (Int.prodZModToAtPrime_injective p)
    (Int.isDenseSubmodule_range_prodZModToAtPrime p) x

/-- Natural right `ℤ`-linear embedding $\mathbb{Z} \oplus \mathbb{Z}_p \to \mathbb{Q} \oplus
\mathbb{Z}_p$. -/
@[expose]
def Int.prodZModToRatProdZMod (p : ℕ) : (ℤ × ZMod p) →ₗ[ℤᵐᵒᵖ] ℚ × ZMod p :=
  LinearMap.prodMap (Int.castRightLinearMap ℚ) LinearMap.id

/-- Definitional unfolding of `Int.prodZModToRatProdZMod`. -/
theorem Int.prodZModToRatProdZMod_def (p : ℕ) :
    Int.prodZModToRatProdZMod p = LinearMap.prodMap (Int.castRightLinearMap ℚ) LinearMap.id := rfl

@[simp, grind =]
theorem Int.prodZModToRatProdZMod_apply (p : ℕ) (n : ℤ) (u : ZMod p) :
    Int.prodZModToRatProdZMod p (n, u) = ((n : ℚ), u) := rfl

/-- For every prime $p$, $\mathbb{Z} \oplus \mathbb{Z}_p$ is not dense in
$\mathbb{Q} \oplus \mathbb{Z}_p$. -/
theorem Int.not_isDenseSubmodule_range_prodZModToRatProdZMod (p : ℕ) [Fact p.Prime] :
    ¬ (LinearMap.range (Int.prodZModToRatProdZMod p)).IsDenseSubmodule := by
  have hp : p.Prime := Fact.out; rw [Submodule.isDenseSubmodule_iff]; intro h
  obtain ⟨r, ⟨⟨m, u⟩, hmu⟩, hr01⟩ :=
    h ((p : ℚ)⁻¹, 0) (0, 1) fun h0 ↦ one_ne_zero (congrArg Prod.snd h0)
  obtain ⟨n, rfl⟩ := MulOpposite.op_surjective r
  have h1 : (m : ℚ) = (n : ℚ) * (p : ℚ)⁻¹ := by
    have hf := congrArg Prod.fst hmu
    rwa [Int.prodZModToRatProdZMod_apply, Prod.smul_fst, op_int_smul_eq_zsmul, zsmul_eq_mul] at hf
  have hmp : m * (p : ℤ) = n := Int.cast_injective (α := ℚ) <| by
    push_cast; rw [h1, inv_mul_cancel_right₀ (Nat.cast_ne_zero.mpr hp.ne_zero)]
  refine hr01 (Prod.ext (smul_zero _) ?_)
  change MulOpposite.op n • (1 : ZMod p) = 0
  rw [op_int_smul_eq_zsmul, zsmul_eq_mul]
  change (n : ZMod p) * 1 = 0
  rw [← hmp, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, zero_mul]

/-- For every prime $p$, $\mathbb{Z}_{(p)} \oplus \mathbb{Z}_p$ and $\mathbb{Q} \oplus
\mathbb{Z}_p$ are not isomorphic as right $\mathbb{Z}$-modules. -/
theorem Int.isEmpty_atPrimeProdZMod_linearEquiv_ratProdZMod (p : ℕ) [Fact p.Prime] :
    IsEmpty ((Localization.AtPrime (Ideal.span {(p : ℤ)}) × ZMod p) ≃ₗ[ℤᵐᵒᵖ] (ℚ × ZMod p)) := by
  have hp : p.Prime := Fact.out; refine ⟨fun e ↦ ?_⟩; let z := e.symm (1, 0)
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hdiv1 : ((1 : ℚ), (0 : ZMod p)) = MulOpposite.op (p : ℤ) • (((p : ℚ)⁻¹), (0 : ZMod p)) :=
    Prod.ext (by rw [Prod.smul_fst, op_int_smul_eq_zsmul, zsmul_eq_mul, Int.cast_natCast,
      mul_inv_cancel₀ hp0]) (by simp)
  have hz2 : z.2 = 0 := by
    have h := congrArg (fun x ↦ (e.symm x).2) hdiv1
    rwa [e.symm.map_smul, Prod.smul_snd, op_int_smul_eq_zsmul, zsmul_eq_mul, Int.cast_natCast,
      ZMod.natCast_self, zero_mul] at h
  have hz1_ne : z.1 ≠ 0 := fun h0 ↦ by
    have h10 : ((1 : ℚ), (0 : ZMod p)) = e z := (e.apply_symm_apply (1, 0)).symm
    have hz0 : z = 0 := Prod.ext h0 hz2; rw [hz0, map_zero] at h10
    exact one_ne_zero (congrArg Prod.fst h10)
  obtain ⟨⟨m, s⟩, hms⟩ := IsLocalization.surj (Ideal.span {(p : ℤ)}).primeCompl z.1
  have hm0 : m ≠ 0 := fun h0 ↦ by
    have hu := IsLocalization.map_units (Localization.AtPrime (Ideal.span {(p : ℤ)})) s
    exact hz1_ne (hu.mul_right_eq_zero.mp (by rw [mul_comm, hms, h0, map_zero]))
  let k : ℕ := m.natAbs + 1; have hpk0 : ((p : ℚ) ^ k) ≠ 0 := pow_ne_zero k hp0
  have hdivk : ((1 : ℚ), (0 : ZMod p)) =
      MulOpposite.op ((p : ℤ) ^ k) • ((((p : ℚ) ^ k)⁻¹), (0 : ZMod p)) :=
    Prod.ext (by
      rw [Prod.smul_fst, op_int_smul_eq_zsmul, zsmul_eq_mul]; push_cast
      exact (mul_inv_cancel₀ hpk0).symm) (by simp)
  let w := e.symm (((p : ℚ) ^ k)⁻¹, 0)
  have hzw : z.1 = (((p : ℤ) ^ k : ℤ) : Localization.AtPrime (Ideal.span {(p : ℤ)})) * w.1 := by
    have h : z.1 = (MulOpposite.op ((p : ℤ) ^ k) • w).1 := by
      change (e.symm (1, 0)).1 = (MulOpposite.op ((p : ℤ) ^ k) • e.symm (((p : ℚ) ^ k)⁻¹, 0)).1
      rw [← e.symm.map_smul, ← hdivk]
    rwa [Prod.smul_fst, op_int_smul_eq_zsmul, zsmul_eq_mul] at h
  obtain ⟨⟨m', s'⟩, hms'⟩ := IsLocalization.surj (Ideal.span {(p : ℤ)}).primeCompl w.1
  have heq_int : (s' : ℤ) * m = (s : ℤ) * ((p : ℤ) ^ k * m') := by
    apply algebraMap_int_atPrime_injective p
    rw [map_mul, map_mul, map_mul, ← hms, ← hms', hzw,
      ← algebraMap_int_atPrime_eq_cast p ((p : ℤ) ^ k)]; ring
  have hdvd_nat : p ^ k ∣ (s' : ℤ).natAbs * m.natAbs := ⟨(s : ℤ).natAbs * m'.natAbs, by
    have habs := congrArg Int.natAbs heq_int
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at habs
    linarith⟩
  have hnotdvd_s' : ¬ (p ∣ (s' : ℤ).natAbs) := fun hdvd ↦
    ((primeCompl_span_prime_iff_not_dvd p).mp s'.2) (Int.ofNat_dvd_left.mpr hdvd)
  have hdvd_m : p ^ k ∣ m.natAbs :=
    ((hp.coprime_iff_not_dvd.mpr hnotdvd_s').pow_left k).dvd_of_dvd_mul_left hdvd_nat
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hm0) hdvd_m)
    (not_le_of_gt ((Nat.lt_succ_self m.natAbs).trans_le (Nat.lt_pow_self hp.one_lt).le))

/-- For every prime $p$, $\widetilde{E}(\mathbb{Z} \oplus \mathbb{Z}_p)$ and
$\widetilde{E}(\mathbb{Z}) \oplus \widetilde{E}(\mathbb{Z}_p)$ are not isomorphic as right
$\mathbb{Z}$-modules. -/
theorem Int.isEmpty_rationalHull_prod_zmod_linearEquiv (p : ℕ) [Fact p.Prime] :
    IsEmpty (Module.RationalHull ℤᵐᵒᵖ (ℤ × ZMod p) ≃ₗ[ℤᵐᵒᵖ]
      (Module.RationalHull ℤᵐᵒᵖ ℤ × Module.RationalHull ℤᵐᵒᵖ (ZMod p))) :=
  ⟨fun e ↦ (Int.isEmpty_atPrimeProdZMod_linearEquiv_ratProdZMod p).false <|
    (Module.rationalHullIntProdZModEquiv p).symm.trans <|
      e.trans (Module.rationalHullIntOpEquivRat.prodCongr (Module.rationalHullIntOpZModEquiv p))⟩

/-- In $\widetilde{E}(\mathbb{Z}_p) \simeq \mathbb{Z}_p$, the image of $\mathbb{Z}_p$ is
$\mathbb{Z}$-dense. -/
theorem Int.isRelDense_zmod_intOp (p : ℕ) [Fact p.Prime] :
    (LinearMap.range (Module.rationalHullEmbed ℤᵐᵒᵖ (ZMod p))).IsRelDense ℤ := by
  have htop : LinearMap.range (Module.rationalHullEmbed ℤᵐᵒᵖ (ZMod p)) = ⊤ :=
    LinearMap.range_eq_top.mpr
      (Module.isRationallyComplete_iff_bijective_rationalHullEmbed.mp inferInstance).2
  rw [htop]; exact Submodule.isRelDense_top ℤ

/-- For every prime $p$, the image of $\mathbb{Z}$ in $\mathbb{Q}$ is not $\mathbb{Z}_p$-dense. -/
theorem Int.not_isRelDense_range_cast_rat_zmod (p : ℕ) [Fact p.Prime] :
    ¬ (LinearMap.range (Int.castRightLinearMap ℚ)).IsRelDense (ZMod p) := by
  have hp : p.Prime := Fact.out; rw [Submodule.isRelDense_iff]; intro h
  obtain ⟨r, ⟨m, hm⟩, hr1⟩ := h (p : ℚ)⁻¹ (1 : ZMod p) one_ne_zero
  obtain ⟨n, rfl⟩ := MulOpposite.op_surjective r
  rw [Int.castRightLinearMap_apply, op_int_smul_eq_zsmul, zsmul_eq_mul] at hm
  have hmp : m * (p : ℤ) = n := Int.cast_injective (α := ℚ) <| by
    push_cast; rw [hm, inv_mul_cancel_right₀ (Nat.cast_ne_zero.mpr hp.ne_zero)]
  apply hr1; rw [op_int_smul_eq_zsmul, zsmul_eq_mul]
  change (n : ZMod p) * 1 = 0
  rw [← hmp, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, zero_mul]

/-- For every prime $p$, the canonical image of $\mathbb{Z}$ in $\widetilde{E}(\mathbb{Z})$ is not
$\mathbb{Z}_p$-dense. -/
theorem Int.not_isRelDense_range_rationalHullEmbed_int_zmod (p : ℕ) [Fact p.Prime] :
    ¬ (LinearMap.range (Module.rationalHullEmbed ℤᵐᵒᵖ ℤ)).IsRelDense (ZMod p) := fun h ↦ by
  apply Int.not_isRelDense_range_cast_rat_zmod p
  have hmap : (LinearMap.range (Module.rationalHullEmbed ℤᵐᵒᵖ ℤ)).map
      (Module.rationalHullIntOpEquivRat : Module.RationalHull ℤᵐᵒᵖ ℤ →ₗ[ℤᵐᵒᵖ] ℚ) =
      LinearMap.range (Int.castRightLinearMap ℚ) := by
    rw [← LinearMap.range_comp, Module.rationalHullIntOpEquivRat_comp_rationalHullEmbed]
  rwa [← hmap, Submodule.isRelDense_map_equiv_iff]

end ArithmeticWitnesses

/-! ### 3. Direct-Sum Inclusion, Main Equivalence, and Homogeneous / Complete Corollaries -/

section DirectSumHelpers

private theorem isEssential_dfinsuppSubmodule {A : Type*} [Semiring A] {ι : Type*}
    {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]
    {N : ∀ i : ι, Submodule A (E i)} (hN : ∀ i, TauCeti.IsEssential (N i)) :
    TauCeti.IsEssential (Submodule.dfinsuppSubmodule N) := by
  classical
  rw [TauCeti.isEssential_iff_forall_exists_smul]
  have key : ∀ (s : Finset ι) (x : Π₀ i, E i), (∀ i ∉ s, x i ∈ N i) → x ≠ 0 →
      ∃ a : A, a • x ∈ Submodule.dfinsuppSubmodule N ∧ a • x ≠ 0 := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      exact fun x hx hx0 ↦ ⟨1, Submodule.mem_dfinsuppSubmodule_iff.mpr fun i ↦
        by simpa using hx i (Finset.notMem_empty i), by rwa [one_smul]⟩
    | insert i₀ s _ ih =>
      intro x hx hx0; by_cases hxi₀ : x i₀ ∈ N i₀
      · refine ih x (fun i his ↦ ?_) hx0
        by_cases hii₀ : i = i₀
        · subst hii₀; exact hxi₀
        · exact hx i fun hmem ↦ his ((Finset.mem_insert.mp hmem).resolve_left hii₀)
      · obtain ⟨a₁, ha₁N, ha₁0⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp (hN i₀) (x i₀)
          fun h0 ↦ hxi₀ (h0 ▸ (N i₀).zero_mem)
        have ha₁x0 : a₁ • x ≠ 0 := fun h0 ↦ ha₁0 (by simpa using DFunLike.congr_fun h0 i₀)
        have hx' : ∀ i ∉ s, (a₁ • x) i ∈ N i := fun i his ↦ by
          by_cases hii₀ : i = i₀
          · subst hii₀; simpa using ha₁N
          · exact (N i).smul_mem a₁
              (hx i fun hmem ↦ his ((Finset.mem_insert.mp hmem).resolve_left hii₀))
        obtain ⟨a₂, ha₂N, ha₂0⟩ := ih (a₁ • x) hx' ha₁x0
        exact ⟨a₂ * a₁, by rwa [mul_smul], by rwa [mul_smul]⟩
  exact fun x hx0 ↦ key x.support x (fun i hi ↦ by simp [DFinsupp.notMem_support_iff.mp hi]) hx0

private noncomputable def rationalHullEquivOfInjectiveEnvelope {A : Type u} [Ring A]
    {P E : Type u} [AddCommGroup P] [Module A P] [AddCommGroup E] [Module A E]
    {f : P →ₗ[A] E} (hf : TauCeti.IsInjectiveEnvelope f) :
    Module.RationalHull A P ≃ₗ[A] ↥f.rationalHullSubmodule := by
  let e := Module.injectiveHullEquivOfIsInjectiveEnvelope hf
  have hfwd : ∀ x : Module.RationalHull A P, e x.1 ∈ f.rationalHullSubmodule := fun x ↦
    LinearMap.mem_rationalHullSubmodule_iff.mpr fun ϑ hϑ ↦ by
      have hker : LinearMap.range (Module.injectiveHullEmbed A P) ≤
          LinearMap.ker (e.symm.toLinearMap ∘ₗ ϑ ∘ₗ e.toLinearMap) := by
        rintro _ ⟨p, rfl⟩; rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply]
        change e.symm (ϑ ((Module.injectiveHullEquivOfIsInjectiveEnvelope hf)
          (Module.injectiveHullEmbed A P p))) = 0
        rw [Module.injectiveHullEquivOfIsInjectiveEnvelope_apply_injectiveHullEmbed hf p,
          LinearMap.mem_ker.mp (hϑ ⟨p, rfl⟩), map_zero]
      simpa using congrArg e ((Module.mem_rationalHullSubmodule_iff.mp x.2) _ hker)
  have hbwd : ∀ y : ↥f.rationalHullSubmodule, e.symm y.1 ∈ Module.rationalHullSubmodule A P :=
    fun y ↦ Module.mem_rationalHullSubmodule_iff.mpr fun ϑ hϑ ↦ by
      have hker : LinearMap.range f ≤ LinearMap.ker (e.toLinearMap ∘ₗ ϑ ∘ₗ e.symm.toLinearMap) := by
        rintro _ ⟨p, rfl⟩; rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply]
        change e (ϑ ((Module.injectiveHullEquivOfIsInjectiveEnvelope hf).symm (f p))) = 0
        rw [Module.injectiveHullEquivOfIsInjectiveEnvelope_symm_apply hf p,
          LinearMap.mem_ker.mp (hϑ ⟨p, rfl⟩), map_zero]
      simpa using congrArg e.symm ((LinearMap.mem_rationalHullSubmodule_iff.mp y.2) _ hker)
  exact
    { toFun := fun x ↦ ⟨e x.1, hfwd x⟩
      invFun := fun y ↦ ⟨e.symm y.1, hbwd y⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (e.map_add x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (e.map_smul r x.1) }

private theorem rationalHullEquivOfInjectiveEnvelope_apply_embed {A : Type u} [Ring A]
    {P E : Type u} [AddCommGroup P] [Module A P] [AddCommGroup E] [Module A E]
    {f : P →ₗ[A] E} (hf : TauCeti.IsInjectiveEnvelope f) (p : P) :
    (rationalHullEquivOfInjectiveEnvelope hf (Module.rationalHullEmbed A P p) : E) = f p :=
  Module.injectiveHullEquivOfIsInjectiveEnvelope_apply_injectiveHullEmbed hf p

end DirectSumHelpers

section DirectSumFamily

variable {R : Type u} [Ring R] {Λ : Type u} (M : Λ → Type u)
  [∀ k, AddCommGroup (M k)] [∀ k, Module Rᵐᵒᵖ (M k)]

/-- Coordinatewise direct-sum embedding $\bigoplus_{k \in \Lambda} M_k \to
\bigoplus_{k \in \Lambda} E(M_k)$ of right $R$-modules. -/
@[expose]
noncomputable def Module.directSumInjectiveHullEmbed :
    (Π₀ k, M k) →ₗ[Rᵐᵒᵖ] Π₀ k, Module.InjectiveHull Rᵐᵒᵖ (M k) :=
  DFinsupp.mapRange.linearMap fun k ↦ Module.injectiveHullEmbed Rᵐᵒᵖ (M k)

/-- Definitional unfolding of `Module.directSumInjectiveHullEmbed`. -/
theorem Module.directSumInjectiveHullEmbed_def :
    Module.directSumInjectiveHullEmbed (R := R) M =
      DFinsupp.mapRange.linearMap fun k ↦ Module.injectiveHullEmbed Rᵐᵒᵖ (M k) := rfl

@[simp, grind =]
theorem Module.directSumInjectiveHullEmbed_apply (x : Π₀ k, M k) (k : Λ) :
    Module.directSumInjectiveHullEmbed (R := R) M x k =
      Module.injectiveHullEmbed Rᵐᵒᵖ (M k) (x k) := rfl

@[simp]
theorem Module.directSumInjectiveHullEmbed_single [DecidableEq Λ] (k : Λ) (m : M k) :
    Module.directSumInjectiveHullEmbed (R := R) M (DFinsupp.single k m) =
      DFinsupp.single k (Module.injectiveHullEmbed Rᵐᵒᵖ (M k) m) := by
  ext j; rw [Module.directSumInjectiveHullEmbed_apply]
  by_cases hj : j = k
  · subst hj; simp
  · simp [Ne.symm hj]

/-- `Module.directSumInjectiveHullEmbed M` is injective. -/
theorem Module.directSumInjectiveHullEmbed_injective :
    Function.Injective (Module.directSumInjectiveHullEmbed (R := R) M) :=
  fun _ _ h ↦ DFinsupp.ext fun k ↦
    Module.injectiveHullEmbed_injective Rᵐᵒᵖ (M k) (DFunLike.congr_fun h k)

private theorem range_directSumInjectiveHullEmbed_eq :
    LinearMap.range (Module.directSumInjectiveHullEmbed (R := R) M) =
      Submodule.dfinsuppSubmodule
        (fun k ↦ LinearMap.range (Module.injectiveHullEmbed Rᵐᵒᵖ (M k))) := by
  classical
  ext y; rw [Submodule.mem_dfinsuppSubmodule_iff]
  refine ⟨fun ⟨x, hx⟩ k ↦ hx ▸ ⟨x k, rfl⟩, fun hy ↦ ?_⟩
  refine ⟨∑ k ∈ y.support, DFinsupp.single k (hy k).choose, ?_⟩; ext j
  change DFinsupp.lapply (R := Rᵐᵒᵖ) j
    (Module.directSumInjectiveHullEmbed M (∑ k ∈ y.support, DFinsupp.single k (hy k).choose)) = y j
  rw [map_sum, map_sum]
  by_cases hj : j ∈ y.support
  · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (fun hj' ↦ absurd hj hj')]
    simpa using (hy j).choose_spec
  · rw [Finset.sum_eq_zero fun k hk ↦ by simp [ne_of_mem_of_not_mem hk hj]]
    exact (DFinsupp.notMem_support_iff.mp hj).symm

/-- The image of `Module.directSumInjectiveHullEmbed M` is essential in
$\bigoplus_{k \in \Lambda} E(M_k)$. -/
theorem Module.isEssential_range_directSumInjectiveHullEmbed :
    TauCeti.IsEssential (LinearMap.range (Module.directSumInjectiveHullEmbed (R := R) M)) := by
  rw [range_directSumInjectiveHullEmbed_eq]
  exact isEssential_dfinsuppSubmodule fun k ↦ Module.isEssential_range_injectiveHullEmbed Rᵐᵒᵖ (M k)

/-- Under `IsRightNoetherianRing R ∨ Finite Λ`, `Module.directSumInjectiveHullEmbed M` is an
injective envelope of $\bigoplus_{k \in \Lambda} M_k$. -/
theorem Module.isInjectiveEnvelope_directSumInjectiveHullEmbed
    (h : IsRightNoetherianRing R ∨ Finite Λ) :
    TauCeti.IsInjectiveEnvelope (Module.directSumInjectiveHullEmbed (R := R) M) := by
  have hInj : Module.Injective Rᵐᵒᵖ (Π₀ k, Module.InjectiveHull Rᵐᵒᵖ (M k)) := by
    rcases h with hNoeth | hFin
    · have := isRightNoetherianRing_iff_isNoetherianRing_mulOpposite.mp hNoeth; exact inferInstance
    · classical
      cases nonempty_fintype Λ
      let e := DFinsupp.linearEquivFunOnFintype (R := Rᵐᵒᵖ)
        (M := fun k ↦ Module.InjectiveHull Rᵐᵒᵖ (M k))
      exact Module.Injective.of_leftInverse inferInstance e.toLinearMap e.symm.toLinearMap
        e.left_inv
  exact ⟨hInj, Module.directSumInjectiveHullEmbed_injective M,
    Module.isEssential_range_directSumInjectiveHullEmbed M⟩

/-- Under `IsRightNoetherianRing R ∨ Finite Λ`, the rational hull submodule of
$\bigoplus_{k \in \Lambda} M_k$ is contained in $\bigoplus_{k \in \Lambda} \widetilde{E}(M_k)$. -/
theorem Module.rationalHullSubmodule_directSumInjectiveHullEmbed_le
    (h : IsRightNoetherianRing R ∨ Finite Λ) :
    (Module.directSumInjectiveHullEmbed (R := R) M).rationalHullSubmodule ≤
      Submodule.dfinsuppSubmodule (fun k ↦ Module.rationalHullSubmodule Rᵐᵒᵖ (M k)) := by
  classical
  have henv := Module.isInjectiveEnvelope_directSumInjectiveHullEmbed M h; intro m hm
  refine Submodule.mem_dfinsuppSubmodule_iff.mpr fun i ↦
    Module.mem_rationalHullSubmodule_iff_forall_exists_smul.mpr fun yi hyi ↦ ?_
  obtain ⟨a, ham, hay⟩ := (LinearMap.mem_rationalHullSubmodule_iff_forall_exists_smul henv).mp hm
    (DFinsupp.single i yi) fun h0 ↦ hyi (by simpa using DFunLike.congr_fun h0 i)
  rw [range_directSumInjectiveHullEmbed_eq, Submodule.mem_dfinsuppSubmodule_iff] at ham
  refine ⟨a, by simpa using ham i, fun h0 ↦ hay ?_⟩; ext j; by_cases hj : i = j
  · subst hj; simpa using h0
  · simp [hj]

/-- Canonical injective $R^{\mathrm{op}}$-linear comparison map
$\widetilde{E}\!\left(\bigoplus_{k \in \Lambda} M_k\right) \to
\bigoplus_{k \in \Lambda} \widetilde{E}(M_k)$ under `IsRightNoetherianRing R ∨ Finite Λ`. -/
noncomputable def Module.rationalHullDirectSumToDirectSum (h : IsRightNoetherianRing R ∨ Finite Λ) :
    Module.RationalHull Rᵐᵒᵖ (Π₀ k, M k) →ₗ[Rᵐᵒᵖ] Π₀ k, Module.RationalHull Rᵐᵒᵖ (M k) :=
  (Submodule.dfinsuppSubmoduleEquiv
    (fun k ↦ Module.rationalHullSubmodule Rᵐᵒᵖ (M k))).toLinearMap ∘ₗ
    Submodule.inclusion (Module.rationalHullSubmodule_directSumInjectiveHullEmbed_le M h) ∘ₗ
    (rationalHullEquivOfInjectiveEnvelope
      (Module.isInjectiveEnvelope_directSumInjectiveHullEmbed M h)).toLinearMap

/-- `Module.rationalHullDirectSumToDirectSum M h` is injective. -/
theorem Module.rationalHullDirectSumToDirectSum_injective
    (h : IsRightNoetherianRing R ∨ Finite Λ) :
    Function.Injective (Module.rationalHullDirectSumToDirectSum M h) :=
  (Submodule.dfinsuppSubmoduleEquiv
    (fun k ↦ Module.rationalHullSubmodule Rᵐᵒᵖ (M k))).injective.comp <|
    (Submodule.inclusion_injective
      (Module.rationalHullSubmodule_directSumInjectiveHullEmbed_le M h)).comp
      (rationalHullEquivOfInjectiveEnvelope
        (Module.isInjectiveEnvelope_directSumInjectiveHullEmbed M h)).injective

@[simp]
theorem Module.rationalHullDirectSumToDirectSum_apply_rationalHullEmbed
    (h : IsRightNoetherianRing R ∨ Finite Λ) (x : Π₀ k, M k) (k : Λ) :
    Module.rationalHullDirectSumToDirectSum M h
      (Module.rationalHullEmbed Rᵐᵒᵖ (Π₀ i, M i) x) k =
      Module.rationalHullEmbed Rᵐᵒᵖ (M k) (x k) :=
  Module.rationalHullToInjectiveHull_injective Rᵐᵒᵖ (M k) <|
    DFunLike.congr_fun (rationalHullEquivOfInjectiveEnvelope_apply_embed
      (Module.isInjectiveEnvelope_directSumInjectiveHullEmbed M h) x) k

@[simp]
theorem Module.rationalHullDirectSumToDirectSum_comp_rationalHullEmbed
    (h : IsRightNoetherianRing R ∨ Finite Λ) :
    Module.rationalHullDirectSumToDirectSum M h ∘ₗ
      Module.rationalHullEmbed Rᵐᵒᵖ (Π₀ k, M k) =
      DFinsupp.mapRange.linearMap (fun k ↦ Module.rationalHullEmbed Rᵐᵒᵖ (M k)) := by
  ext x k : 2; exact Module.rationalHullDirectSumToDirectSum_apply_rationalHullEmbed M h x k

/-- Under `IsRightNoetherianRing R ∨ Finite Λ`, the rational hull submodule of
$\bigoplus_{k \in \Lambda} M_k$ equals $\bigoplus_{k \in \Lambda} \widetilde{E}(M_k)$ iff
$M_i$ is $M_j$-dense in $\widetilde{E}(M_i)$ for all $i, j \in \Lambda$. -/
theorem Module.rationalHullSubmodule_directSumInjectiveHullEmbed_eq_iff
    (h : IsRightNoetherianRing R ∨ Finite Λ) :
    (Module.directSumInjectiveHullEmbed (R := R) M).rationalHullSubmodule =
      Submodule.dfinsuppSubmodule (fun k ↦ Module.rationalHullSubmodule Rᵐᵒᵖ (M k)) ↔
      ∀ i j : Λ, (LinearMap.range (Module.rationalHullEmbed Rᵐᵒᵖ (M i))).IsRelDense (M j) := by
  let f := Module.directSumInjectiveHullEmbed (R := R) M
  let V := Submodule.dfinsuppSubmodule (fun k ↦ Module.rationalHullSubmodule Rᵐᵒᵖ (M k))
  have henv := Module.isInjectiveEnvelope_directSumInjectiveHullEmbed M h
  have hle := Module.rationalHullSubmodule_directSumInjectiveHullEmbed_le M h
  have hrangeV : LinearMap.range f ≤ V := fun _ ⟨x, hx⟩ ↦ hx ▸
    Submodule.mem_dfinsuppSubmodule_iff.mpr fun k ↦
      LinearMap.apply_mem_rationalHullSubmodule _ (x k)
  let eV : ↥V ≃ₗ[Rᵐᵒᵖ] Π₀ k, Module.RationalHull Rᵐᵒᵖ (M k) :=
    Submodule.dfinsuppSubmoduleEquiv (fun k ↦ Module.rationalHullSubmodule Rᵐᵒᵖ (M k))
  have hmap : ((LinearMap.range f).comap V.subtype).map (eV : ↥V →ₗ[Rᵐᵒᵖ] _) =
      Submodule.dfinsuppSubmodule
        (fun k ↦ LinearMap.range (Module.rationalHullEmbed Rᵐᵒᵖ (M k))) := by
    ext z; obtain ⟨v, rfl⟩ := eV.surjective z
    rw [Submodule.mem_map]; refine ⟨fun ⟨w, hw, hwe⟩ ↦ ?_, fun hz ↦ ⟨v, ?_, rfl⟩⟩
    · obtain rfl := eV.injective hwe
      rw [Submodule.mem_comap, Submodule.coe_subtype] at hw; dsimp only [f] at hw
      rw [range_directSumInjectiveHullEmbed_eq, Submodule.mem_dfinsuppSubmodule_iff] at hw
      rw [Submodule.mem_dfinsuppSubmodule_iff]
      intro k; obtain ⟨m, hm⟩ := hw k; exact ⟨m, Subtype.ext hm⟩
    · rw [Submodule.mem_comap, Submodule.coe_subtype]; dsimp only [f]
      rw [range_directSumInjectiveHullEmbed_eq, Submodule.mem_dfinsuppSubmodule_iff]
      rw [Submodule.mem_dfinsuppSubmodule_iff] at hz
      intro k; obtain ⟨m, hm⟩ := hz k; exact ⟨m, congrArg Subtype.val hm⟩
  calc
    f.rationalHullSubmodule = V ↔ V ≤ f.rationalHullSubmodule :=
      ⟨fun heq ↦ heq.symm.le, fun hge ↦ le_antisymm hle hge⟩
    _ ↔ ((LinearMap.range f).comap V.subtype).IsDenseSubmodule :=
      (f.isDenseSubmodule_comap_iff_le_rationalHullSubmodule henv hrangeV).symm
    _ ↔ (Submodule.dfinsuppSubmodule
          (fun k ↦ LinearMap.range (Module.rationalHullEmbed Rᵐᵒᵖ (M k)))).IsDenseSubmodule := by
      rw [← hmap, Submodule.isDenseSubmodule_map_equiv_iff eV]
    _ ↔ ∀ i j : Λ, (LinearMap.range (Module.rationalHullEmbed Rᵐᵒᵖ (M i))).IsRelDense
          (Module.RationalHull Rᵐᵒᵖ (M j)) := Submodule.dfinsuppSubmodule_isDenseSubmodule_iff _
    _ ↔ ∀ i j : Λ, (LinearMap.range (Module.rationalHullEmbed Rᵐᵒᵖ (M i))).IsRelDense (M j) :=
      forall₂_congr fun _ _ ↦ Submodule.isRelDense_rationalHull_iff

/-- Bijectivity of `Module.rationalHullDirectSumToDirectSum M h` holds iff the rational hull
submodule of $\bigoplus_{k \in \Lambda} M_k$ equals $\bigoplus_{k \in \Lambda}
\widetilde{E}(M_k)$. -/
theorem Module.bijective_rationalHullDirectSumToDirectSum_iff_eq
    (h : IsRightNoetherianRing R ∨ Finite Λ) :
    Function.Bijective (Module.rationalHullDirectSumToDirectSum M h) ↔
      (Module.directSumInjectiveHullEmbed (R := R) M).rationalHullSubmodule =
        Submodule.dfinsuppSubmodule (fun k ↦ Module.rationalHullSubmodule Rᵐᵒᵖ (M k)) := by
  rw [Function.Bijective, and_iff_right (Module.rationalHullDirectSumToDirectSum_injective M h)]
  let hle := Module.rationalHullSubmodule_directSumInjectiveHullEmbed_le M h
  let e₁ := rationalHullEquivOfInjectiveEnvelope
    (Module.isInjectiveEnvelope_directSumInjectiveHullEmbed M h)
  let e₂ := Submodule.dfinsuppSubmoduleEquiv (fun k ↦ Module.rationalHullSubmodule Rᵐᵒᵖ (M k))
  refine ⟨fun hsurj ↦ le_antisymm hle fun y hy ↦ ?_, fun heq z ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hsurj (e₂ ⟨y, hy⟩)
    have hval : (e₁ x).1 = y := congrArg Subtype.val (e₂.injective hx); exact hval ▸ (e₁ x).2
  · obtain ⟨y, rfl⟩ := e₂.surjective z
    exact ⟨e₁.symm ⟨y.1, heq.symm ▸ y.2⟩, by
      change e₂ (Submodule.inclusion hle (e₁ (e₁.symm ⟨y.1, _⟩))) = e₂ y
      rw [e₁.apply_symm_apply]; rfl⟩

/-- Under `IsRightNoetherianRing R ∨ Finite Λ`, `Module.rationalHullDirectSumToDirectSum M h` is
bijective iff $M_i$ is $M_j$-dense in $\widetilde{E}(M_i)$ for all $i, j \in \Lambda$. -/
theorem Module.bijective_rationalHullDirectSumToDirectSum_iff
    (h : IsRightNoetherianRing R ∨ Finite Λ) :
    Function.Bijective (Module.rationalHullDirectSumToDirectSum M h) ↔
      ∀ i j : Λ, (LinearMap.range (Module.rationalHullEmbed Rᵐᵒᵖ (M i))).IsRelDense (M j) :=
  (Module.bijective_rationalHullDirectSumToDirectSum_iff_eq M h).trans
    (Module.rationalHullSubmodule_directSumInjectiveHullEmbed_eq_iff M h)

/-- Canonical $R^{\mathrm{op}}$-linear equivalence $\widetilde{E}\!\left(\bigoplus_{k \in \Lambda}
M_k\right) \simeq_R \bigoplus_{k \in \Lambda} \widetilde{E}(M_k)$ under
`IsRightNoetherianRing R ∨ Finite Λ` and pairwise density. -/
@[expose]
noncomputable def Module.rationalHullDirectSumEquiv (h : IsRightNoetherianRing R ∨ Finite Λ)
    (hd : ∀ i j : Λ, (LinearMap.range (Module.rationalHullEmbed Rᵐᵒᵖ (M i))).IsRelDense (M j)) :
    Module.RationalHull Rᵐᵒᵖ (Π₀ k, M k) ≃ₗ[Rᵐᵒᵖ] Π₀ k, Module.RationalHull Rᵐᵒᵖ (M k) :=
  LinearEquiv.ofBijective (Module.rationalHullDirectSumToDirectSum M h)
    ((Module.bijective_rationalHullDirectSumToDirectSum_iff M h).mpr hd)

@[simp]
theorem Module.rationalHullDirectSumEquiv_apply (h : IsRightNoetherianRing R ∨ Finite Λ)
    (hd : ∀ i j : Λ, (LinearMap.range (Module.rationalHullEmbed Rᵐᵒᵖ (M i))).IsRelDense (M j))
    (x : Module.RationalHull Rᵐᵒᵖ (Π₀ k, M k)) :
    Module.rationalHullDirectSumEquiv M h hd x = Module.rationalHullDirectSumToDirectSum M h x :=
  rfl

theorem Module.rationalHullDirectSumEquiv_apply_rationalHullEmbed
    (h : IsRightNoetherianRing R ∨ Finite Λ)
    (hd : ∀ i j : Λ, (LinearMap.range (Module.rationalHullEmbed Rᵐᵒᵖ (M i))).IsRelDense (M j))
    (x : Π₀ k, M k) (k : Λ) :
    Module.rationalHullDirectSumEquiv M h hd
      (Module.rationalHullEmbed Rᵐᵒᵖ (Π₀ i, M i) x) k =
      Module.rationalHullEmbed Rᵐᵒᵖ (M k) (x k) :=
  Module.rationalHullDirectSumToDirectSum_apply_rationalHullEmbed M h x k

/-- Direct sums of rationally complete right $R$-modules are rationally complete when $R$ is right
Noetherian or $\Lambda$ is finite. -/
theorem Module.isRationallyComplete_dfinsupp [∀ k, Module.IsRationallyComplete Rᵐᵒᵖ (M k)]
    (h : IsRightNoetherianRing R ∨ Finite Λ) :
    Module.IsRationallyComplete Rᵐᵒᵖ (Π₀ k, M k) := by
  have hd : ∀ i j : Λ,
      (LinearMap.range (Module.rationalHullEmbed Rᵐᵒᵖ (M i))).IsRelDense (M j) := fun i j ↦ by
    have htop : LinearMap.range (Module.rationalHullEmbed Rᵐᵒᵖ (M i)) = ⊤ :=
      LinearMap.range_eq_top.mpr
        (Module.isRationallyComplete_iff_bijective_rationalHullEmbed.mp inferInstance).2
    rw [htop]; exact Submodule.isRelDense_top (M j)
  let e₂ : (Π₀ k, M k) ≃ₗ[Rᵐᵒᵖ] Π₀ k, Module.RationalHull Rᵐᵒᵖ (M k) :=
    DFinsupp.mapRange.linearEquiv fun k ↦
      LinearEquiv.ofBijective (Module.rationalHullEmbed Rᵐᵒᵖ (M k))
        (Module.isRationallyComplete_iff_bijective_rationalHullEmbed.mp inferInstance)
  exact ((Module.rationalHullDirectSumEquiv M h hd).trans e₂.symm).isRationallyComplete_iff.mp
    inferInstance

end DirectSumFamily

section DirectSumConst

variable {R : Type u} [Ring R] {Λ : Type u} (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M]

/-- Under `IsRightNoetherianRing R ∨ Finite Λ`, the rational hull submodule of $M^{(\Lambda)}$
equals $\widetilde{E}(M)^{(\Lambda)}$. -/
theorem Module.rationalHullSubmodule_const_directSumInjectiveHullEmbed_eq
    (h : IsRightNoetherianRing R ∨ Finite Λ) :
    (Module.directSumInjectiveHullEmbed (R := R) (fun _ : Λ ↦ M)).rationalHullSubmodule =
      Submodule.dfinsuppSubmodule (fun _ : Λ ↦ Module.rationalHullSubmodule Rᵐᵒᵖ M) :=
  (Module.rationalHullSubmodule_directSumInjectiveHullEmbed_eq_iff (fun _ : Λ ↦ M) h).mpr
    fun _ _ ↦ (Submodule.isDenseSubmodule_iff_isRelDense_self.mp
      (Module.isDenseSubmodule_range_rationalHullEmbed Rᵐᵒᵖ M)).of_injective_right
      (Module.rationalHullEmbed_injective Rᵐᵒᵖ M)

/-- Under `IsRightNoetherianRing R ∨ Finite Λ`, `Module.rationalHullDirectSumToDirectSum` for a
constant family `fun _ : Λ ↦ M` is bijective. -/
theorem Module.bijective_rationalHullDirectSumToDirectSum_const
    (h : IsRightNoetherianRing R ∨ Finite Λ) :
    Function.Bijective (Module.rationalHullDirectSumToDirectSum (fun _ : Λ ↦ M) h) :=
  (Module.bijective_rationalHullDirectSumToDirectSum_iff_eq (fun _ : Λ ↦ M) h).mpr
    (Module.rationalHullSubmodule_const_directSumInjectiveHullEmbed_eq M h)

/-- Canonical $R^{\mathrm{op}}$-linear isomorphism $\widetilde{E}(M^{(\Lambda)}) \simeq_R
\widetilde{E}(M)^{(\Lambda)}$ on `Π₀ _ : Λ, M`. -/
noncomputable def Module.rationalHullConstDFinsuppEquiv (h : IsRightNoetherianRing R ∨ Finite Λ) :
    Module.RationalHull Rᵐᵒᵖ (Π₀ _ : Λ, M) ≃ₗ[Rᵐᵒᵖ] (Π₀ _ : Λ, Module.RationalHull Rᵐᵒᵖ M) :=
  LinearEquiv.ofBijective (Module.rationalHullDirectSumToDirectSum (fun _ : Λ ↦ M) h)
    (Module.bijective_rationalHullDirectSumToDirectSum_const M h)

@[simp]
theorem Module.rationalHullConstDFinsuppEquiv_apply_rationalHullEmbed
    (h : IsRightNoetherianRing R ∨ Finite Λ) (x : Π₀ _ : Λ, M) (k : Λ) :
    Module.rationalHullConstDFinsuppEquiv M h
      (Module.rationalHullEmbed Rᵐᵒᵖ (Π₀ _ : Λ, M) x) k =
      Module.rationalHullEmbed Rᵐᵒᵖ M (x k) :=
  Module.rationalHullDirectSumToDirectSum_apply_rationalHullEmbed (fun _ : Λ ↦ M) h x k

private theorem isRationallyComplete_finsupp_rationalHull
    (h : IsRightNoetherianRing R ∨ Finite Λ) :
    Module.IsRationallyComplete Rᵐᵒᵖ (Λ →₀ Module.RationalHull Rᵐᵒᵖ M) := by
  classical
  exact (finsuppLequivDFinsupp Rᵐᵒᵖ).symm.isRationallyComplete_iff.mp
    (Module.isRationallyComplete_dfinsupp (fun _ : Λ ↦ Module.RationalHull Rᵐᵒᵖ M) h)

private theorem finsupp_mapRange_rationalHullEmbed_injective :
    Function.Injective (Finsupp.mapRange.linearMap (Module.rationalHullEmbed Rᵐᵒᵖ M) :
      (Λ →₀ M) →ₗ[Rᵐᵒᵖ] (Λ →₀ Module.RationalHull Rᵐᵒᵖ M)) :=
  Finsupp.mapRange_injective _ (map_zero _) (Module.rationalHullEmbed_injective Rᵐᵒᵖ M)

private theorem isDenseSubmodule_range_finsupp_mapRange_rationalHullEmbed :
    (LinearMap.range (Finsupp.mapRange.linearMap (Module.rationalHullEmbed Rᵐᵒᵖ M) :
      (Λ →₀ M) →ₗ[Rᵐᵒᵖ] (Λ →₀ Module.RationalHull Rᵐᵒᵖ M))).IsDenseSubmodule := by
  classical
  let eF : (Λ →₀ Module.RationalHull Rᵐᵒᵖ M) ≃ₗ[Rᵐᵒᵖ] (Π₀ _ : Λ, Module.RationalHull Rᵐᵒᵖ M) :=
    finsuppLequivDFinsupp Rᵐᵒᵖ
  let g : (Λ →₀ M) →ₗ[Rᵐᵒᵖ] (Λ →₀ Module.RationalHull Rᵐᵒᵖ M) :=
    Finsupp.mapRange.linearMap (Module.rationalHullEmbed Rᵐᵒᵖ M)
  have hmap : (LinearMap.range g).map (eF : _ →ₗ[Rᵐᵒᵖ] _) = Submodule.dfinsuppSubmodule
      (fun _ : Λ ↦ LinearMap.range (Module.rationalHullEmbed Rᵐᵒᵖ M)) := by
    ext z; rw [Submodule.mem_map, Submodule.mem_dfinsuppSubmodule_iff]
    refine ⟨fun ⟨_, ⟨x, hx⟩, hz⟩ k ↦ hz ▸ hx ▸ ⟨x k, rfl⟩, fun hz ↦ ?_⟩
    refine ⟨eF.symm z, ⟨∑ k ∈ z.support, Finsupp.single k (hz k).choose, ?_⟩, eF.apply_symm_apply z⟩
    ext j; change Finsupp.lapply (R := Rᵐᵒᵖ) j
      (g (∑ k ∈ z.support, Finsupp.single k (hz k).choose)) = (eF.symm z) j
    rw [map_sum, map_sum]
    by_cases hj : j ∈ z.support
    · rw [Finset.sum_eq_single j
        (fun k _ hkj ↦ by simp [g, Finsupp.single_eq_of_ne (Ne.symm hkj)])
        (fun hj' ↦ absurd hj hj')]
      simpa [g, eF] using (hz j).choose_spec
    · rw [Finset.sum_eq_zero fun k hk ↦ by
        simp [g, Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hk hj).symm]]
      simpa [eF] using (DFinsupp.notMem_support_iff.mp hj).symm
  rw [← Submodule.isDenseSubmodule_map_equiv_iff eF, hmap,
    Submodule.dfinsuppSubmodule_isDenseSubmodule_iff]
  exact fun _ _ ↦ Module.isDenseSubmodule_range_rationalHullEmbed Rᵐᵒᵖ M

/-- Canonical $R^{\mathrm{op}}$-linear isomorphism $\widetilde{E}(M^{(\Lambda)}) \simeq_R
\widetilde{E}(M)^{(\Lambda)}$ on `Λ →₀ M`. -/
noncomputable def Module.rationalHullFinsuppEquiv (h : IsRightNoetherianRing R ∨ Finite Λ) :
    Module.RationalHull Rᵐᵒᵖ (Λ →₀ M) ≃ₗ[Rᵐᵒᵖ] (Λ →₀ Module.RationalHull Rᵐᵒᵖ M) :=
  have := isRationallyComplete_finsupp_rationalHull (Λ := Λ) M h
  rationalHullEquivOfDense (finsupp_mapRange_rationalHullEmbed_injective (Λ := Λ) M)
    (isDenseSubmodule_range_finsupp_mapRange_rationalHullEmbed (Λ := Λ) M)

@[simp]
theorem Module.rationalHullFinsuppEquiv_apply_rationalHullEmbed
    (h : IsRightNoetherianRing R ∨ Finite Λ) (x : Λ →₀ M) :
    Module.rationalHullFinsuppEquiv M h (Module.rationalHullEmbed Rᵐᵒᵖ (Λ →₀ M) x) =
      Finsupp.mapRange.linearMap (Module.rationalHullEmbed Rᵐᵒᵖ M) x :=
  have := isRationallyComplete_finsupp_rationalHull (Λ := Λ) M h
  rationalHullEquivOfDense_apply_rationalHullEmbed
    (finsupp_mapRange_rationalHullEmbed_injective (Λ := Λ) M)
    (isDenseSubmodule_range_finsupp_mapRange_rationalHullEmbed (Λ := Λ) M) x

@[simp]
theorem Module.rationalHullFinsuppEquiv_comp_rationalHullEmbed
    (h : IsRightNoetherianRing R ∨ Finite Λ) :
    (Module.rationalHullFinsuppEquiv M h :
      Module.RationalHull Rᵐᵒᵖ (Λ →₀ M) →ₗ[Rᵐᵒᵖ] (Λ →₀ Module.RationalHull Rᵐᵒᵖ M)) ∘ₗ
      Module.rationalHullEmbed Rᵐᵒᵖ (Λ →₀ M) =
      Finsupp.mapRange.linearMap (Module.rationalHullEmbed Rᵐᵒᵖ M) :=
  LinearMap.ext (Module.rationalHullFinsuppEquiv_apply_rationalHullEmbed M h)

end DirectSumConst

/-! ### 4. Storrer's Theorem on Singular Simple Modules and `ℤ`-Witness -/

section StorrerSingularSimple

open scoped Papers.arxiv_2309_12621.ZMod

/-- A family `S : Λ → Type u` of right $R$-modules is a **representative family for singular simple
modules** if each `S i` is simple, distinct indices have non-isomorphic modules, and every singular
simple right $R$-module in `Type u` is isomorphic to some `S i`. -/
@[expose]
def Module.IsSingularSimpleRepFamily {R : Type u} [Ring R] {Λ : Type u} (S : Λ → Type u)
    [∀ i, AddCommGroup (S i)] [∀ i, Module Rᵐᵒᵖ (S i)] : Prop :=
  (∀ i : Λ, IsSimpleModule Rᵐᵒᵖ (S i)) ∧
    Pairwise (fun i j ↦ IsEmpty (S i ≃ₗ[Rᵐᵒᵖ] S j)) ∧
    ∀ (V : Type u) [AddCommGroup V] [Module Rᵐᵒᵖ V] [IsSimpleModule Rᵐᵒᵖ V],
      Module.singularSubmodule Rᵐᵒᵖ V = ⊤ → ∃ i : Λ, Nonempty (V ≃ₗ[Rᵐᵒᵖ] S i)

/-- Propositional unfolding of `Module.IsSingularSimpleRepFamily`. -/
theorem Module.isSingularSimpleRepFamily_def {R : Type u} [Ring R] {Λ : Type u} (S : Λ → Type u)
    [∀ i, AddCommGroup (S i)] [∀ i, Module Rᵐᵒᵖ (S i)] :
    Module.IsSingularSimpleRepFamily (R := R) S =
      ((∀ i : Λ, IsSimpleModule Rᵐᵒᵖ (S i)) ∧
        Pairwise (fun i j ↦ IsEmpty (S i ≃ₗ[Rᵐᵒᵖ] S j)) ∧
        ∀ (V : Type u) [AddCommGroup V] [Module Rᵐᵒᵖ V] [IsSimpleModule Rᵐᵒᵖ V],
          Module.singularSubmodule Rᵐᵒᵖ V = ⊤ → ∃ i : Λ, Nonempty (V ≃ₗ[Rᵐᵒᵖ] S i)) := rfl

@[grind =]
theorem Module.isSingularSimpleRepFamily_iff {R : Type u} [Ring R] {Λ : Type u} {S : Λ → Type u}
    [∀ i, AddCommGroup (S i)] [∀ i, Module Rᵐᵒᵖ (S i)] :
    Module.IsSingularSimpleRepFamily (R := R) S ↔
      (∀ i : Λ, IsSimpleModule Rᵐᵒᵖ (S i)) ∧
        Pairwise (fun i j ↦ IsEmpty (S i ≃ₗ[Rᵐᵒᵖ] S j)) ∧
        ∀ (V : Type u) [AddCommGroup V] [Module Rᵐᵒᵖ V] [IsSimpleModule Rᵐᵒᵖ V],
          Module.singularSubmodule Rᵐᵒᵖ V = ⊤ → ∃ i : Λ, Nonempty (V ≃ₗ[Rᵐᵒᵖ] S i) := Iff.rfl

/-- Every singular simple right $R$-module is isomorphic to `S i` for a unique index `i : Λ`. -/
theorem Module.IsSingularSimpleRepFamily.existsUnique_equiv {R : Type u} [Ring R] {Λ : Type u}
    {S : Λ → Type u} [∀ i, AddCommGroup (S i)] [∀ i, Module Rᵐᵒᵖ (S i)]
    (hS : Module.IsSingularSimpleRepFamily (R := R) S)
    (V : Type u) [AddCommGroup V] [Module Rᵐᵒᵖ V] [IsSimpleModule Rᵐᵒᵖ V]
    (hV : Module.singularSubmodule Rᵐᵒᵖ V = ⊤) : ∃! i : Λ, Nonempty (V ≃ₗ[Rᵐᵒᵖ] S i) := by
  obtain ⟨i, hi⟩ := hS.2.2 V hV
  exact ⟨i, hi, fun j hj ↦ by_contra fun hij ↦ (hS.2.1 hij).false (hj.some.symm.trans hi.some)⟩

/-- If every singular simple right $R$-module in `Type u` is isomorphic to some `S i`, then any
right $R$-module $M$ admitting an embedding $\bigoplus_{i \in \Lambda} S_i \hookrightarrow M$ is
rationally complete. -/
theorem Module.isRationallyComplete_of_injective_dfinsupp {R : Type u} [Ring R] {Λ : Type u}
    (S : Λ → Type u) [∀ i, AddCommGroup (S i)] [∀ i, Module Rᵐᵒᵖ (S i)]
    (h_rep : ∀ (V : Type u) [AddCommGroup V] [Module Rᵐᵒᵖ V] [IsSimpleModule Rᵐᵒᵖ V],
      Module.singularSubmodule Rᵐᵒᵖ V = ⊤ → ∃ i : Λ, Nonempty (V ≃ₗ[Rᵐᵒᵖ] S i))
    {M : Type u} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (f : (Π₀ i, S i) →ₗ[Rᵐᵒᵖ] M) (hf : Function.Injective f) :
    Module.IsRationallyComplete Rᵐᵒᵖ M := by
  classical
  rw [Module.isRationallyComplete_iff]; intro F _ _ g hg hden x; by_contra hx
  let N : Submodule Rᵐᵒᵖ F := LinearMap.range g
  let I : Ideal Rᵐᵒᵖ := N.comap (LinearMap.toSpanSingleton Rᵐᵒᵖ F x)
  have hI_ne_top : I ≠ ⊤ := fun htop ↦ hx (by
    have h1 : (1 : Rᵐᵒᵖ) ∈ I := htop ▸ Submodule.mem_top; simpa [I, N] using h1)
  obtain ⟨𝔪, h𝔪_max, hI𝔪⟩ := Ideal.exists_le_maximal I hI_ne_top
  have h𝔪_ess : TauCeti.IsEssential 𝔪 :=
    (hden.isEssential.comap (LinearMap.toSpanSingleton Rᵐᵒᵖ F x)).mono hI𝔪
  let V : Type u := Rᵐᵒᵖ ⧸ 𝔪
  have : IsSimpleModule Rᵐᵒᵖ V := isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp h𝔪_max)
  have hV_sing : Module.singularSubmodule Rᵐᵒᵖ V = ⊤ := by
    rw [eq_top_iff]; intro v _; obtain ⟨b, rfl⟩ := 𝔪.mkQ_surjective v
    rw [Module.mem_singularSubmodule_iff]
    have htor : (Ideal.torsionOf Rᵐᵒᵖ V (𝔪.mkQ b) : Submodule Rᵐᵒᵖ Rᵐᵒᵖ) =
        Submodule.comap (LinearMap.mulRight Rᵐᵒᵖ b) 𝔪 := by
      ext a; change a • Submodule.Quotient.mk b = (0 : Rᵐᵒᵖ ⧸ 𝔪) ↔ a * b ∈ 𝔪
      have hsmul : (a • Submodule.Quotient.mk b : Rᵐᵒᵖ ⧸ 𝔪) = Submodule.Quotient.mk (a * b) := by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul]
      rw [hsmul, Submodule.Quotient.mk_eq_zero]
    exact htor ▸ h𝔪_ess.comap (LinearMap.mulRight Rᵐᵒᵖ b)
  obtain ⟨i, ⟨e⟩⟩ := h_rep V hV_sing
  let P : Submodule Rᵐᵒᵖ F := N ⊔ Submodule.span Rᵐᵒᵖ {x}; let N' := N.comap P.subtype
  let μ : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] P ⧸ N' := N'.mkQ ∘ₗ ((LinearMap.toSpanSingleton Rᵐᵒᵖ F x).codRestrict P
    fun a ↦ Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨a, rfl⟩))
  let α : (Rᵐᵒᵖ ⧸ I) →ₗ[Rᵐᵒᵖ] P ⧸ N' :=
    I.liftQ μ fun a ha ↦ LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero N').mpr ha)
  have hα_bij : Function.Bijective α := ⟨fun q₁ q₂ hq ↦ by
    obtain ⟨a₁, rfl⟩ := I.mkQ_surjective q₁; obtain ⟨a₂, rfl⟩ := I.mkQ_surjective q₂
    have hsub : α (I.mkQ (a₁ - a₂)) = 0 := by rw [map_sub, map_sub, hq, sub_self]
    exact (Submodule.Quotient.eq I).mpr ((Submodule.Quotient.mk_eq_zero N').mp hsub), fun q ↦ by
    obtain ⟨⟨p, hp⟩, rfl⟩ := N'.mkQ_surjective q
    obtain ⟨n, hn, y, hy, rfl⟩ := Submodule.mem_sup.mp hp
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    refine ⟨I.mkQ a, ?_⟩; change N'.mkQ ⟨a • x, _⟩ = N'.mkQ ⟨n + a • x, hp⟩
    symm; rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    change (⟨n + a • x, hp⟩ : P) - ⟨a • x, _⟩ ∈ N'; simpa [N'] using hn⟩
  let eα : (Rᵐᵒᵖ ⧸ I) ≃ₗ[Rᵐᵒᵖ] P ⧸ N' := LinearEquiv.ofBijective α hα_bij
  let ψ : (P ⧸ N') →ₗ[Rᵐᵒᵖ] F :=
    g ∘ₗ f ∘ₗ DFinsupp.lsingle i ∘ₗ e.toLinearMap ∘ₗ Submodule.factor hI𝔪 ∘ₗ eα.symm.toLinearMap
  have hsub := Submodule.isDenseSubmodule_iff_forall_subsingleton_quotient_hom.mp hden P le_sup_left
  have hψ0 : ψ = 0 := Subsingleton.elim ψ 0
  have heval : ψ (eα (I.mkQ 1)) = g (f (DFinsupp.single i (e (𝔪.mkQ 1)))) := by
    change g (f (DFinsupp.single i (e (Submodule.factor hI𝔪 (eα.symm (eα (I.mkQ 1))))))) = _
    rw [eα.symm_apply_apply]; rfl
  rw [hψ0, LinearMap.zero_apply] at heval
  have hmk1 : 𝔪.mkQ 1 ≠ 0 := fun h0 ↦
    h𝔪_max.ne_top ((Ideal.eq_top_iff_one 𝔪).mpr ((Submodule.Quotient.mk_eq_zero 𝔪).mp h0))
  exact hmk1 (e.injective (DFinsupp.single_injective (hf (hg (heval.symm.trans (by simp))))))

/-- **Storrer's rational-completeness criterion**: for any representative family
`hS : Module.IsSingularSimpleRepFamily S`, every right $R$-module $M$ containing
$\bigoplus_{i \in \Lambda} S_i$ is rationally complete. -/
theorem Module.IsSingularSimpleRepFamily.isRationallyComplete_of_injective {R : Type u} [Ring R]
    {Λ : Type u} {S : Λ → Type u} [∀ i, AddCommGroup (S i)] [∀ i, Module Rᵐᵒᵖ (S i)]
    (hS : Module.IsSingularSimpleRepFamily (R := R) S) {M : Type u} [AddCommGroup M]
    [Module Rᵐᵒᵖ M] (f : (Π₀ i, S i) →ₗ[Rᵐᵒᵖ] M) (hf : Function.Injective f) :
    Module.IsRationallyComplete Rᵐᵒᵖ M :=
  Module.isRationallyComplete_of_injective_dfinsupp S hS.2.2 f hf

/-- Distinct primes yield non-isomorphic simple right `ℤ`-modules `ZMod p`. -/
theorem ZMod.pairwise_isEmpty_linearEquiv_intOp :
    Pairwise fun p q : {p : ℕ // p.Prime} ↦ IsEmpty (ZMod p.1 ≃ₗ[ℤᵐᵒᵖ] ZMod q.1) := by
  intro p q hpq; refine ⟨fun e ↦ hpq (Subtype.ext ?_)⟩
  have : NeZero p.1 := ⟨p.2.ne_zero⟩; have : NeZero q.1 := ⟨q.2.ne_zero⟩
  simpa [Nat.card_zmod] using Nat.card_congr e.toEquiv

/-- For every prime $p$, `ZMod p` is singular as a right `ℤ`-module (`singularSubmodule = ⊤`). -/
theorem ZMod.singularSubmodule_intOp_eq_top (p : ℕ) [Fact p.Prime] :
    Module.singularSubmodule ℤᵐᵒᵖ (ZMod p) = ⊤ := by
  have hp : p.Prime := Fact.out; rw [eq_top_iff]; intro u _
  rw [Module.mem_singularSubmodule_iff, TauCeti.isEssential_iff_forall_exists_smul]
  intro r hr; obtain ⟨n, rfl⟩ := MulOpposite.op_surjective r
  refine ⟨MulOpposite.op (p : ℤ), ?_, ?_⟩
  · rw [Ideal.mem_torsionOf_iff, smul_eq_mul, ← MulOpposite.op_mul, op_int_smul_eq_zsmul,
      zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, zero_mul]
  · rw [smul_eq_mul, ← MulOpposite.op_mul]
    exact fun h0 ↦ mul_ne_zero (fun hn0 ↦ hr (by simp [hn0]))
      (Int.natCast_ne_zero.mpr hp.ne_zero) (MulOpposite.op_injective h0)

private theorem isSimpleModule_intOp_zmod (p : ℕ) [Fact p.Prime] :
    IsSimpleModule ℤᵐᵒᵖ (ZMod p) where
  eq_bot_or_eq_top N := or_iff_not_imp_left.mpr fun hne ↦ eq_top_iff.mpr fun v _ ↦ by
    obtain ⟨u, huN, hu0⟩ := (Submodule.ne_bot_iff _).mp hne; let w : ZMod p := u⁻¹ * v
    have hw : MulOpposite.op (w.val : ℤ) • u = v := by
      rw [op_int_smul_eq_zsmul, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      calc (u⁻¹ * v) * u = u⁻¹ * (u * v) := by ring
        _ = v := inv_mul_cancel_left₀ hu0 v
    exact hw ▸ N.smul_mem _ huN

/-- Every simple right `ℤ`-module is isomorphic to `ZMod p` for some prime $p$. -/
theorem Int.exists_prime_zmod_linearEquiv_of_isSimpleModule (V : Type) [AddCommGroup V]
    [Module ℤᵐᵒᵖ V] [IsSimpleModule ℤᵐᵒᵖ V] :
    ∃ p : {p : ℕ // p.Prime}, Nonempty (V ≃ₗ[ℤᵐᵒᵖ] ZMod p.1) := by
  obtain ⟨m, ⟨e₀⟩⟩ := exists_maximalRightIdeal_linearEquiv_of_isSimpleModule ℤ V
  have hm_coatom : IsCoatom m.1 := (isSimpleModule_quotient_iff_isCoatom m.1).mp m.2
  let J : Ideal ℤ :=
    { carrier := m.1, add_mem' := m.1.add_mem, zero_mem' := m.1.zero_mem,
      smul_mem' := fun a {b} hb ↦ by
        have := m.1.smul_mem (MulOpposite.op a) hb
        rwa [op_int_smul_eq_zsmul, zsmul_eq_mul] at this }
  have hJ_max : J.IsMaximal := by
    rw [Ideal.isMaximal_def]; refine ⟨fun htop ↦ hm_coatom.1 ?_, fun K hJK ↦ ?_⟩
    · ext x; exact ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ show x ∈ J from htop ▸ Submodule.mem_top⟩
    · let K' : Submodule ℤᵐᵒᵖ ℤ :=
        { carrier := K, add_mem' := K.add_mem, zero_mem' := K.zero_mem,
          smul_mem' := fun r {b} hb ↦ by
            obtain ⟨a, rfl⟩ := MulOpposite.op_surjective r
            rw [op_int_smul_eq_zsmul]; exact K.smul_mem a hb }
      have hK'top := hm_coatom.2 K' (lt_of_le_of_ne (fun x hx ↦ hJK.le hx) fun heq ↦
        hJK.ne (SetLike.ext fun x ↦ SetLike.ext_iff.mp heq x))
      ext x; exact ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ show x ∈ K' from hK'top ▸ Submodule.mem_top⟩
  have hJ_ne_bot : J ≠ ⊥ := fun hbot ↦ by
    have hlt : J < Ideal.span {(2 : ℤ)} := by
      rw [hbot, bot_lt_iff_ne_bot, Ne, Ideal.span_singleton_eq_bot]; decide
    have htop : Ideal.span {(2 : ℤ)} = ⊤ := (Ideal.isMaximal_def.mp hJ_max).2 _ hlt
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : ℤ) ∈ _)
    omega
  obtain ⟨p, hp, hJp⟩ := (Ideal.isPrime_int_iff.mp hJ_max.isPrime).resolve_left hJ_ne_bot
  let eQ : (ℤ ⧸ m.1) ≃+ (ℤ ⧸ Ideal.span {(p : ℤ)}) :=
    { toFun := fun q ↦ Quotient.liftOn' q Submodule.Quotient.mk fun a b hab ↦
        (Submodule.Quotient.eq _).mpr
          (by have : a - b ∈ J := (Submodule.quotientRel_def m.1).mp hab; rwa [hJp] at this)
      invFun := fun q ↦ Quotient.liftOn' q Submodule.Quotient.mk fun a b hab ↦
        (Submodule.Quotient.eq m.1).mpr
          (by have : a - b ∈ Ideal.span {(p : ℤ)} := (Submodule.quotientRel_def _).mp hab
              rwa [← hJp] at this)
      left_inv := fun q ↦ by obtain ⟨a, rfl⟩ := m.1.mkQ_surjective q; rfl
      right_inv := fun q ↦ by obtain ⟨a, rfl⟩ := (Ideal.span {(p : ℤ)}).mkQ_surjective q; rfl
      map_add' := fun q₁ q₂ ↦ by
        obtain ⟨a₁, rfl⟩ := m.1.mkQ_surjective q₁
        obtain ⟨a₂, rfl⟩ := m.1.mkQ_surjective q₂; rfl }
  exact ⟨⟨p, hp⟩, ⟨e₀.trans (addEquivToIntOpLinearEquiv
    (eQ.trans (Int.quotientSpanNatEquivZMod p).toAddEquiv))⟩⟩

/-- `{ZMod p}_{p prime}` forms a complete irredundant family of singular simple right
`ℤ`-modules (`Module.IsSingularSimpleRepFamily`). -/
theorem Int.isSingularSimpleRepFamily_zmod :
    Module.IsSingularSimpleRepFamily (R := ℤ) (fun p : {p : ℕ // p.Prime} ↦ ZMod p.1) :=
  ⟨fun p ↦ @isSimpleModule_intOp_zmod p.1 ⟨p.2⟩, ZMod.pairwise_isEmpty_linearEquiv_intOp,
    fun V _ _ _ _ ↦ Int.exists_prime_zmod_linearEquiv_of_isSimpleModule V⟩

/-- Every right `ℤ`-module containing $\bigoplus_{p\text{ prime}} \mathbb{Z}_p$ is rationally
complete. -/
theorem Int.isRationallyComplete_of_injective_dfinsupp_zmod {M : Type} [AddCommGroup M]
    [Module ℤᵐᵒᵖ M] (f : (Π₀ p : {p : ℕ // p.Prime}, ZMod p.1) →ₗ[ℤᵐᵒᵖ] M)
    (hf : Function.Injective f) : Module.IsRationallyComplete ℤᵐᵒᵖ M :=
  Int.isSingularSimpleRepFamily_zmod.isRationallyComplete_of_injective f hf

/-- The direct sum $\bigoplus_{p\text{ prime}} \mathbb{Z}_p$ is rationally complete over `ℤ`. -/
theorem Int.isRationallyComplete_dfinsupp_zmod :
    Module.IsRationallyComplete ℤᵐᵒᵖ (Π₀ p : {p : ℕ // p.Prime}, ZMod p.1) :=
  Int.isRationallyComplete_of_injective_dfinsupp_zmod LinearMap.id Function.injective_id

/-- Although `ℤ` is not rationally complete on its own, the product
$\left(\bigoplus_{p\text{ prime}} \mathbb{Z}_p\right) \oplus \mathbb{Z}$ is rationally complete as
a right `ℤ`-module. -/
theorem Int.isRationallyComplete_dfinsupp_zmod_prod_int :
    Module.IsRationallyComplete ℤᵐᵒᵖ ((Π₀ p : {p : ℕ // p.Prime}, ZMod p.1) × ℤ) :=
  Int.isRationallyComplete_of_injective_dfinsupp_zmod
    (LinearMap.inl ℤᵐᵒᵖ (Π₀ p : {p : ℕ // p.Prime}, ZMod p.1) ℤ) (Prod.mk_left_injective 0)

end StorrerSingularSimple

end Papers.arxiv_2309_12621
