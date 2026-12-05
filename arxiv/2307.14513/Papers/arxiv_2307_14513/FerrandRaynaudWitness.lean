module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majid Rahro Zargar, Ghader Ghasemi, "On the
   dimension of cofinite modules", arXiv:2307.14513, https://arxiv.org/abs/2307.14513. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Depth.LocalCohomology
public import PaperLib.RingTheory.Gorenstein.MaximalCohenMacaulay
public import Mathlib.RingTheory.KrullDimension.Basic

import PaperLib.RingTheory.AdicCompletion.Dimension
import PaperLib.RingTheory.AdicCompletion.Module
import PaperLib.RingTheory.AdicCompletion.Semilocal
import PaperLib.RingTheory.LocalCohomology.RightDerived
import PaperLib.RingTheory.Noetherian.Formanek
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.AdicCompletion.Flat.Basic
import TauCeti.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.Depth.Basic
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.KrullDimension.Regular
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# The Ferrand–Raynaud / Hochster 2-Dimensional Local Domain Witness and `[B4, Cor. 3.6]`

This module formalizes two foundational ingredients for the non-complete counterexample remark in
Section 2 of Majid Rahro Zargar and Ghader Ghasemi, *On the dimension of cofinite modules*
(`arXiv:2307.14513`):

1. **Bahmanpour's non-finiteness criterion (`[B4, Cor. 3.6]`)**: over any 2-dimensional Noetherian
   local domain `(R, 𝔪)` admitting no nonzero maximal Cohen–Macaulay module, the first local
   cohomology module `H^1_𝔪(R)` is not finitely generated over `R`.
2. **Explicit Ferrand–Raynaud / Hochster witness**: an explicit 2-dimensional Noetherian local
   domain `FerrandRaynaudRing` (constructed by gluing two maximal ideals of a semilocal
   localization of `K[X₀, X₁]` over `K = Frac(ℚ[T₀, T₁, ...])` via `K ≃+* RatFunc K`) that has
   no nonzero maximal Cohen–Macaulay modules, hence fails finite generation of `H^1_𝔪(R)`.

## Main declarations

- `Papers.«arxiv-2307.14513».localCohomology_one_not_finite_of_no_mcm`: `[B4, Cor. 3.6]`.
- `Papers.«arxiv-2307.14513».FerrandRaynaudRing`: explicit 2-dimensional Noetherian local domain
  without nonzero maximal Cohen–Macaulay modules, with `CommRing`, `IsDomain`, `IsLocalRing`, and
  `IsNoetherianRing` instances.
- `Papers.«arxiv-2307.14513».ferrandRaynaudRing_ringKrullDim`:
  `ringKrullDim FerrandRaynaudRing = 2`.
- `Papers.«arxiv-2307.14513».ferrandRaynaudRing_no_nonzero_mcm`: every maximal Cohen–Macaulay
  module over `FerrandRaynaudRing` is subsingleton.
- `Papers.«arxiv-2307.14513».ferrandRaynaudRing_localCohomology_one_not_finite`: non-finiteness of
  `H^1_𝔪(FerrandRaynaudRing)`.
- `Papers.«arxiv-2307.14513».exists_twoDim_noetherian_local_domain_no_nonzero_mcm`: existential
  witness bundling `FerrandRaynaudRing` and its properties.

## Source correspondence

- `main.tex`, Section 2, Remark (L254–256), citing `[HOK, §1]`,
  `[FR]`, and `[B4, Corollary 3.6]`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2307_14513

section BahmanpourCor36

universe u

open CategoryTheory IsLocalRing

private lemma exists_pow_annihilating_of_finite_powerTorsion {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {I : Ideal R}
    (hpt : I.powerTorsion M = ⊤) :
    ∃ t : ℕ, 1 ≤ t ∧ ∀ a ∈ I ^ t, ∀ z : M, a • z = 0 := by
  classical
  obtain ⟨s, hs⟩ := Module.finite_def.mp ‹Module.Finite R M›
  have hex : ∀ z ∈ s, ∃ n : ℕ, ∀ a ∈ I ^ n, a • z = 0 := fun z _ ↦
    Ideal.mem_powerTorsion_iff.mp (hpt ▸ Submodule.mem_top)
  choose n hn using hex
  let t : ℕ := (s.attach.sup fun z ↦ n z.1 z.2) + 1
  refine ⟨t, Nat.le_add_left 1 _, fun a ha z ↦ ?_⟩
  refine Submodule.span_induction (p := fun w _ ↦ a • w = 0) (fun w hw ↦ ?_) (smul_zero a)
    (fun _ _ _ _ hu hv ↦ by rw [smul_add, hu, hv, add_zero])
    (fun _ _ _ hu ↦ by rw [smul_comm, hu, smul_zero]) (hs ▸ Submodule.mem_top)
  have hle : n w hw ≤ t :=
    (Finset.le_sup (f := fun u : s ↦ n u.1 u.2) (Finset.mem_attach s ⟨w, hw⟩)).trans
      (Nat.le_succ _)
  exact hn w hw a (Ideal.pow_le_pow_right hle ha)

private lemma powerTorsion_self_eq_bot_of_isDomain {R : Type*} [CommRing R] [IsDomain R]
    {I : Ideal R} (hI : I ≠ ⊥) : I.powerTorsion R = ⊥ := by
  rw [eq_bot_iff]; intro r hr; rw [Submodule.mem_bot]
  obtain ⟨y, hyI, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨n, hn⟩ := Ideal.mem_powerTorsion_iff.mp hr
  have hmul : y ^ n * r = 0 := by simpa [smul_eq_mul] using hn (y ^ n) (Ideal.pow_mem_pow hyI n)
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero n hy0)

public section

/-- **Bahmanpour (`[B4, Corollary 3.6]`)**: over a 2-dimensional Noetherian local domain `(R, 𝔪)`
that admits no nonzero maximal Cohen–Macaulay module, the first local cohomology module `H^1_𝔪(R)`
is not finitely generated over `R`. -/
theorem localCohomology_one_not_finite_of_no_mcm
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    (hdim : ringKrullDim R = 2)
    (hmcm : ∀ (M : Type u) [AddCommGroup M] [Module R M],
      Module.IsMaximalCohenMacaulay R M → Subsingleton M) :
    ¬ Module.Finite R
      ((localCohomology (IsLocalRing.maximalIdeal R) 1).obj (ModuleCat.of R R)) := by
  intro hfin
  set m : Ideal R := IsLocalRing.maximalIdeal R
  have hm_ne : m ≠ ⊥ := fun hbot ↦ by
    have h0 : ringKrullDim R = 0 :=
      ringKrullDim_eq_zero_of_isField (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hbot)
    rw [hdim] at h0; exact (by decide : (2 : WithBot ℕ∞) ≠ 0) h0
  obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm_ne
  obtain ⟨t, _, ht_ann⟩ := exists_pow_annihilating_of_finite_powerTorsion
    (localCohomology.powerTorsion_obj_eq_top m 1 (ModuleCat.of R R))
  set x : R := y ^ t
  have hx_ne : x ≠ 0 := pow_ne_zero t hy_ne
  have hx_ann : ∀ z : (localCohomology m 1).obj (ModuleCat.of R R), x • z = 0 :=
    fun z ↦ ht_ann x (Ideal.pow_mem_pow hy_mem t) z
  let K₀ : Submodule R R := Ideal.span {x}
  let Q₁ : Submodule R (R ⧸ K₀) := m.powerTorsion (R ⧸ K₀)
  let L : Submodule R R := Q₁.comap K₀.mkQ
  have hK₀_le_L : K₀ ≤ L := fun z hz ↦ by
    change K₀.mkQ z ∈ Q₁; rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K₀).mpr hz]
    exact Q₁.zero_mem
  let i₁ : K₀ →ₗ[R] L := Submodule.inclusion hK₀_le_L
  let p₁ : L →ₗ[R] Q₁ := (K₀.mkQ.comp L.subtype).codRestrict Q₁ fun z ↦ z.2
  have hex₁ : Function.Exact i₁ p₁ := fun z ↦
    ⟨fun hz ↦ by
      have hz0 : K₀.mkQ z.1 = 0 := congrArg Subtype.val hz
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz0
      exact ⟨⟨z.1, hz0⟩, Subtype.ext rfl⟩,
    fun ⟨w, hw⟩ ↦ hw ▸ Subtype.ext ((Submodule.Quotient.mk_eq_zero K₀).mpr w.2)⟩
  let S₁ : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.mk (ModuleCat.ofHom i₁) (ModuleCat.ofHom p₁)
      (ModuleCat.hom_ext (LinearMap.ext fun w ↦ (hex₁ (i₁ w)).mpr ⟨w, rfl⟩))
  let S₂ : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.mk (ModuleCat.ofHom K₀.subtype) (ModuleCat.ofHom K₀.mkQ)
      (ModuleCat.hom_ext (LinearMap.ext fun w ↦
        (LinearMap.exact_subtype_mkQ K₀ (K₀.subtype w)).mpr ⟨w, rfl⟩))
  have hp₁_surj : Function.Surjective p₁ := fun ⟨q, hq⟩ ↦ by
    obtain ⟨r, rfl⟩ := K₀.mkQ_surjective q; exact ⟨⟨r, hq⟩, Subtype.ext rfl⟩
  have hS₁ : S₁.ShortExact :=
    ModuleCat.shortComplex_shortExact S₁ hex₁ (Submodule.inclusion_injective hK₀_le_L) hp₁_surj
  have hS₂ : S₂.ShortExact := ModuleCat.shortComplex_shortExact S₂
    (LinearMap.exact_subtype_mkQ K₀) K₀.injective_subtype K₀.mkQ_surjective
  let ψ : S₁ ⟶ S₂ :=
    { τ₁ := 𝟙 (ModuleCat.of R K₀), τ₂ := ModuleCat.ofHom L.subtype
      τ₃ := ModuleCat.ofHom Q₁.subtype, comm₁₂ := rfl, comm₂₃ := rfl }
  have hQ₁_pt : m.powerTorsion S₁.X₃ = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨q, hq⟩ _
    obtain ⟨n, hn⟩ := Ideal.mem_powerTorsion_iff.mp hq
    exact Ideal.mem_powerTorsion_iff.mpr ⟨n, fun a ha ↦ Subtype.ext (hn a ha)⟩
  have hQ₁_zero : Limits.IsZero ((localCohomology m 1).obj S₁.X₃) :=
    localCohomology.isZero_succ_of_powerTorsion_eq_top m S₁.X₃ hQ₁_pt 0
  have hψ₃_surj : Function.Surjective ((localCohomology m 0).map ψ.τ₃) := fun z ↦ by
    let q : Q₁ := localCohomology.zeroObjLinearEquiv m S₂.X₃ z
    refine ⟨(localCohomology.zeroObjLinearEquiv m S₁.X₃).symm
      ⟨q, hQ₁_pt ▸ Submodule.mem_top⟩, ?_⟩
    apply (localCohomology.zeroObjLinearEquiv m S₂.X₃).injective; apply Subtype.ext
    rw [localCohomology.coe_zeroObjLinearEquiv_map]
    change Q₁.subtype ((localCohomology.zeroObjLinearEquiv m S₁.X₃
      ((localCohomology.zeroObjLinearEquiv m S₁.X₃).symm _)).1) = q.1
    rw [(localCohomology.zeroObjLinearEquiv m S₁.X₃).apply_symm_apply]; rfl
  let mulX : R →ₗ[R] R := x • LinearMap.id
  have hmulX_inj : Function.Injective mulX := fun a b hab ↦ by
    change x • a = x • b at hab; rw [smul_eq_mul, smul_eq_mul] at hab
    exact mul_left_cancel₀ hx_ne hab
  have hmulX_range : LinearMap.range mulX = K₀ := by
    ext r; simp only [LinearMap.mem_range, mulX, LinearMap.smul_apply, LinearMap.id_apply,
      smul_eq_mul, K₀, Ideal.mem_span_singleton]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩⟩
  let eK₀ : R ≃ₗ[R] K₀ :=
    (LinearEquiv.ofInjective mulX hmulX_inj).trans (LinearEquiv.ofEq _ _ hmulX_range)
  have hS₂f_zero : (localCohomology m 1).map S₂.f = 0 := by
    have heK₀_comp : ModuleCat.ofHom eK₀.toLinearMap ≫ S₂.f = x • 𝟙 (ModuleCat.of R R) :=
      ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
    have hmap_comp : (localCohomology m 1).map (ModuleCat.ofHom eK₀.toLinearMap) ≫
        (localCohomology m 1).map S₂.f = 0 := by
      rw [← CategoryTheory.Functor.map_comp, heK₀_comp, CategoryTheory.Functor.map_smul,
        CategoryTheory.Functor.map_id]
      exact ModuleCat.hom_ext (LinearMap.ext fun z ↦ hx_ann z)
    have _ : IsIso ((localCohomology m 1).map (ModuleCat.ofHom eK₀.toLinearMap)) :=
      (localCohomology m 1).map_isIso eK₀.toModuleIso.hom
    exact (cancel_epi ((localCohomology m 1).map (ModuleCat.ofHom eK₀.toLinearMap))).mp
      (hmap_comp.trans Limits.comp_zero.symm)
  have hδ₂_surj : Function.Surjective (localCohomology.δ m hS₂ 0) := fun y ↦
    (localCohomology.function_exact_δ_map_f m hS₂ 0 y).mp (by rw [hS₂f_zero]; rfl)
  have hδ₁_surj : Function.Surjective (localCohomology.δ m hS₁ 0) := fun y ↦ by
    obtain ⟨z, hz⟩ := hδ₂_surj y; obtain ⟨w, hw⟩ := hψ₃_surj z; refine ⟨w, ?_⟩
    have hnat := localCohomology.δ_naturality m ψ hS₁ hS₂ 0
    rw [(localCohomology m 1).map_id _, Category.comp_id] at hnat
    change (localCohomology.δ m hS₁ 0) w = y; rw [hnat]
    change (localCohomology.δ m hS₂ 0) (((localCohomology m 0).map ψ.τ₃) w) = y; rw [hw, hz]
  have hS₁f_zero : (localCohomology m 1).map S₁.f = 0 := by
    have : Epi (localCohomology.δ m hS₁ 0) := (ModuleCat.epi_iff_surjective _).mpr hδ₁_surj
    rw [← cancel_epi (localCohomology.δ m hS₁ 0), localCohomology.δ_comp_map_f, Limits.comp_zero]
  have hH1_sub : Subsingleton ((localCohomology m 1).obj (ModuleCat.of R L)) := ⟨fun z₁ z₂ ↦ by
    suffices h0 : ∀ z : (localCohomology m 1).obj S₁.X₂, z = 0 from (h0 z₁).trans (h0 z₂).symm
    intro z
    obtain ⟨w, hw⟩ := (localCohomology.function_exact_map_f_map_g m hS₁ 1 z).mp
      (by rw [hQ₁_zero.eq_of_tgt ((localCohomology m 1).map S₁.g) 0]; rfl)
    rw [← hw, hS₁f_zero]; rfl⟩
  have hH0_sub : Subsingleton ((localCohomology m 0).obj (ModuleCat.of R L)) := by
    have hptR : m.powerTorsion R = ⊥ := powerTorsion_self_eq_bot_of_isDomain hm_ne
    have hptL : m.powerTorsion L = ⊥ := eq_bot_iff.mpr fun w hw ↦ by
      have hwR : (w : R) ∈ m.powerTorsion R :=
        m.map_powerTorsion_le L.subtype (Submodule.mem_map_of_mem hw)
      rw [hptR, Submodule.mem_bot] at hwR; exact (Submodule.mem_bot R).mpr (Subtype.ext hwR)
    have : Subsingleton (m.powerTorsion L) := hptL ▸ inferInstance
    exact (localCohomology.zeroObjLinearEquiv m (ModuleCat.of R L)).toEquiv.subsingleton
  have hdepth : (2 : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of R L) := by
    have _ : Module.Finite R L :=
      Module.finite_def.mpr (IsNoetherian.noetherian (⊤ : Submodule R L))
    rw [IsLocalRing.depth_eq_sSup_localCohomology (ModuleCat.of R L)]
    refine le_sSup fun i hi ↦ ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.cast_lt.mp hi) with h0 | rfl
    · rw [Nat.lt_one_iff.mp h0]; exact hH0_sub
    · exact hH1_sub
  have hmcmL : Module.IsMaximalCohenMacaulay R L :=
    ⟨Module.finite_def.mpr (IsNoetherian.noetherian (⊤ : Submodule R L)),
      hdim ▸ WithBot.coe_le_coe.mpr hdepth⟩
  have _ : Subsingleton L := hmcm L hmcmL
  exact (fun h0 ↦ hx_ne (congrArg Subtype.val h0))
    (Subsingleton.elim (⟨x, hK₀_le_L (Ideal.mem_span_singleton_self x)⟩ : L) 0)

end

end BahmanpourCor36

section FerrandRaynaudConstruction

open scoped TensorProduct

private def FRPolyRing : Type := MvPolynomial ℕ ℚ

private noncomputable local instance instCommRingFRPolyRing : CommRing FRPolyRing :=
  inferInstanceAs (CommRing (MvPolynomial ℕ ℚ))

private noncomputable local instance instIsDomainFRPolyRing : IsDomain FRPolyRing :=
  inferInstanceAs (IsDomain (MvPolynomial ℕ ℚ))

private noncomputable def FRField : Type := FractionRing FRPolyRing

private noncomputable local instance instFieldFRField : Field FRField :=
  inferInstanceAs (Field (FractionRing FRPolyRing))

private noncomputable local instance instAlgebraFRPolyField : Algebra FRPolyRing FRField :=
  inferInstanceAs (Algebra FRPolyRing (FractionRing FRPolyRing))

private local instance instIsFractionRingFRPolyField : IsFractionRing FRPolyRing FRField :=
  inferInstanceAs (IsFractionRing FRPolyRing (FractionRing FRPolyRing))

private abbrev FRAmbientPoly : Type := MvPolynomial (Fin 2) FRField

private def shiftOptEquiv : Option ℕ ≃ ℕ where
  toFun := Option.elim' 0 Nat.succ
  invFun n := match n with | 0 => none | k + 1 => some k
  left_inv x := by cases x <;> rfl
  right_inv n := by cases n <;> rfl

private noncomputable def polyShiftRingEquiv : Polynomial FRPolyRing ≃+* FRPolyRing :=
  ((MvPolynomial.optionEquivLeft ℚ ℕ).symm.trans
    (MvPolynomial.renameEquiv ℚ shiftOptEquiv)).toRingEquiv

private lemma exists_mul_eq_map_of_polynomial (p : Polynomial FRField) :
    ∃ (d : FRPolyRing) (p' : Polynomial FRPolyRing), d ≠ 0 ∧
      Polynomial.C (algebraMap FRPolyRing FRField d) * p =
        Polynomial.map (algebraMap FRPolyRing FRField) p' := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨d₁, p₁', hd₁, h₁⟩ := ih₁
    obtain ⟨d₂, p₂', hd₂, h₂⟩ := ih₂
    refine ⟨d₁ * d₂, Polynomial.C d₂ * p₁' + Polynomial.C d₁ * p₂', mul_ne_zero hd₁ hd₂, ?_⟩
    simp only [map_mul, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← h₁, ← h₂]
    ring
  | monomial n a =>
    obtain ⟨num, den, hden, rfl⟩ := IsFractionRing.div_surjective (A := FRPolyRing) a
    have hden0 : den ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hden
    refine ⟨den, Polynomial.monomial n num, hden0, ?_⟩
    rw [Polynomial.map_monomial, Polynomial.C_mul_monomial,
      mul_div_cancel₀ _ (IsFractionRing.to_map_eq_zero_iff.not.mpr hden0)]

private noncomputable def frFieldEquivRatFunc : FRField ≃+* RatFunc FRField := by
  let j : Polynomial FRPolyRing →+* RatFunc FRField :=
    (algebraMap (Polynomial FRField) (RatFunc FRField)).comp
      (Polynomial.mapRingHom (algebraMap FRPolyRing FRField))
  have hj_inj : Function.Injective j :=
    (IsFractionRing.injective (Polynomial FRField) (RatFunc FRField)).comp
      (Polynomial.map_injective _ (IsFractionRing.injective FRPolyRing FRField))
  let _ : Algebra (Polynomial FRPolyRing) (RatFunc FRField) := j.toAlgebra
  have _ : FaithfulSMul (Polynomial FRPolyRing) (RatFunc FRField) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hj_inj
  have hsurj : ∀ z : RatFunc FRField, ∃ x y : Polynomial FRPolyRing,
      z = algebraMap (Polynomial FRPolyRing) (RatFunc FRField) x /
        algebraMap (Polynomial FRPolyRing) (RatFunc FRField) y := fun z ↦ by
    obtain ⟨p, q, _, hz⟩ := IsFractionRing.div_surjective (A := Polynomial FRField) z
    obtain ⟨d₁, p', hd₁, hp'⟩ := exists_mul_eq_map_of_polynomial p
    obtain ⟨d₂, q', hd₂, hq'⟩ := exists_mul_eq_map_of_polynomial q
    refine ⟨Polynomial.C d₂ * p', Polynomial.C d₁ * q', ?_⟩
    have hc : algebraMap (Polynomial FRField) (RatFunc FRField)
        (Polynomial.C (algebraMap FRPolyRing FRField d₁ *
          algebraMap FRPolyRing FRField d₂)) ≠ 0 :=
      (IsFractionRing.to_map_eq_zero_iff.not).mpr (by rw [← map_mul]; simp [hd₁, hd₂])
    change z = j (Polynomial.C d₂ * p') / j (Polynomial.C d₁ * q')
    simp only [j, RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_mul, Polynomial.map_C, ← hp', ← hq']
    have hnum : Polynomial.C (algebraMap FRPolyRing FRField d₂) *
          (Polynomial.C (algebraMap FRPolyRing FRField d₁) * p) =
        Polynomial.C (algebraMap FRPolyRing FRField d₁ *
          algebraMap FRPolyRing FRField d₂) * p := by
      rw [← mul_assoc, ← Polynomial.C_mul, mul_comm (algebraMap FRPolyRing FRField d₂)]
    have hden : Polynomial.C (algebraMap FRPolyRing FRField d₁) *
          (Polynomial.C (algebraMap FRPolyRing FRField d₂) * q) =
        Polynomial.C (algebraMap FRPolyRing FRField d₁ *
          algebraMap FRPolyRing FRField d₂) * q := by rw [← mul_assoc, ← Polynomial.C_mul]
    rw [hnum, hden, (algebraMap (Polynomial FRField) (RatFunc FRField)).map_mul,
      (algebraMap (Polynomial FRField) (RatFunc FRField)).map_mul, mul_div_mul_left _ _ hc]
    exact hz.symm
  have _ : IsFractionRing (Polynomial FRPolyRing) (RatFunc FRField) :=
    IsFractionRing.of_field (R := Polynomial FRPolyRing) (K := RatFunc FRField) hsurj
  exact (IsFractionRing.ringEquivOfRingEquiv (A := Polynomial FRPolyRing) (K := RatFunc FRField)
    (B := FRPolyRing) (L := FRField) polyShiftRingEquiv).symm

private noncomputable def evalOneAlg : FRAmbientPoly →ₐ[FRField] Polynomial FRField :=
  MvPolynomial.aeval fun i : Fin 2 ↦ if i = 0 then 1 else Polynomial.X

private noncomputable def evalTwoAlg : FRAmbientPoly →ₐ[FRField] FRField :=
  MvPolynomial.aeval fun _ : Fin 2 ↦ (0 : FRField)

private noncomputable def evalX0Alg : FRAmbientPoly →ₐ[FRField] Polynomial FRField :=
  MvPolynomial.aeval fun i : Fin 2 ↦ if i = 0 then 0 else Polynomial.X

private noncomputable def frP1 : Ideal FRAmbientPoly :=
  Ideal.span {(MvPolynomial.X (0 : Fin 2) - 1 : FRAmbientPoly)}

private noncomputable def frP2 : Ideal FRAmbientPoly :=
  Ideal.span {(MvPolynomial.X (0 : Fin 2) : FRAmbientPoly), MvPolynomial.X (1 : Fin 2)}

private noncomputable def frPX0 : Ideal FRAmbientPoly :=
  Ideal.span {(MvPolynomial.X (0 : Fin 2) : FRAmbientPoly)}

private lemma ker_evalOneAlg : RingHom.ker evalOneAlg.toRingHom = frP1 := by
  refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  · have hdiff : Ideal.Quotient.mk frP1 f =
        Ideal.Quotient.mk frP1 (Polynomial.toMvPolynomial 1 (evalOneAlg f)) := by
      let φL : FRAmbientPoly →ₐ[FRField] FRAmbientPoly ⧸ frP1 := Ideal.Quotient.mkₐ FRField frP1
      let φR : FRAmbientPoly →ₐ[FRField] FRAmbientPoly ⧸ frP1 :=
        φL.comp ((Polynomial.toMvPolynomial 1).comp evalOneAlg)
      suffices h : φL = φR from congrArg (fun φ : _ →ₐ[FRField] _ ↦ φ f) h
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      fin_cases i <;> dsimp [φL, φR]
      · rw [show evalOneAlg (MvPolynomial.X 0) = 1 by simp [evalOneAlg]]
        change Ideal.Quotient.mk frP1 (MvPolynomial.X (0 : Fin 2)) =
          Ideal.Quotient.mk frP1 (Polynomial.toMvPolynomial 1 1)
        rw [map_one]; exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)
      · rw [show evalOneAlg (MvPolynomial.X 1) = Polynomial.X by simp [evalOneAlg]]
        change Ideal.Quotient.mk frP1 (MvPolynomial.X (1 : Fin 2)) =
          Ideal.Quotient.mk frP1 (Polynomial.toMvPolynomial 1 Polynomial.X)
        simp [Polynomial.toMvPolynomial]
    have h0 : evalOneAlg f = 0 := hf
    rwa [h0, map_zero, map_zero, Ideal.Quotient.eq_zero_iff_mem] at hdiff
  · change evalOneAlg (MvPolynomial.X (0 : Fin 2) - 1) = 0; simp [evalOneAlg]

private lemma ker_evalTwoAlg : RingHom.ker evalTwoAlg.toRingHom = frP2 := by
  refine le_antisymm (fun f hf ↦ ?_)
    (Ideal.span_le.mpr (by rintro x (rfl | rfl) <;> simp [evalTwoAlg]))
  · have hdiff : Ideal.Quotient.mk frP2 f =
        Ideal.Quotient.mk frP2 (MvPolynomial.C (evalTwoAlg f)) := by
      let φL : FRAmbientPoly →ₐ[FRField] FRAmbientPoly ⧸ frP2 := Ideal.Quotient.mkₐ FRField frP2
      let φR : FRAmbientPoly →ₐ[FRField] FRAmbientPoly ⧸ frP2 :=
        φL.comp ((Algebra.ofId FRField FRAmbientPoly).comp evalTwoAlg)
      suffices h : φL = φR from congrArg (fun φ : _ →ₐ[FRField] _ ↦ φ f) h
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      fin_cases i <;> dsimp [φL, φR]
      · rw [show evalTwoAlg (MvPolynomial.X 0) = 0 by simp [evalTwoAlg]]
        change Ideal.Quotient.mk frP2 (MvPolynomial.X (0 : Fin 2)) =
          Ideal.Quotient.mk frP2 (MvPolynomial.C (0 : FRField))
        rw [map_zero, map_zero, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (by simp)
      · rw [show evalTwoAlg (MvPolynomial.X 1) = 0 by simp [evalTwoAlg]]
        change Ideal.Quotient.mk frP2 (MvPolynomial.X (1 : Fin 2)) =
          Ideal.Quotient.mk frP2 (MvPolynomial.C (0 : FRField))
        rw [map_zero, map_zero, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (by simp)
    have h0 : evalTwoAlg f = 0 := hf
    rwa [h0, map_zero, map_zero, Ideal.Quotient.eq_zero_iff_mem] at hdiff

private lemma ker_evalX0Alg : RingHom.ker evalX0Alg.toRingHom = frPX0 := by
  refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  · have hdiff : Ideal.Quotient.mk frPX0 f =
        Ideal.Quotient.mk frPX0 (Polynomial.toMvPolynomial 1 (evalX0Alg f)) := by
      let φL : FRAmbientPoly →ₐ[FRField] FRAmbientPoly ⧸ frPX0 := Ideal.Quotient.mkₐ FRField frPX0
      let φR : FRAmbientPoly →ₐ[FRField] FRAmbientPoly ⧸ frPX0 :=
        φL.comp ((Polynomial.toMvPolynomial 1).comp evalX0Alg)
      suffices h : φL = φR from congrArg (fun φ : _ →ₐ[FRField] _ ↦ φ f) h
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      fin_cases i <;> dsimp [φL, φR]
      · rw [show evalX0Alg (MvPolynomial.X 0) = 0 by simp [evalX0Alg]]
        change Ideal.Quotient.mk frPX0 (MvPolynomial.X (0 : Fin 2)) =
          Ideal.Quotient.mk frPX0 (Polynomial.toMvPolynomial 1 0)
        rw [map_zero, map_zero, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_span_singleton_self _
      · rw [show evalX0Alg (MvPolynomial.X 1) = Polynomial.X by simp [evalX0Alg]]
        change Ideal.Quotient.mk frPX0 (MvPolynomial.X (1 : Fin 2)) =
          Ideal.Quotient.mk frPX0 (Polynomial.toMvPolynomial 1 Polynomial.X)
        simp [Polynomial.toMvPolynomial]
    have h0 : evalX0Alg f = 0 := hf
    rwa [h0, map_zero, map_zero, Ideal.Quotient.eq_zero_iff_mem] at hdiff
  · change evalX0Alg (MvPolynomial.X (0 : Fin 2)) = 0; simp [evalX0Alg]

private lemma evalOneAlg_toMvPolynomial (p : Polynomial FRField) :
    evalOneAlg (Polynomial.toMvPolynomial 1 p) = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [evalOneAlg, Polynomial.toMvPolynomial]

private lemma evalTwoAlg_surjective : Function.Surjective evalTwoAlg := fun c ↦
  ⟨MvPolynomial.C c, by simp [evalTwoAlg]⟩

private lemma frP1_isPrime : frP1.IsPrime :=
  ker_evalOneAlg ▸ RingHom.ker_isPrime evalOneAlg.toRingHom

private lemma frP2_isMaximal : frP2.IsMaximal :=
  ker_evalTwoAlg ▸ RingHom.ker_isMaximal_of_surjective evalTwoAlg.toRingHom evalTwoAlg_surjective

private lemma frPX0_isPrime : frPX0.IsPrime :=
  ker_evalX0Alg ▸ RingHom.ker_isPrime evalX0Alg.toRingHom

private local instance instIsPrimeFrP1 : frP1.IsPrime := frP1_isPrime
private local instance instIsPrimeFrP2 : frP2.IsPrime := frP2_isMaximal.isPrime
private local instance instIsPrimeFrPX0 : frPX0.IsPrime := frPX0_isPrime

private lemma frP1_not_le_frP2 : ¬ frP1 ≤ frP2 := by
  intro hle
  have hmem : (MvPolynomial.X (0 : Fin 2) - 1 : FRAmbientPoly) ∈ frP2 :=
    hle (Ideal.mem_span_singleton_self _)
  rw [← ker_evalTwoAlg, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
    map_one] at hmem
  simp [evalTwoAlg] at hmem

private noncomputable def frLocMonoid : Submonoid FRAmbientPoly :=
  frP1.primeCompl ⊓ frP2.primeCompl

private noncomputable def FRLocRing : Type := Localization frLocMonoid

private noncomputable local instance instCommRingFRLocRing : CommRing FRLocRing :=
  inferInstanceAs (CommRing (Localization frLocMonoid))

private noncomputable local instance instAlgebraFRAmbientLoc :
    Algebra FRAmbientPoly FRLocRing :=
  inferInstanceAs (Algebra FRAmbientPoly (Localization frLocMonoid))

private local instance instIsLocalizationFRLoc :
    IsLocalization frLocMonoid FRLocRing :=
  inferInstanceAs (IsLocalization frLocMonoid (Localization frLocMonoid))

private lemma frLocMonoid_le_nonZeroDivisors : frLocMonoid ≤ nonZeroDivisors FRAmbientPoly :=
  fun _ ha ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦ ha.1 (h0 ▸ frP1.zero_mem)

private lemma isDomain_frLocRing : IsDomain FRLocRing :=
  IsLocalization.isDomain_of_le_nonZeroDivisors FRLocRing frLocMonoid_le_nonZeroDivisors

private lemma isNoetherianRing_frLocRing : IsNoetherianRing FRLocRing :=
  IsLocalization.isNoetherianRing frLocMonoid FRLocRing inferInstance

private noncomputable def frN1 : Ideal FRLocRing :=
  frP1.map (algebraMap FRAmbientPoly FRLocRing)

private noncomputable def frN2 : Ideal FRLocRing :=
  frP2.map (algebraMap FRAmbientPoly FRLocRing)

private lemma disjoint_frLocMonoid_frP1 : Disjoint (frLocMonoid : Set FRAmbientPoly) frP1 :=
  Set.disjoint_left.mpr fun _ hxS hxp ↦ hxS.1 hxp

private lemma disjoint_frLocMonoid_frP2 : Disjoint (frLocMonoid : Set FRAmbientPoly) frP2 :=
  Set.disjoint_left.mpr fun _ hxS hxp ↦ hxS.2 hxp

private lemma frN1_isPrime : frN1.IsPrime :=
  IsLocalization.isPrime_of_isPrime_disjoint frLocMonoid FRLocRing frP1 frP1_isPrime
    disjoint_frLocMonoid_frP1

private lemma frN2_isPrime : frN2.IsPrime :=
  IsLocalization.isPrime_of_isPrime_disjoint frLocMonoid FRLocRing frP2 frP2_isMaximal.isPrime
    disjoint_frLocMonoid_frP2

private lemma frN1_under : frN1.under FRAmbientPoly = frP1 :=
  IsLocalization.under_map_of_isPrime_disjoint (I := frP1) frLocMonoid FRLocRing frP1_isPrime
    disjoint_frLocMonoid_frP1

private lemma frN2_under : frN2.under FRAmbientPoly = frP2 :=
  IsLocalization.under_map_of_isPrime_disjoint (I := frP2) frLocMonoid FRLocRing
    frP2_isMaximal.isPrime disjoint_frLocMonoid_frP2

private lemma fr_isPrime_le_frN1_or_frN2 {Q : Ideal FRLocRing} (hQ : Q.IsPrime) :
    Q ≤ frN1 ∨ Q ≤ frN2 := by
  have hdj : Disjoint (frLocMonoid : Set FRAmbientPoly) (Q.under FRAmbientPoly) :=
    ((IsLocalization.isPrime_iff_isPrime_disjoint frLocMonoid FRLocRing Q).mp hQ).2
  have hsub : (Q.under FRAmbientPoly : Set FRAmbientPoly) ⊆ (frP1 : Set FRAmbientPoly) ∪ frP2 := by
    intro a ha
    by_contra hnot
    simp only [Set.mem_union, SetLike.mem_coe, not_or] at hnot
    exact Set.disjoint_left.mp hdj ⟨hnot.1, hnot.2⟩ ha
  rcases Ideal.subset_union.mp hsub with h1 | h2
  · left
    rw [← IsLocalization.map_under (R := FRAmbientPoly) (S := FRLocRing) (M := frLocMonoid) Q]
    exact Ideal.map_mono h1
  · right
    rw [← IsLocalization.map_under (R := FRAmbientPoly) (S := FRLocRing) (M := frLocMonoid) Q]
    exact Ideal.map_mono h2

private lemma frN1_isMaximal : frN1.IsMaximal := by
  have _ : frN1.IsPrime := frN1_isPrime
  refine Ideal.isMaximal_iff.mpr
    ⟨(Ideal.ne_top_iff_one _).mp frN1_isPrime.ne_top, fun J x hNJ hxN hxJ ↦ ?_⟩
  by_contra h1
  have hJnt : J ≠ ⊤ := fun htop ↦ h1 (htop ▸ Submodule.mem_top)
  obtain ⟨M, hMmax, hJM⟩ := Ideal.exists_le_maximal J hJnt
  rcases fr_isPrime_le_frN1_or_frN2 hMmax.isPrime with hM1 | hM2
  · exact hxN (hM1 (hJM hxJ))
  · have hle : frP1 ≤ frP2 := by
      rw [← frN1_under, ← frN2_under]
      exact Ideal.comap_mono (hNJ.trans (hJM.trans hM2))
    exact frP1_not_le_frP2 hle

private lemma frN2_isMaximal : frN2.IsMaximal := by
  let _ : frP2.IsMaximal := frP2_isMaximal
  exact IsLocalization.isMaximal_of_isMaximal_disjoint frLocMonoid FRLocRing frP2
    disjoint_frLocMonoid_frP2

private lemma fr_isMaximal_eq_frN1_or_frN2 {M : Ideal FRLocRing} (hM : M.IsMaximal) :
    M = frN1 ∨ M = frN2 := by
  rcases fr_isPrime_le_frN1_or_frN2 hM.isPrime with h1 | h2
  · exact Or.inl (hM.eq_of_le frN1_isPrime.ne_top h1)
  · exact Or.inr (hM.eq_of_le frN2_isPrime.ne_top h2)

private noncomputable def frIdempE : FRLocRing :=
  algebraMap FRAmbientPoly FRLocRing (MvPolynomial.X 0)

private lemma frIdempE_mem_frN2 : frIdempE ∈ frN2 :=
  Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))

private lemma one_sub_frIdempE_mem_frN1 : 1 - frIdempE ∈ frN1 := by
  have h : 1 - frIdempE =
      algebraMap FRAmbientPoly FRLocRing (-(MvPolynomial.X (0 : Fin 2) - 1)) := by
    simp [frIdempE]
  rw [h]
  exact Ideal.mem_map_of_mem _ (frP1.neg_mem (Ideal.mem_span_singleton_self _))

private lemma frN1_isCoprime_frN2 : IsCoprime frN1 frN2 :=
  Ideal.isCoprime_iff_exists.mpr
    ⟨1 - frIdempE, one_sub_frIdempE_mem_frN1, frIdempE, frIdempE_mem_frN2, sub_add_cancel _ _⟩

private noncomputable def frLocQuotN2Equiv : (FRLocRing ⧸ frN2) ≃+* FRField := by
  have _ : frN2.IsPrime := frN2_isPrime
  have hle : frP2 ≤ frN2.comap (algebraMap FRAmbientPoly FRLocRing) :=
    show frP2 ≤ frN2.under FRAmbientPoly from frN2_under.ge
  have hmax : (frN2.under FRAmbientPoly).IsMaximal := by rw [frN2_under]; exact frP2_isMaximal
  have hsurj : Function.Surjective
      (Ideal.quotientMap frN2 (algebraMap FRAmbientPoly FRLocRing) hle) :=
    IsLocalization.surjective_quotientMap_of_maximal_of_localization frLocMonoid FRLocRing
      (I := frN2) (J := frP2) (H := hle) hmax
  have hinj : Function.Injective
      (Ideal.quotientMap frN2 (algebraMap FRAmbientPoly FRLocRing) hle) := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro q hq
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk frN2 (algebraMap FRAmbientPoly FRLocRing a) = 0 at hq
    rw [Ideal.Quotient.eq_zero_iff_mem] at hq ⊢
    change a ∈ frN2.under FRAmbientPoly at hq
    rwa [frN2_under] at hq
  let eAB : (FRAmbientPoly ⧸ frP2) ≃+* (FRLocRing ⧸ frN2) :=
    RingEquiv.ofBijective _ ⟨hinj, hsurj⟩
  let eAK : (FRAmbientPoly ⧸ frP2) ≃+* FRField :=
    (Ideal.quotEquivOfEq ker_evalTwoAlg.symm).trans
      (RingHom.quotientKerEquivOfSurjective evalTwoAlg_surjective)
  exact eAB.symm.trans eAK

private lemma evalTwoAlg_toMvPolynomial (q : Polynomial FRField) :
    evalTwoAlg (Polynomial.toMvPolynomial 1 q) = q.coeff 0 := by
  induction q using Polynomial.induction_on' with
  | add r₁ r₂ h₁ h₂ => simp [h₁, h₂]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_C_mul_X_pow]
    cases n <;> simp [evalTwoAlg, Polynomial.toMvPolynomial]

private noncomputable def frLocQuotN1Equiv : (FRLocRing ⧸ frN1) ≃+* RatFunc FRField := by
  let φ : FRAmbientPoly →+* RatFunc FRField :=
    (algebraMap (Polynomial FRField) (RatFunc FRField)).comp evalOneAlg.toRingHom
  have hunit : ∀ s : frLocMonoid, IsUnit (φ s) := fun ⟨s, hs⟩ ↦ by
    refine IsUnit.mk0 _ ?_
    intro h0
    have hs1 : evalOneAlg s = 0 :=
      (IsFractionRing.to_map_eq_zero_iff (R := Polynomial FRField) (K := RatFunc FRField)).mp h0
    have hsP : s ∈ frP1 := by
      rw [← ker_evalOneAlg]
      exact hs1
    exact hs.1 hsP
  let ψ : FRLocRing →+* RatFunc FRField := IsLocalization.lift hunit
  have hψ_surj : Function.Surjective ψ := fun z ↦ by
    classical
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial FRField) z
    have hq0 : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq
    let a : FRAmbientPoly := Polynomial.toMvPolynomial 1 p
    let b : FRAmbientPoly := if q.coeff 0 = 0 then
      Polynomial.toMvPolynomial 1 q + (MvPolynomial.X 0 - 1) else Polynomial.toMvPolynomial 1 q
    have ha_eval : evalOneAlg a = p := evalOneAlg_toMvPolynomial p
    have hb_eval : evalOneAlg b = q := by
      have hto : evalOneAlg (Polynomial.toMvPolynomial 1 q) = q := evalOneAlg_toMvPolynomial q
      have hx0 : evalOneAlg (MvPolynomial.X (0 : Fin 2) - 1 : FRAmbientPoly) = 0 := by
        simp [evalOneAlg]
      by_cases hc0 : q.coeff 0 = 0
      · simp only [b, hc0, ↓reduceIte, map_add, hto, hx0, add_zero]
      · simp only [b, hc0, ↓reduceIte, hto]
    have hb_eval2 : evalTwoAlg (Polynomial.toMvPolynomial 1 q) = q.coeff 0 :=
      evalTwoAlg_toMvPolynomial q
    have hbS : b ∈ frLocMonoid := by
      refine ⟨?_, ?_⟩
      · intro hbp1
        have hbp1' : b ∈ RingHom.ker evalOneAlg.toRingHom := ker_evalOneAlg ▸ hbp1
        rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hb_eval] at hbp1'
        exact hq0 hbp1'
      · intro hbp2
        have hbp2' : evalTwoAlg b = 0 := by rw [← ker_evalTwoAlg] at hbp2; exact hbp2
        have hx02 : evalTwoAlg (MvPolynomial.X (0 : Fin 2) - 1 : FRAmbientPoly) = -1 := by
          simp [evalTwoAlg]
        by_cases hc0 : q.coeff 0 = 0
        · simp only [b, hc0, ↓reduceIte, map_add, hb_eval2, hx02, zero_add, neg_eq_zero,
            one_ne_zero] at hbp2'
        · simp only [b, hc0, ↓reduceIte, hb_eval2] at hbp2'
    refine ⟨IsLocalization.mk' FRLocRing a ⟨b, hbS⟩, ?_⟩
    have hmul : ψ (IsLocalization.mk' FRLocRing a ⟨b, hbS⟩) *
        ψ (algebraMap FRAmbientPoly FRLocRing b) =
        ψ (algebraMap FRAmbientPoly FRLocRing a) := by
      rw [← map_mul, IsLocalization.mk'_spec]
    rw [IsLocalization.lift_eq, IsLocalization.lift_eq] at hmul
    have hqb : algebraMap (Polynomial FRField) (RatFunc FRField) q ≠ 0 :=
      (IsFractionRing.to_map_eq_zero_iff).not.mpr hq0
    apply mul_right_cancel₀ hqb
    simpa [φ, ha_eval, hb_eval, div_mul_cancel₀ _ hqb] using hmul
  have hψ_ker : RingHom.ker ψ = frN1 := by
    have hle : frN1 ≤ RingHom.ker ψ := by
      rw [frN1, Ideal.map_le_iff_le_comap]
      intro a ha
      change ψ (algebraMap FRAmbientPoly FRLocRing a) = 0
      rw [IsLocalization.lift_eq]
      have ha' : evalOneAlg a = 0 := by rwa [← ker_evalOneAlg] at ha
      simp [φ, ha']
    have hne : RingHom.ker ψ ≠ ⊤ := by
      intro htop
      have h1 : (1 : FRLocRing) ∈ RingHom.ker ψ := htop ▸ Submodule.mem_top
      rw [RingHom.mem_ker, map_one] at h1
      exact one_ne_zero h1
    exact (frN1_isMaximal.eq_of_le hne hle).symm
  exact (Ideal.quotEquivOfEq hψ_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hψ_surj)

private noncomputable def frGlueIso : (FRLocRing ⧸ frN2) ≃+* (FRLocRing ⧸ frN1) :=
  (frLocQuotN2Equiv.trans frFieldEquivRatFunc).trans frLocQuotN1Equiv.symm

private noncomputable def frSubring : Subring FRLocRing :=
  RingHom.eqLocus (Ideal.Quotient.mk frN1) (frGlueIso.toRingHom.comp (Ideal.Quotient.mk frN2))

private lemma inf_frN1_frN2_subset_frSubring :
    ((frN1 ⊓ frN2 : Ideal FRLocRing) : Set FRLocRing) ⊆ frSubring := by
  intro b hb
  change Ideal.Quotient.mk frN1 b = frGlueIso (Ideal.Quotient.mk frN2 b)
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb.1, Ideal.Quotient.eq_zero_iff_mem.mpr hb.2, map_zero]

private lemma frN1_inf_frN2_mem_frSubring {b : FRLocRing} (hb : b ∈ frN1 ⊓ frN2) :
    b ∈ frSubring := inf_frN1_frN2_subset_frSubring hb

private lemma frSubring_isUnit_iff {x : frSubring} :
    IsUnit x ↔ Ideal.Quotient.mk frN2 x.1 ≠ 0 := by
  have _ : IsDomain FRLocRing := isDomain_frLocRing
  constructor
  · intro hx h0
    rcases hx with ⟨u, hu⟩
    have h1 : x.1 * (u⁻¹ : (frSubring)ˣ).1.1 = 1 := by
      rw [← hu]
      exact congrArg Subtype.val u.mul_inv
    have hq := congrArg (Ideal.Quotient.mk frN2) h1
    rw [map_mul, h0, zero_mul, map_one] at hq
    have : Nontrivial (FRLocRing ⧸ frN2) :=
      Ideal.Quotient.nontrivial_iff.mpr frN2_isPrime.ne_top
    exact zero_ne_one hq
  · intro hne2
    have hne1 : Ideal.Quotient.mk frN1 x.1 ≠ 0 := by
      have hx : Ideal.Quotient.mk frN1 x.1 = frGlueIso (Ideal.Quotient.mk frN2 x.1) := x.2
      rw [hx]
      intro h0
      exact hne2 (frGlueIso.injective (h0.trans (map_zero frGlueIso).symm))
    have hunitB : IsUnit x.1 := by
      by_contra hnu
      have hnt : Ideal.span {x.1} ≠ ⊤ := Ideal.span_singleton_ne_top hnu
      obtain ⟨M, hMmax, hle⟩ := Ideal.exists_le_maximal _ hnt
      have hxM : x.1 ∈ M := hle (Ideal.mem_span_singleton_self _)
      rcases fr_isMaximal_eq_frN1_or_frN2 hMmax with rfl | rfl
      · exact hne1 (Ideal.Quotient.eq_zero_iff_mem.mpr hxM)
      · exact hne2 (Ideal.Quotient.eq_zero_iff_mem.mpr hxM)
    obtain ⟨u, hu⟩ := hunitB
    have hu_inv : x.1 * (u⁻¹ : FRLocRingˣ).1 = 1 := by simp [← hu]
    have hu_mem : (u⁻¹ : FRLocRingˣ).1 ∈ frSubring := by
      change Ideal.Quotient.mk frN1 (u⁻¹ : FRLocRingˣ).1 =
        frGlueIso (Ideal.Quotient.mk frN2 (u⁻¹ : FRLocRingˣ).1)
      have _ : frN1.IsPrime := frN1_isPrime
      have h1 : Ideal.Quotient.mk frN1 x.1 * Ideal.Quotient.mk frN1 (u⁻¹ : FRLocRingˣ).1 = 1 := by
        rw [← map_mul, hu_inv, map_one]
      have hx2 : Ideal.Quotient.mk frN1 x.1 = frGlueIso (Ideal.Quotient.mk frN2 x.1) := x.2
      have h2 : Ideal.Quotient.mk frN1 x.1 *
          frGlueIso (Ideal.Quotient.mk frN2 (u⁻¹ : FRLocRingˣ).1) = 1 := by
        rw [hx2, ← map_mul, ← map_mul, hu_inv, map_one, map_one]
      exact mul_left_cancel₀ hne1 (h1.trans h2.symm)
    refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹ : FRLocRingˣ).1, hu_mem⟩, Subtype.ext hu_inv⟩

private lemma isLocalRing_frSubring : IsLocalRing frSubring := by
  have _ : IsDomain FRLocRing := isDomain_frLocRing
  have _ : Nontrivial frSubring := inferInstance
  refine IsLocalRing.of_nonunits_add fun {x y} hx hy ↦ ?_
  rw [mem_nonunits_iff, frSubring_isUnit_iff, not_not] at hx hy ⊢
  change Ideal.Quotient.mk frN2 (x.1 + y.1) = 0
  rw [map_add, hx, hy, add_zero]

private lemma fr_exists_subring_add_mul_e (b : FRLocRing) :
    ∃ r₁ r₂ : frSubring, b = r₁.1 + r₂.1 * frIdempE := by
  let eCRT := Ideal.quotientInfRingEquivPiQuotient (fun i : Bool ↦ bif i then frN1 else frN2)
    fun a b hab ↦ by
      cases a <;> cases b <;>
        first | exact absurd rfl hab | exact frN1_isCoprime_frN2 | exact frN1_isCoprime_frN2.symm
  have hsurj : ∀ (y₁ : FRLocRing ⧸ frN1) (y₂ : FRLocRing ⧸ frN2),
      ∃ z : FRLocRing, Ideal.Quotient.mk frN1 z = y₁ ∧ Ideal.Quotient.mk frN2 z = y₂ := by
    intro y₁ y₂
    obtain ⟨q, hq⟩ := eCRT.surjective (fun i : Bool ↦ match i with | true => y₁ | false => y₂)
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨z, (congrFun hq true : _), (congrFun hq false : _)⟩
  obtain ⟨z₁, hz₁1, hz₁2⟩ := hsurj (frGlueIso (Ideal.Quotient.mk frN2 b)) (Ideal.Quotient.mk frN2 b)
  have hz₁_mem : z₁ ∈ frSubring := by
    change Ideal.Quotient.mk frN1 z₁ = frGlueIso (Ideal.Quotient.mk frN2 z₁); rw [hz₁1, hz₁2]
  let y_diff : FRLocRing ⧸ frN1 := Ideal.Quotient.mk frN1 b - frGlueIso (Ideal.Quotient.mk frN2 b)
  obtain ⟨z₂, hz₂1, hz₂2⟩ := hsurj y_diff (frGlueIso.symm y_diff)
  have hz₂_mem : z₂ ∈ frSubring := by
    change Ideal.Quotient.mk frN1 z₂ = frGlueIso (Ideal.Quotient.mk frN2 z₂)
    rw [hz₂1, hz₂2, frGlueIso.apply_symm_apply]
  have h1e : Ideal.Quotient.mk frN1 frIdempE = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk frN1), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (frN1.neg_mem_iff.mp (by simpa [neg_sub] using one_sub_frIdempE_mem_frN1))
  have h2e : Ideal.Quotient.mk frN2 frIdempE = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr frIdempE_mem_frN2
  have hd_mem : b - (z₁ + z₂ * frIdempE) ∈ frN1 ⊓ frN2 :=
    ⟨Ideal.Quotient.eq_zero_iff_mem.mp (by
        simp only [map_sub, map_add, map_mul, hz₁1, hz₂1, h1e, mul_one, y_diff]; ring),
      Ideal.Quotient.eq_zero_iff_mem.mp (by
        simp only [map_sub, map_add, map_mul, hz₁2, hz₂2, h2e, mul_zero, add_zero, sub_self])⟩
  refine ⟨⟨z₁, hz₁_mem⟩ + ⟨b - (z₁ + z₂ * frIdempE), frN1_inf_frN2_mem_frSubring hd_mem⟩,
    ⟨z₂, hz₂_mem⟩, by change b = z₁ + (b - (z₁ + z₂ * frIdempE)) + z₂ * frIdempE; ring⟩

public section

/-- Explicit 2-dimensional Noetherian local domain without nonzero maximal Cohen–Macaulay modules,
constructed by gluing the two maximal ideals of the semilocal localization of `K[X₀, X₁]` at
`(X₀ - 1)` and `(X₀, X₁)` over `K = Frac(ℚ[T₀, T₁, ...])` along `K ≃+* K(T)`. -/
def FerrandRaynaudRing : Type := ↥frSubring

/-- `CommRing` instance on `FerrandRaynaudRing`. -/
@[no_expose] noncomputable instance instCommRingFerrandRaynaudRing :
    CommRing FerrandRaynaudRing :=
  inferInstanceAs (CommRing ↥frSubring)

end

private noncomputable def ferrandRingEquivSubring : FerrandRaynaudRing ≃+* ↥frSubring where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

public section

/-- `FerrandRaynaudRing` is an integral domain. -/
instance instIsDomainFerrandRaynaudRing : IsDomain FerrandRaynaudRing :=
  have _ : IsDomain FRLocRing := isDomain_frLocRing
  ferrandRingEquivSubring.toMulEquiv.isDomain ↥frSubring

/-- `FerrandRaynaudRing` is a local ring. -/
instance instIsLocalRingFerrandRaynaudRing : IsLocalRing FerrandRaynaudRing :=
  have _ : IsLocalRing ↥frSubring := isLocalRing_frSubring
  ferrandRingEquivSubring.symm.isLocalRing

end

private noncomputable def frSubringToLoc : FerrandRaynaudRing →+* FRLocRing :=
  frSubring.subtype.comp ferrandRingEquivSubring.toRingHom

private lemma frSubringToLoc_injective : Function.Injective frSubringToLoc :=
  Subtype.val_injective.comp ferrandRingEquivSubring.injective

private lemma mem_maximalIdeal_ferrand_iff {x : FerrandRaynaudRing} :
    x ∈ IsLocalRing.maximalIdeal FerrandRaynaudRing ↔ frSubringToLoc x ∈ frN1 ⊓ frN2 := by
  have _ : IsLocalRing ↥frSubring := isLocalRing_frSubring
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hu : IsUnit x ↔ IsUnit (ferrandRingEquivSubring x) :=
    ⟨fun h ↦ h.map ferrandRingEquivSubring.toRingHom,
      fun h ↦ by simpa using h.map ferrandRingEquivSubring.symm.toRingHom⟩
  rw [hu, frSubring_isUnit_iff, not_not]
  have hval : (ferrandRingEquivSubring x).1 = frSubringToLoc x := rfl
  rw [hval, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨fun h2 ↦ ?_, fun h ↦ h.2⟩
  have h1 : Ideal.Quotient.mk frN1 (frSubringToLoc x) = 0 := by
    have hx_eq : Ideal.Quotient.mk frN1 (ferrandRingEquivSubring x).1 =
        frGlueIso (Ideal.Quotient.mk frN2 (ferrandRingEquivSubring x).1) :=
      (ferrandRingEquivSubring x).2
    rw [← hval, hx_eq, hval, Ideal.Quotient.eq_zero_iff_mem.mpr h2, map_zero]
  exact ⟨Ideal.Quotient.eq_zero_iff_mem.mp h1, h2⟩

private noncomputable local instance instAlgebraFerrandLoc :
    Algebra FerrandRaynaudRing FRLocRing :=
  frSubringToLoc.toAlgebra

private lemma finite_ferrand_loc : Module.Finite FerrandRaynaudRing FRLocRing := by
  have hsp : Submodule.span FerrandRaynaudRing ({(1 : FRLocRing), frIdempE} : Set FRLocRing) =
      ⊤ := by
    rw [eq_top_iff]
    intro b _
    obtain ⟨r₁, r₂, rfl⟩ := fr_exists_subring_add_mul_e b
    refine Submodule.add_mem _ ?_ ?_
    · have h1 : (r₁ : FRLocRing) = ferrandRingEquivSubring.symm r₁ • (1 : FRLocRing) := by
        rw [Algebra.smul_def, mul_one]; rfl
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    · have h2 : (r₂ : FRLocRing) * frIdempE = ferrandRingEquivSubring.symm r₂ • frIdempE := by
        rw [Algebra.smul_def]; rfl
      rw [h2]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  rw [Module.finite_def, ← hsp]
  exact Submodule.fg_span (Set.toFinite _)

private lemma isNoetherianRing_ferrand : IsNoetherianRing FerrandRaynaudRing :=
  have _ : IsNoetherianRing FRLocRing := isNoetherianRing_frLocRing
  have _ : Module.Finite FerrandRaynaudRing FRLocRing := finite_ferrand_loc
  (Algebra.isNoetherianRing_iff_of_finite_of_injective
    (R := FerrandRaynaudRing) (S := FRLocRing) frSubringToLoc_injective).mp inferInstance

public section

/-- `FerrandRaynaudRing` is a Noetherian ring. -/
instance instIsNoetherianRingFerrandRaynaudRing : IsNoetherianRing FerrandRaynaudRing :=
  isNoetherianRing_ferrand

end

private lemma ringKrullDim_frLocRing : ringKrullDim FRLocRing = 2 := by
  have hdimA : ringKrullDim FRAmbientPoly = 2 := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]; simp
  have hle : ringKrullDim FRLocRing ≤ 2 := by
    rw [← hdimA]
    let e := IsLocalization.primeSpectrumOrderIso frLocMonoid FRLocRing
    exact Order.krullDim_le_of_strictMono (fun q ↦ (e q).1) fun _ _ hlt ↦ e.strictMono hlt
  have hge : (2 : WithBot ℕ∞) ≤ ringKrullDim FRLocRing := by
    let p₀ : PrimeSpectrum FRAmbientPoly := ⟨⊥, Ideal.isPrime_bot⟩
    let p₁ : PrimeSpectrum FRAmbientPoly := ⟨frPX0, frPX0_isPrime⟩
    let p₂ : PrimeSpectrum FRAmbientPoly := ⟨frP2, frP2_isMaximal.isPrime⟩
    have hp₀₁ : p₀ < p₁ := lt_of_le_of_ne bot_le fun h ↦ MvPolynomial.X_ne_zero (0 : Fin 2)
      (Ideal.mem_bot.mp <| by
        rw [show (⊥ : Ideal FRAmbientPoly) = p₀.asIdeal from rfl, h]
        exact Ideal.mem_span_singleton_self _)
    have hp₁₂ : p₁ < p₂ := lt_of_le_of_ne
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (by simp)))) fun h ↦ by
      have h1 : (MvPolynomial.X (1 : Fin 2) : FRAmbientPoly) ∈ frPX0 := by
        have : (MvPolynomial.X (1 : Fin 2) : FRAmbientPoly) ∈ frP2 := Ideal.subset_span (by simp)
        rwa [← show p₁.asIdeal = frPX0 from rfl, h]
      rw [← ker_evalX0Alg, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1
      simp [evalX0Alg] at h1
    have hd : ∀ i : Fin 3, Disjoint (frLocMonoid : Set FRAmbientPoly)
        ((![p₀, p₁, p₂] i).asIdeal) := fun i ↦ by
      fin_cases i
      · exact Set.disjoint_left.mpr fun _ hx hbot ↦
          disjoint_frLocMonoid_frP2.le_bot ⟨hx, (bot_le : (⊥ : Ideal FRAmbientPoly) ≤ frP2) hbot⟩
      · exact Set.disjoint_left.mpr fun _ hx hpx0 ↦
          Set.disjoint_left.mp disjoint_frLocMonoid_frP2 hx (hp₁₂.le hpx0)
      · exact disjoint_frLocMonoid_frP2
    let e := (IsLocalization.primeSpectrumOrderIso frLocMonoid FRLocRing).symm
    refine Order.le_krullDim_iff.mpr ⟨⟨2, fun i ↦ e ⟨![p₀, p₁, p₂] i, hd i⟩, fun i ↦
      e.strictMono (by fin_cases i <;> [exact hp₀₁; exact hp₁₂])⟩, rfl⟩
  exact le_antisymm hle hge

private lemma ringKrullDim_ferrand : ringKrullDim FerrandRaynaudRing = 2 := by
  have _ : IsDomain FRLocRing := isDomain_frLocRing
  have _ : Module.Finite FerrandRaynaudRing FRLocRing := finite_ferrand_loc
  have _ : Algebra.IsIntegral FerrandRaynaudRing FRLocRing :=
    Algebra.IsIntegral.of_finite FerrandRaynaudRing FRLocRing
  have _ : FaithfulSMul FerrandRaynaudRing FRLocRing :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr frSubringToLoc_injective
  have h := TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul
    (R := FerrandRaynaudRing) (S := FRLocRing)
  exact h.symm.trans ringKrullDim_frLocRing

public section

/-- The Ferrand–Raynaud ring `FerrandRaynaudRing` has Krull dimension `2`. -/
theorem ferrandRaynaudRing_ringKrullDim : ringKrullDim FerrandRaynaudRing = 2 :=
  ringKrullDim_ferrand

end

private lemma map_maximalIdeal_ferrand_eq :
    (IsLocalRing.maximalIdeal FerrandRaynaudRing).map frSubringToLoc = frN1 ⊓ frN2 := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    exact mem_maximalIdeal_ferrand_iff.mp hx
  · intro b hb
    let x : FerrandRaynaudRing :=
      ferrandRingEquivSubring.symm ⟨b, frN1_inf_frN2_mem_frSubring hb⟩
    have hx : x ∈ IsLocalRing.maximalIdeal FerrandRaynaudRing :=
      mem_maximalIdeal_ferrand_iff.mpr (by simpa [x, frSubringToLoc] using hb)
    have hxb : frSubringToLoc x = b := by simp [x, frSubringToLoc]
    exact hxb ▸ Ideal.mem_map_of_mem frSubringToLoc hx

private noncomputable def frLocPowQuotEquiv (n : ℕ) :
    (FRLocRing ⧸ (IsLocalRing.maximalIdeal FerrandRaynaudRing ^ n •
      (⊤ : Submodule FerrandRaynaudRing FRLocRing))) ≃ₗ[FerrandRaynaudRing]
    (FRLocRing ⧸ ((frN1 ⊓ frN2) ^ n • (⊤ : Submodule FRLocRing FRLocRing))) :=
  let mR := IsLocalRing.maximalIdeal FerrandRaynaudRing
  have hsub_eq : (mR ^ n • (⊤ : Submodule FerrandRaynaudRing FRLocRing)) =
      (((frN1 ⊓ frN2) ^ n • (⊤ : Submodule FRLocRing FRLocRing)).restrictScalars
        FerrandRaynaudRing) := by
    rw [← map_maximalIdeal_ferrand_eq, ← Ideal.map_pow]
    exact (Submodule.restrictScalars_map_smul_eq (mR ^ n)
      (⊤ : Submodule FRLocRing FRLocRing)).symm
  let qFwd :
      (FRLocRing ⧸ (mR ^ n • (⊤ : Submodule FerrandRaynaudRing FRLocRing))) →ₗ[FerrandRaynaudRing]
        (FRLocRing ⧸ ((frN1 ⊓ frN2) ^ n • (⊤ : Submodule FRLocRing FRLocRing))) :=
    Submodule.liftQ (mR ^ n • ⊤)
      (((frN1 ⊓ frN2) ^ n • (⊤ : Submodule FRLocRing FRLocRing)).mkQ.restrictScalars
        FerrandRaynaudRing)
      fun b hb ↦ by
        rw [LinearMap.mem_ker, LinearMap.coe_restrictScalars, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        rw [hsub_eq] at hb; exact hb
  LinearEquiv.ofBijective qFwd
    ⟨fun z₁ z₂ hz ↦ by
        obtain ⟨b₁, rfl⟩ := Submodule.mkQ_surjective _ z₁
        obtain ⟨b₂, rfl⟩ := Submodule.mkQ_surjective _ z₂
        rw [← sub_eq_zero, ← map_sub] at hz ⊢
        change Submodule.mkQ ((frN1 ⊓ frN2) ^ n • (⊤ : Submodule FRLocRing FRLocRing))
          (b₁ - b₂) = 0 at hz
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
        exact (Submodule.Quotient.mk_eq_zero _).mpr (hsub_eq ▸ hz),
      fun z ↦ by obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ z; exact ⟨Submodule.mkQ _ b, rfl⟩⟩

private noncomputable def adicCompletionEquivLoc :
    AdicCompletion (IsLocalRing.maximalIdeal FerrandRaynaudRing) FRLocRing ≃ₗ[FerrandRaynaudRing]
      AdicCompletion (frN1 ⊓ frN2) FRLocRing :=
  let mR := IsLocalRing.maximalIdeal FerrandRaynaudRing
  let fwd : AdicCompletion mR FRLocRing →ₗ[FerrandRaynaudRing]
      AdicCompletion (frN1 ⊓ frN2) FRLocRing :=
    { toFun := fun x ↦ ⟨fun n ↦ frLocPowQuotEquiv n (AdicCompletion.eval mR FRLocRing n x),
        fun {m n} hle ↦ by
          dsimp only
          obtain ⟨b, hb⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval mR FRLocRing n x)
          have hm : AdicCompletion.eval mR FRLocRing m x = Submodule.mkQ _ b := by
            have htr := LinearMap.congr_fun
              (AdicCompletion.transitionMap_comp_eval mR FRLocRing hle) x
            rw [← htr, LinearMap.comp_apply, ← hb]; rfl
          change AdicCompletion.transitionMap (frN1 ⊓ frN2) FRLocRing hle
              (frLocPowQuotEquiv n (AdicCompletion.eval mR FRLocRing n x)) =
            frLocPowQuotEquiv m (AdicCompletion.eval mR FRLocRing m x)
          rw [← hb, hm]; rfl⟩
      map_add' := fun _ _ ↦ AdicCompletion.ext fun n ↦ (frLocPowQuotEquiv n).map_add _ _
      map_smul' := fun r _ ↦ AdicCompletion.ext fun n ↦ (frLocPowQuotEquiv n).map_smul r _ }
  let inv : AdicCompletion (frN1 ⊓ frN2) FRLocRing →ₗ[FerrandRaynaudRing]
      AdicCompletion mR FRLocRing :=
    { toFun := fun x ↦
        ⟨fun n ↦ (frLocPowQuotEquiv n).symm (AdicCompletion.eval (frN1 ⊓ frN2) FRLocRing n x),
        fun {m n} hle ↦ by
          dsimp only
          obtain ⟨b, hb⟩ := Submodule.mkQ_surjective _
            (AdicCompletion.eval (frN1 ⊓ frN2) FRLocRing n x)
          have hm : AdicCompletion.eval (frN1 ⊓ frN2) FRLocRing m x = Submodule.mkQ _ b := by
            have htr := LinearMap.congr_fun
              (AdicCompletion.transitionMap_comp_eval (frN1 ⊓ frN2) FRLocRing hle) x
            rw [← htr, LinearMap.comp_apply, ← hb]; rfl
          have hq (k : ℕ) : (frLocPowQuotEquiv k).symm (Submodule.mkQ _ b) = Submodule.mkQ _ b :=
            (frLocPowQuotEquiv k).symm_apply_eq.mpr rfl
          change AdicCompletion.transitionMap mR FRLocRing hle
              ((frLocPowQuotEquiv n).symm (AdicCompletion.eval (frN1 ⊓ frN2) FRLocRing n x)) =
            (frLocPowQuotEquiv m).symm (AdicCompletion.eval (frN1 ⊓ frN2) FRLocRing m x)
          rw [← hb, hm, hq n, hq m]; rfl⟩
      map_add' := fun _ _ ↦ AdicCompletion.ext fun n ↦ (frLocPowQuotEquiv n).symm.map_add _ _
      map_smul' := fun r _ ↦
        AdicCompletion.ext fun n ↦ (frLocPowQuotEquiv n).symm.map_smul r _ }
  LinearEquiv.ofLinearMap fwd inv
    (LinearMap.ext fun x ↦ AdicCompletion.ext fun n ↦ (frLocPowQuotEquiv n).apply_symm_apply _)
    (LinearMap.ext fun x ↦ AdicCompletion.ext fun n ↦ (frLocPowQuotEquiv n).symm_apply_apply _)

private lemma isDomain_and_dim_adicCompletion_frN1 :
    IsDomain (AdicCompletion frN1 FRLocRing) ∧
      ringKrullDim (AdicCompletion frN1 FRLocRing) = 1 := by
  have _ : IsDomain FRLocRing := isDomain_frLocRing
  have _ : IsNoetherianRing FRLocRing := isNoetherianRing_frLocRing
  have _ : frN1.IsPrime := frN1_isPrime
  let L := Localization.AtPrime frN1
  have _ : IsDomain L := IsLocalization.isDomain_of_atPrime L frN1
  have _ : IsNoetherianRing L := inferInstance
  let u₁ : FRLocRing := algebraMap FRAmbientPoly FRLocRing (MvPolynomial.X 0 - 1)
  have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ by
    have hx0 : (MvPolynomial.X (0 : Fin 2) - 1 : FRAmbientPoly) = 0 :=
      IsLocalization.injective FRLocRing frLocMonoid_le_nonZeroDivisors (by simpa [u₁] using h0)
    have hval := congrArg evalTwoAlg hx0; simp [evalTwoAlg] at hval
  have hu₁_nzd : u₁ ∈ nonZeroDivisors FRLocRing := mem_nonZeroDivisors_of_ne_zero hu₁_ne
  have hfrN1_span : frN1 = Ideal.span {u₁} := by
    rw [frN1, frP1, Ideal.map_span, Set.image_singleton]
  have hu₁_nu : ¬ IsUnit u₁ := fun hu ↦ frN1_isMaximal.ne_top
    (Ideal.eq_top_of_isUnit_mem _ (hfrN1_span ▸ Ideal.mem_span_singleton_self _) hu)
  have hn1_ht : frN1.height = 1 :=
    hfrN1_span ▸ Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors hu₁_nzd hu₁_nu
  have hmL : IsLocalRing.maximalIdeal L = Ideal.span {algebraMap FRLocRing L u₁} := by
    have hmap : frN1.map (algebraMap FRLocRing L) = Ideal.span {algebraMap FRLocRing L u₁} :=
      (congrArg (Ideal.map (algebraMap FRLocRing L)) hfrN1_span).trans
        (by rw [Ideal.map_span, Set.image_singleton])
    rw [← Localization.AtPrime.map_eq_maximalIdeal, hmap]
  have hu₁L_nzd : algebraMap FRLocRing L u₁ ∈ nonZeroDivisors L := mem_nonZeroDivisors_of_ne_zero
    fun h0 ↦ hu₁_ne
      (IsLocalization.injective L frN1.primeCompl_le_nonZeroDivisors (by simpa using h0))
  have _ : IsRegularLocalRing L :=
    TauCeti.IsRegularLocalRing.of_maximalIdeal_eq_span_singleton hu₁L_nzd hmL
  have _ : IsRegularLocalRing (AdicCompletion (IsLocalRing.maximalIdeal L) L) := inferInstance
  have _ : IsDomain (AdicCompletion (IsLocalRing.maximalIdeal L) L) :=
    TauCeti.IsRegularLocalRing.isDomain
  have hdimL : ringKrullDim L = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height frN1 L, hn1_ht]; rfl
  have hdimComp : ringKrullDim (AdicCompletion (IsLocalRing.maximalIdeal L) L) = 1 := by
    rw [TauCeti.AdicCompletion.ringKrullDim_eq, hdimL]
  let _ : frN1.IsMaximal := frN1_isMaximal
  let e : AdicCompletion frN1 FRLocRing ≃+* AdicCompletion (IsLocalRing.maximalIdeal L) L :=
    (AdicCompletion.localizationAtPrimeAlgEquiv frN1).toRingEquiv
  exact ⟨e.toMulEquiv.isDomain _, (ringKrullDim_eq_of_ringEquiv e).trans hdimComp⟩

private lemma adicCompletion_infAlgEquivProd_mapₐ {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {I J : Ideal S} (hIJ : IsCoprime I J) {K : Ideal R}
    (h1 : K ≤ I.comap (Algebra.ofId R S)) (h2 : K ≤ J.comap (Algebra.ofId R S))
    (h12 : K ≤ (I ⊓ J).comap (Algebra.ofId R S)) (x : AdicCompletion K R) :
    AdicCompletion.infAlgEquivProd hIJ (AdicCompletion.mapₐ (Algebra.ofId R S) h12 x) =
      (AdicCompletion.mapₐ (Algebra.ofId R S) h1 x,
        AdicCompletion.mapₐ (Algebra.ofId R S) h2 x) := by
  refine Prod.ext (AdicCompletion.ext_evalₐ fun n ↦ ?_) (AdicCompletion.ext_evalₐ fun n ↦ ?_)
  · obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ K n x)
    let y := AdicCompletion.mapₐ (Algebra.ofId R S) h12 x
    have hfst : (AdicCompletion.infAlgEquivProd hIJ y).1 = AdicCompletion.mapₐ (Algebra.ofId S S)
        (show I ⊓ J ≤ I.comap (Algebra.ofId S S) from inf_le_left) y :=
      AdicCompletion.infAlgEquivProd_fst hIJ y
    rw [hfst, AdicCompletion.evalₐ_mapₐ (Algebra.ofId S S) _ n y,
      AdicCompletion.evalₐ_mapₐ (Algebra.ofId R S) h12 n x,
      AdicCompletion.evalₐ_mapₐ (Algebra.ofId R S) h1 n x, ← hr]
    rfl
  · obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ K n x)
    let y := AdicCompletion.mapₐ (Algebra.ofId R S) h12 x
    have hsnd : (AdicCompletion.infAlgEquivProd hIJ y).2 = AdicCompletion.mapₐ (Algebra.ofId S S)
        (show I ⊓ J ≤ J.comap (Algebra.ofId S S) from inf_le_right) y :=
      AdicCompletion.infAlgEquivProd_snd hIJ y
    rw [hsnd, AdicCompletion.evalₐ_mapₐ (Algebra.ofId S S) _ n y,
      AdicCompletion.evalₐ_mapₐ (Algebra.ofId R S) h12 n x,
      AdicCompletion.evalₐ_mapₐ (Algebra.ofId R S) h2 n x, ← hr]
    rfl

private lemma ringKrullDim_quotient_ker_eq {S T E : Type*}
    [CommRing S] [CommRing T] [AddCommGroup E] [Module S E] [Module.Finite S E]
    (f : S →+* T) (π : E → T)
    (hadd : ∀ x y : E, π (x + y) = π x + π y)
    (hsmul : ∀ (r : S) (x : E), π (r • x) = f r * π x)
    (hsurj : Function.Surjective π) :
    ringKrullDim (S ⧸ RingHom.ker f) = ringKrullDim T := by
  let _ : Algebra S T := f.toAlgebra
  let _ : Algebra (S ⧸ RingHom.ker f) T := (RingHom.kerLift f).toAlgebra
  have _ : IsScalarTower S (S ⧸ RingHom.ker f) T :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      change f r = RingHom.kerLift f (Ideal.Quotient.mk (RingHom.ker f) r)
      rfl
  have _ : FaithfulSMul (S ⧸ RingHom.ker f) T :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.kerLift_injective f)
  let πL : E →ₗ[S] T := { toFun := π, map_add' := hadd, map_smul' := hsmul }
  have _ : Module.Finite S T := Module.Finite.of_surjective πL hsurj
  have _ : Module.Finite (S ⧸ RingHom.ker f) T :=
    Module.Finite.of_restrictScalars_finite S (S ⧸ RingHom.ker f) T
  have _ : Algebra.IsIntegral (S ⧸ RingHom.ker f) T :=
    Algebra.IsIntegral.of_finite (S ⧸ RingHom.ker f) T
  exact (TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul
    (R := S ⧸ RingHom.ker f) (S := T)).symm

private noncomputable abbrev frMaxIdeal : Ideal FerrandRaynaudRing :=
  IsLocalRing.maximalIdeal FerrandRaynaudRing

private noncomputable def frMapFst :
    AdicCompletion frMaxIdeal FerrandRaynaudRing →ₐ[FerrandRaynaudRing]
      AdicCompletion frN1 FRLocRing :=
  AdicCompletion.mapₐ (Algebra.ofId FerrandRaynaudRing FRLocRing)
    fun _ hx ↦ (mem_maximalIdeal_ferrand_iff.mp hx).1

private noncomputable def frMapSnd :
    AdicCompletion frMaxIdeal FerrandRaynaudRing →ₐ[FerrandRaynaudRing]
      AdicCompletion frN2 FRLocRing :=
  AdicCompletion.mapₐ (Algebra.ofId FerrandRaynaudRing FRLocRing)
    fun _ hx ↦ (mem_maximalIdeal_ferrand_iff.mp hx).2

private noncomputable def frPhiAlg :
    (AdicCompletion frMaxIdeal FerrandRaynaudRing ⊗[FerrandRaynaudRing] FRLocRing)
      →ₐ[FerrandRaynaudRing]
        (AdicCompletion frN1 FRLocRing × AdicCompletion frN2 FRLocRing) :=
  let j₁ : FRLocRing →ₐ[FerrandRaynaudRing] AdicCompletion frN1 FRLocRing :=
    { (algebraMap FRLocRing (AdicCompletion frN1 FRLocRing)) with commutes' := fun _ ↦ rfl }
  let j₂ : FRLocRing →ₐ[FerrandRaynaudRing] AdicCompletion frN2 FRLocRing :=
    { (algebraMap FRLocRing (AdicCompletion frN2 FRLocRing)) with commutes' := fun _ ↦ rfl }
  Algebra.TensorProduct.lift (frMapFst.prod frMapSnd) (j₁.prod j₂) (fun _ _ ↦ Commute.all _ _)

private lemma frPhiAlg_comp_includeLeft :
    frPhiAlg.comp Algebra.TensorProduct.includeLeft = frMapFst.prod frMapSnd := by
  unfold frPhiAlg
  exact Algebra.TensorProduct.lift_comp_includeLeft _ _ _

private lemma frPhiAlg_bijective : Function.Bijective frPhiAlg := by
  have _ : Module.Finite FerrandRaynaudRing FRLocRing := finite_ferrand_loc
  have hle1 : frMaxIdeal ≤ frN1.comap frSubringToLoc := fun _ hx ↦
    (mem_maximalIdeal_ferrand_iff.mp hx).1
  have hle2 : frMaxIdeal ≤ frN2.comap frSubringToLoc := fun _ hx ↦
    (mem_maximalIdeal_ferrand_iff.mp hx).2
  have hle12 : frMaxIdeal ≤ (frN1 ⊓ frN2).comap frSubringToLoc := fun _ hx ↦
    mem_maximalIdeal_ferrand_iff.mp hx
  let g : AdicCompletion frMaxIdeal FerrandRaynaudRing →ₐ[FerrandRaynaudRing]
      AdicCompletion (frN1 ⊓ frN2) FRLocRing :=
    AdicCompletion.mapₐ (Algebra.ofId FerrandRaynaudRing FRLocRing) hle12
  let e₀ := AdicCompletion.ofTensorProductEquivOfFiniteNoetherian frMaxIdeal FRLocRing
  let e₁ := adicCompletionEquivLoc
  let e₂ := AdicCompletion.infAlgEquivProd frN1_isCoprime_frN2
  have hcomp : ∀ z, frPhiAlg z = e₂ (e₁ (e₀ z)) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x b =>
      have hstep1 : e₁ (e₀ (x ⊗ₜ[FerrandRaynaudRing] b)) =
          g x * AdicCompletion.of (frN1 ⊓ frN2) FRLocRing b := by
        apply AdicCompletion.ext; intro n
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ frMaxIdeal n x)
        have hxn : x.val n =
            Ideal.Quotient.mk (frMaxIdeal ^ n • ⊤ : Ideal FerrandRaynaudRing) r := by
          have h1 := AdicCompletion.factor_evalₐ_eq_eval frMaxIdeal x
            (le_of_eq (by simp) :
              frMaxIdeal ^ n ≤ frMaxIdeal ^ n • (⊤ : Ideal FerrandRaynaudRing))
          change AdicCompletion.eval frMaxIdeal FerrandRaynaudRing n x = _
          rw [← h1, ← hr, Ideal.Quotient.factor_mk]
        have hgxn : (g x).val n =
            Ideal.Quotient.mk ((frN1 ⊓ frN2) ^ n • ⊤ : Ideal FRLocRing) (frSubringToLoc r) := by
          have hgx_eq : AdicCompletion.evalₐ (frN1 ⊓ frN2) n (g x) =
              Ideal.Quotient.mk ((frN1 ⊓ frN2) ^ n) (frSubringToLoc r) := by
            dsimp [g]
            rw [AdicCompletion.evalₐ_mapₐ (Algebra.ofId FerrandRaynaudRing FRLocRing) hle12 n x,
              ← hr]; rfl
          have h1 := AdicCompletion.factor_evalₐ_eq_eval (frN1 ⊓ frN2) (g x)
            (le_of_eq (by simp) :
              (frN1 ⊓ frN2) ^ n ≤ (frN1 ⊓ frN2) ^ n • (⊤ : Ideal FRLocRing))
          change AdicCompletion.eval (frN1 ⊓ frN2) FRLocRing n (g x) = _
          rw [← h1, hgx_eq, Ideal.Quotient.factor_mk]
        have hL : (e₀ (x ⊗ₜ[FerrandRaynaudRing] b)).val n =
            Submodule.mkQ (frMaxIdeal ^ n • (⊤ : Submodule FerrandRaynaudRing FRLocRing))
              (r • b) := by
          rw [AdicCompletion.ofTensorProductEquivOfFiniteNoetherian_apply,
            AdicCompletion.ofTensorProduct_tmul, AdicCompletion.smul_eval, hxn,
            AdicCompletion.of_apply]; rfl
        have hR : (g x * AdicCompletion.of (frN1 ⊓ frN2) FRLocRing b).val n =
            Submodule.mkQ ((frN1 ⊓ frN2) ^ n • (⊤ : Submodule FRLocRing FRLocRing)) (r • b) := by
          rw [AdicCompletion.val_mul, hgxn, AdicCompletion.of_apply]
          change Ideal.Quotient.mk ((frN1 ⊓ frN2) ^ n • ⊤) (frSubringToLoc r) *
              Ideal.Quotient.mk ((frN1 ⊓ frN2) ^ n • ⊤) b =
            Ideal.Quotient.mk ((frN1 ⊓ frN2) ^ n • ⊤) (frSubringToLoc r * b)
          rw [← map_mul]
        change frLocPowQuotEquiv n ((e₀ (x ⊗ₜ[FerrandRaynaudRing] b)).val n) = _
        rw [hL, hR]; rfl
      have he2g : e₂ (g x) = (frMapFst x, frMapSnd x) :=
        adicCompletion_infAlgEquivProd_mapₐ frN1_isCoprime_frN2 hle1 hle2 hle12 x
      rw [hstep1, map_mul, AdicCompletion.infAlgEquivProd_of, he2g]
      dsimp only [frPhiAlg]; rw [Algebra.TensorProduct.lift_tmul]; rfl
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  rw [show (⇑frPhiAlg) = ⇑e₂ ∘ ⇑e₁ ∘ ⇑e₀ from funext hcomp]
  exact e₂.bijective.comp (e₁.bijective.comp e₀.bijective)

private lemma fr_exists_minimalPrime_dim_one :
    ∃ Q₁ : Ideal (AdicCompletion frMaxIdeal FerrandRaynaudRing),
      Q₁ ∈ minimalPrimes (AdicCompletion frMaxIdeal FerrandRaynaudRing) ∧
        ringKrullDim (AdicCompletion frMaxIdeal FerrandRaynaudRing ⧸ Q₁) = 1 := by
  set Rhat := AdicCompletion frMaxIdeal FerrandRaynaudRing
  set T₁ := AdicCompletion frN1 FRLocRing
  have _ : Module.Finite FerrandRaynaudRing FRLocRing := finite_ferrand_loc
  obtain ⟨hdomT₁, hdimT₁⟩ := isDomain_and_dim_adicCompletion_frN1
  have _ : IsDomain T₁ := hdomT₁
  have hQ₁_prime : (RingHom.ker frMapFst.toRingHom).IsPrime :=
    RingHom.ker_isPrime frMapFst.toRingHom
  let inclL : Rhat →ₐ[FerrandRaynaudRing] (Rhat ⊗[FerrandRaynaudRing] FRLocRing) :=
    Algebra.TensorProduct.includeLeft
  have hincl_inj : Function.Injective inclL := by
    let mapIncl : (Rhat ⊗[FerrandRaynaudRing] FerrandRaynaudRing) →ₗ[Rhat]
        (Rhat ⊗[FerrandRaynaudRing] FRLocRing) :=
      TensorProduct.AlgebraTensorModule.map LinearMap.id
        (Algebra.linearMap FerrandRaynaudRing FRLocRing)
    rw [show (⇑inclL) = fun x ↦ mapIncl ((TensorProduct.rid FerrandRaynaudRing Rhat).symm x)
      from funext fun x ↦ by simp [inclL, mapIncl]]
    exact (AdicCompletion.tensor_map_id_left_injective_of_injective frMaxIdeal
      frSubringToLoc_injective).comp (TensorProduct.rid FerrandRaynaudRing Rhat).symm.injective
  have hprod_inj : Function.Injective (frMapFst.prod frMapSnd) := by
    rw [← frPhiAlg_comp_includeLeft]; exact frPhiAlg_bijective.1.comp hincl_inj
  let c₀ : FRAmbientPoly := (MvPolynomial.X 0 - 1) * MvPolynomial.X 0
  have hc₀_ne : c₀ ≠ 0 := mul_ne_zero (fun h0 ↦ by
    have hval := congrArg evalTwoAlg h0; simp [evalTwoAlg] at hval) (MvPolynomial.X_ne_zero 0)
  let cB : FRLocRing := algebraMap FRAmbientPoly FRLocRing c₀
  have hcB_ne : cB ≠ 0 := fun h0 ↦ hc₀_ne
    (IsLocalization.injective FRLocRing frLocMonoid_le_nonZeroDivisors (by simpa [cB] using h0))
  have hcB_mem : cB ∈ frN1 ⊓ frN2 :=
    ⟨Ideal.mem_map_of_mem _ (frP1.mul_mem_right _ (Ideal.mem_span_singleton_self _)),
      Ideal.mem_map_of_mem _ (frP2.mul_mem_left _ (Ideal.subset_span (by simp)))⟩
  let c : FerrandRaynaudRing :=
    ferrandRingEquivSubring.symm ⟨cB, frN1_inf_frN2_mem_frSubring hcB_mem⟩
  let mulC : FRLocRing →ₗ[FerrandRaynaudRing] FerrandRaynaudRing :=
    { toFun := fun b ↦ ferrandRingEquivSubring.symm
        ⟨cB * b, frN1_inf_frN2_mem_frSubring ((frN1 ⊓ frN2).mul_mem_right b hcB_mem)⟩
      map_add' := fun b₁ b₂ ↦ ferrandRingEquivSubring.injective (by
        simp only [map_add, RingEquiv.apply_symm_apply]; exact Subtype.ext (mul_add cB b₁ b₂))
      map_smul' := fun r b ↦ ferrandRingEquivSubring.injective (by
        rw [RingHom.id_apply, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply]
        exact Subtype.ext
          (show cB * (frSubringToLoc r * b) = frSubringToLoc r * (cB * b) by ring)) }
  let w : Rhat ⊗[FerrandRaynaudRing] FRLocRing :=
    (Equiv.ofBijective frPhiAlg frPhiAlg_bijective).symm (1, 0)
  let v : Rhat := (TensorProduct.rid FerrandRaynaudRing Rhat)
    (TensorProduct.AlgebraTensorModule.map
      (LinearMap.id : Rhat →ₗ[FerrandRaynaudRing] Rhat) mulC w)
  have hv_incl : inclL v = c • w := by
    have hgen : ∀ z : Rhat ⊗[FerrandRaynaudRing] FRLocRing,
        inclL ((TensorProduct.rid FerrandRaynaudRing Rhat)
          (TensorProduct.AlgebraTensorModule.map
            (LinearMap.id : Rhat →ₗ[FerrandRaynaudRing] Rhat) mulC z)) = c • z := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul x b =>
        simp only [TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply,
          TensorProduct.rid_tmul, inclL, Algebra.TensorProduct.includeLeft_apply,
          TensorProduct.smul_tmul', TensorProduct.smul_tmul]
        congr 1; rw [Algebra.smul_def, Algebra.smul_def, mul_one]
        change frSubringToLoc (mulC b) = frSubringToLoc c * b; simp [mulC, c, frSubringToLoc]
      | add z₁ z₂ h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]
    exact hgen w
  have hΦv : (frMapFst v, frMapSnd v) = (AdicCompletion.of frN1 FRLocRing cB, 0) := by
    have h1 := congrArg frPhiAlg hv_incl
    have hL : frPhiAlg (inclL v) = (frMapFst v, frMapSnd v) := by
      change (frPhiAlg.comp inclL) v = _; rw [frPhiAlg_comp_includeLeft]; rfl
    have hR : frPhiAlg (c • w) = (AdicCompletion.of frN1 FRLocRing cB, 0) := by
      rw [map_smul, show frPhiAlg w = (1, 0) from
        (Equiv.ofBijective frPhiAlg frPhiAlg_bijective).apply_symm_apply _]
      refine Prod.ext ?_ (by simp)
      change c • (1 : T₁) = AdicCompletion.of frN1 FRLocRing cB
      rw [Algebra.smul_def, mul_one, AdicCompletion.algebraMap_apply]
      change AdicCompletion.of frN1 FRLocRing (frSubringToLoc c) = _; simp [c, frSubringToLoc]
    exact hL.symm.trans (h1.trans hR)
  have hv_not_mem : v ∉ RingHom.ker frMapFst.toRingHom := by
    intro hvQ
    have hf₁v : frMapFst v = 0 := hvQ
    have hc0 : AdicCompletion.of frN1 FRLocRing cB = 0 := hf₁v ▸ (congrArg Prod.fst hΦv).symm
    have _ : IsDomain FRLocRing := isDomain_frLocRing
    have _ : IsNoetherianRing FRLocRing := isNoetherianRing_frLocRing
    have _ : frN1.IsPrime := frN1_isPrime
    let _ : frN1.IsMaximal := frN1_isMaximal
    let L := Localization.AtPrime frN1
    have _ : IsDomain L := IsLocalization.isDomain_of_atPrime L frN1
    have _ : IsNoetherianRing L := inferInstance
    have h1 := congrArg (AdicCompletion.localizationAtPrimeAlgEquiv frN1) hc0
    rw [AdicCompletion.localizationAtPrimeAlgEquiv_of, map_zero] at h1
    change algebraMap L (AdicCompletion (IsLocalRing.maximalIdeal L) L)
      (algebraMap FRLocRing L cB) = 0 at h1
    have hinj1 : Function.Injective
        (algebraMap L (AdicCompletion (IsLocalRing.maximalIdeal L) L)) :=
      (RingHom.faithfullyFlat_algebraMap_iff.mpr
        (AdicCompletion.faithfullyFlat_of_isLocalRing L)).injective
    have hinj2 : Function.Injective (algebraMap FRLocRing L) :=
      IsLocalization.injective L frN1.primeCompl_le_nonZeroDivisors
    have hcBL : algebraMap FRLocRing L cB = 0 :=
      hinj1 (h1.trans
        (map_zero (algebraMap L (AdicCompletion (IsLocalRing.maximalIdeal L) L))).symm)
    exact hcB_ne (hinj2 (hcBL.trans (map_zero (algebraMap FRLocRing L)).symm))
  have hQ₁_min : RingHom.ker frMapFst.toRingHom ∈ minimalPrimes Rhat := by
    rw [minimalPrimes_eq_minimals]
    refine ⟨hQ₁_prime, fun P hP hPQ x hx ↦ ?_⟩
    have hxv0 : x * v = 0 := by
      apply hprod_inj
      have hx0 : frMapFst x = 0 := hx
      have hv2 : frMapSnd v = 0 := congrArg Prod.snd hΦv
      rw [AlgHom.prod_apply, map_mul, map_mul, hx0, hv2, zero_mul, mul_zero, map_zero]; rfl
    exact (hP.mem_or_mem (hxv0.symm ▸ P.zero_mem)).resolve_right fun hvP ↦ hv_not_mem (hPQ hvP)
  have hdimQ₁ : ringKrullDim (Rhat ⧸ RingHom.ker frMapFst.toRingHom) = 1 := by
    have _ : Module.Finite Rhat (Rhat ⊗[FerrandRaynaudRing] FRLocRing) :=
      Module.Finite.equiv
        (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian frMaxIdeal FRLocRing).symm
    refine (ringKrullDim_quotient_ker_eq frMapFst.toRingHom (fun z ↦ (frPhiAlg z).1)
      (fun z₁ z₂ ↦ by rw [map_add, Prod.fst_add]) (fun r z ↦ ?_) (fun t ↦ ?_)).trans hdimT₁
    · have hsmul : r • z = inclL r * z := by
        induction z using TensorProduct.inductionOn with
        | tmul x b =>
          change (r * x) ⊗ₜ b = (r ⊗ₜ 1) * (x ⊗ₜ b)
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        | add a b ha hb => simp only [smul_add, mul_add, ha, hb]
      rw [hsmul, map_mul, Prod.fst_mul, show (frPhiAlg (inclL r)).1 = frMapFst r from
        congrArg Prod.fst (AlgHom.congr_fun frPhiAlg_comp_includeLeft r)]
      rfl
    · obtain ⟨z, hz⟩ := frPhiAlg_bijective.2 (t, 0); exact ⟨z, congrArg Prod.fst hz⟩
  exact ⟨RingHom.ker frMapFst.toRingHom, hQ₁_min, hdimQ₁⟩

private lemma ferrandRaynaud_no_nonzero_mcm_zero_univ (M : Type) [AddCommGroup M]
    [Module FerrandRaynaudRing M]
    (hM : Module.IsMaximalCohenMacaulay FerrandRaynaudRing M) : Subsingleton M := by
  by_contra hns
  have _ : Nontrivial M := not_subsingleton_iff_nontrivial.mp hns
  have _ : Module.Finite FerrandRaynaudRing M := hM.finite
  have hdepth2 : (2 : WithBot ℕ∞) ≤
      (IsLocalRing.depth (ModuleCat.of FerrandRaynaudRing M) : WithBot ℕ∞) :=
    ringKrullDim_ferrand ▸ hM.ringKrullDim_le_depth
  by_cases hAnn : Module.annihilator FerrandRaynaudRing M = ⊥
  · set Rhat := AdicCompletion frMaxIdeal FerrandRaynaudRing
    set Mhat := AdicCompletion frMaxIdeal M
    have _ : IsNoetherianRing Rhat := inferInstance
    have _ : IsLocalRing Rhat := inferInstance
    have _ : Module.Finite Rhat Mhat := inferInstance
    have _ : Nontrivial Mhat := (AdicCompletion.nontrivial_maximalIdeal_iff M).mpr ‹Nontrivial M›
    obtain ⟨Q₁, hQ₁_min, hdimQ₁⟩ := fr_exists_minimalPrime_dim_one
    have hAnnHat : Module.annihilator Rhat Mhat = ⊥ := by
      rw [AdicCompletion.annihilator_eq_map M frMaxIdeal, hAnn, Ideal.map_bot]
    have hQ₁_ass : IsAssociatedPrime Q₁ Mhat :=
      Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes Rhat Mhat
        (by simpa [hAnnHat] using hQ₁_min)
    have hle_dim := IsLocalRing.depth_le_ringKrullDim_quotient_of_isAssociatedPrime hQ₁_ass
    rw [AdicCompletion.depth_maximalIdeal_eq M, hdimQ₁] at hle_dim
    exact absurd (hdepth2.trans hle_dim) (by decide)
  · obtain ⟨a, haAnn, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hAnn
    have ha_nzd : a ∈ nonZeroDivisors FerrandRaynaudRing := mem_nonZeroDivisors_of_ne_zero ha0
    have ha_mem : a ∈ IsLocalRing.maximalIdeal FerrandRaynaudRing := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have htop : Module.annihilator FerrandRaynaudRing M = ⊤ :=
        (Module.annihilator FerrandRaynaudRing M).eq_top_of_isUnit_mem haAnn hu
      exact hns (Module.annihilator_eq_top_iff.mp htop)
    have hdim_a : ringKrullDim (FerrandRaynaudRing ⧸ Ideal.span {a}) = 1 :=
      TauCeti.ringKrullDim_quotient_span_singleton_eq_one ringKrullDim_ferrand ha_mem ha_nzd
    have hle_ann : Ideal.span {a} ≤ Module.annihilator FerrandRaynaudRing M :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haAnn)
    have hdim_ann :
        ringKrullDim (FerrandRaynaudRing ⧸ Module.annihilator FerrandRaynaudRing M) ≤ 1 := by
      rw [← hdim_a]
      exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor hle_ann)
        (Ideal.Quotient.factor_surjective hle_ann)
    have hle_supp := IsLocalRing.depth_le_supportDim (R := FerrandRaynaudRing) (M := M)
    rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator] at hle_supp
    exact absurd ((hdepth2.trans hle_supp).trans hdim_ann) (by decide)

public section

universe v

/-- Every maximal Cohen–Macaulay module over `FerrandRaynaudRing` is subsingleton. -/
theorem ferrandRaynaudRing_no_nonzero_mcm (M : Type v) [AddCommGroup M]
    [Module FerrandRaynaudRing M] (hM : Module.IsMaximalCohenMacaulay FerrandRaynaudRing M) :
    Subsingleton M := by
  have _ : Module.Finite FerrandRaynaudRing M := hM.finite
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' FerrandRaynaudRing M
  have _ : Small.{0} M := small_of_surjective hf
  let e : Shrink.{0} M ≃ₗ[FerrandRaynaudRing] M := Shrink.linearEquiv FerrandRaynaudRing M
  have hS : Module.IsMaximalCohenMacaulay FerrandRaynaudRing (Shrink.{0} M) :=
    (LinearEquiv.isMaximalCohenMacaulay_iff e).mpr hM
  exact e.toEquiv.subsingleton_congr.mp (ferrandRaynaud_no_nonzero_mcm_zero_univ (Shrink.{0} M) hS)

/-- The first local cohomology module `H^1_𝔪(FerrandRaynaudRing)` is not finitely generated. -/
theorem ferrandRaynaudRing_localCohomology_one_not_finite :
    ¬ Module.Finite FerrandRaynaudRing
      ((localCohomology (IsLocalRing.maximalIdeal FerrandRaynaudRing) 1).obj
        (ModuleCat.of FerrandRaynaudRing FerrandRaynaudRing)) :=
  localCohomology_one_not_finite_of_no_mcm FerrandRaynaudRing ferrandRaynaudRing_ringKrullDim
    (fun M _ _ hM ↦ ferrandRaynaudRing_no_nonzero_mcm M hM)

/-- Existence of a 2-dimensional Noetherian local domain `(R, 𝔪)` admitting no nonzero maximal
Cohen–Macaulay module (hence with `H^1_𝔪(R)` not finitely generated). -/
theorem exists_twoDim_noetherian_local_domain_no_nonzero_mcm :
    ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R) (_ : IsDomain R),
      ringKrullDim R = 2 ∧
        (∀ (M : Type) [AddCommGroup M] [Module R M],
          Module.IsMaximalCohenMacaulay R M → Subsingleton M) :=
  ⟨FerrandRaynaudRing, inferInstance, inferInstance, inferInstance, inferInstance,
    ferrandRaynaudRing_ringKrullDim, fun M _ _ hM ↦ ferrandRaynaudRing_no_nonzero_mcm M hM⟩

end

end FerrandRaynaudConstruction

end Papers.arxiv_2307_14513
