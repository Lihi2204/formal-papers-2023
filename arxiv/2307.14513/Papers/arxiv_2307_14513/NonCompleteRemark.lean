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

public import Papers.arxiv_2307_14513.Defs
public import Papers.arxiv_2307_14513.FerrandRaynaudWitness
public import Papers.arxiv_2307_14513.PositiveDim
public import Papers.arxiv_2307_14513.ZeroDim

import PaperLib.RingTheory.LocalCohomology.RightDerived
import PaperLib.RingTheory.Support.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.KrullDimension.Zero
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
import TauCeti.RingTheory.KrullDimension.Regular

/-!
# Non-Complete 2-Dimensional Remark and Counterexample

Formalizes the concluding Remark of Section 2 in Majid Rahro Zargar and Ghader Ghasemi,
*On the dimension of cofinite modules* (`arXiv:2307.14513`, `main.tex` L254–269): over any
2-dimensional Noetherian local domain `(R, 𝔪)` admitting no nonzero maximal Cohen–Macaulay module
(such as the Hochster–Ferrand–Raynaud ring `FerrandRaynaudRing`), `H := H^1_𝔪(R)` is not finitely
generated, yet for every nonzero `x ∈ 𝔪`:

1. `H^0_𝔪(R ⧸ Rx) ≃ₗ[R] (R ⧸ Rx →ₗ[R] H)` (`(2.3)` of the paper);
2. `Module.annihilator R H = ⊥`;
3. `H` is Artinian and `(Ideal.span {x})`-cofinite;
4. `ringKrullDim (R ⧸ (Ideal.span {x} ⊔ Module.annihilator R H)) = 1 ≠ 0 = Module.supportDim R H`;
5. consequently, `¬ IsAdicComplete 𝔪 R`, showing completeness in Theorem 2.5 cannot be dropped.

## Main declarations

- `Papers.«arxiv-2307.14513».localCohomologyZeroQuotEquivHom`:
  `H^0_𝔪(R ⧸ Ideal.span {x}) ≃ₗ[R] (R ⧸ Ideal.span {x} →ₗ[R] H^1_𝔪(R))` for `x ≠ 0`.
- `Papers.«arxiv-2307.14513».annihilator_localCohomology_one_eq_bot_of_no_mcm`:
  `Module.annihilator R (H^1_𝔪(R)) = ⊥`.
- `Papers.«arxiv-2307.14513».isArtinian_localCohomology_one_of_no_mcm` and
  `Papers.«arxiv-2307.14513».isCofinite_span_localCohomology_one_of_no_mcm`:
  `H^1_𝔪(R)` is Artinian and `(Ideal.span {x})`-cofinite for every nonzero `x ∈ 𝔪`.
- `Papers.«arxiv-2307.14513».supportDim_localCohomology_one_eq_zero_of_no_mcm`,
  `Papers.«arxiv-2307.14513».ringKrullDim_quotient_span_sup_annihilator_localCohomology_one_eq_one`,
  and `Papers.«arxiv-2307.14513».not_isAdicComplete_of_twoDim_no_mcm`:
  dimension discrepancy `1 ≠ 0` and non-completeness of `R`.
- `Papers.«arxiv-2307.14513».nonComplete_remark_of_no_mcm`: bundled Remark theorem.
- `Papers.«arxiv-2307.14513».ferrandRaynaudRing_nonComplete_remark`: concrete witness on
  `FerrandRaynaudRing`.

## Source correspondence

- `main.tex`, Section 2, Remark (L254–269).

## Formalization notes

None.
-/

namespace Papers.arxiv_2307_14513

section GeneralRemark

universe u

open CategoryTheory IsLocalRing

private lemma maximalIdeal_ne_bot_of_ringKrullDim_eq_two {R : Type u} [CommRing R] [IsLocalRing R]
    (hdim : ringKrullDim R = 2) :
    IsLocalRing.maximalIdeal R ≠ ⊥ := by
  intro hbot
  have h0 : ringKrullDim R = 0 :=
    ringKrullDim_eq_zero_of_isField (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hbot)
  rw [hdim] at h0
  exact (by decide : (2 : WithBot ℕ∞) ≠ 0) h0

private lemma powerTorsion_maximalIdeal_self_eq_bot {R : Type u} [CommRing R] [IsLocalRing R]
    [IsDomain R] (hdim : ringKrullDim R = 2) :
    (IsLocalRing.maximalIdeal R).powerTorsion R = ⊥ := by
  rw [eq_bot_iff]
  intro r hr
  rw [Submodule.mem_bot]
  obtain ⟨y, hyI, hy0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (maximalIdeal_ne_bot_of_ringKrullDim_eq_two hdim)
  obtain ⟨n, hn⟩ := Ideal.mem_powerTorsion_iff.mp hr
  have hmul : y ^ n * r = 0 := by
    simpa [smul_eq_mul] using hn (y ^ n) (Ideal.pow_mem_pow hyI n)
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero n hy0)

private noncomputable def mulLeftShortComplex {R : Type u} [CommRing R] (x : R) :
    ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.moduleCatMk (LinearMap.mulLeft R x) (Ideal.span {x}).mkQ <|
    LinearMap.ext fun r ↦ (Submodule.Quotient.mk_eq_zero _).mpr <| by
      change x * r ∈ Ideal.span {x}
      rw [mul_comm]
      exact Ideal.mul_mem_left _ r (Ideal.mem_span_singleton_self x)

private lemma mulLeftShortComplex_shortExact {R : Type u} [CommRing R] [IsDomain R] {x : R}
    (hx0 : x ≠ 0) : (mulLeftShortComplex x).ShortExact := by
  have hf : Function.Injective (LinearMap.mulLeft R x) := fun a b hab ↦
    mul_left_cancel₀ hx0 (by simpa [LinearMap.mulLeft_apply] using hab)
  have hg : Function.Surjective (Ideal.span {x}).mkQ := Submodule.mkQ_surjective _
  have hex : Function.Exact (LinearMap.mulLeft R x) (Ideal.span {x}).mkQ := fun r ↦ by
    change (Ideal.span {x}).mkQ r = 0 ↔ ∃ a, x * a = r
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
  exact
    { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr hex
      mono_f := (ModuleCat.mono_iff_injective _).mpr hf
      epi_g := (ModuleCat.epi_iff_surjective _).mpr hg }

private lemma subsingleton_localCohomology_zero_self {R : Type u} [CommRing R] [IsLocalRing R]
    [IsDomain R] (hdim : ringKrullDim R = 2) :
    Subsingleton
      ((localCohomology (IsLocalRing.maximalIdeal R) 0).obj (ModuleCat.of R R)) := by
  have hpt : (IsLocalRing.maximalIdeal R).powerTorsion R = ⊥ :=
    powerTorsion_maximalIdeal_self_eq_bot hdim
  have _ : Subsingleton ((IsLocalRing.maximalIdeal R).powerTorsion R) := hpt ▸ inferInstance
  exact (localCohomology.zeroObjLinearEquiv
    (IsLocalRing.maximalIdeal R) (ModuleCat.of R R)).toEquiv.subsingleton

private lemma torsionBySet_span_singleton_iff_smul_eq_zero {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (x : R) (z : M) :
    z ∈ Submodule.torsionBySet R M (Ideal.span {x}) ↔ x • z = 0 := by
  rw [Submodule.mem_torsionBySet_iff]
  constructor
  · intro h
    exact h ⟨x, Ideal.mem_span_singleton_self x⟩
  · rintro hx ⟨r, hr⟩
    change r • z = 0
    obtain ⟨c, h⟩ := Ideal.mem_span_singleton.mp hr
    rw [h, mul_comm, mul_smul, hx, smul_zero]

private lemma map_mulLeft_localCohomology_apply {R : Type u} [CommRing R] (I : Ideal R)
    (i : ℕ) (x : R) (z : (localCohomology I i).obj (ModuleCat.of R R)) :
    ((localCohomology I i).map (ModuleCat.ofHom (LinearMap.mulLeft R x))) z = x • z := by
  have hhom : ModuleCat.ofHom (LinearMap.mulLeft R x) = x • 𝟙 (ModuleCat.of R R) :=
    ModuleCat.hom_ext (LinearMap.ext fun r ↦ by simp [smul_eq_mul])
  rw [hhom, CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id]
  rfl

public section

/-- Equation `(2.3)` of `arXiv:2307.14513` (Remark, L262): over a 2-dimensional Noetherian local
domain `(R, 𝔪)` and for any nonzero element `x : R`, the connecting homomorphism induces an
`R`-linear isomorphism `H^0_𝔪(R ⧸ Ideal.span {x}) ≃ₗ[R] (R ⧸ Ideal.span {x} →ₗ[R] H^1_𝔪(R))`. -/
noncomputable def localCohomologyZeroQuotEquivHom {R : Type u} [CommRing R] [IsLocalRing R]
    [IsDomain R] (hdim : ringKrullDim R = 2) {x : R} (hx0 : x ≠ 0) :
    ((localCohomology (IsLocalRing.maximalIdeal R) 0).obj
        (ModuleCat.of R (R ⧸ Ideal.span {x}))) ≃ₗ[R]
      (R ⧸ Ideal.span {x} →ₗ[R]
        ((localCohomology (IsLocalRing.maximalIdeal R) 1).obj (ModuleCat.of R R))) := by
  let m := IsLocalRing.maximalIdeal R
  let H := (localCohomology m 1).obj (ModuleCat.of R R)
  let hS := mulLeftShortComplex_shortExact hx0
  let δMap : ((localCohomology m 0).obj (ModuleCat.of R (R ⧸ Ideal.span {x}))) →ₗ[R] H :=
    (localCohomology.δ m hS 0).hom
  have _ : Subsingleton ((localCohomology m 0).obj (mulLeftShortComplex x).X₂) :=
    subsingleton_localCohomology_zero_self hdim
  have hδ_inj : Function.Injective δMap := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨u, hu⟩ := (localCohomology.function_exact_map_g_δ m hS 0 a).mp ha
    rw [Subsingleton.elim u 0, map_zero] at hu
    exact hu.symm
  have hδ_range : LinearMap.range δMap = Submodule.torsionBySet R H (Ideal.span {x}) := by
    ext z
    rw [LinearMap.mem_range, torsionBySet_span_singleton_iff_smul_eq_zero]
    constructor
    · rintro ⟨a, rfl⟩
      rw [← map_mulLeft_localCohomology_apply m 1 x]
      exact (localCohomology.function_exact_δ_map_f m hS 0 _).mpr ⟨a, rfl⟩
    · intro hxz
      rw [← map_mulLeft_localCohomology_apply m 1 x] at hxz
      exact (localCohomology.function_exact_δ_map_f m hS 0 z).mp hxz
  exact ((LinearEquiv.ofInjective δMap hδ_inj).trans (LinearEquiv.ofEq _ _ hδ_range)).trans
    ((Ideal.span {x}).quotientLinearMapEquivTorsionBySet H).symm

end

private lemma finite_hom_quotient_span_localCohomology_one {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] (hdim : ringKrullDim R = 2)
    {x : R} (hx0 : x ≠ 0) :
    Module.Finite R
      (R ⧸ Ideal.span {x} →ₗ[R]
        ((localCohomology (IsLocalRing.maximalIdeal R) 1).obj (ModuleCat.of R R))) := by
  let m := IsLocalRing.maximalIdeal R
  let e₀ := localCohomology.zeroObjLinearEquiv m (ModuleCat.of R (R ⧸ Ideal.span {x}))
  let e₁ := localCohomologyZeroQuotEquivHom hdim hx0
  have _ : Module.Finite R (R ⧸ Ideal.span {x}) :=
    Module.Finite.of_surjective ((Ideal.span {x}).mkQ) (Submodule.mkQ_surjective _)
  have _ : IsNoetherian R (R ⧸ Ideal.span {x}) := inferInstance
  have _ : Module.Finite R (m.powerTorsion (R ⧸ Ideal.span {x})) :=
    Module.finite_def.mpr (IsNoetherian.noetherian _)
  exact Module.Finite.equiv (e₀.symm.trans e₁)

private lemma finite_torsionBySet_span_localCohomology_one {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] (hdim : ringKrullDim R = 2)
    {x : R} (hx0 : x ≠ 0) :
    Module.Finite R
      (Submodule.torsionBySet R
        ((localCohomology (IsLocalRing.maximalIdeal R) 1).obj (ModuleCat.of R R))
        (Ideal.span {x})) := by
  have _ := finite_hom_quotient_span_localCohomology_one hdim hx0
  exact Module.Finite.equiv ((Ideal.span {x}).quotientLinearMapEquivTorsionBySet _)

public section

/-- Over any 2-dimensional Noetherian local domain `(R, 𝔪)` admitting no nonzero maximal
Cohen–Macaulay module, the annihilator of `H^1_𝔪(R)` is `⊥`. -/
theorem annihilator_localCohomology_one_eq_bot_of_no_mcm
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    (hdim : ringKrullDim R = 2)
    (hmcm : ∀ (M : Type u) [AddCommGroup M] [Module R M],
      Module.IsMaximalCohenMacaulay R M → Subsingleton M) :
    Module.annihilator R
      ((localCohomology (IsLocalRing.maximalIdeal R) 1).obj (ModuleCat.of R R)) = ⊥ := by
  let m := IsLocalRing.maximalIdeal R
  let H := (localCohomology m 1).obj (ModuleCat.of R R)
  by_contra hne
  obtain ⟨x, hxAnn, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have _ : Module.Finite R (Submodule.torsionBySet R H (Ideal.span {x})) :=
    finite_torsionBySet_span_localCohomology_one hdim hx0
  have htop : Submodule.torsionBySet R H (Ideal.span {x}) = ⊤ := by
    rw [eq_top_iff]
    intro h _
    rw [torsionBySet_span_singleton_iff_smul_eq_zero]
    exact (Module.mem_annihilator.mp hxAnn) h
  have eTop : Submodule.torsionBySet R H (Ideal.span {x}) ≃ₗ[R] H :=
    (LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv
  exact localCohomology_one_not_finite_of_no_mcm R hdim hmcm (Module.Finite.equiv eTop)

/-- Over any 2-dimensional Noetherian local domain `(R, 𝔪)` admitting no nonzero maximal
Cohen–Macaulay module, `H^1_𝔪(R)` is an Artinian `R`-module. -/
theorem isArtinian_localCohomology_one_of_no_mcm
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    (hdim : ringKrullDim R = 2) :
    IsArtinian R
      ((localCohomology (IsLocalRing.maximalIdeal R) 1).obj (ModuleCat.of R R)) := by
  let m := IsLocalRing.maximalIdeal R
  let H := (localCohomology m 1).obj (ModuleCat.of R R)
  obtain ⟨x, hx_m, hx0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (maximalIdeal_ne_bot_of_ringKrullDim_eq_two hdim)
  have _ : Module.Finite R (Submodule.torsionBySet R H (Ideal.span {x})) :=
    finite_torsionBySet_span_localCohomology_one hdim hx0
  have _ : IsNoetherian R (Submodule.torsionBySet R H (Ideal.span {x})) := inferInstance
  have hle : Submodule.torsionBySet R H m ≤ Submodule.torsionBySet R H (Ideal.span {x}) :=
    Submodule.torsionBySet_le_torsionBySet_of_subset ((Ideal.span_singleton_le_iff_mem m).mpr hx_m)
  have _ : IsNoetherian R (Submodule.torsionBySet R H m) :=
    isNoetherian_of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have hfin_m : Module.Finite R (Submodule.torsionBySet R H m) :=
    Module.finite_def.mpr (IsNoetherian.noetherian ⊤)
  exact isArtinian_of_powerTorsion_maximalIdeal_eq_top_of_finite_torsionBySet
    (localCohomology.powerTorsion_obj_eq_top m 1 (ModuleCat.of R R)) hfin_m

/-- Over any 2-dimensional Noetherian local domain `(R, 𝔪)` with no nonzero maximal
Cohen–Macaulay module, `H^1_𝔪(R)` is `(Ideal.span {x})`-cofinite for every nonzero `x ∈ 𝔪`. -/
theorem isCofinite_span_localCohomology_one_of_no_mcm
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    (hdim : ringKrullDim R = 2) {x : R}
    (hx_m : x ∈ IsLocalRing.maximalIdeal R) (hx0 : x ≠ 0) :
    IsCofinite R (Ideal.span {x})
      ((localCohomology (IsLocalRing.maximalIdeal R) 1).obj (ModuleCat.of R R)) := by
  let m := IsLocalRing.maximalIdeal R
  let H := (localCohomology m 1).obj (ModuleCat.of R R)
  have _ : IsArtinian R H := isArtinian_localCohomology_one_of_no_mcm R hdim
  have hsupp_m : Module.support R H ⊆ PrimeSpectrum.zeroLocus (m : Set R) :=
    (support_subset_zeroLocus_iff_powerTorsion_eq_top m H).mpr
      (localCohomology.powerTorsion_obj_eq_top m 1 (ModuleCat.of R R))
  have hsupp_x :
      Module.support R H ⊆ PrimeSpectrum.zeroLocus ((Ideal.span {x} : Ideal R) : Set R) :=
    hsupp_m.trans (PrimeSpectrum.zeroLocus_anti_mono ((Ideal.span_singleton_le_iff_mem m).mpr hx_m))
  exact isCofinite_of_isArtinian_of_finite_hom (Ideal.span {x}) hsupp_x
    (finite_hom_quotient_span_localCohomology_one hdim hx0)

/-- Over any 2-dimensional Noetherian local domain `(R, 𝔪)` admitting no nonzero maximal
Cohen–Macaulay module, `Module.supportDim R (H^1_𝔪(R)) = 0`. -/
theorem supportDim_localCohomology_one_eq_zero_of_no_mcm
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    (hdim : ringKrullDim R = 2)
    (hmcm : ∀ (M : Type u) [AddCommGroup M] [Module R M],
      Module.IsMaximalCohenMacaulay R M → Subsingleton M) :
    Module.supportDim R
      ((localCohomology (IsLocalRing.maximalIdeal R) 1).obj (ModuleCat.of R R)) = 0 := by
  let m := IsLocalRing.maximalIdeal R
  let H := (localCohomology m 1).obj (ModuleCat.of R R)
  have hnf := localCohomology_one_not_finite_of_no_mcm R hdim hmcm
  have _ : Nontrivial H := not_subsingleton_iff_nontrivial.mp fun _ ↦
    hnf Module.Finite.of_finite
  have hm_supp : IsLocalRing.closedPoint R ∈ Module.support R H :=
    IsLocalRing.closedPoint_mem_support R H
  have hsupp_m : Module.support R H ⊆ PrimeSpectrum.zeroLocus (m : Set R) :=
    (support_subset_zeroLocus_iff_powerTorsion_eq_top m H).mpr
      (localCohomology.powerTorsion_obj_eq_top m 1 (ModuleCat.of R R))
  have hV_eq : PrimeSpectrum.zeroLocus (m : Set R) = {IsLocalRing.closedPoint R} := by
    ext p
    simp only [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Set.mem_singleton_iff]
    exact ⟨fun hle ↦ PrimeSpectrum.ext
      ((maximalIdeal.isMaximal R).eq_of_le p.isPrime.ne_top hle).symm, fun hp ↦ hp ▸ le_rfl⟩
  have hsupp_eq : Module.support R H = {IsLocalRing.closedPoint R} :=
    le_antisymm (hV_eq ▸ hsupp_m) (Set.singleton_subset_iff.mpr hm_supp)
  rw [Module.supportDim, hsupp_eq]
  have _ : Nonempty ({IsLocalRing.closedPoint R} : Set (PrimeSpectrum R)) :=
    ⟨⟨IsLocalRing.closedPoint R, rfl⟩⟩
  have _ : Subsingleton ({IsLocalRing.closedPoint R} : Set (PrimeSpectrum R)) :=
    ⟨fun a b ↦ Subtype.ext ((Set.mem_singleton_iff.mp a.2).trans
      (Set.mem_singleton_iff.mp b.2).symm)⟩
  exact Order.krullDim_eq_zero

/-- Over any 2-dimensional Noetherian local domain `(R, 𝔪)` admitting no nonzero maximal
Cohen–Macaulay module, `ringKrullDim (R ⧸ (Ideal.span {x} ⊔ Module.annihilator R H^1_𝔪(R))) = 1`
for every nonzero `x ∈ 𝔪`. -/
theorem ringKrullDim_quotient_span_sup_annihilator_localCohomology_one_eq_one
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    (hdim : ringKrullDim R = 2)
    (hmcm : ∀ (M : Type u) [AddCommGroup M] [Module R M],
      Module.IsMaximalCohenMacaulay R M → Subsingleton M)
    {x : R} (hx_m : x ∈ IsLocalRing.maximalIdeal R) (hx0 : x ≠ 0) :
    ringKrullDim (R ⧸ (Ideal.span {x} ⊔ Module.annihilator R
      ((localCohomology (IsLocalRing.maximalIdeal R) 1).obj (ModuleCat.of R R)))) = 1 := by
  rw [annihilator_localCohomology_one_eq_bot_of_no_mcm R hdim hmcm, sup_bot_eq]
  exact TauCeti.ringKrullDim_quotient_span_singleton_eq_one hdim hx_m
    (mem_nonZeroDivisors_of_ne_zero hx0)

/-- Any 2-dimensional Noetherian local domain `(R, 𝔪)` admitting no nonzero maximal Cohen–Macaulay
module is necessarily NOT `𝔪`-adically complete. -/
theorem not_isAdicComplete_of_twoDim_no_mcm
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    (hdim : ringKrullDim R = 2)
    (hmcm : ∀ (M : Type u) [AddCommGroup M] [Module R M],
      Module.IsMaximalCohenMacaulay R M → Subsingleton M) :
    ¬ IsAdicComplete (IsLocalRing.maximalIdeal R) R := by
  intro hcomp
  obtain ⟨x, hx_m, hx0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (maximalIdeal_ne_bot_of_ringKrullDim_eq_two hdim)
  let m := IsLocalRing.maximalIdeal R
  let H := (localCohomology m 1).obj (ModuleCat.of R R)
  have hnf := localCohomology_one_not_finite_of_no_mcm R hdim hmcm
  have _ : Nontrivial H := not_subsingleton_iff_nontrivial.mp fun _ ↦
    hnf Module.Finite.of_finite
  have hCof : IsCofinite R (Ideal.span {x}) H :=
    isCofinite_span_localCohomology_one_of_no_mcm R hdim hx_m hx0
  have h25 := theorem_2_5 hCof
  rw [ringKrullDim_quotient_span_sup_annihilator_localCohomology_one_eq_one R hdim hmcm hx_m hx0,
    supportDim_localCohomology_one_eq_zero_of_no_mcm R hdim hmcm] at h25
  exact (by decide : (1 : WithBot ℕ∞) ≠ 0) h25

/-- **Remark (`arXiv:2307.14513`, Section 2, L254–269)**: for any 2-dimensional Noetherian local
domain `(R, 𝔪)` admitting no nonzero maximal Cohen–Macaulay module and any nonzero `x ∈ 𝔪`,
`H := H^1_𝔪(R)` is a non-finitely generated, Artinian, `(Ideal.span {x})`-cofinite `R`-module
with `H^0_𝔪(R ⧸ Ideal.span {x}) ≃ₗ[R] (R ⧸ Ideal.span {x} →ₗ[R] H)`, `Module.annihilator R H = ⊥`,
`ringKrullDim (R ⧸ (Ideal.span {x} ⊔ Module.annihilator R H)) = 1 ≠ 0 = Module.supportDim R H`,
and `¬ IsAdicComplete 𝔪 R`. Thus completeness in Theorem 2.5 cannot be omitted. -/
theorem nonComplete_remark_of_no_mcm
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    (hdim : ringKrullDim R = 2)
    (hmcm : ∀ (M : Type u) [AddCommGroup M] [Module R M],
      Module.IsMaximalCohenMacaulay R M → Subsingleton M)
    {x : R} (hx_m : x ∈ IsLocalRing.maximalIdeal R) (hx0 : x ≠ 0) :
    let m := IsLocalRing.maximalIdeal R
    let H := (localCohomology m 1).obj (ModuleCat.of R R)
    ¬ Module.Finite R H ∧
      Nonempty (((localCohomology m 0).obj (ModuleCat.of R (R ⧸ Ideal.span {x}))) ≃ₗ[R]
        (R ⧸ Ideal.span {x} →ₗ[R] H)) ∧
      Module.annihilator R H = ⊥ ∧
      IsArtinian R H ∧
      IsCofinite R (Ideal.span {x}) H ∧
      ringKrullDim (R ⧸ (Ideal.span {x} ⊔ Module.annihilator R H)) = 1 ∧
      Module.supportDim R H = 0 ∧
      ringKrullDim (R ⧸ (Ideal.span {x} ⊔ Module.annihilator R H)) ≠ Module.supportDim R H ∧
      ¬ IsAdicComplete m R := by
  have h1 := localCohomology_one_not_finite_of_no_mcm R hdim hmcm
  have h2 : Nonempty (((localCohomology (IsLocalRing.maximalIdeal R) 0).obj
      (ModuleCat.of R (R ⧸ Ideal.span {x}))) ≃ₗ[R]
      (R ⧸ Ideal.span {x} →ₗ[R]
        ((localCohomology (IsLocalRing.maximalIdeal R) 1).obj (ModuleCat.of R R)))) :=
    ⟨localCohomologyZeroQuotEquivHom hdim hx0⟩
  have h3 := annihilator_localCohomology_one_eq_bot_of_no_mcm R hdim hmcm
  have h4 := isArtinian_localCohomology_one_of_no_mcm R hdim
  have h5 := isCofinite_span_localCohomology_one_of_no_mcm R hdim hx_m hx0
  have h6 :=
    ringKrullDim_quotient_span_sup_annihilator_localCohomology_one_eq_one R hdim hmcm hx_m hx0
  have h7 := supportDim_localCohomology_one_eq_zero_of_no_mcm R hdim hmcm
  have h8 : ringKrullDim (R ⧸ (Ideal.span {x} ⊔ Module.annihilator R
      ((localCohomology (IsLocalRing.maximalIdeal R) 1).obj (ModuleCat.of R R)))) ≠
      Module.supportDim R
        ((localCohomology (IsLocalRing.maximalIdeal R) 1).obj (ModuleCat.of R R)) := by
    rw [h6, h7]; decide
  have h9 := not_isAdicComplete_of_twoDim_no_mcm R hdim hmcm
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- **Concrete Ferrand–Raynaud witness for the Remark (`arXiv:2307.14513`, L254–269)**:
`FerrandRaynaudRing` is a non-complete 2-dimensional Noetherian local domain whose first local
cohomology module `H^1_𝔪(FerrandRaynaudRing)` fails `dim R / (I + Ann_R M) = dim M` for every
nonzero principal ideal `Ideal.span {x} ⊆ 𝔪`. -/
theorem ferrandRaynaudRing_nonComplete_remark :
    let m := IsLocalRing.maximalIdeal FerrandRaynaudRing
    let H := (localCohomology m 1).obj (ModuleCat.of FerrandRaynaudRing FerrandRaynaudRing)
    ¬ IsAdicComplete m FerrandRaynaudRing ∧
      ¬ Module.Finite FerrandRaynaudRing H ∧
      Module.annihilator FerrandRaynaudRing H = ⊥ ∧
      IsArtinian FerrandRaynaudRing H ∧
      Module.supportDim FerrandRaynaudRing H = 0 ∧
      ∃ x ∈ m, x ≠ 0 ∧
        IsCofinite FerrandRaynaudRing (Ideal.span {x}) H ∧
        ringKrullDim (FerrandRaynaudRing ⧸ (Ideal.span {x} ⊔
          Module.annihilator FerrandRaynaudRing H)) = 1 ∧
        ringKrullDim (FerrandRaynaudRing ⧸ (Ideal.span {x} ⊔
          Module.annihilator FerrandRaynaudRing H)) ≠
          Module.supportDim FerrandRaynaudRing H ∧
        Nonempty (((localCohomology m 0).obj
            (ModuleCat.of FerrandRaynaudRing (FerrandRaynaudRing ⧸ Ideal.span {x})))
          ≃ₗ[FerrandRaynaudRing]
            (FerrandRaynaudRing ⧸ Ideal.span {x} →ₗ[FerrandRaynaudRing] H)) := by
  have hmcm : ∀ (M : Type) [AddCommGroup M] [Module FerrandRaynaudRing M],
      Module.IsMaximalCohenMacaulay FerrandRaynaudRing M → Subsingleton M :=
    fun M _ _ hM ↦ ferrandRaynaudRing_no_nonzero_mcm M hM
  obtain ⟨x, hx_m, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (maximalIdeal_ne_bot_of_ringKrullDim_eq_two ferrandRaynaudRing_ringKrullDim)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    nonComplete_remark_of_no_mcm FerrandRaynaudRing ferrandRaynaudRing_ringKrullDim hmcm hx_m hx0
  exact ⟨h9, h1, h3, h4, h7, x, hx_m, hx0, h5, h6, h8, h2⟩

end

end GeneralRemark

end Papers.arxiv_2307_14513
