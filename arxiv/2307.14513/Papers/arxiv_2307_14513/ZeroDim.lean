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

public import PaperLib.RingTheory.Support.Cosupport
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2307_14513.Defs
public import TauCeti.Algebra.Module.Injective.Envelope.Basic

import PaperLib.RingTheory.Depth.ExtLocalization
import PaperLib.RingTheory.Depth.Grade
import PaperLib.RingTheory.KrullDimension.ModuleSupport
import PaperLib.RingTheory.MatlisDuality.CompletionDual
import PaperLib.RingTheory.MatlisDuality.LatticeDuality
import PaperLib.RingTheory.MatlisDuality.TorsionCompletion
import PaperLib.RingTheory.RegularLocalRing.PowerSeries
import PaperLib.RingTheory.Support.BaseChange
import PaperLib.RingTheory.Support.Basic
import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Spectrum.Prime.Module
import TauCeti.Algebra.Category.ModuleCat.Ext.Basic
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Module.Injective.Envelope.Existence
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.Localization.Module
import TauCeti.RingTheory.MatlisDuality.Finite
import TauCeti.RingTheory.MatlisDuality.FiniteLength

/-!
# Zero-Dimensional Cofinite Modules, Local Torsion, and Motivating Examples

Formalizes the zero-dimensional cofinite module theory, Artinian/Matlis-duality lemmas, local
torsion persistence, Abelian-category closure in dimension zero, and introductory motivating
examples used in Majid Rahro Zargar and Ghader Ghasemi, *On the dimension of cofinite modules*
(`arXiv:2307.14513`).

## Main declarations

- `Papers.«arxiv-2307.14513».isCofinite_of_isArtinian_of_finite_hom`: generalized Melkersson
  criterion over an arbitrary Noetherian commutative ring `R`, proving that any Artinian
  `R`-module `M` with `Module.support R M ⊆ V(I)` and finite `R ⧸ I →ₗ[R] M` is `I`-cofinite.
- `Papers.«arxiv-2307.14513».support_subset_zeroLocus_maximalIdeal_of_supportDim_le_zero`,
  `Papers.«arxiv-2307.14513».isArtinian_of_powerTorsion_maximalIdeal_eq_top_of_finite_torsionBySet`,
  `Papers.«arxiv-2307.14513».isArtinian_of_isCofinite_of_supportDim_le_zero`: generalized
  Melkersson theorem (`[Me2, Lemma 2.1]`) over an arbitrary Noetherian commutative ring `R`,
  proving that every zero-dimensional `I`-cofinite `R`-module is Artinian.
- `Papers.«arxiv-2307.14513».maximalIdeal_le_radical_sup_annihilator_of_isArtinian`,
  `Papers.«arxiv-2307.14513».ringKrullDim_quotient_sup_annihilator_eq_zero_of_isArtinian`,
  `Papers.«arxiv-2307.14513».ringKrullDim_quotient_sup_annihilator_eq_bot_of_subsingleton`,
  `Papers.«arxiv-2307.14513».ringKrullDim_quotient_sup_attachedPrime_eq_zero`:
  zero-dimensional annihilator and attached-prime identities over complete Noetherian local rings
  and the subsingleton companion.
- `Papers.«arxiv-2307.14513».isArtinian_and_isCofinite_powerTorsion_maximalIdeal`,
  `Papers.«arxiv-2307.14513».isArtinian_and_isCofinite_localCohomology_zero_maximalIdeal`:
  local-torsion persistence (`Γ_𝔪(M)` and `H^0_𝔪(M)` are Artinian and `I`-cofinite).
- `Papers.«arxiv-2307.14513».isArtinian_ker_coker_of_supportDim_le_zero`,
  `Papers.«arxiv-2307.14513».isCofinite_ker_coker_of_supportDim_le_zero`,
  `Papers.«arxiv-2307.14513».isCofinite_ker_coker_of_supportDim_lt_one`: generalized Abelian
  closure (`[BNS, Theorem 2.7]`) of `I`-cofinite modules of dimension `≤ 0` (equivalently `< 1`)
  over an arbitrary Noetherian commutative ring `R`.
- `Papers.«arxiv-2307.14513».injectiveHull_residueField_isCofinite_and_dim_lt`,
  `Papers.«arxiv-2307.14513».exists_injectiveHull_residueField_isCofinite_and_dim_lt`,
  `Papers.«arxiv-2307.14513».injectiveHull_residueField_witness`,
  `Papers.«arxiv-2307.14513».isCofinite_bot_dim_eq_of_finite`: introductory motivating examples
  for `E_R(k)` (with a concrete witness over `PowerSeries ℚ`) and `⊥`-cofinite finitely generated
  modules.

## Source correspondence

- `main.tex`, Introduction (L169, L184–185, L195) and Section 2
  (L208–209), invoking `[Me1, Lemma 2.1]`, `[Me2, Lemma 2.1]`, `[B3, Lemma 2.1]`,
  `[B3, Lemma 2.4]`, and `[BNS, Theorem 2.7]`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2307_14513

open CategoryTheory CategoryTheory.Abelian IsLocalRing

section MelkerssonCriterion

universe u v w

private lemma support_subset_zeroLocus_maximalIdeal_of_forall_mem_primaryComponent
    {R : Type u} [CommRing R] [IsLocalRing R] {M : Type v} [AddCommGroup M] [Module R M]
    (hM : ∀ x : M, x ∈ (maximalIdeal R).primaryComponent M) :
    Module.support R M ⊆ PrimeSpectrum.zeroLocus (maximalIdeal R : Set R) := by
  intro p hp
  rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
  by_contra hnot
  obtain ⟨a, ha_max, ha_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
  obtain ⟨x, hx⟩ := Module.mem_support_iff'.mp hp
  obtain ⟨n, hn⟩ := ((maximalIdeal R).primaryComponent_mem M x).mp (hM x)
  have han_mem : a ^ n ∈ maximalIdeal R ^ n := Ideal.pow_mem_pow ha_max n
  have han_not : a ^ n ∉ p.asIdeal := p.asIdeal.primeCompl.pow_mem ha_not n
  exact hx (a ^ n) han_not ((Submodule.mem_torsionBySet_iff _ _).mp hn ⟨a ^ n, han_mem⟩)

private lemma zeroLocus_maximalIdeal_eq_singleton (R : Type u) [CommRing R] [IsLocalRing R] :
    PrimeSpectrum.zeroLocus (maximalIdeal R : Set R) = {IsLocalRing.closedPoint R} := by
  ext p
  simp only [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Set.mem_singleton_iff]
  refine ⟨fun hle ↦ PrimeSpectrum.ext ?_, fun hp ↦ hp ▸ le_rfl⟩
  exact ((maximalIdeal.isMaximal R).eq_of_le p.isPrime.ne_top hle).symm

private lemma isArtinian_of_finite_of_support_subset_zeroLocus_maximalIdeal
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hsupp : Module.support R M ⊆ PrimeSpectrum.zeroLocus (maximalIdeal R : Set R)) :
    IsArtinian R M := by
  let I := Module.annihilator R M
  have hkd : Ring.KrullDimLE 0 (R ⧸ I) := by
    rw [Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal]
    intro J hJ
    have hJp : J.IsPrime := hJ.1.1
    have hmem : (⟨J, hJp⟩ : PrimeSpectrum R) ∈ Module.support R M :=
      Module.mem_support_iff_of_finite.mpr hJ.1.2
    have hle : maximalIdeal R ≤ J := by
      simpa [PrimeSpectrum.mem_zeroLocus] using hsupp hmem
    have heq : J = maximalIdeal R := ((maximalIdeal.isMaximal R).eq_of_le hJp.ne_top hle).symm
    exact heq ▸ maximalIdeal.isMaximal R
  have hart : IsArtinianRing (R ⧸ I) := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  let _ : Module (R ⧸ I) M := (Module.isTorsionBySet_annihilator R M).module
  have : IsScalarTower R (R ⧸ I) M := (Module.isTorsionBySet_annihilator R M).isScalarTower
  have : Module.Finite (R ⧸ I) M := Module.Finite.of_restrictScalars_finite R (R ⧸ I) M
  have : IsArtinian (R ⧸ I) M := isArtinian_of_fg_of_artinian'
  exact isArtinian_of_surjective_algebraMap (Ideal.Quotient.mk_surjective (I := I))

private lemma finite_of_isArtinian_of_dual_finite_of_support_subset
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {X : Type w} [AddCommGroup X] [Module R X] [IsArtinian R X]
    {E : Type u} [AddCommGroup E] [Module R E]
    {ι : ResidueField R →ₗ[R] E} (hι : TauCeti.IsInjectiveEnvelope ι)
    (hfin : let _ := TauCeti.AdicCompletion.torsionModule hι.mem_primaryComponent
      Module.Finite (AdicCompletion (maximalIdeal R) R) (X →ₗ[R] E))
    (hsupp : let _ := TauCeti.AdicCompletion.torsionModule hι.mem_primaryComponent
      Module.support (AdicCompletion (maximalIdeal R) R) (X →ₗ[R] E) ⊆
        PrimeSpectrum.zeroLocus (maximalIdeal (AdicCompletion (maximalIdeal R) R) :
          Set (AdicCompletion (maximalIdeal R) R))) :
    Module.Finite R X := by
  let Rhat := AdicCompletion (maximalIdeal R) R
  let _ : Module Rhat E := TauCeti.AdicCompletion.torsionModule hι.mem_primaryComponent
  have _ : Module.Finite Rhat (X →ₗ[R] E) := hfin
  have hX_tor : ∀ x : X, x ∈ (maximalIdeal R).primaryComponent X :=
    IsArtinian.mem_primaryComponent_maximalIdeal
  let _ : Module Rhat X := TauCeti.AdicCompletion.torsionModule hX_tor
  have : Small.{u} Rhat := inferInstance
  have : IsNoetherianRing Rhat := Ideal.isNoetherianRing_adicCompletion (maximalIdeal R)
  have hArt_dualR : IsArtinian Rhat (X →ₗ[R] E) :=
    isArtinian_of_finite_of_support_subset_zeroLocus_maximalIdeal hsupp
  let eX : (X →ₗ[Rhat] E) ≃ₗ[Rhat] (X →ₗ[R] E) :=
    TauCeti.AdicCompletion.torsionRestrictScalarsLinearEquiv hX_tor hι.mem_primaryComponent
  have hArt_dual : IsArtinian Rhat (X →ₗ[Rhat] E) :=
    isArtinian_of_injective eX.toLinearMap eX.injective
  have hι_hat := hι.isInjectiveEnvelope_adicCompletionResidueFieldMap
  have hNoeth_Rhat : IsNoetherian Rhat X :=
    hι_hat.isArtinian_linearMap_iff_isNoetherian.mp hArt_dual
  have hNoeth_R : IsNoetherian R X :=
    (TauCeti.AdicCompletion.isNoetherian_adicCompletion_iff hX_tor).mp hNoeth_Rhat
  exact Module.finite_def.mpr (hNoeth_R.noetherian ⊤)

private lemma exists_surjective_submodule_pi_ext {R : Type u} [CommRing R] [IsNoetherianRing R]
    [Small.{w} R] (N M : ModuleCat.{w} R) [Module.Finite R N] (i : ℕ) :
    ∃ (b : ℕ) (S : Submodule R (Fin b → M)) (q : S →ₗ[R] Ext N M i),
      Function.Surjective q := by
  induction i generalizing N with
  | zero =>
    obtain ⟨b, f, hf⟩ := Module.Finite.exists_fin' R N
    let e₀ : Ext N M 0 ≃ₗ[R] (N →ₗ[R] M) := Ext.linearEquiv₀.trans ModuleCat.homLinearEquiv
    let e₁ : ((Fin b → R) →ₗ[R] M) ≃ₗ[R] (Fin b → M) :=
      (LinearMap.lsum R (fun _ : Fin b ↦ R) R).symm.trans
        (LinearEquiv.piCongrRight fun _ ↦ LinearMap.ringLmapEquivSelf R R M)
    let j : Ext N M 0 →ₗ[R] (Fin b → M) := e₁.toLinearMap ∘ₗ f.lcomp R M ∘ₗ e₀.toLinearMap
    have hcomp : Function.Injective (f.lcomp R M) := fun φ ψ hφψ ↦ by
      ext y
      obtain ⟨x, rfl⟩ := hf y
      exact LinearMap.congr_fun hφψ x
    have hj : Function.Injective j := e₁.injective.comp (hcomp.comp e₀.injective)
    exact ⟨b, LinearMap.range j, (LinearEquiv.ofInjective j hj).symm.toLinearMap,
      (LinearEquiv.ofInjective j hj).symm.surjective⟩
  | succ n ih =>
    obtain ⟨P, _, _, _, _, f, surjf⟩ := Module.exists_finite_presentation R N
    let sc := f.shortComplexKer
    have exac : sc.ShortExact := LinearMap.shortExact_shortComplexKer surjf
    have : IsNoetherian R P := inferInstance
    have : Module.Finite R sc.X₁ :=
      Module.finite_def.mpr ((inferInstance : IsNoetherian R (LinearMap.ker f)).noetherian ⊤)
    obtain ⟨b, S, q₀, hq₀⟩ := ih sc.X₁
    let p : Ext sc.X₁ M n →ₗ[R] Ext N M (n + 1) :=
      exac.extClass.precompOfLinear R M (add_comm 1 n)
    have hp : Function.Surjective p := precomp_extClass_surjective_of_projective_X₂ M exac n
    exact ⟨b, S, p ∘ₗ q₀, hp.comp hq₀⟩

private lemma isCofinite_of_isArtinian_of_finite_hom_local {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (I : Ideal R) {M : Type v} [AddCommGroup M] [Module R M]
    [IsArtinian R M] (hsupp : Module.support R M ⊆ PrimeSpectrum.zeroLocus (I : Set R))
    (hfin : Module.Finite R (R ⧸ I →ₗ[R] M)) : IsCofinite R I M := by
  by_cases hI : I = ⊤
  · subst hI
    have hemp : Module.support R M = ∅ := Set.eq_empty_of_subset hsupp
      (PrimeSpectrum.zeroLocus_empty_iff_eq_top.mpr rfl)
    have : Subsingleton M := Module.support_eq_empty_iff.mp hemp
    exact isCofinite_of_subsingleton R ⊤ M
  · have : Small.{max u v} R := small_max.{v} R
    let M' := ULift.{u, v} M
    let eM : M' ≃ₗ[R] M := ULift.moduleEquiv
    have : IsArtinian R M' := isArtinian_of_injective eM.toLinearMap eM.injective
    have hsupp' : Module.support R M' ⊆ PrimeSpectrum.zeroLocus (I : Set R) := by
      simpa [eM.support_eq] using hsupp
    have hfin' : Module.Finite R (R ⧸ I →ₗ[R] M') :=
      Module.Finite.equiv ((LinearEquiv.refl R (R ⧸ I)).arrowCongr eM.symm)
    refine (isCofinite_iff_of_ulift.{u, v, u} I M).mp ?_
    rw [isCofinite_iff_of_small]
    refine ⟨hsupp', fun i ↦ ?_⟩
    let Q := ModuleCat.of R (Shrink.{max u v} (R ⧸ I))
    have : Module.Finite R Q :=
      Module.Finite.equiv (Shrink.linearEquiv.{max u v} R (R ⧸ I)).symm
    let X := Ext Q (ModuleCat.of R M') i
    obtain ⟨b, S, q, hq⟩ := exists_surjective_submodule_pi_ext Q (ModuleCat.of R M') i
    have : IsArtinian R (Fin b → M') := inferInstance
    have : IsArtinian R S := inferInstance
    have hArtX : IsArtinian R X := isArtinian_of_surjective S q hq
    have hAnnX : I ≤ Module.annihilator R X := by
      intro r hr
      rw [Module.mem_annihilator]
      intro x
      have hrQ : r ∈ Module.annihilator R Q := by
        rw [(Shrink.linearEquiv.{max u v} R (R ⧸ I)).annihilator_eq, Ideal.annihilator_quotient]
        exact hr
      exact Ext.smul_eq_zero_of_mem_annihilator_left hrQ x
    obtain ⟨E, _, _, ι, hι⟩ := TauCeti.exists_isInjectiveEnvelope R (ResidueField R)
    let Rhat := AdicCompletion (maximalIdeal R) R
    let _ : Module Rhat E := TauCeti.AdicCompletion.torsionModule hι.mem_primaryComponent
    have : IsNoetherianRing Rhat := Ideal.isNoetherianRing_adicCompletion (maximalIdeal R)
    have : Small.{u} Rhat := inferInstance
    have hE_inj := hι.moduleInjective
    let qDual : (X →ₗ[R] E) →ₗ[Rhat] (S →ₗ[R] E) :=
      { toFun := fun φ ↦ φ.comp q
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hqDual_inj : Function.Injective qDual := fun φ ψ hφψ ↦ LinearMap.ext fun x ↦ by
      obtain ⟨s, rfl⟩ := hq x
      exact LinearMap.congr_fun hφψ s
    let subDual : ((Fin b → M') →ₗ[R] E) →ₗ[Rhat] (S →ₗ[R] E) :=
      { toFun := fun φ ↦ φ.comp S.subtype
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hsubDual_surj : Function.Surjective subDual := fun g ↦
      Module.Injective.extension_property R E S (Fin b → M') S.subtype S.injective_subtype g
    let piDual : (Fin b → (M' →ₗ[R] E)) ≃ₗ[Rhat] ((Fin b → M') →ₗ[R] E) :=
      { toFun := fun ψ ↦ ∑ k : Fin b, (ψ k).comp (LinearMap.proj k)
        invFun := fun φ k ↦ φ.comp (LinearMap.single R (fun _ : Fin b ↦ M') k)
        map_add' := fun _ _ ↦ by ext; simp [Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by ext; simp [Finset.smul_sum]
        left_inv := fun ψ ↦ funext fun k ↦ LinearMap.ext fun m ↦ by
          classical
          simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
            LinearMap.single_apply, Pi.single_apply]
          simp [apply_ite]
        right_inv := fun φ ↦ LinearMap.ext fun v ↦ by
          classical
          simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
            LinearMap.proj_apply, LinearMap.single_apply, ← map_sum]
          congr 1
          exact Finset.univ_sum_single v }
    have hM'dual_fin : Module.Finite Rhat (M' →ₗ[R] E) :=
      hι.finite_adicCompletion_linearMap_of_isArtinian M'
    have hPi_fin : Module.Finite Rhat (Fin b → (M' →ₗ[R] E)) := inferInstance
    have hFinDual_fin : Module.Finite Rhat ((Fin b → M') →ₗ[R] E) :=
      Module.Finite.equiv piDual
    have hSDual_noeth : IsNoetherian Rhat (S →ₗ[R] E) :=
      isNoetherian_of_surjective subDual (LinearMap.range_eq_top.mpr hsubDual_surj)
    have hXDual_noeth : IsNoetherian Rhat (X →ₗ[R] E) :=
      isNoetherian_of_injective qDual hqDual_inj
    have hXDual_fin : Module.Finite Rhat (X →ₗ[R] E) :=
      Module.finite_def.mpr (hXDual_noeth.noetherian ⊤)
    have hM'_tor : ∀ m : M', m ∈ (maximalIdeal R).primaryComponent M' :=
      IsArtinian.mem_primaryComponent_maximalIdeal
    have hX_tor : ∀ x : X, x ∈ (maximalIdeal R).primaryComponent X :=
      IsArtinian.mem_primaryComponent_maximalIdeal
    let _ : Module Rhat M' := TauCeti.AdicCompletion.torsionModule hM'_tor
    let _ : Module Rhat X := TauCeti.AdicCompletion.torsionModule hX_tor
    let eM' : (M' →ₗ[Rhat] E) ≃ₗ[Rhat] (M' →ₗ[R] E) :=
      TauCeti.AdicCompletion.torsionRestrictScalarsLinearEquiv hM'_tor hι.mem_primaryComponent
    let eX : (X →ₗ[Rhat] E) ≃ₗ[Rhat] (X →ₗ[R] E) :=
      TauCeti.AdicCompletion.torsionRestrictScalarsLinearEquiv hX_tor hι.mem_primaryComponent
    let Ihat : Ideal Rhat := I.map (algebraMap R Rhat)
    have hsupp_sub1 : Module.support Rhat (X →ₗ[R] E) ⊆ Module.support Rhat (M' →ₗ[Rhat] E) := by
      have h1 := (Module.support_subset_of_injective qDual hqDual_inj).trans
        (Module.support_subset_of_surjective subDual hsubDual_surj)
      rw [← piDual.support_eq, Module.support_pi, ← eM'.support_eq] at h1
      exact h1.trans (Set.iUnion_subset fun _ ↦ Set.Subset.rfl)
    have hIhat_ann : Ihat ≤ Module.annihilator Rhat (X →ₗ[Rhat] E) := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, Module.mem_annihilator]
      intro φ
      ext x
      have hrx : r • x = 0 := (Module.mem_annihilator.mp (hAnnX hr)) x
      change (algebraMap R Rhat r • φ) x = 0
      rw [LinearMap.smul_apply, algebraMap_smul, ← algebraMap_smul Rhat r (φ x),
        ← LinearMap.map_smul, algebraMap_smul, hrx, map_zero]
    have hsupp_sub2 :
        Module.support Rhat (X →ₗ[R] E) ⊆ PrimeSpectrum.zeroLocus (Ihat : Set Rhat) := by
      rw [← eX.support_eq]
      exact (Module.support_subset_zeroLocus_annihilator).trans
        (PrimeSpectrum.zeroLocus_anti_mono hIhat_ann)
    let That := Submodule.torsionBySet Rhat M' Ihat
    have hThat_eq : That.restrictScalars R = Submodule.torsionBySet R M' I :=
      Submodule.torsionBySet_map_algebraMap_restrictScalars I
    let eThat : That ≃ₗ[R] (R ⧸ I →ₗ[R] M') :=
      (LinearEquiv.ofEq _ _ hThat_eq).trans (I.quotientLinearMapEquivTorsionBySet M').symm
    have : Module.Finite R That := Module.Finite.equiv eThat.symm
    have : Module.Finite Rhat That := Module.Finite.of_restrictScalars_finite R Rhat That
    have : Module.Injective Rhat E := hι.moduleInjective_adicCompletion
    let hι_hat := hι.isInjectiveEnvelope_adicCompletionResidueFieldMap
    have hThatDual_art : IsArtinian Rhat (That →ₗ[Rhat] E) :=
      hι_hat.isArtinian_linearMap_of_finite That
    have hThatDual_supp : Module.support Rhat (That →ₗ[Rhat] E) ⊆
        PrimeSpectrum.zeroLocus (maximalIdeal Rhat : Set Rhat) :=
      support_subset_zeroLocus_maximalIdeal_of_forall_mem_primaryComponent
        IsArtinian.mem_primaryComponent_maximalIdeal
    let eQuot : ((M' →ₗ[Rhat] E) ⧸ (Ihat • (⊤ : Submodule Rhat (M' →ₗ[Rhat] E)))) ≃ₗ[Rhat]
        (That →ₗ[Rhat] E) :=
      Submodule.quotientSmulTopEquivTorsionBySetDual (IsNoetherian.noetherian Ihat)
    have : Module.Finite Rhat (M' →ₗ[Rhat] E) := Module.Finite.equiv eM'.symm
    have hXDual_supp : Module.support Rhat (X →ₗ[R] E) ⊆
        PrimeSpectrum.zeroLocus (maximalIdeal Rhat : Set Rhat) := by
      refine (Set.subset_inter hsupp_sub1 hsupp_sub2).trans ?_
      rw [← Module.support_quotient, eQuot.support_eq]
      exact hThatDual_supp
    exact finite_of_isArtinian_of_dual_finite_of_support_subset hι hXDual_fin hXDual_supp

private lemma bijective_mkLinearMap_of_powerTorsion_eq_top {R : Type u} [CommRing R]
    {m : Ideal R} [hm : m.IsMaximal] {N : Type v} [AddCommGroup N] [Module R N]
    (hpt : m.powerTorsion N = ⊤) :
    Function.Bijective (LocalizedModule.mkLinearMap m.primeCompl N) := by
  refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
  · rw [← sub_eq_zero] at hxy ⊢
    rw [← map_sub, LocalizedModule.mkLinearMap_apply, IsLocalizedModule.mk_eq_mk',
      IsLocalizedModule.mk'_eq_zero'] at hxy
    obtain ⟨s, hs⟩ := hxy
    rw [Submonoid.smul_def] at hs
    obtain ⟨n, hn⟩ := Ideal.mem_powerTorsion_iff.mp (hpt ▸ Submodule.mem_top : x - y ∈ _)
    obtain ⟨b, i, hi, hbi⟩ := Ideal.IsMaximal.exists_inv_pow m s.2 n
    have hsub : (1 : R) • (x - y) = (b * (s : R) + i) • (x - y) := by rw [hbi]
    rw [one_smul, add_smul, mul_smul, hs, smul_zero, zero_add, hn i hi] at hsub
    exact hsub
  · induction z using LocalizedModule.induction_on with | h x s =>
    obtain ⟨n, hn⟩ := Ideal.mem_powerTorsion_iff.mp (hpt ▸ Submodule.mem_top : x ∈ _)
    obtain ⟨b, i, hi, hbi⟩ := Ideal.IsMaximal.exists_inv_pow m s.2 n
    refine ⟨b • x, ?_⟩
    rw [LocalizedModule.mkLinearMap_apply, IsLocalizedModule.mk_eq_mk',
      IsLocalizedModule.mk_eq_mk', IsLocalizedModule.mk'_eq_mk'_iff]
    refine ⟨1, ?_⟩
    simp only [Submonoid.smul_def, one_smul]
    rw [← mul_smul, mul_comm (s : R) b]
    have hsub : (b * (s : R)) • x + i • x = (1 : R) • x := by rw [← add_smul, hbi]
    rw [hn i hi, add_zero, one_smul] at hsub
    exact hsub.symm

private lemma isArtinian_of_powerTorsion_maximalIdeal_eq_top_of_isMaximal_loc
    {R : Type u} [CommRing R] {m : Ideal R} [m.IsMaximal] {N : Type v}
    [AddCommGroup N] [Module R N] (hpt : m.powerTorsion N = ⊤) [IsArtinian R N] :
    IsArtinian (Localization.AtPrime m) (LocalizedModule m.primeCompl N) := by
  let Rₘ := Localization.AtPrime m
  let e : N ≃ₗ[R] LocalizedModule m.primeCompl N :=
    LinearEquiv.ofBijective _ (bijective_mkLinearMap_of_powerTorsion_eq_top hpt)
  have : IsArtinian R (LocalizedModule m.primeCompl N) := (e.isArtinian_iff).mp ‹_›
  exact isArtinian_of_tower R ‹_›

private noncomputable def module_equiv_pi_powerTorsion_of_finite_maximal {R : Type u} [CommRing R]
    {S : Finset (Ideal R)} (hm : ∀ m ∈ S, m.IsMaximal)
    {M : Type v} [AddCommGroup M] [Module R M]
    (hpt : (⨅ m ∈ S, m).powerTorsion M = ⊤) :
    M ≃ₗ[R] (Π m : S, m.1.powerTorsion M) := by
  classical
  let φ : (Π m : S, m.1.powerTorsion M) →ₗ[R] M :=
    { toFun := fun f ↦ ∑ m : S, (f m : M)
      map_add' := fun f g ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun r f ↦ by simp [Finset.smul_sum] }
  have hcop : ∀ n : ℕ, (S : Set (Ideal R)).Pairwise fun m₁ m₂ ↦ m₁ ^ n ⊔ m₂ ^ n = ⊤ := by
    intro n m₁ hm₁ m₂ hm₂ hne
    exact Ideal.pow_sup_pow_eq_top ((hm m₁ hm₁).coprime_of_ne (hm m₂ hm₂) hne)
  have hpow_iInf : ∀ n : ℕ, (⨅ m ∈ S, m) ^ n = ⨅ m ∈ S, m ^ n := by
    intro n
    have hcop₁ : (S : Set (Ideal R)).Pairwise (Function.onFun IsCoprime fun m ↦ m) :=
      fun m₁ hm₁ m₂ hm₂ hne ↦ Ideal.isCoprime_iff_sup_eq.mpr ((hm m₁ hm₁).coprime_of_ne
        (hm m₂ hm₂) hne)
    have hcop₂ : (S : Set (Ideal R)).Pairwise (Function.onFun IsCoprime fun m ↦ m ^ n) :=
      fun m₁ hm₁ m₂ hm₂ hne ↦ Ideal.isCoprime_iff_sup_eq.mpr (hcop n hm₁ hm₂ hne)
    rw [← Ideal.prod_eq_iInf_of_pairwise_isCoprime hcop₁,
      ← Ideal.prod_eq_iInf_of_pairwise_isCoprime hcop₂, Finset.prod_pow]
  have hbij : Function.Bijective φ := by
    refine ⟨(injective_iff_map_eq_zero φ).mpr fun f hf ↦ ?_, fun x ↦ ?_⟩
    · have hexp : ∀ m : S, ∃ n : ℕ, (f m : M) ∈ Submodule.torsionBySet R M ↑(m.1 ^ n) :=
        fun m ↦ Ideal.mem_powerTorsion_iff_mem_torsionBySet.mp (f m).2
      choose n hn using hexp
      let N : ℕ := Finset.univ.sup n
      have htor : ∀ m : S, (f m : M) ∈ Submodule.torsionBySet R M ↑(m.1 ^ N) := fun m ↦
        Submodule.torsionBySet_le_torsionBySet_pow (n m) N (Finset.le_sup (Finset.mem_univ m))
          m.1 (hn m)
      have hdisj : ∀ m : S,
          Disjoint (Submodule.torsionBySet R M ↑(m.1 ^ N))
            (⨆ m' ∈ (Finset.univ.erase m : Finset S),
              Submodule.torsionBySet R M ↑(m'.1 ^ N)) := fun m ↦ by
        have hind := Submodule.supIndep_torsionBySet_ideal (M := M) (p := fun m ↦ m ^ N) (hcop N)
        let K := Finset.univ.erase m
        have hind' : Finset.SupIndep S (fun i ↦ Submodule.torsionBySet R M ↑(i ^ N)) := hind
        have hsup_le : (⨆ m' ∈ K, Submodule.torsionBySet R M ↑(m'.1 ^ N)) ≤
            ((S.erase m.1).sup fun i ↦ Submodule.torsionBySet R M ↑(i ^ N)) := by
          refine iSup₂_le fun m' hm' ↦ ?_
          have hm'_ne : m'.1 ∈ S.erase m.1 := Finset.mem_erase.mpr
            ⟨fun heq ↦ (Finset.mem_erase.mp hm').1 (Subtype.ext heq), m'.2⟩
          exact Finset.le_sup (f := fun i : Ideal R ↦ Submodule.torsionBySet R M ↑(i ^ N)) hm'_ne
        exact (hind'.disjoint_sup_sup (Finset.singleton_subset_iff.mpr m.2)
          (Finset.erase_subset m.1 S) (Finset.disjoint_singleton_left.mpr
            (Finset.notMem_erase m.1 S)) |>.mono_right hsup_le).mono_left (by simp)
      ext m
      have hsum : (f m : M) = - ∑ m' ∈ Finset.univ.erase m, (f m' : M) := by
        have hf0 : (f m : M) + ∑ m' ∈ Finset.univ.erase m, (f m' : M) = 0 := by
          simpa [φ, Finset.add_sum_erase] using hf
        exact eq_neg_of_add_eq_zero_left hf0
      have hmem1 : (f m : M) ∈ Submodule.torsionBySet R M ↑(m.1 ^ N) := htor m
      have hmem2 : (f m : M) ∈ ⨆ m' ∈ (Finset.univ.erase m : Finset S),
          Submodule.torsionBySet R M ↑(m'.1 ^ N) := by
        rw [hsum]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun m' hm' ↦ ?_)
        exact Submodule.mem_iSup_of_mem m' (Submodule.mem_iSup_of_mem hm' (htor m'))
      exact (Submodule.disjoint_def.mp (hdisj m)) (f m : M) hmem1 hmem2
    · obtain ⟨n, hn⟩ := Ideal.mem_powerTorsion_iff_mem_torsionBySet.mp
        (hpt ▸ Submodule.mem_top : x ∈ _)
      have hxn : x ∈ Submodule.torsionBySet R M ↑(⨅ m ∈ S, m ^ n) := by
        rwa [← hpow_iInf n]
      rw [← Submodule.iSup_torsionBySet_ideal_eq_torsionBySet_iInf (hcop n)] at hxn
      have hsub_le : (⨆ m ∈ S, Submodule.torsionBySet R M ↑(m ^ n)) ≤
          ⨆ m : S, m.1.powerTorsion M := by
        refine iSup₂_le fun m hmS ↦ ?_
        exact le_iSup_of_le ⟨m, hmS⟩ (Ideal.torsionBySet_pow_le_powerTorsion m M n)
      have hx_top : x ∈ ⨆ m : S, m.1.powerTorsion M := hsub_le hxn
      rw [← DirectSum.range_coeLinearMap] at hx_top
      obtain ⟨d, hd⟩ := hx_top
      refine ⟨fun m ↦ d m, ?_⟩
      change ∑ m : S, (d m : M) = x
      rw [← hd]
      have hcoe := DirectSum.coeLinearMap_eq_dfinsuppSum (fun m : S ↦ m.1.powerTorsion M) d
      rw [hcoe, DFinsupp.sum]
      exact (Finset.sum_subset (Finset.subset_univ d.support) fun m _ hm ↦ by
        simp [DFinsupp.notMem_support_iff.mp hm]).symm
  exact (LinearEquiv.ofBijective φ hbij).symm

private lemma support_finite_and_isMaximal_of_isArtinian {R : Type u} [CommRing R]
    [IsNoetherianRing R] (M : Type v) [AddCommGroup M] [Module R M] [IsArtinian R M] :
    (Module.support R M).Finite ∧ ∀ p ∈ Module.support R M, p.asIdeal.IsMaximal := by
  have hmax : ∀ p ∈ Module.support R M, p.asIdeal.IsMaximal := by
    intro p hp
    obtain ⟨x, hx_le⟩ := Module.mem_support_iff_exists_annihilator.mp hp
    have : IsArtinian R (R ∙ x) := inferInstance
    let e := Ideal.quotTorsionOfEquivSpanSingleton R M x
    have : IsArtinian R (R ⧸ Ideal.torsionOf R M x) := isArtinian_of_linearEquiv e.symm
    have : IsArtinianRing (R ⧸ Ideal.torsionOf R M x) :=
      isArtinian_of_tower R ‹_›
    have hle_tor : Ideal.torsionOf R M x ≤ p.asIdeal := by
      rwa [← Ideal.annihilator_span_singleton_eq_torsionOf]
    let q := p.asIdeal.map (Ideal.Quotient.mk (Ideal.torsionOf R M x))
    have hq_prime : q.IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by simpa [Ideal.mk_ker] using hle_tor)
    have hq_max : q.IsMaximal := IsArtinianRing.isMaximal_of_isPrime q
    have hcomap : q.comap (Ideal.Quotient.mk (Ideal.torsionOf R M x)) = p.asIdeal := by
      rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
      exact sup_eq_left.mpr hle_tor
    rw [← hcomap]
    exact Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  refine ⟨?_, hmax⟩
  by_contra hinf
  have hinf' : (Module.support R M).Infinite := hinf
  let emb := Set.Infinite.natEmbedding (Module.support R M) hinf'
  let p : ℕ → PrimeSpectrum R := fun k ↦ (emb k).1
  have hp_inj : Function.Injective p := Subtype.val_injective.comp emb.injective
  have hp_ass : ∀ k : ℕ, (p k).asIdeal ∈ associatedPrimes R M := fun k ↦ by
    have hpk_supp : p k ∈ Module.support R M := (emb k).2
    obtain ⟨q, hq, hqp⟩ := Module.mem_support_iff_exists_associatedPrimes_le.mp hpk_supp
    have hq_max : q.IsMaximal := hmax ⟨q, hq.isPrime⟩ hq.mem_support
    have hq_eq : q = (p k).asIdeal := hq_max.eq_of_le (p k).isPrime.ne_top hqp
    exact hq_eq ▸ hq
  have hx_exists : ∀ k : ℕ, ∃ x : M, (p k).asIdeal = (R ∙ x).annihilator := fun k ↦ by
    obtain ⟨_, x, hx⟩ := isAssociatedPrime_iff.mp (hp_ass k)
    refine ⟨x, ?_⟩
    rw [hx, Submodule.bot_colon']
  choose x hx using hx_exists
  let U : ℕ →o (Submodule R M)ᵒᵈ :=
    { toFun := fun k ↦ OrderDual.toDual (Submodule.span R {y | ∃ j, k ≤ j ∧ x j = y})
      monotone' := fun a b hab ↦
        Submodule.span_mono fun _ ⟨j, hj, hy⟩ ↦ ⟨j, hab.trans hj, hy⟩ }
  obtain ⟨k, hk⟩ := IsArtinian.monotone_stabilizes U
  have hUk : OrderDual.ofDual (U k) = OrderDual.ofDual (U (k + 1)) :=
    congrArg OrderDual.ofDual (hk (k + 1) (Nat.le_succ k))
  have hxk_mem : x k ∈ Submodule.span R {y | ∃ j, k + 1 ≤ j ∧ x j = y} := by
    rw [← show OrderDual.ofDual (U (k + 1)) = Submodule.span R {y | ∃ j, k + 1 ≤ j ∧ x j = y} from
        rfl, ← hUk]
    exact Submodule.subset_span ⟨k, le_rfl, rfl⟩
  obtain ⟨f, t, hts, _, hf_sum⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hxk_mem
  let idx : t → {j : ℕ // k + 1 ≤ j} := fun a ↦
    ⟨Classical.choose (hts a.2), (Classical.choose_spec (hts a.2)).1⟩
  have hidx : ∀ a : t, x (idx a).1 = a.1 := fun a ↦
    (Classical.choose_spec (hts a.2)).2
  let J : Finset ℕ := Finset.univ.image (fun a : t ↦ (idx a).1)
  have hJ_gt : ∀ j ∈ J, k + 1 ≤ j := fun j hj ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
    exact (idx a).2
  have hinf_le : J.inf (fun j ↦ (p j).asIdeal) ≤ (p k).asIdeal := by
    intro r hr
    rw [hx k, Submodule.mem_annihilator_span_singleton]
    have hr_all : ∀ a ∈ t, r • a = 0 := fun a ha ↦ by
      have haJ : (idx ⟨a, ha⟩).1 ∈ J := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hrj : r ∈ (p (idx ⟨a, ha⟩).1).asIdeal :=
        (Finset.inf_le (f := fun j ↦ (p j).asIdeal) haJ) hr
      rw [hx (idx ⟨a, ha⟩).1, Submodule.mem_annihilator_span_singleton, hidx ⟨a, ha⟩] at hrj
      exact hrj
    rw [← hf_sum, Finset.smul_sum]
    exact Finset.sum_eq_zero fun a ha ↦ by rw [smul_comm, hr_all a ha, smul_zero]
  obtain ⟨j, hjJ, hjp⟩ := ((p k).isPrime.inf_le').mp hinf_le
  have hj_max : (p j).asIdeal.IsMaximal := hmax (p j) (emb j).2
  have hne_pk : p j ≠ p k := fun h ↦ by
    have hjk := hp_inj h
    have := hJ_gt j hjJ
    omega
  exact hne_pk (PrimeSpectrum.ext (hj_max.eq_of_le (p k).isPrime.ne_top hjp))

private lemma finite_of_powerTorsion_of_finite_localizedModule {R : Type u} [CommRing R]
    {m : Ideal R} [hm : m.IsMaximal] {E : Type v} [AddCommGroup E] [Module R E]
    (hpt : m.powerTorsion E = ⊤)
    (hfin : Module.Finite (Localization.AtPrime m) (LocalizedModule m.primeCompl E)) :
    Module.Finite R E := by
  classical
  let Rₘ := Localization.AtPrime m
  let Eₘ := LocalizedModule m.primeCompl E
  have hbij := bijective_mkLinearMap_of_powerTorsion_eq_top hpt
  let e : E ≃ₗ[R] Eₘ := LinearEquiv.ofBijective (LocalizedModule.mkLinearMap m.primeCompl E) hbij
  obtain ⟨s, hs⟩ := Module.finite_def.mp hfin
  let g : s → E := fun y ↦ (e.symm y.1)
  have hexp : ∀ y : s, ∃ n : ℕ, ∀ a ∈ m ^ n, a • g y = 0 := fun y ↦
    Ideal.mem_powerTorsion_iff.mp (hpt ▸ Submodule.mem_top : g y ∈ m.powerTorsion E)
  choose n hn using hexp
  refine Module.finite_def.mpr ⟨Finset.univ.image g, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hex_span : e x ∈ Submodule.span Rₘ (s : Set Eₘ) := hs ▸ Submodule.mem_top
  obtain ⟨c, t, hts, _, hsum⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hex_span
  have hmem_span : ∀ y ∈ t, c y • y ∈ Submodule.map e.toLinearMap
      (Submodule.span R (Finset.univ.image g : Set E)) := fun y hy ↦ by
    have hy_s : y ∈ s := hts hy
    let ys : s := ⟨y, hy_s⟩
    have hcg : c y • y = c y • e (g ys) := by simp [ys, g]
    rw [hcg]
    induction (c y) using Localization.induction_on with | H r =>
    rcases r with ⟨a, u⟩
    obtain ⟨b, i, hi, hbi⟩ := Ideal.IsMaximal.exists_inv_pow m u.2 (n ys)
    have hsmul : Localization.mk a u • e (g ys) = e ((a * b) • g ys) := by
      apply (IsLocalization.map_units Rₘ u).smul_left_cancel.mp
      have hmul_loc : (algebraMap R Rₘ ↑u) * Localization.mk a u = algebraMap R Rₘ a := by
        rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
          ← Localization.mk_one_eq_algebraMap, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp only [Submonoid.coe_one, Submonoid.coe_mul]; ring⟩
      rw [← mul_smul, hmul_loc, algebraMap_smul, algebraMap_smul, ← e.map_smul, ← e.map_smul]
      congr 1
      calc a • g ys
          = (a * (b * (u : R) + i)) • g ys := by rw [hbi, mul_one]
        _ = ((u : R) * (a * b) + a * i) • g ys := by
            rw [show a * (b * (u : R) + i) = (u : R) * (a * b) + a * i by ring]
        _ = (u : R) • (a * b) • g ys + a • i • g ys := by rw [add_smul, smul_smul, smul_smul]
        _ = (u : R) • (a * b) • g ys := by rw [hn ys i hi, smul_zero, add_zero]
    change Localization.mk a u • e (g ys) ∈ _
    rw [hsmul]
    exact Submodule.mem_map_of_mem (Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem g
        (Finset.mem_univ ys)))))
  have hx_map : e x ∈ Submodule.map e.toLinearMap
      (Submodule.span R (Finset.univ.image g : Set E)) := by
    rw [← hsum]
    exact Submodule.sum_mem _ fun y hy ↦ hmem_span y hy
  obtain ⟨x', hx', hxx'⟩ := Submodule.mem_map.mp hx_map
  exact e.injective hxx' ▸ hx'

private lemma isCofinite_of_isArtinian_of_powerTorsion_isMaximal {R : Type u} [CommRing R]
    [IsNoetherianRing R] {m : Ideal R} [hm : m.IsMaximal] (I : Ideal R) {N : Type v}
    [AddCommGroup N] [Module R N] [IsArtinian R N] (hpt : m.powerTorsion N = ⊤)
    (hsupp : Module.support R N ⊆ PrimeSpectrum.zeroLocus (I : Set R))
    (hfin : Module.Finite R (R ⧸ I →ₗ[R] N)) : IsCofinite R I N := by
  let Rₘ := Localization.AtPrime m
  have : IsLocalRing Rₘ := inferInstance
  have : IsNoetherianRing Rₘ := inferInstance
  have hSmallN : Small.{u} N := by
    classical
    let Nₘ := LocalizedModule m.primeCompl N
    have hbij := bijective_mkLinearMap_of_powerTorsion_eq_top hpt
    let eLoc : N ≃ₗ[R] Nₘ := LinearEquiv.ofBijective _ hbij
    have hArt_loc : IsArtinian Rₘ Nₘ :=
      isArtinian_of_powerTorsion_maximalIdeal_eq_top_of_isMaximal_loc hpt
    have hm_map : m.map (algebraMap R Rₘ) = maximalIdeal Rₘ :=
      IsLocalization.AtPrime.map_eq_maximalIdeal m Rₘ
    have hptₘ : (maximalIdeal Rₘ).powerTorsion Nₘ = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro y
      obtain ⟨x, rfl⟩ := hbij.2 y
      obtain ⟨n, hn⟩ := Ideal.mem_powerTorsion_iff_mem_torsionBySet.mp
        (hpt ▸ Submodule.mem_top : x ∈ m.powerTorsion N)
      refine Ideal.mem_powerTorsion_iff_mem_torsionBySet.mpr ⟨n, ?_⟩
      have hpow : maximalIdeal Rₘ ^ n = (m ^ n).map (algebraMap R Rₘ) := by
        rw [← hm_map, Ideal.map_pow]
      rw [hpow, ← Submodule.restrictScalars_mem (S := R),
        Submodule.torsionBySet_map_algebraMap_restrictScalars (m ^ n)]
      exact (Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨a, ha⟩ ↦ by
        rw [← map_smul, (Submodule.mem_torsionBySet_iff _ _).mp hn ⟨a, ha⟩, map_zero]
    let Sₘ := Submodule.torsionBySet Rₘ Nₘ (maximalIdeal Rₘ)
    let κ := Rₘ ⧸ maximalIdeal Rₘ
    let _ : Field κ := Ideal.Quotient.field (maximalIdeal Rₘ)
    have htor : Module.IsTorsionBySet Rₘ Sₘ (maximalIdeal Rₘ) :=
      Submodule.torsionBySet_isTorsionBySet (R := Rₘ) (M := Nₘ) (maximalIdeal Rₘ)
    let _ : Module κ Sₘ := htor.module
    have : IsScalarTower Rₘ κ Sₘ := htor.isScalarTower
    have : IsArtinian κ Sₘ := isArtinian_of_tower Rₘ (inferInstance : IsArtinian Rₘ Sₘ)
    have : Module.Finite κ Sₘ :=
      IsSemiprimaryRing.finite_of_isArtinian (R₀ := κ) (R := κ) (M := Sₘ)
    let b := Module.Free.chooseBasis κ Sₘ
    have : Finite (Module.Free.ChooseBasisIndex κ Sₘ) := Module.Finite.finite_basis b
    let _ : Fintype (Module.Free.ChooseBasisIndex κ Sₘ) := Fintype.ofFinite _
    let n := Fintype.card (Module.Free.ChooseBasisIndex κ Sₘ)
    let eS : Sₘ ≃ₗ[Rₘ] (Fin n → ResidueField Rₘ) :=
      ((b.equivFun.trans (LinearEquiv.funCongrLeft κ κ (Fintype.equivFin _).symm)).restrictScalars
        Rₘ).trans (LinearEquiv.piCongrRight fun _ ↦
          TauCeti.quotientEquivResidueField (maximalIdeal.isMaximal Rₘ))
    obtain ⟨E, _, _, ι, hι⟩ := TauCeti.exists_isInjectiveEnvelope Rₘ (ResidueField Rₘ)
    have : Module.Injective Rₘ E := hι.moduleInjective
    have : Module.Injective Rₘ (Fin n → E) := inferInstance
    let embPi : (Fin n → ResidueField Rₘ) →ₗ[Rₘ] (Fin n → E) :=
      LinearMap.pi fun i ↦ ι ∘ₗ LinearMap.proj i
    have hembPi : Function.Injective embPi := fun u v huv ↦ funext fun i ↦
      hι.injective (congrFun huv i)
    obtain ⟨j, hj⟩ := Module.Injective.extension_property Rₘ (Fin n → E) Sₘ Nₘ Sₘ.subtype
      Sₘ.injective_subtype (embPi ∘ₗ eS.toLinearMap)
    have hmem_prim : ∀ x : Nₘ, x ∈ (maximalIdeal Rₘ).primaryComponent Nₘ := fun x ↦ by
      obtain ⟨k, hk⟩ := Ideal.mem_powerTorsion_iff_mem_torsionBySet.mp
        (hptₘ ▸ Submodule.mem_top : x ∈ (maximalIdeal Rₘ).powerTorsion Nₘ)
      exact ((maximalIdeal Rₘ).primaryComponent_mem Nₘ x).mpr ⟨k, hk⟩
    have hess : TauCeti.IsEssential (LinearMap.range Sₘ.subtype) := by
      rw [Submodule.range_subtype]
      exact IsLocalRing.isEssential_torsionBySet_maximalIdeal hmem_prim
    have hj_inj : Function.Injective j :=
      hess.injective_of_injective_comp (hj ▸ hembPi.comp eS.injective)
    exact small_of_injective (hj_inj.comp eLoc.injective)
  let N' := Shrink.{u} N
  let eN : N' ≃ₗ[R] N := Shrink.linearEquiv.{u} R N
  have : IsArtinian R N' := (eN.isArtinian_iff).mpr ‹_›
  have hpt' : m.powerTorsion N' = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    obtain ⟨n, hn⟩ := Ideal.mem_powerTorsion_iff.mp (hpt ▸ Submodule.mem_top : eN x ∈ _)
    exact Ideal.mem_powerTorsion_iff.mpr ⟨n, fun a ha ↦ eN.injective (by
      rw [eN.map_smul, hn a ha, map_zero])⟩
  have hsupp' : Module.support R N' ⊆ PrimeSpectrum.zeroLocus (I : Set R) := by
    simpa [eN.support_eq] using hsupp
  have hfin' : Module.Finite R (R ⧸ I →ₗ[R] N') :=
    Module.Finite.equiv ((LinearEquiv.refl R (R ⧸ I)).arrowCongr eN.symm)
  refine (isCofinite_iff_of_linearEquiv I eN).mp ?_
  rw [isCofinite_iff_of_sameUniv]
  refine ⟨hsupp', fun i ↦ ?_⟩
  let Iₘ : Ideal Rₘ := I.map (algebraMap R Rₘ)
  let N'ₘ := Shrink.{u} (LocalizedModule m.primeCompl N')
  let eN'ₘ : LocalizedModule m.primeCompl N' ≃ₗ[Rₘ] N'ₘ :=
    (Shrink.linearEquiv.{u} Rₘ (LocalizedModule m.primeCompl N')).symm
  have hArtN'ₘ : IsArtinian Rₘ N'ₘ := by
    have : IsArtinian Rₘ (LocalizedModule m.primeCompl N') :=
      isArtinian_of_powerTorsion_maximalIdeal_eq_top_of_isMaximal_loc hpt'
    exact (eN'ₘ.isArtinian_iff).mp this
  have hsuppN'ₘ : Module.support Rₘ N'ₘ ⊆ PrimeSpectrum.zeroLocus (Iₘ : Set Rₘ) := by
    intro q hq
    rw [← eN'ₘ.support_eq, LocalizedModule.support_atPrime_eq_preimage_comap] at hq
    have hqR := hsupp' hq
    rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe] at hqR ⊢
    exact Ideal.map_le_iff_le_comap.mpr hqR
  let eQ₁ : (LocalizedModule m.primeCompl R ⧸ I.localized m.primeCompl) ≃ₗ[Rₘ]
      LocalizedModule m.primeCompl (R ⧸ I) :=
    localizedQuotientEquiv m.primeCompl I
  let eR : LocalizedModule m.primeCompl R ≃ₗ[Rₘ] Rₘ :=
    LocalizedModule.equivLocalization m.primeCompl
  have hI_loc : Submodule.map eR.toLinearMap (I.localized m.primeCompl) = Iₘ := by
    ext z
    induction z using Localization.induction_on with | H z' =>
    rcases z' with ⟨a, t⟩
    simp only [Submodule.mem_map, Submodule.mem_localized', LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨r, hr, s, rfl⟩, h⟩
      rw [← h, ← IsLocalizedModule.mk_eq_mk', LocalizedModule.equivLocalization_mk]
      rw [show Localization.mk r s = algebraMap R Rₘ r * Localization.mk 1 s by
        rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, one_mul]]
      exact Ideal.mul_mem_right _ Iₘ (Ideal.mem_map_of_mem _ hr)
    · intro hz
      rw [IsLocalization.mem_map_algebraMap_iff (M := m.primeCompl)] at hz
      obtain ⟨⟨⟨r, hr⟩, s⟩, hrs⟩ := hz
      refine ⟨LocalizedModule.mk r s, ⟨r, hr, s, (IsLocalizedModule.mk_eq_mk' s r).symm⟩, ?_⟩
      rw [LocalizedModule.equivLocalization_mk]
      rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
        Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hrs
      obtain ⟨c, hc⟩ := hrs
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨c, by
        simp only [Submonoid.coe_one, one_mul, mul_one] at hc ⊢
        rw [mul_comm (s : R) a]
        exact hc.symm⟩
  let eQ₂ : (LocalizedModule m.primeCompl R ⧸ I.localized m.primeCompl) ≃ₗ[Rₘ] (Rₘ ⧸ Iₘ) :=
    Submodule.Quotient.equiv (I.localized m.primeCompl) Iₘ eR hI_loc
  let eQₘ : Shrink.{u} (LocalizedModule m.primeCompl (R ⧸ I)) ≃ₗ[Rₘ] (Rₘ ⧸ Iₘ) :=
    (Shrink.linearEquiv.{u} Rₘ _).trans (eQ₁.symm.trans eQ₂)
  let F := ModuleCat.localizedModuleFunctor.{u} m.primeCompl
  let isoQ : F.obj (ModuleCat.of R (R ⧸ I)) ≅ ModuleCat.of Rₘ (Rₘ ⧸ Iₘ) := eQₘ.toModuleIso
  let isoN : F.obj (ModuleCat.of R N') ≅ ModuleCat.of Rₘ N'ₘ :=
    (Shrink.linearEquiv.{u} Rₘ _).toModuleIso.trans eN'ₘ.toModuleIso
  have hExtIso : ∀ k : ℕ,
      LocalizedModule m.primeCompl (Ext (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R N') k) ≃ₗ[Rₘ]
        Ext (ModuleCat.of Rₘ (Rₘ ⧸ Iₘ)) (ModuleCat.of Rₘ N'ₘ) k := fun k ↦
    (ModuleCat.localizedModuleExtLinearEquiv m.primeCompl (ModuleCat.of R (R ⧸ I))
      (ModuleCat.of R N') k).trans (TauCeti.extLinearEquivOfIso Rₘ isoQ isoN k)
  have hfin_ext0_R :
      Module.Finite R (Ext (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R N') 0) :=
    Module.Finite.equiv (Ext.linearEquiv₀.trans ModuleCat.homLinearEquiv).symm
  have hfin_loc0 : Module.Finite Rₘ
      (LocalizedModule m.primeCompl (Ext (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R N') 0)) :=
    inferInstance
  let e₀ₘ : Ext (ModuleCat.of Rₘ (Rₘ ⧸ Iₘ)) (ModuleCat.of Rₘ N'ₘ) 0 ≃ₗ[Rₘ] (Rₘ ⧸ Iₘ →ₗ[Rₘ] N'ₘ) :=
    Ext.linearEquiv₀.trans ModuleCat.homLinearEquiv
  have hfinₘ : Module.Finite Rₘ (Rₘ ⧸ Iₘ →ₗ[Rₘ] N'ₘ) :=
    Module.Finite.equiv ((hExtIso 0).trans e₀ₘ)
  have hCofₘ : IsCofinite Rₘ Iₘ N'ₘ :=
    isCofinite_of_isArtinian_of_finite_hom_local Iₘ hsuppN'ₘ hfinₘ
  have hfin_ext_loc : Module.Finite Rₘ
      (LocalizedModule m.primeCompl (Ext (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R N') i)) := by
    have hfin_extₘ := ((isCofinite_iff_of_sameUniv Iₘ N'ₘ).mp hCofₘ).2 i
    exact Module.Finite.equiv (hExtIso i).symm
  let E := Ext (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R N') i
  obtain ⟨b, S, q, hq⟩ := exists_surjective_submodule_pi_ext (ModuleCat.of R (R ⧸ I))
    (ModuleCat.of R N') i
  have hpt_E : m.powerTorsion E = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    obtain ⟨s, rfl⟩ := hq x
    have hs_tor : (s : Fin b → N') ∈ m.powerTorsion (Fin b → N') := by
      have hfin_tor : ∀ k : Fin b, ∃ n : ℕ, (s.1 k) ∈ Submodule.torsionBySet R N' ↑(m ^ n) :=
        fun k ↦ Ideal.mem_powerTorsion_iff_mem_torsionBySet.mp
          (hpt' ▸ Submodule.mem_top : s.1 k ∈ m.powerTorsion N')
      choose n hn using hfin_tor
      refine Ideal.mem_powerTorsion_iff.mpr ⟨Finset.univ.sup n, fun a ha ↦ funext fun k ↦ ?_⟩
      exact (Submodule.mem_torsionBySet_iff _ _).mp
        (Submodule.torsionBySet_le_torsionBySet_pow (n k) (Finset.univ.sup n)
          (Finset.le_sup (Finset.mem_univ k)) m (hn k)) ⟨a, ha⟩
    obtain ⟨n, hn⟩ := Ideal.mem_powerTorsion_iff.mp hs_tor
    exact Ideal.mem_powerTorsion_iff.mpr ⟨n, fun a ha ↦ by
      have ha_s : a • s = 0 := Subtype.ext (hn a ha)
      rw [← q.map_smul, ha_s, q.map_zero]⟩
  exact finite_of_powerTorsion_of_finite_localizedModule hpt_E hfin_ext_loc

/-- **Melkersson's cofiniteness criterion**: over a Noetherian commutative ring `R`, any Artinian
`R`-module `M` with `Module.support R M ⊆ PrimeSpectrum.zeroLocus (I : Set R)` and finitely
generated `R ⧸ I →ₗ[R] M` is `I`-cofinite. -/
theorem isCofinite_of_isArtinian_of_finite_hom {R : Type u} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) {M : Type v} [AddCommGroup M] [Module R M] [IsArtinian R M]
    (hsupp : Module.support R M ⊆ PrimeSpectrum.zeroLocus (I : Set R))
    (hfin : Module.Finite R (R ⧸ I →ₗ[R] M)) : IsCofinite R I M := by
  obtain ⟨hsupp_fin, hsupp_max⟩ := support_finite_and_isMaximal_of_isArtinian (R := R) M
  let S : Finset (Ideal R) := hsupp_fin.toFinset.image PrimeSpectrum.asIdeal
  have hm_max : ∀ m ∈ S, m.IsMaximal := fun m hm ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    exact hsupp_max p (hsupp_fin.mem_toFinset.mp hp)
  have hpt : (⨅ m ∈ S, m).powerTorsion M = ⊤ := by
    rw [← support_subset_zeroLocus_iff_powerTorsion_eq_top]
    intro p hp
    rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
    have hp_mem : p.asIdeal ∈ S :=
      Finset.mem_image_of_mem PrimeSpectrum.asIdeal (hsupp_fin.mem_toFinset.mpr hp)
    exact iInf₂_le p.asIdeal hp_mem
  let e := module_equiv_pi_powerTorsion_of_finite_maximal hm_max hpt
  rw [isCofinite_iff_of_linearEquiv I e]
  have hpi : ∀ (T : Finset (Ideal R)), (∀ m ∈ T, m.IsMaximal) →
      (∀ m : T, IsCofinite R I (m.1.powerTorsion M)) →
      IsCofinite R I (Π m : T, m.1.powerTorsion M) := by
    intro T
    induction T using Finset.induction with
    | empty =>
      intro _ _
      exact isCofinite_of_subsingleton R I _
    | @insert a T ha ih =>
      intro hT_max hT_cof
      let equivProd : (Π m : (insert a T : Finset (Ideal R)), m.1.powerTorsion M) ≃ₗ[R]
          (a.powerTorsion M × Π m : T, m.1.powerTorsion M) :=
        { toFun := fun f ↦ (f ⟨a, Finset.mem_insert_self a T⟩,
            fun m ↦ f ⟨m.1, Finset.mem_insert_of_mem m.2⟩)
          invFun := fun p m ↦ if h : m.1 = a then ⟨p.1.1, by rw [h]; exact p.1.2⟩ else
            p.2 ⟨m.1, (Finset.mem_insert.mp m.2).resolve_left h⟩
          left_inv := fun f ↦ funext fun m ↦ by
            by_cases h : m.1 = a
            · simp only [h, ↓reduceDIte]
              exact Subtype.ext (congrArg (fun k ↦ (f k : M)) (Subtype.ext h.symm))
            · simp [h]
          right_inv := fun ⟨x, g⟩ ↦ Prod.ext (Subtype.ext (by simp)) (funext fun m ↦ by
            have hne : m.1 ≠ a := fun h ↦ ha (h ▸ m.2)
            simp [hne])
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      rw [isCofinite_iff_of_linearEquiv I equivProd, isCofinite_prod_iff]
      refine ⟨hT_cof ⟨a, Finset.mem_insert_self a T⟩,
        ih (fun m hm ↦ hT_max m (Finset.mem_insert_of_mem hm))
          fun m ↦ hT_cof ⟨m.1, Finset.mem_insert_of_mem m.2⟩⟩
  refine hpi S hm_max fun m ↦ ?_
  let N := m.1.powerTorsion M
  have _ : m.1.IsMaximal := hm_max m.1 m.2
  have _ : IsArtinian R N := inferInstance
  have hptN : m.1.powerTorsion N = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    obtain ⟨n, hn⟩ := Ideal.mem_powerTorsion_iff.mp x.2
    exact Ideal.mem_powerTorsion_iff.mpr ⟨n, fun a ha ↦ Subtype.ext (hn a ha)⟩
  have hsuppN : Module.support R N ⊆ PrimeSpectrum.zeroLocus (I : Set R) :=
    (Module.support_subset_of_injective N.subtype N.injective_subtype).trans hsupp
  have hfin_torM : Module.Finite R (Submodule.torsionBySet R M I) :=
    Module.Finite.equiv (I.quotientLinearMapEquivTorsionBySet M)
  have hfin_torN : Module.Finite R (Submodule.torsionBySet R N I) :=
    finite_torsionBySet_submodule I hfin_torM N
  have hfinHomN : Module.Finite R (R ⧸ I →ₗ[R] N) :=
    Module.Finite.equiv (I.quotientLinearMapEquivTorsionBySet N).symm
  exact isCofinite_of_isArtinian_of_powerTorsion_isMaximal I hptN hsuppN hfinHomN

end MelkerssonCriterion

section ZeroDimArtinian

universe u v

/-- Over a Noetherian local ring `R`, any `R`-module `M` with `Module.supportDim R M ≤ 0` has
support contained in `PrimeSpectrum.zeroLocus (maximalIdeal R : Set R)` (i.e., `{closedPoint R}`).
-/
theorem support_subset_zeroLocus_maximalIdeal_of_supportDim_le_zero {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] (M : Type v) [AddCommGroup M] [Module R M]
    (hdim : Module.supportDim R M ≤ 0) :
    Module.support R M ⊆ PrimeSpectrum.zeroLocus (maximalIdeal R : Set R) := by
  intro p hp
  rw [zeroLocus_maximalIdeal_eq_singleton, Set.mem_singleton_iff]
  obtain ⟨q, hq, hqp⟩ := Module.mem_support_iff_exists_associatedPrimes_le.mp hp
  have hq_supp : (⟨q, hq.isPrime⟩ : PrimeSpectrum R) ∈ Module.support R M := hq.mem_support
  have hqm : q ≤ maximalIdeal R := IsLocalRing.le_maximalIdeal hq.isPrime.ne_top
  have hm_supp : IsLocalRing.closedPoint R ∈ Module.support R M :=
    hq.zeroLocus_subset_support ((PrimeSpectrum.mem_zeroLocus _ _).mpr hqm)
  have hq_eq_m : (⟨q, hq.isPrime⟩ : PrimeSpectrum R) = IsLocalRing.closedPoint R := by
    by_contra hne
    have hlt : (⟨q, hq.isPrime⟩ : PrimeSpectrum R) < IsLocalRing.closedPoint R :=
      lt_of_le_of_ne hqm hne
    let s : LTSeries (Module.support R M) :=
      { length := 1
        toFun := ![⟨⟨q, hq.isPrime⟩, hq_supp⟩, ⟨IsLocalRing.closedPoint R, hm_supp⟩]
        step := fun i ↦ by fin_cases i; dsimp; exact Subtype.mk_lt_mk.mpr hlt }
    have h1 : (1 : WithBot ℕ∞) ≤ Module.supportDim R M := by
      have hs := le_iSup (fun t : LTSeries (Module.support R M) ↦ (t.length : WithBot ℕ∞)) s
      simpa [s, Module.supportDim, Order.krullDim] using hs
    exact not_le_of_gt (WithBot.coe_lt_coe.mpr (zero_lt_one' ℕ∞)) (h1.trans hdim)
  have hm_le_p : maximalIdeal R ≤ p.asIdeal := by
    have hqm_eq : q = maximalIdeal R := congrArg PrimeSpectrum.asIdeal hq_eq_m
    exact hqm_eq ▸ hqp
  exact PrimeSpectrum.ext ((maximalIdeal.isMaximal R).eq_of_le p.isPrime.ne_top hm_le_p).symm

/-- Over a Noetherian local ring `R`, any `(maximalIdeal R)`-power torsion module `N` whose
`(maximalIdeal R)`-socle `Submodule.torsionBySet R N (maximalIdeal R)` is finitely generated is
Artinian over `R`. -/
theorem isArtinian_of_powerTorsion_maximalIdeal_eq_top_of_finite_torsionBySet {R : Type u}
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {N : Type v} [AddCommGroup N] [Module R N]
    (hpt : (maximalIdeal R).powerTorsion N = ⊤)
    (hfin : Module.Finite R (Submodule.torsionBySet R N (maximalIdeal R))) :
    IsArtinian R N := by
  classical
  let S := Submodule.torsionBySet R N (maximalIdeal R)
  let κ := R ⧸ maximalIdeal R
  let _ : Field κ := Ideal.Quotient.field (maximalIdeal R)
  have htor : Module.IsTorsionBySet R S (maximalIdeal R) :=
    Submodule.torsionBySet_isTorsionBySet (R := R) (M := N) (maximalIdeal R)
  let _ : Module κ S := htor.module
  have : IsScalarTower R κ S := htor.isScalarTower
  have : Module.Finite κ S := Module.Finite.of_restrictScalars_finite R κ S
  let b := Module.Free.chooseBasis κ S
  have : Finite (Module.Free.ChooseBasisIndex κ S) := Module.Finite.finite_basis b
  let _ : Fintype (Module.Free.ChooseBasisIndex κ S) := Fintype.ofFinite _
  let n := Fintype.card (Module.Free.ChooseBasisIndex κ S)
  let eS : S ≃ₗ[R] (Fin n → ResidueField R) :=
    ((b.equivFun.trans (LinearEquiv.funCongrLeft κ κ (Fintype.equivFin _).symm)).restrictScalars
      R).trans (LinearEquiv.piCongrRight fun _ ↦
        TauCeti.quotientEquivResidueField (maximalIdeal.isMaximal R))
  obtain ⟨E, _, _, ι, hι⟩ := TauCeti.exists_isInjectiveEnvelope R (ResidueField R)
  have : Module.Injective R E := hι.moduleInjective
  have : Module.Injective R (Fin n → E) := inferInstance
  let embPi : (Fin n → ResidueField R) →ₗ[R] (Fin n → E) :=
    LinearMap.pi fun i ↦ ι ∘ₗ LinearMap.proj i
  have hembPi : Function.Injective embPi := fun u v huv ↦ funext fun i ↦
    hι.injective (congrFun huv i)
  obtain ⟨j, hj⟩ := Module.Injective.extension_property R (Fin n → E) S N S.subtype
    S.injective_subtype (embPi ∘ₗ eS.toLinearMap)
  have hmem_prim : ∀ x : N, x ∈ (maximalIdeal R).primaryComponent N := fun x ↦ by
    obtain ⟨k, hk⟩ := Ideal.mem_powerTorsion_iff_mem_torsionBySet.mp
      (hpt ▸ Submodule.mem_top : x ∈ (maximalIdeal R).powerTorsion N)
    exact ((maximalIdeal R).primaryComponent_mem N x).mpr ⟨k, hk⟩
  have hess : TauCeti.IsEssential (LinearMap.range S.subtype) := by
    rw [Submodule.range_subtype]
    exact IsLocalRing.isEssential_torsionBySet_maximalIdeal hmem_prim
  have hj_inj : Function.Injective j :=
    hess.injective_of_injective_comp (hj ▸ hembPi.comp eS.injective)
  have : IsArtinian R E := hι.isArtinian
  have : IsArtinian R (Fin n → E) := inferInstance
  exact isArtinian_of_injective j hj_inj

private lemma isArtinian_of_powerTorsion_eq_top_of_isMaximal {R : Type u} [CommRing R]
    [IsNoetherianRing R] {m : Ideal R} [hm : m.IsMaximal] {N : Type v} [AddCommGroup N]
    [Module R N] (hpt : m.powerTorsion N = ⊤)
    (hfin : Module.Finite R (Submodule.torsionBySet R N m)) : IsArtinian R N := by
  let Rₘ := Localization.AtPrime m
  let Nₘ := LocalizedModule m.primeCompl N
  have : IsLocalRing Rₘ := inferInstance
  have : IsNoetherianRing Rₘ := inferInstance
  have hbij := bijective_mkLinearMap_of_powerTorsion_eq_top hpt
  let e : N ≃ₗ[R] Nₘ := LinearEquiv.ofBijective (LocalizedModule.mkLinearMap m.primeCompl N) hbij
  have hm_map : m.map (algebraMap R Rₘ) = maximalIdeal Rₘ :=
    IsLocalization.AtPrime.map_eq_maximalIdeal m Rₘ
  have hptₘ : (maximalIdeal Rₘ).powerTorsion Nₘ = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    obtain ⟨x, rfl⟩ := hbij.2 y
    obtain ⟨n, hn⟩ := Ideal.mem_powerTorsion_iff_mem_torsionBySet.mp
      (hpt ▸ Submodule.mem_top : x ∈ m.powerTorsion N)
    refine Ideal.mem_powerTorsion_iff_mem_torsionBySet.mpr ⟨n, ?_⟩
    have hpow : maximalIdeal Rₘ ^ n = (m ^ n).map (algebraMap R Rₘ) := by
      rw [← hm_map, Ideal.map_pow]
    rw [hpow, ← Submodule.restrictScalars_mem (S := R),
      Submodule.torsionBySet_map_algebraMap_restrictScalars (m ^ n)]
    exact (Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨a, ha⟩ ↦ by
      rw [← map_smul, (Submodule.mem_torsionBySet_iff _ _).mp hn ⟨a, ha⟩, map_zero]
  let Tₘ := Submodule.torsionBySet Rₘ Nₘ (maximalIdeal Rₘ)
  have hT_eq : Tₘ.restrictScalars R = Submodule.torsionBySet R Nₘ m := by
    dsimp only [Tₘ]
    rw [← hm_map]
    exact Submodule.torsionBySet_map_algebraMap_restrictScalars m
  let eT : Submodule.torsionBySet R N m ≃ₗ[R] Tₘ :=
    { toFun := fun x ↦ ⟨e x.1, by
        rw [← Submodule.restrictScalars_mem (S := R), hT_eq]
        exact (Submodule.mem_torsionBySet_iff _ _).mpr fun a ↦ by
          rw [← e.map_smul, (Submodule.mem_torsionBySet_iff _ _).mp x.2 a, map_zero]⟩
      invFun := fun y ↦ ⟨e.symm y.1, (Submodule.mem_torsionBySet_iff _ _).mpr fun a ↦ by
        have hy : y.1 ∈ Submodule.torsionBySet R Nₘ m := by
          rw [← hT_eq, Submodule.restrictScalars_mem]
          exact y.2
        have hya := (Submodule.mem_torsionBySet_iff _ _).mp hy a
        rw [← e.symm.map_smul, hya, map_zero]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_add' := fun _ _ ↦ Subtype.ext (e.map_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (e.map_smul _ _) }
  have : Module.Finite R Tₘ := Module.Finite.equiv eT
  have hfinₘ : Module.Finite Rₘ Tₘ := Module.Finite.of_restrictScalars_finite R Rₘ Tₘ
  have hArtₘ : IsArtinian Rₘ Nₘ :=
    isArtinian_of_powerTorsion_maximalIdeal_eq_top_of_finite_torsionBySet hptₘ hfinₘ
  have hArt_R : IsArtinian R Nₘ := by
    let F : Submodule R Nₘ → Submodule Rₘ Nₘ := fun U ↦
      { carrier := U
        add_mem' := U.add_mem
        zero_mem' := U.zero_mem
        smul_mem' := fun r y hy ↦ by
          induction r using Localization.induction_on with | H r =>
          rcases r with ⟨a, s⟩
          obtain ⟨x, rfl⟩ := hbij.2 y
          obtain ⟨n, hn⟩ := Ideal.mem_powerTorsion_iff.mp (hpt ▸ Submodule.mem_top : x ∈ _)
          obtain ⟨b, i, hi, hbi⟩ := Ideal.IsMaximal.exists_inv_pow m s.2 n
          have heq : Localization.mk a s • e x = (a * b) • e x := by
            apply (IsLocalization.map_units Rₘ s).smul_left_cancel.mp
            have hmul_loc : (algebraMap R Rₘ ↑s) * Localization.mk a s = algebraMap R Rₘ a := by
              rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
                ← Localization.mk_one_eq_algebraMap, Localization.mk_eq_mk_iff,
                Localization.r_iff_exists]
              exact ⟨1, by simp only [Submonoid.coe_one, Submonoid.coe_mul]; ring⟩
            rw [← mul_smul, hmul_loc, algebraMap_smul, algebraMap_smul,
              ← e.map_smul, ← e.map_smul, ← e.map_smul]
            congr 1
            calc a • x
                = (a * (b * (s : R) + i)) • x := by rw [hbi, mul_one]
              _ = ((s : R) * (a * b) + a * i) • x := by
                  rw [show a * (b * (s : R) + i) = (s : R) * (a * b) + a * i by ring]
              _ = (s : R) • (a * b) • x + a • i • x := by rw [add_smul, smul_smul, smul_smul]
              _ = (s : R) • (a * b) • x := by rw [hn i hi, smul_zero, add_zero]
          change Localization.mk a s • e x ∈ U
          rw [heq]
          exact U.smul_mem (a * b) hy }
    rw [← set_has_minimal_iff_artinian]
    intro A hA
    obtain ⟨M', hM', hmin⟩ := IsArtinian.set_has_minimal (F '' A) (hA.image F)
    obtain ⟨U, hU, rfl⟩ := hM'
    exact ⟨U, hU, fun V hV hVU ↦ hmin (F V) ⟨V, hV, rfl⟩ (SetLike.coe_ssubset_coe.mp hVU)⟩
  exact (e.isArtinian_iff).mpr hArt_R

/-- **Melkersson's theorem in dimension zero (`[Me2, Lemma 2.1]`)**: over any Noetherian
commutative ring `R`, every `I`-cofinite module `M` with `Module.supportDim R M ≤ 0` is Artinian
over `R`. -/
theorem isArtinian_of_isCofinite_of_supportDim_le_zero {R : Type u} [CommRing R]
    [IsNoetherianRing R] {I : Ideal R} {M : Type v} [AddCommGroup M] [Module R M]
    (hM : IsCofinite R I M) (hdim : Module.supportDim R M ≤ 0) : IsArtinian R M := by
  classical
  have hsupp_max : ∀ p ∈ Module.support R M, p.asIdeal.IsMaximal := by
    intro p hp
    by_contra hnot
    obtain ⟨m, hm_max, hpm⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
    have hm_supp : (⟨m, hm_max.isPrime⟩ : PrimeSpectrum R) ∈ Module.support R M :=
      Module.mem_support_mono hpm hp
    have hlt : p < ⟨m, hm_max.isPrime⟩ := lt_of_le_of_ne hpm fun h ↦ hnot (h ▸ hm_max)
    let s : LTSeries (Module.support R M) :=
      { length := 1
        toFun := ![⟨p, hp⟩, ⟨⟨m, hm_max.isPrime⟩, hm_supp⟩]
        step := fun i ↦ by fin_cases i; dsimp; exact Subtype.mk_lt_mk.mpr hlt }
    have h1 : (1 : WithBot ℕ∞) ≤ Module.supportDim R M := by
      have hs := le_iSup (fun t : LTSeries (Module.support R M) ↦ (t.length : WithBot ℕ∞)) s
      simpa [s, Module.supportDim, Order.krullDim] using hs
    exact not_le_of_gt (WithBot.coe_lt_coe.mpr (zero_lt_one' ℕ∞)) (h1.trans hdim)
  have hsupp_sub_ass : Module.support R M ⊆
      (fun p : {p : Ideal R // p ∈ associatedPrimes R M} ↦
        (⟨p.1, p.2.isPrime⟩ : PrimeSpectrum R)) '' Set.univ := by
    intro p hp
    obtain ⟨q, hq, hqp⟩ := Module.mem_support_iff_exists_associatedPrimes_le.mp hp
    have hq_max : q.IsMaximal := hsupp_max ⟨q, hq.isPrime⟩ hq.mem_support
    have hq_eq : q = p.asIdeal := hq_max.eq_of_le p.isPrime.ne_top hqp
    refine ⟨⟨q, hq⟩, Set.mem_univ _, ?_⟩
    exact PrimeSpectrum.ext hq_eq
  have hsupp_fin : (Module.support R M).Finite := by
    have : Finite {p : Ideal R // p ∈ associatedPrimes R M} := hM.associatedPrimes_finite
    exact (Set.finite_range _).subset fun p hp ↦ by
      obtain ⟨q, _, hq⟩ := hsupp_sub_ass hp
      exact ⟨q, hq⟩
  let S : Finset (Ideal R) := hsupp_fin.toFinset.image PrimeSpectrum.asIdeal
  have hm_max : ∀ m ∈ S, m.IsMaximal := fun m hm ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    exact hsupp_max p (hsupp_fin.mem_toFinset.mp hp)
  have hpt : (⨅ m ∈ S, m).powerTorsion M = ⊤ := by
    rw [← support_subset_zeroLocus_iff_powerTorsion_eq_top]
    intro p hp
    rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
    have hp_mem : p.asIdeal ∈ S :=
      Finset.mem_image_of_mem PrimeSpectrum.asIdeal (hsupp_fin.mem_toFinset.mpr hp)
    exact iInf₂_le p.asIdeal hp_mem
  let e := module_equiv_pi_powerTorsion_of_finite_maximal hm_max hpt
  have hArt_comp : ∀ m : S, IsArtinian R (m.1.powerTorsion M) := fun m ↦ by
    let N := m.1.powerTorsion M
    have _ : m.1.IsMaximal := hm_max m.1 m.2
    have hptN : m.1.powerTorsion N = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro x
      obtain ⟨n, hn⟩ := Ideal.mem_powerTorsion_iff.mp x.2
      exact Ideal.mem_powerTorsion_iff.mpr ⟨n, fun a ha ↦ Subtype.ext (hn a ha)⟩
    have hfinNI : Module.Finite R (Submodule.torsionBySet R N I) :=
      finite_torsionBySet_submodule I hM.finite_torsionBySet N
    by_cases hI_le : I ≤ m.1
    · have hle : Submodule.torsionBySet R N m.1 ≤ Submodule.torsionBySet R N I :=
        Submodule.torsionBySet_le_torsionBySet_of_subset hI_le
      have : IsNoetherian R (Submodule.torsionBySet R N I) := inferInstance
      have : IsNoetherian R (Submodule.torsionBySet R N m.1) :=
        isNoetherian_of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
      have hfinNm : Module.Finite R (Submodule.torsionBySet R N m.1) :=
        Module.finite_def.mpr (IsNoetherian.noetherian ⊤)
      exact isArtinian_of_powerTorsion_eq_top_of_isMaximal hptN hfinNm
    · have hemp : Module.support R N = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro p hpN
        have hp_supp : p ∈ Module.support R M :=
          Module.support_subset_of_injective N.subtype N.injective_subtype hpN
        have hm_supp_N : m.1.powerTorsion N = ⊤ := hptN
        have hpm_le : m.1 ≤ p.asIdeal := by
          have hs := (support_subset_zeroLocus_iff_powerTorsion_eq_top m.1 N).mpr hm_supp_N hpN
          simpa [PrimeSpectrum.mem_zeroLocus] using hs
        have hp_eq : m.1 = p.asIdeal := (hm_max m.1 m.2).eq_of_le p.isPrime.ne_top hpm_le
        have hI_le_p : I ≤ p.asIdeal := by
          simpa [PrimeSpectrum.mem_zeroLocus] using hM.support_subset hp_supp
        exact hI_le (hp_eq ▸ hI_le_p)
      have : Subsingleton N := Module.support_eq_empty_iff.mp hemp
      infer_instance
  have : IsArtinian R (Π m : S, m.1.powerTorsion M) := inferInstance
  exact (e.isArtinian_iff).mpr this

end ZeroDimArtinian

section BahmanpourZeroDim

universe u v

/-- Over a complete Noetherian local ring `R`, for any Artinian `I`-cofinite module `M`, the
maximal ideal of `R` is contained in `(I ⊔ Module.annihilator R M).radical`. -/
theorem maximalIdeal_le_radical_sup_annihilator_of_isArtinian {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] {I : Ideal R}
    {M : Type v} [AddCommGroup M] [Module R M] (hM : IsCofinite R I M) [IsArtinian R M] :
    maximalIdeal R ≤ (I ⊔ Module.annihilator R M).radical := by
  obtain ⟨E, _, _, ι, hι⟩ := TauCeti.exists_isInjectiveEnvelope R (ResidueField R)
  have : Module.Injective R E := hι.moduleInjective
  have hD_fin : Module.Finite R (M →ₗ[R] E) := hι.finite_linearMap_iff_isArtinian.mpr ‹_›
  have hAnn_eq : Module.annihilator R (M →ₗ[R] E) = Module.annihilator R M := by
    apply le_antisymm
    · intro r hr
      rw [Module.mem_annihilator] at hr ⊢
      intro m
      refine (TauCeti.injective_applyₗ_of_injective hι.injective) ?_
      rw [map_zero]
      ext φ
      change φ (r • m) = 0
      rw [LinearMap.map_smul, ← LinearMap.smul_apply, hr φ, LinearMap.zero_apply]
    · intro r hr
      rw [Module.mem_annihilator] at hr ⊢
      intro φ
      ext m
      change r • φ m = 0
      rw [← φ.map_smul, hr m, φ.map_zero]
  let T := Submodule.torsionBySet R M I
  have _ : Module.Finite R T := hM.finite_torsionBySet
  have hTDual_art : IsArtinian R (T →ₗ[R] E) := hι.isArtinian_linearMap_of_finite T
  have hTDual_supp : Module.support R (T →ₗ[R] E) ⊆
      PrimeSpectrum.zeroLocus (maximalIdeal R : Set R) :=
    support_subset_zeroLocus_maximalIdeal_of_forall_mem_primaryComponent
      IsArtinian.mem_primaryComponent_maximalIdeal
  let eQuot : ((M →ₗ[R] E) ⧸ (I • (⊤ : Submodule R (M →ₗ[R] E)))) ≃ₗ[R] (T →ₗ[R] E) :=
    Submodule.quotientSmulTopEquivTorsionBySetDual (IsNoetherian.noetherian I)
  have hV_sub : PrimeSpectrum.zeroLocus ((I ⊔ Module.annihilator R M : Ideal R) : Set R) ⊆
      PrimeSpectrum.zeroLocus (maximalIdeal R : Set R) := by
    rw [PrimeSpectrum.zeroLocus_sup, Set.inter_comm, ← hAnn_eq, ← Module.support_eq_zeroLocus,
      ← Module.support_quotient, eQuot.support_eq]
    exact hTDual_supp
  exact (PrimeSpectrum.zeroLocus_subset_zeroLocus_iff _ _).mp hV_sub

/-- **Bahmanpour's zero-dimensional annihilator identity**: over a complete Noetherian local ring
`R`, if `M` is a nontrivial Artinian `I`-cofinite `R`-module, then
`ringKrullDim (R ⧸ (I ⊔ Module.annihilator R M)) = 0`. -/
theorem ringKrullDim_quotient_sup_annihilator_eq_zero_of_isArtinian {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] {I : Ideal R}
    {M : Type v} [AddCommGroup M] [Module R M] (hM : IsCofinite R I M) [IsArtinian R M]
    [Nontrivial M] :
    ringKrullDim (R ⧸ (I ⊔ Module.annihilator R M)) = 0 := by
  have hm_supp : IsLocalRing.closedPoint R ∈ Module.support R M :=
    IsLocalRing.closedPoint_mem_support R M
  have hI_le : I ≤ maximalIdeal R :=
    (PrimeSpectrum.mem_zeroLocus _ _).mp (hM.support_subset hm_supp)
  have hAnn_le : Module.annihilator R M ≤ maximalIdeal R :=
    Module.annihilator_le_of_mem_support hm_supp
  have hm_mem : IsLocalRing.closedPoint R ∈
      PrimeSpectrum.zeroLocus ((I ⊔ Module.annihilator R M : Ideal R) : Set R) := by
    rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
    exact sup_le hI_le hAnn_le
  have hrad_le := maximalIdeal_le_radical_sup_annihilator_of_isArtinian hM
  have hV_eq : PrimeSpectrum.zeroLocus ((I ⊔ Module.annihilator R M : Ideal R) : Set R) =
      {IsLocalRing.closedPoint R} := by
    apply le_antisymm
    · rw [← zeroLocus_maximalIdeal_eq_singleton]
      exact (PrimeSpectrum.zeroLocus_subset_zeroLocus_iff _ _).mpr hrad_le
    · exact Set.singleton_subset_iff.mpr hm_mem
  rw [ringKrullDim_quotient, hV_eq]
  have : Nonempty ({IsLocalRing.closedPoint R} : Set (PrimeSpectrum R)) :=
    ⟨⟨IsLocalRing.closedPoint R, rfl⟩⟩
  have : Subsingleton ({IsLocalRing.closedPoint R} : Set (PrimeSpectrum R)) := by
    refine ⟨fun a b ↦ Subtype.ext ?_⟩
    rw [Set.mem_singleton_iff.mp a.2, Set.mem_singleton_iff.mp b.2]
  exact Order.krullDim_eq_zero

/-- Subsingleton companion to `ringKrullDim_quotient_sup_annihilator_eq_zero_of_isArtinian`: when
`M` is subsingleton, `ringKrullDim (R ⧸ (I ⊔ Module.annihilator R M)) = ⊥ = Module.supportDim R M`.
-/
theorem ringKrullDim_quotient_sup_annihilator_eq_bot_of_subsingleton {R : Type u} [CommRing R]
    (I : Ideal R) (M : Type v) [AddCommGroup M] [Module R M] [Subsingleton M] :
    ringKrullDim (R ⧸ (I ⊔ Module.annihilator R M)) = ⊥ ∧
      ringKrullDim (R ⧸ (I ⊔ Module.annihilator R M)) = Module.supportDim R M := by
  have hAnn : Module.annihilator R M = ⊤ := by
    rw [← Submodule.annihilator_top, Submodule.annihilator_eq_top_iff]
    exact Subsingleton.elim _ _
  have : Subsingleton (R ⧸ (I ⊔ Module.annihilator R M)) := by
    rw [hAnn, sup_top_eq]
    exact Submodule.Quotient.subsingleton_iff.mpr rfl
  have hbot : ringKrullDim (R ⧸ (I ⊔ Module.annihilator R M)) = ⊥ :=
    ringKrullDim_eq_bot_of_subsingleton
  exact ⟨hbot, hbot.trans (Module.supportDim_eq_bot_of_subsingleton R M).symm⟩

/-- **Melkersson (`[Me1]`, `arXiv:2307.14513` L185)**: over a complete Noetherian local ring
`(R, 𝔪)`, if `M` is `I`-cofinite with `Module.supportDim R M ≤ 0`, then `M` is Artinian and for
every attached prime `p ∈ Module.attachedPrimes R M`,
`ringKrullDim (R ⧸ (I ⊔ p)) = 0`. -/
theorem ringKrullDim_quotient_sup_attachedPrime_eq_zero {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    {I : Ideal R} {M : Type v} [AddCommGroup M] [Module R M]
    (hM : IsCofinite R I M) (hdim : Module.supportDim R M ≤ 0)
    {p : Ideal R} (hp : p ∈ Module.attachedPrimes R M) :
    ringKrullDim (R ⧸ (I ⊔ p)) = 0 := by
  have : IsArtinian R M := isArtinian_of_isCofinite_of_supportDim_le_zero hM hdim
  obtain ⟨hp_prime, N, rfl⟩ := Module.isAttachedPrime_def.mp (Module.mem_attachedPrimes_iff.mp hp)
  have : IsArtinian R N := inferInstance
  have hsuppN : Module.support R N ⊆ PrimeSpectrum.zeroLocus (I : Set R) :=
    (Module.support_subset_of_injective N.subtype N.injective_subtype).trans hM.support_subset
  have _ : Module.Finite R (Submodule.torsionBySet R N I) :=
    finite_torsionBySet_submodule I hM.finite_torsionBySet N
  have hfinHomN : Module.Finite R (R ⧸ I →ₗ[R] N) :=
    Module.Finite.equiv (I.quotientLinearMapEquivTorsionBySet N).symm
  have hCofN : IsCofinite R I N :=
    isCofinite_of_isArtinian_of_finite_hom I hsuppN hfinHomN
  have hCofQ : IsCofinite R I (M ⧸ N) := hM.quotient_of_isCofinite hCofN
  have : IsArtinian R (M ⧸ N) := inferInstance
  have : Nontrivial (M ⧸ N) :=
    not_subsingleton_iff_nontrivial.mp (Module.annihilator_eq_top_iff.not.mp hp_prime.ne_top)
  exact ringKrullDim_quotient_sup_annihilator_eq_zero_of_isArtinian hCofQ

end BahmanpourZeroDim

section LocalTorsionAndAbelianClosure

universe u v w

/-- **Bahmanpour's local-torsion persistence**: over a Noetherian local ring `R`, if `M` is
`I`-cofinite, then `(maximalIdeal R).powerTorsion M` is both Artinian and `I`-cofinite over `R`. -/
theorem isArtinian_and_isCofinite_powerTorsion_maximalIdeal {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] {I : Ideal R} {M : Type v} [AddCommGroup M]
    [Module R M] (hM : IsCofinite R I M) :
    IsArtinian R ((maximalIdeal R).powerTorsion M) ∧
      IsCofinite R I ((maximalIdeal R).powerTorsion M) := by
  let G := (maximalIdeal R).powerTorsion M
  by_cases hI : I = ⊤
  · subst hI
    have hemp : Module.support R M = ∅ := Set.eq_empty_of_subset hM.support_subset
      (PrimeSpectrum.zeroLocus_empty_iff_eq_top.mpr rfl)
    have : Subsingleton M := Module.support_eq_empty_iff.mp hemp
    have : Subsingleton G := inferInstance
    exact ⟨inferInstance, isCofinite_of_subsingleton R ⊤ G⟩
  · have hptG : (maximalIdeal R).powerTorsion G = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro x
      obtain ⟨n, hn⟩ := Ideal.mem_powerTorsion_iff.mp x.2
      exact Ideal.mem_powerTorsion_iff.mpr ⟨n, fun a ha ↦ Subtype.ext (hn a ha)⟩
    have hsuppG : Module.support R G ⊆ PrimeSpectrum.zeroLocus (I : Set R) :=
      (Module.support_subset_of_injective G.subtype G.injective_subtype).trans hM.support_subset
    have hfinGI : Module.Finite R (Submodule.torsionBySet R G I) :=
      finite_torsionBySet_submodule I hM.finite_torsionBySet G
    have hle : Submodule.torsionBySet R G (maximalIdeal R) ≤ Submodule.torsionBySet R G I :=
      Submodule.torsionBySet_le_torsionBySet_of_subset (IsLocalRing.le_maximalIdeal hI)
    have : IsNoetherian R (Submodule.torsionBySet R G I) := inferInstance
    have : IsNoetherian R (Submodule.torsionBySet R G (maximalIdeal R)) :=
      isNoetherian_of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    have hfinGm : Module.Finite R (Submodule.torsionBySet R G (maximalIdeal R)) :=
      Module.finite_def.mpr (IsNoetherian.noetherian ⊤)
    have hArtG : IsArtinian R G :=
      isArtinian_of_powerTorsion_maximalIdeal_eq_top_of_finite_torsionBySet hptG hfinGm
    have hfinHom : Module.Finite R (R ⧸ I →ₗ[R] G) :=
      Module.Finite.equiv (I.quotientLinearMapEquivTorsionBySet G).symm
    exact ⟨hArtG, isCofinite_of_isArtinian_of_finite_hom I hsuppG hfinHom⟩

/-- Zeroth local cohomology corollary: over a Noetherian local ring `R`, if `M : ModuleCat.{u} R`
is `I`-cofinite, then `(localCohomology (maximalIdeal R) 0).obj M` is both Artinian and
`I`-cofinite over `R`. -/
theorem isArtinian_and_isCofinite_localCohomology_zero_maximalIdeal {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] {I : Ideal R} (M : ModuleCat.{u} R)
    (hM : IsCofinite R I M) :
    IsArtinian R ((localCohomology (maximalIdeal R) 0).obj M) ∧
      IsCofinite R I ((localCohomology (maximalIdeal R) 0).obj M) := by
  obtain ⟨hArt, hCof⟩ := isArtinian_and_isCofinite_powerTorsion_maximalIdeal hM
  let e := localCohomology.zeroObjLinearEquiv (maximalIdeal R) M
  exact ⟨isArtinian_of_injective e.toLinearMap e.injective,
    (isCofinite_iff_of_linearEquiv I e).mpr hCof⟩

/-- Over a Noetherian commutative ring `R`, for any `R`-linear map `f : M →ₗ[R] N` between
`I`-cofinite modules of support dimension `≤ 0`, both `LinearMap.ker f` and `N ⧸ LinearMap.range f`
are Artinian over `R`. -/
theorem isArtinian_ker_coker_of_supportDim_le_zero {R : Type u} [CommRing R] [IsNoetherianRing R]
    {I : Ideal R} {M : Type v} [AddCommGroup M] [Module R M] {N : Type w}
    [AddCommGroup N] [Module R N] (hM : IsCofinite R I M) (hN : IsCofinite R I N)
    (hdimM : Module.supportDim R M ≤ 0) (hdimN : Module.supportDim R N ≤ 0) (f : M →ₗ[R] N) :
    IsArtinian R (LinearMap.ker f) ∧ IsArtinian R (N ⧸ LinearMap.range f) := by
  have : IsArtinian R M := isArtinian_of_isCofinite_of_supportDim_le_zero hM hdimM
  have : IsArtinian R N := isArtinian_of_isCofinite_of_supportDim_le_zero hN hdimN
  exact ⟨inferInstance, inferInstance⟩

/-- **Bahmanpour–Naghipour–Sedghi theorem in dimension zero**: over a Noetherian commutative ring
`R`, for any `R`-linear map `f : M →ₗ[R] N` between `I`-cofinite modules with
`Module.supportDim R M ≤ 0` and `Module.supportDim R N ≤ 0`, both `LinearMap.ker f` and
`N ⧸ LinearMap.range f` are `I`-cofinite. -/
theorem isCofinite_ker_coker_of_supportDim_le_zero {R : Type u} [CommRing R] [IsNoetherianRing R]
    {I : Ideal R} {M : Type v} [AddCommGroup M] [Module R M] {N : Type w}
    [AddCommGroup N] [Module R N] (hM : IsCofinite R I M) (hN : IsCofinite R I N)
    (hdimM : Module.supportDim R M ≤ 0) (hdimN : Module.supportDim R N ≤ 0) (f : M →ₗ[R] N) :
    IsCofinite R I (LinearMap.ker f) ∧ IsCofinite R I (N ⧸ LinearMap.range f) := by
  have ⟨hArtK, _⟩ := isArtinian_ker_coker_of_supportDim_le_zero hM hN hdimM hdimN f
  have hsuppK : Module.support R (LinearMap.ker f) ⊆ PrimeSpectrum.zeroLocus (I : Set R) :=
    (Module.support_subset_of_injective (LinearMap.ker f).subtype
      (LinearMap.ker f).injective_subtype).trans hM.support_subset
  have _ : Module.Finite R (Submodule.torsionBySet R (LinearMap.ker f) I) :=
    finite_torsionBySet_submodule I hM.finite_torsionBySet (LinearMap.ker f)
  have hfinHomK : Module.Finite R (R ⧸ I →ₗ[R] LinearMap.ker f) :=
    Module.Finite.equiv (I.quotientLinearMapEquivTorsionBySet (LinearMap.ker f)).symm
  have hCofK : IsCofinite R I (LinearMap.ker f) :=
    isCofinite_of_isArtinian_of_finite_hom I hsuppK hfinHomK
  have hexKR : Function.Exact (LinearMap.ker f).subtype f.rangeRestrict := fun x ↦ by
    simp [Subtype.ext_iff, LinearMap.mem_ker, eq_comm]
  have hCofR : IsCofinite R I (LinearMap.range f) :=
    isCofinite_third_of_shortExact I (LinearMap.ker f).injective_subtype
      f.surjective_rangeRestrict hexKR hCofK hM
  have hCofC : IsCofinite R I (N ⧸ LinearMap.range f) :=
    isCofinite_third_of_shortExact I (LinearMap.range f).injective_subtype
      (LinearMap.range f).mkQ_surjective (LinearMap.exact_subtype_mkQ (LinearMap.range f))
      hCofR hN
  exact ⟨hCofK, hCofC⟩

private lemma withBot_enat_le_zero_of_lt_one {d : WithBot ℕ∞} (hd : d < 1) : d ≤ 0 := by
  cases d with
  | bot => exact bot_le
  | coe a =>
    cases a with
    | top => exact absurd hd (by decide)
    | coe n =>
      have hn : n < 1 := ENat.natCast_lt_natCast.mp (WithBot.coe_lt_coe.mp hd)
      exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (Nat.le_of_lt_succ hn))

/-- **`[BNS, Theorem 2.7]` (`arXiv:2307.14513` L169, L195)**: over any Noetherian commutative ring
`R`, the category of `I`-cofinite `R`-modules of dimension `< 1` is Abelian; for any `R`-linear
map `f : M →ₗ[R] N` between `I`-cofinite modules with `Module.supportDim R M < 1` and
`Module.supportDim R N < 1`, both `LinearMap.ker f` and `N ⧸ LinearMap.range f` are
`I`-cofinite. -/
theorem isCofinite_ker_coker_of_supportDim_lt_one {R : Type u} [CommRing R] [IsNoetherianRing R]
    {I : Ideal R} {M : Type v} [AddCommGroup M] [Module R M] {N : Type w}
    [AddCommGroup N] [Module R N] (hM : IsCofinite R I M) (hN : IsCofinite R I N)
    (hdimM : Module.supportDim R M < 1) (hdimN : Module.supportDim R N < 1) (f : M →ₗ[R] N) :
    IsCofinite R I (LinearMap.ker f) ∧ IsCofinite R I (N ⧸ LinearMap.range f) :=
  isCofinite_ker_coker_of_supportDim_le_zero hM hN
    (withBot_enat_le_zero_of_lt_one hdimM) (withBot_enat_le_zero_of_lt_one hdimN) f

end LocalTorsionAndAbelianClosure

section MotivatingExamples

universe u v

/-- **Injective hull counterexample**: for a Noetherian local ring `R` with `0 < ringKrullDim R`
and injective hull `ι : ResidueField R →ₗ[R] E`, `E` is `(maximalIdeal R)`-cofinite and faithful
(`Module.annihilator R E = ⊥`) with `Module.supportDim R E = 0`, so
`Module.supportDim R E < ringKrullDim (R ⧸ Module.annihilator R E)`. -/
theorem injectiveHull_residueField_isCofinite_and_dim_lt {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (hdim : 0 < ringKrullDim R) {E : Type v} [AddCommGroup E] [Module R E]
    [Small.{v} R] {ι : ResidueField R →ₗ[R] E} (hι : TauCeti.IsInjectiveEnvelope ι) :
    IsCofinite R (maximalIdeal R) E ∧
      Module.annihilator R E = ⊥ ∧
      Module.supportDim R E = 0 ∧
      Module.supportDim R E < ringKrullDim (R ⧸ Module.annihilator R E) := by
  have : IsArtinian R E := hι.isArtinian
  have hsupp_sub : Module.support R E ⊆ PrimeSpectrum.zeroLocus (maximalIdeal R : Set R) :=
    support_subset_zeroLocus_maximalIdeal_of_forall_mem_primaryComponent hι.mem_primaryComponent
  have hntE : Nontrivial E := by
    refine ⟨ι 1, 0, fun h ↦ one_ne_zero (hι.injective (h.trans (map_zero ι).symm))⟩
  have hm_mem : IsLocalRing.closedPoint R ∈ Module.support R E :=
    IsLocalRing.closedPoint_mem_support R E
  have hsupp_eq : Module.support R E = {IsLocalRing.closedPoint R} := by
    apply le_antisymm
    · rwa [← zeroLocus_maximalIdeal_eq_singleton]
    · exact Set.singleton_subset_iff.mpr hm_mem
  have hdimE : Module.supportDim R E = 0 := by
    rw [Module.supportDim, hsupp_eq]
    have : Nonempty ({IsLocalRing.closedPoint R} : Set (PrimeSpectrum R)) :=
      ⟨⟨IsLocalRing.closedPoint R, rfl⟩⟩
    have : Subsingleton ({IsLocalRing.closedPoint R} : Set (PrimeSpectrum R)) := by
      refine ⟨fun a b ↦ Subtype.ext ?_⟩
      rw [Set.mem_singleton_iff.mp a.2, Set.mem_singleton_iff.mp b.2]
    exact Order.krullDim_eq_zero
  let eK : (R ⧸ maximalIdeal R) ≃ₗ[R] ResidueField R :=
    TauCeti.quotientEquivResidueField (maximalIdeal.isMaximal R)
  let eHom : (R ⧸ maximalIdeal R →ₗ[R] E) ≃ₗ[R] ResidueField R :=
    (eK.arrowCongr (LinearEquiv.refl R E)).trans
      (TauCeti.residueFieldLinearMapEquiv hι.injective hι.isEssential_range).symm
  have hfin_k : Module.Finite R (ResidueField R) :=
    Module.Finite.equiv eK
  have hfin_hom : Module.Finite R (R ⧸ maximalIdeal R →ₗ[R] E) :=
    Module.Finite.equiv eHom.symm
  have hCofE : IsCofinite R (maximalIdeal R) E :=
    isCofinite_of_isArtinian_of_finite_hom (maximalIdeal R) hsupp_sub hfin_hom
  have hAnnE : Module.annihilator R E = ⊥ := by
    rw [eq_bot_iff]
    intro r hr
    rw [Submodule.mem_bot]
    have hEnd : hι.adicCompletionEquivEnd (AdicCompletion.of (maximalIdeal R) R r) = 0 := by
      ext x
      rw [hι.adicCompletionEquivEnd_of r x]
      exact (Module.mem_annihilator.mp hr) x
    have hof : AdicCompletion.of (maximalIdeal R) R r = 0 :=
      hι.adicCompletionEquivEnd.injective (hEnd.trans (map_zero _).symm)
    have : IsHausdorff (maximalIdeal R) R :=
      IsHausdorff.of_isLocalRing (maximalIdeal R) R (maximalIdeal.isMaximal R).ne_top
    exact (AdicCompletion.of_injective (maximalIdeal R) R) (hof.trans (map_zero _).symm)
  have hquot_dim : ringKrullDim (R ⧸ Module.annihilator R E) = ringKrullDim R := by
    rw [hAnnE]
    exact RingEquiv.ringKrullDim (RingEquiv.quotientBot R)
  refine ⟨hCofE, hAnnE, hdimE, ?_⟩
  rw [hdimE, hquot_dim]
  exact hdim

/-- **Existence form of the injective hull counterexample (`arXiv:2307.14513` L184)**: for any
Noetherian local ring `R` with `0 < ringKrullDim R`, there exists an injective envelope
`ι : ResidueField R →ₗ[R] E` (`E : Type u`) such that `E` is `(maximalIdeal R)`-cofinite
and faithful (`Module.annihilator R E = ⊥`), with `Module.supportDim R E = 0` and
`Module.supportDim R E < ringKrullDim (R ⧸ Module.annihilator R E)`. -/
theorem exists_injectiveHull_residueField_isCofinite_and_dim_lt {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] (hdim : 0 < ringKrullDim R) :
    ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module R E) (ι : ResidueField R →ₗ[R] E),
      TauCeti.IsInjectiveEnvelope ι ∧
        IsCofinite R (maximalIdeal R) E ∧
        Module.annihilator R E = ⊥ ∧
        Module.supportDim R E = 0 ∧
        Module.supportDim R E < ringKrullDim (R ⧸ Module.annihilator R E) := by
  obtain ⟨E, _, _, ι, hι⟩ := TauCeti.exists_isInjectiveEnvelope R (ResidueField R)
  exact ⟨E, inferInstance, inferInstance, ι, hι,
    injectiveHull_residueField_isCofinite_and_dim_lt hdim hι⟩

/-- **Concrete witness for the injective hull counterexample**: over the 1-dimensional Noetherian
local ring `PowerSeries ℚ`, there exists an injective envelope
`ι : ResidueField (PowerSeries ℚ) →ₗ[PowerSeries ℚ] E` that is `maximalIdeal`-cofinite, faithful,
and satisfies `Module.supportDim (PowerSeries ℚ) E = 0 < 1 = ringKrullDim (PowerSeries ℚ)`. -/
theorem injectiveHull_residueField_witness :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module (PowerSeries ℚ) E)
      (ι : ResidueField (PowerSeries ℚ) →ₗ[PowerSeries ℚ] E),
      TauCeti.IsInjectiveEnvelope ι ∧
        IsCofinite (PowerSeries ℚ) (maximalIdeal (PowerSeries ℚ)) E ∧
        Module.annihilator (PowerSeries ℚ) E = ⊥ ∧
        Module.supportDim (PowerSeries ℚ) E = 0 ∧
        Module.supportDim (PowerSeries ℚ) E <
          ringKrullDim (PowerSeries ℚ ⧸ Module.annihilator (PowerSeries ℚ) E) := by
  let _ : IsRegularLocalRing (PowerSeries ℚ) := PowerSeries.isRegularLocalRing_field ℚ
  have hdim : 0 < ringKrullDim (PowerSeries ℚ) := by
    rw [PowerSeries.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
    exact WithBot.coe_lt_coe.mpr (zero_lt_one' ℕ∞)
  exact exists_injectiveHull_residueField_isCofinite_and_dim_lt hdim

/-- **Zero-ideal motivating example**: over a Noetherian ring `R`, every finitely generated
`R`-module `M` is `⊥`-cofinite and satisfies
`ringKrullDim (R ⧸ (⊥ ⊔ Module.annihilator R M)) = Module.supportDim R M`. -/
theorem isCofinite_bot_dim_eq_of_finite {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IsCofinite R ⊥ M ∧
      ringKrullDim (R ⧸ (⊥ ⊔ Module.annihilator R M)) = Module.supportDim R M := by
  refine ⟨isCofinite_bot_of_finite, ?_⟩
  rw [bot_sup_eq]
  exact (Module.supportDim_eq_ringKrullDim_quotient_annihilator R M).symm

end MotivatingExamples

end Papers.arxiv_2307_14513
