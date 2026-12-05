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

public import PaperLib.RingTheory.KrullDimension.SystemOfParameters
public import Mathlib.Algebra.Module.Shrink
public import Mathlib.Algebra.Regular.SMul
public import Papers.arxiv_2307_14513.Defs
public import Papers.arxiv_2307_14513.ZeroDim

import PaperLib.RingTheory.KrullDimension.DimensionDrop
import PaperLib.RingTheory.KrullDimension.ModuleSupport
import PaperLib.RingTheory.LocalCohomology.Principal
import PaperLib.RingTheory.RegularLocalRing.PowerSeries
import PaperLib.RingTheory.Support.BaseChange
import PaperLib.RingTheory.Support.Basic
import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.ENat.Monoid
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Regular.IsSMulRegular
import TauCeti.Algebra.Category.ModuleCat.Ext.Basic
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap

/-!
# Positive-Dimensional Cofinite Modules and the Annihilator–Dimension Identity

Formalizes the positive-dimensional cofinite module theory and main theorem of Majid Rahro Zargar
and Ghader Ghasemi, *On the dimension of cofinite modules* (`arXiv:2307.14513`).

## Main declarations (`Papers.«arxiv-2307.14513»`)

- `ringKrullDim_quotient_span_singleton_add_one_of_isListSystemOfParameters`:
  dimension drop `dim (S ⧸ (y)) + 1 = dim S` (`[SHA, Prop 15.22]`).
- `finite_ext_of_isCofinite_of_annihilator`: uniform finiteness of `Ext^i_R(N, M)`.
- `localCohomology_one_principal_isCofinite_and_dim` (`[B2, Lemma 4.2]`) and
  `annihilator_localCohomology_one_principal_eq` (`[B1, Theorem 3.4]`).
- `theorem_2_5`, `intro_theorem`, `intro_question`, `pirmohammadi_corollary`,
  `pirmohammadi_corollary_mem`, `pirmohammadi_corollary_witness`:
  `dim R / (I + Ann_R M) = dim M` over complete Noetherian local rings and positive-dimensional
  joint witness.

## Source correspondence

- `main.tex`, Introduction (L186–194) and Section 2 (L204–252).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2307_14513

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits IsLocalRing

section SharpDimensionDrop

universe u

private lemma ringKrullDim_le_quotient_span_singleton_add_one {C : Type*} [CommRing C]
    [IsLocalRing C] [IsNoetherianRing C] {t : C} (ht : t ∈ maximalIdeal C) :
    ringKrullDim C ≤ ringKrullDim (C ⧸ Ideal.span {t}) + 1 := by
  classical
  have hsub : (({t} : Finset C) : Set C) ⊆ Ring.jacobson C := by
    intro x hx
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
    subst hx
    rw [SetLike.mem_coe, IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact ht
  have h := ringKrullDim_le_ringKrullDim_quotient_add_card ({t} : Finset C) hsub
  rwa [Finset.coe_singleton, Finset.card_singleton, Nat.cast_one] at h

/-- **Sharp parameter dimension drop (`[SHA, Prop 15.22]`)**: over a Noetherian local ring `(S, 𝔪)`,
if `y :: rs` is a list system of parameters of `S`, then
`ringKrullDim (S ⧸ Ideal.span {y}) + 1 = ringKrullDim S`. -/
theorem ringKrullDim_quotient_span_singleton_add_one_of_isListSystemOfParameters
    {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S] {y : S} {rs : List S}
    (hrs : IsLocalRing.IsListSystemOfParameters S (y :: rs)) :
    ringKrullDim (S ⧸ Ideal.span {y}) + 1 = ringKrullDim S := by
  have h1 := (hrs.isSubsystemOfParameters.take 1).ringKrullDim_quotient_add_length
  rw [List.take_succ_cons, List.take_zero, Ideal.ofList_singleton] at h1
  simpa using h1

end SharpDimensionDrop

section UniformExtFiniteness

universe u v w

private lemma finite_mid_of_exact_ext {R : Type u} [CommRing R] [IsNoetherianRing R]
    {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (hex : Function.Exact f g) [Module.Finite R A] [Module.Finite R C] :
    Module.Finite R B := by
  have _ : Module.Finite R (LinearMap.ker g) :=
    hex.linearMap_ker_eq.symm ▸ Module.Finite.range f
  have _ : Module.Finite R (B ⧸ LinearMap.ker g) :=
    Module.Finite.equiv (LinearMap.quotKerEquivRange g).symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g)

private lemma finite_ext_pi_quotient {R : Type u} [CommRing R] [IsNoetherianRing R]
    {I : Ideal R} {M : Type v} [AddCommGroup M] [Module R M] [Small.{v} R]
    (hM : IsCofinite R I M) (m i : ℕ) :
    Module.Finite R
      (Ext (ModuleCat.of R (Fin m → Shrink.{v} (R ⧸ I))) (ModuleCat.of R M) i) := by
  let Q := Shrink.{v} (R ⧸ I)
  induction m with
  | zero =>
    have _ : Subsingleton (Fin 0 → Q) := inferInstance
    have hzero : IsZero (ModuleCat.of R (Fin 0 → Q)) :=
      ModuleCat.isZero_iff_subsingleton.mpr ‹_›
    have _ : Subsingleton (Ext (ModuleCat.of R (Fin 0 → Q)) (ModuleCat.of R M) i) :=
      TauCeti.subsingleton_ext_of_isZero_left hzero (ModuleCat.of R M) i
    exact Module.Finite.of_finite
  | succ m ih =>
    let f : Q →ₗ[R] (Fin (m + 1) → Q) :=
      { toFun := fun q ↦ Fin.cons q 0
        map_add' := fun a b ↦ funext fun j ↦ Fin.cases (by simp) (by simp) j
        map_smul' := fun r a ↦ funext fun j ↦ Fin.cases (by simp) (by simp) j }
    let g : (Fin (m + 1) → Q) →ₗ[R] (Fin m → Q) :=
      { toFun := Fin.tail
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hf : Function.Injective f := fun a b h ↦ by simpa [f] using congrFun h 0
    have hg : Function.Surjective g := fun y ↦ ⟨Fin.cons 0 y, funext fun j ↦ by
      change (Fin.cons 0 y : Fin (m + 1) → Q) j.succ = y j
      simp⟩
    have hex : Function.Exact f g := fun x ↦ by
      refine ⟨fun hx ↦ ⟨x 0, funext fun j ↦ Fin.cases rfl (fun k ↦ (congrFun hx k).symm) j⟩, ?_⟩
      rintro ⟨q, rfl⟩
      exact funext fun j ↦ by
        change (Fin.cons q 0 : Fin (m + 1) → Q) j.succ = 0
        simp
    let sc : ShortComplex (ModuleCat.{v} R) :=
      ShortComplex.moduleCatMk f g (LinearMap.ext fun q ↦ (hex (f q)).mpr ⟨q, rfl⟩)
    have hsc : sc.ShortExact :=
      { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact sc).mpr hex
        mono_f := (ModuleCat.mono_iff_injective _).mpr hf
        epi_g := (ModuleCat.epi_iff_surjective _).mpr hg }
    have _ : Module.Finite R (Ext sc.X₁ (ModuleCat.of R M) i) := hM.finite_ext i
    have _ : Module.Finite R (Ext sc.X₃ (ModuleCat.of R M) i) := ih
    exact finite_mid_of_exact_ext (TauCeti.exact_precompOfLinear R hsc (ModuleCat.of R M) i)

private lemma exists_surjective_pi_shrink_quotient {R : Type u} [CommRing R] (I : Ideal R)
    {N : Type v} [AddCommGroup N] [Module R N] [Small.{v} R] [Module.Finite R N]
    (hN : I ≤ Module.annihilator R N) :
    ∃ (m : ℕ) (π : (Fin m → Shrink.{v} (R ⧸ I)) →ₗ[R] N), Function.Surjective π := by
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' R N
  let g : Fin m → ((R ⧸ I) →ₗ[R] N) := fun j ↦
    (I.quotientLinearMapEquivTorsionBySet N).symm
      ⟨f (Pi.single j 1), (Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨r, hr⟩ ↦
        (Module.mem_annihilator.mp (hN hr)) _⟩
  let φ : (Fin m → (R ⧸ I)) →ₗ[R] N := ∑ j : Fin m, (g j).comp (LinearMap.proj j)
  let e : (Fin m → Shrink.{v} (R ⧸ I)) ≃ₗ[R] (Fin m → (R ⧸ I)) :=
    LinearEquiv.piCongrRight fun _ ↦ Shrink.linearEquiv.{v} R (R ⧸ I)
  have hφ : Function.Surjective φ := by
    intro y
    obtain ⟨v, rfl⟩ := hf y
    refine ⟨fun j ↦ Ideal.Quotient.mk I (v j), ?_⟩
    have hsum : φ (fun j ↦ Ideal.Quotient.mk I (v j)) = ∑ j : Fin m, v j • f (Pi.single j 1) := by
      simp only [φ, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact I.quotientLinearMapEquivTorsionBySet_symm_apply_mk N _ (v j)
    rw [hsum]
    simp_rw [← LinearMap.map_smul, ← map_sum]
    congr 1
    ext k
    classical
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  exact ⟨m, φ.comp e.toLinearMap, fun y ↦
    let ⟨x, hx⟩ := hφ y; let ⟨z, hz⟩ := e.surjective x; ⟨z, by simp [hx, hz]⟩⟩

private lemma finite_ext_of_isCofinite_of_annihilator_sameUniv {R : Type u} [CommRing R]
    [IsNoetherianRing R] {I : Ideal R} {M : Type v} [AddCommGroup M] [Module R M] [Small.{v} R]
    (hM : IsCofinite R I M) :
    ∀ (i : ℕ) (N : Type v) [AddCommGroup N] [Module R N] [Module.Finite R N],
      I ≤ Module.annihilator R N → Module.Finite R (Ext (ModuleCat.of R N) (ModuleCat.of R M) i)
  | 0, N, _, _, _, hN => by
    obtain ⟨m, π, hπ⟩ := exists_surjective_pi_shrink_quotient I hN
    let P := ModuleCat.of R (Fin m → Shrink.{v} (R ⧸ I))
    have _ : Module.Finite R (Ext P (ModuleCat.of R M) 0) := finite_ext_pi_quotient hM m 0
    let eN : Ext (ModuleCat.of R N) (ModuleCat.of R M) 0 ≃ₗ[R] (N →ₗ[R] M) :=
      Ext.linearEquiv₀.trans ModuleCat.homLinearEquiv
    let eP : Ext P (ModuleCat.of R M) 0 ≃ₗ[R] (P →ₗ[R] M) :=
      Ext.linearEquiv₀.trans ModuleCat.homLinearEquiv
    have _ : Module.Finite R (P →ₗ[R] M) := Module.Finite.equiv eP
    have hcomp : Function.Injective (π.lcomp R M) := fun φ ψ hφψ ↦ by
      ext y
      obtain ⟨x, rfl⟩ := hπ y
      exact LinearMap.congr_fun hφψ x
    have _ : Module.Finite R (N →ₗ[R] M) := Module.Finite.of_injective (π.lcomp R M) hcomp
    exact Module.Finite.equiv eN.symm
  | i + 1, N, _, _, _, hN => by
    obtain ⟨m, π, hπ⟩ := exists_surjective_pi_shrink_quotient I hN
    let Q := Shrink.{v} (R ⧸ I)
    let sc := π.shortComplexKer
    have hsc : sc.ShortExact := LinearMap.shortExact_shortComplexKer hπ
    have _ : Module.Finite R (Fin m → Q) :=
      let _ : Module.Finite R Q := Module.Finite.equiv (Shrink.linearEquiv.{v} R (R ⧸ I)).symm
      inferInstance
    have _ : IsNoetherian R (Fin m → Q) := inferInstance
    have _ : Module.Finite R (LinearMap.ker π) := Module.finite_def.mpr (IsNoetherian.noetherian _)
    have hK_ann : I ≤ Module.annihilator R (LinearMap.ker π) := fun r hr ↦
      Module.mem_annihilator.mpr fun x ↦ Subtype.ext (funext fun j ↦ by
        have hqj : (Shrink.linearEquiv.{v} R (R ⧸ I)) (r • x.1 j) = 0 := by
          rw [LinearEquiv.map_smul]
          exact (Module.mem_annihilator.mp ((Ideal.annihilator_quotient (I := I)).symm ▸ hr)) _
        exact (Shrink.linearEquiv.{v} R (R ⧸ I)).injective (hqj.trans (map_zero _).symm))
    have _ : Module.Finite R (Ext sc.X₁ (ModuleCat.of R M) i) :=
      finite_ext_of_isCofinite_of_annihilator_sameUniv hM i (LinearMap.ker π) hK_ann
    have _ : Module.Finite R (Ext sc.X₂ (ModuleCat.of R M) (i + 1)) :=
      finite_ext_pi_quotient hM m (i + 1)
    exact finite_mid_of_exact_ext
      (TauCeti.exact_precompOfLinear₃ R hsc (ModuleCat.of R M) i (i + 1) (add_comm 1 i))

/-- **Uniform Ext finiteness for `(R ⧸ I)`-modules**: over a Noetherian ring `R`, if `M` is
`I`-cofinite and `N` is finitely generated over `R` with `I ≤ Module.annihilator R N`, then
`Ext^i_R(Shrink N, M)` is finitely generated over `R` for every `i : ℕ`. -/
theorem finite_ext_of_isCofinite_of_annihilator {R : Type u} [CommRing R] [IsNoetherianRing R]
    {I : Ideal R} {M : Type v} [AddCommGroup M] [Module R M] [Small.{v} R]
    (hM : IsCofinite R I M) {N : Type w} [AddCommGroup N] [Module R N] [Small.{v} N]
    [Module.Finite R N] (hN : I ≤ Module.annihilator R N) (i : ℕ) :
    Module.Finite R (Ext (ModuleCat.of R (Shrink.{v} N)) (ModuleCat.of R M) i) := by
  let e : Shrink.{v} N ≃ₗ[R] N := Shrink.linearEquiv.{v} R N
  have _ : Module.Finite R (Shrink.{v} N) := Module.Finite.equiv e.symm
  have hN' : I ≤ Module.annihilator R (Shrink.{v} N) := by rwa [e.annihilator_eq]
  exact finite_ext_of_isCofinite_of_annihilator_sameUniv hM i (Shrink.{v} N) hN'

end UniformExtFiniteness

section BahmanpourPrincipalLocalCohomology

universe u

private lemma isSMulRegular_of_forall_notMem_associatedPrimes {R : Type u} [CommRing R]
    [IsNoetherianRing R] {M : Type u} [AddCommGroup M] [Module R M] {z : R}
    (hz : ∀ p ∈ associatedPrimes R M, z ∉ p) :
    IsSMulRegular M z := by
  by_contra hnot
  have hmem : z ∈ ({r : R | IsSMulRegular M r}ᶜ : Set R) := hnot
  rw [← biUnion_associatedPrimes_eq_compl_regular, Set.mem_iUnion₂] at hmem
  obtain ⟨p, hp, hzp⟩ := hmem
  exact hz p hp hzp

private lemma z_smul_bijective_localizedModule {R : Type u} [CommRing R] {M : Type u}
    [AddCommGroup M] [Module R M] (z : R) :
    Function.Bijective (fun x : LocalizedModule (Submonoid.powers z) M ↦ z • x) := by
  let S := Submonoid.powers z
  let zs : S := ⟨z, ⟨1, pow_one z⟩⟩
  let g : LocalizedModule S M →ₗ[R] LocalizedModule S M := LocalizedModule.divBy zs
  have hleft : ∀ x : LocalizedModule S M, g (z • x) = x := fun x ↦ by
    induction x using LocalizedModule.induction_on with | h m s =>
    rw [LocalizedModule.divBy_apply, LocalizedModule.smul'_mk, LocalizedModule.liftOn_mk,
      LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    rw [one_smul, one_smul]
    change (s : R) • (z • m) = ((s : R) * z) • m
    rw [mul_smul]
  have hright : ∀ x : LocalizedModule S M, z • g x = x := fun x ↦ by
    induction x using LocalizedModule.induction_on with | h m s =>
    rw [LocalizedModule.divBy_apply, LocalizedModule.liftOn_mk, LocalizedModule.smul'_mk,
      LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    rw [one_smul, one_smul]
    change (s : R) • (z • m) = ((s : R) * z) • m
    rw [mul_smul]
  exact ⟨fun _ _ h ↦ by simpa [hleft] using congrArg g h, fun x ↦ ⟨g x, hright x⟩⟩

private lemma localCohomology_one_principal_shortExact {R : Type u} [CommRing R]
    [IsNoetherianRing R] {M : Type u} [AddCommGroup M] [Module R M] {z : R}
    (hreg : IsSMulRegular M z) :
    let mk := LocalizedModule.mkLinearMap (Submonoid.powers z) M
    let p := localCohomology.toPrincipalOne
      (Module.HasBoundedPowTorsion.self_of_isNoetherianRing z) (ModuleCat.of R M)
    Function.Injective mk ∧ Function.Surjective p ∧ Function.Exact mk p := by
  let S := Submonoid.powers z
  let mk := LocalizedModule.mkLinearMap S M
  let hf := Module.HasBoundedPowTorsion.self_of_isNoetherianRing z
  have hker : LinearMap.ker mk = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro m hm
    have hm' : m ∈ LinearMap.ker mk := hm
    rw [LocalizedModule.mem_ker_mkLinearMap_iff] at hm'
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hm'
    exact (hreg.pow n) (hn.trans (smul_zero _).symm)
  exact ⟨LinearMap.ker_eq_bot.mp hker,
    localCohomology.toPrincipalOne_surjective hf (ModuleCat.of R M),
    localCohomology.exact_mkLinearMap_toPrincipalOne hf (ModuleCat.of R M)⟩

private lemma localCohomology_one_principal_nontrivial {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {I : Ideal R} {M : Type u} [AddCommGroup M] [Module R M]
    (hM : IsCofinite R I M) (hdim : 1 ≤ Module.supportDim R M) {z : R}
    (hz_mem : z ∈ maximalIdeal R) (hreg : IsSMulRegular M z) :
    Nontrivial ((localCohomology (Ideal.span {z}) 1).obj (ModuleCat.of R M)) := by
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  obtain ⟨hinj, _, hex⟩ := localCohomology_one_principal_shortExact hreg
  let mk := LocalizedModule.mkLinearMap (Submonoid.powers z) M
  have hsurj_z : ∀ m : M, ∃ y : M, z • y = m := fun m ↦ by
    obtain ⟨y, hy⟩ := (z_smul_bijective_localizedModule (M := M) z).2 (mk m)
    obtain ⟨m', rfl⟩ := (hex y).mp (Subsingleton.elim _ 0)
    refine ⟨m', hinj ?_⟩
    change mk (z • m') = mk m
    rw [LinearMap.map_smul]
    exact hy
  let T : Submodule R M := Submodule.torsionBySet R M I
  have hT_le : T ≤ Ideal.span {z} • T := fun x hx ↦ by
    obtain ⟨y, hy⟩ := hsurj_z x
    have hyT : y ∈ T := (Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨a, ha⟩ ↦ hreg (by
      change z • (a • y) = z • 0
      rw [smul_zero, smul_comm, hy]
      exact (Submodule.mem_torsionBySet_iff _ _).mp hx ⟨a, ha⟩)
    exact hy ▸ Submodule.smul_mem_smul (Ideal.mem_span_singleton_self z) hyT
  have _ : Module.Finite R T := hM.finite_torsionBySet
  have hjac : Ideal.span {z} ≤ Ring.jacobson R := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, Ideal.span_singleton_le_iff_mem]
    exact hz_mem
  have hT_bot : T = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson (Ideal.span {z}) T
    (Module.Finite.iff_fg.mp inferInstance) hT_le hjac
  have _ : Nontrivial M :=
    (Module.supportDim_ne_bot_iff_nontrivial R M).mp (ne_bot_of_le_ne_bot WithBot.coe_ne_bot hdim)
  obtain ⟨p, hp⟩ := associatedPrimes.nonempty R M
  obtain ⟨_, m, hmp⟩ := isAssociatedPrime_iff.mp hp
  have hm_ne : m ≠ 0 :=
    fun hm0 ↦ hp.isPrime.ne_top (by ext r; simp [hmp, Submodule.mem_colon_singleton, hm0])
  have hI_le : I ≤ (⊥ : Submodule R M).colon {m} := by
    simpa [hmp, PrimeSpectrum.mem_zeroLocus] using hM.support_subset hp.mem_support
  have hmT : m ∈ T := (Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨a, ha⟩ ↦
    (Submodule.mem_bot R).mp (Submodule.mem_colon_singleton.mp (hI_le ha))
  exact hm_ne ((Submodule.mem_bot R).mp (hT_bot ▸ hmT))

private lemma localCohomology_one_principal_support_eq {R : Type u} [CommRing R]
    [IsNoetherianRing R] {I : Ideal R} {M : Type u} [AddCommGroup M] [Module R M]
    (hM : IsCofinite R I M) {z : R} (hreg : IsSMulRegular M z) :
    Module.support R ((localCohomology (Ideal.span {z}) 1).obj (ModuleCat.of R M)) =
      Module.support R M ∩ PrimeSpectrum.zeroLocus {z} := by
  let H₁ := (localCohomology (Ideal.span {z}) 1).obj (ModuleCat.of R M)
  let S := Submonoid.powers z
  let mk := LocalizedModule.mkLinearMap S M
  let hf := Module.HasBoundedPowTorsion.self_of_isNoetherianRing z
  let pMap := localCohomology.toPrincipalOne hf (ModuleCat.of R M)
  obtain ⟨_, hsurj, hex⟩ := localCohomology_one_principal_shortExact hreg
  refine Set.Subset.antisymm (Set.subset_inter ?_ ?_) ?_
  · exact (Module.support_subset_of_surjective pMap hsurj).trans
      (IsLocalizedModule.support_restrictScalars_subset S mk)
  · have hpt : (Ideal.span {z}).powerTorsion H₁ = ⊤ :=
      localCohomology.powerTorsion_obj_eq_top (Ideal.span {z}) 1 (ModuleCat.of R M)
    simpa [PrimeSpectrum.zeroLocus_span] using
      (support_subset_zeroLocus_iff_powerTorsion_eq_top (Ideal.span {z}) H₁).mpr hpt
  · intro p ⟨hpM, hpz⟩
    rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, SetLike.mem_coe] at hpz
    by_contra hpH
    rw [Module.notMem_support_iff'] at hpH
    let Rₚ := Localization.AtPrime p.asIdeal
    have _ : IsLocalRing Rₚ := IsLocalization.AtPrime.isLocalRing Rₚ p.asIdeal
    let T : Submodule R M := Submodule.torsionBySet R M I
    let Tₚ := LocalizedModule p.asIdeal.primeCompl T
    have _ : Module.Finite R T := hM.finite_torsionBySet
    have _ : Module.Finite Rₚ Tₚ := inferInstance
    have hT_sub : (⊤ : Submodule Rₚ Tₚ) ≤
        Ideal.span {algebraMap R Rₚ z} • (⊤ : Submodule Rₚ Tₚ) := by
      intro t _
      induction t using LocalizedModule.induction_on with | h m s =>
      let x : LocalizedModule S M := LocalizedModule.mk m.1 (⟨z, ⟨1, pow_one z⟩⟩ : S)
      obtain ⟨r, hr, hr0⟩ := hpH (pMap x)
      obtain ⟨m', hm'⟩ := (hex (r • x)).mp (by rw [pMap.map_smul, hr0])
      have hm'_eq : (LocalizedModule.mk m' 1 : LocalizedModule S M) =
          LocalizedModule.mk (r • m.1) (⟨z, ⟨1, pow_one z⟩⟩ : S) := by
        simpa [mk, x, LocalizedModule.mkLinearMap_apply, LocalizedModule.smul'_mk] using hm'
      rw [LocalizedModule.mk_eq] at hm'_eq
      obtain ⟨⟨_, k, rfl⟩, hk⟩ := hm'_eq
      change z ^ k • z • m' = z ^ k • (1 : R) • (r • m.1) at hk
      rw [one_smul] at hk
      have hzm' : z • m' = r • m.1 := (hreg.pow k) hk
      have hm'T : m' ∈ T := (Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨a, ha⟩ ↦ hreg (by
        change z • (a • m') = z • 0
        rw [smul_zero, smul_comm, hzm', smul_comm,
          (Submodule.mem_torsionBySet_iff _ _).mp m.2 ⟨a, ha⟩, smul_zero])
      let t' : Tₚ := LocalizedModule.mk ⟨m', hm'T⟩ ⟨r * s.1, p.asIdeal.primeCompl.mul_mem hr s.2⟩
      have ht_eq : algebraMap R Rₚ z • t' = LocalizedModule.mk m s := by
        dsimp only [t']
        rw [← Localization.mk_one_eq_algebraMap, LocalizedModule.mk_smul_mk, LocalizedModule.mk_eq]
        refine ⟨1, Subtype.ext ?_⟩
        simp only [one_smul, one_mul, Submodule.coe_smul_of_tower, hzm']
        change s.1 • r • m.1 = (r * s.1) • m.1
        rw [mul_comm, mul_smul]
      exact ht_eq ▸ Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
    have hjac : Ideal.span {algebraMap R Rₚ z} ≤ Ring.jacobson Rₚ := by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal, Ideal.span_singleton_le_iff_mem,
        ← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ hpz
    have hT_bot : (⊤ : Submodule Rₚ Tₚ) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson (Ideal.span {algebraMap R Rₚ z}) ⊤
        (Module.Finite.iff_fg.mp inferInstance) hT_sub hjac
    obtain ⟨q, hq, hqp⟩ := Module.mem_support_iff_exists_associatedPrimes_le.mp hpM
    have hI_le : I ≤ q := by
      simpa [PrimeSpectrum.mem_zeroLocus] using hM.support_subset hq.mem_support
    obtain ⟨_, m, hmq⟩ := isAssociatedPrime_iff.mp hq
    have hmT : m ∈ T := (Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨a, ha⟩ ↦
      (Submodule.mem_bot R).mp (Submodule.mem_colon_singleton.mp (hmq ▸ hI_le ha))
    have hm_zero : LocalizedModule.mk (⟨m, hmT⟩ : T) (1 : p.asIdeal.primeCompl) = 0 := by
      have : (LocalizedModule.mk (⟨m, hmT⟩ : T) (1 : p.asIdeal.primeCompl)) ∈
          (⊥ : Submodule Rₚ Tₚ) := hT_bot ▸ Submodule.mem_top
      simpa using this
    rw [← LocalizedModule.zero_mk (M := T) (1 : p.asIdeal.primeCompl),
      LocalizedModule.mk_eq] at hm_zero
    obtain ⟨u, hu⟩ := hm_zero
    rw [one_smul, one_smul, smul_zero] at hu
    exact u.2 (hqp (hmq ▸ Submodule.mem_colon_singleton.mpr
      ((Submodule.mem_bot R).mpr (congrArg Subtype.val hu))))

private lemma localCohomology_one_principal_isCofinite {R : Type u} [CommRing R]
    [IsNoetherianRing R] {I : Ideal R} {M : Type u} [AddCommGroup M] [Module R M]
    (hM : IsCofinite R I M) {z : R} (hreg : IsSMulRegular M z)
    (hsupp : Module.support R ((localCohomology (Ideal.span {z}) 1).obj (ModuleCat.of R M)) ⊆
      PrimeSpectrum.zeroLocus ((I ⊔ Ideal.span {z} : Ideal R) : Set R)) :
    IsCofinite R (I ⊔ Ideal.span {z})
      ((localCohomology (Ideal.span {z}) 1).obj (ModuleCat.of R M)) := by
  let S := Submonoid.powers z
  let Mz := LocalizedModule S M
  let mk := LocalizedModule.mkLinearMap S M
  let hf := Module.HasBoundedPowTorsion.self_of_isNoetherianRing z
  let pMap := localCohomology.toPrincipalOne hf (ModuleCat.of R M)
  obtain ⟨hinj, hsurj, hex⟩ := localCohomology_one_principal_shortExact hreg
  let sc : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.moduleCatMk mk pMap (LinearMap.ext fun m ↦ (hex (mk m)).mpr ⟨m, rfl⟩)
  have hsc : sc.ShortExact :=
    { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact sc).mpr hex
      mono_f := (ModuleCat.mono_iff_injective _).mpr hinj
      epi_g := (ModuleCat.epi_iff_surjective _).mpr hsurj }
  rw [isCofinite_iff_of_sameUniv]
  refine ⟨hsupp, fun i ↦ ?_⟩
  let J := I ⊔ Ideal.span {z}
  let X := ModuleCat.of R (R ⧸ J)
  have hMz_sub : ∀ k : ℕ, Subsingleton (Ext X (ModuleCat.of R Mz) k) := fun k ↦
    ⟨fun a b ↦ by
      suffices h0 : ∀ x : Ext X (ModuleCat.of R Mz) k, x = 0 from (h0 a).trans (h0 b).symm
      intro x
      let zs : S := ⟨z, ⟨1, pow_one z⟩⟩
      let fz : ModuleCat.of R Mz ⟶ ModuleCat.of R Mz := z • 𝟙 (ModuleCat.of R Mz)
      let gz : ModuleCat.of R Mz ⟶ ModuleCat.of R Mz :=
        ModuleCat.ofHom (LocalizedModule.divBy zs)
      have hfg : fz ≫ gz = 𝟙 (ModuleCat.of R Mz) := ModuleCat.hom_ext <| LinearMap.ext fun u ↦ by
        induction u using LocalizedModule.induction_on with | h m s =>
        change LocalizedModule.divBy zs (z • LocalizedModule.mk m s) = LocalizedModule.mk m s
        rw [LocalizedModule.divBy_apply, LocalizedModule.smul'_mk, LocalizedModule.liftOn_mk,
          LocalizedModule.mk_eq]
        refine ⟨1, ?_⟩
        rw [one_smul, one_smul]
        change (s : R) • (z • m) = ((s : R) * z) • m
        rw [mul_smul]
      have hz_ann : z ∈ Module.annihilator R X := by
        rw [Ideal.annihilator_quotient]
        exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self z)
      calc x = x.comp (Ext.mk₀ (𝟙 (ModuleCat.of R Mz))) (add_zero k) := (Ext.comp_mk₀_id x).symm
        _ = x.comp ((Ext.mk₀ fz).comp (Ext.mk₀ gz) (zero_add 0)) (add_zero k) := by
            rw [← hfg, Ext.mk₀_comp_mk₀]
        _ = (z • x).comp (Ext.mk₀ gz) (add_zero k) := by
            rw [← Ext.comp_assoc_of_third_deg_zero x (Ext.mk₀ fz) (Ext.mk₀ gz) (add_zero k),
              ← Ext.smul_eq_comp_mk₀]
        _ = 0 := by
            rw [Ext.smul_eq_zero_of_mem_annihilator_left hz_ann x]
            exact Ext.zero_comp X k (Ext.mk₀ gz) k (add_zero k)⟩
  have hex_seq := TauCeti.exact_postcompOfLinear₃ R hsc X i (i + 1) rfl
  have hinj_δ :
      Function.Injective (Ext.postcompOfLinear hsc.extClass R X (rfl : i + 1 = i + 1)) := by
    rw [injective_iff_map_eq_zero]
    intro α hα
    obtain ⟨β, hβ⟩ := (hex_seq α).mp hα
    have _ : Subsingleton (Ext X sc.X₂ i) := hMz_sub i
    rw [Subsingleton.elim β 0, map_zero] at hβ
    exact hβ.symm
  have _ : Module.Finite R (Shrink.{u} (R ⧸ J)) :=
    Module.Finite.equiv (Shrink.linearEquiv.{u} R (R ⧸ J)).symm
  have _ : Module.Finite R (Ext (ModuleCat.of R (Shrink.{u} (R ⧸ J))) (ModuleCat.of R M)
      (i + 1)) :=
    finite_ext_of_isCofinite_of_annihilator hM (N := R ⧸ J)
      (by rw [Ideal.annihilator_quotient]; exact le_sup_left) (i + 1)
  let eX : ModuleCat.of R (Shrink.{u} (R ⧸ J)) ≅ X :=
    (Shrink.linearEquiv.{u} R (R ⧸ J)).toModuleIso
  have _ : Module.Finite R (Ext X sc.X₁ (i + 1)) :=
    Module.Finite.equiv (TauCeti.extLinearEquivOfIso R eX (Iso.refl (ModuleCat.of R M)) (i + 1))
  exact Module.Finite.of_injective _ hinj_δ

private lemma exists_natCast_of_ne_bot_of_le_ringKrullDim {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {a : WithBot ℕ∞} (hne : a ≠ ⊥) (hle : a ≤ ringKrullDim R) :
    ∃ d : ℕ, a = d := by
  obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp hne
  have he_top : e ≠ ⊤ := fun htop ↦ by
    have hle_top : (⊤ : WithBot ℕ∞) ≤ ringKrullDim R := by
      rw [← WithBot.coe_top, ← htop, he]
      exact hle
    exact ringKrullDim_ne_top (R := R) (top_le_iff.mp hle_top)
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp he_top
  exact ⟨d, by rw [← he, ← hd]; rfl⟩

private lemma exists_ltSeries_of_krullDim_eq_natCast {α : Type*} [PartialOrder α] {d : ℕ}
    (hd : Order.krullDim α = d) : ∃ l : LTSeries α, l.length = d := by
  by_contra hex
  push Not at hex
  have hle_d : ∀ l : LTSeries α, l.length ≤ d := fun l ↦ by
    exact_mod_cast (hd ▸ Order.LTSeries.length_le_krullDim l : (l.length : WithBot ℕ∞) ≤ d)
  rcases d with _ | m
  · have hne : Nonempty α := by
      by_contra hempty
      have _ : IsEmpty α := not_nonempty_iff.mp hempty
      exact WithBot.bot_ne_zero ((Order.krullDim_eq_bot (α := α)).symm.trans hd)
    exact hex (RelSeries.singleton _ hne.some) (Nat.le_zero.mp (hle_d _))
  · have hle_m : Order.krullDim α ≤ (m : WithBot ℕ∞) := iSup_le fun l ↦ by
      exact_mod_cast Nat.lt_succ_iff.mp (lt_of_le_of_ne (hle_d l) (hex l))
    rw [hd] at hle_m
    have hnm : m + 1 ≤ m := by exact_mod_cast hle_m
    omega

private lemma localCohomology_one_principal_supportDim_eq {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {M : Type u} [AddCommGroup M] [Module R M]
    (hAss : (associatedPrimes R M).Finite) {z : R} (hz_mem : z ∈ maximalIdeal R)
    (hz : ∀ p ∈ associatedPrimes R M, z ∉ p)
    (hnt : Nontrivial ((localCohomology (Ideal.span {z}) 1).obj (ModuleCat.of R M)))
    (hsupp_eq : Module.support R ((localCohomology (Ideal.span {z}) 1).obj (ModuleCat.of R M)) =
      Module.support R M ∩ PrimeSpectrum.zeroLocus {z}) :
    Module.supportDim R ((localCohomology (Ideal.span {z}) 1).obj (ModuleCat.of R M)) + 1 =
      Module.supportDim R M := by
  let H₁ := (localCohomology (Ideal.span {z}) 1).obj (ModuleCat.of R M)
  have _ : (associatedPrimes R M).Finite := hAss
  obtain ⟨d, hd⟩ := exists_natCast_of_ne_bot_of_le_ringKrullDim
    ((Module.supportDim_ne_bot_iff_nontrivial R H₁).mpr hnt)
    (Order.krullDim_le_of_strictMono Subtype.val fun _ _ h ↦ h)
  have hle : Module.supportDim R H₁ + 1 ≤ Module.supportDim R M := by
    obtain ⟨l, hl⟩ := exists_ltSeries_of_krullDim_eq_natCast hd
    have hhead : l.head.1 ∈ Module.support R M ∩ PrimeSpectrum.zeroLocus {z} := hsupp_eq ▸ l.head.2
    obtain ⟨q, hq, hqp⟩ := Module.mem_support_iff_exists_associatedPrimes_le.mp hhead.1
    let q' : PrimeSpectrum R := ⟨q, hq.isPrime⟩
    have hz_head : z ∈ l.head.1.asIdeal := by simpa [PrimeSpectrum.mem_zeroLocus] using hhead.2
    have hq_lt : q' < l.head.1 := lt_of_le_of_ne hqp fun heq ↦
      hz q hq ((congrArg (fun p : PrimeSpectrum R ↦ z ∈ p.asIdeal) heq).mpr hz_head)
    have hsub : Module.support R H₁ ⊆ Module.support R M := hsupp_eq ▸ Set.inter_subset_left
    let lMap := l.map (Set.inclusion hsub) fun _ _ hlt ↦ hlt
    let l' : LTSeries (Module.support R M) :=
      lMap.cons ⟨q', hq.mem_support⟩ (show (⟨q', hq.mem_support⟩ : Module.support R M) < lMap.head
        from hq_lt)
    have hl' : l'.length = d + 1 :=
      (by simp [l', lMap] : l'.length = lMap.length + 1).trans (congrArg (· + 1) hl)
    have hle' := Order.LTSeries.length_le_krullDim l'
    rw [hl', Nat.cast_add, Nat.cast_one] at hle'
    rwa [hd]
  have hge : Module.supportDim R M ≤ Module.supportDim R H₁ + 1 := by
    rw [Module.supportDim_eq_iSup_associatedPrimes]
    refine iSup₂_le fun q hq ↦ ?_
    have : q.IsPrime := hq.isPrime
    have _ : Nontrivial (R ⧸ q) := Ideal.Quotient.nontrivial_iff.mpr this.ne_top
    let _ : IsLocalRing (R ⧸ q) := .of_surjective' _ Ideal.Quotient.mk_surjective
    let zbar : R ⧸ q := Ideal.Quotient.mk q z
    have hzbar : zbar ∈ maximalIdeal (R ⧸ q) := by
      rw [← IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
      exact Ideal.mem_map_of_mem _ hz_mem
    have hquot : ((R ⧸ q) ⧸ Ideal.span {zbar}) ≃+* R ⧸ (q ⊔ Ideal.span {z}) := by
      have hmap : Ideal.span {zbar} = (Ideal.span {z}).map (Ideal.Quotient.mk q) := by
        rw [Ideal.map_span, Set.image_singleton]
      exact (Ideal.quotEquivOfEq hmap).trans (DoubleQuot.quotQuotEquivQuotSup q (Ideal.span {z}))
    have hdim_quot : ringKrullDim ((R ⧸ q) ⧸ Ideal.span {zbar}) ≤ Module.supportDim R H₁ := by
      rw [ringKrullDim_eq_of_ringEquiv hquot, ← Module.supportDim_quotient_eq_ringKrullDim]
      refine Module.supportDim_le_of_support_subset ?_
      rw [hsupp_eq, Module.support_quotient_ideal, PrimeSpectrum.zeroLocus_sup,
        PrimeSpectrum.zeroLocus_span]
      exact Set.inter_subset_inter_left _ hq.zeroLocus_subset_support
    exact (ringKrullDim_le_quotient_span_singleton_add_one hzbar).trans
      (add_le_add hdim_quot le_rfl)
  exact le_antisymm hle hge

/-- **`[B2, Lemma 4.2]`**: over a Noetherian local ring `(R, 𝔪)`, if `M` is `I`-cofinite with
`1 ≤ Module.supportDim R M` and `z ∈ 𝔪` avoids `associatedPrimes R M`, then `H^1_{Rz}(M)` is
nontrivial, `(I ⊔ Ideal.span {z})`-cofinite, and satisfies
`Module.supportDim R (H^1_{Rz}(M)) + 1 = Module.supportDim R M`. -/
theorem localCohomology_one_principal_isCofinite_and_dim {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {I : Ideal R} {M : Type u} [AddCommGroup M] [Module R M]
    (hM : IsCofinite R I M) (hdim : 1 ≤ Module.supportDim R M) {z : R}
    (hz_mem : z ∈ maximalIdeal R) (hz : ∀ p ∈ associatedPrimes R M, z ∉ p) :
    Nontrivial ((localCohomology (Ideal.span {z}) 1).obj (ModuleCat.of R M)) ∧
      IsCofinite R (I ⊔ Ideal.span {z})
        ((localCohomology (Ideal.span {z}) 1).obj (ModuleCat.of R M)) ∧
      Module.supportDim R ((localCohomology (Ideal.span {z}) 1).obj (ModuleCat.of R M)) + 1 =
        Module.supportDim R M := by
  have hreg : IsSMulRegular M z := isSMulRegular_of_forall_notMem_associatedPrimes hz
  have hnt := localCohomology_one_principal_nontrivial hM hdim hz_mem hreg
  have hsupp_eq := localCohomology_one_principal_support_eq hM hreg
  have hsupp_sub : Module.support R ((localCohomology (Ideal.span {z}) 1).obj (ModuleCat.of R M)) ⊆
      PrimeSpectrum.zeroLocus ((I ⊔ Ideal.span {z} : Ideal R) : Set R) := by
    rw [hsupp_eq, PrimeSpectrum.zeroLocus_sup, PrimeSpectrum.zeroLocus_span]
    exact Set.inter_subset_inter_left _ hM.support_subset
  exact ⟨hnt, localCohomology_one_principal_isCofinite hM hreg hsupp_sub,
    localCohomology_one_principal_supportDim_eq hM.associatedPrimes_finite hz_mem hz hnt hsupp_eq⟩

private lemma annihilator_le_annihilator_localCohomology_one_principal {R : Type u} [CommRing R]
    [IsNoetherianRing R] (M : Type u) [AddCommGroup M] [Module R M] (z : R) :
    Module.annihilator R M ≤
      Module.annihilator R ((localCohomology (Ideal.span {z}) 1).obj (ModuleCat.of R M)) := by
  let e := localCohomology.principalOneEquivCokerAwayOfIsNoetherianRing z (ModuleCat.of R M)
  rw [e.annihilator_eq]
  intro r hr
  rw [Module.mem_annihilator] at hr ⊢
  intro q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  induction x using LocalizedModule.induction_on with | h k s =>
  rw [LocalizedModule.smul'_mk, hr k, LocalizedModule.zero_mk]
  exact zero_mem _

/-- **`[B1, Theorem 3.4]`**: over a Noetherian local ring `(R, 𝔪)`, for any finitely generated
`R`-module `K` and `z ∈ 𝔪` regular on `K`,
`Module.annihilator R ((localCohomology (Ideal.span {z}) 1).obj (ModuleCat.of R K)) =
Module.annihilator R K`. -/
theorem annihilator_localCohomology_one_principal_eq {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {K : Type u} [AddCommGroup K] [Module R K] [Module.Finite R K]
    {z : R} (hz : z ∈ maximalIdeal R) (hreg : IsSMulRegular K z) :
    Module.annihilator R ((localCohomology (Ideal.span {z}) 1).obj (ModuleCat.of R K)) =
      Module.annihilator R K := by
  refine le_antisymm ?_ (annihilator_le_annihilator_localCohomology_one_principal K z)
  let e := localCohomology.principalOneEquivCokerAwayOfIsNoetherianRing z (ModuleCat.of R K)
  rw [e.annihilator_eq]
  intro r hr
  rw [Module.mem_annihilator] at hr ⊢
  intro k
  have hinf : (⨅ n : ℕ, Ideal.span {z} ^ n • (⊤ : Submodule R K)) = ⊥ :=
    Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (I := Ideal.span {z})
      (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
        ((Ideal.span_singleton_le_iff_mem _).mpr hz))
  rw [← Submodule.mem_bot (R := R), ← hinf, Submodule.mem_iInf]
  intro n
  let q := Submodule.Quotient.mk (p := LinearMap.range
    (LocalizedModule.mkLinearMap (Submonoid.powers z) K))
    (LocalizedModule.mk k ⟨z ^ n, ⟨n, rfl⟩⟩)
  have hrq : r • q = 0 := hr q
  rw [← Submodule.Quotient.mk_smul, LocalizedModule.smul'_mk, Submodule.Quotient.mk_eq_zero] at hrq
  obtain ⟨k', hk'⟩ := hrq
  rw [LocalizedModule.mkLinearMap_apply, LocalizedModule.mk_eq] at hk'
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := hk'
  change z ^ m • z ^ n • k' = z ^ m • (1 : R) • (r • k) at hm
  rw [one_smul] at hm
  rw [← (hreg.pow m) hm]
  exact Submodule.smul_mem_smul
    ((Ideal.span_singleton_pow z n).symm ▸ Ideal.mem_span_singleton_self (z ^ n)) Submodule.mem_top

end BahmanpourPrincipalLocalCohomology

section MainTheorems

universe u v

private lemma powerTorsion_quotient_powerTorsion_eq_bot {R : Type u} [CommRing R]
    [IsNoetherianRing R] (I : Ideal R) (M : Type u) [AddCommGroup M] [Module R M] :
    I.powerTorsion (M ⧸ I.powerTorsion M) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨t, ht⟩ := Ideal.mem_powerTorsion_iff.mp hx
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (I ^ t)
  have hs' : Ideal.span (s : Set R) = I ^ t := hs
  have hmem : ∀ a ∈ s, ∃ n : ℕ, ∀ b ∈ I ^ n, b • (a • m) = 0 := fun a ha ↦
    Ideal.mem_powerTorsion_iff.mp ((Submodule.Quotient.mk_eq_zero _).mp
      (ht a (hs' ▸ Ideal.subset_span ha)))
  classical
  choose n hn using hmem
  let N : ℕ := s.attach.sup fun a ↦ n a.1 a.2
  refine (Submodule.Quotient.mk_eq_zero _).mpr
    (Ideal.mem_powerTorsion_iff.mpr ⟨N + t, fun c hc ↦ ?_⟩)
  rw [pow_add] at hc
  refine Submodule.mul_induction_on hc (fun u hu v hv ↦ ?_)
    (fun a b ha hb ↦ by rw [add_smul, ha, hb, add_zero])
  refine Submodule.span_induction (p := fun v _ ↦ (u * v) • m = 0)
    (fun a ha ↦ ?_) (by rw [mul_zero, zero_smul])
    (fun a b _ _ ha hb ↦ by rw [mul_add, add_smul, ha, hb, add_zero])
    (fun r a _ ha ↦ by
      rw [smul_eq_mul, show u * (r * a) = r * (u * a) by ring, mul_smul, ha, smul_zero])
    (hs' ▸ hv : v ∈ Ideal.span (s : Set R))
  have hleN : n a ha ≤ N :=
    Finset.le_sup (f := fun g : s ↦ n g.1 g.2) (Finset.mem_attach s ⟨a, ha⟩)
  rw [mul_smul]
  exact hn a ha u (Ideal.pow_le_pow_right hleN hu)

private lemma theorem_2_5_sameUniv {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] :
    ∀ (d : ℕ) (I : Ideal R) (M : Type u) [AddCommGroup M] [Module R M] [Nontrivial M],
      IsCofinite R I M → Module.supportDim R M = d →
        ringKrullDim (R ⧸ (I ⊔ Module.annihilator R M)) = Module.supportDim R M
  | 0, I, M, _, _, _, hM, hdim => by
    have _ : IsArtinian R M := isArtinian_of_isCofinite_of_supportDim_le_zero hM hdim.le
    rw [ringKrullDim_quotient_sup_annihilator_eq_zero_of_isArtinian hM, hdim]
    rfl
  | k + 1, I, M, _, _, _, hM, hdim => by
    let b := Module.annihilator R M
    let G := (maximalIdeal R).powerTorsion M
    let Mbar := M ⧸ G
    obtain ⟨_, hCofG⟩ := isArtinian_and_isCofinite_powerTorsion_maximalIdeal hM
    have hCofMbar : IsCofinite R I Mbar := hM.quotient_of_isCofinite hCofG
    have hsuppG : Module.support R G ⊆ PrimeSpectrum.zeroLocus (maximalIdeal R : Set R) := by
      intro p hp
      rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
      by_contra hnot
      obtain ⟨a, ha_m, ha_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
      obtain ⟨x, hx⟩ := Module.mem_support_iff'.mp hp
      obtain ⟨n, hn⟩ := Ideal.mem_powerTorsion_iff.mp x.2
      exact hx (a ^ n) (p.asIdeal.primeCompl.pow_mem ha_not n)
        (Subtype.ext (hn (a ^ n) (Ideal.pow_mem_pow ha_m n)))
    have hdimG : Module.supportDim R G ≤ 0 := by
      have hsub := Order.krullDim_le_of_strictMono (Set.inclusion hsuppG) fun _ _ hlt ↦ hlt
      have hV_eq :
          PrimeSpectrum.zeroLocus (maximalIdeal R : Set R) = {IsLocalRing.closedPoint R} := by
        ext p
        simp only [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Set.mem_singleton_iff]
        exact ⟨fun hle ↦ PrimeSpectrum.ext
          ((maximalIdeal.isMaximal R).eq_of_le p.isPrime.ne_top hle).symm, fun hp ↦ hp ▸ le_rfl⟩
      rw [hV_eq] at hsub
      have _ : Nonempty ({IsLocalRing.closedPoint R} : Set (PrimeSpectrum R)) :=
        ⟨⟨IsLocalRing.closedPoint R, rfl⟩⟩
      have _ : Subsingleton ({IsLocalRing.closedPoint R} : Set (PrimeSpectrum R)) :=
        ⟨fun a b ↦ Subtype.ext ((Set.mem_singleton_iff.mp a.2).trans
          (Set.mem_singleton_iff.mp b.2).symm)⟩
      exact hsub.trans_eq Order.krullDim_eq_zero
    have hdimMbar : Module.supportDim R Mbar = ((k + 1 : ℕ) : WithBot ℕ∞) := by
      have hmax := Submodule.supportDim_eq_max_quotient G
      have hlt : Module.supportDim R G < ((k + 1 : ℕ) : WithBot ℕ∞) :=
        hdimG.trans_lt (WithBot.coe_lt_coe.mpr (by exact_mod_cast Nat.zero_lt_succ k))
      rw [hdim] at hmax
      rcases le_total (Module.supportDim R G) (Module.supportDim R Mbar) with hle | hge
      · exact (hmax.trans (max_eq_right hle)).symm
      · exact absurd (hmax.trans (max_eq_left hge)).symm hlt.ne
    have hntMbar : Nontrivial Mbar :=
      (Module.supportDim_ne_bot_iff_nontrivial R Mbar).mp (hdimMbar ▸ WithBot.coe_ne_bot)
    let bbar := Module.annihilator R Mbar
    have hrad_b : b.radical = (Module.annihilator R G ⊓ bbar).radical :=
      radical_annihilator_of_shortExact G.injective_subtype G.mkQ_surjective
        (LinearMap.exact_subtype_mkQ G)
    have hm_supp_Mbar : IsLocalRing.closedPoint R ∈ Module.support R Mbar :=
      IsLocalRing.closedPoint_mem_support R Mbar
    have hIbbar_le_m : I ⊔ bbar ≤ maximalIdeal R :=
      sup_le ((PrimeSpectrum.mem_zeroLocus _ _).mp (hCofMbar.support_subset hm_supp_Mbar))
        (Module.annihilator_le_of_mem_support hm_supp_Mbar)
    have hrad_sup : (I ⊔ b).radical = (I ⊔ bbar).radical := by
      have hm_le_G := maximalIdeal_le_radical_sup_annihilator_of_isArtinian hCofG
      have hMbar_le_G : (I ⊔ bbar).radical ≤ (I ⊔ Module.annihilator R G).radical :=
        ((maximalIdeal.isMaximal R).isPrime.isRadical.radical_le_iff.mpr hIbbar_le_m).trans hm_le_G
      calc (I ⊔ b).radical = (I.radical ⊔ b.radical).radical := Ideal.radical_sup I b
        _ = (I.radical ⊔ (Module.annihilator R G ⊓ bbar).radical).radical := by rw [hrad_b]
        _ = (I ⊔ (Module.annihilator R G ⊓ bbar)).radical := (Ideal.radical_sup I _).symm
        _ = (I ⊔ Module.annihilator R G).radical ⊓ (I ⊔ bbar).radical :=
            radical_sup_inf_eq I (Module.annihilator R G) bbar
        _ = (I ⊔ bbar).radical := inf_eq_right.mpr hMbar_le_G
    let Sbar := R ⧸ (I ⊔ bbar)
    have _ : Nontrivial Sbar := Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hIbbar_le_m)
    let _ : IsLocalRing Sbar := .of_surjective' _ Ideal.Quotient.mk_surjective
    have _ : IsNoetherianRing Sbar :=
      isNoetherianRing_of_surjective R Sbar _ Ideal.Quotient.mk_surjective
    have hle_Sbar : ((k + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim Sbar :=
      hdimMbar ▸ hCofMbar.supportDim_le_ringKrullDim_quotient
    obtain ⟨n, hn_dim⟩ := exists_natCast_of_ne_bot_of_le_ringKrullDim (R := R)
      (ringKrullDim_ne_bot (R := Sbar))
      (ringKrullDim_le_of_surjective _ Ideal.Quotient.mk_surjective)
    obtain ⟨xs, hxs_len, hxs_sop, _⟩ :=
      IsLocalRing.exists_isListSystemOfParameters_of_ringKrullDim_eq hn_dim
    rcases xs with _ | ⟨x₁bar, xs'⟩
    · have hn_pos : 1 ≤ n := by
        have h1 : ((1 : ℕ) : WithBot ℕ∞) ≤ ((n : ℕ) : WithBot ℕ∞) := hn_dim ▸
          (WithBot.coe_le_coe.mpr (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))).trans
            hle_Sbar
        exact_mod_cast h1
      rw [List.length_nil] at hxs_len
      omega
    obtain ⟨x₁, hx₁⟩ := Ideal.Quotient.mk_surjective (I := I ⊔ bbar) x₁bar
    let xsR : List R := xs'.map (Function.surjInv (Ideal.Quotient.mk_surjective (I := I ⊔ bbar)))
    have hxsR_map : xsR.map (Ideal.Quotient.mk (I ⊔ bbar)) = xs' := by
      simp [xsR, List.map_map, Function.comp_def,
        Function.surjInv_eq (Ideal.Quotient.mk_surjective (I := I ⊔ bbar))]
    have hrad_lift : (Ideal.ofList (x₁ :: xsR) ⊔ (I ⊔ bbar)).radical = maximalIdeal R := by
      let π := Ideal.Quotient.mk (I ⊔ bbar)
      have hker_le : RingHom.ker π ≤ Ideal.ofList (x₁ :: xsR) ⊔ (I ⊔ bbar) := by
        rw [Ideal.mk_ker]; exact le_sup_right
      have hmap : (Ideal.ofList (x₁ :: xsR) ⊔ (I ⊔ bbar)).map π = Ideal.ofList (x₁bar :: xs') := by
        rw [Ideal.map_sup, Ideal.map_quotient_self, sup_bot_eq, Ideal.map_ofList, List.map_cons,
          hx₁, hxsR_map]
      have hmap_rad : ((Ideal.ofList (x₁ :: xsR) ⊔ (I ⊔ bbar)).radical).map π =
          (maximalIdeal R).map π := by
        rw [Ideal.map_radical_of_surjective Ideal.Quotient.mk_surjective hker_le, hmap,
          hxs_sop.radical_ofList_eq_maximalIdeal,
          IsLocalRing.map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective]
      have hcomap := congrArg (Ideal.comap π) hmap_rad
      rw [Ideal.comap_map_of_surjective' π Ideal.Quotient.mk_surjective,
        Ideal.comap_map_of_surjective' π Ideal.Quotient.mk_surjective, Ideal.mk_ker,
        sup_eq_left.mpr (le_sup_right.trans Ideal.le_radical),
        sup_eq_left.mpr hIbbar_le_m] at hcomap
      exact hcomap
    have hm_not_ass : maximalIdeal R ∉ associatedPrimes R Mbar := by
      intro hm_ass
      obtain ⟨_, u, hu⟩ := isAssociatedPrime_iff.mp hm_ass
      have hu_ne : u ≠ 0 := fun hu0 ↦ (maximalIdeal.isMaximal R).ne_top
        (by ext r; simp [hu, Submodule.mem_colon_singleton, hu0])
      have hu_tor : u ∈ (maximalIdeal R).powerTorsion Mbar := Ideal.mem_powerTorsion_iff.mpr
        ⟨1, fun a ha ↦ by rwa [pow_one, hu, Submodule.mem_colon_singleton, Submodule.mem_bot] at ha⟩
      rw [powerTorsion_quotient_powerTorsion_eq_bot, Submodule.mem_bot] at hu_tor
      exact hu_ne hu_tor
    have hnot_ass : ∀ p ∈ associatedPrimes R Mbar, ¬ (Ideal.span {x₁} ⊔ Ideal.ofList xsR ≤ p) := by
      intro p hp hle_p
      have hIbbar_le_p : I ⊔ bbar ≤ p := sup_le
        (by simpa [PrimeSpectrum.mem_zeroLocus] using hCofMbar.support_subset hp.mem_support)
        (by dsimp only [bbar]; rw [← Submodule.annihilator_top]; exact hp.annihilator_le)
      have hle_all : Ideal.ofList (x₁ :: xsR) ⊔ (I ⊔ bbar) ≤ p :=
        Ideal.ofList_cons x₁ xsR ▸ sup_le hle_p hIbbar_le_p
      have hp_eq : p = maximalIdeal R := ((maximalIdeal.isMaximal R).eq_of_le hp.isPrime.ne_top
        (hrad_lift ▸ hp.isPrime.isRadical.radical_le_iff.mpr hle_all)).symm
      exact hm_not_ass (hp_eq ▸ hp)
    obtain ⟨b', hb'_mem, hz_not_ass⟩ := exists_add_mem_ideal_notMem_biUnion_prime
      hCofMbar.associatedPrimes_finite (fun _ hp ↦ hp.isPrime) x₁ (Ideal.ofList xsR) hnot_ass
    let z := x₁ + b'
    have hz_m : z ∈ maximalIdeal R :=
      (Ideal.ofList_cons x₁ xsR ▸ le_sup_left.trans (Ideal.le_radical.trans_eq hrad_lift))
        (Submodule.add_mem _ (Submodule.mem_sup_left (Ideal.mem_span_singleton_self x₁))
          (Submodule.mem_sup_right hb'_mem))
    let zbar := Ideal.Quotient.mk (I ⊔ bbar) z
    have hlist_eq : Ideal.ofList (zbar :: xs') = Ideal.ofList (x₁bar :: xs') := by
      rw [Ideal.ofList_cons, Ideal.ofList_cons, ← hxsR_map, ← Ideal.map_ofList]
      have hR_eq : Ideal.span {z} ⊔ Ideal.ofList xsR = Ideal.span {x₁} ⊔ Ideal.ofList xsR := by
        refine le_antisymm (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (Submodule.add_mem _
          (Submodule.mem_sup_left (Ideal.mem_span_singleton_self x₁))
          (Submodule.mem_sup_right hb'_mem))) le_sup_right)
          (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) le_sup_right)
        rw [show x₁ = z - b' by simp [z]]
        exact Submodule.sub_mem _ (Submodule.mem_sup_left (Ideal.mem_span_singleton_self z))
          (Submodule.mem_sup_right hb'_mem)
      rw [show Ideal.span {zbar} = (Ideal.span {z}).map (Ideal.Quotient.mk (I ⊔ bbar)) by
        rw [Ideal.map_span, Set.image_singleton],
        show Ideal.span {x₁bar} = (Ideal.span {x₁}).map (Ideal.Quotient.mk (I ⊔ bbar)) by
        rw [Ideal.map_span, Set.image_singleton, hx₁],
        ← Ideal.map_sup, ← Ideal.map_sup, hR_eq]
    have hzsop : IsLocalRing.IsListSystemOfParameters Sbar (zbar :: xs') := by
      rw [IsLocalRing.isListSystemOfParameters_iff_ofList]
      exact ⟨inferInstance, hlist_eq ▸ hxs_sop.radical_ofList_eq_maximalIdeal,
        by simpa [List.length_cons] using hxs_sop.length_eq_ringKrullDim⟩
    have hSbar_quot : (Sbar ⧸ Ideal.span {zbar}) ≃+* R ⧸ ((I ⊔ Ideal.span {z}) ⊔ bbar) := by
      have hmap : Ideal.span {zbar} = (Ideal.span {z}).map (Ideal.Quotient.mk (I ⊔ bbar)) := by
        rw [Ideal.map_span, Set.image_singleton]
      exact (Ideal.quotEquivOfEq hmap).trans
        ((DoubleQuot.quotQuotEquivQuotSup (I ⊔ bbar) (Ideal.span {z})).trans
          (Ideal.quotEquivOfEq (by ac_rfl)))
    obtain ⟨hntH, hCofH, hdimH⟩ := localCohomology_one_principal_isCofinite_and_dim hCofMbar
      (hdimMbar ▸ WithBot.coe_le_coe.mpr (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)))
      hz_m hz_not_ass
    let H₁ := (localCohomology (Ideal.span {z}) 1).obj (ModuleCat.of R Mbar)
    have hdimH_k : Module.supportDim R H₁ = k :=
      ENat.WithBot.add_one_cancel.mp (by rwa [hdimMbar, Nat.cast_succ] at hdimH)
    have hIH := theorem_2_5_sameUniv k (I ⊔ Ideal.span {z}) H₁ hCofH hdimH_k
    have hregMbar : IsSMulRegular Mbar z :=
      isSMulRegular_of_forall_notMem_associatedPrimes hz_not_ass
    have hH₁_le_Kn : ∀ t : ℕ, Module.annihilator R H₁ ≤
        Module.annihilator R (Submodule.torsionBySet R Mbar ↑(I ^ t)) := fun t ↦ by
      let Kₜ := Submodule.torsionBySet R Mbar ↑(I ^ t)
      have hreg_quot : IsSMulRegular (Mbar ⧸ Kₜ) z := fun u₁ u₂ hu ↦ by
        rw [← sub_eq_zero] at hu ⊢; rw [← smul_sub] at hu
        obtain ⟨u, hu_eq⟩ := Submodule.Quotient.mk_surjective _ (u₁ - u₂)
        rw [← hu_eq] at hu ⊢; rw [← Submodule.Quotient.mk_smul] at hu
        rw [Submodule.Quotient.mk_eq_zero] at hu ⊢
        exact (Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨a, ha⟩ ↦ hregMbar (by
          change z • (a • u) = z • 0
          rw [smul_zero, smul_comm]; exact (Submodule.mem_torsionBySet_iff _ _).mp hu ⟨a, ha⟩)
      let scₜ := Kₜ.mkQ.shortComplexKer
      have hscₜ : scₜ.ShortExact := LinearMap.shortExact_shortComplexKer Kₜ.mkQ_surjective
      have h0_sub : Subsingleton ((localCohomology (Ideal.span {z}) 0).obj scₜ.X₃) := by
        rw [(localCohomology.zeroObjLinearEquiv (Ideal.span {z}) scₜ.X₃).toEquiv.subsingleton_congr]
        exact ⟨fun a b ↦ by
          suffices h0 : ∀ x : (Ideal.span {z}).powerTorsion scₜ.X₃, x = 0 from
            (h0 a).trans (h0 b).symm
          intro x; obtain ⟨r, hr⟩ := Ideal.mem_powerTorsion_iff.mp x.2
          exact Subtype.ext ((hreg_quot.pow r) (by
            change z ^ r • (x : scₜ.X₃) = z ^ r • (0 : scₜ.X₃); rw [smul_zero]
            exact hr (z ^ r)
              (Ideal.span_singleton_pow z r ▸ Ideal.mem_span_singleton_self (z ^ r))))⟩
      have hinj_H₁ : Function.Injective ((localCohomology (Ideal.span {z}) 1).map scₜ.f) := by
        rw [injective_iff_map_eq_zero]
        intro α hα
        obtain ⟨β, hβ⟩ := (localCohomology.function_exact_δ_map_f (Ideal.span {z}) hscₜ 0 α).mp hα
        rw [Subsingleton.elim β 0, map_zero] at hβ; exact hβ.symm
      have hle_sc₁ : Module.annihilator R H₁ ≤
          Module.annihilator R ((localCohomology (Ideal.span {z}) 1).obj scₜ.X₁) := by
        intro r hr; rw [Module.mem_annihilator] at hr ⊢; intro α
        refine hinj_H₁ ?_; rw [map_smul, map_zero]; exact hr _
      let eK : scₜ.X₁ ≃ₗ[R] ModuleCat.of R Kₜ :=
        { toFun := fun x ↦ ⟨x.1, (Submodule.Quotient.mk_eq_zero Kₜ).mp (LinearMap.mem_ker.mp x.2)⟩
          invFun := fun x ↦
            ⟨x.1, LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero Kₜ).mpr x.2)⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hann_eq_K :=
        ((localCohomology (Ideal.span {z}) 1).mapIso eK.toModuleIso).toLinearEquiv.annihilator_eq
      have _ : Module.Finite R Kₜ := hCofMbar.finite_torsionBySet_pow t
      have hregK : IsSMulRegular Kₜ z := hregMbar.of_injective Kₜ.subtype Kₜ.injective_subtype
      rwa [hann_eq_K, annihilator_localCohomology_one_principal_eq hz_m hregK] at hle_sc₁
    have hH₁_eq_bbar : Module.annihilator R H₁ = bbar := by
      refine le_antisymm ?_ (annihilator_le_annihilator_localCohomology_one_principal Mbar z)
      have hle_inf : Module.annihilator R H₁ ≤
          ⨅ t : ℕ, (Submodule.torsionBySet R Mbar ↑(I ^ t)).annihilator :=
        le_iInf fun t ↦ (hH₁_le_Kn t).trans_eq (by ext r; simp [Module.mem_annihilator])
      rw [← Submodule.annihilator_iSup] at hle_inf
      have htop : (⨆ t : ℕ, Submodule.torsionBySet R Mbar ↑(I ^ t)) = ⊤ :=
        hCofMbar.powerTorsion_eq_top
      rwa [htop, Submodule.annihilator_top] at hle_inf
    rw [ringKrullDim_quotient_eq_of_radical_eq hrad_sup,
      ← ringKrullDim_quotient_span_singleton_add_one_of_isListSystemOfParameters hzsop,
      ringKrullDim_eq_of_ringEquiv hSbar_quot, ← hH₁_eq_bbar, hIH]
    exact hdimH.trans (hdimMbar.trans hdim.symm)

/-- **Theorem 2.5 (`arXiv:2307.14513`)**: over a complete Noetherian local ring `(R, 𝔪)`, for any
ideal `I` and any nonzero `I`-cofinite `R`-module `M`,
`ringKrullDim (R ⧸ (I ⊔ Module.annihilator R M)) = Module.supportDim R M`. -/
theorem theorem_2_5 {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] {I : Ideal R} {M : Type v} [AddCommGroup M] [Module R M]
    [Nontrivial M] (hM : IsCofinite R I M) :
    ringKrullDim (R ⧸ (I ⊔ Module.annihilator R M)) = Module.supportDim R M := by
  have _ : Small.{u} M := hM.small
  let e : Shrink.{u} M ≃ₗ[R] M := Shrink.linearEquiv.{u} R M
  have hCof' : IsCofinite R I (Shrink.{u} M) := (isCofinite_iff_of_linearEquiv I e).mpr hM
  have _ : Nontrivial (Shrink.{u} M) := e.toEquiv.nontrivial_congr.mpr ‹_›
  obtain ⟨d, hd⟩ := exists_natCast_of_ne_bot_of_le_ringKrullDim (R := R)
    ((Module.supportDim_ne_bot_iff_nontrivial R (Shrink.{u} M)).mpr ‹_›)
    (Order.krullDim_le_of_strictMono Subtype.val fun _ _ h ↦ h)
  have hmain := theorem_2_5_sameUniv d I (Shrink.{u} M) hCof' hd
  rwa [e.annihilator_eq, Module.supportDim_eq_of_equiv e] at hmain

/-- **Main Introduction Theorem (`arXiv:2307.14513`)**: over a complete Noetherian local ring `R`,
for any ideal `I` and any nonzero `I`-cofinite `R`-module `M`,
`ringKrullDim (R ⧸ (I ⊔ Module.annihilator R M)) = Module.supportDim R M`. -/
theorem intro_theorem {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] {I : Ideal R} {M : Type v} [AddCommGroup M] [Module R M]
    [Nontrivial M] (hM : IsCofinite R I M) :
    ringKrullDim (R ⧸ (I ⊔ Module.annihilator R M)) = Module.supportDim R M :=
  theorem_2_5 hM

/-- **Unconditional answer to the introductory question (`arXiv:2307.14513`)**: over a complete
Noetherian local ring `R`, for any ideal `I` and any (possibly zero) `I`-cofinite `R`-module `M`,
`ringKrullDim (R ⧸ (I ⊔ Module.annihilator R M)) = Module.supportDim R M`. -/
theorem intro_question {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] {I : Ideal R} {M : Type v} [AddCommGroup M] [Module R M]
    (hM : IsCofinite R I M) :
    ringKrullDim (R ⧸ (I ⊔ Module.annihilator R M)) = Module.supportDim R M := by
  by_cases hnt : Nontrivial M
  · exact theorem_2_5 hM
  · have _ : Subsingleton M := not_nontrivial_iff_subsingleton.mp hnt
    exact (ringKrullDim_quotient_sup_annihilator_eq_bot_of_subsingleton I M).2

/-- **Pirmohammadi's special case (`[GP1]`)**: over a complete Noetherian local ring `R`, if `I`
lies in `\mathscr{A}(R)` (`IsCofiniteAbelianIdeal R I`) and `M` is a nonzero `I`-cofinite
`R`-module, then `ringKrullDim (R ⧸ (I ⊔ Module.annihilator R M)) = Module.supportDim R M`. -/
theorem pirmohammadi_corollary {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] {I : Ideal R} (hI : IsCofiniteAbelianIdeal R I)
    {M : Type v} [AddCommGroup M] [Module R M] [Nontrivial M] (hM : IsCofinite R I M) :
    ringKrullDim (R ⧸ (I ⊔ Module.annihilator R M)) = Module.supportDim R M := by
  have _ : Small.{u} M := hM.small
  let e₁ : Shrink.{u} M ≃ₗ[R] M := Shrink.linearEquiv.{u} R M
  have hCof' : IsCofinite R I (Shrink.{u} M) := (isCofinite_iff_of_linearEquiv I e₁).mpr hM
  let Q := Shrink.{u} M ⧸ LinearMap.range (0 : Shrink.{u} M →ₗ[R] Shrink.{u} M)
  have hCofQ : IsCofinite R I Q := (hI hCof' hCof' 0).2
  let e₂ : Q ≃ₗ[R] M := (Submodule.quotEquivOfEqBot _ LinearMap.range_zero).trans e₁
  have _ : Nontrivial Q := e₂.toEquiv.nontrivial_congr.mpr ‹_›
  have hres := theorem_2_5 hCofQ
  rwa [e₂.annihilator_eq, Module.supportDim_eq_of_equiv e₂] at hres

/-- Set-membership form of Pirmohammadi's special case (`[GP1]`, `arXiv:2307.14513` L189):
if `I ∈ isCofiniteAbelianIdeals R` (`\mathscr{A}(R)`) and `M` is a nonzero `I`-cofinite
`R`-module over a complete Noetherian local ring `R`, then
`ringKrullDim (R ⧸ (I ⊔ Module.annihilator R M)) = Module.supportDim R M`. -/
theorem pirmohammadi_corollary_mem {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] {I : Ideal R} (hI : I ∈ isCofiniteAbelianIdeals R)
    {M : Type v} [AddCommGroup M] [Module R M] [Nontrivial M] (hM : IsCofinite R I M) :
    ringKrullDim (R ⧸ (I ⊔ Module.annihilator R M)) = Module.supportDim R M :=
  pirmohammadi_corollary ((mem_isCofiniteAbelianIdeals_iff R).mp hI) hM

/-- Joint positive-dimensional non-vacuity witness for `theorem_2_5`, `intro_theorem`,
`intro_question`, `pirmohammadi_corollary`, and `pirmohammadi_corollary_mem`: over
`R = MvPowerSeries (Fin 2) ℚ`, the proper nonzero prime ideal `I = Ideal.span {MvPowerSeries.X 0}`
lies in `isCofiniteAbelianIdeals R`, and `M = R ⧸ I` is a nonzero `I`-cofinite module of support
dimension `1` satisfying `ringKrullDim (R ⧸ (I ⊔ Module.annihilator R M)) = Module.supportDim R M`.
-/
theorem pirmohammadi_corollary_witness :
    let R := MvPowerSeries (Fin 2) ℚ
    let I : Ideal R := Ideal.span {MvPowerSeries.X 0}
    let M := R ⧸ I
    IsAdicComplete (maximalIdeal R) R ∧
      I ≠ ⊥ ∧ I ≠ ⊤ ∧
      I ∈ isCofiniteAbelianIdeals R ∧
      Nontrivial M ∧
      IsCofinite R I M ∧
      0 < Module.supportDim R M ∧
      Module.supportDim R M = 1 ∧
      ringKrullDim (R ⧸ (I ⊔ Module.annihilator R M)) = Module.supportDim R M := by
  let R := MvPowerSeries (Fin 2) ℚ
  let I : Ideal R := Ideal.span {MvPowerSeries.X 0}
  let M := R ⧸ I
  have _ : IsRegularLocalRing R := MvPowerSeries.isRegularLocalRing_rat 2
  have hcomp : IsAdicComplete (maximalIdeal R) R := by
    have : IsAdicComplete (maximalIdeal ℚ) ℚ := by
      rw [IsLocalRing.maximalIdeal_eq_bot]
      exact IsAdicComplete.bot (R := ℚ) ℚ
    exact MvPowerSeries.isAdicComplete_maximalIdeal
  have hx0_ne : (MvPowerSeries.X (0 : Fin 2) : R) ≠ 0 := fun h ↦ by
    simpa using congrArg (MvPowerSeries.coeff (Finsupp.single 0 1)) h
  have hI_ne_bot : I ≠ ⊥ := fun hbot ↦
    hx0_ne ((Submodule.mem_bot R).mp (hbot ▸ Ideal.mem_span_singleton_self _))
  have hI_prime : I.IsPrime := MvPowerSeries.isPrime_span_X ℚ 0
  have hI_ne_top : I ≠ ⊤ := hI_prime.ne_top
  have hreg : IsSMulRegular R (MvPowerSeries.X (0 : Fin 2)) :=
    fun _ _ h ↦ mul_left_cancel₀ hx0_ne h
  have hI_mem : I ∈ isCofiniteAbelianIdeals R :=
    span_singleton_mem_isCofiniteAbelianIdeals_of_isSMulRegular hreg
  have _ : Nontrivial M := Ideal.Quotient.nontrivial_iff.mpr hI_ne_top
  have hCof : IsCofinite R I M :=
    isCofinite_of_finite (by rw [Module.support_quotient_ideal])
  have hdim_quot : ringKrullDim (R ⧸ I) = 1 := by
    refine le_antisymm ?_ ?_
    · rw [ringKrullDim, Order.krullDim]
      refine iSup_le fun l ↦ ?_
      have hbot_lt : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) <
          PrimeSpectrum.comap (Ideal.Quotient.mk I) (l 0) := by
        refine lt_of_le_of_ne bot_le fun h ↦ hI_ne_bot (le_bot_iff.mp ?_)
        have hle : I ≤ (PrimeSpectrum.comap (Ideal.Quotient.mk I) (l 0)).asIdeal :=
          (Ideal.mk_ker (I := I)).symm.le.trans (Ideal.comap_mono bot_le)
        exact hle.trans_eq (congrArg PrimeSpectrum.asIdeal h).symm
      have hinj : Function.Injective (PrimeSpectrum.comap (Ideal.Quotient.mk I)) :=
        (PrimeSpectrum.isClosedEmbedding_comap_of_surjective (R ⧸ I) (Ideal.Quotient.mk I)
          Ideal.Quotient.mk_surjective).injective
      let g : PrimeSpectrum (R ⧸ I) → PrimeSpectrum R :=
        PrimeSpectrum.comap (Ideal.Quotient.mk I)
      have hg_mono : StrictMono g := fun a b h ↦
        lt_of_le_of_ne (show g a ≤ g b from Ideal.comap_mono h.le) fun heq ↦ h.ne (hinj heq)
      let l' : LTSeries (PrimeSpectrum R) :=
        { length := l.length + 1
          toFun := Fin.cons ⟨⊥, Ideal.isPrime_bot⟩ (fun i ↦ g (l i))
          step := fun i ↦ by
            refine Fin.cases ?_ (fun j ↦ ?_) i
            · exact hbot_lt
            · exact hg_mono (l.step j) }
      have hlen : ((l.length + 1 : ℕ) : WithBot ℕ∞) ≤ 2 :=
        (Order.LTSeries.length_le_krullDim l').trans_eq (MvPowerSeries.ringKrullDim_rat 2)
      have hl : l.length + 1 ≤ 2 := by exact_mod_cast hlen
      exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (by omega))
    · have _ : IsDomain M := Ideal.Quotient.isDomain I
      have _ : IsLocalRing M := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
      let p₀ : PrimeSpectrum M := ⟨⊥, Ideal.isPrime_bot⟩
      let p₁ : PrimeSpectrum M := IsLocalRing.closedPoint M
      have hx1_m : Ideal.Quotient.mk I (MvPowerSeries.X 1) ∈ maximalIdeal M := by
        rw [← IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
        exact Ideal.mem_map_of_mem _ (MvPowerSeries.X_mem_maximalIdeal ℚ 1)
      have hx1_ne : Ideal.Quotient.mk I (MvPowerSeries.X 1) ≠ 0 := fun h0 ↦
        MvPowerSeries.X_notMem_span_X_of_ne (R := ℚ) (by decide : (1 : Fin 2) ≠ 0)
          ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
      have hlt : p₀ < p₁ := lt_of_le_of_ne bot_le fun h ↦ hx1_ne <| by
        have h0 : Ideal.Quotient.mk I (MvPowerSeries.X 1) ∈ (⊥ : Ideal M) := by
          rw [show (⊥ : Ideal M) = p₀.asIdeal from rfl, h]
          exact hx1_m
        exact Ideal.mem_bot.mp h0
      let l : LTSeries (PrimeSpectrum M) :=
        { length := 1
          toFun := ![p₀, p₁]
          step := fun i ↦ by fin_cases i; exact hlt }
      simpa [l, ringKrullDim, Order.krullDim] using
        le_iSup (fun t : LTSeries (PrimeSpectrum M) ↦ (t.length : WithBot ℕ∞)) l
  have hdim_M : Module.supportDim R M = 1 := by
    rw [Module.supportDim_quotient_eq_ringKrullDim]
    exact hdim_quot
  have h0_lt : 0 < Module.supportDim R M := by
    rw [hdim_M]
    exact WithBot.coe_lt_coe.mpr (zero_lt_one' ℕ∞)
  exact ⟨hcomp, hI_ne_bot, hI_ne_top, hI_mem, ‹_›, hCof, h0_lt, hdim_M,
    pirmohammadi_corollary_mem hI_mem hCof⟩

end MainTheorems

end Papers.arxiv_2307_14513
