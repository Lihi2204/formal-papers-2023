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
public import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.RingTheory.Support

import PaperLib.RingTheory.KrullDimension.ModuleSupport
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Ext.Finite
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Regular.SMul
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Operations
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap

/-!
# Cofinite Modules, Category Closure, and Associated-Prime Finiteness

Definitions and structural properties for `I`-cofinite modules over commutative rings from the
introduction and Section 2 of Majid Rahro Zargar and Ghader Ghasemi,
*On the dimension of cofinite modules* (`arXiv:2307.14513`).

## Main declarations

- `Papers.«arxiv-2307.14513».IsCofinite`: Hartshorne `I`-cofiniteness of an `R`-module `M`.
- `Papers.«arxiv-2307.14513».isCofiniteObjectProperty`,
  `Papers.«arxiv-2307.14513».IsCofiniteAbelianIdeal`,
  `Papers.«arxiv-2307.14513».isCofiniteAbelianIdeals`: `\mathscr{C}(R, I)_{cof}` and
  `\mathscr{A}(R)`.
- `Papers.«arxiv-2307.14513».isCofinite_iff_of_sameUniv`,
  `Papers.«arxiv-2307.14513».isCofinite_iff_of_small`,
  `Papers.«arxiv-2307.14513».isCofinite_iff_of_linearEquiv`,
  `Papers.«arxiv-2307.14513».isCofinite_iff_of_ringEquiv`: universe and equivalence transfer.
- `Papers.«arxiv-2307.14513».IsCofinite.powerTorsion_eq_top`,
  `Papers.«arxiv-2307.14513».IsCofinite.finite_torsionBySet_pow`,
  `Papers.«arxiv-2307.14513».IsCofinite.associatedPrimes_finite`,
  `Papers.«arxiv-2307.14513».IsCofinite.small`: torsion, `Ass` finiteness, and `u`-smallness.
- `Papers.«arxiv-2307.14513».isCofinite_third_of_shortExact`,
  `Papers.«arxiv-2307.14513».isCofinite_first_of_shortExact`,
  `Papers.«arxiv-2307.14513».isCofinite_second_of_shortExact`,
  `Papers.«arxiv-2307.14513».isCofinite_prod_iff`,
  `Papers.«arxiv-2307.14513».IsCofiniteAbelianIdeal.ker_and_coker`: exact, product, and
  universe-polymorphic kernel/cokernel closure.
- `Papers.«arxiv-2307.14513».isCofinite_bot_iff_finite`,
  `Papers.«arxiv-2307.14513».bot_mem_isCofiniteAbelianIdeals`,
  `Papers.«arxiv-2307.14513».isCofinite_span_singleton_iff_of_isSMulRegular`,
  `Papers.«arxiv-2307.14513».span_singleton_mem_isCofiniteAbelianIdeals_of_isSMulRegular`:
  membership of `⊥` and regular principal ideals in `\mathscr{A}(R)`.
- `Papers.«arxiv-2307.14513».exists_add_mem_ideal_notMem_biUnion_prime`,
  `Papers.«arxiv-2307.14513».radical_annihilator_of_shortExact`,
  `Papers.«arxiv-2307.14513».IsCofinite.supportDim_le_ringKrullDim_quotient`.

## Source correspondence

- `main.tex`, Introduction (L175–183) and Section 2 (L208–244).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2307_14513

open CategoryTheory CategoryTheory.Abelian

section Definitions

universe u v

/-- An `R`-module `M` is `I`-cofinite in the sense of Hartshorne if `Module.support R M ⊆ V(I)`
and `Ext^i_R(R ⧸ I, M)` is a finitely generated `R`-module for every `i : ℕ`. -/
@[expose]
def IsCofinite (R : Type u) [CommRing R] (I : Ideal R)
    (M : Type v) [AddCommGroup M] [Module R M] : Prop :=
  have : Small.{max u v} R := small_max.{v} R
  Module.support R M ⊆ PrimeSpectrum.zeroLocus (I : Set R) ∧
    ∀ i : ℕ, Module.Finite R
      (Ext (ModuleCat.of R (ULift.{v, u} (R ⧸ I))) (ModuleCat.of R (ULift.{u, v} M)) i)

/-- Equational unfolding of `IsCofinite`. -/
theorem isCofinite_def (R : Type u) [CommRing R] (I : Ideal R)
    (M : Type v) [AddCommGroup M] [Module R M] :
    IsCofinite R I M =
      (have : Small.{max u v} R := small_max.{v} R
      Module.support R M ⊆ PrimeSpectrum.zeroLocus (I : Set R) ∧
        ∀ i : ℕ, Module.Finite R
          (Ext (ModuleCat.of R (ULift.{v, u} (R ⧸ I))) (ModuleCat.of R (ULift.{u, v} M)) i)) :=
  rfl

/-- Characterization of `IsCofinite R I M`. -/
@[simp, grind =]
theorem isCofinite_iff (R : Type u) [CommRing R] (I : Ideal R)
    (M : Type v) [AddCommGroup M] [Module R M] :
    IsCofinite R I M ↔
      Module.support R M ⊆ PrimeSpectrum.zeroLocus (I : Set R) ∧
        (have : Small.{max u v} R := small_max.{v} R
        ∀ i : ℕ, Module.Finite R
          (Ext (ModuleCat.of R (ULift.{v, u} (R ⧸ I))) (ModuleCat.of R (ULift.{u, v} M)) i)) :=
  Iff.rfl

/-- The subcategory `\mathscr{C}(R, I)_{cof}` of `I`-cofinite `R`-modules, represented as an
`ObjectProperty` on `ModuleCat.{u} R`. -/
@[expose]
def isCofiniteObjectProperty (R : Type u) [CommRing R] (I : Ideal R) :
    ObjectProperty (ModuleCat.{u} R) :=
  fun M ↦ IsCofinite R I M

/-- Characterization of membership in `isCofiniteObjectProperty`. -/
@[simp, grind =]
theorem isCofiniteObjectProperty_iff (R : Type u) [CommRing R] (I : Ideal R)
    (M : ModuleCat.{u} R) :
    isCofiniteObjectProperty R I M ↔ IsCofinite R I M :=
  Iff.rfl

/-- An ideal `I` of `R` belongs to `\mathscr{A}(R)` (`IsCofiniteAbelianIdeal`) if for every
`R`-linear map `f : M →ₗ[R] N` between `I`-cofinite `R`-modules, both `LinearMap.ker f` and the
cokernel `N ⧸ LinearMap.range f` are `I`-cofinite. -/
@[expose]
def IsCofiniteAbelianIdeal (R : Type u) [CommRing R] (I : Ideal R) : Prop :=
  ∀ {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N],
    IsCofinite R I M → IsCofinite R I N → ∀ f : M →ₗ[R] N,
      IsCofinite R I (LinearMap.ker f) ∧ IsCofinite R I (N ⧸ LinearMap.range f)

/-- Equational unfolding of `IsCofiniteAbelianIdeal`. -/
theorem isCofiniteAbelianIdeal_def (R : Type u) [CommRing R] (I : Ideal R) :
    IsCofiniteAbelianIdeal R I =
      (∀ {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N],
        IsCofinite R I M → IsCofinite R I N → ∀ f : M →ₗ[R] N,
          IsCofinite R I (LinearMap.ker f) ∧ IsCofinite R I (N ⧸ LinearMap.range f)) :=
  rfl

/-- Characterization of `IsCofiniteAbelianIdeal`. -/
@[simp, grind =]
theorem isCofiniteAbelianIdeal_iff (R : Type u) [CommRing R] (I : Ideal R) :
    IsCofiniteAbelianIdeal R I ↔
      ∀ {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N],
        IsCofinite R I M → IsCofinite R I N → ∀ f : M →ₗ[R] N,
          IsCofinite R I (LinearMap.ker f) ∧ IsCofinite R I (N ⧸ LinearMap.range f) :=
  Iff.rfl

/-- The class `\mathscr{A}(R)` of ideals `I` for which `\mathscr{C}(R, I)_{cof}` is closed under
kernels and cokernels. -/
@[expose]
def isCofiniteAbelianIdeals (R : Type u) [CommRing R] : Set (Ideal R) :=
  {I : Ideal R | IsCofiniteAbelianIdeal R I}

/-- Membership characterization for `isCofiniteAbelianIdeals`. -/
@[simp, grind =]
theorem mem_isCofiniteAbelianIdeals_iff (R : Type u) [CommRing R] {I : Ideal R} :
    I ∈ isCofiniteAbelianIdeals R ↔ IsCofiniteAbelianIdeal R I :=
  Iff.rfl

end Definitions

section EquivalenceTransfer

universe u v w t

private noncomputable def uliftExtLinearEquiv (R : Type u) [CommRing R] [Small.{v} R]
    (X Y : ModuleCat.{v} R) (i : ℕ) :
    let _ : Small.{max v w} R := small_lift.{u, w, v} R
    Ext X Y i ≃ₗ[R] Ext ((ModuleCat.uliftFunctor.{w, v} R).obj X)
      ((ModuleCat.uliftFunctor.{w, v} R).obj Y) i := by
  intro _
  let F := ModuleCat.uliftFunctor.{w, v} R
  refine LinearEquiv.ofBijective (F.mapExtLinearMap R X Y i) ?_
  exact Functor.mapExt_bijective_of_preservesProjectiveObjects F X Y i

/-- Over `[Small.{v} R]`, `IsCofinite R I M` is equivalent to `Module.support R M ⊆ V(I)`
together with `Module.Finite R (Ext (ModuleCat.of R (Shrink.{v} (R ⧸ I))) (ModuleCat.of R M) i)`
for every `i : ℕ`. -/
theorem isCofinite_iff_of_small {R : Type u} [CommRing R] [Small.{v} R] (I : Ideal R)
    (M : Type v) [AddCommGroup M] [Module R M] :
    IsCofinite R I M ↔
      Module.support R M ⊆ PrimeSpectrum.zeroLocus (I : Set R) ∧
        ∀ i : ℕ, Module.Finite R
          (Ext (ModuleCat.of R (Shrink.{v} (R ⧸ I))) (ModuleCat.of R M) i) := by
  rw [isCofinite_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  have : Small.{max v u} R := small_lift.{u, u, v} R
  have e₁ := uliftExtLinearEquiv.{u, v, u} R (ModuleCat.of R (Shrink.{v} (R ⧸ I)))
    (ModuleCat.of R M) i
  let eX : (ModuleCat.uliftFunctor.{u, v} R).obj (ModuleCat.of R (Shrink.{v} (R ⧸ I))) ≅
      ModuleCat.of R (ULift.{v, u} (R ⧸ I)) :=
    ((ULift.moduleEquiv (R := R) (M := Shrink.{v} (R ⧸ I))).trans
      ((Shrink.linearEquiv.{v} R (R ⧸ I)).trans
        (ULift.moduleEquiv (R := R) (M := R ⧸ I)).symm)).toModuleIso
  let eY : (ModuleCat.uliftFunctor.{u, v} R).obj (ModuleCat.of R M) ≅
      ModuleCat.of R (ULift.{u, v} M) :=
    (LinearEquiv.refl R (ULift.{u, v} M)).toModuleIso
  have : Small.{max u v} R := small_max.{v} R
  have e₂ := TauCeti.extLinearEquivOfIso R eX eY i
  exact ⟨fun _ ↦ Module.Finite.equiv (e₁.trans e₂).symm,
    fun _ ↦ Module.Finite.equiv (e₁.trans e₂)⟩

/-- When `R` and `M` live in the same universe `u`, `IsCofinite R I M` is equivalent to
`Module.support R M ⊆ V(I)` and
`Module.Finite R (Ext (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R M) i)` for every `i : ℕ`. -/
theorem isCofinite_iff_of_sameUniv {R : Type u} [CommRing R] (I : Ideal R)
    (M : Type u) [AddCommGroup M] [Module R M] :
    IsCofinite R I M ↔
      Module.support R M ⊆ PrimeSpectrum.zeroLocus (I : Set R) ∧
        ∀ i : ℕ, Module.Finite R
          (Ext (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R M) i) := by
  rw [isCofinite_iff_of_small]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  let eX : ModuleCat.of R (Shrink.{u} (R ⧸ I)) ≅ ModuleCat.of R (R ⧸ I) :=
    (Shrink.linearEquiv.{u} R (R ⧸ I)).toModuleIso
  have e := TauCeti.extLinearEquivOfIso R eX (Iso.refl (ModuleCat.of R M)) i
  exact ⟨fun _ ↦ Module.Finite.equiv e, fun _ ↦ Module.Finite.equiv e.symm⟩

private theorem isCofinite_iff_of_linearEquiv_aux {R : Type u} [CommRing R] (I : Ideal R)
    {M : Type v} [AddCommGroup M] [Module R M] {N : Type w} [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) :
    Module.support R M = Module.support R N ∧
      ∀ i : ℕ,
        (have : Small.{max u v} R := small_max.{v} R
        have : Small.{max u w} R := small_max.{w} R
        Nonempty
          (Ext (ModuleCat.of R (ULift.{v, u} (R ⧸ I))) (ModuleCat.of R (ULift.{u, v} M)) i ≃ₗ[R]
           Ext (ModuleCat.of R (ULift.{w, u} (R ⧸ I))) (ModuleCat.of R (ULift.{u, w} N)) i)) := by
  refine ⟨?_, fun i ↦ ?_⟩
  · ext p
    simp only [Module.mem_support_iff']
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨e m, fun a ha h0 ↦ hm a ha ?_⟩
      apply e.injective
      simpa [map_smul] using h0
    · rintro ⟨n, hn⟩
      refine ⟨e.symm n, fun a ha h0 ↦ hn a ha ?_⟩
      apply e.symm.injective
      simpa [map_smul] using h0
  · have : Small.{max u v} R := small_max.{v} R
    have : Small.{max u w} R := small_max.{w} R
    have : Small.{max (max u v) w} R := small_max.{max v w} R
    have eM := uliftExtLinearEquiv.{u, max u v, max (max u v) w} R
      (ModuleCat.of R (ULift.{v, u} (R ⧸ I))) (ModuleCat.of R (ULift.{u, v} M)) i
    have eN := uliftExtLinearEquiv.{u, max u w, max (max u v) w} R
      (ModuleCat.of R (ULift.{w, u} (R ⧸ I))) (ModuleCat.of R (ULift.{u, w} N)) i
    let eX : (ModuleCat.uliftFunctor.{max (max u v) w, max u v} R).obj
        (ModuleCat.of R (ULift.{v, u} (R ⧸ I))) ≅
        (ModuleCat.uliftFunctor.{max (max u v) w, max u w} R).obj
          (ModuleCat.of R (ULift.{w, u} (R ⧸ I))) :=
      ((ULift.moduleEquiv (R := R)).trans
        ((ULift.moduleEquiv (R := R)).trans
          ((ULift.moduleEquiv (R := R)).symm.trans
            (ULift.moduleEquiv (R := R)).symm))).toModuleIso
    let eY : (ModuleCat.uliftFunctor.{max (max u v) w, max u v} R).obj
        (ModuleCat.of R (ULift.{u, v} M)) ≅
        (ModuleCat.uliftFunctor.{max (max u v) w, max u w} R).obj
          (ModuleCat.of R (ULift.{u, w} N)) :=
      ((ULift.moduleEquiv (R := R)).trans
        ((ULift.moduleEquiv (R := R)).trans
          (e.trans
            ((ULift.moduleEquiv (R := R)).symm.trans
              (ULift.moduleEquiv (R := R)).symm)))).toModuleIso
    have hiso := TauCeti.extLinearEquivOfIso R eX eY i
    exact ⟨eM.trans (hiso.trans eN.symm)⟩

/-- Any `R`-linear equivalence `M ≃ₗ[R] N` (even across distinct universes) preserves and
reflects `IsCofinite R I`. -/
theorem isCofinite_iff_of_linearEquiv {R : Type u} [CommRing R] (I : Ideal R)
    {M : Type v} [AddCommGroup M] [Module R M] {N : Type w} [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) : IsCofinite R I M ↔ IsCofinite R I N := by
  obtain ⟨hsupp, he⟩ := isCofinite_iff_of_linearEquiv_aux I e
  rw [isCofinite_iff, isCofinite_iff, hsupp]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  obtain ⟨eᵢ⟩ := he i
  exact ⟨fun _ ↦ Module.Finite.equiv eᵢ, fun _ ↦ Module.Finite.equiv eᵢ.symm⟩

/-- `ULift` preserves and reflects `IsCofinite R I`. -/
theorem isCofinite_iff_of_ulift {R : Type u} [CommRing R] (I : Ideal R)
    (M : Type v) [AddCommGroup M] [Module R M] :
    IsCofinite R I (ULift.{w, v} M) ↔ IsCofinite R I M :=
  isCofinite_iff_of_linearEquiv I (ULift.moduleEquiv (R := R) (M := M))

private noncomputable def restrictScalarsExtHom {R : Type u} {S : Type t} [CommRing R] [CommRing S]
    (e : R ≃+* S) [Small.{w} R] [Small.{w} S] (X Y : ModuleCat.{w} S) (i : ℕ) :
    Ext X Y i →ₛₗ[(e.symm : S →+* R)]
      Ext ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u, t, w} e).functor.obj X)
        ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u, t, w} e).functor.obj Y) i where
  toAddHom := (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u, t, w} e).functor.mapExtAddHom
    X Y i
  map_smul' s α := by
    let eqv := ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u, t, w} e
    change (eqv.functor.mapExtAddHom X Y i) (s • α) =
      e.symm s • (eqv.functor.mapExtAddHom X Y i α)
    rw [Ext.smul_eq_comp_mk₀, Ext.smul_eq_comp_mk₀]
    simp only [Functor.mapExtAddHom_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
    congr 2
    ext x
    let x' : Y := x
    change s • x' = e (e.symm s) • x'
    rw [e.apply_symm_apply]

private lemma restrictScalarsExtHom_bijective {R : Type u} {S : Type t} [CommRing R] [CommRing S]
    (e : R ≃+* S) [Small.{w} R] [Small.{w} S] (X Y : ModuleCat.{w} S) (i : ℕ) :
    Function.Bijective (restrictScalarsExtHom e X Y i) := by
  let eqv := ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u, t, w} e
  have : eqv.functor.PreservesProjectiveObjects := inferInstance
  exact Functor.mapExt_bijective_of_preservesProjectiveObjects eqv.functor X Y i

/-- Any bijective semilinear map `f : M →ₛₗ[(e : R →+* S)] N` over a ring isomorphism
`e : R ≃+* S` preserves and reflects `IsCofinite`
(`IsCofinite R I M ↔ IsCofinite S (I.map e) N`). -/
theorem isCofinite_iff_of_ringEquiv {R : Type u} {S : Type t} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) {M : Type v} [AddCommGroup M] [Module R M]
    {N : Type w} [AddCommGroup N] [Module S N] (f : M →ₛₗ[(e : R →+* S)] N)
    (hf : Function.Bijective f) :
    IsCofinite R I M ↔ IsCofinite S (I.map (e : R →+* S)) N := by
  let fEquiv : M ≃ N := Equiv.ofBijective f hf
  have hfn (n : N) : f (fEquiv.symm n) = n := fEquiv.apply_symm_apply n
  have hsupp : Module.support R M ⊆ PrimeSpectrum.zeroLocus (I : Set R) ↔
      Module.support S N ⊆ PrimeSpectrum.zeroLocus ((I.map (e : R →+* S) : Ideal S) : Set S) := by
    let pMap : PrimeSpectrum S → PrimeSpectrum R := PrimeSpectrum.comap (e : R →+* S)
    let pMapInv : PrimeSpectrum R → PrimeSpectrum S := PrimeSpectrum.comap (e.symm : S →+* R)
    have hpMap_left (p : PrimeSpectrum R) : pMap (pMapInv p) = p := by
      ext x
      change x ∈ Ideal.comap (e : R →+* S) (Ideal.comap (e.symm : S →+* R) p.asIdeal) ↔
        x ∈ p.asIdeal
      simp
    have hmem (q : PrimeSpectrum S) :
        q ∈ Module.support S N ↔ pMap q ∈ Module.support R M := by
      simp only [Module.mem_support_iff']
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨fEquiv.symm n, fun r hr h0 ↦ hn (e r) ?_ ?_⟩
        · simpa [pMap, Ideal.mem_comap] using hr
        · have := congrArg f h0
          rw [f.map_smulₛₗ, hfn n, f.map_zero] at this
          exact this
      · rintro ⟨m, hm⟩
        refine ⟨f m, fun s hs h0 ↦ hm (e.symm s) ?_ ?_⟩
        · intro hmem
          dsimp only [pMap] at hmem
          rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] at hmem
          exact hs (by simpa using hmem)
        · apply hf.injective
          have hs0 : f (e.symm s • m) = e (e.symm s) • f m := f.map_smulₛₗ (e.symm s) m
          rw [e.apply_symm_apply] at hs0
          rw [hs0, h0, f.map_zero]
    constructor
    · intro h q hq
      have hp : pMap q ∈ PrimeSpectrum.zeroLocus (I : Set R) := h ((hmem q).mp hq)
      rw [PrimeSpectrum.mem_zeroLocus] at hp ⊢
      exact Ideal.map_le_iff_le_comap.mpr hp
    · intro h p hp
      have hq : pMapInv p ∈ Module.support S N :=
        (hmem (pMapInv p)).mpr (by rw [hpMap_left]; exact hp)
      have hle := h hq
      rw [PrimeSpectrum.mem_zeroLocus] at hle ⊢
      intro r hr
      have h1 : e r ∈ (pMapInv p).asIdeal := hle (Ideal.mem_map_of_mem _ hr)
      simpa [pMapInv, Ideal.mem_comap] using h1
  rw [← isCofinite_iff_of_ulift.{u, v, max (max u t) (max v w)} I M,
    ← isCofinite_iff_of_ulift.{t, w, max (max u t) (max v w)} (I.map (e : R →+* S)) N]
  have : Small.{max (max u t) (max v w)} R := small_max.{max t (max v w)} R
  have : Small.{max (max u t) (max v w)} S := small_max.{max u (max v w)} S
  rw [isCofinite_iff_of_small.{u, max (max u t) (max v w)},
    isCofinite_iff_of_small.{t, max (max u t) (max v w)}]
  have hsupp_ulift : Module.support R (ULift.{max (max u t) (max v w), v} M) ⊆
        PrimeSpectrum.zeroLocus (I : Set R) ↔
      Module.support S (ULift.{max (max u t) (max v w), w} N) ⊆
        PrimeSpectrum.zeroLocus ((I.map (e : R →+* S) : Ideal S) : Set S) := by
    rw [(isCofinite_iff_of_linearEquiv_aux I (ULift.moduleEquiv (R := R) (M := M))).1,
      (isCofinite_iff_of_linearEquiv_aux (I.map (e : R →+* S))
        (ULift.moduleEquiv (R := S) (M := N))).1]
    exact hsupp
  rw [hsupp_ulift]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  let Rs := (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u, t,
    max (max u t) (max v w)} e).functor
  let hExt := restrictScalarsExtHom e
    (ModuleCat.of S (Shrink.{max (max u t) (max v w)} (S ⧸ I.map (e : R →+* S))))
    (ModuleCat.of S (ULift.{max (max u t) (max v w), w} N)) i
  have hExt_bij := restrictScalarsExtHom_bijective e
    (ModuleCat.of S (Shrink.{max (max u t) (max v w)} (S ⧸ I.map (e : R →+* S))))
    (ModuleCat.of S (ULift.{max (max u t) (max v w), w} N)) i
  let qFwd : (R ⧸ I) →+* (S ⧸ I.map (e : R →+* S)) :=
    Ideal.Quotient.lift I ((Ideal.Quotient.mk (I.map (e : R →+* S))).comp (e : R →+* S))
      fun r hr ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr)
  let qInv : (S ⧸ I.map (e : R →+* S)) →+* (R ⧸ I) :=
    Ideal.Quotient.lift (I.map (e : R →+* S)) ((Ideal.Quotient.mk I).comp (e.symm : S →+* R))
      fun s hs ↦ by
        obtain ⟨r, hr, rfl⟩ := (Ideal.mem_map_iff_of_surjective (e : R →+* S) e.surjective).mp hs
        simpa [Ideal.Quotient.eq_zero_iff_mem] using hr
  let hQ : (R ⧸ I) ≃+* (S ⧸ I.map (e : R →+* S)) :=
    { toFun := qFwd
      invFun := qInv
      left_inv := fun x ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
        simp [qFwd, qInv]
      right_inv := fun y ↦ by
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
        simp [qFwd, qInv]
      map_mul' := qFwd.map_mul
      map_add' := qFwd.map_add }
  have hQ_smul (r : R) (a : R ⧸ I) : hQ (r • a) = e r • hQ a := by
    obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective a
    change hQ (Ideal.Quotient.mk I r * Ideal.Quotient.mk I r₁) =
      Ideal.Quotient.mk (I.map (e : R →+* S)) (e r) * hQ (Ideal.Quotient.mk I r₁)
    rw [map_mul]
    have hmk : hQ (Ideal.Quotient.mk I r) = Ideal.Quotient.mk (I.map (e : R →+* S)) (e r) := by
      change qFwd (Ideal.Quotient.mk I r) = _
      exact Ideal.Quotient.lift_mk I _ _
    rw [hmk]
  let shR := Shrink.linearEquiv.{max (max u t) (max v w)} R (R ⧸ I)
  let shS := Shrink.linearEquiv.{max (max u t) (max v w)} S (S ⧸ I.map (e : R →+* S))
  let eX : ModuleCat.of R (Shrink.{max (max u t) (max v w)} (R ⧸ I)) ≅
      Rs.obj (ModuleCat.of S (Shrink.{max (max u t) (max v w)} (S ⧸ I.map (e : R →+* S)))) :=
    let g : Shrink.{max (max u t) (max v w)} (R ⧸ I) ≃ₗ[R]
        Rs.obj (ModuleCat.of S (Shrink.{max (max u t) (max v w)} (S ⧸ I.map (e : R →+* S)))) :=
      { toAddEquiv := shR.toAddEquiv.trans (hQ.toAddEquiv.trans shS.symm.toAddEquiv)
        map_smul' := fun r x ↦ by
          change shS.symm (hQ (shR (r • x))) = e r • shS.symm (hQ (shR x))
          rw [shR.map_smul, hQ_smul, ← shS.symm.map_smul] }
    g.toModuleIso
  let eY : ModuleCat.of R (ULift.{max (max u t) (max v w), v} M) ≅
      Rs.obj (ModuleCat.of S (ULift.{max (max u t) (max v w), w} N)) :=
    let g : ULift.{max (max u t) (max v w), v} M ≃ₗ[R]
        Rs.obj (ModuleCat.of S (ULift.{max (max u t) (max v w), w} N)) :=
      { toFun := fun x ↦ ULift.up (f x.down)
        invFun := fun y ↦ ULift.up (fEquiv.symm y.down)
        left_inv := fun ⟨x⟩ ↦ ULift.ext (fEquiv.left_inv x)
        right_inv := fun ⟨y⟩ ↦ ULift.ext (fEquiv.right_inv y)
        map_add' := fun ⟨x⟩ ⟨y⟩ ↦ ULift.ext (f.map_add x y)
        map_smul' := fun r ⟨x⟩ ↦ ULift.ext (f.map_smulₛₗ r x) }
    g.toModuleIso
  let eR := TauCeti.extLinearEquivOfIso R eX eY i
  let hExtEquiv := Equiv.ofBijective hExt hExt_bij
  let total : Ext (ModuleCat.of R (Shrink.{max (max u t) (max v w)} (R ⧸ I)))
        (ModuleCat.of R (ULift.{max (max u t) (max v w), v} M)) i →ₛₗ[(e : R →+* S)]
      Ext (ModuleCat.of S (Shrink.{max (max u t) (max v w)} (S ⧸ I.map (e : R →+* S))))
        (ModuleCat.of S (ULift.{max (max u t) (max v w), w} N)) i :=
    { toFun := fun x ↦ hExtEquiv.symm (eR x)
      map_add' := fun x y ↦ hExt_bij.injective (by
        have h1 : hExt (hExtEquiv.symm (eR (x + y))) = eR (x + y) :=
          hExtEquiv.apply_symm_apply (eR (x + y))
        have h2 : hExt (hExtEquiv.symm (eR x)) = eR x :=
          hExtEquiv.apply_symm_apply (eR x)
        have h3 : hExt (hExtEquiv.symm (eR y)) = eR y :=
          hExtEquiv.apply_symm_apply (eR y)
        change hExt (hExtEquiv.symm (eR (x + y))) =
          hExt (hExtEquiv.symm (eR x) + hExtEquiv.symm (eR y))
        rw [hExt.map_add, h1, h2, h3, eR.map_add])
      map_smul' := fun r x ↦ hExt_bij.injective (by
        have h1 : hExt (hExtEquiv.symm (eR (r • x))) = eR (r • x) :=
          hExtEquiv.apply_symm_apply (eR (r • x))
        have h2 : hExt (hExtEquiv.symm (eR x)) = eR x :=
          hExtEquiv.apply_symm_apply (eR x)
        change hExt (hExtEquiv.symm (eR (r • x))) =
          hExt (e r • hExtEquiv.symm (eR x))
        rw [h1, hExt.map_smulₛₗ, h2, eR.map_smul]
        simp [RingEquiv.symm_apply_apply]) }
  have htotal_surj : Function.Surjective total := fun y ↦
    ⟨eR.symm (hExt y), by simp [total, hExtEquiv]⟩
  let totalInv : Ext (ModuleCat.of S (Shrink.{max (max u t) (max v w)} (S ⧸ I.map (e : R →+* S))))
        (ModuleCat.of S (ULift.{max (max u t) (max v w), w} N)) i →ₛₗ[(e.symm : S →+* R)]
      Ext (ModuleCat.of R (Shrink.{max (max u t) (max v w)} (R ⧸ I)))
        (ModuleCat.of R (ULift.{max (max u t) (max v w), v} M)) i :=
    eR.symm.toLinearMap.comp hExt
  have htotalInv_surj : Function.Surjective totalInv :=
    eR.symm.surjective.comp hExt_bij.surjective
  exact ⟨fun _ ↦ Module.Finite.of_surjective total htotal_surj,
    fun _ ↦ Module.Finite.of_surjective totalInv htotalInv_surj⟩

end EquivalenceTransfer

universe u v

/-- Every subsingleton `R`-module is `I`-cofinite for every ideal `I`. -/
theorem isCofinite_of_subsingleton (R : Type u) [CommRing R] (I : Ideal R)
    (M : Type v) [AddCommGroup M] [Module R M] [Subsingleton M] :
    IsCofinite R I M := by
  rw [isCofinite_iff]
  refine ⟨by simp [Module.support_eq_empty], fun i ↦ ?_⟩
  have : Subsingleton (ULift.{u, v} M) := Equiv.ulift.subsingleton
  have : Small.{max u v} R := small_max.{v} R
  have : Subsingleton (Ext (ModuleCat.of R (ULift.{v, u} (R ⧸ I)))
      (ModuleCat.of R (ULift.{u, v} M)) i) := by
    apply AddCommGrpCat.isZero_of_iff_subsingleton.mp
    apply ((extFunctorObj (ModuleCat.of R (ULift.{v, u} (R ⧸ I))) i).map_isZero)
    exact ModuleCat.isZero_iff_subsingleton.mpr ‹_›
  exact Module.Finite.of_finite

section BasicProperties

variable {R : Type u} [CommRing R] {I : Ideal R} {M : Type v} [AddCommGroup M] [Module R M]

/-- An `I`-cofinite module has `Module.support R M ⊆ PrimeSpectrum.zeroLocus I`. -/
theorem IsCofinite.support_subset (hM : IsCofinite R I M) :
    Module.support R M ⊆ PrimeSpectrum.zeroLocus (I : Set R) :=
  (isCofinite_iff R I M).mp hM |>.1

/-- An `I`-cofinite module has finitely generated `Ext^i_R(R ⧸ I, M)` in every degree `i`. -/
theorem IsCofinite.finite_ext [Small.{v} R] (hM : IsCofinite R I M) (i : ℕ) :
    Module.Finite R (Ext (ModuleCat.of R (Shrink.{v} (R ⧸ I))) (ModuleCat.of R M) i) :=
  (isCofinite_iff_of_small I M).mp hM |>.2 i

/-- An `I`-cofinite module has finitely generated `R ⧸ I →ₗ[R] M`. -/
theorem IsCofinite.finite_hom_quotient (hM : IsCofinite R I M) :
    Module.Finite R (R ⧸ I →ₗ[R] M) := by
  have : Small.{max u v} R := small_max.{v} R
  have h0 : Module.Finite R (Ext (ModuleCat.of R (ULift.{v, u} (R ⧸ I)))
      (ModuleCat.of R (ULift.{u, v} M)) 0) :=
    ((isCofinite_iff R I M).mp hM).2 0
  let e₀ := (Ext.linearEquiv₀ (R := R) (X := ModuleCat.of R (ULift.{v, u} (R ⧸ I)))
    (Y := ModuleCat.of R (ULift.{u, v} M))).trans ModuleCat.homLinearEquiv
  let e₁ : (ULift.{v, u} (R ⧸ I) →ₗ[R] ULift.{u, v} M) ≃ₗ[R] (R ⧸ I →ₗ[R] M) :=
    (ULift.moduleEquiv (R := R) (M := R ⧸ I)).arrowCongr
      (ULift.moduleEquiv (R := R) (M := M))
  exact Module.Finite.equiv (e₀.trans e₁)

/-- An `I`-cofinite module has finitely generated `I`-torsion submodule `(0 :_M I)`. -/
theorem IsCofinite.finite_torsionBySet (hM : IsCofinite R I M) :
    Module.Finite R (Submodule.torsionBySet R M I) := by
  have := hM.finite_hom_quotient
  exact Module.Finite.equiv (I.quotientLinearMapEquivTorsionBySet M)

/-- For any `I`-cofinite `R`-module `M`,
`Module.supportDim R M ≤ ringKrullDim (R ⧸ (I ⊔ Ann M))`. -/
theorem IsCofinite.supportDim_le_ringKrullDim_quotient (hM : IsCofinite R I M) :
    Module.supportDim R M ≤ ringKrullDim (R ⧸ (I ⊔ Module.annihilator R M)) := by
  have hsub : Module.support R M ⊆
      PrimeSpectrum.zeroLocus ((I ⊔ Module.annihilator R M : Ideal R) : Set R) := by
    intro p hp
    rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, sup_le_iff]
    exact ⟨by simpa [PrimeSpectrum.mem_zeroLocus] using hM.support_subset hp,
      Module.annihilator_le_of_mem_support hp⟩
  rw [← Module.supportDim_quotient_eq_ringKrullDim]
  exact Module.supportDim_le_of_support_subset
    (by simpa [Module.support_eq_zeroLocus, Ideal.annihilator_quotient] using hsub)

end BasicProperties

section Noetherian

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- Over a Noetherian ring `R`, `Module.support R M ⊆ V(I)` if and only if every element of `M`
is annihilated by some power of `I` (`I.powerTorsion M = ⊤`). -/
theorem support_subset_zeroLocus_iff_powerTorsion_eq_top (I : Ideal R) (M : Type v)
    [AddCommGroup M] [Module R M] :
    Module.support R M ⊆ PrimeSpectrum.zeroLocus (I : Set R) ↔ I.powerTorsion M = ⊤ := by
  constructor
  · intro hsupp
    rw [Submodule.eq_top_iff']
    intro m
    have hsub : Module.support R (R ∙ m) ⊆ Module.support R M := by
      intro p hp
      exact Module.support_subset_of_injective _ (Submodule.subtype_injective _) hp
    have hV : PrimeSpectrum.zeroLocus ((Module.annihilator R (R ∙ m) : Ideal R) : Set R) ⊆
        PrimeSpectrum.zeroLocus (I : Set R) := by
      rw [← Module.support_eq_zeroLocus]
      exact hsub.trans hsupp
    have hrad : I ≤ (Module.annihilator R (R ∙ m)).radical :=
      (PrimeSpectrum.zeroLocus_subset_zeroLocus_iff _ _).mp hV
    obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian I)
    refine Ideal.mem_powerTorsion_iff.mpr ⟨n, fun a ha ↦ ?_⟩
    have ha_ann : a ∈ Module.annihilator R (R ∙ m) := hn ha
    have h0 := (Module.mem_annihilator.mp ha_ann) ⟨m, Submodule.subset_span (Set.mem_singleton m)⟩
    exact congrArg Subtype.val h0
  · intro hpt p hp
    rw [PrimeSpectrum.mem_zeroLocus]
    by_contra hnot
    obtain ⟨a, haI, hap⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
    have hsub : Subsingleton (LocalizedModule p.asIdeal.primeCompl M) := by
      refine ⟨fun x y ↦ ?_⟩
      suffices hzero : ∀ z : LocalizedModule p.asIdeal.primeCompl M, z = 0 from
        (hzero x).trans (hzero y).symm
      intro z
      induction z using LocalizedModule.induction_on with | h m s =>
      have hm : m ∈ I.powerTorsion M := hpt ▸ Submodule.mem_top
      obtain ⟨n, hn⟩ := Ideal.mem_powerTorsion_iff.mp hm
      have ha_n : a ^ n ∈ I ^ n := Ideal.pow_mem_pow haI n
      have ham : (a ^ n) • m = 0 := hn (a ^ n) ha_n
      rw [IsLocalizedModule.mk_eq_mk', IsLocalizedModule.mk'_eq_zero']
      exact ⟨⟨a ^ n, p.asIdeal.primeCompl.pow_mem hap n⟩, ham⟩
    exact not_subsingleton_iff_nontrivial.mpr ((Module.mem_support_iff.mp hp)) hsub

variable {I : Ideal R} {M : Type v} [AddCommGroup M] [Module R M]

/-- Over a Noetherian ring, every finitely generated module whose support lies in `V(I)` is
`I`-cofinite. -/
theorem isCofinite_of_finite [Module.Finite R M]
    (hsupp : Module.support R M ⊆ PrimeSpectrum.zeroLocus (I : Set R)) :
    IsCofinite R I M := by
  rw [isCofinite_iff]
  refine ⟨hsupp, fun i ↦ ?_⟩
  have : Small.{max u v} R := small_max.{v} R
  have : Module.Finite R (ULift.{v, u} (R ⧸ I)) :=
    Module.Finite.equiv (ULift.moduleEquiv (R := R) (M := R ⧸ I)).symm
  have : Module.Finite R (ULift.{u, v} M) :=
    Module.Finite.equiv (ULift.moduleEquiv (R := R) (M := M)).symm
  exact ModuleCat.finite_ext R _ _ i

/-- Over a Noetherian ring, every finitely generated module is `⊥`-cofinite. -/
theorem isCofinite_bot_of_finite [Module.Finite R M] : IsCofinite R ⊥ M :=
  isCofinite_of_finite (by simp)

/-- Every `I`-cofinite module over a Noetherian ring is `I`-power torsion. -/
theorem IsCofinite.powerTorsion_eq_top (hM : IsCofinite R I M) : I.powerTorsion M = ⊤ :=
  (support_subset_zeroLocus_iff_powerTorsion_eq_top I M).mp hM.support_subset

/-- For an `I`-cofinite module `M` over a Noetherian ring `R`, the torsion submodule
`(0 :_M I ^ n)` is finitely generated over `R` for every `n : ℕ`. -/
theorem IsCofinite.finite_torsionBySet_pow (hM : IsCofinite R I M) (n : ℕ) :
    Module.Finite R (Submodule.torsionBySet R M ↑(I ^ n)) := by
  have _ : Module.Finite R (Submodule.torsionBySet R M I) := hM.finite_torsionBySet
  suffices hnoeth : ∀ k : ℕ, IsNoetherian R (Submodule.torsionBySet R M ↑(I ^ k)) from
    Module.finite_def.mpr ((hnoeth n).noetherian ⊤)
  intro k
  induction k with
  | zero =>
    have hbot : Submodule.torsionBySet R M ↑(I ^ 0) = ⊥ := by
      ext x
      simp only [pow_zero, Ideal.one_eq_top, Submodule.mem_torsionBySet_iff, Submodule.mem_bot]
      exact ⟨fun h ↦ by simpa using h ⟨1, Submodule.mem_top⟩, fun hx ↦ by simp [hx]⟩
    rw [hbot]
    infer_instance
  | succ k ih =>
    let Sk := Submodule.torsionBySet R M ↑(I ^ k)
    let Sk1 := Submodule.torsionBySet R M ↑(I ^ (k + 1))
    let P : Submodule R Sk1 := Sk.comap Sk1.subtype
    let jP : P →ₗ[R] Sk :=
      { toFun := fun z ↦ ⟨z.1.1, z.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hP_inj : Function.Injective jP := fun _ _ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun u : Sk ↦ u.1) h))
    have hP_noeth : IsNoetherian R P := isNoetherian_of_injective jP hP_inj
    obtain ⟨s, hs⟩ := IsNoetherian.noetherian (I ^ k)
    have hIk : Ideal.span (s : Set R) = I ^ k := hs
    let Q := Sk1 ⧸ P
    let φ : Q →ₗ[R] (s → Submodule.torsionBySet R M I) :=
      P.liftQ
        { toFun := fun x a ↦ ⟨(a : R) • x.1, (Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨r, hr⟩ ↦
            by
              rw [← mul_smul]
              exact (Submodule.mem_torsionBySet_iff _ _).mp x.2
                ⟨r * a.1, pow_succ' I k ▸ Ideal.mul_mem_mul hr (hIk ▸ Ideal.subset_span a.2)⟩⟩
          map_add' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (smul_add _ _ _)
          map_smul' := fun r _ ↦ funext fun _ ↦ Subtype.ext (smul_comm _ _ _) }
        fun x hx ↦ LinearMap.mem_ker.mpr (funext fun a ↦ Subtype.ext <|
          (Submodule.mem_torsionBySet_iff _ _).mp hx ⟨a.1, hIk ▸ Ideal.subset_span a.2⟩)
    have hφ_inj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective P q
      rw [LinearMap.mem_ker, Submodule.liftQ_apply] at hq
      rw [Submodule.Quotient.mk_eq_zero]
      change x.1 ∈ Sk
      rw [Submodule.mem_torsionBySet_iff]
      rintro ⟨r, hr⟩
      have hrmem : r ∈ Ideal.span (s : Set R) := hIk ▸ hr
      refine Submodule.span_induction (p := fun r _ ↦ r • x.1 = 0) ?_ (zero_smul R x.1)
        (fun a b _ _ ha hb ↦ by rw [add_smul, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [smul_eq_mul, mul_smul, ha, smul_zero]) hrmem
      intro a ha
      exact congrArg Subtype.val (congrFun hq ⟨a, ha⟩)
    have _ : IsNoetherian R (s → Submodule.torsionBySet R M I) := inferInstance
    have hQ_noeth : IsNoetherian R Q := isNoetherian_of_injective φ hφ_inj
    exact (isNoetherian_iff_submodule_quotient P).mpr ⟨hP_noeth, hQ_noeth⟩

/-- Every `I`-cofinite module over a Noetherian ring has finitely many associated primes. -/
theorem IsCofinite.associatedPrimes_finite (hM : IsCofinite R I M) :
    (associatedPrimes R M).Finite := by
  let S := Submodule.torsionBySet R M I
  have hsub : associatedPrimes R M ⊆ associatedPrimes R S := by
    intro p hp
    rw [associatedPrimes, Set.mem_ofPred_eq, isAssociatedPrime_iff] at hp ⊢
    obtain ⟨hp_prime, m, rfl⟩ := hp
    have hm_supp : (⟨(⊥ : Submodule R M).colon {m}, hp_prime⟩ : PrimeSpectrum R) ∈
        Module.support R M := by
      refine Module.mem_support_iff_exists_annihilator.mpr ⟨m, fun r hr ↦ ?_⟩
      exact Submodule.mem_colon_singleton.mpr ((Submodule.mem_bot R).mpr <|
        congrArg Subtype.val ((Module.mem_annihilator.mp hr)
          ⟨m, Submodule.subset_span (Set.mem_singleton m)⟩))
    have hI_le : I ≤ (⊥ : Submodule R M).colon {m} := by
      simpa [PrimeSpectrum.mem_zeroLocus] using hM.support_subset hm_supp
    have hmS : m ∈ S := (Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨a, ha⟩ ↦
      (Submodule.mem_bot R).mp (Submodule.mem_colon_singleton.mp (hI_le ha))
    refine ⟨hp_prime, ⟨m, hmS⟩, ?_⟩
    ext r
    simp only [Submodule.mem_colon_singleton, Submodule.mem_bot, Subtype.ext_iff]
    rfl
  have _ : Module.Finite R S := hM.finite_torsionBySet
  exact (associatedPrimes.finite R S).subset hsub

end Noetherian

/-- Over a Noetherian ring `R : Type u`, any `I`-cofinite `R`-module `M : Type v` is
`u`-small. -/
theorem IsCofinite.small {R : Type u} [CommRing R] [IsNoetherianRing R] {I : Ideal R}
    {M : Type v} [AddCommGroup M] [Module R M] (hM : IsCofinite R I M) : Small.{u} M := by
  have hfin : ∀ n : ℕ,
      ∃ (k : ℕ) (f : (Fin k → R) →ₗ[R] Submodule.torsionBySet R M ↑(I ^ n)),
        Function.Surjective f := fun n ↦ by
    have _ : Module.Finite R (Submodule.torsionBySet R M ↑(I ^ n)) :=
      hM.finite_torsionBySet_pow n
    exact Module.Finite.exists_fin' R _
  choose k f hf using hfin
  refine small_of_surjective (f := fun p : (Σ n : ℕ, Fin (k n) → R) ↦ (f p.1 p.2).1) fun m ↦ ?_
  obtain ⟨n, hn⟩ := Ideal.mem_powerTorsion_iff_mem_torsionBySet.mp
    (hM.powerTorsion_eq_top ▸ Submodule.mem_top)
  obtain ⟨v, hv⟩ := hf n ⟨m, hn⟩
  exact ⟨⟨n, v⟩, congrArg Subtype.val hv⟩

section ShortExactClosure

universe m w₁ w₂ w₃

private lemma finite_mid_of_exact {R : Type u} [CommRing R] [IsNoetherianRing R]
    {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (hex : Function.Exact f g) [Module.Finite R A] [Module.Finite R C] :
    Module.Finite R B := by
  let K : Submodule R B := LinearMap.ker g
  have hK : K = LinearMap.range f := hex.linearMap_ker_eq
  have hfinK : Module.Finite R K := by
    rw [hK]
    exact Module.Finite.range f
  have hfinQ : Module.Finite R (B ⧸ K) :=
    Module.Finite.equiv (LinearMap.quotKerEquivRange g).symm
  exact Module.Finite.of_submodule_quotient K

private noncomputable def mkShortComplexOfLinearMaps {R : Type u} [CommRing R]
    {M₁ M₂ M₃ : Type w₁} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃) (hex : Function.Exact f g) :
    ShortComplex (ModuleCat.{w₁} R) :=
  ShortComplex.moduleCatMk f g (LinearMap.ext fun x ↦ (hex (f x)).mpr ⟨x, rfl⟩)

private lemma mkShortComplexOfLinearMaps_shortExact {R : Type u} [CommRing R]
    {M₁ M₂ M₃ : Type w₁} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hex : Function.Exact f g) :
    (mkShortComplexOfLinearMaps f g hex).ShortExact :=
  { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
      (mkShortComplexOfLinearMaps f g hex)).mpr hex
    mono_f := (ModuleCat.mono_iff_injective _).mpr hf
    epi_g := (ModuleCat.epi_iff_surjective _).mpr hg }

private noncomputable def liftLinearMapMax {R : Type u} [CommRing R]
    {A : Type w₁} [AddCommGroup A] [Module R A]
    {B : Type w₂} [AddCommGroup B] [Module R B]
    (h : A →ₗ[R] B) :
    ULift.{m, w₁} A →ₗ[R] ULift.{m, w₂} B :=
  (ULift.moduleEquiv (R := R)).symm.toLinearMap.comp
    (h.comp (ULift.moduleEquiv (R := R)).toLinearMap)

private lemma liftLinearMapMax_injective {R : Type u} [CommRing R]
    {A : Type w₁} [AddCommGroup A] [Module R A]
    {B : Type w₂} [AddCommGroup B] [Module R B]
    {f : A →ₗ[R] B} (hf : Function.Injective f) :
    Function.Injective (liftLinearMapMax.{u, m, w₁, w₂} f) := fun _ _ hab ↦
  ULift.ext (hf (congrArg ULift.down hab))

private lemma liftLinearMapMax_surjective {R : Type u} [CommRing R]
    {B : Type w₂} [AddCommGroup B] [Module R B]
    {C : Type w₃} [AddCommGroup C] [Module R C]
    {g : B →ₗ[R] C} (hg : Function.Surjective g) :
    Function.Surjective (liftLinearMapMax.{u, m, w₂, w₃} g) := fun c ↦ by
  obtain ⟨b, hb⟩ := hg c.down
  exact ⟨ULift.up b, ULift.ext hb⟩

private lemma liftLinearMapMax_exact {R : Type u} [CommRing R]
    {A : Type w₁} [AddCommGroup A] [Module R A]
    {B : Type w₂} [AddCommGroup B] [Module R B]
    {C : Type w₃} [AddCommGroup C] [Module R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} (hex : Function.Exact f g) :
    Function.Exact (liftLinearMapMax.{u, m, w₁, w₂} f)
      (liftLinearMapMax.{u, m, w₂, w₃} g) := fun x ↦ by
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := (hex x.down).mp (congrArg ULift.down hx)
    exact ⟨ULift.up a, ULift.ext ha⟩
  · rintro ⟨a, rfl⟩
    exact ULift.ext ((hex (f a.down)).mpr ⟨a.down, rfl⟩)

private noncomputable def liftShortComplex {R : Type u} [CommRing R]
    {M₁ : Type w₁} [AddCommGroup M₁] [Module R M₁]
    {M₂ : Type w₂} [AddCommGroup M₂] [Module R M₂]
    {M₃ : Type w₃} [AddCommGroup M₃] [Module R M₃]
    (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃) (hex : Function.Exact f g) :
    ShortComplex (ModuleCat.{max u (max w₁ (max w₂ w₃))} R) :=
  mkShortComplexOfLinearMaps
    (liftLinearMapMax.{u, max u (max w₁ (max w₂ w₃)), w₁, w₂} f)
    (liftLinearMapMax.{u, max u (max w₁ (max w₂ w₃)), w₂, w₃} g)
    (liftLinearMapMax_exact.{u, max u (max w₁ (max w₂ w₃)), w₁, w₂, w₃} hex)

private lemma liftShortComplex_shortExact {R : Type u} [CommRing R]
    {M₁ : Type w₁} [AddCommGroup M₁] [Module R M₁]
    {M₂ : Type w₂} [AddCommGroup M₂] [Module R M₂]
    {M₃ : Type w₃} [AddCommGroup M₃] [Module R M₃]
    {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (hf : Function.Injective f)
    (hg : Function.Surjective g) (hex : Function.Exact f g) :
    (liftShortComplex f g hex).ShortExact :=
  mkShortComplexOfLinearMaps_shortExact _ _
    (liftLinearMapMax_injective.{u, max u (max w₁ (max w₂ w₃)), w₁, w₂} hf)
    (liftLinearMapMax_surjective.{u, max u (max w₁ (max w₂ w₃)), w₂, w₃} hg)
    (liftLinearMapMax_exact.{u, max u (max w₁ (max w₂ w₃)), w₁, w₂, w₃} hex)

private lemma liftShortComplex_support {R : Type u} [CommRing R]
    {M₁ : Type w₁} [AddCommGroup M₁] [Module R M₁]
    {M₂ : Type w₂} [AddCommGroup M₂] [Module R M₂]
    {M₃ : Type w₃} [AddCommGroup M₃] [Module R M₃]
    {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (hf : Function.Injective f)
    (hg : Function.Surjective g) (hex : Function.Exact f g) :
    Module.support R (ULift.{max u (max w₁ (max w₂ w₃)), w₂} M₂) =
      Module.support R (ULift.{max u (max w₁ (max w₂ w₃)), w₁} M₁) ∪
      Module.support R (ULift.{max u (max w₁ (max w₂ w₃)), w₃} M₃) :=
  Module.support_of_exact
    (liftLinearMapMax_exact.{u, max u (max w₁ (max w₂ w₃)), w₁, w₂, w₃} hex)
    (liftLinearMapMax_injective.{u, max u (max w₁ (max w₂ w₃)), w₁, w₂} hf)
    (liftLinearMapMax_surjective.{u, max u (max w₁ (max w₂ w₃)), w₂, w₃} hg)

private lemma finite_ext_shrink_of_isCofinite {R : Type u} [CommRing R]
    (I : Ideal R) {M : Type w₁} [AddCommGroup M] [Module R M]
    (hM : IsCofinite R I M) [Small.{max w₁ m} R] (i : ℕ) :
    Module.Finite R (Ext (ModuleCat.of R (Shrink.{max w₁ m} (R ⧸ I)))
      (ModuleCat.of R (ULift.{m, w₁} M)) i) :=
  ((isCofinite_iff_of_small I (ULift.{m, w₁} M)).mp
    ((isCofinite_iff_of_ulift.{u, w₁, m} I M).mpr hM)).2 i

/-- In a short exact sequence `0 → M₁ → M₂ → M₃ → 0` over a Noetherian ring `R`, if `M₁` and
`M₂` are `I`-cofinite, then `M₃` is `I`-cofinite. -/
theorem isCofinite_third_of_shortExact {R : Type u} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) {M₁ : Type w₁} [AddCommGroup M₁] [Module R M₁]
    {M₂ : Type w₂} [AddCommGroup M₂] [Module R M₂]
    {M₃ : Type w₃} [AddCommGroup M₃] [Module R M₃]
    {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (hf : Function.Injective f)
    (hg : Function.Surjective g) (hex : Function.Exact f g)
    (h₁ : IsCofinite R I M₁) (h₂ : IsCofinite R I M₂) :
    IsCofinite R I M₃ := by
  have : Small.{max u (max w₁ (max w₂ w₃))} R := small_max.{max w₁ (max w₂ w₃)} R
  rw [← isCofinite_iff_of_ulift.{u, w₃, max u (max w₁ (max w₂ w₃))} I M₃,
    isCofinite_iff_of_small]
  refine ⟨?_, fun i ↦ ?_⟩
  · have h2u := (isCofinite_iff_of_ulift.{u, w₂, max u (max w₁ (max w₂ w₃))} I M₂).mpr h₂
    exact fun p hp ↦ h2u.support_subset (liftShortComplex_support hf hg hex ▸ Or.inr hp)
  · have hS := liftShortComplex_shortExact hf hg hex
    let X := ModuleCat.of R (Shrink.{max u (max w₁ (max w₂ w₃))} (R ⧸ I))
    have _ : Module.Finite R (Ext X (liftShortComplex f g hex).X₁ (i + 1)) :=
      finite_ext_shrink_of_isCofinite I h₁ (i + 1)
    have _ : Module.Finite R (Ext X (liftShortComplex f g hex).X₂ i) :=
      finite_ext_shrink_of_isCofinite I h₂ i
    exact finite_mid_of_exact (TauCeti.exact_postcompOfLinear₃ R hS X i (i + 1) rfl)

/-- In a short exact sequence `0 → M₁ → M₂ → M₃ → 0` over a Noetherian ring `R`, if `M₂` and
`M₃` are `I`-cofinite, then `M₁` is `I`-cofinite. -/
theorem isCofinite_first_of_shortExact {R : Type u} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) {M₁ : Type w₁} [AddCommGroup M₁] [Module R M₁]
    {M₂ : Type w₂} [AddCommGroup M₂] [Module R M₂]
    {M₃ : Type w₃} [AddCommGroup M₃] [Module R M₃]
    {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (hf : Function.Injective f)
    (hg : Function.Surjective g) (hex : Function.Exact f g)
    (h₂ : IsCofinite R I M₂) (h₃ : IsCofinite R I M₃) :
    IsCofinite R I M₁ := by
  have : Small.{max u (max w₁ (max w₂ w₃))} R := small_max.{max w₁ (max w₂ w₃)} R
  rw [← isCofinite_iff_of_ulift.{u, w₁, max u (max w₁ (max w₂ w₃))} I M₁,
    isCofinite_iff_of_small]
  refine ⟨?_, fun i ↦ ?_⟩
  · have h2u := (isCofinite_iff_of_ulift.{u, w₂, max u (max w₁ (max w₂ w₃))} I M₂).mpr h₂
    exact fun p hp ↦ h2u.support_subset (liftShortComplex_support hf hg hex ▸ Or.inl hp)
  · let S := liftShortComplex f g hex
    have hS := liftShortComplex_shortExact hf hg hex
    let X := ModuleCat.of R (Shrink.{max u (max w₁ (max w₂ w₃))} (R ⧸ I))
    cases i with
    | zero =>
      have _ : Module.Finite R (Ext X S.X₂ 0) := finite_ext_shrink_of_isCofinite I h₂ 0
      have hinj₀ :
          Function.Injective (Ext.postcompOfLinear (Ext.mk₀ S.f) R X (add_zero 0)) := by
        rw [injective_iff_map_eq_zero]
        intro α hα
        let k : X ⟶ S.X₁ := Ext.linearEquiv₀ (R := R) α
        have hk_eq : Ext.mk₀ k = α := Ext.mk₀_linearEquiv₀_apply α
        have hcomp : Ext.mk₀ (k ≫ S.f) = Ext.mk₀ (0 : X ⟶ S.X₂) := by
          rw [← Ext.mk₀_comp_mk₀, hk_eq, Ext.mk₀_zero]
          simpa [TauCeti.coe_postcompOfLinear] using hα
        have hk0 : k ≫ S.f = 0 :=
          (Ext.linearEquiv₀ (R := R)).symm.injective (by simpa using hcomp)
        have : Mono S.f := hS.mono_f
        have hk_zero : k = 0 := (cancel_mono S.f).mp (by simpa using hk0)
        rw [← hk_eq, hk_zero, Ext.mk₀_zero]
      exact Module.Finite.of_injective _ hinj₀
    | succ n =>
      have _ : Module.Finite R (Ext X S.X₃ n) := finite_ext_shrink_of_isCofinite I h₃ n
      have _ : Module.Finite R (Ext X S.X₂ (n + 1)) :=
        finite_ext_shrink_of_isCofinite I h₂ (n + 1)
      exact finite_mid_of_exact (TauCeti.exact_postcompOfLinear₁ R hS X n (n + 1) rfl)

/-- In a short exact sequence `0 → M₁ → M₂ → M₃ → 0` over a Noetherian ring `R`, if `M₁` and
`M₃` are `I`-cofinite, then `M₂` is `I`-cofinite. -/
theorem isCofinite_second_of_shortExact {R : Type u} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) {M₁ : Type w₁} [AddCommGroup M₁] [Module R M₁]
    {M₂ : Type w₂} [AddCommGroup M₂] [Module R M₂]
    {M₃ : Type w₃} [AddCommGroup M₃] [Module R M₃]
    {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (hf : Function.Injective f)
    (hg : Function.Surjective g) (hex : Function.Exact f g)
    (h₁ : IsCofinite R I M₁) (h₃ : IsCofinite R I M₃) :
    IsCofinite R I M₂ := by
  have : Small.{max u (max w₁ (max w₂ w₃))} R := small_max.{max w₁ (max w₂ w₃)} R
  rw [← isCofinite_iff_of_ulift.{u, w₂, max u (max w₁ (max w₂ w₃))} I M₂,
    isCofinite_iff_of_small]
  refine ⟨?_, fun i ↦ ?_⟩
  · have h1u := (isCofinite_iff_of_ulift.{u, w₁, max u (max w₁ (max w₂ w₃))} I M₁).mpr h₁
    have h3u := (isCofinite_iff_of_ulift.{u, w₃, max u (max w₁ (max w₂ w₃))} I M₃).mpr h₃
    rw [liftShortComplex_support hf hg hex]
    exact Set.union_subset h1u.support_subset h3u.support_subset
  · have hS := liftShortComplex_shortExact hf hg hex
    let X := ModuleCat.of R (Shrink.{max u (max w₁ (max w₂ w₃))} (R ⧸ I))
    have _ : Module.Finite R (Ext X (liftShortComplex f g hex).X₁ i) :=
      finite_ext_shrink_of_isCofinite I h₁ i
    have _ : Module.Finite R (Ext X (liftShortComplex f g hex).X₃ i) :=
      finite_ext_shrink_of_isCofinite I h₃ i
    exact finite_mid_of_exact (TauCeti.exact_postcompOfLinear R hS X i)

private lemma isCofinite_of_retract {R : Type u} [CommRing R] (I : Ideal R)
    {M : Type w₁} [AddCommGroup M] [Module R M]
    {N : Type w₂} [AddCommGroup N] [Module R N]
    (i : M →ₗ[R] N) (p : N →ₗ[R] M) (hi : Function.Injective i)
    (hpi : ∀ m : M, p (i m) = m) (hN : IsCofinite R I N) :
    IsCofinite R I M := by
  have : Small.{max u (max w₁ w₂)} R := small_max.{max w₁ w₂} R
  rw [← isCofinite_iff_of_ulift.{u, w₁, max u (max w₁ w₂)} I M, isCofinite_iff_of_small]
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [(isCofinite_iff_of_linearEquiv_aux I (ULift.moduleEquiv (R := R) (M := M))).1]
    exact (Module.support_subset_of_injective i hi).trans hN.support_subset
  · have hNu := (isCofinite_iff_of_ulift.{u, w₂, max u (max w₁ w₂)} I N).mpr hN
    have _ : Module.Finite R
        (Ext (ModuleCat.of R (Shrink.{max u (max w₁ w₂)} (R ⧸ I)))
          (ModuleCat.of R (ULift.{max u (max w₁ w₂), w₂} N)) k) :=
      ((isCofinite_iff_of_small I (ULift.{max u (max w₁ w₂), w₂} N)).mp hNu).2 k
    let X := ModuleCat.of R (Shrink.{max u (max w₁ w₂)} (R ⧸ I))
    let Y₁ := ModuleCat.of R (ULift.{max u (max w₁ w₂), w₁} M)
    let Y₂ := ModuleCat.of R (ULift.{max u (max w₁ w₂), w₂} N)
    let ι : Y₁ ⟶ Y₂ := ModuleCat.ofHom (liftLinearMapMax.{u, max u (max w₁ w₂), w₁, w₂} i)
    let π : Y₂ ⟶ Y₁ := ModuleCat.ofHom (liftLinearMapMax.{u, max u (max w₁ w₂), w₂, w₁} p)
    have hιπ : ι ≫ π = 𝟙 Y₁ := by
      ext ⟨x⟩
      exact hpi x
    let φ : Ext X Y₂ k →ₗ[R] Ext X Y₁ k :=
      Ext.postcompOfLinear (Ext.mk₀ π) R X (add_zero k)
    refine Module.Finite.of_surjective φ fun α ↦ ⟨α.comp (Ext.mk₀ ι) (add_zero k), ?_⟩
    change (α.comp (Ext.mk₀ ι) (add_zero k)).comp (Ext.mk₀ π) (add_zero k) = α
    rw [Ext.comp_assoc α (Ext.mk₀ ι) (Ext.mk₀ π) (add_zero k) (add_zero 0) (add_zero k),
      Ext.mk₀_comp_mk₀, hιπ, Ext.comp_mk₀_id]

universe w in
/-- Over a Noetherian ring `R`, `M × N` is `I`-cofinite iff both `M` and `N` are `I`-cofinite. -/
theorem isCofinite_prod_iff {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
    (M : Type v) [AddCommGroup M] [Module R M] (N : Type w) [AddCommGroup N] [Module R N] :
    IsCofinite R I (M × N) ↔ IsCofinite R I M ∧ IsCofinite R I N := by
  refine ⟨fun hMN ↦ ?_, fun ⟨hM, hN⟩ ↦ isCofinite_second_of_shortExact I
    LinearMap.inl_injective LinearMap.snd_surjective Function.Exact.inl_snd hM hN⟩
  have hN : IsCofinite R I N :=
    isCofinite_of_retract I (LinearMap.inr R M N) (LinearMap.snd R M N)
      LinearMap.inr_injective (fun _ ↦ rfl) hMN
  have hM : IsCofinite R I M :=
    isCofinite_first_of_shortExact I LinearMap.inl_injective LinearMap.snd_surjective
      Function.Exact.inl_snd hMN hN
  exact ⟨hM, hN⟩

end ShortExactClosure

section QuotientClosure

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {I : Ideal R} {M : Type v}
  [AddCommGroup M] [Module R M]

/-- If `M` and its submodule `N` are `I`-cofinite over a Noetherian ring `R`, then `M ⧸ N` is
`I`-cofinite. -/
theorem IsCofinite.quotient_of_isCofinite {N : Submodule R M}
    (hM : IsCofinite R I M) (hN : IsCofinite R I N) : IsCofinite R I (M ⧸ N) :=
  isCofinite_third_of_shortExact I N.injective_subtype N.mkQ_surjective
    (LinearMap.exact_subtype_mkQ N) hN hM

/-- Quotienting by a finitely generated submodule supported in `V(I)` preserves and reflects
`I`-cofiniteness over a Noetherian ring `R`. -/
theorem isCofinite_quotient_iff_of_finite_submodule {N : Submodule R M}
    [Module.Finite R N] (hsupp : Module.support R N ⊆ PrimeSpectrum.zeroLocus (I : Set R)) :
    IsCofinite R I (M ⧸ N) ↔ IsCofinite R I M := by
  have hN : IsCofinite R I N := isCofinite_of_finite hsupp
  exact ⟨fun hQ ↦ isCofinite_second_of_shortExact I N.injective_subtype N.mkQ_surjective
      (LinearMap.exact_subtype_mkQ N) hN hQ,
    fun hM ↦ hM.quotient_of_isCofinite hN⟩

end QuotientClosure

section AbelianClosure

universe w

/-- Over a Noetherian ring `R`, if `I ∈ isCofiniteAbelianIdeals R` (`IsCofiniteAbelianIdeal R I`),
then for any `R`-linear map `f : M →ₗ[R] N` between `I`-cofinite `R`-modules in arbitrary
universes, both `LinearMap.ker f` and `N ⧸ LinearMap.range f` are `I`-cofinite. -/
theorem IsCofiniteAbelianIdeal.ker_and_coker {R : Type u} [CommRing R] [IsNoetherianRing R]
    {I : Ideal R} (hI : IsCofiniteAbelianIdeal R I)
    {M : Type v} [AddCommGroup M] [Module R M] {N : Type w} [AddCommGroup N] [Module R N]
    (hM : IsCofinite R I M) (hN : IsCofinite R I N) (f : M →ₗ[R] N) :
    IsCofinite R I (LinearMap.ker f) ∧ IsCofinite R I (N ⧸ LinearMap.range f) := by
  have _ : Small.{u} M := hM.small
  have _ : Small.{u} N := hN.small
  let eM : Shrink.{u} M ≃ₗ[R] M := Shrink.linearEquiv.{u} R M
  let eN : Shrink.{u} N ≃ₗ[R] N := Shrink.linearEquiv.{u} R N
  have hM' : IsCofinite R I (Shrink.{u} M) := (isCofinite_iff_of_linearEquiv I eM).mpr hM
  have hN' : IsCofinite R I (Shrink.{u} N) := (isCofinite_iff_of_linearEquiv I eN).mpr hN
  let f' : Shrink.{u} M →ₗ[R] Shrink.{u} N :=
    eN.symm.toLinearMap.comp (f.comp eM.toLinearMap)
  obtain ⟨hKer', hCoker'⟩ := hI hM' hN' f'
  let eKer : LinearMap.ker f' ≃ₗ[R] LinearMap.ker f :=
    { toFun := fun x ↦ ⟨eM x.1, LinearMap.mem_ker.mpr (eN.symm.injective (by
        rw [map_zero]
        exact LinearMap.mem_ker.mp x.2))⟩
      invFun := fun y ↦ ⟨eM.symm y.1, LinearMap.mem_ker.mpr (by
        have hy : f y.1 = 0 := LinearMap.mem_ker.mp y.2
        simp [f', hy])⟩
      left_inv := fun x ↦ Subtype.ext (eM.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eM.apply_symm_apply y.1)
      map_add' := fun x₁ x₂ ↦ Subtype.ext (eM.map_add x₁.1 x₂.1)
      map_smul' := fun r x ↦ Subtype.ext (eM.map_smul r x.1) }
  have hrange : Submodule.map (eN : Shrink.{u} N →ₗ[R] N) (LinearMap.range f') =
      LinearMap.range f := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, f', LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨eM x, by simp⟩
    · rintro ⟨x, rfl⟩
      exact ⟨eN.symm (f x), ⟨eM.symm x, by simp⟩, by simp⟩
  let eCoker := Submodule.Quotient.equiv (LinearMap.range f') (LinearMap.range f) eN hrange
  exact ⟨(isCofinite_iff_of_linearEquiv I eKer).mp hKer',
    (isCofinite_iff_of_linearEquiv I eCoker).mp hCoker'⟩

/-- Over a Noetherian ring `R`, a module `M` is `⊥`-cofinite if and only if it is finitely
generated. -/
theorem isCofinite_bot_iff_finite {R : Type u} [CommRing R] [IsNoetherianRing R]
    {M : Type v} [AddCommGroup M] [Module R M] :
    IsCofinite R ⊥ M ↔ Module.Finite R M := by
  refine ⟨fun hM ↦ ?_, fun _ ↦ isCofinite_bot_of_finite⟩
  have _ : Module.Finite R (R ⧸ (⊥ : Ideal R) →ₗ[R] M) := hM.finite_hom_quotient
  let e : (R ⧸ (⊥ : Ideal R) →ₗ[R] M) ≃ₗ[R] (R →ₗ[R] M) :=
    (Submodule.quotEquivOfEqBot (⊥ : Ideal R) rfl).arrowCongr (LinearEquiv.refl R M)
  exact Module.Finite.equiv (e.trans (LinearMap.ringLmapEquivSelf R R M))

/-- Over a Noetherian ring `R`, the zero ideal `⊥` belongs to `\mathscr{A}(R)`
(`isCofiniteAbelianIdeals R`). -/
theorem bot_mem_isCofiniteAbelianIdeals (R : Type u) [CommRing R] [IsNoetherianRing R] :
    (⊥ : Ideal R) ∈ isCofiniteAbelianIdeals R := by
  rw [mem_isCofiniteAbelianIdeals_iff, isCofiniteAbelianIdeal_iff]
  intro M N _ _ _ _ hM hN f
  have _ : Module.Finite R M := isCofinite_bot_iff_finite.mp hM
  have _ : Module.Finite R N := isCofinite_bot_iff_finite.mp hN
  have _ : IsNoetherian R M := isNoetherian_of_isNoetherianRing_of_finite R M
  have _ : Module.Finite R (LinearMap.ker f) :=
    Module.Finite.of_injective (LinearMap.ker f).subtype (LinearMap.ker f).injective_subtype
  have _ : Module.Finite R (N ⧸ LinearMap.range f) := Module.Finite.quotient R (LinearMap.range f)
  exact ⟨isCofinite_bot_of_finite, isCofinite_bot_of_finite⟩

section

open scoped Pointwise

/-- Over a Noetherian ring `R`, for an `R`-regular element `x : R` and `M : Type u`,
`(Ideal.span {x})`-cofiniteness of `M` is equivalent to `Module.support R M ⊆ V({x})` together
with finite generation of `(0 :_M (x))` and `M ⧸ xM`. -/
theorem isCofinite_span_singleton_iff_of_isSMulRegular {R : Type u} [CommRing R]
    [IsNoetherianRing R] {x : R} (hx : IsSMulRegular R x) {M : Type u}
    [AddCommGroup M] [Module R M] :
    IsCofinite R (Ideal.span {x}) M ↔
      Module.support R M ⊆ PrimeSpectrum.zeroLocus {x} ∧
        Module.Finite R (Submodule.torsionBySet R M (Ideal.span {x})) ∧
        Module.Finite R (M ⧸ (x • (⊤ : Submodule R M))) := by
  rw [isCofinite_iff_of_sameUniv, PrimeSpectrum.zeroLocus_span]
  refine and_congr_right fun _ ↦ ?_
  have hex : Function.Exact (LinearMap.mulLeft R x) (Ideal.span {x}).mkQ := fun r ↦ by
    simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton',
      Set.mem_range, LinearMap.mulLeft_apply]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, (mul_comm a x).symm.trans ha⟩,
      fun ⟨a, ha⟩ ↦ ⟨a, (mul_comm a x).trans ha⟩⟩
  let sc : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.moduleCatMk (LinearMap.mulLeft R x) (Ideal.span {x}).mkQ
      (LinearMap.ext fun r ↦ (hex (LinearMap.mulLeft R x r)).mpr ⟨r, rfl⟩)
  have hsc : sc.ShortExact :=
    { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact sc).mpr hex
      mono_f := (ModuleCat.mono_iff_injective sc.f).mpr fun (a b : R) hab ↦ hx <| by
        change x * a = x * b at hab
        simpa [smul_eq_mul] using hab
      epi_g := (ModuleCat.epi_iff_surjective sc.g).mpr (Submodule.mkQ_surjective _) }
  have hproj : Projective (ModuleCat.of R R) :=
    ModuleCat.projective_of_free (M := ModuleCat.of R R) (Module.Basis.singleton Unit R)
  have _ : Projective sc.X₁ := hproj
  have _ : Projective sc.X₂ := hproj
  let e₀ : Ext sc.X₃ (ModuleCat.of R M) 0 ≃ₗ[R]
      Submodule.torsionBySet R M (Ideal.span {x}) :=
    (Ext.linearEquiv₀ (R := R) (X := sc.X₃) (Y := ModuleCat.of R M)).trans
      (ModuleCat.homLinearEquiv.trans ((Ideal.span {x}).quotientLinearMapEquivTorsionBySet M))
  let φ : Ext sc.X₂ (ModuleCat.of R M) 0 →ₗ[R] Ext sc.X₁ (ModuleCat.of R M) 0 :=
    Ext.precompOfLinear (Ext.mk₀ sc.f) R (ModuleCat.of R M) (zero_add 0)
  let δ : Ext sc.X₁ (ModuleCat.of R M) 0 →ₗ[R] Ext sc.X₃ (ModuleCat.of R M) 1 :=
    Ext.precompOfLinear hsc.extClass R (ModuleCat.of R M) (add_zero 1)
  let ψ : Ext sc.X₃ (ModuleCat.of R M) 1 →ₗ[R] Ext sc.X₂ (ModuleCat.of R M) 1 :=
    Ext.precompOfLinear (Ext.mk₀ sc.g) R (ModuleCat.of R M) (zero_add 1)
  have hex₁ : Function.Exact φ δ :=
    TauCeti.exact_precompOfLinear₁ R hsc (ModuleCat.of R M) 0 1 (add_zero 1)
  have hex₃ : Function.Exact δ ψ :=
    TauCeti.exact_precompOfLinear₃ R hsc (ModuleCat.of R M) 0 1 (add_zero 1)
  have _ : Subsingleton (Ext sc.X₂ (ModuleCat.of R M) 1) :=
    Ext.subsingleton_of_projective sc.X₂ (ModuleCat.of R M) 0
  have hδ_surj : Function.Surjective δ := fun z ↦
    (hex₃ z).mp (Subsingleton.elim _ _)
  let eR : Ext (ModuleCat.of R R) (ModuleCat.of R M) 0 ≃ₗ[R] M :=
    (Ext.linearEquiv₀ (R := R) (X := ModuleCat.of R R) (Y := ModuleCat.of R M)).trans
      (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf R R M))
  let eR₁ : Ext sc.X₁ (ModuleCat.of R M) 0 ≃ₗ[R] M := eR
  let eR₂ : Ext sc.X₂ (ModuleCat.of R M) 0 ≃ₗ[R] M := eR
  have heR_phi (α : Ext sc.X₂ (ModuleCat.of R M) 0) : eR₁ (φ α) = x • eR₂ α := by
    have h0 : Ext.linearEquiv₀ (R := R) (φ α) = sc.f ≫ Ext.linearEquiv₀ (R := R) α := by
      apply (Ext.mk₀_bijective _ _).injective
      rw [Ext.mk₀_linearEquiv₀_apply, ← Ext.mk₀_comp_mk₀, Ext.mk₀_linearEquiv₀_apply]
      rfl
    change (Ext.linearEquiv₀ (R := R) (φ α)).hom (1 : R) =
      x • (Ext.linearEquiv₀ (R := R) α).hom (1 : R)
    rw [h0]
    let α' : Ext (ModuleCat.of R R) (ModuleCat.of R M) 0 := α
    change (Ext.linearEquiv₀ (R := R) α').hom (x * (1 : R)) =
      x • (Ext.linearEquiv₀ (R := R) α').hom (1 : R)
    rw [← smul_eq_mul, LinearMap.map_smul]
  have hker_eq : LinearMap.ker δ = LinearMap.range φ := LinearMap.exact_iff.mp hex₁
  have hmap : (LinearMap.ker δ).map (eR₁ : Ext sc.X₁ (ModuleCat.of R M) 0 →ₗ[R] M) =
      x • (⊤ : Submodule R M) := by
    rw [hker_eq]
    ext m
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨α, rfl⟩, rfl⟩
      exact (Submodule.mem_smul_pointwise_iff_exists _ x ⊤).mpr
        ⟨eR₂ α, Submodule.mem_top, (heR_phi α).symm⟩
    · intro hm
      obtain ⟨m', _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ x ⊤).mp hm
      refine ⟨φ (eR₂.symm m'), ⟨eR₂.symm m', rfl⟩, ?_⟩
      rw [heR_phi, eR₂.apply_symm_apply]
  let e₁ : Ext sc.X₃ (ModuleCat.of R M) 1 ≃ₗ[R] (M ⧸ (x • (⊤ : Submodule R M))) :=
    (LinearMap.quotKerEquivOfSurjective δ hδ_surj).symm.trans
      (Submodule.Quotient.equiv (LinearMap.ker δ) (x • (⊤ : Submodule R M)) eR₁ hmap)
  constructor
  · intro hAll
    exact ⟨(Module.Finite.equiv_iff e₀).mp (hAll 0),
      (Module.Finite.equiv_iff e₁).mp (hAll 1)⟩
  · rintro ⟨hTors, hQuot⟩ i
    cases i with
    | zero =>
      have _ : Module.Finite R (Submodule.torsionBySet R M (Ideal.span {x})) := hTors
      exact (Module.Finite.equiv_iff e₀).mpr
        (Module.IsNoetherian.finite R (Submodule.torsionBySet R M (Ideal.span {x})))
    | succ i =>
      cases i with
      | zero => exact (Module.Finite.equiv_iff e₁).mpr hQuot
      | succ n =>
        have hexn := TauCeti.exact_precompOfLinear₃ R hsc (ModuleCat.of R M) (n + 1) (n + 2)
          (add_comm 1 (n + 1))
        have _ : Subsingleton (Ext sc.X₁ (ModuleCat.of R M) (n + 1)) :=
          Ext.subsingleton_of_projective sc.X₁ (ModuleCat.of R M) n
        have _ : Subsingleton (Ext sc.X₂ (ModuleCat.of R M) (n + 2)) :=
          Ext.subsingleton_of_projective sc.X₂ (ModuleCat.of R M) (n + 1)
        have hsub : Subsingleton (Ext (ModuleCat.of R (R ⧸ Ideal.span {x}))
            (ModuleCat.of R M) (n + 2)) := by
          refine subsingleton_of_forall_eq 0 fun z ↦ ?_
          obtain ⟨y, hy⟩ := (hexn z).mp (Subsingleton.elim _ _)
          exact hy.symm.trans (by rw [Subsingleton.elim y 0, map_zero]; rfl)
        have _ : Finite (Ext (ModuleCat.of R (R ⧸ Ideal.span {x}))
            (ModuleCat.of R M) (n + 2)) := Finite.of_subsingleton
        exact Module.Finite.of_finite

/-- Over a Noetherian ring `R`, if `Submodule.torsionBySet R M I` is finitely generated, then
`Submodule.torsionBySet R N I` is finitely generated for every submodule `N : Submodule R M`. -/
theorem finite_torsionBySet_submodule {R : Type u} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) {M : Type v} [AddCommGroup M] [Module R M]
    (hfin : Module.Finite R (Submodule.torsionBySet R M I)) (N : Submodule R M) :
    Module.Finite R (Submodule.torsionBySet R N I) := by
  have _ : IsNoetherian R (Submodule.torsionBySet R M I) := inferInstance
  let jTor : Submodule.torsionBySet R N I →ₗ[R] Submodule.torsionBySet R M I :=
    { toFun := fun x ↦ ⟨x.1.1, (Submodule.mem_torsionBySet_iff _ _).mpr fun a ↦
        congrArg Subtype.val ((Submodule.mem_torsionBySet_iff _ _).mp x.2 a)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hjTor_inj : Function.Injective jTor := fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : Submodule.torsionBySet R M I ↦ z.1) h))
  exact Module.Finite.of_injective jTor hjTor_inj

/-- Over a Noetherian ring `R`, every ideal generated by an `R`-regular element `x : R` belongs
to `\mathscr{A}(R)` (`isCofiniteAbelianIdeals R`). -/
theorem span_singleton_mem_isCofiniteAbelianIdeals_of_isSMulRegular {R : Type u} [CommRing R]
    [IsNoetherianRing R] {x : R} (hx : IsSMulRegular R x) :
    Ideal.span {x} ∈ isCofiniteAbelianIdeals R := by
  rw [mem_isCofiniteAbelianIdeals_iff, isCofiniteAbelianIdeal_iff]
  intro M N _ _ _ _ hM hN f
  let Im : Submodule R N := LinearMap.range f
  have hsupp : Module.support R Im ⊆ PrimeSpectrum.zeroLocus {x} := by
    refine (Module.support_subset_of_injective Im.subtype Im.injective_subtype).trans ?_
    simpa only [PrimeSpectrum.zeroLocus_span] using hN.support_subset
  have htors : Module.Finite R (Submodule.torsionBySet R Im (Ideal.span {x})) :=
    finite_torsionBySet_submodule (Ideal.span {x}) hN.finite_torsionBySet Im
  have _ : Module.Finite R (M ⧸ (x • (⊤ : Submodule R M))) :=
    ((isCofinite_span_singleton_iff_of_isSMulRegular hx).mp hM).2.2
  have hq_ker : x • (⊤ : Submodule R M) ≤
      LinearMap.ker ((x • (⊤ : Submodule R Im)).mkQ.comp f.rangeRestrict) := by
    intro m hm
    obtain ⟨m₀, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ x ⊤).mp hm
    rw [LinearMap.mem_ker, LinearMap.comp_apply, map_smul, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_pointwise_smul (f.rangeRestrict m₀) x ⊤ Submodule.mem_top
  let q : (M ⧸ (x • (⊤ : Submodule R M))) →ₗ[R] (Im ⧸ (x • (⊤ : Submodule R Im))) :=
    (x • (⊤ : Submodule R M)).liftQ ((x • (⊤ : Submodule R Im)).mkQ.comp f.rangeRestrict) hq_ker
  have hq_surj : Function.Surjective q := by
    intro z
    obtain ⟨y, rfl⟩ := (x • (⊤ : Submodule R Im)).mkQ_surjective z
    obtain ⟨m, hm⟩ := f.surjective_rangeRestrict y
    refine ⟨(x • (⊤ : Submodule R M)).mkQ m, ?_⟩
    rw [Submodule.mkQ_apply]
    dsimp only [q]
    rw [Submodule.liftQ_apply, LinearMap.comp_apply, hm]
  have hquot : Module.Finite R (Im ⧸ (x • (⊤ : Submodule R Im))) :=
    Module.Finite.of_surjective q hq_surj
  have hIm : IsCofinite R (Ideal.span {x}) Im :=
    (isCofinite_span_singleton_iff_of_isSMulRegular hx).mpr ⟨hsupp, htors, hquot⟩
  have hexKer : Function.Exact (LinearMap.ker f).subtype f.rangeRestrict := fun m ↦ by
    constructor
    · intro hm
      have hfm : f m = 0 := congrArg Subtype.val hm
      exact ⟨⟨m, LinearMap.mem_ker.mpr hfm⟩, rfl⟩
    · rintro ⟨⟨m, hm⟩, rfl⟩
      exact Subtype.ext (LinearMap.mem_ker.mp hm)
  have hKer : IsCofinite R (Ideal.span {x}) (LinearMap.ker f) :=
    isCofinite_first_of_shortExact (Ideal.span {x}) (LinearMap.ker f).injective_subtype
      f.surjective_rangeRestrict hexKer hM hIm
  exact ⟨hKer, hN.quotient_of_isCofinite hIm⟩

end

end AbelianClosure

section CommutativeAlgebraHelpers

universe w₁ w₂ w₃

private lemma exists_mem_finset_le_prime_of_prod_le {R : Type u} [CommRing R]
    {p : Ideal R} (hp : p.IsPrime) :
    ∀ t : Finset (Ideal R), (∏ q ∈ t, q) ≤ p → ∃ q ∈ t, q ≤ p := by
  intro t
  induction t using Finset.induction with
  | empty =>
    intro htop
    rw [Finset.prod_empty, Ideal.one_eq_top] at htop
    exact absurd (top_le_iff.mp htop) hp.ne_top
  | @insert a t ha ih =>
    intro hprod
    rw [Finset.prod_insert ha, hp.mul_le] at hprod
    rcases hprod with ha_le | ht_le
    · exact ⟨a, Finset.mem_insert_self a t, ha_le⟩
    · obtain ⟨q, hqt, hqp⟩ := ih ht_le
      exact ⟨q, Finset.mem_insert_of_mem hqt, hqp⟩

/-- **Coset prime avoidance**: if `s` is a finite set of prime ideals of `R`, `x : R`, and
`J : Ideal R` satisfy `¬ (Ideal.span {x} ⊔ J ≤ p)` for every `p ∈ s`, then there exists `b ∈ J`
such that `x + b ∉ p` for every `p ∈ s`. -/
theorem exists_add_mem_ideal_notMem_biUnion_prime {R : Type u} [CommRing R] {s : Set (Ideal R)}
    (hs : s.Finite) (hprime : ∀ p ∈ s, p.IsPrime) (x : R) (J : Ideal R)
    (hnot : ∀ p ∈ s, ¬ Ideal.span {x} ⊔ J ≤ p) :
    ∃ b ∈ J, ∀ p ∈ s, x + b ∉ p := by
  classical
  let sMax : Set (Ideal R) := {p ∈ s | ∀ q ∈ s, p ≤ q → p = q}
  have hsMax_sub : sMax ⊆ s := fun _ hp ↦ hp.1
  have hsMax_fin : sMax.Finite := hs.subset hsMax_sub
  have hcover : ∀ p ∈ s, ∃ q ∈ sMax, p ≤ q := by
    intro p hp
    let t : Finset (Ideal R) := hs.toFinset.filter fun q ↦ p ≤ q
    have hne : t.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr hp, le_rfl⟩⟩
    obtain ⟨q, hqt, hmax⟩ := Finset.exists_maximalFor (fun q : Ideal R ↦ q) t hne
    have hq_mem : q ∈ t := hqt
    rw [Finset.mem_filter, hs.mem_toFinset] at hq_mem
    refine ⟨q, ⟨hq_mem.1, fun r hr hqr ↦ ?_⟩, hq_mem.2⟩
    have hrt : r ∈ t := Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr hr, hq_mem.2.trans hqr⟩
    exact le_antisymm hqr (hmax hrt hqr)
  suffices hmax_res : ∃ b ∈ J, ∀ q ∈ sMax, x + b ∉ q by
    obtain ⟨b, hbJ, hbq⟩ := hmax_res
    refine ⟨b, hbJ, fun p hp hxbp ↦ ?_⟩
    obtain ⟨q, hq, hpq⟩ := hcover p hp
    exact hbq q hq (hpq hxbp)
  let s₁ : Set (Ideal R) := {q ∈ sMax | x ∈ q}
  let s₂ : Set (Ideal R) := {q ∈ sMax | x ∉ q}
  have hs₁_fin : s₁.Finite := hsMax_fin.subset fun _ h ↦ h.1
  have hs₂_fin : s₂.Finite := hsMax_fin.subset fun _ h ↦ h.1
  by_cases hs₁_empty : s₁ = ∅
  · refine ⟨0, J.zero_mem, fun q hq hx0 ↦ ?_⟩
    rw [add_zero] at hx0
    have hq1 : q ∈ s₁ := ⟨hq, hx0⟩
    rw [hs₁_empty] at hq1
    exact hq1
  · obtain ⟨p₀, hp₀⟩ := Set.nonempty_iff_ne_empty.mpr hs₁_empty
    let K : Ideal R := J * ∏ q ∈ hs₂_fin.toFinset, q
    have hK_not_sub : ¬ (K : Set R) ⊆ ⋃ p ∈ s₁, (p : Set R) := by
      intro hsub
      rw [Ideal.subset_union_prime_finite hs₁_fin p₀ p₀
        (fun q hq _ _ ↦ hprime q (hsMax_sub hq.1))] at hsub
      obtain ⟨p, hp₁, hKp⟩ := hsub
      have hp_prime : p.IsPrime := hprime p (hsMax_sub hp₁.1)
      rw [hp_prime.mul_le] at hKp
      rcases hKp with hJp | hprodp
      · exact hnot p (hsMax_sub hp₁.1)
          (sup_le ((Ideal.span_singleton_le_iff_mem p).mpr hp₁.2) hJp)
      · obtain ⟨q, hq_fin, hqp⟩ :=
          exists_mem_finset_le_prime_of_prod_le hp_prime hs₂_fin.toFinset hprodp
        rw [hs₂_fin.mem_toFinset] at hq_fin
        have heq : q = p := hq_fin.1.2 p (hsMax_sub hp₁.1) hqp
        exact hq_fin.2 (heq ▸ hp₁.2)
    rw [Set.not_subset] at hK_not_sub
    obtain ⟨b, hbK, hb_not⟩ := hK_not_sub
    refine ⟨b, Ideal.mul_le_left hbK, fun q hq hxbq ↦ ?_⟩
    by_cases hxq : x ∈ q
    · exact hb_not (Set.mem_biUnion ⟨hq, hxq⟩ ((Submodule.add_mem_iff_right q hxq).mp hxbq))
    · have hq_fin : q ∈ hs₂_fin.toFinset := hs₂_fin.mem_toFinset.mpr ⟨hq, hxq⟩
      have hK_le_q : K ≤ q :=
        Ideal.mul_le_right.trans ((Ideal.prod_le_inf).trans (Finset.inf_le hq_fin))
      have hbq : b ∈ q := hK_le_q hbK
      exact hxq ((Submodule.add_mem_iff_left q hbq).mp hxbq)

/-- For any short exact sequence `0 → M₁ → M₂ → M₃ → 0`, the radical of `Module.annihilator R M₂`
equals the radical of `Module.annihilator R M₁ ⊓ Module.annihilator R M₃`. -/
theorem radical_annihilator_of_shortExact {R : Type u} [CommRing R]
    {M₁ : Type w₁} [AddCommGroup M₁] [Module R M₁]
    {M₂ : Type w₂} [AddCommGroup M₂] [Module R M₂]
    {M₃ : Type w₃} [AddCommGroup M₃] [Module R M₃]
    {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (hf : Function.Injective f)
    (hg : Function.Surjective g) (hex : Function.Exact f g) :
    (Module.annihilator R M₂).radical =
      (Module.annihilator R M₁ ⊓ Module.annihilator R M₃).radical := by
  apply le_antisymm
  · rw [Ideal.radical_le_radical_iff]
    intro r hr
    rw [Module.mem_annihilator] at hr
    refine Ideal.le_radical ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, Module.mem_annihilator]
      intro y
      apply hf
      rw [f.map_smul, f.map_zero, hr (f y)]
    · rw [SetLike.mem_coe, Module.mem_annihilator]
      intro z
      obtain ⟨x, rfl⟩ := hg z
      rw [← g.map_smul, hr x, g.map_zero]
  · rw [Ideal.radical_le_radical_iff]
    intro r hr
    rcases hr with ⟨h₁, h₃⟩
    rw [SetLike.mem_coe, Module.mem_annihilator] at h₁ h₃
    refine Ideal.mem_radical_iff.mpr ⟨2, ?_⟩
    rw [Module.mem_annihilator]
    intro x
    have hx : g (r • x) = 0 := by rw [g.map_smul, h₃ (g x)]
    obtain ⟨y, hy⟩ := (hex (r • x)).mp hx
    rw [sq, mul_smul, ← hy, ← f.map_smul, h₁ y, f.map_zero]

/-- Commutativity of ideal radical with `I ⊔ (A ⊓ B)`. -/
theorem radical_sup_inf_eq {R : Type u} [CommRing R] (I A B : Ideal R) :
    (I ⊔ (A ⊓ B)).radical = (I ⊔ A).radical ⊓ (I ⊔ B).radical := by
  rw [← Ideal.radical_inf]
  apply le_antisymm
  · exact Ideal.radical_mono (le_inf (sup_le_sup_left inf_le_left I)
      (sup_le_sup_left inf_le_right I))
  · rw [Ideal.radical_le_radical_iff]
    intro r hr
    rcases hr with ⟨hrA, hrB⟩
    rw [SetLike.mem_coe, Submodule.mem_sup] at hrA hrB
    obtain ⟨i₁, hi₁, a, ha, rfl⟩ := hrA
    obtain ⟨i₂, hi₂, b, hb, hEq⟩ := hrB
    refine Ideal.mem_radical_iff.mpr ⟨2, ?_⟩
    have hmul : (i₁ + a) ^ 2 = (i₁ * (i₁ + a) + a * i₂) + a * b := by
      calc (i₁ + a) ^ 2 = (i₁ + a) * (i₁ + a) := sq _
        _ = (i₁ + a) * (i₂ + b) := by rw [← hEq]
        _ = (i₁ * i₂ + i₁ * b + a * i₂) + a * b := by ring
        _ = (i₁ * (i₁ + a) + a * i₂) + a * b := by
          rw [← hEq]
          ring
    rw [hmul]
    refine Submodule.add_mem (p := I ⊔ (A ⊓ B)) (Submodule.mem_sup_left ?_)
      (Submodule.mem_sup_right ?_)
    · exact I.add_mem (I.mul_mem_right _ hi₁) (I.mul_mem_left _ hi₂)
    · exact Ideal.mul_le_inf (Ideal.mul_mem_mul ha hb)

/-- Two ideals with equal radicals have equal quotient Krull dimension. -/
theorem ringKrullDim_quotient_eq_of_radical_eq {R : Type u} [CommRing R] {I J : Ideal R}
    (h : I.radical = J.radical) :
    ringKrullDim (R ⧸ I) = ringKrullDim (R ⧸ J) := by
  rw [← Module.supportDim_quotient_eq_ringKrullDim, ← Module.supportDim_quotient_eq_ringKrullDim]
  apply Module.supportDim_eq_of_support_eq
  simp only [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
  rw [← PrimeSpectrum.zeroLocus_radical, h, PrimeSpectrum.zeroLocus_radical]

end CommutativeAlgebraHelpers

end Papers.arxiv_2307_14513
