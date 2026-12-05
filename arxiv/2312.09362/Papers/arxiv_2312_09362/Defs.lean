module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehsan Shahoseini, Abbas Maarefparvar, "The
   $S$-relative P\'olya groups and $S$-Ostrowski quotients of number fields", arXiv:2312.09362v1,
   https://arxiv.org/abs/2312.09362. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BhargavaFactorial.OstrowskiIdeal
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.RingTheory.FractionalIdeal.Extended
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Basic
public import TauCeti.NumberTheory.NumberField.Global.Places.Basic
public import TauCeti.NumberTheory.RamificationInertia.Galois
public import TauCeti.RingTheory.DedekindDomain.Factorization
public import TauCeti.RingTheory.DedekindDomain.SInteger.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.ClassGroup.Extension

/-!
# Foundational Definitions: Pólya Groups, Ostrowski Quotients, Places, and $S$-Carriers

This module formalizes the core definitions and immediate API from Section 1 and the first part of
Section 2 of Ehsan Shahoseini and Abbas Maarefparvar, *"The $S$-relative Pólya groups and
$S$-Ostrowski quotients of number fields"* (`arXiv:2312.09362v1`).

## Main declarations

* `Papers.«arxiv-2312.09362».fixedSubgroup`: the subgroup of $G$-invariant elements of a group
  with a `MulDistribMulAction`.
* `Papers.«arxiv-2312.09362».capitulationMap`, `ostrowskiIdeal`, `IsPolyaField`, `polyaGroup`:
  the capitulation map $\epsilon_{K/F}$, absolute Ostrowski ideals $\Pi_{p^f}(K)$, Pólya fields,
  and the Pólya group $\mathrm{Po}(K)$.
* `Papers.«arxiv-2312.09362».relOstrowskiIdeal`, `relPolyaGroup`, `ostrowskiQuotient`,
  `IsOstrowskiExtension`: relative Ostrowski ideals $\Pi_{\mathfrak{p}^f}(K/F)$, the relative
  Pólya group $\mathrm{Po}(K/F)$, and the Ostrowski quotient $\mathrm{Ost}(K/F)$.
* `Papers.«arxiv-2312.09362».archimedeanPlaces`, `finitePlaces`, `placesAbove`,
  `IsUnramifiedOutside`: archimedean places $S_\infty$, finite places in $S$, lifting $S$ to
  extensions, and extensions unramified outside $S$.
* `Papers.«arxiv-2312.09362».sIntegers`, `sIntegersAbove`, `sUnits`, `sUnitsAbove`,
  `sFractionalIdeals`, `sFractionalIdealsAbove`, `sPrincipalIdeals`, `sPrincipalIdealsAbove`,
  `sClassGroup`, `sClassGroupAbove`: canonical $S$-arithmetic carriers.

## Source correspondence

* `main.tex` (`arXiv:2312.09362v1`):
  - Notation for capitulation map $\epsilon_{K/F}$ (`main.tex:90`)
  - Equation `\label{equation, Ostrowski ideals}` and Definition `\label{definition, Polya group}`
    (`main.tex:95-104`)
  - Equation `\label{equation, relative Ostrowski ideal}` and Definition
    `\label{definition, relative Polya group}` (`main.tex:112-118`)
  - Definition `\label{definition, Ostrowski quotient}` (`main.tex:197-203`)
  - Section 2 standing notations (`main.tex:237-267`)

## Formalization notes

* None in these Section 1 and Section 2 base carriers; see `SCarriers.lean`, `Counterexamples.lean`,
  and `README.md` (`## Formalization Notes`) for the $P(K)_S$ and $\mathrm{Po}(K/F)_S$ notation
  notes.
-/

public section

namespace Papers.arxiv_2312_09362

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors

/-! ### Fixed-point subgroups under group actions -/

section FixedSubgroup

/-- The subgroup of $G$-invariant elements of a group $M$ equipped with a
`MulDistribMulAction G M`, modelling $M^G$. -/
def fixedSubgroup (G : Type*) {M : Type*} [Group G] [Group M] [MulDistribMulAction G M] :
    Subgroup M where
  carrier := MulAction.fixedPoints G M
  mul_mem' {a b} ha hb g := by rw [smul_mul', ha g, hb g]
  one_mem' g := smul_one g
  inv_mem' {a} ha g := by rw [smul_inv', ha g]

theorem fixedSubgroup_def (G : Type*) {M : Type*} [Group G] [Group M]
    [MulDistribMulAction G M] :
    (fixedSubgroup G (M := M) : Set M) = MulAction.fixedPoints G M := by
  ext
  rfl

@[simp]
theorem mem_fixedSubgroup_iff {G M : Type*} [Group G] [Group M] [MulDistribMulAction G M]
    {x : M} : x ∈ fixedSubgroup G (M := M) ↔ ∀ g : G, g • x = x :=
  Iff.rfl

end FixedSubgroup

/-! ### Section 1: Capitulation, Pólya Groups, and Ostrowski Quotients -/

section Capitulation

variable (F M K : Type*) [Field F] [NumberField F] [Field M] [NumberField M]
  [Field K] [NumberField K]

/-- The capitulation map $\epsilon_{K/F} : \mathrm{Cl}(F) \to \mathrm{Cl}(K)$ induced by extension
of fractional ideals along a finite extension $K/F$ of number fields. -/
noncomputable def capitulationMap [Algebra F K] : ClassGroup (𝓞 F) →* ClassGroup (𝓞 K) :=
  ClassGroup.extendedHom (𝓞 F) (𝓞 K)

omit [NumberField F] [NumberField K] in
theorem capitulationMap_def [Algebra F K] :
    capitulationMap F K = ClassGroup.extendedHom (𝓞 F) (𝓞 K) := by
  simp only [capitulationMap]

@[simp]
theorem capitulationMap_mk0 [Algebra F K] (I : (Ideal (𝓞 F))⁰) :
    capitulationMap F K (ClassGroup.mk0 I) =
      ClassGroup.mk0 (ClassGroup.extendedIdeal (𝓞 F) (𝓞 K) I) :=
  ClassGroup.extendedHom_mk0 (𝓞 F) (𝓞 K) I

theorem capitulationMap_mk [Algebra F K] (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    capitulationMap F K (ClassGroup.mk F I) =
      ClassGroup.mk K (Units.map (FractionalIdeal.extendedHom K (𝓞 K) :
        FractionalIdeal (𝓞 F)⁰ F →+* FractionalIdeal (𝓞 K)⁰ K).toMonoidHom I) := by
  rw [capitulationMap_def]
  exact ClassGroup.extendedHom_mk_of_isFractionRing (R := 𝓞 F) (B := 𝓞 K) I

@[simp]
theorem capitulationMap_self : capitulationMap K K = MonoidHom.id (ClassGroup (𝓞 K)) := by
  ext I
  obtain ⟨J, rfl⟩ := ClassGroup.mk0_surjective I
  simp only [capitulationMap_mk0, MonoidHom.id_apply]
  congr 1
  exact Subtype.ext (Ideal.map_id _)

theorem capitulationMap_comp [Algebra F M] [Algebra M K] [Algebra F K] [IsScalarTower F M K] :
    (capitulationMap M K).comp (capitulationMap F M) = capitulationMap F K :=
  ClassGroup.extendedHom_comp (𝓞 F) (𝓞 M) (𝓞 K)

end Capitulation

section AbsolutePolya

variable (K : Type*) [Field K] [NumberField K]

/-- The set of height-one prime ideals of $\mathcal{O}_K$ of fixed absolute norm $p^f$ is finite. -/
theorem finite_setOf_absNorm_eq (p f : ℕ) :
    {P : HeightOneSpectrum (𝓞 K) | Ideal.absNorm P.asIdeal = p ^ f}.Finite :=
  (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (p ^ f)).subset fun _ h ↦ h.le

/-- The absolute Ostrowski integral ideal $\Pi_{p^f}(K) \subseteq \mathcal{O}_K$, reusing the
canonical `PaperLib` Ostrowski product `IsDedekindDomain.ostrowskiProduct (𝓞 K) (p ^ f)`. -/
noncomputable abbrev ostrowskiIntegralIdeal (p f : ℕ) : Ideal (𝓞 K) :=
  IsDedekindDomain.ostrowskiProduct (𝓞 K) (p ^ f)

theorem ostrowskiIntegralIdeal_ne_bot (p f : ℕ) : ostrowskiIntegralIdeal K p f ≠ ⊥ :=
  IsDedekindDomain.ostrowskiProduct_ne_bot (𝓞 K) (p ^ f)

theorem ostrowskiIntegralIdeal_def (p f : ℕ) :
    ostrowskiIntegralIdeal K p f =
      ∏ᶠ P : HeightOneSpectrum (𝓞 K),
        if Ideal.absNorm P.asIdeal = p ^ f then P.asIdeal else 1 := by
  rw [Ideal.one_eq_top]
  exact IsDedekindDomain.ostrowskiProduct_ringOfIntegers (p ^ f)

/-- The absolute Ostrowski ideal $\Pi_{p^f}(K)$ as an invertible fractional ideal of $K$, built
canonically from `IsDedekindDomain.ostrowskiProduct (𝓞 K) (p ^ f)`. -/
noncomputable def ostrowskiIdeal (p f : ℕ) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  FractionalIdeal.mk0 K
    ⟨ostrowskiIntegralIdeal K p f,
      mem_nonZeroDivisors_of_ne_zero (ostrowskiIntegralIdeal_ne_bot K p f)⟩

theorem coe_ostrowskiIdeal (p f : ℕ) :
    (ostrowskiIdeal K p f : FractionalIdeal (𝓞 K)⁰ K) = ostrowskiIntegralIdeal K p f :=
  FractionalIdeal.coe_mk0 K _

private theorem hasFiniteMulSupport_ostrowskiIdeal (p f : ℕ) :
    Function.HasFiniteMulSupport fun P : HeightOneSpectrum (𝓞 K) ↦
      if Ideal.absNorm P.asIdeal = p ^ f then P.unitOfPrime K else 1 :=
  (finite_setOf_absNorm_eq K p f).subset fun _ hP ↦ by
    change Ideal.absNorm _ = p ^ f
    by_contra hne
    simp [hne] at hP

private theorem hasFiniteMulSupport_ostrowskiIntegralIdeal (p f : ℕ) :
    Function.HasFiniteMulSupport fun P : HeightOneSpectrum (𝓞 K) ↦
      if Ideal.absNorm P.asIdeal = p ^ f then P.asIdeal else 1 :=
  (finite_setOf_absNorm_eq K p f).subset fun _ hP ↦ by
    change Ideal.absNorm _ = p ^ f
    by_contra hne
    simp [hne] at hP

theorem ostrowskiIdeal_def (p f : ℕ) :
    ostrowskiIdeal K p f =
      ∏ᶠ P : HeightOneSpectrum (𝓞 K),
        if Ideal.absNorm P.asIdeal = p ^ f then P.unitOfPrime K else 1 := by
  apply Units.ext
  rw [coe_ostrowskiIdeal, ostrowskiIntegralIdeal_def]
  have hfin := hasFiniteMulSupport_ostrowskiIdeal K p f
  have hfinI := hasFiniteMulSupport_ostrowskiIntegralIdeal K p f
  change FractionalIdeal.coeIdealHom (𝓞 K)⁰ K
      (∏ᶠ P : HeightOneSpectrum (𝓞 K),
        if Ideal.absNorm P.asIdeal = p ^ f then P.asIdeal else 1) =
    Units.coeHom (FractionalIdeal (𝓞 K)⁰ K)
      (∏ᶠ P : HeightOneSpectrum (𝓞 K),
        if Ideal.absNorm P.asIdeal = p ^ f then P.unitOfPrime K else 1)
  rw [map_finprod _ hfinI, map_finprod _ hfin]
  congr 1; ext1 P
  split_ifs
  · exact (coe_unitOfPrime P K).symm
  · simp

theorem count_ostrowskiIdeal (p f : ℕ) (P : HeightOneSpectrum (𝓞 K)) :
    FractionalIdeal.count K P (ostrowskiIdeal K p f : FractionalIdeal (𝓞 K)⁰ K) =
      if Ideal.absNorm P.asIdeal = p ^ f then 1 else 0 := by
  rw [ostrowskiIdeal_def]
  have hfin := hasFiniteMulSupport_ostrowskiIdeal K p f
  rw [← Units.coeHom_apply, map_finprod _ hfin]
  have h_eq : (fun Q : HeightOneSpectrum (𝓞 K) ↦
      Units.coeHom (FractionalIdeal (𝓞 K)⁰ K)
        (if Ideal.absNorm Q.asIdeal = p ^ f then Q.unitOfPrime K else 1)) =
      fun Q : HeightOneSpectrum (𝓞 K) ↦ (Q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^
        (if Ideal.absNorm Q.asIdeal = p ^ f then (1 : ℤ) else 0) := by
    ext1 Q
    split_ifs <;> simp [coe_unitOfPrime]
  rw [h_eq, FractionalIdeal.count_finprod]
  exact (finite_setOf_absNorm_eq K p f).subset fun _ hQ ↦ by
    change Ideal.absNorm _ = p ^ f
    by_contra hne
    simp [hne] at hQ

/-- A number field $K$ is a **Pólya field** if for every prime $p$ and integer $f \ge 1$,
its Ostrowski ideal $\Pi_{p^f}(K)$ is principal. -/
def IsPolyaField : Prop :=
  ∀ p f : ℕ, p.Prime → 1 ≤ f → (ostrowskiIntegralIdeal K p f).IsPrincipal

omit [NumberField K] in
theorem isPolyaField_iff :
    IsPolyaField K ↔ ∀ p f : ℕ, p.Prime → 1 ≤ f → (ostrowskiIntegralIdeal K p f).IsPrincipal := by
  simp only [IsPolyaField]

/-- The Pólya group $\mathrm{Po}(K) \le \mathrm{Cl}(K)$, reusing the canonical `PaperLib`
subgroup `IsDedekindDomain.polyaSubgroup (𝓞 K)` (which underlies `NumberField.polyaSubgroup K`).
-/
noncomputable abbrev polyaGroup : Subgroup (ClassGroup (𝓞 K)) :=
  IsDedekindDomain.polyaSubgroup (𝓞 K)

private theorem classGroup_mk_ostrowskiIdeal (p f : ℕ) :
    ClassGroup.mk K (ostrowskiIdeal K p f) =
      ClassGroup.mk0
        ⟨ostrowskiIntegralIdeal K p f,
          mem_nonZeroDivisors_of_ne_zero (ostrowskiIntegralIdeal_ne_bot K p f)⟩ :=
  ClassGroup.mk_mk0 K _

theorem polyaGroup_def :
    polyaGroup K = Subgroup.closure {c : ClassGroup (𝓞 K) |
      ∃ p f : ℕ, p.Prime ∧ 1 ≤ f ∧ c = ClassGroup.mk K (ostrowskiIdeal K p f)} := by
  apply le_antisymm
  · rw [polyaGroup, IsDedekindDomain.polyaSubgroup_def, Subgroup.closure_le]
    rintro c ⟨⟨q, hq⟩, rfl⟩
    dsimp only
    by_cases hex : ∃ P : HeightOneSpectrum (𝓞 K), Ideal.absNorm P.asIdeal = q
    · obtain ⟨P, hP⟩ := hex
      have : Infinite (𝓞 K) := Infinite.of_injective (Int.cast : ℤ → 𝓞 K) Int.cast_injective
      have : P.asIdeal.IsMaximal := P.isMaximal
      let : Field (𝓞 K ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
      have hcard_ne : Nat.card (𝓞 K ⧸ P.asIdeal) ≠ 0 := by
        rw [← Ideal.absNorm_eq_natCard, hP]
        omega
      have : Finite (𝓞 K ⧸ P.asIdeal) := Nat.finite_of_card_ne_zero hcard_ne
      let : Fintype (𝓞 K ⧸ P.asIdeal) := Fintype.ofFinite _
      have hpp : IsPrimePow q := by
        rw [← hP, Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card]
        exact FiniteField.isPrimePow_card (𝓞 K ⧸ P.asIdeal)
      obtain ⟨p, f, hp, hf, hpf⟩ := hpp
      have hp' : p.Prime := Nat.prime_iff.mpr hp
      have hmk :
          ClassGroup.mk0
              ⟨IsDedekindDomain.ostrowskiProduct (𝓞 K) q,
                mem_nonZeroDivisors_of_ne_zero
                  (IsDedekindDomain.ostrowskiProduct_ne_bot (𝓞 K) q)⟩ =
            ClassGroup.mk K (ostrowskiIdeal K p f) := by
        rw [classGroup_mk_ostrowskiIdeal]
        congr 1
        exact Subtype.ext (by simp only [ostrowskiIntegralIdeal, hpf])
      rw [hmk]
      exact Subgroup.subset_closure ⟨p, f, hp', hf, rfl⟩
    · have htop : IsDedekindDomain.ostrowskiProduct (𝓞 K) q = ⊤ := by
        rw [IsDedekindDomain.ostrowskiProduct_ringOfIntegers]
        have htriv :
            (fun P : HeightOneSpectrum (𝓞 K) ↦
              if Ideal.absNorm P.asIdeal = q then P.asIdeal else ⊤) =
              fun _ ↦ (1 : Ideal (𝓞 K)) := by
          ext1 P
          have hne : Ideal.absNorm P.asIdeal ≠ q := fun h ↦ hex ⟨P, h⟩
          simp [hne]
        rw [htriv, finprod_one, Ideal.one_eq_top]
      have hone :
          ClassGroup.mk0
              ⟨IsDedekindDomain.ostrowskiProduct (𝓞 K) q,
                mem_nonZeroDivisors_of_ne_zero
                  (IsDedekindDomain.ostrowskiProduct_ne_bot (𝓞 K) q)⟩ = 1 :=
        (ClassGroup.mk0_eq_one_iff _).mpr (by rw [htop]; exact ⟨1, Ideal.span_singleton_one.symm⟩)
      rw [hone]
      exact Subgroup.one_mem _
  · rw [Subgroup.closure_le]
    rintro c ⟨p, f, _, _, rfl⟩
    rw [classGroup_mk_ostrowskiIdeal]
    exact IsDedekindDomain.mem_polyaSubgroup_ostrowskiProduct (𝓞 K) (p ^ f)

theorem mk_ostrowskiIdeal_mem_polyaGroup {p f : ℕ} (_hp : p.Prime) (_hf : 1 ≤ f) :
    ClassGroup.mk K (ostrowskiIdeal K p f) ∈ polyaGroup K := by
  rw [classGroup_mk_ostrowskiIdeal]
  exact IsDedekindDomain.mem_polyaSubgroup_ostrowskiProduct (𝓞 K) (p ^ f)

theorem polyaGroup_le_iff {H : Subgroup (ClassGroup (𝓞 K))} :
    polyaGroup K ≤ H ↔ ∀ p f : ℕ, p.Prime → 1 ≤ f → ClassGroup.mk K (ostrowskiIdeal K p f) ∈ H := by
  rw [polyaGroup_def, Subgroup.closure_le]
  refine ⟨fun h p f hp hf ↦ h ⟨p, f, hp, hf, rfl⟩, ?_⟩
  rintro h c ⟨p, f, hp, hf, rfl⟩
  exact h p f hp hf

theorem isPolyaField_iff_polyaGroup_eq_bot : IsPolyaField K ↔ polyaGroup K = ⊥ := by
  rw [isPolyaField_iff, eq_bot_iff, polyaGroup_le_iff]
  refine ⟨fun h p f hp hf ↦ ?_, fun h p f hp hf ↦ ?_⟩
  · rw [classGroup_mk_ostrowskiIdeal, Subgroup.mem_bot, ClassGroup.mk0_eq_one_iff]
    exact h p f hp hf
  · have hmem := h p f hp hf
    rw [classGroup_mk_ostrowskiIdeal, Subgroup.mem_bot, ClassGroup.mk0_eq_one_iff] at hmem
    exact hmem

end AbsolutePolya

section RelativePolya

variable (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

/-- For a finite extension $K/F$ and prime ideal $\mathfrak{p} \in \mathbb{P}_F$, the set of
primes $\mathfrak{P}$ of $\mathcal{O}_K$ satisfying $N_{K/F}(\mathfrak{P}) = \mathfrak{p}^f$
is finite. -/
theorem finite_setOf_relNorm_eq (p : HeightOneSpectrum (𝓞 F)) (f : ℕ) :
    {P : HeightOneSpectrum (𝓞 K) | Ideal.relNorm (𝓞 F) P.asIdeal = p.asIdeal ^ f}.Finite :=
  (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le
    (Ideal.absNorm (p.asIdeal ^ f))).subset fun P hP ↦ by
    change Ideal.absNorm P.asIdeal ≤ Ideal.absNorm (p.asIdeal ^ f)
    rw [← Ideal.absNorm_relNorm (𝓞 F) (𝓞 K) P.asIdeal]
    exact le_of_eq (congrArg Ideal.absNorm hP)

/-- The relative Ostrowski ideal $\Pi_{\mathfrak{p}^f}(K/F)$ as an invertible fractional ideal of
$K$, defined as the product of all height-one prime ideals $\mathfrak{P}$ of $\mathcal{O}_K$
with relative norm $N_{K/F}(\mathfrak{P}) = \mathfrak{p}^f$. -/
noncomputable def relOstrowskiIdeal (p : HeightOneSpectrum (𝓞 F)) (f : ℕ) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  ∏ᶠ P : HeightOneSpectrum (𝓞 K),
    if Ideal.relNorm (𝓞 F) P.asIdeal = p.asIdeal ^ f then P.unitOfPrime K else 1

theorem relOstrowskiIdeal_def (p : HeightOneSpectrum (𝓞 F)) (f : ℕ) :
    relOstrowskiIdeal F K p f =
      ∏ᶠ P : HeightOneSpectrum (𝓞 K),
        if Ideal.relNorm (𝓞 F) P.asIdeal = p.asIdeal ^ f then P.unitOfPrime K else 1 := by
  simp only [relOstrowskiIdeal]

/-- The relative Ostrowski integral ideal $\Pi_{\mathfrak{p}^f}(K/F) \subseteq \mathcal{O}_K$. -/
noncomputable def relOstrowskiIntegralIdeal (p : HeightOneSpectrum (𝓞 F)) (f : ℕ) :
    Ideal (𝓞 K) :=
  ∏ᶠ P : HeightOneSpectrum (𝓞 K),
    if Ideal.relNorm (𝓞 F) P.asIdeal = p.asIdeal ^ f then P.asIdeal else 1

theorem relOstrowskiIntegralIdeal_def (p : HeightOneSpectrum (𝓞 F)) (f : ℕ) :
    relOstrowskiIntegralIdeal F K p f =
      ∏ᶠ P : HeightOneSpectrum (𝓞 K),
        if Ideal.relNorm (𝓞 F) P.asIdeal = p.asIdeal ^ f then P.asIdeal else 1 := by
  simp only [relOstrowskiIntegralIdeal]

private theorem hasFiniteMulSupport_relOstrowskiIdeal (p : HeightOneSpectrum (𝓞 F)) (f : ℕ) :
    Function.HasFiniteMulSupport fun P : HeightOneSpectrum (𝓞 K) ↦
      if Ideal.relNorm (𝓞 F) P.asIdeal = p.asIdeal ^ f then P.unitOfPrime K else 1 :=
  (finite_setOf_relNorm_eq F K p f).subset fun _ hP ↦ by
    change Ideal.relNorm (𝓞 F) _ = p.asIdeal ^ f
    by_contra hne
    simp [hne] at hP

private theorem hasFiniteMulSupport_relOstrowskiIntegralIdeal (p : HeightOneSpectrum (𝓞 F))
    (f : ℕ) : Function.HasFiniteMulSupport fun P : HeightOneSpectrum (𝓞 K) ↦
      if Ideal.relNorm (𝓞 F) P.asIdeal = p.asIdeal ^ f then P.asIdeal else 1 :=
  (finite_setOf_relNorm_eq F K p f).subset fun _ hP ↦ by
    change Ideal.relNorm (𝓞 F) _ = p.asIdeal ^ f
    by_contra hne
    simp [hne] at hP

theorem coe_relOstrowskiIdeal (p : HeightOneSpectrum (𝓞 F)) (f : ℕ) :
    (relOstrowskiIdeal F K p f : FractionalIdeal (𝓞 K)⁰ K) =
      relOstrowskiIntegralIdeal F K p f := by
  rw [relOstrowskiIdeal_def, relOstrowskiIntegralIdeal_def]
  have hfin := hasFiniteMulSupport_relOstrowskiIdeal F K p f
  have hfinI := hasFiniteMulSupport_relOstrowskiIntegralIdeal F K p f
  rw [← Units.coeHom_apply, map_finprod _ hfin,
    ← FractionalIdeal.coeIdealHom_apply (𝓞 K)⁰ K, map_finprod _ hfinI]
  congr 1; ext1 P
  simp only [FractionalIdeal.coeIdealHom_apply, Units.coeHom_apply]
  split_ifs
  · exact coe_unitOfPrime P K
  · simp

theorem count_relOstrowskiIdeal (p : HeightOneSpectrum (𝓞 F)) (f : ℕ)
    (P : HeightOneSpectrum (𝓞 K)) :
    FractionalIdeal.count K P (relOstrowskiIdeal F K p f : FractionalIdeal (𝓞 K)⁰ K) =
      if Ideal.relNorm (𝓞 F) P.asIdeal = p.asIdeal ^ f then 1 else 0 := by
  rw [relOstrowskiIdeal_def]
  have hfin := hasFiniteMulSupport_relOstrowskiIdeal F K p f
  rw [← Units.coeHom_apply, map_finprod _ hfin]
  have h_eq : (fun Q : HeightOneSpectrum (𝓞 K) ↦
      Units.coeHom (FractionalIdeal (𝓞 K)⁰ K)
        (if Ideal.relNorm (𝓞 F) Q.asIdeal = p.asIdeal ^ f then Q.unitOfPrime K else 1)) =
      fun Q : HeightOneSpectrum (𝓞 K) ↦ (Q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^
        (if Ideal.relNorm (𝓞 F) Q.asIdeal = p.asIdeal ^ f then (1 : ℤ) else 0) := by
    ext1 Q
    split_ifs <;> simp [coe_unitOfPrime]
  rw [h_eq, FractionalIdeal.count_finprod]
  exact (finite_setOf_relNorm_eq F K p f).subset fun _ hQ ↦ by
    change Ideal.relNorm (𝓞 F) _ = p.asIdeal ^ f
    by_contra hne
    simp [hne] at hQ

theorem relOstrowskiIntegralIdeal_ne_bot (p : HeightOneSpectrum (𝓞 F)) (f : ℕ) :
    relOstrowskiIntegralIdeal F K p f ≠ ⊥ := by
  intro hbot
  have h0 : (relOstrowskiIdeal F K p f : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := Units.ne_zero _
  rw [coe_relOstrowskiIdeal, hbot, FractionalIdeal.coeIdeal_bot] at h0
  exact h0 rfl

@[simp]
theorem relOstrowskiIdeal_zero (p : HeightOneSpectrum (𝓞 F)) :
    relOstrowskiIdeal F K p 0 = 1 := by
  apply FractionalIdeal.units_ext_count
  intro P
  rw [count_relOstrowskiIdeal, Units.val_one, FractionalIdeal.count_one]
  split_ifs with h
  · exfalso
    have h1 : Ideal.absNorm P.asIdeal = 1 := by
      calc
        Ideal.absNorm P.asIdeal = Ideal.absNorm (Ideal.relNorm (𝓞 F) P.asIdeal) :=
          (Ideal.absNorm_relNorm (𝓞 F) (𝓞 K) P.asIdeal).symm
        _ = Ideal.absNorm (p.asIdeal ^ 0) := by rw [h]
        _ = 1 := by rw [pow_zero]; exact map_one Ideal.absNorm
    exact P.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
  · rfl

/-- The **relative Pólya group** $\mathrm{Po}(K/F) \le \mathrm{Cl}(K)$, generated by the ideal
classes of all relative Ostrowski ideals $\Pi_{\mathfrak{p}^f}(K/F)$ for
$\mathfrak{p} \in \mathbb{P}_F$ and $f \ge 1$. -/
noncomputable def relPolyaGroup : Subgroup (ClassGroup (𝓞 K)) :=
  Subgroup.closure {c : ClassGroup (𝓞 K) |
    ∃ (p : HeightOneSpectrum (𝓞 F)) (f : ℕ), 1 ≤ f ∧
      c = ClassGroup.mk K (relOstrowskiIdeal F K p f)}

theorem relPolyaGroup_def :
    relPolyaGroup F K = Subgroup.closure {c : ClassGroup (𝓞 K) |
      ∃ (p : HeightOneSpectrum (𝓞 F)) (f : ℕ), 1 ≤ f ∧
        c = ClassGroup.mk K (relOstrowskiIdeal F K p f)} := by
  simp only [relPolyaGroup]

theorem mk_relOstrowskiIdeal_mem_relPolyaGroup (p : HeightOneSpectrum (𝓞 F)) {f : ℕ}
    (hf : 1 ≤ f) : ClassGroup.mk K (relOstrowskiIdeal F K p f) ∈ relPolyaGroup F K := by
  rw [relPolyaGroup_def]
  exact Subgroup.subset_closure ⟨p, f, hf, rfl⟩

theorem relPolyaGroup_le_iff {H : Subgroup (ClassGroup (𝓞 K))} :
    relPolyaGroup F K ≤ H ↔
      ∀ (p : HeightOneSpectrum (𝓞 F)) (f : ℕ), 1 ≤ f →
        ClassGroup.mk K (relOstrowskiIdeal F K p f) ∈ H := by
  rw [relPolyaGroup_def, Subgroup.closure_le]
  refine ⟨fun h p f hf ↦ h ⟨p, f, hf, rfl⟩, ?_⟩
  rintro h c ⟨p, f, hf, rfl⟩
  exact h p f hf

/-- The **Ostrowski quotient** of $K/F$:
$\mathrm{Ost}(K/F) := \mathrm{Po}(K/F) / (\mathrm{Po}(K/F) \cap \epsilon_{K/F}(\mathrm{Cl}(F)))$. -/
abbrev ostrowskiQuotient :=
  ↥(relPolyaGroup F K) ⧸ ((capitulationMap F K).range.subgroupOf (relPolyaGroup F K))

/-- A finite extension $K/F$ of number fields is **Ostrowski** if $\mathrm{Ost}(K/F)$ is trivial. -/
def IsOstrowskiExtension : Prop :=
  Subsingleton (ostrowskiQuotient F K)

theorem isOstrowskiExtension_iff_relPolyaGroup_le :
    IsOstrowskiExtension F K ↔ relPolyaGroup F K ≤ (capitulationMap F K).range := by
  simp only [IsOstrowskiExtension, QuotientGroup.subsingleton_iff, Subgroup.subgroupOf_eq_top]

end RelativePolya

/-! ### Section 2: Places, Ramification Locus, and $S$-Carriers -/

section Places

variable (F : Type*) [Field F] [NumberField F]

/-- The finite set $S_\infty$ of all archimedean places of a number field $F$. -/
noncomputable def archimedeanPlaces : Finset (Place F) :=
  Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩

theorem archimedeanPlaces_def :
    archimedeanPlaces F = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
  simp only [archimedeanPlaces]

@[simp]
theorem mem_archimedeanPlaces_inl (p : HeightOneSpectrum (𝓞 F)) :
    Sum.inl p ∉ archimedeanPlaces F := by
  simp [archimedeanPlaces_def]

@[simp]
theorem mem_archimedeanPlaces_inr (v : InfinitePlace F) :
    Sum.inr v ∈ archimedeanPlaces F := by
  simp [archimedeanPlaces_def]

theorem archimedeanPlaces_subset_iff {S : Finset (Place F)} :
    archimedeanPlaces F ⊆ S ↔ ∀ v : InfinitePlace F, Sum.inr v ∈ S := by
  rw [archimedeanPlaces_def, Finset.subset_iff]
  exact ⟨fun h v ↦ h (by simp), fun h x hx ↦ by
    rcases Finset.mem_map.mp hx with ⟨v, _, rfl⟩
    exact h v⟩

/-- The finite places (height-one primes of $\mathcal{O}_F$) belonging to a finite set of places
$S \subseteq \mathrm{Place}(F)$. -/
noncomputable def finitePlaces (S : Finset (Place F)) : Finset (HeightOneSpectrum (𝓞 F)) :=
  S.preimage Sum.inl Sum.inl_injective.injOn

omit [NumberField F] in
theorem finitePlaces_def (S : Finset (Place F)) :
    finitePlaces F S = S.preimage Sum.inl Sum.inl_injective.injOn := by
  simp only [finitePlaces]

omit [NumberField F] in
@[simp]
theorem mem_finitePlaces_iff {S : Finset (Place F)} {p : HeightOneSpectrum (𝓞 F)} :
    p ∈ finitePlaces F S ↔ Sum.inl p ∈ S := by
  simp [finitePlaces_def]

@[simp]
theorem finitePlaces_archimedeanPlaces :
    finitePlaces F (archimedeanPlaces F) = ∅ := by
  ext p
  simp

omit [NumberField F] in
theorem finitePlaces_mono {S₁ S₂ : Finset (Place F)} (h : S₁ ⊆ S₂) :
    finitePlaces F S₁ ⊆ finitePlaces F S₂ :=
  fun _ hp ↦ (mem_finitePlaces_iff F).mpr (h ((mem_finitePlaces_iff F).mp hp))

variable (K : Type*) [Field K] [NumberField K] [Algebra F K]

omit [NumberField F] in
/-- Finite and archimedean places of `K` lying above `S` are disjoint in `Place K`. -/
theorem placesAbove_disjoint (S : Finset (Place F)) :
    Disjoint
      ((HeightOneSpectrum.primesAbove_finite (𝓞 F) (𝓞 K)
          (finitePlaces F S).finite_toSet).toFinset.map ⟨Sum.inl, Sum.inl_injective⟩)
      ((@Finset.filter (InfinitePlace K)
        (fun w ↦ Sum.inr (w.comap (algebraMap F K)) ∈ S)
        (Classical.decPred _) Finset.univ).map ⟨Sum.inr, Sum.inr_injective⟩) :=
  Finset.disjoint_left.mpr fun _ hx hy ↦ by
    rcases Finset.mem_map.mp hx with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨_, _, h⟩
    simp at h

/-- Given an extension $K/F$ and a finite set of places $S$ of $F$, `placesAbove F K S` is the
finite set of places of $K$ lying above places in $S$. -/
noncomputable def placesAbove (S : Finset (Place F)) : Finset (Place K) :=
  ((HeightOneSpectrum.primesAbove_finite (𝓞 F) (𝓞 K)
      (finitePlaces F S).finite_toSet).toFinset.map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
    ((@Finset.filter (InfinitePlace K)
      (fun w ↦ Sum.inr (w.comap (algebraMap F K)) ∈ S)
      (Classical.decPred _) Finset.univ).map ⟨Sum.inr, Sum.inr_injective⟩)
    (placesAbove_disjoint F K S)

omit [NumberField F] in
theorem placesAbove_def (S : Finset (Place F)) :
    placesAbove F K S =
      ((HeightOneSpectrum.primesAbove_finite (𝓞 F) (𝓞 K)
        (finitePlaces F S).finite_toSet).toFinset.map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
      ((@Finset.filter (InfinitePlace K)
        (fun w ↦ Sum.inr (w.comap (algebraMap F K)) ∈ S)
        (Classical.decPred _) Finset.univ).map ⟨Sum.inr, Sum.inr_injective⟩)
      (placesAbove_disjoint F K S) := by
  simp only [placesAbove]

omit [NumberField F] in
@[simp]
theorem mem_placesAbove_inl {S : Finset (Place F)} {P : HeightOneSpectrum (𝓞 K)} :
    Sum.inl P ∈ placesAbove F K S ↔ P.under (𝓞 F) ∈ finitePlaces F S := by
  simp [placesAbove_def, mem_primesAbove_iff]

omit [NumberField F] in
@[simp]
theorem mem_placesAbove_inr {S : Finset (Place F)} {w : InfinitePlace K} :
    Sum.inr w ∈ placesAbove F K S ↔ Sum.inr (w.comap (algebraMap F K)) ∈ S := by
  simp [placesAbove_def]

omit [NumberField F] in
theorem finitePlaces_placesAbove (S : Finset (Place F)) :
    (finitePlaces K (placesAbove F K S) : Set (HeightOneSpectrum (𝓞 K))) =
      HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 K)
        (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F))) := by
  ext P
  simp [mem_primesAbove_iff]

theorem archimedeanPlaces_subset_placesAbove {S : Finset (Place F)}
    (hS : archimedeanPlaces F ⊆ S) : archimedeanPlaces K ⊆ placesAbove F K S := by
  rw [archimedeanPlaces_subset_iff]
  intro w
  rw [mem_placesAbove_inr]
  exact (archimedeanPlaces_subset_iff F).mp hS (w.comap (algebraMap F K))

/-- A finite extension $K/F$ of number fields is **unramified outside $S$** if every finite
prime $\mathfrak{p} \notin S$ and every infinite place lying over a place outside $S$ is
unramified in $K$. -/
def IsUnramifiedOutside (S : Finset (Place F)) : Prop :=
  TauCeti.NumberField.ramifiedSupport F K ⊆ finitePlaces F S ∧
    ∀ w : InfinitePlace K, Sum.inr (w.comap (algebraMap F K)) ∉ S → w.IsUnramified F

theorem isUnramifiedOutside_iff (S : Finset (Place F)) :
    IsUnramifiedOutside F K S ↔
      TauCeti.NumberField.ramifiedSupport F K ⊆ finitePlaces F S ∧
        ∀ w : InfinitePlace K, Sum.inr (w.comap (algebraMap F K)) ∉ S → w.IsUnramified F := by
  simp only [IsUnramifiedOutside]

theorem isUnramifiedOutside_iff_ramifiedSupport_subset {S : Finset (Place F)}
    (hS : archimedeanPlaces F ⊆ S) :
    IsUnramifiedOutside F K S ↔ TauCeti.NumberField.ramifiedSupport F K ⊆ finitePlaces F S := by
  rw [isUnramifiedOutside_iff]
  refine ⟨And.left, fun h ↦ ⟨h, fun w hw ↦ ?_⟩⟩
  exact absurd ((archimedeanPlaces_subset_iff F).mp hS _) hw

theorem isUnramifiedAt_of_isUnramifiedOutside {S : Finset (Place F)}
    (h : IsUnramifiedOutside F K S) {p : HeightOneSpectrum (𝓞 F)} (hp : Sum.inl p ∉ S)
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver p.asIdeal] :
    Algebra.IsUnramifiedAt (𝓞 F) Q := by
  have hp' : p ∉ TauCeti.NumberField.ramifiedSupport F K :=
    fun hmem ↦ hp (((mem_finitePlaces_iff F).mp (((isUnramifiedOutside_iff F K S).mp h).1 hmem)))
  exact TauCeti.NumberField.isUnramifiedAway_ramifiedSupport p hp' Q

theorem ramificationIdxIn_eq_one_of_isUnramifiedOutside [IsGalois F K]
    {S : Finset (Place F)} (h : IsUnramifiedOutside F K S) {p : HeightOneSpectrum (𝓞 F)}
    (hp : Sum.inl p ∉ S) : p.asIdeal.ramificationIdxIn (𝓞 K) = 1 := by
  obtain ⟨P, hPprime, hPover⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 K) p.asIdeal (by simp)
  have : P.IsPrime := hPprime
  have : P.LiesOver p.asIdeal := { over := hPover.symm }
  have hunr : Algebra.IsUnramifiedAt (𝓞 F) P :=
    isUnramifiedAt_of_isUnramifiedOutside F K h hp P
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx (A := 𝓞 F) (B := 𝓞 K)
    (G := K ≃ₐ[F] K) p.asIdeal P]
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt (R := 𝓞 F) (p := P)

end Places

/-! ### Canonical $S$-Arithmetic Carriers -/

section SCarriers

variable (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K]

/-- The ring of $S$-integers $\mathcal{O}_{F,S}$ of a number field $F$. -/
noncomputable abbrev sIntegers (S : Finset (Place F)) : Subalgebra (𝓞 F) F :=
  (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F))).integer F

/-- The ring of $S$-integers $\mathcal{O}_{K,S}$ for an extension $K/F$, where $S$ is lifted
to the places of $K$ above $S$. -/
noncomputable abbrev sIntegersAbove [Algebra F K] (S : Finset (Place F)) : Subalgebra (𝓞 K) K :=
  (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 K)
    (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F)))).integer K

/-- The group of $S$-units $U_{F,S}$ of a number field $F$. -/
noncomputable abbrev sUnits (S : Finset (Place F)) : Subgroup Fˣ :=
  (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F))).unit F

/-- The group of $S$-units $U_{K,S}$ of $K$ above $S \subseteq \mathrm{Place}(F)$. -/
noncomputable abbrev sUnitsAbove [Algebra F K] (S : Finset (Place F)) : Subgroup Kˣ :=
  (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 K)
    (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F)))).unit K

/-- The group $I(F)_S$ of invertible fractional ideals of $\mathcal{O}_{F,S}$. -/
abbrev sFractionalIdeals (S : Finset (Place F)) :=
  (FractionalIdeal (sIntegers F S)⁰ F)ˣ

/-- The group $I(K)_S$ of invertible fractional ideals of $\mathcal{O}_{K,S}$. -/
abbrev sFractionalIdealsAbove [Algebra F K] (S : Finset (Place F)) :=
  (FractionalIdeal (sIntegersAbove F K S)⁰ K)ˣ

/-- The subgroup $P(F)_S \le I(F)_S$ of principal fractional ideals of $\mathcal{O}_{F,S}$. -/
noncomputable abbrev sPrincipalIdeals (S : Finset (Place F)) : Subgroup (sFractionalIdeals F S) :=
  (toPrincipalIdeal (sIntegers F S) F).range

/-- The subgroup $P(K)_S \le I(K)_S$ of principal fractional ideals of $\mathcal{O}_{K,S}$. -/
noncomputable abbrev sPrincipalIdealsAbove [Algebra F K] (S : Finset (Place F)) :
    Subgroup (sFractionalIdealsAbove F K S) :=
  (toPrincipalIdeal (sIntegersAbove F K S) K).range

/-- The $S$-ideal class group $\mathrm{Cl}(F)_S = \mathrm{Cl}(\mathcal{O}_{F,S})$. -/
abbrev sClassGroup (S : Finset (Place F)) :=
  ClassGroup (sIntegers F S)

/-- The $S$-ideal class group $\mathrm{Cl}(K)_S = \mathrm{Cl}(\mathcal{O}_{K,S})$. -/
abbrev sClassGroupAbove [Algebra F K] (S : Finset (Place F)) :=
  ClassGroup (sIntegersAbove F K S)

theorem sIntegers_def (S : Finset (Place F)) :
    sIntegers F S = (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F))).integer F :=
  rfl

omit [NumberField F] in
theorem sIntegersAbove_def [Algebra F K] (S : Finset (Place F)) :
    sIntegersAbove F K S =
      (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 K)
        (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F)))).integer K :=
  rfl

theorem sUnits_def (S : Finset (Place F)) :
    sUnits F S = (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F))).unit F :=
  rfl

omit [NumberField F] in
theorem sUnitsAbove_def [Algebra F K] (S : Finset (Place F)) :
    sUnitsAbove F K S =
      (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 K)
        (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F)))).unit K :=
  rfl

theorem algebraMap_mem_sIntegersAbove [Algebra F K] (S : Finset (Place F))
    {x : F} (hx : x ∈ sIntegers F S) : algebraMap F K x ∈ sIntegersAbove F K S := by
  intro P hP
  have hp : P.under (𝓞 F) ∉ (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F))) := by
    rwa [mem_primesAbove_iff] at hP
  have hv : (P.under (𝓞 F)).valuation F x ≤ 1 := hx (P.under (𝓞 F)) hp
  rw [← HeightOneSpectrum.valuation_liesOver (A := 𝓞 F) (B := 𝓞 K) (K := F) (L := K)
    (v := P.under (𝓞 F)) (w := P) x]
  exact pow_le_one₀ (zero_le (a := (P.under (𝓞 F)).valuation F x)) hv

/-- The inclusion ring homomorphism $\mathcal{O}_{F,S} \to+* \mathcal{O}_{K,S}$. -/
noncomputable def sIntegersHom [Algebra F K] (S : Finset (Place F)) :
    ↥(sIntegers F S) →+* ↥(sIntegersAbove F K S) where
  toFun x := ⟨algebraMap F K x.1, algebraMap_mem_sIntegersAbove F K S x.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

@[simp]
theorem sIntegersHom_apply [Algebra F K] (S : Finset (Place F)) (x : ↥(sIntegers F S)) :
    (sIntegersHom F K S x : K) = algebraMap F K x.1 := by
  simp only [sIntegersHom]; rfl

/-- Canonical `Algebra` instance on $\mathcal{O}_{K,S}$ over $\mathcal{O}_{F,S}$ via
`sIntegersHom`. -/
noncomputable scoped instance instAlgebraSIntegersAbove [Algebra F K] (S : Finset (Place F)) :
    Algebra ↥(sIntegers F S) ↥(sIntegersAbove F K S) :=
  RingHom.toAlgebra (sIntegersHom F K S)

@[simp]
theorem algebraMap_sIntegersAbove_apply [Algebra F K] (S : Finset (Place F))
    (x : ↥(sIntegers F S)) :
    ((algebraMap ↥(sIntegers F S) ↥(sIntegersAbove F K S) x : ↥(sIntegersAbove F K S)) : K) =
      algebraMap F K x.1 := by
  change (sIntegersHom F K S x : K) = algebraMap F K x.1
  exact sIntegersHom_apply F K S x

/-- Scalar tower $\mathcal{O}_{F,S} \to \mathcal{O}_{K,S} \to K$. -/
noncomputable scoped instance instIsScalarTowerSIntegersAbove [Algebra F K]
    (S : Finset (Place F)) :
    IsScalarTower ↥(sIntegers F S) ↥(sIntegersAbove F K S) K := by
  exact IsScalarTower.of_algebraMap_eq' rfl

/-- Scalar tower $\mathcal{O}_{F,S} \to F \to K$. -/
noncomputable scoped instance instIsScalarTowerSIntegersField [Algebra F K]
    (S : Finset (Place F)) :
    IsScalarTower ↥(sIntegers F S) F K := by
  exact IsScalarTower.of_algebraMap_eq' rfl

/-- Torsion-freeness of $\mathcal{O}_{K,S}$ as an $\mathcal{O}_{F,S}$-module. -/
noncomputable scoped instance instModuleIsTorsionFreeSIntegersAbove [Algebra F K]
    (S : Finset (Place F)) :
    Module.IsTorsionFree ↥(sIntegers F S) ↥(sIntegersAbove F K S) :=
  Module.IsTorsionFree.of_smul_eq_zero fun {r x} h ↦ by
    have h0 : algebraMap F K r.1 * x.1 = 0 := congrArg Subtype.val h
    rcases mul_eq_zero.mp h0 with hr | hx
    · exact Or.inl (Subtype.ext ((algebraMap F K).injective (by simpa using hr)))
    · exact Or.inr (Subtype.ext hx)

end SCarriers

end Papers.arxiv_2312_09362
