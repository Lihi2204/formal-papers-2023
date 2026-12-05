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

public import Papers.arxiv_2312_09362.Defs
public import TauCeti.NumberTheory.ClassGroup.Equiv
public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction
public import TauCeti.RingTheory.DedekindDomain.SInteger.ClassGroup
public import TauCeti.RingTheory.FractionalIdeal.Operations
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.RingTheory.ClassGroup.Basic
import TauCeti.RingTheory.ClassGroup.Extension
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.DedekindDomain.SInteger.Spectrum
import TauCeti.RingTheory.DedekindDomain.SInteger.Unit

/-!
# $S$-Arithmetic Galois Actions, $S$-Capitulation, and $S$-Pólya Carriers

This module equips the canonical $S$-arithmetic carriers from `Defs.lean` with their natural
Galois actions for finite Galois extensions $K/F$, establishes integrality of $\mathcal{O}_{K,S}$
over $\mathcal{O}_{F,S}$, constructs the $S$-capitulation map
$\epsilon_{K/F,S} : \mathrm{Cl}(F)_S \to (\mathrm{Cl}(K)_S)^G$, and defines both the
$S$-relative Pólya group $\mathrm{Po}(K/F)_S$ (in $\mathrm{Cl}(K)_S$, as well as its literal
$\mathrm{Cl}(K)$-ambient variant) and the $S$-Ostrowski quotient $\mathrm{Ost}(K/F)_S$.

## Main declarations

* `Papers.«arxiv-2312.09362».sIntegersAut`, `instMulSemiringActionSIntegersAbove`,
  `instMulDistribMulActionSFractionalIdealsAbove`, `instMulDistribMulActionSPrincipalIdealsAbove`,
  `instMulDistribMulActionSClassGroupAbove`: scoped Galois actions of $K \simeq_F K$ on
  $\mathcal{O}_{K,S}$, $I(K)_S$, $P(K)_S$, and $\mathrm{Cl}(K)_S$.
* `Papers.«arxiv-2312.09362».instIsIntegralSIntegersAbove`: integrality of $\mathcal{O}_{K,S}$
  over $\mathcal{O}_{F,S}$.
* `Papers.«arxiv-2312.09362».sFractionalExtendedHom`, `sFractionalExtendedHomToFixed`,
  `sCapitulationHom`, `sCapitulationMap`: extension of $S$-fractional ideals $I(F)_S \to (I(K)_S)^G$
  and the $S$-capitulation map $\epsilon_{K/F,S} : \mathrm{Cl}(F)_S \to (\mathrm{Cl}(K)_S)^G$.
* `Papers.«arxiv-2312.09362».sRelOstrowskiIdeal`, `literalSRelPolyaGroup`, `sRelPolyaGroup`,
  `sOstrowskiQuotient`, `IsSOstrowskiExtension`: relative $S$-Ostrowski ideals, the $S$-relative
  Pólya group $\mathrm{Po}(K/F)_S$, and the $S$-Ostrowski quotient $\mathrm{Ost}(K/F)_S$.
* `Papers.«arxiv-2312.09362».sClassGroupArchimedeanEquiv`,
  `sClassGroupAboveArchimedeanEquiv`: canonical identifications at $S = S_\infty$.

## Source correspondence

* `main.tex` (`arXiv:2312.09362v1`):
  - Equation `\label{definition, S-capitulation map}` (`main.tex:281-283`)
  - Definition `\label{definition, S-relative Polya group}` (`main.tex:319-324`)
  - Definition `\label{definition, S-relative Ostrowski group}` (`main.tex:392-399`)

## Formalization notes

* Literal Definition 2.3 (`main.tex:319-324`) places $\mathrm{Po}(K/F)_S$ inside $\mathrm{Cl}(K)$
  (`literalSRelPolyaGroup`), whereas Corollary 2.6 and Definitions 2.7–2.8 require
  $\mathrm{Po}(K/F)_S$ inside $\mathrm{Cl}(K)_S$ (`sRelPolyaGroup`). Both are formalized and linked
  via `sRelPolyaGroup_eq_map_literalSRelPolyaGroup`. See `Counterexamples.lean` and `README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2312_09362

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField TauCeti.GlobalNumberFields
open scoped Papers.arxiv_2312_09362 nonZeroDivisors Pointwise

/-! ### Galois Actions on $S$-Integers, $S$-Ideals, and $S$-Class Groups -/

section GaloisAction

variable {F K : Type*} [Field F] [Field K] [NumberField K] [Algebra F K]

omit [NumberField K] in
private theorem smul_under_ringEquiv_eq (σ : K ≃ₐ[F] K) (P : HeightOneSpectrum (𝓞 K)) :
    (HeightOneSpectrum.equivOfRingEquiv
      (MulSemiringAction.toRingEquiv (K ≃ₐ[F] K) (𝓞 K) σ⁻¹) P).under (𝓞 F) =
      P.under (𝓞 F) := by
  ext a
  let e : 𝓞 K ≃+* 𝓞 K := MulSemiringAction.toRingEquiv (K ≃ₐ[F] K) (𝓞 K) σ⁻¹
  simp only [HeightOneSpectrum.under_asIdeal, Ideal.mem_comap,
    HeightOneSpectrum.asIdeal_equivOfRingEquiv]
  rw [Ideal.mem_map_iff_of_surjective _ e.surjective]
  have hfix : e (algebraMap (𝓞 F) (𝓞 K) a) = algebraMap (𝓞 F) (𝓞 K) a := by
    apply Subtype.ext
    change σ⁻¹ (algebraMap (𝓞 F) K a) = algebraMap (𝓞 F) K a
    rw [IsScalarTower.algebraMap_apply (𝓞 F) F K a, AlgEquiv.commutes]
  constructor
  · rintro ⟨x, hx, hxe⟩
    have : x = algebraMap (𝓞 F) (𝓞 K) a := e.injective (hxe.trans hfix.symm)
    rwa [← this]
  · intro ha
    exact ⟨algebraMap (𝓞 F) (𝓞 K) a, ha, hfix⟩

/-- The ring of $S$-integers $\mathcal{O}_{K,S}$ is preserved by every $F$-automorphism of $K$. -/
theorem smul_mem_sIntegersAbove (S : Finset (Place F)) (σ : K ≃ₐ[F] K) {x : K}
    (hx : x ∈ sIntegersAbove F K S) : σ x ∈ sIntegersAbove F K S := by
  intro P hP
  let e : 𝓞 K ≃+* 𝓞 K := MulSemiringAction.toRingEquiv (K ≃ₐ[F] K) (𝓞 K) σ⁻¹
  let eSigma : 𝓞 K ≃+* 𝓞 K := MulSemiringAction.toRingEquiv (K ≃ₐ[F] K) (𝓞 K) σ
  let Q : HeightOneSpectrum (𝓞 K) := HeightOneSpectrum.equivOfRingEquiv e P
  have hPQ : P.asIdeal = σ • Q.asIdeal := by
    ext y
    change y ∈ P.asIdeal ↔ y ∈ Ideal.map (eSigma : 𝓞 K →+* 𝓞 K) Q.asIdeal
    rw [Ideal.mem_map_iff_of_surjective (eSigma : 𝓞 K →+* 𝓞 K) eSigma.surjective]
    have hinj : ∀ z : 𝓞 K,
        (MulSemiringAction.toRingEquiv (K ≃ₐ[F] K) (𝓞 K) σ) (e z) = z := by
      intro z
      simp [e, MulSemiringAction.toRingEquiv_apply_apply]
    constructor
    · intro hy
      refine ⟨e y, ?_, hinj y⟩
      rw [HeightOneSpectrum.asIdeal_equivOfRingEquiv]
      exact Ideal.mem_map_of_mem _ hy
    · rintro ⟨z, hz, rfl⟩
      rw [HeightOneSpectrum.asIdeal_equivOfRingEquiv,
        Ideal.mem_map_iff_of_surjective _ e.surjective] at hz
      rcases hz with ⟨w, hw, rfl⟩
      change eSigma (e w) ∈ P.asIdeal
      rw [show eSigma (e w) = w from hinj w]
      exact hw
  have hQ : Q ∉ HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 K)
      (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F))) := by
    rw [mem_primesAbove_iff, smul_under_ringEquiv_eq]
    rwa [mem_primesAbove_iff] at hP
  rw [HeightOneSpectrum.valuation_apply_eq_of_asIdeal_eq_smul σ hPQ x]
  exact hx Q hQ

variable (F K)

/-- The ring automorphism of $\mathcal{O}_{K,S}$ induced by $\sigma \in \mathrm{Aut}(K/F)$. -/
noncomputable def sIntegersAut (S : Finset (Place F)) (σ : K ≃ₐ[F] K) :
    ↥(sIntegersAbove F K S) ≃+* ↥(sIntegersAbove F K S) where
  toFun x := ⟨σ x.1, smul_mem_sIntegersAbove S σ x.2⟩
  invFun x := ⟨σ⁻¹ x.1, smul_mem_sIntegersAbove S σ⁻¹ x.2⟩
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

@[simp]
theorem coe_sIntegersAut_apply (S : Finset (Place F)) (σ : K ≃ₐ[F] K)
    (x : ↥(sIntegersAbove F K S)) :
    (sIntegersAut F K S σ x : K) = σ x.1 := by
  simp only [sIntegersAut]; rfl

@[simp]
theorem sIntegersAut_one (S : Finset (Place F)) :
    sIntegersAut F K S (1 : K ≃ₐ[F] K) = RingEquiv.refl _ := by
  ext x
  simp

theorem sIntegersAut_mul (S : Finset (Place F)) (σ τ : K ≃ₐ[F] K) :
    sIntegersAut F K S (σ * τ) = (sIntegersAut F K S τ).trans (sIntegersAut F K S σ) := by
  ext x
  simp [AlgEquiv.mul_apply]

/-- Scoped `MulSemiringAction` of $\mathrm{Aut}(K/F)$ on $\mathcal{O}_{K,S}$. -/
noncomputable scoped instance instMulSemiringActionSIntegersAbove (S : Finset (Place F)) :
    MulSemiringAction (K ≃ₐ[F] K) ↥(sIntegersAbove F K S) where
  smul σ x := sIntegersAut F K S σ x
  one_smul x := by change sIntegersAut F K S 1 x = x; simp
  mul_smul σ τ x := by
    change sIntegersAut F K S (σ * τ) x = sIntegersAut F K S σ (sIntegersAut F K S τ x)
    simp [sIntegersAut_mul]
  smul_zero σ := map_zero (sIntegersAut F K S σ)
  smul_add σ x y := map_add (sIntegersAut F K S σ) x y
  smul_one σ := map_one (sIntegersAut F K S σ)
  smul_mul σ x y := map_mul (sIntegersAut F K S σ) x y

@[simp]
theorem coe_smul_sIntegersAbove (S : Finset (Place F)) (σ : K ≃ₐ[F] K)
    (x : ↥(sIntegersAbove F K S)) :
    ((σ • x : ↥(sIntegersAbove F K S)) : K) = σ x.1 := by
  change (sIntegersAut F K S σ x : K) = σ x.1
  exact coe_sIntegersAut_apply F K S σ x

theorem ringEquivOfRingEquiv_sIntegersAut (S : Finset (Place F)) (σ : K ≃ₐ[F] K) :
    IsFractionRing.ringEquivOfRingEquiv (K := K) (L := K) (sIntegersAut F K S σ) =
      σ.toRingEquiv := by
  ext x
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := ↥(sIntegersAbove F K S)) x
  rw [map_div₀, map_div₀, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  change ((sIntegersAut F K S σ a : ↥(sIntegersAbove F K S)) : K) /
      ((sIntegersAut F K S σ b : ↥(sIntegersAbove F K S)) : K) = σ (a : K) / σ (b : K)
  simp only [coe_sIntegersAut_apply]

/-- Scoped `MulDistribMulAction` of $\mathrm{Aut}(K/F)$ on the group $I(K)_S$ of invertible
$S$-fractional ideals of $K$. -/
noncomputable scoped instance instMulDistribMulActionSFractionalIdealsAbove
    (S : Finset (Place F)) :
    MulDistribMulAction (K ≃ₐ[F] K) (sFractionalIdealsAbove F K S) where
  smul σ I := Units.mapEquiv
    (FractionalIdeal.ringEquivOfRingEquiv K K (sIntegersAut F K S σ)).toMulEquiv I
  one_smul I := by
    ext1
    change (FractionalIdeal.ringEquivOfRingEquiv K K (sIntegersAut F K S 1) I.1 :
      FractionalIdeal (sIntegersAbove F K S)⁰ K) = I.1
    rw [sIntegersAut_one, FractionalIdeal.ringEquivOfRingEquiv_refl]
    rfl
  mul_smul σ τ I := by
    ext1
    change (FractionalIdeal.ringEquivOfRingEquiv K K (sIntegersAut F K S (σ * τ)) I.1 :
      FractionalIdeal (sIntegersAbove F K S)⁰ K) =
      FractionalIdeal.ringEquivOfRingEquiv K K (sIntegersAut F K S σ)
        (FractionalIdeal.ringEquivOfRingEquiv K K (sIntegersAut F K S τ) I.1)
    rw [sIntegersAut_mul, FractionalIdeal.ringEquivOfRingEquiv_trans_apply K K K]
  smul_mul σ I J := map_mul _ I J
  smul_one σ := map_one _

theorem smul_sFractionalIdealsAbove_def (S : Finset (Place F)) (σ : K ≃ₐ[F] K)
    (I : sFractionalIdealsAbove F K S) :
    σ • I = Units.mapEquiv
      (FractionalIdeal.ringEquivOfRingEquiv K K (sIntegersAut F K S σ)).toMulEquiv I := by
  rfl

@[simp]
theorem coe_smul_sFractionalIdealsAbove (S : Finset (Place F)) (σ : K ≃ₐ[F] K)
    (I : sFractionalIdealsAbove F K S) :
    ((σ • I : sFractionalIdealsAbove F K S) : FractionalIdeal (sIntegersAbove F K S)⁰ K) =
      FractionalIdeal.ringEquivOfRingEquiv K K (sIntegersAut F K S σ)
        (I : FractionalIdeal (sIntegersAbove F K S)⁰ K) := by
  rw [smul_sFractionalIdealsAbove_def]
  rfl

theorem mem_coe_smul_sFractionalIdealsAbove_iff (S : Finset (Place F)) (σ : K ≃ₐ[F] K)
    (I : sFractionalIdealsAbove F K S) (x : K) :
    x ∈ ((σ • I : sFractionalIdealsAbove F K S) : FractionalIdeal (sIntegersAbove F K S)⁰ K) ↔
      σ⁻¹ x ∈ (I : FractionalIdeal (sIntegersAbove F K S)⁰ K) := by
  have := RingHomInvPair.of_ringEquiv (sIntegersAut F K S σ)
  have := RingHomInvPair.of_ringEquiv (sIntegersAut F K S σ).symm
  rw [coe_smul_sFractionalIdealsAbove, ← FractionalIdeal.mem_coeToSubmodule,
    ← FractionalIdeal.val_eq_coe,
    FractionalIdeal.ringEquivOfRingEquiv_apply_val]
  change x ∈ Submodule.map
      (IsFractionRing.semilinearEquivOfRingEquiv K K (sIntegersAut F K S σ)).toLinearMap
      (I : FractionalIdeal (sIntegersAbove F K S)⁰ K).val ↔ _
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change σ⁻¹ (IsFractionRing.ringEquivOfRingEquiv (sIntegersAut F K S σ) y) ∈ _
    rw [ringEquivOfRingEquiv_sIntegersAut]
    simpa using hy
  · intro hx
    refine ⟨σ⁻¹ x, hx, ?_⟩
    change IsFractionRing.ringEquivOfRingEquiv (sIntegersAut F K S σ) (σ⁻¹ x) = x
    rw [ringEquivOfRingEquiv_sIntegersAut]
    simp

@[simp]
theorem smul_toPrincipalIdeal_sIntegersAbove (S : Finset (Place F)) (σ : K ≃ₐ[F] K) (u : Kˣ) :
    σ • toPrincipalIdeal (sIntegersAbove F K S) K u =
      toPrincipalIdeal (sIntegersAbove F K S) K (σ • u) := by
  ext1
  rw [coe_smul_sFractionalIdealsAbove, coe_toPrincipalIdeal, coe_toPrincipalIdeal,
    FractionalIdeal.ringEquivOfRingEquiv_spanSingleton, ringEquivOfRingEquiv_sIntegersAut]
  rfl

theorem toPrincipalIdeal_sIntegersAbove_eq_one_iff (S : Finset (Place F)) (u : Kˣ) :
    toPrincipalIdeal (sIntegersAbove F K S) K u = 1 ↔ u ∈ sUnitsAbove F K S := by
  rw [FractionalIdeal.toPrincipalIdeal_eq_one_iff]
  constructor
  · rintro ⟨a, ha⟩
    have hu : (u : K) = (a : ↥(sIntegersAbove F K S)).1 := by
      simpa using (congrArg Units.val ha).symm
    have huinv : ((u⁻¹ : Kˣ) : K) =
        ((a⁻¹ : (sIntegersAbove F K S)ˣ) : ↥(sIntegersAbove F K S)).1 := by
      have hmul : (u : K) *
          ((a⁻¹ : (sIntegersAbove F K S)ˣ) : ↥(sIntegersAbove F K S)).1 = 1 := by
        rw [hu]
        have h1 : (a * a⁻¹ : (sIntegersAbove F K S)ˣ) = 1 := mul_inv_cancel a
        have h2 : (a : ↥(sIntegersAbove F K S)).1 *
            ((a⁻¹ : (sIntegersAbove F K S)ˣ) : ↥(sIntegersAbove F K S)).1 = 1 := by
          simpa only [Units.val_mul, Subalgebra.coe_mul, Units.val_one, OneMemClass.coe_one]
            using congrArg (fun z : (sIntegersAbove F K S)ˣ ↦
              (z : ↥(sIntegersAbove F K S)).1) h1
        exact h2
      rw [Units.val_inv_eq_inv_val]
      exact inv_eq_of_mul_eq_one_right hmul
    refine (Set.mem_unit_iff _ K).mpr fun P hP ↦ ?_
    have h1 : P.valuation K (u : K) ≤ 1 := hu ▸ (a : ↥(sIntegersAbove F K S)).2 P hP
    have h2 : P.valuation K ((u⁻¹ : Kˣ) : K) ≤ 1 :=
      huinv ▸ ((a⁻¹ : (sIntegersAbove F K S)ˣ) : ↥(sIntegersAbove F K S)).2 P hP
    rw [Units.val_inv_eq_inv_val, map_inv₀] at h2
    have hne : P.valuation K (u : K) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact u.ne_zero
    exact le_antisymm h1 ((inv_le_one₀ (pos_iff_ne_zero.mpr hne)).mp h2)
  · intro hu
    let e := Set.unitEquivUnitsInteger
      (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 K)
        (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F)))) K
    exact ⟨e ⟨u, hu⟩, rfl⟩

/-- Principal $S$-fractional ideals are stable under $\mathrm{Aut}(K/F)$. -/
theorem smul_mem_sPrincipalIdealsAbove (S : Finset (Place F)) (σ : K ≃ₐ[F] K)
    {I : sFractionalIdealsAbove F K S} (hI : I ∈ sPrincipalIdealsAbove F K S) :
    σ • I ∈ sPrincipalIdealsAbove F K S := by
  rcases hI with ⟨u, rfl⟩
  exact ⟨σ • u, (smul_toPrincipalIdeal_sIntegersAbove F K S σ u).symm⟩

/-- Scoped `SMul` of $\mathrm{Aut}(K/F)$ on $P(K)_S$. -/
noncomputable scoped instance instSMulSPrincipalIdealsAbove (S : Finset (Place F)) :
    SMul (K ≃ₐ[F] K) (sPrincipalIdealsAbove F K S) where
  smul σ I := ⟨σ • I.1, smul_mem_sPrincipalIdealsAbove F K S σ I.2⟩

/-- Scoped `MulDistribMulAction` of $\mathrm{Aut}(K/F)$ on $P(K)_S$. -/
noncomputable scoped instance instMulDistribMulActionSPrincipalIdealsAbove
    (S : Finset (Place F)) :
    MulDistribMulAction (K ≃ₐ[F] K) (sPrincipalIdealsAbove F K S) :=
  Subtype.coe_injective.mulDistribMulAction (sPrincipalIdealsAbove F K S).subtype fun _ _ ↦ rfl

@[simp]
theorem coe_smul_sPrincipalIdealsAbove (S : Finset (Place F)) (σ : K ≃ₐ[F] K)
    (I : sPrincipalIdealsAbove F K S) :
    ((σ • I : sPrincipalIdealsAbove F K S) : sFractionalIdealsAbove F K S) = σ • (I : _) :=
  rfl

/-- Scoped `MulDistribMulAction` of $\mathrm{Aut}(K/F)$ on $\mathrm{Cl}(K)_S$. -/
noncomputable scoped instance instMulDistribMulActionSClassGroupAbove (S : Finset (Place F)) :
    MulDistribMulAction (K ≃ₐ[F] K) (sClassGroupAbove F K S) where
  smul σ c := ClassGroup.mulEquiv (sIntegersAut F K S σ) c
  one_smul c := by
    change ClassGroup.mulEquiv (sIntegersAut F K S 1) c = c
    rw [sIntegersAut_one, ClassGroup.mulEquiv_refl_apply]
  mul_smul σ τ c := by
    change ClassGroup.mulEquiv (sIntegersAut F K S (σ * τ)) c =
      ClassGroup.mulEquiv (sIntegersAut F K S σ) (ClassGroup.mulEquiv (sIntegersAut F K S τ) c)
    rw [sIntegersAut_mul, ClassGroup.mulEquiv_trans_apply]
  smul_mul σ c₁ c₂ := map_mul _ c₁ c₂
  smul_one σ := map_one _

@[simp]
theorem smul_classGroup_mk_sIntegersAbove (S : Finset (Place F)) (σ : K ≃ₐ[F] K)
    (I : sFractionalIdealsAbove F K S) :
    σ • ClassGroup.mk K I = ClassGroup.mk K (σ • I) := by
  change ClassGroup.mulEquiv (sIntegersAut F K S σ) (ClassGroup.mk K I) = _
  rw [ClassGroup.mulEquiv_mk K (sIntegersAut F K S σ) I]
  rfl

end GaloisAction

/-! ### Classical Ring-of-Integers Galois Actions and $S = S_\infty$ Identifications -/

section ClassicalActions

variable (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

/-- Scoped `MulDistribMulAction` of $\mathrm{Aut}(K/F)$ on the fractional ideals $I(K)$. -/
noncomputable scoped instance instMulDistribMulActionFractionalIdeals :
    MulDistribMulAction (K ≃ₐ[F] K) (FractionalIdeal (𝓞 K)⁰ K)ˣ where
  smul σ I := Units.mapEquiv
    (FractionalIdeal.ringEquivOfRingEquiv K K
      (NumberField.RingOfIntegers.mapAlgEquiv σ).toRingEquiv).toMulEquiv I
  one_smul I := by
    ext1
    change (FractionalIdeal.ringEquivOfRingEquiv K K
        (NumberField.RingOfIntegers.mapAlgEquiv (1 : K ≃ₐ[F] K)).toRingEquiv I.1 :
      FractionalIdeal (𝓞 K)⁰ K) = I.1
    have h1 : (NumberField.RingOfIntegers.mapAlgEquiv (1 : K ≃ₐ[F] K)).toRingEquiv =
        RingEquiv.refl (𝓞 K) := by
      ext x; rfl
    rw [h1, FractionalIdeal.ringEquivOfRingEquiv_refl]
    rfl
  mul_smul σ τ I := by
    ext1
    have hmul : (NumberField.RingOfIntegers.mapAlgEquiv (σ * τ)).toRingEquiv =
        (NumberField.RingOfIntegers.mapAlgEquiv τ).toRingEquiv.trans
          (NumberField.RingOfIntegers.mapAlgEquiv σ).toRingEquiv := by
      ext x; rfl
    change (FractionalIdeal.ringEquivOfRingEquiv K K
        (NumberField.RingOfIntegers.mapAlgEquiv (σ * τ)).toRingEquiv I.1 :
      FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.ringEquivOfRingEquiv K K
        (NumberField.RingOfIntegers.mapAlgEquiv σ).toRingEquiv
        (FractionalIdeal.ringEquivOfRingEquiv K K
          (NumberField.RingOfIntegers.mapAlgEquiv τ).toRingEquiv I.1)
    rw [hmul, FractionalIdeal.ringEquivOfRingEquiv_trans_apply K K K]
  smul_mul σ I J := map_mul _ I J
  smul_one σ := map_one _

/-- Scoped `MulDistribMulAction` of $\mathrm{Aut}(K/F)$ on the class group $\mathrm{Cl}(K)$. -/
noncomputable scoped instance instMulDistribMulActionClassGroup :
    MulDistribMulAction (K ≃ₐ[F] K) (ClassGroup (𝓞 K)) where
  smul σ c := ClassGroup.mulEquiv (NumberField.RingOfIntegers.mapAlgEquiv σ).toRingEquiv c
  one_smul c := by
    have h1 : (NumberField.RingOfIntegers.mapAlgEquiv (1 : K ≃ₐ[F] K)).toRingEquiv =
        RingEquiv.refl (𝓞 K) := by
      ext x; rfl
    change ClassGroup.mulEquiv _ c = c
    rw [h1, ClassGroup.mulEquiv_refl_apply]
  mul_smul σ τ c := by
    have hmul : (NumberField.RingOfIntegers.mapAlgEquiv (σ * τ)).toRingEquiv =
        (NumberField.RingOfIntegers.mapAlgEquiv τ).toRingEquiv.trans
          (NumberField.RingOfIntegers.mapAlgEquiv σ).toRingEquiv := by
      ext x; rfl
    change ClassGroup.mulEquiv _ c =
      ClassGroup.mulEquiv (NumberField.RingOfIntegers.mapAlgEquiv σ).toRingEquiv
        (ClassGroup.mulEquiv (NumberField.RingOfIntegers.mapAlgEquiv τ).toRingEquiv c)
    rw [hmul, ClassGroup.mulEquiv_trans_apply]
  smul_mul σ c₁ c₂ := map_mul _ c₁ c₂
  smul_one σ := map_one _

omit [NumberField F] in
@[simp]
theorem smul_classGroup_mk (σ : K ≃ₐ[F] K) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    σ • ClassGroup.mk K I = ClassGroup.mk K (σ • I) := by
  change ClassGroup.mulEquiv (NumberField.RingOfIntegers.mapAlgEquiv σ).toRingEquiv
      (ClassGroup.mk K I) = _
  rw [ClassGroup.mulEquiv_mk K (NumberField.RingOfIntegers.mapAlgEquiv σ).toRingEquiv I]
  rfl

/-- Canonical identification $\mathrm{Cl}(F)_{S_\infty} \simeq^* \mathrm{Cl}(F)$. -/
noncomputable def sClassGroupArchimedeanEquiv :
    sClassGroup F (archimedeanPlaces F) ≃* ClassGroup (𝓞 F) :=
  (IsDedekindDomain.integerClassGroupEquiv F _).trans
    ((QuotientGroup.quotientMulEquivOfEq (by simp)).trans QuotientGroup.quotientBot)

/-- Canonical identification $\mathrm{Cl}(K)_{S_\infty} \simeq^* \mathrm{Cl}(K)$. -/
noncomputable def sClassGroupAboveArchimedeanEquiv :
    sClassGroupAbove F K (archimedeanPlaces F) ≃* ClassGroup (𝓞 K) :=
  (IsDedekindDomain.integerClassGroupEquiv K _).trans
    ((QuotientGroup.quotientMulEquivOfEq (by
      have h : HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 K)
          (finitePlaces F (archimedeanPlaces F) : Set (HeightOneSpectrum (𝓞 F))) = ∅ := by
        simp [HeightOneSpectrum.primesAbove_empty]
      rw [h, Set.image_empty, Subgroup.closure_empty])).trans QuotientGroup.quotientBot)

/-- Canonical identification $U_{F,S_\infty} \simeq^* \mathcal{O}_F^\times$. -/
noncomputable def sUnitsArchimedeanEquiv :
    ↥(sUnits F (archimedeanPlaces F)) ≃* (𝓞 F)ˣ :=
  (MulEquiv.subgroupCongr (by
    rw [sUnits_def, finitePlaces_archimedeanPlaces, Finset.coe_empty])).trans
      (Set.unitEmptyEquivUnits F)

/-- Canonical identification $U_{K,S_\infty} \simeq^* \mathcal{O}_K^\times$. -/
noncomputable def sUnitsAboveArchimedeanEquiv :
    ↥(sUnitsAbove F K (archimedeanPlaces F)) ≃* (𝓞 K)ˣ :=
  (MulEquiv.subgroupCongr (by
    rw [sUnitsAbove_def, finitePlaces_archimedeanPlaces, Finset.coe_empty,
      HeightOneSpectrum.primesAbove_empty])).trans (Set.unitEmptyEquivUnits K)

end ClassicalActions

/-! ### Integrality, $S$-Capitulation, $S$-Relative Pólya Groups, and $S$-Ostrowski Quotients -/

section SPolyaOstrowski

variable (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

private theorem exists_pow_mul_le_one_withZero {a : WithZero (Multiplicative ℤ)}
    (ha0 : a ≠ 0) (ha1 : a < 1) (b : WithZero (Multiplicative ℤ)) :
    ∃ n : ℕ, a ^ n * b ≤ 1 := by
  by_cases hb : b ≤ 1
  · exact ⟨0, by simpa using hb⟩
  · have hb0 : b ≠ 0 := fun h ↦ hb (by simp [h])
    obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp ha0
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hb0
    have hk_neg : Multiplicative.toAdd k ≤ -1 := by
      have : k < 1 := by
        rw [← hk] at ha1
        exact WithZero.coe_lt_coe.mp ha1
      exact Int.le_sub_one_of_lt (Multiplicative.toAdd_lt.mpr this)
    refine ⟨(Multiplicative.toAdd m).natAbs, ?_⟩
    rw [← hk, ← hm, ← WithZero.coe_pow, ← WithZero.coe_mul, WithZero.coe_le_one]
    change Multiplicative.toAdd (k ^ (Multiplicative.toAdd m).natAbs * m) ≤ 0
    rw [toAdd_mul, toAdd_pow, nsmul_eq_mul]
    have hk_mul : ((Multiplicative.toAdd m).natAbs : ℤ) * Multiplicative.toAdd k ≤
        -((Multiplicative.toAdd m).natAbs : ℤ) := by
      have := mul_le_mul_of_nonneg_left hk_neg (Int.natCast_nonneg (Multiplicative.toAdd m).natAbs)
      simpa [mul_neg, mul_one] using this
    linarith [Int.le_natAbs (a := Multiplicative.toAdd m)]

/-- $\mathcal{O}_{K,S}$ is integral over $\mathcal{O}_{F,S}$ for any finite extension $K/F$
and any finite set of places $S$ of $F$. -/
noncomputable scoped instance instIsIntegralSIntegersAbove (S : Finset (Place F)) :
    Algebra.IsIntegral ↥(sIntegers F S) ↥(sIntegersAbove F K S) := by
  refine ⟨fun x ↦ ?_⟩
  classical
  let h := Nat.card (ClassGroup (𝓞 F))
  have hprinc : ∀ p : HeightOneSpectrum (𝓞 F), (p.asIdeal ^ h).IsPrincipal := fun p ↦
    Ideal.isPrincipal_pow_natCard_classGroup p.asIdeal
  let π : HeightOneSpectrum (𝓞 F) → 𝓞 F := fun p ↦
    @Submodule.IsPrincipal.generator _ _ _ _ _ (p.asIdeal ^ h) (hprinc p)
  have hgen : ∀ p : HeightOneSpectrum (𝓞 F), p.asIdeal ^ h = Ideal.span {π p} := fun p ↦
    (@Ideal.span_singleton_generator (𝓞 F) _ (p.asIdeal ^ h) (hprinc p)).symm
  have hπ_ne : ∀ p : HeightOneSpectrum (𝓞 F), π p ≠ 0 := fun p h0 ↦ by
    have hbot := hgen p
    rw [h0, Ideal.span_singleton_zero] at hbot
    exact pow_ne_zero h p.ne_bot hbot
  have hπ_mem : ∀ p : HeightOneSpectrum (𝓞 F), π p ∈ p.asIdeal := fun p ↦
    Ideal.pow_le_self Nat.card_pos.ne' (hgen p ▸ Ideal.subset_span rfl)
  have hπ_notMem : ∀ p ∈ finitePlaces F S, ∀ q ∉ finitePlaces F S, π p ∉ q.asIdeal := by
    intro p hp q hq hmem
    have hle : p.asIdeal ^ h ≤ q.asIdeal := by
      rw [hgen p, Ideal.span_le, Set.singleton_subset_iff]
      exact hmem
    have hpq : p.asIdeal ≤ q.asIdeal := fun y hy ↦
      q.isPrime.mem_of_pow_mem h (hle (Ideal.pow_mem_pow hy h))
    exact hq (by
      have heq : p = q := HeightOneSpectrum.ext (p.isMaximal.eq_of_le q.isPrime.ne_top hpq)
      rwa [← heq])
  let π₀ : 𝓞 F := ∏ p ∈ finitePlaces F S, π p
  have hπ₀_ne : π₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ ↦ hπ_ne p
  let d₀ : F := algebraMap (𝓞 F) F π₀
  have hd₀_ne : d₀ ≠ 0 := (FaithfulSMul.algebraMap_injective (𝓞 F) F).ne hπ₀_ne
  have hd₀_val : ∀ q ∉ finitePlaces F S, q.valuation F d₀ = 1 := by
    intro q hq
    change q.valuation F (algebraMap (𝓞 F) F (∏ p ∈ finitePlaces F S, π p)) = 1
    rw [map_prod, map_prod]
    refine Finset.prod_eq_one fun p hp ↦ ?_
    rw [q.valuation_of_algebraMap, q.intValuation_eq_one_iff]
    exact hπ_notMem p hp q hq
  have hd₀_inv_mem : d₀⁻¹ ∈ sIntegers F S := fun q hq ↦ by
    rw [map_inv₀, hd₀_val q hq, inv_one]
  let S_K := (HeightOneSpectrum.primesAbove_finite (𝓞 F) (𝓞 K)
    (finitePlaces F S).finite_toSet).toFinset
  have hP_lt : ∀ P ∈ S_K,
      0 < P.valuation K (algebraMap F K d₀) ∧ P.valuation K (algebraMap F K d₀) < 1 := by
    intro P hP
    have hP' : P ∈ HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 K)
        (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F))) := by
      simpa [S_K] using hP
    have hp_mem : P.under (𝓞 F) ∈ finitePlaces F S := (mem_primesAbove_iff _ _ _ _).mp hP'
    have hval_ne : P.valuation K (algebraMap F K d₀) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact (map_ne_zero (algebraMap F K)).mpr hd₀_ne
    refine ⟨pos_iff_ne_zero.mpr hval_ne, ?_⟩
    have h_eq : algebraMap F K d₀ = ∏ p ∈ finitePlaces F S,
        algebraMap (𝓞 K) K (algebraMap (𝓞 F) (𝓞 K) (π p)) := by
      simp only [d₀, π₀, map_prod]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      exact IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) K (π p) ▸
        (IsScalarTower.algebraMap_apply (𝓞 F) F K (π p)).symm
    rw [h_eq, map_prod]
    have hle1 : ∀ p ∈ finitePlaces F S,
        P.valuation K (algebraMap (𝓞 K) K (algebraMap (𝓞 F) (𝓞 K) (π p))) ≤ 1 := fun p _ ↦ by
      rw [P.valuation_of_algebraMap]
      exact P.intValuation_le_one _
    have hlt1 : P.valuation K
        (algebraMap (𝓞 K) K (algebraMap (𝓞 F) (𝓞 K) (π (P.under (𝓞 F))))) < 1 := by
      rw [P.valuation_of_algebraMap, P.intValuation_lt_one_iff_mem]
      exact hπ_mem (P.under (𝓞 F))
    have hprod : ∏ p ∈ (finitePlaces F S).erase (P.under (𝓞 F)),
        P.valuation K (algebraMap (𝓞 K) K (algebraMap (𝓞 F) (𝓞 K) (π p))) ≤ 1 :=
      Finset.prod_le_one fun p hp ↦ hle1 p (Finset.mem_of_mem_erase hp)
    rw [← Finset.mul_prod_erase (finitePlaces F S) _ hp_mem]
    exact mul_lt_one_of_lt_of_le hlt1 hprod
  choose n_P hn_P using fun P : S_K ↦
    exists_pow_mul_le_one_withZero (hP_lt P.1 P.2).1.ne' (hP_lt P.1 P.2).2 (P.1.valuation K x.1)
  let N : ℕ := S_K.sup fun P ↦ if h : P ∈ S_K then n_P ⟨P, h⟩ else 0
  have hint_mul : IsIntegral ↥(sIntegers F S) (algebraMap F K (d₀ ^ N) * x.1) := by
    have hmem_OK : ∀ P : HeightOneSpectrum (𝓞 K),
        P.valuation K (algebraMap F K (d₀ ^ N) * x.1) ≤ 1 := by
      intro P
      by_cases hP : P ∈ S_K
      · have hle_N : (if h : P ∈ S_K then n_P ⟨P, h⟩ else 0) ≤ N :=
          Finset.le_sup (f := fun P ↦ if h : P ∈ S_K then n_P ⟨P, h⟩ else 0) hP
        rw [dite_eq_left hP] at hle_N
        rw [map_mul, map_pow, map_pow]
        have h1 : P.valuation K (algebraMap F K d₀) ≤ 1 := (hP_lt P hP).2.le
        calc P.valuation K (algebraMap F K d₀) ^ N * P.valuation K x.1
            ≤ P.valuation K (algebraMap F K d₀) ^ n_P ⟨P, hP⟩ * P.valuation K x.1 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one zero_le h1 hle_N) zero_le
          _ ≤ 1 := hn_P ⟨P, hP⟩
      · have hP' : P ∉ HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 K)
            (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F))) := by
          simpa [S_K] using hP
        have hp_notMem : P.under (𝓞 F) ∉ finitePlaces F S := by
          rwa [mem_primesAbove_iff] at hP'
        have hdx1 : P.valuation K (algebraMap F K d₀) = 1 := by
          rw [← HeightOneSpectrum.valuation_liesOver K (P.under (𝓞 F)) P d₀,
            hd₀_val _ hp_notMem, one_pow]
        have hdx : P.valuation K (algebraMap F K (d₀ ^ N)) = 1 := by
          rw [map_pow, map_pow, hdx1, one_pow]
        rw [map_mul, hdx, one_mul]
        exact x.2 P hP'
    obtain ⟨y, hy⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K _ hmem_OK
    rw [← hy]
    exact (NumberField.RingOfIntegers.isIntegral_coe y).tower_top
  have h_invN : (d₀⁻¹) ^ N ∈ sIntegers F S := pow_mem hd₀_inv_mem N
  have hx_K : IsIntegral ↥(sIntegers F S) x.1 := by
    have hsmul := IsIntegral.smul (R := ↥(sIntegers F S)) (S := ↥(sIntegers F S))
      ⟨(d₀⁻¹) ^ N, h_invN⟩ hint_mul
    have heq : (⟨(d₀⁻¹) ^ N, h_invN⟩ : ↥(sIntegers F S)) •
        (algebraMap F K (d₀ ^ N) * x.1) = x.1 := by
      rw [Algebra.smul_def]
      change algebraMap F K ((d₀⁻¹) ^ N) * (algebraMap F K (d₀ ^ N) * x.1) = x.1
      rw [← mul_assoc, ← map_mul, ← mul_pow, inv_mul_cancel₀ hd₀_ne, one_pow, map_one, one_mul]
    rwa [heq] at hsmul
  obtain ⟨p, hp_monic, hp_eval⟩ := hx_K
  refine ⟨p, hp_monic, Subtype.ext ?_⟩
  have heval : algebraMap ↥(sIntegersAbove F K S) K (Polynomial.aeval x p) =
      Polynomial.aeval x.1 p := by
    simp only [Polynomial.aeval_def]
    rw [Polynomial.hom_eval₂]
    congr 1
    ext r
    simp only [RingHom.comp_apply]
    exact (IsScalarTower.algebraMap_apply (↥(sIntegers F S)) (↥(sIntegersAbove F K S)) K r).symm
  change algebraMap ↥(sIntegersAbove F K S) K (Polynomial.aeval x p) = 0
  rw [heval]
  exact hp_eval

variable {F K}

omit [NumberField F] in
private theorem mem_extendedHom_sIntegersAbove_iff (S : Finset (Place F))
    (I : FractionalIdeal (𝓞 K)⁰ K) (x : K) :
    x ∈ FractionalIdeal.extendedHom K ↥(sIntegersAbove F K S) I ↔
      x ∈ Submodule.span ↥(sIntegersAbove F K S) (I : Set K) := by
  change x ∈ I.extended K _ ↔ _
  rw [FractionalIdeal.mem_extended_iff]
  have hid : ∀ z : K, IsLocalization.map (S := K) K
      (algebraMap (𝓞 K) ↥(sIntegersAbove F K S))
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (FaithfulSMul.algebraMap_injective _ _)) z = z := by
    intro z
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) z
    have hf := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective
      (algebraMap (𝓞 K) ↥(sIntegersAbove F K S)) (FaithfulSMul.algebraMap_injective _ _)
    rw [map_div₀, IsLocalization.map_eq hf a, IsLocalization.map_eq hf b]
    rfl
  have him : (IsLocalization.map (S := K) K (algebraMap (𝓞 K) ↥(sIntegersAbove F K S))
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (FaithfulSMul.algebraMap_injective _ _)) '' (I : Set K)) = (I : Set K) := by
    ext y
    simp only [Set.mem_image, SetLike.mem_coe]
    exact ⟨fun ⟨z, hz, hy⟩ ↦ by rwa [← hy, hid z], fun hy ↦ ⟨y, hy, hid y⟩⟩
  rw [him]

variable (F K)

/-- The extension homomorphism $I(F)_S \to^* I(K)_S$ of invertible $S$-fractional ideals. -/
noncomputable def sFractionalExtendedHom (S : Finset (Place F)) :
    sFractionalIdeals F S →* sFractionalIdealsAbove F K S :=
  Units.map (FractionalIdeal.extendedHom K (sIntegersAbove F K S) :
    FractionalIdeal (sIntegers F S)⁰ F →+*
      FractionalIdeal (sIntegersAbove F K S)⁰ K).toMonoidHom

theorem sFractionalExtendedHom_def (S : Finset (Place F)) :
    sFractionalExtendedHom F K S =
      Units.map (FractionalIdeal.extendedHom K (sIntegersAbove F K S) :
        FractionalIdeal (sIntegers F S)⁰ F →+*
          FractionalIdeal (sIntegersAbove F K S)⁰ K).toMonoidHom := by
  simp only [sFractionalExtendedHom]

theorem sFractionalExtendedHom_injective (S : Finset (Place F)) :
    Function.Injective (sFractionalExtendedHom F K S) := by
  intro I J hIJ
  ext1
  exact FractionalIdeal.extendedHom_injective (A := ↥(sIntegers F S))
    (B := ↥(sIntegersAbove F K S)) (K := F) (L := K) (congrArg Units.val hIJ)

theorem smul_sFractionalExtendedHom (S : Finset (Place F)) (σ : K ≃ₐ[F] K)
    (I : sFractionalIdeals F S) :
    σ • sFractionalExtendedHom F K S I = sFractionalExtendedHom F K S I := by
  ext x
  rw [mem_coe_smul_sFractionalIdealsAbove_iff, sFractionalExtendedHom_def]
  change σ⁻¹ x ∈ FractionalIdeal.extendedHom K ↥(sIntegersAbove F K S)
      (I : FractionalIdeal (sIntegers F S)⁰ F) ↔
    x ∈ FractionalIdeal.extendedHom K ↥(sIntegersAbove F K S)
      (I : FractionalIdeal (sIntegers F S)⁰ F)
  rw [← FractionalIdeal.mem_coeToSubmodule, ← FractionalIdeal.mem_coeToSubmodule,
    FractionalIdeal.coeToSubmodule_extendedHom_eq_span]
  have hmem : ∀ (τ : K ≃ₐ[F] K) (y : K), y ∈ Submodule.span ↥(sIntegersAbove F K S)
      (algebraMap F K '' (I : FractionalIdeal (sIntegers F S)⁰ F)) →
      τ y ∈ Submodule.span ↥(sIntegersAbove F K S)
      (algebraMap F K '' (I : FractionalIdeal (sIntegers F S)⁰ F)) := by
    intro τ y hy
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
      rw [map_add]; exact Submodule.add_mem _ ha hb) (fun r a _ ha ↦ ?_) hy
    · rintro _ ⟨z, hz, rfl⟩
      rw [AlgEquiv.commutes]
      exact Submodule.subset_span ⟨z, hz, rfl⟩
    · rw [Algebra.smul_def, map_mul]
      have hsr : τ (algebraMap ↥(sIntegersAbove F K S) K r) =
          algebraMap ↥(sIntegersAbove F K S) K (sIntegersAut F K S τ r) := by
        simp [Subalgebra.algebraMap_eq, coe_sIntegersAut_apply]
      rw [hsr, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ ha
  refine ⟨fun hx ↦ ?_, fun hx ↦ hmem σ⁻¹ x hx⟩
  simpa using hmem σ (σ⁻¹ x) hx

/-- The extension homomorphism $I(F)_S \to^* (I(K)_S)^G$ landing in $G$-invariant $S$-ideals. -/
noncomputable def sFractionalExtendedHomToFixed (S : Finset (Place F)) :
    sFractionalIdeals F S →* ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S)) :=
  (sFractionalExtendedHom F K S).codRestrict (fixedSubgroup (K ≃ₐ[F] K))
    fun I ↦ (mem_fixedSubgroup_iff).mpr fun σ ↦ smul_sFractionalExtendedHom F K S σ I

@[simp]
theorem coe_sFractionalExtendedHomToFixed_apply (S : Finset (Place F))
    (I : sFractionalIdeals F S) :
    (sFractionalExtendedHomToFixed F K S I : sFractionalIdealsAbove F K S) =
      sFractionalExtendedHom F K S I := by
  simp only [sFractionalExtendedHomToFixed, MonoidHom.codRestrict_apply]

/-- The $S$-capitulation homomorphism $\mathrm{Cl}(F)_S \to^* \mathrm{Cl}(K)_S$ for any finite
extension $K/F$. -/
noncomputable def sCapitulationHom (S : Finset (Place F)) :
    sClassGroup F S →* sClassGroupAbove F K S :=
  ClassGroup.extendedHom ↥(sIntegers F S) ↥(sIntegersAbove F K S)

theorem sCapitulationHom_def (S : Finset (Place F)) :
    sCapitulationHom F K S = ClassGroup.extendedHom ↥(sIntegers F S) ↥(sIntegersAbove F K S) := by
  simp only [sCapitulationHom]

theorem sCapitulationHom_mk (S : Finset (Place F)) (I : sFractionalIdeals F S) :
    sCapitulationHom F K S (ClassGroup.mk F I) =
      ClassGroup.mk K (sFractionalExtendedHom F K S I) := by
  rw [sCapitulationHom_def, sFractionalExtendedHom_def]
  exact ClassGroup.extendedHom_mk_of_isFractionRing (R := ↥(sIntegers F S))
    (B := ↥(sIntegersAbove F K S)) I

theorem smul_sCapitulationHom (S : Finset (Place F)) (σ : K ≃ₐ[F] K)
    (c : sClassGroup F S) :
    σ • sCapitulationHom F K S c = sCapitulationHom F K S c := by
  refine ClassGroup.induction F (fun I ↦ ?_) c
  rw [sCapitulationHom_mk, smul_classGroup_mk_sIntegersAbove, smul_sFractionalExtendedHom]

/-- The $S$-capitulation map $\epsilon_{K/F,S} : \mathrm{Cl}(F)_S \to^* (\mathrm{Cl}(K)_S)^G$
landing in the Galois-fixed $S$-ideal class group. -/
noncomputable def sCapitulationMap (S : Finset (Place F)) :
    sClassGroup F S →* ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sClassGroupAbove F K S)) :=
  (sCapitulationHom F K S).codRestrict (fixedSubgroup (K ≃ₐ[F] K))
    fun c ↦ (mem_fixedSubgroup_iff).mpr fun σ ↦ smul_sCapitulationHom F K S σ c

@[simp]
theorem coe_sCapitulationMap_apply (S : Finset (Place F)) (c : sClassGroup F S) :
    (sCapitulationMap F K S c : sClassGroupAbove F K S) = sCapitulationHom F K S c := by
  simp only [sCapitulationMap, MonoidHom.codRestrict_apply]

theorem sCapitulationHom_comp_extendedHom (S : Finset (Place F)) :
    (sCapitulationHom F K S).comp (ClassGroup.extendedHom (𝓞 F) ↥(sIntegers F S)) =
      (ClassGroup.extendedHom (𝓞 K) ↥(sIntegersAbove F K S)).comp (capitulationMap F K) := by
  ext c
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, sCapitulationHom_def, capitulationMap_def,
    ClassGroup.extendedHom_mk0, ClassGroup.extendedHom_mk0, ClassGroup.extendedHom_mk0,
    ClassGroup.extendedHom_mk0]
  congr 1
  ext1
  simp only [Ideal.map_map]
  congr 1
  ext x
  simp only [RingHom.comp_apply, algebraMap_sIntegersAbove_apply]
  change algebraMap F K (algebraMap (𝓞 F) F x) = algebraMap (𝓞 K) K (algebraMap (𝓞 F) (𝓞 K) x)
  rw [← IsScalarTower.algebraMap_apply (𝓞 F) F K x,
    ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) K x]

/-- The image of the relative Ostrowski ideal $\Pi_{\mathfrak{p}^f}(K/F)$ in $I(K)_S$. -/
noncomputable def sRelOstrowskiIdeal (S : Finset (Place F)) (p : HeightOneSpectrum (𝓞 F))
    (f : ℕ) : sFractionalIdealsAbove F K S :=
  Units.map (FractionalIdeal.extendedHom K (sIntegersAbove F K S) :
    FractionalIdeal (𝓞 K)⁰ K →+* FractionalIdeal (sIntegersAbove F K S)⁰ K).toMonoidHom
    (relOstrowskiIdeal F K p f)

theorem sRelOstrowskiIdeal_def (S : Finset (Place F)) (p : HeightOneSpectrum (𝓞 F)) (f : ℕ) :
    sRelOstrowskiIdeal F K S p f =
      Units.map (FractionalIdeal.extendedHom K (sIntegersAbove F K S) :
        FractionalIdeal (𝓞 K)⁰ K →+* FractionalIdeal (sIntegersAbove F K S)⁰ K).toMonoidHom
        (relOstrowskiIdeal F K p f) := by
  simp only [sRelOstrowskiIdeal]

@[simp]
theorem sRelOstrowskiIdeal_zero (S : Finset (Place F)) (p : HeightOneSpectrum (𝓞 F)) :
    sRelOstrowskiIdeal F K S p 0 = 1 := by
  simp [sRelOstrowskiIdeal_def]

theorem classGroup_mk_sRelOstrowskiIdeal (S : Finset (Place F)) (p : HeightOneSpectrum (𝓞 F))
    (f : ℕ) :
    ClassGroup.mk K (sRelOstrowskiIdeal F K S p f) =
      ClassGroup.extendedHom (𝓞 K) ↥(sIntegersAbove F K S)
        (ClassGroup.mk K (relOstrowskiIdeal F K p f)) := by
  rw [sRelOstrowskiIdeal_def]
  exact (ClassGroup.extendedHom_mk_of_isFractionRing (R := 𝓞 K)
    (B := ↥(sIntegersAbove F K S)) (relOstrowskiIdeal F K p f)).symm

theorem smul_relOstrowskiIdeal (σ : K ≃ₐ[F] K) (p : HeightOneSpectrum (𝓞 F)) (f : ℕ) :
    σ • relOstrowskiIdeal F K p f = relOstrowskiIdeal F K p f := by
  let e : 𝓞 K ≃ₐ[𝓞 F] 𝓞 K := NumberField.RingOfIntegers.mapAlgEquiv σ
  let φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ ≃* (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv K K e.toRingEquiv).toMulEquiv
  have hsmul : σ • relOstrowskiIdeal F K p f = φ (relOstrowskiIdeal F K p f) := by
    ext1
    rfl
  rw [hsmul, relOstrowskiIdeal_def, MulEquiv.map_finprod]
  let π : HeightOneSpectrum (𝓞 K) ≃ HeightOneSpectrum (𝓞 K) :=
    HeightOneSpectrum.equivOfRingEquiv e.toRingEquiv
  have h_eq : (fun P : HeightOneSpectrum (𝓞 K) ↦
      φ (if Ideal.relNorm (𝓞 F) P.asIdeal = p.asIdeal ^ f then P.unitOfPrime K else 1)) =
      fun P : HeightOneSpectrum (𝓞 K) ↦
        if Ideal.relNorm (𝓞 F) (π P).asIdeal = p.asIdeal ^ f then
          (π P).unitOfPrime K else 1 := by
    ext1 P
    have hnorm : Ideal.relNorm (𝓞 F) (π P).asIdeal = Ideal.relNorm (𝓞 F) P.asIdeal := by
      simp only [π, HeightOneSpectrum.asIdeal_equivOfRingEquiv]
      exact Ideal.relNorm_map_algEquiv (R := 𝓞 F) e P.asIdeal
    rw [hnorm]
    split_ifs
    · ext1
      change FractionalIdeal.ringEquivOfRingEquiv K K e.toRingEquiv
          (P.unitOfPrime K : FractionalIdeal (𝓞 K)⁰ K) =
        ((π P).unitOfPrime K : FractionalIdeal (𝓞 K)⁰ K)
      rw [coe_unitOfPrime, coe_unitOfPrime, FractionalIdeal.ringEquivOfRingEquiv_coeIdeal,
        HeightOneSpectrum.asIdeal_equivOfRingEquiv]
      rfl
    · exact map_one φ
  rw [h_eq]
  exact finprod_comp_equiv π
    (f := fun Q : HeightOneSpectrum (𝓞 K) ↦
      if Ideal.relNorm (𝓞 F) Q.asIdeal = p.asIdeal ^ f then Q.unitOfPrime K else 1)

theorem smul_sRelOstrowskiIdeal (S : Finset (Place F)) (σ : K ≃ₐ[F] K)
    (p : HeightOneSpectrum (𝓞 F)) (f : ℕ) :
    σ • sRelOstrowskiIdeal F K S p f = sRelOstrowskiIdeal F K S p f := by
  ext x
  rw [mem_coe_smul_sFractionalIdealsAbove_iff, sRelOstrowskiIdeal_def]
  change σ⁻¹ x ∈ FractionalIdeal.extendedHom K ↥(sIntegersAbove F K S)
      (relOstrowskiIdeal F K p f : FractionalIdeal (𝓞 K)⁰ K) ↔
    x ∈ FractionalIdeal.extendedHom K ↥(sIntegersAbove F K S)
      (relOstrowskiIdeal F K p f : FractionalIdeal (𝓞 K)⁰ K)
  rw [mem_extendedHom_sIntegersAbove_iff, mem_extendedHom_sIntegersAbove_iff]
  have hrel : ∀ (τ : K ≃ₐ[F] K) (y : K),
      y ∈ (relOstrowskiIdeal F K p f : FractionalIdeal (𝓞 K)⁰ K) →
      τ y ∈ (relOstrowskiIdeal F K p f : FractionalIdeal (𝓞 K)⁰ K) := by
    intro τ y hy
    have hsm := congrArg Units.val (smul_relOstrowskiIdeal F K τ p f)
    rw [← hsm]
    change τ y ∈ FractionalIdeal.ringEquivOfRingEquiv K K
      (NumberField.RingOfIntegers.mapAlgEquiv τ).toRingEquiv
      (relOstrowskiIdeal F K p f : FractionalIdeal (𝓞 K)⁰ K)
    rw [← FractionalIdeal.mem_coeToSubmodule, ← FractionalIdeal.val_eq_coe,
      FractionalIdeal.ringEquivOfRingEquiv_apply_val, Submodule.mem_map]
    refine ⟨y, hy, ?_⟩
    have hfrac : IsFractionRing.ringEquivOfRingEquiv (K := K) (L := K)
        (NumberField.RingOfIntegers.mapAlgEquiv τ).toRingEquiv = τ.toRingEquiv := by
      ext z
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) z
      rw [map_div₀, map_div₀, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
        IsFractionRing.ringEquivOfRingEquiv_algebraMap]
      rfl
    change IsFractionRing.ringEquivOfRingEquiv (K := K) (L := K)
        (NumberField.RingOfIntegers.mapAlgEquiv τ).toRingEquiv y = τ y
    rw [hfrac]
    rfl
  have hmem : ∀ (τ : K ≃ₐ[F] K) (z : K), z ∈ Submodule.span ↥(sIntegersAbove F K S)
      ((relOstrowskiIdeal F K p f : FractionalIdeal (𝓞 K)⁰ K) : Set K) →
      τ z ∈ Submodule.span ↥(sIntegersAbove F K S)
      ((relOstrowskiIdeal F K p f : FractionalIdeal (𝓞 K)⁰ K) : Set K) := by
    intro τ z hz
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
      rw [map_add]; exact Submodule.add_mem _ ha hb) (fun r a _ ha ↦ ?_) hz
    · intro y hy
      exact Submodule.subset_span (hrel τ y hy)
    · rw [Algebra.smul_def, map_mul]
      have hsr : τ (algebraMap ↥(sIntegersAbove F K S) K r) =
          algebraMap ↥(sIntegersAbove F K S) K (sIntegersAut F K S τ r) := by
        simp [Subalgebra.algebraMap_eq, coe_sIntegersAut_apply]
      rw [hsr, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ ha
  refine ⟨fun hx ↦ ?_, fun hx ↦ hmem σ⁻¹ x hx⟩
  simpa using hmem σ (σ⁻¹ x) hx

/-- The literal Definition 2.3 subgroup of $\mathrm{Cl}(K)$ generated by classes of relative
Ostrowski ideals $\Pi_{\mathfrak{p}^f}(K/F)$ with $\mathfrak{p} \in \mathbb{P}_F \setminus S$
and $f \ge 1$ (`main.tex:319-324`). See `sRelPolyaGroup` for the canonical $\mathrm{Cl}(K)_S$
subgroup used in Corollary 2.6 and Definitions 2.7–2.8. -/
noncomputable def literalSRelPolyaGroup (S : Finset (Place F)) : Subgroup (ClassGroup (𝓞 K)) :=
  Subgroup.closure {c : ClassGroup (𝓞 K) |
    ∃ (p : HeightOneSpectrum (𝓞 F)) (f : ℕ), Sum.inl p ∉ S ∧ 1 ≤ f ∧
      c = ClassGroup.mk K (relOstrowskiIdeal F K p f)}

theorem literalSRelPolyaGroup_def (S : Finset (Place F)) :
    literalSRelPolyaGroup F K S = Subgroup.closure {c : ClassGroup (𝓞 K) |
      ∃ (p : HeightOneSpectrum (𝓞 F)) (f : ℕ), Sum.inl p ∉ S ∧ 1 ≤ f ∧
        c = ClassGroup.mk K (relOstrowskiIdeal F K p f)} := by
  simp only [literalSRelPolyaGroup]

/-- The **$S$-relative Pólya group** $\mathrm{Po}(K/F)_S \le \mathrm{Cl}(K)_S$, generated by
the $S$-ideal classes of all relative Ostrowski ideals $\Pi_{\mathfrak{p}^f}(K/F)$ with
$\mathfrak{p} \in \mathbb{P}_F \setminus S$ and $f \ge 1$. -/
noncomputable def sRelPolyaGroup (S : Finset (Place F)) : Subgroup (sClassGroupAbove F K S) :=
  Subgroup.closure {c : sClassGroupAbove F K S |
    ∃ (p : HeightOneSpectrum (𝓞 F)) (f : ℕ), Sum.inl p ∉ S ∧ 1 ≤ f ∧
      c = ClassGroup.mk K (sRelOstrowskiIdeal F K S p f)}

theorem sRelPolyaGroup_def (S : Finset (Place F)) :
    sRelPolyaGroup F K S = Subgroup.closure {c : sClassGroupAbove F K S |
      ∃ (p : HeightOneSpectrum (𝓞 F)) (f : ℕ), Sum.inl p ∉ S ∧ 1 ≤ f ∧
        c = ClassGroup.mk K (sRelOstrowskiIdeal F K S p f)} := by
  simp only [sRelPolyaGroup]

theorem mk_sRelOstrowskiIdeal_mem_sRelPolyaGroup (S : Finset (Place F))
    {p : HeightOneSpectrum (𝓞 F)} (hp : Sum.inl p ∉ S) {f : ℕ} (hf : 1 ≤ f) :
    ClassGroup.mk K (sRelOstrowskiIdeal F K S p f) ∈ sRelPolyaGroup F K S := by
  rw [sRelPolyaGroup_def]
  exact Subgroup.subset_closure ⟨p, f, hp, hf, rfl⟩

theorem sRelPolyaGroup_le_iff (S : Finset (Place F)) {H : Subgroup (sClassGroupAbove F K S)} :
    sRelPolyaGroup F K S ≤ H ↔
      ∀ (p : HeightOneSpectrum (𝓞 F)) (f : ℕ), Sum.inl p ∉ S → 1 ≤ f →
        ClassGroup.mk K (sRelOstrowskiIdeal F K S p f) ∈ H := by
  rw [sRelPolyaGroup_def, Subgroup.closure_le]
  refine ⟨fun h p f hp hf ↦ h ⟨p, f, hp, hf, rfl⟩, ?_⟩
  rintro h c ⟨p, f, hp, hf, rfl⟩
  exact h p f hp hf

theorem sRelPolyaGroup_eq_map_literalSRelPolyaGroup (S : Finset (Place F)) :
    sRelPolyaGroup F K S =
      (literalSRelPolyaGroup F K S).map (ClassGroup.extendedHom (𝓞 K) ↥(sIntegersAbove F K S)) := by
  rw [sRelPolyaGroup_def, literalSRelPolyaGroup_def, MonoidHom.map_closure]
  congr 1
  ext c
  constructor
  · rintro ⟨p, f, hp, hf, rfl⟩
    refine ⟨ClassGroup.mk K (relOstrowskiIdeal F K p f), ⟨p, f, hp, hf, rfl⟩, ?_⟩
    exact (classGroup_mk_sRelOstrowskiIdeal F K S p f).symm
  · rintro ⟨d, ⟨p, f, hp, hf, rfl⟩, rfl⟩
    exact ⟨p, f, hp, hf, (classGroup_mk_sRelOstrowskiIdeal F K S p f).symm⟩

theorem sRelPolyaGroup_le_fixedSubgroup (S : Finset (Place F)) :
    sRelPolyaGroup F K S ≤ fixedSubgroup (K ≃ₐ[F] K) (M := sClassGroupAbove F K S) := by
  rw [sRelPolyaGroup_le_iff]
  intro p f _ _
  rw [mem_fixedSubgroup_iff]
  intro σ
  rw [smul_classGroup_mk_sIntegersAbove, smul_sRelOstrowskiIdeal]

/-- The **$S$-relative Ostrowski quotient** of $K/F$:
$\mathrm{Ost}(K/F)_S :=
\mathrm{Po}(K/F)_S / (\mathrm{Po}(K/F)_S \cap \epsilon_{K/F,S}(\mathrm{Cl}(F)_S))$. -/
abbrev sOstrowskiQuotient (S : Finset (Place F)) :=
  ↥(sRelPolyaGroup F K S) ⧸
    ((sCapitulationHom F K S).range.subgroupOf (sRelPolyaGroup F K S))

/-- A finite extension $K/F$ of number fields is **$S$-Ostrowski** if $\mathrm{Ost}(K/F)_S$ is
trivial. -/
def IsSOstrowskiExtension (S : Finset (Place F)) : Prop :=
  Subsingleton (sOstrowskiQuotient F K S)

theorem isSOstrowskiExtension_iff_sRelPolyaGroup_le (S : Finset (Place F)) :
    IsSOstrowskiExtension F K S ↔ sRelPolyaGroup F K S ≤ (sCapitulationHom F K S).range := by
  simp only [IsSOstrowskiExtension, QuotientGroup.subsingleton_iff, Subgroup.subgroupOf_eq_top]

end SPolyaOstrowski

end Papers.arxiv_2312_09362
