module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Koymans, Jesse Thorner, "Bounds for
   moments of $\ell$-torsion in class groups", arXiv:2309.07204v1,
   https://arxiv.org/abs/2309.07204v1, DOI: https://doi.org/10.1007/s00208-024-02839-3. Original
   paper copyright © 2023–2024 Peter Koymans, Jesse Thorner, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2309_07204.RayClassTorsion
public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Basic

import PaperLib.NumberTheory.ClassFieldHecke.ArtinCharacter
import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherCriterion
import PaperLib.NumberTheory.MulChar.Orthogonality
import PaperLib.NumberTheory.NumberField.RootDiscriminant
import Mathlib.Data.Nat.Squarefree
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.RamificationInertia.Ramification
import Papers.arxiv_2309_07204.DihedralStructure
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.ConductorDiscriminant
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Compatibility
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.InfinitePlace
import TauCeti.NumberTheory.LocalField.RamificationGroup
import TauCeti.NumberTheory.LocalField.UnitFiltration.RamificationGroup
import TauCeti.NumberTheory.NumberField.Global.Ideles.Congruence
import TauCeti.NumberTheory.NumberField.LocalGlobal.Different.Wild
import TauCeti.NumberTheory.NumberField.LocalGlobal.RamificationGroup
import TauCeti.NumberTheory.NumberField.ResidueDegree
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.RingTheory.DedekindDomain.Different.Basic
import TauCeti.RingTheory.DedekindDomain.Discriminant.Ramification
import TauCeti.RingTheory.DedekindDomain.Discriminant.Valuation

/-!
# Dihedral Conductor Decomposition

This module proves the conductor–discriminant formula for prime-degree abelian extensions, the
vanishing of the infinite part of conductors of odd-degree abelian extensions, and the wild/tame
conductor factorization for Galois $D_p$-extensions over $\mathbb{Q}$ supporting Corollary 1.2 of
Koymans and Thorner, *Bounds for moments of $\ell$-torsion in class groups*
(`TorsionV7.tex`, Section 1, lines 268–283):

1. **Prime-degree abelian conductors**: for a prime-degree abelian extension `M / F`,
   $\mathfrak{d}_{M/F} = \mathfrak{f}(M/F)_0^{p - 1}$; for any odd-degree abelian extension, the
   infinite part of $\mathfrak{f}(M/F)$ is empty.
2. **Dihedral conductor decomposition**: for an odd prime `p` and a Galois $D_p$-extension
   `L / ℚ` with unique quadratic subfield `F = L^{C_p}`, the conductor $\mathfrak{f}(L/F)$ has
   empty infinite part and finite part $\mathfrak{a}_p \cdot (m)$ where
   $\mathfrak{a}_p \mid (p^2)$, $m \ge 1$ is squarefree and coprime to $p$, every prime of $F$
   above $m$ is unramified over $\mathbb{Z}$, and
   $|d_L| = |d_F|^p (\mathrm{N}(\mathfrak{a}_p) m^2)^{p - 1}$.

## Main declarations

- `Papers.arxiv_2309_07204.relDiscr_eq_abelianConductor_pow_of_prime_finrank`,
  `Papers.arxiv_2309_07204.abelianConductor_infinitePart_eq_empty_of_odd_finrank`.
- `Papers.arxiv_2309_07204.exists_conductor_decomposition_of_dihedral`.

## Source correspondence

- `TorsionV7.tex`, Section 1 (lines 268–283): conductor
  decomposition in Klüners' reduction for Corollary 1.2.

## Formalization notes

None in the conductor decomposition formalized here.
-/

public section

open Ideal IntermediateField IsDedekindDomain Module NumberField ValuativeRel
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped AdicCompletionExtension IsMulCommutative NumberField Pointwise

namespace Papers.arxiv_2309_07204

/-! ### 1. Prime-Degree Abelian Conductor–Discriminant and Infinite Part -/

section PrimeAbelianConductor

/-- **Conductor–discriminant formula for prime-degree abelian extensions**: if `M / F` is a finite
abelian extension of prime degree `p`, then
`relDiscr (𝓞 F) (𝓞 M) = (abelianConductor F M).finitePart ^ (p - 1)`. -/
theorem relDiscr_eq_abelianConductor_pow_of_prime_finrank {F M : Type}
    [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M] [IsAbelianGalois F M]
    {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F M = p) :
    TauCeti.relDiscr (𝓞 F) (𝓞 M) = (abelianConductor F M).finitePart ^ (p - 1) := by
  classical
  have _ : IsMulCommutative (M ≃ₐ[F] M) := inferInstance
  have hcardG : Nat.card (M ≃ₐ[F] M) = p := by
    rw [IsGalois.card_aut_eq_finrank, hdeg]
  have _ : NeZero (Monoid.exponent (M ≃ₐ[F] M)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent (M ≃ₐ[F] M)) :=
    MulChar.hasEnoughRootsOfUnity_complex _
  have hcard_dual : Nat.card ((M ≃ₐ[F] M) →* ℂˣ) = p := by
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (G := M ≃ₐ[F] M) ℂ, hcardG]
  have _ : Finite ((M ≃ₐ[F] M) →* ℂˣ) :=
    Nat.finite_of_card_ne_zero (hcard_dual.symm ▸ hp.ne_zero)
  have _ := Fintype.ofFinite ((M ≃ₐ[F] M) →* ℂˣ)
  rw [relDiscr_eq_finprod_finitePart_abelianConductor (K := F) (L := M) ℂ,
    finprod_eq_prod_of_fintype]
  have hker_cases : ∀ χ : (M ≃ₐ[F] M) →* ℂˣ,
      (abelianConductor F (fixedField χ.ker)).finitePart =
        if χ = 1 then 1 else (abelianConductor F M).finitePart := by
    intro χ
    by_cases h1 : χ = 1
    · subst h1
      have htop : (1 : (M ≃ₐ[F] M) →* ℂˣ).ker = ⊤ := MonoidHom.ker_one
      simp only [↓reduceIte]
      rw [htop, abelianConductor_fixedField_top, Modulus.one_finitePart, Ideal.one_eq_top]
    · simp only [h1, ↓reduceIte]
      have hker_bot : χ.ker = ⊥ := by
        have hdvd : Nat.card χ.ker ∣ p := by
          rw [← hcardG]; exact Subgroup.card_subgroup_dvd_card χ.ker
        rcases (Nat.dvd_prime hp).mp hdvd with hbot | htop
        · exact Subgroup.card_eq_one.mp hbot
        · exfalso
          exact h1 (MonoidHom.ker_eq_top_iff.mp
            (Subgroup.eq_top_of_card_eq χ.ker (htop.trans hcardG.symm)))
      rw [hker_bot, abelianConductor_fixedField_bot]
  simp_rw [hker_cases]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have hfilt : (Finset.univ.filter fun χ : (M ≃ₐ[F] M) →* ℂˣ ↦ ¬ χ = 1).card =
      Fintype.card ((M ≃ₐ[F] M) →* ℂˣ) - 1 := by
    have h1 : (Finset.univ.filter fun χ : (M ≃ₐ[F] M) →* ℂˣ ↦ χ = 1) = {1} := by
      ext χ; simp
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun χ : (M ≃ₐ[F] M) →* ℂˣ ↦ χ = 1)
    rw [h1, Finset.card_singleton, Finset.card_univ] at hsum
    omega
  rw [hfilt, ← Nat.card_eq_fintype_card, hcard_dual]

/-- For an odd-degree abelian extension `M / F`, the infinite part of `abelianConductor F M` is
empty. -/
theorem abelianConductor_infinitePart_eq_empty_of_odd_finrank {F M : Type}
    [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M] [IsAbelianGalois F M]
    (hodd : Odd (Module.finrank F M)) :
    (abelianConductor F M).infinitePart = ∅ := by
  let 𝔪₀ : Modulus F :=
    { finitePart := (abelianConductor F M).finitePart
      finitePart_ne_bot := (abelianConductor F M).finitePart_ne_zero
      infinitePart := ∅ }
  have h𝔪₀_adm : IsAdmissibleModulus F M 𝔪₀ := by
    refine isAdmissibleModulus_iff.2 fun c hc ↦ ?_
    obtain ⟨x, hx, rfl⟩ := mem_raySubgroup_iff.1 hc
    have hfin' (v : HeightOneSpectrum (𝓞 F)) : localArtinAt F M v (v.ideleFiniteCoord x) = 1 := by
      have hv_exp : 𝔪₀.exponent v = (abelianConductor F M).exponent v := by
        rw [Modulus.exponent_eq_multiplicity, Modulus.exponent_eq_multiplicity]
      have hv_mem : v.ideleFiniteCoord x ∈
          TauCeti.unitFiltration (v.adicCompletion F) ((abelianConductor F M).exponent v) := by
        rw [← hv_exp]
        exact ideleCongruenceSubgroup.ideleFiniteCoord_mem_unitFiltration hx v
      have hnorm := (exponent_abelianConductor_le_iff (K := F) (L := M) v).1 le_rfl
        (v.ideleFiniteCoord x) hv_mem
      have hArt := (globalArtinMap_eq_zero_iff F M IsSepClosed.lift _).2 hnorm
      rwa [globalArtinMap_local, ofMul_eq_zero] at hArt
    have hinf' (v : InfinitePlace F) :
        infiniteLocalArtinAt F M v (v.ideleInfiniteCoord x) = 1 := by
      obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := M) v
      have _ : IsUnramifiedAtInfinitePlaces F M :=
        IsUnramifiedAtInfinitePlaces_of_odd_finrank hodd
      exact infiniteLocalArtinAt_eq_one_of_isUnramified _ w
        (IsUnramifiedAtInfinitePlaces.isUnramified w) _
    rw [QuotientGroup.mk'_apply, ← globalArtinMap_eq_zero_iff F M IsSepClosed.lift]
    exact globalArtinMap_eq_zero_of_forall_eq_one F M _ hfin' hinf'
  have hdvd : abelianConductor F M ∣ 𝔪₀ :=
    (isAdmissibleModulus_iff_abelianConductor_dvd 𝔪₀).1 h𝔪₀_adm
  exact Finset.subset_empty.mp (Modulus.dvd_iff.mp hdvd).2

end PrimeAbelianConductor

/-! ### 2. Dihedral Conductor Decomposition -/

section DihedralConductorDecomposition

/-- In a Galois extension `L / ℚ` with an intermediate field `F` whose Galois subgroup
`Gal(L/F) ≤ Gal(L/ℚ)` is normal, two primes of `𝓞 L` lying over the same rational prime have equal
ramification indices over `𝓞 F`. -/
private theorem ramificationIdx_eq_of_under_eq_of_normal {F L : Type} [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsScalarTower ℚ F L] [IsGalois ℚ L]
    (hnorm : ((AlgEquiv.restrictScalarsHom ℚ : (L ≃ₐ[F] L) →* (L ≃ₐ[ℚ] L)).range).Normal)
    (w₁ w₂ : HeightOneSpectrum (𝓞 L))
    (hunder : w₁.asIdeal.under (𝓞 ℚ) = w₂.asIdeal.under (𝓞 ℚ)) :
    w₁.asIdeal.ramificationIdx (𝓞 F) = w₂.asIdeal.ramificationIdx (𝓞 F) := by
  have _ : IsGalois F L := IsGalois.tower_top_of_isGalois ℚ F L
  have _ : w₂.asIdeal.LiesOver (w₁.asIdeal.under (𝓞 ℚ)) := ⟨hunder⟩
  obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (A := 𝓞 ℚ) (B := 𝓞 L)
    (G := L ≃ₐ[ℚ] L) (w₁.asIdeal.under (𝓞 ℚ)) w₁.asIdeal w₂.asIdeal
  -- Identify `w.inertia Gal(L/F)` with `w.inertia Gal(L/ℚ) ⊓ H`.
  let ι : (L ≃ₐ[F] L) →* (L ≃ₐ[ℚ] L) := AlgEquiv.restrictScalarsHom ℚ
  let H : Subgroup (L ≃ₐ[ℚ] L) := ι.range
  have _ : H.Normal := hnorm
  have hι_inj : Function.Injective ι := fun f g h ↦
    AlgEquiv.ext fun x ↦ congrArg (fun τ : L ≃ₐ[ℚ] L ↦ τ x) h
  have hcard_inf : ∀ w : HeightOneSpectrum (𝓞 L),
      w.asIdeal.ramificationIdx (𝓞 F) = Nat.card ↥(w.asIdeal.inertia (L ≃ₐ[ℚ] L) ⊓ H) := by
    intro w
    rw [← Ideal.card_inertia_eq_ramificationIdx (𝓞 F) (L ≃ₐ[F] L) w.asIdeal]
    have hmap : (w.asIdeal.inertia (L ≃ₐ[F] L)).map ι = w.asIdeal.inertia (L ≃ₐ[ℚ] L) ⊓ H := by
      ext g
      simp only [Subgroup.mem_map, Subgroup.mem_inf, H, MonoidHom.mem_range]
      constructor
      · rintro ⟨f, hf, rfl⟩
        refine ⟨?_, f, rfl⟩
        rw [← Ideal.ramificationGroup_zero, Ideal.mem_ramificationGroup_iff] at hf ⊢
        exact hf
      · rintro ⟨hg, f, rfl⟩
        refine ⟨f, ?_, rfl⟩
        rw [← Ideal.ramificationGroup_zero, Ideal.mem_ramificationGroup_iff] at hg ⊢
        exact hg
    rw [← hmap]
    exact Nat.card_congr (Subgroup.equivMapOfInjective _ _ hι_inj).toEquiv
  rw [hcard_inf w₁, hcard_inf w₂, ← hσ, Ideal.inertia_smul]
  have hconj_inf : ((w₁.asIdeal.inertia (L ≃ₐ[ℚ] L)).map (MulAut.conj σ)) ⊓ H =
      (w₁.asIdeal.inertia (L ≃ₐ[ℚ] L) ⊓ H).map (MulAut.conj σ) := by
    ext g
    simp only [Subgroup.mem_inf, Subgroup.mem_map]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hH⟩
      refine ⟨a, ⟨ha, ?_⟩, rfl⟩
      have h1 : σ⁻¹ * (σ * a * σ⁻¹) * (σ⁻¹)⁻¹ ∈ H :=
        ‹H.Normal›.conj_mem _ hH σ⁻¹
      simpa [mul_assoc] using h1
    · rintro ⟨a, ⟨ha, hH⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, ‹H.Normal›.conj_mem a hH σ⟩
  rw [hconj_inf]
  exact Nat.card_congr
    (Subgroup.equivMapOfInjective _ (MulAut.conj σ).toMonoidHom (MulAut.conj σ).injective).toEquiv

/-- For a Galois $D_p$-extension `L / ℚ` (`p` odd prime) containing a quadratic subfield `F`,
no rational prime `q ≠ p` can ramify in both `F / ℚ` and `L / F`. -/
private theorem ramificationIdx_eq_one_of_ramified_ne_prime {F L : Type} [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsScalarTower ℚ F L] [IsGalois ℚ L]
    (hF : Module.finrank ℚ F = 2) {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    (φ : (L ≃ₐ[ℚ] L) ≃* DihedralGroup p)
    (w : HeightOneSpectrum (𝓞 L))
    (hq_ne : TauCeti.rationalPrimeBelow w ≠ p)
    (hram_top : 1 < w.asIdeal.ramificationIdx (𝓞 F)) :
    (w.under (𝓞 F)).asIdeal.ramificationIdx (𝓞 ℚ) = 1 := by
  have _ : IsGalois F L := IsGalois.tower_top_of_isGalois ℚ F L
  let v := w.under (𝓞 F)
  have _ : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have hLdeg : Module.finrank ℚ L = 2 * p := by
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr φ.toEquiv, Nat.card_eq_fintype_card,
      DihedralGroup.card]
  have hLF_deg : Module.finrank F L = p := by
    have htower := Module.finrank_mul_finrank ℚ F L
    rw [hF, hLdeg] at htower
    exact Nat.mul_left_cancel two_pos htower
  -- `e(w/v) = p` because `e(w/v) > 1` divides `[L : F] = p`.
  have he_wv : w.asIdeal.ramificationIdx (𝓞 F) = p := by
    have hdvd : w.asIdeal.ramificationIdx (𝓞 F) ∣ p := by
      rw [← hLF_deg, ← IsGalois.card_aut_eq_finrank,
        ← Ideal.card_inertia_eq_ramificationIdx (𝓞 F) (L ≃ₐ[F] L) w.asIdeal]
      exact Subgroup.card_subgroup_dvd_card _
    exact ((Nat.dvd_prime hp).mp hdvd).resolve_left (by omega)
  -- `e(v/ℚ)` divides `[F : ℚ] = 2`.
  have he_v_pos : 0 < v.asIdeal.ramificationIdx (𝓞 ℚ) := Ideal.ramificationIdx_pos (𝓞 ℚ) v.asIdeal
  have he_v_le : v.asIdeal.ramificationIdx (𝓞 ℚ) ≤ 2 := by
    have htower := Ideal.ramificationIdx_tower (R := 𝓞 ℚ) (S := 𝓞 F) (T := 𝓞 L)
      (q := v.asIdeal) (r := w.asIdeal)
    have hle_L : w.asIdeal.ramificationIdx (𝓞 ℚ) ≤ 2 * p := by
      have h1 : w.asIdeal.ramificationIdx (𝓞 ℚ) ∣ 2 * p := by
        rw [← Ideal.card_inertia_eq_ramificationIdx (𝓞 ℚ) (L ≃ₐ[ℚ] L) w.asIdeal]
        have hcardL : Nat.card (L ≃ₐ[ℚ] L) = 2 * p := by
          rw [Nat.card_congr φ.toEquiv, Nat.card_eq_fintype_card, DihedralGroup.card]
        rw [← hcardL]
        exact Subgroup.card_subgroup_dvd_card _
      exact Nat.le_of_dvd (mul_pos (by norm_num) hp.pos) h1
    rw [htower, he_wv] at hle_L
    exact Nat.le_of_mul_le_mul_right hle_L hp.pos
  by_contra hne1
  have he_v2 : v.asIdeal.ramificationIdx (𝓞 ℚ) = 2 := by
    have hne1' : v.asIdeal.ramificationIdx (𝓞 ℚ) ≠ 1 := hne1
    omega
  have he_wQ : w.asIdeal.ramificationIdx (𝓞 ℚ) = 2 * p := by
    rw [Ideal.ramificationIdx_tower (R := 𝓞 ℚ) (S := 𝓞 F) (T := 𝓞 L)
      (q := v.asIdeal) (r := w.asIdeal), he_v2, he_wv]
  -- Hence the inertia group `I_w = w.ramificationGroup Gal(L/ℚ) 0` is all of `Gal(L/ℚ)`.
  let u := w.under (𝓞 ℚ)
  have _ : w.asIdeal.LiesOver u.asIdeal := ⟨rfl⟩
  have hI_card : Nat.card (w.asIdeal.ramificationGroup (L ≃ₐ[ℚ] L) 0) = 2 * p := by
    rw [Ideal.ramificationGroup_zero, Ideal.card_inertia_eq_ramificationIdx (𝓞 ℚ) (L ≃ₐ[ℚ] L),
      he_wQ]
  have hG_card : Nat.card (L ≃ₐ[ℚ] L) = 2 * p := by
    rw [Nat.card_congr φ.toEquiv, Nat.card_eq_fintype_card, DihedralGroup.card]
  have hI_top : w.asIdeal.ramificationGroup (L ≃ₐ[ℚ] L) 0 = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (hI_card.trans hG_card.symm)
  have hstab_top : MulAction.stabilizer (L ≃ₐ[ℚ] L) w.asIdeal = ⊤ :=
    top_unique (hI_top ▸ w.asIdeal.ramificationGroup_le_stabilizer 0)
  -- Move to the local completion `w.adicCompletion L / u.adicCompletion ℚ`.
  let G_loc := w.adicCompletion L ≃ₐ[u.adicCompletion ℚ] w.adicCompletion L
  let decomp : MulAction.stabilizer (L ≃ₐ[ℚ] L) w.asIdeal ≃* G_loc :=
    HeightOneSpectrum.decompositionEquiv u w
  let e_loc : G_loc ≃* DihedralGroup p :=
    (decomp.symm.trans ((Subgroup.topEquiv.symm.trans
      (MulEquiv.subgroupCongr hstab_top.symm)).symm)).trans φ
  -- The local inertia group `G_0` is all of `G_loc`.
  let G0 := TauCeti.LocalFieldsRamification.lowerRamificationGroup
    (u.adicCompletion ℚ) (w.adicCompletion L) 0
  let G1 := TauCeti.LocalFieldsRamification.lowerRamificationGroup
    (u.adicCompletion ℚ) (w.adicCompletion L) 1
  have hG0_top : G0 = ⊤ := by
    have hcard0 : Nat.card G0 = 2 * p := by
      have h1 := HeightOneSpectrum.card_ramificationGroup_eq_card_lowerRamificationGroup u w 0
      simpa only [G0, Nat.cast_zero] using h1.symm.trans hI_card
    have hcardLoc : Nat.card G_loc = 2 * p := by
      rw [Nat.card_congr e_loc.toEquiv, Nat.card_eq_fintype_card, DihedralGroup.card]
    exact Subgroup.eq_top_of_card_eq G0 (hcard0.trans hcardLoc.symm)
  -- `G_1` is normal in `G_loc` and is a `q`-group for `q = rationalPrimeBelow w ≠ p`.
  have hG1_norm : G1.Normal :=
    TauCeti.LocalFieldsRamification.instNormalLowerRamificationGroup
      (u.adicCompletion ℚ) (w.adicCompletion L) 1
  let q := TauCeti.rationalPrimeBelow w
  have hqp : q.Prime := TauCeti.prime_rationalPrimeBelow w
  have hchar_q : CharP (IsLocalRing.ResidueField 𝒪[w.adicCompletion L]) q := by
    have hringChar : ringChar (IsLocalRing.ResidueField 𝒪[w.adicCompletion L]) = q := by
      have hlies : w.asIdeal.LiesOver (Ideal.span {(q : ℤ)}) := by
        rw [← TauCeti.under_eq_span_rationalPrimeBelow w]; exact ⟨rfl⟩
      exact (HeightOneSpectrum.ringChar_residueField_adicCompletion_eq_iff_liesOver
        (K := L) (v := w) (n := q)).mpr hlies
    exact hringChar ▸ ringChar.charP _
  have hG1_def : G1 = TauCeti.IsLocalRing.ramificationGroup G_loc 𝒪[w.adicCompletion L] (1 : ℤ) :=
    TauCeti.LocalFieldsRamification.lowerRamificationGroup_def
      (u.adicCompletion ℚ) (w.adicCompletion L) (1 : ℤ)
  have hG0_def : G0 = TauCeti.IsLocalRing.ramificationGroup G_loc 𝒪[w.adicCompletion L] (0 : ℤ) :=
    TauCeti.LocalFieldsRamification.lowerRamificationGroup_def
      (u.adicCompletion ℚ) (w.adicCompletion L) (0 : ℤ)
  have hG1_pgroup : IsPGroup q G1 := by
    rw [hG1_def]
    exact TauCeti.isPGroup_ramificationGroup (L := w.adicCompletion L) G_loc q (i := 1) (by omega)
  -- Therefore `G_1.map e_loc = ⊥` by `eq_bot_of_normal_isPGroup_of_ne`.
  have hG1_map_norm : (G1.map e_loc.toMonoidHom).Normal :=
    hG1_norm.map e_loc.toMonoidHom e_loc.surjective
  have hG1_map_pgroup : IsPGroup q (G1.map e_loc.toMonoidHom) :=
    hG1_pgroup.map e_loc.toMonoidHom
  have hG1_map_bot : G1.map e_loc.toMonoidHom = ⊥ :=
    eq_bot_of_normal_isPGroup_of_ne hp hp2 hqp hq_ne hG1_map_pgroup
  have hG1_bot : G1 = ⊥ := by
    ext g
    simp only [Subgroup.mem_bot]
    constructor
    · intro hg
      have hmem : e_loc g ∈ G1.map e_loc.toMonoidHom := ⟨g, hg, rfl⟩
      rw [hG1_map_bot, Subgroup.mem_bot] at hmem
      exact e_loc.injective (by simpa using hmem)
    · rintro rfl; exact G1.one_mem
  -- Hence `G_loc ≃* G_0 / G_1`, which is cyclic by `isCyclic_ramificationGroupGraded_zero`.
  have hcyc_grad :
      IsCyclic (TauCeti.IsLocalRing.RamificationGroupGraded G_loc 𝒪[w.adicCompletion L] (0 : ℤ)) :=
    TauCeti.isCyclic_ramificationGroupGraded_zero (G := G_loc) (L := w.adicCompletion L)
  have hG0_eq : TauCeti.IsLocalRing.ramificationGroup G_loc 𝒪[w.adicCompletion L] (0 : ℤ) = ⊤ :=
    hG0_def.symm.trans hG0_top
  have hG1_eq : TauCeti.IsLocalRing.ramificationGroup G_loc 𝒪[w.adicCompletion L] (1 : ℤ) = ⊥ :=
    hG1_def.symm.trans hG1_bot
  let π : G_loc →*
      TauCeti.IsLocalRing.RamificationGroupGraded G_loc 𝒪[w.adicCompletion L] (0 : ℤ) :=
    (QuotientGroup.mk' _).comp ((Subgroup.topEquiv.symm.trans
      (MulEquiv.subgroupCongr hG0_eq.symm)).toMonoidHom)
  have hπ_inj : Function.Injective π := by
    rw [← MonoidHom.ker_eq_bot_iff]
    ext g
    simp only [MonoidHom.mem_ker, Subgroup.mem_bot, π, MonoidHom.comp_apply,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    change g ∈ TauCeti.IsLocalRing.ramificationGroup G_loc 𝒪[w.adicCompletion L] (0 + 1 : ℤ) ↔ g = 1
    rw [zero_add, hG1_eq, Subgroup.mem_bot]
  have hcyc_Dp : IsCyclic (DihedralGroup p) :=
    isCyclic_of_injective (π.comp e_loc.symm.toMonoidHom) (hπ_inj.comp e_loc.symm.injective)
  -- Contradiction: `DihedralGroup p` is not commutative for odd prime `p`.
  have hcomm := @CommGroup.mul_comm (DihedralGroup p) (IsCyclic.commGroup)
  have hneq : DihedralGroup.sr (0 : ZMod p) * DihedralGroup.r (1 : ZMod p) ≠
      DihedralGroup.r (1 : ZMod p) * DihedralGroup.sr (0 : ZMod p) := by
    simp only [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, zero_add, ne_eq,
      DihedralGroup.sr.injEq]
    intro heq
    rw [zero_sub] at heq
    have h2 : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = 1 + 1 := one_add_one_eq_two.symm
        _ = -1 + 1 := congrArg (· + 1) heq
        _ = 0 := neg_add_cancel 1
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  exact hneq (hcomm _ _)

/-- **Dihedral conductor decomposition**: for an odd prime `p`, a Galois $D_p$-extension
`L / ℚ` with `φ : Gal(L/ℚ) ≃* DihedralGroup p`, and a quadratic subfield `F` of `L` with
`[IsAbelianGalois F L]`, the conductor `abelianConductor F L` has empty infinite part and finite
part `a_p * Ideal.span {(m : 𝓞 F)}` where `a_p ∣ Ideal.span {(p ^ 2 : 𝓞 F)}`, `m ≠ 0` is squarefree
and coprime to `p`, every prime of `𝓞 F` dividing `(m)` is unramified over `ℤ`, and
`|d_L| = |d_F|^p * (Ideal.absNorm a_p * m ^ 2) ^ (p - 1)`. -/
theorem exists_conductor_decomposition_of_dihedral {F L : Type} [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsScalarTower ℚ F L] [IsGalois ℚ L]
    [IsAbelianGalois F L] (hF_deg : Module.finrank ℚ F = 2)
    {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    (φ : (L ≃ₐ[ℚ] L) ≃* DihedralGroup p) :
    ∃ (a_p : Ideal (𝓞 F)) (m : ℕ),
      (abelianConductor F L).finitePart = a_p * Ideal.span {(m : 𝓞 F)} ∧
      (abelianConductor F L).infinitePart = ∅ ∧
      a_p ∣ Ideal.span {(p ^ 2 : 𝓞 F)} ∧
      m ≠ 0 ∧ Squarefree m ∧ Nat.Coprime m p ∧
      (∀ v : HeightOneSpectrum (𝓞 F),
        v.asIdeal ∣ Ideal.span {(m : 𝓞 F)} → v.asIdeal.ramificationIdx ℤ = 1) ∧
      (NumberField.discr L).natAbs =
        (NumberField.discr F).natAbs ^ p * (Ideal.absNorm a_p * m ^ 2) ^ (p - 1) := by
  classical
  have hLdeg : Module.finrank ℚ L = 2 * p := by
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr φ.toEquiv, Nat.card_eq_fintype_card,
      DihedralGroup.card]
  have hLF_deg : Module.finrank F L = p := by
    have htower := Module.finrank_mul_finrank ℚ F L
    rw [hF_deg, hLdeg] at htower
    exact Nat.mul_left_cancel two_pos htower
  have hnorm : ((AlgEquiv.restrictScalarsHom ℚ : (L ≃ₐ[F] L) →* (L ≃ₐ[ℚ] L)).range).Normal := by
    let ι : (L ≃ₐ[F] L) →* (L ≃ₐ[ℚ] L) := AlgEquiv.restrictScalarsHom ℚ
    have hι_inj : Function.Injective ι := fun f g h ↦
      AlgEquiv.ext fun x ↦ congrArg (fun τ : L ≃ₐ[ℚ] L ↦ τ x) h
    have hcard_range : Nat.card ι.range = p := by
      have e : (L ≃ₐ[F] L) ≃ ι.range :=
        Equiv.ofBijective (fun f ↦ ⟨ι f, f, rfl⟩)
          ⟨fun a b h ↦ hι_inj (Subtype.ext_iff.mp h), fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩
      rw [Nat.card_congr e.symm, IsGalois.card_aut_eq_finrank, hLF_deg]
    have hidx : (ι.range.map φ.toMonoidHom).index = 2 := by
      have hcard_map : Nat.card (ι.range.map φ.toMonoidHom) = p := by
        rw [← Nat.card_congr (Subgroup.equivMapOfInjective _ φ.toMonoidHom φ.injective).toEquiv]
        exact hcard_range
      have hmul := Subgroup.card_mul_index (ι.range.map φ.toMonoidHom)
      rw [hcard_map, Nat.card_eq_fintype_card, DihedralGroup.card, mul_comm 2 p] at hmul
      exact Nat.mul_left_cancel hp.pos hmul
    have hmap_eq : ι.range.map φ.toMonoidHom = TauCeti.dihedralRotations p :=
      eq_dihedralRotations_of_index_two hp hp2 hidx
    have hcomap_eq : ι.range = (TauCeti.dihedralRotations p).comap φ.toMonoidHom := by
      rw [← hmap_eq, Subgroup.comap_map_eq_self_of_injective (f := φ.toMonoidHom) φ.injective]
    rw [hcomap_eq]
    exact Subgroup.Normal.comap (H := TauCeti.dihedralRotations p) inferInstance φ.toMonoidHom
  have hinf_empty : (abelianConductor F L).infinitePart = ∅ :=
    abelianConductor_infinitePart_eq_empty_of_odd_finrank
      (by rw [hLF_deg]; exact hp.odd_of_ne_two hp2)
  have hcond_discr : TauCeti.relDiscr (𝓞 F) (𝓞 L) =
      (abelianConductor F L).finitePart ^ (p - 1) :=
    relDiscr_eq_abelianConductor_pow_of_prime_finrank hp hLF_deg
  -- Relate conductor exponent at any prime `v` of `𝓞 F` to the different exponent at `w ∣ v`.
  have hexp_bound : ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
      [w.asIdeal.LiesOver v.asIdeal],
      (abelianConductor F L).exponent v = 0 ∨
        (w.asIdeal.ramificationIdx (𝓞 F) = p ∧
          (p - 1) * (abelianConductor F L).exponent v ≤
            (p - 1) + multiplicity w.asIdeal (Ideal.span {(p : 𝓞 L)})) := by
    intro v w _
    by_cases hv0 : (abelianConductor F L).exponent v = 0
    · exact Or.inl hv0
    · right
      have hv_pos : 0 < (abelianConductor F L).exponent v := Nat.pos_of_ne_zero hv0
      have hmult_rel : multiplicity v.asIdeal (TauCeti.relDiscr (𝓞 F) (𝓞 L)) =
          (p - 1) * (abelianConductor F L).exponent v := by
        rw [hcond_discr]
        have hfin1 : FiniteMultiplicity v.asIdeal ((abelianConductor F L).finitePart ^ (p - 1)) :=
          .of_prime_left v.prime (pow_ne_zero _ (abelianConductor F L).finitePart_ne_zero)
        have hfin2 : FiniteMultiplicity v.asIdeal (abelianConductor F L).finitePart :=
          .of_prime_left v.prime (abelianConductor F L).finitePart_ne_zero
        have h1 : (multiplicity v.asIdeal ((abelianConductor F L).finitePart ^ (p - 1)) : ℕ∞) =
            ((p - 1) * (abelianConductor F L).exponent v : ℕ) := by
          rw [← hfin1.emultiplicity_eq_multiplicity, emultiplicity_pow v.prime,
            hfin2.emultiplicity_eq_multiplicity, ← Modulus.exponent_eq_multiplicity, Nat.cast_mul]
        exact Nat.cast_injective h1
      have hvdvd_rel : v.asIdeal ∣ TauCeti.relDiscr (𝓞 F) (𝓞 L) := by
        have hpos : 0 < multiplicity v.asIdeal (TauCeti.relDiscr (𝓞 F) (𝓞 L)) := by
          have := hp.two_le
          rw [hmult_rel]; exact Nat.mul_pos (by omega) hv_pos
        by_contra hndvd
        have hzero : multiplicity v.asIdeal (TauCeti.relDiscr (𝓞 F) (𝓞 L)) = 0 :=
          (multiplicity_eq_zero (.of_prime_left v.prime
            (TauCeti.relDiscr_ne_bot (A := 𝓞 F)))).mpr hndvd
        omega
      obtain ⟨w', hw'_ram⟩ :=
        (TauCeti.NumberField.dvd_relDiscr_iff_exists_one_lt_ramificationIdx
          (p := v.asIdeal)).mp hvdvd_rel
      -- Since `L / F` is Galois, `e(w / v) = e(w' / v) > 1`, so `e(w / v) = p` and `w` is unique.
      have he_eq : w.asIdeal.ramificationIdx (𝓞 F) = w'.1.ramificationIdx (𝓞 F) := by
        have h1 : w'.1.IsPrime := w'.2.1
        have h2 : w'.1.LiesOver v.asIdeal := w'.2.2
        obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (A := 𝓞 F) (B := 𝓞 L)
          (G := L ≃ₐ[F] L) v.asIdeal w.asIdeal w'.1
        rw [← Ideal.card_inertia_eq_ramificationIdx (𝓞 F) (L ≃ₐ[F] L) w.asIdeal,
          ← Ideal.card_inertia_eq_ramificationIdx (𝓞 F) (L ≃ₐ[F] L) w'.1,
          ← hσ, Ideal.inertia_smul]
        exact Nat.card_congr
          (Subgroup.equivMapOfInjective _ (MulAut.conj σ).toMonoidHom
            (MulAut.conj σ).injective).toEquiv
      have he_wv : w.asIdeal.ramificationIdx (𝓞 F) = p := by
        have hdvd : w.asIdeal.ramificationIdx (𝓞 F) ∣ p := by
          rw [← hLF_deg, ← IsGalois.card_aut_eq_finrank,
            ← Ideal.card_inertia_eq_ramificationIdx (𝓞 F) (L ≃ₐ[F] L) w.asIdeal]
          exact Subgroup.card_subgroup_dvd_card _
        exact ((Nat.dvd_prime hp).mp hdvd).resolve_left (by omega)
      -- Since `e(w / v) = p = [L : F]`, `f(w / v) = 1` and `w` is the unique prime over `v`.
      have hsum_ef : ∑ P ∈ (v.asIdeal.primesOver (𝓞 L)).toFinset,
          P.ramificationIdx (𝓞 F) * P.inertiaDeg (𝓞 F) = p := by
        have hcard_gal : Nat.card (L ≃ₐ[F] L) = p := by
          rw [IsGalois.card_aut_eq_finrank, hLF_deg]
        have h1 := Ideal.sum_ramification_inertia_eq_card
          (R := 𝓞 F) (S := 𝓞 L) (p := v.asIdeal) (G := L ≃ₐ[F] L)
        rw [hcard_gal] at h1
        rw [← h1, ← Finset.sum_coe_sort (v.asIdeal.primesOver (𝓞 L)).toFinset]
        exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ Set.mem_toFinset) _ _ (fun _ ↦ rfl)
      have hw_mem : w.asIdeal ∈ (v.asIdeal.primesOver (𝓞 L)).toFinset := by
        rw [Set.mem_toFinset]; exact ⟨w.isPrime, inferInstance⟩
      have hsingle_le := Finset.single_le_sum
        (f := fun P : Ideal (𝓞 L) ↦ P.ramificationIdx (𝓞 F) * P.inertiaDeg (𝓞 F))
        (fun _ _ ↦ Nat.zero_le _) hw_mem
      have hfin_eq : w.asIdeal.inertiaDeg (𝓞 F) = 1 := by
        have hle1 : p * w.asIdeal.inertiaDeg (𝓞 F) ≤ p :=
          calc p * w.asIdeal.inertiaDeg (𝓞 F)
              = w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) := by rw [he_wv]
            _ ≤ ∑ P ∈ (v.asIdeal.primesOver (𝓞 L)).toFinset,
                  P.ramificationIdx (𝓞 F) * P.inertiaDeg (𝓞 F) := hsingle_le
            _ = p := hsum_ef
        have hpos : 0 < w.asIdeal.inertiaDeg (𝓞 F) :=
          Ideal.inertiaDeg_pos (R := 𝓞 F) (q := w.asIdeal)
        nlinarith
      have huniq : (v.asIdeal.primesOver (𝓞 L)).toFinset = {w.asIdeal} := by
        ext P
        simp only [Finset.mem_singleton]
        refine ⟨fun hP ↦ ?_, fun hP ↦ hP ▸ hw_mem⟩
        by_contra hne
        have hP_pos : 0 < P.ramificationIdx (𝓞 F) * P.inertiaDeg (𝓞 F) := by
          have _ : P.IsPrime := (Set.mem_toFinset.mp hP).1
          have _ : P.LiesOver v.asIdeal := (Set.mem_toFinset.mp hP).2
          exact Nat.mul_pos (Ideal.ramificationIdx_pos (𝓞 F) P)
            (Ideal.inertiaDeg_pos (R := 𝓞 F) (q := P))
        have hsub : ({w.asIdeal, P} : Finset (Ideal (𝓞 L))) ⊆
            (v.asIdeal.primesOver (𝓞 L)).toFinset := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hpair : w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) +
            P.ramificationIdx (𝓞 F) * P.inertiaDeg (𝓞 F) ≤ p := by
          let f : Ideal (𝓞 L) → ℕ := fun Q ↦ Q.ramificationIdx (𝓞 F) * Q.inertiaDeg (𝓞 F)
          have h1 : ∑ Q ∈ ({w.asIdeal, P} : Finset (Ideal (𝓞 L))), f Q ≤
              ∑ Q ∈ (v.asIdeal.primesOver (𝓞 L)).toFinset, f Q :=
            Finset.sum_le_sum_of_subset hsub
          rw [Finset.sum_pair (Ne.symm hne), hsum_ef] at h1
          exact h1
        rw [he_wv, hfin_eq, mul_one] at hpair
        omega
      have hrel_diff : multiplicity v.asIdeal (TauCeti.relDiscr (𝓞 F) (𝓞 L)) =
          multiplicity w.asIdeal (differentIdeal (𝓞 F) (𝓞 L)) := by
        rw [TauCeti.multiplicity_relDiscr (A := 𝓞 F) (B := 𝓞 L) v.asIdeal,
          huniq, Finset.sum_singleton, hfin_eq, one_mul]
      have hwild :=
        v.multiplicity_differentIdeal_le_ramificationIdx_sub_one_add_multiplicity_span w
      rw [he_wv] at hwild
      exact ⟨he_wv, by rwa [← hmult_rel, hrel_diff]⟩
  -- For `v` above `p`: `(abelianConductor F L).exponent v ≤ multiplicity v (p ^ 2)`.
  have hexp_above_p : ∀ v : HeightOneSpectrum (𝓞 F),
      TauCeti.rationalPrimeBelow v = p →
      (abelianConductor F L).exponent v ≤ multiplicity v.asIdeal (Ideal.span {(p ^ 2 : 𝓞 F)}) := by
    intro v hvp
    obtain ⟨w, hw_eq⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 L) v
    have _ : w.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw_eq.symm⟩
    rcases hexp_bound v w with h0 | ⟨he_wv, hle⟩
    · rw [h0]; exact Nat.zero_le _
    · -- Compute `multiplicity w (p)` as `p * multiplicity v (p)`.
      let k := multiplicity v.asIdeal (Ideal.span {(p : 𝓞 F)})
      have hpF_ne : (Ideal.span {(p : 𝓞 F)} : Ideal (𝓞 F)) ≠ 0 := by
        rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
        exact Nat.cast_ne_zero.mpr hp.ne_zero
      have hpL_ne : (Ideal.span {(p : 𝓞 L)} : Ideal (𝓞 L)) ≠ 0 := by
        rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
        exact Nat.cast_ne_zero.mpr hp.ne_zero
      have hk_pos : 1 ≤ k := by
        have hvdvd : v.asIdeal ∣ Ideal.span {(p : 𝓞 F)} :=
          (HeightOneSpectrum.asIdeal_dvd_span_natCast_iff v p).mpr (by rw [hvp])
        exact Nat.one_le_iff_ne_zero.mpr (by
          intro h0
          have := (multiplicity_eq_zero (.of_prime_left v.prime hpF_ne)).mp h0
          exact this hvdvd)
      have hmult_w_p : multiplicity w.asIdeal (Ideal.span {(p : 𝓞 L)}) = p * k := by
        have hmap_p : (Ideal.span {(p : 𝓞 F)}).map (algebraMap (𝓞 F) (𝓞 L)) =
            Ideal.span {(p : 𝓞 L)} := by
          rw [Ideal.map_span, Set.image_singleton]; simp
        have hem := Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul
          (R := 𝓞 F) (S := 𝓞 L) (v := v.asIdeal) (w := w.asIdeal)
          (I := Ideal.span {(p : 𝓞 F)}) hpF_ne v.prime.irreducible w.prime.irreducible w.ne_bot
        have hfin_w : FiniteMultiplicity w.asIdeal (Ideal.span {(p : 𝓞 L)}) :=
          .of_prime_left w.prime hpL_ne
        have hfin_v : FiniteMultiplicity v.asIdeal (Ideal.span {(p : 𝓞 F)}) :=
          .of_prime_left v.prime hpF_ne
        rw [hmap_p, hfin_w.emultiplicity_eq_multiplicity, hfin_v.emultiplicity_eq_multiplicity]
          at hem
        have hram : v.asIdeal.ramificationIdx' w.asIdeal = w.asIdeal.ramificationIdx (𝓞 F) :=
          Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot
        rw [hram, he_wv] at hem
        change (multiplicity w.asIdeal (Ideal.span {(p : 𝓞 L)}) : ℕ∞) = (p : ℕ∞) * (k : ℕ∞) at hem
        rw [← Nat.cast_mul] at hem
        exact Nat.cast_injective hem
      have hmult_v_p2 : multiplicity v.asIdeal (Ideal.span {(p ^ 2 : 𝓞 F)}) = 2 * k := by
        have hsq : Ideal.span {(p ^ 2 : 𝓞 F)} = Ideal.span {(p : 𝓞 F)} ^ 2 := by
          rw [Ideal.span_singleton_pow]
        have hfin2 : FiniteMultiplicity v.asIdeal (Ideal.span {(p : 𝓞 F)} ^ 2) :=
          .of_prime_left v.prime (pow_ne_zero 2 hpF_ne)
        have hfin1 : FiniteMultiplicity v.asIdeal (Ideal.span {(p : 𝓞 F)}) :=
          .of_prime_left v.prime hpF_ne
        rw [hsq]
        have h1 : (multiplicity v.asIdeal (Ideal.span {(p : 𝓞 F)} ^ 2) : ℕ∞) = (2 * k : ℕ) := by
          rw [← hfin2.emultiplicity_eq_multiplicity, emultiplicity_pow v.prime,
            hfin1.emultiplicity_eq_multiplicity, Nat.cast_mul, Nat.cast_ofNat]
        exact Nat.cast_injective h1
      rw [hmult_w_p] at hle
      rw [hmult_v_p2]
      -- `(p - 1) * e ≤ (p - 1) + p * k < (2 * k + 1) * (p - 1)` for `p ≥ 3, k ≥ 1`.
      have hp3 : 3 ≤ p := by
        have := hp.two_le; omega
      have hstrict : (p - 1) * (abelianConductor F L).exponent v < (2 * k + 1) * (p - 1) := by
        have hk_p : p * k < 2 * k * (p - 1) := by
          have h1 : 2 * (p - 1) > p := by omega
          nlinarith
        nlinarith
      have hlt : (abelianConductor F L).exponent v < 2 * k + 1 :=
        Nat.lt_of_mul_lt_mul_left (by rwa [mul_comm (2 * k + 1)] at hstrict)
      omega
  -- Helper: `algebraMap ℤ (𝓞 ℚ)` is surjective (via `Rat.ringOfIntegersEquiv`).
  have hZ_surj : Function.Surjective (algebraMap ℤ (𝓞 ℚ)) := by
    intro x
    refine ⟨Rat.ringOfIntegersEquiv x, ?_⟩
    apply Subtype.ext
    change ((Rat.ringOfIntegersEquiv x : ℤ) : ℚ) = (x : ℚ)
    exact Rat.ringOfIntegersEquiv_apply_coe x
  -- For `v` above `q ≠ p`: exponent is `0` or `1`, and if `1`, then `e(v/ℤ) = 1` and all `v' ∣ q`
  -- have exponent `1`.
  have hexp_ne_p : ∀ v : HeightOneSpectrum (𝓞 F),
      TauCeti.rationalPrimeBelow v ≠ p →
      (abelianConductor F L).exponent v ≤ 1 ∧
        ((abelianConductor F L).exponent v = 1 →
          v.asIdeal.ramificationIdx ℤ = 1 ∧
            ∀ v' : HeightOneSpectrum (𝓞 F),
              TauCeti.rationalPrimeBelow v' = TauCeti.rationalPrimeBelow v →
              (abelianConductor F L).exponent v' = 1) := by
    intro v hvp
    obtain ⟨w, hw_eq⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 L) v
    have _ : w.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw_eq.symm⟩
    have hunderZ : ∀ u : HeightOneSpectrum (𝓞 L),
        u.asIdeal.under ℤ = (u.asIdeal.under (𝓞 F)).under ℤ := by
      intro u
      ext n
      simp
    have hw_rp : TauCeti.rationalPrimeBelow w = TauCeti.rationalPrimeBelow v := by
      rw [TauCeti.rationalPrimeBelow_def, TauCeti.rationalPrimeBelow_def]
      congr 1
      rw [hunderZ w, show w.asIdeal.under (𝓞 F) = v.asIdeal from
        congrArg HeightOneSpectrum.asIdeal hw_eq]
    have hpL_ne : (Ideal.span {(p : 𝓞 L)} : Ideal (𝓞 L)) ≠ 0 := by
      rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
      exact Nat.cast_ne_zero.mpr hp.ne_zero
    rcases hexp_bound v w with h0 | ⟨he_wv, hle⟩
    · exact ⟨by omega, fun h1 ↦ (by omega : False).elim⟩
    · have hmult_wp : multiplicity w.asIdeal (Ideal.span {(p : 𝓞 L)}) = 0 := by
        refine (multiplicity_eq_zero (.of_prime_left w.prime hpL_ne)).mpr fun hdvd ↦ ?_
        have h1 := (HeightOneSpectrum.asIdeal_dvd_span_natCast_iff w p).mp hdvd
        rw [hw_rp] at h1
        exact hvp ((Nat.prime_dvd_prime_iff_eq (TauCeti.prime_rationalPrimeBelow v) hp).mp h1)
      rw [hmult_wp, add_zero] at hle
      have hexp_le1 : (abelianConductor F L).exponent v ≤ 1 := by
        have hp1 : 0 < p - 1 := by have := hp.two_le; omega
        exact Nat.le_of_mul_le_mul_left (by simpa using hle) hp1
      refine ⟨hexp_le1, fun hexp1 ↦ ?_⟩
      -- Show `e(v/ℤ) = 1` using `ramificationIdx_eq_one_of_ramified_ne_prime`.
      have he_vQ : v.asIdeal.ramificationIdx (𝓞 ℚ) = 1 := by
        have h := ramificationIdx_eq_one_of_ramified_ne_prime hF_deg hp hp2 φ w
          (hw_rp.symm ▸ hvp) (by rw [he_wv]; exact hp.one_lt)
        rwa [hw_eq] at h
      have he_vZ : v.asIdeal.ramificationIdx ℤ = 1 := by
        let Q := v.asIdeal.under (𝓞 ℚ)
        have hQ_ne : Q ≠ ⊥ := Ideal.under_ne_bot _ v.ne_bot
        have hQ_prime : Q.IsPrime := inferInstance
        have hQZ_ne : Q.under ℤ ≠ ⊥ := Ideal.under_ne_bot _ hQ_ne
        have htower := Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 ℚ) (T := 𝓞 F)
          (q := Q) (r := v.asIdeal)
        have hQ_ram : Q.ramificationIdx ℤ = 1 := by
          have hmap : (Q.under ℤ).map (algebraMap ℤ (𝓞 ℚ)) = Q :=
            Ideal.map_comap_of_surjective _ hZ_surj Q
          rw [← Ideal.ramificationIdx'_eq_ramificationIdx (Q.under ℤ) Q hQZ_ne,
            Ideal.IsDedekindDomain.ramificationIdx'_eq_multiplicity (by rw [hmap]; exact hQ_ne)
              hQ_prime, hmap]
          have hfin : FiniteMultiplicity Q Q :=
            .of_prime_left ((Ideal.prime_iff_isPrime hQ_ne).mpr hQ_prime) hQ_ne
          exact Nat.cast_injective
            (by rw [← hfin.emultiplicity_eq_multiplicity, hfin.emultiplicity_self]; rfl)
        rw [htower, hQ_ram, he_vQ, one_mul]
      refine ⟨he_vZ, fun v' hv' ↦ ?_⟩
      obtain ⟨w', hw'_eq⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 L) v'
      have _ : w'.asIdeal.LiesOver v'.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw'_eq.symm⟩
      have hw'_underZ : w'.asIdeal.under ℤ = w.asIdeal.under ℤ := by
        have h1 : w'.asIdeal.under ℤ = v'.asIdeal.under ℤ := by
          rw [hunderZ w', show w'.asIdeal.under (𝓞 F) = v'.asIdeal from
            congrArg HeightOneSpectrum.asIdeal hw'_eq]
        have h2 : w.asIdeal.under ℤ = v.asIdeal.under ℤ := by
          rw [hunderZ w, show w.asIdeal.under (𝓞 F) = v.asIdeal from
            congrArg HeightOneSpectrum.asIdeal hw_eq]
        rw [h1, h2, TauCeti.under_eq_span_rationalPrimeBelow v',
          TauCeti.under_eq_span_rationalPrimeBelow v, hv']
      have hw'_underQ : w'.asIdeal.under (𝓞 ℚ) = w.asIdeal.under (𝓞 ℚ) := by
        ext x
        obtain ⟨n, rfl⟩ := hZ_surj x
        rw [Ideal.mem_under, Ideal.mem_under, ← IsScalarTower.algebraMap_apply ℤ (𝓞 ℚ) (𝓞 L)]
        exact Iff.of_eq (congrArg (n ∈ ·) hw'_underZ)
      have he_w' : w'.asIdeal.ramificationIdx (𝓞 F) = p := by
        rw [ramificationIdx_eq_of_under_eq_of_normal hnorm w' w hw'_underQ, he_wv]
      have hv'_dvd_rel : v'.asIdeal ∣ TauCeti.relDiscr (𝓞 F) (𝓞 L) :=
        (TauCeti.NumberField.dvd_relDiscr_iff_exists_one_lt_ramificationIdx
          (p := v'.asIdeal)).mpr
            ⟨⟨w'.asIdeal, w'.isPrime, inferInstance⟩, by rw [he_w']; exact hp.one_lt⟩
      have hv'_ne0 : (abelianConductor F L).exponent v' ≠ 0 := by
        intro h0
        rw [Modulus.exponent_eq_multiplicity] at h0
        have hndvd : ¬ v'.asIdeal ∣ (abelianConductor F L).finitePart :=
          (multiplicity_eq_zero (.of_prime_left v'.prime
            (abelianConductor F L).finitePart_ne_zero)).mp h0
        have hndvd_pow : ¬ v'.asIdeal ∣ (abelianConductor F L).finitePart ^ (p - 1) :=
          fun h ↦ hndvd (v'.prime.dvd_of_dvd_pow h)
        exact hndvd_pow (hcond_discr ▸ hv'_dvd_rel)
      rcases hexp_bound v' w' with h0 | ⟨_, hle'⟩
      · exact (hv'_ne0 h0).elim
      · have hw'_rp : TauCeti.rationalPrimeBelow w' = TauCeti.rationalPrimeBelow v' := by
          rw [TauCeti.rationalPrimeBelow_def, TauCeti.rationalPrimeBelow_def]
          congr 1
          rw [hunderZ w', show w'.asIdeal.under (𝓞 F) = v'.asIdeal from
            congrArg HeightOneSpectrum.asIdeal hw'_eq]
        have hmult_w'p : multiplicity w'.asIdeal (Ideal.span {(p : 𝓞 L)}) = 0 := by
          refine (multiplicity_eq_zero (.of_prime_left w'.prime hpL_ne)).mpr fun hdvd ↦ ?_
          have h1 := (HeightOneSpectrum.asIdeal_dvd_span_natCast_iff w' p).mp hdvd
          rw [hw'_rp, hv'] at h1
          exact hvp ((Nat.prime_dvd_prime_iff_eq (TauCeti.prime_rationalPrimeBelow v) hp).mp h1)
        rw [hmult_w'p, add_zero] at hle'
        have hp1 : 0 < p - 1 := by have := hp.two_le; omega
        have hle1 : (abelianConductor F L).exponent v' ≤ 1 :=
          Nat.le_of_mul_le_mul_left (by simpa using hle') hp1
        omega
  -- Support equivalence: `v ∈ support ↔ exponent v ≠ 0`.
  have hmem_supp_iff : ∀ v : HeightOneSpectrum (𝓞 F),
      v ∈ (abelianConductor F L).support ↔ (abelianConductor F L).exponent v ≠ 0 := by
    intro v
    rw [Modulus.mem_support_iff, Modulus.exponent_eq_multiplicity, ne_eq,
      multiplicity_eq_zero (.of_prime_left v.prime (abelianConductor F L).finitePart_ne_zero),
      not_not]
  -- Construct `a_p` and `m` from the support of `abelianConductor F L`.
  let Sp : Finset (HeightOneSpectrum (𝓞 F)) :=
    (abelianConductor F L).support.filter fun v ↦ TauCeti.rationalPrimeBelow v = p
  let Sq_nat : Finset ℕ :=
    ((abelianConductor F L).support.filter fun v ↦ TauCeti.rationalPrimeBelow v ≠ p).image
      TauCeti.rationalPrimeBelow
  let a_p : Ideal (𝓞 F) := ∏ v ∈ Sp, v.asIdeal ^ (abelianConductor F L).exponent v
  let m : ℕ := ∏ q ∈ Sq_nat, q
  have hSq_prime : ∀ q ∈ Sq_nat, q.Prime ∧ q ≠ p := by
    intro q hq
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨TauCeti.prime_rationalPrimeBelow v, (Finset.mem_filter.mp hv).2⟩
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq ↦ (hSq_prime q hq).1.ne_zero
  have hmsf : Squarefree m := by
    suffices ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime) → Squarefree (∏ q ∈ s, q) from
      this Sq_nat fun q hq ↦ (hSq_prime q hq).1
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert q s hqs ih =>
      intro hs
      rw [Finset.prod_insert hqs, Nat.squarefree_mul_iff]
      have hqp : q.Prime := hs q (Finset.mem_insert_self q s)
      refine ⟨Nat.Coprime.prod_right fun r hr ↦
          hqp.coprime_iff_not_dvd.mpr fun hd ↦ hqs ?_,
        hqp.squarefree, ih fun r hr ↦ hs r (Finset.mem_insert_of_mem hr)⟩
      rwa [(Nat.prime_dvd_prime_iff_eq hqp (hs r (Finset.mem_insert_of_mem hr))).mp hd]
  have hdvd_prod_Sq : ∀ q : ℕ, q.Prime → q ∣ m → q ∈ Sq_nat := by
    suffices ∀ s : Finset ℕ, (∀ r ∈ s, r.Prime) → ∀ q : ℕ, q.Prime → q ∣ ∏ r ∈ s, r → q ∈ s from
      this Sq_nat fun r hr ↦ (hSq_prime r hr).1
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ q hq hd
      rw [Finset.prod_empty] at hd
      exact (hq.not_dvd_one hd).elim
    | @insert r s hrs ih =>
      intro hs q hq hd
      rw [Finset.prod_insert hrs] at hd
      rcases hq.dvd_mul.mp hd with hqr | hqs
      · have heq := (Nat.prime_dvd_prime_iff_eq hq (hs r (Finset.mem_insert_self r s))).mp hqr
        exact heq ▸ Finset.mem_insert_self r s
      · exact Finset.mem_insert_of_mem (ih (fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)) q hq hqs)
  have hmp : Nat.Coprime m p :=
    Nat.Coprime.prod_left fun q hq ↦
      ((hSq_prime q hq).1.coprime_iff_not_dvd).mpr fun hd ↦
        (hSq_prime q hq).2 ((Nat.prime_dvd_prime_iff_eq (hSq_prime q hq).1 hp).mp hd)
  have hap_ne : a_p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero _ v.ne_bot
  have hmI_ne : (Ideal.span {(m : 𝓞 F)} : Ideal (𝓞 F)) ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hm0
  have hp2_ne : (Ideal.span {(p ^ 2 : 𝓞 F)} : Ideal (𝓞 F)) ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)
  -- Helper: multiplicity of any `v` in `a_p`.
  have hmult_ap : ∀ v : HeightOneSpectrum (𝓞 F),
      multiplicity v.asIdeal a_p =
        if TauCeti.rationalPrimeBelow v = p then (abelianConductor F L).exponent v else 0 := by
    intro v
    have hfin_ap : FiniteMultiplicity v.asIdeal a_p := .of_prime_left v.prime hap_ne
    have hem_prod : ∀ s : Finset (HeightOneSpectrum (𝓞 F)),
        emultiplicity v.asIdeal (∏ u ∈ s, u.asIdeal ^ (abelianConductor F L).exponent u) =
          ∑ u ∈ s, emultiplicity v.asIdeal (u.asIdeal ^ (abelianConductor F L).exponent u) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty, Finset.sum_empty,
          (FiniteMultiplicity.of_prime_left v.prime one_ne_zero).emultiplicity_eq_multiplicity,
          (multiplicity_eq_zero (.of_prime_left v.prime one_ne_zero)).mpr
            (fun h ↦ v.prime.not_isUnit (isUnit_of_dvd_one h)),
          Nat.cast_zero]
      | @insert u s hus ih =>
        rw [Finset.prod_insert hus, Finset.sum_insert hus, emultiplicity_mul v.prime, ih]
    have hsum : multiplicity v.asIdeal a_p =
        ∑ u ∈ Sp, multiplicity v.asIdeal (u.asIdeal ^ (abelianConductor F L).exponent u) := by
      have h1 : (multiplicity v.asIdeal a_p : ℕ∞) =
          (∑ u ∈ Sp,
            multiplicity v.asIdeal (u.asIdeal ^ (abelianConductor F L).exponent u) : ℕ) := by
        rw [← hfin_ap.emultiplicity_eq_multiplicity, hem_prod, Nat.cast_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hfin_u :
            FiniteMultiplicity v.asIdeal (u.asIdeal ^ (abelianConductor F L).exponent u) :=
          .of_prime_left v.prime (pow_ne_zero _ u.ne_bot)
        exact hfin_u.emultiplicity_eq_multiplicity
      exact Nat.cast_injective h1
    rw [hsum]
    have hterm : ∀ u ∈ Sp,
        multiplicity v.asIdeal (u.asIdeal ^ (abelianConductor F L).exponent u) =
          if u = v then (abelianConductor F L).exponent v else 0 := by
      intro u _
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte]
        have hfin : FiniteMultiplicity u.asIdeal (u.asIdeal ^ (abelianConductor F L).exponent u) :=
          .of_prime_left u.prime (pow_ne_zero _ u.ne_bot)
        have h1 : (multiplicity u.asIdeal (u.asIdeal ^ (abelianConductor F L).exponent u) : ℕ∞) =
            ((abelianConductor F L).exponent u : ℕ) := by
          rw [← hfin.emultiplicity_eq_multiplicity, emultiplicity_pow u.prime,
            (FiniteMultiplicity.of_prime_left u.prime u.ne_bot).emultiplicity_self, mul_one]
        exact Nat.cast_injective h1
      · simp only [huv, ↓reduceIte]
        refine (multiplicity_eq_zero (.of_prime_left v.prime (pow_ne_zero _ u.ne_bot))).mpr
          fun hdvd ↦ ?_
        have hdv : v.asIdeal ∣ u.asIdeal := v.prime.dvd_of_dvd_pow hdvd
        have heq : v.asIdeal = u.asIdeal :=
          u.isMaximal.eq_of_le v.isMaximal.ne_top (Ideal.le_of_dvd hdv) |>.symm
        exact huv (HeightOneSpectrum.ext heq.symm)
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hvSp : v ∈ Sp
    · have hvp : TauCeti.rationalPrimeBelow v = p := (Finset.mem_filter.mp hvSp).2
      simp only [hvSp, hvp, ↓reduceIte]
    · by_cases hvp : TauCeti.rationalPrimeBelow v = p
      · simp only [hvSp, hvp, ↓reduceIte]
        by_contra hne0
        have hv_supp : v ∈ (abelianConductor F L).support :=
          (hmem_supp_iff v).mpr (Ne.symm hne0)
        exact hvSp (Finset.mem_filter.mpr ⟨hv_supp, hvp⟩)
      · simp only [hvSp, hvp, ↓reduceIte]
  -- Check `a_p ∣ (p ^ 2)`.
  have hap_dvd : a_p ∣ Ideal.span {(p ^ 2 : 𝓞 F)} := by
    let S_both : Finset (HeightOneSpectrum (𝓞 F)) :=
      (abelianConductor F L).support ∪
        TauCeti.primesDividing F p (Int.natCast_ne_zero.mpr hp.ne_zero)
    rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity hap_ne,
      ← Ideal.finprod_heightOneSpectrum_pow_multiplicity hp2_ne,
      finprod_eq_prod_of_mulSupport_subset _ (s := S_both),
      finprod_eq_prod_of_mulSupport_subset _ (s := S_both)]
    · refine Finset.prod_dvd_prod_of_dvd _ _ fun v _ ↦ pow_dvd_pow _ ?_
      rw [hmult_ap]
      split_ifs with hvp
      · exact hexp_above_p v hvp
      · exact Nat.zero_le _
    · intro v hv
      rw [Function.mem_mulSupport] at hv
      rw [Finset.mem_coe, Finset.mem_union]
      right
      rw [TauCeti.mem_primesDividing]
      by_contra hndvd
      have hndvd_p2 : ¬ v.asIdeal ∣ Ideal.span {(p ^ 2 : 𝓞 F)} := by
        intro hdvd
        have hcast : (p ^ 2 : 𝓞 F) = ((p ^ 2 : ℕ) : 𝓞 F) := by push_cast; rfl
        rw [hcast, HeightOneSpectrum.asIdeal_dvd_span_natCast_iff] at hdvd
        exact hndvd (Int.natCast_dvd_natCast.mpr
          ((TauCeti.prime_rationalPrimeBelow v).dvd_of_dvd_pow hdvd))
      have h0 := (multiplicity_eq_zero (.of_prime_left v.prime hp2_ne)).mpr hndvd_p2
      exact hv (by rw [h0, pow_zero])
    · intro v hv
      rw [Function.mem_mulSupport] at hv
      rw [Finset.mem_coe, Finset.mem_union]
      left
      rw [hmult_ap] at hv
      split_ifs at hv with hvp
      · rw [hmem_supp_iff]
        intro h0; exact hv (by rw [h0, pow_zero])
      · exact (hv (pow_zero _)).elim
  -- Check unramifiedness of every `v ∣ (m)` and compute `multiplicity v (Ideal.span {(m : 𝓞 F)})`.
  have hunram_m : ∀ v : HeightOneSpectrum (𝓞 F),
      v.asIdeal ∣ Ideal.span {(m : 𝓞 F)} → v.asIdeal.ramificationIdx ℤ = 1 := by
    intro v hvdvd
    have hq_dvd_m : TauCeti.rationalPrimeBelow v ∣ m :=
      (HeightOneSpectrum.asIdeal_dvd_span_natCast_iff v m).mp hvdvd
    have hq_mem : TauCeti.rationalPrimeBelow v ∈ Sq_nat :=
      hdvd_prod_Sq _ (TauCeti.prime_rationalPrimeBelow v) hq_dvd_m
    obtain ⟨v₀, hv₀, hv₀_eq⟩ := Finset.mem_image.mp hq_mem
    have hv₀_supp := (Finset.mem_filter.mp hv₀).1
    have hv₀_nep := (Finset.mem_filter.mp hv₀).2
    have hv₀_exp : (abelianConductor F L).exponent v₀ = 1 := by
      have hpos := Modulus.exponent_pos_of_mem_support hv₀_supp
      have hle := (hexp_ne_p v₀ hv₀_nep).1
      omega
    have hv_exp : (abelianConductor F L).exponent v = 1 :=
      (hexp_ne_p v₀ hv₀_nep).2 hv₀_exp |>.2 v hv₀_eq.symm
    exact ((hexp_ne_p v (hv₀_eq ▸ hv₀_nep)).2 hv_exp).1
  have hmult_m : ∀ v : HeightOneSpectrum (𝓞 F),
      multiplicity v.asIdeal (Ideal.span {(m : 𝓞 F)}) =
        if TauCeti.rationalPrimeBelow v = p then 0 else (abelianConductor F L).exponent v := by
    intro v
    by_cases hvp : TauCeti.rationalPrimeBelow v = p
    · simp only [hvp, ↓reduceIte]
      refine (multiplicity_eq_zero (.of_prime_left v.prime hmI_ne)).mpr fun hdvd ↦ ?_
      have hpm := (HeightOneSpectrum.asIdeal_dvd_span_natCast_iff v m).mp hdvd
      rw [hvp] at hpm
      have h1 := Nat.dvd_gcd hpm dvd_rfl
      rw [hmp.gcd_eq_one] at h1
      exact hp.not_dvd_one h1
    · simp only [hvp, ↓reduceIte]
      by_cases hq_mem : TauCeti.rationalPrimeBelow v ∈ Sq_nat
      · obtain ⟨v₀, hv₀, hv₀_eq⟩ := Finset.mem_image.mp hq_mem
        have hv₀_nep := (Finset.mem_filter.mp hv₀).2
        have hv₀_exp : (abelianConductor F L).exponent v₀ = 1 := by
          have hpos := Modulus.exponent_pos_of_mem_support (Finset.mem_filter.mp hv₀).1
          have hle := (hexp_ne_p v₀ hv₀_nep).1
          omega
        have hv_exp : (abelianConductor F L).exponent v = 1 :=
          (hexp_ne_p v₀ hv₀_nep).2 hv₀_exp |>.2 v hv₀_eq.symm
        rw [hv_exp]
        let q := TauCeti.rationalPrimeBelow v
        have hqp : q.Prime := TauCeti.prime_rationalPrimeBelow v
        have hqm : q ∣ m := Finset.dvd_prod_of_mem _ hq_mem
        have hvdvd_m : v.asIdeal ∣ Ideal.span {(m : 𝓞 F)} :=
          (HeightOneSpectrum.asIdeal_dvd_span_natCast_iff v m).mpr hqm
        have he1 : v.asIdeal.ramificationIdx ℤ = 1 := hunram_m v hvdvd_m
        have hmap_m : (Ideal.span {(m : ℤ)}).map (algebraMap ℤ (𝓞 F)) =
            Ideal.span {(m : 𝓞 F)} := by
          rw [Ideal.map_span, Set.image_singleton]; simp
        have hunder : v.asIdeal.under ℤ = Ideal.span {(q : ℤ)} :=
          TauCeti.under_eq_span_rationalPrimeBelow v
        have _ : v.asIdeal.LiesOver (Ideal.span {(q : ℤ)}) := ⟨hunder.symm⟩
        have hq_irred : Irreducible (Ideal.span {(q : ℤ)} : Ideal ℤ) :=
          ((Ideal.prime_iff_isPrime (by simp [hqp.ne_zero])).mpr
            ((Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hqp.ne_zero)).mpr
              (Nat.prime_iff_prime_int.mp hqp))).irreducible
        have hfin_m : FiniteMultiplicity v.asIdeal (Ideal.span {(m : 𝓞 F)}) :=
          .of_prime_left v.prime hmI_ne
        have hfin_mZ : FiniteMultiplicity (Ideal.span {(q : ℤ)}) (Ideal.span {(m : ℤ)}) :=
          .of_prime_left hq_irred.prime (by simp [hm0])
        have hmult_mZ : multiplicity (Ideal.span {(q : ℤ)}) (Ideal.span {(m : ℤ)}) = 1 := by
          have hdvd1 : Ideal.span {(q : ℤ)} ∣ Ideal.span {(m : ℤ)} :=
            Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hqm)
          have hndvd2 : ¬ Ideal.span {(q : ℤ)} ^ 2 ∣ Ideal.span {(m : ℤ)} := by
            rw [Ideal.span_singleton_pow, Ideal.span_singleton_dvd_span_singleton_iff_dvd]
            intro h
            have hq2 : q * q ∣ m := by
              have h' : ((q ^ 2 : ℕ) : ℤ) ∣ (m : ℤ) := by simpa [sq] using h
              simpa [sq] using Int.natCast_dvd_natCast.mp h'
            exact hqp.not_isUnit (hmsf q hq2)
          have hge1 : 1 ≤ multiplicity (Ideal.span {(q : ℤ)}) (Ideal.span {(m : ℤ)}) :=
            hfin_mZ.le_multiplicity_of_pow_dvd (by simpa using hdvd1)
          have hlt2 : multiplicity (Ideal.span {(q : ℤ)}) (Ideal.span {(m : ℤ)}) < 2 := by
            by_contra hge2
            exact hndvd2 ((pow_dvd_pow _ (by omega : 2 ≤ _)).trans (pow_multiplicity_dvd _ _))
          omega
        have hem := Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul
          (R := ℤ) (S := 𝓞 F) (v := Ideal.span {(q : ℤ)}) (w := v.asIdeal)
          (I := Ideal.span {(m : ℤ)}) (by simp [hm0]) hq_irred v.prime.irreducible v.ne_bot
        rw [hmap_m, hfin_m.emultiplicity_eq_multiplicity, hfin_mZ.emultiplicity_eq_multiplicity,
          hmult_mZ, Nat.cast_one, mul_one] at hem
        have hram : (Ideal.span {(q : ℤ)}).ramificationIdx' v.asIdeal =
            v.asIdeal.ramificationIdx ℤ :=
          Ideal.ramificationIdx'_eq_ramificationIdx (Ideal.span {(q : ℤ)}) v.asIdeal
            (by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact Int.natCast_ne_zero.mpr hqp.ne_zero)
        rw [hram, he1] at hem
        exact Nat.cast_injective hem
      · have hv_exp0 : (abelianConductor F L).exponent v = 0 := by
          by_contra hne0
          have hv_supp : v ∈ (abelianConductor F L).support := (hmem_supp_iff v).mpr hne0
          exact hq_mem (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv_supp, hvp⟩, rfl⟩)
        rw [hv_exp0]
        refine (multiplicity_eq_zero (.of_prime_left v.prime hmI_ne)).mpr fun hdvd ↦ ?_
        have hq_dvd_m := (HeightOneSpectrum.asIdeal_dvd_span_natCast_iff v m).mp hdvd
        exact hq_mem (hdvd_prod_Sq _ (TauCeti.prime_rationalPrimeBelow v) hq_dvd_m)
  -- Assemble `(abelianConductor F L).finitePart = a_p * Ideal.span {(m : 𝓞 F)}`.
  have hfinite_eq : (abelianConductor F L).finitePart = a_p * Ideal.span {(m : 𝓞 F)} := by
    have hfin_ne := (abelianConductor F L).finitePart_ne_zero
    rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity hfin_ne,
      ← Ideal.finprod_heightOneSpectrum_pow_multiplicity (mul_ne_zero hap_ne hmI_ne)]
    refine finprod_congr fun v ↦ congrArg (v.asIdeal ^ ·) ?_
    have hfin_prod : FiniteMultiplicity v.asIdeal (a_p * Ideal.span {(m : 𝓞 F)}) :=
      .of_prime_left v.prime (mul_ne_zero hap_ne hmI_ne)
    have hfin_ap : FiniteMultiplicity v.asIdeal a_p := .of_prime_left v.prime hap_ne
    have hfin_m : FiniteMultiplicity v.asIdeal (Ideal.span {(m : 𝓞 F)}) :=
      .of_prime_left v.prime hmI_ne
    have hmul : multiplicity v.asIdeal (a_p * Ideal.span {(m : 𝓞 F)}) =
        multiplicity v.asIdeal a_p + multiplicity v.asIdeal (Ideal.span {(m : 𝓞 F)}) := by
      have h1 : (multiplicity v.asIdeal (a_p * Ideal.span {(m : 𝓞 F)}) : ℕ∞) =
          (multiplicity v.asIdeal a_p + multiplicity v.asIdeal (Ideal.span {(m : 𝓞 F)}) : ℕ) := by
        rw [← hfin_prod.emultiplicity_eq_multiplicity, emultiplicity_mul v.prime,
          hfin_ap.emultiplicity_eq_multiplicity, hfin_m.emultiplicity_eq_multiplicity, Nat.cast_add]
      exact Nat.cast_injective h1
    rw [hmul, hmult_ap v, hmult_m v, ← Modulus.exponent_eq_multiplicity]
    split_ifs <;> omega
  have hdiscr_eq : (NumberField.discr L).natAbs =
      (NumberField.discr F).natAbs ^ p * (Ideal.absNorm a_p * m ^ 2) ^ (p - 1) := by
    rw [NumberField.natAbs_discr_eq_pow_mul_absNorm_relDiscr F L, hLF_deg, hcond_discr, hfinite_eq,
      map_pow, map_mul, absNorm_span_natCast, hF_deg]
  exact ⟨a_p, m, hfinite_eq, hinf_empty, hap_dvd, hm0, hmsf, hmp, hunram_m, hdiscr_eq⟩

end DihedralConductorDecomposition

end Papers.arxiv_2309_07204
