/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anouar Bahrouni, Hlel Missaoui, Hichem
   Ounaies, "On the fractional Musielak-Sobolev spaces in R d : Embedding results &
   applications", arXiv:2302.09073, https://arxiv.org/abs/2302.09073, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128284. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MusielakSobolev.FractionalSpace

import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Restriction, Lattice-Cube Splitting, and Translation Equivariance

Domain-operation infrastructure for `FractionalMusielakSobolev d s G Ω`:

1. **Restriction and lattice-cube splitting (`\label{prop:ms-ft-restrict}`)**:
   continuous linear restriction `FractionalMusielakSobolev.restrict` for `U ⊆ Ω`,
   modular/norm monotonicity, and countable `tsum` decompositions over `openLatticeCube d r z`.
2. **Translation equivariance (`\label{prop:ms-ft-translate}`)**:
   `translateTwoPoint`, linear isometric equivalences `MusielakOrliczSpace.translateEquiv` and
   `FractionalMusielakSobolev.translateEquiv` from `v +ᵥ Ω` to `Ω`, and transfer of scaling,
   unit, and `(A1)` bounds.

## References

Harjulehto--Hästö, Springer LNM 2236, 2019; Fernández Bonder--Salort, *J. Funct. Anal.* 277,
2019; Azroul--Benkirane--Shimi--Srati, *Appl. Anal.* 100, 2021.
-/

namespace MeasureTheory

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace RealInnerProductSpace Pointwise

noncomputable section
public section

/-! ### 1. Restriction and lattice-cube splitting -/

section Helpers

private lemma summable_of_tsum_ofReal_ne_top {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hne : (∑' i, ENNReal.ofReal (f i)) ≠ ∞) :
    Summable f ∧ ENNReal.ofReal (∑' i, f i) = ∑' i, ENNReal.ofReal (f i) := by
  have hsum : Summable f := summable_of_sum_le hf fun s ↦ by
    have hle : ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑' i, ENNReal.ofReal (f i) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hf i]
      exact sum_le_tsum s
    have htr := ENNReal.toReal_mono hne hle
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ hf i)] at htr
  exact ⟨hsum, ENNReal.ofReal_tsum_of_nonneg hf hsum⟩

end Helpers

section RestrictionAndCubes

variable {d : ℕ} {s : ℝ} {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
  [hG : Fact (IsGenNFunction (uncurryTwoPoint G))] {U Ω : Set (EuclideanSpace ℝ (Fin d))}

namespace FractionalMusielakSobolev

/-- Continuous linear restriction map `W^{s, G}(Ω) →L[ℝ] W^{s, G}(U)` for `U ⊆ Ω`. -/
def restrict (hU : U ⊆ Ω) :
    FractionalMusielakSobolev d s G Ω →L[ℝ] FractionalMusielakSobolev d s G U :=
  LinearMap.mkContinuous
    ({ toFun := fun u ↦ (u.memFractionalMusielakSobolev.mono_set hU).toFractionalMusielakSobolev u
       map_add' := fun u v ↦ by
         apply ext
         have h_ac : (volume.restrict U : Measure (EuclideanSpace ℝ (Fin d))).AbsolutelyContinuous
             (volume.restrict Ω) :=
           Measure.absolutelyContinuous_of_le (Measure.restrict_mono hU le_rfl)
         have h_add := (coeFn_toFractionalMusielakSobolev
           ((u + v).memFractionalMusielakSobolev.mono_set hU)).trans (h_ac.ae_le (coeFn_add u v))
         have h_u := coeFn_toFractionalMusielakSobolev (u.memFractionalMusielakSobolev.mono_set hU)
         have h_v := coeFn_toFractionalMusielakSobolev (v.memFractionalMusielakSobolev.mono_set hU)
         have h_rhs := coeFn_add
           ((u.memFractionalMusielakSobolev.mono_set hU).toFractionalMusielakSobolev u)
           ((v.memFractionalMusielakSobolev.mono_set hU).toFractionalMusielakSobolev v)
         filter_upwards [h_add, h_u, h_v, h_rhs] with x ha hu hv hr
         rw [ha, hr, Pi.add_apply, Pi.add_apply, hu, hv]
       map_smul' := fun c u ↦ by
         apply ext
         have h_ac : (volume.restrict U : Measure (EuclideanSpace ℝ (Fin d))).AbsolutelyContinuous
             (volume.restrict Ω) :=
           Measure.absolutelyContinuous_of_le (Measure.restrict_mono hU le_rfl)
         have h_smul := (coeFn_toFractionalMusielakSobolev
           ((c • u).memFractionalMusielakSobolev.mono_set hU)).trans
           (h_ac.ae_le (coeFn_smul c u))
         have h_u := coeFn_toFractionalMusielakSobolev (u.memFractionalMusielakSobolev.mono_set hU)
         have h_rhs := coeFn_smul c
           ((u.memFractionalMusielakSobolev.mono_set hU).toFractionalMusielakSobolev u)
         filter_upwards [h_smul, h_u, h_rhs] with x hs hu hr
         rw [hs, RingHom.id_apply, hr, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
           hu] } :
      FractionalMusielakSobolev d s G Ω →ₗ[ℝ] FractionalMusielakSobolev d s G U) 1
    fun u ↦ by
      rw [one_mul]
      change ‖((u.memFractionalMusielakSobolev.mono_set hU).toFractionalMusielakSobolev u
          ).toMusielakOrlicz‖ +
        ‖((u.memFractionalMusielakSobolev.mono_set hU).toFractionalMusielakSobolev u
          ).diffQuotOrlicz‖ ≤ ‖u.toMusielakOrlicz‖ + ‖u.diffQuotOrlicz‖
      have h1 : ‖((u.memFractionalMusielakSobolev.mono_set hU).toFractionalMusielakSobolev u
          ).toMusielakOrlicz‖ ≤ ‖u.toMusielakOrlicz‖ := by
        rw [MusielakOrliczSpace.norm_def, MusielakOrliczSpace.norm_def,
          musielakLuxemburgNorm_def, musielakLuxemburgNorm_def]
        refine ENNReal.toReal_mono (MusielakOrliczSpace.eMusielakLuxemburgNorm_ne_top _) ?_
        have hae : ⇑((u.memFractionalMusielakSobolev.mono_set hU).toFractionalMusielakSobolev
            u).toMusielakOrlicz =ᵐ[volume.restrict U] ⇑u :=
          coeFn_toFractionalMusielakSobolev (u.memFractionalMusielakSobolev.mono_set hU)
        rw [eMusielakLuxemburgNorm_congr_ae hae]
        exact le_iInf₂ fun r hr ↦ le_iInf fun hle ↦
          iInf₂_le_of_le r hr <| iInf_le _ <|
            (lintegral_mono' (Measure.restrict_mono hU le_rfl) le_rfl).trans hle
      have h2 : ‖((u.memFractionalMusielakSobolev.mono_set hU).toFractionalMusielakSobolev u
          ).diffQuotOrlicz‖ ≤ ‖u.diffQuotOrlicz‖ := by
        rw [norm_diffQuotOrlicz, norm_diffQuotOrlicz, fracGagliardoSeminorm_def,
          fracGagliardoSeminorm_def, musielakLuxemburgNorm_def, musielakLuxemburgNorm_def]
        refine ENNReal.toReal_mono u.memGenMusielakOrlicz_fracDiffQuot.2.ne ?_
        have hae := fracDiffQuot_congr_ae s
          (coeFn_toFractionalMusielakSobolev (u.memFractionalMusielakSobolev.mono_set hU))
        rw [eMusielakLuxemburgNorm_congr_ae hae]
        exact le_iInf₂ fun r hr ↦ le_iInf fun hle ↦
          iInf₂_le_of_le r hr <| iInf_le _ <|
            (lintegral_mono' (fracGagliardoMeasure_mono hU) le_rfl).trans hle
      exact add_le_add h1 h2

theorem coeFn_restrict (hU : U ⊆ Ω) (u : FractionalMusielakSobolev d s G Ω) :
    ⇑(u.restrict hU) =ᵐ[volume.restrict U] ⇑u :=
  coeFn_toFractionalMusielakSobolev (u.memFractionalMusielakSobolev.mono_set hU)

theorem norm_restrict_le (hU : U ⊆ Ω) (u : FractionalMusielakSobolev d s G Ω) :
    ‖u.restrict hU‖ ≤ ‖u‖ :=
  ((restrict hU).le_opNorm u).trans <|
    mul_le_of_le_one_left (norm_nonneg u) (LinearMap.mkContinuous_norm_le _ zero_le_one _)

theorem eJointModular_restrict_le (hU : U ⊆ Ω) (u : FractionalMusielakSobolev d s G Ω) :
    (u.restrict hU).eJointModular ≤ u.eJointModular := by
  rw [eJointModular_def, eJointModular_def,
    genMusielakModular_congr_ae (coeFn_restrict hU u),
    fracGagliardoModular_congr_ae s G (coeFn_restrict hU u)]
  exact add_le_add
    (lintegral_mono' (Measure.restrict_mono hU le_rfl) le_rfl)
    (lintegral_mono' (fracGagliardoMeasure_mono hU) le_rfl)

theorem jointLuxemburgNorm_restrict_le (hU : U ⊆ Ω) (u : FractionalMusielakSobolev d s G Ω) :
    (u.restrict hU).jointLuxemburgNorm ≤ u.jointLuxemburgNorm := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let c : ℝ := u.jointLuxemburgNorm + ε / 2
  have hc : 0 < c := add_pos_of_nonneg_of_pos u.jointLuxemburgNorm_nonneg (half_pos hε)
  have hmod : (c⁻¹ • u).eJointModular ≤ 1 := by
    have hm := (u.jointLuxemburgNorm_le_iff hc).1 (by dsimp [c]; linarith)
    rwa [eJointModular_def, genMusielakModular_congr_ae (coeFn_smul c⁻¹ u),
      fracGagliardoModular_congr_ae s G (coeFn_smul c⁻¹ u)]
  have hmod_r : (c⁻¹ • u.restrict hU).eJointModular ≤ 1 := by
    rw [← map_smul]; exact (eJointModular_restrict_le hU (c⁻¹ • u)).trans hmod
  rw [eJointModular_def, genMusielakModular_congr_ae (coeFn_smul c⁻¹ (u.restrict hU)),
    fracGagliardoModular_congr_ae s G (coeFn_smul c⁻¹ (u.restrict hU))] at hmod_r
  exact ((u.restrict hU).jointLuxemburgNorm_le_iff hc).2 hmod_r |>.trans_lt (by dsimp [c]; linarith)

theorem jointModular_restrict_le {ℓ m : ℝ}
    (hsc : HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) ℓ m)
    (hU : U ⊆ Ω) (u : FractionalMusielakSobolev d s G Ω) :
    (u.restrict hU).jointModular ≤ u.jointModular := by
  have hi1 := integrable_of_memGenMusielakOrlicz hG.out.diagTrace hsc.diagTrace_univ
    (MusielakOrliczSpace.memGenMusielakOrlicz (u.restrict hU).toMusielakOrlicz)
  have hi2 := integrable_of_memGenMusielakOrlicz hG.out hsc
    (u.restrict hU).memGenMusielakOrlicz_fracDiffQuot
  have hu1 := integrable_of_memGenMusielakOrlicz hG.out.diagTrace hsc.diagTrace_univ
    (MusielakOrliczSpace.memGenMusielakOrlicz u.toMusielakOrlicz)
  have hu2 := integrable_of_memGenMusielakOrlicz hG.out hsc u.memGenMusielakOrlicz_fracDiffQuot
  have hof1 : ENNReal.ofReal (u.restrict hU).jointModular = (u.restrict hU).eJointModular := by
    rw [jointModular_def, ENNReal.ofReal_add (musielakIntegral_nonneg hG.out.diagTrace _ _)
        (fracGagliardoIntegral_nonneg s hG.out _ _),
      ofReal_musielakIntegral_eq_genMusielakModular hG.out.diagTrace hi1,
      fracGagliardoIntegral_def, ofReal_musielakIntegral_eq_genMusielakModular hG.out hi2,
      ← fracGagliardoModular_def, eJointModular_def]
  have hof2 : ENNReal.ofReal u.jointModular = u.eJointModular := by
    rw [jointModular_def, ENNReal.ofReal_add (musielakIntegral_nonneg hG.out.diagTrace _ _)
        (fracGagliardoIntegral_nonneg s hG.out _ _),
      ofReal_musielakIntegral_eq_genMusielakModular hG.out.diagTrace hu1,
      fracGagliardoIntegral_def, ofReal_musielakIntegral_eq_genMusielakModular hG.out hu2,
      ← fracGagliardoModular_def, eJointModular_def]
  exact (ENNReal.ofReal_le_ofReal_iff u.jointModular_nonneg).1 <| by
    rw [hof1, hof2]; exact eJointModular_restrict_le hU u

/-- Extended joint modular `tsum` upper bound over disjoint open lattice cubes
`openLatticeCube d r z`. -/
theorem tsum_eJointModular_restrict_openLatticeCube_le {r : ℝ} (hr : 0 < r)
    (u : FractionalMusielakSobolev d s G Set.univ) :
    (∑' z : Fin d → ℤ, (u.restrict (subset_univ (openLatticeCube d r z))).eJointModular) ≤
      u.eJointModular := by
  have heq : ∀ z : Fin d → ℤ,
      (u.restrict (subset_univ (openLatticeCube d r z))).eJointModular =
        genMusielakModular (diagTrace G) u (volume.restrict (openLatticeCube d r z)) +
          fracGagliardoModular d s G (openLatticeCube d r z) u := fun z ↦ by
    rw [eJointModular_def, genMusielakModular_congr_ae (coeFn_restrict _ u),
      fracGagliardoModular_congr_ae s G (coeFn_restrict _ u)]
  simp_rw [heq, tsum_add]
  have hdiag : (∑' z : Fin d → ℤ,
      genMusielakModular (diagTrace G) u (volume.restrict (openLatticeCube d r z))) =
      genMusielakModular (diagTrace G) u (volume.restrict Set.univ) := by
    simp only [genMusielakModular_def]
    have hvol : ∫⁻ x, ENNReal.ofReal (diagTrace G x ‖u x‖) ∂(volume.restrict Set.univ) =
        ∫⁻ x, ENNReal.ofReal (diagTrace G x ‖u x‖) :=
      congrArg (fun μ ↦ ∫⁻ x, ENNReal.ofReal (diagTrace G x ‖u x‖) ∂μ) Measure.restrict_univ
    exact (lintegral_eq_tsum_openLatticeCube hr _).symm.trans hvol.symm
  have hgag : (∑' z : Fin d → ℤ, fracGagliardoModular d s G (openLatticeCube d r z) u) ≤
      fracGagliardoModular d s G Set.univ u := by
    have hsplit : ∀ z : Fin d → ℤ, fracGagliardoModular d s G (openLatticeCube d r z) u =
        ∫⁻ p in openLatticeCube d r z ×ˢ openLatticeCube d r z,
          twoPointGagliardoKernel d p *
            ENNReal.ofReal (uncurryTwoPoint G p ‖fracDiffQuot s u p‖) ∂(volume.prod volume) :=
      fun z ↦ by
        rw [fracGagliardoModular_def, genMusielakModular_def, lintegral_fracGagliardoMeasure]
    simp_rw [hsplit]
    calc (∑' z : Fin d → ℤ, ∫⁻ p in openLatticeCube d r z ×ˢ openLatticeCube d r z,
          twoPointGagliardoKernel d p *
            ENNReal.ofReal (uncurryTwoPoint G p ‖fracDiffQuot s u p‖) ∂(volume.prod volume))
        ≤ ∫⁻ p, twoPointGagliardoKernel d p *
            ENNReal.ofReal (uncurryTwoPoint G p ‖fracDiffQuot s u p‖) ∂(volume.prod volume) :=
          tsum_openLatticeCube_prod_lintegral_le hr _
      _ = fracGagliardoModular d s G Set.univ u := by
          rw [fracGagliardoModular_def, genMusielakModular_def, lintegral_fracGagliardoMeasure,
            Set.univ_prod_univ, setLIntegral_univ]
  rw [eJointModular_def]
  exact add_le_add hdiag.le hgag

/-- Real-valued joint modular `tsum` bound and summability over `openLatticeCube d r z`. -/
theorem summable_and_tsum_jointModular_restrict_openLatticeCube_le {ℓ m r : ℝ}
    (hsc : HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) ℓ m) (hr : 0 < r)
    (u : FractionalMusielakSobolev d s G Set.univ) :
    Summable (fun z : Fin d → ℤ ↦ (u.restrict (subset_univ (openLatticeCube d r z))).jointModular) ∧
      (∑' z : Fin d → ℤ, (u.restrict (subset_univ (openLatticeCube d r z))).jointModular) ≤
        u.jointModular := by
  have hof : ∀ z : Fin d → ℤ,
      ENNReal.ofReal (u.restrict (subset_univ (openLatticeCube d r z))).jointModular =
        (u.restrict (subset_univ (openLatticeCube d r z))).eJointModular := fun z ↦ by
    have hi1 := integrable_of_memGenMusielakOrlicz hG.out.diagTrace hsc.diagTrace_univ
      (MusielakOrliczSpace.memGenMusielakOrlicz
        (u.restrict (subset_univ (openLatticeCube d r z))).toMusielakOrlicz)
    have hi2 := integrable_of_memGenMusielakOrlicz hG.out hsc
      (u.restrict (subset_univ (openLatticeCube d r z))).memGenMusielakOrlicz_fracDiffQuot
    rw [jointModular_def, ENNReal.ofReal_add (musielakIntegral_nonneg hG.out.diagTrace _ _)
        (fracGagliardoIntegral_nonneg s hG.out _ _),
      ofReal_musielakIntegral_eq_genMusielakModular hG.out.diagTrace hi1,
      fracGagliardoIntegral_def, ofReal_musielakIntegral_eq_genMusielakModular hG.out hi2,
      ← fracGagliardoModular_def, eJointModular_def]
  have hu1 := integrable_of_memGenMusielakOrlicz hG.out.diagTrace hsc.diagTrace_univ
    (MusielakOrliczSpace.memGenMusielakOrlicz u.toMusielakOrlicz)
  have hu2 := integrable_of_memGenMusielakOrlicz hG.out hsc u.memGenMusielakOrlicz_fracDiffQuot
  have hof_u : ENNReal.ofReal u.jointModular = u.eJointModular := by
    rw [jointModular_def, ENNReal.ofReal_add (musielakIntegral_nonneg hG.out.diagTrace _ _)
        (fracGagliardoIntegral_nonneg s hG.out _ _),
      ofReal_musielakIntegral_eq_genMusielakModular hG.out.diagTrace hu1,
      fracGagliardoIntegral_def, ofReal_musielakIntegral_eq_genMusielakModular hG.out hu2,
      ← fracGagliardoModular_def, eJointModular_def]
  have htsum_lt : (∑' z : Fin d → ℤ, ENNReal.ofReal
      (u.restrict (subset_univ (openLatticeCube d r z))).jointModular) ≤
      ENNReal.ofReal u.jointModular := by
    simpa only [hof, hof_u] using tsum_eJointModular_restrict_openLatticeCube_le hr u
  have hne : (∑' z : Fin d → ℤ, ENNReal.ofReal
      (u.restrict (subset_univ (openLatticeCube d r z))).jointModular) ≠ ∞ :=
    (htsum_lt.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨hsum, hof_tsum⟩ := summable_of_tsum_ofReal_ne_top (fun z ↦ jointModular_nonneg _) hne
  refine ⟨hsum, (ENNReal.ofReal_le_ofReal_iff u.jointModular_nonneg).1 ?_⟩
  rw [hof_tsum]
  exact htsum_lt

end FractionalMusielakSobolev

/-- Splitting `genMusielakModular Φ u (volume.restrict Set.univ)` into a countable
sum over `openLatticeCube d r z` (`r > 0`). -/
theorem tsum_genMusielakModular_openLatticeCube_eq {d : ℕ} {r : ℝ} (hr : 0 < r)
    (Φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∑' z : Fin d → ℤ, genMusielakModular Φ u (volume.restrict (openLatticeCube d r z))) =
      genMusielakModular Φ u (volume.restrict Set.univ) := by
  rw [genMusielakModular_def, Measure.restrict_univ, lintegral_eq_tsum_openLatticeCube hr]; rfl

/-- Splitting a real Musielak integral over `Set.univ` into a `tsum` over `openLatticeCube d r z`.
-/
theorem tsum_musielakIntegral_openLatticeCube_eq {d : ℕ} {r : ℝ} (hr : 0 < r)
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hΦ : IsGenNFunction Φ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : Integrable (fun x ↦ Φ x ‖u x‖) volume) :
    Summable (fun z : Fin d → ℤ ↦ musielakIntegral Φ u (volume.restrict (openLatticeCube d r z))) ∧
      (∑' z : Fin d → ℤ, musielakIntegral Φ u (volume.restrict (openLatticeCube d r z))) =
        musielakIntegral Φ u (volume.restrict Set.univ) := by
  have hi_u : Integrable (fun x ↦ Φ x ‖u x‖) (volume.restrict Set.univ) := by
    simpa [Measure.restrict_univ] using hu
  have hi_z : ∀ z : Fin d → ℤ,
      Integrable (fun x ↦ Φ x ‖u x‖) (volume.restrict (openLatticeCube d r z)) :=
    fun z ↦ hu.restrict
  have hof : ∀ z : Fin d → ℤ,
      ENNReal.ofReal (musielakIntegral Φ u (volume.restrict (openLatticeCube d r z))) =
        genMusielakModular Φ u (volume.restrict (openLatticeCube d r z)) :=
    fun z ↦ ofReal_musielakIntegral_eq_genMusielakModular hΦ (hi_z z)
  have hof_u : ENNReal.ofReal (musielakIntegral Φ u (volume.restrict Set.univ)) =
      genMusielakModular Φ u (volume.restrict Set.univ) :=
    ofReal_musielakIntegral_eq_genMusielakModular hΦ hi_u
  have hts : (∑' z : Fin d → ℤ, ENNReal.ofReal
      (musielakIntegral Φ u (volume.restrict (openLatticeCube d r z)))) =
      ENNReal.ofReal (musielakIntegral Φ u (volume.restrict Set.univ)) := by
    simpa only [hof, hof_u] using tsum_genMusielakModular_openLatticeCube_eq hr Φ u
  have hne : (∑' z : Fin d → ℤ, ENNReal.ofReal
      (musielakIntegral Φ u (volume.restrict (openLatticeCube d r z)))) ≠ ∞ :=
    hts ▸ ENNReal.ofReal_ne_top
  obtain ⟨hsum, hof_tsum⟩ := summable_of_tsum_ofReal_ne_top
    (fun z ↦ musielakIntegral_nonneg hΦ _ _) hne
  refine ⟨hsum, (ENNReal.ofReal_eq_ofReal_iff
    (tsum_nonneg fun z ↦ musielakIntegral_nonneg hΦ _ _) (musielakIntegral_nonneg hΦ _ _)).1 ?_⟩
  rw [hof_tsum, hts]

end RestrictionAndCubes

/-! ### 2. Translation invariance (`translateEquiv`) -/

section Translation

variable {d : ℕ}

/-- Two-point $N$-function translated by `v : ℝ^d`: `(x, y, t) ↦ G (v + x) (v + y) t`. -/
@[expose] def translateTwoPoint (v : EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  G (v + x) (v + y) t

theorem translateTwoPoint_def (v : EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    translateTwoPoint v G = fun x y t ↦ G (v + x) (v + y) t := rfl

@[simp, grind =] theorem translateTwoPoint_apply (v : EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    translateTwoPoint v G x y t = G (v + x) (v + y) t := rfl

@[simp, grind =] theorem diagTrace_translateTwoPoint (v : EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    diagTrace (translateTwoPoint v G) = fun x t ↦ diagTrace G (v + x) t := rfl

theorem IsGenNFunction.translate {Φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hΦ : IsGenNFunction Φ)
    (v : EuclideanSpace ℝ (Fin d)) :
    IsGenNFunction (fun x t ↦ Φ (v + x) t) :=
  isGenNFunction_iff.2
    ⟨fun t ↦ (hΦ.measurable_eval t).comp (measurable_const_add v), fun x ↦ hΦ.isNFunction (v + x)⟩

theorem IsGenNFunction.translateTwoPoint
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hG : IsGenNFunction (uncurryTwoPoint G)) (v : EuclideanSpace ℝ (Fin d)) :
    IsGenNFunction (uncurryTwoPoint (MeasureTheory.translateTwoPoint v G)) :=
  isGenNFunction_iff.2
    ⟨fun t ↦ (hG.measurable_eval t).comp
      (((measurable_const_add v).comp measurable_fst).prodMk
        ((measurable_const_add v).comp measurable_snd)),
      fun p ↦ hG.isNFunction (v + p.1, v + p.2)⟩

theorem HasUniformScalingBoundsOn.translateTwoPoint {S : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ℓ m : ℝ}
    (v : EuclideanSpace ℝ (Fin d))
    (h : HasUniformScalingBoundsOn ((v +ᵥ S) ×ˢ (v +ᵥ S)) (uncurryTwoPoint G) ℓ m) :
    HasUniformScalingBoundsOn (S ×ˢ S)
      (uncurryTwoPoint (MeasureTheory.translateTwoPoint v G)) ℓ m :=
  fun p hp ↦ h (v + p.1, v + p.2) ⟨vadd_mem_vadd_set hp.1, vadd_mem_vadd_set hp.2⟩

theorem HasUniformScalingBoundsOn.translateTwoPoint_univ
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ℓ m : ℝ}
    (v : EuclideanSpace ℝ (Fin d))
    (h : HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) ℓ m) :
    HasUniformScalingBoundsOn Set.univ
      (uncurryTwoPoint (MeasureTheory.translateTwoPoint v G)) ℓ m :=
  fun p _ ↦ h (v + p.1, v + p.2) (mem_univ _)

theorem UniformUnitBoundsOn.translateTwoPoint {S : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {C₁ C₂ : ℝ}
    (v : EuclideanSpace ℝ (Fin d))
    (h : UniformUnitBoundsOn ((v +ᵥ S) ×ˢ (v +ᵥ S)) (uncurryTwoPoint G) C₁ C₂) :
    UniformUnitBoundsOn (S ×ˢ S)
      (uncurryTwoPoint (MeasureTheory.translateTwoPoint v G)) C₁ C₂ :=
  ⟨h.1, h.2.1, fun p hp ↦ h.2.2 (v + p.1, v + p.2) ⟨vadd_mem_vadd_set hp.1, vadd_mem_vadd_set hp.2⟩⟩

theorem UniformUnitBoundsOn.translateTwoPoint_univ
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {C₁ C₂ : ℝ}
    (v : EuclideanSpace ℝ (Fin d))
    (h : UniformUnitBoundsOn Set.univ (uncurryTwoPoint G) C₁ C₂) :
    UniformUnitBoundsOn Set.univ
      (uncurryTwoPoint (MeasureTheory.translateTwoPoint v G)) C₁ C₂ :=
  ⟨h.1, h.2.1, fun p _ ↦ h.2.2 (v + p.1, v + p.2) (mem_univ _)⟩

theorem TwoPointA1.translateTwoPoint {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {β : ℝ}
    (v : EuclideanSpace ℝ (Fin d)) (h : TwoPointA1 d (v +ᵥ Ω) G β) :
    TwoPointA1 d Ω (MeasureTheory.translateTwoPoint v G) β := by
  refine ⟨h.1, h.2.1, fun c r hr hvol x hx y hy z hz t ht ↦ ?_⟩
  have hvol_eq : volume (Metric.ball (v + c) r) = volume (Metric.ball c r) := by
    rw [← vadd_eq_add, ← Metric.vadd_ball, measure_vadd]
  have hvol' : volume (Metric.ball (v + c) r) ≤ 1 := hvol_eq ▸ hvol
  have hmem : ∀ w ∈ Metric.ball c r ∩ Ω, v + w ∈ Metric.ball (v + c) r ∩ (v +ᵥ Ω) :=
    fun w hw ↦ ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hw.1, vadd_mem_vadd_set hw.2⟩
  have hres := h.2.2 (v + c) r hr hvol' (v + x) (hmem x hx) (v + y) (hmem y hy)
    (v + z) (hmem z hz) t ht
  rw [hvol_eq] at hres
  simpa only [diagTrace_translateTwoPoint, translateTwoPoint_apply] using hres

theorem TwoPointA1.mono {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {β : ℝ}
    (h : TwoPointA1 d Ω₂ G β) (hsub : Ω₁ ⊆ Ω₂) : TwoPointA1 d Ω₁ G β :=
  ⟨h.1, h.2.1, fun c r hr hvol x hx y hy z hz ↦
    h.2.2 c r hr hvol x ⟨hx.1, hsub hx.2⟩ y ⟨hy.1, hsub hy.2⟩ z ⟨hz.1, hsub hz.2⟩⟩

private lemma eMusielakLuxemburgNorm_eq_of_lintegral {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {Φ₁ : X → ℝ → ℝ} {Φ₂ : Y → ℝ → ℝ} {f₁ : X → ℝ} {f₂ : Y → ℝ}
    {μ₁ : Measure X} {μ₂ : Measure Y}
    (hl : ∀ r : ℝ≥0,
      ∫⁻ x, ENNReal.ofReal (Φ₁ x (‖f₁ x‖ / (r : ℝ))) ∂μ₁ =
        ∫⁻ y, ENNReal.ofReal (Φ₂ y (‖f₂ y‖ / (r : ℝ))) ∂μ₂) :
    eMusielakLuxemburgNorm Φ₁ f₁ μ₁ = eMusielakLuxemburgNorm Φ₂ f₂ μ₂ := by
  simp only [eMusielakLuxemburgNorm_def]
  refine iInf_congr fun r ↦ ?_
  have heq : (∫⁻ x, ENNReal.ofReal (Φ₁ x (‖f₁ x‖ / (r : ℝ))) ∂μ₁ ≤ 1) =
      (∫⁻ y, ENNReal.ofReal (Φ₂ y (‖f₂ y‖ / (r : ℝ))) ∂μ₂ ≤ 1) := by rw [hl r]
  refine iInf_congr fun hr ↦ ?_
  exact congrArg (fun p : Prop ↦ ⨅ (_ : p), (r : ℝ≥0∞)) heq

private lemma measurePreserving_vadd_restrict (v : EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ v + x)
      (volume.restrict Ω) (volume.restrict (v +ᵥ Ω)) := by
  refine ⟨measurable_const_add v, Measure.ext fun S hSm ↦ ?_⟩
  rw [Measure.map_apply (measurable_const_add v) hSm, Measure.restrict_apply hSm,
    Measure.restrict_apply ((measurable_const_add v) hSm)]
  have himg : ((fun x : EuclideanSpace ℝ (Fin d) ↦ v + x) ⁻¹' S) ∩ Ω =
      (fun x : EuclideanSpace ℝ (Fin d) ↦ v + x) ⁻¹' (S ∩ (v +ᵥ Ω)) := by
    ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem]
  rw [himg]
  exact (measurePreserving_add_left volume v).measure_preimage_equiv
    (f := MeasurableEquiv.addLeft v) (S ∩ (v +ᵥ Ω))

private lemma measurePreserving_vadd_fracGagliardoMeasure (v : EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    MeasurePreserving (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (v + p.1, v + p.2))
      (fracGagliardoMeasure d Ω) (fracGagliardoMeasure d (v +ᵥ Ω)) := by
  have hmp₁ := measurePreserving_vadd_restrict v Ω
  have hmp_prod : MeasurePreserving
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (v + p.1, v + p.2))
      ((volume.restrict Ω).prod (volume.restrict Ω))
      ((volume.restrict (v +ᵥ Ω)).prod (volume.restrict (v +ᵥ Ω))) := hmp₁.prod hmp₁
  have hmes_prod : MeasurableEmbedding
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (v + p.1, v + p.2)) :=
    ((Homeomorph.addLeft v).prodCongr (Homeomorph.addLeft v)).measurableEmbedding
  have hker : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      twoPointGagliardoKernel d (v + p.1, v + p.2) = twoPointGagliardoKernel d p := fun p ↦ by
    simp [twoPointGagliardoKernel_def, eDist_eq_eNorm_sub]
  refine ⟨hmp_prod.measurable, Measure.ext fun S hSm ↦ ?_⟩
  rw [Measure.map_apply hmp_prod.measurable hSm, fracGagliardoMeasure_def, fracGagliardoMeasure_def,
    withDensity_apply _ (hmp_prod.measurable hSm), withDensity_apply _ hSm,
    setLIntegral_congr_fun (hmp_prod.measurable hSm) fun p _ ↦ (hker p).symm]
  exact hmp_prod.setLIntegral_comp_preimage_emb hmes_prod (twoPointGagliardoKernel d) S

private lemma memGenMusielakOrlicz_translate (v : EuclideanSpace ℝ (Fin d))
    (Φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) [Fact (IsGenNFunction Φ)]
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : MusielakOrliczSpace ℝ Φ (volume.restrict (v +ᵥ Ω))) :
    MemGenMusielakOrlicz (fun x t ↦ Φ (v + x) t) (fun x ↦ u (v + x)) (volume.restrict Ω) := by
  have hmp := measurePreserving_vadd_restrict v Ω
  refine ⟨(MusielakOrliczSpace.aestronglyMeasurable u).comp_measurePreserving hmp, ?_⟩
  have heq : eMusielakLuxemburgNorm (fun x t ↦ Φ (v + x) t) (fun x ↦ u (v + x))
      (volume.restrict Ω) = eMusielakLuxemburgNorm Φ u (volume.restrict (v +ᵥ Ω)) :=
    eMusielakLuxemburgNorm_eq_of_lintegral fun r ↦
      hmp.lintegral_comp_emb (Homeomorph.addLeft v).measurableEmbedding
        (fun x ↦ ENNReal.ofReal (Φ x (‖u x‖ / (r : ℝ))))
  rw [heq]; exact MusielakOrliczSpace.eMusielakLuxemburgNorm_lt_top u

/-- Linear isometric translation equivalence
`L^Φ(v +ᵥ Ω) ≃ₗᵢ[ℝ] L^{Φ(v + ·)}(Ω)` on `EuclideanSpace ℝ (Fin d)`. -/
def MusielakOrliczSpace.translateEquiv (v : EuclideanSpace ℝ (Fin d))
    (Φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) [hΦ : Fact (IsGenNFunction Φ)]
    [hΦv : Fact (IsGenNFunction fun x t ↦ Φ (v + x) t)]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    MusielakOrliczSpace ℝ Φ (volume.restrict (v +ᵥ Ω)) ≃ₗᵢ[ℝ]
      MusielakOrliczSpace ℝ (fun x t ↦ Φ (v + x) t) (volume.restrict Ω) := by
  have hmp := measurePreserving_vadd_restrict v Ω
  have hm_neg : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ -v + x)
      (volume.restrict (v +ᵥ Ω)) (volume.restrict Ω) := by
    simpa [vadd_vadd] using measurePreserving_vadd_restrict (-v) (v +ᵥ Ω)
  have fwd_mem := fun u ↦ memGenMusielakOrlicz_translate v Φ Ω u
  have inv_mem : ∀ w : MusielakOrliczSpace ℝ (fun x t ↦ Φ (v + x) t) (volume.restrict Ω),
      MemGenMusielakOrlicz Φ (fun x ↦ w (-v + x)) (volume.restrict (v +ᵥ Ω)) := fun w ↦ by
    refine ⟨(MusielakOrliczSpace.aestronglyMeasurable w).comp_measurePreserving hm_neg, ?_⟩
    have heq : eMusielakLuxemburgNorm Φ (fun x ↦ w (-v + x)) (volume.restrict (v +ᵥ Ω)) =
        eMusielakLuxemburgNorm (fun x t ↦ Φ (v + x) t) w (volume.restrict Ω) :=
      eMusielakLuxemburgNorm_eq_of_lintegral fun r ↦ by
        have hc := hm_neg.lintegral_comp_emb (Homeomorph.addLeft (-v)).measurableEmbedding
          (fun x ↦ ENNReal.ofReal (Φ (v + x) (‖w x‖ / (r : ℝ))))
        simpa only [Function.comp_def, add_neg_cancel_left] using hc
    rw [heq]; exact MusielakOrliczSpace.eMusielakLuxemburgNorm_lt_top w
  let toLin : MusielakOrliczSpace ℝ Φ (volume.restrict (v +ᵥ Ω)) →ₗ[ℝ]
      MusielakOrliczSpace ℝ (fun x t ↦ Φ (v + x) t) (volume.restrict Ω) :=
    { toFun := fun u ↦ (fwd_mem u).toMusielakOrliczSpace (fun x ↦ u (v + x))
      map_add' := fun u₁ u₂ ↦ MusielakOrliczSpace.ext <| by
        filter_upwards [MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (fwd_mem (u₁ + u₂)),
          MusielakOrliczSpace.coeFn_add ((fwd_mem u₁).toMusielakOrliczSpace _)
            ((fwd_mem u₂).toMusielakOrliczSpace _),
          MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (fwd_mem u₁),
          MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (fwd_mem u₂),
          hmp.quasiMeasurePreserving.ae_eq_comp (MusielakOrliczSpace.coeFn_add u₁ u₂)]
          with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]; exact h5
      map_smul' := fun c u ↦ MusielakOrliczSpace.ext <| by
        filter_upwards [MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (fwd_mem (c • u)),
          MusielakOrliczSpace.coeFn_smul c ((fwd_mem u).toMusielakOrliczSpace _),
          MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (fwd_mem u),
          hmp.quasiMeasurePreserving.ae_eq_comp (MusielakOrliczSpace.coeFn_smul c u)]
          with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3]; exact h4 }
  let invFun : MusielakOrliczSpace ℝ (fun x t ↦ Φ (v + x) t) (volume.restrict Ω) →
      MusielakOrliczSpace ℝ Φ (volume.restrict (v +ᵥ Ω)) :=
    fun w ↦ (inv_mem w).toMusielakOrliczSpace (fun x ↦ w (-v + x))
  have hleft : LeftInverse invFun toLin := fun u ↦ MusielakOrliczSpace.ext <| by
    filter_upwards [MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (inv_mem (toLin u)),
      hm_neg.quasiMeasurePreserving.ae_eq_comp
        (MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (fwd_mem u))] with x hx1 hx2
    dsimp only [invFun, toLin, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_def] at hx1 hx2 ⊢
    rw [hx1, hx2, add_neg_cancel_left]
  have hright : RightInverse invFun toLin := fun w ↦ MusielakOrliczSpace.ext <| by
    filter_upwards [MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (fwd_mem (invFun w)),
      hmp.quasiMeasurePreserving.ae_eq_comp
        (MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (inv_mem w))] with x hx1 hx2
    dsimp only [invFun, toLin, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_def] at hx1 hx2 ⊢
    rw [hx1, hx2, neg_add_cancel_left]
  let invLin : MusielakOrliczSpace ℝ (fun x t ↦ Φ (v + x) t) (volume.restrict Ω) →ₗ[ℝ]
      MusielakOrliczSpace ℝ Φ (volume.restrict (v +ᵥ Ω)) :=
    { toFun := invFun
      map_add' := fun w₁ w₂ ↦ by
        apply hleft.injective
        change toLin (invFun (w₁ + w₂)) = toLin (invFun w₁ + invFun w₂)
        rw [map_add, hright (w₁ + w₂), hright w₁, hright w₂]
      map_smul' := fun c w ↦ by
        apply hleft.injective
        change toLin (invFun (c • w)) = toLin (c • invFun w)
        rw [map_smul, hright (c • w), hright w] }
  exact
    { toLinearEquiv := LinearEquiv.ofLinearMap toLin invLin (LinearMap.ext hright)
        (LinearMap.ext hleft)
      norm_map' := fun u ↦ by
        change ‖toLin u‖ = ‖u‖
        dsimp only [toLin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [MusielakOrliczSpace.norm_toMusielakOrliczSpace, MusielakOrliczSpace.norm_def,
          musielakLuxemburgNorm_def, musielakLuxemburgNorm_def]
        congr 1
        exact eMusielakLuxemburgNorm_eq_of_lintegral fun r ↦
          hmp.lintegral_comp_emb (Homeomorph.addLeft v).measurableEmbedding
            (fun x ↦ ENNReal.ofReal (Φ x (‖u x‖ / (r : ℝ)))) }

theorem MusielakOrliczSpace.coeFn_translateEquiv (v : EuclideanSpace ℝ (Fin d))
    (Φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) [Fact (IsGenNFunction Φ)]
    [Fact (IsGenNFunction fun x t ↦ Φ (v + x) t)] (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : MusielakOrliczSpace ℝ Φ (volume.restrict (v +ᵥ Ω))) :
    ⇑(MusielakOrliczSpace.translateEquiv v Φ Ω u) =ᵐ[volume.restrict Ω] fun x ↦ u (v + x) :=
  MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (memGenMusielakOrlicz_translate v Φ Ω u)

namespace FractionalMusielakSobolev

/-- Linear isometric translation equivalence
`W^{s, G}(v +ᵥ Ω) ≃ₗᵢ[ℝ] W^{s, G(v + ·, v + ·)}(Ω)` preserving both `‖·‖` and `jointLuxemburgNorm`.
-/
def translateEquiv (s : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    [hG : Fact (IsGenNFunction (uncurryTwoPoint G))]
    [hGv : Fact (IsGenNFunction (uncurryTwoPoint (translateTwoPoint v G)))]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    FractionalMusielakSobolev d s G (v +ᵥ Ω) ≃ₗᵢ[ℝ]
      FractionalMusielakSobolev d s (translateTwoPoint v G) Ω := by
  have hmp_p := measurePreserving_vadd_fracGagliardoMeasure v Ω
  have hm_neg : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ -v + x)
      (volume.restrict (v +ᵥ Ω)) (volume.restrict Ω) := by
    simpa [vadd_vadd] using measurePreserving_vadd_restrict (-v) (v +ᵥ Ω)
  have hm_neg_p : MeasurePreserving
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (-v + p.1, -v + p.2))
      (fracGagliardoMeasure d (v +ᵥ Ω)) (fracGagliardoMeasure d Ω) := by
    simpa [vadd_vadd] using measurePreserving_vadd_fracGagliardoMeasure (-v) (v +ᵥ Ω)
  have hdiag_v : Fact (IsGenNFunction (fun x t ↦ diagTrace G (v + x) t)) :=
    ⟨hG.out.diagTrace.translate v⟩
  let e_orlicz : MusielakOrliczSpace ℝ (diagTrace G) (volume.restrict (v +ᵥ Ω)) ≃ₗᵢ[ℝ]
      MusielakOrliczSpace ℝ (diagTrace (translateTwoPoint v G)) (volume.restrict Ω) :=
    (MusielakOrliczSpace.translateEquiv v (diagTrace G) Ω).trans
      (MusielakOrliczSpace.congrEquiv (diagTrace_translateTwoPoint v G).symm)
  have he_coe : ∀ u : MusielakOrliczSpace ℝ (diagTrace G) (volume.restrict (v +ᵥ Ω)),
      ⇑(e_orlicz u) =ᵐ[volume.restrict Ω] fun x ↦ u (v + x) := fun u ↦ by
    dsimp only [e_orlicz, LinearIsometryEquiv.trans_apply]
    rw [MusielakOrliczSpace.coeFn_congrEquiv]
    exact MusielakOrliczSpace.coeFn_translateEquiv v (diagTrace G) Ω u
  let fwd : FractionalMusielakSobolev d s G (v +ᵥ Ω) →
      FractionalMusielakSobolev d s (translateTwoPoint v G) Ω := fun u ↦
    { toMusielakOrlicz := e_orlicz u.toMusielakOrlicz
      memGenMusielakOrlicz_fracDiffQuot := by
        have hae : fracDiffQuot s (e_orlicz u.toMusielakOrlicz) =ᵐ[fracGagliardoMeasure d Ω]
            fun p ↦ fracDiffQuot s u (v + p.1, v + p.2) :=
          (fracDiffQuot_congr_ae s (he_coe u.toMusielakOrlicz)).trans
            (Eventually.of_forall fun p ↦ by simp [fracDiffQuot_def])
        refine ⟨aestronglyMeasurable_fracDiffQuot s
          (MusielakOrliczSpace.aestronglyMeasurable _), ?_⟩
        rw [eMusielakLuxemburgNorm_congr_ae hae]
        have heq : eMusielakLuxemburgNorm (uncurryTwoPoint (translateTwoPoint v G))
            (fun p ↦ fracDiffQuot s u (v + p.1, v + p.2)) (fracGagliardoMeasure d Ω) =
            eFracGagliardoSeminorm d s G (v +ᵥ Ω) u :=
          eMusielakLuxemburgNorm_eq_of_lintegral fun r ↦
            hmp_p.lintegral_comp_emb
              ((Homeomorph.addLeft v).prodCongr (Homeomorph.addLeft v)).measurableEmbedding
              (fun p ↦ ENNReal.ofReal (uncurryTwoPoint G p (‖fracDiffQuot s u p‖ / (r : ℝ))))
        rw [heq]; exact u.memGenMusielakOrlicz_fracDiffQuot.2 }
  let inv : FractionalMusielakSobolev d s (translateTwoPoint v G) Ω →
      FractionalMusielakSobolev d s G (v +ᵥ Ω) := fun w ↦
    { toMusielakOrlicz := e_orlicz.symm w.toMusielakOrlicz
      memGenMusielakOrlicz_fracDiffQuot := by
        have hcoe_symm : ⇑(e_orlicz.symm w.toMusielakOrlicz) =ᵐ[volume.restrict (v +ᵥ Ω)]
            fun x ↦ w (-v + x) := by
          have h1 := he_coe (e_orlicz.symm w.toMusielakOrlicz)
          rw [e_orlicz.apply_symm_apply] at h1
          have h2 := hm_neg.quasiMeasurePreserving.ae_eq_comp h1.symm
          filter_upwards [h2] with x hx
          dsimp only [Function.comp_def] at hx
          simpa [add_neg_cancel_left] using hx
        have hae : fracDiffQuot s (e_orlicz.symm w.toMusielakOrlicz) =ᵐ[fracGagliardoMeasure d
            (v +ᵥ Ω)] fun p ↦ fracDiffQuot s w (-v + p.1, -v + p.2) :=
          (fracDiffQuot_congr_ae s hcoe_symm).trans
            (Eventually.of_forall fun p ↦ by simp [fracDiffQuot_def])
        refine ⟨aestronglyMeasurable_fracDiffQuot s
          (MusielakOrliczSpace.aestronglyMeasurable _), ?_⟩
        rw [eMusielakLuxemburgNorm_congr_ae hae]
        have heq : eMusielakLuxemburgNorm (uncurryTwoPoint G)
            (fun p ↦ fracDiffQuot s w (-v + p.1, -v + p.2)) (fracGagliardoMeasure d (v +ᵥ Ω)) =
            eFracGagliardoSeminorm d s (translateTwoPoint v G) Ω w :=
          eMusielakLuxemburgNorm_eq_of_lintegral fun r ↦ by
            have hc := hm_neg_p.lintegral_comp_emb
              ((Homeomorph.addLeft (-v)).prodCongr (Homeomorph.addLeft (-v))).measurableEmbedding
              (fun p ↦ ENNReal.ofReal
                (uncurryTwoPoint (translateTwoPoint v G) p (‖fracDiffQuot s w p‖ / (r : ℝ))))
            simpa only [Function.comp_def, uncurryTwoPoint_apply, translateTwoPoint_apply,
              add_neg_cancel_left] using hc
        rw [heq]; exact w.memGenMusielakOrlicz_fracDiffQuot.2 }
  exact
    { toFun := fwd
      invFun := inv
      map_add' := fun u₁ u₂ ↦
        ext_toMusielakOrlicz (map_add e_orlicz u₁.toMusielakOrlicz u₂.toMusielakOrlicz)
      map_smul' := fun c u ↦ ext_toMusielakOrlicz (map_smul e_orlicz c u.toMusielakOrlicz)
      left_inv := fun u ↦ ext_toMusielakOrlicz (e_orlicz.left_inv u.toMusielakOrlicz)
      right_inv := fun w ↦ ext_toMusielakOrlicz (e_orlicz.right_inv w.toMusielakOrlicz)
      norm_map' := fun u ↦ by
        change ‖fwd u‖ = ‖u‖
        rw [norm_eq_add_fracGagliardoSeminorm, norm_eq_add_fracGagliardoSeminorm]
        have h1 : ‖(fwd u).toMusielakOrlicz‖ = ‖u.toMusielakOrlicz‖ :=
          e_orlicz.norm_map u.toMusielakOrlicz
        have h2 : fracGagliardoSeminorm d s (translateTwoPoint v G) Ω (fwd u) =
            fracGagliardoSeminorm d s G (v +ᵥ Ω) u := by
          have hae : fracDiffQuot s (fwd u) =ᵐ[fracGagliardoMeasure d Ω]
              fun p ↦ fracDiffQuot s u (v + p.1, v + p.2) :=
            (fracDiffQuot_congr_ae s (he_coe u.toMusielakOrlicz)).trans
              (Eventually.of_forall fun p ↦ by simp [fracDiffQuot_def])
          rw [fracGagliardoSeminorm_def, fracGagliardoSeminorm_def, musielakLuxemburgNorm_def,
            musielakLuxemburgNorm_def, eMusielakLuxemburgNorm_congr_ae hae]
          congr 1
          exact eMusielakLuxemburgNorm_eq_of_lintegral fun r ↦
            hmp_p.lintegral_comp_emb
              ((Homeomorph.addLeft v).prodCongr (Homeomorph.addLeft v)).measurableEmbedding
              (fun p ↦ ENNReal.ofReal (uncurryTwoPoint G p (‖fracDiffQuot s u p‖ / (r : ℝ))))
        rw [h1, h2] }

theorem coeFn_translateEquiv {s : ℝ} (v : EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    [hG : Fact (IsGenNFunction (uncurryTwoPoint G))]
    [Fact (IsGenNFunction (uncurryTwoPoint (translateTwoPoint v G)))]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : FractionalMusielakSobolev d s G (v +ᵥ Ω)) :
    ⇑(translateEquiv s v G Ω u) =ᵐ[volume.restrict Ω] fun x ↦ u (v + x) := by
  let _ : Fact (IsGenNFunction fun x t ↦ diagTrace G (v + x) t) :=
    ⟨hG.out.diagTrace.translate v⟩
  have h1 := congrFun (MusielakOrliczSpace.coeFn_congrEquiv
    (diagTrace_translateTwoPoint v G).symm
    (MusielakOrliczSpace.translateEquiv v (diagTrace G) Ω u.toMusielakOrlicz))
  have h2 := MusielakOrliczSpace.coeFn_translateEquiv v (diagTrace G) Ω u.toMusielakOrlicz
  filter_upwards [h2] with x hx2
  exact (h1 x).trans hx2

theorem jointLuxemburgNorm_translateEquiv {s : ℝ} (v : EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    [hG : Fact (IsGenNFunction (uncurryTwoPoint G))]
    [Fact (IsGenNFunction (uncurryTwoPoint (translateTwoPoint v G)))]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : FractionalMusielakSobolev d s G (v +ᵥ Ω)) :
    (translateEquiv s v G Ω u).jointLuxemburgNorm = u.jointLuxemburgNorm := by
  have hmp := measurePreserving_vadd_restrict v Ω
  have hmp_p := measurePreserving_vadd_fracGagliardoMeasure v Ω
  have hmod_eq : ∀ c : ℝ,
      genMusielakModular (diagTrace (translateTwoPoint v G)) (c⁻¹ • ⇑(translateEquiv s v G Ω u))
          (volume.restrict Ω) +
        fracGagliardoModular d s (translateTwoPoint v G) Ω (c⁻¹ • ⇑(translateEquiv s v G Ω u)) =
      genMusielakModular (diagTrace G) (c⁻¹ • ⇑u) (volume.restrict (v +ᵥ Ω)) +
        fracGagliardoModular d s G (v +ᵥ Ω) (c⁻¹ • ⇑u) := fun c ↦ by
    have h1 := genMusielakModular_congr_ae (Φ := diagTrace (translateTwoPoint v G))
      ((coeFn_translateEquiv v G Ω u).const_smul c⁻¹)
    have h2 := fracGagliardoModular_congr_ae s (translateTwoPoint v G)
      ((coeFn_translateEquiv v G Ω u).const_smul c⁻¹)
    rw [h1, h2]
    congr 1
    · rw [genMusielakModular_def, genMusielakModular_def]
      exact hmp.lintegral_comp_emb (Homeomorph.addLeft v).measurableEmbedding
        (fun x ↦ ENNReal.ofReal (diagTrace G x ‖(c⁻¹ • ⇑u) x‖))
    · rw [fracGagliardoModular_def, fracGagliardoModular_def, genMusielakModular_def,
        genMusielakModular_def]
      have h_dq : ∀ p, fracDiffQuot s (c⁻¹ • fun x ↦ u (v + x)) p =
          fracDiffQuot s (c⁻¹ • ⇑u) (v + p.1, v + p.2) := fun p ↦ by
        simp [fracDiffQuot_def]
      simp_rw [h_dq]
      exact hmp_p.lintegral_comp_emb
        ((Homeomorph.addLeft v).prodCongr (Homeomorph.addLeft v)).measurableEmbedding
        (fun p ↦ ENNReal.ofReal (uncurryTwoPoint G p ‖fracDiffQuot s (c⁻¹ • ⇑u) p‖))
  simp_rw [jointLuxemburgNorm_eq_sInf, hmod_eq]

end FractionalMusielakSobolev

end Translation

end
end
end MeasureTheory
