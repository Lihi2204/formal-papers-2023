module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Hamdi, Deniz Gündüz, "The
   Rate-Distortion-Perception Trade-off with Side Information", arXiv:2305.13116 (v1),
   https://arxiv.org/abs/2305.13116. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13116.Converse
public import Papers.arxiv_2305_13116.Quantization

import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.ParallelComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Disintegration.Unique

/-!
# Main Theorems: D-Achievable and E-D-Achievable Regions

This module establishes the main characterization results of `arXiv:2305.13116v1` (Hamdi–Gündüz,
*The Rate-Distortion-Perception Trade-off with Side Information*) using standard Lean axioms:

1. **Theorem 7** (`theorem:D_rates_region`): full single-letter characterization of
   $\overline{\mathcal{A}_{D,\infty}} = \overline{\mathcal{A}_{D,\infty,\mathrm{perf}}} =
   \overline{\mathcal{S}_{D,\infty}}$ and the finite-common-randomness inner bound
   $\overline{\mathcal{S}_D} \subseteq \overline{\mathcal{A}_{D,\mathrm{perf}}} =
   \overline{\mathcal{A}_D}$.
2. **Corollary 8** (`corollary:E_D_rates_region`): reduction of E-D-achievability with side
   information $(X, Z)$ and distortion $d$ to Theorem 7 on augmented source $((X, Z), Z)$ and
   distortion $d'((x, z), (y, z')) = d(x, y)$, yielding $\overline{\mathcal{A}_{E\text{-}D,\infty}}
   = \overline{\mathcal{A}_{E\text{-}D,\infty,\mathrm{perf}}} =
   \overline{\mathcal{S}_{E\text{-}D,\infty}}$ and $\overline{\mathcal{S}_{E\text{-}D}}
   \subseteq \overline{\mathcal{A}_{E\text{-}D,\mathrm{perf}}} =
   \overline{\mathcal{A}_{E\text{-}D}}$.
3. **Remark 9** (`remark:finite_mutual_info`): when $I(X; Z) < \infty$, translating
   $\mathcal{S}_{E\text{-}D,\infty}$ by rate $+I(X; Z)$ lands in the no-side-information region
   via auxiliary $U = (Z, V)$.
4. **Non-vacuity witness**: `exists_bool_theorem7_witness`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_13116

universe u

section Theorem7

variable {𝓧 𝓩 : Type u}
  [TopologicalSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧] [PolishSpace 𝓧]
  [TopologicalSpace 𝓩] [MeasurableSpace 𝓩] [BorelSpace 𝓩] [PolishSpace 𝓩]

/-- **Theorem 7 (infinite common randomness, perfect realism)**:
$\overline{\mathcal{A}_{D,\infty,\mathrm{perf}}(p_{X,Z}, d)} =
\overline{\mathcal{S}_{D,\infty}(p_{X,Z}, d)}$. -/
theorem closure_achievableSetDInfPerfect_eq_closure_singleLetterRegionDInf
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) (hui : IsUniformlyIntegrable d pXZ.fst) :
    closure (achievableSetDInfPerfect pXZ d) = closure (singleLetterRegionDInf pXZ d) :=
  le_antisymm
    (closure_achievableSetDInfPerfect_subset_closure_singleLetterRegionDInf pXZ hd)
    (closure_minimal (singleLetterRegionDInf_subset_closure_achievableSetDInfPerfect pXZ hd hui)
      isClosed_closure)

/-- **Theorem 7 (infinite common randomness, near-perfect realism)**:
$\overline{\mathcal{A}_{D,\infty}(p_{X,Z}, d)} =
\overline{\mathcal{S}_{D,\infty}(p_{X,Z}, d)}$. -/
theorem closure_achievableSetDInf_eq_closure_singleLetterRegionDInf
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) (hui : IsUniformlyIntegrable d pXZ.fst) :
    closure (achievableSetDInf pXZ d) = closure (singleLetterRegionDInf pXZ d) := by
  rw [← achievableSetDInfPerfect_eq_achievableSetDInf pXZ d hd hui]
  exact closure_achievableSetDInfPerfect_eq_closure_singleLetterRegionDInf pXZ hd hui

/-- **Theorem 7 (finite common randomness inner bound, perfect realism)**:
$\overline{\mathcal{S}_D(p_{X,Z}, d)} \subseteq
\overline{\mathcal{A}_{D,\mathrm{perf}}(p_{X,Z}, d)}$. -/
theorem closure_singleLetterRegionD_subset_closure_achievableSetDPerfect
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) (hui : IsUniformlyIntegrable d pXZ.fst) :
    closure (singleLetterRegionD pXZ d) ⊆ closure (achievableSetDPerfect pXZ d) :=
  closure_minimal (singleLetterRegionD_subset_closure_achievableSetDPerfect pXZ hd hui)
    isClosed_closure

/-- **Theorem 7 (finite common randomness inner bound, near-perfect realism)**:
$\overline{\mathcal{S}_D(p_{X,Z}, d)} \subseteq \overline{\mathcal{A}_D(p_{X,Z}, d)}$. -/
theorem closure_singleLetterRegionD_subset_closure_achievableSetD
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) (hui : IsUniformlyIntegrable d pXZ.fst) :
    closure (singleLetterRegionD pXZ d) ⊆ closure (achievableSetD pXZ d) := by
  rw [← achievableSetDPerfect_eq_achievableSetD pXZ d hd hui]
  exact closure_singleLetterRegionD_subset_closure_achievableSetDPerfect pXZ hd hui

end Theorem7

section Corollary8

/-- Single-letter region $\mathcal{S}_{E\text{-}D}$ (`corollary:E_D_rates_region`) for finite
common randomness with side information at both encoder and decoder. -/
def singleLetterRegionED {𝓧 𝓩 : Type u} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    [StandardBorelSpace 𝓧] [StandardBorelSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) (d : 𝓧 → 𝓧 → ℝ) : Set (ℝ × ℝ × ℝ) :=
  {r | 0 ≤ r.1 ∧ 0 ≤ r.2.1 ∧ 0 ≤ r.2.2 ∧ ∃ (𝒱 : Type u) (_ : TopologicalSpace 𝒱)
    (_ : MeasurableSpace 𝒱) (_ : BorelSpace 𝒱) (_ : PolishSpace 𝒱)
    (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) (hp : InSingleLetterDomainED pXZ 𝒱 p),
    have : IsProbabilityMeasure p := hp.isProbabilityMeasure
    have : Nonempty 𝓧 := ⟨(nonempty_of_isProbabilityMeasure p).some.1⟩
    have : Nonempty 𝒱 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.2.1⟩
    condMutualInfoRV slX slV slZ p ≤ ENNReal.ofReal (r.1 * Real.log 2) ∧
      mutualInfoRV slY slV p ≤
        ENNReal.ofReal ((r.1 + r.2.1) * Real.log 2) + mutualInfoRV slZ slV p ∧
      ∫⁻ q, ENNReal.ofReal (d (slX q) (slY q)) ∂p ≤ ENNReal.ofReal r.2.2}

theorem mem_singleLetterRegionED_iff {𝓧 𝓩 : Type u} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    [StandardBorelSpace 𝓧] [StandardBorelSpace 𝓩]
    {pXZ : Measure (𝓧 × 𝓩)} {d : 𝓧 → 𝓧 → ℝ} {r : ℝ × ℝ × ℝ} :
    r ∈ singleLetterRegionED pXZ d ↔ 0 ≤ r.1 ∧ 0 ≤ r.2.1 ∧ 0 ≤ r.2.2 ∧
      ∃ (𝒱 : Type u) (_ : TopologicalSpace 𝒱) (_ : MeasurableSpace 𝒱)
        (_ : BorelSpace 𝒱) (_ : PolishSpace 𝒱)
        (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) (hp : InSingleLetterDomainED pXZ 𝒱 p),
        have : IsProbabilityMeasure p := hp.isProbabilityMeasure
        have : Nonempty 𝓧 := ⟨(nonempty_of_isProbabilityMeasure p).some.1⟩
        have : Nonempty 𝒱 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.2.1⟩
        condMutualInfoRV slX slV slZ p ≤ ENNReal.ofReal (r.1 * Real.log 2) ∧
          mutualInfoRV slY slV p ≤
            ENNReal.ofReal ((r.1 + r.2.1) * Real.log 2) + mutualInfoRV slZ slV p ∧
          ∫⁻ q, ENNReal.ofReal (d (slX q) (slY q)) ∂p ≤ ENNReal.ofReal r.2.2 :=
  Iff.rfl

theorem singleLetterRegionED_subset_EDInf {𝓧 𝓩 : Type u} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    [StandardBorelSpace 𝓧] [StandardBorelSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) (d : 𝓧 → 𝓧 → ℝ) :
    singleLetterRegionED pXZ d ⊆
      (fun r : ℝ × ℝ × ℝ ↦ (r.1, r.2.2)) ⁻¹' singleLetterRegionEDInf pXZ d := by
  rintro ⟨R, Rc, Δ⟩ ⟨hR, _, hΔ, 𝒱, htop, hmeas, hborel, hpolish, p, hp, hI, _, hD⟩
  rw [Set.mem_preimage, mem_singleLetterRegionEDInf_iff]
  exact ⟨hR, hΔ, 𝒱, htop, hmeas, hborel, hpolish, p, hp, hI, hD⟩

section EdReductionHelpers

private def edToDSource {𝓧 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) : Measure ((𝓧 × 𝓩) × 𝓩) :=
  pXZ.map fun xz ↦ (xz, xz.2)

private def edToDDist {𝓧 𝓩 : Type*} (d : 𝓧 → 𝓧 → ℝ) (a b : 𝓧 × 𝓩) : ℝ :=
  d a.1 b.1

private lemma isProbabilityMeasure_edToDSource {𝓧 𝓩 : Type*} [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓩] (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ] :
    IsProbabilityMeasure (edToDSource pXZ) := by
  have hm : Measurable fun xz : 𝓧 × 𝓩 ↦ (xz, xz.2) := measurable_id.prodMk measurable_snd
  exact ⟨by rw [edToDSource, Measure.map_apply hm .univ, preimage_univ, measure_univ]⟩

private lemma edToDSource_fst {𝓧 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) : (edToDSource pXZ).fst = pXZ := by
  have hm : Measurable fun xz : 𝓧 × 𝓩 ↦ (xz, xz.2) := measurable_id.prodMk measurable_snd
  rw [edToDSource, Measure.fst, Measure.map_map measurable_fst hm]
  exact Measure.map_id

private lemma isDistortionMeasure_edToDDist {𝓧 𝓩 : Type*} [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓩] {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) :
    IsDistortionMeasure (edToDDist (𝓧 := 𝓧) (𝓩 := 𝓩) d) :=
  (isDistortionMeasure_iff _).mpr
    ⟨fun a b ↦ hd.nonneg a.1 b.1,
      hd.measurable.comp (measurable_fst.fst.prodMk measurable_snd.fst)⟩

private lemma isUniformlyIntegrable_edToDDist {𝓧 𝓩 : Type u} [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓩] {pXZ : Measure (𝓧 × 𝓩)} {d : 𝓧 → 𝓧 → ℝ}
    (hd : IsDistortionMeasure d) (hui : IsUniformlyIntegrable d pXZ.fst) :
    IsUniformlyIntegrable (edToDDist (𝓧 := 𝓧) (𝓩 := 𝓩) d) (edToDSource pXZ).fst := by
  rw [edToDSource_fst, isUniformlyIntegrable_iff]
  intro ε hε
  obtain ⟨τ, hτ, hbound⟩ := IsUniformlyIntegrable.setLIntegral_le hui hd.measurable hε
  refine ⟨τ, hτ, fun Ω _ P _ X Y hX hY hPX hPY B hB hPB ↦ ?_⟩
  have hX1 : P.map (Prod.fst ∘ X) = pXZ.fst := by
    rw [← Measure.map_map measurable_fst hX, hPX]; rfl
  have hY1 : P.map (Prod.fst ∘ Y) = pXZ.fst := by
    rw [← Measure.map_map measurable_fst hY, hPY]; rfl
  exact hbound P (measurable_fst.comp hX).aemeasurable (measurable_fst.comp hY).aemeasurable
    hX1 hY1 hB hPB

private lemma map_prodMap_compProd_comap' {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) [SFinite μ] (κ : Kernel β γ) [IsSFiniteKernel κ]
    {φ : α → β} (hφ : Measurable φ) :
    (μ ⊗ₘ (κ.comap φ hφ)).map (Prod.map φ id) = (μ.map φ) ⊗ₘ κ := by
  ext s hs
  rw [Measure.map_apply (hφ.prodMap measurable_id) hs, Measure.compProd_apply hs,
    Measure.compProd_apply ((hφ.prodMap measurable_id) hs),
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hφ]
  exact lintegral_congr fun a ↦ by rw [Kernel.comap_apply]; rfl

private lemma srcProdLaw_edToDSource {𝓧 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ] (n : ℕ) :
    srcProdLaw (edToDSource pXZ) n =
      (srcProdLaw pXZ n).map
        (fun p : (Fin n → 𝓧) × (Fin n → 𝓩) ↦ (fun i ↦ (p.1 i, p.2 i), p.2)) := by
  have hm_f : Measurable (fun xz : 𝓧 × 𝓩 ↦ (xz, xz.2)) := measurable_id.prodMk measurable_snd
  have hpi : (Measure.pi fun _ : Fin n ↦ edToDSource pXZ) =
      (Measure.pi fun _ : Fin n ↦ pXZ).map (fun w i ↦ (w i, (w i).2)) :=
    (Measure.pi_map_pi (fun _ ↦ hm_f.aemeasurable)).symm
  rw [srcProdLaw_def, srcProdLaw_def, hpi, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private lemma codeJointLaw_edToD_stage {𝓧 𝓩 𝓙 M : Type*}
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝓙] [MeasurableSpace M]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    (pJ : Measure 𝓙) [IsProbabilityMeasure pJ] (n : ℕ)
    (enc' : Kernel ((Fin n → 𝓧 × 𝓩) × 𝓙) M) [IsMarkovKernel enc']
    (dec' : Kernel ((Fin n → 𝓩) × 𝓙 × M) (Fin n → 𝓧 × 𝓩)) [IsMarkovKernel dec'] :
    let enc : Kernel ((Fin n → 𝓧) × (Fin n → 𝓩) × 𝓙) M :=
      enc'.comap (fun p ↦ (fun i ↦ (p.1 i, p.2.1 i), p.2.2))
        ((measurable_pi_iff.mpr fun i ↦
          ((measurable_pi_apply i).comp measurable_fst).prodMk
            ((measurable_pi_apply i).comp measurable_snd.fst)).prodMk measurable_snd.snd)
    let g₀ : (Fin n → 𝓧) × (Fin n → 𝓩) → (Fin n → 𝓧 × 𝓩) × (Fin n → 𝓩) :=
      fun p ↦ (fun i ↦ (p.1 i, p.2 i), p.2)
    let φ₀ : ((Fin n → 𝓧) × (Fin n → 𝓩)) × 𝓙 → ((Fin n → 𝓧 × 𝓩) × (Fin n → 𝓩)) × 𝓙 :=
      Prod.map g₀ id
    let enc_c : Kernel (((Fin n → 𝓧) × (Fin n → 𝓩)) × 𝓙) M :=
      enc.comap (fun p ↦ (p.1.1, p.1.2, p.2))
        (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    let dec_c : Kernel ((((Fin n → 𝓧) × (Fin n → 𝓩)) × 𝓙) × M) (Fin n → 𝓧 × 𝓩) :=
      dec'.comap (fun q ↦ (q.1.1.2, q.1.2, q.2))
        (measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk measurable_snd))
    codeJointLaw (edToDSource pXZ) pJ n
        (enc'.comap (fun p ↦ (p.1, p.2.2)) (measurable_fst.prodMk measurable_snd.snd)) dec' =
      ((((srcProdLaw pXZ n).prod pJ) ⊗ₘ enc_c) ⊗ₘ dec_c).map
        (Prod.map (Prod.map φ₀ id) id) := by
  intro enc g₀ φ₀ enc_c dec_c
  have : IsProbabilityMeasure (srcProdLaw pXZ n) := isProbabilityMeasure_srcProdLaw pXZ n
  have hg₀ : Measurable g₀ :=
    (measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)).prodMk measurable_snd
  have hφ₀ : Measurable φ₀ := hg₀.prodMap measurable_id
  have hsrc : (srcProdLaw (edToDSource pXZ) n).prod pJ = ((srcProdLaw pXZ n).prod pJ).map φ₀ := by
    rw [srcProdLaw_edToDSource pXZ n]
    change ((srcProdLaw pXZ n).map g₀).prod pJ = ((srcProdLaw pXZ n).prod pJ).map (Prod.map g₀ id)
    conv_lhs => rw [← Measure.map_id (μ := pJ)]
    exact Measure.map_prod_map (srcProdLaw pXZ n) pJ hg₀ measurable_id
  let enc'_c : Kernel (((Fin n → 𝓧 × 𝓩) × (Fin n → 𝓩)) × 𝓙) M :=
    (enc'.comap (fun p ↦ (p.1, p.2.2)) (measurable_fst.prodMk measurable_snd.snd)).comap
      (fun p ↦ (p.1.1, p.1.2, p.2))
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have henc_eq : enc_c = enc'_c.comap φ₀ hφ₀ := by
    ext x s hs
    rw [Kernel.comap_apply, Kernel.comap_apply, Kernel.comap_apply, Kernel.comap_apply,
      Kernel.comap_apply]
    rfl
  let dec'_c : Kernel ((((Fin n → 𝓧 × 𝓩) × (Fin n → 𝓩)) × 𝓙) × M) (Fin n → 𝓧 × 𝓩) :=
    dec'.comap (fun q ↦ (q.1.1.2, q.1.2, q.2))
      (measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hdec_eq : dec_c = dec'_c.comap (Prod.map φ₀ id) (hφ₀.prodMap measurable_id) := by
    ext q s hs
    rw [Kernel.comap_apply, Kernel.comap_apply, Kernel.comap_apply]
    rfl
  have hstage1 : ((srcProdLaw (edToDSource pXZ) n).prod pJ) ⊗ₘ enc'_c =
      (((srcProdLaw pXZ n).prod pJ) ⊗ₘ enc_c).map (Prod.map φ₀ id) := by
    rw [hsrc, henc_eq, map_prodMap_compProd_comap']
  rw [codeJointLaw_def]
  change (((srcProdLaw (edToDSource pXZ) n).prod pJ) ⊗ₘ enc'_c) ⊗ₘ dec'_c = _
  rw [hstage1, hdec_eq, map_prodMap_compProd_comap']

private lemma codeJointLaw_d_to_ed {𝓧 𝓩 𝓙 M : Type*}
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝓙] [MeasurableSpace M]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    (pJ : Measure 𝓙) [IsProbabilityMeasure pJ] (n : ℕ)
    (enc' : Kernel ((Fin n → 𝓧 × 𝓩) × 𝓙) M) [IsMarkovKernel enc']
    (dec' : Kernel ((Fin n → 𝓩) × 𝓙 × M) (Fin n → 𝓧 × 𝓩)) [IsMarkovKernel dec'] :
    let enc : Kernel ((Fin n → 𝓧) × (Fin n → 𝓩) × 𝓙) M :=
      enc'.comap (fun p ↦ (fun i ↦ (p.1 i, p.2.1 i), p.2.2))
        ((measurable_pi_iff.mpr fun i ↦
          ((measurable_pi_apply i).comp measurable_fst).prodMk
            ((measurable_pi_apply i).comp measurable_snd.fst)).prodMk measurable_snd.snd)
    let dec : Kernel ((Fin n → 𝓩) × 𝓙 × M) (Fin n → 𝓧) :=
      dec'.map (fun yz i ↦ (yz i).1)
    let Ψ : CodeSample (𝓧 × 𝓩) 𝓩 𝓙 n M → CodeSample 𝓧 𝓩 𝓙 n M :=
      fun ω ↦ ((((fun i ↦ (codeX ω i).1, codeZ ω), codeJ ω), codeM ω),
        fun i ↦ (codeY ω i).1)
    (codeJointLaw (edToDSource pXZ) pJ n
      (enc'.comap (fun p ↦ (p.1, p.2.2)) (measurable_fst.prodMk measurable_snd.snd))
      dec').map Ψ =
      codeJointLaw pXZ pJ n enc dec := by
  intro enc dec Ψ
  have : IsProbabilityMeasure (srcProdLaw pXZ n) := isProbabilityMeasure_srcProdLaw pXZ n
  let g₀ : (Fin n → 𝓧) × (Fin n → 𝓩) → (Fin n → 𝓧 × 𝓩) × (Fin n → 𝓩) :=
    fun p ↦ (fun i ↦ (p.1 i, p.2 i), p.2)
  have hg₀ : Measurable g₀ :=
    (measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)).prodMk measurable_snd
  let φ₀ : ((Fin n → 𝓧) × (Fin n → 𝓩)) × 𝓙 → ((Fin n → 𝓧 × 𝓩) × (Fin n → 𝓩)) × 𝓙 :=
    Prod.map g₀ id
  have hφ₀ : Measurable φ₀ := hg₀.prodMap measurable_id
  let enc_c : Kernel (((Fin n → 𝓧) × (Fin n → 𝓩)) × 𝓙) M :=
    enc.comap (fun p ↦ (p.1.1, p.1.2, p.2))
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  let dec_c : Kernel ((((Fin n → 𝓧) × (Fin n → 𝓩)) × 𝓙) × M) (Fin n → 𝓧 × 𝓩) :=
    dec'.comap (fun q ↦ (q.1.1.2, q.1.2, q.2))
      (measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hstage := codeJointLaw_edToD_stage pXZ pJ n enc' dec'
  have hfY : Measurable (fun yz : Fin n → 𝓧 × 𝓩 ↦ fun i ↦ (yz i).1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have hcomp_Ψ : Ψ ∘ Prod.map (Prod.map φ₀ id) id = Prod.map id (fun yz i ↦ (yz i).1) := by
    ext ⟨⟨⟨⟨x, z⟩, j⟩, m⟩, yz⟩ <;>
      simp only [Function.comp_def, Ψ, Prod.map, id_eq, φ₀, g₀, codeX_apply, codeZ_apply,
        codeJ_apply, codeM_apply, codeY_apply]
  have hm_Ψ : Measurable Ψ := by
    have hm1 : Measurable fun ω : CodeSample (𝓧 × 𝓩) 𝓩 𝓙 n M ↦
        fun i ↦ (codeX ω i).1 :=
      measurable_pi_iff.mpr fun i ↦
        measurable_fst.comp ((measurable_pi_apply i).comp measurable_codeX)
    have hm2 : Measurable fun ω : CodeSample (𝓧 × 𝓩) 𝓩 𝓙 n M ↦
        fun i ↦ (codeY ω i).1 :=
      measurable_pi_iff.mpr fun i ↦
        measurable_fst.comp ((measurable_pi_apply i).comp measurable_codeY)
    exact (((hm1.prodMk measurable_codeZ).prodMk measurable_codeJ).prodMk measurable_codeM).prodMk
      hm2
  have hdec_map : dec_c.map (fun yz i ↦ (yz i).1) =
      dec.comap (fun q ↦ (q.1.1.2, q.1.2, q.2))
        (measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk measurable_snd)) := by
    ext q s hs
    rw [Kernel.map_apply _ hfY, Kernel.comap_apply, Kernel.comap_apply, Kernel.map_apply _ hfY]
  rw [hstage, Measure.map_map hm_Ψ ((hφ₀.prodMap measurable_id).prodMap measurable_id),
    hcomp_Ψ, ← Measure.compProd_map hfY, hdec_map, codeJointLaw_def]

private lemma achievableSetDInfPerfect_edToD_subset_EDInfPerfect {𝓧 𝓩 : Type u}
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ] (d : 𝓧 → 𝓧 → ℝ)
    (hd : IsDistortionMeasure d) :
    achievableSetDInfPerfect (edToDSource pXZ) (edToDDist d) ⊆
      achievableSetEDInfPerfect pXZ d := by
  rintro ⟨R, Δ⟩ hr
  rw [mem_achievableSetDInfPerfect_iff, isDInfAchievablePerfect_iff] at hr
  rcases hr with ⟨hR, hΔ, c', hdist, N, hperf⟩
  let fY : ∀ n, (Fin n → 𝓧 × 𝓩) → (Fin n → 𝓧) := fun n yz i ↦ (yz i).1
  have hfY : ∀ n, Measurable (fY n) := fun n ↦
    measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  let c : ∀ n : ℕ, EDCodeInf 𝓧 𝓩 n R := fun n ↦
    { 𝓙 := (c' n).𝓙
      pJ := (c' n).pJ
      enc := (c' n).enc.comap (fun p ↦ (fun i ↦ (p.1 i, p.2.1 i), p.2.2))
        ((measurable_pi_iff.mpr fun i ↦
          ((measurable_pi_apply i).comp measurable_fst).prodMk
            ((measurable_pi_apply i).comp measurable_snd.fst)).prodMk measurable_snd.snd)
      dec := (c' n).dec.map (fY n)
      isMarkov_enc := inferInstance
      isMarkov_dec := Kernel.IsMarkovKernel.map (c' n).dec (hfY n) }
  rw [mem_achievableSetEDInfPerfect_iff, isEDInfAchievablePerfect_iff]
  let Ψn : ∀ n, CodeSample (𝓧 × 𝓩) 𝓩 (c' n).𝓙 n (Fin (msgCard n R)) →
      CodeSample 𝓧 𝓩 (c n).𝓙 n (Fin (msgCard n R)) :=
    fun _ ω ↦ ((((fun i ↦ (codeX ω i).1, codeZ ω), codeJ ω), codeM ω), fun i ↦ (codeY ω i).1)
  have hm_Ψ : ∀ n, Measurable (Ψn n) := fun n ↦ by
    have hm1 : Measurable fun ω : CodeSample (𝓧 × 𝓩) 𝓩 (c' n).𝓙 n (Fin (msgCard n R)) ↦
        fun i ↦ (codeX ω i).1 :=
      measurable_pi_iff.mpr fun i ↦
        measurable_fst.comp ((measurable_pi_apply i).comp measurable_codeX)
    have hm2 : Measurable fun ω : CodeSample (𝓧 × 𝓩) 𝓩 (c' n).𝓙 n (Fin (msgCard n R)) ↦
        fun i ↦ (codeY ω i).1 :=
      measurable_pi_iff.mpr fun i ↦
        measurable_fst.comp ((measurable_pi_apply i).comp measurable_codeY)
    exact (((hm1.prodMk measurable_codeZ).prodMk measurable_codeJ).prodMk measurable_codeM).prodMk
      hm2
  refine ⟨hR, hΔ, c, ?_, N, fun n hn ↦ ?_⟩
  · have hlaw : ∀ n, ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω))
        ∂(edCodeInfLaw pXZ (c n)) =
        ∫⁻ ω, ENNReal.ofReal (seqDistortion (edToDDist d) n (codeX ω) (codeY ω))
          ∂(dCodeInfLaw (edToDSource pXZ) (c' n)) := by
      intro n
      have hmap_law := codeJointLaw_d_to_ed pXZ (c' n).pJ n (c' n).enc (c' n).dec
      have hl : edCodeInfLaw pXZ (c n) = (dCodeInfLaw (edToDSource pXZ) (c' n)).map (Ψn n) := by
        rw [edCodeInfLaw_def, dCodeInfLaw_eq_codeJointLaw]; exact hmap_law.symm
      have hm_d : Measurable fun ω : CodeSample 𝓧 𝓩 (c' n).𝓙 n (Fin (msgCard n R)) ↦
          ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω)) :=
        ENNReal.measurable_ofReal.comp
          ((measurable_seqDistortion hd n).comp (measurable_codeX.prodMk measurable_codeY))
      rw [hl, lintegral_map hm_d (hm_Ψ n)]
      refine lintegral_congr fun ω ↦ ?_
      simp only [Ψn, seqDistortion_apply, edToDDist, codeX_apply, codeY_apply]
    simpa only [hlaw] using hdist
  · have hmap_law := codeJointLaw_d_to_ed pXZ (c' n).pJ n (c' n).enc (c' n).dec
    have hl : edCodeInfLaw pXZ (c n) = (dCodeInfLaw (edToDSource pXZ) (c' n)).map (Ψn n) := by
      rw [edCodeInfLaw_def, dCodeInfLaw_eq_codeJointLaw]; exact hmap_law.symm
    have hY_eq : (edCodeInfLaw pXZ (c n)).map codeY =
        ((dCodeInfLaw (edToDSource pXZ) (c' n)).map codeY).map (fY n) := by
      rw [hl, Measure.map_map measurable_codeY (hm_Ψ n), Measure.map_map (hfY n) measurable_codeY]
      refine Measure.map_congr (.of_forall fun ω ↦ ?_)
      simp only [Function.comp_def, Ψn, codeY_apply, fY]
    rw [hY_eq, hperf n hn, edToDSource_fst, Measure.pi_map_pi (fun _ ↦ measurable_fst.aemeasurable)]
    rfl

private lemma achievableSetDPerfect_edToD_subset_EDPerfect {𝓧 𝓩 : Type u}
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ] (d : 𝓧 → 𝓧 → ℝ)
    (hd : IsDistortionMeasure d) :
    achievableSetDPerfect (edToDSource pXZ) (edToDDist d) ⊆
      achievableSetEDPerfect pXZ d := by
  rintro ⟨R, Rc, Δ⟩ hr
  rw [mem_achievableSetDPerfect_iff, isDAchievablePerfect_iff] at hr
  rcases hr with ⟨hR, hRc, hΔ, c', hdist, N, hperf⟩
  let fY : ∀ n, (Fin n → 𝓧 × 𝓩) → (Fin n → 𝓧) := fun n yz i ↦ (yz i).1
  have hfY : ∀ n, Measurable (fY n) := fun n ↦
    measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  let c : ∀ n : ℕ, EDCode 𝓧 𝓩 n R Rc := fun n ↦
    { enc := (c' n).enc.comap (fun p ↦ (fun i ↦ (p.1 i, p.2.1 i), p.2.2))
        ((measurable_pi_iff.mpr fun i ↦
          ((measurable_pi_apply i).comp measurable_fst).prodMk
            ((measurable_pi_apply i).comp measurable_snd.fst)).prodMk measurable_snd.snd)
      dec := (c' n).dec.map (fY n)
      isMarkov_enc := inferInstance
      isMarkov_dec := Kernel.IsMarkovKernel.map (c' n).dec (hfY n) }
  let Ψn : ∀ n, CodeSample (𝓧 × 𝓩) 𝓩 (Fin (msgCard n Rc)) n (Fin (msgCard n R)) →
      CodeSample 𝓧 𝓩 (Fin (msgCard n Rc)) n (Fin (msgCard n R)) :=
    fun _ ω ↦ ((((fun i ↦ (codeX ω i).1, codeZ ω), codeJ ω), codeM ω), fun i ↦ (codeY ω i).1)
  have hm_Ψ : ∀ n, Measurable (Ψn n) := fun n ↦ by
    have hm1 : Measurable fun ω :
        CodeSample (𝓧 × 𝓩) 𝓩 (Fin (msgCard n Rc)) n (Fin (msgCard n R)) ↦
        fun i ↦ (codeX ω i).1 :=
      measurable_pi_iff.mpr fun i ↦
        measurable_fst.comp ((measurable_pi_apply i).comp measurable_codeX)
    have hm2 : Measurable fun ω :
        CodeSample (𝓧 × 𝓩) 𝓩 (Fin (msgCard n Rc)) n (Fin (msgCard n R)) ↦
        fun i ↦ (codeY ω i).1 :=
      measurable_pi_iff.mpr fun i ↦
        measurable_fst.comp ((measurable_pi_apply i).comp measurable_codeY)
    exact (((hm1.prodMk measurable_codeZ).prodMk measurable_codeJ).prodMk measurable_codeM).prodMk
      hm2
  rw [mem_achievableSetEDPerfect_iff, isEDAchievablePerfect_iff]
  refine ⟨hR, hRc, hΔ, c, ?_, N, fun n hn ↦ ?_⟩
  · have hlaw : ∀ n, ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω))
        ∂(edCodeLaw pXZ (c n)) =
        ∫⁻ ω, ENNReal.ofReal (seqDistortion (edToDDist d) n (codeX ω) (codeY ω))
          ∂(dCodeLaw (edToDSource pXZ) (c' n)) := by
      intro n
      have := neZero_msgCard n hRc
      have hmap_law := codeJointLaw_d_to_ed pXZ (uniformFinMeasure (msgCard n Rc)) n
        (c' n).enc (c' n).dec
      have hl : edCodeLaw pXZ (c n) = (dCodeLaw (edToDSource pXZ) (c' n)).map (Ψn n) := by
        rw [edCodeLaw_def, dCodeLaw_def, edCodeLaw_def]; exact hmap_law.symm
      have hm_d : Measurable fun ω : CodeSample 𝓧 𝓩 (Fin (msgCard n Rc)) n (Fin (msgCard n R)) ↦
          ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω)) :=
        ENNReal.measurable_ofReal.comp
          ((measurable_seqDistortion hd n).comp (measurable_codeX.prodMk measurable_codeY))
      rw [hl, lintegral_map hm_d (hm_Ψ n)]
      refine lintegral_congr fun ω ↦ ?_
      simp only [Ψn, seqDistortion_apply, edToDDist, codeX_apply, codeY_apply]
    simpa only [hlaw] using hdist
  · have := neZero_msgCard n hRc
    have hmap_law := codeJointLaw_d_to_ed pXZ (uniformFinMeasure (msgCard n Rc)) n
      (c' n).enc (c' n).dec
    have hl : edCodeLaw pXZ (c n) = (dCodeLaw (edToDSource pXZ) (c' n)).map (Ψn n) := by
      rw [edCodeLaw_def, dCodeLaw_def, edCodeLaw_def]; exact hmap_law.symm
    have hY_eq : (edCodeLaw pXZ (c n)).map codeY =
        ((dCodeLaw (edToDSource pXZ) (c' n)).map codeY).map (fY n) := by
      rw [hl, Measure.map_map measurable_codeY (hm_Ψ n), Measure.map_map (hfY n) measurable_codeY]
      refine Measure.map_congr (.of_forall fun ω ↦ ?_)
      simp only [Function.comp_def, Ψn, codeY_apply, fY]
    rw [hY_eq, hperf n hn, edToDSource_fst, Measure.pi_map_pi (fun _ ↦ measurable_fst.aemeasurable)]
    rfl

private def piCondKernel {𝓧 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (κ : Kernel 𝓧 𝓩) : ∀ n : ℕ, Kernel (Fin n → 𝓧) (Fin n → 𝓧 × 𝓩)
  | 0 => Kernel.const (Fin 0 → 𝓧) (Measure.dirac Fin.elim0)
  | n + 1 =>
    let eX := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ 𝓧) 0
    let eXZ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ 𝓧 × 𝓩) 0
    (((Kernel.id ×ₖ κ) ∥ₖ piCondKernel κ n).comap eX eX.measurable).map eXZ.symm

private lemma isMarkovKernel_piCondKernel {𝓧 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (κ : Kernel 𝓧 𝓩) [IsMarkovKernel κ] :
    ∀ n : ℕ, IsMarkovKernel (piCondKernel κ n)
  | 0 => by dsimp [piCondKernel]; infer_instance
  | n + 1 => by
    have : IsMarkovKernel (piCondKernel κ n) := isMarkovKernel_piCondKernel κ n
    dsimp [piCondKernel]
    exact Kernel.IsMarkovKernel.map _
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ 𝓧 × 𝓩) 0).symm.measurable

private lemma piCondKernel_map_fst {𝓧 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (κ : Kernel 𝓧 𝓩) [IsMarkovKernel κ] :
    ∀ n : ℕ, (piCondKernel κ n).map (fun yz i ↦ (yz i).1) = Kernel.id
  | 0 => by
    have hm0 : Measurable (fun yz : Fin 0 → 𝓧 × 𝓩 ↦ fun i ↦ (yz i).1) :=
      measurable_pi_iff.mpr fun i ↦ Fin.elim0 i
    ext x s hs
    rw [Kernel.map_apply _ hm0, piCondKernel, Kernel.const_apply, Kernel.id_apply,
      Measure.map_apply hm0 hs, Measure.dirac_apply' _ (hm0 hs), Measure.dirac_apply' _ hs]
    have h_eq : (fun i : Fin 0 ↦ (Fin.elim0 i : 𝓧 × 𝓩).1) = x := Subsingleton.elim _ _
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem (by rw [Set.mem_preimage]; exact h_eq ▸ hx),
        Set.indicator_of_mem hx]
      rfl
    · rw [Set.indicator_of_notMem (by rw [Set.mem_preimage]; exact h_eq ▸ hx),
        Set.indicator_of_notMem hx]
  | n + 1 => by
    have ih := piCondKernel_map_fst κ n
    have : IsMarkovKernel (piCondKernel κ n) := isMarkovKernel_piCondKernel κ n
    let eX := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ 𝓧) 0
    let eXZ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ 𝓧 × 𝓩) 0
    let projFst : (Fin (n + 1) → 𝓧 × 𝓩) → (Fin (n + 1) → 𝓧) := fun yz i ↦ (yz i).1
    let projFstN : (Fin n → 𝓧 × 𝓩) → (Fin n → 𝓧) := fun yz i ↦ (yz i).1
    have hproj : Measurable projFst :=
      measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)
    have hprojN : Measurable projFstN :=
      measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)
    have hcomm : projFst ∘ eXZ.symm = eX.symm ∘ Prod.map Prod.fst projFstN := by
      ext ⟨p, q⟩ i
      refine Fin.cases ?_ ?_ i
      · simp [projFst, eXZ, eX]
      · intro j; simp [projFst, projFstN, eXZ, eX]
    ext x s hs
    rw [Kernel.map_apply _ hproj, piCondKernel, Kernel.map_apply _ eXZ.symm.measurable,
      Measure.map_map hproj eXZ.symm.measurable, hcomm,
      ← Measure.map_map eX.symm.measurable (measurable_fst.prodMap hprojN),
      ← Kernel.map_apply _ (measurable_fst.prodMap hprojN)]
    have hpar_map : (((Kernel.id ×ₖ κ) ∥ₖ piCondKernel κ n).comap eX eX.measurable).map
        (Prod.map Prod.fst projFstN) = (Kernel.id ∥ₖ Kernel.id).comap eX eX.measurable := by
      ext y t ht
      rw [Kernel.map_apply _ (measurable_fst.prodMap hprojN), Kernel.comap_apply,
        Kernel.comap_apply, Kernel.parallelComp_apply, Kernel.parallelComp_apply,
        ← Measure.map_prod_map _ _ measurable_fst hprojN, ← Kernel.map_apply _ measurable_fst,
        ← Kernel.map_apply _ hprojN, ih]
      congr 2
      ext a u
      rw [Kernel.map_apply _ measurable_fst, Kernel.prod_apply, Kernel.id_apply,
        Measure.map_fst_prod, measure_univ, one_smul]
    rw [hpar_map, Kernel.comap_apply, Kernel.parallelComp_apply, Kernel.id_apply, Kernel.id_apply,
      Measure.dirac_prod_dirac, Measure.map_apply eX.symm.measurable hs,
      Measure.dirac_apply' _ (eX.symm.measurable hs), Kernel.id_apply, Measure.dirac_apply' _ hs,
      Prod.mk.eta]
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem (by rw [Set.mem_preimage, eX.symm_apply_apply]; exact hx),
        Set.indicator_of_mem hx]
      rfl
    · rw [Set.indicator_of_notMem (by rw [Set.mem_preimage, eX.symm_apply_apply]; exact hx),
        Set.indicator_of_notMem hx]

private lemma prod_comp_parallelComp {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (κ : Kernel α β) [IsMarkovKernel κ] (η : Kernel γ δ) [IsMarkovKernel η]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure γ) [IsProbabilityMeasure ν] :
    (κ ∥ₖ η) ∘ₘ (μ.prod ν) = (κ ∘ₘ μ).prod (η ∘ₘ ν) := by
  have : IsProbabilityMeasure (κ ∘ₘ μ) := inferInstance
  have : IsProbabilityMeasure (η ∘ₘ ν) := inferInstance
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [Measure.prod_prod, Measure.bind_apply (hA.prod hB) (Kernel.measurable _).aemeasurable,
    Measure.bind_apply hA (Kernel.measurable _).aemeasurable,
    Measure.bind_apply hB (Kernel.measurable _).aemeasurable]
  have hpar : (fun x : α × γ ↦ (κ ∥ₖ η) x (A ×ˢ B)) =
      fun x ↦ κ x.1 A * η x.2 B := funext fun x ↦ Kernel.parallelComp_apply_prod A B
  rw [hpar, lintegral_prod_mul (Kernel.measurable_coe κ hA).aemeasurable
    (Kernel.measurable_coe η hB).aemeasurable]

private lemma piCondKernel_comp_pi {𝓧 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (κ : Kernel 𝓧 𝓩) [IsMarkovKernel κ] (μ : Measure 𝓧) [IsProbabilityMeasure μ] :
    ∀ n : ℕ, piCondKernel κ n ∘ₘ (Measure.pi fun _ : Fin n ↦ μ) =
      Measure.pi fun _ : Fin n ↦ (μ ⊗ₘ κ)
  | 0 => by
    ext s hs
    rw [piCondKernel, Measure.bind_apply hs (Kernel.measurable _).aemeasurable]
    simp only [Kernel.const_apply, lintegral_const, measure_univ, mul_one]
    by_cases h : (Fin.elim0 : Fin 0 → 𝓧 × 𝓩) ∈ s
    · have : s = Set.univ := Set.eq_univ_of_forall fun f ↦ Subsingleton.elim f Fin.elim0 ▸ h
      simp [this, measure_univ]
    · have : s = ∅ :=
        Set.eq_empty_of_forall_notMem fun f hf ↦ h (Subsingleton.elim f Fin.elim0 ▸ hf)
      simp [this]
  | n + 1 => by
    have ih := piCondKernel_comp_pi κ μ n
    have : IsMarkovKernel (piCondKernel κ n) := isMarkovKernel_piCondKernel κ n
    let eX := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ 𝓧) 0
    let eXZ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ 𝓧 × 𝓩) 0
    have heX_mp : (Measure.pi fun _ : Fin (n + 1) ↦ μ).map eX =
        μ.prod (Measure.pi fun _ : Fin n ↦ μ) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).map_eq
    have heXZ_mp : (Measure.pi fun _ : Fin (n + 1) ↦ (μ ⊗ₘ κ)).map eXZ =
        (μ ⊗ₘ κ).prod (Measure.pi fun _ : Fin n ↦ (μ ⊗ₘ κ)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ (μ ⊗ₘ κ)) 0).map_eq
    have heXZ_symm : (Measure.pi fun _ : Fin (n + 1) ↦ (μ ⊗ₘ κ)) =
        ((μ ⊗ₘ κ).prod (Measure.pi fun _ : Fin n ↦ (μ ⊗ₘ κ))).map eXZ.symm := by
      rw [← heXZ_mp, Measure.map_map eXZ.symm.measurable eXZ.measurable]
      simp [Measure.map_id]
    rw [piCondKernel, ← Measure.map_comp _ _ eXZ.symm.measurable]
    change (((fun x ↦ ((Kernel.id ×ₖ κ) ∥ₖ piCondKernel κ n) (eX x)) ∘ₘ
        (Measure.pi fun _ : Fin (n + 1) ↦ μ)).map eXZ.symm) = _
    rw [← Measure.bind_map eX.measurable.aemeasurable
        (((Kernel.id ×ₖ κ) ∥ₖ piCondKernel κ n).measurable).aemeasurable,
      heX_mp, prod_comp_parallelComp, ← Measure.compProd_eq_comp_prod, ih, ← heXZ_symm]

private lemma achievableSetEDInfPerfect_subset_DInfPerfect_edToD {𝓧 𝓩 : Type u}
    [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ] (d : 𝓧 → 𝓧 → ℝ)
    (hd : IsDistortionMeasure d) :
    achievableSetEDInfPerfect pXZ d ⊆
      achievableSetDInfPerfect (edToDSource pXZ) (edToDDist d) := by
  rintro ⟨R, Δ⟩ hr
  rw [mem_achievableSetEDInfPerfect_iff, isEDInfAchievablePerfect_iff] at hr
  rcases hr with ⟨hR, hΔ, c, hdist, N, hperf⟩
  have : Nonempty 𝓧 := ⟨(nonempty_of_isProbabilityMeasure pXZ).some.1⟩
  have : Nonempty 𝓩 := ⟨(nonempty_of_isProbabilityMeasure pXZ).some.2⟩
  let κZX : Kernel 𝓧 𝓩 := condDistrib Prod.snd Prod.fst pXZ
  have hκZX_eq : pXZ.fst ⊗ₘ κZX = pXZ := by
    simpa [Measure.fst, Measure.map_id] using
      compProd_map_condDistrib (μ := pXZ) measurable_fst.aemeasurable measurable_snd.aemeasurable
  let c' : ∀ n : ℕ, DCodeInf (𝓧 × 𝓩) 𝓩 n R := fun n ↦
    { 𝓙 := (c n).𝓙
      pJ := (c n).pJ
      enc := (c n).enc.comap
        (fun p ↦ (fun i ↦ (p.1 i).1, fun i ↦ (p.1 i).2, p.2))
        ((measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i |>.comp
          measurable_fst)).prodMk
          ((measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i |>.comp
            measurable_fst)).prodMk measurable_snd))
      dec := piCondKernel κZX n ∘ₖ (c n).dec
      isMarkov_enc := inferInstance
      isMarkov_dec := by
        have := isMarkovKernel_piCondKernel κZX n
        infer_instance }
  let Ψn : ∀ n, CodeSample (𝓧 × 𝓩) 𝓩 (c' n).𝓙 n (Fin (msgCard n R)) →
      CodeSample 𝓧 𝓩 (c n).𝓙 n (Fin (msgCard n R)) :=
    fun _ ω ↦ ((((fun i ↦ (codeX ω i).1, codeZ ω), codeJ ω), codeM ω), fun i ↦ (codeY ω i).1)
  have hm_Ψ : ∀ n, Measurable (Ψn n) := fun n ↦ by
    have hm1 : Measurable fun ω : CodeSample (𝓧 × 𝓩) 𝓩 (c' n).𝓙 n (Fin (msgCard n R)) ↦
        fun i ↦ (codeX ω i).1 :=
      measurable_pi_iff.mpr fun i ↦
        measurable_fst.comp ((measurable_pi_apply i).comp measurable_codeX)
    have hm2 : Measurable fun ω : CodeSample (𝓧 × 𝓩) 𝓩 (c' n).𝓙 n (Fin (msgCard n R)) ↦
        fun i ↦ (codeY ω i).1 :=
      measurable_pi_iff.mpr fun i ↦
        measurable_fst.comp ((measurable_pi_apply i).comp measurable_codeY)
    exact (((hm1.prodMk measurable_codeZ).prodMk measurable_codeJ).prodMk measurable_codeM).prodMk
      hm2
  rw [mem_achievableSetDInfPerfect_iff, isDInfAchievablePerfect_iff]
  refine ⟨hR, hΔ, c', ?_, N, fun n hn ↦ ?_⟩
  · have hlaw : ∀ n, ∫⁻ ω, ENNReal.ofReal (seqDistortion (edToDDist d) n (codeX ω) (codeY ω))
        ∂(dCodeInfLaw (edToDSource pXZ) (c' n)) =
        ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω))
          ∂(edCodeInfLaw pXZ (c n)) := by
      intro n
      have : IsMarkovKernel (c' n).dec := (c' n).isMarkov_dec
      have hmap_law := codeJointLaw_d_to_ed pXZ (c n).pJ n (c' n).enc (c' n).dec
      have hl : edCodeInfLaw pXZ (c n) = (dCodeInfLaw (edToDSource pXZ) (c' n)).map (Ψn n) := by
        have henc_id : ((c' n).enc.comap
            (fun p : (Fin n → 𝓧) × (Fin n → 𝓩) × (c n).𝓙 ↦
              (fun i ↦ (p.1 i, p.2.1 i), p.2.2))
            ((measurable_pi_iff.mpr fun i ↦
              ((measurable_pi_apply i).comp measurable_fst).prodMk
                ((measurable_pi_apply i).comp measurable_snd.fst)).prodMk measurable_snd.snd)) =
            (c n).enc := by
          ext p s hs; rw [Kernel.comap_apply]; rfl
        have hdec_id : (c' n).dec.map (fun yz i ↦ (yz i).1) = (c n).dec := by
          change (piCondKernel κZX n ∘ₖ (c n).dec).map (fun yz i ↦ (yz i).1) = (c n).dec
          rw [Kernel.map_comp, piCondKernel_map_fst κZX n, Kernel.id_comp]
        rw [edCodeInfLaw_def, dCodeInfLaw_eq_codeJointLaw]
        change codeJointLaw pXZ (c n).pJ n (c n).enc (c n).dec = _
        rw [← henc_id, ← hdec_id]
        exact hmap_law.symm
      have hm_d0 : Measurable fun ω : CodeSample 𝓧 𝓩 (c n).𝓙 n (Fin (msgCard n R)) ↦
          ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω)) :=
        ENNReal.measurable_ofReal.comp
          ((measurable_seqDistortion hd n).comp (measurable_codeX.prodMk measurable_codeY))
      rw [hl, lintegral_map hm_d0 (hm_Ψ n)]
      refine lintegral_congr fun ω ↦ ?_
      simp only [Ψn, seqDistortion_apply, edToDDist, codeX_apply, codeY_apply]
    simpa only [hlaw] using hdist
  · have : IsMarkovKernel (piCondKernel κZX n) := isMarkovKernel_piCondKernel κZX n
    have : IsMarkovKernel (c' n).dec := (c' n).isMarkov_dec
    have : IsProbabilityMeasure (srcProdLaw pXZ n) := isProbabilityMeasure_srcProdLaw pXZ n
    have hstage := codeJointLaw_edToD_stage pXZ (c n).pJ n (c' n).enc (c' n).dec
    have hY_d : (dCodeInfLaw (edToDSource pXZ) (c' n)).map codeY =
        piCondKernel κZX n ∘ₘ ((edCodeInfLaw pXZ (c n)).map codeY) := by
      let enc_w : Kernel ((Fin n → 𝓧) × (Fin n → 𝓩) × (c n).𝓙) (Fin (msgCard n R)) :=
        (c' n).enc.comap (fun p ↦ (fun i ↦ (p.1 i, p.2.1 i), p.2.2))
          ((measurable_pi_iff.mpr fun i ↦
            ((measurable_pi_apply i).comp measurable_fst).prodMk
              ((measurable_pi_apply i).comp measurable_snd.fst)).prodMk measurable_snd.snd)
      have henc_w : enc_w = (c n).enc := by
        ext p s hs; rw [Kernel.comap_apply]; rfl
      rw [dCodeInfLaw_eq_codeJointLaw, hstage, codeY_def,
        Measure.map_map measurable_snd (by fun_prop), edCodeInfLaw_def, codeJointLaw_def, codeY_def]
      change (((((srcProdLaw pXZ n).prod (c n).pJ) ⊗ₘ _) ⊗ₘ _).snd) =
        piCondKernel κZX n ∘ₘ (((((srcProdLaw pXZ n).prod (c n).pJ) ⊗ₘ _) ⊗ₘ _).snd)
      rw [Measure.snd_compProd, Measure.snd_compProd, Measure.comp_assoc]
      let φc : ((Fin n → 𝓧) × (Fin n → 𝓩)) × (c n).𝓙 →
          (Fin n → 𝓧) × (Fin n → 𝓩) × (c n).𝓙 := fun p ↦ (p.1.1, p.1.2, p.2)
      have hφc : Measurable φc :=
        measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
      have henc_c : enc_w.comap φc hφc = (c n).enc.comap φc hφc := by rw [henc_w]
      rw [henc_c]
      congr 1
    rw [hY_d, hperf n hn, piCondKernel_comp_pi κZX pXZ.fst n, hκZX_eq, edToDSource_fst]

private lemma condIndepFun_of_compProd_comap' {Ω α β γ : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → γ} (hf : Measurable f)
    {g : Ω → α} (hg : Measurable g) {k : Ω → β} (hk : Measurable k)
    (κ : Kernel β γ) [IsMarkovKernel κ]
    (hjoint : P.map (fun ω ↦ ((k ω, g ω), f ω)) =
      (P.map (fun ω ↦ (k ω, g ω))) ⊗ₘ κ.prodMkRight α) :
    g ⟂ᵢ[k, hk; P] f := by
  have hcond_kg : condDistrib f (fun ω ↦ (k ω, g ω)) P =ᵐ[P.map (fun ω ↦ (k ω, g ω))]
      κ.prodMkRight α :=
    condDistrib_ae_eq_of_measure_eq_compProd (hk.prodMk hg).aemeasurable hf.aemeasurable hjoint
  have hjoint_kf : P.map (fun ω ↦ (k ω, f ω)) = (P.map k) ⊗ₘ κ := by
    have hlhs : P.map (fun ω ↦ (k ω, f ω)) =
        (P.map (fun ω ↦ ((k ω, g ω), f ω))).map (Prod.map Prod.fst id) := by
      rw [Measure.map_map (measurable_fst.prodMap measurable_id) ((hk.prodMk hg).prodMk hf)]; rfl
    have hmap_k : (P.map (fun ω ↦ (k ω, g ω))).map Prod.fst = P.map k := by
      rw [Measure.map_map measurable_fst (hk.prodMk hg)]; rfl
    rw [hlhs, hjoint, Kernel.prodMkRight, map_prodMap_compProd_comap', hmap_k]
  have hcond_k : condDistrib f k P =ᵐ[P.map k] κ :=
    condDistrib_ae_eq_of_measure_eq_compProd hk.aemeasurable hf.aemeasurable hjoint_kf
  have hqmp : QuasiMeasurePreserving Prod.fst (P.map (fun ω ↦ (k ω, g ω))) (P.map k) :=
    ⟨measurable_fst.aemeasurable, Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ by
      rw [Measure.map_map measurable_fst (hk.prodMk hg)]; exact hs0⟩
  have hprodMk : (condDistrib f k P).prodMkRight α =ᵐ[P.map (fun ω ↦ (k ω, g ω))]
      κ.prodMkRight α := by
    filter_upwards [hqmp.ae hcond_k] with p hp
    rw [Kernel.prodMkRight_apply, Kernel.prodMkRight_apply, hp]
  rw [condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hf hg hk]
  exact hcond_kg.trans hprodMk.symm

private lemma condMutualInfoRV_comp_map_eq {Ω₁ Ω₂ α β γ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] [MeasurableSpace γ]
    {P₁ : Measure Ω₁} [IsFiniteMeasure P₁] {P₂ : Measure Ω₂} [IsFiniteMeasure P₂]
    {X₁ : Ω₁ → α} {Y₁ : Ω₁ → β} {Z₁ : Ω₁ → γ}
    {X₂ : Ω₂ → α} {Y₂ : Ω₂ → β} {Z₂ : Ω₂ → γ}
    (hmap : P₁.map (fun ω ↦ (Z₁ ω, (X₁ ω, Y₁ ω))) =
      P₂.map (fun ω ↦ (Z₂ ω, (X₂ ω, Y₂ ω)))) :
    condMutualInfoRV X₁ Y₁ Z₁ P₁ = condMutualInfoRV X₂ Y₂ Z₂ P₂ := by
  have hcongr : ∀ (ρ₁ ρ₂ : Measure (γ × α × β)) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂],
      ρ₁ = ρ₂ → ∫⁻ z, mutualInfo (ρ₁.condKernel z) ∂ρ₁.fst =
        ∫⁻ z, mutualInfo (ρ₂.condKernel z) ∂ρ₂.fst := by
    intro ρ₁ ρ₂ _ _ h; subst h; rfl
  rw [condMutualInfoRV_def, condMutualInfoRV_def]
  exact hcongr _ _ hmap

private lemma ed_domain_lift {𝓧 𝓩 𝒱 : Type u}
    [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    [MeasurableSpace 𝒱] [StandardBorelSpace 𝒱] [Nonempty 𝒱]
    {pXZ : Measure (𝓧 × 𝓩)} [IsProbabilityMeasure pXZ]
    {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)} [hp_prob : IsProbabilityMeasure p]
    (hp : InSingleLetterDomainED pXZ 𝒱 p) :
    ∃ (p' : Measure ((𝓧 × 𝓩) × 𝓩 × 𝒱 × (𝓧 × 𝓩))) (_ : IsProbabilityMeasure p'),
      InSingleLetterDomainD (edToDSource pXZ) 𝒱 p' ∧
      condMutualInfoRV slX slV slZ p' = condMutualInfoRV slX slV slZ p ∧
      mutualInfoRV slY slV p' = mutualInfoRV slY slV p ∧
      mutualInfoRV slZ slV p' = mutualInfoRV slZ slV p ∧
      ∀ d : 𝓧 → 𝓧 → ℝ, Measurable (Function.uncurry d) →
        ∫⁻ q, ENNReal.ofReal (edToDDist d (slX q) (slY q)) ∂p' =
          ∫⁻ r, ENNReal.ofReal (d (slX r) (slY r)) ∂p := by
  let κZX : Kernel 𝓧 𝓩 := condDistrib Prod.snd Prod.fst pXZ
  let P : Measure ((𝓧 × 𝓩 × 𝒱 × 𝓧) × 𝓩) := p ⊗ₘ κZX.comap slY measurable_slY
  let φ : (𝓧 × 𝓩 × 𝒱 × 𝓧) × 𝓩 → (𝓧 × 𝓩) × 𝓩 × 𝒱 × (𝓧 × 𝓩) :=
    fun w ↦ ((slX w.1, slZ w.1), slZ w.1, slV w.1, (slY w.1, w.2))
  have hφ : Measurable φ :=
    (measurable_slX.comp measurable_fst |>.prodMk (measurable_slZ.comp measurable_fst)).prodMk
      ((measurable_slZ.comp measurable_fst).prodMk
        ((measurable_slV.comp measurable_fst).prodMk
          ((measurable_slY.comp measurable_fst).prodMk measurable_snd)))
  let p' : Measure ((𝓧 × 𝓩) × 𝓩 × 𝒱 × (𝓧 × 𝓩)) := P.map φ
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hp'_prob : IsProbabilityMeasure p' :=
    ⟨by rw [Measure.map_apply hφ .univ, preimage_univ, measure_univ]⟩
  have hP_fst : P.map Prod.fst = p := Measure.fst_compProd p (κZX.comap slY measurable_slY)
  have hm_xz : Measurable (fun xz : 𝓧 × 𝓩 ↦ (xz, xz.2)) := measurable_id.prodMk measurable_snd
  have hmap_XZ : p'.map (fun q ↦ (slX q, slZ q)) = edToDSource pXZ := by
    have hcomp_xz : ((fun q ↦ (slX q, slZ q)) ∘ φ) =
        (fun xz : 𝓧 × 𝓩 ↦ (xz, xz.2)) ∘ (fun r ↦ (slX r, slZ r)) ∘ Prod.fst := by
      ext w <;> simp only [Function.comp_def, φ, slX_apply, slZ_apply]
    rw [show p' = P.map φ from rfl, Measure.map_map (measurable_slX.prodMk measurable_slZ) hφ,
      hcomp_xz, ← Measure.map_map hm_xz (by fun_prop),
      ← Measure.map_map (measurable_slX.prodMk measurable_slZ) measurable_fst, hP_fst, hp.map_XZ]
    rfl
  have hmap_Y : p'.map slY = (edToDSource pXZ).fst := by
    have hcomp_y : (slY ∘ φ) = Prod.map slY id := by
      ext w <;> simp only [Function.comp_def, φ, slY_apply, Prod.map, id_eq]
    rw [show p' = P.map φ from rfl, Measure.map_map measurable_slY hφ, hcomp_y,
      map_prodMap_compProd_comap', hp.map_Y, edToDSource_fst]
    simpa [Measure.fst, Measure.map_id] using
      compProd_map_condDistrib (μ := pXZ) measurable_fst.aemeasurable measurable_snd.aemeasurable
  have hZXV : slZ ⟂ᵢ[slX, measurable_slX; p'] slV := by
    refine (condIndepFun_slZ_slV_slX_iff_condMutualInfoRV_eq_zero p').mpr ?_
    have hcomp_zxv : ((fun q ↦ (slX q, (slZ q, slV q))) ∘ φ) =
        (fun r ↦ ((slX r, slZ r), (slZ r, slV r))) ∘ Prod.fst := by
      ext w <;> simp only [Function.comp_def, φ, slX_apply, slZ_apply, slV_apply]
    have hmp : p'.map (fun q ↦ (slX q, (slZ q, slV q))) =
        p.map (fun r ↦ ((slX r, slZ r), (slZ r, slV r))) := by
      rw [show p' = P.map φ from rfl, Measure.map_map (by fun_prop) hφ, hcomp_zxv,
        ← Measure.map_map (by fun_prop) measurable_fst, hP_fst]
    rw [condMutualInfoRV_comp_map_eq hmp,
      ← condIndepFun_iff_condMutualInfoRV_eq_zero measurable_slZ measurable_slV
        (measurable_slX.prodMk measurable_slZ) p]
    exact (condIndepFun_self_left (μ := p) measurable_slV
      (measurable_slX.prodMk measurable_slZ)).comp measurable_snd measurable_id
  have hP_ci : Prod.fst ⟂ᵢ[(slY ∘ Prod.fst), (measurable_slY.comp measurable_fst); P]
      Prod.snd := by
    let ψ : 𝓧 × 𝓩 × 𝒱 × 𝓧 → 𝓧 × (𝓧 × 𝓩 × 𝒱 × 𝓧) := fun r ↦ (slY r, r)
    have hψ : Measurable ψ := measurable_slY.prodMk measurable_id
    have hjoint : P.map (fun w ↦ ((slY w.1, w.1), w.2)) =
        (P.map (fun w ↦ (slY w.1, w.1))) ⊗ₘ κZX.prodMkRight (𝓧 × 𝓩 × 𝒱 × 𝓧) := by
      have hm1 : P.map (fun w ↦ ((slY w.1, w.1), w.2)) =
          (p ⊗ₘ (κZX.prodMkRight _).comap ψ hψ).map (Prod.map ψ id) := by
        rw [show P = p ⊗ₘ κZX.comap slY measurable_slY from rfl]
        have hcomap_eq : κZX.comap slY measurable_slY =
            (κZX.prodMkRight (𝓧 × 𝓩 × 𝒱 × 𝓧)).comap ψ hψ := by
          ext r s hs; rw [Kernel.comap_apply, Kernel.comap_apply, Kernel.prodMkRight_apply]
        rw [hcomap_eq]; rfl
      have hm2 : p.map ψ = P.map (fun w ↦ (slY w.1, w.1)) := by
        rw [← hP_fst, Measure.map_map hψ measurable_fst]; rfl
      rw [hm1, map_prodMap_compProd_comap', hm2]
    exact condIndepFun_of_compProd_comap' measurable_snd measurable_fst
      (measurable_slY.comp measurable_fst) κZX hjoint
  have hP_ci0 : condMutualInfoRV Prod.fst Prod.snd (slY ∘ Prod.fst) P = 0 :=
    (condIndepFun_iff_condMutualInfoRV_eq_zero measurable_fst measurable_snd
      (measurable_slY.comp measurable_fst) P).mp hP_ci
  have hXZVY : slX ⟂ᵢ[(fun q ↦ (slZ q, slV q)),
      (measurable_slZ.prodMk measurable_slV); p'] slY := by
    refine (condIndepFun_slX_slY_slZV_iff_condMutualInfoRV_eq_zero p').mpr ?_
    let X1 : (𝓧 × 𝓩 × 𝒱 × 𝓧) × 𝓩 → 𝓧 × 𝓩 := fun w ↦ (slX w.1, slZ w.1)
    let Y1 : (𝓧 × 𝓩 × 𝒱 × 𝓧) × 𝓩 → 𝓧 := fun w ↦ slY w.1
    let Z1 : (𝓧 × 𝓩 × 𝒱 × 𝓧) × 𝓩 → 𝓩 × 𝒱 := fun w ↦ (slZ w.1, slV w.1)
    have hX1 : Measurable X1 :=
      (measurable_slX.comp measurable_fst).prodMk (measurable_slZ.comp measurable_fst)
    have hY1 : Measurable Y1 := measurable_slY.comp measurable_fst
    have hZ1 : Measurable Z1 :=
      (measurable_slZ.comp measurable_fst).prodMk (measurable_slV.comp measurable_fst)
    have hmp : p'.map (fun q ↦ ((slZ q, slV q), (slX q, slY q))) =
        P.map (fun w ↦ (Z1 w, (X1 w, (Y1 w, w.2)))) := by
      rw [show p' = P.map φ from rfl, Measure.map_map (by fun_prop) hφ]
      refine Measure.map_congr (.of_forall fun w ↦ ?_)
      simp only [Function.comp_def, φ, X1, Y1, Z1, slX_apply, slZ_apply, slV_apply, slY_apply]
    rw [condMutualInfoRV_comp_map_eq hmp,
      condMutualInfoRV_prod_right_eq_add hX1.aemeasurable hY1.aemeasurable
        measurable_snd.aemeasurable hZ1.aemeasurable]
    have ht1 : condMutualInfoRV X1 Y1 Z1 P = 0 := by
      have hmp1 : P.map (fun w ↦ (Z1 w, (X1 w, Y1 w))) =
          p.map (fun r ↦ ((slZ r, slV r), ((slX r, slZ r), slY r))) := by
        rw [← hP_fst, Measure.map_map (by fun_prop) measurable_fst]; rfl
      rw [condMutualInfoRV_comp_map_eq hmp1,
        condMutualInfoRV_comm (measurable_slX.prodMk measurable_slZ).aemeasurable
          measurable_slY.aemeasurable (measurable_slZ.prodMk measurable_slV).aemeasurable,
        condMutualInfoRV_prod_right_eq_add measurable_slY.aemeasurable
          measurable_slX.aemeasurable measurable_slZ.aemeasurable
          (measurable_slZ.prodMk measurable_slV).aemeasurable]
      have ha : condMutualInfoRV slY slX (fun r ↦ (slZ r, slV r)) p = 0 :=
        (condIndepFun_iff_condMutualInfoRV_eq_zero measurable_slY measurable_slX
          (measurable_slZ.prodMk measurable_slV) p).mp hp.markov_XZVY.symm
      have hb : condMutualInfoRV slY slZ (fun r ↦ (slX r, (slZ r, slV r))) p = 0 :=
        (condIndepFun_iff_condMutualInfoRV_eq_zero measurable_slY measurable_slZ
          (measurable_slX.prodMk (measurable_slZ.prodMk measurable_slV)) p).mp
          ((condIndepFun_self_right (μ := p) measurable_slY
            (measurable_slX.prodMk (measurable_slZ.prodMk measurable_slV))).comp
            measurable_id measurable_snd.fst)
      rw [ha, hb, add_zero]
    have ht2 : condMutualInfoRV X1 Prod.snd (fun w ↦ (Y1 w, Z1 w)) P = 0 := by
      let g : 𝓧 × 𝓩 × 𝒱 × 𝓧 → (𝓩 × 𝒱) × (𝓧 × 𝓩) :=
        fun r ↦ ((slZ r, slV r), (slX r, slZ r))
      have hg : Measurable g :=
        (measurable_slZ.prodMk measurable_slV).prodMk (measurable_slX.prodMk measurable_slZ)
      have hcomp_0 : condMutualInfoRV Prod.snd (fun w ↦ g w.1) (slY ∘ Prod.fst) P = 0 := by
        have hle := condMutualInfoRV_comp_le (P := P) measurable_snd.aemeasurable
          measurable_fst.aemeasurable (measurable_slY.comp measurable_fst).aemeasurable
          measurable_id hg
        have hcomm0 : condMutualInfoRV Prod.snd Prod.fst (slY ∘ Prod.fst) P = 0 := by
          rw [condMutualInfoRV_comm measurable_snd.aemeasurable measurable_fst.aemeasurable
            (measurable_slY.comp measurable_fst).aemeasurable]
          exact hP_ci0
        rw [hcomm0] at hle
        exact le_antisymm hle bot_le
      rw [condMutualInfoRV_prod_right_eq_add measurable_snd.aemeasurable hZ1.aemeasurable
        hX1.aemeasurable (measurable_slY.comp measurable_fst).aemeasurable] at hcomp_0
      have hb0 := (add_eq_zero.mp hcomp_0).2
      let eSwap : (𝓩 × 𝒱) × 𝓧 ≃ᵐ 𝓧 × (𝓩 × 𝒱) := MeasurableEquiv.prodComm
      have heq_cond : (fun w ↦ (Y1 w, Z1 w)) = eSwap ∘ fun w ↦ (Z1 w, Y1 w) := rfl
      rw [condMutualInfoRV_comm hX1.aemeasurable measurable_snd.aemeasurable
          (hY1.prodMk hZ1).aemeasurable,
        heq_cond, condMutualInfoRV_comp_cond_equiv eSwap measurable_snd.aemeasurable
          hX1.aemeasurable (hZ1.prodMk hY1).aemeasurable]
      exact hb0
    rw [ht1, ht2, add_zero]
  have hmi_ZV : mutualInfoRV slZ slV p' = mutualInfoRV slZ slV p := by
    have hcomp_zv : ((fun q ↦ (slZ q, slV q)) ∘ φ) = (fun r ↦ (slZ r, slV r)) ∘ Prod.fst := by
      ext w <;> simp only [Function.comp_def, φ, slZ_apply, slV_apply]
    rw [mutualInfoRV_def, mutualInfoRV_def, show p' = P.map φ from rfl,
      Measure.map_map (measurable_slZ.prodMk measurable_slV) hφ, hcomp_zv,
      ← Measure.map_map (measurable_slZ.prodMk measurable_slV) measurable_fst, hP_fst]
  have hmi_ne : mutualInfoRV slZ slV p' ≠ ∞ := by
    rw [hmi_ZV]; exact hp.mutualInfo_ZV_ne_top
  have hcmi_eq : condMutualInfoRV slX slV slZ p' = condMutualInfoRV slX slV slZ p := by
    have hcomp_zxv : ((fun q ↦ (slZ q, (slX q, slV q))) ∘ φ) =
        (fun r ↦ (slZ r, ((slX r, slZ r), slV r))) ∘ Prod.fst := by
      ext w <;> simp only [Function.comp_def, φ, slX_apply, slZ_apply, slV_apply]
    have hmp : p'.map (fun q ↦ (slZ q, (slX q, slV q))) =
        p.map (fun r ↦ (slZ r, ((slX r, slZ r), slV r))) := by
      rw [show p' = P.map φ from rfl, Measure.map_map (by fun_prop) hφ, hcomp_zxv,
        ← Measure.map_map (by fun_prop) measurable_fst, hP_fst]
    rw [condMutualInfoRV_comp_map_eq hmp,
      condMutualInfoRV_comm (measurable_slX.prodMk measurable_slZ).aemeasurable
        measurable_slV.aemeasurable measurable_slZ.aemeasurable,
      condMutualInfoRV_prod_right_eq_add measurable_slV.aemeasurable
        measurable_slX.aemeasurable measurable_slZ.aemeasurable measurable_slZ.aemeasurable]
    have hz0 : condMutualInfoRV slV slZ (fun r ↦ (slX r, slZ r)) p = 0 :=
      (condIndepFun_iff_condMutualInfoRV_eq_zero measurable_slV measurable_slZ
        (measurable_slX.prodMk measurable_slZ) p).mp
        ((condIndepFun_self_right (μ := p) measurable_slV
          (measurable_slX.prodMk measurable_slZ)).comp measurable_id measurable_snd)
    rw [hz0, add_zero, condMutualInfoRV_comm measurable_slV.aemeasurable
      measurable_slX.aemeasurable measurable_slZ.aemeasurable]
  have hmi_YV : mutualInfoRV slY slV p' = mutualInfoRV slY slV p := by
    let Y1 : (𝓧 × 𝓩 × 𝒱 × 𝓧) × 𝓩 → 𝓧 := fun w ↦ slY w.1
    let V1 : (𝓧 × 𝓩 × 𝒱 × 𝓧) × 𝓩 → 𝒱 := fun w ↦ slV w.1
    have hY1 : Measurable Y1 := measurable_slY.comp measurable_fst
    have hV1 : Measurable V1 := measurable_slV.comp measurable_fst
    have hmp : p'.map (fun q ↦ (slY q, slV q)) = P.map (fun w ↦ ((Y1 w, w.2), V1 w)) := by
      rw [show p' = P.map φ from rfl, Measure.map_map (measurable_slY.prodMk measurable_slV) hφ]
      refine Measure.map_congr (.of_forall fun w ↦ ?_)
      simp only [Function.comp_def, φ, Y1, V1, slY_apply, slV_apply]
    have hswap_Y : mutualInfoRV (fun w ↦ (Y1 w, w.2)) V1 P =
        mutualInfoRV (fun w ↦ (w.2, Y1 w)) V1 P :=
      le_antisymm
        (mutualInfoRV_comp_le (measurable_snd.prodMk hY1).aemeasurable hV1.aemeasurable
          measurable_swap measurable_id)
        (mutualInfoRV_comp_le (hY1.prodMk measurable_snd).aemeasurable hV1.aemeasurable
          measurable_swap measurable_id)
    rw [mutualInfoRV_def, hmp, ← mutualInfoRV_def, hswap_Y,
      mutualInfoRV_comm (measurable_snd.prodMk hY1).aemeasurable hV1.aemeasurable,
      mutualInfoRV_prod_right_eq_add hV1.aemeasurable measurable_snd.aemeasurable
        hY1.aemeasurable]
    have hv0 : condMutualInfoRV V1 Prod.snd Y1 P = 0 := by
      have hle := condMutualInfoRV_comp_le (P := P) measurable_fst.aemeasurable
        measurable_snd.aemeasurable hY1.aemeasurable measurable_slV measurable_id
      change condMutualInfoRV V1 Prod.snd Y1 P ≤
          condMutualInfoRV Prod.fst Prod.snd (slY ∘ Prod.fst) P at hle
      rw [hP_ci0] at hle
      exact le_antisymm hle bot_le
    rw [hv0, add_zero, mutualInfoRV_comm hV1.aemeasurable hY1.aemeasurable, mutualInfoRV_def,
      show P.map (fun w ↦ (Y1 w, V1 w)) = p.map (fun r ↦ (slY r, slV r)) by
        rw [← hP_fst, Measure.map_map (measurable_slY.prodMk measurable_slV) measurable_fst]; rfl,
      ← mutualInfoRV_def]
  refine ⟨p', hp'_prob, (inSingleLetterDomainD_iff).mpr
      ⟨hp'_prob, hmap_XZ, hmap_Y, hZXV, hXZVY, hmi_ne⟩,
    hcmi_eq, hmi_YV, hmi_ZV, fun d hd_m ↦ ?_⟩
  have hm_d' : Measurable fun q : (𝓧 × 𝓩) × 𝓩 × 𝒱 × (𝓧 × 𝓩) ↦
      ENNReal.ofReal (edToDDist d (slX q) (slY q)) :=
    ENNReal.measurable_ofReal.comp
      ((hd_m.comp (measurable_fst.fst.prodMk measurable_snd.fst)).comp
        (measurable_slX.prodMk measurable_slY))
  have hm_d : Measurable fun r : 𝓧 × 𝓩 × 𝒱 × 𝓧 ↦ ENNReal.ofReal (d (slX r) (slY r)) :=
    ENNReal.measurable_ofReal.comp (hd_m.comp (measurable_slX.prodMk measurable_slY))
  rw [show p' = P.map φ from rfl, lintegral_map hm_d' hφ, ← hP_fst,
    lintegral_map hm_d measurable_fst]
  refine lintegral_congr fun w ↦ ?_
  simp only [φ, slX_apply, slY_apply, edToDDist]

private lemma singleLetterRegionED_subset_D_edToD {𝓧 𝓩 : Type u}
    [TopologicalSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧] [PolishSpace 𝓧]
    [TopologicalSpace 𝓩] [MeasurableSpace 𝓩] [BorelSpace 𝓩] [PolishSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) :
    singleLetterRegionED pXZ d ⊆ singleLetterRegionD (edToDSource pXZ) (edToDDist d) := by
  rintro ⟨R, Rc, Δ⟩ hr
  rw [mem_singleLetterRegionED_iff] at hr
  rcases hr with ⟨hR, hRc, hΔ, 𝒱, htop, hmeas, hborel, hpolish, p, hp, hcmi, hrc, hdist⟩
  have hp_prob : IsProbabilityMeasure p := hp.isProbabilityMeasure
  have : Nonempty 𝓧 := ⟨(nonempty_of_isProbabilityMeasure p).some.1⟩
  have : Nonempty 𝓩 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.1⟩
  have : Nonempty 𝒱 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.2.1⟩
  obtain ⟨p', hp'_prob, hp', hcmi_eq, hmi_YV, hmi_ZV, hdist_eq⟩ := ed_domain_lift hp
  rw [mem_singleLetterRegionD_iff]
  refine ⟨hR, hRc, hΔ, 𝒱, htop, hmeas, hborel, hpolish, p', hp', ?_, ?_, ?_⟩
  · rwa [hcmi_eq]
  · rwa [hmi_YV, hmi_ZV]
  · rw [hdist_eq d hd.measurable]; exact hdist

private lemma singleLetterRegionEDInf_subset_DInf_edToD {𝓧 𝓩 : Type u}
    [TopologicalSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧] [PolishSpace 𝓧]
    [TopologicalSpace 𝓩] [MeasurableSpace 𝓩] [BorelSpace 𝓩] [PolishSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) :
    singleLetterRegionEDInf pXZ d ⊆
      singleLetterRegionDInf (edToDSource pXZ) (edToDDist d) := by
  rintro ⟨R, Δ⟩ hr
  rw [mem_singleLetterRegionEDInf_iff] at hr
  rcases hr with ⟨hR, hΔ, 𝒱, htop, hmeas, hborel, hpolish, p, hp, hcmi, hdist⟩
  have hp_prob : IsProbabilityMeasure p := hp.isProbabilityMeasure
  have : Nonempty 𝓧 := ⟨(nonempty_of_isProbabilityMeasure p).some.1⟩
  have : Nonempty 𝓩 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.1⟩
  have : Nonempty 𝒱 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.2.1⟩
  obtain ⟨p', _, hp', hcmi_eq, _, _, hdist_eq⟩ := ed_domain_lift hp
  rw [mem_singleLetterRegionDInf_iff]
  refine ⟨hR, hΔ, 𝒱, htop, hmeas, hborel, hpolish, p', hp', ?_, ?_⟩
  · rwa [hcmi_eq]
  · rw [hdist_eq d hd.measurable]; exact hdist

private lemma singleLetterRegionDInf_edToD_subset_EDInf {𝓧 𝓩 : Type u}
    [TopologicalSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧] [PolishSpace 𝓧]
    [TopologicalSpace 𝓩] [MeasurableSpace 𝓩] [BorelSpace 𝓩] [PolishSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩))
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) :
    singleLetterRegionDInf (edToDSource pXZ) (edToDDist d) ⊆
      singleLetterRegionEDInf pXZ d := by
  rintro ⟨R, Δ⟩ hr
  rw [mem_singleLetterRegionDInf_iff] at hr
  rcases hr with ⟨hR, hΔ, 𝒱, htop, hmeas, hborel, hpolish, p', hp', hcmi, hdist⟩
  have hp'_prob : IsProbabilityMeasure p' := hp'.isProbabilityMeasure
  have : Nonempty 𝓧 := ⟨(nonempty_of_isProbabilityMeasure p').some.1.1⟩
  have : Nonempty 𝓩 := ⟨(nonempty_of_isProbabilityMeasure p').some.1.2⟩
  have : Nonempty 𝒱 := ⟨(nonempty_of_isProbabilityMeasure p').some.2.2.1⟩
  let ψ : (𝓧 × 𝓩) × 𝓩 × 𝒱 × (𝓧 × 𝓩) → 𝓧 × 𝓩 × 𝒱 × 𝓧 :=
    fun q ↦ ((slX q).1, slZ q, slV q, (slY q).1)
  have hψ : Measurable ψ :=
    (measurable_fst.comp measurable_slX).prodMk
      (measurable_slZ.prodMk (measurable_slV.prodMk (measurable_fst.comp measurable_slY)))
  let p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧) := p'.map ψ
  have hp_prob : IsProbabilityMeasure p :=
    ⟨by rw [Measure.map_apply hψ .univ, preimage_univ, measure_univ]⟩
  have hmap_XZ : p.map (fun r ↦ (slX r, slZ r)) = pXZ := by
    have hcomp : ((fun r ↦ (slX r, slZ r)) ∘ ψ) =
        (fun w : (𝓧 × 𝓩) × 𝓩 ↦ (w.1.1, w.2)) ∘ fun q ↦ (slX q, slZ q) := by
      ext q <;> simp only [Function.comp_def, ψ, slX_apply, slZ_apply]
    have hm1 : Measurable fun w : (𝓧 × 𝓩) × 𝓩 ↦ (w.1.1, w.2) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have hm2 : Measurable fun xz : 𝓧 × 𝓩 ↦ (xz, xz.2) := measurable_id.prodMk measurable_snd
    rw [show p = p'.map ψ from rfl, Measure.map_map (measurable_slX.prodMk measurable_slZ) hψ,
      hcomp, ← Measure.map_map hm1 (measurable_slX.prodMk measurable_slZ), hp'.map_XZ,
      edToDSource, Measure.map_map hm1 hm2]
    exact Measure.map_id
  have hmap_Y : p.map slY = pXZ.fst := by
    have hcomp : (slY ∘ ψ) = Prod.fst ∘ slY := by
      ext q; simp only [Function.comp_def, ψ, slY_apply]
    rw [show p = p'.map ψ from rfl, Measure.map_map measurable_slY hψ, hcomp,
      ← Measure.map_map measurable_fst measurable_slY, hp'.map_Y, edToDSource_fst]
    rfl
  have hXZVY : slX ⟂ᵢ[(fun r ↦ (slZ r, slV r)),
      (measurable_slZ.prodMk measurable_slV); p] slY := by
    refine (condIndepFun_slX_slY_slZV_iff_condMutualInfoRV_eq_zero p).mpr ?_
    have hmp : p.map (fun r ↦ ((slZ r, slV r), (slX r, slY r))) =
        p'.map (fun q ↦ ((slZ q, slV q), ((slX q).1, (slY q).1))) := by
      rw [show p = p'.map ψ from rfl, Measure.map_map (by fun_prop) hψ]
      refine Measure.map_congr (.of_forall fun q ↦ ?_)
      simp only [Function.comp_def, ψ, slX_apply, slZ_apply, slV_apply, slY_apply]
    rw [condMutualInfoRV_comp_map_eq hmp]
    have hle := condMutualInfoRV_comp_le (P := p') measurable_slX.aemeasurable
      measurable_slY.aemeasurable (measurable_slZ.prodMk measurable_slV).aemeasurable
      measurable_fst measurable_fst
    have h0 : condMutualInfoRV slX slY (fun q ↦ (slZ q, slV q)) p' = 0 :=
      (condIndepFun_slX_slY_slZV_iff_condMutualInfoRV_eq_zero p').mp hp'.markov_XZVY
    rw [h0] at hle
    exact le_antisymm hle bot_le
  have hmi_ZV : mutualInfoRV slZ slV p ≠ ∞ := by
    have hmp : p.map (fun r ↦ (slZ r, slV r)) = p'.map (fun q ↦ (slZ q, slV q)) := by
      rw [show p = p'.map ψ from rfl,
        Measure.map_map (measurable_slZ.prodMk measurable_slV) hψ]
      refine Measure.map_congr (.of_forall fun q ↦ ?_)
      simp only [Function.comp_def, ψ, slZ_apply, slV_apply]
    rw [mutualInfoRV_def, hmp, ← mutualInfoRV_def]
    exact hp'.mutualInfo_ZV_ne_top
  have hp_dom : InSingleLetterDomainED pXZ 𝒱 p :=
    (inSingleLetterDomainED_iff).mpr ⟨hp_prob, hmap_XZ, hmap_Y, hXZVY, hmi_ZV⟩
  rw [mem_singleLetterRegionEDInf_iff]
  refine ⟨hR, hΔ, 𝒱, htop, hmeas, hborel, hpolish, p, hp_dom, ?_, ?_⟩
  · have hmp : p.map (fun r ↦ (slZ r, (slX r, slV r))) =
        p'.map (fun q ↦ (slZ q, ((slX q).1, slV q))) := by
      rw [show p = p'.map ψ from rfl, Measure.map_map (by fun_prop) hψ]
      refine Measure.map_congr (.of_forall fun q ↦ ?_)
      simp only [Function.comp_def, ψ, slX_apply, slZ_apply, slV_apply]
    rw [condMutualInfoRV_comp_map_eq hmp]
    have hle := condMutualInfoRV_comp_le (P := p') measurable_slX.aemeasurable
      measurable_slV.aemeasurable measurable_slZ.aemeasurable measurable_fst measurable_id
    exact hle.trans hcmi
  · have hm_d : Measurable fun r : 𝓧 × 𝓩 × 𝒱 × 𝓧 ↦ ENNReal.ofReal (d (slX r) (slY r)) :=
      ENNReal.measurable_ofReal.comp (hd.measurable.comp (measurable_slX.prodMk measurable_slY))
    rw [show p = p'.map ψ from rfl, lintegral_map hm_d hψ]
    refine (lintegral_congr fun q ↦ ?_).trans_le hdist
    simp only [ψ, slX_apply, slY_apply, edToDDist]

end EdReductionHelpers

variable {𝓧 𝓩 : Type u}
  [TopologicalSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧] [PolishSpace 𝓧]
  [TopologicalSpace 𝓩] [MeasurableSpace 𝓩] [BorelSpace 𝓩] [PolishSpace 𝓩]

/-- **Corollary 8 (infinite common randomness, perfect realism)**:
$\overline{\mathcal{A}_{E\text{-}D,\infty,\mathrm{perf}}(p_{X,Z}, d)} =
\overline{\mathcal{S}_{E\text{-}D,\infty}(p_{X,Z}, d)}$. -/
theorem closure_achievableSetEDInfPerfect_eq_closure_singleLetterRegionEDInf
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) (hui : IsUniformlyIntegrable d pXZ.fst) :
    closure (achievableSetEDInfPerfect pXZ d) = closure (singleLetterRegionEDInf pXZ d) := by
  have : IsProbabilityMeasure (edToDSource pXZ) := isProbabilityMeasure_edToDSource pXZ
  have h7 := closure_achievableSetDInfPerfect_eq_closure_singleLetterRegionDInf
    (edToDSource pXZ) (isDistortionMeasure_edToDDist hd) (isUniformlyIntegrable_edToDDist hd hui)
  refine le_antisymm ?_ ?_
  · exact (closure_mono (achievableSetEDInfPerfect_subset_DInfPerfect_edToD pXZ d hd)).trans
      (h7 ▸ closure_mono (singleLetterRegionDInf_edToD_subset_EDInf pXZ hd))
  · exact (closure_mono (singleLetterRegionEDInf_subset_DInf_edToD pXZ hd)).trans
      (h7.symm ▸ closure_mono (achievableSetDInfPerfect_edToD_subset_EDInfPerfect pXZ d hd))

/-- **Corollary 8 (infinite common randomness, near-perfect realism)**:
$\overline{\mathcal{A}_{E\text{-}D,\infty}(p_{X,Z}, d)} =
\overline{\mathcal{S}_{E\text{-}D,\infty}(p_{X,Z}, d)}$. -/
theorem closure_achievableSetEDInf_eq_closure_singleLetterRegionEDInf
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) (hui : IsUniformlyIntegrable d pXZ.fst) :
    closure (achievableSetEDInf pXZ d) = closure (singleLetterRegionEDInf pXZ d) := by
  rw [← achievableSetEDInfPerfect_eq_achievableSetEDInf pXZ d hd hui]
  exact closure_achievableSetEDInfPerfect_eq_closure_singleLetterRegionEDInf pXZ hd hui

/-- **Corollary 8 (finite common randomness inner bound, perfect realism)**:
$\overline{\mathcal{S}_{E\text{-}D}(p_{X,Z}, d)} \subseteq
\overline{\mathcal{A}_{E\text{-}D,\mathrm{perf}}(p_{X,Z}, d)}$. -/
theorem closure_singleLetterRegionED_subset_closure_achievableSetEDPerfect
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) (hui : IsUniformlyIntegrable d pXZ.fst) :
    closure (singleLetterRegionED pXZ d) ⊆ closure (achievableSetEDPerfect pXZ d) := by
  have : IsProbabilityMeasure (edToDSource pXZ) := isProbabilityMeasure_edToDSource pXZ
  have h7 := closure_singleLetterRegionD_subset_closure_achievableSetDPerfect
    (edToDSource pXZ) (isDistortionMeasure_edToDDist hd) (isUniformlyIntegrable_edToDDist hd hui)
  exact (closure_mono (singleLetterRegionED_subset_D_edToD pXZ hd)).trans
    (h7.trans (closure_mono (achievableSetDPerfect_edToD_subset_EDPerfect pXZ d hd)))

/-- **Corollary 8 (finite common randomness inner bound, near-perfect realism)**:
$\overline{\mathcal{S}_{E\text{-}D}(p_{X,Z}, d)} \subseteq
\overline{\mathcal{A}_{E\text{-}D}(p_{X,Z}, d)}$. -/
theorem closure_singleLetterRegionED_subset_closure_achievableSetED
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) (hui : IsUniformlyIntegrable d pXZ.fst) :
    closure (singleLetterRegionED pXZ d) ⊆ closure (achievableSetED pXZ d) := by
  rw [← achievableSetEDPerfect_eq_achievableSetED pXZ d hd hui]
  exact closure_singleLetterRegionED_subset_closure_achievableSetEDPerfect pXZ hd hui

end Corollary8

section Remark9

/-- Single-letter infinite-common-randomness region without side information (`Remark 9`,
Theis–Wagner / Aaron–Wagner): pairs $(R, \Delta) \in \mathbb{R}_{\ge 0}^2$ realized by a Polish
auxiliary $U$ with $X \sim p_X$, $Y \sim p_X$, $X - U - Y$, $I(X; U) \le R \log 2$, and
$\mathbb{E}[d(X, Y)] \le \Delta$. -/
def noSideInfoRegionInf {𝓧 : Type u} [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧]
    (pX : Measure 𝓧) (d : 𝓧 → 𝓧 → ℝ) : Set (ℝ × ℝ) :=
  {r | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ ∃ (𝒰 : Type u) (_ : TopologicalSpace 𝒰) (_ : MeasurableSpace 𝒰)
    (_ : BorelSpace 𝒰) (_ : PolishSpace 𝒰) (q : Measure (𝓧 × 𝒰 × 𝓧))
    (_ : IsProbabilityMeasure q),
    have : Nonempty 𝓧 := ⟨(nonempty_of_isProbabilityMeasure q).some.1⟩
    have : Nonempty 𝒰 := ⟨(nonempty_of_isProbabilityMeasure q).some.2.1⟩
    q.map Prod.fst = pX ∧ q.map (fun w ↦ w.2.2) = pX ∧
      Prod.fst ⟂ᵢ[(fun w : 𝓧 × 𝒰 × 𝓧 ↦ w.2.1), measurable_snd.fst; q] (fun w ↦ w.2.2) ∧
      mutualInfoRV Prod.fst (fun w : 𝓧 × 𝒰 × 𝓧 ↦ w.2.1) q ≤ ENNReal.ofReal (r.1 * Real.log 2) ∧
      ∫⁻ w, ENNReal.ofReal (d w.1 w.2.2) ∂q ≤ ENNReal.ofReal r.2}

theorem mem_noSideInfoRegionInf_iff {𝓧 : Type u} [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧]
    {pX : Measure 𝓧} {d : 𝓧 → 𝓧 → ℝ} {r : ℝ × ℝ} :
    r ∈ noSideInfoRegionInf pX d ↔ 0 ≤ r.1 ∧ 0 ≤ r.2 ∧
      ∃ (𝒰 : Type u) (_ : TopologicalSpace 𝒰) (_ : MeasurableSpace 𝒰)
        (_ : BorelSpace 𝒰) (_ : PolishSpace 𝒰) (q : Measure (𝓧 × 𝒰 × 𝓧))
        (_ : IsProbabilityMeasure q),
        have : Nonempty 𝓧 := ⟨(nonempty_of_isProbabilityMeasure q).some.1⟩
        have : Nonempty 𝒰 := ⟨(nonempty_of_isProbabilityMeasure q).some.2.1⟩
        q.map Prod.fst = pX ∧ q.map (fun w ↦ w.2.2) = pX ∧
          Prod.fst ⟂ᵢ[(fun w : 𝓧 × 𝒰 × 𝓧 ↦ w.2.1), measurable_snd.fst; q] (fun w ↦ w.2.2) ∧
          mutualInfoRV Prod.fst (fun w : 𝓧 × 𝒰 × 𝓧 ↦ w.2.1) q ≤
            ENNReal.ofReal (r.1 * Real.log 2) ∧
          ∫⁻ w, ENNReal.ofReal (d w.1 w.2.2) ∂q ≤ ENNReal.ofReal r.2 :=
  Iff.rfl

/-- **Remark 9 (`remark:finite_mutual_info`)**: when $I(X; Z) < \infty$, any
$(R, \Delta) \in \mathcal{S}_{E\text{-}D,\infty}(p_{X,Z}, d)$ translates by $+I(X; Z) / \log 2$
into the infinite-common-randomness region without side information via $U := (Z, V)$. -/
theorem remark_finite_mutual_info {𝓧 𝓩 : Type u}
    [TopologicalSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧] [PolishSpace 𝓧]
    [TopologicalSpace 𝓩] [MeasurableSpace 𝓩] [BorelSpace 𝓩] [PolishSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) (d : 𝓧 → 𝓧 → ℝ)
    (hfin : mutualInfo pXZ ≠ ∞) {R Δ : ℝ} (hr : (R, Δ) ∈ singleLetterRegionEDInf pXZ d) :
    (R + (mutualInfo pXZ).toReal / Real.log 2, Δ) ∈ noSideInfoRegionInf pXZ.fst d := by
  rw [mem_singleLetterRegionEDInf_iff] at hr
  rcases hr with ⟨hR, hΔ, 𝒱, _, _, _, _, p, hp, hcmi, hdist⟩
  have hp_prob : IsProbabilityMeasure p := hp.isProbabilityMeasure
  have : Nonempty 𝓧 := ⟨(nonempty_of_isProbabilityMeasure p).some.1⟩
  have : Nonempty 𝓩 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.1⟩
  have : Nonempty 𝒱 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.2.1⟩
  let φ : 𝓧 × 𝓩 × 𝒱 × 𝓧 → 𝓧 × (𝓩 × 𝒱) × 𝓧 := fun r ↦ (slX r, (slZ r, slV r), slY r)
  have hφ : Measurable φ :=
    measurable_slX.prodMk ((measurable_slZ.prodMk measurable_slV).prodMk measurable_slY)
  let q : Measure (𝓧 × (𝓩 × 𝒱) × 𝓧) := p.map φ
  have hq_prob : IsProbabilityMeasure q :=
    ⟨by rw [Measure.map_apply hφ .univ, preimage_univ, measure_univ]⟩
  have hq_fst : q.map Prod.fst = pXZ.fst := by
    rw [show q = p.map φ from rfl, Measure.map_map measurable_fst hφ]
    have hcomp : Prod.fst ∘ φ = Prod.fst ∘ fun r ↦ (slX r, slZ r) := rfl
    rw [hcomp, ← Measure.map_map measurable_fst (measurable_slX.prodMk measurable_slZ), hp.map_XZ]
    rfl
  have hq_Y : q.map (fun w ↦ w.2.2) = pXZ.fst := by
    rw [show q = p.map φ from rfl, Measure.map_map (by fun_prop) hφ]
    exact hp.map_Y
  have hq_markov :
      Prod.fst ⟂ᵢ[(fun w : 𝓧 × (𝓩 × 𝒱) × 𝓧 ↦ w.2.1), measurable_snd.fst; q]
        (fun w ↦ w.2.2) := by
    rw [condIndepFun_iff_condMutualInfoRV_eq_zero measurable_fst measurable_snd.snd
      measurable_snd.fst q]
    have hmp : q.map (fun w ↦ (w.2.1, (w.1, w.2.2))) =
        p.map (fun r ↦ ((slZ r, slV r), (slX r, slY r))) := by
      rw [show q = p.map φ from rfl, Measure.map_map (by fun_prop) hφ]; rfl
    rw [condMutualInfoRV_comp_map_eq hmp]
    exact (condIndepFun_slX_slY_slZV_iff_condMutualInfoRV_eq_zero p).mp hp.markov_XZVY
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hR' : 0 ≤ R + (mutualInfo pXZ).toReal / Real.log 2 :=
    add_nonneg hR (div_nonneg ENNReal.toReal_nonneg hlog2.le)
  have hmi_q : mutualInfoRV Prod.fst (fun w : 𝓧 × (𝓩 × 𝒱) × 𝓧 ↦ w.2.1) q ≤
      ENNReal.ofReal ((R + (mutualInfo pXZ).toReal / Real.log 2) * Real.log 2) := by
    have hmp : q.map (fun w ↦ (w.1, w.2.1)) = p.map (fun r ↦ (slX r, (slZ r, slV r))) := by
      rw [show q = p.map φ from rfl, Measure.map_map (by fun_prop) hφ]; rfl
    have hswap : mutualInfoRV slX (fun r ↦ (slZ r, slV r)) p =
        mutualInfoRV slX (fun r ↦ (slV r, slZ r)) p :=
      le_antisymm
        (mutualInfoRV_comp_le measurable_slX.aemeasurable
          (measurable_slV.prodMk measurable_slZ).aemeasurable measurable_id measurable_swap)
        (mutualInfoRV_comp_le measurable_slX.aemeasurable
          (measurable_slZ.prodMk measurable_slV).aemeasurable measurable_id measurable_swap)
    rw [mutualInfoRV_def, hmp, ← mutualInfoRV_def, hswap,
      mutualInfoRV_prod_right_eq_add measurable_slX.aemeasurable measurable_slV.aemeasurable
        measurable_slZ.aemeasurable]
    have hmi_xz : mutualInfoRV slX slZ p =
        ENNReal.ofReal (((mutualInfo pXZ).toReal / Real.log 2) * Real.log 2) := by
      rw [mutualInfoRV_def, hp.map_XZ, div_mul_cancel₀ _ hlog2.ne', ENNReal.ofReal_toReal hfin]
    rw [hmi_xz, add_mul,
      ENNReal.ofReal_add (mul_nonneg hR hlog2.le)
        (mul_nonneg (div_nonneg ENNReal.toReal_nonneg hlog2.le) hlog2.le),
      add_comm (ENNReal.ofReal (R * Real.log 2))]
    exact add_le_add le_rfl hcmi
  have hdist_q : ∫⁻ w, ENNReal.ofReal (d w.1 w.2.2) ∂q ≤ ENNReal.ofReal Δ :=
    (lintegral_map_le (fun w : 𝓧 × (𝓩 × 𝒱) × 𝓧 ↦ ENNReal.ofReal (d w.1 w.2.2))
      hφ.aemeasurable).trans hdist
  rw [mem_noSideInfoRegionInf_iff]
  exact ⟨hR', hΔ, 𝓩 × 𝒱, inferInstance, inferInstance, inferInstance, inferInstance, q, hq_prob,
    hq_fst, hq_Y, hq_markov, hmi_q, hdist_q⟩

end Remark9

section Witness

/-- Non-vacuity witness for **Theorem 7**: there exist a correlated joint law $p_{X,Z}$ on
`Bool × Bool` with $I(X; Z) > 0$ and a nontrivial distortion measure $d$ such that $(d, p_X)$ is
uniformly integrable and $(0, 0) \in \overline{\mathcal{A}_{D,\infty,\mathrm{perf}}(p_{X,Z}, d)}
= \overline{\mathcal{A}_{D,\infty}(p_{X,Z}, d)}$. -/
theorem exists_bool_theorem7_witness :
    ∃ (pXZ : Measure (Bool × Bool)) (_ : IsProbabilityMeasure pXZ) (d : Bool → Bool → ℝ),
      IsDistortionMeasure d ∧ (∃ x y, 0 < d x y) ∧ IsUniformlyIntegrable d pXZ.fst ∧
        0 < mutualInfo pXZ ∧
        (0, 0) ∈ closure (achievableSetDInfPerfect pXZ d) ∧
        (0, 0) ∈ closure (achievableSetDInf pXZ d) := by
  obtain ⟨pXZ, hpXZ, d, p, hd, hd_pos, hui, hdom, hmi_xz, _, hmem⟩ :=
    exists_bool_inSingleLetterDomainD_and_ui_witness
  have h00_DInf : (0, 0) ∈ singleLetterRegionDInf pXZ d :=
    singleLetterRegionD_subset_DInf pXZ d ⟨(0, 0, 0), hmem, rfl⟩
  have h00_perf : (0, 0) ∈ closure (achievableSetDInfPerfect pXZ d) := by
    rw [closure_achievableSetDInfPerfect_eq_closure_singleLetterRegionDInf pXZ hd hui]
    exact subset_closure h00_DInf
  have h00_near : (0, 0) ∈ closure (achievableSetDInf pXZ d) := by
    rw [closure_achievableSetDInf_eq_closure_singleLetterRegionDInf pXZ hd hui]
    exact subset_closure h00_DInf
  have hmi_pos : 0 < mutualInfo pXZ := by
    rwa [← hdom.map_XZ, ← mutualInfoRV_def]
  exact ⟨pXZ, hpXZ, d, hd, hd_pos, hui, hmi_pos, h00_perf, h00_near⟩

end Witness

end Papers.arxiv_2305_13116
