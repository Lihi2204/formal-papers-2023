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

public import Papers.arxiv_2305_13116.AchievabilityCode

import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Topology.Bases

/-!
# Finite-Partition Quantization for Infinite Common Randomness

This module establishes the finite-partition approximation bridging the infinite-common-randomness
single-letter region $\mathcal{S}_{D,\infty}$ to the closure of the finite-common-randomness
single-letter region $\mathcal{S}_D$ for `arXiv:2305.13116v1`:

1. From a countable open basis $(E_m)_{m \in \mathbb{N}}$ of the Polish auxiliary space
   $\mathcal{V}$, we construct finite $\sigma$-algebra quantizations
   $q_k : \mathcal{V} \to \mathrm{ULift}(\mathrm{Fin}(2^k))$ generating an increasing filtration
   $(\mathcal{F}_k)_{k \in \mathbb{N}}$ on $\mathcal{Z} \times \mathcal{X} \times \mathcal{V}$
   with $\bigvee_k \mathcal{F}_k = \mathcal{B}(\mathcal{Z} \times \mathcal{X} \times \mathcal{V})$.
2. By Lévy's upward $L^1$ martingale convergence theorem (`Integrable.tendsto_eLpNorm_condExp`),
   the quantized Radon–Nikodym densities converge in $L^1$ to
   $\frac{dp_{Z,X,V}}{d\mu_0}$, yielding total-variation convergence of $(X, Y_k)$ to $(X, Y)$.
3. Transferring uniform integrability of $(d, p_X)$ through Dobrushin's optimal resampling kernel
   establishes `singleLetterRegionDInf_subset_closure_proj_singleLetterRegionD`, and combining with
   `singleLetterRegionD_subset_closure_achievableSetDPerfect` yields
   `singleLetterRegionDInf_subset_closure_achievableSetDInfPerfect` and
   `singleLetterRegionDInf_subset_closure_achievableSetDInf`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_13116

universe u

section PolishFiltration

private lemma exists_open_nat_seq_generating_borel (𝒱 : Type*)
    [TopologicalSpace 𝒱] [MeasurableSpace 𝒱] [BorelSpace 𝒱] [PolishSpace 𝒱] [Nonempty 𝒱] :
    ∃ E : ℕ → Set 𝒱, (∀ m, IsOpen (E m)) ∧
      (inferInstance : MeasurableSpace 𝒱) = MeasurableSpace.generateFrom (Set.range E) := by
  obtain ⟨b, hb_cnt, _, hb_basis⟩ := TopologicalSpace.exists_countable_basis 𝒱
  have hv₀ : 𝒱 := Classical.arbitrary 𝒱
  obtain ⟨U, hUb, _⟩ := hb_basis.isOpen_iff.mp isOpen_univ hv₀ (Set.mem_univ hv₀)
  obtain ⟨E, hE_range⟩ := hb_cnt.exists_eq_range ⟨U, hUb⟩
  refine ⟨E, fun m ↦ hb_basis.isOpen (hE_range ▸ Set.mem_range_self m), ?_⟩
  exact BorelSpace.measurable_eq.trans (hE_range ▸ hb_basis.borel_eq_generateFrom)

private def boolFunEquivFinPow (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) :=
  (Fintype.equivFin (Fin k → Bool)).trans
    (finCongr (by simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]))

private def basisQuant {𝒱 : Type*} (E : ℕ → Set 𝒱) (k : ℕ) (v : 𝒱) :
    ULift.{u} (Fin (2 ^ k)) := by
  classical
  exact ULift.up (boolFunEquivFinPow k (fun i ↦ decide (v ∈ E i.1)))

private lemma measurable_basisQuant {𝒱 : Type*} [MeasurableSpace 𝒱] (E : ℕ → Set 𝒱)
    (hE : ∀ m, MeasurableSet (E m)) (k : ℕ) : Measurable (basisQuant.{u} E k) := by
  classical
  have hpi : Measurable fun (v : 𝒱) (i : Fin k) ↦ decide (v ∈ E i.1) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_to_countable' fun b ↦ ?_
    cases b
    · have hpre : (fun v : 𝒱 ↦ decide (v ∈ E i.1)) ⁻¹' {false} = (E i.1)ᶜ := by ext v; simp
      rw [hpre]; exact (hE i.1).compl
    · have hpre : (fun v : 𝒱 ↦ decide (v ∈ E i.1)) ⁻¹' {true} = E i.1 := by ext v; simp
      rw [hpre]; exact hE i.1
  have heq : basisQuant.{u} E k =
      (fun f : Fin k → Bool ↦ ULift.up (boolFunEquivFinPow k f)) ∘
        fun (v : 𝒱) (i : Fin k) ↦ decide (v ∈ E i.1) := rfl
  rw [heq]
  exact Measurable.of_discrete.comp hpi

private def quantProj {𝓧 𝓩 𝒱 : Type*} (E : ℕ → Set 𝒱) (k : ℕ) (w : 𝓩 × 𝓧 × 𝒱) :
    𝓩 × 𝓧 × ULift.{u} (Fin (2 ^ k)) :=
  (w.1, w.2.1, basisQuant.{u} E k w.2.2)

private lemma measurable_quantProj {𝓧 𝓩 𝒱 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    [MeasurableSpace 𝒱] (E : ℕ → Set 𝒱) (hE : ∀ m, MeasurableSet (E m)) (k : ℕ) :
    Measurable (quantProj.{u} (𝓧 := 𝓧) (𝓩 := 𝓩) E k) :=
  measurable_fst.prodMk
    (measurable_snd.fst.prodMk ((measurable_basisQuant E hE k).comp measurable_snd.snd))

private def quantFiltration {𝓧 𝓩 𝒱 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    [MeasurableSpace 𝒱] (E : ℕ → Set 𝒱) (hE : ∀ m, MeasurableSet (E m)) :
    Filtration ℕ (inferInstance : MeasurableSpace (𝓩 × 𝓧 × 𝒱)) where
  seq k := MeasurableSpace.comap (quantProj.{u} (𝓧 := 𝓧) (𝓩 := 𝓩) E k) inferInstance
  mono' k m hkm := by
    let trunc : ULift.{u} (Fin (2 ^ m)) → ULift.{u} (Fin (2 ^ k)) := fun x ↦
      ULift.up (boolFunEquivFinPow k fun i ↦ (boolFunEquivFinPow m).symm x.down (Fin.castLE hkm i))
    have hcomp : quantProj.{u} (𝓧 := 𝓧) (𝓩 := 𝓩) E k =
        (fun u : 𝓩 × 𝓧 × ULift.{u} (Fin (2 ^ m)) ↦ (u.1, u.2.1, trunc u.2.2)) ∘
          quantProj.{u} (𝓧 := 𝓧) (𝓩 := 𝓩) E m := by
      ext w <;> simp [quantProj, trunc, basisQuant]
    have hm_trunc : Measurable fun u : 𝓩 × 𝓧 × ULift.{u} (Fin (2 ^ m)) ↦
        (u.1, u.2.1, trunc u.2.2) :=
      measurable_fst.prodMk
        (measurable_snd.fst.prodMk ((Measurable.of_discrete (f := trunc)).comp measurable_snd.snd))
    dsimp only
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hm_trunc.comap_le
  le' k := (measurable_quantProj E hE k).comap_le

private lemma iSup_quantFiltration {𝓧 𝓩 𝒱 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    [MeasurableSpace 𝒱] (E : ℕ → Set 𝒱) (hE : ∀ m, MeasurableSet (E m))
    (hgen : (inferInstance : MeasurableSpace 𝒱) = MeasurableSpace.generateFrom (Set.range E)) :
    ⨆ k, (quantFiltration.{u} (𝓧 := 𝓧) (𝓩 := 𝓩) E hE k :
      MeasurableSpace (𝓩 × 𝓧 × 𝒱)) =
      (inferInstance : MeasurableSpace (𝓩 × 𝓧 × 𝒱)) := by
  let ℱ := quantFiltration.{u} (𝓧 := 𝓧) (𝓩 := 𝓩) E hE
  refine le_antisymm (iSup_le fun k ↦ ℱ.le k) ?_
  change Measurable[⨆ k, ℱ k, inferInstance] id
  have h0m : Measurable[ℱ 0, inferInstance] (quantProj.{u} (𝓧 := 𝓧) (𝓩 := 𝓩) E 0) :=
    measurable_iff_comap_le.mpr le_rfl
  have hZ : Measurable[⨆ k, ℱ k, inferInstance] (Prod.fst : 𝓩 × 𝓧 × 𝒱 → 𝓩) :=
    (measurable_fst.comp h0m).mono (le_iSup ℱ 0) le_rfl
  have hX : Measurable[⨆ k, ℱ k, inferInstance] (fun w : 𝓩 × 𝓧 × 𝒱 ↦ w.2.1) :=
    (measurable_snd.fst.comp h0m).mono (le_iSup ℱ 0) le_rfl
  have hle_V : (inferInstance : MeasurableSpace 𝒱).comap
      (fun w : 𝓩 × 𝓧 × 𝒱 ↦ w.2.2) ≤ ⨆ k, ℱ k := by
    classical
    rw [hgen, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    let pick : ULift.{u} (Fin (2 ^ (k + 1))) → Bool := fun x ↦
      (boolFunEquivFinPow (k + 1)).symm x.down ⟨k, Nat.lt_succ_self k⟩
    let S : Set (𝓩 × 𝓧 × ULift.{u} (Fin (2 ^ (k + 1)))) :=
      {u | pick u.2.2 = true}
    have hS : MeasurableSet S :=
      (measurableSet_singleton true).preimage
        ((Measurable.of_discrete (f := pick)).comp measurable_snd.snd)
    have hpre : (fun w : 𝓩 × 𝓧 × 𝒱 ↦ w.2.2) ⁻¹' (E k) =
        quantProj.{u} (𝓧 := 𝓧) (𝓩 := 𝓩) E (k + 1) ⁻¹' S := by
      ext w
      simp [S, pick, quantProj, basisQuant]
    rw [hpre]
    exact le_iSup ℱ (k + 1) _ ⟨S, hS, rfl⟩
  have hV : Measurable[⨆ k, ℱ k, inferInstance] (fun w : 𝓩 × 𝓧 × 𝒱 ↦ w.2.2) :=
    measurable_iff_comap_le.mpr hle_V
  exact hZ.prodMk (hX.prodMk hV)

end PolishFiltration

section MartingaleDensity

private def rnDensityReal {𝓧 𝓩 𝒱 : Type*} [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧]
    [Nonempty 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝒱] [StandardBorelSpace 𝒱] [Nonempty 𝒱]
    (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsProbabilityMeasure p] (w : 𝓩 × 𝓧 × 𝒱) : ℝ :=
  ((p.map fun q ↦ (slZ q, slX q, slV q)).rnDeriv (condDecoupledLaw slX slV slZ p) w).toReal

private def quantRnDensityReal {𝓧 𝓩 𝒱 : Type*} [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧]
    [Nonempty 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝒱] [StandardBorelSpace 𝒱] [Nonempty 𝒱]
    (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsProbabilityMeasure p] (E : ℕ → Set 𝒱) (k : ℕ)
    (u : 𝓩 × 𝓧 × ULift.{u} (Fin (2 ^ k))) : ℝ :=
  (((p.map fun q ↦ (slZ q, slX q, slV q)).map (quantProj.{u} E k)).rnDeriv
    ((condDecoupledLaw slX slV slZ p).map (quantProj.{u} E k)) u).toReal

private lemma integrable_rnDensityReal {𝓧 𝓩 𝒱 : Type*} [MeasurableSpace 𝓧]
    [StandardBorelSpace 𝓧] [Nonempty 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝒱]
    [StandardBorelSpace 𝒱] [Nonempty 𝒱]
    (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsProbabilityMeasure p] :
    Integrable (rnDensityReal p) (condDecoupledLaw slX slV slZ p) :=
  Measure.integrable_toReal_rnDeriv

private lemma withDensity_rnDensityReal {𝓧 𝓩 𝒱 : Type*} [MeasurableSpace 𝓧]
    [StandardBorelSpace 𝓧] [Nonempty 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝒱]
    [StandardBorelSpace 𝒱] [Nonempty 𝒱]
    {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)} [IsProbabilityMeasure p]
    (hac : p.map (fun q ↦ (slZ q, slX q, slV q)) ≪ condDecoupledLaw slX slV slZ p) :
    (condDecoupledLaw slX slV slZ p).withDensity (fun w ↦ ENNReal.ofReal (rnDensityReal p w)) =
      p.map (fun q ↦ (slZ q, slX q, slV q)) := by
  let p_zvx := p.map fun q ↦ (slZ q, slX q, slV q)
  let μ₀ := condDecoupledLaw slX slV slZ p
  have hae : (fun w ↦ ENNReal.ofReal (rnDensityReal p w)) =ᵐ[μ₀] p_zvx.rnDeriv μ₀ := by
    filter_upwards [Measure.rnDeriv_lt_top p_zvx μ₀] with w hw
    exact ENNReal.ofReal_toReal hw.ne
  rw [withDensity_congr_ae hae]
  exact Measure.withDensity_rnDeriv_eq p_zvx μ₀ hac

private lemma withDensity_quantRnDensityReal {𝓧 𝓩 𝒱 : Type*} [MeasurableSpace 𝓧]
    [StandardBorelSpace 𝓧] [Nonempty 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝒱]
    [StandardBorelSpace 𝒱] [Nonempty 𝒱]
    {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)} [IsProbabilityMeasure p]
    (hac : p.map (fun q ↦ (slZ q, slX q, slV q)) ≪ condDecoupledLaw slX slV slZ p)
    (E : ℕ → Set 𝒱) (hE : ∀ m, MeasurableSet (E m)) (k : ℕ) :
    ((condDecoupledLaw slX slV slZ p).map (quantProj.{u} E k)).withDensity
        (fun u ↦ ENNReal.ofReal (quantRnDensityReal.{u} p E k u)) =
      (p.map fun q ↦ (slZ q, slX q, slV q)).map (quantProj.{u} E k) := by
  let p_zvx := p.map fun q ↦ (slZ q, slX q, slV q)
  let μ₀ := condDecoupledLaw slX slV slZ p
  let πk := quantProj.{u} (𝓧 := 𝓧) (𝓩 := 𝓩) E k
  have hπk : Measurable πk := measurable_quantProj E hE k
  have hac_k : p_zvx.map πk ≪ μ₀.map πk := hac.map hπk
  have hae : (fun u ↦ ENNReal.ofReal (quantRnDensityReal.{u} p E k u)) =ᵐ[μ₀.map πk]
      (p_zvx.map πk).rnDeriv (μ₀.map πk) := by
    filter_upwards [Measure.rnDeriv_lt_top (p_zvx.map πk) (μ₀.map πk)] with u hu
    exact ENNReal.ofReal_toReal hu.ne
  rw [withDensity_congr_ae hae]
  exact Measure.withDensity_rnDeriv_eq (p_zvx.map πk) (μ₀.map πk) hac_k

private lemma quantRnDensityReal_comp_ae_eq_condExp {𝓧 𝓩 𝒱 : Type*} [MeasurableSpace 𝓧]
    [StandardBorelSpace 𝓧] [Nonempty 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝒱]
    [StandardBorelSpace 𝒱] [Nonempty 𝒱]
    {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)} [IsProbabilityMeasure p]
    (hac : p.map (fun q ↦ (slZ q, slX q, slV q)) ≪ condDecoupledLaw slX slV slZ p)
    (E : ℕ → Set 𝒱) (hE : ∀ m, MeasurableSet (E m)) (k : ℕ) :
    (quantRnDensityReal.{u} p E k ∘ quantProj.{u} E k) =ᵐ[condDecoupledLaw slX slV slZ p]
      (condDecoupledLaw slX slV slZ p)[rnDensityReal p | quantFiltration.{u} E hE k] := by
  let p_zvx := p.map fun q ↦ (slZ q, slX q, slV q)
  let μ₀ := condDecoupledLaw slX slV slZ p
  let ℱ := quantFiltration.{u} (𝓧 := 𝓧) (𝓩 := 𝓩) E hE
  let πk := quantProj.{u} (𝓧 := 𝓧) (𝓩 := 𝓩) E k
  have hπk : Measurable πk := measurable_quantProj E hE k
  have hg_meas : Measurable (quantRnDensityReal.{u} p E k) :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hg_int : Integrable (quantRnDensityReal.{u} p E k) (μ₀.map πk) :=
    Measure.integrable_toReal_rnDeriv
  have hcomp_int : Integrable (quantRnDensityReal.{u} p E k ∘ πk) μ₀ :=
    (integrable_map_measure hg_int.aestronglyMeasurable hπk.aemeasurable).mp hg_int
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k) (integrable_rnDensityReal p)
    (fun _ _ _ ↦ hcomp_int.integrableOn) ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩ _
    have hs_meas : MeasurableSet (πk ⁻¹' t) := hπk ht
    have hlhs_l : ∫⁻ w in πk ⁻¹' t, ENNReal.ofReal (quantRnDensityReal.{u} p E k (πk w)) ∂μ₀ =
        p_zvx (πk ⁻¹' t) := by
      have hind :
          (πk ⁻¹' t).indicator (fun w ↦ ENNReal.ofReal (quantRnDensityReal.{u} p E k (πk w))) =
            fun w ↦ t.indicator (fun u ↦ ENNReal.ofReal (quantRnDensityReal.{u} p E k u))
              (πk w) := by
        ext w; by_cases hw : πk w ∈ t <;> simp [hw]
      have hm_ind :
          Measurable (t.indicator fun u ↦ ENNReal.ofReal (quantRnDensityReal.{u} p E k u)) :=
        (hg_meas.ennreal_ofReal).indicator ht
      rw [← lintegral_indicator hs_meas, hind, ← lintegral_map hm_ind hπk, lintegral_indicator ht,
        ← withDensity_apply _ ht, withDensity_quantRnDensityReal hac E hE k,
        Measure.map_apply hπk ht]
    have hrhs_l : ∫⁻ w in πk ⁻¹' t, ENNReal.ofReal (rnDensityReal p w) ∂μ₀ = p_zvx (πk ⁻¹' t) := by
      rw [← withDensity_apply _ hs_meas, withDensity_rnDensityReal hac]
    have hL_eq : ENNReal.ofReal (∫ w in πk ⁻¹' t, (quantRnDensityReal.{u} p E k ∘ πk) w ∂μ₀) =
        p_zvx (πk ⁻¹' t) := by
      rw [ofReal_integral_eq_lintegral_ofReal hcomp_int.integrableOn
        (.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
      exact hlhs_l
    have hR_eq : ENNReal.ofReal (∫ w in πk ⁻¹' t, rnDensityReal p w ∂μ₀) = p_zvx (πk ⁻¹' t) := by
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_rnDensityReal p).integrableOn
        (.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
      exact hrhs_l
    have hL_nn : 0 ≤ ∫ w in πk ⁻¹' t, (quantRnDensityReal.{u} p E k ∘ πk) w ∂μ₀ :=
      setIntegral_nonneg hs_meas fun _ _ ↦ ENNReal.toReal_nonneg
    have hR_nn : 0 ≤ ∫ w in πk ⁻¹' t, rnDensityReal p w ∂μ₀ :=
      setIntegral_nonneg hs_meas fun _ _ ↦ ENNReal.toReal_nonneg
    exact (ENNReal.ofReal_eq_ofReal_iff hL_nn hR_nn).mp (hL_eq.trans hR_eq.symm)
  · have hπk_Fk : Measurable[ℱ k, inferInstance] πk :=
      measurable_iff_comap_le.mpr le_rfl
    exact (hg_meas.comp hπk_Fk).stronglyMeasurable.aestronglyMeasurable

private lemma tendsto_integral_abs_sub_rnDensityReal {𝓧 𝓩 𝒱 : Type*} [MeasurableSpace 𝓧]
    [StandardBorelSpace 𝓧] [Nonempty 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝒱]
    [StandardBorelSpace 𝒱] [Nonempty 𝒱]
    {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)} [IsProbabilityMeasure p]
    (hac : p.map (fun q ↦ (slZ q, slX q, slV q)) ≪ condDecoupledLaw slX slV slZ p)
    (E : ℕ → Set 𝒱) (hE : ∀ m, MeasurableSet (E m))
    (hgen : (inferInstance : MeasurableSpace 𝒱) = MeasurableSpace.generateFrom (Set.range E)) :
    Tendsto (fun k ↦ ∫ w, |quantRnDensityReal.{u} p E k (quantProj.{u} E k w) -
      rnDensityReal p w| ∂(condDecoupledLaw slX slV slZ p)) atTop (𝓝 0) := by
  let μ₀ := condDecoupledLaw slX slV slZ p
  let ℱ := quantFiltration.{u} (𝓧 := 𝓧) (𝓩 := 𝓩) E hE
  have hiSup : ⨆ k, (ℱ k : MeasurableSpace (𝓩 × 𝓧 × 𝒱)) =
      (inferInstance : MeasurableSpace (𝓩 × 𝓧 × 𝒱)) :=
    iSup_quantFiltration E hE hgen
  have hmeas_h : Measurable (rnDensityReal p) := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hsm : StronglyMeasurable[⨆ k, ℱ k] (rnDensityReal p) := by
    rw [hiSup]
    exact hmeas_h.stronglyMeasurable
  have hl1 : Tendsto (fun k ↦ eLpNorm (μ₀[rnDensityReal p | ℱ k] - rnDensityReal p) 1 μ₀)
      atTop (𝓝 0) :=
    (integrable_rnDensityReal p).tendsto_eLpNorm_condExp hsm
  have hl1' : Tendsto (fun k ↦ eLpNorm
      ((quantRnDensityReal.{u} p E k ∘ quantProj.{u} E k) - rnDensityReal p) 1 μ₀)
      atTop (𝓝 0) := by
    refine hl1.congr fun k ↦ eLpNorm_congr_ae ?_
    filter_upwards [quantRnDensityReal_comp_ae_eq_condExp hac E hE k] with w hw
    exact congrArg (· - rnDensityReal p w) hw.symm
  have hreal_ten : Tendsto (fun k ↦ (eLpNorm
      ((quantRnDensityReal.{u} p E k ∘ quantProj.{u} E k) - rnDensityReal p) 1 μ₀).toReal)
      atTop (𝓝 0) := by
    change Tendsto (ENNReal.toReal ∘ fun k ↦ eLpNorm
      ((quantRnDensityReal.{u} p E k ∘ quantProj.{u} E k) - rnDensityReal p) 1 μ₀) atTop (𝓝 0)
    simpa only [ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl1'
  refine hreal_ten.congr fun k ↦ ?_
  have hπk : Measurable (quantProj.{u} (𝓧 := 𝓧) (𝓩 := 𝓩) E k) := measurable_quantProj E hE k
  have hg_meas : Measurable (quantRnDensityReal.{u} p E k) :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hg_int : Integrable (quantRnDensityReal.{u} p E k) (μ₀.map (quantProj.{u} E k)) :=
    Measure.integrable_toReal_rnDeriv
  have hcomp_int : Integrable (quantRnDensityReal.{u} p E k ∘ quantProj.{u} E k) μ₀ :=
    (integrable_map_measure hg_int.aestronglyMeasurable hπk.aemeasurable).mp hg_int
  have hdiff_int : Integrable
      ((quantRnDensityReal.{u} p E k ∘ quantProj.{u} E k) - rnDensityReal p) μ₀ :=
    hcomp_int.sub (integrable_rnDensityReal p)
  rw [eLpNorm_one_eq_lintegral_eNorm hdiff_int.aestronglyMeasurable]
  have hpw : (fun w ↦ ‖((quantRnDensityReal.{u} p E k ∘ quantProj.{u} E k) -
      rnDensityReal p) w‖ₑ) =
      fun w ↦ ENNReal.ofReal |(quantRnDensityReal.{u} p E k ∘ quantProj.{u} E k -
        rnDensityReal p) w| := by
    ext w
    exact Real.eNorm_eq_ofReal_abs _
  rw [hpw, ← ofReal_integral_eq_lintegral_ofReal hdiff_int.abs (.of_forall fun _ ↦ abs_nonneg _)]
  exact ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)

end MartingaleDensity

section QuantizedLaw

private lemma condMutualInfoRV_eq_of_map_eq {Ω₁ Ω₂ α β γ : Type*}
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

private lemma map_prodMap_compProd_comap_id' {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) [SFinite μ] (κ : Kernel β γ) [IsSFiniteKernel κ]
    {φ : α → β} (hφ : Measurable φ) :
    (μ ⊗ₘ (κ.comap φ hφ)).map (Prod.map φ id) = (μ.map φ) ⊗ₘ κ := by
  ext s hs
  rw [Measure.map_apply (hφ.prodMap measurable_id) hs, Measure.compProd_apply hs,
    Measure.compProd_apply ((hφ.prodMap measurable_id) hs),
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hφ]
  exact lintegral_congr fun a ↦ by rw [Kernel.comap_apply]; rfl

private def quantLawProdEquiv (𝓧 𝓩 𝒱' : Type*)
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝒱'] :
    (𝓧 × 𝓩 × 𝒱') × 𝓧 ≃ᵐ 𝓧 × 𝓩 × 𝒱' × 𝓧 where
  toFun w := (w.1.1, w.1.2.1, w.1.2.2, w.2)
  invFun r := ((r.1, r.2.1, r.2.2.1), r.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
      (measurable_fst.snd.snd.prodMk measurable_snd))
  measurable_invFun :=
    (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)).prodMk
      measurable_snd.snd.snd

private def quantizedLaw {𝓧 𝓩 𝒱 : Type*} [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧]
    [Nonempty 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝒱]
    (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsProbabilityMeasure p] (E : ℕ → Set 𝒱) (k : ℕ) :
    Measure (𝓧 × 𝓩 × ULift.{u} (Fin (2 ^ k)) × 𝓧) :=
  let q := basisQuant.{u} E k
  let p_XZVk : Measure (𝓧 × 𝓩 × ULift.{u} (Fin (2 ^ k))) :=
    p.map fun r ↦ (slX r, slZ r, q (slV r))
  let κY_k : Kernel (𝓧 × 𝓩 × ULift.{u} (Fin (2 ^ k))) 𝓧 :=
    (condDistrib slY (fun r ↦ (slZ r, q (slV r))) p).comap
      (fun xzv : 𝓧 × 𝓩 × ULift.{u} (Fin (2 ^ k)) ↦ (xzv.2.1, xzv.2.2))
      (measurable_snd.fst.prodMk measurable_snd.snd)
  (p_XZVk ⊗ₘ κY_k).map (quantLawProdEquiv 𝓧 𝓩 (ULift.{u} (Fin (2 ^ k))))

private lemma isProbabilityMeasure_quantizedLaw {𝓧 𝓩 𝒱 : Type*} [MeasurableSpace 𝓧]
    [StandardBorelSpace 𝓧] [Nonempty 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝒱]
    (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsProbabilityMeasure p]
    (E : ℕ → Set 𝒱) (hE : ∀ m, MeasurableSet (E m)) (k : ℕ) :
    IsProbabilityMeasure (quantizedLaw.{u} p E k) := by
  have hq : Measurable (basisQuant.{u} E k) := measurable_basisQuant E hE k
  have hm_xzv : Measurable fun r : 𝓧 × 𝓩 × 𝒱 × 𝓧 ↦
      (slX r, slZ r, basisQuant.{u} E k (slV r)) :=
    measurable_slX.prodMk (measurable_slZ.prodMk (hq.comp measurable_slV))
  have hp_xzvk : IsProbabilityMeasure (p.map fun r ↦ (slX r, slZ r, basisQuant.{u} E k (slV r))) :=
    ⟨by rw [Measure.map_apply hm_xzv .univ, preimage_univ, measure_univ]⟩
  rw [quantizedLaw]
  exact ⟨by rw [Measure.map_apply
    (quantLawProdEquiv 𝓧 𝓩 (ULift.{u} (Fin (2 ^ k)))).measurable .univ,
    preimage_univ, measure_univ]⟩

private lemma quantizedLaw_map_XZV {𝓧 𝓩 𝒱 : Type*} [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧]
    [Nonempty 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝒱]
    (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsProbabilityMeasure p]
    (E : ℕ → Set 𝒱) (hE : ∀ m, MeasurableSet (E m)) (k : ℕ) :
    (quantizedLaw.{u} p E k).map (fun r ↦ (slX r, slZ r, slV r)) =
      p.map (fun r ↦ (slX r, slZ r, basisQuant.{u} E k (slV r))) := by
  have hq : Measurable (basisQuant.{u} E k) := measurable_basisQuant E hE k
  have hm_xzv : Measurable fun r : 𝓧 × 𝓩 × 𝒱 × 𝓧 ↦
      (slX r, slZ r, basisQuant.{u} E k (slV r)) :=
    measurable_slX.prodMk (measurable_slZ.prodMk (hq.comp measurable_slV))
  have hp_xzvk : IsProbabilityMeasure (p.map fun r ↦ (slX r, slZ r, basisQuant.{u} E k (slV r))) :=
    ⟨by rw [Measure.map_apply hm_xzv .univ, preimage_univ, measure_univ]⟩
  have hm_out : Measurable
      (fun r : 𝓧 × 𝓩 × ULift.{u} (Fin (2 ^ k)) × 𝓧 ↦ (slX r, slZ r, slV r)) :=
    measurable_slX.prodMk (measurable_slZ.prodMk measurable_slV)
  rw [quantizedLaw, Measure.map_map hm_out
    (quantLawProdEquiv 𝓧 𝓩 (ULift.{u} (Fin (2 ^ k)))).measurable]
  have hcomp : (fun r : 𝓧 × 𝓩 × ULift.{u} (Fin (2 ^ k)) × 𝓧 ↦ (slX r, slZ r, slV r)) ∘
      quantLawProdEquiv 𝓧 𝓩 (ULift.{u} (Fin (2 ^ k))) = Prod.fst := by
    ext w <;> simp [quantLawProdEquiv]
  rw [hcomp]
  exact Measure.fst_compProd _ _

private lemma quantizedLaw_map_ZVY {𝓧 𝓩 𝒱 : Type*} [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧]
    [Nonempty 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝒱]
    (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsProbabilityMeasure p]
    (E : ℕ → Set 𝒱) (hE : ∀ m, MeasurableSet (E m)) (k : ℕ) :
    (quantizedLaw.{u} p E k).map (fun r ↦ ((slZ r, slV r), slY r)) =
      p.map (fun r ↦ ((slZ r, basisQuant.{u} E k (slV r)), slY r)) := by
  have hq : Measurable (basisQuant.{u} E k) := measurable_basisQuant E hE k
  let q := basisQuant.{u} E k
  let φ : 𝓧 × 𝓩 × ULift.{u} (Fin (2 ^ k)) → 𝓩 × ULift.{u} (Fin (2 ^ k)) :=
    fun xzv ↦ (xzv.2.1, xzv.2.2)
  have hφ : Measurable φ := measurable_snd.fst.prodMk measurable_snd.snd
  have hm_xzv : Measurable fun r : 𝓧 × 𝓩 × 𝒱 × 𝓧 ↦ (slX r, slZ r, q (slV r)) :=
    measurable_slX.prodMk (measurable_slZ.prodMk (hq.comp measurable_slV))
  have hp_xzvk : IsProbabilityMeasure (p.map fun r ↦ (slX r, slZ r, q (slV r))) :=
    ⟨by rw [Measure.map_apply hm_xzv .univ, preimage_univ, measure_univ]⟩
  have hm_out : Measurable
      (fun r : 𝓧 × 𝓩 × ULift.{u} (Fin (2 ^ k)) × 𝓧 ↦ ((slZ r, slV r), slY r)) :=
    (measurable_slZ.prodMk measurable_slV).prodMk measurable_slY
  rw [quantizedLaw, Measure.map_map hm_out
    (quantLawProdEquiv 𝓧 𝓩 (ULift.{u} (Fin (2 ^ k)))).measurable]
  have hcomp : ((fun r ↦ ((slZ r, slV r), slY r)) ∘
      quantLawProdEquiv 𝓧 𝓩 (ULift.{u} (Fin (2 ^ k)))) = Prod.map φ id := by
    ext w <;> simp [φ, quantLawProdEquiv]
  rw [hcomp, map_prodMap_compProd_comap_id']
  have hmap_zv : (p.map fun r ↦ (slX r, slZ r, q (slV r))).map φ =
      p.map fun r ↦ (slZ r, q (slV r)) := by
    rw [Measure.map_map hφ hm_xzv]
    refine Measure.map_congr (.of_forall fun r ↦ by simp [φ])
  rw [hmap_zv]
  exact compProd_map_condDistrib (measurable_slZ.prodMk (hq.comp measurable_slV)).aemeasurable
    measurable_slY.aemeasurable

private lemma inSingleLetterDomainD_quantizedLaw {𝓧 𝓩 𝒱 : Type*}
    [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    [MeasurableSpace 𝒱] [StandardBorelSpace 𝒱] [Nonempty 𝒱]
    {pXZ : Measure (𝓧 × 𝓩)} {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)} [IsProbabilityMeasure p]
    (hp : InSingleLetterDomainD pXZ 𝒱 p)
    (E : ℕ → Set 𝒱) (hE : ∀ m, MeasurableSet (E m)) (k : ℕ) :
    InSingleLetterDomainD pXZ (ULift.{u} (Fin (2 ^ k))) (quantizedLaw.{u} p E k) := by
  let pq := quantizedLaw.{u} p E k
  let q := basisQuant.{u} E k
  have hq : Measurable q := measurable_basisQuant E hE k
  have hm_xzv : Measurable fun r : 𝓧 × 𝓩 × 𝒱 × 𝓧 ↦ (slX r, slZ r, q (slV r)) :=
    measurable_slX.prodMk (measurable_slZ.prodMk (hq.comp measurable_slV))
  have hpq : IsProbabilityMeasure pq := isProbabilityMeasure_quantizedLaw p E hE k
  have hXZV : pq.map (fun r ↦ (slX r, slZ r, slV r)) =
      p.map (fun r ↦ (slX r, slZ r, q (slV r))) :=
    quantizedLaw_map_XZV p E hE k
  have hXZ : pq.map (fun r ↦ (slX r, slZ r)) = pXZ := by
    have h1 : (fun r : 𝓧 × 𝓩 × ULift.{u} (Fin (2 ^ k)) × 𝓧 ↦ (slX r, slZ r)) =
        (fun w : 𝓧 × 𝓩 × ULift.{u} (Fin (2 ^ k)) ↦ (w.1, w.2.1)) ∘
          fun r ↦ (slX r, slZ r, slV r) := rfl
    rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), hXZV,
      Measure.map_map (by fun_prop) hm_xzv]
    have hcomp_xz : ((fun w : 𝓧 × 𝓩 × ULift.{u} (Fin (2 ^ k)) ↦ (w.1, w.2.1)) ∘
        fun r ↦ (slX r, slZ r, q (slV r))) = fun r ↦ (slX r, slZ r) := rfl
    rw [hcomp_xz]
    exact hp.map_XZ
  have hY : pq.map slY = pXZ.fst := by
    have h1 : (slY : 𝓧 × 𝓩 × ULift.{u} (Fin (2 ^ k)) × 𝓧 → 𝓧) =
        Prod.snd ∘ fun r ↦ ((slZ r, slV r), slY r) := rfl
    have hm_zvy : Measurable fun r : 𝓧 × 𝓩 × 𝒱 × 𝓧 ↦ ((slZ r, q (slV r)), slY r) :=
      (measurable_slZ.prodMk (hq.comp measurable_slV)).prodMk measurable_slY
    rw [h1, ← Measure.map_map measurable_snd (by fun_prop), quantizedLaw_map_ZVY p E hE k,
      Measure.map_map measurable_snd hm_zvy]
    exact hp.map_Y
  have hZXV : slZ ⟂ᵢ[slX, measurable_slX; pq] slV := by
    refine (condIndepFun_slZ_slV_slX_iff_condMutualInfoRV_eq_zero pq).mpr ?_
    rw [condMutualInfoRV_eq_of_map_eq (X₁ := slZ) (Y₁ := slV) (Z₁ := slX) (P₁ := pq)
      (X₂ := slZ) (Y₂ := q ∘ slV) (Z₂ := slX) (P₂ := p) hXZV]
    have hle := condMutualInfoRV_comp_le (P := p) measurable_slZ.aemeasurable
      measurable_slV.aemeasurable measurable_slX.aemeasurable measurable_id hq
    have h0 : condMutualInfoRV slZ slV slX p = 0 :=
      (condIndepFun_slZ_slV_slX_iff_condMutualInfoRV_eq_zero p).mp hp.markov_ZXV
    rw [h0] at hle
    exact le_antisymm hle bot_le
  have hXZVY : slX ⟂ᵢ[(fun r ↦ (slZ r, slV r)),
      (measurable_slZ.prodMk measurable_slV); pq] slY := by
    let κY_k := condDistrib slY (fun r ↦ (slZ r, q (slV r))) p
    let ψ : 𝓧 × 𝓩 × ULift.{u} (Fin (2 ^ k)) → (𝓩 × ULift.{u} (Fin (2 ^ k))) × 𝓧 :=
      fun xzv ↦ ((xzv.2.1, xzv.2.2), xzv.1)
    have hψ : Measurable ψ := (measurable_snd.fst.prodMk measurable_snd.snd).prodMk measurable_fst
    have hp_xzvk : IsProbabilityMeasure (p.map fun r ↦ (slX r, slZ r, q (slV r))) :=
      ⟨by rw [Measure.map_apply hm_xzv .univ, preimage_univ, measure_univ]⟩
    have hjoint : pq.map (fun r ↦ (((slZ r, slV r), slX r), slY r)) =
        (pq.map (fun r ↦ ((slZ r, slV r), slX r))) ⊗ₘ (κY_k.prodMkRight 𝓧) := by
      have hm1 : pq.map (fun r ↦ (((slZ r, slV r), slX r), slY r)) =
          ((p.map fun r ↦ (slX r, slZ r, q (slV r))) ⊗ₘ
            ((κY_k.prodMkRight 𝓧).comap ψ hψ)).map (Prod.map ψ id) := by
        rw [show pq = ((p.map fun r ↦ (slX r, slZ r, q (slV r))) ⊗ₘ
          (κY_k.comap (fun xzv ↦ (xzv.2.1, xzv.2.2))
            (measurable_snd.fst.prodMk measurable_snd.snd))).map
          (quantLawProdEquiv 𝓧 𝓩 (ULift.{u} (Fin (2 ^ k)))) from rfl,
          Measure.map_map (by fun_prop)
            (quantLawProdEquiv 𝓧 𝓩 (ULift.{u} (Fin (2 ^ k)))).measurable]
        have hcongr_k : (κY_k.comap (fun xzv ↦ (xzv.2.1, xzv.2.2))
            (measurable_snd.fst.prodMk measurable_snd.snd)) =
            (κY_k.prodMkRight 𝓧).comap ψ hψ := by
          ext x s hs
          rw [Kernel.comap_apply, Kernel.comap_apply, Kernel.prodMkRight_apply]
        rw [hcongr_k]
        refine Measure.map_congr (.of_forall fun w ↦ ?_)
        simp [quantLawProdEquiv, ψ, Prod.map]
      have hm2 : (p.map fun r ↦ (slX r, slZ r, q (slV r))).map ψ =
          pq.map (fun r ↦ ((slZ r, slV r), slX r)) := by
        rw [← hXZV, Measure.map_map hψ (by fun_prop)]
        refine Measure.map_congr (.of_forall fun r ↦ ?_)
        simp [ψ]
      rw [hm1, map_prodMap_compProd_comap_id', hm2]
    have hcond_zx : condDistrib slY (fun r ↦ ((slZ r, slV r), slX r)) pq =ᵐ[
        pq.map fun r ↦ ((slZ r, slV r), slX r)] κY_k.prodMkRight 𝓧 :=
      condDistrib_ae_eq_of_measure_eq_compProd
        ((measurable_slZ.prodMk measurable_slV).prodMk measurable_slX).aemeasurable
        measurable_slY.aemeasurable hjoint
    have hcond_z : condDistrib slY (fun r ↦ (slZ r, slV r)) pq =ᵐ[
        pq.map fun r ↦ (slZ r, slV r)] κY_k := by
      have hm_zvy : Measurable fun r : 𝓧 × 𝓩 × 𝒱 × 𝓧 ↦ ((slZ r, q (slV r)), slY r) :=
        (measurable_slZ.prodMk (hq.comp measurable_slV)).prodMk measurable_slY
      have hjoint_z : pq.map (fun r ↦ ((slZ r, slV r), slY r)) =
          (pq.map fun r ↦ (slZ r, slV r)) ⊗ₘ κY_k := by
        have hzv : pq.map (fun r ↦ (slZ r, slV r)) = p.map fun r ↦ (slZ r, q (slV r)) := by
          rw [show (fun r : 𝓧 × 𝓩 × ULift.{u} (Fin (2 ^ k)) × 𝓧 ↦ (slZ r, slV r)) =
              Prod.fst ∘ fun r ↦ ((slZ r, slV r), slY r) from rfl,
            ← Measure.map_map measurable_fst (by fun_prop), quantizedLaw_map_ZVY p E hE k,
            Measure.map_map measurable_fst hm_zvy]
          rfl
        rw [quantizedLaw_map_ZVY p E hE k, hzv]
        exact (compProd_map_condDistrib
          (measurable_slZ.prodMk (hq.comp measurable_slV)).aemeasurable
          measurable_slY.aemeasurable).symm
      exact condDistrib_ae_eq_of_measure_eq_compProd
        (measurable_slZ.prodMk measurable_slV).aemeasurable measurable_slY.aemeasurable hjoint_z
    have hqmp : QuasiMeasurePreserving Prod.fst (pq.map fun r ↦ ((slZ r, slV r), slX r))
        (pq.map fun r ↦ (slZ r, slV r)) :=
      ⟨measurable_fst.aemeasurable, Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ by
        rw [Measure.map_map measurable_fst ((measurable_slZ.prodMk measurable_slV).prodMk
          measurable_slX)]; exact hs0⟩
    have hprodMk : (condDistrib slY (fun r ↦ (slZ r, slV r)) pq).prodMkRight 𝓧 =ᵐ[
        pq.map fun r ↦ ((slZ r, slV r), slX r)] κY_k.prodMkRight 𝓧 := by
      filter_upwards [hqmp.ae hcond_z] with u hu
      rw [Kernel.prodMkRight_apply, Kernel.prodMkRight_apply, hu]
    exact (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight measurable_slY measurable_slX
      (measurable_slZ.prodMk measurable_slV)).mpr (hcond_zx.trans hprodMk.symm)
  have hmi_zv : mutualInfoRV slZ slV pq ≠ ∞ := by
    rw [mutualInfoRV_def]
    exact mutualInfo_ne_top_of_finite_right _
  rw [inSingleLetterDomainD_iff]
  exact ⟨hpq, hXZ, hY, hZXV, hXZVY, hmi_zv⟩

private lemma condMutualInfoRV_quantizedLaw_le {𝓧 𝓩 𝒱 : Type*}
    [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [MeasurableSpace 𝓩]
    [MeasurableSpace 𝒱] [StandardBorelSpace 𝒱] [Nonempty 𝒱]
    (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsProbabilityMeasure p]
    (E : ℕ → Set 𝒱) (hE : ∀ m, MeasurableSet (E m)) (k : ℕ) :
    let pq := quantizedLaw.{u} p E k
    have : IsProbabilityMeasure pq := isProbabilityMeasure_quantizedLaw p E hE k
    condMutualInfoRV slX slV slZ pq ≤ condMutualInfoRV slX slV slZ p := by
  intro pq hpq
  have hq : Measurable (basisQuant.{u} E k) := measurable_basisQuant E hE k
  have hm_xzv : Measurable fun r : 𝓧 × 𝓩 × 𝒱 × 𝓧 ↦
      (slX r, slZ r, basisQuant.{u} E k (slV r)) :=
    measurable_slX.prodMk (measurable_slZ.prodMk (hq.comp measurable_slV))
  have hmap : pq.map (fun r ↦ (slZ r, (slX r, slV r))) =
      p.map (fun r ↦ (slZ r, (slX r, basisQuant.{u} E k (slV r)))) := by
    have heq : pq.map (fun r ↦ (slX r, slZ r, slV r)) =
        p.map (fun r ↦ (slX r, slZ r, basisQuant.{u} E k (slV r))) :=
      quantizedLaw_map_XZV p E hE k
    let rot : 𝓧 × 𝓩 × ULift.{u} (Fin (2 ^ k)) → 𝓩 × 𝓧 × ULift.{u} (Fin (2 ^ k)) :=
      fun w ↦ (w.2.1, (w.1, w.2.2))
    rw [show (fun r ↦ (slZ r, (slX r, slV r))) = rot ∘ fun r ↦ (slX r, slZ r, slV r) from rfl,
      show (fun r ↦ (slZ r, (slX r, basisQuant.{u} E k (slV r)))) =
        rot ∘ fun r ↦ (slX r, slZ r, basisQuant.{u} E k (slV r)) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) hm_xzv, heq]
  rw [condMutualInfoRV_eq_of_map_eq hmap]
  exact condMutualInfoRV_comp_le (P := p) measurable_slX.aemeasurable measurable_slV.aemeasurable
    measurable_slZ.aemeasurable measurable_id hq

private lemma mutualInfoRV_slY_slV_quantizedLaw_le {𝓧 𝓩 𝒱 : Type*}
    [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝒱]
    (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsProbabilityMeasure p]
    (E : ℕ → Set 𝒱) (hE : ∀ m, MeasurableSet (E m)) (k : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    let pq := quantizedLaw.{u} p E k
    mutualInfoRV slY slV pq ≤
      ENNReal.ofReal ((R + (k : ℝ)) * Real.log 2) + mutualInfoRV slZ slV pq := by
  intro pq
  have hpq : IsProbabilityMeasure pq := isProbabilityMeasure_quantizedLaw p E hE k
  have h1 : mutualInfoRV slY slV pq ≤
      ENNReal.ofReal (Real.log (Fintype.card (ULift.{u} (Fin (2 ^ k))))) := by
    rw [mutualInfoRV_def]
    exact mutualInfo_le_log_card _
  have hcard : (Fintype.card (ULift.{u} (Fin (2 ^ k))) : ℝ) = (2 : ℝ) ^ k := by
    simp [Fintype.card_ulift, Fintype.card_fin]
  have h2 : Real.log (Fintype.card (ULift.{u} (Fin (2 ^ k)))) ≤ (R + (k : ℝ)) * Real.log 2 := by
    rw [hcard, Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg one_le_two)
  exact (h1.trans (ENNReal.ofReal_le_ofReal h2)).trans le_self_add

end QuantizedLaw

section QuantizedTV

private lemma withDensity_compProd_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] (κ : Kernel α β) [IsSFiniteKernel κ]
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    (μ ⊗ₘ κ).withDensity (fun u ↦ f u.1) = (μ.withDensity f) ⊗ₘ κ := by
  ext s hs
  rw [withDensity_apply _ hs, ← lintegral_indicator hs]
  change ∫⁻ a, s.indicator (f ∘ Prod.fst) a ∂(μ ⊗ₘ κ) = (μ.withDensity f ⊗ₘ κ) s
  rw [Measure.lintegral_compProd ((hf.comp measurable_fst).indicator hs),
    Measure.compProd_apply hs, lintegral_withDensity_eq_lintegral_mul _ hf
      (Kernel.measurable_kernel_prodMk_left hs)]
  refine lintegral_congr fun a ↦ ?_
  have hm_ind_a : Measurable ((Prod.mk a ⁻¹' s).indicator fun _ : β ↦ (1 : ℝ≥0∞)) :=
    measurable_const.indicator (measurable_prodMk_left hs)
  have hind : (fun b ↦ s.indicator (f ∘ Prod.fst) (a, b)) =
      fun b ↦ f a * (Prod.mk a ⁻¹' s).indicator (fun _ : β ↦ (1 : ℝ≥0∞)) b := by
    ext b; by_cases hb : (a, b) ∈ s <;> simp [hb]
  rw [hind, lintegral_const_mul _ hm_ind_a, lintegral_indicator (measurable_prodMk_left hs),
    setLIntegral_one]
  rfl

private lemma map_projXY_withDensity_rnDensityReal {𝓧 𝓩 𝒱 : Type*}
    [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩]
    [MeasurableSpace 𝒱] [StandardBorelSpace 𝒱] [Nonempty 𝒱]
    {pXZ : Measure (𝓧 × 𝓩)} {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)} [IsProbabilityMeasure p]
    (hp : InSingleLetterDomainD pXZ 𝒱 p)
    (hac : p.map (fun q ↦ (slZ q, slX q, slV q)) ≪ condDecoupledLaw slX slV slZ p) :
    let μ₀ := condDecoupledLaw slX slV slZ p
    let κY : Kernel (𝓩 × 𝓧 × 𝒱) 𝓧 :=
      (condDistrib slY (fun q ↦ (slZ q, slV q)) p).comap
        (fun w : 𝓩 × 𝓧 × 𝒱 ↦ (w.1, w.2.2)) (measurable_fst.prodMk measurable_snd.snd)
    let μ₁ : Measure ((𝓩 × 𝓧 × 𝒱) × 𝓧) := μ₀ ⊗ₘ κY
    (μ₁.withDensity fun u ↦ ENNReal.ofReal (rnDensityReal p u.1)).map
        (fun u : (𝓩 × 𝓧 × 𝒱) × 𝓧 ↦ (u.1.2.1, u.2)) =
      p.map (fun q ↦ (slX q, slY q)) := by
  intro μ₀ κY μ₁
  let p_zvx := p.map fun q ↦ (slZ q, slX q, slV q)
  have hf_meas : Measurable fun w ↦ ENNReal.ofReal (rnDensityReal p w) :=
    ((Measure.measurable_rnDeriv _ _).ennreal_toReal).ennreal_ofReal
  have hp_zvx : μ₀.withDensity (fun w ↦ ENNReal.ofReal (rnDensityReal p w)) = p_zvx :=
    withDensity_rnDensityReal hac
  have hwd : μ₁.withDensity (fun u ↦ ENNReal.ofReal (rnDensityReal p u.1)) = p_zvx ⊗ₘ κY := by
    rw [show μ₁ = μ₀ ⊗ₘ κY from rfl, withDensity_compProd_fst μ₀ κY hf_meas, hp_zvx]
  have hmarkov : p.map (fun q ↦ ((slZ q, slX q, slV q), slY q)) = p_zvx ⊗ₘ κY := by
    have hZVX_Y := (condDistrib_ae_eq_iff_measure_eq_compProd
      ((measurable_slZ.prodMk measurable_slV).prodMk measurable_slX).aemeasurable
      measurable_slY.aemeasurable _).mp
      ((condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight measurable_slY measurable_slX
        (measurable_slZ.prodMk measurable_slV)).mp hp.markov_XZVY)
    let φ : (𝓩 × 𝒱) × 𝓧 → 𝓩 × 𝓧 × 𝒱 := fun q ↦ (q.1.1, q.2, q.1.2)
    have hφ : Measurable φ := by fun_prop
    have hcomap : (condDistrib slY (fun q ↦ (slZ q, slV q)) p).prodMkRight 𝓧 =
        κY.comap φ hφ := by
      ext q s hs; rw [Kernel.prodMkRight_apply, Kernel.comap_apply, Kernel.comap_apply]
    have hmL : p.map (fun q ↦ ((slZ q, slX q, slV q), slY q)) =
        (p.map fun q ↦ (((slZ q, slV q), slX q), slY q)).map (Prod.map φ id) := by
      rw [Measure.map_map (hφ.prodMap measurable_id) (by fun_prop)]; rfl
    have hmR : (p.map fun q ↦ ((slZ q, slV q), slX q)).map φ = p_zvx := by
      rw [Measure.map_map hφ (by fun_prop)]; rfl
    rw [hmL, hZVX_Y, hcomap, map_prodMap_compProd_comap_id', hmR]
  rw [hwd, ← hmarkov, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private lemma condDistrib_quant_partition_ae_eq {𝓧 𝓩 𝒱 : Type*}
    [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝒱] [StandardBorelSpace 𝒱] [Nonempty 𝒱]
    (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsProbabilityMeasure p]
    (E : ℕ → Set 𝒱) (hE : ∀ m, MeasurableSet (E m)) (k : ℕ)
    {B : Set 𝓧} (hB : MeasurableSet B) :
    let q := basisQuant.{u} E k
    let κY := condDistrib slY (fun r ↦ (slZ r, slV r)) p
    let κY_k := condDistrib slY (fun r ↦ (slZ r, q (slV r))) p
    ∀ᵐ z ∂(p.map slZ), ∀ b : ULift.{u} (Fin (2 ^ k)),
      ∫⁻ v in q ⁻¹' {b}, κY (z, v) B ∂(condDistrib slV slZ p z) =
        condDistrib (q ∘ slV) slZ p z {b} * κY_k (z, b) B := by
  classical
  intro q κY κY_k
  have hq : Measurable q := measurable_basisQuant E hE k
  rw [ae_all_iff]
  intro b
  let f : 𝓩 → ℝ≥0∞ := fun z ↦ ∫⁻ v in q ⁻¹' {b}, κY (z, v) B ∂(condDistrib slV slZ p z)
  let g : 𝓩 → ℝ≥0∞ := fun z ↦ condDistrib (q ∘ slV) slZ p z {b} * κY_k (z, b) B
  have hf_meas : Measurable f := by
    have heq : f = fun z ↦ ∫⁻ v, (q ⁻¹' {b}).indicator (fun v ↦ κY (z, v) B) v
        ∂(condDistrib slV slZ p z) := by
      ext z; rw [lintegral_indicator (hq (measurableSet_singleton b))]
    have hker : Measurable (Function.uncurry fun (z : 𝓩) (v : 𝒱) ↦
        (q ⁻¹' {b}).indicator (fun v ↦ κY (z, v) B) v) := by
      have hpw : (Function.uncurry fun (z : 𝓩) (v : 𝒱) ↦
          (q ⁻¹' {b}).indicator (fun v ↦ κY (z, v) B) v) =
          (Set.univ ×ˢ (q ⁻¹' {b})).indicator (fun zv : 𝓩 × 𝒱 ↦ κY zv B) := by
        ext ⟨z, v⟩; by_cases hv : v ∈ q ⁻¹' {b} <;> simp [hv]
      rw [hpw]
      exact (Kernel.measurable_coe κY hB).indicator
        (MeasurableSet.univ.prod (hq (measurableSet_singleton b)))
    rw [heq]
    exact Measurable.lintegral_kernel_prod_right hker
  have hg_meas : Measurable g :=
    (Kernel.measurable_coe _ (measurableSet_singleton b)).mul
      ((Kernel.measurable_coe κY_k hB).comp (measurable_id.prodMk measurable_const))
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hf_meas hg_meas fun S hS _ ↦ ?_
  have hq_pre : MeasurableSet (q ⁻¹' {b}) := hq (measurableSet_singleton b)
  have hL : ∫⁻ z in S, f z ∂(p.map slZ) =
      p {r | slZ r ∈ S ∧ q (slV r) = b ∧ slY r ∈ B} := by
    have hcomp_zv : (p.map slZ) ⊗ₘ condDistrib slV slZ p = p.map fun r ↦ (slZ r, slV r) :=
      compProd_map_condDistrib measurable_slZ.aemeasurable measurable_slV.aemeasurable
    have hcomp_zvy : (p.map fun r ↦ (slZ r, slV r)) ⊗ₘ κY =
        p.map fun r ↦ ((slZ r, slV r), slY r) :=
      compProd_map_condDistrib (measurable_slZ.prodMk measurable_slV).aemeasurable
        measurable_slY.aemeasurable
    calc ∫⁻ z in S, f z ∂(p.map slZ)
        = ∫⁻ zv in S ×ˢ (q ⁻¹' {b}), κY zv B ∂((p.map slZ) ⊗ₘ condDistrib slV slZ p) :=
          (Measure.setLIntegral_compProd (Kernel.measurable_coe κY hB) hS hq_pre).symm
      _ = ∫⁻ zv in S ×ˢ (q ⁻¹' {b}), κY zv B ∂(p.map fun r ↦ (slZ r, slV r)) := by
          rw [hcomp_zv]
      _ = ((p.map fun r ↦ (slZ r, slV r)) ⊗ₘ κY) ((S ×ˢ (q ⁻¹' {b})) ×ˢ B) := by
          rw [Measure.compProd_apply ((hS.prod hq_pre).prod hB),
            ← lintegral_indicator (hS.prod hq_pre)]
          refine lintegral_congr fun ⟨z, v⟩ ↦ ?_
          by_cases hzv : (z, v) ∈ S ×ˢ (q ⁻¹' {b})
          · simp [hzv]
          · simp [hzv]
      _ = (p.map fun r ↦ ((slZ r, slV r), slY r)) ((S ×ˢ (q ⁻¹' {b})) ×ˢ B) := by
          rw [hcomp_zvy]
      _ = p {r | slZ r ∈ S ∧ q (slV r) = b ∧ slY r ∈ B} := by
          rw [Measure.map_apply (by fun_prop) ((hS.prod hq_pre).prod hB)]
          congr 1; ext r; simp [and_assoc]
  have hR : ∫⁻ z in S, g z ∂(p.map slZ) =
      p {r | slZ r ∈ S ∧ q (slV r) = b ∧ slY r ∈ B} := by
    have hm_zb : Measurable fun r : 𝓧 × 𝓩 × 𝒱 × 𝓧 ↦ (slZ r, q (slV r)) :=
      measurable_slZ.prodMk (hq.comp measurable_slV)
    have hcomp_zb : (p.map slZ) ⊗ₘ condDistrib (q ∘ slV) slZ p =
        p.map fun r ↦ (slZ r, q (slV r)) :=
      compProd_map_condDistrib measurable_slZ.aemeasurable (hq.comp measurable_slV).aemeasurable
    have hcomp_zby : (p.map fun r ↦ (slZ r, q (slV r))) ⊗ₘ κY_k =
        p.map fun r ↦ ((slZ r, q (slV r)), slY r) :=
      compProd_map_condDistrib hm_zb.aemeasurable measurable_slY.aemeasurable
    calc ∫⁻ z in S, g z ∂(p.map slZ)
        = ∫⁻ z in S, ∫⁻ _ in ({b} : Set (ULift.{u} (Fin (2 ^ k)))), κY_k (z, b) B
            ∂(condDistrib (q ∘ slV) slZ p z) ∂(p.map slZ) := by
          refine setLIntegral_congr_fun hS fun z _ ↦ ?_
          simp only [g, setLIntegral_const, mul_comm]
      _ = ∫⁻ z in S, ∫⁻ b' in ({b} : Set (ULift.{u} (Fin (2 ^ k)))), κY_k (z, b') B
            ∂(condDistrib (q ∘ slV) slZ p z) ∂(p.map slZ) := by
          refine setLIntegral_congr_fun hS fun z _ ↦ ?_
          refine setLIntegral_congr_fun (measurableSet_singleton b) fun b' hb' ↦ ?_
          rw [Set.mem_singleton_iff.mp hb']
      _ = ∫⁻ zb in S ×ˢ ({b} : Set (ULift.{u} (Fin (2 ^ k)))), κY_k zb B
            ∂((p.map slZ) ⊗ₘ condDistrib (q ∘ slV) slZ p) :=
          (Measure.setLIntegral_compProd (Kernel.measurable_coe κY_k hB) hS
            (measurableSet_singleton b)).symm
      _ = ∫⁻ zb in S ×ˢ ({b} : Set (ULift.{u} (Fin (2 ^ k)))), κY_k zb B
            ∂(p.map fun r ↦ (slZ r, q (slV r))) := by
          rw [hcomp_zb]
      _ = ((p.map fun r ↦ (slZ r, q (slV r))) ⊗ₘ κY_k)
            ((S ×ˢ ({b} : Set (ULift.{u} (Fin (2 ^ k))))) ×ˢ B) := by
          rw [Measure.compProd_apply ((hS.prod (measurableSet_singleton b)).prod hB),
            ← lintegral_indicator (hS.prod (measurableSet_singleton b))]
          refine lintegral_congr fun ⟨z, b'⟩ ↦ ?_
          by_cases hzb : (z, b') ∈ S ×ˢ ({b} : Set (ULift.{u} (Fin (2 ^ k))))
          · simp [hzb]
          · simp [hzb]
      _ = (p.map fun r ↦ ((slZ r, q (slV r)), slY r))
            ((S ×ˢ ({b} : Set (ULift.{u} (Fin (2 ^ k))))) ×ˢ B) := by
          rw [hcomp_zby]
      _ = p {r | slZ r ∈ S ∧ q (slV r) = b ∧ slY r ∈ B} := by
          rw [Measure.map_apply (hm_zb.prodMk measurable_slY)
            ((hS.prod (measurableSet_singleton b)).prod hB)]
          congr 1; ext r; simp [and_assoc]
  exact hL.trans hR.symm

private lemma map_condDecoupledLaw_quantProj {𝓧 𝓩 𝒱 : Type*}
    [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝒱] [StandardBorelSpace 𝒱] [Nonempty 𝒱]
    (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsProbabilityMeasure p]
    (E : ℕ → Set 𝒱) (hE : ∀ m, MeasurableSet (E m)) (k : ℕ) :
    (condDecoupledLaw slX slV slZ p).map (quantProj.{u} E k) =
      (p.map slZ) ⊗ₘ (condDistrib slX slZ p ×ₖ condDistrib (basisQuant.{u} E k ∘ slV) slZ p) := by
  let q := basisQuant.{u} E k
  let πk := quantProj.{u} (𝓧 := 𝓧) (𝓩 := 𝓩) E k
  have hq : Measurable q := measurable_basisQuant E hE k
  have hπk_eq : πk = Prod.map id (Prod.map id q) := rfl
  have hcomp_map : (condDecoupledLaw slX slV slZ p).map πk =
      (p.map slZ) ⊗ₘ ((condDistrib slX slZ p ×ₖ condDistrib slV slZ p).map (Prod.map id q)) := by
    rw [condDecoupledLaw_def, hπk_eq]
    exact (Measure.compProd_map (μ := p.map slZ)
      (κ := condDistrib slX slZ p ×ₖ condDistrib slV slZ p)
      (measurable_id.prodMap hq)).symm
  have hkern : (condDistrib slX slZ p ×ₖ condDistrib slV slZ p).map (Prod.map id q) =ᵐ[p.map slZ]
      condDistrib slX slZ p ×ₖ condDistrib (q ∘ slV) slZ p := by
    have hcd : (condDistrib slV slZ p).map q =ᵐ[p.map slZ] condDistrib (q ∘ slV) slZ p :=
      (condDistrib_comp measurable_slZ.aemeasurable measurable_slV.aemeasurable hq).symm
    filter_upwards [hcd] with z hz
    rw [Kernel.map_apply _ (measurable_id.prodMap hq), Kernel.prod_apply, Kernel.prod_apply,
      ← Measure.map_id (μ := condDistrib slX slZ p z), ← hz, Kernel.map_apply _ hq]
    conv_lhs => rw [Measure.map_id]
    exact (Measure.map_prod_map (condDistrib slX slZ p z) (condDistrib slV slZ p z)
      measurable_id hq).symm
  rw [hcomp_map, Measure.compProd_congr hkern]

private lemma map_projXY_withDensity_quantRnDensityReal {𝓧 𝓩 𝒱 : Type*}
    [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [MeasurableSpace 𝓩]
    [MeasurableSpace 𝒱] [StandardBorelSpace 𝒱] [Nonempty 𝒱]
    {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)} [IsProbabilityMeasure p]
    (hac : p.map (fun q ↦ (slZ q, slX q, slV q)) ≪ condDecoupledLaw slX slV slZ p)
    (E : ℕ → Set 𝒱) (hE : ∀ m, MeasurableSet (E m)) (k : ℕ) :
    let μ₀ := condDecoupledLaw slX slV slZ p
    let κY : Kernel (𝓩 × 𝓧 × 𝒱) 𝓧 :=
      (condDistrib slY (fun q ↦ (slZ q, slV q)) p).comap
        (fun w : 𝓩 × 𝓧 × 𝒱 ↦ (w.1, w.2.2)) (measurable_fst.prodMk measurable_snd.snd)
    let μ₁ : Measure ((𝓩 × 𝓧 × 𝒱) × 𝓧) := μ₀ ⊗ₘ κY
    (μ₁.withDensity fun u ↦
        ENNReal.ofReal (quantRnDensityReal.{u} p E k (quantProj.{u} E k u.1))).map
        (fun u : (𝓩 × 𝓧 × 𝒱) × 𝓧 ↦ (u.1.2.1, u.2)) =
      (quantizedLaw.{u} p E k).map (fun r ↦ (slX r, slY r)) := by
  classical
  intro μ₀ κY μ₁
  let q := basisQuant.{u} E k
  let πk := quantProj.{u} (𝓧 := 𝓧) (𝓩 := 𝓩) E k
  let gk := quantRnDensityReal.{u} p E k
  let κY₀ := condDistrib slY (fun r ↦ (slZ r, slV r)) p
  let κY_k := condDistrib slY (fun r ↦ (slZ r, q (slV r))) p
  have hq : Measurable q := measurable_basisQuant E hE k
  have hπk : Measurable πk := measurable_quantProj E hE k
  have hgk : Measurable gk := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hpq : IsProbabilityMeasure (quantizedLaw.{u} p E k) :=
    isProbabilityMeasure_quantizedLaw p E hE k
  have hwd_prob : IsProbabilityMeasure (μ₀.withDensity fun w ↦ ENNReal.ofReal (gk (πk w))) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ .univ, Measure.restrict_univ]
    have hL : ∫⁻ w, ENNReal.ofReal (gk (πk w)) ∂μ₀ = ∫⁻ u, ENNReal.ofReal (gk u) ∂(μ₀.map πk) :=
      (lintegral_map hgk.ennreal_ofReal hπk).symm
    rw [hL, ← setLIntegral_univ, ← withDensity_apply (μ := μ₀.map πk) _ .univ,
      withDensity_quantRnDensityReal hac E hE k, Measure.map_apply hπk .univ, preimage_univ,
      measure_univ]
  have hμ₁_wd : μ₁.withDensity (fun u ↦ ENNReal.ofReal (gk (πk u.1))) =
      (μ₀.withDensity fun w ↦ ENNReal.ofReal (gk (πk w))) ⊗ₘ κY :=
    withDensity_compProd_fst μ₀ κY (hgk.ennreal_ofReal.comp hπk)
  have hL_prob : IsProbabilityMeasure
      ((μ₁.withDensity fun u ↦ ENNReal.ofReal (gk (πk u.1))).map
        fun u : (𝓩 × 𝓧 × 𝒱) × 𝓧 ↦ (u.1.2.1, u.2)) := by
    rw [hμ₁_wd]
    exact ⟨by rw [Measure.map_apply (by fun_prop) .univ, preimage_univ, measure_univ]⟩
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  have hLHS_1 :
      ((μ₁.withDensity fun u ↦ ENNReal.ofReal (gk (πk u.1))).map
          fun u : (𝓩 × 𝓧 × 𝒱) × 𝓧 ↦ (u.1.2.1, u.2)) (A ×ˢ B) =
        ∫⁻ z, ∫⁻ x in A, ∫⁻ v,
          ENNReal.ofReal (gk (z, x, q v)) * κY₀ (z, v) B
            ∂(condDistrib slV slZ p z) ∂(condDistrib slX slZ p z) ∂(p.map slZ) := by
    let projXY : (𝓩 × 𝓧 × 𝒱) × 𝓧 → 𝓧 × 𝓧 := fun u ↦ (u.1.2.1, u.2)
    have hprojXY : Measurable projXY := by fun_prop
    have hset : (fun w : 𝓩 × 𝓧 × 𝒱 ↦
        ENNReal.ofReal (gk (πk w)) * κY w (Prod.mk w ⁻¹' (projXY ⁻¹' (A ×ˢ B)))) =
        fun w ↦ if w.2.1 ∈ A then ENNReal.ofReal (gk (w.1, w.2.1, q w.2.2)) * κY₀ (w.1, w.2.2) B
          else 0 := by
      ext ⟨z, x, v⟩
      by_cases hx : x ∈ A
      · have hpre : Prod.mk (z, x, v) ⁻¹' (projXY ⁻¹' (A ×ˢ B)) = B := by
          ext y; simp [projXY, hx]
        dsimp only [κY, πk, quantProj, κY₀]
        simp only [hx, ↓reduceIte]
        rw [hpre, Kernel.comap_apply]
      · have hpre : Prod.mk (z, x, v) ⁻¹' (projXY ⁻¹' (A ×ˢ B)) = ∅ := by
          ext y; simp [projXY, hx]
        simp only [hx, ↓reduceIte]
        rw [hpre, measure_empty, mul_zero]
    have hm_k : Measurable fun w : 𝓩 × 𝓧 × 𝒱 ↦ ENNReal.ofReal (gk (πk w)) :=
      hgk.ennreal_ofReal.comp hπk
    have hm_int : Measurable fun w : 𝓩 × 𝓧 × 𝒱 ↦
        if w.2.1 ∈ A then ENNReal.ofReal (gk (w.1, w.2.1, q w.2.2)) * κY₀ (w.1, w.2.2) B else 0 :=
      Measurable.ite (hA.preimage measurable_snd.fst)
        (hm_k.mul ((Kernel.measurable_coe κY₀ hB).comp (measurable_fst.prodMk measurable_snd.snd)))
        measurable_const
    rw [hμ₁_wd, Measure.map_apply hprojXY (hA.prod hB),
      Measure.compProd_apply (hprojXY (hA.prod hB)),
      lintegral_withDensity_eq_lintegral_mul μ₀ hm_k
        (Kernel.measurable_kernel_prodMk_left (hprojXY (hA.prod hB)))]
    simp only [Pi.mul_apply, hset]
    rw [show μ₀ = (p.map slZ) ⊗ₘ (condDistrib slX slZ p ×ₖ condDistrib slV slZ p) from
        condDecoupledLaw_def slX slV slZ p,
      Measure.lintegral_compProd hm_int]
    refine lintegral_congr fun z ↦ ?_
    have hm_z : Measurable fun xv : 𝓧 × 𝒱 ↦
        if xv.1 ∈ A then ENNReal.ofReal (gk (z, xv.1, q xv.2)) * κY₀ (z, xv.2) B else 0 :=
      hm_int.comp (measurable_const.prodMk measurable_id)
    rw [Kernel.prod_apply, lintegral_prod _ hm_z.aemeasurable]
    have hsplit : (fun x : 𝓧 ↦ ∫⁻ v,
          if x ∈ A then ENNReal.ofReal (gk (z, x, q v)) * κY₀ (z, v) B else 0
            ∂(condDistrib slV slZ p z)) =
        A.indicator fun x ↦ ∫⁻ v, ENNReal.ofReal (gk (z, x, q v)) * κY₀ (z, v) B
          ∂(condDistrib slV slZ p z) := by
      ext x; by_cases hx : x ∈ A <;> simp [hx]
    rw [hsplit, lintegral_indicator hA]
  have hLHS_2 :
      (∫⁻ z, ∫⁻ x in A, ∫⁻ v, ENNReal.ofReal (gk (z, x, q v)) * κY₀ (z, v) B
          ∂(condDistrib slV slZ p z) ∂(condDistrib slX slZ p z) ∂(p.map slZ)) =
        ∫⁻ z, ∫⁻ x in A, ∑ b : ULift.{u} (Fin (2 ^ k)),
          ENNReal.ofReal (gk (z, x, b)) * (condDistrib (q ∘ slV) slZ p z {b} * κY_k (z, b) B)
          ∂(condDistrib slX slZ p z) ∂(p.map slZ) := by
    refine lintegral_congr_ae ?_
    filter_upwards [condDistrib_quant_partition_ae_eq p E hE k hB] with z hz
    refine setLIntegral_congr_fun hA fun x _ ↦ ?_
    have hdisj : Pairwise (Function.onFun Disjoint fun b : ULift.{u} (Fin (2 ^ k)) ↦ q ⁻¹' {b}) :=
      fun b₁ b₂ hne ↦ Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne (hv₁.symm.trans hv₂)
    have huniv : (⋃ b : ULift.{u} (Fin (2 ^ k)), q ⁻¹' {b}) = Set.univ := by
      ext v; simp
    have hmeas_int : ∀ b : ULift.{u} (Fin (2 ^ k)),
        Measurable fun v ↦ ENNReal.ofReal (gk (z, x, q v)) * κY₀ (z, v) B := fun _ ↦
      ((hgk.ennreal_ofReal.comp (measurable_const.prodMk (measurable_const.prodMk hq))).mul
        ((Kernel.measurable_coe κY₀ hB).comp (measurable_const.prodMk measurable_id)))
    rw [← setLIntegral_univ, ← huniv,
      lintegral_iUnion (fun b ↦ hq (measurableSet_singleton b)) hdisj, tsum_fintype]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hcongr : ∫⁻ v in q ⁻¹' {b}, ENNReal.ofReal (gk (z, x, q v)) * κY₀ (z, v) B
        ∂(condDistrib slV slZ p z) =
        ∫⁻ v in q ⁻¹' {b}, ENNReal.ofReal (gk (z, x, b)) * κY₀ (z, v) B
          ∂(condDistrib slV slZ p z) := by
      refine setLIntegral_congr_fun (hq (measurableSet_singleton b)) fun v hv ↦ ?_
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hv
      rw [hv]
    have hm_yv : Measurable fun v : 𝒱 ↦ κY₀ (z, v) B :=
      (Kernel.measurable_coe κY₀ hB).comp (measurable_const.prodMk measurable_id)
    rw [hcongr, lintegral_const_mul _ hm_yv, hz b]
  have hLHS_3 :
      (∫⁻ z, ∫⁻ x in A, ∑ b : ULift.{u} (Fin (2 ^ k)),
          ENNReal.ofReal (gk (z, x, b)) * (condDistrib (q ∘ slV) slZ p z {b} * κY_k (z, b) B)
          ∂(condDistrib slX slZ p z) ∂(p.map slZ)) =
        ∫⁻ u, (if u.2.1 ∈ A then ENNReal.ofReal (gk u) * κY_k (u.1, u.2.2) B else 0)
          ∂((condDecoupledLaw slX slV slZ p).map πk) := by
    have hm_u : Measurable fun u : 𝓩 × 𝓧 × ULift.{u} (Fin (2 ^ k)) ↦
        if u.2.1 ∈ A then ENNReal.ofReal (gk u) * κY_k (u.1, u.2.2) B else 0 :=
      Measurable.ite (hA.preimage measurable_snd.fst)
        (hgk.ennreal_ofReal.mul
          ((Kernel.measurable_coe κY_k hB).comp (measurable_fst.prodMk measurable_snd.snd)))
        measurable_const
    rw [map_condDecoupledLaw_quantProj p E hE k, Measure.lintegral_compProd hm_u]
    refine lintegral_congr fun z ↦ ?_
    have hm_zb : Measurable fun xb : 𝓧 × ULift.{u} (Fin (2 ^ k)) ↦
        if xb.1 ∈ A then ENNReal.ofReal (gk (z, xb.1, xb.2)) * κY_k (z, xb.2) B else 0 :=
      hm_u.comp (measurable_const.prodMk measurable_id)
    rw [Kernel.prod_apply, lintegral_prod _ hm_zb.aemeasurable]
    have hsplit : (fun x : 𝓧 ↦ ∫⁻ b,
          if x ∈ A then ENNReal.ofReal (gk (z, x, b)) * κY_k (z, b) B else 0
            ∂(condDistrib (q ∘ slV) slZ p z)) =
        A.indicator fun x ↦ ∫⁻ b, ENNReal.ofReal (gk (z, x, b)) * κY_k (z, b) B
          ∂(condDistrib (q ∘ slV) slZ p z) := by
      ext x; by_cases hx : x ∈ A <;> simp [hx]
    rw [hsplit, lintegral_indicator hA]
    refine setLIntegral_congr_fun hA fun x _ ↦ ?_
    rw [lintegral_fintype]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have hRHS :
      (∫⁻ u, (if u.2.1 ∈ A then ENNReal.ofReal (gk u) * κY_k (u.1, u.2.2) B else 0)
          ∂(μ₀.map πk)) =
        ((quantizedLaw.{u} p E k).map fun r ↦ (slX r, slY r)) (A ×ˢ B) := by
    have hm_ind : Measurable fun u : 𝓩 × 𝓧 × ULift.{u} (Fin (2 ^ k)) ↦
        if u.2.1 ∈ A then κY_k (u.1, u.2.2) B else 0 :=
      Measurable.ite (hA.preimage measurable_snd.fst)
        ((Kernel.measurable_coe κY_k hB).comp (measurable_fst.prodMk measurable_snd.snd))
        measurable_const
    have hmul : (fun u : 𝓩 × 𝓧 × ULift.{u} (Fin (2 ^ k)) ↦
        if u.2.1 ∈ A then ENNReal.ofReal (gk u) * κY_k (u.1, u.2.2) B else 0) =
        ((fun u ↦ ENNReal.ofReal (gk u)) *
          fun u ↦ if u.2.1 ∈ A then κY_k (u.1, u.2.2) B else 0) := by
      ext u; by_cases hu : u.2.1 ∈ A <;> simp [hu]
    have hm_comp : Measurable fun a : 𝓩 × 𝓧 × 𝒱 ↦
        if (πk a).2.1 ∈ A then κY_k ((πk a).1, (πk a).2.2) B else 0 := hm_ind.comp hπk
    rw [hmul, ← lintegral_withDensity_eq_lintegral_mul (μ₀.map πk) hgk.ennreal_ofReal hm_ind,
      withDensity_quantRnDensityReal hac E hE k, lintegral_map hm_ind hπk,
      lintegral_map hm_comp (measurable_slZ.prodMk (measurable_slX.prodMk measurable_slV))]
    have hm_xzv : Measurable fun r : 𝓧 × 𝓩 × 𝒱 × 𝓧 ↦ (slX r, slZ r, q (slV r)) :=
      measurable_slX.prodMk (measurable_slZ.prodMk (hq.comp measurable_slV))
    have hp_xzvk : IsProbabilityMeasure (p.map fun r ↦ (slX r, slZ r, q (slV r))) :=
      ⟨by rw [Measure.map_apply hm_xzv .univ, preimage_univ, measure_univ]⟩
    have h_pq : ((quantizedLaw.{u} p E k).map fun r ↦ (slX r, slY r)) (A ×ˢ B) =
        ∫⁻ xzb, (if xzb.1 ∈ A then κY_k (xzb.2.1, xzb.2.2) B else 0)
          ∂(p.map fun r ↦ (slX r, slZ r, q (slV r))) := by
      let projXY' : (𝓧 × 𝓩 × ULift.{u} (Fin (2 ^ k))) × 𝓧 → 𝓧 × 𝓧 := fun w ↦ (w.1.1, w.2)
      have hcomp_pq : (fun r ↦ (slX r, slY r)) ∘
          quantLawProdEquiv 𝓧 𝓩 (ULift.{u} (Fin (2 ^ k))) = projXY' := by
        ext w <;> simp [quantLawProdEquiv, projXY']
      rw [quantizedLaw, Measure.map_map (by fun_prop)
          (quantLawProdEquiv 𝓧 𝓩 (ULift.{u} (Fin (2 ^ k)))).measurable,
        hcomp_pq, Measure.map_apply (by fun_prop) (hA.prod hB),
        Measure.compProd_apply ((by fun_prop : Measurable projXY') (hA.prod hB))]
      refine lintegral_congr fun ⟨x, z, b⟩ ↦ ?_
      by_cases hx : x ∈ A
      · have hpre : Prod.mk (x, z, b) ⁻¹' (projXY' ⁻¹' (A ×ˢ B)) = B := by
          ext y; simp [projXY', hx]
        simp only [hx, ↓reduceIte]
        rw [hpre, Kernel.comap_apply]
      · have hpre : Prod.mk (x, z, b) ⁻¹' (projXY' ⁻¹' (A ×ˢ B)) = ∅ := by
          ext y; simp [projXY', hx]
        simp only [hx, ↓reduceIte]
        rw [hpre, measure_empty]
    have hm_xzb : Measurable fun xzb : 𝓧 × 𝓩 × ULift.{u} (Fin (2 ^ k)) ↦
        if xzb.1 ∈ A then κY_k (xzb.2.1, xzb.2.2) B else 0 :=
      Measurable.ite (hA.preimage measurable_fst)
        ((Kernel.measurable_coe κY_k hB).comp (measurable_snd.fst.prodMk measurable_snd.snd))
        measurable_const
    rw [h_pq, lintegral_map hm_xzb hm_xzv]
    refine lintegral_congr fun r ↦ rfl
  exact hLHS_1.trans (hLHS_2.trans (hLHS_3.trans hRHS))

private lemma tendsto_probTvDist_quantizedLaw_XY {𝓧 𝓩 𝒱 : Type*}
    [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩]
    [MeasurableSpace 𝒱] [StandardBorelSpace 𝒱] [Nonempty 𝒱]
    {pXZ : Measure (𝓧 × 𝓩)} {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)} [IsProbabilityMeasure p]
    (hp : InSingleLetterDomainD pXZ 𝒱 p)
    (hac : p.map (fun q ↦ (slZ q, slX q, slV q)) ≪ condDecoupledLaw slX slV slZ p)
    (E : ℕ → Set 𝒱) (hE : ∀ m, MeasurableSet (E m))
    (hgen : (inferInstance : MeasurableSpace 𝒱) = MeasurableSpace.generateFrom (Set.range E)) :
    Tendsto (fun k ↦ probTvDist
      ((quantizedLaw.{u} p E k).map fun r ↦ (slX r, slY r))
      (p.map fun r ↦ (slX r, slY r))) atTop (𝓝 0) := by
  let μ₀ := condDecoupledLaw slX slV slZ p
  let κY : Kernel (𝓩 × 𝓧 × 𝒱) 𝓧 :=
    (condDistrib slY (fun q ↦ (slZ q, slV q)) p).comap
      (fun w : 𝓩 × 𝓧 × 𝒱 ↦ (w.1, w.2.2)) (measurable_fst.prodMk measurable_snd.snd)
  let μ₁ : Measure ((𝓩 × 𝓧 × 𝒱) × 𝓧) := μ₀ ⊗ₘ κY
  let projXY : (𝓩 × 𝓧 × 𝒱) × 𝓧 → 𝓧 × 𝓧 := fun u ↦ (u.1.2.1, u.2)
  have hprojXY : Measurable projXY := by fun_prop
  have hμ₁_fst : μ₁.map Prod.fst = μ₀ := Measure.fst_compProd μ₀ κY
  let F₀ : (𝓩 × 𝓧 × 𝒱) × 𝓧 → ℝ := fun u ↦ rnDensityReal p u.1
  have hF₀_meas : Measurable F₀ :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.comp measurable_fst
  have hF₀_nn : ∀ u, 0 ≤ F₀ u := fun _ ↦ ENNReal.toReal_nonneg
  have hF₀_int : Integrable F₀ μ₁ := by
    have h : Integrable (rnDensityReal p) μ₀ := integrable_rnDensityReal p
    rw [← hμ₁_fst] at h
    exact (integrable_map_measure h.aestronglyMeasurable measurable_fst.aemeasurable).mp h
  have hF₀_one : ∫ u, F₀ u ∂μ₁ = 1 := by
    calc ∫ u, F₀ u ∂μ₁ = ∫ w, rnDensityReal p w ∂(μ₁.map Prod.fst) :=
          (integral_map measurable_fst.aemeasurable
            (Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable).symm
      _ = ∫ w, rnDensityReal p w ∂μ₀ := by rw [hμ₁_fst]
      _ = 1 := by
          dsimp only [rnDensityReal]
          rw [Measure.integral_toReal_rnDeriv hac, probReal_univ]
  have hbound : ∀ k : ℕ,
      probTvDist ((quantizedLaw.{u} p E k).map fun r ↦ (slX r, slY r))
        (p.map fun r ↦ (slX r, slY r)) ≤
        (1 / 2 : ℝ) * ∫ w, |quantRnDensityReal.{u} p E k (quantProj.{u} E k w) -
          rnDensityReal p w| ∂μ₀ := by
    intro k
    let πk := quantProj.{u} (𝓧 := 𝓧) (𝓩 := 𝓩) E k
    let Fk : (𝓩 × 𝓧 × 𝒱) × 𝓧 → ℝ := fun u ↦ quantRnDensityReal.{u} p E k (πk u.1)
    have hπk : Measurable πk := measurable_quantProj E hE k
    have hgk : Measurable (quantRnDensityReal.{u} p E k) :=
      (Measure.measurable_rnDeriv _ _).ennreal_toReal
    have hFk_meas : Measurable Fk := (hgk.comp hπk).comp measurable_fst
    have hFk_nn : ∀ u, 0 ≤ Fk u := fun _ ↦ ENNReal.toReal_nonneg
    have hgk_int : Integrable (quantRnDensityReal.{u} p E k) (μ₀.map πk) :=
      Measure.integrable_toReal_rnDeriv
    have hcomp_int : Integrable (quantRnDensityReal.{u} p E k ∘ πk) μ₀ :=
      (integrable_map_measure hgk_int.aestronglyMeasurable hπk.aemeasurable).mp hgk_int
    have hFk_int : Integrable Fk μ₁ := by
      rw [← hμ₁_fst] at hcomp_int
      exact (integrable_map_measure hcomp_int.aestronglyMeasurable measurable_fst.aemeasurable).mp
        hcomp_int
    have hFk_one : ∫ u, Fk u ∂μ₁ = 1 := by
      calc ∫ u, Fk u ∂μ₁ = ∫ w, (quantRnDensityReal.{u} p E k ∘ πk) w ∂(μ₁.map Prod.fst) :=
            (integral_map measurable_fst.aemeasurable
              (hgk.comp hπk).aestronglyMeasurable).symm
        _ = ∫ w, quantRnDensityReal.{u} p E k (πk w) ∂μ₀ := by rw [hμ₁_fst]; rfl
        _ = ∫ u, quantRnDensityReal.{u} p E k u ∂(μ₀.map πk) :=
            (integral_map hπk.aemeasurable hgk.aestronglyMeasurable).symm
        _ = 1 := by
            dsimp only [quantRnDensityReal]
            rw [Measure.integral_toReal_rnDeriv (hac.map hπk), probReal_univ]
    have hmap_k := map_projXY_withDensity_quantRnDensityReal hac E hE k
    have hmap_0 := map_projXY_withDensity_rnDensityReal hp hac
    have htv_dp : probTvDist ((quantizedLaw.{u} p E k).map fun r ↦ (slX r, slY r))
        (p.map fun r ↦ (slX r, slY r)) ≤
        probTvDist (μ₁.withDensity fun u ↦ ENNReal.ofReal (Fk u))
          (μ₁.withDensity fun u ↦ ENNReal.ofReal (F₀ u)) := by
      rw [← hmap_k, ← hmap_0]
      exact probTvDist_map_le hprojXY _ _
    have htv_eq := probTvDist_withDensity_eq_half_integral_abs_sub μ₁
      hFk_meas hF₀_meas hFk_nn hF₀_nn hFk_int hF₀_int hFk_one hF₀_one
    have hint_eq : ∫ u, |Fk u - F₀ u| ∂μ₁ =
        ∫ w, |quantRnDensityReal.{u} p E k (πk w) - rnDensityReal p w| ∂μ₀ := by
      have hmeas_abs : Measurable fun w : 𝓩 × 𝓧 × 𝒱 ↦
          |quantRnDensityReal.{u} p E k (πk w) - rnDensityReal p w| :=
        continuous_abs.measurable.comp
          ((hgk.comp hπk).sub (Measure.measurable_rnDeriv _ _).ennreal_toReal)
      calc ∫ u, |Fk u - F₀ u| ∂μ₁
          = ∫ w, |quantRnDensityReal.{u} p E k (πk w) - rnDensityReal p w|
              ∂(μ₁.map Prod.fst) :=
            (integral_map measurable_fst.aemeasurable hmeas_abs.aestronglyMeasurable).symm
        _ = ∫ w, |quantRnDensityReal.{u} p E k (πk w) - rnDensityReal p w| ∂μ₀ := by
            rw [hμ₁_fst]
    linarith [htv_dp, htv_eq, hint_eq]
  have hten0 : Tendsto (fun k ↦ (1 / 2 : ℝ) * ∫ w,
      |quantRnDensityReal.{u} p E k (quantProj.{u} E k w) - rnDensityReal p w| ∂μ₀)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_integral_abs_sub_rnDensityReal hac E hE hgen)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hten0
    (fun k ↦ probTvDist_nonneg _ _) hbound

end QuantizedTV

section SingleLetterUIAndPublic

private lemma singleLetter_ui_lintegral_le_of_probTvDist {𝓧 : Type u}
    [TopologicalSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧] [PolishSpace 𝓧]
    (pX : Measure 𝓧)
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) (hui : IsUniformlyIntegrable d pX)
    {Δ ε : ℝ} (hΔ : 0 ≤ Δ) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (P Q : Measure (𝓧 × 𝓧)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
      P.fst = pX → P.snd = pX →
      ∫⁻ xy, ENNReal.ofReal (d xy.1 xy.2) ∂Q ≤ ENNReal.ofReal Δ →
      probTvDist P Q ≤ τ →
      ∫⁻ xy, ENNReal.ofReal (d xy.1 xy.2) ∂P ≤ ENNReal.ofReal (Δ + ε) := by
  obtain ⟨τ, hτ, hui_bound⟩ := IsUniformlyIntegrable.setLIntegral_le hui hd.measurable hε
  refine ⟨τ, hτ, fun P Q _ _ hPfst hPsnd hQ_dist htv ↦ ?_⟩
  let ρ := dobrushinResampleKernel P Q
  let Γ : Measure ((𝓧 × 𝓧) × (𝓧 × 𝓧)) := P ⊗ₘ ρ
  let B : Set ((𝓧 × 𝓧) × (𝓧 × 𝓧)) := {q | q.1 ≠ q.2}
  have hρ : IsMarkovKernel ρ := isMarkovKernel_dobrushinResampleKernel P Q
  have hΓ : IsProbabilityMeasure Γ := inferInstance
  have hΓ_fst : Γ.map Prod.fst = P := Measure.fst_compProd P ρ
  have hΓ_snd : Γ.map Prod.snd = Q := by
    change Γ.snd = Q
    rw [show Γ = P ⊗ₘ ρ from rfl, Measure.snd_compProd]
    exact comp_dobrushinResampleKernel P Q
  have hB : MeasurableSet B := measurableSet_diagonal.compl
  have hΓB : Γ B ≤ ENNReal.ofReal τ := by
    have hne : Γ.real B ≤ probTvDist P Q := dobrushinResampleKernel_ne_le P Q
    rw [← ENNReal.ofReal_toReal (measure_ne_top Γ B), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal (hne.trans htv)
  have hPX : Γ.map (fun q ↦ q.1.1) = pX := by
    rw [show (fun q : (𝓧 × 𝓧) × (𝓧 × 𝓧) ↦ q.1.1) = Prod.fst ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_fst measurable_fst, hΓ_fst]
    exact hPfst
  have hPY : Γ.map (fun q ↦ q.1.2) = pX := by
    rw [show (fun q : (𝓧 × 𝓧) × (𝓧 × 𝓧) ↦ q.1.2) = Prod.snd ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_snd measurable_fst, hΓ_fst]
    exact hPsnd
  have hm_d : Measurable fun xy : 𝓧 × 𝓧 ↦ ENNReal.ofReal (d xy.1 xy.2) :=
    ENNReal.measurable_ofReal.comp hd.measurable
  have hB_le : ∫⁻ q in B, ENNReal.ofReal (d q.1.1 q.1.2) ∂Γ ≤ ENNReal.ofReal ε :=
    hui_bound Γ measurable_fst.fst.aemeasurable measurable_fst.snd.aemeasurable
      hPX hPY hB hΓB
  have hBc_le : ∫⁻ q in Bᶜ, ENNReal.ofReal (d q.1.1 q.1.2) ∂Γ ≤ ENNReal.ofReal Δ := by
    have hcongr : ∫⁻ q in Bᶜ, ENNReal.ofReal (d q.1.1 q.1.2) ∂Γ =
        ∫⁻ q in Bᶜ, ENNReal.ofReal (d q.2.1 q.2.2) ∂Γ := by
      refine setLIntegral_congr_fun hB.compl fun q hq ↦ ?_
      have heq : q.1 = q.2 := by simpa [B] using hq
      rw [heq]
    calc ∫⁻ q in Bᶜ, ENNReal.ofReal (d q.1.1 q.1.2) ∂Γ
        = ∫⁻ q in Bᶜ, ENNReal.ofReal (d q.2.1 q.2.2) ∂Γ := hcongr
      _ ≤ ∫⁻ q, ENNReal.ofReal (d q.2.1 q.2.2) ∂Γ := setLIntegral_le_lintegral _ _
      _ = ∫⁻ xy, ENNReal.ofReal (d xy.1 xy.2) ∂Q := by
          rw [← hΓ_snd, lintegral_map hm_d measurable_snd]
      _ ≤ ENNReal.ofReal Δ := hQ_dist
  calc ∫⁻ xy, ENNReal.ofReal (d xy.1 xy.2) ∂P
      = ∫⁻ q, ENNReal.ofReal (d q.1.1 q.1.2) ∂Γ := by
        rw [← hΓ_fst, lintegral_map hm_d measurable_fst]
    _ = (∫⁻ q in B, ENNReal.ofReal (d q.1.1 q.1.2) ∂Γ) +
          (∫⁻ q in Bᶜ, ENNReal.ofReal (d q.1.1 q.1.2) ∂Γ) :=
        (lintegral_add_compl _ hB).symm
    _ ≤ ENNReal.ofReal ε + ENNReal.ofReal Δ := add_le_add hB_le hBc_le
    _ = ENNReal.ofReal (Δ + ε) := by
        rw [← ENNReal.ofReal_add hε.le hΔ, add_comm ε Δ]

/-- **Finite-partition quantization for infinite common randomness**: every $(R, \Delta) \in
\mathcal{S}_{D,\infty}(p_{X,Z}, d)$ lies in the closure of the projection of the finite-CR
single-letter region $\mathcal{S}_D(p_{X,Z}, d)$ onto $(R, \Delta)$. -/
theorem singleLetterRegionDInf_subset_closure_proj_singleLetterRegionD {𝓧 𝓩 : Type u}
    [TopologicalSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧] [PolishSpace 𝓧]
    [TopologicalSpace 𝓩] [MeasurableSpace 𝓩] [BorelSpace 𝓩] [PolishSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩))
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) (hui : IsUniformlyIntegrable d pXZ.fst) :
    singleLetterRegionDInf pXZ d ⊆
      closure ((fun r : ℝ × ℝ × ℝ ↦ (r.1, r.2.2)) '' singleLetterRegionD pXZ d) := by
  rintro ⟨R, Δ⟩ hr
  rw [mem_singleLetterRegionDInf_iff] at hr
  rcases hr with ⟨hR, hΔ, 𝒱, _, _, _, _, p, hp, hR_mi, hΔ_le⟩
  have hp_prob : IsProbabilityMeasure p := hp.isProbabilityMeasure
  have : Nonempty 𝓧 := ⟨(nonempty_of_isProbabilityMeasure p).some.1⟩
  have : Nonempty 𝓩 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.1⟩
  have : Nonempty 𝒱 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.2.1⟩
  have hcmi_ne : condMutualInfoRV slX slV slZ p ≠ ∞ :=
    (lt_of_le_of_lt hR_mi ENNReal.ofReal_lt_top).ne
  have hkl_ne : klDiv (p.map fun q ↦ (slZ q, slX q, slV q)) (condDecoupledLaw slX slV slZ p) ≠
    ∞ := by
    rwa [condDecoupledLaw_def, ← condMutualInfoRV_eq_klDiv_compProd measurable_slX.aemeasurable
      measurable_slV.aemeasurable measurable_slZ.aemeasurable]
  have hac : p.map (fun q ↦ (slZ q, slX q, slV q)) ≪ condDecoupledLaw slX slV slZ p :=
    (klDiv_ne_top_iff.mp hkl_ne).1
  obtain ⟨E, hE_open, hgen⟩ := exists_open_nat_seq_generating_borel 𝒱
  have hE : ∀ m, MeasurableSet (E m) := fun m ↦ (hE_open m).measurableSet
  rw [Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨τ, hτ, hui_step⟩ := singleLetter_ui_lintegral_le_of_probTvDist pXZ.fst hd hui hΔ
    (show 0 < δ / 2 by linarith)
  have htv := tendsto_probTvDist_quantizedLaw_XY.{u} hp hac E hE hgen
  obtain ⟨k, hk⟩ := (htv.eventually (Iio_mem_nhds hτ)).exists
  let pq := quantizedLaw.{u} p E k
  have hpq_prob : IsProbabilityMeasure pq := isProbabilityMeasure_quantizedLaw p E hE k
  have hpq_dom : InSingleLetterDomainD pXZ (ULift.{u} (Fin (2 ^ k))) pq :=
    inSingleLetterDomainD_quantizedLaw hp E hE k
  have hrate_k : condMutualInfoRV slX slV slZ pq ≤ ENNReal.ofReal (R * Real.log 2) :=
    (condMutualInfoRV_quantizedLaw_le p E hE k).trans hR_mi
  have hrc_k : mutualInfoRV slY slV pq ≤
      ENNReal.ofReal ((R + (k : ℝ)) * Real.log 2) + mutualInfoRV slZ slV pq :=
    mutualInfoRV_slY_slV_quantizedLaw_le p E hE k hR
  let P_k : Measure (𝓧 × 𝓧) := pq.map fun r ↦ (slX r, slY r)
  let P_0 : Measure (𝓧 × 𝓧) := p.map fun r ↦ (slX r, slY r)
  have hP_k : IsProbabilityMeasure P_k :=
    ⟨by rw [Measure.map_apply (by fun_prop) .univ, preimage_univ, measure_univ]⟩
  have hP_0 : IsProbabilityMeasure P_0 :=
    ⟨by rw [Measure.map_apply (by fun_prop) .univ, preimage_univ, measure_univ]⟩
  have hPk_fst : P_k.fst = pXZ.fst := by
    rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
    have hmap_x : pq.map slX = (pq.map fun r ↦ (slX r, slZ r)).fst := by
      rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]; rfl
    change pq.map slX = pXZ.fst
    rw [hmap_x, hpq_dom.map_XZ]
  have hPk_snd : P_k.snd = pXZ.fst := by
    rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
    exact hpq_dom.map_Y
  have hm_d : Measurable (fun xy : 𝓧 × 𝓧 ↦ ENNReal.ofReal (d xy.1 xy.2)) :=
    ENNReal.measurable_ofReal.comp hd.measurable
  have hP0_dist : ∫⁻ xy, ENNReal.ofReal (d xy.1 xy.2) ∂P_0 ≤ ENNReal.ofReal Δ := by
    rw [lintegral_map hm_d (measurable_slX.prodMk measurable_slY)]
    exact hΔ_le
  have hdist_k : ∫⁻ r, ENNReal.ofReal (d (slX r) (slY r)) ∂pq ≤ ENNReal.ofReal (Δ + δ / 2) := by
    rw [← lintegral_map hm_d (measurable_slX.prodMk measurable_slY)]
    exact hui_step P_k P_0 hPk_fst hPk_snd hP0_dist hk.le
  have hmem_D : (R, (k : ℝ), Δ + δ / 2) ∈ singleLetterRegionD pXZ d := by
    rw [mem_singleLetterRegionD_iff]
    exact ⟨hR, Nat.cast_nonneg k, by linarith, ULift.{u} (Fin (2 ^ k)), inferInstance,
      inferInstance, inferInstance, polishSpace_ulift_fin (2 ^ k), pq, hpq_dom,
      hrate_k, hrc_k, hdist_k⟩
  refine ⟨(R, Δ + δ / 2), ⟨(R, (k : ℝ), Δ + δ / 2), hmem_D, rfl⟩, ?_⟩
  rw [Prod.dist_eq]
  simp only [dist_self, Real.dist_eq, sub_add_cancel_left, abs_neg, abs_of_pos (half_pos hδ),
    max_eq_right (half_pos hδ).le]
  linarith

/-- Achievability inclusion for infinite common randomness with perfect realism:
$\mathcal{S}_{D,\infty}(p_{X,Z}, d) \subseteq
\overline{\mathcal{A}_{D,\infty,\mathrm{perf}}(p_{X,Z}, d)}$. -/
theorem singleLetterRegionDInf_subset_closure_achievableSetDInfPerfect {𝓧 𝓩 : Type u}
    [TopologicalSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧] [PolishSpace 𝓧]
    [TopologicalSpace 𝓩] [MeasurableSpace 𝓩] [BorelSpace 𝓩] [PolishSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) (hui : IsUniformlyIntegrable d pXZ.fst) :
    singleLetterRegionDInf pXZ d ⊆ closure (achievableSetDInfPerfect pXZ d) := by
  let π : ℝ × ℝ × ℝ → ℝ × ℝ := fun r ↦ (r.1, r.2.2)
  have hπ_cont : Continuous π := continuous_fst.prodMk continuous_snd.snd
  have h1 := singleLetterRegionDInf_subset_closure_proj_singleLetterRegionD pXZ hd hui
  have h2 := singleLetterRegionD_subset_closure_achievableSetDPerfect pXZ hd hui
  have h3 := achievableSetDPerfect_proj_subset_DInfPerfect pXZ hd
  have hproj : π '' singleLetterRegionD pXZ d ⊆ closure (achievableSetDInfPerfect pXZ d) :=
    (Set.image_mono h2).trans ((image_closure_subset_closure_image hπ_cont).trans (closure_mono h3))
  exact h1.trans (closure_minimal hproj isClosed_closure)

/-- Achievability inclusion for infinite common randomness with near-perfect realism:
$\mathcal{S}_{D,\infty}(p_{X,Z}, d) \subseteq
\overline{\mathcal{A}_{D,\infty}(p_{X,Z}, d)}$. -/
theorem singleLetterRegionDInf_subset_closure_achievableSetDInf {𝓧 𝓩 : Type u}
    [TopologicalSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧] [PolishSpace 𝓧]
    [TopologicalSpace 𝓩] [MeasurableSpace 𝓩] [BorelSpace 𝓩] [PolishSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) (hui : IsUniformlyIntegrable d pXZ.fst) :
    singleLetterRegionDInf pXZ d ⊆ closure (achievableSetDInf pXZ d) := by
  rw [← achievableSetDInfPerfect_eq_achievableSetDInf pXZ d hd hui]
  exact singleLetterRegionDInf_subset_closure_achievableSetDInfPerfect pXZ hd hui

end SingleLetterUIAndPublic

end Papers.arxiv_2305_13116
