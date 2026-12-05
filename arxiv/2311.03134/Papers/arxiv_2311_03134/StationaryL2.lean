module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dalibor Volny, "Martingale approximation of
   non-stationary stochastic processes", arXiv:2311.03134, https://arxiv.org/abs/2311.03134,
   DOI: https://doi.org/10.1142/S0219493706001694. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_03134/README.md.
-/

public import Papers.arxiv_2311_03134.StationaryCoboundary
public import Papers.arxiv_2311_03134.StationaryL2Proj
public import Papers.arxiv_2311_03134.StationaryL2Back

import Papers.arxiv_2311_03134.Corollary3
import TauCeti.MeasureTheory.Function.ConditionalExpectation.MeasurePreserving
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2

/-!
# `L²` Square-Summable Projection Criterion for Stationary Coboundaries (Corollary 2)

This module formalizes the `L²` characterization in Corollary 2 of Dalibor Volný,
*Martingale approximation of non-stationary stochastic processes* (`arXiv:2311.03134`, Section 1,
lines 233–240): when `L = L²(μ)`, the stationary martingale-coboundary decomposition
`f = m + g - g ∘ T` holds if and only if the tail projection series `∑_{j=n}^∞ P_0(f ∘ T^j)` and
`∑_{j=n}^∞ P_0(f ∘ T^{-j})` converge in `L²(μ)` for every `n ≥ 1` and
`∑_{n=1}^∞ (‖∑_{j=n}^∞ P_0(f ∘ T^j)‖₂² + ‖∑_{j=n}^∞ P_0(f ∘ T^{-j})‖₂²) < ∞`.

## Main declarations

* `Papers.arxiv_2311_03134.corollary_2_L2_iff`

## Source correspondence

* `main.tex`, Section 1, Corollary 2 (lines 233–240).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2311_03134

section Corollary2L2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private lemma eventuallyEq_finset_sum''' {ι : Type*} (s : Finset ι) {f g : ι → Ω → ℝ}
    (h : ∀ i ∈ s, f i =ᵐ[μ] g i) : (∑ i ∈ s, f i) =ᵐ[μ] ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private structure SubSigma' (Ω : Type*) where
  sub : MeasurableSpace Ω

private lemma condExp_comp_zpow' (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    {ℳ : SubSigma' Ω} (hm : ℳ.sub ≤ mΩ) (k : ℤ)
    {h : Ω → ℝ} (hh : AEStronglyMeasurable h μ) :
    μ[fun ω ↦ h (((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ k) ω) |
        MeasurableSpace.comap (⇑((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ k)) ℳ.sub] =ᵐ[μ]
      fun ω ↦ μ[h | ℳ.sub] (((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ k) ω) :=
  (measurePreserving_equivPerm_zpow T hT k).condExp_comap hm hh

omit [IsProbabilityMeasure μ] in
private lemma eLpNorm_comp_zpow' (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ) (k : ℤ)
    {h : Ω → ℝ} (hh : AEStronglyMeasurable h μ) (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ h (((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ k) ω)) p μ = eLpNorm h p μ :=
  eLpNorm_comp_measurePreserving hh (measurePreserving_equivPerm_zpow T hT k)

omit [IsProbabilityMeasure μ] in
private lemma comap_stationaryFiltration_one' (T : Ω ≃ᵐ Ω) (ℳ : SubSigma' Ω)
    (hm : ℳ.sub ≤ mΩ) (hℳ_inv : ℳ.sub ≤ MeasurableSpace.comap T ℳ.sub) (i : ℤ) :
    MeasurableSpace.comap (⇑T) (stationaryFiltration T ℳ.sub hm hℳ_inv i) =
      stationaryFiltration T ℳ.sub hm hℳ_inv (i + 1) := by
  have hcoe : (⇑T : Ω → Ω) = ⇑((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ (1 : ℤ)) := by
    simp [MeasurableEquiv.coe_toEquiv]
  rw [hcoe]; exact comap_zpow_stationaryFiltration T ℳ.sub hm hℳ_inv i 1

omit [IsProbabilityMeasure μ] in
private lemma comap_filtrationSup_stationaryFiltration' (T : Ω ≃ᵐ Ω) (ℳ : SubSigma' Ω)
    (hm : ℳ.sub ≤ mΩ) (hℳ_inv : ℳ.sub ≤ MeasurableSpace.comap T ℳ.sub) :
    MeasurableSpace.comap T (filtrationSup (stationaryFiltration T ℳ.sub hm hℳ_inv)) =
      filtrationSup (stationaryFiltration T ℳ.sub hm hℳ_inv) := by
  apply le_antisymm
  · refine MeasurableSpace.comap_le_iff_le_map.mpr (iSup_le fun i ↦ ?_)
    rw [← MeasurableSpace.comap_le_iff_le_map, comap_stationaryFiltration_one']
    exact le_filtrationSup _ _
  · refine iSup_le fun i ↦ ?_
    have h1 := comap_stationaryFiltration_one' T ℳ hm hℳ_inv (i - 1)
    rw [sub_add_cancel] at h1
    rw [← h1]; exact MeasurableSpace.comap_mono (le_filtrationSup _ _)

omit [IsProbabilityMeasure μ] in
private lemma comap_filtrationInf_stationaryFiltration' (T : Ω ≃ᵐ Ω) (ℳ : SubSigma' Ω)
    (hm : ℳ.sub ≤ mΩ) (hℳ_inv : ℳ.sub ≤ MeasurableSpace.comap T ℳ.sub) :
    MeasurableSpace.comap T (filtrationInf (stationaryFiltration T ℳ.sub hm hℳ_inv)) =
      filtrationInf (stationaryFiltration T ℳ.sub hm hℳ_inv) := by
  apply le_antisymm
  · refine le_iInf fun i ↦ ?_
    have h1 := comap_stationaryFiltration_one' T ℳ hm hℳ_inv (i - 1)
    rw [sub_add_cancel] at h1
    rw [← h1]; exact MeasurableSpace.comap_mono (filtrationInf_le _ _)
  · intro s hs
    refine ⟨⇑T.symm ⁻¹' s, MeasurableSpace.measurableSet_iInf.mpr fun i ↦ ?_, by ext ω; simp⟩
    have hsi : MeasurableSet[stationaryFiltration T ℳ.sub hm hℳ_inv (i + 1)] s :=
      (stationaryFiltration T ℳ.sub hm hℳ_inv).mono (by omega : i ≤ i + 1) _
        (MeasurableSpace.measurableSet_iInf.mp hs i)
    rw [← comap_stationaryFiltration_one' T ℳ hm hℳ_inv i] at hsi
    obtain ⟨t, ht, hts⟩ := hsi
    have heq : ⇑T.symm ⁻¹' s = t := by ext ω; simp [← hts]
    rwa [heq]

private noncomputable def condExpL2Proj {m : SubSigma' Ω} (hm : m.sub ≤ mΩ)
    (h : MeasureTheory.Lp ℝ 2 μ) : MeasureTheory.Lp ℝ 2 μ :=
  (condExpL2 ℝ ℝ hm h : MeasureTheory.Lp ℝ 2 μ)

private lemma condExpL2Proj_ae_eq_condExp {m : SubSigma' Ω} (hm : m.sub ≤ mΩ)
    (h : MeasureTheory.Lp ℝ 2 μ) :
    (condExpL2Proj hm h : Ω → ℝ) =ᵐ[μ] μ[(h : Ω → ℝ) | m.sub] := by
  have hmem := MeasureTheory.Lp.memLp h
  have h2 : (condExpL2 ℝ ℝ hm hmem.toLp : Ω → ℝ) =ᵐ[μ] (condExpL2Proj hm h : Ω → ℝ) := by
    rw [MeasureTheory.Lp.toLp_coeFn h hmem]; rfl
  exact h2.symm.trans (hmem.condExpL2_ae_eq_condExp (𝕜 := ℝ) hm)

omit [IsProbabilityMeasure μ] in
private lemma tendsto_Lp2_iff_eLpNorm {ι : Type*} {l : Filter ι}
    (u : ι → MeasureTheory.Lp ℝ 2 μ) (v : MeasureTheory.Lp ℝ 2 μ) :
    Tendsto u l (𝓝 v) ↔ Tendsto (fun i ↦ eLpNorm ((u i : Ω → ℝ) - (v : Ω → ℝ)) 2 μ) l (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : Tendsto (fun i ↦ ENNReal.ofReal ‖u i - v‖) l (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal h
    refine h1.congr fun i ↦ ?_
    rw [MeasureTheory.Lp.norm_def, ENNReal.ofReal_toReal (MeasureTheory.Lp.eLpNorm_ne_top _)]
    exact eLpNorm_congr_ae (MeasureTheory.Lp.coeFn_sub _ _)
  · refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).congr fun i ↦ ?_
    dsimp only [Function.comp_apply]
    rw [MeasureTheory.Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (MeasureTheory.Lp.coeFn_sub _ _).symm)

omit [IsProbabilityMeasure μ] in
private lemma coeFn_finset_sum_lp2 {ι : Type*} (s : Finset ι) (g : ι → MeasureTheory.Lp ℝ 2 μ) :
    ((∑ i ∈ s, g i : MeasureTheory.Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] ∑ i ∈ s, (g i : Ω → ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MeasureTheory.Lp.coeFn_zero ℝ 2 μ
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      filter_upwards [MeasureTheory.Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih] with ω h1 h2
      rw [h1, Pi.add_apply, h2, Pi.add_apply]

/-- **Corollary 2 (`L²` criterion)** (`arXiv:2311.03134`, Section 1, lines 233–240): when
`L = L²(μ)`, the stationary martingale-coboundary decomposition holds if and only if for every
`n ≥ 1` the tail projection series `∑_{j=n}^∞ P_0(f ∘ T^j)` and `∑_{j=n}^∞ P_0(f ∘ T^{-j})`
converge in `L²(μ)` and
`∑_{n=1}^∞ (‖∑_{j=n}^∞ P_0(f ∘ T^j)‖₂² + ‖∑_{j=n}^∞ P_0(f ∘ T^{-j})‖₂²) < ∞`, where
`P_0 h = E(h | ℳ) - E(h | comap T⁻¹ ℳ)`. -/
theorem corollary_2_L2_iff
    (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (ℳ : MeasurableSpace Ω) (hm : ℳ ≤ mΩ) (hℳ_inv : ℳ ≤ MeasurableSpace.comap T ℳ)
    (f : MeasureTheory.Lp ℝ 2 μ)
    (hf_meas : μ[(f : Ω → ℝ) |
        filtrationSup (@stationaryFiltration Ω mΩ T ℳ hm hℳ_inv)] =ᵐ[μ]
      (f : Ω → ℝ))
    (hf_inf : μ[(f : Ω → ℝ) | filtrationInf (@stationaryFiltration Ω mΩ T ℳ hm hℳ_inv)]
      =ᵐ[μ] 0) :
    (∃ (m g : MeasureTheory.Lp ℝ 2 μ) (m_fn : Ω → ℝ),
      IsMartingaleDiffSeq (@stationaryFiltration Ω mΩ T ℳ hm hℳ_inv) μ
        (fun i ω ↦ m_fn (((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ i) ω)) ∧
      (m : Ω → ℝ) =ᵐ[μ] m_fn ∧
      (f : Ω → ℝ) =ᵐ[μ]
        fun ω ↦ (m : Ω → ℝ) ω + (g : Ω → ℝ) ω - (g : Ω → ℝ) (T ω)) ↔
    let ℱ := @stationaryFiltration Ω mΩ T ℳ hm hℳ_inv
    let shiftL2 : ℤ → MeasureTheory.Lp ℝ 2 μ →ₗᵢ[ℝ] MeasureTheory.Lp ℝ 2 μ :=
      fun k ↦ @MeasureTheory.Lp.compMeasurePreservingₗᵢ Ω ℝ mΩ 2 μ _ Ω mΩ μ ℝ _ _ _ _
        (⇑((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ k))
        (@measurePreserving_equivPerm_zpow Ω mΩ μ T hT k)
    let P0 : MeasureTheory.Lp ℝ 2 μ → MeasureTheory.Lp ℝ 2 μ :=
      fun h ↦ Subtype.val (condExpL2 ℝ ℝ (m0 := mΩ) (ℱ.le' (-1)) h) -
        Subtype.val (condExpL2 ℝ ℝ (m0 := mΩ) (ℱ.le' (-2)) h)
    ∃ (u v : ℕ → MeasureTheory.Lp ℝ 2 μ),
      (∀ n : ℕ, 1 ≤ n →
        Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, P0 (shiftL2 ((n + j : ℕ) : ℤ) f))
          atTop (𝓝 (u n)) ∧
        Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, P0 (shiftL2 (-((n + j : ℕ) : ℤ)) f))
          atTop (𝓝 (v n))) ∧
      Summable (fun n : ℕ ↦ ‖u (n + 1)‖ ^ 2 + ‖v (n + 1)‖ ^ 2) := by
  obtain ⟨ℳ_box, hℳ_eq⟩ : ∃ m : SubSigma' Ω, m.sub = ℳ := ⟨⟨ℳ⟩, rfl⟩
  subst ℳ
  have hfwd := @stationaryL2_forward Ω mΩ μ _ T hT ℳ_box.sub hm hℳ_inv f
  have hbwd := @stationaryL2_backward Ω mΩ μ _ T hT ℳ_box.sub hm hℳ_inv f hf_meas hf_inf
  dsimp only at hfwd hbwd ⊢
  let e : Equiv.Perm Ω := @MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T
  generalize hℱ_eq : stationaryFiltration T ℳ_box.sub hm hℳ_inv = ℱ
  rw [hℱ_eq] at hf_meas hf_inf hfwd hbwd
  let shiftL2 : ℤ → MeasureTheory.Lp ℝ 2 μ →ₗᵢ[ℝ] MeasureTheory.Lp ℝ 2 μ :=
    fun k ↦ @MeasureTheory.Lp.compMeasurePreservingₗᵢ Ω ℝ mΩ 2 μ _ Ω mΩ μ ℝ _ _ _ _
      (⇑(e ^ k)) (@measurePreserving_equivPerm_zpow Ω mΩ μ T hT k)
  have hshift_ae : ∀ (k : ℤ) (x : MeasureTheory.Lp ℝ 2 μ),
      (shiftL2 k x : Ω → ℝ) =ᵐ[μ] fun ω ↦ (x : Ω → ℝ) ((e ^ k) ω) := fun k x ↦
    MeasureTheory.Lp.coeFn_compMeasurePreserving x (@measurePreserving_equivPerm_zpow Ω mΩ μ T hT k)
  have hshift_zero : ∀ x : MeasureTheory.Lp ℝ 2 μ, shiftL2 0 x = x := by
    intro x
    rw [MeasureTheory.Lp.ext_iff]
    filter_upwards [hshift_ae 0 x] with ω h1
    simpa using h1
  have hLp2_to_L1 : ∀ (u : ℕ → MeasureTheory.Lp ℝ 2 μ) (v : MeasureTheory.Lp ℝ 2 μ),
      Tendsto u atTop (𝓝 v) →
      Tendsto (fun N : ℕ ↦ eLpNorm ((u N : Ω → ℝ) - (v : Ω → ℝ)) 1 μ) atTop (𝓝 0) := by
    intro u v huv
    rw [tendsto_Lp2_iff_eLpNorm] at huv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds huv
      (fun _ ↦ bot_le) (fun N ↦ eLpNorm_le_eLpNorm_of_exponent_le one_le_two)
  let L2Space := DistInvariantSpace.ofLp μ 2
  let eL2 : MeasureTheory.Lp ℝ 2 μ ≃ₗᵢ[ℝ] L2Space.Carrier := DistInvariantSpace.ofLpEquiv μ 2
  have hL2_toLp1 : ∀ x : MeasureTheory.Lp ℝ 2 μ,
      (L2Space.toLp1 (eL2 x) : Ω → ℝ) =ᵐ[μ] (x : Ω → ℝ) := fun x ↦
    DistInvariantSpace.ofLp_toLp1_ofLpEquiv_ae_eq μ 2 x
  have hL2_law : ∀ (x : L2Space.Carrier) (g : Ω → ℝ), AEStronglyMeasurable g μ →
      Measure.map g μ = Measure.map (L2Space.toLp1 x : Ω → ℝ) μ →
      ∃ y : L2Space.Carrier, (L2Space.toLp1 y : Ω → ℝ) =ᵐ[μ] g := by
    intro x g hg hmap
    have hae_x : (L2Space.toLp1 x : Ω → ℝ) =ᵐ[μ] (eL2.symm x : Ω → ℝ) := by
      have h := hL2_toLp1 (eL2.symm x); rwa [eL2.apply_symm_apply] at h
    have hmem_x : MemLp (L2Space.toLp1 x : Ω → ℝ) 2 μ :=
      (MeasureTheory.Lp.memLp (eL2.symm x)).ae_eq hae_x.symm
    have heLp : eLpNorm g 2 μ = eLpNorm (L2Space.toLp1 x : Ω → ℝ) 2 μ := by
      have hg1 : eLpNorm id 2 (Measure.map g μ) = eLpNorm g 2 μ :=
        eLpNorm_map_measure aestronglyMeasurable_id hg.aemeasurable
      have hx1 : eLpNorm id 2 (Measure.map (L2Space.toLp1 x : Ω → ℝ) μ) =
          eLpNorm (L2Space.toLp1 x : Ω → ℝ) 2 μ :=
        eLpNorm_map_measure aestronglyMeasurable_id hmem_x.aestronglyMeasurable.aemeasurable
      rw [← hg1, ← hx1, hmap]
    have hmem_g : MemLp g 2 μ := by
      change eLpNorm g 2 μ < ∞; rw [heLp]; exact hmem_x.eLpNorm_lt_top
    exact ⟨eL2 (hmem_g.toLp g), (hL2_toLp1 (hmem_g.toLp g)).trans (MemLp.coeFn_toLp hmem_g)⟩
  have hf_meas' : μ[(L2Space.toLp1 (eL2 f) : Ω → ℝ) | filtrationSup ℱ] =ᵐ[μ]
      (L2Space.toLp1 (eL2 f) : Ω → ℝ) :=
    (condExp_congr_ae (hL2_toLp1 f)).trans (hf_meas.trans (hL2_toLp1 f).symm)
  have hf_inf' : μ[(L2Space.toLp1 (eL2 f) : Ω → ℝ) | filtrationInf ℱ] =ᵐ[μ] 0 :=
    (condExp_congr_ae (hL2_toLp1 f)).trans hf_inf
  let S : ℕ → MeasureTheory.Lp ℝ 2 μ := fun N ↦
    ∑ k ∈ Finset.range N, condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 (k : ℤ) f)
  let B : ℕ → MeasureTheory.Lp ℝ 2 μ := fun N ↦
    ∑ k ∈ Finset.range N,
      (shiftL2 (-(k : ℤ)) f - condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 (-(k : ℤ)) f))
  have hdecomp_iff_L2 :
      (∃ (m g : MeasureTheory.Lp ℝ 2 μ) (m_fn : Ω → ℝ),
        IsMartingaleDiffSeq ℱ μ (fun i ω ↦ m_fn ((e ^ i) ω)) ∧
        (m : Ω → ℝ) =ᵐ[μ] m_fn ∧
        (f : Ω → ℝ) =ᵐ[μ] fun ω ↦ (m : Ω → ℝ) ω + (g : Ω → ℝ) ω - (g : Ω → ℝ) (T ω)) ↔
      (∃ V₀ W₀ : MeasureTheory.Lp ℝ 2 μ,
        Tendsto S atTop (𝓝 V₀) ∧ Tendsto B atTop (𝓝 W₀)) := by
    constructor
    · rintro ⟨m, g, m_fn, hm_mds, hm_ae, hf_decomp⟩
      let g₁ : MeasureTheory.Lp ℝ 2 μ :=
        g - condExpL2Proj (m := ⟨filtrationInf ℱ⟩) (filtrationInf_le_ambient ℱ) g
      let g₂ : MeasureTheory.Lp ℝ 2 μ :=
        condExpL2Proj (m := ⟨filtrationSup ℱ⟩) (filtrationSup_le ℱ) g₁
      have hg_inf : μ[(g₁ : Ω → ℝ) | filtrationInf ℱ] =ᵐ[μ] 0 := by
        have hg1 : (g₁ : Ω → ℝ) =ᵐ[μ] (g : Ω → ℝ) - μ[(g : Ω → ℝ) | filtrationInf ℱ] :=
          (MeasureTheory.Lp.coeFn_sub _ _).trans
            (EventuallyEq.rfl.sub (condExpL2Proj_ae_eq_condExp (m := ⟨filtrationInf ℱ⟩) _ _))
        have hce := condExp_congr_ae (m := filtrationInf ℱ) (μ := μ) hg1
        have hsub := condExp_sub ((MeasureTheory.Lp.memLp g).integrable one_le_two)
          (integrable_condExp : Integrable (μ[(g : Ω → ℝ) | filtrationInf ℱ]) μ)
          (filtrationInf ℱ)
        have hidem : μ[μ[(g : Ω → ℝ) | filtrationInf ℱ] | filtrationInf ℱ] =
            μ[(g : Ω → ℝ) | filtrationInf ℱ] :=
          condExp_of_stronglyMeasurable (filtrationInf_le_ambient ℱ)
            stronglyMeasurable_condExp integrable_condExp
        filter_upwards [hce, hsub] with ω ha hb
        simp [ha, hb, hidem]
      have hg_inf_inv : μ[(g : Ω → ℝ) | filtrationInf ℱ] =ᵐ[μ]
          fun ω ↦ μ[(g : Ω → ℝ) | filtrationInf ℱ] (T ω) := by
        have hce_T := hT.condExp_comap (filtrationInf_le_ambient ℱ)
          (MeasureTheory.Lp.aestronglyMeasurable (μ := μ) g)
        have hcomap_inf : MeasurableSpace.comap T (filtrationInf ℱ) = filtrationInf ℱ := by
          rw [← hℱ_eq]
          exact comap_filtrationInf_stationaryFiltration' T ℳ_box hm hℳ_inv
        rw [hcomap_inf] at hce_T
        change μ[fun ω ↦ (g : Ω → ℝ) (T ω) | filtrationInf ℱ] =ᵐ[μ]
          fun ω ↦ μ[(g : Ω → ℝ) | filtrationInf ℱ] (T ω) at hce_T
        have hce_decomp := condExp_congr_ae (m := filtrationInf ℱ) (μ := μ) hf_decomp
        have hg_int := (MeasureTheory.Lp.memLp g).integrable one_le_two
        have hg_T_int : Integrable (fun ω ↦ (g : Ω → ℝ) (T ω)) μ :=
          (hT.integrable_comp_emb T.measurableEmbedding).mpr hg_int
        have hsub1 := condExp_sub
          (((MeasureTheory.Lp.memLp m).integrable one_le_two).add hg_int)
          hg_T_int (filtrationInf ℱ)
        change μ[fun ω ↦ (m : Ω → ℝ) ω + (g : Ω → ℝ) ω - (g : Ω → ℝ) (T ω) | filtrationInf ℱ]
            =ᵐ[μ]
          μ[fun ω ↦ (m : Ω → ℝ) ω + (g : Ω → ℝ) ω | filtrationInf ℱ] -
            μ[fun ω ↦ (g : Ω → ℝ) (T ω) | filtrationInf ℱ] at hsub1
        have hadd1 := condExp_add ((MeasureTheory.Lp.memLp m).integrable one_le_two)
          hg_int (filtrationInf ℱ)
        change μ[fun ω ↦ (m : Ω → ℝ) ω + (g : Ω → ℝ) ω | filtrationInf ℱ] =ᵐ[μ]
          μ[(m : Ω → ℝ) | filtrationInf ℱ] + μ[(g : Ω → ℝ) | filtrationInf ℱ] at hadd1
        have hm0 : μ[(m : Ω → ℝ) | filtrationInf ℱ] =ᵐ[μ] 0 := by
          have h1 := condExp_congr_ae (m := filtrationInf ℱ) (μ := μ) hm_ae
          have h2 := hm_mds.condExp_ae_eq_zero_of_le (m := -1) (j := 0) (by omega)
          simp only [zpow_zero, Equiv.Perm.coe_one, id_eq] at h2
          have h3 : μ[m_fn | filtrationInf ℱ] =ᵐ[μ] 0 := by
            have ht : μ[μ[m_fn | ℱ (-1)] | filtrationInf ℱ] =ᵐ[μ] μ[m_fn | filtrationInf ℱ] :=
              condExp_condExp_of_le (m₁ := filtrationInf ℱ) (m₂ := ℱ (-1)) (m₀ := mΩ)
                (filtrationInf_le ℱ (-1)) (ℱ.le (-1)) (f := m_fn)
            have hc := condExp_congr_ae (m := filtrationInf ℱ) (μ := μ) h2
            rw [condExp_zero] at hc
            exact ht.symm.trans hc
          exact h1.trans h3
        filter_upwards [hf_inf, hce_decomp, hsub1, hadd1, hm0, hce_T] with ω h1 h2 h3 h4 h5 h6
        simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3 h4 h5 h6
        linarith
      have hg2_decomp : (f : Ω → ℝ) =ᵐ[μ]
          fun ω ↦ (m : Ω → ℝ) ω + (g₂ : Ω → ℝ) ω - (g₂ : Ω → ℝ) (T ω) := by
        have hg1_coe : (g₁ : Ω → ℝ) =ᵐ[μ] (g : Ω → ℝ) - μ[(g : Ω → ℝ) | filtrationInf ℱ] :=
          (MeasureTheory.Lp.coeFn_sub _ _).trans
            (EventuallyEq.rfl.sub (condExpL2Proj_ae_eq_condExp (m := ⟨filtrationInf ℱ⟩) _ _))
        have hg1_T : (fun ω ↦ (g₁ : Ω → ℝ) (T ω)) =ᵐ[μ]
            fun ω ↦ (g : Ω → ℝ) (T ω) - μ[(g : Ω → ℝ) | filtrationInf ℱ] (T ω) :=
          hT.quasiMeasurePreserving.ae_eq_comp hg1_coe
        have hm_sup : μ[m_fn | filtrationSup ℱ] = m_fn :=
          condExp_of_stronglyMeasurable (filtrationSup_le ℱ)
            ((hm_mds.1 0).mono (le_filtrationSup ℱ 0)) (hm_mds.2.1 0)
        have hm_int : Integrable m_fn μ := by simpa using hm_mds.2.1 0
        have hfm_ce : μ[(f : Ω → ℝ) - m_fn | filtrationSup ℱ] =ᵐ[μ] (f : Ω → ℝ) - m_fn := by
          have hsub := condExp_sub ((MeasureTheory.Lp.memLp f).integrable one_le_two)
            hm_int (filtrationSup ℱ)
          filter_upwards [hsub, hf_meas] with ω ha hb
          simp only [Pi.sub_apply] at ha hb ⊢
          rw [ha, hb, hm_sup]
        have hg1_diff : (g₁ : Ω → ℝ) - (fun ω ↦ (g₁ : Ω → ℝ) (T ω)) =ᵐ[μ]
            (f : Ω → ℝ) - m_fn := by
          filter_upwards [hf_decomp, hm_ae, hg1_coe, hg1_T, hg_inf_inv] with ω h1 h2 h3 h4 h5
          simp only [Pi.sub_apply] at h3 h4 ⊢
          linarith
        have hce_g1 : μ[(g₁ : Ω → ℝ) - (fun ω ↦ (g₁ : Ω → ℝ) (T ω)) | filtrationSup ℱ] =ᵐ[μ]
            (f : Ω → ℝ) - m_fn :=
          (condExp_congr_ae hg1_diff).trans hfm_ce
        have hg1_int := (MeasureTheory.Lp.memLp g₁).integrable one_le_two
        have hg1_T_int : Integrable (fun ω ↦ (g₁ : Ω → ℝ) (T ω)) μ :=
          (hT.integrable_comp_emb T.measurableEmbedding).mpr hg1_int
        have hsub_sup := condExp_sub hg1_int hg1_T_int (filtrationSup ℱ)
        have hce_g1_T := hT.condExp_comap (filtrationSup_le ℱ)
          (MeasureTheory.Lp.aestronglyMeasurable (μ := μ) g₁)
        have hcomap_sup : MeasurableSpace.comap T (filtrationSup ℱ) = filtrationSup ℱ := by
          rw [← hℱ_eq]
          exact comap_filtrationSup_stationaryFiltration' T ℳ_box hm hℳ_inv
        rw [hcomap_sup] at hce_g1_T
        change μ[fun ω ↦ (g₁ : Ω → ℝ) (T ω) | filtrationSup ℱ] =ᵐ[μ]
          fun ω ↦ μ[(g₁ : Ω → ℝ) | filtrationSup ℱ] (T ω) at hce_g1_T
        have hg2_coe := condExpL2Proj_ae_eq_condExp (m := ⟨filtrationSup ℱ⟩) (filtrationSup_le ℱ) g₁
        have hg2_T : (fun ω ↦ (g₂ : Ω → ℝ) (T ω)) =ᵐ[μ]
            fun ω ↦ μ[(g₁ : Ω → ℝ) | filtrationSup ℱ] (T ω) :=
          hT.quasiMeasurePreserving.ae_eq_comp hg2_coe
        filter_upwards [hce_g1, hsub_sup, hce_g1_T, hg2_coe, hg2_T, hm_ae] with
          ω ha hb hc hd he hf
        dsimp only [g₂] at ha hb hc hd he ⊢
        simp only [Pi.sub_apply] at ha hb hc
        linarith
      have hg2_sup : μ[(g₂ : Ω → ℝ) | filtrationSup ℱ] =ᵐ[μ] (g₂ : Ω → ℝ) := by
        have hg2_coe := condExpL2Proj_ae_eq_condExp (m := ⟨filtrationSup ℱ⟩) (filtrationSup_le ℱ) g₁
        have hce := condExp_congr_ae (m := filtrationSup ℱ) (μ := μ) hg2_coe
        have hidem : μ[μ[(g₁ : Ω → ℝ) | filtrationSup ℱ] | filtrationSup ℱ] =
            μ[(g₁ : Ω → ℝ) | filtrationSup ℱ] :=
          condExp_of_stronglyMeasurable (filtrationSup_le ℱ)
            stronglyMeasurable_condExp integrable_condExp
        exact hce.trans ((EventuallyEq.of_eq hidem).trans hg2_coe.symm)
      have hg2_inf : μ[(g₂ : Ω → ℝ) | filtrationInf ℱ] =ᵐ[μ] 0 := by
        have hg2_coe := condExpL2Proj_ae_eq_condExp (m := ⟨filtrationSup ℱ⟩) (filtrationSup_le ℱ) g₁
        have hce := condExp_congr_ae (m := filtrationInf ℱ) (μ := μ) hg2_coe
        have htower :
            μ[μ[(g₁ : Ω → ℝ) | filtrationSup ℱ] | filtrationInf ℱ] =ᵐ[μ]
              μ[(g₁ : Ω → ℝ) | filtrationInf ℱ] :=
          condExp_condExp_of_le (m₁ := filtrationInf ℱ) (m₂ := filtrationSup ℱ) (m₀ := mΩ)
            (iInf_le_iSup (f := fun j : ℤ ↦ ℱ j)) (filtrationSup_le ℱ) (f := (g₁ : Ω → ℝ))
        exact hce.trans (htower.trans hg_inf)
      let X : ℤ → MeasureTheory.Lp ℝ 2 μ := fun i ↦ shiftL2 i f
      let Y : ℤ → MeasureTheory.Lp ℝ 2 μ := fun i ↦ shiftL2 i m
      let U : ℤ → MeasureTheory.Lp ℝ 2 μ := fun i ↦ shiftL2 i g₂
      let Y_fn : ℤ → Ω → ℝ := fun i ω ↦ m_fn ((e ^ i) ω)
      have hY_ae : ∀ i : ℤ, (Y i : Ω → ℝ) =ᵐ[μ] Y_fn i := fun i ↦
        (hshift_ae i m).trans
          ((@measurePreserving_equivPerm_zpow Ω mΩ μ T hT i).quasiMeasurePreserving.ae_eq_comp
            hm_ae)
      have hX_decomp : ∀ i : ℤ, (X i : Ω → ℝ) =ᵐ[μ]
          (Y i : Ω → ℝ) + (U i : Ω → ℝ) - (U (i + 1) : Ω → ℝ) := by
        intro i
        have hmp := @measurePreserving_equivPerm_zpow Ω mΩ μ T hT i
        have hshift_decomp := hmp.quasiMeasurePreserving.ae_eq_comp hg2_decomp
        have hpow1 : ∀ ω : Ω, T ((e ^ i) ω) = (e ^ (i + 1)) ω := by
          intro ω
          have hcoe : (⇑T : Ω → Ω) = ⇑e := by simp [e, MeasurableEquiv.coe_toEquiv]
          have heq : e ^ (i + 1) = e * e ^ i := by rw [add_comm, zpow_add, zpow_one]
          rw [hcoe, heq]
          rfl
        have he_eq : (@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) = e := rfl
        filter_upwards [hshift_ae i f, hshift_ae i m, hshift_ae i g₂, hshift_ae (i + 1) g₂,
          hshift_decomp] with ω h1 h2 h3 h4 h5
        simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, he_eq, hpow1] at h5 ⊢
        rw [h1, h2, h3, h4, h5]
      have hU_fwd : ∀ k : ℤ, Tendsto (fun i : ℕ ↦
          eLpNorm (μ[(U (k + (i : ℤ)) : Ω → ℝ) | ℱ k]) 2 μ) atTop (𝓝 0) := by
        intro k
        have hbot := tendsto_eLpNorm_condExp_atBot ℱ 0 one_le_two (by norm_num)
          (MeasureTheory.Lp.memLp g₂)
        have hbot0 : Tendsto (fun i : ℕ ↦
            eLpNorm (μ[(g₂ : Ω → ℝ) | ℱ (0 - (i : ℤ))]) 2 μ) atTop (𝓝 0) := by
          refine hbot.congr fun i ↦ eLpNorm_congr_ae ?_
          filter_upwards [hg2_inf] with ω h1; simp [h1]
        refine hbot0.congr fun i ↦ ?_
        have hce1 := condExp_congr_ae (m := ℱ k) (μ := μ) (hshift_ae (k + (i : ℤ)) g₂)
        have hcomap : ℱ k = MeasurableSpace.comap (⇑(e ^ (k + (i : ℤ))))
            (ℱ (0 - (i : ℤ))) := by
          rw [← hℱ_eq]
          have := @comap_zpow_stationaryFiltration Ω mΩ T ℳ_box.sub hm hℳ_inv
            (0 - (i : ℤ)) (k + (i : ℤ))
          have hidx : 0 - (i : ℤ) + (k + (i : ℤ)) = k := by ring
          rw [hidx] at this; exact this.symm
        have hce2 := condExp_comp_zpow' T hT (ℳ := ⟨ℱ (0 - (i : ℤ))⟩) (ℱ.le _) (k + (i : ℤ))
          (MeasureTheory.Lp.aestronglyMeasurable (μ := μ) g₂)
        rw [← hcomap] at hce2
        rw [eLpNorm_congr_ae (hce1.trans hce2)]
        have hmeas_ce : AEStronglyMeasurable (μ[(g₂ : Ω → ℝ) | ℱ (0 - (i : ℤ))]) μ :=
          ((stronglyMeasurable_condExp (m := ℱ (0 - (i : ℤ)))
            (f := (g₂ : Ω → ℝ))).mono (ℱ.le (0 - (i : ℤ)))).aestronglyMeasurable
        exact (eLpNorm_comp_zpow' T hT (k + (i : ℤ)) hmeas_ce 2).symm
      have hU_bwd : ∀ k : ℤ, Tendsto (fun i : ℕ ↦
          eLpNorm ((U (k - (i : ℤ)) : Ω → ℝ) -
            μ[(U (k - (i : ℤ)) : Ω → ℝ) | ℱ k]) 2 μ) atTop (𝓝 0) := by
        intro k
        have htop := tendsto_eLpNorm_condExp_atTop ℱ 0 (p := 2) (by norm_num)
          (MeasureTheory.Lp.memLp g₂)
        have htop0 : Tendsto (fun i : ℕ ↦
            eLpNorm ((g₂ : Ω → ℝ) - μ[(g₂ : Ω → ℝ) | ℱ (0 + (i : ℤ))]) 2 μ) atTop (𝓝 0) := by
          refine htop.congr fun i ↦ ?_
          rw [← eLpNorm_neg, neg_sub]
          refine eLpNorm_congr_ae ?_
          filter_upwards [hg2_sup] with ω h1; simp [h1]
        refine htop0.congr fun i ↦ ?_
        have hcomap : ℱ k = MeasurableSpace.comap (⇑(e ^ (k - (i : ℤ))))
            (ℱ (0 + (i : ℤ))) := by
          rw [← hℱ_eq]
          have := @comap_zpow_stationaryFiltration Ω mΩ T ℳ_box.sub hm hℳ_inv
            (0 + (i : ℤ)) (k - (i : ℤ))
          have hidx : 0 + (i : ℤ) + (k - (i : ℤ)) = k := by ring
          rw [hidx] at this; exact this.symm
        have hce1 := condExp_congr_ae (m := ℱ k) (μ := μ) (hshift_ae (k - (i : ℤ)) g₂)
        have hce2 := condExp_comp_zpow' T hT (ℳ := ⟨ℱ (0 + (i : ℤ))⟩) (ℱ.le _) (k - (i : ℤ))
          (MeasureTheory.Lp.aestronglyMeasurable (μ := μ) g₂)
        rw [← hcomap] at hce2
        have hae_sub : (U (k - (i : ℤ)) : Ω → ℝ) -
            μ[(U (k - (i : ℤ)) : Ω → ℝ) | ℱ k] =ᵐ[μ]
            fun ω ↦ ((g₂ : Ω → ℝ) - μ[(g₂ : Ω → ℝ) | ℱ (0 + (i : ℤ))])
              ((e ^ (k - (i : ℤ))) ω) := by
          filter_upwards [hshift_ae (k - (i : ℤ)) g₂, hce1, hce2] with ω h1 h2 h3
          simp only [Pi.sub_apply]; rw [h1, h2, h3]
        rw [eLpNorm_congr_ae hae_sub]
        have hmeas_sub : AEStronglyMeasurable
            ((g₂ : Ω → ℝ) - μ[(g₂ : Ω → ℝ) | ℱ (0 + (i : ℤ))]) μ :=
          (MeasureTheory.Lp.aestronglyMeasurable (μ := μ) g₂).sub
            (((stronglyMeasurable_condExp (m := ℱ (0 + (i : ℤ)))
              (f := (g₂ : Ω → ℝ))).mono (ℱ.le (0 + (i : ℤ)))).aestronglyMeasurable)
        exact (eLpNorm_comp_zpow' T hT (k - (i : ℤ)) hmeas_sub 2).symm
      obtain ⟨V₀, W'_0, hV₀, hW'₀⟩ :=
        ((corollary_3_Lp ℱ 2 (by norm_num) X).mp ⟨Y, U, Y_fn, hm_mds, hY_ae, hX_decomp,
          hU_fwd, hU_bwd⟩) 0
      refine ⟨V₀, W'_0 + (f - condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) f), ?_, ?_⟩
      · rw [tendsto_Lp2_iff_eLpNorm]
        refine hV₀.congr fun N ↦ eLpNorm_congr_ae ?_
        have hsum := eventuallyEq_finset_sum''' (Finset.range N) fun k _ ↦
          condExpL2Proj_ae_eq_condExp (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 (k : ℤ) f)
        have hcoeSum := coeFn_finset_sum_lp2 (Finset.range N) fun k ↦
          condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 (k : ℤ) f)
        have hF : ℱ (0 - 1) = ℱ (-1) := by ring_nf
        filter_upwards [hsum, hcoeSum] with ω h1 h2
        simp only [hF, zero_add, Pi.sub_apply, Finset.sum_apply] at h1 h2 ⊢
        rw [h2, h1]
      · rw [tendsto_Lp2_iff_eLpNorm]
        refine (tendsto_add_atTop_iff_nat 1).mp (hW'₀.congr fun N ↦ ?_)
        refine eLpNorm_congr_ae ?_
        have hF : ℱ (0 - 1) = ℱ (-1) := by ring_nf
        have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
          ext k
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
          omega
        have h0_not_mem : (0 : ℕ) ∉ Finset.Icc 1 N := by simp
        have hcoeB := coeFn_finset_sum_lp2 (Finset.range (N + 1)) fun k ↦
          shiftL2 (-(k : ℤ)) f -
            condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 (-(k : ℤ)) f)
        have hsum_shift := eventuallyEq_finset_sum''' (Finset.Icc 1 N) fun i _ ↦
          (MeasureTheory.Lp.coeFn_sub (shiftL2 (-(i : ℤ)) f)
            (condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 (-(i : ℤ)) f))).trans
            (EventuallyEq.rfl.sub
              (condExpL2Proj_ae_eq_condExp (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 (-(i : ℤ)) f)))
        filter_upwards [hcoeB, hsum_shift,
          MeasureTheory.Lp.coeFn_sub (shiftL2 (-(0 : ℕ) : ℤ) f)
            (condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 (-(0 : ℕ) : ℤ) f)),
          MeasureTheory.Lp.coeFn_add W'_0
            (f - condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) f),
          MeasureTheory.Lp.coeFn_sub f (condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) f),
          condExpL2Proj_ae_eq_condExp (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) f] with ω h0 h1 h0s h2 h3 h4
        have hzero0 : (shiftL2 (-(0 : ℕ) : ℤ) f : Ω → ℝ) ω = (f : Ω → ℝ) ω := by
          simp [hshift_zero]
        have hzeroP : (condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1))
            (shiftL2 (-(0 : ℕ) : ℤ) f) : Ω → ℝ) ω =
            (condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) f : Ω → ℝ) ω := by
          simp [hshift_zero]
        have hneg_cast : ∀ i : ℕ, 0 - (i : ℤ) = -(i : ℤ) := fun i ↦ zero_sub _
        have hsum_eq : (∑ i ∈ Finset.Icc 1 N, ((X (0 - (i : ℤ)) : Ω → ℝ) ω -
            μ[(X (0 - (i : ℤ)) : Ω → ℝ) | ℱ (-1)] ω)) =
            ∑ i ∈ Finset.Icc 1 N, ((shiftL2 (-(i : ℤ)) f : Ω → ℝ) ω -
              μ[(shiftL2 (-(i : ℤ)) f : Ω → ℝ) | ℱ (-1)] ω) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [X, hneg_cast]
        have hsplit := Finset.sum_insert (s := Finset.Icc 1 N) (a := 0) (f := fun k ↦
          ((shiftL2 (-(k : ℤ)) f -
            condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 (-(k : ℤ)) f) :
              MeasureTheory.Lp ℝ 2 μ) : Ω → ℝ) ω) h0_not_mem
        rw [← hrange] at hsplit
        dsimp only [B]
        simp only [Nat.cast_zero, Pi.sub_apply, Finset.sum_apply] at h0 h0s h1
        simp only [Pi.add_apply, Pi.sub_apply] at h2 h3 h4
        simp only [Nat.cast_zero, Pi.sub_apply, Finset.sum_apply] at hzero0 hzeroP hsplit ⊢
        rw [hF, hsum_eq, h0, hsplit, h0s, hzero0, hzeroP, h1, h2, h3, h4]
        ring
    · rintro ⟨V₀, W₀, hV₀, hW₀⟩
      have hV₀_L1 := hLp2_to_L1 S V₀ hV₀
      have hW₀_L1 := hLp2_to_L1 B W₀ hW₀
      have hV₀_L2Space : Tendsto
          (fun N : ℕ ↦ eLpNorm
            ((∑ k ∈ Finset.range N,
              μ[fun ω ↦ (L2Space.toLp1 (eL2 f) : Ω → ℝ) ((e ^ (k : ℤ)) ω) |
                ℳ_box.sub]) - (L2Space.toLp1 (eL2 V₀) : Ω → ℝ)) 1 μ)
          atTop (𝓝 0) := by
        refine hV₀_L1.congr fun N ↦ eLpNorm_congr_ae ?_
        have hcoeSum := coeFn_finset_sum_lp2 (Finset.range N) fun k ↦
          condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 (k : ℤ) f)
        have hsum : (∑ k ∈ Finset.range N,
            (condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 (k : ℤ) f) : Ω → ℝ)) =ᵐ[μ]
            ∑ k ∈ Finset.range N,
              μ[fun ω ↦ (L2Space.toLp1 (eL2 f) : Ω → ℝ) ((e ^ (k : ℤ)) ω) | ℳ_box.sub] := by
          refine eventuallyEq_finset_sum''' (Finset.range N) fun k _ ↦ ?_
          have hF1 : ℱ (-1) = ℳ_box.sub := by
            rw [← hℱ_eq]; exact stationaryFiltration_neg_one T ℳ_box.sub hm hℳ_inv
          refine (condExpL2Proj_ae_eq_condExp (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 (k : ℤ) f)).trans
            ?_
          simp only [hF1]
          refine condExp_congr_ae (m := ℳ_box.sub) (μ := μ) ((hshift_ae (k : ℤ) f).trans ?_)
          exact (@measurePreserving_equivPerm_zpow Ω mΩ μ T hT
            (k : ℤ)).quasiMeasurePreserving.ae_eq_comp (hL2_toLp1 f).symm
        filter_upwards [hcoeSum, hsum, hL2_toLp1 V₀] with ω hc h1 h2
        simp only [Pi.sub_apply]
        rw [hc, h1, h2]
      have hW₀_L2Space : Tendsto
          (fun N : ℕ ↦ eLpNorm
            ((∑ k ∈ Finset.range N,
              ((fun ω ↦ (L2Space.toLp1 (eL2 f) : Ω → ℝ) ((e ^ (-(k : ℤ))) ω)) -
                μ[fun ω ↦ (L2Space.toLp1 (eL2 f) : Ω → ℝ) ((e ^ (-(k : ℤ))) ω) |
                  ℳ_box.sub])) -
              (L2Space.toLp1 (eL2 W₀) : Ω → ℝ)) 1 μ)
          atTop (𝓝 0) := by
        refine hW₀_L1.congr fun N ↦ eLpNorm_congr_ae ?_
        have hcoeSum := coeFn_finset_sum_lp2 (Finset.range N) fun k ↦
          shiftL2 (-(k : ℤ)) f -
            condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 (-(k : ℤ)) f)
        have hsum := eventuallyEq_finset_sum''' (Finset.range N) fun k _ ↦ by
          have hs_ae' : (shiftL2 (-(k : ℤ)) f : Ω → ℝ) =ᵐ[μ]
              fun ω ↦ (L2Space.toLp1 (eL2 f) : Ω → ℝ) ((e ^ (-(k : ℤ))) ω) :=
            (hshift_ae (-(k : ℤ)) f).trans
              ((@measurePreserving_equivPerm_zpow Ω mΩ μ T hT
                (-(k : ℤ))).quasiMeasurePreserving.ae_eq_comp (hL2_toLp1 f).symm)
          have hF1 : ℱ (-1) = ℳ_box.sub := by
            rw [← hℱ_eq]; exact stationaryFiltration_neg_one T ℳ_box.sub hm hℳ_inv
          have hce :
              (condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 (-(k : ℤ)) f) : Ω → ℝ) =ᵐ[μ]
                μ[fun ω ↦ (L2Space.toLp1 (eL2 f) : Ω → ℝ) ((e ^ (-(k : ℤ))) ω) | ℳ_box.sub] := by
            refine (condExpL2Proj_ae_eq_condExp (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) _).trans ?_
            simp only [hF1]
            exact condExp_congr_ae hs_ae'
          exact (MeasureTheory.Lp.coeFn_sub _ _).trans (hs_ae'.sub hce)
        filter_upwards [hcoeSum, hsum, hL2_toLp1 W₀] with ω hc h1 h2
        simp only [Pi.sub_apply]
        rw [hc, h1, h2]
      obtain ⟨m_c, g_c, m_fn, hm_mds, hm_ae, hf_decomp⟩ :=
        (corollary_2_equiv L2Space hL2_law T hT ℳ_box.sub hm hℳ_inv
          (eL2 f) (by rwa [hℱ_eq]) (by rwa [hℱ_eq])).mpr
          ⟨eL2 V₀, eL2 W₀, hV₀_L2Space, hW₀_L2Space⟩
      refine ⟨eL2.symm m_c, eL2.symm g_c, m_fn, by rwa [← hℱ_eq], ?_, ?_⟩
      · have hm_coe := (hL2_toLp1 (eL2.symm m_c)).symm
        rw [eL2.apply_symm_apply] at hm_coe
        exact hm_coe.trans hm_ae
      · have hm_coe := (hL2_toLp1 (eL2.symm m_c)).symm
        rw [eL2.apply_symm_apply] at hm_coe
        have hg_coe := (hL2_toLp1 (eL2.symm g_c)).symm
        rw [eL2.apply_symm_apply] at hg_coe
        have hg_T := hT.quasiMeasurePreserving.ae_eq_comp hg_coe
        filter_upwards [hL2_toLp1 f, hf_decomp, hm_coe, hg_coe, hg_T] with ω h1 h2 h3 h4 h5
        simp only [Function.comp_apply] at h5
        rw [← h1, h2, ← h3, ← h4, ← h5]
  dsimp only [S, B, e, shiftL2, condExpL2Proj] at hdecomp_iff_L2
  convert hdecomp_iff_L2.trans ⟨hfwd, hbwd⟩ using 20

end Corollary2L2

end Papers.arxiv_2311_03134
