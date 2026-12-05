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

import Papers.arxiv_2311_03134.Corollary3
import TauCeti.MeasureTheory.Function.ConditionalExpectation.MeasurePreserving
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# `L²` Conditional-Expectation Projections and Shift Helpers for Corollary 2

This module provides the `L²(μ)` conditional-expectation projection operators, orthogonality
identities, shift equivariance lemmas, and the forward (`(→)`) implication for the `L²`
characterization in Corollary 2 of Dalibor Volný, *Martingale approximation of non-stationary
stochastic processes* (`arXiv:2311.03134`, Section 1, lines 233–240).

## Main declarations

* `Papers.arxiv_2311_03134.measurePreserving_equivPerm_zpow`
* `Papers.arxiv_2311_03134.stationaryL2_forward`

## Source correspondence

* `main.tex`, Section 1, Corollary 2 (lines 233–240).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2311_03134

section StationaryL2Helpers

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private lemma eventuallyEq_finset_sum_l2 {ι : Type*} (s : Finset ι) {f g : ι → Ω → ℝ}
    (h : ∀ i ∈ s, f i =ᵐ[μ] g i) :
    (∑ i ∈ s, f i) =ᵐ[μ] ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma measurable_equivPerm_zpow_l2 (T : Ω ≃ᵐ Ω) (k : ℤ) :
    Measurable (⇑((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ k)) := by
  let e : Equiv.Perm Ω := @MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T
  change Measurable (⇑(e ^ k))
  have he : Measurable (⇑e) := by
    simpa [e, MeasurableEquiv.coe_toEquiv] using T.measurable
  have heinv : Measurable (⇑(e⁻¹)) := by
    have hcoe : (⇑(e⁻¹) : Ω → Ω) = ⇑T.symm := rfl
    rw [hcoe]
    exact T.symm.measurable
  cases k with
  | ofNat n =>
      induction n with
      | zero => simpa using measurable_id
      | succ n ih =>
          have hpow : (⇑(e ^ ((n + 1 : ℕ) : ℤ)) : Ω → Ω) = (⇑(e ^ (n : ℤ))) ∘ ⇑e := by
            ext ω
            rw [Nat.cast_add, Nat.cast_one, zpow_add, zpow_one]
            rfl
          change Measurable (⇑(e ^ ((n + 1 : ℕ) : ℤ)))
          rw [hpow]
          exact ih.comp he
  | negSucc n =>
      induction n with
      | zero => simpa using heinv
      | succ n ih =>
          have hpow : (⇑(e ^ Int.negSucc (n + 1)) : Ω → Ω) =
              (⇑(e ^ Int.negSucc n)) ∘ ⇑(e⁻¹) := by
            ext ω
            have hidx : Int.negSucc (n + 1) = Int.negSucc n + (-1 : ℤ) := by omega
            rw [hidx, zpow_add, zpow_neg_one]
            rfl
          rw [hpow]
          exact ih.comp heinv

omit [IsProbabilityMeasure μ] in
/-- Every integer power of a measure-preserving measurable equivalence is measure-preserving. -/
lemma measurePreserving_equivPerm_zpow (T : Ω ≃ᵐ Ω)
    (hT : MeasurePreserving T μ μ) (k : ℤ) :
    MeasurePreserving (⇑((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ k)) μ μ := by
  let e : Equiv.Perm Ω := @MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T
  change MeasurePreserving (⇑(e ^ k)) μ μ
  have he : MeasurePreserving (⇑e) μ μ := by
    simpa [e, MeasurableEquiv.coe_toEquiv] using hT
  have heinv : MeasurePreserving (⇑(e⁻¹)) μ μ := by
    have hcoe : (⇑(e⁻¹) : Ω → Ω) = ⇑T.symm := rfl
    rw [hcoe]
    refine ⟨T.symm.measurable, ?_⟩
    have h1 : Measure.map (⇑T.symm) (Measure.map (⇑T) μ) = Measure.map (⇑T.symm ∘ ⇑T) μ :=
      Measure.map_map T.symm.measurable T.measurable
    rw [hT.map_eq] at h1
    have hid : (⇑T.symm ∘ ⇑T : Ω → Ω) = id := by ext ω; simp
    rw [hid, Measure.map_id] at h1
    exact h1
  cases k with
  | ofNat n =>
      induction n with
      | zero => simpa using MeasurePreserving.id μ
      | succ n ih =>
          have hpow : (⇑(e ^ ((n + 1 : ℕ) : ℤ)) : Ω → Ω) = (⇑(e ^ (n : ℤ))) ∘ ⇑e := by
            ext ω
            rw [Nat.cast_add, Nat.cast_one, zpow_add, zpow_one]
            rfl
          change MeasurePreserving (⇑(e ^ ((n + 1 : ℕ) : ℤ))) μ μ
          rw [hpow]
          exact ih.comp he
  | negSucc n =>
      induction n with
      | zero => simpa using heinv
      | succ n ih =>
          have hpow : (⇑(e ^ Int.negSucc (n + 1)) : Ω → Ω) =
              (⇑(e ^ Int.negSucc n)) ∘ ⇑(e⁻¹) := by
            ext ω
            have hidx : Int.negSucc (n + 1) = Int.negSucc n + (-1 : ℤ) := by omega
            rw [hidx, zpow_add, zpow_neg_one]
            rfl
          rw [hpow]
          exact ih.comp heinv

private structure SubSigmaL2 (Ω : Type*) where
  sub : MeasurableSpace Ω

private lemma condExp_comp_zpow_l2 (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    {ℳ : SubSigmaL2 Ω} (hm : ℳ.sub ≤ mΩ) (k : ℤ)
    {h : Ω → ℝ} (hh : AEStronglyMeasurable h μ) :
    μ[fun ω ↦ h (((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ k) ω) |
        MeasurableSpace.comap (⇑((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ k)) ℳ.sub] =ᵐ[μ]
      fun ω ↦ μ[h | ℳ.sub] (((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ k) ω) :=
  (measurePreserving_equivPerm_zpow T hT k).condExp_comap hm hh

omit [IsProbabilityMeasure μ] in
private lemma eLpNorm_comp_zpow_l2 (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ) (k : ℤ)
    {h : Ω → ℝ} (hh : AEStronglyMeasurable h μ) (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ h (((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ k) ω)) p μ = eLpNorm h p μ :=
  eLpNorm_comp_measurePreserving hh (measurePreserving_equivPerm_zpow T hT k)

omit [IsProbabilityMeasure μ] in
private lemma comap_filtrationSup_stationaryFiltration_l2 (T : Ω ≃ᵐ Ω) (ℳ : SubSigmaL2 Ω)
    (hm : ℳ.sub ≤ mΩ) (hℳ_inv : ℳ.sub ≤ MeasurableSpace.comap T ℳ.sub) :
    MeasurableSpace.comap T (filtrationSup (stationaryFiltration T ℳ.sub hm hℳ_inv)) =
      filtrationSup (stationaryFiltration T ℳ.sub hm hℳ_inv) := by
  have hcoe : (⇑T : Ω → Ω) = ⇑((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ (1 : ℤ)) := by
    simp [MeasurableEquiv.coe_toEquiv]
  apply le_antisymm
  · refine MeasurableSpace.comap_le_iff_le_map.mpr (iSup_le fun i ↦ ?_)
    rw [← MeasurableSpace.comap_le_iff_le_map]
    have h1 : MeasurableSpace.comap (⇑T) (stationaryFiltration T ℳ.sub hm hℳ_inv i) =
        stationaryFiltration T ℳ.sub hm hℳ_inv (i + 1) := by
      rw [hcoe]
      exact comap_zpow_stationaryFiltration T ℳ.sub hm hℳ_inv i 1
    rw [h1]; exact le_filtrationSup _ _
  · refine iSup_le fun i ↦ ?_
    have h1 : MeasurableSpace.comap (⇑T) (stationaryFiltration T ℳ.sub hm hℳ_inv (i - 1)) =
        stationaryFiltration T ℳ.sub hm hℳ_inv i := by
      rw [hcoe]
      have := comap_zpow_stationaryFiltration T ℳ.sub hm hℳ_inv (i - 1) 1
      simpa using this
    rw [← h1]; exact MeasurableSpace.comap_mono (le_filtrationSup _ _)

omit [IsProbabilityMeasure μ] in
private lemma comap_filtrationInf_stationaryFiltration_l2 (T : Ω ≃ᵐ Ω) (ℳ : SubSigmaL2 Ω)
    (hm : ℳ.sub ≤ mΩ) (hℳ_inv : ℳ.sub ≤ MeasurableSpace.comap T ℳ.sub) :
    MeasurableSpace.comap T (filtrationInf (stationaryFiltration T ℳ.sub hm hℳ_inv)) =
      filtrationInf (stationaryFiltration T ℳ.sub hm hℳ_inv) := by
  have hcoe : (⇑T : Ω → Ω) = ⇑((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ (1 : ℤ)) := by
    simp [MeasurableEquiv.coe_toEquiv]
  apply le_antisymm
  · refine le_iInf fun i ↦ ?_
    have h1 : MeasurableSpace.comap (⇑T) (stationaryFiltration T ℳ.sub hm hℳ_inv (i - 1)) =
        stationaryFiltration T ℳ.sub hm hℳ_inv i := by
      rw [hcoe]
      have := comap_zpow_stationaryFiltration T ℳ.sub hm hℳ_inv (i - 1) 1
      simpa using this
    rw [← h1]; exact MeasurableSpace.comap_mono (filtrationInf_le _ _)
  · intro s hs
    refine ⟨⇑T.symm ⁻¹' s, MeasurableSpace.measurableSet_iInf.mpr fun i ↦ ?_, by ext ω; simp⟩
    have h1 : MeasurableSpace.comap (⇑T) (stationaryFiltration T ℳ.sub hm hℳ_inv i) =
        stationaryFiltration T ℳ.sub hm hℳ_inv (i + 1) := by
      rw [hcoe]
      exact comap_zpow_stationaryFiltration T ℳ.sub hm hℳ_inv i 1
    have hsi : MeasurableSet[stationaryFiltration T ℳ.sub hm hℳ_inv (i + 1)] s :=
      (stationaryFiltration T ℳ.sub hm hℳ_inv).mono (by omega : i ≤ i + 1) _
        (MeasurableSpace.measurableSet_iInf.mp hs i)
    rw [← h1] at hsi
    obtain ⟨t, ht, hts⟩ := hsi
    have heq : ⇑T.symm ⁻¹' s = t := by
      ext ω
      simp [← hts]
    rwa [heq]

private noncomputable def condExpL2Proj {m : SubSigmaL2 Ω} (hm : m.sub ≤ mΩ)
    (h : MeasureTheory.Lp ℝ 2 μ) : MeasureTheory.Lp ℝ 2 μ :=
  (condExpL2 ℝ ℝ hm h : MeasureTheory.Lp ℝ 2 μ)

private lemma condExpL2Proj_ae_eq_condExp {m : SubSigmaL2 Ω} (hm : m.sub ≤ mΩ)
    (h : MeasureTheory.Lp ℝ 2 μ) :
    (condExpL2Proj hm h : Ω → ℝ) =ᵐ[μ] μ[(h : Ω → ℝ) | m.sub] := by
  have hmem := MeasureTheory.Lp.memLp h
  have h1 := hmem.condExpL2_ae_eq_condExp (𝕜 := ℝ) hm
  have h2 : (condExpL2 ℝ ℝ hm hmem.toLp : Ω → ℝ) =ᵐ[μ] (condExpL2Proj hm h : Ω → ℝ) := by
    have heq : hmem.toLp = h := MeasureTheory.Lp.toLp_coeFn h hmem
    rw [heq]; rfl
  exact h2.symm.trans h1

private lemma condExpL2Proj_of_le {m₁ m₂ : SubSigmaL2 Ω} (hle : m₁.sub ≤ m₂.sub)
    (hm₂ : m₂.sub ≤ mΩ) (h : MeasureTheory.Lp ℝ 2 μ) :
    condExpL2Proj (hle.trans hm₂) (condExpL2Proj hm₂ h) = condExpL2Proj (hle.trans hm₂) h := by
  rw [MeasureTheory.Lp.ext_iff]
  refine (condExpL2Proj_ae_eq_condExp (hle.trans hm₂) _).trans ?_
  refine (condExp_congr_ae (m := m₁.sub) (μ := μ) (condExpL2Proj_ae_eq_condExp hm₂ h)).trans ?_
  have htower : μ[μ[(h : Ω → ℝ) | m₂.sub] | m₁.sub] =ᵐ[μ] μ[(h : Ω → ℝ) | m₁.sub] :=
    condExp_condExp_of_le (m₁ := m₁.sub) (m₂ := m₂.sub) (m₀ := mΩ) hle hm₂
  exact htower.trans (condExpL2Proj_ae_eq_condExp (hle.trans hm₂) h).symm

private lemma condExpL2Proj_of_ge {m₁ m₂ : SubSigmaL2 Ω} (hle : m₂.sub ≤ m₁.sub)
    (hm₁ : m₁.sub ≤ mΩ) (h : MeasureTheory.Lp ℝ 2 μ) :
    condExpL2Proj hm₁ (condExpL2Proj (hle.trans hm₁) h) = condExpL2Proj (hle.trans hm₁) h := by
  rw [MeasureTheory.Lp.ext_iff]
  refine (condExpL2Proj_ae_eq_condExp hm₁ _).trans ?_
  have hae := condExpL2Proj_ae_eq_condExp (hle.trans hm₁) h
  have hsm : StronglyMeasurable[m₁.sub] (μ[(h : Ω → ℝ) | m₂.sub]) :=
    stronglyMeasurable_condExp.mono hle
  exact (condExp_congr_ae hae).trans
    ((EventuallyEq.of_eq (condExp_of_stronglyMeasurable hm₁ hsm integrable_condExp)).trans hae.symm)

private lemma condExpL2Proj_mΩ (x : MeasureTheory.Lp ℝ 2 μ) :
    condExpL2Proj (m := ⟨mΩ⟩) le_rfl x = x := by
  rw [MeasureTheory.Lp.ext_iff]
  refine (condExpL2Proj_ae_eq_condExp (m := ⟨mΩ⟩) le_rfl x).trans ?_
  have hae := (MeasureTheory.Lp.aestronglyMeasurable (μ := μ) x).ae_eq_mk
  have hsm := (MeasureTheory.Lp.aestronglyMeasurable (μ := μ) x).stronglyMeasurable_mk
  have hce := condExp_congr_ae (m := mΩ) (μ := μ) hae
  have hint : Integrable ((MeasureTheory.Lp.aestronglyMeasurable (μ := μ) x).mk (x : Ω → ℝ)) μ :=
    ((MeasureTheory.Lp.memLp x).integrable one_le_two).congr hae
  rw [condExp_of_stronglyMeasurable le_rfl hsm hint] at hce
  exact hce.trans hae.symm

omit [IsProbabilityMeasure μ] in
private lemma inner_condExpL2Proj_sub_eq_zero {m₁ m₂ : SubSigmaL2 Ω} (hle : m₁.sub ≤ m₂.sub)
    (hm₂ : m₂.sub ≤ mΩ) (x y : MeasureTheory.Lp ℝ 2 μ) :
    ⟪condExpL2Proj (hle.trans hm₂) x, y - condExpL2Proj hm₂ y⟫_ℝ = 0 := by
  have hx_meas : AEStronglyMeasurable[m₂.sub] (condExpL2Proj (hle.trans hm₂) x : Ω → ℝ) μ :=
    (aestronglyMeasurable_condExpL2 (hle.trans hm₂) x).mono hle
  have h1 : ⟪condExpL2Proj hm₂ y, condExpL2Proj (hle.trans hm₂) x⟫_ℝ =
      ⟪y, condExpL2Proj (hle.trans hm₂) x⟫_ℝ :=
    inner_condExpL2_eq_inner_fun (E := ℝ) (𝕜 := ℝ) hm₂ y (condExpL2Proj (hle.trans hm₂) x) hx_meas
  rw [inner_sub_right,
    real_inner_comm (condExpL2Proj hm₂ y) (condExpL2Proj (hle.trans hm₂) x),
    h1, real_inner_comm y (condExpL2Proj (hle.trans hm₂) x), sub_self]

omit [IsProbabilityMeasure μ] in
private lemma inner_condExpL2Proj_diff_orthogonal {m₁ m₂ m₃ m₄ : SubSigmaL2 Ω}
    (h12 : m₁.sub ≤ m₂.sub) (h23 : m₂.sub ≤ m₃.sub) (h34 : m₃.sub ≤ m₄.sub) (hm₄ : m₄.sub ≤ mΩ)
    (x y : MeasureTheory.Lp ℝ 2 μ) :
    ⟪condExpL2Proj (h12.trans (h23.trans (h34.trans hm₄))) x -
        condExpL2Proj (h23.trans (h34.trans hm₄)) x,
      condExpL2Proj (h34.trans hm₄) y - condExpL2Proj hm₄ y⟫_ℝ = 0 := by
  set u := condExpL2Proj (h12.trans (h23.trans (h34.trans hm₄))) x -
    condExpL2Proj (h23.trans (h34.trans hm₄)) x
  have hu3 : AEStronglyMeasurable[m₃.sub] (u : Ω → ℝ) μ := by
    have h1 : AEStronglyMeasurable[m₃.sub]
        ((condExpL2Proj (h12.trans (h23.trans (h34.trans hm₄))) x : Ω → ℝ) -
          (condExpL2Proj (h23.trans (h34.trans hm₄)) x : Ω → ℝ)) μ :=
      ((aestronglyMeasurable_condExpL2 (h12.trans (h23.trans (h34.trans hm₄))) x).mono
        (h12.trans h23)).sub
        ((aestronglyMeasurable_condExpL2 (h23.trans (h34.trans hm₄)) x).mono h23)
    exact h1.congr (MeasureTheory.Lp.coeFn_sub _ _).symm
  have hu4 : AEStronglyMeasurable[m₄.sub] (u : Ω → ℝ) μ := hu3.mono h34
  have hA : ⟪condExpL2Proj (h34.trans hm₄) y, u⟫_ℝ = ⟪y, u⟫_ℝ :=
    inner_condExpL2_eq_inner_fun (E := ℝ) (𝕜 := ℝ) (h34.trans hm₄) y u hu3
  have hB : ⟪condExpL2Proj hm₄ y, u⟫_ℝ = ⟪y, u⟫_ℝ :=
    inner_condExpL2_eq_inner_fun (E := ℝ) (𝕜 := ℝ) hm₄ y u hu4
  rw [inner_sub_right, real_inner_comm (condExpL2Proj (h34.trans hm₄) y) u, hA,
    real_inner_comm (condExpL2Proj hm₄ y) u, hB, sub_self]

private lemma norm_sq_condExpL2Proj_add_norm_sq_sub {m₁ m₂ : SubSigmaL2 Ω} (hle : m₁.sub ≤ m₂.sub)
    (hm₂ : m₂.sub ≤ mΩ) (x : MeasureTheory.Lp ℝ 2 μ) :
    ‖condExpL2Proj hm₂ x‖ ^ 2 =
      ‖condExpL2Proj (hle.trans hm₂) x‖ ^ 2 +
        ‖condExpL2Proj hm₂ x - condExpL2Proj (hle.trans hm₂) x‖ ^ 2 := by
  have hproj : condExpL2Proj hm₂ (condExpL2Proj hm₂ x) = condExpL2Proj hm₂ x :=
    condExpL2Proj_of_le le_rfl hm₂ x
  have horth : ⟪condExpL2Proj (hle.trans hm₂) x,
      condExpL2Proj hm₂ x - condExpL2Proj (hle.trans hm₂) x⟫_ℝ = 0 := by
    have h1 := inner_condExpL2Proj_sub_eq_zero le_rfl (hle.trans hm₂) x x
    have h2 := inner_condExpL2Proj_sub_eq_zero hle hm₂ x x
    have hdiff : (x - condExpL2Proj (hle.trans hm₂) x) - (x - condExpL2Proj hm₂ x) =
        condExpL2Proj hm₂ x - condExpL2Proj (hle.trans hm₂) x := by abel
    rw [← hdiff, inner_sub_right, h1, h2, sub_zero]
  have hsplit : condExpL2Proj hm₂ x = condExpL2Proj (hle.trans hm₂) x +
      (condExpL2Proj hm₂ x - condExpL2Proj (hle.trans hm₂) x) :=
    (add_sub_cancel _ _).symm
  calc ‖condExpL2Proj hm₂ x‖ ^ 2
      = ‖condExpL2Proj (hle.trans hm₂) x +
          (condExpL2Proj hm₂ x - condExpL2Proj (hle.trans hm₂) x)‖ ^ 2 := by rw [← hsplit]
    _ = ‖condExpL2Proj (hle.trans hm₂) x‖ ^ 2 +
          2 * ⟪condExpL2Proj (hle.trans hm₂) x,
            condExpL2Proj hm₂ x - condExpL2Proj (hle.trans hm₂) x⟫_ℝ +
          ‖condExpL2Proj hm₂ x - condExpL2Proj (hle.trans hm₂) x‖ ^ 2 := norm_add_sq_real _ _
    _ = ‖condExpL2Proj (hle.trans hm₂) x‖ ^ 2 +
          ‖condExpL2Proj hm₂ x - condExpL2Proj (hle.trans hm₂) x‖ ^ 2 := by rw [horth]; ring

private lemma summable_of_pairwise_orthogonal_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (u : ℕ → H)
    (horth : ∀ i j : ℕ, i ≠ j → ⟪u i, u j⟫_ℝ = 0)
    (hsq : Summable (fun n : ℕ ↦ ‖u n‖ ^ 2)) :
    Summable u := by
  have hnorm_sum : ∀ s : Finset ℕ, ‖∑ i ∈ s, u i‖ ^ 2 = ∑ i ∈ s, ‖u i‖ ^ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have horth_s : ⟪u a, ∑ i ∈ s, u i⟫_ℝ = 0 := by
          rw [inner_sum]
          exact Finset.sum_eq_zero fun i hi ↦ horth a i (ne_of_mem_of_not_mem hi ha).symm
        calc ‖u a + ∑ i ∈ s, u i‖ ^ 2
            = ‖u a‖ ^ 2 + 2 * ⟪u a, ∑ i ∈ s, u i⟫_ℝ + ‖∑ i ∈ s, u i‖ ^ 2 := norm_add_sq_real _ _
          _ = ‖u a‖ ^ 2 + ∑ i ∈ s, ‖u i‖ ^ 2 := by rw [horth_s, ih]; ring
  have hcauchy_finset : CauchySeq (fun s : Finset ℕ ↦ ∑ i ∈ s, u i) := by
    rw [cauchySeq_finset_iff_vanishing_norm]
    intro ε hε
    obtain ⟨s, hs⟩ := cauchySeq_finset_iff_vanishing_norm.mp
      hsq.hasSum.cauchySeq (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨s, fun t ht ↦ ?_⟩
    have hlt := hs t ht
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← hnorm_sum] at hlt
    nlinarith [norm_nonneg (∑ i ∈ t, u i)]
  obtain ⟨S, hS⟩ := cauchySeq_tendsto_of_complete hcauchy_finset
  exact ⟨S, hS⟩

private noncomputable def condExpL2CLM {m : SubSigmaL2 Ω} (hm : m.sub ≤ mΩ) :
    MeasureTheory.Lp ℝ 2 μ →L[ℝ] MeasureTheory.Lp ℝ 2 μ :=
  (Submodule.subtypeL _).comp (condExpL2 ℝ ℝ hm)

omit [IsProbabilityMeasure μ] in
private lemma condExpL2CLM_apply {m : SubSigmaL2 Ω} (hm : m.sub ≤ mΩ)
    (h : MeasureTheory.Lp ℝ 2 μ) :
    condExpL2CLM hm h = condExpL2Proj hm h := rfl

omit [IsProbabilityMeasure μ] in
private lemma tendsto_Lp2_iff_eLpNorm {ι : Type*} {l : Filter ι}
    (u : ι → MeasureTheory.Lp ℝ 2 μ) (v : MeasureTheory.Lp ℝ 2 μ) :
    Tendsto u l (𝓝 v) ↔ Tendsto (fun i ↦ eLpNorm ((u i : Ω → ℝ) - (v : Ω → ℝ)) 2 μ) l (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  constructor
  · intro h
    have h1 : Tendsto (fun i ↦ ENNReal.ofReal ‖u i - v‖) l (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal h
    refine h1.congr fun i ↦ ?_
    rw [MeasureTheory.Lp.norm_def, ENNReal.ofReal_toReal (MeasureTheory.Lp.eLpNorm_ne_top _)]
    exact eLpNorm_congr_ae (MeasureTheory.Lp.coeFn_sub _ _)
  · intro h
    have h1 : Tendsto (fun i ↦ (eLpNorm ((u i : Ω → ℝ) - (v : Ω → ℝ)) 2 μ).toReal) l (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    refine h1.congr fun i ↦ ?_
    rw [MeasureTheory.Lp.norm_def]
    congr 1
    exact eLpNorm_congr_ae (MeasureTheory.Lp.coeFn_sub _ _).symm

omit [IsProbabilityMeasure μ] in
private lemma coeFn_finset_sum_lp2 {ι : Type*} (s : Finset ι)
    (g : ι → MeasureTheory.Lp ℝ 2 μ) :
    ((∑ i ∈ s, g i : MeasureTheory.Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] ∑ i ∈ s, (g i : Ω → ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact MeasureTheory.Lp.coeFn_zero ℝ 2 μ
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have ih' : ((∑ i ∈ s, g i : MeasureTheory.Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ]
          ∑ i ∈ s, (g i : Ω → ℝ) := ih
      filter_upwards [MeasureTheory.Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih'] with ω h1 h2
      rw [h1, Pi.add_apply, h2, Pi.add_apply]

/-- Forward implication of the `L²` criterion in Corollary 2 (`arXiv:2311.03134`, Section 1):
from `L²` convergence of the one-sided stationary sums `S N` and `B N`, deduce `L²` convergence
of the tail projection series `u n = ∑_{j=n}^∞ P_0(f ∘ T^j)` and
`v n = ∑_{j=n}^∞ P_0(f ∘ T^{-j})` with `∑_{n=1}^∞ (‖u n‖₂² + ‖v n‖₂²) < ∞`. -/
theorem stationaryL2_forward
    (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (ℳ : MeasurableSpace Ω) (hm : ℳ ≤ mΩ) (hℳ_inv : ℳ ≤ MeasurableSpace.comap T ℳ)
    (f : MeasureTheory.Lp ℝ 2 μ)
    (hVW : ∃ V₀ W₀ : MeasureTheory.Lp ℝ 2 μ,
      Tendsto (fun N : ℕ ↦
        ∑ k ∈ Finset.range N,
          Subtype.val
            (condExpL2 ℝ ℝ (m0 := mΩ) ((@stationaryFiltration Ω mΩ T ℳ hm hℳ_inv).le' (-1))
              ((@MeasureTheory.Lp.compMeasurePreservingₗᵢ Ω ℝ mΩ 2 μ _ Ω mΩ μ ℝ _ _ _ _
                (⇑((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ (k : ℤ)))
                (@measurePreserving_equivPerm_zpow Ω mΩ μ T hT (k : ℤ))) f))) atTop (𝓝 V₀) ∧
      Tendsto (fun N : ℕ ↦
        ∑ k ∈ Finset.range N,
          ((@MeasureTheory.Lp.compMeasurePreservingₗᵢ Ω ℝ mΩ 2 μ _ Ω mΩ μ ℝ _ _ _ _
              (⇑((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ (-(k : ℤ))))
              (@measurePreserving_equivPerm_zpow Ω mΩ μ T hT (-(k : ℤ)))) f -
            Subtype.val
              (condExpL2 ℝ ℝ (m0 := mΩ) ((@stationaryFiltration Ω mΩ T ℳ hm hℳ_inv).le' (-1))
                ((@MeasureTheory.Lp.compMeasurePreservingₗᵢ Ω ℝ mΩ 2 μ _ Ω mΩ μ ℝ _ _ _ _
                  (⇑((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ (-(k : ℤ))))
                  (@measurePreserving_equivPerm_zpow Ω mΩ μ T hT (-(k : ℤ)))) f))))
        atTop (𝓝 W₀)) :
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
  obtain ⟨ℳ_box, hℳ_eq⟩ : ∃ m : SubSigmaL2 Ω, m.sub = ℳ := ⟨⟨ℳ⟩, rfl⟩
  subst ℳ
  dsimp only
  let e : Equiv.Perm Ω := @MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T
  generalize hℱ_eq : stationaryFiltration T ℳ_box.sub hm hℳ_inv = ℱ
  rw [hℱ_eq] at hVW
  let shiftL2 : ℤ → MeasureTheory.Lp ℝ 2 μ →ₗᵢ[ℝ] MeasureTheory.Lp ℝ 2 μ :=
    fun k ↦ @MeasureTheory.Lp.compMeasurePreservingₗᵢ Ω ℝ mΩ 2 μ _ Ω mΩ μ ℝ _ _ _ _
      (⇑(e ^ k)) (measurePreserving_equivPerm_zpow T hT k)
  let P0CLM : MeasureTheory.Lp ℝ 2 μ →L[ℝ] MeasureTheory.Lp ℝ 2 μ :=
    condExpL2CLM (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) - condExpL2CLM (m := ⟨ℱ (-2)⟩) (ℱ.le (-2))
  let P0 : MeasureTheory.Lp ℝ 2 μ → MeasureTheory.Lp ℝ 2 μ := fun h ↦ P0CLM h
  have hP0_apply : ∀ x : MeasureTheory.Lp ℝ 2 μ,
      P0 x = condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) x -
        condExpL2Proj (m := ⟨ℱ (-2)⟩) (ℱ.le (-2)) x := fun _ ↦ rfl
  have hP0_cont : Continuous P0 := P0CLM.continuous
  have hP0_map_sum : ∀ (s : Finset ℕ) (g : ℕ → MeasureTheory.Lp ℝ 2 μ),
      P0 (∑ j ∈ s, g j) = ∑ j ∈ s, P0 (g j) := fun s g ↦ map_sum P0CLM g s
  have hshift_ae : ∀ (k : ℤ) (x : MeasureTheory.Lp ℝ 2 μ),
      (shiftL2 k x : Ω → ℝ) =ᵐ[μ] fun ω ↦ (x : Ω → ℝ) ((e ^ k) ω) := fun k x ↦
    MeasureTheory.Lp.coeFn_compMeasurePreserving x (measurePreserving_equivPerm_zpow T hT k)
  have hshift_add : ∀ (a b : ℤ) (x : MeasureTheory.Lp ℝ 2 μ),
      shiftL2 a (shiftL2 b x) = shiftL2 (b + a) x := by
    intro a b x
    rw [MeasureTheory.Lp.ext_iff]
    have hpull := (measurePreserving_equivPerm_zpow T hT a).quasiMeasurePreserving.ae_eq_comp
      (hshift_ae b x)
    filter_upwards [hshift_ae a (shiftL2 b x), hpull, hshift_ae (b + a) x] with ω h1 h2 h3
    have hz : ((e ^ b) (((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ a) ω)) = (e ^ (b + a)) ω := by
      have he : (@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) = e := rfl
      rw [he, zpow_add]; rfl
    simp only [Function.comp_apply] at h2
    rw [h1, h2, h3, hz]
  have hshift_condExpL2 : ∀ (i k : ℤ) (x : MeasureTheory.Lp ℝ 2 μ),
      shiftL2 k (condExpL2Proj (m := ⟨ℱ i⟩) (ℱ.le i) x) =
        condExpL2Proj (m := ⟨ℱ (i + k)⟩) (ℱ.le (i + k)) (shiftL2 k x) := by
    intro i k x
    rw [MeasureTheory.Lp.ext_iff]
    have hpull := (measurePreserving_equivPerm_zpow T hT k).quasiMeasurePreserving.ae_eq_comp
      (condExpL2Proj_ae_eq_condExp (m := ⟨ℱ i⟩) (ℱ.le i) x)
    have h2 := condExpL2Proj_ae_eq_condExp (m := ⟨ℱ (i + k)⟩) (ℱ.le (i + k)) (shiftL2 k x)
    have hcomap : ℱ (i + k) = MeasurableSpace.comap (⇑(e ^ k)) (ℱ i) := by
      rw [← hℱ_eq]
      exact (@comap_zpow_stationaryFiltration Ω mΩ T ℳ_box.sub hm hℳ_inv i k).symm
    have hce1 := condExp_comp_zpow_l2 T hT (ℳ := ⟨ℱ i⟩) (ℱ.le i) k
      (MeasureTheory.Lp.aestronglyMeasurable (μ := μ) x)
    have hce2 := condExp_congr_ae (m := ℱ (i + k)) (μ := μ) (hshift_ae k x)
    filter_upwards [hshift_ae k (condExpL2Proj (m := ⟨ℱ i⟩) (ℱ.le i) x), hpull, h2, hce1, hce2]
      with ω ha hb hc hd he
    simp only [Function.comp_apply] at hb
    rw [ha, hb, hc, he, hcomap, hd]
  have hP0_shift_pos : ∀ (k : ℕ) (x : MeasureTheory.Lp ℝ 2 μ),
      P0 (shiftL2 (k : ℤ) x) =
        shiftL2 (k : ℤ) (condExpL2Proj (m := ⟨ℱ (-1 - (k : ℤ))⟩) (ℱ.le (-1 - (k : ℤ))) x -
          condExpL2Proj (m := ⟨ℱ (-2 - (k : ℤ))⟩) (ℱ.le (-2 - (k : ℤ))) x) := by
    intro k x
    rw [hP0_apply, map_sub, hshift_condExpL2, hshift_condExpL2]
    have h1 : (-1 - (k : ℤ)) + (k : ℤ) = -1 := by ring
    have h2 : (-2 - (k : ℤ)) + (k : ℤ) = -2 := by ring
    rw [h1, h2]
  have hP0_shift_neg : ∀ (k : ℕ) (x : MeasureTheory.Lp ℝ 2 μ),
      P0 (shiftL2 (-(k : ℤ)) x) =
        shiftL2 (-(k : ℤ)) (condExpL2Proj (m := ⟨ℱ ((k : ℤ) - 1)⟩) (ℱ.le ((k : ℤ) - 1)) x -
          condExpL2Proj (m := ⟨ℱ ((k : ℤ) - 2)⟩) (ℱ.le ((k : ℤ) - 2)) x) := by
    intro k x
    rw [hP0_apply, map_sub, hshift_condExpL2, hshift_condExpL2]
    have h1 : ((k : ℤ) - 1) + -(k : ℤ) = -1 := by ring
    have h2 : ((k : ℤ) - 2) + -(k : ℤ) = -2 := by ring
    rw [h1, h2]
  have hP0_of_le_neg2 : ∀ {i : ℤ} (hi : i ≤ -2) (x : MeasureTheory.Lp ℝ 2 μ),
      P0 (condExpL2Proj (m := ⟨ℱ i⟩) (ℱ.le i) x) = 0 := by
    intro i hi x
    rw [hP0_apply,
      condExpL2Proj_of_ge (m₁ := ⟨ℱ (-1)⟩) (m₂ := ⟨ℱ i⟩) (ℱ.mono (by omega : i ≤ -1))
        (ℱ.le (-1)) x,
      condExpL2Proj_of_ge (m₁ := ⟨ℱ (-2)⟩) (m₂ := ⟨ℱ i⟩) (ℱ.mono hi) (ℱ.le (-2)) x,
      sub_self]
  have hP0_of_ge_neg1 : ∀ {i : ℤ} (hi : -1 ≤ i) (x : MeasureTheory.Lp ℝ 2 μ),
      P0 (condExpL2Proj (m := ⟨ℱ i⟩) (ℱ.le i) x) = P0 x := by
    intro i hi x
    rw [hP0_apply, hP0_apply,
      condExpL2Proj_of_le (m₁ := ⟨ℱ (-1)⟩) (m₂ := ⟨ℱ i⟩) (ℱ.mono hi) (ℱ.le i) x,
      condExpL2Proj_of_le (m₁ := ⟨ℱ (-2)⟩) (m₂ := ⟨ℱ i⟩)
        (ℱ.mono (by omega : -2 ≤ i)) (ℱ.le i) x]
  let S : ℕ → MeasureTheory.Lp ℝ 2 μ := fun N ↦
    ∑ k ∈ Finset.range N, condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 (k : ℤ) f)
  let B : ℕ → MeasureTheory.Lp ℝ 2 μ := fun N ↦
    ∑ k ∈ Finset.range N,
      (shiftL2 (-(k : ℤ)) f - condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 (-(k : ℤ)) f))
  rcases hVW with ⟨V₀, W₀, hV₀, hW₀⟩
  refine ⟨fun n ↦ P0 (shiftL2 (n : ℤ) V₀), fun n ↦ P0 (shiftL2 (-(n : ℤ)) W₀),
    fun n hn ↦ ⟨?_, ?_⟩, ?_⟩
  · have hcont : Tendsto (fun N ↦ P0 (shiftL2 (n : ℤ) (S N))) atTop
        (𝓝 (P0 (shiftL2 (n : ℤ) V₀))) :=
      (hP0_cont.comp (shiftL2 (n : ℤ)).continuous).tendsto V₀ |>.comp hV₀
    refine hcont.congr fun N ↦ ?_
    dsimp only [S]
    rw [map_sum, hP0_map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hshift_condExpL2, hshift_add]
    have hidx : (j : ℤ) + (n : ℤ) = ((n + j : ℕ) : ℤ) := by push_cast; ring
    rw [hidx]
    exact hP0_of_ge_neg1 (by omega : -1 ≤ -1 + (n : ℤ)) _
  · have hcont : Tendsto (fun N ↦ P0 (shiftL2 (-(n : ℤ)) (B N))) atTop
        (𝓝 (P0 (shiftL2 (-(n : ℤ)) W₀))) :=
      (hP0_cont.comp (shiftL2 (-(n : ℤ))).continuous).tendsto W₀ |>.comp hW₀
    refine hcont.congr fun N ↦ ?_
    dsimp only [B]
    rw [map_sum, hP0_map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change P0CLM _ = _
    rw [map_sub, map_sub, hshift_add, hshift_condExpL2, hshift_add]
    have hidx : -(j : ℤ) + -(n : ℤ) = -((n + j : ℕ) : ℤ) := by push_cast; ring
    rw [hidx]
    change P0 _ - P0 _ = _
    rw [hP0_of_le_neg2 (by omega : -1 + -(n : ℤ) ≤ -2), sub_zero]; rfl
  · have hsumm_V : Summable (fun n : ℕ ↦ ‖P0 (shiftL2 (((n + 1 : ℕ) : ℤ)) V₀)‖ ^ 2) := by
      refine summable_of_sum_range_le (c := ‖V₀‖ ^ 2) (fun _ ↦ sq_nonneg _) fun M ↦ ?_
      have hterm : ∀ n : ℕ, ‖P0 (shiftL2 (((n + 1 : ℕ) : ℤ)) V₀)‖ ^ 2 =
          ‖condExpL2Proj (m := ⟨ℱ (-2 - (n : ℤ))⟩) (ℱ.le (-2 - (n : ℤ))) V₀ -
            condExpL2Proj (m := ⟨ℱ (-3 - (n : ℤ))⟩) (ℱ.le (-3 - (n : ℤ))) V₀‖ ^ 2 := by
        intro n
        rw [hP0_shift_pos (n + 1) V₀, LinearIsometry.norm_map]
        have h1 : -1 - ((n + 1 : ℕ) : ℤ) = -2 - (n : ℤ) := by push_cast; ring
        have h2 : -2 - ((n + 1 : ℕ) : ℤ) = -3 - (n : ℤ) := by push_cast; ring
        simp_rw [h1, h2]
      simp_rw [hterm]
      have hind : ∀ M : ℕ,
          (∑ n ∈ Finset.range M,
            ‖condExpL2Proj (m := ⟨ℱ (-2 - (n : ℤ))⟩) (ℱ.le (-2 - (n : ℤ))) V₀ -
              condExpL2Proj (m := ⟨ℱ (-3 - (n : ℤ))⟩) (ℱ.le (-3 - (n : ℤ))) V₀‖ ^ 2) +
          ‖condExpL2Proj (m := ⟨ℱ (-2 - (M : ℤ))⟩) (ℱ.le (-2 - (M : ℤ))) V₀‖ ^ 2 =
          ‖condExpL2Proj (m := ⟨ℱ (-2)⟩) (ℱ.le (-2)) V₀‖ ^ 2 := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
            rw [Finset.sum_range_succ]
            have hpyth := norm_sq_condExpL2Proj_add_norm_sq_sub
              (m₁ := ⟨ℱ (-3 - (M : ℤ))⟩) (m₂ := ⟨ℱ (-2 - (M : ℤ))⟩)
              (ℱ.mono (by omega : -3 - (M : ℤ) ≤ -2 - (M : ℤ))) (ℱ.le (-2 - (M : ℤ))) V₀
            have hidx : -2 - ((M + 1 : ℕ) : ℤ) = -3 - (M : ℤ) := by push_cast; ring
            simp_rw [hidx]
            linarith
      have hle2 : ‖condExpL2Proj (m := ⟨ℱ (-2)⟩) (ℱ.le (-2)) V₀‖ ^ 2 ≤ ‖V₀‖ ^ 2 := by
        have := norm_sq_condExpL2Proj_add_norm_sq_sub
          (m₁ := ⟨ℱ (-2)⟩) (m₂ := ⟨mΩ⟩) (ℱ.le (-2)) le_rfl V₀
        rw [condExpL2Proj_mΩ] at this
        linarith [sq_nonneg ‖V₀ - condExpL2Proj (m := ⟨ℱ (-2)⟩) (ℱ.le (-2)) V₀‖]
      linarith [hind M,
        sq_nonneg ‖condExpL2Proj (m := ⟨ℱ (-2 - (M : ℤ))⟩) (ℱ.le (-2 - (M : ℤ))) V₀‖]
    have hsumm_W : Summable (fun n : ℕ ↦ ‖P0 (shiftL2 (-((n + 1 : ℕ) : ℤ)) W₀)‖ ^ 2) := by
      refine summable_of_sum_range_le (c := ‖W₀‖ ^ 2) (fun _ ↦ sq_nonneg _) fun M ↦ ?_
      have hterm : ∀ n : ℕ, ‖P0 (shiftL2 (-((n + 1 : ℕ) : ℤ)) W₀)‖ ^ 2 =
          ‖condExpL2Proj (m := ⟨ℱ (n : ℤ)⟩) (ℱ.le (n : ℤ)) W₀ -
            condExpL2Proj (m := ⟨ℱ ((n : ℤ) - 1)⟩) (ℱ.le ((n : ℤ) - 1)) W₀‖ ^ 2 := by
        intro n
        rw [hP0_shift_neg (n + 1) W₀, LinearIsometry.norm_map]
        have h1 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
        have h2 : ((n + 1 : ℕ) : ℤ) - 2 = (n : ℤ) - 1 := by push_cast; ring
        simp_rw [h1, h2]
      simp_rw [hterm]
      have hind : ∀ M : ℕ,
          (∑ n ∈ Finset.range M,
            ‖condExpL2Proj (m := ⟨ℱ (n : ℤ)⟩) (ℱ.le (n : ℤ)) W₀ -
              condExpL2Proj (m := ⟨ℱ ((n : ℤ) - 1)⟩) (ℱ.le ((n : ℤ) - 1)) W₀‖ ^ 2) +
          ‖condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) W₀‖ ^ 2 =
          ‖condExpL2Proj (m := ⟨ℱ ((M : ℤ) - 1)⟩) (ℱ.le ((M : ℤ) - 1)) W₀‖ ^ 2 := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
            rw [Finset.sum_range_succ]
            have hpyth := norm_sq_condExpL2Proj_add_norm_sq_sub
              (m₁ := ⟨ℱ ((M : ℤ) - 1)⟩) (m₂ := ⟨ℱ (M : ℤ)⟩)
              (ℱ.mono (by omega : (M : ℤ) - 1 ≤ (M : ℤ))) (ℱ.le (M : ℤ)) W₀
            have hidx : ((M + 1 : ℕ) : ℤ) - 1 = (M : ℤ) := by push_cast; ring
            simp_rw [hidx]
            linarith
      have hleM : ‖condExpL2Proj (m := ⟨ℱ ((M : ℤ) - 1)⟩) (ℱ.le ((M : ℤ) - 1)) W₀‖ ^ 2 ≤
          ‖W₀‖ ^ 2 := by
        have := norm_sq_condExpL2Proj_add_norm_sq_sub
          (m₁ := ⟨ℱ ((M : ℤ) - 1)⟩) (m₂ := ⟨mΩ⟩) (ℱ.le ((M : ℤ) - 1)) le_rfl W₀
        rw [condExpL2Proj_mΩ] at this
        linarith [sq_nonneg
          ‖W₀ - condExpL2Proj (m := ⟨ℱ ((M : ℤ) - 1)⟩) (ℱ.le ((M : ℤ) - 1)) W₀‖]
      linarith [hind M, sq_nonneg ‖condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) W₀‖]
    exact hsumm_V.add hsumm_W

end StationaryL2Helpers

end Papers.arxiv_2311_03134
