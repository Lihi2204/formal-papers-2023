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

public import Papers.arxiv_2311_03134.FunctionSpace
public import PaperLib.MeasureTheory.Function.OrliczSpace

import Papers.arxiv_2311_03134.MartingaleCoboundary
import TauCeti.MeasureTheory.Function.ConditionalExpectation.MeasurePreserving
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.PSeries

/-!
# Stationary Martingale-Coboundary Criterion (Corollary 2)

This module formalizes the stationary specialization (Corollary 2) from Section 1 of Dalibor Volný,
*Martingale approximation of non-stationary stochastic processes* (`arXiv:2311.03134`, lines
187–247):

1. **`stationaryFiltration`**: the two-sided `ℤ`-indexed filtration `ℱ_T i = comap (T^{i+1}) ℳ`
   induced by a measure-preserving measurable equivalence `T : Ω ≃ᵐ Ω` and an invariant
   sub-`σ`-algebra `ℳ ≤ comap T ℳ` (so `ℱ_T (-1) = ℳ` and `ℱ_T 0 = comap T ℳ`).
2. **Corollary 2 (`corollary_2_equiv` and `corollary_2_L2_iff`)**: equivalence between the
   stationary martingale-coboundary decomposition `f = m + g - g ∘ T` in a law-invariant
   Banach space `L` and the `L¹` convergence of the one-sided stationary conditional sums
   `∑_{k=0}^∞ E(f ∘ T^k | ℳ)` and `∑_{k=0}^∞ (f ∘ T^{-k} - E(f ∘ T^{-k} | ℳ))` to elements of
   `L`, together with the `L²` square-summable projection characterization when `L = L²(μ)`.

## Main declarations

* `Papers.arxiv_2311_03134.stationaryFiltration`
* `Papers.arxiv_2311_03134.corollary_2_equiv`
* `Papers.arxiv_2311_03134.corollary_2_L2_iff`

## Source correspondence

* `main.tex`, Section 1, Corollary 2 (lines 187–247).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_03134

private structure SubSigma (Ω : Type*) where
  sub : MeasurableSpace Ω

/-! ### Stationary `ℤ`-indexed filtrations and shift equivariance -/

section StationarySetup

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private lemma measurable_equivPerm_zpow (T : Ω ≃ᵐ Ω) (k : ℤ) :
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

private lemma measurePreserving_equivPerm_zpow {μ : Measure Ω} (T : Ω ≃ᵐ Ω)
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

private lemma le_comap_equivPerm_nat (T : Ω ≃ᵐ Ω) (ℳ : SubSigma Ω)
    (hℳ_inv : ℳ.sub ≤ MeasurableSpace.comap T ℳ.sub) (n : ℕ) :
    ℳ.sub ≤
      MeasurableSpace.comap (⇑((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ (n : ℤ))) ℳ.sub := by
  let e : Equiv.Perm Ω := @MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T
  change ℳ.sub ≤ MeasurableSpace.comap (⇑(e ^ (n : ℤ))) ℳ.sub
  have hℳ_inv' : ℳ.sub ≤ MeasurableSpace.comap (⇑e) ℳ.sub := by
    simpa [e, MeasurableEquiv.coe_toEquiv] using hℳ_inv
  induction n with
  | zero => simp
  | succ n ih =>
      have hpow : (⇑(e ^ ((n + 1 : ℕ) : ℤ)) : Ω → Ω) = (⇑(e ^ (n : ℤ))) ∘ ⇑e := by
        ext ω
        rw [Nat.cast_add, Nat.cast_one, zpow_add, zpow_one]
        rfl
      rw [hpow, ← MeasurableSpace.comap_comp]
      exact hℳ_inv'.trans (MeasurableSpace.comap_mono ih)

/-- The two-sided `ℤ`-indexed filtration `ℱ_T i = comap (T^{i+1}) ℳ` generated by a measurable
equivalence `T : Ω ≃ᵐ Ω` and an invariant sub-`σ`-algebra `ℳ ≤ comap T ℳ`. -/
def stationaryFiltration (T : Ω ≃ᵐ Ω) (ℳ : MeasurableSpace Ω)
    (hm : ℳ ≤ mΩ) (hℳ_inv : ℳ ≤ MeasurableSpace.comap T ℳ) :
    MeasureTheory.Filtration ℤ mΩ where
  seq i :=
    MeasurableSpace.comap (⇑((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ (i + 1))) ℳ
  mono' i j hij := by
    obtain ⟨ℳ_box, rfl⟩ : ∃ m : SubSigma Ω, m.sub = ℳ := ⟨⟨ℳ⟩, rfl⟩
    let e : Equiv.Perm Ω := @MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T
    change MeasurableSpace.comap (⇑(e ^ (i + 1))) ℳ_box.sub ≤
      MeasurableSpace.comap (⇑(e ^ (j + 1))) ℳ_box.sub
    obtain ⟨n, hn⟩ : ∃ n : ℕ, j + 1 = (n : ℤ) + (i + 1) := ⟨(j - i).toNat, by omega⟩
    have hpow : (⇑(e ^ (j + 1)) : Ω → Ω) = (⇑(e ^ (n : ℤ))) ∘ (⇑(e ^ (i + 1))) := by
      rw [hn, zpow_add]
      rfl
    rw [hpow, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (le_comap_equivPerm_nat T ℳ_box hℳ_inv n)
  le' i := by
    obtain ⟨ℳ_box, rfl⟩ : ∃ m : SubSigma Ω, m.sub = ℳ := ⟨⟨ℳ⟩, rfl⟩
    exact (MeasurableSpace.comap_mono hm).trans (measurable_equivPerm_zpow T (i + 1)).comap_le

/-- Definitional unfolding of `stationaryFiltration`. -/
@[simp]
theorem stationaryFiltration_apply (T : Ω ≃ᵐ Ω) (ℳ : MeasurableSpace Ω)
    (hm : ℳ ≤ mΩ) (hℳ_inv : ℳ ≤ MeasurableSpace.comap T ℳ) (i : ℤ) :
    @stationaryFiltration Ω mΩ T ℳ hm hℳ_inv i =
      MeasurableSpace.comap (⇑((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ (i + 1))) ℳ := by
  obtain ⟨ℳ_box, rfl⟩ : ∃ m : SubSigma Ω, m.sub = ℳ := ⟨⟨ℳ⟩, rfl⟩
  rfl

/-- At `i = -1`, `stationaryFiltration` equals `ℳ`. -/
theorem stationaryFiltration_neg_one (T : Ω ≃ᵐ Ω) (ℳ : MeasurableSpace Ω)
    (hm : ℳ ≤ mΩ) (hℳ_inv : ℳ ≤ MeasurableSpace.comap T ℳ) :
    @stationaryFiltration Ω mΩ T ℳ hm hℳ_inv (-1) = ℳ := by
  obtain ⟨ℳ_box, rfl⟩ : ∃ m : SubSigma Ω, m.sub = ℳ := ⟨⟨ℳ⟩, rfl⟩
  simp

/-- At `i = 0`, `stationaryFiltration` equals `MeasurableSpace.comap T ℳ`. -/
theorem stationaryFiltration_zero (T : Ω ≃ᵐ Ω) (ℳ : MeasurableSpace Ω)
    (hm : ℳ ≤ mΩ) (hℳ_inv : ℳ ≤ MeasurableSpace.comap T ℳ) :
    @stationaryFiltration Ω mΩ T ℳ hm hℳ_inv 0 = MeasurableSpace.comap T ℳ := by
  obtain ⟨ℳ_box, rfl⟩ : ∃ m : SubSigma Ω, m.sub = ℳ := ⟨⟨ℳ⟩, rfl⟩
  simp [MeasurableEquiv.coe_toEquiv]

/-- Pulling back `stationaryFiltration i` along `T^k` shifts the index by `k`. -/
theorem comap_zpow_stationaryFiltration (T : Ω ≃ᵐ Ω) (ℳ : MeasurableSpace Ω)
    (hm : ℳ ≤ mΩ) (hℳ_inv : ℳ ≤ MeasurableSpace.comap T ℳ) (i k : ℤ) :
    MeasurableSpace.comap (⇑((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ k))
        (@stationaryFiltration Ω mΩ T ℳ hm hℳ_inv i) =
      @stationaryFiltration Ω mΩ T ℳ hm hℳ_inv (i + k) := by
  obtain ⟨ℳ_box, rfl⟩ : ∃ m : SubSigma Ω, m.sub = ℳ := ⟨⟨ℳ⟩, rfl⟩
  let e : Equiv.Perm Ω := @MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T
  change MeasurableSpace.comap (⇑(e ^ k)) (MeasurableSpace.comap (⇑(e ^ (i + 1))) ℳ_box.sub) =
    MeasurableSpace.comap (⇑(e ^ (i + k + 1))) ℳ_box.sub
  rw [MeasurableSpace.comap_comp]
  have hpow : (⇑(e ^ (i + 1)) ∘ ⇑(e ^ k) : Ω → Ω) = ⇑(e ^ (i + k + 1)) := by
    have hidx : i + 1 + k = i + k + 1 := by ring
    rw [← hidx, zpow_add e (i + 1) k]
    rfl
  rw [hpow]

private lemma comap_filtrationSup_stationaryFiltration (T : Ω ≃ᵐ Ω) (ℳ : SubSigma Ω)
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
    rw [h1]
    exact le_filtrationSup _ _
  · refine iSup_le fun i ↦ ?_
    have h1 : MeasurableSpace.comap (⇑T) (stationaryFiltration T ℳ.sub hm hℳ_inv (i - 1)) =
        stationaryFiltration T ℳ.sub hm hℳ_inv i := by
      rw [hcoe]
      have := comap_zpow_stationaryFiltration T ℳ.sub hm hℳ_inv (i - 1) 1
      simpa using this
    rw [← h1]
    exact MeasurableSpace.comap_mono (le_filtrationSup _ _)

private lemma comap_filtrationInf_stationaryFiltration (T : Ω ≃ᵐ Ω) (ℳ : SubSigma Ω)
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
    rw [← h1]
    exact MeasurableSpace.comap_mono (filtrationInf_le _ _)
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

end StationarySetup

/-! ### Corollary 2: Stationary martingale-coboundary criterion -/

section Corollary2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private lemma eventuallyEq_finset_sum'' {ι : Type*} (s : Finset ι) {f g : ι → Ω → ℝ}
    (h : ∀ i ∈ s, f i =ᵐ[μ] g i) :
    (∑ i ∈ s, f i) =ᵐ[μ] ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma condExp_comp_zpow (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    {ℳ : SubSigma Ω} (hm : ℳ.sub ≤ mΩ) (k : ℤ)
    {h : Ω → ℝ} (hh : AEStronglyMeasurable h μ) :
    μ[fun ω ↦ h (((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ k) ω) |
        MeasurableSpace.comap (⇑((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ k)) ℳ.sub] =ᵐ[μ]
      fun ω ↦ μ[h | ℳ.sub] (((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ k) ω) :=
  (measurePreserving_equivPerm_zpow T hT k).condExp_comap hm hh

omit [IsProbabilityMeasure μ] in
private lemma eLpNorm_comp_zpow (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ) (k : ℤ)
    {h : Ω → ℝ} (hh : AEStronglyMeasurable h μ) (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ h (((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ k) ω)) p μ = eLpNorm h p μ :=
  eLpNorm_comp_measurePreserving hh (measurePreserving_equivPerm_zpow T hT k)

/-- **Corollary 2** (`arXiv:2311.03134`, Section 1): for a stationary process `(f ∘ T^i)_{i ∈ ℤ}`
in a law-invariant Banach space `L`, the coboundary decomposition `f = m + g - g ∘ T` with
`(m ∘ T^i)` a martingale difference sequence holds if and only if the one-sided stationary
conditional sums converge in `L¹(μ)` to elements of `L.Carrier`. -/
theorem corollary_2_equiv (L : DistInvariantSpace μ)
    (hL_law : ∀ (x : L.Carrier) (g : Ω → ℝ), AEStronglyMeasurable g μ →
      Measure.map g μ = Measure.map (L.toLp1 x : Ω → ℝ) μ →
      ∃ y : L.Carrier, (L.toLp1 y : Ω → ℝ) =ᵐ[μ] g)
    (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (ℳ : MeasurableSpace Ω) (hm : ℳ ≤ mΩ) (hℳ_inv : ℳ ≤ MeasurableSpace.comap T ℳ)
    (f : L.Carrier)
    (hf_meas : μ[(L.toLp1 f : Ω → ℝ) |
        filtrationSup (@stationaryFiltration Ω mΩ T ℳ hm hℳ_inv)] =ᵐ[μ]
      (L.toLp1 f : Ω → ℝ))
    (hf_inf : μ[(L.toLp1 f : Ω → ℝ) | filtrationInf (@stationaryFiltration Ω mΩ T ℳ hm hℳ_inv)]
      =ᵐ[μ] 0) :
    (∃ (m g : L.Carrier) (m_fn : Ω → ℝ),
      IsMartingaleDiffSeq (@stationaryFiltration Ω mΩ T ℳ hm hℳ_inv) μ
        (fun i ω ↦ m_fn (((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ i) ω)) ∧
      (L.toLp1 m : Ω → ℝ) =ᵐ[μ] m_fn ∧
      (L.toLp1 f : Ω → ℝ) =ᵐ[μ]
        fun ω ↦ (L.toLp1 m : Ω → ℝ) ω + (L.toLp1 g : Ω → ℝ) ω - (L.toLp1 g : Ω → ℝ) (T ω)) ↔
    (∃ V₀ W₀ : L.Carrier,
      Tendsto (fun N : ℕ ↦
        eLpNorm ((∑ k ∈ Finset.range N,
          μ[fun ω ↦ (L.toLp1 f : Ω → ℝ)
            (((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ (k : ℤ)) ω) | ℳ]) -
          (L.toLp1 V₀ : Ω → ℝ)) 1 μ) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦
        eLpNorm ((∑ k ∈ Finset.range N,
          ((fun ω ↦ (L.toLp1 f : Ω → ℝ)
              (((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ (-(k : ℤ))) ω)) -
            μ[fun ω ↦ (L.toLp1 f : Ω → ℝ)
              (((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ (-(k : ℤ))) ω) | ℳ])) -
          (L.toLp1 W₀ : Ω → ℝ)) 1 μ) atTop (𝓝 0)) := by
  obtain ⟨ℳ_box, rfl⟩ : ∃ m : SubSigma Ω, m.sub = ℳ := ⟨⟨ℳ⟩, rfl⟩
  let e : Equiv.Perm Ω := @MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T
  set ℱ := stationaryFiltration T ℳ_box.sub hm hℳ_inv
  have hex_shift : ∀ (k : ℤ) (x : L.Carrier),
      ∃ y : L.Carrier, (L.toLp1 y : Ω → ℝ) =ᵐ[μ] fun ω ↦ (L.toLp1 x : Ω → ℝ) ((e ^ k) ω) := by
    intro k x
    have hmp : MeasurePreserving (⇑(e ^ k)) μ μ := measurePreserving_equivPerm_zpow T hT k
    have hae_x := (MeasureTheory.Lp.aestronglyMeasurable (L.toLp1 x)).ae_eq_mk
    have hm_x := (MeasureTheory.Lp.aestronglyMeasurable (L.toLp1 x)).measurable_mk
    refine hL_law x (fun ω ↦ (L.toLp1 x : Ω → ℝ) ((e ^ k) ω))
      ((MeasureTheory.Lp.aestronglyMeasurable _).comp_measurePreserving hmp) ?_
    change Measure.map ((L.toLp1 x : Ω → ℝ) ∘ ⇑(e ^ k)) μ =
      Measure.map (L.toLp1 x : Ω → ℝ) μ
    rw [Measure.map_congr (hmp.quasiMeasurePreserving.ae_eq_comp hae_x),
      Measure.map_congr hae_x, ← Measure.map_map hm_x hmp.measurable, hmp.map_eq]
  choose shiftOp hshiftOp using hex_shift
  let X : ℤ → L.Carrier := fun i ↦ shiftOp i f
  constructor
  · rintro ⟨m, g, m_fn, hm_mds, hm_ae, hf_decomp⟩
    -- Project `g` onto `ℱ_∞` and orthogonalize against `ℱ_{-∞}`
    let g₁ : L.Carrier := g - L.condExpOp (filtrationInf_le_ambient ℱ) g
    let g₂ : L.Carrier := L.condExpOp (filtrationSup_le ℱ) g₁
    have hg_inf : μ[(L.toLp1 g₁ : Ω → ℝ) | filtrationInf ℱ] =ᵐ[μ] 0 := by
      have hg1 : (L.toLp1 g₁ : Ω → ℝ) =ᵐ[μ]
          (L.toLp1 g : Ω → ℝ) - μ[(L.toLp1 g : Ω → ℝ) | filtrationInf ℱ] := by
        dsimp only [g₁]; rw [map_sub]
        exact (MeasureTheory.Lp.coeFn_sub _ _).trans
          (EventuallyEq.rfl.sub (L.toLp1_condExpOp_ae_eq _ _))
      have hce := condExp_congr_ae (m := filtrationInf ℱ) (μ := μ) hg1
      have hsub := condExp_sub ((MeasureTheory.Lp.memLp (L.toLp1 g)).integrable le_rfl)
        (integrable_condExp : Integrable (μ[(L.toLp1 g : Ω → ℝ) | filtrationInf ℱ]) μ)
        (filtrationInf ℱ)
      have hidem : μ[μ[(L.toLp1 g : Ω → ℝ) | filtrationInf ℱ] | filtrationInf ℱ] =
          μ[(L.toLp1 g : Ω → ℝ) | filtrationInf ℱ] :=
        condExp_of_stronglyMeasurable (filtrationInf_le_ambient ℱ)
          stronglyMeasurable_condExp integrable_condExp
      filter_upwards [hce, hsub] with ω ha hb
      simp [ha, hb, hidem]
    have hg_inf_inv : μ[(L.toLp1 g : Ω → ℝ) | filtrationInf ℱ] =ᵐ[μ]
        fun ω ↦ μ[(L.toLp1 g : Ω → ℝ) | filtrationInf ℱ] (T ω) := by
      have hce_T := hT.condExp_comap (filtrationInf_le_ambient ℱ)
        (MeasureTheory.Lp.aestronglyMeasurable (L.toLp1 g))
      rw [comap_filtrationInf_stationaryFiltration] at hce_T
      change μ[fun ω ↦ (L.toLp1 g : Ω → ℝ) (T ω) | filtrationInf ℱ] =ᵐ[μ]
        fun ω ↦ μ[(L.toLp1 g : Ω → ℝ) | filtrationInf ℱ] (T ω) at hce_T
      have hce_decomp := condExp_congr_ae (m := filtrationInf ℱ) (μ := μ) hf_decomp
      have hg_int := (MeasureTheory.Lp.memLp (L.toLp1 g)).integrable le_rfl
      have hg_T_int : Integrable (fun ω ↦ (L.toLp1 g : Ω → ℝ) (T ω)) μ :=
        (hT.integrable_comp_emb T.measurableEmbedding).mpr hg_int
      have hsub1 := condExp_sub
        (((MeasureTheory.Lp.memLp (L.toLp1 m)).integrable le_rfl).add hg_int)
        hg_T_int (filtrationInf ℱ)
      change μ[fun ω ↦ (L.toLp1 m : Ω → ℝ) ω + (L.toLp1 g : Ω → ℝ) ω -
          (L.toLp1 g : Ω → ℝ) (T ω) | filtrationInf ℱ] =ᵐ[μ]
        μ[fun ω ↦ (L.toLp1 m : Ω → ℝ) ω + (L.toLp1 g : Ω → ℝ) ω | filtrationInf ℱ] -
          μ[fun ω ↦ (L.toLp1 g : Ω → ℝ) (T ω) | filtrationInf ℱ] at hsub1
      have hadd1 := condExp_add ((MeasureTheory.Lp.memLp (L.toLp1 m)).integrable le_rfl)
        hg_int (filtrationInf ℱ)
      change μ[fun ω ↦ (L.toLp1 m : Ω → ℝ) ω + (L.toLp1 g : Ω → ℝ) ω | filtrationInf ℱ] =ᵐ[μ]
        μ[(L.toLp1 m : Ω → ℝ) | filtrationInf ℱ] +
          μ[(L.toLp1 g : Ω → ℝ) | filtrationInf ℱ] at hadd1
      have hm0 : μ[(L.toLp1 m : Ω → ℝ) | filtrationInf ℱ] =ᵐ[μ] 0 := by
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
      dsimp only [ℱ] at h1 h2 h3 h4 h5 h6 ⊢
      simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3 h4 h5 h6
      linarith
    have hg2_decomp : (L.toLp1 f : Ω → ℝ) =ᵐ[μ]
        fun ω ↦ (L.toLp1 m : Ω → ℝ) ω + (L.toLp1 g₂ : Ω → ℝ) ω - (L.toLp1 g₂ : Ω → ℝ) (T ω) := by
      have hg1_coe : (L.toLp1 g₁ : Ω → ℝ) =ᵐ[μ]
          (L.toLp1 g : Ω → ℝ) - μ[(L.toLp1 g : Ω → ℝ) | filtrationInf ℱ] := by
        dsimp only [g₁]; rw [map_sub]
        exact (MeasureTheory.Lp.coeFn_sub _ _).trans
          (EventuallyEq.rfl.sub (L.toLp1_condExpOp_ae_eq _ _))
      have hg1_T : (fun ω ↦ (L.toLp1 g₁ : Ω → ℝ) (T ω)) =ᵐ[μ]
          fun ω ↦ (L.toLp1 g : Ω → ℝ) (T ω) - μ[(L.toLp1 g : Ω → ℝ) | filtrationInf ℱ] (T ω) :=
        hT.quasiMeasurePreserving.ae_eq_comp hg1_coe
      have hm_sup : μ[m_fn | filtrationSup ℱ] = m_fn :=
        condExp_of_stronglyMeasurable (filtrationSup_le ℱ)
          ((hm_mds.1 0).mono (le_filtrationSup ℱ 0)) (hm_mds.2.1 0)
      have hm_int : Integrable m_fn μ := by
        simpa using hm_mds.2.1 0
      have hfm_ce : μ[(L.toLp1 f : Ω → ℝ) - m_fn | filtrationSup ℱ] =ᵐ[μ]
          (L.toLp1 f : Ω → ℝ) - m_fn := by
        have hsub := condExp_sub ((MeasureTheory.Lp.memLp (L.toLp1 f)).integrable le_rfl)
          hm_int (filtrationSup ℱ)
        filter_upwards [hsub, hf_meas] with ω ha hb
        simp only [Pi.sub_apply] at ha hb ⊢
        rw [ha, hb, hm_sup]
      have hg1_diff : (L.toLp1 g₁ : Ω → ℝ) - (fun ω ↦ (L.toLp1 g₁ : Ω → ℝ) (T ω)) =ᵐ[μ]
          (L.toLp1 f : Ω → ℝ) - m_fn := by
        filter_upwards [hf_decomp, hm_ae, hg1_coe, hg1_T, hg_inf_inv] with ω h1 h2 h3 h4 h5
        simp only [Pi.sub_apply] at h3 h4 ⊢
        linarith
      have hce_g1 : μ[(L.toLp1 g₁ : Ω → ℝ) - (fun ω ↦ (L.toLp1 g₁ : Ω → ℝ) (T ω)) |
          filtrationSup ℱ] =ᵐ[μ] (L.toLp1 f : Ω → ℝ) - m_fn :=
        (condExp_congr_ae hg1_diff).trans hfm_ce
      have hg1_int := (MeasureTheory.Lp.memLp (L.toLp1 g₁)).integrable le_rfl
      have hg1_T_int : Integrable (fun ω ↦ (L.toLp1 g₁ : Ω → ℝ) (T ω)) μ :=
        (hT.integrable_comp_emb T.measurableEmbedding).mpr hg1_int
      have hsub_sup := condExp_sub hg1_int hg1_T_int (filtrationSup ℱ)
      have hce_g1_T := hT.condExp_comap (filtrationSup_le ℱ)
        (MeasureTheory.Lp.aestronglyMeasurable (L.toLp1 g₁))
      rw [comap_filtrationSup_stationaryFiltration] at hce_g1_T
      change μ[fun ω ↦ (L.toLp1 g₁ : Ω → ℝ) (T ω) | filtrationSup ℱ] =ᵐ[μ]
        fun ω ↦ μ[(L.toLp1 g₁ : Ω → ℝ) | filtrationSup ℱ] (T ω) at hce_g1_T
      have hg2_coe := L.toLp1_condExpOp_ae_eq (filtrationSup_le ℱ) g₁
      have hg2_T : (fun ω ↦ (L.toLp1 g₂ : Ω → ℝ) (T ω)) =ᵐ[μ]
          fun ω ↦ μ[(L.toLp1 g₁ : Ω → ℝ) | filtrationSup ℱ] (T ω) :=
        hT.quasiMeasurePreserving.ae_eq_comp hg2_coe
      filter_upwards [hce_g1, hsub_sup, hce_g1_T, hg2_coe, hg2_T, hm_ae] with
        ω ha hb hc hd he hf
      dsimp only [ℱ, g₂] at ha hb hc hd he ⊢
      simp only [Pi.sub_apply] at ha hb hc
      linarith
    have hg2_sup : μ[(L.toLp1 g₂ : Ω → ℝ) | filtrationSup ℱ] =ᵐ[μ] (L.toLp1 g₂ : Ω → ℝ) := by
      have hg2_coe := L.toLp1_condExpOp_ae_eq (filtrationSup_le ℱ) g₁
      have hce := condExp_congr_ae (m := filtrationSup ℱ) (μ := μ) hg2_coe
      have hidem : μ[μ[(L.toLp1 g₁ : Ω → ℝ) | filtrationSup ℱ] | filtrationSup ℱ] =
          μ[(L.toLp1 g₁ : Ω → ℝ) | filtrationSup ℱ] :=
        condExp_of_stronglyMeasurable (filtrationSup_le ℱ)
          stronglyMeasurable_condExp integrable_condExp
      exact hce.trans ((EventuallyEq.of_eq hidem).trans hg2_coe.symm)
    have hg2_inf : μ[(L.toLp1 g₂ : Ω → ℝ) | filtrationInf ℱ] =ᵐ[μ] 0 := by
      have hg2_coe := L.toLp1_condExpOp_ae_eq (filtrationSup_le ℱ) g₁
      have hce := condExp_congr_ae (m := filtrationInf ℱ) (μ := μ) hg2_coe
      have htower :
          μ[μ[(L.toLp1 g₁ : Ω → ℝ) | filtrationSup ℱ] | filtrationInf ℱ] =ᵐ[μ]
            μ[(L.toLp1 g₁ : Ω → ℝ) | filtrationInf ℱ] :=
        condExp_condExp_of_le (m₁ := filtrationInf ℱ) (m₂ := filtrationSup ℱ)
          (m₀ := mΩ) (iInf_le_iSup (f := fun j : ℤ ↦ ℱ j)) (filtrationSup_le ℱ)
          (f := (L.toLp1 g₁ : Ω → ℝ))
      exact hce.trans (htower.trans hg_inf)
    let Y : ℤ → L.Carrier := fun i ↦ shiftOp i m
    let U : ℤ → L.Carrier := fun i ↦ shiftOp i g₂
    let Y_fn : ℤ → Ω → ℝ := fun i ω ↦ m_fn ((e ^ i) ω)
    have hY_ae : ∀ i : ℤ, (L.toLp1 (Y i) : Ω → ℝ) =ᵐ[μ] Y_fn i := fun i ↦
      (hshiftOp i m).trans
        ((measurePreserving_equivPerm_zpow T hT i).quasiMeasurePreserving.ae_eq_comp hm_ae)
    have hX_decomp : ∀ i : ℤ, (L.toLp1 (X i) : Ω → ℝ) =ᵐ[μ]
        (L.toLp1 (Y i) : Ω → ℝ) + (L.toLp1 (U i) : Ω → ℝ) - (L.toLp1 (U (i + 1)) : Ω → ℝ) := by
      intro i
      have hmp := measurePreserving_equivPerm_zpow T hT i
      have hshift_decomp := hmp.quasiMeasurePreserving.ae_eq_comp hg2_decomp
      have hpow1 : ∀ ω : Ω, T ((e ^ i) ω) = (e ^ (i + 1)) ω := by
        intro ω
        have hcoe : (⇑T : Ω → Ω) = ⇑e := by simp [e, MeasurableEquiv.coe_toEquiv]
        have heq : e ^ (i + 1) = e * e ^ i := by rw [add_comm, zpow_add, zpow_one]
        rw [hcoe, heq]
        rfl
      filter_upwards [hshiftOp i f, hshiftOp i m, hshiftOp i g₂, hshiftOp (i + 1) g₂,
        hshift_decomp] with ω h1 h2 h3 h4 h5
      simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply] at h5 ⊢
      rw [h1, h2, h3, h4, h5, hpow1]
    have hU_fwd : ∀ k : ℤ, Tendsto (fun i : ℕ ↦
        eLpNorm (μ[(L.toLp1 (U (k + (i : ℤ))) : Ω → ℝ) | ℱ k]) 1 μ) atTop (𝓝 0) := by
      intro k
      have hbot := tendsto_eLpNorm_one_condExp_atBot ℱ 0
        ((MeasureTheory.Lp.memLp (L.toLp1 g₂)).integrable le_rfl)
      have hbot0 : Tendsto (fun i : ℕ ↦
          eLpNorm (μ[(L.toLp1 g₂ : Ω → ℝ) | ℱ (0 - (i : ℤ))]) 1 μ) atTop (𝓝 0) := by
        refine hbot.congr fun i ↦ eLpNorm_congr_ae ?_
        filter_upwards [hg2_inf] with ω h1
        simp [h1]
      refine hbot0.congr fun i ↦ ?_
      have hce1 := condExp_congr_ae (m := ℱ k) (μ := μ) (hshiftOp (k + (i : ℤ)) g₂)
      have hcomap : ℱ k = MeasurableSpace.comap (⇑(e ^ (k + (i : ℤ))))
          (ℱ (0 - (i : ℤ))) := by
        have := @comap_zpow_stationaryFiltration Ω mΩ T ℳ_box.sub hm hℳ_inv
          (0 - (i : ℤ)) (k + (i : ℤ))
        have hidx : 0 - (i : ℤ) + (k + (i : ℤ)) = k := by ring
        rw [hidx] at this
        exact this.symm
      have hce2 := condExp_comp_zpow (ℳ := ⟨ℱ (0 - (i : ℤ))⟩) T hT (ℱ.le _) (k + (i : ℤ))
        (MeasureTheory.Lp.aestronglyMeasurable (L.toLp1 g₂))
      rw [← hcomap] at hce2
      rw [eLpNorm_congr_ae (hce1.trans hce2)]
      dsimp only
      exact (eLpNorm_comp_zpow T hT (k + (i : ℤ))
        ((stronglyMeasurable_condExp (m := ℱ (0 - (i : ℤ)))
          (f := (L.toLp1 g₂ : Ω → ℝ))).mono (ℱ.le (0 - (i : ℤ)))).aestronglyMeasurable
        1).symm
    have hU_bwd : ∀ k : ℤ, Tendsto (fun i : ℕ ↦
        eLpNorm ((L.toLp1 (U (k - (i : ℤ))) : Ω → ℝ) -
          μ[(L.toLp1 (U (k - (i : ℤ))) : Ω → ℝ) | ℱ k]) 1 μ) atTop (𝓝 0) := by
      intro k
      have htop := tendsto_eLpNorm_one_condExp_atTop (μ := μ) ℱ 0 (L.toLp1 g₂ : Ω → ℝ)
      have htop0 : Tendsto (fun i : ℕ ↦
          eLpNorm ((L.toLp1 g₂ : Ω → ℝ) - μ[(L.toLp1 g₂ : Ω → ℝ) | ℱ (0 + (i : ℤ))]) 1 μ)
          atTop (𝓝 0) := by
        refine htop.congr fun i ↦ ?_
        rw [← eLpNorm_neg, neg_sub]
        refine eLpNorm_congr_ae ?_
        filter_upwards [hg2_sup] with ω h1
        simp [h1]
      refine htop0.congr fun i ↦ ?_
      have hcomap : ℱ k = MeasurableSpace.comap (⇑(e ^ (k - (i : ℤ))))
          (ℱ (0 + (i : ℤ))) := by
        have := @comap_zpow_stationaryFiltration Ω mΩ T ℳ_box.sub hm hℳ_inv
          (0 + (i : ℤ)) (k - (i : ℤ))
        have hidx : 0 + (i : ℤ) + (k - (i : ℤ)) = k := by ring
        rw [hidx] at this
        exact this.symm
      have hce1 := condExp_congr_ae (m := ℱ k) (μ := μ) (hshiftOp (k - (i : ℤ)) g₂)
      have hce2 := condExp_comp_zpow (ℳ := ⟨ℱ (0 + (i : ℤ))⟩) T hT (ℱ.le _) (k - (i : ℤ))
        (MeasureTheory.Lp.aestronglyMeasurable (L.toLp1 g₂))
      rw [← hcomap] at hce2
      have hae_sub : (L.toLp1 (U (k - (i : ℤ))) : Ω → ℝ) -
          μ[(L.toLp1 (U (k - (i : ℤ))) : Ω → ℝ) | ℱ k] =ᵐ[μ]
          fun ω ↦ ((L.toLp1 g₂ : Ω → ℝ) - μ[(L.toLp1 g₂ : Ω → ℝ) | ℱ (0 + (i : ℤ))])
            ((e ^ (k - (i : ℤ))) ω) := by
        filter_upwards [hshiftOp (k - (i : ℤ)) g₂, hce1, hce2] with ω h1 h2 h3
        simp only [Pi.sub_apply]
        rw [h1, h2, h3]
      rw [eLpNorm_congr_ae hae_sub]
      exact (eLpNorm_comp_zpow T hT (k - (i : ℤ))
        ((MeasureTheory.Lp.aestronglyMeasurable _).sub
          ((stronglyMeasurable_condExp (m := ℱ (0 + (i : ℤ)))
            (f := (L.toLp1 g₂ : Ω → ℝ))).mono (ℱ.le (0 + (i : ℤ)))).aestronglyMeasurable)
        1).symm
    obtain ⟨V_0, W'_0, hV0, hW'0⟩ :=
      ((theorem_1_equiv L ℱ X).mp ⟨Y, U, Y_fn, hm_mds, hY_ae, hX_decomp, hU_fwd, hU_bwd⟩) 0
    refine ⟨V_0, W'_0 + (f - L.condExpOp hm f), ?_, ?_⟩
    · refine hV0.congr fun N ↦ eLpNorm_congr_ae ?_
      have hsum := eventuallyEq_finset_sum'' (Finset.range N) fun k _ ↦
        condExp_congr_ae (m := ℳ_box.sub) (μ := μ) (hshiftOp (0 + (k : ℤ)) f)
      have hF : ℱ (0 - 1) = ℳ_box.sub := by
        dsimp only [ℱ]
        rw [zero_sub]
        exact stationaryFiltration_neg_one T ℳ_box.sub hm hℳ_inv
      filter_upwards [hsum] with ω h1
      simp only [hF, zero_add] at h1 ⊢
      exact congr_arg (fun r : ℝ ↦ r - (L.toLp1 V_0 : Ω → ℝ) ω) h1
    · refine (tendsto_add_atTop_iff_nat 1).mp (hW'0.congr fun N ↦ ?_)
      refine eLpNorm_congr_ae ?_
      have hF : ℱ (-1) = ℳ_box.sub := by
        dsimp only [ℱ]
        exact stationaryFiltration_neg_one T ℳ_box.sub hm hℳ_inv
      have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      have h0_not_mem : (0 : ℕ) ∉ Finset.Icc 1 N := by simp
      have hsum_shift := eventuallyEq_finset_sum'' (Finset.Icc 1 N) fun i _ ↦
        (hshiftOp (0 - (i : ℤ)) f).sub
          (condExp_congr_ae (m := ℳ_box.sub) (μ := μ) (hshiftOp (0 - (i : ℤ)) f))
      rw [map_add, map_sub]
      filter_upwards [hsum_shift,
        MeasureTheory.Lp.coeFn_add (L.toLp1 W'_0)
          (L.toLp1 f - L.toLp1 (L.condExpOp hm f)),
        MeasureTheory.Lp.coeFn_sub (L.toLp1 f) (L.toLp1 (L.condExpOp hm f)),
        L.toLp1_condExpOp_ae_eq hm f] with ω h1 h2 h3 h4
      rw [hrange, Finset.sum_insert h0_not_mem]
      have he_eq : (@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) = e := rfl
      simp only [X, Nat.cast_zero, neg_zero, zpow_zero,
        Equiv.Perm.coe_one, id_eq, zero_sub, he_eq,
        hF, Pi.add_apply, Pi.sub_apply, Finset.sum_apply] at h1 h2 h3 h4 ⊢
      linarith
  · rintro ⟨V₀, W₀, hV₀, hW₀⟩
    let W'_0 : L.Carrier := W₀ - (f - L.condExpOp hm f)
    let V : ℤ → L.Carrier := fun k ↦ shiftOp k V₀
    let W : ℤ → L.Carrier := fun k ↦ shiftOp k W'_0
    have hV : ∀ k : ℤ, Tendsto (fun N : ℕ ↦
        eLpNorm ((∑ i ∈ Finset.range N, μ[(L.toLp1 (X (k + (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)]) -
          (L.toLp1 (V k) : Ω → ℝ)) 1 μ) atTop (𝓝 0) := by
      intro k
      have hcomap : ℱ (k - 1) = MeasurableSpace.comap (⇑(e ^ k)) ℳ_box.sub := by
        have := @comap_zpow_stationaryFiltration Ω mΩ T ℳ_box.sub hm hℳ_inv (-1) k
        have hidx : (-1 : ℤ) + k = k - 1 := by ring
        rw [hidx, stationaryFiltration_neg_one] at this
        exact this.symm
      have hV_eq : ∀ N : ℕ,
          eLpNorm ((∑ i ∈ Finset.range N, μ[(L.toLp1 (X (k + (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)]) -
            (L.toLp1 (V k) : Ω → ℝ)) 1 μ =
          eLpNorm ((∑ i ∈ Finset.range N,
            μ[fun ω ↦ (L.toLp1 f : Ω → ℝ)
              (((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ (i : ℤ)) ω) | ℳ_box.sub]) -
            (L.toLp1 V₀ : Ω → ℝ)) 1 μ := by
        intro N
        have hsum := eventuallyEq_finset_sum'' (Finset.range N) fun i _ ↦
          (condExp_congr_ae (m := ℱ (k - 1)) (μ := μ) (hshiftOp (k + (i : ℤ)) f)).trans
            (by
              have hpow : ∀ ω : Ω, (L.toLp1 f : Ω → ℝ) ((e ^ (k + (i : ℤ))) ω) =
                  (L.toLp1 f : Ω → ℝ) ((e ^ (i : ℤ)) ((e ^ k) ω)) := by
                intro ω
                rw [add_comm, zpow_add]
                rfl
              simp_rw [hpow, hcomap]
              exact condExp_comp_zpow (ℳ := ℳ_box) T hT hm k
                ((MeasureTheory.Lp.aestronglyMeasurable (μ := μ)
                  (L.toLp1 f)).comp_measurePreserving
                  (measurePreserving_equivPerm_zpow T hT (i : ℤ))))
        have hae : (∑ i ∈ Finset.range N, μ[(L.toLp1 (X (k + (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)]) -
            (L.toLp1 (V k) : Ω → ℝ) =ᵐ[μ]
            fun ω ↦ ((∑ i ∈ Finset.range N,
              μ[fun ω' ↦ (L.toLp1 f : Ω → ℝ) ((e ^ (i : ℤ)) ω') | ℳ_box.sub]) -
              (L.toLp1 V₀ : Ω → ℝ)) ((e ^ k) ω) := by
          filter_upwards [hsum, hshiftOp k V₀] with ω h1 h2
          simp only [Pi.sub_apply, Finset.sum_apply] at h1 ⊢
          rw [h2]
          exact congr_arg (fun r : ℝ ↦ r - (L.toLp1 V₀ : Ω → ℝ) ((e ^ k) ω)) h1
        rw [eLpNorm_congr_ae hae]
        exact eLpNorm_comp_zpow T hT k
          ((Finset.aestronglyMeasurable_sum _ fun _ _ ↦
            ((stronglyMeasurable_condExp (m := ℳ_box.sub)).mono hm).aestronglyMeasurable).sub
            (MeasureTheory.Lp.aestronglyMeasurable (μ := μ) (L.toLp1 V₀))) 1
      exact hV₀.congr fun N ↦ (hV_eq N).symm
    have hW : ∀ k : ℤ, Tendsto (fun N : ℕ ↦
        eLpNorm ((∑ i ∈ Finset.Icc 1 N, ((L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) -
          μ[(L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)])) -
          (L.toLp1 (W k) : Ω → ℝ)) 1 μ) atTop (𝓝 0) := by
      intro k
      have hW'0_eq : ∀ N : ℕ,
          eLpNorm ((∑ i ∈ Finset.Icc 1 N, ((L.toLp1 (X (0 - (i : ℤ))) : Ω → ℝ) -
            μ[(L.toLp1 (X (0 - (i : ℤ))) : Ω → ℝ) | ℱ (0 - 1)])) -
            (L.toLp1 W'_0 : Ω → ℝ)) 1 μ =
          eLpNorm ((∑ i ∈ Finset.range (N + 1),
            ((fun ω ↦ (L.toLp1 f : Ω → ℝ)
                (((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ (-(i : ℤ))) ω)) -
              μ[fun ω ↦ (L.toLp1 f : Ω → ℝ)
                (((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ (-(i : ℤ))) ω) | ℳ_box.sub])) -
            (L.toLp1 W₀ : Ω → ℝ)) 1 μ := by
        intro N
        refine eLpNorm_congr_ae ?_
        have hF : ℱ (-1) = ℳ_box.sub := by
          dsimp only [ℱ]
          exact stationaryFiltration_neg_one T ℳ_box.sub hm hℳ_inv
        have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
          ext i
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
          omega
        have h0_not_mem : (0 : ℕ) ∉ Finset.Icc 1 N := by simp
        have hsum_shift := eventuallyEq_finset_sum'' (Finset.Icc 1 N) fun i _ ↦
          (hshiftOp (0 - (i : ℤ)) f).sub
            (condExp_congr_ae (m := ℳ_box.sub) (μ := μ) (hshiftOp (0 - (i : ℤ)) f))
        dsimp only [W'_0]; rw [map_sub, map_sub]
        filter_upwards [hsum_shift,
          MeasureTheory.Lp.coeFn_sub (L.toLp1 W₀) (L.toLp1 f - L.toLp1 (L.condExpOp hm f)),
          MeasureTheory.Lp.coeFn_sub (L.toLp1 f) (L.toLp1 (L.condExpOp hm f)),
          L.toLp1_condExpOp_ae_eq hm f] with ω h1 h2 h3 h4
        rw [hrange, Finset.sum_insert h0_not_mem]
        have he_eq : (@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) = e := rfl
        simp only [X, Nat.cast_zero, neg_zero, zpow_zero,
          Equiv.Perm.coe_one, id_eq, zero_sub, he_eq,
          hF, Pi.add_apply, Pi.sub_apply, Finset.sum_apply] at h1 h2 h3 h4 ⊢
        linarith
      have hW'0_lim : Tendsto (fun N : ℕ ↦
          eLpNorm ((∑ i ∈ Finset.Icc 1 N, ((L.toLp1 (X (0 - (i : ℤ))) : Ω → ℝ) -
            μ[(L.toLp1 (X (0 - (i : ℤ))) : Ω → ℝ) | ℱ (0 - 1)])) -
            (L.toLp1 W'_0 : Ω → ℝ)) 1 μ) atTop (𝓝 0) :=
        (hW₀.comp (tendsto_add_atTop_nat 1)).congr fun N ↦ (hW'0_eq N).symm
      have hcomap : ℱ (k - 1) = MeasurableSpace.comap (⇑(e ^ k)) (ℱ (0 - 1)) := by
        have := @comap_zpow_stationaryFiltration Ω mΩ T ℳ_box.sub hm hℳ_inv (-1) k
        have hidx : (-1 : ℤ) + k = k - 1 := by ring
        rw [hidx] at this
        exact this.symm
      have hW_eq : ∀ N : ℕ,
          eLpNorm ((∑ i ∈ Finset.Icc 1 N, ((L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) -
            μ[(L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)])) -
            (L.toLp1 (W k) : Ω → ℝ)) 1 μ =
          eLpNorm ((∑ i ∈ Finset.Icc 1 N, ((L.toLp1 (X (0 - (i : ℤ))) : Ω → ℝ) -
            μ[(L.toLp1 (X (0 - (i : ℤ))) : Ω → ℝ) | ℱ (0 - 1)])) -
            (L.toLp1 W'_0 : Ω → ℝ)) 1 μ := by
        intro N
        have hsum := eventuallyEq_finset_sum'' (Finset.Icc 1 N) fun i _ ↦ by
          have hpow : ∀ ω : Ω, (L.toLp1 f : Ω → ℝ) ((e ^ (k - (i : ℤ))) ω) =
              (L.toLp1 f : Ω → ℝ) ((e ^ (0 - (i : ℤ))) ((e ^ k) ω)) := by
            intro ω
            have hidx : k - (i : ℤ) = 0 - (i : ℤ) + k := by ring
            rw [hidx, zpow_add]
            rfl
          have h1 : (L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) =ᵐ[μ]
              fun ω ↦ (L.toLp1 (X (0 - (i : ℤ))) : Ω → ℝ) ((e ^ k) ω) :=
            (hshiftOp (k - (i : ℤ)) f).trans
              ((EventuallyEq.of_eq (funext hpow)).trans
                ((measurePreserving_equivPerm_zpow T hT k).quasiMeasurePreserving.ae_eq_comp
                  (hshiftOp (0 - (i : ℤ)) f)).symm)
          have h2 : μ[(L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)] =ᵐ[μ]
              fun ω ↦ μ[(L.toLp1 (X (0 - (i : ℤ))) : Ω → ℝ) | ℱ (0 - 1)]
                ((e ^ k) ω) := by
            refine (condExp_congr_ae h1).trans ?_
            rw [hcomap]
            exact condExp_comp_zpow (ℳ := ⟨ℱ (0 - 1)⟩) T hT (ℱ.le _) k
              (MeasureTheory.Lp.aestronglyMeasurable (μ := μ)
                (L.toLp1 (X (0 - (i : ℤ)))))
          exact h1.sub h2
        have hae : (∑ i ∈ Finset.Icc 1 N, ((L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) -
            μ[(L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)])) -
            (L.toLp1 (W k) : Ω → ℝ) =ᵐ[μ]
            fun ω ↦ ((∑ i ∈ Finset.Icc 1 N, ((L.toLp1 (X (0 - (i : ℤ))) : Ω → ℝ) -
              μ[(L.toLp1 (X (0 - (i : ℤ))) : Ω → ℝ) | ℱ (0 - 1)])) -
              (L.toLp1 W'_0 : Ω → ℝ)) ((e ^ k) ω) := by
          filter_upwards [hsum, hshiftOp k W'_0] with ω h1 h2
          simp only [Pi.sub_apply, Finset.sum_apply] at h1 ⊢
          rw [h1, h2]
        rw [eLpNorm_congr_ae hae]
        exact eLpNorm_comp_zpow T hT k
          ((Finset.aestronglyMeasurable_sum _ fun _ _ ↦
            (MeasureTheory.Lp.aestronglyMeasurable (μ := μ) (L.toLp1 (X (0 - _)))).sub
              ((stronglyMeasurable_condExp (m := ℱ (0 - 1))).mono
                (ℱ.le _)).aestronglyMeasurable).sub
            (MeasureTheory.Lp.aestronglyMeasurable (μ := μ) (L.toLp1 W'_0))) 1
      exact hW'0_lim.congr fun N ↦ (hW_eq N).symm
    obtain ⟨Y, U, Y_fn, hY, hY_ae, hX_decomp, hU_fwd, hU_bwd⟩ :=
      (theorem_1_equiv L ℱ X).mpr fun k ↦ ⟨V k, W k, hV k, hW k⟩
    obtain ⟨hU_eq, _⟩ := theorem_1_unique L ℱ X Y U Y_fn hY hY_ae hX_decomp hU_fwd hU_bwd V W hV hW
    have hU0_ae : (L.toLp1 (U 0) : Ω → ℝ) =ᵐ[μ]
        (L.toLp1 V₀ : Ω → ℝ) - (L.toLp1 W'_0 : Ω → ℝ) := by
      rw [hU_eq 0]; dsimp only [V, W]; rw [map_sub]
      filter_upwards
        [MeasureTheory.Lp.coeFn_sub (L.toLp1 (shiftOp 0 V₀)) (L.toLp1 (shiftOp 0 W'_0)),
        hshiftOp 0 V₀, hshiftOp 0 W'_0] with ω h1 h2 h3
      simp only [Pi.sub_apply, zpow_zero, Equiv.Perm.coe_one, id_eq] at h1 h2 h3 ⊢
      rw [h1, h2, h3]
    have hUk_shift : ∀ k : ℤ, (L.toLp1 (U k) : Ω → ℝ) =ᵐ[μ]
        fun ω ↦ (L.toLp1 (U 0) : Ω → ℝ) ((e ^ k) ω) := by
      intro k
      have hpull :=
        (measurePreserving_equivPerm_zpow T hT k).quasiMeasurePreserving.ae_eq_comp hU0_ae
      rw [hU_eq k]; dsimp only [V, W]; rw [map_sub]
      filter_upwards
        [MeasureTheory.Lp.coeFn_sub (L.toLp1 (shiftOp k V₀)) (L.toLp1 (shiftOp k W'_0)),
        hshiftOp k V₀, hshiftOp k W'_0, hpull] with ω h1 h2 h3 h4
      simp only [Pi.sub_apply, Function.comp_apply] at h1 h4 ⊢
      rw [h1, h2, h3, ← h4]
    refine ⟨Y 0, U 0, Y_fn 0, ?_, hY_ae 0, ?_⟩
    · change IsMartingaleDiffSeq ℱ μ (fun i ω ↦ Y_fn 0 ((e ^ i) ω))
      have hf_decomp0 : (L.toLp1 f : Ω → ℝ) =ᵐ[μ] fun ω ↦
          (L.toLp1 (Y 0) : Ω → ℝ) ω + (L.toLp1 (U 0) : Ω → ℝ) ω -
            (L.toLp1 (U 0) : Ω → ℝ) (T ω) := by
        have hU1 := hUk_shift 1
        have hcoe : (⇑e : Ω → Ω) = ⇑T := @MeasurableEquiv.coe_toEquiv Ω Ω mΩ mΩ T
        simp only [zpow_one, hcoe] at hU1
        filter_upwards [hshiftOp 0 f, hX_decomp 0, hU1] with ω h1 h2 h3
        simp only [zpow_zero, Equiv.Perm.coe_one, id_eq, zero_add,
          Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢
        rw [← h1, h2, h3]
      have hm_shift : ∀ i : ℤ,
          (fun ω ↦ Y_fn 0 ((e ^ i) ω)) =ᵐ[μ] Y_fn i := by
        intro i
        have hmp := measurePreserving_equivPerm_zpow T hT i
        have hpull_f := hmp.quasiMeasurePreserving.ae_eq_comp hf_decomp0
        have hpull_m := hmp.quasiMeasurePreserving.ae_eq_comp (hY_ae 0)
        have hpow1 : ∀ ω : Ω, T ((e ^ i) ω) = (e ^ (i + 1)) ω := by
          intro ω
          have hcoe : (⇑T : Ω → Ω) = ⇑e := by simp [e, MeasurableEquiv.coe_toEquiv]
          have heq : e ^ (i + 1) = e * e ^ i := by rw [add_comm, zpow_add, zpow_one]
          rw [hcoe, heq]
          rfl
        filter_upwards [hpull_f, hpull_m, hshiftOp i f, hX_decomp i, hUk_shift i,
          hUk_shift (i + 1), hY_ae i] with ω h1 h2 h3 h4 h5 h6 h7
        simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply] at h2 h4 ⊢
        rw [← h2, ← h7]
        have h1' : (L.toLp1 f : Ω → ℝ) ((e ^ i) ω) =
            (L.toLp1 (Y 0) : Ω → ℝ) ((e ^ i) ω) +
              (L.toLp1 (U 0) : Ω → ℝ) ((e ^ i) ω) -
              (L.toLp1 (U 0) : Ω → ℝ) ((e ^ (i + 1)) ω) := by
          have he_eq : (@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) = e := rfl
          simp only [Function.comp_apply, he_eq, hpow1 ω] at h1
          exact h1
        linarith
      rw [isMartingaleDiffSeq_iff]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · have hcomap : ℱ i = MeasurableSpace.comap (⇑(e ^ i)) (ℱ 0) := by
          have := @comap_zpow_stationaryFiltration Ω mΩ T ℳ_box.sub hm hℳ_inv 0 i
          rw [zero_add] at this
          exact this.symm
        rw [hcomap]
        exact (hY.1 0).comp_measurable (comap_measurable _)
      · let Ti : Ω ≃ᵐ Ω :=
          { toEquiv := e ^ i
            measurable_toFun := measurable_equivPerm_zpow T i
            measurable_invFun := by
              have hinv : ⇑((e ^ i).symm) = ⇑(e ^ (-i)) := by
                rw [← Equiv.Perm.inv_def, zpow_neg]
              rw [hinv]
              exact measurable_equivPerm_zpow T (-i) }
        exact ((measurePreserving_equivPerm_zpow T hT i).integrable_comp_emb
          Ti.measurableEmbedding).mpr (hY.2.1 0)
      · exact (condExp_congr_ae (hm_shift i)).trans (hY.2.2 i)
    · have hU1 := hUk_shift 1
      filter_upwards [hshiftOp 0 f, hX_decomp 0, hU1] with ω h1 h2 h3
      simp only [zpow_zero, Equiv.Perm.coe_one, id_eq, zero_add,
        Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢
      have h3' : (L.toLp1 (U 1) : Ω → ℝ) ω = (L.toLp1 (U 0) : Ω → ℝ) (T ω) := h3
      rw [← h1, h2, h3']

end Corollary2

end Papers.arxiv_2311_03134
