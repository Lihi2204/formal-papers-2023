module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinlu Li, Li Cheng, Lishan Liu, Linsen Xie,
   "Directional Differentiability of the Metric Projection Operator in Hilbert Spaces and
   Hilbertian Bochner Spaces", arXiv:2310.16254v1, https://arxiv.org/abs/2310.16254v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2310_16254.TrigBasis

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Positive Cone and Odd/Even Subspace Projections in `L^2([-\pi, \pi])`

Formalization of Subsection 6.2 of
Jinlu Li, Li Cheng, Lishan Liu, and Linsen Xie,
*Directional Differentiability of the Metric Projection Operator in Hilbert Spaces and
Hilbertian Bochner Spaces* (`arXiv:2310.16254`):

* **Subsection 6.2 (`(6.3)`, `Corollary 6.1`, `(I)`–`(II)`, `Lemma 6.1`, `Corollary 6.2`,
  `Corollary 6.3`)**: Trigonometric positive cone `trigPosCone` and dual cone `trigDualCone`,
  empty interiors and non-open quasi-interiors (`Corollary 6.1`), odd and even `L^2` subspaces
  `oddL2Submodule` and `evenL2Submodule`, repaired fiber characterizations (`Lemma 6.1`),
  repaired odd/even positive-part projection expansions (`Corollary 6.2`), and directional
  derivatives of `P_K` (`Corollary 6.3`).
-/

public section

namespace Papers.arxiv_2310_16254

open Filter MeasureTheory Set Topology Metric
open scoped InnerProductSpace ENNReal

section TrigonometricBasis

/-! ### Subsection 6.2: Positive Cone, Odd/Even Subspaces, and Metric Projection -/

/-- **Subsection 6.2**: The positive cone `K` of
`Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))` with respect to the trigonometric
orthonormal basis `{e_n}`. -/
noncomputable abbrev trigPosCone : Set (Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :=
  basisPosCone trigHilbertBasis

/-- **Subsection 6.2**: The quasi-interior `K^+` of `trigPosCone`. -/
noncomputable abbrev trigPosConeInt : Set (Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :=
  basisPosConeInt trigHilbertBasis

/-- **Subsection 6.2**: The algebraic boundary `∂K` of `trigPosCone`. -/
noncomputable abbrev trigPosConeBoundary :
    Set (Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :=
  basisPosConeBoundary trigHilbertBasis

/-- **Subsection 6.2**: The dual cone `K^{⋈} = -K` of `trigPosCone`. -/
noncomputable abbrev trigDualCone : Set (Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :=
  basisDualCone trigHilbertBasis

/-- **Subsection 6.2**: The negative quasi-interior `K^-` of `trigDualCone`. -/
noncomputable abbrev trigDualConeInt :
    Set (Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :=
  basisDualConeInt trigHilbertBasis

/-- **Corollary 6.1(i)**: Neither `K^+` nor `K^-` is open in
`Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))`. -/
theorem corollary_6_1_i :
    ¬ IsOpen trigPosConeInt ∧ ¬ IsOpen trigDualConeInt :=
  ⟨not_isOpen_basisPosConeInt trigHilbertBasis, not_isOpen_basisDualConeInt trigHilbertBasis⟩

/-- **Corollary 6.1(ii)**: Both `K` and `K^{⋈}` have empty topological interior. -/
theorem corollary_6_1_ii :
    interior trigPosCone = ∅ ∧ interior trigDualCone = ∅ :=
  ⟨interior_basisPosCone_eq_empty trigHilbertBasis,
    interior_basisDualCone_eq_empty trigHilbertBasis⟩

private lemma measurePreserving_neg_Ioo :
    MeasurePreserving Neg.neg (volume.restrict (Set.Ioo (-Real.pi) Real.pi))
      (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) := by
  refine ⟨measurable_neg, ?_⟩
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  refine Measure.ext_of_Ioc _ _ fun a b hab => ?_
  rw [Measure.map_apply measurable_neg measurableSet_Ioc,
    Measure.restrict_apply measurableSet_Ioc,
    Measure.restrict_apply (measurable_neg measurableSet_Ioc)]
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioc a b = Set.Ico (-b) (-a) := by
    ext x
    simp [and_comm]
  rw [hpre]
  have hvol1 : volume (Set.Ioc a b ∩ Set.Ioo (-Real.pi) Real.pi) =
      ENNReal.ofReal (min b Real.pi - max a (-Real.pi)) := by
    refine le_antisymm ?_ ?_
    · calc volume (Set.Ioc a b ∩ Set.Ioo (-Real.pi) Real.pi)
        _ ≤ volume (Set.Icc (max a (-Real.pi)) (min b Real.pi)) := by
          refine measure_mono fun x hx => ?_
          exact ⟨max_le (le_of_lt hx.1.1) (le_of_lt hx.2.1), le_min hx.1.2 (le_of_lt hx.2.2)⟩
        _ = ENNReal.ofReal (min b Real.pi - max a (-Real.pi)) := Real.volume_Icc
    · calc ENNReal.ofReal (min b Real.pi - max a (-Real.pi))
        _ = volume (Set.Ioo (max a (-Real.pi)) (min b Real.pi)) := Real.volume_Ioo.symm
        _ ≤ volume (Set.Ioc a b ∩ Set.Ioo (-Real.pi) Real.pi) := by
          refine measure_mono fun x hx => ?_
          have h1 := max_lt_iff.mp hx.1
          have h2 := lt_min_iff.mp hx.2
          exact ⟨⟨h1.1, le_of_lt h2.1⟩, ⟨h1.2, h2.2⟩⟩
  have hvol2 : volume (Set.Ico (-b) (-a) ∩ Set.Ioo (-Real.pi) Real.pi) =
      ENNReal.ofReal (min (-a) Real.pi - max (-b) (-Real.pi)) := by
    refine le_antisymm ?_ ?_
    · calc volume (Set.Ico (-b) (-a) ∩ Set.Ioo (-Real.pi) Real.pi)
        _ ≤ volume (Set.Icc (max (-b) (-Real.pi)) (min (-a) Real.pi)) := by
          refine measure_mono fun x hx => ?_
          exact ⟨max_le hx.1.1 (le_of_lt hx.2.1), le_min (le_of_lt hx.1.2) (le_of_lt hx.2.2)⟩
        _ = ENNReal.ofReal (min (-a) Real.pi - max (-b) (-Real.pi)) := Real.volume_Icc
    · calc ENNReal.ofReal (min (-a) Real.pi - max (-b) (-Real.pi))
        _ = volume (Set.Ioo (max (-b) (-Real.pi)) (min (-a) Real.pi)) := Real.volume_Ioo.symm
        _ ≤ volume (Set.Ico (-b) (-a) ∩ Set.Ioo (-Real.pi) Real.pi) := by
          refine measure_mono fun x hx => ?_
          have h1 := max_lt_iff.mp hx.1
          have h2 := lt_min_iff.mp hx.2
          exact ⟨⟨le_of_lt h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
  rw [hvol1, hvol2]
  congr 1
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- **Subsection 6.2**: The closed subspace `O` of almost-everywhere odd functions in
`Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))`. -/
def oddL2Submodule : Submodule ℝ (Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) where
  carrier := {f | ∀ᵐ t ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi), f (-t) = -f t}
  zero_mem' := by
    have h0 := MeasureTheory.ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self
      (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)))
    have h0_neg := measurePreserving_neg_Ioo.quasiMeasurePreserving.ae h0
    filter_upwards [h0, h0_neg] with t ht ht_neg
    simp only [Pi.zero_apply] at ht ht_neg
    rw [ht, ht_neg, neg_zero]
  add_mem' {f g} hf hg := by
    have hadd := MeasureTheory.ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self
      (Lp.coeFn_add f g)
    have hadd_neg := measurePreserving_neg_Ioo.quasiMeasurePreserving.ae hadd
    filter_upwards [hf, hg, hadd, hadd_neg] with t hft hgt h1 h2
    simp only [Pi.add_apply] at h1 h2
    rw [h2, h1, hft, hgt]
    ring
  smul_mem' c {f} hf := by
    have hsmul := MeasureTheory.ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self
      (Lp.coeFn_smul c f)
    have hsmul_neg := measurePreserving_neg_Ioo.quasiMeasurePreserving.ae hsmul
    filter_upwards [hf, hsmul, hsmul_neg] with t hft h1 h2
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [h2, h1, hft]
    ring

/-- **Subsection 6.2**: The closed subspace `E` of almost-everywhere even functions in
`Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))`. -/
def evenL2Submodule : Submodule ℝ (Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) where
  carrier := {f | ∀ᵐ t ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi), f (-t) = f t}
  zero_mem' := by
    have h0 := MeasureTheory.ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self
      (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)))
    have h0_neg := measurePreserving_neg_Ioo.quasiMeasurePreserving.ae h0
    filter_upwards [h0, h0_neg] with t ht ht_neg
    simp only [Pi.zero_apply] at ht ht_neg
    rw [ht, ht_neg]
  add_mem' {f g} hf hg := by
    have hadd := MeasureTheory.ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self
      (Lp.coeFn_add f g)
    have hadd_neg := measurePreserving_neg_Ioo.quasiMeasurePreserving.ae hadd
    filter_upwards [hf, hg, hadd, hadd_neg] with t hft hgt h1 h2
    simp only [Pi.add_apply] at h1 h2
    rw [h2, h1, hft, hgt]
  smul_mem' c {f} hf := by
    have hsmul := MeasureTheory.ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self
      (Lp.coeFn_smul c f)
    have hsmul_neg := measurePreserving_neg_Ioo.quasiMeasurePreserving.ae hsmul
    filter_upwards [hf, hsmul, hsmul_neg] with t hft h1 h2
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [h2, h1, hft]

private lemma isClosed_oddL2Submodule :
    IsClosed (oddL2Submodule : Set (Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)))) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu hlim
  have hmeas := MeasureTheory.tendstoInMeasure_of_tendsto_Lp hlim
  rcases hmeas.exists_seq_tendsto_ae with ⟨φ, _, hφ0⟩
  have hφ := MeasureTheory.ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self hφ0
  have hφ_neg : ∀ᵐ t ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi),
      Tendsto (fun k => u (φ k) (-t)) atTop (nhds (f (-t))) :=
    measurePreserving_neg_Ioo.quasiMeasurePreserving.ae hφ
  have hall : ∀ᵐ t ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi),
      ∀ k : ℕ, u (φ k) (-t) = -u (φ k) t :=
    ae_all_iff.mpr fun k => hu (φ k)
  filter_upwards [hφ, hφ_neg, hall] with t ht ht_neg hk
  have hneg : Tendsto (fun k => -u (φ k) t) atTop (nhds (-f t)) := ht.neg
  have hneg' : Tendsto (fun k => u (φ k) (-t)) atTop (nhds (-f t)) :=
    hneg.congr fun k => (hk k).symm
  exact tendsto_nhds_unique ht_neg hneg'

private lemma isClosed_evenL2Submodule :
    IsClosed (evenL2Submodule : Set (Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)))) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu hlim
  have hmeas := MeasureTheory.tendstoInMeasure_of_tendsto_Lp hlim
  rcases hmeas.exists_seq_tendsto_ae with ⟨φ, _, hφ0⟩
  have hφ := MeasureTheory.ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self hφ0
  have hφ_neg : ∀ᵐ t ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi),
      Tendsto (fun k => u (φ k) (-t)) atTop (nhds (f (-t))) :=
    measurePreserving_neg_Ioo.quasiMeasurePreserving.ae hφ
  have hall : ∀ᵐ t ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi),
      ∀ k : ℕ, u (φ k) (-t) = u (φ k) t :=
    ae_all_iff.mpr fun k => hu (φ k)
  filter_upwards [hφ, hφ_neg, hall] with t ht ht_neg hk
  have ht' : Tendsto (fun k => u (φ k) (-t)) atTop (nhds (f t)) :=
    ht.congr fun k => (hk k).symm
  exact tendsto_nhds_unique ht_neg ht'

private lemma intervalIntegral_eq_zero_of_odd {g : ℝ → ℝ}
    (hg : ∀ᵐ t ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi), g (-t) = -g t) :
    ∫ s in (-Real.pi)..Real.pi, g s = 0 := by
  have hneg : ∫ s in (-Real.pi)..Real.pi, g (-s) = ∫ s in (-Real.pi)..Real.pi, g s := by
    have h := intervalIntegral.integral_comp_neg g (a := -Real.pi) (b := Real.pi)
    simp only [neg_neg] at h
    exact h
  have hae : ∫ s in (-Real.pi)..Real.pi, g (-s) = ∫ s in (-Real.pi)..Real.pi, -g s := by
    have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae hg
  rw [hae, intervalIntegral.integral_neg] at hneg
  linarith

private lemma trigLp_zero_mem_even' : trigLp 0 ∈ evenL2Submodule := by
  have h0 := MeasureTheory.ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self
    (trigLp_coeFn 0)
  have h0_neg := measurePreserving_neg_Ioo.quasiMeasurePreserving.ae h0
  filter_upwards [h0, h0_neg] with t ht ht_neg
  change trigLp 0 (-t) = trigLp 0 t
  rw [ht_neg, ht, trigFun_zero, trigFun_zero]

private lemma trigLp_two_mul_sub_one_mem_even {m : ℕ} (hm : 1 ≤ m) :
    trigLp (2 * m - 1) ∈ evenL2Submodule := by
  have h0 := MeasureTheory.ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self
    (trigLp_coeFn (2 * m - 1))
  have h0_neg := measurePreserving_neg_Ioo.quasiMeasurePreserving.ae h0
  filter_upwards [h0, h0_neg] with t ht ht_neg
  change trigLp (2 * m - 1) (-t) = trigLp (2 * m - 1) t
  rw [ht_neg, ht, trigFun_two_mul_sub_one hm, trigFun_two_mul_sub_one hm, mul_neg, Real.cos_neg]

private lemma trigLp_two_mul_mem_odd {m : ℕ} (hm : 1 ≤ m) :
    trigLp (2 * m) ∈ oddL2Submodule := by
  have h0 := MeasureTheory.ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self
    (trigLp_coeFn (2 * m))
  have h0_neg := measurePreserving_neg_Ioo.quasiMeasurePreserving.ae h0
  filter_upwards [h0, h0_neg] with t ht ht_neg
  change trigLp (2 * m) (-t) = -trigLp (2 * m) t
  rw [ht_neg, ht, trigFun_two_mul hm, trigFun_two_mul hm, mul_neg, Real.sin_neg, neg_div]

private lemma mem_oddL2Submodule_coords {f : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))}
    (hf : f ∈ oddL2Submodule) :
    (∫ s in (-Real.pi)..Real.pi, f s = 0) ∧
      (∀ m : ℕ, 1 ≤ m → ∫ s in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * s) * f s = 0) := by
  refine ⟨intervalIntegral_eq_zero_of_odd hf, fun m _ => intervalIntegral_eq_zero_of_odd ?_⟩
  filter_upwards [hf] with t ht
  simp only [mul_neg, Real.cos_neg, ht]

private lemma mem_evenL2Submodule_coords {f : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))}
    (hf : f ∈ evenL2Submodule) :
    ∀ m : ℕ, 1 ≤ m → ∫ s in (-Real.pi)..Real.pi, Real.sin ((m : ℝ) * s) * f s = 0 := by
  intro m _
  refine intervalIntegral_eq_zero_of_odd ?_
  filter_upwards [hf] with t ht
  simp only [mul_neg, Real.sin_neg, ht, neg_mul]

/-- **Subsection 6.2 (`(I)`)**: Characterization of the odd subspace `O ⊆ L^2([-π, π])` by
vanishing cosine coefficients and its pure-sine Fourier expansion. -/
theorem mem_oddL2Submodule_iff (f : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :
    f ∈ oddL2Submodule ↔
      (∫ s in (-Real.pi)..Real.pi, f s = 0) ∧
        (∀ m : ℕ, 1 ≤ m → ∫ s in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * s) * f s = 0) := by
  refine ⟨mem_oddL2Submodule_coords, fun ⟨h0, hcos⟩ => ?_⟩
  have hlim : Tendsto (fun N : ℕ =>
      ∑ m ∈ Finset.Icc 1 N,
        ((1 / Real.sqrt Real.pi) *
          ∫ s in (-Real.pi)..Real.pi, Real.sin ((m : ℝ) * s) * f s) • trigLp (2 * m))
      atTop (nhds f) := by
    refine (tendsto_trig_partialSum f).congr fun N => ?_
    rw [h0, mul_zero, zero_smul, zero_add]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hcos m (Finset.mem_Icc.mp hm).1, mul_zero, zero_smul, zero_add]
  refine isClosed_oddL2Submodule.mem_of_tendsto hlim (Filter.Eventually.of_forall fun N => ?_)
  exact Submodule.sum_mem oddL2Submodule fun m hm =>
    Submodule.smul_mem oddL2Submodule _ (trigLp_two_mul_mem_odd (Finset.mem_Icc.mp hm).1)

/-- **Subsection 6.2 (`(I)` sine expansion)**: For `f ∈ O`, the partial sums of its sine series
converge to `f` in `L^2([-π, π])`. -/
theorem tendsto_trig_partialSum_of_mem_odd
    {f : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))} (hf : f ∈ oddL2Submodule) :
    Tendsto (fun N : ℕ =>
      ∑ m ∈ Finset.Icc 1 N,
        ((1 / Real.sqrt Real.pi) *
          ∫ s in (-Real.pi)..Real.pi, Real.sin ((m : ℝ) * s) * f s) • trigLp (2 * m))
      atTop (nhds f) := by
  rcases mem_oddL2Submodule_coords hf with ⟨h0, hcos⟩
  refine (tendsto_trig_partialSum f).congr fun N => ?_
  rw [h0, mul_zero, zero_smul, zero_add]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hcos m (Finset.mem_Icc.mp hm).1, mul_zero, zero_smul, zero_add]

/-- **Subsection 6.2 (`(II)`, repaired)**: Characterization of the even subspace `E ⊆ L^2([-π, π])`
by vanishing sine coefficients. -/
theorem mem_evenL2Submodule_iff (f : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :
    f ∈ evenL2Submodule ↔
      ∀ m : ℕ, 1 ≤ m → ∫ s in (-Real.pi)..Real.pi, Real.sin ((m : ℝ) * s) * f s = 0 := by
  refine ⟨mem_evenL2Submodule_coords, fun hsin => ?_⟩
  have hlim : Tendsto (fun N : ℕ =>
      ((1 / Real.sqrt (2 * Real.pi)) * ∫ s in (-Real.pi)..Real.pi, f s) • trigLp 0 +
        ∑ m ∈ Finset.Icc 1 N,
          ((1 / Real.sqrt Real.pi) *
            ∫ s in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * s) * f s) • trigLp (2 * m - 1))
      atTop (nhds f) := by
    refine (tendsto_trig_partialSum f).congr fun N => ?_
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hsin m (Finset.mem_Icc.mp hm).1, mul_zero, zero_smul, add_zero]
  refine isClosed_evenL2Submodule.mem_of_tendsto hlim (Filter.Eventually.of_forall fun N => ?_)
  refine Submodule.add_mem evenL2Submodule
    (Submodule.smul_mem evenL2Submodule _ trigLp_zero_mem_even') ?_
  exact Submodule.sum_mem evenL2Submodule fun m hm =>
    Submodule.smul_mem evenL2Submodule _ (trigLp_two_mul_sub_one_mem_even (Finset.mem_Icc.mp hm).1)

/-- **Subsection 6.2 (`(II)` cosine expansion, repaired)**: For `f ∈ E`, the partial sums of its
constant-plus-cosine series converge to `f` in `L^2([-π, π])`. -/
theorem tendsto_trig_partialSum_of_mem_even
    {f : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))} (hf : f ∈ evenL2Submodule) :
    Tendsto (fun N : ℕ =>
      ((1 / Real.sqrt (2 * Real.pi)) * ∫ s in (-Real.pi)..Real.pi, f s) • trigLp 0 +
        ∑ m ∈ Finset.Icc 1 N,
          ((1 / Real.sqrt Real.pi) *
            ∫ s in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * s) * f s) • trigLp (2 * m - 1))
      atTop (nhds f) := by
  have hsin := mem_evenL2Submodule_coords hf
  refine (tendsto_trig_partialSum f).congr fun N => ?_
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hsin m (Finset.mem_Icc.mp hm).1, mul_zero, zero_smul, add_zero]

/-! ### Lemma 6.1, Corollary 6.2, and Corollary 6.3 -/

/-- **Lemma 6.1(i)** (repaired basis parity): If `g ∈ K ∩ O` with `g ≠ 0`, then every even-function
basis index (`0` and `2*m - 1` for `m ≥ 1`) lies in `M_g = {n : ⟪g, trigLp n⟫ = 0}`, and for any
`f ∈ L^2([-π, π])`, `f ∈ P_K⁻¹(g) \ {g}` iff all cosine/constant coefficients of `f` are `≤ 0`,
sine coefficients for `2*m ∈ M_g` are `≤ 0`, sine coefficients for `2*m ∉ M_g` agree with `g`,
and `0 < ∑'_{n ∈ M_g} ⟪f, trigLp n⟫^2`. -/
theorem lemma_6_1_i {g : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))}
    (hgK : g ∈ trigPosCone) (hgO : g ∈ oddL2Submodule) (hg0 : g ≠ 0) :
    (0 ∈ {n : ℕ | ⟪g, trigLp n⟫_ℝ = 0} ∧
      ∀ m : ℕ, 1 ≤ m → 2 * m - 1 ∈ {n : ℕ | ⟪g, trigLp n⟫_ℝ = 0}) ∧
      ∀ f : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)),
        (f ∈ metricProj trigPosCone (basisPosCone_nonempty trigHilbertBasis)
            (isClosed_basisPosCone trigHilbertBasis)
            (convex_basisPosCone trigHilbertBasis) ⁻¹' {g} ∧ f ≠ g) ↔
          ((1 / Real.sqrt (2 * Real.pi)) * ∫ s in (-Real.pi)..Real.pi, f s ≤ 0) ∧
            (∀ m : ℕ, 1 ≤ m →
              (1 / Real.sqrt Real.pi) *
                ∫ s in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * s) * f s ≤ 0) ∧
            (∀ m : ℕ, 1 ≤ m → 2 * m ∈ {n : ℕ | ⟪g, trigLp n⟫_ℝ = 0} →
              (1 / Real.sqrt Real.pi) *
                ∫ s in (-Real.pi)..Real.pi, Real.sin ((m : ℝ) * s) * f s ≤ 0) ∧
            (∀ m : ℕ, 1 ≤ m → 2 * m ∉ {n : ℕ | ⟪g, trigLp n⟫_ℝ = 0} →
              (1 / Real.sqrt Real.pi) *
                  ∫ s in (-Real.pi)..Real.pi, Real.sin ((m : ℝ) * s) * f s =
                (1 / Real.sqrt Real.pi) *
                  ∫ s in (-Real.pi)..Real.pi, Real.sin ((m : ℝ) * s) * g s) ∧
            0 < ∑' n : {n : ℕ | ⟪g, trigLp n⟫_ℝ = 0}, ⟪f, trigLp n.1⟫_ℝ ^ 2 := by
  rcases mem_oddL2Submodule_coords hgO with ⟨hg_int, hg_cos⟩
  have hM0 : 0 ∈ {n : ℕ | ⟪g, trigLp n⟫_ℝ = 0} := by
    simp [inner_trigLp_zero, hg_int]
  have hMcos : ∀ m : ℕ, 1 ≤ m → 2 * m - 1 ∈ {n : ℕ | ⟪g, trigLp n⟫_ℝ = 0} := by
    intro m hm
    simp [inner_trigLp_two_mul_sub_one g hm, hg_cos m hm]
  have hgbnd : g ∈ basisPosConeBoundary trigHilbertBasis \ {0} :=
    ⟨mem_basisPosConeBoundary_iff.mpr ⟨hgK, 0, by simpa [trigHilbertBasis_apply] using hM0⟩, hg0⟩
  have htsum_eq : ∀ f : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)),
      (∑' i : {i : ℕ | ⟪g, trigHilbertBasis i⟫_ℝ = 0}, ⟪f, trigHilbertBasis i.1⟫_ℝ ^ 2) =
        ∑' n : {n : ℕ | ⟪g, trigLp n⟫_ℝ = 0}, ⟪f, trigLp n.1⟫_ℝ ^ 2 := by
    intro f
    let e : {i : ℕ | ⟪g, trigHilbertBasis i⟫_ℝ = 0} ≃ {n : ℕ | ⟪g, trigLp n⟫_ℝ = 0} :=
      Equiv.subtypeEquivRight fun n => by simp [trigHilbertBasis_apply]
    simpa [e, trigHilbertBasis_apply] using
      e.tsum_eq (fun n : {n : ℕ | ⟪g, trigLp n⟫_ℝ = 0} => ⟪f, trigLp n.1⟫_ℝ ^ 2)
  refine ⟨⟨hM0, hMcos⟩, fun f => ?_⟩
  rw [mem_metricProj_basisPosCone_preimage_iff trigHilbertBasis
    (basisPosCone_nonempty trigHilbertBasis)
    (isClosed_basisPosCone trigHilbertBasis)
    (convex_basisPosCone trigHilbertBasis) hgbnd f, htsum_eq f]
  simp only [trigHilbertBasis_apply]
  constructor
  · rintro ⟨hM, hnotM, hpos⟩
    refine ⟨?_, ?_, ?_, ?_, hpos⟩
    · simpa [inner_trigLp_zero] using hM 0 hM0
    · intro m hm
      simpa [inner_trigLp_two_mul_sub_one f hm] using hM (2 * m - 1) (hMcos m hm)
    · intro m hm hmem
      simpa [inner_trigLp_two_mul f hm] using hM (2 * m) hmem
    · intro m hm hnmem
      simpa [inner_trigLp_two_mul f hm, inner_trigLp_two_mul g hm] using hnotM (2 * m) hnmem
  · rintro ⟨hf0, hfcos, hfsin_le, hfsin_eq, hpos⟩
    refine ⟨fun n hn => ?_, fun n hn => ?_, hpos⟩
    · rcases n with _ | k
      · simpa [inner_trigLp_zero] using hf0
      · rcases Nat.even_or_odd (k + 1) with ⟨m, hm_eq⟩ | ⟨m, hm_eq⟩
        · have hm : 1 ≤ m := by omega
          have hk_eq : k + 1 = 2 * m := by omega
          rw [hk_eq, inner_trigLp_two_mul f hm]
          exact hfsin_le m hm (hk_eq ▸ hn)
        · have hm : 1 ≤ m + 1 := by omega
          have hk_eq : k + 1 = 2 * (m + 1) - 1 := by omega
          rw [hk_eq, inner_trigLp_two_mul_sub_one f hm]
          exact hfcos (m + 1) hm
    · rcases n with _ | k
      · exact False.elim (hn hM0)
      · rcases Nat.even_or_odd (k + 1) with ⟨m, hm_eq⟩ | ⟨m, hm_eq⟩
        · have hm : 1 ≤ m := by omega
          have hk_eq : k + 1 = 2 * m := by omega
          rw [hk_eq, inner_trigLp_two_mul f hm, inner_trigLp_two_mul g hm]
          exact hfsin_eq m hm (hk_eq ▸ hn)
        · have hm : 1 ≤ m + 1 := by omega
          have hk_eq : k + 1 = 2 * (m + 1) - 1 := by omega
          exact False.elim (hn (hk_eq ▸ hMcos (m + 1) hm))

/-- **Lemma 6.1(ii)** (repaired basis parity): If `g ∈ K ∩ E` with `g ≠ 0`, then every odd-function
basis index (`2*m` for `m ≥ 1`) lies in `M_g = {n : ⟪g, trigLp n⟫ = 0}`, and `f ∈ P_K⁻¹(g) \ {g}`
is characterized by the sine, cosine, and constant Fourier coefficients of `f` together with
`0 < ∑'_{n ∈ M_g} ⟪f, trigLp n⟫^2`. -/
theorem lemma_6_1_ii {g : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))}
    (hgK : g ∈ trigPosCone) (hgE : g ∈ evenL2Submodule) (hg0 : g ≠ 0) :
    (∀ m : ℕ, 1 ≤ m → 2 * m ∈ {n : ℕ | ⟪g, trigLp n⟫_ℝ = 0}) ∧
      ∀ f : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)),
        (f ∈ metricProj trigPosCone (basisPosCone_nonempty trigHilbertBasis)
            (isClosed_basisPosCone trigHilbertBasis)
            (convex_basisPosCone trigHilbertBasis) ⁻¹' {g} ∧ f ≠ g) ↔
          (∀ m : ℕ, 1 ≤ m →
            (1 / Real.sqrt Real.pi) *
              ∫ s in (-Real.pi)..Real.pi, Real.sin ((m : ℝ) * s) * f s ≤ 0) ∧
          (∀ m : ℕ, 1 ≤ m → 2 * m - 1 ∈ {n : ℕ | ⟪g, trigLp n⟫_ℝ = 0} →
            (1 / Real.sqrt Real.pi) *
              ∫ s in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * s) * f s ≤ 0) ∧
          (∀ m : ℕ, 1 ≤ m → 2 * m - 1 ∉ {n : ℕ | ⟪g, trigLp n⟫_ℝ = 0} →
            (1 / Real.sqrt Real.pi) *
                ∫ s in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * s) * f s =
              (1 / Real.sqrt Real.pi) *
                ∫ s in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * s) * g s) ∧
          ((1 / (2 * Real.pi)) * ∫ s in (-Real.pi)..Real.pi, g s = 0 →
            (1 / Real.sqrt (2 * Real.pi)) * ∫ s in (-Real.pi)..Real.pi, f s ≤ 0) ∧
          (0 < (1 / (2 * Real.pi)) * ∫ s in (-Real.pi)..Real.pi, g s →
            (1 / Real.sqrt (2 * Real.pi)) * ∫ s in (-Real.pi)..Real.pi, f s =
              (1 / Real.sqrt (2 * Real.pi)) * ∫ s in (-Real.pi)..Real.pi, g s) ∧
          0 < ∑' n : {n : ℕ | ⟪g, trigLp n⟫_ℝ = 0}, ⟪f, trigLp n.1⟫_ℝ ^ 2 := by
  have hg_sin := mem_evenL2Submodule_coords hgE
  have hMsin : ∀ m : ℕ, 1 ≤ m → 2 * m ∈ {n : ℕ | ⟪g, trigLp n⟫_ℝ = 0} := by
    intro m hm
    simp [inner_trigLp_two_mul g hm, hg_sin m hm]
  have hgbnd : g ∈ basisPosConeBoundary trigHilbertBasis \ {0} :=
    ⟨mem_basisPosConeBoundary_iff.mpr
      ⟨hgK, 2, by simpa [trigHilbertBasis_apply] using hMsin 1 le_rfl⟩, hg0⟩
  have h0_equiv :
      ⟪g, trigLp 0⟫_ℝ = 0 ↔ (1 / (2 * Real.pi)) * ∫ s in (-Real.pi)..Real.pi, g s = 0 := by
    rw [inner_trigLp_zero g]
    have h1 : (0 : ℝ) < 1 / Real.sqrt (2 * Real.pi) := by positivity
    have h2 : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
    constructor <;> intro h
    · have := (mul_eq_zero.mp h).resolve_left (ne_of_gt h1)
      simp [this]
    · have := (mul_eq_zero.mp h).resolve_left (ne_of_gt h2)
      simp [this]
  have h0_pos_equiv :
      ⟪g, trigLp 0⟫_ℝ ≠ 0 ↔ 0 < (1 / (2 * Real.pi)) * ∫ s in (-Real.pi)..Real.pi, g s := by
    have hge : 0 ≤ ⟪g, trigLp 0⟫_ℝ := by
      simpa [trigHilbertBasis_apply] using mem_basisPosCone_iff.mp hgK 0
    have hne_iff : ⟪g, trigLp 0⟫_ℝ ≠ 0 ↔ 0 < ⟪g, trigLp 0⟫_ℝ :=
      ⟨fun hne => lt_of_le_of_ne hge hne.symm, ne_of_gt⟩
    rw [hne_iff, inner_trigLp_zero g]
    have h1 : (0 : ℝ) < 1 / Real.sqrt (2 * Real.pi) := by positivity
    have h2 : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
    constructor <;> intro h
    · exact mul_pos h2 (pos_of_mul_pos_right h (le_of_lt h1))
    · exact mul_pos h1 (pos_of_mul_pos_right h (le_of_lt h2))
  have htsum_eq : ∀ f : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)),
      (∑' i : {i : ℕ | ⟪g, trigHilbertBasis i⟫_ℝ = 0}, ⟪f, trigHilbertBasis i.1⟫_ℝ ^ 2) =
        ∑' n : {n : ℕ | ⟪g, trigLp n⟫_ℝ = 0}, ⟪f, trigLp n.1⟫_ℝ ^ 2 := by
    intro f
    let e : {i : ℕ | ⟪g, trigHilbertBasis i⟫_ℝ = 0} ≃ {n : ℕ | ⟪g, trigLp n⟫_ℝ = 0} :=
      Equiv.subtypeEquivRight fun n => by simp [trigHilbertBasis_apply]
    simpa [e, trigHilbertBasis_apply] using
      e.tsum_eq (fun n : {n : ℕ | ⟪g, trigLp n⟫_ℝ = 0} => ⟪f, trigLp n.1⟫_ℝ ^ 2)
  refine ⟨hMsin, fun f => ?_⟩
  rw [mem_metricProj_basisPosCone_preimage_iff trigHilbertBasis
    (basisPosCone_nonempty trigHilbertBasis)
    (isClosed_basisPosCone trigHilbertBasis)
    (convex_basisPosCone trigHilbertBasis) hgbnd f, htsum_eq f]
  simp only [trigHilbertBasis_apply]
  constructor
  · rintro ⟨hM, hnotM, hpos⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, hpos⟩
    · intro m hm
      simpa [inner_trigLp_two_mul f hm] using hM (2 * m) (hMsin m hm)
    · intro m hm hmem
      simpa [inner_trigLp_two_mul_sub_one f hm] using hM (2 * m - 1) hmem
    · intro m hm hnmem
      simpa [inner_trigLp_two_mul_sub_one f hm, inner_trigLp_two_mul_sub_one g hm] using
        hnotM (2 * m - 1) hnmem
    · intro hz
      simpa [inner_trigLp_zero] using hM 0 (h0_equiv.mpr hz)
    · intro hp
      simpa [inner_trigLp_zero] using hnotM 0 (h0_pos_equiv.mpr hp)
  · rintro ⟨hfsin, hfcos_le, hfcos_eq, hf0_le, hf0_eq, hpos⟩
    refine ⟨fun n hn => ?_, fun n hn => ?_, hpos⟩
    · rcases n with _ | k
      · simpa [inner_trigLp_zero] using hf0_le (h0_equiv.mp hn)
      · rcases Nat.even_or_odd (k + 1) with ⟨m, hm_eq⟩ | ⟨m, hm_eq⟩
        · have hm : 1 ≤ m := by omega
          have hk_eq : k + 1 = 2 * m := by omega
          rw [hk_eq, inner_trigLp_two_mul f hm]
          exact hfsin m hm
        · have hm : 1 ≤ m + 1 := by omega
          have hk_eq : k + 1 = 2 * (m + 1) - 1 := by omega
          rw [hk_eq, inner_trigLp_two_mul_sub_one f hm]
          exact hfcos_le (m + 1) hm (hk_eq ▸ hn)
    · rcases n with _ | k
      · simpa [inner_trigLp_zero] using hf0_eq (h0_pos_equiv.mp hn)
      · rcases Nat.even_or_odd (k + 1) with ⟨m, hm_eq⟩ | ⟨m, hm_eq⟩
        · have hm : 1 ≤ m := by omega
          have hk_eq : k + 1 = 2 * m := by omega
          exact False.elim (hn (hk_eq ▸ hMsin m hm))
        · have hm : 1 ≤ m + 1 := by omega
          have hk_eq : k + 1 = 2 * (m + 1) - 1 := by omega
          rw [hk_eq, inner_trigLp_two_mul_sub_one f hm, inner_trigLp_two_mul_sub_one g hm]
          exact hfcos_eq (m + 1) hm (hk_eq ▸ hn)

/-- **Corollary 6.2(i)**: For `f ∈ L^2([-π, π]) \ (K ∪ K^{⋈})`, `P_K(f) ∈ ∂K \ {0}`. -/
theorem corollary_6_2_i {f : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))}
    (hf : f ∈ (trigPosCone ∪ trigDualCone)ᶜ) :
    metricProj trigPosCone (basisPosCone_nonempty trigHilbertBasis)
      (isClosed_basisPosCone trigHilbertBasis)
      (convex_basisPosCone trigHilbertBasis) f ∈ trigPosConeBoundary \ {0} :=
  metricProj_basisPosCone_mem_boundary trigHilbertBasis
    (basisPosCone_nonempty trigHilbertBasis)
    (isClosed_basisPosCone trigHilbertBasis)
    (convex_basisPosCone trigHilbertBasis) hf

/-- **Corollary 6.2(ii)(a)–(b)**: For `f ∈ L^2([-π, π]) \ (K ∪ K^{⋈})`, the `n`-th trigonometric
Fourier coefficient of `P_K(f)` is `max 0 ⟪f, trigLp n⟫`. -/
theorem corollary_6_2_ii {f : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))}
    (hf : f ∈ (trigPosCone ∪ trigDualCone)ᶜ) (n : ℕ) :
    ⟪metricProj trigPosCone (basisPosCone_nonempty trigHilbertBasis)
      (isClosed_basisPosCone trigHilbertBasis)
      (convex_basisPosCone trigHilbertBasis) f, trigLp n⟫_ℝ = max 0 ⟪f, trigLp n⟫_ℝ := by
  have h := inner_metricProj_basisPosCone_eq_max trigHilbertBasis
    (basisPosCone_nonempty trigHilbertBasis)
    (isClosed_basisPosCone trigHilbertBasis)
    (convex_basisPosCone trigHilbertBasis) hf n
  simpa [trigHilbertBasis_apply] using h

/-- **Corollary 6.2(iii)** (repaired positive-part truncation): If `f ∈ O \ (K ∪ K^{⋈})`, then
`g = P_K(f)` is also odd and equals the `L^2` limit of the truncated sine partial sums with
positive-part coefficients `max 0 ((1 / √π) ∫_{-π}^π sin(ms) f(s) ds)`. -/
theorem corollary_6_2_iii {f : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))}
    (hf : f ∈ (trigPosCone ∪ trigDualCone)ᶜ) (hfO : f ∈ oddL2Submodule) :
    let g := metricProj trigPosCone (basisPosCone_nonempty trigHilbertBasis)
      (isClosed_basisPosCone trigHilbertBasis)
      (convex_basisPosCone trigHilbertBasis) f
    g ∈ oddL2Submodule ∧
      Tendsto (fun N : ℕ =>
        ∑ m ∈ Finset.Icc 1 N,
          (max 0 ((1 / Real.sqrt Real.pi) *
            ∫ s in (-Real.pi)..Real.pi, Real.sin ((m : ℝ) * s) * f s)) • trigLp (2 * m))
        atTop (nhds g) := by
  intro g
  rcases mem_oddL2Submodule_coords hfO with ⟨h0, hcos⟩
  have hg0 : ∫ s in (-Real.pi)..Real.pi, g s = 0 := by
    have hc := corollary_6_2_ii hf 0
    rw [inner_trigLp_zero g, inner_trigLp_zero f, h0, mul_zero, max_self] at hc
    exact (mul_eq_zero.mp hc).resolve_left (by positivity)
  have hgcos : ∀ m : ℕ, 1 ≤ m → ∫ s in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * s) * g s = 0 := by
    intro m hm
    have hc := corollary_6_2_ii hf (2 * m - 1)
    rw [inner_trigLp_two_mul_sub_one g hm, inner_trigLp_two_mul_sub_one f hm, hcos m hm,
      mul_zero, max_self] at hc
    exact (mul_eq_zero.mp hc).resolve_left (by positivity)
  have hgO : g ∈ oddL2Submodule := (mem_oddL2Submodule_iff g).mpr ⟨hg0, hgcos⟩
  refine ⟨hgO, ?_⟩
  refine (tendsto_trig_partialSum_of_mem_odd hgO).congr fun N => ?_
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hc := corollary_6_2_ii hf (2 * m)
  rw [inner_trigLp_two_mul g hm1, inner_trigLp_two_mul f hm1] at hc
  rw [hc]

/-- **Corollary 6.2(iv)** (repaired positive-part truncation): If `f ∈ E \ (K ∪ K^{⋈})`, then
`g = P_K(f)` is also even and equals the `L^2` limit of the truncated constant-plus-cosine partial
sums with positive-part coefficients. -/
theorem corollary_6_2_iv {f : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))}
    (hf : f ∈ (trigPosCone ∪ trigDualCone)ᶜ) (hfE : f ∈ evenL2Submodule) :
    let g := metricProj trigPosCone (basisPosCone_nonempty trigHilbertBasis)
      (isClosed_basisPosCone trigHilbertBasis)
      (convex_basisPosCone trigHilbertBasis) f
    g ∈ evenL2Submodule ∧
      Tendsto (fun N : ℕ =>
        (max 0 ((1 / Real.sqrt (2 * Real.pi)) * ∫ s in (-Real.pi)..Real.pi, f s)) • trigLp 0 +
          ∑ m ∈ Finset.Icc 1 N,
            (max 0 ((1 / Real.sqrt Real.pi) *
              ∫ s in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * s) * f s)) • trigLp (2 * m - 1))
        atTop (nhds g) := by
  intro g
  have hsin := mem_evenL2Submodule_coords hfE
  have hgsin : ∀ m : ℕ, 1 ≤ m → ∫ s in (-Real.pi)..Real.pi, Real.sin ((m : ℝ) * s) * g s = 0 := by
    intro m hm
    have hc := corollary_6_2_ii hf (2 * m)
    rw [inner_trigLp_two_mul g hm, inner_trigLp_two_mul f hm, hsin m hm,
      mul_zero, max_self] at hc
    exact (mul_eq_zero.mp hc).resolve_left (by positivity)
  have hgE : g ∈ evenL2Submodule := (mem_evenL2Submodule_iff g).mpr hgsin
  refine ⟨hgE, ?_⟩
  refine (tendsto_trig_partialSum_of_mem_even hgE).congr fun N => ?_
  have hc0 := corollary_6_2_ii hf 0
  rw [inner_trigLp_zero g, inner_trigLp_zero f] at hc0
  rw [hc0]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hc := corollary_6_2_ii hf (2 * m - 1)
  rw [inner_trigLp_two_mul_sub_one g hm1, inner_trigLp_two_mul_sub_one f hm1] at hc
  rw [hc]

/-- **Corollary 6.3(i)**: For `f ∈ K` and `h ∈ K` (`h ≠ 0`), `P'_K(f, h) = h`. -/
theorem corollary_6_3_i {f h : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))}
    (hf : f ∈ trigPosCone) (hh : h ∈ trigPosCone) (_hh0 : h ≠ 0) :
    HasGateauxDirDerivAt
      (metricProj trigPosCone (basisPosCone_nonempty trigHilbertBasis)
        (isClosed_basisPosCone trigHilbertBasis)
        (convex_basisPosCone trigHilbertBasis))
      f h h :=
  hasGateauxDirDerivAt_metricProj_basisPosCone_of_mem trigHilbertBasis
    (basisPosCone_nonempty trigHilbertBasis)
    (isClosed_basisPosCone trigHilbertBasis)
    (convex_basisPosCone trigHilbertBasis) hf hh

/-- **Corollary 6.3(ii)**: For `f ∈ K^{⋈}` and `h ∈ K^{⋈}` (`h ≠ 0`), `P'_K(f, h) = 0`. -/
theorem corollary_6_3_ii {f h : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))}
    (hf : f ∈ trigDualCone) (hh : h ∈ trigDualCone) (_hh0 : h ≠ 0) :
    HasGateauxDirDerivAt
      (metricProj trigPosCone (basisPosCone_nonempty trigHilbertBasis)
        (isClosed_basisPosCone trigHilbertBasis)
        (convex_basisPosCone trigHilbertBasis))
      f h 0 :=
  hasGateauxDirDerivAt_metricProj_basisPosCone_of_mem_dual trigHilbertBasis
    (basisPosCone_nonempty trigHilbertBasis)
    (isClosed_basisPosCone trigHilbertBasis)
    (convex_basisPosCone trigHilbertBasis) hf hh

/-- **Corollary 6.3(iii)** (derivative formula): For `f ∈ K^+` and any `h`, `P'_K(f)(h) = h`. -/
theorem corollary_6_3_iii {f h : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))}
    (hf : f ∈ trigPosConeInt) :
    HasGateauxDirDerivAt
      (metricProj trigPosCone (basisPosCone_nonempty trigHilbertBasis)
        (isClosed_basisPosCone trigHilbertBasis)
        (convex_basisPosCone trigHilbertBasis))
      f h h :=
  hasGateauxDirDerivAt_metricProj_basisPosCone_of_mem_int trigHilbertBasis
    (basisPosCone_nonempty trigHilbertBasis)
    (isClosed_basisPosCone trigHilbertBasis)
    (convex_basisPosCone trigHilbertBasis) hf

/-- **Corollary 6.3(iii)**: `P_K` is Gateaux directionally differentiable on `K^+`. -/
theorem corollary_6_3_diffOn :
    IsGateauxDirDifferentiableOn
      (metricProj trigPosCone (basisPosCone_nonempty trigHilbertBasis)
        (isClosed_basisPosCone trigHilbertBasis)
        (convex_basisPosCone trigHilbertBasis))
      trigPosConeInt :=
  isGateauxDirDifferentiableOn_metricProj_basisPosConeInt trigHilbertBasis
    (basisPosCone_nonempty trigHilbertBasis)
    (isClosed_basisPosCone trigHilbertBasis)
    (convex_basisPosCone trigHilbertBasis)

end TrigonometricBasis

end Papers.arxiv_2310_16254
