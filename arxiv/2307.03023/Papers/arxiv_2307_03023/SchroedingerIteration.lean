module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Nenna, Paul Pegon, "Convergence rate
   of entropy-regularized multi-marginal optimal transport costs", arXiv:2307.03023v3,
   https://arxiv.org/abs/2307.03023, DOI: https://doi.org/10.4153/s0008414x24000257. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03023.BorelSchroedinger

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Sinkhorn Softmin Iteration and Compact Schrödinger Potential Existence

This module establishes the existence of continuous Schrödinger potentials on compact metric
marginal spaces via cyclic Sinkhorn softmin coordinate ascent on `∏ i, (Y i →ᵇ ℝ)`:

* `Papers.«arxiv-2307.03023».softminFun`: the softmin / Schrödinger update map at coordinate `i`.
* `Papers.«arxiv-2307.03023».exists_schroedingerPotential_compact`: produces bounded continuous
  potentials `φ : ∀ i, Y i →ᵇ ℝ` solving the Schrödinger system everywhere and satisfying
  `IsSchroedingerPotential cY ε ν (fun i y ↦ φ i y)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BigOperators BoundedContinuousFunction

namespace Papers.arxiv_2307_03023

section SinkhornIteration

private def spliceMeasEquiv {m : ℕ} (Y : Fin m → Type*) [∀ i, MeasurableSpace (Y i)]
    (i : Fin m) :
    Y i × (∀ j : {j : Fin m // j ≠ i}, Y j.1) ≃ᵐ ∀ j : Fin m, Y j :=
  let _ : Unique (Subtype (· = i)) :=
    { default := ⟨i, rfl⟩
      uniq := fun ⟨_, hk⟩ ↦ Subtype.ext hk }
  ((MeasurableEquiv.piUnique (fun x : Subtype (· = i) ↦ Y x.1)).symm.prodCongr
    (MeasurableEquiv.refl _)).trans
    (MeasurableEquiv.piEquivPiSubtypeProd Y (fun j ↦ j = i)).symm

private theorem spliceCoord_self {m : ℕ} {Y : Fin m → Type*} (i : Fin m) (x_i : Y i)
    (y_minus : ∀ j : {j : Fin m // j ≠ i}, Y j.1) :
    spliceCoord i x_i y_minus i = x_i :=
  dite_eq_left (rfl : i = i)

private theorem spliceCoord_of_ne {m : ℕ} {Y : Fin m → Type*} {i j : Fin m} (hji : j ≠ i)
    (x_i : Y i) (y_minus : ∀ k : {k : Fin m // k ≠ i}, Y k.1) :
    spliceCoord i x_i y_minus j = y_minus ⟨j, hji⟩ :=
  dite_eq_right hji

private theorem spliceMeasEquiv_apply {m : ℕ} {Y : Fin m → Type*} [∀ i, MeasurableSpace (Y i)]
    (i : Fin m) (x_i : Y i) (y_minus : ∀ j : {j : Fin m // j ≠ i}, Y j.1) :
    spliceMeasEquiv Y i (x_i, y_minus) = spliceCoord i x_i y_minus := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp [spliceMeasEquiv, spliceCoord_self, MeasurableEquiv.prodCongr,
      MeasurableEquiv.piEquivPiSubtypeProd, MeasurableEquiv.piUnique, uniqueElim]
  · simp [spliceMeasEquiv, spliceCoord_of_ne hji, MeasurableEquiv.prodCongr,
      MeasurableEquiv.piEquivPiSubtypeProd, hji]

private theorem measurePreserving_spliceMeasEquiv {m : ℕ} {Y : Fin m → Type*}
    [∀ i, MeasurableSpace (Y i)] (ν : ∀ i, Measure (Y i))
    [∀ i, IsProbabilityMeasure (ν i)] (i : Fin m) :
    MeasurePreserving (spliceMeasEquiv Y i)
      ((ν i).prod (Measure.pi fun j : {j : Fin m // j ≠ i} ↦ ν j.1))
      (Measure.pi ν) := by
  let _ : Unique (Subtype (· = i)) :=
    { default := ⟨i, rfl⟩
      uniq := fun ⟨_, hk⟩ ↦ Subtype.ext hk }
  have hmp1 := measurePreserving_piEquivPiSubtypeProd ν (fun j ↦ j = i)
  have hmp2 := measurePreserving_piUnique (fun x : Subtype (· = i) ↦ ν x.1)
  have hpi_eq : @Measure.pi (Subtype (· = i)) (fun x ↦ Y x.1)
      (Fintype.subtypeEq i) _ (fun x ↦ ν x.1) =
      @Measure.pi (Subtype (· = i)) (fun x ↦ Y x.1)
      (Subtype.fintype _) _ (fun x ↦ ν x.1) := by
    congr 1; exact Subsingleton.elim _ _
  rw [hpi_eq] at hmp2
  exact hmp1.symm.comp (hmp2.symm.prod
    (MeasurePreserving.id (Measure.pi fun j : {j : Fin m // j ≠ i} ↦ ν j.1)))

private theorem sum_splice {m : ℕ} {Y : Fin m → Type*} (φ : ∀ i, Y i → ℝ)
    (i : Fin m) (x_i : Y i) (y_minus : ∀ j : {j : Fin m // j ≠ i}, Y j.1) :
    ∑ j : Fin m, φ j (spliceCoord i x_i y_minus j) =
      φ i x_i + ∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), spliceCoord_self]
  congr 1
  rw [Finset.sum_subtype (Finset.univ.erase i) (p := fun j ↦ j ≠ i) (fun _ ↦ by simp)
    (fun j ↦ φ j (spliceCoord i x_i y_minus j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [spliceCoord_of_ne j.2]

private theorem integral_spliceCoord {m : ℕ} {Y : Fin m → Type*} [∀ i, MeasurableSpace (Y i)]
    (ν : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (ν i)] (i : Fin m)
    {f : (∀ j, Y j) → ℝ} (hf : Integrable f (Measure.pi ν)) :
    ∫ y, f y ∂Measure.pi ν =
      ∫ x_i, ∫ y_minus, f (spliceCoord i x_i y_minus)
        ∂Measure.pi (fun j : {j : Fin m // j ≠ i} ↦ ν j.1) ∂ν i := by
  have hmp := measurePreserving_spliceMeasEquiv ν i
  have hf' : Integrable (fun q : Y i × (∀ j : {j : Fin m // j ≠ i}, Y j.1) ↦
      f (spliceMeasEquiv Y i q))
      ((ν i).prod (Measure.pi fun j : {j : Fin m // j ≠ i} ↦ ν j.1)) :=
    (hmp.integrable_comp_emb (spliceMeasEquiv Y i).measurableEmbedding).2 hf
  rw [← hmp.integral_comp' (g := f), MeasureTheory.integral_prod _ hf']
  simp_rw [spliceMeasEquiv_apply]

/-- The softmin / Schrödinger update map at coordinate `i`:
`x_i ↦ -ε * Real.log (∫ y_{-i}, Real.exp ((∑_{j ≠ i} φ j y_j - cY(x_i, y_{-i})) / ε) d⊗ ν)`. -/
@[expose] def softminFun {m : ℕ} {Y : Fin m → Type*} [∀ i, MeasurableSpace (Y i)]
    [∀ i, TopologicalSpace (Y i)]
    (cY : (∀ i, Y i) → ℝ) (ε : ℝ) (ν : ∀ i, Measure (Y i))
    (φ : ∀ i, Y i →ᵇ ℝ) (i : Fin m) (x_i : Y i) : ℝ :=
  -ε * Real.log (∫ y_minus : ∀ j : {j : Fin m // j ≠ i}, Y j.1,
    Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
      cY (spliceCoord i x_i y_minus)) / ε)
    ∂Measure.pi (fun j : {j : Fin m // j ≠ i} ↦ ν j.1))

/-- Definitional unfolding of `softminFun`. -/
theorem softminFun_def {m : ℕ} {Y : Fin m → Type*} [∀ i, MeasurableSpace (Y i)]
    [∀ i, TopologicalSpace (Y i)]
    (cY : (∀ i, Y i) → ℝ) (ε : ℝ) (ν : ∀ i, Measure (Y i))
    (φ : ∀ i, Y i →ᵇ ℝ) (i : Fin m) (x_i : Y i) :
    softminFun cY ε ν φ i x_i =
      -ε * Real.log (∫ y_minus : ∀ j : {j : Fin m // j ≠ i}, Y j.1,
        Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
          cY (spliceCoord i x_i y_minus)) / ε)
        ∂Measure.pi (fun j : {j : Fin m // j ≠ i} ↦ ν j.1)) :=
  rfl

private theorem softminFun_congr_ae {m : ℕ} {Y : Fin m → Type*} [∀ i, MeasurableSpace (Y i)]
    [∀ i, TopologicalSpace (Y i)]
    (cY : (∀ i, Y i) → ℝ) (ε : ℝ) (ν : ∀ i, Measure (Y i))
    [∀ i, IsProbabilityMeasure (ν i)]
    {φ₁ φ₂ : ∀ i, Y i →ᵇ ℝ} (hφ : ∀ j, (φ₁ j : Y j → ℝ) =ᵐ[ν j] (φ₂ j : Y j → ℝ))
    (i : Fin m) (x_i : Y i) :
    softminFun cY ε ν φ₁ i x_i = softminFun cY ε ν φ₂ i x_i := by
  let νm : Measure (∀ j : {j : Fin m // j ≠ i}, Y j.1) := Measure.pi fun j ↦ ν j.1
  have hae : ∀ᵐ y_minus ∂νm, ∀ j : {j : Fin m // j ≠ i},
      φ₁ j.1 (y_minus j) = φ₂ j.1 (y_minus j) := by
    rw [ae_all_iff]
    intro j
    have hqm : QuasiMeasurePreserving (Function.eval j :
        (∀ k : {k : Fin m // k ≠ i}, Y k.1) → Y j.1) νm (ν j.1) :=
      ⟨(measurable_pi_apply j).aemeasurable, by
        rw [(TauCeti.Measure.isMultiCoupling_pi fun k : {k : Fin m // k ≠ i} ↦ ν k.1).marginal_eq
          j]⟩
    exact hqm.ae_eq_comp (hφ j.1)
  simp only [softminFun]
  congr 2
  refine integral_congr_ae (hae.mono fun y_minus hy ↦ ?_)
  have hsum : ∑ j : {j : Fin m // j ≠ i}, φ₁ j.1 (y_minus j) =
      ∑ j : {j : Fin m // j ≠ i}, φ₂ j.1 (y_minus j) :=
    Finset.sum_congr rfl fun j _ ↦ hy j
  simp_rw [hsum]

private theorem integrable_softmin_slice {m : ℕ} {Y : Fin m → Type*}
    [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {cY : (∀ i, Y i) → ℝ} (hcY : Continuous cY) (ε : ℝ)
    (ν : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (ν i)]
    (φ : ∀ i, Y i →ᵇ ℝ) (i : Fin m) (x_i : Y i) :
    Integrable (fun y_minus : ∀ j : {j : Fin m // j ≠ i}, Y j.1 ↦
      Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
        cY (spliceCoord i x_i y_minus)) / ε))
      (Measure.pi fun j : {j : Fin m // j ≠ i} ↦ ν j.1) := by
  have : ∀ i, SecondCountableTopology (Y i) := fun i ↦ inferInstance
  have hcont_sp : Continuous (fun y_minus : ∀ j : {j : Fin m // j ≠ i}, Y j.1 ↦
      spliceCoord i x_i y_minus) := continuous_pi fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa [spliceCoord_self] using continuous_const
    · simpa [spliceCoord_of_ne hji] using continuous_apply (⟨j, hji⟩ : {k : Fin m // k ≠ i})
  have hcont : Continuous (fun y_minus : ∀ j : {j : Fin m // j ≠ i}, Y j.1 ↦
      Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
        cY (spliceCoord i x_i y_minus)) / ε)) :=
    Real.continuous_exp.comp
      (((continuous_finsetSum Finset.univ fun j _ ↦
        (φ j.1).continuous.comp (continuous_apply j)).sub (hcY.comp hcont_sp)).div_const ε)
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem softminFun_sub_le_of_cost_diff {m : ℕ} {Y : Fin m → Type*}
    [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {cY : (∀ i, Y i) → ℝ} (hcY : Continuous cY) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (ν i)]
    (φ : ∀ i, Y i →ᵇ ℝ) (i : Fin m) {x x' : Y i} {δ : ℝ}
    (hδ : ∀ y_minus : ∀ j : {j : Fin m // j ≠ i}, Y j.1,
      |cY (spliceCoord i x y_minus) - cY (spliceCoord i x' y_minus)| ≤ δ) :
    |softminFun cY ε ν φ i x - softminFun cY ε ν φ i x'| ≤ δ := by
  let νm : Measure (∀ j : {j : Fin m // j ≠ i}, Y j.1) := Measure.pi fun j ↦ ν j.1
  let I : Y i → ℝ := fun z ↦ ∫ y_minus,
    Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
      cY (spliceCoord i z y_minus)) / ε) ∂νm
  have hI_int : ∀ z, Integrable (fun y_minus ↦
      Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
        cY (spliceCoord i z y_minus)) / ε)) νm :=
    integrable_softmin_slice hcY ε ν φ i
  have hI_pos : ∀ z, 0 < I z := fun z ↦ integral_exp_pos (hI_int z)
  have hbound : ∀ u v : Y i, (∀ y_minus,
      |cY (spliceCoord i u y_minus) - cY (spliceCoord i v y_minus)| ≤ δ) →
      I v ≤ Real.exp (δ / ε) * I u := fun u v huv ↦ by
    rw [← integral_const_mul]
    refine integral_mono (hI_int v) ((hI_int u).const_mul _) fun y_minus ↦ ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := abs_le.1 (huv y_minus)
    have hnum : (∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) - cY (spliceCoord i v y_minus)) -
        (δ + (∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
          cY (spliceCoord i u y_minus))) ≤ 0 := by linarith
    have hdiv := div_nonpos_of_nonpos_of_nonneg hnum hε.le
    linarith [show (∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
          cY (spliceCoord i v y_minus)) / ε -
        (δ / ε + (∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
          cY (spliceCoord i u y_minus)) / ε) =
        ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) - cY (spliceCoord i v y_minus)) -
          (δ + (∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
            cY (spliceCoord i u y_minus)))) / ε by ring]
  have h1 : softminFun cY ε ν φ i x - softminFun cY ε ν φ i x' ≤ δ := by
    have hIv := hbound x x' hδ
    have hlog : Real.log (I x') ≤ δ / ε + Real.log (I x) := by
      calc Real.log (I x') ≤ Real.log (Real.exp (δ / ε) * I x) :=
            Real.log_le_log (hI_pos x') hIv
        _ = δ / ε + Real.log (I x) := by
            rw [Real.log_mul (Real.exp_pos _).ne' (hI_pos x).ne', Real.log_exp]
    have hmul := mul_le_mul_of_nonneg_left hlog hε.le
    rw [mul_add, mul_div_cancel₀ _ hε.ne'] at hmul
    change -ε * Real.log (I x) - (-ε * Real.log (I x')) ≤ δ
    linarith
  have h2 : softminFun cY ε ν φ i x' - softminFun cY ε ν φ i x ≤ δ := by
    have hIu := hbound x' x fun y_minus ↦ by rw [abs_sub_comm]; exact hδ y_minus
    have hlog : Real.log (I x) ≤ δ / ε + Real.log (I x') := by
      calc Real.log (I x) ≤ Real.log (Real.exp (δ / ε) * I x') :=
            Real.log_le_log (hI_pos x) hIu
        _ = δ / ε + Real.log (I x') := by
            rw [Real.log_mul (Real.exp_pos _).ne' (hI_pos x').ne', Real.log_exp]
    have hmul := mul_le_mul_of_nonneg_left hlog hε.le
    rw [mul_add, mul_div_cancel₀ _ hε.ne'] at hmul
    change -ε * Real.log (I x') - (-ε * Real.log (I x)) ≤ δ
    linarith
  exact abs_le.2 ⟨by linarith, h1⟩

private theorem continuous_softminFun {m : ℕ} {Y : Fin m → Type*}
    [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {cY : (∀ i, Y i) → ℝ} (hcY : Continuous cY) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (ν i)]
    (φ : ∀ i, Y i →ᵇ ℝ) (i : Fin m) :
    Continuous (softminFun cY ε ν φ i) := by
  have huc : UniformContinuous cY := CompactSpace.uniformContinuous_of_continuous hcY
  rw [Metric.continuous_iff]
  intro x δ hδ
  obtain ⟨η, hη, hη_dist⟩ := Metric.uniformContinuous_iff.1 huc (δ / 2) (half_pos hδ)
  refine ⟨η, hη, fun x' hx' ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  refine (softminFun_sub_le_of_cost_diff hcY hε ν φ i (δ := δ / 2) fun y_minus ↦ ?_).trans_lt
    (half_lt_self hδ)
  have hdist : dist (spliceCoord i x y_minus) (spliceCoord i x' y_minus) < η := by
    rw [dist_pi_lt_iff hη]
    intro j
    by_cases hji : j = i
    · subst hji; simpa [spliceCoord_self, dist_comm] using hx'
    · simpa [spliceCoord_of_ne hji] using hη
  exact (Real.dist_eq _ _ ▸ hη_dist hdist).le

private def softminBCF {m : ℕ} {Y : Fin m → Type*}
    [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {cY : (∀ i, Y i) → ℝ} (hcY : Continuous cY) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (ν i)]
    (φ : ∀ i, Y i →ᵇ ℝ) (i : Fin m) : Y i →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨softminFun cY ε ν φ i, continuous_softminFun hcY hε ν φ i⟩

private theorem softminBCF_osc_le {m : ℕ} {Y : Fin m → Type*}
    [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {cY : (∀ i, Y i) → ℝ} (hcY : Continuous cY) {Mc : ℝ} (hMc : ∀ y, |cY y| ≤ Mc)
    {ε : ℝ} (hε : 0 < ε) (ν : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (ν i)]
    (φ : ∀ i, Y i →ᵇ ℝ) (i : Fin m) (x x' : Y i) :
    |softminBCF hcY hε ν φ i x - softminBCF hcY hε ν φ i x'| ≤ 2 * Mc := by
  refine softminFun_sub_le_of_cost_diff hcY hε ν φ i fun y_minus ↦ ?_
  have := hMc (spliceCoord i x y_minus)
  have := hMc (spliceCoord i x' y_minus)
  have := abs_sub (cY (spliceCoord i x y_minus)) (cY (spliceCoord i x' y_minus))
  linarith

private theorem softminBCF_dist_le {m : ℕ} {Y : Fin m → Type*}
    [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {cY : (∀ i, Y i) → ℝ} (hcY : Continuous cY) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (ν i)]
    (φ₁ φ₂ : ∀ i, Y i →ᵇ ℝ) (i : Fin m) :
    dist (softminBCF hcY hε ν φ₁ i) (softminBCF hcY hε ν φ₂ i) ≤ (m : ℝ) * dist φ₁ φ₂ := by
  let δ : ℝ := (m : ℝ) * dist φ₁ φ₂
  have hδ0 : 0 ≤ δ := mul_nonneg (Nat.cast_nonneg m) dist_nonneg
  rw [BoundedContinuousFunction.dist_le hδ0]
  intro x
  let νm : Measure (∀ j : {j : Fin m // j ≠ i}, Y j.1) := Measure.pi fun j ↦ ν j.1
  let I : (∀ k, Y k →ᵇ ℝ) → ℝ := fun ψ ↦ ∫ y_minus,
    Real.exp ((∑ j : {j : Fin m // j ≠ i}, ψ j.1 (y_minus j) -
      cY (spliceCoord i x y_minus)) / ε) ∂νm
  have hI_int : ∀ ψ : ∀ k, Y k →ᵇ ℝ, Integrable (fun y_minus ↦
      Real.exp ((∑ j : {j : Fin m // j ≠ i}, ψ j.1 (y_minus j) -
        cY (spliceCoord i x y_minus)) / ε)) νm := fun ψ ↦
    integrable_softmin_slice hcY ε ν ψ i x
  have hI_pos : ∀ ψ, 0 < I ψ := fun ψ ↦ integral_exp_pos (hI_int ψ)
  have hdiff : ∀ (ψ₁ ψ₂ : ∀ k, Y k →ᵇ ℝ) (y_minus : ∀ j : {j : Fin m // j ≠ i}, Y j.1),
      ∑ j : {j : Fin m // j ≠ i}, ψ₁ j.1 (y_minus j) -
        ∑ j : {j : Fin m // j ≠ i}, ψ₂ j.1 (y_minus j) ≤ (m : ℝ) * dist ψ₁ ψ₂ := by
    intro ψ₁ ψ₂ y_minus
    rw [← Finset.sum_sub_distrib]
    calc ∑ j : {j : Fin m // j ≠ i}, (ψ₁ j.1 (y_minus j) - ψ₂ j.1 (y_minus j))
        ≤ ∑ j : {j : Fin m // j ≠ i}, dist ψ₁ ψ₂ := Finset.sum_le_sum fun j _ ↦ by
          calc ψ₁ j.1 (y_minus j) - ψ₂ j.1 (y_minus j)
              ≤ dist (ψ₁ j.1 (y_minus j)) (ψ₂ j.1 (y_minus j)) := by
                rw [Real.dist_eq]; exact le_abs_self _
            _ ≤ dist (ψ₁ j.1) (ψ₂ j.1) := BoundedContinuousFunction.dist_coe_le_dist _
            _ ≤ dist ψ₁ ψ₂ := dist_le_pi_dist ψ₁ ψ₂ j.1
      _ = ((Finset.univ : Finset {j : Fin m // j ≠ i}).card : ℝ) * dist ψ₁ ψ₂ := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * dist ψ₁ ψ₂ := by
          refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
          exact Nat.cast_le.2 ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin m))
  have hratio : ∀ ψ₁ ψ₂, dist ψ₁ ψ₂ = dist φ₁ φ₂ → I ψ₁ ≤ Real.exp (δ / ε) * I ψ₂ := by
    intro ψ₁ ψ₂ hdeq
    rw [← integral_const_mul]
    refine integral_mono (hI_int ψ₁) ((hI_int ψ₂).const_mul _) fun y_minus ↦ ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := hdiff ψ₁ ψ₂ y_minus
    rw [hdeq] at h1
    have hnum : (∑ j : {j : Fin m // j ≠ i}, ψ₁ j.1 (y_minus j) - cY (spliceCoord i x y_minus)) -
        (δ + (∑ j : {j : Fin m // j ≠ i}, ψ₂ j.1 (y_minus j) -
          cY (spliceCoord i x y_minus))) ≤ 0 := by linarith
    have hdiv := div_nonpos_of_nonpos_of_nonneg hnum hε.le
    linarith [show (∑ j : {j : Fin m // j ≠ i}, ψ₁ j.1 (y_minus j) -
          cY (spliceCoord i x y_minus)) / ε -
        (δ / ε + (∑ j : {j : Fin m // j ≠ i}, ψ₂ j.1 (y_minus j) -
          cY (spliceCoord i x y_minus)) / ε) =
        ((∑ j : {j : Fin m // j ≠ i}, ψ₁ j.1 (y_minus j) - cY (spliceCoord i x y_minus)) -
          (δ + (∑ j : {j : Fin m // j ≠ i}, ψ₂ j.1 (y_minus j) -
            cY (spliceCoord i x y_minus)))) / ε by ring]
  have h1 : Real.log (I φ₁) ≤ δ / ε + Real.log (I φ₂) := by
    calc Real.log (I φ₁) ≤ Real.log (Real.exp (δ / ε) * I φ₂) :=
          Real.log_le_log (hI_pos φ₁) (hratio φ₁ φ₂ rfl)
      _ = δ / ε + Real.log (I φ₂) := by
          rw [Real.log_mul (Real.exp_pos _).ne' (hI_pos φ₂).ne', Real.log_exp]
  have h2 : Real.log (I φ₂) ≤ δ / ε + Real.log (I φ₁) := by
    calc Real.log (I φ₂) ≤ Real.log (Real.exp (δ / ε) * I φ₁) :=
          Real.log_le_log (hI_pos φ₂) (hratio φ₂ φ₁ (dist_comm φ₂ φ₁))
      _ = δ / ε + Real.log (I φ₁) := by
          rw [Real.log_mul (Real.exp_pos _).ne' (hI_pos φ₁).ne', Real.log_exp]
  have hmul1 := mul_le_mul_of_nonneg_left h1 hε.le
  have hmul2 := mul_le_mul_of_nonneg_left h2 hε.le
  rw [mul_add, mul_div_cancel₀ _ hε.ne'] at hmul1 hmul2
  rw [Real.dist_eq]
  change |softminFun cY ε ν φ₁ i x - softminFun cY ε ν φ₂ i x| ≤ δ
  simp only [softminFun]
  exact abs_le.2 ⟨by linarith, by linarith⟩

private noncomputable def gibbsZ {m : ℕ} {Y : Fin m → Type*}
    [∀ i, MeasurableSpace (Y i)] [∀ i, TopologicalSpace (Y i)]
    (cY : (∀ i, Y i) → ℝ) (ε : ℝ) (ν : ∀ i, Measure (Y i))
    (φ : ∀ i, Y i →ᵇ ℝ) : ℝ :=
  ∫ y, Real.exp ((∑ i, φ i (y i) - cY y) / ε) ∂Measure.pi ν

private theorem integrable_exp_gibbs_bcf {m : ℕ} {Y : Fin m → Type*}
    [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {cY : (∀ i, Y i) → ℝ} (hcY : Continuous cY) (ε : ℝ)
    (ν : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (ν i)]
    (φ : ∀ i, Y i →ᵇ ℝ) :
    Integrable (fun y ↦ Real.exp ((∑ i, φ i (y i) - cY y) / ε)) (Measure.pi ν) := by
  have : ∀ i, SecondCountableTopology (Y i) := fun i ↦ inferInstance
  have hcont : Continuous (fun y : ∀ i, Y i ↦ Real.exp ((∑ i, φ i (y i) - cY y) / ε)) :=
    Real.continuous_exp.comp (((continuous_finsetSum Finset.univ fun i _ ↦
      (φ i).continuous.comp (continuous_apply i)).sub hcY).div_const ε)
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem gibbsZ_ratio_bound {m : ℕ} {Y : Fin m → Type*}
    [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {cY : (∀ i, Y i) → ℝ} (hcY : Continuous cY) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (ν i)]
    (φ₁ φ₂ : ∀ i, Y i →ᵇ ℝ) :
    gibbsZ cY ε ν φ₁ ≤ Real.exp ((m : ℝ) * dist φ₁ φ₂ / ε) * gibbsZ cY ε ν φ₂ := by
  dsimp only [gibbsZ]
  rw [← integral_const_mul]
  refine integral_mono (integrable_exp_gibbs_bcf hcY ε ν φ₁)
    ((integrable_exp_gibbs_bcf hcY ε ν φ₂).const_mul _) fun y ↦ ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hsum : ∑ i, φ₁ i (y i) - ∑ i, φ₂ i (y i) ≤ (m : ℝ) * dist φ₁ φ₂ := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ i : Fin m, (φ₁ i (y i) - φ₂ i (y i))
        ≤ ∑ _i : Fin m, dist φ₁ φ₂ := Finset.sum_le_sum fun i _ ↦ by
          calc φ₁ i (y i) - φ₂ i (y i)
              ≤ dist (φ₁ i (y i)) (φ₂ i (y i)) := by rw [Real.dist_eq]; exact le_abs_self _
            _ ≤ dist (φ₁ i) (φ₂ i) := BoundedContinuousFunction.dist_coe_le_dist _
            _ ≤ dist φ₁ φ₂ := dist_le_pi_dist φ₁ φ₂ i
      _ = (m : ℝ) * dist φ₁ φ₂ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hnum : (∑ i, φ₁ i (y i) - cY y) -
      ((m : ℝ) * dist φ₁ φ₂ + (∑ i, φ₂ i (y i) - cY y)) ≤ 0 := by linarith
  have hdiv := div_nonpos_of_nonpos_of_nonneg hnum hε.le
  linarith [show (∑ i, φ₁ i (y i) - cY y) / ε -
      ((m : ℝ) * dist φ₁ φ₂ / ε + (∑ i, φ₂ i (y i) - cY y) / ε) =
      ((∑ i, φ₁ i (y i) - cY y) - ((m : ℝ) * dist φ₁ φ₂ + (∑ i, φ₂ i (y i) - cY y))) / ε by
    ring]

private theorem continuous_gibbsZ {m : ℕ} {Y : Fin m → Type*}
    [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {cY : (∀ i, Y i) → ℝ} (hcY : Continuous cY) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (ν i)] :
    Continuous (gibbsZ cY ε ν) := by
  rw [Metric.continuous_iff]
  intro φ δ hδ
  let Z₀ : ℝ := gibbsZ cY ε ν φ
  have hZ₀ : 0 < Z₀ := integral_exp_pos (integrable_exp_gibbs_bcf hcY ε ν φ)
  have hcont0 : ContinuousAt (fun t : ℝ ↦ Real.exp t - 1) 0 :=
    (Real.continuous_exp.sub continuous_const).continuousAt
  obtain ⟨η₀, hη₀, hη₀_bd⟩ := Metric.continuousAt_iff.1 hcont0 (δ / Z₀) (div_pos hδ hZ₀)
  refine ⟨η₀ * ε / ((m : ℝ) + 1), by positivity, fun φ' hφ' ↦ ?_⟩
  have hm_lt : (m : ℝ) * dist φ' φ / ε < η₀ := by
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hmul : (m : ℝ) * dist φ' φ < η₀ * ε := by
      calc (m : ℝ) * dist φ' φ ≤ ((m : ℝ) + 1) * dist φ' φ :=
            mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < ((m : ℝ) + 1) * (η₀ * ε / ((m : ℝ) + 1)) := mul_lt_mul_of_pos_left hφ' hm1
        _ = η₀ * ε := mul_div_cancel₀ _ hm1.ne'
    exact (div_lt_iff₀ hε).2 hmul
  have hnonneg : 0 ≤ (m : ℝ) * dist φ' φ / ε := by positivity
  have hE : |Real.exp ((m : ℝ) * dist φ' φ / ε) - 1| < δ / Z₀ := by
    simpa [Real.dist_eq] using hη₀_bd (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]; exact hm_lt)
  have hE' : Real.exp ((m : ℝ) * dist φ' φ / ε) - 1 < δ / Z₀ := (abs_lt.1 hE).2
  have hup := gibbsZ_ratio_bound hcY hε ν φ' φ
  have hdn : gibbsZ cY ε ν φ ≤ Real.exp ((m : ℝ) * dist φ' φ / ε) * gibbsZ cY ε ν φ' := by
    simpa [dist_comm] using gibbsZ_ratio_bound hcY hε ν φ φ'
  have hup_diff : gibbsZ cY ε ν φ' - Z₀ ≤ (Real.exp ((m : ℝ) * dist φ' φ / ε) - 1) * Z₀ := by
    linarith
  have h_pos_inv : Real.exp (-((m : ℝ) * dist φ' φ / ε)) * Z₀ ≤ gibbsZ cY ε ν φ' := by
    have hmul := mul_le_mul_of_nonneg_left hdn (Real.exp_pos (-((m : ℝ) * dist φ' φ / ε))).le
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
  have hEneg : |Real.exp (-((m : ℝ) * dist φ' φ / ε)) - 1| < δ / Z₀ := by
    simpa [Real.dist_eq] using hη₀_bd (by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_nonneg hnonneg]; exact hm_lt)
  have hEneg' : 1 - Real.exp (-((m : ℝ) * dist φ' φ / ε)) < δ / Z₀ := by
    have h1 : -(δ / Z₀) < Real.exp (-((m : ℝ) * dist φ' φ / ε)) - 1 := (abs_lt.1 hEneg).1
    linarith
  have hdn2 : Z₀ - gibbsZ cY ε ν φ' < δ := by
    calc Z₀ - gibbsZ cY ε ν φ' ≤ (1 - Real.exp (-((m : ℝ) * dist φ' φ / ε))) * Z₀ := by linarith
      _ < (δ / Z₀) * Z₀ := mul_lt_mul_of_pos_right hEneg' hZ₀
      _ = δ := div_mul_cancel₀ _ hZ₀.ne'
  have hup2 : gibbsZ cY ε ν φ' - Z₀ < δ := by
    calc gibbsZ cY ε ν φ' - Z₀ ≤ (Real.exp ((m : ℝ) * dist φ' φ / ε) - 1) * Z₀ := hup_diff
      _ < (δ / Z₀) * Z₀ := mul_lt_mul_of_pos_right hE' hZ₀
      _ = δ := div_mul_cancel₀ _ hZ₀.ne'
  rw [Real.dist_eq]
  exact abs_lt.2 ⟨by linarith, by linarith⟩

private theorem continuous_entropicDualLSEValue {m : ℕ} {Y : Fin m → Type*}
    [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {cY : (∀ i, Y i) → ℝ} (hcY : Continuous cY) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (ν i)] :
    Continuous (fun φ : ∀ i, Y i →ᵇ ℝ ↦ entropicDualLSEValue cY ε ν (fun i y ↦ φ i y)) := by
  have hsum_cont : Continuous (fun φ : ∀ i, Y i →ᵇ ℝ ↦ ∑ i, ∫ y, φ i y ∂ν i) := by
    rw [Metric.continuous_iff]
    intro φ δ hδ
    refine ⟨δ / ((m : ℝ) + 1), by positivity, fun φ' hφ' ↦ ?_⟩
    rw [Real.dist_eq, ← Finset.sum_sub_distrib]
    calc |∑ i : Fin m, (∫ y, φ' i y ∂ν i - ∫ y, φ i y ∂ν i)|
        ≤ ∑ i : Fin m, |∫ y, φ' i y ∂ν i - ∫ y, φ i y ∂ν i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, dist φ' φ := Finset.sum_le_sum fun i _ ↦ by
          have hint1 : Integrable (φ' i) (ν i) :=
            (φ' i).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hint2 : Integrable (φ i) (ν i) :=
            (φ i).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          rw [← integral_sub hint1 hint2]
          calc |∫ y, (φ' i y - φ i y) ∂ν i|
              ≤ ∫ y, |φ' i y - φ i y| ∂ν i := abs_integral_le_integral_abs
            _ ≤ ∫ _, dist φ' φ ∂ν i := integral_mono (hint1.sub hint2).abs (integrable_const _)
                fun y ↦ by
                  have h1 : dist ((φ' i) y) ((φ i) y) ≤ dist (φ' i) (φ i) :=
                    BoundedContinuousFunction.dist_coe_le_dist y
                  have h2 : dist (φ' i) (φ i) ≤ dist φ' φ := dist_le_pi_dist φ' φ i
                  simpa [Real.dist_eq] using h1.trans h2
            _ = dist φ' φ := by simp
      _ = (m : ℝ) * dist φ' φ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ < δ := by
          have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          calc (m : ℝ) * dist φ' φ ≤ ((m : ℝ) + 1) * dist φ' φ :=
                mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
            _ < ((m : ℝ) + 1) * (δ / ((m : ℝ) + 1)) := mul_lt_mul_of_pos_left hφ' hm1
            _ = δ := mul_div_cancel₀ _ hm1.ne'
  have hlog_cont : Continuous (fun φ : ∀ i, Y i →ᵇ ℝ ↦ Real.log (gibbsZ cY ε ν φ)) :=
    (continuous_gibbsZ hcY hε ν).log fun φ ↦
      (integral_exp_pos (integrable_exp_gibbs_bcf hcY ε ν φ)).ne'
  change Continuous (fun φ : ∀ i, Y i →ᵇ ℝ ↦
    (∑ i, ∫ y, φ i y ∂ν i) - ε * Real.log (gibbsZ cY ε ν φ))
  exact hsum_cont.sub (continuous_const.mul hlog_cont)

private noncomputable def softminUpdate {m : ℕ} {Y : Fin m → Type*}
    [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {cY : (∀ i, Y i) → ℝ} (hcY : Continuous cY) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (ν i)]
    (i : Fin m) (φ : ∀ j, Y j →ᵇ ℝ) : ∀ j, Y j →ᵇ ℝ :=
  Function.update φ i (softminBCF hcY hε ν φ i)

private theorem continuous_softminUpdate {m : ℕ} {Y : Fin m → Type*}
    [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {cY : (∀ i, Y i) → ℝ} (hcY : Continuous cY) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (ν i)] (i : Fin m) :
    Continuous (softminUpdate hcY hε ν i) := by
  refine continuous_pi fun j ↦ ?_
  by_cases hji : j = i
  · subst hji
    simp only [softminUpdate, Function.update_self]
    rw [Metric.continuous_iff]
    intro φ δ hδ
    rcases eq_or_ne m 0 with rfl | hm0
    · exact j.elim0
    · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm0)
      refine ⟨δ / (m : ℝ), div_pos hδ hm_pos, fun φ' hφ' ↦ ?_⟩
      calc dist (softminBCF hcY hε ν φ' j) (softminBCF hcY hε ν φ j)
          ≤ (m : ℝ) * dist φ' φ := softminBCF_dist_le hcY hε ν φ' φ j
        _ < (m : ℝ) * (δ / (m : ℝ)) := mul_lt_mul_of_pos_left hφ' hm_pos
        _ = δ := mul_div_cancel₀ δ hm_pos.ne'
  · simp only [softminUpdate, Function.update_of_ne hji]
    exact continuous_apply j

private theorem gibbsZ_softminUpdate {m : ℕ} {Y : Fin m → Type*}
    [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {cY : (∀ i, Y i) → ℝ} (hcY : Continuous cY) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (ν i)]
    (i : Fin m) (φ : ∀ j, Y j →ᵇ ℝ) :
    gibbsZ cY ε ν (softminUpdate hcY hε ν i φ) = 1 := by
  let φ' := softminUpdate hcY hε ν i φ
  have hφ'j : ∀ j : {j : Fin m // j ≠ i}, φ' j.1 = φ j.1 := fun j ↦
    Function.update_of_ne j.2 _ _
  have hφ'i : ∀ x_i, φ' i x_i = softminFun cY ε ν φ i x_i := fun x_i ↦ by
    simp [φ', softminUpdate, softminBCF]
  let νm : Measure (∀ j : {j : Fin m // j ≠ i}, Y j.1) := Measure.pi fun j ↦ ν j.1
  let I : Y i → ℝ := fun x_i ↦ ∫ y_minus,
    Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
      cY (spliceCoord i x_i y_minus)) / ε) ∂νm
  have hI_int : ∀ x_i, Integrable (fun y_minus ↦
      Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
        cY (spliceCoord i x_i y_minus)) / ε)) νm :=
    integrable_softmin_slice hcY ε ν φ i
  have hI_pos : ∀ x_i, 0 < I x_i := fun x_i ↦ integral_exp_pos (hI_int x_i)
  dsimp only [gibbsZ]
  rw [integral_spliceCoord ν i (integrable_exp_gibbs_bcf hcY ε ν φ')]
  have hin : ∀ x_i : Y i, ∫ y_minus,
      Real.exp ((∑ j, φ' j (spliceCoord i x_i y_minus j) -
        cY (spliceCoord i x_i y_minus)) / ε) ∂νm = 1 := fun x_i ↦ by
    have hfac : ∀ y_minus, Real.exp ((∑ j, φ' j (spliceCoord i x_i y_minus j) -
          cY (spliceCoord i x_i y_minus)) / ε) =
        Real.exp (φ' i x_i / ε) * Real.exp ((∑ j : {j : Fin m // j ≠ i},
          φ j.1 (y_minus j) - cY (spliceCoord i x_i y_minus)) / ε) := fun y_minus ↦ by
      rw [sum_splice (fun j ↦ (φ' j : Y j → ℝ))]
      have hsum_eq : ∑ j : {j : Fin m // j ≠ i}, φ' j.1 (y_minus j) =
          ∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hφ'j j]
      rw [hsum_eq, ← Real.exp_add]
      congr 1; ring
    simp_rw [hfac, integral_const_mul]
    have hdiv : φ' i x_i / ε = -Real.log (I x_i) := by
      rw [hφ'i x_i]
      simp only [softminFun]
      change -ε * Real.log (I x_i) / ε = -Real.log (I x_i)
      field_simp [hε.ne']
    rw [hdiv, Real.exp_neg, Real.exp_log (hI_pos x_i), inv_mul_cancel₀ (hI_pos x_i).ne']
  rw [integral_congr_ae (ae_of_all _ hin), integral_const, probReal_univ, smul_eq_mul, mul_one]

private theorem entropicDualLSEValue_softminUpdate_step {m : ℕ} {Y : Fin m → Type*}
    [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {cY : (∀ i, Y i) → ℝ} (hcY : Continuous cY) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (ν i)]
    (i : Fin m) {φ : ∀ j, Y j →ᵇ ℝ} (hZ : gibbsZ cY ε ν φ = 1) :
    let φ' := softminUpdate hcY hε ν i φ
    let g : Y i → ℝ := fun x_i ↦ (φ' i x_i - φ i x_i) / ε
    (entropicDualLSEValue cY ε ν (fun j x ↦ φ' j x) -
        entropicDualLSEValue cY ε ν (fun j x ↦ φ j x)) / ε =
      ∫ x_i, (Real.exp (-g x_i) - 1 + g x_i) ∂ν i ∧
    entropicDualLSEValue cY ε ν (fun j x ↦ φ j x) ≤
      entropicDualLSEValue cY ε ν (fun j x ↦ φ' j x) := by
  intro φ' g
  have hZ' : gibbsZ cY ε ν φ' = 1 := gibbsZ_softminUpdate hcY hε ν i φ
  have hφ'j : ∀ j : {j : Fin m // j ≠ i}, φ' j.1 = φ j.1 := fun j ↦
    Function.update_of_ne j.2 _ _
  have hφ'i : ∀ x_i, φ' i x_i = softminFun cY ε ν φ i x_i := fun x_i ↦ by
    simp [φ', softminUpdate, softminBCF]
  let νm : Measure (∀ j : {j : Fin m // j ≠ i}, Y j.1) := Measure.pi fun j ↦ ν j.1
  let I : Y i → ℝ := fun x_i ↦ ∫ y_minus,
    Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
      cY (spliceCoord i x_i y_minus)) / ε) ∂νm
  have hI_int : ∀ x_i, Integrable (fun y_minus ↦
      Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
        cY (spliceCoord i x_i y_minus)) / ε)) νm :=
    integrable_softmin_slice hcY ε ν φ i
  have hI_pos : ∀ x_i, 0 < I x_i := fun x_i ↦ integral_exp_pos (hI_int x_i)
  have hI_eq : ∀ x_i, I x_i = Real.exp (-φ' i x_i / ε) := fun x_i ↦ by
    have hdiv : φ' i x_i / ε = -Real.log (I x_i) := by
      rw [hφ'i x_i]
      simp only [softminFun]
      change -ε * Real.log (I x_i) / ε = -Real.log (I x_i)
      field_simp [hε.ne']
    rw [neg_div, hdiv, neg_neg, Real.exp_log (hI_pos x_i)]
  have hexp_int : ∫ x_i, Real.exp (-g x_i) ∂ν i = 1 := by
    have hZ1 := hZ
    dsimp only [gibbsZ] at hZ1
    rw [integral_spliceCoord ν i (integrable_exp_gibbs_bcf hcY ε ν φ)] at hZ1
    have hfac : ∀ x_i : Y i, ∫ y_minus,
        Real.exp ((∑ j, φ j (spliceCoord i x_i y_minus j) -
          cY (spliceCoord i x_i y_minus)) / ε) ∂νm =
        Real.exp (-g x_i) := fun x_i ↦ by
      have hpt : ∀ y_minus, Real.exp ((∑ j, φ j (spliceCoord i x_i y_minus j) -
            cY (spliceCoord i x_i y_minus)) / ε) =
          Real.exp (φ i x_i / ε) * Real.exp ((∑ j : {j : Fin m // j ≠ i},
            φ j.1 (y_minus j) - cY (spliceCoord i x_i y_minus)) / ε) := fun y_minus ↦ by
        rw [sum_splice (fun j ↦ (φ j : Y j → ℝ)), ← Real.exp_add]
        congr 1; ring
      simp_rw [hpt, integral_const_mul]
      change Real.exp (φ i x_i / ε) * I x_i = Real.exp (-g x_i)
      rw [hI_eq x_i, ← Real.exp_add]
      congr 1
      dsimp only [g]; ring
    rw [integral_congr_ae (ae_of_all _ hfac)] at hZ1
    exact hZ1
  have hφ_int : ∀ j, Integrable (φ j) (ν j) := fun j ↦
    (φ j).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hφ'_int : ∀ j, Integrable (φ' j) (ν j) := fun j ↦
    (φ' j).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hJdiff : (entropicDualLSEValue cY ε ν (fun j x ↦ φ' j x) -
      entropicDualLSEValue cY ε ν (fun j x ↦ φ j x)) / ε = ∫ x_i, g x_i ∂ν i := by
    have hZ_eq : ∫ y, Real.exp ((∑ j, φ j (y j) - cY y) / ε) ∂Measure.pi ν = 1 := hZ
    have hZ'_eq : ∫ y, Real.exp ((∑ j, φ' j (y j) - cY y) / ε) ∂Measure.pi ν = 1 := hZ'
    simp only [entropicDualLSEValue_def, hZ_eq, hZ'_eq, Real.log_one, mul_zero, sub_zero]
    have hsum_diff : (∑ j, ∫ x, φ' j x ∂ν j - ∑ j, ∫ x, φ j x ∂ν j) =
        ∫ x_i, (φ' i x_i - φ i x_i) ∂ν i := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · exact (integral_sub (hφ'_int i) (hφ_int i)).symm
      · intro j _ hji
        have : φ' j = φ j := Function.update_of_ne hji _ _
        simp [this]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum_diff, show (fun x_i ↦ (φ' i x_i - φ i x_i) / ε) = g from rfl, integral_div]
  have hg_int : Integrable g (ν i) := ((hφ'_int i).sub (hφ_int i)).div_const ε
  have hexpg_int : Integrable (fun x_i ↦ Real.exp (-g x_i)) (ν i) :=
    (Real.continuous_exp.comp
      (((φ' i).continuous.sub (φ i).continuous).div_const ε).neg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hid : ∫ x_i, (Real.exp (-g x_i) - 1 + g x_i) ∂ν i = ∫ x_i, g x_i ∂ν i := by
    have hsub_int : Integrable (fun x_i ↦ Real.exp (-g x_i) - 1) (ν i) :=
      hexpg_int.sub (integrable_const 1)
    rw [integral_add (f := fun x_i ↦ Real.exp (-g x_i) - 1) (g := g) hsub_int hg_int,
      integral_sub (f := fun x_i ↦ Real.exp (-g x_i)) (g := fun _ ↦ (1 : ℝ))
        hexpg_int (integrable_const 1),
      hexp_int, integral_const]
    simp
  have hid_eq : (entropicDualLSEValue cY ε ν (fun j x ↦ φ' j x) -
      entropicDualLSEValue cY ε ν (fun j x ↦ φ j x)) / ε =
      ∫ x_i, (Real.exp (-g x_i) - 1 + g x_i) ∂ν i := hJdiff.trans hid.symm
  refine ⟨hid_eq, ?_⟩
  have hnn : 0 ≤ ∫ x_i, (Real.exp (-g x_i) - 1 + g x_i) ∂ν i := by
    refine integral_nonneg fun x_i ↦ ?_
    change (0 : ℝ) ≤ Real.exp (-g x_i) - 1 + g x_i
    linarith [Real.add_one_le_exp (-g x_i)]
  rw [← hid_eq, le_div_iff₀ hε, zero_mul] at hnn
  linarith

private noncomputable def softminSweepAux {m : ℕ} {Y : Fin m → Type*}
    [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {cY : (∀ i, Y i) → ℝ} (hcY : Continuous cY) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (ν i)] :
    ℕ → (∀ j, Y j →ᵇ ℝ) → (∀ j, Y j →ᵇ ℝ)
  | 0, φ => φ
  | k + 1, φ =>
      if h : k < m then
        softminUpdate hcY hε ν ⟨k, h⟩ (softminSweepAux hcY hε ν k φ)
      else
        softminSweepAux hcY hε ν k φ

private noncomputable def softminSweep {m : ℕ} {Y : Fin m → Type*}
    [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {cY : (∀ i, Y i) → ℝ} (hcY : Continuous cY) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (ν i)]
    (φ : ∀ j, Y j →ᵇ ℝ) : ∀ j, Y j →ᵇ ℝ :=
  softminSweepAux hcY hε ν m φ

private theorem continuous_softminSweepAux {m : ℕ} {Y : Fin m → Type*}
    [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {cY : (∀ i, Y i) → ℝ} (hcY : Continuous cY) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (ν i)] (k : ℕ) :
    Continuous (softminSweepAux hcY hε ν k) := by
  induction k with
  | zero => exact continuous_id
  | succ k ih =>
    dsimp only [softminSweepAux]
    split_ifs with hk
    · exact (continuous_softminUpdate hcY hε ν ⟨k, hk⟩).comp ih
    · exact ih

private theorem softminSweepAux_coord_lt {m : ℕ} {Y : Fin m → Type*}
    [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {cY : (∀ i, Y i) → ℝ} (hcY : Continuous cY) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (ν i)]
    (φ : ∀ j, Y j →ᵇ ℝ) {k : ℕ} (hk : k ≤ m) {i : Fin m} (hik : i.1 < k) :
    softminSweepAux hcY hε ν k φ i =
      softminBCF hcY hε ν (softminSweepAux hcY hε ν i.1 φ) i := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hk_lt : k < m := by omega
    dsimp only [softminSweepAux]
    rw [dite_eq_left hk_lt]
    by_cases hki : i.1 = k
    · have heq : i = ⟨k, hk_lt⟩ := Fin.ext hki
      subst heq
      simp [softminUpdate]
    · have hik' : i.1 < k := by omega
      have hne : i ≠ ⟨k, hk_lt⟩ := fun h ↦ hki (congrArg Fin.val h)
      simpa [softminUpdate, hne] using ih (by omega) hik'

private theorem gibbsZ_softminSweep {m : ℕ} [NeZero m] {Y : Fin m → Type*}
    [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {cY : (∀ i, Y i) → ℝ} (hcY : Continuous cY) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (ν i)]
    (φ : ∀ j, Y j →ᵇ ℝ) :
    gibbsZ cY ε ν (softminSweep hcY hε ν φ) = 1 := by
  have hm_pos : 0 < m := NeZero.pos m
  have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
  dsimp only [softminSweep]
  rw [congrArg (fun n ↦ softminSweepAux hcY hε ν n φ) hm_eq]
  dsimp only [softminSweepAux]
  rw [dite_eq_left (Nat.sub_lt hm_pos zero_lt_one)]
  exact gibbsZ_softminUpdate hcY hε ν ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩ _

private theorem softminSweepAux_monotone {m : ℕ} {Y : Fin m → Type*}
    [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {cY : (∀ i, Y i) → ℝ} (hcY : Continuous cY) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (ν i)]
    {φ : ∀ j, Y j →ᵇ ℝ} (hZ : gibbsZ cY ε ν φ = 1) (k : ℕ) :
    gibbsZ cY ε ν (softminSweepAux hcY hε ν k φ) = 1 ∧
    entropicDualLSEValue cY ε ν (fun j x ↦ φ j x) ≤
      entropicDualLSEValue cY ε ν (fun j x ↦ softminSweepAux hcY hε ν k φ j x) := by
  induction k with
  | zero => exact ⟨hZ, le_rfl⟩
  | succ k ih =>
    rcases ih with ⟨hZk, hJk⟩
    dsimp only [softminSweepAux]
    split_ifs with hk
    · refine ⟨gibbsZ_softminUpdate hcY hε ν ⟨k, hk⟩ _, ?_⟩
      exact hJk.trans (entropicDualLSEValue_softminUpdate_step hcY hε ν ⟨k, hk⟩ hZk).2
    · exact ⟨hZk, hJk⟩

private noncomputable def centerBCF {m : ℕ} [NeZero m] {Y : Fin m → Type*}
    [∀ i, TopologicalSpace (Y i)] (y₀ : ∀ i, Y i) (φ : ∀ i, Y i →ᵇ ℝ) :
    ∀ i, Y i →ᵇ ℝ :=
  fun i ↦
    if h : i = 0 then
      h ▸ (φ 0 + BoundedContinuousFunction.const (Y 0)
        (∑ j : {j : Fin m // j ≠ 0}, φ j.1 (y₀ j.1)))
    else φ i - BoundedContinuousFunction.const (Y i) (φ i (y₀ i))

private theorem continuous_bcf_eval {Z : Type*} [TopologicalSpace Z] (z : Z) :
    Continuous (fun f : Z →ᵇ ℝ ↦ f z) := by
  rw [Metric.continuous_iff]
  intro f δ hδ
  exact ⟨δ, hδ, fun f' hf' ↦ (BoundedContinuousFunction.dist_coe_le_dist z).trans_lt hf'⟩

private theorem continuous_bcf_const (Z : Type*) [TopologicalSpace Z] :
    Continuous (BoundedContinuousFunction.const Z : ℝ → Z →ᵇ ℝ) := by
  rw [Metric.continuous_iff]
  intro c δ hδ
  refine ⟨δ / 2, half_pos hδ, fun c' hc' ↦ ?_⟩
  refine ((BoundedContinuousFunction.dist_le (half_pos hδ).le).2 fun z ↦ ?_).trans_lt
    (half_lt_self hδ)
  simpa [BoundedContinuousFunction.const_apply] using hc'.le

private theorem continuous_centerBCF {m : ℕ} [NeZero m] {Y : Fin m → Type*}
    [∀ i, TopologicalSpace (Y i)] (y₀ : ∀ i, Y i) :
    Continuous (centerBCF (Y := Y) y₀) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i = 0
  · subst hi
    simp only [centerBCF, ↓reduceDIte]
    refine (continuous_apply (0 : Fin m)).add ?_
    refine (continuous_bcf_const (Y 0)).comp ?_
    exact continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_bcf_eval (y₀ j.1)).comp (continuous_apply j.1)
  · simp only [centerBCF, dite_eq_right hi]
    refine (continuous_apply i).sub ?_
    refine (continuous_bcf_const (Y i)).comp ?_
    exact (continuous_bcf_eval (y₀ i)).comp (continuous_apply i)

private theorem sum_centerBCF {m : ℕ} [NeZero m] {Y : Fin m → Type*}
    [∀ i, TopologicalSpace (Y i)] (y₀ : ∀ i, Y i) (φ : ∀ i, Y i →ᵇ ℝ) (y : ∀ i, Y i) :
    ∑ i, centerBCF y₀ φ i (y i) = ∑ i, φ i (y i) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin m)),
    ← Finset.add_sum_erase Finset.univ (fun i ↦ φ i (y i)) (Finset.mem_univ (0 : Fin m))]
  have h0 : centerBCF y₀ φ 0 (y 0) =
      φ 0 (y 0) + ∑ j : {j : Fin m // j ≠ 0}, φ j.1 (y₀ j.1) := by
    simp [centerBCF]
  have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin m), centerBCF y₀ φ i (y i) =
      ∑ i ∈ Finset.univ.erase (0 : Fin m), φ i (y i) -
        ∑ j : {j : Fin m // j ≠ 0}, φ j.1 (y₀ j.1) := by
    have hpt : ∀ i ∈ Finset.univ.erase (0 : Fin m),
        centerBCF y₀ φ i (y i) = φ i (y i) - φ i (y₀ i) := fun i hi ↦ by
      have hi0 : i ≠ 0 := (Finset.mem_erase.1 hi).1
      simp [centerBCF, hi0]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_subtype (Finset.univ.erase (0 : Fin m)) (p := fun j : Fin m ↦ j ≠ 0)
      (fun _ ↦ by simp) (fun j ↦ φ j (y₀ j))]
  rw [h0, hrest]
  ring

private theorem gibbsZ_centerBCF {m : ℕ} [NeZero m] {Y : Fin m → Type*}
    [∀ i, TopologicalSpace (Y i)] [∀ i, MeasurableSpace (Y i)]
    (cY : (∀ i, Y i) → ℝ) (ε : ℝ) (ν : ∀ i, Measure (Y i))
    (y₀ : ∀ i, Y i) (φ : ∀ i, Y i →ᵇ ℝ) :
    gibbsZ cY ε ν (centerBCF y₀ φ) = gibbsZ cY ε ν φ := by
  simp only [gibbsZ, sum_centerBCF]

private theorem entropicDualLSEValue_centerBCF {m : ℕ} [NeZero m] {Y : Fin m → Type*}
    [∀ i, TopologicalSpace (Y i)] [∀ i, MeasurableSpace (Y i)]
    (cY : (∀ i, Y i) → ℝ) (ε : ℝ) (ν : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (ν i)]
    (y₀ : ∀ i, Y i) (φ : ∀ i, Y i →ᵇ ℝ) (hφ_int : ∀ i, Integrable (φ i) (ν i)) :
    entropicDualLSEValue cY ε ν (fun i y ↦ centerBCF y₀ φ i y) =
      entropicDualLSEValue cY ε ν (fun i y ↦ φ i y) := by
  simp only [entropicDualLSEValue_def, sum_centerBCF]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin m)),
    ← Finset.add_sum_erase Finset.univ (fun i ↦ ∫ y, φ i y ∂ν i) (Finset.mem_univ (0 : Fin m))]
  have h0 : ∫ y, centerBCF y₀ φ 0 y ∂ν 0 =
      ∫ y, φ 0 y ∂ν 0 + ∑ j : {j : Fin m // j ≠ 0}, φ j.1 (y₀ j.1) := by
    simp only [centerBCF, ↓reduceDIte, FunLike.coe_add, Pi.add_apply,
      BoundedContinuousFunction.const_apply]
    rw [integral_add (hφ_int 0) (integrable_const _), integral_const]
    simp
  have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin m), ∫ y, centerBCF y₀ φ i y ∂ν i =
      ∑ i ∈ Finset.univ.erase (0 : Fin m), ∫ y, φ i y ∂ν i -
        ∑ j : {j : Fin m // j ≠ 0}, φ j.1 (y₀ j.1) := by
    have hpt : ∀ i ∈ Finset.univ.erase (0 : Fin m),
        ∫ y, centerBCF y₀ φ i y ∂ν i = ∫ y, φ i y ∂ν i - φ i (y₀ i) := fun i hi ↦ by
      have hi0 : i ≠ 0 := (Finset.mem_erase.1 hi).1
      rw [show (fun y ↦ centerBCF y₀ φ i y) = fun y ↦ φ i y - φ i (y₀ i) by
        ext y; simp [centerBCF, hi0]]
      rw [integral_sub (hφ_int i) (integrable_const _), integral_const]
      simp
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_subtype (Finset.univ.erase (0 : Fin m)) (p := fun j : Fin m ↦ j ≠ 0)
      (fun _ ↦ by simp) (fun j ↦ φ j (y₀ j))]
  rw [h0, hrest]
  ring

private theorem centerBCF_bound {m : ℕ} [NeZero m] {Y : Fin m → Type*}
    [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {cY : (∀ i, Y i) → ℝ} (hcY : Continuous cY) {Mc : ℝ} (hMc : ∀ y, |cY y| ≤ Mc)
    {ε : ℝ} (hε : 0 < ε) (ν : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (ν i)]
    (y₀ : ∀ i, Y i) (φ : ∀ i, Y i →ᵇ ℝ)
    (hZ : gibbsZ cY ε ν φ = 1)
    (hosc : ∀ i (y y' : Y i), |φ i y - φ i y'| ≤ 2 * Mc) :
    ∀ i (y : Y i), |centerBCF y₀ φ i y| ≤ (2 * (m : ℝ) + 3) * Mc := by
  have hMc0 : 0 ≤ Mc := le_trans (abs_nonneg _) (hMc y₀)
  have hosc_c : ∀ i (y y' : Y i), |centerBCF y₀ φ i y - centerBCF y₀ φ i y'| ≤ 2 * Mc := by
    intro i y y'
    by_cases hi : i = 0
    · subst hi; simpa [centerBCF] using hosc 0 y y'
    · simpa [centerBCF, hi] using hosc i y y'
  have hrest_bd : ∀ i ≠ (0 : Fin m), ∀ y : Y i, |centerBCF y₀ φ i y| ≤ 2 * Mc := fun i hi y ↦ by
    simpa [centerBCF, hi] using hosc i y (y₀ i)
  let M₀ : ℝ := centerBCF y₀ φ 0 (y₀ 0)
  have hpt_bd : ∀ y : ∀ i, Y i,
      M₀ - (2 * (m : ℝ) + 1) * Mc ≤ ∑ i, centerBCF y₀ φ i (y i) - cY y ∧
      ∑ i, centerBCF y₀ φ i (y i) - cY y ≤ M₀ + (2 * (m : ℝ) + 1) * Mc := by
    intro y
    have h0 := abs_le.1 (hosc_c 0 (y 0) (y₀ 0))
    have hsum_rest : |∑ i ∈ Finset.univ.erase (0 : Fin m), centerBCF y₀ φ i (y i)| ≤
        2 * ((m : ℝ) - 1) * Mc := by
      calc |∑ i ∈ Finset.univ.erase (0 : Fin m), centerBCF y₀ φ i (y i)|
          ≤ ∑ i ∈ Finset.univ.erase (0 : Fin m), |centerBCF y₀ φ i (y i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.univ.erase (0 : Fin m), (2 * Mc) :=
            Finset.sum_le_sum fun i hi ↦ hrest_bd i (Finset.mem_erase.1 hi).1 (y i)
        _ = ((Finset.univ.erase (0 : Fin m)).card : ℝ) * (2 * Mc) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = 2 * ((m : ℝ) - 1) * Mc := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin,
              Nat.cast_sub (NeZero.pos m), Nat.cast_one]
            ring
    have hrest_abs := abs_le.1 hsum_rest
    have hc_abs := abs_le.1 (hMc y)
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ centerBCF y₀ φ i (y i)) (Finset.mem_univ 0)]
    refine ⟨?_, ?_⟩ <;> linarith
  have hZ_c : gibbsZ cY ε ν (centerBCF y₀ φ) = 1 := by rw [gibbsZ_centerBCF, hZ]
  have h_int_exp := integrable_exp_gibbs_bcf hcY ε ν (centerBCF y₀ φ)
  have hlow : Real.exp ((M₀ - (2 * (m : ℝ) + 1) * Mc) / ε) ≤ 1 := by
    calc Real.exp ((M₀ - (2 * (m : ℝ) + 1) * Mc) / ε)
        = ∫ _, Real.exp ((M₀ - (2 * (m : ℝ) + 1) * Mc) / ε) ∂Measure.pi ν := by simp
      _ ≤ ∫ y, Real.exp ((∑ i, centerBCF y₀ φ i (y i) - cY y) / ε) ∂Measure.pi ν :=
          integral_mono (integrable_const _) h_int_exp fun y ↦
            Real.exp_le_exp.2 (div_le_div_of_nonneg_right (hpt_bd y).1 hε.le)
      _ = 1 := hZ_c
  have hhigh : 1 ≤ Real.exp ((M₀ + (2 * (m : ℝ) + 1) * Mc) / ε) := by
    calc (1 : ℝ) = ∫ y, Real.exp ((∑ i, centerBCF y₀ φ i (y i) - cY y) / ε) ∂Measure.pi ν :=
          hZ_c.symm
      _ ≤ ∫ _, Real.exp ((M₀ + (2 * (m : ℝ) + 1) * Mc) / ε) ∂Measure.pi ν :=
          integral_mono h_int_exp (integrable_const _) fun y ↦
            Real.exp_le_exp.2 (div_le_div_of_nonneg_right (hpt_bd y).2 hε.le)
      _ = Real.exp ((M₀ + (2 * (m : ℝ) + 1) * Mc) / ε) := by simp
  have hM₀_le : M₀ ≤ (2 * (m : ℝ) + 1) * Mc := by
    have := (Real.exp_le_one_iff.1 hlow)
    linarith [mul_nonpos_of_nonneg_of_nonpos hε.le (by simpa using this),
      show ε * ((M₀ - (2 * (m : ℝ) + 1) * Mc) / ε) = M₀ - (2 * (m : ℝ) + 1) * Mc from
        mul_div_cancel₀ _ hε.ne']
  have hM₀_ge : -((2 * (m : ℝ) + 1) * Mc) ≤ M₀ := by
    have := (Real.one_le_exp_iff.1 hhigh)
    linarith [mul_nonneg hε.le this,
      show ε * ((M₀ + (2 * (m : ℝ) + 1) * Mc) / ε) = M₀ + (2 * (m : ℝ) + 1) * Mc from
        mul_div_cancel₀ _ hε.ne']
  intro i y
  by_cases hi : i = 0
  · subst hi
    have hosc0 := abs_le.1 (hosc_c 0 y (y₀ 0))
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · calc |centerBCF y₀ φ i y| ≤ 2 * Mc := hrest_bd i hi y
      _ ≤ (2 * (m : ℝ) + 3) * Mc := by
          have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          nlinarith

/-- Existence of bounded continuous Schrödinger potentials on compact metric marginal spaces
solving the Schrödinger system everywhere (`\label{eq:Ssystem}`): produced as a cluster point of
cyclic Sinkhorn softmin iteration. -/
theorem exists_schroedingerPotential_compact {m : ℕ} [NeZero m] {Y : Fin m → Type*}
    [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {cY : (∀ i, Y i) → ℝ} (hcY : Continuous cY)
    {ε : ℝ} (hε : 0 < ε) (ν : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (ν i)] :
    ∃ φ : ∀ i, Y i →ᵇ ℝ,
      IsSchroedingerPotential cY ε ν (fun i y ↦ φ i y) ∧
      (∀ i y_i, φ i y_i = softminFun cY ε ν φ i y_i) := by
  have : ∀ i, SecondCountableTopology (Y i) := fun i ↦ inferInstance
  have hY_ne : ∀ i, Nonempty (Y i) := fun i ↦ by
    refine ⟨((isEmpty_or_nonempty (Y i)).resolve_left fun h_emp ↦ ?_).some⟩
    have h1 : (ν i) Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.2 h_emp, measure_empty] at h1
    exact zero_ne_one h1
  let y₀ : ∀ i, Y i := fun i ↦ Classical.arbitrary (Y i)
  obtain ⟨Mc, hMc_bd⟩ := isCompact_univ.exists_bound_of_continuousOn hcY.continuousOn
  have hMc : ∀ y, |cY y| ≤ Mc := fun y ↦ by
    simpa [Real.norm_eq_abs] using hMc_bd y (Set.mem_univ y)
  let step : (∀ i, Y i →ᵇ ℝ) → (∀ i, Y i →ᵇ ℝ) :=
    fun φ ↦ centerBCF y₀ (softminSweep hcY hε ν φ)
  have hstep_cont : Continuous step :=
    (continuous_centerBCF y₀).comp (continuous_softminSweepAux hcY hε ν m)
  let seq : ℕ → ∀ i, Y i →ᵇ ℝ := fun n ↦ step^[n] (step (fun _ ↦ 0))
  let B : ℝ := (2 * (m : ℝ) + 3) * Mc
  let Kset : ∀ i, Set (Y i →ᵇ ℝ) := fun i ↦
    {f | (∀ y : Y i, f y ∈ Set.Icc (-B) B) ∧
      ∀ (δ : ℝ) (y y' : Y i),
        (∀ y_minus : ∀ j : {j : Fin m // j ≠ i}, Y j.1,
          |cY (spliceCoord i y y_minus) - cY (spliceCoord i y' y_minus)| ≤ δ) →
        |f y - f y'| ≤ δ}
  have hstep_mem : ∀ ψ : ∀ i, Y i →ᵇ ℝ,
      gibbsZ cY ε ν (step ψ) = 1 ∧ ∀ i, step ψ i ∈ Kset i := by
    intro ψ
    have hZs : gibbsZ cY ε ν (softminSweep hcY hε ν ψ) = 1 :=
      gibbsZ_softminSweep hcY hε ν ψ
    have hoscs : ∀ i (y y' : Y i),
        |softminSweep hcY hε ν ψ i y - softminSweep hcY hε ν ψ i y'| ≤ 2 * Mc := by
      intro i y y'
      have hη := softminSweepAux_coord_lt hcY hε ν ψ le_rfl i.2
      dsimp only [softminSweep]
      rw [hη]
      exact softminBCF_osc_le hcY hMc hε ν _ i y y'
    have hZc : gibbsZ cY ε ν (step ψ) = 1 := by dsimp only [step]; rwa [gibbsZ_centerBCF]
    have hbd := centerBCF_bound hcY hMc hε ν y₀ _ hZs hoscs
    refine ⟨hZc, fun i ↦ ⟨fun y ↦ abs_le.1 (hbd i y), fun δ y y' hδ ↦ ?_⟩⟩
    have hη := softminSweepAux_coord_lt hcY hε ν ψ le_rfl i.2
    let η := softminSweepAux hcY hε ν i.1 ψ
    have hdiff : |step ψ i y - step ψ i y'| =
        |softminFun cY ε ν η i y - softminFun cY ε ν η i y'| := by
      by_cases hi : i = 0
      · subst hi
        have hs0 : softminSweep hcY hε ν ψ 0 = softminBCF hcY hε ν η 0 := hη
        simp only [step, centerBCF, ↓reduceDIte, FunLike.coe_add, Pi.add_apply,
          BoundedContinuousFunction.const_apply, hs0, add_sub_add_right_eq_sub]
        rfl
      · have hsi : softminSweep hcY hε ν ψ i = softminBCF hcY hε ν η i := hη
        have hpt_i : ∀ z, step ψ i z = softminBCF hcY hε ν η i z -
            softminBCF hcY hε ν η i (y₀ i) := fun z ↦ by
          simp [step, centerBCF, hi, hsi]
        rw [hpt_i y, hpt_i y', sub_sub_sub_cancel_right]
        rfl
    rw [hdiff]
    exact softminFun_sub_le_of_cost_diff hcY hε ν η i hδ
  have hseq_prop : ∀ n : ℕ, gibbsZ cY ε ν (seq n) = 1 ∧ ∀ i, seq n i ∈ Kset i := by
    intro n
    induction n with
    | zero => exact hstep_mem (fun _ ↦ 0)
    | succ n _ =>
      rw [show seq (n + 1) = step (seq n) by simp [seq, Function.iterate_succ_apply']]
      exact hstep_mem (seq n)
  have hK_comp : ∀ i, IsCompact (Kset i) := by
    intro i
    have hclosed : IsClosed (Kset i) := by
      let S1 : Set (Y i →ᵇ ℝ) := ⋂ y : Y i, (fun f : Y i →ᵇ ℝ ↦ f y) ⁻¹' Set.Icc (-B) B
      let S2 : Set (Y i →ᵇ ℝ) :=
        ⋂ δ : ℝ, ⋂ y : Y i, ⋂ y' : Y i,
          ⋂ _ : (∀ y_minus : ∀ j : {j : Fin m // j ≠ i}, Y j.1,
            |cY (spliceCoord i y y_minus) - cY (spliceCoord i y' y_minus)| ≤ δ),
            (fun f : Y i →ᵇ ℝ ↦ |f y - f y'|) ⁻¹' Set.Iic δ
      have hS1 : IsClosed S1 := isClosed_iInter fun y ↦
        isClosed_Icc.preimage (continuous_bcf_eval y)
      have hS2 : IsClosed S2 := isClosed_iInter fun δ ↦ isClosed_iInter fun y ↦
        isClosed_iInter fun y' ↦ isClosed_iInter fun _ ↦ isClosed_Iic.preimage
          (((continuous_bcf_eval y).sub (continuous_bcf_eval y')).abs)
      have heq : Kset i = S1 ∩ S2 := by ext f; simp [Kset, S1, S2]
      rw [heq]
      exact hS1.inter hS2
    have hequi : Equicontinuous (fun (f : Kset i) (y : Y i) ↦ (f : Y i →ᵇ ℝ) y) := by
      have huc : UniformContinuous cY := CompactSpace.uniformContinuous_of_continuous hcY
      intro y
      rw [Metric.equicontinuousAt_iff]
      intro ε' hε'
      obtain ⟨η, hη, hη_dist⟩ := Metric.uniformContinuous_iff.1 huc (ε' / 2) (half_pos hε')
      refine ⟨η, hη, fun y' hy' ⟨f, hf⟩ ↦ ?_⟩
      rw [Real.dist_eq]
      refine (hf.2 (ε' / 2) y y' fun y_minus ↦ ?_).trans_lt (half_lt_self hε')
      have hdist : dist (spliceCoord i y y_minus) (spliceCoord i y' y_minus) < η := by
        rw [dist_pi_lt_iff hη]
        intro j
        by_cases hji : j = i
        · subst hji; simpa [spliceCoord_self, dist_comm] using hy'
        · simpa [spliceCoord_of_ne hji] using hη
      exact (Real.dist_eq _ _ ▸ hη_dist hdist).le
    exact BoundedContinuousFunction.arzela_ascoli₂ (Set.Icc (-B) B) isCompact_Icc
      (Kset i) hclosed (fun f y hf ↦ hf.1 y) hequi
  have hpi_comp : IsCompact (Set.univ.pi Kset) := isCompact_univ_pi hK_comp
  obtain ⟨ψ_star, _, φ_sub, hsub_strict, hsub_tendsto⟩ :=
    hpi_comp.isSeqCompact (fun n ↦ fun i _ ↦ (hseq_prop n).2 i)
  have hZ_cont := continuous_gibbsZ hcY hε ν
  have hJ_cont := continuous_entropicDualLSEValue hcY hε ν
  have hZ_star : gibbsZ cY ε ν ψ_star = 1 := by
    have ht : Tendsto (fun k ↦ gibbsZ cY ε ν (seq (φ_sub k))) atTop
        (𝓝 (gibbsZ cY ε ν ψ_star)) :=
      hZ_cont.continuousAt.tendsto.comp hsub_tendsto
    have h1 : ∀ k, gibbsZ cY ε ν (seq (φ_sub k)) = 1 := fun k ↦ (hseq_prop (φ_sub k)).1
    simp_rw [h1] at ht
    exact (tendsto_const_nhds_iff.1 ht).symm
  let J : (∀ i, Y i →ᵇ ℝ) → ℝ := fun ψ ↦ entropicDualLSEValue cY ε ν (fun i y ↦ ψ i y)
  have hJ_mono_step : ∀ n : ℕ, J (seq n) ≤ J (seq (n + 1)) := fun n ↦ by
    have hsw := (softminSweepAux_monotone hcY hε ν (hseq_prop n).1 m).2
    have hcen := entropicDualLSEValue_centerBCF cY ε ν y₀ (softminSweep hcY hε ν (seq n))
      fun i ↦ ((softminSweep hcY hε ν (seq n) i).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [show seq (n + 1) = step (seq n) by simp [seq, Function.iterate_succ_apply']]
    dsimp only [J, step]
    rw [hcen]
    exact hsw
  have hJ_mono : Monotone (fun n ↦ J (seq n)) := monotone_nat_of_le_succ hJ_mono_step
  have hJ_step_eq : J (step ψ_star) = J ψ_star := by
    have h1 : Tendsto (fun k ↦ J (seq (φ_sub k))) atTop (𝓝 (J ψ_star)) :=
      hJ_cont.continuousAt.tendsto.comp hsub_tendsto
    have h2 : Tendsto (fun k ↦ J (step (seq (φ_sub k)))) atTop (𝓝 (J (step ψ_star))) :=
      (hJ_cont.comp hstep_cont).continuousAt.tendsto.comp hsub_tendsto
    have h3 : Tendsto (fun k ↦ J (seq (φ_sub (k + 1)))) atTop (𝓝 (J ψ_star)) :=
      h1.comp (tendsto_add_atTop_nat 1)
    have hle1 : J ψ_star ≤ J (step ψ_star) :=
      le_of_tendsto_of_tendsto' h1 h2 fun k ↦ by
        rw [← show seq (φ_sub k + 1) = step (seq (φ_sub k)) by
          simp [seq, Function.iterate_succ_apply']]
        exact hJ_mono (Nat.le_succ _)
    have hle2 : J (step ψ_star) ≤ J ψ_star :=
      le_of_tendsto_of_tendsto' h2 h3 fun k ↦ by
        rw [← show seq (φ_sub k + 1) = step (seq (φ_sub k)) by
          simp [seq, Function.iterate_succ_apply']]
        exact hJ_mono (Nat.succ_le_of_lt (hsub_strict (Nat.lt_succ_self k)))
    exact le_antisymm hle2 hle1
  have hJ_sweep_eq : J (softminSweep hcY hε ν ψ_star) = J ψ_star := by
    have hcen := entropicDualLSEValue_centerBCF cY ε ν y₀ (softminSweep hcY hε ν ψ_star)
      fun i ↦ ((softminSweep hcY hε ν ψ_star i).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    dsimp only [J, step] at hJ_step_eq
    change entropicDualLSEValue cY ε ν (fun i y ↦ softminSweep hcY hε ν ψ_star i y) = _
    rw [← hcen]
    exact hJ_step_eq
  have hae_aux : ∀ k : ℕ, k ≤ m → ∀ j : Fin m,
      (softminSweepAux hcY hε ν k ψ_star j : Y j → ℝ) =ᵐ[ν j] (ψ_star j : Y j → ℝ) := by
    intro k hk
    induction k with
    | zero => intro j; rfl
    | succ k ih =>
      have hk_lt : k < m := by omega
      have ihk := ih (by omega)
      have hZk : gibbsZ cY ε ν (softminSweepAux hcY hε ν k ψ_star) = 1 :=
        (softminSweepAux_monotone hcY hε ν hZ_star k).1
      have hJ_le_k : J ψ_star ≤ J (softminSweepAux hcY hε ν k ψ_star) :=
        (softminSweepAux_monotone hcY hε ν hZ_star k).2
      have hJ_k1_le :
          J (softminSweepAux hcY hε ν (k + 1) ψ_star) ≤ J (softminSweep hcY hε ν ψ_star) := by
        have hrem : ∀ n : ℕ, k + 1 + n ≤ m →
            J (softminSweepAux hcY hε ν (k + 1) ψ_star) ≤
              J (softminSweepAux hcY hε ν (k + 1 + n) ψ_star) := fun n ↦ by
          induction n with
          | zero => intro _; exact le_rfl
          | succ n ihn =>
            intro hn
            have hn_lt : k + 1 + n < m := by omega
            have hZ_n := (softminSweepAux_monotone hcY hε ν hZ_star (k + 1 + n)).1
            have hstep_n :=
              (entropicDualLSEValue_softminUpdate_step hcY hε ν ⟨k + 1 + n, hn_lt⟩ hZ_n).2
            refine (ihn (by omega)).trans ?_
            dsimp only [softminSweepAux]
            simp only [Nat.add_eq, hn_lt, ↓reduceDIte]
            exact hstep_n
        have hspec := hrem (m - (k + 1)) (by omega)
        rwa [Nat.add_sub_cancel' (by omega)] at hspec
      have hstep_eq := entropicDualLSEValue_softminUpdate_step hcY hε ν ⟨k, hk_lt⟩ hZk
      let η := softminSweepAux hcY hε ν k ψ_star
      let η' := softminUpdate hcY hε ν ⟨k, hk_lt⟩ η
      have hstep_le : J η ≤ J η' := hstep_eq.2
      have hJ_k1_eq : J η' = J η := by
        have h1 : softminSweepAux hcY hε ν (k + 1) ψ_star = η' := by
          dsimp only [softminSweepAux]
          exact dite_eq_left hk_lt
        rw [← h1] at hstep_le ⊢
        linarith
      have hint0 : ∫ x_i, (Real.exp (-((η' ⟨k, hk_lt⟩ x_i - η ⟨k, hk_lt⟩ x_i) / ε)) - 1 +
          (η' ⟨k, hk_lt⟩ x_i - η ⟨k, hk_lt⟩ x_i) / ε) ∂ν ⟨k, hk_lt⟩ = 0 := by
        have hstep1 := hstep_eq.1
        change (J η' - J η) / ε = _ at hstep1
        rw [← hstep1, hJ_k1_eq, sub_self, zero_div]
      let g : Y ⟨k, hk_lt⟩ → ℝ := fun x_i ↦ (η' ⟨k, hk_lt⟩ x_i - η ⟨k, hk_lt⟩ x_i) / ε
      have hg_cont : Continuous g :=
        ((η' ⟨k, hk_lt⟩).continuous.sub (η ⟨k, hk_lt⟩).continuous).div_const ε
      have hfn_int : Integrable (fun x_i ↦ Real.exp (-g x_i) - 1 + g x_i) (ν ⟨k, hk_lt⟩) :=
        (((Real.continuous_exp.comp hg_cont.neg).sub continuous_const).add
          hg_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hae0 : (fun x_i ↦ Real.exp (-g x_i) - 1 + g x_i) =ᵐ[ν ⟨k, hk_lt⟩] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun x_i ↦ by
          change (0 : ℝ) ≤ Real.exp (-g x_i) - 1 + g x_i
          linarith [Real.add_one_le_exp (-g x_i)]) hfn_int).1 hint0
      have hae_g0 :
          (η' ⟨k, hk_lt⟩ : Y ⟨k, hk_lt⟩ → ℝ) =ᵐ[ν ⟨k, hk_lt⟩]
            (η ⟨k, hk_lt⟩ : Y ⟨k, hk_lt⟩ → ℝ) := by
        filter_upwards [hae0] with x_i hx_i
        have hg0 : g x_i = 0 := by
          by_contra hne
          have hlt := Real.add_one_lt_exp (neg_ne_zero.2 hne)
          have hx0 : Real.exp (-g x_i) - 1 + g x_i = 0 := hx_i
          linarith
        have hsub0 : η' ⟨k, hk_lt⟩ x_i - η ⟨k, hk_lt⟩ x_i = 0 := by
          dsimp only [g] at hg0
          exact (div_eq_zero_iff.1 hg0).resolve_right hε.ne'
        linarith
      intro j
      dsimp only [softminSweepAux]
      rw [dite_eq_left hk_lt]
      change (η' j : Y j → ℝ) =ᵐ[ν j] (ψ_star j : Y j → ℝ)
      by_cases hjk : j = ⟨k, hk_lt⟩
      · subst hjk
        exact hae_g0.trans (ihk ⟨k, hk_lt⟩)
      · have : η' j = η j := Function.update_of_ne hjk _ _
        rw [this]
        exact ihk j
  have hstar_ae : ∀ i : Fin m, (ψ_star i : Y i → ℝ) =ᵐ[ν i] softminFun cY ε ν ψ_star i := by
    intro i
    have hη := softminSweepAux_coord_lt hcY hε ν ψ_star le_rfl i.2
    have h1 := (hae_aux m le_rfl i).symm
    change (ψ_star i : Y i → ℝ) =ᵐ[ν i] (softminSweepAux hcY hε ν m ψ_star i : Y i → ℝ) at h1
    rw [hη] at h1
    change (ψ_star i : Y i → ℝ) =ᵐ[ν i]
      softminFun cY ε ν (softminSweepAux hcY hε ν i.1 ψ_star) i at h1
    have hcongr :
        softminFun cY ε ν (softminSweepAux hcY hε ν i.1 ψ_star) i =
          softminFun cY ε ν ψ_star i :=
      funext fun x_i ↦ softminFun_congr_ae cY ε ν (hae_aux i.1 i.2.le) i x_i
    rwa [hcongr] at h1
  let φ : ∀ i, Y i →ᵇ ℝ := fun i ↦ softminBCF hcY hε ν ψ_star i
  have hφ_ae : ∀ j : Fin m, (φ j : Y j → ℝ) =ᵐ[ν j] (ψ_star j : Y j → ℝ) := fun j ↦ by
    change softminFun cY ε ν ψ_star j =ᵐ[ν j] (ψ_star j : Y j → ℝ)
    exact (hstar_ae j).symm
  have hφ_eq : ∀ i y_i, φ i y_i = softminFun cY ε ν φ i y_i := fun i y_i ↦ by
    change softminFun cY ε ν ψ_star i y_i = softminFun cY ε ν φ i y_i
    exact (softminFun_congr_ae cY ε ν hφ_ae i y_i).symm
  have hschr : IsSchroedingerPotential cY ε ν (fun i y ↦ φ i y) :=
    (isSchroedingerPotential_iff_schroedingerSystem_of_continuousOn
      (K := fun _ ↦ Set.univ) (fun _ ↦ isCompact_univ) (fun _ ↦ by simp)
      hcY.continuousOn hε (fun i ↦ (φ i).continuous.measurable)).2
      (fun i ↦ ae_of_all _ fun y_i ↦ hφ_eq i y_i)
  exact ⟨φ, hschr, hφ_eq⟩

end SinkhornIteration

end Papers.arxiv_2307_03023
