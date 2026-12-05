/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matilde Lalin, Anwesh Ray, "On the
   distribution of eigenvalues in families of Cayley graphs", arXiv:2303.11822,
   https://arxiv.org/abs/2303.11822, DOI: https://doi.org/10.1007/s40879-024-00763-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.EquilibriumArcsine

/-!
# Arcsine Convolution Density and Half-Box Cosine Volume Formula

This module formalizes the half-open unit cube slice $B_k = [0, 1/2)^k$, the cosine-sum regions
$B_k(I) = \{x \in B_k \mid \sum_{i=1}^k \cos(2\pi x_i) \in I\}$, the $k$-fold convolution
$\delta^{(k)}$ of the normalized arcsine density $\delta(u) = (\pi \sqrt{1 - u^2})^{-1}$ on
$(-1, 1)$, and the volume formula $\mathrm{Vol}(B_k(I)) = 2^{-k} \int_c^d \delta^{(k)}(u)\,du$.

## Main declarations

* `halfBox`: the half-open cube $B_k = [0, 1/2)^k \subset \mathbb{R}^k$ with volume $2^{-k}$.
* `halfBoxInterval`: the cosine-sum region $B_k(I) \subseteq B_k$.
* `deltaConvENN`, `deltaConv`: the extended-nonnegative and real $k$-fold arcsine convolution
  density $\delta^{(k)}(u)$, shown equal pointwise everywhere for $k \ge 1$ to the
  $(k-1)$-fold Lebesgue integral over $[-1, 1]^{k-1}$ (`deltaConv_eq_integral`).
* `integrable_deltaConv`, `integral_deltaConv_eq_one`: global integrability and unit total
  mass of $\delta^{(k)}$ for every $k \ge 1$ (including $k = 2$, despite the integrable
  logarithmic singularity of $\delta^{(2)}$ at $u = 0$).
* `volume_halfBoxInterval`, `volume_halfBoxInterval_Icc`: general measurable-set and closed-interval
  volume identity $\mathrm{Vol}(B_k([c, d])) = 2^{-k} \int_c^d \delta^{(k)}(u)\,du$.

## Source correspondence

Corresponds to `main.tex` Sections 1.1 and 3:
* Definition of $\delta(u)$ and $\delta^{(k)}(u)$ (Section 1.1 and Section 3).
* Definition of $B_k$, $B_k(I)$ (equation (3.5)), and Lemma 3.1
  (generalized from $[c, d] \subseteq [-k, k]$ to all real $c \le d$).

## Formalization notes

The statement of Lemma 3.1 is formalized directly (and generalized to all real $c \le d$); our
proof bypasses the Jacobian change-of-variables calculation (and avoids the `u_r` index typo in
its display) via a measure pushforward bridge
`(2 • volume.restrict [0, 1/2)).map (x ↦ cos(2π x)) = equilibriumArcsineMeasure` and Tonelli's
theorem in `ℝ≥0∞`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2303_11822

/-! ### 1. Half-Box `B_k` and Cosine-Sum Region `B_k(I)` -/

section HalfBox

/-- The half-open `k`-dimensional box `B_k = [0, 1 / 2)^k ⊂ ℝ^k`. -/
noncomputable def halfBox (k : ℕ) : Set (Fin k → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) (1 / 2)

/-- Definitional unfolding of `halfBox`. -/
lemma halfBox_def (k : ℕ) :
    halfBox k = Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) (1 / 2) := rfl

/-- Membership characterization for `halfBox`. -/
@[simp, grind =]
theorem mem_halfBox_iff (k : ℕ) (x : Fin k → ℝ) :
    x ∈ halfBox k ↔ ∀ i : Fin k, 0 ≤ x i ∧ x i < 1 / 2 := by
  simp [halfBox_def]

/-- `halfBox k` is Borel measurable. -/
theorem measurableSet_halfBox (k : ℕ) : MeasurableSet (halfBox k) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

/-- The extended Lebesgue volume of `halfBox k` is `(2 : ℝ≥0∞)⁻¹ ^ k`. -/
theorem volume_halfBox_enn (k : ℕ) : volume (halfBox k) = (2 : ℝ≥0∞)⁻¹ ^ k := by
  rw [halfBox_def, volume_pi_pi]
  simp [Real.volume_Ico]

/-- The real Lebesgue volume of `halfBox k` is `(2 : ℝ)⁻¹ ^ k`. -/
theorem volume_real_halfBox (k : ℕ) : volume.real (halfBox k) = (2 : ℝ)⁻¹ ^ k := by
  rw [measureReal_def, volume_halfBox_enn, ENNReal.toReal_pow, ENNReal.toReal_inv]
  norm_num

/-- The cosine-sum subset `B_k(I) = {x ∈ B_k | ∑ i, cos(2π x i) ∈ I}`. -/
noncomputable def halfBoxInterval (k : ℕ) (I : Set ℝ) : Set (Fin k → ℝ) :=
  {x ∈ halfBox k | (∑ i : Fin k, Real.cos (2 * Real.pi * x i)) ∈ I}

/-- Definitional unfolding of `halfBoxInterval`. -/
lemma halfBoxInterval_def (k : ℕ) (I : Set ℝ) :
    halfBoxInterval k I = {x ∈ halfBox k | (∑ i : Fin k, Real.cos (2 * Real.pi * x i)) ∈ I} :=
  rfl

/-- Membership characterization for `halfBoxInterval`. -/
@[simp, grind =]
theorem mem_halfBoxInterval_iff (k : ℕ) (I : Set ℝ) (x : Fin k → ℝ) :
    x ∈ halfBoxInterval k I ↔ x ∈ halfBox k ∧ (∑ i : Fin k, Real.cos (2 * Real.pi * x i)) ∈ I :=
  Iff.rfl

/-- Inclusion of `halfBoxInterval k I` into `halfBox k`. -/
theorem halfBoxInterval_subset_halfBox (k : ℕ) (I : Set ℝ) :
    halfBoxInterval k I ⊆ halfBox k :=
  fun _ hx ↦ hx.1

/-- Monotonicity of `halfBoxInterval k` in the target set `I`. -/
theorem halfBoxInterval_mono (k : ℕ) {I J : Set ℝ} (hIJ : I ⊆ J) :
    halfBoxInterval k I ⊆ halfBoxInterval k J :=
  fun _ hx ↦ ⟨hx.1, hIJ hx.2⟩

/-- Measurability of `halfBoxInterval k I` when `I` is measurable. -/
theorem measurableSet_halfBoxInterval (k : ℕ) {I : Set ℝ} (hI : MeasurableSet I) :
    MeasurableSet (halfBoxInterval k I) := by
  have hcos : Measurable (fun x : Fin k → ℝ ↦ ∑ i : Fin k, Real.cos (2 * Real.pi * x i)) :=
    Finset.measurable_sum _ fun i _ ↦
      Real.measurable_cos.comp (measurable_const.mul (measurable_pi_apply i))
  exact (measurableSet_halfBox k).inter (hI.preimage hcos)

/-- Real volume of `halfBoxInterval k I` is at most `(2 : ℝ)⁻¹ ^ k`. -/
theorem volume_real_halfBoxInterval_le (k : ℕ) (I : Set ℝ) :
    volume.real (halfBoxInterval k I) ≤ (2 : ℝ)⁻¹ ^ k := by
  calc volume.real (halfBoxInterval k I)
      ≤ volume.real (halfBox k) := by
        gcongr
        · exact ((volume_halfBox_enn k).trans_lt (ENNReal.pow_lt_top (by simp))).ne
        · exact halfBoxInterval_subset_halfBox k I
    _ = (2 : ℝ)⁻¹ ^ k := volume_real_halfBox k

end HalfBox

/-! ### 2. Normalized Arcsine Density and `k`-Fold Convolution `δ^(k)` -/

section ArcsineDensity

/-- Equivalence between `ProbabilityTheory.equilibriumArcsineDensity` and the piecewise
definition `(π * √(1 - u ^ 2))⁻¹` on `(-1, 1)` and `0` elsewhere. -/
theorem equilibriumArcsineDensity_eq_ite (u : ℝ) :
    ProbabilityTheory.equilibriumArcsineDensity u =
      if u ∈ Set.Ioo (-1 : ℝ) 1 then (Real.pi * Real.sqrt (1 - u ^ 2))⁻¹ else 0 := by
  split_ifs with hu
  · exact ProbabilityTheory.equilibriumArcsineDensity_def u
  · have habs : 1 ≤ |u| := by
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hu
      rcases hu with hlo | hhi
      · exact (le_neg.mpr hlo).trans (neg_le_abs u)
      · exact hhi.trans (le_abs_self u)
    exact ProbabilityTheory.equilibriumArcsineDensity_eq_zero_of_one_le_abs habs

private noncomputable def deltaENN (u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (ProbabilityTheory.equilibriumArcsineDensity u)

private lemma measurable_deltaENN : Measurable deltaENN :=
  ProbabilityTheory.measurable_equilibriumArcsineDensity.ennreal_ofReal

private lemma deltaENN_eq_zero_of_notMem_Ioc {u : ℝ} (hu : u ∉ Set.Ioc (-1 : ℝ) 1) :
    deltaENN u = 0 := by
  have habs : 1 ≤ |u| := by
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hu
    rcases hu with hlo | hhi
    · exact (le_neg.mpr hlo).trans (neg_le_abs u)
    · exact hhi.le.trans (le_abs_self u)
  rw [deltaENN, ProbabilityTheory.equilibriumArcsineDensity_eq_zero_of_one_le_abs habs,
    ENNReal.ofReal_zero]

/-- Extended-nonnegative `k`-fold convolution `δ^(k)(u)` integrated over `[-1, 1]^(k - 1)`
(`0` when `k = 0`). -/
noncomputable def deltaConvENN (k : ℕ) (u : ℝ) : ℝ≥0∞ :=
  if k = 0 then 0
  else
    ∫⁻ v : Fin (k - 1) → ℝ,
      (∏ i : Fin (k - 1),
        ENNReal.ofReal (ProbabilityTheory.equilibriumArcsineDensity (v i))) *
        ENNReal.ofReal
          (ProbabilityTheory.equilibriumArcsineDensity (u - ∑ i : Fin (k - 1), v i))
      ∂(Measure.pi fun _ : Fin (k - 1) ↦ volume.restrict (Set.Icc (-1 : ℝ) 1))

/-- Definitional unfolding of `deltaConvENN`. -/
lemma deltaConvENN_def (k : ℕ) (u : ℝ) :
    deltaConvENN k u =
      if k = 0 then 0
      else
        ∫⁻ v : Fin (k - 1) → ℝ,
          (∏ i : Fin (k - 1),
            ENNReal.ofReal (ProbabilityTheory.equilibriumArcsineDensity (v i))) *
            ENNReal.ofReal
              (ProbabilityTheory.equilibriumArcsineDensity (u - ∑ i : Fin (k - 1), v i))
          ∂(Measure.pi fun _ : Fin (k - 1) ↦ volume.restrict (Set.Icc (-1 : ℝ) 1)) := rfl

/-- Real-valued `k`-fold convolution density `δ^(k)(u)` (`(deltaConvENN k u).toReal`). -/
noncomputable def deltaConv (k : ℕ) (u : ℝ) : ℝ :=
  (deltaConvENN k u).toReal

/-- Definitional unfolding of `deltaConv`. -/
lemma deltaConv_def (k : ℕ) (u : ℝ) :
    deltaConv k u = (deltaConvENN k u).toReal := rfl

/-- `deltaConv k u` is always nonnegative. -/
theorem deltaConv_nonneg (k : ℕ) (u : ℝ) : 0 ≤ deltaConv k u :=
  ENNReal.toReal_nonneg

/-- At `k = 1`, `deltaConvENN 1 u` is `ENNReal.ofReal (equilibriumArcsineDensity u)`. -/
@[simp]
theorem deltaConvENN_one (u : ℝ) :
    deltaConvENN 1 u = ENNReal.ofReal (ProbabilityTheory.equilibriumArcsineDensity u) := by
  simp only [deltaConvENN_def, Nat.one_ne_zero, ↓reduceIte]
  have hconst :
      (fun _ : Fin 0 → ℝ ↦
        ENNReal.ofReal (ProbabilityTheory.equilibriumArcsineDensity u)) =
      fun v : Fin 0 → ℝ ↦
        (∏ i : Fin 0, ENNReal.ofReal (ProbabilityTheory.equilibriumArcsineDensity (v i))) *
          ENNReal.ofReal
            (ProbabilityTheory.equilibriumArcsineDensity (u - ∑ i : Fin 0, v i)) := by
    ext v; simp
  change (∫⁻ v : Fin 0 → ℝ,
    (∏ i : Fin 0, ENNReal.ofReal (ProbabilityTheory.equilibriumArcsineDensity (v i))) *
      ENNReal.ofReal
        (ProbabilityTheory.equilibriumArcsineDensity (u - ∑ i : Fin 0, v i))
    ∂(Measure.pi fun _ : Fin 0 ↦ volume.restrict (Set.Icc (-1 : ℝ) 1))) = _
  rw [← hconst, Measure.pi_of_empty, lintegral_const, measure_univ, mul_one]

/-- At `k = 1`, `deltaConv 1 u` coincides with `ProbabilityTheory.equilibriumArcsineDensity u`. -/
@[simp]
theorem deltaConv_one (u : ℝ) :
    deltaConv 1 u = ProbabilityTheory.equilibriumArcsineDensity u := by
  rw [deltaConv_def, deltaConvENN_one,
    ENNReal.toReal_ofReal (ProbabilityTheory.equilibriumArcsineDensity_nonneg u)]

/-- Measurability of `deltaConvENN k`. -/
theorem measurable_deltaConvENN (k : ℕ) : Measurable (deltaConvENN k) := by
  by_cases hk : k = 0
  · subst hk
    have h0 : deltaConvENN 0 = fun _ ↦ 0 := by ext u; simp [deltaConvENN_def]
    rw [h0]
    exact measurable_const
  · have hmeas :
        Measurable fun p : ℝ × (Fin (k - 1) → ℝ) ↦
          (∏ i : Fin (k - 1), deltaENN (p.2 i)) *
            deltaENN (p.1 - ∑ i : Fin (k - 1), p.2 i) := by
      refine (Finset.measurable_prod _ fun i _ ↦ ?_).mul ?_
      · exact measurable_deltaENN.comp ((measurable_pi_apply i).comp measurable_snd)
      · refine measurable_deltaENN.comp (measurable_fst.sub ?_)
        exact Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp measurable_snd
    have : deltaConvENN k = fun u : ℝ ↦
        ∫⁻ v : Fin (k - 1) → ℝ,
          (∏ i : Fin (k - 1), deltaENN (v i)) * deltaENN (u - ∑ i : Fin (k - 1), v i)
          ∂(Measure.pi fun _ : Fin (k - 1) ↦ volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
      ext u; simp [deltaConvENN_def, hk, deltaENN]
    rw [this]
    exact hmeas.lintegral_prod_right

/-- Measurability of `deltaConv k`. -/
theorem measurable_deltaConv (k : ℕ) : Measurable (deltaConv k) :=
  (measurable_deltaConvENN k).ennreal_toReal

/-- Pointwise identity relating `deltaConv k u` (for `1 ≤ k`) to the real Bochner Lebesgue
integral over `[-1, 1]^(k - 1)` (with both sides equal to `0` at any divergence point such as
`k = 2, u = 0`). -/
theorem deltaConv_eq_integral (k : ℕ) (hk : 1 ≤ k) (u : ℝ) :
    deltaConv k u =
      ∫ v : Fin (k - 1) → ℝ,
        (∏ i : Fin (k - 1), ProbabilityTheory.equilibriumArcsineDensity (v i)) *
          ProbabilityTheory.equilibriumArcsineDensity (u - ∑ i : Fin (k - 1), v i)
        ∂(Measure.pi fun _ : Fin (k - 1) ↦ volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  let δ := ProbabilityTheory.equilibriumArcsineDensity
  let μ : Measure (Fin (k - 1) → ℝ) :=
    Measure.pi fun _ : Fin (k - 1) ↦ volume.restrict (Set.Icc (-1 : ℝ) 1)
  let g : (Fin (k - 1) → ℝ) → ℝ := fun v ↦ (∏ i : Fin (k - 1), δ (v i)) * δ (u - ∑ i, v i)
  have hg_nonneg : ∀ v, 0 ≤ g v := fun v ↦
    mul_nonneg (Finset.prod_nonneg fun i _ ↦ ProbabilityTheory.equilibriumArcsineDensity_nonneg _)
      (ProbabilityTheory.equilibriumArcsineDensity_nonneg _)
  have hg_meas : Measurable g := by
    refine (Finset.measurable_prod _ fun i _ ↦ ?_).mul ?_
    · exact ProbabilityTheory.measurable_equilibriumArcsineDensity.comp (measurable_pi_apply i)
    · exact ProbabilityTheory.measurable_equilibriumArcsineDensity.comp
        (measurable_const.sub (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i))
  have hofReal : ∀ v, ENNReal.ofReal (g v) =
      (∏ i : Fin (k - 1), ENNReal.ofReal (δ (v i))) *
        ENNReal.ofReal (δ (u - ∑ i : Fin (k - 1), v i)) := fun v ↦ by
    dsimp only [g]
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦
      ProbabilityTheory.equilibriumArcsineDensity_nonneg _),
      ENNReal.ofReal_prod_of_nonneg fun _ _ ↦
        ProbabilityTheory.equilibriumArcsineDensity_nonneg _]
  have hdelta_eq : deltaConvENN k u = ∫⁻ v, ENNReal.ofReal (g v) ∂μ := by
    simp only [deltaConvENN_def, show k ≠ 0 by omega, ↓reduceIte]
    exact lintegral_congr fun v ↦ (hofReal v).symm
  rw [deltaConv_def, hdelta_eq]
  by_cases htop : (∫⁻ v, ENNReal.ofReal (g v) ∂μ) = ⊤
  · have hnot : ¬ Integrable g μ := by
      intro hgi
      have hfin : (∫⁻ v, ENNReal.ofReal (g v) ∂μ) < ⊤ :=
        (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg_nonneg)).mp hgi.2
      exact htop.not_lt hfin
    rw [htop, ENNReal.toReal_top, integral_undef hnot]
  · have hfin : (∫⁻ v, ENNReal.ofReal (g v) ∂μ) < ⊤ := lt_top_iff_ne_top.mpr htop
    rw [← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nonneg)
      hg_meas.aestronglyMeasurable]

end ArcsineDensity

/-! ### 3. Product-Measure Tonelli Bridge and Lemma 3.1 Volume Computation -/

section VolumeFormula

private lemma equilibriumArcsineMeasure_eq_withDensity_Icc :
    (volume.restrict (Set.Icc (-1 : ℝ) 1)).withDensity deltaENN =
      ProbabilityTheory.equilibriumArcsineMeasure := by
  rw [ProbabilityTheory.equilibriumArcsineMeasure_eq_withDensity,
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (a := (-1 : ℝ)) (b := 1)).symm]
  rfl

private lemma equilibriumArcsineMeasure_eq_withDensity_volume :
    volume.withDensity deltaENN = ProbabilityTheory.equilibriumArcsineMeasure := by
  rw [← equilibriumArcsineMeasure_eq_withDensity_Icc,
    ← withDensity_indicator measurableSet_Icc]
  congr 1
  ext x
  by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
  · simp [hx]
  · have hx_ioc : x ∉ Set.Ioc (-1 : ℝ) 1 := fun h ↦ hx (Set.Ioc_subset_Icc_self h)
    simp [hx, deltaENN_eq_zero_of_notMem_Ioc hx_ioc]

private lemma lintegral_prod_deltaENN_eq (m : ℕ) (F : (Fin m → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ v : Fin m → ℝ, (∏ i : Fin m, deltaENN (v i)) * F v
        ∂(Measure.pi fun _ : Fin m ↦ volume.restrict (Set.Icc (-1 : ℝ) 1)) =
      ∫⁻ v : Fin m → ℝ, F v
        ∂(Measure.pi fun _ : Fin m ↦ ProbabilityTheory.equilibriumArcsineMeasure) := by
  induction m with
  | zero =>
    have hsub1 : (fun v : Fin 0 → ℝ ↦ (∏ i : Fin 0, deltaENN (v i)) * F v) =
        fun _ ↦ F isEmptyElim := by
      ext v
      rw [Subsingleton.elim v isEmptyElim]
      simp
    have hsub2 : F = fun _ ↦ F isEmptyElim := by
      ext v
      rw [Subsingleton.elim v isEmptyElim]
    rw [hsub1]
    conv_rhs => rw [hsub2]
    simp
  | succ m ih =>
    let ν : Measure ℝ := volume.restrict (Set.Icc (-1 : ℝ) 1)
    let μ := ProbabilityTheory.equilibriumArcsineMeasure
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    have hmpν : MeasurePreserving e (ν.prod (Measure.pi fun _ : Fin m ↦ ν))
        (Measure.pi fun _ : Fin (m + 1) ↦ ν) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν) 0).symm
    have hmpμ : MeasurePreserving e (μ.prod (Measure.pi fun _ : Fin m ↦ μ))
        (Measure.pi fun _ : Fin (m + 1) ↦ μ) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) 0).symm
    have he_apply : ∀ (x : ℝ) (w : Fin m → ℝ), e (x, w) = Fin.insertNth 0 x w := fun _ _ ↦ rfl
    have hLHS_comp :
        ∫⁻ v : Fin (m + 1) → ℝ, (∏ i : Fin (m + 1), deltaENN (v i)) * F v
            ∂(Measure.pi fun _ : Fin (m + 1) ↦ ν) =
          ∫⁻ p : ℝ × (Fin m → ℝ),
            deltaENN p.1 * ((∏ j : Fin m, deltaENN (p.2 j)) * F (Fin.insertNth 0 p.1 p.2))
            ∂(ν.prod (Measure.pi fun _ : Fin m ↦ ν)) := by
      rw [← hmpν.lintegral_comp_emb e.measurableEmbedding]
      refine lintegral_congr fun p ↦ ?_
      rw [he_apply p.1 p.2, Fin.prod_univ_succAbove _ 0]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_assoc]
    have hRHS_comp :
        ∫⁻ v : Fin (m + 1) → ℝ, F v ∂(Measure.pi fun _ : Fin (m + 1) ↦ μ) =
          ∫⁻ p : ℝ × (Fin m → ℝ), F (Fin.insertNth 0 p.1 p.2)
            ∂(μ.prod (Measure.pi fun _ : Fin m ↦ μ)) := by
      rw [← hmpμ.lintegral_comp_emb e.measurableEmbedding]
      rfl
    have hmeas_int : Measurable fun p : ℝ × (Fin m → ℝ) ↦
        deltaENN p.1 * ((∏ j : Fin m, deltaENN (p.2 j)) * F (Fin.insertNth 0 p.1 p.2)) := by
      refine (measurable_deltaENN.comp measurable_fst).mul
        ((Finset.measurable_prod _ fun j _ ↦
          measurable_deltaENN.comp ((measurable_pi_apply j).comp measurable_snd)).mul ?_)
      exact hF.comp e.measurable
    have hmeas_Fcomp : Measurable fun p : ℝ × (Fin m → ℝ) ↦ F (Fin.insertNth 0 p.1 p.2) :=
      hF.comp e.measurable
    rw [hLHS_comp, hRHS_comp, lintegral_prod _ hmeas_int.aemeasurable,
      lintegral_prod _ hmeas_Fcomp.aemeasurable]
    have hinner : ∀ x : ℝ,
        ∫⁻ w : Fin m → ℝ, deltaENN x * ((∏ j : Fin m, deltaENN (w j)) * F (Fin.insertNth 0 x w))
            ∂(Measure.pi fun _ : Fin m ↦ ν) =
          deltaENN x *
            ∫⁻ w : Fin m → ℝ, F (Fin.insertNth 0 x w) ∂(Measure.pi fun _ : Fin m ↦ μ) := by
      intro x
      have hmeas_w : Measurable fun w : Fin m → ℝ ↦
          (∏ j : Fin m, deltaENN (w j)) * F (Fin.insertNth 0 x w) := by
        refine (Finset.measurable_prod _ fun j _ ↦
          measurable_deltaENN.comp (measurable_pi_apply j)).mul ?_
        exact hF.comp (e.measurable.comp measurable_prodMk_left)
      rw [lintegral_const_mul _ hmeas_w]
      congr 1
      exact ih (fun w ↦ F (Fin.insertNth 0 x w))
        (hF.comp (e.measurable.comp measurable_prodMk_left))
    simp_rw [hinner]
    have hmeas_outer : Measurable fun x : ℝ ↦
        ∫⁻ w : Fin m → ℝ, F (Fin.insertNth 0 x w) ∂(Measure.pi fun _ : Fin m ↦ μ) :=
      hmeas_Fcomp.lintegral_prod_right
    have houter : ∀ g : ℝ → ℝ≥0∞, Measurable g →
        (∫⁻ x : ℝ, deltaENN x * g x ∂ν) = ∫⁻ x : ℝ, g x ∂μ := fun g hg ↦ by
      dsimp only [μ]
      rw [← equilibriumArcsineMeasure_eq_withDensity_Icc,
        lintegral_withDensity_eq_lintegral_mul ν measurable_deltaENN hg]
      rfl
    exact houter _ hmeas_outer

private lemma setLIntegral_deltaConvENN_eq (k : ℕ) (hk : 1 ≤ k) {I : Set ℝ}
    (hI : MeasurableSet I) :
    ∫⁻ u in I, deltaConvENN k u =
      (Measure.pi fun _ : Fin k ↦ ProbabilityTheory.equilibriumArcsineMeasure)
        {u : Fin k → ℝ | (∑ i : Fin k, u i) ∈ I} := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let μ := ProbabilityTheory.equilibriumArcsineMeasure
  have hdelta_eq : ∀ u : ℝ, deltaConvENN (m + 1) u =
      ∫⁻ v : Fin m → ℝ, deltaENN (u - ∑ j : Fin m, v j) ∂(Measure.pi fun _ : Fin m ↦ μ) := by
    intro u
    simp only [deltaConvENN_def, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
    have hFu : Measurable fun v : Fin m → ℝ ↦ deltaENN (u - ∑ j : Fin m, v j) :=
      measurable_deltaENN.comp (measurable_const.sub (Finset.measurable_sum _ fun j _ ↦
        measurable_pi_apply j))
    exact lintegral_prod_deltaENN_eq m (fun v ↦ deltaENN (u - ∑ j : Fin m, v j)) hFu
  have hmeas_ind : Measurable (fun u : ℝ ↦ I.indicator (1 : ℝ → ℝ≥0∞) u) :=
    measurable_one.indicator hI
  have hLHS :
      ∫⁻ u in I, deltaConvENN (m + 1) u =
        ∫⁻ u : ℝ, ∫⁻ v : Fin m → ℝ,
          I.indicator (1 : ℝ → ℝ≥0∞) u * deltaENN (u - ∑ j : Fin m, v j)
          ∂(Measure.pi fun _ : Fin m ↦ μ) ∂volume := by
    rw [← lintegral_indicator hI]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ I <;> simp [hu, hdelta_eq u]
  have hmeas_prod :
      Measurable fun p : ℝ × (Fin m → ℝ) ↦
        I.indicator (1 : ℝ → ℝ≥0∞) p.1 * deltaENN (p.1 - ∑ j : Fin m, p.2 j) := by
    refine (hmeas_ind.comp measurable_fst).mul ?_
    exact measurable_deltaENN.comp (measurable_fst.sub
      (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_snd))
  rw [hLHS, lintegral_lintegral_swap hmeas_prod.aemeasurable]
  have htrans : ∀ v : Fin m → ℝ,
      (∫⁻ u : ℝ, I.indicator (1 : ℝ → ℝ≥0∞) u * deltaENN (u - ∑ j : Fin m, v j) ∂volume) =
        ∫⁻ w : ℝ, I.indicator (1 : ℝ → ℝ≥0∞) (w + ∑ j : Fin m, v j) ∂μ := by
    intro v
    set s : ℝ := ∑ j : Fin m, v j
    have hshift :
        (∫⁻ u : ℝ, I.indicator (1 : ℝ → ℝ≥0∞) u * deltaENN (u - s) ∂volume) =
          ∫⁻ w : ℝ, I.indicator (1 : ℝ → ℝ≥0∞) (w + s) * deltaENN w ∂volume := by
      rw [← lintegral_add_right_eq_self
        (fun w : ℝ ↦ I.indicator (1 : ℝ → ℝ≥0∞) (w + s) * deltaENN w) (-s)]
      refine lintegral_congr fun u ↦ ?_
      simp [sub_eq_add_neg, add_assoc]
    rw [hshift]
    have hmeas_Is : Measurable fun w : ℝ ↦ I.indicator (1 : ℝ → ℝ≥0∞) (w + s) :=
      hmeas_ind.comp (measurable_id.add_const s)
    dsimp only [μ]
    rw [← equilibriumArcsineMeasure_eq_withDensity_volume,
      lintegral_withDensity_eq_lintegral_mul volume measurable_deltaENN hmeas_Is]
    refine lintegral_congr fun w ↦ ?_
    simp [mul_comm]
  simp_rw [htrans]
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
  have hmpμ : MeasurePreserving e (μ.prod (Measure.pi fun _ : Fin m ↦ μ))
      (Measure.pi fun _ : Fin (m + 1) ↦ μ) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) 0).symm
  let F : (Fin m → ℝ) → ℝ → ℝ≥0∞ := fun v w ↦ I.indicator (1 : ℝ → ℝ≥0∞) (w + ∑ j : Fin m, v j)
  have hmeas_F : Measurable (Function.uncurry F) :=
    hmeas_ind.comp (measurable_snd.add
      (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_fst))
  change (∫⁻ v : Fin m → ℝ, ∫⁻ w : ℝ, F v w ∂μ ∂(Measure.pi fun _ : Fin m ↦ μ)) = _
  rw [lintegral_lintegral_symm hmeas_F.aemeasurable]
  have hmeas_set : MeasurableSet {u : Fin (m + 1) → ℝ | (∑ i : Fin (m + 1), u i) ∈ I} :=
    hI.preimage (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
  rw [← lintegral_indicator_one hmeas_set, ← hmpμ.lintegral_comp_emb e.measurableEmbedding]
  refine lintegral_congr fun p ↦ ?_
  have hsum : (∑ i : Fin (m + 1), e p i) = p.1 + ∑ j : Fin m, p.2 j := by
    change (∑ i : Fin (m + 1), Fin.insertNth 0 p.1 p.2 i) = _
    rw [Fin.sum_univ_succAbove _ 0]
    simp
  dsimp only [F]
  by_cases h : p.1 + ∑ j : Fin m, p.2 j ∈ I <;> simp [h, hsum]

private lemma equilibriumArcsineMeasure_eq_map_cos :
    ProbabilityTheory.equilibriumArcsineMeasure =
      ((2 : ℝ≥0∞) • volume.restrict (Set.Ico (0 : ℝ) (1 / 2))).map
        (fun x : ℝ ↦ Real.cos (2 * Real.pi * x)) := by
  let φ : ℝ → ℝ := fun x ↦ Real.cos (2 * Real.pi * x)
  let ν₀ : Measure ℝ := (2 : ℝ≥0∞) • volume.restrict (Set.Ico (0 : ℝ) (1 / 2))
  have hφ_cont : Continuous φ := by fun_prop
  have hν₀_univ : ν₀ Set.univ = 1 := by
    simp only [ν₀, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, Real.volume_Ico, sub_zero, one_div, ENNReal.ofReal_inv_of_pos two_pos]
    norm_num
    exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
  have hfin_ν₀ : IsFiniteMeasure ν₀ := ⟨by rw [hν₀_univ]; exact ENNReal.one_lt_top⟩
  have hfin_map : IsFiniteMeasure (ν₀.map φ) := Measure.isFiniteMeasure_map _ _
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  rw [integral_map hφ_cont.aemeasurable f.continuous.aestronglyMeasurable,
    ProbabilityTheory.integral_equilibriumArcsineMeasure_eq_integral_cos]
  have hν₀_int : ∫ x, f (φ x) ∂ν₀ = 2 * ∫ x in (0 : ℝ)..(1 / 2), f (φ x) := by
    rw [integral_smul_measure, ENNReal.toReal_ofNat, smul_eq_mul,
      Measure.restrict_congr_set Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hscale := intervalIntegral.integral_comp_mul_left (fun θ ↦ f (Real.cos θ))
    (by positivity : (2 * Real.pi) ≠ 0) (a := (0 : ℝ)) (b := 1 / 2)
  rw [mul_zero, show (2 * Real.pi) * (1 / 2 : ℝ) = Real.pi by ring] at hscale
  calc Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ)
      = 2 * ((2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ)) := by
        rw [smul_eq_mul, mul_inv]; ring
    _ = 2 * ∫ x in (0 : ℝ)..(1 / 2), f (φ x) := by rw [← hscale]
    _ = ∫ x, f (φ x) ∂ν₀ := hν₀_int.symm

private lemma pi_equilibriumArcsineMeasure_eq_map_cos (k : ℕ) :
    (Measure.pi fun _ : Fin k ↦ ProbabilityTheory.equilibriumArcsineMeasure) =
      ((2 : ℝ≥0∞) ^ k • volume.restrict (halfBox k)).map
        (fun (x : Fin k → ℝ) (i : Fin k) ↦ Real.cos (2 * Real.pi * x i)) := by
  let ν₀ : Measure ℝ := (2 : ℝ≥0∞) • volume.restrict (Set.Ico (0 : ℝ) (1 / 2))
  let φ : ℝ → ℝ := fun x ↦ Real.cos (2 * Real.pi * x)
  have hν₀_univ : ν₀ Set.univ = 1 := by
    simp only [ν₀, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, Real.volume_Ico, sub_zero, one_div, ENNReal.ofReal_inv_of_pos two_pos]
    norm_num
    exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
  have hfin_ν₀ : IsFiniteMeasure ν₀ := ⟨by rw [hν₀_univ]; exact ENNReal.one_lt_top⟩
  have hφ_meas : Measurable φ := by fun_prop
  have hsig_map : ∀ _ : Fin k, SigmaFinite (ν₀.map φ) := fun _ ↦ by
    rw [← equilibriumArcsineMeasure_eq_map_cos]
    infer_instance
  have hpi_map : (Measure.pi fun _ : Fin k ↦ ν₀).map (fun x i ↦ φ (x i)) =
      Measure.pi fun _ : Fin k ↦ ν₀.map φ :=
    Measure.pi_map_pi fun _ ↦ hφ_meas.aemeasurable
  have hpi_smul :
      (Measure.pi fun _ : Fin k ↦ ν₀) = (2 : ℝ≥0∞) ^ k • volume.restrict (halfBox k) := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply (MeasurableSet.univ_pi hs),
      halfBox_def, Set.inter_comm, ← Set.pi_inter_distrib]
    have hvol : volume (Set.univ.pi fun i ↦ Set.Ico (0 : ℝ) (1 / 2) ∩ s i) =
        ∏ i : Fin k, (volume.restrict (Set.Ico (0 : ℝ) (1 / 2))) (s i) := by
      rw [volume_pi_pi]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Measure.restrict_apply (hs i), Set.inter_comm]
    rw [hvol]
    calc (2 : ℝ≥0∞) ^ k * ∏ i : Fin k, (volume.restrict (Set.Ico (0 : ℝ) (1 / 2))) (s i)
        = (∏ _i : Fin k, (2 : ℝ≥0∞)) *
            ∏ i : Fin k, (volume.restrict (Set.Ico (0 : ℝ) (1 / 2))) (s i) := by
          rw [Finset.prod_const, Finset.card_fin]
      _ = ∏ i : Fin k, (2 : ℝ≥0∞) * (volume.restrict (Set.Ico (0 : ℝ) (1 / 2))) (s i) := by
          rw [← Finset.prod_mul_distrib]
      _ = ∏ i : Fin k, ν₀ (s i) := rfl
  rw [← hpi_smul, hpi_map]
  have hmap_eq : (fun _ : Fin k ↦ ν₀.map φ) =
      fun _ : Fin k ↦ ProbabilityTheory.equilibriumArcsineMeasure := by
    funext _
    exact equilibriumArcsineMeasure_eq_map_cos.symm
  rw [hmap_eq]

private lemma setLIntegral_deltaConvENN_eq_volume_halfBoxInterval (k : ℕ) (hk : 1 ≤ k)
    {I : Set ℝ} (hI : MeasurableSet I) :
    ∫⁻ u in I, deltaConvENN k u = (2 : ℝ≥0∞) ^ k * volume (halfBoxInterval k I) := by
  rw [setLIntegral_deltaConvENN_eq k hk hI, pi_equilibriumArcsineMeasure_eq_map_cos]
  let Φ : (Fin k → ℝ) → (Fin k → ℝ) := fun x i ↦ Real.cos (2 * Real.pi * x i)
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.mpr fun i ↦ Real.measurable_cos.comp
      (measurable_const.mul (measurable_pi_apply i))
  have hset : MeasurableSet {u : Fin k → ℝ | (∑ i : Fin k, u i) ∈ I} :=
    hI.preimage (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
  rw [Measure.map_apply hΦ_meas hset, smul_apply, smul_eq_mul,
    Measure.restrict_apply (hset.preimage hΦ_meas)]
  congr 2
  ext x
  simp [Φ, halfBoxInterval_def, and_comm]

private lemma lintegral_deltaConvENN_univ (k : ℕ) (hk : 1 ≤ k) :
    ∫⁻ u : ℝ, deltaConvENN k u = 1 := by
  have heq := setLIntegral_deltaConvENN_eq_volume_halfBoxInterval k hk MeasurableSet.univ
  have hbox : halfBoxInterval k Set.univ = halfBox k := by
    ext x; simp [halfBoxInterval_def]
  rw [Measure.restrict_univ, hbox, volume_halfBox_enn, ← mul_pow,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow] at heq
  exact heq

/-- For every `k ≥ 1`, `deltaConv k` is globally Lebesgue integrable on `ℝ`. -/
theorem integrable_deltaConv (k : ℕ) (hk : 1 ≤ k) : Integrable (deltaConv k) volume := by
  have htot := lintegral_deltaConvENN_univ k hk
  have hae : ∀ᵐ u ∂volume, deltaConvENN k u < ⊤ :=
    ae_lt_top (measurable_deltaConvENN k) (htot ▸ ENNReal.one_ne_top)
  have hofReal_eq : (fun u : ℝ ↦ ENNReal.ofReal (deltaConv k u)) =ᵐ[volume] deltaConvENN k := by
    filter_upwards [hae] with u hu
    rw [deltaConv_def, ENNReal.ofReal_toReal hu.ne]
  have hlt_top : (∫⁻ u : ℝ, ENNReal.ofReal (deltaConv k u)) < ⊤ := by
    rw [lintegral_congr_ae hofReal_eq, htot]
    exact ENNReal.one_lt_top
  exact ⟨(measurable_deltaConv k).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (deltaConv_nonneg k))).mpr hlt_top⟩

/-- For every `k ≥ 1`, the total integral of `deltaConv k` over `ℝ` is `1`. -/
theorem integral_deltaConv_eq_one (k : ℕ) (hk : 1 ≤ k) :
    ∫ u : ℝ, deltaConv k u = 1 := by
  have htot := lintegral_deltaConvENN_univ k hk
  have hae : ∀ᵐ u ∂volume, deltaConvENN k u < ⊤ :=
    ae_lt_top (measurable_deltaConvENN k) (htot ▸ ENNReal.one_ne_top)
  rw [show (fun u ↦ deltaConv k u) = fun u ↦ (deltaConvENN k u).toReal by rfl,
    integral_toReal (measurable_deltaConvENN k).aemeasurable hae, htot, ENNReal.toReal_one]

/-- For `1 ≤ k` and a measurable set `I ⊆ ℝ`,
`Vol(B_k(I)) = 2 ^ (-k) * ∫ u in I, δ^(k)(u) du`. -/
theorem volume_halfBoxInterval (k : ℕ) (hk : 1 ≤ k) {I : Set ℝ} (hI : MeasurableSet I) :
    volume.real (halfBoxInterval k I) = (2 : ℝ)⁻¹ ^ k * ∫ u in I, deltaConv k u := by
  have htot := lintegral_deltaConvENN_univ k hk
  have hae : ∀ᵐ u ∂(volume.restrict I), deltaConvENN k u < ⊤ :=
    ae_restrict_of_ae (ae_lt_top (measurable_deltaConvENN k) (htot ▸ ENNReal.one_ne_top))
  have hint : (∫ u in I, deltaConv k u) =
      ((2 : ℝ≥0∞) ^ k * volume (halfBoxInterval k I)).toReal := by
    rw [show (fun u ↦ deltaConv k u) = fun u ↦ (deltaConvENN k u).toReal by rfl,
      integral_toReal (measurable_deltaConvENN k).aemeasurable hae,
      setLIntegral_deltaConvENN_eq_volume_halfBoxInterval k hk hI]
  rw [hint, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ← measureReal_def,
    inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k (two_ne_zero' ℝ)), one_mul]

/-- For `1 ≤ k` and `c ≤ d`, `Vol(B_k([c, d])) = 2 ^ (-k) * ∫ u in c..d, δ^(k)(u) du`. -/
theorem volume_halfBoxInterval_Icc (k : ℕ) (hk : 1 ≤ k) {c d : ℝ} (hc : c ≤ d) :
    volume.real (halfBoxInterval k (Set.Icc c d)) =
      (2 : ℝ)⁻¹ ^ k * ∫ u in c..d, deltaConv k u := by
  rw [volume_halfBoxInterval k hk measurableSet_Icc,
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (a := c) (b := d)).symm,
    intervalIntegral.integral_of_le hc]

end VolumeFormula

end Papers.arxiv_2303_11822
