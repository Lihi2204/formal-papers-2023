module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henry-Louis de Kergorlay and Desmond John Higham, "Connectivity of Random Geometric Hypergraphs",
arXiv:2309.09305 (v1), https://arxiv.org/abs/2309.09305. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2309_09305.HypergraphModel
public import Papers.arxiv_2309_09305.LipschitzCubeCover

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries

/-!
# Coverage Lemmas for Random Geometric Hypergraphs

This module formalizes the analytic estimates, density integrability bridge, Poisson void-cell
union bounds, and asymptotic and non-asymptotic coverage lemmas from Section 3 of
de Kergorlay and Higham, *Connectivity of Random Geometric Hypergraphs* (`arXiv:2309.09305v1`).

## Main declarations

- **Analytic asymptotic and summability helpers (`Real`)**:
  - `Real.summable_inv_nat_mul_log_rpow`: convergence of $\sum_n (n (\log n)^p)^{-1}$ for
    $p > 1$.
  - `Real.eventually_half_log_le_log_sub_log_log`: eventual lower bound
    $\frac{1}{2} \log n \le \log n - \log \log n$.
- **Density integrability and probability measure bridge (`MeasureTheory`)**:
  - `MeasureTheory.instSigmaFiniteDensityMeasure`: unconditional $\sigma$-finiteness of
    `densityMeasure D f`.
  - `MeasureTheory.integrableOn_of_continuousOn_bdd`: Lebesgue integrability of a continuous,
    bounded-above, positively bounded-below density on a bounded open Euclidean domain.
  - `MeasureTheory.isProbabilityMeasure_densityMeasure_of_continuousOn_bdd`: probability measure
    bridge `IsProbabilityMeasure (densityMeasure D f)` when $\int_D f = 1$.
- **Cell hitting bounds and repaired coverage lemmas (`ProbabilityTheory`)**:
  - `ProbabilityTheory.measurableSet_exists_repCell_empty`,
    `ProbabilityTheory.measurableSet_forall_repCell_nonempty`: measurability of finite cell
    hitting and void events in `PointConfig (EuclideanSpace ℝ (Fin d))`.
  - `ProbabilityTheory.poissonConfigMeasure_exists_repCell_empty_le`: union bound for the
    existence of an empty `repCell` under `poissonConfigMeasure z (densityMeasure D f)`.
  - `ProbabilityTheory.asymptotic_coverage_of_hasLipschitzBoundary`,
    `ProbabilityTheory.asymptotic_coverage`: repaired asymptotic coverage lemma (probability $\to 1$
    for hitting all covering cells and covering $D$ by $r_n$-balls).
  - `ProbabilityTheory.nonasymptotic_coverage_of_hasLipschitzBoundary`,
    `ProbabilityTheory.nonasymptotic_coverage`,
    `ProbabilityTheory.nonasymptotic_coverage_infinitePi`: repaired almost-sure eventual coverage
    lemma via Borel–Cantelli on any coupled probability space and on the canonical product space
    `Measure.infinitePi`.

## Source correspondence

- `RandomGeomHypergraph.tex` (`arXiv:2309.09305v1`, Section 3,
  `\label{sec:conn}`):
  - Asymptotic coverage lemma (`\label{lemma: existence weak version}`, lines 388–425):
    `ProbabilityTheory.asymptotic_coverage_of_hasLipschitzBoundary`,
    `ProbabilityTheory.asymptotic_coverage`.
  - Non-asymptotic coverage lemma (`\label{lemma: existence strong version}`, lines 429–453):
    `ProbabilityTheory.nonasymptotic_coverage_of_hasLipschitzBoundary`,
    `ProbabilityTheory.nonasymptotic_coverage`,
    `ProbabilityTheory.nonasymptotic_coverage_infinitePi`.

-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2309_09305

section RealHelpers

/-- For any exponent `p > 1`, the series `∑' n : ℕ, ((n : ℝ) * Real.log n ^ p)⁻¹` converges. -/
theorem summable_inv_nat_mul_log_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℕ ↦ ((n : ℝ) * Real.log n ^ p)⁻¹) := by
  let g : ℕ → ℝ := fun n ↦ ((n : ℝ) * Real.log n ^ p)⁻¹
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have h_nonneg : 0 ≤ᶠ[atTop] g := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hlog_pos : 0 < Real.log n := Real.log_pos hn1
    dsimp only [g]
    positivity
  have h_mono : ∀ᶠ k in atTop, g (k + 1) ≤ g k := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have hlog_pos : 0 < Real.log k := Real.log_pos hk1
    have hlog_le : Real.log k ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) hk_le
    have hrpow_le : Real.log k ^ p ≤ Real.log ((k + 1 : ℕ) : ℝ) ^ p :=
      Real.rpow_le_rpow hlog_pos.le hlog_le hp_pos.le
    have hmul_pos : 0 < (k : ℝ) * Real.log k ^ p :=
      mul_pos (by positivity) (Real.rpow_pos_of_pos hlog_pos p)
    have hmul_le : (k : ℝ) * Real.log k ^ p ≤ ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) ^ p :=
      mul_le_mul hk_le hrpow_le (Real.rpow_nonneg hlog_pos.le p) (by positivity)
    exact inv_anti₀ hmul_pos hmul_le
  rw [← summable_condensed_iff_of_eventually_nonneg h_nonneg h_mono]
  have h_scaled : Summable (fun k : ℕ ↦ (Real.log 2 ^ p)⁻¹ * ((k : ℝ) ^ p)⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr hp).mul_left (Real.log 2 ^ p)⁻¹
  refine (summable_congr_atTop ?_).mpr h_scaled
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
  have hlog_pow : Real.log ((2 : ℝ) ^ k) = (k : ℝ) * Real.log 2 := Real.log_pow 2 k
  dsimp only [g]
  rw [hcast, hlog_pow, Real.mul_rpow hk_pos.le hlog2_pos.le]
  have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hkp_ne : (k : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos hk_pos p).ne'
  have hlp_ne : Real.log 2 ^ p ≠ 0 := (Real.rpow_pos_of_pos hlog2_pos p).ne'
  field_simp

/-- Eventually for `n : ℕ`, `(1 / 2 : ℝ) * Real.log n ≤ Real.log n - Real.log (Real.log n)`. -/
theorem eventually_half_log_le_log_sub_log_log :
    ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) * Real.log n ≤ Real.log n - Real.log (Real.log n) := by
  have h_bound := Real.isLittleO_log_id_atTop.bound (by norm_num : (0 : ℝ) < 1 / 2)
  have h_comp := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually h_bound
  filter_upwards [h_comp, eventually_ge_atTop 1] with n hn_bd hn1
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  simp only [Function.comp_apply, id_eq, Real.norm_eq_abs, abs_of_nonneg hlog_nn] at hn_bd
  have hle : Real.log (Real.log n) ≤ 1 / 2 * Real.log n := (le_abs_self _).trans hn_bd
  linarith

end RealHelpers

namespace MeasureTheory

/-- Every `densityMeasure D f` is `σ`-finite. -/
instance instSigmaFiniteDensityMeasure {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : SigmaFinite (densityMeasure D f) := by
  rw [densityMeasure_def]
  infer_instance

/-- A continuous function on a bounded open set `D ⊆ EuclideanSpace ℝ (Fin d)` that is bounded
above and bounded below by a positive constant `f_min` is Lebesgue integrable on `D`. -/
theorem integrableOn_of_continuousOn_bdd {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hDo : IsOpen D) (hDb : Bornology.IsBounded D) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : ContinuousOn f D) (hf_bdd : BddAbove (f '' D)) {f_min : ℝ}
    (hf_min_pos : 0 < f_min) (hf_min_le : ∀ x ∈ D, f_min ≤ f x) :
    IntegrableOn f D volume := by
  obtain ⟨M, hM⟩ := hf_bdd
  obtain ⟨R, hR⟩ := hDb.subset_closedBall 0
  have hD_lt : volume D < ⊤ := (measure_mono hR).trans_lt measure_closedBall_lt_top
  have hconst : IntegrableOn (fun _ ↦ M) D volume := integrableOn_const hD_lt.ne
  have haes : AEStronglyMeasurable f (volume.restrict D) :=
    hf_cont.aestronglyMeasurable hDo.measurableSet
  have hae_bd : ∀ᵐ x ∂(volume.restrict D), ‖f x‖ ≤ M := by
    filter_upwards [ae_restrict_mem hDo.measurableSet] with x hx
    have hfx_pos : 0 < f x := hf_min_pos.trans_le (hf_min_le x hx)
    rw [Real.norm_of_nonneg hfx_pos.le]
    exact hM ⟨x, hx, rfl⟩
  exact hconst.mono' haes hae_bd

/-- A continuous function on a bounded open set `D ⊆ EuclideanSpace ℝ (Fin d)` that is bounded
above, uniformly bounded below by `f_min > 0`, and integrates to `1` over `D` induces a probability
measure `densityMeasure D f`. -/
theorem isProbabilityMeasure_densityMeasure_of_continuousOn_bdd {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDo : IsOpen D) (hDb : Bornology.IsBounded D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ContinuousOn f D)
    (hf_bdd : BddAbove (f '' D)) {f_min : ℝ} (hf_min_pos : 0 < f_min)
    (hf_min_le : ∀ x ∈ D, f_min ≤ f x) (hf_one : ∫ x in D, f x = 1) :
    IsProbabilityMeasure (densityMeasure D f) :=
  isProbabilityMeasure_densityMeasure_of_integral hDo.measurableSet
    (fun x hx ↦ hf_min_pos.le.trans (hf_min_le x hx))
    (integrableOn_of_continuousOn_bdd hDo hDb hf_cont hf_bdd hf_min_pos hf_min_le) hf_one

end MeasureTheory

namespace ProbabilityTheory

open _root_.ProbabilityTheory
open MeasureTheory

/-- For any measurable domain `D ⊆ EuclideanSpace ℝ (Fin d)` and finite index set `S`, the void
event `{ω | ∃ i ∈ S, ω.pts ∩ repCell D h R_cell i = ∅}` is measurable in `PointConfig`. -/
theorem measurableSet_exists_repCell_empty {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hDm : MeasurableSet D) (S : Finset (Fin d → ℤ)) (h R_cell : ℝ) :
    MeasurableSet {ω : PointConfig (EuclideanSpace ℝ (Fin d)) |
      ∃ i ∈ S, ω.pts ∩ repCell D h R_cell i = ∅} := by
  have heq : {ω : PointConfig (EuclideanSpace ℝ (Fin d)) |
      ∃ i ∈ S, ω.pts ∩ repCell D h R_cell i = ∅} =
      ⋃ i ∈ S, {ω : PointConfig (EuclideanSpace ℝ (Fin d)) |
        ω.pts ∩ repCell D h R_cell i = ∅} := by
    ext ω; simp
  rw [heq]
  exact Finset.measurableSet_biUnion S fun i _ ↦
    measurableSet_pts_inter_eq_empty (measurableSet_repCell hDm h R_cell i)

/-- For any measurable domain `D ⊆ EuclideanSpace ℝ (Fin d)` and finite index set `S`, the cell
hitting event `{ω | ∀ i ∈ S, (ω.pts ∩ repCell D h R_cell i).Nonempty}` is measurable in
`PointConfig`. -/
theorem measurableSet_forall_repCell_nonempty {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hDm : MeasurableSet D) (S : Finset (Fin d → ℤ)) (h R_cell : ℝ) :
    MeasurableSet {ω : PointConfig (EuclideanSpace ℝ (Fin d)) |
      ∀ i ∈ S, (ω.pts ∩ repCell D h R_cell i).Nonempty} := by
  have heq : {ω : PointConfig (EuclideanSpace ℝ (Fin d)) |
      ∀ i ∈ S, (ω.pts ∩ repCell D h R_cell i).Nonempty} =
      ({ω : PointConfig (EuclideanSpace ℝ (Fin d)) |
        ∃ i ∈ S, ω.pts ∩ repCell D h R_cell i = ∅})ᶜ := by
    ext ω
    simp [Set.nonempty_iff_ne_empty]
  rw [heq]
  exact (measurableSet_exists_repCell_empty hDm S h R_cell).compl

/-- Union bound on the void event
`{ω | ∃ i ∈ interiorCubeFinset D h, ω.pts ∩ repCell D h R_cell i = ∅}` under
`poissonConfigMeasure z (densityMeasure D f)` for a bounded measurable domain `D` in dimension
`d > 0` with density bounded below by `f_min ≥ 0`. -/
theorem poissonConfigMeasure_exists_repCell_empty_le {d : ℕ} (hd : 0 < d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDm : MeasurableSet D) (hDb : Bornology.IsBounded D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {f_min : ℝ} (hf_min_nn : 0 ≤ f_min)
    (hf_min_le : ∀ x ∈ D, f_min ≤ f x) [IsFiniteMeasure (densityMeasure D f)]
    (z : ℝ≥0) {h R_cell : ℝ} (hh : 0 < h) (hR : Real.sqrt d / 2 * h ≤ R_cell) :
    (poissonConfigMeasure z (densityMeasure D f)).real
        {ω : PointConfig (EuclideanSpace ℝ (Fin d)) |
          ∃ i ∈ interiorCubeFinset D h, ω.pts ∩ repCell D h R_cell i = ∅} ≤
      (volume.real D / h ^ d) * Real.exp (-((z : ℝ) * f_min * h ^ d)) := by
  let ν := densityMeasure D f
  let P := poissonConfigMeasure z ν
  let S := interiorCubeFinset D h
  have hnull : NullSingletonClass ν := nullSingletonClass_densityMeasure hd D f
  have heq : {ω : PointConfig (EuclideanSpace ℝ (Fin d)) |
      ∃ i ∈ S, ω.pts ∩ repCell D h R_cell i = ∅} =
      ⋃ i ∈ S, {ω : PointConfig (EuclideanSpace ℝ (Fin d)) |
        ω.pts ∩ repCell D h R_cell i = ∅} := by
    ext ω; simp
  have h_union : P.real {ω : PointConfig (EuclideanSpace ℝ (Fin d)) |
      ∃ i ∈ S, ω.pts ∩ repCell D h R_cell i = ∅} ≤
      ∑ i ∈ S, P.real {ω : PointConfig (EuclideanSpace ℝ (Fin d)) |
        ω.pts ∩ repCell D h R_cell i = ∅} := by
    rw [heq]
    exact measureReal_biUnion_finset_le S _
  have h_term : ∀ i ∈ S, P.real {ω : PointConfig (EuclideanSpace ℝ (Fin d)) |
      ω.pts ∩ repCell D h R_cell i = ∅} ≤ Real.exp (-((z : ℝ) * f_min * h ^ d)) := by
    intro i hiS
    have hi_idx : i ∈ interiorCubeIndices D h := (mem_interiorCubeFinset hDb hh).mp hiS
    have hcube_D : gridCube d h i ⊆ D := mem_interiorCubeIndices.mp hi_idx
    have hcube_cell : gridCube d h i ⊆ repCell D h R_cell i :=
      gridCube_subset_repCell hi_idx hh.le hR
    have hcell_meas : MeasurableSet (repCell D h R_cell i) := measurableSet_repCell hDm h R_cell i
    have hvol_cube : volume.real (gridCube d h i) = h ^ d := by
      rw [Measure.real_def, volume_gridCube hh.le i, ENNReal.toReal_ofReal (pow_nonneg hh.le d)]
    have hν_cube : f_min * h ^ d ≤ ν.real (gridCube d h i) := by
      have hge := densityMeasure_real_ge_of_isFiniteMeasure measurableSet_gridCube hcube_D
        hf_min_nn (fun x hx ↦ hf_min_le x (hcube_D hx))
      rwa [hvol_cube] at hge
    have hν_cell : f_min * h ^ d ≤ ν.real (repCell D h R_cell i) :=
      hν_cube.trans (measureReal_mono hcube_cell (measure_ne_top ν _))
    have hvoid := poissonConfigMeasure_inter_eq_empty z ν hcell_meas
    let a : ℝ≥0 := ⟨(z : ℝ) * f_min * h ^ d, by positivity⟩
    have ha_eq : (a : ℝ) = (z : ℝ) * f_min * h ^ d := rfl
    have ha_le : (a : ℝ≥0∞) ≤ (z : ℝ≥0∞) * ν (repCell D h R_cell i) := by
      have h1 : ENNReal.ofReal (f_min * h ^ d) ≤ ν (repCell D h R_cell i) := by
        rw [← ofReal_measureReal (h := measure_ne_top ν _)]
        exact ENNReal.ofReal_le_ofReal hν_cell
      calc
        (a : ℝ≥0∞) = ENNReal.ofReal ((z : ℝ) * (f_min * h ^ d)) := by
            rw [← ENNReal.ofReal_coe_nnreal, ha_eq, mul_assoc]
        _ = ENNReal.ofReal (z : ℝ) * ENNReal.ofReal (f_min * h ^ d) := ENNReal.ofReal_mul z.2
        _ = (z : ℝ≥0∞) * ENNReal.ofReal (f_min * h ^ d) := by rw [ENNReal.ofReal_coe_nnreal]
        _ ≤ (z : ℝ≥0∞) * ν (repCell D h R_cell i) := by gcongr
    have hexp_le : ENNReal.expNeg ((z : ℝ≥0∞) * ν (repCell D h R_cell i)) ≤
        ENNReal.expNeg (a : ℝ≥0∞) := ENNReal.antitone_expNeg ha_le
    rw [Measure.real_def, hvoid, ENNReal.coe_toReal]
    calc
      (ENNReal.expNeg ((z : ℝ≥0∞) * ν (repCell D h R_cell i)) : ℝ)
        ≤ (ENNReal.expNeg (a : ℝ≥0∞) : ℝ) := NNReal.coe_le_coe.mpr hexp_le
      _ = Real.exp (-((z : ℝ) * f_min * h ^ d)) := by
          rw [ENNReal.expNeg_coe, Real.coe_toNNReal _ (Real.exp_pos _).le]
          rfl
  have hsum_le : ∑ i ∈ S, P.real {ω : PointConfig (EuclideanSpace ℝ (Fin d)) |
      ω.pts ∩ repCell D h R_cell i = ∅} ≤
      (S.card : ℝ) * Real.exp (-((z : ℝ) * f_min * h ^ d)) := by
    calc
      ∑ i ∈ S, P.real {ω : PointConfig (EuclideanSpace ℝ (Fin d)) |
          ω.pts ∩ repCell D h R_cell i = ∅}
        ≤ ∑ _ ∈ S, Real.exp (-((z : ℝ) * f_min * h ^ d)) := Finset.sum_le_sum h_term
      _ = (S.card : ℝ) * Real.exp (-((z : ℝ) * f_min * h ^ d)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_le : (S.card : ℝ) ≤ volume.real D / h ^ d :=
    (le_div_iff₀ (pow_pos hh d)).mpr (card_interiorCubeFinset_mul_pow_le_volume_real hDb hh)
  have hmul_le : (S.card : ℝ) * Real.exp (-((z : ℝ) * f_min * h ^ d)) ≤
      (volume.real D / h ^ d) * Real.exp (-((z : ℝ) * f_min * h ^ d)) :=
    mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le
  exact h_union.trans (hsum_le.trans hmul_le)

private lemma lipCellRadius_ge_half_sqrt_mul {d : ℕ} {M h : ℝ} (hM : 0 < M) (hh : 0 ≤ h) :
    Real.sqrt d / 2 * h ≤ lipCellRadius M d h := by
  rw [lipCellRadius_def]
  have hsqrt_nn : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
  nlinarith [mul_nonneg hsqrt_nn hh]

private lemma eventually_r_div_le_lipCoverMaxWidth {d : ℕ} {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    {r : ℕ → ℝ} (hr_lim : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ n in atTop, r n / lipCoverConst M d ≤ lipCoverMaxWidth r₀ M d := by
  have hC_pos : 0 < lipCoverConst M d := lipCoverConst_pos hM.le d
  have hW_pos : 0 < lipCoverMaxWidth r₀ M d := lipCoverMaxWidth_pos hr₀ hM.le d
  have hCW_pos : 0 < lipCoverConst M d * lipCoverMaxWidth r₀ M d := mul_pos hC_pos hW_pos
  filter_upwards [hr_lim.eventually (gt_mem_nhds hCW_pos)] with n hn
  exact (div_le_iff₀ hC_pos).mpr (by linarith)

private lemma intensity_mul_rpow_eq {d : ℕ} {f_min K C n_real m_real r_val : ℝ}
    (hK : 0 < K) (hC : 0 < C) (hf_min : 0 ≤ f_min) (hr_nn : 0 ≤ r_val)
    (hm : n_real / K ≤ m_real) :
    n_real * (f_min / (K * C ^ d)) * r_val ^ d ≤ m_real * f_min * (r_val / C) ^ d := by
  have h_eq : n_real * (f_min / (K * C ^ d)) * r_val ^ d =
      (n_real / K) * f_min * (r_val / C) ^ d := by
    rw [div_pow]
    field_simp
  rw [h_eq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hf_min)
    (pow_nonneg (div_nonneg hr_nn hC.le) d)

private lemma pow_div_ge_of_lower_bound {d : ℕ} {f_min K C n_real r_val lb : ℝ}
    (hn : 0 < n_real) (hf_min : 0 < f_min) (hK : 0 < K) (hC : 0 < C)
    (hlb : lb ≤ n_real * (f_min / (K * C ^ d)) * r_val ^ d) :
    (K / (f_min * n_real)) * lb ≤ (r_val / C) ^ d := by
  have hpos : 0 < K / (f_min * n_real) := by positivity
  have h_eq : (K / (f_min * n_real)) * (n_real * (f_min / (K * C ^ d)) * r_val ^ d) =
      (r_val / C) ^ d := by
    rw [div_pow]
    field_simp
  calc
    (K / (f_min * n_real)) * lb
      ≤ (K / (f_min * n_real)) * (n_real * (f_min / (K * C ^ d)) * r_val ^ d) :=
          mul_le_mul_of_nonneg_left hlb hpos.le
    _ = (r_val / C) ^ d := h_eq

private lemma exists_repCell_empty_tendsto_zero {d : ℕ} {r₀ M : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D)
    (hL : HasLipschitzBoundary r₀ M D) {f : EuclideanSpace ℝ (Fin d) → ℝ} {f_min K : ℝ}
    {m : ℕ → ℝ≥0} {r w : ℕ → ℝ} (hf_cont : ContinuousOn f D) (hf_bdd : BddAbove (f '' D))
    (hf_one : ∫ x in D, f x = 1) (hf_min_pos : 0 < f_min) (hf_min_le : ∀ x ∈ D, f_min ≤ f x)
    (hK_pos : 0 < K) (hm_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) / K ≤ (m n : ℝ))
    (hr_pos : ∀ᶠ n : ℕ in atTop, 0 < r n) (hw_lim : Tendsto w atTop atTop)
    (hr_lb : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (f_min / (K * lipCoverConst M d ^ d)) * r n ^ d ≥
        Real.log n - Real.log (Real.log n) + w n) :
    Tendsto (fun n ↦ (poissonConfigMeasure (m n) (densityMeasure D f)).real
      {ω : PointConfig (EuclideanSpace ℝ (Fin d)) |
        ∃ i ∈ interiorCubeFinset D (r n / lipCoverConst M d),
          ω.pts ∩ repCell D (r n / lipCoverConst M d)
            (lipCellRadius M d (r n / lipCoverConst M d)) i = ∅})
      atTop (𝓝 0) := by
  rcases hasLipschitzBoundary_iff.mp hL with ⟨hd, _, hM, hDo, _⟩
  have hprob : IsProbabilityMeasure (densityMeasure D f) :=
    isProbabilityMeasure_densityMeasure_of_continuousOn_bdd
      hDo hDb hf_cont hf_bdd hf_min_pos hf_min_le hf_one
  let C := lipCoverConst M d
  have hC_pos : 0 < C := lipCoverConst_pos hM.le d
  let M_const : ℝ := 2 * f_min * volume.real D / K
  have hM_nn : 0 ≤ M_const := by positivity
  have h_bound : ∀ᶠ n in atTop,
      (poissonConfigMeasure (m n) (densityMeasure D f)).real
        {ω : PointConfig (EuclideanSpace ℝ (Fin d)) |
          ∃ i ∈ interiorCubeFinset D (r n / C),
            ω.pts ∩ repCell D (r n / C) (lipCellRadius M d (r n / C)) i = ∅} ≤
      M_const * Real.exp (-w n) := by
    filter_upwards [eventually_ge_atTop 2, hm_ge, hr_pos, hr_lb,
      eventually_half_log_le_log_sub_log_log, hw_lim.eventually_ge_atTop 0] with
      n hn2 hmn hrn hlb hhalf hw0
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hlog_pos : 0 < Real.log n := Real.log_pos hn1
    let h := r n / C
    have hh_pos : 0 < h := div_pos hrn hC_pos
    have hR_ge : Real.sqrt d / 2 * h ≤ lipCellRadius M d h :=
      lipCellRadius_ge_half_sqrt_mul hM hh_pos.le
    have h_union := poissonConfigMeasure_exists_repCell_empty_le hd hDo.measurableSet hDb
      hf_min_pos.le hf_min_le (m n) hh_pos hR_ge
    have h_int : Real.log n - Real.log (Real.log n) + w n ≤ (m n : ℝ) * f_min * h ^ d :=
      hlb.trans (intensity_mul_rpow_eq hK_pos hC_pos hf_min_pos.le hrn.le hmn)
    have h_exp : Real.exp (-((m n : ℝ) * f_min * h ^ d)) ≤
        (Real.log n / (n : ℝ)) * Real.exp (-w n) := by
      calc
        Real.exp (-((m n : ℝ) * f_min * h ^ d))
          ≤ Real.exp (-(Real.log n - Real.log (Real.log n) + w n)) :=
              Real.exp_le_exp.mpr (neg_le_neg h_int)
        _ = Real.exp (-Real.log n + Real.log (Real.log n) + (-w n)) := by ring_nf
        _ = Real.exp (-Real.log n) * Real.exp (Real.log (Real.log n)) * Real.exp (-w n) := by
              rw [Real.exp_add, Real.exp_add]
        _ = (Real.log n / (n : ℝ)) * Real.exp (-w n) := by
              rw [Real.exp_neg, Real.exp_log hn_pos, Real.exp_log hlog_pos]; ring
    have h_half_lb : (1 / 2 : ℝ) * Real.log n ≤
        (n : ℝ) * (f_min / (K * C ^ d)) * r n ^ d := by linarith
    have hh_pow_lb : (K / (2 * f_min)) * (Real.log n / (n : ℝ)) ≤ h ^ d := by
      have hp := pow_div_ge_of_lower_bound hn_pos hf_min_pos hK_pos hC_pos h_half_lb
      simpa [h, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using hp
    have h_den_pos : 0 < (K / (2 * f_min)) * (Real.log n / (n : ℝ)) := by positivity
    have h_vol_ub : volume.real D / h ^ d ≤
        (2 * f_min * volume.real D / K) * ((n : ℝ) / Real.log n) := by
      have h1 : volume.real D / h ^ d ≤
          volume.real D / ((K / (2 * f_min)) * (Real.log n / (n : ℝ))) :=
        div_le_div_of_nonneg_left measureReal_nonneg h_den_pos hh_pow_lb
      refine h1.trans_eq ?_
      field_simp
    have h_prod : (volume.real D / h ^ d) * Real.exp (-((m n : ℝ) * f_min * h ^ d)) ≤
        ((2 * f_min * volume.real D / K) * ((n : ℝ) / Real.log n)) *
          ((Real.log n / (n : ℝ)) * Real.exp (-w n)) :=
      mul_le_mul h_vol_ub h_exp (Real.exp_pos _).le (by positivity)
    have h_cancel : ((2 * f_min * volume.real D / K) * ((n : ℝ) / Real.log n)) *
        ((Real.log n / (n : ℝ)) * Real.exp (-w n)) = M_const * Real.exp (-w n) := by
      dsimp only [M_const]
      field_simp
    exact h_union.trans (h_prod.trans_eq h_cancel)
  have h_exp_lim : Tendsto (fun n ↦ M_const * Real.exp (-w n)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ Real.exp (-w n)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hw_lim)
    simpa using tendsto_const_nhds.mul h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_exp_lim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) h_bound

/-- **Asymptotic coverage (fixed-parameter version)**: on a connected bounded
domain `D ⊆ EuclideanSpace ℝ (Fin d)` (`d > 0`) with `HasLipschitzBoundary r₀ M D`, if `f` is a
continuous bounded probability density uniformly bounded below by `f_min > 0`, `m n ≥ n / K`,
`r n → 0` positively, `w n → ∞`, and
`n * (f_min / (K * lipCoverConst M d ^ d)) * r n ^ d ≥ log n - log (log n) + w n`,
then under `poissonConfigMeasure (m n) (densityMeasure D f)` both the probability that every
repaired cell `repCell` is hit and the probability that `D` is covered by `r n`-balls around
the points converge to `1` as `n → ∞`. -/
theorem asymptotic_coverage_of_hasLipschitzBoundary {d : ℕ} (hd : 0 < d) {r₀ M : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D) (hconn : IsConnected D)
    (hL : HasLipschitzBoundary r₀ M D) {f : EuclideanSpace ℝ (Fin d) → ℝ} {f_min K : ℝ}
    {m : ℕ → ℝ≥0} {r w : ℕ → ℝ} (hf_cont : ContinuousOn f D) (hf_bdd : BddAbove (f '' D))
    (hf_one : ∫ x in D, f x = 1) (hf_min_pos : 0 < f_min) (hf_min_le : ∀ x ∈ D, f_min ≤ f x)
    (hK_pos : 0 < K) (hm_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) / K ≤ (m n : ℝ))
    (hr_pos : ∀ᶠ n : ℕ in atTop, 0 < r n) (hr_lim : Tendsto r atTop (𝓝 0))
    (hw_lim : Tendsto w atTop atTop)
    (hr_lb : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (f_min / (K * lipCoverConst M d ^ d)) * r n ^ d ≥
        Real.log n - Real.log (Real.log n) + w n) :
    Tendsto (fun n ↦ (poissonConfigMeasure (m n) (densityMeasure D f)).real
      {ω : PointConfig (EuclideanSpace ℝ (Fin d)) |
        ∀ i ∈ interiorCubeFinset D (r n / lipCoverConst M d),
          (ω.pts ∩ repCell D (r n / lipCoverConst M d)
            (lipCellRadius M d (r n / lipCoverConst M d)) i).Nonempty})
      atTop (𝓝 1) ∧
    Tendsto (fun n ↦ (poissonConfigMeasure (m n) (densityMeasure D f)).real
      {ω : PointConfig (EuclideanSpace ℝ (Fin d)) |
        D ⊆ ⋃ x ∈ ω.pts, Metric.ball x (r n)})
      atTop (𝓝 1) := by
  rcases hasLipschitzBoundary_iff.mp hL with ⟨_, hr₀, hM, hDo, _⟩
  have hvoid_lim := exists_repCell_empty_tendsto_zero hDb hL hf_cont hf_bdd hf_one hf_min_pos
    hf_min_le hK_pos hm_ge hr_pos hw_lim hr_lb
  have hcell_eq : ∀ n, (poissonConfigMeasure (m n) (densityMeasure D f)).real
      {ω : PointConfig (EuclideanSpace ℝ (Fin d)) |
        ∀ i ∈ interiorCubeFinset D (r n / lipCoverConst M d),
          (ω.pts ∩ repCell D (r n / lipCoverConst M d)
            (lipCellRadius M d (r n / lipCoverConst M d)) i).Nonempty} =
      1 - (poissonConfigMeasure (m n) (densityMeasure D f)).real
        {ω : PointConfig (EuclideanSpace ℝ (Fin d)) |
          ∃ i ∈ interiorCubeFinset D (r n / lipCoverConst M d),
            ω.pts ∩ repCell D (r n / lipCoverConst M d)
              (lipCellRadius M d (r n / lipCoverConst M d)) i = ∅} := by
    intro n
    have hcompl : {ω : PointConfig (EuclideanSpace ℝ (Fin d)) |
        ∀ i ∈ interiorCubeFinset D (r n / lipCoverConst M d),
          (ω.pts ∩ repCell D (r n / lipCoverConst M d)
            (lipCellRadius M d (r n / lipCoverConst M d)) i).Nonempty} =
        ({ω : PointConfig (EuclideanSpace ℝ (Fin d)) |
          ∃ i ∈ interiorCubeFinset D (r n / lipCoverConst M d),
            ω.pts ∩ repCell D (r n / lipCoverConst M d)
              (lipCellRadius M d (r n / lipCoverConst M d)) i = ∅})ᶜ := by
      ext ω
      simp [Set.nonempty_iff_ne_empty]
    have hm := measurableSet_exists_repCell_empty hDo.measurableSet
      (interiorCubeFinset D (r n / lipCoverConst M d))
      (r n / lipCoverConst M d) (lipCellRadius M d (r n / lipCoverConst M d))
    rw [hcompl, probReal_compl_eq_one_sub hm]
  have hcell_lim : Tendsto (fun n ↦ (poissonConfigMeasure (m n) (densityMeasure D f)).real
      {ω : PointConfig (EuclideanSpace ℝ (Fin d)) |
        ∀ i ∈ interiorCubeFinset D (r n / lipCoverConst M d),
          (ω.pts ∩ repCell D (r n / lipCoverConst M d)
            (lipCellRadius M d (r n / lipCoverConst M d)) i).Nonempty})
      atTop (𝓝 1) := by
    simp_rw [hcell_eq]
    simpa using tendsto_const_nhds.sub hvoid_lim
  have hsub_ev : ∀ᶠ n in atTop,
      (poissonConfigMeasure (m n) (densityMeasure D f)).real
        {ω : PointConfig (EuclideanSpace ℝ (Fin d)) |
          ∀ i ∈ interiorCubeFinset D (r n / lipCoverConst M d),
            (ω.pts ∩ repCell D (r n / lipCoverConst M d)
              (lipCellRadius M d (r n / lipCoverConst M d)) i).Nonempty} ≤
      (poissonConfigMeasure (m n) (densityMeasure D f)).real
        {ω : PointConfig (EuclideanSpace ℝ (Fin d)) |
          D ⊆ ⋃ x ∈ ω.pts, Metric.ball x (r n)} := by
    filter_upwards [hr_pos, eventually_r_div_le_lipCoverMaxWidth hr₀ hM hr_lim] with n hrn hr_max
    have hcov :=
      (exists_repCell_cover_of_hasLipschitzBoundary hd hDb hconn hL hrn hr_max).2.2.2.2.2.2
    refine measureReal_mono (fun ω hω ↦ hcov ω.pts hω)
      (measure_ne_top (poissonConfigMeasure (m n) (densityMeasure D f)) _)
  refine ⟨hcell_lim, tendsto_of_tendsto_of_tendsto_of_le_of_le' hcell_lim tendsto_const_nhds
    hsub_ev (Eventually.of_forall fun _ ↦ measureReal_le_one)⟩

/-- **Asymptotic coverage (domain-level existential version)**: for every
connected bounded Lipschitz domain `D ⊆ EuclideanSpace ℝ (Fin d)` (`d > 0`), there exists a
constant `C > 0` (depending only on `D` and `d`) such that under the asymptotic density and
radius lower bound `n * (f_min / (K * C ^ d)) * r n ^ d ≥ log n - log (log n) + w n` (`w n → ∞`),
there exists a sequence of finite covering cell families of `D` with diameter `< r n` that are
simultaneously hit with probability tending to `1`, and consequently the `r n`-balls centered at the
points cover `D` with probability tending to `1`. -/
theorem asymptotic_coverage {d : ℕ} (hd : 0 < d) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsBoundedLipschitzDomain D) (hconn : IsConnected D) :
    ∃ C > 0, ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ} {f_min K : ℝ}
      {m : ℕ → ℝ≥0} {r w : ℕ → ℝ},
      ContinuousOn f D → BddAbove (f '' D) → ∫ x in D, f x = 1 →
      0 < f_min → (∀ x ∈ D, f_min ≤ f x) → 0 < K →
      (∀ᶠ n : ℕ in atTop, (n : ℝ) / K ≤ (m n : ℝ)) →
      (∀ᶠ n : ℕ in atTop, 0 < r n) → Tendsto r atTop (𝓝 0) → Tendsto w atTop atTop →
      (∀ᶠ n : ℕ in atTop,
        (n : ℝ) * (f_min / (K * C ^ d)) * r n ^ d ≥
          Real.log n - Real.log (Real.log n) + w n) →
      ∃ (S : ℕ → Finset (Fin d → ℤ))
        (Q : ℕ → (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d))),
        (∀ᶠ n in atTop,
          (S n).Nonempty ∧
          (∀ i ∈ S n, Q n i ⊆ D ∧ MeasurableSet (Q n i)) ∧
          (⋃ i ∈ S n, Q n i) = D ∧
          (∀ i ∈ S n, ∀ x ∈ Q n i, ∀ y ∈ Q n i, dist x y < r n)) ∧
        Tendsto (fun n ↦ (poissonConfigMeasure (m n) (densityMeasure D f)).real
          {ω : PointConfig (EuclideanSpace ℝ (Fin d)) |
            ∀ i ∈ S n, (ω.pts ∩ Q n i).Nonempty}) atTop (𝓝 1) ∧
        Tendsto (fun n ↦ (poissonConfigMeasure (m n) (densityMeasure D f)).real
          {ω : PointConfig (EuclideanSpace ℝ (Fin d)) |
            D ⊆ ⋃ x ∈ ω.pts, Metric.ball x (r n)}) atTop (𝓝 1) := by
  rcases isBoundedLipschitzDomain_iff.mp hD with ⟨hDb, r₀, M, hL⟩
  rcases hasLipschitzBoundary_iff.mp hL with ⟨_, hr₀, hM, _, _⟩
  refine ⟨lipCoverConst M d, lipCoverConst_pos hM.le d, ?_⟩
  intro f f_min K m r w hf_cont hf_bdd hf_one hf_min_pos hf_min_le hK_pos hm_ge hr_pos hr_lim
    hw_lim hr_lb
  have hcov_prob := asymptotic_coverage_of_hasLipschitzBoundary hd hDb hconn hL hf_cont hf_bdd
    hf_one hf_min_pos hf_min_le hK_pos hm_ge hr_pos hr_lim hw_lim hr_lb
  let S : ℕ → Finset (Fin d → ℤ) := fun n ↦ interiorCubeFinset D (r n / lipCoverConst M d)
  let Q : ℕ → (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)) := fun n i ↦
    repCell D (r n / lipCoverConst M d) (lipCellRadius M d (r n / lipCoverConst M d)) i
  refine ⟨S, Q, ?_, hcov_prob.1, hcov_prob.2⟩
  filter_upwards [hr_pos, eventually_r_div_le_lipCoverMaxWidth hr₀ hM hr_lim] with n hrn hr_max
  rcases exists_repCell_cover_of_hasLipschitzBoundary hd hDb hconn hL hrn hr_max with
    ⟨hS_ne, hcell_props, hcov, hdiam, _⟩
  exact ⟨hS_ne, fun i hi ↦ ⟨(hcell_props i hi).2.1, (hcell_props i hi).2.2⟩, hcov, hdiam⟩

private lemma summable_exists_repCell_empty_prob {d : ℕ} {r₀ M : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D)
    (hL : HasLipschitzBoundary r₀ M D) {f : EuclideanSpace ℝ (Fin d) → ℝ} {f_min K ε : ℝ}
    {m : ℕ → ℝ≥0} {r : ℕ → ℝ} (hf_cont : ContinuousOn f D) (hf_bdd : BddAbove (f '' D))
    (hf_one : ∫ x in D, f x = 1) (hf_min_pos : 0 < f_min) (hf_min_le : ∀ x ∈ D, f_min ≤ f x)
    (hK_pos : 0 < K) (hε_pos : 0 < ε) (hm_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) / K ≤ (m n : ℝ))
    (hr_pos : ∀ᶠ n : ℕ in atTop, 0 < r n)
    (hr_lb : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (f_min / (K * lipCoverConst M d ^ d)) * r n ^ d ≥
        2 * Real.log n + ε * Real.log (Real.log n))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → PointConfig (EuclideanSpace ℝ (Fin d))}
    (hX : ∀ n, HasLaw (X n) (poissonConfigMeasure (m n) (densityMeasure D f)) P) :
    Summable fun n : ℕ ↦ P.real {ω : Ω | ∃ i ∈ interiorCubeFinset D (r n / lipCoverConst M d),
      (X n ω).pts ∩ repCell D (r n / lipCoverConst M d)
        (lipCellRadius M d (r n / lipCoverConst M d)) i = ∅} := by
  rcases hasLipschitzBoundary_iff.mp hL with ⟨hd, _, hM, hDo, _⟩
  have hprob : IsProbabilityMeasure (densityMeasure D f) :=
    isProbabilityMeasure_densityMeasure_of_continuousOn_bdd
      hDo hDb hf_cont hf_bdd hf_min_pos hf_min_le hf_one
  let C := lipCoverConst M d
  have hC_pos : 0 < C := lipCoverConst_pos hM.le d
  let M_const : ℝ := f_min * volume.real D / (2 * K)
  have h_sum_base : Summable fun n : ℕ ↦ M_const * ((n : ℝ) * Real.log n ^ (1 + ε))⁻¹ :=
    (summable_inv_nat_mul_log_rpow (by linarith : 1 < 1 + ε)).mul_left M_const
  refine Summable.of_norm_bounded_eventually_nat h_sum_base ?_
  filter_upwards [eventually_ge_atTop 3, hm_ge, hr_pos, hr_lb] with n hn3 hmn hrn hlb
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn3_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hlog3_gt_one : 1 < Real.log 3 := lt_trans (by norm_num) Real.log_three_gt_d9
  have hlog_gt_one : 1 < Real.log n :=
    hlog3_gt_one.trans_le (Real.log_le_log (by norm_num) hn3_real)
  have hlog_pos : 0 < Real.log n := zero_lt_one.trans hlog_gt_one
  have hlog_log_pos : 0 < Real.log (Real.log n) := Real.log_pos hlog_gt_one
  let h := r n / C
  let R_cell := lipCellRadius M d h
  let S := interiorCubeFinset D h
  have hh_pos : 0 < h := div_pos hrn hC_pos
  have hR_ge : Real.sqrt d / 2 * h ≤ R_cell := lipCellRadius_ge_half_sqrt_mul hM hh_pos.le
  have hlaw_eq : P.real {ω : Ω | ∃ i ∈ S, (X n ω).pts ∩ repCell D h R_cell i = ∅} =
      (poissonConfigMeasure (m n) (densityMeasure D f)).real
        {ξ : PointConfig (EuclideanSpace ℝ (Fin d)) |
          ∃ i ∈ S, ξ.pts ∩ repCell D h R_cell i = ∅} :=
    (hX n).measureReal_eq (measurableSet_exists_repCell_empty hDo.measurableSet S h R_cell)
  rw [Real.norm_of_nonneg measureReal_nonneg, hlaw_eq]
  have h_union := poissonConfigMeasure_exists_repCell_empty_le hd hDo.measurableSet hDb
    hf_min_pos.le hf_min_le (m n) hh_pos hR_ge
  have h_int : 2 * Real.log n + ε * Real.log (Real.log n) ≤ (m n : ℝ) * f_min * h ^ d :=
    hlb.trans (intensity_mul_rpow_eq hK_pos hC_pos hf_min_pos.le hrn.le hmn)
  have h_exp : Real.exp (-((m n : ℝ) * f_min * h ^ d)) ≤
      ((n : ℝ) ^ 2)⁻¹ * (Real.log n ^ ε)⁻¹ := by
    calc
      Real.exp (-((m n : ℝ) * f_min * h ^ d))
        ≤ Real.exp (-(2 * Real.log n + ε * Real.log (Real.log n))) :=
            Real.exp_le_exp.mpr (neg_le_neg h_int)
      _ = Real.exp (-(2 * Real.log n)) * Real.exp (-ε * Real.log (Real.log n)) := by
            rw [show -(2 * Real.log n + ε * Real.log (Real.log n)) =
              -(2 * Real.log n) + (-ε * Real.log (Real.log n)) by ring, Real.exp_add]
      _ = ((n : ℝ) ^ 2)⁻¹ * (Real.log n ^ ε)⁻¹ := by
            rw [Real.exp_neg, show (2 : ℝ) * Real.log n = ((2 : ℕ) : ℝ) * Real.log n by norm_num,
              Real.exp_nat_mul, Real.exp_log hn_pos, mul_comm (-ε) _,
              ← Real.rpow_def_of_pos hlog_pos (-ε), Real.rpow_neg hlog_pos.le]
  have h_two_log_lb : 2 * Real.log n ≤ (n : ℝ) * (f_min / (K * C ^ d)) * r n ^ d := by
    have h_eps_nn : 0 ≤ ε * Real.log (Real.log n) := mul_nonneg hε_pos.le hlog_log_pos.le
    linarith
  have hh_pow_lb : (2 * K / f_min) * (Real.log n / (n : ℝ)) ≤ h ^ d := by
    have hp := pow_div_ge_of_lower_bound hn_pos hf_min_pos hK_pos hC_pos h_two_log_lb
    simpa [h, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using hp
  have h_den_pos : 0 < (2 * K / f_min) * (Real.log n / (n : ℝ)) := by positivity
  have h_vol_ub : volume.real D / h ^ d ≤
      M_const * ((n : ℝ) / Real.log n) := by
    have h1 : volume.real D / h ^ d ≤
        volume.real D / ((2 * K / f_min) * (Real.log n / (n : ℝ))) :=
      div_le_div_of_nonneg_left measureReal_nonneg h_den_pos hh_pow_lb
    refine h1.trans_eq ?_
    dsimp only [M_const]
    field_simp
  have h_prod : (volume.real D / h ^ d) * Real.exp (-((m n : ℝ) * f_min * h ^ d)) ≤
      (M_const * ((n : ℝ) / Real.log n)) * (((n : ℝ) ^ 2)⁻¹ * (Real.log n ^ ε)⁻¹) :=
    mul_le_mul h_vol_ub h_exp (Real.exp_pos _).le (by positivity)
  have h_rpow_add : Real.log n * Real.log n ^ ε = Real.log n ^ (1 + ε) := by
    rw [Real.rpow_add hlog_pos, Real.rpow_one]
  have h_cancel : (M_const * ((n : ℝ) / Real.log n)) * (((n : ℝ) ^ 2)⁻¹ * (Real.log n ^ ε)⁻¹) =
      M_const * ((n : ℝ) * Real.log n ^ (1 + ε))⁻¹ := by
    rw [← h_rpow_add]
    have h_ne1 : (n : ℝ) ≠ 0 := hn_pos.ne'
    have h_ne2 : Real.log n ≠ 0 := hlog_pos.ne'
    have h_ne3 : Real.log n ^ ε ≠ 0 := (Real.rpow_pos_of_pos hlog_pos ε).ne'
    field_simp
  exact h_union.trans (h_prod.trans_eq h_cancel)

/-- **Non-asymptotic almost-sure coverage (fixed-parameter version)**: on a connected bounded
domain `D ⊆ EuclideanSpace ℝ (Fin d)` (`d > 0`) with `HasLipschitzBoundary r₀ M D`, under the
stronger radius lower bound
`n * (f_min / (K * lipCoverConst M d ^ d)) * r n ^ d ≥ 2 * log n + ε * log (log n)` (`ε > 0`),
on any probability space `(Ω, P)` supporting point configurations `X n` with law
`poissonConfigMeasure (m n) (densityMeasure D f)`, almost surely there exists `N` such that for all
`n ≥ N`, `X n ω` hits every repaired cell `repCell` and the `r n`-balls centered at `(X n ω).pts`
cover `D`. -/
theorem nonasymptotic_coverage_of_hasLipschitzBoundary {d : ℕ} (hd : 0 < d) {r₀ M : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D) (hconn : IsConnected D)
    (hL : HasLipschitzBoundary r₀ M D) {f : EuclideanSpace ℝ (Fin d) → ℝ} {f_min K ε : ℝ}
    {m : ℕ → ℝ≥0} {r : ℕ → ℝ} (hf_cont : ContinuousOn f D) (hf_bdd : BddAbove (f '' D))
    (hf_one : ∫ x in D, f x = 1) (hf_min_pos : 0 < f_min) (hf_min_le : ∀ x ∈ D, f_min ≤ f x)
    (hK_pos : 0 < K) (hε_pos : 0 < ε) (hm_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) / K ≤ (m n : ℝ))
    (hr_pos : ∀ᶠ n : ℕ in atTop, 0 < r n) (hr_lim : Tendsto r atTop (𝓝 0))
    (hr_lb : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (f_min / (K * lipCoverConst M d ^ d)) * r n ^ d ≥
        2 * Real.log n + ε * Real.log (Real.log n))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → PointConfig (EuclideanSpace ℝ (Fin d))}
    (hX : ∀ n, HasLaw (X n) (poissonConfigMeasure (m n) (densityMeasure D f)) P) :
    ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N,
      (∀ i ∈ interiorCubeFinset D (r n / lipCoverConst M d),
        ((X n ω).pts ∩ repCell D (r n / lipCoverConst M d)
          (lipCellRadius M d (r n / lipCoverConst M d)) i).Nonempty) ∧
      D ⊆ ⋃ x ∈ (X n ω).pts, Metric.ball x (r n) := by
  rcases hasLipschitzBoundary_iff.mp hL with ⟨_, hr₀, hM, _, _⟩
  have hsum := summable_exists_repCell_empty_prob hDb hL hf_cont hf_bdd hf_one hf_min_pos
    hf_min_le hK_pos hε_pos hm_ge hr_pos hr_lb hX
  have hae_ev := ae_eventually_notMem ((tsum_measure_ne_top_iff_summable_measureReal _).mpr hsum)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hr_pos.and (eventually_r_div_le_lipCoverMaxWidth hr₀ hM hr_lim))
  filter_upwards [hae_ev] with ω hω
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hω
  refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
  have h_hit : ∀ i ∈ interiorCubeFinset D (r n / lipCoverConst M d),
      ((X n ω).pts ∩ repCell D (r n / lipCoverConst M d)
        (lipCellRadius M d (r n / lipCoverConst M d)) i).Nonempty := by
    have hnot := hN₁ n ((le_max_right N₀ N₁).trans hn)
    simpa [Set.nonempty_iff_ne_empty] using hnot
  obtain ⟨hrn, hr_max⟩ := hN₀ n ((le_max_left N₀ N₁).trans hn)
  have hcov := (exists_repCell_cover_of_hasLipschitzBoundary hd hDb hconn hL hrn hr_max).2.2.2.2.2.2
  exact ⟨h_hit, hcov (X n ω).pts h_hit⟩

/-- **Non-asymptotic almost-sure coverage (domain-level existential version)**: for every
connected bounded Lipschitz domain `D ⊆ EuclideanSpace ℝ (Fin d)` (`d > 0`), there exists a
constant `C > 0` (depending only on `D` and `d`) such that on any probability space `(Ω, P)`
carrying point configurations `X n` with law `poissonConfigMeasure (m n) (densityMeasure D f)`
satisfying `n * (f_min / (K * C ^ d)) * r n ^ d ≥ 2 * log n + ε * log (log n)` (`ε > 0`),
there exists a sequence of finite covering cell families of `D` with diameter `< r n` such that
almost surely for all sufficiently large `n`, `X n ω` hits every cell and the `r n`-balls centered
at `(X n ω).pts` cover `D`. -/
theorem nonasymptotic_coverage {d : ℕ} (hd : 0 < d) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsBoundedLipschitzDomain D) (hconn : IsConnected D) :
    ∃ C > 0, ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ} {f_min K ε : ℝ}
      {m : ℕ → ℝ≥0} {r : ℕ → ℝ}
      {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : ℕ → Ω → PointConfig (EuclideanSpace ℝ (Fin d))},
      ContinuousOn f D → BddAbove (f '' D) → ∫ x in D, f x = 1 →
      0 < f_min → (∀ x ∈ D, f_min ≤ f x) → 0 < K → 0 < ε →
      (∀ᶠ n : ℕ in atTop, (n : ℝ) / K ≤ (m n : ℝ)) →
      (∀ᶠ n : ℕ in atTop, 0 < r n) → Tendsto r atTop (𝓝 0) →
      (∀ᶠ n : ℕ in atTop,
        (n : ℝ) * (f_min / (K * C ^ d)) * r n ^ d ≥
          2 * Real.log n + ε * Real.log (Real.log n)) →
      (∀ n, HasLaw (X n) (poissonConfigMeasure (m n) (densityMeasure D f)) P) →
      ∃ (S : ℕ → Finset (Fin d → ℤ))
        (Q : ℕ → (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d))),
        (∀ᶠ n in atTop,
          (S n).Nonempty ∧
          (∀ i ∈ S n, Q n i ⊆ D ∧ MeasurableSet (Q n i)) ∧
          (⋃ i ∈ S n, Q n i) = D ∧
          (∀ i ∈ S n, ∀ x ∈ Q n i, ∀ y ∈ Q n i, dist x y < r n)) ∧
        ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N,
          (∀ i ∈ S n, ((X n ω).pts ∩ Q n i).Nonempty) ∧
          D ⊆ ⋃ x ∈ (X n ω).pts, Metric.ball x (r n) := by
  rcases isBoundedLipschitzDomain_iff.mp hD with ⟨hDb, r₀, M, hL⟩
  rcases hasLipschitzBoundary_iff.mp hL with ⟨_, hr₀, hM, _, _⟩
  refine ⟨lipCoverConst M d, lipCoverConst_pos hM.le d, ?_⟩
  intro f f_min K ε m r Ω _ P _ X hf_cont hf_bdd hf_one hf_min_pos hf_min_le hK_pos hε_pos
    hm_ge hr_pos hr_lim hr_lb hX
  let S : ℕ → Finset (Fin d → ℤ) := fun n ↦ interiorCubeFinset D (r n / lipCoverConst M d)
  let Q : ℕ → (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)) := fun n i ↦
    repCell D (r n / lipCoverConst M d) (lipCellRadius M d (r n / lipCoverConst M d)) i
  refine ⟨S, Q, ?_, nonasymptotic_coverage_of_hasLipschitzBoundary hd hDb hconn hL hf_cont hf_bdd
    hf_one hf_min_pos hf_min_le hK_pos hε_pos hm_ge hr_pos hr_lim hr_lb hX⟩
  filter_upwards [hr_pos, eventually_r_div_le_lipCoverMaxWidth hr₀ hM hr_lim] with n hrn hr_max
  rcases exists_repCell_cover_of_hasLipschitzBoundary hd hDb hconn hL hrn hr_max with
    ⟨hS_ne, hcell_props, hcov, hdiam, _⟩
  exact ⟨hS_ne, fun i hi ↦ ⟨(hcell_props i hi).2.1, (hcell_props i hi).2.2⟩, hcov, hdiam⟩

/-- Canonical product-space specialization of
`ProbabilityTheory.nonasymptotic_coverage_of_hasLipschitzBoundary` on the infinite product space
`Measure.infinitePi (fun n ↦ poissonConfigMeasure (m n) (densityMeasure D f))`, showing that the
joint coupling hypothesis is canonically inhabited by coordinate evaluation `Function.eval`. -/
theorem nonasymptotic_coverage_infinitePi {d : ℕ} (hd : 0 < d) {r₀ M : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D) (hconn : IsConnected D)
    (hL : HasLipschitzBoundary r₀ M D) {f : EuclideanSpace ℝ (Fin d) → ℝ} {f_min K ε : ℝ}
    {m : ℕ → ℝ≥0} {r : ℕ → ℝ} (hf_cont : ContinuousOn f D) (hf_bdd : BddAbove (f '' D))
    (hf_one : ∫ x in D, f x = 1) (hf_min_pos : 0 < f_min) (hf_min_le : ∀ x ∈ D, f_min ≤ f x)
    (hK_pos : 0 < K) (hε_pos : 0 < ε) (hm_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) / K ≤ (m n : ℝ))
    (hr_pos : ∀ᶠ n : ℕ in atTop, 0 < r n) (hr_lim : Tendsto r atTop (𝓝 0))
    (hr_lb : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (f_min / (K * lipCoverConst M d ^ d)) * r n ^ d ≥
        2 * Real.log n + ε * Real.log (Real.log n)) :
    ∀ᵐ ω ∂Measure.infinitePi (fun n ↦ poissonConfigMeasure (m n) (densityMeasure D f)),
      ∃ N : ℕ, ∀ n ≥ N,
        (∀ i ∈ interiorCubeFinset D (r n / lipCoverConst M d),
          ((ω n).pts ∩ repCell D (r n / lipCoverConst M d)
            (lipCellRadius M d (r n / lipCoverConst M d)) i).Nonempty) ∧
        D ⊆ ⋃ x ∈ (ω n).pts, Metric.ball x (r n) :=
  nonasymptotic_coverage_of_hasLipschitzBoundary hd hDb hconn hL hf_cont hf_bdd hf_one hf_min_pos
    hf_min_le hK_pos hε_pos hm_ge hr_pos hr_lim hr_lb
    (X := fun n ω ↦ Function.eval n ω)
    fun n ↦ (measurePreserving_eval_infinitePi
      (fun k ↦ poissonConfigMeasure (m k) (densityMeasure D f)) n).hasLaw

end ProbabilityTheory

end Papers.arxiv_2309_09305
