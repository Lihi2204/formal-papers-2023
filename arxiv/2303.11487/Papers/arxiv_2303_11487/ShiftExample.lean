module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangzhou Cai, Dominik Kwietniak, Jian Li,
   Habibeh Pourmand, "On the properties of the mean orbital pseudo-metric", arXiv:2303.11487v1,
   https://arxiv.org/abs/2303.11487v1, DOI: https://doi.org/10.1016/j.jde.2022.02.019. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11487.ShiftBlockConstruction

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log

/-!
# Full-Shift Counterexample for Distribution Measures and Weyl Display Witness

Completes the binary full-shift counterexample showing that identical sets of distribution measures
$\hat{\omega}_T(x) = \hat{\omega}_T(y)$ do not imply $\bar{E}(x, y) = 0$ when $x$ is not a generic
point, together with a witness distinguishing the Section 1 display formula for $D_W$ from
`Papers.arxiv_2303_11487.weylDist`, all proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_11487.distributionMeasures_fullShift_shiftExampleX_eq`,
  `Papers.arxiv_2303_11487.distributionMeasures_fullShift_shiftExampleY_eq`: exact equalities
  $\hat{\omega}_S(x) = \hat{\omega}_S(y) = K$ for the alternating-block sequences.
* `Papers.arxiv_2303_11487.fastGrowingBlockLen`,
  `Papers.arxiv_2303_11487.fastGrowingBlockLen_pos`,
  `Papers.arxiv_2303_11487.tendsto_blockEnd_div_fastGrowingBlockLen`,
  `Papers.arxiv_2303_11487.exists_fullShift_distributionMeasures_eq_not_meanOrbitalDist_zero`:
  concrete witness with block lengths $a_n = 2^{n^2}$.
* `Papers.arxiv_2303_11487.section1WeylDisplay_lt_weylDist_witness`: witness showing the
  Section 1 display $\limsup_{n - m \to \infty} \frac{1}{n} \sum_{k=m}^n d(S^k x, S^k y) = 0$
  strictly disagrees with `Papers.arxiv_2303_11487.weylDist fullShiftMap x y = 1`.

## Source correspondence

* `arXiv:2303.11487v1`, Subsection 3.1:
  `Papers.arxiv_2303_11487.distributionMeasures_fullShift_shiftExampleX_eq`,
  `Papers.arxiv_2303_11487.distributionMeasures_fullShift_shiftExampleY_eq`,
  `Papers.arxiv_2303_11487.fastGrowingBlockLen`,
  `Papers.arxiv_2303_11487.exists_fullShift_distributionMeasures_eq_not_meanOrbitalDist_zero`.
* `arXiv:2303.11487v1`, Section 1 vs Section 4:
  `Papers.arxiv_2303_11487.section1WeylDisplay_lt_weylDist_witness`.

## Formalization Notes

* Section 1 displays $D_W$ with factor $\frac{1}{n}$ and upper sum index $n$ instead of
  $\frac{1}{n - m} \sum_{k=m}^{n-1}$ as used in Section 4;
  `Papers.arxiv_2303_11487.section1WeylDisplay_lt_weylDist_witness` shows the Section 1 display
  evaluates to `0` on a pair where `Papers.arxiv_2303_11487.weylDist` equals `1`.
-/

public section

namespace Papers.arxiv_2303_11487

open Dynamics Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal Topology

/-! ### Reverse inclusion $K \subseteq \hat{\omega}_S(x)$ and equality for $x$ and $y$ -/

section DistributionMeasures

private theorem abs_inv_mul_sum_sub_le_of_cylinder {f : (ℕ → Bool) →ᵇ ℝ} {z : ℕ → Bool}
    {N : ℕ} (hN : 0 < (N : ℝ)) {J : Finset ℕ} (hJ : J ⊆ Finset.range N)
    {y : ℕ → ℕ → Bool} {L : ℕ} (hcyl : ∀ j ∈ J, y j ∈ PiNat.cylinder z L) {δ ε : ℝ}
    (hL : (1 / 2 : ℝ) ^ L < δ) (hcont : ∀ ⦃w : ℕ → Bool⦄,
      @dist (ℕ → Bool) PiNat.metricSpace.toDist w z < δ → dist (f w) (f z) < ε) :
    |(N : ℝ)⁻¹ * ∑ j ∈ J, (f (y j) - f z)| ≤ ε := by
  let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hN.le)]
  have hsum_le : |∑ j ∈ J, (f (y j) - f z)| ≤ (J.card : ℝ) * ε := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j hj ↦ ?_).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]))
    have hdist_lt := (PiNat.mem_cylinder_iff_dist_le.mp (hcyl j hj)).trans_lt hL
    exact (by simpa [Real.dist_eq] using hcont hdist_lt : |f (y j) - f z| < ε).le
  have hcard_le : (J.card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Finset.card_le_card hJ).trans_eq (Finset.card_range N)
  have hε_nn : 0 ≤ ε := by
    have := hcont (w := z) (by simpa using hL.trans' (by positivity))
    rw [dist_self] at this; exact this.le
  calc (N : ℝ)⁻¹ * |∑ j ∈ J, (f (y j) - f z)|
      ≤ (N : ℝ)⁻¹ * ((J.card : ℝ) * ε) := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN.le)
    _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ε) := by gcongr
    _ = ε := by field_simp [hN.ne']

private theorem tendsto_occupationProbMeasure_of_cylinder_approx
    (y : ℕ → ℕ → Bool) (φ : ℕ → ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (μ : ProbabilityMeasure (ℕ → Bool)) (hμ : (μ : Measure (ℕ → Bool)) =
      ENNReal.ofReal α • Measure.dirac (fun _ : ℕ ↦ false) +
        ENNReal.ofReal (1 - α) • Measure.dirac (fun _ : ℕ ↦ true))
    (happrox : ∀ L : ℕ, ∃ J₀ J₁ : ℕ → Finset ℕ,
      (∀ m, J₀ m ⊆ Finset.range (φ m + 1)) ∧ (∀ m, J₁ m ⊆ Finset.range (φ m + 1)) ∧
      (∀ m, Disjoint (J₀ m) (J₁ m)) ∧
      (∀ m, ∀ j ∈ J₀ m, y j ∈ PiNat.cylinder (fun _ ↦ false) L) ∧
      (∀ m, ∀ j ∈ J₁ m, y j ∈ PiNat.cylinder (fun _ ↦ true) L) ∧
      Tendsto (fun m ↦ ((J₀ m).card : ℝ) / ((φ m + 1 : ℕ) : ℝ)) atTop (𝓝 α) ∧
      Tendsto (fun m ↦ ((J₁ m).card : ℝ) / ((φ m + 1 : ℕ) : ℝ)) atTop (𝓝 (1 - α))) :
    Tendsto (fun m ↦ occupationProbMeasure y (φ m)) atTop (𝓝 μ) := by
  let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  let z0 : ℕ → Bool := fun _ ↦ false
  let z1 : ℕ → Bool := fun _ ↦ true
  have hint_μ : ∫ z, f z ∂(μ : Measure (ℕ → Bool)) = α * f z0 + (1 - α) * f z1 := by
    rw [hμ, integral_add_measure ((f.integrable _).smul_measure ENNReal.ofReal_ne_top)
        ((f.integrable _).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal hα.1,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hα.2)]
  rw [hint_μ, Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ₀, hδ₀, hcont0⟩ := Metric.continuousAt_iff.mp
    (f.continuous.continuousAt (x := z0)) (ε / 4) (by positivity)
  obtain ⟨δ₁, hδ₁, hcont1⟩ := Metric.continuousAt_iff.mp
    (f.continuous.continuousAt (x := z1)) (ε / 4) (by positivity)
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one (lt_min hδ₀ hδ₁) one_half_lt_one
  obtain ⟨J₀, J₁, hJ₀_sub, hJ₁_sub, hdisj, hcyl0, hcyl1, hlim0, hlim1⟩ := happrox L
  let N : ℕ → ℕ := fun m ↦ φ m + 1
  let R : ℕ → Finset ℕ := fun m ↦ Finset.range (N m) \ (J₀ m ∪ J₁ m)
  have hcard_R : ∀ m, ((R m).card : ℝ) / (N m : ℝ) =
      1 - ((J₀ m).card : ℝ) / (N m : ℝ) - ((J₁ m).card : ℝ) / (N m : ℝ) := fun m ↦ by
    have hcard_tot : (R m).card + (J₀ m).card + (J₁ m).card = N m := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.union_subset (hJ₀_sub m) (hJ₁_sub m))
      dsimp only [R, N] at h1 ⊢
      rw [Finset.card_union_of_disjoint (hdisj m), Finset.card_range] at h1; omega
    have hN_ne : (N m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hcast : ((R m).card : ℝ) + ((J₀ m).card : ℝ) + ((J₁ m).card : ℝ) = (N m : ℝ) := by
      exact_mod_cast hcard_tot
    field_simp [hN_ne]; linarith
  have hlim_R : Tendsto (fun m ↦ ((R m).card : ℝ) / (N m : ℝ)) atTop (𝓝 0) := by
    have hlim_diff := ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim0).sub hlim1
    rw [show (1 - α - (1 - α) : ℝ) = 0 by ring] at hlim_diff
    exact hlim_diff.congr fun m ↦ (hcard_R m).symm
  let C : ℝ := ‖f‖ + 1
  have hC_pos : 0 < C := by positivity
  have hf_bd : ∀ w : ℕ → Bool, |f w| ≤ C := fun w ↦
    (Real.norm_eq_abs _).symm.le.trans ((f.norm_coe_le_norm w).trans (by linarith))
  have hε6C : 0 < ε / (6 * C) := by positivity
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hlim_R.eventually (gt_mem_nhds hε6C))
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hlim0 (ε / (6 * C)) hε6C
  obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp hlim1 (ε / (6 * C)) hε6C
  refine ⟨max M₀ (max M₁ M₂), fun m hm ↦ ?_⟩
  have hm0 : M₀ ≤ m := (le_max_left _ _).trans hm
  have hm1 : M₁ ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hm2 : M₂ ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  rw [coe_occupationProbMeasure,
    integral_occupationMeasure_real_of_stronglyMeasurable _ _ f.continuous.stronglyMeasurable]
  change |((N m : ℝ)⁻¹ * ∑ j ∈ Finset.range (N m), f (y j)) - (α * f z0 + (1 - α) * f z1)| < ε
  have hN_pos : (0 : ℝ) < N m := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hsplit : ∑ j ∈ Finset.range (N m), f (y j) =
      (∑ j ∈ J₀ m, f (y j)) + (∑ j ∈ J₁ m, f (y j)) + (∑ j ∈ R m, f (y j)) := by
    rw [← Finset.union_sdiff_of_subset (Finset.union_subset (hJ₀_sub m) (hJ₁_sub m)),
      Finset.sum_union disjoint_sdiff_self_right, Finset.sum_union (hdisj m)]
  have hdiff_eq : ((N m : ℝ)⁻¹ * ∑ j ∈ Finset.range (N m), f (y j)) - (α * f z0 + (1 - α) * f z1) =
      ((N m : ℝ)⁻¹ * ∑ j ∈ J₀ m, (f (y j) - f z0)) + ((N m : ℝ)⁻¹ * ∑ j ∈ J₁ m, (f (y j) - f z1)) +
      ((N m : ℝ)⁻¹ * ∑ j ∈ R m, f (y j)) + (((J₀ m).card : ℝ) / (N m : ℝ) - α) * f z0 +
      (((J₁ m).card : ℝ) / (N m : ℝ) - (1 - α)) * f z1 := by
    rw [hsplit]; simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp [hN_pos.ne']; ring
  have hterm0 := abs_inv_mul_sum_sub_le_of_cylinder hN_pos (hJ₀_sub m) (hcyl0 m)
    (hL.trans_le (min_le_left _ _)) hcont0
  have hterm1 := abs_inv_mul_sum_sub_le_of_cylinder hN_pos (hJ₁_sub m) (hcyl1 m)
    (hL.trans_le (min_le_right _ _)) hcont1
  have htermR : |(N m : ℝ)⁻¹ * ∑ j ∈ R m, f (y j)| < ε / 6 := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    have hsum_le : |∑ j ∈ R m, f (y j)| ≤ ((R m).card : ℝ) * C :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun j _ ↦ hf_bd (y j)).trans_eq (by simp))
    calc (N m : ℝ)⁻¹ * |∑ j ∈ R m, f (y j)|
        ≤ (N m : ℝ)⁻¹ * (((R m).card : ℝ) * C) := by gcongr
      _ = (((R m).card : ℝ) / (N m : ℝ)) * C := by ring
      _ < (ε / (6 * C)) * C := mul_lt_mul_of_pos_right (hM₀ m hm0) hC_pos
      _ = ε / 6 := by field_simp [hC_pos.ne']
  have htermC : ∀ (u β : ℝ) (z : ℕ → Bool), |u - β| < ε / (6 * C) → |(u - β) * f z| < ε / 6 :=
    fun u β z hlt ↦ by
      rw [abs_mul]
      calc |u - β| * |f z| ≤ |u - β| * C := by gcongr; exact hf_bd z
        _ < (ε / (6 * C)) * C := mul_lt_mul_of_pos_right hlt hC_pos
        _ = ε / 6 := by field_simp [hC_pos.ne']
  have htermC0 := htermC ((J₀ m).card / (N m : ℝ)) α z0
    (by dsimp only [N]; simpa only [Real.dist_eq] using hM₁ m hm1)
  have htermC1 := htermC ((J₁ m).card / (N m : ℝ)) (1 - α) z1
    (by dsimp only [N]; simpa only [Real.dist_eq] using hM₂ m hm2)
  have h5 : ∀ a1 a2 a3 a4 a5 : ℝ,
      |a1 + a2 + a3 + a4 + a5| ≤ |a1| + |a2| + |a3| + |a4| + |a5| := fun _ _ _ _ _ ↦
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)
  rw [hdiff_eq]; exact (h5 _ _ _ _ _).trans_lt (by linarith)

private theorem shiftExampleX_iterate_mem_cylinder {a : ℕ → ℕ} (n L j t : ℕ)
    (b : Bool) (hb : decide (n % 2 = 1) = b) (ht : t ≤ a n)
    (hlo : blockStart a n ≤ j) (hhi : j < blockStart a n + (t - L)) :
    fullShiftMap^[j] (shiftExampleX a) ∈ PiNat.cylinder (fun _ ↦ b) L := by
  rw [PiNat.mem_cylinder_iff]; intro i hi; rw [fullShiftMap_iterate_apply]
  have hji_lt : j + i < blockEnd a n := by rw [blockEnd_eq_blockStart_add]; omega
  rw [shiftExampleX_eq_of_mem_Ico a (hlo.trans (Nat.le_add_right j i)) hji_lt, hb]

private theorem tendsto_tsub_nat_div_of_tendsto {u N : ℕ → ℝ} {l : ℝ} (L : ℕ)
    (hu : Tendsto (fun m ↦ u m / N m) atTop (𝓝 l)) (hN_top : Tendsto N atTop atTop)
    (hN_pos : ∀ m, 0 < N m) {v : ℕ → ℕ} (hv : ∀ m, u m = (v m : ℝ)) :
    Tendsto (fun m ↦ ((v m - L : ℕ) : ℝ) / N m) atTop (𝓝 l) := by
  have hL : Tendsto (fun m ↦ (L : ℝ) / N m) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (L : ℝ))).mul (tendsto_inv_atTop_zero.comp hN_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hu.sub hL) hu
    (fun m ↦ ?_) (fun m ↦ ?_)
  · rw [← sub_div, hv m]; refine div_le_div_of_nonneg_right ?_ (hN_pos m).le
    by_cases hLv : L ≤ v m
    · rw [Nat.cast_sub hLv]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hLv), Nat.cast_zero]
      have : (v m : ℝ) < (L : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hLv
      linarith
  · rw [hv m]; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le (v m) L)) (hN_pos m).le

private theorem tendsto_cast_succ_atTop_of_strictMono {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Tendsto (fun m ↦ ((φ m + 1 : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun B ↦
    let ⟨M, hM⟩ := tendsto_atTop_atTop.mp hφ.tendsto_atTop B
    ⟨M, fun m hm ↦ by have := hM m hm; omega⟩)

private theorem mem_distributionMeasures_shiftExampleX_of_pos {a : ℕ → ℕ} (ha_pos : ∀ n, 0 < a n)
    (ha_dom : Tendsto (fun n ↦ (blockEnd a n : ℝ) / (a (n + 1) : ℝ)) atTop (𝓝 0))
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) {μ : ProbabilityMeasure (ℕ → Bool)}
    (hμ_eq : (μ : Measure (ℕ → Bool)) = ENNReal.ofReal α • Measure.dirac (fun _ : ℕ ↦ false) +
      ENNReal.ofReal (1 - α) • Measure.dirac (fun _ : ℕ ↦ true)) :
    μ ∈ distributionMeasures fullShiftMap (shiftExampleX a) := by
  let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  rw [mem_distributionMeasures_iff_exists_strictMono]
  let c : ℝ := (1 - α) / α
  have hc_nn : 0 ≤ c := div_nonneg (sub_nonneg.mpr hα_le) hα_pos.le
  have htwo_top : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun k hk ↦ by omega⟩
  have hdom_mul : Tendsto (fun k ↦ c * ((blockEnd a (2 * k) : ℝ) / (a (2 * k + 1) : ℝ)))
      atTop (𝓝 0) := by simpa using (ha_dom.comp htwo_top).const_mul c
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hdom_mul.eventually (gt_mem_nhds zero_lt_one))
  let idx : ℕ → ℕ := fun m ↦ m + M₀
  let t : ℕ → ℕ := fun m ↦ Nat.floor (c * (a (2 * idx m) : ℝ))
  have ht_le : ∀ m, t m ≤ a (2 * idx m + 1) := fun m ↦ by
    have ha_pos1 : (0 : ℝ) < a (2 * idx m + 1) := Nat.cast_pos.mpr (ha_pos _)
    have hle_end : (a (2 * idx m) : ℝ) ≤ (blockEnd a (2 * idx m) : ℝ) := by
      exact_mod_cast (by rw [blockEnd_eq_blockStart_add]; omega : a (2 * idx m) ≤ blockEnd a _)
    have h1 : c * ((a (2 * idx m) : ℝ) / (a (2 * idx m + 1) : ℝ)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle_end ha_pos1.le) hc_nn).trans
        (hM₀ (idx m) (by dsimp only [idx]; omega)).le
    rw [mul_div_assoc', div_le_one ha_pos1] at h1; exact Nat.floor_le_of_le h1
  let N : ℕ → ℕ := fun m ↦ blockEnd a (2 * idx m) + t m
  have hN_ge : ∀ m, 1 ≤ N m := fun m ↦
    (blockEnd_pos ha_pos (2 * idx m)).trans_le (Nat.le_add_right _ _)
  let φ : ℕ → ℕ := fun m ↦ N m - 1
  have hφ_add : ∀ m, φ m + 1 = N m := fun m ↦ Nat.sub_add_cancel (hN_ge m)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦ by
    have hle1 : N m ≤ blockEnd a (2 * idx m + 1) := by
      dsimp only [N]; rw [blockEnd_succ]; exact Nat.add_le_add_left (ht_le m) _
    have hlt2 := blockEnd_strictMono ha_pos
      (by dsimp only [idx]; omega : 2 * idx m + 1 < 2 * idx (m + 1))
    exact Nat.sub_lt_sub_right (hN_ge m) (hle1.trans_lt (hlt2.trans_le (Nat.le_add_right _ _)))
  have hN_pos : ∀ m : ℕ, 0 < ((φ m + 1 : ℕ) : ℝ) := fun m ↦ Nat.cast_pos.mpr (Nat.succ_pos _)
  have ha_ev_top : Tendsto (fun m ↦ (a (2 * idx m) : ℝ)) atTop atTop :=
    (tendsto_blockLen_atTop ha_pos ha_dom).comp
      (tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun m hm ↦ by dsimp only [idx]; omega⟩)
  have hstart_div : Tendsto (fun m ↦ (blockStart a (2 * idx m) : ℝ) / (a (2 * idx m) : ℝ))
      atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have heq : (fun m ↦ (blockStart a (2 * idx (m + 1)) : ℝ) / (a (2 * idx (m + 1)) : ℝ)) =
        fun m ↦ (blockEnd a (2 * idx (m + 1) - 1) : ℝ) / (a ((2 * idx (m + 1) - 1) + 1) : ℝ) :=
      funext fun m ↦ by
        have hsub : (2 * idx (m + 1) - 1) + 1 = 2 * idx (m + 1) :=
          Nat.sub_add_cancel (by dsimp only [idx]; omega)
        rw [← blockStart_succ, hsub]
    rw [heq]
    exact ha_dom.comp (tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun m hm ↦ by dsimp only [idx]; omega⟩)
  have ht_div : Tendsto (fun m ↦ (t m : ℝ) / (a (2 * idx m) : ℝ)) atTop (𝓝 c) := by
    have ha_real_pos : ∀ m, (0 : ℝ) < a (2 * idx m) := fun m ↦ Nat.cast_pos.mpr (ha_pos _)
    have hinv0 : Tendsto (fun m ↦ (1 : ℝ) / (a (2 * idx m) : ℝ)) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp ha_ev_top).congr fun _ ↦ (one_div _).symm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub hinv0)
      tendsto_const_nhds (fun m ↦ ?_) (fun m ↦ (div_le_iff₀ (ha_real_pos m)).mpr
        (Nat.floor_le (by positivity)))
    have hlt : c * (a (2 * idx m) : ℝ) - 1 < (t m : ℝ) := Nat.sub_one_lt_floor _
    calc c - (a (2 * idx m) : ℝ)⁻¹
        = (c * (a (2 * idx m) : ℝ) - 1) / (a (2 * idx m) : ℝ) := by field_simp [(ha_real_pos m).ne']
      _ ≤ (t m : ℝ) / (a (2 * idx m) : ℝ) := div_le_div_of_nonneg_right hlt.le (ha_real_pos m).le
  have hN_div_a :
      Tendsto (fun m ↦ ((φ m + 1 : ℕ) : ℝ) / (a (2 * idx m) : ℝ)) atTop (𝓝 (1 / α)) := by
    have heq : (fun m ↦ ((φ m + 1 : ℕ) : ℝ) / (a (2 * idx m) : ℝ)) = fun m ↦
        (blockStart a (2 * idx m) : ℝ) / (a (2 * idx m) : ℝ) + 1 +
          (t m : ℝ) / (a (2 * idx m) : ℝ) :=
      funext fun m ↦ by
        have ha_ne : (a (2 * idx m) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ha_pos _).ne'
        rw [hφ_add]; dsimp only [N]; rw [blockEnd_eq_blockStart_add, Nat.cast_add, Nat.cast_add]
        field_simp [ha_ne]
    rw [heq]
    have hlim := (hstart_div.add (tendsto_const_nhds (x := (1 : ℝ)))).add ht_div
    rwa [show (0 : ℝ) + 1 + c = 1 / α by dsimp only [c]; field_simp [hα_pos.ne']; ring] at hlim
  have ha_div_N : Tendsto (fun m ↦ (a (2 * idx m) : ℝ) / ((φ m + 1 : ℕ) : ℝ)) atTop (𝓝 α) := by
    have hinv := hN_div_a.inv₀ (one_div_ne_zero hα_pos.ne')
    rw [one_div, inv_inv] at hinv; exact hinv.congr fun _ ↦ inv_div _ _
  have ht_div_N : Tendsto (fun m ↦ (t m : ℝ) / ((φ m + 1 : ℕ) : ℝ)) atTop (𝓝 (1 - α)) := by
    have hq := ht_div.div hN_div_a (one_div_ne_zero hα_pos.ne')
    rw [show c / (1 / α) = 1 - α by dsimp only [c]; field_simp [hα_pos.ne']] at hq
    exact hq.congr fun m ↦ by
      rw [Pi.div_apply]
      have ha_ne : (a (2 * idx m) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ha_pos _).ne'
      have hN_ne : ((φ m + 1 : ℕ) : ℝ) ≠ 0 := (hN_pos m).ne'
      field_simp [ha_ne, hN_ne]
  refine ⟨φ, hφ_mono, tendsto_occupationProbMeasure_of_cylinder_approx
    (fun j ↦ fullShiftMap^[j] (shiftExampleX a)) φ ⟨hα_pos.le, hα_le⟩ μ hμ_eq fun L ↦ ?_⟩
  let J₀ : ℕ → Finset ℕ := fun m ↦
    Finset.Ico (blockStart a (2 * idx m)) (blockStart a (2 * idx m) + (a (2 * idx m) - L))
  let J₁ : ℕ → Finset ℕ := fun m ↦
    Finset.Ico (blockEnd a (2 * idx m)) (blockEnd a (2 * idx m) + (t m - L))
  have hN_top := tendsto_cast_succ_atTop_of_strictMono hφ_mono
  refine ⟨J₀, J₁, fun m j hj ↦ ?_, fun m j hj ↦ ?_, fun m ↦ ?_, fun m j hj ↦ ?_,
    fun m j hj ↦ ?_, ?_, ?_⟩
  · rw [Finset.mem_Ico] at hj; rw [Finset.mem_range, hφ_add]
    have hle : blockStart a (2 * idx m) + (a (2 * idx m) - L) ≤ blockEnd a (2 * idx m) := by
      rw [blockEnd_eq_blockStart_add]; omega
    dsimp only [N]; omega
  · rw [Finset.mem_Ico] at hj; rw [Finset.mem_range, hφ_add]; dsimp only [N]; omega
  · rw [Finset.disjoint_left]; intro j hj0 hj1; rw [Finset.mem_Ico] at hj0 hj1
    have hle : blockStart a (2 * idx m) + (a (2 * idx m) - L) ≤ blockEnd a (2 * idx m) := by
      rw [blockEnd_eq_blockStart_add]; omega
    omega
  · rw [Finset.mem_Ico] at hj; exact shiftExampleX_iterate_mem_cylinder (2 * idx m) L j
      (a (2 * idx m)) false (by simp) le_rfl hj.1 hj.2
  · rw [Finset.mem_Ico, ← blockStart_succ] at hj
    exact shiftExampleX_iterate_mem_cylinder (2 * idx m + 1) L j (t m) true
      (by simp [Nat.add_mod]) (ht_le m) hj.1 hj.2
  · exact (tendsto_tsub_nat_div_of_tendsto L ha_div_N hN_top hN_pos
      (v := fun m ↦ a (2 * idx m)) (fun _ ↦ rfl)).congr fun m ↦ by
      dsimp only [J₀]; rw [Nat.card_Ico, add_tsub_cancel_left]
  · exact (tendsto_tsub_nat_div_of_tendsto L ht_div_N hN_top hN_pos
      (v := t) (fun _ ↦ rfl)).congr fun m ↦ by
      dsimp only [J₁]; rw [Nat.card_Ico, add_tsub_cancel_left]

private theorem mem_distributionMeasures_shiftExampleX_of_Icc {a : ℕ → ℕ} (ha_pos : ∀ n, 0 < a n)
    (ha_dom : Tendsto (fun n ↦ (blockEnd a n : ℝ) / (a (n + 1) : ℝ)) atTop (𝓝 0))
    {μ : ProbabilityMeasure (ℕ → Bool)} (hμ : μ ∈ shiftAlternatingMixtures) :
    μ ∈ distributionMeasures fullShiftMap (shiftExampleX a) := by
  obtain ⟨α, hα, hμ_eq⟩ := mem_shiftAlternatingMixtures_iff.mp hμ
  rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
  · let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
    rw [mem_distributionMeasures_iff_exists_strictMono]
    have htwo_top : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
      tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun k hk ↦ by omega⟩
    let φ : ℕ → ℕ := fun m ↦ blockEnd a (2 * m + 1) - 1
    have hφ_pos : ∀ m, 1 ≤ blockEnd a (2 * m + 1) := fun m ↦ blockEnd_pos ha_pos (2 * m + 1)
    have hφ_add : ∀ m, φ m + 1 = blockEnd a (2 * m + 1) := fun m ↦ Nat.sub_add_cancel (hφ_pos m)
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦
      Nat.sub_lt_sub_right (hφ_pos m) (blockEnd_strictMono ha_pos (by omega))
    have hN_pos : ∀ m : ℕ, 0 < ((φ m + 1 : ℕ) : ℝ) := fun m ↦ Nat.cast_pos.mpr (Nat.succ_pos _)
    have hratio : Tendsto (fun m ↦ (a (2 * m + 1) : ℝ) / ((φ m + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have heq : (fun m ↦ (a (2 * m + 1) : ℝ) / ((φ m + 1 : ℕ) : ℝ)) =
          fun m ↦ 1 / ((blockEnd a (2 * m) : ℝ) / (a (2 * m + 1) : ℝ) + 1) := funext fun m ↦ by
        have ha_ne : (a (2 * m + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ha_pos _).ne'
        rw [hφ_add, blockEnd_succ, Nat.cast_add]; field_simp [ha_ne]
      rw [heq]
      have hlim := (tendsto_const_nhds (x := (1 : ℝ))).div
        ((ha_dom.comp htwo_top).add (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num)
      rwa [show (1 : ℝ) / (0 + 1) = 1 by norm_num] at hlim
    refine ⟨φ, hφ_mono, tendsto_occupationProbMeasure_of_cylinder_approx
      (fun j ↦ fullShiftMap^[j] (shiftExampleX a)) φ hα μ hμ_eq fun L ↦ ?_⟩
    let J₁ : ℕ → Finset ℕ := fun m ↦
      Finset.Ico (blockEnd a (2 * m)) (blockEnd a (2 * m) + (a (2 * m + 1) - L))
    refine ⟨fun _ ↦ ∅, J₁, fun _ ↦ Finset.empty_subset _, fun m j hj ↦ ?_,
      fun _ ↦ Finset.disjoint_empty_left _, fun _ _ hj ↦ (Finset.notMem_empty _ hj).elim,
      fun m j hj ↦ ?_, by simp, ?_⟩
    · rw [Finset.mem_Ico] at hj; rw [Finset.mem_range, hφ_add, blockEnd_succ]; omega
    · rw [Finset.mem_Ico, ← blockStart_succ] at hj
      exact shiftExampleX_iterate_mem_cylinder (2 * m + 1) L j (a (2 * m + 1)) true
        (by simp [Nat.add_mod]) le_rfl hj.1 hj.2
    · simpa only [sub_zero] using (tendsto_tsub_nat_div_of_tendsto L hratio
        (tendsto_cast_succ_atTop_of_strictMono hφ_mono) hN_pos
        (v := fun m ↦ a (2 * m + 1)) (fun _ ↦ rfl)).congr fun m ↦ by
        dsimp only [J₁]; rw [Nat.card_Ico, add_tsub_cancel_left]
  · exact mem_distributionMeasures_shiftExampleX_of_pos ha_pos ha_dom hα_pos hα.2 hμ_eq

/-- Exact characterization of the set of distribution measures of `shiftExampleX a` under
`fullShiftMap`: $\hat{\omega}_S(x) = K$. -/
theorem distributionMeasures_fullShift_shiftExampleX_eq {a : ℕ → ℕ} (ha_pos : ∀ n, 0 < a n)
    (ha_dom : Tendsto (fun n ↦ (blockEnd a n : ℝ) / (a (n + 1) : ℝ)) atTop (𝓝 0)) :
    distributionMeasures fullShiftMap (shiftExampleX a) = shiftAlternatingMixtures :=
  Set.Subset.antisymm (distributionMeasures_fullShift_shiftExampleX_subset ha_pos ha_dom)
    (fun _ hμ ↦ mem_distributionMeasures_shiftExampleX_of_Icc ha_pos ha_dom hμ)

/-- Exact characterization of the set of distribution measures of `shiftExampleY a` under
`fullShiftMap`: $\hat{\omega}_S(y) = K$. -/
theorem distributionMeasures_fullShift_shiftExampleY_eq {a : ℕ → ℕ} (ha_pos : ∀ n, 0 < a n)
    (ha_dom : Tendsto (fun n ↦ (blockEnd a n : ℝ) / (a (n + 1) : ℝ)) atTop (𝓝 0)) :
    distributionMeasures fullShiftMap (shiftExampleY a) = shiftAlternatingMixtures := by
  let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  let flipAll : (ℕ → Bool) ≃ₜ (ℕ → Bool) :=
    { toFun := fun z i ↦ !(z i), invFun := fun z i ↦ !(z i)
      left_inv := fun z ↦ funext fun i ↦ Bool.not_not (z i)
      right_inv := fun z ↦ funext fun i ↦ Bool.not_not (z i)
      continuous_toFun :=
        continuous_pi fun i ↦ continuous_of_discreteTopology.comp (continuous_apply i)
      continuous_invFun := continuous_pi fun i ↦
        continuous_of_discreteTopology.comp (continuous_apply i) }
  have hflip_invol : ∀ z : ℕ → Bool, flipAll (flipAll z) = z := fun z ↦
    funext fun i ↦ Bool.not_not (z i)
  let flipC : C(ℕ → Bool, ℕ → Bool) := ⟨flipAll, flipAll.continuous⟩
  let mapFlip : ProbabilityMeasure (ℕ → Bool) → ProbabilityMeasure (ℕ → Bool) := fun μ ↦
    ⟨(μ : Measure (ℕ → Bool)).map flipAll,
      (Measure.isProbabilityMeasure_map_iff flipAll.continuous.measurable.aemeasurable).mpr
        inferInstance⟩
  have hmapFlip_invol : ∀ μ : ProbabilityMeasure (ℕ → Bool), mapFlip (mapFlip μ) = μ := fun μ ↦ by
    apply ProbabilityMeasure.toMeasure_injective
    change ((μ : Measure (ℕ → Bool)).map flipAll).map flipAll = (μ : Measure (ℕ → Bool))
    rw [Measure.map_map flipAll.continuous.measurable flipAll.continuous.measurable,
      show (flipAll ∘ flipAll : (ℕ → Bool) → (ℕ → Bool)) = id from funext hflip_invol,
      Measure.map_id]
  have hY_eq_flip : shiftExampleY a = flipAll (shiftExampleX a) := by
    ext k; simp [flipAll, shiftExampleY_apply]
  have hcomm_iter : ∀ (j : ℕ) (z : ℕ → Bool),
      fullShiftMap^[j] (flipAll z) = flipAll (fullShiftMap^[j] z) := fun j z ↦ by
    ext i; simp [flipAll, fullShiftMap_iterate_apply]
  have hmem_iff : ∀ μ : ProbabilityMeasure (ℕ → Bool),
      μ ∈ distributionMeasures fullShiftMap (shiftExampleY a) ↔
        mapFlip μ ∈ distributionMeasures fullShiftMap (shiftExampleX a) := fun μ ↦ by
    simp only [mem_distributionMeasures_iff_exists_strictMono]
    have htend_iff : ∀ φ : ℕ → ℕ,
        Tendsto (fun k ↦ occupationProbMeasure (fun j ↦ fullShiftMap^[j] (shiftExampleY a)) (φ k))
          atTop (𝓝 μ) ↔
        Tendsto (fun k ↦ occupationProbMeasure (fun j ↦ fullShiftMap^[j] (shiftExampleX a)) (φ k))
          atTop (𝓝 (mapFlip μ)) := fun φ ↦ by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto,
        ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      have hcongr_occ : ∀ (f : (ℕ → Bool) →ᵇ ℝ) (N : ℕ),
          ∫ z, f z ∂(occupationProbMeasure (fun j ↦ fullShiftMap^[j] (shiftExampleY a)) N :
              Measure (ℕ → Bool)) = ∫ z, (f ∘ flipAll) z ∂(occupationProbMeasure
              (fun j ↦ fullShiftMap^[j] (shiftExampleX a)) N : Measure (ℕ → Bool)) := fun f N ↦ by
        rw [coe_occupationProbMeasure, coe_occupationProbMeasure,
          integral_occupationMeasure_real_of_stronglyMeasurable _ _ f.continuous.stronglyMeasurable,
          integral_occupationMeasure_real_of_stronglyMeasurable _ _
            (f.continuous.comp flipAll.continuous).stronglyMeasurable]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Function.comp_apply, hY_eq_flip, hcomm_iter]
      have hcongr_μ : ∀ f : (ℕ → Bool) →ᵇ ℝ, ∫ z, f z ∂(μ : Measure (ℕ → Bool)) =
          ∫ z, (f ∘ flipAll) z ∂(mapFlip μ : Measure (ℕ → Bool)) := fun f ↦ by
        change ∫ z, f z ∂(μ : Measure (ℕ → Bool)) =
          ∫ z, (f ∘ flipAll) z ∂((μ : Measure (ℕ → Bool)).map flipAll)
        rw [integral_map flipAll.continuous.measurable.aemeasurable
          (f.continuous.comp flipAll.continuous).aestronglyMeasurable]
        exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
          change f z = f (flipAll (flipAll z)); rw [hflip_invol z])
      have hcomp_flip : ∀ (f : (ℕ → Bool) →ᵇ ℝ) (z : ℕ → Bool),
          (f.compContinuous flipC ∘ flipAll) z = f z := fun f z ↦ by
        dsimp only [Function.comp_apply, flipC]
        rw [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, hflip_invol z]
      refine ⟨fun h f ↦ ?_, fun h f ↦ ?_⟩
      · have h1 := h (f.compContinuous flipC)
        have heq1 : (fun k ↦ ∫ z, f.compContinuous flipC z ∂(occupationProbMeasure
            (fun j ↦ fullShiftMap^[j] (shiftExampleY a)) (φ k) : Measure (ℕ → Bool))) =
            fun k ↦ ∫ z, f z ∂(occupationProbMeasure
              (fun j ↦ fullShiftMap^[j] (shiftExampleX a)) (φ k) : Measure (ℕ → Bool)) :=
          funext fun k ↦ (hcongr_occ (f.compContinuous flipC) (φ k)).trans
            (congrArg (fun g ↦ ∫ z, g z ∂_) (funext (hcomp_flip f)))
        have heq2 : ∫ z, f.compContinuous flipC z ∂(μ : Measure (ℕ → Bool)) =
            ∫ z, f z ∂(mapFlip μ : Measure (ℕ → Bool)) :=
          (hcongr_μ (f.compContinuous flipC)).trans
            (congrArg (fun g ↦ ∫ z, g z ∂_) (funext (hcomp_flip f)))
        rwa [heq1, heq2] at h1
      · rw [hcongr_μ f]
        exact (h (f.compContinuous flipC)).congr fun k ↦ (hcongr_occ f (φ k)).symm
    exact ⟨fun ⟨φ, hφ, hlim⟩ ↦ ⟨φ, hφ, (htend_iff φ).mp hlim⟩,
      fun ⟨φ, hφ, hlim⟩ ↦ ⟨φ, hφ, (htend_iff φ).mpr hlim⟩⟩
  have hmix_iff : ∀ μ : ProbabilityMeasure (ℕ → Bool),
      mapFlip μ ∈ shiftAlternatingMixtures ↔ μ ∈ shiftAlternatingMixtures := by
    have hmap_mix : ∀ ν : ProbabilityMeasure (ℕ → Bool),
        ν ∈ shiftAlternatingMixtures → mapFlip ν ∈ shiftAlternatingMixtures := fun ν hν ↦ by
      obtain ⟨α, hα, hν_eq⟩ := mem_shiftAlternatingMixtures_iff.mp hν
      refine mem_shiftAlternatingMixtures_iff.mpr
        ⟨1 - α, ⟨sub_nonneg.mpr hα.2, by linarith [hα.1]⟩, ?_⟩
      change (ν : Measure (ℕ → Bool)).map flipAll = _
      rw [hν_eq, Measure.map_add _ _ flipAll.continuous.measurable, Measure.map_smul,
        Measure.map_smul, Measure.map_dirac' flipAll.continuous.measurable,
        Measure.map_dirac' flipAll.continuous.measurable]
      · have hf0 : flipAll (fun _ : ℕ ↦ false) = fun _ : ℕ ↦ true := by ext; simp [flipAll]
        have hf1 : flipAll (fun _ : ℕ ↦ true) = fun _ : ℕ ↦ false := by ext; simp [flipAll]
        rw [hf0, hf1, sub_sub_cancel, add_comm]
      all_goals exact flipAll.continuous.measurable.aemeasurable
    intro μ; refine ⟨fun h ↦ ?_, hmap_mix μ⟩
    rw [← hmapFlip_invol μ]; exact hmap_mix (mapFlip μ) h
  ext μ; rw [hmem_iff μ, distributionMeasures_fullShift_shiftExampleX_eq ha_pos ha_dom, hmix_iff μ]

end DistributionMeasures

/-! ### Concrete witness with block lengths $2^{n^2}$ -/

section ConcreteWitness

/-- Concrete fast-growing block length sequence $a_n = 2^{n^2}$. -/
def fastGrowingBlockLen (n : ℕ) : ℕ := 2 ^ (n ^ 2)

theorem fastGrowingBlockLen_def : fastGrowingBlockLen = fun n ↦ 2 ^ (n ^ 2) := by rfl

@[simp, grind =]
theorem fastGrowingBlockLen_apply (n : ℕ) : fastGrowingBlockLen n = 2 ^ (n ^ 2) := by rfl

/-- Positivity of `fastGrowingBlockLen`. -/
theorem fastGrowingBlockLen_pos (n : ℕ) : 0 < fastGrowingBlockLen n := by
  simp only [fastGrowingBlockLen_apply]; positivity

private theorem add_one_le_two_pow : ∀ n : ℕ, n + 1 ≤ 2 ^ n
  | 0 => by norm_num
  | n + 1 => by have ih := add_one_le_two_pow n; rw [pow_succ']; omega

/-- Asymptotic dominance `blockEnd fastGrowingBlockLen n / fastGrowingBlockLen (n + 1) → 0`. -/
theorem tendsto_blockEnd_div_fastGrowingBlockLen :
    Tendsto (fun n ↦ (blockEnd fastGrowingBlockLen n : ℝ) /
      (fastGrowingBlockLen (n + 1) : ℝ)) atTop (𝓝 0) := by
  have hhalf : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (1 / 2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhalf
    (fun _ ↦ by positivity) fun n ↦ ?_
  have hsum_le : blockEnd fastGrowingBlockLen n ≤ (n + 1) * 2 ^ (n ^ 2) :=
    calc blockEnd fastGrowingBlockLen n
        = ∑ k ∈ Finset.range (n + 1), 2 ^ (k ^ 2) := by
          rw [blockEnd_apply]; simp [fastGrowingBlockLen_apply]
      _ ≤ ∑ _k ∈ Finset.range (n + 1), 2 ^ (n ^ 2) := Finset.sum_le_sum fun k hk ↦
          Nat.pow_le_pow_right (by norm_num)
            (Nat.pow_le_pow_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) 2)
      _ = (n + 1) * 2 ^ (n ^ 2) := by simp
  have hpow_split : fastGrowingBlockLen (n + 1) = 2 ^ (n ^ 2) * 2 ^ (2 * n + 1) := by
    simp only [fastGrowingBlockLen_apply]; rw [← pow_add]; congr 1; ring
  have hdiv_le : (blockEnd fastGrowingBlockLen n : ℝ) / (fastGrowingBlockLen (n + 1) : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * n + 1) := by
    have h1 : (blockEnd fastGrowingBlockLen n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n ^ 2) := by
      exact_mod_cast hsum_le
    have h2 : (fastGrowingBlockLen (n + 1) : ℝ) = (2 : ℝ) ^ (n ^ 2) * (2 : ℝ) ^ (2 * n + 1) := by
      exact_mod_cast hpow_split
    rw [h2, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (blockEnd fastGrowingBlockLen n : ℝ) * (2 : ℝ) ^ (2 * n + 1)
        ≤ (((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n ^ 2)) * (2 : ℝ) ^ (2 * n + 1) := by gcongr
      _ = ((n + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (n ^ 2) * (2 : ℝ) ^ (2 * n + 1)) := by ring
  refine hdiv_le.trans ?_
  have hn_le : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast add_one_le_two_pow n
  calc ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * n + 1)
      ≤ (2 : ℝ) ^ n / (2 : ℝ) ^ (2 * n + 1) := by gcongr
    _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
        rw [pow_add, pow_one, show 2 * n = n + n by ring, pow_add, one_div, inv_pow]; field_simp

/-- **Full-shift counterexample**: there exist sequences `x, y : ℕ → Bool` under `fullShiftMap`
having identical distribution measures and compact hyperspace representations, neither being a
generic point, yet with `meanOrbitalDist fullShiftMap x y = 1`. -/
theorem exists_fullShift_distributionMeasures_eq_not_meanOrbitalDist_zero :
    let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
    ∃ x y : ℕ → Bool,
      distributionMeasures fullShiftMap x = distributionMeasures fullShiftMap y ∧
      distributionMeasuresCompacts fullShiftMap x = distributionMeasuresCompacts fullShiftMap y ∧
      ¬ (∃ μ, IsGenericPoint fullShiftMap x μ) ∧
      meanOrbitalDist fullShiftMap x y = 1 := by
  let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  let x := shiftExampleX fastGrowingBlockLen
  let y := shiftExampleY fastGrowingBlockLen
  have hdx : distributionMeasures fullShiftMap x = shiftAlternatingMixtures :=
    distributionMeasures_fullShift_shiftExampleX_eq fastGrowingBlockLen_pos
      tendsto_blockEnd_div_fastGrowingBlockLen
  have hdist_eq : distributionMeasures fullShiftMap x = distributionMeasures fullShiftMap y :=
    hdx.trans (distributionMeasures_fullShift_shiftExampleY_eq fastGrowingBlockLen_pos
      tendsto_blockEnd_div_fastGrowingBlockLen).symm
  have hcomp_eq :
      distributionMeasuresCompacts fullShiftMap x = distributionMeasuresCompacts fullShiftMap y :=
    SetLike.coe_injective (by simp only [coe_distributionMeasuresCompacts, hdist_eq])
  have hnot_gen : ¬ (∃ μ, IsGenericPoint fullShiftMap x μ) := by
    rintro ⟨μ, hμ⟩
    have hsing := (isGenericPoint_iff_distributionMeasures_eq_singleton.mp hμ).symm.trans hdx
    let δ₀ : ProbabilityMeasure (ℕ → Bool) :=
      ⟨Measure.dirac (fun _ : ℕ ↦ false), Measure.dirac.isProbabilityMeasure⟩
    let δ₁ : ProbabilityMeasure (ℕ → Bool) :=
      ⟨Measure.dirac (fun _ : ℕ ↦ true), Measure.dirac.isProbabilityMeasure⟩
    have h01 : δ₀ = δ₁ :=
      (Set.mem_singleton_iff.mp (hsing ▸ mem_shiftAlternatingMixtures_iff.mpr
        ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [δ₀]⟩)).trans
        (Set.mem_singleton_iff.mp (hsing ▸ mem_shiftAlternatingMixtures_iff.mpr
          ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [δ₁]⟩)).symm
    have hmeas_eq := congrArg (fun p : ProbabilityMeasure (ℕ → Bool) ↦
      (p : Measure (ℕ → Bool)) {fun _ : ℕ ↦ false}) h01
    have hne : (fun _ : ℕ ↦ false) ≠ (fun _ : ℕ ↦ true) := fun h ↦ Bool.false_ne_true (congrFun h 0)
    simp [δ₀, δ₁, Measure.dirac_apply', hne.symm] at hmeas_eq
  exact ⟨x, y, hdist_eq, hcomp_eq, hnot_gen,
    meanOrbitalDist_fullShift_shiftExample_eq_one fastGrowingBlockLen_pos
      tendsto_blockEnd_div_fastGrowingBlockLen⟩

end ConcreteWitness

/-! ### Unnormalized $D_W$ display counterexample -/

section WeylDisplayCounterexample

private theorem sum_range_half_pow_sub_le_one :
    ∀ M : ℕ, ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (M - k) ≤ 1
  | 0 => by simp
  | M + 1 => by
    rw [Finset.sum_range_succ, Nat.add_sub_self_left, pow_one]
    have hsplit : ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (M + 1 - k) =
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (M - k) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < M := Finset.mem_range.mp hk
      rw [show M + 1 - k = (M - k) + 1 by omega, pow_succ']
    rw [hsplit]; linarith [sum_range_half_pow_sub_le_one M]

private theorem le_four_pow : ∀ r : ℕ, 1 ≤ r → r ≤ 4 ^ r
  | 0, hr => absurd hr (by omega)
  | 1, _ => by norm_num
  | r + 2, _ => by
    have ih := le_four_pow (r + 1) (by omega)
    have hpow : 4 ^ (r + 2) = 4 * 4 ^ (r + 1) := by rw [pow_succ']
    omega

private theorem sum_Icc_zero_dist_section1_le (x y : ℕ → Bool) (hx : x = fun _ ↦ false)
    (hy : ∀ i, y i = true ↔ ∃ r ∈ Finset.Icc 1 i, 4 ^ r ≤ i ∧ i < 4 ^ r + 2 ^ r) (n : ℕ) :
    let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
    ∑ k ∈ Finset.Icc 0 n, dist (fullShiftMap^[k] x) (fullShiftMap^[k] y) ≤
      3 * (2 : ℝ) ^ Nat.log 4 n := by
  let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  dsimp only
  set t := Nat.log 4 n
  have hn_lt : n < 4 ^ (t + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hy_true_pow : ∀ r : ℕ, 1 ≤ r → y (4 ^ r) = true := fun r hr ↦
    (hy (4 ^ r)).mpr ⟨r, Finset.mem_Icc.mpr ⟨hr, le_four_pow r hr⟩, le_rfl,
      lt_add_of_pos_right _ (by positivity)⟩
  let S := (Finset.Icc 0 n).filter (fun k ↦ y k = true)
  let T := (Finset.Icc 0 n).filter (fun k ↦ ¬ y k = true)
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 0 n) (fun k ↦ y k = true)
    fun k ↦ dist (fullShiftMap^[k] x) (fullShiftMap^[k] y)).symm
  have hS_sub : S ⊆ (Finset.Icc 1 t).biUnion (fun r ↦ Finset.Ico (4 ^ r) (4 ^ r + 2 ^ r)) := by
    intro k hk; simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨r, hr_mem, hr_lo, hr_hi⟩ := (hy k).mp hk.2; rw [Finset.mem_Icc] at hr_mem
    have hr_le : r ≤ t := by
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).mp
        (hr_lo.trans_lt (hk.1.2.trans_lt hn_lt)); omega
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr_mem.1, hr_le⟩,
      Finset.mem_Ico.mpr ⟨hr_lo, hr_hi⟩⟩
  have hS_card : S.card ≤ 2 ^ (t + 1) := by
    have hgeom : ∀ m : ℕ, ∑ r ∈ Finset.range m, 2 ^ r + 1 = 2 ^ m := fun m ↦ by
      induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, pow_succ']; omega
    calc S.card
        ≤ ((Finset.Icc 1 t).biUnion (fun r ↦ Finset.Ico (4 ^ r) (4 ^ r + 2 ^ r))).card :=
          Finset.card_le_card hS_sub
      _ ≤ ∑ r ∈ Finset.Icc 1 t, (Finset.Ico (4 ^ r) (4 ^ r + 2 ^ r)).card := Finset.card_biUnion_le
      _ = ∑ r ∈ Finset.Icc 1 t, 2 ^ r :=
          Finset.sum_congr rfl fun r _ ↦ by rw [Nat.card_Ico, add_tsub_cancel_left]
      _ ≤ ∑ r ∈ Finset.range (t + 1), 2 ^ r := Finset.sum_le_sum_of_subset fun r hr ↦ by
          rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
      _ ≤ 2 ^ (t + 1) := by have := hgeom (t + 1); omega
  have hS_sum : ∑ k ∈ S, dist (fullShiftMap^[k] x) (fullShiftMap^[k] y) ≤ (2 : ℝ) ^ (t + 1) :=
    (Finset.sum_le_sum fun _ _ ↦ PiNat.dist_le_one _ _).trans
      ((by simp : ∑ _k ∈ S, (1 : ℝ) = (S.card : ℝ)).le.trans (by exact_mod_cast hS_card))
  have hT_point : ∀ k ∈ T, ∃ r ∈ Finset.Icc 1 (t + 1), k < 4 ^ r ∧
      dist (fullShiftMap^[k] x) (fullShiftMap^[k] y) = (1 / 2 : ℝ) ^ (4 ^ r - k) := by
    intro k hk; simp only [T, Finset.mem_filter, Finset.mem_Icc] at hk
    have hk_false : y k = false := Bool.eq_false_iff.mpr hk.2
    have hex : ∃ i : ℕ, k ≤ i ∧ y i = true :=
      ⟨4 ^ (t + 1), (hk.1.2.trans_lt hn_lt).le, hy_true_pow (t + 1) (by omega)⟩
    classical
    let i₀ := Nat.find hex
    have hi₀_spec : k ≤ i₀ ∧ y i₀ = true := Nat.find_spec hex
    have hi₀_le : i₀ ≤ 4 ^ (t + 1) :=
      Nat.find_min' hex ⟨(hk.1.2.trans_lt hn_lt).le, hy_true_pow (t + 1) (by omega)⟩
    have hk_lt_i₀ : k < i₀ := by
      rcases eq_or_lt_of_le hi₀_spec.1 with heq | hlt
      · rw [← heq] at hi₀_spec; rw [hi₀_spec.2] at hk_false; exact absurd hk_false (by decide)
      · exact hlt
    obtain ⟨r, hr_mem, hr_lo, hr_hi⟩ := (hy i₀).mp hi₀_spec.2; rw [Finset.mem_Icc] at hr_mem
    have hi₀_eq : i₀ = 4 ^ r := by
      by_contra hne
      have hgt : 4 ^ r < i₀ := lt_of_le_of_ne hr_lo (Ne.symm hne)
      exact Nat.find_min hex (by omega : i₀ - 1 < i₀) ⟨by omega, (hy (i₀ - 1)).mpr
        ⟨r, Finset.mem_Icc.mpr ⟨hr_mem.1, (le_four_pow r hr_mem.1).trans (by omega)⟩,
          by omega, by omega⟩⟩
    have hk4r : k < 4 ^ r := hi₀_eq ▸ hk_lt_i₀
    have hy4r : y (4 ^ r) = true := hi₀_eq ▸ hi₀_spec.2
    refine ⟨r, Finset.mem_Icc.mpr ⟨hr_mem.1,
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < 4)).mp (hi₀_eq ▸ hi₀_le)⟩, hk4r, ?_⟩
    have hne_seq : fullShiftMap^[k] x ≠ fullShiftMap^[k] y := fun h ↦ by
      have h0 := congrFun h (4 ^ r - k)
      rw [fullShiftMap_iterate_apply, fullShiftMap_iterate_apply,
        Nat.add_sub_cancel' hk4r.le, hx, hy4r] at h0
      exact Bool.false_ne_true h0
    have hfd_eq : PiNat.firstDiff (fullShiftMap^[k] x) (fullShiftMap^[k] y) = 4 ^ r - k := by
      apply le_antisymm
      · by_contra hgt; push Not at hgt
        have h0 := PiNat.apply_eq_of_lt_firstDiff hgt
        rw [fullShiftMap_iterate_apply, fullShiftMap_iterate_apply,
          Nat.add_sub_cancel' hk4r.le, hx, hy4r] at h0
        exact Bool.false_ne_true h0
      · rw [← PiNat.mem_cylinder_iff_le_firstDiff hne_seq]; intro j hj
        have hkj_false : y (k + j) = false := by
          by_contra hnot
          exact Nat.find_min hex (by omega : k + j < i₀)
            ⟨Nat.le_add_right k j, Bool.eq_true_of_not_eq_false hnot⟩
        rw [fullShiftMap_iterate_apply, fullShiftMap_iterate_apply, hx, hkj_false]
    change @dist (ℕ → Bool) PiNat.dist _ _ = _; rw [PiNat.dist_eq_of_ne hne_seq, hfd_eq]
  have hT_sum : ∑ k ∈ T, dist (fullShiftMap^[k] x) (fullShiftMap^[k] y) ≤ (t : ℝ) + 1 :=
    calc ∑ k ∈ T, dist (fullShiftMap^[k] x) (fullShiftMap^[k] y)
        ≤ ∑ k ∈ T, ∑ r ∈ Finset.Icc 1 (t + 1),
            (if k < 4 ^ r then (1 / 2 : ℝ) ^ (4 ^ r - k) else 0) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          obtain ⟨r, hr_mem, hk_lt, hdist⟩ := hT_point k hk; rw [hdist]
          exact Finset.single_le_sum (fun _ _ ↦ by positivity) hr_mem |>.trans_eq' (by simp [hk_lt])
      _ ≤ ∑ k ∈ Finset.Icc 0 n, ∑ r ∈ Finset.Icc 1 (t + 1),
            (if k < 4 ^ r then (1 / 2 : ℝ) ^ (4 ^ r - k) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
      _ = ∑ r ∈ Finset.Icc 1 (t + 1), ∑ k ∈ Finset.Icc 0 n,
            (if k < 4 ^ r then (1 / 2 : ℝ) ^ (4 ^ r - k) else 0) := Finset.sum_comm
      _ ≤ ∑ r ∈ Finset.Icc 1 (t + 1), ∑ k ∈ Finset.range (4 ^ r), (1 / 2 : ℝ) ^ (4 ^ r - k) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have hsub_sum := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun k ↦ (1 / 2 : ℝ) ^ (4 ^ r - k))
            (s := (Finset.Icc 0 n).filter (fun k ↦ k < 4 ^ r)) (t := Finset.range (4 ^ r))
            (fun k hk ↦ by rw [Finset.mem_filter] at hk; exact Finset.mem_range.mpr hk.2)
            fun _ _ _ ↦ by positivity
          simpa [Finset.sum_ite, Finset.filter_mem_eq_inter] using hsub_sum
      _ ≤ ∑ _r ∈ Finset.Icc 1 (t + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun r _ ↦ sum_range_half_pow_sub_le_one (4 ^ r)
      _ = (t : ℝ) + 1 := by simp [Nat.card_Icc]
  have ht_le_pow : (t : ℝ) + 1 ≤ (2 : ℝ) ^ t := by exact_mod_cast add_one_le_two_pow t
  calc ∑ k ∈ Finset.Icc 0 n, dist (fullShiftMap^[k] x) (fullShiftMap^[k] y)
      = (∑ k ∈ S, dist (fullShiftMap^[k] x) (fullShiftMap^[k] y)) +
          ∑ k ∈ T, dist (fullShiftMap^[k] x) (fullShiftMap^[k] y) := hsplit
    _ ≤ (2 : ℝ) ^ (t + 1) + ((t : ℝ) + 1) := add_le_add hS_sum hT_sum
    _ ≤ 2 * (2 : ℝ) ^ t + (2 : ℝ) ^ t := by rw [pow_succ']; linarith
    _ = 3 * (2 : ℝ) ^ t := by ring

/-- **Weyl display normalization counterexample**: there exist sequences `x, y : ℕ → Bool` under
`fullShiftMap` such that `weylDist fullShiftMap x y = 1`, whereas the unnormalized display with
factor `(p.2 : ℝ)⁻¹` and upper index `p.2` evaluates to `0`. -/
theorem section1WeylDisplay_lt_weylDist_witness :
    let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
    let x : ℕ → Bool := fun _ ↦ false
    let y : ℕ → Bool := fun i ↦
      decide (0 < ((Finset.Icc 1 i).filter (fun r ↦ 4 ^ r ≤ i ∧ i < 4 ^ r + 2 ^ r)).card)
    weylDist fullShiftMap x y = 1 ∧
      limsup (fun L : ℕ ↦ sSup ((fun p : ℕ × ℕ ↦
        (p.2 : ℝ)⁻¹ * ∑ k ∈ Finset.Icc p.1 p.2,
          dist (fullShiftMap^[k] x) (fullShiftMap^[k] y)) ''
        {p : ℕ × ℕ | L ≤ p.2 - p.1 ∧ 0 < p.2})) atTop = 0 := by
  let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  dsimp only
  let x : ℕ → Bool := fun _ ↦ false
  let y : ℕ → Bool := fun i ↦
    decide (0 < ((Finset.Icc 1 i).filter (fun r ↦ 4 ^ r ≤ i ∧ i < 4 ^ r + 2 ^ r)).card)
  have hy_iff : ∀ i, y i = true ↔ ∃ r ∈ Finset.Icc 1 i, 4 ^ r ≤ i ∧ i < 4 ^ r + 2 ^ r :=
    fun i ↦ by simp [y, Finset.card_pos, Finset.Nonempty, Finset.mem_filter, Finset.mem_Icc]
  have hweyl : weylDist fullShiftMap x y = 1 := by
    have hsup_eq_one : ∀ L : ℕ, 1 ≤ L → sSup (Set.range fun m : ℕ ↦
        (L : ℝ)⁻¹ * ∑ k ∈ Finset.Ico m (m + L),
          dist (fullShiftMap^[k] x) (fullShiftMap^[k] y)) = 1 := fun L hL ↦ by
      have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
      have hle1 : ∀ m : ℕ, (L : ℝ)⁻¹ * ∑ k ∈ Finset.Ico m (m + L),
          dist (fullShiftMap^[k] x) (fullShiftMap^[k] y) ≤ 1 := fun m ↦
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ PiNat.dist_le_one _ _)
          (inv_nonneg.mpr hL_pos.le)).trans_eq (by simp [Nat.card_Ico, inv_mul_cancel₀ hL_pos.ne'])
      refine le_antisymm (csSup_le ⟨_, 0, rfl⟩ fun _ ⟨m, hm⟩ ↦ hm ▸ hle1 m) ?_
      refine le_csSup_of_le ⟨1, fun _ ⟨m, hm⟩ ↦ hm ▸ hle1 m⟩ ⟨4 ^ L, rfl⟩ ?_
      dsimp only
      have hall1 : ∀ k ∈ Finset.Ico (4 ^ L) (4 ^ L + L),
          dist (fullShiftMap^[k] x) (fullShiftMap^[k] y) = 1 := fun k hk ↦ by
        rw [Finset.mem_Ico] at hk
        have hyk : y k = true := (hy_iff k).mpr ⟨L, Finset.mem_Icc.mpr
          ⟨hL, (le_four_pow L hL).trans hk.1⟩, hk.1,
          hk.2.trans (Nat.add_lt_add_left (Nat.lt_pow_self one_lt_two) _)⟩
        refine piNat_dist_eq_one_of_apply_zero_ne ?_
        rw [fullShiftMap_iterate_apply, fullShiftMap_iterate_apply, add_zero, hyk]
        exact Bool.false_ne_true
      rw [Finset.sum_congr rfl hall1, Finset.sum_const, Nat.card_Ico, add_tsub_cancel_left,
        nsmul_eq_mul, mul_one, inv_mul_cancel₀ hL_pos.ne']
    rw [weylDist_def]
    exact Tendsto.limsup_eq (tendsto_const_nhds.congr' <|
      (eventually_ge_atTop 1).mono fun L hL ↦ (hsup_eq_one L hL).symm)
  let g : ℕ × ℕ → ℝ := fun p ↦
    (p.2 : ℝ)⁻¹ * ∑ k ∈ Finset.Icc p.1 p.2, dist (fullShiftMap^[k] x) (fullShiftMap^[k] y)
  let S : ℕ → Set (ℕ × ℕ) := fun L ↦ {p : ℕ × ℕ | L ≤ p.2 - p.1 ∧ 0 < p.2}
  have hg_le : ∀ L : ℕ, 1 ≤ L → ∀ p ∈ S L, g p ≤ 3 / (2 : ℝ) ^ Nat.log 4 L := by
    intro L _ p hp
    have hlog_le : Nat.log 4 L ≤ Nat.log 4 p.2 :=
      Nat.log_mono_right (hp.1.trans (Nat.sub_le p.2 p.1))
    set t := Nat.log 4 p.2
    have h4t_le : (4 : ℝ) ^ t ≤ (p.2 : ℝ) := by exact_mod_cast Nat.pow_log_le_self 4 hp.2.ne'
    have hsum_le : ∑ k ∈ Finset.Icc p.1 p.2, dist (fullShiftMap^[k] x) (fullShiftMap^[k] y) ≤
        3 * (2 : ℝ) ^ t :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk ⊢; exact ⟨Nat.zero_le k, hk.2⟩)
        (fun _ _ _ ↦ dist_nonneg)).trans (sum_Icc_zero_dist_section1_le x y rfl hy_iff p.2)
    have hp2_pos : (0 : ℝ) < p.2 := Nat.cast_pos.mpr hp.2
    calc g p ≤ (p.2 : ℝ)⁻¹ * (3 * (2 : ℝ) ^ t) := by
          dsimp [g]; exact mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hp2_pos.le)
      _ ≤ ((4 : ℝ) ^ t)⁻¹ * (3 * (2 : ℝ) ^ t) := by gcongr
      _ = 3 / (2 : ℝ) ^ t := by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, ← pow_add, pow_add]
          have h2t : (2 : ℝ) ^ t ≠ 0 := by positivity
          field_simp [h2t]
      _ ≤ 3 / (2 : ℝ) ^ Nat.log 4 L := by gcongr; exact one_le_two
  have hbound_zero : Tendsto (fun L : ℕ ↦ 3 / (2 : ℝ) ^ Nat.log 4 L) atTop (𝓝 0) := by
    have hlog_top : Tendsto (fun L : ℕ ↦ Nat.log 4 L) atTop atTop :=
      tendsto_atTop_atTop.mpr fun M ↦ ⟨4 ^ M, fun L hL ↦ Nat.le_log_of_pow_le (by norm_num) hL⟩
    have hpow : Tendsto (fun m : ℕ ↦ 3 * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (3 : ℝ)
    exact (hpow.comp hlog_top).congr fun L ↦ by simp [div_eq_mul_inv, inv_pow]
  have htend_zero : Tendsto (fun L : ℕ ↦ sSup (g '' S L)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_zero
      (Filter.Eventually.of_forall fun L ↦ Real.sSup_nonneg fun _ ⟨p, _, hp⟩ ↦ hp ▸
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ dist_nonneg))
      ((eventually_ge_atTop 1).mono fun L hL ↦ csSup_le
        ⟨g (0, max L 1), (0, max L 1), ⟨le_max_left L 1,
          lt_of_lt_of_le Nat.zero_lt_one (le_max_right L 1)⟩, rfl⟩
        fun _ ⟨p, hp, hgp⟩ ↦ hgp ▸ hg_le L hL p hp)
  exact ⟨hweyl, htend_zero.limsup_eq⟩

end WeylDisplayCounterexample

end Papers.arxiv_2303_11487

end
