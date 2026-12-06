module

/- Source paper attribution (adapted work):
M. N. M. van Lieshout, "Optimal decision rules for marked point process models",
arXiv:2309.03752 (v1, 2023-09-07), https://arxiv.org/abs/2309.03752.
Copyright © 2023 M. N. M. van Lieshout.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Sec. 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. See README.md. -/

public import Papers.arxiv_2309_03752.HardCoreKernel
public import Papers.arxiv_2309_03752.LogisticThreshold

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Hard-Core Discounted Reward Bounds, Factor Convergence, and Simulation Regimes

Formalizes Theorem 2, Corollary 1, and Section 3.2 of van Lieshout (`arXiv:2309.03752v1`):
finite- and infinite-horizon upper and lower value
bounds, coincidence at `α = 0`, monotone single-point factor convergence with a counterexample to
the `β`-omitted formula, and analytical instantiations of the sparse and dense regimes.

## Main declarations

* `Papers.arxiv_2309_03752.hardCoreLowerValueStep`,
  `Papers.arxiv_2309_03752.hardCoreUpperValueStep`,
  `Papers.arxiv_2309_03752.hardCoreDpIter_bounds`,
  `Papers.arxiv_2309_03752.hardCoreLowerValue`,
  `Papers.arxiv_2309_03752.hardCoreUpperValue`,
  `Papers.arxiv_2309_03752.hardCoreOptValue_bounds`,
  `Papers.arxiv_2309_03752.hardCoreLowerValue_zero_eq_upperValue`.
* `Papers.arxiv_2309_03752.hardCoreFactors_mem_Icc_and_tendsto`,
  `Papers.arxiv_2309_03752.exists_hardCore_counterexample_corollary_one_noBeta`,
  `Papers.arxiv_2309_03752.hardCore_sparse_simulation_bounds`,
  `Papers.arxiv_2309_03752.hardCore_dense_simulation_bounds`.

## Source correspondence

* `mdp-arxiv.tex` (`arXiv:2309.03752v1`):
  * Section 3.1 (Theorem 2 & Corollary 1, lines 590–771): `measurable_hardCoreBallVolume`,
    `hardCoreLowerValueStep`, `hardCoreUpperValueStep`, `hardCoreDpIter_bounds`,
    `hardCoreTildeFactorStep_logisticGrowth_eq`, `hardCoreHatFactorStep_logisticGrowth_eq`,
    `hardCoreLowerValue`, `hardCoreUpperValue`, `tendsto_hardCoreLowerValueStep`,
    `tendsto_hardCoreUpperValueStep`, `hardCoreOptValue_bounds`,
    `hardCoreLowerValue_zero_eq_upperValue`, `hardCoreFactors_mem_Icc_and_tendsto`,
    `exists_hardCore_counterexample_corollary_one_noBeta`.
  * Section 3.2 (lines 776–788): `hardCore_sparse_simulation_bounds`,
    `hardCore_dense_simulation_bounds`.

## Formalization Notes

* In Section 3.1 (lines 767–769), the displayed supremum for `\tilde s(x, m)` omits `\beta` from
  `\tilde s_n(x, m)` (lines 624–630, 728–730); `hardCoreFactors_mem_Icc_and_tendsto` converges to
  `tildeFactor` (with `\beta`), and `exists_hardCore_counterexample_corollary_one_noBeta` refutes
  convergence to `tildeFactorPrintedNoBeta`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_03752

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

private lemma integrable_of_norm_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) :
    Integrable f μ := (integrable_const B).mono' hf.aestronglyMeasurable (Eventually.of_forall hB)
private lemma integrable_of_mem_Icc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, f x ∈ Icc (0 : ℝ) B) : Integrable f μ :=
  integrable_of_norm_le hf fun x ↦ by rw [Real.norm_of_nonneg (hB x).1]; exact (hB x).2
private lemma prob_integral_mem_Icc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, f x ∈ Icc (0 : ℝ) B) : (∫ x, f x ∂μ) ∈ Icc (0 : ℝ) B :=
  ⟨integral_nonneg fun x ↦ (hB x).1, (integral_mono (integrable_of_mem_Icc hf hB)
    (integrable_const B) fun x ↦ (hB x).2).trans_eq (by simp)⟩

/-! ### 3. Finite-horizon value bounds and logistic specializations -/

/-- Measurability of `w ↦ volume.real (Metric.closedBall w K ∩ W)` for compact `W ⊆ ℝ²`. -/
@[fun_prop]
theorem measurable_hardCoreBallVolume {W : Set Plane} (hW : IsCompact W) (K : ℝ) :
    Measurable fun w : Plane ↦ volume.real (Metric.closedBall w K ∩ W) := by
  let μW : Measure Plane := volume.restrict W
  have : IsFiniteMeasure μW := ⟨by rw [Measure.restrict_apply_univ]; exact hW.measure_lt_top⟩
  have hSm : MeasurableSet {q : Plane × Plane | dist q.2 q.1 ≤ K} :=
    (isClosed_le (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  have heq : (fun w : Plane ↦ volume (Metric.closedBall w K ∩ W)) =
      fun w ↦ ∫⁻ z, {q : Plane × Plane | dist q.2 q.1 ≤ K}.indicator 1 (w, z) ∂μW := by
    ext w
    have hind : (fun z : Plane ↦ {q : Plane × Plane | dist q.2 q.1 ≤ K}.indicator
        (1 : Plane × Plane → ℝ≥0∞) (w, z)) = (Metric.closedBall w K).indicator 1 := by
      ext z; by_cases h : dist z w ≤ K <;> simp [Metric.mem_closedBall, h]
    rw [hind, lintegral_indicator_one measurableSet_closedBall,
      Measure.restrict_apply measurableSet_closedBall]
  exact ENNReal.measurable_toReal.comp (heq ▸ (measurable_one.indicator hSm).lintegral_prod_right')
private lemma measurable_finset_sup'_real {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun x ↦ s.sup' hs (fun i ↦ f i x) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    have hcons : (fun x ↦ (Finset.cons a t hat).sup' ⟨a, Finset.mem_cons_self a t⟩
        (fun i ↦ f i x)) = fun x ↦ max (f a x) (t.sup' hne (fun i ↦ f i x)) := by
      ext x; exact Finset.sup'_cons hne (fun i ↦ f i x)
    exact hcons ▸ (hf a (Finset.mem_cons_self a t)).max
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
private lemma measurable_hatFactorStep_mark {K : ℝ} {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc 0 K))
    (hg_maps : MapsTo g (Icc 0 K) (Icc 0 K)) (α pd : ℝ) (n : ℕ) :
    Measurable fun l : Mark K ↦ hatFactorStep α pd g n (l : ℝ) := by
  by_cases hn : n = 0; · simp [hn, measurable_const]
  have heq : (fun l : Mark K ↦ hatFactorStep α pd g n (l : ℝ)) =
      fun l ↦ (Finset.range n).sup' (Finset.nonempty_range_iff.mpr hn)
        (fun k ↦ α ^ k * (1 - pd) ^ k * (((hardCoreGrowMark hg_maps)^[k] l : Mark K) : ℝ)) := by
    ext l; rw [hatFactorStep_def, dite_eq_right hn]
    exact Finset.sup'_congr _ rfl fun k _ ↦ by rw [iterate_hardCoreGrowMark_coe hg_maps k l]
  rw [heq]; refine measurable_finset_sup'_real _ _ fun k _ ↦ measurable_const.mul ?_
  exact (continuous_subtype_val.comp
    ((continuous_hardCoreGrowMark hg_cont hg_maps).iterate k)).measurable
private lemma measurable_tildeFactorStep_pair {W : Set Plane} (hW : IsCompact W) {K : ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc 0 K)) (hg_maps : MapsTo g (Icc 0 K) (Icc 0 K)) (α pd β : ℝ)
    (n : ℕ) : Measurable fun p : Plane × Mark K ↦
      tildeFactorStep K α pd β (volume.real (Metric.closedBall p.1 K ∩ W)) g n (p.2 : ℝ) := by
  by_cases hn : n = 0; · simp [hn, measurable_const]
  have heq : (fun p : Plane × Mark K ↦
      tildeFactorStep K α pd β (volume.real (Metric.closedBall p.1 K ∩ W)) g n (p.2 : ℝ)) =
      fun p ↦ (Finset.range n).sup' (Finset.nonempty_range_iff.mpr hn)
        (fun k ↦ α ^ k * (1 - pd) ^ k * (((hardCoreGrowMark hg_maps)^[k] p.2 : Mark K) : ℝ) -
          α * K * β * volume.real (Metric.closedBall p.1 K ∩ W) *
            ∑ i ∈ Finset.range k, α ^ i * (1 - pd) ^ i) := by
    ext p; rw [tildeFactorStep_def, dite_eq_right hn]
    exact Finset.sup'_congr _ rfl fun k _ ↦ by rw [iterate_hardCoreGrowMark_coe hg_maps k p.2]
  rw [heq]; refine measurable_finset_sup'_real _ _ fun k _ ↦ ?_
  exact (measurable_const.mul ((continuous_subtype_val.comp
    ((continuous_hardCoreGrowMark hg_cont hg_maps).iterate k)).measurable.comp measurable_snd)).sub
    ((measurable_const.mul ((measurable_hardCoreBallVolume hW K).comp measurable_fst)).mul
      measurable_const)

/-- Finite-horizon hard-core lower-bound value function $\tilde v_n(\mathbf{x})$. -/
@[expose] def hardCoreLowerValueStep {W : Set Plane} (hW : IsCompact W) (K R α pd β : ℝ) (g : ℝ → ℝ)
    (ν : Measure (Mark K)) (n : ℕ) (x : HardCorePattern W K) : ℝ := R * (∑ p ∈ x.toFinset hW,
      tildeFactorStep K α pd β (volume.real (Metric.closedBall p.1 K ∩ W)) g n (p.2 : ℝ)) +
    R * β * ∑ k ∈ Finset.Ico 1 n, α ^ k * ∫ w in W, (∫ l : Mark K,
      tildeFactorStep K α pd β (volume.real (Metric.closedBall w K ∩ W)) g (n - k) (l : ℝ)
        ∂ν) ∂volume

/-- Defining equation for `hardCoreLowerValueStep`. -/
theorem hardCoreLowerValueStep_def {W : Set Plane} (hW : IsCompact W) (K R α pd β : ℝ)
    (g : ℝ → ℝ) (ν : Measure (Mark K)) (n : ℕ) (x : HardCorePattern W K) :
    hardCoreLowerValueStep hW K R α pd β g ν n x = R * (∑ p ∈ x.toFinset hW,
          tildeFactorStep K α pd β (volume.real (Metric.closedBall p.1 K ∩ W)) g n (p.2 : ℝ)) +
        R * β * ∑ k ∈ Finset.Ico 1 n, α ^ k * ∫ w in W, (∫ l : Mark K,
          tildeFactorStep K α pd β (volume.real (Metric.closedBall w K ∩ W)) g (n - k) (l : ℝ)
            ∂ν) ∂volume := rfl
@[simp, grind =]
theorem hardCoreLowerValueStep_zero {W : Set Plane} (hW : IsCompact W) (K R α pd β : ℝ)
    (g : ℝ → ℝ) (ν : Measure (Mark K)) (x : HardCorePattern W K) :
    hardCoreLowerValueStep hW K R α pd β g ν 0 x = 0 := by
  simp [hardCoreLowerValueStep_def (x := x)]

/-- Finite-horizon hard-core upper-bound value function $\hat v_n(\mathbf{x})$. -/
@[expose] def hardCoreUpperValueStep {W : Set Plane} (hW : IsCompact W) (K R α pd β : ℝ)
    (g : ℝ → ℝ) (ν : Measure (Mark K)) (n : ℕ) (x : HardCorePattern W K) : ℝ :=
  R * (∑ p ∈ x.toFinset hW, hatFactorStep α pd g n (p.2 : ℝ)) +
    R * β * volume.real W * ∑ k ∈ Finset.Ico 1 n, α ^ k *
      ∫ l : Mark K, hatFactorStep α pd g (n - k) (l : ℝ) ∂ν

/-- Defining equation for `hardCoreUpperValueStep`. -/
theorem hardCoreUpperValueStep_def {W : Set Plane} (hW : IsCompact W) (K R α pd β : ℝ)
    (g : ℝ → ℝ) (ν : Measure (Mark K)) (n : ℕ) (x : HardCorePattern W K) :
    hardCoreUpperValueStep hW K R α pd β g ν n x =
      R * (∑ p ∈ x.toFinset hW, hatFactorStep α pd g n (p.2 : ℝ)) +
        R * β * volume.real W * ∑ k ∈ Finset.Ico 1 n, α ^ k *
          ∫ l : Mark K, hatFactorStep α pd g (n - k) (l : ℝ) ∂ν := rfl
@[simp, grind =]
theorem hardCoreUpperValueStep_zero {W : Set Plane} (hW : IsCompact W) (K R α pd β : ℝ)
    (g : ℝ → ℝ) (ν : Measure (Mark K)) (x : HardCorePattern W K) :
    hardCoreUpperValueStep hW K R α pd β g ν 0 x = 0 := by
  simp [hardCoreUpperValueStep_def (x := x)]
private lemma shift_Ico_sum (c α : ℝ) {I : ℕ → ℝ} (hI0 : I 0 = 0) (n : ℕ) :
    c * (α * I n + α * ∑ k ∈ Finset.Ico 1 n, α ^ k * I (n - k)) =
      c * ∑ k ∈ Finset.Ico 1 (n + 1), α ^ k * I (n + 1 - k) := by
  congr 1; rcases eq_or_ne n 0 with rfl | hn; · simp [hI0]
  have hmap : Finset.Ico 1 (n + 1) =
      insert 1 ((Finset.Ico 1 n).map ⟨fun k ↦ k + 1, add_left_injective 1⟩) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_map, Embedding.coeFn_mk]
    refine ⟨fun ⟨hk1, _⟩ ↦ ?_, by rintro (rfl | ⟨j, ⟨_, _⟩, rfl⟩) <;> omega⟩
    rcases eq_or_lt_of_le hk1 with rfl | _
    exacts [Or.inl rfl, Or.inr ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩]
  have hnotMem : 1 ∉ (Finset.Ico 1 n).map ⟨fun k ↦ k + 1, add_left_injective 1⟩ := by
    simp only [Finset.mem_map, Finset.mem_Ico, Embedding.coeFn_mk, not_exists, not_and]; omega
  rw [hmap, Finset.sum_insert hnotMem, Finset.sum_map, Finset.mul_sum]
  simp only [pow_one, Embedding.coeFn_mk, Nat.succ_sub_succ_eq_sub, Nat.sub_zero, add_right_inj]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring
private lemma volumeReal_inter_unionBall_le {W : Set Plane} (hW : IsCompact W) (K : ℝ)
    (a : HardCorePattern W K) : volume.real (W ∩ unionBall hW K a) ≤
      ∑ p ∈ a.toFinset hW, volume.real (Metric.closedBall p.1 K ∩ W) := by
  have hlt : ∀ p ∈ a.toFinset hW, volume (W ∩ Metric.closedBall p.1 K) < ⊤ :=
    fun _ _ ↦ (measure_mono inter_subset_left).trans_lt hW.measure_lt_top
  have hle := ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr hlt).ne (volume_inter_unionBall_le hW K a)
  rw [ENNReal.toReal_sum fun p hp ↦ (hlt p hp).ne] at hle
  simpa only [Measure.real_def, Set.inter_comm W] using hle
section FiniteBounds
variable {W : Set Plane} (hW : IsCompact W) {K : ℝ} (hK : 0 < K)
  {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc 0 K))
  (hg_maps : MapsTo g (Icc 0 K) (Icc 0 K))
  {pd : ℝ} (hpd : pd ∈ Ioo (0 : ℝ) 1) {β : ℝ}
private lemma measurable_hardCoreDpIter (P_hc : Measure (PointConfig Plane))
    (hP : IsHardCoreBirthLaw W K β P_hc) (ν : Measure (Mark K)) [IsProbabilityMeasure ν]
    {R : ℝ} (hR : 0 ≤ R) {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    Measurable (dpIter (HardCorePattern.actions_nonempty hW)
      (hardCoreBDGKernel hW hK hg_cont hg_maps hpd P_hc hP ν) (hardCoreMarkReward hW R) α n) := by
  let κ := hardCoreBDGKernel hW hK hg_cont hg_maps hpd P_hc hP ν
  have heq : dpIter (HardCorePattern.actions_nonempty hW) κ (hardCoreMarkReward hW R) α n =
      fun y ↦ (ennrealDpIter (HardCorePattern.actions_nonempty hW) κ
        (hardCoreMarkReward hW R) α n y).toReal := by
    ext y
    rw [ennrealDpIter_eq_ofReal_dpIter_of_optValue_lt_top (HardCorePattern.actions_nonempty hW) κ
      (measurable_hardCoreMarkReward hW hK.le R) hα.1 (hardCoreMeasurableSelection hW hK κ R α)
      (fun z a _ ↦ hardCoreMarkReward_nonneg hW hR z a)
      (hardCoreEnnrealOptValue_lt_top hW hK hg_cont hg_maps hpd P_hc hP ν hR hα) n y,
      ENNReal.toReal_ofReal (dpIter_nonneg (HardCorePattern.actions_nonempty hW) κ
        (fun z a _ ↦ hardCoreMarkReward_nonneg hW hR z a) hα.1 n y)]
  exact heq ▸ ENNReal.measurable_toReal.comp (measurable_ennrealDpIter
    (HardCorePattern.actions_nonempty hW) κ (measurable_hardCoreMarkReward hW hK.le R)
    (hardCoreMeasurableSelection hW hK κ R α) n)

/-- **Finite-horizon hard-core value bounds**: `dpIter` is sandwiched between
`hardCoreLowerValueStep` and `hardCoreUpperValueStep`. -/
theorem hardCoreDpIter_bounds (hβ : 0 < β) (P_hc : Measure (PointConfig Plane))
    (hP : IsHardCoreBirthLaw W K β P_hc) (ν : Measure (Mark K)) [IsProbabilityMeasure ν]
    {R : ℝ} (hR : 0 < R) {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (n : ℕ) (x : HardCorePattern W K) :
    hardCoreLowerValueStep hW K R α pd β g ν n x ≤ dpIter (HardCorePattern.actions_nonempty hW)
          (hardCoreBDGKernel hW hK hg_cont hg_maps hpd P_hc hP ν) (hardCoreMarkReward hW R) α n x ∧
      dpIter (HardCorePattern.actions_nonempty hW)
          (hardCoreBDGKernel hW hK hg_cont hg_maps hpd P_hc hP ν) (hardCoreMarkReward hW R) α n x ≤
        hardCoreUpperValueStep hW K R α pd β g ν n x := by
  let κ := hardCoreBDGKernel hW hK hg_cont hg_maps hpd P_hc hP ν
  let bVol (w : Plane) : ℝ := volume.real (Metric.closedBall w K ∩ W)
  have hg_Icc : ∀ y ∈ Icc (0 : ℝ) K, g y ∈ Icc (0 : ℝ) K := fun _ hy ↦ hg_maps hy
  have : IsFiniteMeasure (volume.restrict W) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hW.measure_lt_top⟩
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    let φL : Plane × Mark K → ℝ := fun p ↦ tildeFactorStep K α pd β (bVol p.1) g n (p.2 : ℝ)
    let φU : Plane × Mark K → ℝ := fun p ↦ hatFactorStep α pd g n (p.2 : ℝ)
    have hφL_meas : Measurable φL := measurable_tildeFactorStep_pair hW hg_cont hg_maps α pd β n
    have hφU_meas : Measurable φU :=
      (measurable_hatFactorStep_mark hg_cont hg_maps α pd n).comp measurable_snd
    have hφL_Icc (p : Plane × Mark K) := tildeFactorStep_mem_Icc hK hα.1 hα.2 hpd hβ.le
      ENNReal.toReal_nonneg hg_Icc n p.2.2 (areaCap := bVol p.1)
    have hφU_Icc (p : Plane × Mark K) := hatFactorStep_mem_Icc hK hα.1 hα.2 hpd hg_Icc n p.2.2
    have hφL_bdd : ∀ p, p.1 ∈ W → ‖φL p‖ ≤ K := fun p _ ↦ by
      rw [Real.norm_of_nonneg (hφL_Icc p).1]; exact (hφL_Icc p).2
    have hφU_bdd : ∀ p, p.1 ∈ W → ‖φU p‖ ≤ K := fun p _ ↦ by
      rw [Real.norm_of_nonneg (hφU_Icc p).1]; exact (hφU_Icc p).2
    let IL : ℕ → ℝ := fun m ↦
      ∫ w in W, (∫ l : Mark K, tildeFactorStep K α pd β (bVol w) g m (l : ℝ) ∂ν) ∂volume
    let JU : ℕ → ℝ := fun m ↦ ∫ l : Mark K, hatFactorStep α pd g m (l : ℝ) ∂ν
    obtain ⟨N, hN⟩ := exists_card_le_hardCorePattern hW hK
    have hvL_int (a : HardCorePattern W K) :
        Integrable (hardCoreLowerValueStep hW K R α pd β g ν n) (κ (x, a)) :=
      ((integrable_sum_hardCorePattern hW hK hφL_meas hφL_bdd (κ (x, a))).const_mul R).add
        (integrable_const _)
    have hvU_int (a : HardCorePattern W K) :
        Integrable (hardCoreUpperValueStep hW K R α pd β g ν n) (κ (x, a)) :=
      ((integrable_sum_hardCorePattern hW hK hφU_meas hφU_bdd (κ (x, a))).const_mul R).add
        (integrable_const _)
    have hdp_int (a : HardCorePattern W K) :
        Integrable (dpIter (HardCorePattern.actions_nonempty hW) κ (hardCoreMarkReward hW R) α n)
          (κ (x, a)) := by
      let cU := R * β * volume.real W * ∑ k ∈ Finset.Ico 1 n, α ^ k * JU (n - k)
      refine integrable_of_norm_le
        (measurable_hardCoreDpIter hW hK hg_cont hg_maps hpd P_hc hP ν hR.le hα n)
        (B := R * ((N : ℝ) * max K 0) + |cU|) fun x' ↦ ?_
      rw [Real.norm_of_nonneg (dpIter_nonneg (HardCorePattern.actions_nonempty hW) κ
        (fun z b _ ↦ hardCoreMarkReward_nonneg hW hR.le z b) hα.1 n x')]
      refine ((ih x').2).trans ?_; rw [hardCoreUpperValueStep_def]
      have hsum_le := (le_abs_self _).trans (norm_sum_hardCorePattern_le hW hφU_bdd (hN x'))
      linarith [mul_le_mul_of_nonneg_left hsum_le hR.le, le_abs_self cU]
    constructor
    · classical
      let holdVal : Plane × Mark K → ℝ := fun p ↦
        α * (1 - pd) * tildeFactorStep K α pd β (bVol p.1) g n (g p.2.1) - α * K * β * bVol p.1
      let sStar : Finset (Plane × Mark K) := (x.toFinset hW).filter fun p ↦ (p.2 : ℝ) < holdVal p
      have hsStar_sub : (sStar : Set (Plane × Mark K)) ⊆ x.cfg.pts := fun p hp ↦
        (HardCorePattern.mem_toFinset hW x).mp (Finset.filter_subset _ _ hp)
      let aStar := HardCorePattern.ofFinset sStar (x.isHardCoreMarked.subset hsStar_sub)
      have haStar_fin : aStar.toFinset hW = sStar := HardCorePattern.toFinset_ofFinset hW _ _
      rw [dpIter_succ]
      refine le_trans ?_ (le_bellmanOp (HardCorePattern.actions_nonempty hW) κ
        (hardCoreMarkReward hW R) α _ ((HardCorePattern.mem_actions_iff hW (a := aStar)).mpr
          ((HardCorePattern.toFinset_subset_iff_le hW).mp (haStar_fin ▸ Finset.filter_subset _ _))))
      have hint_mono := integral_mono (hvL_int aStar) (hdp_int aStar) fun x' ↦ (ih x').1
      let ψL : Plane → ℝ := fun w ↦ ∫ l : Mark K, φL (w, l) ∂ν
      have hstep_exp : ∫ x', hardCoreLowerValueStep hW K R α pd β g ν n x' ∂κ (x, aStar) =
          R * ((1 - pd) * (∑ p ∈ sStar, tildeFactorStep K α pd β (bVol p.1) g n (g p.2.1)) +
            β * ∫ w in W, (unionBall hW K aStar)ᶜ.indicator ψL w ∂volume) +
          R * β * ∑ k ∈ Finset.Ico 1 n, α ^ k * IL (n - k) := by
        have hvL_eq : hardCoreLowerValueStep hW K R α pd β g ν n = fun x' ↦
            R * (∑ p ∈ x'.toFinset hW, φL p) +
              R * β * ∑ k ∈ Finset.Ico 1 n, α ^ k * IL (n - k) := rfl
        rw [hvL_eq, integral_add
          ((integrable_sum_hardCorePattern hW hK hφL_meas hφL_bdd (κ (x, aStar))).const_mul R)
          (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul,
          integral_sum_hardCoreBDGKernel hW hK hg_cont hg_maps hpd hβ.le P_hc hP ν hφL_meas
            hφL_bdd x aStar, haStar_fin]
      have hψL_meas : Measurable ψL := (hφL_meas.stronglyMeasurable.integral_prod_right').measurable
      have hψL_Icc (w : Plane) : ψL w ∈ Icc (0 : ℝ) K :=
        prob_integral_mem_Icc (hφL_meas.comp (measurable_const.prodMk measurable_id))
          fun l ↦ hφL_Icc (w, l)
      have hψL_intW : IntegrableOn ψL W volume := integrable_of_mem_Icc hψL_meas hψL_Icc
      have hindK_intW : IntegrableOn ((unionBall hW K aStar).indicator fun _ : Plane ↦ K) W
          volume := integrable_of_norm_le
        (measurable_const.indicator (measurableSet_unionBall hW K aStar)) (B := K)
        fun w ↦ by by_cases hw : w ∈ unionBall hW K aStar <;> simp [hw, abs_of_pos hK, hK.le]
      have hind_compl_intW : IntegrableOn ((unionBall hW K aStar)ᶜ.indicator ψL) W volume :=
        hψL_intW.indicator (measurableSet_unionBall hW K aStar).compl
      have hbirth_lb : IL n - K * (∑ p ∈ sStar, bVol p.1) ≤
          ∫ w in W, (unionBall hW K aStar)ᶜ.indicator ψL w ∂volume := by
        have hint1 := integral_mono (f := fun w ↦
            ψL w - (unionBall hW K aStar).indicator (fun _ : Plane ↦ K) w)
          (hψL_intW.sub hindK_intW) hind_compl_intW fun w ↦ by
            dsimp only; by_cases hw : w ∈ unionBall hW K aStar
            · rw [indicator_of_mem hw, indicator_of_notMem (by simp [hw])]; linarith [(hψL_Icc w).2]
            · simp [hw]
        rw [integral_sub hψL_intW hindK_intW,
          setIntegral_indicator (measurableSet_unionBall hW K aStar), setIntegral_const,
          smul_eq_mul, mul_comm] at hint1
        have hvol := mul_le_mul_of_nonneg_left (volumeReal_inter_unionBall_le hW K aStar) hK.le
        rw [haStar_fin] at hvol; linarith
      have hpoint_max : (∑ p ∈ x.toFinset hW \ sStar, (p.2 : ℝ)) + (∑ p ∈ sStar, holdVal p) =
          ∑ p ∈ x.toFinset hW, tildeFactorStep K α pd β (bVol p.1) g (n + 1) (p.2 : ℝ) := by
        conv_rhs => rw [← Finset.sdiff_union_of_subset (s₁ := sStar) (Finset.filter_subset _ _),
          Finset.sum_union Finset.sdiff_disjoint]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p hp ↦ ?_)
          (Finset.sum_congr rfl fun p hp ↦ ?_)
        · have hp' : ¬ (p.2 : ℝ) < holdVal p := fun h ↦
            (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, h⟩)
          rw [tildeFactorStep_succ (areaCap := bVol p.1) hK.le hα.1 hpd.2.le hβ.le
            ENNReal.toReal_nonneg g n p.2.2.1, max_eq_left (not_lt.mp hp')]
        · rw [tildeFactorStep_succ (areaCap := bVol p.1) hK.le hα.1 hpd.2.le hβ.le
            ENNReal.toReal_nonneg g n p.2.2.1, max_eq_right (Finset.mem_filter.mp hp).2.le]
      have hhold_eq : α * R * ((1 - pd) *
            (∑ p ∈ sStar, tildeFactorStep K α pd β (bVol p.1) g n (g p.2.1)) -
            K * β * (∑ p ∈ sStar, bVol p.1)) = R * ∑ p ∈ sStar, holdVal p := by
        dsimp only [holdVal]
        simp only [Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]; ring
      have hlb_step : hardCoreLowerValueStep hW K R α pd β g ν (n + 1) x ≤
          hardCoreMarkReward hW R x aStar +
            α * ∫ x', hardCoreLowerValueStep hW K R α pd β g ν n x' ∂κ (x, aStar) := by
        have hIL0 : IL 0 = 0 := by dsimp [IL]; simp
        rw [hardCoreLowerValueStep_def]; change R * (∑ p ∈ x.toFinset hW,
          tildeFactorStep K α pd β (bVol p.1) g (n + 1) (p.2 : ℝ)) +
          R * β * ∑ k ∈ Finset.Ico 1 (n + 1), α ^ k * IL (n + 1 - k) ≤ _
        rw [← shift_Ico_sum (R * β) α hIL0 n, ← hpoint_max, mul_add R, ← hhold_eq,
          hardCoreMarkReward_def, haStar_fin, hstep_exp]
        linarith [mul_le_mul_of_nonneg_left hbirth_lb (mul_nonneg hα.1 (mul_nonneg hR.le hβ.le))]
      exact hlb_step.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hint_mono hα.1))
    · rw [dpIter_succ, bellmanOp_le_iff]; intro a ha
      have ha_sub : a.toFinset hW ⊆ x.toFinset hW :=
        (HardCorePattern.toFinset_subset_iff_le hW).mpr ((HardCorePattern.mem_actions_iff hW).mp ha)
      have hint_mono := integral_mono (hdp_int a) (hvU_int a) fun x' ↦ (ih x').2
      have hstep_exp : ∫ x', hardCoreUpperValueStep hW K R α pd β g ν n x' ∂κ (x, a) =
          R * ((1 - pd) * (∑ p ∈ a.toFinset hW, hatFactorStep α pd g n (g p.2.1)) +
            β * ∫ w in W, (unionBall hW K a)ᶜ.indicator (fun _ ↦ JU n) w ∂volume) +
          R * β * volume.real W * ∑ k ∈ Finset.Ico 1 n, α ^ k * JU (n - k) := by
        have hvU_eq : hardCoreUpperValueStep hW K R α pd β g ν n = fun x' ↦
            R * (∑ p ∈ x'.toFinset hW, φU p) +
              R * β * volume.real W * ∑ k ∈ Finset.Ico 1 n, α ^ k * JU (n - k) := rfl
        rw [hvU_eq, integral_add
          ((integrable_sum_hardCorePattern hW hK hφU_meas hφU_bdd (κ (x, a))).const_mul R)
          (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul,
          integral_sum_hardCoreBDGKernel hW hK hg_cont hg_maps hpd hβ.le P_hc hP ν hφU_meas
            hφU_bdd x a]
      have hJU_nn : 0 ≤ JU n := integral_nonneg fun l ↦ (hφU_Icc ((0 : Plane), l)).1
      have hbirth_ub : ∫ w in W, (unionBall hW K a)ᶜ.indicator (fun _ : Plane ↦ JU n) w ∂volume ≤
          volume.real W * JU n := by
        refine (integral_mono (integrable_of_norm_le
            (measurable_const.indicator (measurableSet_unionBall hW K a).compl) (B := JU n)
            fun w ↦ by
              by_cases hw : w ∈ unionBall hW K a <;> simp [hw, abs_of_nonneg hJU_nn, hJU_nn])
          (integrable_const (JU n)) fun w ↦ ?_).trans_eq (by rw [setIntegral_const, smul_eq_mul])
        by_cases hw : w ∈ unionBall hW K a <;> simp [hw, hJU_nn]
      have hpoint_ub : (∑ p ∈ x.toFinset hW \ a.toFinset hW, (p.2 : ℝ)) +
          α * (1 - pd) * (∑ p ∈ a.toFinset hW, hatFactorStep α pd g n (g p.2.1)) ≤
          ∑ p ∈ x.toFinset hW, hatFactorStep α pd g (n + 1) (p.2 : ℝ) := by
        classical
        rw [Finset.mul_sum]
        conv_rhs =>
          rw [← Finset.sdiff_union_of_subset ha_sub, Finset.sum_union Finset.sdiff_disjoint]
        refine add_le_add (Finset.sum_le_sum fun p _ ↦ ?_) (Finset.sum_le_sum fun p _ ↦ ?_)
        · rw [hatFactorStep_succ hα.1 hpd.2.le g n p.2.2.1]; exact le_max_left _ _
        · rw [hatFactorStep_succ hα.1 hpd.2.le g n p.2.2.1]; exact le_max_right _ _
      have hub_step : hardCoreMarkReward hW R x a +
          α * ∫ x', hardCoreUpperValueStep hW K R α pd β g ν n x' ∂κ (x, a) ≤
          hardCoreUpperValueStep hW K R α pd β g ν (n + 1) x := by
        have hJU0 : JU 0 = 0 := by dsimp [JU]; simp
        rw [hardCoreUpperValueStep_def]; change _ ≤ R * (∑ p ∈ x.toFinset hW,
          hatFactorStep α pd g (n + 1) (p.2 : ℝ)) +
          R * β * volume.real W * ∑ k ∈ Finset.Ico 1 (n + 1), α ^ k * JU (n + 1 - k)
        rw [← shift_Ico_sum (R * β * volume.real W) α hJU0 n, hardCoreMarkReward_def, hstep_exp]
        linarith [mul_le_mul_of_nonneg_left hbirth_ub (mul_nonneg hα.1 (mul_nonneg hR.le hβ.le)),
          mul_le_mul_of_nonneg_left hpoint_ub hR.le]
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hint_mono hα.1)).trans hub_step
end FiniteBounds

/-- Spatial specialization of $\tilde s_n(w, m)$ under Verhulst–Quetelet logistic growth. -/
theorem hardCoreTildeFactorStep_logisticGrowth_eq {W : Set Plane} {K α pd β lam : ℝ} (hK : 0 < K)
    (hα : α ∈ Ico (0 : ℝ) 1) (hpd : pd ∈ Ioo (0 : ℝ) 1) {n : ℕ} (hn : n ≠ 0) (w : Plane)
    {m : ℝ} (hm : m ∈ Ioc (0 : ℝ) K) :
    tildeFactorStep K α pd β (volume.real (Metric.closedBall w K ∩ W))
        (logisticGrowth K lam 1) n m =
      (Finset.range n).sup' (Finset.nonempty_range_iff.mpr hn)
        (fun i ↦ (K * α ^ i * (1 - pd) ^ i) / (1 + (K / m - 1) * Real.exp (-lam * (i : ℝ))) -
          α * K * β * volume.real (W ∩ Metric.closedBall w K) *
            ((1 - α ^ i * (1 - pd) ^ i) / (1 - α * (1 - pd)))) := by
  rw [tildeFactorStep_logisticGrowth_eq hK hα.1 hα.2 hpd hn hm, Set.inter_comm]

/-- Spatial specialization of $\hat s_n(m)$ under Verhulst–Quetelet logistic growth. -/
theorem hardCoreHatFactorStep_logisticGrowth_eq {K α pd lam : ℝ} (hK : 0 < K) {n : ℕ} (hn : n ≠ 0)
    {p : Plane × Mark K} (hp : 0 < (p.2 : ℝ)) :
    hatFactorStep α pd (logisticGrowth K lam 1) n (p.2 : ℝ) =
      (Finset.range n).sup' (Finset.nonempty_range_iff.mpr hn) (fun i ↦ (K * α ^ i * (1 - pd) ^ i) /
          (1 + (K / (p.2 : ℝ) - 1) * Real.exp (-lam * (i : ℝ)))) :=
  hatFactorStep_logisticGrowth_eq hK hn ⟨hp, p.2.2.2⟩

/-! ### 4. Infinite-horizon value bounds and coincidence at $\alpha = 0$ -/
/-- Infinite-horizon hard-core lower-bound value function $\tilde v(\mathbf{x})$. -/
@[expose] def hardCoreLowerValue {W : Set Plane} (hW : IsCompact W) (K R α pd β : ℝ) (g : ℝ → ℝ)
    (ν : Measure (Mark K)) (x : HardCorePattern W K) : ℝ := R * (∑ p ∈ x.toFinset hW,
      tildeFactor K α pd β (volume.real (Metric.closedBall p.1 K ∩ W)) g (p.2 : ℝ)) +
    R * β * ∑' k : ℕ, α ^ (k + 1) * ∫ w in W,
      (∫ l : Mark K, tildeFactor K α pd β (volume.real (Metric.closedBall w K ∩ W)) g (l : ℝ) ∂ν)
        ∂volume

/-- Defining equation for `hardCoreLowerValue`. -/
theorem hardCoreLowerValue_def {W : Set Plane} (hW : IsCompact W) (K R α pd β : ℝ)
    (g : ℝ → ℝ) (ν : Measure (Mark K)) (x : HardCorePattern W K) :
    hardCoreLowerValue hW K R α pd β g ν x = R * (∑ p ∈ x.toFinset hW,
          tildeFactor K α pd β (volume.real (Metric.closedBall p.1 K ∩ W)) g (p.2 : ℝ)) +
        R * β * ∑' k : ℕ, α ^ (k + 1) * ∫ w in W, (∫ l : Mark K,
          tildeFactor K α pd β (volume.real (Metric.closedBall w K ∩ W)) g (l : ℝ) ∂ν)
            ∂volume := rfl

/-- Infinite-horizon hard-core upper-bound value function $\hat v(\mathbf{x})$. -/
@[expose] def hardCoreUpperValue {W : Set Plane} (hW : IsCompact W) (K R α pd β : ℝ)
    (g : ℝ → ℝ) (ν : Measure (Mark K)) (x : HardCorePattern W K) : ℝ :=
  R * (∑ p ∈ x.toFinset hW, hatFactor α pd g (p.2 : ℝ)) +
    R * β * volume.real W * ∑' k : ℕ, α ^ (k + 1) * ∫ l : Mark K, hatFactor α pd g (l : ℝ) ∂ν

/-- Defining equation for `hardCoreUpperValue`. -/
theorem hardCoreUpperValue_def {W : Set Plane} (hW : IsCompact W) (K R α pd β : ℝ)
    (g : ℝ → ℝ) (ν : Measure (Mark K)) (x : HardCorePattern W K) :
    hardCoreUpperValue hW K R α pd β g ν x = R * (∑ p ∈ x.toFinset hW, hatFactor α pd g (p.2 : ℝ)) +
        R * β * volume.real W * ∑' k : ℕ, α ^ (k + 1) *
          ∫ l : Mark K, hatFactor α pd g (l : ℝ) ∂ν := rfl
private lemma tendsto_sum_finset_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    exact (hf i (Finset.mem_insert_self i t)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
private lemma tendsto_Ico_conv_tsum {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1)
    {I : ℕ → ℝ} (hI0 : I 0 = 0) {B : ℝ} (hI_bdd : ∀ m, ‖I m‖ ≤ B)
    {I_lim : ℝ} (hI_lim : Tendsto I atTop (𝓝 I_lim)) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.Ico 1 n, α ^ k * I (n - k))
      atTop (𝓝 (∑' k : ℕ, α ^ (k + 1) * I_lim)) := by
  have htsum_eq (n : ℕ) : (∑ k ∈ Finset.Ico 1 n, α ^ k * I (n - k)) =
      ∑' k : ℕ, α ^ (k + 1) * I (n - (k + 1)) := by
    rw [tsum_eq_sum (s := Finset.range n) fun k hk ↦ by
      rw [Nat.sub_eq_zero_of_le (by have := not_lt.mp (Finset.mem_range.not.mp hk); omega),
        hI0, mul_zero]]
    rcases eq_or_ne n 0 with rfl | hn; · simp
    have hsplit : Finset.range n = Finset.range (n - 1) ∪ {n - 1} := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton]; omega
    rw [hsplit, Finset.sum_union (by simp), Finset.sum_singleton,
      show n - 1 + 1 = n by omega, Nat.sub_self, hI0, mul_zero, add_zero]
    have hmap : Finset.Ico 1 n =
        (Finset.range (n - 1)).map ⟨fun k ↦ k + 1, add_left_injective 1⟩ := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Embedding.coeFn_mk]
      exact ⟨fun ⟨_, _⟩ ↦ ⟨k - 1, by omega, by omega⟩, by rintro ⟨j, _, rfl⟩; omega⟩
    rw [hmap, Finset.sum_map]; rfl
  simp_rw [htsum_eq]
  have hsum_bound : Summable (fun k : ℕ ↦ α ^ (k + 1) * B) := by
    have hfn : (fun k : ℕ ↦ α ^ (k + 1) * B) = fun k ↦ (α * B) * α ^ k := by
      ext k; rw [pow_succ']; ring
    exact hfn ▸ (summable_geometric_of_lt_one hα.1 hα.2).mul_left (α * B)
  refine tendsto_tsum_of_dominated_convergence hsum_bound
    (fun k ↦ (hI_lim.comp (tendsto_atTop_atTop.mpr fun M ↦ ⟨M + (k + 1), fun n hn ↦ by omega⟩)
      |>.const_mul (α ^ (k + 1)))) (Eventually.of_forall fun n k ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hα.1 (k + 1))]
  exact mul_le_mul_of_nonneg_left (hI_bdd _) (pow_nonneg hα.1 (k + 1))

/-- Convergence $\tilde v_n(\mathbf{x}) \to \tilde v(\mathbf{x})$ as $n \to \infty$. -/
theorem tendsto_hardCoreLowerValueStep {W : Set Plane} (hW : IsCompact W) {K : ℝ} (hK : 0 < K)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc 0 K)) (hg_maps : MapsTo g (Icc 0 K) (Icc 0 K))
    {pd : ℝ} (hpd : pd ∈ Ioo (0 : ℝ) 1) {β : ℝ} (hβ : 0 ≤ β)
    (ν : Measure (Mark K)) [IsProbabilityMeasure ν] (R : ℝ)
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (x : HardCorePattern W K) :
    Tendsto (fun n ↦ hardCoreLowerValueStep hW K R α pd β g ν n x)
      atTop (𝓝 (hardCoreLowerValue hW K R α pd β g ν x)) := by
  let bVol (w : Plane) : ℝ := volume.real (Metric.closedBall w K ∩ W)
  have hg_Icc : ∀ y ∈ Icc (0 : ℝ) K, g y ∈ Icc (0 : ℝ) K := fun _ hy ↦ hg_maps hy
  have : IsFiniteMeasure (volume.restrict W) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hW.measure_lt_top⟩
  have hnorm_le (w : Plane) (m : ℕ) (l : Mark K) :
      ‖tildeFactorStep K α pd β (bVol w) g m (l : ℝ)‖ ≤ K := by
    have hm := tildeFactorStep_mem_Icc hK hα.1 hα.2 hpd hβ ENNReal.toReal_nonneg hg_Icc m l.2
      (areaCap := bVol w)
    rw [Real.norm_of_nonneg hm.1]; exact hm.2
  have hpt_tend (w : Plane) (l : Mark K) := tendsto_tildeFactorStep_atTop hK hα.1 hα.2 hpd hβ
    ENNReal.toReal_nonneg hg_Icc l.2 (areaCap := bVol w)
  have hsum_tend := tendsto_sum_finset_real (x.toFinset hW) fun p _ ↦ hpt_tend p.1 p.2
  have hinner_tend (w : Plane) := tendsto_integral_of_dominated_convergence (μ := ν) (fun _ ↦ K)
    (fun m ↦ ((measurable_tildeFactorStep_pair hW hg_cont hg_maps α pd β m).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable) (integrable_const K)
    (fun m ↦ Eventually.of_forall (hnorm_le w m)) (Eventually.of_forall (hpt_tend w))
  let IL : ℕ → ℝ := fun m ↦
    ∫ w in W, (∫ l : Mark K, tildeFactorStep K α pd β (bVol w) g m (l : ℝ) ∂ν) ∂volume
  have hw_norm (w : Plane) (m : ℕ) :
      ‖∫ l : Mark K, tildeFactorStep K α pd β (bVol w) g m (l : ℝ) ∂ν‖ ≤ K :=
    (norm_integral_le_of_norm_le_const (Eventually.of_forall (hnorm_le w m))).trans_eq (by simp)
  have hIL_bdd (m : ℕ) : ‖IL m‖ ≤ K * volume.real W := (norm_integral_le_of_norm_le_const
    (μ := volume.restrict W) (Eventually.of_forall fun w ↦ hw_norm w m)).trans_eq
    (by simp [Measure.real_def])
  have hIL_tend := tendsto_integral_of_dominated_convergence (μ := volume.restrict W) (fun _ ↦ K)
    (fun m ↦ ((measurable_tildeFactorStep_pair hW hg_cont hg_maps α pd β m
      |>.stronglyMeasurable.integral_prod_right').measurable).aestronglyMeasurable)
    (integrable_const K) (fun m ↦ Eventually.of_forall fun w ↦ hw_norm w m)
    (Eventually.of_forall hinner_tend)
  exact (hsum_tend.const_mul R).add
    ((tendsto_Ico_conv_tsum hα (by simp [IL]) hIL_bdd hIL_tend).const_mul (R * β))

/-- Convergence $\hat v_n(\mathbf{x}) \to \hat v(\mathbf{x})$ as $n \to \infty$. -/
theorem tendsto_hardCoreUpperValueStep {W : Set Plane} (hW : IsCompact W) {K : ℝ} (hK : 0 < K)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc 0 K)) (hg_maps : MapsTo g (Icc 0 K) (Icc 0 K))
    {pd : ℝ} (hpd : pd ∈ Ioo (0 : ℝ) 1) (β : ℝ) (ν : Measure (Mark K)) [IsProbabilityMeasure ν]
    (R : ℝ) {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (x : HardCorePattern W K) :
    Tendsto (fun n ↦ hardCoreUpperValueStep hW K R α pd β g ν n x)
      atTop (𝓝 (hardCoreUpperValue hW K R α pd β g ν x)) := by
  have hg_Icc : ∀ y ∈ Icc (0 : ℝ) K, g y ∈ Icc (0 : ℝ) K := fun _ hy ↦ hg_maps hy
  have hnorm_le (m : ℕ) (l : Mark K) : ‖hatFactorStep α pd g m (l : ℝ)‖ ≤ K := by
    have hm := hatFactorStep_mem_Icc hK hα.1 hα.2 hpd hg_Icc m l.2
    rw [Real.norm_of_nonneg hm.1]; exact hm.2
  have hpt_tend (l : Mark K) := tendsto_hatFactorStep_atTop hK hα.1 hα.2 hpd hg_Icc l.2
  have hsum_tend := tendsto_sum_finset_real (x.toFinset hW) fun p _ ↦ hpt_tend p.2
  let JU : ℕ → ℝ := fun m ↦ ∫ l : Mark K, hatFactorStep α pd g m (l : ℝ) ∂ν
  have hJU_bdd (m : ℕ) : ‖JU m‖ ≤ K :=
    (norm_integral_le_of_norm_le_const (Eventually.of_forall (hnorm_le m))).trans_eq (by simp)
  have hJU_tend := tendsto_integral_of_dominated_convergence (μ := ν) (fun _ ↦ K)
    (fun m ↦ (measurable_hatFactorStep_mark hg_cont hg_maps α pd m).aestronglyMeasurable)
    (integrable_const K) (fun m ↦ Eventually.of_forall (hnorm_le m)) (Eventually.of_forall hpt_tend)
  exact (hsum_tend.const_mul R).add
    ((tendsto_Ico_conv_tsum hα (by simp [JU]) hJU_bdd hJU_tend).const_mul (R * β * volume.real W))

/-- **Infinite-horizon hard-core value bounds**: `optValue` is sandwiched between
`hardCoreLowerValue` and `hardCoreUpperValue`. -/
theorem hardCoreOptValue_bounds {W : Set Plane} (hW : IsCompact W) {K : ℝ} (hK : 0 < K)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc 0 K)) (hg_maps : MapsTo g (Icc 0 K) (Icc 0 K))
    {pd : ℝ} (hpd : pd ∈ Ioo (0 : ℝ) 1) {β : ℝ} (hβ : 0 < β) (P_hc : Measure (PointConfig Plane))
    (hP : IsHardCoreBirthLaw W K β P_hc) (ν : Measure (Mark K)) [IsProbabilityMeasure ν] {R : ℝ}
    (hR : 0 < R) {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (x : HardCorePattern W K) :
    hardCoreLowerValue hW K R α pd β g ν x ≤
        optValue (feasibleActions := HardCorePattern.actions hW)
          (hardCoreBDGKernel hW hK hg_cont hg_maps hpd P_hc hP ν) (hardCoreMarkReward hW R) α x ∧
      optValue (feasibleActions := HardCorePattern.actions hW)
          (hardCoreBDGKernel hW hK hg_cont hg_maps hpd P_hc hP ν) (hardCoreMarkReward hW R) α x ≤
        hardCoreUpperValue hW K R α pd β g ν x := by
  have hdp := tendsto_hardCoreDpIter_optValue hW hK hg_cont hg_maps hpd P_hc hP ν hR.le hα x
  have hL := tendsto_hardCoreLowerValueStep hW hK hg_cont hg_maps hpd hβ.le ν R hα x
  have hU := tendsto_hardCoreUpperValueStep hW hK hg_cont hg_maps hpd β ν R hα x
  have hbnd := fun n ↦ hardCoreDpIter_bounds hW hK hg_cont hg_maps hpd hβ P_hc hP ν hR hα n x
  exact ⟨le_of_tendsto_of_tendsto hL hdp (Eventually.of_forall fun n ↦ (hbnd n).1),
    le_of_tendsto_of_tendsto hdp hU (Eventually.of_forall fun n ↦ (hbnd n).2)⟩

/-- **Coincidence of infinite-horizon bounds at $\alpha = 0$**. -/
theorem hardCoreLowerValue_zero_eq_upperValue {W : Set Plane} (hW : IsCompact W)
    (K R pd β : ℝ) (g : ℝ → ℝ) (ν : Measure (Mark K)) (x : HardCorePattern W K) :
    hardCoreLowerValue hW K R 0 pd β g ν x = R * (∑ p ∈ x.toFinset hW, (p.2 : ℝ)) ∧
      hardCoreUpperValue hW K R 0 pd β g ν x = R * (∑ p ∈ x.toFinset hW, (p.2 : ℝ)) := by
  have hsup (c : ℝ) {m : ℝ} (hm0 : 0 ≤ m) : (⨆ n : ℕ, (0 : ℝ) ^ n * (1 - pd) ^ n * g^[n] m -
        0 * c * ∑ i ∈ Finset.range n, (0 : ℝ) ^ i * (1 - pd) ^ i) = m := by
    refine le_antisymm (ciSup_le fun n ↦ ?_) ((by simp : m = _).trans_le (le_ciSup ⟨m, ?_⟩ 0))
    · by_cases hn : n = 0; · simp [hn]
      simp [zero_pow hn, hm0]
    · rintro _ ⟨n, rfl⟩; by_cases hn : n = 0; · simp [hn]
      simp [zero_pow hn, hm0]
  have hts1 : (∑' k : ℕ, (0 : ℝ) ^ (k + 1) * ∫ w in W, (∫ l : Mark K,
      tildeFactor K 0 pd β (volume.real (Metric.closedBall w K ∩ W)) g (l : ℝ) ∂ν)
        ∂volume) = 0 := by simp_rw [zero_pow (Nat.succ_ne_zero _), zero_mul, tsum_zero]
  have hts2 : (∑' k : ℕ, (0 : ℝ) ^ (k + 1) * ∫ l : Mark K, hatFactor 0 pd g (l : ℝ) ∂ν) = 0 := by
    simp_rw [zero_pow (Nat.succ_ne_zero _), zero_mul, tsum_zero]
  rw [hardCoreLowerValue_def, hardCoreUpperValue_def, hts1, hts2, mul_zero, mul_zero, add_zero,
    add_zero]
  refine ⟨congrArg (R * ·) (Finset.sum_congr rfl fun p _ ↦ ?_),
    congrArg (R * ·) (Finset.sum_congr rfl fun p _ ↦ ?_)⟩
  · simpa [tildeFactor_def, mul_assoc] using
      hsup (K * β * volume.real (Metric.closedBall p.1 K ∩ W)) p.2.2.1
  · simpa [hatFactor_def] using hsup 0 p.2.2.1

/-! ### 5. Single-point factor monotone convergence and Section 3 counterexample -/

/-- **Single-point factor bounds and monotone convergence** (retaining $\beta$ in `tildeFactor`). -/
theorem hardCoreFactors_mem_Icc_and_tendsto (W : Set Plane) {K α pd β : ℝ}
    (hK : 0 < K) (hα : α ∈ Ico (0 : ℝ) 1) (hpd : pd ∈ Ioo (0 : ℝ) 1)
    (hβ : 0 ≤ β) {g : ℝ → ℝ} (hg_maps : MapsTo g (Icc 0 K) (Icc 0 K))
    {m : ℝ} (hm : m ∈ Icc (0 : ℝ) K) : (∀ n, hatFactorStep α pd g n m ∈ Icc (0 : ℝ) K) ∧
      hatFactor α pd g m ∈ Icc (0 : ℝ) K ∧ Monotone (fun n : ℕ ↦ hatFactorStep α pd g n m) ∧
      Tendsto (fun n : ℕ ↦ hatFactorStep α pd g n m) atTop (𝓝 (hatFactor α pd g m)) ∧ ∀ w ∈ W,
        (∀ n, tildeFactorStep K α pd β (volume.real (Metric.closedBall w K ∩ W)) g n m ∈
            Icc (0 : ℝ) K) ∧
          tildeFactor K α pd β (volume.real (Metric.closedBall w K ∩ W)) g m ∈ Icc (0 : ℝ) K ∧
          Monotone (fun n : ℕ ↦
            tildeFactorStep K α pd β (volume.real (Metric.closedBall w K ∩ W)) g n m) ∧
          Tendsto
            (fun n : ℕ ↦ tildeFactorStep K α pd β (volume.real (Metric.closedBall w K ∩ W)) g n m)
            atTop (𝓝 (tildeFactor K α pd β (volume.real (Metric.closedBall w K ∩ W)) g m)) := by
  have hg_Icc : ∀ y ∈ Icc (0 : ℝ) K, g y ∈ Icc (0 : ℝ) K := fun _ hy ↦ hg_maps hy
  have hhat_mem := fun n ↦ hatFactorStep_mem_Icc hK hα.1 hα.2 hpd hg_Icc n hm
  have hhat_tend := tendsto_hatFactorStep_atTop hK hα.1 hα.2 hpd hg_Icc hm
  refine ⟨hhat_mem, isClosed_Icc.mem_of_tendsto hhat_tend (Eventually.of_forall hhat_mem),
    monotone_hatFactorStep g hm.1, hhat_tend, fun w _ ↦ ?_⟩
  have htilde_mem := fun n ↦ tildeFactorStep_mem_Icc hK hα.1 hα.2 hpd hβ ENNReal.toReal_nonneg
    hg_Icc n hm (areaCap := volume.real (Metric.closedBall w K ∩ W))
  have htilde_tend := tendsto_tildeFactorStep_atTop hK hα.1 hα.2 hpd hβ ENNReal.toReal_nonneg
    hg_Icc hm (areaCap := volume.real (Metric.closedBall w K ∩ W))
  exact ⟨htilde_mem, isClosed_Icc.mem_of_tendsto htilde_tend (Eventually.of_forall htilde_mem),
    monotone_tildeFactorStep g hm.1, htilde_tend⟩
private lemma isCompact_planarBox (a b : ℝ) : IsCompact {x : Plane | ∀ i, x i ∈ Icc a b} := by
  have heq : {x : Plane | ∀ i, x i ∈ Icc a b} =
      (WithLp.toLp 2 : (Fin 2 → ℝ) → Plane) '' (Set.univ.pi fun _ : Fin 2 ↦ Icc a b) := by
    ext x; simp only [mem_ofPred_eq, mem_image, mem_univ_pi]
    exact ⟨fun hx ↦ ⟨WithLp.ofLp x, hx, rfl⟩, by rintro ⟨v, hv, rfl⟩ i; exact hv i⟩
  exact heq ▸ (isCompact_univ_pi fun _ : Fin 2 ↦ isCompact_Icc).image
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ))

/-- **Concrete hard-core counterexample** showing that under all standing and local assumptions of
the hard-core birth-death-growth model ($W = [-1, 1]^2$, $K = 1$, $R = 1$, $\alpha = 4/5$,
$p_d = 1/2$, $\beta = 1/100$, $P_{\mathrm{hc}}$, $\nu$, logistic $g$, $x_0 = 0 \in W$,
$m_0 = 1/10$), $\tilde s_n(x_0, m_0)$ does **not** converge to `tildeFactorPrintedNoBeta`. -/
theorem exists_hardCore_counterexample_corollary_one_noBeta :
    ∃ (W : Set Plane) (K R α pd β : ℝ) (g : ℝ → ℝ)
      (P_hc : Measure (PointConfig Plane)) (ν : Measure (Mark K)) (x₀ : Plane) (m₀ : ℝ),
      IsCompact W ∧ 0 < volume.real W ∧ 0 < K ∧ 0 < R ∧
        α ∈ Ico (0 : ℝ) 1 ∧ pd ∈ Ioo (0 : ℝ) 1 ∧ 0 < β ∧
        IsHardCoreBirthLaw W K β P_hc ∧ IsProbabilityMeasure ν ∧
        ContinuousOn g (Icc 0 K) ∧ MapsTo g (Icc 0 K) (Icc 0 K) ∧
        (∀ m ∈ Icc (0 : ℝ) K, m ≤ g m) ∧ x₀ ∈ W ∧ m₀ ∈ Icc (0 : ℝ) K ∧
        tildeFactor K α pd β (volume.real (Metric.closedBall x₀ K ∩ W)) g m₀ ≠
          tildeFactorPrintedNoBeta K α pd (volume.real (Metric.closedBall x₀ K ∩ W)) g m₀ ∧
        ¬ Tendsto
            (fun n ↦ tildeFactorStep K α pd β (volume.real (Metric.closedBall x₀ K ∩ W)) g n m₀)
            atTop (𝓝 (tildeFactorPrintedNoBeta K α pd
              (volume.real (Metric.closedBall x₀ K ∩ W)) g m₀)) := by
  let W : Set Plane := {x : Plane | ∀ i, x i ∈ Icc (-1 : ℝ) 1}
  have hW : IsCompact W := isCompact_planarBox (-1) 1
  have hball_sub : Metric.closedBall (0 : Plane) 1 ⊆ W := fun y hy i ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    exact abs_le.mp ((Real.norm_eq_abs (y i)).symm.trans_le ((PiLp.norm_apply_le y i).trans hy))
  have hvol_ball : volume.real (Metric.closedBall (0 : Plane) 1 ∩ W) = Real.pi := by
    rw [inter_eq_left.mpr hball_sub, Measure.real_def,
      EuclideanSpace.volume_closedBall_fin_two (0 : Plane) 1]; simp [Real.pi_nonneg]
  have hvol_W_pos : 0 < volume.real W := by
    have hle : volume.real (Metric.closedBall (0 : Plane) 1) ≤ volume.real W :=
      ENNReal.toReal_mono hW.measure_lt_top.ne (measure_mono hball_sub)
    have hpi : volume.real (Metric.closedBall (0 : Plane) 1) = Real.pi := by
      simpa [inter_eq_left.mpr hball_sub] using hvol_ball
    linarith [Real.pi_pos]
  have hβ_bound : (1 / 100 : ℝ) ≤ (Real.pi * (1 : ℝ) ^ 2 * Real.exp 1)⁻¹ := by
    have h1 : Real.pi * (1 : ℝ) ^ 2 < 4 := by linarith [Real.pi_lt_four]
    have h2 := mul_lt_mul_of_pos_right h1 (Real.exp_pos 1)
    have hexp3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans_le (by norm_num)
    rw [le_inv_comm₀ (by norm_num) (by positivity)]; linarith
  obtain ⟨P_hc, hP_hc⟩ := exists_isHardCoreBirthLaw_of_le hW.isClosed.measurableSet zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 100) hβ_bound
  let g := logisticGrowth 1 10 1
  have hg_maps : MapsTo g (Icc 0 1) (Icc 0 1) :=
    fun _ hm ↦ logisticGrowth_mem_Icc zero_lt_one 10 1 hm
  let ν : Measure (Mark 1) := Measure.dirac ⟨1 / 2, by norm_num, by norm_num⟩
  have hm₀ : (1 / 10 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hα_mem : (4 / 5 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hpd_mem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hg1_gt : (1 / 2 : ℝ) < g (1 / 10) := by
    have hexp10 : Real.exp (-10 : ℝ) < 1 / 10 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 10) (by norm_num)]
      linarith [Real.add_one_lt_exp (x := (10 : ℝ)) (by norm_num)]
    dsimp [g]; rw [logisticGrowth_of_ne_zero (by norm_num)]
    simp only [Nat.cast_one, mul_one, show (1 : ℝ) / (1 / 10) - 1 = 9 by norm_num]
    rw [lt_div_iff₀ (by linarith [Real.exp_pos (-10)])]; linarith
  have htrue_tend := tendsto_tildeFactorStep_atTop (K := 1) (α := 4 / 5) (pd := 1 / 2)
    (β := 1 / 100) (areaCap := Real.pi) (g := g) (m := 1 / 10) zero_lt_one hα_mem.1 hα_mem.2
    hpd_mem (by norm_num) Real.pi_pos.le (fun _ hy ↦ hg_maps hy) hm₀
  have htrue_gt : (1 / 10 : ℝ) < tildeFactor 1 (4 / 5) (1 / 2) (1 / 100) Real.pi g (1 / 10) := by
    have hstep2 : (1 / 10 : ℝ) <
        tildeFactorStep 1 (4 / 5) (1 / 2) (1 / 100) Real.pi g 2 (1 / 10) := by
      rw [tildeFactorStep_succ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        Real.pi_pos.le g 1 hm₀.1, tildeFactorStep_one]
      exact lt_of_lt_of_le (by linarith [Real.pi_lt_four]) (le_max_right _ _)
    exact hstep2.trans_le (ge_of_tendsto htrue_tend
      (eventually_ge_atTop 2 |>.mono fun n hn ↦ monotone_tildeFactorStep g hm₀.1 hn))
  have hprinted_le : tildeFactorPrintedNoBeta 1 (4 / 5) (1 / 2) Real.pi g (1 / 10) ≤ 1 / 10 := by
    rw [tildeFactorPrintedNoBeta_def]; refine ciSup_le fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn; · simp
    have hgn := hg_maps.iterate n hm₀
    have hpow_le : (4 / 5 : ℝ) ^ n * (1 - 1 / 2) ^ n ≤ 2 / 5 := by
      rw [← mul_pow, show (4 / 5 : ℝ) * (1 - 1 / 2) = 2 / 5 by norm_num]
      simpa using pow_le_pow_of_le_one (a := (2 / 5 : ℝ)) (by norm_num) (by norm_num)
        (Nat.one_le_iff_ne_zero.mpr hn)
    have hsum_ge : (1 : ℝ) ≤ ∑ i ∈ Finset.range n, (4 / 5 : ℝ) ^ i * (1 - 1 / 2) ^ i := by
      simpa using Finset.single_le_sum
        (fun i _ ↦ (by positivity : (0 : ℝ) ≤ (4 / 5 : ℝ) ^ i * (1 - 1 / 2) ^ i))
        (Finset.mem_range.mpr (Nat.pos_of_ne_zero hn))
    have hmain : (4 / 5 : ℝ) ^ n * (1 - 1 / 2) ^ n * g^[n] (1 / 10) ≤ 2 / 5 := by
      nlinarith [hgn.1, hgn.2]
    have hpen : (2 : ℝ) < (4 / 5 : ℝ) * 1 * Real.pi *
        ∑ i ∈ Finset.range n, (4 / 5 : ℝ) ^ i * (1 - 1 / 2) ^ i := by nlinarith [Real.pi_gt_three]
    linarith
  have hne := ne_of_gt (hprinted_le.trans_lt htrue_gt)
  refine ⟨W, 1, 1, 4 / 5, 1 / 2, 1 / 100, g, P_hc, ν, 0, 1 / 10,
    hW, hvol_W_pos, zero_lt_one, zero_lt_one, hα_mem, hpd_mem, by norm_num, hP_hc, inferInstance,
    continuousOn_logisticGrowth zero_lt_one 10 1, hg_maps,
    fun _ hm ↦ le_logisticGrowth_one zero_lt_one (by norm_num) hm,
    fun _ ↦ ⟨by norm_num, by norm_num⟩, hm₀, ?_, ?_⟩
  · rwa [hvol_ball]
  · rw [hvol_ball]; exact fun htend ↦ hne (tendsto_nhds_unique htrue_tend htend)

/-! ### 6. Section 3.2 sparse and dense simulation regimes -/
private abbrev HardCoreSimRegimeProp (β : ℝ) (ν : Measure (Mark (1 / 10)))
    [IsProbabilityMeasure ν] : Prop :=
  let W : Set Plane := {x : Plane | ∀ i, x i ∈ Icc (0 : ℝ) 5}
  let g : ℝ → ℝ := logisticGrowth (1 / 10) 2 1
  ∃ (hW : IsCompact W) (hK : (0 : ℝ) < 1 / 10) (hg_cont : ContinuousOn g (Icc 0 (1 / 10)))
    (hg_maps : MapsTo g (Icc 0 (1 / 10)) (Icc 0 (1 / 10)))
    (hpd : (1 / 20 : ℝ) ∈ Ioo (0 : ℝ) 1) (P_hc : Measure (PointConfig Plane))
    (hP : IsHardCoreBirthLaw W (1 / 10) β P_hc)
    (π : StationaryPolicy (HardCorePattern.actions hW)) (x₀ : HardCorePattern W (1 / 10)),
    let κ := hardCoreBDGKernel hW hK hg_cont hg_maps hpd P_hc hP ν
    let r := hardCoreMarkReward hW 1
    (∀ m ∈ Icc (0 : ℝ) (1 / 10), m ≤ g m) ∧ 1 ≤ x₀.card ∧ x₀ ≠ HardCorePattern.empty ∧
    0 < hardCoreLowerValue hW (1 / 10) 1 (9 / 10) (1 / 20) β g ν x₀ ∧
    (∀ x, policyValue κ r (9 / 10) π.toRandPolicy x =
      optValue (feasibleActions := HardCorePattern.actions hW) κ r (9 / 10) x) ∧
    (∀ n x, hardCoreLowerValueStep hW (1 / 10) 1 (9 / 10) (1 / 20) β g ν n x ≤
        dpIter (HardCorePattern.actions_nonempty hW) κ r (9 / 10) n x ∧
      dpIter (HardCorePattern.actions_nonempty hW) κ r (9 / 10) n x ≤
        hardCoreUpperValueStep hW (1 / 10) 1 (9 / 10) (1 / 20) β g ν n x) ∧
    (∀ x, hardCoreLowerValue hW (1 / 10) 1 (9 / 10) (1 / 20) β g ν x ≤
        optValue (feasibleActions := HardCorePattern.actions hW) κ r (9 / 10) x ∧
      optValue (feasibleActions := HardCorePattern.actions hW) κ r (9 / 10) x ≤
        hardCoreUpperValue hW (1 / 10) 1 (9 / 10) (1 / 20) β g ν x)
private lemma hardCore_simulation_regime_aux {β : ℝ} (hβ : 0 < β)
    (hexP : ∃ P_hc : Measure (PointConfig Plane),
      IsHardCoreBirthLaw {x : Plane | ∀ i, x i ∈ Icc (0 : ℝ) 5} (1 / 10) β P_hc)
    (ν : Measure (Mark (1 / 10))) [IsProbabilityMeasure ν] : HardCoreSimRegimeProp β ν := by
  classical
  let W : Set Plane := {x : Plane | ∀ i, x i ∈ Icc (0 : ℝ) 5}; let g := logisticGrowth (1 / 10) 2 1
  have hW : IsCompact W := isCompact_planarBox 0 5; have hK : (0 : ℝ) < 1 / 10 := by norm_num
  have hg_cont : ContinuousOn g (Icc 0 (1 / 10)) := continuousOn_logisticGrowth hK 2 1
  have hg_maps : MapsTo g (Icc 0 (1 / 10)) (Icc 0 (1 / 10)) :=
    fun _ hm ↦ logisticGrowth_mem_Icc hK 2 1 hm
  have hpd : (1 / 20 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hα : (9 / 10 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨P_hc, hP⟩ := hexP; obtain ⟨π, _, hπ_opt⟩ := exists_optimal_stationaryPolicy_hardCore
    hW hK hg_cont hg_maps hpd P_hc hP ν zero_le_one hα
  let p₀ : Plane × Mark (1 / 10) := (0, ⟨1 / 10, by norm_num, by norm_num⟩)
  have hs₀_hc : IsHardCoreMarkedSet W (1 / 10) ({p₀} : Set (Plane × Mark (1 / 10))) :=
    ⟨fun q hq ↦ (mem_singleton_iff.mp hq).symm ▸ ⟨fun _ ↦ by simp [p₀], trivial⟩,
     fun q₁ hq₁ q₂ hq₂ hne ↦ absurd ((mem_singleton_iff.mp hq₁).trans
       (mem_singleton_iff.mp hq₂).symm) hne⟩
  let x₀ := HardCorePattern.ofFinset {p₀} (by simpa using hs₀_hc)
  have hx₀_card : 1 ≤ x₀.card := by
    rw [← HardCorePattern.card_toFinset hW, HardCorePattern.toFinset_ofFinset]; simp
  have hx₀_ne : x₀ ≠ HardCorePattern.empty := fun h ↦ by
    have hc := congrArg HardCorePattern.card h; rw [HardCorePattern.card_empty] at hc; omega
  have hvL_pos : 0 < hardCoreLowerValue hW (1 / 10) 1 (9 / 10) (1 / 20) β g ν x₀ := by
    have hstep1 : (1 / 10 : ℝ) =
        hardCoreLowerValueStep hW (1 / 10) 1 (9 / 10) (1 / 20) β g ν 1 x₀ := by
      rw [hardCoreLowerValueStep_def]
      simp [tildeFactorStep_one, x₀, HardCorePattern.toFinset_ofFinset, p₀]
    have hmono (n : ℕ) (hn : 1 ≤ n) :
        hardCoreLowerValueStep hW (1 / 10) 1 (9 / 10) (1 / 20) β g ν 1 x₀ ≤
          hardCoreLowerValueStep hW (1 / 10) 1 (9 / 10) (1 / 20) β g ν n x₀ := by
      rw [hardCoreLowerValueStep_def, hardCoreLowerValueStep_def]
      simp only [Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero, one_mul]
      have h1 := Finset.sum_le_sum (s := x₀.toFinset hW) fun p _ ↦
        monotone_tildeFactorStep g p.2.2.1 hn (K := 1 / 10) (α := 9 / 10) (pd := 1 / 20) (β := β)
          (areaCap := volume.real (Metric.closedBall p.1 (1 / 10) ∩ W))
      have h2 : 0 ≤ 1 * β * ∑ k ∈ Finset.Ico 1 n, (9 / 10 : ℝ) ^ k *
          ∫ w in W, (∫ l : Mark (1 / 10), tildeFactorStep (1 / 10) (9 / 10) (1 / 20) β
            (volume.real (Metric.closedBall w (1 / 10) ∩ W)) g (n - k) (l : ℝ) ∂ν) ∂volume :=
        mul_nonneg (by linarith) (Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity)
          (integral_nonneg fun w ↦ integral_nonneg fun l ↦
            (tildeFactorStep_mem_Icc hK hα.1 hα.2 hpd hβ.le ENNReal.toReal_nonneg
              (fun _ hy ↦ hg_maps hy) (n - k) l.2).1))
      linarith
    have htend := tendsto_hardCoreLowerValueStep hW hK hg_cont hg_maps hpd hβ.le ν 1 hα x₀
    linarith [ge_of_tendsto htend (eventually_ge_atTop 1 |>.mono hmono)]
  exact ⟨hW, hK, hg_cont, hg_maps, hpd, P_hc, hP, π, x₀,
    fun _ hm ↦ le_logisticGrowth_one hK (by norm_num) hm, hx₀_card, hx₀_ne, hvL_pos, hπ_opt,
    fun n x ↦ hardCoreDpIter_bounds hW hK hg_cont hg_maps hpd hβ P_hc hP ν zero_lt_one hα n x,
    fun x ↦ hardCoreOptValue_bounds hW hK hg_cont hg_maps hpd hβ P_hc hP ν zero_lt_one hα x⟩

/-- **Sparse simulation regime instantiation** ($\beta = 1$, $W = [0, 5]^2$, $K = 0.1$,
$\lambda = 2$, $p_d = 0.05$, $\alpha = 0.9$, $R = 1$). -/
theorem hardCore_sparse_simulation_bounds (ν : Measure (Mark (1 / 10))) [IsProbabilityMeasure ν] :
    let W : Set Plane := {x : Plane | ∀ i, x i ∈ Icc (0 : ℝ) 5}
    let g : ℝ → ℝ := logisticGrowth (1 / 10) 2 1
    ∃ (hW : IsCompact W) (hK : (0 : ℝ) < 1 / 10) (hg_cont : ContinuousOn g (Icc 0 (1 / 10)))
      (hg_maps : MapsTo g (Icc 0 (1 / 10)) (Icc 0 (1 / 10)))
      (hpd : (1 / 20 : ℝ) ∈ Ioo (0 : ℝ) 1) (P_hc : Measure (PointConfig Plane))
      (hP : IsHardCoreBirthLaw W (1 / 10) 1 P_hc)
      (π : StationaryPolicy (HardCorePattern.actions hW)) (x₀ : HardCorePattern W (1 / 10)),
      let κ := hardCoreBDGKernel hW hK hg_cont hg_maps hpd P_hc hP ν
      let r := hardCoreMarkReward hW 1
      (∀ m ∈ Icc (0 : ℝ) (1 / 10), m ≤ g m) ∧ 1 ≤ x₀.card ∧ x₀ ≠ HardCorePattern.empty ∧
      0 < hardCoreLowerValue hW (1 / 10) 1 (9 / 10) (1 / 20) 1 g ν x₀ ∧
      (∀ x, policyValue κ r (9 / 10) π.toRandPolicy x =
        optValue (feasibleActions := HardCorePattern.actions hW) κ r (9 / 10) x) ∧
      (∀ n x, hardCoreLowerValueStep hW (1 / 10) 1 (9 / 10) (1 / 20) 1 g ν n x ≤
          dpIter (HardCorePattern.actions_nonempty hW) κ r (9 / 10) n x ∧
        dpIter (HardCorePattern.actions_nonempty hW) κ r (9 / 10) n x ≤
          hardCoreUpperValueStep hW (1 / 10) 1 (9 / 10) (1 / 20) 1 g ν n x) ∧
      (∀ x, hardCoreLowerValue hW (1 / 10) 1 (9 / 10) (1 / 20) 1 g ν x ≤
          optValue (feasibleActions := HardCorePattern.actions hW) κ r (9 / 10) x ∧
        optValue (feasibleActions := HardCorePattern.actions hW) κ r (9 / 10) x ≤
          hardCoreUpperValue hW (1 / 10) 1 (9 / 10) (1 / 20) 1 g ν x) :=
  hardCore_simulation_regime_aux zero_lt_one exists_isHardCoreBirthLaw_sparse_sim ν

/-- **Dense simulation regime instantiation** ($\beta = 4.3$, $W = [0, 5]^2$, $K = 0.1$,
$\lambda = 2$, $p_d = 0.05$, $\alpha = 0.9$, $R = 1$). -/
theorem hardCore_dense_simulation_bounds (ν : Measure (Mark (1 / 10))) [IsProbabilityMeasure ν] :
    let W : Set Plane := {x : Plane | ∀ i, x i ∈ Icc (0 : ℝ) 5}
    let g : ℝ → ℝ := logisticGrowth (1 / 10) 2 1
    ∃ (hW : IsCompact W) (hK : (0 : ℝ) < 1 / 10) (hg_cont : ContinuousOn g (Icc 0 (1 / 10)))
      (hg_maps : MapsTo g (Icc 0 (1 / 10)) (Icc 0 (1 / 10)))
      (hpd : (1 / 20 : ℝ) ∈ Ioo (0 : ℝ) 1) (P_hc : Measure (PointConfig Plane))
      (hP : IsHardCoreBirthLaw W (1 / 10) (43 / 10) P_hc)
      (π : StationaryPolicy (HardCorePattern.actions hW)) (x₀ : HardCorePattern W (1 / 10)),
      let κ := hardCoreBDGKernel hW hK hg_cont hg_maps hpd P_hc hP ν
      let r := hardCoreMarkReward hW 1
      (∀ m ∈ Icc (0 : ℝ) (1 / 10), m ≤ g m) ∧ 1 ≤ x₀.card ∧ x₀ ≠ HardCorePattern.empty ∧
      0 < hardCoreLowerValue hW (1 / 10) 1 (9 / 10) (1 / 20) (43 / 10) g ν x₀ ∧
      (∀ x, policyValue κ r (9 / 10) π.toRandPolicy x =
        optValue (feasibleActions := HardCorePattern.actions hW) κ r (9 / 10) x) ∧
      (∀ n x, hardCoreLowerValueStep hW (1 / 10) 1 (9 / 10) (1 / 20) (43 / 10) g ν n x ≤
          dpIter (HardCorePattern.actions_nonempty hW) κ r (9 / 10) n x ∧
        dpIter (HardCorePattern.actions_nonempty hW) κ r (9 / 10) n x ≤
          hardCoreUpperValueStep hW (1 / 10) 1 (9 / 10) (1 / 20) (43 / 10) g ν n x) ∧
      (∀ x, hardCoreLowerValue hW (1 / 10) 1 (9 / 10) (1 / 20) (43 / 10) g ν x ≤
          optValue (feasibleActions := HardCorePattern.actions hW) κ r (9 / 10) x ∧
        optValue (feasibleActions := HardCorePattern.actions hW) κ r (9 / 10) x ≤
          hardCoreUpperValue hW (1 / 10) 1 (9 / 10) (1 / 20) (43 / 10) g ν x) :=
  hardCore_simulation_regime_aux (by norm_num) exists_isHardCoreBirthLaw_dense_sim ν
end Papers.arxiv_2309_03752
