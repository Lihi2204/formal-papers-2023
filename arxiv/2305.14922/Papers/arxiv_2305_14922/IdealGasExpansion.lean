module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Colangeli, Antonio Di Francesco,
   Lamberto Rondoni, "Finite reservoirs and irreversibility corrections to Hamiltonian systems
   statistics", arXiv:2305.14922 (v1), https://arxiv.org/abs/2305.14922v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14922.IdealGasBilliard
public import Papers.arxiv_2305_14922.JarzynskiTheory

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Irreversible Expansion of an Ideal Gas: Asymptotics, Relaxation Scale, and Barrier Work

Formalizes the asymptotic, timescale, and barrier-protocol results of Section 4 of Colangeli–Di
Francesco–Rondoni (`arXiv:2305.14922v1`),
building on the specular billiard dynamics and series representation in
`Papers.arxiv_2305_14922.IdealGasBilliard`:

1. **Bounds and small/large-time asymptotics of `N_R(τ) / N`**:
   `0 < N_R(τ) / N < 1` for `τ > 0`, `N_R(τ) / N → 0` as `τ → 0⁺`, quantitative equipartition
   error bound `|N_R(τ) / N - 1 / 2| ≤ 2 L / (σ τ √(2π))`, and asymptotic equipartition
   `N_R(τ) / N → 1 / 2` as `τ → ∞`.
2. **Characteristic relaxation timescale vs. divergent mean collision time (Eq. 4.5)**:
   we prove `¬ Integrable (fun v₀ ↦ |v₀|⁻¹) (gaussianReal 0 (σ ^ 2).toNNReal)` (so
   `2 L ⟨1 / |v|⟩` does not exist in 1D), and derive `t̂ = 2 L / ⟨|v|⟩ = √(2π) L / σ` from
   `TauCeti.Probability.integral_abs_gaussianReal`.
3. **Barrier potential, work rate, and half-box free energy (Eqs. 4.6–4.7)**:
   `wallProtocol` (`t (τ - t)`), `barrierPotential`, and `barrierWorkRate` parameterized over
   general support `[a, b]`, instantiated at both `[1 / 2 - ε, 1 / 2 + ε]` and box-centered
   `[-ε, ε]`, plus the half-box vs. full-box free-energy difference `ΔF = -β⁻¹ log 2`.

## Source correspondence (`main_arxiv.tex`)

* `\label{eq:N_R_2}` asymptotics: `rightFractionIntegral_nonneg`, `rightFractionIntegral_le_one`,
  `rightFractionIntegral_pos`, `rightFractionIntegral_lt_one`,
  `tendsto_rightFractionIntegral_nhdsGT_zero`, `abs_rightFractionIntegral_sub_half_le`,
  `tendsto_rightFractionIntegral_atTop`.
* `\label{eq:average_collision_time}`: `not_integrable_inv_abs_gaussianReal`,
  `not_integrable_inv_gaussianReal`, `not_integrable_collisionTime_gaussianReal`,
  `characteristicRelaxationTime`, `characteristicRelaxationTime_eq_two_mul_div_integral_abs`.
* Eqs. (4.6)–(4.7): `wallProtocol`, `barrierPotential`, `barrierWorkRate`,
  `barrierPotential_half_dur`, `barrierPotential_nonneg`, `hasDerivAt_barrierPotential`,
  `integral_barrierWorkRate_eq_sub`, `halfBox_canonicalPartition_eq`,
  `fullBox_canonicalPartition_eq`, `idealGas_freeEnergyDiff_eq`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability TauCeti.Real
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2305_14922

/-! ### 1. Bounds, Small-Time Limit, and Large-Time Equipartition of `N_R(τ) / N` -/

/-- Nonnegativity of `rightFractionIntegral`. -/
theorem rightFractionIntegral_nonneg (L σ τ : ℝ) : 0 ≤ rightFractionIntegral L σ τ := by
  rw [rightFractionIntegral_def]; exact measureReal_nonneg

/-- Upper bound `rightFractionIntegral L σ τ ≤ 1` for `0 < L`. -/
theorem rightFractionIntegral_le_one {L : ℝ} (hL : 0 < L) (σ τ : ℝ) :
    rightFractionIntegral L σ τ ≤ 1 := by
  have : IsProbabilityMeasure (boxLeftPosMeasure L) := isProbabilityMeasure_boxLeftPosMeasure hL
  rw [rightFractionIntegral_def]; exact measureReal_le_one

private lemma integrable_rightProb_fiber {L σ τ : ℝ} (_hL : 0 < L) :
    IntegrableOn (fun x₀ ↦ (gaussianReal 0 (Real.toNNReal (σ ^ 2))).real
      {v₀ : ℝ | boxBilliardPos L x₀ v₀ τ ∈ Ioc 0 L}) (Ioo (-L) 0) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (-L) 0)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  exact Integrable.of_bound
    (measurable_measure_prodMk_left (measurableSet_Ioc.preimage
      (measurable_boxBilliardPos L τ))).ennreal_toReal.aestronglyMeasurable
    (1 : ℝ) (ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)

/-- Strict positivity `0 < N_R(τ) / N` for `0 < L`, `0 < σ`, `0 < τ`. -/
theorem rightFractionIntegral_pos {L σ τ : ℝ} (hL : 0 < L) (hσ : 0 < σ) (hτ : 0 < τ) :
    0 < rightFractionIntegral L σ τ := by
  set φ : ℝ → ℝ := fun x₀ ↦
    (gaussianReal 0 (Real.toNNReal (σ ^ 2))).real (rightArrivalInterval L τ x₀ 0)
  have hφ_cont : Continuous φ := by
    have hfun : φ = fun x₀ ↦ (erf ((2 * L - x₀) / (Real.sqrt 2 * σ * τ)) -
        erf ((-x₀) / (Real.sqrt 2 * σ * τ))) / 2 := by
      ext x₀; dsimp [φ]
      rw [rightArrivalInterval_def, gaussianReal_Ioo_erf_eq hσ
        (div_le_div_of_nonneg_right (by linarith) hτ.le)]
      congr 2
      · simp only [Nat.cast_zero, mul_zero, zero_add]
        field_simp [hσ.ne', hτ.ne']
      · simp only [Nat.cast_zero, mul_zero]
        congr 1; rw [neg_div]; field_simp [hσ.ne', hτ.ne']; ring
    rw [hfun]; fun_prop
  have hφ_pos : ∀ x₀ : ℝ, 0 < φ x₀ := fun x₀ ↦ by
    dsimp [φ]; rw [rightArrivalInterval_def]
    exact gaussianReal_Ioo_pos hσ (div_lt_div_of_pos_right (by linarith) hτ)
  have hint_pos : 0 < ∫ x₀ in (-L)..0, φ x₀ :=
    _root_.intervalIntegral.integral_pos (by linarith : -L < 0) hφ_cont.continuousOn
      (fun x₀ _ ↦ (hφ_pos x₀).le) ⟨-L / 2, ⟨by linarith, by linarith⟩, hφ_pos (-L / 2)⟩
  have hle : L⁻¹ * ∫ x₀ in (-L)..0, φ x₀ ≤ rightFractionIntegral L σ τ := by
    rw [rightFractionIntegral_eq_integral_pos hL hσ.ne' hτ]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hL.le)
    rw [_root_.intervalIntegral.integral_of_le (by linarith : -L ≤ 0),
      _root_.intervalIntegral.integral_of_le (by linarith : -L ≤ 0),
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_mono_on (hφ_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (integrable_rightProb_fiber hL) measurableSet_Ioo fun x₀ hx₀ ↦ ?_
    rw [rightArrivalSet_eq_iUnion hL hτ hx₀]
    exact measureReal_mono (subset_union_of_subset_left (subset_iUnion _ 0) _)
      (measure_ne_top _ _)
  exact lt_of_lt_of_le (mul_pos (inv_pos.mpr hL) hint_pos) hle

/-- Strict upper bound `N_R(τ) / N < 1` for `0 < L`, `0 < σ`, `0 < τ`. -/
theorem rightFractionIntegral_lt_one {L σ τ : ℝ} (hL : 0 < L) (hσ : 0 < σ) (hτ : 0 < τ) :
    rightFractionIntegral L σ τ < 1 := by
  set ψ : ℝ → ℝ := fun x₀ ↦
    (gaussianReal 0 (Real.toNNReal (σ ^ 2))).real (Ioo ((-L - x₀) / τ) (-x₀ / τ))
  have hψ_cont : Continuous ψ := by
    have hfun : ψ = fun x₀ ↦ (erf ((-x₀) / (Real.sqrt 2 * σ * τ)) -
        erf ((-L - x₀) / (Real.sqrt 2 * σ * τ))) / 2 := by
      ext x₀; dsimp [ψ]
      rw [gaussianReal_Ioo_erf_eq hσ (div_le_div_of_nonneg_right (by linarith) hτ.le)]
      congr 2 <;> field_simp [hσ.ne', hτ.ne']
    rw [hfun]; fun_prop
  have hψ_pos : ∀ x₀ : ℝ, 0 < ψ x₀ := fun x₀ ↦
    gaussianReal_Ioo_pos hσ (div_lt_div_of_pos_right (by linarith) hτ)
  have hint_pos : 0 < L⁻¹ * ∫ x₀ in (-L)..0, ψ x₀ :=
    mul_pos (inv_pos.mpr hL)
      (_root_.intervalIntegral.integral_pos (by linarith : -L < 0) hψ_cont.continuousOn
        (fun x₀ _ ↦ (hψ_pos x₀).le) ⟨-L / 2, ⟨by linarith, by linarith⟩, hψ_pos (-L / 2)⟩)
  have hcompl : ∀ x₀ ∈ Ioo (-L) 0,
      (gaussianReal 0 (Real.toNNReal (σ ^ 2))).real
          {v₀ : ℝ | boxBilliardPos L x₀ v₀ τ ∈ Ioc 0 L} + ψ x₀ ≤ 1 := fun x₀ _ ↦ by
    have hdisj : Disjoint {v₀ : ℝ | boxBilliardPos L x₀ v₀ τ ∈ Ioc 0 L}
        (Ioo ((-L - x₀) / τ) (-x₀ / τ)) := by
      rw [Set.disjoint_left]; intro v₀ hv₀ hv_stay
      have h1 := (div_lt_iff₀ hτ).mp hv_stay.1
      have h2 := (lt_div_iff₀ hτ).mp hv_stay.2
      have hbd : x₀ + v₀ * τ ∈ Ioo (-L) 0 := ⟨by linarith, by linarith⟩
      have hpos : boxBilliardPos L x₀ v₀ τ = x₀ + v₀ * τ := by
        have h' : boxBilliardPos L x₀ v₀ τ = boxBilliardPos L (x₀ + v₀ * τ) 0 0 := by
          simp only [boxBilliardPos_def, mul_zero, add_zero]
        rw [h', boxBilliardPos_zero hL ⟨hbd.1.le, hbd.2.le.trans hL.le⟩ 0]
      rw [mem_ofPred_eq, hpos] at hv₀; linarith [hv₀.1, hbd.2]
    rw [← measureReal_union hdisj measurableSet_Ioo (measure_ne_top _ _) (measure_ne_top _ _)]
    exact measureReal_le_one
  have hle : rightFractionIntegral L σ τ + L⁻¹ * ∫ x₀ in (-L)..0, ψ x₀ ≤ 1 := by
    rw [rightFractionIntegral_eq_integral_pos hL hσ.ne' hτ, ← mul_add]
    have hint_R : IntervalIntegrable (fun x₀ ↦ (gaussianReal 0 (Real.toNNReal (σ ^ 2))).real
        {v₀ : ℝ | boxBilliardPos L x₀ v₀ τ ∈ Ioc 0 L}) volume (-L) 0 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : -L ≤ 0)).mpr
        (integrable_rightProb_fiber hL)
    have hint_sum : ∫ x₀ in (-L)..0,
        ((gaussianReal 0 (Real.toNNReal (σ ^ 2))).real
          {v₀ : ℝ | boxBilliardPos L x₀ v₀ τ ∈ Ioc 0 L} + ψ x₀) ≤ L := by
      rw [_root_.intervalIntegral.integral_of_le (by linarith : -L ≤ 0),
        ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine (setIntegral_mono_on
        ((integrable_rightProb_fiber hL).add
          (hψ_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self))
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
        measurableSet_Ioo hcompl).trans ?_
      simp only [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ 0 - -L)]
      linarith
    rw [← _root_.intervalIntegral.integral_add hint_R (hψ_cont.intervalIntegrable _ _)]
    calc L⁻¹ * _ ≤ L⁻¹ * L := mul_le_mul_of_nonneg_left hint_sum (inv_nonneg.mpr hL.le)
      _ = 1 := inv_mul_cancel₀ hL.ne'
  linarith

/-- Small-time limit (`τ → 0⁺`): the right-half particle fraction converges to the initial
confinement value `0`. -/
theorem tendsto_rightFractionIntegral_nhdsGT_zero {L σ : ℝ} (hL : 0 < L) (_hσ : 0 < σ) :
    Tendsto (fun τ : ℝ ↦ rightFractionIntegral L σ τ) (𝓝[>] 0) (𝓝 0) := by
  have : IsProbabilityMeasure (boxLeftPosMeasure L) := isProbabilityMeasure_boxLeftPosMeasure hL
  set μ : Measure (ℝ × ℝ) := (boxLeftPosMeasure L).prod (gaussianReal 0 (Real.toNNReal (σ ^ 2)))
  set F : ℝ → ℝ × ℝ → ℝ := fun τ p ↦ if boxBilliardPos L p.1 p.2 τ ∈ Ioo 0 L then 1 else 0
  have hform : ∀ τ : ℝ, rightFractionIntegral L σ τ = ∫ p : ℝ × ℝ, F τ p ∂μ := fun τ ↦ by
    have hm : MeasurableSet {p : ℝ × ℝ | boxBilliardPos L p.1 p.2 τ ∈ Ioo 0 L} :=
      measurableSet_Ioo.preimage (measurable_boxBilliardPos L τ)
    rw [rightFractionIntegral_def, ← integral_indicator_one hm]
    congr 1; ext p; simp [F, Set.indicator_apply]
  simp_rw [hform]
  have hae_p : ∀ᵐ p : ℝ × ℝ ∂μ, p.1 ∈ Ioo (-L) 0 := by
    rw [ae_iff, show {p : ℝ × ℝ | ¬p.1 ∈ Ioo (-L) 0} = (Ioo (-L) 0)ᶜ ×ˢ univ by ext; simp,
      Measure.prod_prod, boxLeftPosMeasure_def, Measure.restrict_apply measurableSet_Ioo.compl,
      compl_inter_self, measure_empty, zero_mul]
  have hpt : ∀ᵐ p : ℝ × ℝ ∂μ, Tendsto (fun τ : ℝ ↦ F τ p) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [hae_p] with p hp
    have hcont : Continuous (fun τ : ℝ ↦ p.1 + p.2 * τ) := by fun_prop
    have hnhds : ∀ᶠ τ in 𝓝[>] (0 : ℝ), p.1 + p.2 * τ ∈ Ioo (-L) 0 :=
      nhdsWithin_le_nhds (hcont.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (by simpa using hp)))
    have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), F τ p = 0 := by
      filter_upwards [hnhds] with τ hτ
      have hpos : boxBilliardPos L p.1 p.2 τ = p.1 + p.2 * τ := by
        have h' : boxBilliardPos L p.1 p.2 τ = boxBilliardPos L (p.1 + p.2 * τ) 0 0 := by
          simp only [boxBilliardPos_def, mul_zero, add_zero]
        rw [h', boxBilliardPos_zero hL ⟨hτ.1.le, hτ.2.le.trans hL.le⟩ 0]
      dsimp [F]; rw [ite_eq_right_iff]
      intro hmem; rw [hpos] at hmem; linarith [hmem.1, hτ.2]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  simpa using tendsto_integral_filter_of_dominated_convergence (F := F) (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun τ ↦
      ((measurable_const.ite (measurableSet_Ioo.preimage (measurable_boxBilliardPos L τ))
        measurable_const)).aestronglyMeasurable)
    (Eventually.of_forall fun τ ↦ ae_of_all _ fun _ ↦ by
      dsimp [F]; split_ifs <;> norm_num)
    (integrable_const (1 : ℝ)) hpt

private lemma gaussianPDFReal_monotoneOn_Iic {v : ℝ≥0} :
    MonotoneOn (gaussianPDFReal 0 v) (Iic 0) := fun x _ y hy hxy ↦ by
  rw [← gaussianPDFReal_zero_neg v x, ← gaussianPDFReal_zero_neg v y]
  exact antitoneOn_gaussianPDFReal 0 v (neg_nonneg.mpr hy) (neg_nonneg.mpr (hxy.trans hy))
    (neg_le_neg hxy)

private lemma intervalIntegral_antitone_diff_le {g : ℝ → ℝ} (hg : AntitoneOn g (Ici 0))
    (hg_cont : Continuous g) {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (heq : b - a = c - b) :
    0 ≤ (∫ x in a..b, g x) - (∫ x in b..c, g x) ∧
      (∫ x in a..b, g x) - (∫ x in b..c, g x) ≤ (b - a) * (g a - g c) := by
  have hi1 : IntervalIntegrable g volume a b := hg_cont.intervalIntegrable a b
  have hi2 : IntervalIntegrable g volume b c := hg_cont.intervalIntegrable b c
  have h1_ge : (b - a) * g b ≤ ∫ x in a..b, g x := by
    simpa [smul_eq_mul] using _root_.intervalIntegral.integral_mono_on hab intervalIntegrable_const
      hi1 (fun x hx ↦ hg (ha.trans hx.1) (ha.trans hab) hx.2)
  have h1_le : ∫ x in a..b, g x ≤ (b - a) * g a := by
    simpa [smul_eq_mul] using _root_.intervalIntegral.integral_mono_on hab hi1
      intervalIntegrable_const (fun x hx ↦ hg ha (ha.trans hx.1) hx.1)
  have h2_ge : (c - b) * g c ≤ ∫ x in b..c, g x := by
    simpa [smul_eq_mul] using _root_.intervalIntegral.integral_mono_on hbc intervalIntegrable_const
      hi2 (fun x hx ↦ hg (ha.trans (hab.trans hx.1)) (ha.trans (hab.trans hbc)) hx.2)
  have h2_le : ∫ x in b..c, g x ≤ (c - b) * g b := by
    simpa [smul_eq_mul] using _root_.intervalIntegral.integral_mono_on hbc hi2
      intervalIntegrable_const (fun x hx ↦ hg (ha.trans hab) (ha.trans (hab.trans hx.1)) hx.1)
  rw [← heq] at h2_ge h2_le
  exact ⟨by linarith, by linarith⟩

private lemma intervalIntegral_monotone_diff_le {g : ℝ → ℝ} (hg : MonotoneOn g (Iic 0))
    (hg_cont : Continuous g) {a b c : ℝ} (hc : c ≤ 0) (hab : a ≤ b) (hbc : b ≤ c)
    (heq : b - a = c - b) :
    0 ≤ (∫ x in b..c, g x) - (∫ x in a..b, g x) ∧
      (∫ x in b..c, g x) - (∫ x in a..b, g x) ≤ (b - a) * (g c - g a) := by
  have hanti : AntitoneOn (fun x ↦ g (-x)) (Ici 0) :=
    fun x hx y hy hxy ↦ hg (neg_nonpos.mpr hy) (neg_nonpos.mpr hx) (neg_le_neg hxy)
  have h := intervalIntegral_antitone_diff_le hanti (hg_cont.comp continuous_neg)
    (neg_nonneg.mpr hc) (neg_le_neg hbc) (neg_le_neg hab) (by linarith)
  simp_rw [_root_.intervalIntegral.integral_comp_neg, neg_neg] at h
  simpa [show (-b) - (-c) = b - a by linarith] using h

private lemma summable_measureReal_of_pairwise {ν : Measure ℝ} [IsFiniteMeasure ν] {f : ℕ → Set ℝ}
    (hd : Pairwise (fun m n ↦ Disjoint (f m) (f n))) (hm : ∀ n, MeasurableSet (f n)) :
    Summable (fun n ↦ ν.real (f n)) :=
  ENNReal.summable_toReal (by rw [← measure_iUnion hd hm]; exact measure_ne_top _ _)

private lemma measureReal_iUnion_eq_tsum {ν : Measure ℝ} [IsFiniteMeasure ν] {f : ℕ → Set ℝ}
    (hd : Pairwise (fun m n ↦ Disjoint (f m) (f n))) (hm : ∀ n, MeasurableSet (f n)) :
    ν.real (⋃ n : ℕ, f n) = ∑' n : ℕ, ν.real (f n) := by
  rw [measureReal_def, measure_iUnion hd hm, ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _)]
  rfl

private lemma fiber_rightProb_sub_half_le {L σ τ x₀ : ℝ} (hL : 0 < L) (hσ : 0 < σ)
    (hτ : 0 < τ) (hx₀ : x₀ ∈ Ioo (-L) 0) :
    |(gaussianReal 0 (Real.toNNReal (σ ^ 2))).real
        {v₀ : ℝ | boxBilliardPos L x₀ v₀ τ ∈ Ioc 0 L} - 1 / 2| ≤
      2 * L / (σ * τ * Real.sqrt (2 * Real.pi)) := by
  set v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hv : v ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]; exact not_le.mpr (sq_pos_of_ne_zero hσ.ne')
  set ν : Measure ℝ := gaussianReal 0 v
  set g : ℝ → ℝ := gaussianPDFReal 0 v
  have hg_cont : Continuous g := by
    have : g = fun x ↦ (σ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by
      ext x; exact gaussianPDFReal_eq_exp_mul hσ x
    rw [this]; fun_prop
  have hg_le0 : ∀ x : ℝ, g x ≤ g 0 := fun x ↦ by
    rcases le_total 0 x with hx | hx
    · exact antitoneOn_gaussianPDFReal 0 v le_rfl hx hx
    · exact gaussianPDFReal_monotoneOn_Iic hx le_rfl hx
  have hg0 : g 0 = (σ * Real.sqrt (2 * Real.pi))⁻¹ := by
    dsimp [g]; rw [gaussianPDFReal_eq_exp_mul hσ]; simp
  set t : ℤ → ℝ := fun m ↦ (2 * (m : ℝ) * L - x₀) / τ
  have ht_step : ∀ m : ℤ, t (m + 1) - t m = 2 * L / τ := fun m ↦ by
    dsimp [t]; push_cast; ring
  have ht_step2 : ∀ k : ℤ, t (2 * k + 2) - t (2 * k + 1) = 2 * L / τ := fun k ↦ by
    simpa [add_assoc] using ht_step (2 * k + 1)
  have ht_lt : ∀ m : ℤ, t m < t (m + 1) := fun m ↦ by
    linarith [ht_step m, show 0 < 2 * L / τ by positivity]
  have ht_lt2 : ∀ k : ℤ, t (2 * k + 1) < t (2 * k + 2) := fun k ↦ by
    simpa [add_assoc] using ht_lt (2 * k + 1)
  have ht_mono : StrictMono t := strictMono_int_of_lt_succ ht_lt
  set I : ℤ → Set ℝ := fun k ↦ Ioo (t (2 * k)) (t (2 * k + 1))
  set J : ℤ → Set ℝ := fun k ↦ Ioo (t (2 * k + 1)) (t (2 * k + 2))
  have hR_eq : ∀ n : ℕ, rightArrivalInterval L τ x₀ n = I (n : ℤ) := fun n ↦ by
    rw [rightArrivalInterval_def]; dsimp [I, t]; push_cast; ring_nf
  have hL_eq : ∀ n : ℕ, leftArrivalInterval L τ x₀ n = I (-(n : ℤ) - 1) := fun n ↦ by
    rw [leftArrivalInterval_def]; dsimp [I, t]; push_cast; congr 2 <;> ring
  have hpw : ∀ {a b : ℤ → ℝ}, (∀ {i j}, i < j → b i ≤ a j) →
      Pairwise (fun i j ↦ Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))) := fun {a b} h ↦ by
    have hlt : ∀ {i j}, i < j → Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)) := fun hij ↦ by
      rw [Set.disjoint_left]; intro x hxi hxj; linarith [hxi.2, hxj.1, h hij]
    exact fun i j hij ↦ (lt_or_gt_of_ne hij).elim hlt fun hji ↦ (hlt hji).symm
  have hI_disj : Pairwise (fun a b ↦ Disjoint (I a) (I b)) :=
    hpw fun {a b} hab ↦ ht_mono.monotone (by omega)
  have hJ_disj : Pairwise (fun a b ↦ Disjoint (J a) (J b)) :=
    hpw fun {a b} hab ↦ ht_mono.monotone (by omega)
  have hIJ_disj : ∀ a b : ℤ, Disjoint (I a) (J b) := fun a b ↦ by
    rw [Set.disjoint_left]; intro y hya hyb
    rcases le_or_gt a b with hab | hab
    · linarith [hya.2, hyb.1, ht_mono.monotone (show 2 * a + 1 ≤ 2 * b + 1 by omega)]
    · linarith [hya.1, hyb.2, ht_mono.monotone (show 2 * b + 2 ≤ 2 * a by omega)]
  have hcover : (⋃ k : ℤ, I k) ∪ (⋃ k : ℤ, J k) = (Set.range t)ᶜ := by
    ext v₀; constructor
    · rintro (⟨_, ⟨k, rfl⟩, hvk⟩ | ⟨_, ⟨k, rfl⟩, hvk⟩) <;> rintro ⟨m, rfl⟩
      · rcases le_or_gt m (2 * k) with hm | hm
        · linarith [ht_mono.monotone hm, hvk.1]
        · linarith [ht_mono.monotone (show 2 * k + 1 ≤ m by omega), hvk.2]
      · rcases le_or_gt m (2 * k + 1) with hm | hm
        · linarith [ht_mono.monotone hm, hvk.1]
        · linarith [ht_mono.monotone (show 2 * k + 2 ≤ m by omega), hvk.2]
    · intro hv₀
      set m : ℤ := ⌊(v₀ * τ + x₀) / (2 * L)⌋
      have hfl : (m : ℝ) ≤ (v₀ * τ + x₀) / (2 * L) := Int.floor_le _
      have hceil : (v₀ * τ + x₀) / (2 * L) < (m : ℝ) + 1 := Int.lt_floor_add_one _
      have hml : t m < v₀ := lt_of_le_of_ne (by
        dsimp [t]; rw [div_le_iff₀ hτ]
        linarith [(le_div_iff₀ (by positivity : 0 < 2 * L)).mp hfl]) fun heq ↦ hv₀ ⟨m, heq⟩
      have hmr : v₀ < t (m + 1) := by
        dsimp [t]; rw [lt_div_iff₀ hτ]
        have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * L)).mp hceil
        push_cast; linarith
      rcases Int.even_or_odd' m with ⟨k, hk | hk⟩
      · refine Or.inl (mem_iUnion.mpr ⟨k, ?_⟩); dsimp [I]; rw [← hk]; exact ⟨hml, hmr⟩
      · refine Or.inr (mem_iUnion.mpr ⟨k, ?_⟩); dsimp [J]
        refine ⟨by rwa [← hk], ?_⟩
        rwa [show m + 1 = 2 * k + 2 by omega] at hmr
  have : NullSingletonClass ν := nullSingletonClass_gaussianReal (μ := 0) hv
  have htot : ν.real (⋃ k : ℤ, I k) + ν.real (⋃ k : ℤ, J k) = 1 := by
    have hdisj : Disjoint (⋃ k : ℤ, I k) (⋃ k : ℤ, J k) :=
      disjoint_iUnion_left.mpr fun a ↦ disjoint_iUnion_right.mpr fun b ↦ hIJ_disj a b
    rw [← measureReal_union hdisj (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo)
        (measure_ne_top _ _) (measure_ne_top _ _), hcover,
      probReal_compl_eq_one_sub (Set.countable_range t).measurableSet,
      measureReal_def, (Set.countable_range t).measure_zero ν, ENNReal.toReal_zero, sub_zero]
  have hsplit_Z : ∀ F : ℤ → Set ℝ, (⋃ k : ℤ, F k) =
      (⋃ n : ℕ, F (n : ℤ)) ∪ (⋃ n : ℕ, F (-(n : ℤ) - 1)) := fun F ↦ by
    ext y; simp only [mem_iUnion, mem_union]; constructor
    · rintro ⟨k, hk⟩
      rcases le_or_gt 0 k with hk0 | hk0
      · exact Or.inl ⟨k.toNat, by rwa [Int.toNat_of_nonneg hk0]⟩
      · refine Or.inr ⟨(-k - 1).toNat, ?_⟩
        rw [show -((-k - 1).toNat : ℤ) - 1 = k by rw [Int.toNat_of_nonneg (by omega)]; omega]
        exact hk
    · rintro (⟨n, hn⟩ | ⟨n, hn⟩); exacts [⟨n, hn⟩, ⟨-(n : ℤ) - 1, hn⟩]
  have hR_set : {v₀ : ℝ | boxBilliardPos L x₀ v₀ τ ∈ Ioc 0 L} = ⋃ k : ℤ, I k := by
    rw [rightArrivalSet_eq_iUnion hL hτ hx₀, hsplit_Z I]; simp_rw [hR_eq, hL_eq]
  have hsum_Z : ∀ F : ℤ → Set ℝ, Pairwise (fun a b ↦ Disjoint (F a) (F b)) →
      (∀ k, MeasurableSet (F k)) →
      Summable (fun n : ℕ ↦ ν.real (F n)) ∧
        Summable (fun n : ℕ ↦ ν.real (F (-(n : ℤ) - 1))) := fun F hd hm ↦
    ⟨summable_measureReal_of_pairwise (fun m n hmn ↦ hd (Nat.cast_injective.ne hmn)) fun _ ↦ hm _,
      summable_measureReal_of_pairwise (fun m n hmn ↦ hd (by intro h; apply hmn; omega))
        fun _ ↦ hm _⟩
  obtain ⟨hsum_Ipos, hsum_Ineg⟩ := hsum_Z I hI_disj fun _ ↦ measurableSet_Ioo
  obtain ⟨hsum_Jpos, hsum_Jneg⟩ := hsum_Z J hJ_disj fun _ ↦ measurableSet_Ioo
  have hJ_split : ν.real (⋃ k : ℤ, J k) =
      (∑' n : ℕ, ν.real (J (n : ℤ))) + (∑' n : ℕ, ν.real (J (-(n : ℤ) - 1))) := by
    have hdJ : Disjoint (⋃ n : ℕ, J (n : ℤ)) (⋃ n : ℕ, J (-(n : ℤ) - 1)) :=
      disjoint_iUnion_left.mpr fun m ↦ disjoint_iUnion_right.mpr fun n ↦
        hJ_disj (by intro h; omega)
    rw [hsplit_Z J, measureReal_union hdJ (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo)
        (measure_ne_top _ _) (measure_ne_top _ _),
      measureReal_iUnion_eq_tsum (fun m n hmn ↦ hJ_disj (Nat.cast_injective.ne hmn))
        (fun _ ↦ measurableSet_Ioo),
      measureReal_iUnion_eq_tsum (fun m n hmn ↦ hJ_disj (by intro h; apply hmn; omega))
        (fun _ ↦ measurableSet_Ioo)]
  have hR_split : ν.real (⋃ k : ℤ, I k) =
      (∑' n : ℕ, ν.real (I (n : ℤ))) + (∑' n : ℕ, ν.real (I (-(n : ℤ) - 1))) := by
    rw [← hR_set, gaussianReal_rightSet_eq_tsum hL hτ hx₀]; simp_rw [hR_eq, hL_eq]
    exact hsum_Ipos.tsum_add hsum_Ineg
  set h : ℝ := 2 * L / τ
  set B : ℝ := h * g 0
  have hI_int : ∀ k : ℤ, ν.real (I k) = ∫ x in t (2 * k)..t (2 * k + 1), g x := fun k ↦
    gaussianReal_Ioo_eq_intervalIntegral hσ.ne' (ht_lt (2 * k)).le
  have hJ_int : ∀ k : ℤ, ν.real (J k) = ∫ x in t (2 * k + 1)..t (2 * k + 2), g x := fun k ↦
    gaussianReal_Ioo_eq_intervalIntegral hσ.ne' (ht_lt2 k).le
  have hpos_diff : ∀ n : ℕ, 0 ≤ ν.real (I (n : ℤ)) - ν.real (J (n : ℤ)) ∧
      ν.real (I (n : ℤ)) - ν.real (J (n : ℤ)) ≤
        h * (g (t (2 * (n : ℤ))) - g (t (2 * (n : ℤ) + 2))) := fun n ↦ by
    rw [hI_int, hJ_int]
    have ha0 : 0 ≤ t (2 * (n : ℤ)) := by
      dsimp [t]; push_cast; exact div_nonneg (by nlinarith [hx₀.2]) hτ.le
    simpa [ht_step, ht_step2] using intervalIntegral_antitone_diff_le
      (antitoneOn_gaussianPDFReal 0 v) hg_cont ha0 (ht_lt (2 * n)).le (ht_lt2 n).le
      (by rw [ht_step, ht_step2])
  have hpos_sum_bound : 0 ≤ (∑' n : ℕ, (ν.real (I (n : ℤ)) - ν.real (J (n : ℤ)))) ∧
      (∑' n : ℕ, (ν.real (I (n : ℤ)) - ν.real (J (n : ℤ)))) ≤ B := by
    refine ⟨tsum_nonneg fun n ↦ (hpos_diff n).1,
      (hsum_Ipos.sub hsum_Jpos).tsum_le_of_sum_range_le fun N ↦ ?_⟩
    have htel : ∑ n ∈ Finset.range N, (g (t (2 * (n : ℤ))) - g (t (2 * (n : ℤ) + 2))) =
        g (t 0) - g (t (2 * (N : ℤ))) := by
      simpa [Nat.cast_add, mul_add] using
        Finset.sum_range_sub' (fun n : ℕ ↦ g (t (2 * (n : ℤ)))) N
    calc ∑ n ∈ Finset.range N, (ν.real (I (n : ℤ)) - ν.real (J (n : ℤ)))
        ≤ ∑ n ∈ Finset.range N, h * (g (t (2 * (n : ℤ))) - g (t (2 * (n : ℤ) + 2))) :=
          Finset.sum_le_sum fun n _ ↦ (hpos_diff n).2
      _ = h * (g (t 0) - g (t (2 * (N : ℤ)))) := by rw [← Finset.mul_sum, htel]
      _ ≤ B := mul_le_mul_of_nonneg_left
          (by linarith [hg_le0 (t 0), gaussianPDFReal_nonneg 0 v (t (2 * (N : ℤ)))]) (by positivity)
  have hneg_diff : ∀ n : ℕ, 0 ≤ ν.real (J (-((n + 1 : ℕ) : ℤ) - 1)) -
        ν.real (I (-((n + 1 : ℕ) : ℤ) - 1)) ∧
      ν.real (J (-((n + 1 : ℕ) : ℤ) - 1)) - ν.real (I (-((n + 1 : ℕ) : ℤ) - 1)) ≤
        h * (g (t (-2 * ((n : ℤ) + 1))) - g (t (-2 * ((n : ℤ) + 1) - 2))) := fun n ↦ by
    set k : ℤ := -((n + 1 : ℕ) : ℤ) - 1
    have h2k : 2 * k + 2 = -2 * ((n : ℤ) + 1) := by dsimp [k]; omega
    have h2k0 : 2 * k = -2 * ((n : ℤ) + 1) - 2 := by dsimp [k]; omega
    rw [hI_int, hJ_int]
    have hc0 : t (2 * k + 2) ≤ 0 := by
      rw [h2k]; dsimp [t]
      refine div_nonpos_of_nonpos_of_nonneg ?_ hτ.le
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      push_cast; nlinarith [hx₀.1]
    have hdiff := intervalIntegral_monotone_diff_le gaussianPDFReal_monotoneOn_Iic hg_cont
      hc0 (ht_lt (2 * k)).le (ht_lt2 k).le (by rw [ht_step, ht_step2])
    rwa [ht_step, h2k, h2k0] at hdiff
  have hneg_sum_bound : 0 ≤ (∑' n : ℕ, (ν.real (J (-((n + 1 : ℕ) : ℤ) - 1)) -
        ν.real (I (-((n + 1 : ℕ) : ℤ) - 1)))) ∧
      (∑' n : ℕ, (ν.real (J (-((n + 1 : ℕ) : ℤ) - 1)) -
        ν.real (I (-((n + 1 : ℕ) : ℤ) - 1)))) ≤ B := by
    have hsumm := ((summable_nat_add_iff 1).mpr hsum_Jneg).sub
      ((summable_nat_add_iff 1).mpr hsum_Ineg)
    refine ⟨tsum_nonneg fun n ↦ (hneg_diff n).1, hsumm.tsum_le_of_sum_range_le fun N ↦ ?_⟩
    have htel : ∑ n ∈ Finset.range N, (g (t (-2 * ((n : ℤ) + 1))) -
          g (t (-2 * ((n : ℤ) + 1) - 2))) = g (t (-2)) - g (t (-2 * ((N : ℤ) + 1))) := by
      have hsub := Finset.sum_range_sub' (fun n : ℕ ↦ g (t (-2 * ((n : ℤ) + 1)))) N
      refine (Finset.sum_congr rfl fun n _ ↦ ?_).trans hsub
      rw [show (-2 * (((n + 1 : ℕ) : ℤ) + 1) : ℤ) = -2 * ((n : ℤ) + 1) - 2 by omega]
    calc ∑ n ∈ Finset.range N,
          (ν.real (J (-((n + 1 : ℕ) : ℤ) - 1)) - ν.real (I (-((n + 1 : ℕ) : ℤ) - 1)))
        ≤ ∑ n ∈ Finset.range N,
            h * (g (t (-2 * ((n : ℤ) + 1))) - g (t (-2 * ((n : ℤ) + 1) - 2))) :=
          Finset.sum_le_sum fun n _ ↦ (hneg_diff n).2
      _ = h * (g (t (-2)) - g (t (-2 * ((N : ℤ) + 1)))) := by rw [← Finset.mul_sum, htel]
      _ ≤ B := mul_le_mul_of_nonneg_left
          (by linarith [hg_le0 (t (-2)), gaussianPDFReal_nonneg 0 v (t (-2 * ((N : ℤ) + 1)))])
          (by positivity)
  have hmid_I : ν.real (I (-1)) ≤ B := by
    rw [hI_int]
    have hmono := _root_.intervalIntegral.integral_mono_on (ht_lt (2 * (-1 : ℤ))).le
      (hg_cont.intervalIntegrable (μ := volume) _ _) (intervalIntegrable_const (μ := volume))
      fun x _ ↦ hg_le0 x
    rw [_root_.intervalIntegral.integral_const, smul_eq_mul, ht_step] at hmono; exact hmono
  have hmid_J : ν.real (J (-1)) ≤ B := by
    rw [hJ_int]
    have hmono := _root_.intervalIntegral.integral_mono_on (ht_lt2 (-1 : ℤ)).le
      (hg_cont.intervalIntegrable (μ := volume) _ _) (intervalIntegrable_const (μ := volume))
      fun x _ ↦ hg_le0 x
    rw [_root_.intervalIntegral.integral_const, smul_eq_mul, ht_step2] at hmono; exact hmono
  have hdiff_eq : ν.real (⋃ k : ℤ, I k) - ν.real (⋃ k : ℤ, J k) =
      (∑' n : ℕ, (ν.real (I (n : ℤ)) - ν.real (J (n : ℤ)))) +
        (ν.real (I (-1)) - ν.real (J (-1))) -
        (∑' n : ℕ, (ν.real (J (-((n + 1 : ℕ) : ℤ) - 1)) -
          ν.real (I (-((n + 1 : ℕ) : ℤ) - 1)))) := by
    rw [hR_split, hJ_split, hsum_Ineg.tsum_eq_zero_add, hsum_Jneg.tsum_eq_zero_add,
      hsum_Ipos.tsum_sub hsum_Jpos,
      ((summable_nat_add_iff 1).mpr hsum_Jneg).tsum_sub ((summable_nat_add_iff 1).mpr hsum_Ineg)]
    simp only [Nat.cast_zero, neg_zero, zero_sub, Nat.cast_add, Nat.cast_one]; ring
  have hdiff_abs : |ν.real (⋃ k : ℤ, I k) - ν.real (⋃ k : ℤ, J k)| ≤ 2 * B := by
    rw [hdiff_eq, abs_le]
    have hm1 : 0 ≤ ν.real (I (-1)) := measureReal_nonneg
    have hm2 : 0 ≤ ν.real (J (-1)) := measureReal_nonneg
    constructor <;> linarith [hpos_sum_bound.1, hpos_sum_bound.2, hneg_sum_bound.1,
      hneg_sum_bound.2]
  rw [hR_set, show ν.real (⋃ k : ℤ, I k) - 1 / 2 =
      (ν.real (⋃ k : ℤ, I k) - ν.real (⋃ k : ℤ, J k)) / 2 by linarith [htot],
    abs_div (a := ν.real (⋃ k : ℤ, I k) - ν.real (⋃ k : ℤ, J k)) (b := (2 : ℝ)),
    abs_of_pos (two_pos : (0 : ℝ) < 2), div_le_iff₀ (two_pos : (0 : ℝ) < 2)]
  have hB_eq : B = 2 * L / (σ * τ * Real.sqrt (2 * Real.pi)) := by
    dsimp [B, h]; rw [hg0]
    field_simp [hσ.ne', hτ.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
  linarith [hdiff_abs, hB_eq]

/-- Quantitative large-time equipartition error bound: for all `0 < L`, `0 < σ`, `0 < τ`,
`|N_R(τ) / N - 1 / 2| ≤ 2 * L / (σ * τ * √(2π))`. -/
theorem abs_rightFractionIntegral_sub_half_le {L σ τ : ℝ} (hL : 0 < L) (hσ : 0 < σ) (hτ : 0 < τ) :
    |rightFractionIntegral L σ τ - 1 / 2| ≤ 2 * L / (σ * τ * Real.sqrt (2 * Real.pi)) := by
  rw [rightFractionIntegral_eq_integral_pos hL hσ.ne' hτ]
  set p : ℝ → ℝ := fun x₀ ↦ (gaussianReal 0 (Real.toNNReal (σ ^ 2))).real
    {v₀ : ℝ | boxBilliardPos L x₀ v₀ τ ∈ Ioc 0 L}
  have hint_p : IntervalIntegrable p volume (-L) 0 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : -L ≤ 0)).mpr
      (integrable_rightProb_fiber hL)
  have hsub : (L⁻¹ * ∫ x₀ in (-L)..0, p x₀) - 1 / 2 = L⁻¹ * ∫ x₀ in (-L)..0, (p x₀ - 1 / 2) := by
    have hc : (∫ _ in (-L)..0, (1 / 2 : ℝ)) = L / 2 := by
      simp only [_root_.intervalIntegral.integral_const, sub_neg_eq_add, zero_add, smul_eq_mul]
      ring
    calc (L⁻¹ * ∫ x₀ in (-L)..0, p x₀) - 1 / 2
        = L⁻¹ * ((∫ x₀ in (-L)..0, p x₀) - (∫ _ in (-L)..0, (1 / 2 : ℝ))) := by
          rw [hc]; field_simp [hL.ne']
      _ = L⁻¹ * ∫ x₀ in (-L)..0, (p x₀ - 1 / 2) := by
          rw [← _root_.intervalIntegral.integral_sub hint_p intervalIntegrable_const]
  rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr hL)]
  have hle_int : |∫ x₀ in (-L)..0, (p x₀ - 1 / 2)| ≤
      L * (2 * L / (σ * τ * Real.sqrt (2 * Real.pi))) := by
    rw [← Real.norm_eq_abs, _root_.intervalIntegral.integral_of_le (by linarith : -L ≤ 0),
      ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (setIntegral_mono_on (((integrable_rightProb_fiber hL).sub
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))).norm)
      (integrableOn_const (C := 2 * L / (σ * τ * Real.sqrt (2 * Real.pi)))
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
      measurableSet_Ioo fun x₀ hx₀ ↦ ?_).trans ?_
    · dsimp only [Pi.sub_apply]; rw [Real.norm_eq_abs]
      exact fiber_rightProb_sub_half_le hL hσ hτ hx₀
    · simp only [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
        sub_neg_eq_add, zero_add, ENNReal.toReal_ofReal hL.le, le_refl]
  calc L⁻¹ * |∫ x₀ in (-L)..0, (p x₀ - 1 / 2)|
      ≤ L⁻¹ * (L * (2 * L / (σ * τ * Real.sqrt (2 * Real.pi)))) :=
        mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr hL.le)
    _ = 2 * L / (σ * τ * Real.sqrt (2 * Real.pi)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]

/-- **Asymptotic equipartition (`τ → ∞`)**: `N_R(τ) / N → 1 / 2` as `τ → ∞`, differing from the
initial confinement fraction `N_R(0) / N = 0`. -/
theorem tendsto_rightFractionIntegral_atTop {L σ : ℝ} (hL : 0 < L) (hσ : 0 < σ) :
    Tendsto (fun τ : ℝ ↦ rightFractionIntegral L σ τ) atTop (𝓝 (1 / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set C : ℝ := 2 * L / (σ * Real.sqrt (2 * Real.pi))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun τ : ℝ ↦ C / τ) atTop (𝓝 0))
  filter_upwards [eventually_gt_atTop 0] with τ hτ
  rw [Real.norm_eq_abs, show C / τ = 2 * L / (σ * τ * Real.sqrt (2 * Real.pi)) by dsimp [C]; ring]
  exact abs_rightFractionIntegral_sub_half_le hL hσ hτ

/-! ### 2. Non-Existence of Mean Collision Time vs. Characteristic Timescale (Eq. 4.5) -/

/-- Characteristic relaxation timescale `t̂ = √(2π) L / σ` (Eq. 4.5
`\label{eq:average_collision_time}`). -/
def characteristicRelaxationTime (L σ : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi) * L / σ

/-- Defining formula for `characteristicRelaxationTime`. -/
theorem characteristicRelaxationTime_def (L σ : ℝ) :
    characteristicRelaxationTime L σ = Real.sqrt (2 * Real.pi) * L / σ := by rfl

private lemma not_integrableOn_inv_Ioo_zero_one :
    ¬ IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioo 0 1) := by
  intro hint
  set C : ℝ := ∫ x in Ioo (0 : ℝ) 1, x⁻¹
  have hC_nonneg : 0 ≤ C :=
    setIntegral_nonneg measurableSet_Ioo fun x hx ↦ inv_nonneg.mpr hx.1.le
  set ε : ℝ := Real.exp (-(C + 1))
  have hε_pos : 0 < ε := Real.exp_pos _
  have hε_lt_one : ε < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hint_eq : ∫ x in ε..1, x⁻¹ = C + 1 := by
    rw [_root_.integral_inv_of_pos hε_pos one_pos, one_div, Real.log_inv]
    dsimp [ε]; rw [Real.log_exp]; ring
  have hmono : ∫ x in ε..1, x⁻¹ ≤ C := by
    rw [_root_.intervalIntegral.integral_of_le hε_lt_one.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ inv_nonneg.mpr hx.1.le)
      (Eventually.of_forall fun x hx ↦ ⟨hε_pos.trans hx.1, hx.2⟩)
  linarith

/-- **Divergence of 1D mean inverse speed**: for any non-degenerate Gaussian velocity distribution
`N(0, σ²)` (`σ ≠ 0`), `|v|⁻¹` is not Lebesgue integrable, so `2 L ⟨1 / |v|⟩` does not exist. -/
theorem not_integrable_inv_abs_gaussianReal {σ : ℝ} (hσ : σ ≠ 0) :
    ¬ Integrable (fun v₀ : ℝ ↦ |v₀|⁻¹) (gaussianReal 0 (Real.toNNReal (σ ^ 2))) := by
  have hv : Real.toNNReal (σ ^ 2) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]; exact not_le.mpr (sq_pos_of_ne_zero hσ)
  rw [integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv]
  intro hint
  have hint_on : IntegrableOn (fun v₀ : ℝ ↦ gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) v₀ * |v₀|⁻¹)
      (Ioo 0 1) := hint.integrableOn
  set c : ℝ := gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) 1
  have hc : 0 < c := gaussianPDFReal_pos 0 (Real.toNNReal (σ ^ 2)) 1 hv
  have hinv_on : IntegrableOn (fun v₀ : ℝ ↦ c * v₀⁻¹) (Ioo 0 1) := by
    refine hint_on.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioo fun v₀ hv₀ ↦ ?_)
    have hle : c ≤ gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) v₀ :=
      antitoneOn_gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) hv₀.1.le zero_le_one hv₀.2.le
    rw [Real.norm_of_nonneg (mul_nonneg hc.le (inv_nonneg.mpr hv₀.1.le)), abs_of_pos hv₀.1]
    exact mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hv₀.1.le)
  have hinv : IntegrableOn (fun v₀ : ℝ ↦ v₀⁻¹) (Ioo 0 1) := by
    simpa only [IntegrableOn, inv_mul_cancel_left₀ hc.ne'] using hinv_on.const_mul c⁻¹
  exact not_integrableOn_inv_Ioo_zero_one hinv

/-- Signed inverse velocity `v₀⁻¹` is likewise non-integrable under `N(0, σ²)` (`σ ≠ 0`). -/
theorem not_integrable_inv_gaussianReal {σ : ℝ} (hσ : σ ≠ 0) :
    ¬ Integrable (fun v₀ : ℝ ↦ v₀⁻¹) (gaussianReal 0 (Real.toNNReal (σ ^ 2))) := fun hint ↦
  not_integrable_inv_abs_gaussianReal hσ
    (by simpa only [Real.norm_eq_abs, abs_inv] using hint.norm)

/-- The collision time `|2 * L / v₀|` is non-integrable under `N(0, σ²)` for `0 < L`, `σ ≠ 0`. -/
theorem not_integrable_collisionTime_gaussianReal {L σ : ℝ} (hL : 0 < L) (hσ : σ ≠ 0) :
    ¬ Integrable (fun v₀ : ℝ ↦ |2 * L / v₀|) (gaussianReal 0 (Real.toNNReal (σ ^ 2))) := by
  intro hint
  apply not_integrable_inv_abs_gaussianReal hσ
  have hrewrite : (fun v₀ : ℝ ↦ |v₀|⁻¹) = fun v₀ ↦ (2 * L)⁻¹ * |2 * L / v₀| := by
    ext v₀
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * L), div_eq_mul_inv, ← mul_assoc,
      inv_mul_cancel₀ (by positivity : (2 * L) ≠ 0), one_mul]
  rw [hrewrite]; exact hint.const_mul _

/-- **Equation (4.5)**: characteristic relaxation time
`t̂ = 2 L / ⟨|v|⟩ = √(2π) L / σ`, derived via `TauCeti.Probability.integral_abs_gaussianReal`. -/
theorem characteristicRelaxationTime_eq_two_mul_div_integral_abs {L σ : ℝ} (hσ : 0 < σ) :
    2 * L / (∫ v₀ : ℝ, |v₀| ∂gaussianReal 0 (Real.toNNReal (σ ^ 2))) =
      characteristicRelaxationTime L σ := by
  rw [TauCeti.Probability.integral_abs_gaussianReal, Real.coe_toNNReal _ (sq_nonneg σ),
    characteristicRelaxationTime_def]
  have hmean : Real.sqrt (2 * σ ^ 2 / Real.pi) = Real.sqrt 2 * σ / Real.sqrt Real.pi := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_sq hσ.le]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsqpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hmean, Real.sqrt_mul zero_le_two]
  calc 2 * L / (Real.sqrt 2 * σ / Real.sqrt Real.pi)
      = (Real.sqrt 2 * Real.sqrt 2) * L / (Real.sqrt 2 * σ / Real.sqrt Real.pi) := by rw [hsq2]
    _ = Real.sqrt 2 * Real.sqrt Real.pi * L / σ := by field_simp [hσ.ne', hsq2_ne, hsqpi_ne]

/-! ### 3. Barrier Potential, Work-Rate Derivative, and Half-Box Free Energy (Eqs. 4.6–4.7) -/

/-- Protocol function `λ(t) = t (τ - t)` controlling the repulsive wall barrier height
(Eq. 4.6). -/
def wallProtocol (τ t : ℝ) : ℝ :=
  t * (τ - t)

/-- Defining formula for `wallProtocol`. -/
@[simp, grind =]
theorem wallProtocol_apply (τ t : ℝ) : wallProtocol τ t = t * (τ - t) := by rfl

/-- Repulsive barrier potential `Φ(x; λ(t))` supported on `[a, b]`, with height
`1 / (t (τ - t)) - 4 / τ²` on `[a, b]` and `0` outside (Eq. 4.6). Parameterizing by `[a, b]`
simultaneously covers both the paper's literal `[1 / 2 - ε, 1 / 2 + ε]` and the box-centered
`[-ε, ε]`. -/
def barrierPotential (a b τ t x : ℝ) : ℝ :=
  if x ∈ Icc a b then 1 / wallProtocol τ t - 4 / τ ^ 2 else 0

/-- Defining formula for `barrierPotential`. -/
theorem barrierPotential_def (a b τ t x : ℝ) :
    barrierPotential a b τ t x =
      if x ∈ Icc a b then 1 / wallProtocol τ t - 4 / τ ^ 2 else 0 := by rfl

/-- Simplification of `barrierPotential` inside `[a, b]`. -/
@[simp]
theorem barrierPotential_of_mem {a b τ t x : ℝ} (hx : x ∈ Icc a b) :
    barrierPotential a b τ t x = 1 / wallProtocol τ t - 4 / τ ^ 2 := by
  rw [barrierPotential_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Simplification of `barrierPotential` outside `[a, b]`. -/
@[simp]
theorem barrierPotential_of_notMem {a b τ t x : ℝ} (hx : x ∉ Icc a b) :
    barrierPotential a b τ t x = 0 := by
  rw [barrierPotential_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx]

/-- Infinitesimal work-rate coefficient `∂_t Φ(x; λ(t)) = (2 t - τ) / (t² (τ - t)²)` on
`[a, b]` and `0` outside (Eq. 4.7). -/
def barrierWorkRate (a b τ t x : ℝ) : ℝ :=
  if x ∈ Icc a b then (2 * t - τ) / (t ^ 2 * (τ - t) ^ 2) else 0

/-- Defining formula for `barrierWorkRate`. -/
theorem barrierWorkRate_def (a b τ t x : ℝ) :
    barrierWorkRate a b τ t x =
      if x ∈ Icc a b then (2 * t - τ) / (t ^ 2 * (τ - t) ^ 2) else 0 := by rfl

/-- Simplification of `barrierWorkRate` inside `[a, b]`. -/
@[simp]
theorem barrierWorkRate_of_mem {a b τ t x : ℝ} (hx : x ∈ Icc a b) :
    barrierWorkRate a b τ t x = (2 * t - τ) / (t ^ 2 * (τ - t) ^ 2) := by
  rw [barrierWorkRate_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Simplification of `barrierWorkRate` outside `[a, b]`. -/
@[simp]
theorem barrierWorkRate_of_notMem {a b τ t x : ℝ} (hx : x ∉ Icc a b) :
    barrierWorkRate a b τ t x = 0 := by
  rw [barrierWorkRate_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx]

/-- At the midpoint `t = τ / 2` (`τ ≠ 0`), the barrier potential vanishes identically. -/
theorem barrierPotential_half_dur (a b : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (x : ℝ) :
    barrierPotential a b τ (τ / 2) x = 0 := by
  by_cases hx : x ∈ Icc a b
  · rw [barrierPotential_of_mem hx, wallProtocol_apply]; field_simp [hτ]; ring
  · exact barrierPotential_of_notMem hx

/-- On `(0, τ)`, the barrier potential is nonnegative everywhere. -/
theorem barrierPotential_nonneg (a b : ℝ) {τ t : ℝ} (ht : t ∈ Ioo 0 τ) (x : ℝ) :
    0 ≤ barrierPotential a b τ t x := by
  by_cases hx : x ∈ Icc a b
  · rw [barrierPotential_of_mem hx, wallProtocol_apply, sub_nonneg,
      div_le_div_iff₀ (sq_pos_of_pos (ht.1.trans ht.2)) (mul_pos ht.1 (sub_pos.mpr ht.2))]
    nlinarith [sq_nonneg (2 * t - τ)]
  · rw [barrierPotential_of_notMem hx]

/-- Inside `[a, b]`, the barrier potential is strictly positive for `t ∈ (0, τ)` away from
`t = τ / 2`. -/
theorem barrierPotential_pos {a b τ t x : ℝ} (ht : t ∈ Ioo 0 τ) (hne : t ≠ τ / 2)
    (hx : x ∈ Icc a b) : 0 < barrierPotential a b τ t x := by
  have hsq : 0 < (2 * t - τ) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr fun h ↦ hne (by linarith))
  rw [barrierPotential_of_mem hx, wallProtocol_apply, sub_pos,
    div_lt_div_iff₀ (sq_pos_of_pos (ht.1.trans ht.2)) (mul_pos ht.1 (sub_pos.mpr ht.2))]
  nlinarith

/-- Divergence of the barrier potential at `t → 0⁺` inside `[a, b]` (Eq. 4.6). -/
theorem tendsto_barrierPotential_nhdsGT_zero {a b τ x : ℝ} (hτ : 0 < τ) (hx : x ∈ Icc a b) :
    Tendsto (fun t : ℝ ↦ barrierPotential a b τ t x) (𝓝[>] 0) atTop := by
  have hrew : (fun t : ℝ ↦ barrierPotential a b τ t x) =
      fun t ↦ (t * (τ - t))⁻¹ - 4 / τ ^ 2 := by
    ext t; rw [barrierPotential_of_mem hx, wallProtocol_apply, one_div]
  rw [hrew]
  refine (Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)).atTop_add
    tendsto_const_nhds
  · have hlim : Tendsto (fun t : ℝ ↦ t * (τ - t)) (𝓝[>] 0) (𝓝 (0 * (τ - 0))) :=
      ((continuous_id.mul (continuous_const.sub continuous_id)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    rwa [zero_mul] at hlim
  · filter_upwards [Ioo_mem_nhdsGT hτ] with t ht; exact mul_pos ht.1 (sub_pos.mpr ht.2)

/-- Divergence of the barrier potential at `t → τ⁻` inside `[a, b]` (Eq. 4.6). -/
theorem tendsto_barrierPotential_nhdsLT_dur {a b τ x : ℝ} (hτ : 0 < τ) (hx : x ∈ Icc a b) :
    Tendsto (fun t : ℝ ↦ barrierPotential a b τ t x) (𝓝[<] τ) atTop := by
  have hrew : (fun t : ℝ ↦ barrierPotential a b τ t x) =
      fun t ↦ (t * (τ - t))⁻¹ - 4 / τ ^ 2 := by
    ext t; rw [barrierPotential_of_mem hx, wallProtocol_apply, one_div]
  rw [hrew]
  refine (Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)).atTop_add
    tendsto_const_nhds
  · have hlim : Tendsto (fun t : ℝ ↦ t * (τ - t)) (𝓝[<] τ) (𝓝 (τ * (τ - τ))) :=
      ((continuous_id.mul (continuous_const.sub continuous_id)).tendsto τ).mono_left
        nhdsWithin_le_nhds
    rwa [sub_self, mul_zero] at hlim
  · filter_upwards [Ioo_mem_nhdsLT hτ] with t ht; exact mul_pos ht.1 (sub_pos.mpr ht.2)

/-- **Equation (4.7)**: exact time derivative `∂_t Φ(x; λ(t)) = barrierWorkRate a b τ t x` for
`t ∈ (0, τ)`. -/
theorem hasDerivAt_barrierPotential (a b : ℝ) {τ t : ℝ} (ht : t ∈ Ioo 0 τ) (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ barrierPotential a b τ s x) (barrierWorkRate a b τ t x) t := by
  by_cases hx : x ∈ Icc a b
  · have hfun : (fun s : ℝ ↦ barrierPotential a b τ s x) =
        fun s ↦ (s * (τ - s))⁻¹ - 4 / τ ^ 2 := by
      ext s; rw [barrierPotential_of_mem hx, wallProtocol_apply, one_div]
    rw [hfun, barrierWorkRate_of_mem hx]
    have hmul : HasDerivAt (fun s : ℝ ↦ s * (τ - s)) (1 * (τ - t) + t * (-1)) t :=
      (hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub τ)
    have hinv := (hmul.inv (mul_pos ht.1 (sub_pos.mpr ht.2)).ne').sub
      (hasDerivAt_const t (4 / τ ^ 2))
    refine hinv.congr_deriv ?_
    field_simp [ht.1.ne', (sub_pos.mpr ht.2).ne']; ring
  · have hfun : (fun s : ℝ ↦ barrierPotential a b τ s x) = fun _ ↦ 0 := by
      ext s; exact barrierPotential_of_notMem hx
    rw [hfun, barrierWorkRate_of_notMem hx]; exact hasDerivAt_const t 0

/-- Derivative of `barrierPotential` inside `[a, b]` matching Equation (4.7) explicitly. -/
theorem hasDerivAt_barrierPotential_mem {a b τ t x : ℝ} (ht : t ∈ Ioo 0 τ) (hx : x ∈ Icc a b) :
    HasDerivAt (fun s : ℝ ↦ barrierPotential a b τ s x)
      ((2 * t - τ) / (t ^ 2 * (τ - t) ^ 2)) t := by
  simpa only [barrierWorkRate_of_mem hx] using hasDerivAt_barrierPotential a b ht x

/-- Literal support `[1 / 2 - ε, 1 / 2 + ε]` instantiation of Equation (4.7). -/
theorem hasDerivAt_barrierPotential_literal (ε : ℝ) {τ t x : ℝ} (ht : t ∈ Ioo 0 τ)
    (hx : x ∈ Icc (1 / 2 - ε) (1 / 2 + ε)) :
    HasDerivAt (fun s : ℝ ↦ barrierPotential (1 / 2 - ε) (1 / 2 + ε) τ s x)
      ((2 * t - τ) / (t ^ 2 * (τ - t) ^ 2)) t :=
  hasDerivAt_barrierPotential_mem ht hx

/-- Box-centered support `[-ε, ε]` instantiation of Equation (4.7) matching the centered box
`[-L, L]` (Figure 1). -/
theorem hasDerivAt_barrierPotential_centered (ε : ℝ) {τ t x : ℝ} (ht : t ∈ Ioo 0 τ)
    (hx : x ∈ Icc (-ε) ε) :
    HasDerivAt (fun s : ℝ ↦ barrierPotential (-ε) ε τ s x)
      ((2 * t - τ) / (t ^ 2 * (τ - t) ^ 2)) t :=
  hasDerivAt_barrierPotential_mem ht hx

/-- Work increment over a dwell interval `[t₁, t₂] ⊆ (0, τ)` during which a particle at fixed
position `x` experiences the barrier work rate. -/
theorem integral_barrierWorkRate_eq_sub {a b τ t₁ t₂ x : ℝ} (ht₁ : t₁ ∈ Ioo 0 τ)
    (ht₂ : t₂ ∈ Ioo 0 τ) (hle : t₁ ≤ t₂) :
    ∫ t in t₁..t₂, barrierWorkRate a b τ t x =
      barrierPotential a b τ t₂ x - barrierPotential a b τ t₁ x := by
  have hderiv : ∀ t ∈ Set.uIcc t₁ t₂,
      HasDerivAt (fun s ↦ barrierPotential a b τ s x) (barrierWorkRate a b τ t x) t := fun t ht ↦ by
    rw [uIcc_of_le hle] at ht
    exact hasDerivAt_barrierPotential a b ⟨ht₁.1.trans_le ht.1, ht.2.trans_lt ht₂.2⟩ x
  have hcont : ContinuousOn (fun t ↦ barrierWorkRate a b τ t x) (Set.uIcc t₁ t₂) := by
    by_cases hx : x ∈ Icc a b
    · have hfun : (fun t ↦ barrierWorkRate a b τ t x) =
          fun t ↦ (2 * t - τ) / (t ^ 2 * (τ - t) ^ 2) := by ext t; exact barrierWorkRate_of_mem hx
      rw [hfun]
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ ?_
      rw [uIcc_of_le hle] at ht
      exact mul_ne_zero (pow_ne_zero 2 (ht₁.1.trans_le ht.1).ne')
        (pow_ne_zero 2 (sub_pos.mpr (ht.2.trans_lt ht₂.2)).ne')
    · have hfun : (fun t ↦ barrierWorkRate a b τ t x) = fun _ ↦ 0 := by
        ext t; exact barrierWorkRate_of_notMem hx
      rw [hfun]; exact continuousOn_const
  exact _root_.intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

/-- Spatial partition function of an ideal gas particle confined to the left half `(-L, 0)` equals
`L`. -/
theorem halfBox_canonicalPartition_eq {L : ℝ} (hL : 0 < L) (β : ℝ) :
    canonicalPartition (volume.restrict (Ioo (-L) 0)) β (fun _ ↦ 0) = L := by
  rw [canonicalPartition_def]
  simp only [mul_zero, Real.exp_zero, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
    Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith : 0 ≤ 0 - -L)]
  ring

/-- Spatial partition function of an ideal gas particle in the full box `(-L, L)` equals
`2 * L`. -/
theorem fullBox_canonicalPartition_eq {L : ℝ} (hL : 0 < L) (β : ℝ) :
    canonicalPartition (volume.restrict (Ioo (-L) L)) β (fun _ ↦ 0) = 2 * L := by
  rw [canonicalPartition_def]
  simp only [mul_zero, Real.exp_zero, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
    Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith : 0 ≤ L - -L)]
  ring

/-- Equilibrium free-energy difference between the half-box ensemble on `(-L, 0)` and the
full-box ensemble on `(-L, L)`: `ΔF = -β⁻¹ log (Z_full / Z_half) = -β⁻¹ log 2 ≠ 0` (`β ≠ 0`). -/
theorem idealGas_freeEnergyDiff_eq {L : ℝ} (hL : 0 < L) (β : ℝ) :
    -(β⁻¹ * Real.log
      (canonicalPartition (volume.restrict (Ioo (-L) L)) β (fun _ ↦ 0) /
        canonicalPartition (volume.restrict (Ioo (-L) 0)) β (fun _ ↦ 0))) =
      -(β⁻¹ * Real.log 2) := by
  rw [fullBox_canonicalPartition_eq hL, halfBox_canonicalPartition_eq hL]
  congr 2; field_simp [hL.ne']

end Papers.arxiv_2305_14922

end
