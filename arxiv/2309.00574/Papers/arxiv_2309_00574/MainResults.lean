module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, A. E. Shishkov, "On blow-up
   conditions for nonlinear higher order evolution inequalities", arXiv:2309.00574,
   https://arxiv.org/abs/2309.00574, DOI: https://doi.org/10.1007/s00028-024-01027-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00574.EnergySequence
public import Papers.arxiv_2309_00574.InitialTraceModels

import Papers.arxiv_2309_00574.AnnularEstimates
import Papers.arxiv_2309_00574.LayerEstimates

/-!
# Main Triviality Theorems for Higher-Order Evolution Inequalities

Low-dimension, supercritical Dini-type, and subcritical fast-diffusion triviality theorems for
global weak solutions of nonlinear higher-order evolution inequalities, together with concentric
open-ball initial-trace generalizations under standard Lean axioms for A. A. Kon'kov and
A. E. Shishkov, *On blow-up conditions for nonlinear higher order evolution inequalities*
(`sn-konkov-shishkov.tex`, `arXiv:2309.00574`).

## Main declarations
- **Low-dimension triviality ($n \le m (1 - 1 / k)$)**:
  `globalWeakSolution_trivial_low_dim_of_eventually_ballIntegral_nonneg`,
  `globalWeakSolution_trivial_low_dim_of_monotone_ballIntegral`,
  `globalWeakSolution_trivial_low_dim`.
- **Supercritical-dimension Dini-type triviality ($n > m (1 - 1 / k)$, $p > 1 - m / n$)**:
  `globalWeakSolution_trivial_supercritical_of_eventually_ballIntegral_nonneg`,
  `globalWeakSolution_trivial_supercritical_of_monotone_ballIntegral`,
  `globalWeakSolution_trivial_supercritical`.
- **Subcritical fast-diffusion triviality ($n > m (1 - 1 / k)$, $0 < p \le 1 - m / n$)**:
  `globalWeakSolution_trivial_subcritical_of_eventually_ballIntegral_nonneg`,
  `globalWeakSolution_trivial_subcritical_of_monotone_ballIntegral`,
  `globalWeakSolution_trivial_subcritical`.

## Source correspondence (`sn-konkov-shishkov.tex`)
- Section 2 (`\label{main}`, lines 472–549) & Section 4 (`\label{proof}`, lines 2684–4004):
  `\label{T2.0}`,
  `\label{T2.2.1}`.
- Section 4, Remark 3 (`\label{R3.1}`, lines 4012–4035): `*_of_monotone_ballIntegral`,
  `*_of_eventually_ballIntegral_nonneg`.

## Formalization Notes
None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2309_00574

/-! ### 0. Internal Annular-Average Decay Helpers from Kiguradze Tail Bounds -/

section InternalHelpers

private lemma setIntegral_abs_rpow_pos_of_volume_ne_zero {n : ℕ} {q κ R : ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hint : IntegrableOn (fun z ↦ |u z| ^ q) (scaledCylinder n R κ) volume)
    (hvol : 0 < volume {z ∈ scaledCylinder n R κ | u z ≠ 0}) :
    0 < ∫ z in scaledCylinder n R κ, |u z| ^ q := by
  let Q := scaledCylinder n R κ
  have hnn : 0 ≤ ∫ z in Q, |u z| ^ q :=
    setIntegral_nonneg (measurableSet_scaledCylinder n R κ)
      fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q
  refine lt_of_le_of_ne hnn fun heq ↦ hvol.ne' ?_
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun z ↦ Real.rpow_nonneg (abs_nonneg (u z)) q) hint).mp heq.symm
  have hu0 : ∀ᵐ z ∂(volume.restrict Q), u z = 0 := by
    filter_upwards [hae] with z hz
    by_contra hne
    exact (Real.rpow_pos_of_pos (abs_pos.mpr hne) q).ne' hz
  rw [ae_iff, Measure.restrict_apply' (measurableSet_scaledCylinder n R κ)] at hu0
  exact measure_mono_null (fun _ hz ↦ Set.mem_inter hz.2 hz.1) hu0

private lemma tendsto_annular_rpow_zero_of_not_trivial {n k m : ℕ} {A p κ : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp1 : 1 ≤ p) (hκ : 0 < κ)
    (ha : IsAdmissibleOperator n m A p a)
    (huInit : ∀ i : Fin k, MemLocLpSpace n 1 (uInit i))
    (hball : HasEventuallyNonnegBallIntegral n (uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩))
    (hf : IsAdmissibleNonlinearity p f) (ht : HasFiniteUpperTimeIntegral k f)
    (hsp : HasFiniteUpperSpaceIntegral m p f) (hu : IsGlobalWeakSolution n k m p a uInit f u)
    (hnt : ¬ IsTrivialOnHalfSpace n u) :
    Tendsto (fun R : ℝ ↦
      (1 / (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal) *
        ∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z| ^ p)
      Filter.atTop (𝓝 0) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  rcases isGlobalWeakSolution_iff.mp hu with ⟨_, hup, huf, _⟩
  obtain ⟨R₀, hR₀_pos, hR₀⟩ :=
    exists_pos_volume_and_cylinderEnergy_of_not_isTrivialOnHalfSpace hκ hf huf hnt
  obtain ⟨R_b, _, hRb⟩ := HasEventuallyNonnegBallIntegral.exists_pos_forall_ge.mp hball
  obtain ⟨C_k, σ_k, hCk_pos, hσk_pos, htail⟩ :=
    kiguradzeTail_slow_ge_linear_of_ballIntegral_nonneg hn hk hm hA hp1 hκ
  let g : ℝ → ℝ := fun R ↦
    (((σ_k / R ^ ((n : ℝ) + κ)) * ∫ z in scaledCylinder n R κ, |u z| ^ p) ^ (1 / p))
  have hg_pos : ∀ᶠ R in Filter.atTop, 0 < g R := by
    filter_upwards [Filter.Ici_mem_atTop R₀] with R hR
    have hR_pos : 0 < R := hR₀_pos.trans_le hR
    have hint_pos := setIntegral_abs_rpow_pos_of_volume_ne_zero
      (hup.integrableOn_abs_rpow_scaledCylinder hp_pos R κ) (hR₀ R hR).1
    exact Real.rpow_pos_of_pos
      (mul_pos (div_pos hσk_pos (Real.rpow_pos_of_pos hR_pos _)) hint_pos) _
  have hg_tail : Tendsto (fun R ↦ kiguradzeTail k m p κ f (g R)) Filter.atTop Filter.atTop := by
    refine tendsto_atTop_mono' Filter.atTop ?_ (Tendsto.const_mul_atTop hCk_pos tendsto_id)
    filter_upwards [Filter.Ici_mem_atTop (max R₀ R_b)] with R hR
    have hRR₀ : R₀ ≤ R := (le_max_left R₀ R_b).trans hR
    have hRRb : R_b ≤ R := (le_max_right R₀ R_b).trans hR
    refine htail ha huInit hf ht hsp hu (hR₀_pos.trans_le hRR₀) (hR₀ R hRR₀).1 fun ρ hρ ↦ ?_
    simpa only [ballIntegral_apply] using hRb ρ (hRRb.trans hρ.1.le)
  have hg_zero : Tendsto g Filter.atTop (𝓝 0) :=
    tendsto_zero_of_kiguradzeTail_tendsto_atTop hκ hf ht hsp hg_pos hg_tail
  have hgp_zero : Tendsto (fun R ↦ (g R) ^ p) Filter.atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hp_pos.ne'] using hg_zero.rpow_const (Or.inr hp_pos.le)
  have hfull_zero : Tendsto
      (fun R : ℝ ↦ (1 / R ^ ((n : ℝ) + κ)) * ∫ z in scaledCylinder n R κ, |u z| ^ p)
      Filter.atTop (𝓝 0) := by
    have hmul : Tendsto (fun R ↦ (1 / σ_k) * (g R) ^ p) Filter.atTop (𝓝 0) := by
      simpa only [mul_zero] using hgp_zero.const_mul (1 / σ_k)
    refine hmul.congr' ?_
    filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with R (hR : 0 < R)
    have hbase_nn : 0 ≤ (σ_k / R ^ ((n : ℝ) + κ)) * ∫ z in scaledCylinder n R κ, |u z| ^ p :=
      mul_nonneg (div_nonneg hσk_pos.le (Real.rpow_nonneg hR.le _))
        (setIntegral_nonneg (measurableSet_scaledCylinder n R κ)
          fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    dsimp [g]
    rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    field_simp [hσk_pos.ne']
  obtain ⟨C_a, hCa_pos, hCa⟩ := annular_average_rpow_le_full_cylinder n hκ hp_pos
  have hrhs_zero : Tendsto
      (fun R : ℝ ↦ C_a * ((1 / R ^ ((n : ℝ) + κ)) * ∫ z in scaledCylinder n R κ, |u z| ^ p))
      Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using hfull_zero.const_mul C_a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_zero ?_ ?_
  · exact Filter.Eventually.of_forall fun R ↦ mul_nonneg (one_div_nonneg.mpr ENNReal.toReal_nonneg)
      (setIntegral_nonneg ((measurableSet_scaledCylinder n R κ).diff
        (measurableSet_scaledCylinder n (R / 2) κ)) fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
  · filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with R hR
    exact hCa hup hR

private lemma tendsto_annular_abs_zero_of_not_trivial {n k m : ℕ} {A p κ : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp0 : 0 < p) (hp1 : p < 1)
    (hκ : 0 < κ) (ha : IsAdmissibleOperator n m A p a)
    (huInit : ∀ i : Fin k, MemLocLpSpace n 1 (uInit i))
    (hball : HasEventuallyNonnegBallIntegral n (uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩))
    (hf : IsAdmissibleNonlinearity p f) (ht : HasFiniteUpperTimeIntegral k f)
    (hsp : HasFiniteUpperSpaceIntegral m p f) (hu : IsGlobalWeakSolution n k m p a uInit f u)
    (hnt : ¬ IsTrivialOnHalfSpace n u) :
    Tendsto (fun R : ℝ ↦
      (1 / (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal) *
        ∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z|)
      Filter.atTop (𝓝 0) := by
  rcases isGlobalWeakSolution_iff.mp hu with ⟨hu1, _, huf, _⟩
  obtain ⟨R₀, hR₀_pos, hR₀⟩ :=
    exists_pos_volume_and_cylinderEnergy_of_not_isTrivialOnHalfSpace hκ hf huf hnt
  obtain ⟨R_b, _, hRb⟩ := HasEventuallyNonnegBallIntegral.exists_pos_forall_ge.mp hball
  obtain ⟨C_k, σ_k, hCk_pos, hσk_pos, htail⟩ :=
    kiguradzeTail_fast_ge_linear_of_ballIntegral_nonneg hn hk hm hA hp0 hp1 hκ
  let g : ℝ → ℝ := fun R ↦ (σ_k / R ^ ((n : ℝ) + κ)) * ∫ z in scaledCylinder n R κ, |u z|
  have hg_pos : ∀ᶠ R in Filter.atTop, 0 < g R := by
    filter_upwards [Filter.Ici_mem_atTop R₀] with R hR
    have hR_pos : 0 < R := hR₀_pos.trans_le hR
    have h1_int : IntegrableOn (fun z ↦ |u z| ^ (1 : ℝ)) (scaledCylinder n R κ) volume := by
      simpa only [IntegrableOn, Real.rpow_one] using (hu1.integrableOn_scaledCylinder R κ).abs
    have hint_pos : 0 < ∫ z in scaledCylinder n R κ, |u z| := by
      simpa only [Real.rpow_one] using
        setIntegral_abs_rpow_pos_of_volume_ne_zero h1_int (hR₀ R hR).1
    exact mul_pos (div_pos hσk_pos (Real.rpow_pos_of_pos hR_pos _)) hint_pos
  have hg_tail : Tendsto (fun R ↦ kiguradzeTail k m p κ f (g R)) Filter.atTop Filter.atTop := by
    refine tendsto_atTop_mono' Filter.atTop ?_ (Tendsto.const_mul_atTop hCk_pos tendsto_id)
    filter_upwards [Filter.Ici_mem_atTop (max R₀ R_b)] with R hR
    have hRR₀ : R₀ ≤ R := (le_max_left R₀ R_b).trans hR
    have hRRb : R_b ≤ R := (le_max_right R₀ R_b).trans hR
    refine htail ha huInit hf ht hsp hu (hR₀_pos.trans_le hRR₀) (hR₀ R hRR₀).1 fun ρ hρ ↦ ?_
    simpa only [ballIntegral_apply] using hRb ρ (hRRb.trans hρ.1.le)
  have hg_zero : Tendsto g Filter.atTop (𝓝 0) :=
    tendsto_zero_of_kiguradzeTail_tendsto_atTop hκ hf ht hsp hg_pos hg_tail
  have hfull_zero : Tendsto
      (fun R : ℝ ↦ (1 / R ^ ((n : ℝ) + κ)) * ∫ z in scaledCylinder n R κ, |u z|)
      Filter.atTop (𝓝 0) := by
    have hmul : Tendsto (fun R ↦ (1 / σ_k) * g R) Filter.atTop (𝓝 0) := by
      simpa only [mul_zero] using hg_zero.const_mul (1 / σ_k)
    refine hmul.congr (fun R ↦ ?_)
    dsimp [g]
    field_simp [hσk_pos.ne']
  obtain ⟨C_a, _, hCa⟩ := annular_average_abs_le_full_cylinder n hκ
  have hrhs_zero : Tendsto
      (fun R : ℝ ↦ C_a * ((1 / R ^ ((n : ℝ) + κ)) * ∫ z in scaledCylinder n R κ, |u z|))
      Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using hfull_zero.const_mul C_a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_zero ?_ ?_
  · exact Filter.Eventually.of_forall fun R ↦ mul_nonneg (one_div_nonneg.mpr ENNReal.toReal_nonneg)
      (setIntegral_nonneg ((measurableSet_scaledCylinder n R κ).diff
        (measurableSet_scaledCylinder n (R / 2) κ)) fun _ _ ↦ abs_nonneg _)
  · filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with R hR
    exact hCa hu1 hR

private lemma tendsto_dyadic_succ_atTop {r₀ : ℝ} (hr₀ : 0 < r₀) :
    Tendsto (fun i : ℕ ↦ (2 : ℝ) ^ (i + 1) * r₀) Filter.atTop Filter.atTop :=
  Tendsto.atTop_mul_const hr₀
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1))

end InternalHelpers

/-! ### 1. Low-Dimension Triviality ($n \le m (1 - 1 / k)$) -/

section LowDimension

/-- In low spatial dimensions $n \le m (1 - 1 / k)$, if the upper temporal and spatial
Kiguradze–Kvinikadze integrals converge and the highest-order initial trace $u_{k-1}$ has
eventually nonnegative concentric open-ball integrals, then every global weak solution of the
higher-order evolution inequality is a.e. zero on $\mathbb{R}_+^{n+1}$. -/
theorem globalWeakSolution_trivial_low_dim_of_eventually_ballIntegral_nonneg
    {n k m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p)
    (hdim : (n : ℝ) ≤ (m : ℝ) * (1 - 1 / (k : ℝ)))
    (ha : IsAdmissibleOperator n m A p a)
    (huInit : ∀ i : Fin k, MemLocLpSpace n 1 (uInit i))
    (hball : HasEventuallyNonnegBallIntegral n (uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩))
    (hf : IsAdmissibleNonlinearity p f)
    (ht : HasFiniteUpperTimeIntegral k f)
    (hsp : HasFiniteUpperSpaceIntegral m p f)
    (hu : IsGlobalWeakSolution n k m p a uInit f u) :
    IsTrivialOnHalfSpace n u := by
  by_contra hnt
  let κ : ℝ := (m : ℝ) / k
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hκ : 0 < κ := div_pos hm_pos hk_pos
  have hkκ : (k : ℝ) * κ - m = 0 := by
    dsimp [κ]; rw [mul_div_cancel₀ _ hk_pos.ne', sub_self]
  have hmkκ : (m : ℝ) - k * κ = 0 := by
    dsimp [κ]; rw [mul_div_cancel₀ _ hk_pos.ne', sub_self]
  have hexp_slow : (n : ℝ) + κ - m ≤ 0 := by
    dsimp [κ]
    have h1 : (m : ℝ) * (1 - 1 / (k : ℝ)) = (m : ℝ) - (m : ℝ) / k := by ring
    linarith
  have hexp_fast : (n : ℝ) - ((k : ℝ) - 1) * κ ≤ 0 := by
    dsimp [κ]
    have h1 : ((k : ℝ) - 1) * ((m : ℝ) / k) = (m : ℝ) * (1 - 1 / (k : ℝ)) := by
      field_simp [hk_pos.ne']
    linarith
  rcases isGlobalWeakSolution_iff.mp hu with ⟨_, _, huf, _⟩
  obtain ⟨R₀, hR₀_pos, hR₀⟩ :=
    exists_pos_volume_and_cylinderEnergy_of_not_isTrivialOnHalfSpace hκ hf huf hnt
  obtain ⟨R_b, _, hRb⟩ := HasEventuallyNonnegBallIntegral.exists_pos_forall_ge.mp hball
  have hER₀_pos : 0 < cylinderEnergy n κ f u R₀ := (hR₀ R₀ le_rfl).2
  let M : ℝ := max (max (2 * R₀) (2 * R_b)) 1
  rcases le_or_gt 1 p with hp1 | hp1
  · have hAp_zero := tendsto_annular_rpow_zero_of_not_trivial hn hk hm hA hp1 hκ ha huInit
      hball hf ht hsp hu hnt
    have h1p_pos : 0 < 1 / p := one_div_pos.mpr hp
    have hrpow_zero :=
      (by simpa only [Real.zero_rpow h1p_pos.ne'] using hAp_zero.rpow_const (Or.inr h1p_pos.le))
    have hsum_zero := by simpa only [add_zero] using hrpow_zero.add hAp_zero
    obtain ⟨C, hC_pos, hC⟩ :=
      cylinderEnergy_half_le_annular_slow_of_ballIntegral_nonneg hn hk hm hA hp1 hκ
    have hle_ev : ∀ᶠ R in Filter.atTop, C * cylinderEnergy n κ f u R₀ ≤
        ((1 / (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal) *
          ∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z| ^ p) ^ (1 / p) +
        (1 / (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal) *
          ∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z| ^ p := by
      filter_upwards [Filter.Ici_mem_atTop M] with R hR
      have hR1 : 1 ≤ R := (le_max_right _ 1).trans hR
      have hR_pos : 0 < R := zero_lt_one.trans_le hR1
      have hR2_R₀ : R₀ ≤ R / 2 := by
        have : 2 * R₀ ≤ R := ((le_max_left _ _).trans (le_max_left _ 1)).trans hR
        linarith
      have hR2_Rb : R_b ≤ R / 2 := by
        have : 2 * R_b ≤ R := ((le_max_right _ _).trans (le_max_left _ 1)).trans hR
        linarith
      have hball_R : ∀ ρ ∈ Set.Ioo (R / 2) R,
          0 ≤ ∫ x in Metric.ball 0 ρ, uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x := fun ρ hρ ↦ by
        simpa only [ballIntegral_apply] using hRb ρ (hR2_Rb.trans hρ.1.le)
      have hstep := hC ha huInit hf hu hR_pos hball_R
      rw [hkκ, Real.rpow_zero, div_one, one_mul] at hstep
      have hRpow_le : R ^ ((n : ℝ) + κ - m) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hR1 hexp_slow
      have hC_le : C ≤ C / R ^ ((n : ℝ) + κ - m) :=
        le_div_self hC_pos.le (Real.rpow_pos_of_pos hR_pos _) hRpow_le
      have hE_le : cylinderEnergy n κ f u R₀ ≤ cylinderEnergy n κ f u (R / 2) :=
        cylinderEnergy_mono hf huf hR₀_pos hR2_R₀ hκ
      exact (mul_le_mul hC_le hE_le hER₀_pos.le
        (div_nonneg hC_pos.le (Real.rpow_nonneg hR_pos.le _))).trans hstep
    exact (mul_pos hC_pos hER₀_pos).not_ge (ge_of_tendsto hsum_zero hle_ev)
  · have hA1_zero := tendsto_annular_abs_zero_of_not_trivial hn hk hm hA hp hp1 hκ ha huInit
      hball hf ht hsp hu hnt
    have hrpow_zero :=
      (by simpa only [Real.zero_rpow hp.ne'] using hA1_zero.rpow_const (Or.inr hp.le))
    have hsum_zero := by simpa only [add_zero] using hA1_zero.add hrpow_zero
    obtain ⟨C, hC_pos, hC⟩ :=
      cylinderEnergy_half_le_annular_fast_of_ballIntegral_nonneg hn hk hm hA hp hp1 hκ
    have hle_ev : ∀ᶠ R in Filter.atTop, C * cylinderEnergy n κ f u R₀ ≤
        (1 / (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal) *
          (∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z|) +
        ((1 / (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal) *
          ∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z|) ^ p := by
      filter_upwards [Filter.Ici_mem_atTop M] with R hR
      have hR1 : 1 ≤ R := (le_max_right _ 1).trans hR
      have hR_pos : 0 < R := zero_lt_one.trans_le hR1
      have hR2_R₀ : R₀ ≤ R / 2 := by
        have : 2 * R₀ ≤ R := ((le_max_left _ _).trans (le_max_left _ 1)).trans hR
        linarith
      have hR2_Rb : R_b ≤ R / 2 := by
        have : 2 * R_b ≤ R := ((le_max_right _ _).trans (le_max_left _ 1)).trans hR
        linarith
      have hball_R : ∀ ρ ∈ Set.Ioo (R / 2) R,
          0 ≤ ∫ x in Metric.ball 0 ρ, uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x := fun ρ hρ ↦ by
        simpa only [ballIntegral_apply] using hRb ρ (hR2_Rb.trans hρ.1.le)
      have hstep := hC ha huInit hf hu hR_pos hball_R
      rw [hmkκ, Real.rpow_zero, div_one, one_mul] at hstep
      have hRpow_le : R ^ ((n : ℝ) - ((k : ℝ) - 1) * κ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hR1 hexp_fast
      have hC_le : C ≤ C / R ^ ((n : ℝ) - ((k : ℝ) - 1) * κ) :=
        le_div_self hC_pos.le (Real.rpow_pos_of_pos hR_pos _) hRpow_le
      have hE_le : cylinderEnergy n κ f u R₀ ≤ cylinderEnergy n κ f u (R / 2) :=
        cylinderEnergy_mono hf huf hR₀_pos hR2_R₀ hκ
      exact (mul_le_mul hC_le hE_le hER₀_pos.le
        (div_nonneg hC_pos.le (Real.rpow_nonneg hR_pos.le _))).trans hstep
    exact (mul_pos hC_pos hER₀_pos).not_ge (ge_of_tendsto hsum_zero hle_ev)

/-- In low spatial dimensions $n \le m (1 - 1 / k)$, if the upper temporal and spatial
Kiguradze–Kvinikadze integrals converge and the concentric open-ball integral
$r \mapsto \int_{B_r(0)} u_{k-1}(x) \, dx$ is nondecreasing and nonnegative in a neighborhood of
infinity, then every global weak solution of the higher-order evolution inequality is a.e. zero on
$\mathbb{R}_+^{n+1}$. -/
theorem globalWeakSolution_trivial_low_dim_of_monotone_ballIntegral
    {n k m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p)
    (hdim : (n : ℝ) ≤ (m : ℝ) * (1 - 1 / (k : ℝ)))
    (ha : IsAdmissibleOperator n m A p a)
    (huInit : ∀ i : Fin k, MemLocLpSpace n 1 (uInit i))
    (hball : HasEventuallyMonotoneNonnegBallIntegral n (uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩))
    (hf : IsAdmissibleNonlinearity p f)
    (ht : HasFiniteUpperTimeIntegral k f)
    (hsp : HasFiniteUpperSpaceIntegral m p f)
    (hu : IsGlobalWeakSolution n k m p a uInit f u) :
    IsTrivialOnHalfSpace n u :=
  globalWeakSolution_trivial_low_dim_of_eventually_ballIntegral_nonneg hn hk hm hA hp hdim ha
    huInit hball.hasEventuallyNonnegBallIntegral hf ht hsp hu

/-- In low spatial dimensions $n \le m (1 - 1 / k)$, if the upper temporal and spatial
Kiguradze–Kvinikadze integrals converge and the highest-order initial trace $u_{k-1}$ is a.e.
nonnegative on $\mathbb{R}^n$, then every global weak solution of the higher-order evolution
inequality is a.e. zero on $\mathbb{R}_+^{n+1}$. -/
theorem globalWeakSolution_trivial_low_dim
    {n k m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p)
    (hdim : (n : ℝ) ≤ (m : ℝ) * (1 - 1 / (k : ℝ)))
    (ha : IsAdmissibleOperator n m A p a)
    (huInit : ∀ i : Fin k, MemLocLpSpace n 1 (uInit i))
    (huInit_nn : ∀ᵐ x ∂volume, 0 ≤ uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x)
    (hf : IsAdmissibleNonlinearity p f)
    (ht : HasFiniteUpperTimeIntegral k f)
    (hsp : HasFiniteUpperSpaceIntegral m p f)
    (hu : IsGlobalWeakSolution n k m p a uInit f u) :
    IsTrivialOnHalfSpace n u :=
  globalWeakSolution_trivial_low_dim_of_monotone_ballIntegral hn hk hm hA hp hdim ha huInit
    (hasEventuallyMonotoneNonnegBallIntegral_of_ae_nonneg
      (huInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) huInit_nn) hf ht hsp hu

end LowDimension

/-! ### 2. Supercritical-Dimension Triviality ($n > m (1 - 1 / k)$, $p > 1 - m / n$) -/

section SupercriticalDimension

/-- In supercritical spatial dimensions $n > m (1 - 1 / k)$ with $p > \max(0, 1 - m / n)$, if the
upper temporal and spatial Kiguradze–Kvinikadze integrals converge, the lower Dini-type integral
$\int_0^1 f(r) r^{-(1 + \gamma)} \, dr$ diverges at the critical exponent
$\gamma = \frac{n p + m / k}{n - (1 - 1 / k) m}$, and $u_{k-1}$ has eventually nonnegative
concentric open-ball integrals, then every global weak solution of the higher-order evolution
inequality is a.e. zero on $\mathbb{R}_+^{n+1}$. -/
theorem globalWeakSolution_trivial_supercritical_of_eventually_ballIntegral_nonneg
    {n k m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p)
    (hdim : (m : ℝ) * (1 - 1 / (k : ℝ)) < n)
    (hp_gt : 1 - (m : ℝ) / n < p)
    (ha : IsAdmissibleOperator n m A p a)
    (huInit : ∀ i : Fin k, MemLocLpSpace n 1 (uInit i))
    (hball : HasEventuallyNonnegBallIntegral n (uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩))
    (hf : IsAdmissibleNonlinearity p f)
    (ht : HasFiniteUpperTimeIntegral k f)
    (hsp : HasFiniteUpperSpaceIntegral m p f)
    (hlow : HasInfiniteLowerIntegral (criticalExponent n k m p) f)
    (hu : IsGlobalWeakSolution n k m p a uInit f u) :
    IsTrivialOnHalfSpace n u := by
  by_contra hnt
  let κ : ℝ := scalingExponent n k m p 1
  let γ : ℝ := criticalExponent n k m p
  have hnum : 0 < (n : ℝ) * p + ((m : ℝ) - n) * 1 := by
    linarith [num_pos_of_gt_sub_div hn hp_gt]
  have hκ : 0 < κ := scalingExponent_pos hk hp zero_lt_one hnum
  let lam : ℝ := (n : ℝ) - ((k : ℝ) - 1) * κ
  have hlam_pos : 0 < lam := scaling_time_exponent_pos hk hp zero_lt_one hdim
  have hbal1 : (n : ℝ) + κ = γ * lam := by
    have h1 := scaling_balance_first hk hp zero_lt_one hdim
    simpa only [generalizedCriticalExponent_one, div_one] using h1
  have hconn : (n : ℝ) + κ - m = p * lam := by
    have h1 := scaling_space_time_connection (n := n) (m := m) hk hp zero_lt_one
    rw [div_one] at h1
    exact (div_eq_iff hp.ne').mp h1 |>.trans (mul_comm lam p)
  rcases isGlobalWeakSolution_iff.mp hu with ⟨_, _, huf, _⟩
  obtain ⟨R₀, hR₀_pos, hR₀⟩ :=
    exists_pos_volume_and_cylinderEnergy_of_not_isTrivialOnHalfSpace hκ hf huf hnt
  obtain ⟨R_b, _, hRb⟩ := HasEventuallyNonnegBallIntegral.exists_pos_forall_ge.mp hball
  let r₀ : ℝ := max R₀ R_b
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le hR₀_pos (le_max_left R₀ R_b)
  let r : ℕ → ℝ := fun i ↦ (2 : ℝ) ^ i * r₀
  let E : ℕ → ℝ := fun i ↦ cylinderEnergy n κ f u (r i)
  have hr_pos : ∀ i : ℕ, 0 < r i := fun i ↦ mul_pos (pow_pos two_pos i) hr₀_pos
  have hr_succ : ∀ i : ℕ, r (i + 1) = 2 * r i := fun i ↦ by dsimp [r]; rw [pow_succ']; ring
  have hr_half : ∀ i : ℕ, r (i + 1) / 2 = r i := fun i ↦ by rw [hr_succ i]; ring
  have hr_ge_r₀ : ∀ i : ℕ, r₀ ≤ r i := fun i ↦
    le_mul_of_one_le_left hr₀_pos.le (one_le_pow₀ one_lt_two.le)
  have hE0_pos : 0 < E 0 := by
    dsimp [E, r]; rw [pow_zero, one_mul]; exact (hR₀ r₀ (le_max_left R₀ R_b)).2
  have hE_mono : ∀ i : ℕ, E i ≤ E (i + 1) := fun i ↦
    cylinderEnergy_mono hf huf (hr_pos i) (by rw [hr_succ i]; linarith [hr_pos i]) hκ
  have hE_ge_E0 : ∀ i : ℕ, E 0 ≤ E i := fun i ↦
    monotone_nat_of_le_succ hE_mono (Nat.zero_le i)
  have hE_pos : ∀ i : ℕ, 0 < E i := fun i ↦ hE0_pos.trans_le (hE_ge_E0 i)
  have hball_step : ∀ i : ℕ, ∀ ρ ∈ Set.Ioo (r (i + 1) / 2) (r (i + 1)),
      0 ≤ ∫ x in Metric.ball 0 ρ, uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x := fun i ρ hρ ↦ by
    have hRb_le : R_b ≤ r (i + 1) / 2 := by
      rw [hr_half i]; exact (le_max_right R₀ R_b).trans (hr_ge_r₀ i)
    simpa only [ballIntegral_apply] using hRb ρ (hRb_le.trans hρ.1.le)
  have hr_atTop : Tendsto (fun i : ℕ ↦ r (i + 1)) Filter.atTop Filter.atTop :=
    tendsto_dyadic_succ_atTop hr₀_pos
  have hE_half : ∀ i : ℕ, cylinderEnergy n κ f u (r (i + 1) / 2) = E i := fun i ↦ by
    dsimp [E]; rw [hr_half i]
  rcases le_or_gt 1 p with hp1 | hp1
  · obtain ⟨C, σ, hC_pos, hσ_pos, hstep_dich⟩ :=
      annular_energy_step_slow_of_ballIntegral_nonneg hn hk hm hA hp1 hκ
    let C' : ℝ := C * (2 : ℝ) ^ (γ * lam)
    have hC'_pos : 0 < C' := mul_pos hC_pos (Real.rpow_pos_of_pos two_pos _)
    let σ₁ : ℝ := σ * (E 0) ^ (1 - 1 / p) / (2 : ℝ) ^ lam
    let σ₂ : ℝ := σ ^ (1 / p) / (2 : ℝ) ^ lam
    have hσ₁_pos : 0 < σ₁ := div_pos (mul_pos hσ_pos (Real.rpow_pos_of_pos hE0_pos _))
      (Real.rpow_pos_of_pos two_pos _)
    have hσ₂_pos : 0 < σ₂ := div_pos (Real.rpow_pos_of_pos hσ_pos _)
      (Real.rpow_pos_of_pos two_pos _)
    let σ' : ℝ := min σ₁ σ₂
    have hσ'_pos : 0 < σ' := lt_min hσ₁_pos hσ₂_pos
    let x : ℕ → ℝ := fun i ↦ (E i) ^ (1 / p) / (r i) ^ lam
    let Ap : ℝ → ℝ := fun R ↦
      (1 / (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal) *
        ∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z| ^ p
    have hx_pos : ∀ i : ℕ, 0 < x i := fun i ↦
      div_pos (Real.rpow_pos_of_pos (hE_pos i) _) (Real.rpow_pos_of_pos (hr_pos i) _)
    have hcomb : ∀ i : ℕ,
        σ' * x i ≤ (Ap (r (i + 1))) ^ (1 / p) ∧
          C' * (r i) ^ (γ * lam) * f (σ' * x i) ≤ E (i + 1) - E i := by
      intro i
      have hd := hstep_dich ha huInit hf hu (hr_pos (i + 1)) (hball_step i)
      rw [hE_half i] at hd
      have hr1_nk : (r (i + 1)) ^ ((n : ℝ) + κ) = (2 : ℝ) ^ (γ * lam) * (r i) ^ (γ * lam) := by
        rw [hbal1, hr_succ i, Real.mul_rpow two_pos.le (hr_pos i).le]
      have hC_ri : C * (r (i + 1)) ^ ((n : ℝ) + κ) = C' * (r i) ^ (γ * lam) := by
        rw [hr1_nk]; dsimp [C']; ring
      rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hexp_nn : 0 ≤ 1 - 1 / p := sub_nonneg.mpr (div_le_one_of_le₀ hp1 hp.le)
        have hE_split : (E 0) ^ (1 - 1 / p) * (E i) ^ (1 / p) ≤ E i := by
          calc
            (E 0) ^ (1 - 1 / p) * (E i) ^ (1 / p)
                ≤ (E i) ^ (1 - 1 / p) * (E i) ^ (1 / p) :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hE0_pos.le (hE_ge_E0 i) hexp_nn)
                (Real.rpow_nonneg (hE_pos i).le _)
            _ = E i := by
              rw [← Real.rpow_add (hE_pos i), sub_add_cancel, Real.rpow_one]
        have hr1_lam : (r (i + 1)) ^ lam = (2 : ℝ) ^ lam * (r i) ^ lam := by
          rw [hr_succ i, Real.mul_rpow two_pos.le (hr_pos i).le]
        have harg_le : σ' * x i ≤ (σ * E i) / (r (i + 1)) ^ lam := by
          have hσ'_le : σ' * x i ≤ σ₁ * x i :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (hx_pos i).le
          refine hσ'_le.trans ?_
          dsimp [σ₁, x]
          rw [hr1_lam, div_mul_div_comm]
          exact div_le_div_of_nonneg_right (mul_assoc σ _ _ ▸
            mul_le_mul_of_nonneg_left hE_split hσ_pos.le)
            (mul_pos (Real.rpow_pos_of_pos two_pos lam) (Real.rpow_pos_of_pos (hr_pos i) lam)).le
        have h1' : (σ * E i) / (r (i + 1)) ^ lam ≤ (Ap (r (i + 1))) ^ (1 / p) := by
          rwa [← div_mul_eq_mul_div]
        have hf_le := hf.monotoneOn (mul_nonneg hσ'_pos.le (hx_pos i).le)
          (div_nonneg (mul_nonneg hσ_pos.le (hE_pos i).le)
            (Real.rpow_nonneg (hr_pos (i + 1)).le _)) harg_le
        refine ⟨harg_le.trans h1', ?_⟩
        rw [hC_ri] at h2
        exact (mul_le_mul_of_nonneg_left hf_le
          (mul_nonneg hC'_pos.le (Real.rpow_nonneg (hr_pos i).le _))).trans h2
      · have harg_eq : ((σ * E i) / (r (i + 1)) ^ ((n : ℝ) + κ - m)) ^ (1 / p) = σ₂ * x i := by
          rw [hconn, hr_succ i, Real.div_rpow (mul_nonneg hσ_pos.le (hE_pos i).le)
            (Real.rpow_nonneg (mul_pos two_pos (hr_pos i)).le _),
            Real.mul_rpow hσ_pos.le (hE_pos i).le,
            ← Real.rpow_mul (mul_pos two_pos (hr_pos i)).le,
            show p * lam * (1 / p) = lam by field_simp [hp.ne'],
            Real.mul_rpow two_pos.le (hr_pos i).le, div_mul_div_comm]
        have hAp_nn : 0 ≤ Ap (r (i + 1)) := mul_nonneg (one_div_nonneg.mpr ENNReal.toReal_nonneg)
          (setIntegral_nonneg ((measurableSet_scaledCylinder n (r (i + 1)) κ).diff
            (measurableSet_scaledCylinder n (r (i + 1) / 2) κ))
              fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
        have h1' : (σ * E i) / (r (i + 1)) ^ ((n : ℝ) + κ - m) ≤ Ap (r (i + 1)) := by
          rwa [← div_mul_eq_mul_div]
        have hrpow_le : σ₂ * x i ≤ (Ap (r (i + 1))) ^ (1 / p) := by
          rw [← harg_eq]
          exact Real.rpow_le_rpow (div_nonneg (mul_nonneg hσ_pos.le (hE_pos i).le)
            (Real.rpow_nonneg (hr_pos (i + 1)).le _)) h1' (one_div_pos.mpr hp).le
        have hσ'_le : σ' * x i ≤ σ₂ * x i :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (hx_pos i).le
        have hf_le := hf.monotoneOn (mul_nonneg hσ'_pos.le (hx_pos i).le)
          (mul_nonneg hσ₂_pos.le (hx_pos i).le) hσ'_le
        refine ⟨hσ'_le.trans hrpow_le, ?_⟩
        rw [hC_ri, harg_eq] at h2
        exact (mul_le_mul_of_nonneg_left hf_le
          (mul_nonneg hC'_pos.le (Real.rpow_nonneg (hr_pos i).le _))).trans h2
    have hAp_zero : Tendsto (fun i : ℕ ↦ Ap (r (i + 1))) Filter.atTop (𝓝 0) :=
      (tendsto_annular_rpow_zero_of_not_trivial hn hk hm hA hp1 hκ ha huInit
        hball hf ht hsp hu hnt).comp hr_atTop
    have h1p_pos : 0 < 1 / p := one_div_pos.mpr hp
    have hAp_rpow_zero : Tendsto (fun i : ℕ ↦ (Ap (r (i + 1))) ^ (1 / p)) Filter.atTop (𝓝 0) := by
      simpa only [Real.zero_rpow h1p_pos.ne'] using hAp_zero.rpow_const (Or.inr h1p_pos.le)
    have hx_tend : Tendsto x Filter.atTop (𝓝 0) := by
      have hub : Tendsto (fun i : ℕ ↦ (1 / σ') * (Ap (r (i + 1))) ^ (1 / p))
          Filter.atTop (𝓝 0) := by
        simpa only [mul_zero] using hAp_rpow_zero.const_mul (1 / σ')
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub
        (fun i ↦ (hx_pos i).le) fun i ↦ ?_
      have hle := mul_le_mul_of_nonneg_left (hcomb i).1 (one_div_nonneg.mpr hσ'_pos.le)
      rwa [← mul_assoc, one_div_mul_cancel hσ'_pos.ne', one_mul] at hle
    exact not_hasInfiniteLowerIntegral_of_dyadic_energy_step hp
      (p_lt_criticalExponent hk hm hp hdim) hr₀_pos hC'_pos hσ'_pos hf hE0_pos hE_mono hx_tend
      (fun j ↦ (hcomb j).2) hlow
  · obtain ⟨C, σ, hC_pos, hσ_pos, hstep_dich⟩ :=
      annular_energy_step_fast_of_ballIntegral_nonneg hn hk hm hA hp hp1 hκ
    let C' : ℝ := C * (2 : ℝ) ^ (γ * lam)
    have hC'_pos : 0 < C' := mul_pos hC_pos (Real.rpow_pos_of_pos two_pos _)
    let σ₁ : ℝ := σ / (2 : ℝ) ^ lam
    let σ₂ : ℝ := σ ^ (1 / p) * (E 0) ^ (1 / p - 1) / (2 : ℝ) ^ lam
    have hσ₁_pos : 0 < σ₁ := div_pos hσ_pos (Real.rpow_pos_of_pos two_pos _)
    have hσ₂_pos : 0 < σ₂ := div_pos
      (mul_pos (Real.rpow_pos_of_pos hσ_pos _) (Real.rpow_pos_of_pos hE0_pos _))
      (Real.rpow_pos_of_pos two_pos _)
    let σ' : ℝ := min σ₁ σ₂
    have hσ'_pos : 0 < σ' := lt_min hσ₁_pos hσ₂_pos
    let x : ℕ → ℝ := fun i ↦ (E i) ^ (1 / (1 : ℝ)) / (r i) ^ lam
    let A₁ : ℝ → ℝ := fun R ↦
      (1 / (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal) *
        ∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z|
    have hx_eq : ∀ i : ℕ, x i = E i / (r i) ^ lam := fun i ↦ by
      dsimp [x]; rw [div_one, Real.rpow_one]
    have hx_pos : ∀ i : ℕ, 0 < x i := fun i ↦ by
      rw [hx_eq i]; exact div_pos (hE_pos i) (Real.rpow_pos_of_pos (hr_pos i) _)
    have hcomb : ∀ i : ℕ,
        σ' * x i ≤ A₁ (r (i + 1)) ∧
          C' * (r i) ^ (γ * lam) * f (σ' * x i) ≤ E (i + 1) - E i := by
      intro i
      have hd := hstep_dich ha huInit hf hu (hr_pos (i + 1)) (hball_step i)
      rw [hE_half i] at hd
      have hr1_nk : (r (i + 1)) ^ ((n : ℝ) + κ) = (2 : ℝ) ^ (γ * lam) * (r i) ^ (γ * lam) := by
        rw [hbal1, hr_succ i, Real.mul_rpow two_pos.le (hr_pos i).le]
      have hC_ri : C * (r (i + 1)) ^ ((n : ℝ) + κ) = C' * (r i) ^ (γ * lam) := by
        rw [hr1_nk]; dsimp [C']; ring
      rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have harg_eq : (σ * E i) / (r (i + 1)) ^ lam = σ₁ * x i := by
          rw [hx_eq i, hr_succ i, Real.mul_rpow two_pos.le (hr_pos i).le]
          dsimp [σ₁]; rw [div_mul_div_comm]
        have h1' : σ₁ * x i ≤ A₁ (r (i + 1)) := by
          rw [← harg_eq, ← div_mul_eq_mul_div]; exact h1
        have hσ'_le : σ' * x i ≤ σ₁ * x i :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (hx_pos i).le
        have hf_le := hf.monotoneOn (mul_nonneg hσ'_pos.le (hx_pos i).le)
          (mul_nonneg hσ₁_pos.le (hx_pos i).le) hσ'_le
        refine ⟨hσ'_le.trans h1', ?_⟩
        rw [hC_ri, harg_eq] at h2
        exact (mul_le_mul_of_nonneg_left hf_le
          (mul_nonneg hC'_pos.le (Real.rpow_nonneg (hr_pos i).le _))).trans h2
      · have hexp_pos : 0 < 1 / p - 1 := sub_pos.mpr ((one_lt_div hp).mpr hp1)
        have hE_split : (E 0) ^ (1 / p - 1) * E i ≤ (E i) ^ (1 / p) := by
          calc
            (E 0) ^ (1 / p - 1) * E i
                ≤ (E i) ^ (1 / p - 1) * (E i) ^ (1 : ℝ) := by
              rw [Real.rpow_one]
              exact mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow hE0_pos.le (hE_ge_E0 i) hexp_pos.le) (hE_pos i).le
            _ = (E i) ^ (1 / p) := by rw [← Real.rpow_add (hE_pos i), sub_add_cancel]
        have harg_eq : ((σ * E i) / (r (i + 1)) ^ ((n : ℝ) + κ - m)) ^ (1 / p) =
            (σ ^ (1 / p) * (E i) ^ (1 / p)) / ((2 : ℝ) ^ lam * (r i) ^ lam) := by
          rw [hconn, hr_succ i, Real.div_rpow (mul_nonneg hσ_pos.le (hE_pos i).le)
            (Real.rpow_nonneg (mul_pos two_pos (hr_pos i)).le _),
            Real.mul_rpow hσ_pos.le (hE_pos i).le,
            ← Real.rpow_mul (mul_pos two_pos (hr_pos i)).le,
            show p * lam * (1 / p) = lam by field_simp [hp.ne'],
            Real.mul_rpow two_pos.le (hr_pos i).le]
        have hσ2_le : σ₂ * x i ≤ ((σ * E i) / (r (i + 1)) ^ ((n : ℝ) + κ - m)) ^ (1 / p) := by
          rw [harg_eq, hx_eq i]
          dsimp [σ₂]
          rw [div_mul_div_comm]
          exact div_le_div_of_nonneg_right (mul_assoc (σ ^ (1 / p)) _ _ ▸
            mul_le_mul_of_nonneg_left hE_split (Real.rpow_nonneg hσ_pos.le _))
            (mul_pos (Real.rpow_pos_of_pos two_pos lam) (Real.rpow_pos_of_pos (hr_pos i) lam)).le
        have hA1_nn : 0 ≤ A₁ (r (i + 1)) := mul_nonneg (one_div_nonneg.mpr ENNReal.toReal_nonneg)
          (setIntegral_nonneg ((measurableSet_scaledCylinder n (r (i + 1)) κ).diff
            (measurableSet_scaledCylinder n (r (i + 1) / 2) κ)) fun _ _ ↦ abs_nonneg _)
        have h1' : (σ * E i) / (r (i + 1)) ^ ((n : ℝ) + κ - m) ≤ (A₁ (r (i + 1))) ^ p := by
          rwa [← div_mul_eq_mul_div]
        have hrpow_le :
            ((σ * E i) / (r (i + 1)) ^ ((n : ℝ) + κ - m)) ^ (1 / p) ≤ A₁ (r (i + 1)) := by
          calc
            ((σ * E i) / (r (i + 1)) ^ ((n : ℝ) + κ - m)) ^ (1 / p)
                ≤ ((A₁ (r (i + 1))) ^ p) ^ (1 / p) :=
              Real.rpow_le_rpow (div_nonneg (mul_nonneg hσ_pos.le (hE_pos i).le)
                (Real.rpow_nonneg (hr_pos (i + 1)).le _)) h1' (one_div_pos.mpr hp).le
            _ = A₁ (r (i + 1)) := by
              rw [← Real.rpow_mul hA1_nn, mul_one_div_cancel hp.ne', Real.rpow_one]
        have hσ'_le : σ' * x i ≤ ((σ * E i) / (r (i + 1)) ^ ((n : ℝ) + κ - m)) ^ (1 / p) :=
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (hx_pos i).le).trans hσ2_le
        have hf_le := hf.monotoneOn (mul_nonneg hσ'_pos.le (hx_pos i).le)
          (Real.rpow_nonneg (div_nonneg (mul_nonneg hσ_pos.le (hE_pos i).le)
            (Real.rpow_nonneg (hr_pos (i + 1)).le _)) _) hσ'_le
        refine ⟨hσ'_le.trans hrpow_le, ?_⟩
        rw [hC_ri] at h2
        exact (mul_le_mul_of_nonneg_left hf_le
          (mul_nonneg hC'_pos.le (Real.rpow_nonneg (hr_pos i).le _))).trans h2
    have hA1_zero : Tendsto (fun i : ℕ ↦ A₁ (r (i + 1))) Filter.atTop (𝓝 0) :=
      (tendsto_annular_abs_zero_of_not_trivial hn hk hm hA hp hp1 hκ ha huInit
        hball hf ht hsp hu hnt).comp hr_atTop
    have hx_tend : Tendsto x Filter.atTop (𝓝 0) := by
      have hub : Tendsto (fun i : ℕ ↦ (1 / σ') * A₁ (r (i + 1))) Filter.atTop (𝓝 0) := by
        simpa only [mul_zero] using hA1_zero.const_mul (1 / σ')
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub
        (fun i ↦ (hx_pos i).le) fun i ↦ ?_
      have hle := mul_le_mul_of_nonneg_left (hcomb i).1 (one_div_nonneg.mpr hσ'_pos.le)
      rwa [← mul_assoc, one_div_mul_cancel hσ'_pos.ne', one_mul] at hle
    exact not_hasInfiniteLowerIntegral_of_dyadic_energy_step zero_lt_one
      (one_lt_criticalExponent hk hdim (num_pos_of_gt_sub_div hn hp_gt)) hr₀_pos hC'_pos hσ'_pos
      hf hE0_pos hE_mono hx_tend (fun j ↦ (hcomb j).2) hlow

/-- In supercritical spatial dimensions $n > m (1 - 1 / k)$ with $p > \max(0, 1 - m / n)$, if the
upper temporal and spatial Kiguradze–Kvinikadze integrals converge, the lower Dini-type integral
$\int_0^1 f(r) r^{-(1 + \gamma)} \, dr$ diverges at the critical exponent
$\gamma = \frac{n p + m / k}{n - (1 - 1 / k) m}$, and $r \mapsto \int_{B_r(0)} u_{k-1}(x) \, dx$
is nondecreasing and nonnegative near infinity, then every global weak solution of the
higher-order evolution inequality is a.e. zero on $\mathbb{R}_+^{n+1}$. -/
theorem globalWeakSolution_trivial_supercritical_of_monotone_ballIntegral
    {n k m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p)
    (hdim : (m : ℝ) * (1 - 1 / (k : ℝ)) < n)
    (hp_gt : 1 - (m : ℝ) / n < p)
    (ha : IsAdmissibleOperator n m A p a)
    (huInit : ∀ i : Fin k, MemLocLpSpace n 1 (uInit i))
    (hball : HasEventuallyMonotoneNonnegBallIntegral n (uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩))
    (hf : IsAdmissibleNonlinearity p f)
    (ht : HasFiniteUpperTimeIntegral k f)
    (hsp : HasFiniteUpperSpaceIntegral m p f)
    (hlow : HasInfiniteLowerIntegral (criticalExponent n k m p) f)
    (hu : IsGlobalWeakSolution n k m p a uInit f u) :
    IsTrivialOnHalfSpace n u :=
  globalWeakSolution_trivial_supercritical_of_eventually_ballIntegral_nonneg hn hk hm hA hp hdim
    hp_gt ha huInit hball.hasEventuallyNonnegBallIntegral hf ht hsp hlow hu

/-- In supercritical spatial dimensions $n > m (1 - 1 / k)$ with $p > \max(0, 1 - m / n)$, if the
upper temporal and spatial Kiguradze–Kvinikadze integrals converge, the lower Dini-type integral
$\int_0^1 f(r) r^{-(1 + \gamma)} \, dr$ diverges at the critical exponent
$\gamma = \frac{n p + m / k}{n - (1 - 1 / k) m}$, and the highest-order initial trace $u_{k-1}$ is
a.e. nonnegative on $\mathbb{R}^n$, then every global weak solution of the higher-order evolution
inequality is a.e. zero on $\mathbb{R}_+^{n+1}$. -/
theorem globalWeakSolution_trivial_supercritical
    {n k m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p)
    (hdim : (m : ℝ) * (1 - 1 / (k : ℝ)) < n)
    (hp_gt : 1 - (m : ℝ) / n < p)
    (ha : IsAdmissibleOperator n m A p a)
    (huInit : ∀ i : Fin k, MemLocLpSpace n 1 (uInit i))
    (huInit_nn : ∀ᵐ x ∂volume, 0 ≤ uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x)
    (hf : IsAdmissibleNonlinearity p f)
    (ht : HasFiniteUpperTimeIntegral k f)
    (hsp : HasFiniteUpperSpaceIntegral m p f)
    (hlow : HasInfiniteLowerIntegral (criticalExponent n k m p) f)
    (hu : IsGlobalWeakSolution n k m p a uInit f u) :
    IsTrivialOnHalfSpace n u :=
  globalWeakSolution_trivial_supercritical_of_monotone_ballIntegral hn hk hm hA hp hdim hp_gt ha
    huInit (hasEventuallyMonotoneNonnegBallIntegral_of_ae_nonneg
      (huInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) huInit_nn) hf ht hsp hlow hu

end SupercriticalDimension

/-! ### 3. Subcritical Fast-Diffusion Triviality ($n > m (1 - 1 / k)$, $0 < p \le 1 - m / n$) -/

section SubcriticalFastDiffusion

/-- In the subcritical fast-diffusion regime $n > m (1 - 1 / k)$ and $0 < p \le 1 - m / n$, if the
upper temporal and spatial Kiguradze–Kvinikadze integrals converge,
$\lim_{r \to 0^+} f(r) / r^\mu = +\infty$ for some $\mu < p / (1 - m / n)$, and $u_{k-1}$ has
eventually nonnegative concentric open-ball integrals, then every global weak solution of the
higher-order evolution inequality is a.e. zero on $\mathbb{R}_+^{n+1}$. -/
theorem globalWeakSolution_trivial_subcritical_of_eventually_ballIntegral_nonneg
    {n k m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p)
    (hdim : (m : ℝ) * (1 - 1 / (k : ℝ)) < n)
    (hp_le : p ≤ 1 - (m : ℝ) / n)
    (ha : IsAdmissibleOperator n m A p a)
    (huInit : ∀ i : Fin k, MemLocLpSpace n 1 (uInit i))
    (hball : HasEventuallyNonnegBallIntegral n (uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩))
    (hf : IsAdmissibleNonlinearity p f)
    (ht : HasFiniteUpperTimeIntegral k f)
    (hsp : HasFiniteUpperSpaceIntegral m p f)
    (hlim : HasSubcriticalLowerLimit n m p f)
    (hu : IsGlobalWeakSolution n k m p a uInit f u) :
    IsTrivialOnHalfSpace n u := by
  by_contra hnt
  obtain ⟨μ, hμ, htend_μ⟩ := hasSubcriticalLowerLimit_iff.mp hlim
  have hp1 : p < 1 := hp_le.trans_lt
    (sub_lt_self 1 (div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)))
  obtain ⟨q, hpq, _, hq1, hnum, hμγ⟩ :=
    exists_subcritical_scaling_param hn hk hm hdim hp hp_le hμ
  have hq0 : 0 < q := hp.trans_le hpq
  let κ : ℝ := scalingExponent n k m p q
  let γ : ℝ := generalizedCriticalExponent n k m p q
  have hκ : 0 < κ := scalingExponent_pos hk hp hq0 hnum
  have hqγ : q < γ := lt_generalizedCriticalExponent hk hdim hnum
  have hlow : HasInfiniteLowerIntegral γ f :=
    hasInfiniteLowerIntegral_of_tendsto_div_rpow_atTop hμγ htend_μ
  let tau : ℝ := (n : ℝ) - ((k : ℝ) - 1) * κ
  have htau_pos : 0 < tau := scaling_time_exponent_pos hk hp hq0 hdim
  let lam : ℝ := tau / q
  have hbal1 : (n : ℝ) + κ = γ * lam := by
    have h1 := scaling_balance_first hk hp hq0 hdim
    dsimp [γ, lam, tau] at h1 ⊢
    linarith [show (γ / q) * tau = γ * (tau / q) by ring]
  have hconn : (n : ℝ) + κ - m = p * lam := by
    have h1 := scaling_space_time_connection (n := n) (m := m) hk hp hq0
    exact (div_eq_iff hp.ne').mp h1 |>.trans (mul_comm lam p)
  rcases isGlobalWeakSolution_iff.mp hu with ⟨_, _, huf, _⟩
  obtain ⟨R₀, hR₀_pos, hR₀⟩ :=
    exists_pos_volume_and_cylinderEnergy_of_not_isTrivialOnHalfSpace hκ hf huf hnt
  obtain ⟨R_b, _, hRb⟩ := HasEventuallyNonnegBallIntegral.exists_pos_forall_ge.mp hball
  obtain ⟨C, σ, hC_pos, hσ_pos, hstep_dich⟩ :=
    annular_energy_step_fast_of_ballIntegral_nonneg hn hk hm hA hp hp1 hκ
  let A₁ : ℝ → ℝ := fun R ↦
    (1 / (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal) *
      ∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z|
  have hA1_atTop := tendsto_annular_abs_zero_of_not_trivial hn hk hm hA hp hp1 hκ ha huInit
    hball hf ht hsp hu hnt
  let r_init : ℝ := max R₀ R_b
  have hr_init_pos : 0 < r_init := lt_of_lt_of_le hR₀_pos (le_max_left R₀ R_b)
  let r' : ℕ → ℝ := fun i ↦ (2 : ℝ) ^ i * r_init
  let E' : ℕ → ℝ := fun i ↦ cylinderEnergy n κ f u (r' i)
  let X' : ℕ → ℝ := fun i ↦ E' i / (r' i) ^ tau
  have hr'_pos : ∀ i : ℕ, 0 < r' i := fun i ↦ mul_pos (pow_pos two_pos i) hr_init_pos
  have hr'_succ : ∀ i : ℕ, r' (i + 1) = 2 * r' i := fun i ↦ by dsimp [r']; rw [pow_succ']; ring
  have hr'_half : ∀ i : ℕ, r' (i + 1) / 2 = r' i := fun i ↦ by rw [hr'_succ i]; ring
  have hr'_ge : ∀ i : ℕ, r_init ≤ r' i := fun i ↦
    le_mul_of_one_le_left hr_init_pos.le (one_le_pow₀ one_lt_two.le)
  have hE'0_pos : 0 < E' 0 := by
    dsimp [E', r']; rw [pow_zero, one_mul]; exact (hR₀ r_init (le_max_left R₀ R_b)).2
  have hE'_mono : ∀ i : ℕ, E' i ≤ E' (i + 1) := fun i ↦
    cylinderEnergy_mono hf huf (hr'_pos i) (by rw [hr'_succ i]; linarith [hr'_pos i]) hκ
  have hE'_ge_0 : ∀ i : ℕ, E' 0 ≤ E' i := fun i ↦
    monotone_nat_of_le_succ hE'_mono (Nat.zero_le i)
  have hE'_pos : ∀ i : ℕ, 0 < E' i := fun i ↦ hE'0_pos.trans_le (hE'_ge_0 i)
  have hX'_pos : ∀ i : ℕ, 0 < X' i := fun i ↦
    div_pos (hE'_pos i) (Real.rpow_pos_of_pos (hr'_pos i) _)
  have hball'_step : ∀ i : ℕ, ∀ ρ ∈ Set.Ioo (r' (i + 1) / 2) (r' (i + 1)),
      0 ≤ ∫ x in Metric.ball 0 ρ, uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x := fun i ρ hρ ↦ by
    have hRb_le : R_b ≤ r' (i + 1) / 2 := by
      rw [hr'_half i]; exact (le_max_right R₀ R_b).trans (hr'_ge i)
    simpa only [ballIntegral_apply] using hRb ρ (hRb_le.trans hρ.1.le)
  let σ_init : ℝ :=
    min (σ / (2 : ℝ) ^ tau) ((σ ^ (q / p) * (E' 0) ^ (q / p - 1)) / (2 : ℝ) ^ tau)
  have hσ_init_pos : 0 < σ_init := lt_min
    (div_pos hσ_pos (Real.rpow_pos_of_pos two_pos _))
    (div_pos (mul_pos (Real.rpow_pos_of_pos hσ_pos _) (Real.rpow_pos_of_pos hE'0_pos _))
      (Real.rpow_pos_of_pos two_pos _))
  have hE'_half : ∀ i : ℕ, cylinderEnergy n κ f u (r' (i + 1) / 2) = E' i := fun i ↦ by
    dsimp [E']; rw [hr'_half i]
  have hX'_bound : ∀ i : ℕ,
      σ_init * X' i ≤ A₁ (r' (i + 1)) + (A₁ (r' (i + 1))) ^ q := by
    intro i
    have hd := hstep_dich ha huInit hf hu (hr'_pos (i + 1)) (hball'_step i)
    rw [hE'_half i] at hd
    have hA1_nn : 0 ≤ A₁ (r' (i + 1)) := mul_nonneg (one_div_nonneg.mpr ENNReal.toReal_nonneg)
      (setIntegral_nonneg ((measurableSet_scaledCylinder n (r' (i + 1)) κ).diff
        (measurableSet_scaledCylinder n (r' (i + 1) / 2) κ)) fun _ _ ↦ abs_nonneg _)
    rcases hd with ⟨h1, _⟩ | ⟨h1, _⟩
    · have h1' : (σ / (2 : ℝ) ^ tau) * X' i ≤ A₁ (r' (i + 1)) := by
        have heq : (σ / (r' (i + 1)) ^ tau) * E' i = (σ / (2 : ℝ) ^ tau) * X' i := by
          dsimp [X']
          rw [hr'_succ i, Real.mul_rpow two_pos.le (hr'_pos i).le]
          ring
        rwa [← heq]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hX'_pos i).le).trans
        (h1'.trans (le_add_of_nonneg_right (Real.rpow_nonneg hA1_nn q)))
    · have hqp_pos : 0 < q / p := div_pos hq0 hp
      have hqp_sub_nn : 0 ≤ q / p - 1 := sub_nonneg.mpr ((one_le_div hp).mpr hpq)
      have hE'_split : (E' 0) ^ (q / p - 1) * E' i ≤ (E' i) ^ (q / p) := by
        calc
          (E' 0) ^ (q / p - 1) * E' i
              ≤ (E' i) ^ (q / p - 1) * (E' i) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hE'0_pos.le (hE'_ge_0 i) hqp_sub_nn) (hE'_pos i).le
          _ = (E' i) ^ (q / p) := by rw [← Real.rpow_add (hE'_pos i), sub_add_cancel]
      have h1' : (σ * E' i) / (r' (i + 1)) ^ ((n : ℝ) + κ - m) ≤ (A₁ (r' (i + 1))) ^ p := by
        rwa [← div_mul_eq_mul_div]
      have hrpow_le := Real.rpow_le_rpow (div_nonneg (mul_nonneg hσ_pos.le (hE'_pos i).le)
        (Real.rpow_nonneg (hr'_pos (i + 1)).le _)) h1' hqp_pos.le
      have hlhs : ((σ * E' i) / (r' (i + 1)) ^ ((n : ℝ) + κ - m)) ^ (q / p) =
          (σ ^ (q / p) * (E' i) ^ (q / p)) / ((2 : ℝ) ^ tau * (r' i) ^ tau) := by
        have hexp_tau : p * lam * (q / p) = tau := by
          dsimp [lam]; field_simp [hp.ne', hq0.ne']
        rw [hconn, hr'_succ i, Real.div_rpow (mul_nonneg hσ_pos.le (hE'_pos i).le)
          (Real.rpow_nonneg (mul_pos two_pos (hr'_pos i)).le _),
          Real.mul_rpow hσ_pos.le (hE'_pos i).le,
          ← Real.rpow_mul (mul_pos two_pos (hr'_pos i)).le, hexp_tau,
          Real.mul_rpow two_pos.le (hr'_pos i).le]
      have hrhs : ((A₁ (r' (i + 1))) ^ p) ^ (q / p) = (A₁ (r' (i + 1))) ^ q := by
        rw [← Real.rpow_mul hA1_nn, mul_div_cancel₀ _ hp.ne']
      rw [hlhs, hrhs] at hrpow_le
      have hstep_init : ((σ ^ (q / p) * (E' 0) ^ (q / p - 1)) / (2 : ℝ) ^ tau) * X' i ≤
          (A₁ (r' (i + 1))) ^ q := by
        refine (?_ : _ ≤ (σ ^ (q / p) * (E' i) ^ (q / p)) /
          ((2 : ℝ) ^ tau * (r' i) ^ tau)).trans hrpow_le
        dsimp [X']
        rw [div_mul_div_comm]
        exact div_le_div_of_nonneg_right (mul_assoc (σ ^ (q / p)) _ _ ▸
          mul_le_mul_of_nonneg_left hE'_split (Real.rpow_nonneg hσ_pos.le _))
          (mul_pos (Real.rpow_pos_of_pos two_pos tau) (Real.rpow_pos_of_pos (hr'_pos i) tau)).le
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (hX'_pos i).le).trans
        (hstep_init.trans (le_add_of_nonneg_left hA1_nn))
  have hA1'_zero : Tendsto (fun i : ℕ ↦ A₁ (r' (i + 1))) Filter.atTop (𝓝 0) :=
    hA1_atTop.comp (tendsto_dyadic_succ_atTop hr_init_pos)
  have hA1'_q_zero : Tendsto (fun i : ℕ ↦ (A₁ (r' (i + 1))) ^ q) Filter.atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hq0.ne'] using hA1'_zero.rpow_const (Or.inr hq0.le)
  have hX'_tend : Tendsto X' Filter.atTop (𝓝 0) := by
    have hub : Tendsto
        (fun i : ℕ ↦ (1 / σ_init) * (A₁ (r' (i + 1)) + (A₁ (r' (i + 1))) ^ q))
        Filter.atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using (hA1'_zero.add hA1'_q_zero).const_mul (1 / σ_init)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub
      (fun i ↦ (hX'_pos i).le) fun i ↦ ?_
    have hle := mul_le_mul_of_nonneg_left (hX'_bound i) (one_div_nonneg.mpr hσ_init_pos.le)
    rwa [← mul_assoc, one_div_mul_cancel hσ_init_pos.ne', one_mul] at hle
  obtain ⟨i₀, hi₀⟩ :=
    Filter.eventually_atTop.mp (hX'_tend.eventually (gt_mem_nhds zero_lt_one))
  let r₀ : ℝ := r' i₀
  have hr₀_pos : 0 < r₀ := hr'_pos i₀
  let r : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ j * r₀
  have hr_eq : ∀ j : ℕ, r j = r' (i₀ + j) := fun j ↦ by
    dsimp [r, r₀, r']; rw [pow_add]; ring
  let E : ℕ → ℝ := fun j ↦ cylinderEnergy n κ f u (r j)
  have hE_eq : ∀ j : ℕ, E j = E' (i₀ + j) := fun j ↦ by dsimp [E, E']; rw [hr_eq j]
  have hE0_pos : 0 < E 0 := by rw [hE_eq 0]; exact hE'_pos _
  have hE_mono : ∀ j : ℕ, E j ≤ E (j + 1) := fun j ↦ by
    rw [hE_eq j, hE_eq (j + 1), ← Nat.add_assoc]; exact hE'_mono (i₀ + j)
  have hE_ge_E0 : ∀ j : ℕ, E 0 ≤ E j := fun j ↦
    monotone_nat_of_le_succ hE_mono (Nat.zero_le j)
  have hE_pos : ∀ j : ℕ, 0 < E j := fun j ↦ hE0_pos.trans_le (hE_ge_E0 j)
  have hr_pos : ∀ j : ℕ, 0 < r j := fun j ↦ mul_pos (pow_pos two_pos j) hr₀_pos
  have hr_succ : ∀ j : ℕ, r (j + 1) = 2 * r j := fun j ↦ by dsimp [r]; rw [pow_succ']; ring
  let X : ℕ → ℝ := fun j ↦ E j / (r j) ^ tau
  have hX_eq : ∀ j : ℕ, X j = X' (i₀ + j) := fun j ↦ by dsimp [X, X']; rw [hE_eq j, hr_eq j]
  have hX_pos : ∀ j : ℕ, 0 < X j := fun j ↦ by rw [hX_eq j]; exact hX'_pos _
  have hX_le_one : ∀ j : ℕ, X j ≤ 1 := fun j ↦ by
    rw [hX_eq j]; exact (hi₀ (i₀ + j) (Nat.le_add_right i₀ j)).le
  let x : ℕ → ℝ := fun j ↦ (E j) ^ (1 / q) / (r j) ^ lam
  have hx_eq_rpow : ∀ j : ℕ, x j = (X j) ^ (1 / q) := fun j ↦ by
    dsimp [x, X, lam]
    rw [Real.div_rpow (hE_pos j).le (Real.rpow_nonneg (hr_pos j).le _),
      ← Real.rpow_mul (hr_pos j).le, mul_one_div]
  have hx_pos : ∀ j : ℕ, 0 < x j := fun j ↦ by
    rw [hx_eq_rpow j]; exact Real.rpow_pos_of_pos (hX_pos j) _
  have hx_tend : Tendsto x Filter.atTop (𝓝 0) := by
    have hX_tend : Tendsto X Filter.atTop (𝓝 0) := by
      refine (hX'_tend.comp (tendsto_add_atTop_nat i₀)).congr fun j ↦ ?_
      dsimp; rw [Nat.add_comm, ← hX_eq j]
    have h1q_pos : 0 < 1 / q := one_div_pos.mpr hq0
    have hrpow : Tendsto (fun j : ℕ ↦ (X j) ^ (1 / q)) Filter.atTop (𝓝 0) := by
      simpa only [Real.zero_rpow h1q_pos.ne'] using hX_tend.rpow_const (Or.inr h1q_pos.le)
    exact hrpow.congr fun j ↦ (hx_eq_rpow j).symm
  let C' : ℝ := C * (2 : ℝ) ^ (γ * lam)
  have hC'_pos : 0 < C' := mul_pos hC_pos (Real.rpow_pos_of_pos two_pos _)
  let σ₁ : ℝ := σ / (2 : ℝ) ^ tau
  let σ₂ : ℝ := (σ ^ (1 / p) * (E 0) ^ (1 / p - 1 / q)) / (2 : ℝ) ^ lam
  have hσ₁_pos : 0 < σ₁ := div_pos hσ_pos (Real.rpow_pos_of_pos two_pos _)
  have hσ₂_pos : 0 < σ₂ := div_pos
    (mul_pos (Real.rpow_pos_of_pos hσ_pos _) (Real.rpow_pos_of_pos hE0_pos _))
    (Real.rpow_pos_of_pos two_pos _)
  let σ' : ℝ := min σ₁ σ₂
  have hσ'_pos : 0 < σ' := lt_min hσ₁_pos hσ₂_pos
  have hstep : ∀ j : ℕ,
      C' * (r j) ^ (γ * lam) * f (σ' * x j) ≤ E (j + 1) - E j := by
    intro j
    have hrj1_eq : r (j + 1) = r' (i₀ + j + 1) := by rw [hr_eq (j + 1), ← Nat.add_assoc]
    have hd := hstep_dich ha huInit hf hu (hr'_pos (i₀ + j + 1)) (hball'_step (i₀ + j))
    rw [hr'_half (i₀ + j), ← hr_eq j, ← hrj1_eq] at hd
    change _ ∨ _ at hd
    have hr1_nk : (r (j + 1)) ^ ((n : ℝ) + κ) = (2 : ℝ) ^ (γ * lam) * (r j) ^ (γ * lam) := by
      rw [hbal1, hr_succ j, Real.mul_rpow two_pos.le (hr_pos j).le]
    have hC_rj : C * (r (j + 1)) ^ ((n : ℝ) + κ) = C' * (r j) ^ (γ * lam) := by
      rw [hr1_nk]; dsimp [C']; ring
    rcases hd with ⟨_, h2⟩ | ⟨_, h2⟩
    · have h1_lt_1q : 1 ≤ 1 / q := (one_le_div hq0).mpr hq1.le
      have hxj_le_Xj : x j ≤ X j := by
        rw [hx_eq_rpow j]
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge (hX_pos j) (hX_le_one j) h1_lt_1q
      have harg_eq : (σ * E j) / (r (j + 1)) ^ tau = σ₁ * X j := by
        dsimp [X, σ₁]
        rw [hr_succ j, Real.mul_rpow two_pos.le (hr_pos j).le, div_mul_div_comm]
      have harg_le : σ' * x j ≤ (σ * E j) / (r (j + 1)) ^ tau := by
        rw [harg_eq]
        exact mul_le_mul (min_le_left _ _) hxj_le_Xj (hx_pos j).le hσ₁_pos.le
      have hf_le := hf.monotoneOn (mul_nonneg hσ'_pos.le (hx_pos j).le)
        (div_nonneg (mul_nonneg hσ_pos.le (hE_pos j).le)
          (Real.rpow_nonneg (hr_pos (j + 1)).le _)) harg_le
      rw [hC_rj] at h2
      exact (mul_le_mul_of_nonneg_left hf_le
        (mul_nonneg hC'_pos.le (Real.rpow_nonneg (hr_pos j).le _))).trans h2
    · have hexp_nn : 0 ≤ 1 / p - 1 / q := sub_nonneg.mpr (one_div_le_one_div_of_le hp hpq)
      have hE_split : (E 0) ^ (1 / p - 1 / q) * (E j) ^ (1 / q) ≤ (E j) ^ (1 / p) := by
        calc
          (E 0) ^ (1 / p - 1 / q) * (E j) ^ (1 / q)
              ≤ (E j) ^ (1 / p - 1 / q) * (E j) ^ (1 / q) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hE0_pos.le (hE_ge_E0 j) hexp_nn)
              (Real.rpow_nonneg (hE_pos j).le _)
          _ = (E j) ^ (1 / p) := by rw [← Real.rpow_add (hE_pos j), sub_add_cancel]
      have harg_eq : ((σ * E j) / (r (j + 1)) ^ ((n : ℝ) + κ - m)) ^ (1 / p) =
          (σ ^ (1 / p) * (E j) ^ (1 / p)) / ((2 : ℝ) ^ lam * (r j) ^ lam) := by
        rw [hconn, hr_succ j, Real.div_rpow (mul_nonneg hσ_pos.le (hE_pos j).le)
          (Real.rpow_nonneg (mul_pos two_pos (hr_pos j)).le _),
          Real.mul_rpow hσ_pos.le (hE_pos j).le,
          ← Real.rpow_mul (mul_pos two_pos (hr_pos j)).le,
          show p * lam * (1 / p) = lam by field_simp [hp.ne'],
          Real.mul_rpow two_pos.le (hr_pos j).le]
      have hσ2_le : σ₂ * x j ≤ ((σ * E j) / (r (j + 1)) ^ ((n : ℝ) + κ - m)) ^ (1 / p) := by
        rw [harg_eq]
        dsimp [σ₂, x]
        rw [div_mul_div_comm]
        exact div_le_div_of_nonneg_right (mul_assoc (σ ^ (1 / p)) _ _ ▸
          mul_le_mul_of_nonneg_left hE_split (Real.rpow_nonneg hσ_pos.le _))
          (mul_pos (Real.rpow_pos_of_pos two_pos lam) (Real.rpow_pos_of_pos (hr_pos j) lam)).le
      have harg_le : σ' * x j ≤ ((σ * E j) / (r (j + 1)) ^ ((n : ℝ) + κ - m)) ^ (1 / p) :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (hx_pos j).le).trans hσ2_le
      have hf_le := hf.monotoneOn (mul_nonneg hσ'_pos.le (hx_pos j).le)
        (Real.rpow_nonneg (div_nonneg (mul_nonneg hσ_pos.le (hE_pos j).le)
          (Real.rpow_nonneg (hr_pos (j + 1)).le _)) _) harg_le
      rw [hC_rj] at h2
      exact (mul_le_mul_of_nonneg_left hf_le
        (mul_nonneg hC'_pos.le (Real.rpow_nonneg (hr_pos j).le _))).trans h2
  exact not_hasInfiniteLowerIntegral_of_dyadic_energy_step hq0 hqγ hr₀_pos hC'_pos hσ'_pos hf
    hE0_pos hE_mono hx_tend hstep hlow

/-- In the subcritical fast-diffusion regime $n > m (1 - 1 / k)$ and $0 < p \le 1 - m / n$, if the
upper temporal and spatial Kiguradze–Kvinikadze integrals converge,
$\lim_{r \to 0^+} f(r) / r^\mu = +\infty$ for some $\mu < p / (1 - m / n)$, and
$r \mapsto \int_{B_r(0)} u_{k-1}(x) \, dx$ is nondecreasing and nonnegative near infinity, then
every global weak solution of the higher-order evolution inequality is a.e. zero on
$\mathbb{R}_+^{n+1}$. -/
theorem globalWeakSolution_trivial_subcritical_of_monotone_ballIntegral
    {n k m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p)
    (hdim : (m : ℝ) * (1 - 1 / (k : ℝ)) < n)
    (hp_le : p ≤ 1 - (m : ℝ) / n)
    (ha : IsAdmissibleOperator n m A p a)
    (huInit : ∀ i : Fin k, MemLocLpSpace n 1 (uInit i))
    (hball : HasEventuallyMonotoneNonnegBallIntegral n (uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩))
    (hf : IsAdmissibleNonlinearity p f)
    (ht : HasFiniteUpperTimeIntegral k f)
    (hsp : HasFiniteUpperSpaceIntegral m p f)
    (hlim : HasSubcriticalLowerLimit n m p f)
    (hu : IsGlobalWeakSolution n k m p a uInit f u) :
    IsTrivialOnHalfSpace n u :=
  globalWeakSolution_trivial_subcritical_of_eventually_ballIntegral_nonneg hn hk hm hA hp hdim
    hp_le ha huInit hball.hasEventuallyNonnegBallIntegral hf ht hsp hlim hu

/-- In the subcritical fast-diffusion regime $n > m (1 - 1 / k)$ and $0 < p \le 1 - m / n$, if the
upper temporal and spatial Kiguradze–Kvinikadze integrals converge,
$\lim_{r \to 0^+} f(r) / r^\mu = +\infty$ for some $\mu < p / (1 - m / n)$, and the highest-order
initial trace $u_{k-1}$ is a.e. nonnegative on $\mathbb{R}^n$, then every global weak solution of
the higher-order evolution inequality is a.e. zero on $\mathbb{R}_+^{n+1}$. -/
theorem globalWeakSolution_trivial_subcritical
    {n k m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p)
    (hdim : (m : ℝ) * (1 - 1 / (k : ℝ)) < n)
    (hp_le : p ≤ 1 - (m : ℝ) / n)
    (ha : IsAdmissibleOperator n m A p a)
    (huInit : ∀ i : Fin k, MemLocLpSpace n 1 (uInit i))
    (huInit_nn : ∀ᵐ x ∂volume, 0 ≤ uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x)
    (hf : IsAdmissibleNonlinearity p f)
    (ht : HasFiniteUpperTimeIntegral k f)
    (hsp : HasFiniteUpperSpaceIntegral m p f)
    (hlim : HasSubcriticalLowerLimit n m p f)
    (hu : IsGlobalWeakSolution n k m p a uInit f u) :
    IsTrivialOnHalfSpace n u :=
  globalWeakSolution_trivial_subcritical_of_monotone_ballIntegral hn hk hm hA hp hdim hp_le ha
    huInit (hasEventuallyMonotoneNonnegBallIntegral_of_ae_nonneg
      (huInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) huInit_nn) hf ht hsp hlim hu

end SubcriticalFastDiffusion

end Papers.arxiv_2309_00574
