module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, Yang Luo, "Randomized
   Block-Coordinate Optimistic Gradient Algorithms for Root-Finding Problems", arXiv:2301.03113v5,
   https://arxiv.org/abs/2301.03113v5, DOI: https://doi.org/10.1287/moor.2024.0414. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03113.Basic
public import Papers.arxiv_2301_03113.AcceleratedKey
public import Papers.arxiv_2301_03113.AcceleratedRates

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Almost-Sure Convergence for the Accelerated ARCOG Method

This module formalizes part (iii) of the accelerated convergence theorem and Appendix Lemma  for the
Accelerated Randomized Block-Coordinate Optimistic Gradient (ARCOG) algorithm of Quoc Tran-Dinh
and Yang Luo, *Randomized Block-Coordinate Optimistic Gradient Algorithms for Root-Finding
Problems* (`arXiv:2301.03113v5`, DOI `10.1287/moor.2024.0414`), under standard Lean axioms:

- **Strict-cocoercivity supermartingale inequality**: `arcog_condExp_potential_strict_le` and
  `arcog_ae_potential_tendsto_of_strict`, establishing the Robbins–Siegmund potential descent when
  $\beta_i < \bar{\beta}_i$ for all blocks $i$, yielding almost-sure convergence of
  $\hat{\mathcal{P}}_k$ and almost-sure summability of $(k + \nu + 1) \|x^k - x^{k-1}\|^2$ and
  $\|G x^k\|^2$.
- **Almost-sure summability and $o(1/k^2)$ / $o(1/k)$ rates**: `arcog_ae_summable_step`,
  `arcog_ae_summable_step_shift`, `arcog_ae_summable_diff_G`, `arcog_ae_summable_residual`,
  `arcog_ae_step_littleO`, `arcog_ae_step_shift_littleO`, `arcog_ae_step_k_sq_littleO`,
  `arcog_ae_auxVec_littleO`, `arcog_ae_residual_littleO_sq`, `arcog_ae_residual_k_sq_littleO`,
  and `arcog_ae_residual_littleO`, holding for all $0 < \beta_i \le \bar{\beta}_i$ and $\nu > 3$.
- **Almost-sure convergence lemma and iterate convergence**: `arcog_ae_potential_tendsto_at`,
  `arcog_ae_convergence_lemma`, `arcog_ae_tendsto_zeroSet`, `arcog_almost_sure_convergence`, and
  `arcog_almost_sure_convergence_of_blockCocoercive`, proving  in
  general Hilbert block spaces and all five conclusions of (iii) in
  finite-dimensional Euclidean block spaces.
- **Explicit rate dependence and fixed-point applications**: `arcog_uniform_rates`,
  `arcog_inverseBeta_sampling_valid`, `arcog_fixedPoint_rates`, and
  `arcog_fixedPoint_almost_sure`.

## Main declarations

- `arcog_condExp_potential_strict_le`, `arcog_ae_potential_tendsto_of_strict`
- `arcog_ae_summable_step`, `arcog_ae_summable_step_shift`, `arcog_ae_summable_diff_G`,
  `arcog_ae_summable_residual`
- `arcog_ae_step_littleO`, `arcog_ae_step_shift_littleO`, `arcog_ae_step_k_sq_littleO`,
  `arcog_ae_auxVec_littleO`, `arcog_ae_residual_littleO_sq`, `arcog_ae_residual_k_sq_littleO`,
  `arcog_ae_residual_littleO`
- `arcog_ae_potential_tendsto_at`, `arcog_ae_convergence_lemma`, `arcog_ae_tendsto_zeroSet`,
  `arcog_almost_sure_convergence`, `arcog_almost_sure_convergence_of_blockCocoercive`
- `arcog_uniform_rates`, `arcog_inverseBeta_sampling_valid`, `arcog_fixedPoint_rates`,
  `arcog_fixedPoint_almost_sure`

## Source correspondence

Anchored to `ARBC_Method_AcceptedVersion.tex`
(`arXiv:2301.03113v5`, DOI `10.1287/moor.2024.0414`):
- , :
  `arcog_ae_summable_step`, `arcog_ae_summable_diff_G`, `arcog_ae_summable_residual`,
  `arcog_ae_step_littleO`, `arcog_ae_step_shift_littleO`, `arcog_ae_step_k_sq_littleO`,
  `arcog_ae_auxVec_littleO`, `arcog_ae_residual_littleO_sq`, `arcog_ae_residual_k_sq_littleO`,
  `arcog_ae_convergence_lemma`.
-  part (iii) and proof part (g):
  `arcog_condExp_potential_strict_le`, `arcog_ae_potential_tendsto_of_strict`,
  `arcog_ae_summable_step_shift`, `arcog_ae_residual_littleO`, `arcog_ae_potential_tendsto_at`,
  `arcog_ae_tendsto_zeroSet`, `arcog_almost_sure_convergence`,
  `arcog_almost_sure_convergence_of_blockCocoercive`.
- : `arcog_uniform_rates`, `arcog_inverseBeta_sampling_valid`.
- : `arcog_fixedPoint_rates`, `arcog_fixedPoint_almost_sure`.
-/

public section

namespace Papers.arxiv_2301_03113

open scoped InnerProductSpace MeasureTheory

/-! ### Deterministic and Measurability Helpers -/

section DetHelpers

private lemma harmonic_comb_norm_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v : H) :
    (a * b / (a + b)) * ‖u‖ ^ 2 ≤ a * ‖u + v‖ ^ 2 + b * ‖v‖ ^ 2 := by
  have hab : 0 < a + b := by linarith
  have hSq : 0 ≤ ‖a • (u + v) + b • v‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
    mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right] at hSq
  simp only [conj_trivial] at hSq
  have hNorm : ‖u‖ ^ 2 = ‖(u + v) - v‖ ^ 2 := by rw [add_sub_cancel_right]
  rw [hNorm, norm_sub_sq_real]
  have hId : (a + b) * (a * ‖u + v‖ ^ 2 + b * ‖v‖ ^ 2) -
      a * b * (‖u + v‖ ^ 2 - 2 * ⟪u + v, v⟫_ℝ + ‖v‖ ^ 2) =
      a ^ 2 * ‖u + v‖ ^ 2 + 2 * (a * (b * ⟪u + v, v⟫_ℝ)) + b ^ 2 * ‖v‖ ^ 2 := by ring
  rw [div_mul_eq_mul_div, div_le_iff₀ hab]
  linarith

private lemma tendsto_zero_of_tendsto_of_summable_div {u : ℕ → ℝ} {c L : ℝ}
    (hu : ∀ k, 0 ≤ u k) (hc : 0 < c) (hLim : Filter.Tendsto u Filter.atTop (nhds L))
    (hSum : Summable (fun k : ℕ ↦ u k / ((k : ℝ) + c))) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  suffices hEq : L = 0 by rwa [hEq] at hLim
  by_contra hNe
  have hLPos : 0 < L := lt_of_le_of_ne (ge_of_tendsto' hLim hu) (Ne.symm hNe)
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp (hLim.eventually (Ici_mem_nhds (half_lt_self hLPos)))
  let M : ℕ := max N (max (Nat.ceil c) 1)
  have hBound : ∀ k : ℕ,
      (L / 4) * ((k + M : ℕ) : ℝ)⁻¹ ≤ u (k + M) / (((k + M : ℕ) : ℝ) + c) := fun k ↦ by
    have hkN : N ≤ k + M := le_trans (le_max_left _ _) (Nat.le_add_left M k)
    have hkC : c ≤ ((k + M : ℕ) : ℝ) := (Nat.le_ceil c).trans (Nat.cast_le.mpr
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (Nat.le_add_left M k)))
    have hkPos : (0 : ℝ) < ((k + M : ℕ) : ℝ) := Nat.cast_pos.mpr
      (lt_of_lt_of_le zero_lt_one (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
        (Nat.le_add_left M k)))
    have hDenPos : (0 : ℝ) < ((k + M : ℕ) : ℝ) + c := by linarith
    calc (L / 4) * ((k + M : ℕ) : ℝ)⁻¹
        = (L / 2) / (2 * ((k + M : ℕ) : ℝ)) := by field_simp [hkPos.ne']; ring
      _ ≤ (L / 2) / (((k + M : ℕ) : ℝ) + c) :=
          div_le_div_of_nonneg_left (by positivity) hDenPos (by linarith)
      _ ≤ u (k + M) / (((k + M : ℕ) : ℝ) + c) :=
          div_le_div_of_nonneg_right (hN (k + M) hkN) hDenPos.le
  have hInvShift := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hBound
    (hSum.comp_injective (add_left_injective M))
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff M).mp
    ((hInvShift.mul_left (4 / L)).congr fun k ↦ by field_simp [hLPos.ne']))

private lemma aux_noise_nonneg {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] {p : ι → ℝ} {ν ω : ℝ}
    (hp : ∀ i, 0 < p i) (hpSum : ∑ i, p i = 1) (hν : 3 < ν) (k : ℕ)
    (G : PiLp 2 E → PiLp 2 E) (u v : PiLp 2 E) :
    0 ≤ 4 * (ν - 1) * ((k : ℝ) + ν) * ‖u - v‖ ^ 2 +
      ω ^ 2 * ((k : ℝ) + ν) ^ 2 *
        ∑ i : ι, ((1 - p i) / p i) * ‖arcogEta ν k • G u i - arcogTheta ν k • G v i‖ ^ 2 := by
  refine add_nonneg (mul_nonneg (mul_nonneg (by linarith) (by positivity)) (sq_nonneg _))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_))
  have hpiLe : p i ≤ 1 := hpSum ▸ Finset.single_le_sum (fun j _ ↦ (hp j).le) (Finset.mem_univ i)
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr hpiLe) (hp i).le) (sq_nonneg _)

private lemma step_noise_nonneg {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] {p : ι → ℝ} {ν ω : ℝ}
    (hp : ∀ i, 0 < p i) (hν : 0 < ν) (k : ℕ) (G : PiLp 2 E → PiLp 2 E) (u v : PiLp 2 E) :
    0 ≤ (ω ^ 2 * ν * ((k : ℝ) + 1) / 2) * ‖G u‖ ^ 2 +
      ((k : ℝ) + 2 * ν + 2) ^ 2 *
        ∑ i : ι, (ω ^ 2 / p i) * ‖arcogEta ν k • G u i - arcogTheta ν k • G v i‖ ^ 2 :=
  add_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (div_nonneg (sq_nonneg ω) (hp i).le) (sq_nonneg _)))

private lemma stronglyAdapted_of_arcogPair {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    {μ : MeasureTheory.Measure Ω} {ℱ : MeasureTheory.Filtration ℕ mΩ}
    {p : ι → ℝ} {iSeq : ℕ → Ω → ι} (hSamp : IsBlockSampling p iSeq ℱ μ)
    (G : PiLp 2 E → PiLp 2 E) (ω : ℝ) (θ η γ : ℕ → ℝ) (x₀ : PiLp 2 E)
    (φ : ℕ → PiLp 2 E × PiLp 2 E → ℝ) :
    MeasureTheory.StronglyAdapted ℱ
      (fun k ω' ↦ φ k (arcogPair G p ω θ η γ x₀ (fun j ↦ iSeq j ω') k)) := by
  intro k
  dsimp only
  obtain ⟨f, hf⟩ := exists_hist_arcogPair G p ω θ η γ x₀ iSeq k
  have hEq : (fun ω' ↦ φ k (arcogPair G p ω θ η γ x₀ (fun j ↦ iSeq j ω') k)) =
      fun ω' ↦ φ k (f (histMap iSeq k ω')) := by
    ext ω'; rw [hf]
  rw [hEq]
  exact hSamp.stronglyMeasurable_of_hist k (fun v ↦ φ k (f v))

private lemma ae_summable_of_arcogPair {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ : MeasureTheory.Filtration ℕ mΩ}
    {p : ι → ℝ} {iSeq : ℕ → Ω → ι} (hSamp : IsBlockSampling p iSeq ℱ μ)
    (G : PiLp 2 E → PiLp 2 E) (ω ν : ℝ) (x₀ : PiLp 2 E)
    (φ : ℕ → PiLp 2 E × PiLp 2 E → ℝ) (hφ : ∀ k st, 0 ≤ φ k st)
    (hSum : Summable (fun k : ℕ ↦ ∫ ω', φ k
      (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k,
        arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k)
      ∂μ)) :
    ∀ᵐ ω' ∂μ, Summable (fun k : ℕ ↦ φ k
      (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k,
        arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k)) :=
  MeasureTheory.ae_summable_of_nonneg_of_summable_integral
    (fun k ↦ hSamp.integrable_of_arcogPair G ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ k
      (φ k))
    (fun k ↦ Filter.Eventually.of_forall fun _ ↦ hφ k _) hSum

private lemma ae_tendsto_zero_of_arcog_asm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ : MeasureTheory.Filtration ℕ mΩ}
    {p : ι → ℝ} {iSeq : ℕ → Ω → ι} (hSamp : IsBlockSampling p iSeq ℱ μ)
    (G : PiLp 2 E → PiLp 2 E) (ω ν c : ℝ) (x₀ : PiLp 2 E) (hc : 0 < c)
    (φV φξ : ℕ → PiLp 2 E × PiLp 2 E → ℝ)
    (hφV : ∀ k st, 0 ≤ φV k st) (hφξ : ∀ k st, 0 ≤ φξ k st)
    (hCE : ∀ k : ℕ,
      μ[fun ω' ↦ φV (k + 1)
          (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω')
              (k + 1),
            arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω')
              (k + 1)) | ℱ k] ≤ᵐ[μ]
        fun ω' ↦
          φV k (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k,
            arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k) +
          φξ k (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k,
            arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k))
    (hSumξ : Summable (fun k : ℕ ↦ ∫ ω', φξ k
      (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k,
        arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k)
      ∂μ))
    (hSumDiv : ∀ᵐ ω' ∂μ, Summable (fun k : ℕ ↦ φV k
      (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k,
        arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k) /
      ((k : ℝ) + c))) :
    ∀ᵐ ω' ∂μ, Filter.Tendsto (fun k : ℕ ↦ φV k
      (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k,
        arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k))
      Filter.atTop (nhds 0) := by
  set V : ℕ → Ω → ℝ := fun k ω' ↦ φV k
    (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k,
      arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k)
  set ξ : ℕ → Ω → ℝ := fun k ω' ↦ φξ k
    (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k,
      arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k)
  have hASM : MeasureTheory.IsAlmostSupermartingale V 0 0 ξ ℱ μ := by
    rw [MeasureTheory.isAlmostSupermartingale_iff]
    refine ⟨stronglyAdapted_of_arcogPair hSamp G ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ φV,
      fun _ ↦ MeasureTheory.stronglyMeasurable_const,
      fun _ ↦ MeasureTheory.stronglyMeasurable_const,
      stronglyAdapted_of_arcogPair hSamp G ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ φξ,
      fun k ↦ hSamp.integrable_of_arcogPair G ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ k
        (φV k),
      fun _ ↦ Filter.Eventually.of_forall fun _ ↦ hφV _ _,
      fun _ ↦ Filter.Eventually.of_forall fun _ ↦ le_rfl,
      fun _ ↦ Filter.Eventually.of_forall fun _ ↦ le_rfl,
      fun _ ↦ Filter.Eventually.of_forall fun _ ↦ hφξ _ _,
      fun k ↦ (hCE k).trans (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only [V, ξ, Pi.zero_apply]; linarith)⟩
  have hIntξ : ∀ k, MeasureTheory.Integrable (ξ k) μ := fun k ↦
    hSamp.integrable_of_arcogPair G ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ k (φξ k)
  have hVLim := (hASM.ae_summable_and_exists_tendsto_of_summable_integral
    (fun _ ↦ MeasureTheory.integrable_const (0 : ℝ)) hIntξ
    (by simpa only [Pi.zero_apply, MeasureTheory.integral_zero] using summable_zero)
    hSumξ).2.2.2
  filter_upwards [hVLim, hSumDiv] with ω' ⟨L, _, hLim⟩ hDiv
  exact tendsto_zero_of_tendsto_of_summable_div (fun k ↦ hφV k _) hc hLim hDiv

private lemma exists_tendsto_norm_sub_of_dense {H : Type*} [NormedAddCommGroup H]
    {y : ℕ → H} {Z D : Set H}
    (hDense : Z ⊆ closure D)
    (hConvD : ∀ z ∈ D, ∃ L : ℝ, Filter.Tendsto (fun k ↦ ‖y k - z‖) Filter.atTop (nhds L)) :
    ∀ z ∈ Z, ∃ L : ℝ, Filter.Tendsto (fun k ↦ ‖y k - z‖) Filter.atTop (nhds L) := by
  intro z hz
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨d, hdD, hdz⟩ := Metric.mem_closure_iff.mp (hDense hz) (ε / 3) (by positivity)
  obtain ⟨L, hLd⟩ := hConvD d hdD
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hLd.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hDiff : ∀ k, |‖y k - z‖ - ‖y k - d‖| ≤ dist d z := fun k ↦
    (abs_norm_sub_norm_le _ _).trans_eq (by rw [show (y k - z) - (y k - d) =
      d - z by abel, dist_eq_norm])
  have hmn : |‖y m - d‖ - ‖y n - d‖| < ε / 3 := by simpa only [Real.dist_eq] using hN m hm n hn
  rw [Real.dist_eq]
  have h1 := abs_sub_le ‖y m - z‖ ‖y m - d‖ ‖y n - z‖
  have h2 := abs_sub_le ‖y m - d‖ ‖y n - d‖ ‖y n - z‖
  rw [abs_sub_comm ‖y n - d‖ ‖y n - z‖] at h2
  have hdz' : dist d z < ε / 3 := by rwa [dist_comm]
  linarith [hDiff m, hDiff n]

private lemma det_bound_of_potential
    {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    {G : PiLp 2 E → PiLp 2 E} {βBar β : ι → ℝ} {ω ν : ℝ}
    (hG : IsWeightedCocoercive G βBar) (hβ : ∀ i, β i ≤ βBar i) (hνPos : 0 < ν) (hω : 0 < ω)
    {y yP : ℕ → PiLp 2 E} {z₀ : PiLp 2 E} (hz₀ : G z₀ = 0) {L₀ : ℝ}
    (hPot₀ : Filter.Tendsto
      (fun k ↦ arcogPotential G ω β (arcogT ν k) (arcogEtaPrev ν k) 1 z₀ (y k) (yP k))
      Filter.atTop (nhds L₀)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ k : ℕ, ‖yP k - z₀‖ ≤ R := by
  obtain ⟨M₀, hM₀⟩ := hPot₀.isBoundedUnder_le
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hM₀
  let R₁ : ℝ := Finset.sup' (Finset.range (N₀ + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₀)⟩
    (fun k ↦ ‖yP k - z₀‖)
  refine ⟨max R₁ (Real.sqrt M₀), (norm_nonneg (yP 0 - z₀)).trans ((Finset.le_sup'
    (fun m ↦ ‖yP m - z₀‖) (Finset.mem_range.mpr (Nat.zero_lt_succ N₀))).trans (le_max_left _ _)),
    fun k ↦ ?_⟩
  by_cases hk : k ≤ N₀
  · exact (Finset.le_sup' (fun m ↦ ‖yP m - z₀‖)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_left _ _)
  · have hSq : ‖yP k - z₀‖ ^ 2 ≤ M₀ :=
      (arcogPotential_ge_dist_sq (y k) (yP k) hG hz₀ hβ hω.le
        (arcogT_pos hνPos k).le (arcogEtaPrev_pos hνPos k).le).trans (hN₀ k (by omega))
    exact ((Real.sqrt_sq (norm_nonneg (yP k - z₀))).symm.trans_le
      (Real.sqrt_le_sqrt hSq)).trans (le_max_right _ _)

private lemma tendsto_zero_of_sq_tendsto_zero {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hSq : Filter.Tendsto (fun k ↦ (a k) ^ 2) Filter.atTop (nhds 0)) :
    Filter.Tendsto a Filter.atTop (nhds 0) := by
  have hSqrt := (Real.continuous_sqrt.tendsto 0).comp hSq
  simp only [Real.sqrt_zero] at hSqrt
  exact hSqrt.congr fun k ↦ Real.sqrt_sq (ha k)

private lemma det_aux_limits {H : Type*} [NormedAddCommGroup H]
    {G : H → H} {ν : ℝ} (hν : 3 < ν) {y yP : ℕ → H} (hyP : ∀ k, yP (k + 1) = y k)
    (hStepLim : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2 * ν + 1) ^ 2 * ‖y k - yP k‖ ^ 2)
      Filter.atTop (nhds 0))
    (hResLim : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + ν) ^ 2 * ‖G (y k)‖ ^ 2)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k : ℕ ↦ (arcogT ν k) ^ 2 * ‖y k - yP k‖ ^ 2) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k : ℕ ↦ arcogT ν k * ‖y k - yP k‖) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + ν) * ‖G (yP k)‖) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + ν) * ‖G (yP k)‖ ^ 2) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k : ℕ ↦ ‖G (y k)‖) Filter.atTop (nhds 0) := by
  have hνPos : 0 < ν := by linarith
  have hStepSqLim :
      Filter.Tendsto (fun k : ℕ ↦ (arcogT ν k) ^ 2 * ‖y k - yP k‖ ^ 2) Filter.atTop (nhds 0) := by
    rw [show (fun k : ℕ ↦ (arcogT ν k) ^ 2 * ‖y k - yP k‖ ^ 2) = fun k : ℕ ↦ (1 / ν ^ 2) *
      (((k : ℝ) + 2 * ν + 1) ^ 2 * ‖y k - yP k‖ ^ 2) from funext fun k ↦ by
        rw [arcogT_def]; field_simp [hνPos.ne']]
    simpa only [mul_zero] using hStepLim.const_mul (1 / ν ^ 2)
  have hStepNormLim :
      Filter.Tendsto (fun k : ℕ ↦ arcogT ν k * ‖y k - yP k‖) Filter.atTop (nhds 0) :=
    tendsto_zero_of_sq_tendsto_zero (fun k ↦ mul_nonneg (arcogT_pos hνPos k).le (norm_nonneg _))
      (hStepSqLim.congr fun k ↦ (mul_pow _ _ 2).symm)
  have hResPrevSqLim :
      Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + ν) ^ 2 * ‖G (yP k)‖ ^ 2) Filter.atTop (nhds 0) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    refine squeeze_zero (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun k ↦ ?_)
      (by simpa only [mul_zero] using hResLim.const_mul 4)
    rw [hyP k]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hCoeff : (((k + 1 : ℕ) : ℝ) + ν) ^ 2 ≤ 4 * ((k : ℝ) + ν) ^ 2 := by push_cast; nlinarith
    exact (mul_le_mul_of_nonneg_right hCoeff (sq_nonneg _)).trans_eq (by ring)
  have hResPrevNormLim :
      Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + ν) * ‖G (yP k)‖) Filter.atTop (nhds 0) :=
    tendsto_zero_of_sq_tendsto_zero (fun _ ↦ mul_nonneg (by positivity) (norm_nonneg _))
      (hResPrevSqLim.congr fun k ↦ (mul_pow _ _ 2).symm)
  have hResPrevLinLim :
      Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + ν) * ‖G (yP k)‖ ^ 2) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _)) (fun k ↦ ?_)
      hResPrevSqLim
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have hGYNormLim : Filter.Tendsto (fun k : ℕ ↦ ‖G (y k)‖) Filter.atTop (nhds 0) :=
    tendsto_zero_of_sq_tendsto_zero (fun _ ↦ norm_nonneg _)
      (squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ by
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)) hResLim)
  exact ⟨hStepSqLim, hStepNormLim, hResPrevNormLim, hResPrevLinLim, hGYNormLim⟩

private lemma det_norm_sub_sq_tendsto_of_potential
    {ι : Type*} [Fintype ι] [Nonempty ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    {G : PiLp 2 E → PiLp 2 E} {β : ι → ℝ} {ω ν : ℝ} (hνPos : 0 < ν) (hω : 0 < ω)
    {y yP : ℕ → PiLp 2 E} (hyP : ∀ k, yP (k + 1) = y k)
    {z : PiLp 2 E} {Rz L : ℝ} (hDistZ : ∀ k : ℕ, ‖yP k - z‖ ≤ Rz)
    (hStepSqLim : Filter.Tendsto (fun k : ℕ ↦ (arcogT ν k) ^ 2 * ‖y k - yP k‖ ^ 2)
      Filter.atTop (nhds 0))
    (hStepNormLim : Filter.Tendsto (fun k : ℕ ↦ arcogT ν k * ‖y k - yP k‖) Filter.atTop (nhds 0))
    (hResPrevNormLim : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + ν) * ‖G (yP k)‖)
      Filter.atTop (nhds 0))
    (hResPrevLinLim : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + ν) * ‖G (yP k)‖ ^ 2)
      Filter.atTop (nhds 0))
    (hPotZ : Filter.Tendsto
      (fun k ↦ arcogPotential G ω β (arcogT ν k) (arcogEtaPrev ν k) 1 z (y k) (yP k))
      Filter.atTop (nhds L)) :
    Filter.Tendsto (fun k : ℕ ↦ ‖y k - z‖ ^ 2) Filter.atTop (nhds (L / 2)) := by
  let βMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |β i|)
  have hβMaxNonneg : 0 ≤ βMax := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (abs_nonneg (β i₀)).trans (Finset.le_sup' (fun j ↦ |β j|) (Finset.mem_univ i₀))
  have hTEta : ∀ k : ℕ, arcogT ν k * arcogEtaPrev ν k = ((k : ℝ) + ν) / ν := fun k ↦ by
    rw [arcogT_def, arcogEtaPrev_eq hνPos k]
    have hden : (k : ℝ) + 2 * ν + 1 ≠ 0 := by positivity
    field_simp [hνPos.ne', hden]
  have hErrLim : Filter.Tendsto
      (fun k : ℕ ↦ arcogPotential G ω β (arcogT ν k) (arcogEtaPrev ν k) 1 z (y k) (yP k) -
        2 * ‖yP k - z‖ ^ 2) Filter.atTop (nhds 0) := by
    have hT1 : Filter.Tendsto
        (fun k : ℕ ↦ 2 * arcogT ν k * ⟪yP k - z, y k - yP k⟫_ℝ) Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm
        (a := fun k : ℕ ↦ (2 * Rz) * (arcogT ν k * ‖y k - yP k‖)) (fun k ↦ ?_)
        (by simpa only [mul_zero] using hStepNormLim.const_mul (2 * Rz))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos zero_lt_two,
        abs_of_pos (arcogT_pos hνPos k)]
      have hIn := (abs_real_inner_le_norm (yP k - z) (y k - yP k)).trans
        (mul_le_mul_of_nonneg_right (hDistZ k) (norm_nonneg _))
      exact (mul_le_mul_of_nonneg_left hIn
        (mul_nonneg zero_le_two (arcogT_pos hνPos k).le)).trans_eq (by ring)
    have hT3 : Filter.Tendsto
        (fun k : ℕ ↦ 2 * ω * arcogT ν k * arcogEtaPrev ν k * ⟪G (yP k), yP k - z⟫_ℝ)
        Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm
        (a := fun k : ℕ ↦ (2 * ω * Rz / ν) * (((k : ℝ) + ν) * ‖G (yP k)‖)) (fun k ↦ ?_)
        (by simpa only [mul_zero] using hResPrevNormLim.const_mul (2 * ω * Rz / ν))
      rw [show 2 * ω * arcogT ν k * arcogEtaPrev ν k = 2 * ω * ((k : ℝ) + ν) / ν by
        rw [mul_assoc, hTEta k]; ring, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      have hIn := (abs_real_inner_le_norm (G (yP k)) (yP k - z)).trans
        (mul_le_mul_of_nonneg_left (hDistZ k) (norm_nonneg _))
      exact (mul_le_mul_of_nonneg_left hIn (by positivity)).trans_eq (by ring)
    have hT4 : Filter.Tendsto
        (fun k : ℕ ↦ 2 * ω * arcogT ν k * arcogEtaPrev ν k * ∑ i : ι, β i * ‖G (yP k) i‖ ^ 2)
        Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm
        (a := fun k : ℕ ↦ (2 * ω * βMax / ν) * (((k : ℝ) + ν) * ‖G (yP k)‖ ^ 2)) (fun k ↦ ?_)
        (by simpa only [mul_zero] using hResPrevLinLim.const_mul (2 * ω * βMax / ν))
      rw [show 2 * ω * arcogT ν k * arcogEtaPrev ν k = 2 * ω * ((k : ℝ) + ν) / ν by
        rw [mul_assoc, hTEta k]; ring, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      have hSumLe : |∑ i : ι, β i * ‖G (yP k) i‖ ^ 2| ≤ βMax * ‖G (yP k)‖ ^ 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖G (yP k) i‖)]
        exact mul_le_mul_of_nonneg_right
          (Finset.le_sup' (fun j ↦ |β j|) (Finset.mem_univ i)) (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_left hSumLe (by positivity)).trans_eq (by ring)
    have hSumLim := ((hT1.add hStepSqLim).add hT3).sub hT4
    simp only [add_zero, sub_zero] at hSumLim
    refine hSumLim.congr fun k ↦ ?_
    rw [arcogPotential_def, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_smul_right]
    ring
  have hDistSqLim :
      Filter.Tendsto (fun k : ℕ ↦ ‖yP k - z‖ ^ 2) Filter.atTop (nhds (L / 2)) := by
    have h2 := (hPotZ.sub hErrLim).const_mul (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) * (L - 0) = L / 2 by ring] at h2
    exact h2.congr fun k ↦ by ring
  exact (hDistSqLim.comp (Filter.tendsto_add_atTop_nat 1)).congr fun k ↦ by
    simp only [Function.comp_apply, hyP k]

private lemma deterministic_iterate_convergence
    {ι : Type*} [Fintype ι] [Nonempty ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    {G : PiLp 2 E → PiLp 2 E} {βBar β : ι → ℝ} {ω ν : ℝ}
    (hG : IsWeightedCocoercive G βBar) (hβBarPos : ∀ i, 0 < βBar i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 3 < ν) (hω : 0 < ω)
    {y yP : ℕ → PiLp 2 E} (hyP : ∀ k, yP (k + 1) = y k)
    {D : Set (PiLp 2 E)} (hDSub : D ⊆ {z | G z = 0}) (hDense : {z | G z = 0} ⊆ closure D)
    (hDNonempty : D.Nonempty)
    (hPotConv : ∀ z ∈ D, ∃ L ≥ 0,
      Filter.Tendsto
        (fun k ↦ arcogPotential G ω β (arcogT ν k) (arcogEtaPrev ν k) 1 z (y k) (yP k))
        Filter.atTop (nhds L))
    (hStepLim : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2 * ν + 1) ^ 2 * ‖y k - yP k‖ ^ 2)
      Filter.atTop (nhds 0))
    (hResLim : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + ν) ^ 2 * ‖G (y k)‖ ^ 2)
      Filter.atTop (nhds 0)) :
    ∃ xStar : PiLp 2 E, G xStar = 0 ∧ Filter.Tendsto y Filter.atTop (nhds xStar) := by
  have hνPos : 0 < ν := by linarith
  obtain ⟨z₀, hz₀D⟩ := hDNonempty
  obtain ⟨L₀, _, hPot₀⟩ := hPotConv z₀ hz₀D
  obtain ⟨R, -, hRBound⟩ := det_bound_of_potential hG hβ hνPos hω (hDSub hz₀D) hPot₀
  have hYBound : ∀ k : ℕ, ‖y k - z₀‖ ≤ R := fun k ↦ by rw [← hyP k]; exact hRBound (k + 1)
  obtain ⟨hStepSqLim, hStepNormLim, hResPrevNormLim, hResPrevLinLim, hGYNormLim⟩ :=
    det_aux_limits hν hyP hStepLim hResLim
  have hConvD : ∀ z ∈ D, ∃ L : ℝ, Filter.Tendsto (fun k ↦ ‖y k - z‖) Filter.atTop (nhds L) := by
    intro z hzD
    obtain ⟨L, _, hPotZ⟩ := hPotConv z hzD
    have hDistZ : ∀ k : ℕ, ‖yP k - z‖ ≤ R + ‖z₀ - z‖ := fun k ↦
      (norm_sub_le_norm_sub_add_norm_sub (yP k) z₀ z).trans (add_le_add (hRBound k) le_rfl)
    have hDistSqLim := det_norm_sub_sq_tendsto_of_potential hνPos hω hyP hDistZ
      hStepSqLim hStepNormLim hResPrevNormLim hResPrevLinLim hPotZ
    exact ⟨Real.sqrt (L / 2), ((Real.continuous_sqrt.tendsto (L / 2)).comp hDistSqLim).congr fun k ↦
      Real.sqrt_sq (norm_nonneg _)⟩
  have hConvZ := exists_tendsto_norm_sub_of_dense hDense hConvD
  obtain ⟨xStar, _, φ, hφMono, hSubseq⟩ := (isCompact_closedBall z₀ R).tendsto_subseq
    (fun k ↦ by rw [Metric.mem_closedBall, dist_eq_norm]; exact hYBound k)
  have hGxStar : G xStar = 0 := norm_eq_zero.mp (tendsto_nhds_unique
    (((hG.continuous hβBarPos).norm.tendsto xStar).comp hSubseq)
    (hGYNormLim.comp hφMono.tendsto_atTop))
  obtain ⟨ℓ, hℓ⟩ := hConvZ xStar hGxStar
  rw [tendsto_nhds_unique (hℓ.comp hφMono.tendsto_atTop)
    (tendsto_iff_norm_sub_tendsto_zero.mp hSubseq)] at hℓ
  exact ⟨xStar, hGxStar, tendsto_iff_norm_sub_tendsto_zero.mpr hℓ⟩

private lemma isCocoercive_half_sub_of_lipschitzWith_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H → H} (hT : LipschitzWith 1 T) :
    IsCocoercive (1 / 2 : ℝ) (fun x ↦ x - T x) := by
  rw [isCocoercive_iff]
  intro x y
  have hLip : ‖T x - T y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
    (by simpa [dist_eq_norm] using hT.dist_le_mul x y) 2
  have hsub : T x - T y = (x - y) - ((x - T x) - (y - T y)) := by abel
  have hexp : ‖(x - y) - ((x - T x) - (y - T y))‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * ⟪(x - T x) - (y - T y), x - y⟫_ℝ + ‖(x - T x) - (y - T y)‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  rw [hsub, hexp] at hLip
  linarith

end DetHelpers

/-! ### Strict-Cocoercivity Supermartingale Inequality and Convergence -/

section StrictCocoercivity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {ℱ : MeasureTheory.Filtration ℕ mΩ}

/-- Conditional-expectation supermartingale inequality under strict block cocoercivity
$\beta_i < \bar{\beta}_i$ for all blocks $i$:
$\mathbb{E}[\hat{\mathcal{P}}_{k+1} \mid \mathcal{F}_k] \le \hat{\mathcal{P}}_k -
\big(\frac{2(k + \nu + 1)}{\nu} \|x^k - x^{k-1}\|^2 +
\frac{2\omega c_0 \underline{\Lambda}_1}{2 c_0 + \underline{\Lambda}_1} \|G x^k\|^2\big)$
where $c_0 = \min_i (\bar{\beta}_i - \beta_i) > 0$. -/
theorem arcog_condExp_potential_strict_le {G : PiLp 2 E → PiLp 2 E} {βBar β p : ι → ℝ}
    {iSeq : ℕ → Ω → ι} {ω ν : ℝ} {xStar : PiLp 2 E} (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβLt : ∀ i, β i < βBar i) (hν : 1 ≤ ν) (hω : 0 < ω)
    (hωβ : ∀ i, ω < 2 * β i * p i) (k : ℕ) :
    let c₀ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ βBar i - β i)
    μ[fun ω' ↦ arcogPotential G ω β (arcogT ν (k + 1)) (arcogEtaPrev ν (k + 1)) 1 xStar
          (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') (k + 1))
          (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') (k + 1)) | ℱ k] ≤ᵐ[μ]
      fun ω' ↦
        arcogPotential G ω β (arcogT ν k) (arcogEtaPrev ν k) 1 xStar
          (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k)
          (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k) -
        ((2 * ((k : ℝ) + ν + 1) / ν) *
            ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k -
              arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                (fun j ↦ iSeq j ω') k‖ ^ 2 +
          (2 * ω * c₀ * arcogLambda1 p β ω / (2 * c₀ + arcogLambda1 p β ω)) *
            ‖G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') k)‖ ^ 2) := by
  intro c₀
  have hνPos : 0 < ν := lt_of_lt_of_le zero_lt_one hν
  have hc₀Pos : 0 < c₀ :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ sub_pos.mpr (hβLt i)
  have hL1Pos : 0 < arcogLambda1 p β ω := arcogLambda1_pos hSamp.pos hωβ
  have ht2Pos : 0 < arcogT ν k - 2 := arcogT_sub_two_pos hνPos k
  have htNextPos : 0 < arcogT ν (k + 1) := arcogT_pos hνPos (k + 1)
  refine (arcog_condExp_potential_le_full x₀ hSamp hG hxStar (fun i ↦ (hβLt i).le) hν hω k).trans
    (Filter.Eventually.of_forall fun ω' ↦ ?_)
  set xk := arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k
  set xPk := arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k
  have htNextSq : ((k : ℝ) + 2 * ν + 2) ^ 2 / ν ^ 2 = arcogT ν (k + 1) ^ 2 := by
    rw [arcogT_def]; push_cast; field_simp [hνPos.ne']; ring
  have hTerm1 : ω * arcogLambda1 p β ω * ‖G xk + (arcogT ν k - 2) • (G xk - G xPk)‖ ^ 2 ≤
      ∑ i : ι, (ω * (2 * β i * p i - ω) * ((k : ℝ) + 2 * ν + 2) ^ 2 / (p i * ν ^ 2)) *
        ‖arcogEta ν k • G xk i - arcogTheta ν k • G xPk i‖ ^ 2 := by
    have hVecEq : G xk + (arcogT ν k - 2) • (G xk - G xPk) =
        arcogT ν (k + 1) • (arcogEta ν k • G xk - arcogTheta ν k • G xPk) := by
      have hRhs : arcogT ν (k + 1) • (arcogEta ν k • G xk - arcogTheta ν k • G xPk) =
          (arcogT ν (k + 1) * arcogEta ν k) • G xk -
            (arcogT ν (k + 1) * arcogTheta ν k) • G xPk := by
        rw [smul_sub, smul_smul, smul_smul]
      rw [hRhs, arcogEta_def, arcogTheta_def, mul_div_cancel₀ _ htNextPos.ne',
        mul_div_cancel₀ _ htNextPos.ne']
      module
    rw [hVecEq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, PiLp.norm_sq_eq_of_L2,
      ← htNextSq, mul_assoc, ← mul_assoc (arcogLambda1 p β ω), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.sub_apply, PiLp.smul_apply]
    have hCoeff : ω * (arcogLambda1 p β ω * (((k : ℝ) + 2 * ν + 2) ^ 2 / ν ^ 2)) ≤
        ω * (2 * β i * p i - ω) * ((k : ℝ) + 2 * ν + 2) ^ 2 / (p i * ν ^ 2) := by
      rw [show ω * (2 * β i * p i - ω) * ((k : ℝ) + 2 * ν + 2) ^ 2 / (p i * ν ^ 2) =
        ω * (((2 * β i * p i - ω) / p i) * (((k : ℝ) + 2 * ν + 2) ^ 2 / ν ^ 2)) by
          field_simp [(hSamp.pos i).ne', hνPos.ne']]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (arcogLambda1_le p β ω i) (by positivity)) hω.le
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hCoeff (sq_nonneg _)
  have hTerm2 : 2 * ω * c₀ * ‖(arcogT ν k - 2) • (G xk - G xPk)‖ ^ 2 ≤
      2 * ω * (arcogT ν k - 2) * (arcogT ν k - 1) *
        ∑ i : ι, (βBar i - β i) * ‖G xk i - G xPk i‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, PiLp.norm_sq_eq_of_L2]
    simp only [PiLp.sub_apply]
    have hProd : (arcogT ν k - 2) ^ 2 ≤ (arcogT ν k - 2) * (arcogT ν k - 1) := by nlinarith
    have hSum : c₀ * ∑ i : ι, ‖G xk i - G xPk i‖ ^ 2 ≤
        ∑ i : ι, (βBar i - β i) * ‖G xk i - G xPk i‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (Finset.inf'_le (fun j ↦ βBar j - β j) (Finset.mem_univ i)) (sq_nonneg _)
    calc
      2 * ω * c₀ * ((arcogT ν k - 2) ^ 2 * ∑ i : ι, ‖G xk i - G xPk i‖ ^ 2)
        = (2 * ω * (arcogT ν k - 2) ^ 2) * (c₀ * ∑ i : ι, ‖G xk i - G xPk i‖ ^ 2) := by ring
      _ ≤ (2 * ω * ((arcogT ν k - 2) * (arcogT ν k - 1))) *
            ∑ i : ι, (βBar i - β i) * ‖G xk i - G xPk i‖ ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hProd (by positivity)) hSum
            (mul_nonneg hc₀Pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
            (mul_nonneg (mul_nonneg zero_le_two hω.le) (mul_nonneg ht2Pos.le (by linarith)))
      _ = 2 * ω * (arcogT ν k - 2) * (arcogT ν k - 1) *
            ∑ i : ι, (βBar i - β i) * ‖G xk i - G xPk i‖ ^ 2 := by ring
  have hHarm := harmonic_comb_norm_sq_le (mul_pos hω hL1Pos)
    (mul_pos (mul_pos zero_lt_two hω) hc₀Pos) (G xk) ((arcogT ν k - 2) • (G xk - G xPk))
  have hCoeffEq : (ω * arcogLambda1 p β ω) * (2 * ω * c₀) /
        (ω * arcogLambda1 p β ω + 2 * ω * c₀) =
      2 * ω * c₀ * arcogLambda1 p β ω / (2 * c₀ + arcogLambda1 p β ω) := by
    field_simp [(by positivity : 2 * c₀ + arcogLambda1 p β ω ≠ 0),
      (by positivity : ω * arcogLambda1 p β ω + 2 * ω * c₀ ≠ 0)]; ring
  rw [hCoeffEq] at hHarm
  linarith

/-- Almost-sure Robbins–Siegmund consequences under strict block cocoercivity
$\beta_i < \bar{\beta}_i$: the ARCOG Lyapunov potential converges almost surely to a finite
nonnegative limit, and both $\sum_k (k + \nu + 1) \|x^k - x^{k-1}\|^2$ and $\sum_k \|G x^k\|^2$
are finite almost surely. -/
theorem arcog_ae_potential_tendsto_of_strict {G : PiLp 2 E → PiLp 2 E} {βBar β p : ι → ℝ}
    {iSeq : ℕ → Ω → ι} {ω ν : ℝ} {xStar : PiLp 2 E} (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβLt : ∀ i, β i < βBar i) (hν : 1 ≤ ν) (hω : 0 < ω)
    (hωβ : ∀ i, ω < 2 * β i * p i) :
    (∀ᵐ ω' ∂μ, ∃ L ≥ 0,
      Filter.Tendsto
        (fun k ↦ arcogPotential G ω β (arcogT ν k) (arcogEtaPrev ν k) 1 xStar
          (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k)
          (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k))
        Filter.atTop (nhds L)) ∧
    (∀ᵐ ω' ∂μ, Summable (fun k : ℕ ↦ ((k : ℝ) + ν + 1) *
      ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k -
        arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
          (fun j ↦ iSeq j ω') k‖ ^ 2)) ∧
    (∀ᵐ ω' ∂μ, Summable (fun k : ℕ ↦
      ‖G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
        (fun j ↦ iSeq j ω') k)‖ ^ 2)) := by
  have hνPos : 0 < ν := lt_of_lt_of_le zero_lt_one hν
  let c₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ βBar i - β i)
  have hc₀Pos : 0 < c₀ := by
    rw [show c₀ = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ βBar i - β i) from rfl,
      Finset.lt_inf'_iff]
    exact fun i _ ↦ sub_pos.mpr (hβLt i)
  have hL1Pos : 0 < arcogLambda1 p β ω := arcogLambda1_pos hSamp.pos hωβ
  let γG : ℝ := 2 * ω * c₀ * arcogLambda1 p β ω / (2 * c₀ + arcogLambda1 p β ω)
  have hγGPos : 0 < γG := by positivity
  set x : ℕ → Ω → PiLp 2 E := fun m ω' ↦
    arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') m
  set xP : ℕ → Ω → PiLp 2 E := fun m ω' ↦
    arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') m
  set V : ℕ → Ω → ℝ := fun k ω' ↦
    arcogPotential G ω β (arcogT ν k) (arcogEtaPrev ν k) 1 xStar (x k ω') (xP k ω')
  set D : ℕ → Ω → ℝ := fun k ω' ↦
    (2 * ((k : ℝ) + ν + 1) / ν) * ‖x k ω' - xP k ω'‖ ^ 2 + γG * ‖G (x k ω')‖ ^ 2
  have hASM : MeasureTheory.IsAlmostSupermartingale V 0 D 0 ℱ μ := by
    rw [MeasureTheory.isAlmostSupermartingale_iff]
    refine ⟨?_, fun _ ↦ MeasureTheory.stronglyMeasurable_const, ?_,
      fun _ ↦ MeasureTheory.stronglyMeasurable_const, ?_, ?_,
      fun _ ↦ Filter.Eventually.of_forall fun _ ↦ le_rfl, ?_,
      fun _ ↦ Filter.Eventually.of_forall fun _ ↦ le_rfl, ?_⟩
    · exact stronglyAdapted_of_arcogPair hSamp G ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
        (fun k st ↦ arcogPotential G ω β (arcogT ν k) (arcogEtaPrev ν k) 1 xStar st.1 st.2)
    · exact stronglyAdapted_of_arcogPair hSamp G ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
        (fun k st ↦ (2 * ((k : ℝ) + ν + 1) / ν) * ‖st.1 - st.2‖ ^ 2 + γG * ‖G st.1‖ ^ 2)
    · exact fun k ↦ hSamp.integrable_of_arcogPair G ω (arcogTheta ν) (arcogEta ν)
        (arcogTheta ν) x₀ k
        (fun st ↦ arcogPotential G ω β (arcogT ν k) (arcogEtaPrev ν k) 1 xStar st.1 st.2)
    · exact fun k ↦ Filter.Eventually.of_forall fun _ ↦
        arcogPotential_nonneg _ _ hG hxStar (fun i ↦ (hβLt i).le) hω.le
          (arcogT_pos hνPos k).le (arcogEtaPrev_pos hνPos k).le zero_le_one
    · exact fun k ↦ Filter.Eventually.of_forall fun _ ↦
        add_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (mul_nonneg hγGPos.le (sq_nonneg _))
    · intro k
      refine (arcog_condExp_potential_strict_le x₀ hSamp hG hxStar hβLt hν hω hωβ k).trans
        (Filter.Eventually.of_forall fun ω' ↦ le_of_eq ?_)
      dsimp only [V, D, x, xP, Pi.zero_apply]; ring
  obtain ⟨hDSum, hVLim⟩ := hASM.ae_summable_and_exists_tendsto
    (Filter.Eventually.of_forall fun _ ↦ summable_zero)
    (Filter.Eventually.of_forall fun _ ↦ summable_zero)
  refine ⟨hVLim, ?_, ?_⟩
  · filter_upwards [hDSum] with ω' hω'
    have hSub : Summable (fun k : ℕ ↦ (2 / ν) * (((k : ℝ) + ν + 1) * ‖x k ω' - xP k ω'‖ ^ 2)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hω'
      have hGNonneg : 0 ≤ γG * ‖G (x k ω')‖ ^ 2 := mul_nonneg hγGPos.le (sq_nonneg _)
      dsimp only [D]; linarith [show (2 / ν) * (((k : ℝ) + ν + 1) * ‖x k ω' - xP k ω'‖ ^ 2) =
        (2 * ((k : ℝ) + ν + 1) / ν) * ‖x k ω' - xP k ω'‖ ^ 2 by ring]
    exact (hSub.mul_left (ν / 2)).congr fun k ↦ by dsimp only [x, xP]; field_simp [hνPos.ne']
  · filter_upwards [hDSum] with ω' hω'
    have hSub : Summable (fun k : ℕ ↦ γG * ‖G (x k ω')‖ ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg hγGPos.le (sq_nonneg _))
        (fun k ↦ ?_) hω'
      have hStepNonneg : 0 ≤ (2 * ((k : ℝ) + ν + 1) / ν) * ‖x k ω' - xP k ω'‖ ^ 2 := by positivity
      dsimp only [D]; linarith
    exact (hSub.mul_left γG⁻¹).congr fun k ↦ by dsimp only [x]; field_simp [hγGPos.ne']

end StrictCocoercivity

/-! ### Almost-Sure $o(1/k^2)$ Rates and Step Summability -/

section AlmostSureRates

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {ℱ : MeasureTheory.Filtration ℕ mΩ}
  {G : PiLp 2 E → PiLp 2 E} {βBar β p : ι → ℝ} {iSeq : ℕ → Ω → ι} {ω ν : ℝ}
  {xStar : PiLp 2 E}

/-- Almost-sure summability of the weighted squared step differences
$\sum_{k=0}^\infty (2k + \nu + 1) \|x^k - x^{k-1}\|^2 < \infty$. -/
theorem arcog_ae_summable_step (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 1 ≤ ν) (hω : 0 < ω) (hωβ : ∀ i, ω ≤ 2 * β i * p i) :
    ∀ᵐ ω' ∂μ, Summable (fun k : ℕ ↦ (2 * (k : ℝ) + ν + 1) *
      ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k -
        arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
          (fun j ↦ iSeq j ω') k‖ ^ 2) := by
  have hνPos : 0 < ν := lt_of_lt_of_le zero_lt_one hν
  have hAESum := ae_summable_of_arcogPair hSamp G ω ν x₀
    (fun k st ↦ ((k : ℝ) + ν + 1) * ‖st.1 - st.2‖ ^ 2)
    (fun _ _ ↦ mul_nonneg (by positivity) (sq_nonneg _))
    ((arcog_summable_step x₀ hSamp hG hxStar hβPos hβ hν hω hωβ).congr
      fun k ↦ (MeasureTheory.integral_const_mul _ _).symm)
  filter_upwards [hAESum] with ω' hω'
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _))
    (fun k ↦ (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans_eq
      (mul_assoc _ _ _))
    (hω'.mul_left 2)

/-- Almost-sure summability of the shifted weighted squared step differences
$\sum_{k=0}^\infty (k + \nu + 2) \|x^{k+1} - x^k\|^2 < \infty$. -/
theorem arcog_ae_summable_step_shift (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) :
    ∀ᵐ ω' ∂μ, Summable (fun k : ℕ ↦ ((k : ℝ) + ν + 2) *
      ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') (k + 1) -
        arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
          (fun j ↦ iSeq j ω') k‖ ^ 2) := by
  have hνPos : 0 < ν := by linarith
  have hAESum := ae_summable_of_arcogPair hSamp G ω ν x₀
    (fun k st ↦ ((k : ℝ) + ν + 1) * ‖st.1 - st.2‖ ^ 2)
    (fun _ _ ↦ mul_nonneg (by positivity) (sq_nonneg _))
    ((arcog_summable_step x₀ hSamp hG hxStar hβPos hβ (by linarith) hω
      (fun i ↦ (hωβ i).le)).congr fun k ↦ (MeasureTheory.integral_const_mul _ _).symm)
  filter_upwards [hAESum] with ω' hω'
  refine ((summable_nat_add_iff 1).mpr hω').congr fun k ↦ ?_
  simp only [arcogPrev_succ, Nat.cast_add, Nat.cast_one]; ring

/-- Almost-sure summability of the weighted optimistic-gradient difference series
$\sum_{k=0}^\infty (k + 2\nu + 2)^2 \|\eta_k G x^k - \theta_k G x^{k-1}\|^2 < \infty$. -/
theorem arcog_ae_summable_diff_G (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 1 ≤ ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) :
    ∀ᵐ ω' ∂μ, Summable (fun k : ℕ ↦ ((k : ℝ) + 2 * ν + 2) ^ 2 *
      ‖arcogEta ν k • G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
          (fun j ↦ iSeq j ω') k) -
        arcogTheta ν k • G (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
          (fun j ↦ iSeq j ω') k)‖ ^ 2) :=
  ae_summable_of_arcogPair hSamp G ω ν x₀
    (fun k st ↦ ((k : ℝ) + 2 * ν + 2) ^ 2 * ‖arcogEta ν k • G st.1 - arcogTheta ν k • G st.2‖ ^ 2)
    (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    ((arcog_summable_diff_G x₀ hSamp hG hxStar hβPos hβ hν hω hωβ).congr
      fun _ ↦ (MeasureTheory.integral_const_mul _ _).symm)

/-- Almost-sure summability of the weighted squared residual series
$\sum_{k=0}^\infty (k + \nu + 1) \|G x^k\|^2 < \infty$. -/
theorem arcog_ae_summable_residual (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) :
    ∀ᵐ ω' ∂μ, Summable (fun k : ℕ ↦ ((k : ℝ) + ν + 1) *
      ‖G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
        (fun j ↦ iSeq j ω') k)‖ ^ 2) := by
  have hνPos : 0 < ν := by linarith
  exact ae_summable_of_arcogPair hSamp G ω ν x₀
    (fun k st ↦ ((k : ℝ) + ν + 1) * ‖G st.1‖ ^ 2)
    (fun _ _ ↦ mul_nonneg (by positivity) (sq_nonneg _))
    ((arcog_summable_residual x₀ hSamp hG hxStar hβPos hβ hν hω hωβ).congr
      fun k ↦ (MeasureTheory.integral_const_mul _ _).symm)

/-- Almost-sure $o(1/k^2)$ convergence of the squared step differences:
$(k + 2\nu + 1)^2 \|x^k - x^{k-1}\|^2 \to 0$ almost surely as $k \to \infty$. -/
theorem arcog_ae_step_littleO (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) :
    ∀ᵐ ω' ∂μ, Filter.Tendsto
      (fun k : ℕ ↦ ((k : ℝ) + 2 * ν + 1) ^ 2 *
        ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k -
          arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k‖ ^ 2)
      Filter.atTop (nhds 0) := by
  have hνPos : 0 < ν := by linarith
  have hStepSumAE := ae_summable_of_arcogPair hSamp G ω ν x₀
    (fun k st ↦ ((k : ℝ) + ν + 1) * ‖st.1 - st.2‖ ^ 2)
    (fun _ _ ↦ mul_nonneg (by positivity) (sq_nonneg _))
    ((arcog_summable_step x₀ hSamp hG hxStar hβPos hβ (by linarith) hω
      (fun i ↦ (hωβ i).le)).congr fun k ↦ (MeasureTheory.integral_const_mul _ _).symm)
  refine ae_tendsto_zero_of_arcog_asm hSamp G ω ν (2 * ν + 1) x₀ (by positivity)
    (fun k st ↦ ((k : ℝ) + 2 * ν + 1) ^ 2 * ‖st.1 - st.2‖ ^ 2)
    (fun k st ↦ (ω ^ 2 * ν * ((k : ℝ) + 1) / 2) * ‖G st.1‖ ^ 2 +
      ((k : ℝ) + 2 * ν + 2) ^ 2 *
        ∑ i : ι, (ω ^ 2 / p i) * ‖arcogEta ν k • G st.1 i - arcogTheta ν k • G st.2 i‖ ^ 2)
    (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun k st ↦ step_noise_nonneg hSamp.pos hνPos k G st.1 st.2) (fun k ↦ ?_)
    (arcog_summable_step_noise x₀ hSamp hG hxStar hβPos hβ hν hω hωβ) ?_
  · have hEqSucc : (fun ω' ↦ (((k + 1 : ℕ) : ℝ) + 2 * ν + 1) ^ 2 *
        ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') (k + 1) -
          arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω')
            (k + 1)‖ ^ 2) =
        fun ω' ↦ ((k : ℝ) + 2 * ν + 2) ^ 2 *
          ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω')
              (k + 1) -
            arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') k‖ ^ 2 := by
      ext ω'; rw [arcogPrev_succ, show ((k + 1 : ℕ) : ℝ) + 2 * ν + 1 = (k : ℝ) + 2 * ν + 2 by
        push_cast; ring]
    rw [hEqSucc]
    refine (arcog_condExp_step_sq_le (ω := ω) x₀ hSamp hG hνPos hω.le k).trans
      (Filter.Eventually.of_forall fun ω' ↦ ?_)
    have hD1 : 0 ≤ 2 * ν * ((k : ℝ) + 2 * ν + 1) *
        ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k -
          arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k‖ ^ 2 := by positivity
    have hD2 : 0 ≤ 2 * ω * ((k : ℝ) + 1) ^ 2 * ∑ i : ι, βBar i *
        ‖G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k) i -
          G (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k) i‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
        mul_nonneg ((hβPos i).trans_le (hβ i)).le (sq_nonneg _))
    linarith
  · filter_upwards [hStepSumAE] with ω' hSum
    refine Summable.of_nonneg_of_le (fun _ ↦ div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (by positivity)) (fun k ↦ ?_) (hSum.mul_left 2)
    have hDenPos : (0 : ℝ) < (k : ℝ) + 2 * ν + 1 := by positivity
    rw [show (k : ℝ) + (2 * ν + 1) = (k : ℝ) + 2 * ν + 1 by ring, mul_div_right_comm, sq,
      mul_div_cancel_right₀ _ hDenPos.ne']
    exact (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans_eq (mul_assoc _ _ _)

/-- Almost-sure $o(1/k^2)$ convergence of the shifted squared step differences:
$(k + 2\nu + 2)^2 \|x^{k+1} - x^k\|^2 \to 0$ almost surely as $k \to \infty$. -/
theorem arcog_ae_step_shift_littleO (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) :
    ∀ᵐ ω' ∂μ, Filter.Tendsto
      (fun k : ℕ ↦ ((k : ℝ) + 2 * ν + 2) ^ 2 *
        ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω')
            (k + 1) -
          arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k‖ ^ 2)
      Filter.atTop (nhds 0) := by
  filter_upwards [arcog_ae_step_littleO x₀ hSamp hG hxStar hβPos hβ hν hω hωβ] with ω' hω'
  refine (hω'.comp (Filter.tendsto_add_atTop_nat 1)).congr fun k ↦ ?_
  simp only [Function.comp_apply, arcogPrev_succ, Nat.cast_add, Nat.cast_one]
  congr 1; ring

/-- Almost-sure $o(1/k^2)$ convergence of the squared step differences:
$k^2 \|x^{k+1} - x^k\|^2 \to 0$ almost surely as $k \to \infty$. -/
theorem arcog_ae_step_k_sq_littleO (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) :
    ∀ᵐ ω' ∂μ, Filter.Tendsto
      (fun k : ℕ ↦ (k : ℝ) ^ 2 *
        ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω')
            (k + 1) -
          arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k‖ ^ 2)
      Filter.atTop (nhds 0) := by
  filter_upwards [arcog_ae_step_shift_littleO x₀ hSamp hG hxStar hβPos hβ hν hω hωβ] with ω' hω'
  refine squeeze_zero (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun k ↦ ?_) hω'
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg k) (by linarith) 2) (sq_nonneg _)

/-- Almost-sure $o(1/k^2)$ convergence of the squared auxiliary residual-step vector:
$(k + \nu - 1)^2 \|x^k - x^{k-1} + \omega \eta_{k-1} G x^{k-1}\|^2 \to 0$ almost surely as
$k \to \infty$. -/
theorem arcog_ae_auxVec_littleO (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) :
    ∀ᵐ ω' ∂μ, Filter.Tendsto
      (fun k : ℕ ↦ ((k : ℝ) + ν - 1) ^ 2 *
        ‖arcogAuxVec G ω ν k
          (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k)
          (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k)‖ ^ 2)
      Filter.atTop (nhds 0) := by
  have hνPos : 0 < ν := by linarith
  have hAuxSumAE := ae_summable_of_arcogPair hSamp G ω ν x₀
    (fun k st ↦ ((k : ℝ) + ν) * ‖arcogAuxVec G ω ν k st.1 st.2‖ ^ 2)
    (fun _ _ ↦ mul_nonneg (by positivity) (sq_nonneg _))
    ((arcog_summable_auxVec x₀ hSamp hG hxStar hβPos hβ hν hω hωβ).congr
      fun k ↦ (MeasureTheory.integral_const_mul _ _).symm)
  refine ae_tendsto_zero_of_arcog_asm hSamp G ω ν ν x₀ hνPos
    (fun k st ↦ ((k : ℝ) + ν - 1) ^ 2 * ‖arcogAuxVec G ω ν k st.1 st.2‖ ^ 2)
    (fun k st ↦ 4 * (ν - 1) * ((k : ℝ) + ν) * ‖st.1 - st.2‖ ^ 2 +
      ω ^ 2 * ((k : ℝ) + ν) ^ 2 *
        ∑ i : ι, ((1 - p i) / p i) * ‖arcogEta ν k • G st.1 i - arcogTheta ν k • G st.2 i‖ ^ 2)
    (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun k st ↦ aux_noise_nonneg hSamp.pos hSamp.sum_eq_one hν k G st.1 st.2) (fun k ↦ ?_)
    (arcog_summable_aux_noise x₀ hSamp hG hxStar hβPos hβ hν hω hωβ) ?_
  · have hEqSucc : (fun ω' ↦ (((k + 1 : ℕ) : ℝ) + ν - 1) ^ 2 *
        ‖arcogAuxVec G ω ν (k + 1)
          (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') (k + 1))
          (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω')
            (k + 1))‖ ^ 2) =
        fun ω' ↦ ((k : ℝ) + ν) ^ 2 * ‖arcogAuxVec G ω ν (k + 1)
          (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') (k + 1))
          (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k)‖ ^ 2 := by
      ext ω'; rw [arcogPrev_succ, show ((k + 1 : ℕ) : ℝ) + ν - 1 = (k : ℝ) + ν by push_cast; ring]
    rw [hEqSucc]
    refine (arcog_condExp_auxVec_le (G := G) (ω := ω) x₀ hSamp hν k).trans
      (Filter.Eventually.of_forall fun ω' ↦ ?_)
    have hDiss : 0 ≤ ((ν - 3) * ((k : ℝ) + ν) + 1) *
        ‖arcogAuxVec G ω ν k
          (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k)
          (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k)‖ ^ 2 :=
      mul_nonneg (by nlinarith) (sq_nonneg _)
    linarith
  · filter_upwards [hAuxSumAE] with ω' hSum
    refine Summable.of_nonneg_of_le (fun _ ↦ div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (by positivity)) (fun k ↦ ?_) hSum
    have hknPos : (0 : ℝ) < (k : ℝ) + ν := by positivity
    rw [mul_div_right_comm]
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith)
      (show (k : ℝ) + ν - 1 ≤ (k : ℝ) + ν by linarith) 2) hknPos.le) (sq_nonneg _)).trans_eq
      (by rw [sq, mul_div_cancel_left₀ _ hknPos.ne'])

/-- Almost-sure $o(1/k^2)$ convergence of the squared residual:
$(k + \nu)^2 \|G x^k\|^2 \to 0$ almost surely as $k \to \infty$. -/
theorem arcog_ae_residual_littleO_sq (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) :
    ∀ᵐ ω' ∂μ, Filter.Tendsto
      (fun k : ℕ ↦ ((k : ℝ) + ν) ^ 2 *
        ‖G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
          (fun j ↦ iSeq j ω') k)‖ ^ 2)
      Filter.atTop (nhds 0) := by
  have hνPos : 0 < ν := by linarith
  have hStepShift := arcog_ae_step_shift_littleO x₀ hSamp hG hxStar hβPos hβ hν hω hωβ
  have hAux := arcog_ae_auxVec_littleO x₀ hSamp hG hxStar hβPos hβ hν hω hωβ
  filter_upwards [hStepShift, hAux] with ω' hStepShiftω hAuxω
  set y : ℕ → PiLp 2 E := fun m ↦
    arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') m
  have hAuxShift : Filter.Tendsto
      (fun k : ℕ ↦ ((k : ℝ) + ν) ^ 2 * ‖arcogAuxVec G ω ν (k + 1) (y (k + 1)) (y k)‖ ^ 2)
      Filter.atTop (nhds 0) := by
    refine (hAuxω.comp (Filter.tendsto_add_atTop_nat 1)).congr fun k ↦ ?_
    simp only [Function.comp_apply, arcogPrev_succ, Nat.cast_add, Nat.cast_one]; congr 1; ring
  have hUpper := (hAuxShift.const_mul (8 / ω ^ 2)).add (hStepShiftω.const_mul (8 / ω ^ 2))
  simp only [mul_zero, add_zero] at hUpper
  refine squeeze_zero (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun k ↦ ?_) hUpper
  have hVecEq : (ω * arcogEta ν k) • G (y k) =
      arcogAuxVec G ω ν (k + 1) (y (k + 1)) (y k) - (y (k + 1) - y k) := by
    rw [arcogAuxVec_def, arcogEtaPrev_succ]; abel
  have hEtaSq : ω ^ 2 / 4 ≤ (ω * arcogEta ν k) ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (arcogEta_ge_half hνPos k) hω.le) 2]
  have hNormLe : ‖(ω * arcogEta ν k) • G (y k)‖ ^ 2 ≤
      2 * ‖arcogAuxVec G ω ν (k + 1) (y (k + 1)) (y k)‖ ^ 2 + 2 * ‖y (k + 1) - y k‖ ^ 2 := by
    rw [hVecEq, norm_sub_sq_real]
    linarith [norm_add_sq_real (arcogAuxVec G ω ν (k + 1) (y (k + 1)) (y k)) (y (k + 1) - y k),
      sq_nonneg ‖arcogAuxVec G ω ν (k + 1) (y (k + 1)) (y k) + (y (k + 1) - y k)‖]
  have h1 : (ω ^ 2 / 4) * ‖G (y k)‖ ^ 2 ≤ ‖(ω * arcogEta ν k) • G (y k)‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right hEtaSq (sq_nonneg _)
  have hGLe : ‖G (y k)‖ ^ 2 ≤
      (8 / ω ^ 2) * ‖arcogAuxVec G ω ν (k + 1) (y (k + 1)) (y k)‖ ^ 2 +
        (8 / ω ^ 2) * ‖y (k + 1) - y k‖ ^ 2 := by
    have hMul := mul_le_mul_of_nonneg_left (h1.trans hNormLe) (show (0 : ℝ) ≤
      4 / ω ^ 2 by positivity)
    rw [show (4 / ω ^ 2) * ((ω ^ 2 / 4) * ‖G (y k)‖ ^ 2) = ‖G (y k)‖ ^ 2 by field_simp [hω.ne']]
      at hMul
    exact hMul.trans_eq (by ring)
  have hScaled := mul_le_mul_of_nonneg_left hGLe (sq_nonneg ((k : ℝ) + ν))
  have hStepCoeff : ((k : ℝ) + ν) ^ 2 ≤ ((k : ℝ) + 2 * ν + 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hStepMono := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hStepCoeff (sq_nonneg ‖y (k + 1) - y k‖))
    (show (0 : ℝ) ≤ 8 / ω ^ 2 by positivity)
  linarith

/-- Almost-sure $o(1/k^2)$ convergence of the squared residual:
$k^2 \|G x^k\|^2 \to 0$ almost surely as $k \to \infty$. -/
theorem arcog_ae_residual_k_sq_littleO (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) :
    ∀ᵐ ω' ∂μ, Filter.Tendsto
      (fun k : ℕ ↦ (k : ℝ) ^ 2 *
        ‖G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
          (fun j ↦ iSeq j ω') k)‖ ^ 2)
      Filter.atTop (nhds 0) := by
  filter_upwards [arcog_ae_residual_littleO_sq x₀ hSamp hG hxStar hβPos hβ hν hω hωβ]
    with ω' hω'
  refine squeeze_zero (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun k ↦ ?_) hω'
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg k) (by linarith) 2) (sq_nonneg _)

/-- Almost-sure $o(1/k)$ convergence of the squared residual:
$(k + \nu) \|G x^k\|^2 \to 0$ almost surely as $k \to \infty$. -/
theorem arcog_ae_residual_littleO (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) :
    ∀ᵐ ω' ∂μ, Filter.Tendsto
      (fun k : ℕ ↦ ((k : ℝ) + ν) *
        ‖G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
          (fun j ↦ iSeq j ω') k)‖ ^ 2)
      Filter.atTop (nhds 0) := by
  have hResSq := arcog_ae_residual_littleO_sq x₀ hSamp hG hxStar hβPos hβ hν hω hωβ
  filter_upwards [hResSq] with ω' hω'
  refine squeeze_zero (fun k ↦ mul_nonneg (by positivity) (sq_nonneg _)) (fun k ↦ ?_) hω'
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

end AlmostSureRates

/-! ### Almost-Sure Iterate Convergence to a Random Zero -/

section IterateConvergence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {ℱ : MeasureTheory.Filtration ℕ mΩ}
  {G : PiLp 2 E → PiLp 2 E} {βBar β p : ι → ℝ} {iSeq : ℕ → Ω → ι} {ω ν : ℝ}

omit [Nonempty ι] in
/-- For any fixed zero $z \in \mathrm{zer}(G)$, the ARCOG Lyapunov potential evaluated at $z$
converges almost surely to a finite nonnegative limit under weighted cocoercivity and
$\omega \le 2\beta_i p_i$. -/
theorem arcog_ae_potential_tendsto_at (x₀ z : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hz : G z = 0) (hβ : ∀ i, β i ≤ βBar i) (hν : 1 ≤ ν) (hω : 0 < ω)
    (hωβ : ∀ i, ω ≤ 2 * β i * p i) :
    ∀ᵐ ω' ∂μ, ∃ L ≥ 0,
      Filter.Tendsto
        (fun k ↦ arcogPotential G ω β (arcogT ν k) (arcogEtaPrev ν k) 1 z
          (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k)
          (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k))
        Filter.atTop (nhds L) := by
  have hνPos : 0 < ν := lt_of_lt_of_le zero_lt_one hν
  set x : ℕ → Ω → PiLp 2 E := fun m ω' ↦
    arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') m
  set xP : ℕ → Ω → PiLp 2 E := fun m ω' ↦
    arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') m
  set V : ℕ → Ω → ℝ := fun k ω' ↦
    arcogPotential G ω β (arcogT ν k) (arcogEtaPrev ν k) 1 z (x k ω') (xP k ω')
  have hASM : MeasureTheory.IsAlmostSupermartingale V 0 0 0 ℱ μ := by
    rw [MeasureTheory.isAlmostSupermartingale_iff]
    refine ⟨?_, fun _ ↦ MeasureTheory.stronglyMeasurable_const,
      fun _ ↦ MeasureTheory.stronglyMeasurable_const,
      fun _ ↦ MeasureTheory.stronglyMeasurable_const, ?_, ?_,
      fun _ ↦ Filter.Eventually.of_forall fun _ ↦ le_rfl,
      fun _ ↦ Filter.Eventually.of_forall fun _ ↦ le_rfl,
      fun _ ↦ Filter.Eventually.of_forall fun _ ↦ le_rfl, ?_⟩
    · exact stronglyAdapted_of_arcogPair hSamp G ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
        (fun k st ↦ arcogPotential G ω β (arcogT ν k) (arcogEtaPrev ν k) 1 z st.1 st.2)
    · exact fun k ↦ hSamp.integrable_of_arcogPair G ω (arcogTheta ν) (arcogEta ν)
        (arcogTheta ν) x₀ k
        (fun st ↦ arcogPotential G ω β (arcogT ν k) (arcogEtaPrev ν k) 1 z st.1 st.2)
    · exact fun k ↦ Filter.Eventually.of_forall fun _ ↦
        arcogPotential_nonneg _ _ hG hz hβ hω.le (arcogT_pos hνPos k).le
          (arcogEtaPrev_pos hνPos k).le zero_le_one
    · intro k
      refine (arcog_condExp_potential_le x₀ hSamp hG hz hβ hν hω k).trans
        (Filter.Eventually.of_forall fun ω' ↦ ?_)
      have hDiss1 : 0 ≤ ∑ i : ι,
          (ω * (2 * β i * p i - ω) * ((k : ℝ) + 2 * ν + 2) ^ 2 / (p i * ν ^ 2)) *
            ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2 :=
        Finset.sum_nonneg fun i _ ↦
          mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hω.le (sub_nonneg.mpr (hωβ i)))
            (sq_nonneg _)) (mul_nonneg (hSamp.pos i).le (sq_nonneg _))) (sq_nonneg _)
      have hDiss2 : 0 ≤ (2 * ((k : ℝ) + ν + 1) / ν) * ‖x k ω' - xP k ω'‖ ^ 2 := by positivity
      dsimp only [V, x, xP, Pi.zero_apply]; linarith
  exact (hASM.ae_summable_and_exists_tendsto
    (Filter.Eventually.of_forall fun _ ↦ summable_zero)
    (Filter.Eventually.of_forall fun _ ↦ summable_zero)).2

/-- **Almost-sure convergence lemma** ( and
): in arbitrary Hilbert block spaces (without finite
dimensionality), for any zero $x^\star \in \mathrm{zer}(G)$, almost surely all five weighted
summability and $o(1/k^2)$ bounds hold and $\lim_{k \to \infty} \|x^k - x^\star\|^2$ exists. -/
theorem arcog_ae_convergence_lemma {xStar : PiLp 2 E} (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) :
    ∀ᵐ ω' ∂μ,
      Summable (fun k : ℕ ↦ (2 * (k : ℝ) + ν + 1) *
        ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k -
          arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ ((k : ℝ) + 2 * ν + 2) ^ 2 *
        ‖arcogEta ν k • G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k) -
          arcogTheta ν k • G (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k)‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ ((k : ℝ) + ν + 1) *
        ‖G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
          (fun j ↦ iSeq j ω') k)‖ ^ 2) ∧
      Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 *
        ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') (k + 1) -
          arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k‖ ^ 2) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 *
        ‖G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
          (fun j ↦ iSeq j ω') k)‖ ^ 2) Filter.atTop (nhds 0) ∧
      ∃ L : ℝ, 0 ≤ L ∧ Filter.Tendsto (fun k ↦
        ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k -
          xStar‖ ^ 2) Filter.atTop (nhds L) := by
  have hνPos : 0 < ν := by linarith
  have hS1 := arcog_ae_summable_step x₀ hSamp hG hxStar hβPos hβ (show (1 : ℝ) ≤ ν by linarith) hω
    (fun i ↦ (hωβ i).le)
  have hS2 := arcog_ae_summable_diff_G x₀ hSamp hG hxStar hβPos hβ (show (1 : ℝ) ≤ ν by linarith)
    hω hωβ
  have hS3 := arcog_ae_summable_residual x₀ hSamp hG hxStar hβPos hβ hν hω hωβ
  have hK1 := arcog_ae_step_k_sq_littleO x₀ hSamp hG hxStar hβPos hβ hν hω hωβ
  have hK2 := arcog_ae_residual_k_sq_littleO x₀ hSamp hG hxStar hβPos hβ hν hω hωβ
  have hPot := arcog_ae_potential_tendsto_at x₀ xStar hSamp hG hxStar hβ
    (show (1 : ℝ) ≤ ν by linarith) hω (fun i ↦ (hωβ i).le)
  have hStep := arcog_ae_step_littleO x₀ hSamp hG hxStar hβPos hβ hν hω hωβ
  have hRes := arcog_ae_residual_littleO_sq x₀ hSamp hG hxStar hβPos hβ hν hω hωβ
  filter_upwards [hS1, hS2, hS3, hK1, hK2, hPot, hStep, hRes] with
    ω' h1 h2 h3 h4 h5 ⟨L, hL0, hPotω⟩ hStepω hResω
  obtain ⟨R, -, hRBound⟩ := det_bound_of_potential hG hβ hνPos hω hxStar hPotω
  obtain ⟨hStepSqLim, hStepNormLim, hResPrevNormLim, hResPrevLinLim, _⟩ :=
    det_aux_limits hν (fun k ↦ arcogPrev_succ _ _ _ _ _ _ _ _ k) hStepω hResω
  have hDistLim := det_norm_sub_sq_tendsto_of_potential hνPos hω
    (fun k ↦ arcogPrev_succ _ _ _ _ _ _ _ _ k) hRBound hStepSqLim hStepNormLim
    hResPrevNormLim hResPrevLinLim hPotω
  exact ⟨h1, h2, h3, h4, h5, L / 2, by positivity, hDistLim⟩

/-- Almost-sure convergence of the ARCOG iterates $\{x^k\}$ to a random zero in $\mathrm{zer}(G)$
in finite-dimensional Euclidean block spaces. -/
theorem arcog_ae_tendsto_zeroSet [∀ i, FiniteDimensional ℝ (E i)] {xStar : PiLp 2 E}
    (x₀ : PiLp 2 E) (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) :
    ∀ᵐ ω' ∂μ, ∃ z : PiLp 2 E, G z = 0 ∧
      Filter.Tendsto
        (fun k ↦ arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
          (fun j ↦ iSeq j ω') k)
        Filter.atTop (nhds z) := by
  let Z : Set (PiLp 2 E) := {z | G z = 0}
  obtain ⟨D, hDCount, hDSub, hDense⟩ := TopologicalSpace.exists_countable_dense_subset Z
  have hDNonempty : D.Nonempty := closure_nonempty_iff.mp ⟨xStar, hDense hxStar⟩
  have hPotAll : ∀ᵐ ω' ∂μ, ∀ z ∈ D, ∃ L ≥ 0, Filter.Tendsto
      (fun k ↦ arcogPotential G ω β (arcogT ν k) (arcogEtaPrev ν k) 1 z
        (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k)
        (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k))
      Filter.atTop (nhds L) := (MeasureTheory.ae_ball_iff hDCount).mpr fun z hz ↦
    arcog_ae_potential_tendsto_at x₀ z hSamp hG (hDSub hz) hβ (by linarith) hω (fun i ↦ (hωβ i).le)
  have hStep := arcog_ae_step_littleO x₀ hSamp hG hxStar hβPos hβ hν hω hωβ
  have hRes := arcog_ae_residual_littleO_sq x₀ hSamp hG hxStar hβPos hβ hν hω hωβ
  filter_upwards [hPotAll, hStep, hRes] with ω' hPotω hStepω hResω
  exact deterministic_iterate_convergence hG (fun i ↦ (hβPos i).trans_le (hβ i)) hβ hν hω
    (fun k ↦ arcogPrev_succ _ _ _ _ _ _ _ _ k) hDSub hDense hDNonempty hPotω hStepω hResω

/-- **Almost-sure convergence for ARCOG under weighted cocoercivity**: bundles all five
almost-sure conclusions of (iii) —
$\sum_{k=0}^\infty (k + \nu + 2) \|x^{k+1} - x^k\|^2 < \infty$,
$\sum_{k=0}^\infty (k + \nu + 1) \|G x^k\|^2 < \infty$,
$k^2 \|x^{k+1} - x^k\|^2 \to 0$, $k^2 \|G x^k\|^2 \to 0$, and almost-sure convergence of $\{x^k\}$
to a random element of $\mathrm{zer}(G)$ — for all $0 < \beta_i \le \bar{\beta}_i$, $\nu > 3$,
and $0 < \omega < 2 \beta_i p_i$. -/
theorem arcog_almost_sure_convergence [∀ i, FiniteDimensional ℝ (E i)] {xStar : PiLp 2 E}
    (x₀ : PiLp 2 E) (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) :
    (∀ᵐ ω' ∂μ, Summable (fun k : ℕ ↦ ((k : ℝ) + ν + 2) *
      ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') (k + 1) -
        arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
          (fun j ↦ iSeq j ω') k‖ ^ 2)) ∧
    (∀ᵐ ω' ∂μ, Summable (fun k : ℕ ↦ ((k : ℝ) + ν + 1) *
      ‖G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
        (fun j ↦ iSeq j ω') k)‖ ^ 2)) ∧
    (∀ᵐ ω' ∂μ, Filter.Tendsto
      (fun k : ℕ ↦ (k : ℝ) ^ 2 *
        ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') (k + 1) -
          arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k‖ ^ 2)
      Filter.atTop (nhds 0)) ∧
    (∀ᵐ ω' ∂μ, Filter.Tendsto
      (fun k : ℕ ↦ (k : ℝ) ^ 2 *
        ‖G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
          (fun j ↦ iSeq j ω') k)‖ ^ 2)
      Filter.atTop (nhds 0)) ∧
    (∀ᵐ ω' ∂μ, ∃ z : PiLp 2 E, G z = 0 ∧
      Filter.Tendsto
        (fun k ↦ arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
          (fun j ↦ iSeq j ω') k)
        Filter.atTop (nhds z)) :=
  ⟨arcog_ae_summable_step_shift x₀ hSamp hG hxStar hβPos hβ hν hω hωβ,
    arcog_ae_summable_residual x₀ hSamp hG hxStar hβPos hβ hν hω hωβ,
    arcog_ae_step_k_sq_littleO x₀ hSamp hG hxStar hβPos hβ hν hω hωβ,
    arcog_ae_residual_k_sq_littleO x₀ hSamp hG hxStar hβPos hβ hν hω hωβ,
    arcog_ae_tendsto_zeroSet x₀ hSamp hG hxStar hβPos hβ hν hω hωβ⟩

/-- **Almost-sure convergence for ARCOG under block-coordinate-wise cocoercivity**: direct
specialization of `arcog_almost_sure_convergence` to `IsBlockCocoercive G βBar`, bundling all
five almost-sure conclusions of (iii). -/
theorem arcog_almost_sure_convergence_of_blockCocoercive [∀ i, FiniteDimensional ℝ (E i)]
    {xStar : PiLp 2 E} (x₀ : PiLp 2 E) (hSamp : IsBlockSampling p iSeq ℱ μ)
    (hG : IsBlockCocoercive G βBar) (hxStar : G xStar = 0)
    (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i) (hν : 3 < ν) (hω : 0 < ω)
    (hωβ : ∀ i, ω < 2 * β i * p i) :
    (∀ᵐ ω' ∂μ, Summable (fun k : ℕ ↦ ((k : ℝ) + ν + 2) *
      ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') (k + 1) -
        arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
          (fun j ↦ iSeq j ω') k‖ ^ 2)) ∧
    (∀ᵐ ω' ∂μ, Summable (fun k : ℕ ↦ ((k : ℝ) + ν + 1) *
      ‖G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
        (fun j ↦ iSeq j ω') k)‖ ^ 2)) ∧
    (∀ᵐ ω' ∂μ, Filter.Tendsto
      (fun k : ℕ ↦ (k : ℝ) ^ 2 *
        ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') (k + 1) -
          arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k‖ ^ 2)
      Filter.atTop (nhds 0)) ∧
    (∀ᵐ ω' ∂μ, Filter.Tendsto
      (fun k : ℕ ↦ (k : ℝ) ^ 2 *
        ‖G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
          (fun j ↦ iSeq j ω') k)‖ ^ 2)
      Filter.atTop (nhds 0)) ∧
    (∀ᵐ ω' ∂μ, ∃ z : PiLp 2 E, G z = 0 ∧
      Filter.Tendsto
        (fun k ↦ arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
          (fun j ↦ iSeq j ω') k)
        Filter.atTop (nhds z)) :=
  arcog_almost_sure_convergence x₀ hSamp hG.isWeightedCocoercive hxStar hβPos hβ hν hω hωβ

end IterateConvergence

/-! ### Explicit Rate Dependence and Nonexpansive Fixed-Point Application -/

section Remarks

/-- **Uniform-block ARCOG constant evaluation and rate dependence on $n$ and $\beta$**: under
uniform sampling $p_i = 1/n$, uniform cocoercivity weight
$\beta_i = \bar{\beta}_i = \beta > 0$, $\nu = 4$, and $\omega = \beta / n$, the repaired constants
satisfy $C_0 \le 100$ (independent of $n, \beta$), $C_1 \le 1056 n^2 / \beta^2$, and
$C_2 \le 1088 n / \beta$, yielding an $(n, \beta)$-independent $\mathcal{O}(1/k^2)$ step rate
and an $\mathcal{O}(n^2 / (\beta^2 k^2))$ expected squared-residual rate. -/
theorem arcog_uniform_rates
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ : MeasureTheory.Filtration ℕ mΩ}
    {G : PiLp 2 E → PiLp 2 E} {iSeq : ℕ → Ω → ι} {xStar : PiLp 2 E} {β : ℝ}
    (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) iSeq ℱ μ)
    (hG : IsWeightedCocoercive G (fun _ : ι ↦ β))
    (hxStar : G xStar = 0) (hβ : 0 < β) :
    let n : ℝ := (Fintype.card ι : ℝ)
    let p : ι → ℝ := fun _ ↦ n⁻¹
    let βVec : ι → ℝ := fun _ ↦ β
    let ω : ℝ := β / n
    (0 < ω ∧ ∀ i, ω < 2 * βVec i * p i) ∧
      (arcogLambda0 βVec = β⁻¹ ∧
        arcogLambda1 p βVec ω = β ∧
        arcogLambda2 p βVec ω = (n - 1) / β ∧
        arcogLambda3 p βVec ω = β / n) ∧
      (arcogC0 p βVec βVec ω 4 = (320 * n ^ 2 + 192 * n - 119) / (4 * n ^ 2) ∧
        arcogC0 p βVec βVec ω 4 ≤ 100) ∧
      (arcogC1 p βVec βVec ω 4 = (656 * n ^ 2 + 400 * n - 238) / β ^ 2 ∧
        arcogC1 p βVec βVec ω 4 ≤ 1056 * n ^ 2 / β ^ 2) ∧
      (arcogC2 p βVec βVec ω 4 = (672 * n ^ 2 + 416 * n - 238) / (β * n) ∧
        arcogC2 p βVec βVec ω 4 ≤ 1088 * n / β) ∧
      (∀ k : ℕ,
        ∫ ω', ‖arcogSeq G p ω (arcogTheta 4) (arcogEta 4) (arcogTheta 4) x₀
              (fun j ↦ iSeq j ω') (k + 1) -
            arcogSeq G p ω (arcogTheta 4) (arcogEta 4) (arcogTheta 4) x₀
              (fun j ↦ iSeq j ω') k‖ ^ 2 ∂μ ≤
          2176 / ((k : ℝ) + 10) ^ 2 * ‖x₀ - xStar‖ ^ 2) ∧
      (∀ k : ℕ,
        ∫ ω', ‖G (arcogSeq G p ω (arcogTheta 4) (arcogEta 4) (arcogTheta 4) x₀
            (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ ≤
          18208 * n ^ 2 / (β ^ 2 * ((k : ℝ) + 4) ^ 2) * ‖x₀ - xStar‖ ^ 2) := by
  let n : ℝ := (Fintype.card ι : ℝ)
  let p : ι → ℝ := fun _ ↦ n⁻¹
  let βVec : ι → ℝ := fun _ ↦ β
  let ω : ℝ := β / n
  have hnPos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hωPos : 0 < ω := div_pos hβ hnPos
  have hωβ : ∀ i : ι, ω < 2 * βVec i * p i := fun _ ↦ by
    dsimp only [ω, βVec, p]; rw [show 2 * β * n⁻¹ = 2 * (β / n) by ring]; linarith
  have hDiff : ∀ i : ι, 2 * βVec i * p i - ω = β / n := fun _ ↦ by dsimp only [ω, βVec, p]; ring
  have hL0 : arcogLambda0 βVec = β⁻¹ :=
    (arcogLambda0_def βVec).trans (Finset.sup'_const Finset.univ_nonempty β⁻¹)
  have hL1 : arcogLambda1 p βVec ω = β := by
    have hfun : (fun i : ι ↦ (2 * βVec i * p i - ω) / p i) = fun _ : ι ↦ β := by
      ext i; rw [hDiff i]; dsimp only [p]; field_simp [hnPos.ne']
    rw [arcogLambda1_def, hfun, Finset.inf'_const]
  have hL2 : arcogLambda2 p βVec ω = (n - 1) / β := by
    have hfun : (fun i : ι ↦ (1 - p i) / (2 * βVec i * p i - ω)) = fun _ : ι ↦ (n - 1) / β := by
      ext i; rw [hDiff i]; dsimp only [p]; field_simp [hnPos.ne', hβ.ne']
    rw [arcogLambda2_def, hfun, Finset.sup'_const]
  have hL3 : arcogLambda3 p βVec ω = β / n := by
    rw [arcogLambda3_def, show (fun i : ι ↦ 2 * βVec i * p i - ω) = fun _ ↦ β / n from funext hDiff,
      Finset.inf'_const]
  have hC0Eq : arcogC0 p βVec βVec ω 4 = (320 * n ^ 2 + 192 * n - 119) / (4 * n ^ 2) := by
    rw [arcogC0_def, hL0, hL2]; dsimp only [ω]; field_simp [hnPos.ne', hβ.ne']; ring
  have hC0Le : arcogC0 p βVec βVec ω 4 ≤ 100 := by
    rw [hC0Eq, div_le_iff₀ (show (0 : ℝ) < 4 * n ^ 2 by positivity)]
    linarith [show (0 : ℝ) ≤ (20 * n - 24) ^ 2 + 19 by positivity]
  have hC1Eq : arcogC1 p βVec βVec ω 4 = (656 * n ^ 2 + 400 * n - 238) / β ^ 2 := by
    rw [arcogC1_def, hC0Eq, hL0]; dsimp only [ω]; field_simp [hnPos.ne', hβ.ne']; ring
  have hC1Le : arcogC1 p βVec βVec ω 4 ≤ 1056 * n ^ 2 / β ^ 2 := by
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr Fintype.card_pos
    rw [hC1Eq]; exact div_le_div_of_nonneg_right (by linarith [show n ≤ n ^ 2 by nlinarith])
      (sq_nonneg β)
  have hC2Eq : arcogC2 p βVec βVec ω 4 = (672 * n ^ 2 + 416 * n - 238) / (β * n) := by
    rw [arcogC2_def, hL0, hL3, hC1Eq]; dsimp only [ω]; field_simp [hnPos.ne', hβ.ne']; ring
  have hC2Le : arcogC2 p βVec βVec ω 4 ≤ 1088 * n / β := by
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr Fintype.card_pos
    rw [hC2Eq, show 1088 * n / β = (1088 * n ^ 2) / (β * n) by field_simp [hnPos.ne', hβ.ne']]
    exact div_le_div_of_nonneg_right (by linarith [show n ≤ n ^ 2 by nlinarith])
      (mul_pos hβ hnPos).le
  have h2ωC2 : 2 * ω * arcogC2 p βVec βVec ω 4 ≤ 2176 := by
    have hmul := mul_le_mul_of_nonneg_left hC2Le (show 0 ≤ 2 * ω by linarith)
    have heq : 2 * ω * (1088 * n / β) = 2176 := by
      dsimp only [ω]; field_simp [hnPos.ne', hβ.ne']; norm_num
    linarith
  have hStep : ∀ k : ℕ,
      ∫ ω', ‖arcogSeq G p ω (arcogTheta 4) (arcogEta 4) (arcogTheta 4) x₀
            (fun j ↦ iSeq j ω') (k + 1) -
          arcogSeq G p ω (arcogTheta 4) (arcogEta 4) (arcogTheta 4) x₀
            (fun j ↦ iSeq j ω') k‖ ^ 2 ∂μ ≤
        2176 / ((k : ℝ) + 10) ^ 2 * ‖x₀ - xStar‖ ^ 2 := fun k ↦ by
    have hBase := arcog_rate_step_bigO x₀ hSamp hG hxStar (fun _ ↦ hβ) (fun _ ↦ le_rfl)
      (by norm_num : (3 : ℝ) < 4) hωPos hωβ k
    have hCoeff : 2 * ω * arcogC2 p βVec βVec ω 4 / ((k : ℝ) + 2 * (4 : ℝ) + 2) ^ 2 ≤
        2176 / ((k : ℝ) + 10) ^ 2 := by
      rw [show (k : ℝ) + 2 * (4 : ℝ) + 2 = (k : ℝ) + 10 by ring]
      exact div_le_div_of_nonneg_right h2ωC2 (sq_nonneg _)
    exact hBase.trans (mul_le_mul_of_nonneg_right hCoeff (sq_nonneg _))
  have hRes : ∀ k : ℕ,
      ∫ ω', ‖G (arcogSeq G p ω (arcogTheta 4) (arcogEta 4) (arcogTheta 4) x₀
          (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ ≤
        18208 * n ^ 2 / (β ^ 2 * ((k : ℝ) + 4) ^ 2) * ‖x₀ - xStar‖ ^ 2 := fun k ↦ by
    have hBase := arcog_rate_residual_bigO x₀ hSamp hG hxStar (fun _ ↦ hβ) (fun _ ↦ le_rfl)
      (by norm_num : (3 : ℝ) < 4) hωPos hωβ k
    have hNum : 8 * (arcogC0 p βVec βVec ω 4 + 2 * ω * arcogC2 p βVec βVec ω 4) ≤ 18208 := by
      linarith
    have hDen : ω ^ 2 * ((k : ℝ) + 4) ^ 2 = (β ^ 2 * ((k : ℝ) + 4) ^ 2) / n ^ 2 := by
      dsimp only [ω]; field_simp [hnPos.ne']
    have hDiv : 8 * (arcogC0 p βVec βVec ω 4 + 2 * ω * arcogC2 p βVec βVec ω 4) /
          (ω ^ 2 * ((k : ℝ) + 4) ^ 2) ≤ 18208 * n ^ 2 / (β ^ 2 * ((k : ℝ) + 4) ^ 2) := by
      rw [hDen, div_div_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hNum (sq_nonneg n))
        (by positivity)
    exact hBase.trans (mul_le_mul_of_nonneg_right hDiv (sq_nonneg _))
  exact ⟨⟨hωPos, hωβ⟩, ⟨hL0, hL1, hL2, hL3⟩, ⟨hC0Eq, hC0Le⟩, ⟨hC1Eq, hC1Le⟩,
    ⟨hC2Eq, hC2Le⟩, hStep, hRes⟩

/-- Validity of the inverse-$\beta$ equalized sampling distribution
$p_i = (\beta_i \sum_j \beta_j^{-1})^{-1}$ with $\omega = (\sum_j \beta_j^{-1})^{-1}$ and
$\nu = 7/2$ suggested following . -/
theorem arcog_inverseBeta_sampling_valid {ι : Type*} [Fintype ι] [Nonempty ι]
    {β : ι → ℝ} (hβ : ∀ i, 0 < β i) :
    let S : ℝ := ∑ j : ι, (β j)⁻¹
    let p : ι → ℝ := fun i ↦ (β i * S)⁻¹
    let ω : ℝ := S⁻¹
    (0 < S) ∧ (∀ i, 0 < p i) ∧ (∑ i : ι, p i = 1) ∧
      ((3 : ℝ) < (7 / 2 : ℝ)) ∧ (0 < ω) ∧ (∀ i, ω < 2 * β i * p i) := by
  let S : ℝ := ∑ j : ι, (β j)⁻¹
  have hS : 0 < S := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact lt_of_lt_of_le (inv_pos.mpr (hβ i₀))
      (Finset.single_le_sum (fun j _ ↦ inv_nonneg.mpr (hβ j).le) (Finset.mem_univ i₀))
  have hp : ∀ i : ι, 0 < (β i * S)⁻¹ := fun i ↦ inv_pos.mpr (mul_pos (hβ i) hS)
  have hpSum : ∑ i : ι, (β i * S)⁻¹ = 1 := by
    simp_rw [fun i ↦ mul_inv (β i) S, ← Finset.sum_mul]; exact mul_inv_cancel₀ hS.ne'
  have hωβ : ∀ i : ι, S⁻¹ < 2 * β i * (β i * S)⁻¹ := fun i ↦ by
    rw [show 2 * β i * (β i * S)⁻¹ = 2 * S⁻¹ by field_simp [(hβ i).ne', hS.ne']]
    linarith [inv_pos.mpr hS]
  exact ⟨hS, hp, hpSum, by norm_num, inv_pos.mpr hS, hωβ⟩

/-- **Last-iterate $\mathcal{O}(1/k^2)$ and $o(1/k^2)$ rates for ARCOG applied to fixed-point
problems**: if $T$ is nonexpansive (`LipschitzWith 1 T`) with fixed
point $x^\star = T x^\star$, then $G = I - T$ is $(1/2)$-cocoercive, so ARCOG with $0 < \beta \le
1/2$, $\nu > 3$, and $0 < \omega < 2\beta p_i$ achieves both $\mathcal{O}(1/k^2)$ and
$o(1/k^2)$ convergence rates on $\mathbb{E}[\|x^{k+1} - x^k\|^2]$ and
$\mathbb{E}[\|x^k - T x^k\|^2]$. -/
theorem arcog_fixedPoint_rates
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ : MeasureTheory.Filtration ℕ mΩ}
    {T : PiLp 2 E → PiLp 2 E} {p : ι → ℝ} {iSeq : ℕ → Ω → ι} {xStar : PiLp 2 E}
    {β ω ν : ℝ} (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hT : LipschitzWith 1 T)
    (hxStar : Function.IsFixedPt T xStar) (hβPos : 0 < β) (hβLe : β ≤ 1 / 2)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β * p i) :
    (∀ k : ℕ,
      ∫ ω', ‖arcogSeq (fun x ↦ x - T x) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') (k + 1) -
          arcogSeq (fun x ↦ x - T x) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k‖ ^ 2 ∂μ ≤
        2 * ω * arcogC2 p (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ β) ω ν / ((k : ℝ) + 2 * ν + 2) ^ 2 *
          ‖x₀ - xStar‖ ^ 2) ∧
    (∀ k : ℕ,
      ∫ ω', ‖(fun x ↦ x - T x) (arcogSeq (fun x ↦ x - T x) p ω (arcogTheta ν) (arcogEta ν)
          (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ ≤
        8 * (arcogC0 p (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ β) ω ν +
            2 * ω * arcogC2 p (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ β) ω ν) /
          (ω ^ 2 * ((k : ℝ) + ν) ^ 2) * ‖x₀ - xStar‖ ^ 2) ∧
    Filter.Tendsto
      (fun k : ℕ ↦ ((k : ℝ) + 2 * ν + 2) ^ 2 *
        ∫ ω', ‖arcogSeq (fun x ↦ x - T x) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') (k + 1) -
          arcogSeq (fun x ↦ x - T x) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k‖ ^ 2 ∂μ)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun k : ℕ ↦ ((k : ℝ) + ν + 1) ^ 2 *
        ∫ ω', ‖(fun x ↦ x - T x) (arcogSeq (fun x ↦ x - T x) p ω (arcogTheta ν) (arcogEta ν)
          (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ)
      Filter.atTop (nhds 0) := by
  have hG0 : (fun x ↦ x - T x) xStar = 0 := sub_eq_zero.mpr hxStar.eq.symm
  have hGW : IsWeightedCocoercive (fun x ↦ x - T x) (fun _ : ι ↦ (1 / 2 : ℝ)) :=
    isWeightedCocoercive_const_iff_isCocoercive.mpr (isCocoercive_half_sub_of_lipschitzWith_one hT)
  refine ⟨fun k ↦ arcog_rate_step_bigO (G := fun x ↦ x - T x) (βBar := fun _ ↦ (1 / 2 : ℝ))
      (β := fun _ ↦ β) x₀ hSamp hGW hG0 (fun _ ↦ hβPos) (fun _ ↦ hβLe) hν hω hωβ k,
    fun k ↦ arcog_rate_residual_bigO (G := fun x ↦ x - T x) (βBar := fun _ ↦ (1 / 2 : ℝ))
      (β := fun _ ↦ β) x₀ hSamp hGW hG0 (fun _ ↦ hβPos) (fun _ ↦ hβLe) hν hω hωβ k,
    arcog_rate_step_littleO (G := fun x ↦ x - T x) (βBar := fun _ ↦ (1 / 2 : ℝ))
      (β := fun _ ↦ β) x₀ hSamp hGW hG0 (fun _ ↦ hβPos) (fun _ ↦ hβLe) hν hω hωβ,
    arcog_rate_residual_littleO (G := fun x ↦ x - T x) (βBar := fun _ ↦ (1 / 2 : ℝ))
      (β := fun _ ↦ β) x₀ hSamp hGW hG0 (fun _ ↦ hβPos) (fun _ ↦ hβLe) hν hω hωβ⟩

/-- **Almost-sure fixed-point convergence of ARCOG**: in
finite-dimensional Euclidean block spaces, if $T$ is nonexpansive with a fixed point and
$0 < \beta \le 1/2$, $\nu > 3$, $0 < \omega < 2\beta p_i$, then ARCOG applied to $G = I - T$
satisfies all five almost-sure convergence conclusions and converges almost surely to a fixed point
of $T$. -/
theorem arcog_fixedPoint_almost_sure
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ : MeasureTheory.Filtration ℕ mΩ}
    {T : PiLp 2 E → PiLp 2 E} {p : ι → ℝ} {iSeq : ℕ → Ω → ι} {xStar : PiLp 2 E}
    {β ω ν : ℝ} (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hT : LipschitzWith 1 T)
    (hxStar : Function.IsFixedPt T xStar) (hβPos : 0 < β) (hβLe : β ≤ 1 / 2)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β * p i) :
    (∀ᵐ ω' ∂μ, Summable (fun k : ℕ ↦ ((k : ℝ) + ν + 2) *
      ‖arcogSeq (fun x ↦ x - T x) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
          (fun j ↦ iSeq j ω') (k + 1) -
        arcogSeq (fun x ↦ x - T x) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
          (fun j ↦ iSeq j ω') k‖ ^ 2)) ∧
    (∀ᵐ ω' ∂μ, Summable (fun k : ℕ ↦ ((k : ℝ) + ν + 1) *
      ‖(fun x ↦ x - T x) (arcogSeq (fun x ↦ x - T x) p ω (arcogTheta ν) (arcogEta ν)
        (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k)‖ ^ 2)) ∧
    (∀ᵐ ω' ∂μ, Filter.Tendsto
      (fun k : ℕ ↦ (k : ℝ) ^ 2 *
        ‖arcogSeq (fun x ↦ x - T x) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') (k + 1) -
          arcogSeq (fun x ↦ x - T x) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k‖ ^ 2)
      Filter.atTop (nhds 0)) ∧
    (∀ᵐ ω' ∂μ, Filter.Tendsto
      (fun k : ℕ ↦ (k : ℝ) ^ 2 *
        ‖(fun x ↦ x - T x) (arcogSeq (fun x ↦ x - T x) p ω (arcogTheta ν) (arcogEta ν)
          (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k)‖ ^ 2)
      Filter.atTop (nhds 0)) ∧
    (∀ᵐ ω' ∂μ, ∃ z : PiLp 2 E, Function.IsFixedPt T z ∧
      Filter.Tendsto
        (fun k ↦ arcogSeq (fun x ↦ x - T x) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
          (fun j ↦ iSeq j ω') k)
        Filter.atTop (nhds z)) := by
  have hG0 : (fun x ↦ x - T x) xStar = 0 := sub_eq_zero.mpr hxStar.eq.symm
  have hGW : IsWeightedCocoercive (fun x ↦ x - T x) (fun _ : ι ↦ (1 / 2 : ℝ)) :=
    isWeightedCocoercive_const_iff_isCocoercive.mpr (isCocoercive_half_sub_of_lipschitzWith_one hT)
  have hAS := arcog_almost_sure_convergence (β := fun _ ↦ β) x₀ hSamp hGW hG0 (fun _ ↦ hβPos)
    (fun _ ↦ hβLe) hν hω hωβ
  refine ⟨hAS.1, hAS.2.1, hAS.2.2.1, hAS.2.2.2.1, ?_⟩
  filter_upwards [hAS.2.2.2.2] with ω' ⟨z, hz0, hLim⟩
  exact ⟨z, (sub_eq_zero.mp hz0).symm, hLim⟩

end Remarks

end Papers.arxiv_2301_03113
