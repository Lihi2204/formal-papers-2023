module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Stępień, "Adaptive step-size control
   for global approximation of SDEs driven by countably dimensional Wiener process",
   arXiv:2303.13171 (v1), https://arxiv.org/abs/2303.13171. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13171.ProcessL2Norm
public import Papers.arxiv_2303_13171.BridgeIndependence

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Integration

/-!
# Brownian Bridge Conditional-Expectation Projection Identities

This module formalizes the exact conditional-expectation projection error and $L^2(\Omega \times
[0, T])$ orthogonality (`\label{eq:euler_minus_cond}` and `\label{eq:conditional_error}`) of Łukasz
Stępień, *Adaptive step-size control for global approximation of SDEs driven by countably
dimensional Wiener process* (`arXiv:2303.13171`, submitted 2023-03-23) under standard Lean axioms:

1. **Exact conditional projection error (`l2ProcessNormSq_gridEulerDiff_sub_cond`)**: proves
   $\|\tilde{B} - \mathbb{E}[\tilde{B} \mid \mathcal{N}_{M, k}(W)]\|_2^2 =
   \frac{1}{6} \sum_{j=0}^{k-1} \|\sigma^M(t_j)\|_{\ell^2}^2 (t_{j+1} - t_j)^2$.
2. **$L^2$ orthogonality (`l2ProcessNormSq_gridEulerDiff_sub_measurable_ge`)**: proves that among
   all square-integrable processes measurable with respect to `gridWienerVec W M k t_grid`,
   `gridCondEulerDiff` uniquely minimizes the global $L^2(\Omega \times [0, T])$ error against
   `gridEulerDiff`.

## Main declarations

* `Papers.arxiv_2303_13171.l2ProcessNormSq_gridEulerDiff_sub_cond`,
  `Papers.arxiv_2303_13171.l2ProcessNormSq_gridEulerDiff_sub_measurable_ge`.

## Source correspondence

* `main.tex` (`arXiv:2303.13171`, submitted 2023-03-23):
  * Section 3: `l2ProcessNormSq_gridEulerDiff_sub_cond`,
    `l2ProcessNormSq_gridEulerDiff_sub_measurable_ge`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_13171

section BridgeProjectionIdentities

private lemma continuous_finset_sum_aux {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_finset_sum_aux {ι : Type*}
    (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have heq : (fun t ↦ ∑ i ∈ insert x s, f i t) = fun t ↦ f x t + ∑ i ∈ s, f i t := by
      ext t; simp [Finset.sum_insert hx]
    rw [heq]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum_aux {ι : Type*}
    (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, (∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have heq : (fun t ↦ ∑ i ∈ insert x s, f i t) = fun t ↦ f x t + ∑ i ∈ s, f i t := by
      ext t; simp [Finset.sum_insert hx]
    have hsum_int : IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b :=
      intervalIntegrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [heq, intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s)) hsum_int,
      Finset.sum_insert hx, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have heq : (fun a ↦ ∑ i ∈ insert x s, f i a) = fun a ↦ f x a + ∑ i ∈ s, f i a := by
      ext a; simp [Finset.sum_insert hx]
    rw [heq]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have heq : (fun a ↦ ∑ i ∈ insert x s, f i a) = fun a ↦ f x a + ∑ i ∈ s, f i a := by
      ext a; simp [Finset.sum_insert hx]
    have hsum_int : Integrable (fun a ↦ ∑ i ∈ s, f i a) μ :=
      integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [heq, integral_add (hf x (Finset.mem_insert_self x s)) hsum_int, Finset.sum_insert hx,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Exact conditional projection error (`\label{eq:euler_minus_cond}` and
`\label{eq:conditional_error}`)**: on any partition `0 = t_grid 0 < t_grid 1 < ... < t_grid k = T`,
`‖gridEulerDiff - gridCondEulerDiff‖₂²` equals
`(1 / 6) * ∑ j < k, ‖projL2 M (σ (t_grid j))‖² * (t_{j+1} - t_j)²`. -/
theorem l2ProcessNormSq_gridEulerDiff_sub_cond {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) (M k : ℕ) {T : ℝ} {t_grid : ℕ → ℝ}
    (ht0 : t_grid 0 = 0) (htk : t_grid k = T)
    (ht_strict : StrictMonoOn t_grid (Set.Iic k)) (σ : ℝ → SeqL2) :
    l2ProcessNormSq P T
      (fun t ω ↦ gridEulerDiff W M k t_grid σ t ω - gridCondEulerDiff W M k t_grid σ t ω) =
      (1 / 6 : ℝ) * ∑ j ∈ range k,
        ‖projL2 M (σ (t_grid j))‖ ^ 2 * (t_grid (j + 1) - t_grid j) ^ 2 := by
  have := hW.isProbabilityMeasure
  have ht0_nn : 0 ≤ t_grid 0 := by rw [ht0]
  let h : ℕ → ℝ≥0 := fun j ↦
    ⟨max 0 (t_grid (j + 1) - t_grid j), le_max_left _ _⟩
  let W_shift : ℕ → ℕ → ℝ≥0 → Ω → ℝ := fun j m s ω ↦
    W m ((t_grid j).toNNReal + s) ω - W m (t_grid j).toNNReal ω
  have hh_eq (j : ℕ) (hj : j < k) :
      h j = (⟨t_grid (j + 1) - t_grid j,
        sub_nonneg.mpr
          (ht_strict.monotoneOn hj.le (Nat.succ_le_of_lt hj) (Nat.le_succ j))⟩ : ℝ≥0) := by
    apply NNReal.coe_injective
    exact max_eq_right (sub_nonneg.mpr (ht_strict.monotoneOn hj.le (Nat.succ_le_of_lt hj)
      (Nat.le_succ j)))
  have hh_pos (j : ℕ) (hj : j < k) : 0 < h j := by
    rw [hh_eq j hj]
    exact NNReal.coe_pos.mp (sub_pos.mpr (ht_strict hj.le (Nat.succ_le_of_lt hj)
      (Nat.lt_succ_self j)))
  have hW_shift_bm (j m : ℕ) : IsPreBrownianReal (W_shift j m) P :=
    (hW.isBrownianReal m).toIsPreBrownianReal.shift (t_grid j).toNNReal
  have hbridge_cont (j m : ℕ) (ω : Ω) :
      Continuous (fun s : ℝ≥0 ↦ brownianBridge (h j) (W_shift j m) s ω) := by
    rcases eq_or_lt_of_le (zero_le (a := h j)) with h0 | hpos
    · have heq : (fun s : ℝ≥0 ↦ brownianBridge (h j) (W_shift j m) s ω) = fun _ ↦ (0 : ℝ) := by
        ext s; rw [← h0, brownianBridge_zero_horizon]
      rw [heq]; exact continuous_const
    · have heq : (fun s : ℝ≥0 ↦ brownianBridge (h j) (W_shift j m) s ω) =
          fun s ↦ W_shift j m (min s (h j)) ω -
            ((min s (h j) : ℝ≥0) : ℝ) / ((h j : ℝ≥0) : ℝ) * W_shift j m (h j) ω := by
        ext s; exact brownianBridge_eq_min hpos (W_shift j m) s ω
      rw [heq]
      have hws_cont : Continuous (fun u : ℝ≥0 ↦ W_shift j m u ω) :=
        ((hW.continuous_path m ω).comp (continuous_const.add continuous_id)).sub continuous_const
      have hmin_cont : Continuous (fun s : ℝ≥0 ↦ min s (h j)) := continuous_id.min continuous_const
      exact (hws_cont.comp hmin_cont).sub
        (((NNReal.continuous_coe.comp hmin_cont).div_const _).mul continuous_const)
  have h_ω_eq (ω : Ω) :
      (∫ t in (0 : ℝ)..T,
        (gridEulerDiff W M k t_grid σ t ω - gridCondEulerDiff W M k t_grid σ t ω) ^ 2) =
      ∑ j ∈ range k, ∑ m₁ ∈ range M, ∑ m₂ ∈ range M,
        (σ (t_grid j) m₁ * σ (t_grid j) m₂) *
          ∫ t in (t_grid j)..(t_grid (j + 1)),
            brownianBridge (h j) (W_shift j m₁) (t - t_grid j).toNNReal ω *
              brownianBridge (h j) (W_shift j m₂) (t - t_grid j).toNNReal ω := by
    have hsplit : (∫ t in (0 : ℝ)..T,
        (gridEulerDiff W M k t_grid σ t ω - gridCondEulerDiff W M k t_grid σ t ω) ^ 2) =
        ∑ j ∈ range k, ∫ t in (t_grid j)..(t_grid (j + 1)),
          (gridEulerDiff W M k t_grid σ t ω - gridCondEulerDiff W M k t_grid σ t ω) ^ 2 := by
      have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := t_grid)
        (f := fun t ↦ (gridEulerDiff W M k t_grid σ t ω -
          gridCondEulerDiff W M k t_grid σ t ω) ^ 2) (n := k) fun j hj ↦ by
        have hle : t_grid j ≤ t_grid (j + 1) :=
          ht_strict.monotoneOn hj.le (Nat.succ_le_of_lt hj) (Nat.le_succ j)
        have hcongr : EqOn
            (fun t ↦ (gridEulerDiff W M k t_grid σ t ω -
              gridCondEulerDiff W M k t_grid σ t ω) ^ 2)
            (fun t ↦ (∑ m ∈ range M, σ (t_grid j) m *
              brownianBridge (h j) (W_shift j m) (t - t_grid j).toNNReal ω) ^ 2)
            (Icc (t_grid j) (t_grid (j + 1))) := by
          intro t ht
          dsimp only
          rw [gridEulerDiff_sub_gridCondEulerDiff_eq_bridge W M k ht0_nn ht_strict σ hj ht ω,
            ← hh_eq j hj]
        have hcont_rhs : Continuous (fun t : ℝ ↦
            (∑ m ∈ range M, σ (t_grid j) m *
              brownianBridge (h j) (W_shift j m) (t - t_grid j).toNNReal ω) ^ 2) :=
          (continuous_finset_sum_aux (range M) fun m _ ↦ continuous_const.mul
            ((hbridge_cont j m ω).comp (continuous_real_toNNReal.comp
              (continuous_id.sub continuous_const)))).pow 2
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
        exact hcont_rhs.continuousOn.integrableOn_Icc.congr_fun hcongr.symm measurableSet_Icc
      rw [ht0, htk] at hsum
      exact hsum.symm
    rw [hsplit]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < k := mem_range.mp hj
    have hle : t_grid j ≤ t_grid (j + 1) :=
      ht_strict.monotoneOn hj_lt.le (Nat.succ_le_of_lt hj_lt) (Nat.le_succ j)
    have hcongr : EqOn
        (fun t ↦ (gridEulerDiff W M k t_grid σ t ω - gridCondEulerDiff W M k t_grid σ t ω) ^ 2)
        (fun t ↦ ∑ m₁ ∈ range M, ∑ m₂ ∈ range M,
          (σ (t_grid j) m₁ * σ (t_grid j) m₂) *
            (brownianBridge (h j) (W_shift j m₁) (t - t_grid j).toNNReal ω *
              brownianBridge (h j) (W_shift j m₂) (t - t_grid j).toNNReal ω))
        (uIcc (t_grid j) (t_grid (j + 1))) := by
      rw [Set.uIcc_of_le hle]
      intro t ht
      dsimp only
      rw [gridEulerDiff_sub_gridCondEulerDiff_eq_bridge W M k ht0_nn ht_strict σ hj_lt ht ω,
        ← hh_eq j hj_lt, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂ _ ↦ by ring
    rw [intervalIntegral.integral_congr hcongr]
    have hint_term (m₁ m₂ : ℕ) : IntervalIntegrable
        (fun t ↦ (σ (t_grid j) m₁ * σ (t_grid j) m₂) *
          (brownianBridge (h j) (W_shift j m₁) (t - t_grid j).toNNReal ω *
            brownianBridge (h j) (W_shift j m₂) (t - t_grid j).toNNReal ω))
        volume (t_grid j) (t_grid (j + 1)) :=
      (continuous_const.mul (((hbridge_cont j m₁ ω).comp (continuous_real_toNNReal.comp
        (continuous_id.sub continuous_const))).mul ((hbridge_cont j m₂ ω).comp
        (continuous_real_toNNReal.comp (continuous_id.sub continuous_const))))).intervalIntegrable
        _ _
    have hint_sum (m₁ : ℕ) : IntervalIntegrable
        (fun t ↦ ∑ m₂ ∈ range M, (σ (t_grid j) m₁ * σ (t_grid j) m₂) *
          (brownianBridge (h j) (W_shift j m₁) (t - t_grid j).toNNReal ω *
            brownianBridge (h j) (W_shift j m₂) (t - t_grid j).toNNReal ω))
        volume (t_grid j) (t_grid (j + 1)) :=
      intervalIntegrable_finset_sum_aux (range M) fun m₂ _ ↦ hint_term m₁ m₂
    rw [intervalIntegral_finset_sum_aux (range M) fun m₁ _ ↦ hint_sum m₁]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [intervalIntegral_finset_sum_aux (range M) fun m₂ _ ↦ hint_term m₁ m₂]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
  have hterm_int (j : ℕ) (hj : j < k) (m₁ m₂ : ℕ) :
      Integrable (fun ω ↦ ∫ t in (t_grid j)..(t_grid (j + 1)),
        brownianBridge (h j) (W_shift j m₁) (t - t_grid j).toNNReal ω *
          brownianBridge (h j) (W_shift j m₂) (t - t_grid j).toNNReal ω) P ∧
      ∫ ω, (∫ t in (t_grid j)..(t_grid (j + 1)),
        brownianBridge (h j) (W_shift j m₁) (t - t_grid j).toNNReal ω *
          brownianBridge (h j) (W_shift j m₂) (t - t_grid j).toNNReal ω) ∂P =
        if m₁ = m₂ then (1 / 6 : ℝ) * (t_grid (j + 1) - t_grid j) ^ 2 else 0 := by
    have hle : t_grid j ≤ t_grid (j + 1) :=
      ht_strict.monotoneOn hj.le (Nat.succ_le_of_lt hj) (Nat.le_succ j)
    let F : Ω × ℝ → ℝ := fun p ↦
      brownianBridge (h j) (W_shift j m₁) (p.2 - t_grid j).toNNReal p.1 *
        brownianBridge (h j) (W_shift j m₂) (p.2 - t_grid j).toNNReal p.1
    have hF_meas : Measurable F := by
      have hm_part (m : ℕ) : Measurable (fun p : Ω × ℝ ↦
          brownianBridge (h j) (W_shift j m) (p.2 - t_grid j).toNNReal p.1) := by
        have hcara : StronglyMeasurable (Function.uncurry fun (t : ℝ) (ω : Ω) ↦
            brownianBridge (h j) (W_shift j m) (t - t_grid j).toNNReal ω) :=
          stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
            (fun ω ↦ (hbridge_cont j m ω).comp (continuous_real_toNNReal.comp
              (continuous_id.sub continuous_const)))
            (fun _ ↦ (measurable_brownianBridge_eval
              (fun u ↦ (measurable_eval_cylindricalBrownian hW m _).sub
                (measurable_eval_cylindricalBrownian hW m _)) (h j) _).stronglyMeasurable)
        exact hcara.measurable.comp (measurable_snd.prodMk measurable_fst)
      exact (hm_part m₁).mul (hm_part m₂)
    have hbridge_sq_int {t : ℝ} (ht_ioc : t ∈ Ioc (t_grid j) (t_grid (j + 1))) (m : ℕ) :
        ∫ ω, (brownianBridge (h j) (W_shift j m) (t - t_grid j).toNNReal ω) ^ 2 ∂P =
          (t - t_grid j) - (t - t_grid j) ^ 2 / (t_grid (j + 1) - t_grid j) := by
      let s₀ : ℝ≥0 := (t - t_grid j).toNNReal
      have hs₀_coe : (s₀ : ℝ) = t - t_grid j := Real.coe_toNNReal _ (sub_nonneg.mpr ht_ioc.1.le)
      have hs₀_le : s₀ ≤ h j := by
        rw [← NNReal.coe_le_coe, hs₀_coe, hh_eq j hj]
        exact sub_le_sub_right ht_ioc.2 _
      have hLm : MemLp (brownianBridge (h j) (W_shift j m) s₀) 2 P :=
        memLp_brownianBridge (hW_shift_bm j m) (h j) s₀ (by norm_num)
      have hcov := covariance_brownianBridge_of_le (hW_shift_bm j m) (hh_pos j hj) hs₀_le hs₀_le
      have hmean := integral_brownianBridge (hW_shift_bm j m) (h j) s₀
      have hc := covariance_eq_sub hLm hLm
      rw [hcov, min_self, hmean] at hc
      have hvar_eq : ∫ ω, (brownianBridge (h j) (W_shift j m) s₀ ω) ^ 2 ∂P =
          (s₀ : ℝ) - (s₀ : ℝ) * (s₀ : ℝ) / ((h j : ℝ≥0) : ℝ) := by
        have hsq : ∫ ω, (brownianBridge (h j) (W_shift j m) s₀ ω) ^ 2 ∂P =
            ∫ ω, (brownianBridge (h j) (W_shift j m) s₀ *
              brownianBridge (h j) (W_shift j m) s₀) ω ∂P :=
          integral_congr_ae (.of_forall fun ω ↦ by simp [sq])
        linarith
      rw [hvar_eq, hs₀_coe, hh_eq j hj]
      change (t - t_grid j) - (t - t_grid j) * (t - t_grid j) / (t_grid (j + 1) - t_grid j) =
        (t - t_grid j) - (t - t_grid j) ^ 2 / (t_grid (j + 1) - t_grid j)
      ring
    have h_inner_eval (t : ℝ) (ht_ioc : t ∈ Ioc (t_grid j) (t_grid (j + 1))) :
        Integrable (fun ω ↦ F (ω, t)) P ∧
        ∫ ω, F (ω, t) ∂P = if m₁ = m₂ then
          (t - t_grid j) - (t - t_grid j) ^ 2 / (t_grid (j + 1) - t_grid j)
        else 0 := by
      let s₀ : ℝ≥0 := (t - t_grid j).toNNReal
      have hL2_1 : MemLp (brownianBridge (h j) (W_shift j m₁) s₀) 2 P :=
        memLp_brownianBridge (hW_shift_bm j m₁) (h j) s₀ (by norm_num)
      have hL2_2 : MemLp (brownianBridge (h j) (W_shift j m₂) s₀) 2 P :=
        memLp_brownianBridge (hW_shift_bm j m₂) (h j) s₀ (by norm_num)
      refine ⟨hL2_1.integrable_mul hL2_2, ?_⟩
      split_ifs with hm12
      · subst hm12
        have heq : (fun ω ↦ F (ω, t)) =
            fun ω ↦ (brownianBridge (h j) (W_shift j m₁) (t - t_grid j).toNNReal ω) ^ 2 := by
          ext ω; simp [F, sq]
        rw [heq, hbridge_sq_int ht_ioc m₁]
      · have hind_m : IndepFun (fun ω s ↦ W m₁ s ω) (fun ω s ↦ W m₂ s ω) P :=
          hW.iIndepFun.indepFun hm12
        have hind_b : IndepFun (brownianBridge (h j) (W_shift j m₁) s₀)
            (brownianBridge (h j) (W_shift j m₂) s₀) P := by
          let Φ_b : (ℝ≥0 → ℝ) → ℝ := fun f ↦
            brownianBridge (h j) (fun s (_ : Unit) ↦ f ((t_grid j).toNNReal + s) -
              f (t_grid j).toNNReal) s₀ ()
          have hΦ_b : Measurable Φ_b := by
            by_cases hs₀_lt : s₀ < h j
            · have heq : Φ_b = fun f ↦ (f ((t_grid j).toNNReal + s₀) - f (t_grid j).toNNReal) -
                  (s₀ : ℝ) / ((h j : ℝ≥0) : ℝ) *
                    (f ((t_grid j).toNNReal + h j) - f (t_grid j).toNNReal) := by
                ext f; exact brownianBridge_of_lt hs₀_lt _ ()
              rw [heq]
              have heval (u : ℝ≥0) : Measurable (fun f : ℝ≥0 → ℝ ↦ f u) := measurable_pi_apply u
              exact ((heval _).sub (heval _)).sub (((heval _).sub (heval _)).const_mul _)
            · have heq : Φ_b = fun _ ↦ (0 : ℝ) := by
                ext f; exact brownianBridge_of_ge (le_of_not_gt hs₀_lt) _ ()
              rw [heq]
              exact measurable_const
          have heq_b (m : ℕ) : Φ_b ∘ (fun ω s ↦ W m s ω) =
              brownianBridge (h j) (W_shift j m) s₀ := by
            ext ω
            simp only [Function.comp_apply, Φ_b, W_shift]
            by_cases hs₀_lt : s₀ < h j
            · rw [brownianBridge_of_lt hs₀_lt, brownianBridge_of_lt hs₀_lt]
            · rw [brownianBridge_of_ge (le_of_not_gt hs₀_lt),
                brownianBridge_of_ge (le_of_not_gt hs₀_lt)]
          rw [← heq_b m₁, ← heq_b m₂]
          exact hind_m.comp hΦ_b hΦ_b
        have hmul := IndepFun.integral_mul_eq_mul_integral hind_b
          hL2_1.aestronglyMeasurable hL2_2.aestronglyMeasurable
        change ∫ ω, (brownianBridge (h j) (W_shift j m₁) s₀ *
          brownianBridge (h j) (W_shift j m₂) s₀) ω ∂P = 0
        rw [hmul, integral_brownianBridge (hW_shift_bm j m₁), zero_mul]
    have hF_prod_int : Integrable F
        (P.prod (volume.restrict (Ioc (t_grid j) (t_grid (j + 1))))) := by
      rw [integrable_prod_iff' hF_meas.aestronglyMeasurable]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht_ioc
        exact (h_inner_eval t ht_ioc).1
      · have hdom : Integrable (fun _ : ℝ ↦ (t_grid (j + 1) - t_grid j))
            (volume.restrict (Ioc (t_grid j) (t_grid (j + 1)))) := integrable_const _
        refine hdom.mono'
          (hF_meas.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht_ioc
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        let s₀ : ℝ≥0 := (t - t_grid j).toNNReal
        have hL2_1 : MemLp (brownianBridge (h j) (W_shift j m₁) s₀) 2 P :=
          memLp_brownianBridge (hW_shift_bm j m₁) (h j) s₀ (by norm_num)
        have hL2_2 : MemLp (brownianBridge (h j) (W_shift j m₂) s₀) 2 P :=
          memLp_brownianBridge (hW_shift_bm j m₂) (h j) s₀ (by norm_num)
        have hpt (ω : Ω) : ‖F (ω, t)‖ ≤
            (1 / 2 : ℝ) * ((brownianBridge (h j) (W_shift j m₁) s₀ ω) ^ 2 +
              (brownianBridge (h j) (W_shift j m₂) s₀ ω) ^ 2) := by
          rw [Real.norm_eq_abs]
          dsimp only [F, s₀]
          set u : ℝ := brownianBridge (h j) (W_shift j m₁) (t - t_grid j).toNNReal ω
          set v : ℝ := brownianBridge (h j) (W_shift j m₂) (t - t_grid j).toNNReal ω
          rw [abs_le]
          constructor <;> nlinarith [sq_nonneg (u - v), sq_nonneg (u + v)]
        calc ∫ ω, ‖F (ω, t)‖ ∂P
            ≤ ∫ ω, (1 / 2 : ℝ) * ((brownianBridge (h j) (W_shift j m₁) s₀ ω) ^ 2 +
                (brownianBridge (h j) (W_shift j m₂) s₀ ω) ^ 2) ∂P :=
              integral_mono (h_inner_eval t ht_ioc).1.norm
                ((hL2_1.integrable_sq.add hL2_2.integrable_sq).const_mul _) hpt
          _ = (t - t_grid j) - (t - t_grid j) ^ 2 / (t_grid (j + 1) - t_grid j) := by
              rw [integral_const_mul, integral_add hL2_1.integrable_sq hL2_2.integrable_sq,
                hbridge_sq_int ht_ioc m₁, hbridge_sq_int ht_ioc m₂]
              ring
          _ ≤ t_grid (j + 1) - t_grid j := by
              have hdt_pos : 0 < t_grid (j + 1) - t_grid j :=
                sub_pos.mpr (ht_strict hj.le (Nat.succ_le_of_lt hj) (Nat.lt_succ_self j))
              have hnonneg_div : 0 ≤ (t - t_grid j) ^ 2 / (t_grid (j + 1) - t_grid j) :=
                div_nonneg (sq_nonneg _) hdt_pos.le
              linarith [ht_ioc.2]
    refine ⟨?_, ?_⟩
    · simp_rw [intervalIntegral.integral_of_le hle]
      exact hF_prod_int.integral_prod_left
    · simp_rw [intervalIntegral.integral_of_le hle]
      rw [integral_integral_swap hF_prod_int]
      have hcongr_t : (fun t ↦ ∫ ω, F (ω, t) ∂P) =ᵐ[
          volume.restrict (Ioc (t_grid j) (t_grid (j + 1)))]
          fun t ↦ if m₁ = m₂ then
            (t - t_grid j) - (t - t_grid j) ^ 2 / (t_grid (j + 1) - t_grid j)
          else 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht_ioc
        exact (h_inner_eval t ht_ioc).2
      rw [integral_congr_ae hcongr_t, ← intervalIntegral.integral_of_le hle]
      split_ifs with hm12
      · subst hm12
        have hdt_pos : 0 < t_grid (j + 1) - t_grid j :=
          sub_pos.mpr (ht_strict hj.le (Nat.succ_le_of_lt hj) (Nat.lt_succ_self j))
        have hdt_ne : t_grid (j + 1) - t_grid j ≠ 0 := hdt_pos.ne'
        have hi1 : IntervalIntegrable (fun t ↦ t - t_grid j) volume (t_grid j) (t_grid (j + 1)) :=
          (continuous_id.sub continuous_const).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun t ↦ (t - t_grid j) ^ 2 / (t_grid (j + 1) - t_grid j))
            volume (t_grid j) (t_grid (j + 1)) :=
          (((continuous_id.sub continuous_const).pow 2).div_const _).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_div,
          intervalIntegral.integral_comp_sub_right (fun x ↦ x) (t_grid j),
          intervalIntegral.integral_comp_sub_right (fun x ↦ x ^ 2) (t_grid j),
          sub_self, integral_id, integral_pow]
        simp only [Nat.reduceAdd, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          sub_zero]
        field_simp [hdt_ne]
        ring
      · simp
  have hterm_int_sum1 (j : ℕ) (hj : j < k) (m₁ : ℕ) :
      Integrable (fun ω ↦ ∑ m₂ ∈ range M, (σ (t_grid j) m₁ * σ (t_grid j) m₂) *
        ∫ t in (t_grid j)..(t_grid (j + 1)),
          brownianBridge (h j) (W_shift j m₁) (t - t_grid j).toNNReal ω *
            brownianBridge (h j) (W_shift j m₂) (t - t_grid j).toNNReal ω) P :=
    integrable_finset_sum_aux (range M) fun m₂ _ ↦ (hterm_int j hj m₁ m₂).1.const_mul _
  have hterm_int_sum2 (j : ℕ) (hj : j < k) :
      Integrable (fun ω ↦ ∑ m₁ ∈ range M, ∑ m₂ ∈ range M, (σ (t_grid j) m₁ * σ (t_grid j) m₂) *
        ∫ t in (t_grid j)..(t_grid (j + 1)),
          brownianBridge (h j) (W_shift j m₁) (t - t_grid j).toNNReal ω *
            brownianBridge (h j) (W_shift j m₂) (t - t_grid j).toNNReal ω) P :=
    integrable_finset_sum_aux (range M) fun m₁ _ ↦ hterm_int_sum1 j hj m₁
  rw [l2ProcessNormSq_def]
  simp_rw [h_ω_eq]
  rw [integral_finset_sum_aux (range k) fun j hj ↦ hterm_int_sum2 j (mem_range.mp hj),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < k := mem_range.mp hj
  rw [integral_finset_sum_aux (range M) fun m₁ _ ↦ hterm_int_sum1 j hj_lt m₁]
  simp_rw [integral_finset_sum_aux (range M) fun m₂ _ ↦ (hterm_int j hj_lt _ m₂).1.const_mul _,
    integral_const_mul, (hterm_int j hj_lt _ _).2]
  rw [norm_projL2_sq]
  have hdiag : ∑ m₁ ∈ range M, ∑ m₂ ∈ range M,
      (σ (t_grid j) m₁ * σ (t_grid j) m₂) *
        (if m₁ = m₂ then (1 / 6 : ℝ) * (t_grid (j + 1) - t_grid j) ^ 2 else 0) =
      ∑ m ∈ range M, σ (t_grid j) m ^ 2 * ((1 / 6 : ℝ) * (t_grid (j + 1) - t_grid j) ^ 2) := by
    refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
    rw [Finset.sum_eq_single m₁]
    · simp [sq]
    · intro m₂ _ hm21
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm21, mul_zero]
    · intro hnot; exact absurd hm₁ hnot
  rw [hdiag, ← Finset.sum_mul]
  ring

/-- **$L^2$ orthogonality and minimal error of the conditional Euler interpolant**: among all
square-integrable processes `Y(t) = Φ(gridWienerVec W M k t_grid, t)` measurable with respect to
the discrete grid Wiener evaluations `gridWienerVec W M k t_grid`, `gridCondEulerDiff` uniquely
minimizes `l2ProcessNormSq P T (gridEulerDiff - Y)`. -/
theorem l2ProcessNormSq_gridEulerDiff_sub_measurable_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) (M k : ℕ) {T : ℝ} {t_grid : ℕ → ℝ}
    (ht0 : t_grid 0 = 0) (htk : t_grid k = T)
    (ht_strict : StrictMonoOn t_grid (Set.Iic k)) (σ : ℝ → SeqL2)
    {Φ : (Fin M × Fin k → ℝ) × ℝ → ℝ} (hΦ : Measurable Φ)
    (hY : MemLp (fun p : Ω × ℝ ↦ Φ (gridWienerVec W M k t_grid p.1, p.2)) 2
      (P.prod (volume.restrict (Icc 0 T)))) :
    l2ProcessNormSq P T
      (fun t ω ↦ gridEulerDiff W M k t_grid σ t ω - gridCondEulerDiff W M k t_grid σ t ω) ≤
      l2ProcessNormSq P T
        (fun t ω ↦ gridEulerDiff W M k t_grid σ t ω - Φ (gridWienerVec W M k t_grid ω, t)) := by
  have := hW.isProbabilityMeasure
  have hT : 0 ≤ T := by
    rw [← ht0, ← htk]
    exact ht_strict.monotoneOn (Nat.zero_le k) (Set.mem_Iic.mpr le_rfl) (Nat.zero_le k)
  have hres : volume.restrict (Icc (0 : ℝ) T) = volume.restrict (Ioc (0 : ℝ) T) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
  rw [hres] at hY
  set μ : Measure (Ω × ℝ) := P.prod (volume.restrict (Ioc 0 T))
  obtain ⟨hEcond_mem, hD_mem⟩ := memLp_gridCondEulerDiff_and_bridge hW M k ht0 htk ht_strict σ
  let D : ℝ → Ω → ℝ := fun t ω ↦
    gridEulerDiff W M k t_grid σ t ω - gridCondEulerDiff W M k t_grid σ t ω
  let R : ℝ → Ω → ℝ := fun t ω ↦
    gridCondEulerDiff W M k t_grid σ t ω - Φ (gridWienerVec W M k t_grid ω, t)
  have hR_mem : MemLp (fun p : Ω × ℝ ↦ R p.2 p.1) 2 μ := hEcond_mem.sub hY
  have hDR_mem : MemLp (fun p : Ω × ℝ ↦ D p.2 p.1 + R p.2 p.1) 2 μ := hD_mem.add hR_mem
  have hdecomp : (fun t ω ↦ gridEulerDiff W M k t_grid σ t ω -
      Φ (gridWienerVec W M k t_grid ω, t)) = fun t ω ↦ D t ω + R t ω := by
    ext t ω; dsimp only [D, R]; ring
  rw [hdecomp, l2ProcessNormSq_eq_integral_prod hT hD_mem,
    l2ProcessNormSq_eq_integral_prod hT hDR_mem]
  change ∫ p, (D p.2 p.1) ^ 2 ∂μ ≤ ∫ p, (D p.2 p.1 + R p.2 p.1) ^ 2 ∂μ
  have hsq_exp : (fun p : Ω × ℝ ↦ (D p.2 p.1 + R p.2 p.1) ^ 2) =
      fun p ↦ (D p.2 p.1) ^ 2 + (2 * (D p.2 p.1 * R p.2 p.1) + (R p.2 p.1) ^ 2) := by
    ext p; ring
  have hcross_int : Integrable (fun p : Ω × ℝ ↦ D p.2 p.1 * R p.2 p.1) μ :=
    hD_mem.integrable_mul hR_mem
  have hint_rhs : ∫ p, (D p.2 p.1 + R p.2 p.1) ^ 2 ∂μ =
      (∫ p, (D p.2 p.1) ^ 2 ∂μ) +
        (2 * (∫ p, D p.2 p.1 * R p.2 p.1 ∂μ) + ∫ p, (R p.2 p.1) ^ 2 ∂μ) := by
    have hD_sq : Integrable (fun p : Ω × ℝ ↦ (D p.2 p.1) ^ 2) μ := hD_mem.integrable_sq
    have h1 := integral_add (μ := μ) hD_sq
      ((hcross_int.const_mul 2).add hR_mem.integrable_sq)
    have h2 := integral_add (μ := μ) (hcross_int.const_mul 2) hR_mem.integrable_sq
    dsimp only [Pi.add_apply] at h1 h2
    rw [hsq_exp, h1, h2, integral_const_mul]
  rw [hint_rhs]
  let wEval : (Fin M × Fin k → ℝ) → ℕ → ℕ → ℝ := fun v m i ↦
    if hm : m < M then
      if hi : 0 < i ∧ i ≤ k then
        v (⟨m, hm⟩, ⟨i - 1, by omega⟩)
      else 0
    else 0
  let Ψ_cond : (Fin M × Fin k → ℝ) × ℝ → ℝ := fun q ↦
    ∑ j ∈ range k,
      if t_grid (j + 1) ≤ q.2 then
        ∑ m ∈ range M, σ (t_grid j) m * (wEval q.1 m (j + 1) - wEval q.1 m j)
      else if t_grid j < q.2 then
        ∑ m ∈ range M, σ (t_grid j) m *
          (((q.2 - t_grid j) / (t_grid (j + 1) - t_grid j)) *
            (wEval q.1 m (j + 1) - wEval q.1 m j))
      else 0
  have hΨ_cond : Measurable Ψ_cond := by
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    have hw_meas (m i : ℕ) : Measurable (fun q : (Fin M × Fin k → ℝ) × ℝ ↦ wEval q.1 m i) := by
      dsimp only [wEval]
      split_ifs
      · exact (measurable_pi_apply _).comp measurable_fst
      · exact measurable_const
      · exact measurable_const
    refine Measurable.ite (measurable_snd measurableSet_Ici) ?_ ?_
    · exact Finset.measurable_sum _ fun m _ ↦
        measurable_const.mul ((hw_meas m (j + 1)).sub (hw_meas m j))
    · refine Measurable.ite (measurable_snd measurableSet_Ioi) ?_ measurable_const
      exact Finset.measurable_sum _ fun m _ ↦
        measurable_const.mul ((((measurable_snd.sub measurable_const).div_const _)).mul
          ((hw_meas m (j + 1)).sub (hw_meas m j)))
  have hW0_ae : ∀ᵐ ω ∂P, ∀ m : ℕ, W m 0 ω = 0 :=
    ae_all_iff.mpr fun m ↦ (hW.isBrownianReal m).toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hcond_ae : ∀ᵐ ω ∂P, ∀ t : ℝ,
      gridCondEulerDiff W M k t_grid σ t ω = Ψ_cond (gridWienerVec W M k t_grid ω, t) := by
    filter_upwards [hW0_ae] with ω hω0 t
    rw [gridCondEulerDiff_def]
    dsimp only [Ψ_cond]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < k := mem_range.mp hj
    have hw_eq (i : ℕ) (hi : i ≤ k) (m : ℕ) (hm : m < M) :
        wEval (gridWienerVec W M k t_grid ω) m i = W m (t_grid i).toNNReal ω := by
      dsimp only [wEval]
      rw [dite_eq_left hm]
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · rw [dite_eq_right (by omega), ht0, Real.toNNReal_zero, hω0 m]
      · rw [dite_eq_left ⟨hi_pos, hi⟩, gridWienerVec_apply, Nat.sub_add_cancel hi_pos]
    split_ifs
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [hw_eq (j + 1) (Nat.succ_le_of_lt hj_lt) m (mem_range.mp hm),
        hw_eq j hj_lt.le m (mem_range.mp hm)]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [hw_eq (j + 1) (Nat.succ_le_of_lt hj_lt) m (mem_range.mp hm),
        hw_eq j hj_lt.le m (mem_range.mp hm)]
    · rfl
  have hcross_zero : ∫ p, D p.2 p.1 * R p.2 p.1 ∂μ = 0 := by
    rw [integral_prod_symm _ hcross_int]
    have hR_ae_t : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
        Integrable (fun ω ↦ (R t ω) ^ 2) P :=
      ((integrable_prod_iff' hR_mem.integrable_sq.aestronglyMeasurable).mp
        hR_mem.integrable_sq).1
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hR_ae_t] with t _ hR_sq_t
    simp only [Pi.zero_apply]
    have ht_grid : t ∈ Ioc (t_grid 0) (t_grid k) := by rwa [ht0, htk]
    obtain ⟨j, hj_mem, hj_in, _⟩ := existsUnique_grid_Ioc ht_strict ht_grid
    have hj_lt : j < k := mem_range.mp hj_mem
    have ht0_nn : 0 ≤ t_grid 0 := by rw [ht0]
    let g_t : (Fin M × Fin k → ℝ) → ℝ := fun v ↦ Ψ_cond (v, t) - Φ (v, t)
    have hg_t : Measurable g_t :=
      (hΨ_cond.comp (measurable_id.prodMk measurable_const)).sub
        (hΦ.comp (measurable_id.prodMk measurable_const))
    have hvec_meas : Measurable (gridWienerVec W M k t_grid) :=
      measurable_pi_iff.mpr fun p ↦ by
        simpa only [gridWienerVec_apply] using measurable_eval_cylindricalBrownian hW p.1.1 _
    let G : Ω → ℝ := fun ω ↦ g_t (gridWienerVec W M k t_grid ω)
    have hG_meas : Measurable G := hg_t.comp hvec_meas
    have hR_t_ae : R t =ᵐ[P] G := by
      filter_upwards [hcond_ae] with ω hω
      simp only [R, G, g_t, hω t]
    have hg_mem_t : MemLp G 2 P := by
      rw [memLp_two_iff_integrable_sq hG_meas.aestronglyMeasurable]
      refine hR_sq_t.congr ?_
      filter_upwards [hR_t_ae] with ω hω
      simp [hω]
    let h_j : ℝ≥0 := ⟨t_grid (j + 1) - t_grid j,
      sub_nonneg.mpr (ht_strict.monotoneOn hj_lt.le (Nat.succ_le_of_lt hj_lt) (Nat.le_succ j))⟩
    let s₀ : ℝ≥0 := (t - t_grid j).toNNReal
    let Z : ℕ → Ω → ℝ := fun m ω ↦
      brownianBridge h_j
        (fun s ω' ↦ W m ((t_grid j).toNNReal + s) ω' - W m (t_grid j).toNNReal ω') s₀ ω
    have hZ_meas (m : ℕ) : Measurable (Z m) :=
      measurable_brownianBridge_eval
        (fun u ↦ (measurable_eval_cylindricalBrownian hW m _).sub
          (measurable_eval_cylindricalBrownian hW m _)) h_j s₀
    have hZ_mem (m : ℕ) : MemLp (Z m) 2 P :=
      memLp_brownianBridge ((hW.isBrownianReal m).toIsPreBrownianReal.shift _)
        h_j s₀ (by norm_num)
    let c_m : ℕ → ℝ := fun m ↦ (σ (t_grid j) : ℕ → ℝ) m
    have hD_t_eq : D t = fun ω ↦ ∑ m ∈ range M, c_m m * Z m ω := by
      ext ω
      exact gridEulerDiff_sub_gridCondEulerDiff_eq_bridge W M k ht0_nn ht_strict σ hj_lt
        (Ioc_subset_Icc_self hj_in) ω
    have hprod_ae : (fun ω ↦ D t ω * R t ω) =ᵐ[P]
        fun ω ↦ ∑ m ∈ range M, c_m m * (Z m ω * G ω) := by
      filter_upwards [hR_t_ae] with ω hω
      rw [hD_t_eq, hω, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    have hterm_int (m : ℕ) (_ : m ∈ range M) :
        Integrable (fun ω ↦ c_m m * (Z m ω * G ω)) P := by
      simpa only [Pi.mul_apply] using ((hZ_mem m).integrable_mul hg_mem_t).const_mul (c_m m)
    rw [integral_congr_ae hprod_ae, integral_finset_sum_aux (range M) hterm_int]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [integral_const_mul]
    have hind_m : IndepFun (Z m) G P :=
      (indepFun_bridge_eval_gridWienerVec hW M k ht0 ht_strict hj_lt hj_in
        (mem_range.mp hm)).comp measurable_id hg_t
    have hmul := hind_m.integral_mul_eq_mul_integral
      (hZ_meas m).aestronglyMeasurable hG_meas.aestronglyMeasurable
    change c_m m * ∫ ω, (Z m * G) ω ∂P = 0
    rw [hmul, integral_brownianBridge
      ((hW.isBrownianReal m).toIsPreBrownianReal.shift _), zero_mul, mul_zero]
  rw [hcross_zero, mul_zero, zero_add]
  linarith [integral_nonneg (μ := μ) fun p ↦ sq_nonneg (R p.2 p.1)]

end BridgeProjectionIdentities

end Papers.arxiv_2303_13171
