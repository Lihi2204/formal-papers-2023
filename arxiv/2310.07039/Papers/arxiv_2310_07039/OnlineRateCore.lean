module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Walden Huang, Stephen Roberts,
   Jan-Peter Calliess, "Lipschitz Interpolation: Non-parametric Convergence under Bounded
   Stochastic Noise", arXiv:2310.07039, https://arxiv.org/abs/2310.07039. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Julien Walden Huang, Stephen Roberts, and Jan-Peter Calliess, "Lipschitz Interpolation:
Non-parametric Convergence under Bounded Stochastic Noise", arXiv:2310.07039 (v1),
https://arxiv.org/abs/2310.07039. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Mathlib.Probability.Process.Filtration
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Papers.arxiv_2310_07039.ConvergenceRate
public import Papers.arxiv_2310_07039.Defs
public import Papers.arxiv_2310_07039.DoeblinSampling
public import Papers.arxiv_2310_07039.RateSequence
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Papers.arxiv_2310_07039.OnlineLearning
import Papers.arxiv_2310_07039.SnowflakingCover

/-!
# Unified Online Convergence-Rate Reduction under Regular Sampling

Unified predictor rate theorem and measurability/ball-covering helpers supporting
`OnlineRate.lean` (Corollary 4.3).

## Main declarations

- `Papers.arxiv_2310_07039.online_rate_of_predictor`: unified causal online $L^1$ convergence
  rate `convRateSeq d α η n` for any Lipschitz-type predictor satisfying global and local covering
  bounds under `IsRegularSampling`.
- `Papers.arxiv_2310_07039.aemeasurable_lipschitzCeiling_snow_online`,
  `Papers.arxiv_2310_07039.aemeasurable_lipschitzFloor_snow_online`: `AEMeasurable` helpers
  for snowflaked online ceiling and floor predictors.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open Metric.Snowflaking (toSnowflaking ofSnowflaking dist_toSnowflaking_toSnowflaking
  continuous_toSnowflaking)
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2310_07039

section Helpers

private lemma strided_filtration_ineq {N M : ℕ} (i j : ℕ) (hij : i < j) :
    N + 1 + (i + 1) * M ≤ N + 1 + j * M := by
  have h : i + 1 ≤ j := hij
  nlinarith

private lemma aemeasurable_dist_snow_online {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {u v : Ω → PiLp p (fun _ : Fin d ↦ ℝ)} (hu : AEMeasurable u P) (hv : AEMeasurable v P) :
    AEMeasurable (fun ω ↦
      dist (toSnowflaking (u ω) : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking (v ω))) P := by
  have heq : (fun ω ↦ dist (u ω) (v ω) ^ α) = fun ω ↦
      dist (toSnowflaking (u ω) : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking (v ω)) := by
    ext ω; rw [dist_toSnowflaking_toSnowflaking]
  exact heq ▸ (hu.dist hv).pow_const α

/-- Snowflaked diameter upper bound on any bounded subset of `PiLp p (Fin d → ℝ)`. -/
lemma exists_snowflaked_diam_isBounded {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) {𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ))}
    (hbdd : Bornology.IsBounded 𝓧) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ x ∈ 𝓧, ∀ y ∈ 𝓧,
        dist (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking y) ≤ D := by
  by_cases h𝓧 : 𝓧.Nonempty
  · obtain ⟨x₀, hx₀⟩ := h𝓧
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall x₀
    have hR₀ : 0 ≤ R := dist_nonneg.trans (Metric.mem_closedBall.mp (hR hx₀))
    refine ⟨(2 * R) ^ α, Real.rpow_nonneg (by linarith) α, fun x hx y hy ↦ ?_⟩
    have hx' : dist x x₀ ≤ R := Metric.mem_closedBall.mp (hR hx)
    have hy' : dist x₀ y ≤ R := by
      rw [dist_comm]
      exact Metric.mem_closedBall.mp (hR hy)
    have hdist : dist x y ≤ 2 * R := (dist_triangle x x₀ y).trans (by linarith)
    rw [dist_toSnowflaking_toSnowflaking]
    exact Real.rpow_le_rpow dist_nonneg hdist hα₀.le
  · exact ⟨0, le_rfl, fun x hx ↦ False.elim (h𝓧 ⟨x, hx⟩)⟩

/-- `AEMeasurable` helper for snowflaked `lipschitzCeiling` at `toSnowflaking (x (n + 1) ω)`. -/
lemma aemeasurable_lipschitzCeiling_snow_online {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (ℱ : Filtration ℕ mΩ) {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (I : Finset ℕ) (hI : I.Nonempty) (n : ℕ)
    {x : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)} (hx_meas : ∀ k, Measurable[ℱ k] (x k))
    {e : ℕ → Ω → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (f_ext : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ) (hf_ext : Measurable f_ext) (L : ℝ) :
    AEMeasurable (fun ω ↦ lipschitzCeiling I hI
      (fun i ↦ (toSnowflaking (x i ω) : Metric.Snowflaking _ α hα₀ hα₁))
      (fun i ↦ f_ext (x i ω) + e i ω) L (toSnowflaking (x (n + 1) ω))) P := by
  have hx_m : ∀ k, AEMeasurable (x k) P := fun k ↦
    ((hx_meas k).mono (ℱ.le k) le_rfl).aemeasurable
  have he_m : ∀ k, AEMeasurable (e k) P := fun k ↦
    ((he_meas k).mono (ℱ.le (k + 1)) le_rfl).aemeasurable
  simp only [lipschitzCeiling_def]
  exact aemeasurable_finset_inf' I hI _ fun i _ ↦
    ((hf_ext.comp_aemeasurable (hx_m i)).add (he_m i)).add
      ((aemeasurable_const (b := L)).mul
        (aemeasurable_dist_snow_online hα₀ hα₁ (hx_m (n + 1)) (hx_m i)))

/-- `AEMeasurable` helper for snowflaked `lipschitzFloor` at `toSnowflaking (x (n + 1) ω)`. -/
lemma aemeasurable_lipschitzFloor_snow_online {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (ℱ : Filtration ℕ mΩ) {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (I : Finset ℕ) (hI : I.Nonempty) (n : ℕ)
    {x : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)} (hx_meas : ∀ k, Measurable[ℱ k] (x k))
    {e : ℕ → Ω → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (f_ext : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ) (hf_ext : Measurable f_ext) (L : ℝ) :
    AEMeasurable (fun ω ↦ lipschitzFloor I hI
      (fun i ↦ (toSnowflaking (x i ω) : Metric.Snowflaking _ α hα₀ hα₁))
      (fun i ↦ f_ext (x i ω) + e i ω) L (toSnowflaking (x (n + 1) ω))) P := by
  have hx_m : ∀ k, AEMeasurable (x k) P := fun k ↦
    ((hx_meas k).mono (ℱ.le k) le_rfl).aemeasurable
  have he_m : ∀ k, AEMeasurable (e k) P := fun k ↦
    ((he_meas k).mono (ℱ.le (k + 1)) le_rfl).aemeasurable
  simp only [lipschitzFloor_def]
  exact aemeasurable_finset_sup' I hI _ fun i _ ↦
    ((hf_ext.comp_aemeasurable (hx_m i)).add (he_m i)).sub
      ((aemeasurable_const (b := L)).mul
        (aemeasurable_dist_snow_online hα₀ hα₁ (hx_m (n + 1)) (hx_m i)))

/-- Local upper bound on the infimum term in `Metric.Snowflaking` around a ball center `b`. -/
lemma snowflaked_inf'_ball_le_online {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) {J : Finset ℕ} (hJ : J.Nonempty)
    {s₀ : ℕ → PiLp p (fun _ : Fin d ↦ ℝ)} {e₀ : ℕ → ℝ} {Lstar : ℝ≥0} {L e_lo δ r : ℝ}
    {i_lo : ℕ} (hi_lo : i_lo ∈ J) (hei_lo : e₀ i_lo < e_lo + δ)
    {x b : PiLp p (fun _ : Fin d ↦ ℝ)}
    (hxb : dist (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking b) < r)
    (hs_b : dist (toSnowflaking (s₀ i_lo) : Metric.Snowflaking _ α hα₀ hα₁)
      (toSnowflaking b) < r)
    (hLn : 0 ≤ (Lstar : ℝ) + L) :
    J.inf' hJ (fun i ↦ e₀ i + ((Lstar : ℝ) + L) *
      dist (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking (s₀ i))) ≤
      e_lo + δ + ((Lstar : ℝ) + L) * (2 * r) := by
  have htri := dist_triangle (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁)
    (toSnowflaking b) (toSnowflaking (s₀ i_lo))
  rw [dist_comm (toSnowflaking b)] at htri
  have hd_lo : dist (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁)
      (toSnowflaking (s₀ i_lo)) < 2 * r := by linarith
  refine (Finset.inf'_le (fun i ↦ e₀ i + ((Lstar : ℝ) + L) *
    dist (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking (s₀ i)))
    hi_lo).trans ?_
  have hm := mul_le_mul_of_nonneg_left hd_lo.le hLn
  linarith

/-- Local lower bound on the supremum term in `Metric.Snowflaking` around a ball center `b`. -/
lemma snowflaked_le_sup'_ball_online {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) {J : Finset ℕ} (hJ : J.Nonempty)
    {s₀ : ℕ → PiLp p (fun _ : Fin d ↦ ℝ)} {e₀ : ℕ → ℝ} {Lstar : ℝ≥0} {L e_hi δ r : ℝ}
    {i_hi : ℕ} (hi_hi : i_hi ∈ J) (hei_hi : e_hi - δ < e₀ i_hi)
    {x b : PiLp p (fun _ : Fin d ↦ ℝ)}
    (hxb : dist (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking b) < r)
    (hs_b : dist (toSnowflaking (s₀ i_hi) : Metric.Snowflaking _ α hα₀ hα₁)
      (toSnowflaking b) < r)
    (hLn : 0 ≤ (Lstar : ℝ) + L) :
    e_hi - δ - ((Lstar : ℝ) + L) * (2 * r) ≤
      J.sup' hJ (fun i ↦ e₀ i - ((Lstar : ℝ) + L) *
        dist (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking (s₀ i))) := by
  have htri := dist_triangle (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁)
    (toSnowflaking b) (toSnowflaking (s₀ i_hi))
  rw [dist_comm (toSnowflaking b)] at htri
  have hd_hi : dist (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁)
      (toSnowflaking (s₀ i_hi)) < 2 * r := by linarith
  refine le_trans ?_ (Finset.le_sup' (fun i ↦ e₀ i - ((Lstar : ℝ) + L) *
    dist (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking (s₀ i))) hi_hi)
  have hm := mul_le_mul_of_nonneg_left hd_hi.le hLn
  linarith

private lemma aemeasurable_predictor_diff_at {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {𝓧_all : Set (PiLp p (fun _ : Fin d ↦ ℝ))}
    {x : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)} (hx_meas : ∀ k, Measurable (x k))
    (hx_ae : ∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧_all)
    {e : ℕ → Ω → ℝ}
    {f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ} {Lstar : ℝ≥0}
    (hf : LipschitzOnWith Lstar (f ∘ ofSnowflaking)
      (toSnowflaking '' 𝓧_all : Set (Metric.Snowflaking _ α hα₀ hα₁)))
    (n : ℕ) (L : ℝ) (pred : (I : Finset ℕ) → I.Nonempty →
      (ℕ → Metric.Snowflaking (PiLp p (fun _ : Fin d ↦ ℝ)) α hα₀ hα₁) → (ℕ → ℝ) → ℝ →
      Metric.Snowflaking (PiLp p (fun _ : Fin d ↦ ℝ)) α hα₀ hα₁ → ℝ)
    (hpred_meas : ∀ (I : Finset ℕ) (hI : I.Nonempty) (f_ext : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ),
      Measurable f_ext →
      AEMeasurable (fun ω ↦ pred I hI (fun i ↦ toSnowflaking (x i ω))
        (fun i ↦ f_ext (x i ω) + e i ω) L (toSnowflaking (x (n + 1) ω))) P)
    (hpred_ext : ∀ (I : Finset ℕ) (hI : I.Nonempty)
      (s₀ : ℕ → Metric.Snowflaking (PiLp p (fun _ : Fin d ↦ ℝ)) α hα₀ hα₁)
      (y₁ y₂ : ℕ → ℝ), (∀ i ∈ I, y₁ i = y₂ i) → ∀ z, pred I hI s₀ y₁ L z = pred I hI s₀ y₂ L z) :
    AEStronglyMeasurable (fun ω ↦
      pred (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ toSnowflaking (x i ω)) (fun i ↦ f (x i ω) + e i ω) L
        (toSnowflaking (x (n + 1) ω)) - f (x (n + 1) ω)) P := by
  obtain ⟨g_ext, hg_lip, hg_eq⟩ := hf.extend_real
  let f_ext : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ := fun z ↦ g_ext (toSnowflaking z)
  have hf_ext_meas : Measurable f_ext :=
    (hg_lip.continuous.comp continuous_toSnowflaking).measurable
  have hf_ext_eq : ∀ z ∈ 𝓧_all, f_ext z = f z := fun z hz ↦ by
    simpa [f_ext, Metric.Snowflaking.ofSnowflaking_toSnowflaking] using
      (hg_eq ⟨z, hz, rfl⟩).symm
  have hm_pred := hpred_meas (Finset.range (n + 1)) (rangeSucc_nonempty n) f_ext hf_ext_meas
  have hm_sub : AEMeasurable (fun ω ↦
      pred (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ toSnowflaking (x i ω)) (fun i ↦ f_ext (x i ω) + e i ω) L
        (toSnowflaking (x (n + 1) ω)) - f_ext (x (n + 1) ω)) P :=
    hm_pred.sub (hf_ext_meas.comp (hx_meas (n + 1))).aemeasurable
  refine (hm_sub.congr ?_).aestronglyMeasurable
  have hae : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range (n + 2), x i ω ∈ 𝓧_all :=
    (Filter.eventually_all_finset (Finset.range (n + 2))).mpr fun i _ ↦ hx_ae i
  filter_upwards [hae] with ω hω
  have hx_eq : ∀ i ∈ Finset.range (n + 1),
      f_ext (x i ω) + e i ω = f (x i ω) + e i ω := fun i hi ↦ by
    rw [hf_ext_eq (x i ω) (hω i (Finset.mem_range.mpr (by
      have := Finset.mem_range.mp hi; omega)))]
  rw [hpred_ext _ _ _ _ _ hx_eq _,
    hf_ext_eq (x (n + 1) ω) (hω (n + 1) (Finset.mem_range.mpr (Nat.lt_succ_self _)))]

end Helpers

section UnifiedOnlineRate

private lemma online_rate_n_arith {d : ℕ} {α η : ℝ} (hα₀ : 0 < α) (hη : 0 < η)
    {N₀ M n : ℕ} (hM_pos : 1 ≤ M) (hn3 : 3 ≤ n) (hn_stride : 2 * (N₀ + 1 + M) ≤ n)
    {γ C₀ C_hit M_exp : ℝ} (hγ : 0 < γ) (hC₀_pos : 0 < C₀) (hC_hit : 0 < C_hit)
    (hM_le : M_exp ≤ γ * (2 * C₀) ^ η * C_hit / (16 * (M : ℝ)))
    (ha_eta : convRateSeq d α η n ^ η < C_hit / (16 * (M : ℝ)))
    (hq_le1 : γ * (2 * C₀ * convRateSeq d α η n) ^ η ≤ 1) :
    let a_n : ℝ := convRateSeq d α η n
    let δ_n : ℝ := 2 * C₀ * a_n
    let q_n : ℝ := γ * δ_n ^ η
    let m : ℕ := (n - (N₀ + 1)) / M
    let p_hit : ℝ := C_hit * (a_n ^ (1 / α)) ^ d
    let K_n : ℕ := Nat.floor (p_hit * (m : ℝ) / 4)
    (n : ℝ) / (2 * (M : ℝ)) ≤ (m : ℝ) ∧
      1 ≤ K_n ∧
      (K_n : ℝ) ≤ p_hit * (m : ℝ) / 4 ∧
      (1 - q_n) ^ K_n ≤ (n : ℝ) ^ (-M_exp) := by
  intro a_n δ_n q_n m p_hit K_n
  have ha_pos : 0 < a_n := convRateSeq_pos_of_two_le d (by omega)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hp_hit_pos : 0 < p_hit := by dsimp [p_hit]; positivity
  have hq_pos : 0 < q_n := by dsimp [q_n, δ_n]; positivity
  have hm_ge : (n : ℝ) / (2 * (M : ℝ)) ≤ (m : ℝ) := by
    have h1 : n < (m + 1) * M + (N₀ + 1) := by
      have hdiv := Nat.lt_div_mul_add (a := n - (N₀ + 1)) (b := M) (by omega : 0 < M)
      change n - (N₀ + 1) < m * M + M at hdiv
      have hmul : m * M + M = (m + 1) * M := by ring
      omega
    have h1r : (n : ℝ) ≤ ((m : ℝ) + 1) * (M : ℝ) + ((N₀ : ℝ) + 1) := by exact_mod_cast h1.le
    have h2r : 2 * ((N₀ : ℝ) + 1 + (M : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hn_stride
    have hMr : (0 : ℝ) < 2 * (M : ℝ) := by positivity
    rw [div_le_iff₀ hMr]
    nlinarith only [h1r, h2r]
  have hlog_ge : 1 ≤ Real.log (n : ℝ) := by
    have he3 : (Real.exp 1 : ℝ) < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    exact (Real.log_exp 1).symm.le.trans
      (Real.log_le_log (Real.exp_pos 1) (he3.le.trans (by exact_mod_cast hn3)))
  have hx_ge : 2 ≤ p_hit * (m : ℝ) / 4 := by
    have hprod_eq : (a_n ^ (1 / α)) ^ d * (n : ℝ) = Real.log (n : ℝ) / a_n ^ η := by
      have hid := convRateSeq_rpow_inv_pow_mul_rpow d hα₀ hη (by omega : 2 ≤ n)
      have haη_ne : a_n ^ η ≠ 0 := (Real.rpow_pos_of_pos ha_pos η).ne'
      calc
        (a_n ^ (1 / α)) ^ d * (n : ℝ)
            = ((a_n ^ (1 / α)) ^ d * a_n ^ η) * (n : ℝ) / a_n ^ η := by field_simp [haη_ne]
        _ = (Real.log (n : ℝ) / (n : ℝ)) * (n : ℝ) / a_n ^ η := by rw [hid]
        _ = Real.log (n : ℝ) / a_n ^ η := by field_simp [hn_pos.ne']
    have haη_pos : 0 < a_n ^ η := Real.rpow_pos_of_pos ha_pos η
    have hM_eta : 16 * (M : ℝ) * a_n ^ η ≤ C_hit :=
      ((lt_div_iff₀' (by positivity : (0 : ℝ) < 16 * (M : ℝ))).mp ha_eta).le
    have h1 : 16 * (M : ℝ) / C_hit ≤ Real.log (n : ℝ) / a_n ^ η := by
      calc
        16 * (M : ℝ) / C_hit ≤ 1 / a_n ^ η := by
          rw [div_le_div_iff₀ hC_hit haη_pos, one_mul]
          exact hM_eta
        _ ≤ Real.log (n : ℝ) / a_n ^ η := div_le_div_of_nonneg_right hlog_ge haη_pos.le
    have h2 : 16 * (M : ℝ) ≤ C_hit * ((a_n ^ (1 / α)) ^ d * (n : ℝ)) := by
      rw [hprod_eq]
      have hmul := mul_le_mul_of_nonneg_left h1 hC_hit.le
      rwa [mul_div_cancel₀ _ hC_hit.ne'] at hmul
    have h3 : p_hit * (n : ℝ) / (2 * (M : ℝ)) ≤ p_hit * (m : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hm_ge hp_hit_pos.le
      rwa [mul_div_assoc'] at h
    have h4 : 8 ≤ p_hit * (n : ℝ) / (2 * (M : ℝ)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (M : ℝ))]
      have h2' : 16 * (M : ℝ) ≤ p_hit * (n : ℝ) := by dsimp [p_hit]; linarith only [h2]
      linarith only [h2']
    linarith only [h3, h4]
  have hK_le : (K_n : ℝ) ≤ p_hit * (m : ℝ) / 4 := Nat.floor_le (by positivity)
  have hK_ge : p_hit * (m : ℝ) / 8 ≤ (K_n : ℝ) := by
    have hlt : p_hit * (m : ℝ) / 4 < (K_n : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hx_ge, hlt]
  have hK_pos : 1 ≤ K_n := Nat.le_floor (by linarith only [hx_ge])
  have hqK_ge : M_exp * Real.log (n : ℝ) ≤ q_n * (K_n : ℝ) := by
    have hq_split : q_n = γ * (2 * C₀) ^ η * a_n ^ η := by
      dsimp [q_n, δ_n]; rw [Real.mul_rpow (by positivity) ha_pos.le]; ring
    have hprod_eq : (n : ℝ) * (a_n ^ (1 / α)) ^ d * a_n ^ η = Real.log (n : ℝ) := by
      have hid := convRateSeq_rpow_inv_pow_mul_rpow d hα₀ hη (by omega : 2 ≤ n)
      calc
        (n : ℝ) * (a_n ^ (1 / α)) ^ d * a_n ^ η
            = (n : ℝ) * ((a_n ^ (1 / α)) ^ d * a_n ^ η) := by ring
        _ = (n : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) := by rw [hid]
        _ = Real.log (n : ℝ) := mul_div_cancel₀ _ hn_pos.ne'
    have hK_n_ge : p_hit * (n : ℝ) / (16 * (M : ℝ)) ≤ (K_n : ℝ) := by
      have h1 : p_hit * (n : ℝ) / (16 * (M : ℝ)) = (p_hit * (n : ℝ) / (2 * (M : ℝ))) / 8 := by
        ring
      have h2 : (p_hit * (n : ℝ) / (2 * (M : ℝ))) / 8 ≤ p_hit * (m : ℝ) / 8 := by
        have h := mul_le_mul_of_nonneg_left hm_ge hp_hit_pos.le
        rw [mul_div_assoc'] at h
        exact div_le_div_of_nonneg_right h (by norm_num)
      exact h1.symm ▸ (h2.trans hK_ge)
    calc
      M_exp * Real.log (n : ℝ)
          ≤ (γ * (2 * C₀) ^ η * C_hit / (16 * (M : ℝ))) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right hM_le (le_trans zero_le_one hlog_ge)
      _ = (γ * (2 * C₀) ^ η * a_n ^ η) * (p_hit * (n : ℝ) / (16 * (M : ℝ))) := by
            dsimp [p_hit]; rw [← hprod_eq]; field_simp
      _ ≤ q_n * (K_n : ℝ) := by
            rw [← hq_split]; exact mul_le_mul_of_nonneg_left hK_n_ge hq_pos.le
  have h1subq_le : (1 - q_n) ^ K_n ≤ (n : ℝ) ^ (-M_exp) := by
    have h1 : 1 - q_n ≤ Real.exp (-q_n) := by linarith only [Real.add_one_le_exp (-q_n)]
    have h2 : (1 - q_n) ^ K_n ≤ Real.exp (-q_n) ^ K_n :=
      pow_le_pow_left₀ (sub_nonneg.mpr hq_le1) h1 K_n
    rw [← Real.exp_nat_mul] at h2
    have h3 : (K_n : ℝ) * (-q_n) ≤ -(M_exp * Real.log (n : ℝ)) := by linarith only [hqK_ge]
    have h4 : Real.exp (-(M_exp * Real.log (n : ℝ))) = (n : ℝ) ^ (-M_exp) := by
      rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ)) (-M_exp)]; ring_nf
    exact h2.trans ((Real.exp_le_exp.mpr h3).trans_eq h4)
  exact ⟨hm_ge, hK_pos, hK_le, h1subq_le⟩

private lemma online_rate_bad_all_exists {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) {𝓧bar : Set (PiLp p (fun _ : Fin d ↦ ℝ))}
    (hcomp_bar : IsCompact 𝓧bar) {r₀ θ : ℝ} (hθ₀ : 0 < θ)
    (hball_bar : ∀ x ∈ 𝓧bar, ∀ r ∈ Set.Ioo 0 r₀,
      θ * (haarPiLp p d (Metric.ball x r)).toReal ≤
        (haarPiLp p d (Metric.ball x r ∩ 𝓧bar)).toReal)
    {x : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)} (hx_meas : ∀ k, Measurable[ℱ k] (x k))
    {N₀ M : ℕ} (hM_pos : 1 ≤ M) (hx_bar : ∀ k, N₀ ≤ k → ∀ᵐ ω ∂P, x k ω ∈ 𝓧bar)
    {C_rs : ℝ} (hC_rs : 0 < C_rs)
    (hdoeb_raw : ∀ k, N₀ < k → ∀ F : Set Ω, MeasurableSet[ℱ k] F → ∀ A ⊆ 𝓧bar, MeasurableSet A →
      C_rs * (haarPiLp p d A).toReal * P.real F ≤ P.real (F ∩ {ω | x (k + M) ω ∈ A}))
    {e : ℕ → Ω → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    {e₁ e₂ η epsbar γ C_cov C₀ M_exp : ℝ} (hη : 0 < η) (hγ : 0 < γ)
    (hC_cov : 0 < C_cov) (hC₀_pos : 0 < C₀)
    (htail_lo : ∀ k, ∀ ε ∈ Set.Ioo 0 epsbar, γ * ε ^ η < P.real {ω | e k ω < e₁ + ε})
    (htail_hi : ∀ k, ∀ ε ∈ Set.Ioo 0 epsbar, γ * ε ^ η < P.real {ω | e₂ - ε < e k ω})
    (hcov : ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      ∃ C_fin : Finset (PiLp p (fun _ : Fin d ↦ ℝ)), (↑C_fin : Set _) ⊆ 𝓧bar ∧
        (∀ x ∈ 𝓧bar, ∃ b ∈ C_fin,
          dist (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking b) < r) ∧
        (C_fin.card : ℝ) ≤ C_cov * r ^ (-((d : ℝ) / α)))
    (hM_le : M_exp ≤ γ * (2 * C₀) ^ η *
      (C_rs * θ * (haarPiLp p d (Metric.ball 0 1)).toReal) / (16 * (M : ℝ)))
    {n : ℕ} (hn3 : 3 ≤ n) (hn_stride : 2 * (N₀ + 1 + M) ≤ n)
    (ha_le1 : convRateSeq d α η n ≤ 1) (ha_r0 : convRateSeq d α η n ^ (1 / α) < r₀)
    (ha_eps : 2 * C₀ * convRateSeq d α η n < epsbar)
    (ha_eta : convRateSeq d α η n ^ η <
      (C_rs * θ * (haarPiLp p d (Metric.ball 0 1)).toReal) / (16 * (M : ℝ))) :
    let a_n : ℝ := convRateSeq d α η n
    let C_hit : ℝ := C_rs * θ * (haarPiLp p d (Metric.ball 0 1)).toReal
    let c_exp : ℝ := C_hit / (8 * (M : ℝ))
    let P₁ : ℝ := ((d : ℝ) + α) / ((d : ℝ) + η * α)
    let badBound : ℝ :=
      C_cov * ((n : ℝ) ^ P₁ * Real.exp (-c_exp * (n : ℝ) * (a_n ^ (1 / α)) ^ d)) +
        2 * C_cov * ((n : ℝ) ^ P₁ * (n : ℝ) ^ (-M_exp))
    ∃ (C_fin : Finset (PiLp p (fun _ : Fin d ↦ ℝ))) (Bad_all : Set Ω),
      (↑C_fin : Set _) ⊆ 𝓧bar ∧
      (∀ z ∈ 𝓧bar, ∃ b ∈ C_fin,
        dist (toSnowflaking z : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking b) < a_n) ∧
      a_n⁻¹ * P.real Bad_all ≤ badBound ∧
      ∀ ω, ω ∉ Bad_all → ∀ b ∈ C_fin,
        ∃ J : Finset ℕ, J.Nonempty ∧ J ⊆ Finset.range (n + 1) ∧
          (∃ i_lo ∈ J, e i_lo ω < e₁ + 2 * C₀ * a_n) ∧
          (∃ i_hi ∈ J, e₂ - 2 * C₀ * a_n < e i_hi ω) ∧
          ∀ i ∈ J,
            dist (toSnowflaking (x i ω) : Metric.Snowflaking _ α hα₀ hα₁)
              (toSnowflaking b) < a_n := by
  classical
  have : (haarPiLp p d).IsAddHaarMeasure := isAddHaarMeasure_haarPiLp p d
  obtain ⟨hv₀, hv_top⟩ := haarPiLp_ball_zero_pos_and_ne_top p d
  intro a_n C_hit c_exp P₁ badBound
  have hC_hit : 0 < C_hit := mul_pos (mul_pos hC_rs hθ₀) (ENNReal.toReal_pos hv₀.ne' hv_top)
  have ha_pos : 0 < a_n := convRateSeq_pos_of_two_le d (by omega)
  have har_pos : 0 < a_n ^ (1 / α) := Real.rpow_pos_of_pos ha_pos _
  set δ_n : ℝ := 2 * C₀ * a_n
  have hδ_pos : 0 < δ_n := by positivity
  set q_n : ℝ := γ * δ_n ^ η
  have hq_pos : 0 < q_n := by positivity
  have hq_lo_all : ∀ k, q_n ≤ P.real {ω | e k ω < e₁ + δ_n} := fun k ↦
    (htail_lo k δ_n ⟨hδ_pos, ha_eps⟩).le
  have hq_hi_all : ∀ k, q_n ≤ P.real {ω | e₂ - δ_n < e k ω} := fun k ↦
    (htail_hi k δ_n ⟨hδ_pos, ha_eps⟩).le
  have hq_le1 : q_n ≤ 1 := (hq_lo_all 0).trans measureReal_le_one
  set m : ℕ := (n - (N₀ + 1)) / M
  set p_hit : ℝ := C_hit * (a_n ^ (1 / α)) ^ d
  have hp_hit_pos : 0 < p_hit := by positivity
  set K_n : ℕ := Nat.floor (p_hit * (m : ℝ) / 4)
  obtain ⟨hm_ge, hK_pos, hK_le, h1subq_le⟩ := online_rate_n_arith hα₀ hη hM_pos hn3 hn_stride
    hγ hC₀_pos hC_hit hM_le ha_eta hq_le1
  have hp_hit_le1 : p_hit ≤ 1 := by
    obtain ⟨b₀, hb₀_mem⟩ : 𝓧bar.Nonempty := by
      obtain ⟨ω₀, hω₀⟩ := (hx_bar N₀ le_rfl).exists
      exact ⟨x N₀ ω₀, hω₀⟩
    have hball_vol : (haarPiLp p d (Metric.ball b₀ (a_n ^ (1 / α)))).toReal =
        (a_n ^ (1 / α)) ^ d * (haarPiLp p d (Metric.ball 0 1)).toReal := by
      rw [haarPiLp_ball_of_pos b₀ har_pos, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg har_pos.le d)]
    have hreg0 := hball_bar b₀ hb₀_mem (a_n ^ (1 / α)) ⟨har_pos, ha_r0⟩
    have hdoeb0 := hdoeb_raw (N₀ + 1) (Nat.lt_succ_self N₀) Set.univ MeasurableSet.univ
      (Metric.ball b₀ (a_n ^ (1 / α)) ∩ 𝓧bar) Set.inter_subset_right
      (Metric.isOpen_ball.measurableSet.inter hcomp_bar.isClosed.measurableSet)
    rw [probReal_univ, mul_one] at hdoeb0
    have hprob1 : P.real (Set.univ ∩ {ω | x (N₀ + 1 + M) ω ∈
        Metric.ball b₀ (a_n ^ (1 / α)) ∩ 𝓧bar}) ≤ 1 := measureReal_le_one
    calc
      p_hit = C_rs * (θ * (haarPiLp p d (Metric.ball b₀ (a_n ^ (1 / α)))).toReal) := by
            dsimp [p_hit, C_hit]; rw [hball_vol]; ring
      _ ≤ C_rs * (haarPiLp p d (Metric.ball b₀ (a_n ^ (1 / α)) ∩ 𝓧bar)).toReal :=
            mul_le_mul_of_nonneg_left hreg0 hC_rs.le
      _ ≤ 1 := hdoeb0.trans hprob1
  obtain ⟨C_fin, hC_sub, hC_ball, hC_card⟩ := hcov a_n ⟨ha_pos, ha_le1⟩
  have hcard_inv : (C_fin.card : ℝ) * a_n⁻¹ ≤ C_cov * (n : ℝ) ^ P₁ := by
    have hpow_eq : (a_n ^ (1 / α)) ^ (-((d : ℝ))) = a_n ^ (-((d : ℝ) / α)) := by
      rw [← Real.rpow_mul ha_pos.le]; congr 1; ring
    have hinv_le := convRateSeq_inv_mul_rpow_inv_neg_le d hα₀ hη hn3
    change a_n⁻¹ * (a_n ^ (1 / α)) ^ (-((d : ℝ))) ≤ (n : ℝ) ^ P₁ at hinv_le
    rw [hpow_eq] at hinv_le
    calc
      (C_fin.card : ℝ) * a_n⁻¹ ≤ (C_cov * a_n ^ (-((d : ℝ) / α))) * a_n⁻¹ :=
        mul_le_mul_of_nonneg_right hC_card (inv_nonneg.mpr ha_pos.le)
      _ = C_cov * (a_n⁻¹ * a_n ^ (-((d : ℝ) / α))) := by ring
      _ ≤ C_cov * (n : ℝ) ^ P₁ := mul_le_mul_of_nonneg_left hinv_le hC_cov.le
  let t : ℕ → ℕ := fun j ↦ N₀ + 1 + (j + 1) * M
  let s_filt : ℕ → ℕ := fun j ↦ N₀ + 1 + j * M
  have hts : ∀ i j, i < j → t i ≤ s_filt j := fun i j hij ↦ strided_filtration_ineq i j hij
  have ht_lt : ∀ j ∈ Finset.range m, t j < n + 1 := fun j hj ↦ by
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hmul : (j + 1) * M ≤ m * M := Nat.mul_le_mul_right M hj_lt
    have hdiv_le : m * M ≤ n - (N₀ + 1) := Nat.div_mul_le_self _ M
    dsimp [t]; omega
  have ht_mono : Monotone t := fun i j hij ↦ by dsimp [t]; nlinarith
  let 𝒢 : Filtration ℕ mΩ :=
    { seq := fun j ↦ ℱ (t j)
      mono' := fun _ _ hij ↦ ℱ.mono (ht_mono hij)
      le' := fun j ↦ ℱ.le (t j) }
  have he'_meas : ∀ j, Measurable[𝒢 (j + 1)] (fun ω ↦ e (t j) ω) := fun j ↦ by
    change Measurable[ℱ (t (j + 1))] (fun ω ↦ e (t j) ω)
    exact (he_meas (t j)).mono (ℱ.mono (by dsimp [t]; nlinarith)) le_rfl
  have he'_indep : ∀ j, Indep (𝒢 j) (MeasurableSpace.comap (fun ω ↦ e (t j) ω) inferInstance) P :=
    fun j ↦ he_indep (t j)
  let hitB : PiLp p (fun _ : Fin d ↦ ℝ) → Ω → Finset ℕ := fun b ω ↦
    (Finset.range m).filter fun j ↦ x (t j) ω ∈ Metric.ball b (a_n ^ (1 / α)) ∩ 𝓧bar
  let T_lo : Set ℝ := {y | y < e₁ + δ_n}
  let T_hi : Set ℝ := {y | e₂ - δ_n < y}
  let BadHit : PiLp p (fun _ : Fin d ↦ ℝ) → Set Ω := fun b ↦ {ω | (hitB b ω).card < K_n}
  let BadLo : PiLp p (fun _ : Fin d ↦ ℝ) → Set Ω := fun b ↦
    {ω | K_n ≤ (hitB b ω).card ∧ ∀ j ∈ hitB b ω, e (t j) ω ∉ T_lo}
  let BadHi : PiLp p (fun _ : Fin d ↦ ℝ) → Set Ω := fun b ↦
    {ω | K_n ≤ (hitB b ω).card ∧ ∀ j ∈ hitB b ω, e (t j) ω ∉ T_hi}
  let Bad_all : Set Ω :=
    (⋃ b ∈ C_fin, BadHit b) ∪ (⋃ b ∈ C_fin, BadLo b) ∪ (⋃ b ∈ C_fin, BadHi b)
  have hBadHit_b : ∀ b ∈ C_fin,
      P.real (BadHit b) ≤ Real.exp (-c_exp * (n : ℝ) * (a_n ^ (1 / α)) ^ d) := by
    intro b hb
    let B_b : ℕ → Set Ω := fun j ↦ {ω | x (t j) ω ∈ Metric.ball b (a_n ^ (1 / α)) ∩ 𝓧bar}
    have hA_meas : MeasurableSet (Metric.ball b (a_n ^ (1 / α)) ∩ 𝓧bar) :=
      Metric.isOpen_ball.measurableSet.inter hcomp_bar.isClosed.measurableSet
    have hB_meas : ∀ j, MeasurableSet[ℱ (t j)] (B_b j) := fun j ↦ (hx_meas (t j)) hA_meas
    have hdoeb_b : ∀ j F, MeasurableSet[ℱ (s_filt j)] F →
        p_hit * P.real F ≤ P.real (F ∩ B_b j) := fun j F hF ↦ by
      have hgt : N₀ < s_filt j := by dsimp [s_filt]; omega
      have hraw := hdoeb_raw (s_filt j) hgt F hF (Metric.ball b (a_n ^ (1 / α)) ∩ 𝓧bar)
        Set.inter_subset_right hA_meas
      have hball_vol : (haarPiLp p d (Metric.ball b (a_n ^ (1 / α)))).toReal =
          (a_n ^ (1 / α)) ^ d * (haarPiLp p d (Metric.ball 0 1)).toReal := by
        rw [haarPiLp_ball_of_pos b har_pos, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (pow_nonneg har_pos.le d)]
      have hreg_b := hball_bar b (hC_sub hb) (a_n ^ (1 / α)) ⟨har_pos, ha_r0⟩
      have hp_le : p_hit ≤ C_rs * (haarPiLp p d (Metric.ball b (a_n ^ (1 / α)) ∩ 𝓧bar)).toReal := by
        calc
          p_hit = C_rs * (θ * (haarPiLp p d (Metric.ball b (a_n ^ (1 / α)))).toReal) := by
                dsimp [p_hit, C_hit]; rw [hball_vol]; ring
          _ ≤ C_rs * (haarPiLp p d (Metric.ball b (a_n ^ (1 / α)) ∩ 𝓧bar)).toReal :=
                mul_le_mul_of_nonneg_left hreg_b hC_rs.le
      have hF_nn : 0 ≤ P.real F := measureReal_nonneg
      have hm_eq : s_filt j + M = t j := by dsimp [s_filt, t]; ring
      rw [hm_eq] at hraw
      exact (mul_le_mul_of_nonneg_right hp_le hF_nn).trans hraw
    have hdb := prob_doeblin_badHit_le ℱ hts hB_meas hp_hit_le1 hdoeb_b m K_n hK_le
    change P.real (BadHit b) ≤ Real.exp (-(p_hit * (m : ℝ)) / 4) at hdb
    refine hdb.trans (Real.exp_le_exp.mpr ?_)
    have h2 : c_exp * (n : ℝ) * (a_n ^ (1 / α)) ^ d ≤ p_hit * (m : ℝ) / 4 := by
      have hm_mul : p_hit * ((n : ℝ) / (2 * (M : ℝ))) ≤ p_hit * (m : ℝ) :=
        mul_le_mul_of_nonneg_left hm_ge hp_hit_pos.le
      have hdiv : c_exp * (n : ℝ) * (a_n ^ (1 / α)) ^ d =
          p_hit * ((n : ℝ) / (2 * (M : ℝ))) / 4 := by
        dsimp [c_exp, p_hit]; ring
      rw [hdiv]
      exact div_le_div_of_nonneg_right hm_mul (by norm_num)
    linarith only [h2]
  have hBadLo_b : ∀ b ∈ C_fin, P.real (BadLo b) ≤ (n : ℝ) ^ (-M_exp) := by
    intro b _
    have hA_meas : MeasurableSet (Metric.ball b (a_n ^ (1 / α)) ∩ 𝓧bar) :=
      Metric.isOpen_ball.measurableSet.inter hcomp_bar.isClosed.measurableSet
    have hpr := prob_online_goodHit_badNoise_le 𝒢
      (A := fun j ↦ {ω | x (t j) ω ∈ Metric.ball b (a_n ^ (1 / α)) ∩ 𝓧bar})
      (fun j ↦ (hx_meas (t j)) hA_meas) he'_meas he'_indep measurableSet_Iio hq_pos.le
      (fun j ↦ hq_lo_all (t j)) m K_n
    exact hpr.trans h1subq_le
  have hBadHi_b : ∀ b ∈ C_fin, P.real (BadHi b) ≤ (n : ℝ) ^ (-M_exp) := by
    intro b _
    have hA_meas : MeasurableSet (Metric.ball b (a_n ^ (1 / α)) ∩ 𝓧bar) :=
      Metric.isOpen_ball.measurableSet.inter hcomp_bar.isClosed.measurableSet
    have hpr := prob_online_goodHit_badNoise_le 𝒢
      (A := fun j ↦ {ω | x (t j) ω ∈ Metric.ball b (a_n ^ (1 / α)) ∩ 𝓧bar})
      (fun j ↦ (hx_meas (t j)) hA_meas) he'_meas he'_indep measurableSet_Ioi hq_pos.le
      (fun j ↦ hq_hi_all (t j)) m K_n
    exact hpr.trans h1subq_le
  have hBad_prob : a_n⁻¹ * P.real Bad_all ≤ badBound := by
    have h1 : P.real (⋃ b ∈ C_fin, BadHit b) ≤
        (C_fin.card : ℝ) * Real.exp (-c_exp * (n : ℝ) * (a_n ^ (1 / α)) ^ d) := by
      refine (measureReal_biUnion_finset_le C_fin BadHit).trans ?_
      calc
        ∑ b ∈ C_fin, P.real (BadHit b)
            ≤ ∑ _b ∈ C_fin, Real.exp (-c_exp * (n : ℝ) * (a_n ^ (1 / α)) ^ d) :=
              Finset.sum_le_sum fun b hb ↦ hBadHit_b b hb
        _ = (C_fin.card : ℝ) * Real.exp (-c_exp * (n : ℝ) * (a_n ^ (1 / α)) ^ d) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : P.real (⋃ b ∈ C_fin, BadLo b) ≤ (C_fin.card : ℝ) * (n : ℝ) ^ (-M_exp) := by
      refine (measureReal_biUnion_finset_le C_fin BadLo).trans ?_
      calc
        ∑ b ∈ C_fin, P.real (BadLo b) ≤ ∑ _b ∈ C_fin, (n : ℝ) ^ (-M_exp) :=
          Finset.sum_le_sum fun b hb ↦ hBadLo_b b hb
        _ = (C_fin.card : ℝ) * (n : ℝ) ^ (-M_exp) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : P.real (⋃ b ∈ C_fin, BadHi b) ≤ (C_fin.card : ℝ) * (n : ℝ) ^ (-M_exp) := by
      refine (measureReal_biUnion_finset_le C_fin BadHi).trans ?_
      calc
        ∑ b ∈ C_fin, P.real (BadHi b) ≤ ∑ _b ∈ C_fin, (n : ℝ) ^ (-M_exp) :=
          Finset.sum_le_sum fun b hb ↦ hBadHi_b b hb
        _ = (C_fin.card : ℝ) * (n : ℝ) ^ (-M_exp) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hunion : P.real Bad_all ≤
        P.real (⋃ b ∈ C_fin, BadHit b) + P.real (⋃ b ∈ C_fin, BadLo b) +
          P.real (⋃ b ∈ C_fin, BadHi b) :=
      (measureReal_union_le (μ := P) _ _).trans
        (add_le_add (measureReal_union_le (μ := P) _ _) le_rfl)
    have hsum_le : P.real Bad_all ≤
        (C_fin.card : ℝ) * Real.exp (-c_exp * (n : ℝ) * (a_n ^ (1 / α)) ^ d) +
          2 * ((C_fin.card : ℝ) * (n : ℝ) ^ (-M_exp)) :=
      (hunion.trans (add_le_add (add_le_add h1 h2) h3)).trans_eq (by ring)
    calc
      a_n⁻¹ * P.real Bad_all
          ≤ a_n⁻¹ * ((C_fin.card : ℝ) * Real.exp (-c_exp * (n : ℝ) * (a_n ^ (1 / α)) ^ d) +
              2 * ((C_fin.card : ℝ) * (n : ℝ) ^ (-M_exp))) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr ha_pos.le)
      _ = ((C_fin.card : ℝ) * a_n⁻¹) * Real.exp (-c_exp * (n : ℝ) * (a_n ^ (1 / α)) ^ d) +
            2 * (((C_fin.card : ℝ) * a_n⁻¹) * (n : ℝ) ^ (-M_exp)) := by ring
      _ ≤ (C_cov * (n : ℝ) ^ P₁) * Real.exp (-c_exp * (n : ℝ) * (a_n ^ (1 / α)) ^ d) +
            2 * ((C_cov * (n : ℝ) ^ P₁) * (n : ℝ) ^ (-M_exp)) := by gcongr
      _ = badBound := by dsimp [badBound]; ring
  refine ⟨C_fin, Bad_all, hC_sub, hC_ball, hBad_prob, fun ω hnbad b hbC ↦ ?_⟩
  simp only [Bad_all, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnbad
  obtain ⟨⟨hbv, hblo⟩, hbhi⟩ := hnbad
  have hhit_ge : K_n ≤ (hitB b ω).card := not_lt.mp fun hlt ↦ hbv b hbC hlt
  have hhit_ne : (hitB b ω).Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hK_pos hhit_ge)
  have hlo_ex : ∃ j_lo ∈ hitB b ω, e (t j_lo) ω < e₁ + δ_n := by
    by_contra hnone; push Not at hnone
    exact hblo b hbC ⟨hhit_ge, fun j hj ↦ not_lt.mpr (hnone j hj)⟩
  have hhi_ex : ∃ j_hi ∈ hitB b ω, e₂ - δ_n < e (t j_hi) ω := by
    by_contra hnone; push Not at hnone
    exact hbhi b hbC ⟨hhit_ge, fun j hj ↦ not_lt.mpr (hnone j hj)⟩
  refine ⟨(hitB b ω).image t, hhit_ne.image t, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [Finset.mem_image] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    exact Finset.mem_range.mpr (ht_lt j (Finset.mem_filter.mp hj).1)
  · obtain ⟨j_lo, hj_lo, hej_lo⟩ := hlo_ex
    exact ⟨t j_lo, Finset.mem_image_of_mem t hj_lo, hej_lo⟩
  · obtain ⟨j_hi, hj_hi, hej_hi⟩ := hhi_ex
    exact ⟨t j_hi, Finset.mem_image_of_mem t hj_hi, hej_hi⟩
  · intro i hi
    rw [Finset.mem_image] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    have hmem : x (t j) ω ∈ Metric.ball b (a_n ^ (1 / α)) := (Finset.mem_filter.mp hj).2.1
    rw [dist_toSnowflaking_toSnowflaking]
    calc
      dist (x (t j) ω) b ^ α < (a_n ^ (1 / α)) ^ α := Real.rpow_lt_rpow dist_nonneg hmem hα₀
      _ = a_n := by rw [← Real.rpow_mul ha_pos.le, one_div_mul_cancel hα₀.ne', Real.rpow_one]

private lemma online_rate_expectation_step {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) {𝓧_all 𝓧bar : Set (PiLp p (fun _ : Fin d ↦ ℝ))}
    (hsub_bar : 𝓧bar ⊆ 𝓧_all) {x : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)}
    (hx_meas : ∀ k, Measurable[ℱ k] (x k)) (hx_all : ∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧_all)
    {e : ℕ → Ω → ℝ} {e₁ e₂ : ℝ} (hae_e : ∀ k, ∀ᵐ ω ∂P, e k ω ∈ Set.Icc e₁ e₂)
    {Lstar : ℝ≥0} {L : ℝ} (pred : (I : Finset ℕ) → I.Nonempty →
      (ℕ → Metric.Snowflaking (PiLp p (fun _ : Fin d ↦ ℝ)) α hα₀ hα₁) → (ℕ → ℝ) → ℝ →
      Metric.Snowflaking (PiLp p (fun _ : Fin d ↦ ℝ)) α hα₀ hα₁ → ℝ)
    (hpred_meas : ∀ (I : Finset ℕ) (hI : I.Nonempty) (n : ℕ)
      (f_ext : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ), Measurable f_ext →
      AEMeasurable (fun ω ↦ pred I hI (fun i ↦ toSnowflaking (x i ω))
        (fun i ↦ f_ext (x i ω) + e i ω) L (toSnowflaking (x (n + 1) ω))) P)
    (hpred_ext : ∀ (I : Finset ℕ) (hI : I.Nonempty)
      (s₀ : ℕ → Metric.Snowflaking (PiLp p (fun _ : Fin d ↦ ℝ)) α hα₀ hα₁)
      (y₁ y₂ : ℕ → ℝ), (∀ i ∈ I, y₁ i = y₂ i) → ∀ z, pred I hI s₀ y₁ L z = pred I hI s₀ y₂ L z)
    (hL : (Lstar : ℝ) ≤ L) {K_glob : ℝ} (hK_glob : 0 ≤ K_glob)
    (hglob : ∀ (I : Finset ℕ) (hI : I.Nonempty) (s₀ : ℕ → PiLp p (fun _ : Fin d ↦ ℝ))
      (f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ) (e₀ : ℕ → ℝ),
      LipschitzOnWith Lstar (f ∘ ofSnowflaking)
        (toSnowflaking '' 𝓧_all : Set (Metric.Snowflaking _ α hα₀ hα₁)) →
      (∀ i ∈ I, e₀ i ∈ Set.Icc e₁ e₂) → (∀ i ∈ I, s₀ i ∈ 𝓧_all) →
      ∀ z ∈ 𝓧_all, |pred I hI (fun i ↦ toSnowflaking (s₀ i)) (fun i ↦ f (s₀ i) + e₀ i) L
        (toSnowflaking z) - f z| ≤ K_glob)
    (hloc : ∀ (I J : Finset ℕ) (hJ : J.Nonempty) (hJI : J ⊆ I)
      (s₀ : ℕ → PiLp p (fun _ : Fin d ↦ ℝ)) (f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ)
      (e₀ : ℕ → ℝ) (δ r : ℝ),
      LipschitzOnWith Lstar (f ∘ ofSnowflaking)
        (toSnowflaking '' 𝓧_all : Set (Metric.Snowflaking _ α hα₀ hα₁)) →
      (∀ i ∈ I, e₀ i ∈ Set.Icc e₁ e₂) → (∀ i ∈ I, s₀ i ∈ 𝓧_all) →
      (∃ i_lo ∈ J, e₀ i_lo < e₁ + δ) → (∃ i_hi ∈ J, e₂ - δ < e₀ i_hi) →
      ∀ (z b : PiLp p (fun _ : Fin d ↦ ℝ)), z ∈ 𝓧_all → b ∈ 𝓧_all →
        dist (toSnowflaking z : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking b) < r →
        (∀ i ∈ J, dist (toSnowflaking (s₀ i) : Metric.Snowflaking _ α hα₀ hα₁)
          (toSnowflaking b) < r) →
        |pred I (hJ.mono hJI) (fun i ↦ toSnowflaking (s₀ i)) (fun i ↦ f (s₀ i) + e₀ i) L
          (toSnowflaking z) - f z| ≤ δ + 2 * ((Lstar : ℝ) + L) * r)
    {n : ℕ} {a_n C₀ C_res : ℝ} (ha_pos : 0 < a_n) (hC₀_pos : 0 < C₀)
    (hx_n1_bar : ∀ᵐ ω ∂P, x (n + 1) ω ∈ 𝓧bar)
    {C_fin : Finset (PiLp p (fun _ : Fin d ↦ ℝ))} {Bad_all : Set Ω}
    (hC_sub : (↑C_fin : Set _) ⊆ 𝓧bar)
    (hC_ball : ∀ z ∈ 𝓧bar, ∃ b ∈ C_fin,
      dist (toSnowflaking z : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking b) < a_n)
    (hBad_out : ∀ ω, ω ∉ Bad_all → ∀ b ∈ C_fin,
      ∃ J : Finset ℕ, J.Nonempty ∧ J ⊆ Finset.range (n + 1) ∧
        (∃ i_lo ∈ J, e i_lo ω < e₁ + 2 * C₀ * a_n) ∧
        (∃ i_hi ∈ J, e₂ - 2 * C₀ * a_n < e i_hi ω) ∧
        ∀ i ∈ J,
          dist (toSnowflaking (x i ω) : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking b) < a_n)
    (hBad_bound : 2 * C₀ + 2 * ((Lstar : ℝ) + L) + K_glob * (a_n⁻¹ * P.real Bad_all) ≤ C_res)
    {f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ}
    (hf_lip : LipschitzOnWith Lstar (f ∘ ofSnowflaking)
      (toSnowflaking '' 𝓧_all : Set (Metric.Snowflaking _ α hα₀ hα₁))) :
    a_n⁻¹ * ∫ ω, |f (x (n + 1) ω) -
      pred (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ toSnowflaking (x i ω)) (fun i ↦ f (x i ω) + e i ω) L
        (toSnowflaking (x (n + 1) ω))| ∂P ≤ C_res := by
  let E : Ω → ℝ := fun ω ↦ |f (x (n + 1) ω) -
    pred (Finset.range (n + 1)) (rangeSucc_nonempty n)
      (fun i ↦ toSnowflaking (x i ω)) (fun i ↦ f (x i ω) + e i ω) L
      (toSnowflaking (x (n + 1) ω))|
  have hE_aem : AEMeasurable E P := by
    have hsm := aemeasurable_predictor_diff_at hα₀ hα₁
      (fun k ↦ (hx_meas k).mono (ℱ.le k) le_rfl) hx_all hf_lip n L pred
      (fun I hI f_ext hf_ext ↦ hpred_meas I hI n f_ext hf_ext) hpred_ext
    exact continuous_abs.measurable.comp_aemeasurable hsm.neg.aemeasurable |>.congr
      (ae_of_all _ fun ω ↦ by simp [E])
  let goodAE : Set Ω :=
    {ω | (∀ i ∈ Finset.range (n + 2), x i ω ∈ 𝓧_all) ∧
      x (n + 1) ω ∈ 𝓧bar ∧ (∀ i ∈ Finset.range (n + 1), e i ω ∈ Set.Icc e₁ e₂)}
  have hgoodAE : ∀ᵐ ω ∂P, ω ∈ goodAE :=
    ((Filter.eventually_all_finset (Finset.range (n + 2))).mpr fun i _ ↦ hx_all i).and
      (hx_n1_bar.and
        ((Filter.eventually_all_finset (Finset.range (n + 1))).mpr fun i _ ↦ hae_e i))
  have hE_le_K : ∀ᵐ ω ∂P, E ω ≤ K_glob := by
    filter_upwards [hgoodAE] with ω ⟨hxω, _, heω⟩
    rw [show E ω = |pred (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ toSnowflaking (x i ω)) (fun i ↦ f (x i ω) + e i ω) L
        (toSnowflaking (x (n + 1) ω)) - f (x (n + 1) ω)| from abs_sub_comm _ _]
    exact hglob (Finset.range (n + 1)) (rangeSucc_nonempty n) (fun i ↦ x i ω) f (fun i ↦ e i ω)
      hf_lip heω (fun i hi ↦ hxω i (Finset.mem_range.mpr (by
        have := Finset.mem_range.mp hi; omega)))
      (x (n + 1) ω) (hxω (n + 1) (Finset.mem_range.mpr (Nat.lt_succ_self _)))
  have hE_int : Integrable E P := by
    refine Integrable.mono' (integrable_const K_glob) hE_aem.aestronglyMeasurable ?_
    filter_upwards [hE_le_K] with ω hω
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact hω
  let locBound : ℝ := (2 * C₀ + 2 * ((Lstar : ℝ) + L)) * a_n
  have hloc_nn : 0 ≤ locBound :=
    mul_nonneg (by linarith [Lstar.coe_nonneg]) ha_pos.le
  obtain ⟨E', hE'_meas, hEE'⟩ := hE_aem
  let S_bad : Set Ω := {ω | locBound < E' ω}
  have hS_bad_meas : MeasurableSet S_bad := measurableSet_lt measurable_const hE'_meas
  have hS_bad_sub : ∀ ω, ω ∈ S_bad → ω ∈ goodAE ∩ {ω | E ω = E' ω} → ω ∈ Bad_all := by
    intro ω hωS ⟨⟨hxω, hxn1_bar, heω⟩, hEeq⟩
    by_contra hnbad
    obtain ⟨b, hbC, hxb⟩ := hC_ball (x (n + 1) ω) hxn1_bar
    obtain ⟨J, hJ_ne, hJI, hlo_J, hhi_J, hball_snow⟩ := hBad_out ω hnbad b hbC
    have hpt := hloc (Finset.range (n + 1)) J hJ_ne hJI (fun i ↦ x i ω) f (fun i ↦ e i ω)
      (2 * C₀ * a_n) a_n hf_lip heω (fun i hi ↦ hxω i (Finset.mem_range.mpr (by
        have := Finset.mem_range.mp hi; omega)))
      hlo_J hhi_J (x (n + 1) ω) b (hsub_bar hxn1_bar) (hsub_bar (hC_sub hbC)) hxb hball_snow
    have hE_le : E ω ≤ locBound := by
      rw [show E ω = |pred (Finset.range (n + 1)) (rangeSucc_nonempty n)
          (fun i ↦ toSnowflaking (x i ω)) (fun i ↦ f (x i ω) + e i ω) L
          (toSnowflaking (x (n + 1) ω)) - f (x (n + 1) ω)| from abs_sub_comm _ _]
      exact hpt.trans_eq (by dsimp [locBound]; ring)
    change locBound < E' ω at hωS
    rw [← hEeq] at hωS
    exact absurd hE_le (not_le.mpr hωS)
  have hP_Sbad : P.real S_bad ≤ P.real Bad_all := by
    have hC_sub_eq : S_bad ⊆ Bad_all ∪ (goodAE ∩ {ω | E ω = E' ω})ᶜ := fun ω hωS ↦ by
      by_cases hωC : ω ∈ goodAE ∩ {ω | E ω = E' ω}
      · exact Or.inl (hS_bad_sub ω hωS hωC)
      · exact Or.inr hωC
    have hnull : P (goodAEᶜ ∪ {ω | E ω = E' ω}ᶜ) = 0 := by
      rw [← Set.compl_inter]
      exact ae_iff.mp (hgoodAE.and hEE')
    calc
      P.real S_bad ≤ P.real (Bad_all ∪ (goodAE ∩ {ω | E ω = E' ω})ᶜ) :=
        measureReal_mono hC_sub_eq (measure_ne_top P _)
      _ ≤ P.real Bad_all + P.real (goodAE ∩ {ω | E ω = E' ω})ᶜ :=
        measureReal_union_le (μ := P) _ _
      _ = P.real Bad_all := by simp [Measure.real, hnull]
  have hE_bound_ae : ∀ᵐ ω ∂P, E ω ≤ locBound + K_glob * S_bad.indicator (fun _ ↦ (1 : ℝ)) ω := by
    filter_upwards [hE_le_K, hEE'] with ω hωK hωeq
    by_cases hmem : ω ∈ S_bad
    · rw [Set.indicator_of_mem hmem, mul_one]; linarith only [hωK, hloc_nn]
    · rw [Set.indicator_of_notMem hmem, mul_zero, add_zero]
      have hle : E' ω ≤ locBound := not_lt.mp hmem
      linarith only [hωeq, hle]
  have hrhs_int : Integrable (fun ω ↦ locBound + K_glob * S_bad.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    (integrable_const locBound).add (((integrable_const (1 : ℝ)).indicator hS_bad_meas).const_mul _)
  have hint_le : ∫ ω, E ω ∂P ≤ locBound + K_glob * P.real Bad_all := by
    calc
      ∫ ω, E ω ∂P ≤ ∫ ω, (locBound + K_glob * S_bad.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P :=
        integral_mono_ae hE_int hrhs_int hE_bound_ae
      _ = (∫ _, locBound ∂P) + K_glob * ∫ ω, S_bad.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
        rw [integral_add (integrable_const _)
          (((integrable_const (1 : ℝ)).indicator hS_bad_meas).const_mul _)]
        congr 1; exact integral_const_mul K_glob _
      _ = locBound + K_glob * P.real S_bad := by
        rw [integral_const, probReal_univ, one_smul, integral_indicator hS_bad_meas,
          setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ locBound + K_glob * P.real Bad_all :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hP_Sbad hK_glob)
  calc
    a_n⁻¹ * ∫ ω, E ω ∂P ≤ a_n⁻¹ * (locBound + K_glob * P.real Bad_all) :=
      mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr ha_pos.le)
    _ = 2 * C₀ + 2 * ((Lstar : ℝ) + L) + K_glob * (a_n⁻¹ * P.real Bad_all) := by
      dsimp [locBound]; field_simp [ha_pos.ne']
    _ ≤ C_res := hBad_bound

/-- Unified causal online convergence rate under `IsRegularSampling` for any predictor family
satisfying measurability, coordinate-restriction, global boundedness, and local covering
estimates. -/
lemma online_rate_of_predictor {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {𝓧_all 𝓧bar : Set (PiLp p (fun _ : Fin d ↦ ℝ))} (hsub_bar : 𝓧bar ⊆ 𝓧_all)
    (h𝓧bar : HasRegularBallGeom 𝓧bar)
    {x : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)} (hx_meas : ∀ k, Measurable[ℱ k] (x k))
    (hx_all : ∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧_all)
    (hreg : IsRegularSampling ℱ x P 𝓧bar)
    {e : ℕ → Ω → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    (hindep_e : iIndepFun e P)
    {e₁ e₂ η : ℝ} (hη : 0 < η) (hae_e : ∀ k, ∀ᵐ ω ∂P, e k ω ∈ Set.Icc e₁ e₂)
    {epsbar γ : ℝ} (heps : 0 < epsbar) (hγ : 0 < γ)
    (htail_lo : ∀ k, ∀ ε ∈ Set.Ioo 0 epsbar, γ * ε ^ η < P.real {ω | e k ω < e₁ + ε})
    (htail_hi : ∀ k, ∀ ε ∈ Set.Ioo 0 epsbar, γ * ε ^ η < P.real {ω | e₂ - ε < e k ω})
    {Lstar : ℝ≥0} {L : ℝ} (hL : (Lstar : ℝ) ≤ L)
    (pred : (I : Finset ℕ) → I.Nonempty →
      (ℕ → Metric.Snowflaking (PiLp p (fun _ : Fin d ↦ ℝ)) α hα₀ hα₁) → (ℕ → ℝ) → ℝ →
      Metric.Snowflaking (PiLp p (fun _ : Fin d ↦ ℝ)) α hα₀ hα₁ → ℝ)
    (hpred_meas : ∀ (I : Finset ℕ) (hI : I.Nonempty) (n : ℕ)
      (f_ext : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ), Measurable f_ext →
      AEMeasurable (fun ω ↦ pred I hI (fun i ↦ toSnowflaking (x i ω))
        (fun i ↦ f_ext (x i ω) + e i ω) L (toSnowflaking (x (n + 1) ω))) P)
    (hpred_ext : ∀ (I : Finset ℕ) (hI : I.Nonempty)
      (s₀ : ℕ → Metric.Snowflaking (PiLp p (fun _ : Fin d ↦ ℝ)) α hα₀ hα₁)
      (y₁ y₂ : ℕ → ℝ), (∀ i ∈ I, y₁ i = y₂ i) → ∀ z, pred I hI s₀ y₁ L z = pred I hI s₀ y₂ L z)
    {K_glob : ℝ} (hK_glob : 0 ≤ K_glob)
    (hglob : ∀ (I : Finset ℕ) (hI : I.Nonempty) (s₀ : ℕ → PiLp p (fun _ : Fin d ↦ ℝ))
      (f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ) (e₀ : ℕ → ℝ),
      LipschitzOnWith Lstar (f ∘ ofSnowflaking)
        (toSnowflaking '' 𝓧_all : Set (Metric.Snowflaking _ α hα₀ hα₁)) →
      (∀ i ∈ I, e₀ i ∈ Set.Icc e₁ e₂) → (∀ i ∈ I, s₀ i ∈ 𝓧_all) →
      ∀ z ∈ 𝓧_all, |pred I hI (fun i ↦ toSnowflaking (s₀ i)) (fun i ↦ f (s₀ i) + e₀ i) L
        (toSnowflaking z) - f z| ≤ K_glob)
    (hloc : ∀ (I J : Finset ℕ) (hJ : J.Nonempty) (hJI : J ⊆ I)
      (s₀ : ℕ → PiLp p (fun _ : Fin d ↦ ℝ)) (f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ)
      (e₀ : ℕ → ℝ) (δ r : ℝ),
      LipschitzOnWith Lstar (f ∘ ofSnowflaking)
        (toSnowflaking '' 𝓧_all : Set (Metric.Snowflaking _ α hα₀ hα₁)) →
      (∀ i ∈ I, e₀ i ∈ Set.Icc e₁ e₂) → (∀ i ∈ I, s₀ i ∈ 𝓧_all) →
      (∃ i_lo ∈ J, e₀ i_lo < e₁ + δ) → (∃ i_hi ∈ J, e₂ - δ < e₀ i_hi) →
      ∀ (z b : PiLp p (fun _ : Fin d ↦ ℝ)), z ∈ 𝓧_all → b ∈ 𝓧_all →
        dist (toSnowflaking z : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking b) < r →
        (∀ i ∈ J, dist (toSnowflaking (s₀ i) : Metric.Snowflaking _ α hα₀ hα₁)
          (toSnowflaking b) < r) →
        |pred I (hJ.mono hJI) (fun i ↦ toSnowflaking (s₀ i)) (fun i ↦ f (s₀ i) + e₀ i) L
          (toSnowflaking z) - f z| ≤ δ + 2 * ((Lstar : ℝ) + L) * r) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, ∀ (f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ),
        LipschitzOnWith Lstar (f ∘ ofSnowflaking)
          (toSnowflaking '' 𝓧_all : Set (Metric.Snowflaking _ α hα₀ hα₁)) →
        (convRateSeq d α η n)⁻¹ * ∫ ω, |f (x (n + 1) ω) -
          pred (Finset.range (n + 1)) (rangeSucc_nonempty n)
            (fun i ↦ toSnowflaking (x i ω)) (fun i ↦ f (x i ω) + e i ω) L
            (toSnowflaking (x (n + 1) ω))| ∂P ≤ C := by
  have : IsProbabilityMeasure P := hindep_e.isProbabilityMeasure
  have : (haarPiLp p d).IsAddHaarMeasure := isAddHaarMeasure_haarPiLp p d
  obtain ⟨N₀, M, hM_pos, hx_bar, C_rs, hC_rs, hdoeb_raw⟩ := hreg
  have hcomp_bar : IsCompact 𝓧bar := h𝓧bar.1
  obtain ⟨_, _, r₀, hr₀, θ, ⟨hθ₀, _⟩, hball_bar⟩ := h𝓧bar
  obtain ⟨hv₀, hv_top⟩ := haarPiLp_ball_zero_pos_and_ne_top p d
  let C_hit : ℝ := C_rs * θ * (haarPiLp p d (Metric.ball 0 1)).toReal
  have hC_hit : 0 < C_hit :=
    mul_pos (mul_pos hC_rs hθ₀) (ENNReal.toReal_pos hv₀.ne' hv_top)
  obtain ⟨C_cov, hC_cov, hcov⟩ := exists_finset_cover_snowflaking_of_isCompact hα₀ hα₁ hcomp_bar
  set P₁ : ℝ := ((d : ℝ) + α) / ((d : ℝ) + η * α)
  set M_exp : ℝ := P₁ + 1
  have hPM : P₁ < M_exp := by dsimp [M_exp]; linarith
  set C₀ : ℝ := max 1 ((16 * (M : ℝ) * M_exp / (γ * C_hit)) ^ (1 / η) / 2)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_le : M_exp ≤ γ * (2 * C₀) ^ η * C_hit / (16 * (M : ℝ)) := by
    have hpow_ge : (16 * (M : ℝ) * M_exp / (γ * C_hit)) ^ (1 / η) ≤ 2 * C₀ := by
      have h := le_max_right (1 : ℝ) ((16 * (M : ℝ) * M_exp / (γ * C_hit)) ^ (1 / η) / 2)
      linarith only [h]
    have hM_nn : 0 ≤ M_exp := by dsimp [M_exp, P₁]; positivity
    have hden_pos : 0 < γ * C_hit := mul_pos hγ hC_hit
    have hpow_η : 16 * (M : ℝ) * M_exp / (γ * C_hit) ≤ (2 * C₀) ^ η := by
      have h1 := Real.rpow_le_rpow (by positivity) hpow_ge hη.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hη.ne', Real.rpow_one] at h1
    have hmul := mul_le_mul_of_nonneg_right hpow_η hden_pos.le
    rw [div_mul_cancel₀ _ hden_pos.ne'] at hmul
    have hM_pos_r : (0 : ℝ) < 16 * (M : ℝ) := by positivity
    exact (le_div_iff₀' hM_pos_r).mpr (by linarith only [hmul])
  set C_res : ℝ := 2 * C₀ + 2 * ((Lstar : ℝ) + L) + 1
  refine ⟨C_res, by dsimp [C_res]; linarith [Lstar.coe_nonneg], ?_⟩
  let c_exp : ℝ := C_hit / (8 * (M : ℝ))
  have hc_exp : 0 < c_exp := by positivity
  let badBound : ℕ → ℝ := fun n ↦
    C_cov * ((n : ℝ) ^ P₁ *
        Real.exp (-c_exp * (n : ℝ) * (convRateSeq d α η n ^ (1 / α)) ^ d)) +
      2 * C_cov * ((n : ℝ) ^ P₁ * (n : ℝ) ^ (-M_exp))
  have hbad_lim : Tendsto badBound atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_mul_exp_neg_mul_convRateSeq d (P₁ := P₁) hα₀ hη hc_exp).const_mul
      C_cov
    have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ P₁ * (n : ℝ) ^ (-M_exp)) atTop (𝓝 0) := by
      have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(M_exp - P₁))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (sub_pos.mpr hPM)).comp tendsto_natCast_atTop_atTop
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      rw [← Real.rpow_add hn_pos]
      congr 1; ring
    simpa [badBound] using h1.add (h2.const_mul (2 * C_cov))
  have ha_lim : Tendsto (convRateSeq d α η) atTop (𝓝 0) := tendsto_convRateSeq_zero d hα₀ hη
  have ha_rpow_lim : Tendsto (fun n ↦ convRateSeq d α η n ^ (1 / α)) atTop (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ ↦ x ^ (1 / α)) 0 :=
      (Real.continuous_rpow_const (one_div_nonneg.mpr hα₀.le)).continuousAt
    have h1 := hc.tendsto.comp ha_lim
    rwa [Real.zero_rpow (one_div_ne_zero hα₀.ne')] at h1
  have ha_η_lim : Tendsto (fun n ↦ convRateSeq d α η n ^ η) atTop (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ ↦ x ^ η) 0 :=
      (Real.continuous_rpow_const hη.le).continuousAt
    have h1 := hc.tendsto.comp ha_lim
    rwa [Real.zero_rpow hη.ne'] at h1
  have hev_n : ∀ᶠ n : ℕ in atTop, max 3 (2 * (N₀ + 1 + M)) ≤ n := eventually_ge_atTop _
  have hev_le1 : ∀ᶠ n : ℕ in atTop, convRateSeq d α η n ≤ 1 :=
    (ha_lim.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  have hev_r0 : ∀ᶠ n : ℕ in atTop, convRateSeq d α η n ^ (1 / α) < r₀ :=
    ha_rpow_lim.eventually (gt_mem_nhds hr₀)
  have hev_eps : ∀ᶠ n : ℕ in atTop, 2 * C₀ * convRateSeq d α η n < epsbar := by
    have hmul : Tendsto (fun n ↦ 2 * C₀ * convRateSeq d α η n) atTop (𝓝 (2 * C₀ * 0)) :=
      tendsto_const_nhds.mul ha_lim
    rw [mul_zero] at hmul
    exact hmul.eventually (gt_mem_nhds heps)
  have hev_eta : ∀ᶠ n : ℕ in atTop, convRateSeq d α η n ^ η < C_hit / (16 * (M : ℝ)) :=
    ha_η_lim.eventually (gt_mem_nhds (by positivity))
  have hev_bad : ∀ᶠ n : ℕ in atTop, K_glob * badBound n ≤ 1 := by
    have hmul : Tendsto (fun n ↦ K_glob * badBound n) atTop (𝓝 (K_glob * 0)) :=
      tendsto_const_nhds.mul hbad_lim
    rw [mul_zero] at hmul
    exact (hmul.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  filter_upwards [hev_n, hev_le1, hev_r0, hev_eps, hev_eta, hev_bad] with
    n hn_ge ha_le1 ha_r0 ha_eps ha_eta hKbad
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn_ge
  have hn_stride : 2 * (N₀ + 1 + M) ≤ n := (le_max_right _ _).trans hn_ge
  obtain ⟨C_fin, Bad_all, hC_sub, hC_ball, hBad_prob, hBad_out⟩ :=
    online_rate_bad_all_exists ℱ hα₀ hα₁ hcomp_bar hθ₀ hball_bar hx_meas hM_pos hx_bar hC_rs
      hdoeb_raw he_meas he_indep hη hγ hC_cov hC₀_pos htail_lo htail_hi hcov hM_le hn3 hn_stride
      ha_le1 ha_r0 ha_eps ha_eta
  have hBad_K :
      2 * C₀ + 2 * ((Lstar : ℝ) + L) + K_glob * ((convRateSeq d α η n)⁻¹ * P.real Bad_all) ≤
        C_res := by
    have hKmul := mul_le_mul_of_nonneg_left hBad_prob hK_glob
    have hK1 : K_glob * ((convRateSeq d α η n)⁻¹ * P.real Bad_all) ≤ 1 := hKmul.trans hKbad
    dsimp [C_res]
    linarith only [hK1]
  intro f hf_lip
  exact online_rate_expectation_step ℱ hα₀ hα₁ hsub_bar hx_meas hx_all hae_e pred hpred_meas
    hpred_ext hL hK_glob hglob hloc (convRateSeq_pos_of_two_le d (by omega)) hC₀_pos
    (hx_bar (n + 1) (by omega)) hC_sub hC_ball hBad_out hBad_K hf_lip

end UnifiedOnlineRate

end Papers.arxiv_2310_07039
