module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Sun, Li Shen, Tiansheng Huang, Liang
   Ding, Dacheng Tao, "FedSpeed: Larger Local Interval, Less Communication Round, and Higher
   Generalization Accuracy", arXiv:2302.10429 (v2), https://arxiv.org/abs/2302.10429v2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Papers.arxiv_2302_10429.StochasticTrajectory

import PaperLib.Probability.StochasticApproximation.VarianceReduction
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Martingale-Difference Decomposition and Pure-Noise Variance Bounds

Martingale-difference decomposition of FedSpeed perturbed local quasi-gradients and sharp
pure-noise conditional and unconditional variance bounds (`≤ 3 σ_l^2`) from `arXiv:2302.10429v2`
(`text/convergence_analysis.tex` and `text/appendix.tex`). Verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
* `stochQuasiGradMean`, `stochQuasiGradNoise`, `stochQuasiGradMean_ae_eq`,
  `isMartingaleDifference_stochQuasiGradNoise`, `condVar_stochQuasiGradNoise_le_general`,
  `condVar_stochQuasiGradNoise_le`, `integral_norm_stochQuasiGradNoise_sq_le`,
  `integral_norm_weighted_stochQuasiGradNoise_sq_eq`,
  `integral_norm_proxWeight_div_stochQuasiGradNoise_sq_le`,
  `integral_norm_localOffset_stochQuasiGradNoise_sq_le`,
  `integral_norm_stochRoundQuasiAvg_sq_le`: martingale-difference decomposition and noise bounds.

## Source correspondence
* `text/appendix.tex:520-522` (`R1.a` conditional mean decomposition): `stochQuasiGradMean_ae_eq`.
-/

public section
namespace Papers.arxiv_2302_10429
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

/-! ### Elementary Hilbert-space, Finset, and conditional expectation helpers -/
section Helpers
private lemma norm_add_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans
    (by nlinarith [sq_nonneg (‖u‖ - ‖v‖)])
private lemma norm_convex_comb_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (u v : E) :
    ‖(1 - t) • u + t • v‖ ^ 2 ≤ (1 - t) * ‖u‖ ^ 2 + t * ‖v‖ ^ 2 := by
  have hid : (1 - t) * ‖u‖ ^ 2 + t * ‖v‖ ^ 2 - ‖(1 - t) • u + t • v‖ ^ 2 =
      t * (1 - t) * ‖u - v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow,
      sq_abs, sq_abs]; ring
  nlinarith [mul_nonneg (mul_nonneg ht0 (sub_nonneg.2 ht1)) (sq_nonneg ‖u - v‖)]
private lemma norm_finAvg_sq_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (hm : 0 < m) (v : Fin m → E) :
    ‖(m : ℝ)⁻¹ • ∑ i : Fin m, v i‖ ^ 2 ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖v i‖ ^ 2 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg m)), mul_pow]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (Finset.univ : Finset (Fin m)) v) 2
  have h2 : (∑ i : Fin m, ‖v i‖) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, ‖v i‖ ^ 2 := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m))) (f := fun i ↦ ‖v i‖))
  exact (mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg _)).trans_eq
    (by field_simp [Nat.cast_ne_zero.2 hm.ne'])
private lemma condExp_sub_condExp_ae_zero {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure Ω} [IsFiniteMeasure μ]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ) {Y : Ω → E} (hY : Integrable Y μ) :
    μ[fun ω ↦ Y ω - μ[Y | m] ω | m] =ᵐ[μ] 0 := by
  have hidem := condExp_of_stronglyMeasurable hm (stronglyMeasurable_condExp (m := m) (f := Y))
    (integrable_condExp (m := m) (μ := μ) (f := Y))
  filter_upwards [condExp_sub hY integrable_condExp m] with ω hω
  change μ[Y - μ[Y | m] | m] ω = (0 : Ω → E) ω; rw [hω, Pi.sub_apply, hidem, sub_self]; rfl
private lemma condExp_const_mul_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (m : MeasurableSpace Ω) (c : ℝ) (f : Ω → ℝ) :
    μ[fun ω ↦ c * f ω | m] =ᵐ[μ] fun ω ↦ c * μ[f | m] ω := (condExp_smul c f m).mono fun _ h ↦ h
private lemma condExp_norm_sq_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    {Y W : Ω → E} (hW_meas : StronglyMeasurable[m] W) (hW_L2 : MemLp W 2 μ)
    (hY_L2 : MemLp Y 2 μ) :
    μ[(fun ω ↦ ‖Y ω - μ[Y | m] ω‖ ^ 2) | m] ≤ᵐ[μ] μ[(fun ω ↦ ‖Y ω - W ω‖ ^ 2) | m] := by
  let ℱc : Filtration ℕ mΩ := { seq := fun _ ↦ m, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ hm }
  have hYc := hY_L2.condExp (m := m) one_le_two
  filter_upwards [ProbabilityTheory.condExp_norm_add_sq_ae_eq_of_condExp_zero (ℱ := ℱc) (k := 0)
    (stronglyMeasurable_condExp.sub hW_meas) (hYc.sub hW_L2) (hY_L2.sub hYc)
    (condExp_sub_condExp_ae_zero m hm (hY_L2.integrable one_le_two))
    (Filter.Eventually.of_forall fun ω ↦
      show Y ω - W ω = (μ[Y | m] ω - W ω) + (Y ω - μ[Y | m] ω) by abel_nf)] with ω hω
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans
    (show μ[(fun ω' ↦ ‖Y ω' - W ω'‖ ^ 2) | m] ω = _ from hω).symm.le
private lemma condExp_mono_lin_add {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {m : MeasurableSpace Ω} {F X Y : Ω → ℝ} (a b : ℝ) (hF : Integrable F μ)
    (hX : Integrable X μ) (hY : Integrable Y μ) (hle : F ≤ᵐ[μ] fun ω ↦ a * X ω + b * Y ω) :
    μ[F | m] ≤ᵐ[μ] fun ω ↦ a * μ[X | m] ω + b * μ[Y | m] ω := by
  filter_upwards [condExp_mono hF ((hX.const_mul a).add (hY.const_mul b)) hle,
    condExp_add (hX.const_mul a) (hY.const_mul b) m, condExp_const_mul_ae_eq m a X,
    condExp_const_mul_ae_eq m b Y] with ω h1 ha hca hcb
  have h1' : μ[F | m] ω ≤ μ[fun ω' ↦ a * X ω' | m] ω + μ[fun ω' ↦ b * Y ω' | m] ω := by
    change _ ≤ μ[(fun ω' ↦ a * X ω') + (fun ω' ↦ b * Y ω') | m] ω at h1
    rwa [ha, Pi.add_apply] at h1
  rwa [hca, hcb] at h1'
end Helpers

/-! ### 4. Martingale-difference decomposition and pure-noise variance bounds -/
section MartingaleNoise
section NoiseDefs
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d m : ℕ}
  (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (α : ℝ) (K : ℕ)
  (g1 g2 : ℕ → Fin m → ℕ → Ω → EuclideanSpace ℝ (Fin d))
local notation "qGrad" => stochQuasiGrad α g1 g2
/-- Conditional mean `μ[g̃_{i,k}^t | ℱ (t * K + k)]` for `k < K` (and `0` for `k ≥ K`). -/
@[expose] noncomputable def stochQuasiGradMean (t : ℕ) (i : Fin m) (k : ℕ) :
    Ω → EuclideanSpace ℝ (Fin d) := if k < K then μ[qGrad t i k | ℱ (t * K + k)] else 0
theorem stochQuasiGradMean_def (t : ℕ) (i : Fin m) (k : ℕ) :
    stochQuasiGradMean ℱ μ α K g1 g2 t i k =
      if k < K then μ[qGrad t i k | ℱ (t * K + k)] else 0 := rfl
@[simp, grind =] theorem stochQuasiGradMean_of_lt (t : ℕ) (i : Fin m) {k : ℕ} (hk : k < K) :
    stochQuasiGradMean ℱ μ α K g1 g2 t i k = μ[qGrad t i k | ℱ (t * K + k)] := by
  simp [stochQuasiGradMean_def, hk]
@[simp, grind =] theorem stochQuasiGradMean_of_ge (t : ℕ) (i : Fin m) {k : ℕ} (hk : K ≤ k) :
    stochQuasiGradMean ℱ μ α K g1 g2 t i k = 0 := by simp [stochQuasiGradMean_def, not_lt.2 hk]
/-- Martingale-difference noise `g̃_{i,k}^t - μ[g̃_{i,k}^t | ℱ (t * K + k)]` for `k < K`. -/
@[expose] noncomputable def stochQuasiGradNoise (t : ℕ) (i : Fin m) (k : ℕ) :
    Ω → EuclideanSpace ℝ (Fin d) :=
  if k < K then qGrad t i k - μ[qGrad t i k | ℱ (t * K + k)] else 0
theorem stochQuasiGradNoise_def (t : ℕ) (i : Fin m) (k : ℕ) :
    stochQuasiGradNoise ℱ μ α K g1 g2 t i k =
      if k < K then qGrad t i k - μ[qGrad t i k | ℱ (t * K + k)] else 0 := rfl
@[simp, grind =] theorem stochQuasiGradNoise_of_lt (t : ℕ) (i : Fin m) {k : ℕ} (hk : k < K) :
    stochQuasiGradNoise ℱ μ α K g1 g2 t i k = qGrad t i k - μ[qGrad t i k | ℱ (t * K + k)] := by
  simp [stochQuasiGradNoise_def, hk]
@[simp, grind =] theorem stochQuasiGradNoise_of_ge (t : ℕ) (i : Fin m) {k : ℕ} (hk : K ≤ k) :
    stochQuasiGradNoise ℱ μ α K g1 g2 t i k = 0 := by simp [stochQuasiGradNoise_def, not_lt.2 hk]
/-- Additive decomposition `g̃_{i,k}^t = stochQuasiGradMean + stochQuasiGradNoise` for `k < K`. -/
theorem stochQuasiGrad_eq_mean_add_noise (t : ℕ) (i : Fin m) {k : ℕ} (hk : k < K) (ω : Ω) :
    qGrad t i k ω = stochQuasiGradMean ℱ μ α K g1 g2 t i k ω +
      stochQuasiGradNoise ℱ μ α K g1 g2 t i k ω := by simp [hk]
end NoiseDefs

section NoiseProps
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {d m : ℕ}
  {ℱ : Filtration ℕ mΩ} {F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
  {η_l lam α ρ L σ_l : ℝ} {K : ℕ} {x0 : EuclideanSpace ℝ (Fin d)}
  {g1 g2 : ℕ → Fin m → ℕ → Ω → EuclideanSpace ℝ (Fin d)}
local notation "HB" => HasBoundedStochasticGrad ℱ μ F_loc η_l lam α ρ K x0 σ_l g1 g2
local notation "qGrad" => stochQuasiGrad α g1 g2
local notation "qMean" => stochQuasiGradMean ℱ μ α K g1 g2
local notation "qNoise" => stochQuasiGradNoise ℱ μ α K g1 g2
local notation "xLoc" => stochLocal η_l lam α K x0 g1 g2
local notation "xExt" => stochExtraPoint η_l lam α ρ K x0 g1 g2
local notation "qAvg" => stochRoundQuasiAvg η_l lam α K g1 g2
local notation "γWt" => proxWeight η_l lam K
local notation "γSum" => proxWeightSum η_l lam K
/-- Strong `ℱ (t * K + k)`-measurability of `stochQuasiGradMean` for every `k : ℕ`. -/
theorem stronglyMeasurable_stochQuasiGradMean (t : ℕ) (i : Fin m) (k : ℕ) :
    StronglyMeasurable[ℱ (t * K + k)] (qMean t i k) := by
  by_cases hk : k < K
  · rw [stochQuasiGradMean_of_lt (hk := hk)]; exact stronglyMeasurable_condExp
  · rw [stochQuasiGradMean_of_ge (hk := not_lt.1 hk)]; exact stronglyMeasurable_zero
/-- Square-integrability `MemLp (stochQuasiGradMean ...) 2 μ` for every `k : ℕ`. -/
theorem memLp_stochQuasiGradMean (hbdd : HB) (t : ℕ) (i : Fin m) (k : ℕ) :
    MemLp (qMean t i k) 2 μ := by
  by_cases hk : k < K
  · rw [stochQuasiGradMean_of_lt (hk := hk)]
    exact (memLp_stochQuasiGrad hbdd t i hk).condExp one_le_two
  · rw [stochQuasiGradMean_of_ge (hk := not_lt.1 hk)]; exact MemLp.zero
/-- Square-integrability `MemLp (stochQuasiGradNoise ...) 2 μ` for every `k : ℕ`. -/
theorem memLp_stochQuasiGradNoise (hbdd : HB) (t : ℕ) (i : Fin m) (k : ℕ) :
    MemLp (qNoise t i k) 2 μ := by
  by_cases hk : k < K
  · rw [stochQuasiGradNoise_of_lt (hk := hk)]
    have hq := memLp_stochQuasiGrad hbdd t i hk; exact hq.sub (hq.condExp one_le_two)
  · rw [stochQuasiGradNoise_of_ge (hk := not_lt.1 hk)]; exact MemLp.zero
/-- Almost-everywhere formula for `stochQuasiGradMean` (`text/appendix.tex:520-522`). -/
theorem stochQuasiGradMean_ae_eq [IsFiniteMeasure μ] (hsmooth : IsSmoothClientFamily L F_loc)
    (hbdd : HB) (t : ℕ) (i : Fin m) {k : ℕ} (hk : k < K) :
    qMean t i k =ᵐ[μ] fun ω ↦ (1 - α) • gradient (F_loc i) (xLoc t i k ω) +
      α • μ[fun ω' ↦ gradient (F_loc i) (xExt t i k ω') | ℱ (t * K + k)] ω := by
  rw [stochQuasiGradMean_of_lt (hk := hk)]
  have hg1_int := (hbdd.memLp_g1 t i hk).integrable one_le_two
  have hg2_int := (hbdd.memLp_g2 t i hk).integrable one_le_two
  have hgrad2_int :=
    (hsmooth.memLp_gradient_comp i (memLp_stochExtraPoint hbdd t i hk)).integrable one_le_two
  have hce_g2 : μ[g2 t i k | ℱ (t * K + k)] =ᵐ[μ]
      μ[fun ω' ↦ gradient (F_loc i) (xExt t i k ω') | ℱ (t * K + k)] := by
    filter_upwards [condExp_sub hg2_int hgrad2_int (ℱ (t * K + k)),
      hbdd.condExp_g2_sub t i hk] with ω hsub hzero
    change μ[g2 t i k - fun ω' ↦ gradient (F_loc i) (xExt t i k ω') | ℱ (t * K + k)] ω =
      (0 : Ω → EuclideanSpace ℝ (Fin d)) ω at hzero
    rw [hsub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hzero; exact hzero
  change μ[(1 - α) • g1 t i k + α • g2 t i k | ℱ (t * K + k)] =ᵐ[μ] _
  filter_upwards [condExp_add (hg1_int.smul (1 - α)) (hg2_int.smul α) (ℱ (t * K + k)),
    condExp_smul (1 - α) (g1 t i k) (ℱ (t * K + k)),
    condExp_smul α (g2 t i k) (ℱ (t * K + k)), hbdd.condExp_g1 t i hk, hce_g2] with
      ω hadd hs1 hs2 hg1 hg2
  simp only [Pi.add_apply, Pi.smul_apply] at hadd hs1 hs2 hg1 hg2 ⊢; rw [hadd, hs1, hs2, hg1, hg2]
/-- Within round `t`, `stochQuasiGradNoise` is a martingale-difference sequence on
`(roundFiltration ℱ K t, μ)`. -/
theorem isMartingaleDifference_stochQuasiGradNoise [IsFiniteMeasure μ]
    (hbdd : HB) (t : ℕ) (i : Fin m) :
    MeasureTheory.IsMartingaleDifference (qNoise t i) (roundFiltration ℱ K t) μ := by
  rw [MeasureTheory.isMartingaleDifference_iff]
  refine ⟨fun k ↦ ?_, fun k ↦ (memLp_stochQuasiGradNoise hbdd t i k).integrable one_le_two,
    fun k ↦ ?_⟩
  · by_cases hk : k < K
    · rw [stochQuasiGradNoise_of_lt (hk := hk), roundFiltration_apply]
      exact (stronglyMeasurable_stochQuasiGrad hbdd t i hk).sub
        (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ _)))
    · rw [stochQuasiGradNoise_of_ge (hk := not_lt.1 hk)]; exact stronglyMeasurable_zero
  · by_cases hk : k < K
    · rw [stochQuasiGradNoise_of_lt (hk := hk), roundFiltration_apply]
      exact condExp_sub_condExp_ae_zero (ℱ (t * K + k)) (ℱ.le _)
        ((memLp_stochQuasiGrad hbdd t i hk).integrable one_le_two)
    · rw [stochQuasiGradNoise_of_ge (hk := not_lt.1 hk), roundFiltration_apply]
      change μ[(0 : Ω → EuclideanSpace ℝ (Fin d)) | ℱ (t * K + k)] =ᵐ[μ] 0; rw [condExp_zero]
private lemma condVar_stochQuasiGradNoise_of_ge (_hbdd : HB) (t : ℕ) (i : Fin m) {k : ℕ}
    (hk : K ≤ k) {C : ℝ} (hC : 0 ≤ C) :
    μ[fun ω ↦ ‖qNoise t i k ω‖ ^ 2 | ℱ (t * K + k)] ≤ᵐ[μ] fun _ ↦ C * σ_l ^ 2 := by
  rw [stochQuasiGradNoise_of_ge (hk := hk)]
  have hzero : μ[fun _ : Ω ↦ ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 | ℱ (t * K + k)] = 0 := by
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact condExp_zero
  filter_upwards with ω
  change μ[fun _ : Ω ↦ ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 | ℱ (t * K + k)] ω ≤ C * σ_l ^ 2
  rw [hzero, Pi.zero_apply]; exact mul_nonneg hC (sq_nonneg _)
private lemma condVar_stochQuasiGradNoise_of_pointwise [IsFiniteMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hbdd : HB) (t : ℕ) (i : Fin m) {k : ℕ} (hk : k < K)
    {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hpt : ∀ ω, ‖(1 - α) • (g1 t i k ω - gradient (F_loc i) (xLoc t i k ω)) +
      α • (g2 t i k ω - gradient (F_loc i) (xExt t i k ω)) +
      α • (gradient (F_loc i) (xExt t i k ω) -
        gradient (F_loc i) (xLoc t i k ω + ρ • gradient (F_loc i) (xLoc t i k ω)))‖ ^ 2 ≤
      c1 * ‖g1 t i k ω - gradient (F_loc i) (xLoc t i k ω)‖ ^ 2 +
      c2 * ‖g2 t i k ω - gradient (F_loc i) (xExt t i k ω)‖ ^ 2) :
    μ[fun ω ↦ ‖qNoise t i k ω‖ ^ 2 | ℱ (t * K + k)] ≤ᵐ[μ] fun _ ↦ (c1 + c2) * σ_l ^ 2 := by
  let x := xLoc t i k; let xe := xExt t i k; let xd := fun ω ↦ x ω + ρ • gradient (F_loc i) (x ω)
  let e1 := fun ω ↦ g1 t i k ω - gradient (F_loc i) (x ω)
  let e2 := fun ω ↦ g2 t i k ω - gradient (F_loc i) (xe ω)
  let W := fun ω ↦ (1 - α) • gradient (F_loc i) (x ω) + α • gradient (F_loc i) (xd ω)
  have hx_m := stronglyMeasurable_stochLocal hbdd t i hk.le
  have hx_l2 := memLp_stochLocal hbdd t i hk.le
  have hgx_m := hsmooth.stronglyMeasurable_gradient_comp i hx_m
  have hgx_l2 := hsmooth.memLp_gradient_comp i hx_l2
  have hW_m : StronglyMeasurable[ℱ (t * K + k)] W := (hgx_m.const_smul (1 - α)).add
    ((hsmooth.stronglyMeasurable_gradient_comp i (hx_m.add (hgx_m.const_smul ρ))).const_smul α)
  have hW_l2 : MemLp W 2 μ := (hgx_l2.const_smul (1 - α)).add
    ((hsmooth.memLp_gradient_comp i (hx_l2.add (hgx_l2.const_smul ρ))).const_smul α)
  have he1_sq := ((hbdd.memLp_g1 t i hk).sub hgx_l2).integrable_norm_pow (by norm_num)
  have he2_sq := ((hbdd.memLp_g2 t i hk).sub
    (hsmooth.memLp_gradient_comp i (memLp_stochExtraPoint hbdd t i hk))).integrable_norm_pow
    (by norm_num)
  have hmono := condExp_mono_lin_add (m := ℱ (t * K + k)) c1 c2
    (((memLp_stochQuasiGrad hbdd t i hk).sub hW_l2).integrable_norm_pow (by norm_num)) he1_sq he2_sq
    (Filter.Eventually.of_forall fun ω ↦ by
      have hid : qGrad t i k ω - W ω = (1 - α) • e1 ω + α • e2 ω +
          α • (gradient (F_loc i) (xe ω) - gradient (F_loc i) (xd ω)) := by
        simp only [stochQuasiGrad_apply, quasiGrad_apply, W, e1, e2, xe, x, smul_sub]; abel_nf
      change ‖qGrad t i k ω - W ω‖ ^ 2 ≤ c1 * ‖e1 ω‖ ^ 2 + c2 * ‖e2 ω‖ ^ 2
      rw [hid]; exact hpt ω)
  rw [stochQuasiGradNoise_of_lt (hk := hk)]
  filter_upwards [condExp_norm_sq_le (ℱ (t * K + k)) (ℱ.le _) hW_m hW_l2
      (memLp_stochQuasiGrad hbdd t i hk), hmono, hbdd.condVar_g1 t i hk, hbdd.condVar_g2 t i hk]
      with ω h1 h2 hv1 hv2
  have h1' : μ[fun ω' ↦ ‖(qGrad t i k - μ[qGrad t i k | ℱ (t * K + k)]) ω'‖ ^ 2 |
      ℱ (t * K + k)] ω ≤ c1 * μ[fun ω' ↦ ‖e1 ω'‖ ^ 2 | ℱ (t * K + k)] ω +
      c2 * μ[fun ω' ↦ ‖e2 ω'‖ ^ 2 | ℱ (t * K + k)] ω := h1.trans h2
  nlinarith [mul_le_mul_of_nonneg_left (hv1 : μ[fun ω' ↦ ‖e1 ω'‖ ^ 2 | ℱ (t * K + k)] ω ≤
      σ_l ^ 2) hc1,
    mul_le_mul_of_nonneg_left (hv2 : μ[fun ω' ↦ ‖e2 ω'‖ ^ 2 | ℱ (t * K + k)] ω ≤ σ_l ^ 2) hc2]
private lemma extra_grad_diff_norm_sq_le
    (hsmooth : IsSmoothClientFamily L F_loc) (i : Fin m) (t k : ℕ) (ω : Ω) :
    ‖α • (gradient (F_loc i) (xExt t i k ω) -
      gradient (F_loc i) (xLoc t i k ω + ρ • gradient (F_loc i) (xLoc t i k ω)))‖ ^ 2 ≤
      α ^ 2 * L ^ 2 * ρ ^ 2 * ‖g1 t i k ω - gradient (F_loc i) (xLoc t i k ω)‖ ^ 2 := by
  set x := xLoc t i k ω; set e1 := g1 t i k ω - gradient (F_loc i) x
  have hdiff : xExt t i k ω - (x + ρ • gradient (F_loc i) x) = ρ • e1 := by
    simp only [x, e1, stochExtraPoint_apply, fedSpeedExtraPoint_apply, stochLocal_apply, smul_sub]
    abel_nf
  have hlip : ‖gradient (F_loc i) (xExt t i k ω) -
      gradient (F_loc i) (x + ρ • gradient (F_loc i) x)‖ ≤ L * (|ρ| * ‖e1‖) :=
    ((hsmooth.client i).lipschitz _ _).trans (by rw [hdiff, norm_smul, Real.norm_eq_abs])
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hlip 2)
    (sq_nonneg α)).trans_eq (by rw [mul_pow, mul_pow, sq_abs]; ring)
/-- General-`α` conditional variance bound on `stochQuasiGradNoise` without restricting `α`. -/
theorem condVar_stochQuasiGradNoise_le_general [IsFiniteMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hbdd : HB) (t : ℕ) (i : Fin m) (k : ℕ) :
    μ[fun ω ↦ ‖qNoise t i k ω‖ ^ 2 | ℱ (t * K + k)] ≤ᵐ[μ]
      fun _ ↦ (4 * (1 - α) ^ 2 + 4 * α ^ 2 + 2 * α ^ 2 * L ^ 2 * ρ ^ 2) * σ_l ^ 2 := by
  by_cases hk : k < K
  · rw [← show 4 * (1 - α) ^ 2 + 2 * α ^ 2 * L ^ 2 * ρ ^ 2 + 4 * α ^ 2 =
        4 * (1 - α) ^ 2 + 4 * α ^ 2 + 2 * α ^ 2 * L ^ 2 * ρ ^ 2 by ring]
    refine condVar_stochQuasiGradNoise_of_pointwise hsmooth hbdd t i hk
      (by positivity) (by positivity) fun ω ↦ ?_
    set e1 := g1 t i k ω - gradient (F_loc i) (xLoc t i k ω)
    set e2 := g2 t i k ω - gradient (F_loc i) (xExt t i k ω)
    have hs1 := norm_add_sq_le_two_mul ((1 - α) • e1 + α • e2) (α • (gradient (F_loc i)
      (xExt t i k ω) - gradient (F_loc i) (xLoc t i k ω + ρ • gradient (F_loc i) (xLoc t i k ω))))
    have hs2 := norm_add_sq_le_two_mul ((1 - α) • e1) (α • e2)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs] at hs2
    linarith [extra_grad_diff_norm_sq_le (η_l := η_l) (lam := lam) (α := α) (ρ := ρ)
      (K := K) (x0 := x0) (g1 := g1) (g2 := g2) hsmooth i t k ω]
  · exact condVar_stochQuasiGradNoise_of_ge hbdd t i (not_lt.1 hk) (by positivity)
private lemma condVar_stochQuasiGradNoise_le_refined [IsFiniteMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hbdd : HB)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℕ) (i : Fin m) {k : ℕ} (hk : k < K) :
    μ[fun ω ↦ ‖qNoise t i k ω‖ ^ 2 | ℱ (t * K + k)] ≤ᵐ[μ]
      fun _ ↦ (2 + 2 * α ^ 2 * L ^ 2 * ρ ^ 2) * σ_l ^ 2 := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.2 hα1
  rw [← show (2 * (1 - α) + 2 * α ^ 2 * L ^ 2 * ρ ^ 2) + 2 * α =
      2 + 2 * α ^ 2 * L ^ 2 * ρ ^ 2 by ring]
  refine condVar_stochQuasiGradNoise_of_pointwise hsmooth hbdd t i hk
    (by positivity) (by positivity) fun ω ↦ ?_
  set e1 := g1 t i k ω - gradient (F_loc i) (xLoc t i k ω)
  set e2 := g2 t i k ω - gradient (F_loc i) (xExt t i k ω)
  have hs1 := norm_add_sq_le_two_mul ((1 - α) • e1 + α • e2) (α • (gradient (F_loc i)
    (xExt t i k ω) - gradient (F_loc i) (xLoc t i k ω + ρ • gradient (F_loc i) (xLoc t i k ω))))
  linarith [norm_convex_comb_sq_le hα0 hα1 e1 e2,
    extra_grad_diff_norm_sq_le (η_l := η_l) (lam := lam) (α := α) (ρ := ρ)
      (K := K) (x0 := x0) (g1 := g1) (g2 := g2) hsmooth i t k ω]
/-- Sharp `3 * σ_l ^ 2` conditional variance bound on `stochQuasiGradNoise` when `0 ≤ α ≤ 1` and
`α ^ 2 * L ^ 2 * ρ ^ 2 ≤ 1 / 2`. -/
theorem condVar_stochQuasiGradNoise_le [IsFiniteMeasure μ] (hsmooth : IsSmoothClientFamily L F_loc)
    (hbdd : HB) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hρ : α ^ 2 * L ^ 2 * ρ ^ 2 ≤ 1 / 2)
    (t : ℕ) (i : Fin m) (k : ℕ) :
    μ[fun ω ↦ ‖qNoise t i k ω‖ ^ 2 | ℱ (t * K + k)] ≤ᵐ[μ] fun _ ↦ 3 * σ_l ^ 2 := by
  by_cases hk : k < K
  · filter_upwards [condVar_stochQuasiGradNoise_le_refined hsmooth hbdd hα0 hα1 t i hk] with ω hω
    nlinarith [sq_nonneg σ_l, (hω : μ[fun ω' ↦ ‖qNoise t i k ω'‖ ^ 2 | ℱ (t * K + k)] ω ≤
        (2 + 2 * α ^ 2 * L ^ 2 * ρ ^ 2) * σ_l ^ 2)]
  · exact condVar_stochQuasiGradNoise_of_ge hbdd t i (not_lt.1 hk) (by positivity)
/-- Unconditional pure-noise variance bound `≤ 3 * σ_l ^ 2` for `0 ≤ α ≤ 1`, `α^2 L^2 ρ^2 ≤ 1/2`. -/
theorem integral_norm_stochQuasiGradNoise_sq_le [IsProbabilityMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hbdd : HB) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hρ : α ^ 2 * L ^ 2 * ρ ^ 2 ≤ 1 / 2) (t : ℕ) (i : Fin m) (k : ℕ) :
    ∫ ω, ‖qNoise t i k ω‖ ^ 2 ∂μ ≤ 3 * σ_l ^ 2 := by
  rw [← integral_condExp (ℱ.le (t * K + k))]
  exact (integral_mono_ae integrable_condExp (integrable_const _)
    (condVar_stochQuasiGradNoise_le hsmooth hbdd hα0 hα1 hρ t i k)).trans_eq (by simp)
/-- Weighted martingale-difference Pythagorean identity for `stochQuasiGradNoise`. -/
theorem integral_norm_weighted_stochQuasiGradNoise_sq_eq [IsFiniteMeasure μ]
    (hbdd : HB) (t : ℕ) (i : Fin m) (w : ℕ → ℝ) (n : ℕ) :
    ∫ ω, ‖∑ k ∈ Finset.range n, w k • qNoise t i k ω‖ ^ 2 ∂μ =
      ∑ k ∈ Finset.range n, (w k) ^ 2 * ∫ ω, ‖qNoise t i k ω‖ ^ 2 ∂μ := by
  have hpy :=
    (isMartingaleDifference_stochQuasiGradNoise hbdd t i).integral_norm_weightedNoiseSum_sq_eq
      (fun _ ↦ stronglyMeasurable_const)
      (fun k ↦ (memLp_stochQuasiGradNoise hbdd t i k).const_smul (w k)) n
  simp only [MeasureTheory.weightedNoiseSum_def] at hpy
  rw [hpy]; exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
/-- Normalized prox-weight noise bound `≤ 12 (η_l / λ) σ_l^2`. -/
theorem integral_norm_proxWeight_div_stochQuasiGradNoise_sq_le [IsProbabilityMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hbdd : HB) (hη : 0 < η_l) (hlam : 0 < lam)
    (hle : η_l ≤ lam) (hK : lam / η_l ≤ (K : ℝ)) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hρ : α ^ 2 * L ^ 2 * ρ ^ 2 ≤ 1 / 2) (t : ℕ) (i : Fin m) :
    ∫ ω, ‖∑ k ∈ Finset.range K, (γWt k / γSum) • qNoise t i k ω‖ ^ 2 ∂μ ≤
      12 * (η_l / lam) * σ_l ^ 2 := by
  rw [integral_norm_weighted_stochQuasiGradNoise_sq_eq hbdd]
  have hsum : ∑ k ∈ Finset.range K, (γWt k / γSum) ^ 2 * ∫ ω, ‖qNoise t i k ω‖ ^ 2 ∂μ ≤
      (∑ k ∈ Finset.range K, (γWt k / γSum) ^ 2) * (3 * σ_l ^ 2) := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
      (integral_norm_stochQuasiGradNoise_sq_le hsmooth hbdd hα0 hα1 hρ t i k) (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right (sum_proxWeight_div_sq_le hη hlam hle hK)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg σ_l))]
/-- Local-offset cumulative noise bound `≤ 3 η_l λ σ_l^2`. -/
theorem integral_norm_localOffset_stochQuasiGradNoise_sq_le [IsProbabilityMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hbdd : HB) (hη : 0 ≤ η_l) (hlam : 0 < lam)
    (hle : η_l ≤ lam) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hρ : α ^ 2 * L ^ 2 * ρ ^ 2 ≤ 1 / 2)
    (t : ℕ) (i : Fin m) (k : ℕ) :
    ∫ ω, ‖η_l • ∑ j ∈ Finset.range k, (1 - η_l / lam) ^ (k - 1 - j) • qNoise t i j ω‖ ^ 2 ∂μ ≤
      3 * η_l * lam * σ_l ^ 2 := by
  have hrew : ∀ ω, η_l • ∑ j ∈ Finset.range k, (1 - η_l / lam) ^ (k - 1 - j) • qNoise t i j ω =
      ∑ j ∈ Finset.range k, (lam * proxWeight η_l lam k j) • qNoise t i j ω := fun ω ↦ by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [smul_smul, proxWeight_def]; congr 1; field_simp [hlam.ne']
  simp_rw [hrew]; rw [integral_norm_weighted_stochQuasiGradNoise_sq_eq hbdd]
  have hsum : ∑ j ∈ Finset.range k,
      (lam * proxWeight η_l lam k j) ^ 2 * ∫ ω, ‖qNoise t i j ω‖ ^ 2 ∂μ ≤
      (∑ j ∈ Finset.range k, (lam * proxWeight η_l lam k j) ^ 2) * (3 * σ_l ^ 2) := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (integral_norm_stochQuasiGradNoise_sq_le hsmooth hbdd hα0 hα1 hρ t i j) (sq_nonneg _)
  have hwt : ∑ j ∈ Finset.range k, (lam * proxWeight η_l lam k j) ^ 2 ≤ η_l * lam := by
    simp_rw [mul_pow, ← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_left (sum_proxWeight_sq_le hη hlam hle k) (sq_nonneg lam),
      (by field_simp [hlam.ne'] : lam ^ 2 * (η_l / lam) = η_l * lam)]
  nlinarith [mul_le_mul_of_nonneg_right hwt
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg σ_l))]
/-- Second-moment decomposition bound on `stochRoundQuasiAvg` separating mean drift and noise. -/
theorem integral_norm_stochRoundQuasiAvg_sq_le [IsProbabilityMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hbdd : HB) (hm : 0 < m) (hη : 0 < η_l)
    (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : lam / η_l ≤ (K : ℝ)) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hρ : α ^ 2 * L ^ 2 * ρ ^ 2 ≤ 1 / 2) (t : ℕ) :
    ∫ ω, ‖qAvg t ω‖ ^ 2 ∂μ ≤
      2 * ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, ∑ k ∈ Finset.range K,
          (γWt k / γSum) • qMean t i k ω‖ ^ 2 ∂μ + 24 * (η_l / lam) * σ_l ^ 2 := by
  let w : ℕ → ℝ := fun k ↦ γWt k / γSum
  let M : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    (m : ℝ)⁻¹ • ∑ i : Fin m, ∑ k ∈ Finset.range K, w k • qMean t i k ω
  let N : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    (m : ℝ)⁻¹ • ∑ i : Fin m, ∑ k ∈ Finset.range K, w k • qNoise t i k ω
  have hmem := fun f : ℕ → Fin m → ℕ → Ω → EuclideanSpace ℝ (Fin d) ↦
    fun h : ∀ i k, MemLp (f t i k) 2 μ ↦ ((memLp_finsetSum Finset.univ fun i _ ↦ memLp_finsetSum
      (Finset.range K) fun k _ ↦ (h i k).const_smul (w k)).const_smul
      (m : ℝ)⁻¹).integrable_norm_pow (by norm_num)
  have hM_sq : Integrable (fun ω ↦ ‖M ω‖ ^ 2) μ := hmem qMean fun i k ↦
    memLp_stochQuasiGradMean hbdd t i k
  have hN_sq : Integrable (fun ω ↦ ‖N ω‖ ^ 2) μ := hmem qNoise fun i k ↦
    memLp_stochQuasiGradNoise hbdd t i k
  have hint_le : ∫ ω, ‖qAvg t ω‖ ^ 2 ∂μ ≤ 2 * ∫ ω, ‖M ω‖ ^ 2 ∂μ + 2 * ∫ ω, ‖N ω‖ ^ 2 ∂μ :=
    (integral_mono ((memLp_stochRoundQuasiAvg hbdd t).integrable_norm_pow (by norm_num))
      ((hM_sq.const_mul 2).add (hN_sq.const_mul 2)) fun ω ↦ by
        have hs : qAvg t ω = M ω + N ω := by
          simp only [stochRoundQuasiAvg_apply, M, N, w, ← smul_add, ← Finset.sum_add_distrib]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k hk ↦ by
            rw [stochQuasiGrad_eq_mean_add_noise ℱ μ α K g1 g2 t i (Finset.mem_range.1 hk) ω,
              smul_add]
        rw [hs]; exact norm_add_sq_le_two_mul (M ω) (N ω)).trans_eq
      (by rw [integral_add' (hM_sq.const_mul 2) (hN_sq.const_mul 2), integral_const_mul,
        integral_const_mul])
  have hi_sq : ∀ i : Fin m, Integrable (fun ω ↦
      ‖∑ k ∈ Finset.range K, w k • qNoise t i k ω‖ ^ 2) μ := fun i ↦ (memLp_finsetSum
    (Finset.range K) fun k _ ↦ (memLp_stochQuasiGradNoise hbdd t i k).const_smul
      (w k)).integrable_norm_pow (by norm_num)
  have hN_bound : ∫ ω, ‖N ω‖ ^ 2 ∂μ ≤ 12 * (η_l / lam) * σ_l ^ 2 := by
    refine (integral_mono hN_sq ((integrable_finsetSum Finset.univ fun i _ ↦
      hi_sq i).const_mul (m : ℝ)⁻¹) fun ω ↦ norm_finAvg_sq_le hm _).trans ?_
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hi_sq i]
    have hsum_le : ∑ i : Fin m, ∫ ω, ‖∑ k ∈ Finset.range K, w k • qNoise t i k ω‖ ^ 2 ∂μ ≤
        (m : ℝ) * (12 * (η_l / lam) * σ_l ^ 2) := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      integral_norm_proxWeight_div_stochQuasiGradNoise_sq_le hsmooth hbdd hη hlam hle hK
        hα0 hα1 hρ t i).trans_eq (by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin])
    linarith [mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 (Nat.cast_nonneg m)),
      (by field_simp [Nat.cast_ne_zero.2 hm.ne'] :
        (m : ℝ)⁻¹ * ((m : ℝ) * (12 * (η_l / lam) * σ_l ^ 2)) = 12 * (η_l / lam) * σ_l ^ 2)]
  linarith
end NoiseProps
end MartingaleNoise
end Papers.arxiv_2302_10429
