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

public import Papers.arxiv_2302_10429.MartingaleNoise
public import Papers.arxiv_2302_10429.StochasticTrajectory

import PaperLib.Probability.StochasticApproximation.VarianceReduction
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Global and Local Prox-Control Update Recursions

Lemma C.4 and repaired Lemma C.5 from
`arXiv:2302.10429v2` (`text/convergence_analysis.tex` and `text/appendix.tex`), re-exporting
`StochasticTrajectory` and `MartingaleNoise`. Verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
* `true_global_update_condExp`, `true_global_update_integral`, `localUpdateFactor`,
  `localUpdateFactor_pos`, `repaired_local_update_condExp`, `repaired_local_update_integral`:
  Lemma C.4 and repaired Lemma C.5.

## Source correspondence
* Lemma C.4 (`text/appendix.tex:419-441`):
  `true_global_update_condExp`, `true_global_update_integral`.
* Lemma C.5 (`text/appendix.tex:443-493`): `localUpdateFactor`, `repaired_local_update_condExp`,
  `repaired_local_update_integral`.

## Formalization notes
* Lemma C.5 (`text/appendix.tex:448, 490`, `arXiv:2302.10429v2`): the stated
  constant `P(12 σ_g^2 + σ_l^2)` omits perturbation-amplified variance from `x̆_{i,k}^t`; under
  `0 ≤ α ≤ 1` and `α^2 L^2 ρ^2 ≤ 1 / 6`, `repaired_local_update_condExp` and
  `repaired_local_update_integral` establish the sharp constant `P(12 σ_g^2 + 3 σ_l^2)`.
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
private lemma norm_add₃_sq_le_three_mul {E : Type*} [SeminormedAddCommGroup E] (u v w : E) :
    ‖u + v + w‖ ^ 2 ≤ 3 * ‖u‖ ^ 2 + 3 * ‖v‖ ^ 2 + 3 * ‖w‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_add_le (u + v) w, norm_add_le u v] :
    ‖u + v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖) 2).trans
    (by nlinarith [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖v‖ - ‖w‖), sq_nonneg (‖u‖ - ‖w‖)])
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
private lemma norm_weightedSum_sq_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {w : ℕ → ℝ} (hw : ∀ k ∈ Finset.range K, 0 ≤ w k)
    (hw_sum : ∑ k ∈ Finset.range K, w k = 1) (v : ℕ → E) :
    ‖∑ k ∈ Finset.range K, w k • v k‖ ^ 2 ≤ ∑ k ∈ Finset.range K, w k * ‖v k‖ ^ 2 := by
  have hnorm : ‖∑ k ∈ Finset.range K, w k • v k‖ ≤
      ∑ k ∈ Finset.range K, Real.sqrt (w k) * (Real.sqrt (w k) * ‖v k‖) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hw k hk), ← mul_assoc, Real.mul_self_sqrt (hw k hk)])
  have ha : ∑ k ∈ Finset.range K, Real.sqrt (w k) ^ 2 = 1 :=
    (Finset.sum_congr rfl fun k hk ↦ Real.sq_sqrt (hw k hk)).trans hw_sum
  have hb : ∑ k ∈ Finset.range K, (Real.sqrt (w k) * ‖v k‖) ^ 2 =
      ∑ k ∈ Finset.range K, w k * ‖v k‖ ^ 2 :=
    Finset.sum_congr rfl fun k hk ↦ by rw [mul_pow, Real.sq_sqrt (hw k hk)]
  exact ((pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)).trans_eq (by rw [ha, hb, one_mul])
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
private lemma condExp_norm_condExp_sq_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    {Y : Ω → E} (hY_L2 : MemLp Y 2 μ) :
    (fun ω ↦ ‖μ[Y | m] ω‖ ^ 2) ≤ᵐ[μ] μ[(fun ω ↦ ‖Y ω‖ ^ 2) | m] := by
  let ℱc : Filtration ℕ mΩ := { seq := fun _ ↦ m, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ hm }
  have hYc := hY_L2.condExp (m := m) one_le_two
  filter_upwards [ProbabilityTheory.condExp_norm_add_sq_ae_eq_of_condExp_zero (ℱ := ℱc) (k := 0)
      stronglyMeasurable_condExp hYc (hY_L2.sub hYc)
      (condExp_sub_condExp_ae_zero m hm (hY_L2.integrable one_le_two))
      (Filter.Eventually.of_forall fun ω ↦ show Y ω = μ[Y | m] ω + (Y ω - μ[Y | m] ω) by abel_nf),
    condExp_nonneg (m := m) (μ := μ)
      (Filter.Eventually.of_forall fun ω ↦ sq_nonneg ‖Y ω - μ[Y | m] ω‖)] with ω hω hnn
  have hω' : μ[fun ω' ↦ ‖Y ω'‖ ^ 2 | m] ω =
      ‖μ[Y | m] ω‖ ^ 2 + μ[fun ω' ↦ ‖Y ω' - μ[Y | m] ω'‖ ^ 2 | m] ω := hω
  have hnn' : 0 ≤ μ[fun ω' ↦ ‖Y ω' - μ[Y | m] ω'‖ ^ 2 | m] ω := hnn; linarith
private lemma condExp_sum_mul_ae_eq {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (m : MeasurableSpace Ω) (s : Finset ι)
    (c : ι → ℝ) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    μ[fun ω ↦ ∑ i ∈ s, c i * f i ω | m] =ᵐ[μ] fun ω ↦ ∑ i ∈ s, c i * μ[f i | m] ω := by
  rw [show (fun ω ↦ ∑ i ∈ s, c i * f i ω) = ∑ i ∈ s, fun ω ↦ c i * f i ω by
    funext; simp [Finset.sum_apply]]
  filter_upwards [condExp_finsetSum (fun i hi ↦ (hf i hi).const_mul (c i)) m,
    (ae_ball_iff (Finset.countable_toSet s)).2 fun i _ ↦ condExp_const_mul_ae_eq m (c i) (f i)]
    with ω h1 h2
  rw [h1, Finset.sum_apply]; exact Finset.sum_congr rfl fun i hi ↦ h2 i hi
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
private lemma integral_finset_sum_mul_condExp {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (s : Finset ι) (c : ι → ℝ) {f : ι → Ω → ℝ} :
    ∫ ω, ∑ i ∈ s, c i * μ[f i | m] ω ∂μ = ∑ i ∈ s, c i * ∫ ω, f i ω ∂μ := by
  rw [integral_finsetSum s fun i _ ↦ integrable_condExp.const_mul (c i)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, integral_condExp hm]
end Helpers

/-! ### 5. Lemma C.4 and Repaired Lemma C.5 -/
section GlobalAndLocalUpdates
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {d m : ℕ}
  {ℱ : Filtration ℕ mΩ} {F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
  {η_l lam α ρ L σ_g σ_l : ℝ} {K : ℕ} {x0 : EuclideanSpace ℝ (Fin d)}
  {g1 g2 : ℕ → Fin m → ℕ → Ω → EuclideanSpace ℝ (Fin d)}
local notation "HB" => HasBoundedStochasticGrad ℱ μ F_loc η_l lam α ρ K x0 σ_l g1 g2
local notation "FObj" => TauCeti.finiteSumObj F_loc
local notation "qGrad" => stochQuasiGrad α g1 g2
local notation "qMean" => stochQuasiGradMean ℱ μ α K g1 g2
local notation "qNoise" => stochQuasiGradNoise ℱ μ α K g1 g2
local notation "xGlob" => stochGlobal η_l lam α K x0 g1 g2
local notation "gHat" => stochProxControl η_l lam α K x0 g1 g2
local notation "xLoc" => stochLocal η_l lam α K x0 g1 g2
local notation "xExt" => stochExtraPoint η_l lam α ρ K x0 g1 g2
local notation "zIt" => stochZSeq η_l lam α K x0 g1 g2
local notation "qAvg" => stochRoundQuasiAvg η_l lam α K g1 g2
local notation "γWt" => proxWeight η_l lam K
local notation "γSum" => proxWeightSum η_l lam K

private lemma integrable_avg_proxControl_sq_norm [IsFiniteMeasure μ] (hbdd : HB) (t : ℕ) :
    Integrable (fun ω ↦ ‖(m : ℝ)⁻¹ • ∑ i : Fin m, gHat t i ω‖ ^ 2) μ :=
  ((memLp_finsetSum Finset.univ fun i _ ↦ memLp_stochProxControl hbdd t i).const_smul
    (m : ℝ)⁻¹).integrable_norm_pow (by norm_num)
private lemma pathwise_global_update_sq_le (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam)
    (hK : 0 < K) (t : ℕ) (ω : Ω) : ‖(m : ℝ)⁻¹ • ∑ i : Fin m, gHat t i ω‖ ^ 2 ≤
      γSum⁻¹ * (‖(m : ℝ)⁻¹ • ∑ i : Fin m, gHat t i ω‖ ^ 2 -
        ‖(m : ℝ)⁻¹ • ∑ i : Fin m, gHat (t + 1) i ω‖ ^ 2) + ‖qAvg t ω‖ ^ 2 := by
  set γ := γSum; have hγ_pos : 0 < γ := proxWeightSum_pos hη hlam hle hK
  let u := (m : ℝ)⁻¹ • ∑ i : Fin m, gHat t i ω; let v := qAvg t ω
  have hrec : (m : ℝ)⁻¹ • ∑ i : Fin m, gHat (t + 1) i ω = (1 - γ) • u + γ • v := by
    simp only [stochProxControl_apply, fedSpeedProxControl_succ_normalized_eq hγ_pos.ne',
      Finset.sum_add_distrib, ← Finset.smul_sum, smul_add, smul_comm (m : ℝ)⁻¹,
      stochRoundQuasiAvg_apply, stochQuasiGrad_apply, u, v, γ]
  have hconv := norm_convex_comb_sq_le hγ_pos.le (proxWeightSum_le_one hlam hle K) u v; rw [hrec]
  have hdiv := mul_le_mul_of_nonneg_left
    (show γ * ‖u‖ ^ 2 ≤ (‖u‖ ^ 2 - ‖(1 - γ) • u + γ • v‖ ^ 2) + γ * ‖v‖ ^ 2 by linarith)
    (inv_nonneg.2 hγ_pos.le)
  linarith [(by field_simp [hγ_pos.ne'] : γ⁻¹ * (γ * ‖u‖ ^ 2) = ‖u‖ ^ 2),
    (by field_simp [hγ_pos.ne'] : γ⁻¹ * ((‖u‖ ^ 2 - ‖(1 - γ) • u + γ • v‖ ^ 2) + γ * ‖v‖ ^ 2) =
      γ⁻¹ * (‖u‖ ^ 2 - ‖(1 - γ) • u + γ • v‖ ^ 2) + ‖v‖ ^ 2)]
/-- Conditional prox-control bound: for `0 < η_l ≤ lam`, `0 < K`,
`‖m⁻¹ ∑_i ĝ_i^{t-1}‖^2 ≤ γ⁻¹(‖·‖^2 - E_t‖m⁻¹ ∑_i ĝ_i^t‖^2) + E_t‖stochRoundQuasiAvg t‖^2` a.e. -/
theorem true_global_update_condExp [IsFiniteMeasure μ] (hbdd : HB)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 0 < K) (t : ℕ) :
    (fun ω ↦ ‖(m : ℝ)⁻¹ • ∑ i : Fin m, gHat t i ω‖ ^ 2) ≤ᵐ[μ] fun ω ↦
      γSum⁻¹ * (‖(m : ℝ)⁻¹ • ∑ i : Fin m, gHat t i ω‖ ^ 2 -
          μ[fun ω' ↦ ‖(m : ℝ)⁻¹ • ∑ i : Fin m, gHat (t + 1) i ω'‖ ^ 2 | ℱ (t * K)] ω) +
        μ[fun ω' ↦ ‖qAvg t ω'‖ ^ 2 | ℱ (t * K)] ω := by
  let A0 : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (m : ℝ)⁻¹ • ∑ i : Fin m, gHat t i ω
  let A1 : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (m : ℝ)⁻¹ • ∑ i : Fin m, gHat (t + 1) i ω
  have hA0_m : StronglyMeasurable[ℱ (t * K)] A0 := (Finset.stronglyMeasurable_fun_sum Finset.univ
    fun i _ ↦ stronglyMeasurable_stochProxControl hbdd t i).const_smul (m : ℝ)⁻¹
  have hA0_sq : Integrable (fun ω ↦ ‖A0 ω‖ ^ 2) μ := integrable_avg_proxControl_sq_norm hbdd t
  have hA1_sq : Integrable (fun ω ↦ ‖A1 ω‖ ^ 2) μ :=
    integrable_avg_proxControl_sq_norm hbdd (t + 1)
  have hQ_sq := (memLp_stochRoundQuasiAvg hbdd t).integrable_norm_pow (by norm_num)
  have hidem := condExp_of_stronglyMeasurable (ℱ.le (t * K)) (hA0_m.norm.pow 2) hA0_sq
  filter_upwards [condExp_mono (m := ℱ (t * K)) (μ := μ) hA0_sq
      (((hA0_sq.sub hA1_sq).const_mul γSum⁻¹).add hQ_sq)
      (Filter.Eventually.of_forall (pathwise_global_update_sq_le hη hlam hle hK t)),
    condExp_add ((hA0_sq.sub hA1_sq).const_mul γSum⁻¹) hQ_sq (ℱ (t * K)),
    condExp_const_mul_ae_eq (ℱ (t * K)) γSum⁻¹ (fun ω ↦ ‖A0 ω‖ ^ 2 - ‖A1 ω‖ ^ 2),
    condExp_sub hA0_sq hA1_sq (ℱ (t * K))] with ω hm1 hadd hsm hsub
  have hidem' : μ[fun ω' ↦ ‖A0 ω'‖ ^ 2 | ℱ (t * K)] ω = ‖A0 ω‖ ^ 2 := congrFun hidem ω
  have hsub' : μ[fun ω' ↦ ‖A0 ω'‖ ^ 2 - ‖A1 ω'‖ ^ 2 | ℱ (t * K)] ω =
      ‖A0 ω‖ ^ 2 - μ[fun ω' ↦ ‖A1 ω'‖ ^ 2 | ℱ (t * K)] ω := by
    change μ[(fun ω' ↦ ‖A0 ω'‖ ^ 2) - (fun ω' ↦ ‖A1 ω'‖ ^ 2) | ℱ (t * K)] ω = _
    rw [hsub, Pi.sub_apply, hidem']
  rw [hidem', hadd, Pi.add_apply] at hm1
  change _ ≤ μ[fun ω' ↦ γSum⁻¹ * (‖A0 ω'‖ ^ 2 - ‖A1 ω'‖ ^ 2) | ℱ (t * K)] ω +
    μ[fun ω' ↦ ‖qAvg t ω'‖ ^ 2 | ℱ (t * K)] ω at hm1
  rw [hsm, hsub'] at hm1; exact hm1
/-- Integral prox-control bound: for `0 < η_l ≤ lam`, `0 < K`,
`E‖m⁻¹ ∑_i ĝ_i^{t-1}‖^2 ≤ γ⁻¹(E‖·‖^2 - E‖m⁻¹ ∑_i ĝ_i^t‖^2) + E‖stochRoundQuasiAvg t‖^2`. -/
theorem true_global_update_integral [IsFiniteMeasure μ] (hbdd : HB)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 0 < K) (t : ℕ) :
    ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, gHat t i ω‖ ^ 2 ∂μ ≤
      γSum⁻¹ * (∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, gHat t i ω‖ ^ 2 ∂μ -
          ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, gHat (t + 1) i ω‖ ^ 2 ∂μ) + ∫ ω, ‖qAvg t ω‖ ^ 2 ∂μ := by
  have hA0_sq := integrable_avg_proxControl_sq_norm hbdd t
  have hA1_sq := integrable_avg_proxControl_sq_norm hbdd (t + 1)
  have hQ_sq := (memLp_stochRoundQuasiAvg hbdd t).integrable_norm_pow (by norm_num)
  refine (integral_mono hA0_sq (((hA0_sq.sub hA1_sq).const_mul γSum⁻¹).add hQ_sq)
    (pathwise_global_update_sq_le hη hlam hle hK t)).trans_eq ?_
  rw [integral_add' ((hA0_sq.sub hA1_sq).const_mul γSum⁻¹) hQ_sq, integral_const_mul]
  exact congrArg (fun x ↦ γSum⁻¹ * x + ∫ ω, ‖qAvg t ω‖ ^ 2 ∂μ) (integral_sub hA0_sq hA1_sq)
/-- Amplification factor `P = (1 - 24 λ^2 L^2 (1 - 2 γ)^2 / γ^2)⁻¹` in the local update bound. -/
@[expose] noncomputable def localUpdateFactor (η_l lam L : ℝ) (K : ℕ) : ℝ :=
  (1 - 24 * lam ^ 2 * L ^ 2 * (1 - 2 * proxWeightSum η_l lam K) ^ 2 /
    (proxWeightSum η_l lam K) ^ 2)⁻¹
theorem localUpdateFactor_def (η_l lam L : ℝ) (K : ℕ) : localUpdateFactor η_l lam L K =
    (1 - 24 * lam ^ 2 * L ^ 2 * (1 - 2 * proxWeightSum η_l lam K) ^ 2 /
      (proxWeightSum η_l lam K) ^ 2)⁻¹ := rfl
@[simp, grind =] theorem localUpdateFactor_apply (η_l lam L : ℝ) (K : ℕ) :
    localUpdateFactor η_l lam L K =
      (1 - 24 * lam ^ 2 * L ^ 2 * (1 - 2 * proxWeightSum η_l lam K) ^ 2 /
        (proxWeightSum η_l lam K) ^ 2)⁻¹ := rfl
/-- Positivity `0 < localUpdateFactor η_l lam L K` when the denominator is positive. -/
theorem localUpdateFactor_pos
    (hden : 24 * lam ^ 2 * L ^ 2 * (1 - 2 * γSum) ^ 2 / γSum ^ 2 < 1) :
    0 < localUpdateFactor η_l lam L K := by rw [localUpdateFactor_def, inv_pos]; linarith
local notation "PFac" => localUpdateFactor η_l lam L K
private lemma norm_gradient_client_sq_le
    (hsmooth : IsSmoothClientFamily L F_loc) (i : Fin m) (x x0 z : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (F_loc i) x‖ ^ 2 ≤ 6 * L ^ 2 * ‖x - x0‖ ^ 2 + 6 * L ^ 2 * ‖x0 - z‖ ^ 2 +
      3 * ‖gradient (F_loc i) z - gradient FObj z‖ ^ 2 + 3 * ‖gradient FObj z‖ ^ 2 := by
  have h3 := (show ‖gradient (F_loc i) x‖ ^ 2 = ‖(gradient (F_loc i) x - gradient (F_loc i) z) +
      (gradient (F_loc i) z - gradient FObj z) + gradient FObj z‖ ^ 2 by congr 1; abel_nf) ▸
    norm_add₃_sq_le_three_mul (gradient (F_loc i) x - gradient (F_loc i) z)
      (gradient (F_loc i) z - gradient FObj z) (gradient FObj z)
  have hlip_sq : ‖gradient (F_loc i) x - gradient (F_loc i) z‖ ^ 2 ≤ L ^ 2 * ‖x - z‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) ((hsmooth.client i).lipschitz x z) 2).trans_eq (by ring)
  have hxz : ‖x - z‖ ^ 2 ≤ 2 * ‖x - x0‖ ^ 2 + 2 * ‖x0 - z‖ ^ 2 :=
    (show ‖x - z‖ ^ 2 = ‖(x - x0) + (x0 - z)‖ ^ 2 by congr 1; abel_nf) ▸ norm_add_sq_le_two_mul _ _
  nlinarith [sq_nonneg L]
private lemma condExp_norm_extra_sub_sq_le [IsFiniteMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hbdd : HB) (t : ℕ) (i : Fin m) {k : ℕ} (hk : k < K) :
    μ[fun ω ↦ ‖gradient (F_loc i) (xExt t i k ω) -
        gradient (F_loc i) (xLoc t i k ω)‖ ^ 2 | ℱ (t * K + k)] ≤ᵐ[μ]
      fun ω ↦ L ^ 2 * ρ ^ 2 * (‖gradient (F_loc i) (xLoc t i k ω)‖ ^ 2 + σ_l ^ 2) := by
  let mk := ℱ (t * K + k); let x := xLoc t i k; let xe := xExt t i k
  have hgx_m := hsmooth.stronglyMeasurable_gradient_comp i
    (stronglyMeasurable_stochLocal hbdd t i hk.le)
  have hgx_l2 := hsmooth.memLp_gradient_comp i (memLp_stochLocal hbdd t i hk.le)
  have hg1_l2 := hbdd.memLp_g1 t i hk
  have he1_zero : μ[fun ω ↦ g1 t i k ω - gradient (F_loc i) (x ω) | mk] =ᵐ[μ] 0 := by
    have hidem := condExp_of_stronglyMeasurable (ℱ.le _) hgx_m (hgx_l2.integrable one_le_two)
    filter_upwards [condExp_sub (hg1_l2.integrable one_le_two) (hgx_l2.integrable one_le_two) mk,
      hbdd.condExp_g1 t i hk] with ω hsub hunb
    change μ[g1 t i k - fun ω' ↦ gradient (F_loc i) (x ω') | mk] ω = 0
    dsimp only [mk, x] at hsub hunb hidem ⊢; rw [hsub, Pi.sub_apply, hunb, hidem, sub_self]
  have hg1_orth := ProbabilityTheory.condExp_norm_add_sq_ae_eq_of_condExp_zero
    (ℱ := roundFiltration ℱ K t) (k := k) hgx_m hgx_l2 (hg1_l2.sub hgx_l2) he1_zero
    (Filter.Eventually.of_forall fun ω ↦
      show g1 t i k ω = gradient (F_loc i) (x ω) + (g1 t i k ω - gradient (F_loc i) (x ω)) by
        abel_nf)
  have hdiff_mono := condExp_mono (m := mk) (μ := μ)
    (((hsmooth.memLp_gradient_comp i (memLp_stochExtraPoint hbdd t i hk)).sub
      hgx_l2).integrable_norm_pow (by norm_num))
    ((hg1_l2.integrable_norm_pow (by norm_num)).const_mul (L ^ 2 * ρ ^ 2))
    (Filter.Eventually.of_forall fun ω ↦ by
      have hlip : ‖gradient (F_loc i) (xe ω) - gradient (F_loc i) (x ω)‖ ≤
          L * (|ρ| * ‖g1 t i k ω‖) := ((hsmooth.client i).lipschitz (xe ω) (x ω)).trans (by
        rw [show xe ω - x ω = ρ • g1 t i k ω by
          simp [xe, x, stochExtraPoint_apply, fedSpeedExtraPoint_apply], norm_smul,
          Real.norm_eq_abs])
      exact (pow_le_pow_left₀ (norm_nonneg _) hlip 2).trans_eq
        (by rw [mul_pow, mul_pow, sq_abs]; ring))
  filter_upwards [hdiff_mono, condExp_const_mul_ae_eq mk (L ^ 2 * ρ ^ 2) (fun ω ↦ ‖g1 t i k ω‖ ^ 2),
    hg1_orth, hbdd.condVar_g1 t i hk] with ω hdm hsm horth hv1
  have hdm' : μ[fun ω' ↦ ‖gradient (F_loc i) (xe ω') - gradient (F_loc i) (x ω')‖ ^ 2 | mk] ω ≤
      L ^ 2 * ρ ^ 2 * μ[fun ω' ↦ ‖g1 t i k ω'‖ ^ 2 | mk] ω := by rwa [hsm] at hdm
  have horth' : μ[fun ω' ↦ ‖g1 t i k ω'‖ ^ 2 | mk] ω = ‖gradient (F_loc i) (x ω)‖ ^ 2 +
      μ[fun ω' ↦ ‖g1 t i k ω' - gradient (F_loc i) (x ω')‖ ^ 2 | mk] ω := horth
  dsimp only [mk, x, xe] at hdm' horth' ⊢; rw [horth'] at hdm'
  exact hdm'.trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (hv1 : μ[fun ω' ↦ ‖g1 t i k ω' - gradient (F_loc i) (xLoc t i k ω')‖ ^ 2 |
      ℱ (t * K + k)] ω ≤ σ_l ^ 2) _) (by positivity))
private lemma condExp_extra_grad_jensen_le [IsFiniteMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hbdd : HB) (t : ℕ) (i : Fin m) {k : ℕ} (hk : k < K) :
    ∀ᵐ ω ∂μ, 2 * α ^ 2 * ‖μ[fun ω' ↦ gradient (F_loc i) (xExt t i k ω') -
        gradient (F_loc i) (xLoc t i k ω') | ℱ (t * K + k)] ω‖ ^ 2 ≤
      2 * α ^ 2 * L ^ 2 * ρ ^ 2 * (‖gradient (F_loc i) (xLoc t i k ω)‖ ^ 2 + σ_l ^ 2) := by
  have hdiff_l2 := (hsmooth.memLp_gradient_comp i (memLp_stochExtraPoint hbdd t i hk)).sub
    (hsmooth.memLp_gradient_comp i (memLp_stochLocal hbdd t i hk.le))
  filter_upwards [condExp_norm_condExp_sq_le (ℱ (t * K + k)) (ℱ.le _) hdiff_l2,
    condExp_norm_extra_sub_sq_le hsmooth hbdd t i hk] with ω hj he
  exact (mul_le_mul_of_nonneg_left (hj.trans he) (by positivity : (0 : ℝ) ≤ 2 * α ^ 2)).trans_eq
    (by ring)
private lemma qMean_eq_grad_add_extra_ae [IsFiniteMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hbdd : HB) (t : ℕ) (i : Fin m) {k : ℕ} (hk : k < K) :
    ∀ᵐ ω ∂μ, qMean t i k ω = gradient (F_loc i) (xLoc t i k ω) +
      α • μ[fun ω' ↦ gradient (F_loc i) (xExt t i k ω') -
        gradient (F_loc i) (xLoc t i k ω') | ℱ (t * K + k)] ω := by
  have hgx_m := hsmooth.stronglyMeasurable_gradient_comp i
    (stronglyMeasurable_stochLocal hbdd t i hk.le)
  have hgx_l2 := hsmooth.memLp_gradient_comp i (memLp_stochLocal hbdd t i hk.le)
  have hgxExt_l2 := hsmooth.memLp_gradient_comp i (memLp_stochExtraPoint hbdd t i hk)
  filter_upwards [stochQuasiGradMean_ae_eq hsmooth hbdd t i hk,
    condExp_sub (hgxExt_l2.integrable one_le_two) (hgx_l2.integrable one_le_two) (ℱ (t * K + k)),
    (condExp_of_stronglyMeasurable (ℱ.le _) hgx_m
      (hgx_l2.integrable one_le_two)).eventuallyEq] with ω h_mean h_sub h_idem
  have h_sub' : μ[fun ω' ↦ gradient (F_loc i) (xExt t i k ω') -
      gradient (F_loc i) (xLoc t i k ω') | ℱ (t * K + k)] ω =
      μ[fun ω' ↦ gradient (F_loc i) (xExt t i k ω') | ℱ (t * K + k)] ω -
      μ[fun ω' ↦ gradient (F_loc i) (xLoc t i k ω') | ℱ (t * K + k)] ω := h_sub
  rw [h_mean, h_sub', (h_idem : μ[fun ω' ↦ gradient (F_loc i) (xLoc t i k ω') |
      ℱ (t * K + k)] ω = _), sub_smul, one_smul, smul_sub]; abel_nf
private lemma condVar_stochQuasiGradNoise_of_pointwise_local [IsFiniteMeasure μ]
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
private lemma extra_grad_diff_norm_sq_le_local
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
private lemma condVar_stochQuasiGradNoise_le_refined_local [IsFiniteMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hbdd : HB)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℕ) (i : Fin m) {k : ℕ} (hk : k < K) :
    μ[fun ω ↦ ‖qNoise t i k ω‖ ^ 2 | ℱ (t * K + k)] ≤ᵐ[μ]
      fun _ ↦ (2 + 2 * α ^ 2 * L ^ 2 * ρ ^ 2) * σ_l ^ 2 := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.2 hα1
  rw [← show (2 * (1 - α) + 2 * α ^ 2 * L ^ 2 * ρ ^ 2) + 2 * α =
      2 + 2 * α ^ 2 * L ^ 2 * ρ ^ 2 by ring]
  refine condVar_stochQuasiGradNoise_of_pointwise_local hsmooth hbdd t i hk
    (by positivity) (by positivity) fun ω ↦ ?_
  set e1 := g1 t i k ω - gradient (F_loc i) (xLoc t i k ω)
  set e2 := g2 t i k ω - gradient (F_loc i) (xExt t i k ω)
  have hs1 := norm_add_sq_le_two_mul ((1 - α) • e1 + α • e2) (α • (gradient (F_loc i)
    (xExt t i k ω) - gradient (F_loc i) (xLoc t i k ω + ρ • gradient (F_loc i) (xLoc t i k ω))))
  linarith [norm_convex_comb_sq_le hα0 hα1 e1 e2,
    extra_grad_diff_norm_sq_le_local (η_l := η_l) (lam := lam) (α := α) (ρ := ρ)
      (K := K) (x0 := x0) (g1 := g1) (g2 := g2) hsmooth i t k ω]
private lemma condExp_norm_stochQuasiGrad_sq_le [IsFiniteMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hbdd : HB) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hρ : α ^ 2 * L ^ 2 * ρ ^ 2 ≤ 1 / 6) (t : ℕ) (i : Fin m) {k : ℕ} (hk : k < K) :
    μ[fun ω ↦ ‖qGrad t i k ω‖ ^ 2 | ℱ (t * K + k)] ≤ᵐ[μ]
      fun ω ↦ 4 * ‖gradient (F_loc i) (xLoc t i k ω)‖ ^ 2 + 3 * σ_l ^ 2 := by
  let mk := ℱ (t * K + k)
  have hN_zero : μ[qNoise t i k | mk] =ᵐ[μ] 0 := by
    simpa [mk, roundFiltration_apply] using
      (isMartingaleDifference_stochQuasiGradNoise hbdd t i).condExp_ae_eq_zero k
  filter_upwards [ProbabilityTheory.condExp_norm_add_sq_ae_eq_of_condExp_zero
      (ℱ := roundFiltration ℱ K t) (k := k) (stronglyMeasurable_stochQuasiGradMean t i k)
      (memLp_stochQuasiGradMean hbdd t i k) (memLp_stochQuasiGradNoise hbdd t i k) hN_zero
      (Filter.Eventually.of_forall fun ω ↦ stochQuasiGrad_eq_mean_add_noise ℱ μ α K g1 g2 t i hk ω),
    qMean_eq_grad_add_extra_ae hsmooth hbdd t i hk,
    condExp_extra_grad_jensen_le hsmooth hbdd t i hk,
    condVar_stochQuasiGradNoise_le_refined_local hsmooth hbdd hα0 hα1 t i hk] with
      ω h_orth hM_decomp h_eb h_vn
  have h2 := norm_add_sq_le_two_mul (gradient (F_loc i) (xLoc t i k ω))
    (α • μ[fun ω' ↦ gradient (F_loc i) (xExt t i k ω') - gradient (F_loc i) (xLoc t i k ω') | mk] ω)
  rw [← hM_decomp, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h2
  have h_orth' : μ[fun ω' ↦ ‖qGrad t i k ω'‖ ^ 2 | mk] ω =
      ‖qMean t i k ω‖ ^ 2 + μ[fun ω' ↦ ‖qNoise t i k ω'‖ ^ 2 | mk] ω := h_orth
  have h_vn' : μ[fun ω' ↦ ‖qNoise t i k ω'‖ ^ 2 | mk] ω ≤
      (2 + 2 * α ^ 2 * L ^ 2 * ρ ^ 2) * σ_l ^ 2 := h_vn
  dsimp only [mk] at h2 h_orth' h_vn'
  nlinarith [mul_le_mul_of_nonneg_right (show 2 + 2 * α ^ 2 * L ^ 2 * ρ ^ 2 ≤ 4 by linarith)
      (sq_nonneg ‖gradient (F_loc i) (xLoc t i k ω)‖),
    mul_le_mul_of_nonneg_right (show 2 + 4 * α ^ 2 * L ^ 2 * ρ ^ 2 ≤ 3 by linarith) (sq_nonneg σ_l)]
private lemma round_base_drift_reg [IsFiniteMeasure μ] (hsmooth : IsSmoothClientFamily L F_loc)
    (hbdd : HB) (t : ℕ) (i : Fin m) (c_trk c_het c_grad c_var : ℝ) :
    StronglyMeasurable[ℱ (t * K)] (fun ω ↦ c_trk * ‖xGlob t ω - zIt t ω‖ ^ 2 +
      c_het * ‖gradient (F_loc i) (zIt t ω) - gradient FObj (zIt t ω)‖ ^ 2 +
      c_grad * ‖gradient FObj (zIt t ω)‖ ^ 2 + c_var) ∧
    Integrable (fun ω ↦ c_trk * ‖xGlob t ω - zIt t ω‖ ^ 2 +
      c_het * ‖gradient (F_loc i) (zIt t ω) - gradient FObj (zIt t ω)‖ ^ 2 +
      c_grad * ‖gradient FObj (zIt t ω)‖ ^ 2 + c_var) μ := by
  have hx0_m := stronglyMeasurable_stochGlobal hbdd t
  have hz_m := stronglyMeasurable_stochZSeq hbdd t
  have hgi_m := hsmooth.stronglyMeasurable_gradient_comp i hz_m
  have hgF_m := hsmooth.stronglyMeasurable_gradient_finiteSumObj_comp hz_m
  have hx0_l2 := memLp_stochGlobal hbdd t; have hz_l2 := memLp_stochZSeq hbdd t
  have hgi_l2 := hsmooth.memLp_gradient_comp i hz_l2
  have hgF_l2 := hsmooth.memLp_gradient_finiteSumObj_comp hz_l2
  exact ⟨(((((hx0_m.sub hz_m).norm.pow 2).const_mul _).add (((hgi_m.sub hgF_m).norm.pow 2).const_mul
      _)).add ((hgF_m.norm.pow 2).const_mul _)).add stronglyMeasurable_const,
    (((((hx0_l2.sub hz_l2).integrable_norm_pow (by norm_num)).const_mul _).add (((hgi_l2.sub
      hgF_l2).integrable_norm_pow (by norm_num)).const_mul _)).add ((hgF_l2.integrable_norm_pow
      (by norm_num)).const_mul _)).add (integrable_const _)⟩
private lemma weighted_prox_sum_le (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 0 < K)
    {f g : ℕ → ℝ} {a b : ℝ} (hfg : ∀ k ∈ Finset.range K, f k ≤ a * g k + b) :
    ∑ k ∈ Finset.range K, (γWt k / γSum) * f k ≤
      a * ∑ k ∈ Finset.range K, (γWt k / γSum) * g k + b := by
  have hγ_pos : 0 < γSum := proxWeightSum_pos hη hlam hle hK
  refine (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hfg k hk)
    (div_nonneg (proxWeight_nonneg hη.le hlam hle K k) hγ_pos.le)).trans_eq ?_
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [sum_proxWeight_div_eq_one hγ_pos.ne', one_mul, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma round_client_drift_condExp_le [IsFiniteMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hhetero : HasBoundedHeterogeneity σ_g F_loc)
    (hbdd : HB) (hm : 0 < m) (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 0 < K)
    {t : ℕ} {c_loc c_trk c_het c_grad c_var : ℝ} (hc_het : 0 ≤ c_het) {F : Fin m → ℕ → Ω → ℝ}
    (hstep : ∀ (i : Fin m) {k : ℕ} (_hk : k < K), μ[F i k | ℱ (t * K + k)] ≤ᵐ[μ] fun ω ↦
      c_loc * ‖xLoc t i k ω - xGlob t ω‖ ^ 2 + c_trk * ‖xGlob t ω - zIt t ω‖ ^ 2 +
      c_het * ‖gradient (F_loc i) (zIt t ω) - gradient FObj (zIt t ω)‖ ^ 2 +
      c_grad * ‖gradient FObj (zIt t ω)‖ ^ 2 + c_var) :
    ∀ᵐ ω ∂μ,
      (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K, (γWt k / γSum) * μ[F i k | ℱ (t * K)] ω ≤
      c_loc * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
        (γWt k / γSum) * μ[fun ω' ↦ ‖xLoc t i k ω' - xGlob t ω'‖ ^ 2 | ℱ (t * K)] ω) +
      (c_trk * lam ^ 2 * (1 - 2 * γSum) ^ 2 / γSum ^ 2) *
        ‖(m : ℝ)⁻¹ • ∑ i : Fin m, gHat t i ω‖ ^ 2 +
      c_het * σ_g ^ 2 + c_grad * ‖gradient FObj (zIt t ω)‖ ^ 2 + c_var := by
  set γ := γSum; let m0 := ℱ (t * K); have hγ_pos : 0 < γ := proxWeightSum_pos hη hlam hle hK
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'; let B : Fin m → Ω → ℝ := fun i ω ↦
    c_trk * ‖xGlob t ω - zIt t ω‖ ^ 2 +
    c_het * ‖gradient (F_loc i) (zIt t ω) - gradient FObj (zIt t ω)‖ ^ 2 +
    c_grad * ‖gradient FObj (zIt t ω)‖ ^ 2 + c_var
  have hB_reg := fun i ↦ round_base_drift_reg hsmooth hbdd t i c_trk c_het c_grad c_var
  have hm0_step : ∀ (i : Fin m) {k : ℕ} (hk : k < K), μ[F i k | m0] ≤ᵐ[μ] fun ω ↦
      c_loc * μ[fun ω' ↦ ‖xLoc t i k ω' - xGlob t ω'‖ ^ 2 | m0] ω + B i ω := fun i {k} hk ↦ by
    have hdiff_sq : Integrable (fun ω ↦ ‖xLoc t i k ω - xGlob t ω‖ ^ 2) μ :=
      ((memLp_stochLocal hbdd t i hk.le).sub (memLp_stochGlobal hbdd t)).integrable_norm_pow
        (by norm_num)
    have hidem := condExp_of_stronglyMeasurable (ℱ.le _) (hB_reg i).1 (hB_reg i).2
    have hmono := condExp_mono_lin_add (m := m0) c_loc 1
      (integrable_condExp (m := ℱ (t * K + k)) (μ := μ) (f := F i k)) hdiff_sq (hB_reg i).2
      ((hstep i hk).mono fun ω hω ↦ show μ[F i k | ℱ (t * K + k)] ω ≤
        c_loc * ‖xLoc t i k ω - xGlob t ω‖ ^ 2 + 1 * B i ω by
          rw [one_mul]; dsimp only [B]; linarith)
    filter_upwards [(ℱ.condExp_condExp (F i k) (Nat.le_add_right (t * K) k)).symm, hmono]
      with ω ht hm1
    have ht' : μ[F i k | m0] ω = μ[μ[F i k | ℱ (t * K + k)] | m0] ω := ht
    have hidem' : μ[B i | m0] ω = B i ω := by dsimp only [m0, B]; exact congrFun hidem ω
    have hm1' : μ[μ[F i k | ℱ (t * K + k)] | m0] ω ≤
        c_loc * μ[fun ω' ↦ ‖xLoc t i k ω' - xGlob t ω'‖ ^ 2 | m0] ω + 1 * μ[B i | m0] ω := hm1
    rw [ht']; exact hm1'.trans_eq (by rw [hidem', one_mul])
  have hall : ∀ᵐ ω ∂μ, ∀ (i : Fin m) (k : ℕ), k < K →
      μ[F i k | m0] ω ≤ c_loc * μ[fun ω' ↦ ‖xLoc t i k ω' - xGlob t ω'‖ ^ 2 | m0] ω + B i ω :=
    ae_all_iff.2 fun i ↦ ae_all_iff.2 fun k ↦ if hk : k < K then
      (hm0_step i hk).mono fun _ h _ ↦ h else Filter.Eventually.of_forall fun _ h ↦ (hk h).elim
  filter_upwards [hall] with ω hst
  have havg := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    weighted_prox_sum_le hη hlam hle hK (fun k hk ↦ hst i k (Finset.mem_range.1 hk)))
    (inv_nonneg.2 (Nat.cast_nonneg m))
  simp only [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum] at havg
  have hB_avg : (m : ℝ)⁻¹ * ∑ i : Fin m, B i ω ≤
      (c_trk * lam ^ 2 * (1 - 2 * γ) ^ 2 / γ ^ 2) * ‖(m : ℝ)⁻¹ • ∑ i : Fin m, gHat t i ω‖ ^ 2 +
      c_het * σ_g ^ 2 + c_grad * ‖gradient FObj (zIt t ω)‖ ^ 2 + c_var := by
    dsimp only [B]; simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
    have hmc : ∀ a c : ℝ, (m : ℝ)⁻¹ * (a * ((m : ℝ) * c)) = a * c := fun a c ↦ by field_simp [hmR]
    rw [hmc, hmc, (by field_simp [hmR] : (m : ℝ)⁻¹ * ((m : ℝ) * c_var) = c_var)]
    have h_track : c_trk * ‖xGlob t ω - zIt t ω‖ ^ 2 = (c_trk * lam ^ 2 * (1 - 2 * γ) ^ 2 / γ ^ 2) *
        ‖(m : ℝ)⁻¹ • ∑ i : Fin m, gHat t i ω‖ ^ 2 := by
      rw [stochGlobal_sub_stochZSeq_eq hm hlam.ne' hγ_pos.ne' t ω, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]; dsimp only [γ]; ring
    linarith [mul_le_mul_of_nonneg_left (hhetero.bound (zIt t ω)) hc_het]
  have hassoc : (m : ℝ)⁻¹ * (c_loc * ∑ i : Fin m, ∑ k ∈ Finset.range K,
      (γWt k / γ) * μ[fun ω' ↦ ‖xLoc t i k ω' - xGlob t ω'‖ ^ 2 | m0] ω) =
      c_loc * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
        (γWt k / γ) * μ[fun ω' ↦ ‖xLoc t i k ω' - xGlob t ω'‖ ^ 2 | m0] ω) := by ring
  linarith
private lemma integrable_weighted_client_round_condExp
    {m0 : MeasurableSpace Ω} (f : Fin m → ℕ → Ω → ℝ) :
    Integrable (fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
      (γWt k / γSum) * μ[f i k | m0] ω) μ :=
  (integrable_finsetSum Finset.univ fun _ _ ↦ integrable_finsetSum (Finset.range K) fun _ _ ↦
    integrable_condExp.const_mul _).const_mul _
private lemma integral_weighted_client_round_condExp [IsFiniteMeasure μ]
    {m0 : MeasurableSpace Ω} (hm0 : m0 ≤ mΩ) (f : Fin m → ℕ → Ω → ℝ) :
    ∫ ω, (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K, (γWt k / γSum) * μ[f i k | m0] ω ∂μ =
      (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K, (γWt k / γSum) * ∫ ω, f i k ω ∂μ := by
  rw [integral_const_mul, integral_finsetSum Finset.univ fun _ _ ↦
    integrable_finsetSum (Finset.range K) fun _ _ ↦ integrable_condExp.const_mul _]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦
    integral_finset_sum_mul_condExp hm0 (Finset.range K) (fun k ↦ γWt k / γSum)
private lemma integral_le_of_ae_add3_const [IsProbabilityMeasure μ] {L0 R1 R2 R3 : Ω → ℝ} {c : ℝ}
    (hL0 : Integrable L0 μ) (hR1 : Integrable R1 μ) (hR2 : Integrable R2 μ)
    (hR3 : Integrable R3 μ) (hae : ∀ᵐ ω ∂μ, L0 ω ≤ R1 ω + R2 ω + R3 ω + c) :
    ∫ ω, L0 ω ∂μ ≤ ∫ ω, R1 ω ∂μ + ∫ ω, R2 ω ∂μ + ∫ ω, R3 ω ∂μ + c := by
  refine (integral_mono_ae hL0 (((hR1.add hR2).add hR3).add (integrable_const c)) hae).trans_eq ?_
  rw [integral_add' ((hR1.add hR2).add hR3) (integrable_const c),
    integral_add' (hR1.add hR2) hR3, integral_add' hR1 hR2, integral_const, probReal_univ, one_smul]
/-- Conditional per-client prox-control bound: for `0 < m`, `0 < K`,
`0 < η_l ≤ lam`, `0 ≤ α ≤ 1`, `α^2 L^2 ρ^2 ≤ 1 / 6`, `24 λ^2 L^2 (1 - 2γ)^2 / γ^2 < 1`, bounds
`m⁻¹ ∑_i ‖ĝ_i^{t-1}‖^2` `μ`-a.e. via `P/γ`, local drift, `∇F(z^t)`, and `P(12 σ_g^2 + 3 σ_l^2)`. -/
theorem repaired_local_update_condExp [IsFiniteMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hhetero : HasBoundedHeterogeneity σ_g F_loc)
    (hbdd : HB) (hm : 0 < m) (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 0 < K)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hρ : α ^ 2 * L ^ 2 * ρ ^ 2 ≤ 1 / 6)
    (hP : 24 * lam ^ 2 * L ^ 2 * (1 - 2 * γSum) ^ 2 / γSum ^ 2 < 1) (t : ℕ) :
    (fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gHat t i ω‖ ^ 2) ≤ᵐ[μ] fun ω ↦
      (PFac / γSum) * ((m : ℝ)⁻¹ * ∑ i : Fin m, (‖gHat t i ω‖ ^ 2 -
          μ[fun ω' ↦ ‖gHat (t + 1) i ω'‖ ^ 2 | ℱ (t * K)] ω)) +
      24 * PFac * L ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
          (γWt k / γSum) * μ[fun ω' ↦ ‖xLoc t i k ω' - xGlob t ω'‖ ^ 2 | ℱ (t * K)] ω) +
      12 * PFac * ‖gradient FObj (zIt t ω)‖ ^ 2 + PFac * (12 * σ_g ^ 2 + 3 * σ_l ^ 2) := by
  set γ := γSum; set P := PFac; set D := 24 * lam ^ 2 * L ^ 2 * (1 - 2 * γ) ^ 2 / γ ^ 2
  have hγ_pos : 0 < γ := proxWeightSum_pos hη hlam hle hK
  have hγ_le := proxWeightSum_le_one hlam hle K; have hP_pos := localUpdateFactor_pos hP
  have hP_inv : P * (1 - D) = 1 := (show P = (1 - D)⁻¹ from rfl) ▸ inv_mul_cancel₀ (by linarith)
  let m0 := ℱ (t * K)
  have hq_avg := round_client_drift_condExp_le hsmooth hhetero hbdd hm hη hlam hle hK
    (t := t) (c_loc := 24 * L ^ 2) (c_trk := 24 * L ^ 2) (c_het := 12) (c_grad := 12)
    (c_var := 3 * σ_l ^ 2) (by positivity) (F := fun i k ω ↦ ‖qGrad t i k ω‖ ^ 2)
    (fun i {k} hk ↦ (condExp_norm_stochQuasiGrad_sq_le hsmooth hbdd hα0 hα1 hρ t i hk).mono
      fun ω hω ↦ by
        linarith [norm_gradient_client_sq_le hsmooth i (xLoc t i k ω) (xGlob t ω) (zIt t ω)])
  have h_client : ∀ i : Fin m, μ[fun ω ↦ ‖gHat (t + 1) i ω‖ ^ 2 | m0] ≤ᵐ[μ] fun ω ↦
      (1 - γ) * ‖gHat t i ω‖ ^ 2 + γ * ∑ k ∈ Finset.range K, (γWt k / γ) *
        μ[fun ω' ↦ ‖qGrad t i k ω'‖ ^ 2 | m0] ω := fun i ↦ by
    have hp0_sq : Integrable (fun ω ↦ ‖gHat t i ω‖ ^ 2) μ :=
      (memLp_stochProxControl hbdd t i).integrable_norm_pow (by norm_num)
    have hq_sq : ∀ k ∈ Finset.range K, Integrable (fun ω ↦ ‖qGrad t i k ω‖ ^ 2) μ := fun k hk ↦
      (memLp_stochQuasiGrad hbdd t i (Finset.mem_range.1 hk)).integrable_norm_pow (by norm_num)
    have hsum_int : Integrable (fun ω ↦ ∑ k ∈ Finset.range K, (γWt k / γ) * ‖qGrad t i k ω‖ ^ 2)
        μ := integrable_finsetSum (Finset.range K) fun k hk ↦ (hq_sq k hk).const_mul (γWt k / γ)
    have hmono := condExp_mono_lin_add (m := m0) (1 - γ) γ
      ((memLp_stochProxControl hbdd (t + 1) i).integrable_norm_pow (by norm_num)) hp0_sq hsum_int
      (Filter.Eventually.of_forall fun ω ↦ by
        have hrec : gHat (t + 1) i ω = (1 - γ) • gHat t i ω +
            γ • ∑ k ∈ Finset.range K, (γWt k / γ) • qGrad t i k ω := by
          simpa only [stochProxControl_apply, stochQuasiGrad_apply, γ] using
            fedSpeedProxControl_succ_normalized_eq hγ_pos.ne' t i
        change ‖gHat (t + 1) i ω‖ ^ 2 ≤ (1 - γ) * ‖gHat t i ω‖ ^ 2 +
            γ * ∑ k ∈ Finset.range K, (γWt k / γ) * ‖qGrad t i k ω‖ ^ 2
        rw [hrec]
        nlinarith [norm_convex_comb_sq_le hγ_pos.le hγ_le (gHat t i ω)
          (∑ k ∈ Finset.range K, (γWt k / γ) • qGrad t i k ω),
          norm_weightedSum_sq_le (K := K) (w := fun k ↦ γWt k / γ)
            (fun k _ ↦ div_nonneg (proxWeight_nonneg hη.le hlam hle K k) hγ_pos.le)
            (sum_proxWeight_div_eq_one hγ_pos.ne') (fun k ↦ qGrad t i k ω)])
    have hidem := condExp_of_stronglyMeasurable (ℱ.le _)
      ((stronglyMeasurable_stochProxControl hbdd t i).norm.pow 2) hp0_sq
    filter_upwards [hmono, condExp_sum_mul_ae_eq m0 (Finset.range K) (fun k ↦ γWt k / γ) hq_sq]
      with ω hm1 hsc
    have hidem' : μ[fun ω' ↦ ‖gHat t i ω'‖ ^ 2 | m0] ω = ‖gHat t i ω‖ ^ 2 := congrFun hidem ω
    rwa [hidem', hsc] at hm1
  filter_upwards [ae_all_iff.2 h_client, hq_avg] with ω hcl hqa
  set G0 := (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gHat t i ω‖ ^ 2
  set G1 := (m : ℝ)⁻¹ * ∑ i : Fin m, μ[fun ω' ↦ ‖gHat (t + 1) i ω'‖ ^ 2 | m0] ω
  set C0 := (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
    (γWt k / γ) * μ[fun ω' ↦ ‖xLoc t i k ω' - xGlob t ω'‖ ^ 2 | m0] ω
  set Z0 := ‖gradient FObj (zIt t ω)‖ ^ 2
  have h_sum_i : ∑ i : Fin m, μ[fun ω' ↦ ‖gHat (t + 1) i ω'‖ ^ 2 | m0] ω ≤
      (1 - γ) * ∑ i : Fin m, ‖gHat t i ω‖ ^ 2 + γ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
        (γWt k / γ) * μ[fun ω' ↦ ‖qGrad t i k ω'‖ ^ 2 | m0] ω := by
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using
      Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) ↦ hcl i
  have hG1 : G1 ≤ (1 - γ) * G0 +
      γ * (24 * L ^ 2 * C0 + D * G0 + 12 * Z0 + 12 * σ_g ^ 2 + 3 * σ_l ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left h_sum_i (inv_nonneg.2 (Nat.cast_nonneg m))
    have h2 : (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
        (γWt k / γ) * μ[fun ω' ↦ ‖qGrad t i k ω'‖ ^ 2 | m0] ω ≤
        24 * L ^ 2 * C0 + D * G0 + 12 * Z0 + 12 * σ_g ^ 2 + 3 * σ_l ^ 2 := by
      have hc : 24 * L ^ 2 * lam ^ 2 * (1 - 2 * γ) ^ 2 / γ ^ 2 = D := by dsimp only [D]; ring
      dsimp only [C0, G0, Z0, m0, γ] at hc ⊢
      nlinarith [mul_le_mul_of_nonneg_left (norm_finAvg_sq_le hm (fun i ↦ gHat t i ω))
        (show (0 : ℝ) ≤ D by positivity)]
    dsimp only [G0, G1] at h1 ⊢; nlinarith [mul_le_mul_of_nonneg_left h2 hγ_pos.le]
  have h_scaled := mul_le_mul_of_nonneg_left (show γ * (1 - D) * G0 ≤
    (G0 - G1) + γ * (24 * L ^ 2 * C0 + 12 * Z0 + 12 * σ_g ^ 2 + 3 * σ_l ^ 2) by linarith)
    (div_nonneg hP_pos.le hγ_pos.le)
  have h_lhs : (P / γ) * (γ * (1 - D) * G0) = G0 := by
    rw [show (P / γ) * (γ * (1 - D) * G0) = P * (1 - D) * (γ / γ) * G0 by ring,
      hP_inv, div_self hγ_pos.ne']; ring
  have h_rhs : (P / γ) * ((G0 - G1) + γ * (24 * L ^ 2 * C0 + 12 * Z0 + 12 * σ_g ^ 2 +
      3 * σ_l ^ 2)) = (P / γ) * (G0 - G1) + 24 * P * L ^ 2 * C0 + 12 * P * Z0 +
      P * (12 * σ_g ^ 2 + 3 * σ_l ^ 2) := by field_simp [hγ_pos.ne']; ring
  dsimp only [G0, G1, C0, Z0, m0, γ] at h_scaled h_lhs h_rhs ⊢
  simp only [Finset.sum_sub_distrib, mul_sub] at h_rhs ⊢; linarith
/-- Integral per-client prox-control bound: on a probability space for
`0 < m`, `0 < K`, `0 < η_l ≤ lam`, `0 ≤ α ≤ 1`, `α^2 L^2 ρ^2 ≤ 1/6`, `24 λ^2 L^2 (1-2γ)^2/γ^2 < 1`,
bounds `m⁻¹ ∑_i E‖ĝ_i^{t-1}‖^2` via `P/γ`, drift, `E‖∇F(z^t)‖^2`, and `P(12 σ_g^2 + 3 σ_l^2)`. -/
theorem repaired_local_update_integral [IsProbabilityMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hhetero : HasBoundedHeterogeneity σ_g F_loc)
    (hbdd : HB) (hm : 0 < m) (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 0 < K)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hρ : α ^ 2 * L ^ 2 * ρ ^ 2 ≤ 1 / 6)
    (hP : 24 * lam ^ 2 * L ^ 2 * (1 - 2 * γSum) ^ 2 / γSum ^ 2 < 1) (t : ℕ) :
    (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖gHat t i ω‖ ^ 2 ∂μ ≤
      (PFac / γSum) * ((m : ℝ)⁻¹ * ∑ i : Fin m,
        (∫ ω, ‖gHat t i ω‖ ^ 2 ∂μ - ∫ ω, ‖gHat (t + 1) i ω‖ ^ 2 ∂μ)) +
      24 * PFac * L ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
        (γWt k / γSum) * ∫ ω, ‖xLoc t i k ω - xGlob t ω‖ ^ 2 ∂μ) +
      12 * PFac * ∫ ω, ‖gradient FObj (zIt t ω)‖ ^ 2 ∂μ + PFac * (12 * σ_g ^ 2 + 3 * σ_l ^ 2) := by
  have hp0_sq := fun i ↦ (memLp_stochProxControl hbdd t i).integrable_norm_pow (by norm_num)
  let d_i : Fin m → Ω → ℝ := fun i ω ↦
    ‖gHat t i ω‖ ^ 2 - μ[fun ω' ↦ ‖gHat (t + 1) i ω'‖ ^ 2 | ℱ (t * K)] ω
  have hd_i : ∀ i : Fin m, Integrable (d_i i) μ := fun i ↦ (hp0_sq i).sub integrable_condExp
  have hint := integral_le_of_ae_add3_const
    ((integrable_finsetSum Finset.univ fun i _ ↦ hp0_sq i).const_mul (m : ℝ)⁻¹)
    (((integrable_finsetSum Finset.univ fun i _ ↦ hd_i i).const_mul (m : ℝ)⁻¹).const_mul
      (PFac / γSum))
    ((integrable_weighted_client_round_condExp _).const_mul (24 * PFac * L ^ 2))
    (((hsmooth.memLp_gradient_finiteSumObj_comp (memLp_stochZSeq hbdd t)).integrable_norm_pow
      (by norm_num)).const_mul (12 * PFac))
    (repaired_local_update_condExp hsmooth hhetero hbdd hm hη hlam hle hK hα0 hα1 hρ hP t)
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hp0_sq i, integral_const_mul,
    integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hd_i i, integral_const_mul,
    integral_weighted_client_round_condExp (ℱ.le _), integral_const_mul] at hint
  have hd_eq : ∑ i : Fin m, ∫ ω, d_i i ω ∂μ =
      ∑ i : Fin m, (∫ ω, ‖gHat t i ω‖ ^ 2 ∂μ - ∫ ω, ‖gHat (t + 1) i ω‖ ^ 2 ∂μ) :=
    Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [d_i]; rw [integral_sub (hp0_sq i) integrable_condExp, integral_condExp (ℱ.le _)]
  rwa [hd_eq] at hint
end GlobalAndLocalUpdates
end Papers.arxiv_2302_10429
